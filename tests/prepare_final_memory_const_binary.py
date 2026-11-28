#!/usr/bin/env python3
"""Pinned final memory/extended-constant profile, not full Wasm 3 conformance.

Compose complete files with explicit precedence: root < multi-memory <
wasm-3.0 initializers. The older extended-const proposal still contains stale
defined-global assertions. Never edit an assertion to repair a source version.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from binary_wast import convert, forms

PIN = "b497cbb853db21be875bd5c81fcc3334168fb0b4"
EXTENDED = {"data.wast", "elem.wast", "global.wast"}


def select_sources(suite):
    root = {p.name: p for p in sorted(suite.glob("*.wast"))}
    memory = {p.name: p for p in sorted((suite / "proposals/multi-memory").glob("*.wast"))}
    const = {name: suite / "proposals/wasm-3.0" / name for name in sorted(EXTENDED)}
    if not root or len(memory) != 48 or not all(p.is_file() for p in const.values()):
        raise ValueError("expected complete pinned root, 48 multi-memory and 3 final initializer files")
    choices = {}
    for family, group in [("root", root), ("multi-memory", memory), ("wasm-3.0-initializers", const)]:
        for name, source in group.items():
            previous = choices.get(name)
            superseded = previous["superseded"] + [previous["source"]] if previous else []
            choices[name] = {"source": source, "family": family, "superseded": superseded}
    return choices


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory(source):
    text = source.read_text()
    return [
        {"source_command": i, "source_line": text.count("\n", 0, a) + 1,
         "sha256": digest(text[a:b].encode())}
        for i, (a, b) in enumerate(
            [(a, b) for a, b, depth in forms(text) if depth == 0], 1)
    ]


def prepare(suite, output, tool):
    suite, output = suite.resolve(), output.resolve()
    if output == suite or suite in output.parents:
        raise ValueError("output must not be inside the source testsuite")
    revision = subprocess.check_output(
        ["git", "-C", str(suite), "rev-parse", "HEAD"], text=True).strip()
    if revision != PIN:
        raise ValueError(f"testsuite must be pinned to {PIN}, got {revision}")
    choices = select_sources(suite)
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError("output directory must be empty")
    manifest = []
    for name, choice in sorted(choices.items()):
        source, destination = choice["source"], output / name
        raw = source.read_bytes()
        superseded = [{"source": str(p.relative_to(suite)), "sha256": digest(p.read_bytes()),
                       "commands": inventory(p),
                       "disposition": "superseded whole source version; not counted as passing commands"}
                      for p in choice["superseded"]]
        if choice["family"] == "root":
            destination.write_bytes(raw)
            text = raw.decode()
            commands = [(a, b) for a, b, depth in forms(text) if depth == 0]
            mapping = {
                "source_commands": len(commands), "retained_commands": len(commands),
                "deferred_text_commands": 0,
                "commands": [
                    {"source_command": i, "output_command": i,
                     "source_line": text.count("\n", 0, a) + 1,
                     "source_end_line": text.count("\n", 0, b) + 1,
                     "source_sha256": digest(text[a:b].encode())}
                    for i, (a, b) in enumerate(commands, 1)],
            }
        else:
            mapping = convert(tool, source, destination)
        manifest.append({
            "file": name, "family": choice["family"],
            "source": str(source.relative_to(suite)), "source_sha256": digest(raw),
            "output_sha256": digest(destination.read_bytes()),
            "supersedes_complete_files": superseded,
            "projection": mapping,
        })
    version = subprocess.check_output([tool, "--version"], text=True).strip()
    record = {
        "profile": "final-memory-extended-const",
        "scope": "root with complete official multi-memory and final Wasm 3 initializer replacements; not full Wasm 3",
        "testsuite": revision, "encoder": version,
        "precedence": ["root", "multi-memory", "wasm-3.0-initializers"],
        "files": manifest,
    }
    (output / "provenance.json").write_text(json.dumps(record, indent=2) + "\n")
    retained = sum(f["projection"]["retained_commands"] for f in manifest)
    deferred = sum(f["projection"]["deferred_text_commands"] for f in manifest)
    print(f"Prepared {len(manifest)} files; {retained} retained commands; "
          f"{deferred} explicitly mapped deferred text commands")
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", type=Path, default=Path("wast_testsuite"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--wasm-tools", default="wasm-tools")
    args = parser.parse_args()
    prepare(args.suite, args.output, args.wasm_tools)
