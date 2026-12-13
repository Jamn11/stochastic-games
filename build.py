"""Compile the manuscripts, test the examples and package the Lean sources."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile


root = Path(__file__).resolve().parent
out = root / "release"
out.mkdir(exist_ok=True)
checks = root / "certificates"


def expand(path):
    data = path.read_text(encoding="utf-8")
    pattern = re.compile(r"\\input\{([a-zA-Z0-9_-]+)\}")
    return pattern.sub(lambda m: expand(path.parent / (m[1] + ".tex")), data)


def build(src, name, base="uniform", standalone=True):
    data = expand(root / src / (base + ".tex"))
    if r"\input{" in data:
        raise ValueError("unresolved module reference")
    with tempfile.TemporaryDirectory(prefix="sg-paper-") as td:
        work = Path(td)
        tex = work / (name + ".tex")
        tex.write_text(data, encoding="utf-8")
        result = subprocess.run(
            ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", tex.name],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        if result.returncode:
            print(result.stdout[-3000:])
            result.check_returncode()
        log = tex.with_suffix(".log").read_text(errors="replace")
        for line in log.splitlines():
            if "Output written" in line:
                print(line)
            if any(s in line for s in ("Warning", "Overfull", "Underfull", "Missing character")):
                raise ValueError(line)
        files = []
        if standalone:
            for file in (tex, tex.with_suffix(".pdf")):
                path = out / file.name
                shutil.copyfile(file, path)
                files.append(path)
        shutil.copyfile(tex.with_suffix(".pdf"), root / src / (base + ".pdf"))
    return files


def main():
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    subprocess.run([sys.executable, "standalone.py", "--verify"], cwd=root,
                   env=env, check=True)
    subprocess.run([sys.executable, "-m", "unittest", "-v"], cwd=checks,
                   env=env, check=True)
    examples = subprocess.check_output([sys.executable, "examples.py"],
                                      cwd=checks, env=env, text=True)
    if examples != (checks / "results.txt").read_text():
        raise AssertionError("example output differs from saved results")
    files = build("general", "uniform-equilibrium-general")
    files += build("single", "uniform-equilibrium-quitting")
    build("lean/guide", "ProofGuide", base="ProofGuide", standalone=False)
    note = (root / "README.md").read_text().split("## Build and tests")[0]
    note = note.replace("general/uniform.pdf", "uniform-equilibrium-general.pdf")
    note = note.replace("single/uniform.pdf", "uniform-equilibrium-quitting.pdf")
    note += "## Sources\n\nEach TeX file stands alone. Compile it with latexmk -pdf. "
    note += "See certificates/README.md for Python, lean/README.md for the modular proofs "
    note += "and standalone/README.md for the single-file versions.\n"
    with ZipFile(out / "uniform-equilibrium.zip", "w", ZIP_DEFLATED) as zf:
        zf.writestr("README.md", note)
        for file in files:
            zf.write(file, file.name)
        for name in ("verify.py", "examples.py", "test_verify.py", "results.txt", "README.md"):
            zf.write(checks / name, "certificates/" + name)
        # Include the proof inputs, documentation and check transcripts.
        zf.write(root / "standalone.py", "standalone.py")
        for folder in ("lean", "standalone"):
            for directory, subdirs, filenames in os.walk(root / folder):
                subdirs[:] = sorted(d for d in subdirs if d not in {".lake", ".git", "__pycache__"})
                for name in sorted(filenames):
                    path = Path(directory) / name
                    if not path.is_file() or path.is_symlink():
                        continue
                    if path.suffix in {".lean", ".txt", ".md", ".py", ".sh", ".toml", ".json",
                                        ".pdf", ".tex", ".html", ".in"} or name in {
                            ".gitignore", "lean-toolchain", "LICENSE"
                    }:
                        zf.write(path, path.relative_to(root).as_posix())


if __name__ == "__main__":
    main()
