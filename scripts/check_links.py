"""Check local Markdown links and match paper guides to their Lean tests."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\[([^\]]+)\]\(([^ )]+)\)")
DECL = re.compile(r"^(?:theorem|lemma|def|structure|alias|abbrev)\s+([\w.']+)")
errors = []
links = 0
result_links = set()
guide_links = set()

docs = [ROOT / "README.md", *(ROOT / "docs").rglob("*.md"), *(ROOT / "NLQC").rglob("*.md")]
for doc in sorted(docs):
    rel = doc.relative_to(ROOT)
    names = set()
    content = doc.read_text(encoding="utf-8")
    for label, url in LINK.findall(content):
        if url.startswith(("https://", "http://")):
            continue
        links += 1
        path, _, anchor = url.partition("#")
        target = (doc.parent / path).resolve()
        if not target.is_relative_to(ROOT) or not target.exists():
            errors.append(f"{rel}: missing local target {url}")
            continue
        if target.suffix != ".lean" or not anchor:
            continue
        lines = target.read_text(encoding="utf-8").splitlines()
        number = int(anchor[1:]) if re.fullmatch(r"L\d+", anchor) else 0
        decl = DECL.match(lines[number - 1]) if 1 <= number <= len(lines) else None
        if not decl or decl[1] != label.strip("`"):
            errors.append(f"{rel}: expected {label} at {url}")
            continue
        names.add(decl[1])
        if rel == Path("docs/RESULTS.md"):
            result_links.add((target.relative_to(ROOT), anchor))
        elif rel.parent == Path("docs/sources"):
            guide_links.add((target.relative_to(ROOT), anchor))

    if rel.parent == Path("docs/sources"):
        test = ROOT / "NLQCTests/Papers" / f"{doc.stem}.lean"
        if not test.is_file():
            errors.append(f"{rel}: missing test {test.name}")
            continue
        if f"`lake build NLQCTests.Papers.{doc.stem}`" not in content:
            errors.append(f"{rel}: missing build command for {test.name}")
        audits = re.findall(r"^#audit (.+)$", test.read_text(encoding="utf-8"), re.M)
        checked = {name.split(".")[-1] for audit in audits for name in audit.split()}
        if not names or names - checked:
            errors.append(f"{rel}: check linked declarations in {test.name} {sorted(names - checked)}")

for path, anchor in sorted(result_links - guide_links):
    errors.append(f"docs/RESULTS.md: add {path}#{anchor} to a paper guide and its Lean test")

if errors:
    sys.exit("\n".join(errors))
print(f"Checked {links} local documentation links.")
