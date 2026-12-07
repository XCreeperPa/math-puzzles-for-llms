"""Merge individual problem Markdown files into a single collection Markdown file.

Reads the project title, author, and intro from README.md, combines all numbered
problem files under problems/ in numerical order (demoting headings by one level
outside fenced code blocks), and writes `<项目标题>.md` at the repository root.
"""
import argparse
import pathlib
import re


def parse_readme_header(readme_path: pathlib.Path):
    text = readme_path.read_text(encoding="utf-8")
    marker_match = re.search(
        r"<!--\s*PROBLEM_HEADER_START\s*-->(.*?)<!--\s*PROBLEM_HEADER_END\s*-->",
        text,
        flags=re.DOTALL,
    )
    if marker_match:
        block = marker_match.group(1).strip()
        lines = block.splitlines()
        title = None
        for line in lines:
            m = re.match(r"^#\s+(.+?)\s*$", line)
            if m:
                title = m.group(1)
                break
        if not title:
            raise RuntimeError(f"Could not find H1 title inside PROBLEM_HEADER block in {readme_path}")
        return title, block

    lines = text.splitlines()
    title = None
    header_lines = []
    for line in lines:
        if title is None:
            m = re.match(r"^#\s+(.+?)\s*$", line)
            if m:
                title = m.group(1)
                header_lines.append(line)
            continue
        if re.match(r"^##\s+", line):
            break
        header_lines.append(line)
    if not title:
        raise RuntimeError(f"Could not find H1 title in {readme_path}")
    while header_lines and not header_lines[-1].strip():
        header_lines.pop()
    return title, "\n".join(header_lines)


def demote_problem_md(text: str, number: int) -> str:
    out = []
    in_fence = False
    replaced_h1 = False
    for line in text.splitlines():
        if re.match(r"^\s*```", line):
            in_fence = not in_fence
            out.append(line)
            continue
        if not in_fence:
            m = re.match(r"^(#{1,5})(\s+)(.*)$", line)
            if m:
                hashes, space, heading = m.groups()
                if len(hashes) == 1 and not replaced_h1:
                    out.append(f"## {number}. {heading}")
                    replaced_h1 = True
                else:
                    out.append(f"#{hashes}{space}{heading}")
                continue
        out.append(line)
    return "\n".join(out).strip()


def merge_problems(root: pathlib.Path, output_path: pathlib.Path | None = None) -> pathlib.Path:
    title, header = parse_readme_header(root / "README.md")
    problems_dir = root / "problems"

    numbered = []
    for p in problems_dir.iterdir():
        if p.is_file() and p.suffix.lower() == ".md":
            m = re.match(r"^(\d+)-.+\.md$", p.name)
            if m:
                numbered.append((int(m.group(1)), p))
    numbered.sort(key=lambda item: (item[0], item[1].name))
    if not numbered:
        raise RuntimeError(f"No numbered problem Markdown files found in {problems_dir}")

    sections = [header]
    for num, p in numbered:
        sections.append("---\n\n" + demote_problem_md(p.read_text(encoding="utf-8"), num))

    target = output_path or (root / f"{title}.md")
    target.write_text("\n\n".join(sections) + "\n", encoding="utf-8")
    return target


def main():
    parser = argparse.ArgumentParser(description="Merge numbered problem Markdown files into one file.")
    parser.add_argument("--output", type=pathlib.Path, default=None, help="Optional output path.")
    args = parser.parse_args()

    root = pathlib.Path(__file__).resolve().parent.parent
    out = merge_problems(root, args.output)
    print(f"Generated merged Markdown: {out}")


if __name__ == "__main__":
    main()
