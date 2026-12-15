from pathlib import Path
from pypdf import PdfReader, PdfWriter
import sys, shutil

def publish(build):
    root = Path(__file__).resolve().parents[1]
    out = root / "output/pdf"
    out.mkdir(parents=True, exist_ok=True)
    archive = root / "answers/XCreeperPa-LLM-math-appendix.zip"
    writer = PdfWriter(clone_from=build / "answers.pdf")
    writer.add_attachment(archive.name, archive.read_bytes())
    target = out / "XCreeperPa-LLM-math-reference.pdf"
    writer.write(target)
    assert PdfReader(target).attachments[archive.name] == [archive.read_bytes()]
    shutil.copyfile(build / "problems.pdf", out / "XCreeperPa-LLM-math-problems.pdf")

if __name__ == "__main__":
    publish(Path(sys.argv[1]))
