"""Pack the pdfLaTeX source and ancillary data. Run with --check to compare.

Needs Python 3.10+ (standard library only). No figure generator, notebook,
expanded integer, or Lean installation is needed to build the manuscript.
"""
from argparse import ArgumentParser
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

paper = Path(__file__).resolve().parent
root = paper.parent
main = "quartic77.tex"
archive = root / "quartic77-arxiv.zip"
metadata = paper / "metadata.txt"


def read_text(path):
    return path.read_text(encoding="utf-8").encode("utf-8")


def inputs():
    # Include only sources reachable from the root file, and the four data files.
    files = {}
    todo = [main]
    while todo:
        name = todo.pop()
        if name in files:
            continue
        if not re.fullmatch(r"[\w-]+\.(tex|pdf)", name):
            raise ValueError(name)
        if name.endswith(".pdf"):
            files[name] = (paper / name).read_bytes()
        else:
            src = read_text(paper / name)
            files[name] = src
            for sub in re.findall(r"\\input\{([^}]+)\}", src.decode()):
                todo.append(sub if sub.endswith(".tex") else sub + ".tex")
            todo.extend(re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", src.decode()))
    for name in ("input.json","center.json","integer77.csv","cycles77.csv"):
        files["anc/" + name] = read_text(root/"verification"/name)
    return files


def meta(files):
    tex = files[main].decode()
    title = re.search(r"\\newcommand\{\\papertitle\}\{(.*)\}", tex)[1]
    author = re.search(r"\\newcommand\{\\byline\}\{(.*)\}", tex)[1]
    intro = files["introduction.tex"].decode()
    body = intro.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0]
    abstract = " ".join(body.split())
    front = ["Title",title,"","Authors",author,"","Abstract",abstract,"",
             "Primary category","math.DS","","MSC2020","34C07 (primary), 34C05 (secondary)","",
             "Comments","Two figures. The inputs and both cycle catalogs are ancillary files. "
             "The proof of the exact count in Lean and the interval verification code are at "
             "https://github.com/agerko1729/hilbert-16-examples/tree/quartic77-v1/quartic77 . "
             "The manuscript discloses the use of OpenAI Codex."]
    return ("\n".join(front)+"\n").encode()


def run(check):
    files = inputs()
    if not check:
        metadata.write_bytes(meta(files))
        with ZipFile(archive,"w") as z:
            for name,content in sorted(files.items()):
                entry = ZipInfo(name,date_time=(2026,12,17,0,0,0))
                entry.create_system = 3
                entry.external_attr = 0o100644 << 16
                z.writestr(entry,content,compress_type=ZIP_DEFLATED,compresslevel=9)
    if read_text(metadata) != meta(files):
        raise ValueError("Title, byline, abstract or comments differ from metadata")
    with ZipFile(archive) as z:
        if z.namelist() != sorted(files):
            raise ValueError("The package file list differs from the sources")
        for name,content in files.items():
            if z.read(name) != content:
                raise ValueError("Packaged file differs: " + name)
    print(f"{len(files)} source and ancillary files verified. Main file: {main}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="verify without writing")
    run(parser.parse_args().check)
