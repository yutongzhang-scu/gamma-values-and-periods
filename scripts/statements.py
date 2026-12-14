"""Render the numbered article statements next to the checked Lean types."""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ARTICLE = "paper/Gamma_Values_AMS.tex"
CLAIMS = "GammaPeriods/Claims.lean"
OUTPUT = ROOT / "STATEMENTS.md"
ROW = re.compile(r"^\\begin\{(theorem|lemma|proposition|corollary)\}.*?^\\end\{\1\}", re.M | re.S)
PROOF = re.compile(r"^\\begin\{proof\}.*?^\\end\{proof\}", re.M | re.S)
TYPE = re.compile(r"^GammaPeriods\.Claims\.(\w+)\b.*?(?=^GammaPeriods\.Claims\.|\Z)", re.M | re.S)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def line(text, pos):
    return 1 + text.count("\n", 0, pos)


def fragment(text, match):
    return f"#L{line(text, match.start())}-L{line(text, match.end())}"


def render(transcript):
    tex, lean = read(ARTICLE), read(CLAIMS)
    bodies, proofs = list(ROW.finditer(tex)), list(PROOF.finditer(tex))
    types = list(TYPE.finditer(transcript))
    decls = list(re.finditer(r"^theorem (\w+)", lean, re.M))
    if not len(bodies) == len(proofs) == len(types) == len(decls) == 12:
        raise ValueError("Expected 12 statements, proofs, signatures and declarations")
    intro = """# 论文陈述与 Lean 类型逐条对读

[首页](README.md) · [证明范围](COVERAGE.md) · [外部输入](EXTERNAL_FACTS.md) · [Lean 输出](verification/claims.txt)

左起的链接依次定位原文、原文证明和 Lean 声明。每条先列出原始 TeX，再列出 Lean 的 `#check` 输出，包含隐式参数和外部输入。原文的两条主定理分别在第 6 节和第 5 节证明。打印器使用类型强制转换记号，例如 `↥` 表示把集合或子对象视作类型。

原文摘自 Yutong Zhang 与 Yaoran Yang 的 *Gamma values and the ring of periods*，[CC BY 4.0](paper/README.md)。排版、索引与 Lean 翻译为本项目新增内容。
"""
    result = [intro]
    for i, (stmt, sig, decl) in enumerate(zip(bodies, types, decls)):
        kind, sec, num = sig[1].split("_")
        if stmt[1] != kind or sig[1] != decl[1]:
            raise ValueError(f"Inconsistent entry {i}")
        if i < 2:
            label = "first" if i == 0 else "main"
            proof = next(p for p in proofs if r"\ref{" + label + "}" in p[0].splitlines()[0])
        else:
            proof = next(p for p in proofs if p.start() > stmt.end())
        result.append(f"""## {kind.capitalize()} {sec}.{num}

[原文]({ARTICLE}{fragment(tex, stmt)}) · [原文证明]({ARTICLE}{fragment(tex, proof)}) · [Lean 声明]({CLAIMS}#L{line(lean, decl.start())})

```tex
{stmt[0]}
```

```text
{sig[0].rstrip()}
```
""")
    return "\n".join(result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="Regenerate STATEMENTS.md")
    args = ap.parse_args()
    result = render(read("verification/claims.txt"))
    if args.write:
        OUTPUT.write_text(result, encoding="utf-8", newline="\n")
    elif not OUTPUT.exists() or result != read(OUTPUT):
        raise SystemExit("Statement comparison is out of date")
    print("PASS | 12 TeX statements and proof locations paired with Lean signatures")


if __name__ == "__main__":
    main()
