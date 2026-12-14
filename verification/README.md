# 验证记录

[首页](../README.md) · [逐节对照](../COVERAGE.md) · [外部输入](../EXTERNAL_FACTS.md) · [原稿及类型](../STATEMENTS.md)

## 复现步骤

从仓库根目录执行下列命令。环境需要 Git、elan 和 Python 3.10 以上，Python 脚本只使用标准库。

```sh
python3 scripts/check.py --hashes
lake exe cache get
python3 scripts/check.py --lean
```

Windows 可将 `python3` 换成 `py -3`。`--hashes` 用于核验发布版本，工作副本修改后请单独运行 `--lean`。`lake exe cache get` 下载第三方缓存，可省略。`--lean` 自动检查源文件、原稿编号、目录、文档相对链接和对读页，再依次执行下表中的命令。任一步失败都会以非零状态退出。

| 命令 | 本地结果 | 输出 |
| --- | --- | --- |
| `lake build` | 通过，144 个项目模块，含根模块 | [构建](build.txt) |
| `lake env lean Audit.lean` | 通过，5,318 个声明，含 3,055 个定理声明 | [公理审计](audit.txt) |
| `lake env lean Claims.lean` | 通过，12 条编号命题逐条打印公理与类型 | [命题类型](claims.txt) |
| `lake env lean Examples.lean` | 通过，22 个 `example` 以及补充类型检查 | [调用示例输出](examples.txt) |
| `lake env lean Inputs.lean` | 通过，列出外部条件与关键定义 | [接口展开](inputs.txt) |
| `lake env lean Replay.lean` | 通过，重放 5,316 个声明，单列 2 个编译器辅助项 | [内核重放](replay.txt) |

## 检查的含义

[Audit.lean](../Audit.lean) 遍历所有导入的 `GammaPeriods` 项目模块，通过 `Lean.collectAxioms` 收集每个声明的传递公理依赖。白名单为 `propext`、`Classical.choice`、`Quot.sound`。声明计数包含自动生成的条目，不能用作独立数学命题数量。另由 [check.py](../scripts/check.py) 对源文件做关键词检查。结果没有发现 `sorry`、`admit`、自设 `axiom` 或 `native_decide`。

[Replay.lean](../Replay.lean) 在不导入项目的环境中读取已构建的项目模块，调用 Lean 自带的 `Kernel.Environment.replay` 重新检查。它以 mathlib 与 Lean 为基础，核对重名声明、排除新增公理并确认重放后每个名字可查。按 Lean 内核重放的约定，编译器生成的两个 `_unsafe_rec` 递归执行辅助项单独列出。它们对应 `Fermat.covers` 和 `Transport.Word.space`。这些项仍在公理审计范围内。重放使用同一个 Lean 内核。

[statements.py](../scripts/statements.py) 将固定版本 TeX 中的 12 条陈述和证明位置同 [Claims.lean](../Claims.lean) 的输出配对。若主动更新签名，请先复核类型并更新 `verification/claims.txt`，再运行 `python3 scripts/statements.py --write`。自动配对检查编号、名字和快照的一致性。论文含义和几何输入的充分性仍需数学复核。

## 环境和日志来源

本地验证日期为 2026-12-14。使用 Windows x86_64，Lean 4.34.1，提交 `5045d0056413266e57c625dcd7c365b10e377c52`，Lake 5.0.0-src+5045d00，Python 3.13.5。mathlib 固定在 `d13f23b723b8a846827a245b89c10fc7d3f11612`。本地核对了 [manifest](../lake-manifest.json) 中全部 9 个依赖的 Git 提交。

发布前在独立目录分两个阶段重建。初始目录只复用第三方依赖及其缓存，没有本项目的编译产物。第一阶段编译 141 个子模块与根模块。第二阶段加入 `ExactPower`、`Scaling` 和最终检查文件，使用 `scripts/check.py --lean` 编译新增模块，重建根模块并执行五项检查。构建日志按阶段保留，覆盖发布版的全部模块。

另在临时副本中模拟缺少源码、删去导入、修改命题编号、插入 `sorry`、破坏文档链接、修改原稿和校验值不符。这些测试均以非零状态退出。恢复文件后校验通过。

记录来自本地命令的标准输出，文本统一为 UTF-8 与 LF。构建日志中作业数包含第三方依赖和缓存命中。`#print` 所见的 `⋯` 是 Lean 对证明项的默认省略，定义可在源码中查看。项目不分发任何编译缓存。已配置 [GitHub Actions](../.github/workflows/lean.yml)，尚未在 GitHub 托管环境执行。
