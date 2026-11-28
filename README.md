# Single-Exponential Bounds and Seven-Color Regimes for Strong Colorings of Intersecting Hypergraphs

**idyllic47 · November 28, 2026**  
[Paper (PDF)](paper/hypergraph_coloring.pdf) · [LaTeX source](paper/hypergraph_coloring.tex) · [Lean proof](HypergraphColoring.lean) · [Python scripts](scripts/) · [Repository URL](https://github.com/idyllic47/hypergraph-strong-coloring-lean4)

A coloring of a hypergraph is $c$-strong if every edge $e$ receives at least $\min(c,|e|)$ distinct colors. Let $\chi(t,c)$ denote the minimum number of colors sufficient to $c$-strong color every finite $t$-intersecting hypergraph. This preliminary paper and Lean 4 formalization treat the critical boundary $c=t+1$ introduced by [Blais, Weinstein, and Yoshida](https://doi.org/10.1017/S0963548313000515) and Problem 5.1 of [Hendrey, Illingworth, Kamčev, and Tan](https://arxiv.org/abs/2406.13402).

We establish an elementary, self-contained single-exponential bound $\chi(t,t+1)\le t+1+\lceil 12t(t+2)t^t/t!\rceil\le t+1+12t(t+2)4^t$ for all $t\ge 1$, an explicit unconditional bound $7\le\chi(3,4)\le 91$, ordered transversal reductions together with a Lean 4 formalization of Colucci and Gyárfás's five-color theorem $\chi(2,3)=5$, and sharp seven-color theorems for $3$-intersecting hypergraphs with $n\le 23$ or with every edge containing an edge of size at most $10$. The exact conjecture $\chi(3,4)=7$ and polynomial bounds on $\chi(t,t+1)$ remain open.

### Lean-verified results

All declarations below live in the namespace `HypergraphColoring`.

| Result | Module | Theorem |
|---|---|---|
| Extensional set-family equivalence, palette-image equivalence, transversal coloring, and $\chi(1,2)\le 3$ | [Core](HypergraphColoring/Core.lean) | `set_family_iff`, `palette_iff_image`, `transversal_colorable`, `chi_one_two_le_three` |
| Sharp lower bound $\chi_4(\binom{[9]}{6})=7$ | [Core](HypergraphColoring/Core.lean) | `binom96_intersecting`, `binom_9_6_not_6_colorable`, `binom96_seven_colorable` |
| Finite integer-weighted biased measure, monotonicity, complement coupling, $k$-fold intersection and union product bounds, finite palette counting | [FiniteBias](HypergraphColoring/FiniteBias.lean) | `weight_sum`, `section_decomposition`, `bias_mono`, `complement_coupling`, `intersection_product_bound`, `union_product_bound`, `exists_good_coloring_of_bad_sum_lt` |
| Left-shifting invariance, termination, greedy matching prefix excess, and first-hitting reflection bound | [Shifting](HypergraphColoring/Shifting.lean) | `shift_preserves_weight`, `shift_preserves_upset`, `shift_preserves_t_intersection`, `exists_fully_shifted`, `prefix_excess_ge`, `reflect_first_hit` |
| Simultaneous biased core: single $J$ ($|J|\le t$) with error $\le 6(t+2)p^{t+1}$ for all rational $0<p\le\frac{1}{8(t+2)}$ | [BiasedCore](HypergraphColoring/BiasedCore.lean) | `small_bias_core`, `small_bias_core_simultaneous` |
| Sharpened $p=3/91$ rational unshift bootstrap and $88$-color projection | [BiasedCore](HypergraphColoring/BiasedCore.lean) | `bootstrap_91_arithmetic`, `core_3_91`, `projection_3_88` |
| General single-exponential bound $\chi(t,t+1)\le t+1+\lceil 12t(t+2)t^t/t!\rceil\le t+1+12t(t+2)4^t$ ($t\ge 1$) | [BoundaryColoring](HypergraphColoring/BoundaryColoring.lean) | `boundaryColorBound_le_single_exp`, `chi_boundary_single_exponential` |
| Unconditional explicit bound $\chi(3,4)\le 91$ for all finite $3$-intersecting hypergraphs | [BoundaryColoring](HypergraphColoring/BoundaryColoring.lean) | `chi_three_four_le_91` |
| Colucci and Gyárfás Theorem 2 ($\chi(2,3)\le 5$) and ordered transversal deletion $\chi_{t+1}(\cH)\le \tau_j(\cH)+\chi(t-j,t-j+1)$ | [StructuralColoring](HypergraphColoring/StructuralColoring.lean) | `chi_two_three_le_five`, `ordered_transversal_bound` |
| Structural $t=3$ bounds: $\tau_1\le 1\Rightarrow 6$, $\tau_1\le 2\Rightarrow 7$, $\tau_2\le 5\Rightarrow 7$, minimal edge with 2-intersecting trace $\Rightarrow 6$ | [StructuralColoring](HypergraphColoring/StructuralColoring.lean) | `common_vertex_six_colorable`, `one_cover_two_seven_colorable`, `two_cover_five_seven_colorable`, `triple_inter_ge_two_six_colorable` |
| Sharp seven-color theorems: rank $\le 10$, every edge containing a subedge of size $\le 10$, and $n\le 23$ (arbitrary edge sizes) | [SevenCertificates](HypergraphColoring/SevenCertificates.lean) | `cell_bijection_of_same_signature`, `rank_at_most_ten`, `short_subedges_ten`, `at_most_twenty_three` |

Consequently, every counterexample to $\chi(3,4)=7$ must simultaneously satisfy $n\ge 24$, $\max_{e\text{ minimal}}|e|\ge 11$, $\tau_1(\cH)\ge 3$, $\tau_2(\cH)\ge 6$, $\tau_3(\cH)\ge 7$, and no inclusion-minimal edge having a $2$-intersecting trace family.

### Reproduction

Run from the directory containing `lakefile.toml` with PowerShell, Lean 4.36.0, ripgrep, Python (assertions enabled), and pdfLaTeX. The three pure-standard-library verification scripts require no external Python packages; optional search scripts (`search.py`, `pair_exterior_sprint.py`, `targeted_sprint.py`, `mixed_gap_audit.py`) use NumPy and OR-Tools CP-SAT. The source audit succeeds with no matches (`rg` exit code 1). Every printed axiom list must be a subset of `propext`, `Classical.choice`, `Quot.sound`.

~~~powershell
$env:PATH = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:PATH"
lake build
if ($LASTEXITCODE) { throw "lake build failed" }
$modules = 'Core','FiniteBias','Shifting','BiasedCore','BoundaryColoring','StructuralColoring','SevenCertificates'
foreach ($m in $modules) {
    lake env leanchecker --fresh "HypergraphColoring.$m"
    if ($LASTEXITCODE) { throw "leanchecker failed for $m" }
}
lake env leanchecker --fresh HypergraphColoring
if ($LASTEXITCODE) { throw "leanchecker failed for the root" }
rg --no-ignore -n '\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool)\b' -g '*.lean' HypergraphColoring HypergraphColoring.lean
if ($LASTEXITCODE -ne 1) { throw "unexpected source audit result" }
python -B scripts/biased_core_audit.py
python -B scripts/seven_certificate_replay.py
python -B scripts/trace_venn_sprint.py
1..2 | ForEach-Object {
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/hypergraph_coloring.tex
    if ($LASTEXITCODE) { throw "pdflatex failed" }
}
~~~

### Formalization and acknowledgments

The author thanks the Lean 4 developers. Mathematical derivation, manuscript preparation, and formalization were AI-assisted. The package uses only Lean 4.36.0 and its bundled `Std`, with zero external package dependencies, zero custom axioms, and zero `Lean.ofReduceBool` dependencies. All 93 public theorems are kernel-checked. Section 6 of the paper reports the separate auxiliary Python searches.

## 中文说明

若有限超图的顶点染色使每条边 $e$ 至少包含 $\min(c,|e|)$ 种不同颜色，则称该染色为 $c$ 强染色。记 $\chi(t,c)$ 为使所有有限 $t$ 相交超图都存在 $c$ 强染色的最少颜色数。本仓库包含初步论文与 Lean 4 形式化证明，针对 [Blais、Weinstein、Yoshida](https://doi.org/10.1017/S0963548313000515) 提出的临界边界参数 $c=t+1$ 与 [Hendrey、Illingworth、Kamčev、Tan](https://arxiv.org/abs/2406.13402) 第 5 节的 Problem 5.1。

### Lean 已验证结果

以下公开声明均位于命名空间 `HypergraphColoring`。

| 结果 | 模块 | 定理 |
|---|---|---|
| 集合族表示等价、颜色像等价、横截集染色与 $\chi(1,2)\le 3$ | [Core](HypergraphColoring/Core.lean) | `set_family_iff`, `palette_iff_image`, `transversal_colorable`, `chi_one_two_le_three` |
| 九点六元组紧下界 $\chi_4(\binom{[9]}{6})=7$ | [Core](HypergraphColoring/Core.lean) | `binom96_intersecting`, `binom_9_6_not_6_colorable`, `binom96_seven_colorable` |
| 有限自然数偏置权重、偏置单调性、互补耦合、独立交并乘积界与调色板计数 | [FiniteBias](HypergraphColoring/FiniteBias.lean) | `weight_sum`, `section_decomposition`, `bias_mono`, `complement_coupling`, `intersection_product_bound`, `union_product_bound`, `exists_good_coloring_of_bad_sum_lt` |
| 左移保持性、有限步终止、贪心匹配前缀差界与首达反射界 | [Shifting](HypergraphColoring/Shifting.lean) | `shift_preserves_weight`, `shift_preserves_upset`, `shift_preserves_t_intersection`, `exists_fully_shifted`, `prefix_excess_ge`, `reflect_first_hit` |
| 同时偏置核心定理：存在同一个核心 $J$（$|J|\le t$），对所有有理偏置 $0<p\le\frac{1}{8(t+2)}$ 满足遗漏质量不超过 $6(t+2)p^{t+1}$ | [BiasedCore](HypergraphColoring/BiasedCore.lean) | `small_bias_core`, `small_bias_core_simultaneous` |
| $p=3/91$ 精细逆移位有理数算术与 88 色投影 | [BiasedCore](HypergraphColoring/BiasedCore.lean) | `bootstrap_91_arithmetic`, `core_3_91`, `projection_3_88` |
| 一般边界单指数上界 $\chi(t,t+1)\le t+1+\lceil 12t(t+2)t^t/t!\rceil\le t+1+12t(t+2)4^t$（$t\ge 1$） | [BoundaryColoring](HypergraphColoring/BoundaryColoring.lean) | `boundaryColorBound_le_single_exp`, `chi_boundary_single_exponential` |
| 任意有限三相交超图的无条件上界 $\chi(3,4)\le 91$ | [BoundaryColoring](HypergraphColoring/BoundaryColoring.lean) | `chi_three_four_le_91` |
| Colucci 与 Gyárfás 五色定理（$\chi(2,3)\le 5$）及有序删除横截集界 $\chi_{t+1}(\cH)\le \tau_j(\cH)+\chi(t-j,t-j+1)$ | [StructuralColoring](HypergraphColoring/StructuralColoring.lean) | `chi_two_three_le_five`, `ordered_transversal_bound` |
| 三相交结构界：$\tau_1\le 1\Rightarrow 6$、$\tau_1\le 2\Rightarrow 7$、$\tau_2\le 5\Rightarrow 7$、存在二相交迹族的极小边 $\Rightarrow 6$ | [StructuralColoring](HypergraphColoring/StructuralColoring.lean) | `common_vertex_six_colorable`, `one_cover_two_seven_colorable`, `two_cover_five_seven_colorable`, `triple_inter_ge_two_six_colorable` |
| 最优七色子类：秩至多 10、每条边含至多 10 点子边，以及 $n\le 23$（任意边长） | [SevenCertificates](HypergraphColoring/SevenCertificates.lean) | `cell_bijection_of_same_signature`, `rank_at_most_ten`, `short_subedges_ten`, `at_most_twenty_three` |

由此可知，任何 $\chi(3,4)>7$ 的反例必须同时满足 $n\ge 24$、至少有一条大小不小于 11 的包含极小边、$\tau_1(\cH)\ge 3$、$\tau_2(\cH)\ge 6$、$\tau_3(\cH)\ge 7$，且不存在迹族为二相交的包含极小边。一般等式 $\chi(3,4)=7$ 与关于 $t$ 的多项式上界仍处于开放状态。

### 复现

在含有 `lakefile.toml` 的目录打开 PowerShell，依次执行上方 [Reproduction](#reproduction) 命令块。`lake build` 构建证明库并打印公理依赖。`leanchecker --fresh` 在独立检查环境中复核全部七个子模块与根模块。`rg` 扫描全部 Lean 源码，预期退出码为 1，匹配数为零。三条 Python 命令仅使用标准库，分别核验 91 色有理不等式、七色锚边证书回放与五色/有序删除检查。最后两轮 `pdflatex` 生成论文 PDF。

感谢 Lean 4 开发者。数学推导、论文撰写与形式化使用了 AI 辅助。Lean 库仅依赖随 Lean 4.36.0 提供的 `Std`，不含外部依赖，自定义公理与 `Lean.ofReduceBool` 计数均为零。
