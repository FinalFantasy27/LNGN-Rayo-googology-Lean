# 集合论与模型论 Lean 依赖审计（2026-12-30）

## 1. 本次实际接通的基础

Mathlib v4.19.0，固定 Git commit c44e0c8ee63ca166450922a373c7409c5d26b00b。实际检出源码、下载 907 个缓存、以 Lean 4.19.0 运行 Core.lean 与 MathlibBridge.lean，退出码 0。

- Mathlib.ModelTheory.Syntax：Term、BoundedFormula、Formula、Term.equal、BoundedFormula.freeVarFinset。
- Mathlib.ModelTheory.Semantics：Term.realize、Formula.Realize、Formula.realize_imp、Formula.realize_equal、BoundedFormula.realize_ex。
- Mathlib.SetTheory.ZFC.Basic：ZFSet、ZFSet.mem_singleton；后者已直接用于 LNGN 源公式 x0∈c0。
- Mathlib.SetTheory.Cardinal.Regular：Cardinal.IsInaccessible（此版本是 definition，较新 master 改为 structure）。此处 Lean 元类型论中的基数与对象理论基数需要语义桥。
- Mathlib.SetTheory.ZFC.Rank：已有 rank。4.19.0 还没有当前 master 的 VonNeumann 文件；为了秩段阶段应单独升级或移植，勿无意更改本次已经编译的基线。

当前 Mathlib master 的审计快照（查询时 commit 511571d5831a62d5c8002741458bd74d6642916a，Lean v4.38.0-rc2）拥有：
- [Mathlib.SetTheory.ZFC.VonNeumann](https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/ZFC/VonNeumann.html) 的 ZFSet.vonNeumann : Ordinal → ZFSet；
- ZFSet.isTransitive_vonNeumann；
- ZFSet.vonNeumann_mem_of_lt、ZFSet.vonNeumann_mem_vonNeumann_iff；
- ZFSet.mem_vonNeumann：x∈V_o ↔ rank x<o；
- ZFSet.vonNeumann_strictMono。

这是本项目 U2/U3 和不可达秩段实例的精确原料。当前 master 的这些声明已查文档，未在本项目编译；不应将它们直接写成 4.19.0 的 imports。

## 2. MK：已读原始 PR 的 diff 与 API 状态

[Mathlib PR #47166](https://github.com/leanprover-community/mathlib4/pull/47166)，head e9f9c271d1b42bd74737e801493ec600ca052673；读取 GitHub API 显示 open, merged=false。不能假设主库已有模块。

新增 Mathlib/SetTheory/MorseKelley/Basic.lean（314 行）。真实声明：

- MorseKelley.Signature、Class、IsSet、classOf、union、inter、compl、pair、orderedPair；
- Model（Kelley I–IX，class comprehension 由 Lean predicates 表达，包含类替换和全局选择功能）；
- membersEquiv : Class σ ≃ Set {x : Class σ // IsSet x}；
- mem_powerset、ext 等。

用途：供应标准 MK 模型的类操作和公理接口。该文件定义并假定 Model 的条件，再推导类运算；没有由于此文件存在就自动构造出 LNGN 的 MK 或 MK+ 模型。要使用它，固定 PR 提交及相容 Mathlib，然后实际构造 Signature、逐字段证明 Model。已有声明和原始 diff 已查，未本地编译 PR。特别是 full-powerset 类模型在 worldly 奇异高度可能不满足类替换。

## 3. Forcing：比先前估计中更成熟的定理接口

[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)，固定审计 commit 15b46a0a8b8a241b2688bb234f55f6d3f7da11e8，Lean v4.37.0-rc1，Apache-2.0。通过 Github API 浏览 Forcing 目录，读取固定提交下相关 Lean 源码的 theorem 声明与若干证明入口。尤其 generalized partial-functions chain condition 与 closure、加子集、基数保持均有实际声明，故此前大规模重建 forcing 的估计可以显著下调。没有在当前 4.19.0 工具链编译这一大型外库。

### 3.1 Easton lemma 已有

文件 [Forcing/Cichon/Easton/Sequences.lean](https://github.com/DRMacIver/topology-by-example/blob/15b46a0a8b8a241b2688bb234f55f6d3f7da11e8/lean/TopologyByExample/Forcing/Cichon/Easton/Sequences.lean)。实际定理：

- TopologyByExample.Forcing.IsGeneric.easton_sequences：M : CTM，P,Q 地模型 forcing，P 为 HasCCC，Q 为 ClosedBelow κ，κ∈M、κ ordinal、ω∈κ，两个 generic。在 P 扩张再 Q 扩张之后，ShortSequences 保持。
- TopologyByExample.Forcing.IsGeneric.easton：Q 为 IsSigmaClosed，则 P CCC 后 Q 不增加实数（SameReals）。

这是具体已写证明的 Easton 引理。未找到整个任意 Easton 函数实现定理的确切声明，不能由上述结果推出库中已实现全部 Easton theorem。本项目实际上不要求完整 Easton。

### 3.2 广义 Cohen forcing 的最短依赖链

以下均已从固定提交源码读取接口，前缀 TopologyByExample.Forcing：

| 文件 | 真实声明 | 对本项目的用途与缺项 |
|---|---|---|
| Preservation/Closed.lean | ClosedBelow.of_partial_functions | 地模型中条件为 dom p ≤ μ 的部分函数且由反包含排序，则 ClosedBelow P (cardSuccIn M μ)；n≥1 时 μ=ℵ_{n-1} |
| 同上 | ClosedBelow.sequences | 闭性供应扩张无短序列；应用于 <ℵ_n 的幂集及低层基数 |
| Preservation/PartialFunctions.lean | hasKappaCC_of_partial_functions | **已读精确声明及证明入口**：μ 为无限基数，P(μ) 注入 μ⁺，值域 Y 注入 μ⁺，条件 dom p ≤ μ 且反包含排序，得到 μ⁺⁺-cc。其证明使用 hasInjectionIn_of_disagree，不需要 Δ-system。取 μ=ℵ_{n-1}、Y=2，给任意 n≥1 的 ℵ_{n+1}-cc。 |
| Preservation/KappaCC.lean | HasKappaCC、hasKappaCC_preserves_cardinals_ge | 正则 κ 的 κ-cc 保持 κ 及以上基数 |
| Preservation/AddSubsets.lean | hasInjectionIn_powersetIn_of_small_partial_functions | 条件 small dom、ν 不注入 μ，可以在扩张中把指定基数 λ 注入 P(ν)。直接给高处 GCH 失效的下界。 |
| AddOmegaTwo/Poset.lean | addOmega2Poset、addOmega2Poset_adds_kappa_subsets | 已具备 Add(ω2,λ) 的内部构造实例（不是仅实数 forcing） |
| AddOmegaTwo/ChainCondition.lean | addOmega2Poset_hasKappaCC_of_power | 在 ground PowerOneLeTwoIn 假设下给出 Add(ω2,λ) 的 ℵ3-cc；其证明调用 hasKappaCC_of_partial_functions |
| Cohen/Poset.lean | cohenPoset | n=0 可复用有限部分函数实例 |
| Preservation/GCH.lean | kappaCC_small_preserves_gchIn | 小 forcing、链条件、低层 short sequence 假设下的 GCH 保持。此定理要求整个 GCH 保持，不可直接用来证明目标层故意失效 |
| Preservation/PowerBounds.lean | ccc_aleph2_poset_cardinal_bounds | 已有特定 power upper-bound 入口，若需要 exact continuum value 可以参考 |
| Satisfaction/CodedFormulas.lean | codeFormula、codeFormula_injective、codedFormulas、formDepth、formOrder | 内部编码、单射、递归良基，可减少源 Formalise/MetaCode 的自建工作，但须证明编码翻译或另行对照 |
| Satisfaction/CodedFormulasDefinable.lean | IsCodedFormulas、isCodedFormulas_iff、IsFormDepth、IsFormOrder | 代码集合和深度/次序的内部可定义性；其 ZFFormula 表示与 LNGN 扩展语言不相同 |

目录还包含 Model、Definability、Satisfaction、Extension、Forces、Names、Cardinals、Combinatorics 等实际模块。它们支持单个扩张的证明路线；不能用目录名当定理。

**关键简化：** Rayo 的公式只要求首次 GCH 失效，不要求 2^ℵ_n=ℵ_{n+2} 的上界。只需证明 λ=ℵ_{n+2} 注入扩张的 P(ℵ_n)，相关基数保持，以及所有较低的幂集保持。可省去 exact continuum arithmetic 的 nice name 上界证明，甚至省去 Easton's lemma。n=0 走现成 Cohen CCC；n≥1 组合上述泛化部分函数接口。目标仅为一个统一的 n 参数化模型实例，不必实现 Easton support iteration。

剩余实质义务：
1. 在 CTM 中内部定义适合任意有限 n 的 Add(ℵ_n,ℵ_{n+2})，提供 ground closure 与链条件的输入；直接调用已查得的 hasKappaCC_of_partial_functions；核查传递公理、内部基数运算和全部输入的正式连接。
2. 将 ShortSequences 转换到较低幂集保持与低基数不被塌缩，调用高基数保持定理，证明首次失效点。
3. 使用现有 Satisfaction 模块把上述内部概念变成固定公式的实际满足关系。接入 Core.rayo_uniform_unbounded。
4. 建立 ground-model/CTM 存在性的明确相对一致性假设；避免从 Lean universe 构造的 ZFSet 直接冒称 ZFC 中的模型存在定理。

## 4. ZFLean、可构造宇宙、Flypitch

### ZFLean
[VTrelat/ZFLean](https://github.com/VTrelat/ZFLean)，审计时 main commit 6a59d39721c79a99417404cea6a4be26bc021968。Lean v4.33.0，lakefile.toml 指定 Mathlib v4.33.0。论文 [ZFLean: a framework for set-level mathematics in Lean](https://arxiv.org/abs/2604.24195)。核对了工具链、依赖配置及论文摘要；适合复用集合中的关系演算、自然数、函数，不等于已经给出任意秩段的对象理论模型。当前核心中无需额外依赖它；后续根据准确缺口选择。

### Constructible Universe
[05-02-07/lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe)，审计时 main commit 7f5a7d03d63d9769172f17350bbe8303996e5b53；Lean v4.33.0-rc1。读取 README 与 toolchain，项目声称导出 Constructible.Model.lCarrier_models_ZFC、Constructible.ContinuumFormula.modelsGCH_lCarrier、Constructible.MostowskiCollapse.condensation_of_elementary_isSuccLimit 等，另外描述 Skolem 反射、凝聚及内部可构造层级。它对 ground ZFC+GCH 和反射证明很有参考价值；这些声明取自作者 README，未独立编译或逐条核验源码。

### Flypitch / Lean 4 port
[flypitch/flypitch](https://github.com/flypitch/flypitch) 原版 README 给出 theorem independence_of_CH : independent ZFC CH_f，Lean 3.4.2，采用 Boolean-valued models；已查原项目文档。可参考其 Boolean 赋值、可靠性与模型构造。Lean 4 移植 [ianklatzco/flypitch/flypitch4](https://github.com/ianklatzco/flypitch/tree/master/flypitch4)，Lean v4.30.0-rc2（读取工具链），作者 [移植说明](https://klatz.co/blog/flypitch/)；此次未验证该移植的构建或公理。没有把 Flypitch 的 CH 独立性定理冒充任意高处 GCH 失效或完整 Easton 定理。

## 5. 技术决策

保留已经核验的 Lean 4.19.0 核心作为独立基线。后续分支采用所选 forcing 仓库的固定工具链 v4.37.0-rc1，或实际核对能共同满足依赖的更新版本；不一次性混装多个不相容的 Mathlib。保留各个工具链的实际公理输出和 commit。未完成的 forcing 和 MK 接合不得以额外 axioms 冒充完成。

优先顺序：原始公式编码语义 → 单自由变元修复的 U 模型/强度 → 广义 Cohen forcing 模型族 → MK/MK+ 精确解释和进一步比较。对已有 Lean 项目，先查精确声明的参数、输入、证明和依赖，再决定 import 或最小移植。
