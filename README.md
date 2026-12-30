# LNGN and Model-Relative Large Numbers

### Henkin Repairs, Consistency Strength, Set-Theoretic Reflection, and Rayo Functions

[![Lean 4](https://img.shields.io/badge/Lean-4-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-supported-purple)](https://github.com/leanprover-community/mathlib4)
[![Research](https://img.shields.io/badge/Research-Formal%20Logic%20%7C%20Set%20Theory-blue)]()

**Project maintainer:** [FinalFantasy27](https://github.com/FinalFantasy27/)

This project investigates the mathematical foundations of LNGN (巨大数庭園数, Large Number Garden Number), including an inconsistency in its original Henkin diagonal construction, two consistent repairs, their exact relative consistency strengths, and the dependence of the resulting large numbers on model interpretations and Henkin witnesses.

A second direction develops model-relative Rayo functions. It establishes that one fixed first-order formula can define arbitrarily large standard natural numbers across suitable set-theoretic models, with a Lean-verified forcing construction.

---

# Main Results

The project has established the following results.

## 1. Inconsistency of the original LNGN Henkin schema

Under the unrestricted free-variable reading of the original Henkin schema, the formula

```math
P(x,y)\equiv x=y
```
requires one fixed Henkin witness to equal every element of the domain.

Consequently, the original theory has no model.

## 2. Two consistent Henkin repairs

Two alternatives are developed:

- $`T_{\min}`$: restrict Henkin formulas to exactly one free variable, the variable being witnessed.
- $`T_{\mathrm{par}}`$: allow arbitrary additional free variables and make the witness depend on their assigned values.

Both repairs admit consistency constructions.

## 3. Exact consistency-strength hierarchy

Define

```math
W=\mathrm{ZFC}+
\text{arbitrarily high worldly heights (a proper class of worldly cardinals)},
```
```math
E=\mathrm{ZFC}+
\text{arbitrarily high elementary rank-segment pairs (a proper class of otherworldly cardinals)},
```
```math
D=\mathrm{ZFC}+
\text{arbitrarily high rank segments carrying an expanded ZFC structure with truth and global choice},
```
and

```math
I=\mathrm{ZFC}+
\text{there exists a strongly inaccessible cardinal}.
```
The principal consistency results are

```math
\boxed{
W<_{\mathrm{cons}}E
\equiv_{\mathrm{cons}}T_{\min}
<_{\mathrm{cons}}D
\equiv_{\mathrm{cons}}T_{\mathrm{par}}
<_{\mathrm{cons}}I.
}
```
## 4. Parameterized Henkin witnesses recover truth and global choice

For every pure set-theoretic formula $`\varphi(\vec a)`$, define

```math
Q_\varphi(x,\vec a)=
(\varphi(\vec a)\land x=1)
\lor
(\neg\varphi(\vec a)\land x=0).
```
The parameterized Henkin principle gives

```math
\varphi(\vec a)
\iff
\Theta(\ulcorner Q_\varphi\urcorner,i,\vec a)=1.
```
This defines a uniform first-order truth predicate for the pure membership language. The formula $`x\in a`$ similarly yields a global choice function.

Both constructions have Lean-verified first-order semantic cores.

## 5. Model-relative Rayo unboundedness

A fixed formula stating that GCH first fails at $`\aleph_x`$ can uniquely define any prescribed standard natural number in a suitable forcing extension.

Thus, for a fixed sufficient formula-length budget $`k`$,

```math
\boxed{
\forall n\in\mathbb N\;
\exists M_n\;
R_{M_n}(k)>n.
}
```
The forcing construction, fixed formula, and resulting uniform unboundedness theorem have been connected to actual Lean formalizations.

## 6. Model dependence of repaired LNGN

The original LNGN construction depends on the interpretations of additional symbols and Henkin witnesses.

For the specified admissible model classes, these interpretations can be varied to make the resulting tenfold iterated function arbitrarily large.

Consequently, the repaired construction does not determine a single model-independent numerical value without further normalization.

---

# 1. The Original LNGN Construction

## 1.1. Original sources

The principal original source is:

P進大好きbot (2018), **New Large Number beyond MK set theory**.

- [Original Japanese LNGN proposal](https://googology.fandom.com/wiki/User_blog:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/New_Large_Number_beyond_MK_set_theory)
- [Googology Wiki](https://googology.fandom.com/wiki/Main_Page)

The original proposal also refers to the author's earlier discussion of first-order theories extending higher-order set theory.

The Japanese manuscript is the principal source for the detailed language definitions, formula coding, Henkin construction, and large-number function.

## 1.2. Outer and inner languages

The original construction uses an outer language

```math
L_{\mathrm{out}}=\{\in,U\}.
```
The symbol $`U`$ describes a hierarchy of internal structures:

```math
U(\alpha).
```
The inner language contains:

- Membership $`\in`$.
- The hierarchy symbol $`U`$.
- A Henkin witness symbol $`\Theta`$.
- Countably many additional constants $`c_i`$.
- Additional function symbols $`f_{a,i}`$.
- Additional relation symbols $`r_{a,i}`$.

The inner language has its own formula coding and satisfaction relation.

The outer theory includes separation and replacement schemes allowing formulas involving $`U`$.

The internal structures are required to satisfy three main conditions.

### U1. Internal set theory and Henkin witnesses

Each $`U(\alpha)`$ has an internal domain carrying an expanded ZFC structure.

The internal theory includes the relevant additional symbols and Henkin witness axioms.

### U2. Coherence of the hierarchy

At a later stage $`\alpha`$, the internal interpretation of earlier stages agrees with their previously constructed values:

```math
U^\alpha(\beta)=U(\beta)
\qquad(\beta<\alpha).
```
This makes the hierarchy coherent.

### U3. Internal domain and membership

The domain and membership relation of each internal structure are required to provide the prescribed set-theoretic interpretation.

In the rank-model constructions used in this project, the domain is a rank segment $`V_\kappa`$ with its actual membership relation.

## 1.3. The original Henkin principle

Let $`P`$ be a formula not containing $`\Theta`$, and let $`x_i`$ be the variable to be witnessed.

The intended Henkin condition is schematically

```math
\exists x_i\,P
\longrightarrow
P[\Theta(\ulcorner P\urcorner)/x_i].
```
In the original unrestricted version, the formula may contain other free variables, but the witness does not depend on their values.

This leads to the inconsistency described below.

## 1.4. The equality-parameter contradiction

Take

```math
P(x_1,x_2)\equiv x_1=x_2.
```
For every $`y`$,

```math
\exists x(x=y).
```
The Henkin instance therefore requires

```math
\Theta(\ulcorner P\urcorner)=y
```
for every $`y`$ in the domain.

Hence

```math
\forall y\;
\Theta(\ulcorner P\urcorner)=y.
```
Internal ZFC supplies at least two distinct objects, giving a contradiction.

Therefore

```math
\boxed{T_{\mathrm{original}}\vdash\bot}
```
under the literal unrestricted schema.

The contradiction is already present in the internal Henkin condition; U2 and U3 play no role in deriving it.

---

# 2. Two Henkin Repairs

## 2.1. Single-free-variable repair

Define $`T_{\min}`$ by restricting Henkin formulas to those satisfying

```math
\mathrm{FV}(P)=\{x_i\},
```
with $`P`$ containing no occurrence of $`\Theta`$.

The witness principle becomes

```math
\exists x_i\,P(x_i)
\longrightarrow
P(\Theta(\ulcorner P\urcorner)).
```
The equality counterexample is excluded because $`x_1=x_2`$ has two free variables.

For each admissible formula code, a witness can be selected from its definable solution set. This yields a model satisfying the repaired Henkin condition.

## 2.2. Parameterized Henkin repair

Define $`T_{\mathrm{par}}`$ by allowing additional free variables and making the witness depend on their assignments:

```math
\exists x_i\,P(x_i,\vec y)
\longrightarrow
P\bigl(
\Theta(\ulcorner P\urcorner,i,\vec y),
\vec y
\bigr).
```
The formula code, witnessed variable index, and parameter tuple form the input key.

For the equality formula,

```math
P(x,y)\equiv x=y,
```
the repaired condition gives

```math
\Theta(\ulcorner P\urcorner,i,y)=y.
```
Every parameter assignment receives its own witness. The equality contradiction disappears.

The parameterized construction recovers the usual Skolem witness mechanism while retaining the original restriction that the witnessed formula must not contain $`\Theta`$.

## 2.3. Truth-predicate recovery

For a pure set-theoretic formula $`\varphi(\vec a)`$, define

```math
Q_\varphi(x,\vec a)=
(\varphi(\vec a)\land x=1)
\lor
(\neg\varphi(\vec a)\land x=0).
```
Exactly one object satisfies this formula:

```math
\begin{cases}
x=1,&\varphi(\vec a),\\
x=0,&\neg\varphi(\vec a).
\end{cases}
```
The parameterized Henkin witness is therefore unique, and

```math
\mathrm{Tr}_\kappa(\ulcorner\varphi\urcorner,\vec a)
\iff
\Theta(\ulcorner Q_\varphi\urcorner,i,\vec a)=1.
```
This defines the satisfaction relation for the pure membership language.

The construction is uniform in formula codes and assignments. It does not define truth for the expanded language containing $`\Theta`$.

## 2.4. Global choice recovery

Apply the parameterized Henkin principle to

```math
P(x,a)\equiv x\in a.
```
For every nonempty set $`a`$, the resulting witness belongs to $`a`$.

Thus

```math
C(a)=\Theta(\ulcorner x\in a\urcorner,i,a)
```
defines a global choice function, with a fixed default value on the empty set.

The recovered truth predicate and choice function are uniformly definable in the expanded structure. Consequently, separation and replacement remain valid even in formulas containing both symbols.

---

# 3. Consistency Strength of the Two Repairs

## 3.1. The reflection theory E

Define

```math
\begin{aligned}
E=\mathrm{ZFC}+\forall\gamma\in\mathrm{Ord}\;
\exists\delta,\kappa\in\mathrm{Ord}\;(&
\gamma<\delta<\kappa\\
&\land V_\delta\prec V_\kappa\\
&\land V_\kappa\models\mathrm{ZFC}).
\end{aligned}
```
The relation

```math
V_\delta\prec V_\kappa
```
means that the two rank structures agree on every first-order formula and every assignment from $`V_\delta`$.

The principle requires such elementary rank-segment pairs above every ordinal.

### Consistency theorem

```math
\boxed{
\mathrm{Con}(T_{\min})
\iff
\mathrm{Con}(E).
}
```
The forward construction extracts elementary rank segments from the repaired LNGN hierarchy.

The reverse construction uses E to build the coherent hierarchy $`U(\alpha)`$, with Henkin witnesses selected from lower elementary rank segments.

This gives an exact pure set-theoretic characterization of the consistency strength of the single-free-variable repair.

## 3.2. The theory D

For a rank $`V_\kappa`$, let $`H(\kappa)`$ assert:

1. $`V_\kappa\models\mathrm{ZFC}`$.
2. The full first-order satisfaction relation $`\mathrm{Tr}_\kappa`$ for $`(V_\kappa,\in)`$ is coded as a set.
3. A set-coded global choice function $`C`$ exists.
4. The expanded structure

```math
(V_\kappa,\in,\mathrm{Tr}_\kappa,C)
```
satisfies all expanded ZFC instances, including separation and replacement with both additional predicates.

Define

```math
D=\mathrm{ZFC}+
\forall\gamma\in\mathrm{Ord}\;
\exists\kappa>\gamma\;H(\kappa).
```
### Parameterized consistency theorem

```math
\boxed{
\mathrm{Con}(T_{\mathrm{par}})
\iff
\mathrm{Con}(D).
}
```
The forward direction recovers truth and choice in every sufficiently high internal rank structure.

The reverse direction uses the expanded truth predicate and choice function to construct the parameter-dependent Henkin witness function and the entire coherent hierarchy.

## 3.3. Comparison of the two repairs

The comparison is settled by the following theorem:

```math
\boxed{
W<_{\mathrm{cons}}E
\equiv_{\mathrm{cons}}T_{\min}
<_{\mathrm{cons}}D
\equiv_{\mathrm{cons}}T_{\mathrm{par}}
<_{\mathrm{cons}}I.
}
```
Here:

- $`W`$ is ZFC plus arbitrarily high worldly heights.
- $`E`$ is the elementary rank-segment reflection theory.
- $`D`$ is the expanded truth-and-choice reflection theory.
- $`I`$ is ZFC plus an inaccessible cardinal.

The first repair has exactly the consistency strength of E.

The parameterized repair has exactly the consistency strength of D.

The parameterized version is strictly stronger in consistency strength because its uniform parameter dependence recovers an expanded ZFC structure with a truth predicate and global choice. These resources yield elementary rank segments of arbitrary height.

A strongly inaccessible cardinal supplies an upper bound for both repairs.

Neither repair requires a proper class of inaccessible cardinals.

---

# 4. The Original LNGN Large-Number Function

## 4.1. The definability function

The original Japanese manuscript defines a hierarchy of ordinal indices using

```math
\mathrm{CNF}:\mathbb N\longrightarrow\varepsilon_0.
```
Its function $`f`$ counts distinct natural numbers that are uniquely definable in selected internal structures under a finite coding budget.

For an external model $`M`$, write

$$
D_M(n)=
\left\{
m\in\mathbb N\;\middle|\;
\exists i<n\;\exists P\,
\left(
\mathrm{MetaCode}(P)<n
\land
U(\mathrm{CNF}(i))
\text{ uniquely defines }m
\right)
\right\}.
$$
The same number is counted only once, even when several formula-stage pairs define it.

Then

```math
f_M(n)=\sum_{m\in D_M(n)}m.
```
Uniqueness is evaluated over the entire internal domain, using the prescribed natural-number representation.

## 4.2. Iteration

The original construction iterates this function ten times, starting from the specified initial input

```math
N_0=10\uparrow^{(10)}10.
```
Schematically,

```math
\boxed{
\mathrm{LNGN}_M=f_M^{\,10}(N_0).
}
```
The original coding conventions and formula budgets are retained in the formal analysis.

## 4.3. Dependence on additional constants

The original language includes additional symbols such as $`c_i`$, $`f_{a,i}`$, and $`r_{a,i}`$.

Their interpretations can influence which natural numbers are definable within a given budget.

For example, choose

```math
c_0=\{N\}.
```
Then the short formula

```math
x\in c_0
```
uniquely defines $`N`$.

The original encoding of the relevant symbols gives a code below the initial budget $`N_0`$.

Consequently, varying the interpretation of $`c_0`$ can make $`f_M(N_0)`$ arbitrarily large.

The same effect can be obtained through the Henkin witness function by assigning an arbitrary natural number to the witness for a fixed tautological formula.

## 4.4. Tenfold unboundedness

For any prescribed $`N`$, choose the witness or additional constant interpretation so that the fixed definable value is at least $`N`$, with $`N`$ also exceeding the initial budget.

Then

```math
f_M(n)\geq N
```
for every subsequent iterate input $`n`$.

Induction yields

```math
f_M^{\,r}(N_0)\geq N
```
for every positive integer $`r`$, in particular

```math
\boxed{
\forall N\in\mathbb N\;
\exists M\;
\mathrm{LNGN}_M>N.
}
```
The complete hierarchy is rebuilt after changing its initial interpretation, preserving U2.

Thus the repaired construction has no uniform finite upper bound across the specified admissible model class.

---

# 5. Model-Relative Rayo Functions

## 5.1. Standard Rayo function

Rayo's original construction uses the standard intended interpretation of first-order set theory.

For a finite formula-length budget $`k`$, let

```math
R(k)=
1+\max\{n:
n\text{ is uniquely definable by an admissible formula of length }\leq k\}.
```
The original Rayo number uses a googol-sized symbol budget, subject to the precise conventions of the Big Number Duel.

See the original source in the references.

## 5.2. Model-relative definition

For a specified model $`M`$, define

```math
R_M(k)=
1+\max\{n\in\mathbb N:
M\models
\text{some admissible formula of length }\leq k
\text{ uniquely defines }n\}.
```
Formula syntax, formula length, and the natural numbers being considered are external and standard. Satisfaction is evaluated in $`M`$.

The project distinguishes external formula syntax from internal formula codes, particularly for nonstandard models.

## 5.3. A fixed formula defining arbitrary natural numbers

Consider

```math
\varphi(x):
\quad
\text{GCH first fails at }\aleph_x.
```
For each standard $`n`$, generalized Cohen forcing constructs a model $`M_n`$ such that

```math
M_n\models
\forall x\in\omega\;
\bigl(\varphi(x)\leftrightarrow x=\bar n\bigr).
```
The same formula therefore uniquely defines different standard natural numbers in different models.

If $`k`$ is any sufficient finite formula-length budget, then

```math
\boxed{
\forall n\in\mathbb N\;
\exists M_n\;
R_{M_n}(k)>n.
}
```
This establishes model-relative unboundedness for a fixed formula.

## 5.4. Lean verification

The forcing development uses the existing Lean library:

[DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example/tree/15b46a0a8b8a241b2688bb234f55f6d3f7da11e8/lean/TopologyByExample/Forcing)

The fixed formula has a verified syntax-tree node count of 4619.

The formalization connects:

- Generalized Cohen forcing.
- The first-failure-of-GCH property.
- A concrete first-order formula.
- Its unique realization in the forcing extensions.
- Uniform unboundedness of the model-relative Rayo function.

The forcing and Rayo theorems have been compiled, with the final results audited against the Lean kernel.

---

# 6. MK and MK+ Interpretations

The original LNGN proposal discusses interpretations into class theories, including MK and an extension denoted MK+.

For the standard full-subset class domain,

```math
(V_\kappa,\mathcal P(V_\kappa)),
```
the corresponding full-class MK interpretation is available precisely when $`\kappa`$ is strongly inaccessible, under the standard formulation used here.

Both repaired LNGN theories have models whose outer set universe contains no strongly inaccessible cardinal.

Consequently, the standard full-subset interpretation cannot be obtained uniformly from either repaired theory.

When a sufficiently high strongly inaccessible cardinal is added, the standard MK interpretation is available.

The additional MK+ witness axioms require the original auxiliary constants and formulas to be translated and checked individually. The original proposal introduces these through its extended coding construction.

---

# 7. Lean Formalization

## 7.1. Infrastructure

The project builds on:

- [Lean 4](https://lean-lang.org/)
- [Mathlib](https://github.com/leanprover-community/mathlib4)
- [ZFLean](https://github.com/VTrelat/ZFLean)
- [DRMacIver/topology-by-example](https://github.com/DRMacIver/topology-by-example)
- [Googology Lean](https://github.com/koteitan/googology-lean)

The forcing development uses:

- Lean 4.37.0-rc1
- Mathlib commit `d747d5237e0ed5c590edf2e8a9bf17702373c0a4`
- `topology-by-example` commit `15b46a0a8b8a241b2688bb234f55f6d3f7da11e8`

## 7.2. Verified results

| Result | Mathematical status | Lean status |
|---|---|---|
| Original Henkin equality contradiction | Proved | Semantic core verified |
| Single-variable Henkin witness existence | Proved | Verified |
| Parameterized Henkin witness existence | Proved | Verified |
| Parameterized equality repair | Proved | Verified |
| Recovery of pure first-order truth | Proved | Verified |
| Recovery of global choice | Proved | Verified |
| E-based consistency-strength characterization | Mathematical proof complete | Core reflection lemmas verified |
| D-based consistency-strength characterization | Mathematical proof complete | Truth-and-choice semantic core verified |
| LNGN finite definability and summation lemmas | Proved | Verified |
| LNGN witness and constant dependence | Proved | Core lemmas verified |
| LNGN tenfold model-relative unboundedness | Proved under the stated model constructions | Core iteration and semantic lemmas verified |
| Generalized Cohen first-failure construction | Proved | Verified |
| Fixed Rayo formula | Proved | Verified |
| Model-relative Rayo unboundedness | Proved | Verified |

## 7.3. Verification boundary

The complete object-language encoding of the original LNGN construction remains distinct from the verified mathematical and semantic cores.

In particular, the following formalization work remains:

- A uniform Lean implementation of the original two-level syntax and Gödel coding.
- Full deep embedding of U1–U3 and their internal satisfaction relations.
- A complete Lean formalization of the mathematical equiconsistency reductions.
- A full Lean translation of the original MK+ auxiliary witness axioms.

The mathematical consistency proofs and the verified first-order semantic components are already established.

---

# 8. Contributors and Acknowledgements

**Project maintainer: [FinalFantasy27](https://github.com/FinalFantasy27/)**

The project involves mathematical analysis, reconstruction and review of the original LNGN proposal, development of the Henkin repairs, consistency-strength arguments, and Lean formalization.

The maintainer's contributions include:

- Reviewing the original LNGN construction and its definitions.
- Analyzing the original Henkin inconsistency.
- Developing the single-variable and parameterized repairs.
- Reviewing mathematical proofs and their formalization.

---

# 9. Remaining Research Problems

The following questions remain after the results established above.

## LNGN and Henkin constructions

1. Can the entire original LNGN syntax, including CNF, MetaCode, Code, and the formula-budget construction, be formalized as one uniform Lean development?
2. Can the complete U1–U3 consistency constructions be deep-embedded and kernel-verified?
3. What is the exact minimum value of the original iterated function over a precisely specified class of admissible interpretations?
4. Which normalization principles yield a canonical model-independent LNGN variant?

## Rayo and model-relative definability

5. How do model-relative Rayo functions behave under elementary embeddings?
6. What are the exact relationships between external standard formula syntax and internal nonstandard formula codes?
7. Which model classes admit meaningful theory-relative minimum and supremum functions?

## Comparison of large-number functions

8. Can stronger quantitative comparisons between the repaired LNGN functions and model-relative Rayo functions be established under explicit coding translations?
9. Which normalization conditions yield robust comparisons across different admissible models?

---

# 10. References

## Original LNGN construction

- P進大好きbot. (2018). **New Large Number beyond MK set theory**. Googology Wiki user blog.  
  https://googology.fandom.com/wiki/User_blog:P%E9%80%B2%E5%A4%A7%E5%A5%BD%E3%81%8Dbot/New_Large_Number_beyond_MK_set_theory

- **高階集合論を超えた1階述語論理**. Original Japanese manuscript, pp. 2–8.  
  Primary source for the two-level language, formula coding, Henkin axioms, U1–U3, MK/MK+ discussion, and the LNGN function.

- **First Order Theory beyond Higher Order Set Theory**. English version, pp. 2–4.  
  English overview of the original construction.

## Rayo and definability

- Rayo, Agustín. (2007). **Big Number Duel**. MIT Independent Activities Period.  
  https://web.mit.edu/arayo/www/bignums.html

- Rayo, Agustín. (2019). **On the Brink of Paradox: Highlights from the Intersection of Philosophy and Mathematics**. MIT Press, especially §9.4, “The Big Number Duel,” pp. 227–228.  
  https://doi.org/10.7551/mitpress/10835.001.0001

- Sloane, N. J. A. **OEIS A368006: Rayo's Function**.  
  https://oeis.org/A368006

## Set theory, reflection, and class theory

- Marks, Andrew. (2020). **Set Theory**. Course notes, especially the reflection theorem.  
  https://www.math.ucla.edu/~marks/notes/set_theory_notes.pdf

- Hamkins, Joel David. (2014). **Kelley-Morse set theory implies Con(ZFC) and much more**.  
  https://jdh.hamkins.org/km-implies-conzfc/

- Hamkins, Joel David. **Every worldly cardinal admits a Gödel–Bernays structure**.  
  https://jdh.hamkins.org/every-worldly-cardinal-admits-a-godel-bernays-structure/

- Hamkins, Joel David. **Worldly cardinals are not always downwards absolute**.  
  https://jdh.hamkins.org/worldly-cardinals-are-not-always-downwards-absolute/

## Lean and formalization

- Lean FRO. **Lean 4 Documentation**.  
  https://lean-lang.org/

- The Mathlib Community. **Mathlib4**.  
  https://github.com/leanprover-community/mathlib4

- Trelat, V. **ZFLean**.  
  https://github.com/VTrelat/ZFLean

- MacIver, David R. **topology-by-example**.  
  https://github.com/DRMacIver/topology-by-example

- **Googology Lean**.  
  https://github.com/koteitan/googology-lean

---

# 11. Project Goal

The project studies the relationship between formal expressibility, model theory, set-theoretic reflection, Henkin witness selection, and the construction of large natural numbers.

Its central mathematical question is:

**To what extent is a large number determined by its defining language, and to what extent does its value depend on the model and the interpretation of the symbols occurring in that language?**

The results show that these sources of numerical growth can be separated and analyzed through precise consistency-strength theorems and formal verification.

---

# Related Projects and External Developments

This repository is part of a broader investigation of large-number definitions, model-relative definability, and formalized googology. The following projects provide relevant external work and points of comparison.

## AI for Googology

[Zhiqiu Cao, AI for Googology](https://github.com/ZhiqiuCao/AI-for-googology) is a large collection of AI-generated research manuscripts on googology, growth rates, computational complexity, ordinal notation systems, and related topics.

One directly relevant manuscript is:

- **[Failure of the Large Number Garden Number Definition and a Canonical Repair](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/0448%20Failure%20of%20the%20Large%20Number%20Garden%20Number%20Definition%20and%20a%20Canonical%20Repair.pdf)** ([Chinese version](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-zh/%E5%A4%A7%E6%95%B0%E8%8A%B1%E5%9B%AD%E6%95%B0%E7%9A%84%E9%97%AE%E9%A2%98%E4%B8%8E%E4%BF%AE%E5%A4%8D.pdf)).

  This manuscript addresses defects in the original Large Number Garden Number (LNGN) definition and proposes a canonical repair. It is directly relevant to the present project, which studies the original Henkin construction, proves its inconsistency under the unrestricted free-variable reading, and develops the two repaired theories (T_{\min}) and (T_{\mathrm{par}}), together with their consistency strengths and model dependence.

  The manuscript should be treated as an external research contribution to compare against the formal results here. Its claims and proposed repair require independent mathematical examination; inclusion in this list does not constitute endorsement or verification.

The repository contains a much broader collection of AI-generated manuscripts. Its README and indexed papers are useful for discovering candidate arguments and related problems, while individual definitions and proofs should be checked against their sources and formal details.

## Project SeventhDay

[Phago000, Project SeventhDay](https://github.com/Phago000/Project-SeventhDay) is a Lean 4 / Mathlib formalization of large-number functions based on first-order set-theoretic naming, truth-jump hierarchies, and second-order Morse–Kelley semantics. Its principal constructions include (\mathrm{RayoV}), (\mathrm{MirrorHier}), (\mathrm{RayoMK}), (\mathrm{MKHier}), and the diagonal function (\mathrm{SeventhDayFn}), culminating in (\mathrm{seventhDayNumber}).

The project is relevant as a substantial formalized comparison point for:

- formula-length-bounded definability of natural numbers;
- first-order and second-order set-theoretic languages;
- truth predicates and iterated truth-jump hierarchies;
- Rayo-style functions and diagonal growth;
- Lean 4 verification and explicit auditing of axiom dependencies.

**Scope distinction.** Project SeventhDay's README explicitly states that the repository does not claim to formalize or dominate external universe towers or informal large numbers such as LNGN. It should therefore be read as a related formalized googology project, not as a formalization or repair of LNGN.

## Relation to the present project

The three projects address complementary aspects of large-number research:

| Project | Main focus | Relation to this repository |
| :--- | :--- | :--- |
| [AI for Googology](https://github.com/ZhiqiuCao/AI-for-googology) | AI-generated research manuscripts across googology; includes a manuscript proposing a repair of the LNGN definition | A source of an external LNGN repair proposal to compare with the Henkin repairs and consistency analysis developed here |
| [Project SeventhDay](https://github.com/Phago000/Project-SeventhDay) | Lean formalization of Rayo-style definability, truth hierarchies, and MK-based large-number functions | A formalized comparison point for definability, language strength, and proof-assistant methodology |
| [LNGN-Rayo-googology-Lean](https://github.com/FinalFantasy27/LNGN-Rayo-googology-Lean) | LNGN's Henkin inconsistency, two repairs, consistency strengths, model dependence, and model-relative Rayo functions | The present project |

