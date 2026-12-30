import TopologyByExample.Forcing.Logic.Realize

/-! Parameterized Henkin witnesses recover the actual set-theoretic
satisfaction relation, not just satisfaction of a family of unary
predicates. The numeric source-code translation and the ZFC replacement
schema for the expanded structure are separate metatheoretic obligations. -/
namespace TopologyByExample.Forcing
open ZFFormula

universe u
variable {M : Set ZFSet.{u}}

/-- A uniform witness operation on formulas and the remaining assignment. -/
def ParameterWitness (M : Set ZFSet.{u})
    (w : ZFFormula → (ℕ → ZFSet.{u}) → ZFSet.{u}) : Prop :=
  ∀ φ ρ, (∃ x ∈ M, Realize M φ (envCons x ρ)) →
    Realize M φ (envCons (w φ ρ) ρ)

/-- Free index 0 is the result, 1 and 2 are truth markers, and all
original free variables are shifted by three. -/
def indicator (φ : ZFFormula) : ZFFormula :=
  ((φ.shift 3).and (.eq 0 1)).or (((φ.shift 3).not).and (.eq 0 2))

theorem realize_indicator (φ : ZFFormula) (ρ : ℕ → ZFSet.{u})
    (x t f : ZFSet.{u}) :
    Realize M (indicator φ) (envCons x (envCons t (envCons f ρ))) ↔
    (Realize M φ ρ ∧ x = t) ∨ (¬ Realize M φ ρ ∧ x = f) := by
  unfold indicator ZFFormula.shift
  simp only [realize_or, realize_and, realize_not, realize_eq, realize_reindex,
    envCons_zero, envCons_succ]
  rfl

theorem indicator_has_witness (φ : ZFFormula) (ρ : ℕ → ZFSet.{u})
    {t f : ZFSet.{u}} (ht : t ∈ M) (hf : f ∈ M) :
    ∃ x ∈ M, Realize M (indicator φ) (envCons x (envCons t (envCons f ρ))) := by
  classical
  by_cases h : Realize M φ ρ
  · exact ⟨t, ht, (realize_indicator φ ρ t t f).2 (Or.inl ⟨h, rfl⟩)⟩
  · exact ⟨f, hf, (realize_indicator φ ρ f t f).2 (Or.inr ⟨h, rfl⟩)⟩

/-- Truth in the actual first-order language with arbitrary parameters is
decoded by comparing a selected witness to the true marker. -/
theorem parameter_witness_recovers_truth
    {w : ZFFormula → (ℕ → ZFSet.{u}) → ZFSet.{u}}
    (hw : ParameterWitness M w) {t f : ZFSet.{u}}
    (ht : t ∈ M) (hf : f ∈ M) (hne : t ≠ f)
    (φ : ZFFormula) (ρ : ℕ → ZFSet.{u}) :
    Realize M φ ρ ↔ w (indicator φ) (envCons t (envCons f ρ)) = t := by
  let a := envCons t (envCons f ρ)
  have hs := hw (indicator φ) a (indicator_has_witness φ ρ ht hf)
  have hcases := (realize_indicator φ ρ (w (indicator φ) a) t f).1 hs
  constructor
  · intro h
    rcases hcases with h' | h'
    · exact h'.2
    · exact False.elim (h'.1 h)
  · intro h
    rcases hcases with h' | h'
    · exact h'.1
    · exact False.elim (hne (h.symm.trans h'.2))

/-- The same operation supplies a choice function for the nonempty sets
in the domain of a transitive set model. -/
theorem parameter_witness_supplies_choice
    {w : ZFFormula → (ℕ → ZFSet.{u}) → ZFSet.{u}}
    (hw : ParameterWitness M w) (a : ZFSet.{u})
    (hsub : ∀ x ∈ a, x ∈ M) (hne : ∃ x, x ∈ a)
    (fallback : ZFSet.{u}) :
    w (.mem 0 1) (envCons a (fun _ => fallback)) ∈ a := by
  obtain ⟨b, hb⟩ := hne
  exact hw (.mem 0 1) (envCons a (fun _ => fallback)) ⟨b, hsub b hb, hb⟩

#print axioms parameter_witness_recovers_truth
#print axioms parameter_witness_supplies_choice
end TopologyByExample.Forcing
