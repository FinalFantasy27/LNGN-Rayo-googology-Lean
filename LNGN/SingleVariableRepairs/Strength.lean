import Mathlib.SetTheory.Ordinal.Basic

/-! Ordinal-theoretic part of the equiconsistency argument.
The reflection predicates and rank-model predicates must be supplied by
set-theoretic semantics; these theorems do not assert their existence. -/
namespace LNGN.Strength
universe u
open Set

def tail (d : ℕ → Ordinal.{u}) (j : ℕ) : Set Ordinal.{u} :=
  {x | ∃ n, j ≤ n ∧ d n = x}

theorem tail_nonempty (d : ℕ → Ordinal.{u}) (j : ℕ) :
    (tail d j).Nonempty := ⟨d j, j, le_rfl, rfl⟩

theorem tail_subset (d : ℕ → Ordinal.{u}) {i j : ℕ} (h : i ≤ j) :
    tail d j ⊆ tail d i := by
  rintro x ⟨n, hn, rfl⟩
  exact ⟨n, h.trans hn, rfl⟩

def ClosedBelow (κ : Ordinal.{u}) (C : Ordinal.{u} → Prop) : Prop :=
  ∀ s : Set Ordinal.{u}, s.Nonempty → BddAbove s →
    (∀ x ∈ s, C x) → sSup s < κ → C (sSup s)

/-- A bounded sequence meeting successively more closed reflection classes
gives a point in their intersection. No regularity of κ is required. -/
theorem bounded_diagonal {κ b : Ordinal.{u}}
    (C : ℕ → Ordinal.{u} → Prop) (d : ℕ → Ordinal.{u})
    (hbκ : b < κ) (hb : ∀ n, d n ≤ b)
    (hd : ∀ m n, m ≤ n → C m (d n))
    (hc : ∀ m, ClosedBelow κ (C m)) :
    ∃ δ < κ, ∀ m, C m δ := by
  let s : ℕ → Ordinal.{u} := fun j => sSup (tail d j)
  have hbound (j : ℕ) : BddAbove (tail d j) := by
    refine ⟨b, ?_⟩
    rintro x ⟨n, _, rfl⟩
    exact hb n
  have hs_le (j : ℕ) : s j ≤ b := by
    apply csSup_le (tail_nonempty d j)
    rintro x ⟨n, _, rfl⟩
    exact hb n
  have hanti {i j : ℕ} (h : i ≤ j) : s j ≤ s i :=
    csSup_le_csSup (hbound i) (tail_nonempty d j) (tail_subset d h)
  obtain ⟨δ, ⟨j, hj⟩, hmin⟩ :=
    Ordinal.lt_wf.has_min (Set.range s) (Set.range_nonempty s)
  refine ⟨δ, hj ▸ (hs_le j).trans_lt hbκ, ?_⟩
  intro m
  let k := max m j
  have hsk : s k = δ := le_antisymm
    (hj ▸ hanti (Nat.le_max_right m j))
    (le_of_not_gt (hmin (s k) ⟨k, rfl⟩))
  have hC : C m (s k) := hc m (tail d k) (tail_nonempty d k) (hbound k)
    (by
      rintro x ⟨n, hn, rfl⟩
      exact hd m n ((Nat.le_max_left m j).trans hn))
    ((hs_le k).trans_lt hbκ)
  exact hsk ▸ hC

/-- The relevant pure-set-theoretic elementary-pair principle. -/
def PairUnbounded (pair : Ordinal.{u} → Ordinal.{u} → Prop) : Prop :=
  ∀ γ, ∃ δ κ, γ < δ ∧ δ < κ ∧ pair δ κ

/-- If a bounded diagonal point falls below the index, a smaller model
can be obtained. In the absence of such a model all pairs are unbounded. -/
theorem pairs_or_rankModel
    (pair : Ordinal.{u} → Ordinal.{u} → Prop) (rankModel : Ordinal.{u} → Prop)
    (localPair : ∀ α, ∃ δ κ, δ < κ ∧ pair δ κ ∧ (δ < α → rankModel δ)) :
    PairUnbounded pair ∨ ∃ ell, rankModel ell := by
  classical
  by_cases h : ∃ ell, rankModel ell
  · exact Or.inr h
  · left
    intro γ
    obtain ⟨δ, κ, hδκ, hp, hm⟩ := localPair (Order.succ γ)
    refine ⟨δ, κ, ?_, hδκ, hp⟩
    have hle : Order.succ γ ≤ δ := le_of_not_gt (fun ht => h ⟨δ, hm ht⟩)
    exact (Order.lt_succ γ).trans_le hle

/-- Well-founded rank-model descent: the least rank model cannot fail
the target property if every counterexample produces a smaller model. -/
theorem least_rankModel_property
    (rankModel target : Ordinal.{u} → Prop)
    (hex : ∃ ell, rankModel ell)
    (step : ∀ ell, rankModel ell → ¬ target ell → ∃ δ < ell, rankModel δ) :
    ∃ ell, rankModel ell ∧ target ell := by
  classical
  obtain ⟨ell, hell, hmin⟩ :=
    Ordinal.lt_wf.has_min {ell | rankModel ell} hex
  refine ⟨ell, hell, ?_⟩
  by_contra hn
  obtain ⟨δ, hδ, hm⟩ := step ell hell hn
  exact hmin δ hm hδ

/-- General outer-model dichotomy used for the reverse consistency direction. -/
theorem universe_or_rank_target
    (pair : Ordinal.{u} → Ordinal.{u} → Prop)
    (rankModel target : Ordinal.{u} → Prop)
    (localPair : ∀ α, ∃ δ κ, δ < κ ∧ pair δ κ ∧ (δ < α → rankModel δ))
    (step : ∀ ell, rankModel ell → ¬ target ell → ∃ δ < ell, rankModel δ) :
    PairUnbounded pair ∨ ∃ ell, rankModel ell ∧ target ell := by
  rcases pairs_or_rankModel pair rankModel localPair with h | h
  · exact Or.inl h
  · exact Or.inr (least_rankModel_property rankModel target h step)

#print axioms bounded_diagonal
#print axioms universe_or_rank_target
end LNGN.Strength
