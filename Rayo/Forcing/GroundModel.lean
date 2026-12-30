import TopologyByExample.Forcing.Constructible.CountableModel
import TopologyByExample.Forcing.Constructible.GCH
import FirstFailureFormula

/-! Model supply in the Lean/Mathlib universe hierarchy. This is not a
claim that ZFC proves its own consistency in its object language. -/
universe u
namespace TopologyByExample.Forcing

theorem firstFailure_models_exist (n : ℕ) :
    ∃ W : CTM.{u}, LNGN.FirstFailure (FiniteGCH W) n := by
  obtain ⟨N, hL⟩ := exists_ctm_axL.{u}
  exact exists_first_failure N (gchIn_of_satisfies_axL hL) n

theorem rayo_unbounded_fixed_formula (budget : List ZFFormula)
    (hk : firstFailureFormula ∈ budget) :
    ∀ b : ℕ, ∃ W : CTM.{u}, b <
      LNGN.rayo (modelNumeral W)
        (fun φ x => Realize W.carrier φ (envCons x.val (fun _ => ∅))) budget := by
  obtain ⟨N, hL⟩ := exists_ctm_axL.{u}
  exact rayo_from_generalizedCohen N (gchIn_of_satisfies_axL hL) budget hk

#print axioms firstFailure_models_exist
#print axioms rayo_unbounded_fixed_formula
end TopologyByExample.Forcing
