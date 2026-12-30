import TopologyByExample.Forcing.Preservation.PartialFunctions
import TopologyByExample.Forcing.Preservation.AddSubsets
import TopologyByExample.Forcing.Preservation.Closed
import TopologyByExample.Forcing.Preservation.Cardinals
import TopologyByExample.Forcing.Combinatorics.Axioms
import TopologyByExample.Forcing.Cohen.NotCH
import TopologyByExample.Forcing.Poset.Superset
import Core

/-! Concrete integration at upstream commit 15b46a0... and Lean v4.37.0-rc1.
All cardinal comparisons are INTERNAL to the indicated transitive model. -/
noncomputable section
universe u
namespace TopologyByExample.Forcing
open TransitiveModel

variable {M : Set ZFSet.{u}} [TransitiveModel M]

def boundedPartialFuns (M : Set ZFSet.{u}) [TransitiveModel M]
    (a b mu : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun f => IsFunction f ∧ HasInjectionIn M (dom f) mu)
    (powersetIn M (ZFSet.prod a b))

theorem mem_boundedPartialFuns {a b mu f : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) :
    f ∈ boundedPartialFuns M a b mu ↔
      f ∈ M ∧ f ⊆ ZFSet.prod a b ∧ IsFunction f ∧ HasInjectionIn M (dom f) mu := by
  unfold boundedPartialFuns
  rw [ZFSet.mem_sep, mem_powersetIn (prod_mem ha hb)]
  tauto

theorem boundedPartialFuns_mem {a b mu : ZFSet.{u}}
    (ha : a ∈ M) (hb : b ∈ M) (hmu : mu ∈ M) :
    boundedPartialFuns M a b mu ∈ M := by
  unfold boundedPartialFuns
  have hD : Definable1 M (fun f => IsFunction f ∧
      ∃ d ∈ M, d = dom f ∧ HasInjectionIn M d mu) := by
    unfold HasInjectionIn IsInjection
    zfdef
    exact (Delta0Pred.isFunction (trans (M := M)) (nonempty (M := M)) 0).toDefinable
  have hD' : Definable1 M (fun f => IsFunction f ∧ HasInjectionIn M (dom f) mu) := by
    refine hD.of_iff fun ρ hρ => and_congr_right fun _ => ?_
    exact ⟨fun ⟨_, _, rfl, h⟩ => h, fun h => ⟨dom (ρ 0), dom_mem (hρ 0), rfl, h⟩⟩
  exact sep_mem_of_definable hD' (powersetIn_mem (prod_mem ha hb))

def generalizedCohen (M : Set ZFSet.{u}) [TransitiveModel M]
    {lambda kappa mu : ZFSet.{u}} (hl : lambda ∈ M) (hk : kappa ∈ M) (hm : mu ∈ M) :
    ForcingPoset M :=
  supersetPoset (boundedPartialFuns_mem (prod_mem hl hk) zfNat_two_mem hm)
    ((mem_boundedPartialFuns (mu := mu) (prod_mem hl hk) zfNat_two_mem).mpr
      ⟨empty_mem M, ZFSet.empty_subset _, isFunction_empty,
        by rw [dom_empty]; exact hasInjectionIn_of_subset (empty_mem M) (ZFSet.empty_subset _)⟩)
    fun _ _ => ZFSet.empty_subset _

theorem generalizedCohen_mem {lambda kappa mu p : ZFSet.{u}}
    (hl : lambda ∈ M) (hk : kappa ∈ M) (hm : mu ∈ M) :
    p ∈ (generalizedCohen M hl hk hm).P ↔
      p ∈ M ∧ p ⊆ ZFSet.prod (ZFSet.prod lambda kappa) (zfNat 2) ∧
        IsFunction p ∧ HasInjectionIn M (dom p) mu :=
  mem_boundedPartialFuns (prod_mem hl hk) zfNat_two_mem

theorem generalizedCohen_le {lambda kappa mu p q : ZFSet.{u}}
    (hl : lambda ∈ M) (hk : kappa ∈ M) (hm : mu ∈ M) :
    (generalizedCohen M hl hk hm).Le p q ↔
      p ∈ (generalizedCohen M hl hk hm).P ∧ q ∈ (generalizedCohen M hl hk hm).P ∧ q ⊆ p :=
  supersetPoset_le

def FiniteGCH (N : CTM.{u}) (i : ℕ) : Prop :=
  HasInjectionIn N.carrier (powersetIn N.carrier (alephNatIn N.carrier i))
    (alephNatIn N.carrier (i + 1))

theorem exists_first_failure_succ (N : CTM.{u}) (hgch : GCHIn N.carrier) (n : ℕ) :
    ∃ W : CTM.{u}, LNGN.FirstFailure (FiniteGCH W) (n + 1) := by
  let M := N.carrier
  let mu := alephNatIn M n
  let kappa := alephNatIn M (n + 1)
  let lambda := alephNatIn M (n + 3)
  have hm : mu ∈ M := alephNatIn_mem n
  have hk : kappa ∈ M := alephNatIn_mem (n + 1)
  have hl : lambda ∈ M := alephNatIn_mem (n + 3)
  have hmc : IsCardinalIn M mu := isCardinalIn_alephNatIn n
  have hkc : IsCardinalIn M kappa := isCardinalIn_alephNatIn (n + 1)
  have hw : ZFSet.omega ⊆ mu := omega_subset_alephNatIn n
  have hwk : ZFSet.omega ⊆ kappa := omega_subset_alephNatIn (n + 1)
  let P := generalizedCohen M hl hk hm
  have hcc : HasKappaCC M P (cardSuccIn M kappa) :=
    hasKappaCC_of_partial_functions hm hmc hw (hgch mu hm hmc hw) zfNat_two_mem
      (hasInjectionIn_of_subset zfNat_two_mem (fun x hx =>
        hwk (isOrdinal_omega.isTransitive _ (zfNat_mem_omega 2) hx)))
      (generalizedCohen_mem hl hk hm) (generalizedCohen_le hl hk hm)
  have hclos : ClosedBelow P kappa :=
    ClosedBelow.of_partial_functions hm hmc hw
      (generalizedCohen_mem hl hk hm) (generalizedCohen_le hl hk hm)
  obtain ⟨G, hG, _⟩ := exists_generic N P P.one_mem_P
  let W := N.extend P hG
  have hs : ShortSequences M W.carrier kappa :=
    hclos.sequences hk hkc.1 hG
  have heq (i : ℕ) : alephNatIn W.carrier i = alephNatIn M i :=
    kappaCC_shortSequences_alephNatIn_eq N P hk hkc hwk hcc hG hs i
  have hlarge : HasInjectionIn W.carrier lambda (powersetIn W.carrier kappa) :=
    hasInjectionIn_powersetIn_of_small_partial_functions N hl hk hm hmc hw
      (not_hasInjectionIn_cardSuccIn hm) (generalizedCohen_mem hl hk hm)
      (generalizedCohen_le hl hk hm) hG
  refine ⟨W, ?_, ?_⟩
  · intro hgood
    unfold FiniteGCH at hgood
    rw [heq, heq] at hgood
    have hbad : HasInjectionIn W.carrier (alephNatIn W.carrier (n + 3))
        (alephNatIn W.carrier (n + 2)) := by
      rw [heq, heq]
      exact hasInjectionIn_trans (hs.subset hl) (powersetIn_mem (hs.subset hk))
        (hs.subset (alephNatIn_mem (n + 2))) hlarge hgood
    exact not_hasInjectionIn_cardSuccIn (alephNatIn_mem (n + 2)) hbad
  · intro i hi
    have hiM : alephNatIn M i ∈ M := alephNatIn_mem i
    have hiK : alephNatIn M i ∈ kappa := alephNatIn_mem_of_lt hi
    have hp := hs.powersetIn_eq hiK hiM (hasInjectionIn_refl hiM)
    unfold FiniteGCH
    rw [heq, heq, hp]
    exact hs.up (hgch _ hiM (isCardinalIn_alephNatIn i) (omega_subset_alephNatIn i))

theorem exists_first_failure (N : CTM.{u}) (hgch : GCHIn N.carrier) (n : ℕ) :
    ∃ W : CTM.{u}, LNGN.FirstFailure (FiniteGCH W) n := by
  cases n with
  | zero =>
    obtain ⟨P, G, hG, hn⟩ := exists_extension_not_CH N
    refine ⟨N.extend P hG, ?_, ?_⟩
    · exact hn
    · intro i hi
      omega
  | succ n => exact exists_first_failure_succ N hgch n

/-- Interpretation in the actual domain of each CTM; natural-number guard
excludes all nonnatural elements from the definition. -/
def FirstFailurePredicate (N : CTM.{u}) (x : N.carrier) : Prop :=
  ∃ n : ℕ, x.val = zfNat n ∧ LNGN.FirstFailure (FiniteGCH N) n

def modelNumeral (N : CTM.{u}) (i : ℕ) : N.carrier :=
  ⟨zfNat i, zfNat_mem i⟩

theorem defines_first_failure (N : CTM.{u}) (i : ℕ)
    (h : LNGN.FirstFailure (FiniteGCH N) i) :
    LNGN.DefinesNat (modelNumeral N) (FirstFailurePredicate N) i := by
  refine ⟨⟨i, rfl, h⟩, ?_⟩
  rintro x ⟨j, hj, hfirst⟩
  have he := LNGN.first_failure_unique hfirst h
  exact Subtype.ext (he ▸ hj)

/-- Rayo transfer through satisfaction of one uniform formula.
hreal supplies the final syntactic realization bridge to the chosen formula
language, not the forcing/model-existence theorem. -/
theorem generalizedCohen_rayo {K : Type} (N : CTM.{u}) (hgch : GCHIn N.carrier)
    (P : ∀ W : CTM.{u}, K → W.carrier → Prop) (budget : List K) (key : K)
    (hk : key ∈ budget)
    (hreal : ∀ W x, P W key x ↔ FirstFailurePredicate W x) :
    ∀ b : ℕ, ∃ W : CTM.{u}, b < LNGN.rayo (modelNumeral W) (P W) budget := by
  intro b
  obtain ⟨W, hW⟩ := exists_first_failure N hgch b
  refine ⟨W, LNGN.rayo_gt_defined (fun a c h =>
    zfNat_injective (congrArg Subtype.val h)) (P W) budget hk ?_⟩
  have hD := defines_first_failure W b hW
  exact ⟨(hreal W _).mpr hD.1, fun x hx => hD.2 x ((hreal W x).mp hx)⟩

#print axioms exists_first_failure
#print axioms generalizedCohen_rayo
end TopologyByExample.Forcing
