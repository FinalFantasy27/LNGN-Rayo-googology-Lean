import TopologyByExample.Forcing.Sentences.Blocks
import GeneralizedCohen

set_option maxHeartbeats 2000000
noncomputable section
universe u
namespace TopologyByExample.Forcing
open ZFFormula TransitiveModel

/-- A fixed formula checking GCH at the value of an aleph sequence s at index i. -/
def finiteGCHFormula (s i : ℕ) : ZFFormula :=
  .ex (.and (pairMemF (i+1) 0 (s+1))
    (.ex (.and (isCardSuccF 1 0)
      (.ex (.and (isPowersetF 2 0) (hasInjectionF 0 1))))))

/-- The base and successor clauses for a function on omega. -/
def alephBaseFormula (s w : ℕ) : ZFFormula :=
  .ex (.and (isEmpty 0) (pairMemF 0 (w+1) (s+1)))

def alephStepFormula (s w : ℕ) : ZFFormula :=
  ball w (.ex (.and (isSucc 1 0)
    (.ex (.and (pairMemF 2 0 (s+3))
      (.ex (.and (pairMemF 2 0 (s+4)) (isCardSuccF 1 0)))))))

/-- One pure membership-language formula. Free variable 0 is the index.
It does not depend on the natural number to be defined. -/
def firstFailureFormula : ZFFormula :=
  .ex (.and (isOmega 0) (.and (.mem 1 0)
    (.ex (.and (isFunctionF 0) (.and (alephBaseFormula 0 1)
      (.and (alephStepFormula 0 1) (.and
        (.not (finiteGCHFormula 0 2)) (ball 2 (finiteGCHFormula 1 0)))))))))

/-- Number of primitive syntax-tree nodes, counting each atomic formula as one. -/
def primitiveNodes : ZFFormula → ℕ
  | .mem _ _ => 1
  | .eq _ _ => 1
  | .not p => 1 + primitiveNodes p
  | .and p q => 1 + primitiveNodes p + primitiveNodes q
  | .ex p => 1 + primitiveNodes p

theorem firstFailureFormula_nodes : primitiveNodes firstFailureFormula = 4619 := by rfl

#eval primitiveNodes firstFailureFormula

/-- Syntactically exactly one free variable; the computation is kernel reduction. -/
theorem firstFailureFormula_freeBound : firstFailureFormula.freeBound = 1 := by rfl

theorem firstFailureFormula_assignment_independent {M : Set ZFSet.{u}}
    (a b : ℕ → ZFSet.{u}) (h : a 0 = b 0) :
    Realize M firstFailureFormula a ↔ Realize M firstFailureFormula b := by
  apply realize_congr
  intro i hi
  rw [firstFailureFormula_freeBound] at hi
  have he : i = 0 := by omega
  exact he ▸ h

variable {M : Set ZFSet.{u}} [TransitiveModel M]

theorem realize_alephBaseFormula {s w : ℕ} {ρ : ℕ → ZFSet.{u}}
    (hs : ρ s ∈ M) :
    Realize M (alephBaseFormula s w) ρ ↔ ZFSet.pair ∅ (ρ w) ∈ ρ s := by
  rw [alephBaseFormula, realize_ex]
  constructor
  · rintro ⟨z,hz,h0,hp⟩
    rw [realize_isEmpty trans hz] at h0
    rw [realize_pairMemF (by simpa only [envCons_succ] using hs)] at hp
    simpa only [envCons_zero, envCons_succ, h0] using hp
  · intro h
    refine ⟨∅, empty_mem M, (realize_isEmpty trans (empty_mem M)).mpr rfl, ?_⟩
    rw [realize_pairMemF (by simpa only [envCons_succ] using hs)]
    simpa only [envCons_zero, envCons_succ] using h

def AlephStepSpec (M : Set ZFSet.{u}) [TransitiveModel M] (s w : ZFSet.{u}) : Prop :=
  ∀ i ∈ w, ∃ j ∈ M, j = insert i i ∧
    ∃ a ∈ M, ZFSet.pair i a ∈ s ∧
      ∃ b ∈ M, ZFSet.pair j b ∈ s ∧ b = cardSuccIn M a

theorem realize_alephStepFormula {s w : ℕ} {ρ : ℕ → ZFSet.{u}}
    (hs : ρ s ∈ M) (hw : ρ w ∈ M) :
    Realize M (alephStepFormula s w) ρ ↔ AlephStepSpec M (ρ s) (ρ w) := by
  rw [alephStepFormula, realize_ball_of_transitive trans hw]
  unfold AlephStepSpec
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [realize_ex]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [realize_and, realize_isSucc trans (by simpa only [envCons_succ, envCons_zero] using trans hw hi) hj,
    realize_ex]
  simp only [envCons_succ, envCons_zero]
  refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun ha => ?_
  rw [realize_and, realize_pairMemF (by simpa only [envCons_succ, envCons_zero] using hs), realize_ex]
  simp only [envCons_succ, envCons_zero]
  refine and_congr_right fun _ => exists_congr fun b => and_congr_right fun hb => ?_
  rw [realize_and, realize_pairMemF (by simpa only [envCons_succ, envCons_zero] using hs),
    realize_isCardSuccF (by simpa only [envCons_succ, envCons_zero] using ha) hb]
  simp only [envCons_succ, envCons_zero]

theorem aleph_pairs_of_spec {s : ZFSet.{u}} (hf : IsFunction s)
    (hbase : ZFSet.pair ∅ ZFSet.omega ∈ s) (hstep : AlephStepSpec M s ZFSet.omega) :
    ∀ n : ℕ, ZFSet.pair (zfNat n) (alephNatIn M n) ∈ s := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    obtain ⟨j, _, hj, a, _, ha, b, _, hb, he⟩ := hstep _ (zfNat_mem_omega n)
    have ha' := (apply_eq_of_mem hf ha).symm.trans (apply_eq_of_mem hf ih)
    rw [ha'] at he
    rw [hj, he] at hb
    exact hb

theorem alephSeq_spec :
    IsFunction (alephSeqIn M) ∧ ZFSet.pair ∅ ZFSet.omega ∈ alephSeqIn M ∧
      AlephStepSpec M (alephSeqIn M) ZFSet.omega := by
  have hp (n : ℕ) : ZFSet.pair (zfNat n) (alephNatIn M n) ∈ alephSeqIn M := by
    rw [← apply_alephSeqIn_zfNat n]
    exact pair_apply_mem isFunction_alephSeqIn ((dom_alephSeqIn (M := M)).symm ▸ zfNat_mem_omega n)
  refine ⟨isFunction_alephSeqIn, hp 0, ?_⟩
  intro i hi
  obtain ⟨n,rfl⟩ := mem_omega_iff.mp hi
  exact ⟨zfNat (n+1), zfNat_mem (n+1), rfl, alephNatIn M n, alephNatIn_mem n,
    hp n, alephNatIn M (n+1), alephNatIn_mem (n+1), hp (n+1), rfl⟩

theorem realize_finiteGCHFormula {s i : ℕ} {ρ : ℕ → ZFSet.{u}}
    (hs : ρ s ∈ M) (hf : IsFunction (ρ s))
    {n : ℕ} (hi : ρ i = zfNat n)
    (hp : ZFSet.pair (zfNat n) (alephNatIn M n) ∈ ρ s) :
    Realize M (finiteGCHFormula s i) ρ ↔
      HasInjectionIn M (powersetIn M (alephNatIn M n)) (alephNatIn M (n+1)) := by
  rw [finiteGCHFormula, realize_ex]
  constructor
  · rintro ⟨a,ha,hpa,b,hb,hcard,p,hpM,hpow,hinj⟩
    rw [realize_pairMemF (by simpa only [envCons_succ] using hs)] at hpa
    simp only [envCons_succ, envCons_zero, hi] at hpa
    have he := (apply_eq_of_mem hf hpa).symm.trans (apply_eq_of_mem hf hp)
    subst a
    rw [realize_isCardSuccF (by simpa only [envCons_succ, envCons_zero] using ha) hb] at hcard
    simp only [envCons_succ, envCons_zero] at hcard
    subst b
    rw [realize_isPowersetF (by simpa only [envCons_succ, envCons_zero] using ha) hpM] at hpow
    simp only [envCons_succ, envCons_zero] at hpow
    subst p
    exact (realize_hasInjectionF trans hpM (by simpa only [envCons_succ, envCons_zero] using hb)).mp hinj
  · intro h
    have ha := alephNatIn_mem (M := M) n
    have hb := alephNatIn_mem (M := M) (n+1)
    have hpow := powersetIn_mem ha
    refine ⟨_,ha,?_,_,hb,?_,_,hpow,?_,?_⟩
    · rw [realize_pairMemF (by simpa only [envCons_succ] using hs)]
      simpa only [envCons_succ, envCons_zero, hi] using hp
    · exact (realize_isCardSuccF (by simpa only [envCons_succ, envCons_zero] using ha) hb).mpr rfl
    · exact (realize_isPowersetF (by simpa only [envCons_succ, envCons_zero] using ha) hpow).mpr rfl
    · exact (realize_hasInjectionF trans hpow (by simpa only [envCons_succ, envCons_zero] using hb)).mpr h

theorem realize_firstFailureFormula (N : CTM.{u}) (x : N.carrier) :
    Realize N.carrier firstFailureFormula (envCons x.val (fun _ => ∅)) ↔ FirstFailurePredicate N x := by
  let M := N.carrier
  let ρ := envCons x.val (fun _ => ∅)
  change Realize M firstFailureFormula ρ ↔ _
  rw [firstFailureFormula, realize_ex]
  constructor
  · rintro ⟨w,hw,how,hx,s,hs,hf,hb,hstep,hn,hall⟩
    rw [realize_isOmega_iff trans hw] at how
    simp only [envCons_zero] at how
    subst w
    change x.val ∈ ZFSet.omega at hx
    obtain ⟨n, hn'⟩ := mem_omega_iff.mp hx
    have hfn := (realize_isFunctionF hs).mp hf
    have hbase := (realize_alephBaseFormula hs).mp hb
    have hsteps := (realize_alephStepFormula hs (by simpa only [envCons_succ, envCons_zero] using hw)).mp hstep
    have hp := aleph_pairs_of_spec hfn hbase hsteps
    refine ⟨n,hn',?_,?_⟩
    · exact fun h => hn ((realize_finiteGCHFormula (s := 0) (i := 2) (ρ := envCons s (envCons ZFSet.omega ρ)) hs hfn hn' (hp n)).mpr h)
    · intro j hj
      have hmem : zfNat j ∈ x.val := by rw [hn']; exact zfNat_mem_iff.mpr hj
      rw [realize_ball_of_transitive trans (by change x.val ∈ M; exact x.property)] at hall
      exact (realize_finiteGCHFormula (s := 1) (i := 0)
        (ρ := envCons (zfNat j) (envCons s (envCons ZFSet.omega ρ))) hs hfn rfl (hp j)).mp (hall _ hmem)
  · rintro ⟨n,he,hbad,hgood⟩
    have hw : ZFSet.omega ∈ M := omega_mem
    have hs : alephSeqIn M ∈ M := alephSeqIn_mem
    obtain ⟨hf,hb,hstep⟩ := alephSeq_spec (M := M)
    have hp := aleph_pairs_of_spec hf hb hstep
    refine ⟨ZFSet.omega,hw,(realize_isOmega_iff trans hw).mpr rfl,?_,alephSeqIn M,hs,
      (realize_isFunctionF hs).mpr hf,(realize_alephBaseFormula hs).mpr hb,
      (realize_alephStepFormula hs (by simpa only [envCons_succ, envCons_zero] using hw)).mpr hstep,?_,?_⟩
    · change x.val ∈ ZFSet.omega; rw [he]; exact zfNat_mem_omega n
    · exact fun hr => hbad ((realize_finiteGCHFormula (s := 0) (i := 2) (ρ := envCons (alephSeqIn M) (envCons ZFSet.omega ρ)) hs hf he (hp n)).mp hr)
    · rw [realize_ball_of_transitive trans (by change x.val ∈ M; exact x.property)]
      intro i hi
      change i ∈ x.val at hi
      have hix : i ∈ ZFSet.omega := isOrdinal_omega.isTransitive.mem_trans hi (by rw [he]; exact zfNat_mem_omega n)
      obtain ⟨j,rfl⟩ := mem_omega_iff.mp hix
      have hj : j < n := zfNat_mem_iff.mp (by simpa only [he] using hi)
      exact (realize_finiteGCHFormula (s := 1) (i := 0)
        (ρ := envCons (zfNat j) (envCons (alephSeqIn M) (envCons ZFSet.omega ρ))) hs hf rfl (hp j)).mpr (hgood j hj)

/-- Actual syntax-to-semantics-to-forcing-to-Rayo connection. -/
theorem rayo_from_generalizedCohen (N : CTM.{u}) (hgch : GCHIn N.carrier)
    (budget : List ZFFormula) (hk : firstFailureFormula ∈ budget) :
    ∀ b : ℕ, ∃ W : CTM.{u}, b <
      LNGN.rayo (modelNumeral W)
        (fun φ x => Realize W.carrier φ (envCons x.val (fun _ => ∅))) budget :=
  generalizedCohen_rayo N hgch _ budget firstFailureFormula hk realize_firstFailureFormula

#print axioms rayo_from_generalizedCohen
end TopologyByExample.Forcing
