import Mathlib.ModelTheory.Semantics
import Mathlib.SetTheory.ZFC.Basic

/-!
The actual Mathlib first-order formula for the single offending Henkin instance.
The code guard is a formula whose realization characterizes the unique numeral
of the code of x1 = x2; proving this property for source Formalise/MetaCode is
the remaining coding obligation.
-/
namespace LNGN.MathlibBridge
open FirstOrder Language Structure

universe u v w
variable (L : Language.{u,v})

/-- ∃x1 (x1 = x2), using one bound variable and free variable 2. -/
def existsEq : L.Formula Nat :=
  (Term.bdEqual (Term.var (Sum.inr (0 : Fin 1)))
    (Term.var (Sum.inl 2))).ex

/-- (∃x1 x1 = x2) → (Code(x1=x2)(x0) → Theta(x0)=x2). -/
def sourceInstance (th : L.Functions 1) (codeGuard : L.Formula Nat) :
    L.Formula Nat :=
  (existsEq L).imp (codeGuard.imp
    ((Term.func th (fun _ => Term.var 0)).equal (Term.var 2)))

variable {L} {M : Type w} [L.Structure M]

theorem existsEq_realize (a : Nat → M) : (existsEq L).Realize a := by
  simp only [existsEq, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine ⟨a 2, ?_⟩
  rw [show (0 : Fin 1) = Fin.last 0 by rfl, Fin.snoc_last]

theorem sourceInstance_forces_all_equal (th : L.Functions 1)
    (codeGuard : L.Formula Nat) (c : M)
    (hCode : ∀ a : Nat → M, codeGuard.Realize a ↔ a 0 = c)
    (h : ∀ a : Nat → M, (sourceInstance L th codeGuard).Realize a) :
    ∀ y : M, funMap th (fun _ => c) = y := by
  intro y
  let a : Nat → M := fun j => if j = 0 then c else y
  have he := Formula.realize_imp.mp (h a)
  have he' := Formula.realize_imp.mp (he (existsEq_realize a))
  have hg : codeGuard.Realize a := (hCode a).2 (by simp [a])
  have hEq := Formula.realize_equal.mp (he' hg)
  simpa [Term.realize, a] using hEq

theorem sourceInstance_no_model (th : L.Functions 1)
    (codeGuard : L.Formula Nat) (c a b : M) (hne : a ≠ b)
    (hCode : ∀ v : Nat → M, codeGuard.Realize v ↔ v 0 = c)
    (h : ∀ v : Nat → M, (sourceInstance L th codeGuard).Realize v) : False := by
  exact hne ((sourceInstance_forces_all_equal th codeGuard c hCode h a).symm.trans
    (sourceInstance_forces_all_equal th codeGuard c hCode h b))

/-- The original open equality formula itself, with exactly the two free
variables implicated in the counterexample. -/
def eqFormula (L : Language.{u,v}) : L.Formula Nat :=
  (Term.var 1).equal (Term.var 2)

theorem eqFormula_freeVars (L : Language.{u,v}) :
    (eqFormula L).freeVarFinset = {1, 2} := by
  simp [eqFormula, Term.equal, Term.bdEqual, BoundedFormula.freeVarFinset,
    Term.varFinset]
  ext j
  simp

/-- The three-symbol source formula x0 ∈ c0. -/
def constantMember (L : Language.{u,v}) (r : L.Relations 2) (c : L.Constants) :
    L.Formula Nat :=
  r.formula₂ (Term.var 0) c.term

/-- Reuse Mathlib's ZFSet singleton theorem for this actual first-order
formula. The structure's membership and constant interpretations are
explicit hypotheses, to be supplied by the repaired hierarchy construction. -/
theorem constantMember_realize_ZFSet {L : Language.{u,v}}
    [L.Structure ZFSet.{w}] (r : L.Relations 2) (c : L.Constants)
    (t : ZFSet.{w}) (a : Nat → ZFSet.{w})
    (hRel : ∀ x y : ZFSet.{w}, RelMap r ![x,y] ↔ x ∈ y)
    (hc : (c : ZFSet.{w}) = {t}) :
    (constantMember L r c).Realize a ↔ a 0 = t := by
  simp [constantMember, hRel, hc, ZFSet.mem_singleton]

end LNGN.MathlibBridge

#print axioms LNGN.MathlibBridge.sourceInstance_no_model

#print axioms LNGN.MathlibBridge.eqFormula_freeVars
#print axioms LNGN.MathlibBridge.constantMember_realize_ZFSet
