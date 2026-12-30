import Std

/-!
# LNGN/Rayo: core semantic results

This module treats the specific equality fragment of the original Henkin schema
and general families of witness predicates. It does not encode the entire
object theory ZF_L, Gödel numbering, or satisfaction of U1--U3.
-/
namespace LNGN

universe u v
abbrev Assignment (D : Type u) := Nat → D

def assign {D : Type u} (a : Assignment D) (i : Nat) (x : D) : Assignment D :=
  fun j => if j = i then x else a j

/-- The fragment needed for the counterexample. -/
structure EqFormula where
  left : Nat
  right : Nat

def EqFormula.realize {D : Type u} (p : EqFormula) (a : Assignment D) : Prop :=
  a p.left = a p.right

def EqFormula.free (p : EqFormula) (j : Nat) : Prop :=
  j = p.left ∨ j = p.right

def EqFormula.single (p : EqFormula) (i : Nat) : Prop :=
  p.free i ∧ ∀ j, p.free j → j = i

/-- x1 = x2: neither variable is the code variable x0 of the source. -/
def counterexample : EqFormula := ⟨1, 2⟩

/-- The original Henkin instance at p and i, for the fixed natural code c.
The code formula is represented semantically by z = numeral c. -/
def OriginalEqInstance {D : Type u} (numeral : Nat → D) (theta : D → D)
    (p : EqFormula) (i c : Nat) : Prop :=
  ∀ a : Assignment D,
    (∃ w : D, p.realize (assign a i w)) →
      ∀ z : D, z = numeral c → p.realize (assign a i (theta z))

theorem original_forces_all_equal {D : Type u}
    (numeral : Nat → D) (theta : D → D) (c : Nat)
    (h : OriginalEqInstance numeral theta counterexample 1 c) :
    ∀ y : D, theta (numeral c) = y := by
  intro y
  have hExists : ∃ w : D, counterexample.realize (assign (fun _ => y) 1 w) := by
    exact ⟨y, by simp [counterexample, EqFormula.realize, assign]⟩
  have hEval := h (fun _ => y) hExists (numeral c) rfl
  simpa [counterexample, EqFormula.realize, assign] using hEval

theorem original_instance_inconsistent {D : Type u}
    (numeral : Nat → D) (theta : D → D) (c : Nat)
    (a b : D) (hne : a ≠ b)
    (h : OriginalEqInstance numeral theta counterexample 1 c) : False := by
  have ha := original_forces_all_equal numeral theta c h a
  have hb := original_forces_all_equal numeral theta c h b
  exact hne (ha.symm.trans hb)

/-- The minimal repair excludes the literal offending instance. -/
theorem counterexample_excluded :
    ¬ counterexample.single 1 := by
  intro h
  have h21 : (2 : Nat) = 1 := h.2 2 (Or.inr rfl)
  contradiction

/-- The same formula also cannot be admitted with its other variable selected. -/
theorem counterexample_no_single_variable (i : Nat) :
    ¬ counterexample.single i := by
  intro h
  have h1 : (1 : Nat) = i := h.2 1 (Or.inl rfl)
  have h2 : (2 : Nat) = i := h.2 2 (Or.inr rfl)
  have h12 : (1 : Nat) = 2 := h1.trans h2.symm
  contradiction

/-- A unary predicate family is the semantic interface of the repaired
one-free-variable, Theta-free formulas; the index includes the formula code. -/
def UnaryHenkin {D : Type u} (P : Nat → D → Prop) (theta : Nat → D) : Prop :=
  ∀ k, (∃ x, P k x) → P k (theta k)

noncomputable def chooseWitness {D : Type u} (fallback : D) (P : D → Prop) : D := by
  classical
  exact if h : ∃ x, P x then Classical.choose h else fallback

theorem chooseWitness_spec {D : Type u} (fallback : D) (P : D → Prop)
    (h : ∃ x, P x) : P (chooseWitness fallback P) := by
  classical
  simp only [chooseWitness, dif_pos h]
  exact Classical.choose_spec h

theorem unary_henkin_exists {D : Type u} (fallback : D) (P : Nat → D → Prop) :
    ∃ theta, UnaryHenkin P theta := by
  exact ⟨fun k => chooseWitness fallback (P k),
    fun k h => chooseWitness_spec fallback (P k) h⟩

/-- Free witnesses are genuine semantic degrees of freedom. -/
theorem unary_henkin_override {D : Type u} (P : Nat → D → Prop)
    (theta : Nat → D) (h : UnaryHenkin P theta)
    (k : Nat) (w : D) (hw : (∃ x, P k x) → P k w) :
    ∃ theta' : Nat → D, UnaryHenkin P theta' ∧ theta' k = w ∧
      ∀ j, j ≠ k → theta' j = theta j := by
  let theta' : Nat → D := fun j => if j = k then w else theta j
  refine ⟨theta', ?_, ?_, ?_⟩
  · intro j hj
    by_cases e : j = k
    · subst j
      simpa [theta'] using hw hj
    · simpa [theta', e] using h j hj
  · simp [theta']
  · intro j hj
    simp [theta', hj]

/-- A parameterized witness is indexed by a formula/variable key and its
remaining parameters, represented here by an arbitrary parameter type. -/
def ParameterHenkin {D : Type u} {A : Type v} (P : Nat → A → D → Prop)
    (theta : Nat → A → D) : Prop :=
  ∀ k a, (∃ x, P k a x) → P k a (theta k a)

theorem parameter_henkin_exists {D : Type u} {A : Type v}
    (fallback : D) (P : Nat → A → D → Prop) :
    ∃ theta, ParameterHenkin P theta := by
  exact ⟨fun k a => chooseWitness fallback (P k a),
    fun k a h => chooseWitness_spec fallback (P k a) h⟩

theorem equality_parameter_repair {D : Type u} :
    ∃ theta : Nat → D → D,
      ParameterHenkin (fun _ y x => x = y) theta ∧ ∀ k y, theta k y = y := by
  refine ⟨fun _ y => y, ?_, ?_⟩
  · intro _ _ _
    rfl
  · intros
    rfl

/-- Uniquely defines the numeral n among ALL objects, not just numerals. -/
def DefinesNat {D : Type u} (num : Nat → D) (P : D → Prop) (n : Nat) : Prop :=
  P (num n) ∧ ∀ x, P x → x = num n

theorem definesNat_unique {D : Type u} {num : Nat → D}
    (hinj : ∀ a b, num a = num b → a = b)
    {P : D → Prop} {m n : Nat}
    (hm : DefinesNat num P m) (hn : DefinesNat num P n) : m = n := by
  exact hinj m n (hn.2 (num m) hm.1)

/-- Extract the one natural value when there is one; otherwise return none. -/
noncomputable def value {D : Type u} (num : Nat → D) (P : D → Prop) : Option Nat := by
  classical
  exact if h : ∃ n, DefinesNat num P n then some (Classical.choose h) else none

theorem value_eq_some {D : Type u} {num : Nat → D}
    (hinj : ∀ a b, num a = num b → a = b) (P : D → Prop) (n : Nat) :
    value num P = some n ↔ DefinesNat num P n := by
  classical
  unfold value
  split
  · rename_i h
    have hc := Classical.choose_spec h
    constructor
    · intro he
      have he' : Classical.choose h = n := Option.some.inj he
      simpa [he'] using hc
    · intro hn
      exact congrArg some (definesNat_unique hinj hc hn)
  · rename_i h
    constructor
    · intro he
      contradiction
    · intro hn
      exact False.elim (h ⟨n, hn⟩)

/-- Remove duplicate natural values, preserving membership. -/
def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem mem_distinct (n : Nat) (xs : List Nat) :
    n ∈ distinct xs ↔ n ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [distinct, if_pos h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro hh
        rcases hh with e | he
        · simpa [e] using h
        · exact he
    · simp [distinct, h, ih]

theorem distinct_nodup (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp [distinct, h, ih]
    · simp [distinct, h, ih, List.nodup_cons]

/-- The set of finite-budget values, represented by a duplicate-free list. -/
noncomputable def values {D : Type u} {K : Type v}
    (num : Nat → D) (P : K → D → Prop) (budget : List K) : List Nat :=
  distinct (budget.filterMap fun k => value num (P k))

theorem mem_values {D : Type u} {K : Type v} {num : Nat → D}
    (hinj : ∀ a b, num a = num b → a = b)
    (P : K → D → Prop) (budget : List K) (n : Nat) :
    n ∈ values num P budget ↔ ∃ k ∈ budget, DefinesNat num (P k) n := by
  simp [values, List.mem_filterMap, value_eq_some hinj]

/-- Maximum with zero as the empty-budget baseline. -/
def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList_of_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    n ≤ maxList xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst n
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem le_sum_of_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    n ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with h | h
    · subst n
      omega
    · have hh := ih h
      omega

/-- External model-relative Rayo for an explicitly finite formula budget. -/
noncomputable def rayo {D : Type u} {K : Type v}
    (num : Nat → D) (P : K → D → Prop) (budget : List K) : Nat :=
  maxList (values num P budget) + 1

/-- LNGN source uses the sum of distinct defined numbers (not a maximum). -/
noncomputable def lngnSum {D : Type u} {K : Type v}
    (num : Nat → D) (P : K → D → Prop) (budget : List K) : Nat :=
  (values num P budget).sum

theorem rayo_gt_defined {D : Type u} {K : Type v} {num : Nat → D}
    (hinj : ∀ a b, num a = num b → a = b)
    (P : K → D → Prop) (budget : List K) {k : K} {n : Nat}
    (hk : k ∈ budget) (hn : DefinesNat num (P k) n) :
    n < rayo num P budget := by
  have hm := (mem_values hinj P budget n).2 ⟨k, hk, hn⟩
  have hh := le_maxList_of_mem hm
  unfold rayo
  omega

theorem lngn_ge_defined {D : Type u} {K : Type v} {num : Nat → D}
    (hinj : ∀ a b, num a = num b → a = b)
    (P : K → D → Prop) (budget : List K) {k : K} {n : Nat}
    (hk : k ∈ budget) (hn : DefinesNat num (P k) n) :
    n ≤ lngnSum num P budget := by
  exact le_sum_of_mem ((mem_values hinj P budget n).2 ⟨k, hk, hn⟩)

/-- Conditional uniform-formula transfer; the model construction supplies hdef. -/
theorem rayo_uniform_unbounded {D : Nat → Type u} {K : Type v}
    (num : ∀ i, Nat → D i)
    (hinj : ∀ i a b, num i a = num i b → a = b)
    (P : ∀ i, K → D i → Prop) (budget : List K) (k : K)
    (hk : k ∈ budget)
    (hdef : ∀ i, DefinesNat (num i) (P i k) i) :
    ∀ b, ∃ i, b < rayo (num i) (P i) budget := by
  intro b
  exact ⟨b, rayo_gt_defined (hinj b) (P b) budget hk (hdef b)⟩

/-- The unary tautology at key k allows any numeral as its witness.
In a fixed reduct, all other choices can be kept unchanged. -/
theorem witness_arbitrary_natural {D : Type u}
    (num : Nat → D) (P : Nat → D → Prop) (theta : Nat → D)
    (h : UnaryHenkin P theta) (k : Nat) (htop : ∀ x, P k x) :
    ∀ n, ∃ theta' : Nat → D, UnaryHenkin P theta' ∧
      DefinesNat num (fun x => x = theta' k) n ∧
      ∀ j, j ≠ k → theta' j = theta j := by
  intro n
  obtain ⟨theta', hh, he, hother⟩ :=
    unary_henkin_override P theta h k (num n) (fun _ => htop _)
  refine ⟨theta', hh, ?_, hother⟩
  constructor
  · exact he.symm
  · intro x hx
    exact hx.trans he

/-- A fixed permissible formula x = Theta(code(tautology)) gives arbitrarily
large values at any budget that contains it. At this stage P ranges over a
finite abstract list of formulas; the actual syntax/code adapter is separate. -/
theorem lngn_witness_unbounded {D : Type u} {K : Type v}
    (num : Nat → D) (hinj : ∀ a b, num a = num b → a = b)
    (P : Nat → D → Prop) (theta : Nat → D) (h : UnaryHenkin P theta)
    (wkey : Nat) (htop : ∀ x, P wkey x)
    (Q : (Nat → D) → K → D → Prop) (budget : List K) (key : K)
    (hk : key ∈ budget)
    (hQ : ∀ t x, Q t key x ↔ x = t wkey) :
    ∀ b, ∃ t, UnaryHenkin P t ∧ b < lngnSum num (Q t) budget := by
  intro b
  obtain ⟨t, ht, hd, _⟩ :=
    witness_arbitrary_natural num P theta h wkey htop (b+1)
  have hd' : DefinesNat num (Q t key) (b+1) :=
    ⟨(hQ t _).2 hd.1, fun x hx => hd.2 x ((hQ t x).1 hx)⟩
  have hbound := lngn_ge_defined hinj (Q t) budget hk hd'
  exact ⟨t, ht, by omega⟩

/-- The actual shape of the source budget: both the CNF index and the
formula code are less than the same natural bound. Invalid codes can be
interpreted by the always-false predicate. -/
def rectBudget (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun c => (i,c)

theorem mem_rectBudget (i c n : Nat) :
    (i,c) ∈ rectBudget n ↔ i < n ∧ c < n := by
  simp [rectBudget, List.mem_flatMap, List.mem_map]

theorem values_nodup {D : Type u} {K : Type v}
    (num : Nat → D) (P : K → D → Prop) (budget : List K) :
    (values num P budget).Nodup :=
  distinct_nodup _

/-- Recursive iteration in the order f^r(seed). -/
def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, seed => seed
  | r+1, seed => f (iterate f r seed)

/-- Once the fixed coding budget has been reached, each application has a
witness-selected lower bound; positive iterates preserve that bound. -/
theorem iterate_lower_bound (f : Nat → Nat) (cutoff N seed : Nat)
    (hs : cutoff ≤ seed) (hN : cutoff ≤ N)
    (hf : ∀ n, cutoff ≤ n → N ≤ f n) :
    ∀ r, 0 < r → N ≤ iterate f r seed := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rw [iterate]
    apply hf
    cases r with
    | zero => exact hs
    | succ r => exact Nat.le_trans hN (ih (by omega))

/-- Conditional unboundedness of the tenfold iterate from the original
article. The intended Q is the actual satisfaction predicate for the coded
CNF-indexed structures. hQ must be verified by that syntax/semantics adapter. -/
theorem lngn_tenfold_unbounded {D : Type u}
    (num : Nat → D) (hinj : ∀ a b, num a = num b → a = b)
    (P : Nat → D → Prop) (theta : Nat → D) (h : UnaryHenkin P theta)
    (wkey : Nat) (htop : ∀ x, P wkey x)
    (Q : (Nat → D) → (Nat × Nat) → D → Prop)
    (i c seed : Nat)
    (hi : i < seed) (hc : c < seed)
    (hQ : ∀ t x, Q t (i,c) x ↔ x = t wkey) :
    ∀ b, ∃ t, UnaryHenkin P t ∧
      b < iterate (fun n => lngnSum num (Q t) (rectBudget n)) 10 seed := by
  intro b
  let N := max seed (b+1)
  obtain ⟨t, ht, hd, _⟩ :=
    witness_arbitrary_natural num P theta h wkey htop N
  have hd' : DefinesNat num (Q t (i,c)) N :=
    ⟨(hQ t _).2 hd.1, fun x hx => hd.2 x ((hQ t x).1 hx)⟩
  have hf : ∀ n, seed ≤ n → N ≤ lngnSum num (Q t) (rectBudget n) := by
    intro n hn
    have hm := (mem_rectBudget i c n).2 ⟨by omega, by omega⟩
    exact lngn_ge_defined hinj (Q t) _ hm hd'
  have hN : seed ≤ N := Nat.le_max_left _ _
  have hb : b < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hiter := iterate_lower_bound
    (fun n => lngnSum num (Q t) (rectBudget n)) seed N seed
    (Nat.le_refl _) hN hf 10 (by decide)
  exact ⟨t, ht, Nat.lt_of_lt_of_le hb hiter⟩

/-- A comparison lemma with an explicit translation/coverage requirement.
The numerical budget in the source and the symbol-length budget in Rayo
must not be equated without a coding bound. -/
theorem rayo_le_lngn_add_one_of_coverage {D : Type u} {K : Type v} {J : Type}
    (num : Nat → D) (P : K → D → Prop) (R : J → D → Prop)
    (B : List K) (C : List J)
    (hcov : ∀ n, n ∈ values num P B → n ∈ values num R C) :
    rayo num P B ≤ lngnSum num R C + 1 := by
  have bound : ∀ xs : List Nat,
      (∀ n, n ∈ xs → n ≤ lngnSum num R C) →
      maxList xs ≤ lngnSum num R C := by
    intro xs
    induction xs with
    | nil => intro _; exact Nat.zero_le _
    | cons x xs ih =>
      intro hs
      have hx := hs x (by simp)
      have ht := ih (fun n hn => hs n (by simp [hn]))
      exact Nat.max_le.mpr ⟨hx, ht⟩
  have h := bound (values num P B) (fun n hn => le_sum_of_mem (hcov n hn))
  unfold rayo
  omega

/-- An ordinary U1 model must satisfy each admitted instance. A single
nontrivial structure already suffices for contradiction. U2/U3 are absent.
This is the semantic interface, not a full object-language derivability proof. -/
theorem u1_single_structure_impossible {D : Type u}
    (numeral : Nat → D) (theta : D → D) (code : EqFormula → Nat)
    (a b : D) (hne : a ≠ b)
    (h : ∀ p i, OriginalEqInstance numeral theta p i (code p)) : False :=
  original_instance_inconsistent numeral theta (code counterexample) a b hne
    (h counterexample 1)

/-- The source's displayed atomic guard, taken literally while quantifiers
still range over the whole ambient universe. -/
def guardedMem {D : Type u} (mem : D → D → Prop) (inside : D → Prop)
    (x y : D) : Prop := mem x y ∧ inside y

/-- Without relativized quantification the guarded interpretation fails
extensionality, whenever two different objects lie outside the guard. -/
theorem guarded_membership_not_extensional {D : Type u}
    (mem : D → D → Prop) (inside : D → Prop) (a b : D)
    (ha : ¬ inside a) (hb : ¬ inside b) (hne : a ≠ b) :
    ¬ (∀ y z : D, (∀ x, guardedMem mem inside x y ↔
      guardedMem mem inside x z) → y = z) := by
  intro he
  apply hne
  apply he
  intro _x
  simp [guardedMem, ha, hb]

/-- The order-theoretic lower-bound consequence of U2/U3. Here the ordinal
interface supplies beta < alpha → beta < height alpha, by membership
of input beta in V_height. U1 supplies that every height is worldly. -/
theorem unbounded_worldly_heights {O : Type u} [LT O]
    (height : O → O) (worldly : O → Prop)
    (unbounded : ∀ b : O, ∃ a, b < a)
    (u2domain : ∀ b a, b < a → b < height a)
    (u1 : ∀ a, worldly (height a)) :
    ∀ b, ∃ k, b < k ∧ worldly k := by
  intro b
  obtain ⟨a, ha⟩ := unbounded b
  exact ⟨height a, u2domain b a ha, u1 a⟩

/-- The arithmetic part of the first-GCH-failure characterization. -/
def FirstFailure (good : Nat → Prop) (n : Nat) : Prop :=
  (¬ good n) ∧ ∀ m, m < n → good m

theorem first_failure_unique {good : Nat → Prop} {m n : Nat}
    (hm : FirstFailure good m) (hn : FirstFailure good n) : m = n := by
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact False.elim (hm.1 (hn.2 m h))
  · exact h
  · exact False.elim (hn.1 (hm.2 n h))

theorem first_failure_defines {good : Nat → Prop} {n : Nat}
    (h : FirstFailure good n) : DefinesNat (fun x : Nat => x) (FirstFailure good) n :=
  ⟨h, fun _x hx => first_failure_unique hx h⟩

/-- The source's prime-exponent encoding of the four-component symbol
tuples for x0, membership, and c0, and then of their three-symbol sequence.
These use no equality abbreviation or expansion of Formalise(n). -/
def x0Code : Nat := 16 * 3^7 * 5 - 1
def memCode : Nat := 16 * 3^9 * 5^5 * 11^2 - 1
def c0Code : Nat := 16 * 3^6 - 1
def metaCode3 (a b c : Nat) : Nat := 8 * 3^a * 5^b * 7^c - 1
def singletonFormulaCode : Nat := metaCode3 x0Code memCode c0Code

theorem symbol_codes :
    x0Code = 174959 ∧ memCode = 119082149999 ∧ c0Code = 11663 := by
  decide

theorem metaCode3_bound (a b c B : Nat)
    (hsum : 1+a+b+c+1 ≤ B) : metaCode3 a b c < 10^B := by
  let e := 1+a+b+c
  have h1 : 8 * 3^a * 5^b * 7^c ≤ 10^e := by
    calc
      _ ≤ 10^1 * 10^a * 10^b * 10^c :=
        Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
            (Nat.pow_le_pow_left (by decide) _))
          (Nat.pow_le_pow_left (by decide) _)
      _ = 10^e := by simp only [e, Nat.pow_add]
  have h2 : 10^e < 10^(e+1) := by
    rw [Nat.pow_succ]
    have hp : 0 < 10^e := Nat.pow_pos (by decide)
    omega
  have h3 : 10^(e+1) ≤ 10^B :=
    Nat.pow_le_pow_right (by decide) hsum
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.sub_le _ _) h1) (Nat.lt_of_lt_of_le h2 h3)

theorem singleton_code_bound : singletonFormulaCode < 10^(10^13 : Nat) :=
  metaCode3_bound x0Code memCode c0Code _ (by decide)

/-- The alternative source dependence: a constant interpreted as {n} makes
the fixed membership formula define n. The abstract predicate is membership
in the chosen constant; a set-theoretic model supplies the singleton law. -/
theorem singleton_constant_defines {D : Type u} (num : Nat → D)
    (mem : D → D → Prop) (c : D) (n : Nat)
    (hs : ∀ x, mem x c ↔ x = num n) :
    DefinesNat num (fun x => mem x c) n :=
  ⟨(hs _).2 rfl, fun x hx => (hs x).1 hx⟩

/-- For the literal three-symbol code, any seed larger than the proved
symbolic bound admits the formula at CNF index zero. -/
theorem singleton_source_budget (seed : Nat) (hs : 10^(10^13 : Nat) ≤ seed) :
    (0, singletonFormulaCode) ∈ rectBudget seed := by
  have hc := Nat.lt_of_lt_of_le singleton_code_bound hs
  exact (mem_rectBudget 0 singletonFormulaCode seed).2
    ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hc, hc⟩

/-- A second unboundedness route, using a different model for each choice of
the unconstrained singleton constant. Realization in a repaired U hierarchy
is the explicit external premise hdef; no Henkin override is needed. -/
theorem singleton_tenfold_unbounded {D : Type u}
    (num : Nat → D) (hinj : ∀ a b, num a = num b → a = b)
    (Q : Nat → (Nat × Nat) → D → Prop) (i c seed : Nat)
    (hi : i < seed) (hc : c < seed)
    (hdef : ∀ N, DefinesNat num (Q N (i,c)) N) :
    ∀ b, ∃ N, b < iterate (fun n => lngnSum num (Q N) (rectBudget n)) 10 seed := by
  intro b
  let N := max seed (b+1)
  have hN : seed ≤ N := Nat.le_max_left _ _
  have hb : b < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  have hf : ∀ n, seed ≤ n → N ≤ lngnSum num (Q N) (rectBudget n) := by
    intro n hn
    exact lngn_ge_defined hinj (Q N) _
      ((mem_rectBudget i c n).2 ⟨by omega, by omega⟩) (hdef N)
  exact ⟨N, Nat.lt_of_lt_of_le hb
    (iterate_lower_bound _ seed N seed (Nat.le_refl _) hN hf 10 (by decide))⟩

end LNGN

#print axioms LNGN.original_instance_inconsistent
#print axioms LNGN.counterexample_no_single_variable
#print axioms LNGN.unary_henkin_exists
#print axioms LNGN.parameter_henkin_exists
#print axioms LNGN.witness_arbitrary_natural
#print axioms LNGN.mem_values
#print axioms LNGN.rayo_uniform_unbounded
#print axioms LNGN.lngn_witness_unbounded

#print axioms LNGN.lngn_tenfold_unbounded
#print axioms LNGN.rayo_le_lngn_add_one_of_coverage
#print axioms LNGN.values_nodup

#print axioms LNGN.u1_single_structure_impossible
#print axioms LNGN.guarded_membership_not_extensional
#print axioms LNGN.unbounded_worldly_heights
#print axioms LNGN.first_failure_defines

#print axioms LNGN.singleton_code_bound
#print axioms LNGN.singleton_constant_defines

#print axioms LNGN.singleton_source_budget
#print axioms LNGN.singleton_tenfold_unbounded
