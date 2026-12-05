module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Sign.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2209_03602.HormanderClosure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Hörmander Sign-Table Operators and Interval Analysis

This module defines the computable Hörmander sign-table step (`computeSignTable`,
`extendSignTable`, `splitIntervalCols`, `groupByOrder`) and establishes the real-closed
analytic primitives (`exists_cauchy_sign_bound`, `mono_interval_analysis`, `evalAtRootCol_eq`,
`exists_sign_iff_mem_cols`) needed to verify the sign table by induction on degree.
-/

namespace Papers.arxiv_2209_03602.Hormander

public section

open Polynomial

/-! ### Part 3: Computable 1D Hörmander Sign-Table Algorithm and Real-Closed Correctness -/

section SignTable

/-- Asymptotic sign at `±∞`: for nonzero `p : R[X]` over an ordered field, for `|x| > B`
the sign of `p.eval x` equals the sign of `p.leadingCoeff * x ^ p.natDegree`. -/
theorem exists_cauchy_sign_bound {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : Polynomial R) (hp : p ≠ 0) :
    ∃ B : R, 0 < B ∧ ∀ x : R, B < |x| →
      SignType.sign (p.eval x) =
        SignType.sign (p.leadingCoeff * x ^ p.natDegree) := by
  set d := p.natDegree
  set lc := p.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  let B : R := 1 + ∑ i ∈ Finset.range d, |p.coeff i / lc|
  have hBpos : 0 < B := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range d, |p.coeff i / lc| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨B, hBpos, fun x hx ↦ ?_⟩
  have hx1 : 1 < |x| := by
    have hsum : 0 ≤ ∑ i ∈ Finset.range d, |p.coeff i / lc| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hxne : x ≠ 0 := by
    intro h0; subst h0; simp at hx1; linarith
  have hxpow_ne : x ^ d ≠ 0 := pow_ne_zero d hxne
  have hsplit : p.eval x = lc * x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hfac : p.eval x =
      (lc * x ^ d) * (1 + ∑ i ∈ Finset.range d, (p.coeff i / lc) * x ^ i / x ^ d) := by
    rw [hsplit, mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hlc, hxpow_ne]
  have hsmall : |∑ i ∈ Finset.range d, (p.coeff i / lc) * x ^ i / x ^ d| < 1 := by
    calc |∑ i ∈ Finset.range d, (p.coeff i / lc) * x ^ i / x ^ d|
        ≤ ∑ i ∈ Finset.range d, |(p.coeff i / lc) * x ^ i / x ^ d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |p.coeff i / lc| / |x| := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          rw [abs_div, abs_mul, abs_pow, abs_pow]
          have hpowle : |x| ^ i * |x| ≤ |x| ^ d := by
            rw [← pow_succ]
            exact pow_le_pow_right₀ (le_of_lt hx1) (by omega)
          have hpos_d : 0 < |x| ^ d := pow_pos (by linarith) d
          have hpos_x : 0 < |x| := by linarith
          rw [div_le_div_iff₀ hpos_d hpos_x]
          have hnonneg : 0 ≤ |p.coeff i / lc| := abs_nonneg _
          nlinarith
      _ = (∑ i ∈ Finset.range d, |p.coeff i / lc|) / |x| := (Finset.sum_div _ _ _).symm
      _ < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
  have hpos_fac : 0 < 1 + ∑ i ∈ Finset.range d, (p.coeff i / lc) * x ^ i / x ^ d := by
    linarith [(abs_lt.1 hsmall).1]
  rw [hfac, sign_mul, sign_pos hpos_fac, mul_one]

/-- Sign of `p` at `-∞` given degree `k` and leading-coefficient sign `s`. -/
@[expose] def negInfSign (k : ℕ) (s : SignType) : SignType :=
  (if k % 2 == 0 then (1 : SignType) else -1) * s

theorem negInfSign_apply (k : ℕ) (s : SignType) :
    negInfSign k s = (if k % 2 == 0 then (1 : SignType) else -1) * s :=
  rfl

theorem sign_eval_pos_inf {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : Polynomial R} {B x : R}
    (hB : ∀ y : R, B < |y| → SignType.sign (p.eval y) =
      SignType.sign (p.leadingCoeff * y ^ p.natDegree))
    (hB0 : 0 ≤ B) (hx : B < x) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  have hx0 : 0 < x := lt_of_le_of_lt hB0 hx
  rw [hB x (by rwa [abs_of_pos hx0]), sign_mul,
    sign_pos (pow_pos hx0 _), mul_one]

theorem sign_eval_neg_inf {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : Polynomial R} {B x : R}
    (hB : ∀ y : R, B < |y| → SignType.sign (p.eval y) =
      SignType.sign (p.leadingCoeff * y ^ p.natDegree))
    (hB0 : 0 ≤ B) (hx : x < -B) :
    SignType.sign (p.eval x) = negInfSign p.natDegree (SignType.sign p.leadingCoeff) := by
  have hx0 : x < 0 := by linarith
  have habs : B < |x| := by rw [abs_of_neg hx0]; linarith
  rw [hB x habs, sign_mul, negInfSign, mul_comm]
  congr 1
  rcases Nat.even_or_odd p.natDegree with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod : p.natDegree % 2 = 0 := by omega
    rw [show (p.natDegree % 2 == 0) = true by simp [hmod], ite_eq_left rfl]
    have hpow : 0 < x ^ p.natDegree := by
      rw [ht, ← two_mul, pow_mul]; exact pow_pos (sq_pos_of_neg hx0) t
    exact sign_pos hpow
  · have hmod : p.natDegree % 2 = 1 := by omega
    rw [show (p.natDegree % 2 == 0) = false by simp [hmod], ite_eq_right Bool.false_ne_true]
    have hpow : x ^ p.natDegree < 0 := by
      rw [ht, pow_succ, pow_mul]
      have hsq : 0 < (x ^ 2) ^ t := pow_pos (sq_pos_of_neg hx0) t
      nlinarith
    exact sign_neg hpow

/-- Insert `x` into a strictly sorted list of equivalence classes under comparator `lt`. -/
@[expose] def insertClass {α : Type*} (lt : α → α → Bool) (x : α) :
    List (List α) → List (List α)
  | [] => [[x]]
  | c :: cs =>
    match c with
    | [] => insertClass lt x cs
    | y :: _ =>
      if lt x y then [x] :: c :: cs
      else if lt y x then c :: insertClass lt x cs
      else (x :: c) :: cs

@[simp]
theorem insertClass_cons_nil {α : Type*} (lt : α → α → Bool) (x : α) (cs : List (List α)) :
    insertClass lt x ([] :: cs) = insertClass lt x cs :=
  rfl

theorem insertClass_cons_cons {α : Type*} (lt : α → α → Bool) (x y : α)
    (ys : List α) (cs : List (List α)) :
    insertClass lt x ((y :: ys) :: cs) =
      if lt x y then [x] :: (y :: ys) :: cs
      else if lt y x then (y :: ys) :: insertClass lt x cs
      else (x :: y :: ys) :: cs :=
  rfl

/-- Group elements of `xs` into strictly increasing equivalence classes under `lt`. -/
@[expose] def groupByOrder {α : Type*} (lt : α → α → Bool) (xs : List α) : List (List α) :=
  xs.foldr (insertClass lt) []

/-- Value of a nonempty equivalence class under `val`. -/
@[expose] def classVal {α R : Type*} [Zero R] (val : α → R) : List α → R
  | [] => 0
  | y :: _ => val y

@[simp]
theorem classVal_cons {α R : Type*} [Zero R] (val : α → R) (y : α) (ys : List α) :
    classVal val (y :: ys) = val y :=
  rfl

/-- Index of the class containing `x` in `classes` (using `Nat` equality). -/
@[expose] def findClassIdx (classes : List (List ℕ)) (x : ℕ) : ℕ :=
  match classes with
  | [] => 0
  | c :: cs => if x ∈ c then 0 else 1 + findClassIdx cs x

theorem insertClass_spec {α R : Type*} [LinearOrder R] [Zero R]
    (lt : α → α → Bool) (val : α → R)
    (hlt : ∀ a b, lt a b = true ↔ val a < val b)
    (x : α) (cs : List (List α))
    (hne : ∀ c ∈ cs, c ≠ [])
    (heq : ∀ c ∈ cs, ∀ a ∈ c, val a = classVal val c)
    (hsort : (cs.map (classVal val)).Pairwise (· < ·)) :
    let cs' := insertClass lt x cs
    (∀ c ∈ cs', c ≠ []) ∧
    (∀ c ∈ cs', ∀ a ∈ c, val a = classVal val c) ∧
    (cs'.map (classVal val)).Pairwise (· < ·) ∧
    (∀ z, (∃ c ∈ cs', z ∈ c) ↔ z = x ∨ ∃ c ∈ cs, z ∈ c) := by
  induction cs with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [insertClass, List.mem_singleton] at hc
      subst hc; simp
    · intro c hc a ha
      simp only [insertClass, List.mem_singleton] at hc
      subst hc
      simp only [List.mem_singleton] at ha
      subst ha; rfl
    · simp [insertClass]
    · intro z; simp [insertClass]
  | cons c cs ih =>
    cases c with
    | nil => exact absurd rfl (hne [] (List.mem_cons_self ..))
    | cons y ys =>
      simp only [insertClass]
      have hne_cs : ∀ c' ∈ cs, c' ≠ [] := fun c' hc' ↦ hne c' (List.mem_cons_of_mem _ hc')
      have heq_cs : ∀ c' ∈ cs, ∀ a ∈ c', val a = classVal val c' :=
        fun c' hc' ↦ heq c' (List.mem_cons_of_mem _ hc')
      have hsort_cons := List.pairwise_cons.1 hsort
      by_cases hxy : lt x y = true
      · rw [ite_eq_left hxy]
        have hlt_xy : val x < val y := (hlt x y).1 hxy
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd'
          · simp
          · exact hne d hd'
        · intro d hd a ha
          rcases List.mem_cons.1 hd with rfl | hd'
          · simp only [List.mem_singleton] at ha; subst ha; rfl
          · exact heq d hd' a ha
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, hsort⟩
          intro r hr
          simp only [classVal]
          rcases List.mem_cons.1 hr with rfl | hr'
          · exact hlt_xy
          · exact lt_trans hlt_xy (hsort_cons.1 r hr')
        · intro z
          simp [List.mem_cons]
      · rw [ite_eq_right hxy]
        by_cases hyx : lt y x = true
        · rw [ite_eq_left hyx]
          have hlt_yx : val y < val x := (hlt y x).1 hyx
          obtain ⟨hne', heq', hsort', hmem'⟩ := ih hne_cs heq_cs hsort_cons.2
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro d hd
            rcases List.mem_cons.1 hd with rfl | hd'
            · simp
            · exact hne' d hd'
          · intro d hd a ha
            rcases List.mem_cons.1 hd with rfl | hd'
            · exact heq (y :: ys) (List.mem_cons_self ..) a ha
            · exact heq' d hd' a ha
          · simp only [List.map_cons, List.pairwise_cons, classVal]
            refine ⟨?_, hsort'⟩
            intro r hr
            rw [List.mem_map] at hr
            rcases hr with ⟨d, hd, rfl⟩
            have hd_ne := hne' d hd
            cases d with
            | nil => exact absurd rfl hd_ne
            | cons z zs =>
              have hz_in : ∃ c' ∈ insertClass lt x cs, z ∈ c' :=
                ⟨z :: zs, hd, List.mem_cons_self ..⟩
              rcases (hmem' z).1 hz_in with rfl | ⟨c', hc', hzc'⟩
              · exact hlt_yx
              · have hvalz := heq_cs c' hc' z hzc'
                change val y < val z
                rw [hvalz]
                exact hsort_cons.1 (classVal val c') (List.mem_map.2 ⟨c', hc', rfl⟩)
          · intro z
            constructor
            · rintro ⟨d, hd, hzd⟩
              rcases List.mem_cons.1 hd with rfl | hd'
              · exact Or.inr ⟨y :: ys, List.mem_cons_self .., hzd⟩
              · rcases (hmem' z).1 ⟨d, hd', hzd⟩ with rfl | ⟨c', hc', hzc'⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hzc'⟩
            · rintro (hzx | ⟨d, hd, hzd⟩)
              · subst hzx
                rcases (hmem' z).2 (Or.inl rfl) with ⟨d, hd, hzd⟩
                exact ⟨d, List.mem_cons_of_mem _ hd, hzd⟩
              · rcases List.mem_cons.1 hd with rfl | hd'
                · exact ⟨y :: ys, List.mem_cons_self .., hzd⟩
                · rcases (hmem' z).2 (Or.inr ⟨d, hd', hzd⟩) with ⟨e, he, hze⟩
                  exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
        · rw [ite_eq_right hyx]
          have hval_eq : val x = val y := by
            have h1 : ¬ val x < val y := fun h ↦ hxy ((hlt x y).2 h)
            have h2 : ¬ val y < val x := fun h ↦ hyx ((hlt y x).2 h)
            exact le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro d hd
            rcases List.mem_cons.1 hd with rfl | hd'
            · simp
            · exact hne_cs d hd'
          · intro d hd a ha
            rcases List.mem_cons.1 hd with rfl | hd'
            · simp only [classVal]
              rcases List.mem_cons.1 ha with rfl | ha'
              · rfl
              · rw [hval_eq]
                exact heq (y :: ys) (List.mem_cons_self ..) a ha'
            · exact heq_cs d hd' a ha
          · simp only [List.map_cons, classVal, hval_eq]
            exact hsort
          · intro z
            constructor
            · rintro ⟨d, hd, hzd⟩
              rcases List.mem_cons.1 hd with rfl | hd'
              · rcases List.mem_cons.1 hzd with rfl | hzd'
                · exact Or.inl rfl
                · exact Or.inr ⟨y :: ys, List.mem_cons_self .., hzd'⟩
              · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd', hzd⟩
            · rintro (hzx | ⟨d, hd, hzd⟩)
              · subst hzx
                exact ⟨z :: y :: ys, List.mem_cons_self .., List.mem_cons_self ..⟩
              · rcases List.mem_cons.1 hd with rfl | hd'
                · exact ⟨x :: y :: ys, List.mem_cons_self .., List.mem_cons_of_mem _ hzd⟩
                · exact ⟨d, List.mem_cons_of_mem _ hd', hzd⟩

theorem groupByOrder_spec {α R : Type*} [LinearOrder R] [Zero R]
    (lt : α → α → Bool) (val : α → R)
    (hlt : ∀ a b, lt a b = true ↔ val a < val b) (xs : List α) :
    let cs := groupByOrder lt xs
    (∀ c ∈ cs, c ≠ []) ∧
    (∀ c ∈ cs, ∀ a ∈ c, val a = classVal val c) ∧
    (cs.map (classVal val)).Pairwise (· < ·) ∧
    (∀ z, (∃ c ∈ cs, z ∈ c) ↔ z ∈ xs) := by
  induction xs with
  | nil =>
    refine ⟨fun _ h ↦ by simp [groupByOrder] at h, fun _ h ↦ by simp [groupByOrder] at h,
      by simp [groupByOrder], fun _ ↦ by simp [groupByOrder]⟩
  | cons x xs ih =>
    obtain ⟨hne, heq, hsort, hmem⟩ := ih
    obtain ⟨hne', heq', hsort', hmem'⟩ :=
      insertClass_spec lt val hlt x (groupByOrder lt xs) hne heq hsort
    refine ⟨hne', heq', hsort', fun z ↦ ?_⟩
    rw [groupByOrder, List.foldr_cons]
    exact (hmem' z).trans (by simp [hmem z])

theorem findClassIdx_spec (cs : List (List ℕ)) (x : ℕ)
    (hmem : ∃ c ∈ cs, x ∈ c) :
    findClassIdx cs x < cs.length ∧
    x ∈ cs.getD (findClassIdx cs x) [] := by
  induction cs with
  | nil => rcases hmem with ⟨_, hc, _⟩; simp at hc
  | cons c cs ih =>
    simp only [findClassIdx]
    by_cases hx : x ∈ c
    · rw [ite_eq_left hx]
      exact ⟨Nat.succ_pos _, by simpa using hx⟩
    · rw [ite_eq_right hx]
      have hmem' : ∃ d ∈ cs, x ∈ d := by
        rcases hmem with ⟨d, hd, hxd⟩
        rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd hxd hx
        · exact ⟨d, hd', hxd⟩
      obtain ⟨hlt, hin⟩ := ih hmem'
      refine ⟨by simp; omega, ?_⟩
      rw [Nat.add_comm]
      simpa using hin

/-- Compute the sign of polynomial `i` (of formal degree `k`) at an existing root column `col`. -/
@[expose] def evalAtRootCol (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (col : ℕ → SignType) (i : ℕ) : SignType :=
  if lcSign i == 0 then
    col (m.dropIdx i)
  else
    match (List.range m.size).find? (fun q ↦
      decide (2 ≤ m.len q ∧ m.len q ≤ k) && (lcSign q != 0) && (col q == 0)) with
    | some q => col (m.premIdx i q)
    | none => 0

/-- Extend an existing root column `col` from level `≤ k - 1` to level `≤ k`. -/
@[expose] def extendRootCol (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (col : ℕ → SignType) (i : ℕ) : SignType :=
  if m.len i == k + 1 then evalAtRootCol m lcSign k col i else col i

theorem extendRootCol_apply (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (col : ℕ → SignType) (i : ℕ) :
    extendRootCol m lcSign k col i =
      if m.len i == k + 1 then evalAtRootCol m lcSign k col i else col i :=
  rfl

/-- Left endpoint sign of polynomial `i` (formal degree `k`, nonzero leading coeff) on `I_j`. -/
@[expose] def leftEndSign (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) : SignType :=
  if j == 0 then negInfSign k (lcSign i)
  else evalAtRootCol m lcSign k (colsPrev.getD (2 * j - 1) (fun _ ↦ 0)) i

theorem leftEndSign_apply (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) :
    leftEndSign m lcSign k colsPrev j i =
      if j == 0 then negInfSign k (lcSign i)
      else evalAtRootCol m lcSign k (colsPrev.getD (2 * j - 1) (fun _ ↦ 0)) i :=
  rfl

/-- Right endpoint sign of polynomial `i` (formal degree `k`, nonzero leading coeff) on `I_j`. -/
@[expose] def rightEndSign (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) : SignType :=
  if 2 * j + 1 < colsPrev.length then
    evalAtRootCol m lcSign k (colsPrev.getD (2 * j + 1) (fun _ ↦ 0)) i
  else lcSign i

theorem rightEndSign_apply (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) :
    rightEndSign m lcSign k colsPrev j i =
      if 2 * j + 1 < colsPrev.length then
        evalAtRootCol m lcSign k (colsPrev.getD (2 * j + 1) (fun _ ↦ 0)) i
      else lcSign i :=
  rfl

/-- Whether polynomial `i` (formal degree `k`, nonzero leading coeff) has a root in `I_j`. -/
@[expose] def hasRootInInterval (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) : Bool :=
  (leftEndSign m lcSign k colsPrev j i * rightEndSign m lcSign k colsPrev j i) == -1

theorem hasRootInInterval_eq_true_iff (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) :
    hasRootInInterval m lcSign k colsPrev j i = true ↔
      leftEndSign m lcSign k colsPrev j i * rightEndSign m lcSign k colsPrev j i = -1 := by
  simp [hasRootInInterval]

theorem hasRootInInterval_eq_false_iff (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j i : ℕ) :
    hasRootInInterval m lcSign k colsPrev j i = false ↔
      leftEndSign m lcSign k colsPrev j i * rightEndSign m lcSign k colsPrev j i ≠ -1 := by
  simp [hasRootInInterval]

/-- Constant sign of a root-free polynomial `i` on `I_j`. -/
@[expose] def constIntervalSign (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (colI : ℕ → SignType) (j i : ℕ) : SignType :=
  let sL := leftEndSign m lcSign k colsPrev j i
  let sR := rightEndSign m lcSign k colsPrev j i
  if sL != 0 then sL else if sR != 0 then sR else colI (m.derivIdx i)

theorem constIntervalSign_apply (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (colI : ℕ → SignType) (j i : ℕ) :
    constIntervalSign m lcSign k colsPrev colI j i =
      let sL := leftEndSign m lcSign k colsPrev j i
      let sR := rightEndSign m lcSign k colsPrev j i
      if sL != 0 then sL else if sR != 0 then sR else colI (m.derivIdx i) :=
  rfl

/-- Strict root comparator between two degree-`k` polynomials `i₁, i₂` having roots in `I_j`. -/
@[expose] def rootLtInInterval (m : SystemMeta) (colI : ℕ → SignType) (i₁ i₂ : ℕ) : Bool :=
  colI (m.premIdx i₁ i₂) == colI (m.derivIdx i₁)

theorem rootLtInInterval_eq_true_iff (m : SystemMeta) (colI : ℕ → SignType) (i₁ i₂ : ℕ) :
    rootLtInInterval m colI i₁ i₂ = true ↔
      colI (m.premIdx i₁ i₂) = colI (m.derivIdx i₁) := by
  simp [rootLtInInterval]

/-- Sorted equivalence classes of degree-`k` polynomials having a root inside `I_j`. -/
@[expose] def intervalRootClasses (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j : ℕ) : List (List ℕ) :=
  let colI := colsPrev.getD (2 * j) (fun _ ↦ 0)
  let active := (List.range m.size).filter fun i ↦
    (m.len i == k + 1) && (lcSign i != 0) && hasRootInInterval m lcSign k colsPrev j i
  groupByOrder (rootLtInInterval m colI) active

/-- Emit the `2 * u + 1` columns replacing interval `I_j`, where `u` is the number of distinct
new degree-`k` roots inside `I_j`. -/
@[expose] def splitIntervalCols (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j : ℕ) : List (ℕ → SignType) :=
  let colI := colsPrev.getD (2 * j) (fun _ ↦ 0)
  let classes := intervalRootClasses m lcSign k colsPrev j
  let u := classes.length
  List.ofFn fun idx : Fin (2 * u + 1) ↦
    fun i ↦
      if m.len i == k + 1 then
        if lcSign i == 0 then colI (m.dropIdx i)
        else if hasRootInInterval m lcSign k colsPrev j i then
          let w := findClassIdx classes i
          let sL := leftEndSign m lcSign k colsPrev j i
          let sR := rightEndSign m lcSign k colsPrev j i
          if idx.1 < 2 * w + 1 then sL
          else if idx.1 == 2 * w + 1 then 0
          else sR
        else
          constIntervalSign m lcSign k colsPrev colI j i
      else colI i

theorem splitIntervalCols_length (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j : ℕ) :
    (splitIntervalCols m lcSign k colsPrev j).length =
      2 * (intervalRootClasses m lcSign k colsPrev j).length + 1 := by
  simp [splitIntervalCols]

theorem splitIntervalCols_getD (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) (j idx : ℕ)
    (hidx : idx < 2 * (intervalRootClasses m lcSign k colsPrev j).length + 1) (i : ℕ) :
    (splitIntervalCols m lcSign k colsPrev j).getD idx (fun _ ↦ 0) i =
      let colI := colsPrev.getD (2 * j) (fun _ ↦ 0)
      let classes := intervalRootClasses m lcSign k colsPrev j
      if m.len i == k + 1 then
        if lcSign i == 0 then colI (m.dropIdx i)
        else if hasRootInInterval m lcSign k colsPrev j i then
          let w := findClassIdx classes i
          let sL := leftEndSign m lcSign k colsPrev j i
          let sR := rightEndSign m lcSign k colsPrev j i
          if idx < 2 * w + 1 then sL
          else if idx == 2 * w + 1 then 0
          else sR
        else
          constIntervalSign m lcSign k colsPrev colI j i
      else colI i := by
  unfold splitIntervalCols
  rw [getD_eq_getElem _ _ (by simp [hidx]), List.getElem_ofFn]

/-- Prefix recursion assembling extended sign-table columns up through root index `j`. -/
@[expose] def extendSignTable.go (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) : ℕ → List (ℕ → SignType)
  | 0 => splitIntervalCols m lcSign k colsPrev 0
  | j + 1 =>
    extendSignTable.go m lcSign k colsPrev j ++
      [extendRootCol m lcSign k (colsPrev.getD (2 * j + 1) (fun _ ↦ 0))] ++
      splitIntervalCols m lcSign k colsPrev (j + 1)

/-- Extend a sign table from formal degree `≤ k - 1` to formal degree `≤ k` (`k ≥ 1`). -/
@[expose] def extendSignTable (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) : List (ℕ → SignType) :=
  extendSignTable.go m lcSign k colsPrev (colsPrev.length / 2)

theorem extendSignTable_eq_go (m : SystemMeta) (lcSign : ℕ → SignType) (k : ℕ)
    (colsPrev : List (ℕ → SignType)) :
    extendSignTable m lcSign k colsPrev =
      extendSignTable.go m lcSign k colsPrev (colsPrev.length / 2) :=
  rfl

/-- Computably build the Hörmander sign table up to formal degree `k`. -/
@[expose] def computeSignTable (m : SystemMeta) (lcSign : ℕ → SignType) :
    ℕ → List (ℕ → SignType)
  | 0 => [fun i ↦ if m.len i == 1 then lcSign i else 0]
  | k + 1 => extendSignTable m lcSign (k + 1) (computeSignTable m lcSign k)

/-- Membership of `x : R` in the `j`-th open interval defined by a sorted list `roots : List R`. -/
@[expose] def InOpenInterval {R : Type*} [LinearOrder R] (roots : List R) (j : ℕ) (x : R) : Prop :=
  (∀ h : 0 < j, ∀ h' : j - 1 < roots.length, roots[j - 1] < x) ∧
  (∀ h : j < roots.length, x < roots[j])

/-- Semantic correctness predicate for a sign table `(roots, cols)` up to formal degree `k`. -/
structure IsSignTableFor {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m : SystemMeta) (P : ℕ → Polynomial R) (k : ℕ)
    (roots : List R) (cols : List (ℕ → SignType)) : Prop where
  sorted : roots.Pairwise (· < ·)
  mem_roots : ∀ r : R, r ∈ roots ↔
    ∃ i < m.size, m.len i ≤ k + 1 ∧ P i ≠ 0 ∧ (P i).eval r = 0
  cols_len : cols.length = 2 * roots.length + 1
  at_root : ∀ j (hj : j < roots.length), ∀ i < m.size, m.len i ≤ k + 1 →
    cols.getD (2 * j + 1) (fun _ ↦ 0) i = SignType.sign ((P i).eval roots[j])
  on_interval : ∀ j ≤ roots.length, ∀ x : R, InOpenInterval roots j x →
    ∀ i < m.size, m.len i ≤ k + 1 →
    cols.getD (2 * j) (fun _ ↦ 0) i = SignType.sign ((P i).eval x)

theorem exists_inOpenInterval {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (roots : List R) (hsort : roots.Pairwise (· < ·))
    (j : ℕ) (hj : j ≤ roots.length) : ∃ x : R, InOpenInterval roots j x := by
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hnil : roots.length = 0
    · exact ⟨0, fun h _ ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ absurd h (by omega)⟩
    · refine ⟨roots[0]'(by omega) - 1, fun h _ ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ ?_⟩
      linarith
  · by_cases htop : j < roots.length
    · refine ⟨(roots[j - 1]'(by omega) + roots[j]'htop) / 2, ?_, ?_⟩
      · intro _ _
        have hlt : roots[j - 1]'(by omega) < roots[j]'htop :=
          List.pairwise_iff_getElem.1 hsort (j - 1) j (by omega) htop (by omega)
        linarith
      · intro _
        have hlt : roots[j - 1]'(by omega) < roots[j]'htop :=
          List.pairwise_iff_getElem.1 hsort (j - 1) j (by omega) htop (by omega)
        linarith
    · refine ⟨roots[j - 1]'(by omega) + 1, fun _ _ ↦ by linarith, fun h ↦ absurd h htop⟩

theorem mem_roots_or_inOpenInterval {R : Type*} [LinearOrder R]
    (roots : List R) (hsort : roots.Pairwise (· < ·)) (x : R) :
    (∃ j : ℕ, ∃ hj : j < roots.length, x = roots[j]) ∨
    (∃ j ≤ roots.length, InOpenInterval roots j x) := by
  induction roots with
  | nil => exact Or.inr ⟨0, le_refl 0, fun h _ ↦ absurd h (Nat.lt_irrefl 0), fun h ↦ by simp at h⟩
  | cons r rs ih =>
    have hcons := List.pairwise_cons.1 hsort
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · exact Or.inr ⟨0, Nat.zero_le _, fun h _ ↦ absurd h (Nat.lt_irrefl 0), fun _ ↦ hlt⟩
    · exact Or.inl ⟨0, Nat.succ_pos _, rfl⟩
    · rcases ih hcons.2 with ⟨j, hj, rfl⟩ | ⟨j, hj, hL, hR⟩
      · exact Or.inl ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
      · refine Or.inr ⟨j + 1, Nat.succ_le_succ hj, ?_, ?_⟩
        · intro _ _
          cases j with
          | zero => exact hgt
          | succ j' => exact hL (Nat.succ_pos j') (by simpa using hj)
        · intro hlt'
          exact hR (Nat.lt_of_succ_lt_succ hlt')

/-- From a valid sign table up to `D`, realizable sign vectors over `R` are exactly the columns
of `cols`. -/
theorem exists_sign_iff_mem_cols {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : SystemMeta} {P : ℕ → Polynomial R} {D : ℕ}
    {roots : List R} {cols : List (ℕ → SignType)}
    (ht : IsSignTableFor m P D roots cols)
    (hlen : ∀ i < m.size, m.len i ≤ D + 1) (σ : ℕ → SignType) :
    (∃ x : R, ∀ i < m.size, SignType.sign ((P i).eval x) = σ i) ↔
    ∃ col ∈ cols, ∀ i < m.size, col i = σ i := by
  constructor
  · rintro ⟨x, hx⟩
    rcases mem_roots_or_inOpenInterval roots ht.sorted x with ⟨j, hj, rfl⟩ | ⟨j, hj, hint⟩
    · refine ⟨cols.getD (2 * j + 1) (fun _ ↦ 0), ?_, fun i hi ↦ ?_⟩
      · rw [getD_eq_getElem _ _ (by rw [ht.cols_len]; omega)]
        exact List.getElem_mem _
      · rw [ht.at_root j hj i hi (hlen i hi), hx i hi]
    · refine ⟨cols.getD (2 * j) (fun _ ↦ 0), ?_, fun i hi ↦ ?_⟩
      · rw [getD_eq_getElem _ _ (by rw [ht.cols_len]; omega)]
        exact List.getElem_mem _
      · rw [ht.on_interval j hj x hint i hi (hlen i hi), hx i hi]
  · rintro ⟨col, hcol, hσ⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcol
    rw [ht.cols_len] at hidx
    rcases Nat.even_or_odd idx with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hjle : j ≤ roots.length := by omega
      obtain ⟨x, hx⟩ := exists_inOpenInterval roots ht.sorted j hjle
      refine ⟨x, fun i hi ↦ ?_⟩
      rw [← ht.on_interval j hjle x hx i hi (hlen i hi)]
      have hget : cols.getD (2 * j) (fun _ ↦ 0) = cols[idx] := by
        rw [getD_eq_getElem _ _ (by rw [ht.cols_len]; omega)]
        congr 1; omega
      rw [hget]
      exact hσ i hi
    · have hjlt : j < roots.length := by omega
      refine ⟨roots[j], fun i hi ↦ ?_⟩
      rw [← ht.at_root j hjlt i hi (hlen i hi)]
      have hget : cols.getD (2 * j + 1) (fun _ ↦ 0) = cols[idx] := by
        rw [getD_eq_getElem _ _ (by rw [ht.cols_len]; omega)]
        congr 1; omega
      rw [hget]
      exact hσ i hi

/-- Find an active (nonzero leading coeff) polynomial of degree `≤ k - 1` vanishing at `r`. -/
theorem exists_active_root_poly {A R : Type*} [CommRing A] [CommRing R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R)
    {k : ℕ} {i₀ : ℕ} (hi₀ : i₀ < sys.polys.length) (hlen₀ : (sys.polys.getD i₀ []).length ≤ k)
    {r : R} (hne : evalPoly1 φ (sys.polys.getD i₀ []) ≠ 0)
    (hroot : (evalPoly1 φ (sys.polys.getD i₀ [])).eval r = 0) :
    ∃ q < sys.polys.length,
      2 ≤ (sys.polys.getD q []).length ∧ (sys.polys.getD q []).length ≤ k ∧
      φ ((sys.polys.getD q []).getLastD 0) ≠ 0 ∧
      (evalPoly1 φ (sys.polys.getD q [])).eval r = 0 := by
  suffices ∀ L : ℕ, ∀ i < sys.polys.length, (sys.polys.getD i []).length = L → L ≤ k →
      evalPoly1 φ (sys.polys.getD i []) ≠ 0 →
      (evalPoly1 φ (sys.polys.getD i [])).eval r = 0 →
      ∃ q < sys.polys.length,
        2 ≤ (sys.polys.getD q []).length ∧ (sys.polys.getD q []).length ≤ k ∧
        φ ((sys.polys.getD q []).getLastD 0) ≠ 0 ∧
        (evalPoly1 φ (sys.polys.getD q [])).eval r = 0 by
    exact this _ i₀ hi₀ rfl hlen₀ hne hroot
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro i hi hL hLk hne_i hroot_i
    have hpos : 1 ≤ (sys.polys.getD i []).length := hclosed.len_pos i hi
    have hge2 : 2 ≤ L := by
      by_contra hlt2
      have hL1 : (sys.polys.getD i []).length = 1 := by omega
      cases hcs : sys.polys.getD i [] with
      | nil =>
        have hlen0 : (sys.polys.getD i []).length = 0 := by rw [hcs]; rfl
        omega
      | cons c tail =>
        cases tail with
        | cons b ts =>
          have hlen2 : (sys.polys.getD i []).length = ts.length + 2 := by rw [hcs]; rfl
          omega
        | nil =>
          rw [hcs] at hne_i hroot_i
          simp only [evalPoly1_cons, evalPoly1_nil, mul_zero, add_zero, Polynomial.eval_C]
            at hroot_i
          apply hne_i
          simp [hroot_i]
    by_cases hlast : φ ((sys.polys.getD i []).getLastD 0) = 0
    · obtain ⟨hdrop_lt, hdrop_eq⟩ := hclosed.drop_ok i hi (by omega)
      have hdrop_len : (sys.polys.getD (sys.dropIdx i) []).length = L - 1 := by
        rw [hdrop_eq, List.length_dropLast, hL]
      have hdrop_eval : evalPoly1 φ (sys.polys.getD (sys.dropIdx i) []) =
          evalPoly1 φ (sys.polys.getD i []) := by
        rw [hdrop_eq]
        exact evalPoly1_dropLast_of_last_eq_zero φ _ (by omega) hlast
      exact ih (L - 1) (by omega) (sys.dropIdx i) hdrop_lt hdrop_len (by omega)
        (by rwa [hdrop_eval]) (by rwa [hdrop_eval])
    · exact ⟨i, hi, by omega, by omega, hlast, hroot_i⟩

theorem evalAtRootCol_eq {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R)
    {k : ℕ} (hk : 1 ≤ k) {col : ℕ → SignType} {r : R}
    (hcol : ∀ q < sys.polys.length, (sys.polys.getD q []).length ≤ k →
      col q = SignType.sign ((evalPoly1 φ (sys.polys.getD q [])).eval r))
    (hr : ∃ i₀ < sys.polys.length, (sys.polys.getD i₀ []).length ≤ k ∧
      evalPoly1 φ (sys.polys.getD i₀ []) ≠ 0 ∧
      (evalPoly1 φ (sys.polys.getD i₀ [])).eval r = 0)
    {i : ℕ} (hi : i < sys.polys.length) (hli : (sys.polys.getD i []).length = k + 1) :
    evalAtRootCol sys.toMeta (fun j ↦ SignType.sign (φ ((sys.polys.getD j []).getLastD 0)))
      k col i = SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).eval r) := by
  set m := sys.toMeta
  set lcSign : ℕ → SignType := fun j ↦ SignType.sign (φ ((sys.polys.getD j []).getLastD 0))
  unfold evalAtRootCol
  by_cases hlc : lcSign i = 0
  · rw [show (lcSign i == 0) = true by simp [hlc], ite_eq_left rfl]
    have hlast0 : φ ((sys.polys.getD i []).getLastD 0) = 0 := sign_eq_zero_iff.1 hlc
    obtain ⟨hd_lt, hd_eq⟩ := hclosed.drop_ok i hi (by omega)
    have hd_len : (sys.polys.getD (sys.dropIdx i) []).length ≤ k := by
      rw [hd_eq, List.length_dropLast, hli]; omega
    change col (sys.dropIdx i) = _
    rw [hcol _ hd_lt hd_len, hd_eq, evalPoly1_dropLast_of_last_eq_zero φ _ (by omega) hlast0]
  · rw [show (lcSign i == 0) = false by simp [hlc], ite_eq_right Bool.false_ne_true]
    set pred : ℕ → Bool := fun q ↦
      decide (2 ≤ m.len q ∧ m.len q ≤ k) && (lcSign q != 0) && (col q == 0)
    rcases hr with ⟨i₀, hi₀, hlen₀, hne₀, hroot₀⟩
    obtain ⟨q₀, hq₀_lt, hq₀_ge2, hq₀_le, hq₀_last, hq₀_root⟩ :=
      exists_active_root_poly hclosed φ hi₀ hlen₀ hne₀ hroot₀
    have hq₀_pred : pred q₀ = true := by
      have hc0 : col q₀ = 0 := by rw [hcol q₀ hq₀_lt hq₀_le, hq₀_root, sign_zero]
      have hlcne : lcSign q₀ ≠ 0 := by intro h; exact hq₀_last (sign_eq_zero_iff.1 h)
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
      exact ⟨⟨⟨hq₀_ge2, hq₀_le⟩, hlcne⟩, hc0⟩
    have hsome : ((List.range m.size).find? pred).isSome := by
      rw [List.find?_isSome]
      exact ⟨q₀, List.mem_range.2 hq₀_lt, hq₀_pred⟩
    cases hfind : (List.range m.size).find? pred with
    | none => simp [hfind] at hsome
    | some q =>
      have hq_mem : q ∈ List.range m.size := List.mem_of_find?_eq_some hfind
      have hq_pred : pred q = true := List.find?_some hfind
      rw [List.mem_range] at hq_mem
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hq_pred
      obtain ⟨⟨⟨hq_ge2, hq_le⟩, hq_lcne⟩, hq_col0⟩ := hq_pred
      have hq_ge2' : 2 ≤ (sys.polys.getD q []).length := hq_ge2
      have hq_le' : (sys.polys.getD q []).length ≤ k := hq_le
      have hq_last : φ ((sys.polys.getD q []).getLastD 0) ≠ 0 :=
        fun h0 ↦ hq_lcne (by
          change SignType.sign (φ ((sys.polys.getD q []).getLastD 0)) = 0
          rw [h0, sign_zero])
      have hq_root : (evalPoly1 φ (sys.polys.getD q [])).eval r = 0 := by
        rw [hcol q hq_mem hq_le'] at hq_col0
        exact sign_eq_zero_iff.1 hq_col0
      obtain ⟨hpr_lt, hpr_eq⟩ := hclosed.prem_ok i hi q hq_mem (by omega) (by omega)
      have hpr_len : (sys.polys.getD (sys.premIdx i q) []).length ≤ k := by
        rw [hpr_eq, premPoly1_length _ _ (by omega) (by omega)]; omega
      change col (sys.premIdx i q) = _
      rw [hcol _ hpr_lt hpr_len, hpr_eq]
      exact (sign_eval_eq_sign_eval_premPoly1 φ _ _ (by omega) (by omega) hq_last hq_root).symm

/-- Real-closed interval trichotomy for a strictly monotone polynomial `p` on `[a, b]`:
its sign at every `x ∈ (a, b)` and existence/uniqueness of a root in `(a, b)` are completely
determined by `sign (p.eval a)`, `sign (p.eval b)`, and the constant nonzero sign of `p'`. -/
theorem mono_interval_analysis {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R]
    (p : Polynomial R) {a b : R} (hab : a < b) {sd : SignType} (hsd_ne : sd ≠ 0)
    (hderiv : ∀ x ∈ Set.Ioo a b, SignType.sign (p.derivative.eval x) = sd) :
    let sL := SignType.sign (p.eval a)
    let sR := SignType.sign (p.eval b)
    (sL * sR = -1 →
      ∃! ξ : R, ξ ∈ Set.Ioo a b ∧ p.eval ξ = 0 ∧
        (∀ x ∈ Set.Ioo a ξ, SignType.sign (p.eval x) = sL) ∧
        (∀ x ∈ Set.Ioo ξ b, SignType.sign (p.eval x) = sR) ∧
        (∀ x ∈ Set.Ioo a b, x < ξ → SignType.sign (p.eval x) = -sd) ∧
        (∀ x ∈ Set.Ioo a b, ξ < x → SignType.sign (p.eval x) = sd)) ∧
    (sL * sR ≠ -1 →
      (∀ x ∈ Set.Ioo a b, p.eval x ≠ 0) ∧
      ∀ x ∈ Set.Ioo a b, SignType.sign (p.eval x) =
        if sL ≠ 0 then sL else if sR ≠ 0 then sR else sd) := by
  have hmono_or_anti : (sd = 1 ∧ StrictMonoOn p.eval (Set.Icc a b)) ∨
      (sd = -1 ∧ StrictAntiOn p.eval (Set.Icc a b)) := by
    cases sd with
    | zero => exact absurd rfl hsd_ne
    | pos =>
      refine Or.inl ⟨rfl, Polynomial.strictMonoOn_of_derivative_pos p fun x hx ↦ ?_⟩
      exact sign_eq_one_iff.1 (hderiv x hx)
    | neg =>
      refine Or.inr ⟨rfl, Polynomial.strictAntiOn_of_derivative_neg p fun x hx ↦ ?_⟩
      exact sign_eq_neg_one_iff.1 (hderiv x hx)
  set sL := SignType.sign (p.eval a)
  set sR := SignType.sign (p.eval b)
  constructor
  · intro hopp
    have hmul_neg : p.eval a * p.eval b < 0 := by
      have : SignType.sign (p.eval a * p.eval b) = -1 := by
        rw [sign_mul]; exact hopp
      exact sign_eq_neg_one_iff.1 this
    obtain ⟨ξ, hξ_mem, hξ_root⟩ := Polynomial.exists_root_Ioo_of_mul_neg p hab hmul_neg
    refine ⟨ξ, ⟨hξ_mem, hξ_root, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      rcases hmono_or_anti with ⟨rfl, hm⟩ | ⟨rfl, ha⟩
      · have h1 : p.eval a < p.eval x := hm ⟨le_refl a, le_of_lt hab⟩
          ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hξ_mem.2)⟩ hx.1
        have h2 : p.eval x < p.eval ξ := hm ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hξ_mem.2)⟩
          ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩ hx.2
        rw [hξ_root] at h2
        rw [sign_neg h2]; exact (sign_neg (lt_trans h1 h2)).symm
      · have h1 : p.eval x < p.eval a := ha ⟨le_refl a, le_of_lt hab⟩
          ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hξ_mem.2)⟩ hx.1
        have h2 : p.eval ξ < p.eval x := ha ⟨le_of_lt hx.1, le_of_lt (lt_trans hx.2 hξ_mem.2)⟩
          ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩ hx.2
        rw [hξ_root] at h2
        rw [sign_pos h2]; exact (sign_pos (lt_trans h2 h1)).symm
    · intro x hx
      rcases hmono_or_anti with ⟨rfl, hm⟩ | ⟨rfl, ha⟩
      · have h1 : p.eval ξ < p.eval x := hm ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
          ⟨le_of_lt (lt_trans hξ_mem.1 hx.1), le_of_lt hx.2⟩ hx.1
        have h2 : p.eval x < p.eval b := hm ⟨le_of_lt (lt_trans hξ_mem.1 hx.1), le_of_lt hx.2⟩
          ⟨le_of_lt hab, le_refl b⟩ hx.2
        rw [hξ_root] at h1
        rw [sign_pos h1]; exact (sign_pos (lt_trans h1 h2)).symm
      · have h1 : p.eval x < p.eval ξ := ha ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
          ⟨le_of_lt (lt_trans hξ_mem.1 hx.1), le_of_lt hx.2⟩ hx.1
        have h2 : p.eval b < p.eval x := ha ⟨le_of_lt (lt_trans hξ_mem.1 hx.1), le_of_lt hx.2⟩
          ⟨le_of_lt hab, le_refl b⟩ hx.2
        rw [hξ_root] at h1
        rw [sign_neg h1]; exact (sign_neg (lt_trans h2 h1)).symm
    · intro x hx hlt
      rcases hmono_or_anti with ⟨rfl, hm⟩ | ⟨rfl, ha⟩
      · have h2 : p.eval x < p.eval ξ := hm ⟨le_of_lt hx.1, le_of_lt hx.2⟩
          ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩ hlt
        rw [hξ_root] at h2
        exact sign_neg h2
      · have h2 : p.eval ξ < p.eval x := ha ⟨le_of_lt hx.1, le_of_lt hx.2⟩
          ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩ hlt
        rw [hξ_root] at h2
        exact sign_pos h2
    · intro x hx hgt
      rcases hmono_or_anti with ⟨rfl, hm⟩ | ⟨rfl, ha⟩
      · have h1 : p.eval ξ < p.eval x := hm ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
          ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hgt
        rw [hξ_root] at h1
        exact sign_pos h1
      · have h1 : p.eval x < p.eval ξ := ha ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
          ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hgt
        rw [hξ_root] at h1
        exact sign_neg h1
    · rintro η ⟨hη_mem, hη_root, _⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hmono_or_anti with ⟨_, hm⟩ | ⟨_, ha⟩
        · have := hm ⟨le_of_lt hη_mem.1, le_of_lt hη_mem.2⟩
            ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩ hlt
          linarith
        · have := ha ⟨le_of_lt hη_mem.1, le_of_lt hη_mem.2⟩
            ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩ hlt
          linarith
      · rcases hmono_or_anti with ⟨_, hm⟩ | ⟨_, ha⟩
        · have := hm ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
            ⟨le_of_lt hη_mem.1, le_of_lt hη_mem.2⟩ hgt
          linarith
        · have := ha ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
            ⟨le_of_lt hη_mem.1, le_of_lt hη_mem.2⟩ hgt
          linarith
  · intro hnotopp
    have hmul_nn : 0 ≤ p.eval a * p.eval b := by
      by_contra hneg
      push Not at hneg
      apply hnotopp
      rw [← sign_mul]
      exact sign_neg hneg
    have hsign_val : ∀ x ∈ Set.Ioo a b,
        (SignType.sign (p.eval x) = if sL ≠ 0 then sL else if sR ≠ 0 then sR else sd) ∧
        p.eval x ≠ 0 := by
      intro x hx
      rcases hmono_or_anti with ⟨rfl, hm⟩ | ⟨rfl, ha⟩
      · have hax : p.eval a < p.eval x :=
          hm ⟨le_refl a, le_of_lt hab⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
        have hxb : p.eval x < p.eval b :=
          hm ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hab, le_refl b⟩ hx.2
        have hcase : 0 < p.eval x ∨ p.eval x < 0 := by
          rcases lt_trichotomy (p.eval a) 0 with ha_neg | ha_zero | ha_pos
          · have hb_le : p.eval b ≤ 0 := by nlinarith
            exact Or.inr (lt_of_lt_of_le hxb hb_le)
          · exact Or.inl (by linarith)
          · exact Or.inl (lt_trans ha_pos hax)
        rcases hcase with hx_pos | hx_neg
        · refine ⟨?_, ne_of_gt hx_pos⟩
          rw [sign_pos hx_pos]
          have ha_nn : 0 ≤ p.eval a := by
            by_contra hlt; push Not at hlt
            have hb_pos : 0 < p.eval b := lt_trans hx_pos hxb
            nlinarith
          rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
          · have hsL : sL = 0 := by simp [sL, ← ha0]
            have hsR : sR = 1 := sign_pos (lt_trans hx_pos hxb)
            simp [hsL, hsR]
          · have hsL : sL = 1 := sign_pos ha_pos
            simp [hsL]
        · refine ⟨?_, ne_of_lt hx_neg⟩
          rw [sign_neg hx_neg]
          have ha_neg : p.eval a < 0 := lt_trans hax hx_neg
          have hsL : sL = -1 := sign_neg ha_neg
          simp [hsL]
      · have hax : p.eval x < p.eval a :=
          ha ⟨le_refl a, le_of_lt hab⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1
        have hxb : p.eval b < p.eval x :=
          ha ⟨le_of_lt hx.1, le_of_lt hx.2⟩ ⟨le_of_lt hab, le_refl b⟩ hx.2
        have hcase : 0 < p.eval x ∨ p.eval x < 0 := by
          rcases lt_trichotomy (p.eval a) 0 with ha_neg | ha_zero | ha_pos
          · exact Or.inr (lt_trans hax ha_neg)
          · exact Or.inr (by linarith)
          · have hb_ge : 0 ≤ p.eval b := by nlinarith
            exact Or.inl (lt_of_le_of_lt hb_ge hxb)
        rcases hcase with hx_pos | hx_neg
        · refine ⟨?_, ne_of_gt hx_pos⟩
          rw [sign_pos hx_pos]
          have ha_pos : 0 < p.eval a := lt_trans hx_pos hax
          have hsL : sL = 1 := sign_pos ha_pos
          simp [hsL]
        · refine ⟨?_, ne_of_lt hx_neg⟩
          rw [sign_neg hx_neg]
          have ha_le : p.eval a ≤ 0 := by
            by_contra hgt; push Not at hgt
            have hb_neg : p.eval b < 0 := lt_trans hxb hx_neg
            nlinarith
          rcases eq_or_lt_of_le ha_le with ha0 | ha_neg
          · have hsL : sL = 0 := by simp [sL, ha0]
            have hsR : sR = -1 := sign_neg (lt_trans hxb hx_neg)
            simp [hsL, hsR]
          · have hsL : sL = -1 := sign_neg ha_neg
            simp [hsL]
    exact ⟨fun x hx ↦ (hsign_val x hx).2, fun x hx ↦ (hsign_val x hx).1⟩

/-- Existence of a uniform Cauchy sentinel `M > 0` exceeding all `roots`, all Cauchy bounds of
nonzero `P i` (`i < N`), and any extra floor `M₀`. -/
theorem exists_uniform_sentinel {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (N : ℕ) (P : ℕ → Polynomial R) (roots : List R) (M₀ : R) :
    ∃ M : R, 0 < M ∧ M₀ < M ∧ (∀ r ∈ roots, |r| < M) ∧
      ∀ i < N, P i ≠ 0 → ∀ x : R, M ≤ |x| →
        SignType.sign ((P i).eval x) =
          SignType.sign ((P i).leadingCoeff * x ^ (P i).natDegree) := by
  have hbound_each : ∀ i : Fin N, ∃ B : R, 0 < B ∧
      (P i ≠ 0 → ∀ x : R, B < |x| →
        SignType.sign ((P i).eval x) =
          SignType.sign ((P i).leadingCoeff * x ^ (P i).natDegree)) := by
    intro i
    by_cases hp : P i = 0
    · exact ⟨1, one_pos, fun h ↦ absurd hp h⟩
    · obtain ⟨B, hBpos, hB⟩ := exists_cauchy_sign_bound (P i) hp
      exact ⟨B, hBpos, fun _ ↦ hB⟩
  choose B hBpos hB using hbound_each
  let M : R := max (max 1 (M₀ + 1))
    (max (roots.foldr (fun r acc ↦ max (|r| + 1) acc) 0)
      (∑ i : Fin N, (B i + 1)))
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMM₀ : M₀ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMroots : ∀ r ∈ roots, |r| + 1 ≤ M := by
    have hfold : ∀ (l : List R), ∀ r ∈ l, |r| + 1 ≤ l.foldr (fun r acc ↦ max (|r| + 1) acc) 0 := by
      intro l
      induction l with
      | nil => intro r hr; simp at hr
      | cons a l ih =>
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact le_max_left _ _
        · exact le_trans (ih r hr') (le_max_right _ _)
    intro r hr
    exact le_trans (hfold roots r hr) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMB : ∀ i : Fin N, B i < M := by
    intro i
    have hle : B i + 1 ≤ ∑ j : Fin N, (B j + 1) :=
      Finset.single_le_sum (f := fun j ↦ B j + 1) (fun j _ ↦ by linarith [hBpos j])
        (Finset.mem_univ i)
    have hle2 : ∑ j : Fin N, (B j + 1) ≤ M :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨M, by linarith, by linarith, fun r hr ↦ by linarith [hMroots r hr],
    fun i hi hne x hx ↦ ?_⟩
  exact hB ⟨i, hi⟩ hne x (lt_of_lt_of_le (hMB ⟨i, hi⟩) hx)


end SignTable

end

end Papers.arxiv_2209_03602.Hormander
