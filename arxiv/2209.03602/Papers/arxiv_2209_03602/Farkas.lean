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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Polynomial Inequality Systems and Farkas' Lemma

This module introduces the core vocabulary of Section 3.2 (`section:toolkit`) of
*Template-based Program Synthesis using Stellensätze* (`arXiv:2209.03602`): polynomial
inequalities with strict (`>`) and non-strict (`≥`) comparators, satisfaction sets `sat`,
closure systems, strong positivity (`StrongPos`), and affine systems.

It proves **Theorem 1** (`thm:Farkas'`, `main.tex:689-710`, Farkas' Lemma) and
**Corollary 1** (`thm:farkas_2`, `main.tex:713-725`, Farkas' Lemma with strict
inequalities) under standard Lean axioms, building directly on
`TauCeti.Geometry.Convex.Cone.Alternative` (Tucker's theorem).

## Main definitions

* `Papers.arxiv_2209_03602.CmpOp`: comparison operator `ge` (`≥ 0`) or `gt` (`> 0`).
* `Papers.arxiv_2209_03602.PolyIneq`: a single polynomial inequality `g ⋈ 0`.
* `Papers.arxiv_2209_03602.PolySystem`: a finite indexed family of polynomial inequalities.
* `Papers.arxiv_2209_03602.PolySystem.sat`: the solution set `SAT(Φ) ⊆ (Fin n → ℝ)`.
* `Papers.arxiv_2209_03602.PolySystem.closureSystem`: the relaxed system `Φ̄`.
* `Papers.arxiv_2209_03602.StrongPos`: strong positivity `X ⊨ g ≫ 0`.
* `Papers.arxiv_2209_03602.AffineForm`: an affine form `c₀ + ∑ j, cⱼ xⱼ`.

## Main results

* `Papers.arxiv_2209_03602.farkas_entails_iff`: Theorem 1 (`thm:Farkas'`), entailment part.
* `Papers.arxiv_2209_03602.farkas_unsat_iff`: Theorem 1 (`thm:Farkas'`), unsatisfiability part.
* `Papers.arxiv_2209_03602.farkas_strict_entails_iff`: Corollary 1 (`thm:farkas_2`),
  entailment part with strict and non-strict inequalities.
* `Papers.arxiv_2209_03602.farkas_strict_unsat_iff`: Corollary 1 (`thm:farkas_2`),
  unsatisfiability part with strict and non-strict inequalities.
-/

public section

namespace Papers.arxiv_2209_03602

open MvPolynomial

/-- Comparison operator for a polynomial inequality against zero: `ge` (`≥ 0`) or `gt` (`> 0`). -/
inductive CmpOp : Type
  | ge : CmpOp
  | gt : CmpOp
  deriving DecidableEq, Repr

/-- Semantics of a comparison operator against zero in a preorder with zero. -/
@[expose] def CmpOp.holds {α : Type*} [Preorder α] [Zero α] : CmpOp → α → Prop
  | .ge, x => 0 ≤ x
  | .gt, x => 0 < x

@[simp]
theorem CmpOp.holds_ge {α : Type*} [Preorder α] [Zero α] (x : α) :
    CmpOp.ge.holds x ↔ 0 ≤ x :=
  Iff.rfl

@[simp]
theorem CmpOp.holds_gt {α : Type*} [Preorder α] [Zero α] (x : α) :
    CmpOp.gt.holds x ↔ 0 < x :=
  Iff.rfl

/-- Negating a comparison operator swaps `≥` and `>`, corresponding to `¬(a ≥ 0) ↔ -a > 0`. -/
@[expose] def CmpOp.neg : CmpOp → CmpOp
  | .ge => .gt
  | .gt => .ge

/-- Negating a comparison operator matches negating the inequality in a linear ordered add group. -/
theorem CmpOp.not_holds_iff {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (op : CmpOp) (x : α) : ¬ op.holds x ↔ op.neg.holds (-x) := by
  cases op <;> simp [CmpOp.holds, CmpOp.neg]

/-- Relaxing `>` to `≥` is implied by holding for any comparison operator. -/
theorem CmpOp.holds_nonneg {α : Type*} [Preorder α] [Zero α] {op : CmpOp} {x : α}
    (h : op.holds x) : (0 : α) ≤ x := by
  cases op with
  | ge => exact h
  | gt => exact le_of_lt h

/-- A polynomial inequality `poly ⋈ 0` in `n` real variables (`main.tex:656`). -/
@[ext]
structure PolyIneq (n : ℕ) where
  /-- Left-hand-side polynomial `g ∈ ℝ[x₁, …, xₙ]`. -/
  poly : MvPolynomial (Fin n) ℝ
  /-- Comparison operator `≥` or `>`. -/
  op : CmpOp

/-- Satisfaction of a polynomial inequality by a real valuation `x : Fin n → ℝ`. -/
def PolyIneq.Satisfies {n : ℕ} (ineq : PolyIneq n) (x : Fin n → ℝ) : Prop :=
  ineq.op.holds (eval x ineq.poly)

/-- Characterization of `PolyIneq.Satisfies`. -/
theorem PolyIneq.satisfies_iff {n : ℕ} (ineq : PolyIneq n) (x : Fin n → ℝ) :
    ineq.Satisfies x ↔ ineq.op.holds (eval x ineq.poly) :=
  Iff.rfl

/-- A finite indexed system `Φ = {g₁ ⋈₁ 0, …, gₘ ⋈ₘ 0}` of polynomial inequalities. -/
abbrev PolySystem (n m : ℕ) := Fin m → PolyIneq n

/-- The solution set `SAT(Φ) = {x ∈ ℝⁿ | ∀ i, x ⊨ gᵢ ⋈ᵢ 0}` (`main.tex:656`). -/
def PolySystem.sat {n m : ℕ} (Φ : PolySystem n m) : Set (Fin n → ℝ) :=
  {x | ∀ i, (Φ i).Satisfies x}

/-- Membership characterization for `PolySystem.sat`. -/
theorem PolySystem.mem_sat_iff {n m : ℕ} (Φ : PolySystem n m) (x : Fin n → ℝ) :
    x ∈ Φ.sat ↔ ∀ i, (Φ i).op.holds (eval x (Φ i).poly) :=
  Iff.rfl

/-- Relaxing every strict inequality in `Φ` to its non-strict counterpart (`Φ̄`, `main.tex:659`). -/
def PolySystem.closureSystem {n m : ℕ} (Φ : PolySystem n m) : PolySystem n m :=
  fun i ↦ ⟨(Φ i).poly, .ge⟩

/-- Entrywise formula for `PolySystem.closureSystem`. -/
@[simp]
theorem PolySystem.closureSystem_apply {n m : ℕ} (Φ : PolySystem n m) (i : Fin m) :
    Φ.closureSystem i = ⟨(Φ i).poly, .ge⟩ := by
  rfl

/-- Membership characterization for `Φ.closureSystem.sat`. -/
theorem PolySystem.mem_closureSystem_sat_iff {n m : ℕ} (Φ : PolySystem n m) (x : Fin n → ℝ) :
    x ∈ Φ.closureSystem.sat ↔ ∀ i, 0 ≤ eval x (Φ i).poly :=
  Iff.rfl

/-- Every point satisfying `Φ` also satisfies its relaxation `Φ̄`. -/
theorem PolySystem.sat_subset_closureSystem_sat {n m : ℕ} (Φ : PolySystem n m) :
    Φ.sat ⊆ Φ.closureSystem.sat :=
  fun _ hx i ↦ CmpOp.holds_nonneg (hx i)

/-- Entailment `Φ ⊨ ψ`: every valuation satisfying `Φ` satisfies `ψ`. -/
def PolySystem.Entails {n m : ℕ} (Φ : PolySystem n m) (ψ : PolyIneq n) : Prop :=
  ∀ x ∈ Φ.sat, ψ.Satisfies x

/-- Characterization of `PolySystem.Entails`. -/
theorem PolySystem.entails_iff {n m : ℕ} (Φ : PolySystem n m) (ψ : PolyIneq n) :
    Φ.Entails ψ ↔ ∀ x ∈ Φ.sat, ψ.Satisfies x :=
  Iff.rfl

/-- Strong positivity `X ⊨ g ≫ 0`: `inf_{x ∈ X} g(x) > 0`, expressed without Mathlib's
totalized `sInf ∅ = 0` artifact (`main.tex:654`). -/
def StrongPos {n : ℕ} (X : Set (Fin n → ℝ)) (g : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X, c ≤ eval x g

/-- Characterization of `StrongPos`. -/
theorem strongPos_iff {n : ℕ} (X : Set (Fin n → ℝ)) (g : MvPolynomial (Fin n) ℝ) :
    StrongPos X g ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ X, c ≤ eval x g :=
  Iff.rfl

/-- On a nonempty set `X`, `StrongPos X g` is equivalent to `BddBelow` and
`0 < sInf (eval · g '' X)`. This connects `StrongPos` to the infimum notation in `main.tex:654`. -/
theorem strongPos_iff_sInf_pos {n : ℕ} {X : Set (Fin n → ℝ)} (hX : X.Nonempty)
    (g : MvPolynomial (Fin n) ℝ) :
    StrongPos X g ↔ BddBelow ((fun x ↦ eval x g) '' X) ∧ 0 < sInf ((fun x ↦ eval x g) '' X) := by
  constructor
  · rintro ⟨c, hc, hle⟩
    have hbdd : BddBelow ((fun x ↦ eval x g) '' X) := ⟨c, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩
    refine ⟨hbdd, lt_of_lt_of_le hc (le_csInf (hX.image _) ?_)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  · rintro ⟨hbdd, hpos⟩
    refine ⟨sInf ((fun x ↦ eval x g) '' X), hpos, fun x hx ↦ ?_⟩
    exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- An affine form `a₀ + ∑ j, aⱼ xⱼ` in `r` real variables (`main.tex:690`). -/
@[ext]
structure AffineForm (r : ℕ) where
  /-- Constant term `a₀`. -/
  const : ℝ
  /-- Linear coefficients `(a₁, …, aᵣ)`. -/
  coeff : Fin r → ℝ

/-- Evaluation of an affine form at `x : Fin r → ℝ`. -/
def AffineForm.eval {r : ℕ} (f : AffineForm r) (x : Fin r → ℝ) : ℝ :=
  f.const + ∑ j : Fin r, f.coeff j * x j

/-- Explicit formula for `AffineForm.eval`. -/
theorem AffineForm.eval_eq {r : ℕ} (f : AffineForm r) (x : Fin r → ℝ) :
    f.eval x = f.const + ∑ j : Fin r, f.coeff j * x j := by
  rfl

/-- Conversion of an affine form into a multivariate polynomial in `ℝ[x₁, …, xᵣ]`. -/
noncomputable def AffineForm.toMvPolynomial {r : ℕ} (f : AffineForm r) : MvPolynomial (Fin r) ℝ :=
  C f.const + ∑ j : Fin r, C (f.coeff j) * X j

/-- Explicit formula for `AffineForm.toMvPolynomial`. -/
theorem AffineForm.toMvPolynomial_eq {r : ℕ} (f : AffineForm r) :
    f.toMvPolynomial = C f.const + ∑ j : Fin r, C (f.coeff j) * X j := by
  rfl

/-- Evaluating `f.toMvPolynomial` agrees with `f.eval`. -/
@[simp]
theorem AffineForm.eval_toMvPolynomial {r : ℕ} (f : AffineForm r) (x : Fin r → ℝ) :
    MvPolynomial.eval x f.toMvPolynomial = f.eval x := by
  simp [AffineForm.toMvPolynomial, AffineForm.eval, map_sum]

/-- An affine inequality `a₀ + ∑ j, aⱼ xⱼ ⋈ 0`. -/
@[ext]
structure AffineIneq (r : ℕ) where
  /-- Underlying affine form. -/
  form : AffineForm r
  /-- Comparison operator `≥` or `>`. -/
  op : CmpOp

/-- Converting an affine inequality into a `PolyIneq`. -/
noncomputable def AffineIneq.toPolyIneq {r : ℕ} (f : AffineIneq r) : PolyIneq r :=
  ⟨f.form.toMvPolynomial, f.op⟩

/-- Explicit formula for `AffineIneq.toPolyIneq`. -/
@[simp]
theorem AffineIneq.toPolyIneq_poly {r : ℕ} (f : AffineIneq r) :
    f.toPolyIneq.poly = f.form.toMvPolynomial := by
  rfl

/-- Explicit comparator for `AffineIneq.toPolyIneq`. -/
@[simp]
theorem AffineIneq.toPolyIneq_op {r : ℕ} (f : AffineIneq r) :
    f.toPolyIneq.op = f.op := by
  rfl

/-- Converting an affine system into a `PolySystem`. -/
noncomputable def toPolySystem {r m : ℕ} (Φ : Fin m → AffineIneq r) : PolySystem r m :=
  fun i ↦ (Φ i).toPolyIneq

/-- Entrywise formula for `toPolySystem`. -/
@[simp]
theorem toPolySystem_apply {r m : ℕ} (Φ : Fin m → AffineIneq r) (i : Fin m) :
    toPolySystem Φ i = (Φ i).toPolyIneq := by
  rfl

/-- Satisfaction of an affine system at `x : Fin r → ℝ`. -/
theorem mem_sat_toPolySystem_iff {r m : ℕ} (Φ : Fin m → AffineIneq r) (x : Fin r → ℝ) :
    x ∈ (toPolySystem Φ).sat ↔ ∀ i, (Φ i).op.holds ((Φ i).form.eval x) := by
  simp [PolySystem.mem_sat_iff, toPolySystem, AffineIneq.toPolyIneq]

/-- Motzkin's transposition theorem (generalized Farkas for mixed strict/non-strict affine systems):
an affine system `Φ` is unsatisfiable iff there exist `y₀ ≥ 0` and `yᵢ ≥ 0` whose linear
combination cancels all variables, leaves `y₀ + ∑ yᵢ aᵢ₀ = 0`, and puts strictly positive weight
on `y₀` (deriving `-1 ≥ 0` after rescaling) or some strict `Φᵢ` (deriving `0 > 0`). -/
private theorem motzkin_unsat_iff {r m : ℕ} (Φ : Fin m → AffineIneq r) :
    ¬ (toPolySystem Φ).sat.Nonempty ↔
      ∃ (y₀ : ℝ) (y : Fin m → ℝ), 0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
        y₀ + ∑ i, y i * (Φ i).form.const = 0 ∧
        (∀ j, ∑ i, y i * (Φ i).form.coeff j = 0) ∧
        (0 < y₀ ∨ ∃ i, (Φ i).op = .gt ∧ 0 < y i) := by
  classical
  constructor
  · intro hunsat
    -- Embed `1` and each affine form into `V = ℝ × (Fin r → ℝ)`.
    let a : Option (Fin m) → ℝ × (Fin r → ℝ) := fun o ↦
      match o with
      | none => (1, 0)
      | some i => ((Φ i).form.const, (Φ i).form.coeff)
    let strictIdx : Finset (Option (Fin m)) :=
      insert none (Finset.univ.filter (fun i : Fin m ↦ (Φ i).op = .gt) |>.map
        ⟨some, Option.some_injective _⟩)
    -- Apply Tucker's key lemma at each strict index and sum the resulting pairs.
    choose xF yF hxF hsumF hyF hposF using
      fun k : Option (Fin m) ↦
        TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) a k
    let z : Option (Fin m) → ℝ := fun o ↦ ∑ k ∈ strictIdx, xF k o
    let L : Module.Dual ℝ (ℝ × (Fin r → ℝ)) := ∑ k ∈ strictIdx, yF k
    have hz_nonneg : ∀ o, 0 ≤ z o := fun o ↦ Finset.sum_nonneg fun k _ ↦ hxF k o
    have hz_sum : ∑ o : Option (Fin m), z o • a o = 0 := by
      simp only [z, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ ↦ hsumF k
    have hL_nonneg : ∀ o, 0 ≤ L (a o) := fun o ↦ by
      rw [LinearMap.sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ hyF k o
    have hstrict_pos : ∀ k ∈ strictIdx, 0 < z k + L (a k) := fun k hk ↦ by
      rw [LinearMap.sum_apply]
      change 0 < (∑ j ∈ strictIdx, xF j k) + ∑ j ∈ strictIdx, yF j (a k)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_pos' (fun j _ ↦ add_nonneg (hxF j k) (hyF j k)) ⟨k, hk, hposF k⟩
    by_cases hzero : ∀ k ∈ strictIdx, z k = 0
    · -- No strict index gets positive weight in `z`, so `L` yields a satisfying valuation!
      exfalso
      have hL0_pos : 0 < L (a none) := by
        have h := hstrict_pos none (Finset.mem_insert_self _ _)
        rw [hzero none (Finset.mem_insert_self _ _), zero_add] at h
        exact h
      let v : Fin r → ℝ := fun j ↦ L (0, Pi.single j 1) / L (a none)
      have hL_eval : ∀ f : AffineForm r,
          L (f.const, f.coeff) = L (a none) * f.eval v := by
        intro f
        have hvec : (f.const, f.coeff) =
            f.const • (1, (0 : Fin r → ℝ)) + ∑ j : Fin r, f.coeff j • (0, Pi.single j 1) := by
          ext
          · simp [Prod.fst_sum]
          · rename_i j
            simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        rw [hvec, map_add, map_smul, map_sum]
        simp only [map_smul, smul_eq_mul, AffineForm.eval, v, a]
        have hne : L (1, 0) ≠ 0 := ne_of_gt hL0_pos
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro j _
          field_simp [hne]
      apply hunsat
      refine ⟨v, (mem_sat_toPolySystem_iff Φ v).2 fun i ↦ ?_⟩
      cases hop : (Φ i).op with
      | ge =>
        have h1 : 0 ≤ L (a (some i)) := hL_nonneg (some i)
        simp only [a, hL_eval] at h1
        exact nonneg_of_mul_nonneg_right h1 hL0_pos
      | gt =>
        have hmem : some i ∈ strictIdx := by
          simp [strictIdx, hop]
        have h1 := hstrict_pos (some i) hmem
        rw [hzero (some i) hmem, zero_add] at h1
        simp only [a, hL_eval] at h1
        exact pos_of_mul_pos_right h1 (le_of_lt hL0_pos)
    · push Not at hzero
      obtain ⟨k, hk, hzk_ne⟩ := hzero
      have hzk_pos : 0 < z k := lt_of_le_of_ne (hz_nonneg k) (Ne.symm hzk_ne)
      have hsum_fst := congrArg Prod.fst hz_sum
      have hsum_snd := congrArg Prod.snd hz_sum
      simp only [Fintype.sum_option, Prod.fst_add, Prod.fst_sum, Prod.snd_add, Prod.snd_sum,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, a,
        mul_one, smul_zero, zero_add] at hsum_fst hsum_snd
      refine ⟨z none, fun i ↦ z (some i), hz_nonneg none, fun i ↦ hz_nonneg (some i),
        hsum_fst, fun j ↦ ?_, ?_⟩
      · have hj := congrFun hsum_snd j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
      · rcases k with _ | i
        · exact Or.inl hzk_pos
        · refine Or.inr ⟨i, ?_, hzk_pos⟩
          simp only [strictIdx, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, reduceCtorEq, false_or,
            Option.some.injEq] at hk
          obtain ⟨i', hi', rfl⟩ := hk
          exact hi'
  · rintro ⟨y₀, y, hy₀, hy, hconst, hcoeff, hstrict⟩ ⟨x, hx⟩
    rw [mem_sat_toPolySystem_iff] at hx
    have hsum_zero : y₀ + ∑ i, y i * (Φ i).form.eval x = 0 := by
      have h1 : ∑ i, y i * (Φ i).form.eval x =
          (∑ i, y i * (Φ i).form.const) + ∑ j, (∑ i, y i * (Φ i).form.coeff j) * x j := by
        simp only [AffineForm.eval, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h1]
      simp only [hcoeff, zero_mul, Finset.sum_const_zero, add_zero]
      exact hconst
    have hterms : ∀ i, 0 ≤ y i * (Φ i).form.eval x :=
      fun i ↦ mul_nonneg (hy i) (CmpOp.holds_nonneg (hx i))
    rcases hstrict with hy₀_pos | ⟨i, hop, hyi_pos⟩
    · have hsum_nn : 0 ≤ ∑ i, y i * (Φ i).form.eval x := Finset.sum_nonneg fun i _ ↦ hterms i
      linarith
    · have hxi : 0 < (Φ i).form.eval x := by
        have := hx i
        rw [hop] at this
        exact this
      have hsum_pos : 0 < ∑ k, y k * (Φ k).form.eval x :=
        Finset.sum_pos' (fun k _ ↦ hterms k) ⟨i, Finset.mem_univ i, mul_pos hyi_pos hxi⟩
      linarith

/-- **Corollary 1 (`thm:farkas_2`, `main.tex:713-725`), unsatisfiability part**:
a system `Φ` of strict and non-strict affine inequalities is unsatisfiable iff either `-1 ≥ 0`
or `0 > 0` can be derived as a nonnegative linear combination of `Φ` and `1 > 0`. -/
theorem farkas_strict_unsat_iff {r m : ℕ} (Φ : Fin m → AffineIneq r) :
    ¬ (toPolySystem Φ).sat.Nonempty ↔
      (∃ (y₀ : ℝ) (y : Fin m → ℝ), 0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
        -1 = y₀ + ∑ i, y i * (Φ i).form.const ∧
        ∀ j, 0 = ∑ i, y i * (Φ i).form.coeff j) ∨
      (∃ (y₀ : ℝ) (y : Fin m → ℝ), 0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
        (0 < y₀ ∨ ∃ i, (Φ i).op = .gt ∧ 0 < y i) ∧
        0 = y₀ + ∑ i, y i * (Φ i).form.const ∧
        ∀ j, 0 = ∑ i, y i * (Φ i).form.coeff j) := by
  rw [motzkin_unsat_iff]
  constructor
  · rintro ⟨y₀, y, hy₀, hy, hconst, hcoeff, hstrict⟩
    exact Or.inr ⟨y₀, y, hy₀, hy, hstrict, hconst.symm, fun j ↦ (hcoeff j).symm⟩
  · rintro (⟨y₀, y, hy₀, hy, hconst, hcoeff⟩ | ⟨y₀, y, hy₀, hy, hstrict, hconst, hcoeff⟩)
    · exact ⟨y₀ + 1, y, by linarith, hy, by linarith, fun j ↦ (hcoeff j).symm,
        Or.inl (by linarith)⟩
    · exact ⟨y₀, y, hy₀, hy, hconst.symm, fun j ↦ (hcoeff j).symm, hstrict⟩

/-- **Corollary 1 (`thm:farkas_2`, `main.tex:713-725`), entailment part**:
when an affine system `Φ` (allowing both `≥` and `>`) is satisfiable, it entails an affine
inequality `ψ` iff `ψ` is a nonnegative linear combination of `Φ` and `1 > 0`, with at least one
strict inequality (either `1 > 0`, i.e. `y₀ > 0`, or some strict `Φᵢ`) carrying positive weight
whenever `ψ` is strict. -/
theorem farkas_strict_entails_iff {r m : ℕ} (Φ : Fin m → AffineIneq r)
    (hsat : (toPolySystem Φ).sat.Nonempty) (ψ : AffineIneq r) :
    (toPolySystem Φ).Entails ψ.toPolyIneq ↔
      ∃ (y₀ : ℝ) (y : Fin m → ℝ), 0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
        ψ.form.const = y₀ + ∑ i, y i * (Φ i).form.const ∧
        (∀ j, ψ.form.coeff j = ∑ i, y i * (Φ i).form.coeff j) ∧
        (ψ.op = .gt → 0 < y₀ ∨ ∃ i, (Φ i).op = .gt ∧ 0 < y i) := by
  classical
  constructor
  · intro hent
    -- Form `Φ' = Φ ∪ { -ψ.form ⋈¬ 0 }`, which is unsatisfiable.
    let negψ : AffineIneq r := ⟨⟨-ψ.form.const, fun j ↦ -ψ.form.coeff j⟩, ψ.op.neg⟩
    let Φ' : Fin (m + 1) → AffineIneq r := Fin.snoc Φ negψ
    have hunsat : ¬ (toPolySystem Φ').sat.Nonempty := by
      rintro ⟨x, hx⟩
      rw [mem_sat_toPolySystem_iff] at hx
      have hxΦ : x ∈ (toPolySystem Φ).sat := by
        rw [mem_sat_toPolySystem_iff]
        intro i
        have hi := hx i.castSucc
        simpa [Φ', Fin.snoc_castSucc] using hi
      have hψx : ψ.op.holds (ψ.form.eval x) := by
        have := hent x hxΦ
        simpa [PolyIneq.Satisfies, AffineIneq.toPolyIneq] using this
      have hneg := hx (Fin.last m)
      simp only [Φ', Fin.snoc_last, negψ, AffineForm.eval] at hneg
      have hneg' : ψ.op.neg.holds (-ψ.form.eval x) := by
        convert hneg using 1
        simp only [AffineForm.eval, neg_mul, Finset.sum_neg_distrib]
        ring
      exact (CmpOp.not_holds_iff ψ.op (ψ.form.eval x)).2 hneg' hψx
    obtain ⟨z₀, z, hz₀, hz, hconst, hcoeff, hstrict⟩ := (motzkin_unsat_iff Φ').1 hunsat
    rw [Fin.sum_univ_castSucc] at hconst
    simp only [Φ', Fin.snoc_castSucc, Fin.snoc_last, negψ] at hconst
    have hcoeff' : ∀ j, (∑ i : Fin m, z i.castSucc * (Φ i).form.coeff j) +
        z (Fin.last m) * (-ψ.form.coeff j) = 0 := fun j ↦ by
      have hj := hcoeff j
      rw [Fin.sum_univ_castSucc] at hj
      simpa [Φ', Fin.snoc_castSucc, Fin.snoc_last, negψ] using hj
    have hlam_pos : 0 < z (Fin.last m) := by
      rcases lt_or_eq_of_le (hz (Fin.last m)) with hpos | hzero
      · exact hpos
      · exfalso
        have hzero' : z (Fin.last m) = 0 := hzero.symm
        apply (motzkin_unsat_iff Φ).2 _ hsat
        refine ⟨z₀, fun i ↦ z i.castSucc, hz₀, fun i ↦ hz i.castSucc, ?_, ?_, ?_⟩
        · simpa [hzero'] using hconst
        · intro j; simpa [hzero'] using hcoeff' j
        · rcases hstrict with h0 | ⟨k, hkop, hzk⟩
          · exact Or.inl h0
          · refine Fin.lastCases ?_ (fun i ↦ ?_) k hkop hzk
            · intro _ hzl; linarith
            · intro hi hzi
              exact Or.inr ⟨i, by simpa [Φ', Fin.snoc_castSucc] using hi, hzi⟩
    let lam := z (Fin.last m)
    refine ⟨z₀ / lam, fun i ↦ z i.castSucc / lam, div_nonneg hz₀ (le_of_lt hlam_pos),
      fun i ↦ div_nonneg (hz i.castSucc) (le_of_lt hlam_pos), ?_, ?_, ?_⟩
    · have hne : lam ≠ 0 := ne_of_gt hlam_pos
      have h1 : lam * ψ.form.const = z₀ + ∑ i : Fin m, z i.castSucc * (Φ i).form.const := by
        linarith
      calc ψ.form.const = (lam * ψ.form.const) / lam := by field_simp [hne]
        _ = (z₀ + ∑ i : Fin m, z i.castSucc * (Φ i).form.const) / lam := by rw [h1]
        _ = z₀ / lam + (∑ i : Fin m, z i.castSucc * (Φ i).form.const) / lam := add_div _ _ _
        _ = z₀ / lam + ∑ i : Fin m, (z i.castSucc / lam) * (Φ i).form.const := by
            congr 1
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro j
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      have h1 : lam * ψ.form.coeff j = ∑ i : Fin m, z i.castSucc * (Φ i).form.coeff j := by
        have := hcoeff' j; linarith
      calc ψ.form.coeff j = (lam * ψ.form.coeff j) / lam := by field_simp [hne]
        _ = (∑ i : Fin m, z i.castSucc * (Φ i).form.coeff j) / lam := by rw [h1]
        _ = ∑ i : Fin m, (z i.castSucc / lam) * (Φ i).form.coeff j := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro hψgt
      rcases hstrict with h0 | ⟨k, hkop, hzk⟩
      · exact Or.inl (div_pos h0 hlam_pos)
      · refine Fin.lastCases ?_ (fun i ↦ ?_) k hkop hzk
        · intro hlast _
          simp [Φ', Fin.snoc_last, negψ, hψgt, CmpOp.neg] at hlast
        · intro hi hzi
          exact Or.inr ⟨i, by simpa [Φ', Fin.snoc_castSucc] using hi, div_pos hzi hlam_pos⟩
  · rintro ⟨y₀, y, hy₀, hy, hconst, hcoeff, hstrict⟩ x hx
    rw [mem_sat_toPolySystem_iff] at hx
    have heval : ψ.form.eval x = y₀ + ∑ i, y i * (Φ i).form.eval x := by
      simp only [AffineForm.eval, hconst, hcoeff, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_mul]
      rw [add_assoc]
      congr 1
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hterms : ∀ i, 0 ≤ y i * (Φ i).form.eval x :=
      fun i ↦ mul_nonneg (hy i) (CmpOp.holds_nonneg (hx i))
    change ψ.op.holds (eval x ψ.form.toMvPolynomial)
    rw [AffineForm.eval_toMvPolynomial, heval]
    cases hop : ψ.op with
    | ge =>
      exact add_nonneg hy₀ (Finset.sum_nonneg fun i _ ↦ hterms i)
    | gt =>
      rcases hstrict hop with hy₀_pos | ⟨i, hiop, hyi_pos⟩
      · exact add_pos_of_pos_of_nonneg hy₀_pos (Finset.sum_nonneg fun i _ ↦ hterms i)
      · have hxi : 0 < (Φ i).form.eval x := by
          have := hx i
          rw [hiop] at this
          exact this
        have hsum_pos : 0 < ∑ k, y k * (Φ k).form.eval x :=
          Finset.sum_pos' (fun k _ ↦ hterms k) ⟨i, Finset.mem_univ i, mul_pos hyi_pos hxi⟩
        exact add_pos_of_nonneg_of_pos hy₀ hsum_pos

/-- **Theorem 1 (`thm:Farkas'`, `main.tex:689-710`), unsatisfiability part**:
a system of non-strict affine inequalities `aᵢ₀ + ∑ aᵢⱼ xⱼ ≥ 0` is unsatisfiable iff `-1 ≥ 0`
is a nonnegative linear combination of the inequalities and `1 ≥ 0`. -/
theorem farkas_unsat_iff {r m : ℕ} (a : Fin m → AffineForm r) :
    ¬ (toPolySystem (fun i ↦ ⟨a i, .ge⟩)).sat.Nonempty ↔
      ∃ (y₀ : ℝ) (y : Fin m → ℝ), 0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
        -1 = y₀ + ∑ i, y i * (a i).const ∧
        ∀ j, 0 = ∑ i, y i * (a i).coeff j := by
  let Φ : Fin m → AffineIneq r := fun i ↦ ⟨a i, .ge⟩
  rw [motzkin_unsat_iff Φ]
  constructor
  · rintro ⟨z₀, z, hz₀, hz, hconst, hcoeff, hstrict⟩
    have hz₀_pos : 0 < z₀ := by
      rcases hstrict with h0 | ⟨i, hi, _⟩
      · exact h0
      · simp [Φ] at hi
    refine ⟨0, fun i ↦ z i / z₀, le_refl 0, fun i ↦ div_nonneg (hz i) (le_of_lt hz₀_pos), ?_, ?_⟩
    · have hne : z₀ ≠ 0 := ne_of_gt hz₀_pos
      have h1 : ∑ i, z i * (a i).const = -z₀ := by linarith
      rw [zero_add]
      calc (-1 : ℝ) = (-z₀) / z₀ := by field_simp [hne]
        _ = (∑ i, z i * (a i).const) / z₀ := by rw [h1]
        _ = ∑ i, (z i / z₀) * (a i).const := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro j
      have h1 : ∑ i, z i * (a i).coeff j = 0 := hcoeff j
      symm
      calc ∑ i, (z i / z₀) * (a i).coeff j = (∑ i, z i * (a i).coeff j) / z₀ := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 / z₀ := by rw [h1]
        _ = 0 := zero_div _
  · rintro ⟨y₀, y, hy₀, hy, hconst, hcoeff⟩
    exact ⟨y₀ + 1, y, by linarith, hy, by linarith, fun j ↦ (hcoeff j).symm,
      Or.inl (by linarith)⟩

/-- **Theorem 1 (`thm:Farkas'`, `main.tex:689-710`), entailment part**:
when a system `Φ` of non-strict affine inequalities `aᵢ₀ + ∑ aᵢⱼ xⱼ ≥ 0` is satisfiable,
it entails `c₀ + ∑ cⱼ xⱼ ≥ 0` iff there exist nonnegative reals `y₀, y₁, …, yₘ` such that
`c₀ = y₀ + ∑ yᵢ aᵢ₀` and `cⱼ = ∑ yᵢ aᵢⱼ` for all `j`. -/
theorem farkas_entails_iff {r m : ℕ} (a : Fin m → AffineForm r)
    (hsat : (toPolySystem (fun i ↦ ⟨a i, .ge⟩)).sat.Nonempty) (c : AffineForm r) :
    (toPolySystem (fun i ↦ ⟨a i, .ge⟩)).Entails (AffineIneq.toPolyIneq ⟨c, .ge⟩) ↔
      ∃ (y₀ : ℝ) (y : Fin m → ℝ), 0 ≤ y₀ ∧ (∀ i, 0 ≤ y i) ∧
        c.const = y₀ + ∑ i, y i * (a i).const ∧
        ∀ j, c.coeff j = ∑ i, y i * (a i).coeff j := by
  rw [farkas_strict_entails_iff (fun i ↦ ⟨a i, .ge⟩) hsat ⟨c, .ge⟩]
  simp

end Papers.arxiv_2209_03602
