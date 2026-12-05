module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Cores of Games via
   Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids",
   arXiv:2209.04903, https://arxiv.org/abs/2209.04903. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Cooperative.Nucleolus
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Total Unimodularity, Total Dual Integrality, and the Nucleolus

This module formalizes Sections 1 and 2 of Vijay V. Vazirani, *Cores of Games via Total Dual
Integrality, with Applications to Perfect Graphs and Polymatroids* (`arXiv:2209.04903`),
under standard Lean axioms:

- **Definition 1** (`\label{def.totally-unimodular}`, `main.tex:422-425`): Total unimodularity
  (reusing Mathlib's `Matrix.IsTotallyUnimodular`) together with the Hoffman–Kruskal theorem that
  every extreme point of `{x | A *ᵥ x ≤ b}` is integral when `A` is totally unimodular and `b` is
  integral (`IsTotallyUnimodular.integral_extremePoints`).
- **Definition 2** (`\label{def.TDI}`, `main.tex:428-435`): Total dual integrality (`IsTDI`,
  `IsTDINonneg`), the Edmonds–Giles theorem that every extreme point of `{x | A *ᵥ x ≤ b}` is
  integral when `A *ᵥ x ≤ b` is TDI and `b` is integral (`IsTDI.integral_extremePoints`), and the
  counterexample showing that integrality of `b` cannot be weakened to rationality
  (`tdi_rational_rhs_nonintegral_vertex_counterexample`).
- **Definition 3** (`\label{def.nucleolus}`, `main.tex:462-465`): Bridge to the upstream nucleolus
  in `CslibFrontier.GameTheory.Cooperative.Nucleolus`, connecting the paper's non-decreasingly
  sorted surplus vector `properSatisfactionVector` to `Cslib.GameTheory.CooperativeGame.nucleolus`.
-/

public section

namespace Papers.arxiv_2209_04903

open Matrix
open Cslib.GameTheory

/-! ## Polyhedra and Integral Vectors -/

/-- The closed polyhedron `{x | A *ᵥ x ≤ b}` defined by a real linear inequality system. -/
def polyhedron {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x ≤ b}

/-- Membership characterization for `polyhedron`. -/
lemma mem_polyhedron_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ polyhedron A b ↔ A *ᵥ x ≤ b :=
  Iff.rfl

/-- A real vector `x : n → ℝ` is integral if every coordinate is an integer. -/
def IsIntegralVec {n : Type*} (x : n → ℝ) : Prop :=
  ∀ j : n, ∃ k : ℤ, x j = (k : ℝ)

/-- Characterization of `IsIntegralVec`. -/
lemma isIntegralVec_iff {n : Type*} {x : n → ℝ} :
    IsIntegralVec x ↔ ∀ j : n, ∃ k : ℤ, x j = (k : ℝ) :=
  Iff.rfl

/-- Every `0/1` indicator vector is integral. -/
lemma isIntegralVec_of_zero_or_one {n : Type*} {x : n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    IsIntegralVec x := by
  intro j
  rcases hx j with h0 | h1
  · exact ⟨0, by simpa using h0⟩
  · exact ⟨1, by simpa using h1⟩

/-! ## Active Rows of Extreme Points -/

private lemma active_rows_ker_eq_zero {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (polyhedron A b).extremePoints ℝ)
    {d : n → ℝ} (hd : ∀ i : m, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0) :
    d = 0 := by
  classical
  have := Fintype.ofFinite m
  by_contra hd0
  have hxP : A *ᵥ x ≤ b := hx.1
  let slack : Finset m := Finset.univ.filter fun i ↦ (A *ᵥ x) i < b i
  let eps : ℝ :=
    if hs : slack.Nonempty then
      slack.inf' hs fun i ↦ (b i - (A *ᵥ x) i) / (|(A *ᵥ d) i| + 1)
    else 1
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    split_ifs with hs
    · rw [Finset.lt_inf'_iff]
      intro i hi
      have hlt : (A *ᵥ x) i < b i := (Finset.mem_filter.mp hi).2
      have hnum : 0 < b i - (A *ᵥ x) i := sub_pos.mpr hlt
      have hden : 0 < |(A *ᵥ d) i| + 1 := by positivity
      exact div_pos hnum hden
    · norm_num
  have hbound : ∀ i : m, eps * |(A *ᵥ d) i| ≤ b i - (A *ᵥ x) i := by
    intro i
    by_cases heq : (A *ᵥ x) i = b i
    · rw [hd i heq, abs_zero, mul_zero, heq, sub_self]
    · have hlt : (A *ᵥ x) i < b i := lt_of_le_of_ne (hxP i) heq
      have hi : i ∈ slack := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hs : slack.Nonempty := ⟨i, hi⟩
      have hle_div : eps ≤ (b i - (A *ᵥ x) i) / (|(A *ᵥ d) i| + 1) := by
        simp only [eps, hs, ↓reduceDIte]
        exact Finset.inf'_le _ hi
      have hden : 0 < |(A *ᵥ d) i| + 1 := by positivity
      have h1 : eps * (|(A *ᵥ d) i| + 1) ≤ b i - (A *ᵥ x) i := (le_div_iff₀ hden).mp hle_div
      have h2 : eps * |(A *ᵥ d) i| ≤ eps * (|(A *ᵥ d) i| + 1) := by
        have : |(A *ᵥ d) i| ≤ |(A *ᵥ d) i| + 1 := le_add_of_nonneg_right zero_le_one
        exact mul_le_mul_of_nonneg_left this heps_pos.le
      exact h2.trans h1
  have hplus : x + eps • d ∈ polyhedron A b := by
    intro i
    change (A *ᵥ (x + eps • d)) i ≤ b i
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : eps * (A *ᵥ d) i ≤ eps * |(A *ᵥ d) i| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) heps_pos.le
    linarith [hbound i]
  have hminus : x - eps • d ∈ polyhedron A b := by
    intro i
    change (A *ᵥ (x - eps • d)) i ≤ b i
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : -(eps * (A *ᵥ d) i) ≤ eps * |(A *ᵥ d) i| := by
      have : -((A *ᵥ d) i) ≤ |(A *ᵥ d) i| := neg_le_abs _
      linarith [mul_le_mul_of_nonneg_left this heps_pos.le]
    linarith [hbound i]
  have hseg : x ∈ openSegment ℝ (x + eps • d) (x - eps • d) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have heq : x + eps • d = x := (mem_extremePoints_iff_left.mp hx).2 _ hplus _ hminus hseg
  have hsmul : eps • d = 0 := by
    have := congrArg (fun v ↦ v - x) heq
    simpa using this
  rcases smul_eq_zero.mp hsmul with h0 | h0
  · exact heps_pos.ne' h0
  · exact hd0 h0

private lemma active_rows_linearIndependent_cols {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ}
    (hx : x ∈ (polyhedron A b).extremePoints ℝ) :
    let I := {i : m // (A *ᵥ x) i = b i}
    LinearIndependent ℝ (A.submatrix (Subtype.val : I → m) id)ᵀ.row := by
  classical
  intro I
  rw [Fintype.linearIndependent_iff]
  intro d hd
  have hmul : ∀ i : m, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0 := by
    intro i hi
    have hval := congrFun hd ⟨i, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.row_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hval
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hval
  have hd0 : d = 0 := active_rows_ker_eq_zero hx hmul
  intro j
  exact congrFun hd0 j

/-! ## Definition 1: Total Unimodularity and Hoffman–Kruskal Vertex Integrality -/

/-- **Definition 1** (`\label{def.totally-unimodular}`, `main.tex:422-425`): a matrix `A` is
*totally unimodular (TUM)* if every square submatrix of `A` has determinant `0`, `1`, or `-1`.
Directly reuses Mathlib's `Matrix.IsTotallyUnimodular`. -/
public abbrev IsTotallyUnimodular {m n R : Type*} [CommRing R] (A : Matrix m n R) : Prop :=
  Matrix.IsTotallyUnimodular A

/-- **Hoffman–Kruskal vertex integrality** (`main.tex:424`): if `A` is an integral totally
unimodular matrix and `b` is an integral vector, then every extreme point (vertex) of the
polyhedron `{x | A *ᵥ x ≤ b}` is integral. -/
theorem IsTotallyUnimodular.integral_extremePoints {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : IsTotallyUnimodular A) (b : m → ℤ) {x : n → ℝ}
    (hx : x ∈ (polyhedron (A.map Int.cast) (fun i ↦ (b i : ℝ))).extremePoints ℝ) :
    IsIntegralVec x := by
  classical
  let AR : Matrix m n ℝ := A.map Int.cast
  let bR : m → ℝ := fun i ↦ (b i : ℝ)
  let I := {i : m // (AR *ᵥ x) i = bR i}
  have hli : LinearIndependent ℝ (AR.submatrix (Subtype.val : I → m) id)ᵀ.row :=
    active_rows_linearIndependent_cols hx
  obtain ⟨e, hdetR⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli
  let f : n → m := fun k ↦ (e k).1
  let B : Matrix n n ℤ := A.submatrix f id
  have hBmap : B.map (Int.cast : ℤ → ℝ) =
      ((AR.submatrix (Subtype.val : I → m) id)ᵀ.submatrix id e)ᵀ := by
    ext i j
    simp [B, AR, f]
  have hdetB_ne : (B.det : ℝ) ≠ 0 := by
    have hmap : (B.map (Int.cast : ℤ → ℝ)).det = (B.det : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det B).symm
    rw [← hmap, hBmap, Matrix.det_transpose]
    exact hdetR
  have hdet_sign : B.det ∈ Set.range SignType.cast :=
    (Matrix.isTotallyUnimodular_iff_fintype A).mp hA n f id
  obtain ⟨s, hs⟩ := hdet_sign
  have hs_ne : s ≠ 0 := by
    intro hs0
    subst hs0
    simp only [SignType.coe_zero] at hs
    exact hdetB_ne (by simp [← hs])
  have hdet_sq : B.det * B.det = 1 := by
    cases s with
    | zero => exact (hs_ne rfl).elim
    | pos => simp [← hs]
    | neg => simp [← hs]
  have hBx : B.map (Int.cast : ℤ → ℝ) *ᵥ x = fun k ↦ (b (f k) : ℝ) := by
    ext k
    have hact := (e k).2
    simpa [B, AR, bR, f, Matrix.mulVec, dotProduct] using hact
  have hmul : (B.adjugate.map (Int.cast : ℤ → ℝ)) *ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ x) =
      (B.det : ℝ) • x := by
    rw [Matrix.mulVec_mulVec]
    have hadj : B.adjugate.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) =
        (B.det : ℝ) • (1 : Matrix n n ℝ) := by
      ext i j
      have h := congrFun (congrFun (Matrix.adjugate_mul B) i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have hR : ((∑ k : n, B.adjugate i k * B k j : ℤ) : ℝ) =
          ((B.det * if i = j then 1 else 0 : ℤ) : ℝ) := by exact_mod_cast h
      simpa using hR
    rw [hadj, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hBx] at hmul
  intro j
  refine ⟨B.det * (B.adjugate *ᵥ (b ∘ f)) j, ?_⟩
  have hj := congrFun hmul j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  have hcast : (B.adjugate.map (Int.cast : ℤ → ℝ) *ᵥ fun k ↦ (b (f k) : ℝ)) j =
      ((B.adjugate *ᵥ (b ∘ f)) j : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcast] at hj
  have hdet_sqR : (B.det : ℝ) * (B.det : ℝ) = 1 := by exact_mod_cast hdet_sq
  calc
    x j = ((B.det : ℝ) * (B.det : ℝ)) * x j := by rw [hdet_sqR, one_mul]
    _ = (B.det : ℝ) * ((B.det : ℝ) * x j) := by ring
    _ = (B.det : ℝ) * ((B.adjugate *ᵥ (b ∘ f)) j : ℝ) := by rw [← hj]
    _ = ((B.det * (B.adjugate *ᵥ (b ∘ f)) j : ℤ) : ℝ) := by push_cast; rfl

/-! ## Definition 2: Total Dual Integrality and Edmonds–Giles Vertex Integrality -/

/-- **Definition 2** (`\label{def.TDI}`, `main.tex:428-435`): a rational linear system `A *ᵥ x ≤ b`
is *totally dual integral (TDI)* if for every integer objective `c : n → ℤ` such that
`max {c ⬝ᵥ x | A *ᵥ x ≤ b}` has an optimal solution, the dual linear program
`min {y ⬝ᵥ b | 0 ≤ y ∧ y ᵥ* A = c}` has an integer optimal solution. -/
def IsTDI {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ) (b : m → ℚ) : Prop :=
  ∀ c : n → ℤ,
    let AR : Matrix m n ℝ := A.map Rat.cast
    let bR : m → ℝ := fun i ↦ (b i : ℝ)
    let cR : n → ℝ := fun j ↦ (c j : ℝ)
    (∃ x : n → ℝ, IsGreatest ((cR ⬝ᵥ ·) '' polyhedron AR bR) (cR ⬝ᵥ x)) →
    ∃ y : m → ℤ,
      (∀ i, 0 ≤ y i) ∧
      (fun i ↦ (y i : ℝ)) ᵥ* AR = cR ∧
      IsLeast ((· ⬝ᵥ bR) '' {y' : m → ℝ | 0 ≤ y' ∧ y' ᵥ* AR = cR})
        ((fun i ↦ (y i : ℝ)) ⬝ᵥ bR)

/-- Characterization of `IsTDI` via primal-dual equality `y ⬝ᵥ b = c ⬝ᵥ x`. -/
theorem isTDI_iff_exists_int_dual_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℚ) (b : m → ℚ) :
    IsTDI A b ↔
      ∀ (c : n → ℤ) (x : n → ℝ),
        let AR : Matrix m n ℝ := A.map Rat.cast
        let bR : m → ℝ := fun i ↦ (b i : ℝ)
        let cR : n → ℝ := fun j ↦ (c j : ℝ)
        x ∈ polyhedron AR bR →
        (∀ x' ∈ polyhedron AR bR, cR ⬝ᵥ x' ≤ cR ⬝ᵥ x) →
        ∃ y : m → ℤ,
          (∀ i, 0 ≤ y i) ∧
          (fun i ↦ (y i : ℝ)) ᵥ* AR = cR ∧
          (fun i ↦ (y i : ℝ)) ⬝ᵥ bR = cR ⬝ᵥ x := by
  constructor
  · intro hTDI c x AR bR cR hxP hmax
    have hgr : IsGreatest ((cR ⬝ᵥ ·) '' polyhedron AR bR) (cR ⬝ᵥ x) := by
      refine ⟨⟨x, hxP, rfl⟩, ?_⟩
      rintro _ ⟨x', hx', rfl⟩
      exact hmax x' hx'
    obtain ⟨y, hy0, hyA, hyLeast⟩ := hTDI c ⟨x, hgr⟩
    obtain ⟨v, hvP, hvD⟩ := Matrix.exists_isGreatest_isLeast_dotProduct AR bR cR
      ⟨x, hxP⟩ ⟨fun i ↦ (y i : ℝ), fun i ↦ show (0 : ℝ) ≤ (y i : ℝ) by exact_mod_cast hy0 i, hyA⟩
    have hv_eq_p : v = cR ⬝ᵥ x := hvP.unique hgr
    have hv_eq_d : v = (fun i ↦ (y i : ℝ)) ⬝ᵥ bR := hvD.unique hyLeast
    exact ⟨y, hy0, hyA, hv_eq_d.symm.trans hv_eq_p⟩
  · intro h c AR bR cR ⟨x, hx⟩
    obtain ⟨x₀, hx₀P, hx₀eq⟩ := hx.1
    change cR ⬝ᵥ x₀ = cR ⬝ᵥ x at hx₀eq
    have hmax : ∀ x' ∈ polyhedron AR bR, cR ⬝ᵥ x' ≤ cR ⬝ᵥ x₀ := fun x' hx' ↦ by
      rw [hx₀eq]
      exact hx.2 ⟨x', hx', rfl⟩
    obtain ⟨y, hy0, hyA, hyEq⟩ := h c x₀ hx₀P hmax
    refine ⟨y, hy0, hyA, ⟨⟨fun i ↦ (y i : ℝ),
      ⟨fun i ↦ show (0 : ℝ) ≤ (y i : ℝ) by exact_mod_cast hy0 i, hyA⟩, rfl⟩, ?_⟩⟩
    rintro _ ⟨y', ⟨hy'0, hy'A⟩, rfl⟩
    rw [hyEq]
    exact Matrix.dotProduct_le_dotProduct_of_mulVec_le hx₀P hy'0 hy'A

/-- TDI for nonnegative-variable linear systems `0 ≤ x ∧ A *ᵥ x ≤ b`: for every integer objective
`c : n → ℤ` for which `max {c ⬝ᵥ x | 0 ≤ x ∧ A *ᵥ x ≤ b}` has an optimal solution, the dual
`min {y ⬝ᵥ b | 0 ≤ y ∧ c ≤ y ᵥ* A}` has an integer optimal solution. -/
def IsTDINonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ) (b : m → ℚ) : Prop :=
  ∀ c : n → ℤ,
    let AR : Matrix m n ℝ := A.map Rat.cast
    let bR : m → ℝ := fun i ↦ (b i : ℝ)
    let cR : n → ℝ := fun j ↦ (c j : ℝ)
    (∃ x : n → ℝ,
      IsGreatest ((cR ⬝ᵥ ·) '' {x' | 0 ≤ x' ∧ AR *ᵥ x' ≤ bR}) (cR ⬝ᵥ x)) →
    ∃ y : m → ℤ,
      (∀ i, 0 ≤ y i) ∧
      cR ≤ (fun i ↦ (y i : ℝ)) ᵥ* AR ∧
      IsLeast ((· ⬝ᵥ bR) '' {y' : m → ℝ | 0 ≤ y' ∧ cR ≤ y' ᵥ* AR})
        ((fun i ↦ (y i : ℝ)) ⬝ᵥ bR)

/-- Sufficient condition for `IsTDINonneg`: if for every integer objective `c : n → ℤ` there exist
a primal feasible `x` (`0 ≤ x`, `A *ᵥ x ≤ b`) and an integer dual feasible `y : m → ℤ`
(`0 ≤ y`, `c ≤ y ᵥ* A`) attaining equal objective values `y ⬝ᵥ b = c ⬝ᵥ x`, then the system is
`IsTDINonneg`. -/
theorem isTDINonneg_of_forall_exists_primal_dual {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℚ} {b : m → ℚ}
    (h : ∀ c : n → ℤ,
      let AR : Matrix m n ℝ := A.map Rat.cast
      let bR : m → ℝ := fun i ↦ (b i : ℝ)
      let cR : n → ℝ := fun j ↦ (c j : ℝ)
      ∃ (x : n → ℝ) (y : m → ℤ),
        0 ≤ x ∧ AR *ᵥ x ≤ bR ∧ (∀ i, 0 ≤ y i) ∧
        cR ≤ (fun i ↦ (y i : ℝ)) ᵥ* AR ∧
        (fun i ↦ (y i : ℝ)) ⬝ᵥ bR = cR ⬝ᵥ x) :
    IsTDINonneg A b := by
  intro c AR bR cR _
  obtain ⟨x, y, hx0, hAx, hy0, hcy, hdot⟩ := h c
  refine ⟨y, hy0, hcy,
    ⟨⟨fun i ↦ (y i : ℝ), ⟨fun i ↦ show (0 : ℝ) ≤ (y i : ℝ) by exact_mod_cast hy0 i, hcy⟩,
      rfl⟩, ?_⟩⟩
  rintro _ ⟨y', ⟨hy'0, hcy'⟩, rfl⟩
  rw [hdot]
  exact Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx0 hAx hy'0 hcy'

/-- If an integral-matrix system `0 ≤ x ∧ A *ᵥ x ≤ b` is TDI in the nonnegative-variable sense,
then the equivalent inequality system `[A; -I] *ᵥ x ≤ [b; 0]` is TDI in the sense of `IsTDI`. -/
theorem isTDI_fromRows_neg_one_of_isTDINonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℤ} {b : m → ℚ}
    (hTDI : IsTDINonneg (A.map Int.cast) b) :
    IsTDI (Matrix.fromRows (A.map Int.cast) (-1 : Matrix n n ℚ)) (Sum.elim b 0) := by
  rw [isTDI_iff_exists_int_dual_eq]
  intro c x AR bR cR hxP hmax
  have hAR : AR = Matrix.fromRows (A.map (Int.cast : ℤ → ℝ)) (-1 : Matrix n n ℝ) := by
    ext (i | j) k
    · simp [AR]
    · by_cases hjk : j = k <;> simp [AR, hjk]
  have hpoly_iff : ∀ x' : n → ℝ, x' ∈ polyhedron AR bR ↔
      0 ≤ x' ∧ (A.map (Int.cast : ℤ → ℝ)) *ᵥ x' ≤ fun i ↦ (b i : ℝ) := by
    intro x'
    rw [mem_polyhedron_iff, hAR, Matrix.fromRows_mulVec]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · have hj := h (Sum.inr j)
        simp only [bR, Sum.elim_inr, Matrix.neg_mulVec, Matrix.one_mulVec,
          Pi.neg_apply, Pi.zero_apply, Rat.cast_zero, neg_nonpos] at hj
        exact hj
      · simpa [bR] using h (Sum.inl i)
    · rintro ⟨hx'0, hAx'⟩ (i | j)
      · simpa [bR] using hAx' i
      · simp only [bR, Sum.elim_inr, Matrix.neg_mulVec, Matrix.one_mulVec,
          Pi.neg_apply, Pi.zero_apply, Rat.cast_zero, neg_nonpos]
        exact hx'0 j
  have hx' := (hpoly_iff x).mp hxP
  have hmapA : (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = A.map Int.cast := by
    ext i j; simp
  have hgr : IsGreatest ((cR ⬝ᵥ ·) '' {x' | 0 ≤ x' ∧
      ((A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ)) *ᵥ x' ≤ fun i ↦ (b i : ℝ)})
      (cR ⬝ᵥ x) := by
    rw [hmapA]
    refine ⟨⟨x, hx', rfl⟩, ?_⟩
    rintro _ ⟨x', hx'mem, rfl⟩
    exact hmax x' ((hpoly_iff x').mpr hx'mem)
  obtain ⟨y, hy0, hcy, hyLeast⟩ := hTDI c ⟨x, hgr⟩
  rw [hmapA] at hcy hyLeast
  obtain ⟨v, hvP, hvD⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg
    (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) cR
    ⟨x, hx'⟩ ⟨fun i ↦ (y i : ℝ), fun i ↦ show (0 : ℝ) ≤ (y i : ℝ) by exact_mod_cast hy0 i, hcy⟩
  have hgr' : IsGreatest ((cR ⬝ᵥ ·) '' {x' | 0 ≤ x' ∧
      (A.map (Int.cast : ℤ → ℝ)) *ᵥ x' ≤ fun i ↦ (b i : ℝ)}) (cR ⬝ᵥ x) := by
    simpa [hmapA] using hgr
  have hval : (fun i ↦ (y i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℝ)) = cR ⬝ᵥ x :=
    (hvD.unique hyLeast).symm.trans (hvP.unique hgr')
  let s : n → ℤ := fun j ↦ (y ᵥ* A) j - c j
  refine ⟨Sum.elim y s, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hy0 i
    · have hj : (c j : ℝ) ≤ ((fun i ↦ (y i : ℝ)) ᵥ* A.map Int.cast) j := hcy j
      have hcast : ((fun i ↦ (y i : ℝ)) ᵥ* A.map Int.cast) j = ((y ᵥ* A) j : ℝ) := by
        simp [Matrix.vecMul, dotProduct]
      rw [hcast] at hj
      have : c j ≤ (y ᵥ* A) j := by exact_mod_cast hj
      exact sub_nonneg.mpr this
  · rw [hAR]
    ext j
    simp only [cR, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.one_apply,
      mul_ite, mul_neg, mul_one, mul_zero, s]
    have hsum : ∑ i : m, (y i : ℝ) * (A.map (Int.cast : ℤ → ℝ)) i j = ((y ᵥ* A) j : ℝ) := by
      simp [Matrix.vecMul, dotProduct]
    rw [hsum, Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Int.cast_sub, Matrix.vecMul, dotProduct]
    ring
  · simp only [bR, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Rat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    exact hval

/-- **Edmonds–Giles vertex integrality** (sharp repair of Definition 2, `main.tex:433`): if a
rational linear system `A *ᵥ x ≤ b` is TDI and the right-hand side `b` is *integral*, then every
extreme point (vertex) of `{x | A *ᵥ x ≤ b}` is integral. -/
theorem IsTDI.integral_extremePoints {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℚ} {b : m → ℤ} (hTDI : IsTDI A (fun i ↦ (b i : ℚ))) {x : n → ℝ}
    (hx : x ∈ (polyhedron (A.map Rat.cast) (fun i ↦ (b i : ℝ))).extremePoints ℝ) :
    IsIntegralVec x := by
  classical
  let AR : Matrix m n ℝ := A.map Rat.cast
  let bR : m → ℝ := fun i ↦ (b i : ℝ)
  let I := {i : m // (AR *ᵥ x) i = bR i}
  let AI : Matrix I n ℝ := AR.submatrix (Subtype.val : I → m) id
  have hli : LinearIndependent ℝ AIᵀ.row := active_rows_linearIndependent_cols hx
  have hrank : AI.rank = Fintype.card n := by
    rw [← Matrix.rank_transpose, LinearIndependent.rank_matrix hli]
  have hsurj : AI.vecMul.Surjective := Matrix.vecMul_surjective_iff_rank_eq_card.mpr hrank
  let M : ℕ := ∏ i : m, ∏ k : n, (A i k).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun k _ ↦ (A i k).pos
  have hM_mul_int : ∀ (i : m) (k : n), ∃ z : ℤ, (M : ℚ) * A i k = (z : ℚ) := by
    intro i k
    have hdvd : (A i k).den ∣ M := by
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ℤ) * (A i k).num, ?_⟩
    have hden_ne : ((A i k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A i k).den_nz
    have hnum : (A i k).num = A i k * (A i k).den := (Rat.mul_den_eq_num (A i k)).symm
    calc
      (M : ℚ) * A i k = ((A i k).den : ℚ) * (q : ℚ) * A i k := by rw [hq]; push_cast; ring
      _ = (q : ℚ) * (A i k * (A i k).den) := by ring
      _ = (q : ℚ) * (A i k).num := by rw [← hnum]
      _ = (((q : ℤ) * (A i k).num : ℤ) : ℚ) := by push_cast; ring
  have hTDI' := (isTDI_iff_exists_int_dual_eq A (fun i ↦ (b i : ℚ))).mp hTDI
  intro j
  obtain ⟨lam, hlam⟩ := hsurj (Pi.single j (1 : ℝ))
  let K₀ : ℕ := ∑ i : I, Nat.ceil (|lam i|) + 1
  let K : ℕ := M * K₀
  have hK_ge : ∀ i : I, 0 ≤ (K : ℝ) + lam i := by
    intro i
    have h1 : |lam i| ≤ (Nat.ceil (|lam i|) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (|lam i|) : ℝ) ≤ (K₀ : ℝ) := by
      have hle : Nat.ceil (|lam i|) ≤ ∑ i' : I, Nat.ceil (|lam i'|) :=
        Finset.single_le_sum (f := fun i' : I ↦ Nat.ceil (|lam i'|))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast le_trans hle (Nat.le_succ _)
    have h3 : (K₀ : ℝ) ≤ (K : ℝ) := by
      have h1M : 1 ≤ M := hM_pos
      have : K₀ ≤ M * K₀ := Nat.le_mul_of_pos_left K₀ hM_pos
      exact_mod_cast this
    have h4 : -lam i ≤ |lam i| := neg_le_abs _
    linarith
  have hc_exists : ∀ k : n, ∃ z : ℤ, (z : ℚ) = ∑ i : I, (K : ℚ) * A i.1 k := by
    intro k
    have hterm : ∀ i : I, ∃ z : ℤ, (K : ℚ) * A i.1 k = (z : ℚ) := by
      intro i
      obtain ⟨z, hz⟩ := hM_mul_int i.1 k
      refine ⟨(K₀ : ℤ) * z, ?_⟩
      calc
        (K : ℚ) * A i.1 k = (K₀ : ℚ) * ((M : ℚ) * A i.1 k) := by
          dsimp only [K]; push_cast; ring
        _ = (K₀ : ℚ) * (z : ℚ) := by rw [hz]
        _ = (((K₀ : ℤ) * z : ℤ) : ℚ) := by push_cast; ring
    choose z hz using hterm
    refine ⟨∑ i : I, z i, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ (hz i).symm
  choose c hc using hc_exists
  have hcR : ∀ k : n, (c k : ℝ) = ∑ i : I, (K : ℝ) * AR i.1 k := by
    intro k
    have hq := congrArg (Rat.cast : ℚ → ℝ) (hc k)
    simpa [AR] using hq
  have hc_dot : ∀ x' : n → ℝ,
      (fun k ↦ (c k : ℝ)) ⬝ᵥ x' = ∑ i : I, (K : ℝ) * (AR *ᵥ x') i.1 := by
    intro x'
    calc
      (fun k ↦ (c k : ℝ)) ⬝ᵥ x' = ∑ k : n, (∑ i : I, (K : ℝ) * AR i.1 k) * x' k := by
        simp only [dotProduct, hcR]
      _ = ∑ k : n, ∑ i : I, (K : ℝ) * (AR i.1 k * x' k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : I, ∑ k : n, (K : ℝ) * (AR i.1 k * x' k) := Finset.sum_comm
      _ = ∑ i : I, (K : ℝ) * (AR *ᵥ x') i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
        rfl
  have hmax_c : ∀ x' ∈ polyhedron AR bR,
      (fun k ↦ (c k : ℝ)) ⬝ᵥ x' ≤ (fun k ↦ (c k : ℝ)) ⬝ᵥ x := by
    intro x' hx'
    rw [hc_dot x', hc_dot x]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [i.2]
    exact mul_le_mul_of_nonneg_left (hx' i.1) (Nat.cast_nonneg K)
  let c' : n → ℤ := c + Pi.single j 1
  have hc'_dot : ∀ x' : n → ℝ,
      (fun k ↦ (c' k : ℝ)) ⬝ᵥ x' = ∑ i : I, ((K : ℝ) + lam i) * (AR *ᵥ x') i.1 := by
    intro x'
    have hlam' : lam ᵥ* AI = Pi.single j (1 : ℝ) := hlam
    have hlam_dot : (Pi.single j (1 : ℝ)) ⬝ᵥ x' = ∑ i : I, lam i * (AR *ᵥ x') i.1 := by
      calc
        (Pi.single j (1 : ℝ)) ⬝ᵥ x' = (lam ᵥ* AI) ⬝ᵥ x' := by rw [← hlam']
        _ = lam ⬝ᵥ (AI *ᵥ x') := (Matrix.dotProduct_mulVec lam AI x').symm
        _ = ∑ i : I, lam i * (AR *ᵥ x') i.1 := rfl
    have hsplit : (fun k ↦ (c' k : ℝ)) ⬝ᵥ x' =
        (fun k ↦ (c k : ℝ)) ⬝ᵥ x' + (Pi.single j (1 : ℝ)) ⬝ᵥ x' := by
      simp only [c', dotProduct, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hsplit, hc_dot x', hlam_dot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmax_c' : ∀ x' ∈ polyhedron AR bR,
      (fun k ↦ (c' k : ℝ)) ⬝ᵥ x' ≤ (fun k ↦ (c' k : ℝ)) ⬝ᵥ x := by
    intro x' hx'
    rw [hc'_dot x', hc'_dot x]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [i.2]
    exact mul_le_mul_of_nonneg_left (hx' i.1) (hK_ge i)
  have hcastb : (fun i : m ↦ ((b i : ℚ) : ℝ)) = bR := by ext i; simp [bR]
  obtain ⟨y, -, -, hyEq⟩ :=
    hTDI' c x (by simpa [hcastb] using hx.1) (by simpa [hcastb] using hmax_c)
  obtain ⟨y', -, -, hy'Eq⟩ :=
    hTDI' c' x (by simpa [hcastb] using hx.1) (by simpa [hcastb] using hmax_c')
  rw [hcastb] at hyEq hy'Eq
  refine ⟨y' ⬝ᵥ b - y ⬝ᵥ b, ?_⟩
  have hdiff : (fun k ↦ (c' k : ℝ)) ⬝ᵥ x - (fun k ↦ (c k : ℝ)) ⬝ᵥ x = x j := by
    have hsplit : (fun k ↦ (c' k : ℝ)) ⬝ᵥ x =
        (fun k ↦ (c k : ℝ)) ⬝ᵥ x + (Pi.single j (1 : ℝ)) ⬝ᵥ x := by
      simp only [c', dotProduct, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hsplit]
    simp [dotProduct, Pi.single_apply]
  calc
    x j = (fun k ↦ (c' k : ℝ)) ⬝ᵥ x - (fun k ↦ (c k : ℝ)) ⬝ᵥ x := hdiff.symm
    _ = (fun i ↦ (y' i : ℝ)) ⬝ᵥ bR - (fun i ↦ (y i : ℝ)) ⬝ᵥ bR := by rw [← hy'Eq, ← hyEq]
    _ = ((y' ⬝ᵥ b - y ⬝ᵥ b : ℤ) : ℝ) := by simp [dotProduct, bR]

/-- Counterexample for Definition 2 (`\label{def.TDI}`, `main.tex:430-433`) when `b` is merely
rational rather than integral: the 1-variable system `1 * x ≤ 1/2` is TDI, yet its unique extreme
point `x = 1/2` is not integral. -/
theorem tdi_rational_rhs_nonintegral_vertex_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℚ) (b : Fin 1 → ℚ) (x : Fin 1 → ℝ),
      IsTDI A b ∧
      x ∈ (polyhedron (A.map Rat.cast) (fun i ↦ (b i : ℝ))).extremePoints ℝ ∧
      ¬ IsIntegralVec x := by
  let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → ℚ := fun _ ↦ (1 / 2 : ℚ)
  let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  refine ⟨A, b, x, ?_, ?_, ?_⟩
  · rw [isTDI_iff_exists_int_dual_eq]
    intro c x₀ AR bR cR hx₀ hmax
    have hx₀_le : x₀ 0 ≤ (1 / 2 : ℝ) := by
      have h := hx₀ 0
      simpa [AR, bR, A, b, Matrix.mulVec, dotProduct] using h
    have hc_nonneg : 0 ≤ c 0 := by
      by_contra hc_lt
      push Not at hc_lt
      let x₁ : Fin 1 → ℝ := fun _ ↦ x₀ 0 - 1
      have hx₁ : x₁ ∈ polyhedron AR bR := by
        intro i
        fin_cases i
        change (AR *ᵥ x₁) 0 ≤ bR 0
        simp only [AR, bR, A, b, x₁, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
          Matrix.of_apply, Rat.cast_one, one_mul, Rat.cast_div, Rat.cast_ofNat]
        linarith
      have hle := hmax x₁ hx₁
      simp only [cR, x₁, dotProduct, Fin.sum_univ_one] at hle
      have hcR_lt : (c 0 : ℝ) < 0 := by exact_mod_cast hc_lt
      nlinarith
    have hx₀_eq : (c 0 : ℝ) * x₀ 0 = (c 0 : ℝ) * (1 / 2 : ℝ) := by
      have hc0R : (0 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast hc_nonneg
      have hle1 : (c 0 : ℝ) * x₀ 0 ≤ (c 0 : ℝ) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hx₀_le hc0R
      have hx_mem : x ∈ polyhedron AR bR := by
        intro i
        fin_cases i
        simp [AR, bR, A, b, x, Matrix.mulVec, dotProduct]
      have hle2 : (c 0 : ℝ) * (1 / 2 : ℝ) ≤ (c 0 : ℝ) * x₀ 0 := by
        simpa [cR, x, dotProduct] using hmax x hx_mem
      exact le_antisymm hle1 hle2
    refine ⟨fun _ ↦ c 0, fun _ ↦ hc_nonneg, ?_, ?_⟩
    · ext j; fin_cases j; simp [AR, cR, A, Matrix.vecMul, dotProduct]
    · simp only [bR, cR, b, dotProduct, Fin.sum_univ_one, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat]
      linarith
  · rw [mem_extremePoints_iff_left]
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i; simp [A, b, x, Matrix.mulVec, dotProduct]
    · intro x₁ hx₁ x₂ hx₂ hseg
      have h1 : x₁ 0 ≤ 1 / 2 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx₁ 0
      have h2 : x₂ 0 ≤ 1 / 2 := by simpa [A, b, Matrix.mulVec, dotProduct] using hx₂ 0
      obtain ⟨a, b', ha, hb', hab, hcomb⟩ := hseg
      have h0 := congrFun hcomb 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x] at h0
      have hx₁0 : x₁ 0 = 1 / 2 := by nlinarith
      ext j; fin_cases j; exact hx₁0
  · intro hint
    obtain ⟨k, hk⟩ := hint 0
    have hk' : (1 / 2 : ℝ) = (k : ℝ) := hk
    have h2 : (1 : ℝ) = (2 * k : ℤ) := by push_cast; linarith
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega

/-! ## Definition 3: The Nucleolus (Bridge to `CslibFrontier`) -/

/-- Cooperative transferable-utility game carrier, reusing `Cslib.GameTheory.CooperativeGame`. -/
public abbrev CooperativeGame (A : Type*) := Cslib.GameTheory.CooperativeGame A

/-- The vector `θ(v)` of **Definition 3** (`\label{def.nucleolus}`, `main.tex:462-465`): the
`2 ^ |A| - 2` coalition surpluses `(∑ i ∈ S, v i) - G.val S` for proper nonempty coalitions
`∅ ⊂ S ⊂ A`, sorted in non-decreasing order. -/
noncomputable def properSatisfactionVector {A : Type*} [Fintype A] [DecidableEq A]
    (G : CooperativeGame A) (v : A → ℝ) :
    Fin (Fintype.card {S : Finset A // S ∈ CooperativeGame.properNonemptyCoalitions A}) → ℝ :=
  fun k ↦ -G.sortProperExcess v k

/-- `properSatisfactionVector G v` is sorted in non-decreasing order (`main.tex:464`). -/
theorem properSatisfactionVector_monotone {A : Type*} [Fintype A] [DecidableEq A]
    (G : CooperativeGame A) (v : A → ℝ) :
    Monotone (properSatisfactionVector G v) := by
  intro i j hij
  exact neg_le_neg (sortDesc_antitone _ hij)

/-- **Definition 3** (`\label{def.nucleolus}`, `main.tex:462-465`): nucleolus predicate, directly
reusing `Cslib.GameTheory.CooperativeGame.IsNucleolus`. -/
public abbrev IsNucleolus {A : Type*} [Fintype A] (G : CooperativeGame A) (v : A → ℝ) : Prop :=
  G.IsNucleolus v

/-- **Definition 3** (`\label{def.nucleolus}`, `main.tex:462-465`): the nucleolus `ν(G)`, directly
reusing `Cslib.GameTheory.CooperativeGame.nucleolus`. -/
public noncomputable abbrev nucleolus {A : Type*} [Fintype A] (G : CooperativeGame A) : A → ℝ :=
  G.nucleolus

private lemma neg_lex_le_iff {κ : Type*} [LinearOrder κ] (f g : κ → ℝ) :
    toLex (fun k ↦ -f k) ≤ toLex (fun k ↦ -g k) ↔ toLex g ≤ toLex f := by
  constructor <;> intro h
  · rcases eq_or_lt_of_le h with heq | ⟨k, hprev, hlt⟩
    · have hfg : f = g := by
        ext i
        have hi : -f i = -g i := congrFun (congrArg ofLex heq) i
        linarith
      rw [hfg]
    · refine le_of_lt ⟨k, fun j hj ↦ ?_, ?_⟩
      · have hj' : -f j = -g j := hprev j hj
        change g j = f j
        linarith
      · have hlt' : -f k < -g k := hlt
        change g k < f k
        linarith
  · rcases eq_or_lt_of_le h with heq | ⟨k, hprev, hlt⟩
    · have hgf : g = f := congrArg ofLex heq
      rw [hgf]
    · refine le_of_lt ⟨k, fun j hj ↦ ?_, ?_⟩
      · have hj' : g j = f j := hprev j hj
        change -f j = -g j
        linarith
      · have hlt' : g k < f k := hlt
        change -f k < -g k
        linarith

/-- Exact equivalence between `IsNucleolus` and the paper's Definition 3 (`main.tex:462-465`):
an imputation `v` is the nucleolus iff it lexicographically maximizes the non-decreasingly sorted
proper-coalition surplus vector `θ(v) = properSatisfactionVector G v`. -/
theorem isNucleolus_iff_lexMax_properSatisfaction {A : Type*} [Fintype A] [DecidableEq A]
    (G : CooperativeGame A) (v : A → ℝ) :
    IsNucleolus G v ↔
      v ∈ G.imputations ∧
        ∀ u ∈ G.imputations,
          toLex (properSatisfactionVector G u) ≤ toLex (properSatisfactionVector G v) := by
  constructor
  · intro ⟨hv, hmin⟩
    refine ⟨hv, fun u hu ↦ ?_⟩
    unfold properSatisfactionVector
    rw [neg_lex_le_iff]
    exact (G.sortExcess_lex_le_iff_proper hv.1 hu.1).mp (hmin u hu)
  · intro ⟨hv, hmax⟩
    refine ⟨hv, fun u hu ↦ ?_⟩
    rw [G.sortExcess_lex_le_iff_proper hv.1 hu.1]
    have h := hmax u hu
    unfold properSatisfactionVector at h
    exact (neg_lex_le_iff _ _).mp h

/-- Existence and uniqueness of the nucleolus whenever the imputation set is nonempty
(`main.tex:464`). -/
theorem existsUnique_nucleolus {A : Type*} [Fintype A] (G : CooperativeGame A)
    (hle : ∑ i : A, G.val {i} ≤ G.val Finset.univ) :
    ∃! v : A → ℝ, IsNucleolus G v :=
  G.existsUnique_nucleolus hle

/-- Whenever the core is nonempty, the nucleolus lies in the core (`main.tex:460`). -/
theorem nucleolus_inCore_of_nonemptyCore {A : Type*} [Fintype A] (G : CooperativeGame A)
    (hcore : G.NonemptyCore) :
    G.InCore (nucleolus G) :=
  G.nucleolus_inCore_of_nonemptyCore hcore

end Papers.arxiv_2209_04903
