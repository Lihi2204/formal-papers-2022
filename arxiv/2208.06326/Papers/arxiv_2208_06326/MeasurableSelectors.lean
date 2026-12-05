module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Borel-Measurable Complementary Sketch and Leading Singular Vector Selectors

This module constructs deterministic, Borel-measurable selectors for the complementary sketch
`A ∈ ℝ^{n × (n - p)}` of a design matrix `X ∈ ℝ^{n × p}` and for a unit leading left singular
vector `v̂ ∈ ℝ^p` of a correlation matrix `M ∈ ℝ^{p × ι}`, together with the principal sine angle
`sin ∠(u, v)`. Measurability ensures that sample-split leading singular vectors remain measurable
random variables independent of held-out evaluation folds in Theorem 5 and Corollary 7 of Gao and
Wang (`arXiv:2208.06326v1`).

## Main declarations

* `Papers.arxiv_2208_06326.canonicalSketch`,
  `Papers.arxiv_2208_06326.measurable_canonicalSketch`,
  `Papers.arxiv_2208_06326.isComplementarySketch_canonicalSketch`: Borel-measurable canonical
  complementary sketch on the positive-definite Gram locus `(X^\top X).PosDef`.
* `Papers.arxiv_2208_06326.sinAngle`, `Papers.arxiv_2208_06326.IsLeadingLeftSingularVec`,
  `Papers.arxiv_2208_06326.canonicalLeadingLeftSingularVec`,
  `Papers.arxiv_2208_06326.measurable_canonicalLeadingLeftSingularVec`,
  `Papers.arxiv_2208_06326.isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec`: principal
  sine angle and Borel-measurable unit leading left singular vector selector.

## Source correspondence

* `cpreg.tex`:
  * Lines 283, 293: `canonicalSketch`,
    `IsLeadingLeftSingularVec`, `canonicalLeadingLeftSingularVec`.
  * Lines 458, 1058, 1069: `sinAngle`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Measurable Canonical Complementary Sketch -/

private def pickUnitColAux {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    List (Fin n) → Fin n → ℝ
  | [] => 0
  | i :: rest =>
    let s := ∑ j : Fin n, (R j i) ^ 2
    if 0 < s then fun j ↦ R j i / √s else pickUnitColAux R rest

private def buildSketchCols {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    ∀ r : ℕ, Matrix (Fin n) (Fin r) ℝ
  | 0 => 0
  | r + 1 =>
    let A := buildSketchCols P r
    let R := P - A * Aᵀ
    let u := pickUnitColAux R (List.finRange n)
    Matrix.of fun j (k : Fin (r + 1)) ↦ if hk : k.val < r then A j ⟨k.val, hk⟩ else u j

private theorem measurable_pickUnitColAux {α : Type*} [MeasurableSpace α] {n : ℕ}
    {R : α → Matrix (Fin n) (Fin n) ℝ} (hR : Measurable R) :
    ∀ L : List (Fin n), Measurable (fun x ↦ pickUnitColAux (R x) L)
  | [] => measurable_const
  | i :: rest => by
    have hsum : Measurable (fun x : α ↦ ∑ j : Fin n, (R x j i) ^ 2) := by fun_prop
    have hs : MeasurableSet {x : α | 0 < ∑ j : Fin n, (R x j i) ^ 2} := hsum measurableSet_Ioi
    have hbranch : Measurable (fun x : α ↦ fun j : Fin n ↦
        R x j i / √(∑ l : Fin n, (R x l i) ^ 2)) := by
      rw [measurable_pi_iff]; intro j; fun_prop
    exact Measurable.ite hs hbranch (measurable_pickUnitColAux hR rest)

private theorem measurable_buildSketchCols {α : Type*} [MeasurableSpace α] {n : ℕ}
    {P : α → Matrix (Fin n) (Fin n) ℝ} (hP : Measurable P) :
    ∀ r : ℕ, Measurable (fun x ↦ buildSketchCols (P x) r)
  | 0 => measurable_const
  | r + 1 => by
    have hA : Measurable (fun x ↦ buildSketchCols (P x) r) := measurable_buildSketchCols hP r
    have hA_entry : ∀ j : Fin n, ∀ k : Fin r, Measurable (fun x ↦ buildSketchCols (P x) r j k) :=
      fun j k ↦ (measurable_pi_iff.mp ((measurable_pi_iff.mp hA) j)) k
    have hP_entry : ∀ j i : Fin n, Measurable (fun x ↦ P x j i) :=
      fun j i ↦ (measurable_pi_iff.mp ((measurable_pi_iff.mp hP) j)) i
    have hR : Measurable (fun x ↦ P x - buildSketchCols (P x) r * (buildSketchCols (P x) r)ᵀ) :=
      Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
        fun_prop
    have hu := measurable_pickUnitColAux hR (List.finRange n)
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ ?_
    simp only [buildSketchCols, Matrix.of_apply]
    by_cases hk : k.val < r
    · simp only [hk, ↓reduceDIte]; exact hA_entry j ⟨k.val, hk⟩
    · simp only [hk, ↓reduceDIte]; exact (measurable_pi_iff.mp hu) j

private theorem pickUnitColAux_spec {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    ∀ L : List (Fin n), (∃ i ∈ L, 0 < ∑ j : Fin n, (R j i) ^ 2) →
      ∃ i₀ : Fin n, 0 < ∑ j : Fin n, (R j i₀) ^ 2 ∧
        pickUnitColAux R L = fun j ↦ R j i₀ / √(∑ l : Fin n, (R l i₀) ^ 2)
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | i :: rest, ⟨m, hm_mem, hm_pos⟩ => by
    simp only [pickUnitColAux]
    by_cases hi : 0 < ∑ j : Fin n, (R j i) ^ 2
    · exact ⟨i, hi, by simp [hi]⟩
    · simp only [hi, ↓reduceIte]
      rcases List.mem_cons.mp hm_mem with rfl | hm_rest
      · exact absurd hm_pos hi
      · exact pickUnitColAux_spec R rest ⟨m, hm_rest, hm_pos⟩

private theorem buildSketchCols_spec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {m : ℕ}
    (hPsym : Pᵀ = P) (hPidem : P * P = P) (htrP : P.trace = (m : ℝ)) :
    ∀ r : ℕ, r ≤ m →
      (buildSketchCols P r).IsOrthonormalCols ∧ P * buildSketchCols P r = buildSketchCols P r
  | 0, _ => by
    refine ⟨?_, by simp [buildSketchCols]⟩
    rw [Matrix.isOrthonormalCols_iff]; ext k₁ _; exact Fin.elim0 k₁
  | r + 1, hrm => by
    obtain ⟨hA_orth, hPA⟩ := buildSketchCols_spec hPsym hPidem htrP r (Nat.le_of_succ_le hrm)
    let A := buildSketchCols P r
    have hAA : Aᵀ * A = 1 := Matrix.isOrthonormalCols_iff.mp hA_orth
    have hAtP : Aᵀ * P = Aᵀ := by simpa [hPsym] using congrArg Matrix.transpose hPA
    let R : Matrix (Fin n) (Fin n) ℝ := P - A * Aᵀ
    have hRsym : Rᵀ = R := by simp [R, hPsym]
    have hRR : R * R = R := by
      dsimp only [R]
      have h1 : P * (A * Aᵀ) = A * Aᵀ := by rw [← Matrix.mul_assoc, hPA]
      have h2 : (A * Aᵀ) * P = A * Aᵀ := by rw [Matrix.mul_assoc, hAtP]
      have h3 : (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := by
        calc (A * Aᵀ) * (A * Aᵀ) = A * (Aᵀ * A) * Aᵀ := by simp [Matrix.mul_assoc]
          _ = A * Aᵀ := by rw [hAA, Matrix.mul_one]
      noncomm_ring [hPidem, h1, h2, h3]
    have hAtR : Aᵀ * R = 0 := by
      calc Aᵀ * R = Aᵀ * P - (Aᵀ * A) * Aᵀ := by simp [R, Matrix.mul_sub, Matrix.mul_assoc]
        _ = 0 := by rw [hAtP, hAA, Matrix.one_mul, sub_self]
    have hPR : P * R = R := by
      calc P * R = P * P - (P * A) * Aᵀ := by simp [R, Matrix.mul_sub, Matrix.mul_assoc]
        _ = R := by rw [hPidem, hPA]
    have htrA : (A * Aᵀ).trace = (r : ℝ) := by
      rw [Matrix.trace_mul_comm A Aᵀ, hAA]; simp
    have hsumR : ∑ i : Fin n, ∑ j : Fin n, (R j i) ^ 2 = (m : ℝ) - (r : ℝ) := by
      have htrR : (Rᵀ * R).trace = (m : ℝ) - (r : ℝ) := by
        rw [hRsym, hRR]; simp [R, htrP, htrA]
      rw [← htrR, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag, Matrix.mul_apply, sq]
    have hex_col : ∃ i ∈ List.finRange n, 0 < ∑ j : Fin n, (R j i) ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ i : Fin n, ∑ j : Fin n, (R j i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i (List.mem_finRange i))
          (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      have hlt : ((r : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hrm
      linarith
    obtain ⟨i₀, hs_pos, hu_eq⟩ := pickUnitColAux_spec R (List.finRange n) hex_col
    set s := ∑ l : Fin n, (R l i₀) ^ 2
    let u := pickUnitColAux R (List.finRange n)
    have hu_val : ∀ j : Fin n, u j = R j i₀ / √s := fun j ↦ congr_fun hu_eq j
    have hu_norm : ∑ j : Fin n, u j * u j = 1 := by
      have hsq : ∑ j : Fin n, u j * u j = s / (√s * √s) := by
        calc ∑ j : Fin n, u j * u j
            = ∑ j : Fin n, (R j i₀) ^ 2 / (√s * √s) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hu_val]; ring
          _ = s / (√s * √s) := by rw [← Finset.sum_div]
      rw [hsq, Real.mul_self_sqrt hs_pos.le, div_self hs_pos.ne']
    have hAu : ∀ k : Fin r, ∑ j : Fin n, A j k * u j = 0 := fun k ↦ by
      have h0 : ∑ j : Fin n, A j k * R j i₀ = 0 := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hAtR k) i₀
      calc ∑ j : Fin n, A j k * u j = (∑ j : Fin n, A j k * R j i₀) / √s := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hu_val]; ring
        _ = 0 := by rw [h0, zero_div]
    have hPu : ∀ j : Fin n, ∑ l : Fin n, P j l * u l = u j := fun j ↦ by
      have hPRj : ∑ l : Fin n, P j l * R l i₀ = R j i₀ := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hPR j) i₀
      calc ∑ l : Fin n, P j l * u l = (∑ l : Fin n, P j l * R l i₀) / √s := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hu_val]; ring
        _ = u j := by rw [hPRj, hu_val]
    refine ⟨?_, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]; ext k₁ k₂
      simp only [buildSketchCols, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply]
      by_cases hk1 : k₁.val < r <;> by_cases hk2 : k₂.val < r
      · have h := congr_fun (congr_fun hAA ⟨k₁.val, hk1⟩) ⟨k₂.val, hk2⟩
        simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.ext_iff]
          at h ⊢
        simpa [hk1, hk2] using h
      · simp only [hk1, hk2, ↓reduceDIte]
        have hne : k₁ ≠ k₂ := fun h ↦ hk2 (h ▸ hk1)
        simpa [hne] using hAu ⟨k₁.val, hk1⟩
      · simp only [hk1, hk2, ↓reduceDIte]
        have hne : k₁ ≠ k₂ := fun h ↦ hk1 (h ▸ hk2)
        have hcomm : ∑ x : Fin n, u x * A x ⟨k₂.val, hk2⟩ =
            ∑ x : Fin n, A x ⟨k₂.val, hk2⟩ * u x :=
          Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        rw [hcomm]; simpa [hne] using hAu ⟨k₂.val, hk2⟩
      · have heq : k₁ = k₂ := by ext; omega
        simpa [hk1, hk2, heq] using hu_norm
    · ext j k; simp only [buildSketchCols, Matrix.mul_apply, Matrix.of_apply]
      by_cases hk : k.val < r
      · have h := congr_fun (congr_fun hPA j) ⟨k.val, hk⟩
        simpa [A, Matrix.mul_apply, hk] using h
      · simpa [hk] using hPu j

/-- Measurable canonical complementary sketch `canonicalSketch X ∈ ℝ^{n × (n - p)}` constructed
by deterministic Gram–Schmidt orthonormalization of the columns of `I_n - X (X^\top X)⁻¹ X^\top`. -/
def canonicalSketch {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (n - p)) ℝ :=
  buildSketchCols (1 - X * (Xᵀ * X)⁻¹ * Xᵀ) (n - p)

theorem measurable_canonicalSketch (n p : ℕ) :
    Measurable (canonicalSketch (n := n) (p := p)) := by
  have hS : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ Xᵀ * X) :=
    Measurable.of_eval fun j₁ ↦ Measurable.of_eval fun j₂ ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  have hinv_mat : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹) := by
    have hdet : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (M.det)⁻¹) :=
      measurable_inv.comp (Continuous.matrix_det continuous_id).measurable
    have hadj : Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M.adjugate) :=
      (Continuous.matrix_adjugate continuous_id).measurable
    refine Measurable.of_eval fun j₁ ↦ Measurable.of_eval fun j₂ ↦ ?_
    have heq : (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹ j₁ j₂) =
        fun M ↦ (M.det)⁻¹ * M.adjugate j₁ j₂ := by
      ext M; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact hdet.mul ((measurable_pi_iff.mp ((measurable_pi_iff.mp hadj) j₁)) j₂)
  have hinvS : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (Xᵀ * X)⁻¹) := hinv_mat.comp hS
  have h1 : ∀ a b : Fin p, Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (Xᵀ * X)⁻¹ a b) :=
    fun a b ↦ (measurable_pi_iff.mp ((measurable_pi_iff.mp hinvS) a)) b
  have hP : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ 1 - X * (Xᵀ * X)⁻¹ * Xᵀ) :=
    Measurable.of_eval fun i₁ ↦ Measurable.of_eval fun i₂ ↦ by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  exact measurable_buildSketchCols hP (n - p)

/-- Whenever `X^\top X` is positive definite, `canonicalSketch X` is a valid complementary sketch
for `X` (`(canonicalSketch X)^\top (canonicalSketch X) = I_{n - p}` and
`(canonicalSketch X)^\top X = 0`). -/
theorem isComplementarySketch_canonicalSketch {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : (Xᵀ * X).PosDef) :
    IsComplementarySketch X (canonicalSketch X) := by
  obtain ⟨A₀, hA₀⟩ := exists_isComplementarySketch X
  obtain ⟨hA₀_orth, hA₀_zero⟩ := isComplementarySketch_iff.mp hA₀
  have hP_eq : 1 - X * (Xᵀ * X)⁻¹ * Xᵀ = A₀ * A₀ᵀ :=
    (hA₀.mul_transpose_eq_one_sub hX).symm
  let P := 1 - X * (Xᵀ * X)⁻¹ * Xᵀ
  have hPsym : Pᵀ = P := by simp [P, hP_eq]
  have hPidem : P * P = P := by
    rw [show P = A₀ * A₀ᵀ from hP_eq]
    calc (A₀ * A₀ᵀ) * (A₀ * A₀ᵀ) = A₀ * (A₀ᵀ * A₀) * A₀ᵀ := by simp [Matrix.mul_assoc]
      _ = A₀ * A₀ᵀ := by rw [Matrix.isOrthonormalCols_iff.mp hA₀_orth, Matrix.mul_one]
  have htrP : P.trace = ((n - p : ℕ) : ℝ) := by
    rw [show P = A₀ * A₀ᵀ from hP_eq, Matrix.trace_mul_comm A₀ A₀ᵀ,
      Matrix.isOrthonormalCols_iff.mp hA₀_orth]
    simp
  have hPX : P * X = 0 := by
    rw [show P = A₀ * A₀ᵀ from hP_eq, Matrix.mul_assoc, hA₀_zero, Matrix.mul_zero]
  obtain ⟨horth, hPA⟩ := buildSketchCols_spec hPsym hPidem htrP (n - p) le_rfl
  refine isComplementarySketch_iff.mpr ⟨horth, ?_⟩
  change (buildSketchCols P (n - p))ᵀ * X = 0
  calc (buildSketchCols P (n - p))ᵀ * X
      = (P * buildSketchCols P (n - p))ᵀ * X := by rw [hPA]
    _ = (buildSketchCols P (n - p))ᵀ * (Pᵀ * X) := by simp [Matrix.mul_assoc]
    _ = 0 := by rw [hPsym, hPX, Matrix.mul_zero]

/-! ### 2. Principal Angle and Borel-Measurable Leading Left Singular Vector -/

/-- Principal sine angle `sin ∠(u, v) = √(1 - (⟨u, v⟩ / (‖u‖ ‖v‖))²)` between two vectors in
`EuclideanSpace ℝ (Fin p)` (`cpreg.tex:458, 1069`). -/
def sinAngle {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) : ℝ :=
  √(1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ 2)

theorem sinAngle_def {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    sinAngle u v = √(1 - (⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)) ^ 2) := by rfl

/-- A vector `v ∈ ℝ^p` is a leading left singular vector of `M : Matrix (Fin p) ι ℝ` when
`‖v‖_2 = 1` and `‖M^\top v‖_2 = ‖M‖_op`. -/
def IsLeadingLeftSingularVec {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin p) ι ℝ) (v : EuclideanSpace ℝ (Fin p)) : Prop :=
  ‖v‖ = 1 ∧ ‖Mᵀ.toEuclideanLin v‖ = Matrix.spectralNorm M

@[simp]
theorem isLeadingLeftSingularVec_iff {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix (Fin p) ι ℝ} {v : EuclideanSpace ℝ (Fin p)} :
    IsLeadingLeftSingularVec M v ↔ ‖v‖ = 1 ∧ ‖Mᵀ.toEuclideanLin v‖ = Matrix.spectralNorm M := by
  rfl

private def gsSum {p : ℕ} : List (Fin p → ℝ) → (Fin p → ℝ) → Fin p → ℝ
  | [], _ => 0
  | u :: us, v => (u ⬝ᵥ v) • u + gsSum us v

private def gsProj {p : ℕ} (us : List (Fin p → ℝ)) (v : Fin p → ℝ) : Fin p → ℝ :=
  v - gsSum us v

private def IsOrthoList {p : ℕ} : List (Fin p → ℝ) → Prop
  | [] => True
  | u :: us => u ⬝ᵥ u = 1 ∧ (∀ w ∈ us, w ⬝ᵥ u = 0) ∧ IsOrthoList us

private def buildColSpan {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    List (Fin p) → List (Fin p → ℝ)
  | [] => []
  | k :: rest =>
    let us := buildColSpan B rest
    let r := gsProj us (fun j ↦ B j k)
    let s := ∑ j : Fin p, (r j) ^ 2
    if 0 < s then (fun j ↦ r j / √s) :: us else us

private def pickKernelVec {p : ℕ} (us : List (Fin p → ℝ)) :
    List (Fin p) → Fin p → ℝ
  | [] => 0
  | i :: rest =>
    let w := gsProj us (Pi.single i 1)
    let s := ∑ j : Fin p, (w j) ^ 2
    if 0 < s then fun j ↦ w j / √s else pickKernelVec us rest

/-- Borel-measurable canonical leading left singular vector of `M : Matrix (Fin p) ι ℝ` (returning
`0` only in the empty ambient dimension `p = 0`). -/
def canonicalLeadingLeftSingularVec {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin p) ι ℝ) : EuclideanSpace ℝ (Fin p) :=
  let B : Matrix (Fin p) (Fin p) ℝ := (Matrix.spectralNorm M) ^ 2 • 1 - M * Mᵀ
  WithLp.toLp 2 (pickKernelVec (buildColSpan B (List.finRange p)) (List.finRange p))

private theorem dotProduct_gsSum_of_ortho {p : ℕ} :
    ∀ {us : List (Fin p → ℝ)}, IsOrthoList us → ∀ {w : Fin p → ℝ}, w ∈ us →
      ∀ v : Fin p → ℝ, w ⬝ᵥ gsSum us v = w ⬝ᵥ v
  | [], _, _, hw, _ => nomatch hw
  | u :: us, ⟨hu_norm, hu_orth, hus⟩, w, hw, v => by
    simp only [gsSum, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases List.mem_cons.mp hw with rfl | hw_us
    · have h0 : ∀ z : List (Fin p → ℝ), (∀ a ∈ z, a ⬝ᵥ w = 0) → w ⬝ᵥ gsSum z v = 0 := by
        intro z hz
        induction z with
        | nil => simp [gsSum]
        | cons a rest ih =>
          have haw : w ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hz a List.mem_cons_self
          simp [gsSum, dotProduct_add, dotProduct_smul, haw,
            ih fun b hb ↦ hz b (List.mem_cons_of_mem _ hb)]
      rw [hu_norm, mul_one, h0 us hu_orth, add_zero]
    · rw [hu_orth w hw_us, mul_zero, zero_add, dotProduct_gsSum_of_ortho hus hw_us v]

private theorem dotProduct_gsProj_eq_zero {p : ℕ} {us : List (Fin p → ℝ)} (hus : IsOrthoList us)
    {w : Fin p → ℝ} (hw : w ∈ us) (v : Fin p → ℝ) :
    w ⬝ᵥ gsProj us v = 0 := by
  simp [gsProj, dotProduct_sub, dotProduct_gsSum_of_ortho hus hw v]

private theorem gsSum_eq_zero_of_forall_ortho {p : ℕ} :
    ∀ (us : List (Fin p → ℝ)) {v : Fin p → ℝ}, (∀ u ∈ us, u ⬝ᵥ v = 0) → gsSum us v = 0
  | [], _, _ => rfl
  | u :: us, v, h => by
    simp [gsSum, h u List.mem_cons_self,
      gsSum_eq_zero_of_forall_ortho us fun w hw ↦ h w (List.mem_cons_of_mem _ hw)]

private theorem gsSum_dotProduct_eq_zero {p : ℕ} :
    ∀ (z : List (Fin p → ℝ)) (c w : Fin p → ℝ), (∀ a ∈ z, a ⬝ᵥ w = 0) → gsSum z c ⬝ᵥ w = 0
  | [], _, _, _ => by simp [gsSum]
  | a :: z', c, w, hz => by
    simp [gsSum, add_dotProduct, smul_dotProduct, hz a List.mem_cons_self,
      gsSum_dotProduct_eq_zero z' c w fun b hb ↦ hz b (List.mem_cons_of_mem _ hb)]

private theorem buildColSpan_spec {p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    ∀ L : List (Fin p),
      IsOrthoList (buildColSpan B L) ∧
        (∀ v₀ : Fin p → ℝ, (∀ k ∈ L, (fun j ↦ B j k) ⬝ᵥ v₀ = 0) →
          ∀ u ∈ buildColSpan B L, u ⬝ᵥ v₀ = 0) ∧
        (∀ w : Fin p → ℝ, (∀ u ∈ buildColSpan B L, u ⬝ᵥ w = 0) →
          ∀ k ∈ L, (fun j ↦ B j k) ⬝ᵥ w = 0)
  | [] => by
    refine ⟨trivial, ?_, ?_⟩
    · intro _ _ _ hu; nomatch hu
    · intro _ _ _ hk; nomatch hk
  | k :: rest => by
    obtain ⟨hus, hker, hspan⟩ := buildColSpan_spec B rest
    simp only [buildColSpan]
    set us := buildColSpan B rest
    let col : Fin p → ℝ := fun j ↦ B j k
    let r := gsProj us col
    set s := ∑ j : Fin p, (r j) ^ 2
    by_cases hs : 0 < s
    · simp only [hs, ↓reduceIte]
      let u_new : Fin p → ℝ := fun j ↦ r j / √s
      have hu_norm : u_new ⬝ᵥ u_new = 1 := by
        have hsq : u_new ⬝ᵥ u_new = s / (√s * √s) := by
          calc u_new ⬝ᵥ u_new = ∑ j : Fin p, (r j) ^ 2 / (√s * √s) :=
                Finset.sum_congr rfl fun j _ ↦ by dsimp [u_new]; ring
            _ = s / (√s * √s) := by rw [← Finset.sum_div]
        rw [hsq, Real.mul_self_sqrt hs.le, div_self hs.ne']
      have hu_orth : ∀ w ∈ us, w ⬝ᵥ u_new = 0 := fun w hw ↦ by
        have h0 := dotProduct_gsProj_eq_zero hus hw col
        calc w ⬝ᵥ u_new = (w ⬝ᵥ r) / √s := by
              dsimp [dotProduct, u_new]
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [h0, zero_div]
      refine ⟨⟨hu_norm, hu_orth, hus⟩, ?_, ?_⟩
      · intro v₀ hv₀ u hu_mem
        have hv_rest : ∀ u' ∈ us, u' ⬝ᵥ v₀ = 0 :=
          hker v₀ fun k' hk' ↦ hv₀ k' (List.mem_cons_of_mem _ hk')
        rcases List.mem_cons.mp hu_mem with rfl | hu_rest
        · have hgs0 : gsSum us col ⬝ᵥ v₀ = 0 := gsSum_dotProduct_eq_zero us col v₀ hv_rest
          have hr0 : r ⬝ᵥ v₀ = 0 := by
            simp [r, col, gsProj, sub_dotProduct, hv₀ k List.mem_cons_self, hgs0]
          calc u_new ⬝ᵥ v₀ = (r ⬝ᵥ v₀) / √s := by
                dsimp [dotProduct, u_new]
                rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by rw [hr0, zero_div]
        · exact hv_rest u hu_rest
      · intro w hw k' hk'
        have hw_rest : ∀ u' ∈ us, u' ⬝ᵥ w = 0 := fun u' hu' ↦
          hw u' (List.mem_cons_of_mem _ hu')
        rcases List.mem_cons.mp hk' with rfl | hk_rest
        · have huw : u_new ⬝ᵥ w = 0 := hw u_new List.mem_cons_self
          have hrw : r ⬝ᵥ w = 0 := by
            have hdiv : (r ⬝ᵥ w) / √s = 0 := by
              simpa [dotProduct, u_new, div_mul_eq_mul_div, ← Finset.sum_div] using huw
            exact (div_eq_zero_iff.mp hdiv).resolve_right (Real.sqrt_ne_zero'.mpr hs)
          have hgs_w : gsSum us col ⬝ᵥ w = 0 := gsSum_dotProduct_eq_zero us col w hw_rest
          have hsub : col ⬝ᵥ w - gsSum us col ⬝ᵥ w = 0 := by
            simpa [r, gsProj, sub_dotProduct] using hrw
          linarith
        · exact hspan w hw_rest k' hk_rest
    · simp only [hs, ↓reduceIte]
      refine ⟨hus, fun v₀ hv₀ ↦ hker v₀ fun k' hk' ↦ hv₀ k' (List.mem_cons_of_mem _ hk'), ?_⟩
      intro w hw k' hk'
      rcases List.mem_cons.mp hk' with rfl | hk_rest
      · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hr0 : ∀ j : Fin p, r j = 0 := fun j ↦
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs0
            j (Finset.mem_univ j))
        have hrw : r ⬝ᵥ w = 0 := by simp [dotProduct, hr0]
        have hgs_w : gsSum us col ⬝ᵥ w = 0 := gsSum_dotProduct_eq_zero us col w hw
        have hsub : col ⬝ᵥ w - gsSum us col ⬝ᵥ w = 0 := by
          simpa [r, gsProj, sub_dotProduct] using hrw
        linarith
      · exact hspan w hw k' hk_rest

private theorem pickKernelVec_spec {p : ℕ} (us : List (Fin p → ℝ)) :
    ∀ L : List (Fin p),
      (∃ i ∈ L, 0 < ∑ j : Fin p, (gsProj us (Pi.single i 1) j) ^ 2) →
      ∃ i₀ : Fin p, 0 < ∑ j : Fin p, (gsProj us (Pi.single i₀ 1) j) ^ 2 ∧
        pickKernelVec us L = fun j ↦ gsProj us (Pi.single i₀ 1) j /
          √(∑ l : Fin p, (gsProj us (Pi.single i₀ 1) l) ^ 2)
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | i :: rest, ⟨m, hm_mem, hm_pos⟩ => by
    simp only [pickKernelVec]
    by_cases hi : 0 < ∑ j : Fin p, (gsProj us (Pi.single i 1) j) ^ 2
    · exact ⟨i, hi, by simp [hi]⟩
    · simp only [hi, ↓reduceIte]
      rcases List.mem_cons.mp hm_mem with rfl | hm_rest
      · exact absurd hm_pos hi
      · exact pickKernelVec_spec us rest ⟨m, hm_rest, hm_pos⟩

private theorem exists_unit_vec_in_top_kernel {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hp : 1 ≤ p) (M : Matrix (Fin p) ι ℝ) :
    ∃ v₀ : EuclideanSpace ℝ (Fin p), ‖v₀‖ = 1 ∧
      ∀ k : Fin p,
        (fun j ↦ ((Matrix.spectralNorm M) ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - M * Mᵀ) j k) ⬝ᵥ
          v₀.ofLp = 0 := by
  by_cases hι : Nonempty ι
  · let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let M' : Matrix (Fin p) (Fin (Fintype.card ι)) ℝ := M.submatrix id e.symm
    have hM_mul : M * Mᵀ = M' * M'ᵀ := by
      ext j₁ j₂
      simp only [M', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      exact (e.symm.sum_comp (fun l ↦ M j₁ l * M j₂ l)).symm
    have hM_norm : Matrix.spectralNorm M = Matrix.spectralNorm M' := by
      have hsq : Matrix.spectralNorm M' ^ 2 = Matrix.spectralNorm M ^ 2 := by
        rw [← Matrix.spectralNorm_mul_transpose_self, ← Matrix.spectralNorm_mul_transpose_self,
          hM_mul]
      nlinarith [Matrix.spectralNorm_nonneg M, Matrix.spectralNorm_nonneg M']
    have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hι
    have h0 : 0 < min p (Fintype.card ι) := Nat.lt_min.mpr ⟨hp, hcard_pos⟩
    let D := Matrix.canonicalThinSVD M'
    have hD : D.IsOrderedThinSVD M' := Matrix.isOrderedThinSVD_canonicalThinSVD M'
    let k₀ : Fin (min p (Fintype.card ι)) := ⟨0, h0⟩
    let v₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun j ↦ D.U j k₀
    have hv₀_norm : ‖v₀‖ = 1 := by
      have hdot := hD.1.dotProduct_col_U k₀ k₀
      simp only [↓reduceIte] at hdot
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [v₀, dotProduct, sq] using hdot
      nlinarith [norm_nonneg v₀]
    have hs0 : D.s k₀ = Matrix.spectralNorm M := by
      rw [hM_norm, Matrix.spectralNorm_def]
      exact hD.singularValues_zero_eq_l2_opNorm h0
    have heig := hD.1.mul_transpose_mulVec_col_U k₀
    rw [hs0, ← hM_mul] at heig
    refine ⟨v₀, hv₀_norm, fun k ↦ ?_⟩
    have hk := congr_fun heig k
    have hsym : ∀ j : Fin p, (M * Mᵀ) j k = (M * Mᵀ) k j := fun j ↦ by
      simp [Matrix.mul_apply, mul_comm]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct,
      sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum : ∑ x : Fin p, (M * Mᵀ) x k * v₀ x = ((M * Mᵀ) *ᵥ fun i ↦ D.U i k₀) k := by
      simp [Matrix.mulVec, dotProduct, v₀, hsym]
    rw [hsum, hk]
    simp [v₀]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hMM : M * Mᵀ = 0 := by ext j₁ j₂; simp [Matrix.mul_apply]
    have hnorm0 : Matrix.spectralNorm M = 0 := by
      have hsq : Matrix.spectralNorm M ^ 2 = 0 := by
        rw [← Matrix.spectralNorm_mul_transpose_self, hMM, Matrix.spectralNorm_zero]
      exact sq_eq_zero_iff.mp hsq
    let v₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single ⟨0, hp⟩ 1)
    refine ⟨v₀, ?_, fun k ↦ by simp [hMM, hnorm0, dotProduct]⟩
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v₀, Pi.single_apply]
    nlinarith [norm_nonneg v₀]

/-- Whenever `1 ≤ p`, `canonicalLeadingLeftSingularVec M` is a unit leading left singular vector of
`M`. -/
theorem isLeadingLeftSingularVec_canonicalLeadingLeftSingularVec {p : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (hp : 1 ≤ p) (M : Matrix (Fin p) ι ℝ) :
    IsLeadingLeftSingularVec M (canonicalLeadingLeftSingularVec M) := by
  let B : Matrix (Fin p) (Fin p) ℝ := (Matrix.spectralNorm M) ^ 2 • 1 - M * Mᵀ
  have hB_sym : Bᵀ = B := by simp [B]
  obtain ⟨v₀, hv₀_norm, hv₀_B⟩ := exists_unit_vec_in_top_kernel hp M
  let us := buildColSpan B (List.finRange p)
  obtain ⟨hus_orth, hus_ker, hus_span⟩ := buildColSpan_spec B (List.finRange p)
  have hv₀_us : ∀ u ∈ us, u ⬝ᵥ v₀.ofLp = 0 :=
    hus_ker v₀.ofLp fun k _ ↦ hv₀_B k
  have hex_basis : ∃ i ∈ List.finRange p,
      0 < ∑ j : Fin p, (gsProj us (Pi.single i 1) j) ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hw0 : ∀ i : Fin p, gsProj us (Pi.single i 1) = 0 := fun i ↦ by
      ext j
      have hs0 := le_antisymm (hnone i (List.mem_finRange i))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs0
        j (Finset.mem_univ j))
    have hlin : ∀ z : List (Fin p → ℝ), ∀ a b : Fin p → ℝ, ∀ c : ℝ,
        gsSum z (a + b) = gsSum z a + gsSum z b ∧ gsSum z (c • a) = c • gsSum z a := by
      intro z
      induction z with
      | nil => simp [gsSum]
      | cons u rest ih =>
        intro a b c
        obtain ⟨ih1, ih2⟩ := ih a b c
        refine ⟨?_, ?_⟩
        · ext j; simp [gsSum, dotProduct_add, ih1]; ring
        · ext j; simp [gsSum, dotProduct_smul, ih2]; ring
    have hproj_sum : ∀ S : Finset (Fin p),
        gsProj us (∑ i ∈ S, v₀ i • Pi.single i (1 : ℝ)) =
          ∑ i ∈ S, v₀ i • gsProj us (Pi.single i 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : gsSum us 0 = 0 := by simpa using (hlin us 0 0 0).2
        simp [gsProj, h0]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have hadd : ∀ x y : Fin p → ℝ, gsProj us (x + y) = gsProj us x + gsProj us y := fun x y ↦ by
          ext j; simp [gsProj, (hlin us x y 0).1]; ring
        have hsmul : ∀ (c : ℝ) (x : Fin p → ℝ), gsProj us (c • x) = c • gsProj us x := fun c x ↦ by
          ext j; simp [gsProj, (hlin us x 0 c).2]; ring
        rw [hadd, hsmul, ih]
    have hv₀_decomp : (∑ i : Fin p, v₀ i • Pi.single i (1 : ℝ)) = v₀.ofLp := by
      ext j; simp [Pi.single_apply]
    have hv₀_proj : gsProj us v₀.ofLp = v₀.ofLp := by
      simp [gsProj, gsSum_eq_zero_of_forall_ortho us hv₀_us]
    have hv₀_zero : v₀ = 0 := by
      ext j
      have h := hproj_sum Finset.univ
      rw [hv₀_decomp, hv₀_proj] at h
      have hj := congr_fun h j
      simpa [hw0] using hj
    rw [hv₀_zero, norm_zero] at hv₀_norm
    norm_num at hv₀_norm
  obtain ⟨i₀, hs_pos, hv_eq⟩ := pickKernelVec_spec us (List.finRange p) hex_basis
  let w := gsProj us (Pi.single i₀ 1)
  set s := ∑ l : Fin p, (w l) ^ 2
  let v := canonicalLeadingLeftSingularVec M
  have hv_val : ∀ j : Fin p, v j = w j / √s := fun j ↦ congr_fun hv_eq j
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin p, ‖v j‖ ^ 2 = s / (√s * √s) := by
        calc ∑ j : Fin p, ‖v j‖ ^ 2
            = ∑ j : Fin p, (w j) ^ 2 / (√s * √s) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Real.norm_eq_abs, sq_abs, hv_val]; ring
          _ = s / (√s * √s) := by rw [← Finset.sum_div]
      rw [hsum, Real.mul_self_sqrt hs_pos.le, div_self hs_pos.ne']
    nlinarith [norm_nonneg v]
  have hv_us : ∀ u ∈ us, u ⬝ᵥ v.ofLp = 0 := fun u hu ↦ by
    have h0 := dotProduct_gsProj_eq_zero hus_orth hu (Pi.single i₀ 1)
    calc u ⬝ᵥ v.ofLp = (u ⬝ᵥ w) / √s := by
          dsimp [dotProduct]; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hv_val]; ring
      _ = 0 := by rw [h0, zero_div]
  have hv_B : ∀ k : Fin p, (fun j ↦ B j k) ⬝ᵥ v.ofLp = 0 :=
    fun k ↦ hus_span v.ofLp hv_us k (List.mem_finRange k)
  refine ⟨hv_norm, ?_⟩
  have hnorm_sq : ‖Mᵀ.toEuclideanLin v‖ ^ 2 = (Matrix.spectralNorm M) ^ 2 := by
    have hinner : ⟪v, (M * Mᵀ).toEuclideanLin v⟫_ℝ = ‖Mᵀ.toEuclideanLin v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.inner_apply, Real.norm_eq_abs, sq_abs]
      change ∑ x : Fin p, (∑ y : Fin p, (∑ l : ι, M x l * M y l) * v y) * v x =
        ∑ l : ι, (∑ x : Fin p, M x l * v x) ^ 2
      have h1 : ∀ x : Fin p,
          (∑ y : Fin p, (∑ l : ι, M x l * M y l) * v y) * v x =
            ∑ l : ι, M x l * v x * (∑ y : Fin p, M y l * v y) := fun x ↦ by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [sq, Finset.sum_mul]
    rw [← hinner]
    have hMv : (M * Mᵀ).toEuclideanLin v = (Matrix.spectralNorm M) ^ 2 • v := by
      ext k
      have hk := hv_B k
      have hsym_k : (fun j ↦ B j k) = fun j ↦ B k j := funext fun j ↦ by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hB_sym k) j
      rw [hsym_k] at hk
      simp only [B, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, mul_zero,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
      have hMM : ((M * Mᵀ).toEuclideanLin v) k = ∑ x : Fin p, (M * Mᵀ) k x * v x := rfl
      simp only [PiLp.smul_apply, smul_eq_mul, hMM]
      linarith
    rw [hMv, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  nlinarith [norm_nonneg (Mᵀ.toEuclideanLin v), Matrix.spectralNorm_nonneg M]

/-- `canonicalLeadingLeftSingularVec` is Borel-measurable. -/
theorem measurable_canonicalLeadingLeftSingularVec (p : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    Measurable (canonicalLeadingLeftSingularVec (p := p) (ι := ι)) := by
  let Dom := Matrix (Fin p) ι ℝ
  let Lmap : Dom →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by
        ext x j; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      map_smul' := fun c M ↦ by
        ext x j; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] }
  have hspec_cont : Continuous (Matrix.spectralNorm (m := Fin p) (n := ι)) := by
    have heq : (Matrix.spectralNorm (m := Fin p) (n := ι)) = fun M ↦ ‖Lmap M‖ :=
      funext Matrix.spectralNorm_def
    rw [heq]
    exact continuous_norm.comp Lmap.continuous_of_finiteDimensional
  have hB : Measurable (fun M : Dom ↦
      ((Matrix.spectralNorm M) ^ 2 • (1 : Matrix (Fin p) (Fin p) ℝ) - M * Mᵀ)) := by
    refine Continuous.measurable ?_
    have h1 : Continuous (fun M : Dom ↦ (Matrix.spectralNorm M) ^ 2 •
        (1 : Matrix (Fin p) (Fin p) ℝ)) := (hspec_cont.pow 2).smul continuous_const
    have h2 : Continuous (fun M : Dom ↦ M * Mᵀ) :=
      continuous_id.matrix_mul continuous_id.matrix_transpose
    exact h1.sub h2
  have hgs_meas : ∀ (m : ℕ) (fs : Fin m → Dom → Fin p → ℝ), (∀ r, Measurable (fs r)) →
      ∀ (g : Dom → Fin p → ℝ), Measurable g →
        Measurable (fun x : Dom ↦ gsProj (List.ofFn fun r ↦ fs r x) (g x)) := by
    intro m
    induction m with
    | zero =>
      intro fs _ g hg
      simpa [gsProj, gsSum] using hg
    | succ m ih =>
      intro fs hfs g hg
      have htail : Measurable (fun x : Dom ↦
          gsSum (List.ofFn fun r : Fin m ↦ fs r.succ x) (g x)) := by
        have hsub := ih (fun r ↦ fs r.succ) (fun r ↦ hfs r.succ) g hg
        have heq : (fun x : Dom ↦ gsSum (List.ofFn fun r : Fin m ↦ fs r.succ x) (g x)) =
            fun x ↦ g x - gsProj (List.ofFn fun r : Fin m ↦ fs r.succ x) (g x) := by
          ext x j; simp [gsProj]
        rw [heq, measurable_pi_iff]; intro j
        exact ((measurable_pi_iff.mp hg) j).sub ((measurable_pi_iff.mp hsub) j)
      rw [measurable_pi_iff]; intro j
      simp only [List.ofFn_succ, gsProj, gsSum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        dotProduct, smul_eq_mul]
      have hf0 : ∀ l : Fin p, Measurable (fun x ↦ fs 0 x l) :=
        fun l ↦ (measurable_pi_iff.mp (hfs 0)) l
      have hgl : ∀ l : Fin p, Measurable (fun x ↦ g x l) :=
        fun l ↦ (measurable_pi_iff.mp hg) l
      have htj : Measurable (fun x ↦ gsSum (List.ofFn fun r : Fin m ↦ fs r.succ x) (g x) j) :=
        (measurable_pi_iff.mp htail) j
      fun_prop
  have hpick_meas : ∀ (K : List (Fin p)) (m : ℕ) (fs : Fin m → Dom → Fin p → ℝ),
      (∀ r, Measurable (fs r)) →
      Measurable (fun x : Dom ↦ pickKernelVec (List.ofFn fun r ↦ fs r x) K) := by
    intro K
    induction K with
    | nil => intro _ _ _; exact measurable_const
    | cons i rest ih =>
      intro m fs hfs
      have hw : Measurable (fun x : Dom ↦ gsProj (List.ofFn fun r ↦ fs r x) (Pi.single i 1)) :=
        hgs_meas m fs hfs (fun _ ↦ Pi.single i 1) measurable_const
      have hw_j : ∀ j : Fin p, Measurable (fun x : Dom ↦
          gsProj (List.ofFn fun r ↦ fs r x) (Pi.single i 1) j) :=
        fun j ↦ (measurable_pi_iff.mp hw) j
      have hs_fn : Measurable (fun x : Dom ↦
          ∑ j : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (Pi.single i 1) j) ^ 2) := by fun_prop
      have hset : MeasurableSet {x : Dom |
          0 < ∑ j : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (Pi.single i 1) j) ^ 2} :=
        hs_fn measurableSet_Ioi
      have hbr : Measurable (fun x : Dom ↦ fun j : Fin p ↦
          gsProj (List.ofFn fun r ↦ fs r x) (Pi.single i 1) j /
            √(∑ l : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (Pi.single i 1) l) ^ 2)) := by
        rw [measurable_pi_iff]; intro j; fun_prop
      exact Measurable.ite hset hbr (ih m fs hfs)
  have hspan_cont : ∀ (L : List (Fin p)) (Bfn : Dom → Matrix (Fin p) (Fin p) ℝ),
      Measurable Bfn →
      ∀ (F : List (Fin p → ℝ) → Dom → Fin p → ℝ),
        (∀ (m : ℕ) (fs : Fin m → Dom → Fin p → ℝ), (∀ r, Measurable (fs r)) →
          Measurable (fun x : Dom ↦ F (List.ofFn fun r ↦ fs r x) x)) →
        Measurable (fun x : Dom ↦ F (buildColSpan (Bfn x) L) x) := by
    intro L
    induction L with
    | nil =>
      intro _ _ F hF
      simpa [buildColSpan] using hF 0 Fin.elim0 fun r ↦ Fin.elim0 r
    | cons k rest ih =>
      intro Bfn hBfn F hF
      have hcol : Measurable (fun x : Dom ↦ fun j : Fin p ↦ Bfn x j k) := by
        rw [measurable_pi_iff]; intro j
        exact (measurable_pi_iff.mp ((measurable_pi_iff.mp hBfn) j)) k
      refine ih Bfn hBfn
        (fun us x ↦
          let r := gsProj us (fun j ↦ Bfn x j k)
          let s := ∑ j : Fin p, (r j) ^ 2
          F (if 0 < s then (fun j ↦ r j / √s) :: us else us) x) ?_
      intro m fs hfs
      have hr : Measurable (fun x : Dom ↦
          gsProj (List.ofFn fun r ↦ fs r x) (fun j ↦ Bfn x j k)) :=
        hgs_meas m fs hfs (fun x j ↦ Bfn x j k) hcol
      have hr_j : ∀ j : Fin p, Measurable (fun x : Dom ↦
          gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) j) :=
        fun j ↦ (measurable_pi_iff.mp hr) j
      have hs_fn : Measurable (fun x : Dom ↦
          ∑ j : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) j) ^ 2) := by
        fun_prop
      have hset : MeasurableSet {x : Dom |
          0 < ∑ j : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) j) ^ 2} :=
        hs_fn measurableSet_Ioi
      have hunew : Measurable (fun x : Dom ↦ fun j : Fin p ↦
          gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) j /
            √(∑ l : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) l) ^ 2)) := by
        rw [measurable_pi_iff]; intro j; fun_prop
      let fs' : Fin (m + 1) → Dom → Fin p → ℝ := Fin.cons
        (fun x j ↦ gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) j /
          √(∑ l : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) l) ^ 2)) fs
      have hfs' : ∀ r : Fin (m + 1), Measurable (fs' r) := Fin.cases hunew hfs
      have hpos_br : Measurable (fun x : Dom ↦ F (List.ofFn fun r ↦ fs' r x) x) :=
        hF (m + 1) fs' hfs'
      have hneg_br : Measurable (fun x : Dom ↦ F (List.ofFn fun r ↦ fs r x) x) :=
        hF m fs hfs
      have heq_br : (fun x : Dom ↦
          let r := gsProj (List.ofFn fun r ↦ fs r x) (fun j ↦ Bfn x j k)
          let s := ∑ j : Fin p, (r j) ^ 2
          F (if 0 < s then (fun j ↦ r j / √s) :: List.ofFn (fun r ↦ fs r x)
            else List.ofFn (fun r ↦ fs r x)) x) =
          fun x : Dom ↦
            if 0 < ∑ j : Fin p, (gsProj (List.ofFn fun r ↦ fs r x) (fun j' ↦ Bfn x j' k) j) ^ 2
            then F (List.ofFn fun r ↦ fs' r x) x
            else F (List.ofFn fun r ↦ fs r x) x := by
        ext x
        simp [List.ofFn_succ, fs', apply_ite (fun us ↦ F us x)]
      rw [heq_br]
      exact Measurable.ite hset hpos_br hneg_br
  have hvec : Measurable (fun M : Dom ↦
      pickKernelVec (buildColSpan ((Matrix.spectralNorm M) ^ 2 • 1 - M * Mᵀ) (List.finRange p))
        (List.finRange p)) :=
    hspan_cont (List.finRange p) _ hB (fun us _ ↦ pickKernelVec us (List.finRange p))
      fun m fs hfs ↦ hpick_meas (List.finRange p) m fs hfs
  exact (PiLp.continuous_toLp 2 _).measurable.comp hvec

end Papers.arxiv_2208_06326

end
