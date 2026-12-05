module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guanghua Shi, "Norm Inequalities Related to
Heinz and Logarithmic Means", arXiv:2206.05632 (v1), https://arxiv.org/abs/2206.05632. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.Rpow
public import Papers.arxiv_2206_05632.Means

import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Coordinatewise Bochner Integrals, Spectral Identities, and Perturbation Convergence

Coordinatewise Bochner interval integration, spectral real-power unitary sandwich identities,
and fixed-eigenbasis perturbation convergence lemmas for positive-semidefinite matrices over
`[RCLike 𝕜]`, supporting Guanghua Shi, *"Norm Inequalities Related to Heinz and Logarithmic
Means"* (`arXiv:2206.05632v1`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2206_05632`:

* `posDef_add_smul_one`: strict positive definiteness of `A + ε • 1` for `A.PosSemidef`, `0 < ε`.
* `spectral_sandwich_eq`, `spectral_heinz_add_eq`, `spectral_heinz_sub_eq`: unitary spectral
  Hadamard decompositions of `A ^ u * X * B ^ v` and the Heinz sum and difference.
* `intervalIntegrable_rpow_mul_mul_rpow_apply`, `spectral_genLogMean_integral_eq`: coordinatewise
  interval integrability and spectral Hadamard formula for
  `∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)`.
* `tendsto_unitarilyInvariantSeminorm_of_tendsto_entry`, `tendsto_perturb_sandwich_entry`,
  `tendsto_perturb_integral_entry`: entrywise seminorm and perturbation convergence.

## Source correspondence

* `main.tex` (`arXiv:2206.05632v1`): Section 2 spectral Hadamard
  decompositions, Bochner interval-integral representations for `heinzMean` and `genLogMean`,
  and positive-definite perturbation limits for Sections 1--2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05632

open Filter MeasureTheory Set Matrix
open scoped ComplexOrder Interval Matrix MatrixOrder Matrix.Norms.Elementwise Topology

section

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private def matrixToPiLIE : Matrix m n 𝕜 ≃ₗᵢ[ℝ] (m → n → 𝕜) where
  toFun M i j := M i j
  invFun f := Matrix.of f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

omit [DecidableEq m] [DecidableEq n] in
private lemma intervalIntegral_entry_of_entry {F : ℝ → Matrix m n 𝕜} {a b : ℝ}
    (hF : ∀ i j, IntervalIntegrable (fun v ↦ F v i j) volume a b) (i : m) (j : n) :
    (∫ v in a..b, F v) i j = ∫ v in a..b, F v i j := by
  classical
  let G : ℝ → (m → n → 𝕜) := fun v p q ↦ F v p q
  have hG_sum : G = ∑ p : m, ∑ q : n,
      fun v ↦ F v p q • (fun (r : m) (s : n) ↦ if r = p ∧ s = q then (1 : 𝕜) else 0) := by
    ext v p q
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
    · simp
    · intro q' _ hqq'; simp [hqq'.symm]
    · exact absurd (Finset.mem_univ q)
    · intro p' _ hpp'; exact Finset.sum_eq_zero fun q' _ ↦ by simp [hpp'.symm]
    · exact absurd (Finset.mem_univ p)
  have hG : IntervalIntegrable G volume a b := by
    rw [hG_sum]
    exact IntervalIntegrable.sum Finset.univ fun p _ ↦
      IntervalIntegrable.sum Finset.univ fun q _ ↦ (hF p q).smul_continuousOn continuousOn_const
  exact (congrArg (fun f ↦ f i j) (LinearIsometry.intervalIntegral_comp_comm
    (matrixToPiLIE (𝕜 := 𝕜) (m := m) (n := n)).toLinearIsometry F).symm).trans
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ 𝕜) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → 𝕜) i)).intervalIntegral_comp_comm
        hG).symm

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun v : ℝ ↦ (f v : 𝕜)) volume a b := by
  simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using
    hf.smul_continuousOn (continuousOn_const (c := (1 : 𝕜)))

private lemma intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕜} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun v : ℝ ↦ ∑ i ∈ s, f i v) volume a b := by
  have heq : (fun v : ℝ ↦ ∑ i ∈ s, f i v) = ∑ i ∈ s, f i := by ext v; simp
  rw [heq]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegrable_rpow_mul_rpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ x ^ v * y ^ (1 - v)) volume a b := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    have hnull : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ι a b)) := by
      rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null inter_subset_left (measure_singleton 0)
    filter_upwards [hnull] with v hv
    rw [Real.zero_rpow hv, zero_mul]
  · rcases hy.eq_or_lt with rfl | hy_pos
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      have hnull : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Ι a b)) := by
        rw [compl_mem_ae_iff, Measure.restrict_apply (measurableSet_singleton 1)]
        exact measure_mono_null inter_subset_left (measure_singleton 1)
      filter_upwards [hnull] with v hv
      rw [Real.zero_rpow (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
    · exact ((Real.continuous_const_rpow hx_pos.ne').mul
        ((Real.continuous_const_rpow hy_pos.ne').comp
          (continuous_const.sub continuous_id))).intervalIntegrable a b

private lemma rpow_le_one_add {x v : ℝ} (hx : 0 ≤ x) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    x ^ v ≤ 1 + x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hv0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hv1).trans (by rw [Real.rpow_one]; linarith)

private lemma posSemidef_spectral_eq {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
      diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  have h0 := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h0
  exact h0

private lemma posSemidef_rpow_spectral_eq {A : Matrix m m 𝕜} (hA : A.PosSemidef) (r : ℝ) :
    A ^ r = (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ r : ℝ) : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

private lemma posSemidef_add_smul_one_eq_spectral {A : Matrix m m 𝕜} (hA : A.PosSemidef) (ε : ℝ) :
    A + ε • (1 : Matrix m m 𝕜) =
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i + ε : ℝ) : 𝕜)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  set U : Matrix m m 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  have hU : U ∈ unitaryGroup m 𝕜 := hA.isHermitian.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  calc
    A + ε • (1 : Matrix m m 𝕜)
      = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) * Uᴴ +
          U * (ε • (1 : Matrix m m 𝕜)) * Uᴴ := by
          rw [← posSemidef_spectral_eq hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    _ = U * (diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) +
          ε • (1 : Matrix m m 𝕜)) * Uᴴ := by rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = U * diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i + ε : ℝ) : 𝕜)) * Uᴴ := by
          congr 2; ext i j
          by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_mul]

omit [Fintype m] in
/-- Adding a positive real scalar multiple of the identity to a positive-semidefinite matrix
yields a positive-definite matrix. -/
theorem posDef_add_smul_one {A : Matrix m m 𝕜} (hA : A.PosSemidef) (ε : ℝ) (hε : 0 < ε) :
    (A + ε • (1 : Matrix m m 𝕜)).PosDef :=
  PosDef.posSemidef_add hA (PosDef.one.smul hε)

private lemma posSemidef_add_smul_one_rpow {A : Matrix m m 𝕜} (hA : A.PosSemidef) (ε : ℝ)
    (hε : 0 ≤ ε) (r : ℝ) :
    (A + ε • (1 : Matrix m m 𝕜)) ^ r =
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        diagonal (fun i ↦ (((hA.isHermitian.eigenvalues i + ε) ^ r : ℝ) : 𝕜)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  have hnonneg : ∀ i, 0 ≤ hA.isHermitian.eigenvalues i + ε :=
    fun i ↦ add_nonneg (hA.eigenvalues_nonneg i) hε
  have hD : (diagonal fun i ↦ ((hA.isHermitian.eigenvalues i + ε : ℝ) : 𝕜)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hnonneg i, by simp⟩
  rw [posSemidef_add_smul_one_eq_spectral hA ε,
    hD.rpow_unitary_conj hA.isHermitian.eigenvectorUnitary.2 r, rpow_diagonal_ofReal hnonneg r]

/-- Unitary spectral decomposition of `A ^ u * X * B ^ v` for positive-semidefinite matrices
`A` and `B` as a Hadamard product with eigenvalue powers in the eigenbases of `A` and `B`. -/
theorem spectral_sandwich_eq {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜) (u v : ℝ) :
    A ^ u * X * B ^ v =
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        ((Matrix.of fun i j ↦
          ((hA.isHermitian.eigenvalues i ^ u * hB.isHermitian.eigenvalues j ^ v : ℝ) : 𝕜)) ⊙
          ((hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
            (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜))) *
        (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [posSemidef_rpow_spectral_eq hA u, posSemidef_rpow_spectral_eq hB v]
  set U : Matrix m m 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  set V : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  have hmid :
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ u : ℝ) : 𝕜)) * (Uᴴ * X * V) *
        diagonal (fun j ↦ ((hB.isHermitian.eigenvalues j ^ v : ℝ) : 𝕜)) =
        (Matrix.of fun i j ↦
          ((hA.isHermitian.eigenvalues i ^ u * hB.isHermitian.eigenvalues j ^ v : ℝ) : 𝕜)) ⊙
          (Uᴴ * X * V) := by ext i j; simp [mul_right_comm]
  rw [← hmid]
  simp only [Matrix.mul_assoc]

/-- Unitary spectral decomposition of the Heinz sum
`A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t)`
in terms of `2 * heinzMean t (eigenvalues_A i) (eigenvalues_B j)`. -/
theorem spectral_heinz_add_eq {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜) (t : ℝ) :
    A ^ (1 - t) * X * B ^ t + A ^ t * X * B ^ (1 - t) =
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        ((Matrix.of fun i j ↦
          ((2 * heinzMean t (hA.isHermitian.eigenvalues i)
            (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙
          ((hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
            (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜))) *
        (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [spectral_sandwich_eq hA hB X (1 - t) t, spectral_sandwich_eq hA hB X t (1 - t),
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  simp only [Matrix.add_apply, hadamard_apply, of_apply, heinzMean_def]
  push_cast; ring

/-- Unitary spectral decomposition of the Heinz difference
`A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t)` in the eigenbases of `A` and `B`. -/
theorem spectral_heinz_sub_eq {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜) (t : ℝ) :
    A ^ (1 - t) * X * B ^ t - A ^ t * X * B ^ (1 - t) =
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        ((Matrix.of fun i j ↦
          ((hA.isHermitian.eigenvalues i ^ (1 - t) * hB.isHermitian.eigenvalues j ^ t -
            hA.isHermitian.eigenvalues i ^ t * hB.isHermitian.eigenvalues j ^ (1 - t) : ℝ) : 𝕜)) ⊙
          ((hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
            (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜))) *
        (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [spectral_sandwich_eq hA hB X (1 - t) t, spectral_sandwich_eq hA hB X t (1 - t),
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j
  simp only [Matrix.sub_apply, hadamard_apply, of_apply]
  push_cast; ring

/-- Coordinatewise interval integrability of `v ↦ (A ^ v * X * B ^ (1 - v)) i j` for any
positive-semidefinite matrices `A` and `B`, rectangular matrix `X`, indices `i, j`, and interval
endpoints `a, b`. -/
theorem intervalIntegrable_rpow_mul_mul_rpow_apply {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜) (a b : ℝ) (i : m) (j : n) :
    IntervalIntegrable (fun v : ℝ ↦ (A ^ v * X * B ^ (1 - v)) i j) volume a b := by
  let U : Matrix m m 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  let V : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Y : Matrix m n 𝕜 := Uᴴ * X * V
  let c : m → n → 𝕜 := fun p q ↦ U i p * Y p q * Vᴴ q j
  have heq : (fun v : ℝ ↦ (A ^ v * X * B ^ (1 - v)) i j) =
      fun v : ℝ ↦ ∑ q : n, ∑ p : m,
        c p q * ((hA.isHermitian.eigenvalues p ^ v *
          hB.isHermitian.eigenvalues q ^ (1 - v) : ℝ) : 𝕜) := by
    ext v
    rw [congrArg (fun M ↦ M i j) (spectral_sandwich_eq hA hB X v (1 - v))]
    simp only [Matrix.mul_apply, hadamard_apply, of_apply, Finset.sum_mul, c, U, V, Y]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  rw [heq]
  exact intervalIntegrable_finsetSum Finset.univ fun q _ ↦
    intervalIntegrable_finsetSum Finset.univ fun p _ ↦
      (intervalIntegrable_ofReal
        (intervalIntegrable_rpow_mul_rpow (hA.eigenvalues_nonneg p)
          (hB.eigenvalues_nonneg q) a b)).const_mul (c p q)

/-- Unitary spectral decomposition of the Bochner interval integral
`∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)` for `s ≠ 1 / 2` in terms of
`(1 - 2 * s) * genLogMean s (eigenvalues_A i) (eigenvalues_B j)`. -/
theorem spectral_genLogMean_integral_eq {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜) {s : ℝ} (hs : s ≠ 1 / 2) :
    (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)) =
      (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        ((Matrix.of fun i j ↦
          (((1 - 2 * s) * genLogMean s (hA.isHermitian.eigenvalues i)
            (hB.isHermitian.eigenvalues j) : ℝ) : 𝕜)) ⊙
          ((hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ * X *
            (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜))) *
        (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  let U : Matrix m m 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  let V : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Y : Matrix m n 𝕜 := Uᴴ * X * V
  have hs_ne : 1 - 2 * s ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (by linarith)
  ext i j
  let c : m → n → 𝕜 := fun p q ↦ U i p * Y p q * Vᴴ q j
  have h1 := intervalIntegral_entry_of_entry
    (intervalIntegrable_rpow_mul_mul_rpow_apply hA hB X s (1 - s)) i j
  have hint_pq : ∀ (p : m) (q : n),
      IntervalIntegrable (fun v : ℝ ↦
        c p q *
          ((hA.isHermitian.eigenvalues p ^ v * hB.isHermitian.eigenvalues q ^ (1 - v) : ℝ) : 𝕜))
        volume s (1 - s) := fun p q ↦
    (intervalIntegrable_ofReal
      (intervalIntegrable_rpow_mul_rpow (hA.eigenvalues_nonneg p)
        (hB.eigenvalues_nonneg q) s (1 - s))).const_mul (c p q)
  have heq : (fun v : ℝ ↦ (A ^ v * X * B ^ (1 - v)) i j) =
      fun v : ℝ ↦ ∑ q : n, ∑ p : m,
        c p q * ((hA.isHermitian.eigenvalues p ^ v *
          hB.isHermitian.eigenvalues q ^ (1 - v) : ℝ) : 𝕜) := by
    ext v
    rw [congrArg (fun M ↦ M i j) (spectral_sandwich_eq hA hB X v (1 - v))]
    simp only [Matrix.mul_apply, hadamard_apply, of_apply, Finset.sum_mul, c, U, V, Y]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hint_eval :
      ∫ v in s..(1 - s), (∑ q : n, ∑ p : m,
        c p q *
          ((hA.isHermitian.eigenvalues p ^ v * hB.isHermitian.eigenvalues q ^ (1 - v) : ℝ) : 𝕜)) =
        ∑ q : n, ∑ p : m,
          c p q * (((1 - 2 * s) * genLogMean s (hA.isHermitian.eigenvalues p)
            (hB.isHermitian.eigenvalues q) : ℝ) : 𝕜) := by
    rw [intervalIntegral.integral_finsetSum fun q _ ↦
      intervalIntegrable_finsetSum Finset.univ fun p _ ↦ hint_pq p q]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun p _ ↦ hint_pq p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, RCLike.intervalIntegral_ofReal,
      genLogMean_of_ne_half hs, ← mul_assoc (1 - 2 * s), mul_inv_cancel₀ hs_ne, one_mul]
  rw [h1, congrArg (fun g ↦ ∫ v in s..(1 - s), g v) heq, hint_eval]
  simp only [Matrix.mul_apply, hadamard_apply, of_apply, Finset.sum_mul, c, U, V, Y]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

omit [DecidableEq m] in
/-- Entrywise convergence of a family of matrices `M k` to `M₀` implies convergence of
`N (M k).toEuclideanLin` to `N M₀.toEuclideanLin` for any unitarily invariant seminorm `N`. -/
theorem tendsto_unitarilyInvariantSeminorm_of_tendsto_entry {ι : Type*} {l : Filter ι}
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m))
    {M : ι → Matrix m n 𝕜} {M₀ : Matrix m n 𝕜}
    (h : ∀ i j, Tendsto (fun k ↦ M k i j) l (𝓝 (M₀ i j))) :
    Tendsto (fun k ↦ N (M k).toEuclideanLin) l (𝓝 (N M₀.toEuclideanLin)) := by
  classical
  have hbound : ∀ D : Matrix m n 𝕜,
      N D.toEuclideanLin ≤
        ∑ i : m, ∑ j : n, ‖D i j‖ * N (Matrix.single i j (1 : 𝕜)).toEuclideanLin := fun D ↦ by
    have hD : D.toEuclideanLin =
        ∑ i : m, ∑ j : n, D i j • (Matrix.single i j (1 : 𝕜)).toEuclideanLin := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single D]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsmul : Matrix.single i j (D i j) = D i j • Matrix.single i j (1 : 𝕜) := by
        ext p q; simp [Matrix.single]
      rw [hsmul, map_smul]
    rw [hD]
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [map_smul_eq_mul]
  have hzero : Tendsto (fun k ↦ ∑ i : m, ∑ j : n,
      ‖M k i j - M₀ i j‖ * N (Matrix.single i j (1 : 𝕜)).toEuclideanLin) l (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : m, ∑ _j : n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (h i j)).mul_const
      (N (Matrix.single i j (1 : 𝕜)).toEuclideanLin)
  have hdiff : Tendsto (fun k ↦ |N (M k).toEuclideanLin - N M₀.toEuclideanLin|) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun k ↦ (abs_sub_map_le_sub N (M k).toEuclideanLin M₀.toEuclideanLin).trans
        (by rw [← map_sub]; exact hbound (M k - M₀)))
      hzero
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)

private lemma tendsto_inv_add_one_nat :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma tendsto_perturb_rpow_entry {A : Matrix m m 𝕜} (hA : A.PosSemidef) {r : ℝ}
    (hr : 0 ≤ r) (i j : m) :
    Tendsto (fun k : ℕ ↦ ((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ r) i j)
      atTop (𝓝 ((A ^ r) i j)) := by
  have heq : (fun k : ℕ ↦ ((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ r) i j) =
      fun k : ℕ ↦
        ((hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
          diagonal (fun p ↦ (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ r : ℝ) : 𝕜)) *
          (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)ᴴ) i j := by
    ext k
    exact congrArg (fun M ↦ M i j)
      (posSemidef_add_smul_one_rpow hA ((k : ℝ) + 1)⁻¹ (by positivity) r)
  have htarget := congrArg (fun M ↦ M i j) (posSemidef_rpow_spectral_eq hA r)
  rw [heq, htarget]
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero]
  refine tendsto_finsetSum Finset.univ fun q _ ↦ ?_
  refine Tendsto.mul ?_ tendsto_const_nhds
  refine tendsto_finsetSum Finset.univ fun p _ ↦ ?_
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    exact Tendsto.const_mul _ (RCLike.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hr).continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add tendsto_inv_add_one_nat)))
  · simp only [hpq, ↓reduceIte]
    exact tendsto_const_nhds

/-- Entrywise convergence of the perturbed real-power sandwich
`(A + ((k : ℝ) + 1)⁻¹ • 1) ^ u * X * (B + ((k : ℝ) + 1)⁻¹ • 1) ^ v` to `A ^ u * X * B ^ v`
as `k → ∞` for `0 ≤ u` and `0 ≤ v`. -/
theorem tendsto_perturb_sandwich_entry {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (i : m) (j : n) :
    Tendsto (fun k : ℕ ↦
      (((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ u) * X *
        ((B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)) ^ v)) i j)
      atTop (𝓝 ((A ^ u * X * B ^ v) i j)) := by
  simp only [Matrix.mul_apply]
  refine tendsto_finsetSum Finset.univ fun q _ ↦ ?_
  refine Tendsto.mul ?_ (tendsto_perturb_rpow_entry hB hv q j)
  exact tendsto_finsetSum Finset.univ fun p _ ↦
    (tendsto_perturb_rpow_entry hA hu i p).mul_const (X p q)

/-- Entrywise convergence of the perturbed Bochner interval integral
`∫ v in s..(1 - s), (A + ((k : ℝ) + 1)⁻¹ • 1) ^ v * X * (B + ((k : ℝ) + 1)⁻¹ • 1) ^ (1 - v)`
to `∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)` as `k → ∞` for `0 ≤ s < 1 / 2`. -/
theorem tendsto_perturb_integral_entry {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m n 𝕜)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) (i : m) (j : n) :
    Tendsto (fun k : ℕ ↦
      (∫ v in s..(1 - s),
        ((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ v) * X *
          ((B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)) ^ (1 - v))) i j)
      atTop (𝓝 ((∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)) i j)) := by
  have hs_ne : s ≠ 1 / 2 := hs1.ne
  let U : Matrix m m 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix m m 𝕜)
  let V : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let Y : Matrix m n 𝕜 := Uᴴ * X * V
  have hscalar : ∀ (p : m) (q : n),
      Tendsto (fun k : ℕ ↦
        ∫ v in s..(1 - s),
          (hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
            (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v))
        atTop
        (𝓝 (∫ v in s..(1 - s),
          hA.isHermitian.eigenvalues p ^ v * hB.isHermitian.eigenvalues q ^ (1 - v))) := by
    intro p q
    let bound : ℝ → ℝ :=
      fun _ ↦ (1 + hA.isHermitian.eigenvalues p + 1) * (1 + hB.isHermitian.eigenvalues q + 1)
    have hlt : s ≤ 1 - s := by linarith
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun v hv ↦ ?_)
    · have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have ha_pos : 0 < hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹ :=
        add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg p) hk_pos
      have hb_pos : 0 < hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹ :=
        add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg q) hk_pos
      exact ((Real.continuous_const_rpow ha_pos.ne').mul
        ((Real.continuous_const_rpow hb_pos.ne').comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun v hv ↦ ?_
      rw [uIoc_of_le hlt] at hv
      have hv0 : 0 ≤ v := hs0.trans hv.1.le
      have hv1 : v ≤ 1 := hv.2.trans (by linarith)
      have h1v0 : 0 ≤ 1 - v := sub_nonneg.mpr hv1
      have h1v1 : 1 - v ≤ 1 := by linarith
      have hk_nonneg : (0 : ℝ) ≤ k := k.cast_nonneg
      have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have ha0 : 0 ≤ hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹ :=
        add_nonneg (hA.eigenvalues_nonneg p) (by positivity)
      have hb0 : 0 ≤ hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹ :=
        add_nonneg (hB.eigenvalues_nonneg q) (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ha0 v) (Real.rpow_nonneg hb0 (1 - v)))]
      exact mul_le_mul
        ((rpow_le_one_add ha0 hv0 hv1).trans (by linarith))
        ((rpow_le_one_add hb0 h1v0 h1v1).trans (by linarith))
        (Real.rpow_nonneg hb0 (1 - v))
        (by linarith [hA.eigenvalues_nonneg p])
    · rw [uIoc_of_le hlt] at hv
      have hv0 : 0 ≤ v := hs0.trans hv.1.le
      have hv1 : v ≤ 1 := hv.2.trans (by linarith)
      have h1v0 : 0 ≤ 1 - v := sub_nonneg.mpr hv1
      exact (((Real.continuous_rpow_const hv0).continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add tendsto_inv_add_one_nat)).mul
        ((Real.continuous_rpow_const h1v0).continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add tendsto_inv_add_one_nat)))
  let c : m → n → 𝕜 := fun p q ↦ U i p * Y p q * Vᴴ q j
  have hstep : ∀ k : ℕ,
      (∫ v in s..(1 - s),
        ((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ v) * X *
          ((B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)) ^ (1 - v))) i j =
        ∑ q : n, ∑ p : m,
          c p q *
            (((∫ v in s..(1 - s),
              (hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
                (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v)) : ℝ) : 𝕜) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hAk := (posDef_add_smul_one hA ((k : ℝ) + 1)⁻¹ hk_pos).posSemidef
    have hBk := (posDef_add_smul_one hB ((k : ℝ) + 1)⁻¹ hk_pos).posSemidef
    have h1 := intervalIntegral_entry_of_entry
      (intervalIntegrable_rpow_mul_mul_rpow_apply hAk hBk X s (1 - s)) i j
    have hint_pq : ∀ (p : m) (q : n),
        IntervalIntegrable (fun v : ℝ ↦
          c p q *
            (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
              (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v) : ℝ) : 𝕜))
          volume s (1 - s) := fun p q ↦
      (intervalIntegrable_ofReal
        (intervalIntegrable_rpow_mul_rpow
          (add_nonneg (hA.eigenvalues_nonneg p) hk_pos.le)
          (add_nonneg (hB.eigenvalues_nonneg q) hk_pos.le) s (1 - s))).const_mul (c p q)
    have heq_v : (fun v : ℝ ↦
        (((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ v) * X *
          ((B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)) ^ (1 - v))) i j) =
        fun v : ℝ ↦ ∑ q : n, ∑ p : m,
          c p q *
            (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
              (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v) : ℝ) : 𝕜) := by
      ext v
      have hmat :
          ((A + ((k : ℝ) + 1)⁻¹ • (1 : Matrix m m 𝕜)) ^ v) * X *
            ((B + ((k : ℝ) + 1)⁻¹ • (1 : Matrix n n 𝕜)) ^ (1 - v)) =
          U * ((Matrix.of fun p q ↦
            (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
              (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v) : ℝ) : 𝕜)) ⊙ Y) * Vᴴ := by
        rw [posSemidef_add_smul_one_rpow hA ((k : ℝ) + 1)⁻¹ hk_pos.le v,
          posSemidef_add_smul_one_rpow hB ((k : ℝ) + 1)⁻¹ hk_pos.le (1 - v)]
        have hmid :
            Matrix.diagonal
                (fun p ↦ (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v : ℝ) : 𝕜)) *
              (Uᴴ * X * V) *
              Matrix.diagonal (fun q ↦
                (((hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v) : ℝ) : 𝕜)) =
              (Matrix.of fun p q ↦
                (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
                  (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v) : ℝ) : 𝕜)) ⊙ Y := by
          ext p q; simp [Y, mul_right_comm]
        change U * Matrix.diagonal _ * Uᴴ * X * (V * Matrix.diagonal _ * Vᴴ) = _
        rw [← hmid]
        simp only [Matrix.mul_assoc]
      rw [congrArg (fun M ↦ M i j) hmat]
      simp only [Matrix.mul_apply, hadamard_apply, of_apply, Finset.sum_mul, c, U, V, Y]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    have hint_eval :
        ∫ v in s..(1 - s), (∑ q : n, ∑ p : m,
          c p q *
            (((hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
              (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v) : ℝ) : 𝕜)) =
          ∑ q : n, ∑ p : m,
            c p q *
              (((∫ v in s..(1 - s),
                (hA.isHermitian.eigenvalues p + ((k : ℝ) + 1)⁻¹) ^ v *
                  (hB.isHermitian.eigenvalues q + ((k : ℝ) + 1)⁻¹) ^ (1 - v)) : ℝ) : 𝕜) := by
      rw [intervalIntegral.integral_finsetSum fun q _ ↦
        intervalIntegrable_finsetSum Finset.univ fun p _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun p _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, RCLike.intervalIntegral_ofReal]
    exact h1.trans ((congrArg (fun g ↦ ∫ v in s..(1 - s), g v) heq_v).trans hint_eval)
  have htarget :
      (∫ v in s..(1 - s), A ^ v * X * B ^ (1 - v)) i j =
        ∑ q : n, ∑ p : m,
          c p q * (((∫ v in s..(1 - s),
            hA.isHermitian.eigenvalues p ^ v *
              hB.isHermitian.eigenvalues q ^ (1 - v)) : ℝ) : 𝕜) := by
    have hs_inv : 1 - 2 * s ≠ 0 := sub_ne_zero.mpr fun h ↦ hs_ne (by linarith)
    rw [congrArg (fun M ↦ M i j) (spectral_genLogMean_integral_eq hA hB X hs_ne)]
    simp only [Matrix.mul_apply, hadamard_apply, of_apply, Finset.sum_mul, c, U, V, Y]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [genLogMean_of_ne_half hs_ne, ← mul_assoc (1 - 2 * s), mul_inv_cancel₀ hs_inv, one_mul]
    ring
  simp_rw [hstep, htarget]
  refine tendsto_finsetSum Finset.univ fun q _ ↦
    tendsto_finsetSum Finset.univ fun p _ ↦ ?_
  exact (RCLike.continuous_ofReal.continuousAt.tendsto.comp (hscalar p q)).const_mul (c p q)

end

end Papers.arxiv_2206_05632
