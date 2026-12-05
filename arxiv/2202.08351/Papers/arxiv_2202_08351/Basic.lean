module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiu-Yen Kao, Braxton Osting, Jackson C.
   Turner, "Flat tori with large Laplacian eigenvalues in dimensions up to eight",
   arXiv:2202.08351 (v1), https://arxiv.org/abs/2202.08351, DOI:
   https://doi.org/10.1137/22m1478823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.LatticeFlatTorus.Weyl
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCompactness
public import Papers.arxiv_2202_08351.CandidateLatticeData

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Int.GCD

/-!
# Basic Definitions, Attainment, Minkowski Bounds, Berger's Theorem, and Lagacé's Lower Bound

Volume-normalized Laplacian eigenvalues $\Lambda_{k,d}(B) = \lambda_k(T_B) \cdot
\mathrm{vol}(T_B)^{2/d}$ on $d$-dimensional flat tori $T_B = \mathbb{R}^d / B\mathbb{Z}^d$,
scale and isometry invariance, Weyl's asymptotic law, Minkowski's upper bounds, attainment of
$\Lambda^\star_{k,d}$ via Mahler compactness, exact low-dimensional results ($d = 1$, the
Kao–Lai–Osting family $B_{k,2}$, and Berger's global optimality for $k = 1, d = 2$), and
Lagacé's diagonal test lattice lower bound.

## Main declarations

- **Volume-normalized eigenvalues**: `Papers.arxiv_2202_08351.volumeNormEigenvalue`,
  `volumeNormEigenvalue_def`, `volumeNormEigenvalue_of_det_ne_zero`,
  `volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det`, `volumeNormEigenvalue_zero`,
  `volumeNormEigenvalue_nonneg`, `volumeNormEigenvalue_pos`,
  `volumeNormEigenvalue_two_mul_add_one`, `volumeNormEigenvalue_smul`,
  `volumeNormEigenvalue_eq_of_riemannianIsometry`,
  `volumeNormEigenvalue_orthogonal_mul_unimodular`, `tendsto_volumeNormEigenvalue_div_weyl`.
- **Optimization problem, Minkowski bounds, and attainment**: `optVolumeNormEigenvalue`,
  `optVolumeNormEigenvalue_def`, `volumeNormEigenvalue_one_le_minkowski`,
  `volumeNormEigenvalue_le_minkowski`, `bddAbove_volumeNormEigenvalue`,
  `volumeNormEigenvalue_le_opt`, `optVolumeNormEigenvalue_one_le`, `optVolumeNormEigenvalue_le`,
  `exists_volumeNormEigenvalue_eq_opt`, `exists_isMax_volumeNormEigenvalue`.
- **Low-dimensional exact results**: `volumeNormEigenvalue_dim_one`,
  `optVolumeNormEigenvalue_dim_one`, `kaoLaiOstingBasis`, `kaoLaiOstingBasis_def`,
  `kaoLaiOstingBasis_det`, `kaoLaiOstingBasis_det_ne_zero`,
  `dualGram_kaoLaiOstingBasis_eq_smul_candGram`, `volumeNormEigenvalue_kaoLaiOstingBasis`,
  `ncard_laplaceEigenvalue_kaoLaiOstingBasis`, `volumeNormEigenvalue_one_two_le`,
  `optVolumeNormEigenvalue_one_two`.
- **Lagacé's test lattice and Weyl comparison**: `lagaceBasis`, `lagaceBasis_def`,
  `lagaceBasis_det`, `lagaceBasis_det_ne_zero`, `laplaceEigenvalue_lagaceBasis`,
  `volumeNormEigenvalue_lagaceBasis`, `optVolumeNormEigenvalue_ge_lagace`,
  `lagace_exceeds_weyl_iff`, `lagace_gt_weyl_iff`, `two_lt_volume_real_euclideanUnitBall`,
  `volume_real_euclideanUnitBall_eleven_lt_two`.

## Source correspondence

- `main.tex`: all declarations
  above, proved under standard Lean axioms.

## Formalization Notes

- **Lagacé–Weyl inequality sign (`main.tex`, Section 1)**: comparing
  $2^{2 - 2/d} = 4 \cdot 2^{-2/d}$ against $g_d = 4 \omega_d^{-2/d}$ yields
  $2^{2 - 2/d} \ge g_d \iff \omega_d \ge 2$ (strictly for $2 \le d \le 10$, while
  $\omega_{11} < 2$), whereas the source writes the reversed inequality $\omega_d \le 2$.
  `lagace_exceeds_weyl_iff`, `lagace_gt_weyl_iff`, `two_lt_volume_real_euclideanUnitBall`, and
  `volume_real_euclideanUnitBall_eleven_lt_two` establish the exact relation.
-/

public section

open Filter Matrix MeasureTheory Topology UnitAddTorus
open scoped Real

namespace Papers.arxiv_2202_08351

section VolumeNormEigenvalue

/-- Volume-normalized $k$-th Laplacian eigenvalue
$\Lambda_{k,d}(B) = \lambda_k(T_B) \cdot \mathrm{vol}(T_B)^{2/d}$ of the flat torus
$T_B = \mathbb{R}^d / B\mathbb{Z}^d$ (set to `0` when `B.det = 0`). -/
noncomputable def volumeNormEigenvalue (k : ℕ) {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hB : B.det ≠ 0 then
    TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
      (TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB)) ^ ((2 : ℝ) / d)
  else 0

/-- Definitional unfolding of `volumeNormEigenvalue`. -/
theorem volumeNormEigenvalue_def (k : ℕ) {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    volumeNormEigenvalue k B =
      if hB : B.det ≠ 0 then
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
          (TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB)) ^ ((2 : ℝ) / d)
      else 0 := by rfl

/-- Evaluation of `volumeNormEigenvalue` on invertible matrices. -/
theorem volumeNormEigenvalue_of_det_ne_zero (k : ℕ) {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.det ≠ 0) :
    volumeNormEigenvalue k B =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
        (TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB)) ^ ((2 : ℝ) / d) := by
  simp [volumeNormEigenvalue_def, hB]

/-- Determinant form `Λ_{k,d}(B) = λ_k(T_B) * |det B|^(2/d)` for invertible `B`. -/
theorem volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det (k : ℕ) {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue k B =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
        |B.det| ^ ((2 : ℝ) / d) := by
  rw [volumeNormEigenvalue_of_det_ne_zero k hB, riemannianTotalVolume_latticeFlatTorus hB]

/-- The zeroth volume-normalized eigenvalue vanishes when `1 ≤ d`. -/
@[simp]
theorem volumeNormEigenvalue_zero {d : ℕ} (hd : 1 ≤ d) (B : Matrix (Fin d) (Fin d) ℝ) :
    volumeNormEigenvalue 0 B = 0 := by
  by_cases hB : B.det ≠ 0
  · rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det 0 hB]
    have hle : TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 0 ≤ 0 := by
      have h0 := laplaceEigenvalue_latticeTorus_le_of_finset hB (k := 0) (E := {0})
        (by simp) (Finset.singleton_nonempty 0)
      simpa [latticeFreq_zero] using h0
    have hge : 0 ≤ TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) 0 := by
      obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
      rw [laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ 0]
      exact latticeFreq_nonneg B (σ 0)
    rw [le_antisymm hle hge, zero_mul]
  · simp [volumeNormEigenvalue_def, hB]

/-- Volume-normalized eigenvalues are nonnegative when `1 ≤ d`. -/
theorem volumeNormEigenvalue_nonneg {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ volumeNormEigenvalue k B := by
  by_cases hB : B.det ≠ 0
  · rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hB]
    obtain ⟨σ, hσ⟩ := exists_bijection_latticeFreq_monotone hd hB
    rw [laplaceEigenvalue_latticeTorus_eq_of_bijection hB σ hσ k]
    exact mul_nonneg (latticeFreq_nonneg B (σ k)) (Real.rpow_nonneg (abs_nonneg B.det) _)
  · simp [volumeNormEigenvalue_def, hB]

/-- Volume-normalized eigenvalues are strictly positive for `1 ≤ d`, `1 ≤ k`, and `B.det ≠ 0`. -/
theorem volumeNormEigenvalue_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) : 0 < volumeNormEigenvalue k B := by
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hB]
  have hlam : 0 < TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k :=
    (laplaceEigenvalue_latticeTorus_one_pos hd hB).trans_le
      (monotone_laplaceEigenvalue_latticeTorus hd hB hk)
  exact mul_pos hlam (Real.rpow_pos_of_pos (abs_pos.mpr hB) _)

/-- Paired degeneracy of nonzero volume-normalized eigenvalues: `Λ_{2m+1}(B) = Λ_{2m+2}(B)`. -/
theorem volumeNormEigenvalue_two_mul_add_one {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    volumeNormEigenvalue (2 * m + 1) B = volumeNormEigenvalue (2 * m + 2) B := by
  by_cases hB : B.det ≠ 0
  · rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det (2 * m + 1) hB,
      volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det (2 * m + 2) hB,
      laplaceEigenvalue_latticeTorus_two_mul_add_one hd hB m]
  · simp [volumeNormEigenvalue_def, hB]

/-- Scale invariance of volume-normalized eigenvalues: `Λ_{k,d}(α B) = Λ_{k,d}(B)` for `α ≠ 0`. -/
theorem volumeNormEigenvalue_smul {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {α : ℝ} (hα : α ≠ 0)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    volumeNormEigenvalue k (α • B) = volumeNormEigenvalue k B := by
  by_cases hB : B.det ≠ 0
  · have hαB : (α • B).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero d hα) hB
    rw [volumeNormEigenvalue_of_det_ne_zero k hαB, volumeNormEigenvalue_of_det_ne_zero k hB]
    exact laplaceEigenvalue_mul_totalVolume_rpow_smul hd hB hα hαB k
  · have hαB : (α • B).det = 0 := by
      rw [Matrix.det_smul, Fintype.card_fin, not_ne_iff.mp hB, mul_zero]
    simp [volumeNormEigenvalue_def, hB, hαB]

/-- Riemannian isometry invariance of volume-normalized eigenvalues. -/
theorem volumeNormEigenvalue_eq_of_riemannianIsometry {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    {hA : A.det ≠ 0} {hB : B.det ≠ 0}
    (Φ : TauCeti.RiemannianIsometry (TorusModel d) (TorusModel d)
      (LatticeFlatTorus hA) (LatticeFlatTorus hB)) (k : ℕ) :
    volumeNormEigenvalue k A = volumeNormEigenvalue k B := by
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hA,
    volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hB,
    laplaceEigenvalue_eq_of_riemannianIsometry_latticeTorus Φ k,
    abs_det_eq_of_riemannianIsometry_latticeTorus Φ]

/-- Invariance of `volumeNormEigenvalue` under the double-coset action of
`O(d, ℝ) × GL(d, ℤ)`: `Λ_{k,d}(Q B U) = Λ_{k,d}(B)`. -/
theorem volumeNormEigenvalue_orthogonal_mul_unimodular {d : ℕ} (k : ℕ)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (B : Matrix (Fin d) (Fin d) ℝ) (U : GL (Fin d) ℤ) :
    volumeNormEigenvalue k
        ((Q : Matrix (Fin d) (Fin d) ℝ) * B * (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast) =
      volumeNormEigenvalue k B := by
  have hQdet : |(Q : Matrix (Fin d) (Fin d) ℝ).det| = 1 := by
    have hmul := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp Q.2)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hmul
    nlinarith [sq_abs (Q : Matrix (Fin d) (Fin d) ℝ).det,
      abs_nonneg (Q : Matrix (Fin d) (Fin d) ℝ).det]
  have hQne : (Q : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := by
    intro h; rw [h, abs_zero] at hQdet; norm_num at hQdet
  have hUabs : |((U : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).det| = 1 := by
    simpa using Matrix.abs_det_mul_unimodular (1 : Matrix (Fin d) (Fin d) ℝ) U
  have hUne : ((U : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    intro h; rw [h, abs_zero] at hUabs; norm_num at hUabs
  by_cases hB : B.det ≠ 0
  · have hA : ((Q : Matrix (Fin d) (Fin d) ℝ) * B *
        (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hQne hB) hUne
    obtain ⟨Φ⟩ := (nonempty_riemannianIsometry_latticeTorus_iff hA hB).mpr ⟨Q, U, rfl⟩
    exact volumeNormEigenvalue_eq_of_riemannianIsometry Φ k
  · have hA : ((Q : Matrix (Fin d) (Fin d) ℝ) * B *
        (U : Matrix (Fin d) (Fin d) ℤ).map Int.cast).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, not_ne_iff.mp hB, mul_zero, zero_mul]
    simp [volumeNormEigenvalue_def, hB, hA]

private lemma weylConst_eq_weylConstant {d : ℕ} (hd : 1 ≤ d) :
    weylConst d = weylConstant d := by
  rw [weylConst_eq_gamma hd, weylConstant_eq_gamma hd]

/-- Weyl's asymptotic law for volume-normalized eigenvalues:
`Λ_{k,d}(B) / (g_d π² k^(2/d)) → 1` as `k → ∞`. -/
theorem tendsto_volumeNormEigenvalue_div_weyl {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    Tendsto
      (fun k : ℕ ↦ volumeNormEigenvalue k B / (weylConst d * Real.pi ^ 2 * (k : ℝ) ^ ((2 : ℝ) / d)))
      atTop (nhds 1) := by
  have hlim := tendsto_laplaceEigenvalue_latticeTorus_div_rpow_volume hd hB
  have hc_pos : 0 < weylConstant d * Real.pi ^ 2 :=
    mul_pos (weylConstant_pos d) (sq_pos_of_pos Real.pi_pos)
  have hdiv : Tendsto (fun k : ℕ ↦
      (TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
        (TauCeti.riemannianTotalVolume (TorusModel d) (LatticeFlatTorus hB)) ^ ((2 : ℝ) / d) /
          (k : ℝ) ^ ((2 : ℝ) / d)) / (weylConstant d * Real.pi ^ 2))
      atTop (nhds ((weylConstant d * Real.pi ^ 2) / (weylConstant d * Real.pi ^ 2))) :=
    hlim.div_const _
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr fun k ↦ ?_
  rw [volumeNormEigenvalue_of_det_ne_zero k hB, weylConst_eq_weylConstant hd]; ring

end VolumeNormEigenvalue

section OptimizationAndAttainment

/-- Optimal volume-normalized $k$-th Laplacian eigenvalue over $d$-dimensional flat tori. -/
noncomputable def optVolumeNormEigenvalue (k d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧ r = volumeNormEigenvalue k B}

/-- Definitional unfolding of `optVolumeNormEigenvalue`. -/
theorem optVolumeNormEigenvalue_def (k d : ℕ) :
    optVolumeNormEigenvalue k d =
      sSup {r : ℝ | ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧ r = volumeNormEigenvalue k B} := by
  rfl

private lemma latticeFreq_smul_int {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (j : ℤ)
    (z : Fin d → ℤ) :
    latticeFreq B (j • z) = (j : ℝ) ^ 2 * latticeFreq B z := by
  rw [latticeFreq_def, latticeFreq_def]
  have hvec : (fun i : Fin d ↦ ((j • z) i : ℝ)) = (j : ℝ) • (fun i : Fin d ↦ (z i : ℝ)) := by
    ext i; simp [Pi.smul_apply, smul_eq_mul]
  rw [hvec, Matrix.mulVec_smul]
  have hlp : WithLp.toLp 2 ((j : ℝ) • (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))) =
      (j : ℝ) • WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ)) := rfl
  rw [hlp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma laplaceEigenvalue_le_pi_sq_kappa_sq_mul_norm_sq {d k : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {z : Fin d → ℤ} (hz : z ≠ 0) :
    TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k ≤
      Real.pi ^ 2 * (kappa k : ℝ) ^ 2 *
        ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))‖ ^ 2 := by
  set m : ℕ := (k + 1) / 2
  have hκ : (kappa k : ℝ) = 2 * (m : ℝ) := by
    rw [kappa_def]; push_cast; rfl
  have hinj : Function.Injective (fun j : ℤ ↦ j • z) := by
    intro j₁ j₂ h
    have hi : ∃ i, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    obtain ⟨i, hi⟩ := hi
    have h' := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at h'
    exact mul_right_cancel₀ hi h'
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hIcard : I.card = 2 * m + 1 := by
    simp only [I, Int.card_Icc]; omega
  let E₀ : Finset (Fin d → ℤ) := I.image (fun j : ℤ ↦ j • z)
  have hE₀card : k + 1 ≤ E₀.card := by
    rw [Finset.card_image_of_injective I hinj, hIcard]; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hE₀card
  have hEn : E.Nonempty := Finset.card_pos.mp (by omega)
  refine (laplaceEigenvalue_latticeTorus_le_of_finset hB hEcard hEn).trans ?_
  refine Finset.sup'_le hEn _ fun n hn ↦ ?_
  obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp (hEsub hn)
  have hj_le : |(j : ℝ)| ≤ (m : ℝ) := by
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hjI
    rw [abs_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hjsq : (j : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    nlinarith [sq_abs (j : ℝ), abs_nonneg (j : ℝ)]
  rw [latticeFreq_smul_int, latticeFreq_def, hκ]
  have hnn : 0 ≤ 4 * Real.pi ^ 2 * ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))‖ ^ 2 := by positivity
  calc (j : ℝ) ^ 2 * (4 * Real.pi ^ 2 * ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))‖ ^ 2)
      ≤ (m : ℝ) ^ 2 * (4 * Real.pi ^ 2 * ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hjsq hnn
    _ = Real.pi ^ 2 * (2 * (m : ℝ)) ^ 2 * ‖WithLp.toLp 2 (B⁻¹ᵀ *ᵥ fun i ↦ (z i : ℝ))‖ ^ 2 := by
        ring

/-- Minkowski upper bound for all `1 ≤ d` and `1 ≤ k`:
`Λ_{k,d}(B) ≤ d π² κ(k)²`. -/
theorem volumeNormEigenvalue_le_minkowski {d k : ℕ} (hd : 1 ≤ d) (_hk : 1 ≤ k)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue k B ≤ (d : ℝ) * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hBi_det : B⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hB
  obtain ⟨v, hvL, hv0, hvnorm⟩ :=
    Matrix.exists_nonzero_mem_euclideanColLattice_norm_le_sqrt_mul_abs_det hd_pos hBi_det
  obtain ⟨z, hz_eq⟩ := (Matrix.mem_euclideanColLattice_iff B⁻¹ᵀ v).mp hvL
  have hz0 : z ≠ 0 := by
    rintro rfl; apply hv0; rw [← hz_eq]; ext i; simp [Matrix.mulVec, dotProduct]
  have hlam := laplaceEigenvalue_le_pi_sq_kappa_sq_mul_norm_sq (k := k) hB hz0
  rw [hz_eq] at hlam
  have hBi_abs : |B⁻¹ᵀ.det| = |B.det|⁻¹ := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_inv]
  rw [hBi_abs] at hvnorm
  have hvsq : ‖v‖ ^ 2 ≤ (d : ℝ) * |B.det| ^ (-(2 : ℝ) / d) := by
    have h1 : ‖v‖ ^ 2 ≤ (Real.sqrt d * |B.det|⁻¹ ^ ((1 : ℝ) / d)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg v) hvnorm 2
    have h2 : (Real.sqrt d * |B.det|⁻¹ ^ ((1 : ℝ) / d)) ^ 2 =
        (d : ℝ) * |B.det| ^ (-(2 : ℝ) / d) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), Real.inv_rpow (abs_nonneg B.det),
        ← Real.rpow_neg (abs_nonneg B.det), ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul (abs_nonneg B.det)]
      congr 2; ring
    exact h1.trans_eq h2
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hB]
  have habs_pos : 0 < |B.det| := abs_pos.mpr hB
  have hrpow_cancel : |B.det| ^ (-(2 : ℝ) / d) * |B.det| ^ ((2 : ℝ) / d) = 1 := by
    rw [← Real.rpow_add habs_pos, show -(2 : ℝ) / d + (2 : ℝ) / d = 0 by ring, Real.rpow_zero]
  calc TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus hB) k *
        |B.det| ^ ((2 : ℝ) / d)
      ≤ (Real.pi ^ 2 * (kappa k : ℝ) ^ 2 * ‖v‖ ^ 2) * |B.det| ^ ((2 : ℝ) / d) :=
        mul_le_mul_of_nonneg_right hlam (Real.rpow_nonneg habs_pos.le _)
    _ ≤ (Real.pi ^ 2 * (kappa k : ℝ) ^ 2 * ((d : ℝ) * |B.det| ^ (-(2 : ℝ) / d))) *
          |B.det| ^ ((2 : ℝ) / d) := by
        gcongr
    _ = (d : ℝ) * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 *
          (|B.det| ^ (-(2 : ℝ) / d) * |B.det| ^ ((2 : ℝ) / d)) := by ring
    _ = (d : ℝ) * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by rw [hrpow_cancel, mul_one]

/-- Minkowski upper bound for the principal volume-normalized eigenvalue:
`Λ_{1,d}(B) ≤ 4 π² d`. -/
theorem volumeNormEigenvalue_one_le_minkowski {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue 1 B ≤ 4 * Real.pi ^ 2 * (d : ℝ) := by
  have h := volumeNormEigenvalue_le_minkowski hd (le_refl 1) hB
  rw [kappa_one] at h; norm_num at h; linarith

/-- The set of volume-normalized eigenvalues over `GL(d, ℝ)` is bounded above for `1 ≤ d`. -/
theorem bddAbove_volumeNormEigenvalue (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    BddAbove
      {r : ℝ | ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧ r = volumeNormEigenvalue k B} := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, ?_⟩
    rintro r ⟨B, _, rfl⟩
    rw [volumeNormEigenvalue_zero hd B]
  · refine ⟨(d : ℝ) * Real.pi ^ 2 * (kappa k : ℝ) ^ 2, ?_⟩
    rintro r ⟨B, hB, rfl⟩
    exact volumeNormEigenvalue_le_minkowski hd (Nat.one_le_iff_ne_zero.mpr hk) hB

/-- Every invertible lattice basis satisfies `Λ_{k,d}(B) ≤ Λ⋆_{k,d}` for `1 ≤ d`. -/
theorem volumeNormEigenvalue_le_opt (k : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue k B ≤ optVolumeNormEigenvalue k d :=
  le_csSup (bddAbove_volumeNormEigenvalue k hd) ⟨B, hB, rfl⟩

/-- Minkowski upper bound on the optimal value `Λ⋆_{k,d} ≤ d π² κ(k)²`. -/
theorem optVolumeNormEigenvalue_le {k d : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    optVolumeNormEigenvalue k d ≤ (d : ℝ) * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
  refine csSup_le ⟨volumeNormEigenvalue k (1 : Matrix (Fin d) (Fin d) ℝ), 1, by simp, rfl⟩ ?_
  rintro r ⟨B, hB, rfl⟩
  exact volumeNormEigenvalue_le_minkowski hd hk hB

/-- Minkowski upper bound on the optimal principal value `Λ⋆_{1,d} ≤ 4 π² d`. -/
theorem optVolumeNormEigenvalue_one_le {d : ℕ} (hd : 1 ≤ d) :
    optVolumeNormEigenvalue 1 d ≤ 4 * Real.pi ^ 2 * (d : ℝ) := by
  have h := optVolumeNormEigenvalue_le hd (le_refl 1)
  rw [kappa_one] at h; norm_num at h; linarith

/-- Existence of a lattice basis attaining the optimal volume-normalized eigenvalue
`Λ⋆_{k,d}` for all `1 ≤ k` and `1 ≤ d`, proved via Mahler compactness. -/
theorem exists_volumeNormEigenvalue_eq_opt {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧
      volumeNormEigenvalue k B = optVolumeNormEigenvalue k d := by
  let S : Set ℝ :=
    {r : ℝ | ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧ r = volumeNormEigenvalue k B}
  have hS_ne : S.Nonempty :=
    ⟨volumeNormEigenvalue k (1 : Matrix (Fin d) (Fin d) ℝ), 1, by simp, rfl⟩
  have hS_bdd : BddAbove S := bddAbove_volumeNormEigenvalue k hd
  set M : ℝ := optVolumeNormEigenvalue k d
  have hM_pos : 0 < M :=
    (volumeNormEigenvalue_pos hd hk (B := (1 : Matrix (Fin d) (Fin d) ℝ)) (by simp)).trans_le
      (volumeNormEigenvalue_le_opt k hd (by simp))
  have hex : ∀ n : ℕ, ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧
      max (M / 2) (M - 1 / ((n : ℝ) + 1)) < volumeNormEigenvalue k B := fun n ↦ by
    have hlt : max (M / 2) (M - 1 / ((n : ℝ) + 1)) < M :=
      max_lt (by linarith) (by have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                               linarith)
    obtain ⟨r, ⟨B, hB, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨B, hB, hr⟩
  choose B₀ hB₀_det hB₀_gt using hex
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℕ → ℝ := fun n ↦ |(B₀ n).det| ^ (-(1 : ℝ) / d)
  let B : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n ↦ c n • B₀ n
  have hc_pos : ∀ n, 0 < c n := fun n ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hB₀_det n)) _
  have hB_abs_det : ∀ n, |(B n).det| = 1 := fun n ↦ by
    simp only [B, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (hc_pos n), c]
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (abs_nonneg (B₀ n).det),
      show (-(1 : ℝ) / d) * (d : ℝ) = -1 by field_simp [hd_ne], Real.rpow_neg_one,
      inv_mul_cancel₀ (abs_pos.mpr (hB₀_det n)).ne']
  have hB_det : ∀ n, (B n).det ≠ 0 := fun n h ↦ by
    have := hB_abs_det n; rw [h, abs_zero] at this; norm_num at this
  have hB_val : ∀ n, volumeNormEigenvalue k (B n) = volumeNormEigenvalue k (B₀ n) := fun n ↦
    volumeNormEigenvalue_smul hd k (hc_pos n).ne' (B₀ n)
  let δ : ℝ := Real.sqrt (M / 2) / (Real.pi * (kappa k : ℝ))
  have hκ_pos : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos_of_pos hk)
  have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr (by linarith)) (mul_pos Real.pi_pos hκ_pos)
  have hshort : ∀ n, ∀ z : Fin d → ℤ, z ≠ 0 →
      δ ≤ ‖WithLp.toLp 2 ((B n)⁻¹ᵀ *ᵥ fun j ↦ (z j : ℝ))‖ := by
    intro n z hz
    have hlam_ge : M / 2 ≤
        TauCeti.Manifold.laplaceEigenvalue (TorusModel d) (LatticeFlatTorus (hB_det n)) k := by
      have h1 : M / 2 < volumeNormEigenvalue k (B n) := by
        rw [hB_val n]; exact (le_max_left _ _).trans_lt (hB₀_gt n)
      rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k (hB_det n), hB_abs_det n,
        Real.one_rpow, mul_one] at h1
      exact h1.le
    have hle := hlam_ge.trans
      (laplaceEigenvalue_le_pi_sq_kappa_sq_mul_norm_sq (k := k) (hB_det n) hz)
    have hsq : δ ^ 2 ≤ ‖WithLp.toLp 2 ((B n)⁻¹ᵀ *ᵥ fun j ↦ (z j : ℝ))‖ ^ 2 := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt (by linarith), mul_pow, div_le_iff₀ (by positivity)]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ((B n)⁻¹ᵀ *ᵥ fun j ↦ (z j : ℝ))), hδ_pos]
  obtain ⟨U, φ, Bstar, hφ, _, _, hBstar_det, hlim⟩ :=
    Matrix.mahler_compactness_dual (by omega) 1 1 δ one_pos hδ_pos B
      (fun n ↦ by rw [hB_abs_det n]) (fun n ↦ by rw [hB_abs_det n]) hshort
  let C : ℕ → Matrix (Fin d) (Fin d) ℝ := fun m ↦
    B (φ m) * (U (φ m) : Matrix (Fin d) (Fin d) ℤ).map Int.cast
  have hC_det : ∀ m, (C m).det ≠ 0 := fun m ↦ by
    have habs : |(C m).det| = |(B (φ m)).det| := Matrix.abs_det_mul_unimodular (B (φ m)) (U (φ m))
    intro h; rw [h, abs_zero, hB_abs_det] at habs; norm_num at habs
  have hC_val : ∀ m, volumeNormEigenvalue k (C m) = volumeNormEigenvalue k (B₀ (φ m)) := fun m ↦ by
    have h1 := volumeNormEigenvalue_orthogonal_mul_unimodular k 1 (B (φ m)) (U (φ m))
    simp only [OneMemClass.coe_one, Matrix.one_mul] at h1
    exact h1.trans (hB_val (φ m))
  have hlim_M : Tendsto (fun m ↦ volumeNormEigenvalue k (C m)) atTop (nhds M) := by
    have hlow : Tendsto (fun m : ℕ ↦ M - 1 / ((φ m : ℝ) + 1)) atTop (nhds M) := by
      have hφ_top : Tendsto (fun m : ℕ ↦ (φ m : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun m : ℕ ↦ 1 / ((φ m : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hφ_top
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun m ↦ ?_) (fun m ↦ ?_)
    · rw [hC_val m]; exact ((le_max_right _ _).trans_lt (hB₀_gt (φ m))).le
    · rw [hC_val m]; exact volumeNormEigenvalue_le_opt k hd (hB₀_det (φ m))
  refine ⟨Bstar, hBstar_det, ?_⟩
  have hlim_val : Tendsto (fun m ↦ volumeNormEigenvalue k (C m)) atTop
      (nhds (volumeNormEigenvalue k Bstar)) := by
    have h1 := tendsto_laplaceEigenvalue_latticeTorus hC_det hBstar_det hlim k
    have hdet_c : Tendsto (fun m ↦ |(C m).det|) atTop (nhds |Bstar.det|) :=
      (continuous_abs.continuousAt.comp (continuous_id.matrix_det.continuousAt)).tendsto.comp hlim
    have hdet : Tendsto (fun m ↦ |(C m).det| ^ ((2 : ℝ) / d)) atTop
        (nhds (|Bstar.det| ^ ((2 : ℝ) / d))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (abs_pos.mpr hBstar_det).ne')).tendsto.comp hdet_c
    rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hBstar_det]
    exact (h1.mul hdet).congr fun m ↦
      (volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k (hC_det m)).symm
  exact tendsto_nhds_unique hlim_val hlim_M

/-- Global maximizer existence for the volume-normalized eigenvalue optimization problem
over `GL(d, ℝ)` for all `1 ≤ k` and `1 ≤ d`. -/
theorem exists_isMax_volumeNormEigenvalue {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, B.det ≠ 0 ∧
      ∀ A : Matrix (Fin d) (Fin d) ℝ, A.det ≠ 0 →
        volumeNormEigenvalue k A ≤ volumeNormEigenvalue k B := by
  obtain ⟨B, hB, hopt⟩ := exists_volumeNormEigenvalue_eq_opt hk hd
  exact ⟨B, hB, fun A hA ↦ hopt ▸ volumeNormEigenvalue_le_opt k hd hA⟩

end OptimizationAndAttainment

section LowDimensions

private lemma disjoint_of_lt_of_eq {α : Type*} {f : α → ℝ} {μ : ℝ} {S_lt S_eq : Finset α}
    (hlt : ∀ n ∈ S_lt, f n < μ) (heq : ∀ n ∈ S_eq, f n = μ) : Disjoint S_lt S_eq :=
  Finset.disjoint_left.mpr fun n h1 h2 ↦ (hlt n h1).ne (heq n h2)

/-- Exact formula in dimension `d = 1`: `Λ_{k,1}(B) = π² κ(k)²` for all `1 ≤ k` and `B.det ≠ 0`. -/
theorem volumeNormEigenvalue_dim_one {k : ℕ} (hk : 1 ≤ k)
    {B : Matrix (Fin 1) (Fin 1) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue k B = Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
  have hB00 : B 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hB
  have hB_eq : B = (B 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hB_eq, volumeNormEigenvalue_smul (le_refl 1) k hB00,
    volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k (by simp)]
  simp only [Matrix.det_one, abs_one, Real.one_rpow, mul_one]
  set m : ℕ := (k + 1) / 2
  have hm : 1 ≤ m := by omega
  have hκ : (kappa k : ℝ) = 2 * (m : ℝ) := by rw [kappa_def]; push_cast; rfl
  let emb : ℤ → (Fin 1 → ℤ) := fun j _ ↦ j
  have hemb_inj : Function.Injective emb := fun a b h ↦ congrFun h 0
  let S_lt : Finset (Fin 1 → ℤ) := (Finset.Ioo (-(m : ℤ)) (m : ℤ)).image emb
  let S_eq : Finset (Fin 1 → ℤ) := {emb (m : ℤ), emb (-(m : ℤ))}
  have hfreq_one : ∀ n : Fin 1 → ℤ,
      latticeFreq (1 : Matrix (Fin 1) (Fin 1) ℝ) n = 4 * Real.pi ^ 2 * (n 0 : ℝ) ^ 2 := by
    intro n
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h1, latticeFreq_diagonal (fun _ ↦ one_ne_zero)]; simp
  have hlt : ∀ n ∈ S_lt, latticeFreq (1 : Matrix (Fin 1) (Fin 1) ℝ) n <
      Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hj
    have hj_lt : (j : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
      have habs : |(j : ℝ)| < (m : ℝ) := abs_lt.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      nlinarith [sq_abs (j : ℝ), abs_nonneg (j : ℝ)]
    rw [hfreq_one, hκ]; simp only [emb]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  have heq : ∀ n ∈ S_eq, latticeFreq (1 : Matrix (Fin 1) (Fin 1) ℝ) n =
      Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
    intro n hn
    simp only [S_eq, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> rw [hfreq_one, hκ] <;> simp [emb] <;> ring
  have hgt : ∀ n, n ∉ S_lt → n ∉ S_eq →
      Real.pi ^ 2 * (kappa k : ℝ) ^ 2 < latticeFreq (1 : Matrix (Fin 1) (Fin 1) ℝ) n := by
    intro n hn_lt hn_eq
    have hne_emb : ∀ j : ℤ, emb j = n ↔ j = n 0 := fun j ↦
      ⟨fun h ↦ by simpa [emb] using congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
    have hnot_oo : ¬ (-(m : ℤ) < n 0 ∧ n 0 < (m : ℤ)) := fun h ↦
      hn_lt (Finset.mem_image.mpr ⟨n 0, Finset.mem_Ioo.mpr h, (hne_emb (n 0)).mpr rfl⟩)
    have hne_pos : n 0 ≠ (m : ℤ) := fun h ↦
      hn_eq (by simp [S_eq, (hne_emb _).mpr h.symm])
    have hne_neg : n 0 ≠ -(m : ℤ) := fun h ↦
      hn_eq (by simp [S_eq, (hne_emb _).mpr h.symm])
    have hgt_abs : (m : ℝ) < |(n 0 : ℝ)| := by
      have : (m : ℤ) < n 0 ∨ n 0 < -(m : ℤ) := by omega
      rcases this with h | h
      · exact lt_of_lt_of_le (by exact_mod_cast h) (le_abs_self _)
      · exact lt_of_lt_of_le (by exact_mod_cast (show (m : ℤ) < -(n 0) by omega)) (neg_le_abs _)
    have hsq : (m : ℝ) ^ 2 < (n 0 : ℝ) ^ 2 := by
      nlinarith [sq_abs (n 0 : ℝ), abs_nonneg (n 0 : ℝ), Nat.cast_nonneg (α := ℝ) m]
    rw [hfreq_one, hκ]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  have hS_lt_card : S_lt.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Int.card_Ioo]; omega
  have hS_eq_card : S_eq.card = 2 := by
    rw [Finset.card_pair]
    intro h; have h0 := congrFun h 0; simp [emb] at h0; omega
  exact laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition (le_refl 1) (by simp)
    (disjoint_of_lt_of_eq hlt heq) hlt heq hgt (by omega) (by omega)

/-- Exact optimal eigenvalue in dimension `d = 1`: `Λ⋆_{k,1} = π² κ(k)²`. -/
theorem optVolumeNormEigenvalue_dim_one {k : ℕ} (hk : 1 ≤ k) :
    optVolumeNormEigenvalue k 1 = Real.pi ^ 2 * (kappa k : ℝ) ^ 2 := by
  have hset : {r : ℝ | ∃ B : Matrix (Fin 1) (Fin 1) ℝ, B.det ≠ 0 ∧ r = volumeNormEigenvalue k B} =
      {Real.pi ^ 2 * (kappa k : ℝ) ^ 2} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨1, by simp, h.trans (volumeNormEigenvalue_dim_one hk (by simp)).symm⟩⟩
    rintro ⟨B, hB, rfl⟩
    exact volumeNormEigenvalue_dim_one hk hB
  rw [optVolumeNormEigenvalue_def, hset, csSup_singleton]

/-- Kao–Lai–Osting two-dimensional lattice basis
$B_{k,2} = \frac{1}{2} \begin{pmatrix} 2 & 1 \\ 0 & \sqrt{\kappa(k)^2 - 1} \end{pmatrix}$. -/
noncomputable def kaoLaiOstingBasis (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of ![![2, 1], ![0, Real.sqrt ((kappa k : ℝ) ^ 2 - 1)]]

/-- Definitional unfolding of `kaoLaiOstingBasis`. -/
theorem kaoLaiOstingBasis_def (k : ℕ) :
    kaoLaiOstingBasis k =
      (1 / 2 : ℝ) • Matrix.of ![![2, 1], ![0, Real.sqrt ((kappa k : ℝ) ^ 2 - 1)]] := by rfl

/-- Determinant of the Kao–Lai–Osting basis: `det B_{k,2} = √(κ(k)² - 1) / 2`. -/
theorem kaoLaiOstingBasis_det (k : ℕ) :
    (kaoLaiOstingBasis k).det = Real.sqrt ((kappa k : ℝ) ^ 2 - 1) / 2 := by
  rw [kaoLaiOstingBasis_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp; ring

/-- The Kao–Lai–Osting basis is invertible for every `1 ≤ k`. -/
theorem kaoLaiOstingBasis_det_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    (kaoLaiOstingBasis k).det ≠ 0 := by
  rw [kaoLaiOstingBasis_det]
  have hK : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hs : 0 < Real.sqrt ((kappa k : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  positivity

/-- The dual Gram matrix of `kaoLaiOstingBasis k` is proportional to the two-dimensional
candidate Gram matrix `candGram k 2`. -/
theorem dualGram_kaoLaiOstingBasis_eq_smul_candGram {k : ℕ} (hk : 1 ≤ k) :
    dualGram (kaoLaiOstingBasis k) = (2 * ((kappa k : ℝ) ^ 2 - 1))⁻¹ • candGram k 2 := by
  have hK : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hs_pos : 0 < (kappa k : ℝ) ^ 2 - 1 := by linarith
  set s : ℝ := Real.sqrt ((kappa k : ℝ) ^ 2 - 1)
  have hs_sq : s ^ 2 = (kappa k : ℝ) ^ 2 - 1 := Real.sq_sqrt hs_pos.le
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hBinv : (kaoLaiOstingBasis k)⁻¹ = Matrix.of ![![1, -1 / s], ![0, 2 / s]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kaoLaiOstingBasis_def, Matrix.mul_apply, Fin.sum_univ_two, s] <;>
      field_simp [hs_ne]; ring
  rw [dualGram_def, hBinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, calG_apply, calGInt_apply]
  · field_simp [hs_ne, hs_pos.ne']; nlinarith [hs_sq]
  · field_simp [hs_ne, hs_pos.ne']; nlinarith [hs_sq]
  · field_simp [hs_ne, hs_pos.ne']; nlinarith [hs_sq]
  · field_simp [hs_ne, hs_pos.ne']; nlinarith [hs_sq]

private lemma latticeFreq_kaoLaiOstingBasis {k : ℕ} (hk : 1 ≤ k) (n : Fin 2 → ℤ) :
    latticeFreq (kaoLaiOstingBasis k) n =
      4 * Real.pi ^ 2 / ((kappa k : ℝ) ^ 2 - 1) *
        (((kappa k : ℝ) ^ 2 - 1) * (n 0 : ℝ) ^ 2 + ((n 0 : ℝ) - 2 * (n 1 : ℝ)) ^ 2) := by
  have hK : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hs_pos : 0 < (kappa k : ℝ) ^ 2 - 1 := by linarith
  rw [latticeFreq_eq_dotProduct, dualGram_kaoLaiOstingBasis_eq_smul_candGram hk]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  field_simp [hs_pos.ne']; ring

private lemma kaoLaiOsting_sublevel_partition {k : ℕ} (hk : 1 ≤ k) :
    let m : ℕ := (k + 1) / 2
    let S_lt : Finset (Fin 2 → ℤ) := (Finset.Ioo (-(m : ℤ)) (m : ℤ)).image (fun j ↦ ![0, j])
    let S_eq : Finset (Fin 2 → ℤ) :=
      {![0, (m : ℤ)], ![0, -(m : ℤ)], ![1, 0], ![1, 1], ![-1, 0], ![-1, -1]}
    let μ : ℝ := 4 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 / ((kappa k : ℝ) ^ 2 - 1)
    Disjoint S_lt S_eq ∧ S_lt.card = 2 * m - 1 ∧ S_eq.card = 6 ∧
      (∀ n ∈ S_lt, latticeFreq (kaoLaiOstingBasis k) n < μ) ∧
      (∀ n ∈ S_eq, latticeFreq (kaoLaiOstingBasis k) n = μ) ∧
      (∀ n, n ∉ S_lt → n ∉ S_eq → μ < latticeFreq (kaoLaiOstingBasis k) n) := by
  intro m S_lt S_eq μ
  have hm : 1 ≤ m := by omega
  have hκ : (kappa k : ℝ) = 2 * (m : ℝ) := by rw [kappa_def]; push_cast; rfl
  have hK : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hs_pos : 0 < (kappa k : ℝ) ^ 2 - 1 := by linarith
  have hpref_pos : 0 < 4 * Real.pi ^ 2 / ((kappa k : ℝ) ^ 2 - 1) := by
    have := Real.pi_pos; positivity
  have hμ_eq : μ = 4 * Real.pi ^ 2 / ((kappa k : ℝ) ^ 2 - 1) * (kappa k : ℝ) ^ 2 := by
    dsimp only [μ]; ring
  have hinj : Function.Injective (fun j : ℤ ↦ (![0, j] : Fin 2 → ℤ)) := fun a b h ↦ by
    simpa using congrFun h 1
  have hlt_card : S_lt.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Int.card_Ioo]; omega
  have heq_card : S_eq.card = 6 := by
    have hne : ∀ a b : Fin 2 → ℤ, (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → a ≠ b := fun a b h heq ↦ by
      rcases h with h | h <;> exact h (congrFun heq _)
    have hm_ne : (m : ℤ) ≠ -(m : ℤ) := by omega
    simp only [S_eq]
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat' constructor
      all_goals apply hne; simp [hm_ne]
  have hlt : ∀ n ∈ S_lt, latticeFreq (kaoLaiOstingBasis k) n < μ := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hj
    have hj_sq : (j : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
      have habs : |(j : ℝ)| < (m : ℝ) := abs_lt.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      nlinarith [sq_abs (j : ℝ), abs_nonneg (j : ℝ)]
    rw [latticeFreq_kaoLaiOstingBasis hk, hμ_eq]
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero]
    rw [hκ]; nlinarith
  have heq : ∀ n ∈ S_eq, latticeFreq (kaoLaiOstingBasis k) n = μ := by
    intro n hn
    simp only [S_eq, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [latticeFreq_kaoLaiOstingBasis hk, hμ_eq]
        congr 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one,
          Int.cast_neg, Int.cast_natCast, hκ]
        ring
  have hgt : ∀ n, n ∉ S_lt → n ∉ S_eq → μ < latticeFreq (kaoLaiOstingBasis k) n := by
    intro n hn_lt hn_eq
    rw [latticeFreq_kaoLaiOstingBasis hk, hμ_eq]
    refine mul_lt_mul_of_pos_left ?_ hpref_pos
    have hn_vec : n = ![n 0, n 1] := by ext i; fin_cases i <;> rfl
    by_cases h0 : n 0 = 0
    · have hnot_oo : ¬ (-(m : ℤ) < n 1 ∧ n 1 < (m : ℤ)) := fun h ↦ by
        apply hn_lt; rw [hn_vec, h0]
        exact Finset.mem_image.mpr ⟨n 1, Finset.mem_Ioo.mpr h, rfl⟩
      have hne_p : n 1 ≠ (m : ℤ) := fun h ↦ by
        apply hn_eq; rw [hn_vec, h0, h]; simp [S_eq]
      have hne_m : n 1 ≠ -(m : ℤ) := fun h ↦ by
        apply hn_eq; rw [hn_vec, h0, h]; simp [S_eq]
      have habs : (m : ℝ) < |(n 1 : ℝ)| := by
        have : (m : ℤ) < n 1 ∨ n 1 < -(m : ℤ) := by omega
        rcases this with h | h
        · exact lt_of_lt_of_le (by exact_mod_cast h) (le_abs_self _)
        · exact lt_of_lt_of_le (by exact_mod_cast (show (m : ℤ) < -(n 1) by omega)) (neg_le_abs _)
      have hsq : (m : ℝ) ^ 2 < (n 1 : ℝ) ^ 2 := by
        nlinarith [sq_abs (n 1 : ℝ), abs_nonneg (n 1 : ℝ), Nat.cast_nonneg (α := ℝ) m]
      rw [h0, Int.cast_zero, hκ]; nlinarith
    · by_cases h1 : n 0 = 1
      · have hne0 : n 1 ≠ 0 := fun h ↦ by apply hn_eq; rw [hn_vec, h1, h]; simp [S_eq]
        have hne1 : n 1 ≠ 1 := fun h ↦ by apply hn_eq; rw [hn_vec, h1, h]; simp [S_eq]
        rw [h1, Int.cast_one]
        rcases (by omega : 3 ≤ 1 - 2 * n 1 ∨ 1 - 2 * n 1 ≤ -3) with h | h
        · have hR : (3 : ℝ) ≤ 1 - 2 * (n 1 : ℝ) := by exact_mod_cast h
          nlinarith
        · have hR : 1 - 2 * (n 1 : ℝ) ≤ -3 := by exact_mod_cast h
          nlinarith
      · by_cases hm1 : n 0 = -1
        · have hne0 : n 1 ≠ 0 := fun h ↦ by apply hn_eq; rw [hn_vec, hm1, h]; simp [S_eq]
          have hnem1 : n 1 ≠ -1 := fun h ↦ by apply hn_eq; rw [hn_vec, hm1, h]; simp [S_eq]
          rw [hm1, Int.cast_neg, Int.cast_one]
          rcases (by omega : 3 ≤ -1 - 2 * n 1 ∨ -1 - 2 * n 1 ≤ -3) with h | h
          · have hR : (3 : ℝ) ≤ -1 - 2 * (n 1 : ℝ) := by exact_mod_cast h
            nlinarith
          · have hR : -1 - 2 * (n 1 : ℝ) ≤ -3 := by exact_mod_cast h
            nlinarith
        · have hsq : (4 : ℝ) ≤ (n 0 : ℝ) ^ 2 := by
            rcases (by omega : 2 ≤ n 0 ∨ n 0 ≤ -2) with h | h
            · have hR : (2 : ℝ) ≤ (n 0 : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n 0 : ℝ) ≤ -2 := by exact_mod_cast h
              nlinarith
          nlinarith [sq_nonneg ((n 0 : ℝ) - 2 * (n 1 : ℝ))]
  exact ⟨disjoint_of_lt_of_eq hlt heq, hlt_card, heq_card, hlt, heq, hgt⟩

/-- Exact volume-normalized eigenvalue of the Kao–Lai–Osting torus:
`Λ_{k,2}(B_{k,2}) = 2 π² κ(k)² / √(κ(k)² - 1)`. -/
theorem volumeNormEigenvalue_kaoLaiOstingBasis {k : ℕ} (hk : 1 ≤ k) :
    volumeNormEigenvalue k (kaoLaiOstingBasis k) =
      2 * Real.pi ^ 2 * (kappa k : ℝ) ^ 2 / Real.sqrt ((kappa k : ℝ) ^ 2 - 1) := by
  have hdet_ne := kaoLaiOstingBasis_det_ne_zero hk
  have hK : (4 : ℝ) ≤ (kappa k : ℝ) ^ 2 := by exact_mod_cast kappa_sq_ge_four_of_pos hk
  have hs_pos : 0 < (kappa k : ℝ) ^ 2 - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((kappa k : ℝ) ^ 2 - 1) := Real.sqrt_pos.mpr hs_pos
  obtain ⟨hdisj, hlt_card, heq_card, hlt, heq, hgt⟩ := kaoLaiOsting_sublevel_partition hk
  have hlam := laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition (k := k) (by decide : 1 ≤ 2)
    hdet_ne hdisj hlt heq hgt (by omega) (by omega)
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hdet_ne, hlam,
    kaoLaiOstingBasis_det, abs_of_pos (by positivity),
    show (2 : ℝ) / (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hsq : Real.sqrt ((kappa k : ℝ) ^ 2 - 1) ^ 2 = (kappa k : ℝ) ^ 2 - 1 :=
    Real.sq_sqrt hs_pos.le
  field_simp [hsqrt_pos.ne', hs_pos.ne']
  nlinarith [hsq]

/-- The $k$-th Laplacian eigenvalue of the Kao–Lai–Osting torus has multiplicity `6`. -/
theorem ncard_laplaceEigenvalue_kaoLaiOstingBasis {k : ℕ} (hk : 1 ≤ k) :
    {j : ℕ | TauCeti.Manifold.laplaceEigenvalue (TorusModel 2)
        (LatticeFlatTorus (kaoLaiOstingBasis_det_ne_zero hk)) j =
      TauCeti.Manifold.laplaceEigenvalue (TorusModel 2)
        (LatticeFlatTorus (kaoLaiOstingBasis_det_ne_zero hk)) k}.ncard = 6 := by
  have hdet_ne := kaoLaiOstingBasis_det_ne_zero hk
  obtain ⟨hdisj, hlt_card, heq_card, hlt, heq, hgt⟩ := kaoLaiOsting_sublevel_partition hk
  have hlam := laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition (k := k) (by decide : 1 ≤ 2)
    hdet_ne hdisj hlt heq hgt (by omega) (by omega)
  rw [hlam]
  exact (ncard_laplaceEigenvalue_eq_of_sublevel_partition (by decide : 1 ≤ 2) hdet_ne
    hlt heq hgt).trans heq_card

/-- Berger's theorem (1973): every two-dimensional flat torus satisfies
`Λ_{1,2}(B) ≤ 8 π² / √3`. -/
theorem volumeNormEigenvalue_one_two_le {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det ≠ 0) :
    volumeNormEigenvalue 1 B ≤ 8 * Real.pi ^ 2 / Real.sqrt 3 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := dualGram B
  have hG_symm : G.IsSymm := isSymm_dualGram B
  let q : (Fin 2 → ℝ) → ℝ := fun v ↦ v ⬝ᵥ (G *ᵥ v)
  have hq_nonneg : ∀ v, 0 ≤ q v := fun v ↦ by
    dsimp only [q, G]; rw [dotProduct_dualGram_mulVec]; positivity
  obtain ⟨v₁, hv₁_ne, hv₁_eq⟩ :=
    exists_ne_zero_latticeFreq_eq_laplaceEigenvalue_one (by decide : 1 ≤ 2) hB
  have hmin : ∀ w : Fin 2 → ℤ, w ≠ 0 →
      q (fun i ↦ (v₁ i : ℝ)) ≤ q (fun i ↦ (w i : ℝ)) := by
    intro w hw
    have h1 : latticeFreq B v₁ ≤ latticeFreq B w :=
      hv₁_eq ▸ laplaceEigenvalue_latticeTorus_one_le hB hw
    rw [latticeFreq_eq_dotProduct, latticeFreq_eq_dotProduct] at h1
    have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
    exact le_of_mul_le_mul_left h1 h4pi
  have hq₁_pos : 0 < q (fun i ↦ (v₁ i : ℝ)) := by
    have h1 := latticeFreq_pos hB hv₁_ne
    rw [latticeFreq_eq_dotProduct] at h1
    have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
    exact pos_of_mul_pos_right h1 h4pi.le
  -- `v₁` is primitive because dividing by `g = gcd(v₁ 0, v₁ 1)` would shrink `q` by `g²`.
  have hgcd : Int.gcd (v₁ 0) (v₁ 1) = 1 := by
    set g : ℕ := Int.gcd (v₁ 0) (v₁ 1)
    have hg_pos : 0 < g := by
      rw [Nat.pos_iff_ne_zero]
      intro hg0
      have ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.mp hg0
      exact hv₁_ne (funext fun i ↦ by fin_cases i <;> assumption)
    by_contra hg_ne
    have hg_ge : 2 ≤ g := by omega
    let w : Fin 2 → ℤ := fun i ↦ v₁ i / (g : ℤ)
    have h0_dvd : (g : ℤ) ∣ v₁ 0 := Int.gcd_dvd_left (v₁ 0) (v₁ 1)
    have h1_dvd : (g : ℤ) ∣ v₁ 1 := Int.gcd_dvd_right (v₁ 0) (v₁ 1)
    have hv₁_eq_gw : (fun i ↦ (v₁ i : ℝ)) = (g : ℝ) • (fun i ↦ (w i : ℝ)) := by
      ext i; fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul, w]
        exact_mod_cast (Int.mul_ediv_cancel' h0_dvd).symm
      · simp only [Pi.smul_apply, smul_eq_mul, w]
        exact_mod_cast (Int.mul_ediv_cancel' h1_dvd).symm
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv₁_ne; ext i
      have hi := congrFun hv₁_eq_gw i
      simp only [hw0, Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul, mul_zero] at hi
      exact_mod_cast hi
    have hqw : q (fun i ↦ (v₁ i : ℝ)) = (g : ℝ) ^ 2 * q (fun i ↦ (w i : ℝ)) := by
      dsimp only [q]; rw [hv₁_eq_gw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]; ring
    have hle := hmin w hw_ne
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge
    have hgsq : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith [hq₁_pos, hqw, hle, hgsq]
  -- Extend `v₁` to a unimodular basis `(v₁, v₂)` via Bézout and Gauss shift.
  let a : ℤ := Int.gcdA (v₁ 0) (v₁ 1)
  let b : ℤ := Int.gcdB (v₁ 0) (v₁ 1)
  have hbez : v₁ 0 * a + v₁ 1 * b = 1 := by
    have h := Int.gcd_eq_gcd_ab (v₁ 0) (v₁ 1)
    rw [hgcd, Nat.cast_one] at h; exact h.symm
  let w₂ : Fin 2 → ℤ := ![-b, a]
  let t : ℝ := ((fun i ↦ (v₁ i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (w₂ i : ℝ))) / q (fun i ↦ (v₁ i : ℝ))
  let m : ℤ := round t
  let v₂ : Fin 2 → ℤ := w₂ - m • v₁
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(v₁ 0 : ℝ), (v₂ 0 : ℝ)], ![(v₁ 1 : ℝ), (v₂ 1 : ℝ)]]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      v₂, w₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_neg]
    have hbezR : (v₁ 0 : ℝ) * (a : ℝ) + (v₁ 1 : ℝ) * (b : ℝ) = 1 := by exact_mod_cast hbez
    linarith
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    have hdet0 : U.det = 0 := by
      rw [Matrix.det_fin_two]
      simp [U, h0]
    linarith
  have hq₂_ge : q (fun i ↦ (v₁ i : ℝ)) ≤ q (fun i ↦ (v₂ i : ℝ)) := hmin v₂ hv₂_ne
  let a₁₁ : ℝ := q (fun i ↦ (v₁ i : ℝ))
  let a₂₂ : ℝ := q (fun i ↦ (v₂ i : ℝ))
  let a₁₂ : ℝ := (fun i ↦ (v₁ i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (v₂ i : ℝ))
  have ha₁₂_eq : a₁₂ = (t - (m : ℝ)) * a₁₁ := by
    have hv₂R : (fun i ↦ (v₂ i : ℝ)) =
        (fun i ↦ (w₂ i : ℝ)) - (m : ℝ) • (fun i ↦ (v₁ i : ℝ)) := by
      ext i; simp [v₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hq1_ne : (fun i ↦ (v₁ i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (v₁ i : ℝ)) ≠ 0 := hq₁_pos.ne'
    dsimp only [a₁₂, a₁₁, t, q]
    rw [hv₂R, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    field_simp [hq1_ne]
  have ha₁₂_le : |a₁₂| ≤ a₁₁ / 2 := by
    rw [ha₁₂_eq, abs_mul, abs_of_pos hq₁_pos]
    have hr := abs_sub_round t
    nlinarith
  have hUGU : (Uᵀ * G * U).det = a₁₁ * a₂₂ - a₁₂ ^ 2 := by
    have h00 : (Uᵀ * G * U) 0 0 = a₁₁ := by
      simp [a₁₁, q, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h11 : (Uᵀ * G * U) 1 1 = a₂₂ := by
      simp [a₂₂, q, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h01 : (Uᵀ * G * U) 0 1 = a₁₂ := by
      simp [a₁₂, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h10 : (Uᵀ * G * U) 1 0 = a₁₂ := by
      have hsym : G 1 0 = G 0 1 := hG_symm.apply 0 1
      simp [a₁₂, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym]; ring
    rw [Matrix.det_fin_two, h00, h11, h01, h10]; ring
  have hGdet : G.det = a₁₁ * a₂₂ - a₁₂ ^ 2 := by
    rw [← hUGU, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU_det]; ring
  have hdet_ge : (3 / 4 : ℝ) * a₁₁ ^ 2 ≤ G.det := by
    have hsq : a₁₂ ^ 2 ≤ (a₁₁ / 2) ^ 2 := by
      nlinarith [sq_abs a₁₂, abs_nonneg a₁₂, hq₁_pos]
    nlinarith [hGdet, hq₂_ge, hq₁_pos]
  have hGdet_eq : G.det = (B.det ^ 2)⁻¹ := det_dualGram hB
  have hBdet_pos : 0 < |B.det| := abs_pos.mpr hB
  have hprod_sq : (a₁₁ * |B.det|) ^ 2 ≤ 4 / 3 := by
    have h1 : (3 / 4 : ℝ) * a₁₁ ^ 2 ≤ (|B.det| ^ 2)⁻¹ := by
      rw [hGdet_eq, ← sq_abs B.det] at hdet_ge; exact hdet_ge
    have h2 : (3 / 4 : ℝ) * (a₁₁ * |B.det|) ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg |B.det|)
      rw [inv_mul_cancel₀ (pow_ne_zero 2 hBdet_pos.ne')] at this
      linarith
    linarith
  have hprod_le : a₁₁ * |B.det| ≤ 2 / Real.sqrt 3 := by
    have hsq_rhs : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hrhs_nn : 0 ≤ 2 / Real.sqrt 3 := div_nonneg (by norm_num) (Real.sqrt_nonneg 3)
    nlinarith [hprod_sq, hsq_rhs, mul_nonneg hq₁_pos.le hBdet_pos.le, hrhs_nn]
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det 1 hB, ← hv₁_eq,
    latticeFreq_eq_dotProduct, show (2 : ℝ) / (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
  calc 4 * Real.pi ^ 2 * a₁₁ * |B.det|
      = 4 * Real.pi ^ 2 * (a₁₁ * |B.det|) := by ring
    _ ≤ 4 * Real.pi ^ 2 * (2 / Real.sqrt 3) := mul_le_mul_of_nonneg_left hprod_le h4pi.le
    _ = 8 * Real.pi ^ 2 / Real.sqrt 3 := by ring

/-- Berger's theorem (1973): `Λ⋆_{1,2} = 8 π² / √3`, attained by the equilateral torus
`kaoLaiOstingBasis 1`. -/
theorem optVolumeNormEigenvalue_one_two :
    optVolumeNormEigenvalue 1 2 = 8 * Real.pi ^ 2 / Real.sqrt 3 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨volumeNormEigenvalue 1 (1 : Matrix (Fin 2) (Fin 2) ℝ), 1, by simp, rfl⟩ ?_
    rintro r ⟨B, hB, rfl⟩
    exact volumeNormEigenvalue_one_two_le hB
  · have h := volumeNormEigenvalue_le_opt 1 (by decide : 1 ≤ 2)
      (kaoLaiOstingBasis_det_ne_zero (le_refl 1))
    rw [volumeNormEigenvalue_kaoLaiOstingBasis (le_refl 1), kappa_one] at h
    norm_num at h
    have heq : 2 * Real.pi ^ 2 * 4 / Real.sqrt 3 = 8 * Real.pi ^ 2 / Real.sqrt 3 := by ring
    linarith

end LowDimensions

section LagaceLowerBound

/-- Lagacé's diagonal test lattice basis
$\tilde{B}_{k,d} = \mathrm{diag}(1, \dots, 1, \kappa(k)/2)$. -/
noncomputable def lagaceBasis (k d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i : Fin d ↦ if i.1 + 1 = d then (kappa k : ℝ) / 2 else 1)

/-- Definitional unfolding of `lagaceBasis`. -/
theorem lagaceBasis_def (k d : ℕ) :
    lagaceBasis k d =
      Matrix.diagonal (fun i : Fin d ↦ if i.1 + 1 = d then (kappa k : ℝ) / 2 else 1) := by rfl

/-- Determinant of Lagacé's test lattice basis: `det B̃_{k,d} = κ(k) / 2` for `1 ≤ d`. -/
theorem lagaceBasis_det (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (lagaceBasis k d).det = (kappa k : ℝ) / 2 := by
  rw [lagaceBasis_def, Matrix.det_diagonal]
  let last : Fin d := ⟨d - 1, by omega⟩
  rw [Finset.prod_eq_single last]
  · simp [last, show d - 1 + 1 = d by omega]
  · intro i _ hi
    have hi_lt := i.2
    have hne : i.1 + 1 ≠ d := fun h ↦ hi (Fin.ext (by dsimp [last]; omega))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ last) h

/-- Invertibility of Lagacé's test lattice basis for `1 ≤ k` and `1 ≤ d`. -/
theorem lagaceBasis_det_ne_zero {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (lagaceBasis k d).det ≠ 0 := by
  rw [lagaceBasis_det k hd]
  have hκ : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos_of_pos hk)
  positivity

/-- Exact $k$-th Laplacian eigenvalue of Lagacé's test torus: `λ_k(T_{B̃_{k,d}}) = 4 π²`. -/
theorem laplaceEigenvalue_lagaceBasis {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    TauCeti.Manifold.laplaceEigenvalue (TorusModel d)
      (LatticeFlatTorus (lagaceBasis_det_ne_zero hk hd)) k = 4 * Real.pi ^ 2 := by
  set m : ℕ := (k + 1) / 2
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hκ_div : (kappa k : ℝ) / 2 = (m : ℝ) := by rw [kappa_def]; push_cast; ring
  let last : Fin d := ⟨d - 1, by omega⟩
  have hℓ_ne : ∀ i : Fin d, (if i.1 + 1 = d then (kappa k : ℝ) / 2 else 1) ≠ 0 := fun i ↦ by
    split_ifs <;> [rw [hκ_div]; skip] <;> positivity
  have hfreq : ∀ n : Fin d → ℤ,
      latticeFreq (lagaceBasis k d) n =
        4 * Real.pi ^ 2 *
          ((∑ i ∈ Finset.univ.erase last, (n i : ℝ) ^ 2) + (n last : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
    intro n
    rw [lagaceBasis_def, latticeFreq_diagonal hℓ_ne,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    congr 1; rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt := i.2
      have hne : i.1 + 1 ≠ d := fun h ↦
        (Finset.ne_of_mem_erase hi) (Fin.ext (by dsimp [last]; omega))
      simp [hne]
    · simp [last, show d - 1 + 1 = d by omega, hκ_div]
  let S_lt : Finset (Fin d → ℤ) :=
    (Finset.Ioo (-(m : ℤ)) (m : ℤ)).image (fun j : ℤ ↦ Pi.single last j)
  let S_last : Finset (Fin d → ℤ) := {Pi.single last (m : ℤ), Pi.single last (-(m : ℤ))}
  let S_orth : Finset (Fin d → ℤ) :=
    (Finset.univ.erase last).image (fun i ↦ Pi.single i (1 : ℤ)) ∪
      (Finset.univ.erase last).image (fun i ↦ Pi.single i (-1 : ℤ))
  let S_eq : Finset (Fin d → ℤ) := S_last ∪ S_orth
  have hsingle_inj : Function.Injective (fun j : ℤ ↦ (Pi.single last j : Fin d → ℤ)) :=
    Pi.single_injective (M := fun _ : Fin d ↦ ℤ) last
  have hS_lt_card : S_lt.card = 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ hsingle_inj, Int.card_Ioo]; omega
  have hS_last_card : S_last.card = 2 := by
    rw [Finset.card_pair]
    intro h; have h0 := congrFun h last; simp at h0; omega
  have hS_eq_ge : 2 ≤ S_eq.card := hS_last_card ▸ Finset.card_le_card Finset.subset_union_left
  have hlt : ∀ n ∈ S_lt, latticeFreq (lagaceBasis k d) n < 4 * Real.pi ^ 2 := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hj
    have hj_sq : (j : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
      have habs : |(j : ℝ)| < (m : ℝ) := abs_lt.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      nlinarith [sq_abs (j : ℝ), abs_nonneg (j : ℝ)]
    rw [hfreq]
    have hsum0 : ∑ i ∈ Finset.univ.erase last, ((Pi.single last j : Fin d → ℤ) i : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum0, zero_add, Pi.single_eq_same]
    have hlt1 : (j : ℝ) ^ 2 / (m : ℝ) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hm_pos)).mpr hj_sq
    have h4pi : 0 < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
    nlinarith
  have heq : ∀ n ∈ S_eq, latticeFreq (lagaceBasis k d) n = 4 * Real.pi ^ 2 := by
    intro n hn
    rcases Finset.mem_union.mp hn with hlast | horth
    · simp only [S_last, Finset.mem_insert, Finset.mem_singleton] at hlast
      rcases hlast with rfl | rfl <;> rw [hfreq]
      · have hsum0 : ∑ i ∈ Finset.univ.erase last,
            ((Pi.single last (m : ℤ) : Fin d → ℤ) i : ℝ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hsum0, zero_add, Pi.single_eq_same, Int.cast_natCast,
          div_self (sq_pos_of_pos hm_pos).ne', mul_one]
      · have hsum0 : ∑ i ∈ Finset.univ.erase last,
            ((Pi.single last (-(m : ℤ)) : Fin d → ℤ) i : ℝ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hsum0, zero_add, Pi.single_eq_same, Int.cast_neg, Int.cast_natCast, neg_sq,
          div_self (sq_pos_of_pos hm_pos).ne', mul_one]
    · rcases Finset.mem_union.mp horth with hp | hm'
      · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hp
        rw [hfreq, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi₀).symm]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hine; simp [Pi.single_eq_of_ne hine]
        · intro h; exact absurd hi₀ h
      · obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hm'
        rw [hfreq, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi₀).symm]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hine; simp [Pi.single_eq_of_ne hine]
        · intro h; exact absurd hi₀ h
  have hgt : ∀ n, n ∉ S_lt → n ∉ S_eq → 4 * Real.pi ^ 2 < latticeFreq (lagaceBasis k d) n := by
    intro n hn_lt hn_eq
    rw [hfreq]
    have h4pi : 0 < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
    suffices h1 : 1 < (∑ i ∈ Finset.univ.erase last, (n i : ℝ) ^ 2) +
        (n last : ℝ) ^ 2 / (m : ℝ) ^ 2 by nlinarith
    by_cases hall0 : ∀ i ∈ Finset.univ.erase last, n i = 0
    · have hn_eq_single : n = Pi.single last (n last) := by
        ext i
        by_cases hi : i = last
        · subst hi; simp
        · rw [Pi.single_eq_of_ne hi]; exact hall0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hnot_oo : ¬ (-(m : ℤ) < n last ∧ n last < (m : ℤ)) := fun h ↦
        hn_lt (Finset.mem_image.mpr ⟨n last, Finset.mem_Ioo.mpr h, hn_eq_single.symm⟩)
      have hne_p : n last ≠ (m : ℤ) := fun h ↦
        hn_eq (Finset.mem_union_left _ (by rw [hn_eq_single, h]; simp [S_last]))
      have hne_m : n last ≠ -(m : ℤ) := fun h ↦
        hn_eq (Finset.mem_union_left _ (by rw [hn_eq_single, h]; simp [S_last]))
      have habs : (m : ℝ) < |(n last : ℝ)| := by
        have : (m : ℤ) < n last ∨ n last < -(m : ℤ) := by omega
        rcases this with h | h
        · exact lt_of_lt_of_le (by exact_mod_cast h) (le_abs_self _)
        · exact lt_of_lt_of_le
            (by exact_mod_cast (show (m : ℤ) < -(n last) by omega)) (neg_le_abs _)
      have hsq : (m : ℝ) ^ 2 < (n last : ℝ) ^ 2 := by
        nlinarith [sq_abs (n last : ℝ), abs_nonneg (n last : ℝ)]
      have hdiv : 1 < (n last : ℝ) ^ 2 / (m : ℝ) ^ 2 := (one_lt_div (sq_pos_of_pos hm_pos)).mpr hsq
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.erase last, (n i : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · push Not at hall0
      obtain ⟨i₀, hi₀, hni₀⟩ := hall0
      have hsq_ge_one : ∀ x : ℤ, x ≠ 0 → (1 : ℝ) ≤ (x : ℝ) ^ 2 := fun x hx ↦ by
        rcases (by omega : 1 ≤ x ∨ x ≤ -1) with h | h
        · have hR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
          nlinarith
        · have hR : (x : ℝ) ≤ -1 := by exact_mod_cast h
          nlinarith
      have hsum_ge : 1 ≤ ∑ i ∈ Finset.univ.erase last, (n i : ℝ) ^ 2 :=
        (hsq_ge_one (n i₀) hni₀).trans
          (Finset.single_le_sum (f := fun i : Fin d ↦ (n i : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) hi₀)
      by_cases hlast0 : n last ≠ 0
      · have hpos : 0 < (n last : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
          have : (n last : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hlast0
          positivity
        linarith
      · push Not at hlast0
        by_cases hother : ∃ i₁ ∈ Finset.univ.erase last, i₁ ≠ i₀ ∧ n i₁ ≠ 0
        · obtain ⟨i₁, hi₁, hne10, hni₁⟩ := hother
          have h10 : (1 : ℝ) ≤ (n i₀ : ℝ) ^ 2 := hsq_ge_one (n i₀) hni₀
          have h11 : (1 : ℝ) ≤ (n i₁ : ℝ) ^ 2 := hsq_ge_one (n i₁) hni₁
          have hpair : (n i₀ : ℝ) ^ 2 + (n i₁ : ℝ) ^ 2 ≤
              ∑ i ∈ Finset.univ.erase last, (n i : ℝ) ^ 2 := by
            have hsub : ({i₀, i₁} : Finset (Fin d)) ⊆ Finset.univ.erase last := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> assumption
            have hle := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun i : Fin d ↦ (n i : ℝ) ^ 2) hsub (fun _ _ _ ↦ sq_nonneg _)
            rwa [Finset.sum_pair hne10.symm] at hle
          have hnn : 0 ≤ (n last : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
          linarith
        · push Not at hother
          have hne_pm1 : n i₀ ≠ 1 ∧ n i₀ ≠ -1 := by
            have hn_single : n = Pi.single i₀ (n i₀) := by
              ext i
              by_cases hi : i = i₀
              · subst hi; simp
              · rw [Pi.single_eq_of_ne hi]
                by_cases hil : i = last
                · exact hil ▸ hlast0
                · exact hother i (Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩) hi
            refine ⟨fun h ↦ hn_eq ?_, fun h ↦ hn_eq ?_⟩
            · exact Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨i₀, hi₀, by rw [← h, ← hn_single]⟩))
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i₀, hi₀, by rw [← h, ← hn_single]⟩))
          have h4 : (4 : ℝ) ≤ (n i₀ : ℝ) ^ 2 := by
            rcases (by omega : 2 ≤ n i₀ ∨ n i₀ ≤ -2) with h | h
            · have hR : (2 : ℝ) ≤ (n i₀ : ℝ) := by exact_mod_cast h
              nlinarith
            · have hR : (n i₀ : ℝ) ≤ -2 := by exact_mod_cast h
              nlinarith
          have hle := h4.trans
            (Finset.single_le_sum (f := fun i : Fin d ↦ (n i : ℝ) ^ 2)
              (fun _ _ ↦ sq_nonneg _) hi₀)
          have hnn : 0 ≤ (n last : ℝ) ^ 2 / (m : ℝ) ^ 2 := by positivity
          linarith
  exact laplaceEigenvalue_latticeTorus_eq_of_sublevel_partition hd (lagaceBasis_det_ne_zero hk hd)
    (disjoint_of_lt_of_eq hlt heq) hlt heq hgt (by omega) (by omega)

/-- Exact volume-normalized eigenvalue of Lagacé's test torus:
`Λ_{k,d}(B̃_{k,d}) = 2^(2 - 2/d) π² κ(k)^(2/d)`. -/
theorem volumeNormEigenvalue_lagaceBasis {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    volumeNormEigenvalue k (lagaceBasis k d) =
      (2 : ℝ) ^ (2 - 2 / (d : ℝ)) * Real.pi ^ 2 * (kappa k : ℝ) ^ ((2 : ℝ) / d) := by
  have hdet_ne := lagaceBasis_det_ne_zero hk hd
  have hκ_pos : (0 : ℝ) < (kappa k : ℝ) := Nat.cast_pos.mpr (kappa_pos_of_pos hk)
  rw [volumeNormEigenvalue_eq_laplaceEigenvalue_mul_abs_det k hdet_ne,
    laplaceEigenvalue_lagaceBasis hk hd, lagaceBasis_det k hd,
    abs_of_pos (by positivity), Real.div_rpow hκ_pos.le (by norm_num),
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
  ring

/-- Lagacé's lower bound on the optimal volume-normalized eigenvalue:
`2^(2 - 2/d) π² κ(k)^(2/d) ≤ Λ⋆_{k,d}` for all `1 ≤ k` and `1 ≤ d`. -/
theorem optVolumeNormEigenvalue_ge_lagace {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (2 : ℝ) ^ (2 - 2 / (d : ℝ)) * Real.pi ^ 2 * (kappa k : ℝ) ^ ((2 : ℝ) / d) ≤
      optVolumeNormEigenvalue k d := by
  rw [← volumeNormEigenvalue_lagaceBasis hk hd]
  exact volumeNormEigenvalue_le_opt k hd (lagaceBasis_det_ne_zero hk hd)

/-- Comparison of Lagacé's constant `2^(2 - 2/d)` with Weyl's constant `g_d = 4 ω_d^(-2/d)`:
`g_d ≤ 2^(2 - 2/d) ↔ 2 ≤ ω_d`. -/
theorem lagace_exceeds_weyl_iff {d : ℕ} (hd : 1 ≤ d) :
    weylConst d ≤ (2 : ℝ) ^ (2 - 2 / (d : ℝ)) ↔
      2 ≤ volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  set ω : ℝ := volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))
  have hω_pos : 0 < ω := ConvexBody.volume_real_euclideanUnitBall_pos d
  have hexp_pos : 0 < (2 : ℝ) / d := by positivity
  rw [weylConst_def, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two, neg_div,
    Real.rpow_neg hω_pos.le]
  have h4 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
  rw [h4, div_eq_mul_inv (4 : ℝ), mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4),
    inv_le_inv₀ (Real.rpow_pos_of_pos hω_pos _) (Real.rpow_pos_of_pos (by norm_num) _),
    Real.rpow_le_rpow_iff (by norm_num) hω_pos.le hexp_pos]

/-- Strict comparison of Lagacé's constant against Weyl's constant:
`g_d < 2^(2 - 2/d) ↔ 2 < ω_d`. -/
theorem lagace_gt_weyl_iff {d : ℕ} (hd : 1 ≤ d) :
    weylConst d < (2 : ℝ) ^ (2 - 2 / (d : ℝ)) ↔
      2 < volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  set ω : ℝ := volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d)))
  have hω_pos : 0 < ω := ConvexBody.volume_real_euclideanUnitBall_pos d
  have hexp_pos : 0 < (2 : ℝ) / d := by positivity
  rw [weylConst_def, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two, neg_div,
    Real.rpow_neg hω_pos.le]
  have h4 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
  rw [h4, div_eq_mul_inv (4 : ℝ), mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4),
    inv_lt_inv₀ (Real.rpow_pos_of_pos hω_pos _) (Real.rpow_pos_of_pos (by norm_num) _),
    Real.rpow_lt_rpow_iff (by norm_num) hω_pos.le hexp_pos]

private lemma volume_real_euclideanUnitBall_add_two (d : ℕ) :
    volume.real (ConvexBody.euclideanUnitBall (d + 2) : Set (EuclideanSpace ℝ (Fin (d + 2)))) =
      (2 * Real.pi / ((d : ℝ) + 2)) *
        volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ConvexBody.volume_real_euclideanUnitBall, ConvexBody.volume_real_euclideanUnitBall]
  push_cast
  have h1 : ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 := by ring
  have hpos : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
  rw [h1, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hpos.ne']
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  field_simp [hG, (show (d : ℝ) + 2 ≠ 0 by positivity)]

private lemma volume_real_euclideanUnitBall_one :
    volume.real (ConvexBody.euclideanUnitBall 1 : Set (EuclideanSpace ℝ (Fin 1))) = 2 := by
  rw [ConvexBody.volume_real_euclideanUnitBall]
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, hG, ← Real.sqrt_eq_rpow]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsp]

private lemma volume_real_euclideanUnitBall_two :
    volume.real (ConvexBody.euclideanUnitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  rw [ConvexBody.volume_real_euclideanUnitBall]
  norm_num [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

/-- The Euclidean unit ball volume strictly exceeds `2` in dimensions `2 ≤ d ≤ 10`. -/
theorem two_lt_volume_real_euclideanUnitBall {d : ℕ} (hd2 : 2 ≤ d) (hd10 : d ≤ 10) :
    2 < volume.real (ConvexBody.euclideanUnitBall d : Set (EuclideanSpace ℝ (Fin d))) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hp2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp3 : (27 : ℝ) < Real.pi ^ 3 := by nlinarith
  have hp4 : (81 : ℝ) < Real.pi ^ 4 := by nlinarith
  have hp5 : (243 : ℝ) < Real.pi ^ 5 := by nlinarith
  have h1 := volume_real_euclideanUnitBall_one
  have h2 := volume_real_euclideanUnitBall_two
  have h3 := volume_real_euclideanUnitBall_add_two 1
  have h4 := volume_real_euclideanUnitBall_add_two 2
  have h5 := volume_real_euclideanUnitBall_add_two 3
  have h6 := volume_real_euclideanUnitBall_add_two 4
  have h7 := volume_real_euclideanUnitBall_add_two 5
  have h8 := volume_real_euclideanUnitBall_add_two 6
  have h9 := volume_real_euclideanUnitBall_add_two 7
  have h10 := volume_real_euclideanUnitBall_add_two 8
  have hc : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linarith
  · rw [h3, h1]; norm_num; linarith
  · rw [h4, h2]; norm_num; nlinarith
  · rw [h5, h3, h1]; norm_num; nlinarith
  · rw [h6, h4, h2]; norm_num; nlinarith
  · rw [h7, h5, h3, h1]; norm_num; nlinarith
  · rw [h8, h6, h4, h2]; norm_num; linarith [show 2 * Real.pi / 8 * (2 * Real.pi / 6 *
      (2 * Real.pi / 4 * Real.pi)) = Real.pi ^ 4 / 24 by ring]
  · rw [h9, h7, h5, h3, h1]; norm_num; linarith [show 2 * Real.pi / 9 * (2 * Real.pi / 7 *
      (2 * Real.pi / 5 * (2 * Real.pi / 3 * 2))) = 32 * Real.pi ^ 4 / 945 by ring]
  · rw [h10, h8, h6, h4, h2]; norm_num; linarith [show 2 * Real.pi / 10 * (2 * Real.pi / 8 *
      (2 * Real.pi / 6 * (2 * Real.pi / 4 * Real.pi))) = Real.pi ^ 5 / 120 by ring]

/-- In dimension `d = 11`, the Euclidean unit ball volume drops strictly below `2`. -/
theorem volume_real_euclideanUnitBall_eleven_lt_two :
    volume.real (ConvexBody.euclideanUnitBall 11 : Set (EuclideanSpace ℝ (Fin 11))) < 2 := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [volume_real_euclideanUnitBall_add_two 9, volume_real_euclideanUnitBall_add_two 7,
    volume_real_euclideanUnitBall_add_two 5, volume_real_euclideanUnitBall_add_two 3,
    volume_real_euclideanUnitBall_add_two 1, volume_real_euclideanUnitBall_one]
  norm_num
  have hp2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  have hp4 : Real.pi ^ 4 < 3.15 ^ 4 := by nlinarith
  have hp5 : Real.pi ^ 5 < 3.15 ^ 5 := by nlinarith
  nlinarith

end LagaceLowerBound

end Papers.arxiv_2202_08351
