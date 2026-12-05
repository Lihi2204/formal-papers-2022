module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dyro, Edward Schmerling, Nikos
   Arechiga, Marco Pavone, "Second-Order Sensitivity Analysis for Bilevel Optimization",
   arXiv:2205.02329, https://arxiv.org/abs/2205.02329. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02329.ErrorBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Perturbation Error Bound Counterexamples and 2D Nonlinear Witness

Explicit counterexamples to Theorem 4 (omitted Jacobian-perturbation cross terms) and
Theorem 5 (unqualified non-symmetric case) in Section 4.2 and Appendix A of
Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`), plus a joint 2D nonlinear witness:

1. `Papers.arxiv_2205_02329.secondOrder_error_bound_unrepaired_counterexample`:
   `k(z, p) = z + z p - p`, `zStar(p) = p / (1 + p)` at `p₀ = 0`, `zApprox = 1` gives
   second-order IFT Hessian error `2` while Theorem 4's unrepaired bound gives `0 < 2`.
2. `Papers.arxiv_2205_02329.regularized_firstOrder_error_bound_nonsym_counterexample`:
   accretive non-symmetric `k(z, p) = (-z₁ + z₀ p₀, z₀)`, `zStar(p) = (0, 0)` at `p₀ = 0`,
   `zApprox = (1, 0)`, `ε = 1` gives regularized error `1 / √2` while Theorem 5 gives `1 / 2`.
3. `Papers.arxiv_2205_02329.error_bounds_fin2_witness`:
   joint 2D nonlinear witness simultaneously instantiating `firstOrder_ift_error_bound`,
   `secondOrder_ift_error_bound_repaired`, `regularized_firstOrder_ift_error_bound_symm`, and
   `regularized_firstOrder_ift_error_bound_general` with strictly positive `δ, R, R_H, α₁, α₂, ε`.
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity Filter Topology
open scoped Matrix Kronecker InnerProductSpace ContDiff

section Helpers

private lemma frobNorm_zero (m n : Type*) [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 :=
  (sq_eq_sq₀ (frobNorm_nonneg _) le_rfl).mp (by rw [frobNorm_sq_eq_sum]; simp)

private lemma l2OpNorm_zero (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    l2OpNorm (0 : Matrix m n ℝ) = 0 :=
  le_antisymm ((l2OpNorm_le_frobNorm _).trans_eq (frobNorm_zero m n)) (l2OpNorm_nonneg _)

private lemma frobNorm_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) : frobNorm M = |M 0 0| :=
  (sq_eq_sq₀ (frobNorm_nonneg M) (abs_nonneg _)).mp
    (by rw [frobNorm_sq_eq_sum]; simp [sq_abs])

private lemma frobNorm_fin1_prod (M : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ) :
    frobNorm M = |M (0, 0) 0| :=
  (sq_eq_sq₀ (frobNorm_nonneg M) (abs_nonneg _)).mp
    (by rw [frobNorm_sq_eq_sum, Fintype.sum_prod_type]; simp [sq_abs])

private lemma frobNorm_fin2_col (M : Matrix (Fin 2) (Fin 1) ℝ) :
    frobNorm M = Real.sqrt ((M 0 0) ^ 2 + (M 1 0) ^ 2) := by
  rw [← Real.sqrt_sq (frobNorm_nonneg M), frobNorm_sq_eq_sum]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one]

private lemma frobNorm_fin2_sq_sq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobNorm M ^ 2 = (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 := by
  rw [frobNorm_sq_eq_sum]; simp only [Fin.sum_univ_two]; ring

private lemma frobNorm_fin2_prod_sq (M : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) :
    frobNorm M ^ 2 =
      M (0, 0) 0 ^ 2 + M (0, 0) 1 ^ 2 + M (0, 1) 0 ^ 2 + M (0, 1) 1 ^ 2 +
      M (1, 0) 0 ^ 2 + M (1, 0) 1 ^ 2 + M (1, 1) 0 ^ 2 + M (1, 1) 1 ^ 2 := by
  rw [frobNorm_sq_eq_sum, Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; ring

private lemma frobNorm_le_of_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c) (hsq : frobNorm M ^ 2 ≤ c ^ 2) :
    frobNorm M ≤ c :=
  (sq_le_sq₀ (frobNorm_nonneg M) hc).mp hsq

private lemma secondOrderRHS_fin2_apply
    (Hp Dpz Dzp Hz : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ)
    (J : Matrix (Fin 2) (Fin 2) ℝ) (i j l : Fin 2) :
    secondOrderRHS Hp Dpz Dzp Hz J (i, j) l =
      Hp (i, j) l + (Dpz * J) (i, j) l +
        ∑ s : Fin 2, J s j * Dzp (i, s) l +
        ∑ r : Fin 2, (∑ s : Fin 2, J s j * Hz (i, s) r) * J r l := by
  rw [secondOrderRHS_def, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    one_kronecker_mul_apply_eq_sum]
  refine congrArg (fun x ↦ Hp (i, j) l + (Dpz * J) (i, j) l +
    (∑ s : Fin 2, J s j * Dzp (i, s) l) + x) ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [one_kronecker_mul_apply_eq_sum]; simp only [Matrix.transpose_apply]

end Helpers

/-! ### 2. Counterexample to Unrepaired Theorem 4 -/

section SecondOrderCounterexample

private def kSec : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z p i ↦ z i + z i * p i - p i
private noncomputable def zStarSec : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p i ↦ p i / (1 + p i)
private def p0Fin1 : Fin 1 → ℝ := fun _ ↦ 0
private def zApproxSec : Fin 1 → ℝ := fun _ ↦ 1

private lemma contDiff_kSec : ContDiff ℝ 2 (Function.uncurry kSec) := by
  rw [contDiff_pi]; intro i; fin_cases i
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  exact ((pr0.contDiff.comp contDiff_fst).add
    ((pr0.contDiff.comp contDiff_fst).mul (pr0.contDiff.comp contDiff_snd))).sub
    (pr0.contDiff.comp contDiff_snd)

private lemma contDiffAt_zStarSec : ContDiffAt ℝ 2 zStarSec p0Fin1 := by
  rw [contDiffAt_pi]; intro i; fin_cases i
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  exact pr0.contDiff.contDiffAt.div (contDiffAt_const.add pr0.contDiff.contDiffAt)
    (by simp [p0Fin1])

private lemma eventually_kSec_zStarSec : ∀ᶠ p' in 𝓝 p0Fin1, kSec (zStarSec p') p' = 0 := by
  let U : Set (Fin 1 → ℝ) := {p' | 1 + p' 0 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_const.add (continuous_apply 0))
  filter_upwards [hU.mem_nhds (by simp [U, p0Fin1] : p0Fin1 ∈ U)] with p' hp'
  ext i; obtain rfl := Fin.eq_zero i; simp only [kSec, zStarSec, Pi.zero_apply]
  have hne : 1 + p' 0 ≠ 0 := hp'; field_simp; ring

private lemma partialGradU_kSec_eq (z p' : Fin 1 → ℝ) :
    partialGradU (fun z' p'' ↦ kSec z' p'' 0) z p' 0 = z 0 - 1 := by
  rw [partialGradU_apply]
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hfun : (fun p'' : Fin 1 → ℝ ↦ kSec z p'' 0) = fun p'' ↦ z 0 + (z 0 - 1) * pr0 p'' := by
    funext p''; simp [kSec, pr0]; ring
  rw [hfun, ((pr0.hasFDerivAt.const_mul (z 0 - 1)).const_add (z 0)).fderiv]; simp [pr0]

private lemma partialGradX_kSec_eq (z' p' : Fin 1 → ℝ) :
    partialGradX (fun z'' p'' ↦ kSec z'' p'' 0) z' p' 0 = 1 + p' 0 := by
  rw [partialGradX_apply]
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hfun : (fun z'' : Fin 1 → ℝ ↦ kSec z'' p' 0) = fun z'' ↦ (1 + p' 0) * pr0 z'' - p' 0 := by
    funext z''; simp [kSec, pr0]; ring
  rw [hfun, ((pr0.hasFDerivAt.const_mul (1 + p' 0)).sub_const (p' 0)).fderiv]; simp [pr0]

private lemma partialJacX_kSec (z : Fin 1 → ℝ) :
    partialJacX kSec z p0Fin1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
  simpa [p0Fin1] using partialGradX_kSec_eq z p0Fin1

private lemma partialJacU_kSec (z : Fin 1 → ℝ) :
    partialJacU kSec z p0Fin1 = Matrix.of fun _ _ ↦ z 0 - 1 := by
  ext i j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
  exact partialGradU_kSec_eq z p0Fin1

private lemma stackedSecond_kSec (z : Fin 1 → ℝ) :
    stackedHessianSnd kSec z p0Fin1 = 0 ∧ stackedHessianFst kSec z p0Fin1 = 0 ∧
    stackedMixedDerivSwap kSec z p0Fin1 = (Matrix.of fun _ _ ↦ (1 : ℝ)) ∧
    stackedMixedDeriv kSec z p0Fin1 = (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, j⟩ l; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    obtain rfl := Fin.eq_zero l
    rw [stackedHessianSnd_apply, hessUU_apply]; simp_rw [partialGradU_kSec_eq]; simp
  · ext ⟨i, r⟩ l; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero r
    obtain rfl := Fin.eq_zero l
    rw [stackedHessianFst_apply, hessXX_apply]; simp_rw [partialGradX_kSec_eq]; simp
  · ext ⟨i, j⟩ r; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    obtain rfl := Fin.eq_zero r
    rw [stackedMixedDerivSwap_apply, hessUX_apply]; simp_rw [partialGradU_kSec_eq]
    change fderiv ℝ (fun z' : Fin 1 → ℝ ↦ pr0 z' - 1) z (Pi.single 0 1) = 1
    rw [(pr0.hasFDerivAt.sub_const (1 : ℝ)).fderiv]; simp [pr0]
  · ext ⟨i, r⟩ j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero r
    obtain rfl := Fin.eq_zero j
    rw [stackedMixedDeriv_apply, hessXU_apply]; simp_rw [partialGradX_kSec_eq]
    change fderiv ℝ (fun p' : Fin 1 → ℝ ↦ 1 + pr0 p') p0Fin1 (Pi.single 0 1) = 1
    rw [(pr0.hasFDerivAt.const_add (1 : ℝ)).fderiv]; simp [pr0]

/-- **Errata witness for Theorem 4 (`sections/analysis.tex:80-92`)**:
for `k(z, p) = z + z p - p` with implicit solution `zStar(p) = p / (1 + p)` at `p₀ = 0` and
`zApprox = 1`, `ζ = η = ν = 0`, `γ = 0`, `κ_J = 1`, `R_H = 2`, `α₁ = α₂ = δ = 1`, yet the inexact
second-order IFT Hessian error is `2` while Theorem 4's unrepaired bound gives `0 < 2` (and the
repaired bound gives `2`). -/
theorem secondOrder_error_bound_unrepaired_counterexample :
    let k : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z p i ↦ z i + z i * p i - p i
    let zStar : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p i ↦ p i / (1 + p i)
    let p₀ : Fin 1 → ℝ := fun _ ↦ 0
    let zApprox : Fin 1 → ℝ := fun _ ↦ 1
    let δ : ℝ := 1; let γ : ℝ := 0; let ζ : ℝ := 0; let η : ℝ := 0; let ν : ℝ := 0
    let κ_J : ℝ := 1; let M_J : ℝ := 1; let M_Dpz : ℝ := 1; let M_Dzp : ℝ := 1; let M_Hz : ℝ := 0
    let R_H : ℝ := 2; let α₁ : ℝ := 1; let α₂ : ℝ := 1
    let jExact : Matrix (Fin 1) (Fin 1) ℝ := coordJacobian zStar p₀
    let jInexact : Matrix (Fin 1) (Fin 1) ℝ :=
      -(partialJacX k zApprox p₀)⁻¹ * partialJacU k zApprox p₀
    let bExact : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      secondOrderRHS (stackedHessianSnd k (zStar p₀) p₀) (stackedMixedDerivSwap k (zStar p₀) p₀)
        (stackedMixedDeriv k (zStar p₀) p₀) (stackedHessianFst k (zStar p₀) p₀) jExact
    let bInexact : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      secondOrderRHS (stackedHessianSnd k zApprox p₀) (stackedMixedDerivSwap k zApprox p₀)
        (stackedMixedDeriv k zApprox p₀) (stackedHessianFst k zApprox p₀) jInexact
    let hInexact : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      -((partialJacX k zApprox p₀)⁻¹ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) * bInexact
    ContDiffAt ℝ 2 (Function.uncurry k) (zApprox, p₀) ∧
    ContDiffAt ℝ 2 (Function.uncurry k) (zStar p₀, p₀) ∧
    ContDiffAt ℝ 2 zStar p₀ ∧
    (∀ᶠ p' in 𝓝 p₀, k (zStar p') p' = 0) ∧
    k zApprox p₀ ≠ 0 ∧
    l2OpNorm (partialJacX k zApprox p₀ - partialJacX k (zStar p₀) p₀) ≤ γ * δ ∧
    frobNorm (stackedHessianSnd k zApprox p₀ - stackedHessianSnd k (zStar p₀) p₀) ≤ ζ * δ ∧
    frobNorm (stackedMixedDeriv k zApprox p₀ - stackedMixedDeriv k (zStar p₀) p₀) ≤ η * δ ∧
    frobNorm (stackedHessianFst k zApprox p₀ - stackedHessianFst k (zStar p₀) p₀) ≤ ν * δ ∧
    frobNorm (jInexact - jExact) ≤ κ_J * δ ∧
    frobNorm jExact ≤ M_J ∧ frobNorm jInexact ≤ M_J ∧
    frobNorm (stackedMixedDerivSwap k (zStar p₀) p₀) ≤ M_Dpz ∧
    frobNorm (stackedMixedDeriv k (zStar p₀) p₀) ≤ M_Dzp ∧
    frobNorm (stackedHessianFst k (zStar p₀) p₀) ≤ M_Hz ∧
    frobNorm bExact ≤ R_H ∧
    (∀ v : EuclideanSpace ℝ (Fin 1), α₁ * ‖v‖ ≤ ‖(partialJacX k zApprox p₀).toEuclideanLin v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 1),
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p₀) p₀).toEuclideanLin v‖) ∧
    frobNorm (hInexact - stackedHessianMap zStar p₀) = 2 ∧
    ((ζ + 2 * η * κ_J + ν * κ_J ^ 2) / α₁) * δ + (γ * R_H / (α₁ * α₂)) * δ <
      frobNorm (hInexact - stackedHessianMap zStar p₀) ∧
    ((ζ + 2 * η * M_J + ν * M_J ^ 2 +
        κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) / α₁) * δ +
      (γ * R_H / (α₁ * α₂)) * δ = 2 := by
  intro k zStar p₀ zApprox δ γ ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz R_H α₁ α₂
    jExact jInexact bExact bInexact hInexact
  have hkS : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p₀, p₀) := contDiff_kSec.contDiffAt
  have hkne : k zApprox p₀ ≠ 0 := by intro h; have h0 := congrFun h 0; simp [k, zApprox, p₀] at h0
  have hJacXA : partialJacX k zApprox p₀ = 1 := partialJacX_kSec zApproxSec
  have hJacXS : partialJacX k (zStar p₀) p₀ = 1 := partialJacX_kSec (zStarSec p0Fin1)
  have hJacUA : partialJacU k zApprox p₀ = 0 := by
    rw [show partialJacU k zApprox p₀ =
      partialJacU kSec zApproxSec p0Fin1 from rfl, partialJacU_kSec]
    ext i j; simp [zApproxSec]
  have hJacUS : partialJacU k (zStar p₀) p₀ = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show partialJacU k (zStar p₀) p₀ = partialJacU kSec (zStarSec p0Fin1) p0Fin1 from rfl,
      partialJacU_kSec]
    ext i j; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; simp [zStarSec, p0Fin1]
  have hdet : IsUnit (partialJacX k (zStar p₀) p₀).det := by
    rw [hJacXS, Matrix.det_one]; exact isUnit_one
  have hjExact : jExact = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [jExact]
    rw [firstOrder_ift_eq (hkS.differentiableAt (by norm_num))
      (contDiffAt_zStarSec.differentiableAt (by norm_num)) eventually_kSec_zStarSec hdet,
      hJacXS, hJacUS, Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.one_mul]
  have hjInexact : jInexact = 0 := by dsimp only [jInexact]; rw [hJacXA, hJacUA, Matrix.mul_zero]
  have hSecA :
      stackedHessianSnd k zApprox p₀ = 0 ∧ stackedHessianFst k zApprox p₀ = 0 ∧
      stackedMixedDerivSwap k zApprox p₀ = (Matrix.of fun _ _ ↦ (1 : ℝ)) ∧
      stackedMixedDeriv k zApprox p₀ = (Matrix.of fun _ _ ↦ (1 : ℝ)) :=
    stackedSecond_kSec zApproxSec
  obtain ⟨hHpA, hHzA, _, hDzpA⟩ := hSecA
  have hSecS :
      stackedHessianSnd k (zStar p₀) p₀ = 0 ∧ stackedHessianFst k (zStar p₀) p₀ = 0 ∧
      stackedMixedDerivSwap k (zStar p₀) p₀ = (Matrix.of fun _ _ ↦ (1 : ℝ)) ∧
      stackedMixedDeriv k (zStar p₀) p₀ = (Matrix.of fun _ _ ↦ (1 : ℝ)) :=
    stackedSecond_kSec (zStarSec p0Fin1)
  obtain ⟨hHpS, hHzS, hDpzS, hDzpS⟩ := hSecS
  have hbInexact : bInexact = 0 := by
    dsimp only [bInexact]; rw [hjInexact, hHpA, hHzA, secondOrderRHS_def]; simp
  have hbExact : bExact = Matrix.of fun _ _ ↦ (2 : ℝ) := by
    dsimp only [bExact]; rw [hjExact, hHpS, hHzS, hDpzS, hDzpS, secondOrderRHS_def]
    ext ⟨i, j⟩ l; obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    obtain rfl := Fin.eq_zero l; simp; norm_num
  have hhStar : stackedHessianMap zStar p₀ = -(Matrix.of fun _ _ ↦ (2 : ℝ)) := by
    rw [secondOrder_ift_eq hkS contDiffAt_zStarSec eventually_kSec_zStarSec hdet,
      ← secondOrderRHS_def,
      show secondOrderRHS (stackedHessianSnd k (zStar p₀) p₀)
        (stackedMixedDerivSwap k (zStar p₀) p₀) (stackedMixedDeriv k (zStar p₀) p₀)
        (stackedHessianFst k (zStar p₀) p₀) (coordJacobian zStar p₀) = bExact from rfl,
      hbExact, hJacXS, Matrix.inv_eq_right_inv (Matrix.one_mul 1),
      Matrix.one_kronecker_one, Matrix.neg_mul, Matrix.one_mul]
  have hhErr : frobNorm (hInexact - stackedHessianMap zStar p₀) = 2 := by
    dsimp only [hInexact]
    rw [hbInexact, hhStar, Matrix.mul_zero, zero_sub, neg_neg, frobNorm_fin1_prod]; norm_num
  have hcoerc : ∀ z : Fin 1 → ℝ, ∀ v : EuclideanSpace ℝ (Fin 1),
      1 * ‖v‖ ≤ ‖(partialJacX k z p₀).toEuclideanLin v‖ := by
    intro z v
    rw [show partialJacX k z p₀ = partialJacX kSec z p0Fin1 from rfl, partialJacX_kSec z, one_mul]
    have hv : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := by ext i; simp
    rw [hv]
  refine ⟨contDiff_kSec.contDiffAt, hkS, contDiffAt_zStarSec, eventually_kSec_zStarSec, hkne,
    by rw [hJacXA, hJacXS, sub_self, l2OpNorm_zero]; norm_num,
    by rw [hHpA, hHpS, sub_self, frobNorm_zero]; norm_num,
    by rw [hDzpA, hDzpS, sub_self, frobNorm_zero]; norm_num,
    by rw [hHzA, hHzS, sub_self, frobNorm_zero]; norm_num,
    by rw [hjInexact, hjExact, frobNorm_fin1]; simp; norm_num,
    by rw [hjExact, frobNorm_fin1]; simp; norm_num,
    by rw [hjInexact, frobNorm_fin1]; simp; norm_num,
    by rw [hDpzS, frobNorm_fin1_prod]; simp; norm_num,
    by rw [hDzpS, frobNorm_fin1_prod]; simp; norm_num,
    by rw [hHzS, frobNorm_fin1_prod]; simp; norm_num,
    by rw [hbExact, frobNorm_fin1_prod]; norm_num,
    hcoerc zApprox, hcoerc (zStar p₀), hhErr, by rw [hhErr]; norm_num, by norm_num⟩

end SecondOrderCounterexample

/-! ### 3. Counterexample to Unqualified Theorem 5 (Non-Symmetric Accretive Case) -/

section RegularizedCounterexample

private def kReg : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
  fun z p i ↦ if i = 0 then -z 1 + z 0 * p 0 else z 0
private def zStarReg : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 0
private def zApproxReg : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
private def skewMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private lemma contDiff_kReg : ContDiff ℝ 2 (Function.uncurry kReg) := by
  rw [contDiff_pi]; intro i
  let prZ0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let prZ1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let prP0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  fin_cases i
  · exact (prZ1.contDiff.comp contDiff_fst).neg.add
      ((prZ0.contDiff.comp contDiff_fst).mul (prP0.contDiff.comp contDiff_snd))
  · exact prZ0.contDiff.comp contDiff_fst

private lemma partialJacX_kReg (z : Fin 2 → ℝ) : partialJacX kReg z p0Fin1 = skewMat := by
  ext i j; rw [partialJacX_apply]
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hfun : (fun z' : Fin 2 → ℝ ↦ kReg z' p0Fin1 0) = ⇑(-pr1) := by
      funext z'; simp [kReg, p0Fin1, pr1]
    rw [hfun, (-pr1).hasFDerivAt.fderiv]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [pr1, skewMat]
  · have hfun : (fun z' : Fin 2 → ℝ ↦ kReg z' p0Fin1 1) = pr0 := by funext z'; simp [kReg, pr0]
    rw [hfun, pr0.hasFDerivAt.fderiv]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [pr0, skewMat]

private lemma partialJacU_kReg (z : Fin 2 → ℝ) :
    partialJacU kReg z p0Fin1 = Matrix.of fun i _ ↦ if i = 0 then z 0 else 0 := by
  ext i j; obtain rfl := Fin.eq_zero j; rw [partialJacU_apply]
  let pr0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hfun : (fun p' : Fin 1 → ℝ ↦ kReg z p' 0) = fun p' ↦ -z 1 + z 0 * pr0 p' := by
      funext p'; simp [kReg, pr0]
    rw [hfun, ((pr0.hasFDerivAt.const_mul (z 0)).const_add (-z 1)).fderiv]; simp [pr0]
  · have hfun : (fun p' : Fin 1 → ℝ ↦ kReg z p' 1) = fun _ ↦ z 0 := by funext p'; simp [kReg]
    rw [hfun]; simp

private lemma skewMat_coerc_acc :
    (∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ≤ ‖skewMat.toEuclideanLin v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪v, skewMat.toEuclideanLin v⟫_ℝ) := by
  have hact : ∀ v : EuclideanSpace ℝ (Fin 2),
      (skewMat.toEuclideanLin v).ofLp 0 = -v.ofLp 1 ∧
      (skewMat.toEuclideanLin v).ofLp 1 = v.ofLp 0 := by
    intro v; constructor <;> simp [skewMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · have hsq : ‖skewMat.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        (hact v).1, (hact v).2]; simp [Real.norm_eq_abs, sq_abs]; ring
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, one_mul]
  · rw [PiLp.inner_apply, Fin.sum_univ_two, (hact v).1, (hact v).2]
    simp [RCLike.inner_apply]; linarith

/-- **Errata witness for Theorem 5 (`sections/analysis.tex:107-108`)**:
for `k(z, p) = (-z₁ + z₀ p₀, z₀)`, `zStar(p) = (0, 0)` at `p₀ = 0`, `zApprox = (1, 0)`, and
`ε = 1`, all Theorem 5 hypotheses hold with `δ = 1, γ = 0, β = 1, R = 0, α₁ = 1, α₂ = 1`, yet
`‖Ĵ - D_p zStar(p₀)‖_F = 1 / √2` while Theorem 5's claimed bound evaluates to `1 / 2 < 1 / √2`.
-/
theorem regularized_firstOrder_error_bound_nonsym_counterexample :
    let k : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun z p i ↦
      if i = 0 then -z 1 + z 0 * p 0 else z 0
    let zStar : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 0
    let p₀ : Fin 1 → ℝ := fun _ ↦ 0
    let zApprox : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let δ : ℝ := 1; let γ : ℝ := 0; let β : ℝ := 1; let R : ℝ := 0
    let α₁ : ℝ := 1; let α₂ : ℝ := 1; let ε : ℝ := 1
    let jHat : Matrix (Fin 2) (Fin 1) ℝ :=
      -(partialJacX k zApprox p₀ + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * partialJacU k zApprox p₀
    ContDiff ℝ 2 (Function.uncurry k) ∧
    ContDiff ℝ 2 zStar ∧
    (∀ p, k (zStar p) p = 0) ∧
    k zApprox p₀ ≠ 0 ∧
    l2OpNorm (partialJacX k zApprox p₀ - partialJacX k (zStar p₀) p₀) ≤ γ * δ ∧
    frobNorm (partialJacU k zApprox p₀ - partialJacU k (zStar p₀) p₀) ≤ β * δ ∧
    frobNorm (partialJacU k (zStar p₀) p₀) ≤ R ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), α₁ * ‖v‖ ≤ ‖(partialJacX k zApprox p₀).toEuclideanLin v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪v, (partialJacX k zApprox p₀).toEuclideanLin v⟫_ℝ) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2),
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p₀) p₀).toEuclideanLin v‖) ∧
    ¬ (partialJacX k zApprox p₀).IsSymm ∧
    frobNorm (jHat - coordJacobian zStar p₀) = 1 / Real.sqrt 2 ∧
    (β * δ) / (α₁ + ε) + (R * (γ * δ + ε)) / ((α₁ + ε) * α₂) = 1 / 2 ∧
    (β * δ) / (α₁ + ε) + (R * (γ * δ + ε)) / ((α₁ + ε) * α₂) <
      frobNorm (jHat - coordJacobian zStar p₀) ∧
    (β * δ) / Real.sqrt (α₁ ^ 2 + ε ^ 2) +
      (R * (γ * δ + ε)) / (Real.sqrt (α₁ ^ 2 + ε ^ 2) * α₂) = 1 / Real.sqrt 2 := by
  intro k zStar p₀ zApprox δ γ β R α₁ α₂ ε jHat
  have hzero : ∀ p, k (zStar p) p = 0 := fun p ↦ by ext i; fin_cases i <;> simp [k, zStar]
  have hkne : k zApprox p₀ ≠ 0 := by intro h; have h1 := congrFun h 1; simp [k, zApprox] at h1
  have hJacXA : partialJacX k zApprox p₀ = skewMat := partialJacX_kReg zApproxReg
  have hJacXS : partialJacX k (zStar p₀) p₀ = skewMat := partialJacX_kReg (zStarReg p0Fin1)
  have hnotsymm : ¬ (partialJacX k zApprox p₀).IsSymm := by
    intro h; have h01 := congrFun (congrFun h 0) 1
    rw [hJacXA] at h01; simp [skewMat] at h01; norm_num at h01
  have hJacUA : partialJacU k zApprox p₀ = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0 := by
    rw [show partialJacU k zApprox p₀ =
      partialJacU kReg zApproxReg p0Fin1 from rfl, partialJacU_kReg]
    simp [zApproxReg]
  have hJacUS : partialJacU k (zStar p₀) p₀ = 0 := by
    rw [show partialJacU k (zStar p₀) p₀ = partialJacU kReg (zStarReg p0Fin1) p0Fin1 from rfl,
      partialJacU_kReg]; ext i j; simp [zStarReg]
  have hinv : (skewMat + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (-1 / 2 : ℝ) else 1 / 2 := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
      simp [skewMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hjHatNorm : frobNorm (jHat - coordJacobian zStar p₀) = 1 / Real.sqrt 2 := by
    dsimp only [jHat, ε]; rw [hJacXA, hinv, hJacUA, coordJacobian_const, sub_zero,
      frobNorm_fin2_col]
    have h0 : (-(Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 0 then (-1 / 2 : ℝ) else 1 / 2) *
        Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) 0 0 = -1 / 2 := by
      simp [Matrix.mul_apply]; norm_num
    have h1 : (-(Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 0 then (-1 / 2 : ℝ) else 1 / 2) *
        Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) 1 0 = 1 / 2 := by
      simp [Matrix.mul_apply]; norm_num
    rw [h0, h1, show (-1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
  refine ⟨contDiff_kReg, contDiff_const, hzero, hkne,
    by rw [hJacXA, hJacXS, sub_self, l2OpNorm_zero]; norm_num,
    by rw [hJacUA, hJacUS, sub_zero, frobNorm_fin2_col]; simp; norm_num,
    by rw [hJacUS, frobNorm_zero],
    by simpa [hJacXA, α₁] using skewMat_coerc_acc.1,
    by simpa [hJacXA] using skewMat_coerc_acc.2,
    by simpa [hJacXS, α₂] using skewMat_coerc_acc.1,
    hnotsymm, hjHatNorm, by norm_num, ?_, ?_⟩
  · rw [hjHatNorm]; dsimp only [δ, γ, β, R, α₁, α₂, ε]
    rw [show (1 * 1 : ℝ) / (1 + 1) + (0 * (0 * 1 + 1)) / ((1 + 1) * 1) = 1 / 2 by norm_num]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num))
      ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  · dsimp only [δ, γ, β, R, α₁, α₂, ε]; rw [show (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2 by norm_num]; ring

end RegularizedCounterexample

/-! ### 4. Joint 2D Nonlinear Witness for All Error Bounds -/

section Fin2Witness

private def kWit : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z p i ↦
  if i = 0 then z 0 - p 0 - (p 1) ^ 2 else (1 + z 0) * z 1 - 2 * p 1 - p 0 * p 1
private noncomputable def zStarWit : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
  if i = 0 then p 0 + (p 1) ^ 2 else (2 * p 1 + p 0 * p 1) / (1 + p 0 + (p 1) ^ 2)
private def p0Fin2 : Fin 2 → ℝ := fun _ ↦ 0
private noncomputable def zApproxSymmWit : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
private noncomputable def zApproxGenWit : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1

private lemma contDiff_kWit : ContDiff ℝ 2 (Function.uncurry kWit) := by
  rw [contDiff_pi]; intro i
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  fin_cases i
  · exact ((pr0.contDiff.comp contDiff_fst).sub (pr0.contDiff.comp contDiff_snd)).sub
      ((pr1.contDiff.comp contDiff_snd).pow 2)
  · exact (((contDiff_const.add (pr0.contDiff.comp contDiff_fst)).mul
      (pr1.contDiff.comp contDiff_fst)).sub (contDiff_const.mul
      (pr1.contDiff.comp contDiff_snd))).sub
      ((pr0.contDiff.comp contDiff_snd).mul (pr1.contDiff.comp contDiff_snd))

private lemma contDiffAt_zStarWit : ContDiffAt ℝ 2 zStarWit p0Fin2 := by
  rw [contDiffAt_pi]; intro i
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  fin_cases i
  · exact pr0.contDiff.contDiffAt.add (pr1.contDiff.contDiffAt.pow 2)
  · exact ((contDiffAt_const.mul pr1.contDiff.contDiffAt).add
      (pr0.contDiff.contDiffAt.mul pr1.contDiff.contDiffAt)).div
      ((contDiffAt_const.add pr0.contDiff.contDiffAt).add (pr1.contDiff.contDiffAt.pow 2))
      (by simp [p0Fin2])

private lemma eventually_kWit_zStarWit : ∀ᶠ p' in 𝓝 p0Fin2, kWit (zStarWit p') p' = 0 := by
  let U : Set (Fin 2 → ℝ) := {p' | 1 + p' 0 + (p' 1) ^ 2 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    ((continuous_const.add (continuous_apply 0)).add ((continuous_apply 1).pow 2))
  filter_upwards [hU.mem_nhds (by simp [U, p0Fin2] : p0Fin2 ∈ U)] with p' hp'
  ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [kWit, zStarWit]
  · simp only [kWit, zStarWit, Fin.reduceEq, ↓reduceIte, Pi.zero_apply]
    have hne : 1 + p' 0 + (p' 1) ^ 2 ≠ 0 := hp'; field_simp; ring

private lemma partialGradU_kWit_eq (z p' : Fin 2 → ℝ) (i j : Fin 2) :
    partialGradU (fun z' p'' ↦ kWit z' p'' i) z p' j =
      if i = 0 then (if j = 0 then -1 else -2 * p' 1)
      else (if j = 0 then -p' 1 else -2 - p' 0) := by
  rw [partialGradU_apply]
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hfun : (fun p'' : Fin 2 → ℝ ↦ kWit z p'' 0) =
        fun p'' ↦ z 0 - pr0 p'' - pr1 p'' * pr1 p'' := by
      funext p''; simp [kWit, pr0, pr1, sq]
    have hd : HasFDerivAt (fun p'' : Fin 2 → ℝ ↦ z 0 - pr0 p'' - pr1 p'' * pr1 p'') _ p' :=
      (pr0.hasFDerivAt.const_sub (z 0)).sub (pr1.hasFDerivAt.mul pr1.hasFDerivAt)
    rw [hfun, hd.fderiv]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [pr0, pr1]; ring
  · have hfun : (fun p'' : Fin 2 → ℝ ↦ kWit z p'' 1) =
        fun p'' ↦ (1 + z 0) * z 1 - 2 * pr1 p'' - pr0 p'' * pr1 p'' := by
      funext p''; simp [kWit, pr0, pr1]
    have hd : HasFDerivAt
        (fun p'' : Fin 2 → ℝ ↦ (1 + z 0) * z 1 - 2 * pr1 p'' - pr0 p'' * pr1 p'') _ p' :=
      ((pr1.hasFDerivAt.const_mul (2 : ℝ)).const_sub ((1 + z 0) * z 1)).sub
        (pr0.hasFDerivAt.mul pr1.hasFDerivAt)
    rw [hfun, hd.fderiv]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [pr0, pr1]

private lemma partialGradX_kWit_eq (z' p : Fin 2 → ℝ) (i r : Fin 2) :
    partialGradX (fun z'' p' ↦ kWit z'' p' i) z' p r =
      if i = 0 then (if r = 0 then 1 else 0) else (if r = 0 then z' 1 else 1 + z' 0) := by
  rw [partialGradX_apply]
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hfun : (fun z'' : Fin 2 → ℝ ↦ kWit z'' p 0) = fun z'' ↦ pr0 z'' - (p 0 + (p 1) ^ 2) := by
      funext z''; simp [kWit, pr0]; ring
    rw [hfun, (pr0.hasFDerivAt.sub_const (p 0 + (p 1) ^ 2)).fderiv]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [pr0]
  · have hfun : (fun z'' : Fin 2 → ℝ ↦ kWit z'' p 1) =
        fun z'' ↦ (1 + pr0 z'') * pr1 z'' - (2 * p 1 + p 0 * p 1) := by
      funext z''; simp [kWit, pr0, pr1]; ring
    have hd : HasFDerivAt
        (fun z'' : Fin 2 → ℝ ↦ (1 + pr0 z'') * pr1 z'' - (2 * p 1 + p 0 * p 1)) _ z' :=
      ((pr0.hasFDerivAt.const_add (1 : ℝ)).mul pr1.hasFDerivAt).sub_const
        (2 * p 1 + p 0 * p 1)
    rw [hfun, hd.fderiv]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [pr0, pr1]

private lemma partialJacX_kWit (z : Fin 2 → ℝ) :
    partialJacX kWit z p0Fin2 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then z 1 else 1 + z 0) := by
  ext i j; exact partialGradX_kWit_eq z p0Fin2 i j

private lemma partialJacU_kWit (z : Fin 2 → ℝ) :
    partialJacU kWit z p0Fin2 =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then -2 else 0 := by
  ext i j; change partialGradU (fun z' p'' ↦ kWit z' p'' i) z p0Fin2 j = _
  rw [partialGradU_kWit_eq]; fin_cases i <;> fin_cases j <;> simp [p0Fin2]

private lemma stackedSecond_kWit (z : Fin 2 → ℝ) :
    stackedMixedDerivSwap kWit z p0Fin2 = 0 ∧ stackedMixedDeriv kWit z p0Fin2 = 0 ∧
    stackedHessianSnd kWit z p0Fin2 =
      (Matrix.of fun (ij : Fin 2 × Fin 2) (l : Fin 2) ↦
        if ij = (0, 1) ∧ l = 1 then -2 else if ij = (1, 0) ∧ l = 1 then -1
        else if ij = (1, 1) ∧ l = 0 then -1 else 0) ∧
    stackedHessianFst kWit z p0Fin2 =
      (Matrix.of fun (ir : Fin 2 × Fin 2) (l : Fin 2) ↦
        if ir = (1, 0) ∧ l = 1 then 1 else if ir = (1, 1) ∧ l = 0 then 1 else 0) := by
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨i, j⟩ r; rw [stackedMixedDerivSwap_apply, hessUX_apply]; simp_rw [partialGradU_kWit_eq]
    fin_cases i <;> fin_cases j <;> simp
  · ext ⟨i, r⟩ j; rw [stackedMixedDeriv_apply, hessXU_apply]; simp_rw [partialGradX_kWit_eq]
    fin_cases i <;> fin_cases r <;> simp
  · ext ⟨i, j⟩ l; rw [stackedHessianSnd_apply, hessUU_apply]; simp_rw [partialGradU_kWit_eq]
    fin_cases i <;> fin_cases j
    · simp
    · change fderiv ℝ ((-2 : ℝ) • pr1) p0Fin2 (Pi.single l 1) = _
      rw [((-2 : ℝ) • pr1).hasFDerivAt.fderiv]; fin_cases l <;> simp [pr1]
    · change fderiv ℝ (-pr1) p0Fin2 (Pi.single l 1) = _
      rw [(-pr1).hasFDerivAt.fderiv]; fin_cases l <;> simp [pr1]
    · change fderiv ℝ (fun p' : Fin 2 → ℝ ↦ -2 - pr0 p') p0Fin2 (Pi.single l 1) = _
      rw [(pr0.hasFDerivAt.const_sub (-2 : ℝ)).fderiv]; fin_cases l <;> simp [pr0]
  · ext ⟨i, r⟩ l; rw [stackedHessianFst_apply, hessXX_apply]; simp_rw [partialGradX_kWit_eq]
    fin_cases i <;> fin_cases r
    · simp
    · simp
    · change fderiv ℝ pr1 z (Pi.single l 1) = _
      rw [pr1.hasFDerivAt.fderiv]; fin_cases l <;> simp [pr1]
    · change fderiv ℝ (fun z' : Fin 2 → ℝ ↦ 1 + pr0 z') z (Pi.single l 1) = _
      rw [(pr0.hasFDerivAt.const_add (1 : ℝ)).fderiv]; fin_cases l <;> simp [pr0]

private lemma coerc_symm_and_gen :
    (∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖(partialJacX kWit zApproxSymmWit p0Fin2).toEuclideanLin v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪v, (partialJacX kWit zApproxSymmWit p0Fin2).toEuclideanLin v⟫_ℝ) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖v‖ ≤ ‖(partialJacX kWit zApproxGenWit p0Fin2).toEuclideanLin v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪v, (partialJacX kWit zApproxGenWit p0Fin2).toEuclideanLin v⟫_ℝ) := by
  have hactS : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((partialJacX kWit zApproxSymmWit p0Fin2).toEuclideanLin v).ofLp 0 = v.ofLp 0 ∧
      ((partialJacX kWit zApproxSymmWit p0Fin2).toEuclideanLin v).ofLp 1 =
        (3 / 2 : ℝ) * v.ofLp 1 := by
    intro v; rw [partialJacX_kWit zApproxSymmWit]
    constructor
    · simp [zApproxSymmWit, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp only [zApproxSymmWit, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; ring
  have hactG : ∀ v : EuclideanSpace ℝ (Fin 2),
      ((partialJacX kWit zApproxGenWit p0Fin2).toEuclideanLin v).ofLp 0 = v.ofLp 0 ∧
      ((partialJacX kWit zApproxGenWit p0Fin2).toEuclideanLin v).ofLp 1 =
        v.ofLp 0 + (3 / 2 : ℝ) * v.ofLp 1 := by
    intro v; rw [partialJacX_kWit zApproxGenWit]
    constructor
    · simp [zApproxGenWit, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp only [zApproxGenWit, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Fin.reduceEq, ↓reduceIte]; ring
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hsq : ((1 / 2 : ℝ) * ‖v‖) ^ 2 ≤
        ‖(partialJacX kWit zApproxSymmWit p0Fin2).toEuclideanLin v‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, (hactS v).1, (hactS v).2]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
    exact (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg v)) (norm_nonneg _)).mp hsq
  · rw [PiLp.inner_apply, Fin.sum_univ_two, (hactS v).1, (hactS v).2]
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (v.ofLp 0),
      sq_nonneg (v.ofLp 1)]
  · have hsq : ((1 / 2 : ℝ) * ‖v‖) ^ 2 ≤
        ‖(partialJacX kWit zApproxGenWit p0Fin2).toEuclideanLin v‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, (hactG v).1, (hactG v).2]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (7 * v.ofLp 0 + 6 * v.ofLp 1), sq_nonneg (v.ofLp 1)]
    exact (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg v)) (norm_nonneg _)).mp hsq
  · rw [PiLp.inner_apply, Fin.sum_univ_two, (hactG v).1, (hactG v).2]
    simp only [RCLike.inner_apply, conj_trivial]; nlinarith [sq_nonneg (2 * v.ofLp 0 +
      v.ofLp 1), sq_nonneg (v.ofLp 1)]

/-- **Joint 2D nonlinear witness (`ZIdx = PIdx = Fin 2`)**:
for `k(z, p) = (z₀ - p₀ - p₁², (1 + z₀) z₁ - 2 p₁ - p₀ p₁)` near `p₀ = (0, 0)` with
`zStar(p) = (p₀ + p₁², (2 p₁ + p₀ p₁) / (1 + p₀ + p₁²))`, all four perturbation bounds
(`firstOrder_ift_error_bound`, `secondOrder_ift_error_bound_repaired`,
`regularized_firstOrder_ift_error_bound_symm` at `zApproxSymm = (1/2, 0)`, and
`regularized_firstOrder_ift_error_bound_general` at `zApproxGen = (1/2, 1)`) hold simultaneously
with strictly positive parameters `δ, R, R_H, α₁, α₂, ε`. -/
theorem error_bounds_fin2_witness :
    let k : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z p i ↦
      if i = 0 then z 0 - p 0 - (p 1) ^ 2 else (1 + z 0) * z 1 - 2 * p 1 - p 0 * p 1
    let zStar : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
      if i = 0 then p 0 + (p 1) ^ 2 else (2 * p 1 + p 0 * p 1) / (1 + p 0 + (p 1) ^ 2)
    let p₀ : Fin 2 → ℝ := fun _ ↦ 0
    let zApproxSymm : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let zApproxGen : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
    let δ : ℝ := 1; let γ : ℝ := 2; let β : ℝ := 0
    let ζ : ℝ := 0; let η : ℝ := 0; let ν : ℝ := 0; let κ_J : ℝ := 1
    let M_J : ℝ := 3; let M_Dpz : ℝ := 0; let M_Dzp : ℝ := 0; let M_Hz : ℝ := 2
    let R : ℝ := 3; let R_H : ℝ := 3; let α₁ : ℝ := 1 / 2; let α₂ : ℝ := 1; let ε : ℝ := 1 / 2
    0 < δ ∧ 0 < R ∧ 0 < R_H ∧ 0 < α₁ ∧ 0 < α₂ ∧ 0 < ε ∧
    ContDiff ℝ 2 (Function.uncurry k) ∧
    ContDiffAt ℝ 2 zStar p₀ ∧
    (∀ᶠ p' in 𝓝 p₀, k (zStar p') p' = 0) ∧
    k zApproxSymm p₀ ≠ 0 ∧ k zApproxGen p₀ ≠ 0 ∧
    (partialJacX k zApproxSymm p₀).IsSymm ∧ ¬ (partialJacX k zApproxGen p₀).IsSymm ∧
    frobNorm (-(partialJacX k zApproxGen p₀)⁻¹ * partialJacU k zApproxGen p₀ -
        coordJacobian zStar p₀) ≤
      (β / α₁) * δ + (γ * R / (α₁ * α₂)) * δ ∧
    frobNorm (-((partialJacX k zApproxGen p₀)⁻¹ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          secondOrderRHS (stackedHessianSnd k zApproxGen p₀)
            (stackedMixedDerivSwap k zApproxGen p₀)
            (stackedMixedDeriv k zApproxGen p₀)
            (stackedHessianFst k zApproxGen p₀)
            (-(partialJacX k zApproxGen p₀)⁻¹ * partialJacU k zApproxGen p₀) -
        stackedHessianMap zStar p₀) ≤
      ((ζ + 2 * η * M_J + ν * M_J ^ 2 +
          κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) / α₁) * δ +
        (γ * R_H / (α₁ * α₂)) * δ ∧
    frobNorm (-(partialJacX k zApproxSymm p₀ + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
          partialJacU k zApproxSymm p₀ -
        coordJacobian zStar p₀) ≤
      (β * δ) / (α₁ + ε) + (R * (γ * δ + ε)) / ((α₁ + ε) * α₂) ∧
    frobNorm (-(partialJacX k zApproxGen p₀ + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
          partialJacU k zApproxGen p₀ -
        coordJacobian zStar p₀) ≤
      (β * δ) / Real.sqrt (α₁ ^ 2 + ε ^ 2) +
        (R * (γ * δ + ε)) / (Real.sqrt (α₁ ^ 2 + ε ^ 2) * α₂) := by
  intro k zStar p₀ zApproxSymm zApproxGen δ γ β ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz R R_H α₁ α₂ ε
  have hkS : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p₀, p₀) := contDiff_kWit.contDiffAt
  have hkG : ContDiffAt ℝ 2 (Function.uncurry k) (zApproxGen, p₀) := contDiff_kWit.contDiffAt
  have hkneS : k zApproxSymm p₀ ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [k, zApproxSymm, p₀] at h0
  have hkneG : k zApproxGen p₀ ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [k, zApproxGen, p₀] at h0
  have hnotsymm : ¬ (partialJacX k zApproxGen p₀).IsSymm := by
    intro h; have h01 := congrFun (congrFun h 0) 1
    rw [show partialJacX k zApproxGen p₀ = partialJacX kWit zApproxGenWit p0Fin2 from rfl,
      partialJacX_kWit] at h01; simp [zApproxGenWit] at h01
  have hJacX0 : partialJacX k (zStar p₀) p₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show partialJacX k (zStar p₀) p₀ = partialJacX kWit (zStarWit p0Fin2) p0Fin2 from rfl,
      partialJacX_kWit]; ext i j; fin_cases i <;> fin_cases j <;> simp [zStarWit, p0Fin2]
  have hdet0 : IsUnit (partialJacX k (zStar p₀) p₀).det := by
    rw [hJacX0, Matrix.det_one]; exact isUnit_one
  have hjExact : coordJacobian zStar p₀ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 1 ∧ j = 1 then 2 else 0 := by
    rw [firstOrder_ift_eq (hkS.differentiableAt (by norm_num))
      (contDiffAt_zStarWit.differentiableAt (by norm_num)) eventually_kWit_zStarWit hdet0,
      hJacX0, Matrix.inv_eq_right_inv (Matrix.one_mul 1),
      show partialJacU k (zStar p₀) p₀ = partialJacU kWit (zStarWit p0Fin2) p0Fin2 from rfl,
      partialJacU_kWit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinvG : (partialJacX k zApproxGen p₀)⁻¹ =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 0)
        else (if j = 0 then -2 / 3 else 2 / 3) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show partialJacX k zApproxGen p₀ =
      partialJacX kWit zApproxGenWit p0Fin2 from rfl, partialJacX_kWit]
    ext i j; fin_cases i <;> fin_cases j <;> simp [zApproxGenWit, Matrix.mul_apply] <;> norm_num
  have hjGen : -(partialJacX k zApproxGen p₀)⁻¹ * partialJacU k zApproxGen p₀ =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else 0)
        else (if j = 0 then -2 / 3 else 4 / 3) := by
    rw [hinvG, show partialJacU k zApproxGen p₀ = partialJacU kWit zApproxGenWit p0Fin2 from rfl,
      partialJacU_kWit]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  have hA_diffS : l2OpNorm (partialJacX k zApproxSymm p₀ - partialJacX k (zStar p₀) p₀) ≤
    γ * δ := by
    dsimp only [γ,
      δ]; refine (l2OpNorm_le_frobNorm _).trans (frobNorm_le_of_sq_le _ (by norm_num) ?_)
    rw [frobNorm_fin2_sq_sq, show partialJacX k zApproxSymm p₀ =
      partialJacX kWit zApproxSymmWit p0Fin2 from rfl,
      partialJacX_kWit, hJacX0]; simp [zApproxSymmWit]; norm_num
  have hA_diffG : l2OpNorm (partialJacX k zApproxGen p₀ - partialJacX k (zStar p₀) p₀) ≤ γ * δ := by
    dsimp only [γ,
      δ]; refine (l2OpNorm_le_frobNorm _).trans (frobNorm_le_of_sq_le _ (by norm_num) ?_)
    rw [frobNorm_fin2_sq_sq, show partialJacX k zApproxGen p₀ =
      partialJacX kWit zApproxGenWit p0Fin2 from rfl,
      partialJacX_kWit, hJacX0]; simp [zApproxGenWit]; norm_num
  have hB_diffS : frobNorm (partialJacU k zApproxSymm p₀ - partialJacU k (zStar p₀) p₀) ≤
    β * δ := by
    dsimp only [β, δ]; rw [show partialJacU k zApproxSymm p₀ =
      partialJacU kWit zApproxSymmWit p0Fin2 from rfl,
      show partialJacU k (zStar p₀) p₀ = partialJacU kWit (zStarWit p0Fin2) p0Fin2 from rfl,
      partialJacU_kWit, partialJacU_kWit, sub_self, frobNorm_zero]; norm_num
  have hB_diffG : frobNorm (partialJacU k zApproxGen p₀ - partialJacU k (zStar p₀) p₀) ≤ β * δ := by
    dsimp only [β, δ]; rw [show partialJacU k zApproxGen p₀ =
      partialJacU kWit zApproxGenWit p0Fin2 from rfl,
      show partialJacU k (zStar p₀) p₀ = partialJacU kWit (zStarWit p0Fin2) p0Fin2 from rfl,
      partialJacU_kWit, partialJacU_kWit, sub_self, frobNorm_zero]; norm_num
  have hB_bound : frobNorm (partialJacU k (zStar p₀) p₀) ≤ R := by
    dsimp only [R]; refine frobNorm_le_of_sq_le _ (by norm_num) ?_
    rw [frobNorm_fin2_sq_sq, show partialJacU k (zStar p₀) p₀ =
      partialJacU kWit (zStarWit p0Fin2) p0Fin2 from rfl,
      partialJacU_kWit]; simp; norm_num
  have hcoerc0 : ∀ v : EuclideanSpace ℝ (Fin 2),
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p₀) p₀).toEuclideanLin v‖ := by
    intro v; dsimp only [α₂]; rw [hJacX0, one_mul]
    have hv : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by ext i; simp
    rw [hv]
  obtain ⟨hcoercS, haccS, hcoercG, haccG⟩ := coerc_symm_and_gen
  obtain ⟨_, hDzpG, hHpG, hHzG⟩ := stackedSecond_kWit zApproxGenWit
  obtain ⟨hDpzS, hDzpS, hHpS, hHzS⟩ := stackedSecond_kWit (zStarWit p0Fin2)
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    contDiff_kWit, contDiffAt_zStarWit, eventually_kWit_zStarWit, hkneS, hkneG,
    by rw [show partialJacX k zApproxSymm p₀ = partialJacX kWit zApproxSymmWit p0Fin2 from rfl,
      partialJacX_kWit]; ext i j; fin_cases i <;> fin_cases j <;> simp [zApproxSymmWit],
    hnotsymm,
    firstOrder_ift_error_bound (hkS.differentiableAt (by norm_num))
      (contDiffAt_zStarWit.differentiableAt (by norm_num)) eventually_kWit_zStarWit
      (by norm_num) (by norm_num) hA_diffG hB_diffG hB_bound hcoercG hcoerc0,
    secondOrder_ift_error_bound_repaired hkG hkS contDiffAt_zStarWit eventually_kWit_zStarWit
      (by norm_num) (by norm_num) hA_diffG
      (by dsimp only [ζ, δ]
          change frobNorm (stackedHessianSnd kWit zApproxGenWit p0Fin2 -
            stackedHessianSnd kWit (zStarWit p0Fin2) p0Fin2) ≤ 0 * 1
          rw [hHpG, hHpS, sub_self, frobNorm_zero]; norm_num)
      (by dsimp only [η, δ]
          change frobNorm (stackedMixedDeriv kWit zApproxGenWit p0Fin2 -
            stackedMixedDeriv kWit (zStarWit p0Fin2) p0Fin2) ≤ 0 * 1
          rw [hDzpG, hDzpS, sub_self, frobNorm_zero]; norm_num)
      (by dsimp only [ν, δ]
          change frobNorm (stackedHessianFst kWit zApproxGenWit p0Fin2 -
            stackedHessianFst kWit (zStarWit p0Fin2) p0Fin2) ≤ 0 * 1
          rw [hHzG, hHzS, sub_self, frobNorm_zero]; norm_num)
      (by dsimp only [κ_J, δ]; refine frobNorm_le_of_sq_le _ (by norm_num) ?_
          rw [frobNorm_fin2_sq_sq, hjGen, hjExact]; simp; norm_num)
      (by dsimp only [M_J]; refine frobNorm_le_of_sq_le _ (by norm_num) ?_
          rw [frobNorm_fin2_sq_sq, hjExact]; simp; norm_num)
      (by dsimp only [M_J]; refine frobNorm_le_of_sq_le _ (by norm_num) ?_
          rw [frobNorm_fin2_sq_sq, hjGen]; simp; norm_num)
      (by dsimp only [M_Dpz]
          change frobNorm (stackedMixedDerivSwap kWit (zStarWit p0Fin2) p0Fin2) ≤ 0
          rw [hDpzS, frobNorm_zero])
      (by dsimp only [M_Dzp]; change frobNorm (stackedMixedDeriv kWit (zStarWit p0Fin2) p0Fin2) ≤ 0
          rw [hDzpS, frobNorm_zero])
      (by dsimp only [M_Hz]; refine frobNorm_le_of_sq_le _ (by norm_num) ?_
          change frobNorm (stackedHessianFst kWit (zStarWit p0Fin2) p0Fin2) ^ 2 ≤ 2 ^ 2
          rw [frobNorm_fin2_prod_sq, hHzS]; simp; norm_num)
      (by dsimp only [R_H]; refine frobNorm_le_of_sq_le _ (by norm_num) ?_
          change frobNorm (secondOrderRHS (stackedHessianSnd kWit (zStarWit p0Fin2) p0Fin2)
            (stackedMixedDerivSwap kWit (zStarWit p0Fin2) p0Fin2)
            (stackedMixedDeriv kWit (zStarWit p0Fin2) p0Fin2)
            (stackedHessianFst kWit (zStarWit p0Fin2) p0Fin2)
            (coordJacobian zStar p₀)) ^ 2 ≤ 3 ^ 2
          rw [frobNorm_fin2_prod_sq]
          simp only [secondOrderRHS_fin2_apply, hHpS, hDpzS, hDzpS, hHzS, hjExact,
            Matrix.zero_mul, Matrix.zero_apply, Fin.sum_univ_two]; norm_num)
      hcoercG hcoerc0,
    regularized_firstOrder_ift_error_bound_symm (hkS.differentiableAt (by norm_num))
      (contDiffAt_zStarWit.differentiableAt (by norm_num)) eventually_kWit_zStarWit
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show partialJacX k zApproxSymm p₀ = partialJacX kWit zApproxSymmWit p0Fin2 from rfl,
        partialJacX_kWit]; ext i j; fin_cases i <;> fin_cases j <;> simp [zApproxSymmWit])
      hA_diffS hB_diffS hB_bound hcoercS haccS hcoerc0,
    regularized_firstOrder_ift_error_bound_general (hkS.differentiableAt (by norm_num))
      (contDiffAt_zStarWit.differentiableAt (by norm_num)) eventually_kWit_zStarWit
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hA_diffG hB_diffG hB_bound hcoercG haccG hcoerc0⟩

end Fin2Witness

end Papers.arxiv_2205_02329
