module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeng Sun, Jorge Nocedal, "A Trust Region
   Method for the Optimization of Noisy Functions", arXiv:2201.00973,
   https://arxiv.org/abs/2201.00973. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2201_00973.GlobalConvergence

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Multidimensional Witnesses, Ratio Contrast, and Boundary Counterexamples

Concrete multidimensional witnesses on `EuclideanSpace ℝ (Fin n)` for Sun and Nocedal, *A Trust
Region Method for the Optimization of Noisy Functions* (`arXiv:2201.00973`), covering:

## Main declarations

- **Diagonal quadratic family (`EuclideanSpace ℝ (Fin n)`, Section 4.1)**:
  - `Papers.arxiv_2201_00973.diagQuadObj`, `Papers.arxiv_2201_00973.diagQuadObj_def`,
    `Papers.arxiv_2201_00973.diagQuadObj_nonneg`.
  - `Papers.arxiv_2201_00973.diagQuadGrad`, `Papers.arxiv_2201_00973.diagQuadGrad_def`,
    `Papers.arxiv_2201_00973.diagQuadGrad_apply`.
  - `Papers.arxiv_2201_00973.hasFDerivAt_diagQuadObj`,
    `Papers.arxiv_2201_00973.hasLipschitzGrad_diagQuadObj`,
    `Papers.arxiv_2201_00973.bddAbove_diagQuadObj_image_criticalRegion₁`.
- **Joint intended-domain non-vacuity witnesses (Sections 3 & 4)**:
  - `Papers.arxiv_2201_00973.sec4QuadDiag8`, `Papers.arxiv_2201_00973.sec4QuadDiag8_def`,
    `Papers.arxiv_2201_00973.sec4QuadDiag8_pos`.
  - `Papers.arxiv_2201_00973.sec4_quad_fin8_joint_witness`.
  - `Papers.arxiv_2201_00973.fin2_indefinite_noisy_joint_witness`.
- **Section 4 classical vs. relaxed ratio contrast**:
  - `Papers.arxiv_2201_00973.classical_vs_noisy_ratio_small_radius_witness`.
- **Boundary and hypothesis-sharpness counterexamples**:
  - `Papers.arxiv_2201_00973.not_exists_strict_lipschitzGrad`,
    `Papers.arxiv_2201_00973.exists_hasLipschitzGrad_not_strict`.
  - `Papers.arxiv_2201_00973.exists_euclidean_fin2_c₀_eq_c₁_stall`.
  - `Papers.arxiv_2201_00973.exists_euclidean_fin2_zero_noise_never_visits_C₁`.
  - `Papers.arxiv_2201_00973.exists_mem_criticalRegion₁_grad_gt_add_trGamma`.
  - `Papers.arxiv_2201_00973.exists_zero_gradNoise_pos_funcNoise_mu_zero`.

## Source correspondence

- `main.tex`:
  - Section 4.1 (`\label{sec:numerical}`): `diagQuadObj`, `diagQuadGrad`, `sec4QuadDiag8`,
    `sec4_quad_fin8_joint_witness`.
  - Section 2 (`\label{eq:old}` vs `\label{eq:tr-ratio}`) and Section 4.1 small-radius failure:
    `classical_vs_noisy_ratio_small_radius_witness`.
  - Section 3 (`\label{thm:GCT1}`, `\label{thm:GCT2i}`): `fin2_indefinite_noisy_joint_witness`.
  - Counterexamples for `\label{eq:lip}`, line 462 (`c₀ = c₁`), `\label{thm:GCT1}` at
    `εf = εg = 0`, line 599 (`(r + 1) εg + γ`), and lines 455 & 465 (`εg = 0, εf > 0`):
    `not_exists_strict_lipschitzGrad`, `exists_hasLipschitzGrad_not_strict`,
    `exists_euclidean_fin2_c₀_eq_c₁_stall`, `exists_euclidean_fin2_zero_noise_never_visits_C₁`,
    `exists_mem_criticalRegion₁_grad_gt_add_trGamma`,
    `exists_zero_gradNoise_pos_funcNoise_mu_zero`.
-/

@[expose] public section

open scoped InnerProductSpace
open Optimization

namespace Papers.arxiv_2201_00973

/-! ### Diagonal quadratic family on `EuclideanSpace ℝ (Fin n)` -/

section DiagonalQuadratic

/-- Diagonal quadratic objective `x ↦ (1 / 2) * ∑ i, d i * x i ^ 2` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diagQuadObj {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, d i * x i ^ 2

/-- Definitional equality unfolding `Optimization.diagQuadObj`. -/
theorem diagQuadObj_def {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuadObj d x = (1 / 2 : ℝ) * ∑ i : Fin n, d i * x i ^ 2 := rfl

/-- Nonnegativity of `diagQuadObj d x` when all diagonal entries satisfy `0 ≤ d i`. -/
theorem diagQuadObj_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 ≤ d i)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ diagQuadObj d x := by
  rw [diagQuadObj_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _))

/-- Exact gradient `x ↦ Matrix.toEuclideanCLM (Matrix.diagonal d) x` of `diagQuadObj d` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def diagQuadGrad {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) x

/-- Definitional equality unfolding `Optimization.diagQuadGrad`. -/
theorem diagQuadGrad_def {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagQuadGrad d x = Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) x := rfl

/-- Coordinatewise evaluation `diagQuadGrad d x i = d i * x i`. -/
@[simp, grind =]
theorem diagQuadGrad_apply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : diagQuadGrad d x i = d i * x i := by
  rw [diagQuadGrad_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- Exact Fréchet derivative of `diagQuadObj d` at `x`:
`HasFDerivAt (diagQuadObj d) (innerSL ℝ (diagQuadGrad d x)) x`. -/
theorem hasFDerivAt_diagQuadObj {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (diagQuadObj d) (innerSL ℝ (diagQuadGrad d x)) x := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ d i * y i ^ 2)
        ((2 * d i * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i ^ 2)
        ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      have hmul_self := hp.fun_mul hp
      have hsq_fun : (fun y : EuclideanSpace ℝ (Fin n) ↦ y i * y i) =
          fun y ↦ y i ^ 2 := funext fun y ↦ (sq (y i)).symm
      rw [hsq_fun] at hmul_self
      refine hmul_self.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    have hmul := hsq.const_smul (d i)
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hterm i
  have hhalf := hsum.const_smul (1 / 2 : ℝ)
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ∑ i : Fin n, d i * y i ^ 2) =
      diagQuadObj d := funext fun y ↦ (diagQuadObj_def d y).symm
  rw [show ((1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, d i * y i ^ 2) =
      diagQuadObj d from hfun] at hhalf
  refine hhalf.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagQuadGrad_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

section DiagQuadNorm
open scoped Matrix.Norms.L2Operator

private lemma opNorm_toEuclideanCLM_diagonal {n : ℕ} (d : Fin n → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)‖ = ‖d‖ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]

end DiagQuadNorm

/-- Global `‖d‖`-smoothness of `(diagQuadObj d, diagQuadGrad d)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasLipschitzGrad_diagQuadObj {n : ℕ} (d : Fin n → ℝ) :
    TauCeti.HasLipschitzGrad ‖d‖ (diagQuadObj d) (diagQuadGrad d) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨norm_nonneg d, hasFDerivAt_diagQuadObj d, fun x y ↦ ?_⟩
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d)
  rw [diagQuadGrad_def, diagQuadGrad_def, ← map_sub]
  calc ‖T (x - y)‖ ≤ ‖T‖ * ‖x - y‖ := T.le_opNorm (x - y)
    _ = ‖d‖ * ‖x - y‖ := by rw [opNorm_toEuclideanCLM_diagonal]

/-- When every diagonal coefficient is strictly positive (`∀ i, 0 < d i`), the objective
`diagQuadObj d` is bounded above on the critical region `criticalRegion₁` in every dimension
`n : ℕ`. -/
theorem bddAbove_diagQuadObj_image_criticalRegion₁ {n : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i : Fin n, 0 < d i) (cfg : NoisyTrustRegionParams) (εf εg L_B L : ℝ) :
    BddAbove (diagQuadObj d '' criticalRegion₁ cfg εf εg L_B L (diagQuadGrad d)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    rw [diagQuadObj_def]
    simp
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let dmin : ℝ := Finset.univ.inf' hne d
    have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hd i
    let R : ℝ := (cfg.relaxConst + 1) * εg + trBeta cfg εf εg L_B L / 2
    refine ⟨(1 / 2 : ℝ) * (R ^ 2 / dmin), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_criticalRegion₁_iff] at hx
    have hR : 0 ≤ R := (norm_nonneg _).trans hx
    have hsq_le : ‖diagQuadGrad d x‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    have hnorm_sq : ‖diagQuadGrad d x‖ ^ 2 = ∑ i : Fin n, (d i * x i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diagQuadGrad_apply]
    have hsum_le : ∑ i : Fin n, d i * x i ^ 2 ≤ (∑ i : Fin n, (d i * x i) ^ 2) / dmin := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hdi : 0 < d i := hd i
      have hle_di : dmin ≤ d i := Finset.inf'_le d hi
      have hterm_eq : d i * x i ^ 2 = (d i * x i) ^ 2 / d i := by
        field_simp [hdi.ne']
      rw [hterm_eq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hdmin_pos hle_di
    rw [diagQuadObj_def]
    calc (1 / 2 : ℝ) * ∑ i : Fin n, d i * x i ^ 2
        ≤ (1 / 2 : ℝ) * ((∑ i : Fin n, (d i * x i) ^ 2) / dmin) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = (1 / 2 : ℝ) * (‖diagQuadGrad d x‖ ^ 2 / dmin) := by rw [← hnorm_sq]
      _ ≤ (1 / 2 : ℝ) * (R ^ 2 / dmin) := by gcongr

end DiagonalQuadratic

/-! ### Private Euclidean helpers for witnesses -/

section PrivateHelpers

private lemma isSymmetric_toEuclideanCLM_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := by
  intro u v
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) u, v⟫_ℝ =
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v i * (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) u)) i =
    (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal d) v)) i * u i
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  ring

private lemma norm_smul_single_one {n : ℕ} (i : Fin n) (c : ℝ) :
    ‖c • EuclideanSpace.single i (1 : ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma norm_fin2_eq_two {a b : ℝ} (ha : ‖a‖ ≤ 2) (hb : ‖b‖ = 2) :
    ‖(![a, b] : Fin 2 → ℝ)‖ = 2 := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i
    · exact ha
    · exact hb.le
  · have hle := norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1
    simpa [hb] using hle

private lemma norm_fin2_ones : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  · have hle := norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) 0
    simpa using hle

private lemma hasLipschitzGrad_diagQuadObj_fin2_ones :
    TauCeti.HasLipschitzGrad 1 (diagQuadObj (n := 2) ![1, 1]) (diagQuadGrad (n := 2) ![1, 1]) := by
  have h := hasLipschitzGrad_diagQuadObj (n := 2) ![1, 1]
  rwa [norm_fin2_ones] at h

private lemma diagQuadGrad_fin2_ones (x : EuclideanSpace ℝ (Fin 2)) :
    diagQuadGrad ![1, 1] x = x := by
  ext i
  fin_cases i <;> simp [diagQuadGrad_apply]

private lemma diagQuadObj_fin2_ones_single (c : ℝ) :
    diagQuadObj ![1, 1] (c • EuclideanSpace.single 0 (1 : ℝ)) = c ^ 2 / 2 := by
  rw [diagQuadObj_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, one_mul, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  ring

private lemma defaultNoisyTRParams_c₀_lt_c₁ :
    defaultNoisyTRParams.c₀ < defaultNoisyTRParams.c₁ := by
  rw [defaultNoisyTRParams_def]
  norm_num

end PrivateHelpers

/-! ### Joint intended-domain non-vacuity witnesses (Sections 3 & 4) -/

section JointWitnesses

/-- Positive diagonal coefficients `(1 / 10 ^ (5 - i / 2))` for an 8-dimensional quadratic
objective on `EuclideanSpace ℝ (Fin 8)`. -/
noncomputable def sec4QuadDiag8 : Fin 8 → ℝ :=
  fun i ↦ (1 : ℝ) / 10 ^ (5 - i.val / 2 : ℕ)

/-- Definitional equality unfolding `Optimization.sec4QuadDiag8`. -/
theorem sec4QuadDiag8_def :
    sec4QuadDiag8 = fun i : Fin 8 ↦ (1 : ℝ) / 10 ^ (5 - i.val / 2 : ℕ) := rfl

/-- Every entry of `sec4QuadDiag8` is strictly positive. -/
theorem sec4QuadDiag8_pos (i : Fin 8) : 0 < sec4QuadDiag8 i := by
  rw [sec4QuadDiag8_def]
  positivity

private lemma norm_sec4QuadDiag8_le : ‖sec4QuadDiag8‖ ≤ 1 / 100 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  rw [sec4QuadDiag8_def, Real.norm_of_nonneg (by positivity)]
  have hexp : 2 ≤ 5 - i.val / 2 := by omega
  have hpow : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (5 - i.val / 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hle : (1 : ℝ) / (10 : ℝ) ^ (5 - i.val / 2) ≤ 1 / (10 : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hpow
  linarith

/-- **8-dimensional diagonal quadratic joint witness**: with `defaultNoisyTRParams`
(`c₀ = 1 / 10 < c₁ = 1 / 4 < c₂ = 1 / 2 < 1`, `ν = 2`), nonzero function noise `εf = 1 / 10`,
nonzero gradient noise `εg = 1 / 100000`, `B k = Matrix.toEuclideanCLM (Matrix.diagonal
sec4QuadDiag8)`, and constructive Cauchy rollout `noisyTRIter` from
`x₀ = 1000 • EuclideanSpace.single 0 1`, every hypothesis of both global convergence theorems holds
simultaneously, yielding infinitely-often visitation of `criticalRegion₁` and eventual containment
in `levelSetC₂`. -/
theorem sec4_quad_fin8_joint_witness :
    let cfg := defaultNoisyTRParams
    let εf : ℝ := 1 / 10
    let εg : ℝ := 1 / 100000
    let L : ℝ := 1 / 100
    let L_B : ℝ := 1
    let f := diagQuadObj sec4QuadDiag8
    let g := diagQuadGrad sec4QuadDiag8
    let fTilde : EuclideanSpace ℝ (Fin 8) → ℝ :=
      fun y ↦ f y + if 0 ≤ y 0 then εf else -εf
    let gTilde : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8) :=
      fun y ↦ g y + εg • EuclideanSpace.single 0 1
    let B : ℕ → EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 8) :=
      fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal sec4QuadDiag8)
    let solve : ℕ → EuclideanSpace ℝ (Fin 8) → ℝ → EuclideanSpace ℝ (Fin 8) :=
      fun k y d ↦ cauchyPoint (B k) (gTilde y) d
    let x₀ : EuclideanSpace ℝ (Fin 8) := (1000 : ℝ) • EuclideanSpace.single 0 1
    let x := noisyTRPoint cfg εf fTilde gTilde B solve x₀ 1
    let p := noisyTRStep cfg εf fTilde gTilde B solve x₀ 1
    let Δ := noisyTRRadius cfg εf fTilde gTilde B solve x₀ 1
    TauCeti.HasLipschitzGrad L f g ∧
    IsNoisyOraclePair εf εg f fTilde g gTilde ∧
    (∀ k : ℕ, ‖B k‖ < L_B) ∧
    cfg.IsAdmissible ∧
    cfg.c₀ < cfg.c₁ ∧
    IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ ∧
    BddBelow (Set.range fun k ↦ fTilde (x k)) ∧
    (0 < εf ∨ 0 < εg) ∧
    BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g) ∧
    (∀ K : ℕ, ∃ k ≥ K, x k ∈ criticalRegion₁ cfg εf εg L_B L g) ∧
    (∃ K₀ : ℕ, ∀ k ≥ K₀, x k ∈ levelSetC₂ cfg εf εg L_B L f g) := by
  intro cfg εf εg L L_B f g fTilde gTilde B solve x₀ x p Δ
  have hf : TauCeti.HasLipschitzGrad L f g :=
    (hasLipschitzGrad_diagQuadObj sec4QuadDiag8).mono norm_sec4QuadDiag8_le
  have hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde := by
    rw [isNoisyOraclePair_iff]
    refine ⟨by norm_num [εf], by norm_num [εg], fun y ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [fTilde]
      rw [add_sub_cancel_left]
      split_ifs <;> norm_num [εf]
    · dsimp only [gTilde]
      rw [add_sub_cancel_left, norm_smul_single_one]
      norm_num [εg]
  have hB : ∀ k : ℕ, ‖B k‖ < L_B := fun k ↦ by
    have hnorm : ‖B k‖ = ‖sec4QuadDiag8‖ := opNorm_toEuclideanCLM_diagonal sec4QuadDiag8
    linarith [norm_sec4QuadDiag8_le]
  have hcfg : cfg.IsAdmissible := defaultNoisyTRParams_isAdmissible
  have hc₀₁ : cfg.c₀ < cfg.c₁ := defaultNoisyTRParams_c₀_lt_c₁
  have hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ :=
    isNoisyTrustRegionRun_cauchyRollout hcfg εf fTilde gTilde B x₀ zero_lt_one
  have hlow : BddBelow (Set.range fun k ↦ fTilde (x k)) := by
    refine ⟨-εf, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hf_nn : 0 ≤ f (x k) :=
      diagQuadObj_nonneg (fun i ↦ (sec4QuadDiag8_pos i).le) (x k)
    linarith [hnoise.f_le_fTilde_add (x k)]
  have hpos : 0 < εf ∨ 0 < εg := Or.inl (by norm_num [εf])
  have hbdd : BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g) :=
    bddAbove_diagQuadObj_image_criticalRegion₁ sec4QuadDiag8_pos cfg εf εg L_B L
  exact ⟨hf, hnoise, hB, hcfg, hc₀₁, hrun, hlow, hpos, hbdd,
    frequently_mem_criticalRegion₁ hf hnoise hB hcfg hc₀₁ hrun hlow hpos,
    eventually_mem_levelSetC₂ hf hnoise hB hcfg hc₀₁ hrun hlow hpos hbdd⟩

/-- **Indefinite Hessian and non-constant noise joint witness on `EuclideanSpace ℝ (Fin 2)`**:
with `f = diagQuadObj ![1, 2]` (`L = 2`), non-constant bounded function and gradient noise
(`εf = 1 / 4`, `εg = 1 / 8`), symmetric indefinite Hessian `B k = diag(1, -2)` (`‖B k‖ = 2 < 3`,
having both positive and negative eigenvalues), `defaultNoisyTRParams`, and constructive Cauchy
rollout `noisyTRIter`, every hypothesis of both global convergence theorems holds simultaneously,
yielding infinitely-often visitation of `criticalRegion₁` and eventual containment in
`levelSetC₂`. -/
theorem fin2_indefinite_noisy_joint_witness :
    let cfg := defaultNoisyTRParams
    let εf : ℝ := 1 / 4
    let εg : ℝ := 1 / 8
    let L : ℝ := 2
    let L_B : ℝ := 3
    let f := diagQuadObj (n := 2) ![1, 2]
    let g := diagQuadGrad (n := 2) ![1, 2]
    let fTilde : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ f y + if 0 ≤ y 0 then εf else -εf
    let gTilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ g y + (if 0 ≤ y 0 then εg else -εg) • EuclideanSpace.single 1 1
    let B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, -2])
    let solve : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun k y d ↦ cauchyPoint (B k) (gTilde y) d
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let x := noisyTRPoint cfg εf fTilde gTilde B solve x₀ 1
    let p := noisyTRStep cfg εf fTilde gTilde B solve x₀ 1
    let Δ := noisyTRRadius cfg εf fTilde gTilde B solve x₀ 1
    (∀ k : ℕ, (B k : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).IsSymmetric) ∧
    (∀ k : ℕ, 0 < ⟪EuclideanSpace.single 0 (1 : ℝ),
      B k (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ) ∧
    (∀ k : ℕ, ⟪EuclideanSpace.single 1 (1 : ℝ),
      B k (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ < 0) ∧
    (∀ k : ℕ, ‖B k‖ = 2) ∧
    fTilde (EuclideanSpace.single 0 1) - f (EuclideanSpace.single 0 1) ≠
      fTilde ((-1 : ℝ) • EuclideanSpace.single 0 1) -
        f ((-1 : ℝ) • EuclideanSpace.single 0 1) ∧
    gTilde (EuclideanSpace.single 0 1) - g (EuclideanSpace.single 0 1) ≠
      gTilde ((-1 : ℝ) • EuclideanSpace.single 0 1) -
        g ((-1 : ℝ) • EuclideanSpace.single 0 1) ∧
    TauCeti.HasLipschitzGrad L f g ∧
    IsNoisyOraclePair εf εg f fTilde g gTilde ∧
    (∀ k : ℕ, ‖B k‖ < L_B) ∧
    cfg.IsAdmissible ∧
    cfg.c₀ < cfg.c₁ ∧
    IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ ∧
    BddBelow (Set.range fun k ↦ fTilde (x k)) ∧
    (0 < εf ∨ 0 < εg) ∧
    BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g) ∧
    (∀ K : ℕ, ∃ k ≥ K, x k ∈ criticalRegion₁ cfg εf εg L_B L g) ∧
    (∃ K₀ : ℕ, ∀ k ≥ K₀, x k ∈ levelSetC₂ cfg εf εg L_B L f g) := by
  intro cfg εf εg L L_B f g fTilde gTilde B solve x₀ x p Δ
  have hf_norm : ‖(![1, 2] : Fin 2 → ℝ)‖ = 2 :=
    norm_fin2_eq_two (by norm_num) (by norm_num)
  have hB_norm : ∀ k : ℕ, ‖B k‖ = 2 := fun k ↦ by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal (![1, -2] : Fin 2 → ℝ))‖ = 2
    rw [opNorm_toEuclideanCLM_diagonal]
    exact norm_fin2_eq_two (by norm_num) (by norm_num)
  have hBe0 : ∀ k : ℕ,
      ⟪EuclideanSpace.single 0 (1 : ℝ), B k (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ = 1 :=
    fun k ↦ by
      simp only [B, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      simp
  have hBe1 : ∀ k : ℕ,
      ⟪EuclideanSpace.single 1 (1 : ℝ), B k (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ = -2 :=
    fun k ↦ by
      simp only [B, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      simp
  have hf_nc : fTilde (EuclideanSpace.single 0 1) - f (EuclideanSpace.single 0 1) ≠
      fTilde ((-1 : ℝ) • EuclideanSpace.single 0 1) -
        f ((-1 : ℝ) • EuclideanSpace.single 0 1) := by
    dsimp only [fTilde]
    simp only [add_sub_cancel_left, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      zero_le_one, PiLp.smul_apply, smul_eq_mul, mul_one]
    norm_num [εf]
  have hg_nc : gTilde (EuclideanSpace.single 0 1) - g (EuclideanSpace.single 0 1) ≠
      gTilde ((-1 : ℝ) • EuclideanSpace.single 0 1) -
        g ((-1 : ℝ) • EuclideanSpace.single 0 1) := by
    dsimp only [gTilde]
    intro heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [add_sub_cancel_left, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, zero_le_one, mul_one] at h1
    norm_num [εg] at h1
  have hf : TauCeti.HasLipschitzGrad L f g := by
    have h := hasLipschitzGrad_diagQuadObj (n := 2) ![1, 2]
    rwa [hf_norm] at h
  have hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde := by
    rw [isNoisyOraclePair_iff]
    refine ⟨by norm_num [εf], by norm_num [εg], fun y ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [fTilde]
      rw [add_sub_cancel_left]
      split_ifs <;> norm_num [εf]
    · dsimp only [gTilde]
      rw [add_sub_cancel_left, norm_smul_single_one]
      split_ifs <;> norm_num [εg]
  have hB : ∀ k : ℕ, ‖B k‖ < L_B := fun k ↦ by linarith [hB_norm k]
  have hcfg : cfg.IsAdmissible := defaultNoisyTRParams_isAdmissible
  have hc₀₁ : cfg.c₀ < cfg.c₁ := defaultNoisyTRParams_c₀_lt_c₁
  have hrun : IsNoisyTrustRegionRun cfg εf fTilde gTilde B x p Δ :=
    isNoisyTrustRegionRun_cauchyRollout hcfg εf fTilde gTilde B x₀ zero_lt_one
  have hlow : BddBelow (Set.range fun k ↦ fTilde (x k)) := by
    refine ⟨-εf, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hf_nn : 0 ≤ f (x k) := diagQuadObj_nonneg (fun i ↦ by fin_cases i <;> norm_num) (x k)
    linarith [hnoise.f_le_fTilde_add (x k)]
  have hpos : 0 < εf ∨ 0 < εg := Or.inl (by norm_num [εf])
  have hbdd : BddAbove (f '' criticalRegion₁ cfg εf εg L_B L g) :=
    bddAbove_diagQuadObj_image_criticalRegion₁ (fun i ↦ by fin_cases i <;> norm_num) cfg
      εf εg L_B L
  exact ⟨fun _ ↦ isSymmetric_toEuclideanCLM_diagonal ![1, -2],
    fun k ↦ by rw [hBe0 k]; exact zero_lt_one,
    fun k ↦ by rw [hBe1 k]; norm_num,
    hB_norm, hf_nc, hg_nc, hf, hnoise, hB, hcfg, hc₀₁, hrun, hlow, hpos, hbdd,
    frequently_mem_criticalRegion₁ hf hnoise hB hcfg hc₀₁ hrun hlow hpos,
    eventually_mem_levelSetC₂ hf hnoise hB hcfg hc₀₁ hrun hlow hpos hbdd⟩

end JointWitnesses

/-! ### Section 4 classical vs. relaxed ratio contrast -/

section RatioContrast

/-- **Small-radius classical vs. relaxed ratio contrast**: on `EuclideanSpace ℝ (Fin 2)` with
`εf = 1 / 10 > 0` and trust-region radius `Δ = 1 / 1000 ≪ εf`, at `x = EuclideanSpace.single 0 1`
with Cauchy step `p = cauchyPoint B (gTilde x) Δ`, the classical ratio satisfies
`classicalTrustRegionRatio fTilde gTilde B x p < defaultNoisyTRParams.c₁` (shrinking `Δ`),
whereas the relaxed ratio satisfies
`defaultNoisyTRParams.c₂ <`
`noisyTrustRegionRatio defaultNoisyTRParams.relaxConst εf fTilde gTilde B x p`
(expanding `Δ`). -/
theorem classical_vs_noisy_ratio_small_radius_witness :
    let cfg := defaultNoisyTRParams
    let εf : ℝ := 1 / 10
    let εg : ℝ := 0
    let L : ℝ := 1
    let Δ : ℝ := 1 / 1000
    let f := diagQuadObj (n := 2) ![1, 1]
    let g := diagQuadGrad (n := 2) ![1, 1]
    let fTilde : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ f y + if y 0 ≤ 9995 / 10000 then εf else -εf
    let gTilde := g
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 1])
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let p : EuclideanSpace ℝ (Fin 2) := cauchyPoint B (gTilde x) Δ
    0 < εf ∧
    0 < Δ ∧
    TauCeti.HasLipschitzGrad L f g ∧
    IsNoisyOraclePair εf εg f fTilde g gTilde ∧
    IsCauchyDecrease B (gTilde x) Δ p ∧
    classicalTrustRegionRatio fTilde gTilde B x p < cfg.c₁ ∧
    cfg.c₂ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde B x p ∧
    noisyTRRadiusNext cfg (classicalTrustRegionRatio fTilde gTilde B x p) Δ < Δ ∧
    Δ < noisyTRRadiusNext cfg
      (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde B x p) Δ := by
  intro cfg εf εg L Δ f g fTilde gTilde B x p
  have hf : TauCeti.HasLipschitzGrad L f g := hasLipschitzGrad_diagQuadObj_fin2_ones
  have hnoise : IsNoisyOraclePair εf εg f fTilde g gTilde := by
    rw [isNoisyOraclePair_iff]
    refine ⟨by norm_num [εf], le_rfl, fun y ↦ ?_, fun y ↦ ?_⟩
    · dsimp only [fTilde]
      rw [add_sub_cancel_left]
      split_ifs <;> norm_num [εf]
    · dsimp only [gTilde]
      rw [sub_self, norm_zero]
  have hcd : IsCauchyDecrease B (gTilde x) Δ p :=
    isCauchyDecrease_cauchyPoint B (gTilde x) (by norm_num [Δ])
  have hg_eq : gTilde x = x := diagQuadGrad_fin2_ones x
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hBx : B x = x := diagQuadGrad_fin2_ones x
  have hcurv : Δ * ⟪gTilde x, B (gTilde x)⟫_ℝ < ‖gTilde x‖ ^ 3 := by
    rw [hg_eq, hBx, real_inner_self_eq_norm_sq, hx_norm]
    norm_num [Δ]
  have hp_eq : p = (-(1 / 1000 : ℝ)) • x := by
    have hne : gTilde x ≠ 0 := by rw [hg_eq]; exact norm_pos_iff.mp (by rw [hx_norm]; norm_num)
    dsimp only [p]
    rw [cauchyPoint_of_lt (by norm_num [Δ]) hne hcurv, hg_eq, hx_norm]
    norm_num [Δ]
  have hxp_eq : x + p = (999 / 1000 : ℝ) • x := by
    rw [hp_eq]
    module
  have hfx : f x = 1 / 2 := by
    have h := diagQuadObj_fin2_ones_single 1
    simpa [f, x] using h
  have hfxp : f (x + p) = (999 / 1000 : ℝ) ^ 2 / 2 := by
    rw [hxp_eq]
    exact diagQuadObj_fin2_ones_single (999 / 1000)
  have hfTx : fTilde x = 1 / 2 - 1 / 10 := by
    dsimp only [fTilde]
    rw [hfx, ite_eq_right_iff.mpr (by simp [x]; norm_num)]
    norm_num [εf]
  have hfTxp : fTilde (x + p) = (999 / 1000 : ℝ) ^ 2 / 2 + 1 / 10 := by
    dsimp only [fTilde]
    rw [hfxp, ite_eq_left_iff.mpr (by rw [hxp_eq]; simp [x]; norm_num)]
  have hden_eq : quadraticModel (fTilde x) (gTilde x) B 0 0 -
      quadraticModel (fTilde x) (gTilde x) B 0 p = 1999 / 2000000 := by
    rw [quadraticModel_self, quadraticModel_def, sub_zero, hg_eq, hp_eq, map_smul, hBx,
      inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      hx_norm]
    simp only [conj_trivial]
    ring_nf
  have hr : cfg.relaxConst = 4 := defaultNoisyTRParams_relaxConst
  have hcl_lt : classicalTrustRegionRatio fTilde gTilde B x p < cfg.c₁ := by
    rw [classicalTrustRegionRatio_def, hden_eq, hfTx, hfTxp]
    dsimp only [cfg]
    rw [defaultNoisyTRParams_def]
    norm_num
  have hno_gt : cfg.c₂ < noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde B x p := by
    rw [noisyTrustRegionRatio_def, hden_eq, hfTx, hfTxp, hr]
    dsimp only [cfg]
    rw [defaultNoisyTRParams_def]
    norm_num [εf]
  have hrad_lt : noisyTRRadiusNext cfg (classicalTrustRegionRatio fTilde gTilde B x p) Δ < Δ := by
    rw [noisyTRRadiusNext_of_lt hcl_lt]
    dsimp only [cfg]
    rw [defaultNoisyTRParams_def]
    norm_num [Δ]
  have hrad_gt : Δ < noisyTRRadiusNext cfg
      (noisyTrustRegionRatio cfg.relaxConst εf fTilde gTilde B x p) Δ := by
    rw [noisyTRRadiusNext_of_gt defaultNoisyTRParams_isAdmissible hno_gt]
    rw [defaultNoisyTRParams_def]
    norm_num [Δ]
  exact ⟨by norm_num [εf], by norm_num [Δ], hf, hnoise, hcd, hcl_lt, hno_gt, hrad_lt, hrad_gt⟩

end RatioContrast

/-! ### Errata counterexamples -/

section ErrataCounterexamples

/-- **Vacuity of strict Lipschitz gradient**: on any normed additive group `E`, no map `g : E → E`
can satisfy `∀ x y : E, ‖g x - g y‖ < L * ‖x - y‖` because both sides vanish at `x = y`. -/
theorem not_exists_strict_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    (g : E → E) (L : ℝ) : ¬ (∀ x y : E, ‖g x - g y‖ < L * ‖x - y‖) := by
  intro h
  have hx := h (0 : E) (0 : E)
  simp at hx

/-- **Off-diagonal strictness failure**: on `EuclideanSpace ℝ (Fin 2)`,
`(diagQuadObj ![1, 1], diagQuadGrad ![1, 1])` has `1`-Lipschitz gradient, yet even the off-diagonal
strict bound `∀ x y, x ≠ y → ‖g x - g y‖ < 1 * ‖x - y‖` fails. -/
theorem exists_hasLipschitzGrad_not_strict :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := diagQuadObj ![1, 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := diagQuadGrad ![1, 1]
    TauCeti.HasLipschitzGrad 1 f g ∧
      ¬ (∀ x y : EuclideanSpace ℝ (Fin 2), x ≠ y → ‖g x - g y‖ < 1 * ‖x - y‖) := by
  intro f g
  refine ⟨hasLipschitzGrad_diagQuadObj_fin2_ones, fun h ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hne : e₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [e₀] at hcoord
  have hstrict := h e₀ 0 hne
  have hg0 : diagQuadGrad ![1, 1] (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext i
    simp [diagQuadGrad_apply]
  dsimp only [g] at hstrict
  rw [diagQuadGrad_fin2_ones, hg0, sub_zero, one_mul] at hstrict
  exact lt_irrefl ‖e₀‖ hstrict

/-- **2D stalling counterexample when `c₀ = c₁`**: on `EuclideanSpace ℝ (Fin 2)` with
`f = diagQuadObj ![1, 1]`, `εg = 1 > 0`, `c₀ = c₁ = 1 / 4`, `B k = 0`, and
`x k = 100 • EuclideanSpace.single 0 1`, all standing assumptions hold while `x k ∉ criticalRegion₁`
for every `k : ℕ`. -/
theorem exists_euclidean_fin2_c₀_eq_c₁_stall :
    let cfg : NoisyTrustRegionParams := { c₀ := 1 / 4, c₁ := 1 / 4, c₂ := 1 / 2, ν := 2 }
    let L : ℝ := 1
    let L_B : ℝ := 1
    let εf : ℝ := 0
    let εg : ℝ := 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := diagQuadObj ![1, 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := diagQuadGrad ![1, 1]
    let B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (100 : ℝ) • EuclideanSpace.single 0 1
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (-150 : ℝ) • EuclideanSpace.single 0 1
    let Δ : ℕ → ℝ := fun _ ↦ 150
    TauCeti.HasLipschitzGrad L f g ∧
    IsNoisyOraclePair εf εg f f g g ∧
    (∀ k : ℕ, ‖B k‖ < L_B) ∧
    cfg.IsAdmissible ∧
    cfg.c₀ = cfg.c₁ ∧
    IsNoisyTrustRegionRun cfg εf f g B x p Δ ∧
    BddBelow (Set.range fun k ↦ f (x k)) ∧
    (0 < εf ∨ 0 < εg) ∧
    ∀ k : ℕ, x k ∉ criticalRegion₁ cfg εf εg L_B L g := by
  intro cfg L L_B εf εg f g B x p Δ
  have hf : TauCeti.HasLipschitzGrad L f g := hasLipschitzGrad_diagQuadObj_fin2_ones
  have hnoise : IsNoisyOraclePair εf εg f f g g := by
    rw [isNoisyOraclePair_iff]
    exact ⟨le_rfl, zero_le_one, fun _ ↦ by simp [εf], fun _ ↦ by simp [εg]⟩
  have hcfg : cfg.IsAdmissible := by
    rw [NoisyTrustRegionParams.isAdmissible_iff]
    norm_num [cfg]
  have hr : cfg.relaxConst = 4 := by
    rw [NoisyTrustRegionParams.relaxConst_def]
    norm_num [cfg]
  have hrat : ∀ k : ℕ,
      noisyTrustRegionRatio cfg.relaxConst εf f g (B k) (x k) (p k) = 1 / 4 := fun k ↦ by
    have hfx : f (x k) = 5000 := by
      rw [show f (x k) = diagQuadObj ![1, 1] ((100 : ℝ) • EuclideanSpace.single 0 1) from rfl,
        diagQuadObj_fin2_ones_single]
      norm_num
    have hfxp : f (x k + p k) = 1250 := by
      have hadd : x k + p k = (-50 : ℝ) • EuclideanSpace.single 0 1 := by
        dsimp only [x, p]
        module
      rw [hadd]
      change diagQuadObj ![1, 1] ((-50 : ℝ) • EuclideanSpace.single 0 1) = 1250
      rw [diagQuadObj_fin2_ones_single]
      norm_num
    have hgx : g (x k) = (100 : ℝ) • EuclideanSpace.single 0 1 := diagQuadGrad_fin2_ones (x k)
    have hden : quadraticModel (f (x k)) (g (x k)) (B k) 0 0 -
        quadraticModel (f (x k)) (g (x k)) (B k) 0 (p k) = 15000 := by
      rw [quadraticModel_self, quadraticModel_def, sub_zero, hgx]
      simp only [B, zero_apply, inner_zero_right, mul_zero, add_zero]
      dsimp only [p]
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, PiLp.norm_single]
      simp only [conj_trivial, norm_one, one_pow, mul_one]
      norm_num
    rw [noisyTrustRegionRatio_def, mul_zero, add_zero, add_zero, hden, hfx, hfxp]
    norm_num
  have hrun : IsNoisyTrustRegionRun cfg εf f g B x p Δ := by
    rw [isNoisyTrustRegionRun_iff]
    refine ⟨by norm_num [Δ], fun k ↦ ⟨?_, ?_, ?_⟩⟩
    · have hgx : g (x k) = (100 : ℝ) • EuclideanSpace.single 0 1 := diagQuadGrad_fin2_ones (x k)
      have hgx_norm : ‖g (x k)‖ = 100 := by
        rw [hgx, norm_smul_single_one]
        norm_num
      have hgx_ne : g (x k) ≠ 0 := norm_pos_iff.mp (by rw [hgx_norm]; norm_num)
      have hcurv : Δ k * ⟪g (x k), B k (g (x k))⟫_ℝ < ‖g (x k)‖ ^ 3 := by
        simp only [B, zero_apply, inner_zero_right, mul_zero, hgx_norm]
        norm_num
      have hcp : cauchyPoint (B k) (g (x k)) (Δ k) = p k := by
        rw [cauchyPoint_of_lt (by norm_num [Δ]) hgx_ne hcurv, hgx_norm, hgx]
        dsimp only [p, Δ]
        module
      rw [← hcp]
      exact isCauchyDecrease_cauchyPoint (B k) (g (x k)) (by norm_num [Δ])
    · rw [hrat k, noisyTRRadiusNext_of_mem ⟨by norm_num [cfg], by norm_num [cfg]⟩]
    · rw [hrat k, noisyTRPointNext_of_le (by norm_num [cfg])]
  have hnot_mem : ∀ k : ℕ, x k ∉ criticalRegion₁ cfg εf εg L_B L g := fun k ↦ by
    dsimp only [g]
    rw [mem_criticalRegion₁_iff, trBeta_zero_εf, hr, diagQuadGrad_fin2_ones,
      norm_smul_single_one]
    norm_num [εg]
  exact ⟨hf, hnoise, fun _ ↦ by rw [norm_zero]; exact zero_lt_one,
    hcfg, rfl, hrun,
    ⟨5000, fun _ ⟨k, hk⟩ ↦ by
      rw [← hk]
      change 5000 ≤ diagQuadObj ![1, 1] ((100 : ℝ) • EuclideanSpace.single 0 1)
      rw [diagQuadObj_fin2_ones_single]
      norm_num⟩,
    Or.inr zero_lt_one, hnot_mem⟩

/-- **2D zero-noise counterexample to finite-time critical-region visitation**: on
`EuclideanSpace ℝ (Fin 2)` with `defaultNoisyTRParams` (`c₀ < c₁`), `εf = 0`, `εg = 0`,
`f = diagQuadObj ![1, 1]`, `B k = 2 • id`, `x₀ = EuclideanSpace.single 0 1`, `Δ₀ = 1`, and
constructive Cauchy rollout `noisyTRIter`, every iterate satisfies `x k = (1 / 2 : ℝ) ^ k • x₀`
and `x k ∉ criticalRegion₁` for all `k : ℕ`. -/
theorem exists_euclidean_fin2_zero_noise_never_visits_C₁ :
    let cfg := defaultNoisyTRParams
    let L : ℝ := 1
    let L_B : ℝ := 3
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := diagQuadObj ![1, 1]
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := diagQuadGrad ![1, 1]
    let B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let solve : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun k y d ↦ cauchyPoint (B k) (g y) d
    let x := noisyTRPoint cfg 0 f g B solve x₀ 1
    let p := noisyTRStep cfg 0 f g B solve x₀ 1
    let Δ := noisyTRRadius cfg 0 f g B solve x₀ 1
    TauCeti.HasLipschitzGrad L f g ∧
    IsNoisyOraclePair 0 0 f f g g ∧
    (∀ k : ℕ, ‖B k‖ < L_B) ∧
    cfg.IsAdmissible ∧
    cfg.c₀ < cfg.c₁ ∧
    IsNoisyTrustRegionRun cfg 0 f g B x p Δ ∧
    BddBelow (Set.range fun k ↦ f (x k)) ∧
    (∀ k : ℕ, x k = (1 / 2 : ℝ) ^ k • x₀) ∧
    ∀ k : ℕ, x k ∉ criticalRegion₁ cfg 0 0 L_B L g := by
  intro cfg L L_B f g B x₀ solve x p Δ
  have hcfg : cfg.IsAdmissible := defaultNoisyTRParams_isAdmissible
  have hrun : IsNoisyTrustRegionRun cfg 0 f g B x p Δ :=
    isNoisyTrustRegionRun_cauchyRollout hcfg 0 f g B x₀ zero_lt_one
  have htraj : ∀ k : ℕ, x k = (1 / 2 : ℝ) ^ k • x₀ ∧ Δ k = (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · dsimp only [x]
        rw [noisyTRPoint_zero, pow_zero, one_smul]
      · simp [Δ]
    | succ k ih =>
      obtain ⟨ihx, ihΔ⟩ := ih
      let c : ℝ := (1 / 2 : ℝ) ^ k
      have hc_pos : 0 < c := by positivity
      have hc_le : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hxk : x k = c • x₀ := ihx
      have hgx : g (x k) = c • x₀ := by
        rw [hxk]
        exact diagQuadGrad_fin2_ones (c • x₀)
      have hgx_norm : ‖g (x k)‖ = c := by
        rw [hgx, norm_smul_single_one, abs_of_pos hc_pos]
      have hgx_ne : g (x k) ≠ 0 := norm_pos_iff.mp (by rw [hgx_norm]; exact hc_pos)
      have hBg : B k (g (x k)) = (2 : ℝ) • g (x k) := rfl
      have hκ : ⟪g (x k), B k (g (x k))⟫_ℝ = 2 * c ^ 2 := by
        rw [hBg, inner_smul_right, real_inner_self_eq_norm_sq, hgx_norm]
      have hcurv : ‖g (x k)‖ ^ 3 ≤ Δ k * ⟪g (x k), B k (g (x k))⟫_ℝ := by
        rw [hgx_norm, ihΔ, hκ]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [sq_nonneg c]
      have hp_eq : p k = (-(c / 2)) • x₀ := by
        dsimp only [p]
        rw [noisyTRStep_def]
        dsimp only [solve]
        change cauchyPoint (B k) (g (x k)) (Δ k) = (-(c / 2)) • x₀
        rw [cauchyPoint_of_le (hrun.radius_pos hcfg k) hgx_ne hcurv, hgx_norm, hκ, hgx]
        have hcoeff : -((c ^ 2) / (2 * c ^ 2)) * c = -(c / 2) := by
          field_simp [hc_pos.ne']
        rw [smul_smul, hcoeff]
      have hxp_eq : x k + p k = (c / 2) • x₀ := by
        rw [hxk, hp_eq]
        module
      have hfx : f (x k) = c ^ 2 / 2 := by
        rw [hxk]
        exact diagQuadObj_fin2_ones_single c
      have hfxp : f (x k + p k) = (c / 2) ^ 2 / 2 := by
        rw [hxp_eq]
        exact diagQuadObj_fin2_ones_single (c / 2)
      have hden_eq : quadraticModel (f (x k)) (g (x k)) (B k) 0 0 -
          quadraticModel (f (x k)) (g (x k)) (B k) 0 (p k) = c ^ 2 / 4 := by
        rw [quadraticModel_self, quadraticModel_def, sub_zero, hgx, hp_eq]
        have hBp : B k ((-(c / 2)) • x₀) = (-c) • x₀ := by
          change (2 : ℝ) • ((-(c / 2)) • x₀) = (-c) • x₀
          module
        rw [hBp, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, show ‖x₀‖ = 1 by simp [x₀]]
        simp only [conj_trivial]
        ring
      have hrat : noisyTrustRegionRatio cfg.relaxConst 0 f g (B k) (x k) (p k) = 3 / 2 := by
        rw [noisyTrustRegionRatio_def, mul_zero, add_zero, add_zero, hden_eq, hfx, hfxp]
        field_simp [hc_pos.ne']
        ring
      refine ⟨?_, ?_⟩
      · rw [hrun.point_succ_eq k, hrat, noisyTRPointNext_of_gt (by
            dsimp only [cfg]; rw [defaultNoisyTRParams_def]; norm_num), hxp_eq, pow_succ]
        simp only [c]
        ring_nf
      · rw [hrun.radius_succ_eq k, hrat, noisyTRRadiusNext_of_gt hcfg (by
            dsimp only [cfg]; rw [defaultNoisyTRParams_def]; norm_num), ihΔ]
        dsimp only [cfg]
        rw [defaultNoisyTRParams_def]
        simp only [pow_succ']
  have hf : TauCeti.HasLipschitzGrad L f g := hasLipschitzGrad_diagQuadObj_fin2_ones
  have hnoise : IsNoisyOraclePair 0 0 f f g g := by
    rw [isNoisyOraclePair_iff]
    exact ⟨le_rfl, le_rfl, fun _ ↦ by rw [sub_self, abs_zero],
      fun _ ↦ by rw [sub_self, norm_zero]⟩
  have hB : ∀ k : ℕ, ‖B k‖ < L_B := fun k ↦ by
    have hnorm : ‖B k‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound (B k) zero_le_two fun v ↦ by
      dsimp only [B]
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg zero_le_two]
      exact le_rfl
    linarith
  have hc₀₁ : cfg.c₀ < cfg.c₁ := defaultNoisyTRParams_c₀_lt_c₁
  have hlow : BddBelow (Set.range fun k ↦ f (x k)) :=
    ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ diagQuadObj_nonneg (fun i ↦ by fin_cases i <;> norm_num) (x k)⟩
  have hnot : ∀ k : ℕ, x k ∉ criticalRegion₁ cfg 0 0 L_B L g := fun k ↦ by
    rw [criticalRegion₁_zero_noise]
    simp only [Set.mem_ofPred_eq, not_le]
    dsimp only [g]
    rw [diagQuadGrad_fin2_ones, (htraj k).1, norm_smul_single_one,
      abs_of_pos (by positivity)]
    positivity
  exact ⟨hf, hnoise, hB, hcfg, hc₀₁, hrun, hlow, fun k ↦ (htraj k).1, hnot⟩

/-- **Critical-region gradient bound counterexample**: on `EuclideanSpace ℝ (Fin 2)` with
`defaultNoisyTRParams` (`r = 4`), `εf = 0`, `εg = 1`, `L = 1`, `L_B = 1`, and
`g = diagQuadGrad ![1, 1]`, the point `x = 6 • EuclideanSpace.single 0 1` lies in
`criticalRegion₁` (`‖g x‖ = 6 ≤ 7`) yet violates `(r + 1) * εg + trGamma cfg 0 1 1 1 (1 / 2) =
11 / 2 < ‖g x‖`. -/
theorem exists_mem_criticalRegion₁_grad_gt_add_trGamma :
    let cfg := defaultNoisyTRParams
    let εf : ℝ := 0
    let εg : ℝ := 1
    let L : ℝ := 1
    let L_B : ℝ := 1
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := diagQuadGrad ![1, 1]
    let x : EuclideanSpace ℝ (Fin 2) := (6 : ℝ) • EuclideanSpace.single 0 1
    x ∈ criticalRegion₁ cfg εf εg L_B L g ∧
      (cfg.relaxConst + 1) * εg + trGamma cfg εf εg L_B L (εg / 2) = 11 / 2 ∧
      (cfg.relaxConst + 1) * εg + trGamma cfg εf εg L_B L (εg / 2) < ‖g x‖ := by
  intro cfg εf εg L L_B g x
  have hr : cfg.relaxConst = 4 := defaultNoisyTRParams_relaxConst
  have hgx : ‖g x‖ = 6 := by
    dsimp only [g, x]
    rw [diagQuadGrad_fin2_ones, norm_smul_single_one]
    norm_num
  have hbeta : trBeta cfg 0 1 1 1 = 4 := by
    rw [trBeta_zero_εf, hr]
    norm_num
  have heta : trEta cfg 0 1 1 1 = 0 := by
    rw [trEta_def, hbeta, hr]
    norm_num
  have hgam : trGamma cfg 0 1 1 1 (1 / 2) = 1 / 2 := by
    rw [trGamma_def, heta]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_criticalRegion₁_iff, hgx, hbeta, hr]
    norm_num
  · rw [hr, show (1 : ℝ) / 2 = 1 / 2 from rfl, hgam]
    norm_num
  · rw [hgx, hr, hgam]
    norm_num

/-- **Zero gradient-noise boundary collapse when `εg = 0` and `εf > 0`**:
for `defaultNoisyTRParams`, `εf = 1`, `εg = 0`, `L_B = 1`, `L = 1`, and `μ = εg / 2 = 0`, we have
`0 < εf` and `0 < trEta`, yet both `trEta + r * εg + (1 / 2) * r * εg = r * εg + trEta + μ` (not
strictly `>`) and `(c₀ / (2 * ν * r * M)) * (μ * trBeta + μ ^ 2) = 0` (not `> 0`). -/
theorem exists_zero_gradNoise_pos_funcNoise_mu_zero :
    let cfg := defaultNoisyTRParams
    let εf : ℝ := 1
    let εg : ℝ := 0
    let L_B : ℝ := 1
    let L : ℝ := 1
    let μ : ℝ := εg / 2
    0 < εf ∧
    0 < trEta cfg εf εg L_B L ∧
    trEta cfg εf εg L_B L + cfg.relaxConst * εg + (1 / 2 : ℝ) * cfg.relaxConst * εg =
      cfg.relaxConst * εg + trEta cfg εf εg L_B L + μ ∧
    ¬ (cfg.relaxConst * εg + trEta cfg εf εg L_B L + μ <
      trEta cfg εf εg L_B L + cfg.relaxConst * εg + (1 / 2 : ℝ) * cfg.relaxConst * εg) ∧
    (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
        (μ * trBeta cfg εf εg L_B L + μ ^ 2) = 0 ∧
    ¬ (0 < (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst L_B L)) *
        (μ * trBeta cfg εf εg L_B L + μ ^ 2)) := by
  intro cfg εf εg L_B L μ
  have heta_pos : 0 < trEta cfg 1 0 1 1 :=
    trEta_pos_of_εf_pos defaultNoisyTRParams_isAdmissible zero_lt_one 0 zero_lt_one zero_le_one
  have heq1 :
      trEta cfg 1 0 1 1 + cfg.relaxConst * 0 + (1 / 2 : ℝ) * cfg.relaxConst * 0 =
        cfg.relaxConst * 0 + trEta cfg 1 0 1 1 + (0 : ℝ) / 2 := by
    ring
  have heq2 :
      (cfg.c₀ / (2 * cfg.ν * cfg.relaxConst * modelErrorConst 1 1)) *
          (((0 : ℝ) / 2) * trBeta cfg 1 0 1 1 + ((0 : ℝ) / 2) ^ 2) = 0 := by
    ring
  exact ⟨zero_lt_one, heta_pos, heq1, by rw [heq1]; exact lt_irrefl _,
    heq2, by rw [heq2]; exact lt_irrefl _⟩

end ErrataCounterexamples

end Papers.arxiv_2201_00973

end
