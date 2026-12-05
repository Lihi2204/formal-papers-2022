module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.KonnoKuroda

import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Operator-Norm and Strong Limits of the Scaled Birman–Schwinger Inverse `F_ε^(λ)`

Formalization of Proposition 3.5 of `arXiv:2209.07207` (`v1`) under
standard Lean axioms:

* Proposition 3.5(i): `tendsto_opFeps_zero_of_le_two` — operator-norm convergence `F_ε^(λ) → 0` in
  the non-resonant regime `σ ∈ [0, 2]`.
* Proposition 3.5(ii): `tendsto_opFeps_resonance` — rank-one operator-norm limit
  `F_ε^(λ) → (η'(0) - (√λ / (4π)) ‖⟪v, φ⟫‖²)⁻¹ |φ⟩⟨sign(V) φ|` in the zero-energy resonant regime
  `σ = 2`.
* Proposition 3.5(iii): `tendsto_opFeps_zero_of_gt_two` — eventual invertibility, uniform
  operator-norm bound, and strong convergence `F_ε^(λ) → 0` on `L²(ℝ³)` for `σ ∈ (2, 3]` and
  `V > 0` almost everywhere.

## Formalization Notes

* In Proposition 3.5(ii) (`main.tex`, line 603), the scalar
  denominator is written with `\big(\int_{\mathbb{R}^3} v\phi\,dx\big)^2` assuming real-valued
  `\phi`. For general complex `\phi \in L^2(\mathbb{R}^3)` normalized by
  `\int \mathrm{sign}(V)|\phi|^2 = -1`, `|\phi\rangle\langle\mathrm{sign}(V)\phi|` pairs
  conjugate-linearly on the right, yielding `‖⟪potSqrtL2 V hV_int, φ⟫_ℂ‖ ^ 2`, matching
  `\alpha = -\eta'(0)/|\int V\psi|^2` in Theorem 3.1(ii).
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology FourierTransform
open scoped BesselPotentialSpace ComplexConjugate Distributions ENNReal InnerProductSpace
  LinearPMap Laplacian NNReal Real SchwartzMap

theorem IsScalingDistortion.tendsto_nhdsGT_zero {η : ℝ → ℝ} (hη : IsScalingDistortion η) :
    Tendsto η (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨_, _, hη0, _⟩ := (isScalingDistortion_iff η).mp hη
  have hd := (hη.hasDerivWithinAt_zero.mono_of_mem_nhdsWithin
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun s hs ↦ ⟨hs.1.le, hs.2⟩)).continuousWithinAt
  rwa [ContinuousWithinAt, hη0] at hd

private theorem exists_le_of_isScalingDistortion {η : ℝ → ℝ} (hη : IsScalingDistortion η) :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, η s ≤ M := by
  obtain ⟨hη_cd, _, _, _⟩ := (isScalingDistortion_iff η).mp hη
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cd.continuousOn
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun s hs ↦
    (le_abs_self (η s)).trans ((Real.norm_eq_abs _ ▸ hC s hs).trans (le_max_left C 1))⟩

theorem integrable_of_integrable_one_add_norm_mul {V : R3 → ℝ}
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume) :
    Integrable V MeasureTheory.volume := by
  have hc : Continuous (fun x : R3 ↦ (1 + ‖x‖)⁻¹) :=
    Continuous.inv₀ (continuous_const.add continuous_norm) fun _ ↦ by positivity
  have hm : AEStronglyMeasurable V MeasureTheory.volume :=
    (hc.aestronglyMeasurable.mul hV_w.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.mul_apply]; field_simp [(by positivity : (1 : ℝ) + ‖x‖ ≠ 0)])
  refine hV_w.norm.mono' hm (ae_of_all _ fun x ↦ ?_)
  calc |V x| ≤ (1 + ‖x‖) * |V x| := by nlinarith [norm_nonneg x, abs_nonneg (V x)]
    _ = ‖(1 + ‖x‖) * V x‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 + ‖x‖)]

private theorem tendsto_max_zero_nhdsGT :
    Tendsto (fun ε : ℝ ↦ max ε 0) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h := ((continuous_id.max (continuous_const (y := (0 : ℝ)))).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [id_eq, max_self] at h

private theorem tendsto_max_rpow_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun ε : ℝ ↦ max ε 0 ^ q) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h := ((Real.continuous_rpow_const hq.le).tendsto (0 : ℝ)).comp tendsto_max_zero_nhdsGT
  rw [Real.zero_rpow hq.ne'] at h
  exact h.congr fun _ ↦ rfl

private theorem tendsto_birmanSchwingerOp_eps_sq {V : R3 → ℝ} (hV : MemRealRollnik V)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity))
      (𝓝[>] 0) (𝓝 (birmanSchwingerOp V hV 0 le_rfl)) := by
  have h0_nhds : Tendsto (fun ε : ℝ ↦ max ε 0 ^ 2 * lam) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_max_zero_nhdsGT.pow 2).mul_const lam
  have h0 : Tendsto (fun ε : ℝ ↦ max ε 0 ^ 2 * lam) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0_nhds
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [Set.mem_Ioi, max_eq_left hε.le]; positivity)
  refine ((tendsto_birmanSchwingerOp_zero hV).comp h0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
  have hm : max (max ε 0 ^ 2 * lam) 0 = max ε 0 ^ 2 * lam := max_eq_left (by positivity)
  dsimp only [Function.comp_apply]
  exact (birmanSchwingerOp V hV _ _).ext fun g ↦ by simp [hm]

/-- **Proposition 3.5(i)**: in the non-resonant regime `σ ∈ [0, 2]`,
`1 + ε^{2 - σ} η(ε) u(-\Delta + ε²λ)⁻¹v` is eventually invertible and `F_ε^(λ) → 0` in operator
norm as `ε → 0+`. -/
theorem tendsto_opFeps_zero_of_le_two {V : R3 → ℝ} (hV : MemRealRollnik V)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {σ : ℝ} (_hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2)
    (hnonres : σ = 2 → ∀ φ : L2R3, birmanSchwingerOp V hV 0 le_rfl φ = -φ → φ = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0,
      IsUnit ((1 : L2R3 →L[ℂ] L2R3) + ((max ε 0 ^ (2 - σ) * η ε : ℝ) : ℂ) •
        birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity))) ∧
      Tendsto (opFeps η σ V hV lam hlam.le) (𝓝[>] 0) (𝓝 0) := by
  let T (ε : ℝ) : L2R3 →L[ℂ] L2R3 := (1 : L2R3 →L[ℂ] L2R3) +
    ((max ε 0 ^ (2 - σ) * η ε : ℝ) : ℂ) •
      birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity)
  have hB := tendsto_birmanSchwingerOp_eps_sq hV hlam
  have hT_lim : ∃ T₀ : L2R3 →L[ℂ] L2R3, IsUnit T₀ ∧ Tendsto T (𝓝[>] 0) (𝓝 T₀) := by
    rcases hσ2.lt_or_eq with hlt | rfl
    · refine ⟨1, isUnit_one, ?_⟩
      have hr : Tendsto (fun ε : ℝ ↦ max ε 0 ^ (2 - σ) * η ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_max_rpow_zero (by linarith : 0 < 2 - σ)).mul hη.tendsto_nhdsGT_zero
      have hsc : Tendsto (fun ε : ℝ ↦ ((max ε 0 ^ (2 - σ) * η ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        ((Complex.continuous_ofReal.tendsto 0).comp hr).congr fun _ ↦ rfl
      have hadd := (tendsto_const_nhds (x := (1 : L2R3 →L[ℂ] L2R3))).add (hsc.smul hB)
      simpa only [zero_smul, add_zero] using hadd
    · refine ⟨1 + birmanSchwingerOp V hV 0 le_rfl,
        isUnit_one_add_of_isCompactOperator (isCompactOperator_birmanSchwingerOp hV le_rfl)
          fun φ hφ ↦ hnonres rfl φ (eq_neg_of_add_eq_zero_right hφ), ?_⟩
      have hr : Tendsto (fun ε : ℝ ↦ max ε 0 ^ (2 - (2 : ℝ)) * η ε) (𝓝[>] 0) (𝓝 1) := by
        simpa [sub_self, Real.rpow_zero] using hη.tendsto_nhdsGT_zero
      have hsc : Tendsto (fun ε : ℝ ↦ ((max ε 0 ^ (2 - (2 : ℝ)) * η ε : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 1) :=
        ((Complex.continuous_ofReal.tendsto 1).comp hr).congr fun _ ↦ rfl
      have hadd := (tendsto_const_nhds (x := (1 : L2R3 →L[ℂ] L2R3))).add (hsc.smul hB)
      simpa only [one_smul] using hadd
  obtain ⟨T₀, ⟨u₀, rfl⟩, hT_tend⟩ := hT_lim
  refine ⟨eventually_isUnit_of_tendsto u₀.isUnit hT_tend, ?_⟩
  have hinv : Tendsto (fun ε : ℝ ↦ Ring.inverse (T ε)) (𝓝[>] 0)
      (𝓝 (Ring.inverse (u₀ : L2R3 →L[ℂ] L2R3))) :=
    ((NormedRing.inverse_continuousAt u₀).tendsto.comp hT_tend).congr fun _ ↦ rfl
  have hr3 : Tendsto (fun ε : ℝ ↦ max ε 0 ^ (3 - σ) * η ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_max_rpow_zero (by linarith : 0 < 3 - σ)).mul hη.tendsto_nhdsGT_zero
  have hsc3 : Tendsto (fun ε : ℝ ↦ ((max ε 0 ^ (3 - σ) * η ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp hr3).congr fun _ ↦ rfl
  have hsm := hsc3.smul hinv
  rw [zero_smul] at hsm
  exact hsm.congr fun _ ↦ rfl

private theorem block_proj_inverse {R : Type*} [Ring R] [Algebra ℂ R] {P Q Δ₀ : R} {κ : ℂ}
    (hκ : κ ≠ 0) (hPQ_sum : Q + P = 1) (hPP : P * P = P) (hQQ : Q * Q = Q) (hPQ : P * Q = 0)
    (hQP : Q * P = 0) (hPΔP : P * Δ₀ * P = -(κ • P)) :
    let W₀ := Q + Δ₀ * P
    let W₀_inv := Q - κ⁻¹ • P + κ⁻¹ • (Q * Δ₀ * P)
    W₀ * W₀_inv = 1 ∧ W₀_inv * W₀ = 1 ∧ P * W₀_inv = -(κ⁻¹ • P) := by
  intro W₀ W₀_inv
  have hQP_add : P + Q = 1 := by rw [add_comm]; exact hPQ_sum
  have hW₀_eq : W₀ = Q - κ • P + Q * Δ₀ * P := by
    have hd : Δ₀ * P = -(κ • P) + Q * Δ₀ * P := by
      calc Δ₀ * P = (P + Q) * (Δ₀ * P) := by rw [hQP_add, one_mul]
        _ = P * Δ₀ * P + Q * Δ₀ * P := by rw [add_mul, ← mul_assoc, ← mul_assoc]
        _ = -(κ • P) + Q * Δ₀ * P := by rw [hPΔP]
    dsimp only [W₀]; rw [hd, sub_eq_add_neg, add_assoc]
  have hPW : P * W₀_inv = -(κ⁻¹ • P) := by
    dsimp only [W₀_inv]
    rw [mul_add, mul_sub, hPQ, zero_sub, mul_smul_comm, hPP, mul_smul_comm,
      ← mul_assoc P (Q * Δ₀) P, ← mul_assoc P Q Δ₀, hPQ, zero_mul, zero_mul, smul_zero, add_zero]
  have hQW : Q * W₀_inv = Q + κ⁻¹ • (Q * Δ₀ * P) := by
    dsimp only [W₀_inv]
    rw [mul_add, mul_sub, hQQ, mul_smul_comm, hQP, smul_zero, sub_zero, mul_smul_comm,
      ← mul_assoc Q (Q * Δ₀) P, ← mul_assoc Q Q Δ₀, hQQ]
  have hRW : (Q * Δ₀ * P) * W₀_inv = -(κ⁻¹ • (Q * Δ₀ * P)) := by
    dsimp only [W₀_inv]
    rw [mul_add, mul_sub, mul_assoc (Q * Δ₀) P Q, hPQ, mul_zero, zero_sub, mul_smul_comm,
      mul_assoc (Q * Δ₀) P P, hPP, mul_smul_comm, ← mul_assoc (Q * Δ₀ * P) (Q * Δ₀) P,
      ← mul_assoc (Q * Δ₀ * P) Q Δ₀, mul_assoc (Q * Δ₀) P Q, hPQ, mul_zero, zero_mul, zero_mul,
      smul_zero, add_zero]
  have h1 : W₀ * W₀_inv = 1 := by
    rw [hW₀_eq, add_mul, sub_mul, hQW, smul_mul_assoc, hPW, hRW, smul_neg, sub_neg_eq_add,
      smul_smul, mul_inv_cancel₀ hκ, one_smul]
    calc Q + κ⁻¹ • (Q * Δ₀ * P) + P + -(κ⁻¹ • (Q * Δ₀ * P))
        = Q + P + (κ⁻¹ • (Q * Δ₀ * P) + -(κ⁻¹ • (Q * Δ₀ * P))) := by abel
      _ = 1 := by rw [add_neg_cancel, add_zero, hPQ_sum]
  have hWQ : W₀_inv * Q = Q := by
    dsimp only [W₀_inv]
    rw [add_mul, sub_mul, hQQ, smul_mul_assoc, hPQ, smul_zero, sub_zero, smul_mul_assoc,
      mul_assoc (Q * Δ₀) P Q, hPQ, mul_zero, smul_zero, add_zero]
  have hWP : W₀_inv * P = -(κ⁻¹ • P) + κ⁻¹ • (Q * Δ₀ * P) := by
    dsimp only [W₀_inv]
    rw [add_mul, sub_mul, hQP, zero_sub, smul_mul_assoc, hPP, smul_mul_assoc,
      mul_assoc (Q * Δ₀) P P, hPP]
  have hWR : W₀_inv * (Q * Δ₀ * P) = Q * Δ₀ * P := by
    dsimp only [W₀_inv]
    rw [add_mul, sub_mul, ← mul_assoc Q (Q * Δ₀) P, ← mul_assoc Q Q Δ₀, hQQ, smul_mul_assoc,
      ← mul_assoc P (Q * Δ₀) P, ← mul_assoc P Q Δ₀, hPQ, zero_mul, zero_mul, smul_zero, sub_zero,
      smul_mul_assoc, ← mul_assoc (Q * Δ₀ * P) (Q * Δ₀) P, ← mul_assoc (Q * Δ₀ * P) Q Δ₀,
      mul_assoc (Q * Δ₀) P Q, hPQ, mul_zero, zero_mul, zero_mul, smul_zero, add_zero]
  have h2 : W₀_inv * W₀ = 1 := by
    rw [hW₀_eq, mul_add, mul_sub, mul_smul_comm, hWQ, hWP, hWR, smul_add, smul_neg, smul_smul,
      smul_smul, mul_inv_cancel₀ hκ, one_smul, one_smul]
    calc Q - (-P + Q * Δ₀ * P) + Q * Δ₀ * P
        = Q + P := by abel
      _ = 1 := hPQ_sum
  exact ⟨h1, h2, hPW⟩

private theorem resonance_ring_factorization {R : Type*} [Ring R] [Algebra ℂ R]
    {P Q B₀ R₀ Dop : R} {z : ℂ} (hz : z ≠ 0)
    (hQP_sum : Q + P = 1) (hPP : P * P = P) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hBP : B₀ * P = -P) (hPB : P * B₀ = -P)
    (hSR1 : (1 + B₀ * Q) * R₀ = 1) (hSR2 : R₀ * (1 + B₀ * Q) = 1)
    (hUu : IsUnit (Q + Dop * P + z • (Dop * (Q * R₀)))) :
    IsUnit ((1 + B₀) + z • Dop) ∧
      z • Ring.inverse ((1 + B₀) + z • Dop) =
        (z • (Q * R₀) + P) * Ring.inverse (Q + Dop * P + z • (Dop * (Q * R₀))) := by
  let S₀ : R := 1 + B₀ * Q
  have hSP : S₀ * P = P := by
    dsimp only [S₀]; rw [add_mul, one_mul, mul_assoc, hQP, mul_zero, add_zero]
  have hRP : R₀ * P = P := by
    calc R₀ * P = R₀ * (S₀ * P) := by rw [hSP]
      _ = (R₀ * S₀) * P := (mul_assoc _ _ _).symm
      _ = P := by rw [hSR2, one_mul]
  have h1BQR : (1 + B₀) * (Q * R₀) = Q := by
    have h1 : B₀ * Q = Q * B₀ * Q := by
      calc B₀ * Q = (P + Q) * (B₀ * Q) := by rw [add_comm, hQP_sum, one_mul]
        _ = Q * B₀ * Q := by
            rw [add_mul, ← mul_assoc P, hPB, neg_mul, hPQ, neg_zero, zero_add, ← mul_assoc]
    have hBSQ : (1 + B₀) * Q = Q * S₀ := by
      dsimp only [S₀]; rw [add_mul, one_mul, mul_add, mul_one, ← mul_assoc Q B₀ Q, ← h1]
    rw [← mul_assoc, hBSQ, mul_assoc, hSR1, mul_one]
  let Mz : R := Q * R₀ + z⁻¹ • P
  let Nz : R := Q * S₀ + z • P
  have hQRQ : Q * R₀ * Q = Q * R₀ := by
    have hQ : Q = 1 - P := eq_sub_of_add_eq hQP_sum
    calc Q * R₀ * Q = Q * R₀ * (1 - P) := by rw [← hQ]
      _ = Q * R₀ - Q * (R₀ * P) := by rw [mul_sub, mul_one, mul_assoc]
      _ = Q * R₀ := by rw [hRP, hQP, sub_zero]
  have hQSQ : Q * S₀ * Q = Q * S₀ := by
    have hQ : Q = 1 - P := eq_sub_of_add_eq hQP_sum
    calc Q * S₀ * Q = Q * S₀ * (1 - P) := by rw [← hQ]
      _ = Q * S₀ - Q * (S₀ * P) := by rw [mul_sub, mul_one, mul_assoc]
      _ = Q * S₀ := by rw [hSP, hQP, sub_zero]
  have hMN : Mz * Nz = 1 := by
    dsimp only [Mz, Nz]
    rw [add_mul, mul_add (Q * R₀), mul_add (z⁻¹ • P), ← mul_assoc (Q * R₀) Q S₀, hQRQ,
      mul_assoc Q R₀ S₀, hSR2, mul_one, mul_smul_comm, mul_assoc Q R₀ P, hRP, hQP, smul_zero,
      add_zero, smul_mul_assoc, ← mul_assoc P Q S₀, hPQ, zero_mul, smul_zero, zero_add,
      smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hz, one_smul, hPP, hQP_sum]
  have hNM : Nz * Mz = 1 := by
    dsimp only [Nz, Mz]
    rw [add_mul, mul_add (Q * S₀), mul_add (z • P), ← mul_assoc (Q * S₀) Q R₀, hQSQ,
      mul_assoc Q S₀ R₀, hSR1, mul_one, mul_smul_comm, mul_assoc Q S₀ P, hSP, hQP, smul_zero,
      add_zero, smul_mul_assoc, ← mul_assoc P Q R₀, hPQ, zero_mul, smul_zero, zero_add,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz, one_smul, hPP, hQP_sum]
  let Uz : R := Q + Dop * P + z • (Dop * (Q * R₀))
  have hTM : ((1 + B₀) + z • Dop) * Mz = Uz := by
    have h1BP : (1 + B₀) * P = 0 := by rw [add_mul, one_mul, hBP, add_neg_cancel]
    dsimp only [Mz, Uz]
    rw [add_mul, mul_add (1 + B₀), mul_add (z • Dop), h1BQR, mul_smul_comm, h1BP, smul_zero,
      add_zero, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz,
      one_smul]
    abel
  have hT_UN : (1 + B₀) + z • Dop = Uz * Nz := by rw [← hTM, mul_assoc, hMN, mul_one]
  let uN : Rˣ := ⟨Nz, Mz, hNM, hMN⟩
  obtain ⟨uU, huU⟩ := hUu
  have huU' : (uU : R) = Uz := huU
  have hTu : IsUnit ((1 + B₀) + z • Dop) := by
    rw [hT_UN, ← huU']; exact uU.isUnit.mul uN.isUnit
  refine ⟨hTu, ?_⟩
  have hT_inv : Ring.inverse ((1 + B₀) + z • Dop) = Mz * Ring.inverse Uz := by
    rw [hT_UN, ← huU']
    change Ring.inverse (↑(uU * uN) : R) = Mz * Ring.inverse (uU : R)
    rw [Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev]; rfl
  rw [hT_inv, ← smul_mul_assoc]
  congr 1; dsimp only [Mz]; rw [smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul]

private theorem resonance_proj_identities {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ)
    (hnorm : ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1) :
    let J := potSignCLM V hV.aestronglyMeasurable
    let B₀ := birmanSchwingerOp V hV 0 le_rfl
    let P := -ketBra φ (J φ)
    let Q := (1 : L2R3 →L[ℂ] L2R3) - P
    P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ B₀ * P = -P ∧ P * B₀ = -P ∧
      IsUnit (1 + B₀ * Q) ∧
      P * ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int) * P =
        -(((‖⟪potSqrtL2 V hV_int, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • P) := by
  intro J B₀ P Q
  have hJφ : ⟪J φ, φ⟫_ℂ = -1 := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_potSignCLM V hV.aestronglyMeasurable) φ φ
    exact hsym.trans hnorm
  have hPφ : P φ = φ := by simp [P, hJφ]
  have hPP : P * P = P := by
    ext x : 1; simp [mul_apply_eq_comp, P, ketBra_apply, map_smul, hJφ]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hPP]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hPP]
  have hQQ : Q * Q = Q := by rw [sub_mul, one_mul, hPQ, sub_zero]
  have hBP : B₀ * P = -P := by
    ext x : 1
    change B₀ (-ketBra φ (J φ) x) = -(-ketBra φ (J φ) x)
    rw [map_neg, ketBra_apply, map_smul, show B₀ φ = -φ from hres.2.1, smul_neg]
  have hPB : P * B₀ = -P := by
    ext x : 1
    have hinn : ⟪J φ, B₀ x⟫_ℂ = -⟪J φ, x⟫_ℂ := by
      have hJsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_potSignCLM V hV.aestronglyMeasurable)
      have hBsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_posBirmanSchwingerOp hV le_rfl)
      calc ⟪J φ, B₀ x⟫_ℂ = ⟪φ, (J.comp B₀) x⟫_ℂ := hJsym φ (B₀ x)
        _ = ⟪(J.comp B₀) φ, x⟫_ℂ := by
            rw [potSignCLM_comp_birmanSchwingerOp hV le_rfl]; exact (hBsym φ x).symm
        _ = -⟪J φ, x⟫_ℂ := by rw [ContinuousLinearMap.comp_apply, hres.2.1, map_neg, inner_neg_left]
    simp [mul_apply_eq_comp, P, ketBra_apply, hinn, neg_smul]
  have hS_unit : IsUnit (1 + B₀ * Q) := by
    refine isUnit_one_add_of_isCompactOperator
      ((isCompactOperator_birmanSchwingerOp hV le_rfl).comp_clm Q) fun ψ hψ ↦ ?_
    have hPψ : P ψ = 0 := by
      have h1 := congrArg (fun v ↦ P v) hψ
      have h2 : P ((B₀ * Q) ψ) = 0 := by
        change (P * B₀ * Q) ψ = 0; rw [hPB, neg_mul, hPQ, neg_zero, zero_apply]
      rw [map_add, map_zero, h2, add_zero] at h1
      exact h1
    have hQψ : Q ψ = ψ := by simp [Q, sub_apply, hPψ]
    have heig : B₀ ψ = -ψ := eq_neg_of_add_eq_zero_right
      (by simpa [mul_apply_eq_comp, hQψ] using hψ)
    obtain ⟨c, rfl⟩ := hres.2.2.1 ψ heig
    simpa [map_smul, hPφ] using hPψ
  refine ⟨hPP, hQQ, hPQ, hQP, hBP, hPB, hS_unit, ?_⟩
  ext x : 1
  set u := potSignedSqrtL2 V hV_int
  set v := potSqrtL2 V hV_int
  have hJu : ⟪J φ, u⟫_ℂ = conj ⟪v, φ⟫_ℂ := inner_potSignCLM_potSignedSqrtL2 hV_int φ
  change P (ketBra u v (P x)) = -(((‖⟪v, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • P x)
  simp only [P, neg_apply, ketBra_apply, map_neg, map_smul, hJu, smul_neg, smul_smul, neg_neg]
  congr 1
  have hmul : ⟪v, φ⟫_ℂ * conj ⟪v, φ⟫_ℂ = ((‖⟪v, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using Complex.mul_conj' ⟪v, φ⟫_ℂ
  linear_combination ⟪J φ, x⟫_ℂ * hmul

/-- **Proposition 3.5(ii)**: in the zero-energy resonant regime `σ = 2`
with `(1 + ‖·‖) V ∈ L¹(ℝ³)`, `⟪φ, sign(V) φ⟫ = -1`, and `η'(0) - (√λ / (4π)) ‖⟪v, φ⟫‖² ≠ 0`,
`1 + η(ε) u(-\Delta + ε²λ)⁻¹v` is eventually invertible and
`F_ε^(λ) → (η'(0) - (√λ / (4π)) ‖⟪v, φ⟫‖²)⁻¹ |φ⟩⟨sign(V) φ|` in operator norm as `ε → 0+`. -/
theorem tendsto_opFeps_resonance {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ)
    (hnorm : ⟪φ, potSignCLM V hV.aestronglyMeasurable φ⟫_ℂ = -1)
    {lam : ℝ} (hlam : 0 < lam)
    (hκ : distortionSlope0 η -
      (Real.sqrt lam / (4 * Real.pi)) *
        ‖⟪potSqrtL2 V (integrable_of_integrable_one_add_norm_mul hV_w), φ⟫_ℂ‖ ^ 2 ≠ 0) :
    let hV_int := integrable_of_integrable_one_add_norm_mul hV_w
    let κ := distortionSlope0 η - (Real.sqrt lam / (4 * Real.pi)) * ‖⟪potSqrtL2 V hV_int, φ⟫_ℂ‖ ^ 2
    (∀ᶠ ε : ℝ in 𝓝[>] 0,
      IsUnit ((1 : L2R3 →L[ℂ] L2R3) + ((max ε 0 ^ (2 - (2 : ℝ)) * η ε : ℝ) : ℂ) •
        birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity))) ∧
      Tendsto (opFeps η 2 V hV lam hlam.le) (𝓝[>] 0)
        (𝓝 (((κ⁻¹ : ℝ) : ℂ) • ketBra φ (potSignCLM V hV.aestronglyMeasurable φ))) := by
  intro hV_int κ
  set J := potSignCLM V hV.aestronglyMeasurable
  set B₀ := birmanSchwingerOp V hV 0 le_rfl
  set P := -ketBra φ (J φ)
  set Q := (1 : L2R3 →L[ℂ] L2R3) - P
  have hproj := resonance_proj_identities hV hV_int hres hnorm
  change P * P = P ∧ Q * Q = Q ∧ P * Q = 0 ∧ Q * P = 0 ∧ B₀ * P = -P ∧ P * B₀ = -P ∧
    IsUnit (1 + B₀ * Q) ∧
    P * ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int) * P =
      -(((‖⟪potSqrtL2 V hV_int, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • P) at hproj
  obtain ⟨hPP, hQQ, hPQ, hQP, hBP, hPB, hS_unit, hPuvP⟩ := hproj
  have hQP_sum : Q + P = 1 := sub_add_cancel 1 P
  set R₀ := Ring.inverse ((1 : L2R3 →L[ℂ] L2R3) + B₀ * Q)
  have hSR1 : (1 + B₀ * Q) * R₀ = 1 := Ring.mul_inverse_cancel _ hS_unit
  have hSR2 : R₀ * (1 + B₀ * Q) = 1 := Ring.inverse_mul_cancel _ hS_unit
  let Bε (ε : ℝ) := birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity)
  let Dop (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
    (((η ε - 1) / ε : ℝ) : ℂ) • Bε ε + (ε⁻¹ : ℂ) • (Bε ε - B₀)
  let Δ₀ : L2R3 →L[ℂ] L2R3 := (distortionSlope0 η : ℂ) • B₀ -
    (Real.sqrt lam / (4 * Real.pi) : ℂ) • ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int)
  have hΔ_tend : Tendsto Dop (𝓝[>] 0) (𝓝 Δ₀) := by
    have hη_sl : Tendsto (fun ε : ℝ ↦ (η ε - 1) / ε) (𝓝[>] 0) (𝓝 (distortionSlope0 η)) := by
      have h := hη.tendsto_taylor_zero.add (tendsto_const_nhds (x := distortionSlope0 η))
      rw [zero_add] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      field_simp [hε.ne']; ring
    have hsc : Tendsto (fun ε : ℝ ↦ (((η ε - 1) / ε : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 (distortionSlope0 η : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp hη_sl).congr fun _ ↦ rfl
    have hsum := (hsc.smul (tendsto_birmanSchwingerOp_eps_sq hV hlam)).add
      (tendsto_birmanSchwingerOp_slope hV hV_int hlam)
    rw [neg_smul, ← sub_eq_add_neg] at hsum
    exact hsum.congr fun _ ↦ rfl
  have hPΔP : P * Δ₀ * P = -((κ : ℂ) • P) := by
    have h1 : P * ((distortionSlope0 η : ℂ) • B₀) * P = -((distortionSlope0 η : ℂ) • P) := by
      rw [mul_smul_comm, smul_mul_assoc, hPB, neg_mul, hPP, smul_neg]
    have h2 : P * ((Real.sqrt lam / (4 * Real.pi) : ℂ) •
        ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int)) * P =
        -(((Real.sqrt lam / (4 * Real.pi) * ‖⟪potSqrtL2 V hV_int, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • P) := by
      rw [mul_smul_comm, smul_mul_assoc, hPuvP, smul_neg, Complex.ofReal_mul, mul_smul]
      push_cast; rfl
    change P * ((distortionSlope0 η : ℂ) • B₀ -
      (Real.sqrt lam / (4 * Real.pi) : ℂ) •
        ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int)) * P = -((κ : ℂ) • P)
    rw [mul_sub, sub_mul, h1, h2, sub_neg_eq_add, ← neg_smul, ← add_smul, ← neg_smul]
    congr 1; dsimp only [κ]; push_cast; ring
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  obtain ⟨hW1, hW2, hPW⟩ := block_proj_inverse hκc hQP_sum hPP hQQ hPQ hQP hPΔP
  let W₀ : L2R3 →L[ℂ] L2R3 := Q + Δ₀ * P
  let W₀_inv : L2R3 →L[ℂ] L2R3 := Q - ((κ : ℂ)⁻¹) • P + ((κ : ℂ)⁻¹) • (Q * Δ₀ * P)
  let uW : (L2R3 →L[ℂ] L2R3)ˣ := ⟨W₀, W₀_inv, hW1, hW2⟩
  let U (ε : ℝ) : L2R3 →L[ℂ] L2R3 := Q + Dop ε * P + (ε : ℂ) • (Dop ε * (Q * R₀))
  have hU_tend : Tendsto U (𝓝[>] 0) (𝓝 (uW : L2R3 →L[ℂ] L2R3)) := by
    have h1 := hΔ_tend.mul (tendsto_const_nhds (x := P))
    have h2 := hΔ_tend.mul (tendsto_const_nhds (x := Q * R₀))
    have hid : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp
        ((continuous_id.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).congr fun _ ↦ rfl
    have htot := ((tendsto_const_nhds (x := Q)).add h1).add (hid.smul h2)
    simpa only [zero_smul, add_zero] using htot
  have hU_ev := eventually_isUnit_of_tendsto uW.isUnit hU_tend
  let T (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
    (1 : L2R3 →L[ℂ] L2R3) + ((max ε 0 ^ (2 - (2 : ℝ)) * η ε : ℝ) : ℂ) • Bε ε
  have hfac {ε : ℝ} (hε : 0 < ε) (hUu : IsUnit (U ε)) :
      IsUnit (T ε) ∧ opFeps η 2 V hV lam hlam.le ε =
        (η ε : ℂ) • (((ε : ℂ) • (Q * R₀) + P) * Ring.inverse (U ε)) := by
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hT_eq_Δ : T ε = (1 + B₀) + (ε : ℂ) • Dop ε := by
      dsimp only [T, Dop]
      rw [sub_self, Real.rpow_zero, one_mul, smul_add, smul_smul, smul_smul,
        mul_inv_cancel₀ hεc, one_smul]
      have hc : (ε : ℂ) * (((η ε - 1) / ε : ℝ) : ℂ) = ((η ε - 1 : ℝ) : ℂ) := by
        push_cast; field_simp [hεc]
      rw [hc, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      ext x : 1; simp only [add_apply, sub_apply]; abel
    obtain ⟨hTu', hinv'⟩ := resonance_ring_factorization hεc hQP_sum hPP hPQ hQP hBP hPB
      hSR1 hSR2 hUu
    refine ⟨hT_eq_Δ ▸ hTu', ?_⟩
    have hT_simp : (1 : L2R3 →L[ℂ] L2R3) + ((ε ^ (2 - (2 : ℝ)) * η ε : ℝ) : ℂ) •
        birmanSchwingerOp V hV (ε ^ 2 * lam) (by positivity) = T ε := by
      dsimp only [T, Bε]; simp only [max_eq_left hε.le]
    rw [opFeps_def]
    simp only [max_eq_left hε.le, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
    rw [hT_simp, hT_eq_Δ, Complex.ofReal_mul, mul_comm (ε : ℂ), mul_smul, hinv']
  refine ⟨by filter_upwards [self_mem_nhdsWithin, hU_ev] with ε hε hUu; exact (hfac hε hUu).1, ?_⟩
  have hinvU : Tendsto (fun ε : ℝ ↦ Ring.inverse (U ε)) (𝓝[>] 0) (𝓝 W₀_inv) := by
    have h := ((NormedRing.inverse_continuousAt uW).tendsto.comp hU_tend).congr fun _ ↦ rfl
    rwa [Ring.inverse_unit] at h
  have hid : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp
      ((continuous_id.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).congr fun _ ↦ rfl
  have hleft : Tendsto (fun ε : ℝ ↦ (ε : ℂ) • (Q * R₀) + P) (𝓝[>] 0) (𝓝 P) := by
    simpa using (hid.smul (tendsto_const_nhds (x := Q * R₀))).add (tendsto_const_nhds (x := P))
  have hmul := hleft.mul hinvU
  have hηc : Tendsto (fun ε : ℝ ↦ (η ε : ℂ)) (𝓝[>] 0) (𝓝 1) :=
    ((Complex.continuous_ofReal.tendsto 1).comp hη.tendsto_nhdsGT_zero).congr fun _ ↦ rfl
  have htot := hηc.smul hmul
  have hPW' : (1 : ℂ) • (P * W₀_inv) = ((κ⁻¹ : ℝ) : ℂ) • ketBra φ (J φ) := by
    rw [one_smul, hPW]; dsimp only [P]; rw [smul_neg, neg_neg, Complex.ofReal_inv]
  rw [hPW'] at htot
  exact htot.congr' (by
    filter_upwards [self_mem_nhdsWithin, hU_ev] with ε hε hUu; exact (hfac hε hUu).2.symm)

private theorem posBirmanSchwingerOp_nonneg_and_antitone {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (f : L2R3) :
    0 ≤ (⟪f, posBirmanSchwingerOp V hV μ₂ (hμ₁.le.trans hμ₁₂) f⟫_ℂ).re ∧
      (⟪f, posBirmanSchwingerOp V hV μ₂ (hμ₁.le.trans hμ₁₂) f⟫_ℂ).re ≤
        (⟪f, posBirmanSchwingerOp V hV μ₁ hμ₁.le f⟫_ℂ).re := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hμ₁₂
  set hsv := aestronglyMeasurable_potSqrt hV.aestronglyMeasurable
  set vm := hsv.mk (potSqrt V)
  let En (n : ℕ) : Set R3 := {x : R3 | |vm x| ≤ n}
  have hEn (n : ℕ) : MeasurableSet (En n) :=
    measurableSet_le (continuous_abs.measurable.comp hsv.stronglyMeasurable_mk.measurable)
      measurable_const
  let fn (n : ℕ) : L2R3 :=
    ((Lp.memLp f).indicator (hEn n).nullMeasurableSet).toLp ((En n).indicator f)
  have hbd_n (n : ℕ) : ∀ᵐ x : R3 ∂MeasureTheory.volume,
      |potSqrt V x * (En n).indicator (fun _ ↦ (1 : ℝ)) x| ≤ (n : ℝ) := by
    filter_upwards [hsv.ae_eq_mk] with x hx
    by_cases hmem : x ∈ En n
    · rw [Set.indicator_of_mem hmem, mul_one, hx]; exact hmem
    · rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero]; exact Nat.cast_nonneg n
  let hn (n : ℕ) : L2R3 :=
    (memLp_bdd_real_mul_l2 (hsv.mul (aestronglyMeasurable_const.indicator (hEn n)))
      (Nat.cast_nonneg n) (hbd_n n) (fn n)).toLp _
  have hhn_ae (n : ℕ) : (hn n : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun y ↦ (potSqrt V y : ℂ) * (fn n : R3 → ℂ) y := by
    filter_upwards [(memLp_bdd_real_mul_l2
        (hsv.mul (aestronglyMeasurable_const.indicator (hEn n)))
        (Nat.cast_nonneg n) (hbd_n n) (fn n)).coeFn_toLp,
      ((Lp.memLp f).indicator (hEn n).nullMeasurableSet).coeFn_toLp] with y hy hfy
    rw [hy, hfy]
    by_cases hm : y ∈ En n <;> simp [hm]
  have hfn_tend : Tendsto fn atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq (n : ℕ) : ‖fn n - f‖ ^ 2 = ∫ x : R3, ‖(En n).indicator (f : R3 → ℂ) x - f x‖ ^ 2 := by
      have hsub : fn n - f =
          (((Lp.memLp f).indicator (hEn n).nullMeasurableSet).sub (Lp.memLp f)).toLp _ :=
        Lp.ext (((Lp.coeFn_sub (fn n) f).trans
          ((((Lp.memLp f).indicator (hEn n).nullMeasurableSet).coeFn_toLp).sub
            Filter.EventuallyEq.rfl)).trans
          (((Lp.memLp f).indicator (hEn n).nullMeasurableSet).sub (Lp.memLp f)).coeFn_toLp.symm)
      rw [hsub, MeasureTheory.MemLp.norm_toLp_sq]; rfl
    have hint_f : Integrable (fun x : R3 ↦ ‖(f : R3 → ℂ) x‖ ^ 2) MeasureTheory.volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlim_sq : Tendsto (fun n : ℕ ↦ ∫ x : R3, ‖(En n).indicator (f : R3 → ℂ) x - f x‖ ^ 2)
        atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_integral_of_dominated_convergence
        (f := fun _ ↦ 0)
        (fun x : R3 ↦ ‖(f : R3 → ℂ) x‖ ^ 2)
        (fun n ↦ ((((Lp.aestronglyMeasurable f).indicator (hEn n)).sub
          (Lp.aestronglyMeasurable f)).norm.pow 2))
        hint_f
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hm : x ∈ En n <;> simp [hm])
        (ae_of_all _ fun x ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈|vm x|⌉₊) fun n hn_ge ↦ by
          have hm : x ∈ En n := (Nat.le_ceil |vm x|).trans (Nat.cast_le.mpr hn_ge)
          simp [hm])
      simpa using ht
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq; rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]
  have hval (μ : ℝ) (hμ : 0 < μ) (n : ℕ) :
      (⟪fn n, posBirmanSchwingerOp V hV μ hμ.le (fn n)⟫_ℂ).re =
        ∫ ξ : R3, (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ)⁻¹ * ‖(𝓕 (hn n) : L2R3) ξ‖ ^ 2 := by
    have hB_ae : (posBirmanSchwingerOp V hV μ hμ.le (fn n) : R3 → ℂ) =ᵐ[MeasureTheory.volume]
        fun x ↦ (potSqrt V x : ℂ) * ((-freeNegLaplacian.resolvent (-(μ : ℂ))) (hn n)) x := by
      filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
          (memLp_uncurry_posBirmanSchwingerKernel hV hμ.le) (fn n),
        coeFn_neg_resolvent_freeNegLaplacian hμ (hn n)] with x hBx hRx
      rw [posBirmanSchwingerOp_def, hBx, hRx, ← integral_const_mul]
      refine integral_congr_ae ((hhn_ae n).mono fun y hhy ↦ ?_)
      dsimp only; rw [hhy, posBirmanSchwingerKernel_apply, greenKernel_apply]; push_cast; ring
    have hinn : ⟪fn n, posBirmanSchwingerOp V hV μ hμ.le (fn n)⟫_ℂ =
        ⟪hn n, (-freeNegLaplacian.resolvent (-(μ : ℂ))) (hn n)⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hhn_ae n, hB_ae] with x hhx hBx
      rw [hhx, hBx, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    rw [hinn, ← (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map,
      neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM hμ]
    change (⟪𝓕 (hn n), 𝓕 (MeasureTheory.Lp.fourierMultiplierCLM ℂ _ (hn n))⟫_ℂ).re = _
    rw [MeasureTheory.Lp.fourier_fourierMultiplierCLM, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    set mSym := (memLp_freeResolventSymbol hμ).toLp (freeResolventSymbol μ)
    filter_upwards [Lp.coeFn_lpSMul (r := 2) mSym (𝓕 (hn n)),
      (memLp_freeResolventSymbol hμ).coeFn_toLp] with ξ hsm hsym
    change (⟪(𝓕 (hn n) : L2R3) ξ, (mSym • 𝓕 (hn n) : L2R3) ξ⟫_ℂ).re = _
    rw [hsm, Pi.smul_apply', hsym, smul_eq_mul, RCLike.inner_apply, freeResolventSymbol_apply]
    have hmul : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ : ℝ) : ℂ)⁻¹ * (𝓕 (hn n) ξ)) *
        conj (𝓕 (hn n) ξ) =
        (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ)⁻¹ * ‖(𝓕 (hn n) : L2R3) ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hc : (𝓕 (hn n) ξ) * conj (𝓕 (hn n) ξ) = ((‖(𝓕 (hn n) : L2R3) ξ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofReal_pow] using Complex.mul_conj' (𝓕 (hn n) ξ)
      rw [mul_assoc, hc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
  have hcont_re (B : L2R3 →L[ℂ] L2R3) : Continuous (fun g : L2R3 ↦ (⟪g, B g⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner B.continuous)
  have ht₁ := ((hcont_re (posBirmanSchwingerOp V hV μ₁ hμ₁.le)).tendsto f).comp hfn_tend
  have ht₂ := ((hcont_re (posBirmanSchwingerOp V hV μ₂ hμ₂.le)).tendsto f).comp hfn_tend
  refine ⟨ge_of_tendsto' ht₂ fun n ↦ ?_,
    le_of_tendsto_of_tendsto' ht₂ ht₁ fun n ↦ ?_⟩
  · dsimp only [Function.comp_apply]; rw [hval μ₂ hμ₂ n]
    exact integral_nonneg fun ξ ↦ by positivity
  · dsimp only [Function.comp_apply]; rw [hval μ₂ hμ₂ n, hval μ₁ hμ₁ n]
    have hint_h : Integrable (fun ξ : R3 ↦ ‖(𝓕 (hn n) : L2R3) ξ‖ ^ 2) MeasureTheory.volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (Lp.memLp (𝓕 (hn n))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hc_sym : Continuous (fun ξ : R3 ↦ (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + μ₁)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      ((hint_h.const_mul μ₁⁻¹).mono' (hc_sym.aestronglyMeasurable.mul hint_h.aestronglyMeasurable)
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ hμ₁ (by linarith [sq_nonneg (2 * Real.pi * ‖ξ‖)])) (sq_nonneg _)))
      (ae_of_all _ fun ξ ↦ mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by linarith)) (sq_nonneg _))

private theorem posBirmanSchwingerOp_one_injective {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_pos : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 < V x) {f : L2R3}
    (hf : posBirmanSchwingerOp V hV 1 zero_le_one f = 0) : f = 0 := by
  obtain ⟨y₀, hy₀_pos, hy₀_int⟩ := (hV_pos.and hV.integrable.prod_left_ae).exists
  have hc_inv : Continuous (fun x : R3 ↦ (1 + ‖x‖ ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  have hw_int : Integrable (fun x : R3 ↦ |V x| / (1 + ‖x‖ ^ 2)) MeasureTheory.volume := by
    have hm : AEStronglyMeasurable (fun x : R3 ↦ |V x| / (1 + ‖x‖ ^ 2)) MeasureTheory.volume :=
      (hV.aestronglyMeasurable.norm.mul hc_inv.aestronglyMeasurable).congr
        (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
    have hne_y₀ : ∀ᵐ x : R3 ∂MeasureTheory.volume, x ≠ y₀ := by
      have h0 : (MeasureTheory.volume : MeasureTheory.Measure R3) {y₀} = 0 := by simp
      exact ae_iff.mpr (by simp [h0])
    set C₀ : ℝ := 2 * (1 + ‖y₀‖ ^ 2) / |V y₀|
    refine (hy₀_int.const_mul C₀).mono' hm (hne_y₀.mono fun x hx ↦ ?_)
    have hxy_pos : 0 < ‖x - y₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    have h1 : 1 + ‖x - y₀‖ ^ 2 ≤ 2 * (1 + ‖y₀‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y₀) 2
      nlinarith [sq_nonneg (‖x‖ - ‖y₀‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y₀‖)]
    have h2 : (1 + ‖x‖ ^ 2)⁻¹ ≤ 2 * (1 + ‖y₀‖ ^ 2) * (‖x - y₀‖ ^ 2)⁻¹ := by
      have ha : (1 + ‖x‖ ^ 2)⁻¹ ≤ (2 * (1 + ‖y₀‖ ^ 2)) * (1 + ‖x - y₀‖ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
      exact ha.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hxy_pos (by linarith)) (by positivity))
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    calc |V x| * (1 + ‖x‖ ^ 2)⁻¹ ≤ |V x| * (2 * (1 + ‖y₀‖ ^ 2) * (‖x - y₀‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = C₀ * (|V x| * |V y₀| / ‖x - y₀‖ ^ 2) := by
          dsimp only [C₀]; field_simp [(abs_pos.mpr hy₀_pos.ne').ne']
  have hw_mem : MemLp (fun y : R3 ↦ ((potSqrt V y / (1 + ‖y‖ ^ 2) : ℝ) : ℂ)) 2
      MeasureTheory.volume := by
    have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((aestronglyMeasurable_potSqrt hV.aestronglyMeasurable).mul
        hc_inv.aestronglyMeasurable).congr (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm))
    rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
    refine hw_int.mono' (((hm.norm).pow 2).congr (ae_of_all _ fun _ ↦ by
      simp [ENNReal.toReal_ofNat, Real.rpow_ofNat])) (ae_of_all _ fun y ↦ ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real]
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
      (div_nonneg (potSqrt_nonneg V y) (by positivity)), div_pow, potSqrt_sq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by nlinarith [sq_nonneg ‖y‖])
  set w_L2 : L2R3 := hw_mem.toLp _
  let qc (y : R3) : ℂ := ((potSqrt V y / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) * f y
  have hqc_int : Integrable qc MeasureTheory.volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) w_L2 f).congr ?_
    filter_upwards [hw_mem.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  set q_L1 : Lp ℂ 1 MeasureTheory.volume := (memLp_one_iff_integrable.mpr hqc_int).toLp qc
  have hB0_ae : ∀ᵐ x : R3 ∂MeasureTheory.volume,
      ∫ y : R3, (greenKernel 1 (x - y) : ℂ) * ((potSqrt V y : ℂ) * f y) = 0 := by
    filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_posBirmanSchwingerKernel hV zero_le_one) f,
      Lp.coeFn_zero ℂ 2 MeasureTheory.volume, hV_pos] with x hBx h0x hVx
    have hzero : (posBirmanSchwingerOp V hV 1 zero_le_one f : R3 → ℂ) x = 0 := by
      rw [hf]; exact h0x
    rw [posBirmanSchwingerOp_def, hBx] at hzero
    have hfac : (∫ y : R3, posBirmanSchwingerKernel V 1 x y * f y) =
        (potSqrt V x : ℂ) * ∫ y : R3, (greenKernel 1 (x - y) : ℂ) * ((potSqrt V y : ℂ) * f y) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [posBirmanSchwingerKernel_apply, greenKernel_apply, Real.sqrt_one]; push_cast
      ring
    rw [hfac] at hzero
    have hv_ne : (potSqrt V x : ℂ) ≠ 0 := by
      rw [potSqrt_apply]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hVx.ne')).ne'
    exact (mul_eq_zero.mp hzero).resolve_left hv_ne
  have hK1_int : Integrable (fun z : R3 ↦ greenKernel 1 z * (1 + ‖z‖ ^ 2))
      MeasureTheory.volume := by
    have hm : AEStronglyMeasurable (fun z : R3 ↦ greenKernel 1 z * (1 + ‖z‖ ^ 2))
        MeasureTheory.volume := by simp only [greenKernel_apply]; fun_prop
    refine ((integrable_greenKernel one_pos).add
      ((integrable_greenKernel (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 16)).mono' hm
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (greenKernel_nonneg _ _) (by positivity)), mul_add, mul_one]
    refine add_le_add le_rfl ?_
    by_cases hz : z = 0
    · simp [hz, greenKernel_apply]
    · have _hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hexp : ‖z‖ ^ 2 * Real.exp (-‖z‖) ≤ 16 * Real.exp (-Real.sqrt (1 / 4) * ‖z‖) := by
        have h1 : ‖z‖ / 4 ≤ Real.exp (‖z‖ / 4) := by linarith [Real.add_one_le_exp (‖z‖ / 4)]
        have h2 : (‖z‖ / 4) ^ 2 ≤ Real.exp (‖z‖ / 2) := by
          calc (‖z‖ / 4) ^ 2 ≤ Real.exp (‖z‖ / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = Real.exp (‖z‖ / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h4 := mul_le_mul_of_nonneg_right (by linarith : ‖z‖ ^ 2 ≤ 16 * Real.exp (‖z‖ / 2))
          (Real.exp_pos (-‖z‖)).le
        have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [mul_assoc, ← Real.exp_add, show ‖z‖ / 2 + -‖z‖ = -(1 / 2) * ‖z‖ by ring, ← hsq4] at h4
        exact h4
      change greenKernel 1 z * ‖z‖ ^ 2 ≤ 16 * greenKernel (1 / 4) z
      rw [greenKernel_apply, greenKernel_apply, Real.sqrt_one, neg_one_mul]
      calc (Real.exp (-‖z‖) / (4 * Real.pi * ‖z‖)) * ‖z‖ ^ 2
          = (‖z‖ ^ 2 * Real.exp (-‖z‖)) / (4 * Real.pi * ‖z‖) := by ring
        _ ≤ (16 * Real.exp (-Real.sqrt (1 / 4) * ‖z‖)) / (4 * Real.pi * ‖z‖) :=
            div_le_div_of_nonneg_right hexp (by positivity)
        _ = 16 * (Real.exp (-Real.sqrt (1 / 4) * ‖z‖) / (4 * Real.pi * ‖z‖)) := by ring
  have hq0 : (q_L1 : R3 → ℂ) =ᵐ[MeasureTheory.volume] (0 : R3 → ℂ) := by
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq q_L1 locallyIntegrable_zero
      fun χ ↦ ?_
    simp only [Pi.zero_apply, smul_zero, integral_zero]
    let g_inv : R3 → ℂ := fun y ↦ (((1 + ‖(1 : ℝ) • y‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)
    let g_pos : R3 → ℂ := fun x ↦ (((1 + ‖(1 : ℝ) • x‖ ^ 2) ^ (1 : ℝ) : ℝ) : ℂ)
    have htg_inv : g_inv.HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := R3) 1 (-1))
    have htg_pos : g_pos.HasTemperateGrowth :=
      Complex.ofRealCLM.hasTemperateGrowth.comp
        (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := R3) 1 1)
    let φ : 𝓢(R3, ℂ) := SchwartzMap.smulLeftCLM ℂ g_inv χ
    let ψ : 𝓢(R3, ℂ) := (-Δ φ) + φ
    let ψ_w : 𝓢(R3, ℂ) := SchwartzMap.smulLeftCLM ℂ g_pos ψ
    set Mψ : ℝ := (SchwartzMap.seminorm ℝ 0 0) ψ_w
    have hψ_bd (x : R3) : (1 + ‖x‖ ^ 2) * ‖(ψ : R3 → ℂ) x‖ ≤ Mψ := by
      have h := SchwartzMap.norm_le_seminorm ℝ ψ_w x
      dsimp only [ψ_w] at h
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_pos] at h
      dsimp only [g_pos] at h
      rw [one_smul, Real.rpow_one, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)] at h
      exact h
    have htg_res : (freeResolventSymbol 1).HasTemperateGrowth := by
      have hg := Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := R3) (2 * Real.pi) (-1)
      have heq : freeResolventSymbol 1 =
          fun ξ : R3 ↦ (((1 + ‖(2 * Real.pi) • ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
        ext ξ; rw [freeResolventSymbol_apply, Real.rpow_neg_one, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow, Complex.ofReal_inv]; congr 2; ring
      rw [heq]; exact Complex.ofRealCLM.hasTemperateGrowth.comp hg
    have hres_ψ : (-freeNegLaplacian.resolvent (-((1 : ℝ) : ℂ))) (ψ.toLp 2 MeasureTheory.volume) =
        φ.toLp 2 MeasureTheory.volume := by
      rw [neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM one_pos,
        SchwartzMap.toLp_fourierMultiplierCLM_eq htg_res (memLp_freeResolventSymbol one_pos) ψ]
      congr 1; apply (fourierEquiv ℂ 𝓢(R3, ℂ)).injective; ext ξ; simp only [fourierEquiv_apply]
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply htg_res]
      dsimp only [ψ]
      rw [FourierTransform.fourier_add, FourierTransform.fourier_neg, add_apply, neg_apply,
        SchwartzMap.fourier_laplacian_apply, freeResolventSymbol_apply, Complex.real_smul,
        smul_eq_mul]
      have hnz : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [hnz]; push_cast; ring
    have hφ_ae : ∀ᵐ y : R3 ∂MeasureTheory.volume,
        (∫ x : R3, ψ x * (greenKernel 1 (x - y) : ℂ)) = φ y := by
      have hae := coeFn_neg_resolvent_freeNegLaplacian one_pos (ψ.toLp 2 MeasureTheory.volume)
      rw [hres_ψ] at hae
      filter_upwards [hae, φ.coeFn_toLp 2 MeasureTheory.volume] with y hy hφy
      rw [hφy] at hy; rw [hy]
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2 MeasureTheory.volume] with x hx
      have hgn : greenKernel 1 (y - x) = greenKernel 1 (x - y) := by
        rw [← greenKernel_neg, neg_sub]
      rw [hx, hgn, mul_comm]
    let Fp (p : R3 × R3) : ℂ := ψ p.1 * ((greenKernel 1 (p.1 - p.2) : ℂ) *
      ((potSqrt V p.2 : ℂ) * f p.2))
    have hFp_int : Integrable Fp (MeasureTheory.volume.prod MeasureTheory.volume) := by
      have hm_g : Measurable (fun p : R3 × R3 ↦ (greenKernel 1 (p.1 - p.2) : ℂ)) := by
        simp only [greenKernel_apply]; fun_prop
      have hm_v : AEStronglyMeasurable (fun p : R3 × R3 ↦ (potSqrt V p.2 : ℂ) * f p.2)
          (MeasureTheory.volume.prod MeasureTheory.volume) :=
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_potSqrt hV.aestronglyMeasurable)).mul
            (Lp.aestronglyMeasurable f)).comp_quasiMeasurePreserving
              MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hm_Fp : AEStronglyMeasurable Fp (MeasureTheory.volume.prod MeasureTheory.volume) :=
        ((ψ.continuous.comp continuous_fst).aestronglyMeasurable).mul
          (hm_g.aestronglyMeasurable.mul hm_v)
      refine ⟨hm_Fp, ?_⟩
      rw [HasFiniteIntegral, MeasureTheory.lintegral_prod_symm _ hm_Fp.eNorm]
      set C_K : ℝ := 2 * max Mψ 0 * ∫ z : R3, greenKernel 1 z * (1 + ‖z‖ ^ 2)
      have hle_y (y : R3) : (∫⁻ x : R3, ‖Fp (x, y)‖ₑ) ≤ ENNReal.ofReal (C_K * ‖qc y‖) := by
        have hpt (x : R3) : ‖Fp (x, y)‖ ≤
            (2 * max Mψ 0 * ‖qc y‖) * (greenKernel 1 (x - y) * (1 + ‖x - y‖ ^ 2)) := by
          dsimp only [Fp]
          have h1 : 1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖x - y‖ ^ 2) := by
            have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
              have hle := norm_add_le x (y - x)
              rwa [add_sub_cancel, norm_sub_rev] at hle
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖x‖ - ‖x - y‖), mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖x - y‖)]
          have hvy : potSqrt V y * ‖(f : R3 → ℂ) y‖ = (1 + ‖y‖ ^ 2) * ‖qc y‖ := by
            dsimp only [qc]
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg (potSqrt_nonneg V y) (by positivity))]
            field_simp [(by positivity : (1 : ℝ) + ‖y‖ ^ 2 ≠ 0)]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (greenKernel_nonneg _ _), Real.norm_of_nonneg (potSqrt_nonneg V y),
            hvy]
          calc ‖(ψ : R3 → ℂ) x‖ * (greenKernel 1 (x - y) * ((1 + ‖y‖ ^ 2) * ‖qc y‖))
              ≤ ‖(ψ : R3 → ℂ) x‖ * (greenKernel 1 (x - y) *
                  ((2 * (1 + ‖x‖ ^ 2) * (1 + ‖x - y‖ ^ 2)) * ‖qc y‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
                    (greenKernel_nonneg _ _))
                  (norm_nonneg _)
            _ = (2 * ((1 + ‖x‖ ^ 2) * ‖(ψ : R3 → ℂ) x‖) * ‖qc y‖) *
                  (greenKernel 1 (x - y) * (1 + ‖x - y‖ ^ 2)) := by ring
            _ ≤ (2 * max Mψ 0 * ‖qc y‖) * (greenKernel 1 (x - y) * (1 + ‖x - y‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left
                      ((hψ_bd x).trans (le_max_left Mψ 0)) zero_le_two)
                    (norm_nonneg _))
                  (mul_nonneg (greenKernel_nonneg _ _) (by positivity))
        calc (∫⁻ x : R3, ‖Fp (x, y)‖ₑ)
            ≤ ∫⁻ x : R3, ENNReal.ofReal ((2 * max Mψ 0 * ‖qc y‖) *
                (greenKernel 1 (x - y) * (1 + ‖x - y‖ ^ 2))) :=
              lintegral_mono fun x ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt x)
          _ = ENNReal.ofReal (C_K * ‖qc y‖) := by
              rw [← ofReal_integral_eq_lintegral_ofReal ((hK1_int.comp_sub_right y).const_mul _)
                (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
                  (mul_nonneg (greenKernel_nonneg 1 (x - y)) (by positivity))),
                integral_const_mul,
                MeasureTheory.integral_sub_right_eq_self
                  (fun z : R3 ↦ greenKernel 1 z * (1 + ‖z‖ ^ 2)) y]
              dsimp only [C_K]; ring_nf
      calc (∫⁻ y : R3, ∫⁻ x : R3, ‖Fp (x, y)‖ₑ)
          ≤ ∫⁻ y : R3, ENNReal.ofReal (C_K * ‖qc y‖) := lintegral_mono hle_y
        _ = ENNReal.ofReal (∫ y : R3, C_K * ‖qc y‖) := by
            have hCK_nn : 0 ≤ C_K := mul_nonneg (by positivity)
              (integral_nonneg fun _ ↦ mul_nonneg (greenKernel_nonneg _ _) (by positivity))
            exact (ofReal_integral_eq_lintegral_ofReal (hqc_int.norm.const_mul C_K)
              (ae_of_all _ fun _ ↦ mul_nonneg hCK_nn (norm_nonneg _))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hfub1 := MeasureTheory.integral_prod Fp hFp_int
    have hfub2 := MeasureTheory.integral_prod_symm Fp hFp_int
    have hlhs0 : (∫ x : R3, ∫ y : R3, Fp (x, y)) = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae (hB0_ae.mono fun x hx ↦ ?_)
      dsimp only [Fp, Pi.zero_apply]; rw [integral_const_mul, hx, mul_zero]
    have hrhs_eq : (∫ y : R3, ∫ x : R3, Fp (x, y)) = (q_L1 : 𝓢'(R3, ℂ)) χ := by
      rw [Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae, (memLp_one_iff_integrable.mpr hqc_int).coeFn_toLp] with y hφy hqy
      dsimp only [Fp]
      simp_rw [← mul_assoc (ψ _) (greenKernel 1 (_ - y) : ℂ)]
      rw [integral_mul_const, hφy, show q_L1 y = qc y from hqy]
      dsimp only [φ, qc]
      rw [SchwartzMap.smulLeftCLM_apply_apply htg_inv]
      dsimp only [g_inv]
      rw [one_smul, Real.rpow_neg_one, Complex.ofReal_inv, smul_eq_mul, smul_eq_mul]
      have hnz : ((1 + ‖y‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hnz]
    rw [← hrhs_eq, ← hfub2, hfub1, hlhs0]
  apply Lp.ext
  filter_upwards [hq0, (memLp_one_iff_integrable.mpr hqc_int).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 MeasureTheory.volume, hV_pos] with y h0 hqy h02 hVy
  rw [h02, Pi.zero_apply]
  have h1 : qc y = 0 := by rw [← hqy]; exact h0
  dsimp only [qc] at h1
  have hnz : ((potSqrt V y / (1 + ‖y‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [potSqrt_apply]
    exact Complex.ofReal_ne_zero.mpr
      (div_pos (Real.sqrt_pos.mpr (abs_pos.mpr hVy.ne')) (by positivity : 0 < 1 + ‖y‖ ^ 2)).ne'
  exact (mul_eq_zero.mp h1).resolve_left hnz

private def pvmInvSym (R b : ℝ) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun t : ℝ ↦ if t ∈ Set.Icc 0 R then (((1 + max b 0 * t)⁻¹ : ℝ) : ℂ) else 1)
    (Measurable.ite measurableSet_Icc
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.add (measurable_const.mul measurable_id)).inv))
      measurable_const)
    ⟨1, zero_le_one, fun t ↦ by
      split_ifs with ht
      · have hden_pos : 0 < 1 + max b 0 * t :=
          add_pos_of_pos_of_nonneg one_pos (mul_nonneg (le_max_right b 0) ht.1)
        rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
        exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg (le_max_right b 0) ht.1])
      · simp⟩

private theorem compact_pos_selfAdjoint_pvm_props
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B₁ : E →L[ℂ] E) (hB₁_sa : IsSelfAdjoint B₁) (hB₁_comp : IsCompactOperator B₁)
    (hB₁_nn : ∀ φ : E, 0 ≤ (⟪φ, B₁ φ⟫_ℂ).re)
    (hB₁_inj : ∀ g : E, B₁ g = 0 → g = 0) :
    (∀ {b : ℝ}, 0 ≤ b →
      IsUnit ((1 : E →L[ℂ] E) + (b : ℂ) • B₁) ∧
        Ring.inverse ((1 : E →L[ℂ] E) + (b : ℂ) • B₁) =
          (B₁.realSpectralPVM hB₁_sa).integral (pvmInvSym ‖B₁‖ b)) ∧
    (∀ ξ : E, ∀ᵐ t : ℝ ∂((B₁.realSpectralPVM hB₁_sa).diag ξ), 0 < t ∧ t ≤ ‖B₁‖) := by
  set P := B₁.realSpectralPVM hB₁_sa
  have hspec_Icc (z : spectrum ℂ B₁) : (z : ℂ).re ∈ Set.Icc 0 ‖B₁‖ := by
    by_cases hz0 : (z : ℂ) = 0
    · rw [hz0, Complex.zero_re]; exact ⟨le_rfl, norm_nonneg B₁⟩
    · rcases hB₁_comp.hasEigenvalue_or_mem_resolventSet hz0 with heig | hres
      · rw [Module.End.hasEigenvalue_iff] at heig
        obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
        rw [Module.End.mem_eigenspace_iff] at hφ_mem
        have h1 : B₁ φ = (z : ℂ) • φ := hφ_mem
        have hre : (⟪φ, B₁ φ⟫_ℂ).re = (z : ℂ).re * ‖φ‖ ^ 2 := by
          rw [h1, inner_smul_right, hB₁_sa.mem_spectrum_eq_re z.2, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            ← RCLike.re_to_complex (x := ⟪φ, φ⟫_ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]
        have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
        have hre_nn : 0 ≤ (z : ℂ).re := by
          nlinarith [hB₁_nn φ, sq_pos_of_pos hφ_pos]
        have hre_le : (z : ℂ).re ≤ ‖B₁‖ := by
          have hn : ‖(z : ℂ) • φ‖ ≤ ‖B₁‖ * ‖φ‖ := h1 ▸ B₁.le_opNorm φ
          rw [norm_smul, hB₁_sa.mem_spectrum_eq_re z.2, Complex.norm_real,
            Real.norm_of_nonneg hre_nn] at hn
          exact le_of_mul_le_mul_right hn hφ_pos
        exact ⟨hre_nn, hre_le⟩
      · exact False.elim (z.2 hres)
  let gId : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction
      ((Set.Icc 0 ‖B₁‖).indicator fun t : ℝ ↦ (t : ℂ))
      (Complex.continuous_ofReal.measurable.indicator measurableSet_Icc)
      ⟨‖B₁‖, norm_nonneg B₁, fun t ↦ by
        by_cases ht : t ∈ Set.Icc 0 ‖B₁‖
        · simp only [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr ⟨(neg_nonpos.mpr (norm_nonneg B₁)).trans ht.1, ht.2⟩
        · simp [ht, norm_nonneg B₁]⟩
  have hgId_int : P.integral gId = B₁ := by
    have := hB₁_sa.isStarNormal
    rw [B₁.integral_realSpectralPVM hB₁_sa gId]
    have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ B₁ ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe) gId =
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ B₁)) := by
      ext z
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      dsimp only [gId]; rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simpa only [Set.indicator_of_mem (hspec_Icc z)] using (hB₁_sa.mem_spectrum_eq_re z.2).symm
    rw [hcomp, B₁.borelCalculus_restrict_id]
  refine ⟨fun {b} hb ↦ ?_, fun ξ ↦ ?_⟩
  · have hm : max b 0 = b := max_eq_left hb
    have hsym1 : (1 + (b : ℂ) • gId) * pvmInvSym ‖B₁‖ b = 1 := by
      ext t; simp only [TauCeti.BoundedBorelFunction.mul_apply,
        TauCeti.BoundedBorelFunction.add_apply, TauCeti.BoundedBorelFunction.one_apply,
        TauCeti.BoundedBorelFunction.smul_apply, gId, pvmInvSym,
        TauCeti.BoundedBorelFunction.ofFunction_apply, hm]
      by_cases ht : t ∈ Set.Icc 0 ‖B₁‖
      · simp only [ht, ↓reduceIte, Set.indicator_of_mem]
        have hr : (1 + b * t) * (1 + b * t)⁻¹ = 1 := mul_inv_cancel₀ (by nlinarith [ht.1])
        exact_mod_cast hr
      · simp [ht]
    have hsym2 : pvmInvSym ‖B₁‖ b * (1 + (b : ℂ) • gId) = 1 := by rw [mul_comm, hsym1]
    have hB_eq : (1 : E →L[ℂ] E) + (b : ℂ) • B₁ = P.integral (1 + (b : ℂ) • gId) := by
      rw [map_add, map_one, map_smul, hgId_int]
    have hop1 : (1 + (b : ℂ) • B₁) * P.integral (pvmInvSym ‖B₁‖ b) = 1 := by
      rw [hB_eq, ← map_mul, hsym1, map_one]
    have hop2 : P.integral (pvmInvSym ‖B₁‖ b) * (1 + (b : ℂ) • B₁) = 1 := by
      rw [hB_eq, ← map_mul, hsym2, map_one]
    let u : (E →L[ℂ] E)ˣ := ⟨_, P.integral (pvmInvSym ‖B₁‖ b), hop1, hop2⟩
    exact ⟨u.isUnit, Ring.inverse_unit u⟩
  · have := hB₁_sa.isStarNormal
    have h0_null : (P.diag ξ) {0} = 0 := by
      have hrng := B₁.ker_sub_smul_eq_range_realSpectralPVM_singleton hB₁_sa (0 : ℝ)
      have hker : (B₁ - ((0 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E).ker = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro g hg; rw [LinearMap.mem_ker] at hg
        exact hB₁_inj g (by simpa using hg)
      rw [hker] at hrng
      have hp0 : P.proj {0} (measurableSet_singleton 0) ξ = 0 := by
        have hm : P.proj {0} (measurableSet_singleton 0) ξ ∈
            (P.proj {0} (measurableSet_singleton 0)).range := LinearMap.mem_range_self _ ξ
        rwa [← hrng, Submodule.mem_bot] at hm
      have hin := P.inner_proj {0} (measurableSet_singleton 0) ξ
      rw [hp0, inner_zero_right] at hin
      have hmr : (P.diag ξ).real {0} = 0 := Complex.ofReal_eq_zero.mp hin.symm
      exact (measureReal_eq_zero_iff (μ := P.diag ξ)).mp hmr
    have hc_null : (P.diag ξ) (Set.Icc 0 ‖B₁‖)ᶜ = 0 := by
      rw [B₁.realSpectralPVM_diag hB₁_sa ξ,
        Measure.map_apply (by fun_prop : Measurable fun z : spectrum ℂ B₁ ↦ (z : ℂ).re)
          measurableSet_Icc.compl]
      have hemp : (fun z : spectrum ℂ B₁ ↦ (z : ℂ).re) ⁻¹' (Set.Icc 0 ‖B₁‖)ᶜ = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz (hspec_Icc z)
      simp [hemp]
    have hall : (P.diag ξ) {t : ℝ | ¬ (0 < t ∧ t ≤ ‖B₁‖)} = 0 := by
      refine measure_mono_null (fun t ht ↦ ?_) (measure_union_null h0_null hc_null)
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · refine Or.inr fun hmem ↦ ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), hmem.2⟩
    exact ae_iff.mpr hall

private theorem pos_compact_one_add_smul_props
    (B : L2R3 →L[ℂ] L2R3) (hB_sa : IsSelfAdjoint B) (hB_comp : IsCompactOperator B)
    (hB_nn : ∀ u : L2R3, 0 ≤ (⟪u, B u⟫_ℂ).re) {b : ℝ} (hb : 0 ≤ b) :
    let A := (1 : L2R3 →L[ℂ] L2R3) + (b : ℂ) • B
    IsUnit A ∧ IsSelfAdjoint A ∧ ‖Ring.inverse A‖ ≤ 1 ∧
      ∀ x : L2R3, 0 ≤ (⟪x, Ring.inverse A x⟫_ℂ).re := by
  intro A
  have hA_sa : IsSelfAdjoint A := by
    simp [A, IsSelfAdjoint, star_add, star_smul, hB_sa.star_eq]
  have hA_coer (u : L2R3) : ‖u‖ ^ 2 ≤ (⟪u, A u⟫_ℂ).re := by
    dsimp only [A]
    rw [add_apply, one_apply_eq_self, _root_.smul_apply, inner_add_right, inner_smul_right,
      Complex.add_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hb (hB_nn u))
  have hA_norm (u : L2R3) : ‖u‖ ≤ ‖A u‖ := by
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · have hle := (hA_coer u).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm u (A u)))
      nlinarith
  have hAu : IsUnit A := isUnit_one_add_of_isCompactOperator
    (show IsCompactOperator ((b : ℂ) • ⇑B) from hB_comp.smul _)
    fun u hu ↦ norm_le_zero_iff.mp ((hA_norm u).trans (by rw [show A u = 0 from hu, norm_zero]))
  have hAR (x : L2R3) : A (Ring.inverse A x) = x := by
    change (A * Ring.inverse A) x = x
    rw [Ring.mul_inverse_cancel _ hAu, one_apply_eq_self]
  refine ⟨hAu, hA_sa, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [one_mul]; simpa only [hAR x] using hA_norm (Ring.inverse A x)
  · set u := Ring.inverse A x
    have heq : ⟪x, u⟫_ℂ = ⟪u, A u⟫_ℂ := by
      rw [← hAR x]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa u u
    rw [heq]; exact (sq_nonneg ‖u‖).trans (hA_coer u)

private theorem selfAdjoint_inverse_re_mono_and_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A₁ A₂ : E →L[ℂ] E} (hA₁_sa : IsSelfAdjoint A₁) (hA₂_sa : IsSelfAdjoint A₂)
    (hA₁_u : IsUnit A₁) (hA₂_u : IsUnit A₂)
    (hA₁_nn : ∀ x : E, 0 ≤ (⟪x, A₁ x⟫_ℂ).re)
    (hA₁₂_le : ∀ x : E, (⟪x, A₁ x⟫_ℂ).re ≤ (⟪x, A₂ x⟫_ℂ).re)
    (hA₂_inv_nn : ∀ x : E, 0 ≤ (⟪x, Ring.inverse A₂ x⟫_ℂ).re)
    {c M : ℝ} (hc : 0 ≤ c) (hM : 0 < M)
    (hnorm : ‖(c : ℂ) • Ring.inverse A₂‖ ≤ M) (ξ : E) :
    ‖((c : ℂ) • Ring.inverse A₂) ξ‖ ≤
      Real.sqrt (M * (‖ξ‖ * ‖((c : ℂ) • Ring.inverse A₁) ξ‖)) := by
  set u₁ := Ring.inverse A₁ ξ
  set u₂ := Ring.inverse A₂ ξ
  have hA₁u₁ : A₁ u₁ = ξ := by
    change (A₁ * Ring.inverse A₁) ξ = ξ; rw [Ring.mul_inverse_cancel _ hA₁_u, one_apply_eq_self]
  have hA₂u₂ : A₂ u₂ = ξ := by
    change (A₂ * Ring.inverse A₂) ξ = ξ; rw [Ring.mul_inverse_cancel _ hA₂_u, one_apply_eq_self]
  have hsym₁ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA₁_sa
  have hsym₂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA₂_sa
  have hcs : ((⟪u₂, A₁ u₁⟫_ℂ).re) ^ 2 ≤ (⟪u₂, A₁ u₂⟫_ℂ).re * (⟪u₁, A₁ u₁⟫_ℂ).re := by
    have hquad (t : ℝ) :
        0 ≤ (⟪u₂, A₁ u₂⟫_ℂ).re + 2 * t * (⟪u₂, A₁ u₁⟫_ℂ).re + t ^ 2 * (⟪u₁, A₁ u₁⟫_ℂ).re := by
      have h0 := hA₁_nn (u₂ + (t : ℂ) • u₁)
      have hconj : ⟪u₁, A₁ u₂⟫_ℂ = conj ⟪u₂, A₁ u₁⟫_ℂ := by
        rw [← inner_conj_symm]; exact congrArg conj (hsym₁ u₂ u₁)
      have hexp : ⟪u₂ + (t : ℂ) • u₁, A₁ (u₂ + (t : ℂ) • u₁)⟫_ℂ =
          ⟪u₂, A₁ u₂⟫_ℂ + (t : ℂ) * (⟪u₂, A₁ u₁⟫_ℂ + conj ⟪u₂, A₁ u₁⟫_ℂ) +
            ((t ^ 2 : ℝ) : ℂ) * ⟪u₁, A₁ u₁⟫_ℂ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, hconj]
        push_cast; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.conj_re] at h0
      linarith
    rcases (hA₁_nn u₁).eq_or_lt with h0 | hpos
    · by_contra hgt; push Not at hgt
      have hne : (⟪u₂, A₁ u₁⟫_ℂ).re ≠ 0 := by intro hz; rw [hz, ← h0] at hgt; norm_num at hgt
      have ht := hquad (-(((⟪u₂, A₁ u₂⟫_ℂ).re + 1) / (2 * (⟪u₂, A₁ u₁⟫_ℂ).re)))
      rw [← h0, mul_zero, add_zero] at ht
      have hmul : 2 * (-(((⟪u₂, A₁ u₂⟫_ℂ).re + 1) / (2 * (⟪u₂, A₁ u₁⟫_ℂ).re))) *
          (⟪u₂, A₁ u₁⟫_ℂ).re = -((⟪u₂, A₁ u₂⟫_ℂ).re + 1) := by field_simp [hne]
      linarith
    · have ht := hquad (-(⟪u₂, A₁ u₁⟫_ℂ).re / (⟪u₁, A₁ u₁⟫_ℂ).re)
      have hmul := mul_le_mul_of_nonneg_right ht hpos.le
      have hcalc : ((⟪u₂, A₁ u₂⟫_ℂ).re +
          2 * (-(⟪u₂, A₁ u₁⟫_ℂ).re / (⟪u₁, A₁ u₁⟫_ℂ).re) * (⟪u₂, A₁ u₁⟫_ℂ).re +
          (-(⟪u₂, A₁ u₁⟫_ℂ).re / (⟪u₁, A₁ u₁⟫_ℂ).re) ^ 2 * (⟪u₁, A₁ u₁⟫_ℂ).re) *
          (⟪u₁, A₁ u₁⟫_ℂ).re =
          (⟪u₂, A₁ u₂⟫_ℂ).re * (⟪u₁, A₁ u₁⟫_ℂ).re - ((⟪u₂, A₁ u₁⟫_ℂ).re) ^ 2 := by
        field_simp [hpos.ne']; ring
      linarith
  have hpair : ⟪u₂, A₁ u₁⟫_ℂ = ⟪u₂, A₂ u₂⟫_ℂ := by rw [hA₁u₁, hA₂u₂]
  rw [hpair] at hcs
  have hsq_le : ((⟪u₂, A₂ u₂⟫_ℂ).re) ^ 2 ≤ (⟪u₂, A₂ u₂⟫_ℂ).re * (⟪u₁, A₁ u₁⟫_ℂ).re :=
    hcs.trans (mul_le_mul_of_nonneg_right (hA₁₂_le u₂) (hA₁_nn u₁))
  have heq₂ : ⟪ξ, u₂⟫_ℂ = ⟪u₂, A₂ u₂⟫_ℂ := by rw [← hA₂u₂]; exact hsym₂ u₂ u₂
  have heq₁ : ⟪ξ, u₁⟫_ℂ = ⟪u₁, A₁ u₁⟫_ℂ := by rw [← hA₁u₁]; exact hsym₁ u₁ u₁
  have hmono_inv : (⟪ξ, u₂⟫_ℂ).re ≤ (⟪ξ, u₁⟫_ℂ).re := by
    rw [heq₂, heq₁]
    have hnn₂ : 0 ≤ (⟪u₂, A₂ u₂⟫_ℂ).re := by rw [← heq₂]; exact hA₂_inv_nn ξ
    rcases hnn₂.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hA₁_nn u₁
    · exact le_of_mul_le_mul_left (by rwa [sq] at hsq_le) hpos
  let F : E →L[ℂ] E := (c : ℂ) • Ring.inverse A₂
  let G : E →L[ℂ] E := (c : ℂ) • Ring.inverse A₁
  have hF_sa : IsSelfAdjoint F := by
    obtain ⟨u, hu⟩ := hA₂_u
    have hinv_sa : IsSelfAdjoint (Ring.inverse A₂) := by
      rw [← hu, Ring.inverse_unit, IsSelfAdjoint]
      have hst : star (↑u⁻¹ : E →L[ℂ] E) * A₂ = 1 := by
        rw [← hA₂_sa.star_eq, ← star_mul, show A₂ = (u : E →L[ℂ] E) from hu.symm,
          u.mul_inv, star_one]
      calc star (↑u⁻¹ : E →L[ℂ] E)
          = (star (↑u⁻¹ : E →L[ℂ] E) * A₂) * ↑u⁻¹ := by
              rw [mul_assoc, show A₂ * ↑u⁻¹ = 1 by rw [← hu]; exact u.mul_inv, mul_one]
        _ = ↑u⁻¹ := by rw [hst, one_mul]
    simp [F, IsSelfAdjoint, star_smul, hinv_sa.star_eq]
  have hF_nn (x : E) : 0 ≤ (⟪x, F x⟫_ℂ).re := by
    dsimp only [F]
    rw [_root_.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hA₂_inv_nn x)
  have hF_sq : ‖F ξ‖ ^ 2 ≤ M * (⟪ξ, F ξ⟫_ℂ).re := by
    have hsymF := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hF_sa
    have hquad (t : ℝ) : 0 ≤ (⟪ξ, F ξ⟫_ℂ).re + 2 * t * ‖F ξ‖ ^ 2 +
        t ^ 2 * (⟪F ξ, F (F ξ)⟫_ℂ).re := by
      have h0 := hF_nn (ξ + (t : ℂ) • F ξ)
      have h1 : ⟪ξ, F (F ξ)⟫_ℂ = (‖F ξ‖ : ℂ) ^ 2 :=
        (hsymF ξ (F ξ)).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (F ξ))
      have h2 : ⟪F ξ, F ξ⟫_ℂ = (‖F ξ‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (F ξ)
      have hexp : ⟪ξ + (t : ℂ) • F ξ, F (ξ + (t : ℂ) • F ξ)⟫_ℂ =
          ⟪ξ, F ξ⟫_ℂ + ((2 * t * ‖F ξ‖ ^ 2 : ℝ) : ℂ) +
            ((t ^ 2 : ℝ) : ℂ) * ⟪F ξ, F (F ξ)⟫_ℂ := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, h1, h2]
        push_cast; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0
      linarith
    have hFF_le : (⟪F ξ, F (F ξ)⟫_ℂ).re ≤ M * ‖F ξ‖ ^ 2 := by
      calc (⟪F ξ, F (F ξ)⟫_ℂ).re ≤ ‖⟪F ξ, F (F ξ)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖F ξ‖ * (‖F‖ * ‖F ξ‖) :=
            (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _))
        _ ≤ M * ‖F ξ‖ ^ 2 := by
            have hnorm' : ‖F‖ ≤ M := hnorm
            have := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm' (norm_nonneg (F ξ))) (norm_nonneg (F ξ))
            linarith [show ‖F ξ‖ * (M * ‖F ξ‖) = M * ‖F ξ‖ ^ 2 by ring]
    have ht := hquad (-M⁻¹)
    have hle := ht.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hFF_le (sq_nonneg (-M⁻¹))))
    have hcalc : 2 * (-M⁻¹) * ‖F ξ‖ ^ 2 + (-M⁻¹) ^ 2 * (M * ‖F ξ‖ ^ 2) =
        -M⁻¹ * ‖F ξ‖ ^ 2 := by field_simp [hM.ne']; ring
    have hle' : 0 ≤ (⟪ξ, F ξ⟫_ℂ).re - M⁻¹ * ‖F ξ‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle' hM.le
    have hcalc2 : M * ((⟪ξ, F ξ⟫_ℂ).re - M⁻¹ * ‖F ξ‖ ^ 2) =
        M * (⟪ξ, F ξ⟫_ℂ).re - ‖F ξ‖ ^ 2 := by field_simp [hM.ne']
    linarith
  have hFG_le : (⟪ξ, F ξ⟫_ℂ).re ≤ ‖ξ‖ * ‖G ξ‖ := by
    have hle_c : (⟪ξ, F ξ⟫_ℂ).re ≤ (⟪ξ, G ξ⟫_ℂ).re := by
      dsimp only [F, G]
      simp only [_root_.smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left hmono_inv hc
    exact hle_c.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm ξ (G ξ)))
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
    (Real.sqrt_le_sqrt (hF_sq.trans (mul_le_mul_of_nonneg_left hFG_le hM.le)))

/-- **Proposition 3.5(iii)**: in the singular regime `σ ≤ 3` (in
particular `σ ∈ (2, 3]`) with `V > 0` almost everywhere, `1 + ε^{2 - σ} η(ε) u(-\Delta + ε²λ)⁻¹v`
is eventually invertible, `F_ε^(λ)` is eventually uniformly bounded in operator norm, and
`F_ε^(λ) → 0` strongly on `L²(ℝ³)` as `ε → 0+`. -/
theorem tendsto_opFeps_zero_of_le_three_pos {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_pos : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 < V x)
    {η : ℝ → ℝ} (hη : IsScalingDistortion η) {σ : ℝ} (hσ3 : σ ≤ 3)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0,
      IsUnit ((1 : L2R3 →L[ℂ] L2R3) + ((max ε 0 ^ (2 - σ) * η ε : ℝ) : ℂ) •
        birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity))) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖opFeps η σ V hV lam hlam.le ε‖ ≤ M) ∧
      ∀ ξ : L2R3, Tendsto (fun ε : ℝ ↦ opFeps η σ V hV lam hlam.le ε ξ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, hη_nn_Icc, _, _⟩ := (isScalingDistortion_iff η).mp hη
  have hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V := hV_pos.mono fun _ hx ↦ hx.le
  obtain ⟨Mη, hMη_pos, hMη_bd⟩ := exists_le_of_isScalingDistortion hη
  set B₁ := posBirmanSchwingerOp V hV 1 zero_le_one
  have hB₁_sa : IsSelfAdjoint B₁ := isSelfAdjoint_posBirmanSchwingerOp hV zero_le_one
  set P := B₁.realSpectralPVM hB₁_sa
  let invSym (b : ℝ) := pvmInvSym ‖B₁‖ b
  obtain ⟨hinv_B₁, hdiag_all⟩ := compact_pos_selfAdjoint_pvm_props B₁ hB₁_sa
    (MeasureTheory.Lp.isCompactOperator_hilbertSchmidtIntegralOfKernel _)
    (fun φ ↦ (posBirmanSchwingerOp_nonneg_and_antitone hV one_pos le_rfl φ).1)
    (fun _ hg ↦ posBirmanSchwingerOp_one_injective hV hV_pos hg)
  have hunit_pos {μ b : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) :=
    pos_compact_one_add_smul_props (posBirmanSchwingerOp V hV μ hμ.le)
      (isSelfAdjoint_posBirmanSchwingerOp hV hμ.le)
      (MeasureTheory.Lp.isCompactOperator_hilbertSchmidtIntegralOfKernel _)
      (fun u ↦ (posBirmanSchwingerOp_nonneg_and_antitone hV hμ le_rfl u).1) hb
  set δ₀ : ℝ := min 1 (1 / Real.sqrt (lam + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by positivity)
  have hev_Ioo : Set.Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀_pos
  have hF_bd_on {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) δ₀) :
      ‖opFeps η σ V hV lam hlam.le ε‖ ≤ Mη := by
    have hm : max ε 0 = ε := max_eq_left hε.1.le
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    have hη_nn : 0 ≤ η ε := hη_nn_Icc ε ⟨hε.1.le, hε1⟩
    have hc_nn : 0 ≤ ε ^ (3 - σ) * η ε := mul_nonneg (Real.rpow_nonneg hε.1.le _) hη_nn
    have hc_le : ε ^ (3 - σ) * η ε ≤ Mη := by
      have hrp : ε ^ (3 - σ) ≤ 1 := Real.rpow_le_one hε.1.le hε1 (by linarith)
      calc ε ^ (3 - σ) * η ε ≤ 1 * Mη :=
            mul_le_mul hrp (hMη_bd ε ⟨hε.1.le, hε1⟩) hη_nn zero_le_one
        _ = Mη := one_mul Mη
    obtain ⟨_, _, hA₂_norm, _⟩ := hunit_pos (mul_pos (sq_pos_of_pos hε.1) hlam)
      (mul_nonneg (Real.rpow_nonneg hε.1.le (2 - σ)) hη_nn)
    rw [opFeps_def]
    simp only [hm, birmanSchwingerOp_eq_posBirmanSchwingerOp_of_ae_nonneg hV hV_nn]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    exact (mul_le_mul hc_le hA₂_norm (norm_nonneg _) hMη_pos.le).trans_eq (mul_one Mη)
  refine ⟨?_, ⟨Mη, hMη_pos.le, by filter_upwards [hev_Ioo] with ε hε; exact hF_bd_on hε⟩,
    fun ξ ↦ ?_⟩
  · filter_upwards [hev_Ioo] with ε hε
    have hm : max ε 0 = ε := max_eq_left hε.1.le
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    have hη_nn : 0 ≤ η ε := hη_nn_Icc ε ⟨hε.1.le, hε1⟩
    simp only [hm, birmanSchwingerOp_eq_posBirmanSchwingerOp_of_ae_nonneg hV hV_nn]
    exact (hunit_pos (mul_pos (sq_pos_of_pos hε.1) hlam)
      (mul_nonneg (Real.rpow_nonneg hε.1.le (2 - σ)) hη_nn)).1
  · have hdiag_Ioc : ∀ᵐ t : ℝ ∂(P.diag ξ), 0 < t ∧ t ≤ ‖B₁‖ := hdiag_all ξ
    let G (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
      ((max ε 0 ^ (3 - σ) * max (η ε) 0 : ℝ) : ℂ) •
        P.integral (invSym (max ε 0 ^ (2 - σ) * max (η ε) 0))
    have hG_tend : Tendsto (fun ε : ℝ ↦ ‖G ε ξ‖) (𝓝[>] 0) (𝓝 0) := by
      have hsq (ε : ℝ) : ‖G ε ξ‖ ^ 2 = ∫ t : ℝ,
          ‖((max ε 0 ^ (3 - σ) * max (η ε) 0 : ℝ) : ℂ) *
            invSym (max ε 0 ^ (2 - σ) * max (η ε) 0) t‖ ^ 2 ∂(P.diag ξ) := by
        dsimp only [G]; rw [← map_smul, P.norm_sq_integral_apply]; rfl
      have hlim_sq : Tendsto (fun ε : ℝ ↦ ‖G ε ξ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simp_rw [hsq]
        have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ ↦ Mη ^ 2)
          (Eventually.of_forall fun ε ↦
            ((((invSym _).measurable.const_mul _).norm.pow_const 2).aestronglyMeasurable))
          (by filter_upwards [hev_Ioo] with ε hε
              refine ae_of_all _ fun t ↦ ?_
              have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
              have hη_le : max (η ε) 0 ≤ Mη :=
                max_le (hMη_bd ε ⟨hε.1.le, hε1⟩) hMη_pos.le
              have hrp_le : max ε 0 ^ (3 - σ) ≤ 1 := by
                rw [max_eq_left hε.1.le]; exact Real.rpow_le_one hε.1.le hε1 (by linarith)
              have hinv_le : ‖invSym (max ε 0 ^ (2 - σ) * max (η ε) 0) t‖ ≤ 1 :=
                (invSym _).norm_coe_le_norm t |>.trans
                  ((TauCeti.BoundedBorelFunction.norm_le zero_le_one).mpr fun s ↦ by
                    simp only [invSym, pvmInvSym, TauCeti.BoundedBorelFunction.ofFunction_apply]
                    split_ifs with hs
                    · set bb := max (max ε 0 ^ (2 - σ) * max (η ε) 0) 0
                      have hbb : 0 ≤ bb := le_max_right _ _
                      have hden_pos : 0 < 1 + bb * s :=
                        add_pos_of_pos_of_nonneg one_pos (mul_nonneg hbb hs.1)
                      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
                      exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg hbb hs.1])
                    · simp)
              have hc0 : 0 ≤ max ε 0 ^ (3 - σ) * max (η ε) 0 :=
                mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_max_right _ _)
              rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hc0]
              have hprod : max ε 0 ^ (3 - σ) * max (η ε) 0 *
                  ‖invSym (max ε 0 ^ (2 - σ) * max (η ε) 0) t‖ ≤ Mη := by
                calc max ε 0 ^ (3 - σ) * max (η ε) 0 *
                      ‖invSym (max ε 0 ^ (2 - σ) * max (η ε) 0) t‖
                    ≤ (1 * Mη) * 1 := mul_le_mul
                        (mul_le_mul hrp_le hη_le (le_max_right _ _) zero_le_one)
                        hinv_le (norm_nonneg _) (mul_nonneg zero_le_one hMη_pos.le)
                  _ = Mη := by ring
              exact pow_le_pow_left₀ (mul_nonneg hc0 (norm_nonneg _)) hprod 2)
          (integrable_const (Mη ^ 2))
          (hdiag_Ioc.mono fun t ht ↦ by
            have hmaj : Tendsto (fun ε : ℝ ↦ (ε / t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
              simpa [zero_div] using
                (((continuous_id.tendsto (0 : ℝ)).div_const t).pow 2).mono_left
                  (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hmaj
            filter_upwards [hev_Ioo] with ε hε
            have hm : max ε 0 = ε := max_eq_left hε.1.le
            have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
            have hη_nn : 0 ≤ η ε := hη_nn_Icc ε ⟨hε.1.le, hε1⟩
            have ht_Icc : t ∈ Set.Icc 0 ‖B₁‖ := ⟨ht.1.le, ht.2⟩
            have hb_nn' : 0 ≤ ε ^ (2 - σ) * η ε :=
              mul_nonneg (Real.rpow_nonneg hε.1.le _) hη_nn
            have hc_nn' : 0 ≤ ε ^ (3 - σ) * η ε :=
              mul_nonneg (Real.rpow_nonneg hε.1.le _) hη_nn
            have hden_pos : 0 < 1 + ε ^ (2 - σ) * η ε * t :=
              add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb_nn' ht.1.le)
            simp only [invSym, pvmInvSym, TauCeti.BoundedBorelFunction.ofFunction_apply,
              ht_Icc, ↓reduceIte]
            simp only [hm, max_eq_left hη_nn, max_eq_left hb_nn']
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hc_nn', Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le)]
            refine pow_le_pow_left₀ (mul_nonneg hc_nn' (inv_nonneg.mpr hden_pos.le)) ?_ 2
            rcases hη_nn.eq_or_lt with hη0 | hη_pos
            · simp only [← hη0, mul_zero, zero_mul, add_zero, inv_one]
              exact div_nonneg hε.1.le ht.1.le
            · have hden_gt : ε ^ (2 - σ) * η ε * t ≤ 1 + ε ^ (2 - σ) * η ε * t := by linarith
              have hrp_div : ε ^ (3 - σ) / ε ^ (2 - σ) = ε := by
                rw [← Real.rpow_sub hε.1, show (3 - σ) - (2 - σ) = 1 by ring, Real.rpow_one]
              calc ε ^ (3 - σ) * η ε * (1 + ε ^ (2 - σ) * η ε * t)⁻¹
                  ≤ ε ^ (3 - σ) * η ε * (ε ^ (2 - σ) * η ε * t)⁻¹ :=
                    mul_le_mul_of_nonneg_left
                      (inv_anti₀ (mul_pos (mul_pos (Real.rpow_pos_of_pos hε.1 _) hη_pos) ht.1)
                        hden_gt) hc_nn'
                _ = (ε ^ (3 - σ) / ε ^ (2 - σ)) / t := by
                    field_simp [(Real.rpow_pos_of_pos hε.1 (2 - σ)).ne', hη_pos.ne', ht.1.ne']
                _ = ε / t := by rw [hrp_div])
        simpa using ht
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq; rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun ε ↦ by
        dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmaj : Tendsto (fun ε : ℝ ↦ Real.sqrt (Mη * (‖ξ‖ * ‖G ε ξ‖))) (𝓝[>] 0) (𝓝 0) := by
      have hprod_z : Tendsto (fun ε : ℝ ↦ Mη * (‖ξ‖ * ‖G ε ξ‖)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hG_tend.const_mul ‖ξ‖).const_mul Mη
      have hrt := (Real.continuous_sqrt.tendsto 0).comp hprod_z
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun _ ↦ rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [hev_Ioo] with ε hε
    rw [sub_zero]
    have hm : max ε 0 = ε := max_eq_left hε.1.le
    have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    have hη_nn : 0 ≤ η ε := hη_nn_Icc ε ⟨hε.1.le, hε1⟩
    have hμ_pos : 0 < ε ^ 2 * lam := mul_pos (sq_pos_of_pos hε.1) hlam
    have hμ_le1 : ε ^ 2 * lam ≤ 1 := by
      have hlt : ε ≤ 1 / Real.sqrt (lam + 1) := hε.2.le.trans (min_le_right _ _)
      have hsq := pow_le_pow_left₀ hε.1.le hlt 2
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hsq
      nlinarith [sq_nonneg ε]
    set b : ℝ := ε ^ (2 - σ) * η ε
    have hb_nn : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hε.1.le _) hη_nn
    set c : ℝ := ε ^ (3 - σ) * η ε
    have hc_nn : 0 ≤ c := mul_nonneg (Real.rpow_nonneg hε.1.le _) hη_nn
    let A₁ : L2R3 →L[ℂ] L2R3 := (1 : L2R3 →L[ℂ] L2R3) + (b : ℂ) • B₁
    let B₂ : L2R3 →L[ℂ] L2R3 := posBirmanSchwingerOp V hV (ε ^ 2 * lam) hμ_pos.le
    let A₂ : L2R3 →L[ℂ] L2R3 := (1 : L2R3 →L[ℂ] L2R3) + (b : ℂ) • B₂
    obtain ⟨hA₁_u, hA₁_inv⟩ := hinv_B₁ hb_nn
    obtain ⟨_, hA₁_sa, _, _⟩ := hunit_pos one_pos hb_nn
    obtain ⟨hA₂_u, hA₂_sa, _, hA₂_nn⟩ := hunit_pos hμ_pos hb_nn
    have hF_eq : opFeps η σ V hV lam hlam.le ε = (c : ℂ) • Ring.inverse A₂ := by
      rw [opFeps_def]
      simp only [hm, birmanSchwingerOp_eq_posBirmanSchwingerOp_of_ae_nonneg hV hV_nn]
      rfl
    have hG_eq : G ε = (c : ℂ) • Ring.inverse A₁ := by
      dsimp only [G]; simp only [hm, max_eq_left hη_nn]; rw [← hA₁_inv]
    have hA₁_nn (x : L2R3) : 0 ≤ (⟪x, A₁ x⟫_ℂ).re := by
      dsimp only [A₁]
      rw [add_apply, one_apply_eq_self, _root_.smul_apply, inner_add_right, inner_smul_right,
        Complex.add_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ),
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact add_nonneg (sq_nonneg ‖x‖)
        (mul_nonneg hb_nn (posBirmanSchwingerOp_nonneg_and_antitone hV one_pos le_rfl x).1)
    have hA₁₂_le (x : L2R3) : (⟪x, A₁ x⟫_ℂ).re ≤ (⟪x, A₂ x⟫_ℂ).re := by
      dsimp only [A₁, A₂]
      simp only [add_apply, one_apply_eq_self, _root_.smul_apply, inner_add_right,
        inner_smul_right, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (posBirmanSchwingerOp_nonneg_and_antitone hV hμ_pos hμ_le1 x).2 hb_nn)
    rw [hF_eq, hG_eq]
    exact selfAdjoint_inverse_re_mono_and_sq_le hA₁_sa hA₂_sa hA₁_u hA₂_u hA₁_nn hA₁₂_le hA₂_nn
      hc_nn hMη_pos (hF_eq ▸ hF_bd_on hε) ξ

end Papers.arxiv_2209_07207
