module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.PicardDecompositions

/-!
# Picard Squared Energy Error Estimates and $O(\sqrt{\tau})$ Contraction

This module formalizes the repaired squared energy error estimates for frozen-state Picard
linearization of backward-Euler discretizations on closed subspaces $W \le \mathbf{V} =
[H^1_0(\Omega)]^N$ under both symmetric and asymmetric inter-continuum exchange, together with
the unconditional $[L^2(\Omega)]^N$ and $[H^1_0(\Omega)]^N$ geometric contraction theorem
(`arXiv:2205.11294v1`, Appendix A) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.subspacePicardMap_diff_sq_le_of_symmetric`,
  `Papers.arxiv_2205_11294.subspacePicardMap_diff_sq_le_of_asymmetric`: two-point squared
  energy contraction bounds for `subspacePicardMap` under symmetric and asymmetric exchange.
- `Papers.arxiv_2205_11294.picard_error_sq_le_of_symmetric`,
  `Papers.arxiv_2205_11294.picard_error_sq_le_of_asymmetric`: repaired squared Picard error
  inequalities against a backward-Euler solution.
- `Papers.arxiv_2205_11294.picard_l2_contraction`: sharp $[L^2(\Omega)]^N$ and
  $[H^1_0(\Omega)]^N$ geometric iterate contraction and uniqueness without any positive
  error lower bound.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Appendix A: `\eqref{in1xi}` and repaired global contraction replacing
  `\eqref{in1xi2}`--`\eqref{re6}`.

## Formalization notes

- `Papers/arxiv_2205_11294/README.md` (`## Formalization Notes`): Appendix A assumes a uniform
  positive lower bound $0 < M_l \le \|p_l^{n+1} - p_{l,s+1}\|$ (`line 2617`), uses
  $\|e_i - e_l\| \le \|\mathbf{e}\|$ (`\eqref{nvvf}`) on signed iterate errors (`\eqref{in1xi}`),
  and drops squares linearly (`\eqref{in1xi2}`--`\eqref{re6}`). Here the squared energy estimates
  and square-root contraction rate
  $\lambda_{\mathrm{Pic}}(\tau) = \sqrt{C_{\mathrm{lip}} / (\tau^{-1} - C_\beta)}$ yield
  unconditional $O(\sqrt{\tau})$ convergence without any lower bound.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

section EnergyProofs

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [abs_le.mp (sq_le_sq.mp h)]

private lemma young_diff_pointwise {κ_min L M u g kv r : ℝ} (hκ : 0 < κ_min)
    (hkv : κ_min ≤ kv) (hr : |r| ≤ (L * M) * |u| * g) :
    (κ_min / 2) * g ^ 2 - (L ^ 2 * M ^ 2 / (2 * κ_min)) * u ^ 2 ≤ kv * g ^ 2 + r := by
  have hcoerc : κ_min * g ^ 2 ≤ kv * g ^ 2 := mul_le_mul_of_nonneg_right hkv (sq_nonneg g)
  have hsq : 0 ≤ (κ_min * g - L * M * |u|) ^ 2 / (2 * κ_min) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid : (κ_min / 2) * g ^ 2 + (L ^ 2 * M ^ 2 / (2 * κ_min)) * |u| ^ 2 - L * M * |u| * g =
      (κ_min * g - L * M * |u|) ^ 2 / (2 * κ_min) := by field_simp [hκ.ne']; ring
  rw [sq_abs] at hid
  linarith only [hcoerc, hsq, hid, (abs_le.mp hr).1]

private lemma young_exch_pointwise {β₀ β₁ M L du₁ du₂ dq δ de qv : ℝ} (hβ₀ : 0 < β₀)
    (hβ : β₀ ≤ β₁) (hM : 0 ≤ M) (_hL : 0 ≤ L) (hqv : β₀ ≤ qv) (hdq : |dq| ≤ 2 * M)
    (hδ : |δ| ≤ L * Real.sqrt (du₁ ^ 2 + du₂ ^ 2)) :
    (-(2 * (M ^ 2 * L ^ 2 / β₀)) * (du₁ ^ 2 + du₂ ^ 2) ≤ qv * de ^ 2 + δ * dq * de) ∧
      (-β₁ * de ^ 2 - (M ^ 2 * L ^ 2 / β₀) * (du₁ ^ 2 + du₂ ^ 2) ≤ δ * dq * de) := by
  have hβ₁ : 0 < β₁ := hβ₀.trans_le hβ
  have hdq_sq : dq ^ 2 ≤ 4 * M ^ 2 := by nlinarith [sq_abs dq, abs_nonneg dq]
  have hδ_sq : δ ^ 2 ≤ L ^ 2 * (du₁ ^ 2 + du₂ ^ 2) := by
    have hsq := mul_self_le_mul_self (abs_nonneg δ) hδ
    rwa [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity), sq_abs] at hsq
  have hprod : (δ * dq) ^ 2 ≤ 4 * M ^ 2 * L ^ 2 * (du₁ ^ 2 + du₂ ^ 2) := by
    rw [mul_pow]
    exact (mul_le_mul hδ_sq hdq_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hdiv₀ : (δ * dq) ^ 2 / (4 * β₀) ≤ (M ^ 2 * L ^ 2 / β₀) * (du₁ ^ 2 + du₂ ^ 2) := by
    calc (δ * dq) ^ 2 / (4 * β₀)
        ≤ (4 * M ^ 2 * L ^ 2 * (du₁ ^ 2 + du₂ ^ 2)) / (4 * β₀) :=
          div_le_div_of_nonneg_right hprod (by positivity)
      _ = (M ^ 2 * L ^ 2 / β₀) * (du₁ ^ 2 + du₂ ^ 2) := by field_simp [hβ₀.ne']
  have hdiv₁ : (δ * dq) ^ 2 / (4 * β₁) ≤ (M ^ 2 * L ^ 2 / β₀) * (du₁ ^ 2 + du₂ ^ 2) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hβ])).trans hdiv₀
  have hq_ge : β₀ * de ^ 2 ≤ qv * de ^ 2 := mul_le_mul_of_nonneg_right hqv (sq_nonneg _)
  have hc₀ : 0 ≤ (2 * β₀ * de + δ * dq) ^ 2 / (4 * β₀) := div_nonneg (sq_nonneg _) (by positivity)
  have hid₀ : β₀ * de ^ 2 + δ * dq * de + (δ * dq) ^ 2 / (4 * β₀) =
      (2 * β₀ * de + δ * dq) ^ 2 / (4 * β₀) := by field_simp [hβ₀.ne']; ring
  have hc₁ : 0 ≤ (2 * β₁ * de + δ * dq) ^ 2 / (4 * β₁) := div_nonneg (sq_nonneg _) (by positivity)
  have hid₁ : β₁ * de ^ 2 + δ * dq * de + (δ * dq) ^ 2 / (4 * β₁) =
      (2 * β₁ * de + δ * dq) ^ 2 / (4 * β₁) := by field_simp [hβ₁.ne']; ring
  have hnn : 0 ≤ (M ^ 2 * L ^ 2 / β₀) * (du₁ ^ 2 + du₂ ^ 2) := by positivity
  have hmul2 : -(2 * (M ^ 2 * L ^ 2 / β₀)) * (du₁ ^ 2 + du₂ ^ 2) =
      -2 * ((M ^ 2 * L ^ 2 / β₀) * (du₁ ^ 2 + du₂ ^ 2)) := by ring
  exact ⟨by linarith only [hdiv₀, hq_ge, hc₀, hid₀, hnn, hmul2],
    by linarith only [hdiv₁, hc₁, hid₁]⟩

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max L_κ : ℝ}
  {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max L_Q : ℝ}

private theorem integrable_value_sub_sq (u v : RichardsSpace Ω) :
    Integrable (fun x ↦ (TauCeti.W1p.value u.1 x - TauCeti.W1p.value v.1 x) ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  have hsub : TauCeti.W1p.value (u - v).1 = TauCeti.W1p.value u.1 - TauCeti.W1p.value v.1 := by
    rw [← TauCeti.W1p0.valueL_apply (u - v), TauCeti.W1p0.valueL.map_sub u v,
      TauCeti.W1p0.valueL_apply u, TauCeti.W1p0.valueL_apply v]
  refine (Lp.memLp (TauCeti.W1p.value (u - v).1)).integrable_sq.congr ?_
  filter_upwards [hsub ▸ Lp.coeFn_sub (TauCeti.W1p.value u.1) (TauCeti.W1p.value v.1)] with x hx
  rw [hx, Pi.sub_apply]

private theorem integral_value_sub_sq_eq (u v : RichardsSpace Ω) :
    ∫ x in Ω, (TauCeti.W1p.value u.1 x - TauCeti.W1p.value v.1 x) ^ 2 =
      ‖TauCeti.W1p0.valueL (u - v)‖ ^ 2 := by
  have hsub : TauCeti.W1p.value (u - v).1 = TauCeti.W1p.value u.1 - TauCeti.W1p.value v.1 := by
    rw [← TauCeti.W1p0.valueL_apply (u - v), TauCeti.W1p0.valueL.map_sub u v,
      TauCeti.W1p0.valueL_apply u, TauCeti.W1p0.valueL_apply v]
  have hn : ‖TauCeti.W1p0.valueL (u - v)‖ ^ 2 =
      ∫ x in Ω, (TauCeti.W1p.value (u - v).1 x) ^ 2 :=
    (congrArg (fun z ↦ ‖z‖ ^ 2) (TauCeti.W1p0.valueL_apply (u - v))).trans
      (TauCeti.W1p.integral_value_sq_eq_norm_value_sq (u - v).1).symm
  refine (integral_congr_ae ?_).trans hn.symm
  filter_upwards [hsub ▸ Lp.coeFn_sub (TauCeti.W1p.value u.1) (TauCeti.W1p.value v.1)] with x hx
  rw [hx, Pi.sub_apply]

private theorem sum_norm_value_sub_sq (u v : MultiContinuumSpace N Ω) :
    ∑ i : Fin N, ‖TauCeti.W1p0.valueL (u i - v i)‖ ^ 2 =
      ‖multiContinuumValueL N Ω (u - v)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [multiContinuumValueL_apply_eq_valueL (u - v) i]; rfl

private theorem sum_pair_integral_value_sub_sq (u₁ u₂ : MultiContinuumSpace N Ω) :
    ∑ i : Fin N, ∑ l : Fin N, (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 +
        ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) =
      2 * (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 := by
  have h1 : ∑ i : Fin N, ∑ _l : Fin N, ‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 =
      (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, sum_norm_value_sub_sq]
  have h2 : ∑ _i : Fin N, ∑ l : Fin N, ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2 =
      (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 := by
    simp_rw [sum_norm_value_sub_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [Finset.sum_add_distrib, h1, h2]; ring

private theorem integrable_exchange_res (hQ : IsExchangeFamily Q β_min β_max)
    (i l : Fin N) (u₁ u₂ q : MultiContinuumSpace N Ω) (w : RichardsSpace Ω) :
    Integrable (fun x ↦
      (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
          Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
        (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
        TauCeti.W1p.value w.1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  have h (u : MultiContinuumSpace N Ω) : Integrable (fun x ↦
      Q i l x (TauCeti.W1p.value (u i).1 x) (TauCeti.W1p.value (u l).1 x) *
        (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
        TauCeti.W1p.value w.1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l u (TauCeti.W1p.value (q i).1)
        (TauCeti.W1p.value w.1)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l u (TauCeti.W1p.value (q l).1)
        (TauCeti.W1p.value w.1))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.sub_apply]; ring)
  exact ((h u₁).sub (h u₂)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.sub_apply]; ring)

private theorem diffusion_sub_decomp_ge (hκ : IsConductivityFamily κ κ_min κ_max)
    (hκ_lip : IsStateLipschitzConductivity κ L_κ) (u₁ u₂ p q : MultiContinuumSpace N Ω)
    {M_grad : ℝ} (hbdd_grad : ∀ i : Fin N,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ‖TauCeti.W1p.gradient (q i).1 x‖ ≤ M_grad) :
    (κ_min / 2) * multiContinuumGradNormSq (p - q) -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 ≤
      ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i (u₁ i) (p i) (p i - q i) -
        richardsDiffusionIntegral κ Ω i (u₂ i) (q i) (p i - q i)) := by
  rw [multiContinuumGradNormSq_eq_sum_integral, ← sum_norm_value_sub_sq, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hg_int : Integrable (fun x ↦ (κ_min / 2) * ‖TauCeti.W1p.gradient ((p - q) i).1 x‖ ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((Lp.memLp (TauCeti.W1p.gradient ((p - q) i).1)).norm.integrable_sq).const_mul (κ_min / 2)
  have hv_int : Integrable (fun x ↦ (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
      (TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    (integrable_value_sub_sq (u₁ i) (u₂ i)).const_mul _
  have hd_int : Integrable (fun x ↦ κ i x (TauCeti.W1p.value (u₁ i).1 x) *
      ⟪TauCeti.W1p.gradient (p i - q i).1 x, TauCeti.W1p.gradient (p i - q i).1 x⟫_ℝ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    integrable_richardsDiffusionIntegrand hκ Ω i (u₁ i) (p i - q i) (p i - q i)
  have hr_int : Integrable (fun x ↦
      (κ i x (TauCeti.W1p.value (u₁ i).1 x) - κ i x (TauCeti.W1p.value (u₂ i).1 x)) *
        ⟪TauCeti.W1p.gradient (q i).1 x, TauCeti.W1p.gradient (p i - q i).1 x⟫_ℝ)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsDiffusionIntegrand hκ Ω i (u₁ i) (q i) (p i - q i)).sub
      (integrable_richardsDiffusionIntegrand hκ Ω i (u₂ i) (q i) (p i - q i))).congr
      (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)
  have hlhs_eq : (κ_min / 2) * (∫ x in Ω, ‖TauCeti.W1p.gradient ((p - q) i).1 x‖ ^ 2) -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) * ‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 =
      ∫ x in Ω, ((κ_min / 2) * ‖TauCeti.W1p.gradient ((p - q) i).1 x‖ ^ 2 -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
          (TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2) := by
    have h1 : (κ_min / 2) * (∫ x in Ω, ‖TauCeti.W1p.gradient ((p - q) i).1 x‖ ^ 2) =
        ∫ x in Ω, (κ_min / 2) * ‖TauCeti.W1p.gradient ((p - q) i).1 x‖ ^ 2 :=
      (integral_const_mul _ _).symm
    have h2 : (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) * ‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 =
        ∫ x in Ω, (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
          (TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2 :=
      (congrArg (_ * ·) (integral_value_sub_sq_eq (u₁ i) (u₂ i)).symm).trans
        (integral_const_mul _ _).symm
    exact (congrArg₂ (· - ·) h1 h2).trans (integral_sub hg_int hv_int).symm
  have hrhs_eq : richardsDiffusionIntegral κ Ω i (u₁ i) (p i) (p i - q i) -
        richardsDiffusionIntegral κ Ω i (u₂ i) (q i) (p i - q i) =
      ∫ x in Ω, (κ i x (TauCeti.W1p.value (u₁ i).1 x) *
          ⟪TauCeti.W1p.gradient (p i - q i).1 x, TauCeti.W1p.gradient (p i - q i).1 x⟫_ℝ +
        (κ i x (TauCeti.W1p.value (u₁ i).1 x) - κ i x (TauCeti.W1p.value (u₂ i).1 x)) *
          ⟪TauCeti.W1p.gradient (q i).1 x, TauCeti.W1p.gradient (p i - q i).1 x⟫_ℝ) := by
    have hsp := richardsDiffusionIntegral_sub_decomp_gen hκ Ω i (u₁ i) (u₂ i) (p i) (q i)
      (p i - q i)
    have hdd := richardsDiffusionIntegral_def κ Ω i (u₁ i) (p i - q i) (p i - q i)
    exact hsp.trans ((congrArg (· + _) hdd).trans (integral_add hd_int hr_int).symm)
  refine hlhs_eq.trans_le ((integral_mono_ae (hg_int.sub hv_int) (hd_int.add hr_int) ?_).trans_eq
    hrhs_eq.symm)
  filter_upwards [hbdd_grad i] with x hxg
  rw [Pi.sub_apply, Pi.add_apply, real_inner_self_eq_norm_sq]
  refine young_diff_pointwise hκ.pos (hκ.bounds i x _).1 ?_
  have hκ_l := isStateLipschitzConductivity_iff.mp hκ_lip
  have hgpq : TauCeti.W1p.gradient (p i - q i).1 x = TauCeti.W1p.gradient ((p - q) i).1 x := rfl
  rw [abs_mul, hgpq]
  exact (mul_le_mul (hκ_l.2 i x _ _)
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxg (norm_nonneg _)))
    (abs_nonneg _) (mul_nonneg hκ_l.1 (abs_nonneg _))).trans_eq (by ring)

private theorem integrable_exchange_res_diff (hQ : IsExchangeFamily Q β_min β_max)
    (i l : Fin N) (u₁ u₂ q e : MultiContinuumSpace N Ω) :
    Integrable (fun x ↦ (Q i l x (TauCeti.W1p.value (u₁ i).1 x)
        (TauCeti.W1p.value (u₁ l).1 x) -
          Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
        (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
        (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
  ((integrable_exchange_res hQ i l u₁ u₂ q (e i)).sub
    (integrable_exchange_res hQ i l u₁ u₂ q (e l))).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.sub_apply]; ring)

private theorem exchange_res_symm (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (u₁ u₂ q e : MultiContinuumSpace N Ω) :
    ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          TauCeti.W1p.value (e i).1 x =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) := by
  have hQ_s := isSymmetricExchange_iff.mp hQ_symm
  have hswap : ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          TauCeti.W1p.value (e i).1 x =
      ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q l).1 x - TauCeti.W1p.value (q i).1 x) *
          TauCeti.W1p.value (e l).1 x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hQ_s l i x (TauCeti.W1p.value (u₁ l).1 x) (TauCeti.W1p.value (u₁ i).1 x),
      hQ_s l i x (TauCeti.W1p.value (u₂ l).1 x) (TauCeti.W1p.value (u₂ i).1 x)]
  have hdouble : 2 * (∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          TauCeti.W1p.value (e i).1 x) =
      ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) := by
    refine (two_mul _).trans ((congrArg (_ + ·) hswap).trans ((Finset.sum_add_distrib).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm.trans
        (Finset.sum_congr rfl fun l _ ↦ ?_))))
    have hneg : (∫ x in Ω, (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
          Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
        (TauCeti.W1p.value (q l).1 x - TauCeti.W1p.value (q i).1 x) *
        TauCeti.W1p.value (e l).1 x) =
      -∫ x in Ω, (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
          Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
        (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
        TauCeti.W1p.value (e l).1 x := by
      rw [← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have h1 := integrable_exchange_res hQ i l u₁ u₂ q (e i)
    have h2 := integrable_exchange_res hQ i l u₁ u₂ q (e l)
    exact (congrArg (_ + ·) hneg).trans ((sub_eq_add_neg _ _).symm.trans
      ((integral_sub h1 h2).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; ring))))
  exact (by ring : _ = (1 / 2 : ℝ) * (2 * _)).trans (congrArg ((1 / 2 : ℝ) * ·) hdouble)

private theorem integrable_exchange_self (hQ : IsExchangeFamily Q β_min β_max)
    (i l : Fin N) (u₁ e : MultiContinuumSpace N Ω) :
    Integrable (fun x ↦ Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) *
      (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) *
      (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  have ha : Integrable (fun x ↦ Q i l x (TauCeti.W1p.value (u₁ i).1 x)
      (TauCeti.W1p.value (u₁ l).1 x) *
        (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) *
        TauCeti.W1p.value (e i).1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l u₁ (TauCeti.W1p.value (e i).1)
        (TauCeti.W1p.value (e i).1)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l u₁ (TauCeti.W1p.value (e l).1)
        (TauCeti.W1p.value (e i).1))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.sub_apply]; ring)
  have hb : Integrable (fun x ↦ Q i l x (TauCeti.W1p.value (u₁ i).1 x)
      (TauCeti.W1p.value (u₁ l).1 x) *
        (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) *
        TauCeti.W1p.value (e l).1 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_richardsExchangeIntegrand hQ Ω i l u₁ (TauCeti.W1p.value (e i).1)
        (TauCeti.W1p.value (e l).1)).sub
      (integrable_richardsExchangeIntegrand hQ Ω i l u₁ (TauCeti.W1p.value (e l).1)
        (TauCeti.W1p.value (e l).1))).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Pi.sub_apply]; ring)
  exact (ha.sub hb).congr (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Pi.sub_apply]; ring)

private theorem exchange_symm_pair_le (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) {M_val : ℝ} (hMv : 0 ≤ M_val)
    (u₁ u₂ q e : MultiContinuumSpace N Ω)
    (hbdd_val : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (q i).1 x| ≤ M_val) (i l : Fin N) :
    -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
        (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) ≤
      ∫ x in Ω, (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) *
          (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) ^ 2 +
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x)) := by
  have hQ_l := isStateLipschitzExchange_iff.mp hQ_lip
  have hint_u : Integrable (fun x ↦ -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
      ((TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2 +
        (TauCeti.W1p.value (u₁ l).1 x - TauCeti.W1p.value (u₂ l).1 x) ^ 2))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    ((integrable_value_sub_sq (u₁ i) (u₂ i)).add
      (integrable_value_sub_sq (u₁ l) (u₂ l))).const_mul (-(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)))
  have hlhs_int : -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
        (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) =
      ∫ x in Ω, -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
        ((TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2 +
          (TauCeti.W1p.value (u₁ l).1 x - TauCeti.W1p.value (u₂ l).1 x) ^ 2) := by
    have hadd := (congrArg₂ (· + ·) (integral_value_sub_sq_eq (u₁ i) (u₂ i)).symm
      (integral_value_sub_sq_eq (u₁ l) (u₂ l)).symm).trans
      (integral_add (integrable_value_sub_sq (u₁ i) (u₂ i))
        (integrable_value_sub_sq (u₁ l) (u₂ l))).symm
    exact (congrArg (_ * ·) hadd).trans (integral_const_mul _ _).symm
  have hrhs_int : ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) ^ 2 +
          (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
              Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
            (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x)) =
      ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) +
          (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
              Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
            (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  refine hlhs_int.trans_le ((integral_mono_ae hint_u
    ((integrable_exchange_self hQ i l u₁ e).add (integrable_exchange_res_diff hQ i l u₁ u₂ q e))
    ?_).trans_eq hrhs_int.symm)
  filter_upwards [hbdd_val i, hbdd_val l] with x hqi hql
  rw [Pi.add_apply, mul_assoc, ← sq]
  exact (young_exch_pointwise hQ.pos ((hQ.bounds i l x 0 0).1.trans (hQ.bounds i l x 0 0).2) hMv
    hQ_l.1 (hQ.bounds i l x _ _).1 ((abs_sub _ _).trans (by linarith only [hqi, hql]))
    (hQ_l.2 i l x _ _ _ _)).1

private theorem exchange_sub_decomp_ge_of_symmetric (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hQ_lip : IsStateLipschitzExchange Q L_Q)
    {M_val : ℝ} (hMv : 0 ≤ M_val) (u₁ u₂ p q : MultiContinuumSpace N Ω)
    (hbdd_val : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (q i).1 x| ≤ M_val) :
    -(2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
        ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 ≤
      ∑ i : Fin N, (richardsExchangeIntegral Q Ω i u₁ p (p i - q i) -
        richardsExchangeIntegral Q Ω i u₂ q (p i - q i)) := by
  let e := p - q
  have hres_symm := exchange_res_symm hQ hQ_symm u₁ u₂ q e
  have hdecomp : ∑ i : Fin N, (richardsExchangeIntegral Q Ω i u₁ p (p i - q i) -
        richardsExchangeIntegral Q Ω i u₂ q (p i - q i)) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x) ^ 2 +
          (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
              Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
            (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
            (TauCeti.W1p.value (e i).1 x - TauCeti.W1p.value (e l).1 x)) := by
    have h1 := sum_richardsExchangeForm_eq_half_sum hQ hQ_symm Ω u₁ e e
    simp only [richardsExchangeForm_apply] at h1
    have hsum_sp : ∑ i : Fin N, (richardsExchangeIntegral Q Ω i u₁ p (p i - q i) -
          richardsExchangeIntegral Q Ω i u₂ q (p i - q i)) =
        (∑ i : Fin N, richardsExchangeIntegral Q Ω i u₁ e (e i)) +
          ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
            (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
                Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
              (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
              TauCeti.W1p.value (e i).1 x :=
      (Finset.sum_congr rfl fun i _ ↦
        richardsExchangeIntegral_sub_decomp_gen hQ Ω i u₁ u₂ p q (p i - q i)).trans
        Finset.sum_add_distrib
    refine hsum_sp.trans ((congrArg₂ (· + ·) h1 hres_symm).trans ((mul_add _ _ _).symm.trans
      (congrArg (_ * ·) ((Finset.sum_add_distrib).symm.trans (Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_add_distrib).symm.trans (Finset.sum_congr rfl fun l _ ↦ ?_))))))
    exact ((integral_add (integrable_exchange_self hQ i l u₁ e)
      (integrable_exchange_res_diff hQ i l u₁ u₂ q e)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)))
  have hlhs_rew : -(2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
        ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ l : Fin N,
        -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
          (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) := by
    have hp := sum_pair_integral_value_sub_sq u₁ u₂
    have hmul : -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
          (2 * (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2) =
        ∑ i : Fin N, ∑ l : Fin N, -(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
          (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) :=
      (congrArg (-(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) * ·) hp.symm).trans
        ((Finset.mul_sum Finset.univ _ _).trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum Finset.univ _ _))
    have hmul2 : -(2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
          ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 =
        (1 / 2 : ℝ) * (-(2 * (M_val ^ 2 * L_Q ^ 2 / β_min)) *
          (2 * (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2)) := by ring
    exact hmul2.trans (congrArg (_ * ·) hmul)
  exact hlhs_rew.trans_le ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun l _ ↦ exchange_symm_pair_le hQ hQ_lip hMv u₁ u₂ q e hbdd_val i l)
    (by norm_num)).trans_eq hdecomp.symm)

private theorem exchange_asym_pair_le (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) (hβ_le : β_min ≤ β_max) {M_val : ℝ} (hMv : 0 ≤ M_val)
    (u₁ u₂ q e : MultiContinuumSpace N Ω)
    (hbdd_val : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (q i).1 x| ≤ M_val) (i l : Fin N) :
    (if i = l then (0 : ℝ) else -β_max * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2) -
      (M_val ^ 2 * L_Q ^ 2 / β_min) * (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 +
        ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) ≤
    ∫ x in Ω, (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
        Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
      (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
      TauCeti.W1p.value (e i).1 x := by
  classical
  have hQ_l := isStateLipschitzExchange_iff.mp hQ_lip
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, sub_self, mul_zero, zero_mul, integral_zero, zero_sub,
      neg_nonpos]
    have hβ_min := hQ.pos; positivity
  · simp only [hil, ↓reduceIte]
    have he_int : Integrable (fun x ↦ -β_max * (TauCeti.W1p.value (e i).1 x) ^ 2)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
      (Lp.memLp (TauCeti.W1p.value (e i).1)).integrable_sq.const_mul (-β_max)
    have hu_int : Integrable (fun x ↦ (M_val ^ 2 * L_Q ^ 2 / β_min) *
        ((TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2 +
          (TauCeti.W1p.value (u₁ l).1 x - TauCeti.W1p.value (u₂ l).1 x) ^ 2))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
      ((integrable_value_sub_sq (u₁ i) (u₂ i)).add
        (integrable_value_sub_sq (u₁ l) (u₂ l))).const_mul _
    have hlhs_eq : -β_max * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2 -
          (M_val ^ 2 * L_Q ^ 2 / β_min) * (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 +
            ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) =
        ∫ x in Ω, (-β_max * (TauCeti.W1p.value (e i).1 x) ^ 2 -
          (M_val ^ 2 * L_Q ^ 2 / β_min) *
            ((TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2 +
              (TauCeti.W1p.value (u₁ l).1 x - TauCeti.W1p.value (u₂ l).1 x) ^ 2)) := by
      have he_sq : -β_max * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2 =
          ∫ x in Ω, -β_max * (TauCeti.W1p.value (e i).1 x) ^ 2 := by
        have hn := (congrArg (fun z ↦ ‖z‖ ^ 2) (TauCeti.W1p0.valueL_apply (e i))).trans
          (TauCeti.W1p.integral_value_sq_eq_norm_value_sq (e i).1).symm
        exact (congrArg (-β_max * ·) hn).trans (integral_const_mul (-β_max) _).symm
      have hu_sq : (M_val ^ 2 * L_Q ^ 2 / β_min) * (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 +
            ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) =
          ∫ x in Ω, (M_val ^ 2 * L_Q ^ 2 / β_min) *
            ((TauCeti.W1p.value (u₁ i).1 x - TauCeti.W1p.value (u₂ i).1 x) ^ 2 +
              (TauCeti.W1p.value (u₁ l).1 x - TauCeti.W1p.value (u₂ l).1 x) ^ 2) := by
        have hadd := (congrArg₂ (· + ·) (integral_value_sub_sq_eq (u₁ i) (u₂ i)).symm
          (integral_value_sub_sq_eq (u₁ l) (u₂ l)).symm).trans
          (integral_add (integrable_value_sub_sq (u₁ i) (u₂ i))
            (integrable_value_sub_sq (u₁ l) (u₂ l))).symm
        exact (congrArg (_ * ·) hadd).trans (integral_const_mul _ _).symm
      exact (congrArg₂ (· - ·) he_sq hu_sq).trans (integral_sub he_int hu_int).symm
    refine hlhs_eq.trans_le (integral_mono_ae (he_int.sub hu_int)
      (integrable_exchange_res hQ i l u₁ u₂ q (e i)) ?_)
    filter_upwards [hbdd_val i, hbdd_val l] with x hqi hql
    exact (young_exch_pointwise hQ.pos hβ_le hMv hQ_l.1 (hQ.bounds i l x 0 0).1
      ((abs_sub _ _).trans (by linarith only [hqi, hql])) (hQ_l.2 i l x _ _ _ _)).2

private lemma scalar_asym_comb {β_min β_max N_real S R : ℝ}
    (hβ_min : 0 < β_min) (hβ_le : β_min ≤ β_max) (hN0 : 0 ≤ N_real - 1) (hS : 0 ≤ S) :
    -(2 * (N_real - 1) * β_max) * S - R ≤
      -((N_real - 1) * (β_max - β_min) / 2) * S + (-((N_real - 1) * β_max) * S - R) := by
  have hbm : (β_max - β_min) / 2 + β_max ≤ 2 * β_max := by linarith only [hβ_min, hβ_le]
  have h1 : (N_real - 1) * ((β_max - β_min) / 2 + β_max) ≤ (N_real - 1) * (2 * β_max) :=
    mul_le_mul_of_nonneg_left hbm hN0
  have h2 : (N_real - 1) * ((β_max - β_min) / 2 + β_max) * S ≤
      (N_real - 1) * (2 * β_max) * S := mul_le_mul_of_nonneg_right h1 hS
  linarith only [h2]

private lemma exchange_asym_first_sum (hN : 1 ≤ N) (c : ℝ)
    (e : MultiContinuumSpace N Ω) :
    ∑ i : Fin N, ∑ l : Fin N,
        (if i = l then (0 : ℝ) else -c * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2) =
      -(((N : ℝ) - 1) * c) * ‖multiContinuumValueL N Ω e‖ ^ 2 := by
  classical
  have hcard (i : Fin N) : ∑ l : Fin N, (if i = l then (0 : ℝ) else 1) = (N : ℝ) - 1 := by
    have hfilter : (Finset.univ.filter fun l : Fin N ↦ i ≠ l) = Finset.univ.erase i := by
      ext l; simp [ne_comm]
    have hsum_eq : (∑ l : Fin N, (if i = l then (0 : ℝ) else 1)) =
        ∑ _l ∈ Finset.univ.filter (fun l : Fin N ↦ i ≠ l), (1 : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun l _ ↦ by by_cases h : i = l <;> simp [h]
    rw [hsum_eq, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, Nat.cast_sub hN,
      Nat.cast_one]
  have hite (i : Fin N) : ∑ l : Fin N,
      (if i = l then (0 : ℝ) else -c * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2) =
      (-c * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2) * ((N : ℝ) - 1) := by
    rw [← hcard i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
  have hsum1 : (∑ i : Fin N, ∑ l : Fin N,
        (if i = l then (0 : ℝ) else -c * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2)) =
      (∑ i : Fin N, (-c * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2)) * ((N : ℝ) - 1) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hite i, ← Finset.sum_mul]
  have hsum2 : (∑ i : Fin N, (-c * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2)) =
      -c * ∑ i : Fin N, ‖multiContinuumValueL N Ω e i‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact congrArg (-c * ·)
      (Finset.sum_congr rfl fun i _ ↦ by rw [multiContinuumValueL_apply_eq_valueL e i])
  rw [hsum1, hsum2, ← PiLp.norm_sq_eq_of_L2]
  ring

private lemma exchange_asym_second_sum (c : ℝ) (u₁ u₂ : MultiContinuumSpace N Ω) :
    ∑ i : Fin N, ∑ l : Fin N, c *
        (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) =
      (2 * (N : ℝ) * c) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 := by
  have hp := sum_pair_integral_value_sub_sq u₁ u₂
  have hmul : c * (2 * (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2) =
      ∑ i : Fin N, ∑ l : Fin N, c *
        (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) :=
    (congrArg (c * ·) hp.symm).trans
      ((Finset.mul_sum Finset.univ _ _).trans
        (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum Finset.univ _ _))
  have hring : c * (2 * (N : ℝ) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2) =
      (2 * (N : ℝ) * c) * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 := by ring
  exact hmul.symm.trans hring

private theorem exchange_asym_res_sum_ge (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) (hN : 1 ≤ N)
    {M_val : ℝ} (hMv : 0 ≤ M_val) (u₁ u₂ q e : MultiContinuumSpace N Ω)
    (hbdd_val : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (q i).1 x| ≤ M_val) :
    -(((N : ℝ) - 1) * β_max) * ‖multiContinuumValueL N Ω e‖ ^ 2 -
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
          ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 ≤
      ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
        (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
            Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
          (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
          TauCeti.W1p.value (e i).1 x := by
  classical
  let i0 : Fin N := ⟨0, hN⟩
  have hβ_le : β_min ≤ β_max := (hQ.bounds i0 i0 0 0 0).1.trans (hQ.bounds i0 i0 0 0 0).2
  have hfirst := exchange_asym_first_sum (Ω := Ω) hN β_max e
  have hsecond : ∑ i : Fin N, ∑ l : Fin N, (M_val ^ 2 * L_Q ^ 2 / β_min) *
        (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) =
      (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
        ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 := by
    refine (exchange_asym_second_sum (M_val ^ 2 * L_Q ^ 2 / β_min) u₁ u₂).trans ?_
    exact congrArg (· * ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2) (by ring)
  have hs1 : (∑ i : Fin N, ∑ l : Fin N,
        ((if i = l then (0 : ℝ) else -β_max * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2) -
          (M_val ^ 2 * L_Q ^ 2 / β_min) * (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 +
            ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2))) =
      (∑ i : Fin N, ∑ l : Fin N,
        (if i = l then (0 : ℝ) else -β_max * ‖TauCeti.W1p0.valueL (e i)‖ ^ 2)) -
      ∑ i : Fin N, ∑ l : Fin N, (M_val ^ 2 * L_Q ^ 2 / β_min) *
        (‖TauCeti.W1p0.valueL (u₁ i - u₂ i)‖ ^ 2 + ‖TauCeti.W1p0.valueL (u₁ l - u₂ l)‖ ^ 2) :=
    by simp only [Finset.sum_sub_distrib]
  have hlhs_sum := hs1.trans (congrArg₂ (· - ·) hfirst hsecond)
  exact hlhs_sum.symm.trans_le (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
    exchange_asym_pair_le hQ hQ_lip hβ_le hMv u₁ u₂ q e hbdd_val i l)

private theorem exchange_sub_decomp_ge_of_asymmetric (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) (hN : 1 ≤ N)
    {M_val : ℝ} (hMv : 0 ≤ M_val) (u₁ u₂ p q : MultiContinuumSpace N Ω)
    (hbdd_val : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (q i).1 x| ≤ M_val) :
    -(2 * ((N : ℝ) - 1) * β_max) * ‖multiContinuumValueL N Ω (p - q)‖ ^ 2 -
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
          ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2 ≤
      ∑ i : Fin N, (richardsExchangeIntegral Q Ω i u₁ p (p i - q i) -
        richardsExchangeIntegral Q Ω i u₂ q (p i - q i)) := by
  let i0 : Fin N := ⟨0, hN⟩
  have hβ_le : β_min ≤ β_max := (hQ.bounds i0 i0 0 0 0).1.trans (hQ.bounds i0 i0 0 0 0).2
  have hself : -(((N : ℝ) - 1) * (β_max - β_min) / 2) * ‖multiContinuumValueL N Ω (p - q)‖ ^ 2 ≤
      ∑ i : Fin N, richardsExchangeIntegral Q Ω i u₁ (p - q) ((p - q) i) :=
    (sum_richardsExchangeForm_self_ge hQ hN Ω u₁ (p - q)).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ richardsExchangeForm_apply hQ Ω i u₁ (p - q) ((p - q) i))
  have hsum_res := exchange_asym_res_sum_ge hQ hQ_lip hN hMv u₁ u₂ q (p - q) hbdd_val
  have hdecomp : ∑ i : Fin N, (richardsExchangeIntegral Q Ω i u₁ p (p i - q i) -
        richardsExchangeIntegral Q Ω i u₂ q (p i - q i)) =
      ∑ i : Fin N, richardsExchangeIntegral Q Ω i u₁ (p - q) ((p - q) i) +
        ∑ i : Fin N, ∑ l : Fin N, ∫ x in Ω,
          (Q i l x (TauCeti.W1p.value (u₁ i).1 x) (TauCeti.W1p.value (u₁ l).1 x) -
              Q i l x (TauCeti.W1p.value (u₂ i).1 x) (TauCeti.W1p.value (u₂ l).1 x)) *
            (TauCeti.W1p.value (q i).1 x - TauCeti.W1p.value (q l).1 x) *
            TauCeti.W1p.value ((p - q) i).1 x :=
    (Finset.sum_congr rfl fun i _ ↦
      richardsExchangeIntegral_sub_decomp_gen hQ Ω i u₁ u₂ p q (p i - q i)).trans
      Finset.sum_add_distrib
  have hcomb := (add_le_add hself hsum_res).trans_eq hdecomp.symm
  have hN0 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN)
  have hscalar := scalar_asym_comb hQ.pos hβ_le hN0
    (sq_nonneg ‖multiContinuumValueL N Ω (p - q)‖)
    (R := (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
      ‖multiContinuumValueL N Ω (u₁ - u₂)‖ ^ 2)
  exact hscalar.trans hcomb

private theorem subspacePicardMap_diff_sq_le_aux
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (τ C_β : ℝ)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    {M_val M_grad : ℝ} (u v : W)
    (hbdd_grad : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖TauCeti.W1p.gradient
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω) i).1 x‖ ≤
        M_grad)
    (hexch :
      -C_β * ‖multiContinuumValueL N Ω
            ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u : MultiContinuumSpace N Ω) -
              (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω))‖ ^ 2 -
          (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
            ‖multiContinuumValueL N Ω
              ((u : MultiContinuumSpace N Ω) - (v : MultiContinuumSpace N Ω))‖ ^ 2 ≤
        ∑ i : Fin N, (richardsExchangeIntegral Q Ω i (u : MultiContinuumSpace N Ω)
            (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u : MultiContinuumSpace N Ω)
            ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u).1 i -
              (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v).1 i) -
          richardsExchangeIntegral Q Ω i (v : MultiContinuumSpace N Ω)
            (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω)
            ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u).1 i -
              (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v).1 i))) :
    let p_u := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
    let p_v := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v
    (τ⁻¹ - C_β) * ‖multiContinuumValueL N Ω ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
        (κ_min / 2) * multiContinuumGradNormSq ((p_u - p_v : W) : MultiContinuumSpace N Ω) ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
        ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 := by
  intro p_u p_v
  let e : MultiContinuumSpace N Ω := ((p_u - p_v : W) : MultiContinuumSpace N Ω)
  have he_sub : (p_u : MultiContinuumSpace N Ω) - (p_v : MultiContinuumSpace N Ω) = e :=
    (Submodule.coe_sub W p_u p_v).symm
  have huv_sub : (u : MultiContinuumSpace N Ω) - (v : MultiContinuumSpace N Ω) =
      ((u - v : W) : MultiContinuumSpace N Ω) := (Submodule.coe_sub W u v).symm
  have hu := picardStepForm_subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u (p_u - p_v)
  have hv := picardStepForm_subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v (p_u - p_v)
  have hzero : τ⁻¹ * ‖multiContinuumValueL N Ω e‖ ^ 2 +
      (coupledRichardsForm hκ hQ Ω (u : MultiContinuumSpace N Ω) (p_u : MultiContinuumSpace N Ω) e -
        coupledRichardsForm hκ hQ Ω (v : MultiContinuumSpace N Ω)
          (p_v : MultiContinuumSpace N Ω) e) = 0 := by
    have hdiff := (picardStepForm_apply hκ hQ Ω τ (u : MultiContinuumSpace N Ω)
      (p_u : MultiContinuumSpace N Ω) e).symm.trans
      ((hu.trans hv.symm).trans (picardStepForm_apply hκ hQ Ω τ (v : MultiContinuumSpace N Ω)
        (p_v : MultiContinuumSpace N Ω) e))
    have hm : multiContinuumValueL N Ω (p_u : MultiContinuumSpace N Ω) -
        multiContinuumValueL N Ω (p_v : MultiContinuumSpace N Ω) = multiContinuumValueL N Ω e :=
      ((multiContinuumValueL N Ω).map_sub (p_u : MultiContinuumSpace N Ω)
        (p_v : MultiContinuumSpace N Ω)).symm.trans (congrArg (multiContinuumValueL N Ω) he_sub)
    have hinn1 : τ⁻¹ * ⟪multiContinuumValueL N Ω (p_u : MultiContinuumSpace N Ω),
          multiContinuumValueL N Ω e⟫_ℝ -
        τ⁻¹ * ⟪multiContinuumValueL N Ω (p_v : MultiContinuumSpace N Ω),
          multiContinuumValueL N Ω e⟫_ℝ =
        τ⁻¹ * ⟪multiContinuumValueL N Ω (p_u : MultiContinuumSpace N Ω) -
          multiContinuumValueL N Ω (p_v : MultiContinuumSpace N Ω),
          multiContinuumValueL N Ω e⟫_ℝ := by
      rw [← mul_sub, ← inner_sub_left (𝕜 := ℝ)]
    have hinn : τ⁻¹ * ⟪multiContinuumValueL N Ω (p_u : MultiContinuumSpace N Ω),
          multiContinuumValueL N Ω e⟫_ℝ -
        τ⁻¹ * ⟪multiContinuumValueL N Ω (p_v : MultiContinuumSpace N Ω),
          multiContinuumValueL N Ω e⟫_ℝ =
        τ⁻¹ * ‖multiContinuumValueL N Ω e‖ ^ 2 :=
      hinn1.trans ((congrArg (fun z ↦ τ⁻¹ * ⟪z, multiContinuumValueL N Ω e⟫_ℝ) hm).trans
        (congrArg (τ⁻¹ * ·) (real_inner_self_eq_norm_sq _)))
    have hsub0 := sub_eq_zero.mpr hdiff
    have hrearr_fn (t1 t2 t3 c1 c2 : ℝ) (ht : t1 - t2 = t3) :
        t3 + (c1 - c2) = (t1 + c1) - (t2 + c2) := by linarith
    exact (hrearr_fn _ _ _ _ _ hinn).trans hsub0
  have hsplit : coupledRichardsForm hκ hQ Ω (u : MultiContinuumSpace N Ω)
        (p_u : MultiContinuumSpace N Ω) e -
      coupledRichardsForm hκ hQ Ω (v : MultiContinuumSpace N Ω)
        (p_v : MultiContinuumSpace N Ω) e =
      (∑ i : Fin N, (richardsDiffusionIntegral κ Ω i (u.1 i) (p_u.1 i) (p_u.1 i - p_v.1 i) -
          richardsDiffusionIntegral κ Ω i (v.1 i) (p_v.1 i) (p_u.1 i - p_v.1 i))) +
        ∑ i : Fin N, (richardsExchangeIntegral Q Ω i (u : MultiContinuumSpace N Ω)
            (p_u : MultiContinuumSpace N Ω) (p_u.1 i - p_v.1 i) -
          richardsExchangeIntegral Q Ω i (v : MultiContinuumSpace N Ω)
            (p_v : MultiContinuumSpace N Ω) (p_u.1 i - p_v.1 i)) := by
    have hcu := coupledRichardsForm_apply hκ hQ Ω (u : MultiContinuumSpace N Ω)
      (p_u : MultiContinuumSpace N Ω) e
    have hcv := coupledRichardsForm_apply hκ hQ Ω (v : MultiContinuumSpace N Ω)
      (p_v : MultiContinuumSpace N Ω) e
    have hadd_sub_fn (a b c d : ℝ) : (a + b) - (c + d) = (a - c) + (b - d) := by ring
    refine (congrArg₂ (· - ·) hcu hcv).trans
      ((Finset.sum_sub_distrib (s := Finset.univ) _ _).symm.trans ?_)
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
    have hi : e i = p_u.1 i - p_v.1 i := congrFun (congrArg WithLp.ofLp he_sub.symm) i
    exact (congrArg₂ (fun x y ↦
      (richardsDiffusionIntegral κ Ω i (u.1 i) (p_u.1 i) x +
        richardsExchangeIntegral Q Ω i (u : MultiContinuumSpace N Ω)
          (p_u : MultiContinuumSpace N Ω) x) -
      (richardsDiffusionIntegral κ Ω i (v.1 i) (p_v.1 i) y +
        richardsExchangeIntegral Q Ω i (v : MultiContinuumSpace N Ω)
          (p_v : MultiContinuumSpace N Ω) y)) hi hi).trans (hadd_sub_fn _ _ _ _)
  have hdiff_ge0 := diffusion_sub_decomp_ge hκ hκ_lip (u : MultiContinuumSpace N Ω)
    (v : MultiContinuumSpace N Ω) (p_u : MultiContinuumSpace N Ω) (p_v : MultiContinuumSpace N Ω)
    hbdd_grad
  have hdiff_ge : (κ_min / 2) * multiContinuumGradNormSq e -
      (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
        ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 ≤
      ∑ i : Fin N, (richardsDiffusionIntegral κ Ω i (u.1 i) (p_u.1 i) (p_u.1 i - p_v.1 i) -
        richardsDiffusionIntegral κ Ω i (v.1 i) (p_v.1 i) (p_u.1 i - p_v.1 i)) := by
    have hge_eq : (κ_min / 2) * multiContinuumGradNormSq
          ((p_u : MultiContinuumSpace N Ω) - (p_v : MultiContinuumSpace N Ω)) -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) * ‖multiContinuumValueL N Ω
          ((u : MultiContinuumSpace N Ω) - (v : MultiContinuumSpace N Ω))‖ ^ 2 =
        (κ_min / 2) * multiContinuumGradNormSq e -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
          ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 :=
      congrArg₂ (fun a b ↦ (κ_min / 2) * multiContinuumGradNormSq a -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) * ‖multiContinuumValueL N Ω b‖ ^ 2) he_sub huv_sub
    exact hge_eq.symm.trans_le hdiff_ge0
  have hexch_e : -C_β * ‖multiContinuumValueL N Ω e‖ ^ 2 -
      (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
        ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 ≤
      ∑ i : Fin N, (richardsExchangeIntegral Q Ω i (u : MultiContinuumSpace N Ω)
          (p_u : MultiContinuumSpace N Ω) (p_u.1 i - p_v.1 i) -
        richardsExchangeIntegral Q Ω i (v : MultiContinuumSpace N Ω)
          (p_v : MultiContinuumSpace N Ω) (p_u.1 i - p_v.1 i)) := by
    have hex_eq : -C_β * ‖multiContinuumValueL N Ω
          ((p_u : MultiContinuumSpace N Ω) - (p_v : MultiContinuumSpace N Ω))‖ ^ 2 -
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) * ‖multiContinuumValueL N Ω
          ((u : MultiContinuumSpace N Ω) - (v : MultiContinuumSpace N Ω))‖ ^ 2 =
        -C_β * ‖multiContinuumValueL N Ω e‖ ^ 2 -
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
          ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 :=
      congrArg₂ (fun a b ↦ -C_β * ‖multiContinuumValueL N Ω a‖ ^ 2 -
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) * ‖multiContinuumValueL N Ω b‖ ^ 2)
        he_sub huv_sub
    exact hex_eq.symm.trans_le hexch
  have hcr_ge := (add_le_add hdiff_ge hexch_e).trans_eq hsplit.symm
  have hcomb : τ⁻¹ * ‖multiContinuumValueL N Ω e‖ ^ 2 +
      (((κ_min / 2) * multiContinuumGradNormSq e -
        (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
          ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2) +
       (-C_β * ‖multiContinuumValueL N Ω e‖ ^ 2 -
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
          ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2)) ≤ 0 :=
    (add_le_add (le_refl (τ⁻¹ * ‖multiContinuumValueL N Ω e‖ ^ 2)) hcr_ge).trans_eq hzero
  have htau_sub : (τ⁻¹ - C_β) * ‖multiContinuumValueL N Ω e‖ ^ 2 =
      τ⁻¹ * ‖multiContinuumValueL N Ω e‖ ^ 2 - C_β * ‖multiContinuumValueL N Ω e‖ ^ 2 :=
    sub_mul _ _ _
  have hclip_add : picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
      ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 =
      (L_κ ^ 2 * M_grad ^ 2 / (2 * κ_min)) *
          ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
        (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) *
          ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 :=
    (congrArg (· * _) (picardLipschitzConst_def N κ_min β_min L_κ L_Q M_val M_grad)).trans
      (add_mul _ _ _)
  have hcomb_fn (τi C_β' S G_k U_d U_e S_l C_l : ℝ)
      (h1 : τi * S + ((G_k - U_d) + (-C_β' * S - U_e)) ≤ 0)
      (h2 : S_l = τi * S - C_β' * S) (h3 : C_l = U_d + U_e) : S_l + G_k ≤ C_l := by linarith
  exact hcomb_fn _ _ _ _ _ _ _ _ hcomb htau_sub hclip_add

/-- Two-point squared energy contraction inequality for `subspacePicardMap` under
`IsSymmetricExchange Q` ($C_\beta = 0$). -/
theorem subspacePicardMap_diff_sq_le_of_symmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) (τ : ℝ)
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    {M_val M_grad : ℝ} (hMv : 0 ≤ M_val) (u v : W)
    (hbdd : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value
          ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω) i).1 x| ≤
          M_val ∧
        ‖TauCeti.W1p.gradient
          ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω) i).1 x‖ ≤
          M_grad) :
    let p_u := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
    let p_v := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v
    τ⁻¹ * ‖multiContinuumValueL N Ω ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
        (κ_min / 2) * multiContinuumGradNormSq ((p_u - p_v : W) : MultiContinuumSpace N Ω) ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
        ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 := by
  let p_u := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
  let p_v := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v
  have hexch_symm := exchange_sub_decomp_ge_of_symmetric hQ hQ_symm hQ_lip hMv
    (u : MultiContinuumSpace N Ω) (v : MultiContinuumSpace N Ω)
    (p_u : MultiContinuumSpace N Ω) (p_v : MultiContinuumSpace N Ω)
    fun i ↦ (hbdd i).mono fun _ hx ↦ hx.1
  have hzero : -0 * ‖multiContinuumValueL N Ω
        ((p_u : MultiContinuumSpace N Ω) - (p_v : MultiContinuumSpace N Ω))‖ ^ 2 -
      (2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) * ‖multiContinuumValueL N Ω
        ((u : MultiContinuumSpace N Ω) - (v : MultiContinuumSpace N Ω))‖ ^ 2 =
      -(2 * (N : ℝ) * M_val ^ 2 * L_Q ^ 2 / β_min) * ‖multiContinuumValueL N Ω
        ((u : MultiContinuumSpace N Ω) - (v : MultiContinuumSpace N Ω))‖ ^ 2 := by ring
  have haux := subspacePicardMap_diff_sq_le_aux W hκ hκ_lip hQ τ 0 hcoerc p_prev f_curr u v
    (fun i ↦ (hbdd i).mono fun _ hx ↦ hx.2) (hzero.trans_le hexch_symm)
  have hsub0 : (τ⁻¹ - 0) * ‖multiContinuumValueL N Ω
        ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 =
      τ⁻¹ * ‖multiContinuumValueL N Ω ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 :=
    congrArg (· * _) (sub_zero τ⁻¹)
  exact (congrArg (· + (κ_min / 2) *
    multiContinuumGradNormSq ((p_u - p_v : W) : MultiContinuumSpace N Ω)) hsub0).symm.trans_le haux

/-- Two-point squared energy contraction inequality for `subspacePicardMap` under general
asymmetric `IsExchangeFamily Q` ($1 \le N$, $C_\beta = 2(N - 1)\overline{\beta}$). -/
theorem subspacePicardMap_diff_sq_le_of_asymmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q) (hN : 1 ≤ N)
    (τ : ℝ) (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    (p_prev : MultiContinuumSpace N Ω) (f_curr : MultiContinuumL2 N Ω)
    {M_val M_grad : ℝ} (hMv : 0 ≤ M_val) (u v : W)
    (hbdd : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value
          ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω) i).1 x| ≤
          M_val ∧
        ‖TauCeti.W1p.gradient
          ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω) i).1 x‖ ≤
          M_grad) :
    let p_u := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
    let p_v := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v
    (τ⁻¹ - 2 * ((N : ℝ) - 1) * β_max) *
          ‖multiContinuumValueL N Ω ((p_u - p_v : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
        (κ_min / 2) * multiContinuumGradNormSq ((p_u - p_v : W) : MultiContinuumSpace N Ω) ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
        ‖multiContinuumValueL N Ω ((u - v : W) : MultiContinuumSpace N Ω)‖ ^ 2 :=
  subspacePicardMap_diff_sq_le_aux W hκ hκ_lip hQ τ (2 * ((N : ℝ) - 1) * β_max) hcoerc p_prev
    f_curr u v (fun i ↦ (hbdd i).mono fun _ hx ↦ hx.2)
    (exchange_sub_decomp_ge_of_asymmetric hQ hQ_lip hN hMv (u : MultiContinuumSpace N Ω)
      (v : MultiContinuumSpace N Ω)
      (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u : MultiContinuumSpace N Ω)
      (subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr v : MultiContinuumSpace N Ω)
      fun i ↦ (hbdd i).mono fun _ hx ↦ hx.1)

/-- Repaired squared Picard error inequality under `IsSymmetricExchange Q` ($C_\beta = 0$). -/
theorem picard_error_sq_le_of_symmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_symm : IsSymmetricExchange Q)
    (hQ_lip : IsStateLipschitzExchange Q L_Q) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω}
    (p_curr : W) {p_exact : W}
    (hp_exact : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_exact)
    {M_val M_grad : ℝ} (hMv : 0 ≤ M_val)
    (hbdd : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (p_exact.1 i).1 x| ≤ M_val ∧
        ‖TauCeti.W1p.gradient (p_exact.1 i).1 x‖ ≤ M_grad) :
    let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr
    τ⁻¹ * ‖multiContinuumValueL N Ω ((p_next - p_exact : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
        (κ_min / 2) * multiContinuumGradNormSq ((p_next - p_exact : W) : MultiContinuumSpace N Ω) ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
        ‖multiContinuumValueL N Ω ((p_curr - p_exact : W) : MultiContinuumSpace N Ω)‖ ^ 2 := by
  have hfp : subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact = p_exact :=
    (isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep W hκ hQ
      (isSubspaceBackwardEulerStep_iff.mp hp_exact).1 hcoerc p_prev f_curr p_exact).mpr hp_exact
  have hbdd_fp : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
          MultiContinuumSpace N Ω) i).1 x| ≤ M_val ∧
        ‖TauCeti.W1p.gradient ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
          MultiContinuumSpace N Ω) i).1 x‖ ≤ M_grad := fun i ↦ by
    have hv : TauCeti.W1p.value ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
        MultiContinuumSpace N Ω) i).1 = TauCeti.W1p.value (p_exact.1 i).1 :=
      congrArg (fun z : W ↦ TauCeti.W1p.value (z.1 i).1) hfp
    have hg : TauCeti.W1p.gradient ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
        MultiContinuumSpace N Ω) i).1 = TauCeti.W1p.gradient (p_exact.1 i).1 :=
      congrArg (fun z : W ↦ TauCeti.W1p.gradient (z.1 i).1) hfp
    exact (hbdd i).mono fun x hx ↦ ⟨hv.symm ▸ hx.1, hg.symm ▸ hx.2⟩
  have h := subspacePicardMap_diff_sq_le_of_symmetric W hκ hκ_lip hQ hQ_symm hQ_lip τ hcoerc
    p_prev f_curr hMv p_curr p_exact hbdd_fp
  exact (congrArg (fun z : W ↦ τ⁻¹ * ‖multiContinuumValueL N Ω
      ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - z : W) :
        MultiContinuumSpace N Ω)‖ ^ 2 +
      (κ_min / 2) * multiContinuumGradNormSq
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - z : W) :
          MultiContinuumSpace N Ω)) hfp).symm.trans_le h

/-- Repaired squared Picard error inequality under general asymmetric `IsExchangeFamily Q`
($1 \le N$, $C_\beta = 2(N - 1)\overline{\beta}$). -/
theorem picard_error_sq_le_of_asymmetric
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hκ_lip : IsStateLipschitzConductivity κ L_κ)
    (hQ : IsExchangeFamily Q β_min β_max) (hQ_lip : IsStateLipschitzExchange Q L_Q) (hN : 1 ≤ N)
    {τ : ℝ} (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω}
    (p_curr : W) {p_exact : W}
    (hp_exact : IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr p_exact)
    {M_val M_grad : ℝ} (hMv : 0 ≤ M_val)
    (hbdd : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value (p_exact.1 i).1 x| ≤ M_val ∧
        ‖TauCeti.W1p.gradient (p_exact.1 i).1 x‖ ≤ M_grad) :
    let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr
    (τ⁻¹ - 2 * ((N : ℝ) - 1) * β_max) *
          ‖multiContinuumValueL N Ω ((p_next - p_exact : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
        (κ_min / 2) * multiContinuumGradNormSq ((p_next - p_exact : W) : MultiContinuumSpace N Ω) ≤
      picardLipschitzConst N κ_min β_min L_κ L_Q M_val M_grad *
        ‖multiContinuumValueL N Ω ((p_curr - p_exact : W) : MultiContinuumSpace N Ω)‖ ^ 2 := by
  have hfp : subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact = p_exact :=
    (isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep W hκ hQ
      (isSubspaceBackwardEulerStep_iff.mp hp_exact).1 hcoerc p_prev f_curr p_exact).mpr hp_exact
  have hbdd_fp : ∀ i : Fin N, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |TauCeti.W1p.value ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
          MultiContinuumSpace N Ω) i).1 x| ≤ M_val ∧
        ‖TauCeti.W1p.gradient ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
          MultiContinuumSpace N Ω) i).1 x‖ ≤ M_grad := fun i ↦ by
    have hv : TauCeti.W1p.value ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
        MultiContinuumSpace N Ω) i).1 = TauCeti.W1p.value (p_exact.1 i).1 :=
      congrArg (fun z : W ↦ TauCeti.W1p.value (z.1 i).1) hfp
    have hg : TauCeti.W1p.gradient ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_exact :
        MultiContinuumSpace N Ω) i).1 = TauCeti.W1p.gradient (p_exact.1 i).1 :=
      congrArg (fun z : W ↦ TauCeti.W1p.gradient (z.1 i).1) hfp
    exact (hbdd i).mono fun x hx ↦ ⟨hv.symm ▸ hx.1, hg.symm ▸ hx.2⟩
  have h := subspacePicardMap_diff_sq_le_of_asymmetric W hκ hκ_lip hQ hQ_lip hN τ hcoerc
    p_prev f_curr hMv p_curr p_exact hbdd_fp
  exact (congrArg (fun z : W ↦ (τ⁻¹ - 2 * ((N : ℝ) - 1) * β_max) *
      ‖multiContinuumValueL N Ω
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - z : W) :
          MultiContinuumSpace N Ω)‖ ^ 2 +
      (κ_min / 2) * multiContinuumGradNormSq
        ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr p_curr - z : W) :
          MultiContinuumSpace N Ω)) hfp).symm.trans_le h

private lemma sq_contraction_step {a b c x y g : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hg : 0 ≤ g)
    (hy : 0 ≤ y) (hlam : b = Real.sqrt (c / a)) (hsq : a * x ^ 2 + g ≤ c * y ^ 2) :
    x ≤ b * y := by
  refine le_of_sq_le_sq_nonneg (mul_nonneg (hlam ▸ Real.sqrt_nonneg _) hy) ?_
  have hmul : a * x ^ 2 ≤ c * y ^ 2 := (le_add_of_nonneg_right hg).trans hsq
  have hdiv : x ^ 2 ≤ (c / a) * y ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]; exact hmul
  rw [hlam, mul_pow, Real.sq_sqrt (div_nonneg hc ha.le)]
  exact hdiv

private lemma mul_pow_succ_le {lam x₁ x₀ y : ℝ} {n : ℕ} (hlam : 0 ≤ lam) (h1 : x₁ ≤ lam * x₀)
    (ih : x₀ ≤ lam ^ n * y) : x₁ ≤ lam ^ (n + 1) * y :=
  h1.trans ((mul_le_mul_of_nonneg_left ih hlam).trans_eq (by rw [pow_succ', mul_assoc]))

private lemma tend_h1_step_sq {α_m α₁ α₂ C V G U EN Y lam K : ℝ} {n : ℕ}
    (hα_pos : 0 < α_m) (hC : 0 ≤ C) (hEN : EN ^ 2 = V + G)
    (hm1 : α_m * V ≤ α₁ * V) (hm2 : α_m * G ≤ α₂ * G) (h1 : α₁ * V + α₂ * G ≤ C * U)
    (hU : U ≤ (lam ^ n * Y) ^ 2) (hK : K = Real.sqrt (C / α_m) * Y) (hK_nn : 0 ≤ K * lam ^ n) :
    EN ≤ K * lam ^ n := by
  refine le_of_sq_le_sq_nonneg hK_nn ?_
  have hnorm_sq : α_m * EN ^ 2 ≤ C * U := by
    have hm_eq : α_m * EN ^ 2 = α_m * V + α_m * G := by rw [hEN, mul_add]
    exact hm_eq.trans_le ((add_le_add hm1 hm2).trans h1)
  have hdiv : EN ^ 2 ≤ (C / α_m) * (lam ^ n * Y) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]
    exact hnorm_sq.trans (mul_le_mul_of_nonneg_left hU hC)
  refine hdiv.trans_eq ?_
  rw [hK, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hC hα_pos.le)]; ring

/-- Sharp $[L^2(\Omega)]^N$ and $[H^1_0(\Omega)]^N$ Picard contraction, geometric iterate
convergence, and uniqueness of the backward-Euler solution in $W$, deduced without any lower-bound
assumption on iterate errors from the squared energy inequality. -/
theorem picard_l2_contraction
    (W : Submodule ℝ (MultiContinuumSpace N Ω)) [CompleteSpace W]
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {τ : ℝ}
    (hcoerc : ∀ u : MultiContinuumSpace N Ω, IsCoercive (picardStepForm hκ hQ Ω τ u))
    {p_prev : MultiContinuumSpace N Ω} {f_curr : MultiContinuumL2 N Ω} {p_exact : W}
    {C_lip C_β : ℝ} (hC_lip : 0 ≤ C_lip) (hτ_small : C_lip + C_β < τ⁻¹)
    (hsq_est : ∀ u : W,
      let p_next := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u
      (τ⁻¹ - C_β) *
            ‖multiContinuumValueL N Ω ((p_next - p_exact : W) : MultiContinuumSpace N Ω)‖ ^ 2 +
          (κ_min / 2) *
            multiContinuumGradNormSq ((p_next - p_exact : W) : MultiContinuumSpace N Ω) ≤
        C_lip * ‖multiContinuumValueL N Ω ((u - p_exact : W) : MultiContinuumSpace N Ω)‖ ^ 2) :
    let lam := picardContractionRate C_lip C_β τ
    lam < 1 ∧
      (∀ u : W, ‖multiContinuumValueL N Ω
          ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u - p_exact : W) :
            MultiContinuumSpace N Ω)‖ ≤
        lam * ‖multiContinuumValueL N Ω ((u - p_exact : W) : MultiContinuumSpace N Ω)‖) ∧
      (∀ (p₀ : W) (n : ℕ), ‖multiContinuumValueL N Ω
          ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_exact : W) :
            MultiContinuumSpace N Ω)‖ ≤
        lam ^ n * ‖multiContinuumValueL N Ω ((p₀ - p_exact : W) : MultiContinuumSpace N Ω)‖) ∧
      (∀ p₀ : W, Filter.Tendsto (fun n ↦ multiContinuumValueL N Ω
          ↑(picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n))
        Filter.atTop (nhds (multiContinuumValueL N Ω ↑p_exact))) ∧
      (∀ p₀ : W, Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
        Filter.atTop (nhds p_exact)) ∧
      (∀ q : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr q → q = p_exact) := by
  intro lam
  have hden : 0 < τ⁻¹ - C_β := by linarith only [hC_lip, hτ_small]
  have hlam_lt : lam < 1 := picardContractionRate_lt_one hC_lip hτ_small
  have hlam_nn : 0 ≤ lam := picardContractionRate_nonneg C_lip C_β τ
  have hone_step : ∀ u : W, ‖multiContinuumValueL N Ω
      ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u - p_exact : W) :
        MultiContinuumSpace N Ω)‖ ≤
      lam * ‖multiContinuumValueL N Ω ((u - p_exact : W) : MultiContinuumSpace N Ω)‖ := fun u ↦
    sq_contraction_step hC_lip hden
      (mul_nonneg (half_pos hκ.pos).le (multiContinuumGradNormSq_nonneg _)) (norm_nonneg _)
      (picardContractionRate_def C_lip C_β τ) (hsq_est u)
  have hgeom : ∀ (p₀ : W) (n : ℕ), ‖multiContinuumValueL N Ω
      ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n - p_exact : W) :
        MultiContinuumSpace N Ω)‖ ≤
      lam ^ n * ‖multiContinuumValueL N Ω ((p₀ - p_exact : W) : MultiContinuumSpace N Ω)‖ := by
    intro p₀ n; induction n with
    | zero => simp
    | succ n ih =>
      have hsucc : ‖multiContinuumValueL N Ω
          ((picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ (n + 1) - p_exact : W) :
            MultiContinuumSpace N Ω)‖ =
          ‖multiContinuumValueL N Ω ((subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr
            (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n) - p_exact : W) :
            MultiContinuumSpace N Ω)‖ :=
        congrArg (fun z : W ↦ ‖multiContinuumValueL N Ω ((z - p_exact : W) :
          MultiContinuumSpace N Ω)‖)
          (picardIterates_succ W hκ hQ τ hcoerc p_prev f_curr p₀ n)
      exact hsucc.trans_le (mul_pow_succ_le hlam_nn
        (hone_step (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n)) ih)
  have htend_l2 : ∀ p₀ : W, Filter.Tendsto (fun n ↦ multiContinuumValueL N Ω
      ↑(picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n))
      Filter.atTop (nhds (multiContinuumValueL N Ω ↑p_exact)) := fun p₀ ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun n ↦ lam ^ n *
          ‖multiContinuumValueL N Ω ((p₀ - p_exact : W) : MultiContinuumSpace N Ω)‖)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_nn hlam_lt).mul_const
        ‖multiContinuumValueL N Ω ((p₀ - p_exact : W) : MultiContinuumSpace N Ω)‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    have hsub := ((multiContinuumValueL N Ω).map_sub
      (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n : MultiContinuumSpace N Ω)
      (p_exact : MultiContinuumSpace N Ω)).symm
    have hcoe := Submodule.coe_sub W (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n) p_exact
    exact (congrArg norm (hsub.trans (congrArg (multiContinuumValueL N Ω) hcoe.symm))).trans_le
      (hgeom p₀ n)
  have htend_h1 : ∀ p₀ : W, Filter.Tendsto (picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀)
      Filter.atTop (nhds p_exact) := fun p₀ ↦ by
    let α_m := min (τ⁻¹ - C_β) (κ_min / 2)
    have hα_pos : 0 < α_m := lt_min hden (half_pos hκ.pos)
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let K := Real.sqrt (C_lip / α_m) *
      ‖multiContinuumValueL N Ω ((p₀ - p_exact : W) : MultiContinuumSpace N Ω)‖
    have hlim0 : Filter.Tendsto (fun n ↦ K * lam ^ n) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_nn hlam_lt)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim0
    let u_n := picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ n
    let e_next : W := subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr u_n - p_exact
    have hsucc_norm : ‖picardIterates W hκ hQ τ hcoerc p_prev f_curr p₀ (n + 1) - p_exact‖ =
        ‖e_next‖ :=
      congrArg (fun z : W ↦ ‖z - p_exact‖)
        (picardIterates_succ W hκ hQ τ hcoerc p_prev f_curr p₀ n)
    refine hsucc_norm.trans_le (tend_h1_step_sq hα_pos hC_lip
      ((congrArg (· ^ 2) (Submodule.norm_coe e_next)).trans
        (norm_multiContinuumSpace_sq (e_next : MultiContinuumSpace N Ω)))
      (mul_le_mul_of_nonneg_right (min_le_left (τ⁻¹ - C_β) (κ_min / 2))
        (sq_nonneg ‖multiContinuumValueL N Ω (e_next : MultiContinuumSpace N Ω)‖))
      (mul_le_mul_of_nonneg_right (min_le_right (τ⁻¹ - C_β) (κ_min / 2))
        (multiContinuumGradNormSq_nonneg (e_next : MultiContinuumSpace N Ω)))
      (hsq_est u_n)
      (pow_le_pow_left₀ (norm_nonneg _) (hgeom p₀ n) 2)
      rfl
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (pow_nonneg hlam_nn n)))
  have huniq : ∀ q : W, IsSubspaceBackwardEulerStep W κ Q τ p_prev f_curr q → q = p_exact := by
    intro q hq
    have hfp : subspacePicardMap W hκ hQ τ hcoerc p_prev f_curr q = q :=
      (isFixedPt_subspacePicardMap_iff_isSubspaceBackwardEulerStep W hκ hQ
        (isSubspaceBackwardEulerStep_iff.mp hq).1 hcoerc p_prev f_curr q).mpr hq
    let x := ‖multiContinuumValueL N Ω ((q - p_exact : W) : MultiContinuumSpace N Ω)‖
    have hle : x ≤ lam * x :=
      (congrArg (fun z : W ↦ ‖multiContinuumValueL N Ω
          ((z - p_exact : W) : MultiContinuumSpace N Ω)‖) hfp).symm.trans_le (hone_step q)
    have hnn : 0 ≤ x := norm_nonneg _
    have h0 : x = 0 := by nlinarith only [hle, hnn, hlam_lt]
    exact sub_eq_zero.mp (Subtype.ext (multiContinuumValueL_injective N Ω
      (by rw [Submodule.coe_zero, (multiContinuumValueL N Ω).map_zero]; exact norm_eq_zero.mp h0)))
  exact ⟨hlam_lt, hone_step, hgeom, htend_l2, htend_h1, huniq⟩

end EnergyProofs

end Papers.arxiv_2205_11294
