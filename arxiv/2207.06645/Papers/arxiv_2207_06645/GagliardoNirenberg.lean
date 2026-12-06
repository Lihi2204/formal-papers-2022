module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v2, https://arxiv.org/abs/2207.06645v2, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.SpectralSobolev
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Basic

/-!
# Gagliardo–Nirenberg Inequality on Compact Lie Groups (`\label{lemma1}`, `\eqref{eq34}`)

This module establishes the Dirichlet energy equivalence between $H_{\mathcal{L}}^1(G)$ and the
Riemannian Sobolev space `TauCeti.Manifold.SobolevH1` on compact Lie groups with bi-invariant
metric, and deduces the Gagliardo–Nirenberg interpolation inequality (Lemma 5.2,
`\label{lemma1}`, `\eqref{eq34}`):
$$\|f\|_{L^q(G)} \le C \, \|f\|_{H_{\mathcal{L}}^1(G}^{\theta(n, q)} \,
\|f\|_{L^2(G)}^{1 - \theta(n, q)}, \qquad \theta(n, q) = n\left(\frac{1}{2} -
\frac{1}{q}\right), \quad 2 \le q \le \frac{2n}{n-2}, \quad n \ge 3.$$

## Main declarations

* `gagliardoExponent`, `gagliardoExponent_mem_Icc`: Gagliardo–Nirenberg interpolation exponent
  $\theta(n, q) \in [0, 1]$.
* `gagliardo_nirenberg_spectralSobolevH1`: Gagliardo–Nirenberg inequality on compact connected Lie
  groups of dimension $n \ge 3$ (`\label{lemma1}`, `\eqref{eq34}`).

## Source correspondence

* Section 5 (`\label{sec6}`, Lemma 5.2 `\label{lemma1}`, `\eqref{eq34}`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2207_06645

/-! ### 3. Gagliardo–Nirenberg Inequality on Compact Lie Groups (`\label{lemma1}`, `\eqref{eq34}`)
-/

section GagliardoNirenberg

/-- Gagliardo–Nirenberg interpolation exponent $\theta(n, q) = n\left(\frac{1}{2} -
\frac{1}{q}\right)$ (`\label{lemma1}`). -/
noncomputable def gagliardoExponent (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) * (1 / 2 - 1 / q)

lemma gagliardoExponent_def (n : ℕ) (q : ℝ) :
    gagliardoExponent n q = (n : ℝ) * (1 / 2 - 1 / q) := rfl

/-- For $n \ge 3$ and $2 \le q \le \frac{2n}{n-2}$, the interpolation exponent $\theta(n, q)$ lies
in $[0, 1]$. -/
theorem gagliardoExponent_mem_Icc {n : ℕ} (hn : 3 ≤ n) {q : ℝ}
    (hq2 : 2 ≤ q) (hq_top : q ≤ 2 * (n : ℝ) / ((n : ℝ) - 2)) :
    0 ≤ gagliardoExponent n q ∧ gagliardoExponent n q ≤ 1 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_pos : 0 < q := by linarith
  rw [gagliardoExponent_def]
  constructor
  · refine mul_nonneg (by positivity) ?_
    have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq2
    linarith
  · have hq_inv : ((n : ℝ) - 2) / (2 * (n : ℝ)) ≤ 1 / q := by
      have h1 := one_div_le_one_div_of_le hq_pos hq_top
      have h2 : 1 / (2 * (n : ℝ) / ((n : ℝ) - 2)) = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
        field_simp
      linarith
    have hdiff : 1 / 2 - 1 / q ≤ 1 / (n : ℝ) := by
      have hsub : 1 / 2 - ((n : ℝ) - 2) / (2 * (n : ℝ)) = 1 / (n : ℝ) := by field_simp; ring
      linarith
    calc (n : ℝ) * (1 / 2 - 1 / q) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]

private lemma sq_hilbertSchmidtNorm_eq_sum_basis {d : ℕ}
    (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    T.hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, ‖⟪e j, T (e k)⟫_ℂ‖ ^ 2 := by
  rw [T.sq_hilbertSchmidtNorm e.toHilbertBasis,
    ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
    TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq e e,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]
  rfl

private lemma sq_norm_fractionalLaplacianSqrt_one_ofFourierSynthesis
    [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
    (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) (S : Finset ι)
    (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
      EuclideanSpace ℂ (Fin (models i).dim)) :
    let u := TauCeti.fourierSynthesis models S F
    ‖SpectralSobolevH.fractionalLaplacianSqrt h
        (SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h S F)‖ ^ 2 =
      (TauCeti.riemannianTotalVolume I G)⁻¹ *
        (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) := by
  classical
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let u := TauCeti.fourierSynthesis models S F
  have hu_md : ContMDiff I 𝓘(ℝ, ℂ) 2 u :=
    (SpectralSobolevH.contMDiff_fourierSynthesis S F).of_le (by simp)
  have hure : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (u y).re) := Complex.reCLM.contDiff.contMDiff.comp hu_md
  have huim : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (u y).im) := Complex.imCLM.contDiff.contMDiff.comp hu_md
  have hlap_cont : Continuous (complexLaplaceBeltrami I u) := by
    have hfun : complexLaplaceBeltrami I u =
        fun y ↦ (TauCeti.Manifold.laplaceBeltrami I (fun z ↦ (u z).re) y : ℂ) +
          Complex.I * (TauCeti.Manifold.laplaceBeltrami I (fun z ↦ (u z).im) y : ℂ) :=
      funext fun y ↦ complexLaplaceBeltrami_def I u y
    rw [hfun]
    exact (Complex.continuous_ofReal.comp (TauCeti.Manifold.continuous_laplaceBeltrami hure)).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (TauCeti.Manifold.continuous_laplaceBeltrami huim)))
  let lapC : C(G, ℂ) := ⟨-complexLaplaceBeltrami I u, hlap_cont.neg⟩
  let uLp := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ u
  let lapLp := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ lapC
  have h_dir := integral_conj_mul_neg_complexLaplaceBeltrami I hbi hu_md
  have h_inner_eq : ⟪uLp, lapLp⟫_ℂ =
      ((TauCeti.riemannianTotalVolume I G)⁻¹ *
        (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) : ℝ) := by
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪uLp x, lapLp x⟫_ℂ) =ᵐ[TauCeti.haarProb G]
        fun x ↦ starRingEnd ℂ (u x) * (-complexLaplaceBeltrami I u x) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) u,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) lapC] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
      rfl
    rw [integral_congr_ae hae, h_dir]
  have h_parseval := TauCeti.tsum_trace_adjoint_fourierOp h uLp lapLp
  have h_term : ∀ i : ι,
      ((models i).dim : ℂ) *
        LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
          (((models i).fourierOp uLp).adjoint ∘L (models i).fourierOp lapLp).toLinearMap =
      (((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp uLp).hilbertSchmidtNorm ^ 2 : ℝ) := by
    intro i
    have hfour_lap : (models i).fourierOp lapLp =
        ((laplaceEigenvalue (I := I) (models i) : ℝ) : ℂ) • (models i).fourierOp uLp := by
      rw [(models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) lapC),
        show (lapC : G → ℂ) = -complexLaplaceBeltrami I u from rfl,
        (models i).fourierOp_neg, fourierOp_complexLaplaceBeltrami hbi (models i) hu_md,
        (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) u)]
      simp [neg_smul]
    rw [hfour_lap, ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul,
      map_smul, smul_eq_mul, Real.rpow_one]
    have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
        (((models i).fourierOp uLp).adjoint ∘L (models i).fourierOp uLp).toLinearMap =
        ((((models i).fourierOp uLp).hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
      let e := (models i).basis
      rw [LinearMap.trace_eq_sum_inner _ e,
        sq_hilbertSchmidtNorm_eq_sum_basis e ((models i).fourierOp uLp), Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪e k, ((models i).fourierOp uLp).adjoint ((models i).fourierOp uLp (e k))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      have h_parseval := congrArg (algebraMap ℝ ℂ)
        (e.sum_sq_norm_inner_right (((models i).fourierOp uLp) (e k))).symm
      push_cast at h_parseval
      exact h_parseval
    rw [htr]
    push_cast
    ring
  rw [SpectralSobolevH.norm_fractionalLaplacianSqrt, spectralHomogeneousNorm_sq]
  have heq_c :
      ((∑' i : ι, ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp
          (SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h S F).val).hilbertSchmidtNorm
          ^ 2 : ℝ) : ℂ) =
      (((TauCeti.riemannianTotalVolume I G)⁻¹ *
        (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) : ℝ) : ℂ) := by
    rw [← h_inner_eq, ← h_parseval, Complex.ofReal_tsum]
    refine tsum_congr fun i ↦ ?_
    exact (h_term i).symm
  exact_mod_cast heq_c

private lemma smooth_sobolev_critical_bound
    (hbi : IsBiInvariantMetric I G) (hn : 3 ≤ Module.finrank ℝ E) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : G → ℂ), ContMDiff I 𝓘(ℝ, ℂ) 1 u →
      (∫ x, ‖u x‖ ^ (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
          ∂TauCeti.haarProb G) ^
        (2 / (2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))) ≤
      K * ((TauCeti.riemannianTotalVolume I G)⁻¹ *
        (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) +
        ∫ x, ‖u x‖ ^ 2 ∂TauCeti.haarProb G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨K₀, hK₀, hsob⟩ :=
    TauCeti.Manifold.exists_integral_abs_rpow_rpow_le_mul_integral_mgradient_sq_add
      (I := I) (M := G) (by omega)
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := 2 * n / (n - 2)
  set V : ℝ := TauCeti.riemannianTotalVolume I G
  have hn3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hp_pos : 0 < p := div_pos (by positivity) (by linarith)
  have hp_ge_two : 2 ≤ p := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hV_pos : 0 < V := TauCeti.riemannianTotalVolume_pos
  have hexp_pos : 0 < 2 / p := div_pos two_pos hp_pos
  have hexp_le_one : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp_ge_two
  refine ⟨2 * K₀ * V ^ (1 - 2 / p) + 1, by positivity, fun u hu ↦ ?_⟩
  have hure : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ (u y).re) := Complex.reCLM.contDiff.contMDiff.comp hu
  have huim : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ (u y).im) := Complex.imCLM.contDiff.contMDiff.comp hu
  have h_pt : ∀ x : G, ‖u x‖ ^ p ≤ 2 ^ (p / 2) * (|(u x).re| ^ p + |(u x).im| ^ p) := fun x ↦ by
    have hnorm_sq : ‖u x‖ ^ 2 = |(u x).re| ^ 2 + |(u x).im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]; ring
    have hmax : ‖u x‖ ^ 2 ≤ 2 * max (|(u x).re| ^ 2) (|(u x).im| ^ 2) := by
      rw [hnorm_sq]
      linarith [le_max_left (|(u x).re| ^ 2) (|(u x).im| ^ 2),
        le_max_right (|(u x).re| ^ 2) (|(u x).im| ^ 2)]
    have hpow := Real.rpow_le_rpow (sq_nonneg _) hmax (div_nonneg hp_pos.le two_pos.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)] at hpow
    have h2p : (2 : ℕ) * (p / 2) = p := by norm_num; ring
    rw [h2p, Real.mul_rpow two_pos.le (le_max_of_le_left (sq_nonneg _))] at hpow
    refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _))
    rcases le_total (|(u x).re| ^ 2) (|(u x).im| ^ 2) with hle | hle
    · rw [max_eq_right hle, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), h2p]
      linarith [Real.rpow_nonneg (abs_nonneg (u x).re) p]
    · rw [max_eq_left hle, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), h2p]
      linarith [Real.rpow_nonneg (abs_nonneg (u x).im) p]
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ p) (TauCeti.riemannianVolume I G) :=
    ((hu.continuous.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint_re : Integrable (fun x ↦ |(u x).re| ^ p) (TauCeti.riemannianVolume I G) :=
    ((hure.continuous.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint_im : Integrable (fun x ↦ |(u x).im| ^ p) (TauCeti.riemannianVolume I G) :=
    ((huim.continuous.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have h_vol_int : ∫ x, ‖u x‖ ^ p ∂TauCeti.riemannianVolume I G ≤
      2 ^ (p / 2) * (∫ x, |(u x).re| ^ p ∂TauCeti.riemannianVolume I G +
        ∫ x, |(u x).im| ^ p ∂TauCeti.riemannianVolume I G) := by
    rw [← integral_add hint_re hint_im, ← integral_const_mul]
    exact integral_mono hint_u ((hint_re.add hint_im).const_mul _) h_pt
  rw [integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi,
    integral_haarProb_eq_inv_vol_mul_integral_riemannianVolume hbi, smul_eq_mul, smul_eq_mul]
  have h_pow_int :
      (V⁻¹ * ∫ x, ‖u x‖ ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p) ≤
      V⁻¹ ^ (2 / p) * (2 ^ (p / 2)) ^ (2 / p) *
        ((∫ x, |(u x).re| ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p) +
          (∫ x, |(u x).im| ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p)) := by
    have h1 := Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr hV_pos.le)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      (mul_le_mul_of_nonneg_left h_vol_int (inv_nonneg.mpr hV_pos.le)) hexp_pos.le
    rw [Real.mul_rpow (inv_nonneg.mpr hV_pos.le)
        (mul_nonneg (Real.rpow_nonneg two_pos.le _)
          (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))),
      Real.mul_rpow (Real.rpow_nonneg two_pos.le _)
        (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
      ← mul_assoc] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hV_pos.le) _)
        (Real.rpow_nonneg (Real.rpow_nonneg two_pos.le _) _)))
    exact Real.rpow_add_le_add_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hexp_pos.le hexp_le_one
  have h2_cancel : (2 ^ (p / 2)) ^ (2 / p) = (2 : ℝ) := by
    rw [← Real.rpow_mul two_pos.le]
    have : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
    rw [this, Real.rpow_one]
  have hV_cancel : V⁻¹ ^ (2 / p) * V = V ^ (1 - 2 / p) := by
    rw [Real.inv_rpow hV_pos.le, Real.rpow_sub hV_pos, Real.rpow_one, mul_comm, ← div_eq_mul_inv]
  have hL2_split :
      ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G =
        ∫ x, (u x).re ^ 2 ∂TauCeti.riemannianVolume I G +
          ∫ x, (u x).im ^ 2 ∂TauCeti.riemannianVolume I G := by
    have hsq : (fun x ↦ ‖u x‖ ^ 2) = fun x ↦ (u x).re ^ 2 + (u x).im ^ 2 := by
      ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq]
    exact integral_add
      ((hure.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((huim.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have h_sum_sob :
      (∫ x, |(u x).re| ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p) +
        (∫ x, |(u x).im| ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p) ≤
      K₀ * V * ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G)) +
        V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G) := by
    have h1 := hsob (fun y ↦ (u y).re) hure
    have h2 := hsob (fun y ↦ (u y).im) huim
    rw [hL2_split]
    have hVinv : V * (V⁻¹ * ((∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) +
        (∫ x, (u x).re ^ 2 ∂TauCeti.riemannianVolume I G +
          ∫ x, (u x).im ^ 2 ∂TauCeti.riemannianVolume I G))) =
        (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) +
        (∫ x, (u x).re ^ 2 ∂TauCeti.riemannianVolume I G +
          ∫ x, (u x).im ^ 2 ∂TauCeti.riemannianVolume I G) := by
      rw [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
    calc (∫ x, |(u x).re| ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p) +
          (∫ x, |(u x).im| ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p)
        ≤ K₀ * ((∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G) +
        (∫ x, (u x).re ^ 2 ∂TauCeti.riemannianVolume I G +
          ∫ x, (u x).im ^ 2 ∂TauCeti.riemannianVolume I G)) := by linarith
      _ = K₀ * V * ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G)) +
        V⁻¹ * (∫ x, (u x).re ^ 2 ∂TauCeti.riemannianVolume I G +
          ∫ x, (u x).im ^ 2 ∂TauCeti.riemannianVolume I G)) := by
          rw [mul_assoc K₀ V _, ← mul_add, hVinv]
  have h_step1 : (V⁻¹ * ∫ x, ‖u x‖ ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p) ≤
      V⁻¹ ^ (2 / p) * 2 *
        (K₀ * V * ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G)) +
        V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G)) := by
    have hmul_eq : V⁻¹ ^ (2 / p) * 2 *
        (K₀ * V * ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G +
          ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
            ∂TauCeti.riemannianVolume I G)) +
        V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G)) =
        V⁻¹ ^ (2 / p) * (2 ^ (p / 2)) ^ (2 / p) *
          (K₀ * V * ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G +
            ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G)) +
          V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G)) := by
      rw [h2_cancel]
    rw [hmul_eq]
    exact h_pow_int.trans (mul_le_mul_of_nonneg_left h_sum_sob
      (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hV_pos.le) _)
        (Real.rpow_nonneg (Real.rpow_nonneg two_pos.le _) _)))
  calc (V⁻¹ * ∫ x, ‖u x‖ ^ p ∂TauCeti.riemannianVolume I G) ^ (2 / p)
      ≤ V⁻¹ ^ (2 / p) * 2 *
          (K₀ * V * ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G +
            ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G)) +
          V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G)) := h_step1
    _ = 2 * K₀ * (V⁻¹ ^ (2 / p) * V) *
          ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G +
            ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G)) +
          V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G) := by ring
    _ ≤ (2 * K₀ * V ^ (1 - 2 / p) + 1) *
          ((V⁻¹ * (∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).re) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G +
            ∫ x, ‖TauCeti.Manifold.mgradient I (fun y ↦ (u y).im) x‖ ^ 2
              ∂TauCeti.riemannianVolume I G)) +
          V⁻¹ * ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I G) := by
        rw [hV_cancel]
        gcongr
        exact le_add_of_nonneg_right zero_le_one

/-- **Gagliardo–Nirenberg inequality on compact Lie groups (Lemma 5.2, `\label{lemma1}`,
`\eqref{eq34}`)**: let $G$ be a compact Lie group of topological dimension $n \ge 3$ and let
$2 \le q \le \frac{2n}{n-2}$. Then there exists a constant $C > 0$ such that every
$f \in H_{\mathcal{L}}^1(G)$ belongs to $L^q(G)$ and satisfies
$$\|f\|_{L^q(G)} \le C \, \|f\|_{H_{\mathcal{L}}^1(G)}^{\theta(n, q)} \,
\|f\|_{L^2(G)}^{1 - \theta(n, q)}, \qquad \theta(n, q) = n\left(\frac{1}{2} -
\frac{1}{q}\right).$$ -/
theorem gagliardo_nirenberg_spectralSobolevH1
    [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]
    (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {q : ℝ}
    (hq2 : 2 ≤ q) (hq_top : q ≤ 2 * (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SpectralSobolevH hbi models 1,
      MemLp (f.val : G → ℂ) (ENNReal.ofReal q) (TauCeti.haarProb G) ∧
      (eLpNorm (f.val : G → ℂ) (ENNReal.ofReal q) (TauCeti.haarProb G)).toReal ≤
        C * ‖f‖ ^ gagliardoExponent (Module.finrank ℝ E) q *
          ‖f.val‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) q) := by
  classical
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨K, hK, hcrit⟩ := smooth_sobolev_critical_bound hbi hn
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := 2 * n / (n - 2)
  set θ : ℝ := gagliardoExponent (Module.finrank ℝ E) q
  have hn3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hp_pos : 0 < p := div_pos (by positivity) (by linarith)
  have hq_pos : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hθ_icc := gagliardoExponent_mem_Icc hn hq2 hq_top
  have hθ0 : 0 ≤ θ := hθ_icc.1
  have hθ1 : θ ≤ 1 := hθ_icc.2
  have h_interp_id : q * (1 - θ) / 2 + q * θ / p = 1 := by
    have hθ_def : θ = n * (1 / 2 - 1 / q) := rfl
    rw [hθ_def]
    dsimp only [p]
    field_simp [hq_pos.ne', (show n ≠ 0 by linarith), (show n - 2 ≠ 0 by linarith)]
    ring
  let C : ℝ := Real.sqrt K + 1
  have hC_pos : 0 < C := by positivity
  -- First establish the Gagliardo–Nirenberg inequality on every smooth Fourier polynomial.
  have h_smooth : ∀ (S : Finset ι)
      (F : ∀ i, EuclideanSpace ℂ (Fin (models i).dim) →L[ℂ]
        EuclideanSpace ℂ (Fin (models i).dim)),
      let uC := TauCeti.fourierSynthesis models S F
      let uH := SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h S F
      (∫ x, ‖uC x‖ ^ q ∂TauCeti.haarProb G) ^ (1 / q) ≤
        C * ‖uH‖ ^ θ * ‖uH.val‖ ^ (1 - θ) := by
    intro S F uC uH
    have huC_md : ContMDiff I 𝓘(ℝ, ℂ) 1 uC :=
      (SpectralSobolevH.contMDiff_fourierSynthesis S F).of_le (by simp)
    have hL2_sq : ∫ x, ‖uC x‖ ^ 2 ∂TauCeti.haarProb G = ‖uH.val‖ ^ 2 := by
      have hae : (uH.val : G → ℂ) =ᵐ[TauCeti.haarProb G] uC :=
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) uC
      have hmem2 : MemLp (uC : G → ℂ) 2 (TauCeti.haarProb G) :=
        (Lp.memLp uH.val).ae_eq hae
      rw [Lp.norm_def, eLpNorm_congr_ae hae,
        hmem2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
        ENNReal.toReal_ofReal (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
      norm_num
    have hLp_bound : (∫ x, ‖uC x‖ ^ p ∂TauCeti.haarProb G) ^ (1 / p) ≤ C * ‖uH‖ := by
      have hc := hcrit uC huC_md
      rw [← sq_norm_fractionalLaplacianSqrt_one_ofFourierSynthesis hbi h S F, hL2_sq] at hc
      have hsum_le : ‖SpectralSobolevH.fractionalLaplacianSqrt h uH‖ ^ 2 + ‖uH.val‖ ^ 2 ≤
          ‖uH‖ ^ 2 := by
        rw [SpectralSobolevH.norm_eq_norm_val_add_norm_fractionalLaplacianSqrt h uH]
        nlinarith [norm_nonneg uH.val,
          norm_nonneg (SpectralSobolevH.fractionalLaplacianSqrt h uH)]
      have hc' : (∫ x, ‖uC x‖ ^ p ∂TauCeti.haarProb G) ^ (2 / p) ≤ (C * ‖uH‖) ^ 2 := by
        calc (∫ x, ‖uC x‖ ^ p ∂TauCeti.haarProb G) ^ (2 / p)
            ≤ K * ‖uH‖ ^ 2 := hc.trans (mul_le_mul_of_nonneg_left hsum_le hK.le)
          _ ≤ (Real.sqrt K + 1) ^ 2 * ‖uH‖ ^ 2 := by
              gcongr
              calc K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK.le).symm
                _ ≤ (Real.sqrt K + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg K]
          _ = (C * ‖uH‖) ^ 2 := by ring
      have hhalf := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
        hc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_natCast (C * ‖uH‖) 2,
        ← Real.rpow_mul (mul_nonneg hC_pos.le (norm_nonneg uH))] at hhalf
      have h1 : 2 / p * (1 / 2) = 1 / p := by ring
      have h2 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
      rwa [h1, h2, Real.rpow_one] at hhalf
    rcases eq_or_lt_of_le hθ0 with hθ_eq0 | hθ_pos
    · have hq_eq2 : q = 2 := by
        have hmul0 : n * (1 / 2 - 1 / q) = 0 := hθ_eq0.symm
        rw [mul_eq_zero] at hmul0
        have hsub0 : 1 / 2 - 1 / q = 0 := hmul0.resolve_left (by positivity)
        field_simp [hq_pos.ne'] at hsub0
        linarith
      subst hq_eq2
      rw [← hθ_eq0, sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]
      have h2_norm : (∫ x, ‖uC x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G) ^ (1 / (2 : ℝ)) = ‖uH.val‖ := by
        simp only [Real.rpow_two, hL2_sq]
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      rw [h2_norm]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.sqrt_nonneg K])
    · rcases eq_or_lt_of_le hθ1 with hθ_eq1 | hθ_lt1
      · have hq_eq_p : q = p := by
          have h1 : n * (1 / 2 - 1 / q) = 1 := hθ_eq1
          dsimp only [p]
          field_simp [hq_pos.ne', (show n ≠ 0 by linarith), (show n - 2 ≠ 0 by linarith)] at h1 ⊢
          linarith
        rw [hq_eq_p, hθ_eq1, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
        exact hLp_bound
      · set a : ℝ := 2 / (q * (1 - θ))
        set b : ℝ := p / (q * θ)
        have ha1 : 1 < a := by
          rw [one_lt_div (by positivity)]
          have : q * θ / p > 0 := by positivity
          linarith
        have hb1 : 1 < b := by
          rw [one_lt_div (by positivity)]
          have : q * (1 - θ) / 2 > 0 := by positivity
          linarith
        have hab : a.HolderConjugate b := by
          rw [Real.holderConjugate_iff]
          refine ⟨ha1, ?_⟩
          have : 1 / a + 1 / b = q * (1 - θ) / 2 + q * θ / p := by
            dsimp only [a, b]; field_simp
          simp only [one_div] at this
          linarith
        have hint_a : MemLp (fun x ↦ ‖uC x‖ ^ (q * (1 - θ)))
            (ENNReal.ofReal a) (TauCeti.haarProb G) :=
          (huC_md.continuous.norm.rpow_const
            fun _ ↦ Or.inr (by positivity)).memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_b : MemLp (fun x ↦ ‖uC x‖ ^ (q * θ))
            (ENNReal.ofReal b) (TauCeti.haarProb G) :=
          (huC_md.continuous.norm.rpow_const
            fun _ ↦ Or.inr (by positivity)).memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hab
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint_a hint_b
        have hprod_eq : (fun x ↦ ‖uC x‖ ^ (q * (1 - θ)) * ‖uC x‖ ^ (q * θ)) =
            fun x ↦ ‖uC x‖ ^ q := by
          ext x
          rw [← Real.rpow_add' (norm_nonneg _) (by linarith : q * (1 - θ) + q * θ ≠ 0)]
          congr 1
          ring
        have ha_eq : (fun x ↦ (‖uC x‖ ^ (q * (1 - θ))) ^ a) = fun x ↦ ‖uC x‖ ^ 2 := by
          ext x
          rw [← Real.rpow_mul (norm_nonneg _)]
          have : q * (1 - θ) * a = 2 := by dsimp only [a]; field_simp
          rw [this, Real.rpow_two]
        have hb_eq : (fun x ↦ (‖uC x‖ ^ (q * θ)) ^ b) = fun x ↦ ‖uC x‖ ^ p := by
          ext x
          rw [← Real.rpow_mul (norm_nonneg _)]
          have : q * θ * b = p := by dsimp only [b]; field_simp
          rw [this]
        rw [hprod_eq, ha_eq, hb_eq, hL2_sq] at hholder
        have h_rpow := Real.rpow_le_rpow
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hholder
          (inv_nonneg.mpr hq_pos.le)
        rw [← one_div,
          Real.mul_rpow (Real.rpow_nonneg (sq_nonneg _) _)
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
          ← Real.rpow_mul (sq_nonneg _),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at h_rpow
        have ha_inv : 1 / a * (1 / q) = (1 - θ) / 2 := by dsimp only [a]; field_simp
        have hb_inv : 1 / b * (1 / q) = (1 / p) * θ := by dsimp only [b]; field_simp
        rw [ha_inv, hb_inv, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
          Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at h_rpow
        have h2_cancel' : (2 : ℕ) * ((1 - θ) / 2) = 1 - θ := by norm_num; ring
        rw [h2_cancel'] at h_rpow
        have hCθ : C ^ θ ≤ C := by
          calc C ^ θ ≤ C ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [Real.sqrt_nonneg K]) hθ1
            _ = C := Real.rpow_one C
        calc (∫ x, ‖uC x‖ ^ q ∂TauCeti.haarProb G) ^ (1 / q)
            ≤ ‖uH.val‖ ^ (1 - θ) *
                ((∫ x, ‖uC x‖ ^ p ∂TauCeti.haarProb G) ^ (1 / p)) ^ θ := h_rpow
          _ ≤ ‖uH.val‖ ^ (1 - θ) * (C * ‖uH‖) ^ θ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
                (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
                hLp_bound hθ0) (Real.rpow_nonneg (norm_nonneg _) _)
          _ = C ^ θ * ‖uH‖ ^ θ * ‖uH.val‖ ^ (1 - θ) := by
              rw [Real.mul_rpow hC_pos.le (norm_nonneg uH)]; ring
          _ ≤ C * ‖uH‖ ^ θ * ‖uH.val‖ ^ (1 - θ) := by
              gcongr
  -- Pass from smooth Fourier truncations to arbitrary `f : SpectralSobolevH hbi models 1`.
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have ht := SpectralSobolevH.tendsto_ofFourierSynthesis_truncation h f
  rw [Metric.tendsto_atTop] at ht
  choose T hT using fun k : ℕ ↦ ht (2 ^ (-(k + 1 : ℝ))) (by positivity)
  let S : ℕ → Finset ι := fun k ↦ (Finset.range (k + 1)).biUnion T
  have hS_sup : ∀ k : ℕ, T k ⊆ S k := fun k ↦
    Finset.subset_biUnion_of_mem T (Finset.mem_range.mpr (Nat.lt_succ_self k))
  let uH : ℕ → SpectralSobolevH hbi models 1 := fun k ↦
    SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h (S k)
      (fun i ↦ (models i).fourierOp f.val)
  let uC : ℕ → C(G, ℂ) := fun k ↦
    TauCeti.fourierSynthesis models (S k) (fun i ↦ (models i).fourierOp f.val)
  let uLq : ℕ → Lp ℂ (ENNReal.ofReal q) (TauCeti.haarProb G) := fun k ↦
    ContinuousMap.toLp (ENNReal.ofReal q) (TauCeti.haarProb G) ℂ (uC k)
  have huH_dist : ∀ k : ℕ, ‖uH k - f‖ < 2 ^ (-(k + 1 : ℝ)) := fun k ↦ by
    simpa [dist_eq_norm, uH] using hT k (S k) (hS_sup k)
  have huH_tendsto : Tendsto uH atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (huH_dist k).le) ?_
    have hpow : (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 1 : ℝ))) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
      ext k
      rw [Real.rpow_neg two_pos.le, ← Real.inv_rpow two_pos.le, one_div,
        ← Nat.cast_add_one, Real.rpow_natCast]
    rw [hpow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hnorm_uLq : ∀ k m : ℕ,
      ‖uLq k - uLq m‖ ≤ C * ‖uH k - uH m‖ ^ θ * ‖(uH k - uH m).val‖ ^ (1 - θ) := by
    intro k m
    have hdiff_C : (uLq k - uLq m : G → ℂ) =ᵐ[TauCeti.haarProb G]
        (TauCeti.fourierSynthesis models (S k ∪ S m)
          (fun i ↦ (if i ∈ S k then (models i).fourierOp f.val else 0) -
            (if i ∈ S m then (models i).fourierOp f.val else 0)) : C(G, ℂ)) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q) (𝕜 := ℂ)
          (TauCeti.haarProb G) (uC k),
        ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q) (𝕜 := ℂ)
          (TauCeti.haarProb G) (uC m)]
        with x hxk hxm
      rw [Pi.sub_apply, hxk, hxm]
      dsimp only [uC]
      rw [TauCeti.fourierSynthesis_apply, TauCeti.fourierSynthesis_apply,
        TauCeti.fourierSynthesis_apply]
      have hSk : ∑ i ∈ S k, ((models i).dim : ℂ) *
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
            ((models i).rep x ∘L (models i).fourierOp f.val).toLinearMap =
          ∑ i ∈ S k ∪ S m, ((models i).dim : ℂ) *
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
            ((models i).rep x ∘L
              (if i ∈ S k then (models i).fourierOp f.val else 0)).toLinearMap := by
        rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hnot ↦ by simp [hnot])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      have hSm : ∑ i ∈ S m, ((models i).dim : ℂ) *
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
            ((models i).rep x ∘L (models i).fourierOp f.val).toLinearMap =
          ∑ i ∈ S k ∪ S m, ((models i).dim : ℂ) *
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin (models i).dim))
            ((models i).rep x ∘L
              (if i ∈ S m then (models i).fourierOp f.val else 0)).toLinearMap := by
        rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hnot ↦ by simp [hnot])]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      rw [hSk, hSm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub, ← map_sub]
      congr 2
      ext v
      simp [ContinuousLinearMap.comp_sub]
    let F_diff := fun i : ι ↦
      (if i ∈ S k then (models i).fourierOp f.val else 0) -
        (if i ∈ S m then (models i).fourierOp f.val else 0)
    have h_uH_eq : uH k - uH m =
        SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h (S k ∪ S m) F_diff := by
      apply SpectralSobolevH.ext
      refine TauCeti.eq_of_fourierOp_eq_l2 h fun i ↦ ?_
      have hsub_val : (uH k - uH m).val = (uH k).val - (uH m).val := rfl
      rw [hsub_val, (models i).fourierOp_congr_ae (Lp.coeFn_sub _ _),
        (models i).fourierOp_sub ((Lp.memLp _).integrable one_le_two)
          ((Lp.memLp _).integrable one_le_two)]
      dsimp only [uH]
      rw [SpectralSobolevH.val_ofFourierSynthesis, SpectralSobolevH.val_ofFourierSynthesis,
        SpectralSobolevH.val_ofFourierSynthesis,
        (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
        (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
        (models i).fourierOp_congr_ae
          (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
        TauCeti.fourierOp_fourierSynthesis h, TauCeti.fourierOp_fourierSynthesis h,
        TauCeti.fourierOp_fourierSynthesis h]
      by_cases hik : i ∈ S k <;> by_cases him : i ∈ S m <;> simp [hik, him, F_diff]
    have hmem_diff : MemLp (TauCeti.fourierSynthesis models (S k ∪ S m) F_diff)
        (ENNReal.ofReal q) (TauCeti.haarProb G) :=
      (TauCeti.fourierSynthesis models (S k ∪ S m) F_diff).memLp (TauCeti.haarProb G) ℂ
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub (uLq k) (uLq m)).trans hdiff_C),
      hmem_diff.eLpNorm_eq_integral_rpow_norm (by simpa using hq_pos) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _),
      ENNReal.toReal_ofReal hq_pos.le, ← one_div, h_uH_eq]
    exact h_smooth (S k ∪ S m) F_diff
  have huLq_cauchy : CauchySeq uLq := by
    have h_lin : ∀ k m : ℕ, ‖uLq k - uLq m‖ ≤ C * ‖uH k - uH m‖ := by
      intro k m
      have hval_le : ‖(uH k - uH m).val‖ ≤ ‖uH k - uH m‖ := by
        rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
        exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
      calc ‖uLq k - uLq m‖
          ≤ C * ‖uH k - uH m‖ ^ θ * ‖(uH k - uH m).val‖ ^ (1 - θ) := hnorm_uLq k m
        _ ≤ C * ‖uH k - uH m‖ ^ θ * ‖uH k - uH m‖ ^ (1 - θ) := by
            gcongr
        _ = C * (‖uH k - uH m‖ ^ θ * ‖uH k - uH m‖ ^ (1 - θ)) := by ring
        _ = C * ‖uH k - uH m‖ := by
            congr 1
            rw [← Real.rpow_add' (norm_nonneg _) (by norm_num : θ + (1 - θ) ≠ 0),
              add_sub_cancel, Real.rpow_one]
    have h_uH_cauchy := huH_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at h_uH_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_uH_cauchy (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖uLq k - uLq m‖ ≤ C * ‖uH k - uH m‖ := h_lin k m
      _ = C * dist (uH k) (uH m) := by rw [dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN k hk m hm) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨gLq, hgLq⟩ := cauchySeq_tendsto_of_complete huLq_cauchy
  have hq_ge_two_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hq2
  have hg_eq_f : (gLq : G → ℂ) =ᵐ[TauCeti.haarProb G] (f.val : G → ℂ) := by
    have h_to_L2 : Tendsto (fun k : ℕ ↦ (uH k).val) atTop (𝓝 f.val) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp huH_tendsto)
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
    have h_g_L2 : Tendsto (fun k : ℕ ↦ eLpNorm ((uLq k : G → ℂ) - (gLq : G → ℂ)) 2
        (TauCeti.haarProb G)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp hgLq))
        (fun _ ↦ by rw [ENNReal.ofReal_zero]; exact zero_le)
        (fun k ↦ ?_)
      calc eLpNorm ((uLq k : G → ℂ) - (gLq : G → ℂ)) 2 (TauCeti.haarProb G)
          ≤ eLpNorm ((uLq k : G → ℂ) - (gLq : G → ℂ)) (ENNReal.ofReal q) (TauCeti.haarProb G) :=
            eLpNorm_le_eLpNorm_of_exponent_le hq_ge_two_enn
        _ = eLpNorm ((uLq k - gLq : Lp ℂ (ENNReal.ofReal q) (TauCeti.haarProb G)) : G → ℂ)
              (ENNReal.ofReal q) (TauCeti.haarProb G) :=
            eLpNorm_congr_ae (Lp.coeFn_sub (uLq k) gLq).symm
        _ = ENNReal.ofReal ‖uLq k - gLq‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have h_u_L2 : Tendsto (fun k : ℕ ↦ eLpNorm ((uLq k : G → ℂ) - (f.val : G → ℂ)) 2
        (TauCeti.haarProb G)) atTop (𝓝 0) := by
      have hae_k : ∀ k : ℕ, ((uLq k : G → ℂ) - (f.val : G → ℂ)) =ᵐ[TauCeti.haarProb G]
          ((uH k).val - f.val : G → ℂ) := fun k ↦ by
        filter_upwards [ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q) (𝕜 := ℂ)
            (TauCeti.haarProb G) (uC k),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) (uC k)] with x h1 h2
        rw [Pi.sub_apply, h1]
        change (uC k) x - (f.val : G → ℂ) x =
          (ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ (uC k) : G → ℂ) x - (f.val : G → ℂ) x
        rw [h2]
      have h_congr : (fun k : ℕ ↦ eLpNorm ((uLq k : G → ℂ) - (f.val : G → ℂ)) 2
          (TauCeti.haarProb G)) = fun k : ℕ ↦ eLpNorm ((uH k).val - f.val : G → ℂ) 2
          (TauCeti.haarProb G) := funext fun k ↦ eLpNorm_congr_ae (hae_k k)
      rw [h_congr]
      have h_eq_ofReal : (fun k : ℕ ↦ eLpNorm ((uH k).val - f.val : G → ℂ) 2
          (TauCeti.haarProb G)) = fun k : ℕ ↦ ENNReal.ofReal ‖(uH k).val - f.val‖ := by
        ext k
        have hsub_ae := (Lp.coeFn_sub ((uH k).val) (f.val)).symm
        rw [eLpNorm_congr_ae hsub_ae, Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      rw [h_eq_ofReal, ← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.mp h_to_L2)
    have h_diff0 : eLpNorm ((gLq : G → ℂ) - (f.val : G → ℂ)) 2 (TauCeti.haarProb G) = 0 := by
      have h_sum_0 := h_g_L2.add h_u_L2
      rw [add_zero] at h_sum_0
      refine le_antisymm (ge_of_tendsto h_sum_0 (Eventually.of_forall fun k ↦ ?_))
        (bot_le)
      have htri_ae : ((gLq : G → ℂ) - (f.val : G → ℂ)) =
          ((uLq k : G → ℂ) - (f.val : G → ℂ)) - ((uLq k : G → ℂ) - (gLq : G → ℂ)) := by
        ext x; simp only [Pi.sub_apply]; ring
      rw [htri_ae]
      calc eLpNorm (((uLq k : G → ℂ) - (f.val : G → ℂ)) -
            ((uLq k : G → ℂ) - (gLq : G → ℂ))) 2 (TauCeti.haarProb G)
          ≤ eLpNorm ((uLq k : G → ℂ) - (f.val : G → ℂ)) 2 (TauCeti.haarProb G) +
              eLpNorm ((uLq k : G → ℂ) - (gLq : G → ℂ)) 2 (TauCeti.haarProb G) :=
            eLpNorm_sub_le one_le_two
        _ = eLpNorm ((uLq k : G → ℂ) - (gLq : G → ℂ)) 2 (TauCeti.haarProb G) +
              eLpNorm ((uLq k : G → ℂ) - (f.val : G → ℂ)) 2 (TauCeti.haarProb G) := add_comm _ _
    have hae_sub := (eLpNorm_eq_zero_iff two_ne_zero).mp h_diff0
    exact hae_sub.mono fun x hx ↦ sub_eq_zero.mp hx
  refine ⟨(Lp.memLp gLq).ae_eq hg_eq_f, ?_⟩
  rw [eLpNorm_congr_ae hg_eq_f.symm, ← Lp.norm_def]
  have h_lhs_tendsto : Tendsto (fun k : ℕ ↦ ‖uLq k‖) atTop (𝓝 ‖gLq‖) :=
    hgLq.norm
  have h_rhs_tendsto : Tendsto (fun k : ℕ ↦
      C * ‖uH k‖ ^ θ * ‖(uH k).val‖ ^ (1 - θ)) atTop
      (𝓝 (C * ‖f‖ ^ θ * ‖f.val‖ ^ (1 - θ))) := by
    have h_val_tendsto : Tendsto (fun k : ℕ ↦ ‖(uH k).val‖) atTop (𝓝 ‖f.val‖) := by
      refine Tendsto.norm ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp huH_tendsto)
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
    exact ((tendsto_const_nhds.mul
      ((Real.continuous_rpow_const hθ0).continuousAt.tendsto.comp huH_tendsto.norm)).mul
      ((Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp h_val_tendsto))
  refine le_of_tendsto_of_tendsto h_lhs_tendsto h_rhs_tendsto (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hmem_k : MemLp (uC k) (ENNReal.ofReal q) (TauCeti.haarProb G) :=
    (uC k).memLp (TauCeti.haarProb G) ℂ
  rw [Lp.norm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := ENNReal.ofReal q) (𝕜 := ℂ)
      (TauCeti.haarProb G) (uC k)),
    hmem_k.eLpNorm_eq_integral_rpow_norm (by simpa using hq_pos) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _),
    ENNReal.toReal_ofReal hq_pos.le, ← one_div]
  exact h_smooth (S k) (fun i ↦ (models i).fourierOp f.val)

end GagliardoNirenberg

end Papers.arxiv_2207_06645
