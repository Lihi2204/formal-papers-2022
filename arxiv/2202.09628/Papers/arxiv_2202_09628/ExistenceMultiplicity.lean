module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v2,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09628.PalaisSmale

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Existence and Multiplicity for Semilinear Stochastic Elliptic PDEs (`arXiv:2202.09628v2`)

Formalization of Section 3.4 of I. Bailleul, H. Eulry,
and T. Robert, *Variational methods for some singular stochastic elliptic PDEs*
(`arXiv:2202.09628v2`):
finite-dimensional $L^\gamma$ lower bounds on the energy space $\mathscr{E}$, existence of a
nontrivial weak solution via Rabinowitz's linking theorem (Theorem 12 and the relaxed lower-bound
remark), unbounded-energy multiplicity via Bartsch's fountain theorem (Theorem 13), and the odd
power nonlinearity corollary $u |u|^\ell$ (Corollary 14).

## Main declarations

- `Papers.arxiv_2202_09628.exists_norm_rpow_le_integral_rpow_on_finiteDimensional`: uniform
  $L^\gamma$ lower bound on finite-dimensional subspaces of $\mathscr{E}$.
- `Papers.arxiv_2202_09628.thm_link_PDE_relaxed_lower_bound`,
  `Papers.arxiv_2202_09628.thm_link_PDE_shifted`,
  `Papers.arxiv_2202_09628.thm_link_PDE`: Theorem 12 and the weaker-$F$
  remark (`main.tex:1091`), producing a nontrivial weak solution with strictly positive energy.
- `Papers.arxiv_2202_09628.tendsto_sup_toLq_div_norm_subspaceGT`,
  `Papers.arxiv_2202_09628.thm_fountain_PDE_shifted`,
  `Papers.arxiv_2202_09628.thm_fountain_PDE`: spectral tail $L^\ell$ decay $\beta_n \to 0$ and
  Theorem 13, producing a sequence of weak solutions with
  $\Phi(u_n) \to +\infty$.
- `Papers.arxiv_2202_09628.satisfiesAssumptionARepaired_odd_power`,
  `Papers.arxiv_2202_09628.cor_power_multiplicity_seq`,
  `Papers.arxiv_2202_09628.cor_power_multiplicity`: Corollary 14 (`main.tex:1135-1141`),
  infinitely many weak solutions of $-H u + a u = u |u|^\ell$ for every non-null even natural
  number $\ell$.

## Source correspondence

- `main.tex` (`arXiv:2202.09628v2`), Subsection 3.4:
  - Theorem 12 (, lines 1048–1087): `thm_link_PDE_shifted`, `thm_link_PDE`.
  - Weaker lower-bound remark (line 1091): `thm_link_PDE_relaxed_lower_bound`.
  - Theorem 13 (, lines 1095–1131):
    `tendsto_sup_toLq_div_norm_subspaceGT`, `thm_fountain_PDE_shifted`, `thm_fountain_PDE`.
  - Corollary 14 (lines 1135–1141): `satisfiesAssumptionARepaired_odd_power`,
    `cor_power_multiplicity_seq`, `cor_power_multiplicity`.

## Formalization notes

See `Papers/arxiv_2202_09628/README.md` (`## Formalization Notes`) for:
1. Strengthening literal Assumption (A) to `SatisfiesAssumptionARepaired` (excluding $f \equiv 0$)
   in Theorems 12 and 13.
2. Repairing the PDE sign $-H u + a u = f(\cdot, u)$ in Theorem 13 (`main.tex:1098`, printed as
   $H u = a u + f(\cdot, u)$).
-/

public section

open Bundle PaperLib.CalculusOfVariations Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

/-! ### 1. Finite-dimensional $L^\gamma$ lower bounds -/

section InfiniteDimAndNormBounds

section FiniteDimRpowBound

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- On any finite-dimensional subspace $W \le \mathscr{E}$ and for any $\gamma > 2$, there exists
$\kappa_\gamma > 0$ such that $\kappa_\gamma \|u\|_{\mathscr{E}}^\gamma \le \int_{\mathcal{S}}
|u(x)|^\gamma\,\mathrm{d}x$ for all $u \in W$. -/
theorem exists_norm_rpow_le_integral_rpow_on_finiteDimensional [Nonempty S]
    (op : EllipticHeatKernelOperator I S) (W : Submodule ℝ op.Energy) [FiniteDimensional ℝ W]
    {γ : ℝ} (hγ : 2 < γ) :
    ∃ κ_γ > 0, ∀ u ∈ W,
      κ_γ * ‖u‖ ^ γ ≤ ∫ x, |op.toL2 u x| ^ γ ∂(TauCeti.riemannianVolume I S) := by
  have hγ_pos : 0 < γ := by linarith
  have hγ_gt1 : 1 < ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hγ_pos]; linarith
  let hfact : Fact (1 ≤ ENNReal.ofReal γ) := ⟨hγ_gt1.le⟩
  obtain ⟨κ₀, hκ₀_pos, hκ₀⟩ := exists_norm_le_norm_toL2_on_finiteDimensional op W
  obtain ⟨c_vol, hc_vol_pos, hc_vol⟩ :=
    norm_L2_rpow_le_const_mul_integral_rpow (I := I) (S := S) hγ
  refine ⟨c_vol * κ₀ ^ γ, mul_pos hc_vol_pos (Real.rpow_pos_of_pos hκ₀_pos γ), fun u hu ↦ ?_⟩
  let uγ := op.toLq (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u
  have hae : (fun x ↦ |uγ x| ^ γ) =ᵐ[TauCeti.riemannianVolume I S]
      fun x ↦ |op.toL2 u x| ^ γ := by
    filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u] with x hx
    rw [hx]
  have hint_eq : ∫ x, |uγ x| ^ γ ∂(TauCeti.riemannianVolume I S) =
      ∫ x, |op.toL2 u x| ^ γ ∂(TauCeti.riemannianVolume I S) := integral_congr_ae hae
  have hL2_le := hc_vol uγ (Lp.memLp uγ) (op.toL2 u)
    (op.toLq_ae_eq_toL2 (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u).symm
  rw [hint_eq] at hL2_le
  have hnorm_pow : κ₀ ^ γ * ‖u‖ ^ γ ≤ ‖op.toL2 u‖ ^ γ := by
    rw [← Real.mul_rpow hκ₀_pos.le (norm_nonneg u)]
    exact Real.rpow_le_rpow (mul_nonneg hκ₀_pos.le (norm_nonneg u)) (hκ₀ u hu) hγ_pos.le
  calc (c_vol * κ₀ ^ γ) * ‖u‖ ^ γ
      = c_vol * (κ₀ ^ γ * ‖u‖ ^ γ) := by ring
    _ ≤ c_vol * ‖op.toL2 u‖ ^ γ := mul_le_mul_of_nonneg_left hnorm_pow hc_vol_pos.le
    _ ≤ ∫ x, |op.toL2 u x| ^ γ ∂(TauCeti.riemannianVolume I S) := hL2_le

end FiniteDimRpowBound

end InfiniteDimAndNormBounds

/-! ### 2. Linking existence: Theorem 12 and Remark (`main.tex:1091`) -/

section LinkingExistence

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private lemma integral_primitiveF_comp_abs_le (op : EllipticHeatKernelOperator I S)
    {f : S → ℝ → ℝ} {r C θ ℓ c_θ : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hr : 0 ≤ r) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (hℓ : 2 < ℓ)
    (hF_ub : ∀ (x : S) (z : ℝ), |primitiveF f x z| ≤ θ * |z| ^ 2 + c_θ * |z| ^ ℓ)
    (u : op.Energy) :
    let hℓ1 : 1 < ENNReal.ofReal ℓ := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by linarith)]; linarith
    let _ : Fact (1 ≤ ENNReal.ofReal ℓ) := ⟨hℓ1.le⟩
    ∫ x, |primitiveF f x (op.toL2 u x)| ∂(TauCeti.riemannianVolume I S) ≤
      θ * ‖op.toL2 u‖ ^ 2 +
        c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ1 ENNReal.ofReal_ne_top u‖ ^ ℓ := by
  let μ := TauCeti.riemannianVolume I S
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ1 : 1 < ENNReal.ofReal ℓ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hℓ_pos]; linarith
  let hfact : Fact (1 ≤ ENNReal.ofReal ℓ) := ⟨hℓ1.le⟩
  let uℓ := op.toLq (ENNReal.ofReal ℓ) hℓ1 ENNReal.ofReal_ne_top u
  have hint_F : Integrable (fun x ↦ |primitiveF f x (op.toL2 u x)|) μ :=
    (integrable_primitiveF_comp op hf_cont hr hgrow u).norm
  have hint_sq : Integrable (fun x ↦ |op.toL2 u x| ^ 2) μ := by
    simpa only [sq_abs] using (Lp.memLp (op.toL2 u)).integrable_sq
  have hint_rpow : Integrable (fun x ↦ |uℓ x| ^ ℓ) μ := by
    have hp0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ_pos).ne'
    have h := (Lp.memLp uℓ).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hℓ_pos.le, Real.norm_eq_abs] using h
  have hL2_sq : ∫ x, |op.toL2 u x| ^ 2 ∂μ = ‖op.toL2 u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
  have hLℓ_pow : ∫ x, |uℓ x| ^ ℓ ∂μ = ‖uℓ‖ ^ ℓ := by
    have hp0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.mpr hℓ_pos).ne'
    have hofReal : ∫⁻ x, ‖uℓ x‖ₑ ^ ℓ ∂μ = ENNReal.ofReal (∫ x, |uℓ x| ^ ℓ ∂μ) := by
      rw [lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hℓ_pos.le]]
      exact (ofReal_integral_eq_lintegral_ofReal hint_rpow
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
    have hnn : 0 ≤ ∫ x, |uℓ x| ^ ℓ ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable uℓ), ENNReal.toReal_ofReal hℓ_pos.le, hofReal, ENNReal.toReal_rpow,
      ← ENNReal.rpow_mul, one_div_mul_cancel hℓ_pos.ne', ENNReal.rpow_one,
      ENNReal.toReal_ofReal hnn]
  have hae : ∀ᵐ x ∂μ,
      |primitiveF f x (op.toL2 u x)| ≤ θ * |op.toL2 u x| ^ 2 + c_θ * |uℓ x| ^ ℓ := by
    filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal ℓ) hℓ1 ENNReal.ofReal_ne_top u] with x hx
    rw [hx]
    exact hF_ub x (op.toL2 u x)
  have hmono := integral_mono_ae hint_F
    (show Integrable (fun x ↦ θ * |op.toL2 u x| ^ 2 + c_θ * |uℓ x| ^ ℓ) μ from
      (hint_sq.const_mul θ).add (hint_rpow.const_mul c_θ)) hae
  rw [integral_add (hint_sq.const_mul θ) (hint_rpow.const_mul c_θ),
    integral_const_mul, integral_const_mul, hL2_sq, hLℓ_pow] at hmono
  exact hmono

private lemma exists_r1_highSubspace_inf_pos (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {ℓ Cf : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hℓ : 2 < ℓ) (hCf : 0 ≤ Cf)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ Cf * (1 + |z| ^ (ℓ - 1)))
    (hf_o : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|) :
    ∃ r₁ > 0, ∃ α > 0,
      ∀ u ∈ sd.highSubspace sd.numNonpos, ‖u‖ = r₁ → α ≤ energyFunctional op a f u := by
  let δ : ℝ := sd.posSpectralGap
  have hδ : 0 < δ := sd.posSpectralGap_pos
  let C₂ : ℝ := ‖op.toL2‖
  have hC₂_nn : 0 ≤ C₂ := norm_nonneg _
  let denom_θ : ℝ := 4 * (C₂ ^ 2 + 1)
  have hdenom_θ : 0 < denom_θ := by positivity
  let θ : ℝ := δ / denom_θ
  have hθ_pos : 0 < θ := div_pos hδ hdenom_θ
  obtain ⟨c_θ, hc_θ, hF_ub⟩ := exists_primitiveF_le_quad_add_rpow_of_bounds
    (fun x ↦ (hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable)
    hℓ hCf hgrow hf_o hθ_pos
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ_gt1 : 1 < ENNReal.ofReal ℓ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hℓ_pos]; linarith
  let hfact : Fact (1 ≤ ENNReal.ofReal ℓ) := ⟨hℓ_gt1.le⟩
  let C_ℓ : ℝ := ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top‖
  let c' : ℝ := c_θ * C_ℓ ^ ℓ + 1
  have hc'_pos : 0 < c' := by positivity
  have hθC₂ : θ * C₂ ^ 2 ≤ δ / 4 := by
    dsimp only [θ, denom_θ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hdenom_θ (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hδ]
  have hlower : ∀ u ∈ sd.highSubspace sd.numNonpos,
      (δ / 4) * ‖u‖ ^ 2 - c' * ‖u‖ ^ ℓ ≤ energyFunctional op a f u := fun u hu ↦ by
    rw [energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hℓ1_nn hgrow u,
      quadPotential_def]
    have hquad_eq :
        (1 / 2 : ℝ) * ‖u‖ ^ 2 +
            (1 / 2 : ℝ) * ∫ x, a x * op.toL2 u x * op.toL2 u x ∂(TauCeti.riemannianVolume I S) =
          (1 / 2 : ℝ) *
            (‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) := by
      have ha_sq : ∫ x, a x * op.toL2 u x * op.toL2 u x ∂(TauCeti.riemannianVolume I S) =
          ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [ha_sq]; ring
    have hgap : (δ / 2) * ‖u‖ ^ 2 ≤
        (1 / 2 : ℝ) *
          (‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) := by
      linarith [sd.posSpectralGap_mul_norm_sq_le hu]
    have hprim_le : ∫ x, primitiveF f x (op.toL2 u x) ∂(TauCeti.riemannianVolume I S) ≤
        θ * ‖op.toL2 u‖ ^ 2 +
          c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ := by
      have habs_le : ∫ x, primitiveF f x (op.toL2 u x) ∂(TauCeti.riemannianVolume I S) ≤
          ∫ x, |primitiveF f x (op.toL2 u x)| ∂(TauCeti.riemannianVolume I S) :=
        integral_mono (integrable_primitiveF_comp op hf_cont hℓ1_nn hgrow u)
          (integrable_primitiveF_comp op hf_cont hℓ1_nn hgrow u).norm
          fun x ↦ le_abs_self _
      exact habs_le.trans
        (integral_primitiveF_comp_abs_le op hf_cont hℓ1_nn hgrow hℓ hF_ub u)
    have hL2_le : θ * ‖op.toL2 u‖ ^ 2 ≤ (δ / 4) * ‖u‖ ^ 2 := by
      have h1 : ‖op.toL2 u‖ ^ 2 ≤ (C₂ * ‖u‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (op.toL2 u), mul_nonneg hC₂_nn (norm_nonneg u)])
          (op.toL2.le_opNorm u)
      calc θ * ‖op.toL2 u‖ ^ 2
          ≤ θ * (C₂ * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left h1 hθ_pos.le
        _ = (θ * C₂ ^ 2) * ‖u‖ ^ 2 := by ring
        _ ≤ (δ / 4) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hθC₂ (sq_nonneg ‖u‖)
    have hLℓ_le :
        c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ ≤ c' * ‖u‖ ^ ℓ := by
      have h1 : ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ ≤
          (C_ℓ * ‖u‖) ^ ℓ :=
        Real.rpow_le_rpow (norm_nonneg _)
          ((op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top).le_opNorm u) hℓ_pos.le
      calc c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ
          ≤ c_θ * (C_ℓ * ‖u‖) ^ ℓ := mul_le_mul_of_nonneg_left h1 hc_θ.le
        _ = (c_θ * C_ℓ ^ ℓ) * ‖u‖ ^ ℓ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg u)]; ring
        _ ≤ c' * ‖u‖ ^ ℓ := by
            refine mul_le_mul_of_nonneg_right (by dsimp only [c']; linarith)
              (Real.rpow_nonneg (norm_nonneg u) ℓ)
    linarith
  have hℓ2_pos : 0 < ℓ - 2 := sub_pos.mpr hℓ
  let r₁ : ℝ := (δ / (8 * c')) ^ (1 / (ℓ - 2))
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos hδ (by positivity)) _
  refine ⟨r₁, hr₁_pos, (δ / 8) * r₁ ^ 2, by positivity, fun u hu hun ↦ ?_⟩
  have hr₁_pow : c' * r₁ ^ (ℓ - 2) = δ / 8 := by
    dsimp only [r₁]
    rw [← Real.rpow_mul (div_pos hδ (by positivity)).le, one_div_mul_cancel hℓ2_pos.ne',
      Real.rpow_one]
    field_simp [hc'_pos.ne']
  have hrpow_split : r₁ ^ ℓ = r₁ ^ (2 : ℝ) * r₁ ^ (ℓ - 2) := by
    rw [← Real.rpow_add hr₁_pos, add_sub_cancel]
  have h_eq : (δ / 4) * ‖u‖ ^ 2 - c' * ‖u‖ ^ ℓ = (δ / 8) * r₁ ^ 2 := by
    rw [hun, hrpow_split, Real.rpow_two]
    calc (δ / 4) * r₁ ^ 2 - c' * (r₁ ^ 2 * r₁ ^ (ℓ - 2))
        = (δ / 4) * r₁ ^ 2 - (c' * r₁ ^ (ℓ - 2)) * r₁ ^ 2 := by ring
      _ = (δ / 4) * r₁ ^ 2 - (δ / 8) * r₁ ^ 2 := by rw [hr₁_pow]
      _ = (δ / 8) * r₁ ^ 2 := by ring
  linarith [hlower u hu]

private lemma exists_r2_halfBall_upper_bound_of_lower [Nonempty S]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    (W : Submodule ℝ op.Energy) [FiniteDimensional ℝ W]
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} {ℓ Cf γ c₁ c₂ : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hℓ : 2 < ℓ) (hgrow_f : ∀ (x : S) (z : ℝ), |f x z| ≤ Cf * (1 + |z| ^ (ℓ - 1)))
    (hγ : 2 < γ) (hc₁ : 0 < c₁)
    (hF_low : ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f x z)
    {r₁ : ℝ} :
    ∃ r₂ > r₁, ∀ u ∈ W, ‖u‖ ≥ r₂ → energyFunctional op a f u ≤ 0 := by
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  obtain ⟨κ_γ, hκ_γ_pos, hκ_γ⟩ :=
    exists_norm_rpow_le_integral_rpow_on_finiteDimensional op W hγ
  obtain ⟨Ca, hCa_nn, hCa⟩ := exists_abs_quadPotential_le op hp ha
  let μ := TauCeti.riemannianVolume I S
  let A : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ca
  let B : ℝ := c₁ * κ_γ
  let C_const : ℝ := c₂ * μ.real univ
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := mul_pos hc₁ hκ_γ_pos
  have hupper : ∀ u ∈ W, energyFunctional op a f u ≤ A * ‖u‖ ^ 2 - B * ‖u‖ ^ γ + C_const :=
    fun u hu ↦ by
      rw [energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hℓ1_nn hgrow_f u]
      have hquad : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * quadPotential op a u u ≤ A * ‖u‖ ^ 2 := by
        have h1 : quadPotential op a u u ≤ Ca * ‖u‖ ^ 2 :=
          (le_abs_self _).trans ((hCa u u).trans_eq (by ring))
        dsimp only [A]; linarith
      have hprim_low : B * ‖u‖ ^ γ - C_const ≤ ∫ x, primitiveF f x (op.toL2 u x) ∂μ := by
        have hγ_pos : 0 < γ := by linarith
        have hγ_gt1 : 1 < ENNReal.ofReal γ := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hγ_pos]; linarith
        let hfact_γ : Fact (1 ≤ ENNReal.ofReal γ) := ⟨hγ_gt1.le⟩
        let uγ := op.toLq (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u
        have hint_rpow : Integrable (fun x ↦ |op.toL2 u x| ^ γ) μ := by
          have hp0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ_pos).ne'
          have h := (Lp.memLp uγ).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
          have hae : (fun x ↦ |uγ x| ^ γ) =ᵐ[μ] fun x ↦ |op.toL2 u x| ^ γ := by
            filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u]
              with x hx
            rw [hx]
          refine Integrable.congr ?_ hae
          simpa only [ENNReal.toReal_ofReal hγ_pos.le, Real.norm_eq_abs] using h
        have hint_lhs : Integrable (fun x ↦ c₁ * |op.toL2 u x| ^ γ - c₂) μ :=
          (hint_rpow.const_mul c₁).sub (integrable_const c₂)
        have hint_rhs : Integrable (fun x ↦ primitiveF f x (op.toL2 u x)) μ :=
          integrable_primitiveF_comp op hf_cont hℓ1_nn hgrow_f u
        have hmono := integral_mono hint_lhs hint_rhs fun x ↦ hF_low x (op.toL2 u x)
        rw [integral_sub (hint_rpow.const_mul c₁) (integrable_const c₂), integral_const_mul,
          integral_const, smul_eq_mul, mul_comm (μ.real univ)] at hmono
        have hκ := mul_le_mul_of_nonneg_left (hκ_γ u hu) hc₁.le
        dsimp only [B, C_const]; linarith
      linarith
  have hγ2_pos : 0 < γ - 2 := sub_pos.mpr hγ
  let M_r : ℝ := (2 * A / B) ^ (1 / (γ - 2))
  let C_top : ℝ := max (C_const + A * M_r ^ 2) 0
  let R₀ : ℝ := max (max r₁ 1) (max M_r ((2 / B) * C_top)) + 1
  have hR₀_gt_r₁ : r₁ < R₀ := by
    have : r₁ ≤ max (max r₁ 1) (max M_r ((2 / B) * C_top)) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  refine ⟨R₀, hR₀_gt_r₁, fun u hu hu_ge ↦ ?_⟩
  have hu_ge1 : 1 ≤ ‖u‖ :=
    le_trans (le_trans (le_max_right r₁ 1) (le_max_left _ _)) (by linarith)
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans_le hu_ge1
  have hu_ge_Mr : M_r ≤ ‖u‖ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith)
  have hMr_nn : 0 ≤ M_r := Real.rpow_nonneg (div_pos (by positivity) hB_pos).le _
  have h2AB : 2 * A / B ≤ ‖u‖ ^ (γ - 2) := by
    calc 2 * A / B
        = M_r ^ (γ - 2) := by
          dsimp only [M_r]
          rw [← Real.rpow_mul (div_pos (by positivity) hB_pos).le,
            one_div_mul_cancel hγ2_pos.ne', Real.rpow_one]
      _ ≤ ‖u‖ ^ (γ - 2) := Real.rpow_le_rpow hMr_nn hu_ge_Mr hγ2_pos.le
  have hA_half : A * ‖u‖ ^ 2 ≤ (B / 2) * ‖u‖ ^ γ := by
    have h1 : 2 * A ≤ B * ‖u‖ ^ (γ - 2) := by
      rw [mul_comm B]; exact (div_le_iff₀ hB_pos).mp h2AB
    calc A * ‖u‖ ^ 2
        = ((2 * A) / 2) * ‖u‖ ^ 2 := by ring
      _ ≤ ((B * ‖u‖ ^ (γ - 2)) / 2) * ‖u‖ ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 zero_le_two) (sq_nonneg _)
      _ = (B / 2) * (‖u‖ ^ (γ - 2) * ‖u‖ ^ (2 : ℝ)) := by ring
      _ = (B / 2) * ‖u‖ ^ γ := by rw [← Real.rpow_add hu_pos, sub_add_cancel]
  have hC_ge : (2 / B) * C_top ≤ ‖u‖ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)
  have hC_half : C_const ≤ (B / 2) * ‖u‖ ^ γ := by
    have hC_top : C_top ≤ (B / 2) * ‖u‖ := by
      have h := mul_le_mul_of_nonneg_left hC_ge (half_pos hB_pos).le
      have heq : B / 2 * (2 / B * C_top) = C_top := by field_simp [hB_pos.ne']
      rwa [heq] at h
    have h1_le_pow : ‖u‖ ≤ ‖u‖ ^ γ := by
      calc ‖u‖ = ‖u‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖u‖ ^ γ := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
    have hC_le : C_const ≤ C_top := by
      refine le_trans ?_ (le_max_left _ 0)
      linarith [mul_nonneg hA_pos.le (sq_nonneg M_r)]
    exact hC_le.trans (hC_top.trans (mul_le_mul_of_nonneg_left h1_le_pow (half_pos hB_pos).le))
  linarith [hupper u hu]

private lemma energyFunctional_zero (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    (f : S → ℝ → ℝ) : energyFunctional op a f 0 = 0 := by
  rw [energyFunctional_def, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  have hae : (fun x ↦ (1 / 2 : ℝ) * a x * (op.toL2 (0 : op.Energy) x) ^ 2 -
      primitiveF f x (op.toL2 (0 : op.Energy) x)) =ᵐ[TauCeti.riemannianVolume I S]
      fun _ ↦ (0 : ℝ) := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (TauCeti.riemannianVolume I S)] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero, mul_zero, primitiveF_zero, sub_zero]
  rw [integral_congr_ae hae, integral_zero]

/-- **Theorem 12 with relaxed primitive lower bound (`main.tex:1091`)**:
given a spectral decomposition `sd` of $-H_c + a$ on a nonempty compact Riemannian manifold, if
$a \in L^p(\mathcal{S})$ ($p > 1$) and $f$ satisfies the growth, regularity, small-$z$, and
Ambrosetti–Rabinowitz conditions of `SatisfiesAssumptionARepaired` while replacing $F \ge 0$ by
$\frac{\mu_m}{2} z^2 \le F(x, z)$ when $m \ge 0$ (`sd.numNonpos ≠ 0`), then $-H_c u + a u =
f(\cdot, u)$ admits a nontrivial weak solution with strictly positive energy. -/
theorem thm_link_PDE_relaxed_lower_bound [Nonempty S]
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_grow : ∃ ℓ : ℝ, 2 < ℓ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1)))
    (hf_o : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|)
    (hf_low : sd.numNonpos ≠ 0 →
      ∀ (x : S) (z : ℝ), (sd.eigenvalue (sd.numNonpos - 1) / 2) * z ^ 2 ≤ primitiveF f x z)
    (hf_ar : ∃ k : ℝ, 0 < k ∧ ∃ γ : ℝ, 2 < γ ∧
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : S, c₀ ≤ primitiveF f x k ∧ c₀ ≤ primitiveF f x (-k)) ∧
      ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z) :
    ∃ u : op.Energy, u ≠ 0 ∧ IsWeakSolution op a f u ∧ 0 < energyFunctional op a f u := by
  rcases hf_grow with ⟨ℓ, hℓ, Cf, hCf_nn, hgrow_f⟩
  rcases hf_ar with ⟨k, hk, γ, hγ, ⟨c₀, hc₀, hbase⟩, har⟩
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  let M_small : ℝ := Cf * (k + k ^ ℓ / ℓ)
  have hM_small_nn : 0 ≤ M_small := by positivity
  have hF_small : ∀ (x : S) (z : ℝ), |z| < k → -M_small ≤ primitiveF f x z := fun x z hkz ↦ by
    have h := abs_primitiveF_le hℓ1_nn hgrow_f x
      ((hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable) z
    rw [sub_add_cancel] at h
    have hpow : |z| + |z| ^ ℓ / ℓ ≤ k + k ^ ℓ / ℓ :=
      add_le_add hkz.le (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg z) hkz.le hℓ_pos.le) hℓ_pos.le)
    have habs : |primitiveF f x z| ≤ M_small :=
      h.trans (mul_le_mul_of_nonneg_left hpow hCf_nn)
    linarith [neg_abs_le (primitiveF f x z)]
  have hfx : ∀ x : S, Continuous (f x) := fun x ↦ hf_cont.comp (Continuous.prodMk_right x)
  obtain ⟨hc₁, hF_low_pow⟩ := exists_superquadratic_lower_bound_primitiveF_of_small_lower hfx
    hM_small_nn hk hγ hc₀ hF_small hbase har
  set c₁ : ℝ := c₀ * k ^ (-γ)
  set c₂ : ℝ := c₀ + M_small
  have hc₂ : 0 < c₂ := by positivity
  have hps : TauCeti.IsPalaisSmale (energyFunctional op a f) :=
    isPalaisSmale_energyFunctional_of_bounds sd hp ha hf_cont hℓ hCf_nn hgrow_f
      hk hγ hc₁ hc₂ har hF_low_pow
  obtain ⟨r₁, hr₁_pos, α, hα_pos, h_sphere⟩ :=
    exists_r1_highSubspace_inf_pos op sd hp ha hf_cont hℓ hCf_nn hgrow_f hf_o
  let e := sd.basisEnergy sd.numNonpos
  have he_norm : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr (sd.basisEnergy_ne_zero sd.numNonpos)
  let y₀ : op.Energy := (r₁ * ‖e‖⁻¹) • e
  have hy₀_mem : y₀ ∈ sd.highSubspace sd.numNonpos :=
    Submodule.smul_mem _ _ (sd.basisEnergy_mem_highSubspace le_rfl)
  have hy₀_norm : ‖y₀‖ = r₁ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr₁_pos.le (inv_nonneg.mpr (norm_nonneg e))),
      mul_assoc, inv_mul_cancel₀ he_norm, mul_one]
  let W : Submodule ℝ op.Energy := sd.lowSubspace sd.numNonpos ⊔ Submodule.span ℝ {y₀}
  have _ : FiniteDimensional ℝ (sd.lowSubspace sd.numNonpos) :=
    sd.finiteDimensional_lowSubspace sd.numNonpos
  have _ : FiniteDimensional ℝ (Submodule.span ℝ {y₀}) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton y₀)
  have _ : FiniteDimensional ℝ W := Submodule.finiteDimensional_sup _ _
  obtain ⟨r₂, hr₁₂, hr₂_le⟩ :=
    exists_r2_halfBall_upper_bound_of_lower op W hp ha hf_cont hℓ hgrow_f hγ hc₁ hF_low_pow
      (r₁ := r₁)
  have hbdry_le : ∀ u ∈ linkingHalfBallBoundary (sd.lowSubspace sd.numNonpos) y₀ r₂,
      energyFunctional op a f u ≤ 0 := fun u hu ↦ by
    rcases mem_linkingHalfBallBoundary_iff.mp hu with
      ⟨v, hv, t, _, rfl, hcase⟩
    rcases hcase with ⟨ht0, _⟩ | hnorm_eq
    · rw [ht0, zero_smul, add_zero]
      by_cases hnum : sd.numNonpos = 0
      · have hv0 : v = 0 := by simpa [hnum, sd.lowSubspace_zero] using hv
        rw [hv0, energyFunctional_zero]
      · have hlow_v := hf_low hnum
        rw [energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hℓ1_nn hgrow_f v,
          quadPotential_def]
        have ha_sq : ∫ x, a x * op.toL2 v x * op.toL2 v x ∂(TauCeti.riemannianVolume I S) =
            ∫ x, a x * (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        have hquad_le := sd.quadForm_le_eigenvalue_mul_norm_toL2_sq_of_mem_lowSubspace hv
        have hL2_sq : ∫ x, (op.toL2 v x) ^ 2 ∂(TauCeti.riemannianVolume I S) = ‖op.toL2 v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
        have hint_sq : Integrable (fun x ↦ (sd.eigenvalue (sd.numNonpos - 1) / 2) *
            (op.toL2 v x) ^ 2) (TauCeti.riemannianVolume I S) :=
          (Lp.memLp (op.toL2 v)).integrable_sq.const_mul _
        have hint_F : Integrable (fun x ↦ primitiveF f x (op.toL2 v x))
            (TauCeti.riemannianVolume I S) :=
          integrable_primitiveF_comp op hf_cont hℓ1_nn hgrow_f v
        have hmono := integral_mono hint_sq hint_F fun x ↦ hlow_v x (op.toL2 v x)
        rw [integral_const_mul, hL2_sq] at hmono
        rw [ha_sq]
        linarith
    · refine hr₂_le _ (Submodule.add_mem _ (Submodule.mem_sup_left hv) ?_) hnorm_eq.ge
      exact Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.subset_span rfl))
  have hS_ne : (energyFunctional op a f ''
      {z ∈ sd.highSubspace sd.numNonpos | ‖z‖ = r₁}).Nonempty :=
    ⟨energyFunctional op a f y₀, y₀, ⟨hy₀_mem, hy₀_norm⟩, rfl⟩
  have hS_bdd : BddBelow (energyFunctional op a f ''
      {z ∈ sd.highSubspace sd.numNonpos | ‖z‖ = r₁}) := by
    refine ⟨α, ?_⟩
    rintro _ ⟨z, ⟨hz, hznorm⟩, rfl⟩
    exact h_sphere z hz hznorm
  have hB_ne : (energyFunctional op a f ''
      linkingHalfBallBoundary (sd.lowSubspace sd.numNonpos) y₀ r₂).Nonempty :=
    ⟨energyFunctional op a f 0, 0,
      zero_mem_linkingHalfBallBoundary (hr₁_pos.le.trans hr₁₂.le), rfl⟩
  have hsSup_le : sSup (energyFunctional op a f ''
      linkingHalfBallBoundary (sd.lowSubspace sd.numNonpos) y₀ r₂) ≤ 0 :=
    csSup_le hB_ne (by rintro _ ⟨u, hu, rfl⟩; exact hbdry_le u hu)
  have hsInf_ge : α ≤ sInf (energyFunctional op a f ''
      {z ∈ sd.highSubspace sd.numNonpos | ‖z‖ = r₁}) :=
    le_csInf hS_ne (by rintro _ ⟨z, ⟨hz, hznorm⟩, rfl⟩; exact h_sphere z hz hznorm)
  have hsep : sSup (energyFunctional op a f ''
      linkingHalfBallBoundary (sd.lowSubspace sd.numNonpos) y₀ r₂) <
      sInf (energyFunctional op a f '' {z ∈ sd.highSubspace sd.numNonpos | ‖z‖ = r₁}) :=
    lt_of_le_of_lt hsSup_le (lt_of_lt_of_le hα_pos hsInf_ge)
  obtain ⟨u, _, hsol, hlb⟩ := thm_rabinowitz_linking_low_high sd hp ha hf_cont hℓ1_nn hgrow_f
    sd.numNonpos hr₁_pos hr₁₂ hy₀_mem hy₀_norm hS_bdd hsep (hps.isPalaisSmaleAt _)
  have hu_pos : 0 < energyFunctional op a f u := lt_of_lt_of_le (lt_of_lt_of_le hα_pos hsInf_ge) hlb
  have hu_ne : u ≠ 0 := fun hzero ↦ by
    rw [hzero, energyFunctional_zero] at hu_pos
    exact lt_irrefl 0 hu_pos
  exact ⟨u, hu_ne, hsol, hu_pos⟩

section ClosedSurfaceLinking

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IB : ModelWithCorners ℝ E H} [IB.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold IB ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ E (fun x : M ↦ TangentSpace IB x)]
  [IsRiemannianManifold IB M]

/-- **Theorem 12 for the shifted equation $-H_c u + a u = f(\cdot, u)$**:
on a nonempty closed 2D Riemannian surface, for every $a \in L^p(\mathcal{S})$ ($p > 1$) and every
nonlinearity $f$ satisfying `SatisfiesAssumptionARepaired`, there exists a nontrivial weak solution
$u \in \mathscr{E}$ ($u \ne 0$) with strictly positive energy. -/
theorem thm_link_PDE_shifted [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {f : M → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f) :
    ∃ u : op.Energy, u ≠ 0 ∧ IsWeakSolution op a f u ∧ 0 < energyFunctional op a f u := by
  obtain ⟨sd⟩ := nonempty_spectralDecomposition_of_memLp hdim op hp ha
  rw [satisfiesAssumptionARepaired_def] at hf
  rcases hf with ⟨hf_cont, _, _, ⟨ℓ, hℓ, C, hC, hgrow, _⟩, hf_o, hf_nn,
    ⟨k, hk, γ, hγ, hbase, har⟩⟩
  refine thm_link_PDE_relaxed_lower_bound op sd hp ha hf_cont ⟨ℓ, hℓ, C, hC, hgrow⟩ hf_o
    (fun hnum x z ↦ ?_) ⟨k, hk, γ, hγ, hbase, har⟩
  have hμ_le : sd.eigenvalue (sd.numNonpos - 1) ≤ 0 :=
    sd.eigenvalue_sub_one_le_zero (Nat.pos_of_ne_zero hnum)
  have h1 : (sd.eigenvalue (sd.numNonpos - 1) / 2) * z ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hμ_le zero_le_two) (sq_nonneg z)
  exact h1.trans (hf_nn x z)

/-- **Theorem 12** for $-H u + a u = f(\cdot, u)$ (`\eqref{EqModelEqPrime}`,
`main.tex:1048-1087`): on a nonempty closed 2D Riemannian surface, for every
$a \in L^p(\mathcal{S})$ ($p > 1$) and every nonlinearity $f$ satisfying
`SatisfiesAssumptionARepaired` (see `README.md`, `## Formalization Notes`), the unshifted equation
$-H u + a u = f(\cdot, u)$ admits a nontrivial weak solution $u \ne 0$ in $\mathscr{E}$ with
strictly positive energy. -/
theorem thm_link_PDE [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {f : M → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f) :
    ∃ u : op.Energy, u ≠ 0 ∧ IsWeakSolutionUnshifted op a f u ∧
      0 < energyFunctional op (fun x ↦ a x - op.shift) f u := by
  obtain ⟨u, hne, hsol, hpos⟩ :=
    thm_link_PDE_shifted hdim op hp (ha.sub (memLp_const op.shift)) hf
  exact ⟨u, hne, (isWeakSolutionUnshifted_iff op a f u).mpr hsol, hpos⟩

end ClosedSurfaceLinking

end LinkingExistence

/-! ### 3. Fountain multiplicity: Theorem 13 and Corollary 14 -/

section FountainMultiplicity

section SpectralTailDecay

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private noncomputable def tailEmbedRatio {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ u ∈ sd.subspaceGT n, u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖}

private lemma tailEmbedRatio_nonneg {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (n : ℕ) :
    0 ≤ tailEmbedRatio sd q hq hq_top n := by
  let e := sd.basisEnergy (n + 1)
  have he_mem : e ∈ sd.subspaceGT n := by
    rw [sd.subspaceGT_eq_highSubspace]; exact sd.basisEnergy_mem_highSubspace le_rfl
  have he_ne : e ≠ 0 := sd.basisEnergy_ne_zero (n + 1)
  have hbdd : BddAbove {r : ℝ | ∃ u ∈ sd.subspaceGT n,
      u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖} := by
    refine ⟨‖op.toLq q hq hq_top‖, ?_⟩
    rintro _ ⟨u, _, hu_ne, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hu_ne)).mpr ((op.toLq q hq hq_top).le_opNorm u)
  have hmem : ‖op.toLq q hq hq_top e‖ / ‖e‖ ∈
      {r : ℝ | ∃ u ∈ sd.subspaceGT n, u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖} :=
    ⟨e, he_mem, he_ne, rfl⟩
  exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd hmem)

private lemma le_tailEmbedRatio_mul_norm {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (n : ℕ) {u : op.Energy} (hu : u ∈ sd.subspaceGT n) :
    ‖op.toLq q hq hq_top u‖ ≤ tailEmbedRatio sd q hq hq_top n * ‖u‖ := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hbdd : BddAbove {r : ℝ | ∃ v ∈ sd.subspaceGT n,
        v ≠ 0 ∧ r = ‖op.toLq q hq hq_top v‖ / ‖v‖} := by
      refine ⟨‖op.toLq q hq hq_top‖, ?_⟩
      rintro _ ⟨v, _, hv_ne, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hv_ne)).mpr ((op.toLq q hq hq_top).le_opNorm v)
    have hle := le_csSup hbdd ⟨u, hu, hu0, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hu0)).mp hle

private lemma tailEmbedRatio_antitone {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    Antitone (tailEmbedRatio sd q hq hq_top) := fun m n hmn ↦ by
  let e := sd.basisEnergy (n + 1)
  have hne : {r : ℝ | ∃ u ∈ sd.subspaceGT n,
      u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖}.Nonempty :=
    ⟨‖op.toLq q hq hq_top e‖ / ‖e‖, e,
      by rw [sd.subspaceGT_eq_highSubspace]; exact sd.basisEnergy_mem_highSubspace le_rfl,
      sd.basisEnergy_ne_zero (n + 1), rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ u ∈ sd.subspaceGT m,
      u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖} := by
    refine ⟨‖op.toLq q hq hq_top‖, ?_⟩
    rintro _ ⟨u, _, hu_ne, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hu_ne)).mpr ((op.toLq q hq hq_top).le_opNorm u)
  refine csSup_le hne ?_
  rintro _ ⟨u, hu_n, hu_ne, rfl⟩
  have hu_m : u ∈ sd.subspaceGT m := by
    rw [sd.subspaceGT_eq_highSubspace] at hu_n ⊢
    exact sd.highSubspace_antitone (Nat.succ_le_succ hmn) hu_n
  exact le_csSup hbdd ⟨u, hu_m, hu_ne, rfl⟩

/-- **Compactness decay of tail $L^q$ norms (`main.tex:1111, 1119`)**:
$\beta_n = \sup_{u \in \mathscr{E}_{> n} \setminus \{0\}} \frac{\|u\|_{L^q}}{\|u\|_{\mathscr{E}}}
\to 0$ as $n \to \infty$ for every $1 < q < \infty$. -/
theorem tendsto_sup_toLq_div_norm_subspaceGT {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    Tendsto (fun n ↦
      sSup {r : ℝ | ∃ u ∈ sd.subspaceGT n, u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖})
      atTop (𝓝 0) := by
  let β : ℕ → ℝ := tailEmbedRatio sd q hq hq_top
  have hβ_anti : Antitone β := tailEmbedRatio_antitone sd q hq hq_top
  have hβ_nn : ∀ n, 0 ≤ β n := tailEmbedRatio_nonneg sd q hq hq_top
  have hchoose : ∀ n : ℕ, ∃ u ∈ sd.subspaceGT n, ‖u‖ = 1 ∧ β n / 2 ≤ ‖op.toLq q hq hq_top u‖ :=
    fun n ↦ by
      by_cases h0 : β n = 0
      · let e := sd.basisEnergy (n + 1)
        have he_norm : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr (sd.basisEnergy_ne_zero (n + 1))
        refine ⟨‖e‖⁻¹ • e, Submodule.smul_mem _ _ ?_, ?_, ?_⟩
        · rw [sd.subspaceGT_eq_highSubspace]; exact sd.basisEnergy_mem_highSubspace le_rfl
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),
            inv_mul_cancel₀ he_norm]
        · rw [h0]; norm_num
      · have hβ_pos : 0 < β n := lt_of_le_of_ne (hβ_nn n) (Ne.symm h0)
        have hlt : β n / 2 < β n := by linarith
        let e := sd.basisEnergy (n + 1)
        have hne : {r : ℝ | ∃ u ∈ sd.subspaceGT n,
            u ≠ 0 ∧ r = ‖op.toLq q hq hq_top u‖ / ‖u‖}.Nonempty :=
          ⟨‖op.toLq q hq hq_top e‖ / ‖e‖, e,
            by rw [sd.subspaceGT_eq_highSubspace]; exact sd.basisEnergy_mem_highSubspace le_rfl,
            sd.basisEnergy_ne_zero (n + 1), rfl⟩
        obtain ⟨_, ⟨v, hv_mem, hv_ne, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let u : op.Energy := ‖v‖⁻¹ • v
        refine ⟨u, Submodule.smul_mem _ _ hv_mem, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
        · dsimp only [u]
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_eq_div]
          exact hgt.le
  choose u hu_mem hu_norm hu_lb using hchoose
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hu_norm n]
  obtain ⟨u₀, φ, hφ_mono, hweak⟩ := op.exists_weak_subseq_of_bounded hu_bdd
  have hu₀_zero : u₀ = 0 := by
    refine sd.eq_zero_of_forall_inner_toL2_eq_zero fun i ↦ ?_
    have hL2_lim : Tendsto (fun k ↦ op.toL2 (u (φ k))) atTop (𝓝 (op.toL2 u₀)) :=
      op.tendsto_toL2_of_weak_tendsto hweak
    have hinner_lim : Tendsto (fun k ↦ ⟪sd.basisL2 i, op.toL2 (u (φ k))⟫_ℝ) atTop
        (𝓝 ⟪sd.basisL2 i, op.toL2 u₀⟫_ℝ) :=
      ((innerSL ℝ (sd.basisL2 i)).continuous.tendsto _).comp hL2_lim
    have hev0 : ∀ᶠ n in atTop, ⟪sd.basisL2 i, op.toL2 (u n)⟫_ℝ = 0 :=
      sd.eventually_inner_toL2_eq_zero_of_mem_highSubspace
        (fun n ↦ by
          have hn : u n ∈ sd.subspaceGT n := hu_mem n
          rw [sd.subspaceGT_eq_highSubspace] at hn
          exact sd.highSubspace_antitone (Nat.le_succ n) hn) i
    have hev0_φ : ∀ᶠ k in atTop, ⟪sd.basisL2 i, op.toL2 (u (φ k))⟫_ℝ = 0 :=
      hφ_mono.tendsto_atTop.eventually hev0
    have hzero_lim : Tendsto (fun k ↦ ⟪sd.basisL2 i, op.toL2 (u (φ k))⟫_ℝ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev0_φ.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique hinner_lim hzero_lim
  have hLq_lim : Tendsto (fun k ↦ ‖op.toLq q hq hq_top (u (φ k))‖) atTop (𝓝 0) := by
    have h := (op.tendsto_toLq_of_weak_tendsto q hq hq_top hweak).norm
    rwa [hu₀_zero, map_zero, norm_zero] at h
  have hβφ_lim : Tendsto (fun k ↦ β (φ k)) atTop (𝓝 0) := by
    have hhalf_lim : Tendsto (fun k ↦ β (φ k) / 2) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ div_nonneg (hβ_nn (φ k)) zero_le_two)
        (fun k ↦ hu_lb (φ k)) hLq_lim
    simpa only [zero_mul, div_mul_cancel₀ _ (two_ne_zero' ℝ)] using hhalf_lim.mul_const 2
  rw [Metric.tendsto_atTop] at hβφ_lim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hβφ_lim ε hε
  refine ⟨φ K, fun n hn ↦ ?_⟩
  have h_le : β n ≤ β (φ K) := hβ_anti hn
  have h_abs : β (φ K) < ε := by simpa [Real.dist_eq, abs_of_nonneg (hβ_nn (φ K))] using hK K le_rfl
  rw [Real.dist_eq, sub_zero]
  change |β n| < ε
  rw [abs_of_nonneg (hβ_nn n)]
  exact h_le.trans_lt h_abs

end SpectralTailDecay

section ClosedSurfaceFountain

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IB : ModelWithCorners ℝ E H} [IB.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold IB ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ E (fun x : M ↦ TangentSpace IB x)]
  [IsRiemannianManifold IB M]

/-- **Theorem 13 for the shifted equation $-H_c u + a u = f(\cdot, u)$**:
on a nonempty closed 2D Riemannian surface, if $a \in L^p(\mathcal{S})$ ($p > 1$) and $f$ satisfies
`SatisfiesAssumptionARepaired` and is odd in $z$, then $-H_c u + a u = f(\cdot, u)$ admits a
sequence of weak solutions $(u_n)$ with $\Phi(u_n) \to +\infty$. -/
theorem thm_fountain_PDE_shifted [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {f : M → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f)
    (hodd : ∀ (x : M) (z : ℝ), f x (-z) = -f x z) :
    ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolution op a f (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op a f (u n)) atTop atTop := by
  obtain ⟨sd⟩ := nonempty_spectralDecomposition_of_memLp hdim op hp ha
  have hps : TauCeti.IsPalaisSmale (energyFunctional op a f) :=
    isPalaisSmale_energyFunctional_of_spectralDecomposition sd hp ha hf
  obtain ⟨_, γ, c₁, c₂, _, hγ, hc₁, _, _, hF_low⟩ :=
    exists_superquadratic_lower_bound_primitiveF hf
  let δ : ℝ := sd.posSpectralGap
  have hδ : 0 < δ := sd.posSpectralGap_pos
  let C₂ : ℝ := ‖op.toL2‖
  have hC₂_nn : 0 ≤ C₂ := norm_nonneg _
  let denom_θ : ℝ := 4 * (C₂ ^ 2 + 1)
  have hdenom_θ : 0 < denom_θ := by positivity
  let θ : ℝ := δ / denom_θ
  have hθ_pos : 0 < θ := div_pos hδ hdenom_θ
  obtain ⟨ℓ, hℓ, c_θ, hc_θ, ⟨Cf, _, hgrow_f⟩, hF_ub⟩ :=
    exists_primitiveF_le_quad_add_rpow hf.toAssumptionA hθ_pos
  have hf_cont : Continuous (Function.uncurry f) := (satisfiesAssumptionARepaired_def f ▸ hf).1
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  have hℓ2_pos : 0 < ℓ - 2 := sub_pos.mpr hℓ
  have hℓ_gt1 : 1 < ENNReal.ofReal ℓ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hℓ_pos]; linarith
  let hfact : Fact (1 ≤ ENNReal.ofReal ℓ) := ⟨hℓ_gt1.le⟩
  have hθC₂ : θ * C₂ ^ 2 ≤ δ / 4 := by
    dsimp only [θ, denom_θ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hdenom_θ (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hδ]
  let β : ℕ → ℝ := tailEmbedRatio sd (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top
  have hβ_lim : Tendsto β atTop (𝓝 0) :=
    tendsto_sup_toLq_div_norm_subspaceGT sd (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top
  let b : ℕ → ℝ := fun n ↦ max (β n) ((n + 1 : ℝ)⁻¹)
  have hb_pos : ∀ n, 0 < b n := fun n ↦
    lt_of_lt_of_le (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)) (le_max_right _ _)
  have hb_ge_β : ∀ n, β n ≤ b n := fun n ↦ le_max_left _ _
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hmax := hβ_lim.max hinv
    rwa [max_self] at hmax
  let δ' : ℝ := δ / 4
  have hδ'_pos : 0 < δ' := by positivity
  let r₁ : ℕ → ℝ := fun n ↦ (δ' / (2 * c_θ * b n ^ ℓ)) ^ (1 / (ℓ - 2))
  have hr₁_pos : ∀ n, 0 < r₁ n := fun n ↦
    Real.rpow_pos_of_pos (div_pos hδ'_pos (by positivity [hb_pos n])) _
  have hr₁_pow : ∀ n, (c_θ * b n ^ ℓ) * r₁ n ^ (ℓ - 2) = δ' / 2 := fun n ↦ by
    have hb_rpow_pos : 0 < b n ^ ℓ := Real.rpow_pos_of_pos (hb_pos n) ℓ
    have hden_pos : 0 < 2 * c_θ * b n ^ ℓ := by positivity
    dsimp only [r₁]
    rw [← Real.rpow_mul (div_pos hδ'_pos hden_pos).le, one_div_mul_cancel hℓ2_pos.ne',
      Real.rpow_one]
    field_simp [hc_θ.ne', hb_rpow_pos.ne']
  have hr₁_lim : Tendsto r₁ atTop atTop := by
    have hden_lim : Tendsto (fun n ↦ 2 * c_θ * b n ^ ℓ) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ b n ^ ℓ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hℓ_pos.ne'] using
          (Real.continuous_rpow_const hℓ_pos.le).continuousAt.tendsto.comp hb_lim
      simpa only [mul_zero] using hpow.const_mul (2 * c_θ)
    have hden_gt0 : ∀ᶠ n in atTop, 0 < 2 * c_θ * b n ^ ℓ :=
      Eventually.of_forall fun n ↦ by positivity [hb_pos n]
    have hdiv_lim : Tendsto (fun n ↦ δ' / (2 * c_θ * b n ^ ℓ)) atTop atTop := by
      simpa only [div_eq_mul_inv, Pi.inv_apply] using
        Tendsto.const_mul_atTop hδ'_pos (Tendsto.inv_tendsto_nhdsGT_zero
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim hden_gt0))
    exact (tendsto_rpow_atTop (one_div_pos.mpr hℓ2_pos)).comp hdiv_lim
  have hr₂_exists : ∀ n : ℕ,
      ∃ r₂ > r₁ n, ∀ u ∈ sd.subspaceLE n, ‖u‖ = r₂ → energyFunctional op a f u ≤ 0 :=
    fun n ↦ by
      have _ : FiniteDimensional ℝ (sd.subspaceLE n) := by
        rw [sd.subspaceLE_eq_lowSubspace]; exact sd.finiteDimensional_lowSubspace (n + 1)
      obtain ⟨r₂, hr₁₂, hr₂⟩ := exists_r2_halfBall_upper_bound_of_lower op (sd.subspaceLE n)
        hp ha hf_cont hℓ hgrow_f hγ hc₁ hF_low (r₁ := r₁ n)
      exact ⟨r₂, hr₁₂, fun u hu hunorm ↦ hr₂ u hu hunorm.ge⟩
  choose r₂ hr₁₂ hr₂_bdry using hr₂_exists
  refine thm_bartsch_fountain sd hp ha hf_cont hℓ1_nn hgrow_f hodd hps
    (fun n ↦ ⟨hr₁_pos n, hr₁₂ n⟩) hr₂_bdry fun B_val ↦ ?_
  have hM_lim : Tendsto (fun n ↦ (δ' / 2) * r₁ n ^ 2) atTop atTop := by
    have hsq : Tendsto (fun n ↦ r₁ n ^ (2 : ℕ)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hr₁_lim
    simpa only [Function.comp_def] using hsq.const_mul_atTop (half_pos hδ'_pos)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hM_lim B_val)
  refine ⟨max N₁ sd.numNonpos, fun n hn u hu hunorm ↦ ?_⟩
  have hn_num : sd.numNonpos ≤ n := (le_max_right N₁ sd.numNonpos).trans hn
  have hu_high : u ∈ sd.highSubspace sd.numNonpos := by
    rw [sd.subspaceGT_eq_highSubspace] at hu
    exact sd.highSubspace_antitone (le_trans hn_num (Nat.le_succ n)) hu
  have hlower_u : (δ' / 2) * r₁ n ^ 2 ≤ energyFunctional op a f u := by
    rw [energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hℓ1_nn hgrow_f u,
      quadPotential_def]
    have ha_sq : ∫ x, a x * op.toL2 u x * op.toL2 u x ∂(TauCeti.riemannianVolume IB M) =
        ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume IB M) :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hgap : (δ / 2) * ‖u‖ ^ 2 ≤
        (1 / 2 : ℝ) *
          (‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume IB M)) := by
      linarith [sd.posSpectralGap_mul_norm_sq_le hu_high]
    have hprim_le : ∫ x, primitiveF f x (op.toL2 u x) ∂(TauCeti.riemannianVolume IB M) ≤
        θ * ‖op.toL2 u‖ ^ 2 +
          c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ := by
      have habs_le : ∫ x, primitiveF f x (op.toL2 u x) ∂(TauCeti.riemannianVolume IB M) ≤
          ∫ x, |primitiveF f x (op.toL2 u x)| ∂(TauCeti.riemannianVolume IB M) :=
        integral_mono (integrable_primitiveF_comp op hf_cont hℓ1_nn hgrow_f u)
          (integrable_primitiveF_comp op hf_cont hℓ1_nn hgrow_f u).norm
          fun x ↦ le_abs_self _
      exact habs_le.trans
        (integral_primitiveF_comp_abs_le op hf_cont hℓ1_nn hgrow_f hℓ hF_ub u)
    have hL2_le : θ * ‖op.toL2 u‖ ^ 2 ≤ (δ / 4) * ‖u‖ ^ 2 := by
      have h1 : ‖op.toL2 u‖ ^ 2 ≤ (C₂ * ‖u‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (op.toL2 u), mul_nonneg hC₂_nn (norm_nonneg u)])
          (op.toL2.le_opNorm u)
      calc θ * ‖op.toL2 u‖ ^ 2
          ≤ θ * (C₂ * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left h1 hθ_pos.le
        _ = (θ * C₂ ^ 2) * ‖u‖ ^ 2 := by ring
        _ ≤ (δ / 4) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hθC₂ (sq_nonneg ‖u‖)
    have hLq_le : ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ≤ b n * ‖u‖ :=
      (le_tailEmbedRatio_mul_norm sd (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top n hu).trans
        (mul_le_mul_of_nonneg_right (hb_ge_β n) (norm_nonneg u))
    have hLℓ_le :
        c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ ≤
          (c_θ * b n ^ ℓ) * ‖u‖ ^ ℓ := by
      have h1 : ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ ≤
          (b n * ‖u‖) ^ ℓ :=
        Real.rpow_le_rpow (norm_nonneg _) hLq_le hℓ_pos.le
      calc c_θ * ‖op.toLq (ENNReal.ofReal ℓ) hℓ_gt1 ENNReal.ofReal_ne_top u‖ ^ ℓ
          ≤ c_θ * (b n * ‖u‖) ^ ℓ := mul_le_mul_of_nonneg_left h1 hc_θ.le
        _ = (c_θ * b n ^ ℓ) * ‖u‖ ^ ℓ := by
            rw [Real.mul_rpow (hb_pos n).le (norm_nonneg u), mul_assoc]
    have hpow_split : r₁ n ^ ℓ = r₁ n ^ (2 : ℝ) * r₁ n ^ (ℓ - 2) := by
      rw [← Real.rpow_add (hr₁_pos n), add_sub_cancel]
    have h_eq : δ' * ‖u‖ ^ 2 - (c_θ * b n ^ ℓ) * ‖u‖ ^ ℓ = (δ' / 2) * r₁ n ^ 2 := by
      rw [hunorm, hpow_split, Real.rpow_two]
      calc δ' * r₁ n ^ 2 - (c_θ * b n ^ ℓ) * (r₁ n ^ 2 * r₁ n ^ (ℓ - 2))
          = δ' * r₁ n ^ 2 - ((c_θ * b n ^ ℓ) * r₁ n ^ (ℓ - 2)) * r₁ n ^ 2 := by ring
        _ = δ' * r₁ n ^ 2 - (δ' / 2) * r₁ n ^ 2 := by rw [hr₁_pow n]
        _ = (δ' / 2) * r₁ n ^ 2 := by ring
    dsimp only [δ'] at h_eq ⊢
    linarith
  exact (hN₁ n ((le_max_left N₁ sd.numNonpos).trans hn)).trans hlower_u

/-- **Theorem 13** for $-H u + a u = f(\cdot, u)$ (`main.tex:1095-1131`):
on a nonempty closed 2D Riemannian surface, if $a \in L^p(\mathcal{S})$ ($p > 1$) and $f$ satisfies
`SatisfiesAssumptionARepaired` and is odd in $z$, then $-H u + a u = f(\cdot, u)$ admits a sequence
of weak solutions $(u_n)$ with $\Phi_{a - c}(u_n) \to +\infty$ (see `README.md`, `## Formalization
Notes`, regarding the PDE sign on `main.tex:1098` and the nondegeneracy clause in
`SatisfiesAssumptionARepaired`). -/
theorem thm_fountain_PDE [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {f : M → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f)
    (hodd : ∀ (x : M) (z : ℝ), f x (-z) = -f x z) :
    ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolutionUnshifted op a f (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op (fun x ↦ a x - op.shift) f (u n)) atTop atTop := by
  obtain ⟨u, hsol, hlim⟩ :=
    thm_fountain_PDE_shifted hdim op hp (ha.sub (memLp_const op.shift)) hf hodd
  exact ⟨u, fun n ↦ (isWeakSolutionUnshifted_iff op a f (u n)).mpr (hsol n), hlim⟩

end ClosedSurfaceFountain

section OddPowerMultiplicity

/-- For any non-null even natural number $\ell \ge 2$, the power nonlinearity
$f(x, z) = z |z|^\ell$ satisfies `SatisfiesAssumptionARepaired` and is odd in $z$. -/
theorem satisfiesAssumptionARepaired_odd_power {S : Type*} [TopologicalSpace S]
    {ℓ : ℕ} (hℓ_ne : ℓ ≠ 0) (hℓ_even : Even ℓ) :
    SatisfiesAssumptionARepaired (fun (_ : S) (z : ℝ) ↦ z * |z| ^ ℓ) ∧
      ∀ (_ : S) (z : ℝ), (-z) * |(-z)| ^ ℓ = -(z * |z| ^ ℓ) := by
  rcases hℓ_even with ⟨j, hj⟩
  have hj_pos : 1 ≤ j := by omega
  have hℓ_eq : ℓ = 2 * j := by omega
  have hpow_eq : ∀ z : ℝ, z * |z| ^ ℓ = z ^ (2 * j + 1) := fun z ↦ by
    rw [hℓ_eq, pow_mul, sq_abs, ← pow_mul, pow_succ', mul_comm]
  have hprim_eq : ∀ (x : S) (z : ℝ),
      primitiveF (fun (_ : S) (z : ℝ) ↦ z * |z| ^ ℓ) x z = z ^ (2 * j + 2) / (2 * j + 2 : ℝ) :=
    fun x z ↦ by
      rw [primitiveF_def]
      simp_rw [hpow_eq]
      rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        show 2 * j + 1 + 1 = 2 * j + 2 by ring]
      push_cast; ring
  have hderiv_eq : ∀ (_ : S) (z : ℝ),
      deriv (fun t : ℝ ↦ t * |t| ^ ℓ) z = ((2 * j + 1 : ℕ) : ℝ) * z ^ (2 * j) := fun _ z ↦ by
    have hfun : (fun t : ℝ ↦ t * |t| ^ ℓ) = fun t ↦ t ^ (2 * j + 1) := funext hpow_eq
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ (2 * j + 1))
        (((2 * j + 1 : ℕ) : ℝ) * z ^ (2 * j)) z := by
      simpa using hasDerivAt_pow (2 * j + 1) z
    exact hd.deriv
  refine ⟨?_, fun _ z ↦ by simp [abs_neg, neg_mul]⟩
  rw [satisfiesAssumptionARepaired_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_snd.mul ((continuous_abs.comp continuous_snd).pow ℓ))
  · intro _
    have hfun : (fun t : ℝ ↦ t * |t| ^ ℓ) = fun t ↦ t ^ (2 * j + 1) := funext hpow_eq
    rw [hfun]
    exact differentiable_pow (2 * j + 1)
  · have heq : (fun p : S × ℝ ↦ deriv (fun t : ℝ ↦ t * |t| ^ ℓ) p.2) =
        fun p : S × ℝ ↦ ((2 * j + 1 : ℕ) : ℝ) * p.2 ^ (2 * j) := by
      funext p; exact hderiv_eq p.1 p.2
    rw [heq]
    exact continuous_const.mul (continuous_snd.pow (2 * j))
  · refine ⟨(2 * j + 2 : ℝ), by exact_mod_cast (by omega : 2 < 2 * j + 2),
        (2 * j + 1 : ℝ), by positivity, fun _ z ↦ ?_, fun x z ↦ ?_⟩
    · rw [hpow_eq z, abs_pow]
      have h1 : |z| ^ (2 * j + 1) = |z| ^ (((2 * j + 2 : ℝ) - 1)) := by
        rw [show (2 * j + 2 : ℝ) - 1 = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [h1]
      have hpos_rpow : 0 ≤ |z| ^ ((2 * j + 2 : ℝ) - 1) := Real.rpow_nonneg (abs_nonneg z) _
      have hge1 : 1 ≤ (2 * j + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
      calc |z| ^ ((2 * j + 2 : ℝ) - 1)
          ≤ (2 * j + 1 : ℝ) * |z| ^ ((2 * j + 2 : ℝ) - 1) :=
            le_mul_of_one_le_left hpos_rpow hge1
        _ ≤ (2 * j + 1 : ℝ) * (1 + |z| ^ ((2 * j + 2 : ℝ) - 1)) := by
            nlinarith [show (0 : ℝ) ≤ (2 * j + 1 : ℝ) by positivity]
    · rw [hderiv_eq x z, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ ((2 * j + 1 : ℕ) : ℝ))]
      push_cast
      have h1 : |z| ^ (2 * j) = |z| ^ ((2 * j + 2 : ℝ) - 2) := by
        rw [show (2 * j + 2 : ℝ) - 2 = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [h1]
      nlinarith [show (0 : ℝ) ≤ (2 * j + 1 : ℝ) by positivity]
  · intro ε hε
    let δ : ℝ := min 1 (ε ^ (1 / (2 * j : ℝ)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hε _)
    refine ⟨δ, hδ_pos, fun _ z hz ↦ ?_⟩
    rw [hpow_eq z, abs_pow, pow_succ', mul_comm |z|]
    have hle1 : |z| ≤ ε ^ (1 / (2 * j : ℝ)) := hz.trans (min_le_right _ _)
    have hpow_le : |z| ^ (2 * j) ≤ ε := by
      have h1 : |z| ^ ((2 * j : ℕ) : ℝ) ≤ (ε ^ (1 / (2 * j : ℝ))) ^ ((2 * j : ℕ) : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg z) hle1 (by positivity)
      rw [Real.rpow_natCast] at h1
      refine h1.trans_eq ?_
      rw [← Real.rpow_mul hε.le]
      push_cast
      rw [one_div_mul_cancel (by positivity : (2 * (j : ℝ)) ≠ 0), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hpow_le (abs_nonneg z)
  · intro x z
    rw [hprim_eq x z]
    have hpow_even : 0 ≤ z ^ (2 * j + 2) := by
      rw [show 2 * j + 2 = (j + 1) * 2 by ring, pow_mul]
      exact sq_nonneg (z ^ (j + 1))
    exact div_nonneg hpow_even (by positivity)
  · refine ⟨1, zero_lt_one, ((2 * j + 2 : ℕ) : ℝ),
        by exact_mod_cast (by omega : 2 < 2 * j + 2), ?_, fun x z _ ↦ ?_⟩
    · refine ⟨1 / (2 * j + 2 : ℝ), by positivity, fun x ↦ ?_⟩
      rw [hprim_eq x 1, hprim_eq x (-1), one_pow, show (-1 : ℝ) ^ (2 * j + 2) = 1 by
        rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul, neg_one_sq, one_pow], one_div]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hprim_eq x z, hpow_eq z]
      push_cast
      have hmul : (2 * (j : ℝ) + 2) * (z ^ (2 * j + 2) / (2 * (j : ℝ) + 2)) = z ^ (2 * j + 2) := by
        field_simp [show (2 * (j : ℝ) + 2) ≠ 0 by positivity]
      rw [hmul, pow_succ']

section ClosedSurfaceCorollary14

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IB : ModelWithCorners ℝ E H} [IB.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold IB ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ E (fun x : M ↦ TangentSpace IB x)]
  [IsRiemannianManifold IB M]

/-- **Corollary 14 (`main.tex:1135-1141`), sequence form**: for any non-null even natural number
$\ell$ and any $a \in L^p(\mathcal{S})$ ($p > 1$) on a nonempty closed 2D Riemannian surface,
$-H u + a u = u |u|^\ell$ admits a sequence of weak solutions $(u_n)$ with
$\Phi_{a - c}(u_n) \to +\infty$. -/
theorem cor_power_multiplicity_seq [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {ℓ : ℕ} (hℓ_ne : ℓ ≠ 0) (hℓ_even : Even ℓ) :
    ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolutionUnshifted op a (fun (_ : M) (z : ℝ) ↦ z * |z| ^ ℓ) (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op (fun x ↦ a x - op.shift)
        (fun (_ : M) (z : ℝ) ↦ z * |z| ^ ℓ) (u n)) atTop atTop := by
  obtain ⟨hf_A, hf_odd⟩ := satisfiesAssumptionARepaired_odd_power (S := M) hℓ_ne hℓ_even
  exact thm_fountain_PDE hdim op hp ha hf_A hf_odd

/-- **Corollary 14 (`main.tex:1135-1141`)**: for any non-null even natural number $\ell$ and any
$a \in L^p(\mathcal{S})$ ($p > 1$) on a nonempty closed 2D Riemannian surface, the semilinear
equation $-H u + a u = u |u|^\ell$ has infinitely many weak solutions in $\mathscr{E}$. -/
theorem cor_power_multiplicity [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {ℓ : ℕ} (hℓ_ne : ℓ ≠ 0) (hℓ_even : Even ℓ) :
    Set.Infinite
      {u : op.Energy | IsWeakSolutionUnshifted op a (fun (_ : M) (z : ℝ) ↦ z * |z| ^ ℓ) u} := by
  obtain ⟨u, hsol, hlim⟩ := cor_power_multiplicity_seq hdim op hp ha hℓ_ne hℓ_even
  let f : M → ℝ → ℝ := fun _ z ↦ z * |z| ^ ℓ
  let Φ : op.Energy → ℝ := energyFunctional op (fun x ↦ a x - op.shift) f
  let S_sol : Set op.Energy := {v : op.Energy | IsWeakSolutionUnshifted op a f v}
  have himg_inf : (Φ '' S_sol).Infinite := by
    intro hfin
    obtain ⟨M_bd, hM_bd⟩ := (hfin.bddAbove).exists_ge 0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.tendsto_atTop.mp hlim (M_bd + 1))
    have hmem : Φ (u N) ∈ Φ '' S_sol := ⟨u N, hsol N, rfl⟩
    linarith [hN N le_rfl, hM_bd.2 _ hmem]
  intro hS_fin
  exact himg_inf (hS_fin.image Φ)

end ClosedSurfaceCorollary14

end OddPowerMultiplicity

end FountainMultiplicity

end Papers.arxiv_2202_09628
