module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2211_04919.PathMeasure

/-!
# Spectral Radius and Uniform Growth Rate for IFSm Transfer Operators

Eigenfunction normalization and spectral-radius identification (Theorem 2.5) from Section 2
(`\label{basics}`, lines 411–530) of Jader E.
Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general iterated
function systems with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919).

## Main declarations

- `eigenNormalizedMeasure`, `integral_eigenNormalizedMeasure`,
  `isNormalizedMeasuredIFS_eigenNormalized`, `integral_ifsPathMeasure_eq_eigenNormalized`,
  `ifsTransferOp_pow_one_eq_eigenNormalized`: eigenfunction normalization
  $\mathcal{R}_p = (X, \tau, p)$ and Radon–Nikodym path-measure relation.
- `abs_inv_mul_log_ifsTransferOp_pow_one_sub_le`,
  `tendstoUniformly_inv_mul_log_ifsTransferOp_pow_one`,
  `tendsto_inv_mul_log_ifsTransferOp_pow_one`,
  `gelfandRadius_ifsTransferOp_eq_of_eigenfunction`,
  `mem_spectrum_real_ifsTransferOp_of_eigenfunction`,
  `spectralRadius_real_ifsTransferOp_eq_of_eigenfunction`: uniform convergence
  $\frac{1}{N}\ln(B_q^N(1)(x)) \to \ln \rho$ and identification of the Gelfand and
  Banach-algebra spectral radii of $B_q$ with $\rho$.

## Source correspondence

- `arXiv:2211.04919v1`, Section 2, Theorem 2.5 (`\label{powers-description}`, lines 411–530):
  `eigenNormalizedMeasure`, `isNormalizedMeasuredIFS_eigenNormalized`,
  `integral_ifsPathMeasure_eq_eigenNormalized`,
  `tendstoUniformly_inv_mul_log_ifsTransferOp_pow_one`,
  `gelfandRadius_ifsTransferOp_eq_of_eigenfunction`,
  `spectralRadius_real_ifsTransferOp_eq_of_eigenfunction`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 1. Eigenfunction Normalization and Spectral Radius Identification -/

section EigenNormalizedDef
variable {Θ X : Type*} [TopologicalSpace X] [MeasurableSpace Θ]
/-- Doob-type eigenfunction-normalized fiber measure $dp_x(\theta) = \frac{h(\tau_\theta(x))}{\rho
h(x)} \, dq_x(\theta)$. -/
noncomputable def eigenNormalizedMeasure (τ : Θ → X → X) (q : X → Measure Θ) (ρ : ℝ)
    (h : C(X, ℝ)) (x : X) : Measure Θ :=
  (q x).withDensity (fun θ ↦ ENNReal.ofReal (h (τ θ x) / (ρ * h x)))

theorem eigenNormalizedMeasure_def (τ : Θ → X → X) (q : X → Measure Θ) (ρ : ℝ)
    (h : C(X, ℝ)) (x : X) : eigenNormalizedMeasure τ q ρ h x =
      (q x).withDensity (fun θ ↦ ENNReal.ofReal (h (τ θ x) / (ρ * h x))) := by rfl
end EigenNormalizedDef

section EigenNormalization
variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace Θ] in
/-- Bochner integral against `eigenNormalizedMeasure τ q ρ h x` when $\rho > 0$ and $h > 0$:
$\int_\Theta g(\theta) \, dp_x(\theta) = \int_\Theta \frac{h(\tau_\theta(x))}{\rho h(x)} g(\theta)
\, dq_x(\theta)$. -/
theorem integral_eigenNormalizedMeasure {τ : Θ → X → X} {q : X → Measure Θ}
    (hτ : IsContinuousIFS τ) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ y : X, 0 < h y) (x : X) (g : Θ → ℝ) :
    ∫ θ, g θ ∂eigenNormalizedMeasure τ q ρ h x = ∫ θ, (h (τ θ x) / (ρ * h x)) * g θ ∂q x := by
  have hd_meas : Measurable (fun θ : Θ ↦ ENNReal.ofReal (h (τ θ x) / (ρ * h x))) :=
    ((h.continuous.comp (hτ.continuous_eval x)).div_const (ρ * h x)).measurable.ennreal_ofReal
  have hd_nonneg : ∀ θ : Θ, 0 ≤ h (τ θ x) / (ρ * h x) := fun θ ↦
    div_nonneg (hh_pos (τ θ x)).le (mul_pos hρ (hh_pos x)).le
  rw [eigenNormalizedMeasure_def, integral_withDensity_eq_integral_toReal_smul hd_meas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hd_nonneg θ), smul_eq_mul]

omit [BorelSpace X] in
private lemma continuous_integral_joint_qx {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (Φ : C(Θ × X, ℝ)) : Continuous (fun x : X ↦ ∫ θ, Φ (θ, x) ∂q x) := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous Φ.continuous
  have hsup : 0 < supMass q := hR.supMass_pos
  have hη : 0 < (ε / 2) / supMass q := div_pos (half_pos hε) hsup
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp huc _ hη
  let ψ₀ : C(Θ, ℝ) := ⟨fun θ ↦ Φ (θ, x₀), Φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (hR.continuous_integral_continuousMap ψ₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
  have hx₁ : dist x x₀ < δ₁ := hx.trans_le (min_le_left _ _)
  have hx₂ : dist x x₀ < δ₂ := hx.trans_le (min_le_right _ _)
  have : IsFiniteMeasure (q x) := hR.isFiniteMeasure x
  let ψx : C(Θ, ℝ) := ⟨fun θ ↦ Φ (θ, x), Φ.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hint_x : Integrable (fun θ ↦ Φ (θ, x)) (q x) :=
    (ContinuousMap.equivBoundedOfCompact Θ ℝ ψx).integrable (q x)
  have hint_x₀ : Integrable (fun θ ↦ Φ (θ, x₀)) (q x) :=
    (ContinuousMap.equivBoundedOfCompact Θ ℝ ψ₀).integrable (q x)
  have hterm1 : ‖(∫ θ, Φ (θ, x) ∂q x) - ∫ θ, Φ (θ, x₀) ∂q x‖ ≤ ε / 2 := by
    rw [← integral_sub hint_x hint_x₀]
    calc
      ‖∫ θ, (Φ (θ, x) - Φ (θ, x₀)) ∂q x‖
        ≤ ∫ θ, ‖Φ (θ, x) - Φ (θ, x₀)‖ ∂q x := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((ε / 2) / supMass q) ∂q x :=
          integral_mono (hint_x.sub hint_x₀).norm (integrable_const _) fun θ ↦ by
            have hd : dist (θ, x) (θ, x₀) < δ₁ := by simpa [Prod.dist_eq] using hx₁
            rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hδ₁ hd).le
      _ = (q x).real Set.univ * ((ε / 2) / supMass q) := by rw [integral_const, smul_eq_mul]
      _ ≤ supMass q * ((ε / 2) / supMass q) :=
          mul_le_mul_of_nonneg_right (hR.mass_le_supMass x) hη.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hsup.ne'
  have hterm2 : ‖(∫ θ, Φ (θ, x₀) ∂q x) - ∫ θ, Φ (θ, x₀) ∂q x₀‖ < ε / 2 := by
    simpa [Real.dist_eq, ψ₀] using hδ₂ hx₂
  rw [Real.dist_eq, ← Real.norm_eq_abs]; exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt hterm1 hterm2).trans_eq (add_halves ε))

/-- If $(\tau, q)$ is an IFSm and $h \in C(X, \mathbb{R})$ is a strictly positive eigenfunction of
$B_q$ with positive eigenvalue $\rho > 0$ ($B_q h = \rho h$), then the eigenfunction-normalized
family $p_x = \frac{h(\tau_\theta(x))}{\rho h(x)} q_x$ forms a normalized IFSm. -/
theorem isNormalizedMeasuredIFS_eigenNormalized {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) :
    IsNormalizedMeasuredIFS τ (eigenNormalizedMeasure τ q ρ h) := by
  have : Nonempty X := hR.nonempty
  refine isNormalizedMeasuredIFS_of_continuous_integral hR.isContinuousIFS (fun x ↦ ?_) (fun g ↦ ?_)
  · constructor; have : IsFiniteMeasure (q x) := hR.isFiniteMeasure x
    have hd_cont : Continuous (fun θ : Θ ↦ h (τ θ x) / (ρ * h x)) :=
      (h.continuous.comp (hR.isContinuousIFS.continuous_eval x)).div_const (ρ * h x)
    have hd_nonneg : ∀ θ : Θ, 0 ≤ h (τ θ x) / (ρ * h x) := fun θ ↦
      div_nonneg (hh_pos (τ θ x)).le (mul_pos hρ (hh_pos x)).le
    have hd_int : Integrable (fun θ : Θ ↦ h (τ θ x) / (ρ * h x)) (q x) :=
      (ContinuousMap.equivBoundedOfCompact Θ ℝ ⟨_, hd_cont⟩).integrable (q x)
    have heig_x : ∫ θ, h (τ θ x) ∂q x = ρ * h x := by
      simpa [ifsTransferOp_apply, ContinuousMap.smul_apply, smul_eq_mul] using
        congrArg (fun f : C(X, ℝ) ↦ f x) hh_eig
    rw [eigenNormalizedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall hd_nonneg)]
    have hint_one : ∫ θ, h (τ θ x) / (ρ * h x) ∂q x = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, heig_x, mul_inv_cancel₀ (mul_pos hρ (hh_pos x)).ne']
    rw [hint_one, ENNReal.ofReal_one]
  · have h_eq : (fun x : X ↦ ∫ θ, g θ ∂eigenNormalizedMeasure τ q ρ h x) =
        fun x : X ↦ (ρ * h x)⁻¹ * ∫ θ, (h (τ θ x) * g θ) ∂q x := by
      ext x
      rw [integral_eigenNormalizedMeasure hR.isContinuousIFS hρ hh_pos x g, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by dsimp only; ring)
    rw [h_eq]
    refine ((continuous_const.mul h.continuous).inv₀ fun x ↦ (mul_pos hρ (hh_pos x)).ne').mul ?_
    exact continuous_integral_joint_qx hR ⟨fun p ↦ h (τ p.1 p.2) * g p.1,
      (h.continuous.comp hR.isContinuousIFS.continuous_uncurry).mul
        (g.continuous.comp continuous_fst)⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_pos_ratio_bounds_of_pos [Nonempty X] {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ x y : X, a ≤ h x / h y ∧ h x / h y ≤ b := by
  obtain ⟨x_min, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuous.continuousOn
  obtain ⟨x_max, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuous.continuousOn
  refine ⟨min (1 / 2) (h x_min / h x_max), max 2 (h x_max / h x_min),
    lt_min (by norm_num) (div_pos (hh_pos x_min) (hh_pos x_max)),
    (min_le_left _ _).trans_lt (by norm_num),
    (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _), fun x y ↦ ⟨?_, ?_⟩⟩
  · exact (min_le_right _ _).trans
      (div_le_div₀ (hh_pos x).le (hmin (Set.mem_univ x)) (hh_pos y) (hmax (Set.mem_univ y)))
  · exact (div_le_div₀ (hh_pos x_max).le (hmax (Set.mem_univ x)) (hh_pos x_min)
      (hmin (Set.mem_univ y))).trans (le_max_right _ _)

/-- Telescoping $N$-step path-measure expectation formula relating $P_x^q$ and the
eigenfunction-normalized path measure $P_x^p$: for every bounded Borel measurable observable $F :
\Theta^N \to \mathbb{R}$, $\int_{\Theta^N} F(\omega) \, dP_x^q(\omega) = \rho^N \int_{\Theta^N}
\frac{h(x)}{h(\mathrm{ifsOrbit}\,\tau\,x\,\omega)} F(\omega) \, dP_x^p(\omega)$. -/
theorem integral_ifsPathMeasure_eq_eigenNormalized {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h)
    (N : ℕ) (x : X) {F : (Fin N → Θ) → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bdd : ∀ ω, ‖F ω‖ ≤ C) :
    ∫ ω, F ω ∂ifsPathMeasure hR N x = ρ ^ N * ∫ ω, (h x / h (ifsOrbit τ x ω)) * F ω
        ∂ifsPathMeasure (isNormalizedMeasuredIFS_eigenNormalized hR hρ hh_pos hh_eig).isMeasuredIFS
          N x := by
  have : Nonempty X := hR.nonempty
  obtain ⟨a, b, ha_pos, -, -, hab⟩ := exists_pos_ratio_bounds_of_pos hh_pos
  let hRp := (isNormalizedMeasuredIFS_eigenNormalized hR hρ hh_pos hh_eig).isMeasuredIFS
  induction N generalizing x with
  | zero => rw [integral_ifsPathMeasure_zero, integral_ifsPathMeasure_zero]; simp [(hh_pos x).ne']
  | succ N ih =>
    have hF_int := integrable_ifsPathMeasure_of_bounded hR (N + 1) x hF_meas hF_bdd
    have horb_cont : Continuous (fun ω : Fin (N + 1) → Θ ↦ h (ifsOrbit τ x ω)) :=
      h.continuous.comp ((hR.isContinuousIFS.continuous_ifsOrbit (N + 1)).comp
        (continuous_const.prodMk continuous_id))
    have hG_int : Integrable (fun ω : Fin (N + 1) → Θ ↦ (h x / h (ifsOrbit τ x ω)) * F ω)
        (ifsPathMeasure hRp (N + 1) x) :=
      integrable_ifsPathMeasure_of_bounded hRp (N + 1) x
        ((measurable_const.div horb_cont.measurable).mul hF_meas) (C := b * max C 0) fun ω ↦ by
          rw [norm_mul, Real.norm_of_nonneg (ha_pos.le.trans (hab x _).1)]
          exact mul_le_mul (hab x _).2 ((hF_bdd ω).trans (le_max_left C 0)) (norm_nonneg _)
            (ha_pos.le.trans ((hab x x).1.trans (hab x x).2))
    rw [integral_ifsPathMeasure_succ hR N x hF_int, integral_ifsPathMeasure_succ hRp N x hG_int,
      integral_eigenNormalizedMeasure hR.isContinuousIFS hρ hh_pos x]
    have hstep : ∀ θ₀ : Θ,
        ∫ ω', F (Fin.cons θ₀ ω') ∂ifsPathMeasure hR N (τ θ₀ x) =
          ρ ^ (N + 1) * ((h (τ θ₀ x) / (ρ * h x)) *
            ∫ ω', (h x / h (ifsOrbit τ x (Fin.cons θ₀ ω'))) * F (Fin.cons θ₀ ω')
              ∂ifsPathMeasure hRp N (τ θ₀ x)) := by
      intro θ₀
      have hcons_meas : Measurable (fun ω' : Fin N → Θ ↦ F (Fin.cons θ₀ ω')) :=
        hF_meas.comp (measurable_pi_iff.mpr fun i ↦
          Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
      rw [ih (τ θ₀ x) hcons_meas (fun ω' ↦ hF_bdd (Fin.cons θ₀ ω'))]
      have hinner :
          ∫ ω', (h (τ θ₀ x) / h (ifsOrbit τ (τ θ₀ x) ω')) * F (Fin.cons θ₀ ω')
              ∂ifsPathMeasure hRp N (τ θ₀ x) =
            (h (τ θ₀ x) / h x) *
              ∫ ω', (h x / h (ifsOrbit τ x (Fin.cons θ₀ ω'))) * F (Fin.cons θ₀ ω')
                ∂ifsPathMeasure hRp N (τ θ₀ x) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
        dsimp only; rw [ifsOrbit_cons]; field_simp [(hh_pos x).ne', (hh_pos (τ θ₀ x)).ne']
      rw [hinner, pow_succ]; field_simp [hρ.ne', (hh_pos x).ne', (hh_pos (τ θ₀ x)).ne']
    simp_rw [hstep]; rw [integral_const_mul]

/-- Specialization of `integral_ifsPathMeasure_eq_eigenNormalized` to $F = 1$: $(B_q^N 1)(x) =
\rho^N \int_{\Theta^N} \frac{h(x)}{h(\mathrm{ifsOrbit}\,\tau\,x\,\omega)} \, dP_x^p(\omega)$. -/
theorem ifsTransferOp_pow_one_eq_eigenNormalized {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) (N : ℕ) (x : X) :
    ((ifsTransferOp hR ^ N) 1) x = ρ ^ N * ∫ ω, h x / h (ifsOrbit τ x ω)
        ∂ifsPathMeasure (isNormalizedMeasuredIFS_eigenNormalized hR hρ hh_pos hh_eig).isMeasuredIFS
          N x := by
  rw [ifsTransferOp_pow_one_eq_integral_ifsPathMeasure,
    integral_ifsPathMeasure_eq_eigenNormalized hR hρ hh_pos hh_eig N x measurable_const
      (C := 1) (fun _ ↦ by simp)]
  simp

/-- Quantitative uniform bound on $\left|\frac{1}{N}\ln(B_q^N(1)(x)) - \ln \rho\right|$ in terms of
uniform positive bounds $a \le h(x)/h(y) \le b$ on the positive eigenfunction $h$. -/
theorem abs_inv_mul_log_ifsTransferOp_pow_one_sub_le {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h)
    {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (hab : ∀ x y : X, a ≤ h x / h y ∧ h x / h y ≤ b)
    {N : ℕ} (hN : 1 ≤ N) (x : X) :
    |(N : ℝ)⁻¹ * Real.log (((ifsTransferOp hR ^ N) 1) x) - Real.log ρ| ≤
      (Real.log b - Real.log a) / (N : ℝ) := by
  let hNp := isNormalizedMeasuredIFS_eigenNormalized hR hρ hh_pos hh_eig
  let μN : Measure (Fin N → Θ) := ifsPathMeasure hNp.isMeasuredIFS N x
  have : IsProbabilityMeasure μN := hNp.isProbabilityMeasure_ifsPathMeasure N x
  have horb_cont : Continuous (fun ω : Fin N → Θ ↦ h x / h (ifsOrbit τ x ω)) :=
    continuous_const.div (h.continuous.comp ((hR.isContinuousIFS.continuous_ifsOrbit N).comp
      (continuous_const.prodMk continuous_id))) (fun ω ↦ (hh_pos _).ne')
  have hint := integrable_ifsPathMeasure_of_bounded hNp.isMeasuredIFS N x horb_cont.measurable
    (C := b) (fun ω ↦ (Real.norm_of_nonneg (ha.le.trans (hab x _).1)).trans_le (hab x _).2)
  have hlow : a ≤ ∫ ω, h x / h (ifsOrbit τ x ω) ∂μN := by
    simpa using integral_mono (integrable_const a) hint fun ω ↦ (hab x _).1
  have hupp : ∫ ω, h x / h (ifsOrbit τ x ω) ∂μN ≤ b := by
    simpa using integral_mono hint (integrable_const b) fun ω ↦ (hab x _).2
  have hint_pos : 0 < ∫ ω, h x / h (ifsOrbit τ x ω) ∂μN := ha.trans_le hlow
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  have hlog_a_le_zero : Real.log a ≤ 0 :=
    Real.log_nonpos ha.le (by simpa [div_self (hh_pos x).ne'] using (hab x x).1)
  have hzero_le_log_b : 0 ≤ Real.log b :=
    Real.log_nonneg (by simpa [div_self (hh_pos x).ne'] using (hab x x).2)
  rw [ifsTransferOp_pow_one_eq_eigenNormalized hR hρ hh_pos hh_eig N x]
  change |(N : ℝ)⁻¹ * Real.log (ρ ^ N * ∫ ω, h x / h (ifsOrbit τ x ω) ∂μN) - Real.log ρ| ≤
    (Real.log b - Real.log a) / (N : ℝ)
  rw [Real.log_mul (pow_pos hρ N).ne' hint_pos.ne', Real.log_pow, mul_add,
    inv_mul_cancel_left₀ hN_pos.ne', add_sub_cancel_left, abs_mul,
    abs_of_pos (inv_pos.mpr hN_pos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (inv_nonneg.mpr hN_pos.le)
  · linarith [Real.log_le_log ha hlow]
  · linarith [Real.log_le_log hint_pos hupp]

/-- Uniform convergence $\frac{1}{N}\ln(B_q^N(1)(x)) \to \ln \rho$ on $X$ when $B_q$ admits a
strictly positive continuous eigenfunction $h$ with positive eigenvalue $\rho > 0$. -/
theorem tendstoUniformly_inv_mul_log_ifsTransferOp_pow_one {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) :
    TendstoUniformly (fun (N : ℕ) (x : X) ↦ (N : ℝ)⁻¹ * Real.log (((ifsTransferOp hR ^ N) 1) x))
      (fun _ : X ↦ Real.log ρ) atTop := by
  have : Nonempty X := hR.nonempty
  obtain ⟨a, b, ha_pos, -, hb_gt, hab⟩ := exists_pos_ratio_bounds_of_pos hh_pos
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ (Real.log b - Real.log a) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hN_lt hN1 x
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_inv_mul_log_ifsTransferOp_pow_one_sub_le hR hρ hh_pos hh_eig ha_pos
    (zero_lt_one.trans hb_gt) hab hN1 x).trans_lt hN_lt

/-- Pointwise convergence $\lim_{N \to \infty} \frac{1}{N}\ln(B_q^N(1)(x)) = \ln \rho$ for every $x
\in X$ when $B_q(h) = \rho h$ with $\rho > 0$ and $h > 0$. -/
theorem tendsto_inv_mul_log_ifsTransferOp_pow_one {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) (x : X) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (((ifsTransferOp hR ^ N) 1) x))
      atTop (𝓝 (Real.log ρ)) :=
  (tendstoUniformly_inv_mul_log_ifsTransferOp_pow_one hR hρ hh_pos hh_eig).tendsto_at x

/-- If $B_q$ admits a strictly positive continuous eigenfunction $h$ with positive eigenvalue $\rho
> 0$, then the Gelfand radius $\lim_{N \to \infty} \|B_q^N\|^{1/N}$ of $B_q$ equals $\rho$. -/
theorem gelfandRadius_ifsTransferOp_eq_of_eigenfunction {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) :
    gelfandRadius (ifsTransferOp hR) = ρ := by
  have : Nonempty X := hR.nonempty
  obtain ⟨a, b, ha_pos, _, hb_gt, hab⟩ := exists_pos_ratio_bounds_of_pos hh_pos
  have hlog_norm : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log ‖ifsTransferOp hR ^ N‖)
      atTop (𝓝 (Real.log ρ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ (Real.log b - Real.log a) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with N hN_lt hN1
    rw [norm_ifsTransferOp_pow hR N]
    let fN : C(X, ℝ) := (ifsTransferOp hR ^ N) 1
    obtain ⟨x_max, -, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty fN.continuous.continuousOn
    have hfN_pos : ∀ x : X, 0 < fN x := ifsTransferOp_pow_pos hR N (f := 1) (fun _ ↦ zero_lt_one)
    have hnorm_eq : ‖fN‖ = fN x_max := le_antisymm
      ((ContinuousMap.norm_le _ (hfN_pos x_max).le).mpr fun x ↦
        (Real.norm_of_nonneg (hfN_pos x).le).trans_le (hmax (Set.mem_univ x)))
      ((Real.norm_of_nonneg (hfN_pos x_max).le).symm.trans_le (fN.norm_coe_le_norm x_max))
    rw [hnorm_eq, Real.dist_eq]
    exact (abs_inv_mul_log_ifsTransferOp_pow_one_sub_le hR hρ hh_pos hh_eig ha_pos
      (zero_lt_one.trans hb_gt) hab hN1 x_max).trans_lt hN_lt
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ)⁻¹ * Real.log ‖ifsTransferOp hR ^ N‖))
      atTop (𝓝 ρ) := by
    rw [← Real.exp_log hρ]; exact (Real.continuous_exp.tendsto (Real.log ρ)).comp hlog_norm
  refine tendsto_nhds_unique (tendsto_gelfandRadius (ifsTransferOp hR)) (hexp.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N _hN1
  rw [norm_ifsTransferOp_pow hR N]
  obtain ⟨x₀⟩ := hR.nonempty
  have hfN_pos : 0 < ((ifsTransferOp hR ^ N) 1) x₀ :=
    ifsTransferOp_pow_pos hR N (f := 1) (fun _ ↦ zero_lt_one) x₀
  have hnorm_pos : 0 < ‖(ifsTransferOp hR ^ N) 1‖ :=
    hfN_pos.trans_le ((Real.le_norm_self _).trans (((ifsTransferOp hR ^ N) 1).norm_coe_le_norm x₀))
  rw [Real.rpow_def_of_pos hnorm_pos, mul_comm]

omit [BorelSpace X] in
/-- Any eigenvalue $\rho$ of $B_q$ with a strictly positive continuous eigenfunction $h$ belongs to
the real Banach-algebra spectrum `spectrum ℝ (ifsTransferOp hR)`. -/
theorem mem_spectrum_real_ifsTransferOp_of_eigenfunction {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) :
    ρ ∈ spectrum ℝ (ifsTransferOp hR) := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  obtain ⟨x₀⟩ := hR.nonempty
  have hh_ne : h ≠ 0 := fun h0 ↦ (hh_pos x₀).ne' (by simp [h0])
  have happ : (algebraMap ℝ (C(X, ℝ) →L[ℝ] C(X, ℝ)) ρ - ifsTransferOp hR) h = 0 := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hh_eig, sub_self]
  refine hh_ne ?_
  calc
    h = (((u⁻¹ : (C(X, ℝ) →L[ℝ] C(X, ℝ))ˣ) : C(X, ℝ) →L[ℝ] C(X, ℝ)) *
          (u : C(X, ℝ) →L[ℝ] C(X, ℝ))) h := by rw [Units.inv_mul, one_apply_eq_self]
    _ = ((u⁻¹ : (C(X, ℝ) →L[ℝ] C(X, ℝ))ˣ) : C(X, ℝ) →L[ℝ] C(X, ℝ))
          ((u : C(X, ℝ) →L[ℝ] C(X, ℝ)) h) := by rw [mul_apply_eq_comp]
    _ = ((u⁻¹ : (C(X, ℝ) →L[ℝ] C(X, ℝ))ˣ) : C(X, ℝ) →L[ℝ] C(X, ℝ)) 0 := by rw [hu, happ]
    _ = 0 := map_zero _

/-- If $B_q$ admits a strictly positive continuous eigenfunction $h$ with positive eigenvalue $\rho
> 0$, then the Banach-algebra spectral radius `spectralRadius ℝ (ifsTransferOp hR)` equals
`ENNReal.ofReal ρ`. -/
theorem spectralRadius_real_ifsTransferOp_eq_of_eigenfunction {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)}
    (hh_pos : ∀ x : X, 0 < h x) (hh_eig : ifsTransferOp hR h = ρ • h) :
    spectralRadius ℝ (ifsTransferOp hR) = ENNReal.ofReal ρ := by
  refine le_antisymm ?_ ?_
  · have hle := spectrum.spectralRadius_le_liminf_pow_nnNorm_pow_one_div ℝ (ifsTransferOp hR)
    have htend : Tendsto (fun n : ℕ ↦ (‖ifsTransferOp hR ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ)))
        atTop (𝓝 (ENNReal.ofReal ρ)) := by
      have hg := gelfandRadius_ifsTransferOp_eq_of_eigenfunction hR hρ hh_pos hh_eig ▸
        tendsto_gelfandRadius (ifsTransferOp hR)
      refine ((ENNReal.continuous_ofReal.tendsto ρ).comp hg).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      simp only [Function.comp_apply, one_div]
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (inv_nonneg.mpr hn_pos.le),
        ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    exact hle.trans htend.liminf_eq.le
  · rw [spectralRadius_eq_of_unital]
    have hmem := mem_spectrum_real_ifsTransferOp_of_eigenfunction hR hh_pos hh_eig
    have hρ_eq : ENNReal.ofReal ρ = (‖ρ‖₊ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hρ.le]
      congr 1; ext; simp [Real.norm_of_nonneg hρ.le]
    exact hρ_eq.trans_le (le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) ρ hmem)
end EigenNormalization

end Papers.arxiv_2211_04919
