module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.HessianInvariants
public import Papers.arxiv_2210_17413.QuadraticPhase1D
public import Papers.arxiv_2210_17413.SphereChart

/-!
# Critical Points, Hessian Determinants, and Signatures of the Timelike Phase

Formalizes the critical-point classification and second-derivative invariants of the timelike
stationary phase function
$$
\Phi(\xi, \sigma; \theta, w) = \langle \theta, \xi \rangle -
  \langle w, \sigma \rangle \sqrt{\|\xi\|^2 + m^2}
$$
in the orthogonal sphere graph coordinates $\sigma_u(\gamma)$, used in Sections 5 and 6 of
M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
(`arXiv:2210.17413`).

## Main declarations

- `shellPhase`, `chartPhase`, `pvChartPhase`, `chartPhaseLp`, `pvChartPhaseLp`: phase functions on
  $\mathbb{R}^d \times S^{n-1}$, on $\mathbb{R}^d \times (\mathbb{R} u)^\perp$, and on
  $(\mathbb{R}^d \times (\mathbb{R} u)^\perp) \times \mathbb{R}$.
- `critXiPlus`, `critXiMinus`: the critical momenta
  $\xi_\pm = \mp \frac{m}{\sqrt{1 - \|\theta\|^2}} \theta$.
- `chartPhase_crit_plus`, `chartPhase_crit_minus`, `deriv_pvChartPhase_snd_plus`,
  `deriv_pvChartPhase_snd_minus`: critical phase values $\mp m\sqrt{1 - \|\theta\|^2}$ and
  transversal signs $\pm 1$.
- `fderiv_chartPhase_eq_zero_iff_plus`, `fderiv_chartPhase_eq_zero_iff_minus`,
  `fderiv_chartPhase_ne_zero_of_ne_pm`, `norm_fderiv_chartPhase_fst_pos_of_large`,
  `fderiv_pvChartPhase_ne_zero`: isolation of critical points, large-momentum gradient lower
  bounds, and non-vanishing gradients away from $\pm w$.
- `hessian_chartPhase_plus`, `hessian_chartPhase_minus`: invertibility,
  $|\det \partial^2_{\xi,\gamma}\Phi| = \frac{(1 - \|\theta\|^2)^{(d-n+3)/2}}{m^{d-n+1}}$, and
  $\mathrm{sgn}(\partial^2_{\xi,\gamma}\Phi) = \mp(d - n + 1)$.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 726–758, 799–884, and
  917–932.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

section PhaseDefinitionsAndCriticalPoints

/-- Mass-shell phase $\Phi(\xi, \sigma; \theta, w) = \langle \theta, \xi \rangle -
\langle w, \sigma \rangle \sqrt{\|\xi\|^2 + m^2}$. -/
noncomputable def shellPhase {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) : ℝ :=
  ⟪θ, ξ⟫_ℝ - ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)

lemma shellPhase_def {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) (σ : sphere (0 : TimeVec n) 1) :
    shellPhase m θ w ξ σ =
      ⟪θ, ξ⟫_ℝ - ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := rfl

/-- Chart phase $\Phi(\xi, \sigma_u(\gamma); \theta, w)$ on
$\mathbb{R}^d \times (\mathbb{R} u)^\perp$. -/
noncomputable def chartPhase {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (q : SpaceVec d × SphereTangent n u) : ℝ :=
  ⟪θ, q.1⟫_ℝ - ⟪(w : TimeVec n), sphereGraph u q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)

lemma chartPhase_def {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (q : SpaceVec d × SphereTangent n u) :
    chartPhase m θ w u q =
      ⟪θ, q.1⟫_ℝ - ⟪(w : TimeVec n), sphereGraph u q.2⟫_ℝ * Real.sqrt (‖q.1‖ ^ 2 + m ^ 2) := rfl

/-- `WithLp 2` version of `chartPhase` for Hilbert-space stationary phase and Hessian
invariants. -/
noncomputable def chartPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (p : WithLp 2 (SpaceVec d × SphereTangent n u)) : ℝ :=
  chartPhase m θ w u p.ofLp

lemma chartPhaseLp_def {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (p : WithLp 2 (SpaceVec d × SphereTangent n u)) :
    chartPhaseLp m θ w u p = chartPhase m θ w u p.ofLp := rfl

/-- Three-variable principal-value chart phase with radial offset $y = 1 - \rho$. -/
noncomputable def pvChartPhase {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (p : (SpaceVec d × SphereTangent n u) × ℝ) : ℝ :=
  ⟪θ, p.1.1⟫_ℝ -
    ⟪(w : TimeVec n), sphereGraph u p.1.2⟫_ℝ * (1 - p.2) * Real.sqrt (‖p.1.1‖ ^ 2 + m ^ 2)

lemma pvChartPhase_def {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (p : (SpaceVec d × SphereTangent n u) × ℝ) :
    pvChartPhase m θ w u p =
      ⟪θ, p.1.1⟫_ℝ -
        ⟪(w : TimeVec n), sphereGraph u p.1.2⟫_ℝ * (1 - p.2) *
          Real.sqrt (‖p.1.1‖ ^ 2 + m ^ 2) := rfl

/-- `WithLp 2` version of `pvChartPhase`. -/
noncomputable def pvChartPhaseLp {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1)
    (p : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) : ℝ :=
  pvChartPhase m θ w u (p.1.ofLp, p.2)

lemma pvChartPhaseLp_def {d n : ℕ} (m : ℝ) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1)
    (p : WithLp 2 (SpaceVec d × SphereTangent n u) × ℝ) :
    pvChartPhaseLp m θ w u p = pvChartPhase m θ w u (p.1.ofLp, p.2) := rfl

/-- Forward-branch critical momentum $\xi_+ = -\frac{m}{\sqrt{1 - \|\theta\|^2}} \theta$
(associated with $\sigma = -w$ and phase $+m\sqrt{1 - \|\theta\|^2}$). -/
noncomputable def critXiPlus {d : ℕ} (m : ℝ) (θ : SpaceVec d) : SpaceVec d :=
  (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ

lemma critXiPlus_def {d : ℕ} (m : ℝ) (θ : SpaceVec d) :
    critXiPlus m θ = (-m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := rfl

/-- Backward-branch critical momentum $\xi_- = \frac{m}{\sqrt{1 - \|\theta\|^2}} \theta$
(associated with $\sigma = +w$ and phase $-m\sqrt{1 - \|\theta\|^2}$). -/
noncomputable def critXiMinus {d : ℕ} (m : ℝ) (θ : SpaceVec d) : SpaceVec d :=
  (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ

lemma critXiMinus_def {d : ℕ} (m : ℝ) (θ : SpaceVec d) :
    critXiMinus m θ = (m / Real.sqrt (1 - ‖θ‖ ^ 2)) • θ := rfl

lemma critXiMinus_norm_sq {d : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    ‖critXiMinus m θ‖ ^ 2 = m ^ 2 * ‖θ‖ ^ 2 / (1 - ‖θ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  dsimp only [critXiMinus]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, Real.sq_sqrt h1.le]
  ring

lemma critXiPlus_norm_sq {d : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    ‖critXiPlus m θ‖ ^ 2 = m ^ 2 * ‖θ‖ ^ 2 / (1 - ‖θ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  dsimp only [critXiPlus]
  rw [norm_smul, Real.norm_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (Real.sqrt_nonneg _)),
    mul_pow, neg_sq, div_pow, Real.sq_sqrt h1.le]
  ring

lemma sqrt_critXiMinus_sq_add_m_sq {d : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    Real.sqrt (‖critXiMinus m θ‖ ^ 2 + m ^ 2) = m / Real.sqrt (1 - ‖θ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  rw [critXiMinus_norm_sq hm hθ]
  have heq : m ^ 2 * ‖θ‖ ^ 2 / (1 - ‖θ‖ ^ 2) + m ^ 2 =
      (m / Real.sqrt (1 - ‖θ‖ ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1.le]
    field_simp [h1.ne']
    ring
  rw [heq, Real.sqrt_sq (by positivity)]

lemma sqrt_critXiPlus_sq_add_m_sq {d : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    Real.sqrt (‖critXiPlus m θ‖ ^ 2 + m ^ 2) = m / Real.sqrt (1 - ‖θ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  rw [critXiPlus_norm_sq hm hθ]
  have heq : m ^ 2 * ‖θ‖ ^ 2 / (1 - ‖θ‖ ^ 2) + m ^ 2 =
      (m / Real.sqrt (1 - ‖θ‖ ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1.le]
    field_simp [h1.ne']
    ring
  rw [heq, Real.sqrt_sq (by positivity)]

lemma chartPhase_crit_plus {d n : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) :
    chartPhase m θ w w (critXiMinus m θ, 0) = -m * Real.sqrt (1 - ‖θ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hsq_ne : Real.sqrt (1 - ‖θ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  dsimp only [chartPhase]
  rw [inner_sphereGraph_self]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sqrt_one, one_mul, sqrt_critXiMinus_sq_add_m_sq hm hθ]
  dsimp only [critXiMinus]
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hsq : Real.sqrt (1 - ‖θ‖ ^ 2) ^ 2 = 1 - ‖θ‖ ^ 2 := Real.sq_sqrt h1.le
  field_simp [hsq_ne]
  nlinarith

lemma chartPhase_crit_minus {d n : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) :
    chartPhase m θ w (-w) (critXiPlus m θ, 0) = m * Real.sqrt (1 - ‖θ‖ ^ 2) := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hsq_ne : Real.sqrt (1 - ‖θ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  dsimp only [chartPhase]
  have hinner : ⟪(w : TimeVec n), sphereGraph (-w) 0⟫_ℝ = -1 := by
    rw [sphereGraph_def]
    simp [inner_neg_right, norm_eq_of_mem_sphere]
  rw [hinner, sqrt_critXiPlus_sq_add_m_sq hm hθ]
  dsimp only [critXiPlus]
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hsq : Real.sqrt (1 - ‖θ‖ ^ 2) ^ 2 = 1 - ‖θ‖ ^ 2 := Real.sq_sqrt h1.le
  field_simp [hsq_ne]
  nlinarith

lemma deriv_pvChartPhase_snd_plus {d n : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) :
    deriv (fun y : ℝ ↦ pvChartPhase m θ w w ((critXiMinus m θ, 0), y)) 0 =
      m / Real.sqrt (1 - ‖θ‖ ^ 2) ∧
    realSignInt (deriv (fun y : ℝ ↦ pvChartPhase m θ w w ((critXiMinus m θ, 0), y)) 0) = 1 := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hinner : ⟪(w : TimeVec n), sphereGraph w 0⟫_ℝ = 1 := by
    rw [inner_sphereGraph_self]; simp
  have heq : (fun y : ℝ ↦ pvChartPhase m θ w w ((critXiMinus m θ, 0), y)) =
      fun y : ℝ ↦ ⟪θ, critXiMinus m θ⟫_ℝ - (1 - y) * (m / Real.sqrt (1 - ‖θ‖ ^ 2)) := by
    ext y
    dsimp only [pvChartPhase]
    rw [hinner, sqrt_critXiMinus_sq_add_m_sq hm hθ, one_mul]
  have hder : HasDerivAt (fun y : ℝ ↦ pvChartPhase m θ w w ((critXiMinus m θ, 0), y))
      (m / Real.sqrt (1 - ‖θ‖ ^ 2)) 0 := by
    rw [heq]
    simpa using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).mul_const
      (m / Real.sqrt (1 - ‖θ‖ ^ 2))).const_sub ⟪θ, critXiMinus m θ⟫_ℝ
  refine ⟨hder.deriv, ?_⟩
  rw [hder.deriv]
  have hpos : 0 < m / Real.sqrt (1 - ‖θ‖ ^ 2) := by positivity
  simp [realSignInt_def, hpos]

lemma deriv_pvChartPhase_snd_minus {d n : ℕ} {m : ℝ} (hm : 0 < m) {θ : SpaceVec d} (hθ : ‖θ‖ < 1)
    (w : sphere (0 : TimeVec n) 1) :
    deriv (fun y : ℝ ↦ pvChartPhase m θ w (-w) ((critXiPlus m θ, 0), y)) 0 =
      -(m / Real.sqrt (1 - ‖θ‖ ^ 2)) ∧
    realSignInt (deriv (fun y : ℝ ↦ pvChartPhase m θ w (-w) ((critXiPlus m θ, 0), y)) 0) = -1 := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hinner : ⟪(w : TimeVec n), sphereGraph (-w) 0⟫_ℝ = -1 := by
    rw [sphereGraph_def]
    simp [inner_neg_right, norm_eq_of_mem_sphere]
  have heq : (fun y : ℝ ↦ pvChartPhase m θ w (-w) ((critXiPlus m θ, 0), y)) =
      fun y : ℝ ↦ ⟪θ, critXiPlus m θ⟫_ℝ - (-1) * (1 - y) * (m / Real.sqrt (1 - ‖θ‖ ^ 2)) := by
    ext y
    dsimp only [pvChartPhase]
    rw [hinner, sqrt_critXiPlus_sq_add_m_sq hm hθ]
  have hder : HasDerivAt (fun y : ℝ ↦ pvChartPhase m θ w (-w) ((critXiPlus m θ, 0), y))
      (-(m / Real.sqrt (1 - ‖θ‖ ^ 2))) 0 := by
    rw [heq]
    simpa using ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).const_mul
      (-1 : ℝ)).mul_const (m / Real.sqrt (1 - ‖θ‖ ^ 2))).const_sub ⟪θ, critXiPlus m θ⟫_ℝ
  refine ⟨hder.deriv, ?_⟩
  rw [hder.deriv]
  have hpos : 0 < m / Real.sqrt (1 - ‖θ‖ ^ 2) := by positivity
  have hnot : ¬ 0 < -(m / Real.sqrt (1 - ‖θ‖ ^ 2)) := by linarith
  have hneg : -(m / Real.sqrt (1 - ‖θ‖ ^ 2)) < 0 := by linarith
  simp [realSignInt_def, hnot, hneg]

lemma contDiffOn_chartPhase {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) :
    ContDiffOn ℝ ∞ (chartPhase m θ w u)
      ((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1) := by
  have hlin : ContDiff ℝ ∞ (fun q : SpaceVec d × SphereTangent n u ↦ ⟪θ, q.1⟫_ℝ) :=
    (innerSL ℝ θ).contDiff.comp contDiff_fst
  have hrad : ContDiff ℝ ∞ (fun q : SpaceVec d × SphereTangent n u ↦
      Real.sqrt (‖q.1‖ ^ 2 + m ^ 2)) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst |>.add contDiff_const).sqrt fun q ↦ by
      dsimp only [Function.comp_apply]
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      have hq2 : 0 ≤ ‖q.1‖ ^ 2 := sq_nonneg _
      linarith
  have hsph : ContDiffOn ℝ ∞
      (fun q : SpaceVec d × SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u q.2⟫_ℝ)
      ((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1) :=
    (innerSL ℝ (w : TimeVec n)).contDiff.comp_contDiffOn
      ((contDiffOn_sphereGraph u).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2)
  exact hlin.contDiffOn.sub (hsph.mul hrad.contDiffOn)

lemma contDiffOn_pvChartPhase {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) :
    ContDiffOn ℝ ∞ (pvChartPhase m θ w u)
      (((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1) ×ˢ (univ : Set ℝ)) := by
  have hlin : ContDiff ℝ ∞ (fun p : (SpaceVec d × SphereTangent n u) × ℝ ↦ ⟪θ, p.1.1⟫_ℝ) :=
    (innerSL ℝ θ).contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hrad : ContDiff ℝ ∞ (fun p : (SpaceVec d × SphereTangent n u) × ℝ ↦
      Real.sqrt (‖p.1.1‖ ^ 2 + m ^ 2)) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_fst) |>.add contDiff_const).sqrt
      fun p ↦ by
        dsimp only [Function.comp_apply]
        have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
        have hp2 : 0 ≤ ‖p.1.1‖ ^ 2 := sq_nonneg _
        linarith
  have hsph : ContDiffOn ℝ ∞
      (fun p : (SpaceVec d × SphereTangent n u) × ℝ ↦ ⟪(w : TimeVec n), sphereGraph u p.1.2⟫_ℝ)
      (((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1) ×ˢ (univ : Set ℝ)) :=
    (innerSL ℝ (w : TimeVec n)).contDiff.comp_contDiffOn
      ((contDiffOn_sphereGraph u).comp (contDiff_snd.comp contDiff_fst).contDiffOn
        fun _ hp ↦ hp.1.2)
  have hy : ContDiff ℝ ∞ (fun p : (SpaceVec d × SphereTangent n u) × ℝ ↦ 1 - p.2) :=
    contDiff_const.sub contDiff_snd
  exact hlin.contDiffOn.sub ((hsph.mul hy.contDiffOn).mul hrad.contDiffOn)

lemma fderiv_pvChartPhase_ne_zero {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) {γ : SphereTangent n u} (hγ : ‖γ‖ < 1)
    (y : ℝ) (hw_ne : ⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ ≠ 0) :
    fderiv ℝ (pvChartPhase m θ w u) ((ξ, γ), y) ≠ 0 := by
  have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  let c : ℝ := ⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)
  have hc_ne : c ≠ 0 := mul_ne_zero hw_ne (Real.sqrt_pos.mpr hpos).ne'
  have hslice : HasDerivAt (fun t : ℝ ↦ pvChartPhase m θ w u ((ξ, γ), t)) c y := by
    have heq : (fun t : ℝ ↦ pvChartPhase m θ w u ((ξ, γ), t)) =
        fun t : ℝ ↦ ⟪θ, ξ⟫_ℝ - (1 - t) * c := by
      ext t; dsimp only [pvChartPhase, c]; ring
    rw [heq]
    simpa using (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).mul_const c).const_sub
      ⟪θ, ξ⟫_ℝ
  have hopen : IsOpen (((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n u) 1) ×ˢ
      (univ : Set ℝ)) :=
    (isOpen_univ.prod isOpen_ball).prod isOpen_univ
  have hdiff : DifferentiableAt ℝ (pvChartPhase m θ w u) ((ξ, γ), y) :=
    ((contDiffOn_pvChartPhase hm θ w u).differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds ⟨⟨mem_univ _, mem_ball_zero_iff.mpr hγ⟩, mem_univ _⟩)
  intro hfd0
  have hd_line : HasDerivAt (fun t : ℝ ↦ ((ξ, γ), t)) (0, (1 : ℝ)) y :=
    (hasDerivAt_const y (ξ, γ)).prodMk (hasDerivAt_id y)
  have hd_comp := (hfd0 ▸ hdiff.hasFDerivAt).comp_hasDerivAt y hd_line
  simp only [zero_apply] at hd_comp
  exact hc_ne (hslice.unique hd_comp)

private lemma hasFDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have heq : (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ⟪y, y⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq y).symm
  rw [heq]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp [real_inner_comm v x, two_mul]

lemma hasFDerivAt_energy {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ : SpaceVec d) :
    HasFDerivAt (fun η : SpaceVec d ↦ Real.sqrt (‖η‖ ^ 2 + m ^ 2))
      ((Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ ξ) ξ := by
  have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  have hsq_ne : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 := ((hasFDerivAt_norm_sq ξ).add_const (m ^ 2)).sqrt hpos.ne'
  refine h1.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  field_simp [hsq_ne]

lemma hasFDerivAt_chartPhase {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) {γ : SphereTangent n u} (hγ : ‖γ‖ < 1) :
    HasFDerivAt (chartPhase m θ w u)
      ((innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u)) -
        (⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ •
          (((Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ ξ).comp
            (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u))) +
        Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) •
          ((fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) γ).comp
            (ContinuousLinearMap.snd ℝ (SpaceVec d) (SphereTangent n u)))))
      (ξ, γ) := by
  have hd_lin : HasFDerivAt (fun q : SpaceVec d × SphereTangent n u ↦ ⟪θ, q.1⟫_ℝ)
      ((innerSL ℝ θ).comp (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u))) (ξ, γ) :=
    (innerSL ℝ θ).hasFDerivAt.comp (ξ, γ) (hasFDerivAt_fst (𝕜 := ℝ))
  have hd_rad : HasFDerivAt
      (fun q : SpaceVec d × SphereTangent n u ↦ Real.sqrt (‖q.1‖ ^ 2 + m ^ 2))
      (((Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ ξ).comp
        (ContinuousLinearMap.fst ℝ (SpaceVec d) (SphereTangent n u))) (ξ, γ) := by
    exact (hasFDerivAt_energy hm ξ).comp (ξ, γ) (hasFDerivAt_fst (𝕜 := ℝ))
  have hdiff_sph : DifferentiableAt ℝ
      (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) γ :=
    ((innerSL ℝ (w : TimeVec n)).differentiableAt.comp γ
      ((contDiffOn_sphereGraph u).differentiableOn (by simp) |>.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hγ))))
  have hd_sph : HasFDerivAt
      (fun q : SpaceVec d × SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u q.2⟫_ℝ)
      ((fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) γ).comp
        (ContinuousLinearMap.snd ℝ (SpaceVec d) (SphereTangent n u))) (ξ, γ) := by
    exact hdiff_sph.hasFDerivAt.comp (ξ, γ) (hasFDerivAt_snd (𝕜 := ℝ))
  have hmul := hd_sph.mul hd_rad
  refine (hd_lin.sub hmul).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨v, η⟩
  simp [add_comm]

lemma fderiv_chartPhase_fst {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) {γ : SphereTangent n u} (hγ : ‖γ‖ < 1)
    (v : SpaceVec d) :
    fderiv ℝ (chartPhase m θ w u) (ξ, γ) (v, 0) =
      ⟪θ - (⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ * (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹) • ξ,
        v⟫_ℝ := by
  rw [(hasFDerivAt_chartPhase hm θ w u ξ hγ).fderiv]
  simp [inner_sub_left, inner_smul_left]
  ring

lemma fderiv_chartPhase_snd {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) {γ : SphereTangent n u} (hγ : ‖γ‖ < 1)
    (η : SphereTangent n u) :
    fderiv ℝ (chartPhase m θ w u) (ξ, γ) (0, η) =
      -Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) *
        fderiv ℝ (fun ζ : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u ζ⟫_ℝ) γ η := by
  rw [(hasFDerivAt_chartPhase hm θ w u ξ hγ).fderiv]
  simp [neg_mul]

lemma fderiv_chartPhase_ne_zero_of_ne_pm {d n : ℕ} {m : ℝ} (hm : 0 < m) (θ : SpaceVec d)
    (w u : sphere (0 : TimeVec n) 1) (ξ : SpaceVec d) {γ : SphereTangent n u} (hγ : ‖γ‖ < 1)
    (hne_pos : sphereGraph u γ ≠ (w : TimeVec n))
    (hne_neg : sphereGraph u γ ≠ -(w : TimeVec n)) :
    fderiv ℝ (chartPhase m θ w u) (ξ, γ) ≠ 0 := by
  have hpos : 0 < ‖ξ‖ ^ 2 + m ^ 2 := by positivity
  have hsq_ne : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have htan := fderiv_inner_sphereGraph_ne_zero u w hγ hne_pos hne_neg
  intro hfd0
  apply htan
  ext η
  have h0 : fderiv ℝ (chartPhase m θ w u) (ξ, γ) (0, η) = 0 := by rw [hfd0]; simp
  rw [fderiv_chartPhase_snd hm θ w u ξ hγ η] at h0
  exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hsq_ne)

lemma fderiv_chartPhase_eq_zero_iff_plus {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) (w : sphere (0 : TimeVec n) 1)
    (ξ : SpaceVec d) {γ : SphereTangent n w} (hγ : ‖γ‖ < 1) :
    fderiv ℝ (chartPhase m θ w w) (ξ, γ) = 0 ↔ ξ = critXiMinus m θ ∧ γ = 0 := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hγ1 : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  constructor
  · intro hfd0
    have hγ0 : γ = 0 := by
      by_cases hpos_sg : sphereGraph w γ = (w : TimeVec n)
      · have hinner := congrArg (fun x : TimeVec n ↦ ⟪(w : TimeVec n), x⟫_ℝ) hpos_sg
        rw [inner_sphereGraph_self, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
          one_pow] at hinner
        have hsq : 1 - ‖γ‖ ^ 2 = 1 := by
          calc 1 - ‖γ‖ ^ 2 = Real.sqrt (1 - ‖γ‖ ^ 2) ^ 2 := (Real.sq_sqrt hγ1.le).symm
            _ = 1 ^ 2 := by rw [hinner]
            _ = 1 := one_pow 2
        have hn0 : ‖γ‖ = 0 := by nlinarith [norm_nonneg γ]
        exact norm_eq_zero.mp hn0
      · have hneg_sg : sphereGraph w γ ≠ -(w : TimeVec n) := by
          intro hneg
          have hinner := congrArg (fun x : TimeVec n ↦ ⟪(w : TimeVec n), x⟫_ℝ) hneg
          rw [inner_sphereGraph_self, inner_neg_right, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere, one_pow] at hinner
          linarith [Real.sqrt_pos.mpr hγ1]
        exact False.elim (fderiv_chartPhase_ne_zero_of_ne_pm hm θ w w ξ hγ hpos_sg hneg_sg hfd0)
    subst hγ0
    have hinner_w : ⟪(w : TimeVec n), sphereGraph w 0⟫_ℝ = 1 := by
      rw [inner_sphereGraph_self]; simp
    have hvec0 : θ - (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • ξ = 0 := by
      apply ext_inner_right ℝ
      intro v
      have h0 : fderiv ℝ (chartPhase m θ w w) (ξ, 0) (v, 0) = 0 := by rw [hfd0]; simp
      rw [fderiv_chartPhase_fst hm θ w w ξ hγ v, hinner_w, one_mul] at h0
      rw [inner_zero_left]
      exact h0
    have hξ_eq : ξ = Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) • θ := by
      have hsub : θ = (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • ξ := sub_eq_zero.mp hvec0
      have hsq_ne : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hsub, smul_smul, mul_inv_cancel₀ hsq_ne, one_smul]
    have hnorm_sq : ‖ξ‖ ^ 2 = (‖ξ‖ ^ 2 + m ^ 2) * ‖θ‖ ^ 2 := by
      calc ‖ξ‖ ^ 2 = ‖Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) • θ‖ ^ 2 := by rw [← hξ_eq]
        _ = (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) * ‖θ‖) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        _ = (‖ξ‖ ^ 2 + m ^ 2) * ‖θ‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hrad_sq : ‖ξ‖ ^ 2 + m ^ 2 = (m / Real.sqrt (1 - ‖θ‖ ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1.le]
      field_simp [h1.ne']
      linarith
    have hrad : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) = m / Real.sqrt (1 - ‖θ‖ ^ 2) := by
      rw [hrad_sq, Real.sqrt_sq (by positivity)]
    refine ⟨?_, rfl⟩
    rw [hξ_eq, hrad, critXiMinus]
  · rintro ⟨rfl, rfl⟩
    apply ContinuousLinearMap.ext
    rintro ⟨v, η⟩
    have heq : (v, η) = (v, (0 : SphereTangent n w)) + ((0 : SpaceVec d), η) := by simp
    rw [heq, map_add, zero_apply,
      fderiv_chartPhase_fst hm θ w w _ hγ v, fderiv_chartPhase_snd hm θ w w _ hγ η]
    have hinner_w : ⟪(w : TimeVec n), sphereGraph w 0⟫_ℝ = 1 := by
      rw [inner_sphereGraph_self]; simp
    have hfst0 : θ - (1 * (Real.sqrt (‖critXiMinus m θ‖ ^ 2 + m ^ 2))⁻¹) • critXiMinus m θ = 0 := by
      rw [one_mul, sqrt_critXiMinus_sq_add_m_sq hm hθ]
      dsimp only [critXiMinus]
      have hsq_ne : Real.sqrt (1 - ‖θ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
      rw [smul_smul, inv_div, div_mul_div_cancel₀ hm.ne', div_self hsq_ne, one_smul, sub_self]
    have hsnd0 : fderiv ℝ (fun ζ : SphereTangent n w ↦ ⟪(w : TimeVec n), sphereGraph w ζ⟫_ℝ) 0 η =
        0 := by
      have hd_inner : HasFDerivAt (fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ)
          (innerSL ℝ (w : TimeVec n)) (sphereGraph w 0) :=
        (innerSL ℝ (w : TimeVec n)).hasFDerivAt
      have hd_comp := hd_inner.comp (0 : SphereTangent n w) (hasFDerivAt_sphereGraph w (by simp))
      change (fderiv ℝ ((fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ) ∘ sphereGraph w) 0) η = 0
      rw [hd_comp.fderiv]
      simp [inner_unit_sphereTangent]
    rw [hinner_w, hfst0, inner_zero_left, hsnd0, mul_zero, add_zero]

lemma fderiv_chartPhase_eq_zero_iff_minus {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) (w : sphere (0 : TimeVec n) 1)
    (ξ : SpaceVec d) {γ : SphereTangent n (-w)} (hγ : ‖γ‖ < 1) :
    fderiv ℝ (chartPhase m θ w (-w)) (ξ, γ) = 0 ↔ ξ = critXiPlus m θ ∧ γ = 0 := by
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hγ1 : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  constructor
  · intro hfd0
    have hγ0 : γ = 0 := by
      by_cases hneg_sg : sphereGraph (-w) γ = -(w : TimeVec n)
      · have hinner := congrArg
          (fun x : TimeVec n ↦ ⟪((-w : sphere (0 : TimeVec n) 1) : TimeVec n), x⟫_ℝ) hneg_sg
        rw [inner_sphereGraph_self, show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
          -(w : TimeVec n) from rfl, inner_neg_left, inner_neg_right, neg_neg,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at hinner
        have hsq : 1 - ‖γ‖ ^ 2 = 1 := by
          calc 1 - ‖γ‖ ^ 2 = Real.sqrt (1 - ‖γ‖ ^ 2) ^ 2 := (Real.sq_sqrt hγ1.le).symm
            _ = 1 ^ 2 := by rw [hinner]
            _ = 1 := one_pow 2
        have hn0 : ‖γ‖ = 0 := by nlinarith [norm_nonneg γ]
        exact norm_eq_zero.mp hn0
      · have hpos_sg : sphereGraph (-w) γ ≠ (w : TimeVec n) := by
          intro hpos
          have hinner := congrArg
            (fun x : TimeVec n ↦ ⟪((-w : sphere (0 : TimeVec n) 1) : TimeVec n), x⟫_ℝ) hpos
          rw [inner_sphereGraph_self, show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) =
            -(w : TimeVec n) from rfl, inner_neg_left, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere, one_pow] at hinner
          linarith [Real.sqrt_pos.mpr hγ1]
        exact False.elim (fderiv_chartPhase_ne_zero_of_ne_pm hm θ w (-w) ξ hγ hpos_sg hneg_sg hfd0)
    subst hγ0
    have hinner_w : ⟪(w : TimeVec n), sphereGraph (-w) 0⟫_ℝ = -1 := by
      rw [sphereGraph_def]
      simp [inner_neg_right, norm_eq_of_mem_sphere]
    have hvec0 : θ + (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • ξ = 0 := by
      apply ext_inner_right ℝ
      intro v
      have h0 : fderiv ℝ (chartPhase m θ w (-w)) (ξ, 0) (v, 0) = 0 := by rw [hfd0]; simp
      rw [fderiv_chartPhase_fst hm θ w (-w) ξ hγ v, hinner_w, neg_one_mul, neg_smul,
        sub_neg_eq_add] at h0
      rw [inner_zero_left]
      exact h0
    have hξ_eq : ξ = (-Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • θ := by
      have hsub : θ = -((Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ • ξ) := eq_neg_of_add_eq_zero_left hvec0
      have hsq_ne : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hsub, neg_smul, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hsq_ne, one_smul]
    have hnorm_sq : ‖ξ‖ ^ 2 = (‖ξ‖ ^ 2 + m ^ 2) * ‖θ‖ ^ 2 := by
      calc ‖ξ‖ ^ 2 = ‖(-Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) • θ‖ ^ 2 := by rw [← hξ_eq]
        _ = (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) * ‖θ‖) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = (‖ξ‖ ^ 2 + m ^ 2) * ‖θ‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hrad_sq : ‖ξ‖ ^ 2 + m ^ 2 = (m / Real.sqrt (1 - ‖θ‖ ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1.le]
      field_simp [h1.ne']
      linarith
    have hrad : Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) = m / Real.sqrt (1 - ‖θ‖ ^ 2) := by
      rw [hrad_sq, Real.sqrt_sq (by positivity)]
    refine ⟨?_, rfl⟩
    rw [hξ_eq, hrad, critXiPlus, neg_div]
  · rintro ⟨rfl, rfl⟩
    apply ContinuousLinearMap.ext
    rintro ⟨v, η⟩
    have heq : (v, η) = (v, (0 : SphereTangent n (-w))) + ((0 : SpaceVec d), η) := by simp
    rw [heq, map_add, zero_apply,
      fderiv_chartPhase_fst hm θ w (-w) _ hγ v, fderiv_chartPhase_snd hm θ w (-w) _ hγ η]
    have hinner_w : ⟪(w : TimeVec n), sphereGraph (-w) 0⟫_ℝ = -1 := by
      rw [sphereGraph_def]
      simp [inner_neg_right, norm_eq_of_mem_sphere]
    have hfst0 :
        θ - (-1 * (Real.sqrt (‖critXiPlus m θ‖ ^ 2 + m ^ 2))⁻¹) • critXiPlus m θ = 0 := by
      rw [neg_one_mul, neg_smul, sub_neg_eq_add, sqrt_critXiPlus_sq_add_m_sq hm hθ]
      dsimp only [critXiPlus]
      have hsq_ne : Real.sqrt (1 - ‖θ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
      rw [neg_div, neg_smul, smul_neg, smul_smul, inv_div, div_mul_div_cancel₀ hm.ne',
        div_self hsq_ne, one_smul, add_neg_cancel]
    have hsnd0 : fderiv ℝ
        (fun ζ : SphereTangent n (-w) ↦ ⟪(w : TimeVec n), sphereGraph (-w) ζ⟫_ℝ) 0 η = 0 := by
      have hd_inner : HasFDerivAt (fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ)
          (innerSL ℝ (w : TimeVec n)) (sphereGraph (-w) 0) :=
        (innerSL ℝ (w : TimeVec n)).hasFDerivAt
      have hd_comp := hd_inner.comp (0 : SphereTangent n (-w))
        (hasFDerivAt_sphereGraph (-w) (by simp))
      change (fderiv ℝ ((fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ) ∘ sphereGraph (-w)) 0) η = 0
      rw [hd_comp.fderiv]
      have horth : ⟪(w : TimeVec n), (η : TimeVec n)⟫_ℝ = 0 := by
        have h := inner_unit_sphereTangent (-w) η
        rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
          inner_neg_left, neg_eq_zero] at h
        exact h
      simp [horth]
    rw [hinner_w, hfst0, inner_zero_left, hsnd0, mul_zero, add_zero]

lemma norm_fderiv_chartPhase_fst_pos_of_large {d n : ℕ} {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) (w u : sphere (0 : TimeVec n) 1)
    {ξ : SpaceVec d} {γ : SphereTangent n u} (hγ : ‖γ‖ < 1)
    (hcap : 1 - (1 - ‖θ‖) / 4 ≤ |⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ|)
    (hξ_large : m * (1 - (1 - ‖θ‖) / 4) /
        Real.sqrt (1 - (1 - (1 - ‖θ‖) / 4) ^ 2) ≤ ‖ξ‖) :
    (1 - ‖θ‖) / 2 ≤ ‖fderiv ℝ (chartPhase m θ w u) (ξ, γ)‖ := by
  let δ := (1 - ‖θ‖) / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 / 4 := by dsimp [δ]; linarith [norm_nonneg θ]
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_sq : 0 < 1 - (1 - δ) ^ 2 := by nlinarith
  have hrad_pos : 0 < Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hξ_ratio : 1 - δ ≤ ‖ξ‖ / Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) := by
    rw [le_div_iff₀ hrad_pos]
    have hsq_le : (1 - δ) ^ 2 * (‖ξ‖ ^ 2 + m ^ 2) ≤ ‖ξ‖ ^ 2 := by
      have h1 : m * (1 - δ) ≤ ‖ξ‖ * Real.sqrt (1 - (1 - δ) ^ 2) := by
        rwa [div_le_iff₀ (Real.sqrt_pos.mpr h1δ_sq)] at hξ_large
      have h2 : (m * (1 - δ)) ^ 2 ≤ (‖ξ‖ * Real.sqrt (1 - (1 - δ) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, mul_pow, Real.sq_sqrt h1δ_sq.le] at h2
      nlinarith
    have hsq_le' : ((1 - δ) * Real.sqrt (‖ξ‖ ^ 2 + m ^ 2)) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq_le
    nlinarith [norm_nonneg ξ]
  let c : ℝ := ⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ * (Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹
  let g : SpaceVec d := θ - c • ξ
  have hcg_norm : ‖θ‖ + (1 - ‖θ‖) / 2 ≤ ‖c • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hrad_pos)]
    have hmul : (1 - δ) * (1 - δ) ≤
        |⟪(w : TimeVec n), sphereGraph u γ⟫_ℝ| * ((Real.sqrt (‖ξ‖ ^ 2 + m ^ 2))⁻¹ * ‖ξ‖) := by
      refine mul_le_mul hcap ?_ h1δ_pos.le (abs_nonneg _)
      simpa [div_eq_mul_inv, mul_comm] using hξ_ratio
    have hsq_ge : ‖θ‖ + (1 - ‖θ‖) / 2 ≤ (1 - δ) * (1 - δ) := by
      dsimp [δ]
      nlinarith
    linarith
  have hg_norm : (1 - ‖θ‖) / 2 ≤ ‖g‖ := by
    have htri : ‖c • ξ‖ - ‖θ‖ ≤ ‖θ - c • ξ‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (c • ξ) θ
    dsimp [g]
    linarith
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hg_norm
    linarith
  let v : SpaceVec d := ‖g‖⁻¹ • g
  have hv_norm : ‖(v, (0 : SphereTangent n u))‖ = 1 := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
  have hval : fderiv ℝ (chartPhase m θ w u) (ξ, γ) (v, 0) = ‖g‖ := by
    rw [fderiv_chartPhase_fst hm θ w u ξ hγ v]
    change ⟪g, ‖g‖⁻¹ • g⟫_ℝ = ‖g‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_mul]
  calc (1 - ‖θ‖) / 2 ≤ ‖g‖ := hg_norm
    _ = ‖fderiv ℝ (chartPhase m θ w u) (ξ, γ) (v, 0)‖ := by
      rw [hval, Real.norm_of_nonneg (norm_nonneg _)]
    _ ≤ ‖fderiv ℝ (chartPhase m θ w u) (ξ, γ)‖ * ‖(v, (0 : SphereTangent n u))‖ :=
      (fderiv ℝ (chartPhase m θ w u) (ξ, γ)).le_opNorm _
    _ = ‖fderiv ℝ (chartPhase m θ w u) (ξ, γ)‖ := by rw [hv_norm, mul_one]

end PhaseDefinitionsAndCriticalPoints

section PhaseHessianComputations

private lemma fderiv2_sqrt_one_sub_norm_sq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v w : H) :
    fderiv ℝ (fderiv ℝ (fun ζ : H ↦ Real.sqrt (1 - ‖ζ‖ ^ 2))) 0 v w = -⟪v, w⟫_ℝ := by
  have hev : fderiv ℝ (fun ζ : H ↦ Real.sqrt (1 - ‖ζ‖ ^ 2)) =ᶠ[𝓝 (0 : H)]
      fun ζ : H ↦ -((Real.sqrt (1 - ‖ζ‖ ^ 2))⁻¹ • innerSL ℝ ζ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by norm_num : ‖(0 : H)‖ < 1))] with
      ζ (hζ : dist ζ 0 < 1)
    rw [dist_zero_right] at hζ
    have hpos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hsq_ne : Real.sqrt (1 - ‖ζ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h1 : HasFDerivAt (fun η : H ↦ 1 - ‖η‖ ^ 2) ((-2 : ℝ) • innerSL ℝ ζ) ζ := by
      simpa [sub_eq_add_neg, neg_smul] using (hasFDerivAt_norm_sq ζ).const_mul (-1 : ℝ)
    have h2 : HasFDerivAt (fun η : H ↦ Real.sqrt (1 - ‖η‖ ^ 2))
        (-((Real.sqrt (1 - ‖ζ‖ ^ 2))⁻¹ • innerSL ℝ ζ)) ζ := by
      refine (h1.sqrt hpos.ne').congr_fderiv ?_
      ext y
      simp only [smul_apply, neg_apply, smul_eq_mul]
      field_simp [hsq_ne]
    exact h2.fderiv
  have hd_sc : DifferentiableAt ℝ (fun ζ : H ↦ (Real.sqrt (1 - ‖ζ‖ ^ 2))⁻¹) (0 : H) := by
    have h1 : DifferentiableAt ℝ (fun ζ : H ↦ 1 - ‖ζ‖ ^ 2) (0 : H) :=
      (differentiableAt_const (1 : ℝ)).sub (hasFDerivAt_norm_sq (0 : H)).differentiableAt
    exact (h1.sqrt (by norm_num)).inv (by norm_num)
  have hd_in : HasFDerivAt (fun ζ : H ↦ innerSL ℝ ζ) (innerSL ℝ) (0 : H) :=
    (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).hasFDerivAt
  have hmul := (hd_sc.hasFDerivAt.smul hd_in).neg
  rw [hev.fderiv_eq]
  change ((fderiv ℝ (-((fun ζ : H ↦ (Real.sqrt (1 - ‖ζ‖ ^ 2))⁻¹) •
    fun ζ : H ↦ innerSL ℝ ζ)) 0) v) w = _
  rw [hmul.fderiv]
  simp [innerSL_apply_apply ℝ]

private lemma fderiv2_energy {d : ℕ} {m : ℝ} (hm : 0 < m) (ξ₀ v w : SpaceVec d) :
    fderiv ℝ (fderiv ℝ (fun η : SpaceVec d ↦ Real.sqrt (‖η‖ ^ 2 + m ^ 2))) ξ₀ v w =
      (Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2))⁻¹ * ⟪v, w⟫_ℝ -
        ((Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2)) ^ 3)⁻¹ * ⟪ξ₀, v⟫_ℝ * ⟪ξ₀, w⟫_ℝ := by
  have heq : fderiv ℝ (fun η : SpaceVec d ↦ Real.sqrt (‖η‖ ^ 2 + m ^ 2)) =
      fun η : SpaceVec d ↦ (Real.sqrt (‖η‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ η := by
    ext η u; exact DFunLike.congr_fun (hasFDerivAt_energy hm η).fderiv u
  have hpos : 0 < ‖ξ₀‖ ^ 2 + m ^ 2 := by positivity
  have hsq_ne : Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_inv : HasFDerivAt (fun η : SpaceVec d ↦ (Real.sqrt (‖η‖ ^ 2 + m ^ 2))⁻¹)
      (-(((Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2)) ^ 2)⁻¹ •
        ((Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2))⁻¹ • innerSL ℝ ξ₀))) ξ₀ := by
    have hcomp := (hasFDerivAt_inv hsq_ne).comp ξ₀ (hasFDerivAt_energy hm ξ₀)
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, neg_apply, smul_eq_mul]
    ring
  have hd_in : HasFDerivAt (fun η : SpaceVec d ↦ innerSL ℝ η) (innerSL ℝ) ξ₀ :=
    (innerSL ℝ : SpaceVec d →L[ℝ] SpaceVec d →L[ℝ] ℝ).hasFDerivAt
  have hd_prod := hd_inv.smul hd_in
  rw [heq]
  change ((fderiv ℝ ((fun η : SpaceVec d ↦ (Real.sqrt (‖η‖ ^ 2 + m ^ 2))⁻¹) •
    (fun η : SpaceVec d ↦ innerSL ℝ η)) ξ₀) v) w = _
  rw [hd_prod.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply,
    innerSL_apply_apply ℝ, smul_eq_mul]
  field_simp [hsq_ne]
  ring

private lemma exists_spaceVec_basis_with_dir {d : ℕ} {θ : SpaceVec d} (hθ_ne : θ ≠ 0) :
    ∃ (hd : 0 < d) (b : OrthonormalBasis (Fin d) ℝ (SpaceVec d)),
      b ⟨0, hd⟩ = ‖θ‖⁻¹ • θ := by
  have hd : 0 < d := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    subst h0
    apply hθ_ne
    ext i
    exact Fin.elim0 i
  let e₀ : SpaceVec d := ‖θ‖⁻¹ • θ
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ_ne)]
  let i₀ : Fin d := ⟨0, hd⟩
  let v : Fin d → SpaceVec d := fun _ ↦ e₀
  have horth : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({i₀} : Set (Fin d))) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [hij, v, he₀_norm]
  have hcard : Module.finrank ℝ (SpaceVec d) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨hd, b, hb i₀ (mem_singleton i₀)⟩

private lemma isInvertible_hessian_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : E → ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hdet : hessianDet Φ x ≠ 0) :
    (fderiv ℝ (fderiv ℝ Φ) x).IsInvertible := by
  let hT := hessianOp_isSymmetric hΦ
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hev_ne : ∀ i, ev i ≠ 0 := by
    have hprod_ne : (∏ i : Fin (Module.finrank ℝ E), ev i) ≠ 0 := by
      rwa [← hessianDet_eq_prod_eigenvalues hΦ]
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod_ne i (Finset.mem_univ i)
  have hker : LinearMap.ker (hessianOp Φ x).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    apply b.repr.injective
    rw [map_zero]
    ext i
    have hinner : ⟪(hessianOp Φ x).toLinearMap v, b i⟫_ℝ = 0 := by rw [hv, inner_zero_left]
    rw [hT v (b i)] at hinner
    change ⟪v, (hessianOp Φ x).toLinearMap (b i)⟫_ℝ = 0 at hinner
    rw [LinearMap.IsSymmetric.apply_eigenvectorBasis hT rfl i, inner_smul_right] at hinner
    have hmul : ev i * (b.repr v).ofLp i = 0 := by
      simpa [OrthonormalBasis.repr_apply_apply, real_inner_comm] using hinner
    exact (mul_eq_zero.mp hmul).resolve_left (hev_ne i)
  let eqv := LinearEquiv.ofInjectiveEndo (hessianOp Φ x).toLinearMap
    (LinearMap.ker_eq_bot.mp hker)
  let ceqv : E ≃L[ℝ] E := eqv.toContinuousLinearEquiv
  have hbil : fderiv ℝ (fderiv ℝ Φ) x =
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp ceqv.toContinuousLinearMap := by
    ext v w
    rw [← TauCeti.inner_hessianOperator_left]
    rfl
  rw [hbil]
  refine ⟨{ toFun := fun v ↦ (InnerProductSpace.toDual ℝ E) (ceqv v),
            map_add' := fun u v ↦ by simp,
            map_smul' := fun r v ↦ by simp,
            invFun := fun φ ↦ ceqv.symm ((InnerProductSpace.toDual ℝ E).symm φ),
            left_inv := fun v ↦ by simp,
            right_inv := fun φ ↦ by simp,
            continuous_toFun := (InnerProductSpace.toDual ℝ E).continuous.comp ceqv.continuous,
            continuous_invFun := ceqv.symm.continuous.comp
              (InnerProductSpace.toDual ℝ E).symm.continuous }, ?_⟩
  ext v w; rfl

private lemma hessian_xi_slice_plus {d : ℕ} {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    let Φ_ξ : SpaceVec d → ℝ := fun η ↦ ⟪θ, η⟫_ℝ - Real.sqrt (‖η‖ ^ 2 + m ^ 2)
    let ξ₀ := critXiMinus m θ
    (fderiv ℝ (fderiv ℝ Φ_ξ) ξ₀).IsInvertible ∧
    hessianDet Φ_ξ ξ₀ = (-(Real.sqrt (1 - ‖θ‖ ^ 2) / m)) ^ d * (1 - ‖θ‖ ^ 2) ∧
    hessianSignature Φ_ξ ξ₀ = -(d : ℤ) := by
  intro Φ_ξ ξ₀
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hsq1_ne : Real.sqrt (1 - ‖θ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hrad_cd : ContDiff ℝ ∞ (fun ζ : SpaceVec d ↦ Real.sqrt (‖ζ‖ ^ 2 + m ^ 2)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun _ ↦ by positivity
  have hcd : ContDiff ℝ ∞ Φ_ξ := (innerSL ℝ θ).contDiff.sub hrad_cd
  have hfderiv2 : ∀ v w : SpaceVec d,
      fderiv ℝ (fderiv ℝ Φ_ξ) ξ₀ v w =
        -(Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2))⁻¹ * ⟪v, w⟫_ℝ +
          ((Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2)) ^ 3)⁻¹ * ⟪ξ₀, v⟫_ℝ * ⟪ξ₀, w⟫_ℝ := by
    intro v w
    have hfd1 : fderiv ℝ Φ_ξ =
        (fun _ : SpaceVec d ↦ innerSL ℝ θ) -
          fderiv ℝ (fun ζ : SpaceVec d ↦ Real.sqrt (‖ζ‖ ^ 2 + m ^ 2)) := by
      ext η u
      have h1' : HasFDerivAt (fun ζ : SpaceVec d ↦ ⟪θ, ζ⟫_ℝ) (innerSL ℝ θ) η :=
        (innerSL ℝ θ).hasFDerivAt
      have h2' : DifferentiableAt ℝ (fun ζ : SpaceVec d ↦ Real.sqrt (‖ζ‖ ^ 2 + m ^ 2)) η :=
        (hasFDerivAt_energy hm η).differentiableAt
      exact DFunLike.congr_fun (h1'.sub h2'.hasFDerivAt).fderiv u
    have hdiff2 : DifferentiableAt ℝ
        (fderiv ℝ (fun ζ : SpaceVec d ↦ Real.sqrt (‖ζ‖ ^ 2 + m ^ 2))) ξ₀ :=
      (ContDiff.fderiv_right (m := 1) hrad_cd (by simp)).differentiable (by simp) ξ₀
    have hfd1_at : HasFDerivAt (fderiv ℝ Φ_ξ)
        (0 - fderiv ℝ (fderiv ℝ (fun ζ : SpaceVec d ↦ Real.sqrt (‖ζ‖ ^ 2 + m ^ 2))) ξ₀) ξ₀ := by
      rw [hfd1]
      exact (hasFDerivAt_const (innerSL ℝ θ) ξ₀).sub hdiff2.hasFDerivAt
    rw [hfd1_at.fderiv]
    simp only [zero_sub, neg_apply, fderiv2_energy hm ξ₀ v w]
    ring
  by_cases hθ0 : θ = 0
  · subst hθ0
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    let c : Fin d → ℝ := fun _ ↦ -m⁻¹
    have hdiag : ∀ i j : Fin d,
        fderiv ℝ (fderiv ℝ Φ_ξ) ξ₀ (b j) (b i) = if i = j then c i else 0 := by
      intro i j
      rw [hfderiv2]
      have hξ0 : ξ₀ = 0 := by simp [ξ₀, critXiMinus]
      simp only [hξ0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add, Real.sqrt_sq hm.le, inner_zero_left, mul_zero, add_zero, c]
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1 i]
      · simp [hij, b.orthonormal.2 (Ne.symm hij)]
    have hdet : hessianDet Φ_ξ ξ₀ = (-(Real.sqrt (1 - ‖(0 : SpaceVec d)‖ ^ 2) / m)) ^ d *
        (1 - ‖(0 : SpaceVec d)‖ ^ 2) := by
      rw [hessianDet_of_diagonal_basis b c hdiag]
      simp [c]
    have hsig : hessianSignature Φ_ξ ξ₀ = -(d : ℤ) := by
      rw [hessianSignature_of_diagonal_basis b (hcd.contDiffAt.of_le (by simp)) c hdiag]
      have hpos0 : (Finset.univ.filter fun i : Fin d ↦ 0 < c i) = ∅ := by
        ext i; simp [c, not_lt.mpr hm.le]
      have hneg_all : (Finset.univ.filter fun i : Fin d ↦ c i < 0) = Finset.univ := by
        ext i; simp [c, inv_pos.mpr hm]
      rw [hpos0, hneg_all]
      simp
    refine ⟨isInvertible_hessian_of_det_ne_zero (hcd.contDiffAt.of_le (by simp)) ?_, hdet, hsig⟩
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (by positivity))) (by positivity)
  · obtain ⟨hd, b, hb0⟩ := exists_spaceVec_basis_with_dir hθ0
    let i₀ : Fin d := ⟨0, hd⟩
    let lam : ℝ := Real.sqrt (1 - ‖θ‖ ^ 2) / m
    have hlam_pos : 0 < lam := by positivity
    let c : Fin d → ℝ := fun i ↦ if i = i₀ then -lam * (1 - ‖θ‖ ^ 2) else -lam
    have hdiag : ∀ i j : Fin d,
        fderiv ℝ (fderiv ℝ Φ_ξ) ξ₀ (b j) (b i) = if i = j then c i else 0 := by
      intro i j
      rw [hfderiv2]
      have hrad : Real.sqrt (‖ξ₀‖ ^ 2 + m ^ 2) = m / Real.sqrt (1 - ‖θ‖ ^ 2) :=
        sqrt_critXiMinus_sq_add_m_sq hm hθ
      have hinner_b : ∀ k : Fin d, ⟪ξ₀, b k⟫_ℝ =
          if k = i₀ then m * ‖θ‖ / Real.sqrt (1 - ‖θ‖ ^ 2) else 0 := by
        intro k
        by_cases hk : k = i₀
        · subst hk
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          change ⟪critXiMinus m θ, b i₀⟫_ℝ = _
          rw [hb0]
          dsimp only [critXiMinus]
          rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
            RCLike.conj_to_real]
          have hθ_ne_norm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ0
          field_simp [hsq1_ne, hθ_ne_norm]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          have horth : ⟪b i₀, b k⟫_ℝ = 0 := b.orthonormal.2 (Ne.symm hk)
          rw [hb0, inner_smul_left, RCLike.conj_to_real] at horth
          have hθ_inner : ⟪θ, b k⟫_ℝ = 0 :=
            (mul_eq_zero.mp horth).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hθ0))
          change ⟪critXiMinus m θ, b k⟫_ℝ = 0
          dsimp only [critXiMinus]
          rw [inner_smul_left, RCLike.conj_to_real, hθ_inner, mul_zero]
      rw [hrad, hinner_b i, hinner_b j]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hbi : ⟪b i, b i⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
        rw [hbi, mul_one]
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte, c, lam]
          have hsq : Real.sqrt (1 - ‖θ‖ ^ 2) ^ 2 = 1 - ‖θ‖ ^ 2 := Real.sq_sqrt h1.le
          field_simp [hm.ne', hsq1_ne]
          nlinarith
        · simp [hi, c, lam, inv_div]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        have hbij : ⟪b j, b i⟫_ℝ = 0 := b.orthonormal.2 (Ne.symm hij)
        rw [hbij, mul_zero, zero_add]
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i₀ := Ne.symm hij
          simp [hj]
        · simp [hi]
    have hdet : hessianDet Φ_ξ ξ₀ = (-(Real.sqrt (1 - ‖θ‖ ^ 2) / m)) ^ d * (1 - ‖θ‖ ^ 2) := by
      rw [hessianDet_of_diagonal_basis b c hdiag]
      have hprod : (∏ i : Fin d, c i) = (∏ i : Fin d, (-lam)) * (1 - ‖θ‖ ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun _ ↦ -lam) (Finset.mem_univ i₀)]
        have hrest : (∏ i ∈ Finset.univ.erase i₀, c i) =
            ∏ i ∈ Finset.univ.erase i₀, (-lam) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp [c, (Finset.mem_erase.mp hi).1]
        rw [hrest]
        simp only [c, ↓reduceIte]
        ring
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsig : hessianSignature Φ_ξ ξ₀ = -(d : ℤ) := by
      rw [hessianSignature_of_diagonal_basis b (hcd.contDiffAt.of_le (by simp)) c hdiag]
      have hneg_all : ∀ i : Fin d, c i < 0 := by
        intro i; dsimp [c]; split_ifs <;> nlinarith
      have hpos0 : (Finset.univ.filter fun i : Fin d ↦ 0 < c i) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; exact (hneg_all i).le
      have hneg_univ : (Finset.univ.filter fun i : Fin d ↦ c i < 0) = Finset.univ := by
        ext i; simp [hneg_all i]
      rw [hpos0, hneg_univ]
      simp
    refine ⟨isInvertible_hessian_of_det_ne_zero (hcd.contDiffAt.of_le (by simp)) ?_, hdet, hsig⟩
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hlam_pos.ne')) h1.ne'

private lemma hessian_xi_slice_minus {d : ℕ} {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) :
    let Φ_ξ : SpaceVec d → ℝ := fun η ↦ ⟪θ, η⟫_ℝ + Real.sqrt (‖η‖ ^ 2 + m ^ 2)
    let ξ₀ := critXiPlus m θ
    hessianDet Φ_ξ ξ₀ = (Real.sqrt (1 - ‖θ‖ ^ 2) / m) ^ d * (1 - ‖θ‖ ^ 2) ∧
    hessianSignature Φ_ξ ξ₀ = (d : ℤ) := by
  intro Φ_ξ ξ₀
  have hθ_neg : ‖-θ‖ < 1 := by simpa using hθ
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  let Ψ_ξ : SpaceVec d → ℝ := fun η ↦ ⟪-θ, η⟫_ℝ - Real.sqrt (‖η‖ ^ 2 + m ^ 2)
  have hcrit : critXiMinus m (-θ) = ξ₀ := by
    dsimp [ξ₀, critXiMinus, critXiPlus]
    rw [norm_neg, neg_div, neg_smul, smul_neg]
  have hΨ_cd : ContDiff ℝ ∞ Ψ_ξ :=
    (innerSL ℝ (-θ)).contDiff.sub
      (((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun _ ↦ by positivity)
  have hΦ_eq : Φ_ξ = -Ψ_ξ := by
    ext η; dsimp [Φ_ξ, Ψ_ξ, Pi.neg_apply]; rw [inner_neg_left]; ring
  have hΦ_cd : ContDiff ℝ ∞ Φ_ξ := hΦ_eq ▸ hΨ_cd.neg
  have hfderiv2_neg : ∀ v w : SpaceVec d,
      fderiv ℝ (fderiv ℝ Φ_ξ) ξ₀ v w = -(fderiv ℝ (fderiv ℝ Ψ_ξ) ξ₀ v w) := by
    intro v w
    have hfd1 : fderiv ℝ Φ_ξ = -(fderiv ℝ Ψ_ξ) := by
      ext η u
      rw [hΦ_eq]
      exact DFunLike.congr_fun ((hΨ_cd.differentiable (by simp) η).hasFDerivAt.neg).fderiv u
    rw [hfd1, (((ContDiff.fderiv_right (m := 1) hΨ_cd (by simp)).differentiable
      (by simp) ξ₀).hasFDerivAt.neg).fderiv]
    rfl
  obtain ⟨_, hdet_Ψ, hsig_Ψ⟩ := hessian_xi_slice_plus hm hθ_neg
  rw [hcrit] at hdet_Ψ hsig_Ψ
  rw [norm_neg] at hdet_Ψ
  let hT_Ψ := hessianOp_isSymmetric (hΨ_cd.contDiffAt.of_le (by simp)) (x := ξ₀)
  let b := hT_Ψ.eigenvectorBasis
    (rfl : Module.finrank ℝ (SpaceVec d) = Module.finrank ℝ (SpaceVec d))
  let ev := hT_Ψ.eigenvalues (rfl : Module.finrank ℝ (SpaceVec d) = Module.finrank ℝ (SpaceVec d))
  have hdiag : ∀ i j : Fin (Module.finrank ℝ (SpaceVec d)),
      fderiv ℝ (fderiv ℝ Φ_ξ) ξ₀ (b j) (b i) = if i = j then -ev i else 0 := by
    intro i j
    rw [hfderiv2_neg, ← TauCeti.inner_hessianOperator_left]
    change -⟪(hessianOp Ψ_ξ ξ₀).toLinearMap (b j), b i⟫_ℝ = _
    rw [LinearMap.IsSymmetric.apply_eigenvectorBasis hT_Ψ rfl j, inner_smul_left,
      RCLike.conj_to_real]
    by_cases hij : i = j
    · subst hij
      have h1_eq : (hT_Ψ.eigenvectorBasis rfl) i = b i := rfl
      rw [h1_eq, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; simp [ev]
    · have h1_eq : (hT_Ψ.eigenvectorBasis rfl) j = b j := rfl
      rw [h1_eq, b.orthonormal.2 (Ne.symm hij)]; simp [hij]
  refine ⟨?_, ?_⟩
  · rw [hessianDet_of_diagonal_basis b (fun i ↦ -ev i) hdiag, Finset.prod_neg,
      ← hessianDet_eq_prod_eigenvalues (hΨ_cd.contDiffAt.of_le (by simp)), hdet_Ψ]
    simp only [Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace]
    have hpow : (-1 : ℝ) ^ d * (-(Real.sqrt (1 - ‖θ‖ ^ 2) / m)) ^ d =
        (Real.sqrt (1 - ‖θ‖ ^ 2) / m) ^ d := by
      rw [← mul_pow]; ring
    rw [← mul_assoc, hpow]
  · rw [hessianSignature_of_diagonal_basis b (hΦ_cd.contDiffAt.of_le (by simp))
      (fun i ↦ -ev i) hdiag]
    have hsig_def : hessianSignature Ψ_ξ ξ₀ =
        ((Finset.univ.filter fun i ↦ 0 < ev i).card : ℤ) -
          ((Finset.univ.filter fun i ↦ ev i < 0).card : ℤ) :=
      hessianSignature_eq_of_isSymmetric hT_Ψ
    have hflt1 : (Finset.univ.filter fun i ↦ 0 < -ev i) =
        (Finset.univ.filter fun i ↦ ev i < 0) := by
      ext i; simp
    have hflt2 : (Finset.univ.filter fun i ↦ -ev i < 0) =
        (Finset.univ.filter fun i ↦ 0 < ev i) := by
      ext i; simp
    rw [hflt1, hflt2]
    linarith [hsig_def, hsig_Ψ]

private lemma hessian_gamma_slice {n : ℕ} (u : sphere (0 : TimeVec n) 1) (c₀ : ℝ) (r₀ : ℝ) :
    let Φ_γ : SphereTangent n u → ℝ := fun ζ ↦ c₀ - r₀ * Real.sqrt (1 - ‖ζ‖ ^ 2)
    hessianDet Φ_γ 0 = r₀ ^ (n - 1) ∧
    hessianSignature Φ_γ 0 =
      if 0 < r₀ then ((n - 1 : ℕ) : ℤ) else if r₀ < 0 then -((n - 1 : ℕ) : ℤ) else 0 := by
  intro Φ_γ
  have hrad : ContDiffOn ℝ ∞ (fun ζ : SphereTangent n u ↦ Real.sqrt (1 - ‖ζ‖ ^ 2))
      (ball (0 : SphereTangent n u) 1) :=
    ContDiffOn.sqrt ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn) fun ζ hζ ↦ by
      rw [mem_ball_zero_iff] at hζ
      nlinarith [norm_nonneg ζ]
  have hcd : ContDiffAt ℝ 2 Φ_γ (0 : SphereTangent n u) :=
    (contDiffAt_const.sub (contDiffAt_const.mul
      ((hrad.contDiffAt (isOpen_ball.mem_nhds (by simp))).of_le (by simp))))
  have hfderiv2 : ∀ v w : SphereTangent n u,
      fderiv ℝ (fderiv ℝ Φ_γ) 0 v w = r₀ * ⟪v, w⟫_ℝ := by
    intro v w
    have hev : fderiv ℝ Φ_γ =ᶠ[𝓝 (0 : SphereTangent n u)]
        (-r₀) • fderiv ℝ (fun η : SphereTangent n u ↦ Real.sqrt (1 - ‖η‖ ^ 2)) := by
      filter_upwards [isOpen_ball.mem_nhds (by simp : (0 : SphereTangent n u) ∈ ball 0 1)] with
        ζ (hζ : dist ζ 0 < 1)
      rw [dist_zero_right] at hζ
      have hpos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
      have hd_rad : DifferentiableAt ℝ (fun η : SphereTangent n u ↦ Real.sqrt (1 - ‖η‖ ^ 2)) ζ := by
        have hsub : HasFDerivAt (fun η : SphereTangent n u ↦ 1 - ‖η‖ ^ 2)
            ((-2 : ℝ) • innerSL ℝ ζ) ζ := by
          simpa [sub_eq_add_neg, neg_smul] using (hasFDerivAt_norm_sq ζ).const_mul (-1 : ℝ)
        exact (hsub.sqrt hpos.ne').differentiableAt
      have h1 := (hasFDerivAt_const c₀ ζ).sub (HasFDerivAt.const_mul hd_rad.hasFDerivAt r₀)
      ext y
      change fderiv ℝ ((fun _ ↦ c₀) - fun η ↦ r₀ * Real.sqrt (1 - ‖η‖ ^ 2)) ζ y = _
      rw [h1.fderiv]
      simp
    have hdiff2 : DifferentiableAt ℝ
        (fderiv ℝ (fun η : SphereTangent n u ↦ Real.sqrt (1 - ‖η‖ ^ 2)))
        (0 : SphereTangent n u) :=
      ((ContDiffOn.fderiv_of_isOpen (m := 1) hrad isOpen_ball
        (by simp)).differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (by simp))
    rw [hev.fderiv_eq, (hdiff2.hasFDerivAt.const_smul (-r₀)).fderiv]
    simp only [smul_apply, fderiv2_sqrt_one_sub_norm_sq_zero v w, smul_eq_mul]
    ring
  let b := stdOrthonormalBasis ℝ (SphereTangent n u)
  let c : Fin (Module.finrank ℝ (SphereTangent n u)) → ℝ := fun _ ↦ r₀
  have hdiag : ∀ i j, fderiv ℝ (fderiv ℝ Φ_γ) 0 (b j) (b i) = if i = j then c i else 0 := by
    intro i j
    rw [hfderiv2]
    by_cases hij : i = j
    · subst hij; simp [c, b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 (Ne.symm hij)]
  refine ⟨?_, ?_⟩
  · rw [hessianDet_of_diagonal_basis b c hdiag, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, finrank_sphereTangent u]
  · rw [hessianSignature_of_diagonal_basis b hcd c hdiag]
    by_cases hr_pos : 0 < r₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_pos h)]
      have h1 : (Finset.univ.filter fun i : Fin (Module.finrank ℝ (SphereTangent n u)) ↦
          0 < c i) = Finset.univ := by ext i; simp [c, hr_pos]
      have h2 : (Finset.univ.filter fun i : Fin (Module.finrank ℝ (SphereTangent n u)) ↦
          c i < 0) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt, c]
        exact hr_pos.le
      rw [h1, h2, Finset.card_univ, Fintype.card_fin, finrank_sphereTangent u]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_pos)]
      by_cases hr_neg : r₀ < 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_neg h)]
        have h1 : (Finset.univ.filter fun i : Fin (Module.finrank ℝ (SphereTangent n u)) ↦
            0 < c i) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt, c]
          exact hr_neg.le
        have h2 : (Finset.univ.filter fun i : Fin (Module.finrank ℝ (SphereTangent n u)) ↦
            c i < 0) = Finset.univ := by ext i; simp [c, hr_neg]
        rw [h1, h2, Finset.card_univ, Fintype.card_fin, finrank_sphereTangent u]
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_neg)]
        have hr0 : r₀ = 0 := le_antisymm (not_lt.mp hr_pos) (not_lt.mp hr_neg)
        have h1 : (Finset.univ.filter fun i : Fin (Module.finrank ℝ (SphereTangent n u)) ↦
            0 < c i) = ∅ := by ext i; simp [c, hr0]
        have h2 : (Finset.univ.filter fun i : Fin (Module.finrank ℝ (SphereTangent n u)) ↦
            c i < 0) = ∅ := by ext i; simp [c, hr0]
        rw [h1, h2]
        simp

private lemma rpow_hessian_det_simplify {d n : ℕ} (hn : 1 ≤ n) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    (Real.sqrt a / m) ^ d * a * (m / Real.sqrt a) ^ (n - 1) =
      a ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) := by
  have hsq : Real.sqrt a = a ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow a
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  rw [hsq, ← Real.rpow_natCast (a ^ ((1 : ℝ) / 2) / m) d,
    ← Real.rpow_natCast (m / a ^ ((1 : ℝ) / 2)) (n - 1),
    Real.div_rpow (Real.rpow_nonneg ha.le _) hm.le,
    Real.div_rpow hm.le (Real.rpow_nonneg ha.le _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le, hn_cast]
  have ha_num : a ^ ((1 : ℝ) / 2 * (d : ℝ)) * a * (a ^ ((1 : ℝ) / 2 * ((n : ℝ) - 1)))⁻¹ =
      a ^ (((d : ℝ) - (n : ℝ) + 3) / 2) := by
    rw [← Real.rpow_neg ha.le,
      show a ^ ((1 : ℝ) / 2 * (d : ℝ)) * a = a ^ ((1 : ℝ) / 2 * (d : ℝ)) * a ^ (1 : ℝ) by
        rw [Real.rpow_one],
      ← Real.rpow_add ha, ← Real.rpow_add ha]
    congr 1
    ring
  have hm_den : (m ^ (d : ℝ))⁻¹ * m ^ ((n : ℝ) - 1) = (m ^ ((d : ℝ) - (n : ℝ) + 1))⁻¹ := by
    rw [← Real.rpow_neg hm.le, ← Real.rpow_neg hm.le, ← Real.rpow_add hm]
    congr 1
    ring
  calc a ^ ((1 : ℝ) / 2 * (d : ℝ)) / m ^ (d : ℝ) * a *
        (m ^ ((n : ℝ) - 1) / a ^ ((1 : ℝ) / 2 * ((n : ℝ) - 1)))
      = (a ^ ((1 : ℝ) / 2 * (d : ℝ)) * a * (a ^ ((1 : ℝ) / 2 * ((n : ℝ) - 1)))⁻¹) *
          ((m ^ (d : ℝ))⁻¹ * m ^ ((n : ℝ) - 1)) := by ring
    _ = a ^ (((d : ℝ) - (n : ℝ) + 3) / 2) * (m ^ ((d : ℝ) - (n : ℝ) + 1))⁻¹ := by
        rw [ha_num, hm_den]
    _ = a ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) := by
        rw [← div_eq_mul_inv]

private noncomputable def ofLpCLM (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂ :=
  (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).toContinuousLinearMap

/-- Invertibility, Hessian determinant magnitude, and signature at the forward-branch critical
point `(critXiMinus m θ, 0)` in chart `w` (`\label{Phi-deriv}`, lines 875–878 of `main.tex`). -/
theorem hessian_chartPhase_plus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) (w : sphere (0 : TimeVec n) 1) :
    let q₀ := WithLp.toLp 2 (critXiMinus m θ, (0 : SphereTangent n w))
    (fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w w)) q₀).IsInvertible ∧
    |hessianDet (chartPhaseLp m θ w w) q₀| =
      (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) ∧
    hessianSignature (chartPhaseLp m θ w w) q₀ = (n : ℤ) - 1 - (d : ℤ) := by
  intro q₀
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hopen : IsOpen ((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n w) 1) :=
    isOpen_univ.prod isOpen_ball
  have hmem0 : (critXiMinus m θ, (0 : SphereTangent n w)) ∈
      (univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n w) 1 :=
    ⟨mem_univ _, by simp⟩
  have hcd : ContDiffAt ℝ 2 (chartPhaseLp m θ w w) q₀ := by
    have hcd0 : ContDiffAt ℝ ∞ (chartPhase m θ w w) (critXiMinus m θ, (0 : SphereTangent n w)) :=
      (contDiffOn_chartPhase hm θ w w).contDiffAt (hopen.mem_nhds hmem0)
    exact (hcd0.of_le (by simp)).comp q₀
      (ofLpCLM (SpaceVec d) (SphereTangent n w)).contDiff.contDiffAt
  have hmix : ∀ (v : SpaceVec d) (η : SphereTangent n w),
      fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w w)) q₀
        (WithLp.toLp 2 (v, (0 : SphereTangent n w)))
        (WithLp.toLp 2 ((0 : SpaceVec d), η)) = 0 := by
    intro v η
    let g : SpaceVec d → ℝ := fun ξ ↦
      fderiv ℝ (chartPhaseLp m θ w w) (WithLp.toLp 2 (ξ, (0 : SphereTangent n w)))
        (WithLp.toLp 2 ((0 : SpaceVec d), η))
    have hg0 : g = 0 := by
      ext ξ
      have h0_lt : ‖(0 : SphereTangent n w)‖ < 1 := by simp
      have hd_lp : HasFDerivAt (chartPhaseLp m θ w w)
          ((fderiv ℝ (chartPhase m θ w w) (ξ, (0 : SphereTangent n w))).comp
            (ofLpCLM (SpaceVec d) (SphereTangent n w)))
          (WithLp.toLp 2 (ξ, (0 : SphereTangent n w))) :=
        ((hasFDerivAt_chartPhase hm θ w w ξ h0_lt).differentiableAt.hasFDerivAt).comp
          (WithLp.toLp 2 (ξ, (0 : SphereTangent n w)))
          (ofLpCLM (SpaceVec d) (SphereTangent n w)).hasFDerivAt
      dsimp only [g, Pi.zero_apply]
      rw [hd_lp.fderiv]
      change (fderiv ℝ (chartPhase m θ w w) (ξ, (0 : SphereTangent n w))) (0, η) = 0
      rw [fderiv_chartPhase_snd hm θ w w ξ h0_lt η]
      have hd_inner : HasFDerivAt (fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ)
          (innerSL ℝ (w : TimeVec n)) (sphereGraph w 0) :=
        (innerSL ℝ (w : TimeVec n)).hasFDerivAt
      have hd_comp := hd_inner.comp (0 : SphereTangent n w) (hasFDerivAt_sphereGraph w h0_lt)
      change -Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) *
        fderiv ℝ ((fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ) ∘ sphereGraph w) 0 η = 0
      rw [hd_comp.fderiv]
      simp [inner_unit_sphereTangent]
    let L : ℝ →L[ℝ] WithLp 2 (SpaceVec d × SphereTangent n w) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 (v, (0 : SphereTangent n w)))
    have hline : HasDerivAt (fun t : ℝ ↦ q₀ + L t)
        (WithLp.toLp 2 (v, (0 : SphereTangent n w))) 0 := by
      simpa [L] using (L.hasDerivAt (x := (0 : ℝ))).const_add q₀
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (chartPhaseLp m θ w w)) q₀ :=
      (ContDiffAt.fderiv_right (m := 1)
        ((((contDiffOn_chartPhase hm θ w w).contDiffAt (hopen.mem_nhds hmem0)).of_le
          (by simp : (1 + 1 : ℕ∞) ≤ ∞)).comp q₀
          (ofLpCLM (SpaceVec d) (SphereTangent n w)).contDiff.contDiffAt) (by simp))
    have hd1 : HasFDerivAt (fderiv ℝ (chartPhaseLp m θ w w))
        (fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w w)) q₀) q₀ :=
      (hcd1.differentiableAt (by simp)).hasFDerivAt
    have hd_eval : HasFDerivAt
        (fun p ↦ fderiv ℝ (chartPhaseLp m θ w w) p (WithLp.toLp 2 ((0 : SpaceVec d), η)))
        ((fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w w)) q₀).flip
          (WithLp.toLp 2 ((0 : SpaceVec d), η))) (q₀ + L 0) := by
      simpa [L] using hd1.clm_apply (hasFDerivAt_const (WithLp.toLp 2 ((0 : SpaceVec d), η)) q₀)
    have hcomp := hd_eval.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ ↦ fderiv ℝ (chartPhaseLp m θ w w) (q₀ + L t)
        (WithLp.toLp 2 ((0 : SpaceVec d), η))) _ 0 at hcomp
    have hfun_eq : (fun t : ℝ ↦ fderiv ℝ (chartPhaseLp m θ w w) (q₀ + L t)
        (WithLp.toLp 2 ((0 : SpaceVec d), η))) = fun _ ↦ (0 : ℝ) := by
      ext t
      have hpt : q₀ + L t = WithLp.toLp 2 (critXiMinus m θ + t • v, (0 : SphereTangent n w)) := by
        apply WithLp.ofLp_injective
        ext <;> simp [q₀, L]
      rw [hpt]
      exact congrFun hg0 (critXiMinus m θ + t • v)
    rw [hfun_eq] at hcomp
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hcomp).symm
  have hslice_fst : (fun u : SpaceVec d ↦ chartPhaseLp m θ w w (WithLp.toLp 2 (u, 0))) =
      fun η ↦ ⟪θ, η⟫_ℝ - Real.sqrt (‖η‖ ^ 2 + m ^ 2) := by
    ext η
    dsimp [chartPhaseLp, chartPhase]
    rw [inner_sphereGraph_self]
    simp
  have hslice_snd : (fun v : SphereTangent n w ↦
      chartPhaseLp m θ w w (WithLp.toLp 2 (critXiMinus m θ, v))) =
      fun ζ ↦ ⟪θ, critXiMinus m θ⟫_ℝ -
        (m / Real.sqrt (1 - ‖θ‖ ^ 2)) * Real.sqrt (1 - ‖ζ‖ ^ 2) := by
    ext ζ
    dsimp [chartPhaseLp, chartPhase]
    rw [inner_sphereGraph_self, sqrt_critXiMinus_sq_add_m_sq hm hθ, Submodule.norm_coe]
    ring
  obtain ⟨_, hdet_ξ, hsig_ξ⟩ := hessian_xi_slice_plus hm hθ
  obtain ⟨hdet_γ, hsig_γ⟩ := hessian_gamma_slice w ⟪θ, critXiMinus m θ⟫_ℝ
    (m / Real.sqrt (1 - ‖θ‖ ^ 2))
  have hdet_prod := hessianDet_prod_of_mixed_zero hcd hmix
  have hsig_prod := hessianSignature_prod_of_mixed_zero hcd hmix
  rw [hslice_fst, hslice_snd] at hdet_prod hsig_prod
  rw [hdet_ξ, hdet_γ] at hdet_prod
  have hr_pos : 0 < m / Real.sqrt (1 - ‖θ‖ ^ 2) := by positivity
  rw [hsig_ξ, hsig_γ, ite_eq_left_iff.mpr (by intro h; linarith)] at hsig_prod
  have habs_det : |hessianDet (chartPhaseLp m θ w w) q₀| =
      (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) := by
    rw [hdet_prod, abs_mul, abs_mul, abs_pow, abs_neg,
      abs_of_pos (by positivity : 0 < Real.sqrt (1 - ‖θ‖ ^ 2) / m),
      abs_of_pos h1, abs_pow,
      abs_of_pos (by positivity : 0 < m / Real.sqrt (1 - ‖θ‖ ^ 2))]
    exact rpow_hessian_det_simplify hn hm h1
  have hdet_ne : hessianDet (chartPhaseLp m θ w w) q₀ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs_det
    have hrhs_pos : 0 < (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
        m ^ ((d : ℝ) - (n : ℝ) + 1) := by positivity
    linarith
  refine ⟨isInvertible_hessian_of_det_ne_zero hcd hdet_ne, habs_det, ?_⟩
  rw [hsig_prod, Nat.cast_sub hn]
  ring

/-- Invertibility, Hessian determinant magnitude, and signature at the backward-branch critical
point `(critXiPlus m θ, 0)` in chart `-w` (`\label{Phi-deriv2}`, lines 924–927 of `main.tex`). -/
theorem hessian_chartPhase_minus {d n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 0 < m)
    {θ : SpaceVec d} (hθ : ‖θ‖ < 1) (w : sphere (0 : TimeVec n) 1) :
    let q₀ := WithLp.toLp 2 (critXiPlus m θ, (0 : SphereTangent n (-w)))
    (fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w (-w))) q₀).IsInvertible ∧
    |hessianDet (chartPhaseLp m θ w (-w)) q₀| =
      (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) ∧
    hessianSignature (chartPhaseLp m θ w (-w)) q₀ = (d : ℤ) - (n : ℤ) + 1 := by
  intro q₀
  have h1 : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hopen : IsOpen ((univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n (-w)) 1) :=
    isOpen_univ.prod isOpen_ball
  have hmem0 : (critXiPlus m θ, (0 : SphereTangent n (-w))) ∈
      (univ : Set (SpaceVec d)) ×ˢ ball (0 : SphereTangent n (-w)) 1 :=
    ⟨mem_univ _, by simp⟩
  have hcd : ContDiffAt ℝ 2 (chartPhaseLp m θ w (-w)) q₀ := by
    have hcd0 : ContDiffAt ℝ ∞ (chartPhase m θ w (-w))
        (critXiPlus m θ, (0 : SphereTangent n (-w))) :=
      (contDiffOn_chartPhase hm θ w (-w)).contDiffAt (hopen.mem_nhds hmem0)
    exact (hcd0.of_le (by simp)).comp q₀
      (ofLpCLM (SpaceVec d) (SphereTangent n (-w))).contDiff.contDiffAt
  have hmix : ∀ (v : SpaceVec d) (η : SphereTangent n (-w)),
      fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w (-w))) q₀
        (WithLp.toLp 2 (v, (0 : SphereTangent n (-w))))
        (WithLp.toLp 2 ((0 : SpaceVec d), η)) = 0 := by
    intro v η
    let g : SpaceVec d → ℝ := fun ξ ↦
      fderiv ℝ (chartPhaseLp m θ w (-w)) (WithLp.toLp 2 (ξ, (0 : SphereTangent n (-w))))
        (WithLp.toLp 2 ((0 : SpaceVec d), η))
    have hg0 : g = 0 := by
      ext ξ
      have h0_lt : ‖(0 : SphereTangent n (-w))‖ < 1 := by simp
      have hd_lp : HasFDerivAt (chartPhaseLp m θ w (-w))
          ((fderiv ℝ (chartPhase m θ w (-w)) (ξ, (0 : SphereTangent n (-w)))).comp
            (ofLpCLM (SpaceVec d) (SphereTangent n (-w))))
          (WithLp.toLp 2 (ξ, (0 : SphereTangent n (-w)))) :=
        ((hasFDerivAt_chartPhase hm θ w (-w) ξ h0_lt).differentiableAt.hasFDerivAt).comp
          (WithLp.toLp 2 (ξ, (0 : SphereTangent n (-w))))
          (ofLpCLM (SpaceVec d) (SphereTangent n (-w))).hasFDerivAt
      dsimp only [g, Pi.zero_apply]
      rw [hd_lp.fderiv]
      change (fderiv ℝ (chartPhase m θ w (-w)) (ξ, (0 : SphereTangent n (-w)))) (0, η) = 0
      rw [fderiv_chartPhase_snd hm θ w (-w) ξ h0_lt η]
      have hd_inner : HasFDerivAt (fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ)
          (innerSL ℝ (w : TimeVec n)) (sphereGraph (-w) 0) :=
        (innerSL ℝ (w : TimeVec n)).hasFDerivAt
      have hd_comp := hd_inner.comp (0 : SphereTangent n (-w))
        (hasFDerivAt_sphereGraph (-w) h0_lt)
      change -Real.sqrt (‖ξ‖ ^ 2 + m ^ 2) *
        fderiv ℝ ((fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ) ∘ sphereGraph (-w)) 0 η = 0
      rw [hd_comp.fderiv]
      have horth : ⟪(w : TimeVec n), (η : TimeVec n)⟫_ℝ = 0 := by
        have h := inner_unit_sphereTangent (-w) η
        rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
          inner_neg_left, neg_eq_zero] at h
        exact h
      simp [horth]
    let L : ℝ →L[ℝ] WithLp 2 (SpaceVec d × SphereTangent n (-w)) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 (v, (0 : SphereTangent n (-w))))
    have hline : HasDerivAt (fun t : ℝ ↦ q₀ + L t)
        (WithLp.toLp 2 (v, (0 : SphereTangent n (-w)))) 0 := by
      simpa [L] using (L.hasDerivAt (x := (0 : ℝ))).const_add q₀
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (chartPhaseLp m θ w (-w))) q₀ :=
      (ContDiffAt.fderiv_right (m := 1)
        ((((contDiffOn_chartPhase hm θ w (-w)).contDiffAt (hopen.mem_nhds hmem0)).of_le
          (by simp : (1 + 1 : ℕ∞) ≤ ∞)).comp q₀
          (ofLpCLM (SpaceVec d) (SphereTangent n (-w))).contDiff.contDiffAt) (by simp))
    have hd1 : HasFDerivAt (fderiv ℝ (chartPhaseLp m θ w (-w)))
        (fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w (-w))) q₀) q₀ :=
      (hcd1.differentiableAt (by simp)).hasFDerivAt
    have hd_eval : HasFDerivAt
        (fun p ↦ fderiv ℝ (chartPhaseLp m θ w (-w)) p (WithLp.toLp 2 ((0 : SpaceVec d), η)))
        ((fderiv ℝ (fderiv ℝ (chartPhaseLp m θ w (-w))) q₀).flip
          (WithLp.toLp 2 ((0 : SpaceVec d), η))) (q₀ + L 0) := by
      simpa [L] using hd1.clm_apply (hasFDerivAt_const (WithLp.toLp 2 ((0 : SpaceVec d), η)) q₀)
    have hcomp := hd_eval.comp_hasDerivAt 0 hline
    change HasDerivAt (fun t : ℝ ↦ fderiv ℝ (chartPhaseLp m θ w (-w)) (q₀ + L t)
        (WithLp.toLp 2 ((0 : SpaceVec d), η))) _ 0 at hcomp
    have hfun_eq : (fun t : ℝ ↦ fderiv ℝ (chartPhaseLp m θ w (-w)) (q₀ + L t)
        (WithLp.toLp 2 ((0 : SpaceVec d), η))) = fun _ ↦ (0 : ℝ) := by
      ext t
      have hpt : q₀ + L t = WithLp.toLp 2 (critXiPlus m θ + t • v,
          (0 : SphereTangent n (-w))) := by
        apply WithLp.ofLp_injective
        ext <;> simp [q₀, L]
      rw [hpt]
      exact congrFun hg0 (critXiPlus m θ + t • v)
    rw [hfun_eq] at hcomp
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hcomp).symm
  have hslice_fst : (fun u : SpaceVec d ↦ chartPhaseLp m θ w (-w) (WithLp.toLp 2 (u, 0))) =
      fun η ↦ ⟪θ, η⟫_ℝ + Real.sqrt (‖η‖ ^ 2 + m ^ 2) := by
    ext η
    dsimp only [chartPhaseLp, chartPhase]
    rw [sphereGraph_def]
    simp [inner_neg_right, norm_eq_of_mem_sphere]
  have hslice_snd : (fun v : SphereTangent n (-w) ↦
      chartPhaseLp m θ w (-w) (WithLp.toLp 2 (critXiPlus m θ, v))) =
      fun ζ ↦ ⟪θ, critXiPlus m θ⟫_ℝ -
        (-(m / Real.sqrt (1 - ‖θ‖ ^ 2))) * Real.sqrt (1 - ‖ζ‖ ^ 2) := by
    ext ζ
    dsimp [chartPhaseLp, chartPhase]
    have hinner : ⟪(w : TimeVec n), sphereGraph (-w) ζ⟫_ℝ = -Real.sqrt (1 - ‖ζ‖ ^ 2) := by
      have h := inner_sphereGraph_self (-w) ζ
      rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
        inner_neg_left] at h
      linarith
    rw [hinner, sqrt_critXiPlus_sq_add_m_sq hm hθ, Submodule.norm_coe]
    ring
  obtain ⟨hdet_ξ, hsig_ξ⟩ := hessian_xi_slice_minus hm hθ
  obtain ⟨hdet_γ, hsig_γ⟩ := hessian_gamma_slice (-w) ⟪θ, critXiPlus m θ⟫_ℝ
    (-(m / Real.sqrt (1 - ‖θ‖ ^ 2)))
  have hdet_prod := hessianDet_prod_of_mixed_zero hcd hmix
  have hsig_prod := hessianSignature_prod_of_mixed_zero hcd hmix
  rw [hslice_fst, hslice_snd] at hdet_prod hsig_prod
  rw [hdet_ξ, hdet_γ] at hdet_prod
  have hr_neg : -(m / Real.sqrt (1 - ‖θ‖ ^ 2)) < 0 := neg_lt_zero.mpr (by positivity)
  rw [hsig_ξ, hsig_γ, ite_eq_right_iff.mpr (by intro h; linarith),
    ite_eq_left_iff.mpr (by intro h; exact absurd hr_neg h)] at hsig_prod
  have habs_det : |hessianDet (chartPhaseLp m θ w (-w)) q₀| =
      (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) / m ^ ((d : ℝ) - (n : ℝ) + 1) := by
    rw [hdet_prod, abs_mul, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < Real.sqrt (1 - ‖θ‖ ^ 2) / m),
      abs_of_pos h1, abs_pow, abs_neg,
      abs_of_pos (by positivity : 0 < m / Real.sqrt (1 - ‖θ‖ ^ 2))]
    exact rpow_hessian_det_simplify hn hm h1
  have hdet_ne : hessianDet (chartPhaseLp m θ w (-w)) q₀ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs_det
    have hrhs_pos : 0 < (1 - ‖θ‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) + 3) / 2) /
        m ^ ((d : ℝ) - (n : ℝ) + 1) := by positivity
    linarith
  refine ⟨isInvertible_hessian_of_det_ne_zero hcd hdet_ne, habs_det, ?_⟩
  rw [hsig_prod, Nat.cast_sub hn]
  ring

end PhaseHessianComputations

end Papers.arxiv_2210_17413
