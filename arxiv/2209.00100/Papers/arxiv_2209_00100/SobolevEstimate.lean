module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100,
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemCompactness

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Fractional Sobolev Regularity (Appendix B)

This file formalizes Appendix B of Jabin and Perthame,
*"Collective motion driven by nutrient consumption"* (`arXiv:2209.00100`), establishing
uniform-in-$\varepsilon$ fractional $W^{\theta, 1}_{\mathrm{loc}}$ regularity for
$w_\varepsilon = \ln v_\varepsilon$ and $v_\varepsilon$ on $(0, T) \times (-R, R)$:
$$\sup_{0 < |h| \le 1} \int_0^T \int_{-R}^R \frac{|v_\varepsilon(t, x + h) - v_\varepsilon(t, x)|}
{|h|^\theta}\,dx\,dt \le C_{T, R}.$$

## Main declarations

- `IsCrossingLevelBound` and `not_globalCrossingLevelBound_of_initAssump`: the unlocalized
  global level-set condition
  $|\{x \in \mathbb{R} : |v^0(x) - \mu| \le \delta\}| \le C\,\delta^\kappa$ for all $\delta > 0$
  fails under any `IsFullInitAssump` (taking $\delta = e^{C_0} + \mu + 1$).
- `IsLocalCrossingLevelBound` and `isLocalCrossingLevelBound_iff`: localized bounded-scale
  level-set measure condition on $[-R, R]$ for $0 < \delta \le 1$.
- `sobolevRegimeOmegaNeg`, `sobolevRegimeOmegaPos`, `sobolevRegimeOmegaZero`, and
  `sobolevRegimeSets_cover`: the paper's three-way phase decomposition $\Omega_- \cup \Omega_+
  \cup \Omega_0$ of $[0, T] \times [-R, R]$.
- `IsSmoothHopfColeSol.uniform_fractional_sobolev_w_unconditional`,
  `IsSmoothHopfColeSol.uniform_fractional_sobolev_v_unconditional`, and
  `IsDiffSol.uniform_fractional_sobolev_v_of_initAssump`: uniform $W^{\theta, 1}$ estimates for
  all $0 \le \theta \le 1/3$ derived directly from the uniform spatial $BV$ bound `\eqref{BVPhi}`
  (`IsSmoothHopfColeSol.integral_abs_phiAux_shift_x_le`) and the global cubic coercivity of
  $\Phi_\varepsilon(x, \cdot)$ (`abs_sub_cube_le_abs_phiAux_sub`), without `IsBranchC2Assump`.
- `crossLevelWitnessV0` and `exists_localCrossingLevelBound_witness`: concrete non-degenerate
  initial data witnessing `IsFullInitAssump`, `IsLocalCrossingLevelBound`, and global
  `IsSmoothHopfColeSol` existence.
- `entropyQTilde_sub_log_mu_bounds`, `entropyQTilde_sub_log_mu_left_bounds`, and
  `exists_counterexample_linear_crossing_gap`: sharp quadratic behavior of
  $\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(\ln\mu)$ at $w = \ln\mu$, refuting the
  `.tex:655-657` linear lower bound (`O(|h|^{2\alpha})` rather than `|h|^\alpha / C`).

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Appendix B (`\label{ap:sobolev}`, lines 619--725).

## Formalization notes

- Line 630 writes the level-set crossing condition `\eqref{v=mu}` globally on $\mathbb{R}$ for all
  $\delta > 0$; `not_globalCrossingLevelBound_of_initAssump` refutes this global form under
  `IsFullInitAssump` and `IsLocalCrossingLevelBound` / `exists_localCrossingLevelBound_witness`
  provide the repaired localized version, while the uniform $W^{\theta,1}_{\mathrm{loc}}$
  estimates (`0 \le \theta \le 1/3`) hold unconditionally without `\eqref{v=mu}`.
- Lines 655--657 assert $|\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(w^0)| \ge |h|^\alpha / C$
  when $w \le w^0_- - |h|^\alpha$; `exists_counterexample_linear_crossing_gap` refutes this
  near $w^0 = \ln \mu$ where the gap is quadratic $O(|h|^{2\alpha})$
  (`entropyQTilde_sub_log_mu_left_bounds`), and the unconditional $0 \le \theta \le 1/3$ proof
  bypasses the linear gap via `abs_sub_cube_le_abs_phiAux_sub`.
-/

public section

namespace Papers.arxiv_2209_00100

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-! ### Crossing level-set condition (`\eqref{v=mu}`) and regime decomposition -/

/-- Level-set measure bound (`\eqref{v=mu}`): for constants $C > 0$ and $\kappa > 0$,
$|\{x \in \mathbb{R} : |v^0(x) - \mu| \le \delta\}| \le C\,\delta^\kappa$ for every $\delta > 0$. -/
def IsCrossingLevelBound (v₀ : ℝ → ℝ) (μ C κ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → volume {x : ℝ | |v₀ x - μ| ≤ δ} ≤ ENNReal.ofReal (C * δ ^ κ)

/-- Definitional equivalence for `IsCrossingLevelBound`. -/
lemma isCrossingLevelBound_iff (v₀ : ℝ → ℝ) (μ C κ : ℝ) :
    IsCrossingLevelBound v₀ μ C κ ↔
      ∀ δ : ℝ, 0 < δ → volume {x : ℝ | |v₀ x - μ| ≤ δ} ≤ ENNReal.ofReal (C * δ ^ κ) :=
  Iff.rfl

/-- Case-1 refutation of the unlocalized global level-set condition `IsCrossingLevelBound`:
under `IsFullInitAssump ε μ C₀ u₀ v₀`, $0 < v^0(x) \le e^{C_0}$ everywhere on $\mathbb{R}$, so
taking $\delta = e^{C_0} + \mu + 1 > 0$ makes $\{x \in \mathbb{R} : |v^0(x) - \mu| \le \delta\} =
\mathbb{R}$, contradicting finite measure $\mathrm{ENNReal.ofReal}(C\,\delta^\kappa) < \top$. -/
theorem not_globalCrossingLevelBound_of_initAssump {ε μ C₀ C κ : ℝ}
    {u₀ v₀ : ℝ → ℝ} (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) :
    ¬ IsCrossingLevelBound v₀ μ C κ := by
  intro hCross
  obtain ⟨_, hμ, _, _, _, _, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  set δ : ℝ := Real.exp C₀ + μ + 1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have huniv : {x : ℝ | |v₀ x - μ| ≤ δ} = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hv_pos : 0 < v₀ x := hv₀_pos x
    have hw_le : Real.log (v₀ x) ≤ C₀ := by
      have habs : |Real.log (v₀ x)| ≤ C₀ := by
        linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
      exact (abs_le.mp habs).2
    have hv_le : v₀ x ≤ Real.exp C₀ := by
      rw [← Real.exp_log hv_pos]
      exact Real.exp_le_exp.mpr hw_le
    simp only [mem_ofPred_eq, abs_le]
    refine ⟨by dsimp only [δ]; linarith, by dsimp only [δ]; linarith⟩
  have hle := hCross δ hδ_pos
  rw [huniv, Real.volume_univ] at hle
  exact (lt_irrefl (⊤ : ENNReal)) (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)

/-- Repaired localized bounded-scale level-set measure condition (`\eqref{v=mu}` on $[-R, R]$
for $0 < \delta \le 1$):
$|\{x \in [-R, R] : |v^0(x) - \mu| \le \delta\}| \le C\,\delta^\kappa$. -/
def IsLocalCrossingLevelBound (R : ℝ) (v₀ : ℝ → ℝ) (μ C κ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    volume {x : ℝ | x ∈ Icc (-R) R ∧ |v₀ x - μ| ≤ δ} ≤ ENNReal.ofReal (C * δ ^ κ)

/-- Definitional equivalence for `IsLocalCrossingLevelBound`. -/
lemma isLocalCrossingLevelBound_iff (R : ℝ) (v₀ : ℝ → ℝ) (μ C κ : ℝ) :
    IsLocalCrossingLevelBound R v₀ μ C κ ↔
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        volume {x : ℝ | x ∈ Icc (-R) R ∧ |v₀ x - μ| ≤ δ} ≤ ENNReal.ofReal (C * δ ^ κ) :=
  Iff.rfl

/-- Lower-branch regime $\Omega_-$ in Appendix B:
$\{(t, x) \in [0, T] \times [-R, R] : w^0_- - |h|^\alpha \le w_\varepsilon(t, x) \le
\ln\mu - |h|^{\alpha/2}\}$. -/
def sobolevRegimeOmegaNeg (μ : ℝ) (v₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (T R h α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc (-R) R ∧
    branchNegOf μ (Real.log (v₀ p.2)) - |h| ^ α ≤ fullLogV v p.1 p.2 ∧
    fullLogV v p.1 p.2 ≤ Real.log μ - |h| ^ (α / 2)}

/-- Upper-branch regime $\Omega_+$ in Appendix B:
$\{(t, x) \in [0, T] \times [-R, R] : w_\varepsilon(t, x) \ge \ln\mu + |h|^{\alpha/2}\}$. -/
def sobolevRegimeOmegaPos (μ : ℝ) (v : ℝ → ℝ → ℝ) (T R h α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc (-R) R ∧
    Real.log μ + |h| ^ (α / 2) ≤ fullLogV v p.1 p.2}

/-- Transition/outer regime $\Omega_0$ in Appendix B:
points in $[0, T] \times [-R, R]$ where either
$\ln\mu - |h|^{\alpha/2} \le w_\varepsilon(t, x) \le \ln\mu + |h|^{\alpha/2}$ or
$w_\varepsilon(t, x) \le w^0_- - |h|^\alpha$. -/
def sobolevRegimeOmegaZero (μ : ℝ) (v₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (T R h α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc (-R) R ∧
    ((Real.log μ - |h| ^ (α / 2) ≤ fullLogV v p.1 p.2 ∧
        fullLogV v p.1 p.2 ≤ Real.log μ + |h| ^ (α / 2)) ∨
      fullLogV v p.1 p.2 ≤ branchNegOf μ (Real.log (v₀ p.2)) - |h| ^ α)}

/-- The three Appendix B phase regions $\Omega_-$, $\Omega_+$, and $\Omega_0$ cover
$[0, T] \times [-R, R]$. -/
lemma sobolevRegimeSets_cover (μ : ℝ) (v₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (T R h α : ℝ) :
    Icc 0 T ×ˢ Icc (-R) R ⊆
      sobolevRegimeOmegaNeg μ v₀ v T R h α ∪
      sobolevRegimeOmegaPos μ v T R h α ∪
      sobolevRegimeOmegaZero μ v₀ v T R h α := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  by_cases hhi : Real.log μ + |h| ^ (α / 2) ≤ fullLogV v t x
  · exact Or.inl (Or.inr ⟨ht, hx, hhi⟩)
  · by_cases hmid : Real.log μ - |h| ^ (α / 2) ≤ fullLogV v t x
    · exact Or.inr ⟨ht, hx, Or.inl ⟨hmid, (not_le.mp hhi).le⟩⟩
    · by_cases hlo : branchNegOf μ (Real.log (v₀ x)) - |h| ^ α ≤ fullLogV v t x
      · exact Or.inl (Or.inl ⟨ht, hx, hlo, (not_le.mp hmid).le⟩)
      · exact Or.inr ⟨ht, hx, Or.inr (not_le.mp hlo).le⟩

/-! ### Elementary fractional-power and cubic Young inequalities -/

/-- Cube of the $1/3$ real power: $(r^{1/3})^3 = r$ for $r \ge 0$. -/
lemma rpow_one_third_cubed {r : ℝ} (hr : 0 ≤ r) : (r ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num

/-- Cubic Young inequality: $a \le \frac{a^3}{3\eta^2} + \frac{2}{3}\eta$ for $a \ge 0$ and
$\eta > 0$. -/
lemma young_cube_bound {a η : ℝ} (ha : 0 ≤ a) (hη : 0 < η) :
    a ≤ a ^ 3 / (3 * η ^ 2) + (2 / 3) * η := by
  have hsq : 0 ≤ (a - η) ^ 2 * (a + 2 * η) := mul_nonneg (sq_nonneg _) (by linarith)
  have hpoly : 3 * a * η ^ 2 ≤ a ^ 3 + 2 * η ^ 3 := by nlinarith
  have hden : 0 < 3 * η ^ 2 := by positivity
  calc a = (3 * a * η ^ 2) / (3 * η ^ 2) := by field_simp [hη.ne']
    _ ≤ (a ^ 3 + 2 * η ^ 3) / (3 * η ^ 2) := div_le_div_of_nonneg_right hpoly hden.le
    _ = a ^ 3 / (3 * η ^ 2) + (2 / 3) * η := by field_simp [hη.ne']

/-- Monotonicity bounds $r^{1/3} \le r^\theta \le 1$ for $0 < r \le 1$ and
$0 \le \theta \le 1/3$. -/
lemma rpow_shift_sandwich {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ (1 : ℝ) / 3) :
    r ^ ((1 : ℝ) / 3) ≤ r ^ θ ∧ r ^ θ ≤ 1 :=
  ⟨Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hθ, Real.rpow_le_one hr0.le hr1 hθ0⟩

/-! ### Unconditional uniform $W^{\theta, 1}_{\mathrm{loc}}$ estimates for $0 \le \theta \le 1/3$ -/

/-- Explicit uniform $W^{\theta, 1}((0, T) \times (-R, R))$ constant for $w_\varepsilon =
\ln v_\varepsilon$ in Appendix B. -/
def sobolevUnifWBound (μ C₀ T R : ℝ) : ℝ :=
  let R₁ : ℝ := R + 1
  let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  let M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  let L_φ : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
  let B_T_unif : ℝ := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
  let C_grad : ℝ := C₀ + L_φ * B_T_unif
  let C_x : ℝ := M₁ * (Real.exp C₀ + μ) * C₀
  let CR : ℝ := entropyNegExplicitBound μ C₀ (2 * R₁)
  let K_ent : ℝ := 12 * R₁ * B_T_unif + T * (60 * (C₀ + M₁) / R₁) + 6 * T * CR + 1
  let K_bv : ℝ := 2 * R₁ * T * C_x + C_grad * K_ent + 1
  let C_cub : ℝ := 128 * Real.exp M₁
  (C_cub / 3) * K_bv + 2 * R * T * ((C_cub * C_x + 2) / 3)

private lemma fullLogV_abs_le_M1 {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |fullLogV v t x| ≤ max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ) := by
  obtain ⟨hε, hμ, _, _, _, hu₀_bd, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hlo := (h.1.fullLogV_lower_bound hε1 hAssump t ht x).1
  have hhi := (h.1.1.fullLogV_le_branchPosOf hε hμ (fun z ↦ (hu₀_bd z).1.le) hv₀_pos ht x).1
  have hw₀_le : Real.log (v₀ x) ≤ C₀ := by
    have habs : |Real.log (v₀ x)| ≤ C₀ := by
      linarith [hw₀_bd x, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) x)]
    exact (abs_le.mp habs).2
  rw [abs_le]
  exact ⟨by linarith,
    by linarith [hhi, hw₀_le, le_max_left C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)]⟩

private lemma intervalIntegrable_slice_of_continuousOn {f : ℝ × ℝ → ℝ} {T R : ℝ}
    (hT : 0 ≤ T) (hR : -R ≤ R) (hf : ContinuousOn f (Icc 0 T ×ˢ Icc (-R) R)) :
    IntervalIntegrable (fun t ↦ ∫ x in (-R)..R, f (t, x)) volume 0 T := by
  have h_int2 : IntegrableOn f (Ioc 0 T ×ˢ Ioc (-R) R) volume :=
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_int2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact Integrable.congr h_int2.integral_prod_left (ae_of_all _ fun t ↦ by
    dsimp only
    rw [intervalIntegral.integral_of_le hR])

private lemma continuousOn_shift_abs_div {f : ℝ × ℝ → ℝ} {T R h_shift d : ℝ}
    (hf : ContinuousOn f (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ |f (p.1, p.2 + h_shift) - f p| / d)
      (Icc 0 T ×ˢ Icc (-R) R) :=
  (((hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    (s := Icc 0 T ×ˢ Icc (-R) R) fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩).sub
    (hf.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))).abs).div_const d

private lemma intervalIntegrable_x_of_continuousOn {f : ℝ × ℝ → ℝ} {T R t : ℝ}
    (hR : -R ≤ R) (ht : t ∈ Icc (0 : ℝ) T) (hf : ContinuousOn f (Icc 0 T ×ˢ Icc (-R) R)) :
    IntervalIntegrable (fun x ↦ f (t, x)) volume (-R) R :=
  (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    (s := Icc (-R) R) fun _ hx ↦ ⟨ht, hx⟩).intervalIntegrable_of_Icc hR

/-- Uniform fractional $W^{\theta, 1}((0, T) \times (-R, R))$ bound on $w_\varepsilon =
\ln v_\varepsilon$ for all $0 \le \theta \le 1/3$, $0 < \varepsilon \le 1$, and
$0 < |h| \le 1$. -/
theorem IsSmoothHopfColeSol.uniform_fractional_sobolev_w_unconditional {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {T R h_shift θ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hh0 : 0 < |h_shift|) (hh1 : |h_shift| ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (1 : ℝ) / 3) :
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |fullLogV v t (x + h_shift) - fullLogV v t x| / |h_shift| ^ θ) ≤
    sobolevUnifWBound μ C₀ T R := by
  dsimp only [sobolevUnifWBound]
  set R₁ : ℝ := R + 1
  set B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  set M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  set L_φ : ℝ := Real.sqrt (C₀ + C₀ ^ 2 + Real.exp C₀ + μ)
  set B_T_unif : ℝ := C₀ + max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)
  set C_grad : ℝ := C₀ + L_φ * B_T_unif
  set C_x : ℝ := M₁ * (Real.exp C₀ + μ) * C₀
  set CR : ℝ := entropyNegExplicitBound μ C₀ (2 * R₁)
  set K_ent : ℝ := 12 * R₁ * B_T_unif + T * (60 * (C₀ + M₁) / R₁) + 6 * T * CR + 1
  set K_bv : ℝ := 2 * R₁ * T * C_x + C_grad * K_ent + 1
  set C_cub : ℝ := 128 * Real.exp M₁
  obtain ⟨_, hμ, hC₀, _, hv₀_c2, _, _, _, hv₀_pos, _, _, _, _, hw₀_bd⟩ := id hAssump
  have hM₁_nn : 0 ≤ M₁ := hC₀.le.trans (le_max_left _ _)
  have hL_φ_nn : 0 ≤ L_φ := Real.sqrt_nonneg _
  have hB_T_nn : 0 ≤ B_T_unif := by dsimp only [B_T_unif]; positivity
  have hC_grad_nn : 0 ≤ C_grad := by dsimp only [C_grad]; positivity
  have hC_x_nn : 0 ≤ C_x := by dsimp only [C_x]; positivity
  have hC_cub_nn : 0 ≤ C_cub := by dsimp only [C_cub]; positivity
  let w₀ : ℝ → ℝ := fun x ↦ Real.log (v₀ x)
  let Φ : ℝ → ℝ → ℝ := fun t x ↦ phiAux μ w₀ x (fullLogV v t x)
  have hw_bd : ∀ t ≥ 0, ∀ x, |fullLogV v t x| ≤ M₁ :=
    fun t ht x ↦ fullLogV_abs_le_M1 hε1 h hAssump ht x
  have hQw₀_lip : ∀ y₁ y₂ : ℝ,
      |entropyQTilde μ (w₀ y₁) - entropyQTilde μ (w₀ y₂)| ≤ (Real.exp C₀ + μ) * C₀ * |y₁ - y₂| :=
    fun y₁ y₂ ↦ by
      have hw₀_diff : Differentiable ℝ w₀ := fun x ↦
        (Real.hasDerivAt_log (hv₀_pos x).ne').differentiableAt.comp x
          (hv₀_c2.differentiable (by norm_num)).differentiableAt
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := (Real.exp C₀ + μ) * C₀)
        (fun z _ ↦ ((hasDerivAt_entropyQTilde μ (w₀ z)).comp z
          hw₀_diff.differentiableAt.hasDerivAt).differentiableAt)
        (fun z _ ↦ by
          have hd := ((hasDerivAt_entropyQTilde μ (w₀ z)).comp z
            hw₀_diff.differentiableAt.hasDerivAt).deriv
          rw [Real.norm_eq_abs, hd, abs_mul]
          have hw₀_a : |w₀ z| ≤ C₀ := by
            linarith [hw₀_bd z, abs_nonneg (deriv (fun y ↦ Real.log (v₀ y)) z)]
          have hdw₀_a : |deriv w₀ z| ≤ C₀ := by
            linarith [hw₀_bd z, abs_nonneg (Real.log (v₀ z))]
          have h1 : |Real.exp (w₀ z) - μ| ≤ Real.exp C₀ + μ := by
            calc |Real.exp (w₀ z) - μ| ≤ |Real.exp (w₀ z)| + |μ| := abs_sub _ _
              _ ≤ Real.exp C₀ + μ := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos hμ]
                  exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hw₀_a).2) le_rfl
          exact mul_le_mul h1 hdw₀_a (abs_nonneg _) (by positivity))
        (convex_segment y₁ y₂) (right_mem_segment ℝ y₁ y₂) (left_mem_segment ℝ y₁ y₂)
      simpa [Real.norm_eq_abs] using hmvt
  let η : ℝ := |h_shift| ^ ((1 : ℝ) / 3)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hh0 _
  have hη3 : η ^ 3 = |h_shift| := rpow_one_third_cubed hh0.le
  have hη_sand := rpow_shift_sandwich hh0 hh1 hθ0 hθ1
  have hη_ratio : η / |h_shift| ^ θ ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hh0 θ)).mpr hη_sand.1
  have hden_pos : 0 < 3 * η ^ 2 * |h_shift| ^ θ := by positivity
  have hinv_le : 1 / (3 * η ^ 2 * |h_shift| ^ θ) ≤ 1 / (3 * |h_shift|) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : η ≤ |h_shift| ^ θ := by
      have := mul_le_mul_of_nonneg_right hη_ratio (Real.rpow_nonneg hh0.le θ)
      rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hh0 θ).ne', one_mul] at this
    calc 1 * (3 * |h_shift|) = 3 * η ^ 3 := by rw [hη3]; ring
      _ = 3 * η ^ 2 * η := by ring
      _ ≤ 3 * η ^ 2 * |h_shift| ^ θ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 * (3 * η ^ 2 * |h_shift| ^ θ) := by ring
  have hpt : ∀ t ≥ 0, ∀ x,
      |fullLogV v t (x + h_shift) - fullLogV v t x| / |h_shift| ^ θ ≤
      (C_cub / 3) * (|Φ t (x + h_shift) - Φ t x| / |h_shift|) +
      (C_cub * C_x + 2) / 3 := fun t ht x ↦ by
    let w₁ : ℝ := fullLogV v t (x + h_shift)
    let w₂ : ℝ := fullLogV v t x
    have hw₁_mem : w₁ ∈ Icc (-M₁) M₁ := abs_le.mp (hw_bd t ht (x + h_shift))
    have hw₂_mem : w₂ ∈ Icc (-M₁) M₁ := abs_le.mp (hw_bd t ht x)
    have hcube : |w₁ - w₂| ^ 3 ≤ C_cub * |phiAux μ w₀ x w₁ - phiAux μ w₀ x w₂| :=
      abs_sub_cube_le_abs_phiAux_sub μ w₀ x hw₁_mem hw₂_mem
    have hshift_x : |phiAux μ w₀ x w₁ - phiAux μ w₀ x w₂| ≤
        |Φ t (x + h_shift) - Φ t x| + C_x * |h_shift| := by
      have htri := abs_sub_le (phiAux μ w₀ x w₁) (phiAux μ w₀ (x + h_shift) w₁) (phiAux μ w₀ x w₂)
      have hx_lip := abs_phiAux_sub_x_le μ w₀ (x + h_shift) x w₁
      have hq_lip := hQw₀_lip (x + h_shift) x
      rw [add_sub_cancel_left] at hq_lip
      have hw₁_le : |w₁| ≤ M₁ := hw_bd t ht (x + h_shift)
      have hA : |phiAux μ w₀ x w₁ - phiAux μ w₀ (x + h_shift) w₁| ≤ C_x * |h_shift| := by
        rw [abs_sub_comm]
        dsimp only [C_x]
        calc |phiAux μ w₀ (x + h_shift) w₁ - phiAux μ w₀ x w₁|
            ≤ |w₁| * |entropyQTilde μ (w₀ (x + h_shift)) - entropyQTilde μ (w₀ x)| := hx_lip
          _ ≤ M₁ * ((Real.exp C₀ + μ) * C₀ * |h_shift|) :=
              mul_le_mul hw₁_le hq_lip (abs_nonneg _) hM₁_nn
          _ = M₁ * (Real.exp C₀ + μ) * C₀ * |h_shift| := by ring
      dsimp only [Φ, w₁, w₂] at htri ⊢
      linarith
    have hyoung := young_cube_bound (abs_nonneg (w₁ - w₂)) hη_pos
    have hdiv_θ : |w₁ - w₂| / |h_shift| ^ θ ≤
        |w₁ - w₂| ^ 3 / (3 * η ^ 2 * |h_shift| ^ θ) + (2 / 3) * (η / |h_shift| ^ θ) := by
      have h1 := div_le_div_of_nonneg_right hyoung (Real.rpow_nonneg hh0.le θ)
      rw [add_div, div_div, mul_div_assoc] at h1
      exact h1
    have hcub_step : |w₁ - w₂| ^ 3 / (3 * η ^ 2 * |h_shift| ^ θ) ≤
        (C_cub / 3) * (|Φ t (x + h_shift) - Φ t x| / |h_shift|) + C_cub * C_x / 3 := by
      have h1 : |w₁ - w₂| ^ 3 / (3 * η ^ 2 * |h_shift| ^ θ) ≤
          (C_cub * (|Φ t (x + h_shift) - Φ t x| + C_x * |h_shift|)) *
          (1 / (3 * η ^ 2 * |h_shift| ^ θ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_right
          (hcube.trans (mul_le_mul_of_nonneg_left hshift_x hC_cub_nn)) (by positivity)
      have h2 : (C_cub * (|Φ t (x + h_shift) - Φ t x| + C_x * |h_shift|)) *
          (1 / (3 * η ^ 2 * |h_shift| ^ θ)) ≤
          (C_cub * (|Φ t (x + h_shift) - Φ t x| + C_x * |h_shift|)) * (1 / (3 * |h_shift|)) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      have h3 : (C_cub * (|Φ t (x + h_shift) - Φ t x| + C_x * |h_shift|)) * (1 / (3 * |h_shift|)) =
          (C_cub / 3) * (|Φ t (x + h_shift) - Φ t x| / |h_shift|) + C_cub * C_x / 3 := by
        field_simp [hh0.ne']
      linarith
    have hlast : (2 / 3) * (η / |h_shift| ^ θ) ≤ 2 / 3 := by linarith
    dsimp only [w₁, w₂] at hdiv_θ hcub_step
    linarith
  have hw_joint : ContinuousOn (Function.uncurry (fullLogV v)) (Ici 0 ×ˢ univ) :=
    h.1.1.continuousOn_v.log fun p hp ↦ (h.1.1.v_pos hv₀_pos p.1 hp.1 p.2).ne'
  have hw_diff_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |fullLogV v p.1 (p.2 + h_shift) - fullLogV v p.1 p.2| / |h_shift| ^ θ)
      (Icc 0 T ×ˢ Icc (-R) R) :=
    continuousOn_shift_abs_div hw_joint
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Ici 0 ×ˢ univ) :=
    h.continuousOn_phiAux_fullLogV hAssump
  have hΦ_diff_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |Φ p.1 (p.2 + h_shift) - Φ p.1 p.2|)
      (Icc 0 T ×ˢ Icc (-R) R) := by
    simpa only [Function.uncurry_def, div_one] using
      continuousOn_shift_abs_div (T := T) (R := R) (h_shift := h_shift) (d := 1) hΦ_cont
  have hslice_x : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x in (-R)..R, |fullLogV v t (x + h_shift) - fullLogV v t x| / |h_shift| ^ θ) ≤
      (C_cub / 3) * ((∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) / |h_shift|) +
      2 * R * ((C_cub * C_x + 2) / 3) := fun t ht ↦ by
    have hc_lhs := intervalIntegrable_x_of_continuousOn (by linarith) ht hw_diff_cont
    have hc_phi := intervalIntegrable_x_of_continuousOn (by linarith) ht hΦ_diff_cont
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
      hc_lhs (((hc_phi.div_const |h_shift|).const_mul (C_cub / 3)).add intervalIntegrable_const)
      fun x _ ↦ hpt t ht.1 x
    rw [intervalIntegral.integral_add ((hc_phi.div_const |h_shift|).const_mul (C_cub / 3))
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at hm
    rw [intervalIntegral.integral_div]
    have hR2 : (R - -R) * ((C_cub * C_x + 2) / 3) =
        2 * R * ((C_cub * C_x + 2) / 3) := by ring
    rw [hR2] at hm
    exact hm
  have hint_lhs_t := intervalIntegrable_slice_of_continuousOn hT.le (by linarith) hw_diff_cont
  have hint_phi_t := intervalIntegrable_slice_of_continuousOn hT.le (by linarith) hΦ_diff_cont
  have hm_t := intervalIntegral.integral_mono_on (μ := volume) hT.le hint_lhs_t
    (((hint_phi_t.div_const |h_shift|).const_mul (C_cub / 3)).add intervalIntegrable_const)
    hslice_x
  rw [intervalIntegral.integral_add ((hint_phi_t.div_const |h_shift|).const_mul (C_cub / 3))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm_t
  have hbv := h.integral_abs_phiAux_shift_x_le hε1 hAssump hT hR hh1
  have hbv_div : (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) / |h_shift| ≤
      K_bv := by
    rw [div_le_iff₀ hh0]
    dsimp only [Φ, K_bv, K_ent, CR, C_x, C_grad, B_T_unif, L_φ, M₁, B₀, R₁] at hbv ⊢
    exact hbv
  have hmul_bv : (C_cub / 3) *
      ((∫ t in (0 : ℝ)..T, ∫ x in (-R)..R, |Φ t (x + h_shift) - Φ t x|) / |h_shift|) ≤
      (C_cub / 3) * K_bv :=
    mul_le_mul_of_nonneg_left hbv_div (by positivity)
  linarith [show T * (2 * R * ((C_cub * C_x + 2) / 3)) =
    2 * R * T * ((C_cub * C_x + 2) / 3) by ring]

/-- Uniform fractional $W^{\theta, 1}((0, T) \times (-R, R))$ bound on
$v_\varepsilon = e^{w_\varepsilon}$ for all $0 \le \theta \le 1/3$, $0 < \varepsilon \le 1$,
and $0 < |h| \le 1$. -/
theorem IsSmoothHopfColeSol.uniform_fractional_sobolev_v_unconditional {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsSmoothHopfColeSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {T R h_shift θ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hh0 : 0 < |h_shift|) (hh1 : |h_shift| ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (1 : ℝ) / 3) :
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |v t (x + h_shift) - v t x| / |h_shift| ^ θ) ≤
    Real.exp (max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)) *
      sobolevUnifWBound μ C₀ T R := by
  set B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  set M₁ : ℝ := max C₀ ((B₀ + 1) / μ)
  have hv₀_pos : ∀ x, 0 < v₀ x := hAssump.2.2.2.2.2.2.2.2.1
  have hw_bd : ∀ t ≥ 0, ∀ x, |fullLogV v t x| ≤ M₁ :=
    fun t ht x ↦ fullLogV_abs_le_M1 hε1 h hAssump ht x
  have hv_lip_w : ∀ t ≥ 0, ∀ x,
      |v t (x + h_shift) - v t x| ≤
      Real.exp M₁ * |fullLogV v t (x + h_shift) - fullLogV v t x| := fun t ht x ↦ by
    have hv1 : v t (x + h_shift) = Real.exp (fullLogV v t (x + h_shift)) := by
      rw [fullLogV_def, Real.exp_log (h.1.1.v_pos hv₀_pos t ht (x + h_shift))]
    have hv2 : v t x = Real.exp (fullLogV v t x) := by
      rw [fullLogV_def, Real.exp_log (h.1.1.v_pos hv₀_pos t ht x)]
    rw [hv1, hv2]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := Real.exp M₁)
      (fun z _ ↦ (Real.hasDerivAt_exp z).differentiableAt)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos z)]
        have hz_le : z ≤ M₁ := by
          rw [segment_eq_image] at hz
          obtain ⟨α, hα, rfl⟩ := hz
          simp only [smul_eq_mul]
          have h1 := (abs_le.mp (hw_bd t ht (x + h_shift))).2
          have h2 := (abs_le.mp (hw_bd t ht x)).2
          nlinarith [hα.1, hα.2]
        exact Real.exp_le_exp.mpr hz_le)
      (convex_segment (fullLogV v t x) (fullLogV v t (x + h_shift)))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    simpa [Real.norm_eq_abs] using hmvt
  have hv_diff_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |v p.1 (p.2 + h_shift) - v p.1 p.2| / |h_shift| ^ θ)
      (Icc 0 T ×ˢ Icc (-R) R) :=
    continuousOn_shift_abs_div h.1.1.continuousOn_v
  have hw_joint : ContinuousOn (Function.uncurry (fullLogV v)) (Ici 0 ×ˢ univ) :=
    h.1.1.continuousOn_v.log fun p hp ↦ (h.1.1.v_pos hv₀_pos p.1 hp.1 p.2).ne'
  have hw_diff_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ |fullLogV v p.1 (p.2 + h_shift) - fullLogV v p.1 p.2| / |h_shift| ^ θ)
      (Icc 0 T ×ˢ Icc (-R) R) :=
    continuousOn_shift_abs_div hw_joint
  have hslice_x : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x in (-R)..R, |v t (x + h_shift) - v t x| / |h_shift| ^ θ) ≤
      Real.exp M₁ * (∫ x in (-R)..R,
        |fullLogV v t (x + h_shift) - fullLogV v t x| / |h_shift| ^ θ) := fun t ht ↦ by
    have hc_lhs := intervalIntegrable_x_of_continuousOn (by linarith) ht hv_diff_cont
    have hc_rhs := intervalIntegrable_x_of_continuousOn (by linarith) ht hw_diff_cont
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R ≤ R)
      hc_lhs (hc_rhs.const_mul (Real.exp M₁)) fun x _ ↦ by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hv_lip_w t ht.1 x) (Real.rpow_nonneg hh0.le θ)
    rwa [intervalIntegral.integral_const_mul] at hm
  have hint_lhs_t := intervalIntegrable_slice_of_continuousOn hT.le (by linarith) hv_diff_cont
  have hint_rhs_t := intervalIntegrable_slice_of_continuousOn hT.le (by linarith) hw_diff_cont
  have hm_t := intervalIntegral.integral_mono_on (μ := volume) hT.le hint_lhs_t
    (hint_rhs_t.const_mul (Real.exp M₁)) hslice_x
  rw [intervalIntegral.integral_const_mul] at hm_t
  have hw_bound := h.uniform_fractional_sobolev_w_unconditional hε1 hAssump hT hR
    hh0 hh1 hθ0 hθ1
  exact hm_t.trans (mul_le_mul_of_nonneg_left hw_bound (Real.exp_pos _).le)

/-- Unconditional uniform fractional $W^{\theta, 1}((0, T) \times (-R, R))$ estimate for any
classical solution `IsDiffSol` arising from `IsFullInitAssump`, for all $0 \le \theta \le 1/3$,
$0 < \varepsilon \le 1$, and $0 < |h| \le 1$. -/
theorem IsDiffSol.uniform_fractional_sobolev_v_of_initAssump {ε μ C₀ : ℝ} (hε1 : ε ≤ 1)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSol ε μ u₀ v₀ u v)
    (hAssump : IsFullInitAssump ε μ C₀ u₀ v₀)
    {T R h_shift θ : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hh0 : 0 < |h_shift|) (hh1 : |h_shift| ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (1 : ℝ) / 3) :
    (∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |v t (x + h_shift) - v t x| / |h_shift| ^ θ) ≤
    Real.exp (max C₀ ((Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ)) *
      sobolevUnifWBound μ C₀ T R :=
  (h.isSmoothHopfColeSol_smoothPastExtend hAssump).uniform_fractional_sobolev_v_unconditional
    hε1 hAssump hT hR hh0 hh1 hθ0 hθ1

/-! ### Non-degenerate crossing witness for `IsLocalCrossingLevelBound` -/

/-- Concrete non-degenerate initial nutrient profile $v_0(x) = 2 + x / \sqrt{1 + x^2}$
spanning $(1, 3)$ across $\mu = 2$ and satisfying `IsLocalCrossingLevelBound` with linear
crossing exponent $\kappa = 1$. -/
@[expose]
def crossLevelWitnessV0 (x : ℝ) : ℝ := 2 + x / Real.sqrt (1 + x ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.crossLevelWitnessV0`. -/
lemma crossLevelWitnessV0_def (x : ℝ) :
    crossLevelWitnessV0 x = 2 + x / Real.sqrt (1 + x ^ 2) := rfl

private lemma crossLevelWitnessV0_eq_witnessV0 : crossLevelWitnessV0 = witnessV0 :=
  funext fun x ↦ by rw [crossLevelWitnessV0_def, witnessV0_def]

private lemma hasDerivAt_sqrt_one_add_sq_sob (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_deriv ?_
  have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

private lemma hasDerivAt_crossLevelWitnessV0 (x : ℝ) :
    HasDerivAt crossLevelWitnessV0 (1 / Real.sqrt (1 + x ^ 2) ^ 3) x := by
  have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv := (hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq_sob x) hq_pos.ne'
  have hadd := (hasDerivAt_const x 2).add hdiv
  refine hadd.congr_deriv ?_
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  simp only [id_eq]
  field_simp [hq_pos.ne']
  nlinarith [hsq]

private lemma deriv_log_crossLevelWitnessV0_eq (x : ℝ) :
    deriv (fun y ↦ Real.log (crossLevelWitnessV0 y)) x =
      (Real.sqrt (1 + x ^ 2) ^ 3 * crossLevelWitnessV0 x)⁻¹ := by
  have hv_pos : 0 < crossLevelWitnessV0 x := by
    rw [crossLevelWitnessV0_eq_witnessV0]; exact witnessV0_pos x
  have hd := (hasDerivAt_crossLevelWitnessV0 x).log hv_pos.ne'
  rw [hd.deriv]
  ring

private lemma abs_deriv_log_crossLevelWitnessV0_le (x : ℝ) :
    |deriv (fun y ↦ Real.log (crossLevelWitnessV0 y)) x| ≤ 1 := by
  have hq_ge1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
  have hq3 : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 3 := one_le_pow₀ hq_ge1
  have hv1 : 1 ≤ crossLevelWitnessV0 x := by
    rw [crossLevelWitnessV0_eq_witnessV0]; exact (witnessV0_mem_Ioo x).1.le
  have hprod : 1 ≤ Real.sqrt (1 + x ^ 2) ^ 3 * crossLevelWitnessV0 x := by nlinarith
  rw [deriv_log_crossLevelWitnessV0_eq x, abs_of_pos (inv_pos.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ hprod

private lemma abs_deriv2_log_crossLevelWitnessV0_le (x : ℝ) :
    |deriv (deriv (fun y ↦ Real.log (crossLevelWitnessV0 y))) x| ≤ 4 := by
  have heq : deriv (fun y ↦ Real.log (crossLevelWitnessV0 y)) =
      fun y ↦ (Real.sqrt (1 + y ^ 2) ^ 3 * crossLevelWitnessV0 y)⁻¹ :=
    funext deriv_log_crossLevelWitnessV0_eq
  rw [heq]
  set qx : ℝ := Real.sqrt (1 + x ^ 2)
  set vx : ℝ := crossLevelWitnessV0 x
  have hq_pos : 0 < qx := Real.sqrt_pos.mpr (by positivity)
  have hq_ge1 : 1 ≤ qx := by
    simpa [qx] using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
  have hv_pos : 0 < vx := by
    dsimp only [vx]; rw [crossLevelWitnessV0_eq_witnessV0]; exact witnessV0_pos x
  have hv_ge1 : 1 ≤ vx := by
    dsimp only [vx]; rw [crossLevelWitnessV0_eq_witnessV0]; exact (witnessV0_mem_Ioo x).1.le
  have hq3_d : HasDerivAt (fun y ↦ Real.sqrt (1 + y ^ 2) ^ 3) (3 * x * qx) x := by
    refine ((hasDerivAt_sqrt_one_add_sq_sob x).pow 3).congr_deriv ?_
    dsimp only [qx]
    norm_num
    field_simp [hq_pos.ne']
  have hmul_d : HasDerivAt (fun y ↦ Real.sqrt (1 + y ^ 2) ^ 3 * crossLevelWitnessV0 y)
      (3 * x * qx * vx + 1) x := by
    refine (hq3_d.mul (hasDerivAt_crossLevelWitnessV0 x)).congr_deriv ?_
    dsimp only [qx, vx]
    field_simp [hq_pos.ne']
  have hden_pos : 0 < qx ^ 3 * vx := by positivity
  have hinv_d : HasDerivAt (fun y ↦ (Real.sqrt (1 + y ^ 2) ^ 3 * crossLevelWitnessV0 y)⁻¹)
      (-(3 * x * qx * vx + 1) / (qx ^ 3 * vx) ^ 2) x :=
    hmul_d.inv hden_pos.ne'
  rw [hinv_d.deriv, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hden_pos)]
  have hx_le : |x| ≤ qx := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnum : |3 * x * qx * vx + 1| ≤ 3 * |x| * qx * vx + 1 := by
    calc |3 * x * qx * vx + 1| ≤ |3 * x * qx * vx| + |1| := abs_add_le _ _
      _ = 3 * |x| * qx * vx + 1 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos hq_pos, abs_of_pos hv_pos, abs_one]
  have hq_pow : qx ^ 2 ≤ qx ^ 6 := by nlinarith [one_le_pow₀ hq_ge1 (n := 4), sq_nonneg qx]
  have hv_pow : vx ≤ vx ^ 2 := by nlinarith
  have hprod_le : qx ^ 2 * vx ≤ (qx ^ 3 * vx) ^ 2 := by
    have h1 := mul_le_mul hq_pow hv_pow hv_pos.le (by positivity)
    linarith [show (qx ^ 3 * vx) ^ 2 = qx ^ 6 * vx ^ 2 by ring]
  have h1_le : 1 ≤ (qx ^ 3 * vx) ^ 2 := by
    have h1 : 1 ≤ qx ^ 3 * vx := by nlinarith [one_le_pow₀ hq_ge1 (n := 3)]
    nlinarith
  have hterm1 : 3 * |x| * qx * vx ≤ 3 * (qx ^ 3 * vx) ^ 2 := by
    have h1 : 3 * |x| * qx * vx ≤ 3 * qx * qx * vx :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le (by norm_num)) hq_pos.le)
        hv_pos.le
    linarith [show 3 * qx * qx * vx = 3 * (qx ^ 2 * vx) by ring]
  rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
  linarith

private lemma isFullInitAssump_crossLevelWitness :
    IsFullInitAssump 1 2 8 (witnessU0 1) crossLevelWitnessV0 := by
  have hlog_u0 : (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y)) =
      fun y ↦ -Real.sqrt (1 + y ^ 2) := by
    ext y
    rw [one_mul, witnessU0_def, div_one, Real.log_exp]
  have hd1_u0 : ∀ x, deriv (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y)) x =
      -(x / Real.sqrt (1 + x ^ 2)) := fun x ↦ by
    rw [hlog_u0]
    exact (hasDerivAt_sqrt_one_add_sq_sob x).neg.deriv
  have hd2_u0 : ∀ x, deriv (deriv (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y))) x =
      -(1 / Real.sqrt (1 + x ^ 2) ^ 3) := fun x ↦ by
    have heq : deriv (fun y ↦ (1 : ℝ) * Real.log (witnessU0 1 y)) =
        fun y ↦ -(y / Real.sqrt (1 + y ^ 2)) := funext hd1_u0
    rw [heq]
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hdiv := ((hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq_sob x) hq_pos.ne').neg
    change deriv (-(id / fun y ↦ Real.sqrt (1 + y ^ 2))) x = _
    rw [hdiv.deriv]
    have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [id_eq]
    field_simp [hq_pos.ne']
    nlinarith [hsq]
  have hint_u0_le : ∫ x, witnessU0 1 x ≤ 8 := by
    have hpt : ∀ x, witnessU0 1 x ≤ 2 * (1 + x ^ 2)⁻¹ := fun x ↦ by
      set y : ℝ := Real.sqrt (1 + x ^ 2)
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have hexp_sum := Real.sum_le_exp_of_nonneg hy0 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hexp_sum
      have hsq : 1 + x ^ 2 = y ^ 2 := (Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)).symm
      have hlow : 1 + x ^ 2 ≤ 2 * Real.exp y := by linarith
      rw [witnessU0_def, div_one, Real.exp_neg]
      calc (Real.exp y)⁻¹ ≤ (1 + x ^ 2)⁻¹ * 2 := by
            rw [inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
            have hpos : 0 < 1 + x ^ 2 := by positivity
            rw [mul_assoc, inv_mul_eq_div, one_le_div hpos]
            linarith
        _ = 2 * (1 + x ^ 2)⁻¹ := by ring
    calc ∫ x, witnessU0 1 x
        ≤ ∫ x, 2 * (1 + x ^ 2)⁻¹ :=
          integral_mono (integrable_witnessU0 zero_lt_one)
            (integrable_inv_one_add_sq.const_mul 2) hpt
      _ = 2 * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
      _ ≤ 2 * 4 := by linarith [Real.pi_le_four]
      _ = 8 := by norm_num
  refine ⟨zero_lt_one, by norm_num, by norm_num, contDiff_witnessU0 1,
    crossLevelWitnessV0_eq_witnessV0 ▸ contDiff_witnessV0,
    fun x ↦ ⟨witnessU0_pos 1 x, by linarith [witnessU0_le_one zero_lt_one x]⟩,
    integrable_witnessU0 zero_lt_one, hint_u0_le,
    crossLevelWitnessV0_eq_witnessV0 ▸ witnessV0_pos,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hd2_u0 x, one_mul]
    have hnonpos : -(1 / Real.sqrt (1 + x ^ 2) ^ 3) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith
  · rw [hd1_u0 x, abs_neg]
    have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
    have hx_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  · rw [congrFun hlog_u0 x]
    have hq_le : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
      calc Real.sqrt (1 + x ^ 2) ≤ Real.sqrt ((1 + |x|) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            nlinarith [abs_nonneg x]
        _ = 1 + |x| := Real.sqrt_sq (by positivity)
    nlinarith [abs_nonneg x]
  · rw [one_mul]
    exact (abs_deriv2_log_crossLevelWitnessV0_le x).trans (by norm_num)
  · have hmem : crossLevelWitnessV0 x ∈ Ioo 1 3 := by
      rw [crossLevelWitnessV0_eq_witnessV0]; exact witnessV0_mem_Ioo x
    have hlog_pos : 0 < Real.log (crossLevelWitnessV0 x) := Real.log_pos hmem.1
    have hlog_sub : Real.log (crossLevelWitnessV0 x) ≤ crossLevelWitnessV0 x - 1 :=
      Real.log_le_sub_one_of_pos (by
        rw [crossLevelWitnessV0_eq_witnessV0]; exact witnessV0_pos x)
    have hlog_le : Real.log (crossLevelWitnessV0 x) ≤ 2 := by linarith [hmem.2]
    rw [abs_of_pos hlog_pos]
    linarith [abs_deriv_log_crossLevelWitnessV0_le x]

private lemma isLocalCrossingLevelBound_crossLevelWitness {R : ℝ} (hR : 0 < R) :
    IsLocalCrossingLevelBound R crossLevelWitnessV0 2 (max 4 (4 * R)) 1 := by
  intro δ hδ0 hδ1
  by_cases hδ_half : δ ≤ 1 / 2
  · have hsub : {x : ℝ | x ∈ Icc (-R) R ∧ |crossLevelWitnessV0 x - 2| ≤ δ} ⊆
        Icc (-2 * δ) (2 * δ) := by
      rintro x ⟨_, hx_le⟩
      have hq_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hdiff : |crossLevelWitnessV0 x - 2| = |x| / Real.sqrt (1 + x ^ 2) := by
        rw [crossLevelWitnessV0_def, add_sub_cancel_left, abs_div, abs_of_pos hq_pos]
      rw [hdiff, div_le_iff₀ hq_pos] at hx_le
      have hsq1 : x ^ 2 ≤ (δ * Real.sqrt (1 + x ^ 2)) ^ 2 := by
        have h1 : |x| ^ 2 ≤ (δ * Real.sqrt (1 + x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg x) hx_le 2
        rwa [sq_abs] at h1
      have hsq2 : (δ * Real.sqrt (1 + x ^ 2)) ^ 2 = δ ^ 2 + δ ^ 2 * x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
      have hsq3 : δ ^ 2 * x ^ 2 ≤ (1 / 4) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hδ2 (sq_nonneg x)
      have hsq4 : x ^ 2 ≤ (2 * δ) ^ 2 := by linarith [sq_nonneg δ]
      obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hsq4 (by linarith)
      exact ⟨by linarith, by linarith⟩
    calc volume {x : ℝ | x ∈ Icc (-R) R ∧ |crossLevelWitnessV0 x - 2| ≤ δ}
        ≤ volume (Icc (-2 * δ) (2 * δ)) := measure_mono hsub
      _ = ENNReal.ofReal (4 * δ) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ ENNReal.ofReal (max 4 (4 * R) * δ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left 4 (4 * R)) hδ0.le)
  · have hsub : {x : ℝ | x ∈ Icc (-R) R ∧ |crossLevelWitnessV0 x - 2| ≤ δ} ⊆ Icc (-R) R :=
      sep_subset _ _
    calc volume {x : ℝ | x ∈ Icc (-R) R ∧ |crossLevelWitnessV0 x - 2| ≤ δ}
        ≤ volume (Icc (-R) R) := measure_mono hsub
      _ = ENNReal.ofReal (2 * R) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ ENNReal.ofReal (max 4 (4 * R) * δ ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 * R ≤ 4 * R * δ := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 4 (4 * R)) hδ0.le)

/-- Non-degenerate crossing witness for Appendix B: for any $R > 0$, `(witnessU0 1,
crossLevelWitnessV0)` satisfies `IsFullInitAssump 1 2 8`, satisfies the localized crossing
measure bound `IsLocalCrossingLevelBound R crossLevelWitnessV0 2 (max 4 (4 * R)) 1` around
$\mu = 2$, and admits a global smooth Hopf--Cole solution `IsSmoothHopfColeSol`. -/
theorem exists_localCrossingLevelBound_witness {R : ℝ} (hR : 0 < R) :
    IsFullInitAssump 1 2 8 (witnessU0 1) crossLevelWitnessV0 ∧
    IsLocalCrossingLevelBound R crossLevelWitnessV0 2 (max 4 (4 * R)) 1 ∧
    ∃ u v, IsSmoothHopfColeSol 1 2 (witnessU0 1) crossLevelWitnessV0 u v :=
  ⟨isFullInitAssump_crossLevelWitness,
    isLocalCrossingLevelBound_crossLevelWitness hR,
    exists_isSmoothHopfColeSol isFullInitAssump_crossLevelWitness⟩

/-! ### Sharp quadratic asymptotics at the minimum $w = \ln\mu$ -/

/-- Exact quadratic lower and upper bounds for $\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(\ln\mu)$
to the right of the minimum $w = \ln\mu$:
for $0 \le \delta \le 1/2$,
$\frac{\mu}{2}\,\delta^2 \le \widetilde{Q}_\mu(\ln\mu + \delta) - \widetilde{Q}_\mu(\ln\mu)
\le \mu\,\delta^2$. -/
lemma entropyQTilde_sub_log_mu_bounds {μ δ : ℝ} (hμ : 0 < μ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    (μ / 2) * δ ^ 2 ≤
      entropyQTilde μ (Real.log μ + δ) - entropyQTilde μ (Real.log μ) ∧
    entropyQTilde μ (Real.log μ + δ) - entropyQTilde μ (Real.log μ) ≤
      μ * δ ^ 2 := by
  have hexp_id : Real.exp (Real.log μ + δ) = μ * Real.exp δ := by
    rw [Real.exp_add, Real.exp_log hμ]
  have hdiff : entropyQTilde μ (Real.log μ + δ) - entropyQTilde μ (Real.log μ) =
      μ * (Real.exp δ - 1 - δ) := by
    simp only [entropyQTilde_def, hexp_id, Real.exp_log hμ]
    ring
  rw [hdiff]
  have hlo : δ ^ 2 / 2 ≤ Real.exp δ - 1 - δ := by
    have h1 := Real.sum_le_exp_of_nonneg hδ0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one]
      at h1
    linarith
  have hhi : Real.exp δ - 1 - δ ≤ δ ^ 2 := by
    have h1 := Real.exp_bound (x := δ) (by rw [abs_of_nonneg hδ0]; linarith) (n := 2)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      abs_of_nonneg hδ0] at h1
    norm_num at h1
    have h2 := (abs_le.mp h1).2
    have hδ3 : δ ^ 3 ≤ δ ^ 2 / 2 := by nlinarith
    linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact quadratic lower and upper bounds for
$\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(\ln\mu)$ to the left of the minimum $w = \ln\mu$:
for $0 \le \delta \le 1/2$,
$\frac{\mu}{4}\,\delta^2 \le \widetilde{Q}_\mu(\ln\mu - \delta) - \widetilde{Q}_\mu(\ln\mu)
\le \frac{\mu}{2}\,\delta^2$. -/
lemma entropyQTilde_sub_log_mu_left_bounds {μ δ : ℝ} (hμ : 0 < μ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    (μ / 4) * δ ^ 2 ≤
      entropyQTilde μ (Real.log μ - δ) - entropyQTilde μ (Real.log μ) ∧
    entropyQTilde μ (Real.log μ - δ) - entropyQTilde μ (Real.log μ) ≤
      (μ / 2) * δ ^ 2 := by
  have hexp_id : Real.exp (Real.log μ - δ) = μ * Real.exp (-δ) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hμ]
  have hdiff : entropyQTilde μ (Real.log μ - δ) - entropyQTilde μ (Real.log μ) =
      μ * (Real.exp (-δ) - 1 + δ) := by
    simp only [entropyQTilde_def, hexp_id, Real.exp_log hμ]
    ring
  rw [hdiff]
  have hlo : δ ^ 2 / 4 ≤ Real.exp (-δ) - 1 + δ := by
    have h1 := Real.exp_bound (x := -δ) (by rw [abs_neg, abs_of_nonneg hδ0]; linarith) (n := 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      neg_sq, abs_neg, abs_of_nonneg hδ0] at h1
    norm_num at h1
    have h2 := (abs_le.mp h1).1
    have hδ3 : δ ^ 3 ≤ δ ^ 2 / 2 := by nlinarith
    linarith [sq_nonneg δ]
  have hhi : Real.exp (-δ) - 1 + δ ≤ δ ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hg_mono : Monotone g := by
      refine monotone_of_hasDerivAt_nonneg (f' := fun t ↦ t + Real.exp (-t) - 1)
        (fun t ↦ ?_) (fun t ↦ by dsimp; linarith [Real.add_one_le_exp (-t)])
      exact (((hasDerivAt_pow 2 t).div_const 2).fun_sub
        (((hasDerivAt_neg' t).exp.sub_const 1).fun_add
          (hasDerivAt_id t))).congr_deriv (by norm_num; ring)
    have hg0 : g 0 ≤ g δ := hg_mono hδ0
    dsimp only [g] at hg0
    rw [neg_zero, Real.exp_zero] at hg0
    norm_num at hg0
    linarith
  refine ⟨?_, ?_⟩
  · calc (μ / 4) * δ ^ 2 = μ * (δ ^ 2 / 4) := by ring
      _ ≤ μ * (Real.exp (-δ) - 1 + δ) := mul_le_mul_of_nonneg_left hlo hμ.le
  · calc μ * (Real.exp (-δ) - 1 + δ) ≤ μ * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_left hhi hμ.le
      _ = (μ / 2) * δ ^ 2 := by ring

/-- Case-1 counterexample to the Appendix B linear entropy-gap claim (line 655--657): for any
$\mu > 0$, $C > 0$, and $\alpha > 0$, taking $w^0(x) = \ln\mu$ (so $w^0_-(x) = \ln\mu$) and
$w(t, x) = \ln\mu - |h|^\alpha$ with small $h \in (0, 1]$ satisfies $w \le w^0_- - |h|^\alpha$
while $|\widetilde{Q}_\mu(w) - \widetilde{Q}_\mu(w^0)| = O(|h|^{2\alpha}) < |h|^\alpha / C$. -/
theorem exists_counterexample_linear_crossing_gap :
    ∀ μ C α : ℝ, 0 < μ → 0 < C → 0 < α →
      ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧
        let w₀ : ℝ := Real.log μ
        let w : ℝ := Real.log μ - h ^ α
        w ≤ branchNegOf μ w₀ - h ^ α ∧
          |entropyQTilde μ w - entropyQTilde μ w₀| < h ^ α / C := by
  intro μ C α hμ hC hα
  set δ : ℝ := min (1 / 2) (1 / (C * μ + 1))
  set h : ℝ := δ ^ (1 / α)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_one : δ ≤ 1 := hδ_half.trans (by norm_num)
  have hδ_lt : δ < 1 / (C * μ) := by
    calc δ ≤ 1 / (C * μ + 1) := min_le_right _ _
      _ < 1 / (C * μ) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hδ_pos _
  have hh_le_one : h ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_one (by positivity)
  have hh_pow : h ^ α = δ := by
    dsimp only [h]
    rw [← Real.rpow_mul hδ_pos.le, show (1 / α) * α = 1 by field_simp [hα.ne'],
      Real.rpow_one]
  refine ⟨h, hh_pos, hh_le_one, ?_⟩
  dsimp only
  rw [hh_pow]
  refine ⟨?_, ?_⟩
  · rw [branchNegOf_eq_self hμ le_rfl]
  · obtain ⟨hlo, hhi⟩ := entropyQTilde_sub_log_mu_left_bounds hμ hδ_pos.le hδ_half
    have hnn : 0 ≤ entropyQTilde μ (Real.log μ - δ) - entropyQTilde μ (Real.log μ) :=
      le_trans (by positivity) hlo
    rw [abs_of_nonneg hnn]
    have hμδ : μ * δ < 1 / C := by
      calc μ * δ < μ * (1 / (C * μ)) := mul_lt_mul_of_pos_left hδ_lt hμ
        _ = 1 / C := by field_simp [hμ.ne', hC.ne']
    have hquad : (μ / 2) * δ ^ 2 < δ / C := by
      have hhalf : (μ / 2) * δ < 1 / C := by
        have hμδ_eq : (μ / 2) * δ = (μ * δ) / 2 := by ring
        have hμδ_nn : 0 ≤ μ * δ := by positivity
        linarith
      calc (μ / 2) * δ ^ 2 = ((μ / 2) * δ) * δ := by ring
        _ < (1 / C) * δ := mul_lt_mul_of_pos_right hhalf hδ_pos
        _ = δ / C := by ring
    exact hhi.trans_lt hquad

end

end Papers.arxiv_2209_00100
