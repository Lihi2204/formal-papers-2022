module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave
public import Papers.arxiv_2209_00100.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Appendix A: Traveling Waves and Repaired Eikonal Profile

This module formalizes Appendix A (`\section{Traveling wave}`) of Jabin and Perthame
(`arXiv:2209.00100`), constructing exact minimal-speed Fisher--KPP traveling waves for the full
coupled parabolic-ODE nutrient consumption system and establishing the sharp piecewise-linear
minimal-speed profile for the limiting Eikonal equation.

## Main declarations

- `Papers.arxiv_2209_00100.twReaction`: normalized monostable Fisher--KPP reaction associated
  with a right
  conjugate state $w_+ > \ln \mu$ and its left branch $w_- = \mathrm{branchNegOf}\,\mu\,w_+$.
- `Papers.arxiv_2209_00100.isFisherKPP_twReaction`,
  `Papers.arxiv_2209_00100.kppDerivZero_twReaction`,
  `Papers.arxiv_2209_00100.kppMinimalSpeed_twReaction`: Fisher--KPP verification, linearized
  growth rate
  $\widetilde{Q}_\mu'(w_+) = e^{w_+} - \mu$, and minimal speed $\sigma_* = 2\sqrt{e^{w_+} - \mu}$.
- `Papers.arxiv_2209_00100.twLogProfile`, `Papers.arxiv_2209_00100.twWaveU`,
  `Papers.arxiv_2209_00100.twWaveV`: minimal-speed
  logarithmic profile $w_\varepsilon(y)$, cell density $u_\varepsilon(t, x)$, and nutrient
  concentration $v_\varepsilon(t, x)$ solving the coupled reaction-diffusion system.
- `Papers.arxiv_2209_00100.twLogProfile_ode`, `Papers.arxiv_2209_00100.isDiffSol_twWave`,
  `Papers.arxiv_2209_00100.twWave_hopfCole_pde`: exact traveling-wave ODE, full
  `Papers.arxiv_2209_00100.IsDiffSol`
  classical solution verification, and Hopf--Cole viscous Eikonal PDE.
- `Papers.arxiv_2209_00100.exists_root_twCharPoly_iff`,
  `Papers.arxiv_2209_00100.existsUnique_root_twCharPoly_iff`:
  real-root and double-root characterizations of $-\sigma \varepsilon \lambda - \varepsilon^2
  \lambda^2 = e^{w_+} - \mu$.
- `Papers.arxiv_2209_00100.eikonalSlopePos`, `Papers.arxiv_2209_00100.eikonalSlopeNeg`,
  `Papers.arxiv_2209_00100.eikonalWaveProfile`: minimal-speed Eikonal slopes $p_+, p_-$ and
  piecewise-linear
  traveling-wave profile $\varphi(y)$.
- `Papers.arxiv_2209_00100.eikonalWaveProfile_ode_neg`,
  `Papers.arxiv_2209_00100.eikonalWaveProfile_ode_pos`,
  `Papers.arxiv_2209_00100.eikonalWaveProfile_spacetime_pde`,
  `Papers.arxiv_2209_00100.eikonalSlopePos_double_root_iff`,
  `Papers.arxiv_2209_00100.no_real_root_paper_eikonalPoly`:
  repaired Eikonal ODE $-\sigma_* \varphi'(y) = |\varphi'(y)|^2 + v_\pm(y) - \mu$, space-time
  Eikonal PDE, double-root uniqueness, and refutation of the misprinted polynomial in the source
  text.
- `Papers.arxiv_2209_00100.travelingWave_concrete_witness`: concrete non-vacuity witness at
  $\mu = 1, w_+ = 1, \varepsilon = 1 / 10$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Appendix A (`\section{Traveling wave}`, lines 550--585).

- Normalized Fisher--KPP reduction and minimal speed $\sigma_* = 2\sqrt{\widetilde{Q}'(w_+)}$
  (lines 552--565) — `Papers.arxiv_2209_00100.twReaction`,
  `Papers.arxiv_2209_00100.isFisherKPP_twReaction`,
  `Papers.arxiv_2209_00100.kppDerivZero_twReaction`,
  `Papers.arxiv_2209_00100.kppMinimalSpeed_twReaction`,
  `Papers.arxiv_2209_00100.twLogProfile`, `Papers.arxiv_2209_00100.twLogProfile_ode`,
  `Papers.arxiv_2209_00100.isDiffSol_twWave`,
  `Papers.arxiv_2209_00100.exists_root_twCharPoly_iff`,
  `Papers.arxiv_2209_00100.existsUnique_root_twCharPoly_iff`.
- Limiting Eikonal traveling wave (lines 566--585, `eq:phieps`, `eq:full`) —
  `Papers.arxiv_2209_00100.twWave_hopfCole_pde`, `Papers.arxiv_2209_00100.eikonalSlopePos`,
  `Papers.arxiv_2209_00100.eikonalSlopeNeg`, `Papers.arxiv_2209_00100.eikonalWaveProfile`,
  `Papers.arxiv_2209_00100.eikonalWaveProfile_ode_neg`,
  `Papers.arxiv_2209_00100.eikonalWaveProfile_ode_pos`,
  `Papers.arxiv_2209_00100.eikonalWaveProfile_spacetime_pde`,
  `Papers.arxiv_2209_00100.eikonalSlopePos_double_root_iff`,
  `Papers.arxiv_2209_00100.no_real_root_paper_eikonalPoly`.

## Formalization notes

In Appendix A (lines 572 and 584 of `arXiv:2209.00100`), substituting the traveling-wave ansatz
$\varphi(x - \sigma t)$ into $\partial_t \varphi = |\partial_x \varphi|^2 + v - \mu$ yields
$-\sigma \varphi'(y) = |\varphi'(y)|^2 + v_\pm(y) - \mu$ rather than $+\sigma \varphi'(y) =
|\varphi'(y)|^2 + v_\pm(y) - \mu$, and the right-branch slope $p_+ = -\sqrt{v_+ - \mu} < 0$ is the
double root of $-\sigma_* \lambda = \lambda^2 + (v_+ - \mu)$ rather than $-\sigma_* \lambda -
2\lambda^2 = v_+ - \mu$ (whose discriminant $\sigma_*^2 - 8(v_+ - \mu) = -4(v_+ - \mu) < 0$ leaves
no real roots; see `Papers.arxiv_2209_00100.no_real_root_paper_eikonalPoly` and
`Papers.arxiv_2209_00100.no_neg_slopes_paper_eikonalEq`).
-/

public section


namespace Papers.arxiv_2209_00100

open Filter Function Metric Set TauCeti.PDE
open scoped NNReal Topology

noncomputable section

/-! ### Normalized Fisher--KPP nonlinearity `twReaction` -/

/-- Normalized monostable Fisher--KPP reaction for Appendix A:
$f(r) = (\widetilde{Q}_\mu(w_+) - \widetilde{Q}_\mu(w_+ - (w_+ - w_-) r)) / (w_+ - w_-)$,
where $w_- = \mathrm{branchNegOf}\,\mu\,w_+$. -/
def twReaction (μ w_pos r : ℝ) : ℝ :=
  (entropyQTilde μ w_pos - entropyQTilde μ (w_pos - (w_pos - branchNegOf μ w_pos) * r)) /
    (w_pos - branchNegOf μ w_pos)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.twReaction`. -/
lemma twReaction_def (μ w_pos r : ℝ) :
    twReaction μ w_pos r =
      (entropyQTilde μ w_pos - entropyQTilde μ (w_pos - (w_pos - branchNegOf μ w_pos) * r)) /
        (w_pos - branchNegOf μ w_pos) := by rfl

@[simp, grind =]
lemma twReaction_zero (μ w_pos : ℝ) : twReaction μ w_pos 0 = 0 := by
  simp [twReaction]

@[simp, grind =]
lemma twReaction_one {μ : ℝ} (hμ : 0 < μ) (w_pos : ℝ) : twReaction μ w_pos 1 = 0 := by
  have harg : w_pos - (w_pos - branchNegOf μ w_pos) * 1 = branchNegOf μ w_pos := by ring
  rw [twReaction_def, harg, entropyQTilde_branchNegOf hμ, sub_self, zero_div]

/-- Continuity of `twReaction μ w_pos` on $\mathbb{R}$. -/
lemma continuous_twReaction (μ w_pos : ℝ) : Continuous (twReaction μ w_pos) := by
  unfold twReaction
  exact (continuous_const.sub ((continuous_entropyQTilde μ).comp
    (continuous_const.sub (continuous_const.mul continuous_id)))).div_const _

/-- Smoothness ($C^n$) of `twReaction μ w_pos` on $\mathbb{R}$ for every regularity order $n$. -/
lemma contDiff_twReaction (μ w_pos : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (twReaction μ w_pos) := by
  unfold twReaction
  have hinner : ContDiff ℝ n (fun r : ℝ ↦ w_pos - (w_pos - branchNegOf μ w_pos) * r) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact (contDiff_const.sub ((contDiff_entropyQTilde μ).comp hinner)).div_const _

/-- Exact derivative of `twReaction μ w_pos` when $w_+ \ne \mathrm{branchNegOf}\,\mu\,w_+$. -/
lemma hasDerivAt_twReaction (μ w_pos r : ℝ) (hd : w_pos - branchNegOf μ w_pos ≠ 0) :
    HasDerivAt (twReaction μ w_pos)
      (Real.exp (w_pos - (w_pos - branchNegOf μ w_pos) * r) - μ) r := by
  set d := w_pos - branchNegOf μ w_pos
  have hinner : HasDerivAt (fun s : ℝ ↦ w_pos - d * s) (-d) r := by
    simpa using ((hasDerivAt_id r).const_mul d).const_sub w_pos
  have hQ : HasDerivAt (fun s : ℝ ↦ entropyQTilde μ (w_pos - d * s))
      ((Real.exp (w_pos - d * r) - μ) * (-d)) r := by
    simpa [Function.comp_def] using (hasDerivAt_entropyQTilde μ (w_pos - d * r)).comp r hinner
  have hnum : HasDerivAt (fun s : ℝ ↦ entropyQTilde μ w_pos - entropyQTilde μ (w_pos - d * s))
      ((Real.exp (w_pos - d * r) - μ) * d) r := by
    convert (hasDerivAt_const r (entropyQTilde μ w_pos)).sub hQ using 1
    ring
  convert hnum.div_const d using 1
  · unfold twReaction; rfl
  · exact (mul_div_cancel_right₀ _ hd).symm

/-- Global strict concavity of `twReaction μ w_pos` when $\mu > 0$ and $w_+ > \ln \mu$. -/
lemma strictConcaveOn_twReaction {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) :
    StrictConcaveOn ℝ univ (twReaction μ w_pos) := by
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < w_pos - branchNegOf μ w_pos := sub_pos.mpr (hw_neg.trans hw)
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ
    (continuous_twReaction μ w_pos).continuousOn fun x _ y _ hxy ↦ ?_
  rw [(hasDerivAt_twReaction μ w_pos x hd_pos.ne').deriv,
    (hasDerivAt_twReaction μ w_pos y hd_pos.ne').deriv, sub_lt_sub_iff_right]
  exact Real.exp_lt_exp.mpr (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy hd_pos) w_pos)

/-- For $\mu > 0$ and $w_+ > \ln \mu$, `twReaction μ w_pos` satisfies `IsFisherKPP`. -/
theorem isFisherKPP_twReaction {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) :
    IsFisherKPP (twReaction μ w_pos) := by
  have hconc : ConcaveOn ℝ univ (twReaction μ w_pos) :=
    (strictConcaveOn_twReaction hμ hw).concaveOn
  rw [isFisherKPP_iff]
  refine ⟨(contDiff_twReaction μ w_pos (n := 1)).contDiffOn, twReaction_zero μ w_pos,
    twReaction_one hμ w_pos, ?_, ?_⟩
  · intro r hr
    have hstrict := strictConcaveOn_twReaction hμ hw
    have hcomb : (1 - r) • (0 : ℝ) + r • (1 : ℝ) = r := by simp [smul_eq_mul]
    have hlt := hstrict.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one
      (sub_pos.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    simpa [hcomb, twReaction_zero, twReaction_one hμ] using hlt
  · intro a ha b hb hab
    dsimp only
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ht0 : 0 ≤ a / b := div_nonneg ha.1.le hb.1.le
      have ht1 : a / b ≤ 1 := (div_le_one hb.1).mpr hlt.le
      have hcomb : (1 - a / b) • (0 : ℝ) + (a / b) • b = a := by
        simp [smul_eq_mul, div_mul_cancel₀ _ hb.1.ne']
      have hge := hconc.2 (mem_univ (0 : ℝ)) (mem_univ b) (sub_nonneg.mpr ht1) ht0
        (sub_add_cancel 1 (a / b))
      rw [hcomb, twReaction_zero, smul_zero, zero_add, smul_eq_mul] at hge
      rw [le_div_iff₀ ha.1]
      calc twReaction μ w_pos b / b * a
          = a / b * twReaction μ w_pos b := by ring
        _ ≤ twReaction μ w_pos a := hge

/-- Linearized growth rate at the unstable state:
$\mathrm{kppDerivZero}\,(\mathrm{twReaction}\,\mu\,w_+) = e^{w_+} - \mu$. -/
@[simp, grind =]
theorem kppDerivZero_twReaction {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) :
    kppDerivZero (twReaction μ w_pos) = Real.exp w_pos - μ := by
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < w_pos - branchNegOf μ w_pos := sub_pos.mpr (hw_neg.trans hw)
  have hderiv : HasDerivWithinAt (twReaction μ w_pos) (Real.exp w_pos - μ) (Icc 0 1) 0 := by
    simpa using (hasDerivAt_twReaction μ w_pos 0 hd_pos.ne').hasDerivWithinAt
  rw [kppDerivZero_def]
  exact hderiv.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))

/-- Minimal traveling-wave speed $\sigma_* = 2\sqrt{e^{w_+} - \mu}$ for Appendix A (line 565). -/
@[simp, grind =]
theorem kppMinimalSpeed_twReaction {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) :
    kppMinimalSpeed (twReaction μ w_pos) = 2 * Real.sqrt (Real.exp w_pos - μ) := by
  rw [kppMinimalSpeed_def, kppDerivZero_twReaction hμ hw]

/-! ### Minimal-speed logarithmic traveling-wave profile `twLogProfile` -/

/-- Minimal-speed logarithmic traveling-wave profile
$w_\varepsilon(y) = w_+ - (w_+ - \mathrm{branchNegOf}\,\mu\,w_+)\,\varphi(y / \varepsilon)$. -/
def twLogProfile (μ w_pos ε y : ℝ) : ℝ :=
  w_pos - (w_pos - branchNegOf μ w_pos) * kppFront (twReaction μ w_pos) (y / ε)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.twLogProfile`. -/
lemma twLogProfile_def (μ w_pos ε y : ℝ) :
    twLogProfile μ w_pos ε y =
      w_pos - (w_pos - branchNegOf μ w_pos) * kppFront (twReaction μ w_pos) (y / ε) := by rfl

/-- Normalization at the origin: `twLogProfile μ w_pos ε 0 = (w_pos + branchNegOf μ w_pos) / 2`
whenever $\mu > 0$ and $w_+ > \ln \mu$. -/
@[simp, grind =]
theorem twLogProfile_zero {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (ε : ℝ) :
    twLogProfile μ w_pos ε 0 = (w_pos + branchNegOf μ w_pos) / 2 := by
  rw [twLogProfile_def, zero_div, kppFront_zero (isFisherKPP_twReaction hμ hw)]
  ring

/-- Bootstrap to $C^3$ smoothness of the canonical minimal-speed front
`kppFront (twReaction μ w_pos)` when $\mu > 0$ and $w_+ > \ln \mu$. -/
private lemma contDiff_three_kppFront_twReaction {μ w_pos : ℝ} (hμ : 0 < μ)
    (hw : Real.log μ < w_pos) :
    ContDiff ℝ 3 (kppFront (twReaction μ w_pos)) := by
  set f := twReaction μ w_pos
  set φ := kppFront f
  have hf : IsFisherKPP f := isFisherKPP_twReaction hμ hw
  have hφ : IsTravelingFront f (kppMinimalSpeed f) φ := isTravelingFront_kppFront hf
  have hφ_cd2 : ContDiff ℝ 2 φ := hφ.contDiff
  have hφ'_cd1 : ContDiff ℝ 1 (deriv φ) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) φ := by exact_mod_cast hφ_cd2
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hd2_eq : deriv (deriv φ) = fun s ↦ -(kppMinimalSpeed f * deriv φ s + f (φ s)) := by
    ext s
    have hode := hφ.ode s
    rw [kppExt_of_mem_Icc (Ioo_subset_Icc_self (hφ.mem_Ioo s))] at hode
    linarith
  have hd2_cd1 : ContDiff ℝ 1 (deriv (deriv φ)) := by
    rw [hd2_eq]
    have hterm1 : ContDiff ℝ 1 (fun s ↦ kppMinimalSpeed f * deriv φ s) :=
      contDiff_const.mul hφ'_cd1
    have hterm2 : ContDiff ℝ 1 (fun s ↦ f (φ s)) :=
      (contDiff_twReaction μ w_pos (n := 1)).comp (hφ_cd2.of_le (by norm_num))
    exact (hterm1.add hterm2).neg
  have hφ'_cd2 : ContDiff ℝ 2 (deriv φ) := by
    have h : ContDiff ℝ ((1 : ℕ) + 1) (deriv φ) := by
      rw [contDiff_succ_iff_deriv]
      exact ⟨hφ.differentiable_deriv, by simp, hd2_cd1⟩
    exact_mod_cast h
  have h3 : ContDiff ℝ ((2 : ℕ) + 1) φ := by
    rw [contDiff_succ_iff_deriv]
    exact ⟨hφ.differentiable, by simp, hφ'_cd2⟩
  exact_mod_cast h3

/-- $C^3$ regularity of the logarithmic traveling-wave profile `twLogProfile μ w_pos ε` when
$\mu > 0$ and $w_+ > \ln \mu$. -/
theorem contDiff_three_twLogProfile {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (ε : ℝ) : ContDiff ℝ 3 (twLogProfile μ w_pos ε) := by
  have hlin : ContDiff ℝ 3 (fun y : ℝ ↦ y / ε) := contDiff_id.div_const ε
  have hcomp : ContDiff ℝ 3 (fun y : ℝ ↦ kppFront (twReaction μ w_pos) (y / ε)) :=
    (contDiff_three_kppFront_twReaction hμ hw).comp hlin
  exact contDiff_const.sub (contDiff_const.mul hcomp)

/-- $C^2$ regularity of the logarithmic traveling-wave profile `twLogProfile μ w_pos ε` when
$\mu > 0$ and $w_+ > \ln \mu$. -/
theorem contDiff_twLogProfile {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (ε : ℝ) :
    ContDiff ℝ 2 (twLogProfile μ w_pos ε) :=
  (contDiff_three_twLogProfile hμ hw ε).of_le (by norm_num)

/-- First derivative of `twLogProfile μ w_pos ε` at any point $y \in \mathbb{R}$ when
$\mu > 0$, $w_+ > \ln \mu$, and $\varepsilon \ne 0$. -/
lemma hasDerivAt_twLogProfile {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (twLogProfile μ w_pos ε)
      (-((w_pos - branchNegOf μ w_pos) / ε) * deriv (kppFront (twReaction μ w_pos)) (y / ε)) y := by
  have hf := isFisherKPP_twReaction hμ hw
  have hφ := (isTravelingFront_kppFront hf).differentiable (y / ε)
  have hlin : HasDerivAt (fun z : ℝ ↦ z / ε) ε⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const ε
  have hcomp : HasDerivAt (fun z : ℝ ↦ kppFront (twReaction μ w_pos) (z / ε))
      (deriv (kppFront (twReaction μ w_pos)) (y / ε) * ε⁻¹) y :=
    hφ.hasDerivAt.comp y hlin
  convert (hasDerivAt_const y w_pos).sub (hcomp.const_mul (w_pos - branchNegOf μ w_pos)) using 1
  · ext z; exact twLogProfile_def μ w_pos ε z
  · field_simp [hε]; ring

lemma deriv_twLogProfile {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (hε : ε ≠ 0)
    (y : ℝ) :
    deriv (twLogProfile μ w_pos ε) y =
      -((w_pos - branchNegOf μ w_pos) / ε) * deriv (kppFront (twReaction μ w_pos)) (y / ε) :=
  (hasDerivAt_twLogProfile hμ hw hε y).deriv

/-- Second derivative of `twLogProfile μ w_pos ε` when $\mu > 0$, $w_+ > \ln \mu$, and
$\varepsilon \ne 0$. -/
lemma hasDerivAt_deriv_twLogProfile {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (deriv (twLogProfile μ w_pos ε))
      (-((w_pos - branchNegOf μ w_pos) / ε ^ 2) *
        deriv (deriv (kppFront (twReaction μ w_pos))) (y / ε)) y := by
  have hf := isFisherKPP_twReaction hμ hw
  have hφ' := (isTravelingFront_kppFront hf).differentiable_deriv (y / ε)
  have hlin : HasDerivAt (fun z : ℝ ↦ z / ε) ε⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const ε
  have hcomp : HasDerivAt (fun z ↦ deriv (kppFront (twReaction μ w_pos)) (z / ε))
      (deriv (deriv (kppFront (twReaction μ w_pos))) (y / ε) * ε⁻¹) y := by
    simpa [Function.comp_def] using hφ'.hasDerivAt.comp y hlin
  have hfun : deriv (twLogProfile μ w_pos ε) = fun z ↦
      -((w_pos - branchNegOf μ w_pos) / ε) * deriv (kppFront (twReaction μ w_pos)) (z / ε) := by
    ext z; exact deriv_twLogProfile hμ hw hε z
  rw [hfun]
  convert hcomp.const_mul (-((w_pos - branchNegOf μ w_pos) / ε)) using 1
  field_simp [hε]

lemma deriv_deriv_twLogProfile {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : ε ≠ 0) (y : ℝ) :
    deriv (deriv (twLogProfile μ w_pos ε)) y =
      (-((w_pos - branchNegOf μ w_pos) / ε ^ 2) *
        deriv (deriv (kppFront (twReaction μ w_pos))) (y / ε)) :=
  (hasDerivAt_deriv_twLogProfile hμ hw hε y).deriv

/-- Third derivative of `twLogProfile μ w_pos ε` when $\mu > 0$, $w_+ > \ln \mu$, and
$\varepsilon \ne 0$. -/
lemma hasDerivAt_deriv_deriv_twLogProfile {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (deriv (deriv (twLogProfile μ w_pos ε)))
      (-((w_pos - branchNegOf μ w_pos) / ε ^ 3) *
        deriv (deriv (deriv (kppFront (twReaction μ w_pos)))) (y / ε)) y := by
  have h3 : ContDiff ℝ ((2 : ℕ) + 1) (kppFront (twReaction μ w_pos)) := by
    exact_mod_cast contDiff_three_kppFront_twReaction hμ hw
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) (deriv (kppFront (twReaction μ w_pos))) := by
    exact_mod_cast (contDiff_succ_iff_deriv.mp h3).2.2
  have hdiff2 : Differentiable ℝ (deriv (deriv (kppFront (twReaction μ w_pos)))) :=
    (contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num)
  have hlin : HasDerivAt (fun z : ℝ ↦ z / ε) ε⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const ε
  have hcomp : HasDerivAt (fun z ↦ deriv (deriv (kppFront (twReaction μ w_pos))) (z / ε))
      (deriv (deriv (deriv (kppFront (twReaction μ w_pos)))) (y / ε) * ε⁻¹) y := by
    simpa [Function.comp_def] using (hdiff2 (y / ε)).hasDerivAt.comp y hlin
  have hfun : deriv (deriv (twLogProfile μ w_pos ε)) = fun z ↦
      (-((w_pos - branchNegOf μ w_pos) / ε ^ 2) *
        deriv (deriv (kppFront (twReaction μ w_pos))) (z / ε)) := by
    ext z; exact deriv_deriv_twLogProfile hμ hw hε z
  rw [hfun]
  convert hcomp.const_mul (-((w_pos - branchNegOf μ w_pos) / ε ^ 2)) using 1
  field_simp [hε]

/-- Strict state bounds $\mathrm{branchNegOf}\,\mu\,w_+ < w_\varepsilon(y) < w_+$ everywhere on
$\mathbb{R}$ when $\mu > 0$ and $w_+ > \ln \mu$. -/
theorem twLogProfile_mem_Ioo {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (ε y : ℝ) :
    twLogProfile μ w_pos ε y ∈ Ioo (branchNegOf μ w_pos) w_pos := by
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < w_pos - branchNegOf μ w_pos := sub_pos.mpr (hw_neg.trans hw)
  have hφ := kppFront_mem_Ioo (isFisherKPP_twReaction hμ hw) (y / ε)
  rw [twLogProfile_def, mem_Ioo]
  constructor <;> nlinarith [hφ.1, hφ.2]

/-- Strict positivity of the spatial derivative $w_\varepsilon'(y) > 0$ for $\mu > 0$,
$w_+ > \ln \mu$, and $\varepsilon > 0$. -/
theorem twLogProfile_deriv_pos {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : 0 < ε) (y : ℝ) :
    0 < deriv (twLogProfile μ w_pos ε) y := by
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < w_pos - branchNegOf μ w_pos := sub_pos.mpr (hw_neg.trans hw)
  have hφ' := kppFront_deriv_neg (isFisherKPP_twReaction hμ hw) (y / ε)
  rw [deriv_twLogProfile hμ hw hε.ne']
  have hquot : 0 < (w_pos - branchNegOf μ w_pos) / ε := div_pos hd_pos hε
  nlinarith

/-- Strict monotonicity of `twLogProfile μ w_pos ε` on $\mathbb{R}$ when $\mu > 0$,
$w_+ > \ln \mu$, and $\varepsilon > 0$. -/
theorem strictMono_twLogProfile {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : 0 < ε) : StrictMono (twLogProfile μ w_pos ε) := by
  intro y₁ y₂ hy
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < w_pos - branchNegOf μ w_pos := sub_pos.mpr (hw_neg.trans hw)
  have hanti := strictAnti_kppFront (isFisherKPP_twReaction hμ hw) (div_lt_div_of_pos_right hy hε)
  rw [twLogProfile_def, twLogProfile_def]
  nlinarith

/-- Left far-field limit $w_\varepsilon(y) \to \mathrm{branchNegOf}\,\mu\,w_+$ as $y \to -\infty$
(Appendix A, line 558). -/
theorem tendsto_twLogProfile_atBot {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : 0 < ε) :
    Tendsto (twLogProfile μ w_pos ε) atBot (𝓝 (branchNegOf μ w_pos)) := by
  have hdiv : Tendsto (fun y : ℝ ↦ y / ε) atBot atBot := by
    simpa [div_eq_mul_inv] using tendsto_id.atBot_mul_pos (inv_pos.mpr hε) tendsto_const_nhds
  have hφ : Tendsto (fun y : ℝ ↦ kppFront (twReaction μ w_pos) (y / ε)) atBot (𝓝 1) :=
    (tendsto_kppFront_atBot (isFisherKPP_twReaction hμ hw)).comp hdiv
  have hlim : Tendsto (fun y : ℝ ↦
      w_pos - (w_pos - branchNegOf μ w_pos) * kppFront (twReaction μ w_pos) (y / ε)) atBot
      (𝓝 (w_pos - (w_pos - branchNegOf μ w_pos) * 1)) :=
    tendsto_const_nhds.sub (hφ.const_mul _)
  rw [mul_one, sub_sub_cancel] at hlim
  exact hlim

/-- Right far-field limit $w_\varepsilon(y) \to w_+$ as $y \to +\infty$ (Appendix A, line 558). -/
theorem tendsto_twLogProfile_atTop {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : 0 < ε) :
    Tendsto (twLogProfile μ w_pos ε) atTop (𝓝 w_pos) := by
  have hdiv : Tendsto (fun y : ℝ ↦ y / ε) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_pos (inv_pos.mpr hε) tendsto_const_nhds
  have hφ : Tendsto (fun y : ℝ ↦ kppFront (twReaction μ w_pos) (y / ε)) atTop (𝓝 0) :=
    (tendsto_kppFront_atTop (isFisherKPP_twReaction hμ hw)).comp hdiv
  have hlim : Tendsto (fun y : ℝ ↦
      w_pos - (w_pos - branchNegOf μ w_pos) * kppFront (twReaction μ w_pos) (y / ε)) atTop
      (𝓝 (w_pos - (w_pos - branchNegOf μ w_pos) * 0)) :=
    tendsto_const_nhds.sub (hφ.const_mul _)
  rw [mul_zero, sub_zero] at hlim
  exact hlim

/-- **Appendix A traveling-wave ODE (line 554).**
For $\mu > 0$, $w_+ > \ln \mu$, and $\varepsilon \ne 0$, the profile
$w_\varepsilon = \mathrm{twLogProfile}\,\mu\,w_+\,\varepsilon$ satisfies
$-\sigma_* \varepsilon w_\varepsilon'(y) - \varepsilon^2 w_\varepsilon''(y) =
\widetilde{Q}_\mu(w_\varepsilon(y)) - \widetilde{Q}_\mu(w_+)$ everywhere on $\mathbb{R}$,
where $\sigma_* = \mathrm{kppMinimalSpeed}\,(\mathrm{twReaction}\,\mu\,w_+)$. -/
theorem twLogProfile_ode {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (hε : ε ≠ 0)
    (y : ℝ) :
    -(kppMinimalSpeed (twReaction μ w_pos)) * ε * deriv (twLogProfile μ w_pos ε) y -
      ε ^ 2 * deriv (deriv (twLogProfile μ w_pos ε)) y =
      entropyQTilde μ (twLogProfile μ w_pos ε y) - entropyQTilde μ w_pos := by
  set f := twReaction μ w_pos
  set d := w_pos - branchNegOf μ w_pos
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < d := sub_pos.mpr (hw_neg.trans hw)
  have hf : IsFisherKPP f := isFisherKPP_twReaction hμ hw
  have hmem : kppFront f (y / ε) ∈ Icc 0 1 := Ioo_subset_Icc_self (kppFront_mem_Ioo hf (y / ε))
  have hode := kppFront_ode hf (y / ε)
  rw [kppExt_of_mem_Icc hmem] at hode
  have hf_val : d * f (kppFront f (y / ε)) =
      entropyQTilde μ w_pos - entropyQTilde μ (twLogProfile μ w_pos ε y) := by
    rw [show f (kppFront f (y / ε)) =
      (entropyQTilde μ w_pos - entropyQTilde μ (twLogProfile μ w_pos ε y)) / d from rfl]
    exact mul_div_cancel₀ _ hd_pos.ne'
  rw [deriv_twLogProfile hμ hw hε y, deriv_deriv_twLogProfile hμ hw hε y]
  have hlhs :
      -(kppMinimalSpeed f) * ε * (-(d / ε) * deriv (kppFront f) (y / ε)) -
        ε ^ 2 * (-(d / ε ^ 2) * deriv (deriv (kppFront f)) (y / ε)) =
      d * (deriv (deriv (kppFront f)) (y / ε) +
        kppMinimalSpeed f * deriv (kppFront f) (y / ε)) := by
    field_simp [hε]; ring
  rw [hlhs]
  have hmul : d * (deriv (deriv (kppFront f)) (y / ε) +
      kppMinimalSpeed f * deriv (kppFront f) (y / ε) + f (kppFront f (y / ε))) = 0 := by
    rw [hode, mul_zero]
  linarith [hf_val]

/-! ### Full coupled parabolic-ODE traveling wave (`IsDiffSol`) -/

/-- Traveling-wave cell density
$u_\varepsilon(t, x) = \sigma_* w_\varepsilon'(x - \sigma_* t)$ with minimal speed
$\sigma_* = \mathrm{kppMinimalSpeed}\,(\mathrm{twReaction}\,\mu\,w_+)$. -/
def twWaveU (μ w_pos ε t x : ℝ) : ℝ :=
  kppMinimalSpeed (twReaction μ w_pos) *
    deriv (twLogProfile μ w_pos ε) (x - kppMinimalSpeed (twReaction μ w_pos) * t)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.twWaveU`. -/
lemma twWaveU_def (μ w_pos ε t x : ℝ) :
    twWaveU μ w_pos ε t x =
      kppMinimalSpeed (twReaction μ w_pos) *
        deriv (twLogProfile μ w_pos ε) (x - kppMinimalSpeed (twReaction μ w_pos) * t) := by rfl

/-- Traveling-wave nutrient concentration
$v_\varepsilon(t, x) = \exp(w_\varepsilon(x - \sigma_* t))$ with minimal speed
$\sigma_* = \mathrm{kppMinimalSpeed}\,(\mathrm{twReaction}\,\mu\,w_+)$. -/
def twWaveV (μ w_pos ε t x : ℝ) : ℝ :=
  Real.exp (twLogProfile μ w_pos ε (x - kppMinimalSpeed (twReaction μ w_pos) * t))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.twWaveV`. -/
lemma twWaveV_def (μ w_pos ε t x : ℝ) :
    twWaveV μ w_pos ε t x =
      Real.exp (twLogProfile μ w_pos ε (x - kppMinimalSpeed (twReaction μ w_pos) * t)) := by rfl

/-- Strict positivity of the traveling-wave cell density $u_\varepsilon(t, x) > 0$ everywhere on
$\mathbb{R} \times \mathbb{R}$ when $\mu > 0$, $w_+ > \ln \mu$, and $\varepsilon > 0$. -/
theorem twWaveU_pos {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (hε : 0 < ε)
    (t x : ℝ) : 0 < twWaveU μ w_pos ε t x := by
  rw [twWaveU_def]
  exact mul_pos (isFisherKPP_twReaction hμ hw).minimalSpeed_pos
    (twLogProfile_deriv_pos hμ hw hε _)

/-- Strict nutrient bounds $e^{w_-} < v_\varepsilon(t, x) < e^{w_+}$ everywhere on
$\mathbb{R} \times \mathbb{R}$ when $\mu > 0$ and $w_+ > \ln \mu$. -/
theorem twWaveV_mem_Ioo {μ w_pos : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (ε t x : ℝ) :
    twWaveV μ w_pos ε t x ∈ Ioo (Real.exp (branchNegOf μ w_pos)) (Real.exp w_pos) := by
  have hmem := twLogProfile_mem_Ioo hμ hw ε (x - kppMinimalSpeed (twReaction μ w_pos) * t)
  exact ⟨Real.exp_lt_exp.mpr hmem.1, Real.exp_lt_exp.mpr hmem.2⟩

/-- Uniform global upper bound on `|deriv (kppFront f)|` for any Fisher--KPP nonlinearity `f`. -/
private lemma exists_bound_deriv_kppFront {f : ℝ → ℝ} (hf : IsFisherKPP f) :
    ∃ B ≥ 0, ∀ s : ℝ, |deriv (kppFront f) s| ≤ B := by
  set φ := kppFront f
  set c := kppMinimalSpeed f
  have hc : 0 < c := hf.minimalSpeed_pos
  have hφ : IsTravelingFront f c φ := isTravelingFront_kppFront hf
  obtain ⟨M, hM⟩ := hf.exists_bound_kppExt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨|deriv φ 0| + c + M / c, by positivity, fun s ↦ ?_⟩
  have hneg : deriv φ s < 0 := hφ.deriv_neg hf s
  rw [abs_of_neg hneg]
  rcases le_or_gt s 0 with hs | hs
  · have hg_deriv : ∀ r, HasDerivAt (fun t ↦ -deriv φ t - c * φ t) (kppExt f (φ r)) r := fun r ↦ by
      convert (hφ.differentiable_deriv r).hasDerivAt.neg.fun_sub
        ((hφ.differentiable r).hasDerivAt.const_mul c) using 1
      linarith [hφ.ode r]
    have hg_mono : Monotone (fun t ↦ -deriv φ t - c * φ t) :=
      monotone_of_deriv_nonneg (fun r ↦ (hg_deriv r).differentiableAt) fun r ↦ by
        rw [(hg_deriv r).deriv]
        exact kppExt_nonneg hf _
    have hgs := hg_mono hs
    have hφ0 := hφ.mem_Ioo 0
    have hφs := hφ.mem_Ioo s
    have hd0 : -deriv φ 0 ≤ |deriv φ 0| := neg_le_abs _
    have hMc : 0 ≤ M / c := by positivity
    nlinarith [hφ0.1, hφs.2]
  · have hq_deriv : ∀ r, HasDerivAt (fun t ↦ Real.exp (c * t) * (-deriv φ t - M / c))
        (Real.exp (c * r) * (kppExt f (φ r) - M)) r := fun r ↦ by
      have hexp : HasDerivAt (fun t ↦ Real.exp (c * t)) (Real.exp (c * r) * c) r := by
        simpa [mul_comm] using ((hasDerivAt_id r).const_mul c).exp
      have hd2 : HasDerivAt (fun t ↦ -deriv φ t - M / c) (-deriv (deriv φ) r) r :=
        (hφ.differentiable_deriv r).hasDerivAt.neg.sub_const (M / c)
      convert hexp.mul hd2 using 1
      have hode := hφ.ode r
      field_simp [hc.ne']
      nlinarith
    have hq_anti : Antitone (fun t ↦ Real.exp (c * t) * (-deriv φ t - M / c)) :=
      antitone_of_deriv_nonpos (fun r ↦ (hq_deriv r).differentiableAt) fun r ↦ by
        rw [(hq_deriv r).deriv]
        have hleM : kppExt f (φ r) ≤ M := (le_abs_self _).trans (hM (φ r))
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hleM)
    have hqs : Real.exp (c * s) * (-deriv φ s - M / c) ≤ -deriv φ 0 - M / c := by
      simpa using hq_anti hs.le
    have hexp_ge : 1 ≤ Real.exp (c * s) := Real.one_le_exp (by positivity)
    have hd0 : -deriv φ 0 ≤ |deriv φ 0| := neg_le_abs _
    have hMc : 0 ≤ M / c := by positivity
    by_cases hsign : -deriv φ s - M / c ≤ 0
    · linarith [abs_nonneg (deriv φ 0)]
    · push Not at hsign
      have hmul : -deriv φ s - M / c ≤ Real.exp (c * s) * (-deriv φ s - M / c) :=
        le_mul_of_one_le_left hsign.le hexp_ge
      linarith

/-- **Full coupled reaction-diffusion solution (`IsDiffSol`) for the traveling wave.**
For $\mu > 0$, $w_+ > \ln \mu$, and $\varepsilon > 0$, the minimal-speed traveling-wave pair
$(u_\varepsilon, v_\varepsilon) = (\mathrm{twWaveU}\,\mu\,w_+\,\varepsilon,
\mathrm{twWaveV}\,\mu\,w_+\,\varepsilon)$ is a global classical solution of the coupled
parabolic-ODE system (`Papers.arxiv_2209_00100.IsDiffSol`). -/
theorem isDiffSol_twWave {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos) (hε : 0 < ε) :
    IsDiffSol ε μ (twWaveU μ w_pos ε 0) (twWaveV μ w_pos ε 0)
      (twWaveU μ w_pos ε) (twWaveV μ w_pos ε) := by
  set f := twReaction μ w_pos
  set σ := kppMinimalSpeed f
  set w := twLogProfile μ w_pos ε
  have hf : IsFisherKPP f := isFisherKPP_twReaction hμ hw
  have hw_cd3 : ContDiff ℝ 3 w := contDiff_three_twLogProfile hμ hw ε
  have hw_cd2 : ContDiff ℝ 2 w := contDiff_twLogProfile hμ hw ε
  have hw'_cd2 : ContDiff ℝ 2 (deriv w) := by
    have h3 : ContDiff ℝ ((2 : ℕ) + 1) w := by exact_mod_cast hw_cd3
    exact (contDiff_succ_iff_deriv.mp h3).2.2
  have hw_diff : Differentiable ℝ w := hw_cd2.differentiable (by norm_num)
  have hw'_diff : Differentiable ℝ (deriv w) := hw'_cd2.differentiable (by norm_num)
  have hw''_diff : Differentiable ℝ (deriv (deriv w)) := fun y ↦
    (hasDerivAt_deriv_deriv_twLogProfile hμ hw hε.ne' y).differentiableAt
  have hu_cont : Continuous (Function.uncurry (twWaveU μ w_pos ε)) := by
    have harg : Continuous (fun p : ℝ × ℝ ↦ p.2 - σ * p.1) :=
      continuous_snd.sub (continuous_const.mul continuous_fst)
    exact continuous_const.mul (hw'_cd2.continuous.comp harg)
  have hv_cont : Continuous (Function.uncurry (twWaveV μ w_pos ε)) := by
    have harg : Continuous (fun p : ℝ × ℝ ↦ p.2 - σ * p.1) :=
      continuous_snd.sub (continuous_const.mul continuous_fst)
    exact Real.continuous_exp.comp (hw_cd2.continuous.comp harg)
  obtain ⟨B, hB0, hB⟩ := exists_bound_deriv_kppFront hf
  have hw_neg : branchNegOf μ w_pos < Real.log μ := branchNegOf_lt_log_of_ne hμ hw.ne'
  have hd_pos : 0 < w_pos - branchNegOf μ w_pos := sub_pos.mpr (hw_neg.trans hw)
  rw [isDiffSol_iff]
  refine ⟨hu_cont.continuousOn, hv_cont.continuousOn, fun x ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro T _
    refine ⟨max (σ * ((w_pos - branchNegOf μ w_pos) / ε * B)) (Real.exp w_pos),
      fun t _ x ↦ ⟨?_, ?_⟩⟩
    · have hu_pos := twWaveU_pos hμ hw hε t x
      rw [abs_of_pos hu_pos, twWaveU_def, deriv_twLogProfile hμ hw hε.ne']
      have hle_B := hB ((x - σ * t) / ε)
      have hφ_neg := kppFront_deriv_neg hf ((x - σ * t) / ε)
      rw [abs_of_neg hφ_neg] at hle_B
      have h1 : -((w_pos - branchNegOf μ w_pos) / ε) *
          deriv (kppFront f) ((x - σ * t) / ε) ≤ (w_pos - branchNegOf μ w_pos) / ε * B := by
        have hquot : 0 < (w_pos - branchNegOf μ w_pos) / ε := div_pos hd_pos hε
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 hf.minimalSpeed_pos.le).trans (le_max_left _ _)
    · have hv_mem := twWaveV_mem_Ioo hμ hw ε t x
      rw [twWaveV_def, abs_of_pos (Real.exp_pos _)]
      exact hv_mem.2.le.trans (le_max_right _ _)
  · intro t _ x
    set y := x - σ * t
    have htime_arg : HasDerivAt (fun s : ℝ ↦ x - σ * s) (-σ) t := by
      simpa using ((hasDerivAt_id t).const_mul σ).const_sub x
    have hspace_arg : ∀ z : ℝ, HasDerivAt (fun r : ℝ ↦ r - σ * t) 1 z := fun z ↦
      (hasDerivAt_id z).sub_const (σ * t)
    have hu_t : HasDerivAt (fun s ↦ twWaveU μ w_pos ε s x)
        (-σ ^ 2 * deriv (deriv w) y) t := by
      have hcomp : HasDerivAt (fun s ↦ deriv w (x - σ * s)) (deriv (deriv w) y * (-σ)) t := by
        simpa [Function.comp_def] using (hw'_diff y).hasDerivAt.comp t htime_arg
      convert hcomp.const_mul σ using 1
      · ext s; exact twWaveU_def μ w_pos ε s x
      · ring
    have hv_t : HasDerivAt (fun s ↦ twWaveV μ w_pos ε s x)
        (-(twWaveU μ w_pos ε t x * twWaveV μ w_pos ε t x)) t := by
      have hcomp : HasDerivAt (fun s ↦ w (x - σ * s)) (deriv w y * (-σ)) t := by
        simpa [Function.comp_def] using (hw_diff y).hasDerivAt.comp t htime_arg
      have hexp_comp : HasDerivAt (fun s ↦ Real.exp (w (x - σ * s)))
          (Real.exp (w y) * (deriv w y * (-σ))) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (w y)).comp t hcomp
      convert hexp_comp using 1
      · ext s; exact twWaveV_def μ w_pos ε s x
      · rw [twWaveU_def, twWaveV_def]
        change -(σ * deriv w y * Real.exp (w y)) = Real.exp (w y) * (deriv w y * (-σ))
        ring
    have hu_x_cd : ContDiffAt ℝ 2 (twWaveU μ w_pos ε t) x := by
      have hlin : ContDiff ℝ 2 (fun z : ℝ ↦ z - σ * t) := contDiff_id.sub contDiff_const
      exact (contDiff_const.mul (hw'_cd2.comp hlin)).contDiffAt
    have hv_x_cd : ContDiffAt ℝ 2 (twWaveV μ w_pos ε t) x := by
      have hlin : ContDiff ℝ 2 (fun z : ℝ ↦ z - σ * t) := contDiff_id.sub contDiff_const
      exact (Real.contDiff_exp.comp (hw_cd2.comp hlin)).contDiffAt
    have hu_x1 : deriv (twWaveU μ w_pos ε t) = fun z ↦ σ * deriv (deriv w) (z - σ * t) := by
      ext z
      have hcomp : HasDerivAt (fun r ↦ deriv w (r - σ * t))
          (deriv (deriv w) (z - σ * t) * 1) z := by
        simpa [Function.comp_def] using (hw'_diff (z - σ * t)).hasDerivAt.comp z (hspace_arg z)
      have h1 : HasDerivAt (twWaveU μ w_pos ε t) (σ * deriv (deriv w) (z - σ * t)) z := by
        convert hcomp.const_mul σ using 1
        · ext r; exact twWaveU_def μ w_pos ε t r
        · ring
      exact h1.deriv
    have hu_x2 : deriv (deriv (twWaveU μ w_pos ε t)) x = σ * deriv (deriv (deriv w)) y := by
      rw [hu_x1]
      have hcomp : HasDerivAt (fun z ↦ deriv (deriv w) (z - σ * t))
          (deriv (deriv (deriv w)) y * 1) x := by
        simpa [Function.comp_def] using (hw''_diff y).hasDerivAt.comp x (hspace_arg x)
      have h2 : HasDerivAt (fun z ↦ σ * deriv (deriv w) (z - σ * t))
          (σ * deriv (deriv (deriv w)) y) x := by
        convert hcomp.const_mul σ using 1; ring
      exact h2.deriv
    have hode_diff : -σ * ε * deriv (deriv w) y - ε ^ 2 * deriv (deriv (deriv w)) y =
        (Real.exp (w y) - μ) * deriv w y := by
      have hlhs_deriv : HasDerivAt
          (fun z ↦ -σ * ε * deriv w z - ε ^ 2 * deriv (deriv w) z)
          (-σ * ε * deriv (deriv w) y - ε ^ 2 * deriv (deriv (deriv w)) y) y := by
        have h1 : HasDerivAt (fun z ↦ -σ * ε * deriv w z) (-σ * ε * deriv (deriv w) y) y :=
          (hw'_diff y).hasDerivAt.const_mul (-σ * ε)
        have h2 : HasDerivAt (fun z ↦ ε ^ 2 * deriv (deriv w) z)
            (ε ^ 2 * deriv (deriv (deriv w)) y) y :=
          (hw''_diff y).hasDerivAt.const_mul (ε ^ 2)
        exact h1.fun_sub h2
      have hrhs_deriv : HasDerivAt
          (fun z ↦ entropyQTilde μ (w z) - entropyQTilde μ w_pos)
          ((Real.exp (w y) - μ) * deriv w y) y := by
        have hcomp : HasDerivAt (fun z ↦ entropyQTilde μ (w z))
            ((Real.exp (w y) - μ) * deriv w y) y := by
          simpa [Function.comp_def] using
            (hasDerivAt_entropyQTilde μ (w y)).comp y (hw_diff y).hasDerivAt
        exact hcomp.sub_const (entropyQTilde μ w_pos)
      have hfun_eq : (fun z ↦ -σ * ε * deriv w z - ε ^ 2 * deriv (deriv w) z) =
          fun z ↦ entropyQTilde μ (w z) - entropyQTilde μ w_pos := by
        ext z; exact twLogProfile_ode hμ hw hε.ne' z
      rw [← hlhs_deriv.deriv, hfun_eq, hrhs_deriv.deriv]
    refine ⟨hu_t.differentiableAt, hu_x_cd, hv_t.differentiableAt, hv_x_cd, ?_, hv_t.deriv⟩
    rw [hu_t.deriv, hu_x2]
    have key : -σ ^ 2 * deriv (deriv w) y - ε * (σ * deriv (deriv (deriv w)) y) =
        ε⁻¹ * σ * (-σ * ε * deriv (deriv w) y - ε ^ 2 * deriv (deriv (deriv w)) y) := by
      field_simp [hε.ne']
    rw [key, hode_diff, twWaveU_def, twWaveV_def]
    change ε⁻¹ * σ * ((Real.exp (w y) - μ) * deriv w y) =
      ε⁻¹ * (σ * deriv w y) * (Real.exp (w y) - μ)
    ring

/-! ### Minimal-speed characteristic polynomial (Appendix A, lines 561--565) -/

/-- **Real-root characterization of the linearized traveling-wave polynomial (line 563).**
For $\varepsilon \ne 0$, the quadratic equation $-\sigma \varepsilon \lambda - \varepsilon^2
\lambda^2 = e^{w_+} - \mu$ admits a real root $\lambda \in \mathbb{R}$ if and only if
$4 (e^{w_+} - \mu) \le \sigma^2$. -/
theorem exists_root_twCharPoly_iff {μ w_pos ε σ : ℝ} (hε : ε ≠ 0) :
    (∃ lam : ℝ, -σ * ε * lam - ε ^ 2 * lam ^ 2 = Real.exp w_pos - μ) ↔
      4 * (Real.exp w_pos - μ) ≤ σ ^ 2 := by
  constructor
  · rintro ⟨lam, hlam⟩
    have hsq : 0 ≤ (ε * lam + σ / 2) ^ 2 := sq_nonneg _
    have hid : (ε * lam + σ / 2) ^ 2 =
        σ ^ 2 / 4 - (-σ * ε * lam - ε ^ 2 * lam ^ 2) := by ring
    rw [hid, hlam] at hsq
    linarith
  · intro hdisc
    have hsub : 0 ≤ σ ^ 2 - 4 * (Real.exp w_pos - μ) := sub_nonneg.mpr hdisc
    refine ⟨(-σ + Real.sqrt (σ ^ 2 - 4 * (Real.exp w_pos - μ))) / (2 * ε), ?_⟩
    have hsq := Real.sq_sqrt hsub
    have h2ε : 2 * ε ≠ 0 := mul_ne_zero two_ne_zero hε
    field_simp [hε, h2ε]
    nlinarith [hsq]

/-- **Double-root characterization of the minimal speed (lines 561--565).**
For $\mu > 0$, $w_+ > \ln \mu$, and $\varepsilon \ne 0$, the quadratic equation
$-\sigma \varepsilon \lambda - \varepsilon^2 \lambda^2 = e^{w_+} - \mu$ has a unique real root
$\lambda \in \mathbb{R}$ if and only if $\sigma = 2\sqrt{e^{w_+} - \mu}$ or
$\sigma = -2\sqrt{e^{w_+} - \mu}$. -/
theorem existsUnique_root_twCharPoly_iff {μ w_pos ε σ : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : ε ≠ 0) :
    (∃! lam : ℝ, -σ * ε * lam - ε ^ 2 * lam ^ 2 = Real.exp w_pos - μ) ↔
      σ = 2 * Real.sqrt (Real.exp w_pos - μ) ∨ σ = -(2 * Real.sqrt (Real.exp w_pos - μ)) := by
  have hQ'_pos : 0 < Real.exp w_pos - μ := by
    rw [sub_pos, ← Real.exp_log hμ]
    exact Real.exp_lt_exp.mpr hw
  have hsq_rhs : (2 * Real.sqrt (Real.exp w_pos - μ)) ^ 2 = 4 * (Real.exp w_pos - μ) := by
    rw [mul_pow, Real.sq_sqrt hQ'_pos.le]
    ring
  constructor
  · rintro ⟨lam₀, hlam₀, huniq⟩
    have hge : 4 * (Real.exp w_pos - μ) ≤ σ ^ 2 :=
      (exists_root_twCharPoly_iff hε).mp ⟨lam₀, hlam₀⟩
    have hle : σ ^ 2 ≤ 4 * (Real.exp w_pos - μ) := by
      by_contra hlt
      push Not at hlt
      set D := σ ^ 2 - 4 * (Real.exp w_pos - μ)
      have hD_pos : 0 < D := sub_pos.mpr hlt
      have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
      let r₁ := (-σ + Real.sqrt D) / (2 * ε)
      let r₂ := (-σ - Real.sqrt D) / (2 * ε)
      have hr₁ : -σ * ε * r₁ - ε ^ 2 * r₁ ^ 2 = Real.exp w_pos - μ := by
        dsimp [r₁]; field_simp [hε]; dsimp [D] at hsqD; nlinarith [hsqD]
      have hr₂ : -σ * ε * r₂ - ε ^ 2 * r₂ ^ 2 = Real.exp w_pos - μ := by
        dsimp [r₂]; field_simp [hε]; dsimp [D] at hsqD; nlinarith [hsqD]
      have h12 : r₁ = r₂ := (huniq r₁ hr₁).trans (huniq r₂ hr₂).symm
      dsimp [r₁, r₂] at h12
      have hnum : -σ + Real.sqrt D = -σ - Real.sqrt D :=
        (div_left_inj₀ (mul_ne_zero two_ne_zero hε)).mp h12
      linarith
    have heq_sq : σ ^ 2 = (2 * Real.sqrt (Real.exp w_pos - μ)) ^ 2 := by
      rw [hsq_rhs]; exact le_antisymm hle hge
    exact sq_eq_sq_iff_eq_or_eq_neg.mp heq_sq
  · intro hσ
    have hσ_sq : σ ^ 2 = 4 * (Real.exp w_pos - μ) := by
      rcases hσ with rfl | rfl <;> linarith [hsq_rhs]
    refine ⟨-σ / (2 * ε), ?_, fun lam hlam ↦ ?_⟩
    · field_simp [hε]; nlinarith [hσ_sq]
    · dsimp only at hlam
      have hid : (ε * lam + σ / 2) ^ 2 =
          σ ^ 2 / 4 - (-σ * ε * lam - ε ^ 2 * lam ^ 2) := by ring
      rw [hlam, hσ_sq] at hid
      have hz : (ε * lam + σ / 2) ^ 2 = 0 := by linarith
      have hlin : ε * lam + σ / 2 = 0 := sq_eq_zero_iff.mp hz
      field_simp [hε] at hlin ⊢
      linarith

/-- Positive-speed specialization of `existsUnique_root_twCharPoly_iff`: for $\sigma > 0$,
$-\sigma \varepsilon \lambda - \varepsilon^2 \lambda^2 = e^{w_+} - \mu$ has a unique real root if
and only if $\sigma = \mathrm{kppMinimalSpeed}\,(\mathrm{twReaction}\,\mu\,w_+)$. -/
theorem existsUnique_root_twCharPoly_pos_iff {μ w_pos ε σ : ℝ} (hμ : 0 < μ)
    (hw : Real.log μ < w_pos) (hε : ε ≠ 0) (hσ : 0 < σ) :
    (∃! lam : ℝ, -σ * ε * lam - ε ^ 2 * lam ^ 2 = Real.exp w_pos - μ) ↔
      σ = kppMinimalSpeed (twReaction μ w_pos) := by
  rw [existsUnique_root_twCharPoly_iff hμ hw hε, kppMinimalSpeed_twReaction hμ hw]
  constructor
  · rintro (hpos | hneg)
    · exact hpos
    · exfalso
      have hnn : 0 ≤ 2 * Real.sqrt (Real.exp w_pos - μ) := by positivity
      linarith
  · exact Or.inl

/-! ### Repaired Eikonal traveling wave (Appendix A, lines 566--585) -/

/-- Right-branch minimal-speed Eikonal slope $p_+ = -\sqrt{v_+ - \mu} = -\sigma_* / 2$, the unique
double root of $-\sigma_* \lambda = \lambda^2 + (v_+ - \mu)$. -/
def eikonalSlopePos (μ v_pos : ℝ) : ℝ :=
  -Real.sqrt (v_pos - μ)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.eikonalSlopePos`. -/
lemma eikonalSlopePos_def (μ v_pos : ℝ) :
    eikonalSlopePos μ v_pos = -Real.sqrt (v_pos - μ) := by rfl

/-- Left-branch minimal-speed Eikonal slope
$p_- = (-2\sqrt{v_+ - \mu} + \sqrt{4(v_+ - \mu) + 4(\mu - v_-)}) / 2$, the unique positive root of
$-\sigma_* \lambda = \lambda^2 + (v_- - \mu)$ with $v_- = \mathrm{vBranchNegOf}\,\mu\,v_+$. -/
def eikonalSlopeNeg (μ v_pos : ℝ) : ℝ :=
  (-2 * Real.sqrt (v_pos - μ) + Real.sqrt (4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos))) / 2

/-- Definitional unfolding of `Papers.arxiv_2209_00100.eikonalSlopeNeg`. -/
lemma eikonalSlopeNeg_def (μ v_pos : ℝ) :
    eikonalSlopeNeg μ v_pos =
      (-2 * Real.sqrt (v_pos - μ) +
        Real.sqrt (4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos))) / 2 := by rfl

/-- Piecewise-linear minimal-speed Eikonal traveling-wave profile
$\varphi(y) = p_- y$ for $y < 0$ and $\varphi(y) = p_+ y$ for $y \ge 0$ (lines 577--582). -/
def eikonalWaveProfile (μ v_pos y : ℝ) : ℝ :=
  if y < 0 then eikonalSlopeNeg μ v_pos * y else eikonalSlopePos μ v_pos * y

/-- Definitional unfolding of `Papers.arxiv_2209_00100.eikonalWaveProfile`. -/
lemma eikonalWaveProfile_def (μ v_pos y : ℝ) :
    eikonalWaveProfile μ v_pos y =
      if y < 0 then eikonalSlopeNeg μ v_pos * y else eikonalSlopePos μ v_pos * y := by rfl

@[simp, grind =]
lemma eikonalWaveProfile_zero (μ v_pos : ℝ) : eikonalWaveProfile μ v_pos 0 = 0 := by
  simp [eikonalWaveProfile]

lemma eikonalWaveProfile_of_neg {μ v_pos y : ℝ} (hy : y < 0) :
    eikonalWaveProfile μ v_pos y = eikonalSlopeNeg μ v_pos * y :=
  ite_eq_left hy

lemma eikonalWaveProfile_of_nonneg {μ v_pos y : ℝ} (hy : 0 ≤ y) :
    eikonalWaveProfile μ v_pos y = eikonalSlopePos μ v_pos * y :=
  ite_eq_right (not_lt.mpr hy)

/-- Continuity of `eikonalWaveProfile μ v_pos` on $\mathbb{R}$. -/
lemma continuous_eikonalWaveProfile (μ v_pos : ℝ) : Continuous (eikonalWaveProfile μ v_pos) := by
  have heq : eikonalWaveProfile μ v_pos = fun y ↦
      if y ≤ 0 then eikonalSlopeNeg μ v_pos * y else eikonalSlopePos μ v_pos * y := by
    ext y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [eikonalWaveProfile_of_neg hy, ite_eq_left hy.le]
    · simp [eikonalWaveProfile]
    · rw [eikonalWaveProfile_of_nonneg hy.le, ite_eq_right (not_le.mpr hy)]
  rw [heq]
  exact Continuous.if_le (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id) continuous_id continuous_const fun x hx ↦ by simp [hx]

/-- Strict negativity $p_+ < 0$ of the right-branch Eikonal slope when $v_+ > \mu$. -/
theorem eikonalSlopePos_neg {μ v_pos : ℝ} (hv : μ < v_pos) :
    eikonalSlopePos μ v_pos < 0 :=
  neg_neg_of_pos (Real.sqrt_pos.mpr (sub_pos.mpr hv))

/-- Strict positivity $p_- > 0$ of the left-branch Eikonal slope when $0 < \mu < v_+$. -/
theorem eikonalSlopeNeg_pos {μ v_pos : ℝ} (hμ : 0 < μ) (hv : μ < v_pos) :
    0 < eikonalSlopeNeg μ v_pos := by
  have hv_pos : 0 < v_pos := hμ.trans hv
  have hv_neg : vBranchNegOf μ v_pos < μ := vBranchNegOf_lt_mu hμ hv_pos hv.ne'
  have h1 : 0 ≤ 2 * Real.sqrt (v_pos - μ) := by positivity
  have hsq1 : (2 * Real.sqrt (v_pos - μ)) ^ 2 = 4 * (v_pos - μ) := by
    rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hv).le]; ring
  have hlt : (2 * Real.sqrt (v_pos - μ)) ^ 2 <
      4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos) := by linarith
  have hsqrt_lt : 2 * Real.sqrt (v_pos - μ) <
      Real.sqrt (4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos)) :=
    (Real.lt_sqrt h1).mpr hlt
  rw [eikonalSlopeNeg_def]
  linarith

/-- Sign condition on the left half-line: $\varphi(y) = p_- y < 0$ for all $y < 0$ when
$0 < \mu < v_+$ (line 579). -/
theorem eikonalWaveProfile_neg_of_neg {μ v_pos y : ℝ} (hμ : 0 < μ) (hv : μ < v_pos)
    (hy : y < 0) : eikonalWaveProfile μ v_pos y < 0 := by
  rw [eikonalWaveProfile_of_neg hy]
  exact mul_neg_of_pos_of_neg (eikonalSlopeNeg_pos hμ hv) hy

/-- Sign condition on the right half-line: $\varphi(y) = p_+ y < 0$ for all $y > 0$ when
$\mu < v_+$ (line 581). -/
theorem eikonalWaveProfile_neg_of_pos {μ v_pos y : ℝ} (hv : μ < v_pos) (hy : 0 < y) :
    eikonalWaveProfile μ v_pos y < 0 := by
  rw [eikonalWaveProfile_of_nonneg hy.le]
  exact mul_neg_of_neg_of_pos (eikonalSlopePos_neg hv) hy

/-- Everywhere nonpositivity $\varphi(y) \le 0$ and strict negativity off the front $y = 0$:
$\varphi(y) = 0 \iff y = 0$ when $0 < \mu < v_+$. -/
theorem eikonalWaveProfile_eq_zero_iff {μ v_pos y : ℝ} (hμ : 0 < μ) (hv : μ < v_pos) :
    eikonalWaveProfile μ v_pos y = 0 ↔ y = 0 := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact ⟨fun h ↦ absurd h (eikonalWaveProfile_neg_of_neg hμ hv hy).ne, fun h ↦ absurd h hy.ne⟩
  · simp
  · exact ⟨fun h ↦ absurd h (eikonalWaveProfile_neg_of_pos hv hy).ne, fun h ↦ absurd h hy.ne'⟩

/-- Derivative of `eikonalWaveProfile μ v_pos` on $(-\infty, 0)$. -/
theorem deriv_eikonalWaveProfile_of_neg {μ v_pos y : ℝ} (hy : y < 0) :
    deriv (eikonalWaveProfile μ v_pos) y = eikonalSlopeNeg μ v_pos := by
  have hev : eikonalWaveProfile μ v_pos =ᶠ[𝓝 y] fun z ↦ eikonalSlopeNeg μ v_pos * z := by
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact eikonalWaveProfile_of_neg hz
  rw [hev.deriv_eq, deriv_const_mul_id]

/-- Derivative of `eikonalWaveProfile μ v_pos` on $(0, +\infty)$. -/
theorem deriv_eikonalWaveProfile_of_pos {μ v_pos y : ℝ} (hy : 0 < y) :
    deriv (eikonalWaveProfile μ v_pos) y = eikonalSlopePos μ v_pos := by
  have hev : eikonalWaveProfile μ v_pos =ᶠ[𝓝 y] fun z ↦ eikonalSlopePos μ v_pos * z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact eikonalWaveProfile_of_nonneg hz.le
  rw [hev.deriv_eq, deriv_const_mul_id]

/-- **Repaired Eikonal ODE on $y < 0$ (repairing line 572 of `arXiv:2209.00100`).**
For $0 < \mu < v_+$ and $y < 0$, with minimal speed $\sigma_* = 2\sqrt{v_+ - \mu}$,
$-\sigma_* \varphi'(y) = (\varphi'(y))^2 + \mathrm{vBranchNegOf}\,\mu\,v_+ - \mu$. -/
theorem eikonalWaveProfile_ode_neg {μ v_pos y : ℝ} (hμ : 0 < μ) (hv : μ < v_pos) (hy : y < 0) :
    -(2 * Real.sqrt (v_pos - μ)) * deriv (eikonalWaveProfile μ v_pos) y =
      deriv (eikonalWaveProfile μ v_pos) y ^ 2 + vBranchNegOf μ v_pos - μ := by
  rw [deriv_eikonalWaveProfile_of_neg hy, eikonalSlopeNeg_def]
  have hv_pos : 0 < v_pos := hμ.trans hv
  have hv_neg : vBranchNegOf μ v_pos < μ := vBranchNegOf_lt_mu hμ hv_pos hv.ne'
  have hdisc_nn : 0 ≤ 4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos) := by linarith
  have hsq1 : Real.sqrt (v_pos - μ) ^ 2 = v_pos - μ := Real.sq_sqrt (sub_pos.mpr hv).le
  have hsq2 : Real.sqrt (4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos)) ^ 2 =
      4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos) := Real.sq_sqrt hdisc_nn
  nlinarith [hsq1, hsq2]

/-- **Repaired Eikonal ODE on $y > 0$ (repairing line 572 of `arXiv:2209.00100`).**
For $\mu \le v_+$ and $y > 0$, with minimal speed $\sigma_* = 2\sqrt{v_+ - \mu}$,
$-\sigma_* \varphi'(y) = (\varphi'(y))^2 + v_+ - \mu$. -/
theorem eikonalWaveProfile_ode_pos {μ v_pos y : ℝ} (hv : μ ≤ v_pos) (hy : 0 < y) :
    -(2 * Real.sqrt (v_pos - μ)) * deriv (eikonalWaveProfile μ v_pos) y =
      deriv (eikonalWaveProfile μ v_pos) y ^ 2 + v_pos - μ := by
  rw [deriv_eikonalWaveProfile_of_pos hy, eikonalSlopePos_def]
  have hsq : Real.sqrt (v_pos - μ) ^ 2 = v_pos - μ := Real.sq_sqrt (sub_nonneg.mpr hv)
  nlinarith [hsq]

/-- **Global PDE form of the repaired Eikonal traveling wave on $x \ne \sigma_* t$.**
Setting $\Phi(t, x) = \varphi(x - \sigma_* t)$ with $\sigma_* = 2\sqrt{v_+ - \mu}$ and
$v_\pm(y) = \mathrm{vBranchNegOf}\,\mu\,v_+$ for $y < 0$, $v_+$ for $y \ge 0$, the Eikonal PDE
$\partial_t \Phi(t, x) = (\partial_x \Phi(t, x))^2 + v_\pm(x - \sigma_* t) - \mu$ holds whenever
$x \ne \sigma_* t$. -/
theorem eikonalWaveProfile_spacetime_pde {μ v_pos t x : ℝ} (hμ : 0 < μ) (hv : μ < v_pos)
    (hne : x ≠ 2 * Real.sqrt (v_pos - μ) * t) :
    deriv (fun s ↦ eikonalWaveProfile μ v_pos (x - 2 * Real.sqrt (v_pos - μ) * s)) t =
      deriv (fun z ↦ eikonalWaveProfile μ v_pos (z - 2 * Real.sqrt (v_pos - μ) * t)) x ^ 2 +
        (if x - 2 * Real.sqrt (v_pos - μ) * t < 0 then vBranchNegOf μ v_pos else v_pos) - μ := by
  set σ := 2 * Real.sqrt (v_pos - μ)
  set y := x - σ * t
  have hy_ne : y ≠ 0 := sub_ne_zero.mpr hne
  rcases lt_or_gt_of_ne hy_ne with hy | hy
  · have hev_t : (fun s ↦ eikonalWaveProfile μ v_pos (x - σ * s)) =ᶠ[𝓝 t]
        fun s ↦ eikonalSlopeNeg μ v_pos * (x - σ * s) := by
      have hcont : Continuous (fun s : ℝ ↦ x - σ * s) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hy)] with s hs
      exact eikonalWaveProfile_of_neg hs
    have hev_x : (fun z ↦ eikonalWaveProfile μ v_pos (z - σ * t)) =ᶠ[𝓝 x]
        fun z ↦ eikonalSlopeNeg μ v_pos * (z - σ * t) := by
      have hcont : Continuous (fun z : ℝ ↦ z - σ * t) := continuous_id.sub continuous_const
      filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hy)] with z hz
      exact eikonalWaveProfile_of_neg hz
    have hdt : deriv (fun s ↦ eikonalSlopeNeg μ v_pos * (x - σ * s)) t =
        -σ * eikonalSlopeNeg μ v_pos := by
      have hd : HasDerivAt (fun s ↦ eikonalSlopeNeg μ v_pos * (x - σ * s))
          (eikonalSlopeNeg μ v_pos * (-σ)) t := by
        simpa using (((hasDerivAt_id t).const_mul σ).const_sub x).const_mul
          (eikonalSlopeNeg μ v_pos)
      rw [hd.deriv]; ring
    have hdx : deriv (fun z ↦ eikonalSlopeNeg μ v_pos * (z - σ * t)) x =
        eikonalSlopeNeg μ v_pos := by
      have hd : HasDerivAt (fun z ↦ eikonalSlopeNeg μ v_pos * (z - σ * t))
          (eikonalSlopeNeg μ v_pos * 1) x :=
        ((hasDerivAt_id x).sub_const (σ * t)).const_mul (eikonalSlopeNeg μ v_pos)
      rw [hd.deriv, mul_one]
    rw [hev_t.deriv_eq, hev_x.deriv_eq, hdt, hdx, ite_eq_left hy]
    have hode := eikonalWaveProfile_ode_neg hμ hv hy
    rwa [deriv_eikonalWaveProfile_of_neg hy] at hode
  · have hev_t : (fun s ↦ eikonalWaveProfile μ v_pos (x - σ * s)) =ᶠ[𝓝 t]
        fun s ↦ eikonalSlopePos μ v_pos * (x - σ * s) := by
      have hcont : Continuous (fun s : ℝ ↦ x - σ * s) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hy)] with s hs
      exact eikonalWaveProfile_of_nonneg hs.le
    have hev_x : (fun z ↦ eikonalWaveProfile μ v_pos (z - σ * t)) =ᶠ[𝓝 x]
        fun z ↦ eikonalSlopePos μ v_pos * (z - σ * t) := by
      have hcont : Continuous (fun z : ℝ ↦ z - σ * t) := continuous_id.sub continuous_const
      filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hy)] with z hz
      exact eikonalWaveProfile_of_nonneg hz.le
    have hdt : deriv (fun s ↦ eikonalSlopePos μ v_pos * (x - σ * s)) t =
        -σ * eikonalSlopePos μ v_pos := by
      have hd : HasDerivAt (fun s ↦ eikonalSlopePos μ v_pos * (x - σ * s))
          (eikonalSlopePos μ v_pos * (-σ)) t := by
        simpa using (((hasDerivAt_id t).const_mul σ).const_sub x).const_mul
          (eikonalSlopePos μ v_pos)
      rw [hd.deriv]; ring
    have hdx : deriv (fun z ↦ eikonalSlopePos μ v_pos * (z - σ * t)) x =
        eikonalSlopePos μ v_pos := by
      have hd : HasDerivAt (fun z ↦ eikonalSlopePos μ v_pos * (z - σ * t))
          (eikonalSlopePos μ v_pos * 1) x :=
        ((hasDerivAt_id x).sub_const (σ * t)).const_mul (eikonalSlopePos μ v_pos)
      rw [hd.deriv, mul_one]
    rw [hev_t.deriv_eq, hev_x.deriv_eq, hdt, hdx, ite_eq_right (not_lt.mpr hy.le)]
    have hode := eikonalWaveProfile_ode_pos hv.le hy
    rwa [deriv_eikonalWaveProfile_of_pos hy] at hode

/-- **Double-root factorization and uniqueness for the repaired right-branch Eikonal polynomial
(repairing line 584 of `arXiv:2209.00100`).**
For $\mu \le v_+$ and $\sigma_* = 2\sqrt{v_+ - \mu}$,
$\lambda^2 + \sigma_* \lambda + (v_+ - \mu) = (\lambda - \mathrm{eikonalSlopePos}\,\mu\,v_+)^2$,
so $-\sigma_* \lambda = \lambda^2 + (v_+ - \mu)$ holds if and only if
$\lambda = \mathrm{eikonalSlopePos}\,\mu\,v_+$. -/
theorem eikonalSlopePos_double_root_iff {μ v_pos lam : ℝ} (hv : μ ≤ v_pos) :
    -(2 * Real.sqrt (v_pos - μ)) * lam = lam ^ 2 + (v_pos - μ) ↔
      lam = eikonalSlopePos μ v_pos := by
  have hsq : Real.sqrt (v_pos - μ) ^ 2 = v_pos - μ := Real.sq_sqrt (sub_nonneg.mpr hv)
  have hfac : lam ^ 2 + 2 * Real.sqrt (v_pos - μ) * lam + (v_pos - μ) =
      (lam - eikonalSlopePos μ v_pos) ^ 2 := by
    rw [eikonalSlopePos_def]; nlinarith [hsq]
  constructor
  · intro h
    have hz : (lam - eikonalSlopePos μ v_pos) ^ 2 = 0 := by linarith [hfac]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    rw [eikonalSlopePos_def]; nlinarith [hsq]

/-- **Uniqueness of the positive root for the repaired left-branch Eikonal polynomial.**
For $0 < \mu < v_+$ and $\sigma_* = 2\sqrt{v_+ - \mu}$, a positive slope $\lambda > 0$ satisfies
$-\sigma_* \lambda = \lambda^2 + (\mathrm{vBranchNegOf}\,\mu\,v_+ - \mu)$ if and only if
$\lambda = \mathrm{eikonalSlopeNeg}\,\mu\,v_+$. -/
theorem eikonalSlopeNeg_pos_root_iff {μ v_pos lam : ℝ} (hμ : 0 < μ) (hv : μ < v_pos) :
    (0 < lam ∧ -(2 * Real.sqrt (v_pos - μ)) * lam =
      lam ^ 2 + (vBranchNegOf μ v_pos - μ)) ↔
      lam = eikonalSlopeNeg μ v_pos := by
  have hv_pos : 0 < v_pos := hμ.trans hv
  have hv_neg : vBranchNegOf μ v_pos < μ := vBranchNegOf_lt_mu hμ hv_pos hv.ne'
  set R := Real.sqrt (4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = 4 * (v_pos - μ) + 4 * (μ - vBranchNegOf μ v_pos) :=
    Real.sq_sqrt (by linarith)
  have hsq1 : Real.sqrt (v_pos - μ) ^ 2 = v_pos - μ := Real.sq_sqrt (sub_pos.mpr hv).le
  constructor
  · rintro ⟨hlam_pos, heq⟩
    have hcomp : (lam + Real.sqrt (v_pos - μ)) ^ 2 = (R / 2) ^ 2 := by nlinarith [hR_sq, hsq1]
    have hpos_lhs : 0 < lam + Real.sqrt (v_pos - μ) :=
      add_pos hlam_pos (Real.sqrt_pos.mpr (sub_pos.mpr hv))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with h1 | h2
    · rw [eikonalSlopeNeg_def]; change lam = (-2 * Real.sqrt (v_pos - μ) + R) / 2; linarith
    · exfalso; linarith [hR_pos]
  · rintro rfl
    refine ⟨eikonalSlopeNeg_pos hμ hv, ?_⟩
    rw [eikonalSlopeNeg_def]
    change -(2 * Real.sqrt (v_pos - μ)) * ((-2 * Real.sqrt (v_pos - μ) + R) / 2) =
      ((-2 * Real.sqrt (v_pos - μ) + R) / 2) ^ 2 + (vBranchNegOf μ v_pos - μ)
    nlinarith [hR_sq, hsq1]

/-! ### Formalization notes refutations (Appendix A, lines 572 & 584) -/

/-- **Refutation of the misprinted polynomial in line 584 of `arXiv:2209.00100`.**
At the minimal speed $\sigma_* = 2\sqrt{v_+ - \mu}$ with $\mu < v_+$, the polynomial
$-\sigma_* \lambda - 2\lambda^2 = v_+ - \mu$ printed on line 584 has discriminant
$\sigma_*^2 - 8(v_+ - \mu) = -4(v_+ - \mu) < 0$ and therefore admits **no real root**
$\lambda \in \mathbb{R}$. -/
theorem no_real_root_paper_eikonalPoly {μ v_pos : ℝ} (hv : μ < v_pos) :
    ¬ ∃ lam : ℝ, -(2 * Real.sqrt (v_pos - μ)) * lam - 2 * lam ^ 2 = v_pos - μ := by
  rintro ⟨lam, hlam⟩
  have hsq : Real.sqrt (v_pos - μ) ^ 2 = v_pos - μ := Real.sq_sqrt (sub_pos.mpr hv).le
  have hnn : 0 ≤ (2 * lam + Real.sqrt (v_pos - μ)) ^ 2 := sq_nonneg _
  have hid : -(2 * Real.sqrt (v_pos - μ)) * lam - 2 * lam ^ 2 =
      Real.sqrt (v_pos - μ) ^ 2 / 2 - (2 * lam + Real.sqrt (v_pos - μ)) ^ 2 / 2 := by ring
  rw [hid, hsq] at hlam
  linarith

/-- Discriminant condition for the paper's misprinted quadratic $-\sigma \lambda - 2\lambda^2 =
v_+ - \mu$: real roots exist if and only if $8(v_+ - \mu) \le \sigma^2$ (which fails at
$\sigma = \sigma_* = 2\sqrt{v_+ - \mu}$ since $\sigma_*^2 = 4(v_+ - \mu) < 8(v_+ - \mu)$). -/
theorem exists_root_paper_eikonalPoly_iff {μ v_pos σ : ℝ} :
    (∃ lam : ℝ, -σ * lam - 2 * lam ^ 2 = v_pos - μ) ↔ 8 * (v_pos - μ) ≤ σ ^ 2 := by
  constructor
  · rintro ⟨lam, hlam⟩
    have hnn : 0 ≤ (4 * lam + σ) ^ 2 := sq_nonneg _
    have hid : (4 * lam + σ) ^ 2 = σ ^ 2 - 8 * (-σ * lam - 2 * lam ^ 2) := by ring
    rw [hid, hlam] at hnn
    linarith
  · intro hdisc
    have hsub : 0 ≤ σ ^ 2 - 8 * (v_pos - μ) := sub_nonneg.mpr hdisc
    refine ⟨(-σ + Real.sqrt (σ ^ 2 - 8 * (v_pos - μ))) / 4, ?_⟩
    have hsq := Real.sq_sqrt hsub
    nlinarith [hsq]

/-- **Refutation of the $+\sigma \varphi'$ sign in line 572 of `arXiv:2209.00100`.**
For any positive speed $\sigma > 0$ and $\mu < v_+$, no negative right-branch slope $p_+ < 0$
(needed for $\varphi(y) = p_+ y < 0$ on $y > 0$, line 581) can satisfy the literal equation
$+\sigma p_+ = p_+^2 + (v_+ - \mu)$, because the left-hand side is strictly negative while the
right-hand side is strictly positive. -/
theorem no_neg_slopes_paper_eikonalEq {μ v_pos σ p_pos : ℝ} (hv : μ < v_pos) (hσ : 0 < σ)
    (hp : p_pos < 0) :
    σ * p_pos ≠ p_pos ^ 2 + v_pos - μ := by
  have hlhs : σ * p_pos < 0 := mul_neg_of_pos_of_neg hσ hp
  have hrhs : 0 < p_pos ^ 2 + v_pos - μ := by nlinarith [sq_nonneg p_pos]
  linarith

/-- **Hopf--Cole viscous Eikonal PDE for the traveling wave (`eq:phieps`, lines 408--410 & 566).**
For $\mu > 0$, $w_+ > \ln \mu$, and $\varepsilon > 0$, the Hopf--Cole transform
$\varphi_\varepsilon(t, x) = \varepsilon \ln(u_\varepsilon(t, x))$ of the minimal-speed
traveling-wave cell density $u_\varepsilon = \mathrm{twWaveU}\,\mu\,w_+\,\varepsilon$ satisfies
$\partial_t \varphi_\varepsilon(t, x) = \varepsilon \partial_{xx}^2 \varphi_\varepsilon(t, x) +
(\partial_x \varphi_\varepsilon(t, x))^2 + v_\varepsilon(t, x) - \mu$ everywhere on
$\mathbb{R} \times \mathbb{R}$. -/
theorem twWave_hopfCole_pde {μ w_pos ε : ℝ} (hμ : 0 < μ) (hw : Real.log μ < w_pos)
    (hε : 0 < ε) (t x : ℝ) :
    deriv (fun s ↦ ε * Real.log (twWaveU μ w_pos ε s x)) t =
      ε * deriv (deriv (fun z ↦ ε * Real.log (twWaveU μ w_pos ε t z))) x +
        deriv (fun z ↦ ε * Real.log (twWaveU μ w_pos ε t z)) x ^ 2 +
        twWaveV μ w_pos ε t x - μ := by
  set u := twWaveU μ w_pos ε
  set v := twWaveV μ w_pos ε
  set σ := kppMinimalSpeed (twReaction μ w_pos)
  set w := twLogProfile μ w_pos ε
  set y := x - σ * t
  have hw_cd3 : ContDiff ℝ 3 w := contDiff_three_twLogProfile hμ hw ε
  have hw_cd2 : ContDiff ℝ 2 w := contDiff_twLogProfile hμ hw ε
  have hw'_cd2 : ContDiff ℝ 2 (deriv w) := by
    have h3 : ContDiff ℝ ((2 : ℕ) + 1) w := by exact_mod_cast hw_cd3
    exact (contDiff_succ_iff_deriv.mp h3).2.2
  have hw_diff : Differentiable ℝ w := hw_cd2.differentiable (by norm_num)
  have hw'_diff : Differentiable ℝ (deriv w) := hw'_cd2.differentiable (by norm_num)
  have hw''_diff : Differentiable ℝ (deriv (deriv w)) := fun z ↦
    (hasDerivAt_deriv_deriv_twLogProfile hμ hw hε.ne' z).differentiableAt
  have hu_pos : ∀ s z, 0 < u s z := fun s z ↦ twWaveU_pos hμ hw hε s z
  have hu_t : HasDerivAt (fun s ↦ u s x) (-σ ^ 2 * deriv (deriv w) y) t := by
    have htime_arg : HasDerivAt (fun s : ℝ ↦ x - σ * s) (-σ) t := by
      simpa using ((hasDerivAt_id t).const_mul σ).const_sub x
    have hcomp : HasDerivAt (fun s ↦ deriv w (x - σ * s)) (deriv (deriv w) y * (-σ)) t := by
      simpa [Function.comp_def] using (hw'_diff y).hasDerivAt.comp t htime_arg
    convert hcomp.const_mul σ using 1
    · ext s; exact twWaveU_def μ w_pos ε s x
    · ring
  have hu_x_deriv : ∀ z, HasDerivAt (u t) (σ * deriv (deriv w) (z - σ * t)) z := fun z ↦ by
    have hcomp : HasDerivAt (fun r ↦ deriv w (r - σ * t))
        (deriv (deriv w) (z - σ * t) * 1) z := by
      simpa [Function.comp_def] using
        (hw'_diff (z - σ * t)).hasDerivAt.comp z ((hasDerivAt_id z).sub_const (σ * t))
    convert hcomp.const_mul σ using 1
    · ext r; exact twWaveU_def μ w_pos ε t r
    · ring
  have hu'_x_deriv : HasDerivAt (deriv (u t)) (σ * deriv (deriv (deriv w)) y) x := by
    have hfun : deriv (u t) = fun z ↦ σ * deriv (deriv w) (z - σ * t) :=
      funext fun z ↦ (hu_x_deriv z).deriv
    rw [hfun]
    have hcomp : HasDerivAt (fun z ↦ deriv (deriv w) (z - σ * t))
        (deriv (deriv (deriv w)) y * 1) x := by
      simpa [Function.comp_def] using
        (hw''_diff y).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (σ * t))
    convert hcomp.const_mul σ using 1; ring
  have hdt : deriv (fun s ↦ ε * Real.log (u s x)) t =
      ε * ((-σ ^ 2 * deriv (deriv w) y) / u t x) :=
    ((hu_t.log (hu_pos t x).ne').const_mul ε).deriv
  have hdx_fun : deriv (fun z ↦ ε * Real.log (u t z)) = fun z ↦ ε * (deriv (u t) z / u t z) := by
    ext z
    exact (((hu_x_deriv z).differentiableAt.hasDerivAt.log (hu_pos t z).ne').const_mul ε).deriv
  have hdx2 : deriv (deriv (fun z ↦ ε * Real.log (u t z))) x =
      ε * ((σ * deriv (deriv (deriv w)) y * u t x - deriv (u t) x * deriv (u t) x) /
        u t x ^ 2) := by
    rw [hdx_fun]
    have hq := ((hu'_x_deriv.div (hu_x_deriv x).differentiableAt.hasDerivAt
      (hu_pos t x).ne').const_mul ε).deriv
    exact hq
  have hode_diff : -σ * ε * deriv (deriv w) y - ε ^ 2 * deriv (deriv (deriv w)) y =
      (Real.exp (w y) - μ) * deriv w y := by
    have hlhs_deriv : HasDerivAt
        (fun z ↦ -σ * ε * deriv w z - ε ^ 2 * deriv (deriv w) z)
        (-σ * ε * deriv (deriv w) y - ε ^ 2 * deriv (deriv (deriv w)) y) y :=
      ((hw'_diff y).hasDerivAt.const_mul (-σ * ε)).fun_sub
        ((hw''_diff y).hasDerivAt.const_mul (ε ^ 2))
    have hrhs_deriv : HasDerivAt
        (fun z ↦ entropyQTilde μ (w z) - entropyQTilde μ w_pos)
        ((Real.exp (w y) - μ) * deriv w y) y := by
      have hcomp : HasDerivAt (fun z ↦ entropyQTilde μ (w z))
          ((Real.exp (w y) - μ) * deriv w y) y := by
        simpa [Function.comp_def] using
          (hasDerivAt_entropyQTilde μ (w y)).comp y (hw_diff y).hasDerivAt
      exact hcomp.sub_const (entropyQTilde μ w_pos)
    have hfun_eq : (fun z ↦ -σ * ε * deriv w z - ε ^ 2 * deriv (deriv w) z) =
        fun z ↦ entropyQTilde μ (w z) - entropyQTilde μ w_pos := by
      ext z; exact twLogProfile_ode hμ hw hε.ne' z
    rw [← hlhs_deriv.deriv, hfun_eq, hrhs_deriv.deriv]
  have hpde : -σ ^ 2 * deriv (deriv w) y - ε * (σ * deriv (deriv (deriv w)) y) =
      ε⁻¹ * u t x * (v t x - μ) := by
    have key : -σ ^ 2 * deriv (deriv w) y - ε * (σ * deriv (deriv (deriv w)) y) =
        ε⁻¹ * σ * (-σ * ε * deriv (deriv w) y - ε ^ 2 * deriv (deriv (deriv w)) y) := by
      field_simp [hε.ne']
    rw [key, hode_diff]
    change ε⁻¹ * σ * ((Real.exp (w y) - μ) * deriv w y) =
      ε⁻¹ * (σ * deriv w y) * (Real.exp (w y) - μ)
    ring
  have hu_ne : u t x ≠ 0 := (hu_pos t x).ne'
  rw [hdt, congrFun hdx_fun x, hdx2]
  have halg : ε * ((-σ ^ 2 * deriv (deriv w) y) / u t x) -
      (ε * (ε * ((σ * deriv (deriv (deriv w)) y * u t x - deriv (u t) x * deriv (u t) x) /
        u t x ^ 2)) + (ε * (deriv (u t) x / u t x)) ^ 2) =
      ε * (-σ ^ 2 * deriv (deriv w) y - ε * (σ * deriv (deriv (deriv w)) y)) / u t x := by
    field_simp [hu_ne]; ring
  have hgoal : ε * (-σ ^ 2 * deriv (deriv w) y - ε * (σ * deriv (deriv (deriv w)) y)) / u t x =
      v t x - μ := by
    rw [hpde]
    field_simp [hε.ne', hu_ne]
  linarith [halg, hgoal]

/-! ### Concrete non-vacuity witness -/

/-- **Concrete intended-domain witness at $\mu = 1, w_+ = 1, \varepsilon = 1 / 10$.**
Verifies jointly that `twReaction 1 1` is a genuine Fisher--KPP nonlinearity with minimal speed
$2\sqrt{e - 1}$, that `(twWaveU 1 1 (1 / 10), twWaveV 1 1 (1 / 10))` is a global classical
solution (`IsDiffSol`) of the coupled nutrient-consumption PDE-ODE system with strictly positive
cell density, and that `eikonalWaveProfile 1 (Real.exp 1)` satisfies the sign conditions and
repaired Eikonal ODE on both sides of the front $y = 0$. -/
theorem travelingWave_concrete_witness :
    IsFisherKPP (twReaction 1 1) ∧
    kppMinimalSpeed (twReaction 1 1) = 2 * Real.sqrt (Real.exp 1 - 1) ∧
    IsDiffSol (1 / 10) 1 (twWaveU 1 1 (1 / 10) 0) (twWaveV 1 1 (1 / 10) 0)
      (twWaveU 1 1 (1 / 10)) (twWaveV 1 1 (1 / 10)) ∧
    (∀ t x, 0 < twWaveU 1 1 (1 / 10) t x) ∧
    (∀ y ≠ 0, eikonalWaveProfile 1 (Real.exp 1) y < 0) ∧
    -(2 * Real.sqrt (Real.exp 1 - 1)) * deriv (eikonalWaveProfile 1 (Real.exp 1)) (-1) =
      deriv (eikonalWaveProfile 1 (Real.exp 1)) (-1) ^ 2 + vBranchNegOf 1 (Real.exp 1) - 1 ∧
    -(2 * Real.sqrt (Real.exp 1 - 1)) * deriv (eikonalWaveProfile 1 (Real.exp 1)) 1 =
      deriv (eikonalWaveProfile 1 (Real.exp 1)) 1 ^ 2 + Real.exp 1 - 1 := by
  have hμ : (0 : ℝ) < 1 := zero_lt_one
  have hw : Real.log 1 < (1 : ℝ) := by simp
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hv : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨isFisherKPP_twReaction hμ hw, kppMinimalSpeed_twReaction hμ hw,
    isDiffSol_twWave hμ hw hε, twWaveU_pos hμ hw hε, ?_,
    eikonalWaveProfile_ode_neg hμ hv (by norm_num),
    eikonalWaveProfile_ode_pos hv.le zero_lt_one⟩
  intro y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · exact eikonalWaveProfile_neg_of_neg hμ hv hlt
  · exact eikonalWaveProfile_neg_of_pos hv hgt

end

end Papers.arxiv_2209_00100
