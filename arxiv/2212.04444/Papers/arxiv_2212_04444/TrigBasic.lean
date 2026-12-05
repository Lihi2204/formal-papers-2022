module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Foundational Trigonometric Monotonicity Lemmas for Planar Frame Potentials

This module formalizes the critical exponent $p_{\mathrm{crit}} = \log 3 / \log 2$, the
critical angle $\theta_c(p)$, and the monotonicity, reflection, and endpoint-minimization
properties of $G_p(\theta)$ and $K_{p,\nu}(\theta)$ from Section 2 of `arXiv:2212.04444v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04444.pCrit`: the critical exponent $\log 3 / \log 2$ and rational bounds
  $4 / 3 < \log 3 / \log 2 < 8 / 5$.
* `Papers.arxiv_2212_04444.thetaC`, `Papers.arxiv_2212_04444.funcG`: $\theta_c(p)$ and
  $G_p(\theta) = \cos^{p - 1}(\theta)\sin(\theta)$, with `lem_GG_a_mono`, `lem_GG_b`,
  `lem_GG_b_lt`, `lem_GG_b_eq_iff`, `lem_GG_c`, and `lem_GG_d`.
* `Papers.arxiv_2212_04444.funcK`, `Papers.arxiv_2212_04444.lem_KK_ge`,
  `Papers.arxiv_2212_04444.lem_KK_gt_of_mem_Ioo`: endpoint minimization of
  $K_{p,\nu}(\theta) = \cos^p(\theta) + \cos^p(\pi / 2 - \nu - \theta)$.

## Source correspondence

* Lemma `\label{GG}` and Equation `\label{equ:G}`: `thetaC`, `funcG`, `lem_GG_a_mono`,
  `lem_GG_b`, `lem_GG_b_lt`, `lem_GG_b_eq_iff`, `lem_GG_c`, `lem_GG_d`.
* Lemma `\label{KK}`: `funcK`, `lem_KK_ge`, `lem_KK_gt_of_mem_Ioo`.

## Formalization Notes

* `errata_lem_GG_b_two`: at $p = 2$, $G_2(\pi / 2 - \theta) = G_2(\theta)$ holds identically
  (in particular at $\theta = \pi / 6 \in (0, \pi / 4)$), while at $p = 1$,
  $G_1(\pi / 2) = 1 > 0 = G_1(0)$; sharp equality characterization is given in `lem_GG_b_eq_iff`.
* `errata_lem_KK_two_zero`: at $(p, \nu) = (2, 0)$, $K_{2,0}(\theta) = 1$ identically (in
  particular at $\theta = \pi / 4 \in (0, \pi / 2)$); strict interior minimization holds for
  $(p, \nu) \neq (2, 0)$ (`lem_KK_gt_of_mem_Ioo`).
-/

public section

namespace Papers.arxiv_2212_04444

/-! ### Critical exponent `pCrit = log 3 / log 2` -/

/-- The critical exponent $\log 3 / \log 2$ governing the planar three-vector phase transition. -/
noncomputable def pCrit : ℝ := Real.log 3 / Real.log 2

/-- Definitional expansion of `pCrit`. -/
theorem pCrit_def : pCrit = Real.log 3 / Real.log 2 := by rfl

/-- Evaluating $2^{\mathrm{pCrit}}$ yields $3$. -/
@[simp]
theorem two_rpow_pCrit : (2 : ℝ) ^ pCrit = 3 := by
  rw [pCrit_def, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmul : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := mul_div_cancel₀ _ hlog2
  rw [hmul, Real.exp_log (by positivity)]

/-- Evaluating $(2^{-1})^{\mathrm{pCrit}}$ yields $3^{-1}$. -/
@[simp]
theorem inv_two_rpow_pCrit : (2 : ℝ)⁻¹ ^ pCrit = 3⁻¹ := by
  rw [Real.inv_rpow (by positivity), two_rpow_pCrit]

/-- Evaluating $(1 / 2)^{\mathrm{pCrit}}$ yields $1 / 3$. -/
theorem half_rpow_pCrit : (1 / 2 : ℝ) ^ pCrit = 1 / 3 := by
  simp [one_div]

/-- Strict lower rational bound $4 / 3 < \log 3 / \log 2$, from $2^4 = 16 < 27 = 3^3$. -/
theorem four_thirds_lt_pCrit : (4 : ℝ) / 3 < pCrit := by
  rw [pCrit_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log ((2 : ℝ) ^ (4 : ℕ)) < Real.log ((3 : ℝ) ^ (3 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlt
  rw [div_lt_div_iff₀ (by positivity) hlog2]
  linarith

/-- Strict upper rational bound $\log 3 / \log 2 < 8 / 5$, from $3^5 = 243 < 256 = 2^8$. -/
theorem pCrit_lt_eight_fifths : pCrit < (8 : ℝ) / 5 := by
  rw [pCrit_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlt
  rw [div_lt_div_iff₀ hlog2 (by positivity)]
  linarith

/-- Positivity of `pCrit`. -/
theorem pCrit_pos : 0 < pCrit := by linarith [four_thirds_lt_pCrit]

/-- Strict bound $1 < \mathrm{pCrit}$. -/
theorem one_lt_pCrit : 1 < pCrit := by linarith [four_thirds_lt_pCrit]

/-- Non-strict bound $1 \le \mathrm{pCrit}$. -/
theorem one_le_pCrit : 1 ≤ pCrit := one_lt_pCrit.le

/-- Strict bound $\mathrm{pCrit} < 173 / 100$. -/
theorem pCrit_lt_173_div_100 : pCrit < 173 / 100 := by linarith [pCrit_lt_eight_fifths]

/-- Non-strict bound $\mathrm{pCrit} \le 173 / 100$. -/
theorem pCrit_le_173_div_100 : pCrit ≤ 173 / 100 := pCrit_lt_173_div_100.le

/-- Strict bound $\mathrm{pCrit} < 2$. -/
theorem pCrit_lt_two : pCrit < 2 := by linarith [pCrit_lt_eight_fifths]


/-! ### Auxiliary function `funcG` and critical angle `thetaC` -/

/-- The critical angle $\theta_c(p) = \arccos \sqrt{(p - 1) / p} \in [0, \pi / 2]$. -/
noncomputable def thetaC (p : ℝ) : ℝ := Real.arccos (Real.sqrt ((p - 1) / p))

/-- The auxiliary function $G_p(\theta) = \cos^{p - 1}(\theta)\sin(\theta)$. -/
noncomputable def funcG (p θ : ℝ) : ℝ := (Real.cos θ) ^ (p - 1) * Real.sin θ

/-- Definitional formula for `thetaC`. -/
theorem thetaC_def (p : ℝ) : thetaC p = Real.arccos (Real.sqrt ((p - 1) / p)) := by rfl

/-- Definitional formula for `funcG`. -/
theorem funcG_def (p θ : ℝ) : funcG p θ = (Real.cos θ) ^ (p - 1) * Real.sin θ := by rfl

/-- Value of `funcG` at $\theta = 0$. -/
@[simp]
theorem funcG_zero (p : ℝ) : funcG p 0 = 0 := by
  simp [funcG_def]

/-- Value of `funcG` at $\theta = \pi / 2$ when $1 < p$. -/
theorem funcG_pi_div_two {p : ℝ} (hp : 1 < p) : funcG p (Real.pi / 2) = 0 := by
  rw [funcG_def, Real.cos_pi_div_two, Real.zero_rpow (by linarith), zero_mul]

/-- Value of `thetaC` at $p = 1$. -/
@[simp]
theorem thetaC_one : thetaC 1 = Real.pi / 2 := by
  simp [thetaC_def]

/-- Cosine of `thetaC p` for $1 \le p$. -/
theorem cos_thetaC {p : ℝ} (hp : 1 ≤ p) :
    Real.cos (thetaC p) = Real.sqrt ((p - 1) / p) := by
  rw [thetaC_def, Real.cos_arccos]
  · linarith [Real.sqrt_nonneg ((p - 1) / p)]
  · rw [Real.sqrt_le_one, div_le_one (by linarith)]
    linarith

/-- Squared cosine of `thetaC p` for $1 \le p$. -/
theorem sq_cos_thetaC {p : ℝ} (hp : 1 ≤ p) :
    (Real.cos (thetaC p)) ^ 2 = (p - 1) / p := by
  rw [cos_thetaC hp, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- For $1 \le p \le 2$, the critical angle $\theta_c(p)$ lies in $[\pi / 4, \pi / 2]$. -/
theorem thetaC_mem_Icc {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    thetaC p ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) := by
  rw [thetaC_def]
  constructor
  · have hle : Real.sqrt ((p - 1) / p) ≤ Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have hdiv : (p - 1) / p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        linarith
      have hsq : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
        ring_nf
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      exact hsq ▸ Real.sqrt_le_sqrt hdiv
    calc Real.pi / 4
        = Real.arccos (Real.cos (Real.pi / 4)) :=
          (Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])).symm
      _ ≤ Real.arccos (Real.sqrt ((p - 1) / p)) := Real.arccos_le_arccos hle
  · exact Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)

/-- For $4 / 3 < p$, the critical angle satisfies $\theta_c(p) < \pi / 3$. -/
theorem thetaC_lt_pi_div_three {p : ℝ} (hp₁ : 4 / 3 < p) :
    thetaC p < Real.pi / 3 := by
  rw [thetaC_def]
  have hdiv : 1 / 4 < (p - 1) / p := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    linarith
  have hlt : Real.cos (Real.pi / 3) < Real.sqrt ((p - 1) / p) := by
    rw [Real.cos_pi_div_three]
    have h4 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      norm_num
    rw [h4]
    exact Real.sqrt_lt_sqrt (by positivity) hdiv
  have hub : Real.sqrt ((p - 1) / p) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by linarith)]
    linarith
  calc Real.arccos (Real.sqrt ((p - 1) / p))
      < Real.arccos (Real.cos (Real.pi / 3)) :=
        Real.arccos_lt_arccos (by rw [Real.cos_pi_div_three]; norm_num) hlt hub
    _ = Real.pi / 3 := Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

private lemma continuous_funcG {p : ℝ} (hp : 1 ≤ p) : Continuous (funcG p) := by
  unfold funcG
  exact (Real.continuous_cos.rpow_const fun _ ↦ Or.inr (by linarith)).mul Real.continuous_sin

private lemma hasDerivAt_funcG {p θ : ℝ} (hp : p ≠ 0) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (funcG p)
      (p * (Real.cos θ) ^ (p - 2) * ((Real.cos θ) ^ 2 - (p - 1) / p)) θ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hd1 : HasDerivAt (fun t ↦ (Real.cos t) ^ (p - 1))
      ((p - 1) * (Real.cos θ) ^ (p - 2) * (-Real.sin θ)) θ := by
    have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hcos.ne')).comp θ
      (Real.hasDerivAt_cos θ)
    exact h.congr_deriv (by rw [show p - 1 - 1 = p - 2 by ring])
  have hd := hd1.mul (Real.hasDerivAt_sin θ)
  unfold funcG
  refine hd.congr_deriv ?_
  have hpow : (Real.cos θ) ^ (p - 1) = (Real.cos θ) ^ (p - 2) * Real.cos θ := by
    have hp1 : p - 1 = (p - 2) + 1 := by ring
    rw [hp1, Real.rpow_add_one hcos.ne']
  have hsin : Real.sin θ * Real.sin θ = 1 - (Real.cos θ) ^ 2 := by
    rw [← sq, Real.sin_sq]
  calc (p - 1) * Real.cos θ ^ (p - 2) * -Real.sin θ * Real.sin θ +
        Real.cos θ ^ (p - 1) * Real.cos θ
      = -(p - 1) * Real.cos θ ^ (p - 2) * (Real.sin θ * Real.sin θ) +
          (Real.cos θ ^ (p - 2) * Real.cos θ) * Real.cos θ := by rw [hpow]; ring
    _ = Real.cos θ ^ (p - 2) * (p * (Real.cos θ) ^ 2 - (p - 1)) := by rw [hsin]; ring
    _ = p * Real.cos θ ^ (p - 2) * ((Real.cos θ) ^ 2 - (p - 1) / p) := by
        field_simp [hp]

/-- Strict monotonicity of $G_p$ on $[0, \theta_c(p)]$ and strict antitonicity on
$[\theta_c(p), \pi / 2]$ for $1 \le p \le 2$. -/
theorem lem_GG_a_mono {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    StrictMonoOn (funcG p) (Set.Icc 0 (thetaC p)) ∧
      StrictAntiOn (funcG p) (Set.Icc (thetaC p) (Real.pi / 2)) := by
  have hp0 : p ≠ 0 := by linarith
  have hθc := thetaC_mem_Icc hp₁ hp₂
  have hcont := continuous_funcG hp₁
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    have hθ_Ioo : θ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hθ.1, lt_of_lt_of_le hθ.2 hθc.2⟩
    rw [(hasDerivAt_funcG hp0 hθ_Ioo).deriv]
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ_Ioo.2⟩
    have hcos_lt : Real.cos (thetaC p) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ_Ioo.2, Real.pi_pos]⟩
        ⟨by linarith [hθc.1, Real.pi_pos], by linarith [hθc.2, Real.pi_pos]⟩ hθ.2
    have hcos_θc_nonneg : 0 ≤ Real.cos (thetaC p) := by
      rw [cos_thetaC hp₁]; exact Real.sqrt_nonneg _
    have hsq_lt : (p - 1) / p < (Real.cos θ) ^ 2 := by
      rw [← sq_cos_thetaC hp₁]
      nlinarith
    exact mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hcos_pos _))
      (sub_pos.mpr hsq_lt)
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ
    have hθ_Ioo : θ ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le (by positivity) (hθc.1.trans hθ.1.le), hθ.2⟩
    rw [(hasDerivAt_funcG hp0 hθ_Ioo).deriv]
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_Ioo.1, Real.pi_pos], hθ.2⟩
    have hcos_lt : Real.cos θ < Real.cos (thetaC p) :=
      Real.strictAntiOn_cos ⟨by linarith [hθc.1, Real.pi_pos], by linarith [hθc.2, Real.pi_pos]⟩
        ⟨hθ_Ioo.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
    have hsq_lt : (Real.cos θ) ^ 2 < (p - 1) / p := by
      rw [← sq_cos_thetaC hp₁]
      nlinarith
    exact mul_neg_of_pos_of_neg
      (mul_pos (by linarith) (Real.rpow_pos_of_pos hcos_pos _)) (sub_neg.mpr hsq_lt)

/-- Non-strict monotonicity and antitonicity of $G_p$ on $[0, \theta_c(p)]$ and
$[\theta_c(p), \pi / 2]$ for $1 \le p \le 2$. -/
theorem lem_GG_a_monotoneOn {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    MonotoneOn (funcG p) (Set.Icc 0 (thetaC p)) ∧
      AntitoneOn (funcG p) (Set.Icc (thetaC p) (Real.pi / 2)) :=
  ⟨(lem_GG_a_mono hp₁ hp₂).1.monotoneOn, (lem_GG_a_mono hp₁ hp₂).2.antitoneOn⟩

private lemma funcG_pi_div_two_sub_sub_eq {p θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (Real.pi / 4)) :
    funcG p (Real.pi / 2 - θ) - funcG p θ =
      (Real.sin θ) ^ (p - 1) * (Real.cos θ) ^ (p - 1) *
        ((Real.cos θ) ^ (2 - p) - (Real.sin θ) ^ (2 - p)) := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin_split : Real.sin θ = (Real.sin θ) ^ (p - 1) * (Real.sin θ) ^ (2 - p) := by
    rw [← Real.rpow_add hsin_pos, show (p - 1) + (2 - p) = (1 : ℝ) by ring, Real.rpow_one]
  have hcos_split : Real.cos θ = (Real.cos θ) ^ (p - 1) * (Real.cos θ) ^ (2 - p) := by
    rw [← Real.rpow_add hcos_pos, show (p - 1) + (2 - p) = (1 : ℝ) by ring, Real.rpow_one]
  rw [funcG_def, funcG_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  calc (Real.sin θ) ^ (p - 1) * Real.cos θ - (Real.cos θ) ^ (p - 1) * Real.sin θ
      = (Real.sin θ) ^ (p - 1) * ((Real.cos θ) ^ (p - 1) * (Real.cos θ) ^ (2 - p)) -
          (Real.cos θ) ^ (p - 1) * ((Real.sin θ) ^ (p - 1) * (Real.sin θ) ^ (2 - p)) := by
        rw [← hcos_split, ← hsin_split]
    _ = (Real.sin θ) ^ (p - 1) * (Real.cos θ) ^ (p - 1) *
          ((Real.cos θ) ^ (2 - p) - (Real.sin θ) ^ (2 - p)) := by ring

/-- For $1 \le p \le 2$ and $\theta \in [0, \pi / 4]$, $G_p(\theta) \le G_p(\pi / 2 - \theta)$. -/
theorem lem_GG_b {p θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hθ : θ ∈ Set.Icc 0 (Real.pi / 4)) :
    funcG p θ ≤ funcG p (Real.pi / 2 - θ) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · rcases eq_or_lt_of_le hp₁ with rfl | hp_gt
    · rw [funcG_zero, funcG_def, sub_zero, show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero,
        Real.sin_pi_div_two]
      norm_num
    · rw [funcG_zero, sub_zero, funcG_pi_div_two hp_gt]
  · rw [← sub_nonneg, funcG_pi_div_two_sub_sub_eq ⟨hθ_pos, hθ.2⟩]
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ_pos, by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_pos, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hsin_le_cos : Real.sin θ ≤ Real.cos θ := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hθ_pos, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ_pos, Real.pi_pos]⟩ (by linarith [hθ.2])
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hsin_pos.le _) (Real.rpow_nonneg hcos_pos.le _))
      (sub_nonneg.mpr (Real.rpow_le_rpow hsin_pos.le hsin_le_cos (by linarith)))

/-- Strict interior reflection inequality: for $p < 2$ and $\theta \in (0, \pi / 4)$,
$G_p(\theta) < G_p(\pi / 2 - \theta)$. -/
theorem lem_GG_b_lt {p θ : ℝ} (hp₂ : p < 2)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4)) :
    funcG p θ < funcG p (Real.pi / 2 - θ) := by
  rw [← sub_pos, funcG_pi_div_two_sub_sub_eq ⟨hθ.1, hθ.2.le⟩]
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin_lt_cos : Real.sin θ < Real.cos θ := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.strictMonoOn_sin
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩ (by linarith [hθ.2])
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hsin_pos _) (Real.rpow_pos_of_pos hcos_pos _))
    (sub_pos.mpr (Real.rpow_lt_rpow hsin_pos.le hsin_lt_cos (by linarith)))

/-- Sharp equality characterization: for $1 \le p < 2$ and $\theta \in [0, \pi / 4]$,
$G_p(\pi / 2 - \theta) = G_p(\theta)$ holds if and only if $\theta = \pi / 4$ or
($1 < p$ and $\theta = 0$). -/
theorem lem_GG_b_eq_iff {p θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p < 2)
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 4)) :
    funcG p (Real.pi / 2 - θ) = funcG p θ ↔ θ = Real.pi / 4 ∨ (1 < p ∧ θ = 0) := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · right
      refine ⟨lt_of_le_of_ne hp₁ (fun hp_eq ↦ ?_), rfl⟩
      subst hp_eq
      rw [funcG_zero, funcG_def, sub_zero, show (1 : ℝ) - 1 = 0 by norm_num,
        Real.rpow_zero, Real.sin_pi_div_two, mul_one] at heq
      norm_num at heq
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
      · left; rfl
      · exact absurd heq (lem_GG_b_lt hp₂ ⟨hθ_pos, hθ_lt⟩).ne'
  · rintro (rfl | ⟨hp_gt, rfl⟩)
    · exact congrArg (funcG p) (by ring)
    · rw [sub_zero, funcG_pi_div_two hp_gt, funcG_zero]

/-- Boundary counterexample at $p = 2$: $G_2(\pi / 2 - \theta) = G_2(\theta)$ for all $\theta$,
and in particular at the interior point $\theta = \pi / 6 \in (0, \pi / 4)$. -/
theorem errata_lem_GG_b_two :
    Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 4) ∧
      funcG 2 (Real.pi / 2 - Real.pi / 6) = funcG 2 (Real.pi / 6) ∧
      ∀ θ : ℝ, funcG 2 (Real.pi / 2 - θ) = funcG 2 θ := by
  have hsymm : ∀ θ : ℝ, funcG 2 (Real.pi / 2 - θ) = funcG 2 θ := fun θ ↦ by
    rw [funcG_def, funcG_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm]
  exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, hsymm _, hsymm⟩

private noncomputable def funcGDeriv1 (p θ : ℝ) : ℝ :=
  p * (Real.cos θ) ^ p - (p - 1) * (Real.cos θ) ^ (p - 2)

private noncomputable def funcGDeriv2 (p θ : ℝ) : ℝ :=
  -Real.sin θ * (p ^ 2 * (Real.cos θ) ^ (p - 1) + (p - 1) * (2 - p) * (Real.cos θ) ^ (p - 3))

private noncomputable def funcGDeriv3 (p θ : ℝ) : ℝ :=
  (Real.cos θ) ^ (p - 4) *
    (-p ^ 3 * (Real.cos θ) ^ 4 + (p - 1) * (p ^ 2 + (2 - p) ^ 2) * (Real.cos θ) ^ 2 -
      (p - 1) * (2 - p) * (3 - p))

private lemma hasDerivAt_funcG_eq_deriv1 {p θ : ℝ} (hp : p ≠ 0) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (funcG p) (funcGDeriv1 p θ) θ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  refine (hasDerivAt_funcG hp hθ).congr_deriv ?_
  unfold funcGDeriv1
  have hp2 : (Real.cos θ) ^ p = (Real.cos θ) ^ (p - 2) * (Real.cos θ) ^ 2 := by
    rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_add hcos]
    congr 1; push_cast; ring
  rw [hp2]
  field_simp [hp]

private lemma hasDerivAt_funcGDeriv1 {p θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (funcGDeriv1 p) (funcGDeriv2 p θ) θ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  unfold funcGDeriv1 funcGDeriv2
  have hd1 := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hcos.ne')).comp θ
    (Real.hasDerivAt_cos θ)).const_mul p
  have hd2 := ((Real.hasDerivAt_rpow_const (p := p - 2) (Or.inl hcos.ne')).comp θ
    (Real.hasDerivAt_cos θ)).const_mul (p - 1)
  refine (hd1.sub hd2).congr_deriv ?_
  have hexp : p - 2 - 1 = p - 3 := by ring
  rw [hexp]
  ring

private lemma hasDerivAt_funcGDeriv2 {p θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (funcGDeriv2 p) (funcGDeriv3 p θ) θ := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  unfold funcGDeriv2 funcGDeriv3
  have hd_sin : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
  have hd_c1 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hcos.ne')).comp θ
    (Real.hasDerivAt_cos θ)).const_mul (p ^ 2)
  have hd_c2 := ((Real.hasDerivAt_rpow_const (p := p - 3) (Or.inl hcos.ne')).comp θ
    (Real.hasDerivAt_cos θ)).const_mul ((p - 1) * (2 - p))
  refine (hd_sin.mul (hd_c1.add hd_c2)).congr_deriv ?_
  dsimp only [Pi.add_apply, Function.comp_apply]
  have he1 : p - 1 - 1 = p - 2 := by ring
  have he2 : p - 3 - 1 = p - 4 := by ring
  rw [he1, he2]
  have hc1 : Real.cos θ ^ (p - 1) = Real.cos θ ^ (p - 4) * Real.cos θ ^ 3 := by
    rw [← Real.rpow_natCast (Real.cos θ) 3, ← Real.rpow_add hcos]
    congr 1; push_cast; ring
  have hc2 : Real.cos θ ^ (p - 2) = Real.cos θ ^ (p - 4) * Real.cos θ ^ 2 := by
    rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_add hcos]
    congr 1; push_cast; ring
  have hc3 : Real.cos θ ^ (p - 3) = Real.cos θ ^ (p - 4) * Real.cos θ := by
    have h41 : p - 3 = (p - 4) + 1 := by ring
    rw [h41, Real.rpow_add_one hcos.ne']
  rw [hc1, hc2, hc3]
  ring_nf
  rw [Real.sin_sq]
  ring

private lemma funcGDeriv3_nonpos {p θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 173 / 100)
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    funcGDeriv3 p θ ≤ 0 := by
  unfold funcGDeriv3
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  set u : ℝ := (Real.cos θ) ^ 2
  have hu : (Real.cos θ) ^ 4 = u ^ 2 := by unfold u; ring
  rw [hu]
  have hquad : -p ^ 3 * u ^ 2 + (p - 1) * (p ^ 2 + (2 - p) ^ 2) * u -
      (p - 1) * (2 - p) * (3 - p) ≤ 0 := by
    have hp3 : 0 < p ^ 3 := by positivity
    have hsq : p ^ 3 * (-p ^ 3 * u ^ 2 + (p - 1) * (p ^ 2 + (2 - p) ^ 2) * u -
        (p - 1) * (2 - p) * (3 - p)) =
        -(p ^ 3 * u - (p - 1) * (p ^ 2 - 2 * p + 2)) ^ 2 +
          2 * (p - 1) * (3 * p ^ 3 - 8 * p ^ 2 + 6 * p - 2) := by ring
    have hcub : 3 * p ^ 3 - 8 * p ^ 2 + 6 * p - 2 < 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp₂) (sq_nonneg (p - 1 / 2))]
    have hprod_nonpos : p ^ 3 * (-p ^ 3 * u ^ 2 + (p - 1) * (p ^ 2 + (2 - p) ^ 2) * u -
        (p - 1) * (2 - p) * (3 - p)) ≤ 0 := by
      rw [hsq]
      nlinarith [sq_nonneg (p ^ 3 * u - (p - 1) * (p ^ 2 - 2 * p + 2))]
    exact nonpos_of_mul_nonpos_right hprod_nonpos hp3
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hcos.le _) hquad

/-- Asymmetric comparison around $\theta_c(p)$ on the closed interval $[0, \pi / 2 - \theta_c(p)]$:
for $1 \le p \le 173 / 100$ and $0 \le \alpha \le \pi / 2 - \theta_c(p)$,
$G_p(\theta_c(p) + \alpha) \le G_p(\theta_c(p) - \alpha)$. -/
theorem lem_GG_c_le {p α : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 173 / 100) (hα₀ : 0 ≤ α)
    (hα₁ : thetaC p + α ≤ Real.pi / 2) :
    funcG p (thetaC p + α) ≤ funcG p (thetaC p - α) := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p ≤ 2 := by linarith
  have hθc := thetaC_mem_Icc hp₁ hp2
  have hg2_anti : AntitoneOn (funcGDeriv2 p) (Set.Ioo 0 (Real.pi / 2)) := by
    have hd : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt (funcGDeriv2 p) (funcGDeriv3 p θ) θ :=
      fun θ hθ ↦ hasDerivAt_funcGDeriv2 hθ
    have hdiff : DifferentiableOn ℝ (funcGDeriv2 p) (Set.Ioo 0 (Real.pi / 2)) :=
      fun θ hθ ↦ (hd θ hθ).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (Real.pi / 2)) hdiff.continuousOn
      (by rwa [interior_Ioo]) (fun θ hθ ↦ ?_)
    rw [interior_Ioo] at hθ
    rw [(hd θ hθ).deriv]
    exact funcGDeriv3_nonpos hp₁ hp₂ hθ
  set SG : ℝ → ℝ := fun t ↦ funcG p (thetaC p - t) - funcG p (thetaC p + t)
  have hSG_cont : Continuous SG := by
    unfold SG
    exact ((continuous_funcG hp₁).comp (continuous_const.sub continuous_id)).sub
      ((continuous_funcG hp₁).comp (continuous_const.add continuous_id))
  have hSG_deriv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2 - thetaC p),
      HasDerivAt SG (-funcGDeriv1 p (thetaC p - t) - funcGDeriv1 p (thetaC p + t)) t := by
    intro t ht
    have hminus : thetaC p - t ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by linarith [ht.2, hθc.1], by linarith [ht.1, hθc.2]⟩
    have hplus : thetaC p + t ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by linarith [ht.1, hθc.1, Real.pi_pos], by linarith [ht.2]⟩
    have hd_sub : HasDerivAt (fun s ↦ thetaC p - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (thetaC p)
    have hd_add : HasDerivAt (fun s ↦ thetaC p + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (thetaC p)
    have h1 := (hasDerivAt_funcG_eq_deriv1 hp0 hminus).comp t hd_sub
    have h2 := (hasDerivAt_funcG_eq_deriv1 hp0 hplus).comp t hd_add
    exact (h1.sub h2).congr_deriv (by ring)
  have hSG_mono : MonotoneOn SG (Set.Icc 0 (Real.pi / 2 - thetaC p)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hSG_cont.continuousOn
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hSG_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hSG_deriv t ht).deriv]
      have hminus : thetaC p - t ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨by linarith [ht.2, hθc.1], by linarith [ht.1, hθc.2]⟩
      have hplus : thetaC p + t ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨by linarith [ht.1, hθc.1, Real.pi_pos], by linarith [ht.2]⟩
      have hθc_Ioo : thetaC p ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨by linarith [hθc.1, Real.pi_pos], by linarith [ht.1, ht.2]⟩
      have hg1_θc : funcGDeriv1 p (thetaC p) = 0 := by
        have h1 := (hasDerivAt_funcG hp0 hθc_Ioo).unique
          (hasDerivAt_funcG_eq_deriv1 hp0 hθc_Ioo)
        rw [← h1, sq_cos_thetaC hp₁, sub_self, mul_zero]
      have hd_g1 : ∀ s ∈ Set.Ioo 0 (Real.pi / 2),
          HasDerivAt (funcGDeriv1 p) (funcGDeriv2 p s) s := fun s hs ↦ hasDerivAt_funcGDeriv1 hs
      have hsub1 : Set.Icc (thetaC p - t) (thetaC p) ⊆ Set.Ioo 0 (Real.pi / 2) :=
        fun s hs ↦ ⟨lt_of_lt_of_le hminus.1 hs.1, lt_of_le_of_lt hs.2 hθc_Ioo.2⟩
      have hsub2 : Set.Icc (thetaC p) (thetaC p + t) ⊆ Set.Ioo 0 (Real.pi / 2) :=
        fun s hs ↦ ⟨lt_of_lt_of_le hθc_Ioo.1 hs.1, lt_of_le_of_lt hs.2 hplus.2⟩
      obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope (funcGDeriv1 p) (funcGDeriv2 p)
        (by linarith [ht.1])
        (fun s hs ↦ (hd_g1 s (hsub1 hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd_g1 s (hsub1 (Set.Ioo_subset_Icc_self hs)))
      obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope (funcGDeriv1 p) (funcGDeriv2 p)
        (by linarith [ht.1])
        (fun s hs ↦ (hd_g1 s (hsub2 hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hd_g1 s (hsub2 (Set.Ioo_subset_Icc_self hs)))
      have hle_g2 : funcGDeriv2 p ξ₂ ≤ funcGDeriv2 p ξ₁ :=
        hg2_anti (hsub1 (Set.Ioo_subset_Icc_self hξ₁))
          (hsub2 (Set.Ioo_subset_Icc_self hξ₂)) (hξ₁.2.trans hξ₂.1).le
      have heq1 : thetaC p - (thetaC p - t) = t := by ring
      have heq2 : thetaC p + t - thetaC p = t := by ring
      rw [hg1_θc, heq1] at hslope₁
      rw [hg1_θc, heq2] at hslope₂
      have ht_pos : 0 < t := ht.1
      have hmul1 : t * funcGDeriv2 p ξ₁ = -funcGDeriv1 p (thetaC p - t) := by
        rw [hslope₁]; field_simp [ht_pos.ne']; ring
      have hmul2 : t * funcGDeriv2 p ξ₂ = funcGDeriv1 p (thetaC p + t) := by
        rw [hslope₂]; field_simp [ht_pos.ne']; ring
      nlinarith
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2 - thetaC p) := ⟨le_rfl, by linarith⟩
  have hα : α ∈ Set.Icc 0 (Real.pi / 2 - thetaC p) := ⟨hα₀, by linarith⟩
  have hle := hSG_mono h0 hα hα₀
  have hSG0 : SG 0 = 0 := by simp [SG]
  rw [hSG0] at hle
  exact sub_nonneg.mp hle

/-- Asymmetric comparison around $\theta_c(p)$: for $1 \le p \le 173 / 100$ and $\alpha > 0$ with
$\theta_c(p) + \alpha < \pi / 2$, $G_p(\theta_c(p) + \alpha) \le G_p(\theta_c(p) - \alpha)$. -/
theorem lem_GG_c {p α : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 173 / 100) (hα₀ : 0 < α)
    (hα₁ : thetaC p + α < Real.pi / 2) :
    funcG p (thetaC p + α) ≤ funcG p (thetaC p - α) :=
  lem_GG_c_le hp₁ hp₂ hα₀.le hα₁.le

/-- Midpoint bound for equal values of $G_p$: if $1 \le p \le 173 / 100$ and
$0 \le x \le \theta_c(p) \le y \le \pi / 2$ satisfy $G_p(x) = G_p(y)$, then
$(x + y) / 2 \le \theta_c(p)$. -/
theorem lem_GG_d {p x y : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 173 / 100) (hx : 0 ≤ x)
    (hy : y ≤ Real.pi / 2) (hx_le : x ≤ thetaC p) (hy_ge : thetaC p ≤ y)
    (hG : funcG p x = funcG p y) :
    (x + y) / 2 ≤ thetaC p := by
  have hp2 : p ≤ 2 := by linarith
  have hθc := thetaC_mem_Icc hp₁ hp2
  have hc := lem_GG_c_le hp₁ hp₂ (sub_nonneg.mpr hy_ge)
    (by ring_nf; linarith : thetaC p + (y - thetaC p) ≤ Real.pi / 2)
  have hy_add : thetaC p + (y - thetaC p) = y := by ring
  have hy_sub : thetaC p - (y - thetaC p) = 2 * thetaC p - y := by ring
  rw [hy_add, hy_sub, ← hG] at hc
  have hmem_x : x ∈ Set.Icc 0 (thetaC p) := ⟨hx, hx_le⟩
  have hmem_sym : 2 * thetaC p - y ∈ Set.Icc 0 (thetaC p) :=
    ⟨by linarith [hθc.1], by linarith⟩
  have hle : x ≤ 2 * thetaC p - y :=
    ((lem_GG_a_mono hp₁ hp2).1.le_iff_le hmem_x hmem_sym).mp hc
  linarith

/-! ### Auxiliary function `funcK` -/

/-- The auxiliary function $K_{p,\nu}(\theta) = \cos^p(\theta) + \cos^p(\pi / 2 - \nu - \theta)$. -/
noncomputable def funcK (p ν θ : ℝ) : ℝ :=
  (Real.cos θ) ^ p + (Real.cos (Real.pi / 2 - ν - θ)) ^ p

/-- Definitional formula for `funcK`. -/
theorem funcK_def (p ν θ : ℝ) :
    funcK p ν θ = (Real.cos θ) ^ p + (Real.cos (Real.pi / 2 - ν - θ)) ^ p := by rfl

/-- Symmetry $K_{p,\nu}(\pi / 2 - \nu - \theta) = K_{p,\nu}(\theta)$. -/
theorem funcK_symm (p ν θ : ℝ) :
    funcK p ν (Real.pi / 2 - ν - θ) = funcK p ν θ := by
  rw [funcK_def, funcK_def, show Real.pi / 2 - ν - (Real.pi / 2 - ν - θ) = θ by ring, add_comm]

/-- Left endpoint value $K_{p,\nu}(0) = 1 + \sin^p(\nu)$. -/
theorem funcK_zero (p ν : ℝ) : funcK p ν 0 = 1 + (Real.sin ν) ^ p := by
  rw [funcK_def, Real.cos_zero, Real.one_rpow, sub_zero, Real.cos_pi_div_two_sub]

/-- Right endpoint value $K_{p,\nu}(\pi / 2 - \nu) = 1 + \sin^p(\nu)$. -/
theorem funcK_right_endpoint (p ν : ℝ) :
    funcK p ν (Real.pi / 2 - ν) = 1 + (Real.sin ν) ^ p := by
  rw [← sub_zero (Real.pi / 2 - ν), funcK_symm, funcK_zero]

/-- Boundary counterexample at $(p, \nu) = (2, 0)$: $K_{2,0}(\theta) = 1$ for all $\theta$, and in
particular at the interior midpoint $\theta = \pi / 4 \in (0, \pi / 2)$. -/
theorem errata_lem_KK_two_zero :
    Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2 - 0) ∧
      funcK 2 0 (Real.pi / 4) = 1 + (Real.sin 0) ^ (2 : ℝ) ∧
      ∀ θ : ℝ, funcK 2 0 θ = 1 := by
  have hall : ∀ θ : ℝ, funcK 2 0 θ = 1 := fun θ ↦ by
    rw [funcK_def, sub_zero, Real.cos_pi_div_two_sub, Real.rpow_two, Real.rpow_two,
      Real.cos_sq_add_sin_sq]
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_, hall⟩
  rw [hall, Real.sin_zero, Real.zero_rpow (by norm_num), add_zero]

/-- Strict interior minimization of $K_{p,\nu}$: for $1 \le p \le 2$, $0 \le \nu \le \pi / 2$,
$(p, \nu) \neq (2, 0)$, and $\theta \in (0, \pi / 2 - \nu)$,
$1 + \sin^p(\nu) < K_{p,\nu}(\theta)$. -/
theorem lem_KK_gt_of_mem_Ioo {p ν θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ Real.pi / 2) (hne : ¬ (p = 2 ∧ ν = 0))
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2 - ν)) :
    1 + (Real.sin ν) ^ p < funcK p ν θ := by
  have hp_pos : 0 < p := by linarith
  have hθc := thetaC_mem_Icc hp₁ hp₂
  have hcont : Continuous (funcK p ν) := by
    unfold funcK
    exact (Real.continuous_cos.rpow_const fun _ ↦ Or.inr hp_pos.le).add
      ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).rpow_const
        fun _ ↦ Or.inr hp_pos.le)
  have hmono : StrictMonoOn (funcK p ν) (Set.Icc 0 ((Real.pi / 2 - ν) / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_Ioo : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht.1, by linarith [ht.2, hν₀]⟩
    have hcomp_Ioo : Real.pi / 2 - ν - t ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by linarith [ht.2], by linarith [ht.1, hν₀]⟩
    have hcos_t : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht_Ioo.2⟩
    have hcos_c : 0 < Real.cos (Real.pi / 2 - ν - t) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hcomp_Ioo.1, Real.pi_pos], hcomp_Ioo.2⟩
    have hd1 : HasDerivAt (fun s ↦ (Real.cos s) ^ p) (-p * funcG p t) t := by
      have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hcos_t.ne')).comp t
        (Real.hasDerivAt_cos t)
      exact h.congr_deriv (by rw [funcG_def]; ring)
    have hd2 : HasDerivAt (fun s ↦ (Real.cos (Real.pi / 2 - ν - s)) ^ p)
        (p * funcG p (Real.pi / 2 - ν - t)) t := by
      have hsub : HasDerivAt (fun s ↦ Real.pi / 2 - ν - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (Real.pi / 2 - ν)
      have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hcos_c.ne')).comp t
        ((Real.hasDerivAt_cos _).comp t hsub)
      exact h.congr_deriv (by rw [funcG_def]; ring)
    have hderiv : HasDerivAt (funcK p ν)
        (p * (funcG p (Real.pi / 2 - ν - t) - funcG p t)) t := by
      unfold funcK
      exact (hd1.add hd2).congr_deriv (by ring)
    rw [hderiv.deriv]
    refine mul_pos hp_pos (sub_pos.mpr ?_)
    have ht_lt_pi4 : t < Real.pi / 4 := by linarith [ht.2, hν₀]
    by_cases hle : Real.pi / 2 - ν - t ≤ thetaC p
    · exact (lem_GG_a_mono hp₁ hp₂).1 ⟨ht.1.le, ht_lt_pi4.le.trans hθc.1⟩
        ⟨hcomp_Ioo.1.le, hle⟩ (by linarith [ht.2])
    · push Not at hle
      have hb_le := lem_GG_b hp₁ hp₂ ⟨ht.1.le, ht_lt_pi4.le⟩
      have ha_le : funcG p (Real.pi / 2 - t) ≤ funcG p (Real.pi / 2 - ν - t) :=
        (lem_GG_a_mono hp₁ hp₂).2.antitoneOn ⟨hle.le, hcomp_Ioo.2.le⟩
          ⟨by linarith [hle, hν₀], by linarith [ht.1]⟩ (by linarith [hν₀])
      rcases eq_or_lt_of_le hp₂ with rfl | hp_lt
      · have hν_pos : 0 < ν := lt_of_le_of_ne hν₀ (fun h0 ↦ hne ⟨rfl, h0.symm⟩)
        have ha_lt : funcG 2 (Real.pi / 2 - t) < funcG 2 (Real.pi / 2 - ν - t) :=
          (lem_GG_a_mono hp₁ le_rfl).2 ⟨hle.le, hcomp_Ioo.2.le⟩
            ⟨by linarith [hle, hν₀], by linarith [ht.1]⟩ (by linarith)
        exact lt_of_le_of_lt hb_le ha_lt
      · exact (lem_GG_b_lt hp_lt ⟨ht.1, ht_lt_pi4⟩).trans_le ha_le
  rw [← funcK_zero p ν]
  rcases le_total θ ((Real.pi / 2 - ν) / 2) with hleft | hright
  · exact hmono ⟨le_rfl, by linarith [hθ.1, hθ.2]⟩ ⟨hθ.1.le, hleft⟩ hθ.1
  · rw [← funcK_symm p ν θ]
    exact hmono ⟨le_rfl, by linarith [hθ.1, hθ.2]⟩
      ⟨by linarith [hθ.2], by linarith [hright]⟩ (by linarith [hθ.2])

/-- Lower bound $1 + \sin^p(\nu) \le K_{p,\nu}(\theta)$ for $1 \le p \le 2$,
$0 \le \nu \le \pi / 2$, and $\theta \in [0, \pi / 2 - \nu]$. -/
theorem lem_KK_ge {p ν θ : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ Real.pi / 2) (hθ : θ ∈ Set.Icc 0 (Real.pi / 2 - ν)) :
    1 + (Real.sin ν) ^ p ≤ funcK p ν θ := by
  by_cases hcase : p = 2 ∧ ν = 0
  · rcases hcase with ⟨rfl, rfl⟩
    rw [errata_lem_KK_two_zero.2.2 θ, Real.sin_zero, Real.zero_rpow (by norm_num), add_zero]
  · rcases eq_or_lt_of_le hθ.1 with rfl | h1
    · rw [funcK_zero]
    · rcases eq_or_lt_of_le hθ.2 with h2 | h2
      · rw [h2, funcK_right_endpoint]
      · exact (lem_KK_gt_of_mem_Ioo hp₁ hp₂ hν₀ hν₁ hcase ⟨h1, h2⟩).le


end Papers.arxiv_2212_04444

end
