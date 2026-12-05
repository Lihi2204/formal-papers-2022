module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.SemidirectStructure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded-Derivative Diffeomorphisms and Piecewise-Exponential Conjugation

This module formalizes the piecewise-exponential homeomorphism $h : \mathbb{R} \simeq_t \mathbb{R}$
and the subgroup $W^k(\mathbb{R})$ of Section 2.1 of Ye and Zhao (`arXiv:2202.04911`), under
standard Lean axioms:
1. The odd piecewise-exponential self-homeomorphism $h : \mathbb{R} \simeq_t \mathbb{R}$ equal to
   $e^x$ on $[1, \infty)$, $ex$ on $[-1, 1]$, and $-e^{-x}$ on $(-\infty, -1]$.
2. The smooth diffeomorphism $f(x) = x - \frac{x^2 + 1}{x^2 + 2} \sin x$ showing that bounded
   distance from the identity and bounded forward derivative alone neither imply bounded inverse
   derivative nor make $h f h^{-1}$ a quasi-isometry, together with the sharp subgroup
   $W^k(\mathbb{R})$ adding the symmetric inverse-derivative bound and its conjugation homomorphism
   into $\mathrm{QI}(\mathbb{R})$.

## Main declarations

- `expPiecewiseHomeo`: the odd piecewise-exponential homeomorphism $h : \mathbb{R} \simeq_t
  \mathbb{R}$.
- `wcorCounterexampleDiffeo`, `wcor_counterexample`: smooth diffeomorphism witnessing the necessity
  of the inverse-derivative bound in $W(\mathbb{R})$.
- `boundedDerivDistSubgroup`, `biLipschitz_conj_expPiecewiseHomeo`, `lemma_2_3`,
  `boundedDerivDistToQIReal`, `boundedDerivDistToQIReal_spec`: the subgroup
  $W^k(\mathbb{R}) \le \mathrm{Diff}^k(\mathbb{R})$ ($k \ge 1$) of diffeomorphisms at bounded
  distance from $\mathrm{id}$ with bounded forward and inverse derivatives, and its conjugation
  homomorphism into $\mathrm{QI}(\mathbb{R})$.

## Source correspondence

- `main.tex`, Section 2.1:
  - Lemma 2.3 (`\label{wcor}`, lines 210–236): `expPiecewiseHomeo`, `wcorCounterexampleDiffeo`,
    `wcor_counterexample`, `boundedDerivDistSubgroup`, `boundedDerivDistToQIReal`, `lemma_2_3`.

## Formalization notes

- Statement discrepancy in Lemma 2.3 (`\label{wcor}`, lines 211–220 of `arXiv:2202.04911`): the
  displayed definition $W(\mathbb{R}) = \{f \in \mathrm{Diff}(\mathbb{R}) \mid \sup_x |f(x) - x| <
  \infty,\; \sup_x |f'(x)| < \infty\}$ omits the symmetric inverse-derivative bound
  $\sup_y |(f^{-1})'(y)| < \infty$ needed both for $W(\mathbb{R})$ to be closed under group
  inverses and for $h f h^{-1}$ to satisfy the lower quasi-isometric inequality. This is witnessed
  by `wcorCounterexampleDiffeo` ($f(x) = x - \frac{x^2 + 1}{x^2 + 2}\sin x$, proved in
  `wcor_counterexample`) and repaired in `boundedDerivDistSubgroup` and `lemma_2_3`.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold NNReal

namespace Papers.arxiv_2202_04911

/-! ### Piecewise-Exponential Homeomorphism -/

section ExpPiecewiseHomeo

private lemma ord_rel_of_three_intervals {P : ℝ → ℝ → Prop} (R : ℝ) (hR : 0 ≤ R)
    (htrans : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → P a b → P b c → P a c)
    (hneg : ∀ {u v : ℝ}, u ≤ v → v ≤ -R → P u v)
    (hmid : ∀ {u v : ℝ}, -R ≤ u → u ≤ v → v ≤ R → P u v)
    (hpos : ∀ {u v : ℝ}, R ≤ u → u ≤ v → P u v)
    {u v : ℝ} (huv : u ≤ v) : P u v := by
  by_cases hv : v ≤ -R
  · exact hneg huv hv
  · by_cases hu : R ≤ u
    · exact hpos hu huv
    · push Not at hv hu
      by_cases hu1 : u ≤ -R
      · by_cases hv1 : R ≤ v
        · exact htrans (hu1.trans (by linarith)) hv1
            (htrans hu1 (by linarith) (hneg hu1 le_rfl) (hmid le_rfl (by linarith) le_rfl))
            (hpos le_rfl hv1)
        · exact htrans hu1 hv.le (hneg hu1 le_rfl) (hmid le_rfl hv.le (not_le.mp hv1).le)
      · by_cases hv1 : R ≤ v
        · exact htrans hu.le hv1 (hmid (not_le.mp hu1).le hu.le le_rfl) (hpos le_rfl hv1)
        · exact hmid (not_le.mp hu1).le huv (not_le.mp hv1).le

private noncomputable def expPiecewiseFun (x : ℝ) : ℝ :=
  if 1 ≤ x then Real.exp x else if x ≤ -1 then -Real.exp (-x) else Real.exp 1 * x

private noncomputable def expPiecewiseInvFun (y : ℝ) : ℝ :=
  if Real.exp 1 ≤ y then Real.log (max y (Real.exp 1))
  else if y ≤ -Real.exp 1 then -Real.log (max (-y) (Real.exp 1))
  else y / Real.exp 1

private lemma continuous_expPiecewiseFun : Continuous expPiecewiseFun := by
  have hinner : Continuous (fun x : ℝ ↦ if x ≤ -1 then -Real.exp (-x) else Real.exp 1 * x) := by
    refine Continuous.if_le (Real.continuous_exp.comp continuous_neg).neg
      (continuous_const.mul continuous_id) continuous_id continuous_const fun x hx ↦ ?_
    subst hx; ring_nf
  refine Continuous.if_le Real.continuous_exp hinner continuous_const continuous_id fun x hx ↦ ?_
  subst hx
  have hnot : ¬ ((1 : ℝ) ≤ -1) := by norm_num
  simp [hnot]

private lemma continuous_expPiecewiseInvFun : Continuous expPiecewiseInvFun := by
  have hlog_pos : Continuous (fun y : ℝ ↦ Real.log (max y (Real.exp 1))) :=
    Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun y ↦
      Set.mem_compl_singleton_iff.mpr ((lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)).ne')
  have hlog_neg : Continuous (fun y : ℝ ↦ -Real.log (max (-y) (Real.exp 1))) :=
    (Real.continuousOn_log.comp_continuous (continuous_neg.max continuous_const) fun y ↦
      Set.mem_compl_singleton_iff.mpr
        ((lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)).ne')).neg
  have hinner : Continuous (fun y : ℝ ↦
      if y ≤ -Real.exp 1 then -Real.log (max (-y) (Real.exp 1)) else y / Real.exp 1) := by
    refine Continuous.if_le hlog_neg (continuous_id.div_const _) continuous_id continuous_const
      fun y hy ↦ ?_
    subst hy; rw [neg_neg, max_self, Real.log_exp, neg_div, div_self (Real.exp_ne_zero 1)]
  refine Continuous.if_le hlog_pos hinner continuous_const continuous_id fun y hy ↦ ?_
  subst hy
  have hnot : ¬ (Real.exp 1 ≤ -Real.exp 1) := by linarith [Real.exp_pos 1]
  simp [hnot, Real.log_exp]

private lemma expPiecewiseInvFun_left_inv (x : ℝ) :
    expPiecewiseInvFun (expPiecewiseFun x) = x := by
  dsimp only [expPiecewiseFun, expPiecewiseInvFun]
  split_ifs with hx1 h1 h2 hx2 h3 h4 h5 h6
  · rw [max_eq_left (Real.exp_le_exp.mpr hx1), Real.log_exp]
  · exfalso; exact h1 (Real.exp_le_exp.mpr hx1)
  · exfalso; exact h1 (Real.exp_le_exp.mpr hx1)
  · exfalso; linarith [Real.exp_pos 1, Real.exp_pos (-x)]
  · rw [neg_neg, max_eq_left (Real.exp_le_exp.mpr (by linarith)), Real.log_exp, neg_neg]
  · exfalso; exact h4 (by linarith [Real.exp_le_exp.mpr (show 1 ≤ -x by linarith)])
  · exfalso; nlinarith [Real.exp_pos 1]
  · exfalso; nlinarith [Real.exp_pos 1]
  · exact mul_div_cancel_left₀ x (Real.exp_ne_zero 1)

private lemma expPiecewiseInvFun_right_inv (y : ℝ) :
    expPiecewiseFun (expPiecewiseInvFun y) = y := by
  dsimp only [expPiecewiseFun, expPiecewiseInvFun]
  split_ifs with hy1 h1 h2 hy2 h3 h4 h5 h6
  · rw [max_eq_left hy1, Real.exp_log ((Real.exp_pos 1).trans_le hy1)]
  · exfalso; rw [max_eq_left hy1, ← Real.log_exp 1] at h1
    exact h1 (Real.log_le_log (Real.exp_pos 1) hy1)
  · exfalso; rw [max_eq_left hy1, ← Real.log_exp 1] at h1
    exact h1 (Real.log_le_log (Real.exp_pos 1) hy1)
  · exfalso; have hyn : Real.exp 1 ≤ -y := by linarith
    have hlog : 1 ≤ Real.log (-y) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hyn
    rw [max_eq_left hyn] at h3; linarith
  · have hyn : Real.exp 1 ≤ -y := by linarith
    rw [max_eq_left hyn, neg_neg, Real.exp_log ((Real.exp_pos 1).trans_le hyn), neg_neg]
  · exfalso; have hyn : Real.exp 1 ≤ -y := by linarith
    have hlog : 1 ≤ Real.log (-y) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hyn
    rw [max_eq_left hyn] at h4; linarith
  · exfalso; rw [le_div_iff₀ (Real.exp_pos 1)] at h5; linarith
  · exfalso; rw [div_le_iff₀ (Real.exp_pos 1)] at h6; linarith
  · exact mul_div_cancel₀ y (Real.exp_ne_zero 1)

/-- The odd piecewise-exponential self-homeomorphism $h : \mathbb{R} \simeq_t \mathbb{R}$ defined by
$h(x) = e^x$ for $x \ge 1$, $h(x) = ex$ for $-1 \le x \le 1$, and $h(x) = -e^{-x}$ for
$x \le -1$. -/
noncomputable def expPiecewiseHomeo : ℝ ≃ₜ ℝ where
  toFun := expPiecewiseFun
  invFun := expPiecewiseInvFun
  left_inv := expPiecewiseInvFun_left_inv
  right_inv := expPiecewiseInvFun_right_inv
  continuous_toFun := continuous_expPiecewiseFun
  continuous_invFun := continuous_expPiecewiseInvFun

/-- Evaluation of `expPiecewiseHomeo` on $[1, \infty)$. -/
theorem expPiecewiseHomeo_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    expPiecewiseHomeo x = Real.exp x := by
  change expPiecewiseFun x = Real.exp x; simp [expPiecewiseFun, hx]

/-- Evaluation of `expPiecewiseHomeo` on $[-1, 1]$. -/
theorem expPiecewiseHomeo_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    expPiecewiseHomeo x = Real.exp 1 * x := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  change expPiecewiseFun x = Real.exp 1 * x
  dsimp only [expPiecewiseFun]; split_ifs with h1 h2
  · have : x = 1 := le_antisymm hx2 h1; subst this; ring
  · have : x = -1 := le_antisymm h2 hx1; subst this; ring_nf
  · rfl

/-- Evaluation of `expPiecewiseHomeo` on $(-\infty, -1]$. -/
theorem expPiecewiseHomeo_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    expPiecewiseHomeo x = -Real.exp (-x) := by
  change expPiecewiseFun x = -Real.exp (-x)
  have hnot : ¬ (1 ≤ x) := by linarith
  simp [expPiecewiseFun, hnot, hx]

/-- `expPiecewiseHomeo` is an odd function: $h(-x) = -h(x)$. -/
@[simp]
theorem expPiecewiseHomeo_neg (x : ℝ) :
    expPiecewiseHomeo (-x) = -expPiecewiseHomeo x := by
  by_cases hx1 : 1 ≤ x
  · rw [expPiecewiseHomeo_of_one_le hx1, expPiecewiseHomeo_of_le_neg_one (by linarith), neg_neg]
  · by_cases hx2 : x ≤ -1
    · rw [expPiecewiseHomeo_of_le_neg_one hx2, expPiecewiseHomeo_of_one_le (by linarith), neg_neg]
    · have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [expPiecewiseHomeo_of_abs_le_one habs,
        expPiecewiseHomeo_of_abs_le_one (by simpa only [abs_neg] using habs)]; ring

/-- Evaluation of `expPiecewiseHomeo` at $0$. -/
@[simp]
theorem expPiecewiseHomeo_zero : expPiecewiseHomeo 0 = 0 := by
  simpa using expPiecewiseHomeo_of_abs_le_one (x := 0) (by norm_num)

/-- Evaluation of `expPiecewiseHomeo.symm` on $[e, \infty)$. -/
theorem expPiecewiseHomeo_symm_of_exp_one_le {y : ℝ} (hy : Real.exp 1 ≤ y) :
    expPiecewiseHomeo.symm y = Real.log y := by
  change expPiecewiseInvFun y = Real.log y; dsimp only [expPiecewiseInvFun]
  split_ifs; exact congrArg Real.log (max_eq_left hy)

/-- Evaluation of `expPiecewiseHomeo.symm` on $[-e, e]$. -/
theorem expPiecewiseHomeo_symm_of_abs_le_exp_one {y : ℝ} (hy : |y| ≤ Real.exp 1) :
    expPiecewiseHomeo.symm y = y / Real.exp 1 := by
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  change expPiecewiseInvFun y = y / Real.exp 1; dsimp only [expPiecewiseInvFun]
  split_ifs with h1 h2
  · have : y = Real.exp 1 := le_antisymm hy2 h1
    subst this; rw [max_self, Real.log_exp, div_self (Real.exp_ne_zero 1)]
  · have : y = -Real.exp 1 := le_antisymm h2 hy1
    subst this; rw [neg_neg, max_self, Real.log_exp, neg_div, div_self (Real.exp_ne_zero 1)]
  · rfl

/-- Evaluation of `expPiecewiseHomeo.symm` on $(-\infty, -e]$. -/
theorem expPiecewiseHomeo_symm_of_le_neg_exp_one {y : ℝ} (hy : y ≤ -Real.exp 1) :
    expPiecewiseHomeo.symm y = -Real.log (-y) := by
  change expPiecewiseInvFun y = -Real.log (-y); dsimp only [expPiecewiseInvFun]
  split_ifs with h1
  · exfalso; linarith [Real.exp_pos 1]
  · rw [max_eq_left (by linarith)]

/-- `expPiecewiseHomeo.symm` is an odd function: $h^{-1}(-y) = -h^{-1}(y)$. -/
@[simp]
theorem expPiecewiseHomeo_symm_neg (y : ℝ) :
    expPiecewiseHomeo.symm (-y) = -expPiecewiseHomeo.symm y :=
  expPiecewiseHomeo.injective (by
    rw [Homeomorph.apply_symm_apply, expPiecewiseHomeo_neg, Homeomorph.apply_symm_apply])

private lemma sub_le_expPiecewiseHomeo_sub {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    x₂ - x₁ ≤ expPiecewiseHomeo x₂ - expPiecewiseHomeo x₁ := by
  have hpos : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
      v - u ≤ expPiecewiseHomeo v - expPiecewiseHomeo u := fun {u v} hu huv ↦ by
    rw [expPiecewiseHomeo_of_one_le hu, expPiecewiseHomeo_of_one_le (hu.trans huv),
      show Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
    nlinarith [Real.one_le_exp (by linarith : 0 ≤ u), Real.add_one_le_exp (v - u)]
  refine ord_rel_of_three_intervals 1 zero_le_one (fun _ _ h1 h2 ↦ by linarith)
    (fun {u v} huv hv ↦ ?_) (fun {u v} hu huv hv ↦ ?_) hpos hle
  · have h := hpos (u := -v) (v := -u) (by linarith) (by linarith)
    rw [expPiecewiseHomeo_neg, expPiecewiseHomeo_neg] at h; linarith
  · rw [expPiecewiseHomeo_of_abs_le_one (abs_le.mpr ⟨hu, huv.trans hv⟩),
      expPiecewiseHomeo_of_abs_le_one (abs_le.mpr ⟨hu.trans huv, hv⟩)]
    nlinarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]

/-- `expPiecewiseHomeo` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_expPiecewiseHomeo : StrictMono expPiecewiseHomeo :=
  fun _ _ hlt ↦ by linarith [sub_le_expPiecewiseHomeo_sub hlt.le]

/-- `expPiecewiseHomeo.symm` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_expPiecewiseHomeo_symm : StrictMono expPiecewiseHomeo.symm := fun y₁ y₂ hlt ↦ by
  by_contra hge
  have hle := strictMono_expPiecewiseHomeo.monotone (not_lt.mp hge)
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hle; linarith

private lemma lipschitzWith_one_expPiecewiseHomeo_symm :
    LipschitzWith 1 expPiecewiseHomeo.symm := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total (expPiecewiseHomeo.symm y₁) (expPiecewiseHomeo.symm y₂) with h | h
  · have hsub := sub_le_expPiecewiseHomeo_sub h
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hsub
    rw [abs_sub_comm (expPiecewiseHomeo.symm y₁), abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm y₁ y₂, abs_of_nonneg (by linarith)]; exact hsub
  · have hsub := sub_le_expPiecewiseHomeo_sub h
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hsub
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by linarith)]; exact hsub

private lemma expPiecewiseHomeo_sub_le_of_abs_le {S : ℝ} (hS : 1 ≤ S)
    {x₁ x₂ : ℝ} (hx₁ : |x₁| ≤ S) (hx₂ : |x₂| ≤ S) :
    |expPiecewiseHomeo x₁ - expPiecewiseHomeo x₂| ≤ Real.exp S * |x₁ - x₂| := by
  have hpos : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v → v ≤ S →
      expPiecewiseHomeo v - expPiecewiseHomeo u ≤ Real.exp S * (v - u) := fun {u v} hu huv hv ↦ by
    rw [expPiecewiseHomeo_of_one_le hu, expPiecewiseHomeo_of_one_le (hu.trans huv),
      show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (-(v - u))) by
        rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(v - u))])
        (Real.exp_pos S).le)
  have hord : ∀ {a b : ℝ}, a ≤ b → (-S ≤ a ∧ b ≤ S) →
      expPiecewiseHomeo b - expPiecewiseHomeo a ≤ Real.exp S * (b - a) := fun {a b} hab ↦
    ord_rel_of_three_intervals (P := fun u v ↦ (-S ≤ u ∧ v ≤ S) →
        expPiecewiseHomeo v - expPiecewiseHomeo u ≤ Real.exp S * (v - u)) 1 zero_le_one
      (fun hab' hbc' h1 h2 ⟨ha', hc'⟩ ↦ by
        linarith [h1 ⟨ha', hbc'.trans hc'⟩, h2 ⟨ha'.trans hab', hc'⟩])
      (fun {u v} huv hv ⟨hu, _⟩ ↦ by
        have h := hpos (u := -v) (v := -u) (by linarith) (by linarith) (by linarith)
        rw [expPiecewiseHomeo_neg, expPiecewiseHomeo_neg] at h; linarith)
      (fun hu huv hv _ ↦ by
        rw [expPiecewiseHomeo_of_abs_le_one (abs_le.mpr ⟨hu, huv.trans hv⟩),
          expPiecewiseHomeo_of_abs_le_one (abs_le.mpr ⟨hu.trans huv, hv⟩)]
        nlinarith [Real.exp_le_exp.mpr hS])
      (fun hu huv ⟨_, hv⟩ ↦ hpos hu huv hv) hab
  rcases le_total x₁ x₂ with h | h
  · rw [abs_sub_comm (expPiecewiseHomeo x₁),
      abs_of_nonneg (by linarith [sub_le_expPiecewiseHomeo_sub h]),
      abs_sub_comm x₁ x₂, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hord h ⟨(abs_le.mp hx₁).1, (abs_le.mp hx₂).2⟩
  · rw [abs_of_nonneg (by linarith [sub_le_expPiecewiseHomeo_sub h]),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hord h ⟨(abs_le.mp hx₂).1, (abs_le.mp hx₁).2⟩

end ExpPiecewiseHomeo

/-! ### Counterexample to Un-repaired $W(\mathbb{R})$ -/

section WcorCounterexample

private noncomputable def wcorCounterexampleFun (x : ℝ) : ℝ :=
  x - (x ^ 2 + 1) / (x ^ 2 + 2) * Real.sin x

private lemma contDiff_wcorCounterexampleFun : ContDiff ℝ ∞ wcorCounterexampleFun := by
  unfold wcorCounterexampleFun
  exact contDiff_id.sub (((contDiff_id.pow 2 |>.add contDiff_const).div
    (contDiff_id.pow 2 |>.add contDiff_const) fun x ↦ by positivity).mul Real.contDiff_sin)

private lemma hasDerivAt_wcorCounterexampleFun (x : ℝ) :
    HasDerivAt wcorCounterexampleFun
      (1 - ((x ^ 2 + 1) / (x ^ 2 + 2) * Real.cos x +
        2 * x / (x ^ 2 + 2) ^ 2 * Real.sin x)) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (2 : ℝ)
  have hquot : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) / (t ^ 2 + 2))
      (2 * x / (x ^ 2 + 2) ^ 2) x := by
    convert hnum.div hden (by positivity) using 1
    field_simp [show x ^ 2 + 2 ≠ 0 by positivity]; ring
  have hprod : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) / (t ^ 2 + 2) * Real.sin t)
      ((x ^ 2 + 1) / (x ^ 2 + 2) * Real.cos x + 2 * x / (x ^ 2 + 2) ^ 2 * Real.sin x) x := by
    convert hquot.mul (Real.hasDerivAt_sin x) using 1; ring
  exact (hasDerivAt_id' x).sub hprod

private lemma deriv_wcorCounterexampleFun_bounds (x : ℝ) :
    0 < deriv wcorCounterexampleFun x ∧ |deriv wcorCounterexampleFun x| ≤ 2 := by
  rw [(hasDerivAt_wcorCounterexampleFun x).deriv]
  set A : ℝ := (x ^ 2 + 1) / (x ^ 2 + 2)
  set B : ℝ := 2 * x / (x ^ 2 + 2) ^ 2
  set u : ℝ := A * Real.cos x + B * Real.sin x
  have hcs : u ^ 2 + (A * Real.sin x - B * Real.cos x) ^ 2 = A ^ 2 + B ^ 2 := by
    calc u ^ 2 + (A * Real.sin x - B * Real.cos x) ^ 2
        = (A ^ 2 + B ^ 2) * (Real.cos x ^ 2 + Real.sin x ^ 2) := by dsimp only [u]; ring
      _ = A ^ 2 + B ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hAB_lt : A ^ 2 + B ^ 2 < 1 := by
    have hden_pos : 0 < (x ^ 2 + 2) ^ 4 := by positivity
    have hdiff : (x ^ 2 + 2) ^ 4 * (1 - (A ^ 2 + B ^ 2)) =
        2 * x ^ 6 + 11 * x ^ 4 + 16 * x ^ 2 + 12 := by
      have hx2 : x ^ 2 + 2 ≠ 0 := by positivity
      dsimp only [A, B]; field_simp [hx2]; ring
    nlinarith [show 0 < 2 * x ^ 6 + 11 * x ^ 4 + 16 * x ^ 2 + 12 by positivity]
  have hu_sq_lt : u ^ 2 < 1 :=
    (by nlinarith [sq_nonneg (A * Real.sin x - B * Real.cos x)] : u ^ 2 ≤ A ^ 2 + B ^ 2).trans_lt
      hAB_lt
  have habs_lt : |u| < 1 := by
    by_contra hge
    have h1 : 1 ≤ |u| := not_lt.mp hge
    have h2 : 1 ≤ |u| ^ 2 := by nlinarith
    rw [sq_abs] at h2; linarith
  obtain ⟨hu1, hu2⟩ := abs_lt.mp habs_lt
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma wcorCounterexampleFun_sub_id_le (x : ℝ) :
    |wcorCounterexampleFun x - x| ≤ 1 := by
  dsimp only [wcorCounterexampleFun]
  rw [sub_sub_cancel_left, abs_neg, abs_mul]
  have hfrac : |(x ^ 2 + 1) / (x ^ 2 + 2)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) hfrac).trans (Real.abs_sin_le_one x)

private lemma bijective_wcorCounterexampleFun : Function.Bijective wcorCounterexampleFun := by
  refine ⟨(strictMono_of_deriv_pos fun x ↦ (deriv_wcorCounterexampleFun_bounds x).1).injective,
    contDiff_wcorCounterexampleFun.continuous.surjective ?_ ?_⟩
  · refine Filter.tendsto_atTop_mono (fun x ↦ ?_)
      (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id)
    dsimp only [id]; linarith [(abs_sub_le_iff.mp (wcorCounterexampleFun_sub_id_le x)).2]
  · refine Filter.tendsto_atBot_mono (fun x ↦ ?_)
      (Filter.tendsto_atBot_add_const_right _ 1 Filter.tendsto_id)
    dsimp only [id]; linarith [(abs_sub_le_iff.mp (wcorCounterexampleFun_sub_id_le x)).1]

private lemma contMDiff_symm_of_bijective_real {ψ : ℝ → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_bij : Function.Bijective ψ) (hψ_deriv : ∀ x : ℝ, deriv ψ x ≠ 0) :
    CMDiff ∞ (Equiv.ofBijective ψ hψ_bij).symm := by
  let e : ℝ ≃ ℝ := Equiv.ofBijective ψ hψ_bij
  change CMDiff ∞ e.symm; have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ContDiff.contMDiff (contDiff_iff_contDiffAt.mpr fun y ↦ ?_)
  let a := e.symm y; have hf : ContDiffAt ℝ ∞ ψ a := hψ_smooth.contDiffAt
  have hf' : HasFDerivAt ψ
      (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv ψ a) (hψ_deriv a)) : ℝ →L[ℝ] ℝ) a :=
    ((hψ_smooth.differentiable hn a).hasDerivAt).hasFDerivAt_equiv (hψ_deriv a)
  have hev : e.symm =ᶠ[𝓝 (ψ a)] hf.localInverse hf' hn :=
    (hf.hasStrictFDerivAt hf' hn).localInverse_unique (Filter.Eventually.of_forall e.left_inv)
  rw [← e.apply_symm_apply y]
  exact (hf.to_localInverse hf' hn).congr_of_eventuallyEq hev

/-- Smooth self-diffeomorphism $f(x) = x - \frac{x^2 + 1}{x^2 + 2}\sin x$ of $\mathbb{R}$, which
lies at bounded distance $\le 1$ from the identity and has uniformly bounded forward derivative
$|f'(x)| \le 2$, while its inverse has unbounded derivative and $h \circ f \circ h^{-1}$ fails to
be a quasi-isometry. -/
noncomputable def wcorCounterexampleDiffeo : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := Equiv.ofBijective wcorCounterexampleFun bijective_wcorCounterexampleFun
  contMDiff_toFun := contDiff_wcorCounterexampleFun.contMDiff
  contMDiff_invFun := contMDiff_symm_of_bijective_real contDiff_wcorCounterexampleFun
    bijective_wcorCounterexampleFun fun x ↦ (deriv_wcorCounterexampleFun_bounds x).1.ne'

/-- Pointwise evaluation of `wcorCounterexampleDiffeo`. -/
@[simp, grind =]
theorem wcorCounterexampleDiffeo_apply (x : ℝ) :
    wcorCounterexampleDiffeo x = x - (x ^ 2 + 1) / (x ^ 2 + 2) * Real.sin x := by
  rfl

/-- `wcorCounterexampleDiffeo` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_wcorCounterexampleDiffeo : StrictMono wcorCounterexampleDiffeo :=
  strictMono_of_deriv_pos fun x ↦ (deriv_wcorCounterexampleFun_bounds x).1

private lemma wcorCounterexampleDiffeo_two_pi_nat (n : ℕ) :
    wcorCounterexampleDiffeo (2 * Real.pi * (n + 1)) = 2 * Real.pi * (n + 1) ∧
      deriv (wcorCounterexampleDiffeo : ℝ → ℝ) (2 * Real.pi * (n + 1)) =
        1 / ((2 * Real.pi * (n + 1)) ^ 2 + 2) := by
  set x : ℝ := 2 * Real.pi * (n + 1)
  have hsin : Real.sin x = 0 := by
    have hper := Real.sin_periodic.nat_mul (n + 1) 0
    rw [zero_add, Real.sin_zero] at hper
    rw [show x = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]; exact hper
  have hcos : Real.cos x = 1 := by
    have hper := Real.cos_periodic.nat_mul (n + 1) 0
    rw [zero_add, Real.cos_zero] at hper
    rw [show x = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring]; exact hper
  refine ⟨by simp [wcorCounterexampleDiffeo_apply, x, hsin], ?_⟩
  change deriv wcorCounterexampleFun x = 1 / (x ^ 2 + 2)
  rw [(hasDerivAt_wcorCounterexampleFun x).deriv, hsin, hcos]
  field_simp [show x ^ 2 + 2 ≠ 0 by positivity]; ring

private lemma wcorCounterexampleFun_increment_bound {n : ℕ} (hn : 2 ≤ n) :
    wcorCounterexampleDiffeo (2 * Real.pi * (n + 1) + (2 * Real.pi * (n + 1))⁻¹) -
      2 * Real.pi * (n + 1) ≤ 3 / (2 * Real.pi * (n + 1)) ^ 2 := by
  set x : ℝ := 2 * Real.pi * (n + 1)
  have hx_gt : 6 < x := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Real.two_le_pi]
  have hx_pos : 0 < x := by linarith
  have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
  have hderiv_norm : ∀ t ∈ Set.Icc x (x + x⁻¹),
      ‖deriv wcorCounterexampleFun t‖ ≤ 3 / x := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_pos (deriv_wcorCounterexampleFun_bounds t).1,
      (hasDerivAt_wcorCounterexampleFun t).deriv]
    set δ : ℝ := t - x
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr ht.1
    have hδ_le : δ ≤ x⁻¹ := by linarith [ht.2]
    have ht_eq : t = δ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [δ, x]; push_cast; ring
    have h1cos : |1 - Real.cos δ| ≤ x⁻¹ := by
      have hc := Real.lipschitzWith_cos.dist_le_mul 0 δ
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.cos_zero, Real.dist_eq, zero_sub,
        abs_neg, abs_of_nonneg hδ0] at hc
      exact hc.trans hδ_le
    have hsin_le : |Real.sin δ| ≤ x⁻¹ := by
      have hs := Real.lipschitzWith_sin.dist_le_mul δ 0
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.sin_zero, sub_zero, Real.dist_eq,
        sub_zero, abs_of_nonneg hδ0] at hs
      exact hs.trans hδ_le
    have hrew : 1 - ((t ^ 2 + 1) / (t ^ 2 + 2) * Real.cos t +
        2 * t / (t ^ 2 + 2) ^ 2 * Real.sin t) =
        1 / (t ^ 2 + 2) + (t ^ 2 + 1) / (t ^ 2 + 2) * (1 - Real.cos δ) -
          2 * t / (t ^ 2 + 2) ^ 2 * Real.sin δ := by
      rw [ht_eq, Real.sin_periodic.nat_mul (n + 1) δ, Real.cos_periodic.nat_mul (n + 1) δ]
      field_simp [show t ^ 2 + 2 ≠ 0 by positivity]; ring
    rw [hrew]
    have ht_pos : 6 < t := hx_gt.trans_le ht.1
    have hterm1 : 1 / (t ^ 2 + 2) ≤ x⁻¹ := by
      rw [one_div, inv_le_inv₀ (by positivity) hx_pos]; nlinarith [ht.1]
    have hterm2 : (t ^ 2 + 1) / (t ^ 2 + 2) * (1 - Real.cos δ) ≤ x⁻¹ :=
      (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one δ))
        ((div_le_one (by positivity)).mpr (by linarith))).trans ((le_abs_self _).trans h1cos)
    have hterm3 : -(2 * t / (t ^ 2 + 2) ^ 2 * Real.sin δ) ≤ x⁻¹ := by
      have hle_abs := neg_le_abs (2 * t / (t ^ 2 + 2) ^ 2 * Real.sin δ)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t / (t ^ 2 + 2) ^ 2)] at hle_abs
      exact hle_abs.trans ((mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one (by positivity)).mpr (by nlinarith))).trans hsin_le)
    linarith [show x⁻¹ + x⁻¹ + x⁻¹ = 3 / x by ring]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_wcorCounterexampleFun t).deriv ▸
      (hasDerivAt_wcorCounterexampleFun t).hasDerivWithinAt)
    hderiv_norm (convex_Icc x (x + x⁻¹))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  obtain ⟨hfx, _⟩ := wcorCounterexampleDiffeo_two_pi_nat n
  have hfx' : wcorCounterexampleFun x = x := hfx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hxinv_pos] at hmvt
  calc wcorCounterexampleDiffeo (x + x⁻¹) - x
      = wcorCounterexampleFun (x + x⁻¹) - wcorCounterexampleFun x := by
          rw [hfx']; rfl
    _ ≤ |wcorCounterexampleFun (x + x⁻¹) - wcorCounterexampleFun x| := le_abs_self _
    _ ≤ 3 / x * x⁻¹ := hmvt
    _ = 3 / x ^ 2 := by field_simp [hx_pos.ne']

/-- The smooth diffeomorphism `wcorCounterexampleDiffeo` has bounded distance from `id` and
uniformly bounded forward derivative, yet its inverse has unbounded derivative and its conjugate by
`expPiecewiseHomeo` is not a quasi-isometry for any constants $(L, C)$. -/
theorem wcor_counterexample :
    Metric.BoundedDist (wcorCounterexampleDiffeo : ℝ → ℝ) id ∧
      (∃ M : ℝ, ∀ x : ℝ, |deriv (wcorCounterexampleDiffeo : ℝ → ℝ) x| ≤ M) ∧
      (¬ ∃ M : ℝ, ∀ y : ℝ, |deriv (wcorCounterexampleDiffeo.symm : ℝ → ℝ) y| ≤ M) ∧
      (∀ L C : ℝ, ¬ Metric.IsQuasiIsometry L C
        (fun y : ℝ ↦ expPiecewiseHomeo (wcorCounterexampleDiffeo (expPiecewiseHomeo.symm y)))) := by
  refine ⟨⟨1, fun x ↦ by rw [Real.dist_eq, id_eq]; exact wcorCounterexampleFun_sub_id_le x⟩,
    ⟨2, fun x ↦ (deriv_wcorCounterexampleFun_bounds x).2⟩, ?_, ?_⟩
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
    set x : ℝ := 2 * Real.pi * (n + 1)
    obtain ⟨hfx, hdfx⟩ := wcorCounterexampleDiffeo_two_pi_nat n
    have hmul : deriv (wcorCounterexampleDiffeo : ℝ → ℝ) x *
        deriv (wcorCounterexampleDiffeo.symm : ℝ → ℝ) (wcorCounterexampleDiffeo x) = 1 := by
      have hf_diff : DifferentiableAt ℝ (wcorCounterexampleDiffeo : ℝ → ℝ) x :=
        (wcorCounterexampleDiffeo.contDiff.differentiable (by simp)) x
      have hfinv_diff : DifferentiableAt ℝ (wcorCounterexampleDiffeo.symm : ℝ → ℝ)
          (wcorCounterexampleDiffeo x) :=
        (wcorCounterexampleDiffeo.symm.contDiff.differentiable (by simp))
          (wcorCounterexampleDiffeo x)
      have hcomp : ((wcorCounterexampleDiffeo.symm : ℝ → ℝ) ∘
          (wcorCounterexampleDiffeo : ℝ → ℝ)) = id :=
        funext wcorCounterexampleDiffeo.symm_apply_apply
      have hcomp_deriv : HasDerivAt (id : ℝ → ℝ)
          (deriv (wcorCounterexampleDiffeo.symm : ℝ → ℝ) (wcorCounterexampleDiffeo x) *
            deriv (wcorCounterexampleDiffeo : ℝ → ℝ) x) x :=
        hcomp ▸ hfinv_diff.hasDerivAt.comp x hf_diff.hasDerivAt
      rw [mul_comm]
      exact hcomp_deriv.unique (hasDerivAt_id x)
    rw [hfx, hdfx] at hmul
    have hd_symm : deriv (wcorCounterexampleDiffeo.symm : ℝ → ℝ) x = x ^ 2 + 2 := by
      field_simp [show x ^ 2 + 2 ≠ 0 by positivity] at hmul; linarith
    have hbound := hM x
    rw [hd_symm, abs_of_pos (by positivity)] at hbound
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hx_gt : (n : ℝ) < x := by dsimp only [x]; nlinarith [Real.two_le_pi]
    nlinarith [le_max_left M 0]
  · intro L C hg
    have hL : 0 < L := hg.1.pos
    have hC : 0 ≤ C := hg.1.nonneg
    obtain ⟨n, hn⟩ := exists_nat_gt (max 6 (max (12 * L) (8 * L * (C + 1))))
    have hn2 : 2 ≤ n := by
      have h6 : (6 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (n : ℝ))
    set x : ℝ := 2 * Real.pi * (n + 1)
    have hx_gt_n : (n : ℝ) < x := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp only [x]; nlinarith [Real.two_le_pi]
    have hx6 : 6 < x := lt_trans (lt_of_le_of_lt (le_max_left _ _) hn) hx_gt_n
    have hx12L : 12 * L < x :=
      lt_trans (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hn) hx_gt_n
    have hx8LC : 8 * L * (C + 1) < x :=
      lt_trans (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hn) hx_gt_n
    have hx_pos : 0 < x := by linarith
    set u : ℝ := Real.exp x
    set v : ℝ := Real.exp (x + x⁻¹)
    obtain ⟨hfx, _⟩ := wcorCounterexampleDiffeo_two_pi_nat n
    change wcorCounterexampleDiffeo x = x at hfx
    have hgu : expPiecewiseHomeo (wcorCounterexampleDiffeo (expPiecewiseHomeo.symm u)) = u := by
      rw [expPiecewiseHomeo_symm_of_exp_one_le (Real.exp_le_exp.mpr (by linarith)), Real.log_exp,
        hfx, expPiecewiseHomeo_of_one_le (by linarith)]
    have hfv_gt : x < wcorCounterexampleDiffeo (x + x⁻¹) := by
      conv_lhs => rw [← hfx]
      exact strictMono_wcorCounterexampleDiffeo (by linarith [inv_pos.mpr hx_pos])
    have hgv : expPiecewiseHomeo (wcorCounterexampleDiffeo (expPiecewiseHomeo.symm v)) =
        Real.exp (wcorCounterexampleDiffeo (x + x⁻¹)) := by
      rw [expPiecewiseHomeo_symm_of_exp_one_le
          (Real.exp_le_exp.mpr (by linarith [inv_pos.mpr hx_pos])),
        Real.log_exp, expPiecewiseHomeo_of_one_le (by linarith)]
    set w : ℝ := wcorCounterexampleDiffeo (x + x⁻¹) - x
    have hw_pos : 0 < w := sub_pos.mpr hfv_gt
    have hw_le : w ≤ 3 / x ^ 2 := wcorCounterexampleFun_increment_bound hn2
    have hw_half : w ≤ 1 / 2 := hw_le.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
    have hexp_w : Real.exp w - 1 ≤ 2 * w := by
      have h2 : (1 - w) * Real.exp w ≤ 1 := by
        calc (1 - w) * Real.exp w ≤ Real.exp (-w) * Real.exp w :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-w)])
                (Real.exp_pos w).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.one_le_exp hw_pos.le]
    have hgv_sub : Real.exp (wcorCounterexampleDiffeo (x + x⁻¹)) - u ≤ u * (6 / x ^ 2) := by
      rw [show Real.exp (wcorCounterexampleDiffeo (x + x⁻¹)) - u = u * (Real.exp w - 1) by
        dsimp only [u, w]; rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
      exact mul_le_mul_of_nonneg_left
        (hexp_w.trans (by linarith [show 2 * (3 / x ^ 2) = 6 / x ^ 2 by ring]))
        (Real.exp_pos x).le
    have hvu_ge : u * x⁻¹ ≤ v - u := by
      rw [show v - u = u * (Real.exp x⁻¹ - 1) by dsimp only [u, v]; rw [mul_sub, mul_one,
        ← Real.exp_add]]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x⁻¹]) (Real.exp_pos x).le
    have hvu_pos : 0 < v - u :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [inv_pos.mpr hx_pos]))
    have hqie := hg.1.le_dist v u
    rw [Real.dist_eq, abs_of_pos hvu_pos, hgu, hgv, Real.dist_eq,
      abs_of_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hfv_gt))] at hqie
    have hlo1 : L⁻¹ * (u * x⁻¹) - C ≤ u * (6 / x ^ 2) := by
      have := mul_le_mul_of_nonneg_left hvu_ge (inv_nonneg.mpr hL.le); linarith
    have hcoef : 1 / (2 * L * x) ≤ L⁻¹ * x⁻¹ - 6 / x ^ 2 := by
      have h6 : 6 / x ^ 2 ≤ 1 / (2 * L * x) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hLx : L⁻¹ * x⁻¹ = 2 * (1 / (2 * L * x)) := by field_simp [hL.ne', hx_pos.ne']
      linarith
    have hu_quad : x ^ 2 / 4 ≤ u := by
      have h2 : (x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / 2)]) 2
      have h3 : Real.exp (x / 2) ^ 2 = u := by
        dsimp only [u]; rw [← Real.exp_nat_mul]; ring_nf
      linarith [show (x / 2) ^ 2 = x ^ 2 / 4 by ring]
    have hprod : x / (8 * L) ≤ u * (L⁻¹ * x⁻¹ - 6 / x ^ 2) := by
      calc x / (8 * L) = (x ^ 2 / 4) * (1 / (2 * L * x)) := by
            field_simp [hL.ne', hx_pos.ne']; ring
        _ ≤ u * (1 / (2 * L * x)) := mul_le_mul_of_nonneg_right hu_quad (by positivity)
        _ ≤ u * (L⁻¹ * x⁻¹ - 6 / x ^ 2) := mul_le_mul_of_nonneg_left hcoef (Real.exp_pos x).le
    have hgtC : C + 1 < x / (8 * L) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith

end WcorCounterexample

/-! ### Sharp Repaired Subgroup $W^k(\mathbb{R})$ and Conjugation into $\mathrm{QI}(\mathbb{R})$ -/

section BoundedDerivDistSubgroup

private lemma differentiable_diffeo_of_one_le {k : ℕ∞ω} (hk : 1 ≤ k)
    (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) : Differentiable ℝ (f : ℝ → ℝ) :=
  (f.contDiff.of_le hk).differentiable (by simp)

/-- The subgroup $W^k(\mathbb{R}) \le \mathrm{Diff}^k(\mathbb{R})$ ($k \ge 1$) consisting of $C^k$
diffeomorphisms at bounded distance from the identity whose forward and inverse derivatives are
both uniformly bounded on $\mathbb{R}$. -/
noncomputable def boundedDerivDistSubgroup {k : ℕ∞ω} (hk : 1 ≤ k) :
    Subgroup (ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) where
  carrier := {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ | Metric.BoundedDist (f : ℝ → ℝ) id ∧
    (∃ M : ℝ, ∀ x : ℝ, |deriv (f : ℝ → ℝ) x| ≤ M) ∧
    (∃ M : ℝ, ∀ y : ℝ, |deriv (f.symm : ℝ → ℝ) y| ≤ M)}
  one_mem' := by
    have hcoe1 : ((1 : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) : ℝ → ℝ) = id := Diffeomorph.coe_one
    have hcoe2 : (((1 : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).symm : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) : ℝ → ℝ) = id := rfl
    exact ⟨hcoe1 ▸ Metric.BoundedDist.refl id,
      ⟨1, fun x ↦ by rw [hcoe1, deriv_id]; norm_num⟩,
      ⟨1, fun y ↦ by rw [hcoe2, deriv_id]; norm_num⟩⟩
  mul_mem' := by
    rintro f g ⟨⟨Bf, hBf⟩, ⟨Mf, hMf⟩, ⟨Mfi, hMfi⟩⟩ ⟨⟨Bg, hBg⟩, ⟨Mg, hMg⟩, ⟨Mgi, hMgi⟩⟩
    refine ⟨⟨Bf + Bg, fun x ↦ (dist_triangle (f (g x)) (g x) x).trans
        (add_le_add (hBf (g x)) (hBg x))⟩,
      ⟨max Mf 0 * max Mg 0, fun x ↦ ?_⟩, ⟨max Mgi 0 * max Mfi 0, fun y ↦ ?_⟩⟩
    · rw [Diffeomorph.coe_mul, deriv_comp x (differentiable_diffeo_of_one_le hk f (g x))
        (differentiable_diffeo_of_one_le hk g x), abs_mul]
      exact mul_le_mul ((hMf (g x)).trans (le_max_left _ _))
        ((hMg x).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · have hsymm : (((f * g).symm : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) : ℝ → ℝ) =
          (g.symm : ℝ → ℝ) ∘ (f.symm : ℝ → ℝ) := rfl
      rw [hsymm, deriv_comp y (differentiable_diffeo_of_one_le hk g.symm (f.symm y))
        (differentiable_diffeo_of_one_le hk f.symm y), abs_mul]
      exact mul_le_mul ((hMgi (f.symm y)).trans (le_max_left _ _))
        ((hMfi y).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  inv_mem' := by
    rintro f ⟨⟨B, hB⟩, hMf, hMfi⟩
    refine ⟨⟨B, fun y ↦ ?_⟩, hMfi, hMf⟩
    have hy := hB (f.symm y); rwa [f.apply_symm_apply, id_eq, dist_comm] at hy

/-- Definitional unfolding of `boundedDerivDistSubgroup`. -/
theorem boundedDerivDistSubgroup_def {k : ℕ∞ω} (hk : 1 ≤ k) :
    (boundedDerivDistSubgroup hk : Set (ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ)) =
      {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ | Metric.BoundedDist (f : ℝ → ℝ) id ∧
        (∃ M : ℝ, ∀ x : ℝ, |deriv (f : ℝ → ℝ) x| ≤ M) ∧
        (∃ M : ℝ, ∀ y : ℝ, |deriv (f.symm : ℝ → ℝ) y| ≤ M)} := by
  rfl

/-- Membership characterization for `boundedDerivDistSubgroup`. -/
@[simp, grind =]
theorem mem_boundedDerivDistSubgroup_iff {k : ℕ∞ω} (hk : 1 ≤ k) {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} :
    f ∈ boundedDerivDistSubgroup hk ↔
      Metric.BoundedDist (f : ℝ → ℝ) id ∧
        (∃ M : ℝ, ∀ x : ℝ, |deriv (f : ℝ → ℝ) x| ≤ M) ∧
        (∃ M : ℝ, ∀ y : ℝ, |deriv (f.symm : ℝ → ℝ) y| ≤ M) := by
  rfl

private lemma lipschitzWith_of_three_intervals {F : ℝ → ℝ} (R K : ℝ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hneg : ∀ {u v : ℝ}, u ≤ v → v ≤ -R → |F v - F u| ≤ K * (v - u))
    (hmid : ∀ {u v : ℝ}, -R ≤ u → u ≤ v → v ≤ R → |F v - F u| ≤ K * (v - u))
    (hpos : ∀ {u v : ℝ}, R ≤ u → u ≤ v → |F v - F u| ≤ K * (v - u)) :
    LipschitzWith ⟨K, hK⟩ F := by
  have hord : ∀ {u v : ℝ}, u ≤ v → |F v - F u| ≤ K * (v - u) := fun huv ↦
    ord_rel_of_three_intervals R hR (fun {a b c} _ _ h1 h2 ↦ by
      have htri := abs_add_le (F c - F b) (F b - F a)
      rw [sub_add_sub_cancel] at htri; linarith) hneg hmid hpos huv
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  change |F x - F y| ≤ K * |x - y|
  rcases le_total x y with h | h
  · rw [abs_sub_comm (F x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]; exact hord h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hord h

private lemma conj_expPiecewiseHomeo_pos_ray {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    {B M : ℝ} (hB : ∀ x : ℝ, |g x - x| ≤ B) (hM : ∀ x : ℝ, |deriv g x| ≤ M)
    {u v : ℝ} (hB0 : 0 ≤ B) (hu : Real.exp (1 + B) ≤ u) (huv : u ≤ v) :
    |expPiecewiseHomeo (g (expPiecewiseHomeo.symm v)) -
      expPiecewiseHomeo (g (expPiecewiseHomeo.symm u))| ≤
        (Real.exp B * M) * (v - u) := by
  set R : ℝ := Real.exp (1 + B)
  have hR_ge_e : Real.exp 1 ≤ R := Real.exp_le_exp.mpr (by linarith)
  have hR_pos : 0 < R := Real.exp_pos _
  let ψ : ℝ → ℝ := fun y ↦ Real.exp (g (Real.log y))
  have hF_eq : ∀ {y : ℝ}, R ≤ y →
      expPiecewiseHomeo (g (expPiecewiseHomeo.symm y)) = ψ y := fun {y} hy ↦ by
    rw [expPiecewiseHomeo_symm_of_exp_one_le (hR_ge_e.trans hy)]
    have hlog : 1 + B ≤ Real.log y := by
      rw [← Real.log_exp (1 + B)]; exact Real.log_le_log hR_pos hy
    exact expPiecewiseHomeo_of_one_le (by linarith [(abs_sub_le_iff.mp (hB (Real.log y))).2])
  have hψ_deriv : ∀ y ∈ Set.Ici R, HasDerivAt ψ
      (Real.exp (g (Real.log y)) * (deriv g (Real.log y) * y⁻¹)) y := fun y hy ↦
    (Real.hasDerivAt_exp _).comp y
      ((hg_diff (Real.log y)).hasDerivAt.comp y (Real.hasDerivAt_log (hR_pos.trans_le hy).ne'))
  have hψ_bound : ∀ y ∈ Set.Ici R,
      ‖Real.exp (g (Real.log y)) * (deriv g (Real.log y) * y⁻¹)‖ ≤ Real.exp B * M := by
    intro y hy
    have hy_pos : 0 < y := hR_pos.trans_le hy
    have hrew : Real.exp (g (Real.log y)) * (deriv g (Real.log y) * y⁻¹) =
        Real.exp (g (Real.log y) - Real.log y) * deriv g (Real.log y) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hy_pos]; ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB (Real.log y))))
      (hM (Real.log y)) (abs_nonneg _) (Real.exp_pos B).le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hψ_deriv y hy).hasDerivWithinAt) hψ_bound (convex_Ici R) hu (hu.trans huv)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hmvt
  rwa [hF_eq (hu.trans huv), hF_eq hu]

private lemma lipschitzWith_conj_expPiecewiseHomeo {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    {B M : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x : ℝ, |g x - x| ≤ B)
    (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv g x| ≤ M) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y : ℝ ↦ expPiecewiseHomeo (g (expPiecewiseHomeo.symm y))) := by
  set R : ℝ := Real.exp (1 + B)
  set K : ℝ := Real.exp (1 + 2 * B) * M
  have hK0 : 0 ≤ K := by positivity
  have hKB : Real.exp B * M ≤ K :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hM0
  refine ⟨⟨K, hK0⟩, lipschitzWith_of_three_intervals R K (Real.exp_pos _).le hK0 ?_ ?_ ?_⟩
  · intro u v huv hv
    let g_neg : ℝ → ℝ := fun x ↦ -g (-x)
    have hg_neg_diff : Differentiable ℝ g_neg := (hg_diff.comp differentiable_neg).neg
    have hg_neg_B : ∀ x : ℝ, |g_neg x - x| ≤ B := fun x ↦ by
      dsimp only [g_neg]; rw [show -g (-x) - x = -(g (-x) - (-x)) by ring, abs_neg]; exact hB (-x)
    have hg_neg_M : ∀ x : ℝ, |deriv g_neg x| ≤ M := fun x ↦ by
      have hd := (((hg_diff (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)).neg
      change HasDerivAt g_neg (-(deriv g (-x) * -1)) x at hd
      rw [hd.deriv, show -(deriv g (-x) * -1) = deriv g (-x) by ring]
      exact hM (-x)
    have hray := conj_expPiecewiseHomeo_pos_ray hg_neg_diff hg_neg_B hg_neg_M hB0
      (u := -v) (v := -u) (by linarith) (by linarith)
    have heval : ∀ y : ℝ, expPiecewiseHomeo (g_neg (expPiecewiseHomeo.symm (-y))) =
        -expPiecewiseHomeo (g (expPiecewiseHomeo.symm y)) := fun y ↦ by
      dsimp only [g_neg]; rw [expPiecewiseHomeo_symm_neg, neg_neg, expPiecewiseHomeo_neg]
    rw [heval u, heval v, show -expPiecewiseHomeo (g (expPiecewiseHomeo.symm u)) -
      -expPiecewiseHomeo (g (expPiecewiseHomeo.symm v)) =
      expPiecewiseHomeo (g (expPiecewiseHomeo.symm v)) -
      expPiecewiseHomeo (g (expPiecewiseHomeo.symm u)) by ring,
      show -u - -v = v - u by ring] at hray
    exact hray.trans (mul_le_mul_of_nonneg_right hKB (sub_nonneg.mpr huv))
  · intro u v hu huv hv
    have hsymm_bound : ∀ {y : ℝ}, -R ≤ y → y ≤ R → |expPiecewiseHomeo.symm y| ≤ 1 + B := by
      intro y hy1 hy2
      have hR_eval : expPiecewiseHomeo (1 + B) = R := expPiecewiseHomeo_of_one_le (by linarith)
      have hnegR_eval : expPiecewiseHomeo (-(1 + B)) = -R := by rw [expPiecewiseHomeo_neg, hR_eval]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have := strictMono_expPiecewiseHomeo_symm.monotone (hnegR_eval ▸ hy1)
        rwa [Homeomorph.symm_apply_apply] at this
      · have := strictMono_expPiecewiseHomeo_symm.monotone (hR_eval ▸ hy2)
        rwa [Homeomorph.symm_apply_apply] at this
    have hg_bound : ∀ {y : ℝ}, -R ≤ y → y ≤ R →
        |g (expPiecewiseHomeo.symm y)| ≤ 1 + 2 * B := fun {y} hy1 hy2 ↦ by
      have htri := abs_add_le (g (expPiecewiseHomeo.symm y) - expPiecewiseHomeo.symm y)
        (expPiecewiseHomeo.symm y)
      rw [sub_add_cancel] at htri
      linarith [hB (expPiecewiseHomeo.symm y), hsymm_bound hy1 hy2]
    have hg_lip : |g (expPiecewiseHomeo.symm v) - g (expPiecewiseHomeo.symm u)| ≤
        M * |expPiecewiseHomeo.symm v - expPiecewiseHomeo.symm u| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hg_diff x) (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hM x) convex_univ
        (mem_univ (expPiecewiseHomeo.symm u)) (mem_univ (expPiecewiseHomeo.symm v))
    have hsymm_lip : |expPiecewiseHomeo.symm v - expPiecewiseHomeo.symm u| ≤ v - u := by
      have hl := lipschitzWith_one_expPiecewiseHomeo_symm.dist_le_mul v u
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr huv)] at hl
    calc |expPiecewiseHomeo (g (expPiecewiseHomeo.symm v)) -
          expPiecewiseHomeo (g (expPiecewiseHomeo.symm u))|
        ≤ Real.exp (1 + 2 * B) *
            |g (expPiecewiseHomeo.symm v) - g (expPiecewiseHomeo.symm u)| :=
          expPiecewiseHomeo_sub_le_of_abs_le (by linarith)
            (hg_bound (hu.trans huv) hv) (hg_bound hu (huv.trans hv))
      _ ≤ Real.exp (1 + 2 * B) * (M * |expPiecewiseHomeo.symm v - expPiecewiseHomeo.symm u|) :=
          mul_le_mul_of_nonneg_left hg_lip (Real.exp_pos _).le
      _ ≤ Real.exp (1 + 2 * B) * (M * (v - u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsymm_lip hM0) (Real.exp_pos _).le
      _ = K * (v - u) := by dsimp only [K]; ring
  · intro u v hu huv
    exact (conj_expPiecewiseHomeo_pos_ray hg_diff hB hM hB0 hu huv).trans
      (mul_le_mul_of_nonneg_right hKB (sub_nonneg.mpr huv))

/-- For any $f \in W^k(\mathbb{R})$ ($k \ge 1$), the conjugate homeomorphism
$h f h^{-1}$ (`expPiecewiseHomeo * f.toHomeomorph * expPiecewiseHomeo⁻¹`) is bi-Lipschitz. -/
theorem biLipschitz_conj_expPiecewiseHomeo {k : ℕ∞ω} (hk : 1 ≤ k)
    {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ} (hf : f ∈ boundedDerivDistSubgroup hk) :
    ∃ K : ℝ≥0, BiLipschitzWith K K
      (expPiecewiseHomeo * f.toHomeomorph * expPiecewiseHomeo⁻¹) := by
  have hfinv : f⁻¹ ∈ boundedDerivDistSubgroup hk := (boundedDerivDistSubgroup hk).inv_mem hf
  obtain ⟨⟨Bf, hBf⟩, ⟨Mf, hMf⟩, _⟩ := hf
  obtain ⟨⟨Bfi, hBfi⟩, ⟨Mfi, hMfi⟩, _⟩ := hfinv
  obtain ⟨K₂, hK₂⟩ := lipschitzWith_conj_expPiecewiseHomeo
    (differentiable_diffeo_of_one_le hk f) (le_max_right Bf 0)
    (fun x ↦ (by simpa [Real.dist_eq] using hBf x : |f x - x| ≤ Bf).trans (le_max_left Bf 0))
    (le_max_right Mf 0) (fun x ↦ (hMf x).trans (le_max_left Mf 0))
  obtain ⟨K₁, hK₁⟩ := lipschitzWith_conj_expPiecewiseHomeo
    (differentiable_diffeo_of_one_le hk f⁻¹) (le_max_right Bfi 0)
    (fun x ↦ (by simpa [Real.dist_eq] using hBfi x : |(f⁻¹ : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) x - x| ≤
      Bfi).trans (le_max_left Bfi 0))
    (le_max_right Mfi 0) (fun x ↦ (hMfi x).trans (le_max_left Mfi 0))
  set φ : ℝ ≃ₜ ℝ := expPiecewiseHomeo * f.toHomeomorph * expPiecewiseHomeo⁻¹
  set K : ℝ≥0 := max (max K₁ K₂) 1
  refine ⟨K, biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
  have hφ_apply : ∀ z : ℝ, φ z = expPiecewiseHomeo (f (expPiecewiseHomeo.symm z)) := fun _ ↦ rfl
  have hφ_symm_apply : ∀ z : ℝ, φ.symm z =
      expPiecewiseHomeo ((f⁻¹ : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (expPiecewiseHomeo.symm z)) := fun z ↦ by
    apply φ.injective
    rw [Homeomorph.apply_symm_apply, hφ_apply, Homeomorph.symm_apply_apply]
    change z = expPiecewiseHomeo (f (f.symm (expPiecewiseHomeo.symm z)))
    rw [f.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hup := (hK₂.weaken ((le_max_right K₁ K₂).trans (le_max_left _ 1))).dist_le_mul x y
  have hlo := (hK₁.weaken ((le_max_left K₁ K₂).trans (le_max_left _ 1))).dist_le_mul (φ x) (φ y)
  simp only [← hφ_apply, ← hφ_symm_apply, Homeomorph.symm_apply_apply] at hup hlo
  exact ⟨hlo, hup⟩

/-- Every diffeomorphism $f \in W^k(\mathbb{R})$ ($k \ge 1$) conjugates under `expPiecewiseHomeo`
to a bi-Lipschitz self-homeomorphism of $\mathbb{R}$, and in particular to a quasi-isometry of
$\mathbb{R}$. -/
theorem lemma_2_3 {k : ℕ∞ω} (hk : 1 ≤ k) {f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ}
    (hf : f ∈ boundedDerivDistSubgroup hk) :
    (∃ K : ℝ≥0, BiLipschitzWith K K
        (expPiecewiseHomeo * f.toHomeomorph * expPiecewiseHomeo⁻¹)) ∧
      (∃ L C : ℝ, Metric.IsQuasiIsometry L C
        (expPiecewiseHomeo * f.toHomeomorph * expPiecewiseHomeo⁻¹)) := by
  obtain ⟨K, hK⟩ := biLipschitz_conj_expPiecewiseHomeo hk hf
  exact ⟨⟨K, hK⟩, (SelfQuasiIsometry.ofBiLipschitzHomeomorph _ hK).isQuasiIsometry⟩

/-- Group homomorphism $W^k(\mathbb{R}) \to^* \mathrm{QI}(\mathbb{R})$ sending $f$ to the class
$[h f h^{-1}]$ of its conjugate by `expPiecewiseHomeo`. -/
noncomputable def boundedDerivDistToQIReal {k : ℕ∞ω} (hk : 1 ≤ k) :
    boundedDerivDistSubgroup hk →* Metric.QuasiIsometryGroup ℝ where
  toFun f := Metric.QuasiIsometryGroup.mk
    (SelfQuasiIsometry.ofBiLipschitzHomeomorph
      (expPiecewiseHomeo * (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).toHomeomorph * expPiecewiseHomeo⁻¹)
      (biLipschitz_conj_expPiecewiseHomeo hk f.2).choose_spec)
  map_one' := by
    rw [Metric.QuasiIsometryGroup.mk_eq_one_iff]
    refine ⟨0, fun x ↦ ?_⟩
    rw [SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply]
    change dist (expPiecewiseHomeo (expPiecewiseHomeo.symm x)) x ≤ 0
    rw [Homeomorph.apply_symm_apply, dist_self]
  map_mul' f g := by
    rw [Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_iff]
    refine ⟨0, fun x ↦ ?_⟩
    rw [SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, Metric.SelfQuasiIsometry.comp_apply,
      SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
      SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply]
    change dist (expPiecewiseHomeo (f.1 (g.1 (expPiecewiseHomeo.symm x))))
      (expPiecewiseHomeo (f.1 (expPiecewiseHomeo.symm
        (expPiecewiseHomeo (g.1 (expPiecewiseHomeo.symm x)))))) ≤ 0
    rw [Homeomorph.symm_apply_apply, dist_self]

/-- Representative characterization of `boundedDerivDistToQIReal`: for every
$f \in W^k(\mathbb{R})$, `boundedDerivDistToQIReal hk f` is represented by the bi-Lipschitz
homeomorphism `expPiecewiseHomeo * f.toHomeomorph * expPiecewiseHomeo⁻¹`. -/
theorem boundedDerivDistToQIReal_spec {k : ℕ∞ω} (hk : 1 ≤ k) (f : boundedDerivDistSubgroup hk) :
    ∃ (K : ℝ≥0) (hK : BiLipschitzWith K K
        (expPiecewiseHomeo * (f : ℝ ≃ₘ^k⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).toHomeomorph * expPiecewiseHomeo⁻¹)),
      boundedDerivDistToQIReal hk f =
        Metric.QuasiIsometryGroup.mk (SelfQuasiIsometry.ofBiLipschitzHomeomorph _ hK) :=
  ⟨(biLipschitz_conj_expPiecewiseHomeo hk f.2).choose,
    (biLipschitz_conj_expPiecewiseHomeo hk f.2).choose_spec, rfl⟩

end BoundedDerivDistSubgroup

end Papers.arxiv_2202_04911

end
