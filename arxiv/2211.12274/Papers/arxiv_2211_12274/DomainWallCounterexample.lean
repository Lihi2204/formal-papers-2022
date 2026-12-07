module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.DomainWallSoliton

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $C^2$ Double-Well Counterexample to Soliton Prefactor Asymptotics (`arXiv:2211.12274v2`)

Formalization under standard Lean axioms of an explicit $C^2$ symmetric double-well potential
$U_{\mathrm{cex}} : \mathbb{R} \to \mathbb{R}$ demonstrating that the exponential remainder
estimate $|\psi(t) - 1 + \kappa e^{-t}| \le C e^{-2t}$ ($\kappa, C > 0$) stated in Proposition 3.1
(`prop:dw`, `Revision.tex:429--433`) under purely $C^2$ regularity fails without stronger
regularity at the minima $\pm 1$ (such as $C^3$ regularity as proved in `DomainWallSoliton`).

## Main declarations

* `c2CounterexamplePotential`: explicit even $C^2$ potential vanishing quadratically with unit
  curvature $U_{\mathrm{cex}}''(\pm 1) = 1$ at $\pm 1$, modulated by a logarithmic factor
  $(1 - 1 / \ln w(x))^{-2}$ where $w(x) = \frac{(1 - x^2)^2}{4(1 + (1 - x^2)^2)}$.
* `isDoubleWellPotential_c2CounterexamplePotential`: proof that `c2CounterexamplePotential`
  satisfies `IsDoubleWellPotential` (even, `ContDiff ℝ 2`, global minimum $0$ at $\pm 1$,
  strictly positive on $(-1, 1)$, and $U_{\mathrm{cex}}''(\pm 1) = 1$).
* `not_c2CounterexampleKink_asymptotics`,
  `exists_doubleWellPotential_not_domainWallKink_asymptotics`: proof that the unique centered
  domain wall kink $\psi_{\mathrm{cex}}$ of `c2CounterexamplePotential` satisfies
  $(1 - \psi_{\mathrm{cex}}(t)) e^t \to +\infty$ as $t \to +\infty$, refuting the existence of
  constants $\kappa > 0, C > 0$ with $|\psi_{\mathrm{cex}}(t) - 1 + \kappa e^{-t}| \le C e^{-2t}$.

## Source correspondence

* Section 3.2 Proposition `prop:dw` (`Revision.tex:429--433`): counterexample to the $C^2$
  sufficiency for the exponential prefactor remainder estimate (`c2CounterexamplePotential`,
  `isDoubleWellPotential_c2CounterexamplePotential`, `not_c2CounterexampleKink_asymptotics`,
  `exists_doubleWellPotential_not_domainWallKink_asymptotics`), complementing the positive $C^3$
  theorem `domainWallKink_asymptotics` in `Papers.arxiv_2211_12274.DomainWallSoliton`.

## Formalization Notes

* In `Revision.tex` Section 3.2 Proposition `prop:dw` (`Revision.tex:429--433`), existence and
  uniqueness of the kink $\psi$ hold for any $C^2$ double-well potential, but the asymptotic
  estimate $|\psi(t) + 1 - \kappa e^t| \le C e^{2t}$, $|\psi(t) - 1 + \kappa e^{-t}| \le C e^{-2t}$
  with $\kappa, C > 0$ is false in general under `ContDiff ℝ 2 U` alone. For
  `c2CounterexamplePotential`, $U_{\mathrm{cex}} \in C^2(\mathbb{R})$ with
  $U_{\mathrm{cex}}''(\pm 1) = 1$, yet $\int_0^1 ((2 U_{\mathrm{cex}}(x))^{-1/2} -
  (1 - x)^{-1})\,dx = +\infty$, so $(1 - \psi_{\mathrm{cex}}(t)) e^t \to +\infty$ as $t \to +\infty$
  (`exists_doubleWellPotential_not_domainWallKink_asymptotics`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Explicit $C^2$ Counterexample Double-Well Potential -/

private def cexS (x : ℝ) : ℝ := (1 - x ^ 2) ^ 2

private def cexW (x : ℝ) : ℝ := cexS x / (4 * (1 + cexS x))

private def cexL (x : ℝ) : ℝ := -Real.log (cexW x)

private def cexQ (x : ℝ) : ℝ := cexL x / (cexL x + 1)

/-- Explicit symmetric $C^2$ double-well potential with unit second derivative at $\pm 1$ whose
logarithmic modulation causes the quadrature remainder integral
$\int_0^1 ((2 U(x))^{-1/2} - (1 - x)^{-1})\,dx$ to diverge. -/
def c2CounterexamplePotential (x : ℝ) : ℝ :=
  if x = 1 ∨ x = -1 then 0
  else ((1 - x ^ 2) ^ 2 / 8) *
    (-Real.log ((1 - x ^ 2) ^ 2 / (4 * (1 + (1 - x ^ 2) ^ 2))) /
      (-Real.log ((1 - x ^ 2) ^ 2 / (4 * (1 + (1 - x ^ 2) ^ 2))) + 1)) ^ 2

/-- Function-level unfolding of `c2CounterexamplePotential`. -/
theorem c2CounterexamplePotential_def :
    c2CounterexamplePotential = fun x ↦
      if x = 1 ∨ x = -1 then 0
      else ((1 - x ^ 2) ^ 2 / 8) *
        (-Real.log ((1 - x ^ 2) ^ 2 / (4 * (1 + (1 - x ^ 2) ^ 2))) /
          (-Real.log ((1 - x ^ 2) ^ 2 / (4 * (1 + (1 - x ^ 2) ^ 2))) + 1)) ^ 2 := by
  unfold c2CounterexamplePotential
  rfl

/-- Pointwise evaluation of `c2CounterexamplePotential`. -/
@[simp, grind =]
theorem c2CounterexamplePotential_apply (x : ℝ) :
    c2CounterexamplePotential x =
      if x = 1 ∨ x = -1 then 0
      else ((1 - x ^ 2) ^ 2 / 8) *
        (-Real.log ((1 - x ^ 2) ^ 2 / (4 * (1 + (1 - x ^ 2) ^ 2))) /
          (-Real.log ((1 - x ^ 2) ^ 2 / (4 * (1 + (1 - x ^ 2) ^ 2))) + 1)) ^ 2 := by
  rw [c2CounterexamplePotential_def]

private lemma c2CounterexamplePotential_eq_cexQ {x : ℝ} (hx : ¬ (x = 1 ∨ x = -1)) :
    c2CounterexamplePotential x = ((1 - x ^ 2) ^ 2 / 8) * (cexQ x) ^ 2 := by
  simp only [c2CounterexamplePotential_apply, hx, ↓reduceIte, cexQ, cexL, cexW, cexS]

private lemma cexS_neg (x : ℝ) : cexS (-x) = cexS x := by
  simp [cexS]

private lemma cexW_neg (x : ℝ) : cexW (-x) = cexW x := by
  simp [cexW, cexS_neg]

private lemma cexL_neg (x : ℝ) : cexL (-x) = cexL x := by
  simp [cexL, cexW_neg]

private lemma cexQ_neg (x : ℝ) : cexQ (-x) = cexQ x := by
  simp [cexQ, cexL_neg]

private lemma cex_even (x : ℝ) :
    c2CounterexamplePotential (-x) = c2CounterexamplePotential x := by
  have hcond : (-x = 1 ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
    constructor <;> (rintro (h | h) <;> [right; left] <;> linarith)
  simp only [c2CounterexamplePotential_apply, hcond, neg_sq]

private lemma cexS_pos {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) : 0 < cexS x := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h2 : 1 + x ≠ 0 := by intro h; apply hxm1; linarith
  have hsq : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h1 h2
  dsimp [cexS]; positivity

private lemma cexW_bounds {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    0 < cexW x ∧ cexW x < 1 / 4 := by
  have hs := cexS_pos hx1 hxm1
  refine ⟨by dsimp [cexW]; positivity, ?_⟩
  dsimp [cexW]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma cexL_gt_one {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) : 1 < cexL x := by
  obtain ⟨hw0, hw4⟩ := cexW_bounds hx1 hxm1
  have hlog_lt : Real.log (cexW x) < Real.log (1 / 4) := Real.log_lt_log hw0 hw4
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
  have hlog14 : Real.log (1 / 4) = -Real.log 4 := by
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
  dsimp [cexL]
  linarith

private lemma cexQ_bounds {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    0 < cexQ x ∧ cexQ x < 1 := by
  have hL := cexL_gt_one hx1 hxm1
  dsimp [cexQ]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-! ### 2. $C^2$ Regularity and Second Derivative at $\pm 1$ -/

private def cexS' (x : ℝ) : ℝ := -4 * x * (1 - x ^ 2)

private def cexS'' (x : ℝ) : ℝ := 4 * (3 * x ^ 2 - 1)

private def cexD1 (x : ℝ) : ℝ :=
  if x = 1 ∨ x = -1 then 0
  else (1 / 8) * cexS' x *
    (cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2))

private def cexD2 (x : ℝ) : ℝ :=
  if x = 1 ∨ x = -1 then 1
  else (1 / 8) * cexS'' x *
      (cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2)) +
    (1 / 8) * (-32 * x ^ 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2) +
      32 * x ^ 2 / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 4) +
      2 * cexS' x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 2) -
      64 * x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 3))

private lemma hasDerivAt_cexS (x : ℝ) : HasDerivAt cexS (cexS' x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by ring)
  exact (h1.pow 2).congr_deriv (by dsimp [cexS']; norm_num; ring)

private lemma hasDerivAt_cexS' (x : ℝ) : HasDerivAt cexS' (cexS'' x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -4 * y) (-4) x :=
    ((hasDerivAt_id' x).const_mul (-4)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by dsimp [cexS'']; ring)

private lemma hasDerivAt_cexL {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    HasDerivAt cexL (-cexS' x / (cexS x * (1 + cexS x))) x := by
  have hs := cexS_pos hx1 hxm1
  obtain ⟨hw0, _⟩ := cexW_bounds hx1 hxm1
  have hden : HasDerivAt (fun y : ℝ ↦ 4 * (1 + cexS y)) (4 * cexS' x) x :=
    ((hasDerivAt_cexS x).const_add 1).const_mul 4
  have hw : HasDerivAt cexW ((cexS' x * (4 * (1 + cexS x)) - cexS x * (4 * cexS' x)) /
      (4 * (1 + cexS x)) ^ 2) x :=
    (hasDerivAt_cexS x).div hden (by positivity)
  refine ((hw.log hw0.ne').neg).congr_deriv ?_
  have hs_ne : cexS x ≠ 0 := hs.ne'
  have h1s_ne : 1 + cexS x ≠ 0 := by positivity
  dsimp [cexW]
  field_simp
  ring

private lemma hasDerivAt_cexQ {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    HasDerivAt cexQ (-cexS' x / (cexS x * (1 + cexS x) * (cexL x + 1) ^ 2)) x := by
  have hs := cexS_pos hx1 hxm1
  have hL := cexL_gt_one hx1 hxm1
  have hL1 : cexL x + 1 ≠ 0 := by linarith
  have hdL := hasDerivAt_cexL hx1 hxm1
  refine (hdL.div (hdL.add_const 1) hL1).congr_deriv ?_
  have hs_ne : cexS x ≠ 0 := hs.ne'
  have h1s_ne : 1 + cexS x ≠ 0 := by positivity
  field_simp
  ring

private lemma hasDerivAt_cex_ne {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    HasDerivAt c2CounterexamplePotential (cexD1 x) x := by
  have hs := cexS_pos hx1 hxm1
  have hL := cexL_gt_one hx1 hxm1
  have hev : c2CounterexamplePotential =ᶠ[𝓝 x] fun y ↦ (1 / 8 : ℝ) * cexS y * cexQ y ^ 2 := by
    have hopen : IsOpen {y : ℝ | y ≠ 1 ∧ y ≠ -1} :=
      isOpen_ne.inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hx1, hxm1⟩] with y hy
    have hnot : ¬ (y = 1 ∨ y = -1) := by rintro (rfl | rfl) <;> tauto
    rw [c2CounterexamplePotential_eq_cexQ hnot]
    dsimp [cexS]
    ring
  have hd : HasDerivAt (fun y ↦ (1 / 8 : ℝ) * cexS y * cexQ y ^ 2) (cexD1 x) x := by
    have h1 := ((hasDerivAt_cexS x).const_mul (1 / 8 : ℝ)).mul ((hasDerivAt_cexQ hx1 hxm1).pow 2)
    refine h1.congr_deriv ?_
    have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> tauto
    simp only [cexD1, hnot, ↓reduceIte, Pi.pow_apply]
    have hs_ne : cexS x ≠ 0 := hs.ne'
    have h1s_ne : 1 + cexS x ≠ 0 := by positivity
    have hL1 : cexL x + 1 ≠ 0 := by linarith
    field_simp
    ring
  exact hd.congr_of_eventuallyEq hev

private lemma cexS'_sq_div_cexS {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    cexS' x ^ 2 / cexS x = 16 * x ^ 2 := by
  have hs := cexS_pos hx1 hxm1
  have hs_ne : cexS x ≠ 0 := hs.ne'
  have h1x2 : 1 - x ^ 2 ≠ 0 := by
    intro h
    apply hs_ne
    dsimp [cexS]
    rw [h, zero_pow (by norm_num)]
  dsimp [cexS', cexS]
  field_simp
  ring

private lemma hasDerivAt_cexD1_ne {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    HasDerivAt cexD1 (cexD2 x) x := by
  have hs := cexS_pos hx1 hxm1
  have hL := cexL_gt_one hx1 hxm1
  have hs_ne : cexS x ≠ 0 := hs.ne'
  have h1s_ne : 1 + cexS x ≠ 0 := by positivity
  have hL1 : cexL x + 1 ≠ 0 := by linarith
  let A : ℝ → ℝ := fun y ↦ cexQ y ^ 2 - 2 * cexQ y / ((1 + cexS y) * (cexL y + 1) ^ 2)
  have hev : cexD1 =ᶠ[𝓝 x] fun y ↦ (1 / 8 : ℝ) * cexS' y * A y := by
    have hopen : IsOpen {y : ℝ | y ≠ 1 ∧ y ≠ -1} := isOpen_ne.inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hx1, hxm1⟩] with y hy
    have hnot : ¬ (y = 1 ∨ y = -1) := by rintro (rfl | rfl) <;> tauto
    simp [cexD1, A, hnot]
  have hdQ := hasDerivAt_cexQ hx1 hxm1
  have hdL := hasDerivAt_cexL hx1 hxm1
  have hdS := hasDerivAt_cexS x
  have hdS' := hasDerivAt_cexS' x
  have hd_den : HasDerivAt (fun y ↦ (1 + cexS y) * (cexL y + 1) ^ 2)
      (cexS' x * (cexL x + 1) ^ 2 +
        (1 + cexS x) * (2 * (cexL x + 1) ^ 1 * (-cexS' x / (cexS x * (1 + cexS x))))) x :=
    (hdS.const_add 1).mul ((hdL.add_const 1).pow 2)
  have hd_frac : HasDerivAt (fun y ↦ 2 * cexQ y / ((1 + cexS y) * (cexL y + 1) ^ 2))
      ((2 * (-cexS' x / (cexS x * (1 + cexS x) * (cexL x + 1) ^ 2)) *
          ((1 + cexS x) * (cexL x + 1) ^ 2) -
        2 * cexQ x * (cexS' x * (cexL x + 1) ^ 2 +
          (1 + cexS x) * (2 * (cexL x + 1) ^ 1 * (-cexS' x / (cexS x * (1 + cexS x)))))) /
        ((1 + cexS x) * (cexL x + 1) ^ 2) ^ 2) x :=
    (hdQ.const_mul 2).div hd_den (mul_ne_zero h1s_ne (pow_ne_zero 2 hL1))
  have hdA : HasDerivAt A
      (2 * cexQ x ^ 1 * (-cexS' x / (cexS x * (1 + cexS x) * (cexL x + 1) ^ 2)) -
        (2 * (-cexS' x / (cexS x * (1 + cexS x) * (cexL x + 1) ^ 2)) *
            ((1 + cexS x) * (cexL x + 1) ^ 2) -
          2 * cexQ x * (cexS' x * (cexL x + 1) ^ 2 +
            (1 + cexS x) * (2 * (cexL x + 1) ^ 1 * (-cexS' x / (cexS x * (1 + cexS x)))))) /
          ((1 + cexS x) * (cexL x + 1) ^ 2) ^ 2) x :=
    (hdQ.pow 2).sub hd_frac
  have hprod := (hdS'.const_mul (1 / 8 : ℝ)).mul hdA
  refine (hprod.congr_deriv ?_).congr_of_eventuallyEq hev
  have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> tauto
  simp only [cexD2, A, hnot, ↓reduceIte]
  have hsq_quot : cexS' x ^ 2 = 16 * x ^ 2 * cexS x :=
    (div_eq_iff hs_ne).mp (cexS'_sq_div_cexS hx1 hxm1)
  field_simp
  rw [hsq_quot]
  ring

private lemma hasDerivAt_of_punctured {f f' : ℝ → ℝ} {c r : ℝ} (hr : 0 < r)
    (hfc : ContinuousAt f c) (hf'c : ContinuousAt f' c)
    (hd : ∀ x ∈ Ioo (c - r) (c + r), x ≠ c → HasDerivAt f (f' x) x) :
    HasDerivAt f (f' c) c := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hf'c ε hε
  refine ⟨min r δ₀, lt_min hr hδ₀, fun {x} hx_ne hx ↦ ?_⟩
  have hx_ne' : x ≠ c := mem_compl_singleton_iff.mp hx_ne
  rw [Real.dist_eq] at hx
  have hx_Ioo : x ∈ Ioo (c - r) (c + r) := by
    have hlt : |x - c| < r := hx.trans_le (min_le_left r δ₀)
    rcases abs_lt.mp hlt with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hcont_on : ContinuousOn f (Ioo (c - r) (c + r)) := fun y hy ↦ by
    rcases eq_or_ne y c with rfl | hyc
    · exact hfc.continuousWithinAt
    · exact (hd y hy hyc).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hx_ne' with hxc | hcx
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxc
      (hcont_on.mono fun y hy ↦ ⟨by linarith [hx_Ioo.1, hy.1], by linarith [hy.2]⟩)
      (fun y hy ↦ hd y ⟨by linarith [hx_Ioo.1, hy.1], by linarith [hy.2]⟩ hy.2.ne)
    have hξ_dist : dist ξ c < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2), neg_sub]
      have hx_dist : c - x < δ₀ := by
        have := (abs_lt.mp (hx.trans_le (min_le_right r δ₀))).1
        linarith
      linarith [hξ.1]
    have h_eq : slope f c x = f' ξ := by
      rw [slope_def_field, ← neg_sub c x, ← neg_sub (f c) (f x), neg_div_neg_eq]
      exact hslope.symm
    rw [h_eq]
    exact hδ₀_ball hξ_dist
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hcx
      (hcont_on.mono fun y hy ↦ ⟨by linarith [hy.1], by linarith [hx_Ioo.2, hy.2]⟩)
      (fun y hy ↦ hd y ⟨by linarith [hy.1], by linarith [hx_Ioo.2, hy.2]⟩ hy.1.ne')
    have hξ_dist : dist ξ c < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
      have hx_dist : x - c < δ₀ := by
        have := (abs_lt.mp (hx.trans_le (min_le_right r δ₀))).2
        linarith
      linarith [hξ.2]
    rw [slope_def_field, ← hslope]
    exact hδ₀_ball hξ_dist

private lemma continuousAt_of_tendsto_nhdsNE {f : ℝ → ℝ} {a b : ℝ} (hfa : f a = b)
    (h : Tendsto f (𝓝[≠] a) (𝓝 b)) : ContinuousAt f a := by
  apply continuousWithinAt_compl_self.mp
  rw [ContinuousWithinAt, hfa]
  exact h

private lemma tendsto_cexS_one : Tendsto cexS (𝓝 1) (𝓝 0) := by
  have hc : Continuous cexS := by unfold cexS; fun_prop
  simpa [cexS] using (hc.continuousAt (x := 1)).tendsto

private lemma nhdsNE_one_ne : ∀ᶠ x in 𝓝[≠] (1 : ℝ), x ≠ 1 ∧ x ≠ -1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx1 hx0
  exact ⟨hx1, by linarith [mem_Ioi.mp hx0]⟩

private lemma tendsto_cexL_one : Tendsto cexL (𝓝[≠] 1) atTop := by
  have hw_pos : ∀ᶠ x in 𝓝[≠] (1 : ℝ), 0 < cexW x := by
    filter_upwards [nhdsNE_one_ne] with x hx
    exact (cexW_bounds hx.1 hx.2).1
  have hw_tend : Tendsto cexW (𝓝[≠] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ cexS x / (4 * (1 + cexS x))) (𝓝 1) (𝓝 (0 / (4 * (1 + 0)))) :=
      tendsto_cexS_one.div ((tendsto_cexS_one.const_add 1).const_mul 4) (by norm_num)
    simp only [zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hw_gt : Tendsto cexW (𝓝[≠] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_tend, hw_pos⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hw_gt)

private lemma tendsto_cexQ_one : Tendsto cexQ (𝓝[≠] 1) (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ (cexL x + 1)⁻¹) (𝓝[≠] 1) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_cexL_one.atTop_add tendsto_const_nhds)
  have hev : cexQ =ᶠ[𝓝[≠] (1 : ℝ)] fun x ↦ 1 - (cexL x + 1)⁻¹ := by
    filter_upwards [nhdsNE_one_ne] with x hx
    have hL := cexL_gt_one hx.1 hx.2
    have hL1 : cexL x + 1 ≠ 0 := by linarith
    dsimp [cexQ]; field_simp; ring
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.sub hinv

private lemma tendsto_cexS'_one : Tendsto cexS' (𝓝[≠] 1) (𝓝 0) := by
  have hc : Continuous cexS' := by unfold cexS'; fun_prop
  simpa [cexS'] using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_add_cexS_one : Tendsto (fun x : ℝ ↦ 1 + cexS x) (𝓝[≠] 1) (𝓝 1) := by
  simpa using (tendsto_cexS_one.const_add 1).mono_left nhdsWithin_le_nhds

private lemma tendsto_cexL_add_one_inv_one :
    Tendsto (fun x : ℝ ↦ (cexL x + 1)⁻¹) (𝓝[≠] 1) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_cexL_one.atTop_add tendsto_const_nhds)

private lemma tendsto_cex_bracket_one :
    Tendsto (fun x : ℝ ↦ cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2))
      (𝓝[≠] 1) (𝓝 1) := by
  have h2 : Tendsto (fun x : ℝ ↦ 2 * cexQ x * (1 + cexS x)⁻¹ * ((cexL x + 1)⁻¹) ^ 2)
      (𝓝[≠] 1) (𝓝 0) := by
    simpa using (((tendsto_cexQ_one.const_mul 2).mul
      (tendsto_one_add_cexS_one.inv₀ one_ne_zero)).mul (tendsto_cexL_add_one_inv_one.pow 2))
  have heq : (fun x : ℝ ↦ cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2)) =
      fun x ↦ cexQ x ^ 2 - 2 * cexQ x * (1 + cexS x)⁻¹ * ((cexL x + 1)⁻¹) ^ 2 := by
    ext x
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [heq]
  simpa using (tendsto_cexQ_one.pow 2).sub h2

private lemma tendsto_cex_one : Tendsto c2CounterexamplePotential (𝓝 1) (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ ↦ (1 / 8 : ℝ) * cexS x * cexQ x ^ 2) (𝓝[≠] 1) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 / 8 : ℝ) * cexS x) (𝓝[≠] 1) (𝓝 0) := by
      simpa using (tendsto_cexS_one.const_mul (1 / 8 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h1.mul (tendsto_cexQ_one.pow 2)
  have hev : (fun x ↦ (1 / 8 : ℝ) * cexS x * cexQ x ^ 2) =ᶠ[𝓝[≠] (1 : ℝ)]
      c2CounterexamplePotential := by
    filter_upwards [nhdsNE_one_ne] with x hx
    have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> tauto
    rw [c2CounterexamplePotential_eq_cexQ hnot]
    dsimp [cexS]
    ring
  have hc : ContinuousAt c2CounterexamplePotential 1 :=
    continuousAt_of_tendsto_nhdsNE (by simp) (hp.congr' hev)
  simpa using hc.tendsto

private lemma continuousAt_cexD1_one : ContinuousAt cexD1 1 := by
  have hp : Tendsto (fun x : ℝ ↦ (1 / 8 : ℝ) * cexS' x *
      (cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2))) (𝓝[≠] 1) (𝓝 0) := by
    simpa using ((tendsto_cexS'_one.const_mul (1 / 8 : ℝ)).mul tendsto_cex_bracket_one)
  have hev : (fun x ↦ (1 / 8 : ℝ) * cexS' x *
      (cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2))) =ᶠ[𝓝[≠] (1 : ℝ)] cexD1 := by
    filter_upwards [nhdsNE_one_ne] with x hx
    have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> tauto
    simp [cexD1, hnot]
  exact continuousAt_of_tendsto_nhdsNE (by simp [cexD1]) (hp.congr' hev)

private lemma continuousAt_cexD2_one : ContinuousAt cexD2 1 := by
  have hS'' : Tendsto cexS'' (𝓝[≠] 1) (𝓝 8) := by
    have hc : Continuous cexS'' := by unfold cexS''; fun_prop
    have h8 : cexS'' 1 = 8 := by norm_num [cexS'']
    simpa [h8] using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hS' := tendsto_cexS'_one
  have hS := tendsto_one_add_cexS_one
  have hL1 := tendsto_cexL_add_one_inv_one
  have hx2 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 1) (𝓝 1) := by
    simpa using ((continuous_pow 2).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have ht1 : Tendsto (fun x : ℝ ↦ -32 * x ^ 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2))
      (𝓝[≠] 1) (𝓝 0) := by
    have heq : (fun x : ℝ ↦ -32 * x ^ 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2)) =
        fun x ↦ -32 * x ^ 2 * cexQ x * (1 + cexS x)⁻¹ * ((cexL x + 1)⁻¹) ^ 2 := by
      ext x; simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
    rw [heq]
    simpa using ((((hx2.const_mul (-32 : ℝ)).mul tendsto_cexQ_one).mul
      (hS.inv₀ one_ne_zero)).mul (hL1.pow 2))
  have ht2 : Tendsto (fun x : ℝ ↦ 32 * x ^ 2 / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 4))
      (𝓝[≠] 1) (𝓝 0) := by
    have heq : (fun x : ℝ ↦ 32 * x ^ 2 / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 4)) =
        fun x ↦ 32 * x ^ 2 * ((1 + cexS x)⁻¹) ^ 2 * ((cexL x + 1)⁻¹) ^ 4 := by
      ext x; simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
    rw [heq]
    simpa using (((hx2.const_mul (32 : ℝ)).mul ((hS.inv₀ one_ne_zero).pow 2)).mul (hL1.pow 4))
  have ht3 : Tendsto (fun x : ℝ ↦ 2 * cexS' x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 2))
      (𝓝[≠] 1) (𝓝 0) := by
    have heq : (fun x : ℝ ↦ 2 * cexS' x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 2)) =
        fun x ↦ 2 * cexS' x ^ 2 * cexQ x * ((1 + cexS x)⁻¹) ^ 2 * ((cexL x + 1)⁻¹) ^ 2 := by
      ext x; simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
    rw [heq]
    simpa using (((((hS'.pow 2).const_mul (2 : ℝ)).mul tendsto_cexQ_one).mul
      ((hS.inv₀ one_ne_zero).pow 2)).mul (hL1.pow 2))
  have ht4 : Tendsto (fun x : ℝ ↦ 64 * x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 3))
      (𝓝[≠] 1) (𝓝 0) := by
    have heq : (fun x : ℝ ↦ 64 * x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 3)) =
        fun x ↦ 64 * x ^ 2 * cexQ x * ((1 + cexS x)⁻¹) ^ 2 * ((cexL x + 1)⁻¹) ^ 3 := by
      ext x; simp only [div_eq_mul_inv, mul_inv, inv_pow]; ring
    rw [heq]
    simpa using ((((hx2.const_mul (64 : ℝ)).mul tendsto_cexQ_one).mul
      ((hS.inv₀ one_ne_zero).pow 2)).mul (hL1.pow 3))
  have hp : Tendsto (fun x : ℝ ↦ (1 / 8 : ℝ) * cexS'' x *
        (cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2)) +
      (1 / 8 : ℝ) * (-32 * x ^ 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2) +
        32 * x ^ 2 / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 4) +
        2 * cexS' x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 2) -
        64 * x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 3))) (𝓝[≠] 1) (𝓝 1) := by
    have hmain := ((hS''.const_mul (1 / 8 : ℝ)).mul tendsto_cex_bracket_one).add
      ((((ht1.add ht2).add ht3).sub ht4).const_mul (1 / 8 : ℝ))
    simpa using hmain
  have hev : (fun x ↦ (1 / 8 : ℝ) * cexS'' x *
        (cexQ x ^ 2 - 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2)) +
      (1 / 8 : ℝ) * (-32 * x ^ 2 * cexQ x / ((1 + cexS x) * (cexL x + 1) ^ 2) +
        32 * x ^ 2 / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 4) +
        2 * cexS' x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 2) -
        64 * x ^ 2 * cexQ x / ((1 + cexS x) ^ 2 * (cexL x + 1) ^ 3))) =ᶠ[𝓝[≠] (1 : ℝ)] cexD2 := by
    filter_upwards [nhdsNE_one_ne] with x hx
    have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> tauto
    simp [cexD2, hnot]
  exact continuousAt_of_tendsto_nhdsNE (by simp [cexD2]) (hp.congr' hev)

private lemma cexD1_neg (x : ℝ) : cexD1 (-x) = -cexD1 x := by
  have hcond : (-x = 1 ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
    constructor <;> (rintro (h | h) <;> [right; left] <;> linarith)
  by_cases hx : x = 1 ∨ x = -1
  · simp only [cexD1, hcond, hx, ↓reduceIte, neg_zero]
  · have hs' : cexS' (-x) = -cexS' x := by dsimp [cexS']; ring
    simp only [cexD1, hcond, hx, ↓reduceIte, hs', cexS_neg, cexL_neg, cexQ_neg]
    ring

private lemma cexD2_neg (x : ℝ) : cexD2 (-x) = cexD2 x := by
  have hcond : (-x = 1 ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
    constructor <;> (rintro (h | h) <;> [right; left] <;> linarith)
  by_cases hx : x = 1 ∨ x = -1
  · simp only [cexD2, hcond, hx, ↓reduceIte]
  · have hs' : cexS' (-x) = -cexS' x := by dsimp [cexS']; ring
    have hs'' : cexS'' (-x) = cexS'' x := by dsimp [cexS'']; ring
    simp only [cexD2, hcond, hx, ↓reduceIte, hs', hs'', cexS_neg, cexL_neg, cexQ_neg]
    ring

private lemma cex_hasDerivAt_all (x : ℝ) : HasDerivAt c2CounterexamplePotential (cexD1 x) x := by
  have hd1 : HasDerivAt c2CounterexamplePotential (cexD1 1) 1 := by
    have hcont1 : ContinuousAt c2CounterexamplePotential 1 := by
      rw [ContinuousAt, show c2CounterexamplePotential 1 = 0 by simp]
      exact tendsto_cex_one
    exact hasDerivAt_of_punctured (by norm_num : (0 : ℝ) < 1) hcont1 continuousAt_cexD1_one
      fun y hy hy1 ↦ hasDerivAt_cex_ne hy1 (by linarith [hy.1])
  rcases eq_or_ne x 1 with rfl | hx1
  · exact hd1
  · rcases eq_or_ne x (-1) with rfl | hxm1
    · have hd1' : HasDerivAt c2CounterexamplePotential (cexD1 1) (-(-1 : ℝ)) := by
        norm_num; exact hd1
      have hcomp : HasDerivAt (fun y : ℝ ↦ c2CounterexamplePotential (-y)) (cexD1 (-1)) (-1) :=
        (hd1'.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))).congr_deriv (by simp [cexD1])
      rwa [show (fun y : ℝ ↦ c2CounterexamplePotential (-y)) = c2CounterexamplePotential from
        funext cex_even] at hcomp
    · exact hasDerivAt_cex_ne hx1 hxm1

private lemma cexD1_hasDerivAt_all (x : ℝ) : HasDerivAt cexD1 (cexD2 x) x := by
  have hd1 : HasDerivAt cexD1 (cexD2 1) 1 :=
    hasDerivAt_of_punctured (by norm_num : (0 : ℝ) < 1) continuousAt_cexD1_one
      continuousAt_cexD2_one fun y hy hy1 ↦ hasDerivAt_cexD1_ne hy1 (by linarith [hy.1])
  rcases eq_or_ne x 1 with rfl | hx1
  · exact hd1
  · rcases eq_or_ne x (-1) with rfl | hxm1
    · have hd1' : HasDerivAt cexD1 (cexD2 1) (-(-1 : ℝ)) := by norm_num; exact hd1
      have hcomp : HasDerivAt (fun y : ℝ ↦ -cexD1 (-y)) (cexD2 (-1)) (-1) :=
        (hd1'.comp (-1 : ℝ) (hasDerivAt_neg (-1 : ℝ))).neg.congr_deriv (by simp [cexD2])
      have hfun : (fun y : ℝ ↦ -cexD1 (-y)) = cexD1 :=
        funext fun y ↦ by rw [cexD1_neg, neg_neg]
      rwa [hfun] at hcomp
    · exact hasDerivAt_cexD1_ne hx1 hxm1

private lemma continuousAt_cexD2_ne {x : ℝ} (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
    ContinuousAt cexD2 x := by
  have hL := cexL_gt_one hx1 hxm1
  have h1s_ne : 1 + cexS x ≠ 0 := by have : 0 ≤ cexS x := sq_nonneg _; positivity
  have hL1 : cexL x + 1 ≠ 0 := by linarith
  have hcS : Continuous cexS := by unfold cexS; fun_prop
  have hcS' : Continuous cexS' := by unfold cexS'; fun_prop
  have hcS'' : Continuous cexS'' := by unfold cexS''; fun_prop
  have hcW : Continuous cexW :=
    hcS.div ((hcS.const_add 1).const_mul 4) fun z ↦ by have : 0 ≤ cexS z := sq_nonneg _; positivity
  have hcL : ContinuousAt cexL x :=
    (hcW.continuousAt.log (cexW_bounds hx1 hxm1).1.ne').neg
  have hcQ : ContinuousAt cexQ x := hcL.div (hcL.add continuousAt_const) hL1
  have hden1 : ContinuousAt (fun y : ℝ ↦ (1 + cexS y) * (cexL y + 1) ^ 2) x :=
    (hcS.continuousAt.const_add 1).mul ((hcL.add continuousAt_const).pow 2)
  have hden2 : ContinuousAt (fun y : ℝ ↦ (1 + cexS y) ^ 2 * (cexL y + 1) ^ 4) x :=
    ((hcS.continuousAt.const_add 1).pow 2).mul ((hcL.add continuousAt_const).pow 4)
  have hden3 : ContinuousAt (fun y : ℝ ↦ (1 + cexS y) ^ 2 * (cexL y + 1) ^ 2) x :=
    ((hcS.continuousAt.const_add 1).pow 2).mul ((hcL.add continuousAt_const).pow 2)
  have hden4 : ContinuousAt (fun y : ℝ ↦ (1 + cexS y) ^ 2 * (cexL y + 1) ^ 3) x :=
    ((hcS.continuousAt.const_add 1).pow 2).mul ((hcL.add continuousAt_const).pow 3)
  have hc_expr : ContinuousAt (fun y : ℝ ↦ (1 / 8 : ℝ) * cexS'' y *
        (cexQ y ^ 2 - 2 * cexQ y / ((1 + cexS y) * (cexL y + 1) ^ 2)) +
      (1 / 8 : ℝ) * (-32 * y ^ 2 * cexQ y / ((1 + cexS y) * (cexL y + 1) ^ 2) +
        32 * y ^ 2 / ((1 + cexS y) ^ 2 * (cexL y + 1) ^ 4) +
        2 * cexS' y ^ 2 * cexQ y / ((1 + cexS y) ^ 2 * (cexL y + 1) ^ 2) -
        64 * y ^ 2 * cexQ y / ((1 + cexS y) ^ 2 * (cexL y + 1) ^ 3))) x := by
    refine ((hcS''.continuousAt.const_mul (1 / 8 : ℝ)).mul ((hcQ.pow 2).sub
      ((hcQ.const_mul 2).div hden1 (mul_ne_zero h1s_ne (pow_ne_zero 2 hL1))))).add
      ((((((((continuous_pow 2).continuousAt.const_mul (-32 : ℝ)).mul hcQ).div
          hden1 (mul_ne_zero h1s_ne (pow_ne_zero 2 hL1))).add
        (((continuous_pow 2).continuousAt.const_mul (32 : ℝ)).div
          hden2 (mul_ne_zero (pow_ne_zero 2 h1s_ne) (pow_ne_zero 4 hL1)))).add
        ((((hcS'.continuousAt.pow 2).const_mul (2 : ℝ)).mul hcQ).div
          hden3 (mul_ne_zero (pow_ne_zero 2 h1s_ne) (pow_ne_zero 2 hL1)))).sub
        ((((continuous_pow 2).continuousAt.const_mul (64 : ℝ)).mul hcQ).div
          hden4 (mul_ne_zero (pow_ne_zero 2 h1s_ne) (pow_ne_zero 3 hL1)))).const_mul (1 / 8 : ℝ))
  have hev : cexD2 =ᶠ[𝓝 x] fun y : ℝ ↦ (1 / 8 : ℝ) * cexS'' y *
        (cexQ y ^ 2 - 2 * cexQ y / ((1 + cexS y) * (cexL y + 1) ^ 2)) +
      (1 / 8 : ℝ) * (-32 * y ^ 2 * cexQ y / ((1 + cexS y) * (cexL y + 1) ^ 2) +
        32 * y ^ 2 / ((1 + cexS y) ^ 2 * (cexL y + 1) ^ 4) +
        2 * cexS' y ^ 2 * cexQ y / ((1 + cexS y) ^ 2 * (cexL y + 1) ^ 2) -
        64 * y ^ 2 * cexQ y / ((1 + cexS y) ^ 2 * (cexL y + 1) ^ 3)) := by
    have hopen : IsOpen {y : ℝ | y ≠ 1 ∧ y ≠ -1} := isOpen_ne.inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hx1, hxm1⟩] with y hy
    have hnot : ¬ (y = 1 ∨ y = -1) := by rintro (rfl | rfl) <;> tauto
    simp [cexD2, hnot]
  exact hc_expr.congr_of_eventuallyEq hev

private lemma continuous_cexD2 : Continuous cexD2 := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 1 with rfl | hx1
  · exact continuousAt_cexD2_one
  · rcases eq_or_ne x (-1) with rfl | hxm1
    · have hc1 : ContinuousAt cexD2 (-(-1 : ℝ)) := by norm_num; exact continuousAt_cexD2_one
      have hc := hc1.comp (continuous_neg.continuousAt (x := (-1 : ℝ)))
      have hfun : cexD2 ∘ Neg.neg = cexD2 := funext cexD2_neg
      rwa [hfun] at hc
    · exact continuousAt_cexD2_ne hx1 hxm1

/-- `c2CounterexamplePotential` satisfies `IsDoubleWellPotential`: it is even, `ContDiff ℝ 2`,
globally nonnegative with minima `0` at `±1`, strictly positive on `(-1, 1)`, and satisfies
`U'' (±1) = 1`. -/
theorem isDoubleWellPotential_c2CounterexamplePotential :
    IsDoubleWellPotential c2CounterexamplePotential := by
  rw [isDoubleWellPotential_iff]
  have hd1 : deriv c2CounterexamplePotential = cexD1 :=
    funext fun x ↦ (cex_hasDerivAt_all x).deriv
  have hd2 : deriv (deriv c2CounterexamplePotential) = cexD2 := by
    rw [hd1]; exact funext fun x ↦ (cexD1_hasDerivAt_all x).deriv
  have hC1_D1 : ContDiff ℝ 1 cexD1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (cexD1_hasDerivAt_all x).differentiableAt, ?_⟩
    rw [show deriv cexD1 = cexD2 from funext fun x ↦ (cexD1_hasDerivAt_all x).deriv]
    exact continuous_cexD2
  have hC2 : ContDiff ℝ 2 c2CounterexamplePotential := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (cex_hasDerivAt_all x).differentiableAt, ⟨fun h ↦ by simp at h, ?_⟩⟩
    rw [hd1]
    exact hC1_D1
  refine ⟨cex_even, hC2, ⟨fun x ↦ ?_, by simp, by simp⟩, fun x hx1 hx2 ↦ ?_,
    ⟨by rw [hd2]; simp [cexD2], by rw [hd2]; simp [cexD2]⟩⟩
  · by_cases hx : x = 1 ∨ x = -1
    · simp [hx]
    · rw [c2CounterexamplePotential_eq_cexQ hx]
      positivity
  · have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> linarith
    have hq := (cexQ_bounds (by linarith) (by linarith)).1
    have hxsq : 0 < 1 - x ^ 2 := by nlinarith
    rw [c2CounterexamplePotential_eq_cexQ hnot]
    positivity

/-! ### 3. Divergence of the Quadrature Remainder and Failure of Prefactor Asymptotics -/

private lemma inv_sqrt_two_mul_cex_eq {x : ℝ}
    (hx1 : x ≠ 1) (hxm1 : x ≠ -1) (hx_in : x ∈ Ioo (-1) 1) :
    (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹ =
      (1 - x)⁻¹ + (1 + x)⁻¹ + 2 / ((1 - x ^ 2) * cexL x) := by
  have hnot : ¬ (x = 1 ∨ x = -1) := by rintro (rfl | rfl) <;> tauto
  have hL := cexL_gt_one hx1 hxm1
  have hq := (cexQ_bounds hx1 hxm1).1
  have h1x : 0 < 1 - x := sub_pos.mpr hx_in.2
  have h1px : 0 < 1 + x := by linarith [hx_in.1]
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx_in.1, hx_in.2]
  have hsq_eq : 2 * c2CounterexamplePotential x = ((1 - x ^ 2) / 2 * cexQ x) ^ 2 := by
    rw [c2CounterexamplePotential_eq_cexQ hnot]
    ring
  rw [hsq_eq, Real.sqrt_sq (by positivity)]
  have h1x_ne : 1 - x ≠ 0 := h1x.ne'
  have h1px_ne : 1 + x ≠ 0 := h1px.ne'
  have hL_ne : cexL x ≠ 0 := by linarith
  have hL1_ne : cexL x + 1 ≠ 0 := by linarith
  have h1x2_eq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  dsimp [cexQ]
  rw [h1x2_eq]
  field_simp
  ring

private lemma cexL_le_five_mul_neg_log {x : ℝ} (hx12 : 1 / 2 ≤ x) (hx1 : x < 1) :
    cexL x ≤ 5 * (-Real.log (1 - x)) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_le : 1 - x ≤ 1 / 2 := by linarith
  have h1px : 1 ≤ 1 + x := by linarith
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hs_ge : (1 - x) ^ 2 ≤ cexS x := by
    have hfac : cexS x = (1 - x) ^ 2 * (1 + x) ^ 2 := by dsimp [cexS]; ring
    rw [hfac]
    nlinarith [sq_nonneg (1 - x)]
  have hs_le1 : cexS x ≤ 1 := by
    dsimp [cexS]
    nlinarith
  have hw_ge : (1 - x) ^ 2 / 8 ≤ cexW x := by
    have hs0 : 0 ≤ cexS x := sq_nonneg _
    dsimp [cexW]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hlog_le : cexL x ≤ -Real.log ((1 - x) ^ 2 / 8) := by
    dsimp [cexL]
    exact neg_le_neg (Real.log_le_log (by positivity) hw_ge)
  have hlog_expand : -Real.log ((1 - x) ^ 2 / 8) = Real.log 8 - 2 * Real.log (1 - x) := by
    rw [Real.log_div (pow_ne_zero 2 h1x.ne') (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlog2_le : Real.log 2 ≤ -Real.log (1 - x) := by
    have h := Real.log_le_log h1x h1x_le
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
    linarith
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

private lemma continuousOn_two_div_cexL {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ContinuousOn (fun x : ℝ ↦ 2 / ((1 - x ^ 2) * cexL x)) (Icc a b) := by
  refine ContinuousOn.div continuousOn_const (ContinuousOn.mul ?_ ?_) fun x hx ↦ ?_
  · fun_prop
  · refine Real.continuousOn_log.neg.comp ?_ fun x hx ↦
      (cexW_bounds (by linarith [hx.2, hb]) (by linarith [hx.1, ha])).1.ne'
    unfold cexW cexS
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z _ ↦ by positivity
  · have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ha, hb]
    have hL := cexL_gt_one (by linarith [hx.2, hb]) (by linarith [hx.1, ha])
    positivity

private lemma tail_integral_lower_bound {y : ℝ} (hy12 : 1 / 2 ≤ y) (hy1 : y < 1) :
    (Real.log (-Real.log (1 - y)) - Real.log (Real.log 2)) / 5 ≤
      ∫ x in (1 / 2 : ℝ)..y, 2 / ((1 - x ^ 2) * cexL x) := by
  have hcont_f : ContinuousOn (fun x : ℝ ↦ 2 / ((1 - x ^ 2) * cexL x)) (Icc (1 / 2) y) :=
    continuousOn_two_div_cexL (by norm_num) hy1
  have hcont_g : ContinuousOn (fun x : ℝ ↦ 1 / (5 * ((1 - x) * (-Real.log (1 - x)))))
      (Icc (1 / 2) y) := by
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_))
      fun x hx ↦ ?_
    · exact Real.continuousOn_log.neg.comp (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ (sub_pos.mpr (by linarith [hx.2, hy1])).ne'
    · have h1x : 0 < 1 - x := by linarith [hx.2, hy1]
      have hlog_pos : 0 < -Real.log (1 - x) := by
        have h := Real.log_lt_log h1x (by linarith [hx.1] : 1 - x < 1)
        rw [Real.log_one] at h; linarith
      exact (mul_pos (by norm_num) (mul_pos h1x hlog_pos)).ne'
  have hmono : (∫ x in (1 / 2 : ℝ)..y, 1 / (5 * ((1 - x) * (-Real.log (1 - x))))) ≤
      ∫ x in (1 / 2 : ℝ)..y, 2 / ((1 - x ^ 2) * cexL x) := by
    refine intervalIntegral.integral_mono_on hy12
      (hcont_g.intervalIntegrable_of_Icc hy12)
      (hcont_f.intervalIntegrable_of_Icc hy12) fun x hx ↦ ?_
    have h1x : 0 < 1 - x := by linarith [hx.2, hy1]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have h1x2_le : 1 - x ^ 2 ≤ 2 * (1 - x) := by
      have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
      nlinarith [hx.2, hy1]
    have hL_pos : 0 < cexL x := lt_trans zero_lt_one (cexL_gt_one (by linarith [hx.2, hy1])
      (by linarith [hx.1]))
    have hL_le := cexL_le_five_mul_neg_log hx.1 (by linarith [hx.2, hy1])
    have hden : (1 - x ^ 2) * cexL x ≤ 10 * ((1 - x) * (-Real.log (1 - x))) := by
      calc (1 - x ^ 2) * cexL x ≤ (2 * (1 - x)) * (5 * (-Real.log (1 - x))) :=
            mul_le_mul h1x2_le hL_le hL_pos.le (by positivity)
        _ = 10 * ((1 - x) * (-Real.log (1 - x))) := by ring
    have hlog_pos : 0 < -Real.log (1 - x) := by
      have h := Real.log_lt_log h1x (by linarith [hx.1] : 1 - x < 1)
      rw [Real.log_one] at h; linarith
    have hden_g : 0 < 5 * ((1 - x) * (-Real.log (1 - x))) :=
      mul_pos (by norm_num) (mul_pos h1x hlog_pos)
    have hden_f : 0 < (1 - x ^ 2) * cexL x :=
      mul_pos (by nlinarith [hx.1, hx.2, hy1]) hL_pos
    rw [div_le_div_iff₀ hden_g hden_f]
    linarith
  have hftc : ∫ x in (1 / 2 : ℝ)..y, 1 / (5 * ((1 - x) * (-Real.log (1 - x)))) =
      (Real.log (-Real.log (1 - y)) - Real.log (Real.log 2)) / 5 := by
    have hd : ∀ x ∈ uIcc (1 / 2 : ℝ) y,
        HasDerivAt (fun s ↦ Real.log (-Real.log (1 - s)) / 5)
          (1 / (5 * ((1 - x) * (-Real.log (1 - x))))) x := fun x hx ↦ by
      rw [uIcc_of_le hy12] at hx
      have h1x : 0 < 1 - x := by linarith [hx.2, hy1]
      have hlog_pos : 0 < -Real.log (1 - x) := by
        have h := Real.log_lt_log h1x (by linarith [hx.1] : 1 - x < 1)
        rw [Real.log_one] at h; linarith
      have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) ((1 - x)⁻¹) x := by
        refine (((hasDerivAt_id' x).const_sub 1).log h1x.ne').neg.congr_deriv ?_
        have h1x_ne : 1 - x ≠ 0 := h1x.ne'
        field_simp
      refine ((hd1.log hlog_pos.ne').div_const 5).congr_deriv ?_
      have h1x_ne : 1 - x ≠ 0 := h1x.ne'
      have hlog_ne : -Real.log (1 - x) ≠ 0 := hlog_pos.ne'
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_g.intervalIntegrable_of_Icc hy12)]
    have hhalf : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
      norm_num
      rw [one_div, Real.log_inv, neg_neg]
    rw [hhalf]
    ring
  linarith

/-- Any centered domain wall kink `ψ` for `c2CounterexamplePotential` fails to admit positive
constants `κ, C > 0` satisfying the exponential prefactor remainder bounds
`|ψ(t) + 1 - κ e^t| ≤ C e^{2t}` and `|ψ(t) - 1 + κ e^{-t}| ≤ C e^{-2t}` for all `t : ℝ`. -/
theorem not_c2CounterexampleKink_asymptotics {ψ : ℝ → ℝ}
    (hψ : IsDomainWallKink c2CounterexamplePotential ψ) :
    ¬ ∃ κ > 0, ∃ C > 0, ∀ t : ℝ,
      |ψ t + 1 - κ * Real.exp t| ≤ C * Real.exp (2 * t) ∧
        |ψ t - 1 + κ * Real.exp (-t)| ≤ C * Real.exp (-2 * t) := by
  rintro ⟨κ, hκ, C, hC, hbound⟩
  have hU := isDoubleWellPotential_c2CounterexamplePotential
  have hmem := domainWallKink_mem_Ioo hU hψ
  have hderiv := domainWallKink_deriv_eq_sqrt hU hψ
  have hψ_diff := hψ.1.differentiable (by decide)
  have hmono : StrictMono ψ := strictMono_of_deriv_pos fun t ↦ by
    rw [hderiv t]
    exact Real.sqrt_pos.mpr (mul_pos two_pos (hU.2.2.2.1 (ψ t) (hmem t).1 (hmem t).2))
  have hub_exp : ∀ t ≥ 0, (1 - ψ t) * Real.exp t ≤ κ + C := fun t ht ↦ by
    have hleft := (abs_le.mp (hbound t).2).1
    have h1 : 1 - ψ t ≤ (κ + C) * Real.exp (-t) := by
      have hexp2 : Real.exp (-2 * t) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      have hCexp : C * Real.exp (-2 * t) ≤ C * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left hexp2 hC.le
      linarith
    calc (1 - ψ t) * Real.exp t ≤ ((κ + C) * Real.exp (-t)) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = (κ + C) * (Real.exp (-t) * Real.exp t) := by ring
      _ = κ + C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hquad_id : ∀ t ≥ 0,
      t = (∫ x in (0 : ℝ)..(ψ t), (1 - x)⁻¹) + (∫ x in (0 : ℝ)..(ψ t), (1 + x)⁻¹) +
        ∫ x in (0 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x) := by
    intro t ht
    have hψ_nonneg : 0 ≤ ψ t := hψ.2.2.1 ▸ hmono.monotone ht
    have hψ_lt1 : ψ t < 1 := (hmem t).2
    have hg_cont : ContinuousOn (fun x ↦ (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹)
        (Ioo (-1) 1) :=
      ContinuousOn.inv₀ ((continuousOn_const.mul hU.2.1.continuous.continuousOn).sqrt)
        fun x hx ↦ Real.sqrt_ne_zero'.mpr (mul_pos two_pos (hU.2.2.2.1 x hx.1 hx.2))
    have hftc : (∫ x in (0 : ℝ)..(ψ t), (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹) = t := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := t)
        (f := ψ) (f' := deriv ψ)
        (g := fun x ↦ (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹)
        (fun s _ ↦ (hψ_diff s).hasDerivAt)
        (hψ.1.continuous_deriv (by decide)).continuousOn
        (hg_cont.mono fun x ⟨s, _, hs⟩ ↦ hs ▸ hmem s)
      rw [hψ.2.2.1] at hcomp
      have hones : ∀ s ∈ uIcc 0 t,
          ((fun x ↦ (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹) ∘ ψ) s * deriv ψ s = 1 :=
        fun s _ ↦ by
          dsimp only [Function.comp_apply]
          rw [hderiv s]
          exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr
            (mul_pos two_pos (hU.2.2.2.1 (ψ s) (hmem s).1 (hmem s).2)))
      rw [intervalIntegral.integral_congr hones, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, mul_one] at hcomp
      exact hcomp.symm
    have hcont1 : ContinuousOn (fun x : ℝ ↦ (1 - x)⁻¹) (Icc 0 (ψ t)) :=
      (continuousOn_const.sub continuousOn_id).inv₀ fun x hx ↦ by dsimp; linarith [hx.2, hψ_lt1]
    have hcont2 : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Icc 0 (ψ t)) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by dsimp; linarith [hx.1]
    have hcont3 : ContinuousOn (fun x : ℝ ↦ 2 / ((1 - x ^ 2) * cexL x)) (Icc 0 (ψ t)) :=
      continuousOn_two_div_cexL (by norm_num) hψ_lt1
    have hsum_eq : (∫ x in (0 : ℝ)..(ψ t), (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹) =
        (∫ x in (0 : ℝ)..(ψ t), ((1 - x)⁻¹ + (1 + x)⁻¹ + 2 / ((1 - x ^ 2) * cexL x))) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hψ_nonneg] at hx
        exact inv_sqrt_two_mul_cex_eq (by linarith [hx.2, hψ_lt1]) (by linarith [hx.1])
          ⟨by linarith [hx.1], hx.2.trans_lt hψ_lt1⟩
    calc t = ∫ x in (0 : ℝ)..(ψ t), (Real.sqrt (2 * c2CounterexamplePotential x))⁻¹ := hftc.symm
      _ = ∫ x in (0 : ℝ)..(ψ t), ((1 - x)⁻¹ + (1 + x)⁻¹ + 2 / ((1 - x ^ 2) * cexL x)) := hsum_eq
      _ = (∫ x in (0 : ℝ)..(ψ t), (1 - x)⁻¹) + (∫ x in (0 : ℝ)..(ψ t), (1 + x)⁻¹) +
            ∫ x in (0 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x) := by
          rw [intervalIntegral.integral_add ((hcont1.intervalIntegrable_of_Icc hψ_nonneg).add
            (hcont2.intervalIntegrable_of_Icc hψ_nonneg))
            (hcont3.intervalIntegrable_of_Icc hψ_nonneg),
            intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hψ_nonneg)
            (hcont2.intervalIntegrable_of_Icc hψ_nonneg)]
  have hlog_ge : ∀ t ≥ 0, 1 / 2 ≤ ψ t →
      (Real.log (-Real.log (1 - ψ t)) - Real.log (Real.log 2)) / 5 ≤
        Real.log ((1 - ψ t) * Real.exp t) := by
    intro t ht hy12
    have hψ_nonneg : 0 ≤ ψ t := hψ.2.2.1 ▸ hmono.monotone ht
    have hψ_lt1 : ψ t < 1 := (hmem t).2
    have h1_int : ∫ x in (0 : ℝ)..(ψ t), (1 - x)⁻¹ = -Real.log (1 - ψ t) := by
      have hd : ∀ x ∈ uIcc 0 (ψ t), HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - x)⁻¹ x :=
        fun x hx ↦ by
          rw [uIcc_of_le hψ_nonneg] at hx
          have h1x_ne : 1 - x ≠ 0 := by linarith [hx.2, hψ_lt1]
          refine (((hasDerivAt_id' x).const_sub 1).log h1x_ne).neg.congr_deriv ?_
          field_simp
      have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x)⁻¹) volume 0 (ψ t) :=
        ((continuousOn_const.sub continuousOn_id).inv₀
          fun x hx ↦ by dsimp; linarith [hx.2, hψ_lt1]).intervalIntegrable_of_Icc hψ_nonneg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero, Real.log_one]
      ring
    have h2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..(ψ t), (1 + x)⁻¹ :=
      intervalIntegral.integral_nonneg hψ_nonneg fun x hx ↦ inv_nonneg.mpr (by linarith [hx.1])
    have h3_ge : ∫ x in (1 / 2 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x) ≤
        ∫ x in (0 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x) := by
      have hcont3 : ContinuousOn (fun x : ℝ ↦ 2 / ((1 - x ^ 2) * cexL x)) (Icc 0 (ψ t)) :=
        continuousOn_two_div_cexL (by norm_num) hψ_lt1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont3.mono (Icc_subset_Icc_right hy12)).intervalIntegrable_of_Icc
          (μ := volume) (by norm_num))
        ((hcont3.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc
          (μ := volume) hy12)
      have h0_half : 0 ≤ ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 2 / ((1 - x ^ 2) * cexL x) := by
        refine intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ ?_
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hL := cexL_gt_one (by linarith [hx.2]) (by linarith [hx.1])
        positivity
      linarith
    have htail := tail_integral_lower_bound hy12 hψ_lt1
    calc (Real.log (-Real.log (1 - ψ t)) - Real.log (Real.log 2)) / 5
        ≤ ∫ x in (1 / 2 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x) := htail
      _ ≤ ∫ x in (0 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x) := h3_ge
      _ ≤ (∫ x in (0 : ℝ)..(ψ t), (1 - x)⁻¹) + (∫ x in (0 : ℝ)..(ψ t), (1 + x)⁻¹) +
            (∫ x in (0 : ℝ)..(ψ t), 2 / ((1 - x ^ 2) * cexL x)) - (-Real.log (1 - ψ t)) := by
          linarith
      _ = Real.log (1 - ψ t) + t := by rw [← hquad_id t ht]; ring
      _ = Real.log ((1 - ψ t) * Real.exp t) := by
          rw [Real.log_mul (sub_ne_zero.mpr hψ_lt1.ne') (Real.exp_ne_zero t), Real.log_exp]
  have h1ψ_gt : Tendsto (fun t ↦ 1 - ψ t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.Eventually.of_forall fun t ↦ sub_pos.mpr (hmem t).2⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hψ.2.2.2.1
  have hlog_neg_top : Tendsto (fun t ↦ -Real.log (1 - ψ t)) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1ψ_gt)
  have hloglog_top : Tendsto (fun t ↦
      (Real.log (-Real.log (1 - ψ t)) - Real.log (Real.log 2)) / 5) atTop atTop :=
    ((Real.tendsto_log_atTop.comp hlog_neg_top).atTop_add tendsto_const_nhds).atTop_div_const
      (by norm_num)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hψ.2.2.2.1 (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (hloglog_top (Ioi_mem_atTop (Real.log (κ + C) + 1)))
  let T : ℝ := max (max T₁ T₂) 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hT12 : 1 / 2 ≤ ψ T := (hT₁ T (le_trans (le_max_left T₁ T₂) (le_max_left _ _))).le
  have hT_big : Real.log (κ + C) + 1 <
      (Real.log (-Real.log (1 - ψ T)) - Real.log (Real.log 2)) / 5 :=
    hT₂ T (le_trans (le_max_right T₁ T₂) (le_max_left _ _))
  have hlog_ub : Real.log ((1 - ψ T) * Real.exp T) ≤ Real.log (κ + C) :=
    Real.log_le_log (mul_pos (sub_pos.mpr (hmem T).2) (Real.exp_pos T)) (hub_exp T hT0)
  linarith [hlog_ge T hT0 hT12]

/-- Existence of a normalized symmetric `C^2` double-well potential `U` whose unique centered
domain wall kink `ψ` admits no positive constants `κ, C > 0` satisfying the exponential prefactor
remainder bounds `|ψ(t) + 1 - κ e^t| ≤ C e^{2t}` and `|ψ(t) - 1 + κ e^{-t}| ≤ C e^{-2t}`. -/
theorem exists_doubleWellPotential_not_domainWallKink_asymptotics :
    ∃ U : ℝ → ℝ, IsDoubleWellPotential U ∧ ∃ ψ : ℝ → ℝ, IsDomainWallKink U ψ ∧
      ¬ ∃ κ > 0, ∃ C > 0, ∀ t : ℝ,
        |ψ t + 1 - κ * Real.exp t| ≤ C * Real.exp (2 * t) ∧
          |ψ t - 1 + κ * Real.exp (-t)| ≤ C * Real.exp (-2 * t) := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_domainWallKink isDoubleWellPotential_c2CounterexamplePotential
  exact ⟨c2CounterexamplePotential, isDoubleWellPotential_c2CounterexamplePotential,
    ψ, hψ, not_c2CounterexampleKink_asymptotics hψ⟩

end Papers.arxiv_2211_12274

end
