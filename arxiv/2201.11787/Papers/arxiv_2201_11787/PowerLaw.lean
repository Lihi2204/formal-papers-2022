module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Hyman, Nicolaus Tideman, "A New
   Perspective on Impartial and Unbiased Apportionment", arXiv:2201.11787 (v2),
   https://arxiv.org/abs/2201.11787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11787.SlideRule
public import Papers.arxiv_2201_11787.Unbiased
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Power Law Unbiased Apportionment

Formalizes Section 10 (, Eqs. 12–19) of Ross Hyman and Nicolaus Tideman,
*A New Perspective on Impartial and Unbiased Apportionment* (`arXiv:2201.11787v2`).

## Main declarations
* `Papers.arxiv_2201_11787.powerLawRoundingMark`: Power-law unbiased rounding mark
  $r_\beta(f) = \left(\frac{(f+1)^{\beta+1} - f^{\beta+1}}{\beta + 1}\right)^{1/\beta}$
  (Eq. 12).
* `Papers.arxiv_2201_11787.isUnbiasedRoundingMark_powerLaw`,
  `Papers.arxiv_2201_11787.unbiasedRoundingMark_powerLaw_eq`: Unbiasedness and $D$-independence
  of power-law rounding marks.
* `Papers.arxiv_2201_11787.scaleInvariant_density_eq_powerLaw`: Scale-invariant positive
  continuous densities on $(0, \infty)$ are power laws $p(v) = p(1) v^{\beta - 1}$.
* `Papers.arxiv_2201_11787.powerLawRoundingMark_tendsto_adams`,
  `Papers.arxiv_2201_11787.powerLawRoundingMark_neg_two`, `Papers.arxiv_2201_11787.logRule`,
  `Papers.arxiv_2201_11787.powerLaw0Rule`, `Papers.arxiv_2201_11787.powerLawRoundingMark_one`,
  `Papers.arxiv_2201_11787.powerLawRoundingMark_two`,
  `Papers.arxiv_2201_11787.powerLawRoundingMark_tendsto_jefferson`: Special values and limits
  (Eqs. 13–19).
* `Papers.arxiv_2201_11787.powerLawExtendedMark_strictMono`: Strict monotonicity of $r_\beta(f)$
  in $\beta$ for $f \ge 1$.
* `Papers.arxiv_2201_11787.deanRule_not_powerLaw`: Dean's rounding rule does not arise from any
  power law distribution.

## Source correspondence
* `main.tex`, Section 10, Eqs. (12)–(19),
  lines 241–285.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_11787

open Filter MeasureTheory intervalIntegral
open scoped Topology
/-! ### Section 10: Power Law Distributions (Eqs. 12–19) -/

/-- The unbiased rounding mark for a power-law population density $p_\beta(v) \propto v^{\beta-1}$
with cumulative distribution $I(v) \propto v^\beta$ (Eq. 12):
$$r_\beta(f) = \left(\frac{(f+1)^{\beta+1} - f^{\beta+1}}{\beta + 1}\right)^{1/\beta}.$$ -/
noncomputable def powerLawRoundingMark (β : ℝ) (f : ℕ) : ℝ :=
  ((((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1)) ^ β⁻¹

lemma powerLawRoundingMark_def (β : ℝ) (f : ℕ) :
    powerLawRoundingMark β f =
      ((((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1)) ^ β⁻¹ := by rfl

/-- Logarithmic rounding rule $r_{-1}(f) = (\log(f+1) - \log f)^{-1}$, corresponding to the
$\beta = -1$ power-law density $p_{-1}(v) \propto v^{-2}$ (Eq. 15). -/
noncomputable def logRule (f : ℕ) : ℝ :=
  (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ))⁻¹

lemma logRule_def (f : ℕ) :
    logRule f = (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ))⁻¹ := by rfl

/-- Scale-free ($\beta = 0$) rounding rule $r_0(f) = \frac{(f+1)^{f+1}}{e f^f}$, corresponding
to $p_0(v) \propto v^{-1}$ and $I(v) \propto \log v$ (Eq. 16). -/
noncomputable def powerLaw0Rule (f : ℕ) : ℝ :=
  ((f : ℝ) + 1) ^ (f + 1) / (Real.exp 1 * (f : ℝ) ^ f)

lemma powerLaw0Rule_def (f : ℕ) :
    powerLaw0Rule f = ((f : ℝ) + 1) ^ (f + 1) / (Real.exp 1 * (f : ℝ) ^ f) := by rfl

private lemma continuousOn_rpow_const_of_pos {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) (p : ℝ) :
    ContinuousOn (fun x : ℝ ↦ x ^ p) s := fun x hx ↦
  (Real.continuousAt_rpow_const x p (Or.inl (hs x hx).ne')).continuousWithinAt

private lemma hasDerivAt_const_rpow_add_one {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ (t + 1)) (a ^ (x + 1) * Real.log a) x := by
  have hd_lin : HasDerivAt (fun t : ℝ ↦ Real.log a * (t + 1)) (Real.log a * 1) x :=
    ((hasDerivAt_id x).add_const (1 : ℝ)).const_mul (Real.log a)
  have hd_exp : HasDerivAt Real.exp (Real.exp (Real.log a * (x + 1))) (Real.log a * (x + 1)) :=
    Real.hasDerivAt_exp _
  refine ((hd_exp.comp x hd_lin).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)
  · rw [← Real.rpow_def_of_pos ha, mul_one]
  · dsimp only [Function.comp_def]; rw [Real.rpow_def_of_pos ha]

private lemma hasDerivAt_rpow_comp {g : ℝ → ℝ} {g' x p : ℝ} (hg_pos : 0 < g x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ (g t) ^ p) (p * (g x) ^ (p - 1) * g') x :=
  (Real.hasDerivAt_rpow_const (x := g x) (p := p) (Or.inl hg_pos.ne')).comp x hg

/-- By the mean value theorem applied to $x \mapsto x^{\beta+1}$ on $[f, f+1]$, for every
$f \ge 1$ and $\beta \notin \{-1, 0\}$ there exists $c \in (f, f+1)$ with
$\frac{(f+1)^{\beta+1} - f^{\beta+1}}{\beta + 1} = c^\beta$, and consequently
$r_\beta(f) \in (f, f+1)$. -/
theorem powerLawRoundingMark_mem_Ioo {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ -1)
    {f : ℕ} (hf : 0 < f) :
    powerLawRoundingMark β f ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hlt : (f : ℝ) < (f : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (β + 1)) (Set.Icc (f : ℝ) ((f : ℝ) + 1)) :=
    continuousOn_rpow_const_of_pos (fun _ hx ↦ lt_of_lt_of_le hf_pos (Set.mem_Icc.mp hx).1) (β + 1)
  have hderiv : ∀ x ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1),
      HasDerivAt (fun x : ℝ ↦ x ^ (β + 1)) ((β + 1) * x ^ β) x := by
    intro x hx
    have hx_ne : x ≠ 0 := (lt_trans hf_pos (Set.mem_Ioo.mp hx).1).ne'
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx_ne)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (β + 1))
    (fun x ↦ (β + 1) * x ^ β) hlt hcont hderiv
  have hβ1_ne : β + 1 ≠ 0 := by intro h; exact hβ1 (by linarith)
  have hquot : (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) = c ^ β := by
    have hc' : (β + 1) * c ^ β =
        (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (((f : ℝ) + 1) - (f : ℝ)) := hc_eq
    simp only [add_sub_cancel_left, div_one] at hc'
    rw [← hc', mul_div_cancel_left₀ _ hβ1_ne]
  have hc_pos : 0 < c := lt_trans hf_pos hc_mem.1
  rw [powerLawRoundingMark_def, hquot, ← Real.rpow_mul hc_pos.le, mul_inv_cancel₀ hβ0,
    Real.rpow_one]
  exact hc_mem

/-- For $-1 < \beta$ with $\beta \ne 0$ and $f = 0$, $r_\beta(0) = (\beta + 1)^{-1/\beta} \in
(0, 1)$. -/
theorem powerLawRoundingMark_zero_mem_Ioo {β : ℝ} (hβ1 : -1 < β) (hβ0 : β ≠ 0) :
    powerLawRoundingMark β 0 ∈ Set.Ioo 0 1 := by
  have hβ1_pos : 0 < β + 1 := by linarith
  have h0 : (0 : ℝ) ^ (β + 1) = 0 := Real.zero_rpow hβ1_pos.ne'
  rw [powerLawRoundingMark_def]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, h0, sub_zero, one_div]
  have hpos : 0 < (β + 1)⁻¹ ^ β⁻¹ := Real.rpow_pos_of_pos (inv_pos.mpr hβ1_pos) _
  refine ⟨hpos, ?_⟩
  rcases lt_or_gt_of_ne hβ0 with hneg | hposβ
  · have hlt1 : 1 < (β + 1)⁻¹ := (one_lt_inv₀ hβ1_pos).mpr (by linarith)
    exact Real.rpow_lt_one_of_one_lt_of_neg hlt1 (inv_lt_zero.mpr hneg)
  · have hlt1 : (β + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact Real.rpow_lt_one (inv_nonneg.mpr hβ1_pos.le) hlt1 (inv_pos.mpr hposβ)

/-- For $\beta > 0$, `powerLawRoundingMark β` is a strict (hence valid) rounding-mark rule. -/
theorem powerLawRoundingMark_isStrictRoundingRule {β : ℝ} (hβ : 0 < β) :
    IsStrictRoundingRule (powerLawRoundingMark β) := by
  rw [isStrictRoundingRule_iff]
  intro f
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simpa using powerLawRoundingMark_zero_mem_Ioo (by linarith) hβ.ne'
  · exact powerLawRoundingMark_mem_Ioo hβ.ne' (by linarith) hf

/-- First equality of Eq. (12): for any $D > 0$ and $\beta \notin \{-1, 0\}$ (with $f \ge 1$ or
$\beta > -1$),
$$\frac{1}{D} \left(\frac{1}{D} \int_{fD}^{(f+1)D} v^\beta\,dv\right)^{1/\beta} = r_\beta(f).$$ -/
theorem powerLawRoundingMark_eq_integral {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ -1)
    {f : ℕ} (hfβ : 0 < f ∨ -1 < β) {D : ℝ} (hD : 0 < D) :
    (1 / D) * ((1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), v ^ β) ^ β⁻¹ =
      powerLawRoundingMark β f := by
  have hint_cond : -1 < β ∨ β ≠ -1 ∧ (0 : ℝ) ∉ Set.uIcc ((f : ℝ) * D) (((f : ℝ) + 1) * D) := by
    rcases hfβ with hf | hgt
    · refine Or.inr ⟨hβ1, ?_⟩
      rw [Set.uIcc_of_le (by nlinarith), Set.mem_Icc]
      push Not
      intro h0
      linarith [mul_pos (Nat.cast_pos.mpr hf) hD]
    · exact Or.inl hgt
  rw [integral_rpow hint_cond]
  have hf_nonneg : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hf1_nonneg : (0 : ℝ) ≤ (f : ℝ) + 1 := by linarith
  rw [Real.mul_rpow hf1_nonneg hD.le, Real.mul_rpow hf_nonneg hD.le]
  have hβ1_ne : β + 1 ≠ 0 := by intro h; exact hβ1 (by linarith)
  have hfac :
      (1 / D) * ((((f : ℝ) + 1) ^ (β + 1) * D ^ (β + 1) - (f : ℝ) ^ (β + 1) * D ^ (β + 1)) /
        (β + 1)) =
      ((((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1)) * D ^ β := by
    rw [Real.rpow_add hD, Real.rpow_one]
    field_simp [hD.ne', hβ1_ne]
  have hbase_nonneg : 0 ≤ (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · rcases hfβ with hf0 | hgt
      · exact absurd hf0 (Nat.lt_irrefl 0)
      · have hpos : 0 < β + 1 := by linarith
        simp [Real.zero_rpow hpos.ne', inv_nonneg.mpr hpos.le]
    · have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
      have hlt : (f : ℝ) < (f : ℝ) + 1 := by linarith
      rcases lt_or_gt_of_ne hβ1_ne with hneg | hpos
      · have hle : ((f : ℝ) + 1) ^ (β + 1) ≤ (f : ℝ) ^ (β + 1) :=
          Real.rpow_le_rpow_of_nonpos hf_pos hlt.le hneg.le
        rw [← neg_div_neg_eq]
        exact div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr hle)) (neg_nonneg.mpr hneg.le)
      · have hle : (f : ℝ) ^ (β + 1) ≤ ((f : ℝ) + 1) ^ (β + 1) :=
          Real.rpow_le_rpow hf_pos.le hlt.le hpos.le
        exact div_nonneg (sub_nonneg.mpr hle) hpos.le
  rw [hfac, Real.mul_rpow hbase_nonneg (Real.rpow_nonneg hD.le _),
    ← Real.rpow_mul hD.le, mul_inv_cancel₀ hβ0, Real.rpow_one, powerLawRoundingMark_def]
  field_simp [hD.ne']

/-- Eq. (12) unbiasedness for $I(v) = v^\beta$: `powerLawRoundingMark β f` satisfies
`IsUnbiasedRoundingMark (fun v ↦ v ^ β) f D` for every $D > 0$. -/
theorem isUnbiasedRoundingMark_powerLaw {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ -1)
    {f : ℕ} (hfβ : 0 < f ∨ -1 < β) {D : ℝ} (hD : 0 < D) :
    IsUnbiasedRoundingMark (fun v ↦ v ^ β) f D (powerLawRoundingMark β f) := by
  rw [isUnbiasedRoundingMark_iff]
  have h1 := powerLawRoundingMark_eq_integral hβ0 hβ1 hfβ hD
  have havg_nonneg : 0 ≤ (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), v ^ β := by
    refine mul_nonneg (by positivity) (integral_nonneg (by nlinarith) ?_)
    intro v hv
    exact Real.rpow_nonneg (le_trans (by positivity) hv.1) _
  have hpow := congrArg (fun x : ℝ ↦ (D * x) ^ β) h1
  have hDmul : D * ((1 / D) * ((1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), v ^ β) ^ β⁻¹) =
      ((1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), v ^ β) ^ β⁻¹ := by
    field_simp [hD.ne']
  rw [hDmul, ← Real.rpow_mul havg_nonneg, inv_mul_cancel₀ hβ0, Real.rpow_one] at hpow
  calc
    (powerLawRoundingMark β f * D) ^ β = (D * powerLawRoundingMark β f) ^ β := by ring_nf
    _ = (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), v ^ β := hpow.symm

/-- For $\beta > 0$, the unbiased rounding mark for $I(v) = v^\beta$ equals
`powerLawRoundingMark β f` for every $D > 0$, hence is independent of $D$ (a homogeneous
divisor method). -/
theorem unbiasedRoundingMark_powerLaw_eq {β : ℝ} (hβ : 0 < β) (f : ℕ) {D : ℝ} (hD : 0 < D) :
    unbiasedRoundingMark (fun v ↦ v ^ β) f D = powerLawRoundingMark β f := by
  have hcont : ContinuousOn (fun v : ℝ ↦ v ^ β) (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) :=
    (Real.continuous_rpow_const hβ.le).continuousOn
  have hmono : StrictMonoOn (fun v : ℝ ↦ v ^ β) (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) :=
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hβ).mono (fun v hv ↦ le_trans (by positivity) hv.1)
  have hstrict := (isStrictRoundingRule_iff _).mp (powerLawRoundingMark_isStrictRoundingRule hβ) f
  exact unbiasedRoundingMark_eq_of_isUnbiased hD hcont hmono hstrict
    (isUnbiasedRoundingMark_powerLaw hβ.ne' (by linarith) (Or.inr (by linarith)) hD)

/-- For $\beta < 0$ with $\beta \ne -1$ and $f \ge 1$, the increasing cumulative distribution
$I(v) = -v^\beta$ on $(0, \infty)$ has unbiased rounding mark `powerLawRoundingMark β f`,
independent of $D > 0$. -/
theorem unbiasedRoundingMark_neg_powerLaw_eq {β : ℝ} (hβ : β < 0) (hβ1 : β ≠ -1)
    {f : ℕ} (hf : 0 < f) {D : ℝ} (hD : 0 < D) :
    unbiasedRoundingMark (fun v ↦ -(v ^ β)) f D = powerLawRoundingMark β f := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hsub : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ioi 0 := fun v hv ↦
    lt_of_lt_of_le (mul_pos hf_pos hD) hv.1
  have hcont : ContinuousOn (fun v : ℝ ↦ -(v ^ β))
      (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) :=
    (continuousOn_rpow_const_of_pos hsub β).neg
  have hmono : StrictMonoOn (fun v : ℝ ↦ -(v ^ β))
      (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) := by
    intro x hx y hy hxy
    simp only [neg_lt_neg_iff]
    exact Real.rpow_lt_rpow_of_neg (hsub hx) hxy hβ
  have hunb : IsUnbiasedRoundingMark (fun v ↦ -(v ^ β)) f D (powerLawRoundingMark β f) := by
    have h0 := isUnbiasedRoundingMark_powerLaw hβ.ne hβ1 (Or.inl hf) hD
    rw [isUnbiasedRoundingMark_iff] at h0 ⊢
    rw [intervalIntegral.integral_neg, mul_neg, ← h0]
  exact unbiasedRoundingMark_eq_of_isUnbiased hD hcont hmono
    (powerLawRoundingMark_mem_Ioo hβ.ne hβ1 hf) hunb

/-- **Characterization of power-law densities (Section 10, lines 267–268)**:
Any continuous positive density $p : (0, \infty) \to (0, \infty)$ that has the same shape on
every interval under rescaling ($p(c \cdot v) / p(c) = p(v) / p(1)$ for all $c, v > 0$) is a
power law $p(v) = p(1) \cdot v^{\beta - 1}$ for some $\beta \in \mathbb{R}$. -/
theorem scaleInvariant_density_eq_powerLaw {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ioi 0))
    (hp_pos : ∀ v ∈ Set.Ioi 0, 0 < p v)
    (hp_scale : ∀ c > 0, ∀ v > 0, p (c * v) * p 1 = p c * p v) :
    ∃ β : ℝ, ∀ v > 0, p v = p 1 * v ^ (β - 1) := by
  have hp1 : 0 < p 1 := hp_pos 1 zero_lt_one
  let g : ℝ → ℝ := fun t ↦ Real.log (p (Real.exp t) / p 1)
  have hg_cont : Continuous g := by
    have hquot : Continuous (fun t : ℝ ↦ p (Real.exp t) / p 1) :=
      (hp_cont.comp_continuous Real.continuous_exp (fun t ↦ Real.exp_pos t)).div_const (p 1)
    exact hquot.log fun t ↦ div_ne_zero (hp_pos _ (Real.exp_pos t)).ne' hp1.ne'
  have hg_add : ∀ s t : ℝ, g (s + t) = g s + g t := by
    intro s t
    dsimp [g]
    have h1 : p (Real.exp (s + t)) / p 1 = (p (Real.exp s) / p 1) * (p (Real.exp t) / p 1) := by
      rw [Real.exp_add]
      have hs := hp_scale (Real.exp s) (Real.exp_pos s) (Real.exp t) (Real.exp_pos t)
      field_simp [hp1.ne']
      linarith
    rw [h1, Real.log_mul (div_pos (hp_pos _ (Real.exp_pos s)) hp1).ne'
      (div_pos (hp_pos _ (Real.exp_pos t)) hp1).ne']
  have hg_lin : ∀ t : ℝ, g t = g 1 * t := by
    let φ : ℝ →+ ℝ := AddMonoidHom.mk' g hg_add
    let L : ℝ →L[ℝ] ℝ := φ.toRealLinearMap hg_cont
    intro t
    have h1 : L t = t • L 1 := by simpa using map_smul L t (1 : ℝ)
    have hL : ∀ x : ℝ, L x = g x := fun x ↦ AddMonoidHom.coe_toRealLinearMap φ hg_cont ▸ rfl
    rw [hL t, hL 1, smul_eq_mul, mul_comm] at h1
    exact h1
  refine ⟨g 1 + 1, fun v hv ↦ ?_⟩
  have hgt := hg_lin (Real.log v)
  dsimp [g] at hgt
  rw [Real.exp_log hv] at hgt
  have hexp := congrArg Real.exp hgt
  rw [Real.exp_log (div_pos (hp_pos v hv) hp1)] at hexp
  have hrpow : v ^ (g 1 + 1 - 1) = Real.exp (Real.log (p (Real.exp 1) / p 1) * Real.log v) := by
    rw [add_sub_cancel_right, Real.rpow_def_of_pos hv, mul_comm]
  rw [← hrpow] at hexp
  rw [(div_eq_iff hp1.ne').mp hexp, mul_comm]

/-- Eq. (13): As $\beta \to -\infty$, $r_\beta(f) \to f = r_{-\infty}(f)$ (Adams' rule) for
every $f \ge 1$. -/
theorem powerLawRoundingMark_tendsto_adams {f : ℕ} (hf : 0 < f) :
    Tendsto (fun β ↦ powerLawRoundingMark β f) atBot (𝓝 (adamsRule f)) := by
  rw [adamsRule_def]
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hratio_lt : (f : ℝ) / ((f : ℝ) + 1) < 1 := (div_lt_one hf1_pos).mpr (by linarith)
  have hratio_gt : -1 < (f : ℝ) / ((f : ℝ) + 1) := by
    have : 0 ≤ (f : ℝ) / ((f : ℝ) + 1) := by positivity
    linarith
  have hratio_nonneg : 0 ≤ (f : ℝ) / ((f : ℝ) + 1) := by positivity
  have hγ_top : Tendsto (fun β : ℝ ↦ -(β + 1)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)
  have hγ1_top : Tendsto (fun β : ℝ ↦ -(β + 1) + 1) atBot atTop :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp hγ_top
  have hexp1 : Tendsto (fun β : ℝ ↦ (-(β + 1)) / (-(β + 1) + 1)) atBot (𝓝 1) := by
    have hinv : Tendsto (fun γ : ℝ ↦ 1 - 1 / (γ + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id))
    have hcomp := hinv.comp hγ_top
    rw [sub_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_lt_atBot (-2)] with β hβ
    simp only [Function.comp_def]
    have hne : -(β + 1) + 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hfac1 : Tendsto (fun β : ℝ ↦ (f : ℝ) ^ ((-(β + 1)) / (-(β + 1) + 1))) atBot
      (𝓝 ((f : ℝ) ^ (1 : ℝ))) :=
    tendsto_const_nhds.rpow hexp1 (Or.inl hf_pos.ne')
  rw [Real.rpow_one] at hfac1
  have hlog_div : Tendsto (fun γ : ℝ ↦ Real.log γ / (γ + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun γ : ℝ ↦ Real.log γ / γ) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun γ ↦ by simp
    have h2 : Tendsto (fun γ : ℝ ↦ γ / (γ + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun γ : ℝ ↦ 1 - 1 / (γ + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id))
      rw [sub_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with γ hγ
      field_simp [show γ + 1 ≠ 0 by linarith]
      ring
    have hmul := h1.mul h2
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    field_simp [hγ.ne', show γ + 1 ≠ 0 by linarith]
  have hfac2 : Tendsto (fun β : ℝ ↦ (-(β + 1)) ^ (1 / (-(β + 1) + 1))) atBot (𝓝 1) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp (hlog_div.comp hγ_top)
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_lt_atBot (-2)] with β hβ
    have hγpos : 0 < -(β + 1) := by linarith
    simp only [Function.comp_def, Real.rpow_def_of_pos hγpos, mul_one_div]
  have hpow_zero : Tendsto (fun β : ℝ ↦ ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1))) atBot (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one ((f : ℝ) / ((f : ℝ) + 1))
      hratio_gt hratio_lt).comp hγ_top
  have hbase3 : Tendsto (fun β : ℝ ↦ 1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1))) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  have hexp3 : Tendsto (fun β : ℝ ↦ -1 / (-(β + 1) + 1)) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop hγ1_top
  have hfac3 : Tendsto (fun β : ℝ ↦
      (1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1))) ^ (-1 / (-(β + 1) + 1))) atBot
      (𝓝 ((1 : ℝ) ^ (0 : ℝ))) :=
    hbase3.rpow hexp3 (Or.inl one_ne_zero)
  rw [Real.rpow_zero] at hfac3
  have hprod : Tendsto (fun β : ℝ ↦
      (f : ℝ) ^ ((-(β + 1)) / (-(β + 1) + 1)) *
        ((-(β + 1)) ^ (1 / (-(β + 1) + 1)) *
          (1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1))) ^ (-1 / (-(β + 1) + 1))))
      atBot (𝓝 ((f : ℝ) * (1 * 1))) :=
    hfac1.mul (hfac2.mul hfac3)
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_lt_atBot (-2)] with β hβ
  have hγpos : 0 < -(β + 1) := by linarith
  have hβ1_ne : β + 1 ≠ 0 := by linarith
  have hsub_pos : 0 < 1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1)) := by
    have hlt1 : ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1)) < 1 :=
      Real.rpow_lt_one hratio_nonneg hratio_lt hγpos
    linarith
  have hrewrite : (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) =
      (f : ℝ) ^ (-( -(β + 1))) *
        ((-(β + 1))⁻¹ * (1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (-(β + 1)))) := by
    rw [neg_neg, Real.div_rpow hf_pos.le hf1_pos.le, Real.rpow_neg hf_pos.le,
      Real.rpow_neg hf1_pos.le]
    field_simp [hβ1_ne, (Real.rpow_pos_of_pos hf_pos _).ne',
      (Real.rpow_pos_of_pos hf1_pos _).ne']
    ring
  rw [powerLawRoundingMark_def, hrewrite,
    Real.mul_rpow (Real.rpow_nonneg hf_pos.le _) (by positivity),
    Real.mul_rpow (inv_nonneg.mpr hγpos.le) hsub_pos.le,
    ← Real.rpow_mul hf_pos.le, Real.inv_rpow hγpos.le, ← Real.rpow_neg hγpos.le]
  have hβ0 : β ≠ 0 := by linarith
  have he1 : -(-(β + 1)) * β⁻¹ = (-(β + 1)) / (-(β + 1) + 1) := by
    field_simp [hβ0, show -(β + 1) + 1 ≠ 0 by linarith]; ring
  have he2 : -β⁻¹ = 1 / (-(β + 1) + 1) := by
    field_simp [hβ0, show -(β + 1) + 1 ≠ 0 by linarith]; ring
  have he3 : β⁻¹ = -1 / (-(β + 1) + 1) := by
    field_simp [hβ0, show -(β + 1) + 1 ≠ 0 by linarith]; ring
  rw [he1, he2, he3]

/-- Eq. (14): At $\beta = -2$, $r_{-2}(f) = \sqrt{f(f+1)}$ (Huntington–Hill rule). -/
theorem powerLawRoundingMark_neg_two (f : ℕ) :
    powerLawRoundingMark (-2) f = huntingtonHillRule f := by
  rw [powerLawRoundingMark_def, huntingtonHillRule_def]
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp only [Nat.cast_zero, zero_add]
    have harg : ((1 : ℝ) ^ ((-2 : ℝ) + 1) - (0 : ℝ) ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) = -1 := by
      have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hexp, Real.zero_rpow (by norm_num)]
      norm_num
    rw [harg, Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0),
      show (-2 : ℝ)⁻¹ = -(Real.pi / 2) / Real.pi by field_simp]
    have hmul : (-(Real.pi / 2) / Real.pi) * Real.pi = -(Real.pi / 2) :=
      div_mul_cancel₀ _ Real.pi_ne_zero
    rw [hmul, Real.cos_neg, Real.cos_pi_div_two, zero_mul, mul_zero, Real.sqrt_zero]
  · have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
    have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
    have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, Real.rpow_neg_one]
    have hquot : (((f : ℝ) + 1)⁻¹ - (f : ℝ)⁻¹) / (-1 : ℝ) = ((f : ℝ) * ((f : ℝ) + 1))⁻¹ := by
      field_simp [hf_pos.ne', hf1_pos.ne']
      ring
    rw [hquot, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_inv, neg_neg,
      Real.sqrt_eq_rpow]
    norm_num

/-- Eq. (15): As $\beta \to -1$, $r_\beta(f) \to (\log(f+1) - \log f)^{-1} = r_{-1}(f)$
for every $f \ge 1$. -/
theorem powerLawRoundingMark_tendsto_logRule {f : ℕ} (hf : 0 < f) :
    Tendsto (fun β ↦ powerLawRoundingMark β f) (𝓝[≠] (-1)) (𝓝 (logRule f)) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hlog_pos : 0 < Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hf_pos (by linarith))
  have hd : HasDerivAt (fun β : ℝ ↦ ((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1))
      (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ)) (-1) := by
    have hsub := (hasDerivAt_const_rpow_add_one hf1_pos (-1)).sub
      (hasDerivAt_const_rpow_add_one hf_pos (-1))
    simp only [neg_add_cancel, Real.rpow_zero, one_mul] at hsub
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hslope : Tendsto (fun β : ℝ ↦ (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1))
      (𝓝[≠] (-1)) (𝓝 (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ))) := by
    refine hd.congr fun β ↦ ?_
    simp [slope_def_field, sub_neg_eq_add]
  have hinv : Tendsto (fun β : ℝ ↦ β⁻¹) (𝓝[≠] (-1)) (𝓝 ((-1 : ℝ)⁻¹)) :=
    ((continuousAt_inv₀ (by norm_num : (-1 : ℝ) ≠ 0)).tendsto).mono_left nhdsWithin_le_nhds
  have hlim := hslope.rpow hinv (Or.inl hlog_pos.ne')
  rw [inv_neg_one, Real.rpow_neg_one, ← logRule_def] at hlim
  exact hlim

/-- Strict interiority `logRule f ∈ (f, f + 1)` for every `f ≥ 1`. -/
lemma logRule_mem_Ioo {f : ℕ} (hf : 0 < f) :
    logRule f ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hlog_pos : 0 < Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hf_pos (by linarith))
  rw [logRule_def, Set.mem_Ioo]
  have h1 : (f : ℝ) < (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ))⁻¹ := by
    rw [lt_inv_comm₀ hf_pos hlog_pos]
    have hlog_eq : Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) = Real.log (1 + (f : ℝ)⁻¹) := by
      rw [← Real.log_div hf1_pos.ne' hf_pos.ne']; congr 1; field_simp [hf_pos.ne']
    rw [hlog_eq]
    have hpos : 0 < 1 + (f : ℝ)⁻¹ := by linarith [inv_pos.mpr hf_pos]
    have hne1 : 1 + (f : ℝ)⁻¹ ≠ 1 := by linarith [inv_pos.mpr hf_pos]
    have hlt := Real.log_lt_sub_one_of_pos hpos hne1
    linarith
  have h2 : (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ))⁻¹ < (f : ℝ) + 1 := by
    rw [inv_lt_comm₀ hlog_pos hf1_pos]
    have hlog_eq : Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) =
        -Real.log (1 + (-(((f : ℝ) + 1)⁻¹))) := by
      rw [← Real.log_inv, ← Real.log_div hf1_pos.ne' hf_pos.ne']
      congr 1; field_simp [hf_pos.ne', hf1_pos.ne']; ring
    have hneg_lt : Real.log (1 + (-(((f : ℝ) + 1)⁻¹))) < -(((f : ℝ) + 1)⁻¹) := by
      have h := Real.log_lt_sub_one_of_pos (x := 1 - ((f : ℝ) + 1)⁻¹)
        (by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith))
        (by intro heq; linarith [inv_pos.mpr hf1_pos])
      simpa [sub_eq_add_neg] using h
    linarith
  exact ⟨h1, h2⟩

/-- For $\beta = -1$ ($p_{-1}(v) \propto v^{-2}$, increasing CDF $I(v) = -v^{-1}$), `logRule f`
is the unique unbiased rounding mark on $(f, f+1)$ for every $f \ge 1$ and $D > 0$. -/
theorem isUnbiasedRoundingMark_logRule {f : ℕ} (hf : 0 < f) {D : ℝ} (hD : 0 < D) :
    IsUnbiasedRoundingMark (fun v ↦ -(v⁻¹)) f D (logRule f) ∧
      unbiasedRoundingMark (fun v ↦ -(v⁻¹)) f D = logRule f := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hlog_pos : 0 < Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) :=
    sub_pos.mpr (Real.log_lt_log hf_pos (by linarith))
  have hsub : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ioi 0 := fun v hv ↦
    lt_of_lt_of_le (mul_pos hf_pos hD) hv.1
  have hunb : IsUnbiasedRoundingMark (fun v ↦ -(v⁻¹)) f D (logRule f) := by
    rw [isUnbiasedRoundingMark_iff, intervalIntegral.integral_neg]
    have hint : ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), v⁻¹ =
        Real.log ((((f : ℝ) + 1) * D) / ((f : ℝ) * D)) :=
      integral_inv_of_pos (mul_pos hf_pos hD) (mul_pos hf1_pos hD)
    rw [hint, mul_div_mul_right _ _ hD.ne', Real.log_div hf1_pos.ne' hf_pos.ne', logRule_def]
    have hr_ne : (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ))⁻¹ ≠ 0 := inv_ne_zero hlog_pos.ne'
    field_simp [hD.ne', hr_ne]
  have hcont : ContinuousOn (fun v : ℝ ↦ -(v⁻¹)) (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) :=
    (continuousOn_inv₀.mono (fun v hv ↦ (hsub hv).ne')).neg
  have hmono : StrictMonoOn (fun v : ℝ ↦ -(v⁻¹)) (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) := by
    intro x hx y hy hxy
    simp only [neg_lt_neg_iff]
    exact inv_strictAnti₀ (hsub hx) hxy
  exact ⟨hunb, unbiasedRoundingMark_eq_of_isUnbiased hD hcont hmono (logRule_mem_Ioo hf) hunb⟩

/-- Eq. (16): As $\beta \to 0$, $r_\beta(f) \to \frac{(f+1)^{f+1}}{e f^f} = r_0(f)$ for every
$f \in \mathbb{N}$ (including $f = 0$, where $r_0(0) = e^{-1}$). -/
theorem powerLawRoundingMark_tendsto_zero (f : ℕ) :
    Tendsto (fun β ↦ powerLawRoundingMark β f) (𝓝[≠] 0) (𝓝 (powerLaw0Rule f)) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · have hd : HasDerivAt (fun β : ℝ ↦ Real.log (β + 1)) (1 : ℝ) 0 := by
      have hlog : HasDerivAt Real.log (1 : ℝ)⁻¹ ((0 : ℝ) + 1) := by
        simpa using Real.hasDerivAt_log one_ne_zero
      have hcomp := hlog.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ))
      simp only [inv_one, mul_one] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hslope : Tendsto (fun β : ℝ ↦ -(Real.log (β + 1) / β)) (𝓝[≠] 0) (𝓝 (-1)) := by
      refine hd.neg.congr fun β ↦ ?_; simp [slope_def_field]
    have hexp := (Real.continuous_exp.tendsto (-1)).comp hslope
    rw [Real.exp_neg, ← one_div] at hexp
    have hval : powerLaw0Rule 0 = 1 / Real.exp 1 := by rw [powerLaw0Rule_def]; simp
    rw [hval]
    refine hexp.congr' ?_
    have hev : ∀ᶠ β : ℝ in 𝓝[≠] 0, -1 < β :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [hev] with β hβ1
    have hβ1_pos : 0 < β + 1 := by linarith
    rw [powerLawRoundingMark_def]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow hβ1_pos.ne', sub_zero,
      Function.comp_def, one_div]
    rw [Real.rpow_def_of_pos (inv_pos.mpr hβ1_pos), Real.log_inv]
    ring_nf
  · have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
    have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
    let g : ℝ → ℝ := fun β ↦ (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1)
    have hg0 : g 0 = 1 := by dsimp [g]; simp
    have hd_num : HasDerivAt (fun β : ℝ ↦ ((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1))
        (((f : ℝ) + 1) * Real.log ((f : ℝ) + 1) - (f : ℝ) * Real.log (f : ℝ)) 0 := by
      have hsub := (hasDerivAt_const_rpow_add_one hf1_pos 0).sub
        (hasDerivAt_const_rpow_add_one hf_pos 0)
      simp only [zero_add, Real.rpow_one] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_g : HasDerivAt g
        (((f : ℝ) + 1) * Real.log ((f : ℝ) + 1) - (f : ℝ) * Real.log (f : ℝ) - 1) 0 := by
      have hden : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).add_const (1 : ℝ)
      have hq := hd_num.div hden (by norm_num : (0 : ℝ) + 1 ≠ 0)
      refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      norm_num
    have hd_log : HasDerivAt (fun β ↦ Real.log (g β))
        (((f : ℝ) + 1) * Real.log ((f : ℝ) + 1) - (f : ℝ) * Real.log (f : ℝ) - 1) 0 := by
      have h := (Real.hasDerivAt_log (by rw [hg0]; exact one_ne_zero)).comp (0 : ℝ) hd_g
      rw [hg0, inv_one, one_mul] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hasDerivAt_iff_tendsto_slope] at hd_log
    have hexp := (Real.continuous_exp.tendsto _).comp hd_log
    have hval : Real.exp (((f : ℝ) + 1) * Real.log ((f : ℝ) + 1) - (f : ℝ) * Real.log (f : ℝ) - 1) =
        powerLaw0Rule f := by
      rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        mul_comm ((f : ℝ) + 1), mul_comm (f : ℝ),
        ← Real.rpow_def_of_pos hf1_pos, ← Real.rpow_def_of_pos hf_pos,
        show ((f : ℝ) + 1) ^ ((f : ℝ) + 1) = ((f : ℝ) + 1) ^ (f + 1) by
          exact_mod_cast Real.rpow_natCast ((f : ℝ) + 1) (f + 1),
        Real.rpow_natCast, powerLaw0Rule_def]
      field_simp [(Real.exp_pos 1).ne', (pow_pos hf_pos f).ne']
    rw [hval] at hexp
    refine hexp.congr' ?_
    have hev : ∀ᶠ β : ℝ in 𝓝[≠] 0, 0 < g β :=
      eventually_nhdsWithin_of_eventually_nhds
        (hd_g.continuousAt.tendsto.eventually (Ioi_mem_nhds (by rw [hg0]; norm_num)))
    filter_upwards [hev] with β hg_pos
    simp only [Function.comp_def, slope_def_field, hg0, Real.log_one, sub_zero,
      powerLawRoundingMark_def, g, Real.rpow_def_of_pos hg_pos]
    ring_nf

/-- Strict interiority `powerLaw0Rule f ∈ (f, f + 1)` for every `f ≥ 1`. -/
lemma powerLaw0Rule_mem_Ioo {f : ℕ} (hf : 0 < f) :
    powerLaw0Rule f ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hr_pos : 0 < powerLaw0Rule f := by rw [powerLaw0Rule_def]; positivity
  have hlog_r : Real.log (powerLaw0Rule f) =
      ((f : ℝ) + 1) * Real.log ((f : ℝ) + 1) - (f : ℝ) * Real.log (f : ℝ) - 1 := by
    rw [powerLaw0Rule_def, Real.log_div (pow_pos hf1_pos _).ne'
      (mul_pos (Real.exp_pos 1) (pow_pos hf_pos f)).ne',
      Real.log_mul (Real.exp_pos 1).ne' (pow_pos hf_pos f).ne',
      Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [Set.mem_Ioo]
  have hlog_lt : Real.log (f : ℝ) < Real.log (powerLaw0Rule f) := by
    rw [hlog_r]
    have h1 : 1 < ((f : ℝ) + 1) * (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ)) := by
      have hlog_eq : Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) =
          -Real.log (1 + (-(((f : ℝ) + 1)⁻¹))) := by
        rw [← Real.log_inv, ← Real.log_div hf1_pos.ne' hf_pos.ne']
        congr 1; field_simp [hf_pos.ne', hf1_pos.ne']; ring
      have hlt := Real.log_lt_sub_one_of_pos (x := 1 - ((f : ℝ) + 1)⁻¹)
        (by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith))
        (by intro heq; linarith [inv_pos.mpr hf1_pos])
      rw [hlog_eq]
      have hmul := mul_lt_mul_of_pos_left (show ((f : ℝ) + 1)⁻¹ < -Real.log (1 - ((f : ℝ) + 1)⁻¹)
        by linarith) hf1_pos
      rw [mul_inv_cancel₀ hf1_pos.ne'] at hmul
      simpa [sub_eq_add_neg] using hmul
    linarith
  have hlog_gt : Real.log (powerLaw0Rule f) < Real.log ((f : ℝ) + 1) := by
    rw [hlog_r]
    have h1 : (f : ℝ) * (Real.log ((f : ℝ) + 1) - Real.log (f : ℝ)) < 1 := by
      have hlog_eq : Real.log ((f : ℝ) + 1) - Real.log (f : ℝ) = Real.log (1 + (f : ℝ)⁻¹) := by
        rw [← Real.log_div hf1_pos.ne' hf_pos.ne']; congr 1; field_simp [hf_pos.ne']
      rw [hlog_eq]
      have hpos : 0 < 1 + (f : ℝ)⁻¹ := by linarith [inv_pos.mpr hf_pos]
      have hne1 : 1 + (f : ℝ)⁻¹ ≠ 1 := by linarith [inv_pos.mpr hf_pos]
      have hlt := Real.log_lt_sub_one_of_pos hpos hne1
      have hmul := mul_lt_mul_of_pos_left (show Real.log (1 + (f : ℝ)⁻¹) < (f : ℝ)⁻¹ by linarith)
        hf_pos
      rwa [mul_inv_cancel₀ hf_pos.ne'] at hmul
    linarith
  exact ⟨(Real.log_lt_log_iff hf_pos hr_pos).mp hlog_lt,
    (Real.log_lt_log_iff hr_pos hf1_pos).mp hlog_gt⟩

/-- For $\beta = 0$ ($p_0(v) \propto v^{-1}$, $I(v) = \log v$), `powerLaw0Rule f` is the unique
unbiased rounding mark on $(f, f+1)$ for every $f \ge 1$ and $D > 0$. -/
theorem isUnbiasedRoundingMark_powerLaw0Rule {f : ℕ} (hf : 0 < f) {D : ℝ} (hD : 0 < D) :
    IsUnbiasedRoundingMark Real.log f D (powerLaw0Rule f) ∧
      unbiasedRoundingMark Real.log f D = powerLaw0Rule f := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hr_pos : 0 < powerLaw0Rule f := by rw [powerLaw0Rule_def]; positivity
  have hlog_r : Real.log (powerLaw0Rule f) =
      ((f : ℝ) + 1) * Real.log ((f : ℝ) + 1) - (f : ℝ) * Real.log (f : ℝ) - 1 := by
    rw [powerLaw0Rule_def, Real.log_div (pow_pos hf1_pos _).ne'
      (mul_pos (Real.exp_pos 1) (pow_pos hf_pos f)).ne',
      Real.log_mul (Real.exp_pos 1).ne' (pow_pos hf_pos f).ne',
      Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hsub : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ioi 0 := fun v hv ↦
    lt_of_lt_of_le (mul_pos hf_pos hD) hv.1
  have hunb : IsUnbiasedRoundingMark Real.log f D (powerLaw0Rule f) := by
    rw [isUnbiasedRoundingMark_iff, integral_log]
    rw [Real.log_mul hr_pos.ne' hD.ne', Real.log_mul hf1_pos.ne' hD.ne',
      Real.log_mul hf_pos.ne' hD.ne', hlog_r]
    field_simp [hD.ne']
    ring
  have hcont : ContinuousOn Real.log (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) :=
    Real.continuousOn_log.mono (fun v hv ↦ (hsub hv).ne')
  have hmono : StrictMonoOn Real.log (Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D)) :=
    fun x hx y hy hxy ↦ Real.log_lt_log (hsub hx) hxy
  exact ⟨hunb, unbiasedRoundingMark_eq_of_isUnbiased hD hcont hmono (powerLaw0Rule_mem_Ioo hf) hunb⟩

/-- Eq. (17): At $\beta = 1$ (uniform density), $r_1(f) = f + \frac{1}{2}$ (Webster's rule). -/
theorem powerLawRoundingMark_one (f : ℕ) :
    powerLawRoundingMark 1 f = websterRule f := by
  rw [powerLawRoundingMark_def, websterRule_def]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2, inv_one, Real.rpow_one, Real.rpow_two, Real.rpow_two]
  ring

/-- Eq. (18): At $\beta = 2$ (linear density $p_2(v) \propto v$),
$r_2(f) = \sqrt{f(f+1) + \frac{1}{3}}$. -/
theorem powerLawRoundingMark_two (f : ℕ) :
    powerLawRoundingMark 2 f = Real.sqrt ((f : ℝ) * (f + 1) + 1 / 3) := by
  rw [powerLawRoundingMark_def]
  have h3 : (2 : ℝ) + 1 = 3 := by norm_num
  have hp3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ (3 : ℕ) := fun x ↦ by norm_cast
  rw [h3, hp3, hp3]
  have harg : (((f : ℝ) + 1) ^ (3 : ℕ) - (f : ℝ) ^ (3 : ℕ)) / 3 =
      (f : ℝ) * (f + 1) + 1 / 3 := by ring
  rw [harg, Real.sqrt_eq_rpow]
  norm_num

/-- Eq. (19): As $\beta \to +\infty$, $r_\beta(f) \to f + 1 = r_\infty(f)$ (Jefferson's rule)
for every $f \in \mathbb{N}$. -/
theorem powerLawRoundingMark_tendsto_jefferson (f : ℕ) :
    Tendsto (fun β ↦ powerLawRoundingMark β f) atTop (𝓝 (jeffersonRule f)) := by
  rw [jeffersonRule_def]
  have hf_nonneg : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have hratio_lt : (f : ℝ) / ((f : ℝ) + 1) < 1 := (div_lt_one hf1_pos).mpr (by linarith)
  have hratio_gt : -1 < (f : ℝ) / ((f : ℝ) + 1) := by
    have : 0 ≤ (f : ℝ) / ((f : ℝ) + 1) := by positivity
    linarith
  have hratio_nonneg : 0 ≤ (f : ℝ) / ((f : ℝ) + 1) := by positivity
  have hexp1 : Tendsto (fun β : ℝ ↦ (β + 1) / β) atTop (𝓝 1) := by
    have hinv : Tendsto (fun β : ℝ ↦ 1 + 1 / β) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    field_simp [hβ.ne']
  have hfac1 : Tendsto (fun β : ℝ ↦ ((f : ℝ) + 1) ^ ((β + 1) / β)) atTop
      (𝓝 (((f : ℝ) + 1) ^ (1 : ℝ))) :=
    tendsto_const_nhds.rpow hexp1 (Or.inl hf1_pos.ne')
  rw [Real.rpow_one] at hfac1
  have hβ1_top : Tendsto (fun β : ℝ ↦ β + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_id
  have hlog_div : Tendsto (fun β : ℝ ↦ -Real.log (β + 1) / β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun u ↦ by simp
    have h2 : Tendsto (fun β : ℝ ↦ -((β + 1) / β)) atTop (𝓝 (-1)) := hexp1.neg
    have hprod := (h1.comp hβ1_top).mul h2
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    simp only [Function.comp_def]
    field_simp [hβ.ne', show β + 1 ≠ 0 by linarith]
  have hfac2 : Tendsto (fun β : ℝ ↦ (β + 1) ^ (-1 / β)) atTop (𝓝 1) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog_div
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    have hβ1_pos : 0 < β + 1 := by linarith
    simp only [Function.comp_def, Real.rpow_def_of_pos hβ1_pos]
    ring_nf
  have hpow_zero : Tendsto (fun β : ℝ ↦ ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1)) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one ((f : ℝ) / ((f : ℝ) + 1))
      hratio_gt hratio_lt).comp hβ1_top
  have hbase3 : Tendsto (fun β : ℝ ↦ 1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  have hexp3 : Tendsto (fun β : ℝ ↦ 1 / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hfac3 : Tendsto (fun β : ℝ ↦ (1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1)) ^ (1 / β))
      atTop (𝓝 ((1 : ℝ) ^ (0 : ℝ))) :=
    hbase3.rpow hexp3 (Or.inl one_ne_zero)
  rw [Real.rpow_zero] at hfac3
  have hprod : Tendsto (fun β : ℝ ↦
      ((f : ℝ) + 1) ^ ((β + 1) / β) *
        ((β + 1) ^ (-1 / β) * (1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1)) ^ (1 / β)))
      atTop (𝓝 (((f : ℝ) + 1) * (1 * 1))) :=
    hfac1.mul (hfac2.mul hfac3)
  rw [mul_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have hβ1_pos : 0 < β + 1 := by linarith
  have hsub_pos : 0 < 1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1) := by
    have hlt1 : ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1) < 1 :=
      Real.rpow_lt_one hratio_nonneg hratio_lt hβ1_pos
    linarith
  have hrewrite : (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) =
      ((f : ℝ) + 1) ^ (β + 1) * ((β + 1)⁻¹ * (1 - ((f : ℝ) / ((f : ℝ) + 1)) ^ (β + 1))) := by
    rw [Real.div_rpow hf_nonneg hf1_pos.le]
    field_simp [hβ1_pos.ne', (Real.rpow_pos_of_pos hf1_pos _).ne']
  rw [powerLawRoundingMark_def, hrewrite,
    Real.mul_rpow (Real.rpow_nonneg hf1_pos.le _) (by positivity),
    Real.mul_rpow (inv_nonneg.mpr hβ1_pos.le) hsub_pos.le,
    ← Real.rpow_mul hf1_pos.le, Real.inv_rpow hβ1_pos.le, ← Real.rpow_neg hβ1_pos.le]
  have he1 : (β + 1) * β⁻¹ = (β + 1) / β := (div_eq_mul_inv _ _).symm
  have he2 : -β⁻¹ = -1 / β := by ring
  have he3 : β⁻¹ = 1 / β := (one_div _).symm
  rw [he1, he2, he3]

/-! ### Monotonicity in $\beta$ and Non-Derivability of Dean's Rule (Line 279) -/

private lemma kl_integrand_nonneg {u : ℝ} (hu : 0 < u) :
    u - 1 ≤ u * Real.log u := by
  have hlog : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hu.le
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one, mul_neg] at hmul
  linarith

private lemma kl_integrand_pos {u : ℝ} (hu : 0 < u) (hne : u ≠ 1) :
    u - 1 < u * Real.log u := by
  have hlog : Real.log u⁻¹ < u⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hu) (inv_ne_one.mpr hne)
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hu
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one, mul_neg] at hmul
  linarith

private lemma powerLaw_kl_gap {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : β ≠ -1) {f : ℕ} (hf : 0 < f) :
    let a : ℝ := (f : ℝ)
    let b : ℝ := (f : ℝ) + 1
    let Z : ℝ := (b ^ (β + 1) - a ^ (β + 1)) / (β + 1)
    let Z' : ℝ := ((β + 1) * (b ^ (β + 1) * Real.log b - a ^ (β + 1) * Real.log a) -
      (b ^ (β + 1) - a ^ (β + 1))) / (β + 1) ^ 2
    0 < β * Z' - Z * Real.log Z := by
  intro a b Z Z'
  have ha_pos : 0 < a := Nat.cast_pos.mpr hf
  have hb_pos : 0 < b := by dsimp [b, a]; linarith
  have hab : a < b := by dsimp [b, a]; linarith
  have hβ1_ne : β + 1 ≠ 0 := by intro h; exact hβ1 (by linarith)
  have hZ_eq : Z = ∫ x in a..b, x ^ β := by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le, Set.mem_Icc]; push Not; intro h0; linarith
    rw [integral_rpow (Or.inr ⟨hβ1, hnot0⟩)]
  have hZ_pos : 0 < Z := by
    rw [hZ_eq]
    refine integral_pos hab
      (continuousOn_rpow_const_of_pos (fun _ hx ↦ lt_of_lt_of_le ha_pos (Set.mem_Icc.mp hx).1) β)
      (fun _ hx ↦ Real.rpow_nonneg (le_trans ha_pos.le (Set.mem_Ioc.mp hx).1.le) _)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, Real.rpow_pos_of_pos (by linarith) _⟩
  let F : ℝ → ℝ := fun x ↦ x ^ (β + 1) * Real.log x / (β + 1) - x ^ (β + 1) / (β + 1) ^ 2
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (x ^ β * Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (β + 1)) ((β + 1) * x ^ β) x := by
      simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx_pos.ne')
    have hd3 := ((hd1.mul (Real.hasDerivAt_log hx_pos.ne')).div_const (β + 1)).sub
      (hd1.div_const ((β + 1) ^ 2))
    refine hd3.congr_deriv ?_
    have hpow : x ^ (β + 1) * x⁻¹ = x ^ β := by
      rw [Real.rpow_add hx_pos, Real.rpow_one]; field_simp [hx_pos.ne']
    calc
      (((β + 1) * x ^ β * Real.log x + x ^ (β + 1) * x⁻¹) / (β + 1) -
          (β + 1) * x ^ β / (β + 1) ^ 2)
        = (x ^ β * Real.log x + x ^ β / (β + 1)) - x ^ β / (β + 1) := by
          rw [hpow]; field_simp [hβ1_ne]
      _ = x ^ β * Real.log x := by ring
  have hint_xlog : IntervalIntegrable (fun x : ℝ ↦ x ^ β * Real.log x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab.le]
    refine (continuousOn_rpow_const_of_pos
      (fun _ hx ↦ lt_of_lt_of_le ha_pos (Set.mem_Icc.mp hx).1) β).mul ?_
    exact Real.continuousOn_log.mono (fun _ hx ↦ (lt_of_lt_of_le ha_pos (Set.mem_Icc.mp hx).1).ne')
  have hZ'_eq : Z' = ∫ x in a..b, x ^ β * Real.log x := by
    rw [integral_eq_sub_of_hasDerivAt hF_deriv hint_xlog]
    dsimp [Z', F]; field_simp [hβ1_ne]; ring
  let w : ℝ → ℝ := fun x ↦ x ^ β / Z
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    (continuousOn_rpow_const_of_pos
      (fun _ hx ↦ lt_of_lt_of_le ha_pos (Set.mem_Icc.mp hx).1) β).div_const Z
  have hw_pos : ∀ x ∈ Set.Icc a b, 0 < w x := fun x hx ↦
    div_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le ha_pos hx.1) _) hZ_pos
  have hw_int : ∫ x in a..b, w x = 1 := by
    dsimp [w]; rw [intervalIntegral.integral_div, ← hZ_eq, div_self hZ_pos.ne']
  have hw_ne_one : ∃ x ∈ Set.Icc a b, w x ≠ 1 := by
    by_contra hall
    push Not at hall
    have ha1 := hall a ⟨le_rfl, hab.le⟩
    have hb1 := hall b ⟨hab.le, le_rfl⟩
    dsimp [w] at ha1 hb1
    have hpow_eq : a ^ β = b ^ β := by
      have ha' := (div_eq_one_iff_eq hZ_pos.ne').mp ha1
      have hb' := (div_eq_one_iff_eq hZ_pos.ne').mp hb1
      linarith
    rcases lt_or_gt_of_ne hβ0 with hneg | hpos
    · exact (Real.rpow_lt_rpow_of_neg ha_pos hab hneg).ne' hpow_eq
    · exact (Real.rpow_lt_rpow ha_pos.le hab hpos).ne hpow_eq
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hw_ne_one
  have hint_pos : 0 < ∫ x in a..b, w x * Real.log (w x) := by
    have hlt : ∫ x in a..b, (w x - 1) < ∫ x in a..b, w x * Real.log (w x) := by
      refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
        (hw_cont.sub continuousOn_const)
        (hw_cont.mul (Real.continuousOn_log.comp hw_cont (fun x hx ↦ (hw_pos x hx).ne')))
        (fun x hx ↦ kl_integrand_nonneg (hw_pos x (Set.Ioc_subset_Icc_self hx)))
        ⟨x₀, hx₀_mem, kl_integrand_pos (hw_pos x₀ hx₀_mem) hx₀_ne⟩
    have hsub_int : ∫ x in a..b, (w x - 1) = 0 := by
      rw [intervalIntegral.integral_sub (hw_cont.intervalIntegrable_of_Icc hab.le)
        intervalIntegrable_const, hw_int, intervalIntegral.integral_const,
        show b - a = 1 by dsimp [b, a]; ring, smul_eq_mul, one_mul, sub_self]
    linarith
  have hrel : ∫ x in a..b, w x * Real.log (w x) = (β * Z' - Z * Real.log Z) / Z := by
    have hfn : ∀ x ∈ Set.uIcc a b,
        w x * Real.log (w x) = (β / Z) * (x ^ β * Real.log x) - (Real.log Z / Z) * x ^ β := by
      intro x hx
      rw [Set.uIcc_of_le hab.le] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
      dsimp [w]
      rw [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' hZ_pos.ne', Real.log_rpow hx_pos]; ring
    have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ β) volume a b :=
      (continuousOn_rpow_const_of_pos
        (fun _ hx ↦ lt_of_lt_of_le ha_pos (Set.mem_Icc.mp hx).1)
        β).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_congr hfn,
      intervalIntegral.integral_sub (hint_xlog.const_mul (β / Z))
        (hint_rpow.const_mul (Real.log Z / Z)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hZ'_eq, ← hZ_eq]
    field_simp [hZ_pos.ne']
  rw [hrel] at hint_pos
  exact (div_pos_iff_of_pos_right hZ_pos).mp hint_pos

/-- Continuous extension of $r_\beta(f)$ across $\beta = -1$ (`logRule f`) and $\beta = 0$
(`powerLaw0Rule f`). -/
noncomputable def powerLawExtendedMark (β : ℝ) (f : ℕ) : ℝ :=
  if β = -1 then logRule f
  else if β = 0 then powerLaw0Rule f
  else powerLawRoundingMark β f

/-- For every $f \ge 1$, the power-law rounding mark $\beta \mapsto r_\beta(f)$ (extended
continuously across $\beta = -1$ and $\beta = 0$) is strictly increasing on $\mathbb{R}$. -/
theorem powerLawExtendedMark_strictMono {f : ℕ} (hf : 0 < f) :
    StrictMono (fun β ↦ powerLawExtendedMark β f) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hf1_pos : (0 : ℝ) < (f : ℝ) + 1 := by linarith
  have h_pos_all : ∀ β : ℝ, 0 < powerLawExtendedMark β f := by
    intro β; dsimp [powerLawExtendedMark]; split_ifs with h1 h0
    · exact lt_trans hf_pos (logRule_mem_Ioo hf).1
    · exact lt_trans hf_pos (powerLaw0Rule_mem_Ioo hf).1
    · exact lt_trans hf_pos (powerLawRoundingMark_mem_Ioo h0 h1 hf).1
  let Z : ℝ → ℝ := fun β ↦ (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1)
  let Z' : ℝ → ℝ := fun β ↦
    ((β + 1) * (((f : ℝ) + 1) ^ (β + 1) * Real.log ((f : ℝ) + 1) -
      (f : ℝ) ^ (β + 1) * Real.log (f : ℝ)) -
      (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1))) / (β + 1) ^ 2
  have hZ_pos : ∀ β ≠ -1, 0 < Z β := by
    intro β hβ1; dsimp [Z]
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (f : ℝ) ((f : ℝ) + 1) := by
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc]; push Not; intro h0; linarith
    rw [← integral_rpow (Or.inr ⟨hβ1, hnot0⟩)]
    refine integral_pos (by linarith)
      (continuousOn_rpow_const_of_pos (fun _ hx ↦ lt_of_lt_of_le hf_pos (Set.mem_Icc.mp hx).1) β)
      (fun _ hx ↦ Real.rpow_nonneg (le_trans hf_pos.le (Set.mem_Ioc.mp hx).1.le) _)
      ⟨(f : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, Real.rpow_pos_of_pos (by linarith) _⟩
  have hZ_deriv : ∀ β ≠ -1, HasDerivAt Z (Z' β) β := by
    intro β hβ1
    have hβ1_ne : β + 1 ≠ 0 := by intro h; exact hβ1 (by linarith)
    have hq := ((hasDerivAt_const_rpow_add_one hf1_pos β).sub
      (hasDerivAt_const_rpow_add_one hf_pos β)).div
      ((hasDerivAt_id β).add_const (1 : ℝ)) hβ1_ne
    refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    dsimp [Z']; ring
  let ψ : ℝ → ℝ := fun β ↦ Real.log (powerLawExtendedMark β f)
  have hψ_eq : ∀ β : ℝ, β ≠ 0 → β ≠ -1 → ψ β = Real.log (Z β) / β := by
    intro β hβ0 hβ1
    dsimp [ψ, powerLawExtendedMark]
    rw [ite_eq_right hβ1, ite_eq_right hβ0, powerLawRoundingMark_def]
    change Real.log ((Z β) ^ β⁻¹) = Real.log (Z β) / β
    rw [Real.log_rpow (hZ_pos β hβ1), div_eq_mul_inv, mul_comm]
  have hψ_deriv_pos : ∀ β : ℝ, β ≠ 0 → β ≠ -1 → 0 < deriv ψ β := by
    intro β hβ0 hβ1
    have hd_logZ : HasDerivAt (fun t ↦ Real.log (Z t)) (Z' β / Z β) β := by
      have h := (Real.hasDerivAt_log (hZ_pos β hβ1).ne').comp β (hZ_deriv β hβ1)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [div_eq_inv_mul]
    have hd_quot : HasDerivAt (fun t ↦ Real.log (Z t) / t)
        ((Z' β / Z β * β - Real.log (Z β) * 1) / β ^ 2) β :=
      (hd_logZ.div (hasDerivAt_id β) hβ0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_ψ : HasDerivAt ψ ((Z' β / Z β * β - Real.log (Z β) * 1) / β ^ 2) β := by
      refine hd_quot.congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hβ0, eventually_ne_nhds hβ1] with t ht0 ht1
      exact hψ_eq t ht0 ht1
    rw [hd_ψ.deriv]
    have hgap := powerLaw_kl_gap hβ0 hβ1 hf
    dsimp only at hgap
    have heq : (Z' β / Z β * β - Real.log (Z β) * 1) / β ^ 2 =
        (β * Z' β - Z β * Real.log (Z β)) / (Z β * β ^ 2) := by
      field_simp [(hZ_pos β hβ1).ne', hβ0]
    rw [heq]
    exact div_pos hgap (mul_pos (hZ_pos β hβ1) (sq_pos_of_ne_zero hβ0))
  have hcont_all : Continuous (fun β ↦ powerLawExtendedMark β f) := by
    rw [continuous_iff_continuousAt]
    intro β
    by_cases h1 : β = -1
    · subst h1; rw [continuousAt_iff_punctured_nhds]
      have hval : powerLawExtendedMark (-1) f = logRule f := by simp [powerLawExtendedMark]
      rw [hval]
      refine (powerLawRoundingMark_tendsto_logRule hf).congr' ?_
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] (-1), t ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds (by norm_num))
      filter_upwards [hev, self_mem_nhdsWithin] with t ht0 (ht1 : t ≠ -1)
      simp [powerLawExtendedMark, ht0, ht1]
    · by_cases h0 : β = 0
      · subst h0; rw [continuousAt_iff_punctured_nhds]
        have hval : powerLawExtendedMark 0 f = powerLaw0Rule f := by simp [powerLawExtendedMark]
        rw [hval]
        refine (powerLawRoundingMark_tendsto_zero f).congr' ?_
        have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ -1 :=
          eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds (by norm_num))
        filter_upwards [hev, self_mem_nhdsWithin] with t ht1 (ht0 : t ≠ 0)
        simp [powerLawExtendedMark, ht0, ht1]
      · have hcontR : ContinuousAt (fun t ↦ (Z t) ^ t⁻¹) β :=
          (hZ_deriv β h1).continuousAt.rpow (continuousAt_inv₀ h0) (Or.inl (hZ_pos β h1).ne')
        refine hcontR.congr ?_
        filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with t ht0 ht1
        simp [powerLawExtendedMark, ht0, ht1, powerLawRoundingMark_def, Z]
  have hψ_cont : Continuous ψ := hcont_all.log fun β ↦ (h_pos_all β).ne'
  have hmono_lt_neg1 : StrictMonoOn ψ (Set.Iio (-1)) :=
    strictMonoOn_of_deriv_pos (convex_Iio (-1)) hψ_cont.continuousOn fun x hx ↦ by
      simp only [interior_Iio, Set.mem_Iio] at hx
      exact hψ_deriv_pos x (by linarith) (by linarith)
  have hmono_Ioo : StrictMonoOn ψ (Set.Ioo (-1) 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-1) 0) hψ_cont.continuousOn fun x hx ↦ by
      simp only [interior_Ioo, Set.mem_Ioo] at hx
      exact hψ_deriv_pos x (by linarith [hx.2]) (by linarith [hx.1])
  have hmono_gt0 : StrictMonoOn ψ (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hψ_cont.continuousOn fun x hx ↦ by
      simp only [interior_Ioi, Set.mem_Ioi] at hx
      exact hψ_deriv_pos x (by linarith) (by linarith)
  have hψ_mono : StrictMono ψ := by
    have h_lt_neg1 : ∀ x < (-1 : ℝ), ψ x < ψ (-1) := by
      intro x hx; set m : ℝ := (x + (-1)) / 2
      have h1 : ψ m ≤ ψ (-1) := ge_of_tendsto
        (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT (show m < -1 by dsimp [m]; linarith)] with z hz
            rw [Set.mem_Ioo] at hz
            exact (hmono_lt_neg1 (Set.mem_Iio.mpr (by dsimp [m]; linarith)) hz.2 hz.1).le)
      exact lt_of_lt_of_le (hmono_lt_neg1 hx (Set.mem_Iio.mpr (by dsimp [m]; linarith))
        (by dsimp [m]; linarith)) h1
    have h_neg1_0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, ψ (-1) < ψ x ∧ ψ x < ψ 0 := by
      intro x hx; refine ⟨?_, ?_⟩
      · set m : ℝ := (-1 + x) / 2
        have h1 : ψ (-1) ≤ ψ m := le_of_tendsto
          (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsGT (show -1 < m by dsimp [m]; linarith [hx.1])] with z hz
              rw [Set.mem_Ioo] at hz
              exact (hmono_Ioo ⟨hz.1, lt_trans hz.2 (by dsimp [m]; linarith [hx.2])⟩
                ⟨by dsimp [m]; linarith [hx.1], by dsimp [m]; linarith [hx.2]⟩ hz.2).le)
        exact lt_of_le_of_lt h1 (hmono_Ioo
          ⟨by dsimp [m]; linarith [hx.1], by dsimp [m]; linarith [hx.2]⟩ hx
          (by dsimp [m]; linarith [hx.1]))
      · set m : ℝ := (x + 0) / 2
        have h2 : ψ m ≤ ψ 0 := ge_of_tendsto
          (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT (show m < 0 by dsimp [m]; linarith [hx.2])] with z hz
              rw [Set.mem_Ioo] at hz
              exact (hmono_Ioo ⟨by dsimp [m]; linarith [hx.1], by dsimp [m]; linarith [hx.2]⟩
                ⟨lt_trans (by dsimp [m]; linarith [hx.1]) hz.1, hz.2⟩ hz.1).le)
        exact lt_of_lt_of_le (hmono_Ioo hx
          ⟨by dsimp [m]; linarith [hx.1], by dsimp [m]; linarith [hx.2]⟩
          (by dsimp [m]; linarith [hx.2])) h2
    have h_gt_0 : ∀ x > (0 : ℝ), ψ 0 < ψ x := by
      intro x hx; set m : ℝ := (0 + x) / 2
      have h1 : ψ 0 ≤ ψ m := le_of_tendsto
        (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT (show 0 < m by dsimp [m]; linarith)] with z hz
            rw [Set.mem_Ioo] at hz
            exact (hmono_gt0 hz.1 (Set.mem_Ioi.mpr (by dsimp [m]; linarith)) hz.2).le)
      exact lt_of_le_of_lt h1 (hmono_gt0 (Set.mem_Ioi.mpr (by dsimp [m]; linarith)) hx
        (by dsimp [m]; linarith))
    have h_neg1_lt_0 : ψ (-1) < ψ 0 :=
      lt_trans (h_neg1_0 (-1 / 2) ⟨by norm_num, by norm_num⟩).1
        (h_neg1_0 (-1 / 2) ⟨by norm_num, by norm_num⟩).2
    intro β₁ β₂ hlt
    rcases lt_trichotomy β₁ (-1) with h1_lt | rfl | h1_gt
    · rcases lt_trichotomy β₂ (-1) with h2_lt | rfl | h2_gt
      · exact hmono_lt_neg1 h1_lt h2_lt hlt
      · exact h_lt_neg1 β₁ h1_lt
      · exact lt_trans (h_lt_neg1 β₁ h1_lt) (by
          rcases lt_trichotomy β₂ 0 with h2_0 | rfl | h2_0
          · exact (h_neg1_0 β₂ ⟨h2_gt, h2_0⟩).1
          · exact h_neg1_lt_0
          · exact lt_trans h_neg1_lt_0 (h_gt_0 β₂ h2_0))
    · rcases lt_trichotomy β₂ 0 with h2_0 | rfl | h2_0
      · exact (h_neg1_0 β₂ ⟨hlt, h2_0⟩).1
      · exact h_neg1_lt_0
      · exact lt_trans h_neg1_lt_0 (h_gt_0 β₂ h2_0)
    · rcases lt_trichotomy β₁ 0 with h1_0 | rfl | h1_0
      · rcases lt_trichotomy β₂ 0 with h2_0 | rfl | h2_0
        · exact hmono_Ioo ⟨h1_gt, h1_0⟩ ⟨h1_gt.trans hlt, h2_0⟩ hlt
        · exact (h_neg1_0 β₁ ⟨h1_gt, h1_0⟩).2
        · exact lt_trans (h_neg1_0 β₁ ⟨h1_gt, h1_0⟩).2 (h_gt_0 β₂ h2_0)
      · exact h_gt_0 β₂ hlt
      · exact hmono_gt0 h1_0 (h1_0.trans hlt) hlt
  intro β₁ β₂ hlt
  exact (Real.log_lt_log_iff (h_pos_all β₁) (h_pos_all β₂)).mp (hψ_mono hlt)

private lemma powerLaw_gt_dean_large_f {β : ℝ} (hβ : β < -5) :
    ∃ f : ℕ, 0 < f ∧ powerLawRoundingMark β f < deanRule f := by
  have hβ0 : β ≠ 0 := by linarith
  have hβ1 : β ≠ -1 := by linarith
  have hβ1_ne : β + 1 ≠ 0 := by linarith
  let A : ℝ → ℝ := fun t ↦ 2 * (1 + t) / (2 + t)
  have hA0 : A 0 = 1 := by dsimp [A]; norm_num
  have hA_pos : ∀ t : ℝ, -1 < t → 0 < A t := fun t ht ↦ by
    dsimp [A]
    exact div_pos (mul_pos zero_lt_two (by linarith)) (by linarith)
  have hA_d1 : ∀ t : ℝ, -1 < t → HasDerivAt A (2 / (2 + t) ^ 2) t := by
    intro t ht; have h2 : 2 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) 2 t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (2 : ℝ)
    refine ((hd1.div hd2 h2).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    field_simp [h2]; ring
  have hA_d2 : ∀ t : ℝ, -1 < t → HasDerivAt (fun x ↦ 2 / (2 + x) ^ 2) (-4 / (2 + t) ^ 3) t := by
    intro t ht; have h2 : 2 + t ≠ 0 := by linarith
    have hd : HasDerivAt (fun x : ℝ ↦ (2 + x) ^ (2 : ℕ)) (2 * (2 + t)) t := by
      have h := ((hasDerivAt_id' t).const_add (2 : ℝ)).pow 2
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      ring
    refine (((hd.inv (pow_ne_zero 2 h2)).const_mul (2 : ℝ)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    · field_simp [h2]; ring
    · dsimp only [Pi.inv_apply]; rw [div_eq_mul_inv]
  let H : ℝ → ℝ := fun t ↦ ((1 + t) ^ (β + 1) - 1) / (β + 1) - t * (A t) ^ β
  let H' : ℝ → ℝ := fun t ↦
    (1 + t) ^ β - ((A t) ^ β + t * (β * (A t) ^ (β - 1) * (2 / (2 + t) ^ 2)))
  let H'' : ℝ → ℝ := fun t ↦
    β * (1 + t) ^ (β - 1) -
      (2 * β * (A t) ^ (β - 1) * (2 / (2 + t) ^ 2) +
        t * (β * (β - 1) * (A t) ^ (β - 2) * (2 / (2 + t) ^ 2) ^ 2 +
          β * (A t) ^ (β - 1) * (-4 / (2 + t) ^ 3)))
  have hH_d1 : ∀ t : ℝ, -1 < t → HasDerivAt H (H' t) t := by
    intro t ht
    have hd_pow1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (β + 1)) ((β + 1) * (1 + t) ^ β) t := by
      simpa [Function.comp_def, add_sub_cancel_right] using
        hasDerivAt_rpow_comp (p := β + 1) (by linarith : 0 < 1 + t)
          ((hasDerivAt_id t).const_add (1 : ℝ))
    have hd_left : HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ (β + 1) - 1) / (β + 1)) ((1 + t) ^ β) t := by
      have h := (hd_pow1.sub_const 1).div_const (β + 1)
      rw [mul_div_cancel_left₀ _ hβ1_ne] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_Apow : HasDerivAt (fun x : ℝ ↦ (A x) ^ β) (β * (A t) ^ (β - 1) * (2 / (2 + t) ^ 2)) t :=
      hasDerivAt_rpow_comp (p := β) (hA_pos t ht) (hA_d1 t ht)
    have hd_right : HasDerivAt (fun x : ℝ ↦ x * (A x) ^ β)
        ((A t) ^ β + t * (β * (A t) ^ (β - 1) * (2 / (2 + t) ^ 2))) t := by
      refine (((hasDerivAt_id' t).mul hd_Apow).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      ring
    exact (hd_left.sub hd_right).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hH_d2 : ∀ t : ℝ, -1 < t → HasDerivAt H' (H'' t) t := by
    intro t ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ β) (β * (1 + t) ^ (β - 1)) t := by
      simpa [Function.comp_def] using
        hasDerivAt_rpow_comp (p := β) (by linarith : 0 < 1 + t)
          ((hasDerivAt_id t).const_add (1 : ℝ))
    have hd_Apow : HasDerivAt (fun x : ℝ ↦ (A x) ^ β) (β * (A t) ^ (β - 1) * (2 / (2 + t) ^ 2)) t :=
      hasDerivAt_rpow_comp (p := β) (hA_pos t ht) (hA_d1 t ht)
    have hd_Apow1 : HasDerivAt (fun x : ℝ ↦ (A x) ^ (β - 1))
        ((β - 1) * (A t) ^ (β - 2) * (2 / (2 + t) ^ 2)) t := by
      have h := hasDerivAt_rpow_comp (p := β - 1) (hA_pos t ht) (hA_d1 t ht)
      have hexp : β - 1 - 1 = β - 2 := by ring
      simpa [Function.comp_def, hexp] using h
    have hd_inner : HasDerivAt (fun x : ℝ ↦ β * (A x) ^ (β - 1) * (2 / (2 + x) ^ 2))
        (β * ((β - 1) * (A t) ^ (β - 2) * (2 / (2 + t) ^ 2)) * (2 / (2 + t) ^ 2) +
          β * (A t) ^ (β - 1) * (-4 / (2 + t) ^ 3)) t :=
      ((hd_Apow1.const_mul β).mul (hA_d2 t ht)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hd_prod : HasDerivAt (fun x : ℝ ↦ x * (β * (A x) ^ (β - 1) * (2 / (2 + x) ^ 2)))
        (1 * (β * (A t) ^ (β - 1) * (2 / (2 + t) ^ 2)) +
          t * (β * ((β - 1) * (A t) ^ (β - 2) * (2 / (2 + t) ^ 2)) * (2 / (2 + t) ^ 2) +
            β * (A t) ^ (β - 1) * (-4 / (2 + t) ^ 3))) t :=
      ((hasDerivAt_id t).mul hd_inner).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    refine ((hd1.sub (hd_Apow.add hd_prod)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp [H'']; ring
  have hH0 : H 0 = 0 := by dsimp [H]; rw [hA0]; simp
  have hH'0 : H' 0 = 0 := by dsimp [H']; rw [hA0]; simp
  have hH''0 : H'' 0 = 0 := by dsimp [H'']; rw [hA0]; norm_num; ring
  have hH'''0 : HasDerivAt H'' (β * (β + 5) / 4) 0 := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ β * (1 + x) ^ (β - 1))
        (β * ((β - 1) * (1 + (0 : ℝ)) ^ (β - 2))) 0 := by
      have h := (hasDerivAt_rpow_comp (x := 0) (p := β - 1) (by norm_num : 0 < 1 + (0 : ℝ))
        ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ))).const_mul β
      have hexp : β - 1 - 1 = β - 2 := by ring
      have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      simpa [Function.comp_def, hexp] using h'
    have hd_Apow1 : HasDerivAt (fun x : ℝ ↦ (A x) ^ (β - 1))
        ((β - 1) * (A 0) ^ (β - 2) * (2 / (2 + (0 : ℝ)) ^ 2)) 0 := by
      have h := hasDerivAt_rpow_comp (x := 0) (p := β - 1) (by rw [hA0]; exact zero_lt_one)
        (hA_d1 0 (by norm_num))
      have hexp : β - 1 - 1 = β - 2 := by ring
      simpa [Function.comp_def, hexp] using h
    have hd_term2a : HasDerivAt (fun x : ℝ ↦ 2 * β * (A x) ^ (β - 1) * (2 / (2 + x) ^ 2))
        ((2 * β * ((β - 1) * (A 0) ^ (β - 2) * (2 / (2 + (0 : ℝ)) ^ 2))) * (2 / (2 + (0 : ℝ)) ^ 2) +
          2 * β * (A 0) ^ (β - 1) * (-4 / (2 + (0 : ℝ)) ^ 3)) 0 :=
      ((hd_Apow1.const_mul (2 * β)).mul (hA_d2 0 (by norm_num))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    let R : ℝ → ℝ := fun x ↦
      β * (β - 1) * (A x) ^ (β - 2) * (2 / (2 + x) ^ 2) ^ 2 +
        β * (A x) ^ (β - 1) * (-4 / (2 + x) ^ 3)
    have hR_cont : ContinuousAt R 0 := by
      have hA_cont : ContinuousAt A 0 := (hA_d1 0 (by norm_num)).continuousAt
      have hAp1 : ContinuousAt (fun x ↦ (A x) ^ (β - 1)) 0 :=
        hA_cont.rpow continuousAt_const (Or.inl (by rw [hA0]; exact one_ne_zero))
      have hAp2 : ContinuousAt (fun x ↦ (A x) ^ (β - 2)) 0 :=
        hA_cont.rpow continuousAt_const (Or.inl (by rw [hA0]; exact one_ne_zero))
      have hd3_cont : ContinuousAt (fun x : ℝ ↦ -4 / (2 + x) ^ 3) 0 :=
        continuousAt_const.div ((continuous_const.add continuous_id).pow 3).continuousAt
          (by norm_num)
      exact ((continuousAt_const.mul hAp2).mul ((hA_d2 0 (by norm_num)).continuousAt.pow 2)).add
        ((continuousAt_const.mul hAp1).mul hd3_cont)
    have hd_term2b : HasDerivAt (fun x : ℝ ↦ x * R x) (R 0) 0 := by
      have hlim : Tendsto (slope (fun x : ℝ ↦ x * R x) 0) (𝓝[≠] 0) (𝓝 (R 0)) := by
        refine (hR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
        simp [slope_def_field]
        field_simp [hx]
      rwa [hasDerivAt_iff_tendsto_slope]
    refine ((hd1.sub (hd_term2a.add hd_term2b)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp [R]; rw [hA0]; norm_num; ring
  have hH'''_pos : 0 < β * (β + 5) / 4 := by
    have : 0 < β * (β + 5) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  have hev_H'' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < H'' t ∧ t < 1 := by
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
    have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ • (H'' (0 + t) - H'' 0) :=
      (hH'''0.tendsto_slope_zero.mono_left hle_nhds).eventually (Ioi_mem_nhds hH'''_pos)
    filter_upwards [hev1, Ioo_mem_nhdsGT zero_lt_one] with t ht1 ht2
    rw [hH''0, sub_zero, zero_add, smul_eq_mul] at ht1
    have hmul := mul_lt_mul_of_pos_left ht1 ht2.1
    rw [mul_zero, mul_inv_cancel_left₀ ht2.1.ne'] at hmul
    exact ⟨hmul, ht2.2⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_H''
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_H''
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ + 1)
  let f : ℕ := max N 1
  have hf_pos_nat : 0 < f := Nat.lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr hf_pos_nat
  let t₀ : ℝ := (f : ℝ)⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hf_pos
  have ht₀_lt_δ : t₀ < δ := by
    have hf_ge_N : (N : ℝ) ≤ (f : ℝ) := by exact_mod_cast le_max_left N 1
    rw [inv_lt_comm₀ hf_pos hδ_pos]
    simpa [one_div] using (show 1 / δ < (f : ℝ) by linarith)
  have hH''_on : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, 0 < H'' t := fun t ht ↦
    (hδ_prop (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_trans ht.2 ht₀_lt_δ)
      ht.1).1
  have hH'_on : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, 0 < H' t := by
    intro t ht
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H' H'' ht.1
      (fun x hx ↦ (hH_d2 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hH_d2 x (by linarith [hx.1]))
    rw [hH'0, sub_zero, sub_zero] at hc_eq
    have hmul := mul_lt_mul_of_pos_left
      (hc_eq ▸ hH''_on c ⟨hc_mem.1, lt_trans hc_mem.2 ht.2⟩) ht.1
    rwa [mul_zero, mul_div_cancel₀ _ ht.1.ne'] at hmul
  have hHt₀_pos : 0 < H t₀ := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H H' ht₀_pos
      (fun x hx ↦ (hH_d1 x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ hH_d1 x (by linarith [hx.1]))
    rw [hH0, sub_zero, sub_zero] at hc_eq
    have hmul := mul_lt_mul_of_pos_left (hc_eq ▸ hH'_on c hc_mem) ht₀_pos
    rwa [mul_zero, mul_div_cancel₀ _ ht₀_pos.ne'] at hmul
  refine ⟨f, hf_pos_nat, ?_⟩
  have hAt₀ : A t₀ = deanRule f / (f : ℝ) := by
    rw [deanRule_def]; dsimp [A, t₀]
    field_simp [hf_pos.ne', show 2 * (f : ℝ) + 1 ≠ 0 by linarith]
  have h1t₀ : 1 + t₀ = ((f : ℝ) + 1) / (f : ℝ) := by dsimp [t₀]; field_simp [hf_pos.ne']
  have hdean_pos : 0 < deanRule f := by rw [deanRule_def]; positivity
  have hH_expand : H t₀ =
      ((f : ℝ) ^ (β + 1))⁻¹ *
        ((((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) - (deanRule f) ^ β) := by
    dsimp [H]
    rw [h1t₀, hAt₀, Real.div_rpow (by linarith) hf_pos.le,
      Real.div_rpow hdean_pos.le hf_pos.le, Real.rpow_add hf_pos, Real.rpow_one]
    dsimp [t₀]
    field_simp [hf_pos.ne', hβ1_ne, (Real.rpow_pos_of_pos hf_pos β).ne']
  rw [hH_expand] at hHt₀_pos
  have hdiff_pos :
      0 < (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) - (deanRule f) ^ β :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr (Real.rpow_pos_of_pos hf_pos _))).mp hHt₀_pos
  have hgt_pow : (deanRule f) ^ β < (((f : ℝ) + 1) ^ (β + 1) - (f : ℝ) ^ (β + 1)) / (β + 1) := by
    linarith
  rw [powerLawRoundingMark_def]
  have hrpow_lt := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hdean_pos β) hgt_pow
    (inv_lt_zero.mpr (by linarith : β < 0))
  rw [← Real.rpow_mul hdean_pos.le, mul_inv_cancel₀ hβ0, Real.rpow_one] at hrpow_lt
  exact hrpow_lt

/-- **Non-derivability of Dean's method from any power law (Section 10, line 279)**:
Dean's rounding rule $r_{\mathrm{Dean}}(f) = \frac{2f(f+1)}{2f+1}$ does not coincide with
$r_\beta(f)$ for any $\beta \in \mathbb{R} \setminus \{-1, 0\}$ (nor with the $\beta = -1$ or
$\beta = 0$ limit rules `logRule` and `powerLaw0Rule`). -/
theorem deanRule_not_powerLaw :
    (¬ ∃ β : ℝ, (β ≠ 0 ∧ β ≠ -1) ∧ ∀ f : ℕ, 0 < f → powerLawRoundingMark β f = deanRule f) ∧
    (∃ f : ℕ, 0 < f ∧ logRule f ≠ deanRule f) ∧
    (∃ f : ℕ, 0 < f ∧ powerLaw0Rule f ≠ deanRule f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨β, ⟨hβ0, hβ1⟩, hdean⟩
    have h1 := hdean 1 zero_lt_one
    have h_neg5 : deanRule 1 < powerLawRoundingMark (-5) 1 := by
      rw [deanRule_def, powerLawRoundingMark_def]
      norm_num
      rw [Real.rpow_neg (by norm_num),
        lt_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
      have hpow : ((15 / 64 : ℝ) ^ (1 / (5 : ℝ))) ^ (5 : ℕ) < ((4 / 3 : ℝ)⁻¹) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((15 / 64 : ℝ) ^ (1 / (5 : ℝ))) 5,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow
    have hext1 : powerLawExtendedMark β 1 < powerLawExtendedMark (-5) 1 := by
      have hβ_eq : powerLawExtendedMark β 1 = powerLawRoundingMark β 1 := by
        simp [powerLawExtendedMark, hβ0, hβ1]
      have h5_eq : powerLawExtendedMark (-5) 1 = powerLawRoundingMark (-5) 1 := by
        simp [powerLawExtendedMark]
      rw [hβ_eq, h5_eq, h1]
      exact h_neg5
    have hβ_lt : β < -5 := (powerLawExtendedMark_strictMono zero_lt_one).lt_iff_lt.mp hext1
    obtain ⟨f, hf, hlt_dean⟩ := powerLaw_gt_dean_large_f hβ_lt
    linarith [hdean f hf]
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [logRule_def, deanRule_def]
    norm_num
    intro heq
    have hlog2 : Real.log 2 = 3 / 4 := by
      have hinv := congrArg Inv.inv heq
      simpa using hinv
    have hexp3 : Real.exp 3 = 16 := by
      have h := congrArg (fun x : ℝ ↦ (Real.exp x) ^ (4 : ℕ)) hlog2
      rw [Real.exp_log zero_lt_two, ← Real.exp_nat_mul] at h
      norm_num at h
      exact h.symm
    have hexp1_pow : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hgt : (27 / 10 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      norm_num at h
      linarith
    have hpow : (27 / 10 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [powerLaw0Rule_def, deanRule_def]
    norm_num
    intro heq
    have hexp : Real.exp 1 = 3 := by
      have h1 : (4 : ℝ) / Real.exp 1 = 4 / 3 := heq
      field_simp [(Real.exp_pos 1).ne'] at h1
      linarith
    have hlt := Real.exp_one_lt_d9
    rw [hexp] at hlt
    norm_num at hlt


end Papers.arxiv_2201_11787
