module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.PoissonLimit
public import Papers.arxiv_2211_01828.WalkRepresentation

import PaperLib.Probability.SkorokhodSpace.Convergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Near-Critical Functional Limit of the Lukasiewicz Walk (Proposition `prop:aldous`)

This module formalizes Proposition `\label{prop:aldous}` from Section 2.2 of Nicolas Curien's
*Erdős–Rényi Poissonized* (`arXiv:2211.01828`, lines 270–281): for any fixed
$\lambda \in \mathbb{R}$ and near-critical edge probabilities
$p_n = \frac{1}{n} + \frac{\lambda}{n^{4/3}}$ (clamped into $[0, 1]$ for small $n$), the
rescaled Lukasiewicz exploration walk of $\mathrm{G_{Poi}}(n, p_n)$ satisfies
$$
  \left(n^{-1/3} \cdot \mathbb{S}^{(n)}_{\lfloor n^{2/3} t \rfloor}\right)_{t \ge 0}
  \xrightarrow[n \to \infty]{(d)}
  \left(B_t + \lambda t - \frac{t^2}{2}\right)_{t \ge 0}
$$
in the half-line Skorokhod space $D([0, \infty), \mathbb{R})$ (`SkorokhodSpace ℝ`).

## Source correspondence

`PoissonER.tex` (lines 270–281):
- Near-critical edge probability $p_n = \frac{1}{n} + \frac{\lambda}{n^{4/3}}$:
  `nearCriticalProb`, `eventually_nearCriticalProb`.
- Rescaled càdlàg walk and Aldous parabolic-drift Brownian limit:
  `rescaledNearCriticalWalk`, `measurable_rescaledNearCriticalWalk`, `aldousDrift`,
  `aldousLimitPath`.
- Deterministic compact-uniform Taylor expansion of the Poisson time change and drift (line 278):
  `nearCriticalTimeChange`, `nearCriticalDrift`, `eventually_abs_nearCriticalDrift_sub_lt`,
  `eventually_abs_nearCriticalTimeChange_sub_lt`, `tendstoLocallyUniformly_nearCriticalDrift`,
  `tendstoLocallyUniformly_nearCriticalTimeChange`.
- Proposition `\label{prop:aldous}`: `prop_aldous_near_critical`.
-/

@[expose] public section

namespace Papers.arxiv_2211_01828

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Near-Critical Probability, Rescaled Walk, and Aldous Limit Path -/

/-- Near-critical edge probability `p_n = 1 / n + lam / n^(4/3)`, clamped into `[0, 1]` for
small `n`. -/
noncomputable def nearCriticalProb (lam : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((1 : ℝ) / (n : ℝ) + lam / ((n : ℝ) ^ ((4 : ℝ) / 3)))

/-- Definitional unfolding of `nearCriticalProb`. -/
theorem nearCriticalProb_def (lam : ℝ) (n : ℕ) :
    nearCriticalProb lam n = Set.projIcc (0 : ℝ) 1 zero_le_one
      ((1 : ℝ) / (n : ℝ) + lam / ((n : ℝ) ^ ((4 : ℝ) / 3))) := rfl

private lemma tendsto_cubeRoot_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop

private lemma one_le_of_two_le_cubeRoot {n : ℕ} (h : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3)) : 1 ≤ n := by
  by_contra h0; have hn0 : n = 0 := by omega
  simp [hn0] at h; linarith

private lemma cubeRoot_identities {n : ℕ} (hn : 1 ≤ n) :
    let s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    0 < s ∧ s ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) ∧ s ^ 3 = (n : ℝ) ∧
      s ^ 4 = (n : ℝ) ^ ((4 : ℝ) / 3) ∧ √((n : ℝ) ^ ((2 : ℝ) / 3)) = s ∧
      (n : ℝ) ^ (-(1 : ℝ) / 3) = s⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hs2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hs3 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hs4 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 4 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  exact ⟨hs_pos, hs2, hs3, hs4, by rw [← hs2, Real.sqrt_sq hs_pos.le],
    by rw [neg_div, Real.rpow_neg hn_pos.le]⟩

private lemma nearCriticalProb_eq_and_bounds {lam : ℝ} {n : ℕ}
    (hs_ge : max (2 * |lam|) 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3)) :
    let s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    1 ≤ n ∧ (nearCriticalProb lam n : ℝ) = 1 / (n : ℝ) + lam / (n : ℝ) ^ ((4 : ℝ) / 3) ∧
      (nearCriticalProb lam n : ℝ) = 1 / s ^ 3 + lam / s ^ 4 ∧
      0 < (nearCriticalProb lam n : ℝ) ∧ (nearCriticalProb lam n : ℝ) ≤ 2 / s ^ 3 ∧
      (nearCriticalProb lam n : ℝ) ≤ 1 / 2 := by
  have hs2_ge : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := (le_max_right _ _).trans hs_ge
  have hn1 : 1 ≤ n := one_le_of_two_le_cubeRoot hs2_ge
  obtain ⟨hs_pos, _, hs3, hs4, _, _⟩ := cubeRoot_identities hn1
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hlam : |lam| ≤ s / 2 := by linarith [(le_max_left (2 * |lam|) 2).trans hs_ge]
  have ⟨hlam_lo, hlam_hi⟩ := abs_le.mp hlam
  have hs3_ge : 8 ≤ s ^ 3 :=
    (by norm_num : (8 : ℝ) = 2 ^ 3) ▸ pow_le_pow_left₀ (by norm_num) hs2_ge 3
  have hs4_pos : 0 < s ^ 4 := by positivity
  have hval_eq : 1 / (n : ℝ) + lam / (n : ℝ) ^ ((4 : ℝ) / 3) = 1 / s ^ 3 + lam / s ^ 4 := by
    rw [hs3, hs4]
  have hval_rw : 1 / s ^ 3 + lam / s ^ 4 = (s + lam) / s ^ 4 := by field_simp [hs_pos.ne']
  have hval_pos : 0 < 1 / s ^ 3 + lam / s ^ 4 := by
    rw [hval_rw]; exact div_pos (by linarith) hs4_pos
  have hval_le_two : 1 / s ^ 3 + lam / s ^ 4 ≤ 2 / s ^ 3 := by
    rw [hval_rw, div_le_div_iff₀ hs4_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith : s + lam ≤ 2 * s) (by positivity)).trans_eq
      (by ring)
  have hval_le_half : 1 / s ^ 3 + lam / s ^ 4 ≤ 1 / 2 :=
    hval_le_two.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hmem : (1 : ℝ) / (n : ℝ) + lam / (n : ℝ) ^ ((4 : ℝ) / 3) ∈ Set.Icc (0 : ℝ) 1 :=
    hval_eq.symm ▸ ⟨hval_pos.le, hval_le_half.trans (by norm_num)⟩
  have hcoe : (nearCriticalProb lam n : ℝ) = 1 / (n : ℝ) + lam / (n : ℝ) ^ ((4 : ℝ) / 3) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
  have hcoe_s : (nearCriticalProb lam n : ℝ) = 1 / s ^ 3 + lam / s ^ 4 := hcoe.trans hval_eq
  exact ⟨hn1, hcoe, hcoe_s, hcoe_s ▸ hval_pos, hcoe_s ▸ hval_le_two, hcoe_s ▸ hval_le_half⟩

/-- Eventually in `n`, `nearCriticalProb lam n` equals `1 / n + lam / n^(4/3)` without clamping. -/
theorem eventually_nearCriticalProb (lam : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (nearCriticalProb lam n : ℝ) = 1 / (n : ℝ) + lam / (n : ℝ) ^ ((4 : ℝ) / 3) := by
  filter_upwards [tendsto_cubeRoot_atTop.eventually_ge_atTop (max (2 * |lam|) 2)] with n hn
  exact (nearCriticalProb_eq_and_bounds hn).2.1

/-- Any step path `t ↦ f ⌊n^(2/3) t⌋` is càdlàg on `ℝ≥0`. -/
lemma isCadlag_floor_comp (n : ℕ) (f : ℕ → ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ f ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊) := by
  have ha0 : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  exact (isCadlag_nat_of_monotone_isRightContinuous
    (monotone_floor_mul ha0) (isRightContinuous_floor_mul ha0)).continuous_comp
    (continuous_of_discreteTopology (f := f))

/-- Càdlàg rescaled Lukasiewicz exploration walk `t ↦ n^(-1/3) * S_{⌊n^(2/3) t⌋}` in
`SkorokhodSpace ℝ`. -/
noncomputable def rescaledNearCriticalWalk (n : ℕ) (g : PoissonERGraph) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ (n : ℝ) ^ (-(1 : ℝ) / 3) *
      (lukasiewiczWalk g ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ),
    isCadlag_floor_comp n (fun k ↦ (n : ℝ) ^ (-(1 : ℝ) / 3) * (lukasiewiczWalk g k : ℝ))⟩

/-- Pointwise evaluation of `rescaledNearCriticalWalk`. -/
@[simp]
theorem rescaledNearCriticalWalk_apply (n : ℕ) (g : PoissonERGraph) (t : ℝ≥0) :
    rescaledNearCriticalWalk n g t =
      (n : ℝ) ^ (-(1 : ℝ) / 3) *
        (lukasiewiczWalk g ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ) := rfl

/-- Measurability of `rescaledNearCriticalWalk n` into `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem measurable_rescaledNearCriticalWalk (n : ℕ) : Measurable (rescaledNearCriticalWalk n) :=
  SkorokhodSpace.measurable_iff_eval.mpr fun t ↦ measurable_const.mul
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_lukasiewiczWalk ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊))

/-- Deterministic parabolic drift `t ↦ lam * t - t^2 / 2` in Aldous's critical limit. -/
noncomputable def aldousDrift (lam : ℝ) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ lam * (t : ℝ) - (t : ℝ) ^ 2 / 2, by fun_prop⟩

/-- Definitional unfolding of `aldousDrift`. -/
theorem aldousDrift_def (lam : ℝ) :
    aldousDrift lam = ⟨fun t ↦ lam * (t : ℝ) - (t : ℝ) ^ 2 / 2, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `aldousDrift`. -/
@[simp]
theorem aldousDrift_apply (lam : ℝ) (t : ℝ≥0) :
    aldousDrift lam t = lam * (t : ℝ) - (t : ℝ) ^ 2 / 2 := rfl

/-- Aldous's parabolic-drift Brownian limit path `t ↦ B_t + lam * t - t^2 / 2` on `ℝ≥0`. -/
noncomputable def aldousLimitPath (lam : ℝ) (ω : ℕ → C(unitInterval, ℝ)) : C(ℝ≥0, ℝ) :=
  gluedWienerPath ω + aldousDrift lam

/-- Pointwise evaluation of `aldousLimitPath`. -/
theorem aldousLimitPath_apply (lam : ℝ) (ω : ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) :
    aldousLimitPath lam ω t = gluedWienerPath ω t + (lam * (t : ℝ) - (t : ℝ) ^ 2 / 2) := rfl

/-- Rescaled Poisson time change `τ_n(t) = λ_n(t) / n^(2/3)` as a map `ℝ≥0 → ℝ≥0`. -/
noncomputable def nearCriticalTimeChange (lam : ℝ) (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal
    ((lukaRate (n : ℝ≥0) (nearCriticalProb lam n) ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ) /
      (n : ℝ) ^ ((2 : ℝ) / 3))

/-- `nearCriticalTimeChange lam n` is monotone on `ℝ≥0`. -/
theorem monotone_nearCriticalTimeChange (lam : ℝ) (n : ℕ) :
    Monotone (nearCriticalTimeChange lam n) := fun _ _ hst ↦
  Real.toNNReal_mono <| div_le_div_of_nonneg_right
    (NNReal.coe_le_coe.mpr (monotone_lukaRate (n : ℝ≥0) (nearCriticalProb lam n)
      (monotone_floor_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) hst)))
    (by positivity)

/-- `nearCriticalTimeChange lam n` is right-continuous on `ℝ≥0`. -/
theorem isRightContinuous_nearCriticalTimeChange (lam : ℝ) (n : ℕ) :
    IsRightContinuous (nearCriticalTimeChange lam n) := fun t ↦
  (continuous_of_discreteTopology (f := fun k : ℕ ↦
    Real.toNNReal ((lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k : ℝ) /
      (n : ℝ) ^ ((2 : ℝ) / 3)))).continuousAt.comp_continuousWithinAt
    (isRightContinuous_floor_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3)) t)

/-- Deterministic càdlàg drift path `δ_n(t) = (λ_n(t) - ⌊n^(2/3) t⌋) / n^(1/3)` in
`SkorokhodSpace ℝ`. -/
noncomputable def nearCriticalDrift (lam : ℝ) (n : ℕ) : SkorokhodSpace ℝ :=
  ⟨fun t ↦
    ((lukaRate (n : ℝ≥0) (nearCriticalProb lam n) ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ) -
      (⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 3),
    isCadlag_floor_comp n (fun k ↦
      ((lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k : ℝ) - (k : ℝ)) /
        (n : ℝ) ^ ((1 : ℝ) / 3))⟩

/-- Pointwise evaluation of `nearCriticalDrift`. -/
@[simp]
theorem nearCriticalDrift_apply (lam : ℝ) (n : ℕ) (t : ℝ≥0) :
    nearCriticalDrift lam n t =
      ((lukaRate (n : ℝ≥0) (nearCriticalProb lam n) ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ) -
        (⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 3) := rfl

/-! ### 2. Deterministic Compact-Uniform Taylor Expansion -/

private lemma abs_floor_div_sq_sub_le {s : ℝ} (hs : 0 < s) (t : ℝ≥0) :
    |(⌊s ^ 2 * (t : ℝ)⌋₊ : ℝ) / s ^ 2 - (t : ℝ)| ≤ 1 / s ^ 2 := by
  have hk_le : (⌊s ^ 2 * (t : ℝ)⌋₊ : ℝ) ≤ s ^ 2 * (t : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : s ^ 2 * (t : ℝ) - 1 < (⌊s ^ 2 * (t : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (s ^ 2 * (t : ℝ))]
  rw [show (⌊s ^ 2 * (t : ℝ)⌋₊ : ℝ) / s ^ 2 - (t : ℝ) =
      ((⌊s ^ 2 * (t : ℝ)⌋₊ : ℝ) - s ^ 2 * (t : ℝ)) / s ^ 2 by field_simp [hs.ne'],
    abs_div, abs_of_pos (sq_pos_of_pos hs)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

private lemma neg_log_one_sub_sub_bounds {u : ℝ} (hu1 : u ≤ 1 / 2) :
    0 ≤ -(Real.log (1 - u) + u) ∧ -(Real.log (1 - u) + u) ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hlo : Real.log (1 - u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos h1u]
  have hhi_inv : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hhi_inv
  have hfrac : (1 - u)⁻¹ - 1 - u ≤ 2 * u ^ 2 :=
    le_of_mul_le_mul_left (by
      rw [show (1 - u) * ((1 - u)⁻¹ - 1 - u) = u ^ 2 by field_simp [h1u.ne']; ring]
      nlinarith only [hu1]) h1u
  exact ⟨by linarith, by linarith⟩

private lemma abs_exp_neg_sub_quad_le {v : ℝ} (hv : 0 ≤ v) :
    |Real.exp (-v) - (1 - v + v ^ 2 / 2)| ≤ v ^ 3 / 6 := by
  let h : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (-Real.exp (-x) + 1 - x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [Function.comp_def, mul_neg_one] using
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2a : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2b : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    convert h1.fun_sub (h2a.fun_add h2b) using 1; ring
  have hh_nonpos : ∀ x ≥ 0, h x ≤ 0 := fun x hx ↦ by
    have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ ↦ (hh_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hh_deriv y).differentiableAt.differentiableWithinAt)
      fun y _ ↦ by rw [(hh_deriv y).deriv]; linarith [Real.add_one_le_exp (-y)]
    simpa [h] using hanti Set.self_mem_Ici hx hx
  let q : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (-h x) x := fun x ↦ by
    rw [show q = fun y ↦ h y + y ^ 3 / 6 from funext fun y ↦ by dsimp only [q, h]; ring]
    convert (hh_deriv x).fun_add ((hasDerivAt_pow 3 x).div_const 6) using 1
    dsimp only [h]; ring
  have hq_nonneg : 0 ≤ q v := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hq_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hq_deriv y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by rw [(hq_deriv y).deriv]; linarith [hh_nonpos y (interior_subset hy)]
    simpa [q] using hmono Set.self_mem_Ici hv hv
  have hh_v : h v ≤ 0 := hh_nonpos v hv
  have hv3 : 0 ≤ v ^ 3 / 6 := by positivity
  rw [abs_le]
  exact ⟨by dsimp only [q] at hq_nonneg; linarith, by dsimp only [h] at hh_v; linarith⟩

private lemma abs_nearCriticalDrift_sub_le {lam : ℝ} {T : ℝ≥0} {n : ℕ}
    (hs_ge : max (2 * |lam|) 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3)) {t : ℝ≥0} (ht : t ≤ T) :
    |nearCriticalDrift lam n t - aldousDrift lam t| ≤
      (|lam| + (3 * (T : ℝ) / 2) * (1 + |lam| * (T : ℝ)) +
        8 * (T : ℝ) + 24 * (T : ℝ) ^ 2 + 11 * (T : ℝ) ^ 3) /
        (n : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hn1, _, hu_eq, hu_pos, hu_le_two, hu_le_half⟩ := nearCriticalProb_eq_and_bounds hs_ge
  obtain ⟨hs_pos, hs2, hs3, _, _, _⟩ := cubeRoot_identities hn1
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hs1_le : 1 ≤ s := by linarith [(le_max_right (2 * |lam|) 2).trans hs_ge]
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith only [hs1_le]
  have hs_le_s3 : s ≤ s ^ 3 := by nlinarith only [hs1_le, hs_le_s2]
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
  set u : ℝ := (nearCriticalProb lam n : ℝ)
  set k : ℕ := ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊
  have hk_eq : k = ⌊s ^ 2 * (t : ℝ)⌋₊ := by dsimp only [k]; rw [hs2]
  have hk_le_sT : (k : ℝ) ≤ s ^ 2 * (T : ℝ) :=
    (hk_eq ▸ Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
  have hk_div_err : |(k : ℝ) / s ^ 2 - (t : ℝ)| ≤ 1 / s ^ 2 :=
    hk_eq ▸ abs_floor_div_sq_sub_le hs_pos t
  set v : ℝ := -(k : ℝ) * Real.log (1 - u)
  have hpow_exp : (1 - u) ^ k = Real.exp (-v) := by
    rw [show -v = (k : ℝ) * Real.log (1 - u) by dsimp only [v]; ring,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨hlog_nn, hlog_le⟩ := neg_log_one_sub_sub_bounds hu_le_half
  set Elog : ℝ := v - (k : ℝ) * u
  have hElog_eq : Elog = (k : ℝ) * (-(Real.log (1 - u) + u)) := by dsimp only [Elog, v]; ring
  have hElog_nn : 0 ≤ Elog := by rw [hElog_eq]; positivity
  have hElog_le_ku2 : Elog ≤ 2 * (k : ℝ) * u ^ 2 :=
    hElog_eq.symm ▸ (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg k)).trans_eq (by ring)
  have hElog_le_ku : Elog ≤ (k : ℝ) * u := by
    have hku_nn : (0 : ℝ) ≤ (k : ℝ) * u := by positivity
    nlinarith only [hElog_le_ku2, hu_le_half, hku_nn]
  have hku_le : (k : ℝ) * u ≤ 2 * (T : ℝ) / s :=
    (mul_le_mul hk_le_sT hu_le_two hu_pos.le (by positivity)).trans_eq (by field_simp [hs_pos.ne'])
  have hv_nn : 0 ≤ v := by
    dsimp only [Elog] at hElog_nn; linarith [show (0 : ℝ) ≤ (k : ℝ) * u by positivity]
  have hv_le : v ≤ 4 * (T : ℝ) / s := by
    dsimp only [Elog] at hElog_le_ku
    linarith [show 4 * (T : ℝ) / s = 2 * (2 * (T : ℝ) / s) by ring]
  have hElog_le_s4 : Elog ≤ 8 * (T : ℝ) / s ^ 4 := hElog_le_ku2.trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left hk_le_sT (by norm_num))
      (pow_le_pow_left₀ hu_pos.le hu_le_two 2) (by positivity) (by positivity)).trans_eq
      (by field_simp [hs_pos.ne']; ring)
  set Eexp : ℝ := 1 - Real.exp (-v) - (v - v ^ 2 / 2)
  have hEexp_abs : |Eexp| ≤ 11 * (T : ℝ) ^ 3 / s ^ 3 := by
    have h1 : |Eexp| ≤ v ^ 3 / 6 := by
      rw [show Eexp = -(Real.exp (-v) - (1 - v + v ^ 2 / 2)) by dsimp only [Eexp]; ring, abs_neg]
      exact abs_exp_neg_sub_quad_le hv_nn
    calc |Eexp| ≤ (4 * (T : ℝ) / s) ^ 3 / 6 :=
        h1.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hv_nn hv_le 3) (by norm_num))
      _ = (32 / 3) * (T : ℝ) ^ 3 / s ^ 3 := by field_simp [hs_pos.ne']; ring
      _ ≤ 11 * (T : ℝ) ^ 3 / s ^ 3 := div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ (T : ℝ) ^ 3 by positivity]) (by positivity)
  have hdecomp :
      nearCriticalDrift lam n t - aldousDrift lam t =
        (lam * ((k : ℝ) / s ^ 2 - (t : ℝ))) -
        ((s * (k : ℝ) * u) ^ 2 / 2 - (t : ℝ) ^ 2 / 2) +
        s ^ 2 * Elog - s ^ 2 * (v ^ 2 - ((k : ℝ) * u) ^ 2) / 2 + s ^ 2 * Eexp := by
    rw [nearCriticalDrift_apply, aldousDrift_apply, coe_lukaRate]
    change ((n : ℝ) * (1 - (1 - u) ^ k) - (k : ℝ)) / s - (lam * (t : ℝ) - (t : ℝ) ^ 2 / 2) = _
    rw [hpow_exp, ← hs3, show 1 - Real.exp (-v) = v - v ^ 2 / 2 + Eexp by dsimp only [Eexp]; ring]
    have hlin : (s ^ 3 * (k : ℝ) * u - (k : ℝ)) / s = lam * ((k : ℝ) / s ^ 2) := by
      rw [hu_eq]; field_simp [hs_pos.ne']; ring
    have halg : (s ^ 3 * (v - v ^ 2 / 2 + Eexp) - (k : ℝ)) / s =
        (s ^ 3 * (k : ℝ) * u - (k : ℝ)) / s - (s * (k : ℝ) * u) ^ 2 / 2 +
          s ^ 2 * Elog - s ^ 2 * (v ^ 2 - ((k : ℝ) * u) ^ 2) / 2 + s ^ 2 * Eexp := by
      rw [show v = (k : ℝ) * u + Elog by dsimp only [Elog]; ring]; field_simp [hs_pos.ne']; ring
    rw [halg, hlin]; ring
  have hb1 : |lam * ((k : ℝ) / s ^ 2 - (t : ℝ))| ≤ |lam| / s := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left hk_div_err (abs_nonneg lam)).trans_eq (by ring)).trans
      (div_le_div_of_nonneg_left (abs_nonneg lam) hs_pos hs_le_s2)
  have hb2 : |(s * (k : ℝ) * u) ^ 2 / 2 - (t : ℝ) ^ 2 / 2| ≤
      (3 * (T : ℝ) / 2) * (1 + |lam| * (T : ℝ)) / s := by
    rw [show (s * (k : ℝ) * u) ^ 2 / 2 - (t : ℝ) ^ 2 / 2 =
      (s * (k : ℝ) * u - (t : ℝ)) * ((s * (k : ℝ) * u + (t : ℝ)) / 2) by ring, abs_mul]
    have hdiff_le : |s * (k : ℝ) * u - (t : ℝ)| ≤ (1 + |lam| * (T : ℝ)) / s := by
      rw [show s * (k : ℝ) * u - (t : ℝ) = ((k : ℝ) / s ^ 2 - (t : ℝ)) + lam * ((k : ℝ) / s ^ 3)
        by rw [hu_eq]; field_simp [hs_pos.ne']; ring]
      have h1 : |(k : ℝ) / s ^ 2 - (t : ℝ)| ≤ 1 / s :=
        hk_div_err.trans (div_le_div_of_nonneg_left zero_le_one hs_pos hs_le_s2)
      have h2 : |lam * ((k : ℝ) / s ^ 3)| ≤ |lam| * (T : ℝ) / s := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / s ^ 3)]
        exact (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hk_le_sT (by positivity)) (abs_nonneg lam)).trans_eq
          (by field_simp [hs_pos.ne'])
      linarith [abs_add_le ((k : ℝ) / s ^ 2 - (t : ℝ)) (lam * ((k : ℝ) / s ^ 3)),
        add_div (1 : ℝ) (|lam| * (T : ℝ)) s]
    have hsum_le : |(s * (k : ℝ) * u + (t : ℝ)) / 2| ≤ 3 * (T : ℝ) / 2 := by
      have hsku_le : s * (k : ℝ) * u ≤ 2 * (T : ℝ) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hku_le hs_pos.le).trans_eq (by field_simp [hs_pos.ne'])
      rw [abs_of_nonneg (by positivity)]; linarith
    exact (mul_le_mul hdiff_le hsum_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hs2E : s ^ 2 * Elog ≤ 8 * (T : ℝ) / s ^ 2 :=
    (mul_le_mul_of_nonneg_left hElog_le_s4 (by positivity)).trans_eq (by field_simp [hs_pos.ne'])
  have hb3 : |s ^ 2 * Elog| ≤ 8 * (T : ℝ) / s := by
    rw [abs_of_nonneg (by positivity)]
    exact hs2E.trans (div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_s2)
  have hb4 : |s ^ 2 * (v ^ 2 - ((k : ℝ) * u) ^ 2) / 2| ≤ 24 * (T : ℝ) ^ 2 / s := by
    rw [show s ^ 2 * (v ^ 2 - ((k : ℝ) * u) ^ 2) / 2 =
      (s ^ 2 * Elog) * ((v + (k : ℝ) * u) / 2) by dsimp only [Elog]; ring,
      abs_of_nonneg (by positivity)]
    have hvsum : (v + (k : ℝ) * u) / 2 ≤ 3 * (T : ℝ) / s := by
      linarith [show 3 * (T : ℝ) / s = (4 * (T : ℝ) / s + 2 * (T : ℝ) / s) / 2 by ring]
    exact ((mul_le_mul hs2E hvsum (by positivity) (by positivity)).trans_eq
      (by field_simp [hs_pos.ne']; ring)).trans
      (div_le_div_of_nonneg_left (by positivity) hs_pos hs_le_s3)
  have hb5 : |s ^ 2 * Eexp| ≤ 11 * (T : ℝ) ^ 3 / s := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hs_pos)]
    exact (mul_le_mul_of_nonneg_left hEexp_abs (by positivity)).trans_eq
      (by field_simp [hs_pos.ne'])
  rw [hdecomp]
  set t1 := lam * ((k : ℝ) / s ^ 2 - (t : ℝ))
  set t2 := (s * (k : ℝ) * u) ^ 2 / 2 - (t : ℝ) ^ 2 / 2
  set t3 := s ^ 2 * Elog
  set t4 := s ^ 2 * (v ^ 2 - ((k : ℝ) * u) ^ 2) / 2
  set t5 := s ^ 2 * Eexp
  have htri : |t1 - t2 + t3 - t4 + t5| ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
    linarith [abs_add_le (t1 - t2 + t3 - t4) t5, abs_sub (t1 - t2 + t3) t4,
      abs_add_le (t1 - t2) t3, abs_sub t1 t2]
  linarith [show (|lam| + (3 * (T : ℝ) / 2) * (1 + |lam| * (T : ℝ)) +
      8 * (T : ℝ) + 24 * (T : ℝ) ^ 2 + 11 * (T : ℝ) ^ 3) / s =
      |lam| / s + (3 * (T : ℝ) / 2) * (1 + |lam| * (T : ℝ)) / s +
        8 * (T : ℝ) / s + 24 * (T : ℝ) ^ 2 / s + 11 * (T : ℝ) ^ 3 / s by ring]

/-- Uniform convergence on `[0, T]` of the deterministic near-critical drift `nearCriticalDrift`
to `aldousDrift lam` (`PoissonER.tex`, line 278). -/
theorem eventually_abs_nearCriticalDrift_sub_lt (lam : ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ T, |nearCriticalDrift lam n t - aldousDrift lam t| < ε := by
  let C : ℝ := |lam| + (3 * (T : ℝ) / 2) * (1 + |lam| * (T : ℝ)) +
    8 * (T : ℝ) + 24 * (T : ℝ) ^ 2 + 11 * (T : ℝ) ^ 3
  filter_upwards [tendsto_cubeRoot_atTop.eventually_ge_atTop
      (max (max (2 * |lam|) 2) ((C + 1) / ε))] with n hn t ht
  have hs_ge1 : max (2 * |lam|) 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := (le_max_left _ _).trans hn
  have hs_ge2 : (C + 1) / ε ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := (le_max_right _ _).trans hn
  have hs_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) :=
    lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hs_ge1)
  calc |nearCriticalDrift lam n t - aldousDrift lam t|
    _ ≤ C / (n : ℝ) ^ ((1 : ℝ) / 3) := abs_nearCriticalDrift_sub_le hs_ge1 ht
    _ < (C + 1) / (n : ℝ) ^ ((1 : ℝ) / 3) := div_lt_div_of_pos_right (by linarith) hs_pos
    _ ≤ ε := (div_le_iff₀ hs_pos).mpr (by rwa [div_le_iff₀ hε, mul_comm] at hs_ge2)

/-- Uniform convergence on `[0, T]` of the deterministic near-critical time change
`nearCriticalTimeChange lam` to the identity (`PoissonER.tex`, line 278). -/
theorem eventually_abs_nearCriticalTimeChange_sub_lt (lam : ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ T, |(nearCriticalTimeChange lam n t : ℝ) - (t : ℝ)| < ε := by
  let M : ℝ := |lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 + 3
  filter_upwards [eventually_abs_nearCriticalDrift_sub_lt lam T zero_lt_one,
      tendsto_cubeRoot_atTop.eventually_ge_atTop (max 2 (M / ε))] with n hdrift hs_ge t ht
  have hs2_ge : 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := (le_max_left _ _).trans hs_ge
  obtain ⟨hs_pos, hs2, _, _, _, _⟩ := cubeRoot_identities (one_le_of_two_le_cubeRoot hs2_ge)
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hsM_ge : M / ε ≤ s := (le_max_right _ _).trans hs_ge
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith only [hs2_ge]
  set k : ℕ := ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊
  have hk_eq : k = ⌊s ^ 2 * (t : ℝ)⌋₊ := by dsimp only [k]; rw [hs2]
  have hsplit : (nearCriticalTimeChange lam n t : ℝ) - (t : ℝ) =
      nearCriticalDrift lam n t / s + ((k : ℝ) / s ^ 2 - (t : ℝ)) := by
    rw [nearCriticalTimeChange, Real.coe_toNNReal _ (by positivity), nearCriticalDrift_apply]
    change (lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3) -
        (t : ℝ) =
      ((lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k : ℝ) - (k : ℝ)) / s / s +
        ((k : ℝ) / s ^ 2 - (t : ℝ))
    rw [← hs2]; field_simp [hs_pos.ne']; ring
  have hdrift_bd : |nearCriticalDrift lam n t| ≤ |lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 + 1 := by
    have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr ht
    have h2 : |aldousDrift lam t| ≤ |lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 := by
      rw [aldousDrift_apply]
      calc |lam * (t : ℝ) - (t : ℝ) ^ 2 / 2|
        _ ≤ |lam * (t : ℝ)| + |(t : ℝ) ^ 2 / 2| := abs_sub _ _
        _ = |lam| * (t : ℝ) + (t : ℝ) ^ 2 / 2 := by
          rw [abs_mul, abs_of_nonneg t.coe_nonneg,
            abs_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) ^ 2 / 2 by positivity)]
        _ ≤ |lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 := by gcongr
    linarith [hdrift t ht, abs_sub_abs_le_abs_sub (nearCriticalDrift lam n t) (aldousDrift lam t)]
  have hk_err : |(k : ℝ) / s ^ 2 - (t : ℝ)| ≤ 1 / s :=
    (hk_eq ▸ abs_floor_div_sq_sub_le hs_pos t).trans
      (div_le_div_of_nonneg_left zero_le_one hs_pos hs_le_s2)
  rw [hsplit]
  have h1 : |nearCriticalDrift lam n t / s| ≤ (|lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 + 1) / s := by
    rw [abs_div, abs_of_pos hs_pos]; exact div_le_div_of_nonneg_right hdrift_bd hs_pos.le
  calc |nearCriticalDrift lam n t / s + ((k : ℝ) / s ^ 2 - (t : ℝ))|
    _ ≤ |nearCriticalDrift lam n t / s| + |(k : ℝ) / s ^ 2 - (t : ℝ)| := abs_add_le _ _
    _ ≤ (|lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 + 1) / s + 1 / s := add_le_add h1 hk_err
    _ = (|lam| * (T : ℝ) + (T : ℝ) ^ 2 / 2 + 2) / s := by ring
    _ < M / s := div_lt_div_of_pos_right (by dsimp only [M]; linarith) hs_pos
    _ ≤ ε := (div_le_iff₀ hs_pos).mpr (by rwa [div_le_iff₀ hε, mul_comm] at hsM_ge)

/-- Locally uniform convergence of `nearCriticalDrift lam` to `aldousDrift lam` on `ℝ≥0`. -/
theorem tendstoLocallyUniformly_nearCriticalDrift (lam : ℝ) :
    TendstoLocallyUniformly (fun n t ↦ nearCriticalDrift lam n t)
      (SkorokhodSpace.ofContinuous (aldousDrift lam)) atTop := by
  rw [SkorokhodSpace.tendstoLocallyUniformly_iff_forall_Iic]
  intro T ε hε
  filter_upwards [eventually_abs_nearCriticalDrift_sub_lt lam T hε] with n hn t ht
  simpa only [Real.dist_eq, SkorokhodSpace.ofContinuous_apply] using hn t ht

/-- Locally uniform convergence of `nearCriticalTimeChange lam` to `id` on `ℝ≥0`. -/
theorem tendstoLocallyUniformly_nearCriticalTimeChange (lam : ℝ) :
    TendstoLocallyUniformly (nearCriticalTimeChange lam) id atTop := by
  rw [SkorokhodSpace.tendstoLocallyUniformly_iff_forall_Iic]
  intro T ε hε
  filter_upwards [eventually_abs_nearCriticalTimeChange_sub_lt lam T hε] with n hn t ht
  simpa only [NNReal.dist_eq, id_eq] using hn t ht

/-! ### 3. Proposition `prop:aldous`: Near-Critical Functional Limit -/

private noncomputable def walkToSkorokhod (n : ℕ) (S : ℕ → ℤ) : SkorokhodSpace ℝ :=
  ⟨fun t ↦ (n : ℝ) ^ (-(1 : ℝ) / 3) * (S ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊ : ℝ),
    isCadlag_floor_comp n (fun k ↦ (n : ℝ) ^ (-(1 : ℝ) / 3) * (S k : ℝ))⟩

private lemma measurable_walkToSkorokhod (n : ℕ) : Measurable (walkToSkorokhod n) :=
  SkorokhodSpace.measurable_iff_eval.mpr fun t ↦ measurable_const.mul
    ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_pi_apply ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊))

private lemma walkToSkorokhod_poisson_eq (lam : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    walkToSkorokhod n
      (fun k ↦ (stdPoissonProcess (lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k) ω : ℤ) -
        (k : ℤ)) =
      (stdPoissonScaledCadlag ((n : ℝ) ^ ((2 : ℝ) / 3)) ω).compTimeChange
        (nearCriticalTimeChange lam n)
        (monotone_nearCriticalTimeChange lam n)
        (isRightContinuous_nearCriticalTimeChange lam n) +
      nearCriticalDrift lam n := by
  ext t
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [walkToSkorokhod, stdPoissonScaledCadlag_apply, nearCriticalDrift_apply,
      Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0),
      Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
  · obtain ⟨hs_pos, hs2, _, _, hsqrt, hneg⟩ := cubeRoot_identities hn_pos
    set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    set k : ℕ := ⌊(n : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ)⌋₊
    set r : ℝ≥0 := lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k
    have ha_pos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [← hs2]; positivity
    have hmul : (n : ℝ) ^ ((2 : ℝ) / 3) * (nearCriticalTimeChange lam n t : ℝ) = (r : ℝ) := by
      rw [nearCriticalTimeChange, Real.coe_toNNReal _ (by positivity),
        mul_div_cancel₀ _ ha_pos.ne']
    have harg : Real.toNNReal ((n : ℝ) ^ ((2 : ℝ) / 3) *
        (nearCriticalTimeChange lam n t : ℝ)) = r := by rw [hmul, Real.toNNReal_coe]
    rw [SkorokhodSpace.add_apply, SkorokhodSpace.compTimeChange_apply,
      stdPoissonScaledCadlag_apply, nearCriticalDrift_apply, harg, hmul, hsqrt]
    change (n : ℝ) ^ (-(1 : ℝ) / 3) * (((stdPoissonProcess r ω : ℤ) - (k : ℤ) : ℤ) : ℝ) =
      ((stdPoissonProcess r ω : ℝ) - (r : ℝ)) / s + ((r : ℝ) - (k : ℝ)) / s
    rw [hneg]; push_cast; field_simp [hs_pos.ne']; ring

/-- **Proposition `prop:aldous` (`PoissonER.tex`, lines 273–278)**: for any fixed `lam : ℝ` and
near-critical edge probabilities `p_n = 1/n + lam / n^(4/3)` (`nearCriticalProb lam n`), the
rescaled Lukasiewicz walk `t ↦ n^(-1/3) S^(n)_{⌊n^(2/3) t⌋}` of `G_{Poi}(n, p_n)` converges in
distribution in `SkorokhodSpace ℝ` to `t ↦ B_t + lam * t - t^2 / 2`. -/
theorem prop_aldous_near_critical (lam : ℝ) :
    TendstoInDistribution (fun n g ↦ rescaledNearCriticalWalk n g) atTop
      (SkorokhodSpace.ofContinuous ∘ aldousLimitPath lam)
      (fun n ↦ poissonErdosRenyi (n : ℝ≥0) (nearCriticalProb lam n))
      stdWienerInfinitePi := by
  have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (2 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have hpois := SkorokhodSpace.tendstoInDistribution_comp_timeChange_add
    (tendstoInDistribution_stdPoissonScaledCadlag ha)
    (monotone_nearCriticalTimeChange lam) (isRightContinuous_nearCriticalTimeChange lam)
    (tendstoLocallyUniformly_nearCriticalTimeChange lam)
    (tendstoLocallyUniformly_nearCriticalDrift lam)
  have hlim_eq :
      (fun ω' ↦ SkorokhodSpace.ofContinuous (gluedWienerPath ω' + aldousDrift lam)) =
        SkorokhodSpace.ofContinuous ∘ aldousLimitPath lam := rfl
  rw [hlim_eq] at hpois
  have hid (n : ℕ) :
      IdentDistrib (rescaledNearCriticalWalk n)
        (fun ω ↦ (stdPoissonScaledCadlag ((n : ℝ) ^ ((2 : ℝ) / 3)) ω).compTimeChange
          (nearCriticalTimeChange lam n) (monotone_nearCriticalTimeChange lam n)
          (isRightContinuous_nearCriticalTimeChange lam n) + nearCriticalDrift lam n)
        (poissonErdosRenyi (n : ℝ≥0) (nearCriticalProb lam n)) stdExpSpace := by
    have hwalk := (identDistrib_lukasiewiczWalk_of_poissonProcess
      measurable_stdPoissonProcess hasIndepIncrements_stdPoissonProcess
      (fun _ _ hst ↦ hasLaw_sub_stdPoissonProcess hst)
      (funext stdPoissonProcess_zero) monotone_stdPoissonProcess
      (n : ℝ≥0) (nearCriticalProb lam n)).comp (measurable_walkToSkorokhod n)
    have hR : (walkToSkorokhod n ∘ fun ω k ↦
          (stdPoissonProcess (lukaRate (n : ℝ≥0) (nearCriticalProb lam n) k) ω : ℤ) - (k : ℤ)) =
        fun ω ↦ (stdPoissonScaledCadlag ((n : ℝ) ^ ((2 : ℝ) / 3)) ω).compTimeChange
          (nearCriticalTimeChange lam n) (monotone_nearCriticalTimeChange lam n)
          (isRightContinuous_nearCriticalTimeChange lam n) + nearCriticalDrift lam n :=
      funext fun ω ↦ walkToSkorokhod_poisson_eq lam n ω
    rwa [show (walkToSkorokhod n ∘ fun g k ↦ lukasiewiczWalk g k) =
      rescaledNearCriticalWalk n from rfl, hR] at hwalk
  exact ⟨fun n ↦ (measurable_rescaledNearCriticalWalk n).aemeasurable,
    hpois.aemeasurable_limit,
    hpois.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective (by
      exact (hid n).map_eq.symm)⟩

end Papers.arxiv_2211_01828
