module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2203_11696.BasicModel
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Asymptotic Perturbation Expansion for the Basic Extremum Seeking Riccati ODE

This module formalizes the existence, uniqueness, and 5th-order small-dither ($\epsilon \to 0^+$)
reciprocal perturbation expansion for solutions of the full noiseless Riccati ODE (Eq. (7),
) of the basic quadratic extremum seeking loop from Metsch, Neuhauser, Jouffroy,
Laleg-Kirati, and Reger, *Accelerating Extremum Seeking Convergence by Richardson Extrapolation
Methods* (`arXiv:2203.11696v1`), proved under standard Lean axioms. The $\mathcal{O}(\epsilon^3)$
and $\mathcal{O}(\epsilon^2)$ extraction error theorems (Proposition III.1, )
are proved downstream in `Papers.arxiv_2203_11696.BasicExtractionAsymptotics` and
`Papers.arxiv_2203_11696.BasicNoisyExtraction`.

## Main declarations

- `Papers.arxiv_2203_11696.basic_riccati_unique_on` and
  `Papers.arxiv_2203_11696.basic_riccati_exists_unique_small_eps`: existence, uniqueness,
  sign preservation ($y_0 (x_\epsilon(s) - L) > 0$), and reciprocal box bounds for solutions to
  `IsBasicRiccatiSolOn` on any finite horizon $[0, T_{\max}]$ for sufficiently small
  $\epsilon > 0$ when $y_0 > 0$ or $-\frac{\omega}{2b} < y_0 < 0$.
- `Papers.arxiv_2203_11696.basicZ0`, `basicBernoulliZ`, `basicZ1`, `basicZB2`, `basicW2`,
  `basicW3`, `basicW4`: zeroth-order and higher-order reciprocal perturbation terms around the
  first-order Bernoulli reciprocal $z_B(\epsilon, s) = \varphi_\epsilon(s) / x_{0,\epsilon}(s)$,
  together with exact period-difference identities ($\Delta z_1 = bT(c_0 + b/\omega)$,
  $\Delta^2 z_{B2} = bT \Delta z_1$, $\Delta w_2 = 0$, $\Delta^2 w_3 = 0$, $\Delta^3 w_4 = 0$).
- `Papers.arxiv_2203_11696.basicBernoulliZ_expansion_bound` and
  `Papers.arxiv_2203_11696.basic_riccati_inv_expansion`: uniform $\mathcal{O}(\epsilon^3)$
  Bernoulli expansion and uniform $\mathcal{O}(\epsilon^5)$ Grönwall remainder bound for
  $z_\epsilon(s) = (x_\epsilon(s) - L)^{-1}$ on $[0, T_{\max}]$.

## Source correspondence
- Section III.A, Equation (7) and Proposition III.1:
  `basic_riccati_exists_unique_small_eps`, `basicBernoulliZ_expansion_bound`,
  `basic_riccati_inv_expansion`.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Existence, Uniqueness, and Reciprocal Bounds for the Full Riccati ODE -/

private theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' Tmax s : ℝ}
    (h : HasDerivWithinAt f f' (Set.Icc 0 Tmax) s) (hs : s ∈ Set.Ico 0 Tmax) :
    HasDerivWithinAt f f' (Set.Ici s) s := by
  refine h.mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) (fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)

/-- Uniqueness of solutions to the noiseless basic extremum seeking Riccati ODE (7) on
$[0, T_{\max}]$: any two solutions of `IsBasicRiccatiSolOn b L ε ω Tmax` with the same initial
value at $t = 0$ coincide on $[0, T_{\max}]$. -/
theorem basic_riccati_unique_on {b L ε ω Tmax : ℝ} {x x' : ℝ → ℝ}
    (hx : IsBasicRiccatiSolOn b L ε ω Tmax x) (hx' : IsBasicRiccatiSolOn b L ε ω Tmax x')
    (h0 : x' 0 = x 0) :
    Set.EqOn x' x (Set.Icc 0 Tmax) := by
  by_cases hT : Tmax < 0
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.mpr hT)
  push Not at hT
  have hcomp : IsCompact (Set.Icc (0 : ℝ) Tmax) := isCompact_Icc
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn
    (hx.continuousOn.sub continuousOn_const)
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn
    (hx'.continuousOn.sub continuousOn_const)
  let R : ℝ := max (max M1 M2) 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  let v : ℝ → ℝ → ℝ := fun s X ↦ -(b * (X - L + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s))
  let K : NNReal := ⟨|b| * (2 * R + 2 * |ε|), by positivity⟩
  have hv_lip : ∀ s ∈ Set.Ico (0 : ℝ) Tmax, LipschitzOnWith K (v s) (Metric.closedBall L R) := by
    intro s _
    refine LipschitzOnWith.of_dist_le_mul (fun X hX Y hY ↦ ?_)
    rw [Metric.mem_closedBall, Real.dist_eq] at hX hY
    rw [Real.dist_eq, Real.dist_eq]
    have hdiff : v s X - v s Y =
        -(b * Real.sin (ω * s)) * ((X - L) + (Y - L) + 2 * ε * Real.sin (ω * s)) * (X - Y) := by
      dsimp [v]; ring
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_mul]
    have hsin : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : |b| * |Real.sin (ω * s)| ≤ |b| := by
      nlinarith [abs_nonneg b]
    have h2 : |(X - L) + (Y - L) + 2 * ε * Real.sin (ω * s)| ≤ 2 * R + 2 * |ε| := by
      calc |(X - L) + (Y - L) + 2 * ε * Real.sin (ω * s)|
        _ ≤ |(X - L) + (Y - L)| + |2 * ε * Real.sin (ω * s)| := abs_add_le _ _
        _ ≤ (|X - L| + |Y - L|) + 2 * |ε| * |Real.sin (ω * s)| := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ (R + R) + 2 * |ε| * 1 := by gcongr
        _ = 2 * R + 2 * |ε| := by ring
    have hprod : |b| * |Real.sin (ω * s)| *
        |(X - L) + (Y - L) + 2 * ε * Real.sin (ω * s)| ≤ (K : ℝ) := by
      dsimp only [K, NNReal.coe_mk]
      exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg b)
    exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  have hmem_x : ∀ s ∈ Set.Ico (0 : ℝ) Tmax, x s ∈ Metric.closedBall L R := fun s hs ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h := hM1 s (Set.Ico_subset_Icc_self hs)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left M1 M2).trans (le_max_left _ _))
  have hmem_x' : ∀ s ∈ Set.Ico (0 : ℝ) Tmax, x' s ∈ Metric.closedBall L R := fun s hs ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq]
    have h := hM2 s (Set.Ico_subset_Icc_self hs)
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right M1 M2).trans (le_max_left _ _))
  exact ODE_solution_unique_of_mem_Icc_right hv_lip hx'.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc
      (hx'.hasDerivWithinAt s (Set.Ico_subset_Icc_self hs)) hs)
    hmem_x' hx.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc
      (hx.hasDerivWithinAt s (Set.Ico_subset_Icc_self hs)) hs)
    hmem_x h0

/-- Leading zeroth-order reciprocal trajectory $z_0(s) = c_0 + \frac{b}{\omega}(1 - \cos(\omega s))$
solving $\dot{z}_0(s) = b\sin(\omega s)$ with $z_0(0) = c_0$. -/
noncomputable def basicZ0 (b ω c₀ s : ℝ) : ℝ :=
  c₀ + b / ω * (1 - Real.cos (ω * s))

/-- Unfolding lemma for `basicZ0`. -/
theorem basicZ0_def (b ω c₀ s : ℝ) :
    basicZ0 b ω c₀ s = c₀ + b / ω * (1 - Real.cos (ω * s)) := by rfl

/-- At $s = 0$, $z_0(0) = c_0$. -/
@[simp]
theorem basicZ0_zero (b ω c₀ : ℝ) : basicZ0 b ω c₀ 0 = c₀ := by
  rw [basicZ0_def]; simp

/-- Derivative of `basicZ0`: $\dot{z}_0(s) = b\sin(\omega s)$ for $\omega \neq 0$. -/
theorem hasDerivAt_basicZ0 (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    HasDerivAt (basicZ0 b ω c₀) (b * Real.sin (ω * s)) s := by
  have hfun : basicZ0 b ω c₀ = fun u ↦ c₀ + b / ω * (1 - Real.cos (ω * u)) :=
    funext (basicZ0_def b ω c₀)
  rw [hfun]
  have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by
    simpa using (hasDerivAt_id s).const_mul ω
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.cos (ω * u)) (-Real.sin (ω * s) * ω) s :=
    (Real.hasDerivAt_cos (ω * s)).comp s h1
  have h3 : HasDerivAt (fun u : ℝ ↦ c₀ + b / ω * (1 - Real.cos (ω * u)))
      (b / ω * (0 - -Real.sin (ω * s) * ω)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub h2).const_mul (b / ω) |>.const_add c₀
  convert h3 using 1; field_simp; ring

/-- `basicZ0` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicZ0 (b ω c₀ : ℝ) : Continuous (basicZ0 b ω c₀) := by
  have hfun : basicZ0 b ω c₀ = fun u ↦ c₀ + b / ω * (1 - Real.cos (ω * u)) :=
    funext (basicZ0_def b ω c₀)
  rw [hfun]; fun_prop

/-- `basicZ0` is $T$-periodic with $T = 2\pi/\omega$. -/
theorem basicZ0_add_period (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    basicZ0 b ω c₀ (s + 2 * Real.pi / ω) = basicZ0 b ω c₀ s := by
  rw [basicZ0_def, basicZ0_def]
  have harg : ω * (s + 2 * Real.pi / ω) = ω * s + 2 * Real.pi := by field_simp
  rw [harg, Real.cos_add_two_pi]

/-- Bounds $c_0 \le z_0(s) \le c_0 + \frac{2b}{\omega}$ when $b, \omega > 0$. -/
theorem basicZ0_bounds {b ω : ℝ} (hb : 0 < b) (hω : 0 < ω) (c₀ s : ℝ) :
    c₀ ≤ basicZ0 b ω c₀ s ∧ basicZ0 b ω c₀ s ≤ c₀ + 2 * b / ω := by
  rw [basicZ0_def]
  have hbw : 0 < b / ω := div_pos hb hω
  have h1 := Real.neg_one_le_cos (ω * s)
  have h2 := Real.cos_le_one (ω * s)
  constructor <;> nlinarith [show 2 * b / ω = b / ω * 2 by ring]

private theorem basicZ0_signed_bounds {b ω y₀ : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 * b / ω|
    0 < m_z ∧ c₀ ≠ 0 ∧
      ∀ s : ℝ, m_z ≤ |basicZ0 b ω c₀ s| ∧ |basicZ0 b ω c₀ s| ≤ |c₀| + 2 * b / ω ∧
        0 < c₀ * basicZ0 b ω c₀ s := by
  intro c₀ m_z
  have hbw : 0 < 2 * b / ω := by positivity
  have hc₀_sign : 0 < c₀ ∨ c₀ + 2 * b / ω < 0 := by
    rcases hy₀ with hy_pos | ⟨hy_lo, hy_neg⟩
    · exact Or.inl (inv_pos.mpr hy_pos)
    · refine Or.inr ?_
      have hpos : 0 < -y₀ := neg_pos.mpr hy_neg
      have hlt : (ω / (2 * b))⁻¹ < (-y₀)⁻¹ := inv_strictAnti₀ hpos (by linarith)
      rw [inv_div, inv_neg] at hlt
      change 2 * b / ω < -c₀ at hlt
      linarith
  have hc₀_ne : c₀ ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
  have hsum_ne : c₀ + 2 * b / ω ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
  refine ⟨lt_min (abs_pos.mpr hc₀_ne) (abs_pos.mpr hsum_ne), hc₀_ne, fun s ↦ ?_⟩
  obtain ⟨hz_lo, hz_hi⟩ := basicZ0_bounds hb hω c₀ s
  rcases hc₀_sign with hc₀_pos | hc₀_hi
  · have hz0_pos : 0 < basicZ0 b ω c₀ s := by linarith
    refine ⟨(min_le_left _ _).trans ?_, ?_, mul_pos hc₀_pos hz0_pos⟩
    · rw [abs_of_pos hc₀_pos, abs_of_pos hz0_pos]; exact hz_lo
    · rw [abs_of_pos hz0_pos, abs_of_pos hc₀_pos]; exact hz_hi
  · have hc₀_neg : c₀ < 0 := by linarith
    have hz0_neg : basicZ0 b ω c₀ s < 0 := by linarith
    refine ⟨(min_le_right _ _).trans ?_, ?_, mul_pos_of_neg_of_neg hc₀_neg hz0_neg⟩
    · rw [abs_of_neg hc₀_hi, abs_of_neg hz0_neg]; linarith
    · rw [abs_of_neg hz0_neg, abs_of_neg hc₀_neg]; linarith

/-- Existence, uniqueness, sign preservation, and reciprocal box bounds for the full noiseless
Riccati ODE (7) on $[0, T_{\max}]$ for all sufficiently small $\epsilon > 0$, covering both
non-crossing initial regimes $y_0 > 0$ and $-\frac{\omega}{2b} < y_0 < 0$. -/
theorem basic_riccati_exists_unique_small_eps {b ω y₀ Tmax : ℝ} (L : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0))
    (hT : 0 ≤ Tmax) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 * b / ω|
    let M_z : ℝ := |c₀| + 2 * b / ω + m_z / 2
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω Tmax x ∧
        x 0 = L + y₀ ∧
        (∀ s ∈ Set.Icc 0 Tmax, x s - L ≠ 0 ∧ 0 < y₀ * (x s - L)) ∧
        (∀ s ∈ Set.Icc 0 Tmax,
          m_z / 2 ≤ |(x s - L)⁻¹| ∧ |(x s - L)⁻¹| ≤ M_z) ∧
        (∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω Tmax x' → x' 0 = L + y₀ →
          Set.EqOn x' x (Set.Icc 0 Tmax)) := by
  intro c₀ m_z M_z
  obtain ⟨hm_z_pos, hc₀_ne, hz0_bounds⟩ := basicZ0_signed_bounds hb hω hy₀
  have hM_pos : 0 < M_z := by positivity
  let C1 : ℝ := 2 * b * M_z + b * M_z ^ 2
  have hC1_pos : 0 < C1 := by positivity
  let ε₀ : ℝ := min 1 (m_z / (2 * C1 * (Tmax + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  obtain ⟨hε_pos, hε_lt⟩ := hε
  have hε_le_one : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  have hε_bound : ε * C1 * Tmax ≤ m_z / 2 := by
    have hle : ε ≤ m_z / (2 * C1 * (Tmax + 1)) := hε_lt.le.trans (min_le_right _ _)
    have hmul : ε * (2 * C1 * (Tmax + 1)) ≤ m_z :=
      (le_div_iff₀ (by positivity)).mp hle
    nlinarith
  let g : ℝ → ℝ → ℝ := fun s u ↦
    ε * b * (1 - Real.cos (2 * ω * s)) * (basicZ0 b ω c₀ s + u) +
      ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (basicZ0 b ω c₀ s + u) ^ 2
  let a : NNReal := ⟨m_z / 2, by positivity⟩
  let L_bnd : NNReal := ⟨ε * C1, by positivity⟩
  let K_lip : NNReal := ⟨2 * ε * b + 2 * ε ^ 2 * b * M_z, by positivity⟩
  have hz0_u_bound : ∀ s : ℝ, ∀ u ∈ Metric.closedBall (0 : ℝ) (a : ℝ),
      |basicZ0 b ω c₀ s + u| ≤ M_z := by
    intro s u hu
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    change |u| ≤ m_z / 2 at hu
    exact (abs_add_le _ _).trans (add_le_add (hz0_bounds s).2.1 hu)
  let t₀ : Set.Icc (0 : ℝ) Tmax := ⟨0, le_rfl, hT⟩
  have hPL : IsPicardLindelof g t₀ 0 a 0 L_bnd K_lip := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s _
      refine LipschitzOnWith.of_dist_le_mul (fun u hu v hv ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : g s u - g s v =
          (ε * b * (1 - Real.cos (2 * ω * s)) +
            ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
              ((basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v))) * (u - v) := by
        dsimp [g]; ring
      rw [hdiff, abs_mul]
      have h1 : |1 - Real.cos (2 * ω * s)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (2 * ω * s),
          Real.cos_le_one (2 * ω * s)]
      have h2 : |Real.sin (ω * s) ^ 3| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have h3 : |(basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v)| ≤ 2 * M_z := by
        calc |(basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v)|
          _ ≤ |basicZ0 b ω c₀ s + u| + |basicZ0 b ω c₀ s + v| := abs_add_le _ _
          _ ≤ M_z + M_z := add_le_add (hz0_u_bound s u hu) (hz0_u_bound s v hv)
          _ = 2 * M_z := by ring
      have hcoeff : |ε * b * (1 - Real.cos (2 * ω * s)) +
          ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
            ((basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v))| ≤ (K_lip : ℝ) := by
        calc |ε * b * (1 - Real.cos (2 * ω * s)) +
              ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
                ((basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v))|
          _ ≤ |ε * b * (1 - Real.cos (2 * ω * s))| +
              |ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
                ((basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v))| := abs_add_le _ _
          _ = ε * b * |1 - Real.cos (2 * ω * s)| +
              ε ^ 2 * b * |Real.sin (ω * s) ^ 3| *
                |(basicZ0 b ω c₀ s + u) + (basicZ0 b ω c₀ s + v)| := by
              simp only [abs_mul, abs_of_pos hε_pos, abs_of_pos hb, abs_pow]
          _ ≤ ε * b * 2 + ε ^ 2 * b * 1 * (2 * M_z) := by gcongr
          _ = (K_lip : ℝ) := by
              change ε * b * 2 + ε ^ 2 * b * 1 * (2 * M_z) = 2 * ε * b + 2 * ε ^ 2 * b * M_z
              ring
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    · intro u _; dsimp [g]; fun_prop
    · intro s _ u hu
      rw [Real.norm_eq_abs]
      have h1 : |1 - Real.cos (2 * ω * s)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (2 * ω * s),
          Real.cos_le_one (2 * ω * s)]
      have h2 : |Real.sin (ω * s) ^ 3| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
      have h3 : |basicZ0 b ω c₀ s + u| ≤ M_z := hz0_u_bound s u hu
      have hsq : |(basicZ0 b ω c₀ s + u) ^ 2| ≤ M_z ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have hεsq : ε ^ 2 ≤ ε := by nlinarith
      calc |g s u|
        _ ≤ |ε * b * (1 - Real.cos (2 * ω * s)) * (basicZ0 b ω c₀ s + u)| +
            |ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (basicZ0 b ω c₀ s + u) ^ 2| := abs_add_le _ _
        _ = ε * b * |1 - Real.cos (2 * ω * s)| * |basicZ0 b ω c₀ s + u| +
            ε ^ 2 * b * |Real.sin (ω * s) ^ 3| * |(basicZ0 b ω c₀ s + u) ^ 2| := by
            simp only [abs_mul, abs_of_pos hε_pos, abs_of_pos hb, abs_pow]
        _ ≤ ε * b * 2 * M_z + ε ^ 2 * b * 1 * M_z ^ 2 := by gcongr
        _ ≤ ε * b * 2 * M_z + ε * b * M_z ^ 2 := by
            have hle : ε ^ 2 * (b * M_z ^ 2) ≤ ε * (b * M_z ^ 2) :=
              mul_le_mul_of_nonneg_right hεsq (by positivity)
            linarith
        _ = (L_bnd : ℝ) := by
            change ε * b * 2 * M_z + ε * b * M_z ^ 2 = ε * C1; dsimp [C1]; ring
    · change (ε * C1) * max (Tmax - (0 : ℝ)) ((0 : ℝ) - 0) ≤ m_z / 2 - 0
      simp only [sub_zero, max_eq_left hT]
      exact hε_bound
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have hu0 : α.compProj 0 = 0 := by
    change α.compProj (t₀ : ℝ) = 0
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hu_cont : ContinuousOn α.compProj (Set.Icc 0 Tmax) := α.continuous_compProj.continuousOn
  have hu_bound : ∀ s ∈ Set.Icc 0 Tmax, |α.compProj s| ≤ m_z / 2 := fun s _ ↦ by
    have hmem := α.compProj_mem_closedBall (t := s) hPL.mul_max_le
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem
  have hu_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt α.compProj (g s (α.compProj s)) (Set.Icc 0 Tmax) s := by
    intro s hs
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      hu_cont (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  let z : ℝ → ℝ := fun s ↦ basicZ0 b ω c₀ s + α.compProj s
  have hz_bounds : ∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |z s| ∧ |z s| ≤ M_z := fun s hs ↦ by
    obtain ⟨hz_lo, hz_hi, _⟩ := hz0_bounds s
    have hu_s : |α.compProj s| ≤ m_z / 2 := hu_bound s hs
    have hzs : z s = basicZ0 b ω c₀ s + α.compProj s := rfl
    rw [hzs]
    refine ⟨?_, (abs_add_le _ _).trans (add_le_add hz_hi hu_s)⟩
    have htri := abs_add_le (basicZ0 b ω c₀ s + α.compProj s) (-α.compProj s)
    rw [show basicZ0 b ω c₀ s + α.compProj s + -α.compProj s = basicZ0 b ω c₀ s by ring,
      abs_neg] at htri
    linarith
  have hz_ne : ∀ s ∈ Set.Icc 0 Tmax, z s ≠ 0 := fun s hs ↦
    abs_pos.mp (by linarith [(hz_bounds s hs).1])
  have hz_sign : ∀ s ∈ Set.Icc 0 Tmax, 0 < c₀ * z s := fun s hs ↦ by
    obtain ⟨hz_lo, _, hcz0⟩ := hz0_bounds s
    have hu_s : |α.compProj s| ≤ m_z / 2 := hu_bound s hs
    have h1 : c₀ * basicZ0 b ω c₀ s = |c₀| * |basicZ0 b ω c₀ s| := by
      rw [← abs_mul, abs_of_pos hcz0]
    have h2 : |c₀| * m_z ≤ |c₀| * |basicZ0 b ω c₀ s| :=
      mul_le_mul_of_nonneg_left hz_lo (abs_nonneg _)
    have h3 : -(c₀ * α.compProj s) ≤ |c₀| * (m_z / 2) := by
      calc -(c₀ * α.compProj s) ≤ |c₀ * α.compProj s| := neg_le_abs _
        _ = |c₀| * |α.compProj s| := abs_mul _ _
        _ ≤ |c₀| * (m_z / 2) := mul_le_mul_of_nonneg_left hu_s (abs_nonneg _)
    have h4 : 0 < |c₀| * (m_z / 2) := mul_pos (abs_pos.mpr hc₀_ne) (by linarith)
    have hzs : z s = basicZ0 b ω c₀ s + α.compProj s := rfl
    rw [hzs, mul_add]; linarith
  have hz_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt z
        (b * Real.sin (ω * s) + ε * b * (1 - Real.cos (2 * ω * s)) * z s +
          ε ^ 2 * b * Real.sin (ω * s) ^ 3 * z s ^ 2) (Set.Icc 0 Tmax) s := fun s hs ↦ by
    have h1 := (hasDerivAt_basicZ0 b hω.ne' c₀ s).hasDerivWithinAt (s := Set.Icc 0 Tmax)
    have h2 := hu_deriv s hs
    convert h1.add h2 using 1; dsimp only [z, g]; ring
  let x : ℝ → ℝ := fun s ↦ L + (z s)⁻¹
  have hx_sol : IsBasicRiccatiSolOn b L ε ω Tmax x := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · refine continuousOn_const.add ?_
      exact (((continuous_basicZ0 b ω c₀).continuousOn.add hu_cont).inv₀ hz_ne)
    · have hinv := (hz_deriv s hs).inv (hz_ne s hs)
      have hadd := hinv.const_add L
      convert hadd using 1
      have hzs : z s ≠ 0 := hz_ne s hs
      have hcos : Real.cos (2 * ω * s) = 1 - 2 * Real.sin (ω * s) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq (ω * s)
        rw [show 2 * ω * s = 2 * (ω * s) by ring, Real.cos_two_mul']; linarith
      dsimp only [x]; rw [hcos]; field_simp; ring
  have hx0 : x 0 = L + y₀ := by
    change L + (basicZ0 b ω c₀ 0 + α.compProj 0)⁻¹ = L + y₀
    rw [basicZ0_zero, hu0, add_zero]; dsimp only [c₀]; rw [inv_inv]
  refine ⟨x, hx_sol, hx0, fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun x' hx' hx'0 ↦ basic_riccati_unique_on hx_sol hx' (hx'0.trans hx0.symm)⟩
  · change (L + (z s)⁻¹) - L ≠ 0 ∧ 0 < y₀ * ((L + (z s)⁻¹) - L)
    rw [add_sub_cancel_left]
    refine ⟨inv_ne_zero (hz_ne s hs), ?_⟩
    have hmul : y₀ * (z s)⁻¹ = (c₀ * z s)⁻¹ := by
      dsimp only [c₀]; rw [mul_inv_rev, inv_inv, mul_comm]
    rw [hmul]; exact inv_pos.mpr (hz_sign s hs)
  · change m_z / 2 ≤ |((L + (z s)⁻¹) - L)⁻¹| ∧ |((L + (z s)⁻¹) - L)⁻¹| ≤ M_z
    rw [add_sub_cancel_left, inv_inv]; exact hz_bounds s hs

/-! ### Part 2: Bernoulli Reciprocal and Higher-Order Perturbation Profiles -/

private theorem gronwallBound_zero_le {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    gronwallBound 0 K B s ≤ B * s * Real.exp (K * s) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
    have hexp_sub : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hB hK)
    have hcancel : B / K * (K * s * Real.exp (K * s)) = B * s * Real.exp (K * s) := by
      field_simp [hK0]
    linarith

private theorem sin_mul_add_period_one {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    Real.sin (ω * (s + 2 * Real.pi / ω)) = Real.sin (ω * s) := by
  have harg : ω * (s + 2 * Real.pi / ω) = ω * s + 2 * Real.pi := by field_simp
  rw [harg, Real.sin_add_two_pi]

private theorem sin_two_mul_add_period {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    Real.sin (2 * ω * (s + 2 * Real.pi / ω)) = Real.sin (2 * ω * s) := by
  have harg : 2 * ω * (s + 2 * Real.pi / ω) = (2 * ω * s + 2 * Real.pi) + 2 * Real.pi := by
    field_simp; ring
  rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]

private theorem sin_three_mul_add_period {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    Real.sin (3 * ω * (s + 2 * Real.pi / ω)) = Real.sin (3 * ω * s) := by
  have harg : 3 * ω * (s + 2 * Real.pi / ω) =
      ((3 * ω * s + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi := by
    field_simp; ring
  rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

private theorem cos_mul_add_period {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    Real.cos (ω * (s + 2 * Real.pi / ω)) = Real.cos (ω * s) := by
  have harg : ω * (s + 2 * Real.pi / ω) = ω * s + 2 * Real.pi := by field_simp
  rw [harg, Real.cos_add_two_pi]

private theorem cos_two_mul_add_period {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    Real.cos (2 * ω * (s + 2 * Real.pi / ω)) = Real.cos (2 * ω * s) := by
  have harg : 2 * ω * (s + 2 * Real.pi / ω) = (2 * ω * s + 2 * Real.pi) + 2 * Real.pi := by
    field_simp; ring
  rw [harg, Real.cos_add_two_pi, Real.cos_add_two_pi]

private theorem hasDerivAt_sin_cubed_mul_cos_pow (m : ℕ) {ω : ℝ} (hω : ω ≠ 0) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.cos (ω * t) ^ (m + 3) / (((m : ℝ) + 3) * ω) -
        Real.cos (ω * t) ^ (m + 1) / (((m : ℝ) + 1) * ω))
      (Real.sin (ω * u) ^ 3 * Real.cos (ω * u) ^ m) u := by
  have hcos : ∀ k : ℕ,
      HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t) ^ (k + 1) / (((k : ℝ) + 1) * ω))
        (-Real.cos (ω * u) ^ k * Real.sin (ω * u)) u := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ ↦ ω * t) ω u := by
      simpa using (hasDerivAt_id u).const_mul ω
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t)) (-Real.sin (ω * u) * ω) u :=
      (Real.hasDerivAt_cos (ω * u)).comp u h1
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.cos (ω * t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * Real.cos (ω * u) ^ k * (-Real.sin (ω * u) * ω)) u :=
      h2.pow (k + 1)
    have h4 := h3.div_const (((k : ℝ) + 1) * ω)
    convert h4 using 1
    have hne : ((k : ℝ) + 1) * ω ≠ 0 := mul_ne_zero (by positivity) hω
    push_cast; field_simp
  have hsub := (hcos (m + 2)).sub (hcos m)
  convert hsub using 1
  · ext t; simp only [Pi.sub_apply]; push_cast; ring
  · have hsc : Real.sin (ω * u) ^ 2 + Real.cos (ω * u) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * u)
    have hpow : Real.cos (ω * u) ^ (m + 2) = Real.cos (ω * u) ^ m * Real.cos (ω * u) ^ 2 :=
      pow_add _ m 2
    rw [hpow]
    linear_combination Real.cos (ω * u) ^ m * Real.sin (ω * u) * hsc

private theorem integral_sin_cubed_mul_quad_cos_period (a₀ a₁ a₂ : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (s : ℝ) :
    ∫ u in s..(s + 2 * Real.pi / ω),
      Real.sin (ω * u) ^ 3 * (a₀ + a₁ * Real.cos (ω * u) + a₂ * Real.cos (ω * u) ^ 2) = 0 := by
  let A : ℕ → ℝ → ℝ := fun m t ↦
    Real.cos (ω * t) ^ (m + 3) / (((m : ℝ) + 3) * ω) -
      Real.cos (ω * t) ^ (m + 1) / (((m : ℝ) + 1) * ω)
  let F : ℝ → ℝ := fun t ↦ a₀ * A 0 t + a₁ * A 1 t + a₂ * A 2 t
  let f : ℝ → ℝ := fun u ↦
    Real.sin (ω * u) ^ 3 * (a₀ + a₁ * Real.cos (ω * u) + a₂ * Real.cos (ω * u) ^ 2)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hF_deriv : ∀ u ∈ Set.uIcc s (s + 2 * Real.pi / ω), HasDerivAt F (f u) u := fun u _ ↦ by
    have h0 := (hasDerivAt_sin_cubed_mul_cos_pow 0 hω u).const_mul a₀
    have h1 := (hasDerivAt_sin_cubed_mul_cos_pow 1 hω u).const_mul a₁
    have h2 := (hasDerivAt_sin_cubed_mul_cos_pow 2 hω u).const_mul a₂
    convert (h0.add h1).add h2 using 1
    dsimp [f]; simp only [pow_zero, pow_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hf_cont.intervalIntegrable _ _)]
  have hA_per : ∀ m : ℕ, A m (s + 2 * Real.pi / ω) = A m s := fun m ↦ by
    dsimp [A]; rw [cos_mul_add_period hω s]
  dsimp [F]; rw [hA_per 0, hA_per 1, hA_per 2, sub_self]

/-- The first-order Bernoulli reciprocal trajectory
$z_B(\epsilon, s) = \varphi_\epsilon(s) / x_{0,\epsilon}(s)$ solving
$\dot{z}_B = b\sin(\omega s) + \epsilon b(1 - \cos(2\omega s)) z_B$
with $z_B(\epsilon, 0) = c_0$. -/
noncomputable def basicBernoulliZ (ε b ω c₀ s : ℝ) : ℝ :=
  basicDenom ε b ω c₀ s / basicIntFactor ε b ω s

/-- Unfolding lemma for `basicBernoulliZ`. -/
theorem basicBernoulliZ_def (ε b ω c₀ s : ℝ) :
    basicBernoulliZ ε b ω c₀ s = basicDenom ε b ω c₀ s / basicIntFactor ε b ω s := by rfl

/-- At $s = 0$, $z_B(\epsilon, 0) = c_0$. -/
@[simp]
theorem basicBernoulliZ_zero (ε b ω c₀ : ℝ) : basicBernoulliZ ε b ω c₀ 0 = c₀ := by
  rw [basicBernoulliZ_def, basicDenom_zero, basicIntFactor_zero, div_one]

/-- `basicBernoulliZ` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicBernoulliZ (ε b ω c₀ : ℝ) : Continuous (basicBernoulliZ ε b ω c₀) := by
  have hfun : basicBernoulliZ ε b ω c₀ = fun s ↦ basicDenom ε b ω c₀ s / basicIntFactor ε b ω s :=
    funext (basicBernoulliZ_def ε b ω c₀)
  rw [hfun]
  have hden_cont : Continuous (basicDenom ε b ω c₀) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_basicDenom ε b ω c₀ s).continuousAt
  exact hden_cont.div (continuous_basicIntFactor ε b ω) (basicIntFactor_ne_zero ε b ω)

/-- Derivative of `basicBernoulliZ`:
$\dot{z}_B(\epsilon, s) = b\sin(\omega s) + \epsilon b(1 - \cos(2\omega s)) z_B(\epsilon, s)$
for $\omega \neq 0$. -/
theorem hasDerivAt_basicBernoulliZ (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    HasDerivAt (basicBernoulliZ ε b ω c₀)
      (b * Real.sin (ω * s) + ε * b * (1 - Real.cos (2 * ω * s)) * basicBernoulliZ ε b ω c₀ s)
      s := by
  have hfun : basicBernoulliZ ε b ω c₀ = fun u ↦ basicDenom ε b ω c₀ u / basicIntFactor ε b ω u :=
    funext (basicBernoulliZ_def ε b ω c₀)
  rw [hfun]
  have hdiv := (hasDerivAt_basicDenom ε b ω c₀ s).div (hasDerivAt_basicIntFactor ε b hω s)
    (basicIntFactor_ne_zero ε b ω s)
  convert hdiv using 1
  have hx0 : basicIntFactor ε b ω s ≠ 0 := basicIntFactor_ne_zero ε b ω s
  rw [← hfun, basicBernoulliZ_def]; field_simp; ring

/-- Multi-period representation of `basicBernoulliZ`:
$z_B\left(\epsilon, t + n\frac{2\pi}{\omega}\right) =
\theta^{-n} \frac{\tilde{C}}{x_0(t)} + \frac{X(t)}{x_0(t)}$. -/
theorem basicBernoulliZ_add_nat_mul_period (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (hθ : basicTheta ε b ω ≠ 1) (c₀ t : ℝ) (n : ℕ) :
    basicBernoulliZ ε b ω c₀ (t + (n : ℝ) * (2 * Real.pi / ω)) =
      (basicTheta ε b ω)⁻¹ ^ n * (basicTildeC ε b ω c₀ / basicIntFactor ε b ω t) +
        basicScaledPart ε b ω c₀ t / basicIntFactor ε b ω t := by
  rw [basicBernoulliZ_def, basicDenom_add_nat_mul_period ε b hω hθ c₀ t n,
    basicIntFactor_add_nat_mul_period ε b hω t n]
  have hθ0 : basicTheta ε b ω ≠ 0 := basicTheta_ne_zero ε b ω
  have hx0 : basicIntFactor ε b ω t ≠ 0 := basicIntFactor_ne_zero ε b ω t
  rw [inv_pow]; field_simp

/-- Exact period-difference geometric progression for `basicBernoulliZ`:
for $T = \frac{2\pi}{\omega}$ and $\theta = e^{-\epsilon b T} \neq 1$,
$\Delta_0 z_B - \theta \Delta_1 z_B = 0$, $\Delta_1 z_B = \theta^{-1} \Delta_0 z_B$, and
$\Delta_2 z_B = \theta^{-2} \Delta_0 z_B$. -/
theorem basicBernoulliZ_diff_rel (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (hθ : basicTheta ε b ω ≠ 1) (c₀ t : ℝ) :
    let T : ℝ := 2 * Real.pi / ω
    let θ : ℝ := basicTheta ε b ω
    let d₀ : ℝ := basicBernoulliZ ε b ω c₀ (t + T) - basicBernoulliZ ε b ω c₀ t
    let d₁ : ℝ := basicBernoulliZ ε b ω c₀ (t + 2 * T) - basicBernoulliZ ε b ω c₀ (t + T)
    let d₂ : ℝ := basicBernoulliZ ε b ω c₀ (t + 3 * T) - basicBernoulliZ ε b ω c₀ (t + 2 * T)
    d₀ - θ * d₁ = 0 ∧ d₁ = θ⁻¹ * d₀ ∧ d₂ = (θ⁻¹) ^ 2 * d₀ := by
  intro T θ d₀ d₁ d₂
  have h0 : basicBernoulliZ ε b ω c₀ t =
      basicTildeC ε b ω c₀ / basicIntFactor ε b ω t +
        basicScaledPart ε b ω c₀ t / basicIntFactor ε b ω t := by
    simpa [T] using basicBernoulliZ_add_nat_mul_period ε b hω hθ c₀ t 0
  have h1 : basicBernoulliZ ε b ω c₀ (t + T) =
      θ⁻¹ * (basicTildeC ε b ω c₀ / basicIntFactor ε b ω t) +
        basicScaledPart ε b ω c₀ t / basicIntFactor ε b ω t := by
    simpa [T, θ] using basicBernoulliZ_add_nat_mul_period ε b hω hθ c₀ t 1
  have h2 : basicBernoulliZ ε b ω c₀ (t + 2 * T) =
      (θ⁻¹) ^ 2 * (basicTildeC ε b ω c₀ / basicIntFactor ε b ω t) +
        basicScaledPart ε b ω c₀ t / basicIntFactor ε b ω t := by
    have h := basicBernoulliZ_add_nat_mul_period ε b hω hθ c₀ t 2
    push_cast at h; exact h
  have h3 : basicBernoulliZ ε b ω c₀ (t + 3 * T) =
      (θ⁻¹) ^ 3 * (basicTildeC ε b ω c₀ / basicIntFactor ε b ω t) +
        basicScaledPart ε b ω c₀ t / basicIntFactor ε b ω t := by
    have h := basicBernoulliZ_add_nat_mul_period ε b hω hθ c₀ t 3
    push_cast at h; exact h
  have hθ0 : θ ≠ 0 := basicTheta_ne_zero ε b ω
  dsimp only [d₀, d₁, d₂]
  rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- First-order Bernoulli perturbation profile $z_1(s) = \int_0^s b(1 - \cos(2\omega u)) z_0(u)\,du$
solving $\dot{z}_1(s) = b(1 - \cos(2\omega s)) z_0(s)$ with $z_1(0) = 0$. -/
noncomputable def basicZ1 (b ω c₀ s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, b * (1 - Real.cos (2 * ω * u)) * basicZ0 b ω c₀ u

/-- Unfolding lemma for `basicZ1`. -/
theorem basicZ1_def (b ω c₀ s : ℝ) :
    basicZ1 b ω c₀ s = ∫ u in (0 : ℝ)..s, b * (1 - Real.cos (2 * ω * u)) * basicZ0 b ω c₀ u := by
  rfl

/-- At $s = 0$, $z_1(0) = 0$. -/
@[simp]
theorem basicZ1_zero (b ω c₀ : ℝ) : basicZ1 b ω c₀ 0 = 0 := by
  rw [basicZ1_def, intervalIntegral.integral_same]

/-- Derivative of `basicZ1`: $\dot{z}_1(s) = b(1 - \cos(2\omega s)) z_0(s)$. -/
theorem hasDerivAt_basicZ1 (b ω c₀ s : ℝ) :
    HasDerivAt (basicZ1 b ω c₀) (b * (1 - Real.cos (2 * ω * s)) * basicZ0 b ω c₀ s) s := by
  let f : ℝ → ℝ := fun u ↦ b * (1 - Real.cos (2 * ω * u)) * basicZ0 b ω c₀ u
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt
  have hfun : basicZ1 b ω c₀ = fun t ↦ ∫ u in (0 : ℝ)..t, f u := funext (basicZ1_def b ω c₀)
  rwa [hfun]

/-- `basicZ1` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicZ1 (b ω c₀ : ℝ) : Continuous (basicZ1 b ω c₀) :=
  continuous_iff_continuousAt.mpr (fun s ↦ (hasDerivAt_basicZ1 b ω c₀ s).continuousAt)

/-- Constant one-period increment of `basicZ1`: for $T = \frac{2\pi}{\omega}$ ($\omega \neq 0$),
$z_1(s + T) - z_1(s) = b T \left(c_0 + \frac{b}{\omega}\right)$. -/
theorem basicZ1_add_period (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    basicZ1 b ω c₀ (s + 2 * Real.pi / ω) - basicZ1 b ω c₀ s =
      b * (2 * Real.pi / ω) * (c₀ + b / ω) := by
  let T : ℝ := 2 * Real.pi / ω
  let F : ℝ → ℝ := fun u ↦
    b * (c₀ + b / ω) * u - b * (c₀ + b / ω) / (2 * ω) * Real.sin (2 * ω * u) -
      b ^ 2 / (2 * ω ^ 2) * Real.sin (ω * u) + b ^ 2 / (6 * ω ^ 2) * Real.sin (3 * ω * u)
  let f : ℝ → ℝ := fun u ↦ b * (1 - Real.cos (2 * ω * u)) * basicZ0 b ω c₀ u
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hF_deriv : ∀ u ∈ Set.uIcc s (s + T), HasDerivAt F (f u) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ b * (c₀ + b / ω) * t) (b * (c₀ + b / ω)) u := by
      simpa using (hasDerivAt_id u).const_mul (b * (c₀ + b / ω))
    have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * t))
        (Real.cos (2 * ω * u) * (2 * ω)) u :=
      (Real.hasDerivAt_sin (2 * ω * u)).comp u (by simpa using (hasDerivAt_id u).const_mul (2 * ω))
    have hsin1 : HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t)) (Real.cos (ω * u) * ω) u :=
      (Real.hasDerivAt_sin (ω * u)).comp u (by simpa using (hasDerivAt_id u).const_mul ω)
    have hsin3 : HasDerivAt (fun t : ℝ ↦ Real.sin (3 * ω * t))
        (Real.cos (3 * ω * u) * (3 * ω)) u :=
      (Real.hasDerivAt_sin (3 * ω * u)).comp u (by simpa using (hasDerivAt_id u).const_mul (3 * ω))
    have hcomb := ((hlin.sub (hsin2.const_mul (b * (c₀ + b / ω) / (2 * ω)))).sub
      (hsin1.const_mul (b ^ 2 / (2 * ω ^ 2)))).add (hsin3.const_mul (b ^ 2 / (6 * ω ^ 2)))
    convert hcomb using 1
    have hcos3 : Real.cos (3 * ω * u) - Real.cos (ω * u) =
        -2 * (1 - Real.cos (2 * ω * u)) * Real.cos (ω * u) := by
      have ha : 3 * ω * u = 2 * (ω * u) + ω * u := by ring
      have hb : 2 * ω * u = 2 * (ω * u) := by ring
      rw [ha, hb, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul']
      have hsc := Real.sin_sq_add_cos_sq (ω * u)
      linear_combination -Real.cos (ω * u) * hsc
    dsimp [f]; rw [basicZ0_def]
    have heq : b ^ 2 / (6 * ω ^ 2) * (Real.cos (3 * ω * u) * (3 * ω)) -
        b ^ 2 / (2 * ω ^ 2) * (Real.cos (ω * u) * ω) =
        b ^ 2 / (2 * ω) * (Real.cos (3 * ω * u) - Real.cos (ω * u)) := by
      field_simp; ring
    have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
    have hterm2 : b * (c₀ + b / ω) / (2 * ω) * (Real.cos (2 * ω * u) * (2 * ω)) =
        b * (c₀ + b / ω) * Real.cos (2 * ω * u) := by
      field_simp
    linear_combination -heq + hterm2 - b ^ 2 / (2 * ω) * hcos3
  have hz1_deriv : ∀ u ∈ Set.uIcc s (s + T), HasDerivAt (basicZ1 b ω c₀) (f u) u :=
    fun u _ ↦ hasDerivAt_basicZ1 b ω c₀ u
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hz1_deriv
    (hf_cont.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hf_cont.intervalIntegrable _ _)
  rw [← h1, h2]
  dsimp [F, T]
  rw [sin_two_mul_add_period hω s, sin_mul_add_period_one hω s, sin_three_mul_add_period hω s]
  ring

/-- Positivity of the one-period increment $z_1(s + T) - z_1(s) > 0$ when $b, \omega, c_0 > 0$. -/
theorem basicZ1_add_period_pos {b ω c₀ : ℝ} (hb : 0 < b) (hω : 0 < ω) (hc₀ : 0 < c₀) (s : ℝ) :
    0 < basicZ1 b ω c₀ (s + 2 * Real.pi / ω) - basicZ1 b ω c₀ s := by
  rw [basicZ1_add_period b hω.ne' c₀ s]; positivity

/-- Second-order Bernoulli perturbation profile
$z_{B2}(s) = \int_0^s b(1 - \cos(2\omega u)) z_1(u)\,du$ solving
$\dot{z}_{B2}(s) = b(1 - \cos(2\omega s)) z_1(s)$ with $z_{B2}(0) = 0$. -/
noncomputable def basicZB2 (b ω c₀ s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, b * (1 - Real.cos (2 * ω * u)) * basicZ1 b ω c₀ u

/-- Unfolding lemma for `basicZB2`. -/
theorem basicZB2_def (b ω c₀ s : ℝ) :
    basicZB2 b ω c₀ s = ∫ u in (0 : ℝ)..s, b * (1 - Real.cos (2 * ω * u)) * basicZ1 b ω c₀ u := by
  rfl

/-- At $s = 0$, $z_{B2}(0) = 0$. -/
@[simp]
theorem basicZB2_zero (b ω c₀ : ℝ) : basicZB2 b ω c₀ 0 = 0 := by
  rw [basicZB2_def, intervalIntegral.integral_same]

/-- Derivative of `basicZB2`: $\dot{z}_{B2}(s) = b(1 - \cos(2\omega s)) z_1(s)$. -/
theorem hasDerivAt_basicZB2 (b ω c₀ s : ℝ) :
    HasDerivAt (basicZB2 b ω c₀) (b * (1 - Real.cos (2 * ω * s)) * basicZ1 b ω c₀ s) s := by
  let f : ℝ → ℝ := fun u ↦ b * (1 - Real.cos (2 * ω * u)) * basicZ1 b ω c₀ u
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt
  have hfun : basicZB2 b ω c₀ = fun t ↦ ∫ u in (0 : ℝ)..t, f u := funext (basicZB2_def b ω c₀)
  rwa [hfun]

/-- `basicZB2` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicZB2 (b ω c₀ : ℝ) : Continuous (basicZB2 b ω c₀) :=
  continuous_iff_continuousAt.mpr (fun s ↦ (hasDerivAt_basicZB2 b ω c₀ s).continuousAt)

/-- Constant second period difference of `basicZB2`:
$z_{B2}(s + 2T) - 2 z_{B2}(s + T) + z_{B2}(s) = (b T) \cdot b T (c_0 + b/\omega)$. -/
theorem basicZB2_second_diff (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    let T : ℝ := 2 * Real.pi / ω
    basicZB2 b ω c₀ (s + 2 * T) - 2 * basicZB2 b ω c₀ (s + T) + basicZB2 b ω c₀ s =
      (b * T) * (b * T * (c₀ + b / ω)) := by
  intro T
  let c₁ : ℝ := b * T * (c₀ + b / ω)
  let g : ℝ → ℝ := fun u ↦ basicZB2 b ω c₀ (u + T) - basicZB2 b ω c₀ u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (b * (1 - Real.cos (2 * ω * u)) * c₁) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ basicZB2 b ω c₀ (t + T))
        ((b * (1 - Real.cos (2 * ω * (u + T))) * basicZ1 b ω c₀ (u + T)) * 1) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_basicZB2 b ω c₀ (u + T)).comp u ((hasDerivAt_id u).add_const T)
    have h2 := hasDerivAt_basicZB2 b ω c₀ u
    convert h1.sub h2 using 1
    rw [mul_one, cos_two_mul_add_period hω u]
    have hdz := basicZ1_add_period b hω c₀ u
    change basicZ1 b ω c₀ (u + T) - basicZ1 b ω c₀ u = c₁ at hdz
    have hz1 : basicZ1 b ω c₀ (u + T) = basicZ1 b ω c₀ u + c₁ := by linarith
    rw [hz1]; ring
  let H : ℝ → ℝ := fun u ↦ (b * u - b / (2 * ω) * Real.sin (2 * ω * u)) * c₁
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (b * (1 - Real.cos (2 * ω * u)) * c₁) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ b * t) b u := by
      simpa using (hasDerivAt_id u).const_mul b
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * ω * t))
        (Real.cos (2 * ω * u) * (2 * ω)) u :=
      (Real.hasDerivAt_sin (2 * ω * u)).comp u (by simpa using (hasDerivAt_id u).const_mul (2 * ω))
    have h3 := (h1.sub (h2.const_mul (b / (2 * ω)))).mul_const c₁
    convert h3 using 1; field_simp
  let φ : ℝ → ℝ := fun u ↦ b * (1 - Real.cos (2 * ω * u)) * c₁
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hg_deriv u) (hφ_cont.intervalIntegrable s (s + T))
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hH_deriv u) (hφ_cont.intervalIntegrable s (s + T))
  have hdiff : g (s + T) - g s = H (s + T) - H s := by rw [← hint1, hint2]
  have hg_eq : g (s + T) - g s =
      basicZB2 b ω c₀ (s + 2 * T) - 2 * basicZB2 b ω c₀ (s + T) + basicZB2 b ω c₀ s := by
    dsimp [g]; rw [show s + T + T = s + 2 * T by ring]; ring
  have hH_eq : H (s + T) - H s = (b * T) * c₁ := by
    dsimp [H, T]; rw [sin_two_mul_add_period hω s]; ring
  rw [← hg_eq, hdiff, hH_eq]

/-- Second-order non-Bernoulli perturbation profile
$w_2(s) = \int_0^s b\sin^3(\omega u) z_0(u)^2\,du$ solving
$\dot{w}_2(s) = b\sin^3(\omega s) z_0(s)^2$ with $w_2(0) = 0$. -/
noncomputable def basicW2 (b ω c₀ s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, b * Real.sin (ω * u) ^ 3 * (basicZ0 b ω c₀ u) ^ 2

/-- Unfolding lemma for `basicW2`. -/
theorem basicW2_def (b ω c₀ s : ℝ) :
    basicW2 b ω c₀ s = ∫ u in (0 : ℝ)..s, b * Real.sin (ω * u) ^ 3 * (basicZ0 b ω c₀ u) ^ 2 := by
  rfl

/-- At $s = 0$, $w_2(0) = 0$. -/
@[simp]
theorem basicW2_zero (b ω c₀ : ℝ) : basicW2 b ω c₀ 0 = 0 := by
  rw [basicW2_def, intervalIntegral.integral_same]

/-- Derivative of `basicW2`: $\dot{w}_2(s) = b\sin^3(\omega s) z_0(s)^2$. -/
theorem hasDerivAt_basicW2 (b ω c₀ s : ℝ) :
    HasDerivAt (basicW2 b ω c₀) (b * Real.sin (ω * s) ^ 3 * (basicZ0 b ω c₀ s) ^ 2) s := by
  let f : ℝ → ℝ := fun u ↦ b * Real.sin (ω * u) ^ 3 * (basicZ0 b ω c₀ u) ^ 2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt
  have hfun : basicW2 b ω c₀ = fun t ↦ ∫ u in (0 : ℝ)..t, f u := funext (basicW2_def b ω c₀)
  rwa [hfun]

/-- `basicW2` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicW2 (b ω c₀ : ℝ) : Continuous (basicW2 b ω c₀) :=
  continuous_iff_continuousAt.mpr (fun s ↦ (hasDerivAt_basicW2 b ω c₀ s).continuousAt)

/-- Periodicity of `basicW2`: $w_2(s + T) = w_2(s)$ for $T = \frac{2\pi}{\omega}$
($\omega \neq 0$). -/
theorem basicW2_add_period (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    basicW2 b ω c₀ (s + 2 * Real.pi / ω) = basicW2 b ω c₀ s := by
  let T : ℝ := 2 * Real.pi / ω
  have hf_cont : Continuous (fun u ↦ b * Real.sin (ω * u) ^ 3 * (basicZ0 b ω c₀ u) ^ 2) := by
    fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_basicW2 b ω c₀ u) (hf_cont.intervalIntegrable s (s + T))
  have h2 : (fun u ↦ b * Real.sin (ω * u) ^ 3 * (basicZ0 b ω c₀ u) ^ 2) = fun u ↦
      Real.sin (ω * u) ^ 3 *
        (b * (c₀ + b / ω) ^ 2 + (-2 * b ^ 2 / ω * (c₀ + b / ω)) * Real.cos (ω * u) +
          (b ^ 3 / ω ^ 2) * Real.cos (ω * u) ^ 2) := by
    ext u; rw [basicZ0_def]; ring
  rw [h2, integral_sin_cubed_mul_quad_cos_period _ _ _ hω s] at h1
  linarith

/-- Third-order non-Bernoulli perturbation profile
$w_3(s) = \int_0^s (b(1 - \cos(2\omega u)) w_2(u) +
2 b \sin^3(\omega u) z_0(u) z_1(u))\,du$
solving $\dot{w}_3 = b(1 - \cos(2\omega s)) w_2 + 2 b \sin^3(\omega s) z_0 z_1$
with $w_3(0) = 0$. -/
noncomputable def basicW3 (b ω c₀ s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s,
    (b * (1 - Real.cos (2 * ω * u)) * basicW2 b ω c₀ u +
      2 * b * Real.sin (ω * u) ^ 3 * basicZ0 b ω c₀ u * basicZ1 b ω c₀ u)

/-- Unfolding lemma for `basicW3`. -/
theorem basicW3_def (b ω c₀ s : ℝ) :
    basicW3 b ω c₀ s = ∫ u in (0 : ℝ)..s,
      (b * (1 - Real.cos (2 * ω * u)) * basicW2 b ω c₀ u +
        2 * b * Real.sin (ω * u) ^ 3 * basicZ0 b ω c₀ u * basicZ1 b ω c₀ u) := by rfl

/-- At $s = 0$, $w_3(0) = 0$. -/
@[simp]
theorem basicW3_zero (b ω c₀ : ℝ) : basicW3 b ω c₀ 0 = 0 := by
  rw [basicW3_def, intervalIntegral.integral_same]

/-- Derivative of `basicW3`. -/
theorem hasDerivAt_basicW3 (b ω c₀ s : ℝ) :
    HasDerivAt (basicW3 b ω c₀)
      (b * (1 - Real.cos (2 * ω * s)) * basicW2 b ω c₀ s +
        2 * b * Real.sin (ω * s) ^ 3 * basicZ0 b ω c₀ s * basicZ1 b ω c₀ s) s := by
  let f : ℝ → ℝ := fun u ↦
    b * (1 - Real.cos (2 * ω * u)) * basicW2 b ω c₀ u +
      2 * b * Real.sin (ω * u) ^ 3 * basicZ0 b ω c₀ u * basicZ1 b ω c₀ u
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt
  have hfun : basicW3 b ω c₀ = fun t ↦ ∫ u in (0 : ℝ)..t, f u := funext (basicW3_def b ω c₀)
  rwa [hfun]

/-- `basicW3` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicW3 (b ω c₀ : ℝ) : Continuous (basicW3 b ω c₀) :=
  continuous_iff_continuousAt.mpr (fun s ↦ (hasDerivAt_basicW3 b ω c₀ s).continuousAt)

/-- Vanishing of the second period difference of `basicW3`:
$w_3(s + 2T) - 2 w_3(s + T) + w_3(s) = 0$. -/
theorem basicW3_second_diff (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    let T : ℝ := 2 * Real.pi / ω
    basicW3 b ω c₀ (s + 2 * T) - 2 * basicW3 b ω c₀ (s + T) + basicW3 b ω c₀ s = 0 := by
  intro T
  let c₁ : ℝ := b * T * (c₀ + b / ω)
  let g : ℝ → ℝ := fun u ↦ basicW3 b ω c₀ (u + T) - basicW3 b ω c₀ u
  let φ : ℝ → ℝ := fun u ↦
    Real.sin (ω * u) ^ 3 *
      (2 * b * c₁ * (c₀ + b / ω) + (-2 * b * c₁ * (b / ω)) * Real.cos (ω * u) +
        0 * Real.cos (ω * u) ^ 2)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (φ u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ basicW3 b ω c₀ (t + T))
        ((b * (1 - Real.cos (2 * ω * (u + T))) * basicW2 b ω c₀ (u + T) +
          2 * b * Real.sin (ω * (u + T)) ^ 3 * basicZ0 b ω c₀ (u + T) *
            basicZ1 b ω c₀ (u + T)) * 1) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_basicW3 b ω c₀ (u + T)).comp u ((hasDerivAt_id u).add_const T)
    have h2 := hasDerivAt_basicW3 b ω c₀ u
    convert h1.sub h2 using 1
    have hsin1 : Real.sin (ω * (u + T)) = Real.sin (ω * u) := sin_mul_add_period_one hω u
    rw [mul_one, cos_two_mul_add_period hω u, hsin1,
      basicZ0_add_period b hω c₀ u, basicW2_add_period b hω c₀ u]
    have hdz := basicZ1_add_period b hω c₀ u
    change basicZ1 b ω c₀ (u + T) - basicZ1 b ω c₀ u = c₁ at hdz
    have hz1 : basicZ1 b ω c₀ (u + T) = basicZ1 b ω c₀ u + c₁ := by linarith
    rw [hz1]; dsimp [φ]; rw [basicZ0_def]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hg_deriv u) (hφ_cont.intervalIntegrable s (s + T))
  have hzero := integral_sin_cubed_mul_quad_cos_period
    (2 * b * c₁ * (c₀ + b / ω)) (-2 * b * c₁ * (b / ω)) 0 hω s
  have hg_sub : g (s + T) - g s = 0 := by rw [← hint]; exact hzero
  have hg_eq : g (s + T) - g s =
      basicW3 b ω c₀ (s + 2 * T) - 2 * basicW3 b ω c₀ (s + T) + basicW3 b ω c₀ s := by
    dsimp [g]; rw [show s + T + T = s + 2 * T by ring]; ring
  linarith

/-- Periodicity of the first period difference of `basicW3`:
$w_3(t + (k + 1)T) - w_3(t + kT) = w_3(t + T) - w_3(t)$ for all $k \in \mathbb{N}$. -/
theorem basicW3_diff_add_nat_mul_period (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ t : ℝ) (k : ℕ) :
    let T : ℝ := 2 * Real.pi / ω
    basicW3 b ω c₀ (t + ((k + 1 : ℕ) : ℝ) * T) - basicW3 b ω c₀ (t + (k : ℝ) * T) =
      basicW3 b ω c₀ (t + T) - basicW3 b ω c₀ t := by
  intro T
  induction k with
  | zero => simp
  | succ m ih =>
    have h2 := basicW3_second_diff b hω c₀ (t + (m : ℝ) * T)
    change basicW3 b ω c₀ ((t + (m : ℝ) * T) + 2 * T) -
      2 * basicW3 b ω c₀ ((t + (m : ℝ) * T) + T) +
      basicW3 b ω c₀ (t + (m : ℝ) * T) = 0 at h2
    have ha : t + ((m + 1 + 1 : ℕ) : ℝ) * T = (t + (m : ℝ) * T) + 2 * T := by push_cast; ring
    have hb : t + ((m + 1 : ℕ) : ℝ) * T = (t + (m : ℝ) * T) + T := by push_cast; ring
    rw [hb] at ih
    rw [ha, hb]
    linarith

/-- Fourth-order non-Bernoulli perturbation profile
$w_4(s) = \int_0^s \bigl(b(1 - \cos(2\omega u)) w_3(u) +
b\sin^3(\omega u)(2 z_0(u) z_{B2}(u) + z_1(u)^2 + 2 z_0(u) w_2(u))\bigr)du$
with $w_4(0) = 0$. -/
noncomputable def basicW4 (b ω c₀ s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s,
    (b * (1 - Real.cos (2 * ω * u)) * basicW3 b ω c₀ u +
      b * Real.sin (ω * u) ^ 3 *
        (2 * basicZ0 b ω c₀ u * basicZB2 b ω c₀ u + (basicZ1 b ω c₀ u) ^ 2 +
          2 * basicZ0 b ω c₀ u * basicW2 b ω c₀ u))

/-- Unfolding lemma for `basicW4`. -/
theorem basicW4_def (b ω c₀ s : ℝ) :
    basicW4 b ω c₀ s = ∫ u in (0 : ℝ)..s,
      (b * (1 - Real.cos (2 * ω * u)) * basicW3 b ω c₀ u +
        b * Real.sin (ω * u) ^ 3 *
          (2 * basicZ0 b ω c₀ u * basicZB2 b ω c₀ u + (basicZ1 b ω c₀ u) ^ 2 +
            2 * basicZ0 b ω c₀ u * basicW2 b ω c₀ u)) := by rfl

/-- At $s = 0$, $w_4(0) = 0$. -/
@[simp]
theorem basicW4_zero (b ω c₀ : ℝ) : basicW4 b ω c₀ 0 = 0 := by
  rw [basicW4_def, intervalIntegral.integral_same]

/-- Derivative of `basicW4`. -/
theorem hasDerivAt_basicW4 (b ω c₀ s : ℝ) :
    HasDerivAt (basicW4 b ω c₀)
      (b * (1 - Real.cos (2 * ω * s)) * basicW3 b ω c₀ s +
        b * Real.sin (ω * s) ^ 3 *
          (2 * basicZ0 b ω c₀ s * basicZB2 b ω c₀ s + (basicZ1 b ω c₀ s) ^ 2 +
            2 * basicZ0 b ω c₀ s * basicW2 b ω c₀ s)) s := by
  let f : ℝ → ℝ := fun u ↦
    b * (1 - Real.cos (2 * ω * u)) * basicW3 b ω c₀ u +
      b * Real.sin (ω * u) ^ 3 *
        (2 * basicZ0 b ω c₀ u * basicZB2 b ω c₀ u + (basicZ1 b ω c₀ u) ^ 2 +
          2 * basicZ0 b ω c₀ u * basicW2 b ω c₀ u)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hI : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt
  have hfun : basicW4 b ω c₀ = fun t ↦ ∫ u in (0 : ℝ)..t, f u := funext (basicW4_def b ω c₀)
  rwa [hfun]

/-- `basicW4` is continuous in $s$. -/
@[fun_prop]
theorem continuous_basicW4 (b ω c₀ : ℝ) : Continuous (basicW4 b ω c₀) :=
  continuous_iff_continuousAt.mpr (fun s ↦ (hasDerivAt_basicW4 b ω c₀ s).continuousAt)

/-- Vanishing of the third period difference of `basicW4`:
$\Delta w_4(s + 2T) - 2 \Delta w_4(s + T) + \Delta w_4(s) = 0$. -/
theorem basicW4_third_diff (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (c₀ s : ℝ) :
    let T : ℝ := 2 * Real.pi / ω
    (basicW4 b ω c₀ (s + 3 * T) - basicW4 b ω c₀ (s + 2 * T)) -
      2 * (basicW4 b ω c₀ (s + 2 * T) - basicW4 b ω c₀ (s + T)) +
      (basicW4 b ω c₀ (s + T) - basicW4 b ω c₀ s) = 0 := by
  intro T
  let c₁ : ℝ := b * T * (c₀ + b / ω)
  let c₂ : ℝ := (b * T) * c₁
  let g : ℝ → ℝ := fun u ↦ basicW4 b ω c₀ (u + 2 * T) - 2 * basicW4 b ω c₀ (u + T) +
    basicW4 b ω c₀ u
  let a₀ : ℝ := 2 * b * c₂ * (c₀ + b / ω) + 2 * b * c₁ ^ 2
  let a₁ : ℝ := -(2 * b * c₂ * (b / ω))
  let φ : ℝ → ℝ := fun u ↦
    Real.sin (ω * u) ^ 3 * (a₀ + a₁ * Real.cos (ω * u) + 0 * Real.cos (ω * u) ^ 2)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (φ u) u := fun u ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ basicW4 b ω c₀ (t + 2 * T))
        ((b * (1 - Real.cos (2 * ω * (u + 2 * T))) * basicW3 b ω c₀ (u + 2 * T) +
          b * Real.sin (ω * (u + 2 * T)) ^ 3 *
            (2 * basicZ0 b ω c₀ (u + 2 * T) * basicZB2 b ω c₀ (u + 2 * T) +
              (basicZ1 b ω c₀ (u + 2 * T)) ^ 2 +
              2 * basicZ0 b ω c₀ (u + 2 * T) * basicW2 b ω c₀ (u + 2 * T))) * 1) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_basicW4 b ω c₀ (u + 2 * T)).comp u ((hasDerivAt_id u).add_const (2 * T))
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * basicW4 b ω c₀ (t + T))
        (2 * ((b * (1 - Real.cos (2 * ω * (u + T))) * basicW3 b ω c₀ (u + T) +
          b * Real.sin (ω * (u + T)) ^ 3 *
            (2 * basicZ0 b ω c₀ (u + T) * basicZB2 b ω c₀ (u + T) +
              (basicZ1 b ω c₀ (u + T)) ^ 2 +
              2 * basicZ0 b ω c₀ (u + T) * basicW2 b ω c₀ (u + T))) * 1)) u := by
      simpa [Function.comp_def] using
        ((hasDerivAt_basicW4 b ω c₀ (u + T)).comp u ((hasDerivAt_id u).add_const T)).const_mul 2
    have h0 := hasDerivAt_basicW4 b ω c₀ u
    convert (h2.sub h1).add h0 using 1
    have hsin1 : Real.sin (ω * (u + T)) = Real.sin (ω * u) := sin_mul_add_period_one hω u
    have hcos1 : Real.cos (2 * ω * (u + T)) = Real.cos (2 * ω * u) := cos_two_mul_add_period hω u
    have hsin2 : Real.sin (ω * (u + 2 * T)) = Real.sin (ω * u) := by
      rw [show u + 2 * T = (u + T) + T by ring, sin_mul_add_period_one hω,
        sin_mul_add_period_one hω]
    have hcos2 : Real.cos (2 * ω * (u + 2 * T)) = Real.cos (2 * ω * u) := by
      rw [show u + 2 * T = (u + T) + T by ring, cos_two_mul_add_period hω,
        cos_two_mul_add_period hω]
    have hz01 : basicZ0 b ω c₀ (u + T) = basicZ0 b ω c₀ u := basicZ0_add_period b hω c₀ u
    have hz02 : basicZ0 b ω c₀ (u + 2 * T) = basicZ0 b ω c₀ u := by
      rw [show u + 2 * T = (u + T) + T by ring, basicZ0_add_period b hω, basicZ0_add_period b hω]
    have hw21 : basicW2 b ω c₀ (u + T) = basicW2 b ω c₀ u := basicW2_add_period b hω c₀ u
    have hw22 : basicW2 b ω c₀ (u + 2 * T) = basicW2 b ω c₀ u := by
      rw [show u + 2 * T = (u + T) + T by ring, basicW2_add_period b hω, basicW2_add_period b hω]
    have hw3d : basicW3 b ω c₀ (u + 2 * T) - 2 * basicW3 b ω c₀ (u + T) + basicW3 b ω c₀ u = 0 :=
      basicW3_second_diff b hω c₀ u
    have hw3_eq : basicW3 b ω c₀ (u + 2 * T) = 2 * basicW3 b ω c₀ (u + T) - basicW3 b ω c₀ u := by
      linarith
    have hz11 : basicZ1 b ω c₀ (u + T) = basicZ1 b ω c₀ u + c₁ := by
      have h := basicZ1_add_period b hω c₀ u
      change basicZ1 b ω c₀ (u + T) - basicZ1 b ω c₀ u = c₁ at h; linarith
    have hz12 : basicZ1 b ω c₀ (u + 2 * T) = basicZ1 b ω c₀ u + 2 * c₁ := by
      have h := basicZ1_add_period b hω c₀ (u + T)
      rw [show u + T + 2 * Real.pi / ω = u + 2 * T by dsimp [T]; ring] at h
      change basicZ1 b ω c₀ (u + 2 * T) - basicZ1 b ω c₀ (u + T) = c₁ at h; linarith
    have hzb2 : basicZB2 b ω c₀ (u + 2 * T) - 2 * basicZB2 b ω c₀ (u + T) +
        basicZB2 b ω c₀ u = c₂ := by
      have h := basicZB2_second_diff b hω c₀ u
      change basicZB2 b ω c₀ (u + 2 * T) - 2 * basicZB2 b ω c₀ (u + T) +
        basicZB2 b ω c₀ u = c₂ at h; exact h
    have hzb2_eq : basicZB2 b ω c₀ (u + 2 * T) =
        2 * basicZB2 b ω c₀ (u + T) - basicZB2 b ω c₀ u + c₂ := by linarith
    rw [mul_one, hsin1, hcos1, hsin2, hcos2, hz01, hz02, hw21, hw22, hz11, hz12, hw3_eq, hzb2_eq]
    dsimp [φ, a₀, a₁, c₂, c₁, T]; rw [basicZ0_def]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hg_deriv u) (hφ_cont.intervalIntegrable s (s + T))
  have hzero := integral_sin_cubed_mul_quad_cos_period a₀ a₁ 0 hω s
  have hg_sub : g (s + T) - g s = 0 := by rw [← hint]; exact hzero
  have hg_eq : g (s + T) - g s =
      (basicW4 b ω c₀ (s + 3 * T) - basicW4 b ω c₀ (s + 2 * T)) -
        2 * (basicW4 b ω c₀ (s + 2 * T) - basicW4 b ω c₀ (s + T)) +
        (basicW4 b ω c₀ (s + T) - basicW4 b ω c₀ s) := by
    dsimp [g]
    rw [show s + T + 2 * T = s + 3 * T by ring, show s + T + T = s + 2 * T by ring]
    ring
  linarith

/-! ### Part 3: Uniform Higher-Order Perturbation Expansion on $[0, T_{\max}]$ -/

private theorem abs_pow_mul_le_of_le_one {ε c M : ℝ} (k : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : |c| ≤ M) : |ε ^ k * c| ≤ M := by
  rw [abs_mul, abs_pow, abs_of_nonneg hε0]
  exact (mul_le_mul (pow_le_one₀ hε0 hε1) hc (abs_nonneg _) zero_le_one).trans (one_mul M).le

/-- Uniform $\mathcal{O}(\epsilon^3)$ Grönwall expansion bound for the first-order Bernoulli
reciprocal $z_B(\epsilon, s) = \varphi_\epsilon(s) / x_{0,\epsilon}(s)$ around
$z_0(s) + \epsilon z_1(s) + \epsilon^2 z_{B2}(s)$ on $[0, T_{\max}]$. -/
theorem basicBernoulliZ_expansion_bound {b ω : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (c₀ : ℝ) {Tmax : ℝ} (hT : 0 ≤ Tmax) :
    ∃ CB ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ s ∈ Set.Icc 0 Tmax,
      |basicBernoulliZ ε b ω c₀ s -
        (basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s)| ≤ CB * ε ^ 3 := by
  obtain ⟨MB2_raw, hMB2_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Tmax) (continuous_basicZB2 b ω c₀).continuousOn
  let MB2 : ℝ := max MB2_raw 0
  have hMB2_nonneg : 0 ≤ MB2 := le_max_right _ _
  have hMB2_le : ∀ s ∈ Set.Icc 0 Tmax, |basicZB2 b ω c₀ s| ≤ MB2 := fun s hs ↦ by
    have h := hMB2_raw s hs; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  let CB : ℝ := 2 * b * MB2 * Tmax * Real.exp (2 * b * Tmax)
  refine ⟨CB, by positivity, fun ε hε s hs ↦ ?_⟩
  obtain ⟨hε_pos, hε_le⟩ := hε
  let RB : ℝ → ℝ := fun u ↦
    basicBernoulliZ ε b ω c₀ u -
      (basicZ0 b ω c₀ u + ε * basicZ1 b ω c₀ u + ε ^ 2 * basicZB2 b ω c₀ u)
  let RB' : ℝ → ℝ := fun u ↦
    ε * b * (1 - Real.cos (2 * ω * u)) * RB u +
      ε ^ 3 * b * (1 - Real.cos (2 * ω * u)) * basicZB2 b ω c₀ u
  have hRB_cont : ContinuousOn RB (Set.Icc 0 Tmax) := by dsimp [RB]; fun_prop
  have hRB_deriv : ∀ u ∈ Set.Ico 0 Tmax, HasDerivWithinAt RB (RB' u) (Set.Ici u) u := by
    intro u hu
    have hderiv : HasDerivAt RB (RB' u) u := by
      have hzB := hasDerivAt_basicBernoulliZ ε b hω.ne' c₀ u
      have hz0 := hasDerivAt_basicZ0 b hω.ne' c₀ u
      have hz1 := (hasDerivAt_basicZ1 b ω c₀ u).const_mul ε
      have hzb := (hasDerivAt_basicZB2 b ω c₀ u).const_mul (ε ^ 2)
      convert hzB.sub ((hz0.add hz1).add hzb) using 1
      dsimp [RB, RB']; ring
    exact hderiv.hasDerivWithinAt
  have hRB0 : ‖RB 0‖ ≤ 0 := by
    rw [Real.norm_eq_abs]; dsimp [RB]; simp
  let K : ℝ := 2 * b
  let B : ℝ := 2 * b * MB2 * ε ^ 3
  have hbound : ∀ u ∈ Set.Ico 0 Tmax, ‖RB' u‖ ≤ K * ‖RB u‖ + B := fun u hu ↦ by
    have hu_cc : u ∈ Set.Icc 0 Tmax := ⟨hu.1, hu.2.le⟩
    have hcos : |1 - Real.cos (2 * ω * u)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (2 * ω * u),
        Real.cos_le_one (2 * ω * u)]
    have h1 : |ε * b * (1 - Real.cos (2 * ω * u)) * RB u| ≤ K * |RB u| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos hb]
      have hc : ε * b * |1 - Real.cos (2 * ω * u)| ≤ K := by
        calc ε * b * |1 - Real.cos (2 * ω * u)|
          _ ≤ 1 * b * 2 := by gcongr
          _ = K := by dsimp [K]; ring
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    have h2 : |ε ^ 3 * b * (1 - Real.cos (2 * ω * u)) * basicZB2 b ω c₀ u| ≤ B := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 3), abs_of_pos hb]
      calc ε ^ 3 * b * |1 - Real.cos (2 * ω * u)| * |basicZB2 b ω c₀ u|
        _ ≤ ε ^ 3 * b * 2 * MB2 := by
            have hzb := hMB2_le u hu_cc
            gcongr
        _ = B := by dsimp [B]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hRB_cont hRB_deriv hRB0 hbound s hs
  rw [Real.norm_eq_abs, sub_zero] at hgron
  have hg1 := gronwallBound_zero_le (s := s) (by positivity : 0 ≤ K) (by positivity : 0 ≤ B)
  have hg2 : B * s * Real.exp (K * s) ≤ CB * ε ^ 3 := by
    have hs1 : B * s ≤ B * Tmax := mul_le_mul_of_nonneg_left hs.2 (by positivity)
    have hs2 : Real.exp (K * s) ≤ Real.exp (K * Tmax) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    have hmul := mul_le_mul hs1 hs2 (Real.exp_pos _).le (by positivity)
    convert hmul using 1; dsimp [B, K, CB]; ring
  exact hgron.trans (hg1.trans hg2)

/-- Fifth-order reciprocal perturbation expansion on $[0, T_{\max}]$: for any family of solutions
$x_\epsilon$ of `IsBasicRiccatiSolOn b L ε ω Tmax` with $x_\epsilon(0) = L + y_0$
($b, \omega > 0$, $y_0 > 0$ or $-\frac{\omega}{2b} < y_0 < 0$, $T_{\max} \ge 0$), eventually as
$\epsilon \to 0^+$:
1. $x_\epsilon(s) - L \neq 0$ and $y_0 (x_\epsilon(s) - L) > 0$ on $[0, T_{\max}]$;
2. $|z_B(\epsilon, s) - (z_0(s) + \epsilon z_1(s) + \epsilon^2 z_{B2}(s))| \le C_B \epsilon^3$
   uniformly on $[0, T_{\max}]$;
3. $|z_\epsilon(s) - (z_B(\epsilon, s) + \epsilon^2 w_2(s) + \epsilon^3 w_3(s) +
   \epsilon^4 w_4(s))| \le C_5 \epsilon^5$ uniformly on $[0, T_{\max}]$. -/
theorem basic_riccati_inv_expansion {b L ω y₀ Tmax : ℝ}
    (hb : 0 < b) (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / (2 * b)) < y₀ ∧ y₀ < 0)) (hT : 0 ≤ Tmax)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω Tmax (x ε) ∧ x ε 0 = L + y₀) :
    let c₀ : ℝ := y₀⁻¹
    ∃ CB ≥ 0, ∃ C5 ≥ 0,
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ s ∈ Set.Icc 0 Tmax, x ε s - L ≠ 0 ∧ 0 < y₀ * (x ε s - L)) ∧
        (∀ s ∈ Set.Icc 0 Tmax,
          |basicBernoulliZ ε b ω c₀ s -
            (basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s)| ≤
            CB * ε ^ 3) ∧
        (∀ s ∈ Set.Icc 0 Tmax,
          |(x ε s - L)⁻¹ -
            (basicBernoulliZ ε b ω c₀ s + ε ^ 2 * basicW2 b ω c₀ s +
              ε ^ 3 * basicW3 b ω c₀ s + ε ^ 4 * basicW4 b ω c₀ s)| ≤
            C5 * ε ^ 5) := by
  intro c₀
  obtain ⟨CB, hCB_nonneg, hCB_bound⟩ := basicBernoulliZ_expansion_bound hb hω c₀ hT
  have supBound : ∀ {f : ℝ → ℝ}, Continuous f →
      ∃ Mf ≥ 0, ∀ s ∈ Set.Icc 0 Tmax, |f s| ≤ Mf := fun {f} hf ↦ by
    obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc 0 Tmax) hf.continuousOn
    exact ⟨max M_raw 0, le_max_right _ _, fun s hs ↦ by
      have h := hM_raw s hs; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := supBound (continuous_basicZ0 b ω c₀)
  obtain ⟨M1, hM1_nn, hM1⟩ := supBound (continuous_basicZ1 b ω c₀)
  obtain ⟨MB2, hMB2_nn, hMB2⟩ := supBound (continuous_basicZB2 b ω c₀)
  obtain ⟨MW2, hMW2_nn, hMW2⟩ := supBound (continuous_basicW2 b ω c₀)
  obtain ⟨MW3, hMW3_nn, hMW3⟩ := supBound (continuous_basicW3 b ω c₀)
  obtain ⟨MW4, hMW4_nn, hMW4⟩ := supBound (continuous_basicW4 b ω c₀)
  let m_z : ℝ := min |c₀| |c₀ + 2 * b / ω|
  let M : ℝ := |c₀| + 2 * b / ω + m_z / 2
  have hm_z_nn : 0 ≤ m_z := le_min (abs_nonneg _) (abs_nonneg _)
  have hM_nn : 0 ≤ M := by positivity
  let MZ : ℝ := M0 + M1 + MB2 + MW2
  let MA : ℝ := M0 + M1 + MB2 + CB + MW2 + MW3 + MW4
  let K5 : ℝ := 2 * b + b * (M + MA)
  let B5 : ℝ := 2 * b * MW4 +
    b * ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2)
  let C5 : ℝ := B5 * Tmax * Real.exp (K5 * Tmax)
  refine ⟨CB, hCB_nonneg, C5, by positivity, ?_⟩
  have hex := basic_riccati_exists_unique_small_eps L hb hω hy₀ hT
  filter_upwards [hex, hx, Ioc_mem_nhdsGT zero_lt_one] with ε h_ex h_x hε_ioc
  have ⟨hε_pos, hε_le⟩ := hε_ioc
  obtain ⟨x_ex, hx_ex_sol, hx_ex0, hx_ex_sign, hx_ex_box, hx_ex_uniq⟩ := h_ex
  have heq : Set.EqOn (x ε) x_ex (Set.Icc 0 Tmax) := hx_ex_uniq (x ε) h_x.1 h_x.2
  have hx_sign : ∀ s ∈ Set.Icc 0 Tmax, x ε s - L ≠ 0 ∧ 0 < y₀ * (x ε s - L) := fun s hs ↦ by
    rw [heq hs]; exact hx_ex_sign s hs
  have hz_box : ∀ s ∈ Set.Icc 0 Tmax, |(x ε s - L)⁻¹| ≤ M := fun s hs ↦ by
    rw [heq hs]; exact (hx_ex_box s hs).2
  refine ⟨hx_sign, hCB_bound ε hε_ioc, ?_⟩
  let zε : ℝ → ℝ := fun s ↦ (x ε s - L)⁻¹
  let zB : ℝ → ℝ := basicBernoulliZ ε b ω c₀
  let z0 : ℝ → ℝ := basicZ0 b ω c₀
  let z1 : ℝ → ℝ := basicZ1 b ω c₀
  let zB2 : ℝ → ℝ := basicZB2 b ω c₀
  let w2 : ℝ → ℝ := basicW2 b ω c₀
  let w3 : ℝ → ℝ := basicW3 b ω c₀
  let w4 : ℝ → ℝ := basicW4 b ω c₀
  let zApprox : ℝ → ℝ := fun s ↦ z0 s + ε * z1 s + ε ^ 2 * (zB2 s + w2 s)
  let A : ℝ → ℝ := fun s ↦ zB s + ε ^ 2 * w2 s + ε ^ 3 * w3 s + ε ^ 4 * w4 s
  let R5 : ℝ → ℝ := fun s ↦ zε s - A s
  let R5' : ℝ → ℝ := fun s ↦
    (ε * b * (1 - Real.cos (2 * ω * s)) +
      ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)) * R5 s +
      (ε ^ 5 * b * (1 - Real.cos (2 * ω * s)) * w4 s +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
          ((A s + zApprox s) * (A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s) +
            ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)))
  have hzε_cont : ContinuousOn zε (Set.Icc 0 Tmax) :=
    (h_x.1.continuousOn.sub continuousOn_const).inv₀ (fun s hs ↦ (hx_sign s hs).1)
  have hR5_cont : ContinuousOn R5 (Set.Icc 0 Tmax) := by
    refine hzε_cont.sub ?_
    dsimp [A, zB, w2, w3, w4]; fun_prop
  have hzε_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt zε
        (b * Real.sin (ω * s) + ε * b * (1 - Real.cos (2 * ω * s)) * zε s +
          ε ^ 2 * b * Real.sin (ω * s) ^ 3 * zε s ^ 2) (Set.Icc 0 Tmax) s := fun s hs ↦ by
    have hsub : HasDerivWithinAt (fun u ↦ x ε u - L)
        (-(b * (x ε s - L + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)))
        (Set.Icc 0 Tmax) s :=
      (h_x.1.hasDerivWithinAt s hs).sub_const L
    have hinv := hsub.inv (hx_sign s hs).1
    convert hinv using 1
    have hne : x ε s - L ≠ 0 := (hx_sign s hs).1
    have hcos : Real.cos (2 * ω * s) = 1 - 2 * Real.sin (ω * s) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (ω * s)
      rw [show 2 * ω * s = 2 * (ω * s) by ring, Real.cos_two_mul']; linarith
    dsimp [zε]; rw [hcos]; field_simp; ring
  have hR5_deriv : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt R5 (R5' s) (Set.Ici s) s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc 0 Tmax := Set.Ico_subset_Icc_self hs
    have hA_deriv : HasDerivWithinAt A
        ((b * Real.sin (ω * s) + ε * b * (1 - Real.cos (2 * ω * s)) * zB s) +
          ε ^ 2 * (b * Real.sin (ω * s) ^ 3 * z0 s ^ 2) +
          ε ^ 3 * (b * (1 - Real.cos (2 * ω * s)) * w2 s +
            2 * b * Real.sin (ω * s) ^ 3 * z0 s * z1 s) +
          ε ^ 4 * (b * (1 - Real.cos (2 * ω * s)) * w3 s +
            b * Real.sin (ω * s) ^ 3 *
              (2 * z0 s * zB2 s + z1 s ^ 2 + 2 * z0 s * w2 s)))
        (Set.Icc 0 Tmax) s := by
      have hzB := (hasDerivAt_basicBernoulliZ ε b hω.ne' c₀ s).hasDerivWithinAt
        (s := Set.Icc 0 Tmax)
      have hw2 := ((hasDerivAt_basicW2 b ω c₀ s).const_mul (ε ^ 2)).hasDerivWithinAt
        (s := Set.Icc 0 Tmax)
      have hw3 := ((hasDerivAt_basicW3 b ω c₀ s).const_mul (ε ^ 3)).hasDerivWithinAt
        (s := Set.Icc 0 Tmax)
      have hw4 := ((hasDerivAt_basicW4 b ω c₀ s).const_mul (ε ^ 4)).hasDerivWithinAt
        (s := Set.Icc 0 Tmax)
      exact ((hzB.add hw2).add hw3).add hw4
    have hdiff := (hzε_deriv s hs_cc).sub hA_deriv
    refine hasDerivWithinAt_Ici_of_Icc ?_ hs
    convert hdiff using 1
    dsimp [R5, R5', A, zApprox]
    ring
  have hR5_0 : ‖R5 0‖ ≤ 0 := by
    rw [Real.norm_eq_abs]; dsimp [R5, zε, A, zB, w2, w3, w4]
    rw [h_x.2, add_sub_cancel_left]; dsimp [c₀]; simp
  have hbound : ∀ s ∈ Set.Ico 0 Tmax, ‖R5' s‖ ≤ K5 * ‖R5 s‖ + B5 * ε ^ 5 := by
    intro s hs
    have hs_cc : s ∈ Set.Icc 0 Tmax := Set.Ico_subset_Icc_self hs
    have hzB_bd : |zB s| ≤ M0 + M1 + MB2 + CB := by
      have hrb := hCB_bound ε hε_ioc s hs_cc
      have htri : |zB s| ≤ |z0 s + ε * z1 s + ε ^ 2 * zB2 s| + CB * ε ^ 3 := by
        have h := abs_add_le (zB s - (z0 s + ε * z1 s + ε ^ 2 * zB2 s))
          (z0 s + ε * z1 s + ε ^ 2 * zB2 s)
        rw [sub_add_cancel] at h
        linarith
      have h1' : |ε * z1 s| ≤ M1 := by
        simpa using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le (hM1 s hs_cc)
      have h2' := abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le (hMB2 s hs_cc)
      have hCB1 : CB * ε ^ 3 ≤ CB :=
        mul_le_of_le_one_right hCB_nonneg (pow_le_one₀ hε_pos.le hε_le)
      have hsum : |z0 s + ε * z1 s + ε ^ 2 * zB2 s| ≤ M0 + M1 + MB2 :=
        (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add (hM0 s hs_cc) h1')) h2')
      linarith
    have hA_bd : |A s| ≤ MA := by
      have hw2' := abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le (hMW2 s hs_cc)
      have hw3' := abs_pow_mul_le_of_le_one 3 hε_pos.le hε_le (hMW3 s hs_cc)
      have hw4' := abs_pow_mul_le_of_le_one 4 hε_pos.le hε_le (hMW4 s hs_cc)
      have h12 := (abs_add_le _ _).trans (add_le_add hzB_bd hw2')
      have h13 := (abs_add_le _ _).trans (add_le_add h12 hw3')
      exact (abs_add_le _ _).trans (add_le_add h13 hw4')
    have hzA_bd : |zApprox s| ≤ MZ := by
      have hz1' : |ε * z1 s| ≤ M1 := by
        simpa using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le (hM1 s hs_cc)
      have hzb2' : |ε ^ 2 * (zB2 s + w2 s)| ≤ MB2 + MW2 :=
        abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le
          ((abs_add_le _ _).trans (add_le_add (hMB2 s hs_cc) (hMW2 s hs_cc)))
      have h01 := (abs_add_le _ _).trans (add_le_add (hM0 s hs_cc) hz1')
      exact ((abs_add_le _ _).trans (add_le_add h01 hzb2')).trans_eq (by dsimp [MZ]; ring)
    have hδ3_bd : |A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s| ≤
        (CB + MW3 + MW4) * ε ^ 3 := by
      have heq : A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s =
          (zB s - (z0 s + ε * z1 s + ε ^ 2 * zB2 s)) + ε ^ 3 * w3 s + ε ^ 4 * w4 s := by
        dsimp [A, zApprox]; ring
      rw [heq]
      have hrb := hCB_bound ε hε_ioc s hs_cc
      have hw3' : |ε ^ 3 * w3 s| ≤ MW3 * ε ^ 3 := by
        rw [abs_mul, abs_of_pos (pow_pos hε_pos 3), mul_comm]
        exact mul_le_mul_of_nonneg_right (hMW3 s hs_cc) (pow_pos hε_pos 3).le
      have hw4' : |ε ^ 4 * w4 s| ≤ MW4 * ε ^ 3 := by
        rw [abs_mul, abs_of_pos (pow_pos hε_pos 4)]
        have h4 : ε ^ 4 ≤ ε ^ 3 := by nlinarith [pow_pos hε_pos 3]
        calc ε ^ 4 * |w4 s|
          _ ≤ ε ^ 4 * MW4 := mul_le_mul_of_nonneg_left (hMW4 s hs_cc) (by positivity)
          _ = MW4 * ε ^ 4 := by ring
          _ ≤ MW4 * ε ^ 3 := mul_le_mul_of_nonneg_left h4 hMW4_nn
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hrb hw3'))
        hw4')).trans_eq (by ring)
    have hcos : |1 - Real.cos (2 * ω * s)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (2 * ω * s),
        Real.cos_le_one (2 * ω * s)]
    have hsin : |Real.sin (ω * s) ^ 3| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    have hcoeff : |ε * b * (1 - Real.cos (2 * ω * s)) +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)| ≤ K5 := by
      have ht1 : |ε * b * (1 - Real.cos (2 * ω * s))| ≤ 2 * b := by
        rw [abs_mul, abs_mul, abs_of_pos hε_pos, abs_of_pos hb]
        calc ε * b * |1 - Real.cos (2 * ω * s)| ≤ 1 * b * 2 := by gcongr
          _ = 2 * b := by ring
      have ht2 : |ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)| ≤ b * (M + MA) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hε_pos), abs_of_pos hb]
        have hsum := (abs_add_le _ _).trans (add_le_add (hz_box s hs_cc) hA_bd)
        have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le
        calc ε ^ 2 * b * |Real.sin (ω * s) ^ 3| * |zε s + A s|
          _ ≤ 1 * b * 1 * (M + MA) := by gcongr
          _ = b * (M + MA) := by ring
      exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hinh1 : |ε ^ 5 * b * (1 - Real.cos (2 * ω * s)) * w4 s| ≤ 2 * b * MW4 * ε ^ 5 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 5), abs_of_pos hb]
      calc ε ^ 5 * b * |1 - Real.cos (2 * ω * s)| * |w4 s|
        _ ≤ ε ^ 5 * b * 2 * MW4 := by have hw := hMW4 s hs_cc; gcongr
        _ = 2 * b * MW4 * ε ^ 5 := by ring
    have hinh2 : |ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
        ((A s + zApprox s) * (A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s) +
          ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2))| ≤
        b * ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 5 := by
      have hp1 : |(A s + zApprox s) * (A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s)| ≤
          (MA + MZ) * (CB + MW3 + MW4) * ε ^ 3 := by
        rw [abs_mul]
        have hsum := (abs_add_le _ _).trans (add_le_add hA_bd hzA_bd)
        calc |A s + zApprox s| * |A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s|
          _ ≤ (MA + MZ) * ((CB + MW3 + MW4) * ε ^ 3) :=
              mul_le_mul hsum hδ3_bd (abs_nonneg _) (by positivity)
          _ = (MA + MZ) * (CB + MW3 + MW4) * ε ^ 3 := by ring
      have hp2 : |ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)| ≤
          (2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 3 := by
        rw [abs_mul, abs_of_pos (pow_pos hε_pos 3)]
        have hsum := (abs_add_le _ _).trans (add_le_add (hMB2 s hs_cc) (hMW2 s hs_cc))
        have hq1 : |2 * z1 s * (zB2 s + w2 s)| ≤ 2 * M1 * (MB2 + MW2) := by
          rw [abs_mul, abs_mul, abs_two]; have hz := hM1 s hs_cc; gcongr
        have hq2 : |ε * (zB2 s + w2 s) ^ 2| ≤ (MB2 + MW2) ^ 2 := by
          rw [abs_mul, abs_of_pos hε_pos, abs_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum 2
          exact (mul_le_mul hε_le hsq (sq_nonneg _) zero_le_one).trans (by rw [one_mul])
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hq1 hq2))
          (pow_pos hε_pos 3).le
      have htot := ((abs_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring :
        (MA + MZ) * (CB + MW3 + MW4) * ε ^ 3 +
          (2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 3 =
          ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 3)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hε_pos), abs_of_pos hb]
      calc ε ^ 2 * b * |Real.sin (ω * s) ^ 3| *
            |(A s + zApprox s) * (A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s) +
              ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)|
        _ ≤ ε ^ 2 * b * 1 *
            (((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 3) := by
            gcongr
        _ = b * ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) *
            ε ^ 5 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have htri1 := abs_add_le
      ((ε * b * (1 - Real.cos (2 * ω * s)) +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)) * R5 s)
      (ε ^ 5 * b * (1 - Real.cos (2 * ω * s)) * w4 s +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
          ((A s + zApprox s) * (A s - zApprox s - ε ^ 2 * w2 s + ε ^ 2 * w2 s) +
            ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)))
    rw [abs_mul] at htri1
    have hprod := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (R5 s))
    have hinh := (abs_add_le _ _).trans (add_le_add hinh1 hinh2)
    have hB5 : 2 * b * MW4 * ε ^ 5 +
        b * ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 5 =
        B5 * ε ^ 5 := by dsimp [B5]; ring
    linarith
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hR5_cont hR5_deriv hR5_0 hbound
  intro s hs
  have hs1 := hgron s hs
  rw [Real.norm_eq_abs, sub_zero] at hs1
  have hg1 := gronwallBound_zero_le (s := s)
    (by positivity : 0 ≤ K5) (by positivity : 0 ≤ B5 * ε ^ 5)
  have hg2 : (B5 * ε ^ 5) * s * Real.exp (K5 * s) ≤ C5 * ε ^ 5 := by
    have hs_1 := mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ B5 * ε ^ 5)
    have hs_2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity : 0 ≤ K5))
    exact (mul_le_mul hs_1 hs_2 (Real.exp_pos _).le (by positivity)).trans_eq
      (by dsimp [C5]; ring)
  exact hs1.trans (hg1.trans hg2)

end Papers.arxiv_2203_11696
