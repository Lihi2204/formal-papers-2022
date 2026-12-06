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

public import Papers.arxiv_2203_11696.BasicNoisyExtraction
public import Papers.arxiv_2203_11696.DriftExtraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# End-to-End Existence, Mode Resummation, and Extraction Bounds for the Drift Loop ODE

Connects Picard-Lindelöf solutions of Eq. (14) to Proposition III.2 and Corollary III.3 of
Metsch, Neuhauser, Jouffroy,
Laleg-Kirati, and Reger (`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations
- `drift_loop_unique_on`, `drift_loop_exists_unique_small_eps_delta`,
  `drift_loop_exists_unique_on_horizon`, `drift_riccati_exists_unique_small_eps_delta`,
  `drift_full_loop_sub_riccati_witness`, `drift_full_loop_sub_riccati_nonzero_witness`:
  uniqueness, existence, uniform signed reciprocal box bounds, and joint non-vacuity witnesses
  for `IsDriftLoopSolOn` and `IsDriftRiccatiSolOn` across $y_0 > 0$ and
  $-\frac{\omega}{2} < y_0 < 0$.
- `drift_loop_exists_near_delta_zero`: uniform $\mathcal{O}(\delta)$ Picard-Lindelöf and Grönwall
  perturbation around an arbitrary solution of the basic noiseless loop ODE (`IsBasicRiccatiSolOn
  1`).
- `drifttheorem_full_loop_bound`, `drifttheorem_full_loop_exists_witness`,
  `drifttheorem_full_loop_nonzero_drift_witness`: end-to-end Proposition III.2 resummation and
  non-vacuity witnesses across $y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$ (including $q_0 > 0$).
- `isDriftLoopSolOn_of_integral_loop`, `drift_corollary_extractL_full_loop_isBigO_eps_sq`:
  integral-loop equivalence and unconditional Corollary III.3 $\mathcal{O}(\delta) +
  \mathcal{O}(\epsilon^2)$ bound (for arbitrary $y_0 \ge -\frac{\omega}{2}$ and $t \ge 0$, with
  $C_2$ independent of $\epsilon$ and $\delta$).

## Formalization notes
- In Corollary III.3, for fixed $\epsilon > 0$ (small enough) and $\delta \to
  0^+$, the drift-compensated three-point extraction error satisfies
  $|\hat{L} - L| \le C_1(\epsilon)\delta + C_2 \epsilon^2$ with $C_2$ independent of $\epsilon$
  and $\delta$ (`drift_corollary_extractL_full_loop_isBigO_eps_sq`). For the $\Omega(1)$ lower
  bound and refutation in the joint regime $0 < \epsilon < \delta$, see `DriftJointLowerBound`.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Part 1: Uniqueness and Picard-Lindelöf Existence for the Full Drift Loop ODE -/

private theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' Tmax s : ℝ}
    (h : HasDerivWithinAt f f' (Set.Icc 0 Tmax) s) (hs : s ∈ Set.Ico 0 Tmax) :
    HasDerivWithinAt f f' (Set.Ici s) s :=
  h.mono_of_mem_nhdsWithin <|
    Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) (fun _ hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)

private theorem abs_driftSignal_le_of_nonneg (q₀ : ℝ) {δ s : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    |driftSignal q₀ δ s| ≤ |q₀| := by
  rw [driftSignal_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by nlinarith)) (abs_nonneg q₀)).trans (by rw [mul_one])

/-- Uniqueness of solutions to the noiseless drift-modified extremum seeking loop ODE (14) on
$[0, T_{\max}]$: any two solutions of `IsDriftLoopSolOn L ε ω q₀ δ Tmax` with the same initial
value at $t = 0$ coincide on $[0, T_{\max}]$. -/
theorem drift_loop_unique_on {L ε ω q₀ δ Tmax : ℝ} {x x' : ℝ → ℝ}
    (hx : IsDriftLoopSolOn L ε ω q₀ δ Tmax x) (hx' : IsDriftLoopSolOn L ε ω q₀ δ Tmax x')
    (h0 : x' 0 = x 0) :
    Set.EqOn x' x (Set.Icc 0 Tmax) := by
  by_cases hT : Tmax < 0
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.mpr hT)
  push Not at hT
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuousOn.sub continuousOn_const)
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx'.continuousOn.sub continuousOn_const)
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_driftSignal q₀ δ).continuousOn
  let R : ℝ := max (max M1 M2) 0; let Q : ℝ := max Mq 0
  let v : ℝ → ℝ → ℝ := fun s X ↦
    -((X - L - driftSignal q₀ δ s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s))
  let K : NNReal := ⟨2 * R + 2 * Q + 2 * |ε|, by
    have : 0 ≤ R := le_max_right _ _; have : 0 ≤ Q := le_max_right _ _; positivity⟩
  have hv_lip : ∀ s ∈ Set.Ico (0 : ℝ) Tmax,
      LipschitzOnWith K (v s) (Metric.closedBall L R) := fun s hs ↦ by
    have hq : |driftSignal q₀ δ s| ≤ Q :=
      (Real.norm_eq_abs _ ▸ hMq s (Set.Ico_subset_Icc_self hs)).trans (le_max_left _ _)
    refine LipschitzOnWith.of_dist_le_mul (fun X hX Y hY ↦ ?_)
    rw [Metric.mem_closedBall, Real.dist_eq] at hX hY; rw [Real.dist_eq, Real.dist_eq]
    have hdiff : v s X - v s Y =
        -Real.sin (ω * s) * ((X - L) + (Y - L) - 2 * driftSignal q₀ δ s +
          2 * ε * Real.sin (ω * s)) * (X - Y) := by dsimp [v]; ring
    rw [hdiff, abs_mul, abs_mul, abs_neg]
    have hsin : |Real.sin (ω * s)| ≤ 1 := Real.abs_sin_le_one _
    have hfac : |(X - L) + (Y - L) - 2 * driftSignal q₀ δ s + 2 * ε * Real.sin (ω * s)| ≤
        (K : ℝ) := by
      change _ ≤ 2 * R + 2 * Q + 2 * |ε|
      have h1 := abs_add_le ((X - L) + (Y - L) - 2 * driftSignal q₀ δ s) (2 * ε * Real.sin (ω * s))
      have h2 := abs_sub ((X - L) + (Y - L)) (2 * driftSignal q₀ δ s)
      have h3 := abs_add_le (X - L) (Y - L)
      have h4 : |2 * driftSignal q₀ δ s| = 2 * |driftSignal q₀ δ s| := by rw [abs_mul, abs_two]
      have h5 : |2 * ε * Real.sin (ω * s)| ≤ 2 * |ε| := by
        rw [abs_mul, abs_mul, abs_two]
        exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans (by rw [mul_one])
      linarith only [h1, h2, h3, h4, h5, hX, hY, hq]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hsin hfac (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) (abs_nonneg _)
  have hmem : ∀ {f : ℝ → ℝ} {Mf : ℝ}, (∀ s ∈ Set.Icc 0 Tmax, ‖f s - L‖ ≤ Mf) → Mf ≤ R →
      ∀ s ∈ Set.Ico (0 : ℝ) Tmax, f s ∈ Metric.closedBall L R := fun hf hle s hs ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact (Real.norm_eq_abs _ ▸ hf s (Set.Ico_subset_Icc_self hs)).trans hle
  exact ODE_solution_unique_of_mem_Icc_right hv_lip hx'.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc
      (hx'.hasDerivWithinAt s (Set.Ico_subset_Icc_self hs)) hs)
    (hmem hM2 ((le_max_right M1 M2).trans (le_max_left _ _))) hx.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc
      (hx.hasDerivWithinAt s (Set.Ico_subset_Icc_self hs)) hs)
    (hmem hM1 ((le_max_left M1 M2).trans (le_max_left _ _))) h0

private theorem drift_signed_zbase_bounds {ω y₀ : ℝ} (hω : 0 < ω)
    (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    0 < m_z ∧
      ∀ s : ℝ, m_z ≤ |c₀ + (1 - Real.cos (ω * s)) / ω| ∧
        |c₀ + (1 - Real.cos (ω * s)) / ω| ≤ |c₀| + 2 / ω := by
  intro c₀ m_z
  have h2ω : 0 < 2 / ω := by positivity
  have hc₀_sign : 0 < c₀ ∨ c₀ + 2 / ω < 0 := by
    rcases hy₀ with hy_pos | ⟨hy_lo, hy_neg⟩
    · exact Or.inl (inv_pos.mpr hy_pos)
    · refine Or.inr ?_
      have hlt : (ω / 2)⁻¹ < (-y₀)⁻¹ := inv_strictAnti₀ (neg_pos.mpr hy_neg) (by linarith)
      rw [inv_div, inv_neg] at hlt
      change 2 / ω < -c₀ at hlt
      linarith
  have hc₀_ne : c₀ ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
  have hsum_ne : c₀ + 2 / ω ≠ 0 := by rcases hc₀_sign with h | h <;> linarith
  refine ⟨lt_min (abs_pos.mpr hc₀_ne) (abs_pos.mpr hsum_ne), fun s ↦ ?_⟩
  have h1 := Real.neg_one_le_cos (ω * s); have h2 := Real.cos_le_one (ω * s)
  have hosc_nn : 0 ≤ (1 - Real.cos (ω * s)) / ω := div_nonneg (by linarith) hω.le
  have hosc_le : (1 - Real.cos (ω * s)) / ω ≤ 2 / ω :=
    div_le_div_of_nonneg_right (by linarith) hω.le
  have hz_lo : c₀ ≤ c₀ + (1 - Real.cos (ω * s)) / ω := by linarith
  have hz_hi : c₀ + (1 - Real.cos (ω * s)) / ω ≤ c₀ + 2 / ω := by linarith
  rcases hc₀_sign with hc₀_pos | hc₀_hi
  · have hz_pos : 0 < c₀ + (1 - Real.cos (ω * s)) / ω := by linarith
    refine ⟨(min_le_left _ _).trans ?_, ?_⟩
    · rw [abs_of_pos hc₀_pos, abs_of_pos hz_pos]; exact hz_lo
    · rw [abs_of_pos hz_pos, abs_of_pos hc₀_pos]; exact hz_hi
  · have hc₀_neg : c₀ < 0 := by linarith
    have hz_neg : c₀ + (1 - Real.cos (ω * s)) / ω < 0 := by linarith
    refine ⟨(min_le_right _ _).trans ?_, ?_⟩
    · rw [abs_of_neg hc₀_hi, abs_of_neg hz_neg]; linarith
    · rw [abs_of_neg hz_neg, abs_of_neg hc₀_neg]; linarith

private theorem drift_loop_picard_on {ω y₀ Tmax : ℝ} (L q₀ ε δ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hTmax : 0 ≤ Tmax)
    (hδ : 0 ≤ δ) (hε1 : |ε| ≤ 1)
    (hε_bd :
      (2 * (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) +
        (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) ^ 2) * |ε| * Tmax ≤
      min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 4)
    (hδ_bd :
      δ * |q₀| * (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) ^ 2 * Tmax ≤
      min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 4) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    ∃ x : ℝ → ℝ,
      IsDriftLoopSolOn L ε ω q₀ δ Tmax x ∧ x 0 = L + q₀ + y₀ ∧
      (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
      (∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |(x s - L - driftSignal q₀ δ s)⁻¹| ∧
        |(x s - L - driftSignal q₀ δ s)⁻¹| ≤ M) := by
  intro c₀ m_z M y_min
  obtain ⟨hm_z_pos, hzbase_abs⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let zbase : ℝ → ℝ := fun s ↦ c₀ + (1 - Real.cos (ω * s)) / ω
  have hzbase_deriv : ∀ s : ℝ, HasDerivAt zbase (Real.sin (ω * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    convert (((hasDerivAt_const s (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (ω * s)).comp s h1)).div_const ω).const_add c₀ using 1
    · ext u; rfl
    · field_simp [hω.ne']; ring
  have hsin_pow : ∀ s : ℝ, ∀ k : ℕ, |Real.sin (ω * s) ^ k| ≤ 1 := fun s k ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  let g : ℝ → ℝ → ℝ := fun s u ↦
    2 * ε * Real.sin (ω * s) ^ 2 * (zbase s + u) -
      δ * driftSignal q₀ δ s * (zbase s + u) ^ 2 +
      ε ^ 2 * Real.sin (ω * s) ^ 3 * (zbase s + u) ^ 2
  let a : NNReal := ⟨m_z / 2, by positivity⟩
  let L_bnd : NNReal := ⟨(2 * M + M ^ 2) * |ε| + δ * |q₀| * M ^ 2, by positivity⟩
  let K_lip : NNReal := ⟨2 * |ε| + (δ * |q₀| + ε ^ 2) * (2 * M), by positivity⟩
  have hzu_bound : ∀ s : ℝ, ∀ u ∈ Metric.closedBall (0 : ℝ) (a : ℝ),
      |zbase s + u| ≤ M := fun s u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    change |u| ≤ m_z / 2 at hu
    exact (abs_add_le (zbase s) u).trans (by
      dsimp [M]; linarith only [(hzbase_abs s).2, hu])
  let t₀ : Set.Icc (0 : ℝ) Tmax := ⟨0, ⟨le_rfl, hTmax⟩⟩
  have hPL : IsPicardLindelof g t₀ (0 : ℝ) a 0 L_bnd K_lip := by
    refine ⟨?_, fun _ _ ↦ by dsimp [g, zbase]; have := continuous_driftSignal q₀ δ; fun_prop,
        ?_, ?_⟩
    · intro s hs; refine LipschitzOnWith.of_dist_le_mul (fun u hu v hv ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : g s u - g s v = (2 * ε * Real.sin (ω * s) ^ 2 + (-δ * driftSignal q₀ δ s +
          ε ^ 2 * Real.sin (ω * s) ^ 3) * ((zbase s + u) + (zbase s + v))) * (u - v) := by
        dsimp [g]; ring
      rw [hdiff, abs_mul]
      have hq := abs_driftSignal_le_of_nonneg q₀ hδ hs.1
      have hsum : |(zbase s + u) + (zbase s + v)| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hzu_bound s u hu, hzu_bound s v hv])
      have h1 : |2 * ε * Real.sin (ω * s) ^ 2| ≤ 2 * |ε| := by
        rw [abs_mul, abs_mul, abs_two]
        exact (mul_le_mul_of_nonneg_left (hsin_pow s 2) (by positivity)).trans (by rw [mul_one])
      have h2 : |-δ * driftSignal q₀ δ s + ε ^ 2 * Real.sin (ω * s) ^ 3| ≤ δ * |q₀| + ε ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg, abs_of_nonneg hδ]; exact mul_le_mul_of_nonneg_left hq hδ
        · rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
          exact (mul_le_mul_of_nonneg_left (hsin_pow s 3) (sq_nonneg _)).trans (by rw [mul_one])
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 (by
        rw [abs_mul]; exact mul_le_mul h2 hsum (abs_nonneg _) (by positivity)))) (abs_nonneg _)
    · intro s hs u hu; rw [Real.norm_eq_abs]
      change |g s u| ≤ (2 * M + M ^ 2) * |ε| + δ * |q₀| * M ^ 2
      have hq := abs_driftSignal_le_of_nonneg q₀ hδ hs.1; have hzu := hzu_bound s u hu
      have hsq : |(zbase s + u) ^ 2| ≤ M ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hzu 2
      have hεsq : ε ^ 2 ≤ |ε| := by rw [← sq_abs]; nlinarith [abs_nonneg ε]
      have h1 : |2 * ε * Real.sin (ω * s) ^ 2 * (zbase s + u)| ≤ 2 * |ε| * M := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left (hsin_pow s 2) (by positivity)).trans
          (by rw [mul_one])) hzu (abs_nonneg _) (by positivity)
      have h2 : |δ * driftSignal q₀ δ s * (zbase s + u) ^ 2| ≤ δ * |q₀| * M ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq hδ) hsq (abs_nonneg _) (by positivity)
      have h3 : |ε ^ 2 * Real.sin (ω * s) ^ 3 * (zbase s + u) ^ 2| ≤ |ε| * M ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_mul (((mul_le_mul_of_nonneg_left (hsin_pow s 3) (sq_nonneg _)).trans
          (by rw [mul_one])).trans hεsq) hsq (abs_nonneg _) (abs_nonneg _)
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
      change |g s u| ≤ _ at htri; linarith
    · change ((2 * M + M ^ 2) * |ε| + δ * |q₀| * M ^ 2) * max (Tmax - 0) (0 - 0) ≤ m_z / 2 - 0
      rw [sub_zero, sub_zero, max_eq_left hTmax]
      dsimp [M, m_z, c₀] at hε_bd hδ_bd ⊢; linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have hu0 : α.compProj 0 = 0 := by
    change α.compProj (t₀ : ℝ) = 0; rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hu_ball : ∀ s ∈ Set.Icc 0 Tmax, |α.compProj s| ≤ m_z / 2 := fun s _ ↦ by
    have hmem := α.compProj_mem_closedBall (t := s) hPL.mul_max_le
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hu_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt α.compProj (g s (α.compProj s)) (Set.Icc 0 Tmax) s := fun s hs ↦ by
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'; nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  let z : ℝ → ℝ := fun s ↦ zbase s + α.compProj s
  have hz_bounds : ∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |z s| ∧ |z s| ≤ M := fun s hs ↦ by
    obtain ⟨hz_lo, hz_hi⟩ := hzbase_abs s
    have hu_s : |α.compProj s| ≤ m_z / 2 := hu_ball s hs
    have htri_lo : |zbase s| ≤ |z s| + |α.compProj s| := by
      have h1 := abs_add_le (z s) (-α.compProj s)
      simpa [z, abs_neg] using h1
    have htri_hi : |z s| ≤ |zbase s| + |α.compProj s| := abs_add_le (zbase s) (α.compProj s)
    dsimp [M]; constructor <;> linarith only [hz_lo, hz_hi, hu_s, htri_lo, htri_hi]
  have hz_ne : ∀ s ∈ Set.Icc 0 Tmax, z s ≠ 0 := fun s hs ↦
    abs_pos.mp (lt_of_lt_of_le (half_pos hm_z_pos) (hz_bounds s hs).1)
  let x : ℝ → ℝ := fun s ↦ L + driftSignal q₀ δ s + (z s)⁻¹
  have hys : ∀ s, x s - L - driftSignal q₀ δ s = (z s)⁻¹ := fun s ↦ by dsimp [x]; ring
  refine ⟨x, ⟨(continuousOn_const.add (continuous_driftSignal q₀ δ).continuousOn).add
      ((((by dsimp [zbase]; fun_prop : Continuous zbase).add
        α.continuous_compProj).continuousOn).inv₀ (fun s hs ↦ hz_ne s hs)),
    fun s hs ↦ ?_⟩, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hadd : HasDerivWithinAt (fun u ↦ L + driftSignal q₀ δ u) (-δ * driftSignal q₀ δ s)
        (Set.Icc 0 Tmax) s := by
      convert ((hasDerivAt_const s L).fun_add
        (hasDerivAt_driftSignal q₀ δ s)).hasDerivWithinAt using 1; ring
    have hz_deriv : HasDerivWithinAt z (Real.sin (ω * s) + g s (α.compProj s))
        (Set.Icc 0 Tmax) s := (hzbase_deriv s).hasDerivWithinAt.fun_add (hu_deriv s hs)
    convert hadd.fun_add (hz_deriv.fun_inv (hz_ne s hs)) using 1
    have hzs := hz_ne s hs
    have hg_val : g s (α.compProj s) = 2 * ε * Real.sin (ω * s) ^ 2 * z s -
        δ * driftSignal q₀ δ s * z s ^ 2 + ε ^ 2 * Real.sin (ω * s) ^ 3 * z s ^ 2 := rfl
    rw [hys s, hg_val]; field_simp [hzs]; ring
  · change L + driftSignal q₀ δ 0 + (zbase 0 + α.compProj 0)⁻¹ = L + q₀ + y₀
    rw [driftSignal_zero, show zbase 0 = c₀ by dsimp [zbase]; simp, hu0, add_zero]
    dsimp [c₀]; rw [inv_inv]
  · rw [hys s, abs_inv]
    exact inv_anti₀ (abs_pos.mpr (hz_ne s hs)) (hz_bounds s hs).2
  · rw [hys s, inv_inv]; exact hz_bounds s hs

/-- Existence, uniqueness, and uniform signed reciprocal box bounds for solutions of the full
drift-modified extremum seeking loop ODE (14) on $[0, T_{\max}]$ for all sufficiently small
$|\epsilon|$ and $\delta \ge 0$, covering both non-crossing regimes $y_0 > 0$ and
$-\frac{\omega}{2} < y_0 < 0$. -/
theorem drift_loop_exists_unique_small_eps_delta {ω y₀ Tmax : ℝ} (L q₀ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hTmax : 0 ≤ Tmax) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    ∃ ε₀ > 0, ∃ δ₀ > 0, ∀ ε δ : ℝ, |ε| ≤ ε₀ → 0 ≤ δ → δ ≤ δ₀ →
      ∃ x : ℝ → ℝ,
        IsDriftLoopSolOn L ε ω q₀ δ Tmax x ∧ x 0 = L + q₀ + y₀ ∧
        (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
        (∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |(x s - L - driftSignal q₀ δ s)⁻¹| ∧
          |(x s - L - driftSignal q₀ δ s)⁻¹| ≤ M) ∧
        (∀ x' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ Tmax x' → x' 0 = L + q₀ + y₀ →
          Set.EqOn x' x (Set.Icc 0 Tmax)) := by
  intro c₀ m_z M y_min
  obtain ⟨hm_z_pos, _⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let C_eps : ℝ := 2 * M + M ^ 2; let C_del : ℝ := |q₀| * M ^ 2 + 1
  let ε₀ : ℝ := min 1 (m_z / (4 * C_eps * (Tmax + 1)))
  let δ₀ : ℝ := m_z / (4 * C_del * (Tmax + 1))
  refine ⟨ε₀, lt_min zero_lt_one (by positivity), δ₀, by positivity, fun ε δ hε hδ0 hδ1 ↦ ?_⟩
  have hε_bd : C_eps * |ε| * Tmax ≤ m_z / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C_eps * (Tmax + 1))).mp
      (hε.trans (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  have hδ_bd : δ * |q₀| * M ^ 2 * Tmax ≤ m_z / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C_del * (Tmax + 1))).mp hδ1
    have hle : δ * |q₀| * M ^ 2 ≤ δ * C_del := by dsimp [C_del]; nlinarith [hδ0]
    nlinarith [mul_nonneg hδ0 (by positivity : 0 ≤ C_del)]
  obtain ⟨x, hx_sol, hx0, hy_lo, hz_box⟩ := drift_loop_picard_on L q₀ ε δ hω hy₀ hTmax hδ0
    (hε.trans (min_le_left _ _)) hε_bd hδ_bd
  exact ⟨x, hx_sol, hx0, hy_lo, hz_box,
    fun x' hx' hx'0 ↦ drift_loop_unique_on hx_sol hx' (hx'0.trans hx0.symm)⟩

private theorem drift_riccati_picard_on {ω y₀ Tmax : ℝ} (q₀ ε δ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hTmax : 0 ≤ Tmax)
    (hδ : 0 ≤ δ)
    (hε_bd :
      (2 * (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) +
        (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) ^ 2) * |ε| * Tmax ≤
      min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 4)
    (hδ_bd :
      δ * |q₀| * (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) ^ 2 * Tmax ≤
      min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 4) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    ∃ z : ℝ → ℝ,
      IsDriftRiccatiSolOn ε ω q₀ δ Tmax z ∧ z 0 = y₀⁻¹ ∧
      (∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |z s| ∧ |z s| ≤ M) := by
  intro c₀ m_z M
  obtain ⟨hm_z_pos, hzbase_abs⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let zbase : ℝ → ℝ := fun s ↦ c₀ + (1 - Real.cos (ω * s)) / ω
  have hzbase_deriv : ∀ s : ℝ, HasDerivAt zbase (Real.sin (ω * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    convert (((hasDerivAt_const s (1 : ℝ)).sub
      ((Real.hasDerivAt_cos (ω * s)).comp s h1)).div_const ω).const_add c₀ using 1
    · ext u; rfl
    · field_simp [hω.ne']; ring
  have hsin_pow : ∀ s : ℝ, ∀ k : ℕ, |Real.sin (ω * s) ^ k| ≤ 1 := fun s k ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  let g : ℝ → ℝ → ℝ := fun s u ↦
    2 * ε * Real.sin (ω * s) ^ 2 * (zbase s + u) -
      δ * driftSignal q₀ δ s * (zbase s + u) ^ 2
  let a : NNReal := ⟨m_z / 2, by positivity⟩
  let L_bnd : NNReal := ⟨(2 * M + M ^ 2) * |ε| + δ * |q₀| * M ^ 2, by positivity⟩
  let K_lip : NNReal := ⟨2 * |ε| + δ * |q₀| * (2 * M), by positivity⟩
  have hzu_bound : ∀ s : ℝ, ∀ u ∈ Metric.closedBall (0 : ℝ) (a : ℝ),
      |zbase s + u| ≤ M := fun s u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    change |u| ≤ m_z / 2 at hu
    exact (abs_add_le (zbase s) u).trans (by
      dsimp [M]; linarith only [(hzbase_abs s).2, hu])
  let t₀ : Set.Icc (0 : ℝ) Tmax := ⟨0, ⟨le_rfl, hTmax⟩⟩
  have hPL : IsPicardLindelof g t₀ (0 : ℝ) a 0 L_bnd K_lip := by
    refine ⟨?_, fun _ _ ↦ by dsimp [g, zbase]; have := continuous_driftSignal q₀ δ; fun_prop,
        ?_, ?_⟩
    · intro s hs; refine LipschitzOnWith.of_dist_le_mul (fun u hu v hv ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : g s u - g s v = (2 * ε * Real.sin (ω * s) ^ 2 -
          δ * driftSignal q₀ δ s * ((zbase s + u) + (zbase s + v))) * (u - v) := by
        dsimp [g]; ring
      rw [hdiff, abs_mul]
      have hq := abs_driftSignal_le_of_nonneg q₀ hδ hs.1
      have hsum : |(zbase s + u) + (zbase s + v)| ≤ 2 * M :=
        (abs_add_le _ _).trans (by linarith [hzu_bound s u hu, hzu_bound s v hv])
      have h1 : |2 * ε * Real.sin (ω * s) ^ 2| ≤ 2 * |ε| := by
        rw [abs_mul, abs_mul, abs_two]
        exact (mul_le_mul_of_nonneg_left (hsin_pow s 2) (by positivity)).trans (by rw [mul_one])
      have h2 : |δ * driftSignal q₀ δ s * ((zbase s + u) + (zbase s + v))| ≤
          δ * |q₀| * (2 * M) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq hδ) hsum (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
    · intro s hs u hu; rw [Real.norm_eq_abs]
      change |g s u| ≤ (2 * M + M ^ 2) * |ε| + δ * |q₀| * M ^ 2
      have hq := abs_driftSignal_le_of_nonneg q₀ hδ hs.1; have hzu := hzu_bound s u hu
      have hsq : |(zbase s + u) ^ 2| ≤ M ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hzu 2
      have h1 : |2 * ε * Real.sin (ω * s) ^ 2 * (zbase s + u)| ≤ 2 * |ε| * M := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        exact mul_le_mul ((mul_le_mul_of_nonneg_left (hsin_pow s 2) (by positivity)).trans
          (by rw [mul_one])) hzu (abs_nonneg _) (by positivity)
      have h2 : |δ * driftSignal q₀ δ s * (zbase s + u) ^ 2| ≤ δ * |q₀| * M ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hδ]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq hδ) hsq (abs_nonneg _) (by positivity)
      have htri := (abs_sub _ _).trans (add_le_add h1 h2)
      have hM2 : 0 ≤ M ^ 2 * |ε| := by positivity
      change |g s u| ≤ _ at htri; linarith
    · change ((2 * M + M ^ 2) * |ε| + δ * |q₀| * M ^ 2) * max (Tmax - 0) (0 - 0) ≤ m_z / 2 - 0
      rw [sub_zero, sub_zero, max_eq_left hTmax]
      dsimp [M, m_z, c₀] at hε_bd hδ_bd ⊢; linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  have hu0 : α.compProj 0 = 0 := by
    change α.compProj (t₀ : ℝ) = 0; rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hu_ball : ∀ s ∈ Set.Icc 0 Tmax, |α.compProj s| ≤ m_z / 2 := fun s _ ↦ by
    have hmem := α.compProj_mem_closedBall (t := s) hPL.mul_max_le
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hu_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt α.compProj (g s (α.compProj s)) (Set.Icc 0 Tmax) s := fun s hs ↦ by
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'; nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  let z : ℝ → ℝ := fun s ↦ zbase s + α.compProj s
  have hz_bounds : ∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |z s| ∧ |z s| ≤ M := fun s hs ↦ by
    obtain ⟨hz_lo, hz_hi⟩ := hzbase_abs s
    have hu_s : |α.compProj s| ≤ m_z / 2 := hu_ball s hs
    have htri_lo : |zbase s| ≤ |z s| + |α.compProj s| := by
      have h1 := abs_add_le (z s) (-α.compProj s)
      simpa [z, abs_neg] using h1
    have htri_hi : |z s| ≤ |zbase s| + |α.compProj s| := abs_add_le (zbase s) (α.compProj s)
    dsimp [M]; constructor <;> linarith only [hz_lo, hz_hi, hu_s, htri_lo, htri_hi]
  refine ⟨z, ⟨((by dsimp [zbase]; fun_prop : Continuous zbase).add
      α.continuous_compProj).continuousOn, fun s hs ↦ ?_⟩, ?_, hz_bounds⟩
  · convert (hzbase_deriv s).hasDerivWithinAt.fun_add (hu_deriv s hs) using 1
    dsimp [g, z]; ring
  · change zbase 0 + α.compProj 0 = y₀⁻¹
    rw [show zbase 0 = c₀ by dsimp [zbase]; simp, hu0, add_zero]

/-- Existence, uniqueness, and uniform box bounds for solutions of the first-order drift Riccati
ODE (15) on $[0, T_{\max}]$ for all sufficiently small $|\epsilon|$ and $\delta \ge 0$, covering
both non-crossing regimes $y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$. -/
theorem drift_riccati_exists_unique_small_eps_delta {ω y₀ Tmax : ℝ} (q₀ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hTmax : 0 ≤ Tmax) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    ∃ ε₀ > 0, ∃ δ₀ > 0, ∀ ε δ : ℝ, |ε| ≤ ε₀ → 0 ≤ δ → δ ≤ δ₀ →
      ∃ z : ℝ → ℝ,
        IsDriftRiccatiSolOn ε ω q₀ δ Tmax z ∧ z 0 = y₀⁻¹ ∧
        (∀ s ∈ Set.Icc 0 Tmax, m_z / 2 ≤ |z s| ∧ |z s| ≤ M) ∧
        (∀ z' : ℝ → ℝ, IsDriftRiccatiSolOn ε ω q₀ δ Tmax z' → z' 0 = y₀⁻¹ →
          Set.EqOn z' z (Set.Icc 0 Tmax)) := by
  intro c₀ m_z M
  obtain ⟨hm_z_pos, _⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let C_eps : ℝ := 2 * M + M ^ 2; let C_del : ℝ := |q₀| * M ^ 2 + 1
  let ε₀ : ℝ := min 1 (m_z / (4 * C_eps * (Tmax + 1)))
  let δ₀ : ℝ := m_z / (4 * C_del * (Tmax + 1))
  refine ⟨ε₀, lt_min zero_lt_one (by positivity), δ₀, by positivity, fun ε δ hε hδ0 hδ1 ↦ ?_⟩
  have hε_bd : C_eps * |ε| * Tmax ≤ m_z / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C_eps * (Tmax + 1))).mp
      (hε.trans (min_le_right _ _))
    nlinarith [abs_nonneg ε]
  have hδ_bd : δ * |q₀| * M ^ 2 * Tmax ≤ m_z / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C_del * (Tmax + 1))).mp hδ1
    have hle : δ * |q₀| * M ^ 2 ≤ δ * C_del := by dsimp [C_del]; nlinarith [hδ0]
    nlinarith [mul_nonneg hδ0 (by positivity : 0 ≤ C_del)]
  obtain ⟨z, hz_sol, hz0, hz_box⟩ := drift_riccati_picard_on q₀ ε δ hω hy₀ hTmax hδ0 hε_bd hδ_bd
  exact ⟨z, hz_sol, hz0, hz_box,
    fun z' hz' hz'0 ↦ drift_riccati_unique_on_Icc hz' hz_sol (hz'0.trans hz0.symm)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `drift_full_loop_sub_riccati_bound`,
`drift_full_loop_y_sub_riccati_inv_bound`, and `drift_full_loop_sub_riccati_isBigO_eps_sq` on
$[0, T_{\max}]$ across both non-crossing regimes $y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$. -/
theorem drift_full_loop_sub_riccati_witness (L q₀ : ℝ) {ω y₀ Tmax : ℝ}
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hTmax : 0 ≤ Tmax) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    let z_min : ℝ := m_z / 2
    let Zmax : ℝ := M
    0 < y_min ∧ 0 < z_min ∧ 0 ≤ Zmax ∧
    ∃ ε₀ > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioc 0 δ₀,
      ∃ x_full z_ricc : ℝ → ℝ → ℝ,
        (∀ ε : ℝ, |ε| ≤ ε₀ →
          IsDriftLoopSolOn L ε ω q₀ δ Tmax (x_full ε) ∧
          IsDriftRiccatiSolOn ε ω q₀ δ Tmax (z_ricc ε) ∧
          z_ricc ε 0 = (x_full ε 0 - L - q₀)⁻¹ ∧
          (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x_full ε s - L - driftSignal q₀ δ s|) ∧
          (∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z_ricc ε s| ∧ |z_ricc ε s| ≤ Zmax)) ∧
        (∀ᶠ ε : ℝ in nhds 0,
          IsDriftLoopSolOn L ε ω q₀ δ Tmax (x_full ε) ∧
          IsDriftRiccatiSolOn ε ω q₀ δ Tmax (z_ricc ε) ∧
          z_ricc ε 0 = (x_full ε 0 - L - q₀)⁻¹ ∧
          (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x_full ε s - L - driftSignal q₀ δ s|) ∧
          (∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z_ricc ε s| ∧ |z_ricc ε s| ≤ Zmax)) ∧
        (∃ ε ∈ Set.Ioc 0 ε₀,
          Tmax * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 ≤ z_min / 2) := by
  classical
  intro c₀ m_z M y_min z_min Zmax
  obtain ⟨hm_z_pos, _⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hy_min_pos : 0 < y_min := by dsimp [y_min]; positivity
  have hz_min_pos : 0 < z_min := by dsimp [z_min]; positivity
  have hZmax_nn : 0 ≤ Zmax := by dsimp [Zmax]; positivity
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, hx_ex⟩ :=
    drift_loop_exists_unique_small_eps_delta L q₀ hω hy₀ hTmax
  obtain ⟨ε₂, hε₂, δ₂, hδ₂, hz_ex⟩ :=
    drift_riccati_exists_unique_small_eps_delta q₀ hω hy₀ hTmax
  let ε₀ : ℝ := min ε₁ ε₂
  let δ₀ : ℝ := min δ₁ δ₂
  have hε₀_pos : 0 < ε₀ := lt_min hε₁ hε₂
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ hδ₂
  refine ⟨hy_min_pos, hz_min_pos, hZmax_nn, ε₀, hε₀_pos, δ₀, hδ₀_pos, fun δ hδ ↦ ?_⟩
  let x_full : ℝ → ℝ → ℝ := fun ε ↦
    if hε : |ε| ≤ ε₀ then
      (hx_ex ε δ (hε.trans (min_le_left _ _)) hδ.1.le
        (hδ.2.trans (min_le_left _ _))).choose
    else fun _ ↦ 0
  let z_ricc : ℝ → ℝ → ℝ := fun ε ↦
    if hε : |ε| ≤ ε₀ then
      (hz_ex ε δ (hε.trans (min_le_right _ _)) hδ.1.le
        (hδ.2.trans (min_le_right _ _))).choose
    else fun _ ↦ 0
  have hball : ∀ ε : ℝ, |ε| ≤ ε₀ →
      IsDriftLoopSolOn L ε ω q₀ δ Tmax (x_full ε) ∧
      IsDriftRiccatiSolOn ε ω q₀ δ Tmax (z_ricc ε) ∧
      z_ricc ε 0 = (x_full ε 0 - L - q₀)⁻¹ ∧
      (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x_full ε s - L - driftSignal q₀ δ s|) ∧
      (∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z_ricc ε s| ∧ |z_ricc ε s| ≤ Zmax) := by
    intro ε hε
    have hx_spec := (hx_ex ε δ (hε.trans (min_le_left _ _)) hδ.1.le
      (hδ.2.trans (min_le_left _ _))).choose_spec
    have hz_spec := (hz_ex ε δ (hε.trans (min_le_right _ _)) hδ.1.le
      (hδ.2.trans (min_le_right _ _))).choose_spec
    have hx_eq : x_full ε = (hx_ex ε δ (hε.trans (min_le_left _ _)) hδ.1.le
        (hδ.2.trans (min_le_left _ _))).choose := by dsimp only [x_full]; split_ifs; rfl
    have hz_eq : z_ricc ε = (hz_ex ε δ (hε.trans (min_le_right _ _)) hδ.1.le
        (hδ.2.trans (min_le_right _ _))).choose := by dsimp only [z_ricc]; split_ifs; rfl
    rw [hx_eq, hz_eq]
    refine ⟨hx_spec.1, hz_spec.1, ?_, hx_spec.2.2.1, hz_spec.2.2.1⟩
    rw [hz_spec.2.1, hx_spec.2.1]; ring_nf
  have hnhds : ∀ᶠ ε : ℝ in nhds 0,
      IsDriftLoopSolOn L ε ω q₀ δ Tmax (x_full ε) ∧
      IsDriftRiccatiSolOn ε ω q₀ δ Tmax (z_ricc ε) ∧
      z_ricc ε 0 = (x_full ε 0 - L - q₀)⁻¹ ∧
      (∀ s ∈ Set.Icc 0 Tmax, y_min ≤ |x_full ε s - L - driftSignal q₀ δ s|) ∧
      (∀ s ∈ Set.Icc 0 Tmax, z_min ≤ |z_ricc ε s| ∧ |z_ricc ε s| ≤ Zmax) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε₀_pos] with ε hε
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hε
    exact hball ε hε
  let C : ℝ := Tmax * (y_min⁻¹) ^ 2 *
    Real.exp ((2 * ε₀ + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let ε : ℝ := min (min ε₀ 1) (z_min / (2 * C))
  have hε_pos : 0 < ε := lt_min (lt_min hε₀_pos zero_lt_one) (by positivity)
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith [hε_pos.le, hε_le_one]
  have hsmall : Tmax * (y_min⁻¹) ^ 2 *
      Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2 ≤ z_min / 2 := by
    have hexp_le : Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) ≤
        Real.exp ((2 * ε₀ + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) := by
      apply Real.exp_le_exp.mpr
      rw [abs_of_pos hε_pos]
      gcongr
    have hcoeff_le : Tmax * (y_min⁻¹) ^ 2 *
        Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) ≤ C := by
      have h1 : Tmax * (y_min⁻¹) ^ 2 *
          Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) ≤
          Tmax * (y_min⁻¹) ^ 2 * Real.exp ((2 * ε₀ + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) := by
        gcongr
      dsimp [C]; linarith
    calc Tmax * (y_min⁻¹) ^ 2 *
          Real.exp ((2 * |ε| + δ * |q₀| * (y_min⁻¹ + Zmax)) * Tmax) * ε ^ 2
        ≤ C * ε ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hε_sq_le hC_pos.le
      _ ≤ C * (z_min / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = z_min / 2 := by field_simp [hC_pos.ne']
  exact ⟨x_full, z_ricc, hball, hnhds, ⟨ε, ⟨hε_pos, hε_le_ε₀⟩, hsmall⟩⟩

/-- Concrete non-degenerate positive-parameter witness ($L = 0, q_0 = 1, \omega = 1, y_0 = 1,
T_{\max} = 1$) instantiating `drift_full_loop_sub_riccati_witness` and verifying that
`drift_full_loop_sub_riccati_bound`, `drift_full_loop_y_sub_riccati_inv_bound`, and
`drift_full_loop_sub_riccati_isBigO_eps_sq` apply cleanly to the resulting full-loop and
Riccati solutions. -/
theorem drift_full_loop_sub_riccati_nonzero_witness :
    let y_min : ℝ := 2 / 7
    let z_min : ℝ := 1 / 2
    let Zmax : ℝ := 7 / 2
    ∃ δ > 0, ∃ ε > 0, ∃ x_full z_ricc : ℝ → ℝ → ℝ,
      IsDriftLoopSolOn 0 ε 1 1 δ 1 (x_full ε) ∧
      IsDriftRiccatiSolOn ε 1 1 δ 1 (z_ricc ε) ∧
      z_ricc ε 0 = (x_full ε 0 - 0 - 1)⁻¹ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        |(x_full ε s - 0 - driftSignal 1 δ s)⁻¹ - z_ricc ε s| ≤
          1 * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * |ε| + δ * |1| * (y_min⁻¹ + Zmax)) * 1) * ε ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        |(x_full ε s - 0 - driftSignal 1 δ s) - (z_ricc ε s)⁻¹| ≤
          (2 / z_min ^ 2) * (1 * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * |ε| + δ * |1| * (y_min⁻¹ + Zmax)) * 1) * ε ^ 2)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        (fun e : ℝ ↦ (x_full e s - 0 - driftSignal 1 δ s)⁻¹ - z_ricc e s) =O[nhds 0]
            (fun e : ℝ ↦ e ^ 2) ∧
          (fun e : ℝ ↦ (x_full e s - 0 - driftSignal 1 δ s) - (z_ricc e s)⁻¹) =O[nhds 0]
            (fun e : ℝ ↦ e ^ 2)) := by
  intro y_min z_min Zmax
  obtain ⟨hy_min, hz_min, hZmax, ε₀, _, δ₀, hδ₀_pos, hδ_for⟩ :=
    drift_full_loop_sub_riccati_witness 0 1 (ω := 1) (y₀ := 1) (Tmax := 1)
      one_pos (Or.inl one_pos) zero_le_one
  have hy_eq : (|((1 : ℝ)⁻¹)| + 2 / 1 + min |((1 : ℝ)⁻¹)| |((1 : ℝ)⁻¹) + 2 / 1| / 2)⁻¹ =
      y_min := by dsimp [y_min]; norm_num
  have hz_eq : min |((1 : ℝ)⁻¹)| |((1 : ℝ)⁻¹) + 2 / 1| / 2 = z_min := by dsimp [z_min]; norm_num
  have hZ_eq : |((1 : ℝ)⁻¹)| + 2 / 1 + min |((1 : ℝ)⁻¹)| |((1 : ℝ)⁻¹) + 2 / 1| / 2 =
      Zmax := by dsimp [Zmax]; norm_num
  rw [hy_eq] at hy_min hδ_for
  rw [hZ_eq] at hZmax hδ_for
  rw [hz_eq] at hz_min hδ_for
  obtain ⟨x_full, z_ricc, hball, hnhds, ⟨ε, hε, hsmall⟩⟩ := hδ_for δ₀ ⟨hδ₀_pos, le_rfl⟩
  obtain ⟨hx_sol, hz_sol, hinit, hy_lo, hz_box⟩ := hball ε (by rw [abs_of_pos hε.1]; exact hε.2)
  have hz_lo : ∀ s ∈ Set.Icc (0 : ℝ) 1, z_min ≤ |z_ricc ε s| := fun s hs ↦ (hz_box s hs).1
  have hz_hi : ∀ s ∈ Set.Icc (0 : ℝ) 1, |z_ricc ε s| ≤ Zmax := fun s hs ↦ (hz_box s hs).2
  exact ⟨δ₀, hδ₀_pos, ε, hε.1, x_full, z_ricc, hx_sol, hz_sol, hinit,
    drift_full_loop_sub_riccati_bound 0 ε 1 1 δ₀ 1 y_min Zmax hδ₀_pos.le zero_le_one
      hy_min hZmax hx_sol hz_sol hinit hy_lo hz_hi,
    drift_full_loop_y_sub_riccati_inv_bound 0 ε 1 1 δ₀ 1 y_min z_min Zmax hδ₀_pos.le zero_le_one
      hy_min hz_min hZmax hx_sol hz_sol hinit hy_lo hz_lo hz_hi hsmall,
    fun s hs ↦ drift_full_loop_sub_riccati_isBigO_eps_sq 0 1 1 δ₀ 1 y_min z_min Zmax
      hδ₀_pos.le zero_le_one hy_min hz_min hZmax hnhds hs⟩

/-- Existence, uniqueness, and uniform signed reciprocal box bounds for solutions of the full
drift-modified extremum seeking loop ODE (14) on the convergence horizon $[0, \frac{1}{2\delta}]$
for any $\delta > 0$, sufficiently small $|\epsilon|$, $y_0 > 0$ or $-\frac{\omega}{2} < y_0 < 0$,
and $|q_0| \le \frac{m_z}{2 M^2}$. -/
theorem drift_loop_exists_unique_on_horizon {ω y₀ δ : ℝ} (L q₀ : ℝ)
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hδ : 0 < δ)
    (hq₀ : |q₀| ≤ min |y₀⁻¹| |y₀⁻¹ + 2 / ω| /
      (2 * (|y₀⁻¹| + 2 / ω + min |y₀⁻¹| |y₀⁻¹ + 2 / ω| / 2) ^ 2)) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ x : ℝ → ℝ,
        IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x ∧ x 0 = L + q₀ + y₀ ∧
        (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
        (∀ s ∈ Set.Icc 0 (driftHorizon δ), m_z / 2 ≤ |(x s - L - driftSignal q₀ δ s)⁻¹| ∧
          |(x s - L - driftSignal q₀ δ s)⁻¹| ≤ M) ∧
        (∀ x' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x' → x' 0 = L + q₀ + y₀ →
          Set.EqOn x' x (Set.Icc 0 (driftHorizon δ))) := by
  intro c₀ m_z M y_min
  obtain ⟨hm_z_pos, _⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  let C_eps : ℝ := 2 * M + M ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hC_eps : 0 < C_eps := by positivity
  let ε₀ : ℝ := min 1 (m_z * δ / (2 * C_eps))
  refine ⟨ε₀, lt_min zero_lt_one (by positivity), fun ε hε ↦ ?_⟩
  have hε_bd : C_eps * |ε| * driftHorizon δ ≤ m_z / 4 := by
    have hmul : C_eps * |ε| ≤ m_z * δ / 2 :=
      (mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hC_eps.le).trans_eq
        (by field_simp [hC_eps.ne'])
    rw [driftHorizon_def]
    calc C_eps * |ε| * (1 / (2 * δ)) ≤ (m_z * δ / 2) * (1 / (2 * δ)) := by gcongr
      _ = m_z / 4 := by field_simp [hδ.ne']; ring
  have hδ_bd : δ * |q₀| * M ^ 2 * driftHorizon δ ≤ m_z / 4 := by
    have hmul : |q₀| * M ^ 2 ≤ m_z / 2 := by
      have hbd : m_z / (2 * M ^ 2) * M ^ 2 = m_z / 2 := by
        field_simp [hM_pos.ne']
      exact (mul_le_mul_of_nonneg_right hq₀ (sq_nonneg M)).trans_eq hbd
    rw [driftHorizon_def]
    calc δ * |q₀| * M ^ 2 * (1 / (2 * δ)) = (|q₀| * M ^ 2) / 2 := by field_simp [hδ.ne']
      _ ≤ (m_z / 2) / 2 := by gcongr
      _ = m_z / 4 := by ring
  obtain ⟨x, hx_sol, hx0, hy_lo, hz_box⟩ := drift_loop_picard_on L q₀ ε δ hω hy₀
    (by rw [driftHorizon_def]; positivity) hδ.le (hε.trans (min_le_left _ _)) hε_bd hδ_bd
  exact ⟨x, hx_sol, hx0, hy_lo, hz_box,
    fun x' hx' hx'0 ↦ drift_loop_unique_on hx_sol hx' (hx'0.trans hx0.symm)⟩

/-! ### Part 2: End-to-End Proposition III.2 on Full Drift Loop Solutions -/

/-- Direct end-to-end Proposition III.2 on actual solutions of the full
drift-modified extremum seeking loop ODE (14). -/
theorem drifttheorem_full_loop_bound (L ε ω q₀ δ z₀_init y_min : ℝ)
    (hε : 0 < ε) (hεδ : ε < δ) (hω : 0 < ω) (hy_min : 0 < y_min)
    (hΓ : driftGamma ε ω q₀ δ z₀_init < 1)
    (hcrit : 4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω z₀_init * δ ≤ 1)
    {x : ℝ → ℝ} (hx : IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x)
    (hinit : z₀_init = (x 0 - L - q₀)⁻¹)
    (hy_lo : ∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x s - L - driftSignal q₀ δ s|) :
    ∃ P : ℕ → ℕ → ℝ → ℝ,
      (∀ j k : ℕ, Function.Periodic (P j k) (2 * Real.pi / ω) ∧ Continuous (P j k)) ∧
      ∀ s ∈ Set.Icc 0 (driftHorizon δ),
        Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
          ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P j k s) ∧
        |(x s - L - driftSignal q₀ δ s)⁻¹ -
          ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P j k s| ≤
          driftHorizon δ * (y_min⁻¹) ^ 2 *
            Real.exp ((2 * ε + δ * |q₀| * (y_min⁻¹ + 2 * driftAlphaZero ε ω δ z₀_init)) *
              driftHorizon δ) * ε ^ 2 := by
  have hδ : 0 < δ := hε.trans hεδ
  let z : ℝ → ℝ := fun s ↦ ∑' n : ℕ, driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n
  obtain ⟨hz0, hz_sol⟩ := drift_perturbSeries_solves_riccati hε hεδ hω hΓ
  have hhier := driftPerturbSeq_isHierarchy (ε := ε) (q₀ := q₀) (δ := δ) (z₀_init := z₀_init)
    hω.ne'
  have hconv := suppconvergencelemma hε hεδ hω hhier hΓ
  have hα_sum := drift_alpha_summable hδ hδ.le
    ((drift_four_C_alpha0_delta_le_gamma hε hεδ.le hω).trans hΓ.le)
  have hz_hi : ∀ s ∈ Set.Icc 0 (driftHorizon δ), |z s| ≤ 2 * driftAlphaZero ε ω δ z₀_init := by
    intro s hs
    have hnorm : Summable (fun n : ℕ ↦ ‖driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n‖) := by
      simpa only [Real.norm_eq_abs] using (hconv.2 s hs).1
    have hle1 : |z s| ≤ ∑' n : ℕ, |driftPerturbSeq ε ω q₀ δ z₀_init n s * δ ^ n| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    refine hle1.trans ((Summable.tsum_le_tsum (fun n ↦ ?_) (hconv.2 s hs).1 hα_sum.1).trans
      hα_sum.2)
    rw [abs_mul, abs_of_pos (pow_pos hδ n)]
    exact mul_le_mul_of_nonneg_right
      ((drift_un_le_alpha hε hεδ.le hω hhier n).2 s hs) (pow_nonneg hδ.le n)
  obtain ⟨P, hP_per_cont, hP_resum⟩ := drifttheorem_of_bound hε hεδ hω hcrit
  refine ⟨P, hP_per_cont, fun s hs ↦ ?_⟩
  obtain ⟨_, hsum_mode, hsum_eq⟩ := hP_resum s hs.1
  have hbd := drift_full_loop_sub_riccati_bound L ε ω q₀ δ (driftHorizon δ) y_min
    (2 * driftAlphaZero ε ω δ z₀_init) hδ.le (by rw [driftHorizon_def]; positivity) hy_min
    (by rw [driftAlphaZero_def, driftHorizon_def]; positivity)
    hx hz_sol (hz0.trans hinit) hy_lo hz_hi s hs
  rw [abs_of_pos hε, hsum_eq] at hbd; exact ⟨hsum_mode, hbd⟩

/-- Non-vacuity witness for `drifttheorem_full_loop_bound` across both non-crossing regimes
$y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$ (including $q_0 = 0$ and $q_0 > 0$). -/
theorem drifttheorem_full_loop_exists_witness (L : ℝ) {ω y₀ δ : ℝ}
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hδ : 0 < δ) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    ∃ ε > 0, ε < δ ∧ ∃ Qmax > 0, ∀ q₀ : ℝ, |q₀| ≤ Qmax →
      ∃ x : ℝ → ℝ,
        IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x ∧ x 0 = L + q₀ + y₀ ∧
        (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
        driftGamma ε ω q₀ δ ((x 0 - L - q₀)⁻¹) < 1 ∧
        4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω ((x 0 - L - q₀)⁻¹) * δ ≤ 1 ∧
        (∃ P : ℕ → ℕ → ℝ → ℝ,
          (∀ j k : ℕ, Function.Periodic (P j k) (2 * Real.pi / ω) ∧ Continuous (P j k)) ∧
          ∀ s ∈ Set.Icc 0 (driftHorizon δ),
            Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
              ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P j k s) ∧
            |(x s - L - driftSignal q₀ δ s)⁻¹ -
              ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
                ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P j k s| ≤
              driftHorizon δ * (y_min⁻¹) ^ 2 * Real.exp ((2 * ε + δ * |q₀| *
                (y_min⁻¹ + 2 * driftAlphaZero ε ω δ ((x 0 - L - q₀)⁻¹))) *
                driftHorizon δ) * ε ^ 2) := by
  intro c₀ m_z M y_min
  obtain ⟨hm_z_pos, _⟩ := drift_signed_zbase_bounds hω hy₀
  change 0 < m_z at hm_z_pos
  let C_eps : ℝ := 2 * M + M ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hC_eps : 0 < C_eps := by positivity
  let ε : ℝ := min (δ / 2) (min 1 (m_z * δ / (2 * C_eps)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (lt_min zero_lt_one (by positivity))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε_bd : C_eps * |ε| * driftHorizon δ ≤ m_z / 4 := by
    have hmul : C_eps * ε ≤ m_z * δ / 2 :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        hC_eps.le).trans_eq (by field_simp [hC_eps.ne'])
    rw [abs_of_pos hε_pos, driftHorizon_def]
    calc C_eps * ε * (1 / (2 * δ)) ≤ (m_z * δ / 2) * (1 / (2 * δ)) := by gcongr
      _ = m_z / 4 := by field_simp [hδ.ne']; ring
  let G_coeff : ℝ := 24 * Real.exp (2 * ε / ω) * (|c₀| + 1 / δ)
  let K_coeff : ℝ := 4 * driftModeOpConst ε ω δ * driftModeBoundZero ε ω c₀ * δ
  have hG_pos : 0 < G_coeff := by dsimp [G_coeff]; positivity
  have hK_pos : 0 < K_coeff := by
    dsimp [K_coeff]; rw [driftModeOpConst_def, driftModeBoundZero_def]
    have h1 : 0 < 2 * Real.exp (ε / ω) / (δ - ε) := div_pos (by positivity) (by linarith)
    have h2 : 0 < |c₀| * Real.exp (ε / (2 * ω)) + 2 * Real.exp (ε / ω) / ε :=
      add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    positivity
  let Qmax : ℝ := min (m_z / (2 * M ^ 2)) (min (1 / (2 * G_coeff)) (1 / K_coeff))
  refine ⟨ε, hε_pos, hεδ, Qmax, lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    fun q₀ hq₀ ↦ ?_⟩
  have hδ_bd : δ * |q₀| * M ^ 2 * driftHorizon δ ≤ m_z / 4 := by
    have hmul : |q₀| * M ^ 2 ≤ m_z / 2 :=
      (mul_le_mul_of_nonneg_right (hq₀.trans (min_le_left _ _)) (sq_nonneg M)).trans_eq
        (by field_simp [hM_pos.ne'])
    rw [driftHorizon_def]
    calc δ * |q₀| * M ^ 2 * (1 / (2 * δ)) = (|q₀| * M ^ 2) / 2 := by field_simp [hδ.ne']
      _ ≤ (m_z / 2) / 2 := by gcongr
      _ = m_z / 4 := by ring
  obtain ⟨x, hx_sol, hx0, hy_lo, _⟩ := drift_loop_picard_on L q₀ ε δ hω hy₀
    (by rw [driftHorizon_def]; positivity) hδ.le
    (by rw [abs_of_pos hε_pos]; exact (min_le_right _ _).trans (min_le_left _ _)) hε_bd hδ_bd
  have hinit_eq : (x 0 - L - q₀)⁻¹ = c₀ := by rw [hx0]; dsimp [c₀]; ring_nf
  have hΓ : driftGamma ε ω q₀ δ ((x 0 - L - q₀)⁻¹) < 1 := by
    rw [hinit_eq, driftGamma_def]
    have hmul : G_coeff * |q₀| ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hq₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
        hG_pos.le).trans_eq (by field_simp [hG_pos.ne'])
    linarith only [hmul, show 24 * Real.exp (2 * ε / ω) * |q₀| * (|c₀| + 1 / δ) = G_coeff * |q₀|
      by dsimp [G_coeff]; ring]
  have hcrit : 4 * driftModeOpConst ε ω δ * |q₀| *
      driftModeBoundZero ε ω ((x 0 - L - q₀)⁻¹) * δ ≤ 1 := by
    rw [hinit_eq]
    have hmul : K_coeff * |q₀| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hq₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
        hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
    linarith only [hmul, show 4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω c₀ * δ =
      K_coeff * |q₀| by dsimp [K_coeff]; ring]
  exact ⟨x, hx_sol, hx0, hy_lo, hΓ, hcrit, drifttheorem_full_loop_bound L ε ω q₀ δ
    ((x 0 - L - q₀)⁻¹) y_min hε_pos hεδ hω (by dsimp [y_min]; positivity)
    hΓ hcrit hx_sol rfl hy_lo⟩

/-- Non-degenerate positive-drift witness ($q_0 > 0$) for Proposition III.2 on actual solutions of
`IsDriftLoopSolOn` across $y_0 > 0$ and $-\frac{\omega}{2} < y_0 < 0$, instantiated directly from
`drifttheorem_full_loop_exists_witness`. -/
theorem drifttheorem_full_loop_nonzero_drift_witness (L : ℝ) {ω y₀ δ : ℝ}
    (hω : 0 < ω) (hy₀ : 0 < y₀ ∨ (-(ω / 2) < y₀ ∧ y₀ < 0)) (hδ : 0 < δ) :
    let c₀ : ℝ := y₀⁻¹
    let m_z : ℝ := min |c₀| |c₀ + 2 / ω|
    let M : ℝ := |c₀| + 2 / ω + m_z / 2
    let y_min : ℝ := M⁻¹
    ∃ ε > 0, ε < δ ∧ ∃ q₀ > 0, ∃ x : ℝ → ℝ,
      IsDriftLoopSolOn L ε ω q₀ δ (driftHorizon δ) x ∧ x 0 = L + q₀ + y₀ ∧
      (∀ s ∈ Set.Icc 0 (driftHorizon δ), y_min ≤ |x s - L - driftSignal q₀ δ s|) ∧
      driftGamma ε ω q₀ δ ((x 0 - L - q₀)⁻¹) < 1 ∧
      4 * driftModeOpConst ε ω δ * |q₀| * driftModeBoundZero ε ω ((x 0 - L - q₀)⁻¹) * δ ≤ 1 ∧
      (∃ P : ℕ → ℕ → ℝ → ℝ,
        (∀ j k : ℕ, Function.Periodic (P j k) (2 * Real.pi / ω) ∧ Continuous (P j k)) ∧
        ∀ s ∈ Set.Icc 0 (driftHorizon δ),
          Summable (fun j : ℕ ↦ (δ * Real.exp (-δ * s)) ^ j *
            ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P j k s) ∧
          |(x s - L - driftSignal q₀ δ s)⁻¹ -
            ∑' j : ℕ, (δ * Real.exp (-δ * s)) ^ j *
              ∑ k ∈ Finset.range (j + 2), Real.exp ((k : ℝ) * ε * s) * P j k s| ≤
            driftHorizon δ * (y_min⁻¹) ^ 2 * Real.exp ((2 * ε + δ * |q₀| *
              (y_min⁻¹ + 2 * driftAlphaZero ε ω δ ((x 0 - L - q₀)⁻¹))) *
              driftHorizon δ) * ε ^ 2) := by
  obtain ⟨ε, hε, hεδ, Qmax, hQmax, hfor⟩ := drifttheorem_full_loop_exists_witness L hω hy₀ hδ
  obtain ⟨x, hx⟩ := hfor Qmax (by rw [abs_of_pos hQmax])
  exact ⟨ε, hε, hεδ, Qmax, hQmax, x, hx⟩

/-! ### Part 3: Integral Loop Verification and End-to-End Corollary III.3 Bounds -/

/-- Any solution of the integral drift-modified extremum seeking loop equation that is continuous
on $[0, T_{\max}]$ satisfies `IsDriftLoopSolOn L ε ω q₀ δ Tmax x`. -/
theorem isDriftLoopSolOn_of_integral_loop (L ε ω q₀ δ Tmax : ℝ) {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 Tmax))
    (hloop : ∀ t ∈ Set.Icc 0 Tmax, x t = x 0 - ∫ s in (0 : ℝ)..t,
      (x s - L - driftSignal q₀ δ s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)) :
    IsDriftLoopSolOn L ε ω q₀ δ Tmax x := by
  refine ⟨hx, fun s hs ↦ ?_⟩
  let F : ℝ → ℝ := fun u ↦
    (x u - L - driftSignal q₀ δ u + ε * Real.sin (ω * u)) ^ 2 * Real.sin (ω * u)
  have hsin_cont : ContinuousOn (fun u : ℝ ↦ Real.sin (ω * u)) (Set.Icc 0 Tmax) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hF_cont : ContinuousOn F (Set.Icc 0 Tmax) := by
    have hq_cont : ContinuousOn (driftSignal q₀ δ) (Set.Icc 0 Tmax) :=
      (continuous_driftSignal q₀ δ).continuousOn
    dsimp [F]
    exact ((((hx.fun_sub continuousOn_const).fun_sub hq_cont).fun_add
      (continuousOn_const.fun_mul hsin_cont)).fun_pow 2).fun_mul hsin_cont
  have hF_int : IntervalIntegrable F MeasureTheory.volume 0 s :=
    (hF_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have : Fact (s ∈ Set.Icc 0 Tmax) := ⟨hs⟩
  have hint_deriv : HasDerivWithinAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, F τ) (F s)
      (Set.Icc 0 Tmax) s :=
    intervalIntegral.integral_hasDerivWithinAt_right hF_int
      (hF_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hF_cont s hs)
  exact (hint_deriv.const_sub (x 0)).congr hloop (hloop s hs)

private noncomputable def clampUnit (u : ℝ) : ℝ := max (-1) (min 1 u)

private theorem abs_clampUnit_le_one (u : ℝ) : |clampUnit u| ≤ 1 := by
  dsimp [clampUnit]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampUnit_zero : clampUnit 0 = 0 := by
  dsimp [clampUnit]; norm_num

private theorem clampUnit_eq_self {u : ℝ} (hu : |u| ≤ 1) : clampUnit u = u := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  dsimp [clampUnit]
  rw [min_eq_right h2, max_eq_right h1]

private theorem abs_clampUnit_sub_le (u v : ℝ) : |clampUnit u - clampUnit v| ≤ |u - v| := by
  have hle : ∀ a b : ℝ, clampUnit a - clampUnit b ≤ |a - b| := fun a b ↦ by
    have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    have h1 : min 1 a ≤ min 1 b + |a - b| := by
      rw [min_add]
      exact le_min ((min_le_left _ _).trans (by linarith [abs_nonneg (a - b)]))
        ((min_le_right _ _).trans hab)
    have h2 : max (-1) (min 1 a) ≤ max (-1) (min 1 b) + |a - b| := by
      rw [max_add]
      exact max_le (le_max_of_le_left (by linarith [abs_nonneg (a - b)]))
        (le_max_of_le_right h1)
    dsimp [clampUnit]; linarith
  exact abs_le.mpr ⟨by linarith [hle v u, abs_sub_comm u v], hle u v⟩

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

/-- Uniform $\mathcal{O}(\delta)$ Picard-Lindelöf perturbation around an arbitrary solution $h_0$
of the basic noiseless loop ODE (`IsBasicRiccatiSolOn 1 L ε ω Tmax h₀`) with $h_0(0) = L + y_0$:
there exist $\delta_0 > 0$ and $C_h \ge 0$ such that for every $\delta \in [0, \delta_0]$, the full
drift-loop ODE admits a unique solution $x$ on $[0, T_{\max}]$ with $x(0) = L + q_0 + y_0$ and
$|(x(s) - q(s)) - h_0(s)| \le C_h \delta$ uniformly for $s \in [0, T_{\max}]$. -/
theorem drift_loop_exists_near_delta_zero (L ε ω q₀ y₀ Tmax : ℝ) (hTmax : 0 ≤ Tmax)
    {h₀ : ℝ → ℝ} (hh₀ : IsBasicRiccatiSolOn 1 L ε ω Tmax h₀) (hh₀0 : h₀ 0 = L + y₀) :
    ∃ δ₀ > 0, ∃ C_h ≥ 0, ∀ δ ∈ Set.Icc 0 δ₀,
      ∃ x : ℝ → ℝ,
        IsDriftLoopSolOn L ε ω q₀ δ Tmax x ∧
        x 0 = L + q₀ + y₀ ∧
        (∀ s ∈ Set.Icc 0 Tmax, |(x s - driftSignal q₀ δ s) - h₀ s| ≤ C_h * δ) ∧
        (∀ x' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ Tmax x' → x' 0 = L + q₀ + y₀ →
          Set.EqOn x' x (Set.Icc 0 Tmax)) := by
  obtain ⟨Mh_raw, hMh_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh₀.continuousOn.sub continuousOn_const)
  let M_h : ℝ := max Mh_raw 0
  have hMh_nn : 0 ≤ M_h := le_max_right _ _
  have hh₀_bd : ∀ s ∈ Set.Icc 0 Tmax, |h₀ s - L| ≤ M_h := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hMh_raw s hs).trans (le_max_left _ _)
  let K : ℝ := 2 * (M_h + |ε| + 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let C_h : ℝ := |q₀| * Tmax * Real.exp (K * Tmax)
  have hCh_nn : 0 ≤ C_h := by dsimp [C_h]; positivity
  let δ₀ : ℝ := (C_h + 1)⁻¹
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨δ₀, hδ₀_pos, C_h, hCh_nn, fun δ hδ ↦ ?_⟩
  have hδ0 : 0 ≤ δ := hδ.1
  let g : ℝ → ℝ → ℝ := fun s u ↦
    -((h₀ s + clampUnit u - L + ε * Real.sin (ω * s)) ^ 2 -
        (h₀ s - L + ε * Real.sin (ω * s)) ^ 2) * Real.sin (ω * s) +
      δ * driftSignal q₀ δ s
  let K_nn : NNReal := ⟨K, hK_pos.le⟩
  let L_bnd : NNReal := ⟨K + δ * |q₀|, by positivity⟩
  let a : NNReal := ⟨(K + δ * |q₀|) * Tmax + 1, by positivity⟩
  let t₀ : Set.Icc (0 : ℝ) Tmax := ⟨0, ⟨le_rfl, hTmax⟩⟩
  have hfac_bd : ∀ s ∈ Set.Icc 0 Tmax, ∀ w : ℝ, |w| ≤ 1 →
      |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + w| ≤ K := fun s hs w hw ↦ by
    have hsin : |ε * Real.sin (ω * s)| ≤ |ε| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
        (by rw [mul_one])
    have h1 := abs_add_le (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s)) w
    have h2 := abs_add_le (2 * (h₀ s - L)) (2 * (ε * Real.sin (ω * s)))
    rw [abs_mul, abs_mul, abs_two,
      show 2 * (h₀ s - L) + 2 * (ε * Real.sin (ω * s)) =
        2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) by ring] at h2
    dsimp only [K]
    linarith [hh₀_bd s hs, hw, h1, h2, hsin]
  have hPL : IsPicardLindelof g t₀ (0 : ℝ) a 0 L_bnd K_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      refine LipschitzOnWith.of_dist_le_mul (fun u _ v _ ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : g s u - g s v =
          -Real.sin (ω * s) *
            (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + (clampUnit u + clampUnit v)) *
            (clampUnit u - clampUnit v) := by
        dsimp [g]; ring
      rw [hdiff, abs_mul, abs_mul, abs_neg]
      have hsum_bd : |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + (clampUnit u + clampUnit v)| ≤
          K := by
        have htri : |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + (clampUnit u + clampUnit v)| ≤
            |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit u| + |clampUnit v| := by
          rw [← add_assoc]; exact abs_add_le _ _
        have h1 := abs_add_le (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s)) (clampUnit u)
        have h2 := abs_add_le (2 * (h₀ s - L)) (2 * (ε * Real.sin (ω * s)))
        have hsin : |ε * Real.sin (ω * s)| ≤ |ε| := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
            (by rw [mul_one])
        rw [abs_mul, abs_mul, abs_two,
          show 2 * (h₀ s - L) + 2 * (ε * Real.sin (ω * s)) =
            2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) by ring] at h2
        dsimp only [K]
        linarith [htri, h1, h2, hsin, hh₀_bd s hs, abs_clampUnit_le_one u, abs_clampUnit_le_one v]
      have hsin1 := Real.abs_sin_le_one (ω * s)
      have hcl := abs_clampUnit_sub_le u v
      calc |Real.sin (ω * s)| *
            |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + (clampUnit u + clampUnit v)| *
            |clampUnit u - clampUnit v|
          ≤ 1 * K * |u - v| := mul_le_mul (mul_le_mul hsin1 hsum_bd (abs_nonneg _) zero_le_one)
              hcl (abs_nonneg _) (by positivity)
        _ = (K_nn : ℝ) * |u - v| := by change 1 * K * |u - v| = K * |u - v|; ring
    · intro u _
      dsimp [g]
      have hlin : ContinuousOn (fun s : ℝ ↦ h₀ s - L + ε * Real.sin (ω * s)) (Set.Icc 0 Tmax) :=
        (hh₀.continuousOn.sub continuousOn_const).add
          (continuousOn_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      have hsin : ContinuousOn (fun s : ℝ ↦ Real.sin (ω * s)) (Set.Icc 0 Tmax) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      have hshift : ContinuousOn (fun s : ℝ ↦ h₀ s + clampUnit u - L + ε * Real.sin (ω * s))
          (Set.Icc 0 Tmax) := by
        have hsum := hlin.add (continuousOn_const (c := clampUnit u))
        exact hsum.congr (fun s _ ↦ by dsimp; ring)
      exact (((hshift.pow 2).sub (hlin.pow 2)).neg.mul hsin).add
        (continuousOn_const.mul (continuous_driftSignal q₀ δ).continuousOn)
    · intro s hs u _
      rw [Real.norm_eq_abs]
      have hid : g s u = -Real.sin (ω * s) *
            (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit u) * clampUnit u +
          δ * driftSignal q₀ δ s := by dsimp [g]; ring
      rw [hid]
      have h1 : |-Real.sin (ω * s) *
            (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit u) * clampUnit u| ≤ K := by
        rw [abs_mul, abs_mul, abs_neg]
        have hsin1 := Real.abs_sin_le_one (ω * s)
        have hf := hfac_bd s hs (clampUnit u) (abs_clampUnit_le_one u)
        calc |Real.sin (ω * s)| * |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit u| *
              |clampUnit u|
            ≤ 1 * K * 1 := mul_le_mul (mul_le_mul hsin1 hf (abs_nonneg _) zero_le_one)
                (abs_clampUnit_le_one u) (abs_nonneg _) (by positivity)
          _ = K := by ring
      have h2 : |δ * driftSignal q₀ δ s| ≤ δ * |q₀| := by
        rw [abs_mul, abs_of_nonneg hδ0]
        exact mul_le_mul_of_nonneg_left (abs_driftSignal_le_of_nonneg q₀ hδ0 hs.1) hδ0
      exact (abs_add_le _ _).trans (by change _ ≤ K + δ * |q₀|; linarith)
    · change (K + δ * |q₀|) * max (Tmax - 0) (0 - 0) ≤ ((K + δ * |q₀|) * Tmax + 1) - 0
      rw [sub_zero, sub_zero, max_eq_left hTmax]; linarith
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  let u : ℝ → ℝ := α.compProj
  have hu0 : u 0 = 0 := by
    change α.compProj (t₀ : ℝ) = 0; rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hu_cont : Continuous u := α.continuous_compProj
  have hu_deriv : ∀ s ∈ Set.Icc 0 Tmax,
      HasDerivWithinAt u (g s (u s)) (Set.Icc 0 Tmax) s := fun s hs ↦ by
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      hu_cont.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'; dsimp only [u]; nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]
  have hu_right : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt u (g s (u s)) (Set.Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_Ici_of_Icc (hu_deriv s (Set.Ico_subset_Icc_self hs)) hs
  have hu_gron_bd : ∀ s ∈ Set.Ico 0 Tmax, ‖g s (u s)‖ ≤ K * ‖u s‖ + δ * |q₀| := fun s hs ↦ by
    have hs_cc := Set.Ico_subset_Icc_self hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hid : g s (u s) = -Real.sin (ω * s) *
          (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit (u s)) * clampUnit (u s) +
        δ * driftSignal q₀ δ s := by dsimp [g]; ring
    rw [hid]
    have h1 : |-Real.sin (ω * s) *
          (2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit (u s)) * clampUnit (u s)| ≤
        K * |u s| := by
      rw [abs_mul, abs_mul, abs_neg]
      have hcl0 : |clampUnit (u s)| ≤ |u s| := by
        simpa only [clampUnit_zero, sub_zero] using abs_clampUnit_sub_le (u s) 0
      have hsin1 := Real.abs_sin_le_one (ω * s)
      have hf := hfac_bd s hs_cc (clampUnit (u s)) (abs_clampUnit_le_one (u s))
      calc |Real.sin (ω * s)| *
            |2 * (h₀ s - L) + 2 * ε * Real.sin (ω * s) + clampUnit (u s)| * |clampUnit (u s)|
          ≤ 1 * K * |u s| := mul_le_mul (mul_le_mul hsin1 hf (abs_nonneg _) zero_le_one)
              hcl0 (abs_nonneg _) (by positivity)
        _ = K * |u s| := by ring
    have h2 : |δ * driftSignal q₀ δ s| ≤ δ * |q₀| := by
      rw [abs_mul, abs_of_nonneg hδ0]
      exact mul_le_mul_of_nonneg_left (abs_driftSignal_le_of_nonneg q₀ hδ0 hs.1) hδ0
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hu_norm0 : ‖u 0‖ ≤ 0 := by rw [Real.norm_eq_abs, hu0, abs_zero]
  have hu_le : ∀ s ∈ Set.Icc 0 Tmax, |u s| ≤ C_h * δ := fun s hs ↦ by
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hu_cont.continuousOn hu_right
      hu_norm0 hu_gron_bd s hs
    rw [Real.norm_eq_abs, sub_zero] at hgron
    have hzb := gronwallBound_zero_le (s := s) hK_pos.le (by positivity : 0 ≤ δ * |q₀|)
    have hexp_mono : δ * |q₀| * s * Real.exp (K * s) ≤ C_h * δ := by
      have h1 : δ * |q₀| * s * Real.exp (K * s) ≤ δ * |q₀| * Tmax * Real.exp (K * Tmax) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by positivity))
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_pos.le))
          (Real.exp_pos _).le (by positivity)
      exact h1.trans_eq (by dsimp [C_h]; ring)
    exact hgron.trans (hzb.trans hexp_mono)
  have hclamp : ∀ s ∈ Set.Icc 0 Tmax, clampUnit (u s) = u s := fun s hs ↦ by
    apply clampUnit_eq_self
    have h1 : C_h * δ ≤ C_h * δ₀ := mul_le_mul_of_nonneg_left hδ.2 hCh_nn
    have h2 : C_h * δ₀ ≤ 1 := by
      dsimp [δ₀]; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    exact (hu_le s hs).trans (h1.trans h2)
  let x : ℝ → ℝ := fun s ↦ h₀ s + u s + driftSignal q₀ δ s
  have hx_sol : IsDriftLoopSolOn L ε ω q₀ δ Tmax x := by
    refine ⟨(hh₀.continuousOn.add hu_cont.continuousOn).add
        (continuous_driftSignal q₀ δ).continuousOn, fun s hs ↦ ?_⟩
    have hx_d := ((hh₀.hasDerivWithinAt s hs).add (hu_deriv s hs)).add
      (hasDerivAt_driftSignal q₀ δ s).hasDerivWithinAt
    convert hx_d using 1
    dsimp [g, x]; rw [hclamp s hs]; ring
  have hx0 : x 0 = L + q₀ + y₀ := by
    dsimp [x]; rw [hh₀0, hu0, driftSignal_zero]; ring
  exact ⟨x, hx_sol, hx0, fun s hs ↦ by
    simpa [x] using hu_le s hs,
    fun x' hx' hx'0 ↦ drift_loop_unique_on hx_sol hx' (hx'0.trans hx0.symm)⟩

private theorem driftExtractL_eq_basicExtractL {A h₀ h₁ h₂ : ℝ} (hA : A ≠ 0) :
    driftExtractL A h₀ h₁ h₂ = basicExtractL A⁻¹ h₀ h₁ h₂ := by
  rw [driftExtractL_def, basicExtractL_def]
  have hneg : -A⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hA)
  have hid1 : -A⁻¹ * (h₁ * h₀ - (1 + A) * h₂ * h₀ + A * h₂ * h₁) =
      (h₀ - h₁) * h₂ + A⁻¹ * h₀ * (h₂ - h₁) := by field_simp [hA]; ring
  have hid2 : -A⁻¹ * (-h₂ + (1 + A) * h₁ - A * h₀) = h₀ - (1 + A⁻¹) * h₁ + A⁻¹ * h₂ := by
    field_simp [hA]; ring
  rw [← hid1, ← hid2, mul_div_mul_left _ _ hneg]

private theorem driftExtractL_denom_eq_neg_mul {A h₀ h₁ h₂ : ℝ} (hA : A ≠ 0) :
    -h₂ + (1 + A) * h₁ - A * h₀ = -A * (h₀ - (1 + A⁻¹) * h₁ + A⁻¹ * h₂) := by
  field_simp [hA]; ring

/-- Remediated Corollary III.3 $\mathcal{O}(\delta) + \mathcal{O}(\epsilon^2)$
bound on actual solutions of the full drift-modified extremum seeking loop ODE (14) on
$[0, t + 2T]$ (coupled with the drift Riccati ODE (15) whenever $y_0 \neq 0$): for arbitrary
$y_0 \ge -\frac{\omega}{2}$, $\omega > 0$, $t \ge 0$, and $L, q_0 \in \mathbb{R}$, there exist
$\epsilon_0 > 0$ and $C_2 \ge 0$ (independent of $\epsilon$ and $\delta$) such that for every
$\epsilon \in (0, \epsilon_0)$ there exist $\delta_0 > 0$ and $C_1 \ge 0$ such that for all
$\delta \in [0, \delta_0]$ the unique full loop solution satisfies
$|\hat{L} - L| \le C_1 \delta + C_2 \epsilon^2$. -/
theorem drift_corollary_extractL_full_loop_isBigO_eps_sq (L q₀ : ℝ) {ω y₀ t : ℝ}
    (hω : 0 < ω) (hy₀ : -(ω / 2) ≤ y₀) (ht : 0 ≤ t) :
    let T : ℝ := 2 * Real.pi / ω
    let Tmax : ℝ := t + 2 * T
    ∃ ε₀ > 0, ∃ C₂ ≥ 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ δ₀ > 0, ∃ C₁ ≥ 0, ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
        ∃ x : ℝ → ℝ,
          IsDriftLoopSolOn L ε ω q₀ δ Tmax x ∧ x 0 = L + q₀ + y₀ ∧
          (y₀ ≠ 0 → ∃ z : ℝ → ℝ, IsDriftRiccatiSolOn ε ω q₀ δ Tmax z ∧ z 0 = y₀⁻¹) ∧
          (∀ x' : ℝ → ℝ, IsDriftLoopSolOn L ε ω q₀ δ Tmax x' → x' 0 = L + q₀ + y₀ →
            Set.EqOn x' x (Set.Icc 0 Tmax)) ∧
          |driftExtractL (Real.exp (ε * T)) (x t - driftSignal q₀ δ t)
            (x (t + T) - driftSignal q₀ δ (t + T))
            (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) - L| ≤
            C₁ * δ + C₂ * ε ^ 2 := by
  intro T Tmax
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have hTmax_nn : 0 ≤ Tmax := by dsimp [Tmax]; positivity
  obtain ⟨ε₀, hε₀_pos, C₂, hC₂_nn, hbasic⟩ :=
    basictheo_riccati_exists_with_L_bounds 1 L ω y₀ t one_pos hω (by linarith) ht
  refine ⟨ε₀, hε₀_pos, C₂, hC₂_nn, fun ε hε ↦ ?_⟩
  obtain ⟨h₀, hh₀_sol, hh₀0, hh₀_den, hL_err, _⟩ := hbasic ε hε
  have hsub : Set.Icc 0 Tmax ⊆ Set.Icc 0 (t + 3 * T) :=
    Set.Icc_subset_Icc_right (by dsimp [Tmax]; linarith)
  have hh₀_Tmax : IsBasicRiccatiSolOn 1 L ε ω Tmax h₀ :=
    ⟨hh₀_sol.continuousOn.mono hsub, fun s hs ↦ (hh₀_sol.hasDerivWithinAt s (hsub hs)).mono hsub⟩
  obtain ⟨δ₀_loop, hδ₀_loop_pos, C_h, hCh_nn, hex_loop⟩ :=
    drift_loop_exists_near_delta_zero L ε ω q₀ y₀ Tmax hTmax_nn hh₀_Tmax hh₀0
  obtain ⟨δ₀_ricc, hδ₀_ricc_pos, _, _, hex_ricc⟩ :=
    drift_riccati_exists_on_fixed_horizon ε ω q₀ y₀⁻¹ Tmax hω.ne' hTmax_nn
  let A : ℝ := Real.exp (ε * T)
  have hA_ne : A ≠ 0 := Real.exp_ne_zero _
  have htheta_eq : basicTheta ε 1 ω = A⁻¹ := by
    rw [basicTheta_def]; dsimp [A, T]; rw [← Real.exp_neg]; congr 1; ring
  let h0 : ℝ := h₀ t; let h1 : ℝ := h₀ (t + T); let h2 : ℝ := h₀ (t + 2 * T)
  let L_ε : ℝ := driftExtractL A h0 h1 h2
  have hL_ε_eq : L_ε = basicExtractL (basicTheta ε 1 ω) h0 h1 h2 := by
    dsimp [L_ε]; rw [driftExtractL_eq_basicExtractL hA_ne, htheta_eq]
  let D_ε : ℝ := -h2 + (1 + A) * h1 - A * h0
  have hD_ε_ne : D_ε ≠ 0 := by
    dsimp [D_ε, h0, h1, h2]; rw [driftExtractL_denom_eq_neg_mul hA_ne, ← htheta_eq]
    exact mul_ne_zero (neg_ne_zero.mpr hA_ne) hh₀_den
  let Kext : ℝ := driftExtractLLipConst L_ε A h0 h1 h2
  have hKext_nn : 0 ≤ Kext := driftExtractLLipConst_nonneg _ _ _ _ _
  let Mcoeff : ℝ := 1 + |1 + A| + |A|
  let δ₀ : ℝ := min δ₀_loop (min δ₀_ricc (|D_ε| / (2 * (Mcoeff * C_h + 1))))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀_loop_pos (lt_min hδ₀_ricc_pos
    (div_pos (abs_pos.mpr hD_ε_ne) (by dsimp [Mcoeff]; positivity)))
  refine ⟨δ₀, hδ₀_pos, Kext * C_h, mul_nonneg hKext_nn hCh_nn, fun δ hδ ↦ ?_⟩
  obtain ⟨x, hx_sol, hx0, hx_err, hx_uniq⟩ :=
    hex_loop δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  let e₀ : ℝ := (x t - driftSignal q₀ δ t) - h0
  let e₁ : ℝ := (x (t + T) - driftSignal q₀ δ (t + T)) - h1
  let e₂ : ℝ := (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) - h2
  have he₀ : |e₀| ≤ C_h * δ := hx_err t ⟨ht, by dsimp [Tmax]; linarith⟩
  have he₁ : |e₁| ≤ C_h * δ := hx_err (t + T) ⟨by linarith, by dsimp [Tmax]; linarith⟩
  have he₂ : |e₂| ≤ C_h * δ := hx_err (t + 2 * T) ⟨by linarith, le_rfl⟩
  have hsmall : Mcoeff * (C_h * δ) ≤ |D_ε| / 2 := by
    have hle := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (le_div_iff₀ (by dsimp [Mcoeff]; positivity : 0 < 2 * (Mcoeff * C_h + 1))).mp hle
    have hcoeff_nn : 0 ≤ Mcoeff := by dsimp [Mcoeff]; positivity
    nlinarith [hδ.1]
  have hlip := drift_extractL_lipschitz_bound L_ε A h0 h1 h2 e₀ e₁ e₂ (C_h * δ)
    hD_ε_ne rfl (mul_nonneg hCh_nn hδ.1) he₀ he₁ he₂ hsmall
  have hrew : driftExtractL A (h0 + e₀) (h1 + e₁) (h2 + e₂) =
      driftExtractL A (x t - driftSignal q₀ δ t) (x (t + T) - driftSignal q₀ δ (t + T))
        (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) := by
    dsimp [e₀, e₁, e₂]; congr 1 <;> ring
  rw [hrew] at hlip
  refine ⟨x, hx_sol, hx0, fun _ ↦ ?_, hx_uniq, ?_⟩
  · obtain ⟨z, hz_sol, hz0, _⟩ :=
      hex_ricc δ ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    exact ⟨z, hz_sol, hz0⟩
  · have htri : |driftExtractL A (x t - driftSignal q₀ δ t)
          (x (t + T) - driftSignal q₀ δ (t + T))
          (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) - L| ≤
        |driftExtractL A (x t - driftSignal q₀ δ t)
          (x (t + T) - driftSignal q₀ δ (t + T))
          (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) - L_ε| + |L_ε - L| := by
      simpa [sub_eq_add_neg] using abs_add_le
        (driftExtractL A (x t - driftSignal q₀ δ t)
          (x (t + T) - driftSignal q₀ δ (t + T))
          (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) - L_ε) (L_ε - L)
    have hL_ε_err : |L_ε - L| ≤ C₂ * ε ^ 2 := by
      rw [hL_ε_eq]; exact hL_err
    have hbound : |driftExtractL A (x t - driftSignal q₀ δ t)
          (x (t + T) - driftSignal q₀ δ (t + T))
          (x (t + 2 * T) - driftSignal q₀ δ (t + 2 * T)) - L| ≤
        Kext * C_h * δ + C₂ * ε ^ 2 := by
      have hmul : Kext * (C_h * δ) = Kext * C_h * δ := by ring
      dsimp only [Kext, h0, h1, h2, T] at htri hlip hmul ⊢
      linarith [htri, hlip, hL_ε_err, hmul]
    simpa only [A, T] using hbound

end Papers.arxiv_2203_11696
