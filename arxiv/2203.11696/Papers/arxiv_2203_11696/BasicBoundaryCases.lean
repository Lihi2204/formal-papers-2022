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

public import Papers.arxiv_2203_11696.BasicAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Negative and Critical Boundary Cases for the Noiseless Basic Riccati ODE

This module formalizes the finite-time blowup regime ($y_0 < -\frac{\omega}{2b}$) and the
critical boundary regime ($y_0 = -\frac{\omega}{2b}$) for the noiseless basic quadratic extremum
seeking Riccati ODE `IsBasicRiccatiSolOn b L ε ω Tmax` (Eq. (7), ) in
Proposition III.1 of Metsch, Neuhauser, Jouffroy, Laleg-Kirati, and Reger
(`arXiv:2203.11696v1`), proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2203_11696.basic_riccati_not_exists_of_lt_neg_half`: finite-time blowup on
  $[0, \pi/\omega]$ for small $\epsilon > 0$ when $y_0 < -\frac{\omega}{2b}$.
- `Papers.arxiv_2203_11696.basic_riccati_exists_unique_neg_half` and
  `Papers.arxiv_2203_11696.basic_riccati_inv_expansion_neg_half`: existence, uniqueness, strict
  negativity $x_\epsilon(s) - L < 0$, uniform reciprocal box bound, and 5th-order reciprocal
  expansion on $[0, T_{\max}]$ at the critical boundary $y_0 = -\frac{\omega}{2b}$.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Common Helpers -/

private theorem cos_two_mul_eq (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
  rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq u]

private theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' Tmax s : ℝ}
    (h : HasDerivWithinAt f f' (Set.Icc 0 Tmax) s) (hs : s ∈ Set.Ico 0 Tmax) :
    HasDerivWithinAt f f' (Set.Ici s) s :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) (fun _ hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩))

private theorem gronwallBound_zero_le {K B s : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) :
    gronwallBound 0 K B s ≤ B * s * Real.exp (K * s) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]; dsimp only; rw [zero_mul, zero_add]
    have hexp : Real.exp (K * s) - 1 ≤ K * s * Real.exp (K * s) := by
      have h1 : 1 - K * s ≤ Real.exp (-(K * s)) := by linarith [Real.add_one_le_exp (-(K * s))]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * s)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith
    have hdiv := mul_le_mul_of_nonneg_left hexp (div_nonneg hB hK)
    have hcancel : B / K * (K * s * Real.exp (K * s)) = B * s * Real.exp (K * s) := by
      field_simp [hK0]
    linarith

private theorem hasDerivWithinAt_inv_riccati {b L ε ω Tmax : ℝ} {x : ℝ → ℝ}
    (hx : IsBasicRiccatiSolOn b L ε ω Tmax x)
    (hne : ∀ s ∈ Set.Icc 0 Tmax, x s - L ≠ 0) {s : ℝ} (hs : s ∈ Set.Icc 0 Tmax) :
    HasDerivWithinAt (fun u ↦ (x u - L)⁻¹) (b * Real.sin (ω * s) +
      ε * b * (1 - Real.cos (2 * ω * s)) * (x s - L)⁻¹ +
      ε ^ 2 * b * Real.sin (ω * s) ^ 3 * ((x s - L)⁻¹) ^ 2) (Set.Icc 0 Tmax) s := by
  convert ((hx.hasDerivWithinAt s hs).sub_const L).inv (hne s hs) using 1
  have hxs := hne s hs
  rw [show 2 * ω * s = 2 * (ω * s) by ring, cos_two_mul_eq]; field_simp; ring

private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_add3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |a + b + c| ≤ A + B + C :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

private theorem abs_add4_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) : |a + b + c + d| ≤ A + B + C + D :=
  (abs_add_le _ _).trans (add_le_add (abs_add3_le ha hb hc) hd)

private theorem abs_pow_mul_le_pow {ε c M : ℝ} {k m : ℕ} (hkm : m ≤ k)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hc : |c| ≤ M) : |ε ^ k * c| ≤ M * ε ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [abs_mul, abs_pow, abs_of_nonneg hε0, pow_add]
  have h1 : ε ^ d * |c| ≤ M :=
    (mul_le_mul (pow_le_one₀ hε0 hε1) hc (abs_nonneg _) zero_le_one).trans (one_mul M).le
  exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hε0 m)).trans_eq' (by ring)

private theorem abs_pow_mul_le_of_le_one {ε c M : ℝ} (k : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : |c| ≤ M) : |ε ^ k * c| ≤ M := by
  simpa using abs_pow_mul_le_pow (Nat.zero_le k) hε0 hε1 hc

private theorem mul_le_of_le_div_succ {ε c A : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (h : ε ≤ A / (c + 1)) : c * ε ≤ A := by
  have h1 : ε * (c + 1) ≤ A := (le_div_iff₀ (by linarith)).mp h
  nlinarith

private theorem supBound_Icc {f : ℝ → ℝ} (hf : Continuous f) {Tmax : ℝ} :
    ∃ M ≥ 0, ∀ s ∈ Set.Icc 0 Tmax, |f s| ≤ M := by
  obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 Tmax) hf.continuousOn
  refine ⟨max M_raw 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have h := hM_raw s hs; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)

private theorem abs_one_sub_cos_le (u : ℝ) : |1 - Real.cos u| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos u, Real.cos_le_one u]

private theorem abs_sin_cube_le (u : ℝ) : |Real.sin u ^ 3| ≤ 1 := by
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)

private theorem picard_Icc_exists {g : ℝ → ℝ → ℝ} {Tmax : ℝ} {a L_bnd K_lip : NNReal}
    (hT : 0 ≤ Tmax) (hPL : IsPicardLindelof g ⟨0, le_rfl, hT⟩ 0 a 0 L_bnd K_lip) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ ContinuousOn u (Set.Icc 0 Tmax) ∧
      (∀ s ∈ Set.Icc 0 Tmax, |u s| ≤ a) ∧
      (∀ s ∈ Set.Icc 0 Tmax, HasDerivWithinAt u (g s (u s)) (Set.Icc 0 Tmax) s) := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, α.continuous_compProj.continuousOn, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
  · change α.compProj ((⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) Tmax) : ℝ) = 0
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · simpa [Metric.mem_closedBall, Real.dist_eq] using
      α.compProj_mem_closedBall (t := s) hPL.mul_max_le
  · apply (ODE.hasDerivWithinAt_picard_Icc (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) Tmax).2
      hPL.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hPL.mul_max_le) (0 : ℝ) hs).congr_of_mem _ hs
    intro s' hs'; nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem hs', ODE.FunSpace.next_apply]

/-! ### Part 1: Finite-Time Blowup for $y_0 < -\frac{\omega}{2b}$ -/

/-- Finite-time blowup / non-existence on $[0, \pi/\omega]$ for small $\epsilon > 0$ when
$y_0 < -\frac{\omega}{2b}$ ($b, \omega > 0$). -/
theorem basic_riccati_not_exists_of_lt_neg_half {b ω y₀ : ℝ} (L : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hy₀ : y₀ < -(ω / (2 * b))) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ¬ ∃ x : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω (Real.pi / ω) x ∧ x 0 = L + y₀ := by
  let Tmax : ℝ := Real.pi / ω; have hTmax_pos : 0 < Tmax := by dsimp [Tmax]; positivity
  have hy₀_neg : y₀ < 0 := by linarith [show 0 < ω / (2 * b) by positivity]
  let c₀ : ℝ := y₀⁻¹; have hc₀_neg : c₀ < 0 := inv_neg''.mpr hy₀_neg
  have hc₀_lt : -c₀ < 2 * b / ω := by
    have hinv := inv_strictAnti₀ (by positivity : 0 < ω / (2 * b)) (by linarith : ω / (2 * b) < -y₀)
    simpa [c₀, inv_div, inv_neg] using hinv
  let δ : ℝ := c₀ + 2 * b / ω; have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let C : ℝ := 2 * b * |c₀| + b * c₀ ^ 2
  have hC_pos : 0 < C := by have := abs_pos.mpr hc₀_neg.ne; dsimp [C]; positivity
  let ε₀ : ℝ := min 1 (δ / (2 * C * Tmax))
  refine ⟨ε₀, lt_min zero_lt_one (by positivity), fun ε hε ⟨x, hx_sol, hx0⟩ ↦ ?_⟩
  obtain ⟨hε_pos, hε_lt⟩ := hε
  have hε_le_one : ε ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  have hε_C_T : ε * C * Tmax < δ := by
    have hmul := (lt_div_iff₀ (by positivity)).mp (hε_lt.trans_le (min_le_right _ _)); nlinarith
  let y : ℝ → ℝ := fun s ↦ x s - L; have hy0 : y 0 = y₀ := by dsimp [y]; linarith
  have hneg_mono : MonotoneOn (fun s ↦ -y s) (Set.Icc 0 Tmax) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Tmax)
      (hx_sol.continuousOn.sub continuousOn_const).neg (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hx_sol.hasDerivWithinAt s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).sub_const L |>.neg.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hd := (hx_sol.hasDerivWithinAt s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)
      rw [show deriv (fun u ↦ -y u) s = b * (y s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)
        by simpa [y] using (hd.sub_const L).neg.deriv]
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hω.le hs.1.le)
        ((mul_le_mul_of_nonneg_left hs.2.le hω.le).trans_eq (by dsimp [Tmax]; field_simp [hω.ne']))
      positivity
  have hy_le : ∀ s ∈ Set.Icc 0 Tmax, y s ≤ y₀ := fun s hs ↦ by
    have hle := hneg_mono ⟨le_rfl, hTmax_pos.le⟩ hs hs.1; dsimp at hle; linarith
  have hy_ne : ∀ s ∈ Set.Icc 0 Tmax, y s ≠ 0 := fun s hs ↦ (lt_of_le_of_lt (hy_le s hs) hy₀_neg).ne
  let z : ℝ → ℝ := fun s ↦ (y s)⁻¹
  have hz_bounds : ∀ s ∈ Set.Icc 0 Tmax, c₀ ≤ z s ∧ z s < 0 ∧ |z s| ≤ |c₀| := fun s hs ↦ by
    have hzs_neg : z s < 0 := inv_neg''.mpr (lt_of_le_of_lt (hy_le s hs) hy₀_neg)
    have hinv := inv_anti₀ (neg_pos.mpr hy₀_neg) (by linarith [hy_le s hs] : -y₀ ≤ -y s)
    rw [inv_neg, inv_neg] at hinv
    refine ⟨by dsimp [c₀, z]; linarith, hzs_neg, ?_⟩
    rw [abs_of_neg hzs_neg, abs_of_neg hc₀_neg]; linarith [show c₀ ≤ z s by dsimp [c₀, z]; linarith]
  let w : ℝ → ℝ := fun s ↦ z s - basicZ0 b ω c₀ s
  let w' : ℝ → ℝ := fun s ↦
    ε * b * (1 - Real.cos (2 * ω * s)) * z s + ε ^ 2 * b * Real.sin (ω * s) ^ 3 * z s ^ 2
  have hw_deriv : ∀ s ∈ Set.Icc 0 Tmax, HasDerivWithinAt w (w' s) (Set.Icc 0 Tmax) s :=
    fun s hs ↦ by
    convert (hasDerivWithinAt_inv_riccati hx_sol hy_ne hs).sub
      ((hasDerivAt_basicZ0 b hω.ne' c₀ s).hasDerivWithinAt (s := Set.Icc 0 Tmax)) using 1
    dsimp [w', z, y]; ring
  have hw'_bound : ∀ s ∈ Set.Icc 0 Tmax, ‖w' s‖ ≤ ε * C := fun s hs ↦ by
    rw [Real.norm_eq_abs]; have hzs := (hz_bounds s hs).2.2
    have hεb : |ε * b| ≤ ε * b := by rw [abs_mul, abs_of_pos hε_pos, abs_of_pos hb]
    have ht1 : |ε * b * (1 - Real.cos (2 * ω * s)) * z s| ≤ ε * (2 * b * |c₀|) :=
      (abs_mul_le (abs_mul_le hεb (abs_one_sub_cos_le _)) hzs).trans_eq (by ring)
    have hsq : |z s ^ 2| ≤ c₀ ^ 2 := by
      rw [abs_pow, ← sq_abs c₀]; exact pow_le_pow_left₀ (abs_nonneg _) hzs 2
    have hε2 : |ε ^ 2 * b| ≤ ε * b := by
      rw [abs_mul, abs_pow, abs_of_pos hε_pos, abs_of_pos hb]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hb.le
    have ht2 : |ε ^ 2 * b * Real.sin (ω * s) ^ 3 * z s ^ 2| ≤ ε * (b * c₀ ^ 2) :=
      (abs_mul_le (abs_mul_le hε2 (abs_sin_cube_le _)) hsq).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by dsimp [C]; ring)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hw_deriv hw'_bound
    (convex_Icc 0 Tmax) ⟨le_rfl, hTmax_pos.le⟩ ⟨hTmax_pos.le, le_rfl⟩
  have hw0 : w 0 = 0 := by dsimp [w, z]; rw [hy0, basicZ0_zero, sub_self]
  have hz0_Tmax : basicZ0 b ω c₀ Tmax = δ := by
    rw [basicZ0_def, show ω * Tmax = Real.pi by dsimp [Tmax]; field_simp [hω.ne'], Real.cos_pi]
    dsimp [δ]; ring
  rw [hw0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hTmax_pos,
    show w Tmax = z Tmax - δ by dsimp [w]; rw [hz0_Tmax]] at hmvt
  linarith [(abs_lt.mp (hmvt.trans_lt hε_C_T)).1, (hz_bounds Tmax ⟨hTmax_pos.le, le_rfl⟩).2.1]

/-! ### Part 2: Critical Boundary Case $y_0 = -\frac{\omega}{2b}$ -/

private theorem basicZ0_neg_half_bounds {b ω s : ℝ} (hb : 0 < b) (hω : 0 < ω) :
    let c₀ : ℝ := (-(ω / (2 * b)))⁻¹
    basicZ0 b ω c₀ s ≤ 0 ∧ |basicZ0 b ω c₀ s| ≤ 2 * b / ω ∧
      (s ∈ Set.Icc 0 (Real.pi / (2 * ω)) → basicZ0 b ω c₀ s ≤ -(b / ω)) := by
  intro c₀
  have hbw : 0 < b / ω := div_pos hb hω
  have h1 : 0 ≤ 1 + Real.cos (ω * s) := by linarith [Real.neg_one_le_cos (ω * s)]
  have h2 : 1 + Real.cos (ω * s) ≤ 2 := by linarith [Real.cos_le_one (ω * s)]
  have heq : basicZ0 b ω c₀ s = -(b / ω) * (1 + Real.cos (ω * s)) := by
    rw [basicZ0_def]; dsimp [c₀]; rw [inv_neg, inv_div]; ring
  have hle0 : basicZ0 b ω c₀ s ≤ 0 := by rw [heq]; nlinarith
  have hmul : b / ω * (1 + Real.cos (ω * s)) ≤ 2 * b / ω :=
    (mul_le_mul_of_nonneg_left h2 hbw.le).trans_eq (by ring)
  have hneg : -(-(b / ω) * (1 + Real.cos (ω * s))) = b / ω * (1 + Real.cos (ω * s)) := by ring
  refine ⟨hle0, by rw [abs_of_nonpos hle0, heq, hneg]; exact hmul, fun hs ↦ ?_⟩
  have hcos_nn : 0 ≤ Real.cos (ω * s) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [mul_nonneg hω.le hs.1, Real.pi_pos],
     by calc ω * s ≤ ω * (Real.pi / (2 * ω)) := mul_le_mul_of_nonneg_left hs.2 hω.le
          _ = Real.pi / 2 := by field_simp [hω.ne']⟩
  rw [heq]; nlinarith

private theorem basicZ1_neg_half_bounds {b ω : ℝ} (hb : 0 < b) (hω : 0 < ω) :
    let c₀ : ℝ := (-(ω / (2 * b)))⁻¹
    (∀ s ≥ 0, basicZ1 b ω c₀ s ≤ 0) ∧
      (∀ s ≥ Real.pi / (2 * ω), basicZ1 b ω c₀ s ≤ -(b ^ 2 * Real.pi) / (2 * ω ^ 2)) := by
  intro c₀
  let f₁ : ℝ → ℝ := fun u ↦ b * (1 - Real.cos (2 * ω * u)) * basicZ0 b ω c₀ u
  have hf₁_cont : Continuous f₁ := by dsimp [f₁]; fun_prop
  have hf₁_nonpos : ∀ u : ℝ, f₁ u ≤ 0 := fun u ↦
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hb.le (by linarith [Real.cos_le_one (2 * ω * u)]))
      (basicZ0_neg_half_bounds hb hω (s := u)).1
  have hanti : ∀ {a₁ a₂ : ℝ}, a₁ ≤ a₂ → basicZ1 b ω c₀ a₂ ≤ basicZ1 b ω c₀ a₁ := fun {a₁ a₂} ha ↦ by
    rw [basicZ1_def, basicZ1_def]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf₁_cont.intervalIntegrable 0 a₁) (hf₁_cont.intervalIntegrable a₁ a₂)
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ha
      (hf₁_cont.intervalIntegrable a₁ a₂)
      ((continuous_const (y := (0 : ℝ))).intervalIntegrable a₁ a₂) (fun u _ ↦ hf₁_nonpos u)
    rw [intervalIntegral.integral_zero] at hmono
    change (∫ u in (0 : ℝ)..a₂, f₁ u) ≤ ∫ u in (0 : ℝ)..a₁, f₁ u; linarith
  let s₁ : ℝ := Real.pi / (2 * ω)
  have hs1 : basicZ1 b ω c₀ s₁ ≤ -(b ^ 2 * Real.pi) / (2 * ω ^ 2) := by
    let g : ℝ → ℝ := fun u ↦ -(b ^ 2 / ω) * (1 - Real.cos (2 * ω * u))
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hmono : basicZ1 b ω c₀ s₁ ≤ ∫ u in (0 : ℝ)..s₁, g u := by
      rw [basicZ1_def]
      refine intervalIntegral.integral_mono_on (by dsimp [s₁]; positivity)
        (hf₁_cont.intervalIntegrable 0 s₁) (hg_cont.intervalIntegrable 0 s₁) (fun u hu ↦ ?_)
      have hcos : 0 ≤ 1 - Real.cos (2 * ω * u) := by linarith [Real.cos_le_one (2 * ω * u)]
      exact (mul_le_mul_of_nonneg_left ((basicZ0_neg_half_bounds hb hω (s := u)).2.2 hu)
        (mul_nonneg hb.le hcos)).trans_eq (by dsimp [g]; ring)
    let G : ℝ → ℝ := fun u ↦ -(b ^ 2 / ω) * (u - Real.sin (2 * ω * u) / (2 * ω))
    have hG_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) s₁, HasDerivAt G (g u) u := fun u _ ↦ by
      have h2 := (Real.hasDerivAt_sin (2 * ω * u)).comp u
        (by simpa using (hasDerivAt_id u).const_mul (2 * ω))
      have hcomb := ((hasDerivAt_id u).sub (h2.div_const (2 * ω))).const_mul (-(b ^ 2 / ω))
      refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [show g u = -(b ^ 2 / ω) * (1 - Real.cos (2 * ω * u)) from rfl]
      field_simp [hω.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hg_cont.intervalIntegrable 0 s₁)
    have hG_val : G s₁ - G 0 = -(b ^ 2 * Real.pi) / (2 * ω ^ 2) := by
      have harg : 2 * ω * s₁ = Real.pi := by dsimp [s₁]; field_simp [hω.ne']
      dsimp [G]; rw [harg, Real.sin_pi, mul_zero, Real.sin_zero]; dsimp [s₁]
      field_simp [hω.ne']; ring
    linarith
  exact ⟨fun s hs ↦ by simpa [basicZ1_zero] using hanti hs, fun s hs ↦ (hanti hs).trans hs1⟩

private theorem basicBernoulliZ_neg_half_upper {b ω Tmax : ℝ}
    (hb : 0 < b) (hω : 0 < ω) (hT : 0 ≤ Tmax) :
    let c₀ : ℝ := (-(ω / (2 * b)))⁻¹
    let m_bd : ℝ := min (b / ω) (b ^ 2 * Real.pi / (2 * ω ^ 2))
    ∃ M_B ≥ 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧ ε ≤ 1 ∧ (∀ s ∈ Set.Icc 0 Tmax,
        basicBernoulliZ ε b ω c₀ s ≤ -(3 * m_bd / 4) * ε ∧ |basicBernoulliZ ε b ω c₀ s| ≤ M_B) := by
  intro c₀ m_bd
  have hm_pos : 0 < m_bd := lt_min (div_pos hb hω) (by positivity)
  obtain ⟨CB, hCB_nn, hCB⟩ := basicBernoulliZ_expansion_bound hb hω c₀ hT
  obtain ⟨M1, _, hM1⟩ := supBound_Icc (continuous_basicZ1 b ω c₀) (Tmax := Tmax)
  obtain ⟨MB2, hMB2_nn, hMB2⟩ := supBound_Icc (continuous_basicZB2 b ω c₀) (Tmax := Tmax)
  let M_B : ℝ := 2 * b / ω + M1 + MB2 + CB; refine ⟨M_B, by positivity, ?_⟩
  let ε₁ : ℝ := min 1 ((m_bd / 4) / (MB2 + CB + 1))
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (by positivity) : 0 < ε₁)] with ε hε_ioc
  obtain ⟨hε_pos, hε_top⟩ := hε_ioc
  have hε_le_one : ε ≤ 1 := hε_top.trans (min_le_left _ _)
  have hε_small : (MB2 + CB) * ε ≤ m_bd / 4 :=
    mul_le_of_le_div_succ hε_pos.le (by positivity) (hε_top.trans (min_le_right _ _))
  refine ⟨hε_pos, hε_le_one, fun s hs ↦ ?_⟩
  have hlin : basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s ≤ -m_bd * ε := by
    obtain ⟨hs0_z1, hs1_z1⟩ := basicZ1_neg_half_bounds hb hω
    by_cases hsplit : s ≤ Real.pi / (2 * ω)
    · have hz0 := (basicZ0_neg_half_bounds hb hω (s := s)).2.2 ⟨hs.1, hsplit⟩
      have hz1 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le (hs0_z1 s hs.1)
      have hm1 : -(b / ω) ≤ -m_bd := neg_le_neg (min_le_left _ _); nlinarith
    · push Not at hsplit
      have hz0 := (basicZ0_neg_half_bounds hb hω (s := s)).1; have hz1 := hs1_z1 s hsplit.le
      have hm1 : -(b ^ 2 * Real.pi) / (2 * ω ^ 2) ≤ -m_bd := by
        rw [neg_div]; exact neg_le_neg (min_le_right _ _)
      nlinarith
  have hrem := hCB ε ⟨hε_pos, hε_le_one⟩ s hs
  have hrem_hi := (abs_le.mp hrem).2
  have hzb2_hi := (abs_le.mp (hMB2 s hs)).2
  have hpow3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_pos_of_pos hε_pos]
  have hupper : basicBernoulliZ ε b ω c₀ s ≤ -(3 * m_bd / 4) * ε := by
    calc basicBernoulliZ ε b ω c₀ s
      _ ≤ basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s + CB * ε ^ 3 :=
          by linarith
      _ ≤ -m_bd * ε + ε ^ 2 * MB2 + CB * ε ^ 2 := by gcongr
      _ ≤ -m_bd * ε + (m_bd / 4) * ε := by nlinarith
      _ = -(3 * m_bd / 4) * ε := by ring
  have habs : |basicBernoulliZ ε b ω c₀ s| ≤ M_B := by
    have hz1' : |ε * basicZ1 b ω c₀ s| ≤ M1 := by
      simpa only [pow_one] using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le_one (hM1 s hs)
    have hzb := abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le_one (hMB2 s hs)
    have hcb : CB * ε ^ 3 ≤ CB := mul_le_of_le_one_right hCB_nn (pow_le_one₀ hε_pos.le hε_le_one)
    have htri := abs_add_le (basicBernoulliZ ε b ω c₀ s -
      (basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s))
      (basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s)
    rw [sub_add_cancel] at htri
    have hsum := abs_add3_le (basicZ0_neg_half_bounds hb hω (s := s)).2.1 hz1' hzb
    change |basicZ0 b ω c₀ s + ε * basicZ1 b ω c₀ s + ε ^ 2 * basicZB2 b ω c₀ s| ≤
      2 * b / ω + M1 + MB2 at hsum
    dsimp [M_B]; linarith
  exact ⟨hupper, habs⟩

/-- Existence, uniqueness, strict negativity $x(s) - L < 0$, and uniform reciprocal box bound
on $[0, T_{\max}]$ for small $\epsilon > 0$ at the critical boundary $y_0 = -\frac{\omega}{2b}$. -/
theorem basic_riccati_exists_unique_neg_half {b ω Tmax : ℝ} (L : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hT : 0 ≤ Tmax) :
    let y₀ : ℝ := -(ω / (2 * b))
    ∃ M_z ≥ 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω Tmax x ∧
        x 0 = L + y₀ ∧
        (∀ s ∈ Set.Icc 0 Tmax, x s - L < 0) ∧
        (∀ s ∈ Set.Icc 0 Tmax, |(x s - L)⁻¹| ≤ M_z) ∧
        (∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω Tmax x' → x' 0 = L + y₀ →
          Set.EqOn x' x (Set.Icc 0 Tmax)) := by
  intro y₀
  let c₀ : ℝ := y₀⁻¹
  let m_bd : ℝ := min (b / ω) (b ^ 2 * Real.pi / (2 * ω ^ 2))
  have hm_pos : 0 < m_bd := lt_min (div_pos hb hω) (by positivity)
  obtain ⟨M_B, _, hB_ev⟩ := basicBernoulliZ_neg_half_upper hb hω hT
  let M_z : ℝ := M_B + m_bd / 4; have hMz_nn : 0 ≤ M_z := by positivity
  let C_g : ℝ := b * m_bd / 2 + b * M_z ^ 2; refine ⟨M_z, hMz_nn, ?_⟩
  let ε₂ : ℝ := min 1 (m_bd / (4 * (C_g * Tmax + 1)))
  filter_upwards [hB_ev, Ioc_mem_nhdsGT (lt_min zero_lt_one (by positivity) : 0 < ε₂)] with ε hB hε2
  obtain ⟨hε_pos, hε_le_one, hB_bd⟩ := hB
  have hε_T : C_g * ε ^ 2 * Tmax ≤ (m_bd / 4) * ε := by
    have hmul := mul_le_mul_of_nonneg_left (hε2.2.trans (min_le_right _ _))
      (by positivity : 0 ≤ 4 * (C_g * Tmax + 1))
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; nlinarith
  let zB : ℝ → ℝ := basicBernoulliZ ε b ω c₀
  let g : ℝ → ℝ → ℝ := fun s u ↦
    ε * b * (1 - Real.cos (2 * ω * s)) * u + ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zB s + u) ^ 2
  let a : NNReal := ⟨(m_bd / 4) * ε, by positivity⟩
  let L_bnd : NNReal := ⟨C_g * ε ^ 2, by positivity⟩
  let K_lip : NNReal := ⟨2 * ε * b + 2 * ε ^ 2 * b * M_z, by positivity⟩
  have hzu_bd : ∀ s ∈ Set.Icc 0 Tmax, ∀ u ∈ Metric.closedBall (0 : ℝ) (a : ℝ),
      |zB s + u| ≤ M_z := fun s hs u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
    have ha_le : (a : ℝ) ≤ m_bd / 4 := by change (m_bd / 4) * ε ≤ m_bd / 4; nlinarith
    exact (abs_add_le _ _).trans (add_le_add (hB_bd s hs).2 (hu.trans ha_le))
  have hεb : |ε * b| ≤ ε * b := by rw [abs_mul, abs_of_pos hε_pos, abs_of_pos hb]
  have hε2b : |ε ^ 2 * b| ≤ ε ^ 2 * b := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hε_pos), abs_of_pos hb]
  have hPL : IsPicardLindelof g ⟨0, le_rfl, hT⟩ 0 a 0 L_bnd K_lip := by
    refine ⟨?_, fun _ _ ↦ by dsimp [g, zB]; fun_prop, ?_, ?_⟩
    · intro s hs; refine LipschitzOnWith.of_dist_le_mul (fun u hu v hv ↦ ?_)
      rw [Real.dist_eq, Real.dist_eq, show g s u - g s v = (ε * b * (1 - Real.cos (2 * ω * s)) +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * ((zB s + u) + (zB s + v))) * (u - v) by dsimp [g]; ring,
        abs_mul]
      have ht1 : |ε * b * (1 - Real.cos (2 * ω * s))| ≤ 2 * ε * b :=
        (abs_mul_le hεb (abs_one_sub_cos_le _)).trans_eq (by ring)
      have hsum : |(zB s + u) + (zB s + v)| ≤ 2 * M_z :=
        ((abs_add_le _ _).trans (add_le_add (hzu_bd s hs u hu) (hzu_bd s hs v hv))).trans_eq
          (by ring)
      have ht2 : |ε ^ 2 * b * Real.sin (ω * s) ^ 3 * ((zB s + u) + (zB s + v))| ≤
          2 * ε ^ 2 * b * M_z :=
        (abs_mul_le (abs_mul_le hε2b (abs_sin_cube_le _)) hsum).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq
        (by change _ = (2 * ε * b + 2 * ε ^ 2 * b * M_z : ℝ); ring)) (abs_nonneg _)
    · intro s hs u hu; rw [Real.norm_eq_abs]
      have hsq : |(zB s + u) ^ 2| ≤ M_z ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hzu_bd s hs u hu) 2
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
      have hu' : |u| ≤ (m_bd / 4) * ε := hu
      have ht1 : |ε * b * (1 - Real.cos (2 * ω * s)) * u| ≤ (b * m_bd / 2) * ε ^ 2 :=
        (abs_mul_le (abs_mul_le hεb (abs_one_sub_cos_le _)) hu').trans_eq (by ring)
      have ht2 : |ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zB s + u) ^ 2| ≤ b * M_z ^ 2 * ε ^ 2 :=
        (abs_mul_le (abs_mul_le hε2b (abs_sin_cube_le _)) hsq).trans_eq (by ring)
      exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq
        (by change _ = (C_g * ε ^ 2 : ℝ); dsimp [C_g]; ring)
    · change (C_g * ε ^ 2) * max (Tmax - (0 : ℝ)) ((0 : ℝ) - 0) ≤ (m_bd / 4) * ε - 0
      simp only [sub_zero, max_eq_left hT]; exact hε_T
  obtain ⟨u, hu0, hu_cont, hu_bd, hu_deriv⟩ := picard_Icc_exists hT hPL
  let z : ℝ → ℝ := fun s ↦ zB s + u s
  have hz_neg : ∀ s ∈ Set.Icc 0 Tmax, z s ≤ -(m_bd / 2) * ε := fun s hs ↦ by
    have hb1 : zB s ≤ -(3 * m_bd / 4) * ε := (hB_bd s hs).1
    have hu1 := (abs_le.mp (hu_bd s hs)).2
    change u s ≤ (m_bd / 4) * ε at hu1
    change zB s + u s ≤ _; linarith
  have hz_abs : ∀ s ∈ Set.Icc 0 Tmax, |z s| ≤ M_z := fun s hs ↦ by
    have ha_le : (a : ℝ) ≤ m_bd / 4 := by change (m_bd / 4) * ε ≤ m_bd / 4; nlinarith
    exact (abs_add_le _ _).trans (add_le_add (hB_bd s hs).2 ((hu_bd s hs).trans ha_le))
  have hz_ne : ∀ s ∈ Set.Icc 0 Tmax, z s ≠ 0 := fun s hs ↦
    (lt_of_le_of_lt (hz_neg s hs) (by nlinarith)).ne
  have hz_deriv : ∀ s ∈ Set.Icc 0 Tmax, HasDerivWithinAt z (b * Real.sin (ω * s) +
      ε * b * (1 - Real.cos (2 * ω * s)) * z s + ε ^ 2 * b * Real.sin (ω * s) ^ 3 * z s ^ 2)
      (Set.Icc 0 Tmax) s := fun s hs ↦ by
    convert ((hasDerivAt_basicBernoulliZ ε b hω.ne' c₀ s).hasDerivWithinAt
      (s := Set.Icc 0 Tmax)).add (hu_deriv s hs) using 1
    dsimp only [z, zB, g]; ring
  let x : ℝ → ℝ := fun s ↦ L + (z s)⁻¹
  have hx_sol : IsBasicRiccatiSolOn b L ε ω Tmax x := by
    refine ⟨continuousOn_const.add
      (((continuous_basicBernoulliZ ε b ω c₀).continuousOn.add hu_cont).inv₀ hz_ne),
      fun s hs ↦ ?_⟩
    convert ((hz_deriv s hs).inv (hz_ne s hs)).const_add L using 1
    have hzs := hz_ne s hs
    dsimp only [x]; rw [show 2 * ω * s = 2 * (ω * s) by ring, cos_two_mul_eq]; field_simp; ring
  have hx0 : x 0 = L + y₀ := by
    change L + (basicBernoulliZ ε b ω c₀ 0 + u 0)⁻¹ = L + y₀
    rw [basicBernoulliZ_zero, hu0, add_zero]; dsimp only [c₀]; rw [inv_inv]
  refine ⟨x, hx_sol, hx0, fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun x' hx' hx'0 ↦ basic_riccati_unique_on hx_sol hx' (hx'0.trans hx0.symm)⟩
  · change L + (z s)⁻¹ - L < 0; rw [add_sub_cancel_left]
    exact inv_neg''.mpr (lt_of_le_of_lt (hz_neg s hs) (by nlinarith))
  · change |(L + (z s)⁻¹ - L)⁻¹| ≤ M_z; rw [add_sub_cancel_left, inv_inv]; exact hz_abs s hs

/-- Fifth-order reciprocal expansion on $[0, T_{\max}]$ at the critical boundary
$y_0 = -\frac{\omega}{2b}$ for any solution family of `IsBasicRiccatiSolOn`. -/
theorem basic_riccati_inv_expansion_neg_half {b L ω Tmax : ℝ}
    (hb : 0 < b) (hω : 0 < ω) (hT : 0 ≤ Tmax)
    {x : ℝ → ℝ → ℝ}
    (hx : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsBasicRiccatiSolOn b L ε ω Tmax (x ε) ∧ x ε 0 = L - ω / (2 * b)) :
    let c₀ : ℝ := (-(ω / (2 * b)))⁻¹
    ∃ CB ≥ 0, ∃ C5 ≥ 0,
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ s ∈ Set.Icc 0 Tmax, x ε s - L < 0) ∧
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
  obtain ⟨CB, hCB_nn, hCB_bd⟩ := basicBernoulliZ_expansion_bound hb hω c₀ hT
  obtain ⟨M0, _, hM0⟩ := supBound_Icc (continuous_basicZ0 b ω c₀) (Tmax := Tmax)
  obtain ⟨M1, _, hM1⟩ := supBound_Icc (continuous_basicZ1 b ω c₀) (Tmax := Tmax)
  obtain ⟨MB2, _, hMB2⟩ := supBound_Icc (continuous_basicZB2 b ω c₀) (Tmax := Tmax)
  obtain ⟨MW2, _, hMW2⟩ := supBound_Icc (continuous_basicW2 b ω c₀) (Tmax := Tmax)
  obtain ⟨MW3, _, hMW3⟩ := supBound_Icc (continuous_basicW3 b ω c₀) (Tmax := Tmax)
  obtain ⟨MW4, _, hMW4⟩ := supBound_Icc (continuous_basicW4 b ω c₀) (Tmax := Tmax)
  obtain ⟨M, _, hex⟩ := basic_riccati_exists_unique_neg_half L hb hω hT
  let MZ : ℝ := M0 + M1 + MB2 + MW2
  let MA : ℝ := M0 + M1 + MB2 + CB + MW2 + MW3 + MW4
  let K5 : ℝ := 2 * b + b * (M + MA)
  let B5 : ℝ := 2 * b * MW4 +
    b * ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2)
  let C5 : ℝ := B5 * Tmax * Real.exp (K5 * Tmax)
  refine ⟨CB, hCB_nn, C5, by positivity, ?_⟩
  filter_upwards [hex, hx, Ioc_mem_nhdsGT zero_lt_one] with ε h_ex h_x hε_ioc
  obtain ⟨hε_pos, hε_le⟩ := hε_ioc
  obtain ⟨x_ex, _, _, hx_ex_neg, hx_ex_box, hx_ex_uniq⟩ := h_ex
  have hx0' : x ε 0 = L + -(ω / (2 * b)) := by rw [h_x.2]; ring
  have heq : Set.EqOn (x ε) x_ex (Set.Icc 0 Tmax) := hx_ex_uniq (x ε) h_x.1 hx0'
  have hx_neg : ∀ s ∈ Set.Icc 0 Tmax, x ε s - L < 0 := fun s hs ↦ by
    rw [heq hs]; exact hx_ex_neg s hs
  have hz_box : ∀ s ∈ Set.Icc 0 Tmax, |(x ε s - L)⁻¹| ≤ M := fun s hs ↦ by
    rw [heq hs]; exact hx_ex_box s hs
  refine ⟨hx_neg, hCB_bd ε ⟨hε_pos, hε_le⟩, ?_⟩
  let zε : ℝ → ℝ := fun s ↦ (x ε s - L)⁻¹
  let zB := basicBernoulliZ ε b ω c₀; let z0 := basicZ0 b ω c₀; let z1 := basicZ1 b ω c₀
  let zB2 := basicZB2 b ω c₀; let w2 := basicW2 b ω c₀; let w3 := basicW3 b ω c₀
  let w4 := basicW4 b ω c₀
  let zApprox : ℝ → ℝ := fun s ↦ z0 s + ε * z1 s + ε ^ 2 * (zB2 s + w2 s)
  let A : ℝ → ℝ := fun s ↦ zB s + ε ^ 2 * w2 s + ε ^ 3 * w3 s + ε ^ 4 * w4 s
  let R5 : ℝ → ℝ := fun s ↦ zε s - A s
  let R5' : ℝ → ℝ := fun s ↦
    (ε * b * (1 - Real.cos (2 * ω * s)) + ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)) * R5 s +
      (ε ^ 5 * b * (1 - Real.cos (2 * ω * s)) * w4 s +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * ((A s + zApprox s) * (A s - zApprox s) +
          ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)))
  have hR5_cont : ContinuousOn R5 (Set.Icc 0 Tmax) :=
    ((h_x.1.continuousOn.sub continuousOn_const).inv₀
      (fun s hs ↦ (hx_neg s hs).ne)).sub (by dsimp [A, zB, w2, w3, w4]; fun_prop)
  have hR5_deriv : ∀ s ∈ Set.Ico 0 Tmax, HasDerivWithinAt R5 (R5' s) (Set.Ici s) s := fun s hs ↦ by
    refine hasDerivWithinAt_Ici_of_Icc ?_ hs
    convert (hasDerivWithinAt_inv_riccati h_x.1 (fun u hu ↦ (hx_neg u hu).ne)
      (Set.Ico_subset_Icc_self hs)).sub
      ((((hasDerivAt_basicBernoulliZ ε b hω.ne' c₀ s).hasDerivWithinAt (s := Set.Icc 0 Tmax)).add
        (((hasDerivAt_basicW2 b ω c₀ s).const_mul (ε ^ 2)).hasDerivWithinAt
          (s := Set.Icc 0 Tmax))).add
        (((hasDerivAt_basicW3 b ω c₀ s).const_mul (ε ^ 3)).hasDerivWithinAt
          (s := Set.Icc 0 Tmax)) |>.add
        (((hasDerivAt_basicW4 b ω c₀ s).const_mul (ε ^ 4)).hasDerivWithinAt
          (s := Set.Icc 0 Tmax))) using 1
    dsimp [R5, R5', zε, A, zApprox]; ring
  have hR5_0 : ‖R5 0‖ ≤ 0 := by
    rw [Real.norm_eq_abs]; dsimp [R5, zε, A, zB, w2, w3, w4]
    rw [hx0', add_sub_cancel_left]; dsimp [c₀]; simp
  have hbound : ∀ s ∈ Set.Ico 0 Tmax, ‖R5' s‖ ≤ K5 * ‖R5 s‖ + B5 * ε ^ 5 := fun s hs ↦ by
    have hs_cc := Set.Ico_subset_Icc_self hs
    have hrb := hCB_bd ε ⟨hε_pos, hε_le⟩ s hs_cc
    have hz1' : |ε * z1 s| ≤ M1 := by
      simpa only [pow_one] using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le (hM1 s hs_cc)
    have hzB_bd : |zB s| ≤ M0 + M1 + MB2 + CB := by
      have htri := abs_add_le (zB s - (z0 s + ε * z1 s + ε ^ 2 * zB2 s))
        (z0 s + ε * z1 s + ε ^ 2 * zB2 s)
      rw [sub_add_cancel] at htri
      have hsum := abs_add3_le (hM0 s hs_cc) hz1'
        (abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le (hMB2 s hs_cc))
      have hcb1 : CB * ε ^ 3 ≤ CB := mul_le_of_le_one_right hCB_nn (pow_le_one₀ hε_pos.le hε_le)
      linarith
    have hA_bd : |A s| ≤ MA :=
      abs_add4_le hzB_bd (abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le (hMW2 s hs_cc))
        (abs_pow_mul_le_of_le_one 3 hε_pos.le hε_le (hMW3 s hs_cc))
        (abs_pow_mul_le_of_le_one 4 hε_pos.le hε_le (hMW4 s hs_cc))
    have hzA_bd : |zApprox s| ≤ MZ :=
      (abs_add3_le (hM0 s hs_cc) hz1' (abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le
        ((abs_add_le _ _).trans (add_le_add (hMB2 s hs_cc) (hMW2 s hs_cc))))).trans_eq
        (by dsimp [MZ]; ring)
    have hδ3 : |A s - zApprox s| ≤ (CB + MW3 + MW4) * ε ^ 3 := by
      rw [show A s - zApprox s = (zB s - (z0 s + ε * z1 s + ε ^ 2 * zB2 s)) +
        ε ^ 3 * w3 s + ε ^ 4 * w4 s by dsimp [A, zApprox]; ring]
      exact (abs_add3_le hrb (abs_pow_mul_le_pow (k := 3) (m := 3) le_rfl hε_pos.le hε_le
        (hMW3 s hs_cc)) (abs_pow_mul_le_pow (k := 4) (m := 3) (by omega) hε_pos.le hε_le
        (hMW4 s hs_cc))).trans_eq (by ring)
    have hεb : |ε * b| ≤ b := by
      simpa only [pow_one] using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le (abs_of_pos hb).le
    have hε2b : |ε ^ 2 * b| ≤ b :=
      abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le (abs_of_pos hb).le
    have hε2bp : |ε ^ 2 * b| ≤ b * ε ^ 2 := by
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hε_pos), abs_of_pos hb]; ring_nf; rfl
    have hε5b : |ε ^ 5 * b| ≤ b * ε ^ 5 := by
      rw [abs_mul, abs_of_pos (pow_pos hε_pos 5), abs_of_pos hb]; ring_nf; rfl
    have hcoeff : |ε * b * (1 - Real.cos (2 * ω * s)) +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)| ≤ K5 :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_mul_le hεb (abs_one_sub_cos_le _)).trans_eq (by ring))
        ((abs_mul_le (abs_mul_le hε2b (abs_sin_cube_le _))
          ((abs_add_le _ _).trans (add_le_add (hz_box s hs_cc) hA_bd))).trans_eq (by ring)))
    have hinh1 : |ε ^ 5 * b * (1 - Real.cos (2 * ω * s)) * w4 s| ≤ 2 * b * MW4 * ε ^ 5 :=
      (abs_mul_le (abs_mul_le hε5b (abs_one_sub_cos_le _)) (hMW4 s hs_cc)).trans_eq (by ring)
    have hinh2 : |ε ^ 2 * b * Real.sin (ω * s) ^ 3 *
        ((A s + zApprox s) * (A s - zApprox s) +
          ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2))| ≤
        b * ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 5 := by
      have hp1 : |(A s + zApprox s) * (A s - zApprox s)| ≤ (MA + MZ) * (CB + MW3 + MW4) * ε ^ 3 :=
        (abs_mul_le ((abs_add_le _ _).trans (add_le_add hA_bd hzA_bd)) hδ3).trans_eq (by ring)
      have hsum := (abs_add_le _ _).trans (add_le_add (hMB2 s hs_cc) (hMW2 s hs_cc))
      have hsum_sq : |(zB2 s + w2 s) ^ 2| ≤ (MB2 + MW2) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
      have h2z1 : |2 * z1 s| ≤ 2 * M1 := by
        rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hM1 s hs_cc) zero_le_two
      have hq1 : |2 * z1 s * (zB2 s + w2 s)| ≤ 2 * M1 * (MB2 + MW2) := abs_mul_le h2z1 hsum
      have hq2 : |ε * (zB2 s + w2 s) ^ 2| ≤ (MB2 + MW2) ^ 2 := by
        simpa only [pow_one] using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le hsum_sq
      have hp2 : |ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)| ≤
          (2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 3 := by
        rw [abs_mul, abs_of_pos (pow_pos hε_pos 3), mul_comm]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hq1 hq2))
          (pow_pos hε_pos 3).le
      have htot : |(A s + zApprox s) * (A s - zApprox s) +
            ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2)| ≤
          ((MA + MZ) * (CB + MW3 + MW4) + 2 * M1 * (MB2 + MW2) + (MB2 + MW2) ^ 2) * ε ^ 3 :=
        ((abs_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)
      exact (abs_mul_le (abs_mul_le hε2bp (abs_sin_cube_le _)) htot).trans_eq (by ring)
    have hleft : |(ε * b * (1 - Real.cos (2 * ω * s)) +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * (zε s + A s)) * R5 s| ≤ K5 * |R5 s| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    have hright : |ε ^ 5 * b * (1 - Real.cos (2 * ω * s)) * w4 s +
        ε ^ 2 * b * Real.sin (ω * s) ^ 3 * ((A s + zApprox s) * (A s - zApprox s) +
          ε ^ 3 * (2 * z1 s * (zB2 s + w2 s) + ε * (zB2 s + w2 s) ^ 2))| ≤ B5 * ε ^ 5 :=
      ((abs_add_le _ _).trans (add_le_add hinh1 hinh2)).trans_eq (by dsimp [B5]; ring)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add hleft hright)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hR5_cont hR5_deriv hR5_0 hbound
  intro s hs
  have hs1 : |R5 s| ≤ gronwallBound 0 K5 (B5 * ε ^ 5) s := by
    simpa [Real.norm_eq_abs] using hgron s hs
  have hg1 := gronwallBound_zero_le (s :=
    s) (by positivity : 0 ≤ K5) (by positivity : 0 ≤ B5 * ε ^ 5)
  have hg2 : (B5 * ε ^ 5) * s * Real.exp (K5 * s) ≤ C5 * ε ^ 5 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp [C5]; ring)
  exact hs1.trans (hg1.trans hg2)

end Papers.arxiv_2203_11696
