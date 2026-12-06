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

public import Papers.arxiv_2203_11696.Defs
public import Papers.arxiv_2203_11696.BasicZeroBoundaryExpansions
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.Order.Compact

/-!
# Equilibrium Boundary Case $y_0 = 0$: Existence and Uniqueness for the Noiseless Basic Riccati ODE

This module formalizes Picard–Lindelöf existence, uniqueness, and the $\mathcal{O}(\epsilon^6)$
expansion remainder bound at the equilibrium initial-condition boundary regime $y_0 = 0$ for the
noiseless basic quadratic extremum seeking Riccati ODE `IsBasicRiccatiSolOn b L ε ω Tmax`
(Eq. (7), ) in Proposition III.1 of Metsch, Neuhauser,
Jouffroy, Laleg-Kirati, and Reger (`arXiv:2203.11696v1`), proved under standard Lean axioms.
The expansion terms `zeroU1`–`zeroU4`, `zeroApprox`, and remainder lemmas live upstream in
`Papers.arxiv_2203_11696.BasicZeroBoundaryExpansions`, and the $\mathcal{O}(\epsilon^2)$
extraction error asymptotics live downstream in
`Papers.arxiv_2203_11696.BasicZeroBoundaryExtraction`.

## Main declarations
- `Papers.arxiv_2203_11696.basic_riccati_exists_unique_zero_with_rem` and
  `Papers.arxiv_2203_11696.basic_riccati_exists_unique_zero`: existence, uniqueness, and
  $\mathcal{O}(\epsilon^6)$ expansion remainder on $[0, T_{\max}]$ for small $\epsilon > 0$
  starting at $x(0) = L$.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Common Helpers -/

private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_sub_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub a b).trans (add_le_add ha hb)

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

private theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {f' Tmax s : ℝ}
    (h : HasDerivWithinAt f f' (Set.Icc 0 Tmax) s) (hs : s ∈ Set.Ico 0 Tmax) :
    HasDerivWithinAt f f' (Set.Ici s) s := by
  refine h.mono_of_mem_nhdsWithin ?_
  exact Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) (fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)

private theorem zero_riccati_unique_on {b L ε ω Tmax : ℝ} {x x' : ℝ → ℝ}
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
    have h1 : |b| * |Real.sin (ω * s)| ≤ |b| := by nlinarith [abs_nonneg b]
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

/-! ### Existence and Uniqueness at $y_0 = 0$ -/

private noncomputable def zeroPerturbRhs (ε b ω s v : ℝ) : ℝ :=
  -zeroRemE6 ε b ω s -
    2 * b * Real.sin (ω * s) * (zeroApprox ε b ω s + ε * Real.sin (ω * s)) * v -
    b * Real.sin (ω * s) * v ^ 2

private theorem zeroPerturbRhs_lip {b ω Tmax M_y C6 ε : ℝ}
    (hb : 0 < b) (hM_y : 0 ≤ M_y)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1) (hC6_ε : C6 * ε ≤ 1)
    (hy_bd : ∀ s ∈ Set.Icc 0 Tmax, |zeroApprox ε b ω s + ε * Real.sin (ω * s)| ≤ M_y * ε)
    {s : ℝ} (hs : s ∈ Set.Icc 0 Tmax) :
    LipschitzOnWith ⟨2 * b * M_y + 2 * b, by positivity⟩ (zeroPerturbRhs ε b ω s)
      (Metric.closedBall (0 : ℝ) (C6 * ε ^ 6)) := by
  refine LipschitzOnWith.of_dist_le_mul (fun u hu v hv ↦ ?_)
  have ha_le1 : C6 * ε ^ 6 ≤ 1 := by
    calc C6 * ε ^ 6 = (C6 * ε) * ε ^ 5 := by ring
      _ ≤ 1 * 1 := mul_le_mul hC6_ε (pow_le_one₀ hε_pos.le hε_le_one) (pow_nonneg hε_pos.le 5)
          zero_le_one
      _ = 1 := one_mul 1
  rw [Real.dist_eq, Real.dist_eq,
    show zeroPerturbRhs ε b ω s u - zeroPerturbRhs ε b ω s v =
      (-2 * b * Real.sin (ω * s) * (zeroApprox ε b ω s + ε * Real.sin (ω * s)) -
        b * Real.sin (ω * s) * (u + v)) * (u - v) by dsimp [zeroPerturbRhs]; ring,
    abs_mul]
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu hv
  have hu' : |u| ≤ C6 * ε ^ 6 := hu
  have hv' : |v| ≤ C6 * ε ^ 6 := hv
  have hsin := Real.abs_sin_le_one (ω * s)
  have hya : |zeroApprox ε b ω s + ε * Real.sin (ω * s)| ≤ M_y :=
    (hy_bd s hs).trans (mul_le_of_le_one_right hM_y hε_le_one)
  have huv : |u + v| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [hu'.trans ha_le1, hv'.trans ha_le1])
  have h2bsin : |-2 * b * Real.sin (ω * s)| ≤ 2 * b := by
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos hb]
    exact mul_le_of_le_one_right (by positivity) hsin
  have hbsin : |b * Real.sin (ω * s)| ≤ b := by
    rw [abs_mul, abs_of_pos hb]; exact mul_le_of_le_one_right hb.le hsin
  have ht1 := abs_mul_le h2bsin hya
  have ht2 : |b * Real.sin (ω * s) * (u + v)| ≤ 2 * b :=
    (abs_mul_le hbsin huv).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right ((abs_sub_le_add ht1 ht2).trans_eq
    (by change _ = (2 * b * M_y + 2 * b : ℝ); ring)) (abs_nonneg _)

private theorem zeroPerturbRhs_norm_le {b ω Tmax M_y C_E C6 ε : ℝ}
    (hb : 0 < b) (hCE : 0 ≤ C_E)
    (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hpert_ε : (2 * b * M_y * C6 + b * C6 ^ 2) * ε ≤ 1)
    (he6_bd : ∀ s ∈ Set.Icc 0 Tmax, |zeroRemE6 ε b ω s| ≤ C_E * ε ^ 6)
    (hy_bd : ∀ s ∈ Set.Icc 0 Tmax, |zeroApprox ε b ω s + ε * Real.sin (ω * s)| ≤ M_y * ε)
    {s : ℝ} (hs : s ∈ Set.Icc 0 Tmax) {u : ℝ}
    (hu : u ∈ Metric.closedBall (0 : ℝ) (C6 * ε ^ 6)) :
    ‖zeroPerturbRhs ε b ω s u‖ ≤ (⟨(C_E + 1) * ε ^ 6, by positivity⟩ : NNReal) := by
  rw [Real.norm_eq_abs]; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
  have hsin := Real.abs_sin_le_one (ω * s)
  have hhe6 : |-zeroRemE6 ε b ω s| ≤ C_E * ε ^ 6 := by rw [abs_neg]; exact he6_bd s hs
  have h2bsin : |2 * b * Real.sin (ω * s)| ≤ 2 * b := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hb]; exact mul_le_of_le_one_right (by positivity) hsin
  have hbsin : |b * Real.sin (ω * s)| ≤ b := by
    rw [abs_mul, abs_of_pos hb]; exact mul_le_of_le_one_right hb.le hsin
  have hu' : |u| ≤ C6 * ε ^ 6 := hu
  have hlin : |2 * b * Real.sin (ω * s) * (zeroApprox ε b ω s + ε * Real.sin (ω * s)) * u| ≤
      (2 * b * M_y * C6) * ε ^ 7 :=
    (abs_mul_le (abs_mul_le h2bsin (hy_bd s hs)) hu').trans_eq (by ring)
  have hquad : |b * Real.sin (ω * s) * u ^ 2| ≤ b * C6 ^ 2 * ε ^ 7 := by
    have hu2 : |u ^ 2| ≤ C6 ^ 2 * ε ^ 12 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hu' 2).trans_eq (by ring)
    have h12 : C6 ^ 2 * ε ^ 12 ≤ C6 ^ 2 * ε ^ 7 := by
      calc C6 ^ 2 * ε ^ 12 = (C6 ^ 2 * ε ^ 7) * ε ^ 5 := by ring
        _ ≤ (C6 ^ 2 * ε ^ 7) * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (n := 5) hε_pos.le hε_le_one) (by positivity)
        _ = C6 ^ 2 * ε ^ 7 := mul_one _
    exact (abs_mul_le hbsin (hu2.trans h12)).trans_eq (by ring)
  have h76 : (2 * b * M_y * C6) * ε ^ 7 + b * C6 ^ 2 * ε ^ 7 ≤ ε ^ 6 := by
    calc _ = ((2 * b * M_y * C6 + b * C6 ^ 2) * ε) * ε ^ 6 := by ring
      _ ≤ 1 * ε ^ 6 := mul_le_mul_of_nonneg_right hpert_ε (pow_nonneg hε_pos.le 6)
      _ = ε ^ 6 := one_mul _
  have htri := abs_sub_le_add (abs_sub_le_add hhe6 hlin) hquad
  change |zeroPerturbRhs ε b ω s u| ≤ (C_E + 1) * ε ^ 6
  dsimp [zeroPerturbRhs]; linarith only [htri, h76]

/-- Existence, uniqueness, and $\mathcal{O}(\epsilon^6)$ asymptotic expansion remainder for the
noiseless basic Riccati ODE on $[0, T_{\max}]$ for small $\epsilon > 0$ at $y_0 = 0$. -/
theorem basic_riccati_exists_unique_zero_with_rem {b ω Tmax : ℝ} (L : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hT : 0 ≤ Tmax) :
    ∃ C6 ≥ 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω Tmax x ∧
        x 0 = L ∧
        (∀ s ∈ Set.Icc 0 Tmax, |x s - L - zeroApprox ε b ω s| ≤ C6 * ε ^ 6) ∧
        (∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω Tmax x' → x' 0 = L →
          Set.EqOn x' x (Set.Icc 0 Tmax)) := by
  obtain ⟨M1, _, hM1⟩ := supBound_Icc (continuous_zeroU1 b ω) (Tmax := Tmax)
  obtain ⟨M2, _, hM2⟩ := supBound_Icc (continuous_zeroU2 b ω) (Tmax := Tmax)
  obtain ⟨M3, _, hM3⟩ := supBound_Icc (continuous_zeroU3 b ω) (Tmax := Tmax)
  obtain ⟨M4, _, hM4⟩ := supBound_Icc (continuous_zeroU4 b ω) (Tmax := Tmax)
  let M_y : ℝ := M1 + M2 + M3 + M4 + 1
  let C_E : ℝ := 2 * b * M4 + b * ((2 * M1 * M3 + M2 ^ 2) + 2 * (M1 * M4 + M2 * M3) +
    (2 * M2 * M4 + M3 ^ 2) + 2 * M3 * M4 + M4 ^ 2)
  let C6 : ℝ := (C_E + 1) * (Tmax + 1)
  have hM_y_pos : 0 < M_y := by positivity
  have hCE_nn : 0 ≤ C_E := by
    dsimp [C_E]
    have h1 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0 ⟨le_rfl, hT⟩)
    have h2 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0 ⟨le_rfl, hT⟩)
    have h3 : 0 ≤ M3 := (abs_nonneg _).trans (hM3 0 ⟨le_rfl, hT⟩)
    have h4 : 0 ≤ M4 := (abs_nonneg _).trans (hM4 0 ⟨le_rfl, hT⟩)
    positivity
  have hC6_pos : 0 < C6 := by dsimp [C6]; positivity
  refine ⟨C6, hC6_pos.le, ?_⟩
  let ε₁ : ℝ := min 1 (min (1 / (C6 + 1)) (1 / (2 * b * M_y * C6 + b * C6 ^ 2 + 1)))
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (lt_min (by positivity) (by positivity)) :
    0 < ε₁)] with ε hε_ioc
  obtain ⟨hε_pos, hε_top⟩ := hε_ioc
  have hε_le_one : ε ≤ 1 := hε_top.trans (min_le_left _ _)
  have hC6_ε : C6 * ε ≤ 1 := mul_le_of_le_div_succ hε_pos.le hC6_pos.le
    (hε_top.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hpert_ε : (2 * b * M_y * C6 + b * C6 ^ 2) * ε ≤ 1 :=
    mul_le_of_le_div_succ hε_pos.le (by positivity)
      (hε_top.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let a : NNReal := ⟨C6 * ε ^ 6, by positivity⟩
  let L_bnd : NNReal := ⟨(C_E + 1) * ε ^ 6, by positivity⟩
  let K_lip : NNReal := ⟨2 * b * M_y + 2 * b, by positivity⟩
  have hy_bd : ∀ s ∈ Set.Icc 0 Tmax, |zeroApprox ε b ω s + ε * Real.sin (ω * s)| ≤ M_y * ε :=
    fun s hs ↦ by
    have h1' : |ε * zeroU1 b ω s| ≤ M1 := by
      simpa only [pow_one] using abs_pow_mul_le_of_le_one 1 hε_pos.le hε_le_one (hM1 s hs)
    have ha1 := abs_add4_le h1' (abs_pow_mul_le_of_le_one 2 hε_pos.le hε_le_one (hM2 s hs))
      (abs_pow_mul_le_of_le_one 3 hε_pos.le hε_le_one (hM3 s hs))
      (abs_pow_mul_le_of_le_one 4 hε_pos.le hε_le_one (hM4 s hs))
    rw [show zeroApprox ε b ω s + ε * Real.sin (ω * s) =
      ε * (ε * zeroU1 b ω s + ε ^ 2 * zeroU2 b ω s + ε ^ 3 * zeroU3 b ω s +
        ε ^ 4 * zeroU4 b ω s + Real.sin (ω * s)) by rw [zeroApprox_def]; ring,
      abs_mul, abs_of_pos hε_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add ha1 (Real.abs_sin_le_one _))) hε_pos.le
  have he6_bd : ∀ s ∈ Set.Icc 0 Tmax, |zeroRemE6 ε b ω s| ≤ C_E * ε ^ 6 :=
    fun s hs ↦ zeroRemE6_bound hb hM1 hM2 hM3 hM4 hε_pos hε_le_one hs
  have hPL : IsPicardLindelof (zeroPerturbRhs ε b ω) ⟨0, le_rfl, hT⟩ 0 a 0 L_bnd K_lip := by
    refine ⟨?_, fun u _ ↦ ?_, ?_, ?_⟩
    · intro s hs
      exact zeroPerturbRhs_lip hb hM_y_pos.le hε_pos hε_le_one hC6_ε hy_bd hs
    · have hc1 : Continuous (fun s : ℝ ↦ -zeroRemE6 ε b ω s) :=
        (continuous_zeroRemE6 ε b ω).neg
      have hc_sin : Continuous (fun s : ℝ ↦ Real.sin (ω * s)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hc2 : Continuous (fun s : ℝ ↦
          2 * b * Real.sin (ω * s) * (zeroApprox ε b ω s + ε * Real.sin (ω * s)) * u) :=
        (((continuous_const.mul hc_sin).mul
          ((continuous_zeroApprox ε b ω).add (continuous_const.mul hc_sin))).mul continuous_const)
      have hc3 : Continuous (fun s : ℝ ↦ b * Real.sin (ω * s) * u ^ 2) :=
        (continuous_const.mul hc_sin).mul continuous_const
      exact ((hc1.sub hc2).sub hc3).continuousOn
    · intro s hs u hu
      exact zeroPerturbRhs_norm_le hb hCE_nn hε_pos hε_le_one
        hpert_ε he6_bd hy_bd hs hu
    · change ((C_E + 1) * ε ^ 6) * max (Tmax - (0 : ℝ)) ((0 : ℝ) - 0) ≤ C6 * ε ^ 6 - 0
      simp only [sub_zero, max_eq_left hT]; dsimp [C6]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hT]) (by positivity : 0 ≤ C_E + 1))
        (pow_nonneg hε_pos.le 6)).trans_eq' (by ring)
  obtain ⟨u, hu0, hu_cont, hu_bd, hu_deriv⟩ := picard_Icc_exists hT hPL
  let x : ℝ → ℝ := fun s ↦ L + zeroApprox ε b ω s + u s
  have hx_sol : IsBasicRiccatiSolOn b L ε ω Tmax x := by
    refine ⟨(continuousOn_const.add (continuous_zeroApprox ε b ω).continuousOn).add hu_cont,
      fun s hs ↦ ?_⟩
    convert (((hasDerivAt_zeroApprox ε b hω.ne' s).const_add L).hasDerivWithinAt
      (s := Set.Icc 0 Tmax)).add (hu_deriv s hs) using 1
    dsimp [x, zeroPerturbRhs]; ring
  have hx0 : x 0 = L := by
    change L + zeroApprox ε b ω 0 + u 0 = L
    have hu1_0 : zeroU1 b ω 0 = 0 := by rw [zeroU1_def, mul_zero, Real.cos_zero]; ring
    have hu2_0 : zeroU2 b ω 0 = 0 := by
      rw [zeroU2_def]; simp only [mul_zero, Real.sin_zero]; ring
    have hu3_0 : zeroU3 b ω 0 = 0 := by rw [zeroU3_def, intervalIntegral.integral_same]
    have hu4_0 : zeroU4 b ω 0 = 0 := by rw [zeroU4_def, intervalIntegral.integral_same]
    rw [zeroApprox_def, hu1_0, hu2_0, hu3_0, hu4_0, hu0]; ring
  refine ⟨x, hx_sol, hx0, fun s hs ↦ ?_,
    fun x' hx' hx'0 ↦ zero_riccati_unique_on hx_sol hx' (hx'0.trans hx0.symm)⟩
  have hmem := hu_bd s hs; change |u s| ≤ C6 * ε ^ 6 at hmem
  rwa [show x s - L - zeroApprox ε b ω s = u s by dsimp [x]; ring]

/-- Existence and uniqueness of solutions to the noiseless basic Riccati ODE on $[0, T_{\max}]$
for sufficiently small $\epsilon > 0$ at the equilibrium boundary $y_0 = 0$. -/
theorem basic_riccati_exists_unique_zero {b ω Tmax : ℝ} (L : ℝ)
    (hb : 0 < b) (hω : 0 < ω) (hT : 0 ≤ Tmax) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∃ x : ℝ → ℝ,
        IsBasicRiccatiSolOn b L ε ω Tmax x ∧
        x 0 = L ∧
        (∀ x' : ℝ → ℝ, IsBasicRiccatiSolOn b L ε ω Tmax x' → x' 0 = L →
          Set.EqOn x' x (Set.Icc 0 Tmax)) := by
  obtain ⟨_, _, h⟩ := basic_riccati_exists_unique_zero_with_rem L hb hω hT
  exact h.mono fun _ ⟨x, hsol, hx0, _, huniq⟩ ↦ ⟨x, hsol, hx0, huniq⟩

end Papers.arxiv_2203_11696
