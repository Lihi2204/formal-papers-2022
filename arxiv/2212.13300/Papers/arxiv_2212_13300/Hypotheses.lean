module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elves Alves de Barros e Silva, Sergio H.
   Monari Soares, "Semilinear elliptic problems in $\mathbb{R}^N$: the interplay between the
   potential and the nonlinear term", arXiv:2212.13300v2, https://arxiv.org/abs/2212.13300.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Potential and Nonlinearity Hypotheses for Semilinear Elliptic Equations in $\mathbb{R}^N$

This module formalizes the standing Euclidean setting, the sharp Sobolev constant $S$, the
primitive $F(x, s) = \int_0^s f(x, t)\,dt$, all potential hypotheses `(V12)` and `(V_1)`--`(V_6)`,
all nonlinearity hypotheses `(f_1)`, `(\widehat{f_1})`, `(f_2)`--`(f_4)`, Carathéodory regularity,
and the auxiliary nonlinearity conditions `(g_1)`--`(g_2)`.

## Main declarations

* `Papers.arxiv_2212_13300.RN`, `Papers.arxiv_2212_13300.bestSobolevConst`,
  `Papers.arxiv_2212_13300.primitive`.
* `Papers.arxiv_2212_13300.negPotSet`, `Papers.arxiv_2212_13300.HasLocalPotBound`,
  `Papers.arxiv_2212_13300.SatisfiesV1`, `Papers.arxiv_2212_13300.SatisfiesV1With`,
  `Papers.arxiv_2212_13300.SatisfiesV2`, `Papers.arxiv_2212_13300.SatisfiesV3`,
  `Papers.arxiv_2212_13300.SatisfiesV4`, `Papers.arxiv_2212_13300.SatisfiesV5`,
  `Papers.arxiv_2212_13300.SatisfiesV6`.
* `Papers.arxiv_2212_13300.SatisfiesF1`, `Papers.arxiv_2212_13300.SatisfiesF1Hat`,
  `Papers.arxiv_2212_13300.SatisfiesF2`, `Papers.arxiv_2212_13300.SatisfiesF3`,
  `Papers.arxiv_2212_13300.SatisfiesF4`, `Papers.arxiv_2212_13300.IsCaratheodory`,
  `Papers.arxiv_2212_13300.SatisfiesG1`, `Papers.arxiv_2212_13300.SatisfiesG2`.

## Source correspondence

* `main.tex` (`arXiv:2212.13300v2`):
  `\label{V12}`, `(V_1)`--`(V_2)`, normalized `(V_2)` (`SatisfiesV3`, Thm 4.1),
  `(V_3)` (`SatisfiesV4`), `(V_4)` (`SatisfiesV5`), `(V_5)`/`(V_6)` (`SatisfiesV6`, Thm 4.2),
  `(f_1)`, `(\widehat{f_1})`, `(f_2)`--`(f_4)`, and `(g_1)`--`(g_2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped Interval

namespace Papers.arxiv_2212_13300

/-! ### 1. Ambient Euclidean space, sharp Sobolev constant, and primitive -/

/-- Ambient `N`-dimensional Euclidean space $\mathbb{R}^N$. -/
abbrev RN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Best Sobolev constant $S > 0$ for $\|u\|_{L^{2^*}}^2 \le S^{-1} \int |\nabla u|^2$. -/
@[expose] def bestSobolevConst (N : ℕ) : ℝ := (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2

/-- Unfolding lemma for `Papers.arxiv_2212_13300.bestSobolevConst`. -/
theorem bestSobolevConst_def (N : ℕ) :
    bestSobolevConst N = (TauCeti.sharpSobolevConst N 2)⁻¹ ^ 2 := by rfl

/-- For `3 ≤ N`, the best Sobolev constant `bestSobolevConst N` is strictly positive. -/
theorem bestSobolevConst_pos {N : ℕ} (hN : 3 ≤ N) : 0 < bestSobolevConst N := by
  rw [bestSobolevConst_def]
  have h2N : (2 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 2 < 3) hN
  have hS := TauCeti.sharpSobolevConst_pos (n := N) (p := 2) one_lt_two h2N
  positivity

/-- Nonnegativity of `bestSobolevConst N`. -/
theorem bestSobolevConst_nonneg (N : ℕ) : 0 ≤ bestSobolevConst N := by
  rw [bestSobolevConst_def]; exact sq_nonneg _

/-- Reciprocal identity `(bestSobolevConst N)⁻¹ = (sharpSobolevConst N 2)^2`. -/
theorem inv_bestSobolevConst_eq (N : ℕ) :
    (bestSobolevConst N)⁻¹ = TauCeti.sharpSobolevConst N 2 ^ 2 := by
  rw [bestSobolevConst_def, ← inv_pow, inv_inv]

/-- Primitive $F(x, s) = \int_0^s f(x, t)\,dt$ of a Carathéodory nonlinearity `f`. -/
def primitive {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, f x t

/-- Unfolding lemma for `Papers.arxiv_2212_13300.primitive`. -/
theorem primitive_def {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) (s : ℝ) :
    primitive f x s = ∫ t in (0 : ℝ)..s, f x t := by rfl

@[simp, grind =]
theorem primitive_zero {N : ℕ} (f : RN N → ℝ → ℝ) (x : RN N) : primitive f x 0 = 0 := by
  rw [primitive_def, intervalIntegral.integral_same]

/-- Fundamental theorem of calculus for `primitive f x` when `f x` is continuous. -/
theorem hasDerivAt_primitive {N : ℕ} {f : RN N → ℝ → ℝ} {x : RN N}
    (hf : Continuous (f x)) (s : ℝ) : HasDerivAt (primitive f x) (f x s) s := by
  have heq : primitive f x = fun u ↦ ∫ t in (0 : ℝ)..u, f x t := funext (primitive_def f x)
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 s) (hf.stronglyMeasurableAtFilter volume (𝓝 s)) hf.continuousAt

private theorem abs_mem_uIoc_le {a b t : ℝ} (ht : t ∈ Ι a b) : |t| ≤ max |a| |b| := by
  rcases Ioc_subset_Icc_self ht with ⟨hlo, hhi⟩
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at hlo
    rw [max_eq_right hab] at hhi
    exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) ((neg_abs_le a).trans hlo),
      hhi.trans (le_max_of_le_right (le_abs_self b))⟩
  · rw [min_eq_right hab] at hlo
    rw [max_eq_left hab] at hhi
    exact abs_le.mpr ⟨le_trans (neg_le_neg (le_max_right |a| |b|)) ((neg_abs_le b).trans hlo),
      hhi.trans (le_max_of_le_left (le_abs_self a))⟩

/-- Joint continuity of `primitive f` when `f : RN N × ℝ → ℝ` is jointly continuous. -/
theorem continuous_primitive {N : ℕ} {f : RN N → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (Function.uncurry (primitive f)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, s₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R₀ : ℝ := |s₀| + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  set K : Set (RN N × ℝ) := Metric.closedBall x₀ 1 ×ˢ Icc (-R₀) R₀
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  set M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hKM : ∀ p ∈ K, |Function.uncurry f p| ≤ M := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hM₀ p hp).trans (le_max_left M₀ 1)
  have huc : UniformContinuousOn (Function.uncurry f) K :=
    hK.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * R₀)) (by positivity)
  refine ⟨min 1 (min δ₁ (ε / (2 * M))), by positivity, fun {q} hq ↦ ?_⟩
  rcases q with ⟨x, s⟩
  have hdx : dist x x₀ < min 1 (min δ₁ (ε / (2 * M))) :=
    (le_max_left (dist x x₀) (dist s s₀)).trans_lt hq
  have hds : |s - s₀| < min 1 (min δ₁ (ε / (2 * M))) :=
    (le_max_right (dist x x₀) (dist s s₀)).trans_lt hq
  have hxK : x ∈ Metric.closedBall x₀ 1 :=
    mem_closedBall.mpr (hdx.trans_le (min_le_left _ _)).le
  have habs_s : |s| ≤ R₀ := by
    have h1 : |s - s₀| ≤ 1 := (hds.trans_le (min_le_left _ _)).le
    have h2 := abs_sub_abs_le_abs_sub s s₀
    dsimp [R₀]; linarith
  have habs_s₀ : |s₀| ≤ R₀ := by dsimp [R₀]; linarith
  have hfx_cont : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hfx₀_cont : Continuous (f x₀) := hf.comp (continuous_const.prodMk continuous_id)
  have hsplit : primitive f x s - primitive f x₀ s₀ =
      (∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)) + (∫ t in s₀..s, f x t) := by
    rw [primitive_def, primitive_def,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hfx_cont.intervalIntegrable 0 s₀) (hfx_cont.intervalIntegrable s₀ s),
      intervalIntegral.integral_sub (hfx_cont.intervalIntegrable 0 s₀)
        (hfx₀_cont.intervalIntegrable 0 s₀)]
    ring
  have hI1_raw := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s₀)
    (f := fun t ↦ f x t - f x₀ t) (C := ε / (2 * R₀)) fun t ht ↦ by
      have ht_abs : |t| ≤ R₀ := by
        simpa only [abs_zero, max_eq_right (abs_nonneg s₀)] using
          (abs_mem_uIoc_le ht).trans (by simp [habs_s₀])
      have ht_mem : t ∈ Icc (-R₀) R₀ := abs_le.mp ht_abs
      have hd : dist (x, t) (x₀, t) < δ₁ := by
        simpa [Prod.dist_eq, dist_self] using
          hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact (huc₁ (x, t) ⟨hxK, ht_mem⟩ (x₀, t) ⟨mem_closedBall_self zero_le_one, ht_mem⟩ hd).le
  have hI1 : |∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)| ≤ ε / (2 * R₀) * |s₀| := by
    simpa only [Real.norm_eq_abs, sub_zero] using hI1_raw
  have hI1' : |∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)| < ε / 2 := by
    have hs₀_lt : |s₀| < R₀ := by dsimp [R₀]; linarith
    calc
      |∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)| ≤ ε / (2 * R₀) * |s₀| := hI1
      _ < ε / (2 * R₀) * R₀ := mul_lt_mul_of_pos_left hs₀_lt (by positivity)
      _ = ε / 2 := by field_simp [hR₀.ne']
  have hI2_raw := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := s)
    (f := f x) (C := M) fun t ht ↦ by
      simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using
        hKM (x, t) ⟨hxK, abs_le.mp ((abs_mem_uIoc_le ht).trans (max_le habs_s₀ habs_s))⟩
  have hI2 : |∫ t in s₀..s, f x t| ≤ M * |s - s₀| := by
    simpa only [Real.norm_eq_abs] using hI2_raw
  have hI2' : |∫ t in s₀..s, f x t| < ε / 2 := by
    have hds_lt : |s - s₀| < ε / (2 * M) :=
      hds.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc
      |∫ t in s₀..s, f x t| ≤ M * |s - s₀| := hI2
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hds_lt hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [Real.dist_eq, Function.uncurry_apply_pair, Function.uncurry_apply_pair, hsplit]
  linarith [abs_add_le (∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)) (∫ t in s₀..s, f x t), hI1', hI2']

/-! ### 2. Potential hypotheses `(V12)` and `(V_1)`--`(V_6)` -/

/-- Set `{x ∈ ℝ^N | V x < 0}` where the potential `V` is negative (`Ω` in the source). -/
@[expose] def negPotSet {N : ℕ} (V : RN N → ℝ) : Set (RN N) := {x : RN N | V x < 0}

/-- Unfolding lemma for `Papers.arxiv_2212_13300.negPotSet`. -/
theorem negPotSet_def {N : ℕ} (V : RN N → ℝ) : negPotSet V = {x : RN N | V x < 0} := by rfl

@[simp, grind =]
theorem mem_negPotSet_iff {N : ℕ} {V : RN N → ℝ} {x : RN N} : x ∈ negPotSet V ↔ V x < 0 := by rfl

/-- `negPotSet V` is open when `V` is continuous. -/
theorem isOpen_negPotSet {N : ℕ} {V : RN N → ℝ} (hV : Continuous V) : IsOpen (negPotSet V) :=
  isOpen_lt hV continuous_const

/-- `negPotSet V` is Borel measurable when `V` is continuous. -/
theorem measurableSet_negPotSet {N : ℕ} {V : RN N → ℝ} (hV : Continuous V) :
    MeasurableSet (negPotSet V) :=
  (isOpen_negPotSet hV).measurableSet

/-- `negPotSet V` is empty iff `V` is everywhere nonnegative. -/
theorem negPotSet_eq_empty_iff {N : ℕ} {V : RN N → ℝ} :
    negPotSet V = ∅ ↔ ∀ x, 0 ≤ V x := by
  simp [negPotSet_def, Set.eq_empty_iff_forall_notMem]

/-- `negPotSet V` is nonempty iff `V` takes a negative value somewhere. -/
theorem negPotSet_nonempty_iff {N : ℕ} {V : RN N → ℝ} :
    (negPotSet V).Nonempty ↔ ∃ x, V x < 0 := by rfl

/-- Local upper bound `(V12)`: `V x ≤ V_inf` on `B_{r₀}(x₀)` with `V_inf, r₀ > 0`. -/
@[expose] def HasLocalPotBound {N : ℕ} (V : RN N → ℝ) (x₀ : RN N) (r₀ V_inf : ℝ) : Prop :=
  0 < V_inf ∧ 0 < r₀ ∧ ∀ x ∈ Metric.ball x₀ r₀, V x ≤ V_inf

/-- Unfolding lemma for `Papers.arxiv_2212_13300.HasLocalPotBound`. -/
theorem hasLocalPotBound_def {N : ℕ} (V : RN N → ℝ) (x₀ : RN N) (r₀ V_inf : ℝ) :
    HasLocalPotBound V x₀ r₀ V_inf =
      (0 < V_inf ∧ 0 < r₀ ∧ ∀ x ∈ Metric.ball x₀ r₀, V x ≤ V_inf) := by rfl

@[simp, grind =]
theorem hasLocalPotBound_iff {N : ℕ} (V : RN N → ℝ) (x₀ : RN N) (r₀ V_inf : ℝ) :
    HasLocalPotBound V x₀ r₀ V_inf ↔
      0 < V_inf ∧ 0 < r₀ ∧ ∀ x ∈ Metric.ball x₀ r₀, V x ≤ V_inf := by rfl

/-- Hypothesis `(V_1)`: `V` is continuous and either `V ≥ 0` with `(V12)`, or `Ω = negPotSet V`
is nonempty, bounded, and `inf_Ω V > -S / |Ω|^{2/N}`. -/
@[expose] def SatisfiesV1 (N : ℕ) (V : RN N → ℝ) : Prop :=
  Continuous V ∧
    (((∀ x, 0 ≤ V x) ∧ ∃ x₀ r₀ V_inf, HasLocalPotBound V x₀ r₀ V_inf) ∨
      ((negPotSet V).Nonempty ∧ Bornology.IsBounded (negPotSet V) ∧
        -(bestSobolevConst N / (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ))) <
          sInf (V '' negPotSet V)))

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV1`. -/
theorem satisfiesV1_def (N : ℕ) (V : RN N → ℝ) :
    SatisfiesV1 N V =
      (Continuous V ∧
        (((∀ x, 0 ≤ V x) ∧ ∃ x₀ r₀ V_inf, HasLocalPotBound V x₀ r₀ V_inf) ∨
          ((negPotSet V).Nonempty ∧ Bornology.IsBounded (negPotSet V) ∧
            -(bestSobolevConst N / (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ))) <
              sInf (V '' negPotSet V)))) := by rfl

@[simp, grind =]
theorem satisfiesV1_iff (N : ℕ) (V : RN N → ℝ) :
    SatisfiesV1 N V ↔
      Continuous V ∧
        (((∀ x, 0 ≤ V x) ∧ ∃ x₀ r₀ V_inf, HasLocalPotBound V x₀ r₀ V_inf) ∨
          ((negPotSet V).Nonempty ∧ Bornology.IsBounded (negPotSet V) ∧
            -(bestSobolevConst N / (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ))) <
              sInf (V '' negPotSet V))) := by rfl

/-- `SatisfiesV1` implies continuity of `V`. -/
theorem SatisfiesV1.continuous {N : ℕ} {V : RN N → ℝ} (hV : SatisfiesV1 N V) : Continuous V :=
  hV.1

/-- `V '' negPotSet V` is bounded below whenever `V` satisfies `(V_1)`. -/
theorem SatisfiesV1.bddBelow_negPotSet {N : ℕ} {V : RN N → ℝ} (hV : SatisfiesV1 N V) :
    BddBelow (V '' negPotSet V) := by
  rcases hV with ⟨hcont, ⟨hnn, _⟩ | ⟨_, hbdd, _⟩⟩
  · rw [negPotSet_eq_empty_iff.mpr hnn, image_empty]
    exact bddBelow_empty
  · have hcpt : IsCompact (closure (negPotSet V)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    exact (hcpt.image hcont).bddBelow.mono (image_mono subset_closure)

/-- When `negPotSet V` is nonempty under `(V_1)`, its real Lebesgue measure is positive. -/
theorem SatisfiesV1.volume_real_negPotSet_pos {N : ℕ} {V : RN N → ℝ}
    (hV : SatisfiesV1 N V) (hne : (negPotSet V).Nonempty) :
    0 < volume.real (negPotSet V) := by
  rcases hV with ⟨hcont, ⟨hnn, _⟩ | ⟨_, hbdd, _⟩⟩
  · obtain ⟨x, hx⟩ := hne
    exact (not_lt_of_ge (hnn x) (mem_negPotSet_iff.mp hx)).elim
  · have hpos : 0 < volume (negPotSet V) := (isOpen_negPotSet hcont).measure_pos volume hne
    exact ENNReal.toReal_pos hpos.ne' hbdd.measure_lt_top.ne

/-- Existence of `α ≥ 0` witnessing `-α ≤ inf_Ω V` and `α |Ω|^{2/N} < S` (with `α = 0` when
`V ≥ 0` and `0 < α` when `Ω` is nonempty). -/
theorem SatisfiesV1.exists_alpha {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ} (hV : SatisfiesV1 N V) :
    ∃ α : ℝ, 0 ≤ α ∧ (∀ x, V x < 0 → -α ≤ V x) ∧
      α * (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N ∧
      ((∀ x, 0 ≤ V x) → α = 0) ∧ ((negPotSet V).Nonempty → 0 < α) := by
  rcases hV.2 with ⟨hnn, _⟩ | ⟨hne, hbdd, hinf⟩
  · refine ⟨0, le_rfl, fun x hx ↦ (not_lt_of_ge (hnn x) hx).elim, ?_, fun _ ↦ rfl, ?_⟩
    · simpa only [zero_mul] using bestSobolevConst_pos hN
    · rintro ⟨x, hx⟩
      exact (not_lt_of_ge (hnn x) hx).elim
  · have hV' : SatisfiesV1 N V := ⟨hV.1, Or.inr ⟨hne, hbdd, hinf⟩⟩
    have hbdd_im : BddBelow (V '' negPotSet V) := hV'.bddBelow_negPotSet
    have hvol_pos : 0 < volume.real (negPotSet V) := hV'.volume_real_negPotSet_pos hne
    obtain ⟨x₀, hx₀⟩ := hne
    have hinf_lt : sInf (V '' negPotSet V) < 0 :=
      (csInf_le hbdd_im ⟨x₀, hx₀, rfl⟩).trans_lt (mem_negPotSet_iff.mp hx₀)
    have hα_pos : 0 < -sInf (V '' negPotSet V) := neg_pos.mpr hinf_lt
    have hrpow_pos : 0 < (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ)) :=
      Real.rpow_pos_of_pos hvol_pos _
    refine ⟨-sInf (V '' negPotSet V), hα_pos.le, fun x hx ↦ ?_, ?_, ?_, fun _ ↦ hα_pos⟩
    · simpa only [neg_neg] using csInf_le hbdd_im ⟨x, mem_negPotSet_iff.mpr hx, rfl⟩
    · rw [← lt_div_iff₀ hrpow_pos]; linarith
    · intro hnn; exact (not_lt_of_ge (hnn x₀) (mem_negPotSet_iff.mp hx₀)).elim

/-- Parameter-pinned version of `(V_1)` recording the local ball `(x₀, r₀)`, local upper bound
`V_inf ≥ 0`, lower-bound constant `α ≥ 0`, and volume upper bound `ω ≥ |Ω|` with
`α ω^{2/N} < S`. -/
@[expose] def SatisfiesV1With (N : ℕ) (V : RN N → ℝ) (x₀ : RN N) (r₀ V_inf α ω : ℝ) : Prop :=
  Continuous V ∧ 0 < r₀ ∧ 0 ≤ V_inf ∧ (∀ x ∈ Metric.ball x₀ r₀, V x ≤ V_inf) ∧
    0 ≤ α ∧ 0 ≤ ω ∧ Bornology.IsBounded (negPotSet V) ∧ volume.real (negPotSet V) ≤ ω ∧
    (∀ x, V x < 0 → -α ≤ V x) ∧ α * ω ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV1With`. -/
theorem satisfiesV1With_def (N : ℕ) (V : RN N → ℝ) (x₀ : RN N) (r₀ V_inf α ω : ℝ) :
    SatisfiesV1With N V x₀ r₀ V_inf α ω =
      (Continuous V ∧ 0 < r₀ ∧ 0 ≤ V_inf ∧ (∀ x ∈ Metric.ball x₀ r₀, V x ≤ V_inf) ∧
        0 ≤ α ∧ 0 ≤ ω ∧ Bornology.IsBounded (negPotSet V) ∧ volume.real (negPotSet V) ≤ ω ∧
        (∀ x, V x < 0 → -α ≤ V x) ∧ α * ω ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N) := by rfl

@[simp, grind =]
theorem satisfiesV1With_iff (N : ℕ) (V : RN N → ℝ) (x₀ : RN N) (r₀ V_inf α ω : ℝ) :
    SatisfiesV1With N V x₀ r₀ V_inf α ω ↔
      Continuous V ∧ 0 < r₀ ∧ 0 ≤ V_inf ∧ (∀ x ∈ Metric.ball x₀ r₀, V x ≤ V_inf) ∧
        0 ≤ α ∧ 0 ≤ ω ∧ Bornology.IsBounded (negPotSet V) ∧ volume.real (negPotSet V) ≤ ω ∧
        (∀ x, V x < 0 → -α ≤ V x) ∧ α * ω ^ ((2 : ℝ) / (N : ℝ)) < bestSobolevConst N := by
  rfl

/-- `SatisfiesV1With` implies `SatisfiesV1` when `1 ≤ N`. -/
theorem SatisfiesV1With.satisfiesV1 {N : ℕ} (_ : 1 ≤ N) {V : RN N → ℝ}
    {x₀ : RN N} {r₀ V_inf α ω : ℝ} (hV : SatisfiesV1With N V x₀ r₀ V_inf α ω) :
    SatisfiesV1 N V := by
  rcases hV with ⟨hcont, hr₀, _, hball, hα, _, hbdd, hvol_le, hneg_lb, hsmall⟩
  refine ⟨hcont, ?_⟩
  by_cases hnn : ∀ x, 0 ≤ V x
  · refine Or.inl ⟨hnn, x₀, r₀, V_inf + 1, by linarith, hr₀, fun x hx ↦ ?_⟩
    exact (hball x hx).trans (by linarith)
  · push Not at hnn
    have hne : (negPotSet V).Nonempty := hnn
    refine Or.inr ⟨hne, hbdd, ?_⟩
    have hvol_pos : 0 < volume.real (negPotSet V) :=
      ENNReal.toReal_pos ((isOpen_negPotSet hcont).measure_pos volume hne).ne'
        hbdd.measure_lt_top.ne
    have hexp_nn : (0 : ℝ) ≤ (2 : ℝ) / (N : ℝ) := by positivity
    have hrpow_le : (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ)) ≤
        ω ^ ((2 : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow hvol_pos.le hvol_le hexp_nn
    have hα_vol : α * (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ)) <
        bestSobolevConst N :=
      (mul_le_mul_of_nonneg_left hrpow_le hα).trans_lt hsmall
    have hrpow_pos : 0 < (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ)) :=
      Real.rpow_pos_of_pos hvol_pos _
    have hlt_neg_alpha :
        -(bestSobolevConst N / (volume.real (negPotSet V)) ^ ((2 : ℝ) / (N : ℝ))) < -α := by
      linarith [(lt_div_iff₀ hrpow_pos).mpr hα_vol]
    have hle_sInf : -α ≤ sInf (V '' negPotSet V) := by
      refine le_csInf (hne.image V) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hneg_lb x (mem_negPotSet_iff.mp hx)
    exact hlt_neg_alpha.trans_le hle_sInf

/-- When `negPotSet V` is nonempty and `V > 0` for `‖x‖ ≥ R`, `(V_1)` produces a local ball
inside `negPotSet V ⊆ ball 0 R` with `V_inf = 0`. -/
theorem SatisfiesV1.exists_satisfiesV1With_of_negPotSet {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hV : SatisfiesV1 N V) (hne : (negPotSet V).Nonempty)
    {R : ℝ} (hpos : ∀ x, R ≤ ‖x‖ → 0 < V x) :
    ∃ x₀ r₀ α, SatisfiesV1With N V x₀ r₀ 0 α (volume.real (negPotSet V)) ∧
      Metric.ball x₀ r₀ ⊆ Metric.ball 0 R ∧ negPotSet V ⊆ Metric.ball 0 R := by
  have hneg_sub : negPotSet V ⊆ Metric.ball 0 R := fun x hx ↦ by
    rw [mem_ball_zero_iff]
    by_contra hge
    exact (mem_negPotSet_iff.mp hx).not_ge (hpos x (not_lt.mp hge)).le
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_negPotSet hV.continuous) x₀ hx₀
  obtain ⟨α, hα, hneg_lb, hsmall, _, _⟩ := hV.exists_alpha hN
  have hbdd : Bornology.IsBounded (negPotSet V) := by
    rcases hV.2 with ⟨hnn, _⟩ | ⟨_, hbdd, _⟩
    · exact (not_lt_of_ge (hnn x₀) (mem_negPotSet_iff.mp hx₀)).elim
    · exact hbdd
  refine ⟨x₀, r₀, α, ?_, hball_sub.trans hneg_sub, hneg_sub⟩
  exact ⟨hV.continuous, hr₀, le_rfl, fun x hx ↦ (mem_negPotSet_iff.mp (hball_sub hx)).le,
    hα, ENNReal.toReal_nonneg, hbdd, le_rfl, hneg_lb, hsmall⟩

/-- Every `V` satisfying `(V_1)` with `V > 0` outside `ball 0 R` (and `‖x₀‖ + r₀ < R` when
`V ≥ 0`) satisfies `SatisfiesV1With` with `ball x₀ r₀ ⊆ ball 0 R` and `negPotSet V ⊆ ball 0 R`. -/
theorem SatisfiesV1.exists_satisfiesV1With {N : ℕ} (hN : 3 ≤ N) {V : RN N → ℝ}
    (hV : SatisfiesV1 N V) {R : ℝ} (hpos : ∀ x, R ≤ ‖x‖ → 0 < V x)
    (hball : (∀ x, 0 ≤ V x) →
      ∃ x₀ r₀ V_inf, HasLocalPotBound V x₀ r₀ V_inf ∧ ‖x₀‖ + r₀ < R) :
    ∃ x₀ r₀ V_inf α ω, SatisfiesV1With N V x₀ r₀ V_inf α ω ∧
      Metric.ball x₀ r₀ ⊆ Metric.ball 0 R ∧ negPotSet V ⊆ Metric.ball 0 R := by
  by_cases hne : (negPotSet V).Nonempty
  · obtain ⟨x₀, r₀, α, hV1W, hsub1, hsub2⟩ :=
      hV.exists_satisfiesV1With_of_negPotSet hN hne hpos
    exact ⟨x₀, r₀, 0, α, volume.real (negPotSet V), hV1W, hsub1, hsub2⟩
  · have hnn : ∀ x, 0 ≤ V x := negPotSet_eq_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne)
    obtain ⟨x₀, r₀, V_inf, ⟨hVinf, hr₀, hbd⟩, hrad⟩ := hball hnn
    have hball_sub : Metric.ball x₀ r₀ ⊆ Metric.ball 0 R := fun x hx ↦ by
      rw [mem_ball_zero_iff]
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
      have hdist : ‖x - x₀‖ < r₀ := by
        simpa only [dist_eq_norm] using Metric.mem_ball.mp hx
      linarith
    have hneg_empty : negPotSet V = ∅ := negPotSet_eq_empty_iff.mpr hnn
    refine ⟨x₀, r₀, V_inf, 0, 0, ?_, hball_sub, ?_⟩
    · refine ⟨hV.continuous, hr₀, hVinf.le, hbd, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
      · rw [hneg_empty]; exact Bornology.isBounded_empty
      · rw [hneg_empty]; simp
      · intro x hx; exact (not_lt_of_ge (hnn x) hx).elim
      · simpa only [zero_mul] using bestSobolevConst_pos hN
    · rw [hneg_empty]; exact empty_subset _

/-- Hypothesis `(V_2)`: `Λ > 0`, `R > 0`, and `‖x‖^{(N-2)(q-2)} V(x) ≥ Λ` for `‖x‖ ≥ R`. -/
@[expose] def SatisfiesV2 (N : ℕ) (V : RN N → ℝ) (q R Λ : ℝ) : Prop :=
  0 < Λ ∧ 0 < R ∧ ∀ x, R ≤ ‖x‖ → Λ ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV2`. -/
theorem satisfiesV2_def (N : ℕ) (V : RN N → ℝ) (q R Λ : ℝ) :
    SatisfiesV2 N V q R Λ =
      (0 < Λ ∧ 0 < R ∧ ∀ x, R ≤ ‖x‖ → Λ ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x) := by rfl

@[simp, grind =]
theorem satisfiesV2_iff (N : ℕ) (V : RN N → ℝ) (q R Λ : ℝ) :
    SatisfiesV2 N V q R Λ ↔
      0 < Λ ∧ 0 < R ∧ ∀ x, R ≤ ‖x‖ → Λ ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x := by rfl

/-- `(V_2)` implies `V x > 0` for `R ≤ ‖x‖`. -/
theorem SatisfiesV2.pot_pos_of_le_norm {N : ℕ} {V : RN N → ℝ} {q R Λ : ℝ}
    (hV2 : SatisfiesV2 N V q R Λ) {x : RN N} (hx : R ≤ ‖x‖) : 0 < V x := by
  rcases hV2 with ⟨hΛ, hR, hbd⟩
  have hrpow_pos : 0 < ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) :=
    Real.rpow_pos_of_pos (hR.trans_le hx) _
  exact pos_of_mul_pos_right (hΛ.trans_le (hbd x hx)) hrpow_pos.le

/-- `(V_2)` implies `negPotSet V ⊆ Metric.ball 0 R`. -/
theorem SatisfiesV2.negPotSet_subset_ball {N : ℕ} {V : RN N → ℝ} {q R Λ : ℝ}
    (hV2 : SatisfiesV2 N V q R Λ) : negPotSet V ⊆ Metric.ball 0 R := fun x hx ↦ by
  rw [mem_ball_zero_iff]
  by_contra hge
  exact (mem_negPotSet_iff.mp hx).not_ge (hV2.pot_pos_of_le_norm (not_lt.mp hge)).le

/-- Monotonicity of `(V_2)` in `Λ`. -/
theorem SatisfiesV2.mono_lambda {N : ℕ} {V : RN N → ℝ} {q R Λ Λ' : ℝ}
    (hV2 : SatisfiesV2 N V q R Λ) (hΛ' : 0 < Λ') (hle : Λ' ≤ Λ) :
    SatisfiesV2 N V q R Λ' :=
  ⟨hΛ', hV2.2.1, fun x hx ↦ hle.trans (hV2.2.2 x hx)⟩

/-- Hypothesis `(V_3)`: `Λ > 0`, `R > 0`, and
`R^{-(N-2)(q-2)} ‖x‖^{(N-2)(q-2)} V(x) ≥ Λ` for `‖x‖ ≥ R`. -/
@[expose] def SatisfiesV3 (N : ℕ) (V : RN N → ℝ) (q R Λ : ℝ) : Prop :=
  0 < Λ ∧ 0 < R ∧
    ∀ x, R ≤ ‖x‖ → Λ * R ^ (((N : ℝ) - 2) * (q - 2)) ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV3`. -/
theorem satisfiesV3_def (N : ℕ) (V : RN N → ℝ) (q R Λ : ℝ) :
    SatisfiesV3 N V q R Λ =
      (0 < Λ ∧ 0 < R ∧
        ∀ x, R ≤ ‖x‖ →
          Λ * R ^ (((N : ℝ) - 2) * (q - 2)) ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x) := by rfl

@[simp, grind =]
theorem satisfiesV3_iff (N : ℕ) (V : RN N → ℝ) (q R Λ : ℝ) :
    SatisfiesV3 N V q R Λ ↔
      0 < Λ ∧ 0 < R ∧
        ∀ x, R ≤ ‖x‖ →
          Λ * R ^ (((N : ℝ) - 2) * (q - 2)) ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x := by rfl

/-- `(V_3)` with parameter `Λ` implies `(V_2)` with parameter `Λ * R ^ ((N - 2) * (q - 2))`. -/
theorem SatisfiesV3.satisfiesV2 {N : ℕ} {V : RN N → ℝ} {q R Λ : ℝ}
    (hV3 : SatisfiesV3 N V q R Λ) :
    SatisfiesV2 N V q R (Λ * R ^ (((N : ℝ) - 2) * (q - 2))) := by
  rcases hV3 with ⟨hΛ, hR, hbd⟩
  exact ⟨mul_pos hΛ (Real.rpow_pos_of_pos hR _), hR, hbd⟩

/-- `(V_3)` implies `V x > 0` for `R ≤ ‖x‖`. -/
theorem SatisfiesV3.pot_pos_of_le_norm {N : ℕ} {V : RN N → ℝ} {q R Λ : ℝ}
    (hV3 : SatisfiesV3 N V q R Λ) {x : RN N} (hx : R ≤ ‖x‖) : 0 < V x :=
  hV3.satisfiesV2.pot_pos_of_le_norm hx

/-- `(V_3)` implies `negPotSet V ⊆ Metric.ball 0 R`. -/
theorem SatisfiesV3.negPotSet_subset_ball {N : ℕ} {V : RN N → ℝ} {q R Λ : ℝ}
    (hV3 : SatisfiesV3 N V q R Λ) : negPotSet V ⊆ Metric.ball 0 R :=
  hV3.satisfiesV2.negPotSet_subset_ball

/-- Hypothesis `(V_4)`: `Λ, μ, R > 0` and `exp(μ ‖x‖^{(N-2)q}) V(x) ≥ Λ` for `‖x‖ ≥ R`. -/
@[expose] def SatisfiesV4 (N : ℕ) (V : RN N → ℝ) (q R Λ μ : ℝ) : Prop :=
  0 < Λ ∧ 0 < μ ∧ 0 < R ∧
    ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV4`. -/
theorem satisfiesV4_def (N : ℕ) (V : RN N → ℝ) (q R Λ μ : ℝ) :
    SatisfiesV4 N V q R Λ μ =
      (0 < Λ ∧ 0 < μ ∧ 0 < R ∧
        ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x) := by rfl

@[simp, grind =]
theorem satisfiesV4_iff (N : ℕ) (V : RN N → ℝ) (q R Λ μ : ℝ) :
    SatisfiesV4 N V q R Λ μ ↔
      0 < Λ ∧ 0 < μ ∧ 0 < R ∧
        ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) * V x := by rfl

/-- `(V_4)` implies `V x > 0` for `R ≤ ‖x‖`. -/
theorem SatisfiesV4.pot_pos_of_le_norm {N : ℕ} {V : RN N → ℝ} {q R Λ μ : ℝ}
    (hV4 : SatisfiesV4 N V q R Λ μ) {x : RN N} (hx : R ≤ ‖x‖) : 0 < V x := by
  rcases hV4 with ⟨hΛ, _, _, hbd⟩
  exact pos_of_mul_pos_right (hΛ.trans_le (hbd x hx)) (Real.exp_pos _).le

/-- `(V_4)` implies `negPotSet V ⊆ Metric.ball 0 R`. -/
theorem SatisfiesV4.negPotSet_subset_ball {N : ℕ} {V : RN N → ℝ} {q R Λ μ : ℝ}
    (hV4 : SatisfiesV4 N V q R Λ μ) : negPotSet V ⊆ Metric.ball 0 R := fun x hx ↦ by
  rw [mem_ball_zero_iff]
  by_contra hge
  exact (mem_negPotSet_iff.mp hx).not_ge (hV4.pot_pos_of_le_norm (not_lt.mp hge)).le

/-- Monotonicity of `(V_4)` in `Λ`. -/
theorem SatisfiesV4.mono_lambda {N : ℕ} {V : RN N → ℝ} {q R Λ Λ' μ : ℝ}
    (hV4 : SatisfiesV4 N V q R Λ μ) (hΛ' : 0 < Λ') (hle : Λ' ≤ Λ) :
    SatisfiesV4 N V q R Λ' μ :=
  ⟨hΛ', hV4.2.1, hV4.2.2.1, fun x hx ↦ hle.trans (hV4.2.2.2 x hx)⟩

/-- Monotonicity of `(V_4)` in `μ`: weakening `μ ≤ μ'` preserves `(V_4)`. -/
theorem SatisfiesV4.mono_mu {N : ℕ} {V : RN N → ℝ} {q R Λ μ μ' : ℝ}
    (hV4 : SatisfiesV4 N V q R Λ μ) (hμ : μ ≤ μ') :
    SatisfiesV4 N V q R Λ μ' := by
  refine ⟨hV4.1, hV4.2.1.trans_le hμ, hV4.2.2.1, fun x hx ↦ ?_⟩
  have hVpos : 0 < V x := hV4.pot_pos_of_le_norm hx
  have hexp : Real.exp (μ * ‖x‖ ^ (((N : ℝ) - 2) * q)) ≤
      Real.exp (μ' * ‖x‖ ^ (((N : ℝ) - 2) * q)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg (norm_nonneg x) _))
  exact (hV4.2.2.2 x hx).trans (mul_le_mul_of_nonneg_right hexp hVpos.le)

/-- Hypothesis `(V_5)`: sequences `(R_j), (Λ_j) ⊂ (0, ∞)` satisfying
`‖x‖^{(N-2)(q-2)} V(x) ≥ Λ_j` for `‖x‖ ≥ R_j`. -/
@[expose] def SatisfiesV5 (N : ℕ) (V : RN N → ℝ) (q : ℝ) (R Λ : ℕ → ℝ) : Prop :=
  ∀ j, 0 < R j ∧ 0 < Λ j ∧ ∀ x, R j ≤ ‖x‖ → Λ j ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV5`. -/
theorem satisfiesV5_def (N : ℕ) (V : RN N → ℝ) (q : ℝ) (R Λ : ℕ → ℝ) :
    SatisfiesV5 N V q R Λ =
      (∀ j, 0 < R j ∧ 0 < Λ j ∧
        ∀ x, R j ≤ ‖x‖ → Λ j ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x) := by rfl

@[simp, grind =]
theorem satisfiesV5_iff (N : ℕ) (V : RN N → ℝ) (q : ℝ) (R Λ : ℕ → ℝ) :
    SatisfiesV5 N V q R Λ ↔
      ∀ j, 0 < R j ∧ 0 < Λ j ∧
        ∀ x, R j ≤ ‖x‖ → Λ j ≤ ‖x‖ ^ (((N : ℝ) - 2) * (q - 2)) * V x := by rfl

/-- Each index `j` of `(V_5)` yields `(V_2)` with parameters `R j` and `Λ j`. -/
theorem SatisfiesV5.satisfiesV2 {N : ℕ} {V : RN N → ℝ} {q : ℝ} {R Λ : ℕ → ℝ}
    (hV5 : SatisfiesV5 N V q R Λ) (j : ℕ) : SatisfiesV2 N V q (R j) (Λ j) :=
  ⟨(hV5 j).2.1, (hV5 j).1, (hV5 j).2.2⟩

/-- Hypothesis `(V_6)`: `Λ, μ, R > 0` and `exp(μ (‖x‖ / R)^{(N-2)q}) V(x) ≥ Λ` for `‖x‖ ≥ R`. -/
@[expose] def SatisfiesV6 (N : ℕ) (V : RN N → ℝ) (q R Λ μ : ℝ) : Prop :=
  0 < Λ ∧ 0 < μ ∧ 0 < R ∧
    ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * (‖x‖ / R) ^ (((N : ℝ) - 2) * q)) * V x

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesV6`. -/
theorem satisfiesV6_def (N : ℕ) (V : RN N → ℝ) (q R Λ μ : ℝ) :
    SatisfiesV6 N V q R Λ μ =
      (0 < Λ ∧ 0 < μ ∧ 0 < R ∧
        ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * (‖x‖ / R) ^ (((N : ℝ) - 2) * q)) * V x) := by rfl

@[simp, grind =]
theorem satisfiesV6_iff (N : ℕ) (V : RN N → ℝ) (q R Λ μ : ℝ) :
    SatisfiesV6 N V q R Λ μ ↔
      0 < Λ ∧ 0 < μ ∧ 0 < R ∧
        ∀ x, R ≤ ‖x‖ → Λ ≤ Real.exp (μ * (‖x‖ / R) ^ (((N : ℝ) - 2) * q)) * V x := by rfl

/-- `(V_6)` with parameter `μ` implies `(V_4)` with scaled parameter `μ / R ^ ((N - 2) * q)`. -/
theorem SatisfiesV6.satisfiesV4 {N : ℕ} {V : RN N → ℝ} {q R Λ μ : ℝ}
    (hV6 : SatisfiesV6 N V q R Λ μ) :
    SatisfiesV4 N V q R Λ (μ / R ^ (((N : ℝ) - 2) * q)) := by
  rcases hV6 with ⟨hΛ, hμ, hR, hbd⟩
  refine ⟨hΛ, div_pos hμ (Real.rpow_pos_of_pos hR _), hR, fun x hx ↦ ?_⟩
  have hmul : μ / R ^ (((N : ℝ) - 2) * q) * ‖x‖ ^ (((N : ℝ) - 2) * q) =
      μ * (‖x‖ / R) ^ (((N : ℝ) - 2) * q) := by
    rw [Real.div_rpow (norm_nonneg x) hR.le]; ring
  rw [hmul]
  exact hbd x hx

/-- `(V_6)` implies `V x > 0` for `R ≤ ‖x‖`. -/
theorem SatisfiesV6.pot_pos_of_le_norm {N : ℕ} {V : RN N → ℝ} {q R Λ μ : ℝ}
    (hV6 : SatisfiesV6 N V q R Λ μ) {x : RN N} (hx : R ≤ ‖x‖) : 0 < V x :=
  hV6.satisfiesV4.pot_pos_of_le_norm hx

/-- `(V_6)` implies `negPotSet V ⊆ Metric.ball 0 R`. -/
theorem SatisfiesV6.negPotSet_subset_ball {N : ℕ} {V : RN N → ℝ} {q R Λ μ : ℝ}
    (hV6 : SatisfiesV6 N V q R Λ μ) : negPotSet V ⊆ Metric.ball 0 R :=
  hV6.satisfiesV4.negPotSet_subset_ball

/-! ### 3. Nonlinearity hypotheses `(f_1)`, `(\widehat{f_1})`, `(f_2)`--`(f_4)`, `(g_1)`, `(g_2)` -/

/-- Hypothesis `(f_1)`: `f` is continuous, `q > 2`, and `|s f(x, s)| ≤ C |s|^q` uniformly near
`s = 0`. -/
@[expose] def SatisfiesF1 (N : ℕ) (f : RN N → ℝ → ℝ) (q : ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧ 2 < q ∧
    ∃ C > 0, ∃ δ > 0, ∀ x s, |s| ≤ δ → |s * f x s| ≤ C * |s| ^ q

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesF1`. -/
theorem satisfiesF1_def (N : ℕ) (f : RN N → ℝ → ℝ) (q : ℝ) :
    SatisfiesF1 N f q =
      (Continuous (Function.uncurry f) ∧ 2 < q ∧
        ∃ C > 0, ∃ δ > 0, ∀ x s, |s| ≤ δ → |s * f x s| ≤ C * |s| ^ q) := by rfl

@[simp, grind =]
theorem satisfiesF1_iff (N : ℕ) (f : RN N → ℝ → ℝ) (q : ℝ) :
    SatisfiesF1 N f q ↔
      Continuous (Function.uncurry f) ∧ 2 < q ∧
        ∃ C > 0, ∃ δ > 0, ∀ x s, |s| ≤ δ → |s * f x s| ≤ C * |s| ^ q := by rfl

/-- `(f_1)` implies joint continuity of `f`. -/
theorem SatisfiesF1.continuous {N : ℕ} {f : RN N → ℝ → ℝ} {q : ℝ}
    (hf1 : SatisfiesF1 N f q) : Continuous (Function.uncurry f) :=
  hf1.1

/-- `(f_1)` implies continuity of `s ↦ f x s` for each `x`. -/
theorem SatisfiesF1.continuous_snd {N : ℕ} {f : RN N → ℝ → ℝ} {q : ℝ}
    (hf1 : SatisfiesF1 N f q) (x : RN N) : Continuous (f x) :=
  hf1.1.comp (continuous_const.prodMk continuous_id)

/-- `(f_1)` forces `f x 0 = 0` for every `x`. -/
theorem SatisfiesF1.map_zero {N : ℕ} {f : RN N → ℝ → ℝ} {q : ℝ}
    (hf1 : SatisfiesF1 N f q) (x : RN N) : f x 0 = 0 := by
  rcases hf1 with ⟨hcont, hq, C, _, δ, hδ, hbd⟩
  have hfcont : Continuous (fun s ↦ |f x s|) :=
    continuous_abs.comp (hcont.comp (continuous_const.prodMk continuous_id))
  have hle_ev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |f x s| ≤ C * |s| ^ (q - 1) := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs hsne
    have hs_abs : |s| ≤ δ := (mem_ball_zero_iff.mp hs).le
    have hs_pos : 0 < |s| := abs_pos.mpr hsne
    have hmul : |s| * |f x s| ≤ |s| * (C * |s| ^ (q - 1)) := by
      calc
        |s| * |f x s| = |s * f x s| := (abs_mul s (f x s)).symm
        _ ≤ C * |s| ^ q := hbd x s hs_abs
        _ = C * (|s| ^ (q - 1) * |s|) := by
          congr 1; rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
        _ = |s| * (C * |s| ^ (q - 1)) := by ring
    exact le_of_mul_le_mul_left hmul hs_pos
  have htend_lhs : Tendsto (fun s ↦ |f x s|) (𝓝[≠] (0 : ℝ)) (𝓝 |f x 0|) :=
    hfcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun s : ℝ ↦ C * |s| ^ (q - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hrpow : Tendsto (fun s : ℝ ↦ C * |s| ^ (q - 1)) (𝓝 0) (𝓝 (C * |0| ^ (q - 1))) :=
      (continuous_const.mul (continuous_abs.rpow_const
        fun _ ↦ Or.inr (by linarith : 0 ≤ q - 1))).continuousAt.tendsto
    rw [abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero] at hrpow
    exact hrpow.mono_left nhdsWithin_le_nhds
  have hle_zero : |f x 0| ≤ 0 := le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev
  exact abs_eq_zero.mp (le_antisymm hle_zero (abs_nonneg _))

/-- Pointwise near-zero bound `|f x s| ≤ C * |s| ^ (q - 1)` derived from `(f_1)` witnesses. -/
theorem SatisfiesF1.abs_le_of_mul_le {N : ℕ} {f : RN N → ℝ → ℝ} {q : ℝ}
    (hf1 : SatisfiesF1 N f q) {C δ : ℝ}
    (hbd : ∀ x s, |s| ≤ δ → |s * f x s| ≤ C * |s| ^ q) {x : RN N} {s : ℝ} (hs : |s| ≤ δ) :
    |f x s| ≤ C * |s| ^ (q - 1) := by
  have hq : 2 < q := hf1.2.1
  by_cases hs0 : s = 0
  · subst hs0
    rw [hf1.map_zero, abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero]
  · have hs_pos : 0 < |s| := abs_pos.mpr hs0
    have hmul : |s| * |f x s| ≤ |s| * (C * |s| ^ (q - 1)) := by
      calc
        |s| * |f x s| = |s * f x s| := (abs_mul s (f x s)).symm
        _ ≤ C * |s| ^ q := hbd x s hs
        _ = C * (|s| ^ (q - 1) * |s|) := by
          congr 1; rw [← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
        _ = |s| * (C * |s| ^ (q - 1)) := by ring
    exact le_of_mul_le_mul_left hmul hs_pos

/-- `(f_1)` yields `C, δ > 0` such that `|f x s| ≤ C |s|^{q-1}` for all `|s| ≤ δ`. -/
theorem SatisfiesF1.abs_le_near_zero {N : ℕ} {f : RN N → ℝ → ℝ} {q : ℝ}
    (hf1 : SatisfiesF1 N f q) :
    ∃ C > 0, ∃ δ > 0, ∀ x s, |s| ≤ δ → |f x s| ≤ C * |s| ^ (q - 1) := by
  obtain ⟨C, hC, δ, hδ, hbd⟩ := hf1.2.2
  exact ⟨C, hC, δ, hδ, fun x s hs ↦ hf1.abs_le_of_mul_le hbd hs⟩

/-- Hypothesis `(\widehat{f_1})`: `f` is continuous, `q, a > 0`, and
`|f(x, s)| exp(a / |s|^q) ≤ C` uniformly for `0 < |s| ≤ δ`. -/
@[expose] def SatisfiesF1Hat (N : ℕ) (f : RN N → ℝ → ℝ) (q a : ℝ) : Prop :=
  Continuous (Function.uncurry f) ∧ 0 < q ∧ 0 < a ∧
    ∃ C > 0, ∃ δ > 0, ∀ x s, s ≠ 0 → |s| ≤ δ → |f x s| * Real.exp (a / |s| ^ q) ≤ C

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesF1Hat`. -/
theorem satisfiesF1Hat_def (N : ℕ) (f : RN N → ℝ → ℝ) (q a : ℝ) :
    SatisfiesF1Hat N f q a =
      (Continuous (Function.uncurry f) ∧ 0 < q ∧ 0 < a ∧
        ∃ C > 0, ∃ δ > 0,
          ∀ x s, s ≠ 0 → |s| ≤ δ → |f x s| * Real.exp (a / |s| ^ q) ≤ C) := by rfl

@[simp, grind =]
theorem satisfiesF1Hat_iff (N : ℕ) (f : RN N → ℝ → ℝ) (q a : ℝ) :
    SatisfiesF1Hat N f q a ↔
      Continuous (Function.uncurry f) ∧ 0 < q ∧ 0 < a ∧
        ∃ C > 0, ∃ δ > 0,
          ∀ x s, s ≠ 0 → |s| ≤ δ → |f x s| * Real.exp (a / |s| ^ q) ≤ C := by rfl

/-- `(\widehat{f_1})` implies continuity of `f`. -/
theorem SatisfiesF1Hat.continuous {N : ℕ} {f : RN N → ℝ → ℝ} {q a : ℝ}
    (hf1h : SatisfiesF1Hat N f q a) : Continuous (Function.uncurry f) :=
  hf1h.1

/-- Hypothesis `(f_2)`: subcritical growth at infinity, `|f(x, s)| ≤ a₁ |s|^{p-1} + a₂` with
`a₁, a₂ > 0` and `2 < p < 2^*`. -/
@[expose] def SatisfiesF2 (N : ℕ) (f : RN N → ℝ → ℝ) (a₁ a₂ p : ℝ) : Prop :=
  0 < a₁ ∧ 0 < a₂ ∧ 2 < p ∧ p < TauCeti.sobolevConjugate N 2 ∧
    ∀ x s, |f x s| ≤ a₁ * |s| ^ (p - 1) + a₂

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesF2`. -/
theorem satisfiesF2_def (N : ℕ) (f : RN N → ℝ → ℝ) (a₁ a₂ p : ℝ) :
    SatisfiesF2 N f a₁ a₂ p =
      (0 < a₁ ∧ 0 < a₂ ∧ 2 < p ∧ p < TauCeti.sobolevConjugate N 2 ∧
        ∀ x s, |f x s| ≤ a₁ * |s| ^ (p - 1) + a₂) := by rfl

@[simp, grind =]
theorem satisfiesF2_iff (N : ℕ) (f : RN N → ℝ → ℝ) (a₁ a₂ p : ℝ) :
    SatisfiesF2 N f a₁ a₂ p ↔
      0 < a₁ ∧ 0 < a₂ ∧ 2 < p ∧ p < TauCeti.sobolevConjugate N 2 ∧
        ∀ x s, |f x s| ≤ a₁ * |s| ^ (p - 1) + a₂ := by rfl

/-- Hypothesis `(f_3)` (Ambrosetti--Rabinowitz): `θ > 2`, `S₀ ≥ 0`, and
`s f(x, s) ≥ θ F(x, s) > 0` for all `|s| ≥ S₀` (`s ≠ 0`). -/
@[expose] def SatisfiesF3 (N : ℕ) (f : RN N → ℝ → ℝ) (θ S₀ : ℝ) : Prop :=
  2 < θ ∧ 0 ≤ S₀ ∧
    ∀ x s, S₀ ≤ |s| → s ≠ 0 → 0 < primitive f x s ∧ θ * primitive f x s ≤ s * f x s

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesF3`. -/
theorem satisfiesF3_def (N : ℕ) (f : RN N → ℝ → ℝ) (θ S₀ : ℝ) :
    SatisfiesF3 N f θ S₀ =
      (2 < θ ∧ 0 ≤ S₀ ∧
        ∀ x s, S₀ ≤ |s| → s ≠ 0 →
          0 < primitive f x s ∧ θ * primitive f x s ≤ s * f x s) := by rfl

@[simp, grind =]
theorem satisfiesF3_iff (N : ℕ) (f : RN N → ℝ → ℝ) (θ S₀ : ℝ) :
    SatisfiesF3 N f θ S₀ ↔
      2 < θ ∧ 0 ≤ S₀ ∧
        ∀ x s, S₀ ≤ |s| → s ≠ 0 → 0 < primitive f x s ∧ θ * primitive f x s ≤ s * f x s := by
  rfl

/-- Hypothesis `(f_4)`: `f(x, -s) = -f(x, s)` for every `(x, s)`. -/
@[expose] def SatisfiesF4 (N : ℕ) (f : RN N → ℝ → ℝ) : Prop :=
  ∀ x s, f x (-s) = -f x s

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesF4`. -/
theorem satisfiesF4_def (N : ℕ) (f : RN N → ℝ → ℝ) :
    SatisfiesF4 N f = (∀ x s, f x (-s) = -f x s) := by rfl

@[simp, grind =]
theorem satisfiesF4_iff (N : ℕ) (f : RN N → ℝ → ℝ) :
    SatisfiesF4 N f ↔ ∀ x s, f x (-s) = -f x s := by rfl

/-- Oddness `(f_4)` forces `f x 0 = 0`. -/
theorem SatisfiesF4.map_zero {N : ℕ} {f : RN N → ℝ → ℝ} (hf4 : SatisfiesF4 N f) (x : RN N) :
    f x 0 = 0 := by
  have h := hf4 x 0
  rw [neg_zero] at h
  linarith

/-- Oddness `(f_4)` makes `s ↦ primitive f x s` even in `s`. -/
theorem SatisfiesF4.primitive_even {N : ℕ} {f : RN N → ℝ → ℝ} (hf4 : SatisfiesF4 N f)
    (x : RN N) (s : ℝ) : primitive f x (-s) = primitive f x s := by
  rw [primitive_def, primitive_def]
  have hc := intervalIntegral.integral_comp_neg (a := 0) (b := s) (f x)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at hc
  have hneg : ∫ t in (0 : ℝ)..s, f x (-t) = -∫ t in (0 : ℝ)..s, f x t := by
    simp_rw [hf4 x, intervalIntegral.integral_neg]
  linarith

/-- Carathéodory regularity: measurable in `x` for each `s` and continuous in `s` for each `x`. -/
@[expose] def IsCaratheodory (N : ℕ) (g : RN N → ℝ → ℝ) : Prop :=
  (∀ s, Measurable (fun x ↦ g x s)) ∧ (∀ x, Continuous (g x))

/-- Unfolding lemma for `Papers.arxiv_2212_13300.IsCaratheodory`. -/
theorem isCaratheodory_def (N : ℕ) (g : RN N → ℝ → ℝ) :
    IsCaratheodory N g = ((∀ s, Measurable (fun x ↦ g x s)) ∧ (∀ x, Continuous (g x))) := by rfl

@[simp, grind =]
theorem isCaratheodory_iff (N : ℕ) (g : RN N → ℝ → ℝ) :
    IsCaratheodory N g ↔ (∀ s, Measurable (fun x ↦ g x s)) ∧ (∀ x, Continuous (g x)) := by rfl

/-- Hypothesis `(g_1)` for the auxiliary problem: `R > 0`, `k > 1`, and
`|g(x, s)| ≤ (1/k) V(x) |s|` for all `s` and a.e. `‖x‖ ≥ R`. -/
@[expose] def SatisfiesG1 (N : ℕ) (V : RN N → ℝ) (g : RN N → ℝ → ℝ) (R k : ℝ) : Prop :=
  0 < R ∧ 1 < k ∧ ∀ᵐ x : RN N, R ≤ ‖x‖ → ∀ s : ℝ, |g x s| ≤ (1 / k) * V x * |s|

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesG1`. -/
theorem satisfiesG1_def (N : ℕ) (V : RN N → ℝ) (g : RN N → ℝ → ℝ) (R k : ℝ) :
    SatisfiesG1 N V g R k =
      (0 < R ∧ 1 < k ∧ ∀ᵐ x : RN N, R ≤ ‖x‖ → ∀ s : ℝ, |g x s| ≤ (1 / k) * V x * |s|) := by rfl

@[simp, grind =]
theorem satisfiesG1_iff (N : ℕ) (V : RN N → ℝ) (g : RN N → ℝ → ℝ) (R k : ℝ) :
    SatisfiesG1 N V g R k ↔
      0 < R ∧ 1 < k ∧ ∀ᵐ x : RN N, R ≤ ‖x‖ → ∀ s : ℝ, |g x s| ≤ (1 / k) * V x * |s| := by rfl

/-- Hypothesis `(g_2)` for the auxiliary problem: `a₁ > 0`, `a₂ ≥ 0`, `2 < p < 2^*`, and
`|g(x, s)| ≤ a₁ |s|^{p-1} + a₂` for all `s` and a.e. `x`. -/
@[expose] def SatisfiesG2 (N : ℕ) (g : RN N → ℝ → ℝ) (a₁ a₂ p : ℝ) : Prop :=
  0 < a₁ ∧ 0 ≤ a₂ ∧ 2 < p ∧ p < TauCeti.sobolevConjugate N 2 ∧
    ∀ᵐ x : RN N, ∀ s : ℝ, |g x s| ≤ a₁ * |s| ^ (p - 1) + a₂

/-- Unfolding lemma for `Papers.arxiv_2212_13300.SatisfiesG2`. -/
theorem satisfiesG2_def (N : ℕ) (g : RN N → ℝ → ℝ) (a₁ a₂ p : ℝ) :
    SatisfiesG2 N g a₁ a₂ p =
      (0 < a₁ ∧ 0 ≤ a₂ ∧ 2 < p ∧ p < TauCeti.sobolevConjugate N 2 ∧
        ∀ᵐ x : RN N, ∀ s : ℝ, |g x s| ≤ a₁ * |s| ^ (p - 1) + a₂) := by rfl

@[simp, grind =]
theorem satisfiesG2_iff (N : ℕ) (g : RN N → ℝ → ℝ) (a₁ a₂ p : ℝ) :
    SatisfiesG2 N g a₁ a₂ p ↔
      0 < a₁ ∧ 0 ≤ a₂ ∧ 2 < p ∧ p < TauCeti.sobolevConjugate N 2 ∧
        ∀ᵐ x : RN N, ∀ s : ℝ, |g x s| ≤ a₁ * |s| ^ (p - 1) + a₂ := by rfl

end Papers.arxiv_2212_13300

end
