module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Davis Issac, Nikhil
   Kumar, Nadym Mallek, Ziena Zeif, "Approximate Max-Flow Min-Multicut Theorem for Graphs of
   Bounded Treewidth", arXiv:2211.06267, https://arxiv.org/abs/2211.06267. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06267.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Region Growing Lemma and Small-Diameter Decomposition Around a Small Net

This module formalizes Section 4 (`sec:region`, `main.tex:273-309`) and Section 5
(`Section:Phase_3`, `main.tex:310-355`) of *Approximate Max-Flow Min-Multicut Theorem for Graphs of
Bounded Treewidth* (`arXiv:2211.06267`):

* `region_growing_expectation` (Lemma 3, `main.tex:299-301`): piecewise-linear volume analysis and
  fundamental theorem of calculus proving
  `(1 / (b - a)) * ∫ t in a..b, C(S, t) / Vol(S, t) ≤ (1 / (b - a)) * log (Vol(S, b) / Vol(S, a))`.
* `exists_region_growing_radius` (Equation (2), `equation::estimateCost`, `main.tex:304-307`):
  existence of `t₀ ∈ [a, b)` achieving the logarithmic cut-to-volume bound.
* `lemma_sdd_width_0_literal_false`: public counterexample on a 6-vertex path (`r = 2`, `F = 3/2`)
  disproving the literal `(1/8) * ln(r + 1) * F` constant printed in `main.tex:335`.
* `exists_sdd_of_near_set` (repaired Lemma 4, `lemma:sdd_width_0`, matching the paper's proof at
  `main.tex:353` and `main.tex:1069`): every graph covered within distance `1/4` by `|S| ≤ r`
  centers admits a small-diameter decomposition of cost at most `8 * ln(r + 1) * F`.
-/

public section

namespace Papers.arxiv_2211_06267

open SimpleGraph MeasureTheory

section EdgeMonotonicity

variable {V : Type*}

/-- Monotonicity of a single edge's contribution to `Vol'_G(S, t)` in the radius `t`. -/
theorem edgeVolContrib_mono {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {u v : V} (hadj : G.Adj u v) :
    edgeVolContrib G c l S t₁ s(u, v) ≤ edgeVolContrib G c l S t₂ s(u, v) := by
  rw [edgeVolContrib_mk, edgeVolContrib_mk]
  set du := setDist G l S u
  set dv := setDist G l S v
  have hc0 : 0 ≤ c s(u, v) := hc.apply hadj
  have hl0 : 0 ≤ l s(u, v) := hl.apply hadj
  have ht_coe : (t₁ : WithTop ℝ) ≤ (t₂ : WithTop ℝ) := WithTop.coe_le_coe.mpr ht
  have hmax_le : max du dv ≤ min du dv + (l s(u, v) : WithTop ℝ) := by
    rcases le_total du dv with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; exact setDist_adj_le hl S hadj
    · rw [max_eq_left hle, min_eq_right hle, Sym2.eq_swap]; exact setDist_adj_le hl S hadj.symm
  by_cases h1 : max du dv ≤ (t₁ : WithTop ℝ)
  · simp only [h1, h1.trans ht_coe, ↓reduceIte, le_rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h3 : min du dv ≤ (t₁ : WithTop ℝ)
    · simp only [h3, h3.trans ht_coe, ↓reduceIte]
      by_cases h2 : max du dv ≤ (t₂ : WithTop ℝ)
      · simp only [h2, ↓reduceIte]
        have hmin_ne : min du dv ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h3
        obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
        have hlt : (t₁ : WithTop ℝ) < max du dv := lt_of_not_ge h1
        have hlt_add : t₁ < a + l s(u, v) := by
          have h' : (t₁ : WithTop ℝ) < ((a + l s(u, v) : ℝ) : WithTop ℝ) := by
            rw [WithTop.coe_add, ha]; exact lt_of_lt_of_le hlt hmax_le
          exact WithTop.coe_lt_coe.mp h'
        rw [← ha, WithTop.untopD_coe]
        exact mul_le_mul_of_nonneg_left (by linarith) hc0
      · simp only [h2, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) hc0
    · simp only [h3, ↓reduceIte]
      by_cases h2 : max du dv ≤ (t₂ : WithTop ℝ)
      · simp only [h2, ↓reduceIte]; exact mul_nonneg hc0 hl0
      · simp only [h2, ↓reduceIte]
        by_cases h5 : min du dv ≤ (t₂ : WithTop ℝ)
        · simp only [h5, ↓reduceIte]
          have hmin_ne : min du dv ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top h5
          obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
          have hat : a ≤ t₂ := WithTop.coe_le_coe.mp (ha.symm ▸ h5)
          rw [← ha, WithTop.untopD_coe]
          exact mul_nonneg hc0 (sub_nonneg.mpr hat)
        · simp only [h5, ↓reduceIte, le_rfl]

end EdgeMonotonicity

section PiecewiseVolume

variable {V : Type*} [Fintype V]

/-- `ballVolPrime` is monotonically nondecreasing in radius `t`. -/
theorem ballVolPrime_mono {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ballVolPrime G c l S t₁ ≤ ballVolPrime G c l S t₂ := by
  rw [ballVolPrime_eq_sum, ballVolPrime_eq_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
    exact edgeVolContrib_mono hc hl S ht he

/-- `ballVol` is monotonically nondecreasing in radius `t`. -/
theorem ballVol_mono {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (V₀ : ℝ)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    ballVol G c l S V₀ t₁ ≤ ballVol G c l S V₀ t₂ := by
  rw [ballVol_eq_add, ballVol_eq_add]
  linarith [ballVolPrime_mono hc hl S ht]

/-- `ballCutCap` is nonnegative whenever edge capacities are nonnegative. -/
theorem ballCutCap_nonneg {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (S : Finset V) (t : ℝ) :
    0 ≤ ballCutCap G c l S t := by
  rw [ballCutCap_eq]
  refine cutCap_nonneg fun e he ↦ ?_
  have he' := edgeCut_subset_edgesFinset G (ball G l S t) he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he'
    exact hc.apply he'

/-- Predicate asserting that no vertex distance `setDist G l S v` lies strictly inside `(α, β)`. -/
private def NoDistInOpen (G : SimpleGraph V) (l : Sym2 V → ℝ) (S : Finset V) (α β : ℝ) : Prop :=
  ∀ v : V, ¬ ((α : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (β : WithTop ℝ))

/-- On a breakpoint-free interval `[α, β)`, `ball G l S t` is constant and equals `ball G l S α`. -/
private theorem ball_eq_of_noDistInOpen {G : SimpleGraph V} {l : Sym2 V → ℝ} {S : Finset V}
    {α β t : ℝ} (hno : NoDistInOpen G l S α β) (ht1 : α ≤ t) (ht2 : t < β) :
    ball G l S t = ball G l S α := by
  ext v
  simp only [mem_ball_iff]
  constructor
  · intro hv
    by_contra hlt
    push Not at hlt
    exact hno v ⟨hlt, lt_of_le_of_lt hv (WithTop.coe_lt_coe.mpr ht2)⟩
  · intro hv
    exact hv.trans (WithTop.coe_le_coe.mpr ht1)

/-- On a breakpoint-free interval `[α, β)`, `ballCutCap` is constant. -/
private theorem ballCutCap_eq_of_noDistInOpen {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    {S : Finset V} {α β t : ℝ} (hno : NoDistInOpen G l S α β) (ht1 : α ≤ t) (ht2 : t < β) :
    ballCutCap G c l S t = ballCutCap G c l S α := by
  rw [ballCutCap_eq, ballCutCap_eq, ball_eq_of_noDistInOpen hno ht1 ht2]

/-- Single-edge affine formula on a breakpoint-free interval `[α, β)` and upward jump at `β`. -/
private theorem edgeVolContrib_affine_of_noDistInOpen {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) {S : Finset V}
    {α β : ℝ} (hαβ : α ≤ β) (hno : NoDistInOpen G l S α β) {u v : V} (hadj : G.Adj u v)
    [Decidable (s(u, v) ∈ edgeCut G (ball G l S α))] :
    let ind : ℝ := if s(u, v) ∈ edgeCut G (ball G l S α) then c s(u, v) else 0
    (∀ t, α ≤ t → t < β →
      edgeVolContrib G c l S t s(u, v) = edgeVolContrib G c l S α s(u, v) + ind * (t - α)) ∧
    edgeVolContrib G c l S α s(u, v) + ind * (β - α) ≤ edgeVolContrib G c l S β s(u, v) := by
  intro ind
  set du := setDist G l S u
  set dv := setDist G l S v
  have hno_min : ¬ ((α : WithTop ℝ) < min du dv ∧ min du dv < (β : WithTop ℝ)) := by
    rcases le_total du dv with hle | hle
    · rw [min_eq_left hle]; exact hno u
    · rw [min_eq_right hle]; exact hno v
  have hno_max : ¬ ((α : WithTop ℝ) < max du dv ∧ max du dv < (β : WithTop ℝ)) := by
    rcases le_total du dv with hle | hle
    · rw [max_eq_right hle]; exact hno v
    · rw [max_eq_left hle]; exact hno u
  have hcut_iff : s(u, v) ∈ edgeCut G (ball G l S α) ↔
      min du dv ≤ (α : WithTop ℝ) ∧ ¬ max du dv ≤ (α : WithTop ℝ) := by
    rw [mem_edgeCut_iff]
    simp only [hadj, true_and, mem_ball_iff, min_le_iff, max_le_iff]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
      · exact ⟨Or.inl hu, fun h ↦ hv h.2⟩
      · exact ⟨Or.inr hv, fun h ↦ hu h.1⟩
    · rintro ⟨hu | hv, hnot⟩
      · left; exact ⟨hu, fun hv ↦ hnot ⟨hu, hv⟩⟩
      · right; exact ⟨hv, fun hu ↦ hnot ⟨hu, hv⟩⟩
  have hmax_le_add : max du dv ≤ min du dv + (l s(u, v) : WithTop ℝ) := by
    rcases le_total du dv with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; exact setDist_adj_le hl S hadj
    · rw [max_eq_left hle, min_eq_right hle, Sym2.eq_swap]; exact setDist_adj_le hl S hadj.symm
  by_cases hmax : max du dv ≤ (α : WithTop ℝ)
  · have hncut : s(u, v) ∉ edgeCut G (ball G l S α) := fun h ↦ (hcut_iff.mp h).2 hmax
    have hind : ind = 0 := by simp only [ind, hncut, ↓reduceIte]
    rw [hind]
    dsimp only [du, dv] at hmax
    constructor
    · intro t ht1 _
      have hmax_t : max (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) :=
        hmax.trans (WithTop.coe_le_coe.mpr ht1)
      rw [edgeVolContrib_mk, edgeVolContrib_mk]
      simp only [hmax_t, hmax, ↓reduceIte]
      ring
    · have hmax_β : max (setDist G l S u) (setDist G l S v) ≤ (β : WithTop ℝ) :=
        hmax.trans (WithTop.coe_le_coe.mpr hαβ)
      rw [edgeVolContrib_mk, edgeVolContrib_mk]
      simp only [hmax, hmax_β, ↓reduceIte]
      linarith
  · by_cases hmin : min du dv ≤ (α : WithTop ℝ)
    · have hcut : s(u, v) ∈ edgeCut G (ball G l S α) := hcut_iff.mpr ⟨hmin, hmax⟩
      have hind : ind = c s(u, v) := by simp only [ind, hcut, ↓reduceIte]
      rw [hind]
      have hβ_le_max : (β : WithTop ℝ) ≤ max du dv := by
        by_contra hlt
        push Not at hlt
        exact hno_max ⟨lt_of_not_ge hmax, hlt⟩
      have hmin_ne : min du dv ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hmin
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
      dsimp only [du, dv] at hmax hmin ha hβ_le_max hmax_le_add
      constructor
      · intro t ht1 ht2
        have hnot_t : ¬ max (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) :=
          not_le_of_gt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht2) hβ_le_max)
        have hmin_t : min (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) :=
          hmin.trans (WithTop.coe_le_coe.mpr ht1)
        rw [edgeVolContrib_mk, edgeVolContrib_mk]
        simp only [hnot_t, hmin_t, hmax, hmin, ↓reduceIte]
        rw [← ha, WithTop.untopD_coe]
        ring
      · rw [edgeVolContrib_mk, edgeVolContrib_mk]
        simp only [hmax, hmin, ↓reduceIte]
        have hmin_β : min (setDist G l S u) (setDist G l S v) ≤ (β : WithTop ℝ) :=
          hmin.trans (WithTop.coe_le_coe.mpr hαβ)
        by_cases hmax_β : max (setDist G l S u) (setDist G l S v) ≤ (β : WithTop ℝ)
        · simp only [hmax_β, ↓reduceIte]
          rw [← ha, WithTop.untopD_coe]
          have hβ_le_add : β ≤ a + l s(u, v) := by
            have h1 : (β : WithTop ℝ) ≤ ((a + l s(u, v) : ℝ) : WithTop ℝ) := by
              rw [WithTop.coe_add, ha]; exact hβ_le_max.trans hmax_le_add
            exact WithTop.coe_le_coe.mp h1
          have hlin : c s(u, v) * (α - a) + c s(u, v) * (β - α) = c s(u, v) * (β - a) := by ring
          rw [hlin]
          exact mul_le_mul_of_nonneg_left (by linarith) (hc.apply hadj)
        · simp only [hmax_β, hmin_β, ↓reduceIte]
          rw [← ha, WithTop.untopD_coe]
          linarith
    · have hncut : s(u, v) ∉ edgeCut G (ball G l S α) := fun h ↦ hmin (hcut_iff.mp h).1
      have hind : ind = 0 := by simp only [ind, hncut, ↓reduceIte]
      rw [hind]
      have hβ_le_min : (β : WithTop ℝ) ≤ min du dv := by
        by_contra hlt
        push Not at hlt
        exact hno_min ⟨lt_of_not_ge hmin, hlt⟩
      dsimp only [du, dv] at hmax hmin hβ_le_min
      constructor
      · intro t _ ht2
        have hmin_t : ¬ min (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) :=
          not_le_of_gt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht2) hβ_le_min)
        have hmax_t : ¬ max (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) :=
          not_le_of_gt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht2) (hβ_le_min.trans min_le_max))
        rw [edgeVolContrib_mk, edgeVolContrib_mk]
        simp only [hmax_t, hmin_t, hmax, hmin, ↓reduceIte]
        ring
      · rw [edgeVolContrib_mk]
        simp only [hmax, hmin, ↓reduceIte, zero_mul, add_zero]
        exact (edgeVolContrib_nonneg_and_le hc hl S β hadj).1

/-- Affine formula for `ballVol` on a breakpoint-free interval `[α, β)` and upward jump at `β`. -/
private theorem ballVol_affine_of_noDistInOpen {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (V₀ : ℝ)
    {α β : ℝ} (hαβ : α ≤ β) (hno : NoDistInOpen G l S α β) :
    (∀ t, α ≤ t → t < β →
      ballVol G c l S V₀ t = ballVol G c l S V₀ α + ballCutCap G c l S α * (t - α)) ∧
    ballVol G c l S V₀ α + ballCutCap G c l S α * (β - α) ≤ ballVol G c l S V₀ β := by
  classical
  have hsum_cut : ∑ e ∈ edgesFinset G, (if e ∈ edgeCut G (ball G l S α) then c e else 0) =
      ballCutCap G c l S α := by
    rw [ballCutCap_eq, cutCap_eq_sum, ← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨edgeCut_subset_edgesFinset G (ball G l S α) h, h⟩⟩
  constructor
  · intro t ht1 ht2
    rw [ballVol_eq_add, ballVol_eq_add, ballVolPrime_eq_sum, ballVolPrime_eq_sum]
    have hpt : ∀ e ∈ edgesFinset G,
        edgeVolContrib G c l S t e =
          edgeVolContrib G c l S α e +
            (if e ∈ edgeCut G (ball G l S α) then c e else 0) * (t - α) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
        exact (edgeVolContrib_affine_of_noDistInOpen hc hl hαβ hno he).1 t ht1 ht2
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_cut]
    ring
  · rw [ballVol_eq_add, ballVol_eq_add, ballVolPrime_eq_sum, ballVolPrime_eq_sum]
    have hpt : ∀ e ∈ edgesFinset G,
        edgeVolContrib G c l S α e +
            (if e ∈ edgeCut G (ball G l S α) then c e else 0) * (β - α) ≤
          edgeVolContrib G c l S β e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
        exact (edgeVolContrib_affine_of_noDistInOpen hc hl hαβ hno he).2
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_cut] at hsum
    linarith

/-- Single breakpoint-free interval integral bound and integrability. -/
private theorem region_growing_single_interval {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) {V₀ : ℝ}
    (hV₀ : 0 < V₀) {α β : ℝ} (hαβ : α ≤ β) (hno : NoDistInOpen G l S α β) :
    IntervalIntegrable (fun t ↦ ballCutCap G c l S t / ballVol G c l S V₀ t) volume α β ∧
      (∫ t in α..β, ballCutCap G c l S t / ballVol G c l S V₀ t) ≤
        Real.log (ballVol G c l S V₀ β) - Real.log (ballVol G c l S V₀ α) := by
  set A := ballVol G c l S V₀ α
  set C := ballCutCap G c l S α
  have hA : 0 < A := ballVol_pos hc hl S hV₀ α
  have hC : 0 ≤ C := ballCutCap_nonneg hc S α
  let g : ℝ → ℝ := fun t ↦ C / (A + C * (t - α))
  let F : ℝ → ℝ := fun t ↦ Real.log (A + C * (t - α))
  have hpos : ∀ t ∈ Set.Icc α β, 0 < A + C * (t - α) := by
    intro t ht
    have : 0 ≤ C * (t - α) := mul_nonneg hC (sub_nonneg.mpr ht.1)
    linarith
  have hg_cont : ContinuousOn g (Set.uIcc α β) := by
    rw [Set.uIcc_of_le hαβ]
    refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦ (hpos t ht).ne'
    exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_int : IntervalIntegrable g volume α β := hg_cont.intervalIntegrable
  have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc α β →
      ballCutCap G c l S t / ballVol G c l S V₀ t = g t := by
    have hne : ∀ᵐ t ∂volume, t ≠ β := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t ht_ne ht_mem
    rw [Set.uIoc_of_le hαβ] at ht_mem
    have ht1 : α ≤ t := ht_mem.1.le
    have ht2 : t < β := lt_of_le_of_ne ht_mem.2 ht_ne
    rw [ballCutCap_eq_of_noDistInOpen hno ht1 ht2,
      (ballVol_affine_of_noDistInOpen hc hl S V₀ hαβ hno).1 t ht1 ht2]
  have hf_int : IntervalIntegrable (fun t ↦ ballCutCap G c l S t / ballVol G c l S V₀ t)
      volume α β :=
    hg_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (h_ae.mono fun t ht hmem ↦ (ht hmem).symm))
  refine ⟨hf_int, ?_⟩
  rw [intervalIntegral.integral_congr_ae h_ae]
  have hderiv : ∀ t ∈ Set.uIcc α β, HasDerivAt F (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le hαβ] at ht
    have hlin : HasDerivAt (fun x ↦ A + C * (x - α)) C t := by
      have h1 : HasDerivAt (fun x ↦ x - α) 1 t := (hasDerivAt_id t).sub_const α
      simpa using (h1.const_mul C).const_add A
    exact hlin.log (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int]
  have hFα : F α = Real.log A := by simp [F]
  rw [hFα]
  have hjump : A + C * (β - α) ≤ ballVol G c l S V₀ β :=
    (ballVol_affine_of_noDistInOpen hc hl S V₀ hαβ hno).2
  have hlog_le : Real.log (A + C * (β - α)) ≤ Real.log (ballVol G c l S V₀ β) :=
    Real.log_le_log (hpos β ⟨hαβ, le_rfl⟩) hjump
  linarith

/-- Induction over breakpoints giving integrability and the integral bound on `[a, b]`. -/
private theorem region_growing_integral_aux {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) {V₀ : ℝ}
    (hV₀ : 0 < V₀) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (by classical
        exact (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card) ≤ n →
      IntervalIntegrable (fun t ↦ ballCutCap G c l S t / ballVol G c l S V₀ t) volume a b ∧
        (∫ t in a..b, ballCutCap G c l S t / ballVol G c l S V₀ t) ≤
          Real.log (ballVol G c l S V₀ b) - Real.log (ballVol G c l S V₀ a) := by
  intro n
  induction n with
  | zero =>
    intro a b hab hcard
    have hno : NoDistInOpen G l S a b := by
      classical
      intro v hv
      have hmem : v ∈ Finset.univ.filter (fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)) := by
        simp [hv]
      have hpos : 0 < (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    exact region_growing_single_interval hc hl S hV₀ hab hno
  | succ n ih =>
    intro a b hab hcard
    classical
    set P := Finset.univ.filter fun v ↦
      (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)
    by_cases hP : P.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hP
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
      have hne : setDist G l S v₀ ≠ ⊤ := ne_top_of_lt hv₀.2
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have ham : a < m := WithTop.coe_lt_coe.mp (hm.symm ▸ hv₀.1)
      have hmb : m < b := WithTop.coe_lt_coe.mp (hm.symm ▸ hv₀.2)
      have hcard1 : (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (m : WithTop ℝ)).card ≤ n := by
        have hss : (Finset.univ.filter fun v ↦
            (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (m : WithTop ℝ)) ⊂ P := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v₀, by simp [P, hv₀], ?_⟩
            simp [← hm]
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hv ⊢
            exact ⟨hv.1, hv.2.trans (WithTop.coe_lt_coe.mpr hmb)⟩
        have hlt := Finset.card_lt_card hss
        omega
      have hcard2 : (Finset.univ.filter fun v ↦
          (m : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card ≤ n := by
        have hss : (Finset.univ.filter fun v ↦
            (m : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)) ⊂ P := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v₀, by simp [P, hv₀], ?_⟩
            simp [← hm]
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hv ⊢
            exact ⟨(WithTop.coe_lt_coe.mpr ham).trans hv.1, hv.2⟩
        have hlt := Finset.card_lt_card hss
        omega
      obtain ⟨hint1, hle1⟩ := ih a m ham.le hcard1
      obtain ⟨hint2, hle2⟩ := ih m b hmb.le hcard2
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      have hno : NoDistInOpen G l S a b := by
        intro v hv
        have hmem : v ∈ P := by simp [P, hv]
        rw [hP] at hmem
        exact Finset.notMem_empty v hmem
      exact region_growing_single_interval hc hl S hV₀ hab hno

/-- **Lemma 3 (Region Growing Expectation Lemma, `main.tex:299-301`)**: for `a < b` and positive
initial volume `V₀ > 0`, the uniform average of `C(S, t) / Vol(S, t)` over `t ∈ (a, b)` is at
most `(1 / (b - a)) * ln (Vol(S, b) / Vol(S, a))`. -/
theorem region_growing_expectation {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) {V₀ a b : ℝ}
    (hV₀ : 0 < V₀) (hab : a < b) :
    (1 / (b - a)) * (∫ t in a..b, ballCutCap G c l S t / ballVol G c l S V₀ t) ≤
      (1 / (b - a)) * Real.log (ballVol G c l S V₀ b / ballVol G c l S V₀ a) := by
  have hpos_a : 0 < ballVol G c l S V₀ a := ballVol_pos hc hl S hV₀ a
  have hpos_b : 0 < ballVol G c l S V₀ b := ballVol_pos hc hl S hV₀ b
  have hbound := (region_growing_integral_aux hc hl S hV₀ (Fintype.card V) a b hab.le
    (by classical exact Finset.card_filter_le _ _)).2
  rw [Real.log_div hpos_b.ne' hpos_a.ne']
  have hinv : 0 ≤ 1 / (b - a) := by
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  exact mul_le_mul_of_nonneg_left hbound hinv

/-- Strict integral lower bound for the piecewise-continuous ratio `C(S, t) / Vol(S, t)` when it
exceeds a constant `M` everywhere on `[a, b)`. -/
private theorem region_growing_integral_gt_of_forall_gt {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) {V₀ M : ℝ}
    (hV₀ : 0 < V₀) :
    ∀ n : ℕ, ∀ a b : ℝ, a < b →
      (by classical
        exact (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card) ≤ n →
      (∀ t ∈ Set.Ico a b, M < ballCutCap G c l S t / ballVol G c l S V₀ t) →
      (b - a) * M < ∫ t in a..b, ballCutCap G c l S t / ballVol G c l S V₀ t := by
  intro n
  induction n with
  | zero =>
    intro a b hab hcard hgt
    have hno : NoDistInOpen G l S a b := by
      classical
      intro v hv
      have hmem : v ∈ Finset.univ.filter (fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)) := by
        simp [hv]
      have hpos : 0 < (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card :=
        Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    set A := ballVol G c l S V₀ a
    set C := ballCutCap G c l S a
    have hA : 0 < A := ballVol_pos hc hl S hV₀ a
    have hC : 0 ≤ C := ballCutCap_nonneg hc S a
    let g : ℝ → ℝ := fun t ↦ C / (A + C * (t - a))
    have hpos : ∀ t ∈ Set.Icc a b, 0 < A + C * (t - a) := fun t ht ↦ by
      have : 0 ≤ C * (t - a) := mul_nonneg hC (sub_nonneg.mpr ht.1)
      linarith
    have h_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        ballCutCap G c l S t / ballVol G c l S V₀ t = g t := by
      have hne : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht_ne ht_mem
      rw [Set.uIoc_of_le hab.le] at ht_mem
      have ht1 : a ≤ t := ht_mem.1.le
      have ht2 : t < b := lt_of_le_of_ne ht_mem.2 ht_ne
      rw [ballCutCap_eq_of_noDistInOpen hno ht1 ht2,
        (ballVol_affine_of_noDistInOpen hc hl S V₀ hab.le hno).1 t ht1 ht2]
    rw [intervalIntegral.integral_congr_ae h_ae]
    let m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp only [m]; linarith
    have hmb : m < b := by dsimp only [m]; linarith
    have hg_eq : ∀ t ∈ Set.Ico a b, g t = ballCutCap G c l S t / ballVol G c l S V₀ t := by
      intro t ht
      rw [ballCutCap_eq_of_noDistInOpen hno ht.1 ht.2,
        (ballVol_affine_of_noDistInOpen hc hl S V₀ hab.le hno).1 t ht.1 ht.2]
    have hg_gt_Ico : ∀ t ∈ Set.Ico a b, M < g t := fun t ht ↦ by
      rw [hg_eq t ht]; exact hgt t ht
    have hg_anti : ∀ ⦃x y⦄, a ≤ x → x ≤ y → g y ≤ g x := by
      intro x y hx hxy
      have hxpos : 0 < A + C * (x - a) := by
        have : 0 ≤ C * (x - a) := mul_nonneg hC (sub_nonneg.mpr hx)
        linarith
      have hle : A + C * (x - a) ≤ A + C * (y - a) := by
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right hxy a) hC
        linarith
      exact div_le_div_of_nonneg_left hC hxpos hle
    have hg_cont_am : ContinuousOn g (Set.uIcc a m) := by
      rw [Set.uIcc_of_le ham.le]
      refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦
        (hpos t ⟨ht.1, ht.2.trans hmb.le⟩).ne'
      exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hg_cont_mb : ContinuousOn g (Set.uIcc m b) := by
      rw [Set.uIcc_of_le hmb.le]
      refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦
        (hpos t ⟨ham.le.trans ht.1, ht.2⟩).ne'
      exact continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_cont_am.intervalIntegrable
      hg_cont_mb.intervalIntegrable]
    have h1 : (m - a) * g m ≤ ∫ t in a..m, g t := by
      have hconst : ∫ _ in a..m, g m = (m - a) * g m := by
        simp [intervalIntegral.integral_const]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on ham.le intervalIntegrable_const
        hg_cont_am.intervalIntegrable fun t ht ↦ hg_anti ht.1 ht.2
    -- Prove `M ≤ g b` directly by algebra on `g(t) = C / (A + C * (t - a))`:
    have hgb : M ≤ g b := by
      have hden_b : 0 < A + C * (b - a) := hpos b ⟨hab.le, le_rfl⟩
      rw [show g b = C / (A + C * (b - a)) from rfl, le_div_iff₀ hden_b]
      by_contra hlt
      push Not at hlt
      have hM_pos : 0 < M := by
        by_contra hM0
        push Not at hM0
        have : M * (A + C * (b - a)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM0 hden_b.le
        linarith
      set δ := min ((b - a) / 2) ((M * (A + C * (b - a)) - C) / (2 * (M * C + 1)))
      have hδ_pos : 0 < δ := by
        apply lt_min
        · linarith
        · apply div_pos
          · linarith
          · positivity
      have ht_ge : a ≤ b - δ := by
        have : δ ≤ (b - a) / 2 := min_le_left _ _
        linarith
      have ht_lt : b - δ < b := by linarith
      have hgt_t := hg_gt_Ico (b - δ) ⟨ht_ge, ht_lt⟩
      have hden_t : 0 < A + C * (b - δ - a) := hpos (b - δ) ⟨ht_ge, ht_lt.le⟩
      have hgt_mul : M * (A + C * (b - δ - a)) < C := by
        dsimp only [g] at hgt_t
        exact (lt_div_iff₀ hden_t).mp hgt_t
      have hδ_le : δ ≤ (M * (A + C * (b - a)) - C) / (2 * (M * C + 1)) := min_le_right _ _
      have hMC_pos : 0 < 2 * (M * C + 1) := by positivity
      have hδ_mul : δ * (2 * (M * C + 1)) ≤ M * (A + C * (b - a)) - C :=
        (le_div_iff₀ hMC_pos).mp hδ_le
      have hMC_le : M * C * δ ≤ δ * (2 * (M * C + 1)) := by nlinarith
      linarith
    have h2 : (b - m) * M ≤ ∫ t in m..b, g t := by
      have hconst : ∫ _ in m..b, M = (b - m) * M := by
        simp [intervalIntegral.integral_const]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on hmb.le intervalIntegrable_const
        hg_cont_mb.intervalIntegrable fun t ht ↦ by
          by_cases htb : t = b
          · subst htb; exact hgb
          · exact (hg_gt_Ico t ⟨ham.le.trans ht.1, lt_of_le_of_ne ht.2 htb⟩).le
    have hgm : M < g m := hg_gt_Ico m ⟨ham.le, hmb⟩
    have h1' : (m - a) * M < (m - a) * g m := mul_lt_mul_of_pos_left hgm (sub_pos.mpr ham)
    linarith
  | succ n ih =>
    intro a b hab hcard hgt
    classical
    set P := Finset.univ.filter fun v ↦
      (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)
    by_cases hP : P.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hP
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀
      have hne : setDist G l S v₀ ≠ ⊤ := ne_top_of_lt hv₀.2
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have ham : a < m := WithTop.coe_lt_coe.mp (hm.symm ▸ hv₀.1)
      have hmb : m < b := WithTop.coe_lt_coe.mp (hm.symm ▸ hv₀.2)
      have hcard1 : (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (m : WithTop ℝ)).card ≤ n := by
        have hss : (Finset.univ.filter fun v ↦
            (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (m : WithTop ℝ)) ⊂ P := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v₀, by simp [P, hv₀], ?_⟩; simp [← hm]
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hv ⊢
            exact ⟨hv.1, hv.2.trans (WithTop.coe_lt_coe.mpr hmb)⟩
        have := Finset.card_lt_card hss; omega
      have hcard2 : (Finset.univ.filter fun v ↦
          (m : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card ≤ n := by
        have hss : (Finset.univ.filter fun v ↦
            (m : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)) ⊂ P := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v₀, by simp [P, hv₀], ?_⟩; simp [← hm]
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hv ⊢
            exact ⟨(WithTop.coe_lt_coe.mpr ham).trans hv.1, hv.2⟩
        have := Finset.card_lt_card hss; omega
      have hint1 := (region_growing_integral_aux hc hl S hV₀ n a m ham.le hcard1).1
      have hint2 := (region_growing_integral_aux hc hl S hV₀ n m b hmb.le hcard2).1
      have h1 := ih a m ham hcard1 fun t ht ↦ hgt t ⟨ht.1, ht.2.trans hmb⟩
      have h2 := ih m b hmb hcard2 fun t ht ↦ hgt t ⟨ham.le.trans ht.1, ht.2⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      have hcard0 : (Finset.univ.filter fun v ↦
          (a : WithTop ℝ) < setDist G l S v ∧ setDist G l S v < (b : WithTop ℝ)).card ≤ 0 := by
        simp [P, hP]
      exact ih a b hab (Nat.le_trans hcard0 (Nat.zero_le n)) hgt

/-- **Equation (2) (Region Growing Lemma, `equation::estimateCost`, `main.tex:304-307`)**:
for any `a < b` and initial volume `V₀ > 0`, there exists `t₀ ∈ [a, b)` such that
`C(S, t₀) ≤ (1 / (b - a)) * ln (Vol(S, b) / Vol(S, a)) * Vol(S, t₀)`. -/
theorem exists_region_growing_radius {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) {V₀ a b : ℝ}
    (hV₀ : 0 < V₀) (hab : a < b) :
    ∃ t₀ ∈ Set.Ico a b,
      ballCutCap G c l S t₀ ≤
        (1 / (b - a)) * Real.log (ballVol G c l S V₀ b / ballVol G c l S V₀ a) *
          ballVol G c l S V₀ t₀ := by
  set M := (1 / (b - a)) * Real.log (ballVol G c l S V₀ b / ballVol G c l S V₀ a)
  by_contra hno
  push Not at hno
  have hgt : ∀ t ∈ Set.Ico a b, M < ballCutCap G c l S t / ballVol G c l S V₀ t := by
    intro t ht
    exact (lt_div_iff₀ (ballVol_pos hc hl S hV₀ t)).mpr (hno t ht)
  have hint_gt := region_growing_integral_gt_of_forall_gt hc hl S hV₀ (Fintype.card V) a b hab
    (by classical exact Finset.card_filter_le _ _) hgt
  have hexp := region_growing_expectation hc hl S hV₀ hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint_le : (∫ t in a..b, ballCutCap G c l S t / ballVol G c l S V₀ t) ≤ (b - a) * M := by
    have hmul := mul_le_mul_of_nonneg_left hexp hba.le
    have h1 : (b - a) * (1 / (b - a)) = 1 := by field_simp
    calc
      (∫ t in a..b, ballCutCap G c l S t / ballVol G c l S V₀ t)
        = (b - a) * ((1 / (b - a)) * ∫ t in a..b, ballCutCap G c l S t / ballVol G c l S V₀ t) := by
          rw [← mul_assoc, h1, one_mul]
      _ ≤ (b - a) * M := hmul
  linarith

/-- Zero-volume boundary guard: if `Vol'_G(S, b) = 0` and `a < b`, then every edge crossing
`B_G(S, a)` has capacity `0`, so `C_G(S, a) = 0`. -/
theorem ballCutCap_eq_zero_of_ballVolPrime_eq_zero {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V)
    {a b : ℝ} (hab : a < b) (hvol : ballVolPrime G c l S b = 0) :
    ballCutCap G c l S a = 0 := by
  rw [ballCutCap_eq, cutCap_eq_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have he_mem : e ∈ edgesFinset G := edgeCut_subset_edgesFinset G (ball G l S a) he
  have hcontrib0 : edgeVolContrib G c l S b e = 0 := by
    rw [ballVolPrime_eq_sum] at hvol
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' he' ↦ by
      induction e' using Sym2.ind with
      | _ u' v' =>
        rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he'
        exact (edgeVolContrib_nonneg_and_le hc hl S b he').1).mp hvol e he_mem
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeCut_iff] at he
    obtain ⟨hadj, huv⟩ := he
    set du := setDist G l S u
    set dv := setDist G l S v
    have hmin_le : min du dv ≤ (a : WithTop ℝ) := by
      rcases huv with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact min_le_of_left_le (mem_ball_iff.mp hu)
      · exact min_le_of_right_le (mem_ball_iff.mp hv)
    have ha_lt_max : (a : WithTop ℝ) < max du dv := by
      rcases huv with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact lt_of_lt_of_le (lt_of_not_ge (fun h ↦ hv (mem_ball_iff.mpr h))) (le_max_right _ _)
      · exact lt_of_lt_of_le (lt_of_not_ge (fun h ↦ hu (mem_ball_iff.mpr h))) (le_max_left _ _)
    have hmin_ne : min du dv ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hmin_le
    obtain ⟨d₀, hd₀⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
    have hd₀_le_a : d₀ ≤ a := WithTop.coe_le_coe.mp (hd₀.symm ▸ hmin_le)
    rw [edgeVolContrib_mk] at hcontrib0
    by_cases hmax_b : max du dv ≤ (b : WithTop ℝ)
    · dsimp only [du, dv] at hmax_b
      simp only [hmax_b, ↓reduceIte] at hcontrib0
      have hmax_le_add : max du dv ≤ min du dv + (l s(u, v) : WithTop ℝ) := by
        rcases le_total du dv with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; exact setDist_adj_le hl S hadj
        · rw [max_eq_left hle, min_eq_right hle, Sym2.eq_swap]; exact setDist_adj_le hl S hadj.symm
      have hl_pos : 0 < l s(u, v) := by
        have h1 : (a : WithTop ℝ) < ((d₀ + l s(u, v) : ℝ) : WithTop ℝ) := by
          rw [WithTop.coe_add, hd₀]; exact lt_of_lt_of_le ha_lt_max hmax_le_add
        have h2 : a < d₀ + l s(u, v) := WithTop.coe_lt_coe.mp h1
        linarith
      exact (mul_eq_zero.mp hcontrib0).resolve_right hl_pos.ne'
    · have hmin_b' : (d₀ : WithTop ℝ) ≤ (b : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (hd₀_le_a.trans hab.le)
      dsimp only [du, dv] at hmax_b hd₀
      simp only [hmax_b, ← hd₀, hmin_b', ↓reduceIte, WithTop.untopD_coe] at hcontrib0
      have hsub_pos : 0 < b - d₀ := by linarith
      exact (mul_eq_zero.mp hcontrib0).resolve_right hsub_pos.ne'

end PiecewiseVolume

section LemmaSDDWidth0

/-! ### Counterexample to literal Lemma 4 (`main.tex:334-336`) and Repaired Lemma 4 -/

/-- The 6-vertex path graph `0 - 1 - 2 - 3 - 4 - 5` witnessing that the literal constant `1/8`
printed in Lemma 4 (`main.tex:335`) is false (the paper's proof at `main.tex:353` and `1069` uses
`8`). -/
private def pathSixGraph : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Edge lengths on `pathSixGraph`: `1/2` on the middle edge `(2, 3)` and `1/4` on all other
edges. -/
private noncomputable def pathSixLen : Sym2 (Fin 6) → ℝ :=
  Sym2.lift ⟨fun u v ↦ if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then (1 / 2 : ℝ) else 1 / 4,
    fun u v ↦ by
      have hiff : ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) ↔ ((v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 2)) := by
        tauto
      simp only [hiff]⟩

/-- **Counterexample to the literal constant in Lemma 4 (`lemma:sdd_width_0`, `main.tex:334-336`)**:
on the 6-vertex path `0 - 1 - 2 - 3 - 4 - 5` with unit capacities `c ≡ 1`, edge lengths `1/4`
except `l(2, 3) = 1/2`, and center set `S = {1, 4}` (`|S| = 2 ≤ r = 2`), every vertex satisfies
`d(u, S) ≤ 1/4`, yet `d(0, 5) = 3/2 ≥ 1` forces every small-diameter decomposition `E'` to have
cost `c(E') ≥ 1 > (1 / 8) * ln(2 + 1) * F = (3 / 16) * ln 3`. -/
theorem lemma_sdd_width_0_literal_false :
    ∃ (G : SimpleGraph (Fin 6)) (c l : Sym2 (Fin 6) → ℝ) (S : Finset (Fin 6)) (r : ℕ),
      IsNonnegEdgeWeight G c ∧
      IsNonnegEdgeWeight G l ∧
      S.card ≤ r ∧
      (∀ u : Fin 6, setDist G l S u ≤ ((1 / 4 : ℝ) : WithTop ℝ)) ∧
      ∀ E' : Finset (Sym2 (Fin 6)), IsSmallDiameterDecomp G l E' →
        (1 / 8 : ℝ) * Real.log (r + 1) * edgeVol G c l < cutCap c E' := by
  classical
  have hc_nn : IsNonnegEdgeWeight pathSixGraph (fun _ ↦ (1 : ℝ)) :=
    isNonnegEdgeWeight_iff.mpr fun _ _ _ ↦ zero_le_one
  have hl_nn : IsNonnegEdgeWeight pathSixGraph pathSixLen :=
    isNonnegEdgeWeight_iff.mpr fun a b _ ↦ by
      change 0 ≤ if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then (1 / 2 : ℝ) else 1 / 4
      split_ifs <;> norm_num
  refine ⟨pathSixGraph, fun _ ↦ 1, pathSixLen, {1, 4}, 2, hc_nn, hl_nn, by decide, ?_, ?_⟩
  · intro u
    have h01 : pathSixGraph.Adj 0 1 := Or.inl rfl
    have h12 : pathSixGraph.Adj 1 2 := Or.inl rfl
    have h34 : pathSixGraph.Adj 3 4 := Or.inl rfl
    have h45 : pathSixGraph.Adj 4 5 := Or.inl rfl
    fin_cases u
    · refine (setDist_le_of_mem (u := 1) (by decide) 0).trans ?_
      rw [weightedDist_comm]
      exact (weightedDist_adj_le hl_nn h01).trans (by simp [pathSixLen])
    · rw [setDist_eq_zero_of_mem hl_nn (by decide)]; norm_num
    · refine (setDist_le_of_mem (u := 1) (by decide) 2).trans ?_
      exact (weightedDist_adj_le hl_nn h12).trans (by simp [pathSixLen])
    · refine (setDist_le_of_mem (u := 4) (by decide) 3).trans ?_
      rw [weightedDist_comm]
      exact (weightedDist_adj_le hl_nn h34).trans (by simp [pathSixLen])
    · rw [setDist_eq_zero_of_mem hl_nn (by decide)]; norm_num
    · refine (setDist_le_of_mem (u := 4) (by decide) 5).trans ?_
      exact (weightedDist_adj_le hl_nn h45).trans (by simp [pathSixLen])
  · intro E' hE'
    let φ : Fin 6 → ℝ := fun i ↦ match i.val with
      | 0 => 0
      | 1 => 1 / 4
      | 2 => 1 / 2
      | 3 => 1
      | 4 => 5 / 4
      | _ => 3 / 2
    have hlip : ∀ ⦃a b : Fin 6⦄, pathSixGraph.Adj a b → φ b - φ a ≤ pathSixLen s(a, b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [pathSixGraph, pathSixLen, φ] at hab ⊢ <;> norm_num
    have hwalk_lb : ∀ {a b : Fin 6} (p : pathSixGraph.Walk a b),
        φ b - φ a ≤ walkLength pathSixLen p := by
      intro a b p
      induction p with
      | nil => simp
      | cons hadj q ih =>
        rw [walkLength_cons]
        have := hlip hadj
        linarith
    have hdist05 : ((3 / 2 : ℝ) : WithTop ℝ) ≤ weightedDist pathSixGraph pathSixLen 0 5 := by
      by_cases hr : pathSixGraph.Reachable 0 5
      · rw [weightedDist_of_reachable hr]
        refine WithTop.coe_le_coe.mpr ?_
        obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist
          (fun a b hab ↦ hl_nn.apply hab) hr
        rw [← hp]
        have h := hwalk_lb p
        norm_num [φ] at h
        exact h
      · rw [weightedDist_of_not_reachable hr]; exact le_top
    have hdisc : ¬ (pathSixGraph.deleteEdges (E' : Set (Sym2 (Fin 6)))).Reachable 0 5 := by
      intro hreach
      have hlt := hE'.dist_lt hreach
      have h1 : ((3 / 2 : ℝ) : WithTop ℝ) < (1 : WithTop ℝ) := lt_of_le_of_lt hdist05 hlt
      norm_num at h1
    have hne : E'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      apply hdisc
      rw [Finset.coe_empty, SimpleGraph.deleteEdges_empty]
      have w01 : pathSixGraph.Adj 0 1 := Or.inl rfl
      have w12 : pathSixGraph.Adj 1 2 := Or.inl rfl
      have w23 : pathSixGraph.Adj 2 3 := Or.inl rfl
      have w34 : pathSixGraph.Adj 3 4 := Or.inl rfl
      have w45 : pathSixGraph.Adj 4 5 := Or.inl rfl
      exact ⟨Walk.cons w01 <| Walk.cons w12 <| Walk.cons w23 <|
        Walk.cons w34 <| Walk.cons w45 Walk.nil⟩
    have hcap_ge_one : (1 : ℝ) ≤ cutCap (fun _ ↦ (1 : ℝ)) E' := by
      rw [cutCap_eq_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.one_le_card.mpr hne
    have hvol_le : edgeVol pathSixGraph (fun _ ↦ 1) pathSixLen ≤ 3 / 2 := by
      rw [edgeVol_eq_sum]
      have hsub : edgesFinset pathSixGraph ⊆
          {s((0 : Fin 6), 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)} := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
          fin_cases a <;> fin_cases b <;> simp [pathSixGraph] at he ⊢
      calc
        ∑ e ∈ edgesFinset pathSixGraph, (1 : ℝ) * pathSixLen e
          ≤ ∑ e ∈ ({s((0 : Fin 6), 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5)} : Finset _),
              (1 : ℝ) * pathSixLen e := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ ?_
            induction e using Sym2.ind with
            | _ a b =>
              change 0 ≤ (1 : ℝ) *
                (if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then (1 / 2 : ℝ) else 1 / 4)
              split_ifs <;> norm_num
        _ = 3 / 2 := by
            simp only [one_mul]
            norm_num [pathSixLen]
    have hlog3 : Real.log ((2 : ℕ) + 1) ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℕ) + 1)
      norm_num at h ⊢
      exact h
    have hvol_nn : 0 ≤ edgeVol pathSixGraph (fun _ ↦ 1) pathSixLen :=
      edgeVol_nonneg hc_nn hl_nn
    have hprod : Real.log ((2 : ℕ) + 1) * edgeVol pathSixGraph (fun _ ↦ 1) pathSixLen ≤
        2 * (3 / 2) :=
      mul_le_mul hlog3 hvol_le hvol_nn (by norm_num)
    linarith

section AuxSingleCenterGraph

variable {V : Type*}

/-- Auxiliary graph `H_i` on `Option V` used in one iteration of Lemma 4: `some u` (`u ∈ U`)
carries the induced subgraph `G[U]`, while the fresh hub `none` connects to each `some u` with
`u ∈ U` and `weightedDist G l s u ≠ ⊤` by a zero-capacity edge of length `d_G(s, u)`. -/
private def sddAuxGraph (G : SimpleGraph V) (l : Sym2 V → ℝ) (U : Finset V) (s : V) :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => u ∈ U ∧ v ∈ U ∧ G.Adj u v
    | none, some u => u ∈ U ∧ weightedDist G l s u ≠ ⊤
    | some u, none => u ∈ U ∧ weightedDist G l s u ≠ ⊤
    | none, none => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some u => exact G.loopless.irrefl u h.2.2⟩

/-- Edge capacities on `sddAuxGraph`: original capacities on `G[U]`, and `0` on hub edges. -/
private def sddAuxCap (c : Sym2 V → ℝ) : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | some u, some v => c s(u, v)
    | _, _ => 0,
    fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

/-- Edge lengths on `sddAuxGraph`: original lengths on `G[U]`, and `d_G(s, u)` on hub edges. -/
private noncomputable def sddAuxLen (G : SimpleGraph V) (l : Sym2 V → ℝ) (s : V) :
    Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | some u, some v => l s(u, v)
    | none, some u => (weightedDist G l s u).untopD 0
    | some u, none => (weightedDist G l s u).untopD 0
    | none, none => 0,
    fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩

private theorem sddAuxCap_nonneg {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (U : Finset V) (s : V) :
    IsNonnegEdgeWeight (sddAuxGraph G l U s) (sddAuxCap c) := by
  refine isNonnegEdgeWeight_iff.mpr fun x y hadj ↦ ?_
  cases x <;> cases y <;> simp only [sddAuxGraph, sddAuxCap, Sym2.lift_mk] at hadj ⊢
  · exact le_rfl
  · exact le_rfl
  · exact hc.apply hadj.2.2

private theorem sddAuxLen_nonneg {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (U : Finset V) (s : V) :
    IsNonnegEdgeWeight (sddAuxGraph G l U s) (sddAuxLen G l s) := by
  refine isNonnegEdgeWeight_iff.mpr fun x y hadj ↦ ?_
  cases x <;> cases y <;> simp only [sddAuxGraph, sddAuxLen, Sym2.lift_mk] at hadj ⊢
  · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hadj.2
    rw [← hd, WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp (hd ▸ weightedDist_nonneg hl s _)
  · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hadj.2
    rw [← hd, WithTop.untopD_coe]
    exact WithTop.coe_le_coe.mp (hd ▸ weightedDist_nonneg hl s _)
  · exact hl.apply hadj.2.2

/-- Every walk in `sddAuxGraph` from `x` to `some u` has length at least the `G`-distance. -/
private theorem weightedDist_le_walkLength_sddAux {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (U : Finset V) (s : V) :
    ∀ {x y : Option V} (p : (sddAuxGraph G l U s).Walk x y) {u : V}, y = some u →
      (match x with
        | none => weightedDist G l s u
        | some v => weightedDist G l v u) ≤
        (walkLength (sddAuxLen G l s) p : WithTop ℝ) := by
  intro x y p
  induction p with
  | nil =>
    intro u hu
    subst hu
    simp [weightedDist_self hl]
  | cons hadj q ih =>
    rename_i x₁ y₁ z₁
    intro u hu
    have ih' := ih hu
    cases x₁ with
    | none =>
      cases y₁ with
      | none => exact hadj.elim
      | some w =>
        have hlen : sddAuxLen G l s s(none, some w) = (weightedDist G l s w).untopD 0 := rfl
        obtain ⟨dw, hdw⟩ := WithTop.ne_top_iff_exists.mp hadj.2
        rw [walkLength_cons, hlen, ← hdw, WithTop.untopD_coe, WithTop.coe_add]
        exact (weightedDist_triangle hl s w u).trans (by rw [hdw]; exact add_le_add le_rfl ih')
    | some v =>
      cases y₁ with
      | none =>
        have hlen : sddAuxLen G l s s(some v, none) = (weightedDist G l s v).untopD 0 := rfl
        obtain ⟨dv, hdv⟩ := WithTop.ne_top_iff_exists.mp hadj.2
        rw [walkLength_cons, hlen, ← hdv, WithTop.untopD_coe, WithTop.coe_add]
        have htri : weightedDist G l v u ≤ weightedDist G l v s + weightedDist G l s u :=
          weightedDist_triangle hl v s u
        rw [weightedDist_comm G l v s, ← hdv] at htri
        exact htri.trans (add_le_add le_rfl ih')
      | some w =>
        have hlen : sddAuxLen G l s s(some v, some w) = l s(v, w) := rfl
        rw [walkLength_cons, hlen, WithTop.coe_add]
        exact (weightedDist_triangle hl v w u).trans
          (add_le_add (weightedDist_adj_le hl hadj.2.2) ih')

/-- Distances from `none` to `some u` (`u ∈ U`) in `sddAuxGraph` equal `d_G(s, u)` exactly. -/
private theorem setDist_sddAux_some [Finite V] {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (U : Finset V) (s : V) {u : V} (hu : u ∈ U) :
    setDist (sddAuxGraph G l U s) (sddAuxLen G l s) {none} (some u) =
      weightedDist G l s u := by
  rw [setDist_singleton]
  have hl' := sddAuxLen_nonneg hl U s
  apply le_antisymm
  · by_cases htop : weightedDist G l s u = ⊤
    · rw [htop]; exact le_top
    · have hadj : (sddAuxGraph G l U s).Adj none (some u) := ⟨hu, htop⟩
      obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
      have h1 := weightedDist_adj_le hl' hadj
      have hlen : sddAuxLen G l s s(none, some u) = d := by
        simp [sddAuxLen, ← hd]
      rwa [hlen, hd] at h1
  · by_cases hr : (sddAuxGraph G l U s).Reachable none (some u)
    · obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist
        (fun a b hab ↦ hl'.apply hab) hr
      rw [weightedDist_of_reachable hr, ← hp]
      exact weightedDist_le_walkLength_sddAux hl U s p rfl
    · rw [weightedDist_of_not_reachable hr]; exact le_top

section FiniteAux

variable [Fintype V]

/-- Helper: reindexing a sum over `edgesFinset (sddAuxGraph G l U s)` to
`edgesFinset (restrictGraph G (U : Set V))` when the summand vanishes on hub edges. -/
private theorem sum_edgesFinset_sddAux_eq {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (U : Finset V) (s : V) (f : Sym2 (Option V) → ℝ)
    (hf_none : ∀ e, none ∈ e → f e = 0) :
    ∑ e ∈ edgesFinset (sddAuxGraph G l U s), f e =
      ∑ e ∈ edgesFinset (restrictGraph G (U : Set V)), f (Sym2.map some e) := by
  classical
  have hinj : Function.Injective (Sym2.map (some : V → Option V)) :=
    Sym2.map.injective (Option.some_injective V)
  have hsub : (edgesFinset (restrictGraph G (U : Set V))).image (Sym2.map some) ⊆
      edgesFinset (sddAuxGraph G l U s) := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ u v =>
      rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at he'
      rw [mem_edgesFinset_iff]
      exact he'
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  · intro e he hnot
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | none => exact hf_none _ (by simp)
      | some u =>
        cases y with
        | none => exact hf_none _ (by simp)
        | some v =>
          exfalso
          apply hnot
          rw [Finset.mem_image]
          refine ⟨s(u, v), ?_, rfl⟩
          rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he ⊢
          exact restrictGraph_adj.mpr he

/-- Cut capacity of the ball `{none}` of radius `t` in `sddAuxGraph` equals the cut capacity
in `restrictGraph G U` of the vertex set `B = {u ∈ U | d_G(s, u) ≤ t}`. -/
private theorem ballCutCap_sddAux_eq {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (U : Finset V) (s : V) {t : ℝ} :
    let B : Finset V := by
      classical
      exact U.filter (fun u ↦ weightedDist G l s u ≤ (t : WithTop ℝ))
    ballCutCap (sddAuxGraph G l U s) (sddAuxCap c) (sddAuxLen G l s) {none} t =
      cutCap c (edgeCut (restrictGraph G (U : Set V)) B) := by
  classical
  intro B
  rw [ballCutCap_eq, cutCap_eq_sum, cutCap_eq_sum]
  have h1 : ∀ (H : SimpleGraph (Option V)) (T : Finset (Option V)),
      ∑ e ∈ edgeCut H T, sddAuxCap c e =
        ∑ e ∈ edgesFinset H, if e ∈ edgeCut H T then sddAuxCap c e else 0 := by
    intro H T
    rw [← Finset.sum_filter]
    congr 1; ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨edgeCut_subset_edgesFinset H T h, h⟩, fun h ↦ h.2⟩
  have h2 : ∑ e ∈ edgeCut (restrictGraph G (U : Set V)) B, c e =
      ∑ e ∈ edgesFinset (restrictGraph G (U : Set V)),
        if e ∈ edgeCut (restrictGraph G (U : Set V)) B then c e else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨edgeCut_subset_edgesFinset _ _ h, h⟩, fun h ↦ h.2⟩
  rw [h1, h2]
  rw [sum_edgesFinset_sddAux_eq U s]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at he
      have hcap : sddAuxCap c (Sym2.map some s(u, v)) = c s(u, v) := rfl
      have hmem_iff : Sym2.map some s(u, v) ∈
          edgeCut (sddAuxGraph G l U s) (ball (sddAuxGraph G l U s) (sddAuxLen G l s) {none} t) ↔
          s(u, v) ∈ edgeCut (restrictGraph G (U : Set V)) B := by
        change s(some u, some v) ∈ _ ↔ _
        rw [mem_edgeCut_iff, mem_edgeCut_iff]
        have huU : u ∈ U := Finset.mem_coe.mp he.1
        have hvU : v ∈ U := Finset.mem_coe.mp he.2.1
        have huB : some u ∈ ball (sddAuxGraph G l U s) (sddAuxLen G l s) {none} t ↔ u ∈ B := by
          rw [mem_ball_iff, setDist_sddAux_some hl U s huU]
          simp [B, huU]
        have hvB : some v ∈ ball (sddAuxGraph G l U s) (sddAuxLen G l s) {none} t ↔ v ∈ B := by
          rw [mem_ball_iff, setDist_sddAux_some hl U s hvU]
          simp [B, hvU]
        have hadj_iff : (sddAuxGraph G l U s).Adj (some u) (some v) ↔
            (restrictGraph G (U : Set V)).Adj u v := by
          rw [restrictGraph_adj]; rfl
        rw [hadj_iff, huB, hvB]
      rw [hcap, if_congr hmem_iff rfl rfl]
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have h0 : sddAuxCap c s(x, y) = 0 := by
        simp only [Sym2.mem_iff] at he
        rcases he with rfl | rfl <;> cases ‹Option V› <;> rfl
      simp [h0]

/-- Volume accounting for one step of Lemma 4:
`Vol'_{H_i}({none}, t) + edgeVol(G[U \ B]) ≤ edgeVol(G[U])`. -/
private theorem ballVolPrime_sddAux_add_sdiff_le [DecidableEq V] {G : SimpleGraph V}
    {c l : Sym2 V → ℝ} (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    (U : Finset V) (s : V) (t : ℝ) :
    let B : Finset V := by
      classical
      exact U.filter (fun u ↦ weightedDist G l s u ≤ (t : WithTop ℝ))
    ballVolPrime (sddAuxGraph G l U s) (sddAuxCap c) (sddAuxLen G l s) {none} t +
        edgeVol (restrictGraph G ((U \ B : Finset V) : Set V)) c l ≤
      edgeVol (restrictGraph G (U : Set V)) c l := by
  classical
  intro B
  rw [ballVolPrime_eq_sum, edgeVol_eq_sum, edgeVol_eq_sum]
  rw [sum_edgesFinset_sddAux_eq U s]
  · have hsub : edgesFinset (restrictGraph G ((U \ B : Finset V) : Set V)) ⊆
        edgesFinset (restrictGraph G (U : Set V)) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at he ⊢
        exact ⟨(Finset.mem_sdiff.mp he.1).1, (Finset.mem_sdiff.mp he.2.1).1, he.2.2⟩
    have hrew : ∑ e ∈ edgesFinset (restrictGraph G ((U \ B : Finset V) : Set V)), c e * l e =
        ∑ e ∈ edgesFinset (restrictGraph G (U : Set V)),
          if e ∈ edgesFinset (restrictGraph G ((U \ B : Finset V) : Set V)) then
            c e * l e else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨hsub h, h⟩, fun h ↦ h.2⟩
    rw [hrew, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at he
      by_cases hrem : s(u, v) ∈ edgesFinset (restrictGraph G ((U \ B : Finset V) : Set V))
      · simp only [hrem, ↓reduceIte]
        rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet, restrictGraph_adj] at hrem
        have hu_not : some u ∉ ball (sddAuxGraph G l U s) (sddAuxLen G l s) {none} t := by
          rw [mem_ball_iff, setDist_sddAux_some hl U s he.1]
          intro hle
          exact (Finset.mem_sdiff.mp hrem.1).2 (Finset.mem_filter.mpr ⟨he.1, hle⟩)
        have hv_not : some v ∉ ball (sddAuxGraph G l U s) (sddAuxLen G l s) {none} t := by
          rw [mem_ball_iff, setDist_sddAux_some hl U s he.2.1]
          intro hle
          exact (Finset.mem_sdiff.mp hrem.2.1).2 (Finset.mem_filter.mpr ⟨he.2.1, hle⟩)
        change edgeVolContrib _ _ _ _ _ s(some u, some v) + _ ≤ _
        rw [edgeVolContrib_eq_zero_of_not_mem_ball hu_not hv_not, zero_add]
      · simp only [hrem, ↓reduceIte, add_zero]
        have hadj' : (sddAuxGraph G l U s).Adj (some u) (some v) := he
        exact (edgeVolContrib_nonneg_and_le (sddAuxCap_nonneg hc U s)
          (sddAuxLen_nonneg hl U s) {none} t hadj').2
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have h0 : sddAuxCap c s(x, y) = 0 := by
        simp only [Sym2.mem_iff] at he
        rcases he with rfl | rfl <;> cases ‹Option V› <;> rfl
      rw [edgeVolContrib_mk, h0]
      split_ifs <;> simp

/-- Inductive core of repaired Lemma 4 over a list of centers `L` and remaining vertex set `U`. -/
private theorem exists_sdd_on_subset_of_near_list {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) {F : ℝ} (hF0 : 0 ≤ F)
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ (L : List V) (U : Finset V),
      edgeVol (restrictGraph G (U : Set V)) c l ≤ F →
      (∀ u ∈ U, ∃ s ∈ L, weightedDist G l s u ≤ ((1 / 4 : ℝ) : WithTop ℝ)) →
      ∃ E' : Finset (Sym2 V),
        (E' : Set (Sym2 V)) ⊆ (restrictGraph G (U : Set V)).edgeSet ∧
        (∀ u v : V, ((restrictGraph G (U : Set V)).deleteEdges (E' : Set (Sym2 V))).Reachable u v →
          u ∈ U → weightedDist G l u v < (1 : WithTop ℝ)) ∧
        cutCap c E' ≤ 4 * Real.log (m + 1) *
          (edgeVol (restrictGraph G (U : Set V)) c l + (L.length : ℝ) * (F / m)) := by
  classical
  intro L
  induction L with
  | nil =>
    intro U _ hcov
    refine ⟨∅, by simp, ?_, ?_⟩
    · intro u _ _ huU
      obtain ⟨_, hmem, _⟩ := hcov u huU
      exact (List.not_mem_nil hmem).elim
    · rw [cutCap_eq_sum, Finset.sum_empty]
      have hlog : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by norm_cast; omega)
      have hvol : 0 ≤ edgeVol (restrictGraph G (U : Set V)) c l :=
        edgeVol_nonneg (hc.restrictGraph _) (hl.restrictGraph _)
      simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      positivity
  | cons s L' ih =>
    intro U hvolU hcov
    set H := sddAuxGraph G l U s
    set cH := sddAuxCap c
    set lH := sddAuxLen G l s
    have hcH := sddAuxCap_nonneg (l := l) hc U s
    have hlH := sddAuxLen_nonneg hl U s
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by norm_cast; omega)
    have hstep : ∃ t ∈ Set.Ico (1 / 4 : ℝ) (1 / 2),
        ballCutCap H cH lH {none} t ≤
          4 * Real.log (m + 1) * (ballVolPrime H cH lH {none} t + F / m) := by
      by_cases hFpos : 0 < F
      · have hV₀ : 0 < F / m := div_pos hFpos hm_pos
        obtain ⟨t, ht, hrg⟩ := exists_region_growing_radius hcH hlH {none} hV₀
          (by norm_num : (1 / 4 : ℝ) < 1 / 2)
        refine ⟨t, ht, ?_⟩
        have hvol_half : ballVolPrime H cH lH {none} (1 / 2) ≤ F := by
          have h1 := ballVolPrime_sddAux_add_sdiff_le hc hl U s (1 / 2)
          set Urem : Set V :=
            ((U \ U.filter (fun u ↦ weightedDist G l s u ≤ ((1 / 2 : ℝ) : WithTop ℝ)) :
              Finset V) : Set V)
          have h2 : 0 ≤ edgeVol (restrictGraph G Urem) c l :=
            edgeVol_nonneg (hc.restrictGraph Urem) (hl.restrictGraph Urem)
          linarith
        have hvol_quarter : F / m ≤ ballVol H cH lH {none} (F / m) (1 / 4) := by
          rw [ballVol_eq_add]
          linarith [ballVolPrime_nonneg hcH hlH {none} (1 / 4)]
        have hvol_b : ballVol H cH lH {none} (F / m) (1 / 2) ≤ (m + 1) * (F / m) := by
          rw [ballVol_eq_add]
          have : (m : ℝ) * (F / m) = F := mul_div_cancel₀ F hm_pos.ne'
          linarith
        have hratio : ballVol H cH lH {none} (F / m) (1 / 2) /
            ballVol H cH lH {none} (F / m) (1 / 4) ≤ (m : ℝ) + 1 := by
          rw [div_le_iff₀ (ballVol_pos hcH hlH {none} hV₀ (1 / 4))]
          calc
            ballVol H cH lH {none} (F / m) (1 / 2) ≤ (m + 1) * (F / m) := hvol_b
            _ ≤ (m + 1) * ballVol H cH lH {none} (F / m) (1 / 4) :=
              mul_le_mul_of_nonneg_left hvol_quarter (by positivity)
        have hlog_le : Real.log (ballVol H cH lH {none} (F / m) (1 / 2) /
            ballVol H cH lH {none} (F / m) (1 / 4)) ≤ Real.log ((m : ℝ) + 1) :=
          Real.log_le_log (div_pos (ballVol_pos hcH hlH {none} hV₀ (1 / 2))
            (ballVol_pos hcH hlH {none} hV₀ (1 / 4))) hratio
        have h4 : (1 : ℝ) / ((1 / 2 : ℝ) - 1 / 4) = 4 := by norm_num
        rw [h4] at hrg
        have hvol_t_pos : 0 ≤ ballVol H cH lH {none} (F / m) t :=
          (ballVol_pos hcH hlH {none} hV₀ t).le
        calc
          ballCutCap H cH lH {none} t
            ≤ 4 * Real.log (ballVol H cH lH {none} (F / m) (1 / 2) /
                ballVol H cH lH {none} (F / m) (1 / 4)) *
                ballVol H cH lH {none} (F / m) t := hrg
          _ ≤ 4 * Real.log (m + 1) * ballVol H cH lH {none} (F / m) t := by
              refine mul_le_mul_of_nonneg_right ?_ hvol_t_pos
              exact mul_le_mul_of_nonneg_left hlog_le (by norm_num)
          _ = 4 * Real.log (m + 1) * (ballVolPrime H cH lH {none} t + F / m) := by
              rw [ballVol_eq_add]; ring
      · have hF0' : F = 0 := le_antisymm (le_of_not_gt hFpos) hF0
        have hvol_half0 : ballVolPrime H cH lH {none} (1 / 2) = 0 := by
          apply le_antisymm _ (ballVolPrime_nonneg hcH hlH {none} (1 / 2))
          have h1 := ballVolPrime_sddAux_add_sdiff_le hc hl U s (1 / 2)
          set Urem : Set V :=
            ((U \ U.filter (fun u ↦ weightedDist G l s u ≤ ((1 / 2 : ℝ) : WithTop ℝ)) :
              Finset V) : Set V)
          have h2 : 0 ≤ edgeVol (restrictGraph G Urem) c l :=
            edgeVol_nonneg (hc.restrictGraph Urem) (hl.restrictGraph Urem)
          linarith
        refine ⟨1 / 4, ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [ballCutCap_eq_zero_of_ballVolPrime_eq_zero hcH hlH {none}
          (by norm_num : (1 / 4 : ℝ) < 1 / 2) hvol_half0, hF0', zero_div, add_zero]
        have := ballVolPrime_nonneg hcH hlH {none} (1 / 4)
        positivity
    obtain ⟨t, ht, hcut_bound⟩ := hstep
    set B := U.filter (fun u ↦ weightedDist G l s u ≤ (t : WithTop ℝ))
    set E_step := edgeCut (restrictGraph G (U : Set V)) B
    have hvol_split : ballVolPrime H cH lH {none} t +
        edgeVol (restrictGraph G ((U \ B : Finset V) : Set V)) c l ≤
        edgeVol (restrictGraph G (U : Set V)) c l :=
      ballVolPrime_sddAux_add_sdiff_le hc hl U s t
    have hvol_rest : edgeVol (restrictGraph G ((U \ B : Finset V) : Set V)) c l ≤ F := by
      have := ballVolPrime_nonneg hcH hlH {none} t
      linarith
    have hcov_rest : ∀ u ∈ U \ B, ∃ s' ∈ L', weightedDist G l s' u ≤ ((1 / 4 : ℝ) : WithTop ℝ) := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      obtain ⟨s', hs', hds'⟩ := hcov u hu.1
      rw [List.mem_cons] at hs'
      rcases hs' with rfl | hs'
      · exfalso
        apply hu.2
        exact Finset.mem_filter.mpr ⟨hu.1, hds'.trans (WithTop.coe_le_coe.mpr ht.1)⟩
      · exact ⟨s', hs', hds'⟩
    obtain ⟨E_rest, hE_rest_sub, hE_rest_diam, hE_rest_cap⟩ := ih (U \ B) hvol_rest hcov_rest
    refine ⟨E_step ∪ E_rest, ?_, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_union] at he
      rcases he with he | he
      · exact mem_edgesFinset_iff.mp (edgeCut_subset_edgesFinset _ _ he)
      · have he' := hE_rest_sub he
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, restrictGraph_adj] at he' ⊢
          exact ⟨(Finset.mem_sdiff.mp he'.1).1, (Finset.mem_sdiff.mp he'.2.1).1, he'.2.2⟩
    · intro u v hreach huU
      obtain ⟨p⟩ := hreach
      by_cases huB : u ∈ B
      · have hvB : v ∈ B := by
          have hstay : ∀ {a b : V} (q : ((restrictGraph G (U : Set V)).deleteEdges
              ((E_step ∪ E_rest : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b), a ∈ B → b ∈ B := by
            intro a b q
            induction q with
            | nil => exact id
            | cons hadj _ ihq =>
              rename_i a₁ b₁ c₁
              intro haB
              apply ihq
              by_contra hbB
              rw [SimpleGraph.deleteEdges_adj] at hadj
              apply hadj.2
              rw [Finset.mem_coe, Finset.mem_union]
              left
              exact mem_edgeCut_iff.mpr ⟨hadj.1, Or.inl ⟨haB, hbB⟩⟩
          exact hstay p huB
        have hdu : weightedDist G l s u ≤ (t : WithTop ℝ) := (Finset.mem_filter.mp huB).2
        have hdv : weightedDist G l s v ≤ (t : WithTop ℝ) := (Finset.mem_filter.mp hvB).2
        calc
          weightedDist G l u v ≤ weightedDist G l u s + weightedDist G l s v :=
            weightedDist_triangle hl u s v
          _ = weightedDist G l s u + weightedDist G l s v := by rw [weightedDist_comm G l u s]
          _ ≤ (t : WithTop ℝ) + (t : WithTop ℝ) := add_le_add hdu hdv
          _ < (1 : WithTop ℝ) := by
            rw [← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (by linarith [ht.2])
      · have hu_rem : u ∈ U \ B := Finset.mem_sdiff.mpr ⟨huU, huB⟩
        have hlift : ((restrictGraph G ((U \ B : Finset V) : Set V)).deleteEdges
            (E_rest : Set (Sym2 V))).Reachable u v := by
          have hwalk : ∀ {a b : V} (q : ((restrictGraph G (U : Set V)).deleteEdges
              ((E_step ∪ E_rest : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b),
              a ∈ U \ B → ((restrictGraph G ((U \ B : Finset V) : Set V)).deleteEdges
                (E_rest : Set (Sym2 V))).Walk a b := by
            intro a b q
            induction q with
            | nil => intro _; exact Walk.nil
            | cons hadj r ihr =>
              rename_i a₁ b₁ c₁
              intro ha_rem
              rw [SimpleGraph.deleteEdges_adj, restrictGraph_adj] at hadj
              have hb_notB : b₁ ∉ B := by
                intro hbB
                apply hadj.2
                rw [Finset.mem_coe, Finset.mem_union]
                left
                exact mem_edgeCut_iff.mpr
                  ⟨restrictGraph_adj.mpr hadj.1, Or.inr ⟨hbB, (Finset.mem_sdiff.mp ha_rem).2⟩⟩
              have hb_rem : b₁ ∈ U \ B := Finset.mem_sdiff.mpr ⟨hadj.1.2.1, hb_notB⟩
              have hadj' : ((restrictGraph G ((U \ B : Finset V) : Set V)).deleteEdges
                  (E_rest : Set (Sym2 V))).Adj a₁ b₁ := by
                rw [SimpleGraph.deleteEdges_adj, restrictGraph_adj]
                refine ⟨⟨ha_rem, hb_rem, hadj.1.2.2⟩, fun hmem ↦ hadj.2 ?_⟩
                rw [Finset.mem_coe, Finset.mem_union]
                exact Or.inr hmem
              exact Walk.cons hadj' (ihr hb_rem)
          exact ⟨hwalk p hu_rem⟩
        exact hE_rest_diam u v hlift hu_rem
    · have hcap_nn : ∀ e ∈ E_step ∪ E_rest, 0 ≤ c e := by
        intro e he
        have heU : e ∈ (restrictGraph G (U : Set V)).edgeSet := by
          rw [Finset.mem_union] at he
          rcases he with he | he
          · exact mem_edgesFinset_iff.mp (edgeCut_subset_edgesFinset _ _ he)
          · have he' := hE_rest_sub he
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeSet, restrictGraph_adj] at he' ⊢
              exact ⟨(Finset.mem_sdiff.mp he'.1).1, (Finset.mem_sdiff.mp he'.2.1).1, he'.2.2⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, restrictGraph_adj] at heU
          exact hc.apply heU.2.2
      have hcut_eq : cutCap c E_step = ballCutCap H cH lH {none} t :=
        (ballCutCap_sddAux_eq hl U s).symm
      calc
        cutCap c (E_step ∪ E_rest) ≤ cutCap c E_step + cutCap c E_rest := cutCap_union_le hcap_nn
        _ ≤ 4 * Real.log (m + 1) * (ballVolPrime H cH lH {none} t + F / m) +
            4 * Real.log (m + 1) *
              (edgeVol (restrictGraph G ((U \ B : Finset V) : Set V)) c l +
                (L'.length : ℝ) * (F / m)) := by
            rw [hcut_eq]; exact add_le_add hcut_bound hE_rest_cap
        _ = 4 * Real.log (m + 1) *
              ((ballVolPrime H cH lH {none} t +
                edgeVol (restrictGraph G ((U \ B : Finset V) : Set V)) c l) +
                ((L'.length + 1 : ℕ) : ℝ) * (F / m)) := by
            push_cast; ring
        _ ≤ 4 * Real.log (m + 1) *
              (edgeVol (restrictGraph G (U : Set V)) c l +
                ((s :: L').length : ℝ) * (F / m)) := by
            simp only [List.length_cons]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith

/-- **Subset version of repaired Lemma 4 (`lemma:sdd_width_0`, `main.tex:334-355, 585-595`)**:
given a vertex subset `U ⊆ V` and a center set `S ⊆ V` (not necessarily contained in `U`) with
`|S| ≤ r` such that every `u ∈ U` satisfies `d_G(S, u) ≤ 1/4`, there exists an edge set
`E' ⊆ E(G[U])` of capacity at most `8 * ln(r + 1) * edgeVol (restrictGraph G U) c l` such that
every pair connected in `G[U] \ E'` has `G`-distance strictly less than `1`. -/
theorem exists_sdd_on_subset_of_near_set {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    (U S : Finset V) {r : ℕ} (hcard : S.card ≤ r)
    (hnear : ∀ u ∈ U, setDist G l S u ≤ ((1 / 4 : ℝ) : WithTop ℝ)) :
    ∃ E' : Finset (Sym2 V),
      (E' : Set (Sym2 V)) ⊆ (restrictGraph G (U : Set V)).edgeSet ∧
      (∀ u v : V, ((restrictGraph G (U : Set V)).deleteEdges (E' : Set (Sym2 V))).Reachable u v →
        u ∈ U → weightedDist G l u v < (1 : WithTop ℝ)) ∧
      cutCap c E' ≤ 8 * Real.log (r + 1) * edgeVol (restrictGraph G (U : Set V)) c l := by
  classical
  set FU := edgeVol (restrictGraph G (U : Set V)) c l
  have hF0 : 0 ≤ FU := edgeVol_nonneg (hc.restrictGraph _) (hl.restrictGraph _)
  by_cases hS : S.Nonempty
  · set m := S.card
    have hm : 1 ≤ m := Finset.one_le_card.mpr hS
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hcov : ∀ u ∈ U,
        ∃ s ∈ S.toList, weightedDist G l s u ≤ ((1 / 4 : ℝ) : WithTop ℝ) := by
      intro u hu
      obtain ⟨s, hs, hds⟩ := setDist_le_coe_iff.mp (hnear u hu)
      exact ⟨s, Finset.mem_toList.mpr hs, hds⟩
    obtain ⟨E', hsub, hdiam, hcap⟩ :=
      exists_sdd_on_subset_of_near_list hc hl hF0 hm S.toList U le_rfl hcov
    refine ⟨E', hsub, hdiam, ?_⟩
    have hlen : S.toList.length = m := Finset.length_toList S
    rw [hlen] at hcap
    have hmul : (m : ℝ) * (FU / m) = FU := mul_div_cancel₀ _ hm_pos.ne'
    rw [hmul] at hcap
    have hlog_mono : Real.log ((m : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hcard 1
    calc
      cutCap c E' ≤ 4 * Real.log (m + 1) * (FU + FU) := hcap
      _ = 8 * Real.log (m + 1) * FU := by ring
      _ ≤ 8 * Real.log (r + 1) * FU := by
          refine mul_le_mul_of_nonneg_right ?_ hF0
          exact mul_le_mul_of_nonneg_left hlog_mono (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨∅, by simp, fun u _ _ huU ↦ ?_, ?_⟩
    · have hu := hnear u huU
      rw [setDist_empty] at hu
      exact (not_le_of_gt (WithTop.coe_lt_top (1 / 4 : ℝ)) hu).elim
    · rw [cutCap_eq_sum, Finset.sum_empty]
      have hlog : 0 ≤ Real.log ((r : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
      positivity

/-- **Repaired Lemma 4 (`lemma:sdd_width_0`, `main.tex:334-355`, matching the proof at
`main.tex:353` and `main.tex:1069`)**: if `S ⊆ V` has `|S| ≤ r` and every vertex `u ∈ V`
satisfies `d_G(S, u) ≤ 1/4`, then `G` admits a small-diameter decomposition `E'` of cost at most
`8 * ln(r + 1) * F`, where `F = ∑_{e ∈ E} c(e) * l(e)`. -/
theorem exists_sdd_of_near_set {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l)
    {S : Finset V} {r : ℕ} (hcard : S.card ≤ r)
    (hnear : ∀ u : V, setDist G l S u ≤ ((1 / 4 : ℝ) : WithTop ℝ)) :
    ∃ E' : Finset (Sym2 V),
      IsSmallDiameterDecomp G l E' ∧
      cutCap c E' ≤ 8 * Real.log (r + 1) * edgeVol G c l := by
  have hrestrict_univ : restrictGraph G ((Finset.univ : Finset V) : Set V) = G := by
    ext u v
    simp [restrictGraph_adj]
  obtain ⟨E', hsub, hdiam, hcap⟩ :=
    exists_sdd_on_subset_of_near_set hc hl Finset.univ S hcard (fun u _ ↦ hnear u)
  rw [hrestrict_univ] at hsub hdiam hcap
  exact ⟨E', isSmallDiameterDecomp_iff.mpr
    ⟨hsub, fun u v hreach ↦ hdiam u v hreach (Finset.mem_univ u)⟩, hcap⟩

end FiniteAux

end AuxSingleCenterGraph

end LemmaSDDWidth0

end Papers.arxiv_2211_06267
