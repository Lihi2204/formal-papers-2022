module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.BrojaAndDep
public import Papers.arxiv_2204_10982.MeasuresBasic

/-!
# Continuity of Basic, Construction, and $I_{\BROJA}$ Decompositions

Formalizes continuity results from Section 3 of `arXiv:2204.10982v2`:
continuity of $I_{\min}$, $I_{\MMI}$, continuity preservation of the UI construction,
continuity of the conditional-independence coupling $P_{Y-S-Z}$, quantitative polytope transport on
$\Delta_P$, and continuity of $I_{\BROJA}$.

## Main declarations

- `continuous_sIMin`, `continuous_uIYMin`, `continuous_uIZMin`, `continuous_cIMin`.
- `continuous_sIMMI`, `continuous_uIYMMI`, `continuous_uIZMMI`, `continuous_cIMMI`.
- `continuous_uiConstrY`, `continuous_uiConstrZ`, `continuous_sIConstr`, `continuous_cIConstr`.
- `continuous_condIndepTriple`, `exists_mem_deltaSet_pmfL1Dist_le`,
  `continuous_uIYBROJA`, `continuous_uIZBROJA`, `continuous_sIBROJA`, `continuous_cIBROJA`.

## Source correspondence

- `CAD-PID.tex` (Section 3 ).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section PositiveContinuity

section

variable {S Y Z : Type*}

private lemma prob_margSY_le_margS [Finite S] [Finite Y] (P : PMF (S × Y × Z)) (s : S) (y : Y) :
    prob (margSY P) (s, y) ≤ prob (margS P) s := by
  rw [← margSY_fst P]
  exact prob_le_prob_map_fst (margSY P) s y

private lemma prob_margSY_le_margY [Finite S] [Finite Y] (P : PMF (S × Y × Z)) (s : S) (y : Y) :
    prob (margSY P) (s, y) ≤ prob (margY P) y := by
  rw [← margSY_snd P]
  exact prob_le_prob_map_snd (margSY P) s y

private lemma prob_mul_specificInfoSY_eq' [Finite S] [Fintype Y] (P : PMF (S × Y × Z)) (s : S) :
    prob (margS P) s * specificInfoSY P s = ∑ y : Y, prob (margSY P) (s, y) *
      Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := by
  rw [specificInfoSY_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hs : prob (margS P) s = 0
  · have hsy0 : prob (margSY P) (s, y) = 0 := by
      rw [← margSY_fst P] at hs
      exact prob_eq_zero_of_map_fst_eq_zero hs y
    simp [hs, hsy0]
  · rw [← mul_assoc, mul_div_cancel₀ _ hs]

end

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[fun_prop]
private lemma continuous_prob_mul_specificInfoSY (s : S) :
    Continuous (fun P : PMF (S × Y × Z) ↦ prob (margS P) s * specificInfoSY P s) := by
  simp_rw [prob_mul_specificInfoSY_eq']
  refine continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_univ fun y ↦ ?_
  refine (continuous_mul_log_div_mul
    (hf := (continuous_prob (s, y)).comp continuous_margSY)
    (hg := (continuous_prob s).comp continuous_margS)
    (hh := (continuous_prob y).comp continuous_margY)
    (fun P ↦ prob_nonneg _ _)
    (fun P ↦ prob_margSY_le_margS P s y)
    (fun P ↦ prob_le_one _ _)
    (fun P ↦ prob_margSY_le_margY P s y)
    (fun P ↦ prob_le_one _ _)).continuousAt

@[fun_prop]
private lemma continuous_prob_mul_specificInfoSZ (s : S) :
    Continuous (fun P : PMF (S × Y × Z) ↦ prob (margS P) s * specificInfoSZ P s) := by
  have hfun : (fun P : PMF (S × Y × Z) ↦ prob (margS P) s * specificInfoSZ P s) =
      fun P : PMF (S × Y × Z) ↦ prob (margS (swapYZ P)) s * specificInfoSY (swapYZ P) s := by
    ext P
    rw [margS_swapYZ, specificInfoSY_swapYZ]
  rw [hfun]
  exact (continuous_prob_mul_specificInfoSY s).comp continuous_swapYZ

/-- Shared information `SI_min` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_sIMin : Continuous (sIMin (S := S) (Y := Y) (Z := Z)) := by
  have hfun : sIMin (S := S) (Y := Y) (Z := Z) = fun P : PMF (S × Y × Z) ↦
      ∑ s : S, min (prob (margS P) s * specificInfoSY P s)
        (prob (margS P) s * specificInfoSZ P s) := by
    ext P
    rw [sIMin_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact mul_min_of_nonneg _ _ (prob_nonneg (margS P) s)
  rw [hfun]
  refine continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_univ fun s ↦ ?_
  exact ((continuous_prob_mul_specificInfoSY s).min
    (continuous_prob_mul_specificInfoSZ s)).continuousAt

/-- Unique information `UI_min(S; Y \ Z)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIYMin : Continuous (uIYMin (S := S) (Y := Y) (Z := Z)) := by
  rw [show uIYMin (S := S) (Y := Y) (Z := Z) = fun P ↦ miSY P - sIMin P from funext uIYMin_def]
  fun_prop

/-- Unique information `UI_min(S; Z \ Y)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIZMin : Continuous (uIZMin (S := S) (Y := Y) (Z := Z)) := by
  rw [show uIZMin (S := S) (Y := Y) (Z := Z) = fun P ↦ miSZ P - sIMin P from funext uIZMin_def]
  fun_prop

/-- Complementary information `CI_min` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_cIMin : Continuous (cIMin (S := S) (Y := Y) (Z := Z)) := by
  rw [show cIMin (S := S) (Y := Y) (Z := Z) =
    fun P ↦ miSYZ P - miSY P - miSZ P + sIMin P from funext cIMin_def]
  fun_prop

/-- Shared information `SI_MMI` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_sIMMI : Continuous (sIMMI (S := S) (Y := Y) (Z := Z)) := by
  rw [show sIMMI (S := S) (Y := Y) (Z := Z) =
    fun P ↦ min (miSY P) (miSZ P) from funext sIMMI_def]
  exact continuous_miSY.min continuous_miSZ

/-- Unique information `UI_MMI(S; Y \ Z)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIYMMI : Continuous (uIYMMI (S := S) (Y := Y) (Z := Z)) := by
  rw [show uIYMMI (S := S) (Y := Y) (Z := Z) =
    fun P ↦ miSY P - sIMMI P from funext uIYMMI_def]
  fun_prop

/-- Unique information `UI_MMI(S; Z \ Y)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIZMMI : Continuous (uIZMMI (S := S) (Y := Y) (Z := Z)) := by
  rw [show uIZMMI (S := S) (Y := Y) (Z := Z) =
    fun P ↦ miSZ P - sIMMI P from funext uIZMMI_def]
  fun_prop

/-- Complementary information `CI_MMI` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_cIMMI : Continuous (cIMMI (S := S) (Y := Y) (Z := Z)) := by
  rw [show cIMMI (S := S) (Y := Y) (Z := Z) =
    fun P ↦ miSYZ P - miSY P - miSZ P + sIMMI P from funext cIMMI_def]
  fun_prop

/-- The UI construction preserves continuity: if `δ_Y, δ_Z` are continuous, then
`UI_δ(S; Y \ Z)` is continuous. -/
theorem continuous_uiConstrY {δY δZ : PMF (S × Y × Z) → ℝ}
    (hY : Continuous δY) (hZ : Continuous δZ) : Continuous (uiConstrY δY δZ) := by
  rw [show uiConstrY δY δZ =
    fun P ↦ max (δY P) (δZ P + miSY P - miSZ P) from funext (uiConstrY_def δY δZ)]
  exact hY.max ((hZ.add continuous_miSY).sub continuous_miSZ)

/-- The UI construction preserves continuity for `UI_δ(S; Z \ Y)`. -/
theorem continuous_uiConstrZ {δY δZ : PMF (S × Y × Z) → ℝ}
    (hY : Continuous δY) (hZ : Continuous δZ) : Continuous (uiConstrZ δY δZ) := by
  rw [show uiConstrZ δY δZ =
    fun P ↦ max (δZ P) (δY P + miSZ P - miSY P) from funext (uiConstrZ_def δY δZ)]
  exact hZ.max ((hY.add continuous_miSZ).sub continuous_miSY)

/-- The UI construction preserves continuity for `SI_δ`. -/
theorem continuous_sIConstr {δY δZ : PMF (S × Y × Z) → ℝ}
    (hY : Continuous δY) (hZ : Continuous δZ) : Continuous (sIConstr δY δZ) := by
  rw [show sIConstr δY δZ =
    fun P ↦ min (miSY P - δY P) (miSZ P - δZ P) from funext (sIConstr_def δY δZ)]
  exact (continuous_miSY.sub hY).min (continuous_miSZ.sub hZ)

/-- The UI construction preserves continuity for `CI_δ`. -/
theorem continuous_cIConstr {δY δZ : PMF (S × Y × Z) → ℝ}
    (hY : Continuous δY) (hZ : Continuous δZ) : Continuous (cIConstr δY δZ) := by
  rw [show cIConstr δY δZ =
    fun P ↦ min (cmiSYZ P - δY P) (cmiSZY P - δZ P) from funext (cIConstr_def δY δZ)]
  exact (continuous_cmiSYZ.sub hY).min (continuous_cmiSZY.sub hZ)

/-- Conditional-independence coupling `P_{Y-S-Z}` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_condIndepTriple : Continuous (condIndepTriple (S := S) (Y := Y) (Z := Z)) := by
  refine continuous_iff_continuousAt.2 fun P₀ ↦ tendsto_iff_forall_prob_tendsto.2 fun ⟨s, y, z⟩ ↦ ?_
  simp_rw [prob_condIndepTriple]
  rcases (prob_nonneg (margS P₀) s).eq_or_lt with hs0 | hs_pos
  · have hs0' : prob (margS P₀) s = 0 := hs0.symm
    have hsy0 : prob (margSY P₀) (s, y) = 0 := by
      rw [← margSY_fst P₀] at hs0'
      exact prob_eq_zero_of_map_fst_eq_zero hs0' y
    rw [hs0', hsy0, zero_mul, zero_div, tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    have hbound : ∀ P : PMF (S × Y × Z),
        |prob (margSY P) (s, y) * prob (margSZ P) (s, z) / prob (margS P) s| ≤
          prob (margSZ P) (s, z) := fun P ↦ by
      have hnn : 0 ≤ prob (margSY P) (s, y) * prob (margSZ P) (s, z) / prob (margS P) s :=
        div_nonneg (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (prob_nonneg _ _)
      rw [abs_of_nonneg hnn]
      rcases (prob_nonneg (margS P) s).eq_or_lt with hsP0 | hsP_pos
      · rw [← hsP0, div_zero]
        exact prob_nonneg _ _
      · rw [div_le_iff₀ hsP_pos, mul_comm (prob (margSZ P) (s, z)) (prob (margS P) s)]
        exact mul_le_mul_of_nonneg_right (prob_margSY_le_margS P s y) (prob_nonneg _ _)
    have hsz0 : prob (margSZ P₀) (s, z) = 0 := by
      rw [← margSZ_fst P₀] at hs0'
      exact prob_eq_zero_of_map_fst_eq_zero hs0' z
    refine squeeze_zero (fun _ ↦ abs_nonneg _) hbound ?_
    have hcont_sz : ContinuousAt (fun P : PMF (S × Y × Z) ↦ prob (margSZ P) (s, z)) P₀ :=
      ((continuous_prob (s, z)).comp continuous_margSZ).continuousAt
    rwa [ContinuousAt, hsz0] at hcont_sz
  · have hs_ne : prob (margS P₀) s ≠ 0 := hs_pos.ne'
    exact (((continuous_prob (s, y)).comp continuous_margSY).continuousAt.mul
      ((continuous_prob (s, z)).comp continuous_margSZ).continuousAt).div
      ((continuous_prob s).comp continuous_margS).continuousAt hs_ne

private lemma mul_min_one_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min 1 (b / a) = min a b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [min_eq_left hb]
  · rcases le_total a b with hab | hba
    · have h1 : 1 ≤ b / a := (one_le_div ha_pos).2 hab
      rw [min_eq_left h1, min_eq_left hab, mul_one]
    · have h1 : b / a ≤ 1 := (div_le_one ha_pos).2 hba
      rw [min_eq_right h1, min_eq_right hba, mul_div_cancel₀ _ ha_pos.ne']

/-- Quantitative polytope transport on `Δ_P`: any `Q ∈ deltaSet P` can be transported to
`Q' ∈ deltaSet P'` with `‖Q' - Q‖₁ ≤ 2 ‖P' - P‖₁`. -/
theorem exists_mem_deltaSet_pmfL1Dist_le (P P' : PMF (S × Y × Z)) {Q : PMF (S × Y × Z)}
    (hQ : Q ∈ deltaSet P) :
    ∃ Q' ∈ deltaSet P', pmfL1Dist Q' Q ≤ 2 * pmfL1Dist P' P := by
  let q₁ : S × Y × Z → ℝ := fun x ↦
    prob Q x * min 1 (prob (margSY P') (x.1, x.2.1) / prob (margSY P) (x.1, x.2.1))
  have hq₁_nn : ∀ x, 0 ≤ q₁ x := fun x ↦
    mul_nonneg (prob_nonneg Q x)
      (le_min zero_le_one (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
  have hq₁_le : ∀ x, q₁ x ≤ prob Q x := fun x ↦
    mul_le_of_le_one_right (prob_nonneg Q x) (min_le_left _ _)
  have hq₁_sumZ : ∀ s y, ∑ z : Z, q₁ (s, y, z) =
      min (prob (margSY P) (s, y)) (prob (margSY P') (s, y)) := fun s y ↦ by
    dsimp only [q₁]
    rw [← Finset.sum_mul, ← prob_margSY Q s y, hQ.1]
    exact mul_min_one_div (prob_nonneg _ _) (prob_nonneg _ _)
  let r₁ : S × Z → ℝ := fun ⟨s, z⟩ ↦ ∑ y : Y, q₁ (s, y, z)
  have hr₁_nn : ∀ s z, 0 ≤ r₁ (s, z) := fun s z ↦ Finset.sum_nonneg fun y _ ↦ hq₁_nn (s, y, z)
  have hr₁_le : ∀ s z, r₁ (s, z) ≤ prob (margSZ P) (s, z) := fun s z ↦ by
    rw [← hQ.2, prob_margSZ]
    exact Finset.sum_le_sum fun y _ ↦ hq₁_le (s, y, z)
  let q₂ : S × Y × Z → ℝ := fun x ↦
    q₁ x * min 1 (prob (margSZ P') (x.1, x.2.2) / r₁ (x.1, x.2.2))
  have hq₂_nn : ∀ x, 0 ≤ q₂ x := fun x ↦
    mul_nonneg (hq₁_nn x) (le_min zero_le_one (div_nonneg (prob_nonneg _ _) (hr₁_nn x.1 x.2.2)))
  have hq₂_le_q₁ : ∀ x, q₂ x ≤ q₁ x := fun x ↦
    mul_le_of_le_one_right (hq₁_nn x) (min_le_left _ _)
  have hq₂_le_Q : ∀ x, q₂ x ≤ prob Q x := fun x ↦ (hq₂_le_q₁ x).trans (hq₁_le x)
  let rY : S × Y → ℝ := fun ⟨s, y⟩ ↦ ∑ z : Z, q₂ (s, y, z)
  let rZ : S × Z → ℝ := fun ⟨s, z⟩ ↦ ∑ y : Y, q₂ (s, y, z)
  have hrY_le : ∀ s y, rY (s, y) ≤ prob (margSY P') (s, y) := fun s y ↦ by
    calc rY (s, y) ≤ ∑ z : Z, q₁ (s, y, z) := Finset.sum_le_sum fun z _ ↦ hq₂_le_q₁ (s, y, z)
      _ = min (prob (margSY P) (s, y)) (prob (margSY P') (s, y)) := hq₁_sumZ s y
      _ ≤ prob (margSY P') (s, y) := min_le_right _ _
  have hrZ_eq : ∀ s z, rZ (s, z) = min (r₁ (s, z)) (prob (margSZ P') (s, z)) := fun s z ↦ by
    dsimp only [rZ, q₂]
    rw [← Finset.sum_mul]
    exact mul_min_one_div (hr₁_nn s z) (prob_nonneg _ _)
  have hrZ_le : ∀ s z, rZ (s, z) ≤ prob (margSZ P') (s, z) := fun s z ↦
    (hrZ_eq s z).le.trans (min_le_right _ _)
  let remY : S × Y → ℝ := fun ⟨s, y⟩ ↦ prob (margSY P') (s, y) - rY (s, y)
  let remZ : S × Z → ℝ := fun ⟨s, z⟩ ↦ prob (margSZ P') (s, z) - rZ (s, z)
  let rem : S → ℝ := fun s ↦ prob (margS P') s - ∑ y : Y, rY (s, y)
  have hremY_nn : ∀ s y, 0 ≤ remY (s, y) := fun s y ↦ sub_nonneg.2 (hrY_le s y)
  have hremZ_nn : ∀ s z, 0 ≤ remZ (s, z) := fun s z ↦ sub_nonneg.2 (hrZ_le s z)
  have hsum_remY : ∀ s, ∑ y : Y, remY (s, y) = rem s := fun s ↦ by
    dsimp only [remY, rem]
    rw [Finset.sum_sub_distrib, ← prob_map_fst (margSY P') s, margSY_fst P']
  have hsum_remZ : ∀ s, ∑ z : Z, remZ (s, z) = rem s := fun s ↦ by
    dsimp only [remZ, rem, rZ, rY]
    rw [Finset.sum_sub_distrib, ← prob_map_fst (margSZ P') s, margSZ_fst P', Finset.sum_comm]
  have hrem_nn : ∀ s, 0 ≤ rem s := fun s ↦ by
    rw [← hsum_remY s]
    exact Finset.sum_nonneg fun y _ ↦ hremY_nn s y
  let q' : S × Y × Z → ℝ := fun x ↦
    q₂ x + remY (x.1, x.2.1) * remZ (x.1, x.2.2) / rem x.1
  have hq'_nn : ∀ x, 0 ≤ q' x := fun x ↦
    add_nonneg (hq₂_nn x)
      (div_nonneg (mul_nonneg (hremY_nn x.1 x.2.1) (hremZ_nn x.1 x.2.2)) (hrem_nn x.1))
  have hq'_ge_q₂ : ∀ x, q₂ x ≤ q' x := fun x ↦
    le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (hremY_nn x.1 x.2.1) (hremZ_nn x.1 x.2.2)) (hrem_nn x.1))
  have hq'_sumZ : ∀ s y, ∑ z : Z, q' (s, y, z) = prob (margSY P') (s, y) := fun s y ↦ by
    dsimp only [q']
    rw [Finset.sum_add_distrib]
    have h1 : ∑ z : Z, q₂ (s, y, z) = rY (s, y) := rfl
    have h2 : ∑ z : Z, remY (s, y) * remZ (s, z) / rem s =
        remY (s, y) * (rem s / rem s) := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, hsum_remZ s, mul_div_assoc']
    rw [h1, h2]
    rcases (hrem_nn s).eq_or_lt with hrem0 | hrem_pos
    · have hremY0 : remY (s, y) = 0 := by
        have hle : remY (s, y) ≤ ∑ y' : Y, remY (s, y') :=
          Finset.single_le_sum (fun y' _ ↦ hremY_nn s y') (Finset.mem_univ y)
        rw [hsum_remY s, ← hrem0] at hle
        exact le_antisymm hle (hremY_nn s y)
      have hrY_eq : rY (s, y) = prob (margSY P') (s, y) := by
        dsimp only [remY] at hremY0; linarith
      simp [hremY0, hrY_eq]
    · rw [div_self hrem_pos.ne', mul_one]
      dsimp only [remY]
      ring
  have hq'_sumY : ∀ s z, ∑ y : Y, q' (s, y, z) = prob (margSZ P') (s, z) := fun s z ↦ by
    dsimp only [q']
    rw [Finset.sum_add_distrib]
    have h1 : ∑ y : Y, q₂ (s, y, z) = rZ (s, z) := rfl
    have h2 : ∑ y : Y, remY (s, y) * remZ (s, z) / rem s =
        (rem s / rem s) * remZ (s, z) := by
      simp_rw [← Finset.sum_div, ← Finset.sum_mul, hsum_remY s, mul_div_right_comm]
    rw [h1, h2]
    rcases (hrem_nn s).eq_or_lt with hrem0 | hrem_pos
    · have hremZ0 : remZ (s, z) = 0 := by
        have hle : remZ (s, z) ≤ ∑ z' : Z, remZ (s, z') :=
          Finset.single_le_sum (fun z' _ ↦ hremZ_nn s z') (Finset.mem_univ z)
        rw [hsum_remZ s, ← hrem0] at hle
        exact le_antisymm hle (hremZ_nn s z)
      have hrZ_eq : rZ (s, z) = prob (margSZ P') (s, z) := by
        dsimp only [remZ] at hremZ0; linarith
      simp [hremZ0, hrZ_eq]
    · rw [div_self hrem_pos.ne', one_mul]
      dsimp only [remZ]
      ring
  have hq'_sum1 : ∑ x : S × Y × Z, q' x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hq'_sumZ]
    rw [← Fintype.sum_prod_type]
    exact sum_prob_eq_one (margSY P')
  let Q' : PMF (S × Y × Z) := pmfOfReal q' hq'_nn hq'_sum1
  have hQ'_mem : Q' ∈ deltaSet P' := by
    refine ⟨pmf_ext_prob fun ⟨s, y⟩ ↦ ?_, pmf_ext_prob fun ⟨s, z⟩ ↦ ?_⟩
    · rw [prob_margSY Q' s y]
      dsimp only [Q']
      simp_rw [prob_pmfOfReal]
      exact hq'_sumZ s y
    · rw [prob_margSZ Q' s z]
      dsimp only [Q']
      simp_rw [prob_pmfOfReal]
      exact hq'_sumY s z
  have hdrop1 : ∑ x : S × Y × Z, (prob Q x - q₁ x) ≤ (1 / 2 : ℝ) * pmfL1Dist P' P := by
    have hsum1 : ∑ x : S × Y × Z, (prob Q x - q₁ x) =
        ∑ p : S × Y, (prob (margSY P) p - min (prob (margSY P) p) (prob (margSY P') p)) := by
      rw [Fintype.sum_prod_type (f := fun x : S × Y × Z ↦ prob Q x - q₁ x),
        Fintype.sum_prod_type (f := fun p : S × Y ↦
          prob (margSY P) p - min (prob (margSY P) p) (prob (margSY P') p))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type (f := fun yz : Y × Z ↦ prob Q (s, yz.1, yz.2) - q₁ (s, yz.1, yz.2))]
      dsimp only
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_sub_distrib, ← prob_margSY Q s y, hQ.1, hq₁_sumZ s y]
    have hpt : ∀ a b : ℝ, a - min a b = (1 / 2 : ℝ) * (|b - a| - (b - a)) := fun a b ↦ by
      rcases le_total a b with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    rw [hsum1]
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_prob_eq_one, sum_prob_eq_one, sub_self, sub_zero, ← pmfL1Dist_def]
    exact mul_le_mul_of_nonneg_left (pmfL1Dist_map_le P' P (fun x ↦ (x.1, x.2.1))) (by norm_num)
  have hdrop2 : ∑ x : S × Y × Z, (q₁ x - q₂ x) ≤ (1 / 2 : ℝ) * pmfL1Dist P' P := by
    have hsum2 : ∑ x : S × Y × Z, (q₁ x - q₂ x) =
        ∑ p : S × Z, (r₁ p - min (r₁ p) (prob (margSZ P') p)) := by
      rw [Fintype.sum_prod_type (f := fun x : S × Y × Z ↦ q₁ x - q₂ x),
        Fintype.sum_prod_type (f := fun p : S × Z ↦ r₁ p - min (r₁ p) (prob (margSZ P') p))]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type (f := fun yz : Y × Z ↦ q₁ (s, yz.1, yz.2) - q₂ (s, yz.1, yz.2)),
        Finset.sum_comm]
      dsimp only
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) rfl (hrZ_eq s z)
    have hle_pt : ∀ p : S × Z, r₁ p - min (r₁ p) (prob (margSZ P') p) ≤
        prob (margSZ P) p - min (prob (margSZ P) p) (prob (margSZ P') p) := fun ⟨s, z⟩ ↦ by
      have hr := hr₁_le s z
      rcases le_total (prob (margSZ P) (s, z)) (prob (margSZ P') (s, z)) with h | h
      · rw [min_eq_left (hr.trans h), min_eq_left h, sub_self, sub_self]
      · rw [min_eq_right h]
        rcases le_total (r₁ (s, z)) (prob (margSZ P') (s, z)) with hr' | hr'
        · rw [min_eq_left hr', sub_self]
          exact sub_nonneg.2 h
        · rw [min_eq_right hr']
          exact sub_le_sub_right hr _
    have hpt : ∀ a b : ℝ, a - min a b = (1 / 2 : ℝ) * (|b - a| - (b - a)) := fun a b ↦ by
      rcases le_total a b with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    calc ∑ x : S × Y × Z, (q₁ x - q₂ x)
        = ∑ p : S × Z, (r₁ p - min (r₁ p) (prob (margSZ P') p)) := hsum2
      _ ≤ ∑ p : S × Z, (prob (margSZ P) p - min (prob (margSZ P) p) (prob (margSZ P') p)) :=
          Finset.sum_le_sum fun p _ ↦ hle_pt p
      _ = (1 / 2 : ℝ) * pmfL1Dist (margSZ P') (margSZ P) := by
          simp_rw [hpt]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            sum_prob_eq_one, sum_prob_eq_one, sub_self, sub_zero, ← pmfL1Dist_def]
      _ ≤ (1 / 2 : ℝ) * pmfL1Dist P' P :=
          mul_le_mul_of_nonneg_left (pmfL1Dist_map_le P' P (fun x ↦ (x.1, x.2.2))) (by norm_num)
  have hdrop_tot : ∑ x : S × Y × Z, (prob Q x - q₂ x) ≤ pmfL1Dist P' P := by
    have hsplit : ∑ x : S × Y × Z, (prob Q x - q₂ x) =
        ∑ x : S × Y × Z, (prob Q x - q₁ x) + ∑ x : S × Y × Z, (q₁ x - q₂ x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    linarith
  have hdist : pmfL1Dist Q' Q ≤ 2 * pmfL1Dist P' P := by
    rw [pmfL1Dist_def]
    have hterm : ∀ x : S × Y × Z, |prob Q' x - prob Q x| ≤ (prob Q x - q₂ x) + (q' x - q₂ x) :=
      fun x ↦ by
        rw [prob_pmfOfReal]
        have h1 : 0 ≤ prob Q x - q₂ x := sub_nonneg.2 (hq₂_le_Q x)
        have h2 : 0 ≤ q' x - q₂ x := sub_nonneg.2 (hq'_ge_q₂ x)
        rw [show q' x - prob Q x = (q' x - q₂ x) - (prob Q x - q₂ x) by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h2, abs_of_nonneg h1]; ring)
    have hsum_add : ∑ x : S × Y × Z, (q' x - q₂ x) = ∑ x : S × Y × Z, (prob Q x - q₂ x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq'_sum1, sum_prob_eq_one Q]
    calc ∑ x : S × Y × Z, |prob Q' x - prob Q x|
        ≤ ∑ x : S × Y × Z, ((prob Q x - q₂ x) + (q' x - q₂ x)) :=
          Finset.sum_le_sum fun x _ ↦ hterm x
      _ = 2 * ∑ x : S × Y × Z, (prob Q x - q₂ x) := by
          rw [Finset.sum_add_distrib, hsum_add, two_mul]
      _ ≤ 2 * pmfL1Dist P' P := by linarith
  exact ⟨Q', hQ'_mem, hdist⟩

/-- Unique information `UI_BROJA(S; Y \ Z)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIYBROJA : Continuous (uIYBROJA (S := S) (Y := Y) (Z := Z)) := by
  have hunif : UniformContinuous (cmiSYZ (S := S) (Y := Y) (Z := Z)) :=
    CompactSpace.uniformContinuous_of_continuous continuous_cmiSYZ
  rw [Metric.continuous_iff]
  intro P η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.1 hunif η hη
  refine ⟨δ / 2, half_pos hδ_pos, fun P' hPP' ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : uIYBROJA P' - uIYBROJA P < η := by
    obtain ⟨Q, hQmem, hQeq⟩ := exists_isMin_uIYBROJA P
    obtain ⟨Q', hQ'mem, hQ'dist⟩ := exists_mem_deltaSet_pmfL1Dist_le P P' hQmem
    have hlt : dist Q' Q < δ := by
      rw [dist_pmf_eq]
      rw [dist_pmf_eq] at hPP'
      linarith
    have hcmi : |cmiSYZ Q' - cmiSYZ Q| < η := hδ hlt
    have hle : uIYBROJA P' ≤ cmiSYZ Q' := uIYBROJA_le_cmiSYZ_of_mem hQ'mem
    linarith [(abs_lt.1 hcmi).2]
  have h2 : uIYBROJA P - uIYBROJA P' < η := by
    obtain ⟨Q', hQ'mem, hQ'eq⟩ := exists_isMin_uIYBROJA P'
    obtain ⟨Q, hQmem, hQdist⟩ := exists_mem_deltaSet_pmfL1Dist_le P' P hQ'mem
    have hlt : dist Q Q' < δ := by
      rw [dist_pmf_eq]
      rw [dist_comm, dist_pmf_eq] at hPP'
      linarith
    have hcmi : |cmiSYZ Q - cmiSYZ Q'| < η := hδ hlt
    have hle : uIYBROJA P ≤ cmiSYZ Q := uIYBROJA_le_cmiSYZ_of_mem hQmem
    linarith [(abs_lt.1 hcmi).2]
  exact ⟨h1, h2⟩

/-- Unique information `UI_BROJA(S; Z \ Y)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIZBROJA : Continuous (uIZBROJA (S := S) (Y := Y) (Z := Z)) := by
  rw [show uIZBROJA (S := S) (Y := Y) (Z := Z) =
    fun P ↦ uIYBROJA (swapYZ P) from funext uIZBROJA_def]
  fun_prop

/-- Shared information `SI_BROJA` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_sIBROJA : Continuous (sIBROJA (S := S) (Y := Y) (Z := Z)) := by
  rw [show sIBROJA (S := S) (Y := Y) (Z := Z) =
    fun P ↦ miSY P - uIYBROJA P from funext sIBROJA_def]
  fun_prop

/-- Complementary information `CI_BROJA` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_cIBROJA : Continuous (cIBROJA (S := S) (Y := Y) (Z := Z)) := by
  rw [show cIBROJA (S := S) (Y := Y) (Z := Z) =
    fun P ↦ cmiSYZ P - uIYBROJA P from funext cIBROJA_def]
  fun_prop

end PositiveContinuity

end Papers.arxiv_2204_10982
