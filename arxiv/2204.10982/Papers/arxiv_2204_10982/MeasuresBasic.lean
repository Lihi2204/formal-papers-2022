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

public import Papers.arxiv_2204_10982.Framework

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Basic Bivariate Decompositions: $I_{\min}$, $I_{\MMI}$, and the UI Construction

Formalizes the foundational bivariate partial information decompositions from Section 2 of
`arXiv:2204.10982v2`:

- **Specific information and $I_{\min}$**: `specificInfoSY`, `specificInfoSZ`,
  `sIMin`, `uIYMin`, `uIZMin`, `cIMin`, `pidMin`, `isNonnegBivariatePID_min`.
- **Minimum mutual information $I_{\MMI}$**: `sIMMI`, `uIYMMI`, `uIZMMI`,
  `cIMMI`, `pidMMI`, `isNonnegBivariatePID_mmi`, `sI_le_sIMMI_of_isNonnegBivariatePID`.
- **The UI construction** (, Lemma 1 ):
  `uiConstrY`, `uiConstrZ`, `sIConstr`, `cIConstr`, `pidConstr`, `isNonnegBivariatePID_uiConstr`,
  `uiConstr_minimal`.

## Source correspondence

- `CAD-PID.tex` (Section 2: $I_{\min}$, $I_{\MMI}$, and Lemma 1
  ).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section SpecificAndMin

section

variable {S Y Z : Type*}

/-- Specific information `I(S = s; Y) = ∑ y, P(y | s) log(P(s, y) / (P(s) P(y)))`. -/
def specificInfoSY [Fintype Y] (P : PMF (S × Y × Z)) (s : S) : ℝ :=
  ∑ y : Y, (prob (margSY P) (s, y) / prob (margS P) s) *
    Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y))

lemma specificInfoSY_def [Fintype Y] (P : PMF (S × Y × Z)) (s : S) :
    specificInfoSY P s = ∑ y : Y, (prob (margSY P) (s, y) / prob (margS P) s) *
      Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := rfl

/-- Specific information `I(S = s; Z)` of outcome `S = s` about `Z`. -/
def specificInfoSZ [Fintype Z] (P : PMF (S × Y × Z)) (s : S) : ℝ :=
  specificInfoSY (swapYZ P) s

lemma specificInfoSZ_def [Fintype Z] (P : PMF (S × Y × Z)) (s : S) :
    specificInfoSZ P s = specificInfoSY (swapYZ P) s := rfl

@[simp]
lemma specificInfoSY_swapYZ [Fintype Z] (P : PMF (S × Y × Z)) (s : S) :
    specificInfoSY (swapYZ P) s = specificInfoSZ P s := rfl

@[simp]
lemma specificInfoSZ_swapYZ [Fintype Y] (P : PMF (S × Y × Z)) (s : S) :
    specificInfoSZ (swapYZ P) s = specificInfoSY P s := by
  rw [specificInfoSZ_def, swapYZ_swapYZ]

lemma specificInfoSY_eq_conditional [Finite S] [Fintype Y]
    (P : PMF (S × Y × Z)) (s : S) :
    specificInfoSY P s = ∑ y : Y,
      if prob (margS P) s = 0 ∨ prob (margY P) y = 0 then 0 else
        (prob (margSY P) (s, y) / prob (margS P) s) *
          Real.log ((prob (margSY P) (s, y) / prob (margY P) y) / prob (margS P) s) := by
  rw [specificInfoSY_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with h0
  · rcases h0 with hs0 | hy0
    · have hsy0 : prob (margSY P) (s, y) = 0 := by
        rw [← margSY_fst P] at hs0
        exact prob_eq_zero_of_map_fst_eq_zero hs0 y
      simp [hs0, hsy0]
    · have hsy0 : prob (margSY P) (s, y) = 0 := by
        rw [← margSY_snd P] at hy0
        exact prob_eq_zero_of_map_snd_eq_zero hy0 s
      simp [hy0, hsy0]
  · push Not at h0
    rw [div_div, mul_comm (prob (margY P) y) (prob (margS P) s)]

lemma specificInfoSY_nonneg [Finite S] [Fintype Y]
    (P : PMF (S × Y × Z)) (s : S) : 0 ≤ specificInfoSY P s := by
  classical
  rw [specificInfoSY_def]
  by_cases hs : prob (margS P) s = 0
  · refine Finset.sum_nonneg fun y _ ↦ ?_
    simp [hs]
  · have hs_pos : 0 < prob (margS P) s := lt_of_le_of_ne (prob_nonneg _ s) (Ne.symm hs)
    let fY : Finset Y := Finset.univ.filter fun y : Y ↦ 0 < prob (margY P) y
    have hsum_y : ∑ y ∈ fY, prob (margY P) y = 1 := by
      rw [← sum_prob_eq_one (margY P)]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt] at hy
      exact le_antisymm (hy (Finset.mem_univ y)) (prob_nonneg _ y)
    have hsum_cond : ∑ y ∈ fY, prob (margSY P) (s, y) / prob (margS P) s = 1 := by
      rw [← Finset.sum_div, div_eq_one_iff_eq hs]
      have htot : ∑ y : Y, prob (margSY P) (s, y) = prob (margS P) s := by
        rw [← margSY_fst P, prob_map_fst]
      rw [← htot]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      rw [Finset.mem_filter, not_and, not_lt] at hy
      have hy0 : prob (margY P) y = 0 := le_antisymm (hy (Finset.mem_univ y)) (prob_nonneg _ y)
      rw [← margSY_snd P] at hy0
      exact prob_eq_zero_of_map_snd_eq_zero hy0 s
    have hfY_ne : fY.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      simp [hem] at hsum_y
    have hls := sum_mul_log_div_le (s := fY)
      (a := fun y ↦ prob (margSY P) (s, y) / prob (margS P) s)
      (b := prob (margY P)) hfY_ne
      (fun y _ ↦ div_nonneg (prob_nonneg _ _) hs_pos.le)
      (fun y hy ↦ (Finset.mem_filter.1 hy).2)
    rw [hsum_cond, hsum_y, div_one, Real.log_one, mul_zero] at hls
    refine hls.trans_eq ?_
    calc ∑ y ∈ fY, (prob (margSY P) (s, y) / prob (margS P) s) *
            Real.log ((prob (margSY P) (s, y) / prob (margS P) s) / prob (margY P) y)
        = ∑ y ∈ fY, (prob (margSY P) (s, y) / prob (margS P) s) *
            Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [div_div]
      _ = ∑ y : Y, (prob (margSY P) (s, y) / prob (margS P) s) *
            Real.log (prob (margSY P) (s, y) / (prob (margS P) s * prob (margY P) y)) := by
              refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
              rw [Finset.mem_filter, not_and, not_lt] at hy
              have hy0 : prob (margY P) y = 0 :=
                le_antisymm (hy (Finset.mem_univ y)) (prob_nonneg _ y)
              rw [← margSY_snd P] at hy0
              simp [prob_eq_zero_of_map_snd_eq_zero hy0 s]

lemma specificInfoSZ_nonneg [Finite S] [Fintype Z]
    (P : PMF (S × Y × Z)) (s : S) : 0 ≤ specificInfoSZ P s :=
  specificInfoSY_nonneg (swapYZ P) s

lemma prob_mul_specificInfoSY_eq [Finite S] [Fintype Y]
    (P : PMF (S × Y × Z)) (s : S) :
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

lemma sum_prob_mul_specificInfoSY [Fintype S] [Fintype Y] [Finite Z] (P : PMF (S × Y × Z)) :
    ∑ s : S, prob (margS P) s * specificInfoSY P s = miSY P := by
  let _ : Fintype Z := Fintype.ofFinite Z
  simp_rw [prob_mul_specificInfoSY_eq]
  rw [miSY_def, mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [margSY_fst, margSY_snd]

lemma sum_prob_mul_specificInfoSZ [Fintype S] [Finite Y] [Fintype Z] (P : PMF (S × Y × Z)) :
    ∑ s : S, prob (margS P) s * specificInfoSZ P s = miSZ P := by
  simpa using sum_prob_mul_specificInfoSY (swapYZ P)

private lemma prob_mul_specificInfoSY_le_joint [Finite S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (s : S) :
    prob (margS P) s * specificInfoSY P s ≤
      ∑ y : Y, ∑ z : Z, prob P (s, y, z) *
        Real.log (prob P (s, y, z) / (prob (margS P) s * prob (margYZ P) (y, z))) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [prob_mul_specificInfoSY_eq]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  let fZ : Finset Z := Finset.univ.filter fun z : Z ↦ 0 < prob (margS P) s * prob (margYZ P) (y, z)
  have hsum_num : ∑ z ∈ fZ, prob P (s, y, z) = prob (margSY P) (s, y) := by
    rw [prob_margSY]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at hz
    have hmul0 : prob (margS P) s * prob (margYZ P) (y, z) = 0 :=
      le_antisymm (hz (Finset.mem_univ z)) (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    rcases mul_eq_zero.1 hmul0 with hs0 | hyz0
    · have hsy0 : prob (margSY P) (s, y) = 0 := by
        rw [← margSY_fst P] at hs0
        exact prob_eq_zero_of_map_fst_eq_zero hs0 y
      rw [prob_margSY] at hsy0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ prob_nonneg P (s, y, z')).1 hsy0 z
        (Finset.mem_univ z)
    · rw [prob_margYZ] at hyz0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ prob_nonneg P (s', y, z)).1 hyz0 s
        (Finset.mem_univ s)
  have hsum_den : ∑ z ∈ fZ, prob (margS P) s * prob (margYZ P) (y, z) =
      prob (margS P) s * prob (margY P) y := by
    have htot : ∑ z : Z, prob (margS P) s * prob (margYZ P) (y, z) =
        prob (margS P) s * prob (margY P) y := by
      rw [← Finset.mul_sum, ← prob_map_fst (margYZ P) y, margYZ_fst P]
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at hz
    exact le_antisymm (hz (Finset.mem_univ z)) (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
  by_cases hfZ : fZ.Nonempty
  · have hls := sum_mul_log_div_le (s := fZ)
      (a := fun z ↦ prob P (s, y, z))
      (b := fun z ↦ prob (margS P) s * prob (margYZ P) (y, z)) hfZ
      (fun z _ ↦ prob_nonneg P (s, y, z))
      (fun z hz ↦ (Finset.mem_filter.1 hz).2)
    rw [hsum_num, hsum_den] at hls
    refine hls.trans_eq ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    rw [Finset.mem_filter, not_and, not_lt] at hz
    have hmul0 : prob (margS P) s * prob (margYZ P) (y, z) = 0 :=
      le_antisymm (hz (Finset.mem_univ z)) (mul_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    rcases mul_eq_zero.1 hmul0 with hs0 | hyz0
    · have hsy0 : prob (margSY P) (s, y) = 0 := by
        rw [← margSY_fst P] at hs0
        exact prob_eq_zero_of_map_fst_eq_zero hs0 y
      rw [prob_margSY] at hsy0
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ prob_nonneg P (s, y, z')).1 hsy0 z
        (Finset.mem_univ z)
      simp [hp0]
    · rw [prob_margYZ] at hyz0
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ prob_nonneg P (s', y, z)).1 hyz0 s
        (Finset.mem_univ s)
      simp [hp0]
  · rw [Finset.not_nonempty_iff_eq_empty] at hfZ
    have hsy0 : prob (margSY P) (s, y) = 0 := by simpa [hfZ] using hsum_num.symm
    rw [hsy0, zero_mul]
    refine Finset.sum_nonneg fun z _ ↦ ?_
    have hp0 : prob P (s, y, z) = 0 := by
      rw [prob_margSY] at hsy0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ prob_nonneg P (s, y, z')).1 hsy0 z
        (Finset.mem_univ z)
    simp [hp0]

end

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Shared information `SI_min(S; Y, Z)` of Williams and Beer. -/
def sIMin (P : PMF (S × Y × Z)) : ℝ :=
  ∑ s : S, prob (margS P) s * min (specificInfoSY P s) (specificInfoSZ P s)

lemma sIMin_def (P : PMF (S × Y × Z)) :
    sIMin P = ∑ s : S, prob (margS P) s * min (specificInfoSY P s) (specificInfoSZ P s) := rfl

/-- Unique information `UI_min(S; Y \ Z) = I(S; Y) - SI_min(S; Y, Z)`. -/
def uIYMin (P : PMF (S × Y × Z)) : ℝ := miSY P - sIMin P

lemma uIYMin_def (P : PMF (S × Y × Z)) : uIYMin P = miSY P - sIMin P := rfl

/-- Unique information `UI_min(S; Z \ Y) = I(S; Z) - SI_min(S; Y, Z)`. -/
def uIZMin (P : PMF (S × Y × Z)) : ℝ := miSZ P - sIMin P

lemma uIZMin_def (P : PMF (S × Y × Z)) : uIZMin P = miSZ P - sIMin P := rfl

/-- Complementary (synergistic) information `CI_min(S; Y, Z)` for `I_min`. -/
def cIMin (P : PMF (S × Y × Z)) : ℝ := miSYZ P - miSY P - miSZ P + sIMin P

lemma cIMin_def (P : PMF (S × Y × Z)) :
    cIMin P = miSYZ P - miSY P - miSZ P + sIMin P := rfl

end

/-- Bundled Williams–Beer `I_min` bivariate information decomposition. -/
def pidMin (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sIMin
  cI := cIMin
  uIY := uIYMin
  uIZ := uIZMin

@[simp] lemma pidMin_sI (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMin S Y Z).sI = sIMin := rfl
@[simp] lemma pidMin_cI (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMin S Y Z).cI = cIMin := rfl
@[simp] lemma pidMin_uIY (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMin S Y Z).uIY = uIYMin := rfl
@[simp] lemma pidMin_uIZ (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMin S Y Z).uIZ = uIZMin := rfl

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[simp]
lemma sIMin_swapYZ (P : PMF (S × Y × Z)) : sIMin (swapYZ P) = sIMin P := by
  rw [sIMin_def, sIMin_def, margS_swapYZ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [specificInfoSY_swapYZ, specificInfoSZ_swapYZ, min_comm]

@[simp]
lemma uIYMin_swapYZ (P : PMF (S × Y × Z)) : uIYMin (swapYZ P) = uIZMin P := by
  rw [uIYMin_def, uIZMin_def, miSY_swapYZ, sIMin_swapYZ]

@[simp]
lemma uIZMin_swapYZ (P : PMF (S × Y × Z)) : uIZMin (swapYZ P) = uIYMin P := by
  rw [uIZMin_def, uIYMin_def, miSZ_swapYZ, sIMin_swapYZ]

@[simp]
lemma cIMin_swapYZ (P : PMF (S × Y × Z)) : cIMin (swapYZ P) = cIMin P := by
  rw [cIMin_def, cIMin_def, miSYZ_swapYZ, miSY_swapYZ, miSZ_swapYZ, sIMin_swapYZ]
  ring

lemma sIMin_nonneg (P : PMF (S × Y × Z)) : 0 ≤ sIMin P := by
  rw [sIMin_def]
  exact Finset.sum_nonneg fun s _ ↦
    mul_nonneg (prob_nonneg _ s) (le_min (specificInfoSY_nonneg P s) (specificInfoSZ_nonneg P s))

lemma uIYMin_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIYMin P := by
  rw [uIYMin_def, ← sum_prob_mul_specificInfoSY P, sIMin_def, sub_nonneg]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (min_le_left _ _) (prob_nonneg _ s)

lemma uIZMin_nonneg (P : PMF (S × Y × Z)) : 0 ≤ uIZMin P := by
  rw [← uIYMin_swapYZ]
  exact uIYMin_nonneg (swapYZ P)

lemma cIMin_nonneg (P : PMF (S × Y × Z)) : 0 ≤ cIMin P := by
  have hmax : ∀ s : S, prob (margS P) s * specificInfoSY P s +
      prob (margS P) s * specificInfoSZ P s -
      prob (margS P) s * min (specificInfoSY P s) (specificInfoSZ P s) ≤
      ∑ y : Y, ∑ z : Z, prob P (s, y, z) *
        Real.log (prob P (s, y, z) / (prob (margS P) s * prob (margYZ P) (y, z))) := by
    intro s
    have h1 := prob_mul_specificInfoSY_le_joint P s
    have h2 : prob (margS P) s * specificInfoSZ P s ≤
        ∑ y : Y, ∑ z : Z, prob P (s, y, z) *
          Real.log (prob P (s, y, z) / (prob (margS P) s * prob (margYZ P) (y, z))) := by
      have hswap := prob_mul_specificInfoSY_le_joint (swapYZ P) s
      rw [margS_swapYZ, specificInfoSY_swapYZ] at hswap
      refine hswap.trans_eq ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      rw [prob_swapYZ]
      congr 2
      have hyz : prob (margYZ (swapYZ P)) (z, y) = prob (margYZ P) (y, z) := by
        rw [prob_margYZ, prob_margYZ]
        exact Finset.sum_congr rfl fun s' _ ↦ prob_swapYZ P s' z y
      rw [hyz]
    rcases le_total (specificInfoSY P s) (specificInfoSZ P s) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hmax s
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_prob_mul_specificInfoSY,
    sum_prob_mul_specificInfoSZ, ← sIMin_def] at hsum
  have hjoint : ∑ s : S, ∑ y : Y, ∑ z : Z, prob P (s, y, z) *
      Real.log (prob P (s, y, z) / (prob (margS P) s * prob (margYZ P) (y, z))) = miSYZ P := by
    rw [miSYZ_def, mutualInfo_eq_klDiv_prod, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ rfl
  rw [hjoint] at hsum
  rw [cIMin_def]
  linarith

end

/-- The Williams–Beer decomposition `I_min` forms a valid nonnegative bivariate PID. -/
theorem isNonnegBivariatePID_min (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsNonnegBivariatePID S Y Z sIMin cIMin uIYMin uIZMin := by
  refine ⟨isBivariatePID_of_sI sIMin, fun P ↦ ⟨sIMin_nonneg P, cIMin_nonneg P,
    uIYMin_nonneg P, uIZMin_nonneg P⟩⟩

end SpecificAndMin

section MinimumMutualInfo

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Minimum mutual information `SI_MMI(S; Y, Z) = min(I(S; Y), I(S; Z))`. -/
def sIMMI (P : PMF (S × Y × Z)) : ℝ := min (miSY P) (miSZ P)

lemma sIMMI_def (P : PMF (S × Y × Z)) : sIMMI P = min (miSY P) (miSZ P) := rfl

/-- Unique information `UI_MMI(S; Y \ Z) = I(S; Y) - SI_MMI(S; Y, Z)`. -/
def uIYMMI (P : PMF (S × Y × Z)) : ℝ := miSY P - sIMMI P

lemma uIYMMI_def (P : PMF (S × Y × Z)) : uIYMMI P = miSY P - sIMMI P := rfl

/-- Unique information `UI_MMI(S; Z \ Y) = I(S; Z) - SI_MMI(S; Y, Z)`. -/
def uIZMMI (P : PMF (S × Y × Z)) : ℝ := miSZ P - sIMMI P

lemma uIZMMI_def (P : PMF (S × Y × Z)) : uIZMMI P = miSZ P - sIMMI P := rfl

/-- Complementary information `CI_MMI(S; Y, Z)` for `I_MMI`. -/
def cIMMI (P : PMF (S × Y × Z)) : ℝ := miSYZ P - miSY P - miSZ P + sIMMI P

lemma cIMMI_def (P : PMF (S × Y × Z)) :
    cIMMI P = miSYZ P - miSY P - miSZ P + sIMMI P := rfl

end

/-- Bundled minimum mutual information (`I_MMI`) bivariate decomposition. -/
def pidMMI (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] : BivariatePID S Y Z where
  sI := sIMMI
  cI := cIMMI
  uIY := uIYMMI
  uIZ := uIZMMI

@[simp] lemma pidMMI_sI (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMMI S Y Z).sI = sIMMI := rfl
@[simp] lemma pidMMI_cI (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMMI S Y Z).cI = cIMMI := rfl
@[simp] lemma pidMMI_uIY (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMMI S Y Z).uIY = uIYMMI := rfl
@[simp] lemma pidMMI_uIZ (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    (pidMMI S Y Z).uIZ = uIZMMI := rfl

section

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[simp]
lemma sIMMI_swapYZ (P : PMF (S × Y × Z)) : sIMMI (swapYZ P) = sIMMI P := by
  rw [sIMMI_def, sIMMI_def, miSY_swapYZ, miSZ_swapYZ, min_comm]

@[simp]
lemma uIYMMI_swapYZ (P : PMF (S × Y × Z)) : uIYMMI (swapYZ P) = uIZMMI P := by
  rw [uIYMMI_def, uIZMMI_def, miSY_swapYZ, sIMMI_swapYZ]

@[simp]
lemma uIZMMI_swapYZ (P : PMF (S × Y × Z)) : uIZMMI (swapYZ P) = uIYMMI P := by
  rw [uIZMMI_def, uIYMMI_def, miSZ_swapYZ, sIMMI_swapYZ]

@[simp]
lemma cIMMI_swapYZ (P : PMF (S × Y × Z)) : cIMMI (swapYZ P) = cIMMI P := by
  rw [cIMMI_def, cIMMI_def, miSYZ_swapYZ, miSY_swapYZ, miSZ_swapYZ, sIMMI_swapYZ]
  ring

end

/-- The minimum mutual information decomposition `I_MMI` forms a nonnegative bivariate PID. -/
theorem isNonnegBivariatePID_mmi (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    IsNonnegBivariatePID S Y Z sIMMI cIMMI uIYMMI uIZMMI := by
  refine ⟨isBivariatePID_of_sI sIMMI, fun P ↦ ?_⟩
  rw [cIMMI_def, uIYMMI_def, uIZMMI_def, sIMMI_def]
  have h1 := miSY_nonneg P
  have h2 := miSZ_nonneg P
  have h3 := miSY_le_miSYZ P
  have h4 := miSZ_le_miSYZ P
  rcases le_total (miSY P) (miSZ P) with h | h
  · rw [min_eq_left h]
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rw [min_eq_right h]
    exact ⟨h2, by linarith, by linarith, by linarith⟩

/-- Any nonnegative bivariate PID has shared information bounded above by `SI_MMI`. -/
theorem sI_le_sIMMI_of_isNonnegBivariatePID
    {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {sI cI uIY uIZ : PMF (S × Y × Z) → ℝ}
    (hpid : IsNonnegBivariatePID S Y Z sI cI uIY uIZ) (P : PMF (S × Y × Z)) :
    sI P ≤ sIMMI P :=
  (sI_le_min_of_isNonnegBivariatePID hpid P).trans_eq (sIMMI_def P).symm

end MinimumMutualInfo

section UIConstruction

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Unique information `UI_δ(S; Y \ Z) = max(δ_Y, δ_Z + I(S; Y) - I(S; Z))` in the UI
construction. -/
def uiConstrY (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) : ℝ :=
  max (δY P) (δZ P + miSY P - miSZ P)

lemma uiConstrY_def (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) :
    uiConstrY δY δZ P = max (δY P) (δZ P + miSY P - miSZ P) := rfl

/-- Unique information `UI_δ(S; Z \ Y) = max(δ_Z, δ_Y + I(S; Z) - I(S; Y))` in the UI
construction. -/
def uiConstrZ (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) : ℝ :=
  max (δZ P) (δY P + miSZ P - miSY P)

lemma uiConstrZ_def (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) :
    uiConstrZ δY δZ P = max (δZ P) (δY P + miSZ P - miSY P) := rfl

/-- Shared information `SI_δ(S; Y, Z) = min(I(S; Y) - δ_Y, I(S; Z) - δ_Z)` in the UI
construction. -/
def sIConstr (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) : ℝ :=
  min (miSY P - δY P) (miSZ P - δZ P)

lemma sIConstr_def (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) :
    sIConstr δY δZ P = min (miSY P - δY P) (miSZ P - δZ P) := rfl

/-- Complementary information `CI_δ(S; Y, Z) = min(I(S; Y | Z) - δ_Y, I(S; Z | Y) - δ_Z)` in the
UI construction. -/
def cIConstr (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) : ℝ :=
  min (cmiSYZ P - δY P) (cmiSZY P - δZ P)

lemma cIConstr_def (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) :
    cIConstr δY δZ P = min (cmiSYZ P - δY P) (cmiSZY P - δZ P) := rfl

/-- Bundled bivariate PID returned by the UI construction. -/
def pidConstr (δY δZ : PMF (S × Y × Z) → ℝ) : BivariatePID S Y Z where
  sI := sIConstr δY δZ
  cI := cIConstr δY δZ
  uIY := uiConstrY δY δZ
  uIZ := uiConstrZ δY δZ

@[simp] lemma pidConstr_sI (δY δZ : PMF (S × Y × Z) → ℝ) :
    (pidConstr δY δZ).sI = sIConstr δY δZ := rfl
@[simp] lemma pidConstr_cI (δY δZ : PMF (S × Y × Z) → ℝ) :
    (pidConstr δY δZ).cI = cIConstr δY δZ := rfl
@[simp] lemma pidConstr_uIY (δY δZ : PMF (S × Y × Z) → ℝ) :
    (pidConstr δY δZ).uIY = uiConstrY δY δZ := rfl
@[simp] lemma pidConstr_uIZ (δY δZ : PMF (S × Y × Z) → ℝ) :
    (pidConstr δY δZ).uIZ = uiConstrZ δY δZ := rfl

lemma isConsistentUI_uiConstr (δY δZ : PMF (S × Y × Z) → ℝ) :
    IsConsistentUI S Y Z (uiConstrY δY δZ) (uiConstrZ δY δZ) := by
  intro P
  rw [uiConstrY_def, uiConstrZ_def]
  rcases le_total (δY P + miSZ P) (δZ P + miSY P) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

lemma sIConstr_eq_miSY_sub_uiConstrY (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) :
    sIConstr δY δZ P = miSY P - uiConstrY δY δZ P := by
  rw [sIConstr_def, uiConstrY_def]
  rcases le_total (δY P + miSZ P) (δZ P + miSY P) with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]

lemma cIConstr_eq_cmiSYZ_sub_uiConstrY (δY δZ : PMF (S × Y × Z) → ℝ) (P : PMF (S × Y × Z)) :
    cIConstr δY δZ P = cmiSYZ P - uiConstrY δY δZ P := by
  rw [cIConstr_def, uiConstrY_def]
  have hdiff := miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY P
  rcases le_total (δY P + miSZ P) (δZ P + miSY P) with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- For any nonnegative `δ_Y, δ_Z` bounded above by `min(I(S; Y), I(S; Y | Z))` and
`min(I(S; Z), I(S; Z | Y))`, the UI construction produces a valid nonnegative bivariate information
decomposition. -/
theorem isNonnegBivariatePID_uiConstr (δY δZ : PMF (S × Y × Z) → ℝ)
    (hδY0 : ∀ P, 0 ≤ δY P) (hδZ0 : ∀ P, 0 ≤ δZ P)
    (hδY : ∀ P, δY P ≤ min (miSY P) (cmiSYZ P))
    (hδZ : ∀ P, δZ P ≤ min (miSZ P) (cmiSZY P)) :
    IsNonnegBivariatePID S Y Z
      (sIConstr δY δZ) (cIConstr δY δZ) (uiConstrY δY δZ) (uiConstrZ δY δZ) := by
  refine ⟨?_, fun P ↦ ?_⟩
  · have hpid := isBivariatePID_of_consistent_uI (isConsistentUI_uiConstr δY δZ)
    intro P
    obtain ⟨h1, h2, h3⟩ := hpid P
    rw [sIConstr_eq_miSY_sub_uiConstrY, cIConstr_eq_cmiSYZ_sub_uiConstrY]
    exact ⟨h1, h2, h3⟩
  · obtain ⟨hy1, hy2⟩ := le_min_iff.1 (hδY P)
    obtain ⟨hz1, hz2⟩ := le_min_iff.1 (hδZ P)
    rw [sIConstr_def, cIConstr_def, uiConstrY_def, uiConstrZ_def]
    refine ⟨le_min (sub_nonneg.2 hy1) (sub_nonneg.2 hz1),
      le_min (sub_nonneg.2 hy2) (sub_nonneg.2 hz2),
      le_max_of_le_left (hδY0 P),
      le_max_of_le_left (hδZ0 P)⟩

/-- Optimality of the UI construction: `UI_δ` is the pointwise smallest consistent
unique-information pair bounded below by `(δ_Y, δ_Z)`. -/
theorem uiConstr_minimal {δY δZ uIY' uIZ' : PMF (S × Y × Z) → ℝ}
    (hcons : IsConsistentUI S Y Z uIY' uIZ')
    (hY : ∀ P, δY P ≤ uIY' P) (hZ : ∀ P, δZ P ≤ uIZ' P) (P : PMF (S × Y × Z)) :
    uiConstrY δY δZ P ≤ uIY' P ∧ uiConstrZ δY δZ P ≤ uIZ' P := by
  have hc := hcons P
  rw [uiConstrY_def, uiConstrZ_def]
  exact ⟨max_le (hY P) (by linarith [hZ P]), max_le (hZ P) (by linarith [hY P])⟩

end UIConstruction

end Papers.arxiv_2204_10982
