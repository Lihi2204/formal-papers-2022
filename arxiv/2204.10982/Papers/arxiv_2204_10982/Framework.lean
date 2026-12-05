module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v1), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.InformationFunctionals

/-!
# Bivariate Partial Information Decomposition Framework

Marginals, mutual and conditional mutual informations, and the defining linear system
`\eqref{eq:infodeco}` and consistency equation `\eqref{eq:consistency}` for bivariate partial
information decompositions from Section 1 and Section 2 of `arXiv:2204.10982v1`.

## Main declarations

- **Triple marginals & symmetries**: `margS`, `margY`, `margZ`, `margSY`, `margSZ`, `margYZ`,
  `swapYZ`, `prob_swapYZ`, `IsFullSupport.margS`..`IsFullSupport.swapYZ`.
- **Mutual & conditional mutual informations**: `miSY`, `miSZ`, `miSYZ`, `cmiSYZ`, `cmiSZY`,
  `miSYZ_eq_miSZ_add_cmiSYZ`, `miSYZ_eq_miSY_add_cmiSZY`, `miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY`.
- **PID framework**: `BivariatePID`, `IsBivariatePID`, `IsBivariatePIDOn`,
  `IsNonnegBivariatePID`, `IsConsistentUI`, `isBivariatePID_of_sI`,
  `isBivariatePID_of_consistent_uI`, `sI_le_min_of_isNonnegBivariatePID`.

## Source correspondence

- `CAD-PID.tex` (Section 1 `\eqref{eq:infodeco}`,
  `\eqref{eq:consistency}`, and Section 2 benchmark bounds).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section TripleMarginals

variable {S Y Z : Type*}

/-- Marginal of `P : PMF (S × Y × Z)` on `S`. -/
def margS (P : PMF (S × Y × Z)) : PMF S := P.map Prod.fst

lemma margS_def (P : PMF (S × Y × Z)) : margS P = P.map Prod.fst := rfl

/-- Marginal of `P : PMF (S × Y × Z)` on `Y`. -/
def margY (P : PMF (S × Y × Z)) : PMF Y := P.map (fun x ↦ x.2.1)

lemma margY_def (P : PMF (S × Y × Z)) : margY P = P.map (fun x ↦ x.2.1) := rfl

/-- Marginal of `P : PMF (S × Y × Z)` on `Z`. -/
def margZ (P : PMF (S × Y × Z)) : PMF Z := P.map (fun x ↦ x.2.2)

lemma margZ_def (P : PMF (S × Y × Z)) : margZ P = P.map (fun x ↦ x.2.2) := rfl

/-- Marginal of `P : PMF (S × Y × Z)` on `(S, Y)`. -/
def margSY (P : PMF (S × Y × Z)) : PMF (S × Y) := P.map (fun x ↦ (x.1, x.2.1))

lemma margSY_def (P : PMF (S × Y × Z)) : margSY P = P.map (fun x ↦ (x.1, x.2.1)) := rfl

/-- Marginal of `P : PMF (S × Y × Z)` on `(S, Z)`. -/
def margSZ (P : PMF (S × Y × Z)) : PMF (S × Z) := P.map (fun x ↦ (x.1, x.2.2))

lemma margSZ_def (P : PMF (S × Y × Z)) : margSZ P = P.map (fun x ↦ (x.1, x.2.2)) := rfl

/-- Marginal of `P : PMF (S × Y × Z)` on `(Y, Z)`. -/
def margYZ (P : PMF (S × Y × Z)) : PMF (Y × Z) := P.map (fun x ↦ (x.2.1, x.2.2))

lemma margYZ_def (P : PMF (S × Y × Z)) : margYZ P = P.map (fun x ↦ (x.2.1, x.2.2)) := rfl

/-- Swap the predictor variables `Y` and `Z` in `P : PMF (S × Y × Z)`. -/
def swapYZ (P : PMF (S × Y × Z)) : PMF (S × Z × Y) := P.map (fun x ↦ (x.1, x.2.2, x.2.1))

lemma swapYZ_def (P : PMF (S × Y × Z)) : swapYZ P = P.map (fun x ↦ (x.1, x.2.2, x.2.1)) := rfl

@[simp]
lemma swapYZ_swapYZ (P : PMF (S × Y × Z)) : swapYZ (swapYZ P) = P := by
  rw [swapYZ, swapYZ, PMF.map_comp]
  exact PMF.map_id P

lemma margSY_fst (P : PMF (S × Y × Z)) : (margSY P).map Prod.fst = margS P := by
  rw [margSY, margS, PMF.map_comp]; rfl

lemma margSY_snd (P : PMF (S × Y × Z)) : (margSY P).map Prod.snd = margY P := by
  rw [margSY, margY, PMF.map_comp]; rfl

lemma margSZ_fst (P : PMF (S × Y × Z)) : (margSZ P).map Prod.fst = margS P := by
  rw [margSZ, margS, PMF.map_comp]; rfl

lemma margSZ_snd (P : PMF (S × Y × Z)) : (margSZ P).map Prod.snd = margZ P := by
  rw [margSZ, margZ, PMF.map_comp]; rfl

lemma margYZ_fst (P : PMF (S × Y × Z)) : (margYZ P).map Prod.fst = margY P := by
  rw [margYZ, margY, PMF.map_comp]; rfl

lemma margYZ_snd (P : PMF (S × Y × Z)) : (margYZ P).map Prod.snd = margZ P := by
  rw [margYZ, margZ, PMF.map_comp]; rfl

@[simp] lemma margSY_swapYZ (P : PMF (S × Y × Z)) : margSY (swapYZ P) = margSZ P := by
  rw [margSY, swapYZ, margSZ, PMF.map_comp]; rfl

@[simp] lemma margSZ_swapYZ (P : PMF (S × Y × Z)) : margSZ (swapYZ P) = margSY P := by
  rw [margSZ, swapYZ, margSY, PMF.map_comp]; rfl

@[simp] lemma margS_swapYZ (P : PMF (S × Y × Z)) : margS (swapYZ P) = margS P := by
  rw [margS, swapYZ, margS, PMF.map_comp]; rfl

@[simp] lemma margY_swapYZ (P : PMF (S × Y × Z)) : margY (swapYZ P) = margZ P := by
  rw [margY, swapYZ, margZ, PMF.map_comp]; rfl

@[simp] lemma margZ_swapYZ (P : PMF (S × Y × Z)) : margZ (swapYZ P) = margY P := by
  rw [margZ, swapYZ, margY, PMF.map_comp]; rfl

lemma IsFullSupport.swapYZ {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (Papers.arxiv_2204_10982.swapYZ P) := fun ⟨s, z, y⟩ ↦ by
  classical
  have heq : prob (Papers.arxiv_2204_10982.swapYZ P) (s, z, y) = prob P (s, y, z) := by
    rw [prob_def, prob_def, swapYZ_def, PMF.map_apply,
      tsum_eq_single (s, y, z) fun x hx ↦ by
        simp only [Prod.mk.injEq]
        rw [ite_eq_right]
        rintro ⟨rfl, rfl, rfl⟩
        exact hx rfl]
    simp
  rw [heq]
  exact hP (s, y, z)

end TripleMarginals

section FiniteTripleMarginals

@[simp, grind =]
lemma prob_swapYZ {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) (s : S) (z : Z) (y : Y) :
    prob (swapYZ P) (s, z, y) = prob P (s, y, z) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [swapYZ, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp

@[simp, grind =]
lemma prob_margSY {S Y Z : Type*} [Finite S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (s : S) (y : Y) :
    prob (margSY P) (s, y) = ∑ z : Z, prob P (s, y, z) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [margSY, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp

@[simp, grind =]
lemma prob_margSZ {S Y Z : Type*} [Finite S] [Fintype Y] [Finite Z]
    (P : PMF (S × Y × Z)) (s : S) (z : Z) :
    prob (margSZ P) (s, z) = ∑ y : Y, prob P (s, y, z) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [margSZ, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp

@[simp, grind =]
lemma prob_margYZ {S Y Z : Type*} [Fintype S] [Finite Y] [Finite Z]
    (P : PMF (S × Y × Z)) (y : Y) (z : Z) :
    prob (margYZ P) (y, z) = ∑ s : S, prob P (s, y, z) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [margYZ, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp

@[simp, grind =]
lemma prob_margS {S Y Z : Type*} [Finite S] [Fintype Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (s : S) :
    prob (margS P) s = ∑ y : Y, ∑ z : Z, prob P (s, y, z) := by
  rw [margS, prob_map_fst, Fintype.sum_prod_type]

@[simp, grind =]
lemma prob_margY {S Y Z : Type*} [Fintype S] [Finite Y] [Fintype Z]
    (P : PMF (S × Y × Z)) (y : Y) :
    prob (margY P) y = ∑ s : S, ∑ z : Z, prob P (s, y, z) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  rw [margY, prob_map, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

@[simp, grind =]
lemma prob_margZ {S Y Z : Type*} [Fintype S] [Fintype Y] [Finite Z]
    (P : PMF (S × Y × Z)) (z : Z) :
    prob (margZ P) z = ∑ s : S, ∑ y : Y, prob P (s, y, z) := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [margZ, prob_map, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp

lemma IsFullSupport.margS {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (margS P) := fun s ↦
  prob_map_pos_of_pos (f := Prod.fst) (hP (s, P.support_nonempty.some.2))

lemma IsFullSupport.margY {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (margY P) := fun y ↦ by
  have x := P.support_nonempty.some
  exact prob_map_pos_of_pos (f := fun w : S × Y × Z ↦ w.2.1) (hP (x.1, y, x.2.2))

lemma IsFullSupport.margZ {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (margZ P) := fun z ↦ by
  have x := P.support_nonempty.some
  exact prob_map_pos_of_pos (f := fun w : S × Y × Z ↦ w.2.2) (hP (x.1, x.2.1, z))

lemma IsFullSupport.margSY {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (margSY P) := fun ⟨s, y⟩ ↦ by
  have x := P.support_nonempty.some
  exact prob_map_pos_of_pos (f := fun w : S × Y × Z ↦ (w.1, w.2.1)) (hP (s, y, x.2.2))

lemma IsFullSupport.margSZ {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (margSZ P) := fun ⟨s, z⟩ ↦ by
  have x := P.support_nonempty.some
  exact prob_map_pos_of_pos (f := fun w : S × Y × Z ↦ (w.1, w.2.2)) (hP (s, x.2.1, z))

lemma IsFullSupport.margYZ {S Y Z : Type*} [Finite S] [Finite Y] [Finite Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) :
    IsFullSupport (margYZ P) := fun ⟨y, z⟩ ↦ by
  have x := P.support_nonempty.some
  exact prob_map_pos_of_pos (f := fun w : S × Y × Z ↦ (w.2.1, w.2.2)) (hP (x.1, y, z))

end FiniteTripleMarginals

section TripleMutualInfo

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

@[fun_prop] lemma continuous_margS : Continuous (margS (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _
@[fun_prop] lemma continuous_margY : Continuous (margY (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _
@[fun_prop] lemma continuous_margZ : Continuous (margZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _
@[fun_prop] lemma continuous_margSY : Continuous (margSY (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _
@[fun_prop] lemma continuous_margSZ : Continuous (margSZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _
@[fun_prop] lemma continuous_margYZ : Continuous (margYZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _
@[fun_prop] lemma continuous_swapYZ : Continuous (swapYZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_pmf_map _

/-- Mutual information `I(S; Y)` for `P : PMF (S × Y × Z)`. -/
def miSY (P : PMF (S × Y × Z)) : ℝ := mutualInfo (margSY P)

omit [Fintype Z] in
lemma miSY_def (P : PMF (S × Y × Z)) : miSY P = mutualInfo (margSY P) := rfl

/-- Mutual information `I(S; Z)` for `P : PMF (S × Y × Z)`. -/
def miSZ (P : PMF (S × Y × Z)) : ℝ := mutualInfo (margSZ P)

omit [Fintype Y] in
lemma miSZ_def (P : PMF (S × Y × Z)) : miSZ P = mutualInfo (margSZ P) := rfl

/-- Joint mutual information `I(S; Y, Z)` for `P : PMF (S × Y × Z)`. -/
def miSYZ (P : PMF (S × Y × Z)) : ℝ := mutualInfo P

lemma miSYZ_def (P : PMF (S × Y × Z)) : miSYZ P = mutualInfo P := rfl

/-- Conditional mutual information `I(S; Y | Z)` for `P : PMF (S × Y × Z)`. -/
def cmiSYZ (P : PMF (S × Y × Z)) : ℝ := condMutualInfo P

lemma cmiSYZ_def (P : PMF (S × Y × Z)) : cmiSYZ P = condMutualInfo P := rfl

/-- Conditional mutual information `I(S; Z | Y)` for `P : PMF (S × Y × Z)`. -/
def cmiSZY (P : PMF (S × Y × Z)) : ℝ := condMutualInfo (swapYZ P)

lemma cmiSZY_def (P : PMF (S × Y × Z)) : cmiSZY P = condMutualInfo (swapYZ P) := rfl

@[fun_prop] lemma continuous_miSY : Continuous (miSY (S := S) (Y := Y) (Z := Z)) :=
  continuous_mutualInfo.comp continuous_margSY
@[fun_prop] lemma continuous_miSZ : Continuous (miSZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_mutualInfo.comp continuous_margSZ
@[fun_prop] lemma continuous_miSYZ : Continuous (miSYZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_mutualInfo
@[fun_prop] lemma continuous_cmiSYZ : Continuous (cmiSYZ (S := S) (Y := Y) (Z := Z)) :=
  continuous_condMutualInfo
@[fun_prop] lemma continuous_cmiSZY : Continuous (cmiSZY (S := S) (Y := Y) (Z := Z)) :=
  continuous_condMutualInfo.comp continuous_swapYZ

omit [Fintype Y] in
@[simp] lemma miSY_swapYZ (P : PMF (S × Y × Z)) : miSY (swapYZ P) = miSZ P := by
  simp [miSY, miSZ]

omit [Fintype Z] in
@[simp] lemma miSZ_swapYZ (P : PMF (S × Y × Z)) : miSZ (swapYZ P) = miSY P := by
  simp [miSY, miSZ]

@[simp] lemma cmiSYZ_swapYZ (P : PMF (S × Y × Z)) : cmiSYZ (swapYZ P) = cmiSZY P := rfl

@[simp] lemma cmiSZY_swapYZ (P : PMF (S × Y × Z)) : cmiSZY (swapYZ P) = cmiSYZ P := by
  simp [cmiSZY, cmiSYZ]

@[simp] lemma miSYZ_swapYZ (P : PMF (S × Y × Z)) : miSYZ (swapYZ P) = miSYZ P := by
  classical
  rw [miSYZ, miSYZ, mutualInfo_def, mutualInfo_def]
  have h0 : (swapYZ P).map Prod.fst = P.map Prod.fst := by
    rw [swapYZ, PMF.map_comp]; rfl
  have h1 : entropy ((swapYZ P).map Prod.snd) = entropy (P.map Prod.snd) := by
    rw [entropy_def, entropy_def, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    have hprob : prob ((swapYZ P).map Prod.snd) (z, y) = prob (P.map Prod.snd) (y, z) := by
      rw [prob_map, prob_map, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [hprob]
  have h2 : entropy (swapYZ P) = entropy P := by
    rw [entropy_def, entropy_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [prob_swapYZ]
  rw [h0, h1, h2]

omit [Fintype Z] in
lemma miSY_nonneg (P : PMF (S × Y × Z)) : 0 ≤ miSY P := mutualInfo_nonneg _
omit [Fintype Y] in
lemma miSZ_nonneg (P : PMF (S × Y × Z)) : 0 ≤ miSZ P := mutualInfo_nonneg _
lemma miSYZ_nonneg (P : PMF (S × Y × Z)) : 0 ≤ miSYZ P := mutualInfo_nonneg _
lemma cmiSYZ_nonneg (P : PMF (S × Y × Z)) : 0 ≤ cmiSYZ P := condMutualInfo_nonneg _
lemma cmiSZY_nonneg (P : PMF (S × Y × Z)) : 0 ≤ cmiSZY P := condMutualInfo_nonneg _

lemma cmiSYZ_eq_zero_iff (P : PMF (S × Y × Z)) :
    cmiSYZ P = 0 ↔ ∀ s y z,
      prob P (s, y, z) * prob (margZ P) z =
        prob (margSZ P) (s, z) * prob (margYZ P) (y, z) :=
  condMutualInfo_eq_zero_iff P

lemma cmiSZY_eq_zero_iff (P : PMF (S × Y × Z)) :
    cmiSZY P = 0 ↔ ∀ s y z,
      prob P (s, y, z) * prob (margY P) y =
        prob (margSY P) (s, y) * prob (margYZ P) (y, z) := by
  classical
  rw [cmiSZY, condMutualInfo_eq_zero_iff]
  have hmap1 : (swapYZ P).map (fun x ↦ x.2.2) = margY P := by
    rw [swapYZ, margY, PMF.map_comp]; rfl
  have hmap2 : (swapYZ P).map (fun x ↦ (x.1, x.2.2)) = margSY P := by
    rw [swapYZ, margSY, PMF.map_comp]; rfl
  have hmap3 : ∀ y z, prob ((swapYZ P).map (fun x ↦ (x.2.1, x.2.2))) (z, y) =
      prob (margYZ P) (y, z) := fun y z ↦ by
    rw [prob_map, prob_margYZ, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, prob_swapYZ, Prod.mk.injEq, ite_and]
    simp
  rw [hmap1, hmap2]
  simp_rw [prob_swapYZ, hmap3]
  exact ⟨fun h s y z ↦ h s z y, fun h s z y ↦ h s y z⟩

lemma miSYZ_eq_miSZ_add_cmiSYZ (P : PMF (S × Y × Z)) :
    miSYZ P = miSZ P + cmiSYZ P := by
  classical
  rw [miSYZ, miSZ, cmiSYZ, mutualInfo_def, mutualInfo_def, condMutualInfo_def,
    margSZ_fst, margSZ_snd, condEntropy_eq_joint_sub, condEntropy_eq_joint_sub,
    condEntropy_eq_joint_sub]
  have hm1 : (P.map fun x : S × Y × Z ↦ (x.1, x.2.2)).map Prod.snd = margZ P := by
    rw [PMF.map_comp]; rfl
  have hm2 : (P.map fun x : S × Y × Z ↦ (x.2.1, x.2.2)).map Prod.snd = margZ P := by
    rw [PMF.map_comp]; rfl
  have hm12 : (P.map fun x : S × Y × Z ↦ ((x.1, x.2.1), x.2.2)).map Prod.snd = margZ P := by
    rw [PMF.map_comp]; rfl
  have he12 : entropy (P.map fun x : S × Y × Z ↦ ((x.1, x.2.1), x.2.2)) = entropy P := by
    rw [entropy_def, entropy_def, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    have hp : prob (P.map fun x : S × Y × Z ↦ ((x.1, x.2.1), x.2.2)) ((s, y), z) =
        prob P (s, y, z) := by
      rw [prob_map, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
      simp
    rw [hp]
  have hpfst : P.map Prod.fst = margS P := rfl
  have hpsnd : P.map Prod.snd = margYZ P := by
    ext ⟨y, z⟩; rfl
  have he1 : P.map (fun x : S × Y × Z ↦ (x.1, x.2.2)) = margSZ P := rfl
  rw [hm1, hm2, hm12, hpfst, hpsnd, he1, he12]
  ring

lemma miSYZ_eq_miSY_add_cmiSZY (P : PMF (S × Y × Z)) :
    miSYZ P = miSY P + cmiSZY P := by
  have h := miSYZ_eq_miSZ_add_cmiSYZ (swapYZ P)
  simpa [cmiSZY] using h

lemma miSY_sub_miSZ_eq_cmiSYZ_sub_cmiSZY (P : PMF (S × Y × Z)) :
    miSY P - miSZ P = cmiSYZ P - cmiSZY P := by
  linarith [miSYZ_eq_miSZ_add_cmiSYZ P, miSYZ_eq_miSY_add_cmiSZY P]

lemma miSY_le_miSYZ (P : PMF (S × Y × Z)) : miSY P ≤ miSYZ P := by
  linarith [miSYZ_eq_miSY_add_cmiSZY P, cmiSZY_nonneg P]

lemma miSZ_le_miSYZ (P : PMF (S × Y × Z)) : miSZ P ≤ miSYZ P := by
  linarith [miSYZ_eq_miSZ_add_cmiSYZ P, cmiSYZ_nonneg P]

lemma cmiSYZ_le_miSYZ (P : PMF (S × Y × Z)) : cmiSYZ P ≤ miSYZ P := by
  linarith [miSYZ_eq_miSZ_add_cmiSYZ P, miSZ_nonneg P]

lemma cmiSZY_le_miSYZ (P : PMF (S × Y × Z)) : cmiSZY P ≤ miSYZ P := by
  linarith [miSYZ_eq_miSY_add_cmiSZY P, miSY_nonneg P]

end TripleMutualInfo

section PIDDefinitions

/-- A bivariate information decomposition `(SI, CI, UI_Y, UI_Z)` over finite `(S, Y, Z)`. -/
@[ext]
structure BivariatePID (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] where
  /-- Shared (redundant) information `SI(S; Y, Z)`. -/
  sI : PMF (S × Y × Z) → ℝ
  /-- Complementary (synergistic) information `CI(S; Y, Z)`. -/
  cI : PMF (S × Y × Z) → ℝ
  /-- Unique information `UI(S; Y \ Z)`. -/
  uIY : PMF (S × Y × Z) → ℝ
  /-- Unique information `UI(S; Z \ Y)`. -/
  uIZ : PMF (S × Y × Z) → ℝ

/-- The defining linear system of a bivariate partial information decomposition. -/
def IsBivariatePID (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z]
    (sI cI uIY uIZ : PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ P : PMF (S × Y × Z),
    miSYZ P = sI P + cI P + uIY P + uIZ P ∧
    miSY P = sI P + uIY P ∧
    miSZ P = sI P + uIZ P

lemma isBivariatePID_def (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z]
    (sI cI uIY uIZ : PMF (S × Y × Z) → ℝ) :
    IsBivariatePID S Y Z sI cI uIY uIZ ↔
      ∀ P : PMF (S × Y × Z),
        miSYZ P = sI P + cI P + uIY P + uIZ P ∧
        miSY P = sI P + uIY P ∧
        miSZ P = sI P + uIZ P := Iff.rfl

/-- Bivariate PID equations restricted to a domain `U` (such as full-support distributions). -/
def IsBivariatePIDOn {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (U : Set (PMF (S × Y × Z))) (sI cI uIY uIZ : PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ P ∈ U,
    miSYZ P = sI P + cI P + uIY P + uIZ P ∧
    miSY P = sI P + uIY P ∧
    miSZ P = sI P + uIZ P

lemma isBivariatePIDOn_def {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (U : Set (PMF (S × Y × Z))) (sI cI uIY uIZ : PMF (S × Y × Z) → ℝ) :
    IsBivariatePIDOn U sI cI uIY uIZ ↔
      ∀ P ∈ U,
        miSYZ P = sI P + cI P + uIY P + uIZ P ∧
        miSY P = sI P + uIY P ∧
        miSZ P = sI P + uIZ P := Iff.rfl

/-- Nonnegative bivariate PID (`SI, CI, UI ≥ 0` alongside the defining linear equations). -/
def IsNonnegBivariatePID (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z]
    (sI cI uIY uIZ : PMF (S × Y × Z) → ℝ) : Prop :=
  IsBivariatePID S Y Z sI cI uIY uIZ ∧
    ∀ P : PMF (S × Y × Z), 0 ≤ sI P ∧ 0 ≤ cI P ∧ 0 ≤ uIY P ∧ 0 ≤ uIZ P

lemma isNonnegBivariatePID_def (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z]
    (sI cI uIY uIZ : PMF (S × Y × Z) → ℝ) :
    IsNonnegBivariatePID S Y Z sI cI uIY uIZ ↔
      IsBivariatePID S Y Z sI cI uIY uIZ ∧
        ∀ P : PMF (S × Y × Z), 0 ≤ sI P ∧ 0 ≤ cI P ∧ 0 ≤ uIY P ∧ 0 ≤ uIZ P := Iff.rfl

/-- Unique-information consistency condition `I(S; Y) + UI(S; Z \ Y) = I(S; Z) + UI(S; Y \ Z)`. -/
def IsConsistentUI (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z]
    (uIY uIZ : PMF (S × Y × Z) → ℝ) : Prop :=
  ∀ P : PMF (S × Y × Z), miSY P + uIZ P = miSZ P + uIY P

lemma isConsistentUI_def (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z]
    (uIY uIZ : PMF (S × Y × Z) → ℝ) :
    IsConsistentUI S Y Z uIY uIZ ↔
      ∀ P : PMF (S × Y × Z), miSY P + uIZ P = miSZ P + uIY P := Iff.rfl

lemma isBivariatePID_of_sI {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    (sI : PMF (S × Y × Z) → ℝ) :
    IsBivariatePID S Y Z sI
      (fun P ↦ miSYZ P - miSY P - miSZ P + sI P)
      (fun P ↦ miSY P - sI P)
      (fun P ↦ miSZ P - sI P) :=
  fun _ ↦ ⟨by ring, by ring, by ring⟩

lemma isBivariatePID_of_consistent_uI {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {uIY uIZ : PMF (S × Y × Z) → ℝ} (hcons : IsConsistentUI S Y Z uIY uIZ) :
    IsBivariatePID S Y Z
      (fun P ↦ miSY P - uIY P)
      (fun P ↦ cmiSYZ P - uIY P)
      uIY uIZ := by
  intro P
  have hc := hcons P
  have h1 := miSYZ_eq_miSZ_add_cmiSYZ P
  refine ⟨by linarith, by ring, by linarith⟩

/-- Any nonnegative bivariate PID satisfies `SI(S; Y, Z) ≤ min(I(S; Y), I(S; Z))`. -/
lemma sI_le_min_of_isNonnegBivariatePID {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]
    {sI cI uIY uIZ : PMF (S × Y × Z) → ℝ}
    (hpid : IsNonnegBivariatePID S Y Z sI cI uIY uIZ) (P : PMF (S × Y × Z)) :
    sI P ≤ min (miSY P) (miSZ P) := by
  obtain ⟨_, h2, h3⟩ := hpid.1 P
  obtain ⟨_, _, hy, hz⟩ := hpid.2 P
  exact le_min (by linarith) (by linarith)

end PIDDefinitions

end Papers.arxiv_2204_10982
