module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalPrivacy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Illustrative 4-Position Local Privacy Example

Formalization of the illustrative 4-position local privacy example setup and mechanism
characterizations from `arXiv:2202.01806v2` (Section IV-A, Figure 2 ,
`example.eps`):

- `exampleQueryLocs`, `exampleRef`, `exampleRefAA`, `exampleCase1SensitiveLocs`,
  `exampleCase2SensitiveLocs`: 4-position genomic example setup with $\mathcal{L} = \{1, 2\}$,
  $v_{\mathcal{L}} = (A, T)$ (and $(A, A)$), $\mathcal{S}_1 = \{3, 4\}$, and
  $\mathcal{S}_2 = \{2, 3\}$ (0-based `{0, 1}`, `{2, 3}`, `{1, 2}`).
- Case 1 and Case 2 mechanism characterizations matching Figure 2 and
  boundary values at $R = 0$ and $R = 1$.

## Source correspondence

- `main.tex`: Section IV-A Illustrative Example
  (`main.tex:305-363`, Figure 2 , `example.eps`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

local instance instNonemptyGenomicBaseIllustrative : Nonempty GenomicBase := ⟨.A⟩

/-! ### Illustrative 4-Position Example Setup -/

section IllustrativeExample

/-- Queried genomic locations $\mathcal{L} = \{1, 2\}$ (0-based `{0, 1}`) for the 4-position
illustrative example. -/
def exampleQueryLocs : Finset (Fin 4) := {0, 1}

/-- Definitional unfolding of `exampleQueryLocs`. -/
lemma exampleQueryLocs_def : exampleQueryLocs = {0, 1} := by rfl

/-- Coordinate `0` belongs to `exampleQueryLocs`. -/
lemma mem_exampleQueryLocs_0 : (0 : Fin 4) ∈ exampleQueryLocs := by decide

/-- Coordinate `1` belongs to `exampleQueryLocs`. -/
lemma mem_exampleQueryLocs_1 : (1 : Fin 4) ∈ exampleQueryLocs := by decide

/-- `exampleQueryLocs` consists solely of `0` and `1`. -/
lemma mem_exampleQueryLocs_cases {i : Fin 4} (hi : i ∈ exampleQueryLocs) :
    i = 0 ∨ i = 1 := by
  rw [exampleQueryLocs_def] at hi
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-- Reference sequence $v_{\mathcal{L}} = (A, T)$ on `exampleQueryLocs`. -/
def exampleRef : exampleQueryLocs → GenomicBase :=
  fun i ↦ if i.1 = 0 then .A else .T

/-- Definitional unfolding of `exampleRef`. -/
lemma exampleRef_def :
    exampleRef = fun i : exampleQueryLocs ↦ if i.1 = 0 then .A else .T := by rfl

/-- Pointwise evaluation of `exampleRef`. -/
lemma exampleRef_apply (i : exampleQueryLocs) :
    exampleRef i = if i.1 = 0 then .A else .T := by rfl

/-- Evaluation of `exampleRef` at coordinate `0`. -/
@[simp] lemma exampleRef_zero : exampleRef ⟨0, by decide⟩ = .A := by rfl

/-- Evaluation of `exampleRef` at coordinate `1`. -/
@[simp] lemma exampleRef_one : exampleRef ⟨1, by decide⟩ = .T := by rfl

/-- Skewed-prior reference sequence $v_{\mathcal{L}} = (A, A)$ on `exampleQueryLocs`. -/
def exampleRefAA : exampleQueryLocs → GenomicBase := fun _ ↦ .A

/-- Definitional unfolding of `exampleRefAA`. -/
lemma exampleRefAA_def : exampleRefAA = fun _ : exampleQueryLocs ↦ .A := by rfl

/-- Pointwise evaluation of `exampleRefAA`. -/
@[simp] lemma exampleRefAA_apply (i : exampleQueryLocs) : exampleRefAA i = .A := by rfl

/-- Case 1 sensitive locations $\mathcal{S} = \{3, 4\}$ (0-based `{2, 3}`), disjoint from
`exampleQueryLocs`. -/
def exampleCase1SensitiveLocs : Finset (Fin 4) := {2, 3}

/-- Definitional unfolding of `exampleCase1SensitiveLocs`. -/
lemma exampleCase1SensitiveLocs_def : exampleCase1SensitiveLocs = {2, 3} := by rfl

/-- Case 2 sensitive locations $\mathcal{S} = \{2, 3\}$ (0-based `{1, 2}`), overlapping
`exampleQueryLocs` at coordinate `1`. -/
def exampleCase2SensitiveLocs : Finset (Fin 4) := {1, 2}

/-- Definitional unfolding of `exampleCase2SensitiveLocs`. -/
lemma exampleCase2SensitiveLocs_def : exampleCase2SensitiveLocs = {1, 2} := by rfl

/-- Coordinate `0` belongs to Case 1 non-sensitive queried locations. -/
lemma mem_ns1_0 :
    (0 : Fin 4) ∈ nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs :=
  mem_nonSensitiveQueryLocs.mpr ⟨by decide, by decide⟩

/-- Coordinate `1` belongs to Case 1 non-sensitive queried locations. -/
lemma mem_ns1_1 :
    (1 : Fin 4) ∈ nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs :=
  mem_nonSensitiveQueryLocs.mpr ⟨by decide, by decide⟩

/-- Case 1 non-sensitive queried locations consist solely of `0` and `1`. -/
lemma mem_ns1_cases {i : Fin 4}
    (hi : i ∈ nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs) :
    i = 0 ∨ i = 1 := by
  have hi' := (mem_nonSensitiveQueryLocs.mp hi).1
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hi' (by decide)
  · exact absurd hi' (by decide)

/-- Coordinate `0` belongs to Case 2 non-sensitive queried locations. -/
lemma mem_ns2_0 :
    (0 : Fin 4) ∈ nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs :=
  mem_nonSensitiveQueryLocs.mpr ⟨by decide, by decide⟩

/-- Every Case 2 non-sensitive queried location equals `0`. -/
lemma mem_ns2_eq {i : Fin 4}
    (hi : i ∈ nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs) :
    i = 0 := by
  obtain ⟨hiL, hiS⟩ := mem_nonSensitiveQueryLocs.mp hi
  fin_cases i
  · rfl
  · exact absurd (by decide : (1 : Fin 4) ∈ exampleCase2SensitiveLocs) hiS
  · exact absurd hiL (by decide)
  · exact absurd hiL (by decide)

/-- Coordinate `2` belongs to Case 1 sensitive locations. -/
lemma mem_s1_2 : (2 : Fin 4) ∈ exampleCase1SensitiveLocs := by decide

/-- Coordinate `3` belongs to Case 1 sensitive locations. -/
lemma mem_s1_3 : (3 : Fin 4) ∈ exampleCase1SensitiveLocs := by decide

/-- Case 1 sensitive locations consist solely of `2` and `3`. -/
lemma mem_s1_cases {i : Fin 4} (hi : i ∈ exampleCase1SensitiveLocs) :
    i = 2 ∨ i = 3 := by
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Coordinate `1` belongs to Case 2 sensitive locations. -/
lemma mem_s2_1 : (1 : Fin 4) ∈ exampleCase2SensitiveLocs := by decide

/-- Coordinate `2` belongs to Case 2 sensitive locations. -/
lemma mem_s2_2 : (2 : Fin 4) ∈ exampleCase2SensitiveLocs := by decide

/-- Case 2 sensitive locations consist solely of `1` and `2`. -/
lemma mem_s2_cases {i : Fin 4} (hi : i ∈ exampleCase2SensitiveLocs) :
    i = 1 ∨ i = 2 := by
  fin_cases i
  · exact absurd hi (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hi (by decide)

/-- `localQueryAns` for `exampleRef` checks `(x 0 = .A ∧ x 1 = .T)`. -/
theorem localQueryAns_exampleRef_eq_true_iff (x : Fin 4 → GenomicBase) :
    localQueryAns exampleQueryLocs exampleRef x = true ↔ x 0 = .A ∧ x 1 = .T := by
  rw [localQueryAns_eq_true_iff]
  constructor
  · intro h
    exact ⟨by simpa [Finset.restrict_def] using congrFun h ⟨0, by decide⟩,
      by simpa [Finset.restrict_def] using congrFun h ⟨1, by decide⟩⟩
  · rintro ⟨h0, h1⟩
    funext ⟨i, hi⟩
    fin_cases i
    · simpa [Finset.restrict_def] using h0
    · simpa [Finset.restrict_def] using h1
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)

/-! #### Case 1: Disjoint Sensitive Locations $\mathcal{S} \cap \mathcal{L} = \emptyset$ -/

/-- Case 1 sensitive locations `{2, 3}` are disjoint from queried locations `{0, 1}`. -/
theorem disjoint_exampleCase1 : Disjoint exampleQueryLocs exampleCase1SensitiveLocs := by
  decide

/-- Non-sensitive queried locations in Case 1 equal `exampleQueryLocs`. -/
theorem nonSensitiveQueryLocs_exampleCase1 :
    nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs = exampleQueryLocs := by
  rw [nonSensitiveQueryLocs_def]
  exact Finset.sdiff_eq_self_of_disjoint disjoint_exampleCase1

/-- Overlap locations in Case 1 are empty. -/
theorem overlapLocs_exampleCase1 :
    overlapLocs exampleQueryLocs exampleCase1SensitiveLocs = ∅ :=
  overlapLocs_eq_empty_iff.mpr disjoint_exampleCase1

private lemma nonSensitive_exampleCase1_restrict_iff (x : Fin 4 → GenomicBase) :
    (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x =
        restrictRefNonSensitive exampleQueryLocs exampleCase1SensitiveLocs exampleRef ↔
      x 0 = .A ∧ x 1 = .T := by
  constructor
  · intro h
    have h0 := congrFun h ⟨0, mem_ns1_0⟩
    have h1 := congrFun h ⟨1, mem_ns1_1⟩
    simp only [Finset.restrict_def, restrictRefNonSensitive_apply, exampleRef_apply] at h0 h1
    exact ⟨h0, by simpa using h1⟩
  · rintro ⟨h0, h1⟩
    funext ⟨i, hi⟩
    rcases mem_ns1_cases hi with rfl | rfl
    · simpa [Finset.restrict_def] using h0
    · simpa [Finset.restrict_def] using h1

/-- In Case 1 (`S ∩ L = ∅`), the overlap mismatch probability is `0` for every prior `P`. -/
theorem overlapMismatchProb_exampleCase1 (P : PMF (Fin 4 → GenomicBase)) :
    overlapMismatchProb P exampleQueryLocs exampleCase1SensitiveLocs exampleRef = 0 := by
  rw [overlapMismatchProb_def]
  set I := overlapLocs exampleQueryLocs exampleCase1SensitiveLocs
  set w₀ := restrictRefOverlap exampleQueryLocs exampleCase1SensitiveLocs exampleRef
  have huniq : ∀ w : I → GenomicBase, w = w₀ := fun w ↦ funext fun ⟨i, hi⟩ ↦ by
    have : i ∈ (∅ : Finset (Fin 4)) := overlapLocs_exampleCase1 ▸ hi
    exact absurd this (Finset.notMem_empty i)
  have hsum : blockProb P I w₀ = ∑ w : I → GenomicBase, blockProb P I w := by
    symm
    rw [Finset.sum_eq_single w₀]
    · intro w _ hw; exact absurd (huniq w) hw
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, sum_blockProb, sub_self]

private lemma pmf_eq_pure_of_bernoulli_eq {p : PMF Bool} {b : Bool}
    (h : ∀ y : Bool, (p y).toReal = if y = b then 1 else 0) :
    p = PMF.pure b := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top y)
    ((PMF.pure b).apply_ne_top y)).mp ?_
  rw [h y, PMF.pure_apply]
  split_ifs <;> simp

/-- Pointwise release probabilities of `localMech1` in Case 1 ($\mathcal{S} \cap \mathcal{L} =
\emptyset$). -/
theorem localMech1_exampleCase1_apply (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase) (y : Bool) :
    (localMech1 P exampleQueryLocs exampleCase1SensitiveLocs exampleRef x y).toReal =
      let r := dependenceRatio P exampleQueryLocs exampleCase1SensitiveLocs
        ((nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x)
        (exampleCase1SensitiveLocs.restrict x)
      if x 0 = .A ∧ x 1 = .T then (if y then r else 1 - r) else (if y then 0 else 1) := by
  have hE :
      overlapMismatchProb P exampleQueryLocs exampleCase1SensitiveLocs exampleRef ≤ 1 / 2 := by
    rw [overlapMismatchProb_exampleCase1]; norm_num
  rw [toReal_localMech1_apply, localMech1Prob_def]
  have hmatch := nonSensitive_exampleCase1_restrict_iff x
  by_cases hx : x 0 = .A ∧ x 1 = .T
  · have hm :
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x =
          restrictRefNonSensitive exampleQueryLocs exampleCase1SensitiveLocs exampleRef :=
      hmatch.mpr hx
    simp only [hx, hm, hE, and_self, ↓reduceIte]
  · have hm :
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x ≠
          restrictRefNonSensitive exampleQueryLocs exampleCase1SensitiveLocs exampleRef :=
      fun h ↦ hx (hmatch.mp h)
    simp only [hx, hm, false_and, ↓reduceIte, sub_zero]

/-- Pointwise release probabilities of `localMech2` in Case 1 ($\mathcal{S} \cap \mathcal{L} =
\emptyset$). -/
theorem localMech2_exampleCase1_apply (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase) (y : Bool) :
    (localMech2 P exampleQueryLocs exampleCase1SensitiveLocs exampleRef x y).toReal =
      let r := dependenceRatio P exampleQueryLocs exampleCase1SensitiveLocs
        ((nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x)
        (exampleCase1SensitiveLocs.restrict x)
      if x 0 = .A ∧ x 1 = .T then (if y then 1 else 0) else (if y then 1 - r else r) := by
  have hE :
      overlapMismatchProb P exampleQueryLocs exampleCase1SensitiveLocs exampleRef ≤ 1 / 2 := by
    rw [overlapMismatchProb_exampleCase1]; norm_num
  rw [toReal_localMech2_apply, localMech2Prob_def]
  have hmatch := nonSensitive_exampleCase1_restrict_iff x
  by_cases hx : x 0 = .A ∧ x 1 = .T
  · have hm :
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x =
          restrictRefNonSensitive exampleQueryLocs exampleCase1SensitiveLocs exampleRef :=
      hmatch.mpr hx
    simp only [hx, hm, hE, and_self, ↓reduceIte, sub_self]
  · have hm :
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x ≠
          restrictRefNonSensitive exampleQueryLocs exampleCase1SensitiveLocs exampleRef :=
      fun h ↦ hx (hmatch.mp h)
    simp only [hx, hm, false_and, ↓reduceIte, sub_sub_cancel]

/-- When `dependenceRatio = 0` in Case 1, `localMech1` releases `false` and `localMech2` releases
`true` deterministically. -/
theorem localMech_exampleCase1_of_dependenceRatio_eq_zero (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase)
    (hr : dependenceRatio P exampleQueryLocs exampleCase1SensitiveLocs
      ((nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x)
      (exampleCase1SensitiveLocs.restrict x) = 0) :
    localMech1 P exampleQueryLocs exampleCase1SensitiveLocs exampleRef x = PMF.pure false ∧
      localMech2 P exampleQueryLocs exampleCase1SensitiveLocs exampleRef x = PMF.pure true := by
  refine ⟨pmf_eq_pure_of_bernoulli_eq fun y ↦ ?_, pmf_eq_pure_of_bernoulli_eq fun y ↦ ?_⟩
  · rw [localMech1_exampleCase1_apply, hr]
    by_cases hx : x 0 = .A ∧ x 1 = .T <;> cases y <;> simp [hx]
  · rw [localMech2_exampleCase1_apply, hr]
    by_cases hx : x 0 = .A ∧ x 1 = .T <;> cases y <;> simp [hx]

/-- When `dependenceRatio = 1` in Case 1, both mechanisms deterministically release the true
local query answer `localQueryAns exampleQueryLocs exampleRef x`. -/
theorem localMech_exampleCase1_of_dependenceRatio_eq_one (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase)
    (hr : dependenceRatio P exampleQueryLocs exampleCase1SensitiveLocs
      ((nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict x)
      (exampleCase1SensitiveLocs.restrict x) = 1) :
    localMech1 P exampleQueryLocs exampleCase1SensitiveLocs exampleRef x =
        PMF.pure (localQueryAns exampleQueryLocs exampleRef x) ∧
      localMech2 P exampleQueryLocs exampleCase1SensitiveLocs exampleRef x =
        PMF.pure (localQueryAns exampleQueryLocs exampleRef x) := by
  refine ⟨pmf_eq_pure_of_bernoulli_eq fun y ↦ ?_, pmf_eq_pure_of_bernoulli_eq fun y ↦ ?_⟩
  · rw [localMech1_exampleCase1_apply, hr]
    by_cases hx : x 0 = .A ∧ x 1 = .T
    · have hq : localQueryAns exampleQueryLocs exampleRef x = true :=
        (localQueryAns_exampleRef_eq_true_iff x).mpr hx
      cases y <;> simp [hx, hq]
    · have hq : localQueryAns exampleQueryLocs exampleRef x = false :=
        Bool.eq_false_iff.mpr ((localQueryAns_exampleRef_eq_true_iff x).not.mpr hx)
      cases y <;> simp [hx, hq]
  · rw [localMech2_exampleCase1_apply, hr]
    by_cases hx : x 0 = .A ∧ x 1 = .T
    · have hq : localQueryAns exampleQueryLocs exampleRef x = true :=
        (localQueryAns_exampleRef_eq_true_iff x).mpr hx
      cases y <;> simp [hx, hq]
    · have hq : localQueryAns exampleQueryLocs exampleRef x = false :=
        Bool.eq_false_iff.mpr ((localQueryAns_exampleRef_eq_true_iff x).not.mpr hx)
      cases y <;> simp [hx, hq]

/-! #### Case 2: Overlapping Sensitive Locations $\mathcal{S} \cap \mathcal{L} \neq \emptyset$ -/

/-- Non-sensitive queried locations in Case 2 equal `{0}`. -/
theorem nonSensitiveQueryLocs_exampleCase2 :
    nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs = {0} := by
  ext i
  rw [mem_nonSensitiveQueryLocs, Finset.mem_singleton]
  fin_cases i <;> simp [exampleQueryLocs_def, exampleCase2SensitiveLocs_def]

/-- Overlap locations in Case 2 equal `{1}`. -/
theorem overlapLocs_exampleCase2 :
    overlapLocs exampleQueryLocs exampleCase2SensitiveLocs = {1} := by
  ext i
  rw [mem_overlapLocs, Finset.mem_singleton]
  fin_cases i <;> simp [exampleQueryLocs_def, exampleCase2SensitiveLocs_def]

private lemma nonSensitive_exampleCase2_restrict_iff (v : exampleQueryLocs → GenomicBase)
    (x : Fin 4 → GenomicBase) :
    (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x =
        restrictRefNonSensitive exampleQueryLocs exampleCase2SensitiveLocs v ↔
      x 0 = v ⟨0, by decide⟩ := by
  constructor
  · intro h
    have h0 := congrFun h ⟨0, mem_ns2_0⟩
    simpa [Finset.restrict_def, restrictRefNonSensitive_apply] using h0
  · intro h0
    funext ⟨i, hi⟩
    have hi0 := mem_ns2_eq hi
    subst hi0
    simpa [Finset.restrict_def] using h0

private lemma overlapMismatchProb_exampleCase2_eq (P : PMF (Fin 4 → GenomicBase))
    (v : exampleQueryLocs → GenomicBase) :
    overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs v =
      1 - blockProb P {1} (fun _ ↦ v ⟨1, by decide⟩) := by
  classical
  rw [overlapMismatchProb_def]
  have hmem1 : (1 : Fin 4) ∈ overlapLocs exampleQueryLocs exampleCase2SensitiveLocs :=
    mem_overlapLocs.mpr ⟨by decide, by decide⟩
  have hblock :
      blockProb P (overlapLocs exampleQueryLocs exampleCase2SensitiveLocs)
          (restrictRefOverlap exampleQueryLocs exampleCase2SensitiveLocs v) =
        blockProb P {1} (fun _ ↦ v ⟨1, by decide⟩) := by
    simp only [blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype]
    congr 1
    refine congrArg Finset.univ.sum (funext fun x ↦ ?_)
    have heq :
        (restrictRefOverlap exampleQueryLocs exampleCase2SensitiveLocs v =
          (overlapLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x) ↔
          ((fun _ : ({1} : Finset (Fin 4)) ↦ v ⟨1, by decide⟩) =
            ({1} : Finset (Fin 4)).restrict x) := by
      constructor
      · intro h
        funext ⟨i, hi⟩
        have hi1 : i = 1 := Finset.mem_singleton.mp hi
        subst hi1
        have h1 := congrFun h ⟨1, hmem1⟩
        simpa [Finset.restrict_def, restrictRefOverlap_apply] using h1
      · intro h
        funext ⟨i, hi⟩
        have hi1 : i = 1 := by
          have : i ∈ ({1} : Finset (Fin 4)) := overlapLocs_exampleCase2 ▸ hi
          exact Finset.mem_singleton.mp this
        subst hi1
        have h1 := congrFun h ⟨1, by decide⟩
        simpa [Finset.restrict_def, restrictRefOverlap_apply] using h1
    by_cases h1 :
        restrictRefOverlap exampleQueryLocs exampleCase2SensitiveLocs v =
          (overlapLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x
    · have h2 := heq.mp h1
      simp [h1, h2]
    · have h2 : ¬ ((fun _ : ({1} : Finset (Fin 4)) ↦ v ⟨1, by decide⟩) =
          ({1} : Finset (Fin 4)).restrict x) := fun h2 ↦ h1 (heq.mpr h2)
      simp [h1, h2]
  rw [hblock]

/-- In Case 2 (`S ∩ L = {1}`), the overlap mismatch probability for `exampleRef` equals
`1 - blockProb P {1} (fun _ ↦ .T)`. -/
theorem overlapMismatchProb_exampleCase2 (P : PMF (Fin 4 → GenomicBase)) :
    overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef =
      1 - blockProb P {1} (fun _ ↦ .T) := by
  simpa using overlapMismatchProb_exampleCase2_eq P exampleRef

/-- In Case 2 (`S ∩ L = {1}`), the overlap mismatch probability for `exampleRefAA` equals
`1 - blockProb P {1} (fun _ ↦ .A)`. -/
theorem overlapMismatchProb_exampleCase2_refAA (P : PMF (Fin 4 → GenomicBase)) :
    overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRefAA =
      1 - blockProb P {1} (fun _ ↦ .A) := by
  simpa using overlapMismatchProb_exampleCase2_eq P exampleRefAA

/-- Pointwise release probabilities of `localMech1` in Case 2
($\mathcal{S} \cap \mathcal{L} \neq \emptyset$). -/
theorem localMech1_exampleCase2_apply (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase) (y : Bool) :
    (localMech1 P exampleQueryLocs exampleCase2SensitiveLocs exampleRef x y).toReal =
      let r := dependenceRatio P exampleQueryLocs exampleCase2SensitiveLocs
        ((nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x)
        (exampleCase2SensitiveLocs.restrict x)
      if x 0 = .A ∧
          overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef ≤ 1 / 2 then
        (if y then r else 1 - r)
      else
        (if y then 0 else 1) := by
  rw [toReal_localMech1_apply, localMech1Prob_def]
  have hmatch := nonSensitive_exampleCase2_restrict_iff exampleRef x
  simp only [exampleRef_zero] at hmatch
  by_cases hcond : x 0 = .A ∧
      overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef ≤ 1 / 2
  · have hm : (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x =
        restrictRefNonSensitive exampleQueryLocs exampleCase2SensitiveLocs exampleRef :=
      hmatch.mpr hcond.1
    simp only [hcond, hm, and_self, ↓reduceIte]
  · have hneg : ¬ ((nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x =
        restrictRefNonSensitive exampleQueryLocs exampleCase2SensitiveLocs exampleRef ∧
        overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef ≤ 1 / 2) :=
      fun ⟨hm, hE⟩ ↦ hcond ⟨hmatch.mp hm, hE⟩
    simp only [hcond, hneg, ↓reduceIte, sub_zero]

/-- Pointwise release probabilities of `localMech2` in Case 2
($\mathcal{S} \cap \mathcal{L} \neq \emptyset$). -/
theorem localMech2_exampleCase2_apply (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase) (y : Bool) :
    (localMech2 P exampleQueryLocs exampleCase2SensitiveLocs exampleRef x y).toReal =
      let r := dependenceRatio P exampleQueryLocs exampleCase2SensitiveLocs
        ((nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x)
        (exampleCase2SensitiveLocs.restrict x)
      if x 0 = .A ∧
          overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef ≤ 1 / 2 then
        (if y then 1 else 0)
      else
        (if y then 1 - r else r) := by
  rw [toReal_localMech2_apply, localMech2Prob_def]
  have hmatch := nonSensitive_exampleCase2_restrict_iff exampleRef x
  simp only [exampleRef_zero] at hmatch
  by_cases hcond : x 0 = .A ∧
      overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef ≤ 1 / 2
  · have hm : (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x =
        restrictRefNonSensitive exampleQueryLocs exampleCase2SensitiveLocs exampleRef :=
      hmatch.mpr hcond.1
    simp only [hcond, hm, and_self, ↓reduceIte, sub_self]
  · have hneg : ¬ ((nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x =
        restrictRefNonSensitive exampleQueryLocs exampleCase2SensitiveLocs exampleRef ∧
        overlapMismatchProb P exampleQueryLocs exampleCase2SensitiveLocs exampleRef ≤ 1 / 2) :=
      fun ⟨hm, hE⟩ ↦ hcond ⟨hmatch.mp hm, hE⟩
    simp only [hcond, hneg, ↓reduceIte, sub_sub_cancel]

/-- When `dependenceRatio = 0` in Case 2, `localMech1` releases `false` and `localMech2` releases
`true` deterministically. -/
theorem localMech_exampleCase2_of_dependenceRatio_eq_zero (P : PMF (Fin 4 → GenomicBase))
    (x : Fin 4 → GenomicBase)
    (hr : dependenceRatio P exampleQueryLocs exampleCase2SensitiveLocs
      ((nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict x)
      (exampleCase2SensitiveLocs.restrict x) = 0) :
    localMech1 P exampleQueryLocs exampleCase2SensitiveLocs exampleRef x = PMF.pure false ∧
      localMech2 P exampleQueryLocs exampleCase2SensitiveLocs exampleRef x = PMF.pure true := by
  refine ⟨pmf_eq_pure_of_bernoulli_eq fun y ↦ ?_, pmf_eq_pure_of_bernoulli_eq fun y ↦ ?_⟩
  · rw [localMech1_exampleCase2_apply, hr]
    cases y <;> simp
  · rw [localMech2_exampleCase2_apply, hr]
    cases y <;> simp

end IllustrativeExample

end Papers.arxiv_2202_01806
end
end
