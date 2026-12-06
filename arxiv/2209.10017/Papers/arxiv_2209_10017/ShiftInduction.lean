module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.EntropyIdentities

/-!
# Shift Induction for Layered Compress-Forward Rate Regions

This module formalizes Claims 4.3, 4.4, 4.5, 4.6, 4.7 (with the repaired conditioning monotonicity
direction `≤`) and Lemma 4 (`\label{induction}`, `\label{inductionupdate}`) from Section VI
(Proof of Theorem 1) of the paper, establishing that shifting a layering `L` along a maximal
violating relay subset `U` renders `(relayNodes d \ U) ∪ Z` valid for the shifted layering
`shiftLayering L U` whenever `Z` was valid for `L`.

## Main declarations

- `Papers.arxiv_2209_10017.shiftLayering_empty`,
  `Papers.arxiv_2209_10017.layerRateBound_empty`: empty-shift and empty-set identities.
- `Papers.arxiv_2209_10017.condSet_shift_of_disjoint`,
  `Papers.arxiv_2209_10017.layerCondEntropy_shift_disjoint`: Claim 4.3 for disjoint sets
  `Disjoint S U`.
- `Papers.arxiv_2209_10017.layerCondEntropy_union_activeSet`: Claim 4.4 splitting
  $h[A_l(U \cup S) \mid \tilde{A}_l(U \cup S)]$.
- `Papers.arxiv_2209_10017.isValidSubset_sdiff_of_maximalViolating`: Case 1 of Lemma 4,
  showing `relayNodes d \ U` is valid for `shiftLayering L U`.
- `Papers.arxiv_2209_10017.layerCondEntropy_split_sdiff_inter`,
  `Papers.arxiv_2209_10017.layerCondEntropy_shift_inter_sdiff`,
  `Papers.arxiv_2209_10017.layerCondEntropy_shift_inter_le`: Claims 4.5, 4.6, and 4.7
  (repaired `≤` monotonicity inequality).
- `Papers.arxiv_2209_10017.isValidSubset_shift_union`,
  `Papers.arxiv_2209_10017.isValidSubset_validSeq`: Lemma 4 (`\label{induction}`) and inductive
  validity along `shiftLayeringSeq` and `validSeq`.

## Source correspondence

In `arXiv:2209.10017`:
- `induction.tex:45-84` (`\label{induction8}`): `condSet_shift_of_disjoint`,
  `layerCondEntropy_shift_disjoint` (Claim 4.3).
- `induction.tex:85-136` (`\label{induction9}`, `\label{lemmaU1}`–`\label{lemmaU3b}`):
  `layerCondEntropy_union_activeSet` (Claim 4.4) and `isValidSubset_sdiff_of_maximalViolating`
  (Lemma 4 Case 1).
- `induction.tex:138-288` (`\label{lemmaVprep1}`, `\label{lemmaV1}`, `\label{lemmaV2}`,
  `\label{induction19}`): `layerCondEntropy_split_sdiff_inter` (Claim 4.5),
  `layerCondEntropy_shift_inter_sdiff` (Claim 4.6), and `layerCondEntropy_shift_inter_le`
  (Claim 4.7).
- `induction.tex:1-4`, `322-327` (`\label{induction}`, `\label{inductionupdate}`):
  `isValidSubset_shift_union`, `isValidSubset_validSeq`.

## Formalization notes

- In `induction.tex:262-263` (Claim 4.7), the inequality is printed as `≥` instead of `≤`;
  conditioning on a superset cannot increase discrete conditional entropy, and the true `≤`
  direction is proved in `layerCondEntropy_shift_inter_le` and suffices for Lemma 4 Case 2.
- In `induction.tex:139` (`\label{lemmaVprep1}`), strict `<` requires `(S \ U).Nonempty`; when
  `S \ U = ∅`, both sides vanish, giving `≤` uniformly.
- In `induction.tex:3` (`\label{induction}`), validity of `(S(d) \ U) ∪ Z` is established as an
  inclusion (`IsValidSubset`), not equality with the largest valid set `Z'`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section ShiftHelpers

private lemma heq_fin_fun {α : Type*} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) (hfg : ∀ r : Fin n₁, f₁ r = f₂ (Fin.cast h r)) :
    HEq f₁ f₂ := by
  subst h
  exact heq_of_eq (funext hfg)

/-- Shifting a layering by `∅` leaves it unchanged. -/
@[simp] theorem shiftLayering_empty {d : ℕ} (L : Layering d) : shiftLayering L ∅ = L := by
  have hnum : (shiftLayering L ∅).numLayers = L.numLayers := by
    rw [numLayers_shiftLayering, shiftNumLayers_def]
    simp [Finset.disjoint_empty_right]
  refine Layering.ext hnum (heq_fin_fun hnum _ _ fun r ↦ ?_)
  rw [← Layering.layerSet_coe, layerSet_shiftLayering]
  simp only [Finset.sdiff_empty, Finset.inter_empty, Finset.union_empty]
  exact L.layerSet_coe (Fin.cast hnum r)

/-- At `S = ∅`, the layering rate bound `layerRateBound P L ∅` vanishes. -/
@[simp] theorem layerRateBound_empty {d : ℕ} {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) :
    layerRateBound P L ∅ = 0 := by
  rw [layerRateBound_def, sumNodeJointEntropyBits_empty, Finset.sum_eq_zero]
  · ring
  · intro l _; exact layerCondEntropy_activeSet_empty P L l

end ShiftHelpers

section ShiftClaims

variable {d : ℕ} {X Y Yhat : Fin d → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]

/-- Conditioning set identity (`\label{claim3c1}`) under `Disjoint S U`:
`(shiftLayering L U).condSet S k = L.condSet S k \ L.activeSet U k`. -/
theorem condSet_shift_of_disjoint (L : Layering d) {S U : Finset (Fin d)}
    (hdisj : Disjoint S U) (k : ℤ) :
    (shiftLayering L U).condSet S k = L.condSet S k \ L.activeSet U k := by
  rw [Layering.condSet_def, ← prefixLayers_shift L U k,
    activeSet_shift_eq_of_disjoint L hdisj k, Layering.condSet_def]
  ext i
  simp only [Finset.mem_sdiff]
  tauto

/-- **Claim 4.3** (`induction.tex:45-84`, `\label{induction8}`): when `Disjoint S U`, for every
`k : ℤ`,
`layerCondEntropy ... ((shiftLayering L U).activeSet S) ((shiftLayering L U).condSet S) k`
equals `layerCondEntropy ... (fun q ↦ L.activeSet S q \ L.activeSet U q)
(fun q ↦ L.condSet S q \ L.activeSet U q) k`. -/
theorem layerCondEntropy_shift_disjoint
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) {S U : Finset (Fin d)} (hdisj : Disjoint S U) (k : ℤ) :
    layerCondEntropy (shiftLayering L U).three_le P
        ((shiftLayering L U).activeSet S) ((shiftLayering L U).condSet S) k =
      layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet S q \ L.activeSet U q)
        (fun q ↦ L.condSet S q \ L.activeSet U q) k :=
  layerCondEntropy_congr L.three_le P
    (activeSet_sdiff_eq_shift_of_disjoint L hdisj k).symm
    (activeSet_sdiff_eq_shift_of_disjoint L hdisj (k - 1)).symm
    (condSet_shift_of_disjoint L hdisj k)
    (condSet_shift_of_disjoint L hdisj (k - 1))

private lemma condSet_union_eq_condSet_sdiff (L : Layering d) (U S : Finset (Fin d)) (q : ℤ) :
    L.condSet U q \ (L.activeSet S q \ L.activeSet U q) = L.condSet (U ∪ S) q := by
  rw [Layering.condSet_def, Layering.condSet_def, L.activeSet_union]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private lemma condSet_sdiff_activeSet_eq (L : Layering d) (U S : Finset (Fin d)) (q : ℤ) :
    L.condSet S q \ L.activeSet U q = L.condSet (U ∪ S) q := by
  rw [Layering.condSet_def, Layering.condSet_def, L.activeSet_union]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- **Claim 4.4** (`induction.tex:85-123`, `\label{induction9}`): for all `S U : Finset (Fin d)`
and `l : ℤ`,
$h[A_l(U \cup S) \mid \tilde{A}_l(U \cup S)] = h[A_l(U) \mid \tilde{A}_l(U)] +
h[A_l(S) \setminus A_l(U) \mid \tilde{A}_l(S) \setminus A_l(U)]$. -/
theorem layerCondEntropy_union_activeSet
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (U S : Finset (Fin d)) (l : ℤ) :
    layerCondEntropy L.three_le P (L.activeSet (U ∪ S)) (L.condSet (U ∪ S)) l =
      layerCondEntropy L.three_le P (L.activeSet U) (L.condSet U) l +
        layerCondEntropy L.three_le P
          (fun q ↦ L.activeSet S q \ L.activeSet U q)
          (fun q ↦ L.condSet S q \ L.activeSet U q) l := by
  have h32 : ∀ q : ℤ, L.activeSet S q \ L.activeSet U q ⊆ L.condSet U q := by
    intro q i hi
    rw [Finset.mem_sdiff] at hi
    rw [L.condSet_def, Finset.mem_sdiff]
    exact ⟨L.activeSet_subset_prefixLayers S q hi.1, hi.2⟩
  have h12 : ∀ q : ℤ, Disjoint (L.activeSet U q) (L.condSet U q) :=
    fun q ↦ L.disjoint_activeSet_condSet U q
  have hclaim := layerCondEntropy_claim1 L.three_le P (L.activeSet U) (L.condSet U)
    (fun q ↦ L.activeSet S q \ L.activeSet U q) l (h32 l) (h32 (l - 1)) (h12 l) (h12 (l - 1))
  have hL : layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet U q ∪ (L.activeSet S q \ L.activeSet U q))
        (fun q ↦ L.condSet U q \ (L.activeSet S q \ L.activeSet U q)) l =
      layerCondEntropy L.three_le P (L.activeSet (U ∪ S)) (L.condSet (U ∪ S)) l :=
    layerCondEntropy_congr L.three_le P
      (by rw [L.activeSet_union, Finset.union_sdiff_self_eq_union])
      (by rw [L.activeSet_union, Finset.union_sdiff_self_eq_union])
      (condSet_union_eq_condSet_sdiff L U S l)
      (condSet_union_eq_condSet_sdiff L U S (l - 1))
  have hR : layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet S q \ L.activeSet U q)
        (fun q ↦ L.condSet U q \ (L.activeSet S q \ L.activeSet U q)) l =
      layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet S q \ L.activeSet U q)
        (fun q ↦ L.condSet S q \ L.activeSet U q) l :=
    layerCondEntropy_congr L.three_le P rfl rfl
      ((condSet_union_eq_condSet_sdiff L U S l).trans (condSet_sdiff_activeSet_eq L U S l).symm)
      ((condSet_union_eq_condSet_sdiff L U S (l - 1)).trans
        (condSet_sdiff_activeSet_eq L U S (l - 1)).symm)
  rw [hL, hR] at hclaim
  exact hclaim.symm

private lemma sum_layerCondEntropy_shift_disjoint_add
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) {U S : Finset (Fin d)} (hdisj : Disjoint S U) :
    ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (U ∪ S)) (L.condSet (U ∪ S)) l =
      (∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet U) (L.condSet U) l) +
      (∑ l ∈ Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ),
        layerCondEntropy (shiftLayering L U).three_le P
          ((shiftLayering L U).activeSet S) ((shiftLayering L U).condSet S) l) := by
  have hL_sum : ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (U ∪ S)) (L.condSet (U ∪ S)) l =
      (∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet U) (L.condSet U) l) +
      (∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy (shiftLayering L U).three_le P
          ((shiftLayering L U).activeSet S) ((shiftLayering L U).condSet S) l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [layerCondEntropy_union_activeSet P L U S l,
      layerCondEntropy_shift_disjoint P L hdisj l]
  rw [hL_sum]
  congr 1
  rcases Nat.eq_or_lt_of_le (numLayers_shiftLayering_bounds L U).1 with hEq | hLt
  · rw [← hEq]
  · have hEq : (shiftLayering L U).numLayers = L.numLayers + 1 := by
      have hU := (numLayers_shiftLayering_bounds L U).2
      omega
    have hIcc : Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ) =
        insert ((L.numLayers : ℤ) + 1) (Finset.Icc (0 : ℤ) (L.numLayers : ℤ)) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert, hEq]
      omega
    have hnot : (L.numLayers : ℤ) + 1 ∉ Finset.Icc (0 : ℤ) (L.numLayers : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have htop_zero : layerCondEntropy (shiftLayering L U).three_le P
        ((shiftLayering L U).activeSet S) ((shiftLayering L U).condSet S)
        ((L.numLayers : ℤ) + 1) = 0 := by
      apply layerCondEntropy_eq_zero_of_empty
      · rw [activeSet_shift_eq_of_disjoint L hdisj]
        exact L.activeSet_of_ge S (by omega)
      · rw [add_sub_cancel_right, activeSet_shift_eq_of_disjoint L hdisj]
        exact L.activeSet_of_ge S le_rfl
    rw [hIcc, Finset.sum_insert hnot, htop_zero, zero_add]

private lemma layerRateBound_union_eq_add_shift
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) {U S : Finset (Fin d)} (hdisj : Disjoint S U) :
    layerRateBound P L (U ∪ S) =
      layerRateBound P L U + layerRateBound P (shiftLayering L U) S := by
  rw [layerRateBound_def, layerRateBound_def, layerRateBound_def,
    sumNodeJointEntropyBits_union_of_disjoint P hdisj.symm,
    sum_layerCondEntropy_shift_disjoint_add P L hdisj]
  ring

/-- **Lemma 4, Case 1** (`induction.tex:11-35`, `124-136`): for any maximal violating set `U`
of `L` and `Rhat`, any nonempty subset `S ⊆ relayNodes d` disjoint from `U` satisfies
`rateSum Rhat S < layerRateBound P (shiftLayering L U) S`. -/
theorem rateSum_lt_layerRateBound_shift_of_disjoint
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {L : Layering d} {Rhat : relayNodes d → ℝ} {U S : Finset (Fin d)}
    (hU : IsMaximalViolatingSet P L Rhat U) (hS_rel : S ⊆ relayNodes d)
    (hS_ne : S.Nonempty) (hdisj : Disjoint S U) :
    rateSum Rhat S < layerRateBound P (shiftLayering L U) S := by
  by_contra hnot
  push Not at hnot
  rw [isMaximalViolatingSet_iff] at hU
  have hU_viol := isViolatingSet_iff.mp hU.1
  have hUS_sub : U ⊂ U ∪ S := by
    rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
    obtain ⟨a, haS⟩ := hS_ne
    exact ⟨a, Finset.mem_union_right U haS, Finset.disjoint_left.mp hdisj haS⟩
  have hUS_viol : IsViolatingSet P L Rhat (U ∪ S) := by
    rw [isViolatingSet_iff]
    refine ⟨Finset.union_subset hU_viol.1 hS_rel, hU_viol.2.1.mono Finset.subset_union_left, ?_⟩
    rw [layerRateBound_union_eq_add_shift P L hdisj, rateSum_union_of_disjoint Rhat hdisj.symm]
    linarith [hU_viol.2.2, hnot]
  exact hU.2 (U ∪ S) hUS_sub hUS_viol

/-- Under `IsMaximalViolatingSet P L Rhat U`, the complement `relayNodes d \ U` is valid for
`shiftLayering L U`. -/
theorem isValidSubset_sdiff_of_maximalViolating
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {L : Layering d} {Rhat : relayNodes d → ℝ} {U : Finset (Fin d)}
    (hU : IsMaximalViolatingSet P L Rhat U) :
    IsValidSubset P (shiftLayering L U) Rhat (relayNodes d \ U) := by
  rw [isValidSubset_iff]
  refine ⟨Finset.sdiff_subset, fun S hS_sub hS_ne ↦ ?_⟩
  have hS_rel : S ⊆ relayNodes d := hS_sub.trans Finset.sdiff_subset
  have hdisj : Disjoint S U := Finset.sdiff_disjoint.mono_left hS_sub
  exact rateSum_lt_layerRateBound_shift_of_disjoint P hU hS_rel hS_ne hdisj

private lemma condSet_split_sdiff_inter_eq (L' : Layering d) (S U : Finset (Fin d)) (q : ℤ) :
    L'.condSet (S \ U) q \ (L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q) =
      L'.condSet S q := by
  rw [Layering.condSet_def, Layering.condSet_def, L'.activeSet_def, L'.activeSet_def,
    L'.activeSet_def]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

private lemma condSet_inter_sdiff_eq (L' : Layering d) (S U : Finset (Fin d)) (q : ℤ) :
    L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q =
      L'.condSet (S \ U) q \ (L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q) := by
  rw [Layering.condSet_def, Layering.condSet_def, L'.activeSet_def, L'.activeSet_def]
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- **Claim 4.5 (layerwise entropy identity)** (`induction.tex:165-217`, `\label{induction10}`,
`\label{induction11}`): splitting `S = (S \ U) ∪ (S ∩ U)` in the shifted layering `L'`. -/
theorem layerCondEntropy_split_sdiff_inter
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L' : Layering d) (S U : Finset (Fin d)) (l : ℤ) :
    layerCondEntropy L'.three_le P (L'.activeSet (S \ U)) (L'.condSet (S \ U)) l +
      layerCondEntropy L'.three_le P
        (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
        (fun q ↦ L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q) l =
      layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l := by
  have h32 : ∀ q : ℤ, L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q ⊆ L'.condSet (S \ U) q := by
    intro q i hi
    rw [Finset.mem_sdiff] at hi
    rw [L'.condSet_def, Finset.mem_sdiff]
    exact ⟨L'.activeSet_subset_prefixLayers (S ∩ U) q hi.1, hi.2⟩
  have h12 : ∀ q : ℤ, Disjoint (L'.activeSet (S \ U) q) (L'.condSet (S \ U) q) :=
    fun q ↦ L'.disjoint_activeSet_condSet (S \ U) q
  have hclaim := layerCondEntropy_claim1 L'.three_le P
    (L'.activeSet (S \ U)) (L'.condSet (S \ U))
    (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
    l (h32 l) (h32 (l - 1)) (h12 l) (h12 (l - 1))
  have hM : layerCondEntropy L'.three_le P
        (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
        (fun q ↦ L'.condSet (S \ U) q \ (L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)) l =
      layerCondEntropy L'.three_le P
        (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
        (fun q ↦ L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q) l :=
    layerCondEntropy_congr L'.three_le P rfl rfl
      (condSet_inter_sdiff_eq L' S U l).symm
      (condSet_inter_sdiff_eq L' S U (l - 1)).symm
  have hR : layerCondEntropy L'.three_le P
        (fun q ↦ L'.activeSet (S \ U) q ∪
          (L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q))
        (fun q ↦ L'.condSet (S \ U) q \
          (L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)) l =
      layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l :=
    layerCondEntropy_congr L'.three_le P
      (by rw [Finset.union_sdiff_self_eq_union, ← L'.activeSet_union, Finset.sdiff_union_inter])
      (by rw [Finset.union_sdiff_self_eq_union, ← L'.activeSet_union, Finset.sdiff_union_inter])
      (condSet_split_sdiff_inter_eq L' S U l)
      (condSet_split_sdiff_inter_eq L' S U (l - 1))
  rw [hM, hR] at hclaim
  exact hclaim

private lemma shift_activeSet_inter_sdiff_eq (L : Layering d) (S U : Finset (Fin d)) (q : ℤ) :
    (shiftLayering L U).activeSet (S ∩ U) q \ (shiftLayering L U).activeSet (S \ U) q =
      L.activeSet (S ∩ U) (q - 1) := by
  rw [← activeSet_pred_inter_eq_shift L S U q, activeSet_shift_sdiff L S U q,
    Finset.sdiff_eq_self_iff_disjoint]
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  obtain ⟨_, _, h1⟩ := L.mem_activeSet_iff.mp hi1
  obtain ⟨_, _, h2⟩ := L.mem_activeSet_iff.mp hi2
  omega

private lemma shift_condSet_inter_sdiff_eq (L : Layering d) (S U : Finset (Fin d)) (q : ℤ) :
    (shiftLayering L U).condSet (S ∩ U) q \ (shiftLayering L U).activeSet (S \ U) q =
      (shiftLayering L U).condSet (S \ U) q \ L.activeSet (S ∩ U) (q - 1) := by
  rw [Layering.condSet_def, Layering.condSet_def, ← activeSet_pred_inter_eq_shift L S U q]
  ext i
  simp only [Finset.mem_sdiff]
  tauto

/-- **Claim 4.6** (`induction.tex:220-257`, `\label{induction19}`): for all `S U : Finset (Fin d)`
and `l : ℤ`,
$h[A'_l(S \cap U) \setminus A'_l(S \setminus U) \mid \tilde{A}'_l(S \cap U) \setminus
A'_l(S \setminus U)] = h[A_{l-1}(S \cap U) \mid \tilde{A}'_l(S \setminus U) \setminus
A_{l-1}(S \cap U)]$. -/
theorem layerCondEntropy_shift_inter_sdiff
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S U : Finset (Fin d)) (l : ℤ) :
    layerCondEntropy (shiftLayering L U).three_le P
        (fun q ↦ (shiftLayering L U).activeSet (S ∩ U) q \
          (shiftLayering L U).activeSet (S \ U) q)
        (fun q ↦ (shiftLayering L U).condSet (S ∩ U) q \
          (shiftLayering L U).activeSet (S \ U) q) l =
      layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet (S ∩ U) (q - 1))
        (fun q ↦ (shiftLayering L U).condSet (S \ U) q \ L.activeSet (S ∩ U) (q - 1)) l :=
  layerCondEntropy_congr L.three_le P
    (shift_activeSet_inter_sdiff_eq L S U l)
    (shift_activeSet_inter_sdiff_eq L S U (l - 1))
    (shift_condSet_inter_sdiff_eq L S U l)
    (shift_condSet_inter_sdiff_eq L S U (l - 1))

private lemma condSet_inter_subset_shift_condSet_sdiff (L : Layering d) (S U : Finset (Fin d))
    (q : ℤ) :
    L.condSet (S ∩ U) (q - 1) ⊆
      (shiftLayering L U).condSet (S \ U) q \ L.activeSet (S ∩ U) (q - 1) := by
  intro i hi
  rw [L.mem_condSet_iff] at hi
  obtain ⟨hrel, hle, hnot⟩ := hi
  refine Finset.mem_sdiff.mpr ⟨?_, fun hiA ↦ ?_⟩
  · rw [Layering.condSet_def, ← prefixLayers_shift L U q, activeSet_shift_sdiff L S U q]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, fun hiU ↦ ?_⟩, fun hiS ↦ ?_⟩
    · exact L.mem_prefixLayers_iff.mpr ⟨hrel, by omega⟩
    · obtain ⟨_, _, heq⟩ := L.mem_activeSet_iff.mp hiU; omega
    · obtain ⟨_, _, heq⟩ := L.mem_activeSet_iff.mp hiS; omega
  · obtain ⟨hiSU, _, heq⟩ := L.mem_activeSet_iff.mp hiA
    exact hnot ⟨hiSU, heq⟩

/-- **Claim 4.7 (repaired)** (`induction.tex:259-288`): for all `S U : Finset (Fin d)` and `l : ℤ`,
$h[A_{l-1}(S \cap U) \mid \tilde{A}'_l(S \setminus U) \setminus A_{l-1}(S \cap U)] \le
h[A_{l-1}(S \cap U) \mid \tilde{A}_{l-1}(S \cap U)]$.
The printed inequality `≥` in `induction.tex:262-263` is reversed; conditioning on a superset
cannot increase conditional entropy, and this `≤` direction implies Lemma 4 Case 2. -/
theorem layerCondEntropy_shift_inter_le
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S U : Finset (Fin d)) (l : ℤ) :
    layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet (S ∩ U) (q - 1))
        (fun q ↦ (shiftLayering L U).condSet (S \ U) q \ L.activeSet (S ∩ U) (q - 1)) l ≤
      layerCondEntropy L.three_le P (L.activeSet (S ∩ U)) (L.condSet (S ∩ U)) (l - 1) := by
  have hmono : layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet (S ∩ U) (q - 1))
        (fun q ↦ (shiftLayering L U).condSet (S \ U) q \ L.activeSet (S ∩ U) (q - 1)) l ≤
      layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet (S ∩ U) (q - 1)) (fun q ↦ L.condSet (S ∩ U) (q - 1)) l :=
    layerCondEntropy_mono_cond L.three_le P rfl rfl
      (condSet_inter_subset_shift_condSet_sdiff L S U l)
      (condSet_inter_subset_shift_condSet_sdiff L S U (l - 1))
  have hidx : layerCondEntropy L.three_le P
        (fun q ↦ L.activeSet (S ∩ U) (q - 1)) (fun q ↦ L.condSet (S ∩ U) (q - 1)) l =
      layerCondEntropy L.three_le P (L.activeSet (S ∩ U)) (L.condSet (S ∩ U)) (l - 1) :=
    layerCondEntropy_congr_idx L.three_le P rfl rfl rfl rfl
  exact hmono.trans_eq hidx

private lemma sum_shift_layerCondEntropy_inter_le
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S U : Finset (Fin d)) :
    ∑ l ∈ Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ),
        layerCondEntropy (shiftLayering L U).three_le P
          (fun q ↦ (shiftLayering L U).activeSet (S ∩ U) q \
            (shiftLayering L U).activeSet (S \ U) q)
          (fun q ↦ (shiftLayering L U).condSet (S ∩ U) q \
            (shiftLayering L U).activeSet (S \ U) q) l ≤
      ∑ q ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (S ∩ U)) (L.condSet (S ∩ U)) q := by
  have hstep1 : ∑ l ∈ Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ),
        layerCondEntropy (shiftLayering L U).three_le P
          (fun q ↦ (shiftLayering L U).activeSet (S ∩ U) q \
            (shiftLayering L U).activeSet (S \ U) q)
          (fun q ↦ (shiftLayering L U).condSet (S ∩ U) q \
            (shiftLayering L U).activeSet (S \ U) q) l ≤
      ∑ l ∈ Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (S ∩ U)) (L.condSet (S ∩ U)) (l - 1) := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [layerCondEntropy_shift_inter_sdiff]
    exact layerCondEntropy_shift_inter_le P L S U l
  refine hstep1.trans ?_
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩
  rw [← Finset.add_sum_erase _ _ h0_mem,
    layerCondEntropy_activeSet_eq_zero_of_lt P L (S ∩ U) (by omega), zero_add]
  have hmap : ∑ l ∈ (Finset.Icc (0 : ℤ) ((shiftLayering L U).numLayers : ℤ)).erase 0,
        layerCondEntropy L.three_le P (L.activeSet (S ∩ U)) (L.condSet (S ∩ U)) (l - 1) =
      ∑ q ∈ Finset.Icc (0 : ℤ) (((shiftLayering L U).numLayers : ℤ) - 1),
        layerCondEntropy L.three_le P (L.activeSet (S ∩ U)) (L.condSet (S ∩ U)) q := by
    refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ (fun a _ b _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro l hl
      rw [Finset.mem_erase, Finset.mem_Icc] at hl
      rw [Finset.mem_Icc]; omega
    · intro q hq
      rw [Finset.mem_Icc] at hq
      refine ⟨q + 1, ?_, by ring⟩
      rw [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ ↦ layerCondEntropy_nonneg _ _ _ _ _)
  intro q hq
  rw [Finset.mem_Icc] at hq ⊢
  have hbd := (numLayers_shiftLayering_bounds L U).2
  omega

/-- **Lemma 4** (`induction.tex:1-4`, `\label{induction}`, `\label{inductionupdate}`): if `U` is a
maximal violating set for `L` and `Rhat`, and `Z` is valid for `L` and `Rhat`, then
`(relayNodes d \ U) ∪ Z` is valid for `shiftLayering L U` and `Rhat`. -/
theorem isValidSubset_shift_union
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {L : Layering d} {Rhat : relayNodes d → ℝ} {U Z : Finset (Fin d)}
    (hU : IsMaximalViolatingSet P L Rhat U) (hZ : IsValidSubset P L Rhat Z) :
    IsValidSubset P (shiftLayering L U) Rhat ((relayNodes d \ U) ∪ Z) := by
  let L' := shiftLayering L U
  rw [isValidSubset_iff] at hZ ⊢
  refine ⟨Finset.union_subset Finset.sdiff_subset hZ.1, fun S hS_sub hS_ne ↦ ?_⟩
  have hS_rel : S ⊆ relayNodes d := hS_sub.trans (Finset.union_subset Finset.sdiff_subset hZ.1)
  by_cases hinter : (S ∩ U).Nonempty
  · by_contra hviol
    push Not at hviol
    have hsdiff_le : rateSum Rhat (S \ U) ≤ layerRateBound P L' (S \ U) := by
      by_cases hsdiff_ne : (S \ U).Nonempty
      · exact ((isValidSubset_iff.mp (isValidSubset_sdiff_of_maximalViolating P hU)).2 (S \ U)
          (Finset.sdiff_subset_sdiff hS_rel (Finset.Subset.rfl)) hsdiff_ne).le
      · rw [Finset.not_nonempty_iff_eq_empty] at hsdiff_ne
        rw [hsdiff_ne, rateSum_empty, layerRateBound_empty]
    have hsum_split : ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
          layerCondEntropy L'.three_le P (L'.activeSet S) (L'.condSet S) l =
        (∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
          layerCondEntropy L'.three_le P (L'.activeSet (S \ U)) (L'.condSet (S \ U)) l) +
        (∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
          layerCondEntropy L'.three_le P
            (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
            (fun q ↦ L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q) l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (layerCondEntropy_split_sdiff_inter P L' S U l).symm
    have hbound_split : layerRateBound P L' S = layerRateBound P L' (S \ U) +
        (sumNodeJointEntropyBits P (S ∩ U) -
          ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
            layerCondEntropy L'.three_le P
              (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
              (fun q ↦ L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q) l) := by
      rw [layerRateBound_def, layerRateBound_def, ← sumNodeJointEntropyBits_sdiff_add_inter P S U,
        hsum_split]
      ring
    have hrate_split : rateSum Rhat S = rateSum Rhat (S \ U) + rateSum Rhat (S ∩ U) :=
      (rateSum_sdiff_add_inter Rhat S U).symm
    have hcond_le := sum_shift_layerCondEntropy_inter_le P L S U
    have hinter_le : layerRateBound P L (S ∩ U) ≤ rateSum Rhat (S ∩ U) := by
      rw [layerRateBound_def]
      dsimp only [L'] at hbound_split hviol hsdiff_le hcond_le
      linarith
    have hinter_sub_Z : S ∩ U ⊆ Z := fun i hi ↦ by
      rcases Finset.mem_union.mp (hS_sub (Finset.mem_inter.mp hi).1) with hi1 | hi2
      · exact False.elim ((Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi).2)
      · exact hi2
    have hZ_lt := hZ.2 (S ∩ U) hinter_sub_Z hinter
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hinter
    have hdisj : Disjoint S U := Finset.disjoint_iff_inter_eq_empty.mpr hinter
    exact rateSum_lt_layerRateBound_shift_of_disjoint P hU hS_rel hS_ne hdisj

/-- Inductive validity along `(shiftLayeringSeq, validSeq)` (`\label{inductionupdate}`):
for every `n : ℕ`, `validSeq P Rhat L₀ n` is valid for `shiftLayeringSeq P Rhat L₀ n` and `Rhat`. -/
theorem isValidSubset_validSeq
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (Rhat : relayNodes d → ℝ) (L₀ : Layering d) (n : ℕ) :
    IsValidSubset P (shiftLayeringSeq P Rhat L₀ n) Rhat (validSeq P Rhat L₀ n) := by
  induction n with
  | zero =>
    rw [shiftLayeringSeq_zero, validSeq_zero]
    exact isValidSubset_empty P L₀ Rhat
  | succ k ih =>
    rw [shiftLayeringSeq_succ, validSeq_succ, ← violatingSeq_def]
    by_cases hmem : Rhat ∈ layerRateRegion P (shiftLayeringSeq P Rhat L₀ k)
    · have hU_empty : violatingSeq P Rhat L₀ k = ∅ := by
        rw [violatingSeq_def]
        exact maxViolatingSet_eq_empty_of_mem P (shiftLayeringSeq P Rhat L₀ k) Rhat hmem
      rw [hU_empty, shiftLayering_empty, Finset.sdiff_empty]
      rw [Finset.union_eq_left.mpr (validSeq_subset_relay P Rhat L₀ k)]
      exact isValidSubset_iff.mpr ⟨Finset.Subset.rfl, mem_layerRateRegion_iff.mp hmem⟩
    · have hU_max : IsMaximalViolatingSet P (shiftLayeringSeq P Rhat L₀ k) Rhat
          (violatingSeq P Rhat L₀ k) := by
        rw [violatingSeq_def]
        exact isMaximalViolatingSet_maxViolatingSet P (shiftLayeringSeq P Rhat L₀ k) Rhat hmem
      exact isValidSubset_shift_union P hU_max ih

end ShiftClaims

end Papers.arxiv_2209_10017
