module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zheng, Alex Infanger, and
   Peter W. Glynn, "A Short Proof of a Convex Representation for Stationary Distributions of Markov
   Chains with an Application to State Space Truncation", arXiv:2208.03446v1 (2022-08-06),
   https://arxiv.org/abs/2208.03446. Original paper copyright (c) 2022 Zeyu Zheng, Alex Infanger,
   and Peter W. Glynn, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_03446.SectionThreeEndToEnd
public import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Concrete Non-Degenerate Markov Chain Witnesses for State-Space Truncation

This module instantiates all standing and local hypotheses from Section 3 of Zeyu Zheng, Alex
Infanger, and Peter W. Glynn, *"A Short Proof of a Convex Representation for Stationary
Distributions of Markov Chains with an Application to State Space Truncation"*
(`arXiv:2208.03446v1`) simultaneously on non-degenerate finite (`Fin 4`) and countably infinite
(`ℕ`) non-reversible Markov chains, including an explicit convex-combination witness in
`dominatedInvariantMeasures G`.

General end-to-end truncation bounds (`(3.1)`, `(3.2)`, and `(13)`) live in
`Papers.«arxiv-2208.03446».SectionThreeEndToEnd`, and Section 3 counterexamples live in
`Papers.«arxiv-2208.03446».ErrataCounterexamples`.

## Main declarations

* `Papers.«arxiv-2208.03446».fin4Pstar`, `Papers.«arxiv-2208.03446».fin4PiStar`,
  `Papers.«arxiv-2208.03446».fin4Pstar_invariant`,
  `Papers.«arxiv-2208.03446».fin4Pstar_not_isReversible`, and
  `Papers.«arxiv-2208.03446».fin4_truncation_values_and_bounds`: non-reversible 4-state Markov chain
  witness computing `G`, `(I - P₂₂)⁻¹`, `ν_x`, `π`, `(3.1)`, and `(13)` explicitly.
* `Papers.«arxiv-2208.03446».fin4_convex_comb_witness`: concrete non-degenerate convexity witness in
  `dominatedInvariantMeasures G` combining the two distinct normalized Neumann row distributions
  `ν₀` and `ν₁` with weight `t = 4 / 7` via `dominatedInvariantMeasures_convex_comb` to recover
  `π = condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos`.
* `Papers.«arxiv-2208.03446».natPstar`, `Papers.«arxiv-2208.03446».natPiStar`,
  `Papers.«arxiv-2208.03446».natPstar_invariant`,
  `Papers.«arxiv-2208.03446».natPstar_not_isReversible`, and
  `Papers.«arxiv-2208.03446».nat_end_to_end_bounds`: countably infinite `ℕ` non-reversible Markov
  chain witness satisfying all Section 3 hypotheses simultaneously.

## Source correspondence

* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 101–316):
  non-vacuity and simultaneous satisfiability of Sections 1–3 hypotheses on finite and countably
  infinite non-reversible Markov chains.

## Formalization notes

None (Section 3 source discrepancy counterexamples are isolated in
`Papers.«arxiv-2208.03446».ErrataCounterexamples` and documented in
`Papers/arxiv-2208.03446/README.md`).
-/

public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory Matrix

private lemma ofReal_rat (p q : ℕ) (hq : q ≠ 0) :
    ENNReal.ofReal ((p : ℝ) / q) = (p : ℝ≥0∞) / q := by
  have h : ((p : ℝ) / q) = (((p : ℝ≥0) / q : ℝ≥0) : ℝ) := by simp
  rw [h, ENNReal.ofReal_coe_nnreal, ENNReal.coe_div (Nat.cast_ne_zero.mpr hq)]
  simp

private lemma ennreal_rat_add {a b c d e f : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : (a : ℝ) / b + (c : ℝ) / d = (e : ℝ) / f) :
    (a : ℝ≥0∞) / b + (c : ℝ≥0∞) / d = (e : ℝ≥0∞) / f := by
  rw [← ofReal_rat a b hb, ← ofReal_rat c d hd, ← ofReal_rat e f hf,
    ← ENNReal.ofReal_add (by positivity) (by positivity), h]

private lemma ennreal_rat_inv_mul {a b c d e f : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) (h : ((a : ℝ) / b)⁻¹ * ((c : ℝ) / d) = (e : ℝ) / f) :
    ((a : ℝ≥0∞) / b)⁻¹ * ((c : ℝ≥0∞) / d) = (e : ℝ≥0∞) / f := by
  have hp : (0 : ℝ) < (a : ℝ) / b := by positivity
  rw [← ofReal_rat a b hb, ← ofReal_rat c d hd, ← ofReal_rat e f hf,
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (by positivity), h]

private lemma ennreal_rat_lt {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (h : (a : ℝ) / b < (c : ℝ) / d) : (a : ℝ≥0∞) / b < (c : ℝ≥0∞) / d := by
  rw [← ofReal_rat a b hb, ← ofReal_rat c d hd]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h

section FiniteNonReversibleWitness

/-- Subset `S = {0, 1}` of `Fin 4`. -/
@[expose] def fin4Subset : Set (Fin 4) := {x : Fin 4 | x.val < 2}

/-- Truncation set `A = {0, 1, 2}` of `Fin 4`. -/
@[expose] def fin4Trunc : Set (Fin 4) := {x : Fin 4 | x.val < 3}

/-- Scoped `Fintype` instance on `↥fin4Subset` for matrix/sum witnesses. -/
noncomputable scoped instance instFintypeFin4Subset : Fintype ↥fin4Subset := Fintype.ofFinite _

/-- Scoped `Fintype` instance on `↥(fin4Trunc \ fin4Subset)` for block-matrix witnesses. -/
noncomputable scoped instance instFintypeFin4Diff : Fintype ↥(fin4Trunc \ fin4Subset) :=
  Fintype.ofFinite _

/-- Inclusion `fin4Subset ⊆ fin4Trunc`. -/
theorem fin4Subset_subset_fin4Trunc : fin4Subset ⊆ fin4Trunc :=
  fun _ hx ↦ Nat.lt_trans hx (by decide)

/-- Measurability of `fin4Subset`. -/
theorem measurableSet_fin4Subset : MeasurableSet fin4Subset := MeasurableSet.of_discrete

/-- Measurability of `fin4Trunc`. -/
theorem measurableSet_fin4Trunc : MeasurableSet fin4Trunc := MeasurableSet.of_discrete

/-- Element `0` of `↥fin4Subset`. -/
@[expose] def fin4X0 : ↥fin4Subset := ⟨0, show (0 : Fin 4).val < 2 by decide⟩

/-- Element `1` of `↥fin4Subset`. -/
@[expose] def fin4X1 : ↥fin4Subset := ⟨1, show (1 : Fin 4).val < 2 by decide⟩

/-- Unique element `2` of `↥(fin4Trunc \ fin4Subset)`. -/
@[expose] def fin4D0 : ↥(fin4Trunc \ fin4Subset) :=
  ⟨2, show (2 : Fin 4).val < 3 by decide, show ¬ (2 : Fin 4).val < 2 by decide⟩

private lemma fin4Subset_eq_or (x : ↥fin4Subset) : x = fin4X0 ∨ x = fin4X1 := by
  rcases x with ⟨k, hk⟩
  have hk' : k.val < 2 := hk
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hk' (by decide)
  · exact absurd hk' (by decide)

private lemma fin4Diff_eq (z : ↥(fin4Trunc \ fin4Subset)) : z = fin4D0 := by
  rcases z with ⟨k, hk1, hk2⟩
  have hk1' : k.val < 3 := hk1
  have hk2' : ¬ k.val < 2 := hk2
  fin_cases k
  · exact absurd (show (0 : Fin 4).val < 2 by decide) hk2'
  · exact absurd (show (1 : Fin 4).val < 2 by decide) hk2'
  · rfl
  · exact absurd hk1' (by decide)

private lemma fin4Subset_eq_pair : fin4Subset = ({0, 1} : Set (Fin 4)) := by
  ext k
  fin_cases k <;> simp [fin4Subset]

/-- Non-reversible 4-state row-stochastic transition matrix:
row `0` is `(1/4, 1/4, 1/2, 0)`, row `1` is `(0, 1/4, 1/2, 1/4)`,
row `2` is `(1/4, 0, 1/2, 1/4)`, row `3` is `(1/2, 1/2, 0, 0)`. -/
noncomputable def fin4RowMat : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 4 | 0, 1 => 1 / 4 | 0, 2 => 1 / 2 | 0, 3 => 0
    | 1, 0 => 0     | 1, 1 => 1 / 4 | 1, 2 => 1 / 2 | 1, 3 => 1 / 4
    | 2, 0 => 1 / 4 | 2, 1 => 0     | 2, 2 => 1 / 2 | 2, 3 => 1 / 4
    | 3, 0 => 1 / 2 | 3, 1 => 1 / 2 | 3, 2 => 0     | 3, 3 => 0

/-- `fin4RowMat` is row-stochastic. -/
theorem fin4RowMat_mem_rowStochastic : fin4RowMat ∈ Matrix.rowStochastic ℝ≥0 (Fin 4) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun a ↦ ?_⟩
  fin_cases a <;> simp [fin4RowMat, Fin.sum_univ_four] <;> norm_num

/-- Markov kernel `P*` for the 4-state non-reversible chain. -/
noncomputable def fin4Pstar : Kernel (Fin 4) (Fin 4) :=
  Matrix.rowStochastic.toKernel ⟨fin4RowMat, fin4RowMat_mem_rowStochastic⟩

instance instIsMarkovKernelFin4Pstar : IsMarkovKernel fin4Pstar := by
  dsimp only [fin4Pstar]; infer_instance

/-- Stationary vector `π* = (8/33, 6/33, 14/33, 5/33)` of `fin4Pstar`. -/
noncomputable def fin4PiVec : Fin 4 → ℝ≥0
  | 0 => 8 / 33
  | 1 => 6 / 33
  | 2 => 14 / 33
  | 3 => 5 / 33

/-- Stationary PMF `π* = (8/33, 6/33, 14/33, 5/33)` of `fin4Pstar`. -/
noncomputable def fin4PiPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun i ↦ (fin4PiVec i : ℝ≥0∞)) (by
    norm_cast
    simp [Fin.sum_univ_four, fin4PiVec]
    norm_num)

/-- Stationary distribution `π* = (8/33, 6/33, 14/33, 5/33)` of `fin4Pstar`. -/
noncomputable def fin4PiStar : ProbabilityMeasure (Fin 4) :=
  ⟨fin4PiPMF.toMeasure, inferInstance⟩

/-- `fin4PiStar` is invariant for `fin4Pstar`. -/
theorem fin4Pstar_invariant : fin4Pstar.Invariant (fin4PiStar : Measure (Fin 4)) := by
  change fin4Pstar.Invariant fin4PiPMF.toMeasure
  dsimp only [fin4Pstar]
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  fin_cases j <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, fin4PiPMF, fin4PiVec, fin4RowMat,
      PMF.ofFintype_apply, ENNReal.toNNReal_coe, Matrix.of_apply] <;>
    norm_num

/-- `fin4Pstar` is not reversible with respect to `fin4PiStar`. -/
theorem fin4Pstar_not_isReversible : ¬ fin4Pstar.IsReversible (fin4PiStar : Measure (Fin 4)) := by
  change ¬ fin4Pstar.IsReversible fin4PiPMF.toMeasure
  dsimp only [fin4Pstar]
  rw [Matrix.rowStochastic.isReversible_toKernel_toMeasure_iff_isSymm_diagonal_mul]
  intro hsymm
  have h01 := hsymm.apply 0 1
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, fin4PiPMF, fin4PiVec,
    fin4RowMat, PMF.ofFintype_apply, ENNReal.toNNReal_coe, Matrix.of_apply] at h01
  norm_num at h01

/-- `fin4Subset` has strictly positive `fin4PiStar`-measure `14 / 33`. -/
theorem fin4PiStar_fin4Subset_pos : 0 < (fin4PiStar : Measure (Fin 4)) fin4Subset := by
  have h0 : (fin4PiStar : Measure (Fin 4)) {0} = 8 / 33 := by
    simp [fin4PiStar, fin4PiPMF, fin4PiVec]
  have hlt : (0 : ℝ≥0∞) < (fin4PiStar : Measure (Fin 4)) {0} := by
    rw [h0]; norm_num
  exact hlt.trans_le (measure_mono (Set.singleton_subset_iff.mpr
    (show (0 : Fin 4).val < 2 by decide)))

private lemma fin4PiStar_fin4Subset : (fin4PiStar : Measure (Fin 4)) fin4Subset = 14 / 33 := by
  rw [fin4Subset_eq_pair]
  have hu : ({0, 1} : Set (Fin 4)) = {0} ∪ {1} := rfl
  rw [hu, measure_union (by simp) (measurableSet_singleton 1)]
  simp only [fin4PiStar, fin4PiPMF, fin4PiVec, ProbabilityMeasure.coe_mk,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]
  have hcoe : ((8 / 33 : ℝ≥0) : ℝ≥0∞) + ((6 / 33 : ℝ≥0) : ℝ≥0∞) =
      ((14 / 33 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, show (8 / 33 + 6 / 33 : ℝ≥0) = 14 / 33 by norm_num]
  simpa using hcoe

private lemma fin4CondProb_apply_x0 :
    (condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos :
      Measure ↥fin4Subset) {fin4X0} = 4 / 7 := by
  rw [coe_condProbOnSubset, condMeasureOnSubset_apply measurableSet_fin4Subset,
    fin4PiStar_fin4Subset]
  have h0 : (fin4PiStar : Measure (Fin 4)) (Subtype.val '' ({fin4X0} : Set ↥fin4Subset)) =
      8 / 33 := by
    simp [fin4X0, fin4PiStar, fin4PiPMF, fin4PiVec]
  rw [h0]
  exact ennreal_rat_inv_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma fin4CondProb_apply_x1 :
    (condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos :
      Measure ↥fin4Subset) {fin4X1} = 3 / 7 := by
  rw [coe_condProbOnSubset, condMeasureOnSubset_apply measurableSet_fin4Subset,
    fin4PiStar_fin4Subset]
  have h1 : (fin4PiStar : Measure (Fin 4)) (Subtype.val '' ({fin4X1} : Set ↥fin4Subset)) =
      6 / 33 := by
    simp [fin4X1, fin4PiStar, fin4PiPMF, fin4PiVec]
  rw [h1]
  exact ennreal_rat_inv_mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma fin4Subset_sum {M : Type*} [AddCommMonoid M] (f : ↥fin4Subset → M) :
    ∑ x ∈ ({fin4X0, fin4X1} : Finset ↥fin4Subset), f x = f fin4X0 + f fin4X1 :=
  Finset.sum_pair (by intro h; cases h)

private lemma fin4Subset_univ_sum {M : Type*} [AddCommMonoid M] (f : ↥fin4Subset → M) :
    ∑ x : ↥fin4Subset, f x = f fin4X0 + f fin4X1 := by
  have huniv : (Finset.univ : Finset ↥fin4Subset) = {fin4X0, fin4X1} := by
    ext x; simp [fin4Subset_eq_or x]
  rw [huniv, fin4Subset_sum]

private lemma fin4Diff_univ_sum {M : Type*} [AddCommMonoid M]
    (f : ↥(fin4Trunc \ fin4Subset) → M) (huniq : ∀ z : ↥(fin4Trunc \ fin4Subset), z = fin4D0)
    (s : Finset ↥(fin4Trunc \ fin4Subset)) (hs : fin4D0 ∈ s) :
    ∑ z ∈ s, f z = f fin4D0 :=
  Finset.sum_eq_single fin4D0 (fun c _ hc ↦ absurd (huniq c) hc) (fun hc ↦ absurd hs hc)

private lemma fin4Subset_measure_univ (μ : Measure ↥fin4Subset) :
    μ Set.univ = μ {fin4X0} + μ {fin4X1} := by
  have hne01 : fin4X0 ≠ fin4X1 := by intro h; cases h
  have hu : (Set.univ : Set ↥fin4Subset) = {fin4X0} ∪ {fin4X1} := by
    ext y; rcases fin4Subset_eq_or y with rfl | rfl <;> simp
  rw [hu, measure_union (by simp [hne01]) (measurableSet_singleton fin4X1)]

private lemma tvHalfDist_fin4Subset (μ ν : Measure ↥fin4Subset) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    tvHalfDist μ ν = |μ.real {fin4X0} - ν.real {fin4X0}| := by
  have h_univ : μ Set.univ = ν Set.univ := by simp
  rw [tvHalfDist_eq_sSup_abs h_univ]
  let target : ℝ := |μ.real {fin4X0} - ν.real {fin4X0}|
  have hne01 : fin4X0 ≠ fin4X1 := by intro h; cases h
  have h_compl_x0 : {fin4X1} = ({fin4X0}ᶜ : Set ↥fin4Subset) := by
    ext x; rcases fin4Subset_eq_or x with rfl | rfl <;> simp [hne01, hne01.symm]
  have h_le : ∀ B : Set ↥fin4Subset, |μ.real B - ν.real B| ≤ target := by
    intro B
    by_cases h0 : fin4X0 ∈ B <;> by_cases h1 : fin4X1 ∈ B
    · have hB : B = Set.univ := by ext x; rcases fin4Subset_eq_or x with rfl | rfl <;> simp [h0, h1]
      simp [hB, Measure.real, target]
    · have hB : B = {fin4X0} := by
        ext x; rcases fin4Subset_eq_or x with rfl | rfl <;> simp [h0, h1, hne01.symm]
      rw [hB]
    · have hB : B = {fin4X1} := by
        ext x; rcases fin4Subset_eq_or x with rfl | rfl <;> simp [h0, h1, hne01]
      rw [hB, h_compl_x0, measureReal_compl (measurableSet_singleton fin4X0),
        measureReal_compl (measurableSet_singleton fin4X0)]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, target]
      rw [show (1 - (μ {fin4X0}).toReal) - (1 - (ν {fin4X0}).toReal) =
        -((μ {fin4X0}).toReal - (ν {fin4X0}).toReal) by ring, abs_neg]
    · have hB : B = ∅ := by ext x; rcases fin4Subset_eq_or x with rfl | rfl <;> simp [h0, h1]
      simp [hB, target]
  refine le_antisymm (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.2 fun B ↦ h_le B.1)) ?_
  exact le_csSup ⟨target, Set.forall_mem_range.2 fun B ↦ h_le B.1⟩
    ⟨⟨{fin4X0}, measurableSet_singleton fin4X0⟩, rfl⟩

private lemma fin4_G_real :
    let _ : DecidableEq ↥(fin4Trunc \ fin4Subset) := Classical.decEq _
    let G := truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc
    IsUnit (1 - realMatrix (restrictedSubKernel fin4Pstar
      (measurableSet_fin4Trunc.diff measurableSet_fin4Subset) (U := fin4Trunc \ fin4Subset))) ∧
    ∀ x y : ↥fin4Subset, realMatrix G x y =
      if x = fin4X0 then (if y = fin4X0 then 1 / 2 else 1 / 4) else 1 / 4 := by
  classical
  intro _ G
  let P22 := restrictedSubKernel fin4Pstar
    (measurableSet_fin4Trunc.diff measurableSet_fin4Subset) (U := fin4Trunc \ fin4Subset)
  have hEntry : ∀ {U V : Set (Fin 4)} (hV : MeasurableSet V) (a : U) (b : V),
      realMatrix (restrictedSubKernel fin4Pstar hV (U := U)) a b =
        (fin4RowMat (a : Fin 4) (b : Fin 4) : ℝ) := fun hV a b ↦
    realMatrix_restrictedSubKernel_of_eq fin4Pstar hV a b (fin4RowMat a.1 b.1)
      (by simp [fin4Pstar])
  have hP22_val : realMatrix P22 fin4D0 fin4D0 = ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hEntry]; simp [fin4D0, fin4RowMat]
  let inv22 : Matrix ↥(fin4Trunc \ fin4Subset) ↥(fin4Trunc \ fin4Subset) ℝ :=
    Matrix.of fun _ _ ↦ 2
  have h_diff_sum : ∀ f : ↥(fin4Trunc \ fin4Subset) → ℝ,
      ∑ c : ↥(fin4Trunc \ fin4Subset), f c = f fin4D0 := fun f ↦
    fin4Diff_univ_sum f fin4Diff_eq Finset.univ (Finset.mem_univ _)
  have h_inv22 : inv22 * (1 - realMatrix P22) = 1 := by
    ext a b; obtain rfl := fin4Diff_eq a; obtain rfl := fin4Diff_eq b
    simp only [Matrix.mul_apply, h_diff_sum, Matrix.sub_apply, Matrix.one_apply_eq,
      hP22_val, inv22, Matrix.of_apply]; norm_num
  have h_inv22_r : (1 - realMatrix P22) * inv22 = 1 := by
    ext a b; obtain rfl := fin4Diff_eq a; obtain rfl := fin4Diff_eq b
    simp only [Matrix.mul_apply, h_diff_sum, Matrix.sub_apply, Matrix.one_apply_eq,
      hP22_val, inv22, Matrix.of_apply]; norm_num
  have hunit : IsUnit (1 - realMatrix P22) :=
    ⟨⟨1 - realMatrix P22, inv22, h_inv22_r, h_inv22⟩, rfl⟩
  have hInv : (1 - realMatrix P22)⁻¹ = inv22 := Matrix.inv_eq_left_inv h_inv22
  have hG_mat := realMatrix_truncationSubKernel_eq fin4Pstar fin4Subset_subset_fin4Trunc
    measurableSet_fin4Subset measurableSet_fin4Trunc hunit
  refine ⟨hunit, fun x y ↦ ?_⟩
  have hxy := congrArg (fun M : Matrix ↥fin4Subset ↥fin4Subset ℝ ↦ M x y) hG_mat
  rw [hInv] at hxy
  simp only [Matrix.add_apply, Matrix.mul_apply, h_diff_sum, hEntry, inv22, Matrix.of_apply] at hxy
  rcases fin4Subset_eq_or x with rfl | rfl <;> rcases fin4Subset_eq_or y with rfl | rfl <;>
    simp only [fin4X0, fin4X1, fin4D0, fin4RowMat, ↓reduceIte] at hxy ⊢ <;>
    norm_num at hxy ⊢ <;>
    exact hxy

/-- Explicit `(I - P₂₂)` invertibility, Neumann mass finiteness, exact `G` and `ν_x` entries,
strict domination `G < P`, and exact values in `(3.1)` and `(13)` on the 4-state non-reversible
Markov chain. -/
theorem fin4_truncation_values_and_bounds :
    let _ : DecidableEq ↥(fin4Trunc \ fin4Subset) := Classical.decEq _
    let G := truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc
    let π := condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos
    IsUnit (1 - realMatrix (restrictedSubKernel fin4Pstar
      (measurableSet_fin4Trunc.diff measurableSet_fin4Subset) (U := fin4Trunc \ fin4Subset))) ∧
    (∀ x, neumannMass G x < ⊤) ∧
    (G fin4X0 Set.univ = 3 / 4 ∧ G fin4X1 Set.univ = 1 / 2) ∧
    (G fin4X0 Set.univ < returnSubKernel fin4Pstar measurableSet_fin4Subset fin4X0 Set.univ) ∧
    (normalizedNeumannKernel G fin4X0 {fin4X0} = 3 / 4 ∧
      normalizedNeumannKernel G fin4X1 {fin4X0} = 1 / 3) ∧
    ((π : Measure ↥fin4Subset) {fin4X0} = 4 / 7 ∧ (π : Measure ↥fin4Subset) {fin4X1} = 3 / 7) ∧
    (tvHalfDist (normalizedNeumannKernel G fin4X0) (π : Measure ↥fin4Subset) = 5 / 28 ∧
      tvHalfDist (normalizedNeumannKernel G fin4X0)
        (normalizedNeumannKernel G fin4X1) = 5 / 12) := by
  classical
  intro _ G π
  obtain ⟨hunit, hG_real⟩ := fin4_G_real
  have hG_sub : IsSubMarkov G :=
    isSubMarkov_truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc
  have hG_fin : IsFiniteKernel G := hG_sub.isFiniteKernel
  have hG_sing : ∀ x y : ↥fin4Subset,
      G x {y} = ENNReal.ofReal (realMatrix G x y) := fun x y ↦ by
    rw [realMatrix_apply, ENNReal.ofReal_coe_nnreal, coe_toMatrix_apply]
  have hne10 : fin4X1 ≠ fin4X0 := by intro h; cases h
  have hne01 : fin4X0 ≠ fin4X1 := hne10.symm
  have hG_x0_0 : G fin4X0 {fin4X0} = 1 / 2 := by rw [hG_sing, hG_real]; simp
  have hG_x0_1 : G fin4X0 {fin4X1} = 1 / 4 := by rw [hG_sing, hG_real]; simp [hne10]
  have hG_x1_0 : G fin4X1 {fin4X0} = 1 / 4 := by rw [hG_sing, hG_real]; simp [hne10]
  have hG_x1_1 : G fin4X1 {fin4X1} = 1 / 4 := by rw [hG_sing, hG_real]; simp [hne10]
  have hG_x0_univ : G fin4X0 Set.univ = 3 / 4 := by
    rw [fin4Subset_measure_univ, hG_x0_0, hG_x0_1]
    simpa using ennreal_rat_add (a := 1) (b := 2) (c := 1) (d := 4) (e := 3) (f := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hG_x1_univ : G fin4X1 Set.univ = 1 / 2 := by
    rw [fin4Subset_measure_univ, hG_x1_0, hG_x1_1]
    simpa using ennreal_rat_add (a := 1) (b := 4) (c := 1) (d := 4) (e := 1) (f := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc34 : (3 / 4 : ℝ≥0∞) < 1 := by
    simpa using ennreal_rat_lt (a := 3) (b := 4) (c := 1) (d := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hfin : ∀ x : ↥fin4Subset, neumannMass G x < ⊤ := fun x ↦ by
    refine neumannMass_lt_top_of_apply_univ_le (c := 3 / 4) hc34 (fun y ↦ ?_) x
    rcases fin4Subset_eq_or y with rfl | rfl
    · rw [hG_x0_univ]
    · rw [hG_x1_univ]
      simpa using (ennreal_rat_lt (a := 1) (b := 2) (c := 3) (d := 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).le
  have hRet_x0 : returnSubKernel fin4Pstar measurableSet_fin4Subset fin4X0 Set.univ = 1 := by
    have hae := ae_returnSubKernel_apply_univ_eq_one fin4Pstar_invariant
      measurableSet_fin4Subset fin4PiStar_fin4Subset_pos
    by_contra hne
    have hmem : (π : Measure ↥fin4Subset) {fin4X0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae)
    rw [fin4CondProb_apply_x0] at hmem; norm_num at hmem
  let B : Matrix ↥fin4Subset ↥fin4Subset ℝ := Matrix.of fun x y ↦
    if x = fin4X0 then (if y = fin4X0 then 12 / 5 else 4 / 5)
    else (if y = fin4X0 then 4 / 5 else 8 / 5)
  have hB : B * (1 - realMatrix G) = 1 := by
    ext x y
    simp only [Matrix.mul_apply, fin4Subset_univ_sum, Matrix.sub_apply, Matrix.one_apply, B,
      Matrix.of_apply]
    rw [hG_real fin4X0 y, hG_real fin4X1 y]
    rcases fin4Subset_eq_or x with rfl | rfl <;> rcases fin4Subset_eq_or y with rfl | rfl <;>
      simp [hne10, hne01] <;> norm_num
  have hPot : ∀ x y : ↥fin4Subset, neumannPotential G x {y} = ENNReal.ofReal (B x y) :=
    fun x y ↦ neumannPotential_singleton_of_left_inv hG_sub hfin B hB x y
  have hPot_00 : neumannPotential G fin4X0 {fin4X0} = 12 / 5 := by
    rw [hPot]; simp only [B, Matrix.of_apply, ↓reduceIte]; simpa using ofReal_rat 12 5 (by norm_num)
  have hPot_01 : neumannPotential G fin4X0 {fin4X1} = 4 / 5 := by
    rw [hPot]; simp only [B, Matrix.of_apply, ↓reduceIte,
      hne10]; simpa using ofReal_rat 4 5 (by norm_num)
  have hPot_10 : neumannPotential G fin4X1 {fin4X0} = 4 / 5 := by
    rw [hPot]; simp only [B, Matrix.of_apply, hne10,
      ↓reduceIte]; simpa using ofReal_rat 4 5 (by norm_num)
  have hPot_11 : neumannPotential G fin4X1 {fin4X1} = 8 / 5 := by
    rw [hPot]; simp only [B, Matrix.of_apply, hne10,
      ↓reduceIte]; simpa using ofReal_rat 8 5 (by norm_num)
  have hMass_0 : neumannMass G fin4X0 = 16 / 5 := by
    rw [neumannMass_def, fin4Subset_measure_univ, hPot_00, hPot_01]
    simpa using ennreal_rat_add (a := 12) (b := 5) (c := 4) (d := 5) (e := 16) (f := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hMass_1 : neumannMass G fin4X1 = 12 / 5 := by
    rw [neumannMass_def, fin4Subset_measure_univ, hPot_10, hPot_11]
    simpa using ennreal_rat_add (a := 4) (b := 5) (c := 8) (d := 5) (e := 12) (f := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNu_00 : normalizedNeumannKernel G fin4X0 {fin4X0} = 3 / 4 := by
    rw [normalizedNeumannKernel_apply, smul_apply, smul_eq_mul, hMass_0, hPot_00]
    simpa using ennreal_rat_inv_mul (a := 16) (b := 5) (c := 12) (d := 5) (e := 3) (f := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hNu_10 : normalizedNeumannKernel G fin4X1 {fin4X0} = 1 / 3 := by
    rw [normalizedNeumannKernel_apply, smul_apply, smul_eq_mul, hMass_1, hPot_10]
    simpa using ennreal_rat_inv_mul (a := 12) (b := 5) (c := 4) (d := 5) (e := 1) (f := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := isMarkovKernel_normalizedNeumannKernel hfin
  have hTV_0_pi :
      tvHalfDist (normalizedNeumannKernel G fin4X0) (π : Measure ↥fin4Subset) = 5 / 28 := by
    rw [tvHalfDist_fin4Subset, Measure.real, Measure.real, hNu_00, fin4CondProb_apply_x0]
    simp; norm_num
  have hTV_0_1 : tvHalfDist (normalizedNeumannKernel G fin4X0)
      (normalizedNeumannKernel G fin4X1) = 5 / 12 := by
    rw [tvHalfDist_fin4Subset, Measure.real, Measure.real, hNu_00, hNu_10]
    simp; norm_num
  refine ⟨hunit, hfin, ⟨hG_x0_univ, hG_x1_univ⟩, ?_, ⟨hNu_00, hNu_10⟩,
    ⟨fin4CondProb_apply_x0, fin4CondProb_apply_x1⟩, ⟨hTV_0_pi, hTV_0_1⟩⟩
  rw [hG_x0_univ, hRet_x0]; exact hc34

/-- Concrete non-degenerate convexity witness on `fin4Subset`: the two distinct normalized Neumann
row distributions `ν₀`, `ν₁ ∈ dominatedInvariantMeasures G` combine with weight `t = 4 / 7` in
`dominatedInvariantMeasures_convex_comb` to recover the conditional stationary distribution
`π = condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos`. -/
theorem fin4_convex_comb_witness :
    let G := truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc
    let hfin : ∀ x, neumannMass G x < ⊤ := fin4_truncation_values_and_bounds.2.1
    let ν₀ : ProbabilityMeasure ↥fin4Subset :=
      ⟨normalizedNeumannKernel G fin4X0,
        (isMarkovKernel_normalizedNeumannKernel hfin).isProbabilityMeasure fin4X0⟩
    let ν₁ : ProbabilityMeasure ↥fin4Subset :=
      ⟨normalizedNeumannKernel G fin4X1,
        (isMarkovKernel_normalizedNeumannKernel hfin).isProbabilityMeasure fin4X1⟩
    let t : ℝ := 4 / 7
    let π_comb : ProbabilityMeasure ↥fin4Subset :=
      ⟨ENNReal.ofReal t • (ν₀ : Measure ↥fin4Subset) +
          ENNReal.ofReal (1 - t) • (ν₁ : Measure ↥fin4Subset),
        ⟨by
          simp only [t, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num⟩⟩
    ν₀ ∈ dominatedInvariantMeasures G ∧
    ν₁ ∈ dominatedInvariantMeasures G ∧
    ν₀ ≠ ν₁ ∧
    π_comb ∈ dominatedInvariantMeasures G ∧
    (π_comb : Measure ↥fin4Subset) =
      (condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos :
        Measure ↥fin4Subset) := by
  intro G hfin ν₀ ν₁ t π_comb
  have hG_sub : IsSubMarkov G :=
    isSubMarkov_truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc
  have hν₀ : ν₀ ∈ dominatedInvariantMeasures G :=
    normalizedNeumannKernel_mem_dominatedInvariantMeasures hG_sub hfin fin4X0
  have hν₁ : ν₁ ∈ dominatedInvariantMeasures G :=
    normalizedNeumannKernel_mem_dominatedInvariantMeasures hG_sub hfin fin4X1
  obtain ⟨_, _, _, _, ⟨hNu_00, hNu_10⟩, ⟨hπ_x0, _⟩, _⟩ := fin4_truncation_values_and_bounds
  have h_ne : ν₀ ≠ ν₁ := by
    intro hEq
    have h0 := congrArg (fun μ : ProbabilityMeasure ↥fin4Subset ↦
      (μ : Measure ↥fin4Subset) {fin4X0}) hEq
    change normalizedNeumannKernel G fin4X0 {fin4X0} =
      normalizedNeumannKernel G fin4X1 {fin4X0} at h0
    rw [hNu_00, hNu_10] at h0
    have h0_real := congrArg ENNReal.toReal h0
    simp at h0_real; norm_num at h0_real
  have h_comb_mem : π_comb ∈ dominatedInvariantMeasures G :=
    dominatedInvariantMeasures_convex_comb hν₀ hν₁ ⟨by norm_num [t], by norm_num [t]⟩
  let π := condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos
  have h_comb_x0 : (π_comb : Measure ↥fin4Subset) {fin4X0} = 4 / 7 := by
    change ENNReal.ofReal (4 / 7 : ℝ) * normalizedNeumannKernel G fin4X0 {fin4X0} +
      ENNReal.ofReal (1 - (4 / 7 : ℝ)) * normalizedNeumannKernel G fin4X1 {fin4X0} = 4 / 7
    have h1 : normalizedNeumannKernel G fin4X0 {fin4X0} = ENNReal.ofReal ((3 : ℕ) / (4 : ℕ)) := by
      rw [hNu_00]; simpa using (ofReal_rat 3 4 (by norm_num)).symm
    have h2 : normalizedNeumannKernel G fin4X1 {fin4X0} = ENNReal.ofReal ((1 : ℕ) / (3 : ℕ)) := by
      rw [hNu_10]; simp
    rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
    simpa using ofReal_rat 4 7 (by norm_num)
  have h_comb_x1 : (π_comb : Measure ↥fin4Subset) {fin4X1} =
    (π : Measure ↥fin4Subset) {fin4X1} := by
    have h_tot : (π_comb : Measure ↥fin4Subset) Set.univ = (π : Measure ↥fin4Subset) Set.univ := by
      simp
    rw [fin4Subset_measure_univ, fin4Subset_measure_univ, h_comb_x0, hπ_x0] at h_tot
    exact WithTop.add_left_cancel (ENNReal.div_ne_top (by norm_num) (by norm_num)) h_tot
  have h_meas_eq : (π_comb : Measure ↥fin4Subset) = (π : Measure ↥fin4Subset) := by
    refine Measure.ext_iff_singleton.mpr fun x ↦ ?_
    rcases fin4Subset_eq_or x with rfl | rfl
    · exact h_comb_x0.trans hπ_x0.symm
    · exact h_comb_x1
  exact ⟨hν₀, hν₁, h_ne, h_comb_mem, h_meas_eq⟩

/-- Simultaneous non-vacuity witness on `fin4Subset ⊆ fin4Trunc ⊂ Fin 4` directly instantiating
`courtois_semal_convex_rep`, `realMatrix_truncationSubKernel_eq`,
`condProbOnSubset_integral_bounds`, `condProbOnSubset_tvHalfDist_le`, and
`hasLaw_embeddedChain_inducedMarkovKernel`. -/
theorem fin4_end_to_end_and_courtois_semal_witness (η' : ProbabilityMeasure ↥fin4Subset)
    {r : Fin 4 → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    let _ : DecidableEq ↥(fin4Trunc \ fin4Subset) := Classical.decEq _
    let G := truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc
    let hfin := fin4_truncation_values_and_bounds.2.1
    let π := condProbOnSubset fin4PiStar measurableSet_fin4Subset fin4PiStar_fin4Subset_pos
    (π ∈ dominatedInvariantMeasures G ↔
      ∃ η : ProbabilityMeasure ↥fin4Subset,
        (π : Measure ↥fin4Subset) = neumannMixture G (η : Measure ↥fin4Subset)) ∧
    realMatrix G =
      realMatrix (restrictedSubKernel fin4Pstar measurableSet_fin4Subset (U := fin4Subset)) +
        realMatrix (restrictedSubKernel fin4Pstar
          (measurableSet_fin4Trunc.diff measurableSet_fin4Subset) (U := fin4Subset)) *
          (1 - realMatrix (restrictedSubKernel fin4Pstar
            (measurableSet_fin4Trunc.diff measurableSet_fin4Subset)
            (U := fin4Trunc \ fin4Subset)))⁻¹ *
          realMatrix (restrictedSubKernel fin4Pstar measurableSet_fin4Subset
            (U := fin4Trunc \ fin4Subset)) ∧
    (sInf (Set.range fun x : ↥fin4Subset ↦
        ∫ y : ↥fin4Subset, r y.1 ∂normalizedNeumannKernel G x) ≤
      ∫ y : ↥fin4Subset, r y.1 ∂(π : Measure ↥fin4Subset) ∧
    ∫ y : ↥fin4Subset, r y.1 ∂(π : Measure ↥fin4Subset) ≤
      sSup (Set.range fun x : ↥fin4Subset ↦
        ∫ y : ↥fin4Subset, r y.1 ∂normalizedNeumannKernel G x)) ∧
    tvHalfDist (neumannMixtureProb G hfin η' : Measure ↥fin4Subset)
        (π : Measure ↥fin4Subset) ≤
      sSup (Set.range fun p : ↥fin4Subset × ↥fin4Subset ↦
        tvHalfDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) ∧
    HasLaw (fun ω m ↦ embeddedChain fin4Subset fin4X0 m ω)
      (markovChainLaw (π : Measure ↥fin4Subset)
        (inducedMarkovKernel fin4Pstar measurableSet_fin4Subset π))
      (markovChainLaw ((fin4PiStar : Measure (Fin 4))[|fin4Subset]) fin4Pstar) := by
  classical
  intro _ G hfin π
  refine ⟨courtois_semal_convex_rep
      (isSubMarkov_truncationSubKernel fin4Pstar measurableSet_fin4Subset measurableSet_fin4Trunc)
      (fun x ↦ ⟨neumannMass_pos G x, hfin x⟩) π,
    realMatrix_truncationSubKernel_eq fin4Pstar fin4Subset_subset_fin4Trunc
      measurableSet_fin4Subset measurableSet_fin4Trunc
      fin4_truncation_values_and_bounds.1,
    condProbOnSubset_integral_bounds fin4Pstar_invariant measurableSet_fin4Subset
      measurableSet_fin4Trunc fin4PiStar_fin4Subset_pos hfin hr_meas hr_nonneg hr_bdd,
    condProbOnSubset_tvHalfDist_le fin4Pstar_invariant measurableSet_fin4Subset
      measurableSet_fin4Trunc fin4PiStar_fin4Subset_pos hfin η',
    hasLaw_embeddedChain_inducedMarkovKernel fin4Pstar_invariant measurableSet_fin4Subset
      fin4PiStar_fin4Subset_pos fin4X0 _⟩

end FiniteNonReversibleWitness

section CountableNatWitness

/-- Geometric stationary measure `π*({n}) = (1/2) ^ (n + 1)` on `ℕ`. -/
noncomputable def natStat : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n

/-- Singleton value of `natStat`. -/
theorem natStat_singleton (k : ℕ) : natStat {k} = (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
  rw [natStat, Measure.sum_apply _ (measurableSet_singleton k)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  rw [tsum_eq_single k (fun b hb ↦ by simp [hb])]
  simp

/-- Total mass `1` of `natStat`. -/
theorem natStat_univ : natStat Set.univ = 1 := by
  rw [natStat, Measure.sum_apply _ .univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ, Set.indicator_univ,
    Pi.one_apply, mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 - (1 / 2 : ℝ≥0∞)) = 1 / 2 := by norm_num
  rw [h1, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Stationary probability measure `natPiStar` on `ℕ`. -/
noncomputable def natPiStar : ProbabilityMeasure ℕ := ⟨natStat, ⟨natStat_univ⟩⟩

/-- Non-reversible transition kernel on `ℕ`: from `n`, move to `0` or `n + 1` with equal
probability `1 / 2`. -/
noncomputable def natPstar : Kernel ℕ ℕ where
  toFun n := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (n + 1)
  measurable' := measurable_of_countable _

instance instIsMarkovKernelNatPstar : IsMarkovKernel natPstar := by
  refine ⟨fun n ↦ ⟨?_⟩⟩
  change (1 / 2 : ℝ≥0∞) * Measure.dirac 0 Set.univ +
    (1 / 2 : ℝ≥0∞) * Measure.dirac (n + 1) Set.univ = 1
  simp only [Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- `natPiStar` is stationary for `natPstar`. -/
theorem natPstar_invariant : natPstar.Invariant (natPiStar : Measure ℕ) := by
  change natPstar ∘ₘ natStat = natStat
  refine Measure.ext_iff_singleton.mpr fun k ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton k) natPstar.aemeasurable, lintegral_countable']
  simp_rw [natStat_singleton]
  have hrow : ∀ n : ℕ, natPstar n {k} =
      (if k = 0 then (1 / 2 : ℝ≥0∞) else 0) + (if k = n + 1 then 1 / 2 else 0) := fun n ↦ by
    change (1 / 2 : ℝ≥0∞) * Measure.dirac 0 {k} +
      (1 / 2 : ℝ≥0∞) * Measure.dirac (n + 1) {k} = _
    simp only [Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, eq_comm]
  simp_rw [hrow]
  cases k with
  | zero =>
    have hterm : ∀ n : ℕ, ((if (0 : ℕ) = 0 then (1 / 2 : ℝ≥0∞) else 0) +
          (if (0 : ℕ) = n + 1 then 1 / 2 else 0)) * (1 / 2 : ℝ≥0∞) ^ (n + 1) =
        (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1) := fun n ↦ by simp
    rw [tsum_congr hterm]
    have h_univ : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) = 1 := by
      have hsum : natStat Set.univ = ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
        rw [natStat, Measure.sum_apply _ .univ]
        simp [smul_apply, smul_eq_mul]
      rw [← hsum]; exact natStat_univ
    rw [ENNReal.tsum_mul_left, h_univ, mul_one, pow_one]
  | succ k =>
    have hk0 : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
    simp only [hk0, ↓reduceIte, zero_add]
    rw [tsum_eq_single k]
    · simp only [↓reduceIte, pow_succ]
      exact mul_comm _ _
    · intro n hn
      have hne : ¬ (k + 1 = n + 1) := fun h ↦ hn (Nat.succ.inj h).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]

/-- `natPstar` is not reversible with respect to `natPiStar`. -/
theorem natPstar_not_isReversible : ¬ natPstar.IsReversible (natPiStar : Measure ℕ) := by
  intro hrev
  have h02 := hrev (measurableSet_singleton 0) (measurableSet_singleton 2)
  rw [lintegral_singleton, lintegral_singleton] at h02
  have hL : natPstar 2 {0} * (natPiStar : Measure ℕ) {2} = (1 / 2 : ℝ≥0∞) ^ 4 := by
    change ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 {0} +
      (1 / 2 : ℝ≥0∞) * Measure.dirac 3 {0}) * natStat {2} = _
    rw [natStat_singleton]
    have hdir : Measure.dirac 0 ({0} : Set ℕ) = 1 := by simp
    have hdir3 : Measure.dirac 3 ({0} : Set ℕ) = 0 := by simp
    rw [hdir, hdir3, mul_one, mul_zero, add_zero, mul_comm, ← pow_succ]
  have hR : natPstar 0 {2} * (natPiStar : Measure ℕ) {0} = 0 := by
    change ((1 / 2 : ℝ≥0∞) * Measure.dirac 0 {2} +
      (1 / 2 : ℝ≥0∞) * Measure.dirac 1 {2}) * natStat {0} = _
    simp
  rw [hR, hL] at h02
  exact absurd h02.symm (ENNReal.pow_pos (by norm_num) 4).ne'

/-- Subset `S = {1, 2}` of `ℕ`. -/
@[expose] def natSubset : Set ℕ := {n : ℕ | n = 1 ∨ n = 2}

/-- Truncation set `A = {1, 2, 3}` of `ℕ`. -/
@[expose] def natTrunc : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ 3}

/-- Inclusion `natSubset ⊆ natTrunc`. -/
theorem natSubset_subset_natTrunc : natSubset ⊆ natTrunc := fun _ hn ↦ by
  rcases hn with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- Measurability of `natSubset`. -/
theorem measurableSet_natSubset : MeasurableSet natSubset := MeasurableSet.of_discrete

/-- Measurability of `natTrunc`. -/
theorem measurableSet_natTrunc : MeasurableSet natTrunc := MeasurableSet.of_discrete

/-- Positivity of `natPiStar natSubset`. -/
theorem natPiStar_natSubset_pos : 0 < (natPiStar : Measure ℕ) natSubset := by
  have hpos : (0 : ℝ≥0∞) < natStat {1} := by
    rw [natStat_singleton]; exact ENNReal.pow_pos (by norm_num) _
  exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)))

/-- Every row of the truncation subkernel on `natSubset ⊆ natTrunc ⊂ ℕ` has Neumann mass at most
`2 < ⊤`. -/
theorem nat_neumannMass_lt_top (x : ↥natSubset) :
    neumannMass (truncationSubKernel natPstar measurableSet_natSubset measurableSet_natTrunc) x <
      ⊤ := by
  refine neumannMass_lt_top_of_apply_univ_le (c := 1 / 2) (by norm_num) (fun y ↦ ?_) x
  refine (truncationSubKernel_le_stepOne_apply natPstar measurableSet_natSubset
    measurableSet_natTrunc y).trans ?_
  have h0_not : (0 : ℕ) ∉ natTrunc := by simp [natTrunc]
  have hy_mem : (y : ℕ) + 1 ∈ natTrunc := by
    rcases (y.2 : (y : ℕ) = 1 ∨ (y : ℕ) = 2) with h1 | h2
    · simp [natTrunc, h1]
    · simp [natTrunc, h2]
  change (1 / 2 : ℝ≥0∞) * Measure.dirac 0 natTrunc +
    (1 / 2 : ℝ≥0∞) * Measure.dirac ((y : ℕ) + 1) natTrunc ≤ 1 / 2
  rw [Measure.dirac_apply' _ measurableSet_natTrunc, Measure.dirac_apply' _ measurableSet_natTrunc,
    Set.indicator_of_notMem h0_not, Set.indicator_of_mem hy_mem]
  norm_num

/-- All Section 3 conclusions `(3.1)`, `(13)`, and embedded-chain `HasLaw` hold simultaneously on
the countably infinite non-reversible chain `(ℕ, natPstar, natPiStar)`. -/
theorem nat_end_to_end_bounds (η' : ProbabilityMeasure ↥natSubset)
    {r : ℕ → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    let G := truncationSubKernel natPstar measurableSet_natSubset measurableSet_natTrunc
    let π := condProbOnSubset natPiStar measurableSet_natSubset natPiStar_natSubset_pos
    (sInf (Set.range fun x : ↥natSubset ↦ ∫ y : ↥natSubset, r y.1 ∂normalizedNeumannKernel G x) ≤
      ∫ y : ↥natSubset, r y.1 ∂(π : Measure ↥natSubset) ∧
    ∫ y : ↥natSubset, r y.1 ∂(π : Measure ↥natSubset) ≤
      sSup (Set.range fun x : ↥natSubset ↦
        ∫ y : ↥natSubset, r y.1 ∂normalizedNeumannKernel G x)) ∧
    tvHalfDist (neumannMixtureProb G nat_neumannMass_lt_top η' : Measure ↥natSubset)
        (π : Measure ↥natSubset) ≤
      sSup (Set.range fun p : ↥natSubset × ↥natSubset ↦
        tvHalfDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) ∧
    HasLaw (fun ω m ↦ embeddedChain natSubset ⟨1, Or.inl rfl⟩ m ω)
      (markovChainLaw (π : Measure ↥natSubset)
        (inducedMarkovKernel natPstar measurableSet_natSubset π))
      (markovChainLaw ((natPiStar : Measure ℕ)[|natSubset]) natPstar) := by
  exact ⟨condProbOnSubset_integral_bounds natPstar_invariant measurableSet_natSubset
      measurableSet_natTrunc natPiStar_natSubset_pos nat_neumannMass_lt_top hr_meas hr_nonneg
      hr_bdd,
    condProbOnSubset_tvHalfDist_le natPstar_invariant measurableSet_natSubset
      measurableSet_natTrunc natPiStar_natSubset_pos nat_neumannMass_lt_top η',
    hasLaw_embeddedChain_inducedMarkovKernel natPstar_invariant measurableSet_natSubset
      natPiStar_natSubset_pos ⟨1, Or.inl rfl⟩ _⟩

end CountableNatWitness

end Papers.arxiv_2208_03446
