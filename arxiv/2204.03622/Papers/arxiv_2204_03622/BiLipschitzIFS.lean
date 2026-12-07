module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import Papers.arxiv_2204_03622.GraphDimension

/-!
# Bi-Lipschitz Iterated Function Systems and Hausdorff Dimension Bounds

This module formalizes the topological/metric Open Set Condition (`Dynamics.SatisfiesMetricOSC`)
and Strong Open Set Condition (`Dynamics.SatisfiesMetricSOSC`), Moran pressure root lemmas,
Falconer's contracting upper and anti-Lipschitz SSC lower Hausdorff dimension bounds, the two-sided
Hausdorff dimension theorem for bi-Lipschitz IFS under `Dynamics.SatisfiesMetricSOSC`, and the `ℓ¹`
metric and isometric `dimH` bridge on `WithLp 1 (Set.Icc a b × ℂ)`.

## Main declarations

- `Dynamics.SatisfiesMetricOSC`, `Dynamics.SatisfiesMetricSOSC`,
  `Dynamics.SatisfiesMetricSOSC.satisfiesMetricOSC`, `Dynamics.SatisfiesOSC.satisfiesMetricOSC`:
  unbounded-compatible Open Set Condition and Strong Open Set Condition with witnesses.
- `Dynamics.eq_of_sum_rpow_eq_one`, `Dynamics.nonneg_of_sum_rpow_eq_one`,
  `Dynamics.pos_of_sum_rpow_eq_one`, `Dynamics.existsUnique_sum_rpow_eq_one`: Moran root lemmas.
- `Dynamics.dimH_le_of_iUnion_lipschitzOn`, `Dynamics.isHyperbolicIFSWith_of_lipschitzWith`,
  `Dynamics.isHyperbolicIFS_of_lipschitzWith`, `Dynamics.dimH_attractor_le_of_lipschitzWith`:
  contracting upper bound `dimH E ≤ ENNReal.ofReal R` on bounded sub-invariant sets and attractors.
- `Dynamics.hausdorffMeasure_pos_of_satisfiesSSC_antilipschitz`,
  `Dynamics.le_dimH_of_satisfiesSSC_antilipschitz`: anti-Lipschitz lower bound
  `ENNReal.ofReal r ≤ dimH E` under `Dynamics.SatisfiesSSC` via finite-cover stopping words.
- `Dynamics.dimH_bounds_of_satisfiesMetricSOSC`, `Dynamics.isHyperbolicIFS_of_bilipschitz`,
  `Dynamics.dimH_attractor_bounds_of_satisfiesMetricSOSC`: two-sided Hausdorff dimension bounds
  `ENNReal.ofReal r ≤ dimH E ∧ dimH E ≤ ENNReal.ofReal R` under `Dynamics.SatisfiesMetricSOSC`.
- `Dynamics.completeSpace_withLp_one_Icc_prod_complex`,
  `Dynamics.nonempty_withLp_one_Icc_prod_complex`, `Dynamics.dist_toLp_one_Icc_prod_complex`,
  `Dynamics.iccProdComplexToLpOne`, `Dynamics.isometry_iccProdComplexToLpOne`,
  `Dynamics.dimH_image_iccProdComplexToLpOne`, `Dynamics.dimH_image_toProd_iccProdComplex`:
  completeness, `ℓ¹` metric, and isometric `dimH` invariance on `WithLp 1 (Set.Icc a b × ℂ)`.

## Source correspondence

Formalizes `arXiv:2204.03622v1` (`main.tex`, lines 157–172 and 382–403):
- Section 2.1 (lines 157–172): `Dynamics.isHyperbolicIFS_of_lipschitzWith`,
  `Dynamics.isHyperbolicIFS_of_bilipschitz`, `Dynamics.SatisfiesMetricOSC`,
  `Dynamics.SatisfiesMetricSOSC`, `Dynamics.SatisfiesMetricSOSC.satisfiesMetricOSC`,
  `Dynamics.SatisfiesOSC.satisfiesMetricOSC`.
- Section 3, `ℓ¹` metric on `J × ℂ` and Theorem 3.7 (lines 382–400):
  `Dynamics.completeSpace_withLp_one_Icc_prod_complex`,
  `Dynamics.dist_toLp_one_Icc_prod_complex`, `Dynamics.iccProdComplexToLpOne`,
  `Dynamics.isometry_iccProdComplexToLpOne`, `Dynamics.dimH_image_iccProdComplexToLpOne`,
  `Dynamics.dimH_image_toProd_iccProdComplex`, `Dynamics.dimH_le_of_iUnion_lipschitzOn`,
  `Dynamics.dimH_attractor_le_of_lipschitzWith`, `Dynamics.le_dimH_of_satisfiesSSC_antilipschitz`,
  `Dynamics.dimH_bounds_of_satisfiesMetricSOSC`,
  `Dynamics.dimH_attractor_bounds_of_satisfiesMetricSOSC`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2204_03622

namespace Dynamics

open _root_.Dynamics

/-! ### 1. Topological/Metric OSC, SOSC, and Moran Exponents -/

section MetricOSCSOSCAndMoran

/-- An indexed family of self-maps `w : ι → Y → Y` on a topological space `Y` satisfies the
topological/metric Open Set Condition (OSC) if there exists a nonempty open set `O ⊆ Y` (not
required to be bounded) such that `w i '' O ⊆ O` for every `i : ι` and the images `w i '' O` are
pairwise disjoint. -/
@[expose] def SatisfiesMetricOSC {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y) : Prop :=
  ∃ O : Set Y, IsOpen O ∧ O.Nonempty ∧
    (∀ i : ι, w i '' O ⊆ O) ∧ Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O)

/-- Definitional unfolding of `Dynamics.SatisfiesMetricOSC`. -/
theorem satisfiesMetricOSC_def {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y) :
    SatisfiesMetricOSC w = (∃ O : Set Y, IsOpen O ∧ O.Nonempty ∧
      (∀ i : ι, w i '' O ⊆ O) ∧ Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O)) := rfl

/-- Logical characterization of `Dynamics.SatisfiesMetricOSC`. -/
@[simp, grind =] theorem satisfiesMetricOSC_iff {ι Y : Type*} [TopologicalSpace Y] {w : ι → Y → Y} :
    SatisfiesMetricOSC w ↔ ∃ O : Set Y, IsOpen O ∧ O.Nonempty ∧
      (∀ i : ι, w i '' O ⊆ O) ∧ Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O) := Iff.rfl

/-- An indexed family of self-maps `w : ι → Y → Y` on a topological space `Y` satisfies the
topological/metric Strong Open Set Condition (SOSC) relative to `E ⊆ Y` if there exists an open set
`O ⊆ Y` (not required to be bounded) with `(O ∩ E).Nonempty`, `w i '' O ⊆ O` for every `i : ι`, and
pairwise disjoint images `w i '' O`. -/
@[expose] def SatisfiesMetricSOSC {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y) (E : Set Y) :
    Prop :=
  ∃ O : Set Y, IsOpen O ∧ (O ∩ E).Nonempty ∧
    (∀ i : ι, w i '' O ⊆ O) ∧ Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O)

/-- Definitional unfolding of `Dynamics.SatisfiesMetricSOSC`. -/
theorem satisfiesMetricSOSC_def {ι Y : Type*} [TopologicalSpace Y] (w : ι → Y → Y) (E : Set Y) :
    SatisfiesMetricSOSC w E = (∃ O : Set Y, IsOpen O ∧ (O ∩ E).Nonempty ∧
      (∀ i : ι, w i '' O ⊆ O) ∧ Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O)) := rfl

/-- Logical characterization of `Dynamics.SatisfiesMetricSOSC`. -/
@[simp, grind =]
theorem satisfiesMetricSOSC_iff {ι Y : Type*} [TopologicalSpace Y] {w : ι → Y → Y} {E : Set Y} :
    SatisfiesMetricSOSC w E ↔ ∃ O : Set Y, IsOpen O ∧ (O ∩ E).Nonempty ∧
      (∀ i : ι, w i '' O ⊆ O) ∧ Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O) := Iff.rfl

/-- `Dynamics.SatisfiesMetricSOSC w E` implies `Dynamics.SatisfiesMetricOSC w`. -/
theorem SatisfiesMetricSOSC.satisfiesMetricOSC {ι Y : Type*} [TopologicalSpace Y]
    {w : ι → Y → Y} {E : Set Y} (h : SatisfiesMetricSOSC w E) : SatisfiesMetricOSC w :=
  let ⟨O, hO_open, ⟨x, hxO, _⟩, hO_sub, hO_disj⟩ := h; ⟨O, hO_open, ⟨x, hxO⟩, hO_sub, hO_disj⟩

/-- `Dynamics.SatisfiesOSC` on a pseudometric space implies `Dynamics.SatisfiesMetricOSC`. -/
theorem SatisfiesOSC.satisfiesMetricOSC {ι Y : Type*} [PseudoMetricSpace Y]
    {w : ι → Y → Y} (h : SatisfiesOSC w) : SatisfiesMetricOSC w :=
  let ⟨U, hU_open, _, hU_ne, hU_sub, hU_disj⟩ := h; ⟨U, hU_open, hU_ne, hU_sub, hU_disj⟩

/-- Positive witness on `ℝ × ℂ`: `(t, z) ↦ (t / 2 + i, z / 2)` satisfies `SatisfiesMetricSOSC` on
`[0, 2] × {0}` via the unbounded open strip `(0, 2) × ℂ`. -/
theorem exists_satisfiesMetricSOSC_unbounded :
    ∃ (w : Fin 2 → (ℝ × ℂ) → (ℝ × ℂ)) (E : Set (ℝ × ℂ)), SatisfiesMetricSOSC w E := by
  refine ⟨fun i p ↦ ((1 / 2 : ℝ) * p.1 + (i : ℝ), (1 / 2 : ℂ) * p.2),
    Icc 0 2 ×ˢ {(0 : ℂ)}, Ioo (0 : ℝ) 2 ×ˢ (univ : Set ℂ), isOpen_Ioo.prod isOpen_univ,
    ⟨(1, 0), ⟨⟨by norm_num, by norm_num⟩, trivial⟩, ⟨⟨by norm_num, by norm_num⟩, rfl⟩⟩, ?_, ?_⟩
  · rintro i _ ⟨⟨t, _⟩, ⟨⟨ht0, ht2⟩, _⟩, rfl⟩
    refine ⟨?_, trivial⟩
    fin_cases i <;> simp only [Nat.cast_zero, add_zero, Nat.cast_one, mem_Ioo] <;>
      constructor <;> linarith
  · intro i j hij; rw [Set.disjoint_left]
    rintro _ ⟨⟨t₁, _⟩, ⟨⟨ht₁0, ht₁2⟩, _⟩, rfl⟩ ⟨⟨t₂, _⟩, ⟨⟨ht₂0, ht₂2⟩, _⟩, heq⟩
    have hfst := congrArg Prod.fst heq; dsimp only at hfst
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | (simp at hfst; linarith)

/-- Negative witness: `Dynamics.identityIFS` fails `Dynamics.SatisfiesMetricOSC`. -/
theorem not_satisfiesMetricOSC_identityIFS : ¬ SatisfiesMetricOSC identityIFS := by
  rintro ⟨O, _, ⟨x, hx⟩, _, hdisj⟩
  exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

/-- Strict monotonicity of `s ↦ ∑ k : ι, (c k) ^ s` implies uniqueness of any real root solving
`∑ k : ι, (c k) ^ s = 1` when `0 < c k < 1` on a finite nonempty index type `ι`. -/
theorem eq_of_sum_rpow_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ} {s t : ℝ}
    (hc : ∀ k : ι, 0 < c k ∧ c k < 1)
    (hs : ∑ k : ι, (c k) ^ s = 1) (ht : ∑ k : ι, (c k) ^ t = 1) : s = t :=
  (strictAnti_similarityPressure Finset.univ_nonempty (fun k _ ↦ (hc k).1)
    (fun k _ ↦ (hc k).2)).injective (by simp [similarityPressure_apply, hs, ht])

/-- For a finite nonempty family of ratios `c : ι → ℝ` with `0 < c k < 1`, any real exponent `s`
satisfying `∑ k : ι, (c k) ^ s = 1` is nonnegative (`0 ≤ s`). -/
theorem nonneg_of_sum_rpow_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ} {s : ℝ}
    (hc : ∀ k : ι, 0 < c k ∧ c k < 1) (hsum : ∑ k : ι, (c k) ^ s = 1) : 0 ≤ s := by
  by_contra! hs_neg
  have hanti := strictAnti_similarityPressure Finset.univ_nonempty
    (fun k _ ↦ (hc k).1) (fun k _ ↦ (hc k).2) hs_neg
  rw [similarityPressure_zero, similarityPressure_apply, hsum, Finset.card_univ] at hanti
  linarith [show (1 : ℝ) ≤ (Fintype.card ι : ℝ) from Nat.one_le_cast.mpr Fintype.card_pos]

/-- When `2 ≤ Fintype.card ι` and `0 < c k < 1` for all `k : ι`, any real exponent `s` solving
`∑ k : ι, (c k) ^ s = 1` is strictly positive (`0 < s`). -/
theorem pos_of_sum_rpow_eq_one {ι : Type*} [Fintype ι] {c : ι → ℝ} {s : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hc : ∀ k : ι, 0 < c k ∧ c k < 1)
    (hsum : ∑ k : ι, (c k) ^ s = 1) : 0 < s := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  refine lt_of_le_of_ne (nonneg_of_sum_rpow_eq_one hc hsum) fun h0 ↦ ?_
  rw [← h0] at hsum
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  linarith [show (2 : ℝ) ≤ (Fintype.card ι : ℝ) by exact_mod_cast hcard]

private lemma two_le_card_of_pos_sum_rpow_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ι → ℝ} {s : ℝ} (hc : ∀ k : ι, 0 < c k ∧ c k < 1) (hs : 0 < s)
    (hsum : ∑ k : ι, (c k) ^ s = 1) : 2 ≤ Fintype.card ι := by
  by_contra! hlt
  obtain ⟨k₀, hk₀⟩ :=
    Fintype.card_eq_one_iff.mp (le_antisymm (Nat.lt_succ_iff.mp hlt) Fintype.card_pos)
  have h1 : ∑ k : ι, (c k) ^ s = (c k₀) ^ s :=
    Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (hk₀ k) hk) fun h ↦ absurd (Finset.mem_univ k₀) h
  linarith [Real.rpow_lt_one (hc k₀).1.le (hc k₀).2 hs]

/-- Moran root existence and uniqueness: if `2 ≤ Fintype.card ι` and `0 < c k < 1` for every
`k : ι`, there exists a unique `s : ℝ` such that `∑ k : ι, (c k) ^ s = 1` and `0 < s`. -/
theorem existsUnique_sum_rpow_eq_one {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hc : ∀ k : ι, 0 < c k ∧ c k < 1) :
    ∃! s : ℝ, ∑ k : ι, (c k) ^ s = 1 ∧ 0 < s := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum := sum_rpow_similarityDim_eq_one (fun k ↦ (hc k).1) (fun k ↦ (hc k).2)
  have hpos := similarityDim_pos hcard (fun k ↦ (hc k).1) (fun k ↦ (hc k).2)
  exact ⟨similarityDim c, ⟨hsum, hpos⟩, fun s hs ↦ eq_of_sum_rpow_eq_one hc hs.1 hsum⟩

end MetricOSCSOSCAndMoran

/-! ### 2. Falconer's Contracting Upper Bound -/

section ContractingUpperBound

private def tightCell {ι Y : Type*} (w : ι → Y → Y) (E : Set Y) : Word ι → Set Y
  | [] => E
  | k :: u => E ∩ (w k '' tightCell w E u)

private lemma tightCell_subset {ι Y : Type*} (w : ι → Y → Y) (E : Set Y) :
    ∀ u : Word ι, tightCell w E u ⊆ E
  | [] => Subset.rfl
  | _ :: _ => inter_subset_left

private lemma subset_iUnion_tightCell {ι Y : Type*} [Fintype ι] {w : ι → Y → Y} {E : Set Y}
    (hEcov : E ⊆ ⋃ k : ι, w k '' E) :
    ∀ n : ℕ, E ⊆ ⋃ u ∈ wordsOfLengthFinset ι n, tightCell w E u
  | 0 => fun _ hx ↦ mem_iUnion₂.mpr ⟨[], by simp, hx⟩
  | n + 1 => fun _ hx ↦ by
    rcases mem_iUnion.mp (hEcov hx) with ⟨k, y, hyE, rfl⟩
    rcases mem_iUnion₂.mp (subset_iUnion_tightCell hEcov n hyE) with ⟨u, hu_len, hy_cell⟩
    refine mem_iUnion₂.mpr ⟨k :: u, ?_, hx, y, hy_cell, rfl⟩
    rw [mem_wordsOfLengthFinset_iff] at hu_len ⊢; simp [hu_len]

private lemma ediam_tightCell_le {ι Y : Type*} [PseudoMetricSpace Y] {w : ι → Y → Y} {E : Set Y}
    {C : ι → ℝ} (hC0 : ∀ k : ι, 0 ≤ C k)
    (hlip : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, dist (w k x) (w k y) ≤ C k * dist x y) :
    ∀ u : Word ι, ediam (tightCell w E u) ≤ ENNReal.ofReal (wordProd C u) * ediam E
  | [] => by simp [tightCell]
  | k :: u => by
    have hstep : ediam (tightCell w E (k :: u)) ≤
        ENNReal.ofReal (C k) * ediam (tightCell w E u) := by
      refine ediam_le fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rcases hz₁.2 with ⟨x₁, hx₁, rfl⟩; rcases hz₂.2 with ⟨x₂, hx₂, rfl⟩
      calc
        edist (w k x₁) (w k x₂) = ENNReal.ofReal (dist (w k x₁) (w k x₂)) := edist_dist _ _
        _ ≤ ENNReal.ofReal (C k * dist x₁ x₂) := ENNReal.ofReal_le_ofReal
              (hlip k x₁ (tightCell_subset w E u hx₁) x₂ (tightCell_subset w E u hx₂))
        _ = ENNReal.ofReal (C k) * edist x₁ x₂ := by rw [ENNReal.ofReal_mul (hC0 k), ← edist_dist]
        _ ≤ ENNReal.ofReal (C k) * ediam (tightCell w E u) :=
              mul_le_mul_of_nonneg_left (edist_le_ediam_of_mem hx₁ hx₂) zero_le
    exact hstep.trans <|
      (mul_le_mul_of_nonneg_left (ediam_tightCell_le hC0 hlip u) zero_le).trans_eq <| by
        rw [wordProd_cons, ENNReal.ofReal_mul (hC0 k), mul_assoc]

private lemma wordProd_le_sup_pow {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ}
    (hc0 : ∀ k : ι, 0 ≤ c k) :
    ∀ u : Word ι, wordProd c u ≤ (Finset.univ.sup' Finset.univ_nonempty c) ^ u.length
  | [] => by simp
  | k :: u => by
    let cmax := Finset.univ.sup' Finset.univ_nonempty c
    have hcmax0 : 0 ≤ cmax :=
      (hc0 (Classical.arbitrary ι)).trans (Finset.le_sup' c (Finset.mem_univ _))
    rw [wordProd_cons, List.length_cons, pow_succ']
    exact mul_le_mul (Finset.le_sup' c (Finset.mem_univ k)) (wordProd_le_sup_pow hc0 u)
      (wordProd_nonneg hc0 u) hcmax0

private lemma wordProd_rpow_eq {ι : Type*} {c : ι → ℝ} (hc0 : ∀ k : ι, 0 ≤ c k) (s : ℝ) :
    ∀ u : Word ι, (wordProd c u) ^ s = wordProd (fun k ↦ (c k) ^ s) u
  | [] => by simp
  | k :: u => by
    rw [wordProd_cons, wordProd_cons, Real.mul_rpow (hc0 k) (wordProd_nonneg hc0 u),
      wordProd_rpow_eq hc0 s u]

/-- Falconer's contracting upper Hausdorff dimension bound: if `E ⊆ Y` is a bounded subset covered
by `⋃ k : ι, w k '' E` where each branch `w k` has Lipschitz constant `C k ∈ (0, 1)` on `E` and
`∑ k : ι, (C k) ^ R = 1`, then `dimH E ≤ ENNReal.ofReal R`. -/
theorem dimH_le_of_iUnion_lipschitzOn {ι Y : Type*} [MetricSpace Y] [Fintype ι] [Nonempty ι]
    {w : ι → Y → Y} {C : ι → ℝ} {R : ℝ} {E : Set Y}
    (hC : ∀ k : ι, 0 < C k ∧ C k < 1) (hR : ∑ k : ι, (C k) ^ R = 1)
    (hEbdd : Bornology.IsBounded E) (hEcov : E ⊆ ⋃ k : ι, w k '' E)
    (hlip : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, dist (w k x) (w k y) ≤ C k * dist x y) :
    dimH E ≤ ENNReal.ofReal R := by
  borelize Y
  have hR0 : 0 ≤ R := nonneg_of_sum_rpow_eq_one hC hR
  have hediam_ne_top : ediam E ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.mp hEbdd
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty C
  have hCmax_pos : 0 < Cmax :=
    (hC (Classical.arbitrary ι)).1.trans_le (Finset.le_sup' C (Finset.mem_univ _))
  have hCmax_lt : Cmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ (hC k).2
  refine le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t_nn, hRt_enn, htb⟩
  let t : ℝ := (t_nn : ℝ)
  have hRt : R < t := by
    by_contra! htR
    exact hRt_enn.not_ge (ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal htR))
  have ht0 : 0 < t := hR0.trans_lt hRt
  suffices hμ0 : μH[t] E = 0 by
    have hne : μH[t_nn] E ≠ ⊤ := by change μH[t] E ≠ ⊤; rw [hμ0]; exact ENNReal.zero_ne_top
    exact (dimH_le_of_hausdorffMeasure_ne_top hne).trans_lt htb
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Cmax ^ n) * ediam E
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Cmax ^ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hCmax_pos.le hCmax_lt)
    simpa only [r, zero_mul] using ENNReal.Tendsto.mul_const hpow (Or.inr hediam_ne_top)
  let cellFam : ∀ n : ℕ, wordsOfLengthFinset ι n → Set Y := fun _ u ↦ tightCell w E u.1
  have hmeas_le : μH[t] E ≤ liminf (fun n ↦ ∑ u : wordsOfLengthFinset ι n,
      ediam (cellFam n u) ^ t) atTop :=
    Measure.hausdorffMeasure_le_liminf_sum t E r hr_tendsto cellFam
      (Eventually.of_forall fun n u ↦ by
        have hlen : u.1.length = n := mem_wordsOfLengthFinset_iff.mp u.2
        exact (ediam_tightCell_le (fun k ↦ (hC k).1.le) hlip u.1).trans
          (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
            ((wordProd_le_sup_pow (fun k ↦ (hC k).1.le) u.1).trans_eq (by rw [hlen]))) zero_le))
      (Eventually.of_forall fun n x hx ↦ by
        rcases mem_iUnion₂.mp (subset_iUnion_tightCell hEcov n hx) with ⟨u, hu, hxu⟩
        exact mem_iUnion.mpr ⟨⟨u, hu⟩, hxu⟩)
  let q : ℝ := ∑ k : ι, (C k) ^ t
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hC k).1.le t
  have hq1 : q < 1 := by
    simpa only [similarityPressure_apply, hR] using strictAnti_similarityPressure
      Finset.univ_nonempty (fun k _ ↦ (hC k).1) (fun k _ ↦ (hC k).2) hRt
  have hediam_t_ne_top : ediam E ^ t ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg ht0.le hediam_ne_top).ne
  have hsum_bound : ∀ n : ℕ, (∑ u : wordsOfLengthFinset ι n, ediam (cellFam n u) ^ t) ≤
      ENNReal.ofReal (q ^ n) * ediam E ^ t := fun n ↦ by
    have hstep : ∀ u : wordsOfLengthFinset ι n, ediam (cellFam n u) ^ t ≤
        ENNReal.ofReal (wordProd (fun k ↦ (C k) ^ t) u.1) * ediam E ^ t := fun u ↦
      (ENNReal.rpow_le_rpow (ediam_tightCell_le (fun k ↦ (hC k).1.le) hlip u.1) ht0.le).trans_eq <|
        (ENNReal.mul_rpow_of_nonneg _ _ ht0.le).trans <| by
          rw [ENNReal.ofReal_rpow_of_pos (wordProd_pos (fun k ↦ (hC k).1) u.1),
            wordProd_rpow_eq (fun k ↦ (hC k).1.le) t u.1]
    calc
      (∑ u : wordsOfLengthFinset ι n, ediam (cellFam n u) ^ t)
          ≤ ∑ u : wordsOfLengthFinset ι n,
              ENNReal.ofReal (wordProd (fun k ↦ (C k) ^ t) u.1) * ediam E ^ t :=
            Finset.sum_le_sum fun u _ ↦ hstep u
      _ = (∑ u ∈ wordsOfLengthFinset ι n,
            ENNReal.ofReal (wordProd (fun k ↦ (C k) ^ t) u)) * ediam E ^ t := by
            rw [← Finset.sum_mul]
            exact congrArg (· * ediam E ^ t) (Finset.sum_coe_sort (wordsOfLengthFinset ι n)
              fun u ↦ ENNReal.ofReal (wordProd (fun k ↦ (C k) ^ t) u))
      _ = ENNReal.ofReal (q ^ n) * ediam E ^ t := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
              wordProd_nonneg (fun k ↦ Real.rpow_nonneg (hC k).1.le t) u),
              sum_wordsOfLengthFinset_wordProd]
  have hupper_tendsto : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (q ^ n) * ediam E ^ t) atTop (𝓝 0) := by
    have hq_pow : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (q ^ n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hq_pow (Or.inr hediam_t_ne_top)
  have hsum_tendsto :
      Tendsto (fun n ↦ ∑ u : wordsOfLengthFinset ι n, ediam (cellFam n u) ^ t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun _ ↦ zero_le) hsum_bound
  exact le_antisymm (hmeas_le.trans_eq hsum_tendsto.liminf_eq) zero_le

/-- A finite family of `C k`-Lipschitz self-maps with `0 < C k < 1` satisfies
`Dynamics.IsHyperbolicIFSWith` with factor `sup_k (Real.toNNReal (C k)) < 1`. -/
theorem isHyperbolicIFSWith_of_lipschitzWith {ι Y : Type*} [PseudoEMetricSpace Y] [Fintype ι]
    {w : ι → Y → Y} {C : ι → ℝ} (hC : ∀ k : ι, 0 < C k ∧ C k < 1)
    (hlip : ∀ k : ι, LipschitzWith (Real.toNNReal (C k)) (w k)) :
    IsHyperbolicIFSWith (Finset.univ.sup fun k ↦ Real.toNNReal (C k)) w :=
  ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr
      fun k _ ↦ Real.toNNReal_lt_one.mpr (hC k).2,
    fun k ↦ (hlip k).weaken (Finset.le_sup (f := fun j ↦ Real.toNNReal (C j)) (Finset.mem_univ k))⟩

/-- A finite family of `C k`-Lipschitz self-maps with `0 < C k < 1` satisfies
`Dynamics.IsHyperbolicIFS`. -/
theorem isHyperbolicIFS_of_lipschitzWith {ι Y : Type*} [PseudoEMetricSpace Y] [Finite ι]
    {w : ι → Y → Y} {C : ι → ℝ} (hC : ∀ k : ι, 0 < C k ∧ C k < 1)
    (hlip : ∀ k : ι, LipschitzWith (Real.toNNReal (C k)) (w k)) : IsHyperbolicIFS w := by
  cases nonempty_fintype ι; exact (isHyperbolicIFSWith_of_lipschitzWith hC hlip).isHyperbolicIFS

/-- Specialization of `Dynamics.dimH_le_of_iUnion_lipschitzOn` to the Hutchinson–Barnsley attractor
on a nonempty complete metric space `Y`. -/
theorem dimH_attractor_le_of_lipschitzWith {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] [Fintype ι] [Nonempty ι] {w : ι → Y → Y} {C : ι → ℝ} {R : ℝ}
    (hC : ∀ k : ι, 0 < C k ∧ C k < 1) (hR : ∑ k : ι, (C k) ^ R = 1)
    (hlip : ∀ k : ι, LipschitzWith (Real.toNNReal (C k)) (w k)) :
    dimH (((isHyperbolicIFS_of_lipschitzWith hC hlip).attractor : Set Y)) ≤
      ENNReal.ofReal R := by
  let hw := isHyperbolicIFS_of_lipschitzWith hC hlip
  refine dimH_le_of_iUnion_lipschitzOn hC hR hw.attractor.isCompact.isBounded
    (iUnion_image_attractor hw).symm.subset fun k x _ y _ ↦ ?_
  simpa only [Real.coe_toNNReal (C k) (hC k).1.le] using (hlip k).dist_le_mul x y

end ContractingUpperBound

/-! ### 3. Falconer's Anti-Lipschitz SSC Lower Bound -/

section AntiLipschitzSSCLowerBound

private lemma exists_sep_of_satisfiesSSC {ι Y : Type*} [MetricSpace Y] [Fintype ι]
    {w : ι → Y → Y} {E : Set Y} (hcard : 2 ≤ Fintype.card ι) (hssc : SatisfiesSSC w E)
    (hcont : ∀ k : ι, ContinuousOn (w k) E) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ i j : ι, i ≠ j → ∀ x ∈ w i '' E, ∀ y ∈ w j '' E, δ₀ ≤ dist x y := by
  classical
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ w p.1 '' E, ∀ y ∈ w p.2 '' E, δ ≤ dist x y := fun p hp ↦ by
    have hc1 := hssc.isCompact.image_of_continuousOn (hcont p.1)
    have hc2 := hssc.isCompact.image_of_continuousOn (hcont p.2)
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := (hc1.prod hc2).exists_isMinOn
      ((hssc.nonempty.image _).prod (hssc.nonempty.image _)) continuous_dist.continuousOn
    exact ⟨dist a₀ b₀,
      dist_pos.mpr fun h ↦ Set.disjoint_left.mp (hssc.pairwise_disjoint hp) ha₀ (h ▸ hb₀),
      fun a ha b hb ↦ isMinOn_iff.mp hmin (a, b) ⟨ha, hb⟩⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  have hS_ne : S.Nonempty := by
    obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦ hpair p.1 (Finset.mem_filter.mp p.2).2
  refine ⟨S.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) δ,
    (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p, fun i j hij x hx y hy ↦ ?_⟩
  have hpS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact (Finset.inf'_le δ (Finset.mem_attach S ⟨(i, j), hpS⟩)).trans (hδ_le ⟨(i, j), hpS⟩ x hx y hy)

private lemma wordMap_image_subset_of_iUnion_eq {ι Y : Type*} {w : ι → Y → Y} {E : Set Y}
    (hE_eq : (⋃ k : ι, w k '' E) = E) (u : Word ι) : wordMap w u '' E ⊆ E :=
  ifsCell_subset_of_mapsTo (fun k ↦ (subset_iUnion (fun j ↦ w j '' E) k).trans hE_eq.subset) u

private lemma injOn_of_antilipschitz {Y : Type*} [MetricSpace Y] {f : Y → Y} {E : Set Y} {c : ℝ}
    (hc : 0 < c) (hanti : ∀ x ∈ E, ∀ y ∈ E, c * dist x y ≤ dist (f x) (f y)) :
    Set.InjOn f E := fun x hx y hy hxy ↦
  dist_le_zero.mp (nonpos_of_mul_nonpos_right (by simpa [hxy] using hanti x hx y hy) hc)

private lemma prefix_of_wordMap_inter_nonempty {ι Y : Type*} [MetricSpace Y] {w : ι → Y → Y}
    {E : Set Y} {c : ι → ℝ} (hssc : SatisfiesSSC w E) (hc : ∀ k : ι, 0 < c k)
    (hanti : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, c k * dist x y ≤ dist (w k x) (w k y)) :
    ∀ {u v : Word ι}, u.length ≤ v.length →
      (wordMap w u '' E ∩ wordMap w v '' E).Nonempty → u <+: v
  | [], _, _, _ => List.nil_prefix
  | _ :: _, [], hlen, _ => by simp at hlen
  | i :: u', j :: v', hlen, ⟨_, hz_u, hz_v⟩ => by
    rw [wordMap_cons, image_comp] at hz_u hz_v
    rcases hz_u with ⟨x, hx_u', rfl⟩; rcases hz_v with ⟨y, hy_v', hxy⟩
    have hxE := wordMap_image_subset_of_iUnion_eq hssc.iUnion_image_eq u' hx_u'
    have hyE := wordMap_image_subset_of_iUnion_eq hssc.iUnion_image_eq v' hy_v'
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hssc.pairwise_disjoint hne) ⟨x, hxE, rfl⟩ ⟨y, hyE, hxy⟩
    subst hij
    obtain rfl : x = y := injOn_of_antilipschitz (hc i) (hanti i) hxE hyE hxy.symm
    exact List.cons_prefix_cons.mpr ⟨rfl, prefix_of_wordMap_inter_nonempty hssc hc hanti
      (Nat.succ_le_succ_iff.mp hlen) ⟨x, hx_u', hy_v'⟩⟩

private lemma exists_branch_of_diam_lt_sep {ι Y : Type*} [MetricSpace Y] {w : ι → Y → Y}
    {E : Set Y} {δ₀ : ℝ} (hssc : SatisfiesSSC w E)
    (hsep : ∀ i j : ι, i ≠ j → ∀ x ∈ w i '' E, ∀ y ∈ w j '' E, δ₀ ≤ dist x y)
    {S : Set Y} (hSne : S.Nonempty) (hSE : S ⊆ E) (hdiam : Metric.diam S < δ₀) :
    ∃ k₀ : ι, S ⊆ w k₀ '' E := by
  obtain ⟨x₀, hx₀S⟩ := hSne
  obtain ⟨k₀, y₀, hy₀E, hy₀_eq⟩ := mem_iUnion.mp (hssc.iUnion_image_eq.symm ▸ hSE hx₀S)
  refine ⟨k₀, fun x hxS ↦ ?_⟩
  obtain ⟨j, y, hyE, hy_eq⟩ := mem_iUnion.mp (hssc.iUnion_image_eq.symm ▸ hSE hxS)
  by_cases hjk : j = k₀
  · subst hjk; exact ⟨y, hyE, hy_eq⟩
  · exfalso; linarith [hsep k₀ j (Ne.symm hjk) x₀ ⟨y₀, hy₀E, hy₀_eq⟩ x ⟨y, hyE, hy_eq⟩,
      Metric.dist_le_diam_of_mem (hssc.isCompact.isBounded.subset hSE) hx₀S hxS]

private lemma exists_stoppingWord_aux {ι Y : Type*} [MetricSpace Y] [Fintype ι] [Nonempty ι]
    {w : ι → Y → Y} {E : Set Y} {c : ι → ℝ} {δ₀ : ℝ}
    (hssc : SatisfiesSSC w E) (hc : ∀ k : ι, 0 < c k ∧ c k < 1) (hδ₀ : 0 < δ₀)
    (hsep : ∀ i j : ι, i ≠ j → ∀ x ∈ w i '' E, ∀ y ∈ w j '' E, δ₀ ≤ dist x y)
    (hanti : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, c k * dist x y ≤ dist (w k x) (w k y)) :
    ∀ (K : ℕ) {S : Set Y} {ρ : ℝ}, S.Nonempty → S ⊆ E → 0 < ρ → Metric.diam S ≤ ρ →
      δ₀ * (Finset.univ.sup' Finset.univ_nonempty c) ^ K ≤ ρ →
      ∃ u : Word ι, S ⊆ wordMap w u '' E ∧ wordProd c u ≤ ρ / δ₀
  | 0, _, _, _, hSE, _, _, hpow => by
    rw [pow_zero, mul_one] at hpow
    exact ⟨[], by simpa using hSE, by rw [wordProd_nil]; exact (one_le_div hδ₀).mpr hpow⟩
  | K + 1, S, ρ, hSne, hSE, hρ, hdiam, hpow => by
    rcases le_or_gt δ₀ ρ with hge | hlt
    · exact ⟨[], by simpa using hSE, by rw [wordProd_nil]; exact (one_le_div hδ₀).mpr hge⟩
    · obtain ⟨k₀, hk₀⟩ := exists_branch_of_diam_lt_sep hssc hsep hSne hSE (hdiam.trans_lt hlt)
      let S₁ : Set Y := E ∩ (w k₀) ⁻¹' S
      have hS_eq : w k₀ '' S₁ = S := by
        ext z; simp only [S₁, mem_image, mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨_, ⟨_, hyS⟩, hzy⟩ ↦ hzy ▸ hyS, fun hz ↦
          let ⟨y, hyE, hyz⟩ := hk₀ hz; ⟨y, ⟨hyE, by rwa [hyz]⟩, hyz⟩⟩
      have hS₁_ne : S₁.Nonempty :=
        let ⟨z, hz⟩ := hSne; let ⟨y, hy, _⟩ := (hS_eq.symm ▸ hz : z ∈ w k₀ '' S₁); ⟨y, hy⟩
      let ρ₁ : ℝ := ρ / c k₀
      have hck₀ : 0 < c k₀ := (hc k₀).1
      have hρ₁_pos : 0 < ρ₁ := div_pos hρ hck₀
      have hS₁_diam : Metric.diam S₁ ≤ ρ₁ :=
        Metric.diam_le_of_forall_dist_le hρ₁_pos.le fun x hx y hy ↦ by
          rw [le_div_iff₀ hck₀, mul_comm]
          exact (hanti k₀ x hx.1 y hy.1).trans
            ((Metric.dist_le_diam_of_mem (hssc.isCompact.isBounded.subset hSE) hx.2 hy.2).trans
              hdiam)
      let cmax := Finset.univ.sup' Finset.univ_nonempty c
      have hcmax_ge : c k₀ ≤ cmax := Finset.le_sup' c (Finset.mem_univ k₀)
      have hpow₁ : δ₀ * cmax ^ K ≤ ρ₁ := by
        rw [le_div_iff₀ hck₀]
        refine ((show (δ₀ * cmax ^ K) * c k₀ ≤ δ₀ * cmax ^ (K + 1) by
          rw [pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hcmax_ge
            (mul_nonneg hδ₀.le (pow_nonneg (hck₀.le.trans hcmax_ge) K)))).trans hpow
      obtain ⟨u₁, hu₁_sub, hu₁_prod⟩ := exists_stoppingWord_aux hssc hc hδ₀ hsep hanti K
        hS₁_ne inter_subset_left hρ₁_pos hS₁_diam hpow₁
      refine ⟨k₀ :: u₁, by rw [wordMap_cons, image_comp, ← hS_eq]; exact image_mono hu₁_sub, ?_⟩
      rw [wordProd_cons]
      exact (mul_le_mul_of_nonneg_left hu₁_prod hck₀.le).trans_eq
        (by dsimp [ρ₁]; field_simp [hck₀.ne', hδ₀.ne'])

private lemma exists_stoppingWord_of_diam_le {ι Y : Type*} [MetricSpace Y] [Finite ι]
    [Nonempty ι] {w : ι → Y → Y} {E : Set Y} {c : ι → ℝ} {δ₀ ρ : ℝ} {S : Set Y}
    (hssc : SatisfiesSSC w E) (hc : ∀ k : ι, 0 < c k ∧ c k < 1) (hδ₀ : 0 < δ₀)
    (hsep : ∀ i j : ι, i ≠ j → ∀ x ∈ w i '' E, ∀ y ∈ w j '' E, δ₀ ≤ dist x y)
    (hanti : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, c k * dist x y ≤ dist (w k x) (w k y))
    (hSne : S.Nonempty) (hSE : S ⊆ E) (hρ : 0 < ρ) (hdiam : Metric.diam S ≤ ρ) :
    ∃ u : Word ι, S ⊆ wordMap w u '' E ∧ wordProd c u ≤ ρ / δ₀ := by
  cases nonempty_fintype ι
  let cmax := Finset.univ.sup' Finset.univ_nonempty c
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hρ hδ₀)
    ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ (hc k).2)
  have hpow : δ₀ * cmax ^ K ≤ ρ := by linarith [(lt_div_iff₀ hδ₀).mp hK, mul_comm (cmax ^ K) δ₀]
  exact exists_stoppingWord_aux hssc hc hδ₀ hsep hanti K hSne hSE hρ hdiam hpow

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have heq : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
      ext b; by_cases h : b ∈ t a <;> simp [h]
    refine (show ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b by
      rw [heq, Finset.sum_union Finset.disjoint_sdiff]
      exact add_le_add_right
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun b _ _ ↦ hf b) _).trans
      (add_le_add_right ih _)

private lemma sum_filter_prefix_rpow_eq {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hc0 : ∀ k : ι, 0 ≤ c k) {r : ℝ} (hr : ∑ k : ι, (c k) ^ r = 1)
    {M : ℕ} {u : Word ι} (huM : u.length ≤ M) [DecidablePred (u <+: ·)] :
    ∑ v ∈ (wordsOfLengthFinset ι M).filter (u <+: ·), (wordProd c v) ^ r = (wordProd c u) ^ r := by
  classical
  have himg : (wordsOfLengthFinset ι (M - u.length)).image (u ++ ·) =
      (wordsOfLengthFinset ι M).filter (u <+: ·) := by
    ext v; simp only [Finset.mem_image, mem_wordsOfLengthFinset_iff, Finset.mem_filter]
    refine ⟨fun ⟨t, ht_len, htv⟩ ↦ ?_, fun ⟨hv_len, t, htv⟩ ↦ ?_⟩
    · subst htv; exact ⟨by rw [List.length_append, ht_len]; omega, List.prefix_append u t⟩
    · subst htv; exact ⟨t, by rw [List.length_append] at hv_len; omega, rfl⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ List.append_cancel_left h)]
  simp_rw [wordProd_append, Real.mul_rpow (wordProd_nonneg hc0 u) (wordProd_nonneg hc0 _),
    ← Finset.mul_sum, wordProd_rpow_eq hc0 r, sum_wordsOfLengthFinset_wordProd, hr, one_pow,
    mul_one]

/-- Under the Strong Separation Condition and branchwise anti-Lipschitz bounds with `0 < r` and
`∑ k : ι, (c k) ^ r = 1`, the `r`-dimensional Hausdorff measure `μH[r] E` is strictly positive. -/
theorem hausdorffMeasure_pos_of_satisfiesSSC_antilipschitz {ι Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Fintype ι] [Nonempty ι]
    {w : ι → Y → Y} {E : Set Y} {c : ι → ℝ} {r : ℝ}
    (hssc : SatisfiesSSC w E) (hcont : ∀ k : ι, ContinuousOn (w k) E)
    (hc : ∀ k : ι, 0 < c k ∧ c k < 1)
    (hanti : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, c k * dist x y ≤ dist (w k x) (w k y))
    (hr_pos : 0 < r) (hr : ∑ k : ι, (c k) ^ r = 1) : 0 < μH[r] E := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hsep⟩ := exists_sep_of_satisfiesSSC
    (two_le_card_of_pos_sum_rpow_eq_one hc hr_pos hr) hssc hcont
  suffices hle_meas : ENNReal.ofReal (δ₀ ^ r) ≤ μH[r] E from
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ₀_pos r)).trans_le hle_meas
  let r₀ : ℝ := δ₀ / 2; have hr₀_pos : 0 < r₀ := half_pos hδ₀_pos
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀_pos) <|
    le_iInf₂ fun t hcov ↦ le_iInf fun ht ↦ ENNReal.le_of_forall_pos_le_add fun ε hε_pos _ ↦ ?_
  let Idx : Type _ := {n : ℕ // (E ∩ t n).Nonempty}
  have hediam_lt : ∀ i : Idx, ediam (t i.1) ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht i.1)
  have hex_η : ∀ i : Idx, ∃ η : ℝ, 0 < η ∧ Metric.diam (t i.1) + η < δ₀ ∧
      (Metric.diam (t i.1) + η) ^ r ≤
        Metric.diam (t i.1) ^ r + (ε : ℝ) * (1 / 2 : ℝ) ^ (i.1 + 1) := fun i ↦ by
    have hd_lt : Metric.diam (t i.1) < δ₀ :=
      (ENNReal.toReal_le_of_le_ofReal hr₀_pos.le (ht i.1)).trans_lt (half_lt_self hδ₀_pos)
    have hδ_pos : 0 < (ε : ℝ) * (1 / 2 : ℝ) ^ (i.1 + 1) :=
      mul_pos (NNReal.coe_pos.mpr hε_pos) (pow_pos (by norm_num) (i.1 + 1))
    obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const (Metric.diam (t i.1)) r (Or.inr hr_pos.le)) _ hδ_pos
    let η : ℝ := min (δ₁ / 2) ((δ₀ - Metric.diam (t i.1)) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (half_pos (sub_pos.mpr hd_lt))
    have hlt := hball <| by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
    rw [Real.dist_eq] at hlt
    exact ⟨η, hη_pos, by linarith [min_le_right (δ₁ / 2) ((δ₀ - Metric.diam (t i.1)) / 2)],
      by linarith [(abs_lt.mp hlt).2]⟩
  choose η hη_pos _ hρ_rpow using hex_η
  let ρ : Idx → ℝ := fun i ↦ Metric.diam (t i.1) + η i
  let U : Idx → Set Y := fun i ↦ ⋃ x ∈ t i.1, Metric.ball x (η i / 2)
  have hU_open : ∀ i : Idx, IsOpen (U i) := fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU_dist : ∀ i : Idx, ∀ y₁ ∈ U i, ∀ y₂ ∈ U i, dist y₁ y₂ ≤ ρ i := fun i y₁ hy₁ y₂ hy₂ ↦ by
    rcases mem_iUnion₂.mp hy₁ with ⟨x₁, hx₁, hd₁⟩; rcases mem_iUnion₂.mp hy₂ with ⟨x₂, hx₂, hd₂⟩
    have hx_dist := Metric.dist_le_diam_of_mem
      (Metric.isBounded_iff_ediam_ne_top.mpr (hediam_lt i)) hx₁ hx₂
    have hy₂_lt : dist x₂ y₂ < η i / 2 := dist_comm x₂ y₂ ▸ Metric.mem_ball.mp hd₂
    have htri := dist_triangle4 y₁ x₁ x₂ y₂; dsimp only [ρ]; linarith [Metric.mem_ball.mp hd₁]
  have hE_cov_U : E ⊆ ⋃ i : Idx, U i := fun x hxE ↦ by
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hcov hxE); let idx : Idx := ⟨n, ⟨x, hxE, hxn⟩⟩
    exact mem_iUnion.mpr ⟨idx,
      mem_iUnion₂.mpr ⟨x, hxn, Metric.mem_ball_self (half_pos (hη_pos idx))⟩⟩
  obtain ⟨F₀, hF₀_cov⟩ := hssc.isCompact.elim_finite_subcover U hU_open hE_cov_U
  let F : Finset Idx := F₀.filter fun i ↦ (E ∩ U i).Nonempty
  have hF_cov_inter : E ⊆ ⋃ i ∈ F, (E ∩ U i) := fun x hxE ↦ by
    rcases mem_iUnion₂.mp (hF₀_cov hxE) with ⟨i, hiF₀, hxUi⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hiF₀, ⟨x, hxE, hxUi⟩⟩, hxE, hxUi⟩
  have hex_word : ∀ j : {i : Idx // i ∈ F},
      ∃ u : Word ι, (E ∩ U j.1) ⊆ wordMap w u '' E ∧ wordProd c u ≤ ρ j.1 / δ₀ := fun j ↦ by
    have hρj_pos : 0 < ρ j.1 := add_pos_of_nonneg_of_pos Metric.diam_nonneg (hη_pos j.1)
    exact exists_stoppingWord_of_diam_le hssc hc hδ₀_pos hsep hanti (Finset.mem_filter.mp j.2).2
      inter_subset_left hρj_pos
      (Metric.diam_le_of_forall_dist_le hρj_pos.le fun a ha b hb ↦ hU_dist j.1 a ha.2 b hb.2)
  choose uWord hu_sub hu_prod using hex_word
  let M : ℕ := F.attach.sup fun j ↦ (uWord j).length
  obtain ⟨x₀, hx₀E⟩ := hssc.nonempty
  have hcov_words : wordsOfLengthFinset ι M ⊆
      F.attach.biUnion fun j ↦ (wordsOfLengthFinset ι M).filter (uWord j <+: ·) := fun v hv ↦ by
    have hv_len : v.length = M := mem_wordsOfLengthFinset_iff.mp hv
    have hzvE := wordMap_image_subset_of_iUnion_eq hssc.iUnion_image_eq v ⟨x₀, hx₀E, rfl⟩
    rcases mem_iUnion₂.mp (hF_cov_inter hzvE) with ⟨i, hiF, hzv_inter⟩
    let j : {i : Idx // i ∈ F} := ⟨i, hiF⟩
    have hlen_le : (uWord j).length ≤ v.length :=
      hv_len ▸ Finset.le_sup (f := fun j' : {i : Idx // i ∈ F} ↦ (uWord j').length)
        (Finset.mem_attach F j)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_attach F j, Finset.mem_filter.mpr ⟨hv,
      prefix_of_wordMap_inter_nonempty hssc (fun k ↦ (hc k).1) hanti hlen_le
        ⟨wordMap w v x₀, hu_sub j hzv_inter, ⟨x₀, hx₀E, rfl⟩⟩⟩⟩
  have hone_le_sum : 1 ≤ ∑ j ∈ F.attach, (wordProd c (uWord j)) ^ r := calc
    (1 : ℝ) = (∑ k : ι, (c k) ^ r) ^ M := by rw [hr, one_pow]
    _ = ∑ v ∈ wordsOfLengthFinset ι M, (wordProd c v) ^ r := by
          rw [← sum_wordsOfLengthFinset_wordProd]
          exact Finset.sum_congr rfl fun v _ ↦ (wordProd_rpow_eq (fun k ↦ (hc k).1.le) r v).symm
    _ ≤ ∑ v ∈ F.attach.biUnion (fun j ↦ (wordsOfLengthFinset ι M).filter (uWord j <+: ·)),
          (wordProd c v) ^ r := Finset.sum_le_sum_of_subset_of_nonneg hcov_words fun v _ _ ↦
            Real.rpow_nonneg (wordProd_nonneg (fun k ↦ (hc k).1.le) v) r
    _ ≤ ∑ j ∈ F.attach, ∑ v ∈ (wordsOfLengthFinset ι M).filter (uWord j <+: ·),
          (wordProd c v) ^ r := sum_biUnion_le_of_nonneg F.attach _ fun v ↦
            Real.rpow_nonneg (wordProd_nonneg (fun k ↦ (hc k).1.le) v) r
    _ = ∑ j ∈ F.attach, (wordProd c (uWord j)) ^ r :=
          Finset.sum_congr rfl fun j _ ↦ sum_filter_prefix_rpow_eq (fun k ↦ (hc k).1.le) hr
            (Finset.le_sup (f := fun j' : {i : Idx // i ∈ F} ↦ (uWord j').length)
              (Finset.mem_attach F j))
  have hδ₀_r_le_F₀ : δ₀ ^ r ≤ ∑ i ∈ F₀, (ρ i) ^ r := by
    have hsum_div : 1 ≤ (∑ i ∈ F, (ρ i) ^ r) / δ₀ ^ r := calc
      (1 : ℝ) ≤ ∑ j ∈ F.attach, (wordProd c (uWord j)) ^ r := hone_le_sum
      _ ≤ ∑ j ∈ F.attach, (ρ j.1 / δ₀) ^ r := Finset.sum_le_sum fun j _ ↦
            Real.rpow_le_rpow (wordProd_nonneg (fun k ↦ (hc k).1.le) _) (hu_prod j) hr_pos.le
      _ = ∑ i ∈ F, (ρ i / δ₀) ^ r := Finset.sum_attach F fun i ↦ (ρ i / δ₀) ^ r
      _ = ∑ i ∈ F, (ρ i) ^ r / δ₀ ^ r := Finset.sum_congr rfl fun i _ ↦
            Real.div_rpow (add_pos_of_nonneg_of_pos Metric.diam_nonneg (hη_pos i)).le hδ₀_pos.le r
      _ = (∑ i ∈ F, (ρ i) ^ r) / δ₀ ^ r := (Finset.sum_div _ _ _).symm
    have hF_le : δ₀ ^ r ≤ ∑ i ∈ F, (ρ i) ^ r := by
      simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hδ₀_pos r)).mp hsum_div
    exact hF_le.trans <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F₀)
      fun i _ _ ↦ Real.rpow_nonneg (add_pos_of_nonneg_of_pos Metric.diam_nonneg (hη_pos i)).le r
  let Fnat : Finset ℕ := F₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hgeom : ∑ i ∈ F₀, (1 / 2 : ℝ) ^ (i.1 + 1) ≤ 1 := by
    have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_two.mul_right (1 / 2)).congr fun _ ↦ by ring
    have hmap : ∑ i ∈ F₀, (1 / 2 : ℝ) ^ (i.1 + 1) = ∑ n ∈ Fnat, (1 / 2 : ℝ) ^ (n + 1) := by
      dsimp only [Fnat]; rw [Finset.sum_map]; rfl
    rw [hmap]
    exact (hsumm.sum_le_tsum Fnat fun _ _ ↦ by positivity).trans_eq <| by
      rw [show (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2) from
        (tsum_mul_right.symm.trans (tsum_congr fun n ↦ pow_succ (1 / 2 : ℝ) n)).symm,
        tsum_geometric_two]; norm_num
  have hreal_bound : δ₀ ^ r ≤ (∑ i ∈ F₀, Metric.diam (t i.1) ^ r) + (ε : ℝ) := by
    have h1 := hδ₀_r_le_F₀.trans (Finset.sum_le_sum fun i _ ↦ hρ_rpow i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1; nlinarith [ε.coe_nonneg]
  calc
    ENNReal.ofReal (δ₀ ^ r)
        ≤ ENNReal.ofReal ((∑ i ∈ F₀, Metric.diam (t i.1) ^ r) + (ε : ℝ)) :=
          ENNReal.ofReal_le_ofReal hreal_bound
    _ = (∑ i ∈ F₀, ENNReal.ofReal (Metric.diam (t i.1) ^ r)) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _) ε.coe_nonneg,
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _,
            ENNReal.ofReal_coe_nnreal]
    _ = (∑ n ∈ Fnat, ⨆ _ : (t n).Nonempty, ediam (t n) ^ r) + (ε : ℝ≥0∞) := by
          refine congrArg (· + (ε : ℝ≥0∞)) ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
            (Finset.sum_map F₀ ⟨Subtype.val, Subtype.val_injective⟩
              (fun n ↦ ⨆ _ : (t n).Nonempty, ediam (t n) ^ r)).symm)
          dsimp only [Function.Embedding.coeFn_mk]
          rw [ciSup_pos (i.2.mono inter_subset_right),
            ← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hr_pos.le,
            Metric.diam, ENNReal.ofReal_toReal (hediam_lt i)]
    _ ≤ (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ r) + (ε : ℝ≥0∞) :=
          add_le_add_left (sum_le_tsum Fnat) _

/-- Falconer's anti-Lipschitz lower Hausdorff dimension bound under the Strong Separation Condition:
if `E ⊆ Y` satisfies `Dynamics.SatisfiesSSC w E`, each `w k` is continuous on `E` and satisfies
`c k * dist x y ≤ dist (w k x) (w k y)` on `E` with `0 < c k < 1`, and `∑ k : ι, (c k) ^ r = 1`,
then `ENNReal.ofReal r ≤ dimH E`. -/
theorem le_dimH_of_satisfiesSSC_antilipschitz {ι Y : Type*} [MetricSpace Y]
    [Fintype ι] [Nonempty ι] {w : ι → Y → Y} {E : Set Y} {c : ι → ℝ} {r : ℝ}
    (hssc : SatisfiesSSC w E) (hcont : ∀ k : ι, ContinuousOn (w k) E)
    (hc : ∀ k : ι, 0 < c k ∧ c k < 1)
    (hanti : ∀ k : ι, ∀ x ∈ E, ∀ y ∈ E, c k * dist x y ≤ dist (w k x) (w k y))
    (hr : ∑ k : ι, (c k) ^ r = 1) : ENNReal.ofReal r ≤ dimH E := by
  borelize Y
  rcases eq_or_lt_of_le (nonneg_of_sum_rpow_eq_one hc hr) with rfl | hr_pos
  · simp
  · by_contra! hlt
    have hlt_nn : dimH E < ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) := by
      rwa [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal r hr_pos.le]
    have hzero : μH[(Real.toNNReal r : ℝ)] E = 0 := hausdorffMeasure_of_dimH_lt hlt_nn
    rw [Real.coe_toNNReal r hr_pos.le] at hzero
    exact (hausdorffMeasure_pos_of_satisfiesSSC_antilipschitz hssc hcont hc hanti hr_pos hr).ne'
      hzero

end AntiLipschitzSSCLowerBound

/-! ### 4. Bi-Lipschitz SOSC Hausdorff Dimension Theorem on Complete Metric Spaces -/

section BiLipschitzSOSCDimension

private lemma wordMap_bilipschitz_bounds {ι Y : Type*} [PseudoMetricSpace Y] {w : ι → Y → Y}
    {c C : ι → ℝ} (hcC : ∀ k : ι, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ k : ι, ∀ x y : Y, c k * dist x y ≤ dist (w k x) (w k y) ∧
      dist (w k x) (w k y) ≤ C k * dist x y) :
    ∀ (v : Word ι) (x y : Y),
      wordProd c v * dist x y ≤ dist (wordMap w v x) (wordMap w v y) ∧
        dist (wordMap w v x) (wordMap w v y) ≤ wordProd C v * dist x y
  | [], _, _ => by simp
  | k :: v, x, y => by
    obtain ⟨hlo, hhi⟩ := wordMap_bilipschitz_bounds hcC hbilip v x y
    obtain ⟨hk_lo, hk_hi⟩ := hbilip k (wordMap w v x) (wordMap w v y)
    simp only [wordMap_cons, Function.comp_apply, wordProd_cons]
    exact ⟨(mul_assoc (c k) _ _).trans_le
        ((mul_le_mul_of_nonneg_left hlo (hcC k).1.le).trans hk_lo),
      hk_hi.trans ((mul_le_mul_of_nonneg_left hhi ((hcC k).1.le.trans (hcC k).2.1)).trans_eq
        (mul_assoc (C k) _ _).symm)⟩

private lemma wordProd_le_one_of_le_one {ι : Type*} {C : ι → ℝ}
    (hC0 : ∀ k : ι, 0 ≤ C k) (hC1 : ∀ k : ι, C k ≤ 1) : ∀ v : Word ι, wordProd C v ≤ 1
  | [] => by simp
  | k :: v => by
    rw [wordProd_cons]
    exact (mul_le_mul (hC1 k) (wordProd_le_one_of_le_one hC0 hC1 v)
      (wordProd_nonneg hC0 v) zero_le_one).trans_eq (one_mul 1)

private lemma wordProd_lt_one_of_ne_nil {ι : Type*} {C : ι → ℝ}
    (hC : ∀ k : ι, 0 < C k ∧ C k < 1) {v : Word ι} (hv : v ≠ []) : wordProd C v < 1 := by
  cases v with
  | nil => exact (hv rfl).elim
  | cons k t =>
    rw [wordProd_cons]
    exact (mul_le_of_le_one_right (hC k).1.le
      (wordProd_le_one_of_le_one (fun j ↦ (hC j).1.le) (fun j ↦ (hC j).2.le) t)).trans_lt (hC k).2

private lemma exists_word_mem_of_iUnion_eq {ι Y : Type*} {w : ι → Y → Y} {E : Set Y}
    (hE_eq : (⋃ k : ι, w k '' E) = E) :
    ∀ (N : ℕ) {x : Y}, x ∈ E → ∃ u : Word ι, u.length = N ∧ x ∈ wordMap w u '' E
  | 0, _, hx => ⟨[], rfl, by simpa using hx⟩
  | N + 1, _, hx => by
    obtain ⟨k, y, hyE, rfl⟩ := mem_iUnion.mp (hE_eq.symm ▸ hx)
    obtain ⟨u, hu_len, hy_u⟩ := exists_word_mem_of_iUnion_eq hE_eq N hyE
    exact ⟨k :: u, by simp [hu_len], by rw [wordMap_cons, image_comp]; exact ⟨y, hy_u, rfl⟩⟩

private lemma wordMap_open_subset {ι Y : Type*} {w : ι → Y → Y} {O : Set Y}
    (hO_sub : ∀ k : ι, w k '' O ⊆ O) : ∀ v : Word ι, wordMap w v '' O ⊆ O
  | [] => by simp
  | k :: v => by
    rw [wordMap_cons, image_comp]
    exact (image_mono (wordMap_open_subset hO_sub v)).trans (hO_sub k)

private lemma disjoint_wordMap_open_of_ne {ι Y : Type*} {w : ι → Y → Y} {O : Set Y}
    (hinj : ∀ k : ι, Function.Injective (w k)) (hO_sub : ∀ k : ι, w k '' O ⊆ O)
    (hO_disj : Pairwise fun i j ↦ Disjoint (w i '' O) (w j '' O)) :
    ∀ {v₁ v₂ : Word ι}, v₁.length = v₂.length → v₁ ≠ v₂ →
      Disjoint (wordMap w v₁ '' O) (wordMap w v₂ '' O)
  | [], [], _, hne => (hne rfl).elim
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | k₁ :: t₁, k₂ :: t₂, hlen, hne => by
    rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
    by_cases hk : k₁ = k₂
    · subst hk
      have hrec := disjoint_wordMap_open_of_ne hinj hO_sub hO_disj (Nat.succ.inj hlen)
        (fun ht ↦ hne (congrArg (List.cons k₁) ht))
      exact Set.disjoint_left.mpr fun _ ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦
        Set.disjoint_left.mp hrec ha ((hinj k₁ (hza.trans hzb.symm)) ▸ hb)
    · exact (hO_disj hk).mono (image_mono (wordMap_open_subset hO_sub t₁))
        (image_mono (wordMap_open_subset hO_sub t₂))

private lemma wordProd_ofFn_rpow {ι : Type*} {c : ι → ℝ} (hc0 : ∀ k : ι, 0 ≤ c k) (s : ℝ) :
    ∀ (n : ℕ) (j : Fin n → ι), (wordProd c (List.ofFn j)) ^ s = ∏ m : Fin n, (c (j m)) ^ s
  | 0, _ => by simp
  | n + 1, j => by
    rw [List.ofFn_succ, wordProd_cons,
      Real.mul_rpow (hc0 (j 0)) (wordProd_nonneg hc0 (List.ofFn fun i ↦ j i.succ)),
      wordProd_ofFn_rpow hc0 s n (fun i ↦ j i.succ), Fin.prod_univ_succ]

private lemma sum_pi_prod_eq_pow {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ℕ) :
    ∑ j : Fin n → ι, ∏ m : Fin n, f (j m) = (∑ k : ι, f k) ^ n :=
  (Fintype.prod_sum (fun (_ : Fin n) (k : ι) ↦ f k)).symm.trans (by simp)

/-- Bi-Lipschitz family hyperbolicity: if `0 < c k ≤ C k < 1` and each `w k` satisfies
`c k * dist x y ≤ dist (w k x) (w k y) ≤ C k * dist x y`, then `w` satisfies
`Dynamics.IsHyperbolicIFS`. -/
theorem isHyperbolicIFS_of_bilipschitz {ι Y : Type*} [PseudoMetricSpace Y] [Finite ι]
    {w : ι → Y → Y} {c C : ι → ℝ} (hcC : ∀ k : ι, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ k : ι, ∀ x y : Y, c k * dist x y ≤ dist (w k x) (w k y) ∧
      dist (w k x) (w k y) ≤ C k * dist x y) : IsHyperbolicIFS w :=
  isHyperbolicIFS_of_lipschitzWith
    (fun k ↦ ⟨(hcC k).1.trans_le (hcC k).2.1, (hcC k).2.2⟩)
    (fun k ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal (C k) ((hcC k).1.le.trans (hcC k).2.1)]; exact (hbilip k x y).2)

/-- Two-sided Hausdorff dimension theorem for bi-Lipschitz iterated function systems on complete
metric spaces under `Dynamics.SatisfiesMetricSOSC`: if `E ⊆ Y` is nonempty, compact, and
self-similar (`(⋃ k, w k '' E) = E`), each `w k` is `(c k, C k)`-bi-Lipschitz with
`0 < c k ≤ C k < 1`, `SatisfiesMetricSOSC w E` holds, `∑ k : ι, (c k) ^ r = 1`, and
`∑ k : ι, (C k) ^ R = 1`, then `ENNReal.ofReal r ≤ dimH E ∧ dimH E ≤ ENNReal.ofReal R`. -/
theorem dimH_bounds_of_satisfiesMetricSOSC {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Fintype ι] [Nonempty ι] {w : ι → Y → Y} {E : Set Y} {c C : ι → ℝ} {r R : ℝ}
    (hE_comp : IsCompact E) (hE_ne : E.Nonempty) (hE_eq : (⋃ k : ι, w k '' E) = E)
    (hcC : ∀ k : ι, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ k : ι, ∀ x y : Y, c k * dist x y ≤ dist (w k x) (w k y) ∧
      dist (w k x) (w k y) ≤ C k * dist x y)
    (hsosc : SatisfiesMetricSOSC w E)
    (hr : ∑ k : ι, (c k) ^ r = 1) (hR : ∑ k : ι, (C k) ^ R = 1) :
    ENNReal.ofReal r ≤ dimH E ∧ dimH E ≤ ENNReal.ofReal R := by
  have hc : ∀ k : ι, 0 < c k ∧ c k < 1 := fun k ↦ ⟨(hcC k).1, (hcC k).2.1.trans_lt (hcC k).2.2⟩
  have hC : ∀ k : ι, 0 < C k ∧ C k < 1 := fun k ↦ ⟨(hcC k).1.trans_le (hcC k).2.1, (hcC k).2.2⟩
  refine ⟨?_, dimH_le_of_iUnion_lipschitzOn hC hR hE_comp.isBounded hE_eq.symm.subset
    fun k x _ y _ ↦ (hbilip k x y).2⟩
  rcases eq_or_lt_of_le (nonneg_of_sum_rpow_eq_one hc hr) with rfl | hr_pos
  · simp
  · have _ : Nonempty Y := let ⟨y₀, _⟩ := hE_ne; ⟨y₀⟩
    have hcard : 2 ≤ Fintype.card ι := two_le_card_of_pos_sum_rpow_eq_one hc hr_pos hr
    obtain ⟨O, hO_open, ⟨p, hpO, hpE⟩, hO_sub, hO_disj⟩ := hsosc
    obtain ⟨ε, hε_pos, hball_O⟩ := Metric.isOpen_iff.mp hO_open p hpO
    let hhyp := isHyperbolicIFSWith_of_lipschitzWith hC fun k ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal (C k) (hC k).1.le]; exact (hbilip k x y).2
    let ρ : ℝ := (Finset.univ.sup fun k ↦ Real.toNNReal (C k) : ℝ≥0)
    have htend_diam : Tendsto (fun N : ℕ ↦ ρ ^ N * Metric.diam E) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
        (NNReal.coe_lt_one.mpr hhyp.lt_one)).mul_const (Metric.diam E)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend_diam.eventually (gt_mem_nhds hε_pos))
    obtain ⟨u₀, hu₀_len, hpu₀⟩ := exists_word_mem_of_iUnion_eq hE_eq N₀ hpE
    have hu₀_O : wordMap w u₀ '' E ⊆ O := fun z hz ↦ hball_O <| Metric.mem_ball.mpr <| by
      have hbd : Bornology.IsBounded (wordMap w u₀ '' E) := by
        simpa only [ifsCell_def] using (isCompact_ifsCell hhyp.continuous hE_comp u₀).isBounded
      have hd1 := Metric.dist_le_diam_of_mem hbd hz hpu₀
      have hd2 : Metric.diam (wordMap w u₀ '' E) ≤ ρ ^ N₀ * Metric.diam E := by
        simpa only [ifsCell_def, hu₀_len] using diam_ifsCell_le hhyp hE_comp.isBounded u₀
      exact (hd1.trans hd2).trans_lt (hN₀ N₀ le_rfl)
    have hinj : ∀ k : ι, Function.Injective (w k) := fun k x y hxy ↦
      dist_le_zero.mp (nonpos_of_mul_nonpos_right (by simpa [hxy] using (hbilip k x y).1) (hc k).1)
    by_contra! hdim_lt
    have hdim_ne_top : dimH E ≠ ⊤ := (hdim_lt.trans ENNReal.ofReal_lt_top).ne
    let d : ℝ := (dimH E).toReal; have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
    have hdim_eq : dimH E = ENNReal.ofReal d := (ENNReal.ofReal_toReal hdim_ne_top).symm
    have hd_lt_r : d < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hdim_eq ▸ hdim_lt)
    let Qd : ℝ := ∑ k : ι, (c k) ^ d
    have hQd_gt : 1 < Qd := by
      simpa only [similarityPressure_apply, hr] using strictAnti_similarityPressure
        Finset.univ_nonempty (fun k _ ↦ (hc k).1) (fun k _ ↦ (hc k).2) hd_lt_r
    have hu₀_pos : 0 < wordProd c u₀ := wordProd_pos (fun k ↦ (hc k).1) u₀
    have hu₀_le_one : wordProd c u₀ ≤ 1 :=
      wordProd_le_one_of_le_one (fun k ↦ (hc k).1.le) (fun k ↦ (hc k).2.le) u₀
    have hc_le_C : ∀ v : Word ι, wordProd c v ≤ wordProd C v := fun v ↦ by
      induction v with
      | nil => simp
      | cons k t ih =>
        rw [wordProd_cons, wordProd_cons]
        exact mul_le_mul (hcC k).2.1 ih (wordProd_nonneg (fun i ↦ (hc i).1.le) t) (hC k).1.le
    have hQd_bound : ∀ n : ℕ, 1 ≤ n → Qd ^ n ≤ 1 / (wordProd c u₀) ^ r := fun n hn1 ↦ by
      let L : (Fin n → ι) → Y → Y := fun j ↦ wordMap w (List.ofFn j ++ u₀)
      let cL : (Fin n → ι) → ℝ := fun j ↦ wordProd c (List.ofFn j ++ u₀)
      let CL : (Fin n → ι) → ℝ := fun j ↦ wordProd C (List.ofFn j ++ u₀)
      have hne_nil : ∀ j : Fin n → ι, List.ofFn j ++ u₀ ≠ [] := fun j h ↦ by
        have hlen := congrArg List.length h
        simp only [List.length_append, List.length_ofFn, List.length_nil] at hlen; omega
      have hcCL : ∀ j : Fin n → ι, 0 < cL j ∧ cL j ≤ CL j ∧ CL j < 1 := fun j ↦
        ⟨wordProd_pos (fun k ↦ (hc k).1) _, hc_le_C _, wordProd_lt_one_of_ne_nil hC (hne_nil j)⟩
      have hL_bilip : ∀ (j : Fin n → ι) (x y : Y),
          cL j * dist x y ≤ dist (L j x) (L j y) ∧ dist (L j x) (L j y) ≤ CL j * dist x y :=
        fun j x y ↦ wordMap_bilipschitz_bounds hcC hbilip (List.ofFn j ++ u₀) x y
      let hL_hyp : IsHyperbolicIFS L := isHyperbolicIFS_of_bilipschitz hcCL hL_bilip
      let An : Set Y := (hL_hyp.attractor : Set Y)
      have hAn_sub_E : An ⊆ E :=
        attractor_subset_of_mapsTo hL_hyp hE_comp.isClosed hE_ne fun j x hxE ↦
          wordMap_image_subset_of_iUnion_eq hE_eq (List.ofFn j ++ u₀) ⟨x, hxE, rfl⟩
      have hL_ssc : SatisfiesSSC L An := by
        refine ⟨hL_hyp.attractor.isCompact, hL_hyp.attractor.nonempty,
          iUnion_image_attractor hL_hyp, fun j₁ j₂ hj₁₂ ↦ ?_⟩
        have hsub : ∀ j : Fin n → ι, L j '' An ⊆ wordMap w (List.ofFn j) '' O := fun j ↦
          (image_mono hAn_sub_E).trans <| by
            dsimp [L]; rw [wordMap_append, image_comp]; exact image_mono hu₀_O
        exact (disjoint_wordMap_open_of_ne hinj hO_sub hO_disj (by rw [List.length_ofFn,
          List.length_ofFn]) (fun heq ↦ hj₁₂ (List.ofFn_injective heq))).mono (hsub j₁) (hsub j₂)
      have hcard_Jn : 2 ≤ Fintype.card (Fin n → ι) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin]
        exact (Nat.pow_le_pow_right (by omega) hn1).trans (Nat.pow_le_pow_left hcard n)
      obtain ⟨rn, ⟨hrn_sum, _⟩, _⟩ := existsUnique_sum_rpow_eq_one hcard_Jn
        fun j ↦ ⟨(hcCL j).1, (hcCL j).2.1.trans_lt (hcCL j).2.2⟩
      have hrn_le_An : ENNReal.ofReal rn ≤ dimH An :=
        le_dimH_of_satisfiesSSC_antilipschitz hL_ssc (fun j ↦ (hL_hyp.continuous j).continuousOn)
          (fun j ↦ ⟨(hcCL j).1, (hcCL j).2.1.trans_lt (hcCL j).2.2⟩)
          (fun j x _ y _ ↦ (hL_bilip j x y).1) hrn_sum
      have hrn_le_d : rn ≤ d := (ENNReal.ofReal_le_ofReal_iff hd_nonneg).mp <|
        hrn_le_An.trans ((dimH_mono hAn_sub_E).trans_eq hdim_eq)
      have hprod_eq : (∑ k : ι, (c k) ^ rn) ^ n * (wordProd c u₀) ^ rn = 1 := by
        rw [← hrn_sum]
        have hterm : ∀ j : Fin n → ι,
            (cL j) ^ rn = (∏ m : Fin n, (c (j m)) ^ rn) * (wordProd c u₀) ^ rn := fun j ↦ by
          dsimp [cL]
          rw [wordProd_append, Real.mul_rpow (wordProd_nonneg (fun k ↦ (hc k).1.le) _) hu₀_pos.le,
            wordProd_ofFn_rpow (fun k ↦ (hc k).1.le) rn n j]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul,
          sum_pi_prod_eq_pow (fun k ↦ (c k) ^ rn) n]
      have hQd_le_sum : Qd ≤ ∑ k : ι, (c k) ^ rn := Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow_of_exponent_ge (hc k).1 (hc k).2.le hrn_le_d
      have hu₀_r_le : (wordProd c u₀) ^ r ≤ (wordProd c u₀) ^ rn :=
        Real.rpow_le_rpow_of_exponent_ge hu₀_pos hu₀_le_one (hrn_le_d.trans hd_lt_r.le)
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hu₀_pos r)).mpr <|
        (mul_le_mul (pow_le_pow_left₀ (by linarith) hQd_le_sum n) hu₀_r_le
          (Real.rpow_pos_of_pos hu₀_pos r).le
          (pow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hc k).1.le rn) n)).trans_eq
          hprod_eq
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (tendsto_pow_atTop_atTop_of_one_lt hQd_gt).eventually
        (Filter.eventually_gt_atTop (1 / (wordProd c u₀) ^ r))
    exact (hN (max N 1) (le_max_left N 1)).not_ge (hQd_bound (max N 1) (le_max_right N 1))

/-- Attractor specialization of `Dynamics.dimH_bounds_of_satisfiesMetricSOSC`: for a bi-Lipschitz
iterated function system `w` on a nonempty complete metric space `Y` satisfying
`Dynamics.SatisfiesMetricSOSC` on its attractor, the Hausdorff dimension of the attractor lies in
`[ENNReal.ofReal r, ENNReal.ofReal R]`. -/
theorem dimH_attractor_bounds_of_satisfiesMetricSOSC {ι Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [Nonempty Y] [Fintype ι] [Nonempty ι]
    {w : ι → Y → Y} {c C : ι → ℝ} {r R : ℝ}
    (hcC : ∀ k : ι, 0 < c k ∧ c k ≤ C k ∧ C k < 1)
    (hbilip : ∀ k : ι, ∀ x y : Y, c k * dist x y ≤ dist (w k x) (w k y) ∧
      dist (w k x) (w k y) ≤ C k * dist x y)
    (hsosc : SatisfiesMetricSOSC w ((isHyperbolicIFS_of_bilipschitz hcC hbilip).attractor : Set Y))
    (hr : ∑ k : ι, (c k) ^ r = 1) (hR : ∑ k : ι, (C k) ^ R = 1) :
    let hw := isHyperbolicIFS_of_bilipschitz hcC hbilip
    ENNReal.ofReal r ≤ dimH (hw.attractor : Set Y) ∧
      dimH (hw.attractor : Set Y) ≤ ENNReal.ofReal R := by
  let hw := isHyperbolicIFS_of_bilipschitz hcC hbilip
  exact dimH_bounds_of_satisfiesMetricSOSC hw.attractor.isCompact hw.attractor.nonempty
    (iUnion_image_attractor hw) hcC hbilip hsosc hr hR

end BiLipschitzSOSCDimension

/-! ### 5. Completeness and `ℓ¹` Metric on `Icc a b × ℂ` -/

section IccProdComplexLpOne

/-- For every `a, b : ℝ`, `WithLp 1 (Set.Icc a b × ℂ)` is a complete metric space under its `ℓ¹`
product metric. -/
theorem completeSpace_withLp_one_Icc_prod_complex (a b : ℝ) :
    CompleteSpace (WithLp 1 (Set.Icc a b × ℂ)) := inferInstance

/-- When `a ≤ b`, `WithLp 1 (Set.Icc a b × ℂ)` is nonempty. -/
theorem nonempty_withLp_one_Icc_prod_complex {a b : ℝ} (hab : a ≤ b) :
    Nonempty (WithLp 1 (Set.Icc a b × ℂ)) := ⟨WithLp.toLp 1 (⟨a, left_mem_Icc.mpr hab⟩, 0)⟩

/-- Exact `ℓ¹` distance formula `D((t₁, z₁), (t₂, z₂)) = |t₁ - t₂| + ‖z₁ - z₂‖` on
`WithLp 1 (Set.Icc a b × ℂ)`. -/
@[simp, grind =] theorem dist_toLp_one_Icc_prod_complex {a b : ℝ} (p q : Set.Icc a b × ℂ) :
    dist (WithLp.toLp 1 p) (WithLp.toLp 1 q) = |(p.1 : ℝ) - (q.1 : ℝ)| + ‖p.2 - q.2‖ := by
  simpa [Subtype.dist_eq, Real.dist_eq, dist_eq_norm] using
    WithLp.prod_dist_eq_add (p := 1) (by norm_num) (WithLp.toLp 1 p) (WithLp.toLp 1 q)

/-- Canonical isometric embedding of `WithLp 1 (Set.Icc a b × ℂ)` into `WithLp 1 (ℝ × ℂ)`. -/
@[expose] def iccProdComplexToLpOne (a b : ℝ) (p : WithLp 1 (Set.Icc a b × ℂ)) : WithLp 1 (ℝ × ℂ) :=
  WithLp.toLp 1 ((p.ofLp.1 : ℝ), p.ofLp.2)

/-- Definitional unfolding of `Dynamics.iccProdComplexToLpOne`. -/
theorem iccProdComplexToLpOne_def (a b : ℝ) :
    iccProdComplexToLpOne a b = fun p ↦ WithLp.toLp 1 ((p.ofLp.1 : ℝ), p.ofLp.2) := rfl

/-- Pointwise evaluation of `Dynamics.iccProdComplexToLpOne`. -/
@[simp, grind =] theorem iccProdComplexToLpOne_apply {a b : ℝ} (p : WithLp 1 (Set.Icc a b × ℂ)) :
    iccProdComplexToLpOne a b p = WithLp.toLp 1 ((p.ofLp.1 : ℝ), p.ofLp.2) := rfl

/-- `Dynamics.iccProdComplexToLpOne a b` is an isometry into `WithLp 1 (ℝ × ℂ)`. -/
theorem isometry_iccProdComplexToLpOne (a b : ℝ) : Isometry (iccProdComplexToLpOne a b) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [iccProdComplexToLpOne_apply, iccProdComplexToLpOne_apply]
  have h1 := WithLp.prod_dist_eq_add (p := 1) (by norm_num)
    (WithLp.toLp 1 ((p.ofLp.1 : ℝ), p.ofLp.2)) (WithLp.toLp 1 ((q.ofLp.1 : ℝ), q.ofLp.2))
  simpa [Subtype.dist_eq] using h1.trans (WithLp.prod_dist_eq_add (p := 1) (by norm_num) p q).symm

/-- Isometric invariance of Hausdorff dimension under `Dynamics.iccProdComplexToLpOne a b`. -/
@[simp] theorem dimH_image_iccProdComplexToLpOne {a b : ℝ} (S : Set (WithLp 1 (Set.Icc a b × ℂ))) :
    dimH (iccProdComplexToLpOne a b '' S) = dimH S :=
  (isometry_iccProdComplexToLpOne a b).dimH_image S

/-- The Hausdorff dimension of any `S ⊆ WithLp 1 (Set.Icc a b × ℂ)` equals the Hausdorff dimension
of its underlying subset image in `ℝ × ℂ`. -/
theorem dimH_image_toProd_iccProdComplex {a b : ℝ} (S : Set (WithLp 1 (Set.Icc a b × ℂ))) :
    dimH ((fun p : WithLp 1 (Set.Icc a b × ℂ) ↦ ((p.ofLp.1 : ℝ), p.ofLp.2)) '' S) = dimH S := by
  have himg : WithLp.toLp 1 ''
      ((fun p : WithLp 1 (Set.Icc a b × ℂ) ↦ ((p.ofLp.1 : ℝ), p.ofLp.2)) '' S) =
      iccProdComplexToLpOne a b '' S := by ext z; simp [iccProdComplexToLpOne]
  rw [← Metric.dimH_image_toLp_one_prod, himg, dimH_image_iccProdComplexToLpOne]

end IccProdComplexLpOne

end Dynamics

end Papers.arxiv_2204_03622

end
