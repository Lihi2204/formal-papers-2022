module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16058.InducedGraph

/-!
# Euler Characteristic, Finite Subtree Jumps, and Support Lower Bound

Measure-theoretic Euler characteristic, removed-leaves bounds, monotonicity, finite-tree jump
components, component weight double counting, and the `α + β` support-measure lower bound for
non-integer-proportional tiling levels (`thmA2_3`) in Etkind & Lev, *Functions tiling
simultaneously with two arithmetic progressions* (`arXiv:2211.16058`), Section 7 (Subsections
7.5–7.6) and Section 2.

## Main declarations

- Euler characteristic & leaf-measure estimates: `circle_subset_measure_ne_top`, `eulerChar`,
  `eulerChar_def`, `lemJ1_1_left`, `lemJ1_1_right`, `lemJ1_1`, `lemLeavsExist`,
  `leavesBound_zero`, `leavesBound_succ`, `eulerChar_succ_even`, `eulerChar_succ_odd`,
  `eulerChar_sub_succ_eq`, `lemMonoton`.
- Finite subtree jumps, weight double counting, and general support lower bound:
  `lemJump`, `DoubleCount`, `thmA2_3`.

## Source correspondence

- , , , ,
  , , , ,
  : `eulerChar`, `lemJ1_1`, `lemLeavsExist`, `leavesBound_zero`,
  `leavesBound_succ`, `eulerChar_succ_even`, `eulerChar_succ_odd`, `eulerChar_sub_succ_eq`,
  `lemMonoton`
- : `lemJump`
- , : `DoubleCount`
- : `thmA2_3`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2211_16058

section EulerCharacteristic

/-- Measure-theoretic Euler characteristic
`m(inducedLeftVerts α Ω) + m(inducedRightVerts β Ω) - m(Ω)` associated to `Ω ⊆ ℝ` and periods
`0 < α, β`. -/
noncomputable def eulerChar (α β : ℝ) [Fact (0 < α)] [Fact (0 < β)] (Ω : Set ℝ) : ℝ :=
  (volume (inducedLeftVerts α Ω)).toReal + (volume (inducedRightVerts β Ω)).toReal -
    (volume Ω).toReal

theorem eulerChar_def (α β : ℝ) [Fact (0 < α)] [Fact (0 < β)] (Ω : Set ℝ) :
    eulerChar α β Ω = (volume (inducedLeftVerts α Ω)).toReal +
      (volume (inducedRightVerts β Ω)).toReal - (volume Ω).toReal := rfl

private lemma eulerChar_comm (α β : ℝ) [Fact (0 < α)] [Fact (0 < β)] (Ω : Set ℝ) :
    eulerChar α β Ω = eulerChar β α Ω := by
  simp only [eulerChar_def, inducedRightVerts_def, inducedLeftVerts_def, add_comm]

/-- Any subset of `AddCircle γ` (`0 < γ`) has finite volume (`volume S ≠ ⊤`). -/
theorem circle_subset_measure_ne_top {γ : ℝ} [Fact (0 < γ)] (S : Set (AddCircle γ)) :
    volume S ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [AddCircle.measure_univ]; exact ENNReal.ofReal_ne_top)
    (measure_mono (subset_univ S))

/-- Leaf measure bound on `AddCircle α`: for measurable finite-measure `Ω ⊆ ℝ` with finite
`AddCircle α`-fibers (`0 < α`),
`2 * m(inducedLeftVerts α Ω) - m(Ω) ≤ m(inducedLeftLeaves α Ω)`. -/
theorem lemJ1_1_left {α : ℝ} [Fact (0 < α)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) (hfin : ∀ a : AddCircle α, {x ∈ Ω | (x : AddCircle α) = a}.Finite) :
    2 * (volume (inducedLeftVerts α Ω)).toReal - (volume Ω).toReal ≤
      (volume (inducedLeftLeaves α Ω)).toReal := by
  let A := inducedLeftVerts α Ω; let A_k := inducedLeftDegSet α Ω
  have hA_meas k : MeasurableSet (A_k (k + 1)) := measurableSet_inducedLeftDegSet Fact.out hΩ _
  have hA_union : A = ⋃ k : ℕ, A_k (k + 1) := by
    ext a; simp only [mem_iUnion, A, A_k, mem_inducedLeftDegSet_iff]
    refine ⟨fun ha ↦ ?_, fun ⟨_, h⟩ ↦ h.1⟩
    rcases mem_inducedLeftVerts_iff.mp ha with ⟨x, hxΩ, hxa⟩
    have hpos : 0 < inducedLeftDeg α Ω a := (Set.ncard_pos (hfin a)).mpr ⟨x, hxΩ, hxa⟩
    exact ⟨inducedLeftDeg α Ω a - 1, ha, by omega⟩
  have hA_disj : Pairwise fun i j ↦ Disjoint (A_k (i + 1)) (A_k (j + 1)) :=
    fun _ _ hij ↦ pairwise_disjoint_inducedLeftDegSet α Ω (by omega)
  have hmA : volume A = ∑' k : ℕ, volume (A_k (k + 1)) := by
    rw [hA_union, measure_iUnion hA_disj hA_meas]
  let E_k : ℕ → Set ℝ := fun k ↦ Ω ∩ ((↑) : ℝ → AddCircle α) ⁻¹' A_k (k + 1)
  have hE_union : Ω = ⋃ k : ℕ, E_k k := by
    ext x; simp only [mem_iUnion, E_k, mem_inter_iff, mem_preimage]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    have hpos : 0 < inducedLeftDeg α Ω (x : AddCircle α) :=
      (Set.ncard_pos (hfin (x : AddCircle α))).mpr ⟨x, hx, rfl⟩
    exact ⟨inducedLeftDeg α Ω (x : AddCircle α) - 1, hx, ⟨x, hx, rfl⟩, by omega⟩
  have hE_disj : Pairwise fun i j ↦ Disjoint (E_k i) (E_k j) := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ hxi hxj ↦ (hA_disj hij).le_bot ⟨hxi.2, hxj.2⟩
  have hmΩ : volume Ω = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * volume (A_k (k + 1)) := by
    rw [hE_union, measure_iUnion hE_disj fun k ↦
      measurableSet_edgePreimage_left Fact.out hΩ (hA_meas k)]
    exact tsum_congr fun k ↦ volume_inter_preimage_inducedLeftDegSet hΩ hfin (k + 1)
  have h2mA : 2 * volume A =
      volume (A_k 1) + (volume (A_k 1) + ∑' k : ℕ, 2 * volume (A_k (k + 2))) := by
    rw [hmA, ENNReal.tsum_mul_left, tsum_eq_zero_add' CompleteLattice.summable, mul_add]
    simp only [zero_add, add_assoc]; rw [two_mul (volume (A_k 1)), add_assoc]
  have hmΩ_split : volume Ω =
      volume (A_k 1) + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ≥0∞) * volume (A_k (k + 2)) := by
    rw [hmΩ, tsum_eq_zero_add' CompleteLattice.summable]
    simp only [zero_add, Nat.cast_one, one_mul, add_assoc, one_add_one_eq_two]
  have hENN : 2 * volume A ≤ volume (inducedLeftLeaves α Ω) + volume Ω := by
    change 2 * volume A ≤ volume (A_k 1) + volume Ω; rw [h2mA, hmΩ_split]
    exact add_le_add le_rfl (add_le_add le_rfl (tsum_le_tsum fun k ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 ≤ k + 2)) zero_le))
  have hL_fin := circle_subset_measure_ne_top (inducedLeftLeaves α Ω)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hL_fin, hΩ_fin⟩) hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hL_fin hΩ_fin] at hreal; norm_num at hreal; linarith

/-- Leaf measure bound on `AddCircle β`: for measurable finite-measure `Ω ⊆ ℝ` with finite
`AddCircle β`-fibers (`0 < β`),
`2 * m(inducedRightVerts β Ω) - m(Ω) ≤ m(inducedRightLeaves β Ω)`. -/
theorem lemJ1_1_right {β : ℝ} [Fact (0 < β)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) (hfin : ∀ b : AddCircle β, {x ∈ Ω | (x : AddCircle β) = b}.Finite) :
    2 * (volume (inducedRightVerts β Ω)).toReal - (volume Ω).toReal ≤
      (volume (inducedRightLeaves β Ω)).toReal := lemJ1_1_left hΩ hΩ_fin hfin

/-- Combined leaf measure bounds: for measurable finite-measure `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`
(`0 < α, β`), `2 m(A) - m(Ω) ≤ m(A_1)` and `2 m(B) - m(Ω) ≤ m(B_1)`. -/
theorem lemJ1_1 {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) :
    2 * (volume (inducedLeftVerts α Ω)).toReal - (volume Ω).toReal ≤
        (volume (inducedLeftLeaves α Ω)).toReal ∧
      2 * (volume (inducedRightVerts β Ω)).toReal - (volume Ω).toReal ≤
        (volume (inducedRightLeaves β Ω)).toReal :=
  ⟨lemJ1_1_left hΩ hΩ_fin hfin.1, lemJ1_1_right hΩ hΩ_fin hfin.2⟩

/-- Symmetric leaf estimate: for measurable finite-measure `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`
(`0 < α, β`), `2 * eulerChar α β Ω ≤ m(inducedLeftLeaves α Ω) + m(inducedRightLeaves β Ω)`. -/
theorem lemLeavsExist {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) : 2 * eulerChar α β Ω ≤
      (volume (inducedLeftLeaves α Ω)).toReal + (volume (inducedRightLeaves β Ω)).toReal := by
  have h1 := lemJ1_1_left hΩ hΩ_fin hfin.1; have h2 := lemJ1_1_right hΩ hΩ_fin hfin.2
  rw [eulerChar_def]; linarith

/-- Initial removed-leaves bound: for measurable finite-measure `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`
and `m(inducedRightVerts β Ω) < m(inducedLeftVerts α Ω)`,
`eulerChar α β Ω < m(removedLeavesLeft 0)`. -/
theorem leavesBound_zero {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω)
    (hBA : (volume (inducedRightVerts β Ω)).toReal < (volume (inducedLeftVerts α Ω)).toReal) :
    eulerChar α β Ω < (volume (removedLeavesLeft α β Ω 0)).toReal := by
  have h1 := lemJ1_1_left hΩ hΩ_fin hfin.1
  rw [removedLeavesLeft_even (⟨0, rfl⟩ : Even 0), iterRemoveLeaves_zero, eulerChar_def]; linarith

/-- Positive-stage removed-leaves bound: for measurable finite-measure `Ω ⊆ ℝ` with
`FiniteDegrees α β Ω`, `2 * eulerChar α β (Ω^(n + 1))` is at most the measure of leaves removed at
stage `n + 1`. -/
theorem leavesBound_succ {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) (n : ℕ) :
    2 * eulerChar α β (iterRemoveLeaves α β Ω (n + 1)) ≤
      (volume (removedLeavesLeft α β Ω (n + 1))).toReal +
        (volume (removedLeavesRight α β Ω (n + 1))).toReal := by
  have h := lemLeavsExist (measurableSet_iterRemoveLeaves Fact.out Fact.out hΩ (n + 1))
    (ne_top_of_le_ne_top hΩ_fin (measure_mono (iterRemoveLeaves_subset α β Ω (n + 1))))
    (hfin.iterRemoveLeaves (n + 1))
  by_cases hn : Even (n + 1)
  · simpa [removedLeavesLeft_even hn, removedLeavesRight_even hn,
      inducedRightLeaves_iterRemoveLeaves_even_pos hn (Nat.succ_pos n)] using h
  · have ho := Nat.not_even_iff_odd.mp hn
    simpa [removedLeavesLeft_odd ho, removedLeavesRight_odd ho,
      inducedLeftLeaves_iterRemoveLeaves_odd ho] using h

private lemma eulerChar_removeLeftLeaves {γ δ : ℝ} [Fact (0 < γ)] [Fact (0 < δ)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees γ δ Ω) :
    eulerChar γ δ (removeLeftLeaves γ Ω) =
      eulerChar γ δ Ω - (volume (inducedRightStars γ δ Ω)).toReal := by
  have hA1 := measurableSet_inducedLeftLeaves (Fact.out : 0 < γ) hΩ
  have hBs := measurableSet_inducedRightStars (Fact.out : 0 < γ) (Fact.out : 0 < δ) hΩ
  have hE1 : volume (Ω ∩ ((↑) : ℝ → AddCircle γ) ⁻¹' inducedLeftLeaves γ Ω) =
      volume (inducedLeftLeaves γ Ω) := by
    simpa [inducedLeftLeaves_def] using volume_inter_preimage_inducedLeftDegSet hΩ hfin.1 1
  have hmA : (volume (inducedLeftVerts γ (removeLeftLeaves γ Ω))).toReal =
      (volume (inducedLeftVerts γ Ω)).toReal - (volume (inducedLeftLeaves γ Ω)).toReal := by
    rw [inducedLeftVerts_removeLeftLeaves, measure_sdiff (inducedLeftLeaves_subset _ _)
      hA1.nullMeasurableSet (circle_subset_measure_ne_top _),
      ENNReal.toReal_sub_of_le (measure_mono (inducedLeftLeaves_subset _ _))
        (circle_subset_measure_ne_top _)]
  have hmB : (volume (inducedRightVerts δ (removeLeftLeaves γ Ω))).toReal =
      (volume (inducedRightVerts δ Ω)).toReal - (volume (inducedRightStars γ δ Ω)).toReal := by
    rw [inducedRightVerts_removeLeftLeaves, measure_sdiff (inducedRightStars_subset _ _ _)
      hBs.nullMeasurableSet (circle_subset_measure_ne_top _),
      ENNReal.toReal_sub_of_le (measure_mono (inducedRightStars_subset _ _ _))
        (circle_subset_measure_ne_top _)]
  have hmE : (volume (removeLeftLeaves γ Ω)).toReal =
      (volume Ω).toReal - (volume (inducedLeftLeaves γ Ω)).toReal := by
    rw [removeLeftLeaves_def, ← sdiff_self_inter, measure_sdiff inter_subset_left
      (measurableSet_edgePreimage_left Fact.out hΩ hA1).nullMeasurableSet
      (ne_top_of_le_ne_top hΩ_fin (measure_mono inter_subset_left)),
      ENNReal.toReal_sub_of_le (measure_mono inter_subset_left) hΩ_fin, hE1]
  rw [eulerChar_def, hmA, hmB, hmE, eulerChar_def]; ring

/-- At an even stage `n` for measurable finite-measure `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`,
`eulerChar α β (Ω^(n + 1)) = eulerChar α β (Ω^(n)) - m(inducedRightStars α β (Ω^(n)))`. -/
theorem eulerChar_succ_even {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω)
    {n : ℕ} (hn : Even n) :
    eulerChar α β (iterRemoveLeaves α β Ω (n + 1)) =
      eulerChar α β (iterRemoveLeaves α β Ω n) -
        (volume (inducedRightStars α β (iterRemoveLeaves α β Ω n))).toReal := by
  rw [iterRemoveLeaves_succ_even hn]
  exact eulerChar_removeLeftLeaves (measurableSet_iterRemoveLeaves Fact.out Fact.out hΩ n)
    (ne_top_of_le_ne_top hΩ_fin (measure_mono (iterRemoveLeaves_subset α β Ω n)))
    (hfin.iterRemoveLeaves n)

/-- At an odd stage `n` for measurable finite-measure `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`,
`eulerChar α β (Ω^(n + 1)) = eulerChar α β (Ω^(n)) - m(inducedLeftStars α β (Ω^(n)))`. -/
theorem eulerChar_succ_odd {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω)
    {n : ℕ} (hn : Odd n) :
    eulerChar α β (iterRemoveLeaves α β Ω (n + 1)) =
      eulerChar α β (iterRemoveLeaves α β Ω n) -
        (volume (inducedLeftStars α β (iterRemoveLeaves α β Ω n))).toReal := by
  rw [iterRemoveLeaves_succ_odd hn, eulerChar_comm α β, eulerChar_comm α β]
  exact eulerChar_removeLeftLeaves (measurableSet_iterRemoveLeaves Fact.out Fact.out hΩ n)
    (ne_top_of_le_ne_top hΩ_fin (measure_mono (iterRemoveLeaves_subset α β Ω n)))
    (hfin.iterRemoveLeaves n).symm

/-- For measurable finite-measure `Ω ⊆ ℝ` with `FiniteDegrees α β Ω`, the one-step Euler
characteristic drop `χ(Ω^(n)) - χ(Ω^(n + 1))` equals `m(jumpVertsLeft n) + m(jumpVertsRight n)`. -/
theorem eulerChar_sub_succ_eq {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) (n : ℕ) :
    eulerChar α β (iterRemoveLeaves α β Ω n) - eulerChar α β (iterRemoveLeaves α β Ω (n + 1)) =
      (volume (jumpVertsLeft α β Ω n)).toReal + (volume (jumpVertsRight α β Ω n)).toReal := by
  by_cases hn : Even n
  · simp [eulerChar_succ_even hΩ hΩ_fin hfin hn, jumpVertsLeft_even hn, jumpVertsRight_even hn]
  · have ho := Nat.not_even_iff_odd.mp hn
    simp [eulerChar_succ_odd hΩ hΩ_fin hfin ho, jumpVertsLeft_odd ho, jumpVertsRight_odd ho]

/-- Monotonicity of Euler characteristics: for measurable finite-measure `Ω ⊆ ℝ` with
`FiniteDegrees α β Ω` (`0 < α, β`), `eulerChar α β (Ω^(n + 1)) ≤ eulerChar α β (Ω^(n))`. -/
theorem lemMonoton {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] {Ω : Set ℝ} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) (hfin : FiniteDegrees α β Ω) (n : ℕ) :
    eulerChar α β (iterRemoveLeaves α β Ω (n + 1)) ≤ eulerChar α β (iterRemoveLeaves α β Ω n) := by
  have hgap := eulerChar_sub_succ_eq hΩ hΩ_fin hfin n
  linarith [ENNReal.toReal_nonneg (a := volume (jumpVertsLeft α β Ω n)),
    ENNReal.toReal_nonneg (a := volume (jumpVertsRight α β Ω n))]

end EulerCharacteristic

section JumpTree

private lemma reachable_iff_of_deleteLeafSet {V : Type*} {G H : SimpleGraph V} {L : Set V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∉ L ∧ v ∉ L)
    (hL_deg : ∀ l ∈ L, (G.neighborSet l).Subsingleton)
    {v w : V} (hv : v ∉ L) (hw : w ∉ L) : G.Reachable v w ↔ H.Reachable v w := by
  classical
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ⟨p.mapLe fun a b hab ↦ ((hH a b).mp hab).1⟩⟩
  obtain ⟨q, hq⟩ := p.toPath; refine ⟨q.transfer H fun e he ↦ ?_⟩
  induction e with | h a b =>
  have hnot : ∀ z ∈ q.support, z ∉ L := fun z hz hzL ↦ by
    by_cases hzv : z = v; · exact hv (hzv ▸ hzL)
    · by_cases hzw : z = w; · exact hw (hzw ▸ hzL)
      · exact hq.isTrail.notMem_support_of_subsingleton_neighborSet hzv hzw (hL_deg z hzL) hz
  exact (hH a b).mpr ⟨q.adj_of_mem_edges he,
    hnot a (q.fst_mem_support_of_mem_edges he), hnot b (q.snd_mem_support_of_mem_edges he)⟩

private lemma connectedComponentMk_supp_subset_of_deleteLeafSet {V : Type*}
    {G H : SimpleGraph V} {L : Set V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∉ L ∧ v ∉ L)
    (hL_indep : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hL_deg : ∀ l ∈ L, (G.neighborSet l).Subsingleton) {v : V} (hv : v ∉ L) :
    (G.connectedComponentMk v).supp ⊆ (H.connectedComponentMk v).supp ∪
      ⋃ u ∈ (H.connectedComponentMk v).supp, G.neighborSet u := by
  classical
  intro w hw; by_cases hwL : w ∈ L
  · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
    have hadj := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne fun heq ↦ hv (heq ▸ hwL))
    exact Or.inr (mem_iUnion₂.mpr ⟨p.penultimate, ((H.connectedComponentMk v).mem_supp_iff _).mpr
      (SimpleGraph.ConnectedComponent.sound ((reachable_iff_of_deleteLeafSet hH hL_deg hv
        (fun huL ↦ hL_indep _ huL _ hwL hadj)).mp ⟨p.dropLast⟩).symm), hadj⟩)
  · exact Or.inl (((H.connectedComponentMk v).mem_supp_iff _).mpr
      (SimpleGraph.ConnectedComponent.sound ((reachable_iff_of_deleteLeafSet hH hL_deg hv hwL).mp
        (SimpleGraph.ConnectedComponent.exact hw.symm)).symm))

private lemma isTree_connectedComponent_of_deleteLeafSet {V : Type*}
    {G H : SimpleGraph V} {L : Set V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∉ L ∧ v ∉ L)
    (hL_deg : ∀ l ∈ L, (G.neighborSet l).Subsingleton)
    {v : V} (hv : v ∉ L) (hT : (H.connectedComponentMk v).toSimpleGraph.IsTree) :
    (G.connectedComponentMk v).toSimpleGraph.IsTree := by
  classical
  refine ⟨(G.connectedComponentMk v).connected_toSimpleGraph, fun x c hc ↦ ?_⟩
  let cG : G.Walk x.1 x.1 := c.map (G.connectedComponentMk v).toSimpleGraph_hom
  have hcG : cG.IsCycle := hc.map Subtype.coe_injective
  have hnotL : ∀ z ∈ cG.support, z ∉ L := fun z hz hzL ↦ by
    let cz := cG.rotate z hz; have hcz := hcG.rotate hz
    exact hcz.snd_ne_penultimate
      (hL_deg z hzL (cz.adj_snd hcz.not_nil) (cz.adj_penultimate hcz.not_nil).symm)
  have hx_H : x.1 ∈ (H.connectedComponentMk v).supp :=
    ((H.connectedComponentMk v).mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound
      ((reachable_iff_of_deleteLeafSet hH hL_deg hv (hnotL x.1 cG.start_mem_support)).mp
        (SimpleGraph.ConnectedComponent.exact x.2.symm)).symm)
  have hedgeH : ∀ e ∈ cG.edges, e ∈ H.edgeSet := fun e he ↦ by
    induction e with | h a b => exact (hH a b).mpr ⟨cG.adj_of_mem_edges he,
      hnotL a (cG.fst_mem_support_of_mem_edges he), hnotL b (cG.snd_mem_support_of_mem_edges he)⟩
  let cH : H.Walk x.1 x.1 := cG.transfer H hedgeH
  have hcH : cH.IsCycle := hcG.transfer hedgeH
  have hsuppH : ∀ z ∈ cH.support, z ∈ (H.connectedComponentMk v).supp := fun z hz ↦
    ((H.connectedComponentMk v).mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.ConnectedComponent.exact hx_H.symm).trans ⟨cH.takeUntil z hz⟩).symm)
  let cInd := cH.induce (H.connectedComponentMk v).supp hsuppH
  exact hT.isAcyclic _ (SimpleGraph.Walk.IsCycle.of_map
    (f := (SimpleGraph.Embedding.induce (H.connectedComponentMk v).supp).toHom)
    (by rw [SimpleGraph.Walk.map_induce]; exact hcH) : cInd.IsCycle)

private lemma lemJump_base_left {γ δ : ℝ} (hirr : Irrational (γ / δ)) {Ωn : Set ℝ}
    (hfin : FiniteDegrees γ δ Ωn) :
    (∀ a₀ ∈ inducedLeftStars γ δ Ωn,
      ((inducedGraph γ δ Ωn).connectedComponentMk (.inl a₀)).supp ⊆
        insert (.inl a₀) ((inducedGraph γ δ Ωn).neighborSet (.inl a₀))) ∧
    ∀ a₀ ∈ inducedLeftStars γ δ Ωn,
      ((inducedGraph γ δ Ωn).connectedComponentMk (.inl a₀)).supp.Finite ∧
      ((inducedGraph γ δ Ωn).connectedComponentMk (.inl a₀)).toSimpleGraph.IsTree := by
  classical
  let G := inducedGraph γ δ Ωn
  have hnbr : ∀ {a₀} (ha₀ : a₀ ∈ inducedLeftStars γ δ Ωn) {b : AddCircle δ},
      G.Adj (.inl a₀) (.inr b) → G.neighborSet (.inr b) = {.inl a₀} := fun {a₀} ha₀ {b} hadj ↦ by
    rcases (inducedGraph_adj_inl_inr γ δ Ωn a₀ b).mp hadj with ⟨x, hxΩ, hxa, hxb⟩
    obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp
      ((ncard_neighborSet_inr_eq_one_iff hirr Ωn b).mpr (hxb ▸ ha₀.2 x hxΩ hxa))
    have h0 : (.inl a₀ : AddCircle γ ⊕ AddCircle δ) = u₀ :=
      Set.mem_singleton_iff.mp (hu₀ ▸ (hadj.symm : _ ∈ G.neighborSet (.inr b)))
    exact hu₀.trans (by rw [h0])
  have hsub : ∀ a₀ ∈ inducedLeftStars γ δ Ωn,
      (G.connectedComponentMk (.inl a₀)).supp ⊆ insert (.inl a₀) (G.neighborSet (.inl a₀)) := by
    intro a₀ ha₀ v hv; obtain ⟨q, hq⟩ := (SimpleGraph.ConnectedComponent.exact hv.symm).some.toPath
    cases q with
    | nil => exact Or.inl rfl
    | @cons _ u _ hadj r => cases r with
      | nil => exact Or.inr hadj
      | @cons _ w _ hadj2 r' =>
        exfalso; rcases u with a | b
        · exact (inducedGraph_adj_inl_inl γ δ Ωn a₀ a).mp hadj
        · have hw : w = .inl a₀ := Set.mem_singleton_iff.mp
            ((hnbr ha₀ hadj) ▸ (hadj2 : w ∈ G.neighborSet (.inr b)))
          have hdup := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hdup
          exact hdup.1 (Or.inr (hw ▸ r'.start_mem_support))
  refine ⟨hsub, fun a₀ ha₀ ↦ ⟨((finite_inducedGraph_neighborSet hfin (.inl a₀)).insert
    (.inl a₀)).subset (hsub a₀ ha₀), ⟨(G.connectedComponentMk (.inl a₀)).connected_toSimpleGraph,
    fun x c hc ↦ ?_⟩⟩⟩
  let cG : G.Walk x.1 x.1 := c.map (G.connectedComponentMk (.inl a₀)).toSimpleGraph_hom
  have hcG : cG.IsCycle := hc.map Subtype.coe_injective
  have hall : ∀ z ∈ cG.support.tail, z = .inl a₀ := fun z hz ↦ by
    have hz_supp := List.mem_of_mem_tail hz
    obtain ⟨y, _, hyz⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ _ ▸ hz_supp)
    have hz_comp : z ∈ (G.connectedComponentMk (.inl a₀)).supp := by have hy2 := y.2; rwa [← hyz]
    rcases hsub a₀ ha₀ hz_comp with rfl | hzN; · rfl
    · cases z with
      | inl a => exact False.elim ((inducedGraph_adj_inl_inl γ δ Ωn a₀ a).mp hzN)
      | inr b =>
        let cz := cG.rotate (.inr b) hz_supp; have hcz := hcG.rotate hz_supp
        exact False.elim (hcz.snd_ne_penultimate ((hnbr ha₀ hzN ▸ Set.subsingleton_singleton)
          (cz.adj_snd hcz.not_nil) (cz.adj_penultimate hcz.not_nil).symm))
  have htail_nodup := hcG.support_nodup
  have hlen : 3 ≤ cG.support.tail.length := by
    rw [List.length_tail, cG.length_support]; have := hcG.three_le_length; omega
  match hs : cG.support.tail with
  | [] | [_] => simp [hs] at hlen
  | a :: b :: _ =>
    have ha := hall a (hs ▸ by simp); have hb := hall b (hs ▸ by simp)
    rw [hs, List.nodup_cons] at htail_nodup; exact htail_nodup.1 (by simp [ha, hb])

private lemma lemJump_base {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) (n : ℕ) :
    (∀ v ∈ jumpSet α β Ω n,
      ((inducedGraph α β (iterRemoveLeaves α β Ω n)).connectedComponentMk v).supp.Finite ∧
      ((inducedGraph α β (iterRemoveLeaves α β Ω n)).connectedComponentMk v).toSimpleGraph.IsTree) ∧
    ∀ v ∈ jumpSet α β Ω n, ∀ w ∈ jumpSet α β Ω n, v ≠ w →
      (inducedGraph α β (iterRemoveLeaves α β Ω n)).connectedComponentMk v ≠
        (inducedGraph α β (iterRemoveLeaves α β Ω n)).connectedComponentMk w := by
  let Ωn := iterRemoveLeaves α β Ω n; let G := inducedGraph α β Ωn
  have hfin_n := hfin.iterRemoveLeaves n
  by_cases hn : Even n
  · obtain ⟨hsub, hiso⟩ := lemJump_base_left (by simpa [inv_div] using hirr.inv) hfin_n.symm
    let e : inducedGraph β α Ωn ≃g G :=
      { toEquiv := Equiv.sumComm (AddCircle β) (AddCircle α)
        map_rel_iff' := by rintro (b | a) (b' | a') <;> simp [G, and_comm] }
    let eComp (b₀ : AddCircle β) : ((inducedGraph β α Ωn).connectedComponentMk (.inl b₀)).supp ≃
        (G.connectedComponentMk (.inr b₀)).supp :=
      { toFun x := ⟨e x.1, SimpleGraph.ConnectedComponent.sound
          ⟨(SimpleGraph.ConnectedComponent.exact x.2.symm).some.map e.toHom⟩ |>.symm⟩
        invFun y := ⟨e.symm y.1, SimpleGraph.ConnectedComponent.sound
          ⟨(SimpleGraph.ConnectedComponent.exact y.2.symm).some.map e.symm.toHom⟩ |>.symm⟩
        left_inv x := Subtype.ext (e.symm_apply_apply x.1)
        right_inv y := Subtype.ext (e.apply_symm_apply y.1) }
    refine ⟨fun v hv ↦ ?_, fun v hv w hw hne hcomp ↦ ?_⟩
    · rw [jumpSet_even hn] at hv; rcases hv with ⟨b, hb, rfl⟩; have hres := hiso b hb
      have : Finite ((inducedGraph β α Ωn).connectedComponentMk (.inl b)).supp := hres.1.to_subtype
      let isoT : ((inducedGraph β α Ωn).connectedComponentMk (.inl b)).toSimpleGraph ≃g
          (G.connectedComponentMk (.inr b)).toSimpleGraph :=
        { toEquiv := eComp b, map_rel_iff' := fun {x y} ↦ e.map_rel_iff }
      exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ (eComp b)), isoT.isTree_iff.mp hres.2⟩
    · rw [jumpSet_even hn] at hv hw; rcases hv with ⟨b₁, hb₁, rfl⟩; rcases hw with ⟨b₂, hb₂, rfl⟩
      have hmem : Sum.inr b₂ ∈ (G.connectedComponentMk (.inr b₁)).supp := hcomp.symm
      have hmem' : Sum.inl b₂ ∈ ((inducedGraph β α Ωn).connectedComponentMk (.inl b₁)).supp :=
        SimpleGraph.ConnectedComponent.sound
          ⟨(SimpleGraph.ConnectedComponent.exact hmem.symm).some.map e.symm.toHom⟩ |>.symm
      rcases hsub b₁ hb₁ hmem' with heq | hadj
      · exact hne (congrArg Sum.inr (Sum.inl.inj heq).symm)
      · exact (inducedGraph_adj_inl_inl β α Ωn b₁ b₂).mp hadj
  · have hodd := Nat.not_even_iff_odd.mp hn; obtain ⟨hsub, hiso⟩ := lemJump_base_left hirr hfin_n
    refine ⟨fun v hv ↦ ?_, fun v hv w hw hne hcomp ↦ ?_⟩
    · rw [jumpSet_odd hodd] at hv; rcases hv with ⟨a, ha, rfl⟩; exact hiso a ha
    · rw [jumpSet_odd hodd] at hv hw; rcases hv with ⟨a₁, ha₁, rfl⟩; rcases hw with ⟨a₂, ha₂, rfl⟩
      have hmem : Sum.inl a₂ ∈ (G.connectedComponentMk (.inl a₁)).supp := hcomp.symm
      rcases hsub a₁ ha₁ hmem with heq | hadj
      · exact hne (congrArg Sum.inl (Sum.inl.inj heq).symm)
      · exact (inducedGraph_adj_inl_inl α β Ωn a₁ a₂).mp hadj

private lemma mem_jumpSet_notMem_removedLeaves {α β : ℝ} {Ω : Set ℝ} {n k : ℕ} (hk : k < n)
    {v : AddCircle α ⊕ AddCircle β} (hv : v ∈ jumpSet α β Ω n) : v ∉ removedLeaves α β Ω k := by
  by_cases hn : Even n <;> by_cases hke : Even k
  · rw [jumpSet_even hn] at hv; rcases hv with ⟨_, -, rfl⟩; simp [removedLeaves_even hke]
  · rw [jumpSet_even hn] at hv; have hko := Nat.not_even_iff_odd.mp hke
    rw [removedLeaves_odd hko]; rintro ⟨b, hbL, hb⟩; rcases hv with ⟨b', hb', hb''⟩
    obtain rfl : b = b' := Sum.inr.inj (hb.trans hb''.symm)
    have hsub := inducedRightVerts_mono (iterRemoveLeaves_antitone α β Ω (hk : k + 1 ≤ n))
      (inducedRightStars_subset _ _ _ hb')
    rw [iterRemoveLeaves_succ_odd hko, inducedRightVerts_removeRightLeaves] at hsub
    exact hsub.2 hbL
  · have hno := Nat.not_even_iff_odd.mp hn; rw [jumpSet_odd hno] at hv
    rw [removedLeaves_even hke]; rintro ⟨a, haL, ha⟩; rcases hv with ⟨a', ha', ha''⟩
    obtain rfl : a = a' := Sum.inl.inj (ha.trans ha''.symm)
    have hsub := inducedLeftVerts_mono (iterRemoveLeaves_antitone α β Ω (hk : k + 1 ≤ n))
      (inducedLeftStars_subset _ _ _ ha')
    rw [iterRemoveLeaves_succ_even hke, inducedLeftVerts_removeLeftLeaves] at hsub
    exact hsub.2 haL
  · rw [jumpSet_odd (Nat.not_even_iff_odd.mp hn)] at hv; rcases hv with ⟨_, -, rfl⟩
    simp [removedLeaves_odd (Nat.not_even_iff_odd.mp hke)]

/-- Finite subtree lemma: every vertex in `jumpSet α β Ω n` belongs to a finite tree connected
component of `inducedGraph α β Ω`, and distinct vertices in `jumpSet α β Ω n` lie in distinct
connected components. -/
theorem lemJump {α β : ℝ} (hirr : Irrational (α / β)) {Ω : Set ℝ}
    (hfin : FiniteDegrees α β Ω) (n : ℕ) :
    (∀ v ∈ jumpSet α β Ω n,
      ((inducedGraph α β Ω).connectedComponentMk v).supp.Finite ∧
      ((inducedGraph α β Ω).connectedComponentMk v).toSimpleGraph.IsTree) ∧
    ∀ v ∈ jumpSet α β Ω n, ∀ w ∈ jumpSet α β Ω n, v ≠ w →
      (inducedGraph α β Ω).connectedComponentMk v ≠
        (inducedGraph α β Ω).connectedComponentMk w := by
  have hind : ∀ d k : ℕ, k + d = n →
      (∀ v ∈ jumpSet α β Ω n,
        ((inducedGraph α β (iterRemoveLeaves α β Ω k)).connectedComponentMk v).supp.Finite ∧
        ((inducedGraph α β
          (iterRemoveLeaves α β Ω k)).connectedComponentMk v).toSimpleGraph.IsTree) ∧
      ∀ v ∈ jumpSet α β Ω n, ∀ w ∈ jumpSet α β Ω n, v ≠ w →
        (inducedGraph α β (iterRemoveLeaves α β Ω k)).connectedComponentMk v ≠
          (inducedGraph α β (iterRemoveLeaves α β Ω k)).connectedComponentMk w := by
    intro d; induction d with
    | zero => intro k hk; obtain rfl : n = k := (by omega); exact lemJump_base hirr hfin n
    | succ d ih =>
      intro k hk; have hnext := ih (k + 1) (by omega); have hk_lt : k < n := by omega
      let G := inducedGraph α β (iterRemoveLeaves α β Ω k); let L := removedLeaves α β Ω k
      have hH := inducedGraph_iterRemoveLeaves_succ_adj_iff α β Ω k
      have hL_indep : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v := fun u hu v hv ↦ by
        by_cases hke : Even k
        · simp only [L, removedLeaves_even hke] at hu hv
          rcases hu with ⟨_, -, rfl⟩; rcases hv with ⟨_, -, rfl⟩; simp [G]
        · simp only [L, removedLeaves_odd (Nat.not_even_iff_odd.mp hke)] at hu hv
          rcases hu with ⟨_, -, rfl⟩; rcases hv with ⟨_, -, rfl⟩; simp [G]
      have hL_deg : ∀ l ∈ L, (G.neighborSet l).Subsingleton := fun l hl ↦ by
        by_cases hke : Even k
        · simp only [L, removedLeaves_even hke] at hl; rcases hl with ⟨a, ha, rfl⟩
          exact (Set.ncard_eq_one.mp ((ncard_neighborSet_inl_eq_one_iff hirr _ a).mpr ha)).elim
            fun _ hu ↦ hu ▸ Set.subsingleton_singleton
        · simp only [L, removedLeaves_odd (Nat.not_even_iff_odd.mp hke)] at hl
          rcases hl with ⟨b, hb, rfl⟩
          exact (Set.ncard_eq_one.mp ((ncard_neighborSet_inr_eq_one_iff hirr _ b).mpr hb)).elim
            fun _ hu ↦ hu ▸ Set.subsingleton_singleton
      refine ⟨fun v hv ↦ ?_, fun v hv w hw hne hcomp ↦ ?_⟩
      · have hvL := mem_jumpSet_notMem_removedLeaves hk_lt hv; have hcn := hnext.1 v hv
        exact ⟨(hcn.1.union (hcn.1.biUnion fun u _ ↦
          finite_inducedGraph_neighborSet (hfin.iterRemoveLeaves k) u)).subset
          (connectedComponentMk_supp_subset_of_deleteLeafSet hH hL_indep hL_deg hvL),
          isTree_connectedComponent_of_deleteLeafSet hH hL_deg hvL hcn.2⟩
      · exact hnext.2 v hv w hw hne (SimpleGraph.ConnectedComponent.sound
          ((reachable_iff_of_deleteLeafSet hH hL_deg (mem_jumpSet_notMem_removedLeaves hk_lt hv)
            (mem_jumpSet_notMem_removedLeaves hk_lt hw)).mp
            (SimpleGraph.ConnectedComponent.exact hcomp)))
  exact hind n 0 (zero_add n)

end JumpTree

section MainTheorem

private lemma sum_fiber_eq_ncard_mul {γ : Type*} {E : Set ℝ} (hE : E.Finite)
    {S : Set γ} (hS : S.Finite) (π : ℝ → γ) (w : ℝ → ℂ) (v : ℂ) (hmaps : ∀ x ∈ E, π x ∈ S)
    (hfiber : ∀ c ∈ S, ∃ F : Set ℝ, F.Finite ∧ F = E ∩ π ⁻¹' {c} ∧ (∑' y : F, w y.1) = v) :
    ∑ x ∈ hE.toFinset, w x = (S.ncard : ℂ) * v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun x hx ↦
    hS.mem_toFinset.mpr (hmaps x (hE.mem_toFinset.mp hx))]
  have hterm : ∀ c ∈ hS.toFinset, (∑ x ∈ hE.toFinset with π x = c, w x) = v := by
    intro c hc; obtain ⟨F, hF_fin, hF_eq, hF_sum⟩ := hfiber c (hS.mem_toFinset.mp hc)
    rw [show hE.toFinset.filter (fun x ↦ π x = c) = hF_fin.toFinset from by ext x; simp [hF_eq],
      ← hF_sum, tsum_subtype F w, tsum_eq_sum (s := hF_fin.toFinset)]
    · exact Finset.sum_congr rfl fun x hx ↦ by simp [hF_fin.mem_toFinset.mp hx]
    · intro x hx; rw [Set.Finite.mem_toFinset] at hx; simp [hx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_coe_finset hS.toFinset, hS.coe_toFinset]

/-- Total weight equality: on a finite connected component `c` meeting
`inducedLeftVerts α Ω ∪ inducedRightVerts β Ω`, left and right vertex counts `m, n` are
positive and satisfy `m * p = n * q`. -/
theorem DoubleCount {α β : ℝ} (hirr : Irrational (α / β))
    {Ω : Set ℝ} (hfin : FiniteDegrees α β Ω) {w : ℝ → ℂ} {p q : ℂ}
    (hwA : ∀ a ∈ inducedLeftVerts α Ω, (∑' y : {y ∈ Ω | (y : AddCircle α) = a}, w y.1) = p)
    (hwB : ∀ b ∈ inducedRightVerts β Ω, (∑' y : {y ∈ Ω | (y : AddCircle β) = b}, w y.1) = q)
    {c : (inducedGraph α β Ω).ConnectedComponent} (hc_fin : c.supp.Finite)
    (hc_vert : ∃ v ∈ c.supp,
      v ∈ Sum.inl '' inducedLeftVerts α Ω ∪ Sum.inr '' inducedRightVerts β Ω) :
    {a : AddCircle α | Sum.inl a ∈ c.supp}.Finite ∧ {b : AddCircle β | Sum.inr b ∈ c.supp}.Finite ∧
      {a : AddCircle α | Sum.inl a ∈ c.supp}.Nonempty ∧
      {b : AddCircle β | Sum.inr b ∈ c.supp}.Nonempty ∧
      ({a : AddCircle α | Sum.inl a ∈ c.supp}.ncard : ℂ) * p =
        ({b : AddCircle β | Sum.inr b ∈ c.supp}.ncard : ℂ) * q := by
  let S_A : Set (AddCircle α) := {a : AddCircle α | Sum.inl a ∈ c.supp}
  let S_B : Set (AddCircle β) := {b : AddCircle β | Sum.inr b ∈ c.supp}
  have hSA_fin := hc_fin.preimage Sum.inl_injective.injOn
  have hSB_fin := hc_fin.preimage Sum.inr_injective.injOn
  obtain ⟨v₀, hv₀_supp, hv₀_vert⟩ := hc_vert
  have hmem_verts : ∀ v ∈ c.supp,
      v ∈ Sum.inl '' inducedLeftVerts α Ω ∪ Sum.inr '' inducedRightVerts β Ω := by
    intro v hv; by_cases heq : v = v₀; · exact heq ▸ hv₀_vert
    · obtain ⟨pw⟩ := c.reachable_of_mem_supp hv₀_supp hv
      have hadj := pw.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (Ne.symm heq))
      rcases v with a | b <;> rcases hpen : pw.penultimate with a' | b' <;> rw [hpen] at hadj
      · exact False.elim ((inducedGraph_adj_inl_inl α β Ω a' a).mp hadj)
      · rcases (inducedGraph_adj_inr_inl α β Ω b' a).mp hadj with ⟨x, hx, hxa, -⟩
        exact Or.inl ⟨a, ⟨x, hx, hxa⟩, rfl⟩
      · rcases (inducedGraph_adj_inl_inr α β Ω a' b).mp hadj with ⟨x, hx, -, hxb⟩
        exact Or.inr ⟨b, ⟨x, hx, hxb⟩, rfl⟩
      · exact False.elim ((inducedGraph_adj_inr_inr α β Ω b' b).mp hadj)
  have hSA_sub : S_A ⊆ inducedLeftVerts α Ω := fun a ha ↦ (hmem_verts (.inl a) ha).elim
    (fun ⟨_, h, he⟩ ↦ (Sum.inl.inj he) ▸ h) (fun ⟨_, _, hn⟩ ↦ False.elim (Sum.inr_ne_inl hn))
  have hSB_sub : S_B ⊆ inducedRightVerts β Ω := fun b hb ↦ (hmem_verts (.inr b) hb).elim
    (fun ⟨_, _, hn⟩ ↦ False.elim (Sum.inl_ne_inr hn)) (fun ⟨_, h, he⟩ ↦ (Sum.inr.inj he) ▸ h)
  have hSA_ne : S_A.Nonempty := by
    rcases hv₀_vert with ⟨a, -, rfl⟩ | ⟨b, hb, rfl⟩; · exact ⟨a, hv₀_supp⟩
    · rcases hb with ⟨x, hx, hxb⟩; exact ⟨(x : AddCircle α), c.mem_supp_of_adj_mem_supp hv₀_supp
        ((inducedGraph_adj_inr_inl α β Ω b (x : AddCircle α)).mpr ⟨x, hx, rfl, hxb⟩)⟩
  have hSB_ne : S_B.Nonempty := by
    rcases hv₀_vert with ⟨a, ha, rfl⟩ | ⟨b, -, rfl⟩
    · rcases ha with ⟨x, hx, hxa⟩; exact ⟨(x : AddCircle β), c.mem_supp_of_adj_mem_supp hv₀_supp
        ((inducedGraph_adj_inl_inr α β Ω a (x : AddCircle β)).mpr ⟨x, hx, hxa, rfl⟩)⟩
    · exact ⟨b, hv₀_supp⟩
  let E_c : Set ℝ := {x ∈ Ω | Sum.inl (x : AddCircle α) ∈ c.supp}
  have hEc_eq : ∀ x ∈ Ω,
      (Sum.inl (x : AddCircle α) ∈ c.supp ↔ Sum.inr (x : AddCircle β) ∈ c.supp) :=
    fun x hx ↦ c.mem_supp_congr_adj
      ((inducedGraph_adj_inl_inr α β Ω (x : AddCircle α) (x : AddCircle β)).mpr ⟨x, hx, rfl, rfl⟩)
  have hEc_fin : E_c.Finite := ((hSA_fin.prod hSB_fin).subset fun _ hp ↦ by
    rcases hp with ⟨x, ⟨hxΩ, hxA⟩, rfl⟩; exact ⟨hxA, (hEc_eq x hxΩ).mp hxA⟩).of_finite_image
    (fun _ _ _ _ h ↦ edgePair_injective hirr h)
  have hleft : ∑ x ∈ hEc_fin.toFinset, w x = (S_A.ncard : ℂ) * p :=
    sum_fiber_eq_ncard_mul hEc_fin hSA_fin (fun x : ℝ ↦ (x : AddCircle α)) w p
      (fun _ hx ↦ hx.2) fun a ha ↦ ⟨{y ∈ Ω | (y : AddCircle α) = a}, hfin.1 a,
        by ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ ha⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩,
        hwA a (hSA_sub ha)⟩
  have hright : ∑ x ∈ hEc_fin.toFinset, w x = (S_B.ncard : ℂ) * q :=
    sum_fiber_eq_ncard_mul hEc_fin hSB_fin (fun x : ℝ ↦ (x : AddCircle β)) w q
      (fun x hx ↦ (hEc_eq x hx.1).mp hx.2) fun b hb ↦ ⟨{y ∈ Ω | (y : AddCircle β) = b},
        hfin.2 b, by ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (hEc_eq x h1).mpr (h2 ▸ hb)⟩, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩, hwB b (hSB_sub hb)⟩
  exact ⟨hSA_fin, hSB_fin, hSA_ne, hSB_ne, hleft.symm.trans hright⟩

private lemma thmA2_3_of_lt {f₀ : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβα : β < α)
    (hirr : Irrational (α / β)) {p q : ℂ} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hpq : ¬ IsNatProportional p q) (hf₀ : Measurable f₀)
    (htile₀ : SimultaneousTile f₀ α β p q) :
    ENNReal.ofReal (α + β) ≤ volume (Function.support f₀) := by
  by_contra hlt; push Not at hlt
  have hsupp₀_fin : volume (Function.support f₀) ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨f, hf_meas, -, hsupp_sub, hfin, htile, -, hwA, hwB⟩ :=
    lemFinDegTile hα hβ hf₀ hsupp₀_fin htile₀
  let Ω := Function.support f
  have hΩ_meas : MeasurableSet Ω := hf_meas (measurableSet_singleton 0).compl
  have hΩ_lt : volume Ω < ENNReal.ofReal (α + β) := (measure_mono hsupp_sub).trans_lt hlt
  have hΩ_fin : volume Ω ≠ ⊤ := (hΩ_lt.trans ENNReal.ofReal_lt_top).ne
  have : Fact (0 < α) := ⟨hα⟩; have : Fact (0 < β) := ⟨hβ⟩
  have hmA : (volume (inducedLeftVerts α Ω)).toReal = α := by
    rw [inducedLeftVerts_def, htile.left.volume_coe_image_support_eq hf_meas hp0,
      ENNReal.toReal_ofReal hα.le]
  have hmB : (volume (inducedRightVerts β Ω)).toReal = β := by
    rw [inducedRightVerts_def, htile.right.volume_coe_image_support_eq hf_meas hq0,
      ENNReal.toReal_ofReal hβ.le]
  have hmΩ_lt : (volume Ω).toReal < α + β := by
    have htr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hΩ_lt
    rwa [ENNReal.toReal_ofReal (by linarith)] at htr
  let χ₀ := eulerChar α β Ω
  have hχ₀_pos : 0 < χ₀ := by simp only [χ₀, eulerChar_def, hmA, hmB]; linarith
  let r : ℕ := Nat.ceil ((α + β) / χ₀)
  have hr_gt : α + β < ((r : ℝ) + 1) * χ₀ := by
    have hmul : α + β ≤ (r : ℝ) * χ₀ := (div_le_iff₀ hχ₀_pos).mp (Nat.le_ceil _); linarith
  have hex_jump : ∃ n : ℕ, 0 < (volume (jumpVertsLeft α β Ω n)).toReal +
      (volume (jumpVertsRight α β Ω n)).toReal := by
    by_contra hno; push Not at hno
    have hgap0 : ∀ n, (volume (jumpVertsLeft α β Ω n)).toReal +
        (volume (jumpVertsRight α β Ω n)).toReal = 0 :=
      fun n ↦ le_antisymm (hno n) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hconst : ∀ n : ℕ, eulerChar α β (iterRemoveLeaves α β Ω n) = χ₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => have hg := eulerChar_sub_succ_eq hΩ_meas hΩ_fin hfin n; linarith [hgap0 n]
    have hsum_lower : ((r : ℝ) + 1) * χ₀ ≤ ∑ n ∈ Finset.range (r + 1),
        ((volume (removedLeavesLeft α β Ω n)).toReal +
          (volume (removedLeavesRight α β Ω n)).toReal) := by
      have hcard : ((r : ℝ) + 1) * χ₀ = ∑ _ ∈ Finset.range (r + 1), χ₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      rw [hcard]; exact Finset.sum_le_sum fun n _ ↦ by cases n with
      | zero =>
        have h0 : χ₀ < (volume (removedLeavesLeft α β Ω 0)).toReal :=
          leavesBound_zero hΩ_meas hΩ_fin hfin (by rw [hmA, hmB]; exact hβα)
        linarith [ENNReal.toReal_nonneg (a := volume (removedLeavesRight α β Ω 0))]
      | succ m => linarith [leavesBound_succ hΩ_meas hΩ_fin hfin m, hconst (m + 1)]
    have hsum_side : ∀ {γ : ℝ} [Fact (0 < γ)] (Lfn : ℕ → Set (AddCircle γ)),
        (∀ n, MeasurableSet (Lfn n)) → (Pairwise fun i j ↦ Disjoint (Lfn i) (Lfn j)) →
        (∀ n, Lfn n ⊆ inducedLeftVerts γ Ω) →
        (∑ n ∈ Finset.range (r + 1), (volume (Lfn n)).toReal) ≤
          (volume (inducedLeftVerts γ Ω)).toReal := by
      intro γ _ Lfn hmL hdisj hsub
      rw [← ENNReal.toReal_sum fun n _ ↦ circle_subset_measure_ne_top _,
        ← measure_biUnion_finset (hdisj.set_pairwise _) (fun n _ ↦ hmL n)]
      exact ENNReal.toReal_mono (circle_subset_measure_ne_top _)
        (measure_mono (Set.iUnion₂_subset fun n _ ↦ hsub n))
    have hsumL := hsum_side (removedLeavesLeft α β Ω)
      (measurableSet_removedLeavesLeft hα hβ hΩ_meas) (pairwise_disjoint_removedLeavesLeft α β Ω)
      (removedLeavesLeft_subset α β Ω)
    have hsumR : (∑ n ∈ Finset.range (r + 1), (volume (removedLeavesRight α β Ω n)).toReal) ≤
        (volume (inducedRightVerts β Ω)).toReal := hsum_side (removedLeavesRight α β Ω)
      (measurableSet_removedLeavesRight hα hβ hΩ_meas) (pairwise_disjoint_removedLeavesRight α β Ω)
      (removedLeavesRight_subset α β Ω)
    rw [Finset.sum_add_distrib] at hsum_lower; linarith
  obtain ⟨n, hjump_pos⟩ := hex_jump
  have hj_ne : (jumpSet α β Ω n).Nonempty := by
    by_cases hL : 0 < (volume (jumpVertsLeft α β Ω n)).toReal
    · rcases (jumpVertsLeft α β Ω n).eq_empty_or_nonempty with h0 | ⟨a, ha⟩; · simp [h0] at hL
      exact ⟨.inl a, Or.inl ⟨a, ha, rfl⟩⟩
    · rcases (jumpVertsRight α β Ω n).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · rw [h0, measure_empty, ENNReal.toReal_zero, add_zero] at hjump_pos; linarith
      exact ⟨.inr b, Or.inr ⟨b, hb, rfl⟩⟩
  obtain ⟨v, hv⟩ := hj_ne
  have hv_vert : v ∈ Sum.inl '' inducedLeftVerts α Ω ∪ Sum.inr '' inducedRightVerts β Ω := by
    by_cases hn : Even n
    · rw [jumpSet_even hn] at hv; rcases hv with ⟨b, hb, rfl⟩
      exact Or.inr ⟨b, inducedRightVerts_mono (iterRemoveLeaves_subset α β Ω n)
        (inducedRightStars_subset _ _ _ hb), rfl⟩
    · rw [jumpSet_odd (Nat.not_even_iff_odd.mp hn)] at hv; rcases hv with ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, inducedLeftVerts_mono (iterRemoveLeaves_subset α β Ω n)
        (inducedLeftStars_subset _ _ _ ha), rfl⟩
  obtain ⟨hSA_fin, hSB_fin, hSA_ne, hSB_ne, hmul⟩ := DoubleCount hirr hfin hwA hwB
    ((lemJump hirr hfin n).1 v hv).1
    ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, hv_vert⟩
  exact hpq ((isNatProportional_iff_exists_pos_mul_eq hp0 hq0).mpr
    ⟨_, _, (Set.ncard_pos hSB_fin).mpr hSB_ne, (Set.ncard_pos hSA_fin).mpr hSA_ne, hmul⟩)

/-- **Support-measure lower bound**: if `0 < α`, `0 < β`, `Irrational (α / β)`, and `(p, q)` is not
proportional to any nonnegative integer pair, then every measurable `f : ℝ → ℂ` satisfying
`SimultaneousTile f α β p q` satisfies `ENNReal.ofReal (α + β) ≤ volume (Function.support f)`. -/
theorem thmA2_3 {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) {p q : ℂ} (hpq : ¬ IsNatProportional p q)
    (hf : Measurable f) (htile : SimultaneousTile f α β p q) :
    ENNReal.ofReal (α + β) ≤ volume (Function.support f) := by
  have hp0 : p ≠ 0 := fun hp ↦ hpq (hp ▸ isNatProportional_zero_left q)
  have hq0 : q ≠ 0 := fun hq ↦ hpq (hq ▸ isNatProportional_zero_right p)
  have hne : α ≠ β := fun heq ↦ by simp [heq, div_self hβ.ne'] at hirr
  rcases lt_or_gt_of_ne hne with hαβ | hβα
  · have hirr' : Irrational (β / α) := by simpa [inv_div] using hirr.inv
    have hpq' : ¬ IsNatProportional q p := fun h ↦ by
      obtain ⟨n, m, hn, hm, hmul⟩ := (isNatProportional_iff_exists_pos_mul_eq hq0 hp0).mp h
      exact hpq ((isNatProportional_iff_exists_pos_mul_eq hp0 hq0).mpr ⟨m, n, hm, hn, hmul.symm⟩)
    simpa only [add_comm] using thmA2_3_of_lt hβ hα hαβ hirr' hq0 hp0 hpq' hf htile.symm
  · exact thmA2_3_of_lt hα hβ hβα hirr hp0 hq0 hpq hf htile

end MainTheorem

end Papers.arxiv_2211_16058
