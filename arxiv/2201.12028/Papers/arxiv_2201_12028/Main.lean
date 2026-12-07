module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028v1, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12028.FiveFaceCharges
public import Papers.arxiv_2201_12028.WeakFourFaceErratum
public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking

/-!
# Main Theorems of `arXiv:2201.12028v1` (Theorem 1.8 and Corollary 1.9)

Assembles the discharging contradiction (`IsMinimalCounterexample.false`), proves the unified
`(a, b)` multiple DP-coloring theorem for `7 * b ≤ 2 * a`, derives Theorem 1.8
and Corollary 1.9 for both Wagner-planar and
topologically planar graphs without `3`-cycles and normally adjacent `4`-cycles, and instantiates
all joint hypotheses on the `50`-vertex planar witness `erratumGraph`, entirely under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12028.IsMinimalCounterexample.false`: no minimal counterexample exists.
* `Papers.arxiv_2201_12028.isMultiDpColorable_of_isWagnerPlanar`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_of_isTopologicallyPlanar`: unified `(a, b)`
  multiple DP-colorability whenever `7 * b ≤ 2 * a`.
* `Papers.arxiv_2201_12028.theorem_1_8`,
  `Papers.arxiv_2201_12028.theorem_1_8_topological`: Theorem 1.8 (`(7m, 2m)`-DP-colorability).
* `Papers.arxiv_2201_12028.corollary_1_9_strongFractionalDpChromaticNumber_le`,
  `Papers.arxiv_2201_12028.corollary_1_9_strongFractionalChoiceNumber_le`,
  `Papers.arxiv_2201_12028.corollary_1_9_strongFractionalDpChromaticNumber_le_topological`,
  `Papers.arxiv_2201_12028.corollary_1_9_strongFractionalChoiceNumber_le_topological`:
  Corollary 1.9 (`χ_DP**(G) ≤ 7/2` and `ch_f*(G) ≤ 7/2`).
* `Papers.arxiv_2201_12028.erratumGraph_joint_witness`: joint non-vacuity instantiation of
  Theorem 1.8 and Corollary 1.9 on a `50`-vertex `δ ≥ 3` planar graph.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Theorem 1.8: lines 193–196 and 1013.
* Corollary 1.9: lines 198–203.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

section MainResults

/-- No minimal counterexample exists: by Euler's formula the sum of final charges is `-12`, while
every vertex and every face has nonnegative final charge. -/
theorem IsMinimalCounterexample.false {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : ℕ}
    (h : IsMinimalCounterexample G a b) : False := by
  classical
  obtain ⟨ρ, hρ, hg⟩ :=
    h.isWagnerPlanar.exists_isGraphRotation_rotationGenus_zero h.connected h.nonempty_dart
  have hsum := sum_finalVertexCharge_add_finalFaceCharge_eq h.connected h.nonempty_dart hρ hg
  have hv : 0 ≤ ∑ v : V, finalVertexCharge G ρ v :=
    Finset.sum_nonneg fun v _ ↦ h.finalVertexCharge_nonneg hρ v
  have hf : 0 ≤ ∑ f : RotationFace G ρ, finalFaceCharge G ρ f :=
    Finset.sum_nonneg fun f _ ↦ h.finalFaceCharge_nonneg hρ f
  linarith

/-- Unified `(a, b)` theorem: every finite Wagner-planar graph without `3`-cycles and without
normally adjacent `4`-cycles is `(a, b)`-DP-colorable whenever `7 * b ≤ 2 * a`. -/
theorem isMultiDpColorable_of_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) (h4 : G.HasNoNormAdjFourCycle)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · intro C ℋ _
    classical
    exact ⟨∅, fun _ _ _ hmem _ ↦ False.elim (Finset.notMem_empty _ hmem),
      fun v ↦ by rw [Finset.empty_inter, Finset.card_empty]⟩
  · by_contra hncol
    obtain ⟨W, _, H, hmin⟩ := exists_minimal_counterexample hW hcf h4 hab hb hncol
    exact hmin.false

/-- Unified `(a, b)` theorem for topologically planar graphs: every finite topologically planar
graph without `3`-cycles and normally adjacent `4`-cycles is `(a, b)`-DP-colorable whenever
`7 * b ≤ 2 * a`. -/
theorem isMultiDpColorable_of_isTopologicallyPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) (h4 : G.HasNoNormAdjFourCycle)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    G.IsMultiDpColorable (fun _ ↦ a) (fun _ ↦ b) :=
  isMultiDpColorable_of_isWagnerPlanar hP.isWagnerPlanar hcf h4 hab

/-- **Theorem 1.8**: every finite planar graph (Wagner-planar) without `3`-cycles
and normally adjacent `4`-cycles is `(7m, 2m)`-DP-colorable for every `m : ℕ`. -/
theorem theorem_1_8 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (hcf : G.CliqueFree 3) (h4 : G.HasNoNormAdjFourCycle) (m : ℕ) :
    G.IsMultiDpColorable (fun _ ↦ 7 * m) (fun _ ↦ 2 * m) :=
  isMultiDpColorable_of_isWagnerPlanar hW hcf h4 (by omega)

/-- **Theorem 1.8 (topologically planar form)**: every finite topologically planar
graph without `3`-cycles and normally adjacent `4`-cycles is `(7m, 2m)`-DP-colorable for every
`m : ℕ`. -/
theorem theorem_1_8_topological {V : Type*} [Finite V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3) (h4 : G.HasNoNormAdjFourCycle) (m : ℕ) :
    G.IsMultiDpColorable (fun _ ↦ 7 * m) (fun _ ↦ 2 * m) :=
  theorem_1_8 hP.isWagnerPlanar hcf h4 m

/-- **Corollary 1.9 (DP version)**: every finite Wagner-planar graph without `3`-cycles and
normally adjacent `4`-cycles satisfies `χ_DP**(G) ≤ 7 / 2`. -/
theorem corollary_1_9_strongFractionalDpChromaticNumber_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) (hcf : G.CliqueFree 3)
    (h4 : G.HasNoNormAdjFourCycle) :
    G.strongFractionalDpChromaticNumber ≤ 7 / 2 := by
  rcases isEmpty_or_nonempty V with hE | hN
  · rw [G.strongFractionalDpChromaticNumber_of_isEmpty]; norm_num
  · refine G.strongFractionalDpChromaticNumber_le_of_forall fun a b hb hratio ↦ ?_
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hmul : (7 : ℝ) * (b : ℝ) ≤ 2 * (a : ℝ) := by
      have h1 := (le_div_iff₀ hb_pos).mp hratio
      linarith
    have hab : 7 * b ≤ 2 * a := by exact_mod_cast hmul
    exact fun {C} ℋ hcov ↦ isMultiDpColorable_of_isWagnerPlanar hW hcf h4 hab ℋ hcov

/-- **Corollary 1.9**: every finite Wagner-planar
graph without `3`-cycles and normally adjacent `4`-cycles satisfies `ch_f*(G) ≤ 7 / 2`. -/
theorem corollary_1_9_strongFractionalChoiceNumber_le {V : Type*} [Finite V]
    {G : SimpleGraph V} (hW : G.IsWagnerPlanar) (hcf : G.CliqueFree 3)
    (h4 : G.HasNoNormAdjFourCycle) :
    G.strongFractionalChoiceNumber ≤ 7 / 2 :=
  (G.strongFractionalChoiceNumber_le_strongFractionalDpChromaticNumber).trans
    (corollary_1_9_strongFractionalDpChromaticNumber_le hW hcf h4)

/-- **Corollary 1.9 (DP version, topologically planar form)**: `χ_DP**(G) ≤ 7 / 2`. -/
theorem corollary_1_9_strongFractionalDpChromaticNumber_le_topological {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3)
    (h4 : G.HasNoNormAdjFourCycle) :
    G.strongFractionalDpChromaticNumber ≤ 7 / 2 :=
  corollary_1_9_strongFractionalDpChromaticNumber_le hP.isWagnerPlanar hcf h4

/-- **Corollary 1.9 (topologically planar form)**: `ch_f*(G) ≤ 7 / 2`. -/
theorem corollary_1_9_strongFractionalChoiceNumber_le_topological {V : Type*} [Finite V]
    {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) (hcf : G.CliqueFree 3)
    (h4 : G.HasNoNormAdjFourCycle) :
    G.strongFractionalChoiceNumber ≤ 7 / 2 :=
  corollary_1_9_strongFractionalChoiceNumber_le hP.isWagnerPlanar hcf h4

/-- Joint non-vacuity witness: the `50`-vertex connected `δ ≥ 3` planar graph `erratumGraph`
satisfies all hypotheses of Theorem 1.8 and Corollary 1.9 simultaneously, yielding concrete
`(7m, 2m)`-DP-colorability and `ch_f*(erratumGraph) ≤ 7 / 2`. -/
theorem erratumGraph_joint_witness (m : ℕ) :
    erratumGraph.IsWagnerPlanar ∧ erratumGraph.CliqueFree 3 ∧
      erratumGraph.HasNoNormAdjFourCycle ∧
      erratumGraph.IsMultiDpColorable (fun _ ↦ 7 * m) (fun _ ↦ 2 * m) ∧
      erratumGraph.strongFractionalChoiceNumber ≤ 7 / 2 :=
  ⟨erratumGraph_isWagnerPlanar, erratumGraph_cliqueFree, erratumGraph_hasNoNormAdjFourCycle,
    theorem_1_8 erratumGraph_isWagnerPlanar erratumGraph_cliqueFree
      erratumGraph_hasNoNormAdjFourCycle m,
    corollary_1_9_strongFractionalChoiceNumber_le erratumGraph_isWagnerPlanar
      erratumGraph_cliqueFree erratumGraph_hasNoNormAdjFourCycle⟩

end MainResults

end Papers.arxiv_2201_12028
