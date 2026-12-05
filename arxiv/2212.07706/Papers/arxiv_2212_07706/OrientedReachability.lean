/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellison, Bertrand Jouve, Lewi Stone,
   "Switching checkerboards in (0,1)-matrices", arXiv:2212.07706,
   https://arxiv.org/abs/2212.07706, DOI: https://doi.org/10.1016/j.laa.2023.10.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.SimplyConnectedPolyomino
public import Papers.arxiv_2212_07706.Defs

/-!
# Oriented Reachability, Unitary Switching Decompositions, and Level Polyominoes

Formalization of Section 2.2 (lines 354–576) of Ellison, Jouve, and Stone, *Switching Checkerboards*
(`arXiv:2212.07706`):

1. **Unitary switching decomposition and switching decrement**:
   `HasNonnegUnitaryDecomp`, `existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep`,
   `existsUnique_hasNonnegUnitaryDecomp_of_orientedMatrixDigraph`,
   `hasNonnegUnitaryDecomp_posSwitch_iff`, `hasNonnegUnitaryDecomp_posSwitch_sub`,
   `hasNonnegUnitaryDecomp_negSwitch_sub`, and `entry_eq_extCoeff_diff`.
2. **Concrete reachability and non-reachability benchmark matrices**:
   `ex1MatrixA`, `ex1MatrixA'`, `ex1_two_paths_and_unique_decomp` (`Fin 3 × Fin 3`),
   `ex2MatrixA`, `ex2MatrixA'`, `ex2_hasNonnegUnitaryDecomp_not_reachable` (`Fin 4 × Fin 4`),
   `ex3MatrixA`, `ex3MatrixA'`, `IsPosMatrixSwitchSeq`, and
   `ex3_reachability_and_min_four_switches` (`Fin 4 × Fin 4` with $X$-pentomino level set and
   minimum path length $4$).
3. **Level-set polyominoes and no-diagonal-touching**:
   `levelCells`, `componentCells`, `isPolyomino_componentCells`, `IsLevelSimplyConnected`,
   `IsChebyshevLipschitz`, `mem_or_mem_levelCells_of_diag_add_one`,
   `mem_or_mem_levelCells_of_diag_sub_one`, and
   `not_corner_touching_connectedComponents_levelCells`.

The contour motif lemma, sufficient reachability theorem, and oriented reachability conjecture are
formalized in `Papers.arxiv_2212_07706.SufficientReachability`.

## Main declarations

* `Papers.arxiv_2212_07706.HasNonnegUnitaryDecomp`,
  `Papers.arxiv_2212_07706.existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep`,
  `Papers.arxiv_2212_07706.existsUnique_hasNonnegUnitaryDecomp_of_orientedMatrixDigraph`,
  `Papers.arxiv_2212_07706.hasNonnegUnitaryDecomp_posSwitch_iff`,
  `Papers.arxiv_2212_07706.hasNonnegUnitaryDecomp_posSwitch_sub`,
  `Papers.arxiv_2212_07706.hasNonnegUnitaryDecomp_negSwitch_sub`,
  `Papers.arxiv_2212_07706.entry_eq_extCoeff_diff`
* `Papers.arxiv_2212_07706.ex1MatrixA`, `Papers.arxiv_2212_07706.ex1MatrixA'`,
  `Papers.arxiv_2212_07706.ex1_two_paths_and_unique_decomp`,
  `Papers.arxiv_2212_07706.ex2MatrixA`, `Papers.arxiv_2212_07706.ex2MatrixA'`,
  `Papers.arxiv_2212_07706.ex2_hasNonnegUnitaryDecomp_not_reachable`,
  `Papers.arxiv_2212_07706.ex3MatrixA`, `Papers.arxiv_2212_07706.ex3MatrixA'`,
  `Papers.arxiv_2212_07706.IsPosMatrixSwitchSeq`,
  `Papers.arxiv_2212_07706.ex3_reachability_and_min_four_switches`
* `Papers.arxiv_2212_07706.levelCells`,
  `Papers.arxiv_2212_07706.componentCells`,
  `Papers.arxiv_2212_07706.isPolyomino_componentCells`,
  `Papers.arxiv_2212_07706.IsLevelSimplyConnected`,
  `Papers.arxiv_2212_07706.IsChebyshevLipschitz`,
  `Papers.arxiv_2212_07706.mem_or_mem_levelCells_of_diag_add_one`,
  `Papers.arxiv_2212_07706.mem_or_mem_levelCells_of_diag_sub_one`,
  `Papers.arxiv_2212_07706.not_corner_touching_connectedComponents_levelCells`

## Source correspondence

Corresponds to `Chb_Arxiv.tex`, Section 2.2 (lines 354–576):

* `\label{NC}` (Proposition 3, lines 358–366) and Remark 1 (lines 371–378):
  `HasNonnegUnitaryDecomp`, `existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep`,
  `existsUnique_hasNonnegUnitaryDecomp_of_orientedMatrixDigraph`,
  `hasNonnegUnitaryDecomp_posSwitch_iff`, `hasNonnegUnitaryDecomp_posSwitch_sub`,
  `hasNonnegUnitaryDecomp_negSwitch_sub`.
* `\label{ex1}` (Example 2, lines 384–425): `ex1MatrixA`, `ex1MatrixA'`,
  `ex1_two_paths_and_unique_decomp`.
* `\label{ex2}` (Example 3, lines 427–450): `ex2MatrixA`, `ex2MatrixA'`,
  `ex2_hasNonnegUnitaryDecomp_not_reachable`.
* `\label{m_ij}` (Lemma 1, lines 455–461): `entry_eq_extCoeff_diff`.
* `\label{ex3}`, `\label{fig.polyomino}` (Example 4, lines 500–562): `levelCells`, `ex3MatrixA`,
  `ex3MatrixA'`, `ex3_reachability_and_min_four_switches`.
* `\label{no diag touching}` (Lemma 2, lines 566–572) and `\label{touching polyo}` (Remark 2,
  lines 574–576): `mem_or_mem_levelCells_of_diag_add_one`,
  `mem_or_mem_levelCells_of_diag_sub_one`, `not_corner_touching_connectedComponents_levelCells`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07706

open Finset Relation Matrix Combinatorics.Grid

/-! ### 1. Nonnegative unitary decompositions, Remark 1, and boundary recurrence -/

section UnitaryDecomposition

variable {p q : ℕ}

/-- `HasNonnegUnitaryDecomp M T` states that `M : Matrix (Fin p) (Fin q) ℤ` decomposes as the
nonnegative integer combination `∑ a, ∑ b, (T a b : ℤ) • unitarySwitchingMatrix a b`. -/
def HasNonnegUnitaryDecomp (M : Matrix (Fin p) (Fin q) ℤ)
    (T : Fin (p - 1) → Fin (q - 1) → ℕ) : Prop :=
  M = ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
    (T a b : ℤ) • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) ℤ)

lemma hasNonnegUnitaryDecomp_def (M : Matrix (Fin p) (Fin q) ℤ)
    (T : Fin (p - 1) → Fin (q - 1) → ℕ) :
    HasNonnegUnitaryDecomp M T ↔
      M = ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
        (T a b : ℤ) • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) ℤ) := Iff.rfl

@[simp, grind =] lemma hasNonnegUnitaryDecomp_iff {M : Matrix (Fin p) (Fin q) ℤ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ} :
    HasNonnegUnitaryDecomp M T ↔
      M = ∑ a : Fin (p - 1), ∑ b : Fin (q - 1),
        (T a b : ℤ) • (unitarySwitchingMatrix a b : Matrix (Fin p) (Fin q) ℤ) := Iff.rfl

/-- Evaluating `prefixSum2D M a b` on a nonnegative unitary decomposition recovers `(T a b : ℤ)`. -/
theorem HasNonnegUnitaryDecomp.prefixSum2D_eq {M : Matrix (Fin p) (Fin q) ℤ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ} (h : HasNonnegUnitaryDecomp M T)
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D M a b = (T a b : ℤ) := by
  rw [h, prefixSum2D_sum_unitarySwitchingMatrix]

/-- Uniqueness of the nonnegative unitary decomposition matrix `T` for any `M`. -/
theorem HasNonnegUnitaryDecomp.unique {M : Matrix (Fin p) (Fin q) ℤ}
    {T₁ T₂ : Fin (p - 1) → Fin (q - 1) → ℕ}
    (h₁ : HasNonnegUnitaryDecomp M T₁) (h₂ : HasNonnegUnitaryDecomp M T₂) :
    T₁ = T₂ := by
  ext a b
  exact Int.ofNat_inj.mp ((h₁.prefixSum2D_eq a b).symm.trans (h₂.prefixSum2D_eq a b))

private lemma switchingMatrix_hasNonnegUnitaryDecomp {i j : Fin p} {k l : Fin q}
    (hij : i ≤ j) (hkl : k ≤ l) :
    HasNonnegUnitaryDecomp (switchingMatrix i j k l : Matrix (Fin p) (Fin q) ℤ)
      (fun a b ↦ if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then 1 else 0) := by
  rw [hasNonnegUnitaryDecomp_iff, switchingMatrix_eq_sum_unitarySwitchingMatrix hij hkl]
  simp_rw [Finset.sum_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : i.1 ≤ a.1 ∧ a.1 < j.1
  · simp only [ha, ↓reduceIte, true_and]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : k.1 ≤ b.1 ∧ b.1 < l.1 <;> simp [hb]
  · simp [ha]

/-- If `A` reaches `A'` via a sequence of positive checkerboard switches, then `A' - A` admits a
unique decomposition `∑ a, ∑ b, (T a b : ℤ) • unitarySwitchingMatrix a b` with `T a b : ℕ`. -/
theorem existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep
    {A A' : Matrix (Fin p) (Fin q) ℕ} (h : ReflTransGen PosSwitchStep A A') :
    ∃! T : Fin (p - 1) → Fin (q - 1) → ℕ,
      HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T := by
  have hex : ∃ T : Fin (p - 1) → Fin (q - 1) → ℕ,
      HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T := by
    induction h with
    | refl =>
      refine ⟨fun _ _ ↦ 0, ?_⟩
      simp [hasNonnegUnitaryDecomp_iff]
    | @tail B C _ hBC ih =>
      obtain ⟨T₀, hT₀⟩ := ih
      rcases hBC with ⟨i, j, k, l, hneg, rfl⟩
      let Δ : Fin (p - 1) → Fin (q - 1) → ℕ :=
        fun a b ↦ if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then 1 else 0
      have hΔ := switchingMatrix_hasNonnegUnitaryDecomp (le_of_lt hneg.1) (le_of_lt hneg.2.1)
      refine ⟨fun a b ↦ T₀ a b + Δ a b, ?_⟩
      rw [hasNonnegUnitaryDecomp_iff] at hT₀ hΔ ⊢
      have hsplit : (posSwitch B i j k l).map Int.ofNat - A.map Int.ofNat =
          (B.map Int.ofNat - A.map Int.ofNat) +
            ((posSwitch B i j k l).map Int.ofNat - B.map Int.ofNat) := by abel
      rw [hsplit, map_intCast_posSwitch_sub hneg, hT₀, hΔ, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ ↦ ?_
      change ((T₀ a b : ℤ) • unitarySwitchingMatrix a b +
          (Δ a b : ℤ) • unitarySwitchingMatrix a b) =
        (((T₀ a b + Δ a b : ℕ) : ℤ) • unitarySwitchingMatrix a b)
      rw [Nat.cast_add, add_smul]
  obtain ⟨T, hT⟩ := hex
  exact ⟨T, hT, fun T' hT' ↦ hT'.unique hT⟩

/-- Digraph form of the necessary unitary-decomposition condition: if `A` reaches `A'` in
`orientedMatrixDigraph R C`, then `A'.1 - A.1` has a unique nonnegative integer unitary switching
decomposition. -/
theorem existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_orientedMatrixDigraph
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A A' : binaryMatrixSet R C}
    (h : ReflTransGen (orientedMatrixDigraph R C).Adj A A') :
    ∃! T : Fin (p - 1) → Fin (q - 1) → ℕ,
      HasNonnegUnitaryDecomp (A'.1.map Int.ofNat - A.1.map Int.ofNat) T :=
  existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep
    (reflTransGen_orientedMatrixDigraph_adj_iff.mp h)

private lemma hasNonnegUnitaryDecomp_sub_switchingMatrix {M : Matrix (Fin p) (Fin q) ℤ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ} (hT : HasNonnegUnitaryDecomp M T)
    {i j : Fin p} {k l : Fin q} (hij : i ≤ j) (hkl : k ≤ l)
    (hge : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
      i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → 1 ≤ T a b) :
    HasNonnegUnitaryDecomp (M - switchingMatrix i j k l)
      (fun a b ↦
        if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b) := by
  have hΔ := switchingMatrix_hasNonnegUnitaryDecomp hij hkl
  rw [hasNonnegUnitaryDecomp_iff, hasNonnegUnitaryDecomp_iff.mp hT,
    hasNonnegUnitaryDecomp_iff.mp hΔ, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← sub_smul]
  congr 1
  by_cases hrect : (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1)
  · have h1 : 1 ≤ T a b := hge a b hrect.1.1 hrect.1.2 hrect.2.1 hrect.2.2
    simp [hrect, Nat.cast_sub h1]
  · simp [hrect]

/-- Switching a negative checkerboard `(i, j, k, l)` in `A` decrements the integer unitary
coefficients `T a b` by `1` inside `[i, j) × [k, l)`; hence `A' - posSwitch A i j k l` still
admits a nonnegative unitary decomposition if and only if `1 ≤ T a b` throughout `[i, j) × [k, l)`,
with updated coefficients `T a b - 1` on `[i, j) × [k, l)`. -/
theorem hasNonnegUnitaryDecomp_posSwitch_iff {A A' : Matrix (Fin p) (Fin q) ℕ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    {i j : Fin p} {k l : Fin q} (hneg : IsNegCheckerboardAt A i j k l) :
    (∃ T' : Fin (p - 1) → Fin (q - 1) → ℕ,
        HasNonnegUnitaryDecomp (A'.map Int.ofNat - (posSwitch A i j k l).map Int.ofNat) T') ↔
      ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
        i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → 1 ≤ T a b := by
  have hΔ := switchingMatrix_hasNonnegUnitaryDecomp (le_of_lt hneg.1) (le_of_lt hneg.2.1)
  have hdiff : A'.map Int.ofNat - (posSwitch A i j k l).map Int.ofNat =
      (A'.map Int.ofNat - A.map Int.ofNat) - switchingMatrix i j k l := by
    rw [← map_intCast_posSwitch_sub hneg]; abel
  constructor
  · rintro ⟨T', hT'⟩ a b ha1 ha2 hb1 hb2
    have hp := congrArg (fun N ↦ prefixSum2D N a b) hdiff
    rw [hT'.prefixSum2D_eq a b, prefixSum2D_sub, hT.prefixSum2D_eq a b,
      hΔ.prefixSum2D_eq a b] at hp
    simp only [ha1, ha2, hb1, hb2, and_self, ↓reduceIte, Nat.cast_one] at hp
    omega
  · intro hge
    exact ⟨_, hdiff.symm ▸ hasNonnegUnitaryDecomp_sub_switchingMatrix hT
      (le_of_lt hneg.1) (le_of_lt hneg.2.1) hge⟩

/-- Explicit coefficient update under a feasible positive switch on `A`: if `1 ≤ T a b` on
`[i, j) × [k, l)`, then `A' - posSwitch A i j k l` has nonnegative unitary coefficients obtained by
decrementing `T` by `1` on `[i, j) × [k, l)`. -/
theorem hasNonnegUnitaryDecomp_posSwitch_sub {A A' : Matrix (Fin p) (Fin q) ℕ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    {i j : Fin p} {k l : Fin q} (hneg : IsNegCheckerboardAt A i j k l)
    (hge : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
      i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → 1 ≤ T a b) :
    HasNonnegUnitaryDecomp (A'.map Int.ofNat - (posSwitch A i j k l).map Int.ofNat)
      (fun a b ↦
        if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b) := by
  have hdiff : A'.map Int.ofNat - (posSwitch A i j k l).map Int.ofNat =
      (A'.map Int.ofNat - A.map Int.ofNat) - switchingMatrix i j k l := by
    rw [← map_intCast_posSwitch_sub hneg]; abel
  exact hdiff.symm ▸ hasNonnegUnitaryDecomp_sub_switchingMatrix hT
    (le_of_lt hneg.1) (le_of_lt hneg.2.1) hge

/-- Explicit coefficient update under a feasible negative switch on `A'`: if `1 ≤ T a b` on
`[i, j) × [k, l)`, then `negSwitch A' i j k l - A` has nonnegative unitary coefficients obtained by
decrementing `T` by `1` on `[i, j) × [k, l)`. -/
theorem hasNonnegUnitaryDecomp_negSwitch_sub {A A' : Matrix (Fin p) (Fin q) ℕ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    {i j : Fin p} {k l : Fin q} (hpos : IsPosCheckerboardAt A' i j k l)
    (hge : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
      i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → 1 ≤ T a b) :
    HasNonnegUnitaryDecomp ((negSwitch A' i j k l).map Int.ofNat - A.map Int.ofNat)
      (fun a b ↦
        if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b) := by
  have hdiff : (negSwitch A' i j k l).map Int.ofNat - A.map Int.ofNat =
      (A'.map Int.ofNat - A.map Int.ofNat) - switchingMatrix i j k l := by
    have hneg := map_intCast_negSwitch_sub hpos
    calc (negSwitch A' i j k l).map Int.ofNat - A.map Int.ofNat
        = (A'.map Int.ofNat - A.map Int.ofNat) +
            ((negSwitch A' i j k l).map Int.ofNat - A'.map Int.ofNat) := by abel
      _ = (A'.map Int.ofNat - A.map Int.ofNat) - switchingMatrix i j k l := by
            rw [hneg]; abel
  exact hdiff.symm ▸ hasNonnegUnitaryDecomp_sub_switchingMatrix hT
    (le_of_lt hpos.1) (le_of_lt hpos.2.1) hge

/-- **Boundary recurrence for unitary decompositions**: if `HasNonnegUnitaryDecomp M T`, then for
every `(i, j) : Fin p × Fin q`,
`M i j = extCoeff Tℤ i j + extCoeff Tℤ (i - 1) (j - 1) - extCoeff Tℤ i (j - 1)`
`- extCoeff Tℤ (i - 1) j`,
where `Tℤ a b = (T a b : ℤ)` is extended by `0` outside `[0, p - 1) × [0, q - 1)`. -/
theorem entry_eq_extCoeff_diff {M : Matrix (Fin p) (Fin q) ℤ}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ} (hM : HasNonnegUnitaryDecomp M T)
    (i : Fin p) (j : Fin q) :
    let Tℤ : Fin (p - 1) → Fin (q - 1) → ℤ := fun a b ↦ (T a b : ℤ)
    M i j = extCoeff Tℤ i.1 j.1 + extCoeff Tℤ (i.1 - 1) (j.1 - 1) -
      extCoeff Tℤ i.1 (j.1 - 1) - extCoeff Tℤ (i.1 - 1) j.1 :=
  eq_boundary_diff_of_eq_sum_unitarySwitchingMatrix (hasNonnegUnitaryDecomp_iff.mp hM) i j

end UnitaryDecomposition

/-! ### 2. Concrete `3 × 3` and `4 × 4` reachability and counterexample matrices -/

section Examples1And2

/-- Initial `3 × 3` binary matrix `A` admitting two distinct 2-step positive switching paths to
`ex1MatrixA'`. -/
def ex1MatrixA : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0], ![1, 1, 0]]

/-- Target `3 × 3` binary matrix `A'` reached from `ex1MatrixA` by two distinct 2-step positive
switching paths. -/
def ex1MatrixA' : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]

lemma ex1MatrixA_def : ex1MatrixA = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![1, 1, 0]] := rfl
lemma ex1MatrixA'_def : ex1MatrixA' = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]] := rfl

/-- Complete verification of the `3 × 3` two-path example: `ex1MatrixA` and `ex1MatrixA'` belong to
the same `binaryMatrixSet`, are connected by two distinct 2-step `PosSwitchStep` sequences
(intermediate matrices `posSwitch ex1MatrixA 0 1 0 2` and `posSwitch ex1MatrixA 0 2 1 2`), and
their difference has the unique unitary switching decomposition `T = ![![1, 1], ![0, 1]]`. -/
theorem ex1_two_paths_and_unique_decomp :
    let B₁ := posSwitch ex1MatrixA 0 1 0 2
    let B₂ := posSwitch ex1MatrixA 0 2 1 2
    let T₀ : Fin 2 → Fin 2 → ℕ := Matrix.of ![![1, 1], ![0, 1]]
    ex1MatrixA ∈ binaryMatrixSet ![1, 1, 2] ![2, 1, 1] ∧
      ex1MatrixA' ∈ binaryMatrixSet ![1, 1, 2] ![2, 1, 1] ∧
      B₁ = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] ∧
      B₂ = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![1, 0, 1]] ∧
      B₁ ≠ B₂ ∧
      PosSwitchStep ex1MatrixA B₁ ∧ PosSwitchStep B₁ ex1MatrixA' ∧
      PosSwitchStep ex1MatrixA B₂ ∧ PosSwitchStep B₂ ex1MatrixA' ∧
      (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat =
        switchingMatrix 0 1 0 2 + switchingMatrix 1 2 1 2) ∧
      (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat =
        switchingMatrix 0 2 1 2 + switchingMatrix 0 1 0 1) ∧
      HasNonnegUnitaryDecomp (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat) T₀ ∧
      ∀ T, HasNonnegUnitaryDecomp (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat) T →
        T = T₀ := by
  let B₁ := posSwitch ex1MatrixA 0 1 0 2
  let B₂ := posSwitch ex1MatrixA 0 2 1 2
  let T₀ : Fin 2 → Fin 2 → ℕ := Matrix.of ![![1, 1], ![0, 1]]
  have hB₁_eq : B₁ = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![1, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB₂_eq : B₂ = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![1, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hstep1 : PosSwitchStep ex1MatrixA B₁ :=
    ⟨0, 1, 0, 2, by rw [isNegCheckerboardAt_iff, ex1MatrixA_def]; decide, rfl⟩
  have hstep2 : PosSwitchStep B₁ ex1MatrixA' := by
    refine ⟨1, 2, 1, 2, by rw [isNegCheckerboardAt_iff, hB₁_eq]; decide, ?_⟩
    ext i j; rw [hB₁_eq, ex1MatrixA'_def]; fin_cases i <;> fin_cases j <;> decide
  have hstep3 : PosSwitchStep ex1MatrixA B₂ :=
    ⟨0, 2, 1, 2, by rw [isNegCheckerboardAt_iff, ex1MatrixA_def]; decide, rfl⟩
  have hstep4 : PosSwitchStep B₂ ex1MatrixA' := by
    refine ⟨0, 1, 0, 1, by rw [isNegCheckerboardAt_iff, hB₂_eq]; decide, ?_⟩
    ext i j; rw [hB₂_eq, ex1MatrixA'_def]; fin_cases i <;> fin_cases j <;> decide
  have hT₀ : HasNonnegUnitaryDecomp (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat) T₀ := by
    obtain ⟨T, hT, _⟩ := existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep
      (ReflTransGen.head hstep1 (ReflTransGen.single hstep2))
    suffices T = T₀ by rwa [← this]
    ext a b
    have hp := hT.prefixSum2D_eq a b
    have hval : prefixSum2D (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat) a b =
        (T₀ a b : ℤ) := by
      fin_cases a <;> fin_cases b <;>
        (rw [prefixSum2D_def, ex1MatrixA'_def, ex1MatrixA_def]; dsimp [T₀]; decide)
    omega
  refine ⟨?_, ?_, hB₁_eq, hB₂_eq, ?_, hstep1, hstep2, hstep3, hstep4, ?_, ?_, hT₀,
    fun T hT ↦ hT.unique hT₀⟩
  · rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  · rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  · intro h
    have h00 : B₁ 0 0 = B₂ 0 0 := congr_fun (congr_fun h 0) 0
    rw [hB₁_eq, hB₂_eq] at h00
    simp at h00
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ex1MatrixA'_def, ex1MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
        Int.ofNat_eq_natCast, Matrix.add_apply, switchingMatrix_apply_eq_mul,
        Matrix.of_apply]; decide)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ex1MatrixA'_def, ex1MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
        Int.ofNat_eq_natCast, Matrix.add_apply, switchingMatrix_apply_eq_mul,
        Matrix.of_apply]; decide)

/-- Initial `4 × 4` binary matrix showing that a nonnegative unitary decomposition (hollow `3 × 3`
ring `T`) is not sufficient for oriented reachability. -/
def ex2MatrixA : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![0, 0, 0, 1], ![1, 1, 0, 1], ![1, 0, 1, 1], ![1, 0, 0, 0]]

/-- Target `4 × 4` binary matrix unreachable from `ex2MatrixA` via positive switches despite
satisfying the nonnegative unitary decomposition condition. -/
def ex2MatrixA' : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![1, 0, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1], ![0, 0, 0, 1]]

lemma ex2MatrixA_def : ex2MatrixA =
    Matrix.of ![![0, 0, 0, 1], ![1, 1, 0, 1], ![1, 0, 1, 1], ![1, 0, 0, 0]] := rfl
lemma ex2MatrixA'_def : ex2MatrixA' =
    Matrix.of ![![1, 0, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1], ![0, 0, 0, 1]] := rfl

/-- Complete verification of the `4 × 4` hollow-ring counterexample: `ex2MatrixA` and
`ex2MatrixA'` lie in the same `binaryMatrixSet`, `ex2MatrixA' - ex2MatrixA` satisfies
`HasNonnegUnitaryDecomp` with `T = ![![1, 1, 1], ![1, 0, 1], ![1, 1, 1]]`, `(0, 3, 0, 3)` is the
unique negative checkerboard of `ex2MatrixA`, and `ex2MatrixA'` cannot be reached from `ex2MatrixA`
by any sequence of positive checkerboard switches. -/
theorem ex2_hasNonnegUnitaryDecomp_not_reachable :
    let T₀ : Fin 3 → Fin 3 → ℕ := Matrix.of ![![1, 1, 1], ![1, 0, 1], ![1, 1, 1]]
    ex2MatrixA ∈ binaryMatrixSet ![1, 3, 3, 1] ![3, 1, 1, 3] ∧
      ex2MatrixA' ∈ binaryMatrixSet ![1, 3, 3, 1] ![3, 1, 1, 3] ∧
      HasNonnegUnitaryDecomp (ex2MatrixA'.map Int.ofNat - ex2MatrixA.map Int.ofNat) T₀ ∧
      (∀ i j k l, IsNegCheckerboardAt ex2MatrixA i j k l ↔ (i, j, k, l) = (0, 3, 0, 3)) ∧
      ¬ ReflTransGen PosSwitchStep ex2MatrixA ex2MatrixA' := by
  let T₀ : Fin 3 → Fin 3 → ℕ := Matrix.of ![![1, 1, 1], ![1, 0, 1], ![1, 1, 1]]
  have hmemA : ex2MatrixA ∈ binaryMatrixSet ![1, 3, 3, 1] ![3, 1, 1, 3] := by
    rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  have hmemA' : ex2MatrixA' ∈ binaryMatrixSet ![1, 3, 3, 1] ![3, 1, 1, 3] := by
    rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  have huniq_neg : ∀ i j k l : Fin 4,
      IsNegCheckerboardAt ex2MatrixA i j k l ↔ (i, j, k, l) = (0, 3, 0, 3) := by
    intro i j k l
    rw [isNegCheckerboardAt_iff, ex2MatrixA_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide
  have hT₀ : HasNonnegUnitaryDecomp (ex2MatrixA'.map Int.ofNat - ex2MatrixA.map Int.ofNat) T₀ := by
    rw [hasNonnegUnitaryDecomp_iff]
    have hzero := sub_mem_zeroRowColSumSubmodule_of_mem_binaryMatrixSet hmemA hmemA'
    rw [← sum_prefixSum2D_smul_unitarySwitchingMatrix hzero]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    congr 1
    fin_cases a <;> fin_cases b <;>
      (rw [prefixSum2D_def, ex2MatrixA'_def, ex2MatrixA_def]; dsimp [T₀]; decide)
  refine ⟨hmemA, hmemA', hT₀, huniq_neg, fun hreach ↦ ?_⟩
  rcases ReflTransGen.cases_head hreach with hEq | ⟨B, ⟨i, j, k, l, hneg, rfl⟩, hB_reach⟩
  · have h00 : ex2MatrixA 0 0 = ex2MatrixA' 0 0 := congr_fun (congr_fun hEq 0) 0
    rw [ex2MatrixA_def, ex2MatrixA'_def] at h00
    simp at h00
  · have hijkl := (huniq_neg i j k l).mp hneg
    simp only [Prod.mk.injEq] at hijkl
    rcases hijkl with ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨T', hT'⟩ := existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep hB_reach
    have hge := (hasNonnegUnitaryDecomp_posSwitch_iff hT₀ hneg).mp ⟨T', hT'.1⟩
    have h11 : 1 ≤ T₀ 1 1 := hge 1 1 (by decide) (by decide) (by decide) (by decide)
    simp [T₀] at h11

end Examples1And2

/-! ### 3. Level-set polyominoes `P_ℓ(M)`, Example 4, and Lemma 2 (no diagonal touching) -/

section LevelPolyominoes

variable {p q : ℕ}

/-- The level-set cell configuration `P_ℓ(T) ⊆ ℤ × ℤ` consisting of all grid cells
`(a, b) ∈ [0, p - 1) × [0, q - 1)` whose unitary coefficient satisfies `ℓ ≤ T a b`. -/
def levelCells (T : Fin (p - 1) → Fin (q - 1) → ℕ) (ℓ : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).filter
    fun ab ↦ ℓ ≤ T ab.1 ab.2).map
    ⟨fun ab ↦ ((ab.1.1 : ℤ), (ab.2.1 : ℤ)), fun u v h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext (Int.ofNat.inj h.1)) (Fin.ext (Int.ofNat.inj h.2))⟩

lemma levelCells_def (T : Fin (p - 1) → Fin (q - 1) → ℕ) (ℓ : ℕ) :
    levelCells T ℓ =
      ((Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).filter
        fun ab ↦ ℓ ≤ T ab.1 ab.2).map
        ⟨fun ab ↦ ((ab.1.1 : ℤ), (ab.2.1 : ℤ)), fun u v h ↦ by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Fin.ext (Int.ofNat.inj h.1)) (Fin.ext (Int.ofNat.inj h.2))⟩ := rfl

/-- Membership characterization for `levelCells T ℓ` via the zero-extended array `extCoeff`. -/
theorem mem_levelCells_iff_extCoeff {T : Fin (p - 1) → Fin (q - 1) → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x y : ℤ} :
    (x, y) ∈ levelCells T ℓ ↔
      (ℓ : ℤ) ≤ extCoeff (fun a b ↦ (T a b : ℤ)) x y := by
  simp only [levelCells_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hge, heq⟩
    change ((a.1 : ℤ), (b.1 : ℤ)) = (x, y) at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [extCoeff_of_mem]
    exact_mod_cast hge
  · intro hge
    by_cases hmem : (0 ≤ x ∧ x + 1 < p) ∧ (0 ≤ y ∧ y + 1 < q)
    · let a : Fin (p - 1) := ⟨x.toNat, by omega⟩
      let b : Fin (q - 1) := ⟨y.toNat, by omega⟩
      have ha : (a.1 : ℤ) = x := by dsimp [a]; omega
      have hb : (b.1 : ℤ) = y := by dsimp [b]; omega
      rw [← ha, ← hb, extCoeff_of_mem] at hge
      exact ⟨(a, b), by exact_mod_cast hge, Prod.ext ha hb⟩
    · rw [extCoeff_of_not_mem _ hmem] at hge
      omega

@[simp] lemma mem_levelCells_of_fin (T : Fin (p - 1) → Fin (q - 1) → ℕ) (ℓ : ℕ)
    (a : Fin (p - 1)) (b : Fin (q - 1)) :
    ((a.1 : ℤ), (b.1 : ℤ)) ∈ levelCells T ℓ ↔ ℓ ≤ T a b := by
  simp only [levelCells_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨a', b'⟩, h, heq⟩ ↦ ?_, fun h ↦ ⟨(a, b), h, rfl⟩⟩
  change ((a'.1 : ℤ), (b'.1 : ℤ)) = ((a.1 : ℤ), (b.1 : ℤ)) at heq
  obtain ⟨ha, hb⟩ := Prod.mk.inj heq
  have ha' : a' = a := Fin.ext (Int.ofNat.inj ha)
  have hb' : b' = b := Fin.ext (Int.ofNat.inj hb)
  rwa [ha', hb'] at h

lemma bounds_of_mem_levelCells {T : Fin (p - 1) → Fin (q - 1) → ℕ} {ℓ : ℕ} {x y : ℤ}
    (h : (x, y) ∈ levelCells T ℓ) :
    (0 ≤ x ∧ x + 1 < p) ∧ (0 ≤ y ∧ y + 1 < q) := by
  simp only [levelCells_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨⟨a, b⟩, _, heq⟩
  change ((a.1 : ℤ), (b.1 : ℤ)) = (x, y) at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  omega

/-- Initial `4 × 4` block matrix of the $X$-pentomino level-set example. -/
def ex3MatrixA : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0]]

/-- Target `4 × 4` block matrix of the $X$-pentomino level-set example. -/
def ex3MatrixA' : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1]]

lemma ex3MatrixA_def : ex3MatrixA =
    Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0]] := rfl
lemma ex3MatrixA'_def : ex3MatrixA' =
    Matrix.of ![![1, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 1]] := rfl

/-- Explicit finite sequence of positive matrix switches `A₀ → A₁ → ... → Aₖ`. -/
inductive IsPosMatrixSwitchSeq {p q : ℕ} :
    Matrix (Fin p) (Fin q) ℕ →
      List (Fin p × Fin p × Fin q × Fin q) → Matrix (Fin p) (Fin q) ℕ → Prop
  | nil (A : Matrix (Fin p) (Fin q) ℕ) : IsPosMatrixSwitchSeq A [] A
  | cons {A B : Matrix (Fin p) (Fin q) ℕ} {i j : Fin p} {k l : Fin q}
      {sw : List (Fin p × Fin p × Fin q × Fin q)}
      (hneg : IsNegCheckerboardAt A i j k l)
      (hrest : IsPosMatrixSwitchSeq (posSwitch A i j k l) sw B) :
      IsPosMatrixSwitchSeq A ((i, j, k, l) :: sw) B

theorem IsPosMatrixSwitchSeq.reflTransGen {A B : Matrix (Fin p) (Fin q) ℕ}
    {sw : List (Fin p × Fin p × Fin q × Fin q)} (h : IsPosMatrixSwitchSeq A sw B) :
    ReflTransGen PosSwitchStep A B := by
  induction h with
  | nil => exact .refl
  | cons hneg _ ih => exact ReflTransGen.head ⟨_, _, _, _, hneg, rfl⟩ ih

private lemma prefixSum2D_sub_le_length_of_isPosMatrixSwitchSeq
    {A B : Matrix (Fin p) (Fin q) ℕ} {sw : List (Fin p × Fin p × Fin q × Fin q)}
    (h : IsPosMatrixSwitchSeq A sw B) (a : Fin (p - 1)) (b : Fin (q - 1)) :
    prefixSum2D (B.map Int.ofNat - A.map Int.ofNat) a b ≤ (sw.length : ℤ) := by
  induction h with
  | nil => simp
  | @cons C D i j k l sw hneg _ ih =>
    have hΔ := switchingMatrix_hasNonnegUnitaryDecomp (le_of_lt hneg.1) (le_of_lt hneg.2.1)
    have hsplit : D.map Int.ofNat - C.map Int.ofNat =
        (D.map Int.ofNat - (posSwitch C i j k l).map Int.ofNat) +
          ((posSwitch C i j k l).map Int.ofNat - C.map Int.ofNat) := by abel
    have hstep_le :
        prefixSum2D ((posSwitch C i j k l).map Int.ofNat - C.map Int.ofNat) a b ≤ 1 := by
      rw [map_intCast_posSwitch_sub hneg, hΔ.prefixSum2D_eq a b]
      split_ifs <;> omega
    rw [hsplit, prefixSum2D_add, List.length_cons]
    push_cast
    linarith

/-- Complete verification of the `4 × 4` $X$-pentomino level-set example:
* `ex3MatrixA` and `ex3MatrixA'` lie in `binaryMatrixSet ![2, 2, 2, 2] ![2, 2, 2, 2]`;
* `ex3MatrixA' - ex3MatrixA` has unitary switching coefficients
  `T₀ = ![![1, 2, 1], ![2, 4, 2], ![1, 2, 1]]`;
* `levelCells T₀ 1 = rectFinset 0 3 0 3`, `levelCells T₀ 2 = xPentomino` (which is a simply
  connected polyomino), and `levelCells T₀ 3 = levelCells T₀ 4 = {(1, 1)}`;
* `ex3MatrixA'` is reached from `ex3MatrixA` by an explicit $4$-switch sequence, and every
  positive-switch sequence from `ex3MatrixA` to `ex3MatrixA'` has length at least $4$. -/
theorem ex3_reachability_and_min_four_switches :
    let T₀ : Fin (4 - 1) → Fin (4 - 1) → ℕ := fun a b ↦ ![![1, 2, 1], ![2, 4, 2], ![1, 2, 1]] a b
    ex3MatrixA ∈ binaryMatrixSet ![2, 2, 2, 2] ![2, 2, 2, 2] ∧
      ex3MatrixA' ∈ binaryMatrixSet ![2, 2, 2, 2] ![2, 2, 2, 2] ∧
      HasNonnegUnitaryDecomp (ex3MatrixA'.map Int.ofNat - ex3MatrixA.map Int.ofNat) T₀ ∧
      levelCells (p := 4) (q := 4) T₀ 1 = rectFinset 0 3 0 3 ∧
      levelCells (p := 4) (q := 4) T₀ 2 = xPentomino ∧
      IsSimplyConnectedPolyomino (levelCells (p := 4) (q := 4) T₀ 2) ∧
      levelCells (p := 4) (q := 4) T₀ 3 = {(1, 1)} ∧
      levelCells (p := 4) (q := 4) T₀ 4 = {(1, 1)} ∧
      (∃ sw, sw.length = 4 ∧ IsPosMatrixSwitchSeq ex3MatrixA sw ex3MatrixA') ∧
      ReflTransGen PosSwitchStep ex3MatrixA ex3MatrixA' ∧
      ∀ sw, IsPosMatrixSwitchSeq ex3MatrixA sw ex3MatrixA' → 4 ≤ sw.length := by
  let T₀ : Fin (4 - 1) → Fin (4 - 1) → ℕ := fun a b ↦ ![![1, 2, 1], ![2, 4, 2], ![1, 2, 1]] a b
  let M₁ := posSwitch ex3MatrixA 0 2 0 2
  let M₂ := posSwitch M₁ 0 3 1 3
  let M₃ := posSwitch M₂ 1 3 0 2
  have hs1 : IsNegCheckerboardAt ex3MatrixA 0 2 0 2 := by
    rw [isNegCheckerboardAt_iff, ex3MatrixA_def]; decide
  have hs2 : IsNegCheckerboardAt M₁ 0 3 1 3 := by
    rw [isNegCheckerboardAt_iff]; dsimp [M₁]; rw [ex3MatrixA_def]; decide
  have hs3 : IsNegCheckerboardAt M₂ 1 3 0 2 := by
    rw [isNegCheckerboardAt_iff]; dsimp [M₂, M₁]; rw [ex3MatrixA_def]; decide
  have hs4 : IsNegCheckerboardAt M₃ 1 2 1 3 := by
    rw [isNegCheckerboardAt_iff]; dsimp [M₃, M₂, M₁]; rw [ex3MatrixA_def]; decide
  have hM4 : posSwitch M₃ 1 2 1 3 = ex3MatrixA' := by
    ext i j; dsimp [M₃, M₂, M₁]; rw [ex3MatrixA_def, ex3MatrixA'_def]
    fin_cases i <;> fin_cases j <;> decide
  have hseq4 : IsPosMatrixSwitchSeq ex3MatrixA
      [(0, 2, 0, 2), (0, 3, 1, 3), (1, 3, 0, 2), (1, 2, 1, 3)] ex3MatrixA' :=
    .cons hs1 (.cons hs2 (.cons hs3 (hM4 ▸ .cons hs4 (.nil _))))
  have hT₀ : HasNonnegUnitaryDecomp (ex3MatrixA'.map Int.ofNat - ex3MatrixA.map Int.ofNat) T₀ := by
    obtain ⟨T, hT, _⟩ :=
      existsUnique_hasNonnegUnitaryDecomp_of_reflTransGen_posSwitchStep hseq4.reflTransGen
    suffices T = T₀ by rwa [← this]
    ext a b
    have hp := hT.prefixSum2D_eq a b
    have hval : prefixSum2D (ex3MatrixA'.map Int.ofNat - ex3MatrixA.map Int.ofNat) a b =
        (T₀ a b : ℤ) := by
      fin_cases a <;> fin_cases b <;>
        (rw [prefixSum2D_def, ex3MatrixA'_def, ex3MatrixA_def]; dsimp [T₀]; decide)
    omega
  have hL2 : levelCells (p := 4) (q := 4) T₀ 2 = xPentomino := by
    rw [levelCells_def, xPentomino_def]; decide
  refine ⟨?_, ?_, hT₀, by rw [levelCells_def, rectFinset_def]; decide,
    hL2, hL2 ▸ isSimplyConnectedPolyomino_xPentomino,
    by rw [levelCells_def]; decide, by rw [levelCells_def]; decide,
    ⟨_, rfl, hseq4⟩, hseq4.reflTransGen, fun sw hsw ↦ ?_⟩
  · rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  · rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  · have hle := prefixSum2D_sub_le_length_of_isPosMatrixSwitchSeq hsw 1 1
    rw [hT₀.prefixSum2D_eq 1 1] at hle
    have h4 : T₀ 1 1 = 4 := rfl
    rw [h4] at hle
    omega

private lemma entry_bounds_of_binary_diff {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued) (i : Fin p) (j : Fin q) :
    -1 ≤ (A'.map Int.ofNat - A.map Int.ofNat) i j ∧
      (A'.map Int.ofNat - A.map Int.ofNat) i j ≤ 1 := by
  simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast]
  rcases hA i j with ha | ha <;> rcases hA' i j with ha' | ha' <;> omega

/-- **No diagonal touching in `levelCells` (main diagonal)**: if `A` and `A'` are `{0, 1}`-valued,
`HasNonnegUnitaryDecomp (A' - A) T`, `1 ≤ ℓ`, and `(x, y)` and `(x + 1, y + 1)` both belong to
`levelCells T ℓ`, then at least one of the two shared orthogonal neighbors `(x + 1, y)` or
`(x, y + 1)` also belongs to `levelCells T ℓ`. -/
theorem mem_or_mem_levelCells_of_diag_add_one {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x y : ℤ}
    (h00 : (x, y) ∈ levelCells T ℓ) (h11 : (x + 1, y + 1) ∈ levelCells T ℓ) :
    (x + 1, y) ∈ levelCells T ℓ ∨ (x, y + 1) ∈ levelCells T ℓ := by
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩ := bounds_of_mem_levelCells h00
  obtain ⟨⟨_, hx1⟩, ⟨_, hy1⟩⟩ := bounds_of_mem_levelCells h11
  let i : Fin p := ⟨(x + 1).toNat, by omega⟩
  let j : Fin q := ⟨(y + 1).toNat, by omega⟩
  have hi : (i.1 : ℤ) = x + 1 := by dsimp [i]; omega
  have hj : (j.1 : ℤ) = y + 1 := by dsimp [j]; omega
  have hm := entry_eq_extCoeff_diff hT i j
  dsimp only at hm
  rw [hi, hj, show x + 1 - 1 = x by omega, show y + 1 - 1 = y by omega] at hm
  have hge00 := (mem_levelCells_iff_extCoeff hℓ).mp h00
  have hge11 := (mem_levelCells_iff_extCoeff hℓ).mp h11
  have hlt10 : extCoeff (fun a b ↦ (T a b : ℤ)) (x + 1) y ≤ (ℓ : ℤ) - 1 := by
    have := (mem_levelCells_iff_extCoeff hℓ).not.mp hnone.1; omega
  have hlt01 : extCoeff (fun a b ↦ (T a b : ℤ)) x (y + 1) ≤ (ℓ : ℤ) - 1 := by
    have := (mem_levelCells_iff_extCoeff hℓ).not.mp hnone.2; omega
  have hbnd := entry_bounds_of_binary_diff hA hA' i j
  omega

/-- **No diagonal touching in `levelCells` (anti-diagonal)**: if `A` and `A'` are `{0, 1}`-valued,
`HasNonnegUnitaryDecomp (A' - A) T`, `1 ≤ ℓ`, and `(x + 1, y)` and `(x, y + 1)` both belong to
`levelCells T ℓ`, then at least one of `(x, y)` or `(x + 1, y + 1)` belongs to `levelCells T ℓ`. -/
theorem mem_or_mem_levelCells_of_diag_sub_one {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x y : ℤ}
    (h10 : (x + 1, y) ∈ levelCells T ℓ) (h01 : (x, y + 1) ∈ levelCells T ℓ) :
    (x, y) ∈ levelCells T ℓ ∨ (x + 1, y + 1) ∈ levelCells T ℓ := by
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨⟨_, hx1⟩, ⟨hy0, _⟩⟩ := bounds_of_mem_levelCells h10
  obtain ⟨⟨hx0, _⟩, ⟨_, hy1⟩⟩ := bounds_of_mem_levelCells h01
  let i : Fin p := ⟨(x + 1).toNat, by omega⟩
  let j : Fin q := ⟨(y + 1).toNat, by omega⟩
  have hi : (i.1 : ℤ) = x + 1 := by dsimp [i]; omega
  have hj : (j.1 : ℤ) = y + 1 := by dsimp [j]; omega
  have hm := entry_eq_extCoeff_diff hT i j
  dsimp only at hm
  rw [hi, hj, show x + 1 - 1 = x by omega, show y + 1 - 1 = y by omega] at hm
  have hge10 := (mem_levelCells_iff_extCoeff hℓ).mp h10
  have hge01 := (mem_levelCells_iff_extCoeff hℓ).mp h01
  have hlt00 : extCoeff (fun a b ↦ (T a b : ℤ)) x y ≤ (ℓ : ℤ) - 1 := by
    have := (mem_levelCells_iff_extCoeff hℓ).not.mp hnone.1; omega
  have hlt11 : extCoeff (fun a b ↦ (T a b : ℤ)) (x + 1) (y + 1) ≤ (ℓ : ℤ) - 1 := by
    have := (mem_levelCells_iff_extCoeff hℓ).not.mp hnone.2; omega
  have hbnd := entry_bounds_of_binary_diff hA hA' i j
  omega

/-- Distinct connected components (polyominoes) of `levelCells T ℓ` cannot touch at a corner or
along an edge: any two cells `u, v ∈ levelCells T ℓ` with `|u.1 - v.1| ≤ 1` and `|u.2 - v.2| ≤ 1`
lie in the same connected component of `polyominoGraph (levelCells T ℓ)`. -/
theorem not_corner_touching_connectedComponents_levelCells {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u v : levelCells T ℓ)
    (hx : (u.1.1 - v.1.1).natAbs ≤ 1) (hy : (u.1.2 - v.1.2).natAbs ≤ 1) :
    (polyominoGraph (levelCells T ℓ)).connectedComponentMk u =
      (polyominoGraph (levelCells T ℓ)).connectedComponentMk v := by
  rw [SimpleGraph.ConnectedComponent.eq]
  rcases u with ⟨⟨x₁, y₁⟩, hu⟩
  rcases v with ⟨⟨x₂, y₂⟩, hv⟩
  dsimp only at hx hy
  by_cases heq : (x₁, y₁) = (x₂, y₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact SimpleGraph.Reachable.rfl
  · by_cases hadj : (x₁ - x₂).natAbs + (y₁ - y₂).natAbs = 1
    · exact SimpleGraph.Adj.reachable (polyominoGraph_adj.mpr (gridGraphZ2_adj.mpr hadj))
    · have hdiag : (x₁ - x₂).natAbs = 1 ∧ (y₁ - y₂).natAbs = 1 := by
        have hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂ := by
          by_contra hc; rw [not_or, not_ne_iff, not_ne_iff] at hc; exact heq (Prod.ext hc.1 hc.2)
        omega
      have hbridge : ∀ {a b : ℤ} (h00 : (a, b) ∈ levelCells T ℓ)
          (h11 : (a + 1, b + 1) ∈ levelCells T ℓ),
          (polyominoGraph (levelCells T ℓ)).Reachable ⟨(a, b), h00⟩ ⟨(a + 1, b + 1), h11⟩ := by
        intro a b h00 h11
        rcases mem_or_mem_levelCells_of_diag_add_one hA hA' hT hℓ h00 h11 with h10 | h01
        · have hadj1 : (polyominoGraph (levelCells T ℓ)).Adj ⟨(a, b), h00⟩ ⟨(a + 1, b), h10⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          have hadj2 : (polyominoGraph (levelCells T ℓ)).Adj
              ⟨(a + 1, b), h10⟩ ⟨(a + 1, b + 1), h11⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          exact hadj1.reachable.trans hadj2.reachable
        · have hadj1 : (polyominoGraph (levelCells T ℓ)).Adj ⟨(a, b), h00⟩ ⟨(a, b + 1), h01⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          have hadj2 : (polyominoGraph (levelCells T ℓ)).Adj
              ⟨(a, b + 1), h01⟩ ⟨(a + 1, b + 1), h11⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          exact hadj1.reachable.trans hadj2.reachable
      have hbridge_anti : ∀ {a b : ℤ} (h10 : (a + 1, b) ∈ levelCells T ℓ)
          (h01 : (a, b + 1) ∈ levelCells T ℓ),
          (polyominoGraph (levelCells T ℓ)).Reachable ⟨(a + 1, b), h10⟩ ⟨(a, b + 1), h01⟩ := by
        intro a b h10 h01
        rcases mem_or_mem_levelCells_of_diag_sub_one hA hA' hT hℓ h10 h01 with h00 | h11
        · have hadj1 : (polyominoGraph (levelCells T ℓ)).Adj ⟨(a + 1, b), h10⟩ ⟨(a, b), h00⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          have hadj2 : (polyominoGraph (levelCells T ℓ)).Adj ⟨(a, b), h00⟩ ⟨(a, b + 1), h01⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          exact hadj1.reachable.trans hadj2.reachable
        · have hadj1 : (polyominoGraph (levelCells T ℓ)).Adj
              ⟨(a + 1, b), h10⟩ ⟨(a + 1, b + 1), h11⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          have hadj2 : (polyominoGraph (levelCells T ℓ)).Adj
              ⟨(a + 1, b + 1), h11⟩ ⟨(a, b + 1), h01⟩ :=
            polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp; omega)
          exact hadj1.reachable.trans hadj2.reachable
      rcases (by omega : x₂ = x₁ + 1 ∨ x₁ = x₂ + 1) with rfl | rfl <;>
        rcases (by omega : y₂ = y₁ + 1 ∨ y₁ = y₂ + 1) with rfl | rfl
      · exact hbridge hu hv
      · exact (hbridge_anti hv hu).symm
      · exact hbridge_anti hu hv
      · exact (hbridge hv hu).symm

/-- The finite cell set `componentCells S C` of a connected component `C` of `polyominoGraph S`. -/
noncomputable def componentCells (S : Finset (ℤ × ℤ))
    (C : (polyominoGraph S).ConnectedComponent) : Finset (ℤ × ℤ) :=
  @Finset.map _ _ (Function.Embedding.subtype _)
    (@Finset.filter _ (· ∈ C.supp) (Classical.decPred _) Finset.univ)

lemma mem_componentCells {S : Finset (ℤ × ℤ)}
    {C : (polyominoGraph S).ConnectedComponent} {z : ℤ × ℤ} :
    z ∈ componentCells S C ↔ ∃ hz : z ∈ S, (⟨z, hz⟩ : S) ∈ C.supp := by
  simp only [componentCells, Finset.mem_map, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, hC, heq⟩
    change w = z at heq
    subst heq
    exact ⟨hw, hC⟩
  · rintro ⟨hz, hC⟩
    exact ⟨z, hz, hC, rfl⟩

lemma componentCells_subset (S : Finset (ℤ × ℤ))
    (C : (polyominoGraph S).ConnectedComponent) : componentCells S C ⊆ S :=
  fun _ hz ↦ (mem_componentCells.mp hz).1

/-- Every connected component of `polyominoGraph S` is a connected polyomino. -/
theorem isPolyomino_componentCells (S : Finset (ℤ × ℤ))
    (C : (polyominoGraph S).ConnectedComponent) : IsPolyomino (componentCells S C) := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  have hu₀_mem : u₀.1 ∈ componentCells S C := mem_componentCells.mpr ⟨u₀.2, hu₀⟩
  refine ⟨⟨u₀.1, hu₀_mem⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨u₀.1, hu₀_mem⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨hzS, hzC⟩ := mem_componentCells.mp hz
  have hreach : (polyominoGraph S).Reachable u₀ ⟨z, hzS⟩ :=
    SimpleGraph.ConnectedComponent.exact (hu₀.trans hzC.symm)
  obtain ⟨w⟩ := hreach
  have hwalk : ∀ {a b : S} (wk : (polyominoGraph S).Walk a b) (ha : a ∈ C.supp)
      (haM : a.1 ∈ componentCells S C) (hbM : b.1 ∈ componentCells S C),
      (polyominoGraph (componentCells S C)).Reachable ⟨a.1, haM⟩ ⟨b.1, hbM⟩ := by
    intro a b wk
    induction wk with
    | nil => intros; exact SimpleGraph.Reachable.rfl
    | @cons x y _ hxy _ ih =>
      intro hxC hxM hbM
      have hyC : y ∈ C.supp := C.mem_supp_of_adj_mem_supp hxC hxy
      have hyM : y.1 ∈ componentCells S C := mem_componentCells.mpr ⟨y.2, hyC⟩
      have hadjM : (polyominoGraph (componentCells S C)).Adj ⟨x.1, hxM⟩ ⟨y.1, hyM⟩ :=
        polyominoGraph_adj.mpr (polyominoGraph_adj.mp hxy)
      exact hadjM.reachable.trans (ih hyC hyM hbM)
  exact hwalk w hu₀ hu₀_mem hz

/-- Condition (ii) of the oriented reachability theorem and conjecture: for every level `ℓ ≥ 1`,
every connected component of `levelCells T ℓ` is a simply connected polyomino. -/
def IsLevelSimplyConnected (T : Fin (p - 1) → Fin (q - 1) → ℕ) : Prop :=
  ∀ (ℓ : ℕ), 1 ≤ ℓ →
    ∀ C : (polyominoGraph (levelCells T ℓ)).ConnectedComponent,
      IsSimplyConnectedPolyomino (componentCells (levelCells T ℓ) C)

lemma isLevelSimplyConnected_def (T : Fin (p - 1) → Fin (q - 1) → ℕ) :
    IsLevelSimplyConnected T ↔
      ∀ (ℓ : ℕ), 1 ≤ ℓ →
        ∀ C : (polyominoGraph (levelCells T ℓ)).ConnectedComponent,
          IsSimplyConnectedPolyomino (componentCells (levelCells T ℓ) C) := Iff.rfl

@[simp, grind =] lemma isLevelSimplyConnected_iff {T : Fin (p - 1) → Fin (q - 1) → ℕ} :
    IsLevelSimplyConnected T ↔
      ∀ (ℓ : ℕ), 1 ≤ ℓ →
        ∀ C : (polyominoGraph (levelCells T ℓ)).ConnectedComponent,
          IsSimplyConnectedPolyomino (componentCells (levelCells T ℓ) C) := Iff.rfl

/-- Condition (iii) of the oriented reachability theorem: coefficients in orthogonally or diagonally
adjacent grid cells differ by at most `1` (`|a' - a| ≤ 1 ∧ |b' - b| ≤ 1 → |T a' b' - T a b| ≤ 1`).
-/
def IsChebyshevLipschitz (T : Fin (p - 1) → Fin (q - 1) → ℕ) : Prop :=
  ∀ a a' : Fin (p - 1), ∀ b b' : Fin (q - 1),
    ((a' : ℤ) - (a : ℤ)).natAbs ≤ 1 → ((b' : ℤ) - (b : ℤ)).natAbs ≤ 1 →
      ((T a' b' : ℤ) - (T a b : ℤ)).natAbs ≤ 1

lemma isChebyshevLipschitz_def (T : Fin (p - 1) → Fin (q - 1) → ℕ) :
    IsChebyshevLipschitz T ↔
      ∀ a a' : Fin (p - 1), ∀ b b' : Fin (q - 1),
        ((a' : ℤ) - (a : ℤ)).natAbs ≤ 1 → ((b' : ℤ) - (b : ℤ)).natAbs ≤ 1 →
          ((T a' b' : ℤ) - (T a b : ℤ)).natAbs ≤ 1 := Iff.rfl

@[simp, grind =] lemma isChebyshevLipschitz_iff {T : Fin (p - 1) → Fin (q - 1) → ℕ} :
    IsChebyshevLipschitz T ↔
      ∀ a a' : Fin (p - 1), ∀ b b' : Fin (q - 1),
        ((a' : ℤ) - (a : ℤ)).natAbs ≤ 1 → ((b' : ℤ) - (b : ℤ)).natAbs ≤ 1 →
          ((T a' b' : ℤ) - (T a b : ℤ)).natAbs ≤ 1 := Iff.rfl

end LevelPolyominoes

end Papers.arxiv_2212_07706
