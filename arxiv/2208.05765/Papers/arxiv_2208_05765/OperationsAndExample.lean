module

public import Papers.arxiv_2208_05765.GradedCIFSubalgebras

/-!
# Sum, Intersection, and Heisenberg Superalgebra Example of CIF Lie Sub-superalgebras

Formalization of Theorems 3.11 and 3.12 (`main.tex:361–493`) and Example 3.4 (`main.tex:219–222`)
of Ameer Jaber, *On Complex Intuitionistic Fuzzy Lie Sub-superalgebras* (`arXiv:2208.05765v2`,
`main.tex`).

## Main declarations

- `IsZ2GradedCIFVectorSubspace.add`, `IsCIFLieSubsuperalgebra.add`, `IsCIFIdeal.add`:
  closure of `ℤ₂`-graded CIF vector subspaces, CIF Lie sub-superalgebras, and CIF ideals under
  the CIF sum `A + B` (Theorem 3.11, `main.tex:361–449`).
- `IsZ2GradedCIFVectorSubspace.inf`, `IsCIFLieSubsuperalgebra.inf`, `IsCIFIdeal.inf`:
  closure of `ℤ₂`-graded CIF vector subspaces, CIF Lie sub-superalgebras, and CIF ideals under
  the CIF intersection `A ⊓ B` (Theorem 3.12, `main.tex:450–493`).
- `HeisenbergSpace`, `heisenbergGrading`, `heisenbergLieSuperalgebra`: the `(2n + 1)`-dimensional
  Heisenberg Lie superalgebra `N = N₀ ⊕ N₁` with `N₀ = ⟨e⟩`, `N₁ = ⟨a₁, …, aₙ, b₁, …, bₙ⟩`,
  and `[aᵢ, bᵢ] = e` (Example 3.4, `main.tex:219–220`).
- `heisenbergExampleCIF`, `heisenbergExampleCIF_isZ2Graded`, `heisenbergExampleCIF_isCIFIdeal`,
  `heisenbergBracket_ne_zero`: explicit nontrivial CIF ideal on `N` verifying joint non-vacuity
  (Example 3.4, `main.tex:221–222`).

## Source correspondence

- `main.tex`: Example 3.4 (`lines 219–222`), Theorem 3.11
  (`lines 361–449`), and Theorem 3.12 (`lines 450–493`).

## Formalization Notes

- In `main.tex:361` and `main.tex:450`, the narrative remarks on pairwise homogeneity
  `IsHomogeneousWith A B` (`main.tex:350`); in the coordinatewise polar lattice `[0, 1] × [0, 1]`,
  `A + B` and `A ⊓ B` are closed under CIF Lie sub-superalgebra and CIF ideal axioms
  unconditionally.
-/

public section

namespace Papers.arxiv_2208_05765

open Superalgebra CIFSet

/-! ### Theorem 3.11: Sum `A + B` of CIF Lie sub-superalgebras and CIF ideals -/

section SumTheorems
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ]

/-- The sum `A + B` of two `ℤ₂`-graded CIF vector subspaces is a `ℤ₂`-graded CIF vector subspace
(`main.tex:365–409`). -/
theorem IsZ2GradedCIFVectorSubspace.add {A B : CIFSet V}
    (hA : IsZ2GradedCIFVectorSubspace K ℒ A) (hB : IsZ2GradedCIFVectorSubspace K ℒ B) :
    IsZ2GradedCIFVectorSubspace K ℒ (A + B) := by
  have hA' := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hA
  have hB' := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hB
  rw [isZ2GradedCIFVectorSubspace_iff]
  refine ⟨hA'.1.add hB'.1, fun x ↦ ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · rw [add_mem_apply, sSup_le_iff]
      rintro u ⟨a, b, rfl, rfl⟩
      calc A.mem a ⊓ B.mem b
          = (A.mem (proj ℒ 0 a) ⊓ A.mem (proj ℒ 1 a)) ⊓
              (B.mem (proj ℒ 0 b) ⊓ B.mem (proj ℒ 1 b)) := by
            rw [← (hA'.2 a).1, ← (hB'.2 b).1]
        _ = (A.mem (proj ℒ 0 a) ⊓ B.mem (proj ℒ 0 b)) ⊓
              (A.mem (proj ℒ 1 a) ⊓ B.mem (proj ℒ 1 b)) := inf_inf_inf_comm _ _ _ _
        _ ≤ (A + B).mem (proj ℒ 0 a + proj ℒ 0 b) ⊓
              (A + B).mem (proj ℒ 1 a + proj ℒ 1 b) :=
            inf_le_inf (le_add_mem A B _ _) (le_add_mem A B _ _)
        _ = (A + B).mem (proj ℒ 0 (a + b)) ⊓ (A + B).mem (proj ℒ 1 (a + b)) := by
            rw [map_add, map_add]
    · rw [add_mem_apply, add_mem_apply]
      refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
      rintro u ⟨m, n, hmn, rfl⟩ v ⟨k, l, hkl, rfl⟩
      have hsum : (m + k) + (n + l) = x := by
        rw [add_add_add_comm, hmn, hkl, proj_zero_add_proj_one]
      calc (A.mem m ⊓ B.mem n) ⊓ (A.mem k ⊓ B.mem l)
          = (A.mem m ⊓ A.mem k) ⊓ (B.mem n ⊓ B.mem l) := inf_inf_inf_comm _ _ _ _
        _ ≤ A.mem (m + k) ⊓ B.mem (n + l) :=
            inf_le_inf (hA'.1.2.1 m k).1 (hB'.1.2.1 n l).1
        _ ≤ (A + B).mem ((m + k) + (n + l)) := le_add_mem A B (m + k) (n + l)
        _ = (A + B).mem x := by rw [hsum]
  · apply le_antisymm
    · rw [add_nonMem_apply, add_nonMem_apply]
      refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
      rintro u ⟨m, n, hmn, rfl⟩ v ⟨k, l, hkl, rfl⟩
      have hsum : (m + k) + (n + l) = x := by
        rw [add_add_add_comm, hmn, hkl, proj_zero_add_proj_one]
      calc (A + B).nonMem x
          = (A + B).nonMem ((m + k) + (n + l)) := by rw [hsum]
        _ ≤ A.nonMem (m + k) ⊔ B.nonMem (n + l) := add_nonMem_le A B (m + k) (n + l)
        _ ≤ (A.nonMem m ⊔ A.nonMem k) ⊔ (B.nonMem n ⊔ B.nonMem l) :=
            sup_le_sup (hA'.1.2.1 m k).2 (hB'.1.2.1 n l).2
        _ = (A.nonMem m ⊔ B.nonMem n) ⊔ (A.nonMem k ⊔ B.nonMem l) := sup_sup_sup_comm _ _ _ _
    · rw [add_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨a, b, rfl, rfl⟩
      calc (A + B).nonMem (proj ℒ 0 (a + b)) ⊔ (A + B).nonMem (proj ℒ 1 (a + b))
          = (A + B).nonMem (proj ℒ 0 a + proj ℒ 0 b) ⊔
              (A + B).nonMem (proj ℒ 1 a + proj ℒ 1 b) := by
            rw [map_add, map_add]
        _ ≤ (A.nonMem (proj ℒ 0 a) ⊔ B.nonMem (proj ℒ 0 b)) ⊔
              (A.nonMem (proj ℒ 1 a) ⊔ B.nonMem (proj ℒ 1 b)) :=
            sup_le_sup (add_nonMem_le A B _ _) (add_nonMem_le A B _ _)
        _ = (A.nonMem (proj ℒ 0 a) ⊔ A.nonMem (proj ℒ 1 a)) ⊔
              (B.nonMem (proj ℒ 0 b) ⊔ B.nonMem (proj ℒ 1 b)) := sup_sup_sup_comm _ _ _ _
        _ = A.nonMem a ⊔ B.nonMem b := by rw [← (hA'.2 a).2, ← (hB'.2 b).2]

variable [LieSuperalgebra K ℒ]

/-- Theorem 3.11 (`main.tex:361–449`, sub-superalgebra case, repaired): if `A` and `B` are CIF Lie
sub-superalgebras of `(V, ℒ)` whose cross-brackets `[a, d]` and `[b, c]` satisfy
`A.mem a ⊓ B.mem d ≤ (A + B).mem [a, d]` and `(A + B).nonMem [a, d] ≤ A.nonMem a ⊔ B.nonMem d`
(and symmetrically for `B, A`), then `A + B` is a CIF Lie sub-superalgebra of `(V, ℒ)`.
(See `not_forall_isCIFLieSubsuperalgebra_add` for a 3-dimensional counterexample when cross-bracket
closure is omitted.) -/
theorem IsCIFLieSubsuperalgebra.add {A B : CIFSet V}
    (hA : IsCIFLieSubsuperalgebra K ℒ A) (hB : IsCIFLieSubsuperalgebra K ℒ B)
    (hAB_mem : ∀ a d : V, A.mem a ⊓ B.mem d ≤ (A + B).mem (LieSuperalgebra.bracket ℒ a d))
    (hAB_nonMem : ∀ a d : V,
      (A + B).nonMem (LieSuperalgebra.bracket ℒ a d) ≤ A.nonMem a ⊔ B.nonMem d)
    (hBA_mem : ∀ b c : V, B.mem b ⊓ A.mem c ≤ (A + B).mem (LieSuperalgebra.bracket ℒ b c))
    (hBA_nonMem : ∀ b c : V,
      (A + B).nonMem (LieSuperalgebra.bracket ℒ b c) ≤ B.nonMem b ⊔ A.nonMem c) :
    IsCIFLieSubsuperalgebra K ℒ (A + B) := by
  refine ⟨hA.1.add K ℒ hB.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · rw [add_mem_apply, add_mem_apply]
    refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
    rintro u ⟨a, b, rfl, rfl⟩ v ⟨c, d, rfl, rfl⟩
    have hbr : LieSuperalgebra.bracket ℒ (a + b) (c + d) =
        (LieSuperalgebra.bracket ℒ a c + LieSuperalgebra.bracket ℒ b d) +
          (LieSuperalgebra.bracket ℒ a d + LieSuperalgebra.bracket ℒ b c) := by
      simp only [map_add, LinearMap.add_apply]; abel
    have h1 : (A.mem a ⊓ B.mem b) ⊓ (A.mem c ⊓ B.mem d) ≤
        (A + B).mem (LieSuperalgebra.bracket ℒ a c + LieSuperalgebra.bracket ℒ b d) := by
      calc (A.mem a ⊓ B.mem b) ⊓ (A.mem c ⊓ B.mem d)
          = (A.mem a ⊓ A.mem c) ⊓ (B.mem b ⊓ B.mem d) := inf_inf_inf_comm _ _ _ _
        _ ≤ A.mem (LieSuperalgebra.bracket ℒ a c) ⊓ B.mem (LieSuperalgebra.bracket ℒ b d) :=
            inf_le_inf (hA.2 a c).1 (hB.2 b d).1
        _ ≤ (A + B).mem (LieSuperalgebra.bracket ℒ a c + LieSuperalgebra.bracket ℒ b d) :=
            le_add_mem A B _ _
    have h2 : (A.mem a ⊓ B.mem b) ⊓ (A.mem c ⊓ B.mem d) ≤
        (A + B).mem (LieSuperalgebra.bracket ℒ a d + LieSuperalgebra.bracket ℒ b c) := by
      have had : (A.mem a ⊓ B.mem b) ⊓ (A.mem c ⊓ B.mem d) ≤
          (A + B).mem (LieSuperalgebra.bracket ℒ a d) :=
        (inf_le_inf inf_le_left inf_le_right).trans (hAB_mem a d)
      have hbc : (A.mem a ⊓ B.mem b) ⊓ (A.mem c ⊓ B.mem d) ≤
          (A + B).mem (LieSuperalgebra.bracket ℒ b c) :=
        (inf_le_inf inf_le_right inf_le_left).trans (hBA_mem b c)
      exact (le_inf had hbc).trans ((hA.1.1.add hB.1.1).2.1 _ _).1
    rw [hbr]
    exact (le_inf h1 h2).trans ((hA.1.1.add hB.1.1).2.1 _ _).1
  · rw [add_nonMem_apply, add_nonMem_apply]
    refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
    rintro u ⟨a, b, rfl, rfl⟩ v ⟨c, d, rfl, rfl⟩
    have hbr : LieSuperalgebra.bracket ℒ (a + b) (c + d) =
        (LieSuperalgebra.bracket ℒ a c + LieSuperalgebra.bracket ℒ b d) +
          (LieSuperalgebra.bracket ℒ a d + LieSuperalgebra.bracket ℒ b c) := by
      simp only [map_add, LinearMap.add_apply]; abel
    have h1 : (A + B).nonMem (LieSuperalgebra.bracket ℒ a c + LieSuperalgebra.bracket ℒ b d) ≤
        (A.nonMem a ⊔ B.nonMem b) ⊔ (A.nonMem c ⊔ B.nonMem d) := by
      calc (A + B).nonMem (LieSuperalgebra.bracket ℒ a c + LieSuperalgebra.bracket ℒ b d)
          ≤ A.nonMem (LieSuperalgebra.bracket ℒ a c) ⊔ B.nonMem (LieSuperalgebra.bracket ℒ b d) :=
            add_nonMem_le A B _ _
        _ ≤ (A.nonMem a ⊔ A.nonMem c) ⊔ (B.nonMem b ⊔ B.nonMem d) :=
            sup_le_sup (hA.2 a c).2 (hB.2 b d).2
        _ = (A.nonMem a ⊔ B.nonMem b) ⊔ (A.nonMem c ⊔ B.nonMem d) := sup_sup_sup_comm _ _ _ _
    have h2 : (A + B).nonMem (LieSuperalgebra.bracket ℒ a d + LieSuperalgebra.bracket ℒ b c) ≤
        (A.nonMem a ⊔ B.nonMem b) ⊔ (A.nonMem c ⊔ B.nonMem d) := by
      have had : (A + B).nonMem (LieSuperalgebra.bracket ℒ a d) ≤
          (A.nonMem a ⊔ B.nonMem b) ⊔ (A.nonMem c ⊔ B.nonMem d) :=
        (hAB_nonMem a d).trans (sup_le_sup le_sup_left le_sup_right)
      have hbc : (A + B).nonMem (LieSuperalgebra.bracket ℒ b c) ≤
          (A.nonMem a ⊔ B.nonMem b) ⊔ (A.nonMem c ⊔ B.nonMem d) :=
        (hBA_nonMem b c).trans (sup_le_sup le_sup_right le_sup_left)
      exact ((hA.1.1.add hB.1.1).2.1 _ _).2.trans (sup_le had hbc)
    rw [hbr]
    exact ((hA.1.1.add hB.1.1).2.1 _ _).2.trans (sup_le h1 h2)

/-- Theorem 3.11 (`main.tex:361–449`, ideal case): if `A` and `B` are CIF ideals of `(V, ℒ)`,
then so is `A + B`. -/
theorem IsCIFIdeal.add {A B : CIFSet V}
    (hA : IsCIFIdeal K ℒ A) (hB : IsCIFIdeal K ℒ B) : IsCIFIdeal K ℒ (A + B) := by
  refine ⟨hA.1.add K ℒ hB.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · refine sup_le ?_ ?_
    · rw [add_mem_apply, sSup_le_iff]
      rintro u ⟨a, b, rfl, rfl⟩
      calc A.mem a ⊓ B.mem b
          ≤ A.mem (LieSuperalgebra.bracket ℒ a y) ⊓ B.mem (LieSuperalgebra.bracket ℒ b y) :=
            inf_le_inf (le_sup_left.trans (hA.2 a y).1) (le_sup_left.trans (hB.2 b y).1)
        _ ≤ (A + B).mem (LieSuperalgebra.bracket ℒ a y + LieSuperalgebra.bracket ℒ b y) :=
            le_add_mem A B _ _
        _ = (A + B).mem (LieSuperalgebra.bracket ℒ (a + b) y) := by
            rw [map_add, LinearMap.add_apply]
    · rw [add_mem_apply, sSup_le_iff]
      rintro u ⟨a, b, rfl, rfl⟩
      calc A.mem a ⊓ B.mem b
          ≤ A.mem (LieSuperalgebra.bracket ℒ x a) ⊓ B.mem (LieSuperalgebra.bracket ℒ x b) :=
            inf_le_inf (le_sup_right.trans (hA.2 x a).1) (le_sup_right.trans (hB.2 x b).1)
        _ ≤ (A + B).mem (LieSuperalgebra.bracket ℒ x a + LieSuperalgebra.bracket ℒ x b) :=
            le_add_mem A B _ _
        _ = (A + B).mem (LieSuperalgebra.bracket ℒ x (a + b)) := by rw [map_add]
  · refine le_inf ?_ ?_
    · rw [add_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨a, b, rfl, rfl⟩
      calc (A + B).nonMem (LieSuperalgebra.bracket ℒ (a + b) y)
          = (A + B).nonMem (LieSuperalgebra.bracket ℒ a y + LieSuperalgebra.bracket ℒ b y) := by
            rw [map_add, LinearMap.add_apply]
        _ ≤ A.nonMem (LieSuperalgebra.bracket ℒ a y) ⊔ B.nonMem (LieSuperalgebra.bracket ℒ b y) :=
            add_nonMem_le A B _ _
        _ ≤ A.nonMem a ⊔ B.nonMem b :=
            sup_le_sup ((hA.2 a y).2.trans inf_le_left) ((hB.2 b y).2.trans inf_le_left)
    · rw [add_nonMem_apply]
      refine le_sInf ?_
      rintro u ⟨a, b, rfl, rfl⟩
      calc (A + B).nonMem (LieSuperalgebra.bracket ℒ x (a + b))
          = (A + B).nonMem (LieSuperalgebra.bracket ℒ x a + LieSuperalgebra.bracket ℒ x b) := by
            rw [map_add]
        _ ≤ A.nonMem (LieSuperalgebra.bracket ℒ x a) ⊔ B.nonMem (LieSuperalgebra.bracket ℒ x b) :=
            add_nonMem_le A B _ _
        _ ≤ A.nonMem a ⊔ B.nonMem b :=
            sup_le_sup ((hA.2 x a).2.trans inf_le_right) ((hB.2 x b).2.trans inf_le_right)

end SumTheorems

/-! ### Theorem 3.12: Intersection `A ⊓ B` of CIF Lie sub-superalgebras and CIF ideals -/

section InfTheorems
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (ℒ : ZMod 2 → Submodule K V) [DirectSum.Decomposition ℒ]

/-- The intersection `A ⊓ B` of two `ℤ₂`-graded CIF vector subspaces is a `ℤ₂`-graded CIF vector
subspace (`main.tex:454–475`). -/
theorem IsZ2GradedCIFVectorSubspace.inf {A B : CIFSet V}
    (hA : IsZ2GradedCIFVectorSubspace K ℒ A) (hB : IsZ2GradedCIFVectorSubspace K ℒ B) :
    IsZ2GradedCIFVectorSubspace K ℒ (A ⊓ B) := by
  have hA' := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hA
  have hB' := (isZ2GradedCIFVectorSubspace_iff ℒ).mp hB
  rw [isZ2GradedCIFVectorSubspace_iff]
  refine ⟨hA'.1.inf hB'.1, fun x ↦ ⟨?_, ?_⟩⟩
  · simp only [inf_mem]
    rw [(hA'.2 x).1, (hB'.2 x).1]
    exact inf_inf_inf_comm _ _ _ _
  · simp only [inf_nonMem]
    rw [(hA'.2 x).2, (hB'.2 x).2]
    exact sup_sup_sup_comm _ _ _ _

variable [LieSuperalgebra K ℒ]

/-- Theorem 3.12 (`main.tex:450–493`, sub-superalgebra case): if `A` and `B` are CIF Lie
sub-superalgebras of `(V, ℒ)`, then so is `A ⊓ B`. -/
theorem IsCIFLieSubsuperalgebra.inf {A B : CIFSet V}
    (hA : IsCIFLieSubsuperalgebra K ℒ A) (hB : IsCIFLieSubsuperalgebra K ℒ B) :
    IsCIFLieSubsuperalgebra K ℒ (A ⊓ B) := by
  refine ⟨hA.1.inf K ℒ hB.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · simp only [inf_mem]
    calc (A.mem x ⊓ B.mem x) ⊓ (A.mem y ⊓ B.mem y)
        = (A.mem x ⊓ A.mem y) ⊓ (B.mem x ⊓ B.mem y) := inf_inf_inf_comm _ _ _ _
      _ ≤ A.mem (LieSuperalgebra.bracket ℒ x y) ⊓ B.mem (LieSuperalgebra.bracket ℒ x y) :=
          inf_le_inf (hA.2 x y).1 (hB.2 x y).1
  · simp only [inf_nonMem]
    calc A.nonMem (LieSuperalgebra.bracket ℒ x y) ⊔ B.nonMem (LieSuperalgebra.bracket ℒ x y)
        ≤ (A.nonMem x ⊔ A.nonMem y) ⊔ (B.nonMem x ⊔ B.nonMem y) :=
          sup_le_sup (hA.2 x y).2 (hB.2 x y).2
      _ = (A.nonMem x ⊔ B.nonMem x) ⊔ (A.nonMem y ⊔ B.nonMem y) := sup_sup_sup_comm _ _ _ _

/-- Theorem 3.12 (`main.tex:450–493`, ideal case): if `A` and `B` are CIF ideals of `(V, ℒ)`,
then so is `A ⊓ B`. -/
theorem IsCIFIdeal.inf {A B : CIFSet V}
    (hA : IsCIFIdeal K ℒ A) (hB : IsCIFIdeal K ℒ B) : IsCIFIdeal K ℒ (A ⊓ B) := by
  refine ⟨hA.1.inf K ℒ hB.1, fun x y ↦ ⟨?_, ?_⟩⟩
  · simp only [inf_mem]
    calc (A.mem x ⊓ B.mem x) ⊔ (A.mem y ⊓ B.mem y)
        ≤ (A.mem x ⊔ A.mem y) ⊓ (B.mem x ⊔ B.mem y) :=
          sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
      _ ≤ A.mem (LieSuperalgebra.bracket ℒ x y) ⊓ B.mem (LieSuperalgebra.bracket ℒ x y) :=
          inf_le_inf (hA.2 x y).1 (hB.2 x y).1
  · simp only [inf_nonMem]
    calc A.nonMem (LieSuperalgebra.bracket ℒ x y) ⊔ B.nonMem (LieSuperalgebra.bracket ℒ x y)
        ≤ (A.nonMem x ⊓ A.nonMem y) ⊔ (B.nonMem x ⊓ B.nonMem y) :=
          sup_le_sup (hA.2 x y).2 (hB.2 x y).2
      _ ≤ (A.nonMem x ⊔ B.nonMem x) ⊓ (A.nonMem y ⊔ B.nonMem y) :=
          sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)

end InfTheorems

/-! ### Example 3.4: `(2n + 1)`-dimensional Heisenberg Lie superalgebra `N` and CIF ideal `A` -/

section HeisenbergExample

/-- Underlying `(2n + 1)`-dimensional `K`-vector space `N = N₀ ⊕ N₁` of the Heisenberg Lie
superalgebra (`main.tex:219–220`), with `N₀ ≅ K` (`e`) and `N₁ ≅ Kⁿ × Kⁿ` (`a₁,…,aₙ, b₁,…,bₙ`). -/
abbrev HeisenbergSpace (K : Type*) (n : ℕ) : Type _ :=
  K × ((Fin n → K) × (Fin n → K))

/-- Even subspace `N₀ = ⟨e⟩` of `HeisenbergSpace K n`. -/
@[expose] def heisenbergEven (K : Type*) (n : ℕ) [Field K] : Submodule K (HeisenbergSpace K n) :=
  LinearMap.ker (LinearMap.snd K K ((Fin n → K) × (Fin n → K)))

/-- Odd subspace `N₁ = ⟨a₁, …, aₙ, b₁, …, bₙ⟩` of `HeisenbergSpace K n`. -/
@[expose] def heisenbergOdd (K : Type*) (n : ℕ) [Field K] : Submodule K (HeisenbergSpace K n) :=
  LinearMap.ker (LinearMap.fst K K ((Fin n → K) × (Fin n → K)))

/-- `heisenbergEven K n` and `heisenbergOdd K n` are complementary submodules. -/
theorem heisenbergIsCompl (K : Type*) (n : ℕ) [Field K] :
    IsCompl (heisenbergEven K n) (heisenbergOdd K n) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro ⟨c, ab⟩ ⟨h0, h1⟩
    rw [Submodule.mem_bot, Prod.mk_eq_zero]
    exact ⟨h1, h0⟩
  · rintro ⟨c, ab⟩ _
    have hsum : (c, (0 : (Fin n → K) × (Fin n → K))) + ((0 : K), ab) = (c, ab) := by ext <;> simp
    rw [← hsum]
    exact Submodule.add_mem_sup
      (show (c, (0 : (Fin n → K) × (Fin n → K))) ∈ heisenbergEven K n by simp [heisenbergEven])
      (show ((0 : K), ab) ∈ heisenbergOdd K n by simp [heisenbergOdd])

/-- The `ℤ₂`-grading `N = N₀ ⊕ N₁` on `HeisenbergSpace K n`. -/
@[expose] def heisenbergGrading (K : Type*) (n : ℕ) [Field K] :
    ZMod 2 → Submodule K (HeisenbergSpace K n) :=
  complGrading (heisenbergEven K n) (heisenbergOdd K n)

/-- Internal `DirectSum.Decomposition` for `heisenbergGrading K n`. -/
@[expose, instance_reducible] noncomputable def heisenbergDecomposition (K : Type*) (n : ℕ)
    [Field K] : DirectSum.Decomposition (heisenbergGrading K n) :=
  decompositionComplGrading (heisenbergIsCompl K n)

/-- Even generator `e ∈ N₀` of `HeisenbergSpace K n` (`main.tex:220`). -/
@[expose] def heisenbergE (K : Type*) (n : ℕ) [Field K] : HeisenbergSpace K n :=
  ((1 : K), (0, 0))

/-- Odd generator `aᵢ ∈ N₁` of `HeisenbergSpace K n` (`main.tex:220`). -/
@[expose] noncomputable def heisenbergA (K : Type*) (n : ℕ) [Field K] (i : Fin n) :
    HeisenbergSpace K n :=
  by classical exact (0, (Pi.single i 1, 0))

/-- Odd generator `bᵢ ∈ N₁` of `HeisenbergSpace K n` (`main.tex:220`). -/
@[expose] noncomputable def heisenbergB (K : Type*) (n : ℕ) [Field K] (i : Fin n) :
    HeisenbergSpace K n :=
  by classical exact (0, (0, Pi.single i 1))

/-- The Lie superalgebra structure on `HeisenbergSpace K n` with `[aᵢ, bᵢ] = e` and all other
brackets zero (`main.tex:220`). -/
@[expose, instance_reducible] noncomputable def heisenbergLieSuperalgebra (K : Type*) (n : ℕ)
    [Field K] :
    let _ := heisenbergDecomposition K n
    LieSuperalgebra K (heisenbergGrading K n) :=
  let _ := heisenbergDecomposition K n
  let br : HeisenbergSpace K n →ₗ[K] HeisenbergSpace K n →ₗ[K] HeisenbergSpace K n :=
    LinearMap.mk₂ K
      (fun x y : HeisenbergSpace K n ↦
        (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0)))
      (fun x₁ x₂ y ↦ Prod.ext (by simp [add_mul, mul_add, Finset.sum_add_distrib]; ring) (by simp))
      (fun r x y ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring) (by simp))
      (fun x y₁ y₂ ↦ Prod.ext (by simp [mul_add, add_mul, Finset.sum_add_distrib]; ring) (by simp))
      (fun r x y ↦ Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring) (by simp))
  { bracket := br
    bracket_mem_grading := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have hx0 : x.2 = 0 := hx
        simp [br, heisenbergGrading, complGrading_zero, heisenbergEven, hx0]
      · have hx0 : x.2 = 0 := hx
        simp [br, heisenbergGrading, complGrading_one, heisenbergOdd, hx0]
      · have hy0 : y.2 = 0 := hy
        simp [br, heisenbergGrading, complGrading_one, heisenbergOdd, hy0]
      · simp [br, heisenbergGrading, complGrading_zero, heisenbergEven,
          show (1 : ZMod 2) + 1 = 0 by decide]
    bracket_skew := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have hx0 : x.2 = 0 := hx
        ext <;> simp [br, hx0]
      · have hx0 : x.2 = 0 := hx
        ext <;> simp [br, hx0]
      · have hy0 : y.2 = 0 := hy
        ext <;> simp [br, hy0]
      · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
        refine Prod.ext ?_ rfl
        simp only [br, LinearMap.mk₂_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
    bracket_jacobi := fun {i j x y} z _ _ ↦ by
      ext <;> simp [br] }

/-- Pointwise formula for the superbracket in `heisenbergLieSuperalgebra K n`. -/
theorem heisenbergBracket_apply (K : Type*) (n : ℕ) [Field K]
    (x y : HeisenbergSpace K n) :
    let _ := heisenbergDecomposition K n
    let _ := heisenbergLieSuperalgebra K n
    LieSuperalgebra.bracket (heisenbergGrading K n) x y =
      (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0)) := by
  dsimp only [heisenbergLieSuperalgebra]
  rfl

/-- Evaluation of `[aᵢ, bⱼ]` in `heisenbergLieSuperalgebra K n`: equals `e` for `i = j` and `0`
otherwise (`main.tex:220`). -/
theorem heisenbergBracket_a_b (K : Type*) (n : ℕ) [Field K] (i j : Fin n) [DecidableEq (Fin n)] :
    let _ := heisenbergDecomposition K n
    let _ := heisenbergLieSuperalgebra K n
    LieSuperalgebra.bracket (heisenbergGrading K n)
      (heisenbergA K n i) (heisenbergB K n j) = if i = j then heisenbergE K n else 0 := by
  classical
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [heisenbergBracket_apply]
    dsimp only [heisenbergA, heisenbergB]
    simp only [Pi.zero_apply, mul_zero, add_zero, Pi.single_apply, mul_ite, mul_one]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp [heisenbergE]
    · simp [hij, Ne.symm hij]
  · rw [heisenbergBracket_apply]
    split_ifs <;> rfl
  · rw [heisenbergBracket_apply]
    split_ifs <;> rfl

/-- Non-abelianness witness: for `n ≥ 1`, `[a₀, b₀] = e ≠ 0` in `heisenbergLieSuperalgebra K n`. -/
theorem heisenbergBracket_ne_zero (K : Type*) (n : ℕ) [Field K] (hn : 0 < n) :
    let _ := heisenbergDecomposition K n
    let _ := heisenbergLieSuperalgebra K n
    LieSuperalgebra.bracket (heisenbergGrading K n)
      (heisenbergA K n ⟨0, hn⟩) (heisenbergB K n ⟨0, hn⟩) ≠ 0 := by
  classical
  dsimp only
  rw [heisenbergBracket_a_b K n ⟨0, hn⟩ ⟨0, hn⟩]
  simp only [↓reduceIte]
  intro h
  have h1 : (1 : K) = 0 := congrArg Prod.fst h
  exact one_ne_zero h1

/-- Constant nonzero membership grade `0.7 e^{i(1.4)π}` on `N₀` (`main.tex:221`). -/
@[expose] noncomputable def heisenbergEvenMemGrade : ComplexFuzzyGrade where
  radius := ⟨7 / 10, by norm_num, by norm_num⟩
  phase := ⟨7 / 10, by norm_num, by norm_num⟩

/-- Constant nonzero non-membership grade `0.2 e^{i(0.4)π}` on `N₀` (`main.tex:221`). -/
@[expose] noncomputable def heisenbergEvenNonMemGrade : ComplexFuzzyGrade where
  radius := ⟨2 / 10, by norm_num, by norm_num⟩
  phase := ⟨2 / 10, by norm_num, by norm_num⟩

/-- Constant nonzero membership grade `0.5 e^{iπ}` on `N₁` (`main.tex:221`). -/
@[expose] noncomputable def heisenbergOddMemGrade : ComplexFuzzyGrade where
  radius := ⟨5 / 10, by norm_num, by norm_num⟩
  phase := ⟨5 / 10, by norm_num, by norm_num⟩

/-- Constant nonzero non-membership grade `0.4 e^{i(0.8)π}` on `N₁` (`main.tex:221`). -/
@[expose] noncomputable def heisenbergOddNonMemGrade : ComplexFuzzyGrade where
  radius := ⟨4 / 10, by norm_num, by norm_num⟩
  phase := ⟨4 / 10, by norm_num, by norm_num⟩

/-- Two-valued CIF set sending `0 ↦ (⊤, ⊥)` and `x ≠ 0 ↦ (g₁, g₂)`. -/
@[expose] noncomputable def twoValuedCIF (W : Type*) [Zero W] (g₁ g₂ : ComplexFuzzyGrade)
    (hg : (g₁.radius : ℝ) + (g₂.radius : ℝ) ≤ 1) : CIFSet W where
  mem x := by classical exact if x = 0 then ⊤ else g₁
  nonMem x := by classical exact if x = 0 then ⊥ else g₂
  radius_add_le_one x := by
    classical
    split_ifs
    · simp
    · exact hg

/-- Every `twoValuedCIF` on a `K`-vector space is a CIF vector subspace. -/
theorem isCIFVectorSubspace_twoValued (K W : Type*) [Field K] [AddCommGroup W] [Module K W]
    (g₁ g₂ : ComplexFuzzyGrade) (hg : (g₁.radius : ℝ) + (g₂.radius : ℝ) ≤ 1) :
    IsCIFVectorSubspace K (twoValuedCIF W g₁ g₂ hg) := by
  classical
  refine ⟨⟨by simp [twoValuedCIF], by simp [twoValuedCIF]⟩,
    fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
  · dsimp only [twoValuedCIF]
    by_cases hxy : x + y = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [hxy, hx, hy]
  · dsimp only [twoValuedCIF]
    by_cases hxy : x + y = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [hxy, hx, hy]
  · dsimp only [twoValuedCIF]
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hαx : α • x = 0 <;> simp [hx, hαx]
  · dsimp only [twoValuedCIF]
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hαx : α • x = 0 <;> simp [hx, hαx]

/-- Even-part CIF set `A₀` on `N₀` in Example 3.4 (`main.tex:221`):
`λ_{A₀}(x) = 0.7 e^{i(1.4)π}` and `ρ_{A₀}(x) = 0.2 e^{i(0.4)π}` for `0 ≠ x ∈ N₀`. -/
@[expose] noncomputable def heisenbergExampleEven (K : Type*) (n : ℕ) [Field K] :
    CIFSet (heisenbergGrading K n 0) :=
  twoValuedCIF (heisenbergGrading K n 0) heisenbergEvenMemGrade heisenbergEvenNonMemGrade
    (by change (7 / 10 : ℝ) + (2 / 10 : ℝ) ≤ 1; norm_num)

/-- Odd-part CIF set `A₁` on `N₁` in Example 3.4 (`main.tex:221`):
`λ_{A₁}(x) = 0.5 e^{iπ}` and `ρ_{A₁}(x) = 0.4 e^{i(0.8)π}` for `0 ≠ x ∈ N₁`. -/
@[expose] noncomputable def heisenbergExampleOdd (K : Type*) (n : ℕ) [Field K] :
    CIFSet (heisenbergGrading K n 1) :=
  twoValuedCIF (heisenbergGrading K n 1) heisenbergOddMemGrade heisenbergOddNonMemGrade
    (by change (5 / 10 : ℝ) + (4 / 10 : ℝ) ≤ 1; norm_num)

/-- `heisenbergExampleEven K n` is a CIF vector subspace of `N₀` (`main.tex:221`). -/
theorem isCIFVectorSubspace_heisenbergExampleEven (K : Type*) (n : ℕ) [Field K] :
    IsCIFVectorSubspace K (heisenbergExampleEven K n) :=
  isCIFVectorSubspace_twoValued K _ _ _ _

/-- `heisenbergExampleOdd K n` is a CIF vector subspace of `N₁` (`main.tex:221`). -/
theorem isCIFVectorSubspace_heisenbergExampleOdd (K : Type*) (n : ℕ) [Field K] :
    IsCIFVectorSubspace K (heisenbergExampleOdd K n) :=
  isCIFVectorSubspace_twoValued K _ _ _ _

/-- The CIF set `A = A₀ ⊕ A₁` on `HeisenbergSpace K n` in Example 3.4 (`main.tex:221`). -/
@[expose] noncomputable def heisenbergExampleCIF (K : Type*) (n : ℕ) [Field K] :
    CIFSet (HeisenbergSpace K n) :=
  let _ := heisenbergDecomposition K n
  cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
    cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)

/-- Example 3.4 (`main.tex:221–222`): `A = A₀ ⊕ A₁` is a `ℤ₂`-graded CIF vector subspace of `N`. -/
theorem heisenbergExampleCIF_isZ2Graded (K : Type*) (n : ℕ) [Field K] :
    let _ := heisenbergDecomposition K n
    IsZ2GradedCIFVectorSubspace K (heisenbergGrading K n) (heisenbergExampleCIF K n) := by
  let _ := heisenbergDecomposition K n
  exact ⟨(isCIFVectorSubspace_cifExtendEven (heisenbergGrading K n)
        (isCIFVectorSubspace_heisenbergExampleEven K n)).add
      (isCIFVectorSubspace_cifExtendOdd (heisenbergGrading K n)
        (isCIFVectorSubspace_heisenbergExampleOdd K n)),
    heisenbergExampleEven K n, heisenbergExampleOdd K n,
    isCIFVectorSubspace_heisenbergExampleEven K n,
    isCIFVectorSubspace_heisenbergExampleOdd K n, rfl⟩

private lemma heisenberg_decompose_one_ne_of_bracket_ne {K : Type*} {n : ℕ} [Field K]
    {x y : HeisenbergSpace K n}
    (hbr : (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i),
      (0 : (Fin n → K) × (Fin n → K))) ≠ 0) :
    let _ := heisenbergDecomposition K n
    DirectSum.decompose (heisenbergGrading K n) x 1 ≠ 0 ∧
      DirectSum.decompose (heisenbergGrading K n) y 1 ≠ 0 := by
  let _ := heisenbergDecomposition K n
  refine ⟨fun hx1 ↦ hbr ?_, fun hy1 ↦ hbr ?_⟩
  · have hx_even : x ∈ heisenbergGrading K n 0 := by
      have hsum := proj_zero_add_proj_one (heisenbergGrading K n) x
      rw [proj_apply, proj_apply, hx1, Submodule.coe_zero, add_zero] at hsum
      rw [← hsum]
      exact (DirectSum.decompose (heisenbergGrading K n) x 0).2
    have hx_snd : x.2 = 0 := hx_even
    ext <;> simp [hx_snd]
  · have hy_even : y ∈ heisenbergGrading K n 0 := by
      have hsum := proj_zero_add_proj_one (heisenbergGrading K n) y
      rw [proj_apply, proj_apply, hy1, Submodule.coe_zero, add_zero] at hsum
      rw [← hsum]
      exact (DirectSum.decompose (heisenbergGrading K n) y 0).2
    have hy_snd : y.2 = 0 := hy_even
    ext <;> simp [hy_snd]

private lemma heisenberg_decompose_bracket {K : Type*} {n : ℕ} [Field K]
    {x y : HeisenbergSpace K n}
    (hbr : (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i),
      (0 : (Fin n → K) × (Fin n → K))) ≠ 0) :
    let _ := heisenbergDecomposition K n
    DirectSum.decompose (heisenbergGrading K n)
      (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0)) 0 ≠ 0 ∧
      DirectSum.decompose (heisenbergGrading K n)
        (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0)) 1 = 0 := by
  let _ := heisenbergDecomposition K n
  let b : HeisenbergSpace K n :=
    (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0))
  have hb_mem0 : b ∈ heisenbergGrading K n 0 := by
    simp [b, heisenbergGrading, complGrading_zero, heisenbergEven]
  have hd1 : DirectSum.decompose (heisenbergGrading K n) b 1 = 0 :=
    Subtype.ext <| by
      rw [← proj_apply, proj_of_mem_ne _ hb_mem0 (by decide), Submodule.coe_zero]
  refine ⟨fun hd0 ↦ hbr ?_, hd1⟩
  have hsum := proj_zero_add_proj_one (heisenbergGrading K n) b
  rw [proj_apply, proj_apply, hd0, hd1, Submodule.coe_zero, Submodule.coe_zero, add_zero] at hsum
  exact hsum.symm

/-- Example 3.4 (`main.tex:222`): `A = A₀ ⊕ A₁` is a CIF ideal (and hence a CIF Lie
sub-superalgebra) of the Heisenberg Lie superalgebra `N`. -/
theorem heisenbergExampleCIF_isCIFIdeal (K : Type*) (n : ℕ) [Field K] :
    let _ := heisenbergDecomposition K n
    let _ := heisenbergLieSuperalgebra K n
    IsCIFIdeal K (heisenbergGrading K n) (heisenbergExampleCIF K n) := by
  classical
  let _ := heisenbergDecomposition K n
  let _ := heisenbergLieSuperalgebra K n
  refine ⟨heisenbergExampleCIF_isZ2Graded K n, fun x y ↦ ⟨?_, ?_⟩⟩
  · by_cases hbr : LieSuperalgebra.bracket (heisenbergGrading K n) x y = 0
    · rw [hbr, (heisenbergExampleCIF_isZ2Graded K n).1.mem_zero]
      exact le_top
    · rw [heisenbergBracket_apply] at hbr ⊢
      obtain ⟨hx1_ne, hy1_ne⟩ := heisenberg_decompose_one_ne_of_bracket_ne hbr
      obtain ⟨hd0_ne, hd1⟩ := heisenberg_decompose_bracket hbr
      have hbr_val : (heisenbergExampleCIF K n).mem
          (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0)) =
          heisenbergEvenMemGrade := by
        change (cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
          cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)).mem _ = _
        rw [cifExtend_add_mem_apply, hd1]
        simp [heisenbergExampleEven, heisenbergExampleOdd, twoValuedCIF, hd0_ne]
      have hodd_le : heisenbergOddMemGrade ≤ heisenbergEvenMemGrade :=
        ⟨by norm_num [heisenbergOddMemGrade, heisenbergEvenMemGrade],
          by norm_num [heisenbergOddMemGrade, heisenbergEvenMemGrade]⟩
      have hx_le : (heisenbergExampleCIF K n).mem x ≤ heisenbergEvenMemGrade := by
        change (cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
          cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)).mem x ≤ _
        rw [cifExtend_add_mem_apply]
        refine inf_le_right.trans ?_
        simpa [heisenbergExampleOdd, twoValuedCIF, hx1_ne] using hodd_le
      have hy_le : (heisenbergExampleCIF K n).mem y ≤ heisenbergEvenMemGrade := by
        change (cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
          cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)).mem y ≤ _
        rw [cifExtend_add_mem_apply]
        refine inf_le_right.trans ?_
        simpa [heisenbergExampleOdd, twoValuedCIF, hy1_ne] using hodd_le
      rw [hbr_val]
      exact sup_le hx_le hy_le
  · by_cases hbr : LieSuperalgebra.bracket (heisenbergGrading K n) x y = 0
    · rw [hbr, (heisenbergExampleCIF_isZ2Graded K n).1.nonMem_zero]
      exact bot_le
    · rw [heisenbergBracket_apply] at hbr ⊢
      obtain ⟨hx1_ne, hy1_ne⟩ := heisenberg_decompose_one_ne_of_bracket_ne hbr
      obtain ⟨hd0_ne, hd1⟩ := heisenberg_decompose_bracket hbr
      have hbr_val : (heisenbergExampleCIF K n).nonMem
          (∑ i : Fin n, (x.2.1 i * y.2.2 i + y.2.1 i * x.2.2 i), (0, 0)) =
          heisenbergEvenNonMemGrade := by
        change (cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
          cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)).nonMem _ = _
        rw [cifExtend_add_nonMem_apply, hd1]
        simp [heisenbergExampleEven, heisenbergExampleOdd, twoValuedCIF, hd0_ne]
      have heven_le : heisenbergEvenNonMemGrade ≤ heisenbergOddNonMemGrade :=
        ⟨by norm_num [heisenbergOddNonMemGrade, heisenbergEvenNonMemGrade],
          by norm_num [heisenbergOddNonMemGrade, heisenbergEvenNonMemGrade]⟩
      have hle_x : heisenbergEvenNonMemGrade ≤ (heisenbergExampleCIF K n).nonMem x := by
        change _ ≤ (cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
          cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)).nonMem x
        rw [cifExtend_add_nonMem_apply]
        refine le_trans ?_ le_sup_right
        simpa [heisenbergExampleOdd, twoValuedCIF, hx1_ne] using heven_le
      have hle_y : heisenbergEvenNonMemGrade ≤ (heisenbergExampleCIF K n).nonMem y := by
        change _ ≤ (cifExtendEven (heisenbergGrading K n) (heisenbergExampleEven K n) +
          cifExtendOdd (heisenbergGrading K n) (heisenbergExampleOdd K n)).nonMem y
        rw [cifExtend_add_nonMem_apply]
        refine le_trans ?_ le_sup_right
        simpa [heisenbergExampleOdd, twoValuedCIF, hy1_ne] using heven_le
      rw [hbr_val]
      exact le_inf hle_x hle_y

end HeisenbergExample

/-! ### Counterexample to the unguarded sum of CIF Lie sub-superalgebras (`main.tex:362, 431`) -/

section SumSubsuperalgebraCounterexample

private def heis3Bracket : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ![0, 0, u 0 * v 1 - u 1 * v 0])
    (fun u₁ u₂ v ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r u v ↦ by ext i; fin_cases i <;> simp; ring)
    (fun u v₁ v₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun r u v ↦ by ext i; fin_cases i <;> simp; ring)

@[instance_reducible] private def heis3LieSuperalgebra :
    LieSuperalgebra ℝ (purelyEvenGrading ℝ (Fin 3 → ℝ)) where
  bracket := heis3Bracket
  bracket_mem_grading := fun {i j _ _} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  bracket_skew := fun {i j u v} hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [koszulSign_zero_left, one_smul]
      ext k; fin_cases k <;> simp [heis3Bracket, LinearMap.mk₂_apply]; ring
    all_goals simp_all
  bracket_jacobi := fun {i j u v} w hx hy ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [koszulSign_zero_left, one_smul]
      ext k; fin_cases k <;> simp [heis3Bracket, LinearMap.mk₂_apply]
    all_goals simp_all

private noncomputable def crispIndicatorCIF (P : (Fin 3 → ℝ) → Prop) : CIFSet (Fin 3 → ℝ) where
  mem u := by classical exact if P u then ⊤ else ⊥
  nonMem u := by classical exact if P u then ⊥ else ⊤
  radius_add_le_one u := by classical split_ifs <;> simp

private lemma crispIndicator_isZ2Graded (S : Submodule ℝ (Fin 3 → ℝ)) :
    IsZ2GradedCIFVectorSubspace ℝ (purelyEvenGrading ℝ (Fin 3 → ℝ))
      (crispIndicatorCIF (· ∈ S)) := by
  classical
  rw [isZ2GradedCIFVectorSubspace_iff]
  refine ⟨⟨⟨by simp [crispIndicatorCIF], by simp [crispIndicatorCIF]⟩,
    fun u v ↦ ⟨?_, ?_⟩, fun α u ↦ ⟨?_, ?_⟩⟩, fun u ↦ ⟨?_, ?_⟩⟩
  · dsimp only [crispIndicatorCIF]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, S.add_mem]
  · dsimp only [crispIndicatorCIF]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, S.add_mem]
  · dsimp only [crispIndicatorCIF]
    by_cases hu : u ∈ S <;> simp [hu, S.smul_mem]
  · dsimp only [crispIndicatorCIF]
    by_cases hu : u ∈ S <;> simp [hu, S.smul_mem]
  · simp [crispIndicatorCIF]
  · simp [crispIndicatorCIF]

/-- Counterexample showing that Theorem 3.11(2) (`main.tex:362, 424–436`) fails without
cross-bracket closure: on the 3-dimensional Heisenberg Lie algebra `ℝ³` (viewed as a purely even
Lie superalgebra), the crisp indicators `A` of `ℝ e₀` and `B` of `ℝ e₁` are CIF Lie
sub-superalgebras, whereas `A + B` is not closed under `[e₀, e₁] = e₂`. -/
theorem not_forall_isCIFLieSubsuperalgebra_add :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (ℒ : ZMod 2 → Submodule ℝ V) (_ : DirectSum.Decomposition ℒ) (_ : LieSuperalgebra ℝ ℒ)
      (A B : CIFSet V),
      IsCIFLieSubsuperalgebra ℝ ℒ A ∧ IsCIFLieSubsuperalgebra ℝ ℒ B ∧
        ¬ IsCIFLieSubsuperalgebra ℝ ℒ (A + B) := by
  classical
  let S₀ : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {u | u 1 = 0 ∧ u 2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun r _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
  let S₁ : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {u | u 0 = 0 ∧ u 2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      smul_mem' := fun r _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
  let A := crispIndicatorCIF (· ∈ S₀)
  let B := crispIndicatorCIF (· ∈ S₁)
  refine ⟨Fin 3 → ℝ, inferInstance, inferInstance, purelyEvenGrading ℝ (Fin 3 → ℝ),
    inferInstance, heis3LieSuperalgebra, A, B, ?_, ?_, ?_⟩
  · refine ⟨crispIndicator_isZ2Graded S₀, fun u v ↦ ⟨?_, ?_⟩⟩
    · dsimp only [A, crispIndicatorCIF]
      by_cases hu : u ∈ S₀ <;> by_cases hv : v ∈ S₀ <;> simp only [hu, hv, ↓reduceIte,
        inf_top_eq, inf_bot_eq, bot_le]
      have hbr0 : (heis3LieSuperalgebra.bracket u v) ∈ S₀ := by
        change (heis3Bracket u v) 1 = 0 ∧ (heis3Bracket u v) 2 = 0
        simp [heis3Bracket, LinearMap.mk₂_apply, hu.1, hv.1]
      split_ifs with hbr
      · exact le_rfl
      · exact absurd hbr0 hbr
    · dsimp only [A, crispIndicatorCIF]
      by_cases hu : u ∈ S₀ <;> by_cases hv : v ∈ S₀ <;> simp only [hu, hv, ↓reduceIte,
        sup_bot_eq, sup_top_eq, le_top]
      have hbr0 : (heis3LieSuperalgebra.bracket u v) ∈ S₀ := by
        change (heis3Bracket u v) 1 = 0 ∧ (heis3Bracket u v) 2 = 0
        simp [heis3Bracket, LinearMap.mk₂_apply, hu.1, hv.1]
      split_ifs with hbr
      · exact le_rfl
      · exact absurd hbr0 hbr
  · refine ⟨crispIndicator_isZ2Graded S₁, fun u v ↦ ⟨?_, ?_⟩⟩
    · dsimp only [B, crispIndicatorCIF]
      by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁ <;> simp only [hu, hv, ↓reduceIte,
        inf_top_eq, inf_bot_eq, bot_le]
      have hbr0 : (heis3LieSuperalgebra.bracket u v) ∈ S₁ := by
        change (heis3Bracket u v) 0 = 0 ∧ (heis3Bracket u v) 2 = 0
        simp [heis3Bracket, LinearMap.mk₂_apply, hu.1, hv.1]
      split_ifs with hbr
      · exact le_rfl
      · exact absurd hbr0 hbr
    · dsimp only [B, crispIndicatorCIF]
      by_cases hu : u ∈ S₁ <;> by_cases hv : v ∈ S₁ <;> simp only [hu, hv, ↓reduceIte,
        sup_bot_eq, sup_top_eq, le_top]
      have hbr0 : (heis3LieSuperalgebra.bracket u v) ∈ S₁ := by
        change (heis3Bracket u v) 0 = 0 ∧ (heis3Bracket u v) 2 = 0
        simp [heis3Bracket, LinearMap.mk₂_apply, hu.1, hv.1]
      split_ifs with hbr
      · exact le_rfl
      · exact absurd hbr0 hbr
  · intro hAB
    let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    let e₁ : Fin 3 → ℝ := ![0, 1, 0]
    have he₀ : (A + B).mem e₀ = ⊤ := by
      apply le_antisymm le_top
      have hA0 : A.mem e₀ = ⊤ := by simp [A, crispIndicatorCIF, S₀, e₀]
      have hB0 : B.mem 0 = ⊤ := by simp [B, crispIndicatorCIF, S₁]
      simpa [hA0, hB0] using le_add_mem A B e₀ 0
    have he₁ : (A + B).mem e₁ = ⊤ := by
      apply le_antisymm le_top
      have hA1 : A.mem 0 = ⊤ := by simp [A, crispIndicatorCIF, S₀]
      have hB1 : B.mem e₁ = ⊤ := by simp [B, crispIndicatorCIF, S₁, e₁]
      simpa [hA1, hB1] using le_add_mem A B 0 e₁
    have hbr_bot : (A + B).mem (heis3LieSuperalgebra.bracket e₀ e₁) = ⊥ := by
      apply le_antisymm _ bot_le
      rw [add_mem_apply, sSup_le_iff]
      rintro z ⟨a, b, hab, rfl⟩
      by_cases ha : a ∈ S₀
      · by_cases hb : b ∈ S₁
        · exfalso
          have h2 := congrFun hab 2
          simp only [Pi.add_apply, ha.2, hb.2, add_zero] at h2
          change 0 = (heis3Bracket e₀ e₁) 2 at h2
          simp [heis3Bracket, LinearMap.mk₂_apply, e₀, e₁] at h2
        · simp [B, crispIndicatorCIF, hb]
      · simp [A, crispIndicatorCIF, ha]
    have hle := (hAB.2 e₀ e₁).1
    rw [he₀, he₁, hbr_bot, inf_top_eq] at hle
    exact not_le_of_gt (show (⊥ : ComplexFuzzyGrade) < ⊤ by
      refine ⟨⟨bot_le, bot_le⟩, fun h ↦ ?_⟩
      have hr : (1 : ℝ) ≤ 0 := Subtype.coe_le_coe.mpr h.1
      linarith) hle

end SumSubsuperalgebraCounterexample

end Papers.arxiv_2208_05765
