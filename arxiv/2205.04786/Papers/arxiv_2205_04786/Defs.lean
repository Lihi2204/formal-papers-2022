module

/- Source paper attribution (adapted work):
   Adapted from: Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   "Large subsets of Euclidean space avoiding infinite arithmetic progressions",
   arXiv:2205.04786 (2023-04-19), https://arxiv.org/abs/2205.04786,
   Proc. Amer. Math. Soc. (2023), https://doi.org/10.1090/proc/16404.
   Copyright (c) 2023 Laurestine Bradford, Hannah Kohut, and Yuveshen Mooroogen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Core Definitions for Progression-Avoiding Sets in Euclidean Space

Core definitions and membership characterizations for Bradford, Kohut, and Mooroogen,
*Large subsets of Euclidean space avoiding infinite arithmetic progressions* (`arXiv:2205.04786`).
-/

@[expose] public section

namespace Papers.arxiv_2205_04786

open MeasureTheory

section ArithProg

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- One-sided infinite arithmetic progression $\{x + n \Delta : n \in \mathbb{N}\}$ in `E`. -/
def infArithProg (x Δ : E) : Set E :=
  {y | ∃ n : ℕ, y = x + (n : ℝ) • Δ}

theorem infArithProg_def (x Δ : E) :
    infArithProg x Δ = {y | ∃ n : ℕ, y = x + (n : ℝ) • Δ} := rfl

@[simp, grind =]
theorem mem_infArithProg_iff {x Δ y : E} :
    y ∈ infArithProg x Δ ↔ ∃ n : ℕ, y = x + (n : ℝ) • Δ := Iff.rfl

theorem mem_infArithProg_real_iff {x Δ y : ℝ} :
    y ∈ infArithProg x Δ ↔ ∃ n : ℕ, y = x + (n : ℝ) * Δ := by
  simp [smul_eq_mul]

theorem infArithProg_subset_iff {x Δ : E} {S : Set E} :
    infArithProg x Δ ⊆ S ↔ ∀ n : ℕ, x + (n : ℝ) • Δ ∈ S := by
  refine ⟨fun h n ↦ h ⟨n, rfl⟩, ?_⟩
  rintro h _ ⟨n, rfl⟩
  exact h n

/-- `S` contains a one-sided infinite arithmetic progression with nonzero gap vector. -/
def ContainsInfArithProg (S : Set E) : Prop :=
  ∃ x ∈ S, ∃ Δ : E, Δ ≠ 0 ∧ infArithProg x Δ ⊆ S

theorem containsInfArithProg_def (S : Set E) :
    ContainsInfArithProg S ↔ ∃ x ∈ S, ∃ Δ : E, Δ ≠ 0 ∧ infArithProg x Δ ⊆ S := Iff.rfl

@[simp]
theorem containsInfArithProg_iff {S : Set E} :
    ContainsInfArithProg S ↔ ∃ x Δ : E, Δ ≠ 0 ∧ ∀ n : ℕ, x + (n : ℝ) • Δ ∈ S := by
  refine ⟨fun ⟨x, _, Δ, hΔ, hsub⟩ ↦ ⟨x, Δ, hΔ, infArithProg_subset_iff.mp hsub⟩, ?_⟩
  rintro ⟨x, Δ, hΔ, hmem⟩
  exact ⟨x, by simpa using hmem 0, Δ, hΔ, infArithProg_subset_iff.mpr hmem⟩

end ArithProg
section TwoSidedArithProg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two-sided infinite arithmetic progression $\{x + k \Delta : k \in \mathbb{Z}\}$ in `E`. -/
def twoSidedArithProg (x Δ : E) : Set E :=
  {y | ∃ k : ℤ, y = x + (k : ℝ) • Δ}

theorem twoSidedArithProg_def (x Δ : E) :
    twoSidedArithProg x Δ = {y | ∃ k : ℤ, y = x + (k : ℝ) • Δ} := rfl

@[simp, grind =]
theorem mem_twoSidedArithProg_iff {x Δ y : E} :
    y ∈ twoSidedArithProg x Δ ↔ ∃ k : ℤ, y = x + (k : ℝ) • Δ := Iff.rfl

theorem mem_twoSidedArithProg_real_iff {x Δ y : ℝ} :
    y ∈ twoSidedArithProg x Δ ↔ ∃ k : ℤ, y = x + (k : ℝ) * Δ := by
  simp [smul_eq_mul]

theorem twoSidedArithProg_subset_iff {x Δ : E} {S : Set E} :
    twoSidedArithProg x Δ ⊆ S ↔ ∀ k : ℤ, x + (k : ℝ) • Δ ∈ S := by
  refine ⟨fun h k ↦ h ⟨k, rfl⟩, ?_⟩
  rintro h _ ⟨k, rfl⟩
  exact h k

end TwoSidedArithProg

section RealPredicates

/-- `S : Set ℝ` contains an infinite arithmetic progression with strictly positive gap. -/
def ContainsPosGapArithProg (S : Set ℝ) : Prop :=
  ∃ x ∈ S, ∃ Δ : ℝ, 0 < Δ ∧ infArithProg x Δ ⊆ S

theorem containsPosGapArithProg_def (S : Set ℝ) :
    ContainsPosGapArithProg S ↔ ∃ x ∈ S, ∃ Δ : ℝ, 0 < Δ ∧ infArithProg x Δ ⊆ S := Iff.rfl

@[simp]
theorem containsPosGapArithProg_iff {S : Set ℝ} :
    ContainsPosGapArithProg S ↔ ∃ x Δ : ℝ, 0 < Δ ∧ ∀ n : ℕ, x + (n : ℝ) * Δ ∈ S := by
  refine ⟨fun ⟨x, _, Δ, hΔ, hsub⟩ ↦ ⟨x, Δ, hΔ, fun n ↦ ?_⟩, ?_⟩
  · simpa [smul_eq_mul] using infArithProg_subset_iff.mp hsub n
  · rintro ⟨x, Δ, hΔ, hmem⟩
    refine ⟨x, by simpa using hmem 0, Δ, hΔ, infArithProg_subset_iff.mpr fun n ↦ ?_⟩
    simpa [smul_eq_mul] using hmem n

/-- `S : Set ℝ` contains an infinite arithmetic progression with irrational gap. -/
def ContainsIrrationalGapArithProg (S : Set ℝ) : Prop :=
  ∃ x ∈ S, ∃ Δ : ℝ, Irrational Δ ∧ infArithProg x Δ ⊆ S

theorem containsIrrationalGapArithProg_def (S : Set ℝ) :
    ContainsIrrationalGapArithProg S ↔ ∃ x ∈ S, ∃ Δ : ℝ, Irrational Δ ∧ infArithProg x Δ ⊆ S :=
  Iff.rfl

@[simp]
theorem containsIrrationalGapArithProg_iff {S : Set ℝ} :
    ContainsIrrationalGapArithProg S ↔
      ∃ x Δ : ℝ, Irrational Δ ∧ ∀ n : ℕ, x + (n : ℝ) * Δ ∈ S := by
  refine ⟨fun ⟨x, _, Δ, hΔ, hsub⟩ ↦ ⟨x, Δ, hΔ, fun n ↦ ?_⟩, ?_⟩
  · simpa [smul_eq_mul] using infArithProg_subset_iff.mp hsub n
  · rintro ⟨x, Δ, hΔ, hmem⟩
    refine ⟨x, by simpa using hmem 0, Δ, hΔ, infArithProg_subset_iff.mpr fun n ↦ ?_⟩
    simpa [smul_eq_mul] using hmem n

/-- `I : Set ℝ` is a unit-length interval if `(a, a + 1) ⊆ I ⊆ [a, a + 1]` for some `a : ℝ`. -/
def IsUnitInterval (I : Set ℝ) : Prop :=
  ∃ a : ℝ, Set.Ioo a (a + 1) ⊆ I ∧ I ⊆ Set.Icc a (a + 1)

theorem isUnitInterval_def (I : Set ℝ) :
    IsUnitInterval I ↔ ∃ a : ℝ, Set.Ioo a (a + 1) ⊆ I ∧ I ⊆ Set.Icc a (a + 1) := Iff.rfl

/-- `Q` is an axis-parallel unit cube in `EuclideanSpace ℝ (Fin n)`. -/
def IsAxisUnitCube {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ I : Fin n → Set ℝ, (∀ i, IsUnitInterval (I i)) ∧
    Q = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i}

theorem isAxisUnitCube_def {n : ℕ} (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsAxisUnitCube Q ↔
      ∃ I : Fin n → Set ℝ, (∀ i, IsUnitInterval (I i)) ∧
        Q = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ I i} := Iff.rfl

/-- Chlebík's uniform local finiteness on `ℝ`: `⨆ u : ℝ, (X ∩ [u, u + 1]).encard < ⊤`. -/
def IsUniformlyLocallyFiniteReal (X : Set ℝ) : Prop :=
  (⨆ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard) < ⊤

theorem isUniformlyLocallyFiniteReal_def (X : Set ℝ) :
    IsUniformlyLocallyFiniteReal X ↔
      (⨆ u : ℝ, (X ∩ Set.Icc u (u + 1)).encard) < ⊤ := Iff.rfl

end RealPredicates

section ConstructionDefs

/-- Subinterval $Q_i = [i / N, (i + 1) / N)$ of $[0, 1)$. -/
noncomputable def subintervalQ (N i : ℕ) : Set ℝ :=
  Set.Ico ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ))

theorem subintervalQ_def (N i : ℕ) :
    subintervalQ N i = Set.Ico ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) := rfl

@[simp, grind =]
theorem mem_subintervalQ_iff {N i : ℕ} {t : ℝ} :
    t ∈ subintervalQ N i ↔ (i : ℝ) / (N : ℝ) ≤ t ∧ t < ((i : ℝ) + 1) / (N : ℝ) := Iff.rfl

/-- Deleted unit interval $R_i = [0, 1) \setminus Q_i$. -/
noncomputable def deletedUnitInterval (N i : ℕ) : Set ℝ :=
  Set.Ico (0 : ℝ) 1 \ subintervalQ N i

theorem deletedUnitInterval_def (N i : ℕ) :
    deletedUnitInterval N i = Set.Ico (0 : ℝ) 1 \ subintervalQ N i := rfl

@[simp, grind =]
theorem mem_deletedUnitInterval_iff {N i : ℕ} {t : ℝ} :
    t ∈ deletedUnitInterval N i ↔ t ∈ Set.Ico (0 : ℝ) 1 ∧ t ∉ subintervalQ N i := Iff.rfl

/-- Block endpoint sequence $\beta_k = \sum_{j = 0}^{k - 1} (N + 1)^j$. -/
def blockEnd (N k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (N + 1) ^ j

theorem blockEnd_def (N k : ℕ) :
    blockEnd N k = ∑ j ∈ Finset.range k, (N + 1) ^ j := rfl

@[simp]
theorem blockEnd_zero (N : ℕ) : blockEnd N 0 = 0 := by
  simp [blockEnd]

theorem blockEnd_succ (N k : ℕ) : blockEnd N (k + 1) = blockEnd N k + (N + 1) ^ k := by
  simp [blockEnd, Finset.sum_range_succ]

theorem lt_blockEnd_succ (N m : ℕ) : m < blockEnd N (m + 1) := by
  induction m with
  | zero => simp [blockEnd]
  | succ m ih =>
    rw [blockEnd_succ]
    have hpow : 1 ≤ (N + 1) ^ (m + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    omega

theorem exists_lt_blockEnd_succ (N m : ℕ) : ∃ k : ℕ, m < blockEnd N (k + 1) :=
  ⟨m, lt_blockEnd_succ N m⟩

/-- Unique block index `k` with $\beta_k \le m < \beta_{k+1}$. -/
noncomputable def blockIndex (N m : ℕ) : ℕ :=
  Nat.find (exists_lt_blockEnd_succ N m)

theorem blockIndex_def (N m : ℕ) :
    blockIndex N m = Nat.find (exists_lt_blockEnd_succ N m) := rfl

/-- Piece $S_m \subseteq [m, m + 1)$ of the progression-avoiding set $S(N)$. -/
noncomputable def avoidPiece (N : ℕ) (m : ℤ) : Set ℝ :=
  ((m : ℝ) + ·) '' deletedUnitInterval N (blockIndex N m.natAbs % N)

theorem avoidPiece_def (N : ℕ) (m : ℤ) :
    avoidPiece N m = ((m : ℝ) + ·) '' deletedUnitInterval N (blockIndex N m.natAbs % N) := rfl

@[simp]
theorem mem_avoidPiece_iff {N : ℕ} {m : ℤ} {x : ℝ} :
    x ∈ avoidPiece N m ↔ x - (m : ℝ) ∈ deletedUnitInterval N (blockIndex N m.natAbs % N) := by
  refine ⟨?_, fun hx ↦ ⟨x - (m : ℝ), hx, by ring⟩⟩
  rintro ⟨t, ht, rfl⟩
  simpa [add_sub_cancel_left] using ht

/-- Progression-avoiding set $S(N) = \bigcup_{m \in \mathbb{Z}} S_m \subseteq \mathbb{R}$. -/
noncomputable def avoidSet (N : ℕ) : Set ℝ :=
  ⋃ m : ℤ, avoidPiece N m

theorem avoidSet_def (N : ℕ) : avoidSet N = ⋃ m : ℤ, avoidPiece N m := rfl

@[simp]
theorem mem_avoidSet_iff {N : ℕ} {x : ℝ} :
    x ∈ avoidSet N ↔ ∃ m : ℤ, x ∈ avoidPiece N m := Set.mem_iUnion

/-- Introductory example $\bigcup_{n \in \mathbb{N}} [n^2, n^2 + 1]$. -/
def sqIntervalUnion : Set ℝ :=
  ⋃ n : ℕ, Set.Icc ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1)

theorem sqIntervalUnion_def :
    sqIntervalUnion = ⋃ n : ℕ, Set.Icc ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + 1) := rfl

@[simp]
theorem mem_sqIntervalUnion_iff {x : ℝ} :
    x ∈ sqIntervalUnion ↔ ∃ n : ℕ, (n : ℝ) ^ 2 ≤ x ∧ x ≤ (n : ℝ) ^ 2 + 1 := by
  simp [sqIntervalUnion]

end ConstructionDefs

end Papers.arxiv_2205_04786
