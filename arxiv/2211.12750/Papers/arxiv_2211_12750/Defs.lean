module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.ENatENNReal

import PaperLib.Combinatorics.Matroid.BasisExchange
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis Pairs, Symmetric Exchange Sequences, and Weighted Exchange Distance

This module formalizes the foundational definitions, counting identities, optimality theorems, and
conjecture hierarchy from Sections 1–2 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz,
*Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.IsBasisPair`, `Papers.arxiv_2211_12750.IsColoring`,
  `Papers.arxiv_2211_12750.AreCompatible`: disjoint basis pairs, colorings, compatibility,
  partition/cardinality identities, and restriction bridges to `M ↾ (P₁.1 ∪ P₁.2)`.
- `Papers.arxiv_2211_12750.symmExchange`, `Papers.arxiv_2211_12750.IsFeasibleExchange`,
  `Papers.arxiv_2211_12750.IsExchangeSeq`, `Papers.arxiv_2211_12750.isoMapSeq`: single-step and
  iterated feasible symmetric exchanges with reversal, color-swapping, restriction, and isomorphism
  transport.
- `Papers.arxiv_2211_12750.elemUseCount`, `Papers.arxiv_2211_12750.setWeight`,
  `Papers.arxiv_2211_12750.seqWeight`, `Papers.arxiv_2211_12750.exchangeDist`,
  `Papers.arxiv_2211_12750.AreEquivalent`, `Papers.arxiv_2211_12750.weightedExchangeDist`:
  usage parity, `finsum` weight decomposition, rank/symmetric-difference lower bounds, and
  cycle-free minimum attainment.
- `Papers.arxiv_2211_12750.IsStrictlyMonotoneSeq`,
  `Papers.arxiv_2211_12750.isStrictlyMonotoneSeq_iff_elemUseCount`: strictly monotone exchange
  sequences, single-use support characterization, and simultaneous length and weight optimality.
- `Papers.arxiv_2211_12750.WhiteConjecture`, `Papers.arxiv_2211_12750.GabowConjecture`,
  `Papers.arxiv_2211_12750.HamidouneConjecture`,
  `Papers.arxiv_2211_12750.WeightedHamidouneConjecture`: conjecture predicates on a matroid `M`
  and the implications `WeightedHamidouneConjecture → HamidouneConjecture →
  WhiteConjecture ∧ GabowConjecture`.

## Source correspondence

In `weighted.tex`:
- Section 1 (, lines 111–126) and Section 2 (, lines
  158–168): `IsBasisPair`, `IsColoring`, `AreCompatible`, `symmExchange`, `IsFeasibleExchange`,
  `IsExchangeSeq`, `elemUseCount`, `setWeight`, `seqWeight`, `exchangeDist`, `AreEquivalent`,
  `weightedExchangeDist`, `IsStrictlyMonotoneSeq`, `isStrictlyMonotoneSeq_iff_elemUseCount`,
  `WhiteConjecture`, `GabowConjecture`, `HamidouneConjecture`.
- Conjecture 1 (, lines 121–125): `WeightedHamidouneConjecture`,
  `WeightedHamidouneConjecture.hamidouneConjecture`, `HamidouneConjecture.whiteConjecture`,
  `HamidouneConjecture.gabowConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped ENNReal

/-! ### 1. Basis pairs, colorings, compatibility, and restriction -/

section BasisPairs

variable {α : Type*} {M : Matroid α} {P P₁ P₂ P₃ : Set α × Set α}

/-- An ordered pair `P = (R, B)` of disjoint bases of a matroid `M`. -/
def IsBasisPair (M : Matroid α) (P : Set α × Set α) : Prop :=
  M.IsBase P.1 ∧ M.IsBase P.2 ∧ Disjoint P.1 P.2

lemma isBasisPair_def (M : Matroid α) (P : Set α × Set α) :
    IsBasisPair M P = (M.IsBase P.1 ∧ M.IsBase P.2 ∧ Disjoint P.1 P.2) := rfl

@[simp, grind =] lemma isBasisPair_iff :
    IsBasisPair M P ↔ M.IsBase P.1 ∧ M.IsBase P.2 ∧ Disjoint P.1 P.2 := Iff.rfl

lemma IsBasisPair.isBase_fst (h : IsBasisPair M P) : M.IsBase P.1 := h.1
lemma IsBasisPair.isBase_snd (h : IsBasisPair M P) : M.IsBase P.2 := h.2.1
lemma IsBasisPair.disjoint (h : IsBasisPair M P) : Disjoint P.1 P.2 := h.2.2
lemma IsBasisPair.swap (h : IsBasisPair M P) : IsBasisPair M (P.2, P.1) :=
  ⟨h.isBase_snd, h.isBase_fst, h.disjoint.symm⟩
lemma IsBasisPair.subset_ground_fst (h : IsBasisPair M P) : P.1 ⊆ M.E := h.isBase_fst.subset_ground
lemma IsBasisPair.subset_ground_snd (h : IsBasisPair M P) : P.2 ⊆ M.E := h.isBase_snd.subset_ground
lemma IsBasisPair.union_subset_ground (h : IsBasisPair M P) : P.1 ∪ P.2 ⊆ M.E :=
  union_subset h.subset_ground_fst h.subset_ground_snd

lemma IsBasisPair.spanning_union (h : IsBasisPair M P) : M.Spanning (P.1 ∪ P.2) :=
  (M.spanning_iff_exists_isBase_subset h.union_subset_ground).mpr
    ⟨P.1, h.isBase_fst, subset_union_left⟩

lemma IsBasisPair.finite_fst [M.RankFinite] (h : IsBasisPair M P) : P.1.Finite :=
  h.isBase_fst.finite
lemma IsBasisPair.finite_snd [M.RankFinite] (h : IsBasisPair M P) : P.2.Finite :=
  h.isBase_snd.finite
lemma IsBasisPair.finite_union [M.RankFinite] (h : IsBasisPair M P) : (P.1 ∪ P.2).Finite :=
  h.finite_fst.union h.finite_snd
lemma IsBasisPair.ncard_fst (h : IsBasisPair M P) : P.1.ncard = M.rank :=
  h.isBase_fst.ncard_eq_rank
lemma IsBasisPair.ncard_snd (h : IsBasisPair M P) : P.2.ncard = M.rank :=
  h.isBase_snd.ncard_eq_rank

/-- Union of a basis pair has cardinality `2 * M.rank`. -/
lemma IsBasisPair.ncard_union (h : IsBasisPair M P) : (P.1 ∪ P.2).ncard = 2 * M.rank := by
  by_cases hrf : M.RankFinite
  · rw [ncard_union_eq h.disjoint h.finite_fst h.finite_snd, h.ncard_fst, h.ncard_snd, two_mul]
  · have he : M.eRank = ⊤ := top_unique (not_lt.mp (mt M.eRank_lt_top_iff.mp hrf))
    have hinf : (P.1 ∪ P.2).Infinite :=
      Infinite.mono subset_union_left (by rwa [← encard_eq_top_iff, h.isBase_fst.encard_eq_eRank])
    rw [hinf.ncard, Matroid.rank_def, he, ENat.toNat_top, mul_zero]

/-- Restricting `M` to the union of a basis pair preserves natural-number rank. -/
lemma IsBasisPair.rank_restrict (h : IsBasisPair M P) : (M ↾ (P.1 ∪ P.2)).rank = M.rank := by
  have hB := h.spanning_union.isBase_restrict_iff.mpr ⟨h.isBase_fst, subset_union_left⟩
  rw [← hB.ncard_eq_rank, h.ncard_fst]

/-- A coloring of `M` is a basis pair `(R, B)` whose union equals `M.E`. -/
def IsColoring (M : Matroid α) (P : Set α × Set α) : Prop :=
  IsBasisPair M P ∧ P.1 ∪ P.2 = M.E

lemma isColoring_def (M : Matroid α) (P : Set α × Set α) :
    IsColoring M P = (IsBasisPair M P ∧ P.1 ∪ P.2 = M.E) := rfl

@[simp, grind =] lemma isColoring_iff :
    IsColoring M P ↔ IsBasisPair M P ∧ P.1 ∪ P.2 = M.E := Iff.rfl

lemma IsColoring.isBasisPair (h : IsColoring M P) : IsBasisPair M P := h.1
lemma IsColoring.union_eq_ground (h : IsColoring M P) : P.1 ∪ P.2 = M.E := h.2
lemma IsColoring.compl_fst (h : IsColoring M P) : M.E \ P.1 = P.2 := by
  rw [← h.union_eq_ground, union_sdiff_left, h.isBasisPair.disjoint.sdiff_eq_right]
lemma IsColoring.compl_snd (h : IsColoring M P) : M.E \ P.2 = P.1 := by
  rw [← h.union_eq_ground, union_sdiff_right, h.isBasisPair.disjoint.sdiff_eq_left]
lemma IsColoring.swap (h : IsColoring M P) : IsColoring M (P.2, P.1) :=
  ⟨h.isBasisPair.swap, union_comm P.2 P.1 ▸ h.union_eq_ground⟩
lemma IsColoring.ncard_ground (h : IsColoring M P) : M.E.ncard = 2 * M.rank := by
  rw [← h.union_eq_ground, h.isBasisPair.ncard_union]
lemma IsColoring.finite [M.RankFinite] (h : IsColoring M P) : M.Finite :=
  ⟨h.union_eq_ground ▸ h.isBasisPair.finite_union⟩

/-- Two pairs `P₁ = (R₁, B₁)` and `P₂ = (R₂, B₂)` are compatible if `R₁ ∪ B₁ = R₂ ∪ B₂`. -/
def AreCompatible (P₁ P₂ : Set α × Set α) : Prop :=
  P₁.1 ∪ P₁.2 = P₂.1 ∪ P₂.2

lemma areCompatible_def (P₁ P₂ : Set α × Set α) :
    AreCompatible P₁ P₂ = (P₁.1 ∪ P₁.2 = P₂.1 ∪ P₂.2) := rfl

@[simp, grind =] lemma areCompatible_iff :
    AreCompatible P₁ P₂ ↔ P₁.1 ∪ P₁.2 = P₂.1 ∪ P₂.2 := Iff.rfl

@[refl] lemma AreCompatible.refl (P : Set α × Set α) : AreCompatible P P := rfl
@[symm] lemma AreCompatible.symm (h : AreCompatible P₁ P₂) : AreCompatible P₂ P₁ := Eq.symm h
@[trans] lemma AreCompatible.trans (h₁₂ : AreCompatible P₁ P₂) (h₂₃ : AreCompatible P₂ P₃) :
    AreCompatible P₁ P₃ := Eq.trans h₁₂ h₂₃

lemma AreCompatible.swap (h : AreCompatible P₁ P₂) : AreCompatible (P₁.2, P₁.1) (P₂.2, P₂.1) := by
  simpa [AreCompatible, union_comm] using h
lemma AreCompatible.self_swap (P : Set α × Set α) : AreCompatible P (P.2, P.1) :=
  union_comm P.1 P.2
lemma IsColoring.areCompatible (h₁ : IsColoring M P₁) (h₂ : IsColoring M P₂) :
    AreCompatible P₁ P₂ := h₁.union_eq_ground.trans h₂.union_eq_ground.symm

/-- For compatible basis pairs `P₁` and `P₂`, `P₁.1 \ P₂.1 = P₁.1 ∩ P₂.2`. -/
lemma AreCompatible.fst_sdiff_fst (hc : AreCompatible P₁ P₂) (_h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) : P₁.1 \ P₂.1 = P₁.1 ∩ P₂.2 := by
  ext x; simp only [mem_sdiff, mem_inter_iff]
  refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, ?_⟩, fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, h₂.disjoint.notMem_of_mem_right hx₂⟩⟩
  exact (hc ▸ Or.inl hx₁ : x ∈ P₂.1 ∪ P₂.2).resolve_left hx₂

lemma AreCompatible.fst_sdiff_fst' (hc : AreCompatible P₁ P₂) (h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) : P₂.1 \ P₁.1 = P₂.1 ∩ P₁.2 := hc.symm.fst_sdiff_fst h₂ h₁

lemma AreCompatible.snd_sdiff_snd (hc : AreCompatible P₁ P₂) (h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) : P₁.2 \ P₂.2 = P₁.2 ∩ P₂.1 := hc.swap.fst_sdiff_fst h₁.swap h₂.swap

lemma AreCompatible.snd_sdiff_snd' (hc : AreCompatible P₁ P₂) (h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) : P₂.2 \ P₁.2 = P₂.2 ∩ P₁.1 := hc.symm.snd_sdiff_snd h₂ h₁

lemma AreCompatible.symmDiff_fst_eq (hc : AreCompatible P₁ P₂) (h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) : symmDiff P₁.1 P₂.1 = (P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2) := by
  rw [symmDiff_def, hc.fst_sdiff_fst h₁ h₂, hc.fst_sdiff_fst' h₁ h₂]

/-- For compatible basis pairs of a matroid, `|R₁ ∩ B₂| = |B₁ ∩ R₂|`. -/
lemma AreCompatible.ncard_fst_inter_snd_eq (hc : AreCompatible P₁ P₂) (h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) : (P₁.1 ∩ P₂.2).ncard = (P₁.2 ∩ P₂.1).ncard := by
  rw [← hc.fst_sdiff_fst h₁ h₂, inter_comm P₁.2 P₂.1, ← hc.fst_sdiff_fst' h₁ h₂]
  exact h₁.isBase_fst.ncard_sdiff_eq h₂.isBase_fst

/-- For compatible basis pairs of a finite-rank matroid, `|R₁ ∩ R₂| = |B₁ ∩ B₂|`. -/
lemma AreCompatible.ncard_fst_inter_fst_eq [M.RankFinite] (hc : AreCompatible P₁ P₂)
    (h₁ : IsBasisPair M P₁) (h₂ : IsBasisPair M P₂) :
    (P₁.1 ∩ P₂.1).ncard = (P₁.2 ∩ P₂.2).ncard := by
  have hR₁ := ncard_inter_add_ncard_sdiff_eq_ncard P₁.1 P₂.1 h₁.finite_fst
  have hB₂ := ncard_inter_add_ncard_sdiff_eq_ncard P₂.2 P₁.2 h₂.finite_snd
  rw [hc.fst_sdiff_fst h₁ h₂, h₁.ncard_fst] at hR₁
  rw [inter_comm P₂.2 P₁.2, hc.snd_sdiff_snd' h₁ h₂, inter_comm P₂.2 P₁.1, h₂.ncard_snd] at hB₂
  omega

/-- For compatible basis pairs of a finite-rank matroid, `|R₁ \ R₂| = M.rank - |R₁ ∩ R₂|`. -/
lemma AreCompatible.ncard_sdiff_fst_eq_rank_sub [M.RankFinite] (_hc : AreCompatible P₁ P₂)
    (h₁ : IsBasisPair M P₁) (_h₂ : IsBasisPair M P₂) :
    (P₁.1 \ P₂.1).ncard = M.rank - (P₁.1 ∩ P₂.1).ncard := by
  have hR₁ := ncard_inter_add_ncard_sdiff_eq_ncard P₁.1 P₂.1 h₁.finite_fst
  rw [h₁.ncard_fst] at hR₁; omega

/-- Any basis pair `P₁` of `M` is a coloring of `M ↾ (P₁.1 ∪ P₁.2)`. -/
lemma IsBasisPair.isColoring_restrict (h₁ : IsBasisPair M P₁) :
    IsColoring (M ↾ (P₁.1 ∪ P₁.2)) P₁ :=
  ⟨⟨h₁.spanning_union.isBase_restrict_iff.mpr ⟨h₁.isBase_fst, subset_union_left⟩,
    h₁.spanning_union.isBase_restrict_iff.mpr ⟨h₁.isBase_snd, subset_union_right⟩,
    h₁.disjoint⟩, rfl⟩

/-- Given a basis pair `P₁` of `M`, `P₂` is a coloring of `M ↾ (P₁.1 ∪ P₁.2)` iff `P₂` is a basis
pair of `M` compatible with `P₁`. -/
theorem IsBasisPair.isColoring_restrict_iff (h₁ : IsBasisPair M P₁) :
    IsColoring (M ↾ (P₁.1 ∪ P₁.2)) P₂ ↔ IsBasisPair M P₂ ∧ AreCompatible P₁ P₂ := by
  simp only [IsColoring, IsBasisPair, AreCompatible, restrict_ground_eq,
    h₁.spanning_union.isBase_restrict_iff]
  refine ⟨fun ⟨⟨⟨hb₁, _⟩, ⟨hb₂, _⟩, hdj⟩, hu⟩ ↦ ⟨⟨hb₁, hb₂, hdj⟩, hu.symm⟩,
    fun ⟨⟨hb₁, hb₂, hdj⟩, hu⟩ ↦ ⟨⟨⟨hb₁, hu ▸ subset_union_left⟩,
      ⟨hb₂, hu ▸ subset_union_right⟩, hdj⟩, hu.symm⟩⟩

end BasisPairs

/-! ### 2. Feasible symmetric exchanges and exchange sequences -/

section ExchangeSequences

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {P P₁ P₂ P₃ : Set α × Set α} {e f : α}

/-- Symmetric exchange of `e` and `f` in `P = (R, B)`, yielding
`(insert f (R \ {e}), insert e (B \ {f}))`. -/
def symmExchange (P : Set α × Set α) (e f : α) : Set α × Set α :=
  (insert f (P.1 \ {e}), insert e (P.2 \ {f}))

lemma symmExchange_def (P : Set α × Set α) (e f : α) :
    symmExchange P e f = (insert f (P.1 \ {e}), insert e (P.2 \ {f})) := rfl
@[simp] lemma symmExchange_fst (P : Set α × Set α) (e f : α) :
    (symmExchange P e f).1 = insert f (P.1 \ {e}) := rfl
@[simp] lemma symmExchange_snd (P : Set α × Set α) (e f : α) :
    (symmExchange P e f).2 = insert e (P.2 \ {f}) := rfl
lemma symmExchange_fst_eq_sdiff_union (P : Set α × Set α) (e f : α) :
    (symmExchange P e f).1 = (P.1 \ {e}) ∪ {f} := (union_singleton (s := P.1 \ {e}) (a := f)).symm
lemma symmExchange_snd_eq_union_sdiff (hne : e ≠ f) :
    (symmExchange P e f).2 = (P.2 ∪ {e}) \ {f} := by
  rw [symmExchange_snd, union_singleton, insert_sdiff_of_notMem _ (by simpa using hne)]
@[simp] lemma symmExchange_swap (P : Set α × Set α) (e f : α) :
    symmExchange (P.2, P.1) f e = ((symmExchange P e f).2, (symmExchange P e f).1) := rfl

/-- An exchange `(e, f)` on `P = (R, B)` is feasible in `M` if `e ∈ R \ B`, `f ∈ B \ R`, and both
`insert f (R \ {e})` and `insert e (B \ {f})` are bases of `M`. -/
def IsFeasibleExchange (M : Matroid α) (P : Set α × Set α) (e f : α) : Prop :=
  e ∈ P.1 \ P.2 ∧ f ∈ P.2 \ P.1 ∧
    M.IsBase (insert f (P.1 \ {e})) ∧ M.IsBase (insert e (P.2 \ {f}))

lemma isFeasibleExchange_def (M : Matroid α) (P : Set α × Set α) (e f : α) :
    IsFeasibleExchange M P e f = (e ∈ P.1 \ P.2 ∧ f ∈ P.2 \ P.1 ∧
      M.IsBase (insert f (P.1 \ {e})) ∧ M.IsBase (insert e (P.2 \ {f}))) := rfl

@[simp, grind =] lemma isFeasibleExchange_iff :
    IsFeasibleExchange M P e f ↔ e ∈ P.1 \ P.2 ∧ f ∈ P.2 \ P.1 ∧
      M.IsBase (insert f (P.1 \ {e})) ∧ M.IsBase (insert e (P.2 \ {f})) := Iff.rfl

lemma IsFeasibleExchange.ne (hf : IsFeasibleExchange M P e f) : e ≠ f :=
  fun h ↦ hf.2.1.2 (h ▸ hf.1.1)
lemma IsFeasibleExchange.mem_fst (hf : IsFeasibleExchange M P e f) : e ∈ P.1 := hf.1.1
lemma IsFeasibleExchange.notMem_snd (hf : IsFeasibleExchange M P e f) : e ∉ P.2 := hf.1.2
lemma IsFeasibleExchange.mem_snd (hf : IsFeasibleExchange M P e f) : f ∈ P.2 := hf.2.1.1
lemma IsFeasibleExchange.notMem_fst (hf : IsFeasibleExchange M P e f) : f ∉ P.1 := hf.2.1.2
lemma IsFeasibleExchange.isBase_fst (hf : IsFeasibleExchange M P e f) :
    M.IsBase (insert f (P.1 \ {e})) := hf.2.2.1
lemma IsFeasibleExchange.isBase_snd (hf : IsFeasibleExchange M P e f) :
    M.IsBase (insert e (P.2 \ {f})) := hf.2.2.2

/-- A feasible symmetric exchange preserves `P.1 ∪ P.2`. -/
lemma IsFeasibleExchange.areCompatible_symmExchange (hf : IsFeasibleExchange M P e f) :
    AreCompatible P (symmExchange P e f) := by
  ext x; simp only [symmExchange_fst, symmExchange_snd, mem_union, mem_insert_iff, mem_sdiff,
    mem_singleton_iff]
  grind [hf.mem_fst, hf.mem_snd]

/-- Performing a feasible symmetric exchange on a basis pair yields a basis pair. -/
lemma IsFeasibleExchange.isBasisPair_symmExchange (hP : IsBasisPair M P)
    (hf : IsFeasibleExchange M P e f) : IsBasisPair M (symmExchange P e f) := by
  refine ⟨hf.isBase_fst, hf.isBase_snd, disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  simp only [symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
    mem_singleton_iff] at hx₁ hx₂
  rcases hx₁ with rfl | ⟨hxP₁, hxe⟩
  · exact hx₂.elim (fun hfe ↦ hf.ne hfe.symm) (fun ⟨_, hff⟩ ↦ hff rfl)
  · exact hx₂.elim hxe fun ⟨hxP₂, _⟩ ↦ hP.disjoint.notMem_of_mem_left hxP₁ hxP₂

lemma IsFeasibleExchange.isColoring_symmExchange (hP : IsColoring M P)
    (hf : IsFeasibleExchange M P e f) : IsColoring M (symmExchange P e f) :=
  ⟨hf.isBasisPair_symmExchange hP.isBasisPair,
    Eq.trans hf.areCompatible_symmExchange.symm hP.union_eq_ground⟩

lemma IsFeasibleExchange.symmExchange_cancel (hf : IsFeasibleExchange M P e f) :
    symmExchange (symmExchange P e f) f e = P := by
  ext x <;> simp only [symmExchange_fst, symmExchange_snd, mem_insert_iff, mem_sdiff,
    mem_singleton_iff] <;> grind [hf.mem_fst, hf.notMem_fst, hf.mem_snd, hf.notMem_snd, hf.ne]

/-- Reversing a feasible exchange `(e, f)` on a basis pair `P` yields a feasible exchange `(f, e)`
on `symmExchange P e f`. -/
lemma IsFeasibleExchange.reverse (hP : IsBasisPair M P) (hf : IsFeasibleExchange M P e f) :
    IsFeasibleExchange M (symmExchange P e f) f e := by
  have h₁ : insert e ((symmExchange P e f).1 \ {f}) = P.1 :=
    congr_arg Prod.fst hf.symmExchange_cancel
  have h₂ : insert f ((symmExchange P e f).2 \ {e}) = P.2 :=
    congr_arg Prod.snd hf.symmExchange_cancel
  exact ⟨⟨mem_insert f _, by simp [hf.ne.symm]⟩, ⟨mem_insert e _, by simp [hf.ne]⟩,
    h₁ ▸ hP.isBase_fst, h₂ ▸ hP.isBase_snd⟩

lemma IsFeasibleExchange.swap_colors (hf : IsFeasibleExchange M P e f) :
    IsFeasibleExchange M (P.2, P.1) f e := ⟨hf.2.1, hf.1, hf.2.2.2, hf.2.2.1⟩

private lemma isFeasibleExchange_restrict_iff_of_spanning {S : Set α} (hS : M.Spanning S)
    (hP : P.1 ∪ P.2 ⊆ S) : IsFeasibleExchange (M ↾ S) P e f ↔ IsFeasibleExchange M P e f := by
  simp only [IsFeasibleExchange, hS.isBase_restrict_iff]
  refine ⟨fun ⟨he, hf, ⟨hb₁, _⟩, ⟨hb₂, _⟩⟩ ↦ ⟨he, hf, hb₁, hb₂⟩,
    fun ⟨he, hf, hb₁, hb₂⟩ ↦ ⟨he, hf, ⟨hb₁, ?_⟩, ⟨hb₂, ?_⟩⟩⟩
  · exact insert_subset (hP (Or.inr hf.1)) (sdiff_subset.trans (subset_union_left.trans hP))
  · exact insert_subset (hP (Or.inl he.1)) (sdiff_subset.trans (subset_union_right.trans hP))

lemma IsBasisPair.isFeasibleExchange_restrict_iff (h₁ : IsBasisPair M P₁)
    (hP : P.1 ∪ P.2 ⊆ P₁.1 ∪ P₁.2) :
    IsFeasibleExchange (M ↾ (P₁.1 ∪ P₁.2)) P e f ↔ IsFeasibleExchange M P e f :=
  isFeasibleExchange_restrict_iff_of_spanning h₁.spanning_union hP

/-- Inductive predicate stating that `seq : List (α × α)` is a valid sequence of feasible symmetric
exchanges in `M` transforming a basis pair `P₁` into `P₂`. -/
inductive IsExchangeSeq (M : Matroid α) :
    Set α × Set α → List (α × α) → Set α × Set α → Prop
  | nil {P : Set α × Set α} : IsBasisPair M P → IsExchangeSeq M P [] P
  | cons {P P₂ : Set α × Set α} {e f : α} {rest : List (α × α)} :
      IsBasisPair M P → IsFeasibleExchange M P e f →
        IsExchangeSeq M (symmExchange P e f) rest P₂ → IsExchangeSeq M P ((e, f) :: rest) P₂

@[simp] lemma isExchangeSeq_nil_iff : IsExchangeSeq M P₁ [] P₂ ↔ IsBasisPair M P₁ ∧ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, hEq⟩ ↦ hEq ▸ .nil hP⟩; cases h; exact ⟨‹_›, rfl⟩

@[simp] lemma isExchangeSeq_cons_iff {p : α × α} {rest : List (α × α)} :
    IsExchangeSeq M P₁ (p :: rest) P₂ ↔ IsBasisPair M P₁ ∧ IsFeasibleExchange M P₁ p.1 p.2 ∧
      IsExchangeSeq M (symmExchange P₁ p.1 p.2) rest P₂ := by
  rcases p with ⟨e, f⟩
  refine ⟨fun h ↦ ?_, fun ⟨hP, hf, hrest⟩ ↦ .cons hP hf hrest⟩; cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

lemma IsExchangeSeq.isBasisPair_left {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    IsBasisPair M P₁ := by cases h <;> assumption

lemma IsExchangeSeq.isBasisPair_right {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    IsBasisPair M P₂ := by induction h with | nil hP => exact hP | cons _ _ _ ih => exact ih

lemma IsExchangeSeq.areCompatible {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    AreCompatible P₁ P₂ := by
  induction h with | nil => rfl | cons _ hf _ ih => exact hf.areCompatible_symmExchange.trans ih

lemma IsExchangeSeq.single (hP : IsBasisPair M P) (hf : IsFeasibleExchange M P e f) :
    IsExchangeSeq M P [(e, f)] (symmExchange P e f) :=
  .cons hP hf (.nil (hf.isBasisPair_symmExchange hP))

lemma IsExchangeSeq.append {seq₁ seq₂ : List (α × α)} (h₁ : IsExchangeSeq M P₁ seq₁ P₂)
    (h₂ : IsExchangeSeq M P₂ seq₂ P₃) : IsExchangeSeq M P₁ (seq₁ ++ seq₂) P₃ := by
  induction h₁ with | nil => exact h₂ | cons hP hf _ ih => exact .cons hP hf (ih h₂)

/-- Reversing an exchange sequence from `P₁` to `P₂` and swapping each pair yields a valid exchange
sequence from `P₂` to `P₁`. -/
lemma IsExchangeSeq.reverse {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    IsExchangeSeq M P₂ (seq.reverse.map Prod.swap) P₁ := by
  induction h with
  | nil hP => exact .nil hP
  | cons hP hf _ ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Prod.swap_prod_mk]
    have hstep := IsExchangeSeq.single (hf.isBasisPair_symmExchange hP) (hf.reverse hP)
    rw [hf.symmExchange_cancel] at hstep; exact ih.append hstep

lemma IsExchangeSeq.swap_colors {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    IsExchangeSeq M (P₁.2, P₁.1) (seq.map Prod.swap) (P₂.2, P₂.1) := by
  induction h with
  | nil hP => exact .nil hP.swap
  | cons hP hf _ ih => exact .cons hP.swap hf.swap_colors ih

/-- Along any spanning subset `S` containing `P₁.1 ∪ P₁.2`, exchange sequences in `M ↾ S` and `M`
coincide. -/
theorem isExchangeSeq_restrict_iff_of_spanning {S : Set α} {seq : List (α × α)}
    (hS : M.Spanning S) (hsub : P₁.1 ∪ P₁.2 ⊆ S) :
    IsExchangeSeq (M ↾ S) P₁ seq P₂ ↔ IsExchangeSeq M P₁ seq P₂ := by
  constructor
  · intro h; induction h with
    | nil hP =>
      exact .nil ⟨(hS.isBase_restrict_iff.mp hP.1).1, (hS.isBase_restrict_iff.mp hP.2.1).1, hP.2.2⟩
    | cons hP hf _ ih =>
      have hsubP := union_subset (hS.isBase_restrict_iff.mp hP.1).2
        (hS.isBase_restrict_iff.mp hP.2.1).2
      have hf' := (isFeasibleExchange_restrict_iff_of_spanning hS hsubP).mp hf
      exact .cons ⟨(hS.isBase_restrict_iff.mp hP.1).1,
        (hS.isBase_restrict_iff.mp hP.2.1).1, hP.2.2⟩ hf'
        (ih (hf'.areCompatible_symmExchange.symm.trans_subset hsubP))
  · intro h; induction h with
    | nil hP =>
      exact .nil ⟨hS.isBase_restrict_iff.mpr ⟨hP.1, subset_union_left.trans hsub⟩,
        hS.isBase_restrict_iff.mpr ⟨hP.2.1, subset_union_right.trans hsub⟩, hP.2.2⟩
    | cons hP hf _ ih =>
      exact .cons ⟨hS.isBase_restrict_iff.mpr ⟨hP.1, subset_union_left.trans hsub⟩,
          hS.isBase_restrict_iff.mpr ⟨hP.2.1, subset_union_right.trans hsub⟩, hP.2.2⟩
        ((isFeasibleExchange_restrict_iff_of_spanning hS hsub).mpr hf)
        (ih (hf.areCompatible_symmExchange.symm.trans_subset hsub))

/-- Given a basis pair `P₁` of `M`, exchange sequences starting at `P₁` in `M ↾ (P₁.1 ∪ P₁.2)`
coincide with exchange sequences starting at `P₁` in `M`. -/
theorem IsExchangeSeq.restrict_iff {seq : List (α × α)} (hP₁ : IsBasisPair M P₁) :
    IsExchangeSeq (M ↾ (P₁.1 ∪ P₁.2)) P₁ seq P₂ ↔ IsExchangeSeq M P₁ seq P₂ :=
  isExchangeSeq_restrict_iff_of_spanning hP₁.spanning_union Subset.rfl

private lemma iso_image_singleton (iso : M.Iso N) {x : α} (hx : x ∈ M.E) :
    iso.image {x} = {(iso.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (iso.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

private lemma iso_image_insert (iso : M.Iso N) {x : α} (hx : x ∈ M.E) (X : Set α) :
    iso.image (insert x X) = insert (iso.toEquiv ⟨x, hx⟩ : β) (iso.image X) := by
  rw [← singleton_union, iso.image_union, iso_image_singleton iso hx, singleton_union]

private lemma iso_mem_image_iff (iso : M.Iso N) {x : α} (hx : x ∈ M.E) {S : Set α}
    (hS : S ⊆ M.E) : (iso.toEquiv ⟨x, hx⟩ : β) ∈ iso.image S ↔ x ∈ S := by
  rw [← singleton_subset_iff, ← iso_image_singleton iso hx]
  refine ⟨fun h ↦ ?_, fun h ↦ iso.image_mono (singleton_subset_iff.mpr h)⟩
  have h' := iso.symm.image_mono h
  rwa [iso.symm_image_image (singleton_subset_iff.mpr hx), iso.symm_image_image hS,
    singleton_subset_iff] at h'

/-- Transport an exchange sequence along `iso : M.Iso N`, mapping ground-set pairs via
`iso.toEquiv`. -/
noncomputable def isoMapSeq (iso : M.Iso N) : List (α × α) → List (β × β)
  | [] => []
  | (a, b) :: rest => by
      classical
      exact if h : a ∈ M.E ∧ b ∈ M.E then
        ((iso.toEquiv ⟨a, h.1⟩ : β), (iso.toEquiv ⟨b, h.2⟩ : β)) :: isoMapSeq iso rest
      else isoMapSeq iso rest

@[simp] lemma isoMapSeq_nil (iso : M.Iso N) : isoMapSeq iso [] = [] := rfl

lemma isoMapSeq_cons_of_mem (iso : M.Iso N) {a b : α} (ha : a ∈ M.E) (hb : b ∈ M.E)
    (rest : List (α × α)) : isoMapSeq iso ((a, b) :: rest) =
      ((iso.toEquiv ⟨a, ha⟩ : β), (iso.toEquiv ⟨b, hb⟩ : β)) :: isoMapSeq iso rest := by
  classical simp [isoMapSeq, ha, hb]

lemma IsExchangeSeq.length_isoMapSeq (iso : M.Iso N) {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) : (isoMapSeq iso seq).length = seq.length := by
  induction h with
  | nil => rfl
  | cons hP hf _ ih =>
    rw [isoMapSeq_cons_of_mem iso (hP.subset_ground_fst hf.mem_fst)
      (hP.subset_ground_snd hf.mem_snd), List.length_cons, List.length_cons, ih]

lemma IsBasisPair.map_iso (iso : M.Iso N) (hP : IsBasisPair M P) :
    IsBasisPair N (iso.image P.1, iso.image P.2) := by
  refine ⟨(iso.isBase_image_iff hP.subset_ground_fst).mpr hP.isBase_fst,
    (iso.isBase_image_iff hP.subset_ground_snd).mpr hP.isBase_snd, ?_⟩
  rw [disjoint_iff_inter_eq_empty, ← iso.image_inter, hP.disjoint.inter_eq, iso.image_empty]

/-- Bundled matroid isomorphisms transport valid exchange sequences. -/
theorem IsExchangeSeq.map_iso (iso : M.Iso N) {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) :
    IsExchangeSeq N (iso.image P₁.1, iso.image P₁.2) (isoMapSeq iso seq)
      (iso.image P₂.1, iso.image P₂.2) := by
  induction h with
  | nil hP => exact .nil (hP.map_iso iso)
  | @cons P Q a b rest hP hf _ ih =>
    have ha : a ∈ M.E := hP.subset_ground_fst hf.mem_fst
    have hb : b ∈ M.E := hP.subset_ground_snd hf.mem_snd
    rw [isoMapSeq_cons_of_mem iso ha hb]
    have hsymm : symmExchange (iso.image P.1, iso.image P.2)
        (iso.toEquiv ⟨a, ha⟩ : β) (iso.toEquiv ⟨b, hb⟩ : β) =
        (iso.image (symmExchange P a b).1, iso.image (symmExchange P a b).2) := by
      ext y <;> simp [symmExchange, iso_image_insert iso ha, iso_image_insert iso hb,
        iso.image_sdiff, iso_image_singleton iso ha, iso_image_singleton iso hb]
    have hf' : IsFeasibleExchange N (iso.image P.1, iso.image P.2)
        (iso.toEquiv ⟨a, ha⟩ : β) (iso.toEquiv ⟨b, hb⟩ : β) :=
      ⟨⟨(iso_mem_image_iff iso ha hP.subset_ground_fst).mpr hf.mem_fst,
          mt (iso_mem_image_iff iso ha hP.subset_ground_snd).mp hf.notMem_snd⟩,
        ⟨(iso_mem_image_iff iso hb hP.subset_ground_snd).mpr hf.mem_snd,
          mt (iso_mem_image_iff iso hb hP.subset_ground_fst).mp hf.notMem_fst⟩,
        by simpa [iso_image_insert iso hb, iso.image_sdiff, iso_image_singleton iso ha] using
          (iso.isBase_image_iff hf.isBase_fst.subset_ground).mpr hf.isBase_fst,
        by simpa [iso_image_insert iso ha, iso.image_sdiff, iso_image_singleton iso hb] using
          (iso.isBase_image_iff hf.isBase_snd.subset_ground).mpr hf.isBase_snd⟩
    exact .cons (hP.map_iso iso) hf' (hsymm.symm ▸ ih)

end ExchangeSequences

/-! ### 3. Element usage count, weights, and weighted/unweighted exchange distance -/

section CountsAndWeights

variable {α : Type*} {M : Matroid α} {P P₁ P₂ P₃ : Set α × Set α}

private lemma finsum_mem_nonneg {R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] {s : Set α} {f : α → R} (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ ∑ᶠ x ∈ s, f x := finsum_mem_induction (0 ≤ ·) le_rfl (fun _ _ ↦ add_nonneg) hf

private lemma finsum_mem_le_finsum_mem {R : Type*} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {s : Set α} {f g : α → R} (hs : s.Finite)
    (hfg : ∀ x ∈ s, f x ≤ g x) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ s, g x := by
  rw [← sub_nonneg, ← finsum_mem_sub_distrib g f hs]
  exact finsum_mem_nonneg fun x hx ↦ sub_nonneg.mpr (hfg x hx)

private lemma finsum_mem_nat_le {s : Set α} {f g : α → ℕ} (hs : s.Finite)
    (hfg : ∀ x ∈ s, f x ≤ g x) : (∑ᶠ x ∈ s, f x) ≤ ∑ᶠ x ∈ s, g x := by
  have hreal : (∑ᶠ x ∈ s, (f x : ℝ)) ≤ ∑ᶠ x ∈ s, (g x : ℝ) :=
    finsum_mem_le_finsum_mem hs fun x hx ↦ by exact_mod_cast hfg x hx
  rw [← Nat.cast_finsum_mem hs, ← Nat.cast_finsum_mem hs] at hreal; exact_mod_cast hreal

private lemma finsum_mem_const_one_nat {s : Set α} (hs : s.Finite) :
    (∑ᶠ _ ∈ s, (1 : ℕ)) = s.ncard := by
  lift s to Finset α using hs with sf
  rw [ncard_coe_finset, finsum_mem_coe_finset, Finset.sum_const, smul_eq_mul, mul_one]

private lemma ncard_cross_inter_union [M.RankFinite] (h₁ : IsBasisPair M P₁)
    (h₂ : IsBasisPair M P₂) (hc : AreCompatible P₁ P₂) :
    ((P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1)).ncard = 2 * (M.rank - (P₁.1 ∩ P₂.1).ncard) := by
  have hdj : Disjoint (P₁.1 ∩ P₂.2) (P₁.2 ∩ P₂.1) :=
    h₁.disjoint.mono inter_subset_left inter_subset_left
  rw [ncard_union_eq hdj (h₁.finite_fst.subset inter_subset_left)
      (h₁.finite_snd.subset inter_subset_left),
    ← hc.ncard_fst_inter_snd_eq h₁ h₂, ← two_mul,
    ← hc.fst_sdiff_fst h₁ h₂, hc.ncard_sdiff_fst_eq_rank_sub h₁ h₂]

/-- Number of steps in `seq` in which `x` participates as either exchanged element. -/
noncomputable def elemUseCount (seq : List (α × α)) (x : α) : ℕ := by
  classical exact seq.countP (fun p ↦ decide (p.1 = x ∨ p.2 = x))

@[simp] lemma elemUseCount_nil (x : α) : elemUseCount ([] : List (α × α)) x = 0 := by
  classical simp [elemUseCount]

lemma elemUseCount_cons (p : α × α) (rest : List (α × α)) (x : α) :
    elemUseCount (p :: rest) x = elemUseCount [p] x + elemUseCount rest x := by
  classical simp only [elemUseCount, List.countP_cons, List.countP_nil, zero_add]; ac_rfl

lemma elemUseCount_cons_of_eq_or_eq {p : α × α} {rest : List (α × α)} {x : α}
    (h : p.1 = x ∨ p.2 = x) : elemUseCount (p :: rest) x = elemUseCount rest x + 1 := by
  classical simp [elemUseCount, h]

lemma elemUseCount_cons_of_ne {p : α × α} {rest : List (α × α)} {x : α}
    (h₁ : p.1 ≠ x) (h₂ : p.2 ≠ x) : elemUseCount (p :: rest) x = elemUseCount rest x := by
  classical simp [elemUseCount, h₁, h₂]

@[simp] lemma elemUseCount_append (seq₁ seq₂ : List (α × α)) (x : α) :
    elemUseCount (seq₁ ++ seq₂) x = elemUseCount seq₁ x + elemUseCount seq₂ x := by
  classical simp [elemUseCount, List.countP_append]

@[simp] lemma elemUseCount_reverse (seq : List (α × α)) (x : α) :
    elemUseCount seq.reverse x = elemUseCount seq x := by
  classical simp [elemUseCount, List.countP_reverse]

@[simp] lemma elemUseCount_map_swap (seq : List (α × α)) (x : α) :
    elemUseCount (seq.map Prod.swap) x = elemUseCount seq x := by
  classical simp only [elemUseCount, List.countP_map]
  congr 1; ext ⟨a, b⟩; exact decide_eq_decide.mpr or_comm

lemma elemUseCount_eq_zero_of_notMem_union {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) (hx : x ∉ P₁.1 ∪ P₁.2) : elemUseCount seq x = 0 := by
  induction h with
  | nil => exact elemUseCount_nil x
  | @cons P Q e f rest _ hf _ ih =>
    have h₁ : e ≠ x := fun heq ↦ hx (Or.inl (heq ▸ hf.mem_fst))
    have h₂ : f ≠ x := fun heq ↦ hx (Or.inr (heq ▸ hf.mem_snd))
    rw [elemUseCount_cons_of_ne (p := (e, f)) h₁ h₂]
    exact ih (hf.areCompatible_symmExchange ▸ hx)

/-- Along any valid exchange sequence from `P₁` to `P₂`, `elemUseCount seq x` is even iff `x` has
the same membership in `P₁.1` and `P₂.1`. -/
theorem IsExchangeSeq.even_elemUseCount_iff {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) : Even (elemUseCount seq x) ↔ (x ∈ P₁.1 ↔ x ∈ P₂.1) := by
  induction h with
  | nil => simp
  | @cons P Q e f rest _ hf _ ih =>
    by_cases hxe : x = e
    · subst hxe; have hxP' : x ∉ (symmExchange P x f).1 := by simp [hf.ne]
      rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl), Nat.even_add_one, ih,
        iff_false_intro hxP', iff_true_intro hf.mem_fst]; tauto
    · by_cases hxf : x = f
      · subst hxf; have hxP' : x ∈ (symmExchange P e x).1 := mem_insert x _
        rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl), Nat.even_add_one, ih,
          iff_true_intro hxP', iff_false_intro hf.notMem_fst]; tauto
      · have hxiff : x ∈ (symmExchange P e f).1 ↔ x ∈ P.1 := by simp [hxe, hxf]
        rw [elemUseCount_cons_of_ne (p := (e, f)) (Ne.symm hxe) (Ne.symm hxf), ih, hxiff]

/-- Along any valid exchange sequence from `P₁` to `P₂`, `elemUseCount seq x` is odd iff `x`
changes membership between `P₁.1` and `P₂.1`. -/
theorem IsExchangeSeq.odd_elemUseCount_iff {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) : Odd (elemUseCount seq x) ↔ ¬ (x ∈ P₁.1 ↔ x ∈ P₂.1) := by
  rw [← Nat.not_even_iff_odd, h.even_elemUseCount_iff]

lemma IsExchangeSeq.even_elemUseCount {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) (hx : x ∈ (P₁.1 ∩ P₂.1) ∪ (P₁.2 ∩ P₂.2)) :
    Even (elemUseCount seq x) := by
  rw [h.even_elemUseCount_iff]; rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact iff_of_true hx₁ hx₂
  · exact iff_of_false (h.isBasisPair_left.disjoint.notMem_of_mem_right hx₁)
      (h.isBasisPair_right.disjoint.notMem_of_mem_right hx₂)

lemma IsExchangeSeq.two_le_elemUseCount_of_pos {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) (hx : x ∈ (P₁.1 ∩ P₂.1) ∪ (P₁.2 ∩ P₂.2))
    (hpos : 1 ≤ elemUseCount seq x) : 2 ≤ elemUseCount seq x := by
  obtain ⟨k, hk⟩ := h.even_elemUseCount hx; omega

lemma IsExchangeSeq.odd_elemUseCount {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) (hx : x ∈ (P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1)) :
    Odd (elemUseCount seq x) := by
  rw [h.odd_elemUseCount_iff]; rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact fun hiff ↦ h.isBasisPair_right.disjoint.notMem_of_mem_right hx₂ (hiff.mp hx₁)
  · exact fun hiff ↦ h.isBasisPair_left.disjoint.notMem_of_mem_right hx₁ (hiff.mpr hx₂)

lemma IsExchangeSeq.one_le_elemUseCount {seq : List (α × α)} {x : α}
    (h : IsExchangeSeq M P₁ seq P₂) (hx : x ∈ (P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1)) :
    1 ≤ elemUseCount seq x := (h.odd_elemUseCount hx).pos

/-- Total weight `∑ᶠ x ∈ X, w x` of `X : Set α` under `w : α → ℝ`. -/
noncomputable def setWeight (w : α → ℝ) (X : Set α) : ℝ := ∑ᶠ x ∈ X, w x

lemma setWeight_def (w : α → ℝ) (X : Set α) : setWeight w X = ∑ᶠ x ∈ X, w x := rfl
@[simp] lemma setWeight_empty (w : α → ℝ) : setWeight w ∅ = 0 := finsum_mem_empty
@[simp] lemma setWeight_singleton (w : α → ℝ) (x : α) : setWeight w {x} = w x :=
  finsum_mem_singleton
lemma setWeight_insert {w : α → ℝ} {x : α} {X : Set α} (hx : x ∉ X) (hX : X.Finite) :
    setWeight w (insert x X) = w x + setWeight w X := finsum_mem_insert w hx hX
lemma setWeight_union {w : α → ℝ} {X Y : Set α} (hd : Disjoint X Y) (hX : X.Finite)
    (hY : Y.Finite) : setWeight w (X ∪ Y) = setWeight w X + setWeight w Y :=
  finsum_mem_union hd hX hY
lemma setWeight_sdiff {w : α → ℝ} {X Y : Set α} (hXY : X ⊆ Y) (hY : Y.Finite) :
    setWeight w (Y \ X) = setWeight w Y - setWeight w X := by
  linarith [finsum_mem_add_sdiff (f := w) hXY hY, setWeight_def w X, setWeight_def w Y,
    setWeight_def w (Y \ X)]
lemma setWeight_nonneg {w : α → ℝ} {X : Set α} (hw : ∀ x ∈ X, 0 ≤ w x) : 0 ≤ setWeight w X :=
  finsum_mem_nonneg hw
lemma setWeight_mono {w : α → ℝ} {X Y : Set α} (hXY : X ⊆ Y) (hY : Y.Finite)
    (hw : ∀ x ∈ Y, 0 ≤ w x) : setWeight w X ≤ setWeight w Y := by
  linarith [setWeight_nonneg (w := w) (X := Y \ X) fun x hx ↦ hw x hx.1,
    setWeight_sdiff (w := w) hXY hY]
lemma setWeight_const_one {X : Set α} (hX : X.Finite) :
    setWeight (fun _ ↦ (1 : ℝ)) X = (X.ncard : ℝ) := by
  rw [setWeight_def, ← finsum_mem_const_one_nat hX, Nat.cast_finsum_mem hX, Nat.cast_one]
lemma IsBasisPair.setWeight_const_one_union [M.RankFinite] (hP : IsBasisPair M P) :
    setWeight (fun _ ↦ (1 : ℝ)) (P.1 ∪ P.2) = 2 * (M.rank : ℝ) := by
  rw [setWeight_const_one hP.finite_union, hP.ncard_union, Nat.cast_mul, Nat.cast_ofNat]

/-- Total weight of an exchange sequence `seq`, summing `w e + w f` over all steps `(e, f)`. -/
def seqWeight (w : α → ℝ) (seq : List (α × α)) : ℝ :=
  (seq.map fun p ↦ w p.1 + w p.2).sum

lemma seqWeight_def (w : α → ℝ) (seq : List (α × α)) :
    seqWeight w seq = (seq.map fun p ↦ w p.1 + w p.2).sum := rfl
@[simp] lemma seqWeight_nil (w : α → ℝ) : seqWeight w [] = 0 := rfl
@[simp] lemma seqWeight_cons (w : α → ℝ) (p : α × α) (rest : List (α × α)) :
    seqWeight w (p :: rest) = (w p.1 + w p.2) + seqWeight w rest := rfl
@[simp] lemma seqWeight_append (w : α → ℝ) (seq₁ seq₂ : List (α × α)) :
    seqWeight w (seq₁ ++ seq₂) = seqWeight w seq₁ + seqWeight w seq₂ := by simp [seqWeight]
@[simp] lemma seqWeight_reverse (w : α → ℝ) (seq : List (α × α)) :
    seqWeight w seq.reverse = seqWeight w seq := by simp [seqWeight]
@[simp] lemma seqWeight_map_swap (w : α → ℝ) (seq : List (α × α)) :
    seqWeight w (seq.map Prod.swap) = seqWeight w seq := by
  induction seq with | nil => rfl | cons p _ ih => simp [seqWeight_cons, add_comm (w p.2), ih]

lemma seqWeight_const_one (seq : List (α × α)) :
    seqWeight (fun _ ↦ (1 : ℝ)) seq = 2 * (seq.length : ℝ) := by
  induction seq with | nil => simp | cons _ _ ih => simp [ih]; ring

lemma seqWeight_const_half (seq : List (α × α)) :
    seqWeight (fun _ ↦ (1 / 2 : ℝ)) seq = (seq.length : ℝ) := by
  induction seq with
  | nil => simp
  | cons _ rest ih => rw [seqWeight_cons, List.length_cons, ih]; push_cast; ring

private lemma finsum_elemUseCount_singleton_mul {U : Set α} {e f : α} (w : α → ℝ)
    (hU : U.Finite) (he : e ∈ U) (hf : f ∈ U) (hne : e ≠ f) :
    (∑ᶠ x ∈ U, (elemUseCount [(e, f)] x : ℝ) * w x) = w e + w f := by
  rw [← finsum_mem_add_sdiff (pair_subset he hf) hU]
  have hzero : (∑ᶠ x ∈ U \ {e, f}, (elemUseCount [(e, f)] x : ℝ) * w x) = 0 :=
    (finsum_mem_congr rfl fun x hx ↦ by
      rw [elemUseCount_cons_of_ne (p := (e, f)) (fun h ↦ hx.2 (Or.inl h.symm))
        (fun h ↦ hx.2 (Or.inr h.symm)), elemUseCount_nil, Nat.cast_zero, zero_mul]).trans
      (finsum_mem_zero _)
  rw [hzero, add_zero, finsum_mem_pair hne, elemUseCount_cons_of_eq_or_eq (Or.inl rfl),
    elemUseCount_cons_of_eq_or_eq (Or.inr rfl), elemUseCount_nil]; simp

/-- Weight decomposition of any valid exchange sequence in a finite-rank matroid in terms of
element usage multiplicities over `P₁.1 ∪ P₁.2`. -/
theorem seqWeight_eq_finsum_elemUseCount [M.RankFinite] (w : α → ℝ) {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) :
    seqWeight w seq = ∑ᶠ x ∈ P₁.1 ∪ P₁.2, (elemUseCount seq x : ℝ) * w x := by
  induction h with
  | nil => simp
  | @cons P Q e f rest hP hf _ ih =>
    have hU : (P.1 ∪ P.2).Finite := hP.finite_union
    have hcongr : (∑ᶠ x ∈ P.1 ∪ P.2, (elemUseCount ((e, f) :: rest) x : ℝ) * w x) =
        ∑ᶠ x ∈ P.1 ∪ P.2,
          ((elemUseCount [(e, f)] x : ℝ) * w x + (elemUseCount rest x : ℝ) * w x) :=
      finsum_mem_congr rfl fun x _ ↦ by rw [elemUseCount_cons, Nat.cast_add, add_mul]
    rw [seqWeight_cons, hcongr, finsum_mem_add_distrib hU,
      finsum_elemUseCount_singleton_mul w hU (Or.inl hf.mem_fst) (Or.inr hf.mem_snd) hf.ne,
      ih, hf.areCompatible_symmExchange]

/-- Double-counting identity: twice the length of a valid exchange sequence in a finite-rank
matroid equals the sum of element usage counts over `P₁.1 ∪ P₁.2`. -/
theorem two_mul_length_eq_finsum_elemUseCount [M.RankFinite] {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) :
    2 * seq.length = ∑ᶠ x ∈ P₁.1 ∪ P₁.2, elemUseCount seq x := by
  have h1 := seqWeight_eq_finsum_elemUseCount (fun _ ↦ (1 : ℝ)) h
  simp only [seqWeight_const_one, mul_one] at h1
  rw [← Nat.cast_finsum_mem h.isBasisPair_left.finite_union] at h1; exact_mod_cast h1

lemma length_le_of_elemUseCount_le_two [M.RankFinite] {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) (hle : ∀ x, elemUseCount seq x ≤ 2) :
    seq.length ≤ 2 * M.rank := by
  have hU := h.isBasisPair_left.finite_union
  have hsum := two_mul_length_eq_finsum_elemUseCount h
  have hbound := finsum_mem_nat_le hU (g := fun _ ↦ 2) fun x _ ↦ hle x
  have hm := mul_finsum_mem (s := P₁.1 ∪ P₁.2) (fun _ : α ↦ (1 : ℕ)) 2
  rw [finsum_mem_const_one_nat hU, h.isBasisPair_left.ncard_union] at hm
  simp only [mul_one] at hm
  rw [← hm] at hbound; omega

/-- Bounding `seqWeight (fun _ ↦ 1) seq` by `setWeight (fun _ ↦ 1) (P₁.1 ∪ P₁.2)` yields
`seq.length ≤ M.rank`. -/
theorem length_le_rank_of_seqWeight_one_le [M.RankFinite] {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂)
    (hle : seqWeight (fun _ ↦ (1 : ℝ)) seq ≤ setWeight (fun _ ↦ (1 : ℝ)) (P₁.1 ∪ P₁.2)) :
    seq.length ≤ M.rank := by
  rw [seqWeight_const_one, h.isBasisPair_left.setWeight_const_one_union] at hle
  have hreal : (seq.length : ℝ) ≤ (M.rank : ℝ) := by linarith
  exact_mod_cast hreal

/-- Fundamental unweighted lower bound: every exchange sequence from `P₁` to `P₂` in a finite-rank
matroid has length at least `M.rank - (P₁.1 ∩ P₂.1).ncard`. -/
theorem rank_sub_ncard_inter_le_length [M.RankFinite] {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) : M.rank - (P₁.1 ∩ P₂.1).ncard ≤ seq.length := by
  have h₁ := h.isBasisPair_left
  let D : Set α := (P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1)
  have hDU : D ⊆ P₁.1 ∪ P₁.2 := union_subset (inter_subset_left.trans subset_union_left)
    (inter_subset_left.trans subset_union_right)
  have hDfin : D.Finite := h₁.finite_union.subset hDU
  have hDcard : D.ncard = 2 * (M.rank - (P₁.1 ∩ P₂.1).ncard) :=
    ncard_cross_inter_union h₁ h.isBasisPair_right h.areCompatible
  have hsumD : D.ncard ≤ ∑ᶠ x ∈ D, elemUseCount seq x := by
    rw [← finsum_mem_const_one_nat hDfin]
    exact finsum_mem_nat_le hDfin fun x hx ↦ h.one_le_elemUseCount hx
  have hsumU : (∑ᶠ x ∈ D, elemUseCount seq x) ≤ 2 * seq.length := by
    rw [two_mul_length_eq_finsum_elemUseCount h, ← finsum_mem_add_sdiff hDU h₁.finite_union]
    exact Nat.le_add_right _ _
  omega

/-- Fundamental weighted lower bound: for nonnegative weights on `P₁.1 ∪ P₁.2`, every exchange
sequence from `P₁` to `P₂` has total weight at least `setWeight w (symmDiff P₁.1 P₂.1)`. -/
theorem setWeight_symmDiff_le_seqWeight [M.RankFinite] {w : α → ℝ} {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    setWeight w (symmDiff P₁.1 P₂.1) ≤ seqWeight w seq := by
  have h₁ := h.isBasisPair_left
  have hDeq : symmDiff P₁.1 P₂.1 = (P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1) := by
    rw [h.areCompatible.symmDiff_fst_eq h₁ h.isBasisPair_right, inter_comm P₂.1 P₁.2]
  have hDU : symmDiff P₁.1 P₂.1 ⊆ P₁.1 ∪ P₁.2 := by
    rw [hDeq]; exact union_subset (inter_subset_left.trans subset_union_left)
      (inter_subset_left.trans subset_union_right)
  rw [seqWeight_eq_finsum_elemUseCount w h, ← finsum_mem_add_sdiff hDU h₁.finite_union]
  have hnonneg : 0 ≤ ∑ᶠ x ∈ (P₁.1 ∪ P₁.2) \ symmDiff P₁.1 P₂.1, (elemUseCount seq x : ℝ) * w x :=
    finsum_mem_nonneg fun x hx ↦ mul_nonneg (Nat.cast_nonneg _) (hw x hx.1)
  have hDle : setWeight w (symmDiff P₁.1 P₂.1) ≤
      ∑ᶠ x ∈ symmDiff P₁.1 P₂.1, (elemUseCount seq x : ℝ) * w x :=
    finsum_mem_le_finsum_mem (h₁.finite_union.subset hDU) fun x hx ↦ by
      have h1 : (1 : ℝ) ≤ elemUseCount seq x :=
        by exact_mod_cast h.one_le_elemUseCount (hDeq ▸ hx)
      nlinarith [hw x (hDU hx)]
  linarith

/-- Unweighted exchange distance between `P₁` and `P₂` in `M` (`⊤` when unreachable). -/
noncomputable def exchangeDist (M : Matroid α) (P₁ P₂ : Set α × Set α) : ℕ∞ :=
  ⨅ (seq : List (α × α)) (_ : IsExchangeSeq M P₁ seq P₂), (seq.length : ℕ∞)

lemma exchangeDist_def (M : Matroid α) (P₁ P₂ : Set α × Set α) :
    exchangeDist M P₁ P₂ =
      ⨅ (seq : List (α × α)) (_ : IsExchangeSeq M P₁ seq P₂), (seq.length : ℕ∞) := rfl
lemma exchangeDist_le_of_isExchangeSeq {seq : List (α × α)} (h : IsExchangeSeq M P₁ seq P₂) :
    exchangeDist M P₁ P₂ ≤ seq.length := iInf₂_le seq h
lemma exchangeDist_self (hP : IsBasisPair M P) : exchangeDist M P P = 0 :=
  le_antisymm (by simpa using exchangeDist_le_of_isExchangeSeq (.nil hP)) bot_le
lemma exchangeDist_comm (M : Matroid α) (P₁ P₂ : Set α × Set α) :
    exchangeDist M P₁ P₂ = exchangeDist M P₂ P₁ :=
  le_antisymm (le_iInf₂ fun _ h ↦ by simpa using exchangeDist_le_of_isExchangeSeq h.reverse)
    (le_iInf₂ fun _ h ↦ by simpa using exchangeDist_le_of_isExchangeSeq h.reverse)

/-- `exchangeDist M P₁ P₂ = ⊤` iff no valid exchange sequence connects `P₁` to `P₂`. -/
theorem exchangeDist_eq_top_iff :
    exchangeDist M P₁ P₂ = ⊤ ↔ ¬ ∃ seq, IsExchangeSeq M P₁ seq P₂ := by
  refine ⟨fun htop ⟨seq, hseq⟩ ↦ ?_, fun hne ↦ by simp [exchangeDist, not_exists.mp hne]⟩
  exact absurd (htop ▸ exchangeDist_le_of_isExchangeSeq hseq)
    (not_le_of_gt (ENat.natCast_lt_top seq.length))

/-- Whenever `exchangeDist M P₁ P₂ < ⊤`, there exists an exchange sequence attaining it. -/
theorem exists_isExchangeSeq_length_eq_exchangeDist (hlt : exchangeDist M P₁ P₂ < ⊤) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧ (seq.length : ℕ∞) = exchangeDist M P₁ P₂ := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
  by_contra! hno
  have hge : (n + 1 : ℕ∞) ≤ exchangeDist M P₁ P₂ := le_iInf₂ fun seq hseq ↦ by
    have hle : (n : ℕ∞) ≤ seq.length := hn ▸ exchangeDist_le_of_isExchangeSeq hseq
    have hne : (seq.length : ℕ∞) ≠ n := hn ▸ hno seq hseq
    exact_mod_cast Nat.succ_le_of_lt
      (lt_of_le_of_ne (Nat.cast_le.mp hle) fun heq ↦ hne (congr_arg Nat.cast heq.symm))
  have hbad : n + 1 ≤ n := by exact_mod_cast (hn ▸ hge : (n + 1 : ℕ∞) ≤ (n : ℕ∞))
  omega

lemma exchangeDist_le_add (M : Matroid α) (P₁ P₂ P₃ : Set α × Set α) :
    exchangeDist M P₁ P₃ ≤ exchangeDist M P₁ P₂ + exchangeDist M P₂ P₃ := by
  rcases eq_top_or_lt_top (exchangeDist M P₁ P₂) with h₁₂ | h₁₂
  · simp [h₁₂]
  · rcases eq_top_or_lt_top (exchangeDist M P₂ P₃) with h₂₃ | h₂₃
    · simp [h₂₃]
    · obtain ⟨s₁, hs₁, hl₁⟩ := exists_isExchangeSeq_length_eq_exchangeDist h₁₂
      obtain ⟨s₂, hs₂, hl₂⟩ := exists_isExchangeSeq_length_eq_exchangeDist h₂₃
      rw [← hl₁, ← hl₂, ← ENat.natCast_add, ← List.length_append]
      exact exchangeDist_le_of_isExchangeSeq (hs₁.append hs₂)

/-- Two basis pairs `P₁` and `P₂` of `M` are equivalent if `exchangeDist M P₁ P₂ < ⊤`. -/
def AreEquivalent (M : Matroid α) (P₁ P₂ : Set α × Set α) : Prop :=
  exchangeDist M P₁ P₂ < ⊤

lemma areEquivalent_def (M : Matroid α) (P₁ P₂ : Set α × Set α) :
    AreEquivalent M P₁ P₂ = (exchangeDist M P₁ P₂ < ⊤) := rfl
@[simp, grind =] lemma areEquivalent_iff :
    AreEquivalent M P₁ P₂ ↔ exchangeDist M P₁ P₂ < ⊤ := Iff.rfl

/-- Two pairs are equivalent iff a valid exchange sequence connects them. -/
theorem areEquivalent_iff_exists_isExchangeSeq :
    AreEquivalent M P₁ P₂ ↔ ∃ seq, IsExchangeSeq M P₁ seq P₂ := by
  rw [AreEquivalent, lt_top_iff_ne_top, Ne, exchangeDist_eq_top_iff, not_not]

lemma AreEquivalent.isBasisPair_left (h : AreEquivalent M P₁ P₂) : IsBasisPair M P₁ :=
  (areEquivalent_iff_exists_isExchangeSeq.mp h).choose_spec.isBasisPair_left
lemma AreEquivalent.isBasisPair_right (h : AreEquivalent M P₁ P₂) : IsBasisPair M P₂ :=
  (areEquivalent_iff_exists_isExchangeSeq.mp h).choose_spec.isBasisPair_right
lemma AreEquivalent.areCompatible (h : AreEquivalent M P₁ P₂) : AreCompatible P₁ P₂ :=
  (areEquivalent_iff_exists_isExchangeSeq.mp h).choose_spec.areCompatible
lemma AreEquivalent.refl (hP : IsBasisPair M P) : AreEquivalent M P P :=
  areEquivalent_iff_exists_isExchangeSeq.mpr ⟨[], .nil hP⟩
@[symm] lemma AreEquivalent.symm (h : AreEquivalent M P₁ P₂) : AreEquivalent M P₂ P₁ := by
  obtain ⟨seq, hseq⟩ := areEquivalent_iff_exists_isExchangeSeq.mp h
  exact areEquivalent_iff_exists_isExchangeSeq.mpr ⟨_, hseq.reverse⟩
@[trans] lemma AreEquivalent.trans (h₁₂ : AreEquivalent M P₁ P₂) (h₂₃ : AreEquivalent M P₂ P₃) :
    AreEquivalent M P₁ P₃ := by
  obtain ⟨s₁, hs₁⟩ := areEquivalent_iff_exists_isExchangeSeq.mp h₁₂
  obtain ⟨s₂, hs₂⟩ := areEquivalent_iff_exists_isExchangeSeq.mp h₂₃
  exact areEquivalent_iff_exists_isExchangeSeq.mpr ⟨_, hs₁.append hs₂⟩

/-- Weighted exchange distance between `P₁` and `P₂` in `M` with respect to `w : α → ℝ`. -/
noncomputable def weightedExchangeDist (M : Matroid α) (w : α → ℝ)
    (P₁ P₂ : Set α × Set α) : ℝ≥0∞ :=
  ⨅ (seq : List (α × α)) (_ : IsExchangeSeq M P₁ seq P₂), ENNReal.ofReal (seqWeight w seq)

lemma weightedExchangeDist_def (M : Matroid α) (w : α → ℝ) (P₁ P₂ : Set α × Set α) :
    weightedExchangeDist M w P₁ P₂ =
      ⨅ (seq : List (α × α)) (_ : IsExchangeSeq M P₁ seq P₂),
        ENNReal.ofReal (seqWeight w seq) := rfl
lemma weightedExchangeDist_le_of_isExchangeSeq (w : α → ℝ) {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) :
    weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (seqWeight w seq) := iInf₂_le seq h

/-- `weightedExchangeDist M w P₁ P₂ = ⊤` iff no exchange sequence connects `P₁` to `P₂`. -/
theorem weightedExchangeDist_eq_top_iff (w : α → ℝ) :
    weightedExchangeDist M w P₁ P₂ = ⊤ ↔ ¬ ∃ seq, IsExchangeSeq M P₁ seq P₂ := by
  refine ⟨fun htop ⟨seq, hseq⟩ ↦ ?_, fun hne ↦ by simp [weightedExchangeDist, not_exists.mp hne]⟩
  exact absurd (htop ▸ weightedExchangeDist_le_of_isExchangeSeq w hseq)
    (not_le_of_gt ENNReal.ofReal_lt_top)

lemma weightedExchangeDist_lt_top_iff (w : α → ℝ) :
    weightedExchangeDist M w P₁ P₂ < ⊤ ↔ AreEquivalent M P₁ P₂ := by
  rw [lt_top_iff_ne_top, Ne, weightedExchangeDist_eq_top_iff, not_not,
    areEquivalent_iff_exists_isExchangeSeq]

lemma weightedExchangeDist_comm (M : Matroid α) (w : α → ℝ) (P₁ P₂ : Set α × Set α) :
    weightedExchangeDist M w P₁ P₂ = weightedExchangeDist M w P₂ P₁ :=
  le_antisymm
    (le_iInf₂ fun _ h ↦ by simpa using weightedExchangeDist_le_of_isExchangeSeq w h.reverse)
    (le_iInf₂ fun _ h ↦ by simpa using weightedExchangeDist_le_of_isExchangeSeq w h.reverse)

/-- Under constant weight `1`, `weightedExchangeDist` equals `2 * exchangeDist`. -/
theorem weightedExchangeDist_const_one (M : Matroid α) (P₁ P₂ : Set α × Set α) :
    weightedExchangeDist M (fun _ ↦ (1 : ℝ)) P₁ P₂ = 2 * (exchangeDist M P₁ P₂ : ℝ≥0∞) := by
  by_cases hex : ∃ seq, IsExchangeSeq M P₁ seq P₂
  · obtain ⟨seq₀, hseq₀, hlen₀⟩ := exists_isExchangeSeq_length_eq_exchangeDist
      (lt_top_iff_ne_top.mpr (mt exchangeDist_eq_top_iff.mp (not_not.mpr hex)))
    have hcast : ∀ s : List (α × α),
        ENNReal.ofReal (seqWeight (fun _ ↦ (1 : ℝ)) s) = 2 * ((s.length : ℕ∞) : ℝ≥0∞) := fun s ↦ by
      rw [seqWeight_const_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast, ENat.toENNReal_coe]
    refine le_antisymm ((weightedExchangeDist_le_of_isExchangeSeq _ hseq₀).trans_eq
      (by rw [hcast, hlen₀])) (le_iInf₂ fun s hs ↦ ?_)
    rw [hcast]; gcongr; exact exchangeDist_le_of_isExchangeSeq hs
  · rw [(weightedExchangeDist_eq_top_iff _).mpr hex, exchangeDist_eq_top_iff.mpr hex,
      ENat.toENNReal_top, ENNReal.mul_top (by norm_num)]

/-- Under constant weight `1 / 2`, `weightedExchangeDist` equals `exchangeDist`. -/
theorem weightedExchangeDist_const_half (M : Matroid α) (P₁ P₂ : Set α × Set α) :
    weightedExchangeDist M (fun _ ↦ (1 / 2 : ℝ)) P₁ P₂ = (exchangeDist M P₁ P₂ : ℝ≥0∞) := by
  by_cases hex : ∃ seq, IsExchangeSeq M P₁ seq P₂
  · obtain ⟨seq₀, hseq₀, hlen₀⟩ := exists_isExchangeSeq_length_eq_exchangeDist
      (lt_top_iff_ne_top.mpr (mt exchangeDist_eq_top_iff.mp (not_not.mpr hex)))
    have hcast : ∀ s : List (α × α),
        ENNReal.ofReal (seqWeight (fun _ ↦ (1 / 2 : ℝ)) s) = ((s.length : ℕ∞) : ℝ≥0∞) :=
      fun s ↦ by rw [seqWeight_const_half, ENNReal.ofReal_natCast, ENat.toENNReal_coe]
    refine le_antisymm ((weightedExchangeDist_le_of_isExchangeSeq _ hseq₀).trans_eq
      (by rw [hcast, hlen₀])) (le_iInf₂ fun s hs ↦ ?_)
    rw [hcast]; exact ENat.toENNReal_le.mpr (exchangeDist_le_of_isExchangeSeq hs)
  · rw [(weightedExchangeDist_eq_top_iff _).mpr hex, exchangeDist_eq_top_iff.mpr hex,
      ENat.toENNReal_top]

private def traceStates (P : Set α × Set α) : List (α × α) → List (Set α × Set α)
  | [] => [P]
  | (e, f) :: rest => P :: traceStates (symmExchange P e f) rest

private lemma length_traceStates (P : Set α × Set α) (seq : List (α × α)) :
    (traceStates P seq).length = seq.length + 1 := by
  induction seq generalizing P with | nil => rfl | cons p _ ih => rcases p; simp [traceStates, ih]

private lemma mem_traceStates_isBasisPair {Q R : Set α × Set α} {seq : List (α × α)}
    (h : IsExchangeSeq M Q seq P₂) (hR : R ∈ traceStates Q seq) :
    IsBasisPair M R ∧ R.1 ∪ R.2 = Q.1 ∪ Q.2 := by
  induction h with
  | nil hQ => simp only [traceStates, List.mem_singleton] at hR; subst hR; exact ⟨hQ, rfl⟩
  | cons hQ hf _ ih =>
    rcases List.mem_cons.mp hR with rfl | hR
    · exact ⟨hQ, rfl⟩
    · exact ⟨(ih hR).1, (ih hR).2.trans hf.areCompatible_symmExchange.symm⟩

private lemma exists_suffix_of_mem_traceStates {w : α → ℝ} {Q R : Set α × Set α}
    {seq : List (α × α)} (h : IsExchangeSeq M Q seq P₂) (hw : ∀ x ∈ Q.1 ∪ Q.2, 0 ≤ w x)
    (hR : R ∈ traceStates Q seq) :
    ∃ seq', seq'.length ≤ seq.length ∧ IsExchangeSeq M R seq' P₂ ∧
      seqWeight w seq' ≤ seqWeight w seq := by
  induction h with
  | nil hQ =>
    simp only [traceStates, List.mem_singleton] at hR; subst hR; exact ⟨[], le_rfl, .nil hQ, le_rfl⟩
  | cons hQ hf hrest ih =>
    rcases List.mem_cons.mp hR with rfl | hR
    · exact ⟨_, le_rfl, .cons hQ hf hrest, le_rfl⟩
    · obtain ⟨seq', hlen, hseq', hw'⟩ := ih (hf.areCompatible_symmExchange ▸ hw) hR
      have he := hw _ (Or.inl hf.mem_fst); have hf₀ := hw _ (Or.inr hf.mem_snd)
      exact ⟨seq', hlen.trans (Nat.le_succ _), hseq', by simp only [seqWeight_cons]; linarith⟩

private lemma exists_shorter_of_not_nodup {w : α → ℝ} {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x)
    (hnd : ¬ (traceStates P₁ seq).Nodup) :
    ∃ seq', seq'.length < seq.length ∧ IsExchangeSeq M P₁ seq' P₂ ∧
      seqWeight w seq' ≤ seqWeight w seq := by
  induction h with
  | nil => exact absurd (List.nodup_singleton _) hnd
  | @cons P Q e f rest hP hf hrest ih =>
    rw [traceStates, List.nodup_cons, not_and_or, not_not] at hnd
    rcases hnd with hmem | hnd'
    · obtain ⟨seq', hlen, hseq', hw'⟩ :=
        exists_suffix_of_mem_traceStates hrest (hf.areCompatible_symmExchange ▸ hw) hmem
      have he := hw e (Or.inl hf.mem_fst); have hf₀ := hw f (Or.inr hf.mem_snd)
      exact ⟨seq', Nat.lt_succ_of_le hlen, hseq', by simp only [seqWeight_cons]; linarith⟩
    · obtain ⟨rest', hlen, hrest', hw'⟩ := ih (hf.areCompatible_symmExchange ▸ hw) hnd'
      exact ⟨(e, f) :: rest', Nat.succ_lt_succ hlen, .cons hP hf hrest',
        by simp only [seqWeight_cons]; linarith⟩

private lemma exists_nodup_isExchangeSeq {w : α → ℝ} {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq', (traceStates P₁ seq').Nodup ∧ IsExchangeSeq M P₁ seq' P₂ ∧
      seqWeight w seq' ≤ seqWeight w seq := by
  classical
  suffices ∀ n (s : List (α × α)), s.length ≤ n → IsExchangeSeq M P₁ s P₂ →
      ∃ seq', (traceStates P₁ seq').Nodup ∧ IsExchangeSeq M P₁ seq' P₂ ∧
        seqWeight w seq' ≤ seqWeight w s from this seq.length seq le_rfl h
  intro n; induction n with
  | zero =>
    intro s hs hseq; cases List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hs)
    exact ⟨[], List.nodup_singleton _, hseq, le_rfl⟩
  | succ n ih =>
    intro s hs hseq; by_cases hnd : (traceStates P₁ s).Nodup
    · exact ⟨s, hnd, hseq, le_rfl⟩
    · obtain ⟨s', hlt, hs', hw'⟩ := exists_shorter_of_not_nodup hseq hw hnd
      obtain ⟨seq'', hnd'', hseq'', hw''⟩ := ih s' (Nat.lt_succ_iff.mp (hlt.trans_le hs)) hs'
      exact ⟨seq'', hnd'', hseq'', hw''.trans hw'⟩

private lemma finite_lists_bounded {S : Set (α × α)} (hS : S.Finite) :
    ∀ k : ℕ, {l : List (α × α) | l.length ≤ k ∧ ∀ p ∈ l, p ∈ S}.Finite
  | 0 => (finite_singleton ([] : List (α × α))).subset fun l hl ↦
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl.1)
  | k + 1 =>
      ((finite_singleton []).union (hS.image2 (· :: ·) (finite_lists_bounded hS k))).subset <| by
        rintro (_ | ⟨p, rest⟩) ⟨hlen, hmem⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨p, hmem p List.mem_cons_self, rest,
            ⟨Nat.le_of_succ_le_succ hlen, fun q hq ↦ hmem q (List.mem_cons_of_mem p hq)⟩, rfl⟩

private lemma isExchangeSeq_pairs_mem_prod {U : Set α} {seq : List (α × α)}
    (h : IsExchangeSeq M P₁ seq P₂) (hU : P₁.1 ∪ P₁.2 ⊆ U) : ∀ p ∈ seq, p ∈ U ×ˢ U := by
  induction h with
  | nil => simp
  | cons _ hf _ ih =>
    exact fun p hp ↦ (List.mem_cons.mp hp).elim
      (fun hp' ↦ hp' ▸ ⟨hU (Or.inl hf.mem_fst), hU (Or.inr hf.mem_snd)⟩)
      (ih (hf.areCompatible_symmExchange.symm.trans_subset hU) p)

/-- In a finite-rank matroid, for any equivalent basis pairs `P₁` and `P₂` and nonnegative weight
function `w` on `P₁.1 ∪ P₁.2`, `weightedExchangeDist M w P₁ P₂` is attained by a cycle-free
exchange sequence. -/
theorem exists_isExchangeSeq_seqWeight_eq_weightedExchangeDist [M.RankFinite] {w : α → ℝ}
    (heq : AreEquivalent M P₁ P₂) (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ∃ seq, IsExchangeSeq M P₁ seq P₂ ∧
      ENNReal.ofReal (seqWeight w seq) = weightedExchangeDist M w P₁ P₂ := by
  classical
  obtain ⟨seq₀, hseq₀⟩ := areEquivalent_iff_exists_isExchangeSeq.mp heq
  let U : Set α := P₁.1 ∪ P₁.2
  have hU : U.Finite := hseq₀.isBasisPair_left.finite_union
  let Bset : Set (Set α × Set α) := {Q | IsBasisPair M Q ∧ Q.1 ∪ Q.2 = U}
  have hBfin : Bset.Finite := (hU.powerset.prod hU.powerset).subset fun Q hQ ↦
    ⟨hQ.2 ▸ subset_union_left, hQ.2 ▸ subset_union_right⟩
  have hnodup_len : ∀ s, (traceStates P₁ s).Nodup → IsExchangeSeq M P₁ s P₂ →
      s.length ≤ Bset.ncard := fun s hnd hs ↦ by
    have hcard := Finset.card_le_card (s := (traceStates P₁ s).toFinset) (t := hBfin.toFinset)
      fun Q hQ ↦ hBfin.mem_toFinset.mpr (mem_traceStates_isBasisPair hs (List.mem_toFinset.mp hQ))
    rw [List.card_toFinset, hnd.dedup, length_traceStates, ← ncard_eq_toFinset_card Bset hBfin]
      at hcard; omega
  let Cand : Set (List (α × α)) :=
    {s | (s.length ≤ Bset.ncard ∧ ∀ p ∈ s, p ∈ U ×ˢ U) ∧ IsExchangeSeq M P₁ s P₂}
  have hCand_fin : Cand.Finite :=
    (finite_lists_bounded (hU.prod hU) Bset.ncard).subset fun s hs ↦ hs.1
  obtain ⟨s₀', hnd₀, hs₀', _⟩ := exists_nodup_isExchangeSeq hseq₀ hw
  obtain ⟨seq_min, hmem_min, hmin⟩ := Finset.exists_min_image hCand_fin.toFinset
    (fun s ↦ seqWeight w s) (hCand_fin.toFinset_nonempty.mpr
      ⟨s₀', ⟨hnodup_len s₀' hnd₀ hs₀', isExchangeSeq_pairs_mem_prod hs₀' Subset.rfl⟩, hs₀'⟩)
  have hseq_min : IsExchangeSeq M P₁ seq_min P₂ := (hCand_fin.mem_toFinset.mp hmem_min).2
  refine ⟨seq_min, hseq_min, le_antisymm (le_iInf₂ fun s hs ↦ ?_)
    (weightedExchangeDist_le_of_isExchangeSeq w hseq_min)⟩
  obtain ⟨s', hnd', hs', hws'⟩ := exists_nodup_isExchangeSeq hs hw
  exact ENNReal.ofReal_le_ofReal ((hmin s' (hCand_fin.mem_toFinset.mpr
    ⟨⟨hnodup_len s' hnd' hs', isExchangeSeq_pairs_mem_prod hs' Subset.rfl⟩, hs'⟩)).trans hws')

end CountsAndWeights

/-! ### 4. Strictly monotone exchange sequences -/

section StrictlyMonotone

variable {α : Type*} {M : Matroid α} {T P P₁ P₂ P₃ : Set α × Set α} {e f : α}

/-- An exchange sequence is strictly monotone with respect to `T` if at each step `(e, f)` from
`P`, `e ∈ P.1 \ T.1` and `f ∈ P.2 ∩ T.1` (equivalently, `(P'.1 \ T.1).ncard` strictly decreases in
finite rank). -/
inductive IsStrictlyMonotoneSeq (M : Matroid α) (T : Set α × Set α) :
    Set α × Set α → List (α × α) → Set α × Set α → Prop
  | nil {P : Set α × Set α} : IsBasisPair M P → IsStrictlyMonotoneSeq M T P [] P
  | cons {P P₂ : Set α × Set α} {e f : α} {rest : List (α × α)} :
      IsBasisPair M P → IsFeasibleExchange M P e f → e ∈ P.1 \ T.1 → f ∈ P.2 ∩ T.1 →
        IsStrictlyMonotoneSeq M T (symmExchange P e f) rest P₂ →
        IsStrictlyMonotoneSeq M T P ((e, f) :: rest) P₂

lemma IsStrictlyMonotoneSeq.isExchangeSeq {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M T P₁ seq P₂) : IsExchangeSeq M P₁ seq P₂ := by
  induction h with | nil hP => exact .nil hP | cons hP hf _ _ _ ih => exact .cons hP hf ih

lemma IsStrictlyMonotoneSeq.single (hP : IsBasisPair M P) (hf : IsFeasibleExchange M P e f)
    (he : e ∈ P.1 \ T.1) (hfT : f ∈ P.2 ∩ T.1) :
    IsStrictlyMonotoneSeq M T P [(e, f)] (symmExchange P e f) :=
  .cons hP hf he hfT (.nil (hf.isBasisPair_symmExchange hP))

lemma IsStrictlyMonotoneSeq.append {seq₁ seq₂ : List (α × α)}
    (h₁ : IsStrictlyMonotoneSeq M T P₁ seq₁ P₂) (h₂ : IsStrictlyMonotoneSeq M T P₂ seq₂ P₃) :
    IsStrictlyMonotoneSeq M T P₁ (seq₁ ++ seq₂) P₃ := by
  induction h₁ with | nil => exact h₂ | cons hP hf he hfT _ ih => exact .cons hP hf he hfT (ih h₂)

/-- In a finite-rank matroid, a feasible symmetric exchange `(e, f)` on a basis pair `P` strictly
decreases `|P.1 \ T.1|` iff `e ∈ P.1 \ T.1` and `f ∈ P.2 ∩ T.1`. -/
theorem ncard_sdiff_symmExchange_lt_iff [M.RankFinite] (hP : IsBasisPair M P)
    (hf : IsFeasibleExchange M P e f) :
    ((symmExchange P e f).1 \ T.1).ncard < (P.1 \ T.1).ncard ↔
      e ∈ P.1 \ T.1 ∧ f ∈ P.2 ∩ T.1 := by
  classical
  have hfin : (P.1 \ T.1).Finite := hP.finite_fst.subset sdiff_subset
  refine ⟨fun hlt ↦ ?_, fun ⟨he, _, hfT⟩ ↦ ?_⟩
  · have hfT : f ∈ T.1 := by
      by_contra hfT
      have hset : (symmExchange P e f).1 \ T.1 = insert f ((P.1 \ T.1) \ {e}) := by
        ext x; simp only [symmExchange_fst, mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind
      have hfnot : f ∉ (P.1 \ T.1) \ {e} := fun h ↦ hf.notMem_fst h.1.1
      have hcard := hset ▸ ncard_insert_of_notMem hfnot (hfin.subset sdiff_subset)
      have hsub : P.1 \ T.1 ⊆ insert e ((P.1 \ T.1) \ {e}) := fun x hx ↦
        if hxe : x = e then Or.inl hxe else Or.inr ⟨hx, hxe⟩
      have hle := (ncard_le_ncard hsub ((hfin.subset sdiff_subset).insert e)).trans
        (ncard_insert_le e _)
      omega
    have heT : e ∉ T.1 := fun heT ↦ by
      have hset : (symmExchange P e f).1 \ T.1 = P.1 \ T.1 := by
        ext x; simp only [symmExchange_fst, mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind
      exact lt_irrefl _ (hset ▸ hlt)
    exact ⟨⟨hf.mem_fst, heT⟩, ⟨hf.mem_snd, hfT⟩⟩
  · have hset : (symmExchange P e f).1 \ T.1 = (P.1 \ T.1) \ {e} := by
      ext x; simp only [symmExchange_fst, mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind
    exact hset ▸ ncard_sdiff_singleton_lt_of_mem he hfin

private lemma isStrictlyMonotoneSeq_elemUseCount_aux {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M T P₁ seq P₂) (hT : IsBasisPair M T) (hc : AreCompatible P₁ T) :
    (∀ x ∉ (P₁.1 ∩ T.2) ∪ (T.1 ∩ P₁.2), elemUseCount seq x = 0) ∧
      ∀ x, elemUseCount seq x ≤ 1 := by
  induction h with
  | nil => exact ⟨fun _ _ ↦ elemUseCount_nil _, fun _ ↦ by simp⟩
  | @cons P Q e f rest hP hf he hfT _ ih =>
    obtain ⟨ih₀, ih₁⟩ := ih (hf.areCompatible_symmExchange.symm.trans hc)
    have heT₂ : e ∈ P.1 ∩ T.2 := by rw [← hc.fst_sdiff_fst hP hT]; exact he
    have hfnotT₂ : f ∉ T.2 := hT.disjoint.notMem_of_mem_left hfT.2
    have henotT₁ : e ∉ T.1 := he.2
    have hDsub : ((symmExchange P e f).1 ∩ T.2) ∪ (T.1 ∩ (symmExchange P e f).2) =
        ((P.1 ∩ T.2) ∪ (T.1 ∩ P.2)) \ {e, f} := by
      ext x; simp only [symmExchange_fst, symmExchange_snd, mem_union, mem_inter_iff,
        mem_insert_iff, mem_sdiff, mem_singleton_iff]; grind
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hne₁ : e ≠ x := fun hxe ↦ hx (Or.inl ⟨hxe ▸ heT₂.1, hxe ▸ heT₂.2⟩)
      have hne₂ : f ≠ x := fun hxf ↦ hx (Or.inr ⟨hxf ▸ hfT.2, hxf ▸ hfT.1⟩)
      rw [elemUseCount_cons_of_ne (p := (e, f)) hne₁ hne₂]
      exact ih₀ x (hDsub ▸ fun hmem ↦ hx hmem.1)
    · by_cases hxef : e = x ∨ f = x
      · rw [elemUseCount_cons_of_eq_or_eq hxef,
          ih₀ x (hDsub ▸ fun hmem ↦ hmem.2 (hxef.imp Eq.symm Eq.symm))]
      · push Not at hxef; rw [elemUseCount_cons_of_ne (p := (e, f)) hxef.1 hxef.2]; exact ih₁ x

lemma IsStrictlyMonotoneSeq.elemUseCount_eq_zero_of_notMem {seq : List (α × α)} {x : α}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) (hx : x ∉ (P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2)) :
    elemUseCount seq x = 0 :=
  (isStrictlyMonotoneSeq_elemUseCount_aux h h.isExchangeSeq.isBasisPair_right
    h.isExchangeSeq.areCompatible).1 x hx

lemma IsStrictlyMonotoneSeq.elemUseCount_le_one {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) (x : α) : elemUseCount seq x ≤ 1 :=
  (isStrictlyMonotoneSeq_elemUseCount_aux h h.isExchangeSeq.isBasisPair_right
    h.isExchangeSeq.areCompatible).2 x

lemma IsStrictlyMonotoneSeq.elemUseCount_le_two {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) (x : α) : elemUseCount seq x ≤ 2 :=
  (h.elemUseCount_le_one x).trans (by omega)

private lemma length_le_of_support_and_le_one [M.RankFinite] {seq : List (α × α)}
    (hseq : IsExchangeSeq M P₁ seq P₂)
    (hout : ∀ x ∉ (P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2), elemUseCount seq x = 0)
    (hle : ∀ x, elemUseCount seq x ≤ 1) : seq.length ≤ M.rank - (P₁.1 ∩ P₂.1).ncard := by
  have h₁ := hseq.isBasisPair_left
  let D : Set α := (P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2)
  have hDU : D ⊆ P₁.1 ∪ P₁.2 := union_subset (inter_subset_left.trans subset_union_left)
    (inter_subset_right.trans subset_union_right)
  have hDfin : D.Finite := h₁.finite_union.subset hDU
  have hDcard : D.ncard = 2 * (M.rank - (P₁.1 ∩ P₂.1).ncard) := by
    change ((P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2)).ncard = _; rw [inter_comm P₂.1 P₁.2]
    exact ncard_cross_inter_union h₁ hseq.isBasisPair_right hseq.areCompatible
  have hsum := two_mul_length_eq_finsum_elemUseCount hseq
  have hzero : (∑ᶠ x ∈ (P₁.1 ∪ P₁.2) \ D, elemUseCount seq x) = 0 :=
    (finsum_mem_congr (s := (P₁.1 ∪ P₁.2) \ D) rfl fun x hx ↦
      hout x (show x ∈ (P₁.1 ∪ P₁.2) \ D from hx).2).trans (finsum_mem_zero _)
  rw [← finsum_mem_add_sdiff hDU h₁.finite_union, hzero, add_zero] at hsum
  have hleD : (∑ᶠ x ∈ D, elemUseCount seq x) ≤ D.ncard := by
    rw [← finsum_mem_const_one_nat hDfin]; exact finsum_mem_nat_le hDfin fun x _ ↦ hle x
  omega

/-- In a finite-rank matroid, an exchange sequence from `P₁` to `P₂` is strictly monotone with
respect to `P₂` iff its length equals `M.rank - (P₁.1 ∩ P₂.1).ncard`. -/
theorem isStrictlyMonotoneSeq_iff_length_eq [M.RankFinite] {seq : List (α × α)} :
    IsStrictlyMonotoneSeq M P₂ P₁ seq P₂ ↔
      IsExchangeSeq M P₁ seq P₂ ∧ seq.length = M.rank - (P₁.1 ∩ P₂.1).ncard := by
  refine ⟨fun h ↦ ⟨h.isExchangeSeq, le_antisymm
    (length_le_of_support_and_le_one h.isExchangeSeq
      (fun _ hx ↦ h.elemUseCount_eq_zero_of_notMem hx) h.elemUseCount_le_one)
    (rank_sub_ncard_inter_le_length h.isExchangeSeq)⟩, ?_⟩
  rintro ⟨hseq, hlen⟩; induction hseq with
  | nil hP => exact .nil hP
  | @cons P Q e f rest hP hf hrest ih =>
    have hQ := hrest.isBasisPair_right
    have hcP : AreCompatible P Q := (IsExchangeSeq.cons hP hf hrest).areCompatible
    have hcP' : AreCompatible (symmExchange P e f) Q := hrest.areCompatible
    have hP' := hrest.isBasisPair_left
    rw [← hcP.ncard_sdiff_fst_eq_rank_sub hP hQ, List.length_cons] at hlen
    have hrest_lb : ((symmExchange P e f).1 \ Q.1).ncard ≤ rest.length :=
      hcP'.ncard_sdiff_fst_eq_rank_sub hP' hQ ▸ rank_sub_ncard_inter_le_length hrest
    have hstep_sub : P.1 \ Q.1 ⊆ insert e ((symmExchange P e f).1 \ Q.1) := fun x hx ↦ by
      by_cases hxe : x = e
      · exact Or.inl hxe
      · exact Or.inr ⟨Or.inr ⟨hx.1, hxe⟩, hx.2⟩
    have hstep_le :=
      (ncard_le_ncard hstep_sub ((hP'.finite_fst.subset sdiff_subset).insert e)).trans
        (ncard_insert_le e _)
    have hlt : ((symmExchange P e f).1 \ Q.1).ncard < (P.1 \ Q.1).ncard := by omega
    obtain ⟨he, hfQ⟩ := (ncard_sdiff_symmExchange_lt_iff (T := Q) hP hf).mp hlt
    exact .cons hP hf he hfQ (ih (by rw [← hcP'.ncard_sdiff_fst_eq_rank_sub hP' hQ]; omega))

/-- Equivalence of strict monotonicity from `P₁` to `P₂` with using only elements of
`(P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2)` and each element at most once. -/
theorem isStrictlyMonotoneSeq_iff_elemUseCount [M.RankFinite] {seq : List (α × α)} :
    IsStrictlyMonotoneSeq M P₂ P₁ seq P₂ ↔
      IsExchangeSeq M P₁ seq P₂ ∧
        (∀ x ∉ (P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2), elemUseCount seq x = 0) ∧
        ∀ x, elemUseCount seq x ≤ 1 :=
  ⟨fun h ↦ ⟨h.isExchangeSeq, fun _ hx ↦ h.elemUseCount_eq_zero_of_notMem hx,
      h.elemUseCount_le_one⟩,
    fun ⟨hseq, hout, hle⟩ ↦ isStrictlyMonotoneSeq_iff_length_eq.mpr
      ⟨hseq, le_antisymm (length_le_of_support_and_le_one hseq hout hle)
        (rank_sub_ncard_inter_le_length hseq)⟩⟩

lemma IsStrictlyMonotoneSeq.length_eq [M.RankFinite] {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) : seq.length = M.rank - (P₁.1 ∩ P₂.1).ncard :=
  (isStrictlyMonotoneSeq_iff_length_eq.mp h).2

lemma IsStrictlyMonotoneSeq.length_le_rank [M.RankFinite] {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) : seq.length ≤ M.rank := h.length_eq ▸ Nat.sub_le _ _

/-- Every strictly monotone exchange sequence from `P₁` to `P₂` in a finite-rank matroid attains
`exchangeDist M P₁ P₂`. -/
theorem IsStrictlyMonotoneSeq.cast_length_eq_exchangeDist [M.RankFinite] {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) : (seq.length : ℕ∞) = exchangeDist M P₁ P₂ := by
  refine le_antisymm (le_iInf₂ fun seq' hseq' ↦ ?_)
    (exchangeDist_le_of_isExchangeSeq h.isExchangeSeq)
  rw [h.length_eq]; exact_mod_cast rank_sub_ncard_inter_le_length hseq'

/-- Every strictly monotone exchange sequence from `P₁` to `P₂` in a finite-rank matroid has weight
`setWeight w (symmDiff P₁.1 P₂.1)`. -/
theorem IsStrictlyMonotoneSeq.seqWeight_eq_setWeight_symmDiff [M.RankFinite] (w : α → ℝ)
    {seq : List (α × α)} (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) :
    seqWeight w seq = setWeight w (symmDiff P₁.1 P₂.1) := by
  have hseq := h.isExchangeSeq; have h₁ := hseq.isBasisPair_left
  let D : Set α := (P₁.1 ∩ P₂.2) ∪ (P₂.1 ∩ P₁.2)
  have hDU : D ⊆ P₁.1 ∪ P₁.2 := union_subset (inter_subset_left.trans subset_union_left)
    (inter_subset_right.trans subset_union_right)
  rw [hseq.areCompatible.symmDiff_fst_eq h₁ hseq.isBasisPair_right,
    seqWeight_eq_finsum_elemUseCount w hseq, ← finsum_mem_add_sdiff hDU h₁.finite_union]
  have hzero : (∑ᶠ x ∈ (P₁.1 ∪ P₁.2) \ D, (elemUseCount seq x : ℝ) * w x) = 0 :=
    (finsum_mem_congr (s := (P₁.1 ∪ P₁.2) \ D) rfl fun x hx ↦ by
      rw [h.elemUseCount_eq_zero_of_notMem (show x ∈ (P₁.1 ∪ P₁.2) \ D from hx).2,
        Nat.cast_zero, zero_mul]).trans (finsum_mem_zero _)
  rw [hzero, add_zero, setWeight_def]; refine finsum_mem_congr rfl fun x hx ↦ ?_
  have hx' : x ∈ (P₁.1 ∩ P₂.2) ∪ (P₁.2 ∩ P₂.1) := by simpa [D, inter_comm P₁.2 P₂.1] using hx
  rw [le_antisymm (h.elemUseCount_le_one x) (hseq.one_le_elemUseCount hx'), Nat.cast_one, one_mul]

lemma IsStrictlyMonotoneSeq.seqWeight_le_setWeight_union [M.RankFinite] {w : α → ℝ}
    {seq : List (α × α)} (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) : seqWeight w seq ≤ setWeight w (P₁.1 ∪ P₁.2) := by
  rw [h.seqWeight_eq_setWeight_symmDiff w]
  have hsub : symmDiff P₁.1 P₂.1 ⊆ P₁.1 ∪ P₁.2 := by
    rw [h.isExchangeSeq.areCompatible.symmDiff_fst_eq h.isExchangeSeq.isBasisPair_left
      h.isExchangeSeq.isBasisPair_right]
    exact union_subset (inter_subset_left.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)
  exact setWeight_mono hsub h.isExchangeSeq.isBasisPair_left.finite_union hw

/-- For nonnegative weights on `P₁.1 ∪ P₁.2`, a strictly monotone exchange sequence from `P₁` to
`P₂` attains `weightedExchangeDist M w P₁ P₂`. -/
theorem IsStrictlyMonotoneSeq.weightedExchangeDist_eq [M.RankFinite] {w : α → ℝ}
    {seq : List (α × α)} (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂)
    (hw : ∀ x ∈ P₁.1 ∪ P₁.2, 0 ≤ w x) :
    ENNReal.ofReal (seqWeight w seq) = weightedExchangeDist M w P₁ P₂ := by
  refine le_antisymm (le_iInf₂ fun seq' hseq' ↦ ENNReal.ofReal_le_ofReal ?_)
    (weightedExchangeDist_le_of_isExchangeSeq w h.isExchangeSeq)
  rw [h.seqWeight_eq_setWeight_symmDiff w]; exact setWeight_symmDiff_le_seqWeight hseq' hw

private lemma isStrictlyMonotoneSeq_congr_target {T₁ T₂ : Set α × Set α} {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M T₁ P₁ seq P₂)
    (hcong : ∀ x, elemUseCount seq x ≠ 0 → (x ∈ T₁.1 ↔ x ∈ T₂.1)) :
    IsStrictlyMonotoneSeq M T₂ P₁ seq P₂ := by
  induction h with
  | nil hP => exact .nil hP
  | @cons P Q e f rest hP hf he hfT _ ih =>
    have he_ne : elemUseCount ((e, f) :: rest) e ≠ 0 := by
      rw [elemUseCount_cons_of_eq_or_eq (Or.inl rfl)]; omega
    have hf_ne : elemUseCount ((e, f) :: rest) f ≠ 0 := by
      rw [elemUseCount_cons_of_eq_or_eq (Or.inr rfl)]; omega
    refine .cons hP hf ⟨he.1, mt (hcong e he_ne).mpr he.2⟩
      ⟨hfT.1, (hcong f hf_ne).mp hfT.2⟩ (ih fun x hx ↦ hcong x fun h0 ↦ ?_)
    by_cases hxe : e = x ∨ f = x
    · rw [elemUseCount_cons_of_eq_or_eq hxe] at h0; omega
    · push Not at hxe; rw [elemUseCount_cons_of_ne (p := (e, f)) hxe.1 hxe.2] at h0; exact hx h0

private lemma isStrictlyMonotoneSeq_reverse_aux {Q R : Set α × Set α} {s : List (α × α)}
    (hs : IsStrictlyMonotoneSeq M T Q s R) (hTR : R = T) :
    IsStrictlyMonotoneSeq M Q T (s.reverse.map Prod.swap) Q := by
  induction hs with
  | nil hP => subst hTR; exact .nil hP
  | @cons P Q' e f rest hP hf he hfT hrest ih =>
    subst hTR
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, Prod.swap_prod_mk]
    let P' := symmExchange P e f
    have hQ' : IsBasisPair M Q' := hrest.isExchangeSeq.isBasisPair_right
    have he_zero : elemUseCount rest e = 0 := hrest.elemUseCount_eq_zero_of_notMem fun h ↦
      h.elim (fun ⟨heP', _⟩ ↦ by simp [hf.ne] at heP') (fun ⟨heQ', _⟩ ↦ he.2 heQ')
    have hf_zero : elemUseCount rest f = 0 := hrest.elemUseCount_eq_zero_of_notMem fun h ↦
      h.elim (fun ⟨_, hfQ'₂⟩ ↦ hQ'.disjoint.notMem_of_mem_left hfT.2 hfQ'₂)
        (fun ⟨_, hfP'₂⟩ ↦ by simp [hf.ne.symm] at hfP'₂)
    have ihP : IsStrictlyMonotoneSeq M P Q' (rest.reverse.map Prod.swap) P' :=
      isStrictlyMonotoneSeq_congr_target (ih rfl) fun x hx ↦ by
        rw [elemUseCount_map_swap, elemUseCount_reverse] at hx
        simp [show x ≠ e from fun h ↦ hx (h ▸ he_zero), show x ≠ f from fun h ↦ hx (h ▸ hf_zero)]
    have hsingle := IsStrictlyMonotoneSeq.single (T := P)
      (hf.isBasisPair_symmExchange hP) (hf.reverse hP)
      ⟨mem_insert f _, hf.notMem_fst⟩ ⟨mem_insert e _, hf.mem_fst⟩
    rw [hf.symmExchange_cancel] at hsingle; exact ihP.append hsingle

/-- Reversing a strictly monotone exchange sequence from `P₁` to `P₂` yields a strictly monotone
exchange sequence from `P₂` to `P₁`. -/
theorem IsStrictlyMonotoneSeq.reverse {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M P₂ P₁ seq P₂) :
    IsStrictlyMonotoneSeq M P₁ P₂ (seq.reverse.map Prod.swap) P₁ :=
  isStrictlyMonotoneSeq_reverse_aux h rfl

/-- Swapping colors in both endpoint pairs and every exchange step preserves strict monotonicity. -/
theorem IsStrictlyMonotoneSeq.swap_colors {seq : List (α × α)}
    (h : IsStrictlyMonotoneSeq M T P₁ seq P₂) (hT : IsBasisPair M T) (hc : AreCompatible P₁ T) :
    IsStrictlyMonotoneSeq M (T.2, T.1) (P₁.2, P₁.1) (seq.map Prod.swap) (P₂.2, P₂.1) := by
  induction h with
  | nil hP => exact .nil hP.swap
  | @cons P Q e f rest hP hf he hfT _ ih =>
    exact .cons hP.swap hf.swap_colors ⟨hfT.1, hT.disjoint.notMem_of_mem_left hfT.2⟩
      (by rw [← hc.fst_sdiff_fst hP hT]; exact he)
      (ih (hf.areCompatible_symmExchange.symm.trans hc))

end StrictlyMonotone

/-! ### 5. Conjectures of White, Gabow, Hamidoune, and Bérczi–Mátravölgyi–Schwarcz -/

section Conjectures

variable {α : Type*}

/-- **White's Conjecture** (1980) for a matroid `M`: two basis pairs of `M` are equivalent under
symmetric exchanges if and only if they are compatible. -/
def WhiteConjecture (M : Matroid α) : Prop :=
  ∀ P₁ P₂, IsBasisPair M P₁ → IsBasisPair M P₂ →
    (AreEquivalent M P₁ P₂ ↔ AreCompatible P₁ P₂)

lemma whiteConjecture_def (M : Matroid α) : WhiteConjecture M =
    (∀ P₁ P₂, IsBasisPair M P₁ → IsBasisPair M P₂ →
      (AreEquivalent M P₁ P₂ ↔ AreCompatible P₁ P₂)) := rfl
lemma whiteConjecture_iff {M : Matroid α} : WhiteConjecture M ↔
    ∀ P₁ P₂, IsBasisPair M P₁ → IsBasisPair M P₂ →
      (AreEquivalent M P₁ P₂ ↔ AreCompatible P₁ P₂) := Iff.rfl

/-- **Gabow's Conjecture** (1976) for a matroid `M`: for any pair `(R, B)` of disjoint bases of `M`,
there exists a symmetric exchange sequence of length `M.rank` transforming `(R, B)` into `(B, R)`.
-/
def GabowConjecture (M : Matroid α) : Prop :=
  ∀ R B, IsBasisPair M (R, B) → ∃ seq, IsExchangeSeq M (R, B) seq (B, R) ∧ seq.length = M.rank

lemma gabowConjecture_def (M : Matroid α) : GabowConjecture M =
    (∀ R B, IsBasisPair M (R, B) →
      ∃ seq, IsExchangeSeq M (R, B) seq (B, R) ∧ seq.length = M.rank) := rfl
lemma gabowConjecture_iff {M : Matroid α} : GabowConjecture M ↔
    ∀ R B, IsBasisPair M (R, B) →
      ∃ seq, IsExchangeSeq M (R, B) seq (B, R) ∧ seq.length = M.rank := Iff.rfl

lemma IsExchangeSeq.rank_le_length_of_swap {M : Matroid α} [M.RankFinite] {R B : Set α}
    {seq : List (α × α)} (h : IsExchangeSeq M (R, B) seq (B, R)) : M.rank ≤ seq.length := by
  have hlb := rank_sub_ncard_inter_le_length h
  rwa [h.isBasisPair_left.disjoint.inter_eq, ncard_empty, Nat.sub_zero] at hlb

lemma IsExchangeSeq.length_le_rank_iff_eq_of_swap {M : Matroid α} [M.RankFinite] {R B : Set α}
    {seq : List (α × α)} (h : IsExchangeSeq M (R, B) seq (B, R)) :
    seq.length ≤ M.rank ↔ seq.length = M.rank :=
  ⟨fun hle ↦ le_antisymm hle h.rank_le_length_of_swap, le_of_eq⟩

/-- **Hamidoune's Conjecture** for a matroid `M`: the exchange distance of any two compatible basis
pairs of `M` is at most `M.rank`. -/
def HamidouneConjecture (M : Matroid α) : Prop :=
  ∀ P₁ P₂, IsBasisPair M P₁ → IsBasisPair M P₂ → AreCompatible P₁ P₂ →
    exchangeDist M P₁ P₂ ≤ M.rank

lemma hamidouneConjecture_def (M : Matroid α) : HamidouneConjecture M =
    (∀ P₁ P₂, IsBasisPair M P₁ → IsBasisPair M P₂ → AreCompatible P₁ P₂ →
      exchangeDist M P₁ P₂ ≤ M.rank) := rfl
lemma hamidouneConjecture_iff {M : Matroid α} : HamidouneConjecture M ↔
    ∀ P₁ P₂, IsBasisPair M P₁ → IsBasisPair M P₂ → AreCompatible P₁ P₂ →
      exchangeDist M P₁ P₂ ≤ M.rank := Iff.rfl

/-- **Weighted Hamidoune Conjecture** (Bérczi–Mátravölgyi–Schwarcz) for a matroid `M`: for any
compatible basis pairs `P₁` and `P₂` of `M` and any weight function `w : α → ℝ` nonnegative on
`M.E`, `weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2))`. -/
def WeightedHamidouneConjecture (M : Matroid α) : Prop :=
  ∀ P₁ P₂ (w : α → ℝ), IsBasisPair M P₁ → IsBasisPair M P₂ → AreCompatible P₁ P₂ →
    (∀ x ∈ M.E, 0 ≤ w x) →
    weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2))

lemma weightedHamidouneConjecture_def (M : Matroid α) : WeightedHamidouneConjecture M =
    (∀ P₁ P₂ (w : α → ℝ), IsBasisPair M P₁ → IsBasisPair M P₂ → AreCompatible P₁ P₂ →
      (∀ x ∈ M.E, 0 ≤ w x) →
      weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2))) := rfl
lemma weightedHamidouneConjecture_iff {M : Matroid α} : WeightedHamidouneConjecture M ↔
    ∀ P₁ P₂ (w : α → ℝ), IsBasisPair M P₁ → IsBasisPair M P₂ → AreCompatible P₁ P₂ →
      (∀ x ∈ M.E, 0 ≤ w x) →
      weightedExchangeDist M w P₁ P₂ ≤ ENNReal.ofReal (setWeight w (P₁.1 ∪ P₁.2)) := Iff.rfl

/-- Specializing `WeightedHamidouneConjecture M` to `w ≡ 1` yields `HamidouneConjecture M` on any
finite-rank matroid `M`. -/
theorem WeightedHamidouneConjecture.hamidouneConjecture {M : Matroid α} [M.RankFinite]
    (h : WeightedHamidouneConjecture M) : HamidouneConjecture M := by
  intro P₁ P₂ h₁ h₂ hc
  have hw := h P₁ P₂ (fun _ ↦ (1 : ℝ)) h₁ h₂ hc (fun _ _ ↦ zero_le_one)
  rw [weightedExchangeDist_const_one, h₁.setWeight_const_one_union,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
    ← ENat.toENNReal_coe, ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num),
    ENat.toENNReal_le] at hw
  exact hw

/-- `HamidouneConjecture M` implies `WhiteConjecture M`. -/
theorem HamidouneConjecture.whiteConjecture {M : Matroid α} (h : HamidouneConjecture M) :
    WhiteConjecture M :=
  fun P₁ P₂ h₁ h₂ ↦ ⟨AreEquivalent.areCompatible, fun hc ↦
    (h P₁ P₂ h₁ h₂ hc).trans_lt (ENat.natCast_lt_top M.rank)⟩

/-- On any finite-rank matroid, `HamidouneConjecture M` implies `GabowConjecture M`. -/
theorem HamidouneConjecture.gabowConjecture {M : Matroid α} [M.RankFinite]
    (h : HamidouneConjecture M) : GabowConjecture M := by
  intro R B hRB
  have hd := h (R, B) (B, R) hRB hRB.swap (AreCompatible.self_swap (R, B))
  obtain ⟨seq, hseq, hlen⟩ :=
    exists_isExchangeSeq_length_eq_exchangeDist (hd.trans_lt (ENat.natCast_lt_top M.rank))
  exact ⟨seq, hseq, hseq.length_le_rank_iff_eq_of_swap.mp
    (by exact_mod_cast (hlen ▸ hd : (seq.length : ℕ∞) ≤ M.rank))⟩

end Conjectures

end Papers.arxiv_2211_12750
