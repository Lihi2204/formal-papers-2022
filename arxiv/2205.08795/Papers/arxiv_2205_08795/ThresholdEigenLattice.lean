module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, "Degenerations and order of
   graphs realized by finite abelian groups", arXiv:2205.08795 (v1),
   https://arxiv.org/abs/2205.08795. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08795.AnnihilatorBase
public import Papers.arxiv_2205_08795.ShiftedLattice
public import Papers.arxiv_2205_08795.ThresholdLaplacian

/-!
# Lattice of Threshold Eigenvalue Partitions and Connected Threshold Graph Posets

Poset and distributive-lattice structure of threshold eigenvalue partitions, shifted divisions,
connected finite threshold graphs up to isomorphism, and fixed-order slices for Section 4 of
Rameez Raja, *"Degenerations and order of graphs realized by finite abelian groups"*
(`arXiv:2205.08795v1`), inside `namespace Papers.arxiv_2205_08795`:

1. **Shifted division and threshold eigenvalue lattice**: `toShifted` ($R(Y(\pi))$),
   mutual-inverse laws with `toThresholdDiagram`, `ThresholdEigenDiagram` ($\mathcal{Y}$),
   `orderIsoThresholdEigenDiagram`, locally finite distributive lattice instances, and Schur's
   shifted hook-length formula.
2. **Connected finite threshold graph poset**: the graph-isomorphism quotient
   `ConnThresholdIso` ordered by `SubgraphLE`, polymorphic constructor `toConnThresholdIso`,
   order isomorphisms with `ThresholdEigenDiagram` and `ShiftedYoungDiagram`, edge-count rank
   `ConnThresholdIso.edgeCount`, covering characterization, rank generating function, and Schur's
   shifted hook formula.
3. **Fixed-vertex-count slices and self-duality**: `ConnThresholdIsoOfCard` ($\mathcal{F}_n$)
   and `ThresholdEigenOfCard` ($\mathcal{H}_n$), induced-subposet embeddings, order isomorphisms
   with `Bounded`, cardinalities $2^{n-2}$ ($n \ge 2$) and $1$ ($n = 1$), distributive lattice
   and bounded order instances, and self-duality order isomorphisms.

## Main declarations

- **Shifted division and threshold lattice**: `diagramTrace_toThresholdDiagram_eq_numRows`,
  `isThresholdEigenPartition_toThresholdDiagram`, `toThresholdDiagram_sup`,
  `toThresholdDiagram_inf`, `toShifted`, `rowLen_toShifted`, `numRows_toShifted`,
  `rowLen_toShifted_eq_rowLen_sub`, `mem_toShifted`, `toShifted_toThresholdDiagram`,
  `toThresholdDiagram_toShifted`, `ThresholdEigenDiagram`, `orderIsoThresholdEigenDiagram`,
  `ThresholdEigenDiagram.SaturatedChainTo`, `ThresholdEigenDiagram.saturatedChainCount`,
  `ThresholdEigenDiagram.cast_saturatedChainCount_eq_schur`.
- **Connected finite threshold graph poset**: `ConnThresholdIso`, `toConnThresholdIso`,
  `toConnThresholdIso_eq_iff`, `toConnThresholdIso_le_iff`,
  `ConnThresholdIso.orderIsoThresholdEigenDiagram`,
  `ConnThresholdIso.orderIsoShiftedYoungDiagram`, `ConnThresholdIso.edgeCount`,
  `ConnThresholdIso.covBy_iff_le_and_edgeCount_eq`,
  `ConnThresholdIso.card_edgeCount_eq_coeff_prod`, `ConnThresholdIso.SaturatedChainTo`,
  `ConnThresholdIso.saturatedChainCount`,
  `ConnThresholdIso.cast_saturatedChainCount_eq_schur`.
- **Fixed-order slices and self-duality**: `ConnThresholdIsoOfCard`,
  `toConnThresholdIsoOfCard`, `ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding`,
  `ThresholdEigenOfCard`, `ThresholdEigenOfCard.orderIsoBounded`,
  `ThresholdEigenOfCard.orderIsoBoundedOne`, `ThresholdEigenOfCard.selfDualOrderIso`,
  `ConnThresholdIsoOfCard.orderIsoThresholdEigenOfCard`,
  `ConnThresholdIsoOfCard.selfDualOrderIso`.

## Source correspondence

Source file: `Degenerations.tex` (`arXiv:2205.08795v1`,
Section 4):
- Lines 500--501, 562, 589--599: `isThresholdEigenPartition_toThresholdDiagram`,
  `toShifted`, `toShifted_toThresholdDiagram`, `toThresholdDiagram_toShifted`,
  `ThresholdEigenDiagram`, `orderIsoThresholdEigenDiagram`.
- Lines 552, 562, `\label{thm5}` (lines 566--568), `\label{cr1}` (lines 576--578):
  `ConnThresholdIso`, `toConnThresholdIso`, `toConnThresholdIso_le_iff`,
  `ConnThresholdIso.orderIsoThresholdEigenDiagram`,
  `ConnThresholdIso.orderIsoShiftedYoungDiagram`.
- Lines 583--587 (Corollary 15): `ConnThresholdIsoOfCard`,
  `ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding`, `ThresholdEigenOfCard`,
  `ConnThresholdIsoOfCard.orderIsoThresholdEigenOfCard`,
  `ThresholdEigenOfCard.orderIsoBounded`, `ThresholdEigenOfCard.orderIsoBoundedOne`,
  `ThresholdEigenOfCard.selfDualOrderIso`, `ConnThresholdIsoOfCard.selfDualOrderIso`.
- Lines 600--610 (Remark 4.2): `ConnThresholdIso.edgeCount`,
  `ConnThresholdIso.covBy_iff_le_and_edgeCount_eq`,
  `ConnThresholdIso.card_edgeCount_eq_coeff_prod`.
- Lines 622--635: `ThresholdEigenDiagram.SaturatedChainTo`,
  `ThresholdEigenDiagram.cast_saturatedChainCount_eq_schur`,
  `ConnThresholdIso.SaturatedChainTo`,
  `ConnThresholdIso.cast_saturatedChainCount_eq_schur`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08795

open scoped BigOperators Polynomial Papers.arxiv_2205_08795

/-! ### 1. Shifted Division and the Lattice `ThresholdEigenDiagram` -/

/-- The trace of `toThresholdDiagram S` equals `S.numRows`. -/
@[simp] theorem diagramTrace_toThresholdDiagram_eq_numRows (S : ShiftedYoungDiagram) :
    diagramTrace (toThresholdDiagram S) = S.numRows := by
  rw [diagramTrace_def, card_diag_filter_toThresholdDiagram]

/-- Every Young diagram reconstructed via `toThresholdDiagram` is a threshold eigenvalue
partition. -/
theorem isThresholdEigenPartition_toThresholdDiagram (S : ShiftedYoungDiagram) :
    IsThresholdEigenPartition (toThresholdDiagram S) := by
  rw [isThresholdEigenPartition_iff, diagramTrace_toThresholdDiagram_eq_numRows]
  intro i hi
  rw [rowLen_toThresholdDiagram_of_lt S hi, YoungDiagram.rowLen_transpose,
    colLen_toThresholdDiagram_of_lt S hi]
  omega

private theorem numRows_le_add_rowLen_of_lt {S : ShiftedYoungDiagram} {r : ℕ}
    (hr : r < S.numRows) : S.numRows ≤ r + S.rowLen r := by
  have hdiag : (S.numRows - 1, S.numRows - 1) ∈ toThresholdDiagram S :=
    diag_mem_iff_lt_diagramTrace.mpr
      (by rw [diagramTrace_toThresholdDiagram_eq_numRows]; omega)
  have hcol := YoungDiagram.mem_iff_lt_colLen.mp
    ((toThresholdDiagram S).up_left_mem le_rfl (by omega : r ≤ S.numRows - 1) hdiag)
  rw [colLen_toThresholdDiagram_of_lt S hr] at hcol
  omega

private theorem mem_toThresholdDiagram_ite {S : ShiftedYoungDiagram} {i j : ℕ} :
    (i, j) ∈ toThresholdDiagram S ↔ if i < j then (i, j - 1) ∈ S else (j, i) ∈ S := by
  rw [mem_toThresholdDiagram]
  split_ifs with hij
  · rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
    by_cases hi : i < S.numRows
    · have := numRows_le_add_rowLen_of_lt hi
      exact ⟨fun h ↦ ⟨by omega, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩,
        fun ⟨_, _⟩ ↦ Or.inl ⟨hi, by omega⟩⟩
    · rw [S.rowLen_eq_zero_of_numRows_le (not_lt.mp hi)]; omega
  · rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen]
    by_cases hj : j < S.numRows
    · have := numRows_le_add_rowLen_of_lt hj
      exact ⟨fun h ↦ ⟨not_lt.mp hij, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩,
        fun ⟨_, hi⟩ ↦ Or.inr ⟨hj, hi⟩⟩
    · rw [S.rowLen_eq_zero_of_numRows_le (not_lt.mp hj)]; omega

/-- `toThresholdDiagram` commutes with binary joins `⊔`. -/
@[simp] theorem toThresholdDiagram_sup (S₁ S₂ : ShiftedYoungDiagram) :
    toThresholdDiagram (S₁ ⊔ S₂) = toThresholdDiagram S₁ ⊔ toThresholdDiagram S₂ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_sup, mem_toThresholdDiagram_ite]
  split_ifs <;> simp [← ShiftedYoungDiagram.mem_cells, shiftedCells_sup]

/-- `toThresholdDiagram` commutes with binary meets `⊓`. -/
@[simp] theorem toThresholdDiagram_inf (S₁ S₂ : ShiftedYoungDiagram) :
    toThresholdDiagram (S₁ ⊓ S₂) = toThresholdDiagram S₁ ⊓ toThresholdDiagram S₂ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_inf, mem_toThresholdDiagram_ite]
  split_ifs <;> simp [← ShiftedYoungDiagram.mem_cells, shiftedCells_inf]

/-- Antitonicity of `i ↦ π.colLen i - i` on `Fin (diagramTrace π)`. -/
theorem antitone_colLen_sub (π : YoungDiagram) :
    Antitone (fun i : Fin (diagramTrace π) ↦ π.colLen i.val - i.val) :=
  fun i j hij ↦ show π.colLen j.val - j.val ≤ π.colLen i.val - i.val by
    have := π.colLen_anti i.val j.val hij; have : i.val ≤ j.val := hij; omega

/-- Strict decrease of `i ↦ π.colLen i - i` on `Fin (diagramTrace π)`. -/
theorem strictAnti_colLen_sub (π : YoungDiagram) (i j : Fin (diagramTrace π)) (hij : i < j)
    (_ : 0 < π.colLen i.val - i.val) : π.colLen j.val - j.val < π.colLen i.val - i.val := by
  have := π.colLen_anti i.val j.val hij.le
  have := lt_diagramTrace_iff_lt_colLen.mp j.isLt; have : i.val < j.val := hij; omega

/-- Upper-diagonal shifted division $R(Y(\pi))$ of a Young diagram `π`, whose `i`-th shifted row
has length `π.colLen i - i` for `i < diagramTrace π`. -/
def toShifted (π : YoungDiagram) : ShiftedYoungDiagram :=
  ShiftedYoungDiagram.ofRowLensFin (fun i : Fin (diagramTrace π) ↦ π.colLen i.val - i.val)
    (antitone_colLen_sub π) (strictAnti_colLen_sub π)

/-- Definitional expansion of `toShifted`. -/
theorem toShifted_def (π : YoungDiagram) :
    toShifted π = ShiftedYoungDiagram.ofRowLensFin
      (fun i : Fin (diagramTrace π) ↦ π.colLen i.val - i.val)
      (antitone_colLen_sub π) (strictAnti_colLen_sub π) := (rfl)

@[simp, grind =] theorem rowLen_toShifted (π : YoungDiagram) (i : ℕ) :
    (toShifted π).rowLen i = π.colLen i - i := by
  rw [toShifted_def]
  by_cases hi : i < diagramTrace π
  · exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
  · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)]
    have := not_lt.mp (mt lt_diagramTrace_iff_lt_colLen.mpr hi); omega

@[simp] theorem shape_rowLen_toShifted (π : YoungDiagram) (i : ℕ) :
    (toShifted π).shape.rowLen i = π.colLen i - i := by
  rw [← ShiftedYoungDiagram.rowLen_def, rowLen_toShifted]

@[simp] theorem numRows_toShifted (π : YoungDiagram) :
    (toShifted π).numRows = diagramTrace π := by
  have hiff : ∀ i : ℕ, i < (toShifted π).numRows ↔ i < diagramTrace π := fun i ↦ by
    rw [← ShiftedYoungDiagram.rowLen_pos_iff_lt_numRows, rowLen_toShifted,
      lt_diagramTrace_iff_lt_colLen]
    omega
  have := hiff (toShifted π).numRows; have := hiff (diagramTrace π); omega

/-- For a threshold eigenvalue partition `π` and `i < diagramTrace π`, row `i` of `toShifted π`
has length `π.rowLen i - (i + 1)`. -/
theorem rowLen_toShifted_eq_rowLen_sub {π : YoungDiagram} (hπ : IsThresholdEigenPartition π)
    {i : ℕ} (hi : i < diagramTrace π) :
    (toShifted π).rowLen i = π.rowLen i - (i + 1) := by
  rw [rowLen_toShifted, isThresholdEigenPartition_iff.mp hπ i hi, YoungDiagram.rowLen_transpose]
  omega

/-- Cell membership in `toShifted π`: `(i, j) ∈ toShifted π` iff `i ≤ j` and `j < π.colLen i`. -/
@[grind =] theorem mem_toShifted {π : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ toShifted π ↔ i ≤ j ∧ j < π.colLen i := by
  rw [ShiftedYoungDiagram.mem_iff_lt_add_rowLen, rowLen_toShifted]; omega

@[simp] theorem toShifted_bot : toShifted (⊥ : YoungDiagram) = ⊥ :=
  ShiftedYoungDiagram.rowLen_injective (funext fun i ↦ by simp)

/-- Monotonicity of `toShifted` under Young diagram containment. -/
theorem toShifted_mono {π₁ π₂ : YoungDiagram} (h : π₁ ≤ π₂) :
    toShifted π₁ ≤ toShifted π₂ :=
  fun ⟨_, _⟩ hij ↦ mem_toShifted.mpr ⟨(mem_toShifted.mp hij).1,
    YoungDiagram.mem_iff_lt_colLen.mp
      (h (YoungDiagram.mem_iff_lt_colLen.mpr (mem_toShifted.mp hij).2))⟩

@[simp] theorem toShifted_toThresholdDiagram (S : ShiftedYoungDiagram) :
    toShifted (toThresholdDiagram S) = S := by
  refine ShiftedYoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_toShifted]
  by_cases hi : i < S.numRows
  · rw [colLen_toThresholdDiagram_of_lt S hi]; omega
  · rw [S.rowLen_eq_zero_of_numRows_le (not_lt.mp hi)]
    have hnot : ¬ i < diagramTrace (toThresholdDiagram S) := by
      rwa [diagramTrace_toThresholdDiagram_eq_numRows]
    have := not_lt.mp (mt lt_diagramTrace_iff_lt_colLen.mpr hnot); omega

/-- Reconstructing the threshold Young diagram from `toShifted π` for any threshold eigenvalue
partition `π` recovers `π`. -/
theorem toThresholdDiagram_toShifted {π : YoungDiagram} (hπ : IsThresholdEigenPartition π) :
    toThresholdDiagram (toShifted π) = π := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_toThresholdDiagram, numRows_toShifted]
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · rcases h with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · rw [rowLen_toShifted_eq_rowLen_sub hπ hi] at hj
      have := lt_diagramTrace_iff_lt_rowLen.mp hi
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · rw [rowLen_toShifted] at hi
      have := lt_diagramTrace_iff_lt_colLen.mp hj
      exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  · by_cases hi : i < diagramTrace π
    · refine Or.inl ⟨hi, ?_⟩
      rw [rowLen_toShifted_eq_rowLen_sub hπ hi]
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; omega
    · have hj : j < diagramTrace π := by
        by_contra hnj
        exact lt_irrefl _ (diag_mem_iff_lt_diagramTrace.mp
          (π.up_left_mem (not_lt.mp hi) (not_lt.mp hnj) hmem))
      refine Or.inr ⟨hj, ?_⟩
      rw [rowLen_toShifted]
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem; omega

/-- Subtype of Young diagrams satisfying `IsThresholdEigenPartition`, forming the distributive
lattice of threshold eigenvalue partitions. -/
@[expose] def ThresholdEigenDiagram : Type :=
  {π : YoungDiagram // IsThresholdEigenPartition π}

namespace ThresholdEigenDiagram
/-- Construct an element of `ThresholdEigenDiagram`. -/
def mk (π : YoungDiagram) (h : IsThresholdEigenPartition π) : ThresholdEigenDiagram := ⟨π, h⟩
/-- Underlying Young diagram of `π : ThresholdEigenDiagram`. -/
def val (π : ThresholdEigenDiagram) : YoungDiagram := π.1
/-- Coercion from `ThresholdEigenDiagram` to `YoungDiagram`. -/
instance instCoeOut : CoeOut ThresholdEigenDiagram YoungDiagram := ⟨val⟩
/-- Every `π : ThresholdEigenDiagram` satisfies `IsThresholdEigenPartition`. -/
theorem isThresholdEigenPartition (π : ThresholdEigenDiagram) :
    IsThresholdEigenPartition π.val := π.2
@[simp] theorem val_mk (π : YoungDiagram) (h : IsThresholdEigenPartition π) :
    (mk π h).val = π := (rfl)
@[ext] theorem ext {π₁ π₂ : ThresholdEigenDiagram} (h : π₁.val = π₂.val) : π₁ = π₂ :=
  Subtype.ext h
/-- Partial order on `ThresholdEigenDiagram` induced by cell containment. -/
instance instPartialOrder : PartialOrder ThresholdEigenDiagram :=
  PartialOrder.lift val (fun _ _ ↦ ext)
@[simp, grind =] theorem le_iff {π₁ π₂ : ThresholdEigenDiagram} :
    π₁ ≤ π₂ ↔ π₁.val ≤ π₂.val := Iff.rfl
@[simp, grind =] theorem lt_iff {π₁ π₂ : ThresholdEigenDiagram} :
    π₁ < π₂ ↔ π₁.val < π₂.val := Iff.rfl
/-- Constructive decidable equality on `ThresholdEigenDiagram`. -/
instance instDecidableEq : DecidableEq ThresholdEigenDiagram :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.val = π₂.val) ThresholdEigenDiagram.ext_iff.symm
/-- Constructive decidable containment on `ThresholdEigenDiagram`. -/
instance instDecidableLE : DecidableLE ThresholdEigenDiagram :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.val.cells ⊆ π₂.val.cells) Finset.coe_subset
/-- Constructive decidable strict containment on `ThresholdEigenDiagram`. -/
instance instDecidableLT : DecidableLT ThresholdEigenDiagram :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.val.cells ⊂ π₂.val.cells) Finset.coe_ssubset
end ThresholdEigenDiagram

/-- Canonical order isomorphism between `ShiftedYoungDiagram` and `ThresholdEigenDiagram`. -/
def orderIsoThresholdEigenDiagram : ShiftedYoungDiagram ≃o ThresholdEigenDiagram where
  toFun S := ThresholdEigenDiagram.mk (toThresholdDiagram S)
    (isThresholdEigenPartition_toThresholdDiagram S)
  invFun π := toShifted π.val
  left_inv := toShifted_toThresholdDiagram
  right_inv π := ThresholdEigenDiagram.ext
    (toThresholdDiagram_toShifted π.isThresholdEigenPartition)
  map_rel_iff' := toThresholdDiagram_le_iff

@[simp, grind =] theorem val_orderIsoThresholdEigenDiagram_apply (S : ShiftedYoungDiagram) :
    (orderIsoThresholdEigenDiagram S).val = toThresholdDiagram S := (rfl)
@[simp, grind =] theorem orderIsoThresholdEigenDiagram_symm_apply (π : ThresholdEigenDiagram) :
    orderIsoThresholdEigenDiagram.symm π = toShifted π.val := (rfl)

namespace ThresholdEigenDiagram
/-- Bottom element `⊥` of `ThresholdEigenDiagram`. -/
instance instOrderBot : OrderBot ThresholdEigenDiagram where
  bot := orderIsoThresholdEigenDiagram (⊥ : ShiftedYoungDiagram)
  bot_le π := by
    rw [← orderIsoThresholdEigenDiagram.symm.map_rel_iff,
      orderIsoThresholdEigenDiagram.symm_apply_apply]; exact bot_le
@[simp, grind =] theorem val_bot : (⊥ : ThresholdEigenDiagram).val = ⊥ := toThresholdDiagram_bot
/-- `ThresholdEigenDiagram` is inhabited by `⊥`. -/
instance instInhabited : Inhabited ThresholdEigenDiagram := ⟨⊥⟩
/-- Join operation on `ThresholdEigenDiagram`. -/
instance instMax : Max ThresholdEigenDiagram where
  max π₁ π₂ := orderIsoThresholdEigenDiagram
    (orderIsoThresholdEigenDiagram.symm π₁ ⊔ orderIsoThresholdEigenDiagram.symm π₂)
/-- Meet operation on `ThresholdEigenDiagram`. -/
instance instMin : Min ThresholdEigenDiagram where
  min π₁ π₂ := orderIsoThresholdEigenDiagram
    (orderIsoThresholdEigenDiagram.symm π₁ ⊓ orderIsoThresholdEigenDiagram.symm π₂)

@[simp, grind =] theorem val_sup (π₁ π₂ : ThresholdEigenDiagram) :
    (π₁ ⊔ π₂).val = π₁.val ⊔ π₂.val := by
  change (orderIsoThresholdEigenDiagram (orderIsoThresholdEigenDiagram.symm π₁ ⊔
    orderIsoThresholdEigenDiagram.symm π₂)).val = π₁.val ⊔ π₂.val
  rw [val_orderIsoThresholdEigenDiagram_apply, orderIsoThresholdEigenDiagram_symm_apply,
    orderIsoThresholdEigenDiagram_symm_apply, toThresholdDiagram_sup,
    toThresholdDiagram_toShifted π₁.isThresholdEigenPartition,
    toThresholdDiagram_toShifted π₂.isThresholdEigenPartition]

@[simp, grind =] theorem val_inf (π₁ π₂ : ThresholdEigenDiagram) :
    (π₁ ⊓ π₂).val = π₁.val ⊓ π₂.val := by
  change (orderIsoThresholdEigenDiagram (orderIsoThresholdEigenDiagram.symm π₁ ⊓
    orderIsoThresholdEigenDiagram.symm π₂)).val = π₁.val ⊓ π₂.val
  rw [val_orderIsoThresholdEigenDiagram_apply, orderIsoThresholdEigenDiagram_symm_apply,
    orderIsoThresholdEigenDiagram_symm_apply, toThresholdDiagram_inf,
    toThresholdDiagram_toShifted π₁.isThresholdEigenPartition,
    toThresholdDiagram_toShifted π₂.isThresholdEigenPartition]

/-- Distributive lattice structure on `ThresholdEigenDiagram`. -/
instance instDistribLattice : DistribLattice ThresholdEigenDiagram :=
  Function.Injective.distribLattice val (fun _ _ ↦ ext) .rfl .rfl val_sup val_inf

/-- Locally finite order structure on `ThresholdEigenDiagram`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder ThresholdEigenDiagram :=
  LocallyFiniteOrder.ofIcc' ThresholdEigenDiagram
    (fun π₁ π₂ ↦ (Finset.Icc (orderIsoThresholdEigenDiagram.symm π₁)
      (orderIsoThresholdEigenDiagram.symm π₂)).map
      orderIsoThresholdEigenDiagram.toEquiv.toEmbedding)
    fun _ _ π ↦ by
      simp only [Finset.mem_map, Finset.mem_Icc, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, hS, hπ⟩ ↦ hπ ▸ ⟨orderIsoThresholdEigenDiagram.symm_apply_le.mp hS.1,
           orderIsoThresholdEigenDiagram.le_symm_apply.mp hS.2⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨orderIsoThresholdEigenDiagram.symm π,
          ⟨orderIsoThresholdEigenDiagram.symm.map_rel_iff.mpr h₁,
           orderIsoThresholdEigenDiagram.symm.map_rel_iff.mpr h₂⟩,
          orderIsoThresholdEigenDiagram.apply_symm_apply π⟩⟩
/-- Locally finite order-bot structure on `ThresholdEigenDiagram`. -/
instance instLocallyFiniteOrderBot : LocallyFiniteOrderBot ThresholdEigenDiagram :=
  LocallyFiniteOrder.toLocallyFiniteOrderBot
/-- Nontriviality of `ThresholdEigenDiagram`. -/
instance instNontrivial : Nontrivial ThresholdEigenDiagram :=
  orderIsoThresholdEigenDiagram.toEquiv.symm.nontrivial

/-- Rank `(toShifted π.val).card` (half the cell count) of `π : ThresholdEigenDiagram`. -/
def rank (π : ThresholdEigenDiagram) : ℕ := (toShifted π.val).card
theorem rank_def (π : ThresholdEigenDiagram) : π.rank = (toShifted π.val).card := (rfl)
@[simp] theorem rank_bot : (⊥ : ThresholdEigenDiagram).rank = 0 := by
  rw [rank_def, val_bot, toShifted_bot, ShiftedYoungDiagram.card_bot]

/-- Twice `π.rank` equals the cell count `π.val.card`. -/
theorem two_mul_rank (π : ThresholdEigenDiagram) : 2 * π.rank = π.val.card := by
  rw [rank_def, ← card_toThresholdDiagram,
    toThresholdDiagram_toShifted π.isThresholdEigenPartition]

/-- `π.rank` equals `∑ i < diagramTrace π.val, (π.val.rowLen i - (i + 1))`. -/
theorem rank_eq_sum_rowLen_sub (π : ThresholdEigenDiagram) :
    π.rank = ∑ i ∈ Finset.range (diagramTrace π.val), (π.val.rowLen i - (i + 1)) := by
  rw [rank_def, ShiftedYoungDiagram.card_eq_shape_card,
    (toShifted π.val).shape.card_eq_sum_range_rowLen (N := diagramTrace π.val)
      (by rw [← ShiftedYoungDiagram.numRows_def, numRows_toShifted])]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [← ShiftedYoungDiagram.rowLen_def,
      rowLen_toShifted_eq_rowLen_sub π.isThresholdEigenPartition (Finset.mem_range.mp hi)]

/-- Covering characterization in `ThresholdEigenDiagram`. -/
theorem covBy_iff_le_and_rank_eq {π₁ π₂ : ThresholdEigenDiagram} :
    π₁ ⋖ π₂ ↔ π₁ ≤ π₂ ∧ π₂.rank = π₁.rank + 1 := by
  rw [← apply_covBy_apply_iff orderIsoThresholdEigenDiagram.symm,
    shiftedCovBy_iff_le_and_card_eq, orderIsoThresholdEigenDiagram.symm.map_rel_iff,
    orderIsoThresholdEigenDiagram_symm_apply, orderIsoThresholdEigenDiagram_symm_apply,
    ← rank_def, ← rank_def]

/-- A **saturated chain** in `ThresholdEigenDiagram` from `⊥` to `π`. -/
@[ext] structure SaturatedChainTo (π : ThresholdEigenDiagram) where
  /-- Sequence of threshold eigenvalue diagrams along the chain. -/
  chain : Fin (π.rank + 1) → ThresholdEigenDiagram
  /-- The chain starts at `⊥`. -/
  chain_zero : chain 0 = ⊥
  /-- The chain ends at `π`. -/
  chain_last : chain (Fin.last π.rank) = π
  /-- Every consecutive pair in the chain is a covering step. -/
  chain_covBy : ∀ i : Fin π.rank, chain i.castSucc ⋖ chain i.succ

namespace SaturatedChainTo
/-- Bijection between saturated chains to `π` in `ThresholdEigenDiagram` and saturated chains to
`toShifted π.val` in `ShiftedYoungDiagram`. -/
def equivShifted (π : ThresholdEigenDiagram) :
    π.SaturatedChainTo ≃ Papers.arxiv_2205_08795.SaturatedChainTo (toShifted π.val) where
  toFun C :=
    { chain := fun k ↦ orderIsoThresholdEigenDiagram.symm (C.chain k)
      chain_zero := (congrArg orderIsoThresholdEigenDiagram.symm C.chain_zero).trans (by simp)
      chain_last := congrArg orderIsoThresholdEigenDiagram.symm C.chain_last
      chain_covBy := fun i ↦
        (apply_covBy_apply_iff orderIsoThresholdEigenDiagram.symm).mpr (C.chain_covBy i) }
  invFun D :=
    { chain := fun k ↦ orderIsoThresholdEigenDiagram (D.chain k)
      chain_zero := congrArg orderIsoThresholdEigenDiagram D.chain_zero
      chain_last := (congrArg orderIsoThresholdEigenDiagram D.chain_last).trans
        (ThresholdEigenDiagram.ext (toThresholdDiagram_toShifted π.isThresholdEigenPartition))
      chain_covBy := fun i ↦
        (apply_covBy_apply_iff orderIsoThresholdEigenDiagram).mpr (D.chain_covBy i) }
  left_inv C := SaturatedChainTo.ext <| funext fun k ↦
    orderIsoThresholdEigenDiagram.right_inv (C.chain k)
  right_inv D := Papers.arxiv_2205_08795.SaturatedChainTo.ext <| funext fun k ↦
    orderIsoThresholdEigenDiagram.left_inv (D.chain k)

/-- Constructive decidable equality on `π.SaturatedChainTo`. -/
instance instDecidableEq (π : ThresholdEigenDiagram) : DecidableEq π.SaturatedChainTo :=
  Equiv.decidableEq (equivShifted π)
/-- Finite-type structure on `π.SaturatedChainTo`. -/
instance instFintype (π : ThresholdEigenDiagram) : Fintype π.SaturatedChainTo :=
  Fintype.ofEquiv _ (equivShifted π).symm
end SaturatedChainTo

/-- Number of saturated chains in `ThresholdEigenDiagram` from `⊥` to `π`. -/
def saturatedChainCount (π : ThresholdEigenDiagram) : ℕ := Fintype.card π.SaturatedChainTo
theorem saturatedChainCount_def (π : ThresholdEigenDiagram) :
    π.saturatedChainCount = Fintype.card π.SaturatedChainTo := (rfl)
@[simp] theorem saturatedChainCount_eq_shifted (π : ThresholdEigenDiagram) :
    π.saturatedChainCount = shiftedSaturatedChainCount (toShifted π.val) := by
  rw [saturatedChainCount_def, shiftedSaturatedChainCount_def]
  exact Fintype.card_congr (SaturatedChainTo.equivShifted π)

/-- **Schur's shifted hook-length formula** on `ThresholdEigenDiagram` in terms of
`λ_i = π.val.rowLen i - (i + 1)` (`i < diagramTrace π.val`) and
`t = ∑ i < diagramTrace π.val, λ_i`. -/
theorem cast_saturatedChainCount_eq_schur (π : ThresholdEigenDiagram) :
    (π.saturatedChainCount : ℚ) =
      let lam := fun i ↦ π.val.rowLen i - (i + 1)
      let t := ∑ i ∈ Finset.range (diagramTrace π.val), lam i
      ((t.factorial : ℚ) / ∏ i ∈ Finset.range (diagramTrace π.val), ((lam i).factorial : ℚ)) *
        ∏ r ∈ Finset.range (diagramTrace π.val), ∏ s ∈ Finset.Ico (r + 1) (diagramTrace π.val),
          ((lam r : ℚ) - (lam s : ℚ)) / ((lam r : ℚ) + (lam s : ℚ)) := by
  dsimp only
  rw [saturatedChainCount_eq_shifted, cast_shiftedSaturatedChainCount_eq_schur,
    ← rank_eq_sum_rowLen_sub, rank_def, numRows_toShifted]
  have h1 : (∏ i ∈ Finset.range (diagramTrace π.val),
        (((toShifted π.val).rowLen i).factorial : ℚ)) =
      ∏ i ∈ Finset.range (diagramTrace π.val), (((π.val.rowLen i - (i + 1)).factorial : ℚ)) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [rowLen_toShifted_eq_rowLen_sub π.isThresholdEigenPartition (Finset.mem_range.mp hi)]
  have h2 : (∏ r ∈ Finset.range (diagramTrace π.val),
        ∏ s ∈ Finset.Ico (r + 1) (diagramTrace π.val),
          (((toShifted π.val).rowLen r : ℚ) - ((toShifted π.val).rowLen s : ℚ)) /
            (((toShifted π.val).rowLen r : ℚ) + ((toShifted π.val).rowLen s : ℚ))) =
      ∏ r ∈ Finset.range (diagramTrace π.val), ∏ s ∈ Finset.Ico (r + 1) (diagramTrace π.val),
        (((π.val.rowLen r - (r + 1) : ℕ) : ℚ) - ((π.val.rowLen s - (s + 1) : ℕ) : ℚ)) /
          (((π.val.rowLen r - (r + 1) : ℕ) : ℚ) + ((π.val.rowLen s - (s + 1) : ℕ) : ℚ)) :=
    Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun s hs ↦ by
      rw [rowLen_toShifted_eq_rowLen_sub π.isThresholdEigenPartition (Finset.mem_range.mp hr),
        rowLen_toShifted_eq_rowLen_sub π.isThresholdEigenPartition (Finset.mem_Ico.mp hs).2]
  rw [h1, h2]
end ThresholdEigenDiagram

/-! ### 2. Connected Finite Threshold Graph Poset `ConnThresholdIso` -/

private theorem degreeDiagram_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @degreeDiagram V _ G d₁ = @degreeDiagram V _ G d₂ :=
  @degreeDiagram_congr_iso V V _ _ G G d₁ d₂ SimpleGraph.Iso.refl

/-- Graph-isomorphism setoid `Nonempty (x.2.1 ≃g y.2.1)` on connected finite threshold graphs
over `Fin (n + 1)`. -/
def connThresholdSetoid :
    Setoid (Σ n : ℕ, { G : SimpleGraph (Fin (n + 1)) // G.Connected ∧ G.IsThresholdGraph }) where
  r x y := Nonempty (x.2.1 ≃g y.2.1)
  iseqv := { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, symm := fun ⟨e⟩ ↦ ⟨e.symm⟩,
             trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Poset carrier of isomorphism classes of connected finite threshold simple graphs, defined as
the quotient of `Σ n : ℕ, { G : SimpleGraph (Fin (n + 1)) // G.Connected ∧ G.IsThresholdGraph }`
by graph isomorphism `Nonempty (x.2.1 ≃g y.2.1)`. -/
def ConnThresholdIso : Type := Quotient connThresholdSetoid

namespace ConnThresholdIso
/-- Subgraph-containment relation on `ConnThresholdIso` lifted from `SubgraphLE`. -/
def rel : ConnThresholdIso → ConnThresholdIso → Prop :=
  Quotient.lift₂ (fun a b ↦ SubgraphLE a.2.1 b.2.1)
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ propext (subgraphLE_congr_iso e₁ e₂))
/-- Reflexivity of `ConnThresholdIso.rel`. -/
theorem rel_refl (x : ConnThresholdIso) : rel x x :=
  Quotient.inductionOn x fun a ↦ SubgraphLE.refl a.2.1
/-- Transitivity of `ConnThresholdIso.rel`. -/
theorem rel_trans {x y z : ConnThresholdIso} : rel x y → rel y z → rel x z :=
  Quotient.inductionOn₃ x y z fun _ _ _ ↦ SubgraphLE.trans
/-- Antisymmetry of `ConnThresholdIso.rel`. -/
theorem rel_antisymm {x y : ConnThresholdIso} : rel x y → rel y x → x = y :=
  Quotient.inductionOn₂ x y fun a b h₁ h₂ ↦ Quotient.sound <| by
    let _ := Classical.decRel a.2.1.Adj; let _ := Classical.decRel b.2.1.Adj
    exact nonempty_iso_of_connected_of_degreeDiagram_eq a.2.2.2 b.2.2.2 a.2.2.1 b.2.2.1
      (YoungDiagram.transpose_eq_iff.mp (le_antisymm
        ((exists_subgraph_emb_iff_transpose_le a.2.2.2 b.2.2.2 a.2.2.1 b.2.2.1).mp
          (subgraphLE_iff.mp h₁))
        ((exists_subgraph_emb_iff_transpose_le b.2.2.2 a.2.2.2 b.2.2.1 a.2.2.1).mp
          (subgraphLE_iff.mp h₂))))
/-- Partial order on `ConnThresholdIso` induced by `SubgraphLE`. -/
instance instPartialOrder : PartialOrder ConnThresholdIso where
  le := rel; le_refl := rel_refl; le_trans _ _ _ := rel_trans; le_antisymm _ _ := rel_antisymm
end ConnThresholdIso

/-- Map any connected finite threshold graph `G` on `[Fintype V]` to its isomorphism class in
`ConnThresholdIso`. -/
noncomputable def toConnThresholdIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hG : G.IsThresholdGraph) : ConnThresholdIso :=
  let e : V ≃ Fin (Fintype.card V - 1 + 1) := Fintype.equivFinOfCardEq
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr hc.nonempty))).symm
  Quotient.mk connThresholdSetoid ⟨Fintype.card V - 1,
    ⟨G.map e, (SimpleGraph.Iso.map e G).connected_iff.mp hc,
      (SimpleGraph.Iso.map e G).isThresholdGraph_iff.mp hG⟩⟩

/-- Two connected finite threshold graphs represent the same class in `ConnThresholdIso`
if and only if they are isomorphic. -/
@[simp, grind =] theorem toConnThresholdIso_eq_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {hc₁ : G₁.Connected} {hG₁ : G₁.IsThresholdGraph}
    {hc₂ : G₂.Connected} {hG₂ : G₂.IsThresholdGraph} :
    toConnThresholdIso G₁ hc₁ hG₁ = toConnThresholdIso G₂ hc₂ hG₂ ↔ Nonempty (G₁ ≃g G₂) :=
  Quotient.eq.trans
    ⟨fun ⟨φ⟩ ↦ ⟨(SimpleGraph.Iso.map _ G₁).trans (φ.trans (SimpleGraph.Iso.map _ G₂).symm)⟩,
     fun ⟨ψ⟩ ↦ ⟨(SimpleGraph.Iso.map _ G₁).symm.trans (ψ.trans (SimpleGraph.Iso.map _ G₂))⟩⟩

/-- Comparison of classes in `ConnThresholdIso` coincides with `SubgraphLE`. -/
@[simp, grind =] theorem toConnThresholdIso_le_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {hc₁ : G₁.Connected} {hG₁ : G₁.IsThresholdGraph}
    {hc₂ : G₂.Connected} {hG₂ : G₂.IsThresholdGraph} :
    toConnThresholdIso G₁ hc₁ hG₁ ≤ toConnThresholdIso G₂ hc₂ hG₂ ↔ SubgraphLE G₁ G₂ :=
  (subgraphLE_congr_iso (SimpleGraph.Iso.map _ G₁) (SimpleGraph.Iso.map _ G₂)).symm

private theorem mk_connThresholdSetoid_eq_toConnThresholdIso {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) (hc : G.Connected) (hG : G.IsThresholdGraph) :
    Quotient.mk connThresholdSetoid ⟨n, ⟨G, hc, hG⟩⟩ = toConnThresholdIso G hc hG :=
  Quotient.sound ⟨SimpleGraph.Iso.map _ G⟩

namespace ConnThresholdIso
/-- Order isomorphism between `ConnThresholdIso` and `ThresholdEigenDiagram`, sending `G` to
`(degreeDiagram G).transpose`. -/
noncomputable def orderIsoThresholdEigenDiagram : ConnThresholdIso ≃o ThresholdEigenDiagram where
  toFun := Quotient.lift
    (fun x ↦ let _ := Classical.decRel x.2.1.Adj
      ThresholdEigenDiagram.mk (degreeDiagram x.2.1).transpose
        (isThresholdEigenPartition_transpose_degreeDiagram x.2.2.2))
    (fun x y ⟨e⟩ ↦ by
      let _ := Classical.decRel x.2.1.Adj; let _ := Classical.decRel y.2.1.Adj
      exact ThresholdEigenDiagram.ext
        (congrArg YoungDiagram.transpose (degreeDiagram_congr_iso e)))
  invFun π :=
    let h := isThresholdEigenPartition_iff_exists_connected_thresholdOfCode.mp
      π.isThresholdEigenPartition
    Quotient.mk connThresholdSetoid ⟨h.choose, ⟨thresholdOfCode h.choose_spec.choose,
      h.choose_spec.choose_spec.1, isThresholdGraph_thresholdOfCode _⟩⟩
  left_inv x := Quotient.inductionOn x fun a ↦ Quotient.sound <| by
    dsimp only
    set h := isThresholdEigenPartition_iff_exists_connected_thresholdOfCode.mp
      (@isThresholdEigenPartition_transpose_degreeDiagram _ _ a.2.1
        (Classical.decRel a.2.1.Adj) a.2.2.2)
    let _ := Classical.decRel a.2.1.Adj
    exact nonempty_iso_of_connected_of_degreeDiagram_eq
      (isThresholdGraph_thresholdOfCode _) a.2.2.2 h.choose_spec.choose_spec.1 a.2.2.1
      (YoungDiagram.transpose_eq_iff.mp h.choose_spec.choose_spec.2)
  right_inv π := by
    dsimp only
    set h := isThresholdEigenPartition_iff_exists_connected_thresholdOfCode.mp
      π.isThresholdEigenPartition
    refine ThresholdEigenDiagram.ext ?_
    change (@degreeDiagram _ _ (thresholdOfCode h.choose_spec.choose)
      (Classical.decRel _)).transpose = π.val
    rw [degreeDiagram_congr_decidable (thresholdOfCode h.choose_spec.choose) _
      (instDecidableRelThresholdOfCode _)]
    exact h.choose_spec.choose_spec.2
  map_rel_iff' {x y} := Quotient.inductionOn₂ x y fun a b ↦ by
    dsimp only
    let instA := Classical.decRel a.2.1.Adj; let instB := Classical.decRel b.2.1.Adj
    change (@degreeDiagram _ _ a.2.1 instA).transpose ≤
      (@degreeDiagram _ _ b.2.1 instB).transpose ↔ SubgraphLE a.2.1 b.2.1
    rw [← @exists_subgraph_emb_iff_transpose_le _ _ _ _ a.2.1 b.2.1 instA instB
      a.2.2.2 b.2.2.2 a.2.2.1 b.2.2.1]
    exact subgraphLE_iff.symm

@[simp, grind =] theorem val_orderIsoThresholdEigenDiagram_toConnThresholdIso {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hG : G.IsThresholdGraph) :
    (orderIsoThresholdEigenDiagram (toConnThresholdIso G hc hG)).val =
      (degreeDiagram G).transpose := by
  let e : V ≃ Fin (Fintype.card V - 1 + 1) := Fintype.equivFinOfCardEq
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr hc.nonempty))).symm
  let inst := Classical.decRel (G.map e).Adj
  change (@degreeDiagram _ _ (G.map e) inst).transpose = (degreeDiagram G).transpose
  exact congrArg YoungDiagram.transpose (@degreeDiagram_congr_iso _ _ _ _ (G.map e) G inst _
    (SimpleGraph.Iso.map e G).symm)

/-- Order isomorphism between `ConnThresholdIso` and `ShiftedYoungDiagram`. -/
noncomputable def orderIsoShiftedYoungDiagram : ConnThresholdIso ≃o ShiftedYoungDiagram :=
  orderIsoThresholdEigenDiagram.trans
    Papers.arxiv_2205_08795.orderIsoThresholdEigenDiagram.symm

/-- Evaluation of `orderIsoShiftedYoungDiagram` via `orderIsoThresholdEigenDiagram` and
`toShifted`. -/
theorem orderIsoShiftedYoungDiagram_apply (x : ConnThresholdIso) :
    orderIsoShiftedYoungDiagram x = toShifted (orderIsoThresholdEigenDiagram x).val := (rfl)

@[simp, grind =] theorem orderIsoShiftedYoungDiagram_toConnThresholdIso {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hG : G.IsThresholdGraph) :
    orderIsoShiftedYoungDiagram (toConnThresholdIso G hc hG) =
      toShifted (degreeDiagram G).transpose := by
  rw [orderIsoShiftedYoungDiagram_apply, val_orderIsoThresholdEigenDiagram_toConnThresholdIso]

/-- Bottom element `⊥` of `ConnThresholdIso`. -/
noncomputable instance instOrderBot : OrderBot ConnThresholdIso where
  bot := orderIsoShiftedYoungDiagram.symm ⊥
  bot_le _ := orderIsoShiftedYoungDiagram.symm_apply_le.mpr bot_le
/-- Evaluation of `orderIsoShiftedYoungDiagram` on `⊥`. -/
@[grind =] theorem orderIsoShiftedYoungDiagram_bot : orderIsoShiftedYoungDiagram ⊥ = ⊥ :=
  orderIsoShiftedYoungDiagram.apply_symm_apply ⊥
/-- Evaluation of `orderIsoThresholdEigenDiagram` on `⊥`. -/
@[grind =] theorem orderIsoThresholdEigenDiagram_bot :
    orderIsoThresholdEigenDiagram ⊥ = ⊥ := by
  apply Papers.arxiv_2205_08795.orderIsoThresholdEigenDiagram.symm.injective
  exact orderIsoShiftedYoungDiagram_bot.trans (by simp)
/-- `ConnThresholdIso` is inhabited by `⊥`. -/
noncomputable instance instInhabited : Inhabited ConnThresholdIso := ⟨⊥⟩
/-- Nontriviality of `ConnThresholdIso`. -/
instance instNontrivial : Nontrivial ConnThresholdIso :=
  orderIsoShiftedYoungDiagram.toEquiv.nontrivial

/-- Join operation on `ConnThresholdIso`. -/
noncomputable instance instMax : Max ConnThresholdIso where
  max x y := orderIsoShiftedYoungDiagram.symm
    (orderIsoShiftedYoungDiagram x ⊔ orderIsoShiftedYoungDiagram y)
/-- Meet operation on `ConnThresholdIso`. -/
noncomputable instance instMin : Min ConnThresholdIso where
  min x y := orderIsoShiftedYoungDiagram.symm
    (orderIsoShiftedYoungDiagram x ⊓ orderIsoShiftedYoungDiagram y)
/-- `orderIsoShiftedYoungDiagram` preserves binary joins. -/
@[grind =] theorem orderIsoShiftedYoungDiagram_sup (x y : ConnThresholdIso) :
    orderIsoShiftedYoungDiagram (x ⊔ y) =
      orderIsoShiftedYoungDiagram x ⊔ orderIsoShiftedYoungDiagram y :=
  orderIsoShiftedYoungDiagram.apply_symm_apply _
/-- `orderIsoShiftedYoungDiagram` preserves binary meets. -/
@[grind =] theorem orderIsoShiftedYoungDiagram_inf (x y : ConnThresholdIso) :
    orderIsoShiftedYoungDiagram (x ⊓ y) =
      orderIsoShiftedYoungDiagram x ⊓ orderIsoShiftedYoungDiagram y :=
  orderIsoShiftedYoungDiagram.apply_symm_apply _

/-- Distributive lattice structure on `ConnThresholdIso`. -/
noncomputable instance instDistribLattice : DistribLattice ConnThresholdIso :=
  Function.Injective.distribLattice orderIsoShiftedYoungDiagram
    orderIsoShiftedYoungDiagram.injective
    (fun {_ _} ↦ orderIsoShiftedYoungDiagram.map_rel_iff)
    (fun {_ _} ↦ orderIsoShiftedYoungDiagram.lt_iff_lt)
    orderIsoShiftedYoungDiagram_sup orderIsoShiftedYoungDiagram_inf

/-- Decidable equality on `ConnThresholdIso`. -/
noncomputable instance instDecidableEq : DecidableEq ConnThresholdIso :=
  Equiv.decidableEq orderIsoShiftedYoungDiagram.toEquiv
/-- Decidable subgraph-containment order on `ConnThresholdIso`. -/
noncomputable instance instDecidableLE : DecidableLE ConnThresholdIso :=
  fun x y ↦ decidable_of_iff (orderIsoShiftedYoungDiagram x ≤ orderIsoShiftedYoungDiagram y)
    orderIsoShiftedYoungDiagram.map_rel_iff
/-- Decidable strict subgraph-containment order on `ConnThresholdIso`. -/
noncomputable instance instDecidableLT : DecidableLT ConnThresholdIso :=
  fun x y ↦ decidable_of_iff (orderIsoShiftedYoungDiagram x < orderIsoShiftedYoungDiagram y)
    orderIsoShiftedYoungDiagram.lt_iff_lt

/-- Locally finite order structure on `ConnThresholdIso`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder ConnThresholdIso :=
  LocallyFiniteOrder.ofIcc' ConnThresholdIso
    (fun x y ↦ (Finset.Icc (orderIsoShiftedYoungDiagram x) (orderIsoShiftedYoungDiagram y)).map
      orderIsoShiftedYoungDiagram.symm.toEquiv.toEmbedding)
    fun _ _ z ↦ by
      simp only [Finset.mem_map, Finset.mem_Icc, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨_, hS, hz⟩ ↦ hz ▸ ⟨orderIsoShiftedYoungDiagram.le_symm_apply.mpr hS.1,
           orderIsoShiftedYoungDiagram.symm_apply_le.mpr hS.2⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨orderIsoShiftedYoungDiagram z,
          ⟨orderIsoShiftedYoungDiagram.map_rel_iff.mpr h₁,
           orderIsoShiftedYoungDiagram.map_rel_iff.mpr h₂⟩,
          orderIsoShiftedYoungDiagram.symm_apply_apply z⟩⟩
/-- Locally finite order-bot structure on `ConnThresholdIso`. -/
noncomputable instance instLocallyFiniteOrderBot : LocallyFiniteOrderBot ConnThresholdIso :=
  LocallyFiniteOrder.toLocallyFiniteOrderBot

/-- Number of edges of `x : ConnThresholdIso`, lifted from `G.edgeFinset.card`. -/
noncomputable def edgeCount : ConnThresholdIso → ℕ :=
  Quotient.lift (fun x ↦ let _ := Classical.decRel x.2.1.Adj; x.2.1.edgeFinset.card)
    fun x y ⟨e⟩ ↦ by
      dsimp only; let instX := Classical.decRel x.2.1.Adj; let instY := Classical.decRel y.2.1.Adj
      have hcard := congrArg YoungDiagram.card
        (@degreeDiagram_congr_iso _ _ _ _ x.2.1 y.2.1 instX instY e)
      rw [@card_degreeDiagram _ _ x.2.1 instX, @card_degreeDiagram _ _ y.2.1 instY] at hcard
      omega

@[simp, grind =] theorem edgeCount_toConnThresholdIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) (hG : G.IsThresholdGraph) :
    (toConnThresholdIso G hc hG).edgeCount = G.edgeFinset.card := by
  let e : V ≃ Fin (Fintype.card V - 1 + 1) := Fintype.equivFinOfCardEq
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr hc.nonempty))).symm
  let inst := Classical.decRel (G.map e).Adj
  change (@SimpleGraph.edgeFinset _ (G.map e) _).card = G.edgeFinset.card
  have hcard := congrArg YoungDiagram.card
    (@degreeDiagram_congr_iso _ _ _ _ G (G.map e) _ inst (SimpleGraph.Iso.map e G))
  rw [card_degreeDiagram, @card_degreeDiagram _ _ (G.map e) inst] at hcard; omega

/-- Edge count of `x : ConnThresholdIso` equals `(orderIsoShiftedYoungDiagram x).card`. -/
@[grind =] theorem edgeCount_eq_card_orderIsoShiftedYoungDiagram (x : ConnThresholdIso) :
    x.edgeCount = (orderIsoShiftedYoungDiagram x).card := by
  refine Quotient.inductionOn x fun a ↦ ?_; let _ := Classical.decRel a.2.1.Adj
  rw [mk_connThresholdSetoid_eq_toConnThresholdIso a.2.1 a.2.2.1 a.2.2.2,
    edgeCount_toConnThresholdIso, orderIsoShiftedYoungDiagram_toConnThresholdIso]
  have hcard :
      2 * (toShifted (degreeDiagram a.2.1).transpose).card = 2 * a.2.1.edgeFinset.card := by
    rw [← card_toThresholdDiagram, toThresholdDiagram_toShifted
        (isThresholdEigenPartition_transpose_degreeDiagram a.2.2.2),
      YoungDiagram.card_transpose, card_degreeDiagram]
  omega

@[simp] theorem edgeCount_bot : (⊥ : ConnThresholdIso).edgeCount = 0 := by
  rw [edgeCount_eq_card_orderIsoShiftedYoungDiagram, orderIsoShiftedYoungDiagram_bot,
    ShiftedYoungDiagram.card_bot]

/-- Covering characterization in `ConnThresholdIso`: `y` covers `x` iff `x ≤ y` and
`y.edgeCount = x.edgeCount + 1`. -/
theorem covBy_iff_le_and_edgeCount_eq {x y : ConnThresholdIso} :
    x ⋖ y ↔ x ≤ y ∧ y.edgeCount = x.edgeCount + 1 := by
  rw [← apply_covBy_apply_iff orderIsoShiftedYoungDiagram,
    shiftedCovBy_iff_le_and_card_eq, orderIsoShiftedYoungDiagram.map_rel_iff,
    edgeCount_eq_card_orderIsoShiftedYoungDiagram, edgeCount_eq_card_orderIsoShiftedYoungDiagram]

/-- **Rank generating function of `ConnThresholdIso`**: the number of non-isomorphic
connected finite threshold graphs with `q` edges equals the `X ^ q`-coefficient of
`∏_{t=1}^q (1 + X ^ t)`. -/
theorem card_edgeCount_eq_coeff_prod (q : ℕ) :
    Nat.card { x : ConnThresholdIso // x.edgeCount = q } =
      (∏ t ∈ Finset.Icc 1 q, (1 + Polynomial.X ^ t : Polynomial ℕ)).coeff q := by
  rw [← shiftedCard_eq_coeff_prod q]; exact Nat.card_congr
    { toFun := fun x ↦ ⟨orderIsoShiftedYoungDiagram x.1,
        (edgeCount_eq_card_orderIsoShiftedYoungDiagram x.1).symm.trans x.2⟩
      invFun := fun S ↦ ⟨orderIsoShiftedYoungDiagram.symm S.1, by
        rw [edgeCount_eq_card_orderIsoShiftedYoungDiagram,
          orderIsoShiftedYoungDiagram.apply_symm_apply, S.2]⟩
      left_inv := fun x ↦ Subtype.ext (orderIsoShiftedYoungDiagram.left_inv x.1)
      right_inv := fun S ↦ Subtype.ext (orderIsoShiftedYoungDiagram.right_inv S.1) }

/-- Every finite covering chain in `ConnThresholdIso` from `⊥` to `x` has length
`x.edgeCount`. -/
theorem length_eq_edgeCount_of_covBy_chain {m : ℕ} {x : ConnThresholdIso}
    (c : Fin (m + 1) → ConnThresholdIso) (h0 : c 0 = ⊥) (hlast : c (Fin.last m) = x)
    (hcov : ∀ i : Fin m, c i.castSucc ⋖ c i.succ) : m = x.edgeCount := by
  have hstep : ∀ k : Fin (m + 1), (c k).edgeCount = k.val := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [h0, edgeCount_bot, Fin.val_zero]
    | succ i ih =>
      rw [(covBy_iff_le_and_edgeCount_eq.mp (hcov i)).2, ih, Fin.val_castSucc, Fin.val_succ]
  simpa [hlast] using (hstep (Fin.last m)).symm

/-- A **saturated chain** in `ConnThresholdIso` from `⊥` to `x`. -/
@[ext] structure SaturatedChainTo (x : ConnThresholdIso) where
  /-- Sequence of connected threshold graph classes along the chain. -/
  chain : Fin (x.edgeCount + 1) → ConnThresholdIso
  /-- The chain starts at `⊥`. -/
  chain_zero : chain 0 = ⊥
  /-- The chain ends at `x`. -/
  chain_last : chain (Fin.last x.edgeCount) = x
  /-- Every consecutive pair in the chain is a covering step `⋖`. -/
  chain_covBy : ∀ i : Fin x.edgeCount, chain i.castSucc ⋖ chain i.succ

namespace SaturatedChainTo
/-- Bijection between saturated chains from `⊥` to `x` in `ConnThresholdIso` and
saturated chains from `⊥` to `orderIsoShiftedYoungDiagram x` in `ShiftedYoungDiagram`. -/
noncomputable def equivShifted (x : ConnThresholdIso) :
    x.SaturatedChainTo ≃
      Papers.arxiv_2205_08795.SaturatedChainTo (orderIsoShiftedYoungDiagram x) where
  toFun C :=
    let hlen := edgeCount_eq_card_orderIsoShiftedYoungDiagram x
    { chain := fun k ↦ orderIsoShiftedYoungDiagram (C.chain (k.cast (congrArg (· + 1) hlen.symm)))
      chain_zero := by rw [Fin.cast_zero, C.chain_zero, orderIsoShiftedYoungDiagram_bot]
      chain_last := by
        rw [show (Fin.last (orderIsoShiftedYoungDiagram x).card).cast _ =
          Fin.last x.edgeCount from Fin.ext hlen.symm, C.chain_last]
      chain_covBy := fun i ↦ (apply_covBy_apply_iff orderIsoShiftedYoungDiagram).mpr
        (C.chain_covBy (i.cast hlen.symm)) }
  invFun D :=
    let hlen := edgeCount_eq_card_orderIsoShiftedYoungDiagram x
    { chain := fun k ↦ orderIsoShiftedYoungDiagram.symm (D.chain (k.cast (congrArg (· + 1) hlen)))
      chain_zero := by
        rw [Fin.cast_zero, D.chain_zero, ← orderIsoShiftedYoungDiagram_bot,
          orderIsoShiftedYoungDiagram.symm_apply_apply]
      chain_last := by
        rw [show (Fin.last x.edgeCount).cast _ =
          Fin.last (orderIsoShiftedYoungDiagram x).card from Fin.ext hlen,
          D.chain_last, orderIsoShiftedYoungDiagram.symm_apply_apply]
      chain_covBy := fun i ↦ (apply_covBy_apply_iff orderIsoShiftedYoungDiagram.symm).mpr
        (D.chain_covBy (i.cast hlen)) }
  left_inv C := SaturatedChainTo.ext <| funext fun k ↦ by
    dsimp only; rw [Fin.cast_cast, Fin.cast_eq_self, orderIsoShiftedYoungDiagram.symm_apply_apply]
  right_inv D := Papers.arxiv_2205_08795.SaturatedChainTo.ext <| funext fun k ↦ by
    dsimp only; rw [Fin.cast_cast, Fin.cast_eq_self, orderIsoShiftedYoungDiagram.apply_symm_apply]

/-- Decidable equality on `x.SaturatedChainTo`. -/
noncomputable instance instDecidableEq (x : ConnThresholdIso) : DecidableEq x.SaturatedChainTo :=
  Equiv.decidableEq (equivShifted x)
/-- Finite-type structure on `x.SaturatedChainTo`. -/
noncomputable instance instFintype (x : ConnThresholdIso) : Fintype x.SaturatedChainTo :=
  Fintype.ofEquiv _ (equivShifted x).symm
end SaturatedChainTo

/-- Number `ℓ(x)` of saturated chains in `ConnThresholdIso` from `⊥` to `x`. -/
noncomputable def saturatedChainCount (x : ConnThresholdIso) : ℕ :=
  Fintype.card x.SaturatedChainTo
theorem saturatedChainCount_def (x : ConnThresholdIso) :
    x.saturatedChainCount = Fintype.card x.SaturatedChainTo := (rfl)
@[simp] theorem saturatedChainCount_eq_shifted (x : ConnThresholdIso) :
    x.saturatedChainCount = shiftedSaturatedChainCount (orderIsoShiftedYoungDiagram x) := by
  rw [saturatedChainCount_def, shiftedSaturatedChainCount_def]
  exact Fintype.card_congr (SaturatedChainTo.equivShifted x)
/-- Equality between `x.saturatedChainCount` and that of `orderIsoThresholdEigenDiagram x`. -/
theorem saturatedChainCount_eq_thresholdEigen (x : ConnThresholdIso) :
    x.saturatedChainCount = (orderIsoThresholdEigenDiagram x).saturatedChainCount := by
  rw [saturatedChainCount_eq_shifted,
    ThresholdEigenDiagram.saturatedChainCount_eq_shifted, orderIsoShiftedYoungDiagram_apply]

/-- Sum of shifted threshold eigenvalue parts `λ_i = π.rowLen i - (i + 1)`
(`i < diagramTrace π`) equals `x.edgeCount`. -/
theorem sum_rowLen_sub_eq_edgeCount (x : ConnThresholdIso) :
    (∑ i ∈ Finset.range (diagramTrace (orderIsoThresholdEigenDiagram x).val),
      ((orderIsoThresholdEigenDiagram x).val.rowLen i - (i + 1))) = x.edgeCount := by
  rw [← ThresholdEigenDiagram.rank_eq_sum_rowLen_sub, ThresholdEigenDiagram.rank_def,
    edgeCount_eq_card_orderIsoShiftedYoungDiagram, orderIsoShiftedYoungDiagram_apply]

/-- **Schur's shifted hook-length formula** for saturated chains from `⊥` to `x` in
`ConnThresholdIso`, in terms of `λ_i = π.rowLen i - (i + 1)` (`i < diagramTrace π`) and
`t = x.edgeCount`. -/
theorem cast_saturatedChainCount_eq_schur (x : ConnThresholdIso) :
    (x.saturatedChainCount : ℚ) =
      let π := (orderIsoThresholdEigenDiagram x).val
      let lam := fun i ↦ π.rowLen i - (i + 1)
      ((x.edgeCount.factorial : ℚ) / ∏ i ∈ Finset.range (diagramTrace π),
          ((lam i).factorial : ℚ)) *
        ∏ r ∈ Finset.range (diagramTrace π), ∏ s ∈ Finset.Ico (r + 1) (diagramTrace π),
          ((lam r : ℚ) - (lam s : ℚ)) / ((lam r : ℚ) + (lam s : ℚ)) := by
  rw [saturatedChainCount_eq_thresholdEigen,
    ThresholdEigenDiagram.cast_saturatedChainCount_eq_schur]
  dsimp only; rw [sum_rowLen_sub_eq_edgeCount]

/-- **Schur's shifted hook-length formula** evaluated on any concrete connected finite threshold
graph `G` via `π = (degreeDiagram G).transpose` and `t = G.edgeFinset.card`. -/
theorem cast_saturatedChainCount_toConnThresholdIso_eq_schur {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hG : G.IsThresholdGraph) :
    ((toConnThresholdIso G hc hG).saturatedChainCount : ℚ) =
      let π := (degreeDiagram G).transpose
      let lam := fun i ↦ π.rowLen i - (i + 1)
      ((G.edgeFinset.card.factorial : ℚ) / ∏ i ∈ Finset.range (diagramTrace π),
          ((lam i).factorial : ℚ)) *
        ∏ r ∈ Finset.range (diagramTrace π), ∏ s ∈ Finset.Ico (r + 1) (diagramTrace π),
          ((lam r : ℚ) - (lam s : ℚ)) / ((lam r : ℚ) + (lam s : ℚ)) := by
  rw [cast_saturatedChainCount_eq_schur]; dsimp only
  rw [val_orderIsoThresholdEigenDiagram_toConnThresholdIso, edgeCount_toConnThresholdIso]
end ConnThresholdIso

/-! ### 3. Fixed-Vertex-Count Slices `ConnThresholdIsoOfCard` and `ThresholdEigenOfCard` -/

/-- Graph-isomorphism setoid on connected threshold graphs on `Fin n`. -/
def connThresholdOfCardSetoid (n : ℕ) :
    Setoid { G : SimpleGraph (Fin n) // G.Connected ∧ G.IsThresholdGraph } where
  r G₁ G₂ := Nonempty (G₁.1 ≃g G₂.1)
  iseqv := { refl := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, symm := fun ⟨e⟩ ↦ ⟨e.symm⟩,
             trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Poset `ℱ_n` of isomorphism classes of connected threshold simple graphs on `n` vertices. -/
def ConnThresholdIsoOfCard (n : ℕ) : Type := Quotient (connThresholdOfCardSetoid n)

namespace ConnThresholdIsoOfCard
/-- Subgraph-containment relation on `ConnThresholdIsoOfCard n` lifted from `SubgraphLE`. -/
def rel {n : ℕ} : ConnThresholdIsoOfCard n → ConnThresholdIsoOfCard n → Prop :=
  Quotient.lift₂ (fun G₁ G₂ ↦ SubgraphLE G₁.1 G₂.1)
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ propext (subgraphLE_congr_iso e₁ e₂))
/-- Reflexivity of `ConnThresholdIsoOfCard.rel`. -/
theorem rel_refl {n : ℕ} (x : ConnThresholdIsoOfCard n) : rel x x :=
  Quotient.inductionOn x fun G ↦ SubgraphLE.refl G.1
/-- Transitivity of `ConnThresholdIsoOfCard.rel`. -/
theorem rel_trans {n : ℕ} {x y z : ConnThresholdIsoOfCard n} : rel x y → rel y z → rel x z :=
  Quotient.inductionOn₃ x y z fun _ _ _ ↦ SubgraphLE.trans
/-- Antisymmetry of `ConnThresholdIsoOfCard.rel`. -/
theorem rel_antisymm {n : ℕ} {x y : ConnThresholdIsoOfCard n} : rel x y → rel y x → x = y :=
  Quotient.inductionOn₂ x y fun G₁ G₂ h₁ h₂ ↦ Quotient.sound <| by
    let _ := Classical.decRel G₁.1.Adj; let _ := Classical.decRel G₂.1.Adj
    exact nonempty_iso_of_connected_of_degreeDiagram_eq G₁.2.2 G₂.2.2 G₁.2.1 G₂.2.1
      (YoungDiagram.transpose_eq_iff.mp (le_antisymm
        ((exists_subgraph_emb_iff_transpose_le G₁.2.2 G₂.2.2 G₁.2.1 G₂.2.1).mp
          (subgraphLE_iff.mp h₁))
        ((exists_subgraph_emb_iff_transpose_le G₂.2.2 G₁.2.2 G₂.2.1 G₁.2.1).mp
          (subgraphLE_iff.mp h₂))))
/-- Partial order on `ConnThresholdIsoOfCard n` induced by `SubgraphLE`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (ConnThresholdIsoOfCard n) where
  le := rel; le_refl := rel_refl; le_trans _ _ _ := rel_trans; le_antisymm _ _ := rel_antisymm
/-- `ConnThresholdIsoOfCard 0` is empty. -/
instance instIsEmptyZero : IsEmpty (ConnThresholdIsoOfCard 0) :=
  ⟨fun x ↦ Quotient.inductionOn x fun G ↦ isEmptyElim G.2.1.nonempty.some⟩
/-- Induced-subposet order embedding `ConnThresholdIsoOfCard (n + 1) ↪o ConnThresholdIso`. -/
def toConnThresholdIsoOrderEmbedding (n : ℕ) :
    ConnThresholdIsoOfCard (n + 1) ↪o ConnThresholdIso :=
  OrderEmbedding.ofMapLEIff
    (Quotient.lift (fun G ↦ Quotient.mk connThresholdSetoid ⟨n, G⟩)
      (fun _ _ h ↦ Quotient.sound h))
    fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ Iff.rfl
end ConnThresholdIsoOfCard

/-- Map any connected threshold graph `G` on `[Fintype V]` with `Fintype.card V = n` to its
isomorphism class in `ConnThresholdIsoOfCard n`. -/
noncomputable def toConnThresholdIsoOfCard {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V)
    (hc : G.Connected) (hG : G.IsThresholdGraph) (hcard : Fintype.card V = n) :
    ConnThresholdIsoOfCard n :=
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  Quotient.mk (connThresholdOfCardSetoid n)
    ⟨G.map e, (SimpleGraph.Iso.map e G).connected_iff.mp hc,
      (SimpleGraph.Iso.map e G).isThresholdGraph_iff.mp hG⟩

@[simp, grind =] theorem toConnThresholdIsoOfCard_eq_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {n : ℕ} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {hc₁ : G₁.Connected} {hG₁ : G₁.IsThresholdGraph} {hcard₁ : Fintype.card V₁ = n}
    {hc₂ : G₂.Connected} {hG₂ : G₂.IsThresholdGraph} {hcard₂ : Fintype.card V₂ = n} :
    toConnThresholdIsoOfCard G₁ hc₁ hG₁ hcard₁ =
      toConnThresholdIsoOfCard G₂ hc₂ hG₂ hcard₂ ↔ Nonempty (G₁ ≃g G₂) :=
  Quotient.eq.trans
    ⟨fun ⟨φ⟩ ↦ ⟨(SimpleGraph.Iso.map _ G₁).trans (φ.trans (SimpleGraph.Iso.map _ G₂).symm)⟩,
     fun ⟨ψ⟩ ↦ ⟨(SimpleGraph.Iso.map _ G₁).symm.trans (ψ.trans (SimpleGraph.Iso.map _ G₂))⟩⟩

@[simp, grind =] theorem toConnThresholdIsoOfCard_le_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {n : ℕ} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {hc₁ : G₁.Connected} {hG₁ : G₁.IsThresholdGraph} {hcard₁ : Fintype.card V₁ = n}
    {hc₂ : G₂.Connected} {hG₂ : G₂.IsThresholdGraph} {hcard₂ : Fintype.card V₂ = n} :
    toConnThresholdIsoOfCard G₁ hc₁ hG₁ hcard₁ ≤
      toConnThresholdIsoOfCard G₂ hc₂ hG₂ hcard₂ ↔ SubgraphLE G₁ G₂ :=
  (subgraphLE_congr_iso (SimpleGraph.Iso.map _ G₁) (SimpleGraph.Iso.map _ G₂)).symm

@[simp, grind =]
theorem ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding_apply
    {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) (hc : G.Connected)
    (hG : G.IsThresholdGraph) (hcard : Fintype.card V = n + 1) :
    ConnThresholdIsoOfCard.toConnThresholdIsoOrderEmbedding n
      (toConnThresholdIsoOfCard G hc hG hcard) = toConnThresholdIso G hc hG :=
  Quotient.sound ⟨(SimpleGraph.Iso.map _ G).symm.trans (SimpleGraph.Iso.map _ G)⟩

/-- Subposet `ℋ_n` of threshold eigenvalue partitions realized by connected threshold graphs on
`Fin n`. -/
@[expose] def ThresholdEigenOfCard (n : ℕ) : Type :=
  { π : ThresholdEigenDiagram //
    ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = π.val }

namespace ThresholdEigenOfCard
/-- Construct an element of `ThresholdEigenOfCard n`. -/
def mk {n : ℕ} (π : ThresholdEigenDiagram)
    (h : ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = π.val) :
    ThresholdEigenOfCard n := ⟨π, h⟩
/-- Underlying `ThresholdEigenDiagram` of `π : ThresholdEigenOfCard n`. -/
def val {n : ℕ} (π : ThresholdEigenOfCard n) : ThresholdEigenDiagram := π.1
/-- Coercion from `ThresholdEigenOfCard n` to `ThresholdEigenDiagram`. -/
instance instCoeOut (n : ℕ) : CoeOut (ThresholdEigenOfCard n) ThresholdEigenDiagram := ⟨val⟩
/-- Existence witness of a connected threshold graph on `Fin n` realizing `π`. -/
theorem exists_graph {n : ℕ} (π : ThresholdEigenOfCard n) :
    ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = π.val.val := π.2
@[simp] theorem val_mk {n : ℕ} (π : ThresholdEigenDiagram)
    (h : ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = π.val) :
    (mk π h).val = π := (rfl)
@[ext] theorem ext {n : ℕ} {π₁ π₂ : ThresholdEigenOfCard n} (h : π₁.val = π₂.val) : π₁ = π₂ :=
  Subtype.ext h

/-- Partial order on `ThresholdEigenOfCard n` induced by diagram containment. -/
instance instPartialOrder (n : ℕ) : PartialOrder (ThresholdEigenOfCard n) :=
  PartialOrder.lift val (fun _ _ ↦ ext)
@[simp, grind =] theorem le_iff {n : ℕ} {π₁ π₂ : ThresholdEigenOfCard n} :
    π₁ ≤ π₂ ↔ π₁.val ≤ π₂.val := Iff.rfl
@[simp, grind =] theorem lt_iff {n : ℕ} {π₁ π₂ : ThresholdEigenOfCard n} :
    π₁ < π₂ ↔ π₁.val < π₂.val := Iff.rfl
/-- Constructive decidable equality on `ThresholdEigenOfCard n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (ThresholdEigenOfCard n) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.val = π₂.val) ThresholdEigenOfCard.ext_iff.symm
/-- Constructive decidable containment on `ThresholdEigenOfCard n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (ThresholdEigenOfCard n) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.val ≤ π₂.val) le_iff.symm
/-- Constructive decidable strict containment on `ThresholdEigenOfCard n`. -/
instance instDecidableLT (n : ℕ) : DecidableLT (ThresholdEigenOfCard n) :=
  fun π₁ π₂ ↦ decidable_of_iff (π₁.val < π₂.val) lt_iff.symm

/-- Induced-subposet order embedding `ThresholdEigenOfCard n ↪o ThresholdEigenDiagram`. -/
def toThresholdEigenDiagramOrderEmbedding (n : ℕ) :
    ThresholdEigenOfCard n ↪o ThresholdEigenDiagram :=
  OrderEmbedding.ofMapLEIff val fun _ _ ↦ Iff.rfl
/-- `ThresholdEigenOfCard 0` is empty. -/
instance instIsEmptyZero : IsEmpty (ThresholdEigenOfCard 0) :=
  ⟨fun ⟨_, _, _, hc, _, _⟩ ↦ isEmptyElim hc.nonempty.some⟩

/-- Characterization of threshold eigenvalue partitions realized on `Fin 1`: only `⊥` occurs. -/
theorem exists_graph_fin_one_iff {π : ThresholdEigenDiagram} :
    (∃ G : SimpleGraph (Fin 1), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = π.val) ↔
    π = ⊥ := by
  refine ⟨fun ⟨G, inst, hc, hG, hdeg⟩ ↦ ?_, fun hbot ↦ ?_⟩
  · have hcard := @card_eq_rowLen_zero_degreeDiagram_add_one (Fin 1) _ G inst hG hc
    rw [Fintype.card_fin] at hcard
    have hcol0 : π.val.colLen 0 = 0 := by
      rw [← hdeg, YoungDiagram.colLen_transpose]; omega
    refine ThresholdEigenDiagram.ext (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
    rw [ThresholdEigenDiagram.val_bot, YoungDiagram.rowLen_bot]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by rw [hcol0]; exact Nat.zero_le i)
  · subst hbot
    refine ⟨thresholdOfCode (fun _ : Fin 1 ↦ false),
      instDecidableRelThresholdOfCode _,
      connected_thresholdOfCode_iff.mpr (Or.inl rfl),
      isThresholdGraph_thresholdOfCode _,
      YoungDiagram.rowLen_injective (funext fun r ↦ ?_)⟩
    rw [ThresholdEigenDiagram.val_bot, YoungDiagram.rowLen_transpose, YoungDiagram.rowLen_bot,
      colLen_degreeDiagram, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    have hlt := (thresholdOfCode (fun _ : Fin 1 ↦ false)).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt; omega

/-- Characterization of threshold eigenvalue partitions realized on `Fin (m + 2)`: `π` lies in
`ThresholdEigenOfCard (m + 2)` iff `(toShifted π.val).rowLen 0 = m + 1`. -/
theorem exists_graph_fin_succ_succ_iff {m : ℕ} {π : ThresholdEigenDiagram} :
    (∃ G : SimpleGraph (Fin (m + 2)), ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = π.val) ↔
    (toShifted π.val).rowLen 0 = m + 1 := by
  refine ⟨fun ⟨G, inst, hc, hG, hdeg⟩ ↦ ?_, fun hrow0 ↦ ?_⟩
  · have hcard := @card_eq_rowLen_zero_degreeDiagram_add_one (Fin (m + 2)) _ G inst hG hc
    rw [Fintype.card_fin] at hcard
    rw [rowLen_toShifted, Nat.sub_zero, ← hdeg, YoungDiagram.colLen_transpose]; omega
  · obtain ⟨k, b, hc, hdeg⟩ := isThresholdEigenPartition_iff_exists_connected_thresholdOfCode.mp
      π.isThresholdEigenPartition
    have hcard := card_eq_rowLen_zero_degreeDiagram_add_one
      (isThresholdGraph_thresholdOfCode b) hc
    rw [Fintype.card_fin, ← YoungDiagram.colLen_transpose, hdeg] at hcard
    rw [rowLen_toShifted, Nat.sub_zero] at hrow0
    let e : Fin (k + 1) ≃ Fin (m + 2) := finCongr (by omega)
    let b' : Fin (m + 2) → Bool := b ∘ e.symm
    let φ : thresholdOfCode b ≃g thresholdOfCode b' :=
      { toEquiv := e, map_rel_iff' := by simp [thresholdOfCode_adj, b', e] }
    refine ⟨thresholdOfCode b', instDecidableRelThresholdOfCode b',
      φ.connected_iff.mp hc, isThresholdGraph_thresholdOfCode b', ?_⟩
    rw [← degreeDiagram_congr_iso φ, hdeg]

/-- Antitonicity of `i ↦ S.rowLen (i + 1)` on `Fin m`. -/
theorem antitone_rowLen_succ (m : ℕ) (S : ShiftedYoungDiagram) :
    Antitone (fun i : Fin m ↦ S.rowLen (i.val + 1)) :=
  fun _ _ hij ↦ S.rowLen_anti (Nat.add_le_add_right hij 1)

/-- Strict decrease of positive entries of `i ↦ S.rowLen (i + 1)` on `Fin m`. -/
theorem strictAnti_rowLen_succ (m : ℕ) (S : ShiftedYoungDiagram) (i j : Fin m) (hij : i < j)
    (hpos : 0 < S.rowLen (i.val + 1)) : S.rowLen (j.val + 1) < S.rowLen (i.val + 1) :=
  S.rowLen_strictAnti (Nat.add_lt_add_right hij 1) hpos

/-- Drop row `0` from `S : ShiftedYoungDiagram` with `S.rowLen 0 = m + 1` to obtain an element
of `Bounded m`. -/
def dropRowZero {m : ℕ} (S : ShiftedYoungDiagram) (hS : S.rowLen 0 = m + 1) : Bounded m :=
  Bounded.mk (ShiftedYoungDiagram.ofRowLensFin (fun i : Fin m ↦ S.rowLen (i.val + 1))
      (antitone_rowLen_succ m S) (strictAnti_rowLen_succ m S)) <| by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ le_rfl).le
    · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨0, hm⟩]; change S.rowLen 1 ≤ m
      have := S.rowLen_strictAnti Nat.zero_lt_one (by omega); omega

@[simp, grind =] theorem rowLen_dropRowZero {m : ℕ} (S : ShiftedYoungDiagram)
    (hS : S.rowLen 0 = m + 1) (i : ℕ) : (dropRowZero S hS).val.rowLen i = S.rowLen (i + 1) := by
  have hval : (dropRowZero S hS).val =
      ShiftedYoungDiagram.ofRowLensFin (fun i : Fin m ↦ S.rowLen (i.val + 1))
        (antitone_rowLen_succ m S) (strictAnti_rowLen_succ m S) := Bounded.val_mk _ _
  rw [hval]
  by_cases hi : i < m
  · exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
  · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _ (not_lt.mp hi)]
    symm; by_contra hnz
    have hpos : 0 < S.shape.rowLen (i + 1) := by
      rw [← ShiftedYoungDiagram.rowLen_def]; exact Nat.pos_of_ne_zero hnz
    have hb := S.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le (i + 1)) hpos
    rw [← ShiftedYoungDiagram.rowLen_def, ← ShiftedYoungDiagram.rowLen_def, hS] at hb; omega

/-- Row-length sequence `(m + 1, T.rowLen 0, …, T.rowLen (m - 1))` on `Fin (m + 1)`. -/
def consRowZeroFun (m : ℕ) (T : Bounded m) : Fin (m + 1) → ℕ :=
  Fin.cases (m + 1) (fun i : Fin m ↦ T.val.rowLen i.val)

/-- Antitonicity of `consRowZeroFun m T`. -/
theorem antitone_consRowZeroFun (m : ℕ) (T : Bounded m) : Antitone (consRowZeroFun m T) := by
  intro i j hij; cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => exact le_rfl
    | succ j =>
      simp only [consRowZeroFun, Fin.cases_zero, Fin.cases_succ]
      have := (T.val.rowLen_anti (Nat.zero_le j.val)).trans T.rowLen_zero_le; omega
  | succ i => cases j using Fin.cases with
    | zero => exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i))
    | succ j =>
      simp only [consRowZeroFun, Fin.cases_succ]
      exact T.val.rowLen_anti (Fin.succ_le_succ_iff.mp hij)

/-- Strict decrease of positive entries of `consRowZeroFun m T`. -/
theorem strictAnti_consRowZeroFun (m : ℕ) (T : Bounded m) (i j : Fin (m + 1))
    (hij : i < j) (hpos : 0 < consRowZeroFun m T i) :
    consRowZeroFun m T j < consRowZeroFun m T i := by
  cases i using Fin.cases with
  | zero => cases j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j =>
      simp only [consRowZeroFun, Fin.cases_zero, Fin.cases_succ]
      have := (T.val.rowLen_anti (Nat.zero_le j.val)).trans T.rowLen_zero_le; omega
  | succ i => cases j using Fin.cases with
    | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
    | succ j =>
      simp only [consRowZeroFun, Fin.cases_succ] at hpos ⊢
      exact T.val.rowLen_strictAnti (Fin.succ_lt_succ_iff.mp hij) hpos

/-- Prepend a top shifted row of length `m + 1` to `T : Bounded m`. -/
def consRowZero (m : ℕ) (T : Bounded m) : ShiftedYoungDiagram :=
  ShiftedYoungDiagram.ofRowLensFin (consRowZeroFun m T) (antitone_consRowZeroFun m T)
    (strictAnti_consRowZeroFun m T)

@[simp, grind =] theorem rowLen_consRowZero_zero (m : ℕ) (T : Bounded m) :
    (consRowZero m T).rowLen 0 = m + 1 :=
  ShiftedYoungDiagram.rowLen_ofRowLensFin (consRowZeroFun m T) _ _ 0

@[simp, grind =] theorem rowLen_consRowZero_succ (m : ℕ) (T : Bounded m) (i : ℕ) :
    (consRowZero m T).rowLen (i + 1) = T.val.rowLen i := by
  change (ShiftedYoungDiagram.ofRowLensFin (consRowZeroFun m T) (antitone_consRowZeroFun m T)
    (strictAnti_consRowZeroFun m T)).rowLen (i + 1) = T.val.rowLen i
  by_cases hi : i < m
  · exact ShiftedYoungDiagram.rowLen_ofRowLensFin _ _ _ (Fin.succ ⟨i, hi⟩)
  · rw [ShiftedYoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ _
      (Nat.add_le_add_right (not_lt.mp hi) 1)]
    symm; by_contra hnz
    have hpos : 0 < T.val.shape.rowLen i := by
      rw [← ShiftedYoungDiagram.rowLen_def]; exact Nat.pos_of_ne_zero hnz
    have hb := T.val.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le i) hpos
    have hm := T.rowLen_zero_le
    rw [← ShiftedYoungDiagram.rowLen_def, ← ShiftedYoungDiagram.rowLen_def] at hb; omega

/-- Order isomorphism `ThresholdEigenOfCard (m + 2) ≃o Bounded m`, dropping shifted row `0` of
length `m + 1` and inversely prepending row `0` of length `m + 1`. -/
def orderIsoBounded (m : ℕ) : ThresholdEigenOfCard (m + 2) ≃o Bounded m where
  toFun π := dropRowZero (toShifted π.val.val) (exists_graph_fin_succ_succ_iff.mp π.exists_graph)
  invFun T := mk (orderIsoThresholdEigenDiagram (consRowZero m T)) <|
    exists_graph_fin_succ_succ_iff.mpr <| by
      rw [val_orderIsoThresholdEigenDiagram_apply, toShifted_toThresholdDiagram,
        rowLen_consRowZero_zero]
  left_inv π := by
    dsimp only; refine ext (orderIsoThresholdEigenDiagram.symm.injective ?_)
    rw [val_mk, orderIsoThresholdEigenDiagram.symm_apply_apply,
      orderIsoThresholdEigenDiagram_symm_apply]
    refine ShiftedYoungDiagram.rowLen_injective (funext fun r ↦ ?_)
    cases r with
    | zero =>
      rw [rowLen_consRowZero_zero]; exact (exists_graph_fin_succ_succ_iff.mp π.exists_graph).symm
    | succ i => rw [rowLen_consRowZero_succ, rowLen_dropRowZero]
  right_inv T := Bounded.ext <| ShiftedYoungDiagram.rowLen_injective <| funext fun i ↦ by
    dsimp only; rw [rowLen_dropRowZero, val_mk, val_orderIsoThresholdEigenDiagram_apply,
      toShifted_toThresholdDiagram, rowLen_consRowZero_succ]
  map_rel_iff' {π₁ π₂} := by
    have hle_row : ∀ {A B : ShiftedYoungDiagram}, A ≤ B ↔ ∀ r, A.rowLen r ≤ B.rowLen r := by
      intro A B; rw [ShiftedYoungDiagram.le_iff_shape_le, YoungDiagram.le_iff_forall_rowLen_le]
      exact forall_congr' fun r ↦ by
        rw [ShiftedYoungDiagram.rowLen_def, ShiftedYoungDiagram.rowLen_def]
    change (dropRowZero (toShifted π₁.val.val)
        (exists_graph_fin_succ_succ_iff.mp π₁.exists_graph) ≤
      dropRowZero (toShifted π₂.val.val)
        (exists_graph_fin_succ_succ_iff.mp π₂.exists_graph)) ↔ π₁ ≤ π₂
    rw [Bounded.le_iff, hle_row, le_iff, ← orderIsoThresholdEigenDiagram.symm.map_rel_iff,
      orderIsoThresholdEigenDiagram_symm_apply, orderIsoThresholdEigenDiagram_symm_apply, hle_row]
    simp only [rowLen_dropRowZero]; refine ⟨fun h r ↦ ?_, fun h i ↦ h (i + 1)⟩
    cases r with
    | zero => rw [exists_graph_fin_succ_succ_iff.mp π₁.exists_graph,
        exists_graph_fin_succ_succ_iff.mp π₂.exists_graph]
    | succ i => exact h i

@[simp, grind =] theorem rowLen_val_orderIsoBounded_apply {m : ℕ}
    (π : ThresholdEigenOfCard (m + 2)) (i : ℕ) :
    (orderIsoBounded m π).val.rowLen i = (toShifted π.val.val).rowLen (i + 1) :=
  rowLen_dropRowZero (toShifted π.val.val) (exists_graph_fin_succ_succ_iff.mp π.exists_graph) i
@[simp, grind =] theorem val_orderIsoBounded_symm_apply {m : ℕ} (T : Bounded m) :
    ((orderIsoBounded m).symm T).val = orderIsoThresholdEigenDiagram (consRowZero m T) := (rfl)

/-- Order isomorphism `ThresholdEigenOfCard 1 ≃o Bounded 0`. -/
def orderIsoBoundedOne : ThresholdEigenOfCard 1 ≃o Bounded 0 where
  toFun _ := ⊥
  invFun _ := mk ⊥ (exists_graph_fin_one_iff.mpr rfl)
  left_inv π := ext (exists_graph_fin_one_iff.mp π.exists_graph).symm
  right_inv T := Bounded.ext <| ShiftedYoungDiagram.rowLen_injective <| funext fun i ↦ by
    have hi := (T.val.rowLen_anti (Nat.zero_le i)).trans T.rowLen_zero_le
    rw [Bounded.val_bot, ShiftedYoungDiagram.rowLen_bot]; omega
  map_rel_iff' {π₁ π₂} := by
    have h₁ : π₁.val = ⊥ := exists_graph_fin_one_iff.mp π₁.exists_graph
    have h₂ : π₂.val = ⊥ := exists_graph_fin_one_iff.mp π₂.exists_graph
    exact ⟨fun _ ↦ le_iff.mpr (by rw [h₁, h₂]), fun _ ↦ le_rfl⟩

/-- Unified order isomorphism `ThresholdEigenOfCard (n + 1) ≃o Bounded (n - 1)`. -/
def orderIsoBoundedPred : ∀ n : ℕ, ThresholdEigenOfCard (n + 1) ≃o Bounded (n - 1)
  | 0 => orderIsoBoundedOne
  | m + 1 => orderIsoBounded m

/-- Closure of `ThresholdEigenOfCard n` under binary joins in `ThresholdEigenDiagram`. -/
theorem sup_exists_graph :
    ∀ {n : ℕ} (x y : ThresholdEigenOfCard n),
      ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = (x.val ⊔ y.val).val
  | 0, x, _ => isEmptyElim x
  | 1, x, y => exists_graph_fin_one_iff.mpr <| by
      rw [exists_graph_fin_one_iff.mp x.exists_graph, exists_graph_fin_one_iff.mp y.exists_graph,
        sup_idem]
  | m + 2, x, y => exists_graph_fin_succ_succ_iff.mpr <| by
      rw [ThresholdEigenDiagram.val_sup,
        ← toThresholdDiagram_toShifted x.val.isThresholdEigenPartition,
        ← toThresholdDiagram_toShifted y.val.isThresholdEigenPartition,
        ← toThresholdDiagram_sup, toShifted_toThresholdDiagram, shiftedRowLen_sup,
        exists_graph_fin_succ_succ_iff.mp x.exists_graph,
        exists_graph_fin_succ_succ_iff.mp y.exists_graph, max_self]

/-- Closure of `ThresholdEigenOfCard n` under binary meets in `ThresholdEigenDiagram`. -/
theorem inf_exists_graph :
    ∀ {n : ℕ} (x y : ThresholdEigenOfCard n),
      ∃ G : SimpleGraph (Fin n), ∃ (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsThresholdGraph ∧ (degreeDiagram G).transpose = (x.val ⊓ y.val).val
  | 0, x, _ => isEmptyElim x
  | 1, x, y => exists_graph_fin_one_iff.mpr <| by
      rw [exists_graph_fin_one_iff.mp x.exists_graph, exists_graph_fin_one_iff.mp y.exists_graph,
        inf_idem]
  | m + 2, x, y => exists_graph_fin_succ_succ_iff.mpr <| by
      rw [ThresholdEigenDiagram.val_inf,
        ← toThresholdDiagram_toShifted x.val.isThresholdEigenPartition,
        ← toThresholdDiagram_toShifted y.val.isThresholdEigenPartition,
        ← toThresholdDiagram_inf, toShifted_toThresholdDiagram, shiftedRowLen_inf,
        exists_graph_fin_succ_succ_iff.mp x.exists_graph,
        exists_graph_fin_succ_succ_iff.mp y.exists_graph, min_self]

/-- Join on `ThresholdEigenOfCard n`. -/
instance instMax (n : ℕ) : Max (ThresholdEigenOfCard n) where
  max x y := mk (x.val ⊔ y.val) (sup_exists_graph x y)
/-- Meet on `ThresholdEigenOfCard n`. -/
instance instMin (n : ℕ) : Min (ThresholdEigenOfCard n) where
  min x y := mk (x.val ⊓ y.val) (inf_exists_graph x y)
@[simp, grind =] theorem val_sup {n : ℕ} (x y : ThresholdEigenOfCard n) :
    (x ⊔ y).val = x.val ⊔ y.val := (rfl)
@[simp, grind =] theorem val_inf {n : ℕ} (x y : ThresholdEigenOfCard n) :
    (x ⊓ y).val = x.val ⊓ y.val := (rfl)
/-- Distributive lattice structure on `ThresholdEigenOfCard n`. -/
instance instDistribLattice (n : ℕ) : DistribLattice (ThresholdEigenOfCard n) :=
  Function.Injective.distribLattice val (fun _ _ ↦ ext) .rfl .rfl val_sup val_inf

/-- Bounded order structure on `ThresholdEigenOfCard (n + 1)`. -/
instance instBoundedOrder (n : ℕ) : BoundedOrder (ThresholdEigenOfCard (n + 1)) where
  bot := (orderIsoBoundedPred n).symm ⊥
  bot_le _ := (orderIsoBoundedPred n).symm_apply_le.mpr bot_le
  top := (orderIsoBoundedPred n).symm ⊤
  le_top _ := (orderIsoBoundedPred n).le_symm_apply.mpr le_top
/-- `ThresholdEigenOfCard (n + 1)` is inhabited by `⊥`. -/
instance instInhabitedSucc (n : ℕ) : Inhabited (ThresholdEigenOfCard (n + 1)) := ⟨⊥⟩
/-- Finite-type structure on `ThresholdEigenOfCard n`. -/
instance instFintype : ∀ n : ℕ, Fintype (ThresholdEigenOfCard n)
  | 0 => Fintype.ofIsEmpty
  | n + 1 => Fintype.ofEquiv _ (orderIsoBoundedPred n).symm.toEquiv

@[simp] theorem card_succ_succ (m : ℕ) : Fintype.card (ThresholdEigenOfCard (m + 2)) = 2 ^ m := by
  rw [Fintype.card_congr (orderIsoBounded m).toEquiv, Bounded.card_bounded]
@[simp] theorem card_one : Fintype.card (ThresholdEigenOfCard 1) = 1 := by
  rw [Fintype.card_congr orderIsoBoundedOne.toEquiv, Bounded.card_bounded, pow_zero]

/-- Self-duality order isomorphism
`ThresholdEigenOfCard (n + 1) ≃o (ThresholdEigenOfCard (n + 1))ᵒᵈ`. -/
def selfDualOrderIso (n : ℕ) :
    ThresholdEigenOfCard (n + 1) ≃o (ThresholdEigenOfCard (n + 1))ᵒᵈ :=
  (orderIsoBoundedPred n).trans
    ((Bounded.selfDualOrderIso (n - 1)).trans (orderIsoBoundedPred n).symm.dual)
end ThresholdEigenOfCard

namespace ConnThresholdIsoOfCard
/-- Order isomorphism `ℱ_n ≃o ℋ_n` between `ConnThresholdIsoOfCard n` and
`ThresholdEigenOfCard n`. -/
noncomputable def orderIsoThresholdEigenOfCard (n : ℕ) :
    ConnThresholdIsoOfCard n ≃o ThresholdEigenOfCard n where
  toFun := Quotient.lift
    (fun G ↦ let inst := Classical.decRel G.1.Adj
      ThresholdEigenOfCard.mk
        (ThresholdEigenDiagram.mk (@degreeDiagram (Fin n) _ G.1 inst).transpose
          (@isThresholdEigenPartition_transpose_degreeDiagram (Fin n) _ G.1 inst G.2.2))
        ⟨G.1, inst, G.2.1, G.2.2, rfl⟩)
    (fun G₁ G₂ ⟨e⟩ ↦ by
      let _ := Classical.decRel G₁.1.Adj; let _ := Classical.decRel G₂.1.Adj
      exact ThresholdEigenOfCard.ext (ThresholdEigenDiagram.ext
        (congrArg YoungDiagram.transpose (degreeDiagram_congr_iso e))))
  invFun π :=
    let h := π.exists_graph
    Quotient.mk (connThresholdOfCardSetoid n)
      ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩
  left_inv x := Quotient.inductionOn x fun G ↦ Quotient.sound <| by
    dsimp only; let instG := Classical.decRel G.1.Adj
    set hex : ∃ H : SimpleGraph (Fin n), ∃ (_ : DecidableRel H.Adj),
        H.Connected ∧ H.IsThresholdGraph ∧ (degreeDiagram H).transpose =
          (@degreeDiagram (Fin n) _ G.1 instG).transpose := ⟨G.1, instG, G.2.1, G.2.2, rfl⟩
    let instH := hex.choose_spec.choose
    exact @nonempty_iso_of_connected_of_degreeDiagram_eq (Fin n) (Fin n) _ _
      hex.choose G.1 instH instG hex.choose_spec.choose_spec.2.1 G.2.2
      hex.choose_spec.choose_spec.1 G.2.1
      (YoungDiagram.transpose_eq_iff.mp hex.choose_spec.choose_spec.2.2)
  right_inv π := by
    dsimp only; let h := π.exists_graph
    refine ThresholdEigenOfCard.ext (ThresholdEigenDiagram.ext ?_)
    change (@degreeDiagram (Fin n) _ h.choose
      (Classical.decRel h.choose.Adj)).transpose = π.val.val
    rw [degreeDiagram_congr_decidable h.choose (Classical.decRel h.choose.Adj)
      h.choose_spec.choose]
    exact h.choose_spec.choose_spec.2.2
  map_rel_iff' {x y} := Quotient.inductionOn₂ x y fun G₁ G₂ ↦ by
    dsimp only; let inst₁ := Classical.decRel G₁.1.Adj; let inst₂ := Classical.decRel G₂.1.Adj
    change (@degreeDiagram (Fin n) _ G₁.1 inst₁).transpose ≤
      (@degreeDiagram (Fin n) _ G₂.1 inst₂).transpose ↔ SubgraphLE G₁.1 G₂.1
    rw [← @exists_subgraph_emb_iff_transpose_le _ _ _ _ G₁.1 G₂.1 inst₁ inst₂
      G₁.2.2 G₂.2.2 G₁.2.1 G₂.2.1]
    exact subgraphLE_iff.symm

@[simp, grind =]
theorem val_orderIsoThresholdEigenOfCard_apply {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (hG : G.IsThresholdGraph)
    (hcard : Fintype.card V = n) :
    ((orderIsoThresholdEigenOfCard n (toConnThresholdIsoOfCard G hc hG hcard)).val).val =
      (degreeDiagram G).transpose := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let inst := Classical.decRel (G.map e).Adj
  change (@degreeDiagram _ _ (G.map e) inst).transpose = (degreeDiagram G).transpose
  exact congrArg YoungDiagram.transpose (@degreeDiagram_congr_iso _ _ _ _ (G.map e) G inst _
    (SimpleGraph.Iso.map e G).symm)

/-- Order isomorphism `ConnThresholdIsoOfCard (m + 2) ≃o Bounded m`. -/
noncomputable def orderIsoBounded (m : ℕ) : ConnThresholdIsoOfCard (m + 2) ≃o Bounded m :=
  (orderIsoThresholdEigenOfCard (m + 2)).trans (ThresholdEigenOfCard.orderIsoBounded m)
/-- Order isomorphism `ConnThresholdIsoOfCard 1 ≃o Bounded 0`. -/
noncomputable def orderIsoBoundedOne : ConnThresholdIsoOfCard 1 ≃o Bounded 0 :=
  (orderIsoThresholdEigenOfCard 1).trans ThresholdEigenOfCard.orderIsoBoundedOne

/-- Decidable equality on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instDecidableEq (n : ℕ) : DecidableEq (ConnThresholdIsoOfCard n) :=
  Equiv.decidableEq (orderIsoThresholdEigenOfCard n).toEquiv
/-- Decidable subgraph-containment order on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instDecidableLE (n : ℕ) : DecidableLE (ConnThresholdIsoOfCard n) :=
  fun x y ↦ decidable_of_iff
    (orderIsoThresholdEigenOfCard n x ≤ orderIsoThresholdEigenOfCard n y)
    (orderIsoThresholdEigenOfCard n).map_rel_iff
/-- Decidable strict subgraph-containment order on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instDecidableLT (n : ℕ) : DecidableLT (ConnThresholdIsoOfCard n) :=
  fun x y ↦ decidable_of_iff
    (orderIsoThresholdEigenOfCard n x < orderIsoThresholdEigenOfCard n y)
    (orderIsoThresholdEigenOfCard n).lt_iff_lt

/-- Join on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instMax (n : ℕ) : Max (ConnThresholdIsoOfCard n) where
  max x y := (orderIsoThresholdEigenOfCard n).symm
    (orderIsoThresholdEigenOfCard n x ⊔ orderIsoThresholdEigenOfCard n y)
/-- Meet on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instMin (n : ℕ) : Min (ConnThresholdIsoOfCard n) where
  min x y := (orderIsoThresholdEigenOfCard n).symm
    (orderIsoThresholdEigenOfCard n x ⊓ orderIsoThresholdEigenOfCard n y)
/-- `orderIsoThresholdEigenOfCard n` preserves binary joins. -/
@[grind =] theorem orderIsoThresholdEigenOfCard_sup {n : ℕ} (x y : ConnThresholdIsoOfCard n) :
    orderIsoThresholdEigenOfCard n (x ⊔ y) =
      orderIsoThresholdEigenOfCard n x ⊔ orderIsoThresholdEigenOfCard n y :=
  (orderIsoThresholdEigenOfCard n).apply_symm_apply _
/-- `orderIsoThresholdEigenOfCard n` preserves binary meets. -/
@[grind =] theorem orderIsoThresholdEigenOfCard_inf {n : ℕ} (x y : ConnThresholdIsoOfCard n) :
    orderIsoThresholdEigenOfCard n (x ⊓ y) =
      orderIsoThresholdEigenOfCard n x ⊓ orderIsoThresholdEigenOfCard n y :=
  (orderIsoThresholdEigenOfCard n).apply_symm_apply _

/-- Distributive lattice structure on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instDistribLattice (n : ℕ) : DistribLattice (ConnThresholdIsoOfCard n) :=
  Function.Injective.distribLattice (orderIsoThresholdEigenOfCard n)
    (orderIsoThresholdEigenOfCard n).injective
    (fun {_ _} ↦ (orderIsoThresholdEigenOfCard n).map_rel_iff)
    (fun {_ _} ↦ (orderIsoThresholdEigenOfCard n).lt_iff_lt)
    orderIsoThresholdEigenOfCard_sup orderIsoThresholdEigenOfCard_inf

/-- Bounded order structure on `ConnThresholdIsoOfCard (n + 1)`. -/
noncomputable instance instBoundedOrder (n : ℕ) :
    BoundedOrder (ConnThresholdIsoOfCard (n + 1)) where
  bot := (orderIsoThresholdEigenOfCard (n + 1)).symm ⊥
  bot_le _ := (orderIsoThresholdEigenOfCard (n + 1)).symm_apply_le.mpr bot_le
  top := (orderIsoThresholdEigenOfCard (n + 1)).symm ⊤
  le_top _ := (orderIsoThresholdEigenOfCard (n + 1)).le_symm_apply.mpr le_top
/-- `ConnThresholdIsoOfCard (n + 1)` is inhabited by `⊥`. -/
noncomputable instance instInhabitedSucc (n : ℕ) : Inhabited (ConnThresholdIsoOfCard (n + 1)) :=
  ⟨⊥⟩
/-- Finite-type structure on `ConnThresholdIsoOfCard n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (ConnThresholdIsoOfCard n) :=
  Fintype.ofEquiv _ (orderIsoThresholdEigenOfCard n).symm.toEquiv

@[simp] theorem card_succ_succ (m : ℕ) :
    Fintype.card (ConnThresholdIsoOfCard (m + 2)) = 2 ^ m := by
  rw [Fintype.card_congr (orderIsoThresholdEigenOfCard (m + 2)).toEquiv,
    ThresholdEigenOfCard.card_succ_succ]
@[simp] theorem card_one : Fintype.card (ConnThresholdIsoOfCard 1) = 1 := by
  rw [Fintype.card_congr (orderIsoThresholdEigenOfCard 1).toEquiv,
    ThresholdEigenOfCard.card_one]

/-- Self-duality order isomorphism
`ConnThresholdIsoOfCard (n + 1) ≃o (ConnThresholdIsoOfCard (n + 1))ᵒᵈ`. -/
noncomputable def selfDualOrderIso (n : ℕ) :
    ConnThresholdIsoOfCard (n + 1) ≃o (ConnThresholdIsoOfCard (n + 1))ᵒᵈ :=
  (orderIsoThresholdEigenOfCard (n + 1)).trans
    ((ThresholdEigenOfCard.selfDualOrderIso n).trans
      (orderIsoThresholdEigenOfCard (n + 1)).symm.dual)
end ConnThresholdIsoOfCard

end Papers.arxiv_2205_08795
