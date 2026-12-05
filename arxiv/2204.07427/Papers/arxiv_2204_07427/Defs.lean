module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Zubairu, A. Umar, J. A. Aliyu, "On
   certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain",
   arXiv:2204.07427 (v1), https://arxiv.org/abs/2204.07427. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.OrderTransformation
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Order-Decreasing Full Contraction Mappings of a Finite Chain: Definitions and Green's Relations

This module formalizes Sections 1 and 2 of M. M. Zubairu, A. Umar, and J. A. Aliyu, *On certain
Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain* (`arXiv:2204.07427v1`),
under standard Lean axioms:

1. **Finite chain `[n] = {1, ..., n}` (`Chain n`)**: `Chain`, `mkChain`, `chainBot`, `chainTop`,
   `chainOrderIsoFin`, `card_chain`, `natCard_chain`, and interval clamping `chainClamp`.
2. **Self-map properties**: `IsOrderPreservingMap`, `IsOrderReversingMap`, `IsOrderIncreasingMap`,
   `IsOrderDecreasingMap`, `IsIsometryMap`, `IsContractionMap`, step characterization
   `isContractionMap_and_monotone_iff_step`, and discrete intermediate-value surjectivity
   `val_image_range_eq_Icc_of_isContractionMap_of_monotone`.
3. **Transformation monoids (`PartialTrans n`, `FullTrans n`)**: diagram-order multiplication,
   `dom`, `im`, `partialId`, `fullToPartialTrans`, `fixedPoints`,
   `fullTrans_isIdempotentElem_iff_range_eq_fixedPoints`, and `IsSemilatticeSemigroup`.
4. **Contraction submonoids (`CT n`, `OCT n`, `ORCT n`, `ODCT n`)**: submonoids, inclusions,
   injective `MonoidHom`s, evaluations, images, ranks, Nat-fiber finsets (`octPreimageNat`,
   `odctPreimageNat`), and `isOrderDecreasingMap_of_oct_of_eval_bot`.
5. **Kernel partitions, transversals, and block decompositions**: `octKerBlocks`, `IsTransversal`,
   `IsConvexChainSet`, `IsAdmissibleTransversal`, `IsConvexKernelPartition`, `HasOCTBlockForm`,
   `HasODCTBlockForm`, `oct_exists_hasOCTBlockForm`, `odct_exists_hasODCTBlockForm`,
   `odctIm_val_eq_Icc`, `odctIm_eq_of_odctRank_eq`, and `odct_eq_of_ker_eq`.
6. **Regularity and Green's relations on `ODCT n`**: `IsJTrivial`, `IsRTrivial`, `IsLTrivial`,
   `odctEval_le_of_greenJLE`, `isJTrivial_odct`, `isCombinatorial_odct`,
   `odct_green_relations_eq`, and `odct_isRegularElem_iff_isIdempotentElem`.

## Main declarations

- `Papers.arxiv_2204_07427.Chain`, `Papers.arxiv_2204_07427.chainOrderIsoFin`,
  `Papers.arxiv_2204_07427.chainClamp`.
- `Papers.arxiv_2204_07427.IsOrderPreservingMap`, `Papers.arxiv_2204_07427.IsOrderReversingMap`,
  `Papers.arxiv_2204_07427.IsOrderIncreasingMap`,
  `Papers.arxiv_2204_07427.IsOrderDecreasingMap`, `Papers.arxiv_2204_07427.IsIsometryMap`,
  `Papers.arxiv_2204_07427.IsContractionMap`,
  `Papers.arxiv_2204_07427.isContractionMap_and_monotone_iff_step`,
  `Papers.arxiv_2204_07427.val_image_range_eq_Icc_of_isContractionMap_of_monotone`.
- `Papers.arxiv_2204_07427.PartialTrans`, `Papers.arxiv_2204_07427.FullTrans`,
  `Papers.arxiv_2204_07427.partialId`, `Papers.arxiv_2204_07427.fullToPartialTrans`,
  `Papers.arxiv_2204_07427.fullTrans_isIdempotentElem_iff_range_eq_fixedPoints`,
  `Papers.arxiv_2204_07427.IsSemilatticeSemigroup`.
- `Papers.arxiv_2204_07427.CT`, `Papers.arxiv_2204_07427.OCT`, `Papers.arxiv_2204_07427.ORCT`,
  `Papers.arxiv_2204_07427.ODCT`, `Papers.arxiv_2204_07427.octRank`,
  `Papers.arxiv_2204_07427.odctRank`, `Papers.arxiv_2204_07427.octPreimageNat`,
  `Papers.arxiv_2204_07427.odctPreimageNat`,
  `Papers.arxiv_2204_07427.isOrderDecreasingMap_of_oct_of_eval_bot`.
- `Papers.arxiv_2204_07427.IsTransversal`, `Papers.arxiv_2204_07427.IsConvexChainSet`,
  `Papers.arxiv_2204_07427.IsAdmissibleTransversal`,
  `Papers.arxiv_2204_07427.IsConvexKernelPartition`,
  `Papers.arxiv_2204_07427.HasOCTBlockForm`, `Papers.arxiv_2204_07427.HasODCTBlockForm`,
  `Papers.arxiv_2204_07427.oct_exists_hasOCTBlockForm`,
  `Papers.arxiv_2204_07427.odct_exists_hasODCTBlockForm`,
  `Papers.arxiv_2204_07427.odctIm_val_eq_Icc`,
  `Papers.arxiv_2204_07427.odctIm_eq_of_odctRank_eq`,
  `Papers.arxiv_2204_07427.odct_eq_of_ker_eq`.
- `Papers.arxiv_2204_07427.IsJTrivial`, `Papers.arxiv_2204_07427.isJTrivial_odct`,
  `Papers.arxiv_2204_07427.isCombinatorial_odct`,
  `Papers.arxiv_2204_07427.odct_green_relations_eq`,
  `Papers.arxiv_2204_07427.odct_isRegularElem_iff_isIdempotentElem`.

## Source correspondence

- `main.tex`, Section 1 (lines 67–125):
  - Line 70: `Chain`, `PartialTrans`, `FullTrans`, `IsOrderPreservingMap`, `IsOrderReversingMap`,
    `IsOrderIncreasingMap`, `IsOrderDecreasingMap`, `IsIsometryMap`, `IsContractionMap`, `CT`.
  - Equations (1)–(3) (, lines 73–78): `OCT`, `ORCT`, `ODCT`.
  - Line 82: `im`, `dom`, `ctIm`, `octIm`, `odctIm`, `ctRank`, `octRank`, `odctRank`, `partialId`,
    `fixedPoints`, `fullTrans_isIdempotentElem_iff_range_eq_fixedPoints`, `IsSemilatticeSemigroup`.
  - Equation (4) (, lines 85–90): `octKerBlocks`, `HasOCTBlockForm`,
    `oct_exists_hasOCTBlockForm`, `HasOCTBlockForm.gap_le`.
  - Lines 93–94: `IsTransversal`, `IsConvexChainSet`, `IsAdmissibleTransversal`,
    `IsConvexKernelPartition`.
  - Lemma 1 (, lines 97–109) and Equation (5) (, lines 112–118):
    `HasODCTBlockForm`, `odct_exists_hasODCTBlockForm`, `odctIm_val_eq_Icc`.
  - Remark 2 (, lines 120–125): `odctIm_eq_of_odctRank_eq`, `odct_eq_of_ker_eq`.
- `main.tex`, Section 2 (lines 127–141):
  - Theorem 3 (lines 130–133): `isJTrivial_odct`, `odct_greenJ_iff_eq`.
  - Corollary 4 (lines 136–137): `odct_greenL_iff_eq`, `odct_greenR_iff_eq`, `odct_greenD_iff_eq`,
    `odct_greenH_iff_eq`, `odct_green_relations_eq`.
  - Corollary 5 (lines 139–140): `odct_isRegularElem_iff_isIdempotentElem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_07427

/-! ### 1. Finite Chain `[n] = {1, ..., n}` (`Chain n`) -/

/-- The finite chain $[n] = \{1, 2, \ldots, n\}$, modeled as `Set.Icc (1 : ℕ) n`. -/
abbrev Chain (n : ℕ) : Type := Set.Icc (1 : ℕ) n

/-- Construct an element of `Chain n` from `k : ℕ` together with `1 ≤ k` and `k ≤ n`. -/
def mkChain {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : Chain n := ⟨k, ⟨hk1, hkn⟩⟩
lemma mkChain_def {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mkChain k hk1 hkn = ⟨k, ⟨hk1, hkn⟩⟩ := rfl
@[simp, grind =] theorem coe_mkChain {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((mkChain k hk1 hkn : Chain n) : ℕ) = k := rfl
/-- Every element of `Chain n` has underlying natural value at least `1`. -/
theorem one_le_val {n : ℕ} (x : Chain n) : 1 ≤ (x : ℕ) := x.2.1
/-- Every element of `Chain n` has underlying natural value at most `n`. -/
theorem val_le {n : ℕ} (x : Chain n) : (x : ℕ) ≤ n := x.2.2
/-- `Chain 0` is empty. -/
theorem isEmpty_chain_zero : IsEmpty (Chain 0) := ⟨fun x ↦ by have := x.2.1; have := x.2.2; omega⟩

/-- The minimum element `1` of `Chain n` when `1 ≤ n`. -/
def chainBot {n : ℕ} (hn : 1 ≤ n) : Chain n := mkChain 1 le_rfl hn
lemma chainBot_def {n : ℕ} (hn : 1 ≤ n) : chainBot hn = mkChain 1 le_rfl hn := rfl
@[simp, grind =] theorem coe_chainBot {n : ℕ} (hn : 1 ≤ n) :
    ((chainBot hn : Chain n) : ℕ) = 1 := rfl
/-- The maximum element `n` of `Chain n` when `1 ≤ n`. -/
def chainTop {n : ℕ} (hn : 1 ≤ n) : Chain n := mkChain n hn le_rfl
lemma chainTop_def {n : ℕ} (hn : 1 ≤ n) : chainTop hn = mkChain n hn le_rfl := rfl
@[simp, grind =] theorem coe_chainTop {n : ℕ} (hn : 1 ≤ n) :
    ((chainTop hn : Chain n) : ℕ) = n := rfl
/-- `chainBot hn` is the least element of `Chain n`. -/
@[simp] theorem chainBot_le {n : ℕ} (hn : 1 ≤ n) (x : Chain n) : chainBot hn ≤ x := x.2.1
/-- `chainTop hn` is the greatest element of `Chain n`. -/
@[simp] theorem le_chainTop {n : ℕ} (hn : 1 ≤ n) (x : Chain n) : x ≤ chainTop hn := x.2.2
/-- `Chain n` is nonempty if and only if `1 ≤ n`. -/
theorem nonempty_chain_iff {n : ℕ} : Nonempty (Chain n) ↔ 1 ≤ n :=
  ⟨fun ⟨x⟩ ↦ (one_le_val x).trans (val_le x), fun hn ↦ ⟨chainBot hn⟩⟩

/-- Canonical order isomorphism `Chain n ≃o Fin n` given by subtracting `1`. -/
def chainOrderIsoFin (n : ℕ) : Chain n ≃o Fin n where
  toFun x := ⟨(x : ℕ) - 1, by have := x.2.1; have := x.2.2; omega⟩
  invFun i := ⟨(i : ℕ) + 1, by omega, by omega⟩
  left_inv x := Subtype.ext (by have := x.2.1; dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)
  map_rel_iff' {x y} := by
    change (x : ℕ) - 1 ≤ (y : ℕ) - 1 ↔ (x : ℕ) ≤ (y : ℕ); have := x.2.1; have := y.2.1; omega
@[simp, grind =] theorem coe_chainOrderIsoFin_apply (n : ℕ) (x : Chain n) :
    ((chainOrderIsoFin n x : Fin n) : ℕ) = (x : ℕ) - 1 := rfl
@[simp, grind =] theorem coe_chainOrderIsoFin_symm_apply (n : ℕ) (i : Fin n) :
    (((chainOrderIsoFin n).symm i : Chain n) : ℕ) = (i : ℕ) + 1 := rfl
/-- `Chain n` has `Fintype.card` equal to `n`. -/
theorem card_chain (n : ℕ) : Fintype.card (Chain n) = n :=
  (Fintype.card_congr (chainOrderIsoFin n).toEquiv).trans (Fintype.card_fin n)
/-- `Chain n` has `Nat.card` equal to `n`. -/
theorem natCard_chain (n : ℕ) : Nat.card (Chain n) = n :=
  Nat.card_eq_fintype_card.trans (card_chain n)

/-- Interval clamp `x ↦ min (max x a) b` on `Chain n`, clamping onto `[a, b]` when `a ≤ b`. -/
def chainClamp {n : ℕ} (a b x : Chain n) : Chain n := min (max x a) b
lemma chainClamp_def {n : ℕ} (a b x : Chain n) : chainClamp a b x = min (max x a) b := rfl
@[simp, grind =] theorem coe_chainClamp {n : ℕ} (a b x : Chain n) :
    ((chainClamp a b x : Chain n) : ℕ) = min (max (x : ℕ) (a : ℕ)) (b : ℕ) := rfl
/-- When `a ≤ b` and `x ≤ a`, `chainClamp a b x = a`. -/
theorem chainClamp_of_le_left {n : ℕ} {a b x : Chain n} (hab : a ≤ b) (hx : x ≤ a) :
    chainClamp a b x = a := by rw [chainClamp_def, max_eq_right hx, min_eq_left hab]
/-- When `a ≤ x` and `x ≤ b`, `chainClamp a b x = x`. -/
theorem chainClamp_of_mem_Icc {n : ℕ} {a b x : Chain n} (hax : a ≤ x) (hxb : x ≤ b) :
    chainClamp a b x = x := by rw [chainClamp_def, max_eq_left hax, min_eq_left hxb]
/-- Whenever `b ≤ x`, `chainClamp a b x = b`. -/
theorem chainClamp_of_right_le {n : ℕ} {a b x : Chain n} (hx : b ≤ x) :
    chainClamp a b x = b := by rw [chainClamp_def, min_eq_right (hx.trans (le_max_left x a))]
/-- Lower bound `a ≤ chainClamp a b x` when `a ≤ b`. -/
theorem le_chainClamp {n : ℕ} {a b : Chain n} (hab : a ≤ b) (x : Chain n) :
    a ≤ chainClamp a b x := le_min (le_max_right x a) hab
/-- Upper bound `chainClamp a b x ≤ b`. -/
theorem chainClamp_le {n : ℕ} (a b x : Chain n) : chainClamp a b x ≤ b := min_le_right _ _
/-- `chainClamp a b` is monotone on `Chain n`. -/
theorem chainClamp_monotone {n : ℕ} (a b : Chain n) : Monotone (chainClamp a b) :=
  fun _ _ hxy ↦ min_le_min_right b (max_le_max_right a hxy)
@[simp, grind =] theorem chainClamp_idem {n : ℕ} (a b x : Chain n) :
    chainClamp a b (chainClamp a b x) = chainClamp a b x :=
  Subtype.ext (by simp only [coe_chainClamp]; omega)

/-! ### 2. Self-Map Properties on `Chain n → Chain n` -/

/-- A self-map `f : Chain n → Chain n` is *order-preserving* if `x ≤ y → f x ≤ f y`. -/
def IsOrderPreservingMap {n : ℕ} (f : Chain n → Chain n) : Prop := Monotone f
lemma isOrderPreservingMap_def {n : ℕ} (f : Chain n → Chain n) :
    IsOrderPreservingMap f = Monotone f := rfl
@[simp, grind =] theorem isOrderPreservingMap_iff {n : ℕ} {f : Chain n → Chain n} :
    IsOrderPreservingMap f ↔ Monotone f := Iff.rfl

/-- A self-map `f : Chain n → Chain n` is *order-reversing* if `x ≤ y → f y ≤ f x`. -/
def IsOrderReversingMap {n : ℕ} (f : Chain n → Chain n) : Prop := Antitone f
lemma isOrderReversingMap_def {n : ℕ} (f : Chain n → Chain n) :
    IsOrderReversingMap f = Antitone f := rfl
@[simp, grind =] theorem isOrderReversingMap_iff {n : ℕ} {f : Chain n → Chain n} :
    IsOrderReversingMap f ↔ Antitone f := Iff.rfl

/-- A self-map `f : Chain n → Chain n` is *order-increasing* if `x ≤ f x` for all `x`. -/
def IsOrderIncreasingMap {n : ℕ} (f : Chain n → Chain n) : Prop := ∀ x : Chain n, x ≤ f x
lemma isOrderIncreasingMap_def {n : ℕ} (f : Chain n → Chain n) :
    IsOrderIncreasingMap f = ∀ x : Chain n, x ≤ f x := rfl
@[simp, grind =] theorem isOrderIncreasingMap_iff {n : ℕ} {f : Chain n → Chain n} :
    IsOrderIncreasingMap f ↔ ∀ x : Chain n, x ≤ f x := Iff.rfl

/-- A self-map `f : Chain n → Chain n` is *order-decreasing* if `f x ≤ x` for all `x`. -/
def IsOrderDecreasingMap {n : ℕ} (f : Chain n → Chain n) : Prop := ∀ x : Chain n, f x ≤ x
lemma isOrderDecreasingMap_def {n : ℕ} (f : Chain n → Chain n) :
    IsOrderDecreasingMap f = ∀ x : Chain n, f x ≤ x := rfl
@[simp, grind =] theorem isOrderDecreasingMap_iff {n : ℕ} {f : Chain n → Chain n} :
    IsOrderDecreasingMap f ↔ ∀ x : Chain n, f x ≤ x := Iff.rfl

/-- A self-map `f : Chain n → Chain n` is an *isometry* (distance-preserving) if
`|(f x : ℤ) - (f y : ℤ)| = |(x : ℤ) - (y : ℤ)|` for all `x, y`. -/
def IsIsometryMap {n : ℕ} (f : Chain n → Chain n) : Prop :=
  ∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| = |(x : ℤ) - (y : ℤ)|
lemma isIsometryMap_def {n : ℕ} (f : Chain n → Chain n) :
    IsIsometryMap f = ∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| = |(x : ℤ) - (y : ℤ)| := rfl
@[simp, grind =] theorem isIsometryMap_iff {n : ℕ} {f : Chain n → Chain n} :
    IsIsometryMap f ↔ ∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| = |(x : ℤ) - (y : ℤ)| := Iff.rfl

/-- A self-map `f : Chain n → Chain n` is a *contraction* if
`|(f x : ℤ) - (f y : ℤ)| ≤ |(x : ℤ) - (y : ℤ)|` for all `x, y`. -/
def IsContractionMap {n : ℕ} (f : Chain n → Chain n) : Prop :=
  ∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| ≤ |(x : ℤ) - (y : ℤ)|
lemma isContractionMap_def {n : ℕ} (f : Chain n → Chain n) :
    IsContractionMap f = ∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| ≤ |(x : ℤ) - (y : ℤ)| := rfl
@[simp, grind =] theorem isContractionMap_iff {n : ℕ} {f : Chain n → Chain n} :
    IsContractionMap f ↔ ∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| ≤ |(x : ℤ) - (y : ℤ)| := Iff.rfl

/-- Every isometry on `Chain n` is a contraction. -/
theorem IsIsometryMap.isContractionMap {n : ℕ} {f : Chain n → Chain n} (hf : IsIsometryMap f) :
    IsContractionMap f := fun x y ↦ (hf x y).le
/-- The identity map on `Chain n` is a contraction. -/
theorem isContractionMap_id {n : ℕ} : IsContractionMap (id : Chain n → Chain n) := fun _ _ ↦ le_rfl
/-- Contraction maps on `Chain n` are closed under function composition. -/
theorem IsContractionMap.comp {n : ℕ} {f g : Chain n → Chain n}
    (hg : IsContractionMap g) (hf : IsContractionMap f) : IsContractionMap (g ∘ f) :=
  fun x y ↦ (hg (f x) (f y)).trans (hf x y)
/-- The identity map on `Chain n` is order-decreasing. -/
theorem isOrderDecreasingMap_id {n : ℕ} : IsOrderDecreasingMap (id : Chain n → Chain n) :=
  fun _ ↦ le_rfl
/-- Order-decreasing maps on `Chain n` are closed under function composition. -/
theorem IsOrderDecreasingMap.comp {n : ℕ} {f g : Chain n → Chain n}
    (hg : IsOrderDecreasingMap g) (hf : IsOrderDecreasingMap f) : IsOrderDecreasingMap (g ∘ f) :=
  fun x ↦ (hg (f x)).trans (hf x)
/-- Every constant self-map on `Chain n` is a contraction. -/
theorem isContractionMap_const {n : ℕ} (c : Chain n) :
    IsContractionMap (fun _ : Chain n ↦ c) := fun _ _ ↦ by
  simp only [sub_self, abs_zero, abs_nonneg]

private lemma int_abs_sub_le_iff_of_le {p q r s : ℕ} (hpq : p ≤ q) (hrs : r ≤ s) :
    |(r : ℤ) - (s : ℤ)| ≤ |(p : ℤ) - (q : ℤ)| ↔ s - r ≤ q - p := by
  rw [(abs_sub_comm (r : ℤ) (s : ℤ)).trans (abs_of_nonneg (by omega)),
    (abs_sub_comm (p : ℤ) (q : ℤ)).trans (abs_of_nonneg (by omega))]; omega

/-- `f : Chain n → Chain n` is an order-preserving contraction iff for all `x ≤ y`, `f x ≤ f y`
and `(f y : ℕ) - (f x : ℕ) ≤ (y : ℕ) - (x : ℕ)`. -/
theorem isContractionMap_and_monotone_iff_le_sub {n : ℕ} {f : Chain n → Chain n} :
    (IsContractionMap f ∧ Monotone f) ↔
      ∀ x y : Chain n, x ≤ y → f x ≤ f y ∧ (f y : ℕ) - (f x : ℕ) ≤ (y : ℕ) - (x : ℕ) := by
  refine ⟨fun ⟨hC, hM⟩ x y hxy ↦ ⟨hM hxy, (int_abs_sub_le_iff_of_le hxy (hM hxy)).mp (hC x y)⟩,
    fun h ↦ ⟨fun x y ↦ ?_, fun _ _ hx ↦ (h _ _ hx).1⟩⟩
  rcases le_total x y with hxy | hyx
  · exact (int_abs_sub_le_iff_of_le hxy (h x y hxy).1).mpr (h x y hxy).2
  · rw [abs_sub_comm ((f x : ℕ) : ℤ), abs_sub_comm ((x : ℕ) : ℤ)]
    exact (int_abs_sub_le_iff_of_le hyx (h y x hyx).1).mpr (h y x hyx).2

/-- `chainClamp a b` is a contraction on `Chain n`. -/
theorem isContractionMap_chainClamp {n : ℕ} (a b : Chain n) :
    IsContractionMap (chainClamp a b) :=
  (isContractionMap_and_monotone_iff_le_sub.mpr fun x y hxy ↦ ⟨chainClamp_monotone a b hxy, by
    have : (x : ℕ) ≤ (y : ℕ) := hxy; simp only [coe_chainClamp]; omega⟩).1

/-- Adjacent-step characterization: `f : Chain n → Chain n` satisfies `IsContractionMap f ∧
Monotone f` iff every step `(v : ℕ) = (u : ℕ) + 1` satisfies `(f u : ℕ) ≤ (f v : ℕ) ≤ (f u : ℕ) +
1`. -/
theorem isContractionMap_and_monotone_iff_step {n : ℕ} {f : Chain n → Chain n} :
    (IsContractionMap f ∧ Monotone f) ↔
      ∀ u v : Chain n, (v : ℕ) = (u : ℕ) + 1 →
        (f u : ℕ) ≤ (f v : ℕ) ∧ (f v : ℕ) ≤ (f u : ℕ) + 1 := by
  rw [isContractionMap_and_monotone_iff_le_sub]
  refine ⟨fun h u v huv ↦ ?_, fun hstep x y hxy ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h u v (by change (u : ℕ) ≤ (v : ℕ); omega)
    have : (f u : ℕ) ≤ (f v : ℕ) := h1; omega
  · suffices ∀ d : ℕ, ∀ u v : Chain n, (v : ℕ) - (u : ℕ) = d → u ≤ v →
        f u ≤ f v ∧ (f v : ℕ) - (f u : ℕ) ≤ d from this ((y : ℕ) - (x : ℕ)) x y rfl hxy
    intro d; induction d with
    | zero =>
      intro u v hd huv
      obtain rfl : u = v := Subtype.ext (by have : (u : ℕ) ≤ (v : ℕ) := huv; omega)
      exact ⟨le_rfl, by omega⟩
    | succ d ih =>
      intro u v hd huv
      have huv' : (u : ℕ) ≤ (v : ℕ) := huv
      let w : Chain n := mkChain ((u : ℕ) + d) (by have := u.2.1; omega) (by have := v.2.2; omega)
      obtain ⟨hfw1, _⟩ := ih u w (by change ((u : ℕ) + d) - (u : ℕ) = d; omega)
        (by change (u : ℕ) ≤ (u : ℕ) + d; omega)
      obtain ⟨_, _⟩ := hstep w v (by change (v : ℕ) = ((u : ℕ) + d) + 1; omega)
      have : (f u : ℕ) ≤ (f w : ℕ) := hfw1
      exact ⟨by change (f u : ℕ) ≤ (f v : ℕ); omega, by omega⟩

/-- Discrete intermediate-value lemma on subintervals of `Chain n` for monotone contractions. -/
theorem exists_apply_eq_of_isContractionMap_of_monotone {n : ℕ} {f : Chain n → Chain n}
    (hC : IsContractionMap f) (hM : Monotone f) {x y : Chain n} (hxy : x ≤ y) {k : ℕ}
    (hk : k ∈ Set.Icc (f x : ℕ) (f y : ℕ)) : ∃ z : Chain n, x ≤ z ∧ z ≤ y ∧ (f z : ℕ) = k := by
  have hstep := isContractionMap_and_monotone_iff_step.mp ⟨hC, hM⟩
  suffices ∀ d : ℕ, ∀ u v : Chain n, (v : ℕ) - (u : ℕ) = d → u ≤ v →
      k ∈ Set.Icc (f u : ℕ) (f v : ℕ) → ∃ z : Chain n, u ≤ z ∧ z ≤ v ∧ (f z : ℕ) = k from
    this ((y : ℕ) - (x : ℕ)) x y rfl hxy hk
  intro d; induction d with
  | zero =>
    intro u v hd huv hkuv
    obtain rfl : u = v := Subtype.ext (by have : (u : ℕ) ≤ (v : ℕ) := huv; omega)
    exact ⟨u, le_rfl, le_rfl, by have := hkuv.1; have := hkuv.2; omega⟩
  | succ d ih =>
    intro u v hd huv hkuv
    have huv' : (u : ℕ) ≤ (v : ℕ) := huv
    let w : Chain n := mkChain ((u : ℕ) + d) (by have := u.2.1; omega) (by have := v.2.2; omega)
    obtain ⟨_, _⟩ := hstep w v (by change (v : ℕ) = ((u : ℕ) + d) + 1; omega)
    by_cases hkv : k = (f v : ℕ)
    · exact ⟨v, huv, le_rfl, hkv.symm⟩
    · obtain ⟨z, huz, hzw, hfz⟩ := ih u w (by change ((u : ℕ) + d) - (u : ℕ) = d; omega)
        (by change (u : ℕ) ≤ (u : ℕ) + d; omega) ⟨hkuv.1, by have := hkuv.2; omega⟩
      exact ⟨z, huz, hzw.trans (by change (u : ℕ) + d ≤ (v : ℕ); omega), hfz⟩

/-- Discrete intermediate-value property: for `1 ≤ n` and any monotone contraction
`f : Chain n → Chain n`, `Subtype.val '' Set.range f = Set.Icc (f (chainBot hn)) (f (chainTop hn))`.
-/
theorem val_image_range_eq_Icc_of_isContractionMap_of_monotone {n : ℕ} {f : Chain n → Chain n}
    (hC : IsContractionMap f) (hM : Monotone f) (hn : 1 ≤ n) :
    Subtype.val '' Set.range f = Set.Icc (f (chainBot hn) : ℕ) (f (chainTop hn) : ℕ) := by
  ext k; refine ⟨?_, fun hk ↦ ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨hM (chainBot_le hn u), hM (le_chainTop hn u)⟩
  · obtain ⟨z, _, _, hfz⟩ :=
      exists_apply_eq_of_isContractionMap_of_monotone hC hM (chainBot_le hn (chainTop hn)) hk
    exact ⟨f z, ⟨z, rfl⟩, hfz⟩

/-! ### 3. Partial and Full Transformation Monoids (`\mathcal{P}_n`, `\mathcal{T}_n`) -/

/-- The monoid $\mathcal{P}_n$ of partial transformations on `Chain n` in diagram order, where
`(α * β)` applies `α` first and `β` second. -/
@[ext] structure PartialTrans (n : ℕ) : Type where
  /-- Underlying `Option`-valued map on `Chain n`. -/
  toFun : Chain n → Option (Chain n)
  deriving DecidableEq

/-- Diagram-order monoid structure on `PartialTrans n`: `1 := ⟨some⟩` and `(α * β)` binds `α` into
`β`. -/
instance instMonoidPartialTrans (n : ℕ) : Monoid (PartialTrans n) where
  one := ⟨some⟩
  mul α β := ⟨fun x ↦ (α.toFun x).bind β.toFun⟩
  one_mul _ := PartialTrans.ext (funext fun _ ↦ rfl)
  mul_one α := PartialTrans.ext (funext fun x ↦ by
    change (α.toFun x).bind some = α.toFun x; cases α.toFun x <;> rfl)
  mul_assoc α β γ := PartialTrans.ext (funext fun x ↦ Option.bind_assoc (α.toFun x) β.toFun γ.toFun)
@[simp, grind =] theorem PartialTrans.one_toFun {n : ℕ} (x : Chain n) :
    (1 : PartialTrans n).toFun x = some x := rfl
@[simp, grind =] theorem PartialTrans.mul_toFun {n : ℕ} (α β : PartialTrans n) (x : Chain n) :
    (α * β).toFun x = (α.toFun x).bind β.toFun := rfl

/-- `Fintype` instance on `PartialTrans n` via equivalence with `Chain n → Option (Chain n)`. -/
instance instFintypePartialTrans (n : ℕ) : Fintype (PartialTrans n) :=
  Fintype.ofEquiv (Chain n → Option (Chain n))
    ⟨PartialTrans.mk, PartialTrans.toFun, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Domain $\mathrm{dom}\,\alpha = \{x \in [n] \mid \alpha(x) \ne \mathrm{none}\}$ of `α`. -/
def dom {n : ℕ} (α : PartialTrans n) : Set (Chain n) := {x | α.toFun x ≠ none}
lemma dom_def {n : ℕ} (α : PartialTrans n) : dom α = {x | α.toFun x ≠ none} := rfl
@[simp, grind =] theorem mem_dom_iff {n : ℕ} {α : PartialTrans n} {x : Chain n} :
    x ∈ dom α ↔ α.toFun x ≠ none := Iff.rfl

/-- Image $\mathrm{im}\,\alpha = \{y \in [n] \mid \exists x,\, \alpha(x) = \mathrm{some}\,y\}$ of
`α`. -/
def im {n : ℕ} (α : PartialTrans n) : Set (Chain n) := {y | ∃ x, α.toFun x = some y}
lemma im_def {n : ℕ} (α : PartialTrans n) : im α = {y | ∃ x, α.toFun x = some y} := rfl
@[simp, grind =] theorem mem_im_iff {n : ℕ} {α : PartialTrans n} {y : Chain n} :
    y ∈ im α ↔ ∃ x, α.toFun x = some y := Iff.rfl
@[simp, grind =] theorem dom_one (n : ℕ) : dom (1 : PartialTrans n) = Set.univ := by ext x; simp
@[simp, grind =] theorem im_one (n : ℕ) : im (1 : PartialTrans n) = Set.univ :=
  Set.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨y, rfl⟩⟩

/-- Partial identity $\mathrm{id}_A \in \mathcal{P}_n$ restricted to a subset `A : Set (Chain n)`.
-/
noncomputable def partialId {n : ℕ} (A : Set (Chain n)) : PartialTrans n where
  toFun x := by classical exact if x ∈ A then some x else none
lemma partialId_def {n : ℕ} (A : Set (Chain n)) :
    (partialId A).toFun = fun x ↦ by classical exact if x ∈ A then some x else none := rfl
@[simp] theorem partialId_toFun_of_mem {n : ℕ} {A : Set (Chain n)} {x : Chain n} (hx : x ∈ A) :
    (partialId A).toFun x = some x := by classical simp [partialId_def, hx]
@[simp] theorem partialId_toFun_of_not_mem {n : ℕ} {A : Set (Chain n)} {x : Chain n}
    (hx : x ∉ A) : (partialId A).toFun x = none := by classical simp [partialId_def, hx]
@[simp, grind =] theorem partialId_univ (n : ℕ) : partialId (Set.univ : Set (Chain n)) = 1 :=
  PartialTrans.ext (funext fun _ ↦ by simp)
@[simp, grind =] theorem dom_partialId {n : ℕ} (A : Set (Chain n)) : dom (partialId A) = A := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]
@[simp, grind =] theorem im_partialId {n : ℕ} (A : Set (Chain n)) : im (partialId A) = A := by
  ext y; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨y, partialId_toFun_of_mem hy⟩⟩
  by_cases hxA : x ∈ A
  · rw [partialId_toFun_of_mem hxA, Option.some.injEq] at hx; exact hx ▸ hxA
  · rw [partialId_toFun_of_not_mem hxA] at hx; cases hx
/-- Every partial identity `partialId A` is idempotent in `PartialTrans n`. -/
theorem isIdempotentElem_partialId {n : ℕ} (A : Set (Chain n)) :
    IsIdempotentElem (partialId A) :=
  PartialTrans.ext (funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])

/-- In `PartialTrans n`, Green's left preorder `GreenLLE α β` holds iff `im α ⊆ im β`. -/
theorem partialTrans_greenLLE_iff_im_subset {n : ℕ} {α β : PartialTrans n} :
    Semigroup.GreenLLE α β ↔ im α ⊆ im β := by
  classical
  rw [Semigroup.greenLLE_monoid_iff]
  refine ⟨fun ⟨γ, hγ⟩ y ⟨x, hx⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [← hγ, PartialTrans.mul_toFun] at hx
    rcases hgx : γ.toFun x with _ | z <;> rw [hgx] at hx
    · cases hx
    · exact ⟨z, hx⟩
  · let sec : Chain n → Option (Chain n) := fun y ↦
      if hy : y ∈ im β then some (Classical.choose hy) else none
    refine ⟨⟨fun x ↦ (α.toFun x).bind sec⟩, PartialTrans.ext (funext fun x ↦ ?_)⟩
    change ((α.toFun x).bind sec).bind β.toFun = α.toFun x
    rcases hfx : α.toFun x with _ | y
    · rfl
    · have hyβ : y ∈ im β := hsub ⟨x, hfx⟩
      have hsec : sec y = some (Classical.choose hyβ) := by simp only [sec, hyβ, ↓reduceDIte]
      change (sec y).bind β.toFun = some y
      rw [hsec]
      exact Classical.choose_spec hyβ

/-- In `PartialTrans n`, Green's $\mathcal{L}$-relation holds iff `im α = im β`. -/
theorem partialTrans_greenL_iff_im_eq {n : ℕ} {α β : PartialTrans n} :
    Semigroup.GreenL α β ↔ im α = im β := by
  rw [Semigroup.greenL_iff, partialTrans_greenLLE_iff_im_subset,
    partialTrans_greenLLE_iff_im_subset, Set.Subset.antisymm_iff]

/-- The monoid $\mathcal{T}_n$ of full transformations on `Chain n` in diagram order, realized as
`Semigroup.EndRight (Chain n)`. -/
abbrev FullTrans (n : ℕ) : Type := Semigroup.EndRight (Chain n)
/-- Scoped `DecidableEq` instance on `FullTrans n`. -/
scoped instance instDecidableEqFullTrans (n : ℕ) : DecidableEq (FullTrans n) :=
  fun α β ↦ decidable_of_iff (∀ x : Chain n, (α.unop x : ℕ) = (β.unop x : ℕ))
    ⟨fun h ↦ Semigroup.EndRight.ext fun x ↦ Subtype.ext (h x),
      fun h x ↦ congrArg (fun γ : FullTrans n ↦ (γ.unop x : ℕ)) h⟩
/-- Scoped `Fintype` instance on `FullTrans n`. -/
scoped instance instFintypeFullTrans (n : ℕ) : Fintype (FullTrans n) :=
  Fintype.ofEquiv (Chain n → Chain n)
    ⟨Semigroup.EndRight.of (Chain n), fun α ↦ α.unop, fun _ ↦ rfl, fun _ ↦ MulOpposite.op_unop _⟩

/-- Pointwise evaluation `(x)α` of a full transformation `α : FullTrans n`. -/
def fullEval {n : ℕ} (α : FullTrans n) : Chain n → Chain n := α.unop
lemma fullEval_def {n : ℕ} (α : FullTrans n) : fullEval α = α.unop := rfl
@[simp, grind =] theorem fullEval_one {n : ℕ} (x : Chain n) : fullEval (1 : FullTrans n) x = x :=
  rfl
@[simp, grind =] theorem fullEval_mul {n : ℕ} (α β : FullTrans n) (x : Chain n) :
    fullEval (α * β) x = fullEval β (fullEval α x) := rfl
@[simp, grind =] theorem fullEval_of {n : ℕ} (f : Chain n → Chain n) (x : Chain n) :
    fullEval (Semigroup.EndRight.of (Chain n) f) x = f x := rfl
/-- Pointwise extensionality for `FullTrans n`. -/
theorem fullTrans_ext {n : ℕ} {α β : FullTrans n} (h : ∀ x : Chain n, fullEval α x = fullEval β x) :
    α = β := Semigroup.EndRight.ext h

/-- Canonical monoid embedding `FullTrans n →* PartialTrans n` sending `α` to `some ∘ fullEval α`.
-/
def fullToPartialTrans (n : ℕ) : FullTrans n →* PartialTrans n :=
  ⟨⟨fun α ↦ ⟨fun x ↦ some (fullEval α x)⟩, rfl⟩, fun _ _ ↦ rfl⟩
lemma fullToPartialTrans_def (n : ℕ) (α : FullTrans n) :
    fullToPartialTrans n α = ⟨fun x ↦ some (fullEval α x)⟩ := rfl
@[simp, grind =] theorem fullToPartialTrans_toFun (n : ℕ) (α : FullTrans n) (x : Chain n) :
    (fullToPartialTrans n α).toFun x = some (fullEval α x) := rfl
/-- `fullToPartialTrans n` is injective. -/
theorem fullToPartialTrans_injective (n : ℕ) : Function.Injective (fullToPartialTrans n) :=
  fun _ _ h ↦ fullTrans_ext fun x ↦ Option.some.inj (congrArg (fun γ ↦ γ.toFun x) h)
@[simp, grind =] theorem dom_fullToPartialTrans (n : ℕ) (α : FullTrans n) :
    dom (fullToPartialTrans n α) = Set.univ := by ext x; simp
@[simp, grind =] theorem im_fullToPartialTrans (n : ℕ) (α : FullTrans n) :
    im (fullToPartialTrans n α) = Set.range (fullEval α) := by ext y; simp [eq_comm]

/-- Fixed-point set $F(\alpha) = \{x \in [n] \mid x\alpha = x\}$ of `α : FullTrans n`. -/
def fixedPoints {n : ℕ} (α : FullTrans n) : Set (Chain n) := {x | fullEval α x = x}
lemma fixedPoints_def {n : ℕ} (α : FullTrans n) : fixedPoints α = {x | fullEval α x = x} := rfl
@[simp, grind =] theorem mem_fixedPoints_iff {n : ℕ} {α : FullTrans n} {x : Chain n} :
    x ∈ fixedPoints α ↔ fullEval α x = x := Iff.rfl

/-- A full transformation `α : FullTrans n` is idempotent iff `Set.range (fullEval α) =
fixedPoints α`. -/
theorem fullTrans_isIdempotentElem_iff_range_eq_fixedPoints {n : ℕ} {α : FullTrans n} :
    IsIdempotentElem α ↔ Set.range (fullEval α) = fixedPoints α :=
  ⟨fun h ↦ Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun γ ↦ fullEval γ x) h.eq,
      fun hy ↦ ⟨y, hy⟩⟩,
    fun h ↦ fullTrans_ext fun x ↦ (h ▸ ⟨x, rfl⟩ : fullEval α x ∈ fixedPoints α)⟩

/-- A semigroup `S` is a *semilattice* if it is a band (`Semigroup.IsBand S`) and its
multiplication is commutative. -/
def IsSemilatticeSemigroup (S : Type*) [Semigroup S] : Prop :=
  Semigroup.IsBand S ∧ ∀ a b : S, a * b = b * a
lemma isSemilatticeSemigroup_def (S : Type*) [Semigroup S] :
    IsSemilatticeSemigroup S = (Semigroup.IsBand S ∧ ∀ a b : S, a * b = b * a) := rfl
@[simp, grind =] theorem isSemilatticeSemigroup_iff {S : Type*} [Semigroup S] :
    IsSemilatticeSemigroup S ↔ Semigroup.IsBand S ∧ ∀ a b : S, a * b = b * a :=
  Iff.rfl

/-! ### 4. Contraction Submonoids (`\mathcal{CT}_n`, `\mathcal{OCT}_n`, `\mathcal{ORCT}_n`,
`\mathcal{ODCT}_n`) -/

/-- Submonoid $\mathcal{CT}_n \le \mathcal{T}_n$ of all full contraction mappings on `Chain n`. -/
def fullContractionSubmonoid (n : ℕ) : Submonoid (FullTrans n) :=
  ⟨⟨{α | IsContractionMap (fullEval α)}, fun {_ _} hα hβ ↦ hβ.comp hα⟩, isContractionMap_id⟩
lemma fullContractionSubmonoid_def (n : ℕ) :
    (fullContractionSubmonoid n : Set (FullTrans n)) = {α | IsContractionMap (fullEval α)} := rfl
@[simp, grind =] theorem mem_fullContractionSubmonoid_iff {n : ℕ} {α : FullTrans n} :
    α ∈ fullContractionSubmonoid n ↔ IsContractionMap (fullEval α) := Iff.rfl
/-- Carrier type $\mathcal{CT}_n$ of full contraction mappings on `Chain n`. -/
abbrev CT (n : ℕ) : Type := fullContractionSubmonoid n

/-- Submonoid $\mathcal{OCT}_n \le \mathcal{T}_n$ of order-preserving full contraction mappings. -/
def orderPreservingContractionSubmonoid (n : ℕ) : Submonoid (FullTrans n) :=
  ⟨⟨{α | IsContractionMap (fullEval α) ∧ Monotone (fullEval α)},
    fun {_ _} hα hβ ↦ ⟨hβ.1.comp hα.1, hβ.2.comp hα.2⟩⟩, ⟨isContractionMap_id, monotone_id⟩⟩
lemma orderPreservingContractionSubmonoid_def (n : ℕ) :
    (orderPreservingContractionSubmonoid n : Set (FullTrans n)) =
      {α | IsContractionMap (fullEval α) ∧ Monotone (fullEval α)} := rfl
@[simp, grind =] theorem mem_orderPreservingContractionSubmonoid_iff {n : ℕ} {α : FullTrans n} :
    α ∈ orderPreservingContractionSubmonoid n ↔
      IsContractionMap (fullEval α) ∧ Monotone (fullEval α) := Iff.rfl
/-- Carrier type $\mathcal{OCT}_n$ of order-preserving full contraction mappings on `Chain n`. -/
abbrev OCT (n : ℕ) : Type := orderPreservingContractionSubmonoid n

/-- Submonoid $\mathcal{ORCT}_n \le \mathcal{T}_n$ of monotone or antitone full contractions. -/
def orderMonotoneOrAntitoneContractionSubmonoid (n : ℕ) : Submonoid (FullTrans n) where
  carrier := {α | IsContractionMap (fullEval α) ∧ (Monotone (fullEval α) ∨ Antitone (fullEval α))}
  one_mem' := ⟨isContractionMap_id, Or.inl monotone_id⟩
  mul_mem' {_ _} hα hβ := ⟨hβ.1.comp hα.1, by
    rcases hα.2 with hαM | hαA <;> rcases hβ.2 with hβM | hβA
    exacts [Or.inl (hβM.comp hαM), Or.inr (hβA.comp_monotone hαM),
      Or.inr (hβM.comp_antitone hαA), Or.inl (hβA.comp hαA)]⟩
lemma orderMonotoneOrAntitoneContractionSubmonoid_def (n : ℕ) :
    (orderMonotoneOrAntitoneContractionSubmonoid n : Set (FullTrans n)) =
      {α | IsContractionMap (fullEval α) ∧ (Monotone (fullEval α) ∨ Antitone (fullEval α))} := rfl
@[simp, grind =] theorem mem_orderMonotoneOrAntitoneContractionSubmonoid_iff {n : ℕ}
    {α : FullTrans n} :
    α ∈ orderMonotoneOrAntitoneContractionSubmonoid n ↔
      IsContractionMap (fullEval α) ∧ (Monotone (fullEval α) ∨ Antitone (fullEval α)) := Iff.rfl
/-- Carrier type $\mathcal{ORCT}_n$ of monotone or antitone full contractions on `Chain n`. -/
abbrev ORCT (n : ℕ) : Type := orderMonotoneOrAntitoneContractionSubmonoid n

/-- Submonoid $\mathcal{ODCT}_n \le \mathcal{T}_n$ of order-decreasing monotone contractions. -/
def orderDecreasingContractionSubmonoid (n : ℕ) : Submonoid (FullTrans n) where
  carrier := {α |
    IsContractionMap (fullEval α) ∧ Monotone (fullEval α) ∧ IsOrderDecreasingMap (fullEval α)}
  one_mem' := ⟨isContractionMap_id, monotone_id, isOrderDecreasingMap_id⟩
  mul_mem' {_ _} hα hβ := ⟨hβ.1.comp hα.1, hβ.2.1.comp hα.2.1, hβ.2.2.comp hα.2.2⟩
lemma orderDecreasingContractionSubmonoid_def (n : ℕ) :
    (orderDecreasingContractionSubmonoid n : Set (FullTrans n)) =
      {α | IsContractionMap (fullEval α) ∧ Monotone (fullEval α) ∧
        IsOrderDecreasingMap (fullEval α)} := rfl
@[simp, grind =] theorem mem_orderDecreasingContractionSubmonoid_iff {n : ℕ} {α : FullTrans n} :
    α ∈ orderDecreasingContractionSubmonoid n ↔
      IsContractionMap (fullEval α) ∧ Monotone (fullEval α) ∧
        IsOrderDecreasingMap (fullEval α) := Iff.rfl
/-- Carrier type $\mathcal{ODCT}_n$ of order-decreasing monotone contractions on `Chain n`. -/
abbrev ODCT (n : ℕ) : Type := orderDecreasingContractionSubmonoid n

/-- Decidability of `IsContractionMap`. -/
def decIsContraction {n : ℕ} (f : Chain n → Chain n) : Decidable (IsContractionMap f) :=
  inferInstanceAs (Decidable (∀ x y : Chain n, |(f x : ℤ) - (f y : ℤ)| ≤ |(x : ℤ) - (y : ℤ)|))
/-- Decidability of `Monotone` on `Chain n`. -/
def decMonotone {n : ℕ} (f : Chain n → Chain n) : Decidable (Monotone f) :=
  decidable_of_iff (∀ x y : Chain n, x ≤ y → f x ≤ f y)
    ⟨fun h _ _ hxy ↦ h _ _ hxy, fun h _ _ hxy ↦ h hxy⟩
/-- Decidability of `Antitone` on `Chain n`. -/
def decAntitone {n : ℕ} (f : Chain n → Chain n) : Decidable (Antitone f) :=
  decidable_of_iff (∀ x y : Chain n, x ≤ y → f y ≤ f x)
    ⟨fun h _ _ hxy ↦ h _ _ hxy, fun h _ _ hxy ↦ h hxy⟩
/-- Decidability of `IsOrderDecreasingMap`. -/
def decIsOrderDecreasing {n : ℕ} (f : Chain n → Chain n) : Decidable (IsOrderDecreasingMap f) :=
  inferInstanceAs (Decidable (∀ x : Chain n, f x ≤ x))

/-- `Fintype` instance on `CT n`. -/
instance instFintypeCT (n : ℕ) : Fintype (CT n) :=
  @Subtype.fintype (FullTrans n) (· ∈ fullContractionSubmonoid n)
    (fun α ↦ decIsContraction (fullEval α)) (instFintypeFullTrans n)
/-- `Fintype` instance on `OCT n`. -/
instance instFintypeOCT (n : ℕ) : Fintype (OCT n) :=
  @Subtype.fintype (FullTrans n) (· ∈ orderPreservingContractionSubmonoid n)
    (fun α ↦ @instDecidableAnd _ _ (decIsContraction (fullEval α)) (decMonotone (fullEval α)))
    (instFintypeFullTrans n)
/-- `Fintype` instance on `ORCT n`. -/
instance instFintypeORCT (n : ℕ) : Fintype (ORCT n) :=
  @Subtype.fintype (FullTrans n) (· ∈ orderMonotoneOrAntitoneContractionSubmonoid n)
    (fun α ↦ @instDecidableAnd _ _ (decIsContraction (fullEval α))
      (@instDecidableOr _ _ (decMonotone (fullEval α)) (decAntitone (fullEval α))))
    (instFintypeFullTrans n)
/-- `Fintype` instance on `ODCT n`. -/
instance instFintypeODCT (n : ℕ) : Fintype (ODCT n) :=
  @Subtype.fintype (FullTrans n) (· ∈ orderDecreasingContractionSubmonoid n)
    (fun α ↦ @instDecidableAnd _ _ (decIsContraction (fullEval α))
      (@instDecidableAnd _ _ (decMonotone (fullEval α)) (decIsOrderDecreasing (fullEval α))))
    (instFintypeFullTrans n)

/-- Submonoid inclusion $\mathcal{ODCT}_n \le \mathcal{OCT}_n$. -/
theorem odctSubmonoid_le_octSubmonoid (n : ℕ) :
    orderDecreasingContractionSubmonoid n ≤ orderPreservingContractionSubmonoid n :=
  fun _ h ↦ ⟨h.1, h.2.1⟩
/-- Submonoid inclusion $\mathcal{OCT}_n \le \mathcal{ORCT}_n$. -/
theorem octSubmonoid_le_orctSubmonoid (n : ℕ) :
    orderPreservingContractionSubmonoid n ≤ orderMonotoneOrAntitoneContractionSubmonoid n :=
  fun _ h ↦ ⟨h.1, Or.inl h.2⟩
/-- Submonoid inclusion $\mathcal{ORCT}_n \le \mathcal{CT}_n$. -/
theorem orctSubmonoid_le_ctSubmonoid (n : ℕ) :
    orderMonotoneOrAntitoneContractionSubmonoid n ≤ fullContractionSubmonoid n := fun _ h ↦ h.1
/-- Submonoid inclusion $\mathcal{OCT}_n \le O([n])$ into `Semigroup.orderPreserving (Chain n)`. -/
theorem octSubmonoid_le_orderPreserving (n : ℕ) :
    orderPreservingContractionSubmonoid n ≤ Semigroup.orderPreserving (Chain n) := fun _ h ↦ h.2

/-- Pointwise evaluation of `α : CT n` on `Chain n`. -/
def ctEval {n : ℕ} (α : CT n) : Chain n → Chain n := fullEval α.1
lemma ctEval_def {n : ℕ} (α : CT n) : ctEval α = fullEval α.1 := rfl
/-- Pointwise evaluation of `α : OCT n` on `Chain n`. -/
def octEval {n : ℕ} (α : OCT n) : Chain n → Chain n := fullEval α.1
lemma octEval_def {n : ℕ} (α : OCT n) : octEval α = fullEval α.1 := rfl
/-- Pointwise evaluation of `α : ORCT n` on `Chain n`. -/
def orctEval {n : ℕ} (α : ORCT n) : Chain n → Chain n := fullEval α.1
lemma orctEval_def {n : ℕ} (α : ORCT n) : orctEval α = fullEval α.1 := rfl
/-- Pointwise evaluation of `α : ODCT n` on `Chain n`. -/
def odctEval {n : ℕ} (α : ODCT n) : Chain n → Chain n := fullEval α.1
lemma odctEval_def {n : ℕ} (α : ODCT n) : odctEval α = fullEval α.1 := rfl

@[simp, grind =] theorem ctEval_one {n : ℕ} (x : Chain n) : ctEval (1 : CT n) x = x := rfl
@[simp, grind =] theorem octEval_one {n : ℕ} (x : Chain n) : octEval (1 : OCT n) x = x := rfl
@[simp, grind =] theorem orctEval_one {n : ℕ} (x : Chain n) : orctEval (1 : ORCT n) x = x := rfl
@[simp, grind =] theorem odctEval_one {n : ℕ} (x : Chain n) : odctEval (1 : ODCT n) x = x := rfl
@[simp, grind =] theorem ctEval_mul {n : ℕ} (α β : CT n) (x : Chain n) :
    ctEval (α * β) x = ctEval β (ctEval α x) := rfl
@[simp, grind =] theorem octEval_mul {n : ℕ} (α β : OCT n) (x : Chain n) :
    octEval (α * β) x = octEval β (octEval α x) := rfl
@[simp, grind =] theorem orctEval_mul {n : ℕ} (α β : ORCT n) (x : Chain n) :
    orctEval (α * β) x = orctEval β (orctEval α x) := rfl
@[simp, grind =] theorem odctEval_mul {n : ℕ} (α β : ODCT n) (x : Chain n) :
    odctEval (α * β) x = odctEval β (odctEval α x) := rfl

/-- Extensionality for `CT n` via `ctEval`. -/
@[ext] theorem ct_ext {n : ℕ} {α β : CT n} (h : ∀ x : Chain n, ctEval α x = ctEval β x) : α = β :=
  Subtype.ext (fullTrans_ext h)
/-- Extensionality for `OCT n` via `octEval`. -/
@[ext] theorem oct_ext {n : ℕ} {α β : OCT n} (h : ∀ x : Chain n, octEval α x = octEval β x) :
    α = β := Subtype.ext (fullTrans_ext h)
/-- Extensionality for `ORCT n` via `orctEval`. -/
@[ext] theorem orct_ext {n : ℕ} {α β : ORCT n} (h : ∀ x : Chain n, orctEval α x = orctEval β x) :
    α = β := Subtype.ext (fullTrans_ext h)
/-- Extensionality for `ODCT n` via `odctEval`. -/
@[ext] theorem odct_ext {n : ℕ} {α β : ODCT n} (h : ∀ x : Chain n, odctEval α x = odctEval β x) :
    α = β := Subtype.ext (fullTrans_ext h)

/-- Construct an element of `CT n` from a contraction `f : Chain n → Chain n`. -/
def mkCT {n : ℕ} (f : Chain n → Chain n) (hf : IsContractionMap f) : CT n :=
  ⟨Semigroup.EndRight.of (Chain n) f, hf⟩
/-- Construct an element of `OCT n` from a monotone contraction `f : Chain n → Chain n`. -/
def mkOCT {n : ℕ} (f : Chain n → Chain n) (hC : IsContractionMap f) (hM : Monotone f) : OCT n :=
  ⟨Semigroup.EndRight.of (Chain n) f, ⟨hC, hM⟩⟩
/-- Construct an element of `ORCT n` from a monotone-or-antitone contraction `f`. -/
def mkORCT {n : ℕ} (f : Chain n → Chain n) (hC : IsContractionMap f)
    (hMA : Monotone f ∨ Antitone f) : ORCT n := ⟨Semigroup.EndRight.of (Chain n) f, ⟨hC, hMA⟩⟩
/-- Construct an element of `ODCT n` from an order-decreasing monotone contraction `f`. -/
def mkODCT {n : ℕ} (f : Chain n → Chain n) (hC : IsContractionMap f) (hM : Monotone f)
    (hD : IsOrderDecreasingMap f) : ODCT n := ⟨Semigroup.EndRight.of (Chain n) f, ⟨hC, hM, hD⟩⟩

@[simp, grind =] theorem ctEval_mkCT {n : ℕ} (f : Chain n → Chain n) (hf : IsContractionMap f)
    (x : Chain n) : ctEval (mkCT f hf) x = f x := rfl
@[simp, grind =] theorem octEval_mkOCT {n : ℕ} (f : Chain n → Chain n) (hC : IsContractionMap f)
    (hM : Monotone f) (x : Chain n) : octEval (mkOCT f hC hM) x = f x := rfl
@[simp, grind =] theorem orctEval_mkORCT {n : ℕ} (f : Chain n → Chain n) (hC : IsContractionMap f)
    (hMA : Monotone f ∨ Antitone f) (x : Chain n) : orctEval (mkORCT f hC hMA) x = f x := rfl
@[simp, grind =] theorem odctEval_mkODCT {n : ℕ} (f : Chain n → Chain n) (hC : IsContractionMap f)
    (hM : Monotone f) (hD : IsOrderDecreasingMap f) (x : Chain n) :
    odctEval (mkODCT f hC hM hD) x = f x := rfl

/-- Every `α : CT n` acts as a contraction on `Chain n`. -/
theorem ctEval_isContraction {n : ℕ} (α : CT n) : IsContractionMap (ctEval α) := α.2
/-- Every `α : OCT n` acts as a contraction on `Chain n`. -/
theorem octEval_isContraction {n : ℕ} (α : OCT n) : IsContractionMap (octEval α) := α.2.1
/-- Every `α : OCT n` acts monotonically on `Chain n`. -/
theorem octEval_monotone {n : ℕ} (α : OCT n) : Monotone (octEval α) := α.2.2
/-- Every `α : ORCT n` acts as a contraction on `Chain n`. -/
theorem orctEval_isContraction {n : ℕ} (α : ORCT n) : IsContractionMap (orctEval α) := α.2.1
/-- Every `α : ORCT n` is either monotone or antitone on `Chain n`. -/
theorem orctEval_monotone_or_antitone {n : ℕ} (α : ORCT n) :
    Monotone (orctEval α) ∨ Antitone (orctEval α) := α.2.2
/-- Every `α : ODCT n` acts as a contraction on `Chain n`. -/
theorem odctEval_isContraction {n : ℕ} (α : ODCT n) : IsContractionMap (odctEval α) := α.2.1
/-- Every `α : ODCT n` acts monotonically on `Chain n`. -/
theorem odctEval_monotone {n : ℕ} (α : ODCT n) : Monotone (odctEval α) := α.2.2.1
/-- Every `α : ODCT n` is order-decreasing on `Chain n`. -/
theorem odctEval_isOrderDecreasing {n : ℕ} (α : ODCT n) : IsOrderDecreasingMap (odctEval α) :=
  α.2.2.2
/-- Pointwise inequality `odctEval α x ≤ x` for `α : ODCT n`. -/
theorem odctEval_le {n : ℕ} (α : ODCT n) (x : Chain n) : odctEval α x ≤ x := α.2.2.2 x
@[simp, grind =] theorem odctEval_chainBot {n : ℕ} (hn : 1 ≤ n) (α : ODCT n) :
    odctEval α (chainBot hn) = chainBot hn :=
  le_antisymm (odctEval_le α (chainBot hn)) (chainBot_le hn _)

/-- Canonical injective monoid homomorphism `ODCT n →* OCT n`. -/
def odctToOCT {n : ℕ} : ODCT n →* OCT n := Submonoid.inclusion (odctSubmonoid_le_octSubmonoid n)
/-- Canonical injective monoid homomorphism `OCT n →* ORCT n`. -/
def octToORCT {n : ℕ} : OCT n →* ORCT n := Submonoid.inclusion (octSubmonoid_le_orctSubmonoid n)
/-- Canonical injective monoid homomorphism `ORCT n →* CT n`. -/
def orctToCT {n : ℕ} : ORCT n →* CT n := Submonoid.inclusion (orctSubmonoid_le_ctSubmonoid n)
/-- Canonical injective monoid homomorphism `OCT n →* PartialTrans n`. -/
def octToPartialTrans {n : ℕ} : OCT n →* PartialTrans n :=
  (fullToPartialTrans n).comp (orderPreservingContractionSubmonoid n).subtype
/-- Canonical injective monoid homomorphism `ODCT n →* PartialTrans n`. -/
def odctToPartialTrans {n : ℕ} : ODCT n →* PartialTrans n :=
  (fullToPartialTrans n).comp (orderDecreasingContractionSubmonoid n).subtype

/-- `odctToOCT` is injective. -/
theorem odctToOCT_injective {n : ℕ} : Function.Injective (odctToOCT (n := n)) :=
  Submonoid.inclusion_injective (odctSubmonoid_le_octSubmonoid n)
/-- `octToORCT` is injective. -/
theorem octToORCT_injective {n : ℕ} : Function.Injective (octToORCT (n := n)) :=
  Submonoid.inclusion_injective (octSubmonoid_le_orctSubmonoid n)
/-- `orctToCT` is injective. -/
theorem orctToCT_injective {n : ℕ} : Function.Injective (orctToCT (n := n)) :=
  Submonoid.inclusion_injective (orctSubmonoid_le_ctSubmonoid n)
/-- `octToPartialTrans` is injective. -/
theorem octToPartialTrans_injective {n : ℕ} : Function.Injective (octToPartialTrans (n := n)) :=
  (fullToPartialTrans_injective n).comp Subtype.val_injective
/-- `odctToPartialTrans` is injective. -/
theorem odctToPartialTrans_injective {n : ℕ} : Function.Injective (odctToPartialTrans (n := n)) :=
  (fullToPartialTrans_injective n).comp Subtype.val_injective

@[simp, grind =] theorem octEval_odctToOCT {n : ℕ} (α : ODCT n) (x : Chain n) :
    octEval (odctToOCT α) x = odctEval α x := rfl
@[simp, grind =] theorem orctEval_octToORCT {n : ℕ} (α : OCT n) (x : Chain n) :
    orctEval (octToORCT α) x = octEval α x := rfl
@[simp, grind =] theorem ctEval_orctToCT {n : ℕ} (α : ORCT n) (x : Chain n) :
    ctEval (orctToCT α) x = orctEval α x := rfl
@[simp, grind =] theorem octToPartialTrans_toFun {n : ℕ} (α : OCT n) (x : Chain n) :
    (octToPartialTrans α).toFun x = some (octEval α x) := rfl
@[simp, grind =] theorem odctToPartialTrans_toFun {n : ℕ} (α : ODCT n) (x : Chain n) :
    (odctToPartialTrans α).toFun x = some (odctEval α x) := rfl

/-- Constant element of `OCT n` sending every `x : Chain n` to `c`. -/
def octConst {n : ℕ} (c : Chain n) : OCT n :=
  mkOCT (fun _ ↦ c) (isContractionMap_const c) monotone_const
@[simp, grind =] theorem octEval_octConst {n : ℕ} (c x : Chain n) : octEval (octConst c) x = c :=
  rfl
/-- Interval-clamping element of `OCT n` given by `chainClamp a b`. -/
def octClamp {n : ℕ} (a b : Chain n) : OCT n :=
  mkOCT (chainClamp a b) (isContractionMap_chainClamp a b) (chainClamp_monotone a b)
@[simp, grind =] theorem octEval_octClamp {n : ℕ} (a b x : Chain n) :
    octEval (octClamp a b) x = chainClamp a b x := rfl
/-- `octClamp a b` is idempotent in `OCT n`. -/
theorem isIdempotentElem_octClamp {n : ℕ} (a b : Chain n) : IsIdempotentElem (octClamp a b) :=
  oct_ext fun x ↦ chainClamp_idem a b x
/-- Constant-bottom element $\binom{[n]}{1} \in \mathcal{ODCT}_n$ when `1 ≤ n`. -/
def odctBot {n : ℕ} (hn : 1 ≤ n) : ODCT n :=
  mkODCT (fun _ ↦ chainBot hn) (isContractionMap_const (chainBot hn)) monotone_const
    (chainBot_le hn)
@[simp, grind =] theorem odctEval_odctBot {n : ℕ} (hn : 1 ≤ n) (x : Chain n) :
    odctEval (odctBot hn) x = chainBot hn := rfl
/-- Upper-truncation idempotent `x ↦ min x b` in `ODCT n`. -/
def odctCap {n : ℕ} (b : Chain n) : ODCT n :=
  mkODCT (fun x ↦ min x b)
    (isContractionMap_and_monotone_iff_le_sub.mpr fun x y hxy ↦
      ⟨min_le_min_right b hxy, by
        have : (x : ℕ) ≤ (y : ℕ) := hxy
        change min (y : ℕ) (b : ℕ) - min (x : ℕ) (b : ℕ) ≤ (y : ℕ) - (x : ℕ); omega⟩).1
    (fun _ _ hxy ↦ min_le_min_right b hxy) (fun x ↦ min_le_left x b)
@[simp, grind =] theorem odctEval_odctCap {n : ℕ} (b x : Chain n) :
    odctEval (odctCap b) x = min x b := rfl
/-- `odctCap b` is idempotent in `ODCT n`. -/
theorem isIdempotentElem_odctCap {n : ℕ} (b : Chain n) : IsIdempotentElem (odctCap b) :=
  odct_ext fun x ↦ by change min (min x b) b = min x b; rw [min_assoc, min_self]

/-- For `1 ≤ n`, a monotone contraction `f : Chain n → Chain n` is order-decreasing if and only if
it fixes the bottom element `chainBot hn`. -/
theorem isOrderDecreasingMap_of_oct_of_eval_bot {n : ℕ} (hn : 1 ≤ n) {f : Chain n → Chain n}
    (hC : IsContractionMap f) (hM : Monotone f) :
    IsOrderDecreasingMap f ↔ f (chainBot hn) = chainBot hn := by
  refine ⟨fun hD ↦ le_antisymm (hD (chainBot hn)) (chainBot_le hn _), fun hbot x ↦ ?_⟩
  have hsub := (isContractionMap_and_monotone_iff_le_sub.mp ⟨hC, hM⟩
    (chainBot hn) x (chainBot_le hn x)).2
  have hb : (f (chainBot hn) : ℕ) = 1 := by rw [hbot]; rfl
  have := one_le_val (f x); have := one_le_val x
  change (f x : ℕ) ≤ (x : ℕ); rw [hb, coe_chainBot] at hsub; omega

/-- Image set $\mathrm{Im}\,\alpha \subseteq [n]$ of `α : CT n`. -/
def ctIm {n : ℕ} (α : CT n) : Set (Chain n) := Set.range (ctEval α)
lemma ctIm_def {n : ℕ} (α : CT n) : ctIm α = Set.range (ctEval α) := rfl
@[simp, grind =] theorem mem_ctIm_iff {n : ℕ} {α : CT n} {y : Chain n} :
    y ∈ ctIm α ↔ ∃ x : Chain n, ctEval α x = y := Iff.rfl
/-- Image set $\mathrm{Im}\,\alpha \subseteq [n]$ of `α : OCT n`. -/
def octIm {n : ℕ} (α : OCT n) : Set (Chain n) := Set.range (octEval α)
lemma octIm_def {n : ℕ} (α : OCT n) : octIm α = Set.range (octEval α) := rfl
@[simp, grind =] theorem mem_octIm_iff {n : ℕ} {α : OCT n} {y : Chain n} :
    y ∈ octIm α ↔ ∃ x : Chain n, octEval α x = y := Iff.rfl
/-- Image set $\mathrm{Im}\,\alpha \subseteq [n]$ of `α : ODCT n`. -/
def odctIm {n : ℕ} (α : ODCT n) : Set (Chain n) := Set.range (odctEval α)
lemma odctIm_def {n : ℕ} (α : ODCT n) : odctIm α = Set.range (odctEval α) := rfl
@[simp, grind =] theorem mem_odctIm_iff {n : ℕ} {α : ODCT n} {y : Chain n} :
    y ∈ odctIm α ↔ ∃ x : Chain n, odctEval α x = y := Iff.rfl
@[simp, grind =] theorem im_octToPartialTrans {n : ℕ} (α : OCT n) :
    im (octToPartialTrans α) = octIm α := by ext y; simp [eq_comm]
@[simp, grind =] theorem im_odctToPartialTrans {n : ℕ} (α : ODCT n) :
    im (odctToPartialTrans α) = odctIm α := by ext y; simp [eq_comm]

/-- Image finset of `α : CT n`. -/
def ctImFinset {n : ℕ} (α : CT n) : Finset (Chain n) := Finset.univ.image (ctEval α)
lemma ctImFinset_def {n : ℕ} (α : CT n) : ctImFinset α = Finset.univ.image (ctEval α) := rfl
/-- Image finset of `α : OCT n`. -/
def octImFinset {n : ℕ} (α : OCT n) : Finset (Chain n) := Finset.univ.image (octEval α)
lemma octImFinset_def {n : ℕ} (α : OCT n) : octImFinset α = Finset.univ.image (octEval α) := rfl
/-- Image finset of `α : ODCT n`. -/
def odctImFinset {n : ℕ} (α : ODCT n) : Finset (Chain n) := Finset.univ.image (odctEval α)
lemma odctImFinset_def {n : ℕ} (α : ODCT n) :
    odctImFinset α = Finset.univ.image (odctEval α) := rfl

@[simp, grind =] theorem mem_ctImFinset_iff {n : ℕ} {α : CT n} {y : Chain n} :
    y ∈ ctImFinset α ↔ y ∈ ctIm α := by simp [ctImFinset_def]
@[simp, grind =] theorem mem_octImFinset_iff {n : ℕ} {α : OCT n} {y : Chain n} :
    y ∈ octImFinset α ↔ y ∈ octIm α := by simp [octImFinset_def]
@[simp, grind =] theorem mem_odctImFinset_iff {n : ℕ} {α : ODCT n} {y : Chain n} :
    y ∈ odctImFinset α ↔ y ∈ odctIm α := by simp [odctImFinset_def]
@[simp, grind =] theorem coe_ctImFinset {n : ℕ} (α : CT n) :
    (ctImFinset α : Set (Chain n)) = ctIm α := by ext y; simp
@[simp, grind =] theorem coe_octImFinset {n : ℕ} (α : OCT n) :
    (octImFinset α : Set (Chain n)) = octIm α := by ext y; simp
@[simp, grind =] theorem coe_odctImFinset {n : ℕ} (α : ODCT n) :
    (odctImFinset α : Set (Chain n)) = odctIm α := by ext y; simp

/-- Rank $|\mathrm{Im}\,\alpha|$ of `α : CT n`. -/
def ctRank {n : ℕ} (α : CT n) : ℕ := (ctImFinset α).card
lemma ctRank_def {n : ℕ} (α : CT n) : ctRank α = (ctImFinset α).card := rfl
/-- Rank $|\mathrm{Im}\,\alpha|$ of `α : OCT n`. -/
def octRank {n : ℕ} (α : OCT n) : ℕ := (octImFinset α).card
lemma octRank_def {n : ℕ} (α : OCT n) : octRank α = (octImFinset α).card := rfl
/-- Rank $|\mathrm{Im}\,\alpha|$ of `α : ODCT n`. -/
def odctRank {n : ℕ} (α : ODCT n) : ℕ := (odctImFinset α).card
lemma odctRank_def {n : ℕ} (α : ODCT n) : odctRank α = (odctImFinset α).card := rfl

/-- `ctRank α` equals `Nat.card (ctIm α)`. -/
theorem ctRank_eq_natCard {n : ℕ} (α : CT n) : ctRank α = Nat.card (ctIm α) := by
  rw [← coe_ctImFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, ctRank_def]
/-- `octRank α` equals `Nat.card (octIm α)`. -/
theorem octRank_eq_natCard {n : ℕ} (α : OCT n) : octRank α = Nat.card (octIm α) := by
  rw [← coe_octImFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, octRank_def]
/-- `odctRank α` equals `Nat.card (odctIm α)`. -/
theorem odctRank_eq_natCard {n : ℕ} (α : ODCT n) : odctRank α = Nat.card (odctIm α) := by
  rw [← coe_odctImFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, odctRank_def]
@[simp, grind =] theorem octIm_odctToOCT {n : ℕ} (α : ODCT n) : octIm (odctToOCT α) = odctIm α :=
  rfl
@[simp, grind =] theorem octImFinset_odctToOCT {n : ℕ} (α : ODCT n) :
    octImFinset (odctToOCT α) = odctImFinset α := rfl
@[simp, grind =] theorem octRank_odctToOCT {n : ℕ} (α : ODCT n) :
    octRank (odctToOCT α) = odctRank α := rfl

/-- Fiber finset $\{u \in [n] \mid (u\alpha : \mathbb{N}) = m\}$ of `α : OCT n` over `m : ℕ`. -/
def octPreimageNat {n : ℕ} (α : OCT n) (m : ℕ) : Finset (Chain n) :=
  Finset.univ.filter fun u ↦ (octEval α u : ℕ) = m
lemma octPreimageNat_def {n : ℕ} (α : OCT n) (m : ℕ) :
    octPreimageNat α m = Finset.univ.filter fun u ↦ (octEval α u : ℕ) = m := rfl
@[simp, grind =] theorem mem_octPreimageNat_iff {n : ℕ} {α : OCT n} {m : ℕ} {u : Chain n} :
    u ∈ octPreimageNat α m ↔ (octEval α u : ℕ) = m := by simp [octPreimageNat_def]
/-- Fiber finset $\{u \in [n] \mid (u\alpha : \mathbb{N}) = m\}$ of `α : ODCT n` over `m : ℕ`. -/
def odctPreimageNat {n : ℕ} (α : ODCT n) (m : ℕ) : Finset (Chain n) :=
  Finset.univ.filter fun u ↦ (odctEval α u : ℕ) = m
lemma odctPreimageNat_def {n : ℕ} (α : ODCT n) (m : ℕ) :
    odctPreimageNat α m = Finset.univ.filter fun u ↦ (odctEval α u : ℕ) = m := rfl
@[simp, grind =] theorem mem_odctPreimageNat_iff {n : ℕ} {α : ODCT n} {m : ℕ} {u : Chain n} :
    u ∈ odctPreimageNat α m ↔ (odctEval α u : ℕ) = m := by simp [odctPreimageNat_def]
@[simp, grind =] theorem octPreimageNat_odctToOCT {n : ℕ} (α : ODCT n) (m : ℕ) :
    octPreimageNat (odctToOCT α) m = odctPreimageNat α m := rfl

/-- When `1 ≤ n`, every `α : OCT n` has positive rank `1 ≤ octRank α`. -/
theorem one_le_octRank {n : ℕ} (hn : 1 ≤ n) (α : OCT n) : 1 ≤ octRank α :=
  Finset.one_le_card.mpr ⟨octEval α (chainBot hn), mem_octImFinset_iff.mpr ⟨chainBot hn, rfl⟩⟩
/-- Every `α : OCT n` satisfies `octRank α ≤ n`. -/
theorem octRank_le {n : ℕ} (α : OCT n) : octRank α ≤ n :=
  (Finset.card_le_univ (octImFinset α)).trans_eq (card_chain n)
/-- When `1 ≤ n`, every `α : ODCT n` has positive rank `1 ≤ odctRank α`. -/
theorem one_le_odctRank {n : ℕ} (hn : 1 ≤ n) (α : ODCT n) : 1 ≤ odctRank α :=
  one_le_octRank hn (odctToOCT α)
/-- Every `α : ODCT n` satisfies `odctRank α ≤ n`. -/
theorem odctRank_le {n : ℕ} (α : ODCT n) : odctRank α ≤ n := octRank_le (odctToOCT α)

/-- In diagram order, `octIm (α * β) ⊆ octIm β`. -/
theorem octIm_mul_subset_right {n : ℕ} (α β : OCT n) : octIm (α * β) ⊆ octIm β :=
  fun _ ⟨x, hx⟩ ↦ ⟨octEval α x, hx⟩
/-- In diagram order, `odctIm (α * β) ⊆ odctIm β`. -/
theorem odctIm_mul_subset_right {n : ℕ} (α β : ODCT n) : odctIm (α * β) ⊆ odctIm β :=
  octIm_mul_subset_right (odctToOCT α) (odctToOCT β)
/-- Right composition cannot increase `octRank`: `octRank (α * β) ≤ octRank α`. -/
theorem octRank_mul_le_left {n : ℕ} (α β : OCT n) : octRank (α * β) ≤ octRank α := by
  have heq : octImFinset (α * β) = (octImFinset α).image (octEval β) := by
    rw [octImFinset_def, octImFinset_def, Finset.image_image]; rfl
  rw [octRank_def, heq, octRank_def]; exact Finset.card_image_le
/-- Left composition cannot increase `octRank`: `octRank (α * β) ≤ octRank β`. -/
theorem octRank_mul_le_right {n : ℕ} (α β : OCT n) : octRank (α * β) ≤ octRank β :=
  Finset.card_le_card fun _ hy ↦
    mem_octImFinset_iff.mpr (octIm_mul_subset_right α β (mem_octImFinset_iff.mp hy))
/-- Right composition cannot increase `odctRank`: `odctRank (α * β) ≤ odctRank α`. -/
theorem odctRank_mul_le_left {n : ℕ} (α β : ODCT n) : odctRank (α * β) ≤ odctRank α :=
  octRank_mul_le_left (odctToOCT α) (odctToOCT β)
/-- Left composition cannot increase `odctRank`: `odctRank (α * β) ≤ odctRank β`. -/
theorem odctRank_mul_le_right {n : ℕ} (α β : ODCT n) : odctRank (α * β) ≤ odctRank β :=
  octRank_mul_le_right (odctToOCT α) (odctToOCT β)

@[simp, grind =] theorem octRank_one (n : ℕ) : octRank (1 : OCT n) = n := by
  have huniv : octImFinset (1 : OCT n) = Finset.univ := by ext y; simp
  rw [octRank_def, huniv, Finset.card_univ, card_chain]
@[simp, grind =] theorem odctRank_one (n : ℕ) : odctRank (1 : ODCT n) = n := octRank_one n

/-- An element `α : OCT n` has full rank `n` if and only if `α = 1`. -/
theorem oct_eq_one_iff_octRank_eq {n : ℕ} {α : OCT n} : α = 1 ↔ octRank α = n := by
  refine ⟨fun h ↦ h ▸ octRank_one n, fun hcard ↦ ?_⟩
  have huniv : octImFinset α = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ, card_chain, ← octRank_def, hcard])
  have hsurj : Function.Surjective (octEval α) := fun y ↦
    mem_octImFinset_iff.mp (huniv.symm ▸ Finset.mem_univ y)
  have hbij : Function.Bijective (octEval α) := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : Chain n ≃o Chain n := { Equiv.ofBijective (octEval α) hbij with
    map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ le_of_not_gt fun hyx ↦ not_lt_of_ge h
      (lt_of_le_of_ne (octEval_monotone α hyx.le) fun heq ↦ hyx.ne (hbij.1 heq)),
      fun h ↦ octEval_monotone α h⟩ }
  exact oct_ext fun x ↦ congrArg (fun φ : Chain n ≃o Chain n ↦ φ x)
    (OrderIso.subsingleton_of_wellFoundedLT.elim e (OrderIso.refl _))

/-- An element `α : ODCT n` has full rank `n` if and only if `α = 1`. -/
theorem odct_eq_one_iff_odctRank_eq {n : ℕ} {α : ODCT n} : α = 1 ↔ odctRank α = n := by
  rw [← odctToOCT_injective.eq_iff, map_one, oct_eq_one_iff_octRank_eq, octRank_odctToOCT]

/-! ### 5. Kernel Partitions, Transversals, and Two-Row Block Forms -/

/-- The kernel partition $\mathbf{Ker}\,\alpha$ of `Chain n` into equivalence classes of
`Setoid.ker (octEval α)`. -/
def octKerBlocks {n : ℕ} (α : OCT n) : Set (Set (Chain n)) := (Setoid.ker (octEval α)).classes
lemma octKerBlocks_def {n : ℕ} (α : OCT n) :
    octKerBlocks α = (Setoid.ker (octEval α)).classes := rfl
@[simp, grind =] theorem mem_octKerBlocks_iff {n : ℕ} {α : OCT n} {B : Set (Chain n)} :
    B ∈ octKerBlocks α ↔ ∃ u : Chain n, B = {v : Chain n | octEval α v = octEval α u} := Iff.rfl

/-- A subset `T ⊆ Chain n` is a *transversal* of `octKerBlocks α` if `|T| = octRank α` and `T`
meets every kernel block in a singleton. -/
def IsTransversal {n : ℕ} (α : OCT n) (T : Set (Chain n)) : Prop :=
  Nat.card T = octRank α ∧ ∀ B ∈ octKerBlocks α, Nat.card (B ∩ T : Set (Chain n)) = 1
lemma isTransversal_def {n : ℕ} (α : OCT n) (T : Set (Chain n)) :
    IsTransversal α T =
      (Nat.card T = octRank α ∧ ∀ B ∈ octKerBlocks α, Nat.card (B ∩ T : Set (Chain n)) = 1) := rfl
@[simp, grind =] theorem isTransversal_iff {n : ℕ} {α : OCT n} {T : Set (Chain n)} :
    IsTransversal α T ↔
      Nat.card T = octRank α ∧ ∀ B ∈ octKerBlocks α, Nat.card (B ∩ T : Set (Chain n)) = 1 :=
  Iff.rfl

/-- Every transversal `T` of `α : OCT n` contains a unique representative in each kernel class. -/
theorem IsTransversal.existsUnique_rep {n : ℕ} {α : OCT n} {T : Set (Chain n)}
    (hT : IsTransversal α T) (u : Chain n) : ∃! t : Chain n, octEval α t = octEval α u ∧ t ∈ T := by
  obtain ⟨⟨t, htB, htT⟩, huniq⟩ :=
    Nat.card_eq_one_iff_exists.mp (hT.2 {v | octEval α v = octEval α u} ⟨u, rfl⟩)
  exact ⟨t, ⟨htB, htT⟩, fun t' ⟨ht'B, ht'T⟩ ↦ congrArg Subtype.val (huniq ⟨t', ht'B, ht'T⟩)⟩

/-- Representative projection sending `u : Chain n` to the unique element of `[u]_{ker α} ∩ T`. -/
noncomputable def transversalProj {n : ℕ} {α : OCT n} {T : Set (Chain n)}
    (hT : IsTransversal α T) (u : Chain n) : Chain n :=
  Classical.choose (hT.existsUnique_rep u).exists
/-- `transversalProj hT u` lies in the same `α`-kernel class as `u` and belongs to `T`. -/
theorem transversalProj_spec {n : ℕ} {α : OCT n} {T : Set (Chain n)} (hT : IsTransversal α T)
    (u : Chain n) : octEval α (transversalProj hT u) = octEval α u ∧ transversalProj hT u ∈ T :=
  Classical.choose_spec (hT.existsUnique_rep u).exists

/-- A subset `T ⊆ Chain n` is *convex* if `x, y ∈ T`, `x ≤ y`, and `x < z < y` imply `z ∈ T`. -/
def IsConvexChainSet {n : ℕ} (T : Set (Chain n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≤ y → ∀ z : Chain n, x < z → z < y → z ∈ T
lemma isConvexChainSet_def {n : ℕ} (T : Set (Chain n)) :
    IsConvexChainSet T = ∀ x ∈ T, ∀ y ∈ T, x ≤ y → ∀ z : Chain n, x < z → z < y → z ∈ T := rfl
@[simp, grind =] theorem isConvexChainSet_iff {n : ℕ} {T : Set (Chain n)} :
    IsConvexChainSet T ↔ ∀ x ∈ T, ∀ y ∈ T, x ≤ y → ∀ z : Chain n, x < z → z < y → z ∈ T := Iff.rfl

/-- A transversal `T` of `α : OCT n` is *admissible* if `transversalProj hT` is a contraction. -/
def IsAdmissibleTransversal {n : ℕ} (α : OCT n) (T : Set (Chain n)) : Prop :=
  ∃ hT : IsTransversal α T, IsContractionMap (transversalProj hT)
lemma isAdmissibleTransversal_def {n : ℕ} (α : OCT n) (T : Set (Chain n)) :
    IsAdmissibleTransversal α T =
      ∃ hT : IsTransversal α T, IsContractionMap (transversalProj hT) := rfl
@[simp, grind =] theorem isAdmissibleTransversal_iff {n : ℕ} {α : OCT n} {T : Set (Chain n)} :
    IsAdmissibleTransversal α T ↔
      ∃ hT : IsTransversal α T, IsContractionMap (transversalProj hT) := Iff.rfl

/-- Characterization of `IsAdmissibleTransversal` without choosing representatives. -/
theorem isAdmissibleTransversal_iff_forall {n : ℕ} {α : OCT n} {T : Set (Chain n)} :
    IsAdmissibleTransversal α T ↔
      IsTransversal α T ∧ ∀ u v t₁ t₂ : Chain n,
        octEval α t₁ = octEval α u → t₁ ∈ T → octEval α t₂ = octEval α v → t₂ ∈ T →
          |(t₁ : ℤ) - (t₂ : ℤ)| ≤ |(u : ℤ) - (v : ℤ)| :=
  ⟨fun ⟨hT, hC⟩ ↦ ⟨hT, fun u v t₁ t₂ hu1 ht1 hv2 ht2 ↦ by
    rw [(hT.existsUnique_rep u).unique ⟨hu1, ht1⟩ (transversalProj_spec hT u),
      (hT.existsUnique_rep v).unique ⟨hv2, ht2⟩ (transversalProj_spec hT v)]; exact hC u v⟩,
    fun ⟨hT, hall⟩ ↦ ⟨hT, fun u v ↦ hall u v _ _ (transversalProj_spec hT u).1
      (transversalProj_spec hT u).2 (transversalProj_spec hT v).1 (transversalProj_spec hT v).2⟩⟩

/-- The kernel partition `octKerBlocks α` is a *convex partition* if it admits a convex admissible
transversal. -/
def IsConvexKernelPartition {n : ℕ} (α : OCT n) : Prop :=
  ∃ T : Set (Chain n), IsConvexChainSet T ∧ IsAdmissibleTransversal α T
lemma isConvexKernelPartition_def {n : ℕ} (α : OCT n) :
    IsConvexKernelPartition α =
      ∃ T : Set (Chain n), IsConvexChainSet T ∧ IsAdmissibleTransversal α T := rfl
@[simp, grind =] theorem isConvexKernelPartition_iff {n : ℕ} {α : OCT n} :
    IsConvexKernelPartition α ↔
      ∃ T : Set (Chain n), IsConvexChainSet T ∧ IsAdmissibleTransversal α T := Iff.rfl

/-- Every idempotent `ε : OCT n` has a convex kernel partition, witnessed by `T = octIm ε`. -/
theorem isConvexKernelPartition_of_isIdempotentElem {n : ℕ} {ε : OCT n}
    (hε : IsIdempotentElem ε) : IsConvexKernelPartition ε := by
  refine ⟨octIm ε, fun x hx y hy _ z hxz hzy ↦ ?_, ?_⟩
  · have hn : 1 ≤ n := (one_le_val x).trans (val_le x)
    have him := val_image_range_eq_Icc_of_isContractionMap_of_monotone
      (octEval_isContraction ε) (octEval_monotone ε) hn
    have hxz' : (x : ℕ) < (z : ℕ) := hxz; have hzy' : (z : ℕ) < (y : ℕ) := hzy
    have hxI : (x : ℕ) ∈ Set.Icc (octEval ε (chainBot hn) : ℕ) (octEval ε (chainTop hn) : ℕ) := by
      rw [← him]; exact ⟨x, hx, rfl⟩
    have hyI : (y : ℕ) ∈ Set.Icc (octEval ε (chainBot hn) : ℕ) (octEval ε (chainTop hn) : ℕ) := by
      rw [← him]; exact ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwz⟩ : (z : ℕ) ∈ Subtype.val '' Set.range (octEval ε) := by
      rw [him]; exact ⟨hxI.1.trans hxz'.le, hzy'.le.trans hyI.2⟩
    exact Subtype.ext hwz ▸ hw
  · rw [isAdmissibleTransversal_iff_forall]
    have hfix : ∀ y ∈ octIm ε, octEval ε y = y := fun _ ⟨w, hw⟩ ↦
      hw ▸ congrArg (fun γ : OCT n ↦ octEval γ w) hε.eq
    refine ⟨⟨(octRank_eq_natCard ε).symm, fun B ⟨u, hu⟩ ↦ ?_⟩, fun u v t₁ t₂ hu1 ht1 hv2 ht2 ↦ ?_⟩
    · subst hu
      exact Nat.card_eq_one_iff_exists.mpr ⟨⟨octEval ε u, hfix _ ⟨u, rfl⟩, ⟨u, rfl⟩⟩,
        fun ⟨t, htB, htT⟩ ↦ Subtype.ext ((hfix t htT).symm.trans htB)⟩
    · rw [← hfix t₁ ht1, ← hfix t₂ ht2, hu1, hv2]; exact octEval_isContraction ε u v

/-- Two-row block-form predicate for `α : OCT n`: `α` partitions `Chain n` into ordered nonempty
blocks `A 1 < A 2 < ... < A p` mapping `A i` to `x + i` for `1 ≤ i ≤ p`. -/
def HasOCTBlockForm {n : ℕ} (α : OCT n) (p x : ℕ) (A : ℕ → Finset (Chain n)) : Prop :=
  1 ≤ p ∧ p ≤ n ∧ x + p ≤ n ∧
    (∀ i ∈ Set.Icc 1 p, (A i).Nonempty) ∧
    (∀ u : Chain n, ∃ i ∈ Set.Icc 1 p, u ∈ A i) ∧
    (∀ i ∈ Set.Icc 1 p, ∀ j ∈ Set.Icc 1 p, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a < b) ∧
    (∀ i ∈ Set.Icc 1 p, ∀ a ∈ A i, (octEval α a : ℕ) = x + i)
lemma hasOCTBlockForm_def {n : ℕ} (α : OCT n) (p x : ℕ) (A : ℕ → Finset (Chain n)) :
    HasOCTBlockForm α p x A =
      (1 ≤ p ∧ p ≤ n ∧ x + p ≤ n ∧ (∀ i ∈ Set.Icc 1 p, (A i).Nonempty) ∧
        (∀ u : Chain n, ∃ i ∈ Set.Icc 1 p, u ∈ A i) ∧
        (∀ i ∈ Set.Icc 1 p, ∀ j ∈ Set.Icc 1 p, i < j → ∀ a ∈ A i, ∀ b ∈ A j, a < b) ∧
        (∀ i ∈ Set.Icc 1 p, ∀ a ∈ A i, (octEval α a : ℕ) = x + i)) := rfl

/-- Two-row block-form predicate for `α : ODCT n`: `HasOCTBlockForm (odctToOCT α) p 0 A`. -/
def HasODCTBlockForm {n : ℕ} (α : ODCT n) (p : ℕ) (A : ℕ → Finset (Chain n)) : Prop :=
  HasOCTBlockForm (odctToOCT α) p 0 A
lemma hasODCTBlockForm_def {n : ℕ} (α : ODCT n) (p : ℕ) (A : ℕ → Finset (Chain n)) :
    HasODCTBlockForm α p A = HasOCTBlockForm (odctToOCT α) p 0 A := rfl

namespace HasOCTBlockForm

/-- Lower bound `1 ≤ p` from `HasOCTBlockForm α p x A`. -/
theorem one_le_p {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) : 1 ≤ p := h.1
/-- Upper bound `p ≤ n` from `HasOCTBlockForm α p x A`. -/
theorem p_le_n {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) : p ≤ n := h.2.1
/-- Bound `x + p ≤ n` from `HasOCTBlockForm α p x A`. -/
theorem add_le_n {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) : x + p ≤ n := h.2.2.1
/-- Positivity `1 ≤ n` from `HasOCTBlockForm α p x A`. -/
theorem one_le_n {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) : 1 ≤ n := h.1.trans h.2.1
/-- Nonemptiness of each block `A i` for `i ∈ Set.Icc 1 p`. -/
theorem nonempty {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i : ℕ} (hi : i ∈ Set.Icc 1 p) : (A i).Nonempty := h.2.2.2.1 i hi
/-- Every `u : Chain n` lies in some block `A i` with `i ∈ Set.Icc 1 p`. -/
theorem exists_mem {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) (u : Chain n) : ∃ i ∈ Set.Icc 1 p, u ∈ A i := h.2.2.2.2.1 u
/-- Block ordering: if `i < j` in `Set.Icc 1 p`, every `a ∈ A i` satisfies `a < b` for `b ∈ A j`. -/
theorem lt_of_lt {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i j : ℕ} (hi : i ∈ Set.Icc 1 p) (hj : j ∈ Set.Icc 1 p)
    (hij : i < j) {a b : Chain n} (ha : a ∈ A i) (hb : b ∈ A j) : a < b :=
  h.2.2.2.2.2.1 i hi j hj hij a ha b hb
/-- Evaluation value `(octEval α a : ℕ) = x + i` on `a ∈ A i`. -/
theorem eval_eq {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i : ℕ} (hi : i ∈ Set.Icc 1 p) {a : Chain n} (ha : a ∈ A i) :
    (octEval α a : ℕ) = x + i := h.2.2.2.2.2.2 i hi a ha

/-- Each block `A i` (`i ∈ Set.Icc 1 p`) equals the preimage finset `octPreimageNat α (x + i)`. -/
theorem block_eq {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i : ℕ} (hi : i ∈ Set.Icc 1 p) :
    A i = octPreimageNat α (x + i) := by
  ext a; refine ⟨fun ha ↦ mem_octPreimageNat_iff.mpr (h.eval_eq hi ha), fun ha ↦ ?_⟩
  obtain ⟨j, hj, haj⟩ := h.exists_mem a
  have := mem_octPreimageNat_iff.mp ha; have := h.eval_eq hj haj
  exact (show j = i by omega) ▸ haj

/-- Distinct blocks `A i` and `A j` (`i, j ∈ Set.Icc 1 p`, `i ≠ j`) are disjoint. -/
theorem disjoint {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i j : ℕ} (hi : i ∈ Set.Icc 1 p) (hj : j ∈ Set.Icc 1 p)
    (hij : i ≠ j) : Disjoint (A i) (A j) :=
  Finset.disjoint_left.mpr fun a hai haj ↦ hij <| by
    have := h.eval_eq hi hai; have := h.eval_eq hj haj; omega

/-- The natural values of `octIm α` form `Set.Icc (x + 1) (x + p)`. -/
theorem im_val_eq {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) : Subtype.val '' octIm α = Set.Icc (x + 1) (x + p) := by
  ext m; refine ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    obtain ⟨i, hi, hui⟩ := h.exists_mem u
    rw [h.eval_eq hi hui]; exact ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  · have hi : m - x ∈ Set.Icc 1 p := ⟨by have := hm.1; omega, by have := hm.2; omega⟩
    obtain ⟨a, ha⟩ := h.nonempty hi
    exact ⟨octEval α a, ⟨a, rfl⟩, (h.eval_eq hi ha).trans (by have := hm.1; omega)⟩

/-- In `HasOCTBlockForm α p x A`, the number of blocks `p` equals `octRank α`. -/
theorem octRank_eq {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) : octRank α = p := by
  have him : (octImFinset α).image Subtype.val = Finset.Icc (x + 1) (x + p) := by
    ext m; simp only [Finset.mem_image, mem_octImFinset_iff, Finset.mem_Icc]
    change m ∈ Subtype.val '' octIm α ↔ x + 1 ≤ m ∧ m ≤ x + p; rw [h.im_val_eq]; rfl
  have hcard := congrArg Finset.card him
  rw [Finset.card_image_of_injective _ Subtype.val_injective, ← octRank_def, Nat.card_Icc] at hcard
  have := h.one_le_p; omega

/-- The minimum element `chainBot hn` belongs to the first block `A 1`. -/
theorem chainBot_mem_first {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) (hn : 1 ≤ n) : chainBot hn ∈ A 1 := by
  obtain ⟨i, hi, hmem⟩ := h.exists_mem (chainBot hn)
  have hi1 : i = 1 := by
    by_contra hne
    obtain ⟨a, ha⟩ := h.nonempty ⟨le_rfl, h.one_le_p⟩
    exact not_lt_of_ge (chainBot_le hn a)
      (h.lt_of_lt ⟨le_rfl, h.one_le_p⟩ hi (by have := hi.1; omega) ha hmem)
  exact hi1 ▸ hmem

/-- The shift parameter `x` satisfies `x = (octEval α (chainBot hn) : ℕ) - 1`. -/
theorem shift_eq {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) (hn : 1 ≤ n) : x = (octEval α (chainBot hn) : ℕ) - 1 := by
  have := h.eval_eq ⟨le_rfl, h.one_le_p⟩ (h.chainBot_mem_first hn); omega

/-- Uniqueness of the two-row block decomposition of `α : OCT n`. -/
theorem unique {n p₁ p₂ x₁ x₂ : ℕ} {α : OCT n} {A₁ A₂ : ℕ → Finset (Chain n)}
    (h₁ : HasOCTBlockForm α p₁ x₁ A₁) (h₂ : HasOCTBlockForm α p₂ x₂ A₂) :
    p₁ = p₂ ∧ x₁ = x₂ ∧ ∀ i ∈ Set.Icc 1 p₁, A₁ i = A₂ i := by
  have hp : p₁ = p₂ := h₁.octRank_eq.symm.trans h₂.octRank_eq
  have hx : x₁ = x₂ := (h₁.shift_eq h₁.one_le_n).trans (h₂.shift_eq h₁.one_le_n).symm
  exact ⟨hp, hx, fun i hi ↦ by rw [h₁.block_eq hi, h₂.block_eq (hp ▸ hi), hx]⟩

/-- Adjacent blocks are contiguous in `Chain n`: for `1 ≤ i < p`,
`min (A (i + 1)) = max (A i) + 1`. -/
theorem min_succ_eq_max_add_one {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    (((A (i + 1)).min' (h.nonempty ⟨by omega, by omega⟩) : Chain n) : ℕ) =
      (((A i).max' (h.nonempty ⟨hi1, hip.le⟩) : Chain n) : ℕ) + 1 := by
  have hi : i ∈ Set.Icc 1 p := ⟨hi1, hip.le⟩
  have hi_succ : i + 1 ∈ Set.Icc 1 p := ⟨by omega, by omega⟩
  let u : Chain n := (A i).max' (h.nonempty hi)
  let v : Chain n := (A (i + 1)).min' (h.nonempty hi_succ)
  have hu : u ∈ A i := Finset.max'_mem (A i) (h.nonempty hi)
  have hv : v ∈ A (i + 1) := Finset.min'_mem (A (i + 1)) (h.nonempty hi_succ)
  have huv : (u : ℕ) < (v : ℕ) := h.lt_of_lt hi hi_succ (Nat.lt_succ_self i) hu hv
  let w : Chain n := mkChain ((u : ℕ) + 1) (by omega) (by have := v.2.2; omega)
  obtain ⟨j, hj, hw⟩ := h.exists_mem w
  have hj_eq : j = i + 1 := by
    rcases lt_trichotomy j (i + 1) with hjlt | hjeq | hjgt
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjlt) with hjlt' | rfl
      · have hwu : (w : ℕ) < (u : ℕ) := h.lt_of_lt hj hi hjlt' hw hu
        change (u : ℕ) + 1 < (u : ℕ) at hwu; omega
      · have hwu : (w : ℕ) ≤ (u : ℕ) := Finset.le_max' (A j) w hw
        change (u : ℕ) + 1 ≤ (u : ℕ) at hwu; omega
    · exact hjeq
    · have hvw : (v : ℕ) < (w : ℕ) := h.lt_of_lt hi_succ hj hjgt hv hw
      change (v : ℕ) < (u : ℕ) + 1 at hvw; omega
  have hvw : (v : ℕ) ≤ (w : ℕ) := Finset.min'_le (A (i + 1)) w (hj_eq ▸ hw)
  change (v : ℕ) ≤ (u : ℕ) + 1 at hvw; change (v : ℕ) = (u : ℕ) + 1; omega

/-- Contraction gap inequality `(x + i) - (x + (i - 1)) ≤ min (A i) - max (A (i - 1))` for
`2 ≤ i ≤ p`. -/
theorem gap_le {n p x : ℕ} {α : OCT n} {A : ℕ → Finset (Chain n)}
    (h : HasOCTBlockForm α p x A) {i : ℕ} (hi2 : 2 ≤ i) (hip : i ≤ p) :
    (x + i) - (x + (i - 1)) ≤
      (((A i).min' (h.nonempty ⟨by omega, hip⟩) : Chain n) : ℕ) -
        (((A (i - 1)).max' (h.nonempty ⟨by omega, by omega⟩) : Chain n) : ℕ) := by
  rcases i with _ | _ | k
  · omega
  · omega
  · have hstep :
        (((A (k + 2)).min' (h.nonempty ⟨by omega, hip⟩) : Chain n) : ℕ) =
          (((A (k + 1)).max' (h.nonempty ⟨by omega, by omega⟩) : Chain n) : ℕ) + 1 :=
      h.min_succ_eq_max_add_one (i := k + 1) (by omega) (by omega)
    change (x + (k + 2)) - (x + (k + 1)) ≤
      (((A (k + 2)).min' (h.nonempty ⟨by omega, hip⟩) : Chain n) : ℕ) -
        (((A (k + 1)).max' (h.nonempty ⟨by omega, by omega⟩) : Chain n) : ℕ)
    omega

end HasOCTBlockForm

namespace HasODCTBlockForm

/-- In `HasODCTBlockForm α p A`, `odctRank α = p`. -/
theorem odctRank_eq {n p : ℕ} {α : ODCT n} {A : ℕ → Finset (Chain n)}
    (h : HasODCTBlockForm α p A) : odctRank α = p := HasOCTBlockForm.octRank_eq h
/-- Each block `A i` (`i ∈ Set.Icc 1 p`) equals `odctPreimageNat α i`. -/
theorem block_eq {n p : ℕ} {α : ODCT n} {A : ℕ → Finset (Chain n)}
    (h : HasODCTBlockForm α p A) {i : ℕ} (hi : i ∈ Set.Icc 1 p) : A i = odctPreimageNat α i := by
  simpa only [Nat.zero_add, octPreimageNat_odctToOCT] using HasOCTBlockForm.block_eq h hi
/-- Evaluation value `(odctEval α a : ℕ) = i` for `a ∈ A i` (`i ∈ Set.Icc 1 p`). -/
theorem eval_eq {n p : ℕ} {α : ODCT n} {A : ℕ → Finset (Chain n)}
    (h : HasODCTBlockForm α p A) {i : ℕ} (hi : i ∈ Set.Icc 1 p) {a : Chain n} (ha : a ∈ A i) :
    (odctEval α a : ℕ) = i := by
  simpa only [Nat.zero_add, octEval_odctToOCT] using HasOCTBlockForm.eval_eq h hi ha
/-- Uniqueness of the two-row block decomposition of `α : ODCT n`. -/
theorem unique {n p₁ p₂ : ℕ} {α : ODCT n} {A₁ A₂ : ℕ → Finset (Chain n)}
    (h₁ : HasODCTBlockForm α p₁ A₁) (h₂ : HasODCTBlockForm α p₂ A₂) :
    p₁ = p₂ ∧ ∀ i ∈ Set.Icc 1 p₁, A₁ i = A₂ i := by
  obtain ⟨hp, _, hA⟩ := HasOCTBlockForm.unique h₁ h₂; exact ⟨hp, hA⟩

end HasODCTBlockForm

/-- Canonical two-row block decomposition of `α : OCT n` when `1 ≤ n`. -/
theorem oct_hasOCTBlockForm {n : ℕ} (hn : 1 ≤ n) (α : OCT n) :
    HasOCTBlockForm α (octRank α) ((octEval α (chainBot hn) : ℕ) - 1)
      (fun i ↦ octPreimageNat α (((octEval α (chainBot hn) : ℕ) - 1) + i)) := by
  let b : ℕ := (octEval α (chainBot hn) : ℕ); let t : ℕ := (octEval α (chainTop hn) : ℕ)
  let x : ℕ := b - 1
  have hb1 : 1 ≤ b := one_le_val _; have htn : t ≤ n := val_le _
  have hbt : b ≤ t := octEval_monotone α (chainBot_le hn (chainTop hn))
  have him_val : Subtype.val '' octIm α = Set.Icc b t :=
    val_image_range_eq_Icc_of_isContractionMap_of_monotone
      (octEval_isContraction α) (octEval_monotone α) hn
  have him_fin : (octImFinset α).image Subtype.val = Finset.Icc b t := by
    ext m; simp only [Finset.mem_image, mem_octImFinset_iff, Finset.mem_Icc]
    change m ∈ Subtype.val '' octIm α ↔ b ≤ m ∧ m ≤ t; rw [him_val]; rfl
  have hp_eq : octRank α = t + 1 - b := by
    have hcard := congrArg Finset.card him_fin
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← octRank_def,
      Nat.card_Icc] at hcard; exact hcard
  refine ⟨one_le_octRank hn α, octRank_le α, by omega, ?_, ?_, ?_, fun _ _ _ hu ↦
    mem_octPreimageNat_iff.mp hu⟩
  · intro i hi
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ : x + i ∈ Subtype.val '' octIm α := by
      rw [him_val]; exact ⟨by have := hi.1; omega, by have := hi.2; omega⟩
    exact ⟨u, mem_octPreimageNat_iff.mpr hu⟩
  · intro u
    have hbu : b ≤ (octEval α u : ℕ) := octEval_monotone α (chainBot_le hn u)
    have hut : (octEval α u : ℕ) ≤ t := octEval_monotone α (le_chainTop hn u)
    exact ⟨(octEval α u : ℕ) - x, ⟨by omega, by omega⟩, mem_octPreimageNat_iff.mpr (by omega)⟩
  · intro i _ j _ hij u hu v hv
    have := mem_octPreimageNat_iff.mp hu; have := mem_octPreimageNat_iff.mp hv
    refine lt_of_not_ge fun hvu ↦ ?_
    have : (octEval α v : ℕ) ≤ (octEval α u : ℕ) := octEval_monotone α hvu; omega

/-- Every `α : OCT n` (`1 ≤ n`) admits a two-row block decomposition `HasOCTBlockForm α p x A`. -/
theorem oct_exists_hasOCTBlockForm {n : ℕ} (hn : 1 ≤ n) (α : OCT n) :
    ∃ (p x : ℕ) (A : ℕ → Finset (Chain n)), HasOCTBlockForm α p x A :=
  ⟨octRank α, (octEval α (chainBot hn) : ℕ) - 1, _, oct_hasOCTBlockForm hn α⟩

/-- Canonical two-row block decomposition of `α : ODCT n` (`1 ≤ n`). -/
theorem odct_hasODCTBlockForm {n : ℕ} (hn : 1 ≤ n) (α : ODCT n) :
    HasODCTBlockForm α (odctRank α) (fun i ↦ odctPreimageNat α i) := by
  rw [hasODCTBlockForm_def]
  simpa only [octRank_odctToOCT, octEval_odctToOCT, odctEval_chainBot, coe_chainBot,
    Nat.sub_self, Nat.zero_add, octPreimageNat_odctToOCT] using
    oct_hasOCTBlockForm hn (odctToOCT α)

/-- Every `α : ODCT n` (`1 ≤ n`) admits a unique two-row block decomposition mapping `A i` to `i`.
-/
theorem odct_exists_hasODCTBlockForm {n : ℕ} (hn : 1 ≤ n) (α : ODCT n) :
    ∃ (p : ℕ) (A : ℕ → Finset (Chain n)), HasODCTBlockForm α p A :=
  ⟨odctRank α, fun i ↦ odctPreimageNat α i, odct_hasODCTBlockForm hn α⟩

/-- For every `α : ODCT n` (including `n = 0`), `Subtype.val '' odctIm α = Set.Icc 1 (odctRank α)`.
-/
@[simp, grind =] theorem odctIm_val_eq_Icc {n : ℕ} (α : ODCT n) :
    Subtype.val '' odctIm α = Set.Icc 1 (odctRank α) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : odctIm α = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ isEmpty_chain_zero.1 x
    rw [hemp, Set.image_empty, Nat.le_zero.mp (odctRank_le α)]; ext m; simp
  · simpa only [Nat.zero_add, octIm_odctToOCT] using (odct_hasODCTBlockForm hn α).im_val_eq

/-- An element `y : Chain n` lies in `odctIm α` if and only if `(y : ℕ) ≤ odctRank α`. -/
theorem mem_odctIm_iff_val_le_odctRank {n : ℕ} {α : ODCT n} {y : Chain n} :
    y ∈ odctIm α ↔ (y : ℕ) ≤ odctRank α := by
  refine ⟨fun hy ↦ (odctIm_val_eq_Icc α ▸ Set.mem_image_of_mem Subtype.val hy).2, fun hle ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ : (y : ℕ) ∈ Subtype.val '' odctIm α := by
    rw [odctIm_val_eq_Icc]; exact ⟨one_le_val y, hle⟩
  exact Subtype.ext hzy ▸ hz

/-- For `α, β : ODCT n`, `odctIm α ⊆ odctIm β` holds if and only if `odctRank α ≤ odctRank β`. -/
theorem odctIm_subset_iff_odctRank_le {n : ℕ} {α β : ODCT n} :
    odctIm α ⊆ odctIm β ↔ odctRank α ≤ odctRank β :=
  ⟨fun hsub ↦ Finset.card_le_card fun _ hy ↦
      mem_odctImFinset_iff.mpr (hsub (mem_odctImFinset_iff.mp hy)),
    fun hle _ hy ↦ mem_odctIm_iff_val_le_odctRank.mpr
      ((mem_odctIm_iff_val_le_odctRank.mp hy).trans hle)⟩

/-- For `α, β : ODCT n`, equal ranks imply equal images:
`odctRank α = odctRank β → odctIm α = odctIm β`. -/
theorem odctIm_eq_of_odctRank_eq {n : ℕ} {α β : ODCT n} (h : odctRank α = odctRank β) :
    odctIm α = odctIm β :=
  Set.Subset.antisymm (odctIm_subset_iff_odctRank_le.mpr h.le)
    (odctIm_subset_iff_odctRank_le.mpr h.ge)

/-- For `α, β : ODCT n`, `odctIm α = odctIm β` holds if and only if `odctRank α = odctRank β`. -/
theorem odctIm_eq_iff_odctRank_eq {n : ℕ} {α β : ODCT n} :
    odctIm α = odctIm β ↔ odctRank α = odctRank β :=
  ⟨fun h ↦ by rw [odctRank_eq_natCard, odctRank_eq_natCard, h], odctIm_eq_of_odctRank_eq⟩

/-- Elements of `ODCT n` are uniquely determined by their kernel equivalence relation:
`Setoid.ker (odctEval α) = Setoid.ker (odctEval β) → α = β`. -/
theorem odct_eq_of_ker_eq {n : ℕ} {α β : ODCT n}
    (h : Setoid.ker (odctEval α) = Setoid.ker (odctEval β)) : α = β := by
  let αO : Semigroup.orderPreserving (Chain n) := ⟨α.1, odctEval_monotone α⟩
  let βO : Semigroup.orderPreserving (Chain n) := ⟨β.1, odctEval_monotone β⟩
  have hR : Semigroup.GreenR αO βO := Semigroup.orderPreserving_greenR_iff_ker_eq.mpr h
  have hncard := Semigroup.orderPreserving_greenD_iff_ncard_range_eq.mp hR.greenD
  have hrank : odctRank α = odctRank β := by
    rw [odctRank_eq_natCard, odctRank_eq_natCard, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hncard
  have hO : αO = βO := Semigroup.orderPreserving_eq_of_range_eq_of_ker_eq
    (show Set.range αO.1.unop = Set.range βO.1.unop from odctIm_eq_of_odctRank_eq hrank) h
  exact Subtype.ext (congrArg (fun γ : Semigroup.orderPreserving (Chain n) ↦ γ.1) hO)

/-! ### 6. Regularity and Green's Relations on `\mathcal{ODCT}_n` -/

/-- A semigroup `S` is *$\mathcal{J}$-trivial* if `Semigroup.GreenJ a b` implies `a = b`. -/
def IsJTrivial (S : Type*) [Semigroup S] : Prop := ∀ ⦃a b : S⦄, Semigroup.GreenJ a b → a = b
lemma isJTrivial_def (S : Type*) [Semigroup S] :
    IsJTrivial S = ∀ ⦃a b : S⦄, Semigroup.GreenJ a b → a = b := rfl
@[simp, grind =] theorem isJTrivial_iff {S : Type*} [Semigroup S] :
    IsJTrivial S ↔ ∀ ⦃a b : S⦄, Semigroup.GreenJ a b → a = b := Iff.rfl

/-- A semigroup `S` is *$\mathcal{R}$-trivial* if `Semigroup.GreenR a b` implies `a = b`. -/
def IsRTrivial (S : Type*) [Semigroup S] : Prop := ∀ ⦃a b : S⦄, Semigroup.GreenR a b → a = b
lemma isRTrivial_def (S : Type*) [Semigroup S] :
    IsRTrivial S = ∀ ⦃a b : S⦄, Semigroup.GreenR a b → a = b := rfl
@[simp, grind =] theorem isRTrivial_iff {S : Type*} [Semigroup S] :
    IsRTrivial S ↔ ∀ ⦃a b : S⦄, Semigroup.GreenR a b → a = b := Iff.rfl

/-- A semigroup `S` is *$\mathcal{L}$-trivial* if `Semigroup.GreenL a b` implies `a = b`. -/
def IsLTrivial (S : Type*) [Semigroup S] : Prop := ∀ ⦃a b : S⦄, Semigroup.GreenL a b → a = b
lemma isLTrivial_def (S : Type*) [Semigroup S] :
    IsLTrivial S = ∀ ⦃a b : S⦄, Semigroup.GreenL a b → a = b := rfl
@[simp, grind =] theorem isLTrivial_iff {S : Type*} [Semigroup S] :
    IsLTrivial S ↔ ∀ ⦃a b : S⦄, Semigroup.GreenL a b → a = b := Iff.rfl

/-- Every $\mathcal{J}$-trivial semigroup is $\mathcal{R}$-trivial. -/
theorem IsJTrivial.isRTrivial {S : Type*} [Semigroup S] (hS : IsJTrivial S) : IsRTrivial S :=
  fun _ _ h ↦ hS h.greenD.greenJ
/-- Every $\mathcal{J}$-trivial semigroup is $\mathcal{L}$-trivial. -/
theorem IsJTrivial.isLTrivial {S : Type*} [Semigroup S] (hS : IsJTrivial S) : IsLTrivial S :=
  fun _ _ h ↦ hS h.greenD.greenJ
/-- Every $\mathcal{R}$-trivial semigroup is combinatorial ($\mathcal{H}$-trivial). -/
theorem IsRTrivial.isCombinatorial {S : Type*} [Semigroup S] (hS : IsRTrivial S) :
    Semigroup.IsCombinatorial S :=
  fun _ _ h ↦ hS h.greenR

/-- In any $\mathcal{R}$-trivial semigroup, a von Neumann regular element is idempotent (and
conversely). -/
theorem IsRTrivial.isVonNeumannRegularElem_iff_isIdempotentElem {S : Type*} [Semigroup S]
    (hR : IsRTrivial S) {a : S} : IsVonNeumannRegularElem a ↔ IsIdempotentElem a := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ha ↦ ⟨a, (congrArg (· * a) ha.eq).trans ha.eq⟩⟩
  have hγ' : a * γ * a = a := hγ.eq
  have hGR : Semigroup.GreenR (a * γ) a :=
    ⟨Semigroup.greenRLE_mul_right a γ, ⟨a, by rw [← WithOne.coe_mul, hγ']⟩⟩
  rw [hR hGR] at hγ'; exact hγ'

/-- Every subsemigroup (or injective multiplicative image) of a $\mathcal{J}$-trivial semigroup is
$\mathcal{J}$-trivial. -/
theorem IsJTrivial.of_injective_mulHom {S T : Type*} [Semigroup S] [Semigroup T] (f : S →ₙ* T)
    (hf : Function.Injective f) (hT : IsJTrivial T) : IsJTrivial S := by
  let φ : WithOne S →* WithOne T :=
    ⟨⟨WithOne.recOneCoe 1 fun s ↦ (f s : WithOne T), rfl⟩, fun x y ↦
      WithOne.cases_on x (by rw [one_mul]; exact (one_mul _).symm) fun s ↦
        WithOne.cases_on y (by rw [mul_one]; exact (mul_one _).symm) fun t ↦ by
          rw [← WithOne.coe_mul]; exact (congrArg _ (map_mul f s t)).trans (WithOne.coe_mul _ _)⟩
  have hcoe : ∀ s : S, φ ↑s = ↑(f s) := fun _ ↦ rfl
  have hJLE : ∀ {a b : S}, Semigroup.GreenJLE a b → Semigroup.GreenJLE (f a) (f b) := by
    rintro a b ⟨u, v, huv⟩
    exact ⟨φ u, φ v, by simpa only [map_mul, hcoe] using congrArg φ huv⟩
  exact fun _ _ ⟨h1, h2⟩ ↦ hf (hT ⟨hJLE h1, hJLE h2⟩)

/-- Submonoid $\mathcal{C}_n \le \mathcal{T}_n$ of order-preserving and order-decreasing full
transformations on `Chain n` (the Catalan monoid). -/
def catalanSubmonoid (n : ℕ) : Submonoid (FullTrans n) where
  carrier := {α | Monotone (fullEval α) ∧ IsOrderDecreasingMap (fullEval α)}
  one_mem' := ⟨monotone_id, isOrderDecreasingMap_id⟩
  mul_mem' {_ _} hα hβ := ⟨hβ.1.comp hα.1, hβ.2.comp hα.2⟩

/-- Submonoid inclusion $\mathcal{ODCT}_n \le \mathcal{C}_n$. -/
theorem odctSubmonoid_le_catalanSubmonoid (n : ℕ) :
    orderDecreasingContractionSubmonoid n ≤ catalanSubmonoid n := fun _ h ↦ h.2

/-- The Catalan monoid $\mathcal{C}_n$ is $\mathcal{J}$-trivial for every `n : ℕ`. -/
theorem isJTrivial_catalanSubmonoid (n : ℕ) : IsJTrivial (catalanSubmonoid n) := by
  intro α β ⟨h1, h2⟩
  refine Subtype.ext (fullTrans_ext fun x ↦ le_antisymm ?_ ?_)
  · obtain ⟨u, v, huv⟩ := Semigroup.greenJLE_monoid_iff.mp h1
    have hx := congrArg (fun γ : catalanSubmonoid n ↦ fullEval γ.1 x) huv
    change fullEval (u.1 * β.1 * v.1) x = fullEval α.1 x at hx
    rw [← hx, fullEval_mul, fullEval_mul]
    exact (v.2.2 _).trans (β.2.1 (u.2.2 x))
  · obtain ⟨u, v, huv⟩ := Semigroup.greenJLE_monoid_iff.mp h2
    have hx := congrArg (fun γ : catalanSubmonoid n ↦ fullEval γ.1 x) huv
    change fullEval (u.1 * α.1 * v.1) x = fullEval β.1 x at hx
    rw [← hx, fullEval_mul, fullEval_mul]
    exact (v.2.2 _).trans (α.2.1 (u.2.2 x))

/-- Pointwise inequality along Green's two-sided quasi-order on `ODCT n`: if
`Semigroup.GreenJLE α β`, then `odctEval α x ≤ odctEval β x` for all `x : Chain n`. -/
theorem odctEval_le_of_greenJLE {n : ℕ} {α β : ODCT n} (h : Semigroup.GreenJLE α β) (x : Chain n) :
    odctEval α x ≤ odctEval β x := by
  obtain ⟨u, v, huv⟩ := Semigroup.greenJLE_monoid_iff.mp h
  rw [← huv, odctEval_mul, odctEval_mul]
  exact (odctEval_le v _).trans (odctEval_monotone β (odctEval_le u x))

/-- The semigroup `ODCT n` is $\mathcal{J}$-trivial for every `n : ℕ`, as a subsemigroup of
$\mathcal{C}_n$ (`catalanSubmonoid n`). -/
theorem isJTrivial_odct (n : ℕ) : IsJTrivial (ODCT n) :=
  IsJTrivial.of_injective_mulHom
    (Submonoid.inclusion (odctSubmonoid_le_catalanSubmonoid n)).toMulHom
    (Submonoid.inclusion_injective (odctSubmonoid_le_catalanSubmonoid n))
    (isJTrivial_catalanSubmonoid n)

/-- On `ODCT n`, Green's $\mathcal{J}$-relation coincides with equality. -/
@[grind =] theorem odct_greenJ_iff_eq {n : ℕ} {α β : ODCT n} :
    Semigroup.GreenJ α β ↔ α = β :=
  ⟨fun h ↦ isJTrivial_odct n h, fun h ↦ h ▸ Semigroup.GreenJ.refl α⟩
/-- On `ODCT n`, Green's $\mathcal{L}$-relation coincides with equality. -/
@[grind =] theorem odct_greenL_iff_eq {n : ℕ} {α β : ODCT n} :
    Semigroup.GreenL α β ↔ α = β :=
  ⟨fun h ↦ isJTrivial_odct n h.greenD.greenJ, fun h ↦ h ▸ Semigroup.GreenL.refl α⟩
/-- On `ODCT n`, Green's $\mathcal{R}$-relation coincides with equality. -/
@[grind =] theorem odct_greenR_iff_eq {n : ℕ} {α β : ODCT n} :
    Semigroup.GreenR α β ↔ α = β :=
  ⟨fun h ↦ isJTrivial_odct n h.greenD.greenJ, fun h ↦ h ▸ Semigroup.GreenR.refl α⟩
/-- On `ODCT n`, Green's $\mathcal{D}$-relation coincides with equality. -/
@[grind =] theorem odct_greenD_iff_eq {n : ℕ} {α β : ODCT n} :
    Semigroup.GreenD α β ↔ α = β :=
  ⟨fun h ↦ isJTrivial_odct n h.greenJ, fun h ↦ h ▸ Semigroup.GreenD.refl α⟩
/-- On `ODCT n`, Green's $\mathcal{H}$-relation coincides with equality. -/
@[grind =] theorem odct_greenH_iff_eq {n : ℕ} {α β : ODCT n} :
    Semigroup.GreenH α β ↔ α = β :=
  ⟨fun h ↦ isJTrivial_odct n h.greenD.greenJ, fun h ↦ h ▸ Semigroup.GreenH.refl α⟩

/-- On `ODCT n`, all five Green's equivalence relations coincide:
$\mathcal{L} = \mathcal{R} = \mathcal{D} = \mathcal{H} = \mathcal{J}$. -/
theorem odct_green_relations_eq (n : ℕ) :
    Semigroup.GreenL (S := ODCT n) = Semigroup.GreenR ∧
      Semigroup.GreenR (S := ODCT n) = Semigroup.GreenD ∧
      Semigroup.GreenD (S := ODCT n) = Semigroup.GreenH ∧
      Semigroup.GreenH (S := ODCT n) = Semigroup.GreenJ := by
  refine ⟨funext₂ fun α β ↦ propext ?_, funext₂ fun α β ↦ propext ?_,
    funext₂ fun α β ↦ propext ?_, funext₂ fun α β ↦ propext ?_⟩
  · rw [odct_greenL_iff_eq, odct_greenR_iff_eq]
  · rw [odct_greenR_iff_eq, odct_greenD_iff_eq]
  · rw [odct_greenD_iff_eq, odct_greenH_iff_eq]
  · rw [odct_greenH_iff_eq, odct_greenJ_iff_eq]

/-- `ODCT n` is $\mathcal{R}$-trivial for every `n : ℕ`. -/
theorem isRTrivial_odct (n : ℕ) : IsRTrivial (ODCT n) := (isJTrivial_odct n).isRTrivial
/-- `ODCT n` is $\mathcal{L}$-trivial for every `n : ℕ`. -/
theorem isLTrivial_odct (n : ℕ) : IsLTrivial (ODCT n) := (isJTrivial_odct n).isLTrivial
/-- `ODCT n` is combinatorial ($\mathcal{H}$-trivial) for every `n : ℕ`. -/
theorem isCombinatorial_odct (n : ℕ) : Semigroup.IsCombinatorial (ODCT n) :=
  (isRTrivial_odct n).isCombinatorial

/-- An element `α : ODCT n` is von Neumann regular if and only if `α` is idempotent. -/
theorem odct_isRegularElem_iff_isIdempotentElem {n : ℕ} {α : ODCT n} :
    IsVonNeumannRegularElem α ↔ IsIdempotentElem α :=
  (isRTrivial_odct n).isVonNeumannRegularElem_iff_isIdempotentElem

end Papers.arxiv_2204_07427
end
