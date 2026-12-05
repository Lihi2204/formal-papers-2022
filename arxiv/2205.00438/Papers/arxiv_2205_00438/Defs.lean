module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mansur Zubairu, Abdullahi Umar,
   Muhammad Jada Aliyu, "On the combinatorial and rank properties of certain subsemigroups of
   full contractions of a finite chain", arXiv:2205.00438, https://arxiv.org/abs/2205.00438.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.OrderDecreasing
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Full Contractions on a Finite Chain: Core Definitions

Core definitions and definitional unfolding API for the semigroups of full contractions
$\mathcal{CT}_n$, order-preserving full contractions $\mathcal{OCT}_n$, and order-preserving or
order-reversing full contractions $\mathcal{ORCT}_n$ on `Fin n` in diagram order
`(Function.End (Fin n))ᵐᵒᵖ`, together with image rank, fixed points, kernel transversals,
regular and idempotent sets, shift contractions `shiftOP`/`shiftOR`, reversal `revMap`, and
distinguished corner elements $\eta, \delta, \tau, \eta^*, \delta^*, \tau^*$.

## Source correspondence

- `main.tex` (`arXiv:2205.00438v1`):
  - Section 1 (`\eqref{ctn}`, `\eqref{orctn}`, line 70): `IsContraction`, `IsOrderDecreasing`,
    `IsChainIsometry`, `IsOrderPresOrRev`, `ctSubsemigroup`, `octSubsemigroup`, `orctSubsemigroup`.
  - Section 2 (lines 96, 120, `\eqref{j}`, `\eqref{tabl}`, `\eqref{alf}`): `imgFinset`, `mapRank`,
    `fixFinset`, `fixCount`, `IsKerTransversal`, `IsConvexTransversal`, `IsAdmissibleTransversal`,
    `regOCTSet`, `regORCTSet`, `idempORCTSet`, `idempOCTSet`.
  - Section 3 (`\eqref{eta}`, `\eqref{delta}`, `\eqref{tau}`, `\eqref{eta2}`, `\eqref{delta2}`,
    `\eqref{tau2}`): `shiftOP`, `shiftOR`, `revMap`, `etaMap`, `deltaMap`, `tauMap`,
    `etaStarMap`, `deltaStarMap`, `tauStarMap`.

## Axioms

All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_00438

section TransformationPredicates

/-- A self-map `f : Fin n → Fin n` is a *contraction* if `Nat.dist (f x) (f y) ≤ Nat.dist x y`
for all `x y : Fin n`. -/
def IsContraction {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ x y : Fin n, Nat.dist (f x) (f y) ≤ Nat.dist x y

lemma isContraction_def {n : ℕ} (f : Fin n → Fin n) :
    IsContraction f = ∀ x y : Fin n, Nat.dist (f x) (f y) ≤ Nat.dist x y := by rfl

@[simp, grind =] theorem isContraction_iff {n : ℕ} {f : Fin n → Fin n} :
    IsContraction f ↔ ∀ x y : Fin n, Nat.dist (f x) (f y) ≤ Nat.dist x y := Iff.rfl

/-- A self-map `f : Fin n → Fin n` is *order-decreasing* if `f x ≤ x` for all `x : Fin n`,
formalized via `Semigroup.orderDecreasingFun (Fin n)`. -/
def IsOrderDecreasing {n : ℕ} (f : Fin n → Fin n) : Prop :=
  f ∈ Semigroup.orderDecreasingFun (Fin n)

lemma isOrderDecreasing_def {n : ℕ} (f : Fin n → Fin n) :
    IsOrderDecreasing f = (f ∈ Semigroup.orderDecreasingFun (Fin n)) := by rfl

@[simp, grind =] theorem isOrderDecreasing_iff {n : ℕ} {f : Fin n → Fin n} :
    IsOrderDecreasing f ↔ ∀ x : Fin n, f x ≤ x :=
  Semigroup.mem_orderDecreasingFun_iff

/-- A self-map `f : Fin n → Fin n` is an *isometry* (distance-preserving) if
`Nat.dist (f x) (f y) = Nat.dist x y` for all `x y : Fin n`. -/
def IsChainIsometry {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ x y : Fin n, Nat.dist (f x) (f y) = Nat.dist x y

lemma isChainIsometry_def {n : ℕ} (f : Fin n → Fin n) :
    IsChainIsometry f = ∀ x y : Fin n, Nat.dist (f x) (f y) = Nat.dist x y := by rfl

@[simp, grind =] theorem isChainIsometry_iff {n : ℕ} {f : Fin n → Fin n} :
    IsChainIsometry f ↔ ∀ x y : Fin n, Nat.dist (f x) (f y) = Nat.dist x y := Iff.rfl

/-- A self-map `f : Fin n → Fin n` is *order-preserving or order-reversing* via
`Semigroup.orderPreserving (Fin n)` and `Semigroup.orderReversing (Fin n)`. -/
def IsOrderPresOrRev {n : ℕ} (f : Fin n → Fin n) : Prop :=
  MulOpposite.op f ∈ Semigroup.orderPreserving (Fin n) ∨
    MulOpposite.op f ∈ Semigroup.orderReversing (Fin n)

lemma isOrderPresOrRev_def {n : ℕ} (f : Fin n → Fin n) :
    IsOrderPresOrRev f =
      (MulOpposite.op f ∈ Semigroup.orderPreserving (Fin n) ∨
        MulOpposite.op f ∈ Semigroup.orderReversing (Fin n)) := by rfl

@[simp, grind =] theorem isOrderPresOrRev_iff {n : ℕ} {f : Fin n → Fin n} :
    IsOrderPresOrRev f ↔ Monotone f ∨ Antitone f :=
  or_congr Semigroup.mem_orderPreserving_iff Semigroup.mem_orderReversing_iff

end TransformationPredicates

section AmbientSubsemigroups

/-- The subsemigroup `\mathcal{CT}_n` of full contractions on `Fin n` in diagram order. -/
def ctSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α | IsContraction α.unop}
  mul_mem' {α _} ha hb x y := (hb (α.unop x) (α.unop y)).trans (ha x y)

lemma ctSubsemigroup_def (n : ℕ) :
    (ctSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = {α | IsContraction α.unop} := by rfl

@[simp, grind =] theorem mem_ctSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ ctSubsemigroup n ↔ IsContraction α.unop := Iff.rfl

/-- The subsemigroup `\mathcal{OCT}_n` of order-preserving full contractions on `Fin n`,
defined as the intersection of `ctSubsemigroup n` and `(Semigroup.orderPreserving (Fin n))`. -/
def octSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ :=
  ctSubsemigroup n ⊓ (Semigroup.orderPreserving (Fin n)).toSubsemigroup

lemma octSubsemigroup_def (n : ℕ) :
    octSubsemigroup n = ctSubsemigroup n ⊓ (Semigroup.orderPreserving (Fin n)).toSubsemigroup :=
  by rfl

@[simp, grind =] theorem mem_octSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ octSubsemigroup n ↔ IsContraction α.unop ∧ Monotone α.unop :=
  Subsemigroup.mem_inf.trans (and_congr Iff.rfl Semigroup.mem_orderPreserving_iff)

theorem octSubsemigroup_le_orderPreserving (n : ℕ) :
    octSubsemigroup n ≤ (Semigroup.orderPreserving (Fin n)).toSubsemigroup :=
  inf_le_right

/-- The subsemigroup `\mathcal{ORCT}_n` of order-preserving or order-reversing full contractions
on `Fin n`. -/
def orctSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α | IsContraction α.unop ∧ IsOrderPresOrRev α.unop}
  mul_mem' {α β} ha hb :=
    ⟨fun x y ↦ (hb.1 (α.unop x) (α.unop y)).trans (ha.1 x y), by
      have ha' : α ∈ Semigroup.orderPreserving (Fin n) ∨
          α ∈ Semigroup.orderReversing (Fin n) := ha.2
      have hb' : β ∈ Semigroup.orderPreserving (Fin n) ∨
          β ∈ Semigroup.orderReversing (Fin n) := hb.2
      change α * β ∈ Semigroup.orderPreserving (Fin n) ∨
        α * β ∈ Semigroup.orderReversing (Fin n)
      rcases ha' with ham | haa <;> rcases hb' with hbm | hba
      · exact Or.inl ((Semigroup.orderPreserving (Fin n)).mul_mem ham hbm)
      · exact Or.inr (Semigroup.mul_mem_orderReversing_of_mem_orderPreserving ham hba)
      · exact Or.inr (Semigroup.mul_mem_orderReversing_of_mem_orderReversing haa hbm)
      · exact Or.inl (Semigroup.mul_mem_orderPreserving_of_mem_orderReversing haa hba)⟩

lemma orctSubsemigroup_def (n : ℕ) :
    (orctSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      {α | IsContraction α.unop ∧ IsOrderPresOrRev α.unop} := by rfl

@[simp, grind =] theorem mem_orctSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ orctSubsemigroup n ↔ IsContraction α.unop ∧ IsOrderPresOrRev α.unop := Iff.rfl

end AmbientSubsemigroups

section InvariantsAndSpecialSubsets

/-- The finite image of a transformation `α : (Function.End (Fin n))ᵐᵒᵖ`. -/
def imgFinset {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) : Finset (Fin n) :=
  Finset.image α.unop Finset.univ

lemma imgFinset_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    imgFinset α = Finset.image α.unop Finset.univ := by rfl

@[simp, grind =] theorem mem_imgFinset_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} {y : Fin n} :
    y ∈ imgFinset α ↔ ∃ x : Fin n, α.unop x = y := by
  rw [imgFinset_def]
  exact Finset.mem_image.trans ⟨fun ⟨x, _, h⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦ ⟨x, Finset.mem_univ x, h⟩⟩

/-- The rank `|\mathrm{Im}(\alpha)|` of a transformation `α : (Function.End (Fin n))ᵐᵒᵖ`. -/
def mapRank {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) : ℕ := (imgFinset α).card

lemma mapRank_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    mapRank α = (imgFinset α).card := by rfl

/-- The set of fixed points `{x \in [n] : x\alpha = x}` as a `Finset`. -/
def fixFinset {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ (α.unop x).val = x.val)

lemma fixFinset_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    fixFinset α = Finset.univ.filter (fun x : Fin n ↦ (α.unop x).val = x.val) := by rfl

@[simp, grind =] theorem mem_fixFinset_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} {x : Fin n} :
    x ∈ fixFinset α ↔ α.unop x = x := by
  simp [fixFinset_def, Fin.ext_iff]

/-- The number of fixed points `\mathrm{fix}(\alpha) = |\{x \in [n] : x\alpha = x\}|`. -/
def fixCount {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) : ℕ := (fixFinset α).card

lemma fixCount_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    fixCount α = (fixFinset α).card := by rfl

/-- A subset `T` of `Fin n` is a *transversal* of `\mathbf{Ker}\,\alpha` if
`|T| = |\mathrm{Im}\,\alpha|` and `|T \cap y\alpha^{-1}| =
  1` for every `y \in \mathrm{Im}\,\alpha`. -/
def IsKerTransversal {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) (T : Finset (Fin n)) : Prop :=
  T.card = mapRank α ∧
    ∀ y ∈ imgFinset α, (T.filter (fun x : Fin n ↦ (α.unop x).val = y.val)).card = 1

lemma isKerTransversal_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) (T : Finset (Fin n)) :
    IsKerTransversal α T =
      (T.card = mapRank α ∧
        ∀ y ∈ imgFinset α, (T.filter (fun x : Fin n ↦ (α.unop x).val = y.val)).card = 1) := by
  rfl

/-- A kernel transversal `T` is *convex* if `x \le z \le y` with `x, y \in T` implies `z \in T`. -/
def IsConvexTransversal {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) (T : Finset (Fin n)) : Prop :=
  IsKerTransversal α T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≤ y → ∀ z : Fin n, x ≤ z → z ≤ y → z ∈ T

lemma isConvexTransversal_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) (T : Finset (Fin n)) :
    IsConvexTransversal α T =
      (IsKerTransversal α T ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≤ y → ∀ z : Fin n, x ≤ z → z ≤ y → z ∈ T) := by rfl

/-- A kernel transversal `T` is *admissible* if the map `A_i \mapsto t_i` (`t_i \in T`,
`i \in {1, ..., p}`, where `A_i = x_i\alpha^{-1}` for the `i`-th element `x_i` of
`\mathrm{Im}\,\alpha` in increasing order) is a contraction: `Nat.dist x y ≤ Nat.dist i j`
whenever `x, y \in T` map to the `i`-th and `j`-th elements of `\mathrm{Im}\,\alpha`. -/
def IsAdmissibleTransversal {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) (T : Finset (Fin n)) : Prop :=
  IsKerTransversal α T ∧
    ∀ i j : Fin (imgFinset α).card, ∀ x ∈ T, ∀ y ∈ T,
      α.unop x = (imgFinset α).orderEmbOfFin rfl i →
      α.unop y = (imgFinset α).orderEmbOfFin rfl j →
      Nat.dist x y ≤ Nat.dist i j

lemma isAdmissibleTransversal_def {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) (T : Finset (Fin n)) :
    IsAdmissibleTransversal α T =
      (IsKerTransversal α T ∧
        ∀ i j : Fin (imgFinset α).card, ∀ x ∈ T, ∀ y ∈ T,
          α.unop x = (imgFinset α).orderEmbOfFin rfl i →
          α.unop y = (imgFinset α).orderEmbOfFin rfl j →
          Nat.dist x y ≤ Nat.dist i j) := by rfl

/-- The set of regular elements of `octSubsemigroup n`. -/
def regOCTSet (n : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  Subtype.val '' Semigroup.regularSet (octSubsemigroup n)

lemma regOCTSet_def (n : ℕ) :
    regOCTSet n = Subtype.val '' Semigroup.regularSet (octSubsemigroup n) := by rfl

@[simp, grind =] theorem mem_regOCTSet_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regOCTSet n ↔ α ∈ octSubsemigroup n ∧ ∃ β ∈ octSubsemigroup n, α * β * α = α := by
  refine ⟨?_, fun ⟨hα, β, hβ, hmul⟩ ↦ ⟨⟨α, hα⟩, ⟨⟨β, hβ⟩, Subtype.ext hmul⟩, rfl⟩⟩
  rintro ⟨⟨α', hα'⟩, ⟨⟨β, hβ⟩, hmul⟩, rfl⟩
  exact ⟨hα', β, hβ, congrArg Subtype.val hmul⟩

/-- The set of regular elements of `orctSubsemigroup n`. -/
def regORCTSet (n : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  Subtype.val '' Semigroup.regularSet (orctSubsemigroup n)

lemma regORCTSet_def (n : ℕ) :
    regORCTSet n = Subtype.val '' Semigroup.regularSet (orctSubsemigroup n) := by rfl

@[simp, grind =] theorem mem_regORCTSet_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regORCTSet n ↔ α ∈ orctSubsemigroup n ∧ ∃ β ∈ orctSubsemigroup n, α * β * α = α := by
  refine ⟨?_, fun ⟨hα, β, hβ, hmul⟩ ↦ ⟨⟨α, hα⟩, ⟨⟨β, hβ⟩, Subtype.ext hmul⟩, rfl⟩⟩
  rintro ⟨⟨α', hα'⟩, ⟨⟨β, hβ⟩, hmul⟩, rfl⟩
  exact ⟨hα', β, hβ, congrArg Subtype.val hmul⟩

/-- The set of idempotents of `orctSubsemigroup n`. -/
def idempORCTSet (n : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  {α ∈ orctSubsemigroup n | IsIdempotentElem α}

lemma idempORCTSet_def (n : ℕ) :
    idempORCTSet n = {α ∈ orctSubsemigroup n | IsIdempotentElem α} := by rfl

@[simp, grind =] theorem mem_idempORCTSet_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ idempORCTSet n ↔ α ∈ orctSubsemigroup n ∧ IsIdempotentElem α := Iff.rfl

/-- The set of idempotents of `octSubsemigroup n`. -/
def idempOCTSet (n : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  {α ∈ octSubsemigroup n | IsIdempotentElem α}

lemma idempOCTSet_def (n : ℕ) :
    idempOCTSet n = {α ∈ octSubsemigroup n | IsIdempotentElem α} := by rfl

@[simp, grind =] theorem mem_idempOCTSet_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ idempOCTSet n ↔ α ∈ octSubsemigroup n ∧ IsIdempotentElem α := Iff.rfl

end InvariantsAndSpecialSubsets

section CanonicalShiftMaps

/-- Order-preserving shift contraction on `Fin n` mapping `{0, ..., a}` to `b`, stepping by `1`
across `p` values `{b, ..., b + p - 1}`, and mapping `{a + p - 1, ..., n - 1}` to `b + p - 1`. -/
def shiftOPFun {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) (i : Fin n) : Fin n :=
  ⟨b + min (i.val - a) (p - 1), by omega⟩

lemma shiftOPFun_def {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOPFun p a b hp hbn = fun i : Fin n ↦ ⟨b + min (i.val - a) (p - 1), by omega⟩ := by rfl

@[simp, grind =] theorem shiftOPFun_apply {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (i : Fin n) : shiftOPFun p a b hp hbn i = ⟨b + min (i.val - a) (p - 1), by omega⟩ := by rfl

theorem val_shiftOPFun_apply {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) (i : Fin n) :
    (shiftOPFun p a b hp hbn i).val = b + min (i.val - a) (p - 1) := by rfl

/-- Order-reversing shift contraction on `Fin n` mapping `{0, ..., a}` to `b + p - 1`, stepping
down by `1` across `p` values `{b + p - 1, ..., b}`, and mapping `{a + p - 1, ..., n - 1}` to `b`.
-/
def shiftORFun {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) (i : Fin n) : Fin n :=
  ⟨b + (p - 1) - min (i.val - a) (p - 1), by omega⟩

lemma shiftORFun_def {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftORFun p a b hp hbn =
      fun i : Fin n ↦ ⟨b + (p - 1) - min (i.val - a) (p - 1), by omega⟩ := by rfl

@[simp, grind =] theorem shiftORFun_apply {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (i : Fin n) :
    shiftORFun p a b hp hbn i = ⟨b + (p - 1) - min (i.val - a) (p - 1), by omega⟩ := by rfl

theorem val_shiftORFun_apply {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) (i : Fin n) :
    (shiftORFun p a b hp hbn i).val = b + (p - 1) - min (i.val - a) (p - 1) := by rfl

/-- The order-preserving shift contraction `shiftOPFun` in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def shiftOP {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op (shiftOPFun p a b hp hbn)

lemma shiftOP_def {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOP p a b hp hbn = MulOpposite.op (shiftOPFun p a b hp hbn) := by rfl

@[simp, grind =] theorem unop_shiftOP {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    (shiftOP p a b hp hbn).unop = shiftOPFun p a b hp hbn := by rfl

/-- The order-reversing shift contraction `shiftORFun` in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def shiftOR {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op (shiftORFun p a b hp hbn)

lemma shiftOR_def {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOR p a b hp hbn = MulOpposite.op (shiftORFun p a b hp hbn) := by rfl

@[simp, grind =] theorem unop_shiftOR {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    (shiftOR p a b hp hbn).unop = shiftORFun p a b hp hbn := by rfl

/-- The order-reversing involution `i ↦ n - 1 - i` in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def revMap (n : ℕ) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op (fun i : Fin n ↦ ⟨n - 1 - i.val, by omega⟩)

lemma revMap_def (n : ℕ) :
    revMap n = MulOpposite.op (fun i : Fin n ↦ ⟨n - 1 - i.val, by omega⟩) := by rfl

@[simp, grind =] theorem unop_revMap_apply (n : ℕ) (i : Fin n) :
    (revMap n).unop i = ⟨n - 1 - i.val, by omega⟩ := by rfl

theorem val_unop_revMap_apply (n : ℕ) (i : Fin n) :
    ((revMap n).unop i).val = n - 1 - i.val := by rfl

/-- The canonical top-left corner shift map `\eta` of rank `p` in `\mathrm{Reg}(\mathcal{OCT}_n)`.
-/
def etaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  shiftOP p (n - p) 0 hp (by omega)

lemma etaMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    etaMap hp hpn = shiftOP p (n - p) 0 hp (by omega) := by rfl

/-- The canonical top-right corner idempotent `\delta` of rank `p` in
`\mathrm{Reg}(\mathcal{OCT}_n)`. -/
def deltaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  shiftOP p 0 0 hp (by omega)

lemma deltaMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn = shiftOP p 0 0 hp (by omega) := by rfl

/-- The canonical bottom-right corner shift map `\tau` of rank `p` in
`\mathrm{Reg}(\mathcal{OCT}_n)`. -/
def tauMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  shiftOP p 0 (n - p) hp (by omega)

lemma tauMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauMap hp hpn = shiftOP p 0 (n - p) hp (by omega) := by rfl

/-- The order-reversing counterpart `\eta^*` of rank `p` in `\mathrm{Reg}(\mathcal{ORCT}_n)`. -/
def etaStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  shiftOR p (n - p) 0 hp (by omega)

lemma etaStarMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    etaStarMap hp hpn = shiftOR p (n - p) 0 hp (by omega) := by rfl

/-- The order-reversing counterpart `\delta^*` of rank `p` in `\mathrm{Reg}(\mathcal{ORCT}_n)`.
-/
def deltaStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  shiftOR p 0 0 hp (by omega)

lemma deltaStarMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaStarMap hp hpn = shiftOR p 0 0 hp (by omega) := by rfl

/-- The order-reversing counterpart `\tau^*` of rank `p` in `\mathrm{Reg}(\mathcal{ORCT}_n)`. -/
def tauStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : (Function.End (Fin n))ᵐᵒᵖ :=
  shiftOR p 0 (n - p) hp (by omega)

lemma tauStarMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauStarMap hp hpn = shiftOR p 0 (n - p) hp (by omega) := by rfl

end CanonicalShiftMaps

end Papers.arxiv_2205_00438
