module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Veliz-Cuba, Vanessa Newsome-Slade,
   Elena S. Dimitrova, "A unified approach to reverse engineering and data selection for unique
   network identification", arXiv:2212.05348 (v2), https://arxiv.org/abs/2212.05348, DOI:
   https://doi.org/10.1137/22m1540570. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Relation
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2212_05348.MinSets

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi

/-!
# Diagonal Lower Bounds and Cylindrical Connectedness Uniqueness Theorems

Formalization of diagonals, corner points, lower bounds on unsigned and signed min-set counts,
coordinatewise sign-flip symmetries, cylinders, Hamming and cylindrical connectedness, and the
necessary and sufficient characterizations of min-set uniqueness from Sections 4.1–4.2 of
`arXiv:2212.05348v2` (`main.tex`).

## Main declarations

- **Diagonals, corner points, and lower bounds**: `HasDiagonalAt`, `HasDiagonal`,
  `HasDiagonalOfLengthAt`, `HasDiagonalOfLength`, `HasDiagonalOfLengthAt.exists_ne_mem`,
  `HasDiagonalOfLengthAt.hasDiagonalAt`, `hasDiagonal_iff_exists_hasDiagonalOfLength`,
  `IsCornerPoint`, `isCornerPoint_bool`, `le_ncard_minimal_hittingSets`, `flipCoords`,
  `swapSignCoord`, `isSignedMinSet_flipCoords_iff`, `signedMinSetsFlipEquiv`,
  `ncard_signedMinSets_ioDataOf_flipCoords`, `ncard_signedMinSets_ioDataOf_flipBool`,
  `exists_le_ncard_unsignedMinSets_of_hasDiagonalOfLength`,
  `exists_le_ncard_signedMinSets_of_hasDiagonalOfLengthAt_isCornerPoint`,
  `exists_le_ncard_signedMinSets_bool_of_hasDiagonalOfLength`.
- **Cylinders and Hamming/cylindrical connectedness**: `cylinderOf`, `IsCylinder`, `pairCylinder`,
  `isCylinder_cylinderOf`, `isCylinder_pairCylinder`, `isCylinder_univ`, `IsCylinder.inter`,
  `IsHammingConnected`, `reflTransGen_hammingStep_iff_exists_isChain`,
  `isHammingConnected_iff_exists_isChain`, `IsHammingConnected.insert_of_hammingDist_eq_one`,
  `IsCylindricallyConnected`, `IsCylindricallyConnected.isHammingConnected`.
- **Necessary and sufficient uniqueness characterizations**:
  `ncard_unsignedMinSets_ioDataOf_eq_one_iff`, `unsignedMinSet_unique_tfae`,
  `forall_existsUnique_isUnsignedMinSet_iff_isCylindricallyConnected`,
  `forall_ncard_unsignedMinSets_eq_one_iff_isCylindricallyConnected`,
  `signedMinSets_bool_subsingleton_tfae`,
  `forall_subsingleton_signedMinSets_bool_iff_isCylindricallyConnected`,
  `forall_ncard_signedMinSets_bool_le_one_iff_isCylindricallyConnected`,
  `IsCylindricallyConnected.existsUnique_isSignedMinSet_bool_of_isUnate`,
  `IsCylindricallyConnected.ncard_signedMinSets_bool_eq_one_of_isUnate`.

## Source correspondence

- Diagonals and unsigned diagonal lower bound (, `main.tex:586–605`):
  `HasDiagonalAt`, `HasDiagonal`, `HasDiagonalOfLengthAt`, `HasDiagonalOfLength`,
  `le_ncard_minimal_hittingSets`, `exists_le_ncard_unsignedMinSets_of_hasDiagonalOfLength`.
- Coordinatewise order-reversing change of variables and signed diagonal lower bounds
  (`main.tex:615–623`, , `main.tex:627–635`): `IsCornerPoint`,
  `isCornerPoint_bool`, `flipCoords`, `swapSignCoord`, `signedMinSetsFlipEquiv`,
  `ncard_signedMinSets_ioDataOf_flipCoords`,
  `exists_le_ncard_signedMinSets_bool_of_hasDiagonalOfLength`,
  `exists_le_ncard_signedMinSets_of_hasDiagonalOfLengthAt_isCornerPoint`.
- Cylinders and cylindrical connectedness (`main.tex:649–665`): `cylinderOf`, `IsCylinder`,
  `pairCylinder`, `IsHammingConnected`, `reflTransGen_hammingStep_iff_exists_isChain`,
  `IsCylindricallyConnected`.
- Unsigned uniqueness characterization (,
  `main.tex:701–737`): `unsignedMinSet_unique_tfae`,
  `forall_existsUnique_isUnsignedMinSet_iff_isCylindricallyConnected`,
  `forall_ncard_unsignedMinSets_eq_one_iff_isCylindricallyConnected`.
- Signed Boolean uniqueness characterization (,
  `main.tex:763–804`): `signedMinSets_bool_subsingleton_tfae`,
  `forall_subsingleton_signedMinSets_bool_iff_isCylindricallyConnected`,
  `IsCylindricallyConnected.existsUnique_isSignedMinSet_bool_of_isUnate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05348

section DiagonalsAndCornerPoints

/-- Point $p \in V$ forms a diagonal of $V$ if $V$ contains another point and every $q \in V$
distinct from $p$ differs from $p$ in at least two coordinates. -/
def HasDiagonalAt {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) (p : ι → α) : Prop :=
  p ∈ V ∧ (∃ q ∈ V, q ≠ p) ∧ ∀ q ∈ V, q ≠ p → 2 ≤ hammingDist p q

lemma hasDiagonalAt_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) (p : ι → α) :
    HasDiagonalAt V p ↔ p ∈ V ∧ (∃ q ∈ V, q ≠ p) ∧ ∀ q ∈ V, q ≠ p → 2 ≤ hammingDist p q :=
  Iff.rfl

@[simp, grind =]
lemma hasDiagonalAt_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {p : ι → α} :
    HasDiagonalAt V p ↔ p ∈ V ∧ (∃ q ∈ V, q ≠ p) ∧ ∀ q ∈ V, q ≠ p → 2 ≤ hammingDist p q :=
  Iff.rfl

/-- Input set $V$ has a diagonal if some $p \in V$ satisfies `HasDiagonalAt V p`. -/
def HasDiagonal {ι α : Type*} [Fintype ι] [DecidableEq α] (V : Set (ι → α)) : Prop :=
  ∃ p, HasDiagonalAt V p

lemma hasDiagonal_def {ι α : Type*} [Fintype ι] [DecidableEq α] (V : Set (ι → α)) :
    HasDiagonal V ↔ ∃ p, HasDiagonalAt V p := Iff.rfl

@[simp, grind =]
lemma hasDiagonal_iff {ι α : Type*} [Fintype ι] [DecidableEq α] {V : Set (ι → α)} :
    HasDiagonal V ↔ ∃ p, HasDiagonalAt V p := Iff.rfl

/-- Point $p \in V$ forms a diagonal of $V$ of length $l \ge 2$ if $l$ is the greatest lower bound
on the Hamming distance from $p$ to all other points of $V$. -/
def HasDiagonalOfLengthAt {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) (p : ι → α) (l : ℕ) : Prop :=
  p ∈ V ∧ 2 ≤ l ∧ IsGreatest {k : ℕ | ∀ q ∈ V, q ≠ p → k ≤ hammingDist p q} l

lemma hasDiagonalOfLengthAt_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) (p : ι → α) (l : ℕ) :
    HasDiagonalOfLengthAt V p l ↔
      p ∈ V ∧ 2 ≤ l ∧ IsGreatest {k : ℕ | ∀ q ∈ V, q ≠ p → k ≤ hammingDist p q} l :=
  Iff.rfl

@[simp, grind =]
lemma hasDiagonalOfLengthAt_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {p : ι → α} {l : ℕ} :
    HasDiagonalOfLengthAt V p l ↔
      p ∈ V ∧ 2 ≤ l ∧ IsGreatest {k : ℕ | ∀ q ∈ V, q ≠ p → k ≤ hammingDist p q} l :=
  Iff.rfl

/-- Input set $V$ has a diagonal of length $l$ if some $p \in V$ satisfies
`HasDiagonalOfLengthAt V p l`. -/
def HasDiagonalOfLength {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) (l : ℕ) : Prop :=
  ∃ p, HasDiagonalOfLengthAt V p l

lemma hasDiagonalOfLength_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) (l : ℕ) :
    HasDiagonalOfLength V l ↔ ∃ p, HasDiagonalOfLengthAt V p l := Iff.rfl

@[simp, grind =]
lemma hasDiagonalOfLength_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {l : ℕ} :
    HasDiagonalOfLength V l ↔ ∃ p, HasDiagonalOfLengthAt V p l := Iff.rfl

/-- If $p$ forms a diagonal of $V$ of length $l$, some $q \in V$ distinct from $p$ attains
$\mathrm{hammingDist}(p, q) = l$. -/
theorem HasDiagonalOfLengthAt.exists_ne_mem {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {p : ι → α} {l : ℕ} (h : HasDiagonalOfLengthAt V p l) :
    ∃ q ∈ V, q ≠ p ∧ hammingDist p q = l := by
  by_contra! hall
  have hmem : l + 1 ∈ {k : ℕ | ∀ q ∈ V, q ≠ p → k ≤ hammingDist p q} := fun q hq hne ↦
    Nat.succ_le_of_lt ((h.2.2.1 q hq hne).lt_of_ne (hall q hq hne).symm)
  exact Nat.not_succ_le_self l (h.2.2.2 hmem)

/-- A diagonal of length $l$ at $p$ is in particular a diagonal at $p$. -/
theorem HasDiagonalOfLengthAt.hasDiagonalAt {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {p : ι → α} {l : ℕ} (h : HasDiagonalOfLengthAt V p l) :
    HasDiagonalAt V p := by
  obtain ⟨q, hqV, hqp, _⟩ := h.exists_ne_mem
  exact ⟨h.1, ⟨q, hqV, hqp⟩, fun r hr hrp ↦ h.2.1.trans (h.2.2.1 r hr hrp)⟩

/-- Every diagonal at $p$ has a well-defined finite length $l \ge 2$. -/
theorem HasDiagonalAt.exists_hasDiagonalOfLengthAt {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {p : ι → α} (h : HasDiagonalAt V p) :
    ∃ l, HasDiagonalOfLengthAt V p l := by
  obtain ⟨hp, ⟨q₀, hq₀V, hq₀p⟩, h2⟩ := h
  let K : Set ℕ := {k : ℕ | ∀ q ∈ V, q ≠ p → k ≤ hammingDist p q}
  have hKfin : K.Finite := (Set.finite_Iic (hammingDist p q₀)).subset fun k hk ↦ hk q₀ hq₀V hq₀p
  have h2mem : 2 ∈ hKfin.toFinset := hKfin.mem_toFinset.mpr h2
  let l := hKfin.toFinset.max' ⟨2, h2mem⟩
  refine ⟨l, hp, Finset.le_max' _ 2 h2mem, hKfin.mem_toFinset.mp (Finset.max'_mem _ _), ?_⟩
  exact fun k hk ↦ Finset.le_max' _ k (hKfin.mem_toFinset.mpr hk)

/-- Input set $V$ has a diagonal if and only if it has a diagonal of some length $l$. -/
theorem hasDiagonal_iff_exists_hasDiagonalOfLength {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} :
    HasDiagonal V ↔ ∃ l, HasDiagonalOfLength V l :=
  ⟨fun ⟨_, hp⟩ ↦ let ⟨l, hl⟩ := hp.exists_hasDiagonalOfLengthAt; ⟨l, _, hl⟩,
   fun ⟨_, p, hp⟩ ↦ ⟨p, hp.hasDiagonalAt⟩⟩

/-- Point $p : \iota \to \alpha$ is a corner point of a bounded order $\alpha$ if every coordinate
of $p$ equals $\bot$ or $\top$. -/
def IsCornerPoint {ι α : Type*} [LE α] [BoundedOrder α] (p : ι → α) : Prop :=
  ∀ i : ι, p i = ⊥ ∨ p i = ⊤

lemma isCornerPoint_def {ι α : Type*} [LE α] [BoundedOrder α] (p : ι → α) :
    IsCornerPoint p ↔ ∀ i : ι, p i = ⊥ ∨ p i = ⊤ := Iff.rfl

@[simp, grind =]
lemma isCornerPoint_iff {ι α : Type*} [LE α] [BoundedOrder α] {p : ι → α} :
    IsCornerPoint p ↔ ∀ i : ι, p i = ⊥ ∨ p i = ⊤ := Iff.rfl

/-- Every point of the Boolean hypercube $\iota \to \mathrm{Bool}$ is a corner point. -/
theorem isCornerPoint_bool {ι : Type*} (p : ι → Bool) : IsCornerPoint p := fun i ↦ by
  cases p i
  · exact .inl rfl
  · exact .inr rfl

end DiagonalsAndCornerPoints

section HittingSetBoundsAndFlipSymmetry

private lemma exists_minimal_subset_finite {γ : Type*} [Finite γ] {P : Set γ → Prop}
    {Y : Set γ} (hY : P Y) : ∃ U ⊆ Y, Minimal P U := by
  obtain ⟨⟨U, _⟩, hUY, hPU, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun s : {s : Set γ // s.Finite} ↦ P s.1) ⟨Y, Y.toFinite⟩ hY
  exact ⟨U, hUY, hPU, fun Z hPZ hZU ↦ hmin (y := ⟨Z, Z.toFinite⟩) hPZ hZU⟩

/-- Over a finite index set $\iota$, if $\mathcal{F}$ is a nonempty family of subsets of $\iota$
each of cardinality at least $l$, then $\mathcal{F}$ has at least $l$ inclusion-minimal hitting
sets. -/
theorem le_ncard_minimal_hittingSets {ι : Type*} [Finite ι] {F : Set (Set ι)} {l : ℕ}
    (hF : F.Nonempty) (hcard : ∀ A ∈ F, l ≤ A.ncard) :
    l ≤ {H : Set ι | Minimal (fun Y : Set ι ↦ ∀ A ∈ F, (Y ∩ A).Nonempty) H}.ncard := by
  classical
  let M : Set (Set ι) := {H : Set ι | Minimal (fun Y : Set ι ↦ ∀ A ∈ F, (Y ∩ A).Nonempty) H}
  by_contra! hlt
  obtain ⟨A₀, hA₀⟩ := hF
  have hA₀pos : 0 < A₀.ncard := lt_of_lt_of_le (Nat.zero_le M.ncard |>.trans_lt hlt) (hcard A₀ hA₀)
  obtain ⟨a₀, _⟩ := (Set.ncard_pos A₀.toFinite).mp hA₀pos
  let pick : Set ι → ι := fun H ↦ if h : H.Nonempty then h.some else a₀
  let B : Set ι := pick '' M
  have hBM : B.ncard ≤ M.ncard := Set.ncard_image_le M.toFinite
  have hnotHit : ¬ ∀ A ∈ F, (Bᶜ ∩ A).Nonempty := fun hhit ↦ by
    obtain ⟨H, hHBc, hHM⟩ :=
      exists_minimal_subset_finite (P := fun Y : Set ι ↦ ∀ A ∈ F, (Y ∩ A).Nonempty) hhit
    have hHne : H.Nonempty := (hHM.prop A₀ hA₀).left
    have hpickH : pick H ∈ H := by simp only [pick, hHne, ↓reduceDIte]; exact hHne.some_mem
    exact hHBc hpickH ⟨H, hHM, rfl⟩
  push Not at hnotHit
  obtain ⟨A, hAF, hdisj⟩ := hnotHit
  have hAB : A ⊆ B := fun x hxA ↦ Classical.byContradiction fun hxB ↦
    Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxB, hxA⟩
  have hle : A.ncard ≤ B.ncard := Set.ncard_le_ncard hAB B.toFinite
  exact not_lt_of_ge ((hcard A hAF).trans (hle.trans hBM)) hlt

/-- Coordinatewise transformation applying `neg` on coordinates in $S$ and the identity outside
$S$. -/
def flipCoords {ι α : Type*} (neg : α → α) (S : Set ι) [DecidablePred (· ∈ S)]
    (x : ι → α) : ι → α :=
  fun i ↦ if i ∈ S then neg (x i) else x i

lemma flipCoords_def {ι α : Type*} (neg : α → α) (S : Set ι) [DecidablePred (· ∈ S)]
    (x : ι → α) : flipCoords neg S x = fun i ↦ if i ∈ S then neg (x i) else x i := rfl

@[simp, grind =]
lemma flipCoords_apply {ι α : Type*} (neg : α → α) (S : Set ι) [DecidablePred (· ∈ S)]
    (x : ι → α) (i : ι) : flipCoords neg S x i = if i ∈ S then neg (x i) else x i := rfl

/-- If `neg` is involutive, `flipCoords neg S` is involutive. -/
theorem flipCoords_involutive {ι α : Type*} {neg : α → α} (hinv : Function.Involutive neg)
    (S : Set ι) [DecidablePred (· ∈ S)] : Function.Involutive (flipCoords neg S) := fun x ↦ by
  ext i; by_cases hi : i ∈ S <;> simp [hi, hinv (x i)]

/-- Sign-swapping involution on $\iota \oplus \iota$ exchanging `Sum.inl i` and `Sum.inr i` for
$i \in S$ and fixing literals outside $S$. -/
def swapSignCoord {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] : ι ⊕ ι → ι ⊕ ι
  | Sum.inl i => if i ∈ S then Sum.inr i else Sum.inl i
  | Sum.inr i => if i ∈ S then Sum.inl i else Sum.inr i

@[simp, grind =]
lemma swapSignCoord_inl {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] (i : ι) :
    swapSignCoord S (Sum.inl i) = if i ∈ S then Sum.inr i else Sum.inl i := rfl

@[simp, grind =]
lemma swapSignCoord_inr {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] (i : ι) :
    swapSignCoord S (Sum.inr i) = if i ∈ S then Sum.inl i else Sum.inr i := rfl

/-- `swapSignCoord S` is involutive. -/
theorem swapSignCoord_involutive {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] :
    Function.Involutive (swapSignCoord S) := by
  rintro (i | i) <;> by_cases hi : i ∈ S <;> simp [hi]

/-- `Set.image (swapSignCoord S)` is involutive on signed literal sets. -/
theorem image_swapSignCoord_involutive {ι : Type*} (S : Set ι) [DecidablePred (· ∈ S)] :
    Function.Involutive (Set.image (swapSignCoord S)) := fun W ↦ by
  rw [← Set.image_comp, (swapSignCoord_involutive S).comp_self, Set.image_id]

private lemma mem_image_of_involutive {γ : Type*} {g : γ → γ} (hg : Function.Involutive g)
    {A : Set γ} {x : γ} : x ∈ g '' A ↔ g x ∈ A := by
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨g x, hx, hg x⟩⟩
  rw [← hyx, hg y]; exact hy

private lemma dependsOnCoord_comp_flipCoords {ι α β : Type*} {neg : α → α}
    (hinv : Function.Involutive neg) (S : Set ι) [DecidablePred (· ∈ S)]
    (f : (ι → α) → β) (i : ι) :
    DependsOnCoord (f ∘ flipCoords neg S) i ↔ DependsOnCoord f i := by
  simp only [dependsOnCoord_iff, Function.comp_apply]
  refine ⟨fun ⟨x, y, hxy, hne⟩ ↦ ⟨flipCoords neg S x, flipCoords neg S y, fun j hj ↦ ?_, hne⟩,
    fun ⟨x, y, hxy, hne⟩ ↦ ⟨flipCoords neg S x, flipCoords neg S y, fun j hj ↦ ?_, ?_⟩⟩
  · simp [hxy j hj]
  · simp [hxy j hj]
  · rwa [(flipCoords_involutive hinv S) x, (flipCoords_involutive hinv S) y]

private lemma isUnate_and_signedVarSupport_comp_flipCoords {ι α β : Type*}
    [Preorder α] [Preorder β] {neg : α → α} (hinv : Function.Involutive neg)
    (hanti : ∀ ⦃a b : α⦄, neg a ≤ neg b ↔ b ≤ a) (S : Set ι) [DecidablePred (· ∈ S)]
    (f : (ι → α) → β) :
    (IsUnate (f ∘ flipCoords neg S) ↔ IsUnate f) ∧
      signedVarSupport (f ∘ flipCoords neg S) = swapSignCoord S '' signedVarSupport f := by
  have hnd : ∀ i, IsCoordNondec (f ∘ flipCoords neg S) i ↔
      (if i ∈ S then IsCoordNoninc f i else IsCoordNondec f i) := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, isCoordNondec_iff, isCoordNoninc_iff, Function.comp_apply]
      refine ⟨fun h x y hxy hle ↦ ?_, fun h x y hxy hle ↦ ?_⟩
      · have hxy' : ∀ j, j ≠ i → flipCoords neg S y j = flipCoords neg S x j :=
          fun j hj ↦ by simp [(hxy j hj).symm]
        have hle' : flipCoords neg S y i ≤ flipCoords neg S x i := by
          simp only [flipCoords_apply, hi, ↓reduceIte]; exact hanti.mpr hle
        simpa [flipCoords_involutive hinv S x, flipCoords_involutive hinv S y] using h hxy' hle'
      · exact h (fun j hj ↦ by simp [(hxy j hj).symm])
          (by simp only [flipCoords_apply, hi, ↓reduceIte]; exact hanti.mpr hle)
    · simp only [hi, ↓reduceIte, isCoordNondec_iff, Function.comp_apply]
      refine ⟨fun h x y hxy hle ↦ ?_, fun h x y hxy hle ↦ ?_⟩
      · have hxy' : ∀ j, j ≠ i → flipCoords neg S x j = flipCoords neg S y j :=
          fun j hj ↦ by simp [hxy j hj]
        simpa [flipCoords_involutive hinv S x, flipCoords_involutive hinv S y] using
          h hxy' (by simpa [hi] using hle)
      · exact h (fun j hj ↦ by simp [hxy j hj]) (by simpa [hi] using hle)
  have hni : ∀ i, IsCoordNoninc (f ∘ flipCoords neg S) i ↔
      (if i ∈ S then IsCoordNondec f i else IsCoordNoninc f i) := fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, isCoordNoninc_iff, isCoordNondec_iff, Function.comp_apply]
      refine ⟨fun h x y hxy hle ↦ ?_, fun h x y hxy hle ↦ ?_⟩
      · have hxy' : ∀ j, j ≠ i → flipCoords neg S y j = flipCoords neg S x j :=
          fun j hj ↦ by simp [(hxy j hj).symm]
        have hle' : flipCoords neg S y i ≤ flipCoords neg S x i := by
          simp only [flipCoords_apply, hi, ↓reduceIte]; exact hanti.mpr hle
        simpa [flipCoords_involutive hinv S x, flipCoords_involutive hinv S y] using h hxy' hle'
      · exact h (fun j hj ↦ by simp [(hxy j hj).symm])
          (by simp only [flipCoords_apply, hi, ↓reduceIte]; exact hanti.mpr hle)
    · simp only [hi, ↓reduceIte, isCoordNoninc_iff, Function.comp_apply]
      refine ⟨fun h x y hxy hle ↦ ?_, fun h x y hxy hle ↦ ?_⟩
      · have hxy' : ∀ j, j ≠ i → flipCoords neg S x j = flipCoords neg S y j :=
          fun j hj ↦ by simp [hxy j hj]
        simpa [flipCoords_involutive hinv S x, flipCoords_involutive hinv S y] using
          h hxy' (by simpa [hi] using hle)
      · exact h (fun j hj ↦ by simp [hxy j hj]) (by simpa [hi] using hle)
  refine ⟨⟨fun hu i ↦ ?_, fun hu i ↦ ?_⟩, ?_⟩
  · have hi := hu i; rw [hnd i, hni i] at hi; by_cases hS : i ∈ S <;> simp_all [or_comm]
  · rw [hnd i, hni i]
    by_cases hS : i ∈ S
    · simp only [hS, ↓reduceIte]; exact (hu i).symm
    · simp only [hS, ↓reduceIte]; exact hu i
  · ext (i | i)
    · rw [mem_image_of_involutive (swapSignCoord_involutive S)]
      by_cases hi : i ∈ S <;>
        simp only [inl_mem_signedVarSupport_iff, inr_mem_signedVarSupport_iff,
          mem_posVarSupport_iff, mem_negVarSupport_iff, isActivator_iff, isInhibitor_iff,
          swapSignCoord_inl, hi, ↓reduceIte, hnd i, dependsOnCoord_comp_flipCoords hinv S f i]
    · rw [mem_image_of_involutive (swapSignCoord_involutive S)]
      by_cases hi : i ∈ S <;>
        simp only [inl_mem_signedVarSupport_iff, inr_mem_signedVarSupport_iff,
          mem_posVarSupport_iff, mem_negVarSupport_iff, isActivator_iff, isInhibitor_iff,
          swapSignCoord_inr, hi, ↓reduceIte, hni i, dependsOnCoord_comp_flipCoords hinv S f i]

private lemma isSignedFeasible_flipCoords_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {neg : α → α} (hinv : Function.Involutive neg) (hanti : ∀ ⦃a b : α⦄, neg a ≤ neg b ↔ b ≤ a)
    (S : Set ι) [DecidablePred (· ∈ S)] (V : Set (ι → α)) (T : (ι → α) → β)
    (W : Set (ι ⊕ ι)) :
    IsSignedFeasible (ioDataOf (flipCoords neg S '' V) (T ∘ flipCoords neg S))
      (swapSignCoord S '' W) ↔ IsSignedFeasible (ioDataOf V T) W := by
  have key : ∀ (V' : Set (ι → α)) (T' : (ι → α) → β) (W' : Set (ι ⊕ ι)),
      IsSignedFeasible (ioDataOf V' T') W' →
        IsSignedFeasible (ioDataOf (flipCoords neg S '' V') (T' ∘ flipCoords neg S))
          (swapSignCoord S '' W') := by
    rintro V' T' W' ⟨f, ⟨hunate, hfit⟩, hsub⟩
    obtain ⟨hunate', hsupp'⟩ :=
      isUnate_and_signedVarSupport_comp_flipCoords hinv hanti S f
    refine ⟨f ∘ flipCoords neg S, ⟨hunate'.mpr hunate, ?_⟩, hsupp' ▸ Set.image_mono hsub⟩
    rintro ⟨y, ty⟩ hp
    simp only [mem_ioDataOf_iff] at hp
    obtain ⟨⟨x, hxV, rfl⟩, rfl⟩ := hp
    simpa [Function.comp_apply, flipCoords_involutive hinv S x] using
      hfit (x, T' x) (mem_ioDataOf_iff.mpr ⟨hxV, rfl⟩)
  refine ⟨fun h ↦ ?_, key V T W⟩
  have h' := key (flipCoords neg S '' V) (T ∘ flipCoords neg S) (swapSignCoord S '' W) h
  rwa [← Set.image_comp, (flipCoords_involutive hinv S).comp_self, Set.image_id,
    Function.comp_assoc, (flipCoords_involutive hinv S).comp_self, Function.comp_id,
    image_swapSignCoord_involutive S W] at h'

/-- Under an involutive order-reversing coordinate map `neg` on $S \subseteq \iota$, $W$ is a
signed min-set of `(V, T)` iff `swapSignCoord S '' W` is a signed min-set of the flipped dataset. -/
theorem isSignedMinSet_flipCoords_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {neg : α → α} (hinv : Function.Involutive neg) (hanti : ∀ ⦃a b : α⦄, neg a ≤ neg b ↔ b ≤ a)
    (S : Set ι) [DecidablePred (· ∈ S)] {V : Set (ι → α)} {T : (ι → α) → β}
    {W : Set (ι ⊕ ι)} :
    IsSignedMinSet (ioDataOf (flipCoords neg S '' V) (T ∘ flipCoords neg S))
      (swapSignCoord S '' W) ↔ IsSignedMinSet (ioDataOf V T) W := by
  simp only [isSignedMinSet_iff, Minimal,
    isSignedFeasible_flipCoords_iff hinv hanti S V T W]
  refine ⟨fun ⟨hW, hmin⟩ ↦ ⟨hW, fun Z hZ hZW ↦ ?_⟩, fun ⟨hW, hmin⟩ ↦ ⟨hW, fun Z hZ hZW ↦ ?_⟩⟩
  · have hZ' : IsSignedFeasible (ioDataOf (flipCoords neg S '' V) (T ∘ flipCoords neg S))
        (swapSignCoord S '' Z) :=
      (isSignedFeasible_flipCoords_iff hinv hanti S V T Z).mpr hZ
    have hsub := hmin hZ' (Set.image_mono hZW)
    simpa [image_swapSignCoord_involutive S W, image_swapSignCoord_involutive S Z] using
      Set.image_mono (f := swapSignCoord S) hsub
  · have hZ' : IsSignedFeasible (ioDataOf V T) (swapSignCoord S '' Z) := by
      have := (isSignedFeasible_flipCoords_iff hinv hanti S V T (swapSignCoord S '' Z)).mp
      exact this (by rwa [image_swapSignCoord_involutive S Z])
    have hZW' : swapSignCoord S '' Z ⊆ W := by
      simpa [image_swapSignCoord_involutive S W] using Set.image_mono (f := swapSignCoord S) hZW
    simpa [image_swapSignCoord_involutive S Z] using
      Set.image_mono (f := swapSignCoord S) (hmin hZ' hZW')

/-- Explicit bijection between the signed min-sets of `(V, T)` and those of the coordinate-flipped
dataset `(flipCoords neg S '' V, T ∘ flipCoords neg S)` induced by `swapSignCoord S`. -/
def signedMinSetsFlipEquiv {ι α β : Type*} [Preorder α] [Preorder β]
    {neg : α → α} (hinv : Function.Involutive neg) (hanti : ∀ ⦃a b : α⦄, neg a ≤ neg b ↔ b ≤ a)
    (S : Set ι) [DecidablePred (· ∈ S)] (V : Set (ι → α)) (T : (ι → α) → β) :
    signedMinSets (ioDataOf V T) ≃
      signedMinSets (ioDataOf (flipCoords neg S '' V) (T ∘ flipCoords neg S)) where
  toFun W := ⟨swapSignCoord S '' W.1,
    (isSignedMinSet_flipCoords_iff hinv hanti S).mpr W.2⟩
  invFun W := ⟨swapSignCoord S '' W.1, by
    have hW : IsSignedMinSet (ioDataOf (flipCoords neg S '' V) (T ∘ flipCoords neg S)) W.1 := W.2
    rw [← image_swapSignCoord_involutive S W.1] at hW
    exact (isSignedMinSet_flipCoords_iff hinv hanti S).mp hW⟩
  left_inv W := Subtype.ext (image_swapSignCoord_involutive S W.1)
  right_inv W := Subtype.ext (image_swapSignCoord_involutive S W.1)

/-- Flipping coordinates in $S \subseteq \iota$ via an involutive order-reversing map preserves the
number of signed min-sets. -/
theorem ncard_signedMinSets_ioDataOf_flipCoords {ι α β : Type*} [Preorder α] [Preorder β]
    {neg : α → α} (hinv : Function.Involutive neg) (hanti : ∀ ⦃a b : α⦄, neg a ≤ neg b ↔ b ≤ a)
    (S : Set ι) [DecidablePred (· ∈ S)] (V : Set (ι → α)) (T : (ι → α) → β) :
    (signedMinSets (ioDataOf (flipCoords neg S '' V) (T ∘ flipCoords neg S))).ncard =
      (signedMinSets (ioDataOf V T)).ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr (signedMinSetsFlipEquiv hinv hanti S V T).symm

/-- Negating Boolean coordinates in $S \subseteq \iota$ via `Bool.not` preserves the number of
signed min-sets. -/
theorem ncard_signedMinSets_ioDataOf_flipBool {ι β : Type*} [Preorder β]
    (S : Set ι) [DecidablePred (· ∈ S)] (V : Set (ι → Bool)) (T : (ι → Bool) → β) :
    (signedMinSets (ioDataOf (flipCoords Bool.not S '' V) (T ∘ flipCoords Bool.not S))).ncard =
      (signedMinSets (ioDataOf V T)).ncard :=
  ncard_signedMinSets_ioDataOf_flipCoords (fun b ↦ Bool.not_not b)
    (fun a b ↦ by cases a <;> cases b <;> decide) S V T

private lemma ncard_setOf_ne_eq_hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (p q : ι → α) : {i : ι | p i ≠ q i}.ncard = hammingDist p q := by
  rw [hammingDist, ← Set.ncard_coe_finset]
  congr 1; ext i; simp

private lemma isUnsignedFeasible_indicator_iff {ι α β : Type*} [Finite ι] [Nontrivial β]
    {V S : Set (ι → α)} [DecidablePred (· ∈ S)] (hSV : S ⊆ V) {b₀ b₁ : β} (hb : b₀ ≠ b₁)
    (Y : Set ι) :
    IsUnsignedFeasible (ioDataOf V (fun s ↦ if s ∈ S then b₀ else b₁)) Y ↔
      ∀ s ∈ S, ∀ r ∈ V \ S, ∃ i ∈ Y, s i ≠ r i := by
  rw [isUnsignedFeasible_iff_hitting]
  refine ⟨fun h s hs r ⟨hrV, hrS⟩ ↦ ?_, fun h ⟨u, tu⟩ hu ⟨v, tv⟩ hv hne ↦ ?_⟩
  · exact h (s, b₀) (by simp [hSV hs, hs]) (r, b₁) (by simp [hrV, hrS]) hb
  · dsimp only at hu hv hne ⊢
    simp only [mem_ioDataOf_iff] at hu hv
    obtain ⟨huV, htu⟩ := hu
    obtain ⟨hvV, htv⟩ := hv
    rw [← htu, ← htv] at hne
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · simp [huS, hvS] at hne
    · exact h u huS v ⟨hvV, hvS⟩
    · obtain ⟨i, hiY, hvi⟩ := h v hvS u ⟨huV, huS⟩
      exact ⟨i, hiY, hvi.symm⟩
    · simp [huS, hvS] at hne

/-- If $V \subseteq (\iota \to \alpha)$ has a diagonal of length $l$, then for any nontrivial
output alphabet $\beta$ there exists $T : (\iota \to \alpha) \to \beta$ yielding at least $l$
unsigned min-sets. -/
theorem exists_le_ncard_unsignedMinSets_of_hasDiagonalOfLength {ι α β : Type*}
    [Fintype ι] [DecidableEq α] [Nontrivial β] {V : Set (ι → α)} {l : ℕ}
    (h : HasDiagonalOfLength V l) :
    ∃ T : (ι → α) → β, l ≤ (unsignedMinSets (ioDataOf V T)).ncard := by
  classical
  obtain ⟨p, hp⟩ := h
  obtain ⟨q₀, hq₀V, hq₀p, _⟩ := hp.exists_ne_mem
  obtain ⟨hpV, _, hmax⟩ := hp
  obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne β
  let T : (ι → α) → β := fun s ↦ if s ∈ ({p} : Set (ι → α)) then b₀ else b₁
  let F : Set (Set ι) := (fun q : ι → α ↦ {i : ι | p i ≠ q i}) '' (V \ {p})
  have hFne : F.Nonempty := ⟨{i : ι | p i ≠ q₀ i}, q₀, ⟨hq₀V, hq₀p⟩, rfl⟩
  have hFcard : ∀ A ∈ F, l ≤ A.ncard := by
    rintro _ ⟨q, ⟨hqV, hqp⟩, rfl⟩
    rw [ncard_setOf_ne_eq_hammingDist]
    exact hmax.1 q hqV hqp
  have hfeas : IsUnsignedFeasible (ioDataOf V T) = fun Y : Set ι ↦ ∀ A ∈ F, (Y ∩ A).Nonempty := by
    ext Y
    rw [isUnsignedFeasible_indicator_iff (Set.singleton_subset_iff.mpr hpV) hb Y]
    refine ⟨?_, ?_⟩
    · rintro h A ⟨q, hq, rfl⟩
      exact h p rfl q hq
    · intro h s hs q hq
      rw [Set.mem_singleton_iff.mp hs]
      exact h {i | p i ≠ q i} ⟨q, hq, rfl⟩
  refine ⟨T, ?_⟩
  rw [unsignedMinSets_def]
  simp_rw [isUnsignedMinSet_iff, hfeas]
  exact le_ncard_minimal_hittingSets hFne hFcard

private lemma bot_lt_top_of_nontrivial {α : Type*} [LinearOrder α] [BoundedOrder α]
    [Nontrivial α] : (⊥ : α) < ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact bot_le.lt_of_ne fun h ↦ hab (le_antisymm (le_top.trans (h.symm.le.trans bot_le))
    (le_top.trans (h.symm.le.trans bot_le)))

private lemma signedMinSets_pointIndicator_eq_image {ι α : Type*} [Fintype ι] [LinearOrder α]
    [BoundedOrder α] [Finite α] [Nontrivial α] {V : Set (ι → α)} {p : ι → α}
    (hpV : p ∈ V) (hcorner : IsCornerPoint p) :
    let T : (ι → α) → α := fun s ↦ if s ∈ ({p} : Set (ι → α)) then ⊥ else ⊤
    let lit : ι → ι ⊕ ι := fun i ↦ if p i = ⊥ then Sum.inl i else Sum.inr i
    signedMinSets (ioDataOf V T) = Set.image lit '' unsignedMinSets (ioDataOf V T) := by
  intro T lit
  have hbt : (⊥ : α) < ⊤ := bot_lt_top_of_nontrivial
  have hlit_left : Function.LeftInverse (Sum.elim id id) lit := fun i ↦ by
    dsimp only [lit]; split_ifs <;> rfl
  have hlit_inj : Function.Injective lit := hlit_left.injective
  have hlit_cf : ∀ U : Set ι, IsSignConflictFree (lit '' U) := by
    rintro U i ⟨⟨j, _, hj⟩, ⟨k, _, hk⟩⟩
    have hji : j = i := (hlit_left j).symm.trans (congrArg (Sum.elim id id) hj)
    have hki : k = i := (hlit_left k).symm.trans (congrArg (Sum.elim id id) hk)
    subst hji; subst hki
    nomatch hj.symm.trans hk
  have hlit_ord : ∀ (s : ι → α) (W : Set (ι ⊕ ι)) (i : ι),
      ((Sum.inl i ∈ W ∧ p i < s i) ∨ (Sum.inr i ∈ W ∧ s i < p i)) ↔
        (lit i ∈ W ∧ p i ≠ s i) := fun s W i ↦ by
    rcases hcorner i with hpi | hpi
    · have hnlt : ¬ s i < p i := by rw [hpi]; exact not_lt_bot
      have hlt_iff : p i < s i ↔ p i ≠ s i := by
        rw [hpi]; exact ⟨ne_of_lt, fun hne ↦ bot_le.lt_of_ne hne⟩
      have hlit_i : lit i = Sum.inl i := by simp [lit, hpi]
      rw [hlit_i]
      exact ⟨fun h ↦ h.elim (fun ⟨hW, hlt⟩ ↦ ⟨hW, hlt_iff.mp hlt⟩)
          (fun ⟨_, hlt⟩ ↦ absurd hlt hnlt),
        fun ⟨hW, hne⟩ ↦ .inl ⟨hW, hlt_iff.mpr hne⟩⟩
    · have hne_bot : p i ≠ ⊥ := by rw [hpi]; exact hbt.ne'
      have hnlt : ¬ p i < s i := by rw [hpi]; exact not_top_lt
      have hlt_iff : s i < p i ↔ p i ≠ s i := by
        rw [hpi]; exact ⟨fun h ↦ h.ne', fun hne ↦ le_top.lt_of_ne hne.symm⟩
      have hlit_i : lit i = Sum.inr i := by simp [lit, hne_bot]
      rw [hlit_i]
      exact ⟨fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ absurd hlt hnlt)
          (fun ⟨hW, hlt⟩ ↦ ⟨hW, hlt_iff.mp hlt⟩),
        fun ⟨hW, hne⟩ ↦ .inr ⟨hW, hlt_iff.mpr hne⟩⟩
  have hfeas_iff : ∀ {W : Set (ι ⊕ ι)}, IsSignConflictFree W →
      (IsSignedFeasible (ioDataOf V T) W ↔ IsUnsignedFeasible (ioDataOf V T) (lit ⁻¹' W)) := by
    intro W hWcf
    rw [hWcf.isSignedFeasible_iff_hitting,
      isUnsignedFeasible_indicator_iff (Set.singleton_subset_iff.mpr hpV) hbt.ne (lit ⁻¹' W)]
    refine ⟨fun h s hs r ⟨hrV, hrp⟩ ↦ ?_, fun h ⟨u, tu⟩ hu ⟨v, tv⟩ hv hlt ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hs]
      simp only [Set.mem_singleton_iff] at hrp
      obtain ⟨i, hi⟩ := h (p, ⊥) (by simp [T, hpV]) (r, ⊤) (by simp [T, hrV, hrp]) hbt
      exact ⟨i, ((hlit_ord r W i).mp hi).1, ((hlit_ord r W i).mp hi).2⟩
    · simp only [mem_ioDataOf_iff] at hu hv
      obtain ⟨huV, rfl⟩ := hu
      obtain ⟨hvV, rfl⟩ := hv
      by_cases hup : u = p <;> by_cases hvp : v = p
      · simp [T, hup, hvp] at hlt
      · subst hup
        obtain ⟨i, hiW, hne⟩ := h u rfl v ⟨hvV, hvp⟩
        exact ⟨i, (hlit_ord v W i).mpr ⟨hiW, hne⟩⟩
      · simp [T, hup, hvp] at hlt
      · simp [T, hup, hvp] at hlt
  ext W
  simp only [mem_signedMinSets_iff, isSignedMinSet_iff, Set.mem_image, mem_unsignedMinSets_iff,
    isUnsignedMinSet_iff]
  refine ⟨fun hW ↦ ?_, fun ⟨U, hU, hUW⟩ ↦ ?_⟩
  · have hWcf : IsSignConflictFree W := IsSignedMinSet.isSignConflictFree hW
    let U : Set ι := lit ⁻¹' W
    have hUfeas : IsUnsignedFeasible (ioDataOf V T) U := (hfeas_iff hWcf).mp hW.prop
    have himg_feas : IsSignedFeasible (ioDataOf V T) (lit '' U) :=
      (hfeas_iff (hlit_cf U)).mpr (by rwa [Set.preimage_image_eq U hlit_inj])
    have hWeq : lit '' U = W :=
      (hW.eq_of_superset himg_feas (Set.image_preimage_subset lit W)).symm
    refine ⟨U, ⟨hUfeas, fun Z hZ hZU ↦ ?_⟩, hWeq⟩
    have hZimg : IsSignedFeasible (ioDataOf V T) (lit '' Z) :=
      (hfeas_iff (hlit_cf Z)).mpr (by rwa [Set.preimage_image_eq Z hlit_inj])
    have hsub := hW.2 hZimg (hWeq ▸ Set.image_mono hZU)
    have hsub' : lit '' U ⊆ lit '' Z := hWeq.trans_subset hsub
    rwa [Set.image_subset_image_iff hlit_inj] at hsub'
  · subst hUW
    refine ⟨(hfeas_iff (hlit_cf U)).mpr (by rw [Set.preimage_image_eq U hlit_inj]; exact hU.prop),
      fun Z hZ hZU ↦ ?_⟩
    have hZcf : IsSignConflictFree Z := (hlit_cf U).mono hZU
    have hZpre : IsUnsignedFeasible (ioDataOf V T) (lit ⁻¹' Z) := (hfeas_iff hZcf).mp hZ
    have hZU' : lit ⁻¹' Z ⊆ U := by
      rw [← Set.preimage_image_eq U hlit_inj]
      exact Set.preimage_mono hZU
    exact (Set.image_mono (hU.2 hZpre hZU')).trans (Set.image_preimage_subset lit Z)

/-- Over a finite nontrivial bounded linear order $\alpha$, if $V \subseteq (\iota \to \alpha)$ has
a diagonal of length $l$ at a corner point $p$, then there exists
$T : (\iota \to \alpha) \to \alpha$ yielding at least $l$ signed min-sets. -/
theorem exists_le_ncard_signedMinSets_of_hasDiagonalOfLengthAt_isCornerPoint {ι α : Type*}
    [Fintype ι] [LinearOrder α] [BoundedOrder α] [Finite α] [Nontrivial α]
    {V : Set (ι → α)} {p : ι → α} {l : ℕ}
    (hdiag : HasDiagonalOfLengthAt V p l) (hcorner : IsCornerPoint p) :
    ∃ T : (ι → α) → α, l ≤ (signedMinSets (ioDataOf V T)).ncard := by
  let T : (ι → α) → α := fun s ↦ if s ∈ ({p} : Set (ι → α)) then ⊥ else ⊤
  let lit : ι → ι ⊕ ι := fun i ↦ if p i = ⊥ then Sum.inl i else Sum.inr i
  have hlit_left : Function.LeftInverse (Sum.elim id id) lit := fun i ↦ by
    dsimp only [lit]; split_ifs <;> rfl
  have hlit_inj : Function.Injective lit := hlit_left.injective
  have heq := signedMinSets_pointIndicator_eq_image hdiag.1 hcorner
  have hcard : (signedMinSets (ioDataOf V T)).ncard = (unsignedMinSets (ioDataOf V T)).ncard := by
    rw [heq, Set.ncard_image_of_injective _ (Set.image_injective.mpr hlit_inj)]
  obtain ⟨q₀, hq₀V, hq₀p, _⟩ := hdiag.exists_ne_mem
  have hbt : (⊥ : α) < ⊤ := bot_lt_top_of_nontrivial
  let F : Set (Set ι) := (fun q : ι → α ↦ {i : ι | p i ≠ q i}) '' (V \ {p})
  have hFne : F.Nonempty := ⟨{i : ι | p i ≠ q₀ i}, q₀, ⟨hq₀V, hq₀p⟩, rfl⟩
  have hFcard : ∀ A ∈ F, l ≤ A.ncard := by
    rintro _ ⟨q, ⟨hqV, hqp⟩, rfl⟩
    rw [ncard_setOf_ne_eq_hammingDist]
    exact hdiag.2.2.1 q hqV hqp
  have hfeas : IsUnsignedFeasible (ioDataOf V T) = fun Y : Set ι ↦ ∀ A ∈ F, (Y ∩ A).Nonempty := by
    ext Y
    rw [isUnsignedFeasible_indicator_iff (Set.singleton_subset_iff.mpr hdiag.1) hbt.ne Y]
    refine ⟨?_, ?_⟩
    · rintro h A ⟨q, hq, rfl⟩
      exact h p rfl q hq
    · intro h s hs q hq
      rw [Set.mem_singleton_iff.mp hs]
      exact h {i | p i ≠ q i} ⟨q, hq, rfl⟩
  refine ⟨T, ?_⟩
  rw [hcard, unsignedMinSets_def]
  simp_rw [isUnsignedMinSet_iff, hfeas]
  exact le_ncard_minimal_hittingSets hFne hFcard

/-- If a Boolean input set $V \subseteq (\iota \to \mathrm{Bool})$ has a diagonal of length $l$,
then there exists $T : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ yielding at least $l$ signed
min-sets. -/
theorem exists_le_ncard_signedMinSets_bool_of_hasDiagonalOfLength {ι : Type*} [Fintype ι]
    {V : Set (ι → Bool)} {l : ℕ} (h : HasDiagonalOfLength V l) :
    ∃ T : (ι → Bool) → Bool, l ≤ (signedMinSets (ioDataOf V T)).ncard := by
  obtain ⟨p, hp⟩ := h
  exact exists_le_ncard_signedMinSets_of_hasDiagonalOfLengthAt_isCornerPoint hp
    (isCornerPoint_bool p)

end HittingSetBoundsAndFlipSymmetry

section CylindersAndHammingConnectedness

/-- The cylinder $\{s : \iota \to \alpha \mid \forall i \in N,\, s(i) = u(i)\}$ fixing coordinates
in $N$ to agree with $u$. -/
def cylinderOf {ι α : Type*} (N : Set ι) (u : ι → α) : Set (ι → α) :=
  {s | ∀ i ∈ N, s i = u i}

lemma cylinderOf_def {ι α : Type*} (N : Set ι) (u : ι → α) :
    cylinderOf N u = {s | ∀ i ∈ N, s i = u i} := rfl

@[simp, grind =]
lemma mem_cylinderOf_iff {ι α : Type*} {N : Set ι} {u s : ι → α} :
    s ∈ cylinderOf N u ↔ ∀ i ∈ N, s i = u i := Iff.rfl

/-- Subset $C \subseteq (\iota \to \alpha)$ is a cylinder if $C = \mathrm{cylinderOf}(N, u)$ for
some $N \subseteq \iota$ and $u : \iota \to \alpha$. -/
def IsCylinder {ι α : Type*} (C : Set (ι → α)) : Prop :=
  ∃ (N : Set ι) (u : ι → α), C = cylinderOf N u

lemma isCylinder_def {ι α : Type*} (C : Set (ι → α)) :
    IsCylinder C ↔ ∃ (N : Set ι) (u : ι → α), C = cylinderOf N u := Iff.rfl

@[simp, grind =]
lemma isCylinder_iff {ι α : Type*} {C : Set (ι → α)} :
    IsCylinder C ↔ ∃ (N : Set ι) (u : ι → α), C = cylinderOf N u := Iff.rfl

/-- Every cylinder is nonempty. -/
theorem IsCylinder.nonempty {ι α : Type*} {C : Set (ι → α)} (hC : IsCylinder C) : C.Nonempty := by
  obtain ⟨N, u, rfl⟩ := hC
  exact ⟨u, fun _ _ ↦ rfl⟩

/-- The smallest cylinder $\mathcal{C}(p, q) = \{s \mid \forall i,\, p(i) = q(i) \to s(i) = p(i)\}$
containing both $p$ and $q$. -/
def pairCylinder {ι α : Type*} (p q : ι → α) : Set (ι → α) :=
  {s | ∀ i, p i = q i → s i = p i}

lemma pairCylinder_def {ι α : Type*} (p q : ι → α) :
    pairCylinder p q = {s | ∀ i, p i = q i → s i = p i} := rfl

@[simp, grind =]
lemma mem_pairCylinder_iff {ι α : Type*} {p q s : ι → α} :
    s ∈ pairCylinder p q ↔ ∀ i, p i = q i → s i = p i := Iff.rfl

/-- Endpoint $p$ belongs to `pairCylinder p q`. -/
theorem mem_pairCylinder_self_left {ι α : Type*} (p q : ι → α) : p ∈ pairCylinder p q :=
  fun _ _ ↦ rfl

/-- Endpoint $q$ belongs to `pairCylinder p q`. -/
theorem mem_pairCylinder_self_right {ι α : Type*} (p q : ι → α) : q ∈ pairCylinder p q :=
  fun _ hpq ↦ hpq.symm

/-- `pairCylinder p q` is symmetric in $p$ and $q$. -/
theorem pairCylinder_comm {ι α : Type*} (p q : ι → α) :
    pairCylinder p q = pairCylinder q p := by
  ext s; simp only [mem_pairCylinder_iff]
  exact ⟨fun h i hqp ↦ (h i hqp.symm).trans hqp.symm, fun h i hpq ↦ (h i hpq.symm).trans hpq.symm⟩

/-- Every `cylinderOf N u` is a cylinder. -/
theorem isCylinder_cylinderOf {ι α : Type*} (N : Set ι) (u : ι → α) :
    IsCylinder (cylinderOf N u) :=
  ⟨N, u, rfl⟩

/-- Every `pairCylinder p q` is a cylinder. -/
theorem isCylinder_pairCylinder {ι α : Type*} (p q : ι → α) :
    IsCylinder (pairCylinder p q) :=
  ⟨{i | p i = q i}, p, rfl⟩

/-- Over a nonempty state alphabet $\alpha$, the full hypercube `Set.univ` is a cylinder. -/
theorem isCylinder_univ {ι α : Type*} [Nonempty α] : IsCylinder (Set.univ : Set (ι → α)) :=
  ⟨∅, fun _ ↦ Classical.arbitrary α, by ext; simp⟩

/-- Any nonempty intersection of two cylinders is a cylinder. -/
theorem IsCylinder.inter {ι α : Type*} {C₁ C₂ : Set (ι → α)}
    (h₁ : IsCylinder C₁) (h₂ : IsCylinder C₂) (hne : (C₁ ∩ C₂).Nonempty) :
    IsCylinder (C₁ ∩ C₂) := by
  obtain ⟨N₁, u₁, rfl⟩ := h₁
  obtain ⟨N₂, u₂, rfl⟩ := h₂
  obtain ⟨w, hw₁, hw₂⟩ := hne
  refine ⟨N₁ ∪ N₂, w, ?_⟩
  ext s
  simp only [Set.mem_inter_iff, mem_cylinderOf_iff, Set.mem_union]
  exact ⟨fun ⟨hs₁, hs₂⟩ i hi ↦ hi.elim (fun h ↦ (hs₁ i h).trans (hw₁ i h).symm)
    (fun h ↦ (hs₂ i h).trans (hw₂ i h).symm),
    fun hs ↦ ⟨fun i hi ↦ (hs i (.inl hi)).trans (hw₁ i hi),
      fun i hi ↦ (hs i (.inr hi)).trans (hw₂ i hi)⟩⟩

/-- Subset $S \subseteq (\iota \to \alpha)$ is Hamming-connected if any two points of $S$ are
connected by a sequence of Hamming-distance-$1$ steps inside $S$. -/
def IsHammingConnected {ι α : Type*} [Fintype ι] [DecidableEq α] (S : Set (ι → α)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S,
    Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) p q

lemma isHammingConnected_def {ι α : Type*} [Fintype ι] [DecidableEq α] (S : Set (ι → α)) :
    IsHammingConnected S ↔ ∀ p ∈ S, ∀ q ∈ S,
      Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) p q :=
  Iff.rfl

@[simp, grind =]
lemma isHammingConnected_iff {ι α : Type*} [Fintype ι] [DecidableEq α] {S : Set (ι → α)} :
    IsHammingConnected S ↔ ∀ p ∈ S, ∀ q ∈ S,
      Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) p q :=
  Iff.rfl

/-- For $p \in S$, $q$ is reachable from $p$ by Hamming-distance-$1$ steps in $S$ iff there exists
a list $l$ of vertices in $S$ forming a Hamming-distance-$1$ chain from $p$ to $q$. -/
theorem reflTransGen_hammingStep_iff_exists_isChain {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S : Set (ι → α)} {p q : ι → α} (hp : p ∈ S) :
    Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) p q ↔
      ∃ l : List (ι → α), (∀ s ∈ l, s ∈ S) ∧
        (p :: l).IsChain (fun u v ↦ hammingDist u v = 1) ∧
        (p :: l).getLast (List.cons_ne_nil p l) = q := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hlS, hchain, hlast⟩ ↦ ?_⟩
  · obtain ⟨l, hchain, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen h
    refine ⟨l, List.IsChain.cons_induction (· ∈ S) l hchain (fun _ _ hr _ ↦ hr.2.1) hp,
      hchain.imp (fun _ _ hr ↦ hr.2.2), hlast⟩
  · have hall : ∀ s ∈ p :: l, s ∈ S := List.forall_mem_cons.mpr ⟨hp, hlS⟩
    have hchain' : (p :: l).IsChain (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) :=
      hchain.imp_of_mem_imp fun u v hu hv hd ↦ ⟨hall u hu, hall v hv, hd⟩
    exact List.relationReflTransGen_of_exists_isChain_cons l hchain' hlast

/-- Sequence characterization of `IsHammingConnected` via explicit Hamming-distance-$1$ walks in
$S$. -/
theorem isHammingConnected_iff_exists_isChain {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S : Set (ι → α)} :
    IsHammingConnected S ↔ ∀ p ∈ S, ∀ q ∈ S,
      ∃ l : List (ι → α), (∀ s ∈ l, s ∈ S) ∧
        (p :: l).IsChain (fun u v ↦ hammingDist u v = 1) ∧
        (p :: l).getLast (List.cons_ne_nil p l) = q :=
  ⟨fun h p hp q hq ↦ (reflTransGen_hammingStep_iff_exists_isChain hp).mp (h p hp q hq),
   fun h p hp q hq ↦ (reflTransGen_hammingStep_iff_exists_isChain hp).mpr (h p hp q hq)⟩

/-- The empty set is Hamming-connected. -/
theorem isHammingConnected_empty {ι α : Type*} [Fintype ι] [DecidableEq α] :
    IsHammingConnected (∅ : Set (ι → α)) :=
  fun _ hp ↦ False.elim hp

/-- Every singleton set is Hamming-connected. -/
theorem isHammingConnected_singleton {ι α : Type*} [Fintype ι] [DecidableEq α] (p : ι → α) :
    IsHammingConnected ({p} : Set (ι → α)) := by
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy; exact .refl

private lemma reflTransGen_mono_rel {γ : Type*} {r r' : γ → γ → Prop}
    (h : ∀ u v, r u v → r' u v) {a b : γ} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r' a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (h _ _ hxy)

private lemma reflTransGen_hammingStep_symm {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S : Set (ι → α)} {p q : ι → α}
    (h : Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) p q) :
    Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) q p := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head
      ⟨hbc.2.1, hbc.1, by rw [hammingDist_comm]; exact hbc.2.2⟩ ih

/-- Adjoining a point $r$ at Hamming distance $1$ from some $s \in S$ preserves Hamming
connectedness. -/
theorem IsHammingConnected.insert_of_hammingDist_eq_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S : Set (ι → α)} {s r : ι → α} (hS : IsHammingConnected S) (hs : s ∈ S)
    (hd : hammingDist s r = 1) : IsHammingConnected (insert r S) := by
  have hrs : Relation.ReflTransGen
      (fun u v ↦ u ∈ insert r S ∧ v ∈ insert r S ∧ hammingDist u v = 1) r s :=
    .single ⟨Set.mem_insert r S, Set.mem_insert_of_mem r hs, by rw [hammingDist_comm]; exact hd⟩
  have hrx : ∀ x ∈ insert r S, Relation.ReflTransGen
      (fun u v ↦ u ∈ insert r S ∧ v ∈ insert r S ∧ hammingDist u v = 1) r x := by
    rintro x (rfl | hx)
    · exact .refl
    · exact hrs.trans (reflTransGen_mono_rel
        (fun _ _ h ↦ ⟨Set.mem_insert_of_mem r h.1, Set.mem_insert_of_mem r h.2.1, h.2.2⟩)
        (hS s hs x hx))
  exact fun u hu v hv ↦ (reflTransGen_hammingStep_symm (hrx u hu)).trans (hrx v hv)

/-- Input set $V \subseteq (\iota \to \alpha)$ is cylindrically connected if $C \cap V$ is
Hamming-connected for every cylinder $C$. -/
def IsCylindricallyConnected {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) : Prop :=
  ∀ C, IsCylinder C → IsHammingConnected (C ∩ V)

lemma isCylindricallyConnected_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (V : Set (ι → α)) :
    IsCylindricallyConnected V ↔ ∀ C, IsCylinder C → IsHammingConnected (C ∩ V) :=
  Iff.rfl

@[simp, grind =]
lemma isCylindricallyConnected_iff {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} :
    IsCylindricallyConnected V ↔ ∀ C, IsCylinder C → IsHammingConnected (C ∩ V) :=
  Iff.rfl

/-- Every cylindrically connected set is Hamming-connected. -/
theorem IsCylindricallyConnected.isHammingConnected {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} (hV : IsCylindricallyConnected V) : IsHammingConnected V := by
  intro p hp q hq
  have hC : IsCylinder (Set.univ : Set (ι → α)) := ⟨∅, p, by ext; simp⟩
  exact reflTransGen_mono_rel (fun _ _ h ↦ ⟨h.1.2, h.2.1.2, h.2.2⟩)
    (hV Set.univ hC p ⟨trivial, hp⟩ q ⟨trivial, hq⟩)

end CylindersAndHammingConnectedness

section UniquenessTheorems

/-- Dataset `ioDataOf V T` has cardinality-$1$ `unsignedMinSets` iff it has a unique unsigned
min-set. -/
theorem ncard_unsignedMinSets_ioDataOf_eq_one_iff {ι α β : Type*}
    {V : Set (ι → α)} {T : (ι → α) → β} :
    (unsignedMinSets (ioDataOf V T)).ncard = 1 ↔ ∃! U, IsUnsignedMinSet (ioDataOf V T) U := by
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U, ?_, fun U' hU' ↦ ?_⟩, fun ⟨U, hU, huniq⟩ ↦ ⟨U, ?_⟩⟩
  · exact Set.ext_iff.mp hU U |>.mpr rfl
  · exact Set.ext_iff.mp hU U' |>.mp hU'
  · ext U'; exact ⟨fun h ↦ huniq U' h, fun h ↦ h.symm ▸ hU⟩

private lemma eq_of_hammingDist_eq_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {u v : ι → α} (hd : hammingDist u v = 1) {i j : ι} (hi : u i ≠ v i) (hj : u j ≠ v j) :
    i = j := by
  classical
  by_contra hij
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter (fun k ↦ u k ≠ v k) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [hi, hj]
  have hle : 2 ≤ hammingDist u v := by
    rw [hammingDist]; simpa [Finset.card_pair hij] using Finset.card_le_card hsub
  omega

private lemma hammingDist_eq_one_of_iff_eq {ι α : Type*} [Fintype ι] [DecidableEq α]
    {u v : ι → α} {i₀ : ι} (h : ∀ j, u j ≠ v j ↔ j = i₀) : hammingDist u v = 1 := by
  classical
  rw [hammingDist]
  have hfilt : Finset.univ.filter (fun j ↦ u j ≠ v j) = {i₀} := by
    ext j; simp [h j]
  rw [hfilt, Finset.card_singleton]

private lemma exists_univariate_cut_of_subsingleton {ι α : Type*} [Finite ι]
    {V S : Set (ι → α)}
    (hsub : {U : Set ι | Minimal (fun Y : Set ι ↦ ∀ s ∈ S, ∀ r ∈ V \ S, ∃ i ∈ Y, s i ≠ r i) U}
      |>.Subsingleton)
    {p q : ι → α} (hp : p ∈ S) (hq : q ∈ V \ S) :
    ∃ i₀ : ι, p i₀ ≠ q i₀ ∧ ∃ s ∈ S, ∃ r ∈ V \ S, ∀ j, s j ≠ r j ↔ j = i₀ := by
  let P : Set ι → Prop := fun Y ↦ ∀ s ∈ S, ∀ r ∈ V \ S, ∃ i ∈ Y, s i ≠ r i
  let U₁ : Set ι := {i : ι | ∃ s ∈ S, ∃ r ∈ V \ S, ∀ j, s j ≠ r j ↔ j = i}
  by_contra hall
  let Bad : Set ι → Prop := fun Z ↦
    (∃ p₁ ∈ S, ∃ q₁ ∈ V \ S, Z = {j : ι | p₁ j ≠ q₁ j}) ∧ Disjoint Z U₁
  have hBad_pq : Bad {j : ι | p j ≠ q j} :=
    ⟨⟨p, hp, q, hq, rfl⟩, Set.disjoint_left.mpr fun i hi ⟨s, hs, r, hr, hiff⟩ ↦
      hall ⟨i, hi, s, hs, r, hr, hiff⟩⟩
  obtain ⟨Z₀, _, ⟨⟨p₁, hp₁, q₁, hq₁, hZ₀eq⟩, hdisj⟩, hZ₀min⟩ :=
    exists_minimal_subset_finite (P := Bad) hBad_pq
  have hp₁q₁ : p₁ ≠ q₁ := fun heq ↦ hq₁.2 (heq ▸ hp₁)
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, p₁ a₁ ≠ q₁ a₁ := Function.ne_iff.mp hp₁q₁
  have ha₁Z : a₁ ∈ Z₀ := hZ₀eq ▸ ha₁
  have hex₂ : ∃ a₂ ∈ Z₀, a₂ ≠ a₁ := by
    by_contra! huniq
    have ha₁U : a₁ ∈ U₁ := ⟨p₁, hp₁, q₁, hq₁, fun j ↦
      ⟨fun hj ↦ huniq j (hZ₀eq ▸ hj), fun hja ↦ hja ▸ ha₁⟩⟩
    exact Set.disjoint_left.mp hdisj ha₁Z ha₁U
  obtain ⟨a₂, ha₂Z, ha₂₁⟩ := hex₂
  have hP_compl : ∀ a ∈ Z₀, P (Z₀ᶜ ∪ {a}) := fun a haZ s hs r hr ↦ by
    by_contra! hno
    let W : Set ι := {j : ι | s j ≠ r j}
    have hWZ : W ⊆ Z₀ := fun j hj ↦ by
      by_contra hjZ; exact hj (hno j (.inl hjZ))
    have haW : a ∉ W := fun ha ↦ ha (hno a (.inr rfl))
    have hBadW : Bad W := ⟨⟨s, hs, r, hr, rfl⟩, hdisj.mono_left hWZ⟩
    have hZW : Z₀ ⊆ W := hZ₀min hBadW hWZ
    exact haW (hZW haZ)
  obtain ⟨M₁, hM₁sub, hM₁min⟩ := exists_minimal_subset_finite (P := P) (hP_compl a₁ ha₁Z)
  obtain ⟨M₂, hM₂sub, hM₂min⟩ := exists_minimal_subset_finite (P := P) (hP_compl a₂ ha₂Z)
  have ha₁M₁ : a₁ ∈ M₁ := by
    obtain ⟨j, hjM₁, hjpq⟩ := hM₁min.prop p₁ hp₁ q₁ hq₁
    rcases hM₁sub hjM₁ with hjZ | rfl
    · exact False.elim (hjZ (hZ₀eq ▸ hjpq))
    · exact hjM₁
  have ha₁M₂ : a₁ ∉ M₂ := fun ha₁m ↦ by
    rcases hM₂sub ha₁m with hjZ | hja₂
    · exact hjZ ha₁Z
    · exact ha₂₁ (Set.mem_singleton_iff.mp hja₂).symm
  have hMeq : M₁ = M₂ := hsub hM₁min hM₂min
  exact ha₁M₂ (hMeq ▸ ha₁M₁)

private lemma isCylindricallyConnected_of_step {ι α : Type*} [Fintype ι] [DecidableEq α]
    [Finite α] {V : Set (ι → α)}
    (hstep : ∀ C, IsCylinder C → ∀ S, S ⊂ C ∩ V → IsHammingConnected S →
      ∃ S', S ⊂ S' ∧ S' ⊆ C ∩ V ∧ IsHammingConnected S') :
    IsCylindricallyConnected V := by
  intro C hC
  rcases (C ∩ V).eq_empty_or_nonempty with hempty | ⟨p₀, hp₀⟩
  · rw [hempty]; exact isHammingConnected_empty
  · suffices ∀ n : ℕ, ∀ S : Set (ι → α), S ⊆ C ∩ V → IsHammingConnected S →
        ((C ∩ V) \ S).ncard ≤ n → IsHammingConnected (C ∩ V) from
      this ((C ∩ V) \ {p₀}).ncard {p₀} (Set.singleton_subset_iff.mpr hp₀)
        (isHammingConnected_singleton p₀) le_rfl
    intro n
    induction n with
    | zero =>
      intro S hSV hS hle
      have hdiff : (C ∩ V) \ S = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hle)
      have heq : S = C ∩ V := Set.Subset.antisymm hSV (Set.sdiff_eq_empty.mp hdiff)
      exact heq ▸ hS
    | succ n ih =>
      intro S hSV hS hle
      by_cases heq : S = C ∩ V
      · exact heq ▸ hS
      · obtain ⟨S', hSS', hS'V, hS'conn⟩ :=
          hstep C hC S (ssubset_of_subset_of_ne hSV heq) hS
        obtain ⟨r, hrS', hrS⟩ := Set.exists_of_ssubset hSS'
        have hr_mem : r ∈ (C ∩ V) \ S := ⟨hS'V hrS', hrS⟩
        have hsub : (C ∩ V) \ S' ⊆ ((C ∩ V) \ S) \ {r} :=
          fun x ⟨hxCV, hxS'⟩ ↦ ⟨⟨hxCV, fun hxS ↦ hxS' (hSS'.subset hxS)⟩,
            fun hxr ↦ hxS' (Set.mem_singleton_iff.mp hxr ▸ hrS')⟩
        have hlt : ((C ∩ V) \ S').ncard < ((C ∩ V) \ S).ncard :=
          (Set.ncard_le_ncard hsub).trans_lt (Set.ncard_sdiff_singleton_lt_of_mem hr_mem)
        exact ih S' hS'V hS'conn (Nat.le_of_lt_succ (hlt.trans_le hle))

private lemma exists_step_ne_of_reflTransGen {γ β : Type*} {R : γ → γ → Prop} {T : γ → β}
    {a b : γ} (h : Relation.ReflTransGen R a b) (hne : T a ≠ T b) :
    ∃ u v, R u v ∧ T u ≠ T v := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail x y _ hxy ih =>
    by_cases hxyT : T x = T y
    · exact ih (hxyT ▸ hne)
    · exact ⟨x, y, hxy, hxyT⟩

/-- Characterization of unsigned min-set uniqueness over any finite state alphabet $\alpha$ and
nontrivial output alphabet $\beta$: universal uniqueness of the unsigned min-set is equivalent to
upward extendability of proper Hamming-connected subsets in every cylinder and to cylindrical
connectedness of $V$. -/
theorem unsignedMinSet_unique_tfae {ι α β : Type*} [Fintype ι] [DecidableEq α] [Finite α]
    [Nontrivial β] (V : Set (ι → α)) :
    List.TFAE
      [∀ T : (ι → α) → β, ∃! U, IsUnsignedMinSet (ioDataOf V T) U,
       ∀ C, IsCylinder C → ∀ S, S ⊂ C ∩ V → IsHammingConnected S →
         ∃ S', S ⊂ S' ∧ S' ⊆ C ∩ V ∧ IsHammingConnected S',
       IsCylindricallyConnected V] := by
  classical
  tfae_have 1 → 2 := by
    intro huniq C hC S hSCV hS
    obtain ⟨N, u, rfl⟩ := hC
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hpS⟩
    · obtain ⟨q, hq, _⟩ := Set.exists_of_ssubset hSCV
      exact ⟨{q}, ⟨Set.empty_subset {q}, fun h ↦ Set.notMem_empty q (h rfl)⟩,
        Set.singleton_subset_iff.mpr hq, isHammingConnected_singleton q⟩
    · obtain ⟨q, ⟨hqC, hqV⟩, hqS⟩ := Set.exists_of_ssubset hSCV
      obtain ⟨b₀, b₁, hb⟩ := exists_pair_ne β
      have hSV : S ⊆ V := hSCV.subset.trans Set.inter_subset_right
      let T : (ι → α) → β := fun s ↦ if s ∈ S then b₀ else b₁
      have hfeas : IsUnsignedFeasible (ioDataOf V T) =
          fun Y : Set ι ↦ ∀ s ∈ S, ∀ r ∈ V \ S, ∃ i ∈ Y, s i ≠ r i := by
        ext Y; exact isUnsignedFeasible_indicator_iff hSV hb Y
      have hsub : {U : Set ι |
          Minimal (fun Y : Set ι ↦ ∀ s ∈ S, ∀ r ∈ V \ S, ∃ i ∈ Y, s i ≠ r i) U}.Subsingleton := by
        intro U₁ h₁ U₂ h₂
        obtain ⟨U₀, _, hU₀⟩ := huniq T
        exact (hU₀ U₁ (by dsimp only; rwa [isUnsignedMinSet_iff, hfeas])).trans
          (hU₀ U₂ (by dsimp only; rwa [isUnsignedMinSet_iff, hfeas])).symm
      obtain ⟨i₀, hpqi₀, s, hsS, r, ⟨hrV, hrS⟩, hsr⟩ :=
        exists_univariate_cut_of_subsingleton hsub hpS ⟨hqV, hqS⟩
      have hpC : p ∈ cylinderOf N u := (hSCV.subset hpS).1
      have hsC : s ∈ cylinderOf N u := (hSCV.subset hsS).1
      have hi₀N : i₀ ∉ N := fun hiN ↦ hpqi₀ ((hpC i₀ hiN).trans (hqC i₀ hiN).symm)
      have hrC : r ∈ cylinderOf N u := fun j hjN ↦ by
        have hji : j ≠ i₀ := fun h ↦ hi₀N (h ▸ hjN)
        have hsr_eq : s j = r j := not_ne_iff.mp (mt (hsr j).mp hji)
        exact hsr_eq.symm.trans (hsC j hjN)
      refine ⟨insert r S, Set.ssubset_insert hrS,
        Set.insert_subset ⟨hrC, hrV⟩ hSCV.subset,
        hS.insert_of_hammingDist_eq_one hsS (hammingDist_eq_one_of_iff_eq hsr)⟩
  tfae_have 2 → 3 := isCylindricallyConnected_of_step
  tfae_have 3 → 1 := by
    intro hV T
    let U₁ : Set ι := {i : ι | ∃ u ∈ V, ∃ v ∈ V, T u ≠ T v ∧ hammingDist u v = 1 ∧ u i ≠ v i}
    have hU₁sub : ∀ Y : Set ι, IsUnsignedFeasible (ioDataOf V T) Y → U₁ ⊆ Y := by
      rintro Y hY i ⟨u, huV, v, hvV, hTuv, hd, huvi⟩
      obtain ⟨j, hjY, huvj⟩ := isUnsignedFeasible_iff_hitting.mp hY
        (u, T u) (by simp [huV]) (v, T v) (by simp [hvV]) hTuv
      exact eq_of_hammingDist_eq_one hd huvi huvj ▸ hjY
    have hU₁feas : IsUnsignedFeasible (ioDataOf V T) U₁ := by
      rw [isUnsignedFeasible_iff_hitting]
      rintro ⟨p, tp⟩ hp ⟨q, tq⟩ hq hne
      simp only [mem_ioDataOf_iff] at hp hq
      obtain ⟨hpV, rfl⟩ := hp
      obtain ⟨hqV, rfl⟩ := hq
      have hwalk := hV (pairCylinder p q) (isCylinder_pairCylinder p q)
        p ⟨mem_pairCylinder_self_left p q, hpV⟩ q ⟨mem_pairCylinder_self_right p q, hqV⟩
      obtain ⟨u, v, ⟨⟨huC, huV⟩, ⟨hvC, hvV⟩, huv1⟩, hTuv⟩ :=
        exists_step_ne_of_reflTransGen hwalk hne
      obtain ⟨i₀, huvi₀⟩ :=
        Function.ne_iff.mp (hammingDist_pos.mp (by rw [huv1]; exact Nat.one_pos))
      have hpqi₀ : p i₀ ≠ q i₀ := fun heq ↦
        huvi₀ ((huC i₀ heq).trans (hvC i₀ heq).symm)
      exact ⟨i₀, ⟨u, huV, v, hvV, hTuv, huv1, huvi₀⟩, hpqi₀⟩
    have hU₁min : IsUnsignedMinSet (ioDataOf V T) U₁ := ⟨hU₁feas, fun Y hY _ ↦ hU₁sub Y hY⟩
    exact ⟨U₁, hU₁min, fun U hU ↦ (hU.eq_of_subset hU₁feas (hU₁sub U hU.prop)).symm⟩
  tfae_finish

/-- Over a finite state alphabet $\alpha$ and nontrivial output alphabet $\beta$, every output
assignment on $V$ has a unique unsigned min-set iff $V$ is cylindrically connected. -/
theorem forall_existsUnique_isUnsignedMinSet_iff_isCylindricallyConnected {ι α β : Type*}
    [Fintype ι] [DecidableEq α] [Finite α] [Nontrivial β] {V : Set (ι → α)} :
    (∀ T : (ι → α) → β, ∃! U, IsUnsignedMinSet (ioDataOf V T) U) ↔
      IsCylindricallyConnected V :=
  (unsignedMinSet_unique_tfae (β := β) V).out 1 3

/-- Over a finite state alphabet $\alpha$ and nontrivial output alphabet $\beta$,
`(unsignedMinSets (ioDataOf V T)).ncard = 1` holds for all $T$ iff $V$ is cylindrically
connected. -/
theorem forall_ncard_unsignedMinSets_eq_one_iff_isCylindricallyConnected {ι α β : Type*}
    [Fintype ι] [DecidableEq α] [Finite α] [Nontrivial β] {V : Set (ι → α)} :
    (∀ T : (ι → α) → β, (unsignedMinSets (ioDataOf V T)).ncard = 1) ↔
      IsCylindricallyConnected V := by
  simp_rw [ncard_unsignedMinSets_ioDataOf_eq_one_iff]
  exact forall_existsUnique_isUnsignedMinSet_iff_isCylindricallyConnected

private lemma bool_lt_iff {a b : Bool} : a < b ↔ a = false ∧ b = true := by
  cases a <;> cases b <;> decide

private lemma exists_step_lt_bool_of_reflTransGen {γ : Type*} {R : γ → γ → Prop} {T : γ → Bool}
    {a b : γ} (h : Relation.ReflTransGen R a b) (hlt : T a < T b) :
    ∃ u v, R u v ∧ T u < T v := by
  induction h with
  | refl => exact False.elim (lt_irrefl _ hlt)
  | @tail x y _ hxy ih =>
    obtain ⟨ha, hy⟩ := bool_lt_iff.mp hlt
    cases hx : T x
    · exact ⟨x, y, hxy, bool_lt_iff.mpr ⟨hx, hy⟩⟩
    · exact ih (bool_lt_iff.mpr ⟨ha, hx⟩)

private lemma hammingDist_lt_of_mem_pairCylinder_left {ι α : Type*} [Fintype ι] [DecidableEq α]
    {p q s : ι → α} (hs : s ∈ pairCylinder p q) {i₀ : ι} (hpq : p i₀ ≠ q i₀)
    (hps : p i₀ = s i₀) : hammingDist p s < hammingDist p q := by
  classical
  rw [hammingDist, hammingDist]
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun hpqj ↦ hj (hs j hpqj).symm
  · have hi₀ : i₀ ∈ Finset.univ.filter (fun j ↦ p j ≠ q j) := by simp [hpq]
    exact (Finset.mem_filter.mp (hsub hi₀)).2 hps

private lemma bool_eq_of_ne_of_ne {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  revert hab hac; cases a <;> cases b <;> cases c <;> decide

private lemma signedHit_mono_pairCylinder_right {ι : Type*} {W : Set (ι ⊕ ι)}
    {p q s : ι → Bool} (hs : s ∈ pairCylinder p q)
    (hhit : ∃ i : ι, (Sum.inl i ∈ W ∧ p i < s i) ∨ (Sum.inr i ∈ W ∧ s i < p i)) :
    ∃ i : ι, (Sum.inl i ∈ W ∧ p i < q i) ∨ (Sum.inr i ∈ W ∧ q i < p i) := by
  obtain ⟨i, ⟨hl, hlt⟩ | ⟨hr, hlt⟩⟩ := hhit
  · have hpq : p i ≠ q i := fun heq ↦ ne_of_lt hlt (hs i heq).symm
    obtain ⟨hpi, _⟩ := bool_lt_iff.mp hlt
    refine ⟨i, .inl ⟨hl, bool_lt_iff.mpr ⟨hpi, ?_⟩⟩⟩
    cases hqi : q i
    · exact False.elim (hpq (hpi.trans hqi.symm))
    · rfl
  · have hpq : p i ≠ q i := fun heq ↦ ne_of_gt hlt (hs i heq).symm
    obtain ⟨_, hpi⟩ := bool_lt_iff.mp hlt
    refine ⟨i, .inr ⟨hr, bool_lt_iff.mpr ⟨?_, hpi⟩⟩⟩
    cases hqi : q i
    · rfl
    · exact False.elim (hpq (hpi.trans hqi.symm))

private lemma signedHit_mono_pairCylinder_left {ι : Type*} {W : Set (ι ⊕ ι)}
    {p q s : ι → Bool} (hs : s ∈ pairCylinder p q)
    (hhit : ∃ i : ι, (Sum.inl i ∈ W ∧ s i < q i) ∨ (Sum.inr i ∈ W ∧ q i < s i)) :
    ∃ i : ι, (Sum.inl i ∈ W ∧ p i < q i) ∨ (Sum.inr i ∈ W ∧ q i < p i) := by
  obtain ⟨i, ⟨hl, hlt⟩ | ⟨hr, hlt⟩⟩ := hhit
  · have hpq : p i ≠ q i := fun heq ↦ ne_of_lt hlt ((hs i heq).trans heq)
    obtain ⟨_, hqi⟩ := bool_lt_iff.mp hlt
    refine ⟨i, .inl ⟨hl, bool_lt_iff.mpr ⟨?_, hqi⟩⟩⟩
    cases hpi : p i
    · rfl
    · exact False.elim (hpq (hpi.trans hqi.symm))
  · have hpq : p i ≠ q i := fun heq ↦ ne_of_gt hlt ((hs i heq).trans heq)
    obtain ⟨hqi, _⟩ := bool_lt_iff.mp hlt
    refine ⟨i, .inr ⟨hr, bool_lt_iff.mpr ⟨hqi, ?_⟩⟩⟩
    cases hpi : p i
    · exact False.elim (hpq (hpi.trans hqi.symm))
    · rfl

/-- Characterization of signed min-set uniqueness on the Boolean hypercube: having at most one
signed min-set for every output assignment is equivalent to upward extendability of proper
Hamming-connected subsets in every cylinder and to cylindrical connectedness of $V$. -/
theorem signedMinSets_bool_subsingleton_tfae {ι : Type*} [Fintype ι] (V : Set (ι → Bool)) :
    List.TFAE
      [∀ T : (ι → Bool) → Bool, (signedMinSets (ioDataOf V T)).Subsingleton,
       ∀ C, IsCylinder C → ∀ S, S ⊂ C ∩ V → IsHammingConnected S →
         ∃ S', S ⊂ S' ∧ S' ⊆ C ∩ V ∧ IsHammingConnected S',
       IsCylindricallyConnected V] := by
  tfae_have 1 → 2 := by
    intro huniq C hC S hSCV hS
    obtain ⟨N, u, rfl⟩ := hC
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨q, hq, _⟩ := Set.exists_of_ssubset hSCV
      exact ⟨{q}, ⟨Set.empty_subset {q}, fun h ↦ Set.notMem_empty q (h rfl)⟩,
        Set.singleton_subset_iff.mpr hq, isHammingConnected_singleton q⟩
    · obtain ⟨q, ⟨hqC, hqV⟩, hqS⟩ := Set.exists_of_ssubset hSCV
      have hSfin : S.Finite := S.toFinite
      obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image hSfin.toFinset
        (fun s ↦ hammingDist s q) (hSfin.toFinset_nonempty.mpr hSne)
      have hpS : p ∈ S := hSfin.mem_toFinset.mp hp_mem
      have hpV : p ∈ V := (hSCV.subset hpS).2
      have hpq_ne : q ≠ p := fun heq ↦ hqS (heq ▸ hpS)
      let T : (ι → Bool) → Bool := fun s ↦ if s ∈ ({p} : Set (ι → Bool)) then ⊥ else ⊤
      let lit : ι → ι ⊕ ι := fun i ↦ if p i = ⊥ then Sum.inl i else Sum.inr i
      have hlit_left : Function.LeftInverse (Sum.elim id id) lit := fun i ↦ by
        dsimp only [lit]; split_ifs <;> rfl
      have hlit_inj : Function.Injective lit := hlit_left.injective
      have himg_eq := signedMinSets_pointIndicator_eq_image hpV (isCornerPoint_bool p)
      have husub : (unsignedMinSets (ioDataOf V T)).Subsingleton := by
        intro U₁ hU₁ U₂ hU₂
        have hW := huniq T
        rw [himg_eq] at hW
        exact Set.image_injective.mpr hlit_inj (hW ⟨U₁, hU₁, rfl⟩ ⟨U₂, hU₂, rfl⟩)
      have hfeas : IsUnsignedFeasible (ioDataOf V T) =
          fun Y : Set ι ↦ ∀ s ∈ ({p} : Set (ι → Bool)), ∀ r ∈ V \ {p}, ∃ i ∈ Y, s i ≠ r i := by
        ext Y
        exact isUnsignedFeasible_indicator_iff (Set.singleton_subset_iff.mpr hpV)
          Bool.false_ne_true Y
      have hsubP : {U : Set ι | Minimal
          (fun Y : Set ι ↦ ∀ s ∈ ({p} : Set (ι → Bool)), ∀ r ∈ V \ {p}, ∃ i ∈ Y, s i ≠ r i) U}
          |>.Subsingleton := by
        intro U₁ h₁ U₂ h₂
        exact husub (by rwa [mem_unsignedMinSets_iff, isUnsignedMinSet_iff, hfeas])
          (by rwa [mem_unsignedMinSets_iff, isUnsignedMinSet_iff, hfeas])
      obtain ⟨i₀, hpqi₀, s, hs_eq, r, ⟨hrV, _⟩, hpr⟩ :=
        exists_univariate_cut_of_subsingleton hsubP (Set.mem_singleton p) ⟨hqV, hpq_ne⟩
      rw [Set.mem_singleton_iff.mp hs_eq] at hpr
      have hpC : p ∈ cylinderOf N u := (hSCV.subset hpS).1
      have hi₀N : i₀ ∉ N := fun hiN ↦ hpqi₀ ((hpC i₀ hiN).trans (hqC i₀ hiN).symm)
      have hrC : r ∈ cylinderOf N u := fun j hjN ↦ by
        have hji : j ≠ i₀ := fun h ↦ hi₀N (h ▸ hjN)
        exact (not_ne_iff.mp (mt (hpr j).mp hji)).symm.trans (hpC j hjN)
      have hrqi₀ : r i₀ = q i₀ := bool_eq_of_ne_of_ne ((hpr i₀).mpr rfl) hpqi₀
      have hrd_lt : hammingDist r q < hammingDist p q := by
        have hr_pair : r ∈ pairCylinder q p := fun j hqp ↦ by
          by_cases hji : j = i₀
          · exact False.elim (hpqi₀ (hji ▸ hqp.symm))
          · exact (not_ne_iff.mp (mt (hpr j).mp hji)).symm.trans hqp.symm
        rw [hammingDist_comm r q, hammingDist_comm p q]
        exact hammingDist_lt_of_mem_pairCylinder_left hr_pair hpqi₀.symm hrqi₀.symm
      have hrS : r ∉ S := fun hr_in ↦
        not_le_of_gt hrd_lt (hp_min r (hSfin.mem_toFinset.mpr hr_in))
      exact ⟨insert r S, Set.ssubset_insert hrS,
        Set.insert_subset ⟨hrC, hrV⟩ hSCV.subset,
        hS.insert_of_hammingDist_eq_one hpS (hammingDist_eq_one_of_iff_eq hpr)⟩
  tfae_have 2 → 3 := isCylindricallyConnected_of_step
  tfae_have 3 → 1 := by
    intro hV T
    let U₁ : Set (ι ⊕ ι) :=
      {l | ∃ u ∈ V, ∃ v ∈ V, T u < T v ∧ hammingDist u v = 1 ∧
        ((∃ i, l = Sum.inl i ∧ u i < v i) ∨ (∃ i, l = Sum.inr i ∧ v i < u i))}
    have hU₁sub : ∀ W : Set (ι ⊕ ι), IsSignConflictFree W →
        IsSignedFeasible (ioDataOf V T) W → U₁ ⊆ W := by
      rintro W hWcf hWfeas _ ⟨u, huV, v, hvV, hTuv, hd, ⟨i₀, rfl, hlt⟩ | ⟨i₀, rfl, hlt⟩⟩
      · obtain ⟨j, ⟨hl, huvj⟩ | ⟨_, huvj⟩⟩ := hWcf.isSignedFeasible_iff_hitting.mp hWfeas
          (u, T u) (by simp [huV]) (v, T v) (by simp [hvV]) hTuv
        · exact eq_of_hammingDist_eq_one hd (ne_of_lt hlt) (ne_of_lt huvj) ▸ hl
        · have hij := eq_of_hammingDist_eq_one hd (ne_of_lt hlt) (ne_of_gt huvj)
          exact False.elim (lt_asymm hlt (hij ▸ huvj))
      · obtain ⟨j, ⟨_, huvj⟩ | ⟨hr, huvj⟩⟩ := hWcf.isSignedFeasible_iff_hitting.mp hWfeas
          (u, T u) (by simp [huV]) (v, T v) (by simp [hvV]) hTuv
        · have hij := eq_of_hammingDist_eq_one hd (ne_of_gt hlt) (ne_of_lt huvj)
          exact False.elim (lt_asymm hlt (hij ▸ huvj))
        · exact eq_of_hammingDist_eq_one hd (ne_of_gt hlt) (ne_of_gt huvj) ▸ hr
    have hhit_all : ∀ n : ℕ, ∀ p q : ι → Bool, p ∈ V → q ∈ V → T p < T q →
        hammingDist p q = n →
        ∃ i : ι, (Sum.inl i ∈ U₁ ∧ p i < q i) ∨ (Sum.inr i ∈ U₁ ∧ q i < p i) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro p q hpV hqV hTpq hdn
        obtain ⟨hTp, hTq⟩ := bool_lt_iff.mp hTpq
        have hwalk := hV (pairCylinder p q) (isCylinder_pairCylinder p q)
          p ⟨mem_pairCylinder_self_left p q, hpV⟩ q ⟨mem_pairCylinder_self_right p q, hqV⟩
        obtain ⟨u, v, ⟨⟨huC, huV⟩, ⟨hvC, hvV⟩, huv1⟩, hTuv⟩ :=
          exists_step_lt_bool_of_reflTransGen hwalk hTpq
        obtain ⟨hTu, hTv⟩ := bool_lt_iff.mp hTuv
        obtain ⟨i₀, huvi₀⟩ :=
          Function.ne_iff.mp (hammingDist_pos.mp (by rw [huv1]; exact Nat.one_pos))
        have hpqi₀ : p i₀ ≠ q i₀ := fun heq ↦
          huvi₀ ((huC i₀ heq).trans (hvC i₀ heq).symm)
        by_cases hvp : v i₀ = p i₀
        · have hlt_pv : hammingDist p v < n :=
            hdn ▸ hammingDist_lt_of_mem_pairCylinder_left hvC hpqi₀ hvp.symm
          exact signedHit_mono_pairCylinder_right hvC
            (ih (hammingDist p v) hlt_pv p v hpV hvV (bool_lt_iff.mpr ⟨hTp, hTv⟩) rfl)
        · by_cases hup : u = p
          · subst hup
            have hpv_hit : ∃ i : ι,
                (Sum.inl i ∈ U₁ ∧ u i < v i) ∨ (Sum.inr i ∈ U₁ ∧ v i < u i) := by
              rcases huvi₀.lt_or_gt with hlt | hgt
              · exact ⟨i₀, .inl ⟨⟨u, huV, v, hvV, hTuv, huv1, .inl ⟨i₀, rfl, hlt⟩⟩, hlt⟩⟩
              · exact ⟨i₀, .inr ⟨⟨u, huV, v, hvV, hTuv, huv1, .inr ⟨i₀, rfl, hgt⟩⟩, hgt⟩⟩
            exact signedHit_mono_pairCylinder_right hvC hpv_hit
          · obtain ⟨j₁, huj₁⟩ := Function.ne_iff.mp hup
            have hpqj₁ : p j₁ ≠ q j₁ := fun heq ↦ huj₁ (huC j₁ heq)
            have huqj₁ : q j₁ = u j₁ := bool_eq_of_ne_of_ne hpqj₁ huj₁.symm
            have huC' : u ∈ pairCylinder q p := pairCylinder_comm p q ▸ huC
            have hlt_uq : hammingDist u q < n := by
              rw [← hdn, hammingDist_comm u q, hammingDist_comm p q]
              exact hammingDist_lt_of_mem_pairCylinder_left huC' hpqj₁.symm huqj₁
            exact signedHit_mono_pairCylinder_left huC
              (ih (hammingDist u q) hlt_uq u q huV hqV (bool_lt_iff.mpr ⟨hTu, hTq⟩) rfl)
    by_cases hcf : IsSignConflictFree U₁
    · have hU₁feas : IsSignedFeasible (ioDataOf V T) U₁ := by
        rw [hcf.isSignedFeasible_iff_hitting]
        rintro ⟨p, tp⟩ hp ⟨q, tq⟩ hq hlt
        simp only [mem_ioDataOf_iff] at hp hq
        obtain ⟨hpV, rfl⟩ := hp
        obtain ⟨hqV, rfl⟩ := hq
        exact hhit_all (hammingDist p q) p q hpV hqV hlt rfl
      intro W₁ hW₁ W₂ hW₂
      have h₁ : W₁ = U₁ :=
        hW₁.eq_of_superset hU₁feas (hU₁sub W₁ (IsSignedMinSet.isSignConflictFree hW₁) hW₁.prop)
      have h₂ : W₂ = U₁ :=
        hW₂.eq_of_superset hU₁feas (hU₁sub W₂ (IsSignedMinSet.isSignConflictFree hW₂) hW₂.prop)
      exact h₁.trans h₂.symm
    · intro W₁ hW₁ _ _
      exact False.elim (hcf ((IsSignedMinSet.isSignConflictFree hW₁).mono
        (hU₁sub W₁ (IsSignedMinSet.isSignConflictFree hW₁) hW₁.prop)))
  tfae_finish

/-- For a Boolean input set $V \subseteq (\iota \to \mathrm{Bool})$, every output assignment yields
at most one signed min-set iff $V$ is cylindrically connected. -/
theorem forall_subsingleton_signedMinSets_bool_iff_isCylindricallyConnected {ι : Type*}
    [Fintype ι] {V : Set (ι → Bool)} :
    (∀ T : (ι → Bool) → Bool, (signedMinSets (ioDataOf V T)).Subsingleton) ↔
      IsCylindricallyConnected V :=
  (signedMinSets_bool_subsingleton_tfae V).out 1 3

/-- For a Boolean input set $V \subseteq (\iota \to \mathrm{Bool})$,
`(signedMinSets (ioDataOf V T)).ncard ≤ 1` holds for all $T$ iff $V$ is cylindrically
connected. -/
theorem forall_ncard_signedMinSets_bool_le_one_iff_isCylindricallyConnected {ι : Type*}
    [Fintype ι] {V : Set (ι → Bool)} :
    (∀ T : (ι → Bool) → Bool, (signedMinSets (ioDataOf V T)).ncard ≤ 1) ↔
      IsCylindricallyConnected V := by
  simp_rw [Set.ncard_le_one_iff_subsingleton]
  exact forall_subsingleton_signedMinSets_bool_iff_isCylindricallyConnected

/-- If a Boolean input set $V$ is cylindrically connected and $T : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$ is unate, then `ioDataOf V T` has a unique signed min-set. -/
theorem IsCylindricallyConnected.existsUnique_isSignedMinSet_bool_of_isUnate {ι : Type*}
    [Fintype ι] {V : Set (ι → Bool)} {T : (ι → Bool) → Bool}
    (hV : IsCylindricallyConnected V) (hT : IsUnate T) :
    ∃! W, IsSignedMinSet (ioDataOf V T) W := by
  obtain ⟨W, hW⟩ := nonempty_signedMinSets_ioDataOf_of_isUnate V hT
  have hsub :=
    forall_subsingleton_signedMinSets_bool_iff_isCylindricallyConnected.mpr hV T
  exact ⟨W, hW, fun W' hW' ↦ hsub hW' hW⟩

/-- If a Boolean input set $V$ is cylindrically connected and $T : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$ is unate, then `(signedMinSets (ioDataOf V T)).ncard = 1`. -/
theorem IsCylindricallyConnected.ncard_signedMinSets_bool_eq_one_of_isUnate {ι : Type*}
    [Fintype ι] {V : Set (ι → Bool)} {T : (ι → Bool) → Bool}
    (hV : IsCylindricallyConnected V) (hT : IsUnate T) :
    (signedMinSets (ioDataOf V T)).ncard = 1 := by
  obtain ⟨W, hW, huniq⟩ := hV.existsUnique_isSignedMinSet_bool_of_isUnate hT
  rw [Set.ncard_eq_one]
  exact ⟨W, Set.ext fun W' ↦ ⟨fun h ↦ huniq W' h, fun h ↦ h.symm ▸ hW⟩⟩

end UniquenessTheorems

end Papers.arxiv_2212_05348
