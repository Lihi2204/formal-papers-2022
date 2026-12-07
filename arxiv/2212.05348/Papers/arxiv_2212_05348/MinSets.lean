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

public import Mathlib.Order.Minimal
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2212_05348.WiringDiagram

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Model Spaces, Disposable and Feasible Sets, and Combinatorial Min-Sets

Formalization of unsigned and signed model spaces, disposable and feasible variable sets, minimal
wiring diagrams (min-sets), constructive hitting-set characterizations, sign-dropping min-set
containment, and the 3-point Boolean dataset benchmark from Sections 2.1–2.2 and Section 3.2 of
`arXiv:2212.05348v2` (`main.tex`).

## Main declarations

- **Model spaces, disposable/feasible sets, and min-sets**: `modelSpace`, `signedModelSpace`,
  `ioDataOf`, `IsUnsignedDisposable`, `IsSignedDisposable`, `IsUnsignedFeasible`,
  `IsSignedFeasible`, `IsUnsignedMinSet`, `unsignedMinSets`, `IsSignedMinSet`, `signedMinSets`,
  `isUnsignedMinSet_iff_maximal_isUnsignedDisposable_compl`,
  `isSignedMinSet_iff_maximal_isSignedDisposable_compl`, `IsUnsignedMinSet.exists_eq_varSupport`,
  `IsSignedMinSet.exists_eq_signedVarSupport`, `IsSignedMinSet.isSignConflictFree`,
  `exists_isUnsignedMinSet_subset`, `exists_isSignedMinSet_subset`,
  `nonempty_unsignedMinSets_ioDataOf`, `nonempty_signedMinSets_ioDataOf_of_isUnate`.
- **Hitting-set characterizations and sign-dropping containment**: `isUnsignedFeasible_iff_hitting`,
  `IsSignConflictFree.isSignedFeasible_iff_hitting`,
  `isSignedFeasible_iff_exists_conflictFree_hitting`, `exists_isUnsignedMinSet_subset_dropSigns`.
- **Boolean model-space benchmark**: `example26Data`, `card_modelSpace_example26Data`,
  `card_signedModelSpace_example26Data`, `unsignedMinSets_example26Data`,
  `signedMinSets_example26Data`, `mem_signedModelSpace_example26Data_inhibitor_witness`.

## Source correspondence

- Definition of model space and Boolean model-space example (, `main.tex:139–189`):
  `modelSpace`, `signedModelSpace`, `ioDataOf`, `example26Data`, `card_modelSpace_example26Data`,
  `card_signedModelSpace_example26Data`, `unsignedMinSets_example26Data`,
  `signedMinSets_example26Data`.
- Definitions of disposable set, feasible set, and min-set (`main.tex:213–237`):
  `IsUnsignedDisposable`, `IsSignedDisposable`, `IsUnsignedFeasible`, `IsSignedFeasible`,
  `IsUnsignedMinSet`, `IsSignedMinSet`,
  `isUnsignedMinSet_iff_maximal_isUnsignedDisposable_compl`,
  `isSignedMinSet_iff_maximal_isSignedDisposable_compl`.
- Sign-dropping min-set containment proposition (`main.tex:483–488`):
  `exists_isUnsignedMinSet_subset_dropSigns`.

## Formalization Notes

In  (`main.tex:163–169`), the informal list of four functions in
$\mathrm{Mod}^{\mathrm{sgn}}(\mathcal{D})$ omits the two unate functions in which $x_1$ or $x_2$
acts as an inhibitor, namely $x_2 \wedge (\neg x_1 \vee \neg x_3)$ and
$x_1 \wedge (\neg x_2 \vee \neg x_3)$ (`mem_signedModelSpace_example26Data_inhibitor_witness`,
`card_signedModelSpace_example26Data`). Because their signed supports strictly contain
$\{x_2, \overline{x_3}\}$ and $\{x_1, \overline{x_3}\}$, the unsigned cardinality $32$ and the
unsigned and signed min-sets hold unchanged (`card_modelSpace_example26Data`,
`unsignedMinSets_example26Data`, `signedMinSets_example26Data`).
-/

@[expose] public section

namespace Papers.arxiv_2212_05348

section ModelSpacesAndMinSets

/-- The unsigned model space $\mathrm{Mod}(\mathcal{D})$ of functions fitting $\mathcal{D}$. -/
def modelSpace {ι α β : Type*} (D : Set ((ι → α) × β)) : Set ((ι → α) → β) :=
  {f | ∀ p ∈ D, f p.1 = p.2}

lemma modelSpace_def {ι α β : Type*} (D : Set ((ι → α) × β)) :
    modelSpace D = {f | ∀ p ∈ D, f p.1 = p.2} := rfl

@[simp, grind =]
lemma mem_modelSpace_iff {ι α β : Type*} {D : Set ((ι → α) × β)} {f : (ι → α) → β} :
    f ∈ modelSpace D ↔ ∀ p ∈ D, f p.1 = p.2 := Iff.rfl

/-- The signed model space $\mathrm{Mod}^{\mathrm{sgn}}(\mathcal{D})$ of unate functions fitting
$\mathcal{D}$. -/
def signedModelSpace {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) : Set ((ι → α) → β) :=
  {f | IsUnate f ∧ ∀ p ∈ D, f p.1 = p.2}

lemma signedModelSpace_def {ι α β : Type*} [Preorder α] [Preorder β] (D : Set ((ι → α) × β)) :
    signedModelSpace D = {f | IsUnate f ∧ ∀ p ∈ D, f p.1 = p.2} := rfl

@[simp, grind =]
lemma mem_signedModelSpace_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {f : (ι → α) → β} :
    f ∈ signedModelSpace D ↔ IsUnate f ∧ ∀ p ∈ D, f p.1 = p.2 := Iff.rfl

/-- Every function in `signedModelSpace D` belongs to `modelSpace D`. -/
theorem signedModelSpace_subset_modelSpace {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) : signedModelSpace D ⊆ modelSpace D := fun _ hf ↦ hf.2

/-- Input-output dataset $\{(s, T(s)) : s \in V\}$ generated by $T$ on $V$. -/
def ioDataOf {ι α β : Type*} (V : Set (ι → α)) (T : (ι → α) → β) : Set ((ι → α) × β) :=
  (fun s ↦ (s, T s)) '' V

lemma ioDataOf_def {ι α β : Type*} (V : Set (ι → α)) (T : (ι → α) → β) :
    ioDataOf V T = (fun s ↦ (s, T s)) '' V := rfl

@[simp, grind =]
lemma mem_ioDataOf_iff {ι α β : Type*} {V : Set (ι → α)} {T : (ι → α) → β}
    {p : (ι → α) × β} : p ∈ ioDataOf V T ↔ p.1 ∈ V ∧ T p.1 = p.2 := by
  rcases p with ⟨s, t⟩; simp [ioDataOf_def]

/-- A ground-truth function $T$ always belongs to `modelSpace (ioDataOf V T)`. -/
theorem mem_modelSpace_ioDataOf_self {ι α β : Type*} (V : Set (ι → α)) (T : (ι → α) → β) :
    T ∈ modelSpace (ioDataOf V T) := fun ⟨_, _⟩ hp ↦ (mem_ioDataOf_iff.mp hp).2

/-- Any unate ground-truth function $T$ belongs to `signedModelSpace (ioDataOf V T)`. -/
theorem IsUnate.mem_signedModelSpace_ioDataOf {ι α β : Type*} [Preorder α] [Preorder β]
    {T : (ι → α) → β} (hT : IsUnate T) (V : Set (ι → α)) :
    T ∈ signedModelSpace (ioDataOf V T) := ⟨hT, mem_modelSpace_ioDataOf_self V T⟩

/-- Unsigned disposability of $Y \subseteq \iota$ for $\mathcal{D}$. -/
def IsUnsignedDisposable {ι α β : Type*} (D : Set ((ι → α) × β)) (Y : Set ι) : Prop :=
  ∃ f ∈ modelSpace D, Disjoint (varSupport f) Y

lemma isUnsignedDisposable_def {ι α β : Type*} (D : Set ((ι → α) × β)) (Y : Set ι) :
    IsUnsignedDisposable D Y ↔ ∃ f ∈ modelSpace D, Disjoint (varSupport f) Y := Iff.rfl

@[simp, grind =]
lemma isUnsignedDisposable_iff {ι α β : Type*} {D : Set ((ι → α) × β)} {Y : Set ι} :
    IsUnsignedDisposable D Y ↔ ∃ f ∈ modelSpace D, Disjoint (varSupport f) Y := Iff.rfl

/-- Signed disposability of $Y \subseteq \iota \oplus \iota$ for $\mathcal{D}$. -/
def IsSignedDisposable {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) (Y : Set (ι ⊕ ι)) : Prop :=
  ∃ f ∈ signedModelSpace D, Disjoint (signedVarSupport f) Y

lemma isSignedDisposable_def {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) (Y : Set (ι ⊕ ι)) :
    IsSignedDisposable D Y ↔ ∃ f ∈ signedModelSpace D, Disjoint (signedVarSupport f) Y := Iff.rfl

@[simp, grind =]
lemma isSignedDisposable_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} :
    IsSignedDisposable D Y ↔ ∃ f ∈ signedModelSpace D, Disjoint (signedVarSupport f) Y := Iff.rfl

/-- Unsigned feasibility of $Y \subseteq \iota$ for $\mathcal{D}$. -/
def IsUnsignedFeasible {ι α β : Type*} (D : Set ((ι → α) × β)) (Y : Set ι) : Prop :=
  ∃ f ∈ modelSpace D, varSupport f ⊆ Y

lemma isUnsignedFeasible_def {ι α β : Type*} (D : Set ((ι → α) × β)) (Y : Set ι) :
    IsUnsignedFeasible D Y ↔ ∃ f ∈ modelSpace D, varSupport f ⊆ Y := Iff.rfl

@[simp, grind =]
lemma isUnsignedFeasible_iff {ι α β : Type*} {D : Set ((ι → α) × β)} {Y : Set ι} :
    IsUnsignedFeasible D Y ↔ ∃ f ∈ modelSpace D, varSupport f ⊆ Y := Iff.rfl

/-- Signed feasibility of $Y \subseteq \iota \oplus \iota$ for $\mathcal{D}$. -/
def IsSignedFeasible {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) (Y : Set (ι ⊕ ι)) : Prop :=
  ∃ f ∈ signedModelSpace D, signedVarSupport f ⊆ Y

lemma isSignedFeasible_def {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) (Y : Set (ι ⊕ ι)) :
    IsSignedFeasible D Y ↔ ∃ f ∈ signedModelSpace D, signedVarSupport f ⊆ Y := Iff.rfl

@[simp, grind =]
lemma isSignedFeasible_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} :
    IsSignedFeasible D Y ↔ ∃ f ∈ signedModelSpace D, signedVarSupport f ⊆ Y := Iff.rfl

/-- Inclusion-minimal unsigned-feasible variable set for $\mathcal{D}$. -/
def IsUnsignedMinSet {ι α β : Type*} (D : Set ((ι → α) × β)) (Y : Set ι) : Prop :=
  Minimal (IsUnsignedFeasible D) Y

lemma isUnsignedMinSet_def {ι α β : Type*} (D : Set ((ι → α) × β)) (Y : Set ι) :
    IsUnsignedMinSet D Y ↔ Minimal (IsUnsignedFeasible D) Y := Iff.rfl

@[simp, grind =]
lemma isUnsignedMinSet_iff {ι α β : Type*} {D : Set ((ι → α) × β)} {Y : Set ι} :
    IsUnsignedMinSet D Y ↔ Minimal (IsUnsignedFeasible D) Y := Iff.rfl

/-- The set of all unsigned min-sets of $\mathcal{D}$. -/
def unsignedMinSets {ι α β : Type*} (D : Set ((ι → α) × β)) : Set (Set ι) :=
  {Y | IsUnsignedMinSet D Y}

lemma unsignedMinSets_def {ι α β : Type*} (D : Set ((ι → α) × β)) :
    unsignedMinSets D = {Y | IsUnsignedMinSet D Y} := rfl

@[simp, grind =]
lemma mem_unsignedMinSets_iff {ι α β : Type*} {D : Set ((ι → α) × β)} {Y : Set ι} :
    Y ∈ unsignedMinSets D ↔ IsUnsignedMinSet D Y := Iff.rfl

/-- Inclusion-minimal signed-feasible variable set for $\mathcal{D}$. -/
def IsSignedMinSet {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) (Y : Set (ι ⊕ ι)) : Prop :=
  Minimal (IsSignedFeasible D) Y

lemma isSignedMinSet_def {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) (Y : Set (ι ⊕ ι)) :
    IsSignedMinSet D Y ↔ Minimal (IsSignedFeasible D) Y := Iff.rfl

@[simp, grind =]
lemma isSignedMinSet_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} :
    IsSignedMinSet D Y ↔ Minimal (IsSignedFeasible D) Y := Iff.rfl

/-- The set of all signed min-sets of $\mathcal{D}$. -/
def signedMinSets {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) : Set (Set (ι ⊕ ι)) :=
  {Y | IsSignedMinSet D Y}

lemma signedMinSets_def {ι α β : Type*} [Preorder α] [Preorder β]
    (D : Set ((ι → α) × β)) : signedMinSets D = {Y | IsSignedMinSet D Y} := rfl

@[simp, grind =]
lemma mem_signedMinSets_iff {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} :
    Y ∈ signedMinSets D ↔ IsSignedMinSet D Y := Iff.rfl

/-- Unsigned feasibility of $Y$ is equivalent to unsigned disposability of $Y^{\mathsf{c}}$. -/
theorem isUnsignedFeasible_iff_isUnsignedDisposable_compl {ι α β : Type*}
    {D : Set ((ι → α) × β)} {Y : Set ι} :
    IsUnsignedFeasible D Y ↔ IsUnsignedDisposable D Yᶜ := by
  simp only [isUnsignedFeasible_iff, isUnsignedDisposable_iff, Set.disjoint_compl_right_iff_subset]

/-- Signed feasibility of $Y$ is equivalent to signed disposability of $Y^{\mathsf{c}}$. -/
theorem isSignedFeasible_iff_isSignedDisposable_compl {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} :
    IsSignedFeasible D Y ↔ IsSignedDisposable D Yᶜ := by
  simp only [isSignedFeasible_iff, isSignedDisposable_iff, Set.disjoint_compl_right_iff_subset]

private lemma minimal_iff_maximal_compl {γ : Type*} {P Q : Set γ → Prop}
    (hPQ : ∀ s, P s ↔ Q sᶜ) (Y : Set γ) : Minimal P Y ↔ Maximal Q Yᶜ := by
  refine ⟨fun ⟨hY, hmin⟩ ↦ ⟨(hPQ Y).mp hY, fun W hW hYW ↦ ?_⟩,
    fun ⟨hYc, hmax⟩ ↦ ⟨(hPQ Y).mpr hYc, fun Z hZ hZY ↦ ?_⟩⟩
  · have hWc : P Wᶜ := by rwa [hPQ, compl_compl]
    intro x hxW hxY
    exact hmin hWc (fun z hzW ↦ Classical.byContradiction fun hzY ↦ hzW (hYW hzY)) hxY hxW
  · intro x hxY
    exact Classical.byContradiction fun hxZ ↦
      hmax ((hPQ Z).mp hZ) (fun z hzY hzZ ↦ hzY (hZY hzZ)) hxZ hxY

/-- $Y$ is an unsigned min-set iff $Y^{\mathsf{c}}$ is a maximal unsigned-disposable set. -/
theorem isUnsignedMinSet_iff_maximal_isUnsignedDisposable_compl {ι α β : Type*}
    {D : Set ((ι → α) × β)} {Y : Set ι} :
    IsUnsignedMinSet D Y ↔ Maximal (IsUnsignedDisposable D) Yᶜ :=
  minimal_iff_maximal_compl (fun _ ↦ isUnsignedFeasible_iff_isUnsignedDisposable_compl) Y

/-- $Y$ is a signed min-set iff $Y^{\mathsf{c}}$ is a maximal signed-disposable set. -/
theorem isSignedMinSet_iff_maximal_isSignedDisposable_compl {ι α β : Type*}
    [Preorder α] [Preorder β] {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} :
    IsSignedMinSet D Y ↔ Maximal (IsSignedDisposable D) Yᶜ :=
  minimal_iff_maximal_compl (fun _ ↦ isSignedFeasible_iff_isSignedDisposable_compl) Y

/-- Unsigned feasibility is upward-closed under inclusion. -/
theorem IsUnsignedFeasible.mono {ι α β : Type*} {D : Set ((ι → α) × β)} {Y₁ Y₂ : Set ι}
    (h₁ : IsUnsignedFeasible D Y₁) (hsub : Y₁ ⊆ Y₂) : IsUnsignedFeasible D Y₂ :=
  let ⟨f, hf, hsupp⟩ := h₁; ⟨f, hf, hsupp.trans hsub⟩

/-- Signed feasibility is upward-closed under inclusion. -/
theorem IsSignedFeasible.mono {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y₁ Y₂ : Set (ι ⊕ ι)}
    (h₁ : IsSignedFeasible D Y₁) (hsub : Y₁ ⊆ Y₂) : IsSignedFeasible D Y₂ :=
  let ⟨f, hf, hsupp⟩ := h₁; ⟨f, hf, hsupp.trans hsub⟩

/-- Unsigned disposability is downward-closed under inclusion. -/
theorem IsUnsignedDisposable.anti {ι α β : Type*} {D : Set ((ι → α) × β)} {Y₁ Y₂ : Set ι}
    (h₂ : IsUnsignedDisposable D Y₂) (hsub : Y₁ ⊆ Y₂) : IsUnsignedDisposable D Y₁ :=
  let ⟨f, hf, hdisj⟩ := h₂; ⟨f, hf, hdisj.mono_right hsub⟩

/-- Signed disposability is downward-closed under inclusion. -/
theorem IsSignedDisposable.anti {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y₁ Y₂ : Set (ι ⊕ ι)}
    (h₂ : IsSignedDisposable D Y₂) (hsub : Y₁ ⊆ Y₂) : IsSignedDisposable D Y₁ :=
  let ⟨f, hf, hdisj⟩ := h₂; ⟨f, hf, hdisj.mono_right hsub⟩

/-- Every unsigned min-set is the exact support of some $f \in \mathrm{Mod}(\mathcal{D})$. -/
theorem IsUnsignedMinSet.exists_eq_varSupport {ι α β : Type*} {D : Set ((ι → α) × β)} {Y : Set ι}
    (hY : IsUnsignedMinSet D Y) : ∃ f ∈ modelSpace D, varSupport f = Y := by
  obtain ⟨f, hf, hsub⟩ := hY.prop
  exact ⟨f, hf, hY.eq_of_subset ⟨f, hf, Set.Subset.rfl⟩ hsub⟩

/-- Every signed min-set is the exact signed support of some
$f \in \mathrm{Mod}^{\mathrm{sgn}}(\mathcal{D})$. -/
theorem IsSignedMinSet.exists_eq_signedVarSupport {ι α β : Type*} [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} (hY : IsSignedMinSet D Y) :
    ∃ f ∈ signedModelSpace D, signedVarSupport f = Y := by
  obtain ⟨f, hf, hsub⟩ := hY.prop
  exact ⟨f, hf, hY.eq_of_subset ⟨f, hf, Set.Subset.rfl⟩ hsub⟩

/-- Over a linearly ordered input alphabet and partially ordered codomain, every signed min-set is
sign-conflict-free. -/
theorem IsSignedMinSet.isSignConflictFree {ι α β : Type*} [LinearOrder α] [PartialOrder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} (hY : IsSignedMinSet D Y) :
    IsSignConflictFree Y := by
  obtain ⟨f, _, rfl⟩ := hY.exists_eq_signedVarSupport
  exact isSignConflictFree_signedVarSupport f

private lemma exists_minimal_subset_of_finite {γ : Type*} [Finite γ] {P : Set γ → Prop}
    {Y : Set γ} (hY : P Y) : ∃ U ⊆ Y, Minimal P U := by
  obtain ⟨⟨U, _⟩, hUY, hPU, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun s : {s : Set γ // s.Finite} ↦ P s.1) ⟨Y, Y.toFinite⟩ hY
  exact ⟨U, hUY, hPU, fun V hPV hVU ↦ hmin (y := ⟨V, V.toFinite⟩) hPV hVU⟩

/-- Over a finite variable set $\iota$, every unsigned-feasible set contains an unsigned min-set. -/
theorem exists_isUnsignedMinSet_subset {ι α β : Type*} [Finite ι] {D : Set ((ι → α) × β)}
    {Y : Set ι} (hY : IsUnsignedFeasible D Y) : ∃ U ⊆ Y, IsUnsignedMinSet D U :=
  exists_minimal_subset_of_finite hY

/-- Over a finite variable set $\iota$, every signed-feasible set contains a signed min-set. -/
theorem exists_isSignedMinSet_subset {ι α β : Type*} [Finite ι] [Preorder α] [Preorder β]
    {D : Set ((ι → α) × β)} {Y : Set (ι ⊕ ι)} (hY : IsSignedFeasible D Y) :
    ∃ W ⊆ Y, IsSignedMinSet D W :=
  exists_minimal_subset_of_finite hY

/-- Over a finite variable set $\iota$, `ioDataOf V T` always has at least one unsigned min-set. -/
theorem nonempty_unsignedMinSets_ioDataOf {ι α β : Type*} [Finite ι]
    (V : Set (ι → α)) (T : (ι → α) → β) : (unsignedMinSets (ioDataOf V T)).Nonempty := by
  obtain ⟨U, _, hU⟩ := exists_isUnsignedMinSet_subset
    ⟨T, mem_modelSpace_ioDataOf_self V T, Set.subset_univ _⟩
  exact ⟨U, hU⟩

/-- Over a finite variable set $\iota$, `ioDataOf V T` generated by a unate function $T$ always has
at least one signed min-set. -/
theorem nonempty_signedMinSets_ioDataOf_of_isUnate {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] (V : Set (ι → α)) {T : (ι → α) → β} (hT : IsUnate T) :
    (signedMinSets (ioDataOf V T)).Nonempty := by
  obtain ⟨W, _, hW⟩ := exists_isSignedMinSet_subset
    ⟨T, hT.mem_signedModelSpace_ioDataOf V, Set.subset_univ _⟩
  exact ⟨W, hW⟩

/-- Over a finite variable set $\iota$, `signedModelSpace D` is nonempty iff `signedMinSets D` is
nonempty. -/
theorem nonempty_signedModelSpace_iff_nonempty_signedMinSets {ι α β : Type*} [Finite ι]
    [Preorder α] [Preorder β] {D : Set ((ι → α) × β)} :
    (signedModelSpace D).Nonempty ↔ (signedMinSets D).Nonempty := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨W, hW⟩ ↦ ?_⟩
  · obtain ⟨W, _, hW⟩ := exists_isSignedMinSet_subset ⟨f, hf, Set.subset_univ _⟩
    exact ⟨W, hW⟩
  · obtain ⟨f, hf, _⟩ := hW.prop
    exact ⟨f, hf⟩

end ModelSpacesAndMinSets

section HittingSetsAndProp37

/-- Over a finite variable set $\iota$ and nonempty codomain $\beta$, $Y$ is unsigned-feasible for
$\mathcal{D}$ iff $Y$ hits the differing coordinates of every output-distinct pair in
$\mathcal{D}$. -/
theorem isUnsignedFeasible_iff_hitting {ι α β : Type*} [Finite ι] [Nonempty β]
    {D : Set ((ι → α) × β)} {Y : Set ι} :
    IsUnsignedFeasible D Y ↔
      ∀ p ∈ D, ∀ q ∈ D, p.2 ≠ q.2 → ∃ i ∈ Y, p.1 i ≠ q.1 i := by
  classical
  refine ⟨fun ⟨f, hf, hsub⟩ p hp q hq hne ↦ ?_, fun hhit ↦ ?_⟩
  · by_contra! hall
    exact hne ((hf p hp).symm.trans ((varSupport_subset_iff.mp hsub hall).trans (hf q hq)))
  · let b₀ : β := Classical.arbitrary β
    let matchOnY (p : (ι → α) × β) (x : ι → α) : Prop := p ∈ D ∧ ∀ i ∈ Y, p.1 i = x i
    let f : (ι → α) → β := fun x ↦
      if h : ∃ p, matchOnY p x then (Classical.choose h).2 else b₀
    refine ⟨f, ?_, varSupport_subset_iff.mpr fun x y hxy ↦ ?_⟩
    · intro p hp
      have hex : ∃ q, matchOnY q p.1 := ⟨p, hp, fun _ _ ↦ rfl⟩
      have hspec : matchOnY (Classical.choose hex) p.1 := Classical.choose_spec hex
      simp only [f, hex, ↓reduceDIte]
      by_contra hne
      obtain ⟨i, hiY, hcoord⟩ := hhit _ hspec.1 p hp hne
      exact hcoord (hspec.2 i hiY)
    · by_cases hx : ∃ p, matchOnY p x
      · have hy : ∃ p, matchOnY p y :=
          let ⟨p, hpD, hpY⟩ := hx; ⟨p, hpD, fun i hi ↦ (hpY i hi).trans (hxy i hi)⟩
        simp only [f, hx, hy, ↓reduceDIte]
        have hspecx := Classical.choose_spec hx
        have hspecy := Classical.choose_spec hy
        by_contra hne
        obtain ⟨i, hiY, hcoord⟩ := hhit _ hspecx.1 _ hspecy.1 hne
        exact hcoord ((hspecx.2 i hiY).trans ((hxy i hiY).trans (hspecy.2 i hiY).symm))
      · have hy : ¬ ∃ p, matchOnY p y := fun ⟨p, hpD, hpY⟩ ↦
          hx ⟨p, hpD, fun i hi ↦ (hpY i hi).trans (hxy i hi).symm⟩
        simp only [f, hx, hy, ↓reduceDIte]

private def relW {ι α : Type*} [Preorder α] (Y : Set (ι ⊕ ι)) (s x : ι → α) : Prop :=
  (∀ i, Sum.inl i ∈ Y → s i ≤ x i) ∧ (∀ i, Sum.inr i ∈ Y → x i ≤ s i)

/-- For a sign-conflict-free set $Y \subseteq \iota \oplus \iota$ over finite $\iota$ and finite
nonempty linearly ordered $\alpha$, $Y$ is signed-feasible for $\mathcal{D}$ iff every pair
$p, q \in \mathcal{D}$ with $p_2 < q_2$ is hit by a signed literal in $Y$. -/
theorem IsSignConflictFree.isSignedFeasible_iff_hitting {ι α : Type*} [Finite ι]
    [LinearOrder α] [Finite α] [Nonempty α] {D : Set ((ι → α) × α)} {Y : Set (ι ⊕ ι)}
    (hY : IsSignConflictFree Y) :
    IsSignedFeasible D Y ↔
      ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 →
        ∃ i : ι, (Sum.inl i ∈ Y ∧ p.1 i < q.1 i) ∨ (Sum.inr i ∈ Y ∧ q.1 i < p.1 i) := by
  classical
  refine ⟨fun ⟨f, ⟨hunate, hfit⟩, hsub⟩ p hp q hq hlt ↦ ?_, fun hhit ↦ ?_⟩
  · by_contra! hall
    have hle : f q.1 ≤ f p.1 :=
      hunate.apply_le_of_posVarSupport_le_of_negVarSupport_ge
        (fun i hi ↦ (hall i).1 (hsub (inl_mem_signedVarSupport_iff.mpr hi)))
        (fun i hi ↦ (hall i).2 (hsub (inr_mem_signedVarSupport_iff.mpr hi)))
    rw [hfit q hq, hfit p hp] at hle
    exact not_lt_of_ge hle hlt
  · have : Fintype α := Fintype.ofFinite α
    let b₀ : α := (Finset.univ : Finset α).min' Finset.univ_nonempty
    let S : (ι → α) → Finset α := fun x ↦
      (D.toFinite.toFinset.filter fun p ↦ relW Y p.1 x).image Prod.snd ∪ {b₀}
    have hS_ne : ∀ x, (S x).Nonempty := fun x ↦ ⟨b₀, by simp [S]⟩
    let f : (ι → α) → α := fun x ↦ (S x).max' (hS_ne x)
    have hS_mono : ∀ ⦃u v : ι → α⦄, (∀ s, relW Y s u → relW Y s v) → f u ≤ f v := fun {u} _ huv ↦ by
      refine Finset.max'_subset (hS_ne u) fun val hval ↦ ?_
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Set.Finite.mem_toFinset, Finset.mem_singleton] at hval ⊢
      exact hval.imp_left fun ⟨p, ⟨hpD, hr⟩, hsnd⟩ ↦ ⟨p, ⟨hpD, huv p.1 hr⟩, hsnd⟩
    have hfit : ∀ q ∈ D, f q.1 = q.2 := fun q hq ↦ le_antisymm
      (Finset.max'_le (S q.1) _ _ fun v hv ↦ by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Set.Finite.mem_toFinset, Finset.mem_singleton] at hv
        rcases hv with ⟨p, ⟨hpD, hrel⟩, rfl⟩ | rfl
        · by_contra! hlt
          obtain ⟨i, ⟨hl, hqp⟩ | ⟨hr, hpq⟩⟩ := hhit q hq p hpD hlt
          · exact not_le_of_gt hqp (hrel.1 i hl)
          · exact not_le_of_gt hpq (hrel.2 i hr)
        · exact Finset.min'_le Finset.univ q.2 (Finset.mem_univ q.2))
      (Finset.le_max' (S q.1) q.2 (by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Set.Finite.mem_toFinset]
        exact .inl ⟨q, ⟨hq, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩, rfl⟩))
    have h_inl : ∀ i, Sum.inl i ∈ Y → IsCoordNondec f i := fun i hinl x y hxy hle ↦
      hS_mono fun s ⟨h1, h2⟩ ↦
        ⟨fun k hk ↦ if hki : k = i then hki ▸ (h1 i (hki ▸ hk)).trans hle else hxy k hki ▸ h1 k hk,
         fun k hk ↦ hxy k (fun hki ↦ hY i ⟨hinl, hki ▸ hk⟩) ▸ h2 k hk⟩
    have h_inr : ∀ i, Sum.inr i ∈ Y → IsCoordNoninc f i := fun i hinr x y hxy hle ↦
      hS_mono fun s ⟨h1, h2⟩ ↦
        ⟨fun k hk ↦ (hxy k (fun hki ↦ hY i ⟨hki ▸ hk, hinr⟩)).symm ▸ h1 k hk,
         fun k hk ↦ if hki : k = i then hki ▸ hle.trans (h2 i (hki ▸ hk))
           else (hxy k hki).symm ▸ h2 k hk⟩
    have h_none : ∀ i, Sum.inl i ∉ Y → Sum.inr i ∉ Y → ¬ DependsOnCoord f i :=
      fun i hninl hninr ⟨x, y, hxy, hne⟩ ↦ hne <| le_antisymm
        (hS_mono fun s ⟨h1, h2⟩ ↦
          ⟨fun k hk ↦ hxy k (fun hki ↦ hninl (hki ▸ hk)) ▸ h1 k hk,
           fun k hk ↦ hxy k (fun hki ↦ hninr (hki ▸ hk)) ▸ h2 k hk⟩)
        (hS_mono fun s ⟨h1, h2⟩ ↦
          ⟨fun k hk ↦ (hxy k (fun hki ↦ hninl (hki ▸ hk))).symm ▸ h1 k hk,
           fun k hk ↦ (hxy k (fun hki ↦ hninr (hki ▸ hk))).symm ▸ h2 k hk⟩)
    have hunate : IsUnate f := fun i ↦
      if hl : Sum.inl i ∈ Y then .inl (h_inl i hl)
      else if hr : Sum.inr i ∈ Y then .inr (h_inr i hr)
      else .inl fun _ _ hxy _ ↦ (apply_eq_of_not_dependsOnCoord (h_none i hl hr) hxy).le
    have hdisj := Set.disjoint_left.mp (disjoint_posVarSupport_negVarSupport f)
    refine ⟨f, ⟨hunate, hfit⟩, ?_⟩
    rintro (i | i) hi
    · rw [inl_mem_signedVarSupport_iff] at hi
      by_contra hninl
      exact if hr : Sum.inr i ∈ Y then hdisj hi ⟨h_inr i hr, hi.2⟩ else h_none i hninl hr hi.2
    · rw [inr_mem_signedVarSupport_iff] at hi
      by_contra hninr
      exact if hl : Sum.inl i ∈ Y then hdisj ⟨h_inl i hl, hi.2⟩ hi else h_none i hl hninr hi.2

/-- Over finite $\iota$ and finite nonempty linearly ordered $\alpha$, $Y$ is signed-feasible for
$\mathcal{D}$ iff $Y$ contains a sign-conflict-free hitting set $W$ for $\mathcal{D}$. -/
theorem isSignedFeasible_iff_exists_conflictFree_hitting {ι α : Type*} [Finite ι]
    [LinearOrder α] [Finite α] [Nonempty α] {D : Set ((ι → α) × α)} {Y : Set (ι ⊕ ι)} :
    IsSignedFeasible D Y ↔
      ∃ W ⊆ Y, IsSignConflictFree W ∧
        ∀ p ∈ D, ∀ q ∈ D, p.2 < q.2 →
          ∃ i : ι, (Sum.inl i ∈ W ∧ p.1 i < q.1 i) ∨ (Sum.inr i ∈ W ∧ q.1 i < p.1 i) :=
  ⟨fun ⟨f, hf, hsub⟩ ↦ ⟨signedVarSupport f, hsub, isSignConflictFree_signedVarSupport f,
    (isSignConflictFree_signedVarSupport f).isSignedFeasible_iff_hitting.mp
      ⟨f, hf, Set.Subset.rfl⟩⟩,
   fun ⟨_, hWY, hcf, hhit⟩ ↦ (hcf.isSignedFeasible_iff_hitting.mpr hhit).mono hWY⟩

/-- Every signed min-set $W$ for $\mathcal{D}$ contains an unsigned min-set after dropping signs. -/
theorem exists_isUnsignedMinSet_subset_dropSigns {ι α β : Type*} [Finite ι]
    [LinearOrder α] [PartialOrder β] {D : Set ((ι → α) × β)} {W : Set (ι ⊕ ι)}
    (hW : IsSignedMinSet D W) : ∃ U, IsUnsignedMinSet D U ∧ U ⊆ dropSigns W := by
  obtain ⟨f, hf, rfl⟩ := hW.exists_eq_signedVarSupport
  obtain ⟨U, hUsub, hUmin⟩ := exists_isUnsignedMinSet_subset
    ⟨f, signedModelSpace_subset_modelSpace D hf,
      (hf.1.dropSigns_signedVarSupport_eq_varSupport).symm.subset⟩
  exact ⟨U, hUmin, hUsub⟩

end HittingSetsAndProp37

section Example26

/-- The 3-point Boolean dataset
$\mathcal{D} = \{((1, 1, 1), 0), ((0, 0, 0), 0), ((1, 1, 0), 1)\}$. -/
def example26Data : Set ((Fin 3 → Bool) × Bool) :=
  {(![true, true, true], false), (![false, false, false], false), (![true, true, false], true)}

lemma example26Data_def :
    example26Data =
      {(![true, true, true], false), (![false, false, false], false),
        (![true, true, false], true)} := rfl

@[simp, grind =]
lemma mem_example26Data_iff {p : (Fin 3 → Bool) × Bool} :
    p ∈ example26Data ↔
      p = (![true, true, true], false) ∨
      p = (![false, false, false], false) ∨
      p = (![true, true, false], true) := by simp [example26Data_def]

/-- The unsigned model space of `example26Data` has cardinality $2^5 = 32$. -/
theorem card_modelSpace_example26Data : Nat.card (modelSpace example26Data) = 32 := by
  classical
  let s₁ : Fin 3 → Bool := ![true, true, true]
  let s₂ : Fin 3 → Bool := ![false, false, false]
  let s₃ : Fin 3 → Bool := ![true, true, false]
  have hs12 : s₁ ≠ s₂ := fun h ↦ by simpa [s₁, s₂] using congr_fun h 0
  have hs13 : s₁ ≠ s₃ := fun h ↦ by simpa [s₁, s₃] using congr_fun h 2
  have hs23 : s₂ ≠ s₃ := fun h ↦ by simpa [s₂, s₃] using congr_fun h 0
  let inp : Finset (Fin 3 → Bool) := {s₁, s₂, s₃}
  have hinp_card : inp.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hs12, hs13]),
      Finset.card_insert_of_notMem (by simp [hs23]), Finset.card_singleton]
  let rem : Finset (Fin 3 → Bool) := Finset.univ \ inp
  have hrem_card : rem.card = 5 := by simp [rem, Finset.card_sdiff, hinp_card]
  let e : modelSpace example26Data ≃ (rem → Bool) :=
    { toFun := fun f x ↦ f.1 x.1
      invFun := fun g ↦ ⟨fun x ↦
        if x = s₁ then false else if x = s₂ then false else if x = s₃ then true
        else if hx : x ∈ rem then g ⟨x, hx⟩ else false, by
          rintro p (rfl | rfl | rfl) <;> simp [s₁, s₂, s₃, hs12.symm, hs13.symm, hs23.symm]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext x
        have hf1 : f s₁ = false := hf (s₁, false) (by simp [s₁])
        have hf2 : f s₂ = false := hf (s₂, false) (by simp [s₂])
        have hf3 : f s₃ = true := hf (s₃, true) (by simp [s₃])
        by_cases hx1 : x = s₁
        · simp [hx1, hf1]
        · by_cases hx2 : x = s₂
          · simp [hx2, hs12.symm, hf2]
          · by_cases hx3 : x = s₃
            · simp [hx3, hs13.symm, hs23.symm, hf3]
            · have hxrem : x ∈ rem := by simp [rem, inp, hx1, hx2, hx3]
              simp [hx1, hx2, hx3, hxrem]
      right_inv := fun g ↦ by
        ext ⟨x, hx⟩
        have hnot : x ≠ s₁ ∧ x ≠ s₂ ∧ x ≠ s₃ := by simpa [rem, inp] using hx
        simp [hnot.1, hnot.2.1, hnot.2.2, hx] }
  rw [Nat.card_congr e, Nat.card_pi]; simp [hrem_card]

private lemma minimal_two_or_iff {γ : Type*} {P : Set γ → Prop} {a b c : γ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hP : ∀ Y, P Y ↔ c ∈ Y ∧ (a ∈ Y ∨ b ∈ Y)) (Y : Set γ) :
    Minimal P Y ↔ Y = {a, c} ∨ Y = {b, c} := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · obtain ⟨hc, ha | hb⟩ := (hP Y).mp hmin.prop
    · refine .inl (hmin.eq_of_superset ((hP _).mpr ⟨by simp, by simp⟩) fun x hx ↦ ?_)
      rcases hx with rfl | rfl <;> assumption
    · refine .inr (hmin.eq_of_superset ((hP _).mpr ⟨by simp, by simp⟩) fun x hx ↦ ?_)
      rcases hx with rfl | rfl <;> assumption
  · rintro (rfl | rfl)
    · refine ⟨(hP _).mpr ⟨by simp, by simp⟩, fun Z hZ hsub x hx ↦ ?_⟩
      obtain ⟨hc, ha | hb⟩ := (hP Z).mp hZ
      · rcases hx with rfl | rfl <;> assumption
      · exact absurd (hsub hb) (by simp [hab.symm, hbc])
    · refine ⟨(hP _).mpr ⟨by simp, by simp⟩, fun Z hZ hsub x hx ↦ ?_⟩
      obtain ⟨hc, ha | hb⟩ := (hP Z).mp hZ
      · exact absurd (hsub ha) (by simp [hab, hac])
      · rcases hx with rfl | rfl <;> assumption

private lemma isUnsignedFeasible_example26Data_iff {Y : Set (Fin 3)} :
    IsUnsignedFeasible example26Data Y ↔ (2 : Fin 3) ∈ Y ∧ ((0 : Fin 3) ∈ Y ∨ (1 : Fin 3) ∈ Y) := by
  rw [isUnsignedFeasible_iff_hitting]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h2, h01⟩ p hp q hq hne ↦ ?_⟩
  · obtain ⟨i, hiY, hne⟩ := h (![true, true, true], false) (by simp)
      (![true, true, false], true) (by simp) (by decide)
    fin_cases i <;> simp_all
  · obtain ⟨i, hiY, hne⟩ := h (![false, false, false], false) (by simp)
      (![true, true, false], true) (by simp) (by decide)
    fin_cases i <;> simp_all
  · rcases mem_example26Data_iff.mp hp with rfl | rfl | rfl <;>
      rcases mem_example26Data_iff.mp hq with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact ⟨2, h2, by decide⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact h01.elim (fun h0 ↦ ⟨0, h0, by decide⟩) (fun h1 ↦ ⟨1, h1, by decide⟩)
    · exact ⟨2, h2, by decide⟩
    · exact h01.elim (fun h0 ↦ ⟨0, h0, by decide⟩) (fun h1 ↦ ⟨1, h1, by decide⟩)
    · exact absurd rfl hne

/-- The unsigned min-sets of `example26Data` are $\{\{0, 2\}, \{1, 2\}\}$. -/
theorem unsignedMinSets_example26Data :
    unsignedMinSets example26Data = {{0, 2}, {1, 2}} := by
  ext Y
  exact minimal_two_or_iff (by decide) (by decide) (by decide)
    (fun _ ↦ isUnsignedFeasible_example26Data_iff) Y

private lemma isSignedFeasible_example26Data_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    IsSignedFeasible example26Data Y ↔
      Sum.inr 2 ∈ Y ∧ (Sum.inl 0 ∈ Y ∨ Sum.inl 1 ∈ Y) := by
  rw [isSignedFeasible_iff_exists_conflictFree_hitting]
  refine ⟨?_, fun ⟨h2, h01⟩ ↦ ?_⟩
  · rintro ⟨W, hWY, _, hhit⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, ⟨_, hlt⟩ | ⟨hr, hlt⟩⟩ := hhit (![true, true, true], false) (by simp)
        (![true, true, false], true) (by simp) (by decide)
      · fin_cases i <;> exact absurd hlt (by decide)
      · fin_cases i
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact hWY hr
    · obtain ⟨i, ⟨hl, hlt⟩ | ⟨_, hlt⟩⟩ := hhit (![false, false, false], false) (by simp)
        (![true, true, false], true) (by simp) (by decide)
      · fin_cases i
        · exact .inl (hWY hl)
        · exact .inr (hWY hl)
        · exact absurd hlt (by decide)
      · fin_cases i <;> exact absurd hlt (by decide)
  · rcases h01 with h0 | h1
    · refine ⟨{Sum.inl 0, Sum.inr 2}, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
        fun i ⟨hl, hr⟩ ↦ by fin_cases i <;> simp_all, fun p hp q hq hlt ↦ ?_⟩
      rcases mem_example26Data_iff.mp hp with rfl | rfl | rfl <;>
        rcases mem_example26Data_iff.mp hq with rfl | rfl | rfl
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact ⟨2, .inr ⟨by simp, by decide⟩⟩
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact ⟨0, .inl ⟨by simp, by decide⟩⟩
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
    · refine ⟨{Sum.inl 1, Sum.inr 2}, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption,
        fun i ⟨hl, hr⟩ ↦ by fin_cases i <;> simp_all, fun p hp q hq hlt ↦ ?_⟩
      rcases mem_example26Data_iff.mp hp with rfl | rfl | rfl <;>
        rcases mem_example26Data_iff.mp hq with rfl | rfl | rfl
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact ⟨2, .inr ⟨by simp, by decide⟩⟩
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact ⟨1, .inl ⟨by simp, by decide⟩⟩
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)

/-- The signed min-sets of `example26Data` are
$\{\{\mathrm{inl}\ 0, \mathrm{inr}\ 2\}, \{\mathrm{inl}\ 1, \mathrm{inr}\ 2\}\}$. -/
theorem signedMinSets_example26Data :
    signedMinSets example26Data =
      {{Sum.inl 0, Sum.inr 2}, {Sum.inl 1, Sum.inr 2}} := by
  ext Y
  exact minimal_two_or_iff (by decide) (by decide) (by decide)
    (fun _ ↦ isSignedFeasible_example26Data_iff) Y

/-- The unate Boolean function $h(x_1, x_2, x_3) = x_2 \wedge (\neg x_1 \vee \neg x_3)$ belongs to
`signedModelSpace example26Data` with $x_1$ acting as an inhibitor. -/
theorem mem_signedModelSpace_example26Data_inhibitor_witness :
    (fun x : Fin 3 → Bool ↦ x 1 && (!x 0 || !x 2)) ∈ signedModelSpace example26Data := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · refine .inr fun x y hxy hle ↦ ?_
      change x 0 ≤ y 0 at hle
      simp only [hxy 1 (by decide), hxy 2 (by decide)]
      revert hle; cases x 0 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
    · refine .inl fun x y hxy hle ↦ ?_
      change x 1 ≤ y 1 at hle
      simp only [hxy 0 (by decide), hxy 2 (by decide)]
      revert hle; cases y 0 <;> cases x 1 <;> cases y 1 <;> cases y 2 <;> decide
    · refine .inr fun x y hxy hle ↦ ?_
      change x 2 ≤ y 2 at hle
      simp only [hxy 0 (by decide), hxy 1 (by decide)]
      revert hle; cases y 0 <;> cases y 1 <;> cases x 2 <;> cases y 2 <;> decide
  · rintro p (rfl | rfl | rfl) <;> decide

/-- Exact characterization of the six unate Boolean functions in
`signedModelSpace example26Data`. -/
theorem mem_signedModelSpace_example26Data_iff {f : (Fin 3 → Bool) → Bool} :
    f ∈ signedModelSpace example26Data ↔
      f = (fun x ↦ x 0 && !x 2) ∨
      f = (fun x ↦ x 1 && !x 2) ∨
      f = (fun x ↦ x 0 && x 1 && !x 2) ∨
      f = (fun x ↦ (x 0 || x 1) && !x 2) ∨
      f = (fun x ↦ x 1 && (!x 0 || !x 2)) ∨
      f = (fun x ↦ x 0 && (!x 1 || !x 2)) := by
  refine ⟨fun ⟨hunate, hfit⟩ ↦ ?_, ?_⟩
  · have hf000 : f ![false, false, false] = false :=
      hfit (![false, false, false], false) (by simp)
    have hf111 : f ![true, true, true] = false := hfit (![true, true, true], false) (by simp)
    have hf110 : f ![true, true, false] = true := hfit (![true, true, false], true) (by simp)
    have eq0 (u v b1 b2 : Bool) : ∀ j : Fin 3, j ≠ 0 → ![u, b1, b2] j = ![v, b1, b2] j := by
      intro j hj; fin_cases j <;> simp at hj ⊢
    have eq1 (b0 u v b2 : Bool) : ∀ j : Fin 3, j ≠ 1 → ![b0, u, b2] j = ![b0, v, b2] j := by
      intro j hj; fin_cases j <;> simp at hj ⊢
    have eq2 (b0 b1 u v : Bool) : ∀ j : Fin 3, j ≠ 2 → ![b0, b1, u] j = ![b0, b1, v] j := by
      intro j hj; fin_cases j <;> simp at hj ⊢
    have h2 : IsCoordNoninc f 2 := (hunate 2).resolve_left fun hnd ↦ by
      have := @hnd ![true, true, false] ![true, true, true] (eq2 true true false true) (by decide)
      rw [hf110, hf111] at this; exact absurd this (by decide)
    have hf001 : f ![false, false, true] = false := le_bot_iff.mp <| by
      simpa [hf000] using @h2 ![false, false, false] ![false, false, true]
        (eq2 false false false true) (by decide)
    have ext3 : ∀ (g : (Fin 3 → Bool) → Bool),
        (∀ b0 b1 b2 : Bool, f ![b0, b1, b2] = g ![b0, b1, b2]) → f = g := fun g heq ↦
      funext fun x ↦ by
        have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hx, heq (x 0) (x 1) (x 2)]
    rcases hunate 0 with h0d | h0i <;> rcases hunate 1 with h1d | h1i
    · have h_z1 : ∀ a b, f ![a, b, true] = false := fun a b ↦ le_bot_iff.mp <| by
        have step1 := @h0d ![a, b, true] ![true, b, true] (eq0 a true b true) (Bool.le_true a)
        have step2 := @h1d ![true, b, true] ![true, true, true]
          (eq1 true b true true) (Bool.le_true b)
        simpa [hf111] using step1.trans step2
      cases h10 : f ![true, false, false] <;> cases h01 : f ![false, true, false]
      · exact .inr (.inr (.inl (ext3 (fun x ↦ x 0 && x 1 && !x 2) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;> simp [hf000, hf110, h10, h01, h_z1])))
      · exact .inr (.inl (ext3 (fun x ↦ x 1 && !x 2) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;> simp [hf000, hf110, h10, h01, h_z1]))
      · exact .inl (ext3 (fun x ↦ x 0 && !x 2) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;> simp [hf000, hf110, h10, h01, h_z1])
      · exact .inr (.inr (.inr (.inl (ext3 (fun x ↦ (x 0 || x 1) && !x 2) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;> simp [hf000, hf110, h10, h01, h_z1]))))
    · have hf010 : f ![false, true, false] = false := le_bot_iff.mp <| by
        simpa [hf000] using @h1i ![false, false, false] ![false, true, false]
          (eq1 false false true false) (by decide)
      have hf100 : f ![true, false, false] = true := top_le_iff.mp <| by
        simpa [hf110] using @h1i ![true, false, false] ![true, true, false]
          (eq1 true false true false) (by decide)
      have hf011 : f ![false, true, true] = false := le_bot_iff.mp <| by
        simpa [hf001] using @h1i ![false, false, true] ![false, true, true]
          (eq1 false false true true) (by decide)
      cases h101 : f ![true, false, true]
      · exact .inl (ext3 (fun x ↦ x 0 && !x 2) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;>
            simp [hf000, hf001, hf010, hf011, hf100, h101, hf110, hf111])
      · exact .inr (.inr (.inr (.inr (.inr (ext3 (fun x ↦ x 0 && (!x 1 || !x 2)) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;>
            simp [hf000, hf001, hf010, hf011, hf100, h101, hf110, hf111])))))
    · have hf100 : f ![true, false, false] = false := le_bot_iff.mp <| by
        simpa [hf000] using @h0i ![false, false, false] ![true, false, false]
          (eq0 false true false false) (by decide)
      have hf010 : f ![false, true, false] = true := top_le_iff.mp <| by
        simpa [hf110] using @h0i ![false, true, false] ![true, true, false]
          (eq0 false true true false) (by decide)
      have hf101 : f ![true, false, true] = false := le_bot_iff.mp <| by
        simpa [hf001] using @h0i ![false, false, true] ![true, false, true]
          (eq0 false true false true) (by decide)
      cases h011 : f ![false, true, true]
      · exact .inr (.inl (ext3 (fun x ↦ x 1 && !x 2) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;>
            simp [hf000, hf001, hf010, h011, hf100, hf101, hf110, hf111]))
      · exact .inr (.inr (.inr (.inr (.inl (ext3 (fun x ↦ x 1 && (!x 0 || !x 2)) fun b0 b1 b2 ↦ by
          cases b0 <;> cases b1 <;> cases b2 <;>
            simp [hf000, hf001, hf010, h011, hf100, hf101, hf110, hf111])))))
    · have s1 := @h0i ![false, false, false] ![true, false, false]
        (eq0 false true false false) (by decide)
      have s2 := @h1i ![true, false, false] ![true, true, false]
        (eq1 true false true false) (by decide)
      rw [hf000] at s1
      rw [hf110] at s2
      exact absurd (s2.trans s1) (by decide)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨isUnate_example23BoolFn, by rintro p (rfl | rfl | rfl) <;> decide⟩
    · refine ⟨fun i ↦ ?_, by rintro p (rfl | rfl | rfl) <;> decide⟩
      fin_cases i
      · exact .inl fun x y hxy _ ↦ by simp [hxy 1 (by decide), hxy 2 (by decide)]
      · refine .inl fun x y hxy hle ↦ ?_
        change x 1 ≤ y 1 at hle; simp only [hxy 2 (by decide)]
        revert hle; cases x 1 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inr fun x y hxy hle ↦ ?_
        change x 2 ≤ y 2 at hle; simp only [hxy 1 (by decide)]
        revert hle; cases y 1 <;> cases x 2 <;> cases y 2 <;> decide
    · refine ⟨fun i ↦ ?_, by rintro p (rfl | rfl | rfl) <;> decide⟩
      fin_cases i
      · refine .inl fun x y hxy hle ↦ ?_
        change x 0 ≤ y 0 at hle; simp only [hxy 1 (by decide), hxy 2 (by decide)]
        revert hle; cases x 0 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inl fun x y hxy hle ↦ ?_
        change x 1 ≤ y 1 at hle; simp only [hxy 0 (by decide), hxy 2 (by decide)]
        revert hle; cases y 0 <;> cases x 1 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inr fun x y hxy hle ↦ ?_
        change x 2 ≤ y 2 at hle; simp only [hxy 0 (by decide), hxy 1 (by decide)]
        revert hle; cases y 0 <;> cases y 1 <;> cases x 2 <;> cases y 2 <;> decide
    · refine ⟨fun i ↦ ?_, by rintro p (rfl | rfl | rfl) <;> decide⟩
      fin_cases i
      · refine .inl fun x y hxy hle ↦ ?_
        change x 0 ≤ y 0 at hle; simp only [hxy 1 (by decide), hxy 2 (by decide)]
        revert hle; cases x 0 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inl fun x y hxy hle ↦ ?_
        change x 1 ≤ y 1 at hle; simp only [hxy 0 (by decide), hxy 2 (by decide)]
        revert hle; cases y 0 <;> cases x 1 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inr fun x y hxy hle ↦ ?_
        change x 2 ≤ y 2 at hle; simp only [hxy 0 (by decide), hxy 1 (by decide)]
        revert hle; cases y 0 <;> cases y 1 <;> cases x 2 <;> cases y 2 <;> decide
    · exact mem_signedModelSpace_example26Data_inhibitor_witness
    · refine ⟨fun i ↦ ?_, by rintro p (rfl | rfl | rfl) <;> decide⟩
      fin_cases i
      · refine .inl fun x y hxy hle ↦ ?_
        change x 0 ≤ y 0 at hle; simp only [hxy 1 (by decide), hxy 2 (by decide)]
        revert hle; cases x 0 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inr fun x y hxy hle ↦ ?_
        change x 1 ≤ y 1 at hle; simp only [hxy 0 (by decide), hxy 2 (by decide)]
        revert hle; cases y 0 <;> cases x 1 <;> cases y 1 <;> cases y 2 <;> decide
      · refine .inr fun x y hxy hle ↦ ?_
        change x 2 ≤ y 2 at hle; simp only [hxy 0 (by decide), hxy 1 (by decide)]
        revert hle; cases y 0 <;> cases y 1 <;> cases x 2 <;> cases y 2 <;> decide

/-- The signed model space of `example26Data` has exact cardinality $6$. -/
theorem card_signedModelSpace_example26Data :
    Nat.card (signedModelSpace example26Data) = 6 := by
  classical
  let f₁ : (Fin 3 → Bool) → Bool := fun x ↦ x 0 && !x 2
  let f₂ : (Fin 3 → Bool) → Bool := fun x ↦ x 1 && !x 2
  let f₃ : (Fin 3 → Bool) → Bool := fun x ↦ x 0 && x 1 && !x 2
  let f₄ : (Fin 3 → Bool) → Bool := fun x ↦ (x 0 || x 1) && !x 2
  let f₅ : (Fin 3 → Bool) → Bool := fun x ↦ x 1 && (!x 0 || !x 2)
  let f₆ : (Fin 3 → Bool) → Bool := fun x ↦ x 0 && (!x 1 || !x 2)
  let S : Finset ((Fin 3 → Bool) → Bool) := {f₁, f₂, f₃, f₄, f₅, f₆}
  have hS_coe : (S : Set ((Fin 3 → Bool) → Bool)) = signedModelSpace example26Data := by
    ext f
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_signedModelSpace_example26Data_iff, f₁, f₂, f₃, f₄, f₅, f₆]
  have hne : ∀ (g h : (Fin 3 → Bool) → Bool) (x : Fin 3 → Bool), g x ≠ h x → g ≠ h :=
    fun _ _ x hgx heq ↦ hgx (congr_fun heq x)
  have hcard : S.card = 6 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne f₅ f₆ ![false, true, true] (by decide)]
    · simp [hne f₄ f₅ ![false, true, true] (by decide),
        hne f₄ f₆ ![false, true, false] (by decide)]
    · simp [hne f₃ f₄ ![true, false, false] (by decide),
        hne f₃ f₅ ![false, true, false] (by decide),
        hne f₃ f₆ ![true, false, false] (by decide)]
    · simp [hne f₂ f₃ ![false, true, false] (by decide),
        hne f₂ f₄ ![true, false, false] (by decide),
        hne f₂ f₅ ![false, true, true] (by decide),
        hne f₂ f₆ ![false, true, false] (by decide)]
    · simp [hne f₁ f₂ ![true, false, false] (by decide),
        hne f₁ f₃ ![true, false, false] (by decide),
        hne f₁ f₄ ![false, true, false] (by decide),
        hne f₁ f₅ ![true, false, false] (by decide),
        hne f₁ f₆ ![true, false, true] (by decide)]
  rw [← hS_coe, Nat.card_eq_fintype_card]
  simpa using hcard

end Example26

end Papers.arxiv_2212_05348
