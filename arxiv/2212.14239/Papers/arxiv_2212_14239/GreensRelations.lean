module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Green's
   relations and unit-regularity for semigroup of transformations whose characters are
   bijective", arXiv:2212.14239 (v1), https://arxiv.org/abs/2212.14239v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import PaperLib.GroupTheory.Semigroup.PartitionTransformation
public import PaperLib.GroupTheory.Semigroup.Regular

/-!
# Green's Relations on $\mathcal{B}(X, \mathcal{P})$

This module characterizes Green's preorders ($\le_{\mathcal{L}}$, $\le_{\mathcal{R}}$,
$\le_{\mathcal{J}}$), their induced quotient partial orders ($L_f \le L_g$, $R_f \le R_g$,
$J_f \le J_g$ on `Semigroup.GreenLPoset`, `Semigroup.GreenRPoset`, `Semigroup.GreenJPoset`), all
five of Green's equivalence relations ($\mathcal{L}$, $\mathcal{R}$, $\mathcal{H}$, $\mathcal{D}$,
$\mathcal{J}$), and the block-image family $\mathcal{P}_f$ and cardinal strata $I_\lambda^f,
n_\lambda^f$ on the submonoid $\mathcal{B}(X, \mathcal{P})$
(`Semigroup.bijectiveCharacterSubmonoid hP`) of partition-preserving transformations with bijective
character:

1. **Green's $\mathcal{L}$-preorder and $\mathcal{L}$-relation**:
   $L_f \le L_g$ holds if and only if there exists $\alpha \in \mathrm{Sym}(I)$ with
   $f(P_i) \subseteq g(P_{\alpha(i)})$ for all $i \in I$, and $(f, g) \in \mathcal{L}$ holds if and
   only if there exists $\alpha \in \mathrm{Sym}(I)$ with $f(P_i) = g(P_{\alpha(i)})$ for all
   $i \in I$.
2. **Kernel partitions, refinement, and Green's $\mathcal{R}$- and $\mathcal{H}$-relations**:
   the kernel partition $\pi(f)$ (`kernelPartition`), kernel refinement $\pi(f) \preceq \pi(g)$
   (`KernelPartitionRefines`), the equivalence $R_f \le R_g \iff \pi(g) \preceq \pi(f)$, the
   equivalence $(f, g) \in \mathcal{R} \iff \pi(f) = \pi(g)$, and the resulting characterization of
   $\mathcal{H} = \mathcal{L} \cap \mathcal{R}$.
3. **Restricted kernel partitions $\pi_A(f)$ and Green's $\mathcal{D}$-relation**:
   the restricted kernel partition $\pi_A(f) = \{M \in \pi(f) : M \cap A \ne \emptyset\}$
   (`restrictedKernelPartition`), the canonical bijection $\pi_A(f) \simeq f(A)$
   (`equivImageOfRestrictedKernelPartition`) and cardinal identity $|\pi_A(f)| = |f(A)|$
   (`card_restrictedKernelPartition_eq_card_image`), and the characterization of $(f, g) \in
   \mathcal{D}$ via existence of $\alpha \in \mathrm{Sym}(I)$ with $|f(P_i)| = |g(P_{\alpha(i)})|$
   for all $i \in I$.
4. **Green's $\mathcal{J}$-preorder and $\mathcal{J}$-relation**:
   $J_f \le J_g$ holds if and only if there exists $\alpha \in \mathrm{Sym}(I)$ with
   $|f(P_i)| \le |g(P_{\alpha(i)})|$ for all $i \in I$, and $(f, g) \in \mathcal{J}$ holds if and
   only if there exist $\alpha, \beta \in \mathrm{Sym}(I)$ with
   $|f(P_i)| \le |g(P_{\alpha(i)})|$ and $|g(P_i)| \le |f(P_{\beta(i)})|$ for all $i \in I$.
5. **Block-image family $\mathcal{P}_f$ and cardinal strata $I_\kappa^f$, $n_\kappa^f$**:
   `blockImagePartition`, `blockImageCardIndexSet`, and `blockImageCardCount`.

## Main declarations

- `Papers.arxiv_2212_14239.greenLLE_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenLPoset_mk_le_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenL_bijectiveCharacterSubmonoid_iff`
- `Papers.arxiv_2212_14239.kernelPartition`,
  `Papers.arxiv_2212_14239.isPartition_kernelPartition`,
  `Papers.arxiv_2212_14239.KernelPartitionRefines`,
  `Papers.arxiv_2212_14239.kernelPartitionRefines_iff_forall_mem_kernelPartition`,
  `Papers.arxiv_2212_14239.kernelPartition_eq_iff_ker_eq`,
  `Papers.arxiv_2212_14239.kernelPartition_eq_iff_antisymm`
- `Papers.arxiv_2212_14239.greenRLE_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenRPoset_mk_le_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenR_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenH_bijectiveCharacterSubmonoid_iff`
- `Papers.arxiv_2212_14239.restrictedKernelPartition`,
  `Papers.arxiv_2212_14239.equivImageOfRestrictedKernelPartition`,
  `Papers.arxiv_2212_14239.card_restrictedKernelPartition_eq_card_image`,
  `Papers.arxiv_2212_14239.greenD_bijectiveCharacterSubmonoid_iff`
- `Papers.arxiv_2212_14239.greenJLE_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenJPoset_mk_le_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.greenJ_bijectiveCharacterSubmonoid_iff`
- `Papers.arxiv_2212_14239.blockImagePartition`,
  `Papers.arxiv_2212_14239.blockImageCardIndexSet`,
  `Papers.arxiv_2212_14239.blockImageCardCount`

## Source correspondence

- `main.tex` (`arXiv:2212.14239v1`, Section 4, lines 335–515, 547,
  637):
  - Lemma 4.1 (`\label{b-l-lemma}`, lines 339–348):
    `Papers.arxiv_2212_14239.greenLLE_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.greenLPoset_mk_le_bijectiveCharacterSubmonoid_iff`.
  - Theorem 4.2 (`\label{b-l-green}`, lines 358–368):
    `Papers.arxiv_2212_14239.greenL_bijectiveCharacterSubmonoid_iff`.
  - Kernel partition $\pi(f)$ and refinement $\pi(f) \preceq \pi(g)$ (lines 159, 378):
    `Papers.arxiv_2212_14239.kernelPartition`,
    `Papers.arxiv_2212_14239.isPartition_kernelPartition`,
    `Papers.arxiv_2212_14239.KernelPartitionRefines`,
    `Papers.arxiv_2212_14239.kernelPartitionRefines_iff_forall_mem_kernelPartition`,
    `Papers.arxiv_2212_14239.kernelPartition_eq_iff_ker_eq`,
    `Papers.arxiv_2212_14239.kernelPartition_eq_iff_antisymm`.
  - Lemma 4.3 (`\label{b-r-lemma}`, lines 385–403):
    `Papers.arxiv_2212_14239.greenRLE_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.greenRPoset_mk_le_bijectiveCharacterSubmonoid_iff`.
  - Theorem 4.4 (`\label{b-r-green}`, lines 408–414) and $\mathcal{H} = \mathcal{L} \cap
    \mathcal{R}$:
    `Papers.arxiv_2212_14239.greenR_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.greenH_bijectiveCharacterSubmonoid_iff`.
  - Restricted kernel partition $\pi_A(f)$ (line 426) and Theorem 4.5 (`\label{b-d-green}`,
    lines 433–445):
    `Papers.arxiv_2212_14239.restrictedKernelPartition`,
    `Papers.arxiv_2212_14239.restrictedKernelPartition_univ`,
    `Papers.arxiv_2212_14239.equivImageOfRestrictedKernelPartition`,
    `Papers.arxiv_2212_14239.card_restrictedKernelPartition_eq_card_image`,
    `Papers.arxiv_2212_14239.greenD_bijectiveCharacterSubmonoid_iff`.
  - Lemma 4.6 (`\label{b-j-lemma}`, lines 453–498):
    `Papers.arxiv_2212_14239.greenJLE_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.greenJPoset_mk_le_bijectiveCharacterSubmonoid_iff`.
  - Theorem 4.7 (`\label{b-j-green}`, lines 504–510):
    `Papers.arxiv_2212_14239.greenJ_bijectiveCharacterSubmonoid_iff`.
  - Block-image family $\mathcal{P}_f$ (line 547) and cardinal strata $I_\lambda^f, n_\lambda^f$
    (line 637): `Papers.arxiv_2212_14239.blockImagePartition`,
    `Papers.arxiv_2212_14239.blockImageCardIndexSet`,
    `Papers.arxiv_2212_14239.blockImageCardCount`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2212_14239

open Semigroup

/-! ### Construction helper for `bijectiveCharacterSubmonoid` -/

section MkHelper

variable {I : Type v} {X : Type u} {P : I → Set X}

private def mkOfBlockMap (hP : IndexedPartition P) (h₀ : X → X) (α : Equiv.Perm I)
    (hh₀ : ∀ x : X, h₀ x ∈ P (α (hP.index x))) : bijectiveCharacterSubmonoid hP :=
  mkBijectiveCharacter hP h₀ α fun i ↦ by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hP.mem_iff_index_eq.mp hx] using hh₀ x

@[simp]
private lemma unop_coe_mkOfBlockMap_apply (hP : IndexedPartition P) (h₀ : X → X)
    (α : Equiv.Perm I) (hh₀ : ∀ x : X, h₀ x ∈ P (α (hP.index x))) (x : X) :
    ((mkOfBlockMap hP h₀ α hh₀ : bijectiveCharacterSubmonoid hP) :
      (Function.End X)ᵐᵒᵖ).unop x = h₀ x :=
  unop_coe_mkBijectiveCharacter_apply hP h₀ α _ x

end MkHelper

/-! ### 1. Green's $\mathcal{L}$-preorder and $\mathcal{L}$-relation -/

section GreenLSection

/-- In `bijectiveCharacterSubmonoid hP`, Green's $\mathcal{L}$-preorder `Semigroup.GreenLLE f g`
holds if and only if there exists a permutation `α : Equiv.Perm I` such that
`f.1.unop '' P i ⊆ g.1.unop '' P (α i)` for every block index `i : I`. -/
theorem greenLLE_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenLLE f g ↔
      ∃ α : Equiv.Perm I, ∀ i : I, f.1.unop '' P i ⊆ g.1.unop '' P (α i) := by
  rw [greenLLE_monoid_iff]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨charPerm hP h, fun i ↦ ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h.1.unop x, image_block_subset_charPerm hP h i ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨α, hα⟩
    have hex : ∀ x : X, ∃ y ∈ P (α (hP.index x)), g.1.unop y = f.1.unop x := fun x ↦
      hα (hP.index x) ⟨x, hP.mem_index x, rfl⟩
    let h₀ : X → X := fun x ↦ (hex x).choose
    refine ⟨mkOfBlockMap hP h₀ α (fun x ↦ (hex x).choose_spec.1), ?_⟩
    ext1
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change g.1.unop
      (((mkOfBlockMap hP h₀ α (fun x ↦ (hex x).choose_spec.1) :
        bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop x) = f.1.unop x
    rw [unop_coe_mkOfBlockMap_apply]
    exact (hex x).choose_spec.2

/-- Quotient partial-order form $L_f \le L_g$ on `Semigroup.GreenLPoset` of
`greenLLE_bijectiveCharacterSubmonoid_iff`. -/
theorem greenLPoset_mk_le_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenLPoset.mk f ≤ GreenLPoset.mk g ↔
      ∃ α : Equiv.Perm I, ∀ i : I, f.1.unop '' P i ⊆ g.1.unop '' P (α i) :=
  GreenLPoset.le_iff.trans (greenLLE_bijectiveCharacterSubmonoid_iff hP f g)

/-- In `bijectiveCharacterSubmonoid hP`, two transformations `f` and `g` are $\mathcal{L}$-related
if and only if there exists a permutation `α : Equiv.Perm I` such that
`f.1.unop '' P i = g.1.unop '' P (α i)` for every block index `i : I`. -/
theorem greenL_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenL f g ↔
      ∃ α : Equiv.Perm I, ∀ i : I, f.1.unop '' P i = g.1.unop '' P (α i) := by
  constructor
  · rw [greenL_iff, greenLLE_monoid_iff, greenLLE_monoid_iff]
    rintro ⟨⟨h, hfg⟩, ⟨h', hgf⟩⟩
    have hβα : ∀ i : I, charPerm hP h' (charPerm hP h i) = i := fun i ↦
      (charPerm hP f).injective <| by
        calc charPerm hP f (charPerm hP h' (charPerm hP h i))
          _ = charPerm hP (h' * f) (charPerm hP h i) := by rw [charPerm_mul, Equiv.trans_apply]
          _ = charPerm hP g (charPerm hP h i) := by rw [hgf]
          _ = charPerm hP (h * g) i := by rw [charPerm_mul, Equiv.trans_apply]
          _ = charPerm hP f i := by rw [hfg]
    refine ⟨charPerm hP h, fun i ↦ Set.Subset.antisymm ?_ ?_⟩
    · rw [← hfg]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨h.1.unop x, image_block_subset_charPerm hP h i ⟨x, hx, rfl⟩, rfl⟩
    · rw [← hgf]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨h'.1.unop x,
        hβα i ▸ image_block_subset_charPerm hP h' (charPerm hP h i) ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨α, hα⟩
    rw [greenL_iff, greenLLE_bijectiveCharacterSubmonoid_iff,
      greenLLE_bijectiveCharacterSubmonoid_iff]
    refine ⟨⟨α, fun i ↦ (hα i).subset⟩, ⟨α.symm, fun i ↦ ?_⟩⟩
    rw [hα (α.symm i), α.apply_symm_apply]

end GreenLSection

/-! ### 2. Kernel partitions, refinement, and Green's $\mathcal{R}$- and $\mathcal{H}$-relations -/

section KernelPartitionAndGreenR

/-- The *kernel partition* $\pi(f)$ of a transformation `f : (Function.End X)ᵐᵒᵖ`, defined as the
set of equivalence classes `(Setoid.ker f.unop).classes`. -/
def kernelPartition {X : Type u} (f : (Function.End X)ᵐᵒᵖ) : Set (Set X) :=
  (Setoid.ker f.unop).classes

lemma kernelPartition_def {X : Type u} (f : (Function.End X)ᵐᵒᵖ) :
    kernelPartition f = (Setoid.ker f.unop).classes := by
  rfl

/-- The kernel partition `kernelPartition f` is a partition of `X`. -/
theorem isPartition_kernelPartition {X : Type u} (f : (Function.End X)ᵐᵒᵖ) :
    Setoid.IsPartition (kernelPartition f) := by
  rw [kernelPartition_def]
  exact Setoid.isPartition_classes (Setoid.ker f.unop)

/-- Refinement $\pi(f) \preceq \pi(g)$ of kernel partitions for transformations
`f g : (Function.End X)ᵐᵒᵖ`, defined by `Setoid.ker f.unop ≤ Setoid.ker g.unop`. -/
def KernelPartitionRefines {X : Type u} (f g : (Function.End X)ᵐᵒᵖ) : Prop :=
  Setoid.ker f.unop ≤ Setoid.ker g.unop

lemma kernelPartitionRefines_def {X : Type u} (f g : (Function.End X)ᵐᵒᵖ) :
    KernelPartitionRefines f g = (Setoid.ker f.unop ≤ Setoid.ker g.unop) := by
  rfl

@[simp, grind =]
theorem kernelPartitionRefines_iff {X : Type u} {f g : (Function.End X)ᵐᵒᵖ} :
    KernelPartitionRefines f g ↔ ∀ ⦃x y : X⦄, f.unop x = f.unop y → g.unop x = g.unop y := by
  rfl

/-- Kernel partition refinement $\pi(f) \preceq \pi(g)$ holds if and only if every class
`M ∈ kernelPartition f` is contained in some class `Q ∈ kernelPartition g`. -/
theorem kernelPartitionRefines_iff_forall_mem_kernelPartition {X : Type u}
    {f g : (Function.End X)ᵐᵒᵖ} :
    KernelPartitionRefines f g ↔
      ∀ M ∈ kernelPartition f, ∃ Q ∈ kernelPartition g, M ⊆ Q := by
  rw [kernelPartitionRefines_iff, kernelPartition_def, kernelPartition_def]
  constructor
  · rintro h _ ⟨y, rfl⟩
    exact ⟨{x : X | Setoid.ker g.unop x y}, Setoid.mem_classes (Setoid.ker g.unop) y,
      fun x hx ↦ h hx⟩
  · intro h x y hxy
    obtain ⟨_, ⟨w, rfl⟩, hsub⟩ :=
      h {z : X | Setoid.ker f.unop z y} (Setoid.mem_classes (Setoid.ker f.unop) y)
    have hx : g.unop x = g.unop w := hsub hxy
    have hy : g.unop y = g.unop w := hsub rfl
    exact hx.trans hy.symm

/-- Two transformations have the same kernel partition iff their kernel setoids coincide. -/
theorem kernelPartition_eq_iff_ker_eq {X : Type u} {f g : (Function.End X)ᵐᵒᵖ} :
    kernelPartition f = kernelPartition g ↔ Setoid.ker f.unop = Setoid.ker g.unop := by
  rw [kernelPartition_def, kernelPartition_def]
  exact Setoid.classes_inj.symm

/-- Two transformations have the same kernel partition $\pi(f) = \pi(g)$ iff
$\pi(f) \preceq \pi(g)$ and $\pi(g) \preceq \pi(f)$. -/
theorem kernelPartition_eq_iff_antisymm {X : Type u} {f g : (Function.End X)ᵐᵒᵖ} :
    kernelPartition f = kernelPartition g ↔
      KernelPartitionRefines f g ∧ KernelPartitionRefines g f := by
  rw [kernelPartition_eq_iff_ker_eq, kernelPartitionRefines_def, kernelPartitionRefines_def]
  exact le_antisymm_iff

/-- In `bijectiveCharacterSubmonoid hP`, Green's $\mathcal{R}$-preorder `Semigroup.GreenRLE f g`
holds if and only if $\pi(g) \preceq \pi(f)$. -/
theorem greenRLE_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenRLE f g ↔ KernelPartitionRefines (g : (Function.End X)ᵐᵒᵖ) (f : (Function.End X)ᵐᵒᵖ) := by
  rw [greenRLE_monoid_iff, kernelPartitionRefines_iff]
  constructor
  · rintro ⟨h, rfl⟩ x y hxy
    exact congrArg h.1.unop hxy
  · intro href
    classical
    let α : Equiv.Perm I := (charPerm hP g).symm.trans (charPerm hP f)
    let h₀ : X → X := fun z ↦
      if hz : ∃ w : X, g.1.unop w = z then f.1.unop hz.choose
      else hP.some (α (hP.index z))
    have hh₀ : ∀ z : X, h₀ z ∈ P (α (hP.index z)) := by
      intro z
      by_cases hz : ∃ w : X, g.1.unop w = z
      · simp only [h₀, hz, ↓reduceDIte]
        have hgw : hP.index (g.1.unop hz.choose) = hP.index z :=
          congrArg hP.index hz.choose_spec
        rw [index_unop_apply_eq_charPerm] at hgw
        have hw_idx : hP.index hz.choose = (charPerm hP g).symm (hP.index z) :=
          (charPerm hP g).eq_symm_apply.mpr hgw
        have hfw_idx : hP.index (f.1.unop hz.choose) = α (hP.index z) := by
          rw [index_unop_apply_eq_charPerm, hw_idx]
          rfl
        exact hP.mem_iff_index_eq.mpr hfw_idx
      · simp only [h₀, hz, ↓reduceDIte]
        exact hP.some_mem (α (hP.index z))
    refine ⟨mkOfBlockMap hP h₀ α hh₀, ?_⟩
    ext1
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    have hgx : ∃ w : X, g.1.unop w = g.1.unop x := ⟨x, rfl⟩
    change ((mkOfBlockMap hP h₀ α hh₀ : bijectiveCharacterSubmonoid hP) :
      (Function.End X)ᵐᵒᵖ).unop (g.1.unop x) = f.1.unop x
    rw [unop_coe_mkOfBlockMap_apply]
    simp only [h₀, hgx, ↓reduceDIte]
    exact href hgx.choose_spec

/-- Quotient partial-order form $R_f \le R_g$ on `Semigroup.GreenRPoset` of
`greenRLE_bijectiveCharacterSubmonoid_iff`. -/
theorem greenRPoset_mk_le_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenRPoset.mk f ≤ GreenRPoset.mk g ↔
      KernelPartitionRefines (g : (Function.End X)ᵐᵒᵖ) (f : (Function.End X)ᵐᵒᵖ) :=
  GreenRPoset.le_iff.trans (greenRLE_bijectiveCharacterSubmonoid_iff hP f g)

/-- In `bijectiveCharacterSubmonoid hP`, two transformations `f` and `g` are $\mathcal{R}$-related
if and only if their kernel partitions coincide: $\pi(f) = \pi(g)$. -/
theorem greenR_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenR f g ↔
      kernelPartition (f : (Function.End X)ᵐᵒᵖ) = kernelPartition (g : (Function.End X)ᵐᵒᵖ) := by
  rw [greenR_iff, greenRLE_bijectiveCharacterSubmonoid_iff,
    greenRLE_bijectiveCharacterSubmonoid_iff, kernelPartition_eq_iff_antisymm, and_comm]

/-- In `bijectiveCharacterSubmonoid hP`, two transformations `f` and `g` are $\mathcal{H}$-related
if and only if they permute block images identically and have equal kernel partitions. -/
theorem greenH_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenH f g ↔
      (∃ α : Equiv.Perm I, ∀ i : I, f.1.unop '' P i = g.1.unop '' P (α i)) ∧
      kernelPartition (f : (Function.End X)ᵐᵒᵖ) = kernelPartition (g : (Function.End X)ᵐᵒᵖ) := by
  rw [greenH_iff, greenL_bijectiveCharacterSubmonoid_iff, greenR_bijectiveCharacterSubmonoid_iff]

end KernelPartitionAndGreenR

/-! ### 3. Restricted kernel partitions $\pi_A(f)$ and Green's $\mathcal{D}$-relation -/

section RestrictedKernelPartitionAndGreenD

/-- The *restricted kernel partition* $\pi_A(f) = \{M \in \pi(f) : M \cap A \ne \emptyset\}$ of a
transformation `f : (Function.End X)ᵐᵒᵖ` relative to `A : Set X`. -/
def restrictedKernelPartition {X : Type u} (A : Set X) (f : (Function.End X)ᵐᵒᵖ) :
    Set (Set X) :=
  {M ∈ kernelPartition f | (M ∩ A).Nonempty}

lemma restrictedKernelPartition_def {X : Type u} (A : Set X) (f : (Function.End X)ᵐᵒᵖ) :
    restrictedKernelPartition A f = {M ∈ kernelPartition f | (M ∩ A).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_restrictedKernelPartition_iff {X : Type u} {A : Set X} {f : (Function.End X)ᵐᵒᵖ}
    {M : Set X} :
    M ∈ restrictedKernelPartition A f ↔ M ∈ kernelPartition f ∧ (M ∩ A).Nonempty := by
  rfl

@[simp]
theorem restrictedKernelPartition_univ {X : Type u} (f : (Function.End X)ᵐᵒᵖ) :
    restrictedKernelPartition Set.univ f = kernelPartition f := by
  ext M
  simp only [mem_restrictedKernelPartition_iff, Set.inter_univ, and_iff_left_iff_imp]
  exact Setoid.nonempty_of_mem_partition (isPartition_kernelPartition f)

/-- Bijection between the restricted kernel partition $\pi_A(f)$ and the image `f.unop '' A`,
sending each kernel class `M ∈ restrictedKernelPartition A f` to its unique common `f`-value. -/
noncomputable def equivImageOfRestrictedKernelPartition {X : Type u} (A : Set X)
    (f : (Function.End X)ᵐᵒᵖ) :
    ↥(restrictedKernelPartition A f) ≃ ↥(f.unop '' A) where
  toFun M :=
    let hne := (mem_restrictedKernelPartition_iff.mp M.2).2
    ⟨f.unop hne.some, hne.some, hne.some_mem.2, rfl⟩
  invFun y :=
    ⟨f.unop ⁻¹' {(y : X)},
      mem_restrictedKernelPartition_iff.mpr
        ⟨(kernelPartition_def f).symm ▸ ⟨y.2.choose, Set.ext fun w ↦
            ⟨fun hw ↦ hw.trans y.2.choose_spec.2.symm,
              fun hw ↦ hw.trans y.2.choose_spec.2⟩⟩,
          ⟨y.2.choose, y.2.choose_spec.2, y.2.choose_spec.1⟩⟩⟩
  left_inv M := by
    apply Subtype.ext
    have hM := mem_restrictedKernelPartition_iff.mp M.2
    rw [kernelPartition_def] at hM
    obtain ⟨⟨z, hz⟩, hne⟩ := hM
    have hsome : f.unop hne.some = f.unop z := (Set.ext_iff.mp hz hne.some).mp hne.some_mem.1
    ext w
    change f.unop w = f.unop hne.some ↔ w ∈ M.1
    rw [hsome, Set.ext_iff.mp hz w]
    rfl
  right_inv y := by
    apply Subtype.ext
    have hne : (f.unop ⁻¹' {(y : X)} ∩ A).Nonempty :=
      ⟨y.2.choose, y.2.choose_spec.2, y.2.choose_spec.1⟩
    exact hne.some_mem.1

/-- Evaluating `equivImageOfRestrictedKernelPartition A f M` gives `f.unop x` for every
`x ∈ M.1`. -/
theorem coe_equivImageOfRestrictedKernelPartition_eq_of_mem {X : Type u} {A : Set X}
    {f : (Function.End X)ᵐᵒᵖ} (M : ↥(restrictedKernelPartition A f)) {x : X} (hx : x ∈ M.1) :
    (equivImageOfRestrictedKernelPartition A f M : X) = f.unop x := by
  have hM := mem_restrictedKernelPartition_iff.mp M.2
  rw [kernelPartition_def] at hM
  obtain ⟨⟨z, hz⟩, hne⟩ := hM
  have hsome : f.unop hne.some = f.unop z := (Set.ext_iff.mp hz hne.some).mp hne.some_mem.1
  have hfx : f.unop x = f.unop z := (Set.ext_iff.mp hz x).mp hx
  exact hsome.trans hfx.symm

@[simp, grind =]
theorem coe_equivImageOfRestrictedKernelPartition_symm_apply {X : Type u} (A : Set X)
    (f : (Function.End X)ᵐᵒᵖ) (y : ↥(f.unop '' A)) :
    ((equivImageOfRestrictedKernelPartition A f).symm y : Set X) = f.unop ⁻¹' {(y : X)} := by
  rfl

/-- The cardinality of `restrictedKernelPartition A f` equals the cardinality of `f.unop '' A`. -/
theorem card_restrictedKernelPartition_eq_card_image {X : Type u} (A : Set X)
    (f : (Function.End X)ᵐᵒᵖ) :
    Cardinal.mk ↥(restrictedKernelPartition A f) = Cardinal.mk ↥(f.unop '' A) :=
  Cardinal.mk_congr (equivImageOfRestrictedKernelPartition A f)

/-- In `bijectiveCharacterSubmonoid hP`, two transformations `f` and `g` are $\mathcal{D}$-related
if and only if there exists a permutation `α : Equiv.Perm I` such that
`#↥(f.1.unop '' P i) = #↥(g.1.unop '' P (α i))` for every block index `i : I`. -/
theorem greenD_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenD f g ↔
      ∃ α : Equiv.Perm I, ∀ i : I,
        Cardinal.mk ↥(f.1.unop '' P i) = Cardinal.mk ↥(g.1.unop '' P (α i)) := by
  constructor
  · rw [greenD_iff]
    rintro ⟨c, hfc, hcg⟩
    obtain ⟨α, hα⟩ := (greenL_bijectiveCharacterSubmonoid_iff hP f c).mp hfc
    have hker := (greenR_bijectiveCharacterSubmonoid_iff hP c g).mp hcg
    refine ⟨α, fun i ↦ ?_⟩
    have hrest : restrictedKernelPartition (P (α i)) (c : (Function.End X)ᵐᵒᵖ) =
        restrictedKernelPartition (P (α i)) (g : (Function.End X)ᵐᵒᵖ) := by
      simp only [restrictedKernelPartition_def, hker]
    rw [hα i, ← card_restrictedKernelPartition_eq_card_image, hrest,
      card_restrictedKernelPartition_eq_card_image]
  · rintro ⟨α, hα⟩
    let β : Equiv.Perm I := α.symm
    have hcard : ∀ i : I,
        Cardinal.mk ↥(g.1.unop '' P i) = Cardinal.mk ↥(f.1.unop '' P (β i)) := fun i ↦ by
      simpa only [β, α.apply_symm_apply] using (hα (α.symm i)).symm
    let φ : ∀ i : I, ↥(g.1.unop '' P i) ≃ ↥(f.1.unop '' P (β i)) :=
      fun i ↦ Classical.choice (Cardinal.eq.mp (hcard i))
    let h₀ : X → X := fun x ↦ (φ (hP.index x) ⟨g.1.unop x, x, hP.mem_index x, rfl⟩).1
    have hh₀_apply : ∀ (i : I) (x : X) (hx : x ∈ P i),
        h₀ x = (φ i ⟨g.1.unop x, x, hx, rfl⟩).1 := by
      intro i x hx
      have hi : hP.index x = i := hP.mem_iff_index_eq.mp hx
      subst hi
      rfl
    have hh₀_mem : ∀ x : X, h₀ x ∈ P ((β.trans (charPerm hP f)) (hP.index x)) := fun x ↦
      image_block_subset_charPerm hP f (β (hP.index x))
        (φ (hP.index x) ⟨g.1.unop x, x, hP.mem_index x, rfl⟩).2
    let h : bijectiveCharacterSubmonoid hP := mkOfBlockMap hP h₀ (β.trans (charPerm hP f)) hh₀_mem
    have hhf : GreenL h f := by
      rw [greenL_bijectiveCharacterSubmonoid_iff]
      refine ⟨β, fun i ↦ Set.Subset.antisymm ?_ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [unop_coe_mkOfBlockMap_apply, hh₀_apply i x hx]
        exact (φ i ⟨g.1.unop x, x, hx, rfl⟩).2
      · intro z hz
        obtain ⟨x, hx, hgx⟩ := ((φ i).symm ⟨z, hz⟩).2
        refine ⟨x, hx, ?_⟩
        rw [unop_coe_mkOfBlockMap_apply, hh₀_apply i x hx]
        have hsub : (⟨g.1.unop x, x, hx, rfl⟩ : ↥(g.1.unop '' P i)) = (φ i).symm ⟨z, hz⟩ :=
          Subtype.ext hgx
        rw [hsub, Equiv.apply_symm_apply]
    have hhg : GreenR h g := by
      rw [greenR_bijectiveCharacterSubmonoid_iff, kernelPartition_eq_iff_antisymm,
        kernelPartitionRefines_iff, kernelPartitionRefines_iff]
      refine ⟨fun {x y} hxy ↦ ?_, fun {x y} hxy ↦ ?_⟩
      · have hx_mem : h₀ x ∈ P ((β.trans (charPerm hP f)) (hP.index x)) := hh₀_mem x
        have hy_mem : h₀ y ∈ P ((β.trans (charPerm hP f)) (hP.index y)) := hh₀_mem y
        change ((h : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop x =
          ((h : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop y at hxy
        rw [unop_coe_mkOfBlockMap_apply, unop_coe_mkOfBlockMap_apply] at hxy
        rw [hxy] at hx_mem
        have hidx : hP.index x = hP.index y :=
          (β.trans (charPerm hP f)).injective (hP.eq_of_mem hx_mem hy_mem)
        let i : I := hP.index x
        have hx : x ∈ P i := hP.mem_index x
        have hy : y ∈ P i := hP.mem_iff_index_eq.mpr hidx.symm
        rw [hh₀_apply i x hx, hh₀_apply i y hy] at hxy
        exact congrArg Subtype.val ((φ i).injective (Subtype.ext hxy))
      · have hidx : hP.index x = hP.index y := by
          apply (charPerm hP g).injective
          rw [← index_unop_apply_eq_charPerm, ← index_unop_apply_eq_charPerm]
          exact congrArg hP.index hxy
        let i : I := hP.index x
        have hx : x ∈ P i := hP.mem_index x
        have hy : y ∈ P i := hP.mem_iff_index_eq.mpr hidx.symm
        change ((h : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop x =
          ((h : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop y
        rw [unop_coe_mkOfBlockMap_apply, unop_coe_mkOfBlockMap_apply,
          hh₀_apply i x hx, hh₀_apply i y hy]
        exact congrArg (fun u ↦ (φ i u).1) (Subtype.ext hxy)
    exact ⟨h, hhf.symm, hhg⟩

end RestrictedKernelPartitionAndGreenD

/-! ### 4. Green's $\mathcal{J}$-preorder and $\mathcal{J}$-relation -/

section GreenJSection

/-- In `bijectiveCharacterSubmonoid hP`, Green's $\mathcal{J}$-preorder `Semigroup.GreenJLE f g`
holds if and only if there exists a permutation `α : Equiv.Perm I` such that
`#↥(f.1.unop '' P i) ≤ #↥(g.1.unop '' P (α i))` for every block index `i : I`. -/
theorem greenJLE_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenJLE f g ↔
      ∃ α : Equiv.Perm I, ∀ i : I,
        Cardinal.mk ↥(f.1.unop '' P i) ≤ Cardinal.mk ↥(g.1.unop '' P (α i)) := by
  rw [greenJLE_monoid_iff]
  constructor
  · rintro ⟨h, h₁, rfl⟩
    refine ⟨charPerm hP h, fun i ↦ ?_⟩
    have hsub : (h * g * h₁).1.unop '' P i ⊆ h₁.1.unop '' (g.1.unop '' P (charPerm hP h i)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨g.1.unop (h.1.unop x),
        ⟨h.1.unop x, image_block_subset_charPerm hP h i ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hsurj : Function.Surjective
        (fun y : ↥(g.1.unop '' P (charPerm hP h i)) ↦
          (⟨h₁.1.unop y.1, y.1, y.2, rfl⟩ :
            ↥(h₁.1.unop '' (g.1.unop '' P (charPerm hP h i))))) := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    exact (Cardinal.mk_le_of_injective (Set.inclusion_injective hsub)).trans
      (Cardinal.mk_le_of_surjective hsurj)
  · rintro ⟨α, hα⟩
    classical
    let φ : ∀ i : I, ↥(f.1.unop '' P i) ↪ ↥(g.1.unop '' P (α i)) :=
      fun i ↦ Classical.choice ((Cardinal.le_def _ _).mp (hα i))
    let h₀ : X → X := fun x ↦
      (φ (hP.index x) ⟨f.1.unop x, x, hP.mem_index x, rfl⟩).2.choose
    have hh₀_mem : ∀ x : X, h₀ x ∈ P (α (hP.index x)) := fun x ↦
      (φ (hP.index x) ⟨f.1.unop x, x, hP.mem_index x, rfl⟩).2.choose_spec.1
    have hgh_apply : ∀ (j : I) (x : X) (hx : x ∈ P j),
        g.1.unop (h₀ x) = (φ j ⟨f.1.unop x, x, hx, rfl⟩).1 := by
      intro j x hx
      have hj : hP.index x = j := hP.mem_iff_index_eq.mp hx
      subst hj
      exact (φ (hP.index x) ⟨f.1.unop x, x, hP.mem_index x, rfl⟩).2.choose_spec.2
    let h : bijectiveCharacterSubmonoid hP := mkOfBlockMap hP h₀ α hh₀_mem
    let γ : Equiv.Perm I := α.trans (charPerm hP g)
    let β : Equiv.Perm I := γ.symm.trans (charPerm hP f)
    let h₁₀ : X → X := fun z ↦
      if hz : ∃ y : ↥(f.1.unop '' P (γ.symm (hP.index z))),
          (φ (γ.symm (hP.index z)) y).1 = z then
        hz.choose.1
      else
        hP.some (β (hP.index z))
    have hh₁₀_mem : ∀ z : X, h₁₀ z ∈ P (β (hP.index z)) := by
      intro z
      by_cases hz : ∃ y : ↥(f.1.unop '' P (γ.symm (hP.index z))),
          (φ (γ.symm (hP.index z)) y).1 = z
      · simp only [h₁₀, hz, ↓reduceDIte]
        exact image_block_subset_charPerm hP f (γ.symm (hP.index z)) hz.choose.2
      · simp only [h₁₀, hz, ↓reduceDIte]
        exact hP.some_mem (β (hP.index z))
    let h₁ : bijectiveCharacterSubmonoid hP := mkOfBlockMap hP h₁₀ β hh₁₀_mem
    refine ⟨h, h₁, ?_⟩
    ext1
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    let j : I := hP.index x
    have hx : x ∈ P j := hP.mem_index x
    let z : X := g.1.unop (h₀ x)
    have hz_mem : z ∈ P (γ j) :=
      image_block_subset_charPerm hP g (α j) ⟨h₀ x, hh₀_mem x, rfl⟩
    have hγz : γ.symm (hP.index z) = j := by
      rw [hP.mem_iff_index_eq.mp hz_mem, γ.symm_apply_apply]
    change ((h₁ : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop
      (g.1.unop (((h : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop x)) =
      f.1.unop x
    rw [unop_coe_mkOfBlockMap_apply, unop_coe_mkOfBlockMap_apply]
    change h₁₀ z = f.1.unop x
    dsimp only [h₁₀]
    rw [hγz]
    have hz_ex : ∃ y : ↥(f.1.unop '' P j), (φ j y).1 = z :=
      ⟨⟨f.1.unop x, x, hx, rfl⟩, (hgh_apply j x hx).symm⟩
    simp only [hz_ex, ↓reduceDIte]
    have heq : hz_ex.choose = ⟨f.1.unop x, x, hx, rfl⟩ :=
      (φ j).injective (Subtype.ext (hz_ex.choose_spec.trans (hgh_apply j x hx)))
    exact congrArg Subtype.val heq

/-- Quotient partial-order form $J_f \le J_g$ on `Semigroup.GreenJPoset` of
`greenJLE_bijectiveCharacterSubmonoid_iff`. -/
theorem greenJPoset_mk_le_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenJPoset.mk f ≤ GreenJPoset.mk g ↔
      ∃ α : Equiv.Perm I, ∀ i : I,
        Cardinal.mk ↥(f.1.unop '' P i) ≤ Cardinal.mk ↥(g.1.unop '' P (α i)) :=
  GreenJPoset.le_iff.trans (greenJLE_bijectiveCharacterSubmonoid_iff hP f g)

/-- In `bijectiveCharacterSubmonoid hP`, two transformations `f` and `g` are $\mathcal{J}$-related
if and only if there exist permutations `α β : Equiv.Perm I` such that
`#↥(f.1.unop '' P i) ≤ #↥(g.1.unop '' P (α i))` and
`#↥(g.1.unop '' P i) ≤ #↥(f.1.unop '' P (β i))` for every block index `i : I`. -/
theorem greenJ_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f g : bijectiveCharacterSubmonoid hP) :
    GreenJ f g ↔
      ∃ α β : Equiv.Perm I, ∀ i : I,
        Cardinal.mk ↥(f.1.unop '' P i) ≤ Cardinal.mk ↥(g.1.unop '' P (α i)) ∧
        Cardinal.mk ↥(g.1.unop '' P i) ≤ Cardinal.mk ↥(f.1.unop '' P (β i)) := by
  rw [greenJ_iff, greenJLE_bijectiveCharacterSubmonoid_iff,
    greenJLE_bijectiveCharacterSubmonoid_iff]
  exact ⟨fun ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ ↦ ⟨α, β, fun i ↦ ⟨hα i, hβ i⟩⟩,
    fun ⟨α, β, h⟩ ↦ ⟨⟨α, fun i ↦ (h i).1⟩, ⟨β, fun i ↦ (h i).2⟩⟩⟩

end GreenJSection

/-! ### 5. Block-image family $\mathcal{P}_f$ and cardinal strata $I_\kappa^f$, $n_\kappa^f$ -/

section BlockImageStrata

open scoped Function

variable {I : Type v} {X : Type u} {P : I → Set X}

/-- The family $\mathcal{P}_f = \{f(P_i) : i \in I\}$ of block images of an element
`f : bijectiveCharacterSubmonoid hP`. -/
def blockImagePartition (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    Set (Set X) :=
  Set.range fun i : I ↦ f.1.unop '' P i

lemma blockImagePartition_def (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    blockImagePartition hP f = Set.range fun i : I ↦ f.1.unop '' P i := by
  rfl

/-- Distinct indices yield disjoint block images `f.1.unop '' P i` for
`f : bijectiveCharacterSubmonoid hP`. -/
theorem pairwiseDisjoint_image_block (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) :
    Pairwise (Disjoint on fun i : I ↦ f.1.unop '' P i) :=
  fun _ _ hij ↦
    (hP.disjoint ((charPerm hP f).injective.ne hij)).mono
      (image_block_subset_charPerm hP f _) (image_block_subset_charPerm hP f _)

/-- The block-image family `blockImagePartition hP f` consists of pairwise disjoint sets. -/
theorem pairwiseDisjoint_blockImagePartition (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) : (blockImagePartition hP f).PairwiseDisjoint id := by
  rw [blockImagePartition_def]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact pairwiseDisjoint_image_block hP f (fun hij ↦ hne (hij ▸ rfl))

/-- Every set in `blockImagePartition hP f` is nonempty (`∅ ∉ blockImagePartition hP f`). -/
theorem empty_notMem_blockImagePartition (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) : ∅ ∉ blockImagePartition hP f := by
  rw [blockImagePartition_def]
  rintro ⟨i, hi⟩
  exact Set.notMem_empty (f.1.unop (hP.some i)) (hi ▸ ⟨hP.some i, hP.some_mem i, rfl⟩)

/-- The union `⋃₀ blockImagePartition hP f` equals the range of `f.1.unop`. -/
@[simp]
theorem sUnion_blockImagePartition (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) :
    ⋃₀ blockImagePartition hP f = Set.range f.1.unop := by
  let g : X → X := f.1.unop
  change ⋃₀ blockImagePartition hP f = Set.range g
  rw [blockImagePartition_def, Set.sUnion_range]
  change (⋃ i, g '' P i) = Set.range g
  rw [← Set.image_iUnion, hP.iUnion, Set.image_univ]

/-- The set of block indices $I_\kappa^f = \{i \in I : |f(P_i)| = \kappa\}$ whose image under `f`
has cardinality `κ`. -/
def blockImageCardIndexSet (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    (κ : Cardinal.{u}) : Set I :=
  {i : I | Cardinal.mk ↥(f.1.unop '' P i) = κ}

lemma blockImageCardIndexSet_def (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    (κ : Cardinal.{u}) :
    blockImageCardIndexSet hP f κ = {i : I | Cardinal.mk ↥(f.1.unop '' P i) = κ} := by
  rfl

@[simp, grind =]
theorem mem_blockImageCardIndexSet_iff (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) (κ : Cardinal.{u}) {i : I} :
    i ∈ blockImageCardIndexSet hP f κ ↔ Cardinal.mk ↥(f.1.unop '' P i) = κ := by
  rfl

/-- The cardinality $n_\kappa^f = |I_\kappa^f|$ of the set of blocks whose image under `f` has
cardinality `κ`. -/
noncomputable def blockImageCardCount (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) (κ : Cardinal.{u}) : Cardinal.{v} :=
  Cardinal.mk ↥(blockImageCardIndexSet hP f κ)

lemma blockImageCardCount_def (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP)
    (κ : Cardinal.{u}) :
    blockImageCardCount hP f κ = Cardinal.mk ↥(blockImageCardIndexSet hP f κ) := by
  rfl

@[simp]
theorem blockImageCardIndexSet_zero (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) : blockImageCardIndexSet hP f 0 = ∅ := by
  ext i
  simp only [mem_blockImageCardIndexSet_iff, Set.mem_empty_iff_false, iff_false]
  have : Nonempty ↥(f.1.unop '' P i) :=
    ⟨⟨f.1.unop (hP.some i), hP.some i, hP.some_mem i, rfl⟩⟩
  exact Cardinal.mk_ne_zero _

@[simp]
theorem blockImageCardCount_zero (hP : IndexedPartition P)
    (f : bijectiveCharacterSubmonoid hP) : blockImageCardCount hP f 0 = 0 := by
  rw [blockImageCardCount_def, blockImageCardIndexSet_zero, Cardinal.mk_eq_zero_iff]
  infer_instance

end BlockImageStrata

end Papers.arxiv_2212_14239
