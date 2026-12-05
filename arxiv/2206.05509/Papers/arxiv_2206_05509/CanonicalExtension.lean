module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguang Zhao,
   "Correspondence and Canonicity Theory of Quasi-Inequalities and \Pi_2-Statements
   in Modal Subordination Algebras", arXiv:2206.05509 (v1),
   https://arxiv.org/abs/2206.05509. Original paper copyright (c) 2022 Zhiguang Zhao,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.BooleanAlgebra.StoneDuality

/-!
# Canonical Extensions of Boolean Algebras and Order-Preserving Maps

This module formalizes canonical extensions of Boolean algebras and $\sigma$- and $\pi$-extensions
of unary and contravariant-covariant binary maps for the correspondence and canonicity theory of
modal subordination algebras (`arXiv:2206.05509v1`, Section 2.3).

Given a Boolean algebra `B` and a complete Boolean algebra `Bδ` equipped with a bounded lattice
homomorphism `emb : BoundedLatticeHom B Bδ`, we define the families of closed elements
`CanExt.closedElements emb` ($\mathsf{K}(B^\delta)$) and open elements
`CanExt.openElements emb` ($\mathsf{O}(B^\delta)$), characterize canonical extensions via
subalgebra embedding, denseness, and compactness (`CanExt.IsCanonicalExtension`), recover
`Set.range emb` as the clopen elements `closedElements emb ∩ openElements emb`, construct the
power-set canonical extension `StoneSpectrum.setEmbedding B` into the complete atomic Boolean
algebra `Set (StoneSpectrum B)` (identifying closed and open elements with closed and open subsets
of `StoneSpectrum B`), and prove uniqueness of canonical extensions up to order isomorphism
commuting with the embeddings (`CanExt.canonicalExtensionOrderIso`), together with atomicity
of every canonical extension.

We then formalize the $\sigma$- and $\pi$-extensions `CanExt.sigmaExt` and
`CanExt.piExt` of maps `f : A → B`, prove monotonicity, extension of `f`, and
`sigmaExt ≤ piExt`, and prove smoothness (`sigmaExt = piExt`) and complete join preservation for
normal finitely additive operators. Finally, we formalize the contravariant-covariant binary
$\pi$-extension `CanExt.piExtBinaryOp` and prove that it extends antitone-monotone binary
operations, reverses arbitrary joins in its first argument, and preserves arbitrary meets in its
second argument whenever `g` converts finite joins in its first argument and finite meets in its
second argument into meets.

## Main declarations

- `CanExt.closedElements`, `CanExt.openElements`: closed ($\mathsf{K}(B^\delta)$)
  and open ($\mathsf{O}(B^\delta)$) elements of a completion `Bδ` relative to `emb`.
- `CanExt.IsCanonicalExtension`: predicate class characterizing canonical extensions of a
  Boolean algebra via subalgebra injectivity, join-of-meets and meet-of-joins denseness, and
  compactness.
- `CanExt.emb_le_iff`, `CanExt.closedElements_inter_openElements`: order-embedding
  reflection and clopen recovery
  $\mathsf{K}(B^\delta) \cap \mathsf{O}(B^\delta) = \mathrm{range}(e)$.
- `CanExt.closedElements_setEmbedding`, `CanExt.openElements_setEmbedding`,
  `CanExt.instIsCanonicalExtensionSetEmbedding`,
  `CanExt.isAtomic_set_stoneSpectrum`: topological characterization of closed and open
  elements and canonical extension and atomicity properties of `StoneSpectrum.setEmbedding B`.
- `CanExt.atomOf`, `CanExt.stoneSetOrderIso`,
  `CanExt.canonicalExtensionOrderIso`, `CanExt.IsCanonicalExtension.isAtomic`:
  ultrafilter atoms in an arbitrary canonical extension, canonical order isomorphism
  `Set (StoneSpectrum B) ≃o Bδ`, uniqueness `Bδ₁ ≃o Bδ₂` commuting with the embeddings, and
  atomicity of every canonical extension.
- `CanExt.sigmaExt`, `CanExt.piExt`, `CanExt.sigmaExt_emb`,
  `CanExt.piExt_emb`, `CanExt.sigmaExt_le_piExt`,
  `CanExt.sigmaExt_eq_piExt`, `CanExt.sigmaExt_sSup`: unary $\sigma$- and
  $\pi$-extensions, smoothness, and complete join preservation for normal finitely additive maps.
- `CanExt.piExtBinaryOp`, `CanExt.piExtBinaryOp_emb`,
  `CanExt.piExtBinaryOp_sSup_left`, `CanExt.piExtBinaryOp_sInf_right`,
  `CanExt.piExtBinaryOp_eq_top_iff`: contravariant-covariant binary $\pi$-extension and its
  complete join-reversing and complete meet-preserving properties.

## Source correspondence

Corresponds to `arXiv:2206.05509v1`, Section 2.3:

- Section 2.3.1, Definition 14 and surrounding
  characterizations: `CanExt.closedElements`, `CanExt.openElements`,
  `CanExt.IsCanonicalExtension`, `CanExt.IsCanonicalExtension.of_finset_inf_le_sup`,
  `CanExt.emb_le_iff`, `CanExt.closedElements_inter_openElements`,
  `CanExt.closedElements_setEmbedding`, `CanExt.openElements_setEmbedding`,
  `CanExt.instIsCanonicalExtensionSetEmbedding`,
  `CanExt.isAtomic_set_stoneSpectrum`, `CanExt.IsCanonicalExtension.isAtomic`,
  `CanExt.stoneSetOrderIso`, `CanExt.canonicalExtensionOrderIso`.
- Section 2.3.2, Definition 15:
  `CanExt.sigmaExt`, `CanExt.piExt`, `CanExt.sigmaExt_mono`,
  `CanExt.piExt_mono`, `CanExt.sigmaExt_emb`, `CanExt.piExt_emb`,
  `CanExt.sigmaExt_le_piExt`.
- Section 2.3.3, smoothness remark and Proposition 16:
  `CanExt.sigmaExt_eq_piExt`, `CanExt.sigmaExt_sSup`,
  `CanExt.sigmaExt_sSup_eq_sSup_image`, `CanExt.piExtBinaryOp`,
  `CanExt.piExtBinaryOp_emb`, `CanExt.piExtBinaryOp_sSup_left`,
  `CanExt.piExtBinaryOp_sInf_right`, `CanExt.piExtBinaryOp_eq_top_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_05509.CanExt

/-! ### Closed and open elements of a Boolean completion -/

section ClosedOpenElements

variable {B Bδ : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]

/-- The set $\mathsf{K}(B^\delta)$ of closed elements of `Bδ` relative to `emb : B → Bδ`, namely
elements expressible as infima of subsets of `emb '' S` for `S : Set B`. -/
def closedElements (emb : BoundedLatticeHom B Bδ) : Set Bδ :=
  {x : Bδ | ∃ S : Set B, x = ⨅ a ∈ S, emb a}

/-- Definitional unfolding of `CanExt.closedElements`. -/
lemma closedElements_def (emb : BoundedLatticeHom B Bδ) :
    closedElements emb = {x : Bδ | ∃ S : Set B, x = ⨅ a ∈ S, emb a} := rfl

@[simp, grind =]
lemma mem_closedElements_iff {emb : BoundedLatticeHom B Bδ} {x : Bδ} :
    x ∈ closedElements emb ↔ ∃ S : Set B, x = ⨅ a ∈ S, emb a := Iff.rfl

/-- The set $\mathsf{O}(B^\delta)$ of open elements of `Bδ` relative to `emb : B → Bδ`, namely
elements expressible as suprema of subsets of `emb '' S` for `S : Set B`. -/
def openElements (emb : BoundedLatticeHom B Bδ) : Set Bδ :=
  {y : Bδ | ∃ S : Set B, y = ⨆ a ∈ S, emb a}

/-- Definitional unfolding of `CanExt.openElements`. -/
lemma openElements_def (emb : BoundedLatticeHom B Bδ) :
    openElements emb = {y : Bδ | ∃ S : Set B, y = ⨆ a ∈ S, emb a} := rfl

@[simp, grind =]
lemma mem_openElements_iff {emb : BoundedLatticeHom B Bδ} {y : Bδ} :
    y ∈ openElements emb ↔ ∃ S : Set B, y = ⨆ a ∈ S, emb a := Iff.rfl

/-- Every embedded element `emb a` is closed in `Bδ`. -/
theorem emb_mem_closedElements (emb : BoundedLatticeHom B Bδ) (a : B) :
    emb a ∈ closedElements emb := ⟨{a}, by simp⟩

/-- Every embedded element `emb a` is open in `Bδ`. -/
theorem emb_mem_openElements (emb : BoundedLatticeHom B Bδ) (a : B) :
    emb a ∈ openElements emb := ⟨{a}, by simp⟩

/-- The top element `⊤` is closed in `Bδ` (as the empty infimum). -/
theorem top_mem_closedElements (emb : BoundedLatticeHom B Bδ) : ⊤ ∈ closedElements emb :=
  ⟨∅, by simp⟩

/-- The bottom element `⊥` is closed in `Bδ`. -/
theorem bot_mem_closedElements (emb : BoundedLatticeHom B Bδ) : ⊥ ∈ closedElements emb := by
  simpa using emb_mem_closedElements emb ⊥

/-- The bottom element `⊥` is open in `Bδ` (as the empty supremum). -/
theorem bot_mem_openElements (emb : BoundedLatticeHom B Bδ) : ⊥ ∈ openElements emb :=
  ⟨∅, by simp⟩

/-- The top element `⊤` is open in `Bδ`. -/
theorem top_mem_openElements (emb : BoundedLatticeHom B Bδ) : ⊤ ∈ openElements emb := by
  simpa using emb_mem_openElements emb ⊤

/-- Complementation swaps closed elements and open elements: `xᶜ` is open iff `x` is closed. -/
@[grind =]
theorem compl_mem_openElements_iff {emb : BoundedLatticeHom B Bδ} {x : Bδ} :
    xᶜ ∈ openElements emb ↔ x ∈ closedElements emb := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨compl '' S, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨compl '' S, ?_⟩⟩
  · calc
      x = xᶜᶜ := (compl_compl x).symm
      _ = (⨆ a ∈ S, emb a)ᶜ := by rw [hS]
      _ = ⨅ a ∈ S, (emb a)ᶜ := by simp only [compl_iSup]
      _ = ⨅ a ∈ S, emb aᶜ := by simp_rw [← map_compl]
      _ = ⨅ b ∈ compl '' S, emb b := iInf_image.symm
  · calc
      xᶜ = (⨅ a ∈ S, emb a)ᶜ := by rw [hS]
      _ = ⨆ a ∈ S, (emb a)ᶜ := by simp only [compl_iInf]
      _ = ⨆ a ∈ S, emb aᶜ := by simp_rw [← map_compl]
      _ = ⨆ b ∈ compl '' S, emb b := iSup_image.symm

/-- Complementation swaps open elements and closed elements: `yᶜ` is closed iff `y` is open. -/
@[grind =]
theorem compl_mem_closedElements_iff {emb : BoundedLatticeHom B Bδ} {y : Bδ} :
    yᶜ ∈ closedElements emb ↔ y ∈ openElements emb := by
  rw [← compl_mem_openElements_iff, compl_compl]

/-- Canonical representation of any closed element `x` as the infimum of all `emb a` above `x`. -/
theorem eq_biInf_of_mem_closedElements {emb : BoundedLatticeHom B Bδ} {x : Bδ}
    (hx : x ∈ closedElements emb) : x = ⨅ (a : B) (_ : x ≤ emb a), emb a := by
  obtain ⟨S, rfl⟩ := hx
  exact le_antisymm (le_iInf₂ fun a ha ↦ ha) (le_iInf₂ fun a haS ↦ iInf₂_le a (biInf_le emb haS))

/-- Canonical representation of any open element `y` as the supremum of all `emb a` below `y`. -/
theorem eq_biSup_of_mem_openElements {emb : BoundedLatticeHom B Bδ} {y : Bδ}
    (hy : y ∈ openElements emb) : y = ⨆ (a : B) (_ : emb a ≤ y), emb a := by
  obtain ⟨S, rfl⟩ := hy
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ ha)
  exact iSup₂_le fun a haS ↦
    le_iSup₂ (f := fun (b : B) (_ : emb b ≤ ⨆ c ∈ S, emb c) ↦ emb b) a (le_biSup emb haS)

private lemma map_finset_inf_id (emb : BoundedLatticeHom B Bδ) (s : Finset B) :
    emb (s.inf id) = s.inf emb := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => simp [ih]

private lemma map_finset_sup_id (emb : BoundedLatticeHom B Bδ) (s : Finset B) :
    emb (s.sup id) = s.sup emb := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih => simp [ih]

end ClosedOpenElements

/-! ### Canonical extensions of Boolean algebras -/

section CanonicalExtension

variable {B Bδ : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]

/-- A bounded lattice homomorphism `emb : BoundedLatticeHom B Bδ` into a complete Boolean algebra
`Bδ` exhibits `Bδ` as a canonical extension of `B` if `emb` embeds `B` injectively as a
sub-Boolean algebra, every element of `Bδ` is both a supremum of closed elements and an infimum of
open elements (denseness), and every inequality `⨅ x ∈ X, emb x ≤ ⨆ y ∈ Y, emb y` is witnessed on
finite subsets `X₀ ⊆ X` and `Y₀ ⊆ Y` (compactness). -/
class IsCanonicalExtension (emb : BoundedLatticeHom B Bδ) : Prop where
  /-- `emb` embeds `B` injectively as a sub-Boolean algebra of `Bδ`. -/
  injective : Function.Injective emb
  /-- Denseness (join of meets): every element of `Bδ` is a supremum of closed elements. -/
  join_of_meets : ∀ u : Bδ, ∃ K ⊆ closedElements emb, u = sSup K
  /-- Denseness (meet of joins): every element of `Bδ` is an infimum of open elements. -/
  meet_of_joins : ∀ u : Bδ, ∃ O ⊆ openElements emb, u = sInf O
  /-- Compactness: whenever an infimum over `X ⊆ B` lies below a supremum over `Y ⊆ B`, finite
  subsets `X₀ ⊆ X` and `Y₀ ⊆ Y` already satisfy `X₀.inf emb ≤ Y₀.sup emb`. -/
  isCompact : ∀ X Y : Set B, (⨅ x ∈ X, emb x) ≤ (⨆ y ∈ Y, emb y) →
    ∃ (X₀ Y₀ : Finset B), (↑X₀ : Set B) ⊆ X ∧ (↑Y₀ : Set B) ⊆ Y ∧ X₀.inf emb ≤ Y₀.sup emb

/-- Definitional characterization of `CanExt.IsCanonicalExtension`. -/
theorem isCanonicalExtension_iff {emb : BoundedLatticeHom B Bδ} :
    IsCanonicalExtension emb ↔
      Function.Injective emb ∧
      (∀ u : Bδ, ∃ K ⊆ closedElements emb, u = sSup K) ∧
      (∀ u : Bδ, ∃ O ⊆ openElements emb, u = sInf O) ∧
      (∀ X Y : Set B, (⨅ x ∈ X, emb x) ≤ (⨆ y ∈ Y, emb y) →
        ∃ (X₀ Y₀ : Finset B), (↑X₀ : Set B) ⊆ X ∧ (↑Y₀ : Set B) ⊆ Y ∧
          X₀.inf emb ≤ Y₀.sup emb) :=
  ⟨fun h ↦ ⟨h.injective, h.join_of_meets, h.meet_of_joins, h.isCompact⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Alternate constructor for `CanExt.IsCanonicalExtension` when compactness is stated in
`B` as `X₀.inf id ≤ Y₀.sup id`, which automatically implies `Function.Injective emb`. -/
theorem IsCanonicalExtension.of_finset_inf_le_sup {emb : BoundedLatticeHom B Bδ}
    (hjoin : ∀ u : Bδ, ∃ K ⊆ closedElements emb, u = sSup K)
    (hmeet : ∀ u : Bδ, ∃ O ⊆ openElements emb, u = sInf O)
    (hcomp : ∀ X Y : Set B, (⨅ x ∈ X, emb x) ≤ (⨆ y ∈ Y, emb y) →
      ∃ (X₀ Y₀ : Finset B), (↑X₀ : Set B) ⊆ X ∧ (↑Y₀ : Set B) ⊆ Y ∧ X₀.inf id ≤ Y₀.sup id) :
    IsCanonicalExtension emb where
  injective a b hab := by
    have hle : ∀ {x y : B}, emb x ≤ emb y → x ≤ y := fun {x y} hxy ↦ by
      obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := hcomp {x} {y} (by simpa using hxy)
      have hx : x ≤ X₀.inf id := Finset.le_inf fun z hz ↦
        (Set.mem_singleton_iff.mp (hX₀ hz)) ▸ le_rfl
      have hy : Y₀.sup id ≤ y := Finset.sup_le fun z hz ↦
        (Set.mem_singleton_iff.mp (hY₀ hz)) ▸ le_rfl
      exact hx.trans (hfin.trans hy)
    exact le_antisymm (hle hab.le) (hle hab.ge)
  join_of_meets := hjoin
  meet_of_joins := hmeet
  isCompact X Y hXY := by
    obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := hcomp X Y hXY
    refine ⟨X₀, Y₀, hX₀, hY₀, ?_⟩
    rw [← map_finset_inf_id, ← map_finset_sup_id]
    exact OrderHomClass.mono emb hfin

/-- A canonical extension embedding reflects and preserves the partial order on `B`. -/
theorem emb_le_iff {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb] {a b : B} :
    emb a ≤ emb b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono emb h⟩
  rw [← inf_eq_left] at h ⊢
  rw [← map_inf] at h
  exact IsCanonicalExtension.injective h

/-- Compactness in `B`: in any canonical extension, `⨅ x ∈ X, emb x ≤ ⨆ y ∈ Y, emb y` implies
`X₀.inf id ≤ Y₀.sup id` in `B` for some finite `X₀ ⊆ X` and `Y₀ ⊆ Y`. -/
theorem exists_finset_inf_id_le_sup_id {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    {X Y : Set B} (hXY : (⨅ x ∈ X, emb x) ≤ (⨆ y ∈ Y, emb y)) :
    ∃ (X₀ Y₀ : Finset B), (↑X₀ : Set B) ⊆ X ∧ (↑Y₀ : Set B) ⊆ Y ∧ X₀.inf id ≤ Y₀.sup id := by
  obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := IsCanonicalExtension.isCompact X Y hXY
  rw [← map_finset_inf_id, ← map_finset_sup_id, emb_le_iff] at hfin
  exact ⟨X₀, Y₀, hX₀, hY₀, hfin⟩

/-- Clopen interpolation: whenever `x` is closed, `y` is open, and `x ≤ y` in a canonical
extension, there exists `c : B` such that `x ≤ emb c` and `emb c ≤ y`. -/
theorem exists_emb_mem_Icc_of_closed_le_open {emb : BoundedLatticeHom B Bδ}
    [IsCanonicalExtension emb] {x y : Bδ}
    (hx : x ∈ closedElements emb) (hy : y ∈ openElements emb) (hxy : x ≤ y) :
    ∃ c : B, x ≤ emb c ∧ emb c ≤ y := by
  obtain ⟨X, rfl⟩ := hx
  obtain ⟨Y, rfl⟩ := hy
  obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := IsCanonicalExtension.isCompact X Y hxy
  refine ⟨X₀.inf id, ?_, ?_⟩
  · rw [map_finset_inf_id, Finset.inf_eq_iInf]
    exact le_iInf₂ fun a ha ↦ biInf_le emb (hX₀ ha)
  · rw [map_finset_inf_id]
    refine hfin.trans ?_
    rw [Finset.sup_eq_iSup]
    exact iSup₂_le fun b hb ↦ le_biSup emb (hY₀ hb)

/-- Clopen recovery: in any canonical extension `emb : BoundedLatticeHom B Bδ`, the elements that
are simultaneously closed and open are precisely the elements of `Set.range emb`. -/
theorem closedElements_inter_openElements (emb : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension emb] :
    closedElements emb ∩ openElements emb = Set.range emb := by
  ext u
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, ?_⟩
  · obtain ⟨c, huc, hcu⟩ := exists_emb_mem_Icc_of_closed_le_open hx hy le_rfl
    exact ⟨c, le_antisymm hcu huc⟩
  · rintro ⟨a, rfl⟩
    exact ⟨emb_mem_closedElements emb a, emb_mem_openElements emb a⟩

end CanonicalExtension

/-! ### Stone spectrum canonical extension, perfection, and uniqueness -/

section StoneCanonicalExtension

variable {B : Type*} [BooleanAlgebra B]

variable (B) in
/-- The open elements of `Set (StoneSpectrum B)` relative to `StoneSpectrum.setEmbedding B` are
precisely the open subsets of `StoneSpectrum B`. -/
theorem openElements_setEmbedding :
    openElements (StoneSpectrum.setEmbedding B) = {U : Set (StoneSpectrum B) | IsOpen U} := by
  ext U
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro ⟨S, rfl⟩
    change IsOpen (⨆ a ∈ S, StoneSpectrum.setEmbedding B a)
    rw [Set.iSup_eq_iUnion]
    simp_rw [Set.iSup_eq_iUnion, StoneSpectrum.setEmbedding_apply]
    exact isOpen_biUnion fun a _ ↦ StoneSpectrum.isOpen_basicSet a
  · refine ⟨{a : B | StoneSpectrum.basicSet a ⊆ U}, ?_⟩
    ext x
    simp_rw [Set.iSup_eq_iUnion, StoneSpectrum.setEmbedding_apply, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine ⟨fun hxU ↦ ?_, fun ⟨a, haU, hxa⟩ ↦ haU hxa⟩
    obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hxU hU
    exact ⟨a, haU, hxa⟩

variable (B) in
/-- The closed elements of `Set (StoneSpectrum B)` relative to `StoneSpectrum.setEmbedding B` are
precisely the closed subsets of `StoneSpectrum B`. -/
theorem closedElements_setEmbedding :
    closedElements (StoneSpectrum.setEmbedding B) = {K : Set (StoneSpectrum B) | IsClosed K} := by
  ext K
  rw [← compl_mem_openElements_iff, openElements_setEmbedding]
  change IsOpen Kᶜ ↔ IsClosed K
  exact isOpen_compl_iff

/-- Every singleton `{U}` in `StoneSpectrum B` equals the intersection of the basic Stone sets of
all elements belonging to `U`. -/
theorem singleton_eq_biInf_setEmbedding (U : StoneSpectrum B) :
    ({U} : Set (StoneSpectrum B)) = ⨅ a ∈ (U : Set B), StoneSpectrum.setEmbedding B a := by
  ext V
  simp_rw [Set.mem_singleton_iff, Set.iInf_eq_iInter, StoneSpectrum.setEmbedding_apply,
    Set.mem_iInter, StoneSpectrum.mem_basicSet, SetLike.mem_coe]
  refine ⟨fun h a ha ↦ h ▸ ha, fun h ↦ ?_⟩
  exact (StoneSpectrum.ext <| Order.PFilter.eq_of_le_of_isPrime U.isPrime V.isPrime.isProper
    fun a ha ↦ h a ha).symm

/-- Existence of canonical extensions: Stone's power-set representation
`StoneSpectrum.setEmbedding B` makes `Set (StoneSpectrum B)` a canonical extension of `B`. -/
instance instIsCanonicalExtensionSetEmbedding :
    IsCanonicalExtension (StoneSpectrum.setEmbedding B) where
  injective := StoneSpectrum.setEmbedding_injective
  join_of_meets S := by
    refine ⟨(fun U : StoneSpectrum B ↦ ({U} : Set (StoneSpectrum B))) '' S, ?_, ?_⟩
    · rintro _ ⟨U, -, rfl⟩
      exact ⟨(U : Set B), singleton_eq_biInf_setEmbedding U⟩
    · ext V
      simp
  meet_of_joins S := by
    refine ⟨(fun U : StoneSpectrum B ↦ ({U} : Set (StoneSpectrum B))ᶜ) '' Sᶜ, ?_, ?_⟩
    · rintro _ ⟨U, -, rfl⟩
      rw [compl_mem_openElements_iff]
      exact ⟨(U : Set B), singleton_eq_biInf_setEmbedding U⟩
    · ext V
      simp only [Set.sInf_eq_sInter, Set.sInter_image, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      exact ⟨fun hV i hi hVi ↦ hi (hVi ▸ hV),
        fun h ↦ Classical.byContradiction fun hV ↦ h V hV rfl⟩
  isCompact X Y hXY := by
    let K : Set (StoneSpectrum B) := ⋂ x ∈ X, StoneSpectrum.basicSet x
    have hKclosed : IsClosed K := isClosed_biInter fun x _ ↦ StoneSpectrum.isClosed_basicSet x
    have hcov₁ : K ⊆ ⋃ y ∈ Y, StoneSpectrum.basicSet y := by
      intro U hU
      have hU' : U ∈ ⨅ x ∈ X, StoneSpectrum.setEmbedding B x := by
        simpa [K, StoneSpectrum.setEmbedding_apply] using hU
      have hUY : U ∈ ⨆ y ∈ Y, StoneSpectrum.setEmbedding B y := hXY hU'
      simpa [StoneSpectrum.setEmbedding_apply] using hUY
    obtain ⟨Y₀s, hY₀sub, hY₀fin, hY₀cov⟩ := hKclosed.isCompact.elim_finite_subcover_image
      (fun y _ ↦ StoneSpectrum.isOpen_basicSet y) hcov₁
    let F : Set (StoneSpectrum B) := (⋃ y ∈ Y₀s, StoneSpectrum.basicSet y)ᶜ
    have hFclosed : IsClosed F :=
      (isOpen_biUnion fun y _ ↦ StoneSpectrum.isOpen_basicSet y).isClosed_compl
    have hcov₂ : F ⊆ ⋃ x ∈ X, (StoneSpectrum.basicSet x)ᶜ := by
      intro U hUF
      have hnotK : U ∉ K := fun hUK ↦ hUF (hY₀cov hUK)
      simp only [K, Set.mem_iInter, not_forall] at hnotK
      obtain ⟨x, hxX, hxU⟩ := hnotK
      exact Set.mem_biUnion hxX hxU
    obtain ⟨X₀s, hX₀sub, hX₀fin, hX₀cov⟩ := hFclosed.isCompact.elim_finite_subcover_image
      (fun x _ ↦ (StoneSpectrum.isClosed_basicSet x).isOpen_compl) hcov₂
    refine ⟨hX₀fin.toFinset, hY₀fin.toFinset, by simpa using hX₀sub, by simpa using hY₀sub,
      fun U hU ↦ ?_⟩
    rw [Finset.inf_eq_iInf] at hU
    rw [Finset.sup_eq_iSup]
    simp_rw [Set.iInf_eq_iInter, StoneSpectrum.setEmbedding_apply, Set.mem_iInter,
      Set.Finite.mem_toFinset] at hU
    simp_rw [Set.iSup_eq_iUnion, StoneSpectrum.setEmbedding_apply, Set.mem_iUnion,
      Set.Finite.mem_toFinset]
    by_contra hnotY₀
    have hUF : U ∈ F := by
      simpa [F, Set.mem_iUnion] using hnotY₀
    have hUX₀ : U ∈ ⋃ x ∈ X₀s, (StoneSpectrum.basicSet x)ᶜ := hX₀cov hUF
    simp only [Set.mem_iUnion, Set.mem_compl_iff] at hUX₀
    obtain ⟨x, hxX₀, hnotx⟩ := hUX₀
    exact hnotx (hU x hxX₀)

variable (B) in
/-- `Set (StoneSpectrum B)` is an atomic Boolean algebra (hence a complete atomic Boolean
algebra). -/
theorem isAtomic_set_stoneSpectrum :
    IsAtomic (Set (StoneSpectrum B)) := inferInstance

end StoneCanonicalExtension

section UniquenessAndAtoms

variable {B Bδ Bδ₁ Bδ₂ : Type*} [BooleanAlgebra B]
  [CompleteBooleanAlgebra Bδ] [CompleteBooleanAlgebra Bδ₁] [CompleteBooleanAlgebra Bδ₂]

private lemma finset_inf_mem_pfilter {F : Order.PFilter B} (s : Finset B)
    (hs : (↑s : Set B) ⊆ (F : Set B)) : s.inf id ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact F.top_mem
  | insert a t _ ih =>
    rw [Finset.inf_insert, id_eq]
    exact F.inf_mem (hs (Finset.mem_insert_self a t))
      (ih ((Finset.coe_subset.mpr (Finset.subset_insert a t)).trans hs))

private lemma finset_sup_mem_ideal {I : Order.Ideal B} (s : Finset B)
    (hs : (↑s : Set B) ⊆ (I : Set B)) : s.sup id ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => exact I.bot_mem
  | insert a t _ ih =>
    rw [Finset.sup_insert, id_eq]
    exact I.sup_mem (hs (Finset.mem_insert_self a t))
      (ih ((Finset.coe_subset.mpr (Finset.subset_insert a t)).trans hs))

/-- The closed atom $\bigwedge_{a \in U} e(a) \in B^\delta$ associated with an ultrafilter
`U : StoneSpectrum B`. -/
def atomOf (emb : BoundedLatticeHom B Bδ) (U : StoneSpectrum B) : Bδ :=
  ⨅ a ∈ (U : Set B), emb a

/-- Definitional unfolding of `CanExt.atomOf`. -/
lemma atomOf_def (emb : BoundedLatticeHom B Bδ) (U : StoneSpectrum B) :
    atomOf emb U = ⨅ a ∈ (U : Set B), emb a := rfl

/-- Every `atomOf emb U` is a closed element of `Bδ`. -/
theorem atomOf_mem_closedElements (emb : BoundedLatticeHom B Bδ) (U : StoneSpectrum B) :
    atomOf emb U ∈ closedElements emb := ⟨(U : Set B), rfl⟩

/-- In a canonical extension, `atomOf emb U ≤ emb a` holds if and only if `a ∈ U`. -/
@[simp, grind =]
theorem atomOf_le_emb_iff {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    {U : StoneSpectrum B} {a : B} : atomOf emb U ≤ emb a ↔ a ∈ U := by
  refine ⟨fun h ↦ ?_, fun ha ↦ biInf_le emb ha⟩
  have h' : (⨅ x ∈ (U : Set B), emb x) ≤ (⨆ y ∈ ({a} : Set B), emb y) := by simpa [atomOf] using h
  obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := exists_finset_inf_id_le_sup_id h'
  have hy : Y₀.sup id ≤ a := Finset.sup_le fun z hz ↦
    (Set.mem_singleton_iff.mp (hY₀ hz)) ▸ le_rfl
  exact U.mem_of_le (hfin.trans hy) (finset_inf_mem_pfilter X₀ hX₀)

/-- In a canonical extension, every ultrafilter meet `atomOf emb U` is nonzero. -/
theorem atomOf_ne_bot {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    (U : StoneSpectrum B) : atomOf emb U ≠ ⊥ := by
  intro hbot
  have hle : atomOf emb U ≤ emb ⊥ := by simp [hbot]
  exact U.bot_notMem (atomOf_le_emb_iff.mp hle)

/-- Distinct points of `StoneSpectrum B` determine disjoint closed elements `atomOf emb U`. -/
theorem disjoint_atomOf_of_ne {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    {U V : StoneSpectrum B} (hUV : U ≠ V) : Disjoint (atomOf emb U) (atomOf emb V) := by
  rw [disjoint_iff]
  have hnotle : ¬ U.toPFilter ≤ V.toPFilter := fun hle ↦
    hUV (StoneSpectrum.ext <| Order.PFilter.eq_of_le_of_isPrime U.isPrime V.isPrime.isProper hle)
  obtain ⟨a, haU, haV⟩ : ∃ a ∈ U, a ∉ V := by
    by_contra! hall
    exact hnotle fun a ha ↦ hall a ha
  have hle₁ : atomOf emb U ≤ emb a := atomOf_le_emb_iff.mpr haU
  have hle₂ : atomOf emb V ≤ (emb a)ᶜ := by
    rw [← map_compl]
    exact atomOf_le_emb_iff.mpr (V.compl_mem_iff.mpr haV)
  exact le_bot_iff.mp ((inf_le_inf hle₁ hle₂).trans (by simp))

/-- `CanExt.atomOf emb` is injective for any canonical extension `emb`. -/
theorem atomOf_injective (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb] :
    Function.Injective (atomOf emb) := by
  intro U V hUV
  by_contra hne
  have hdisj := disjoint_atomOf_of_ne (emb := emb) hne
  rw [hUV, disjoint_self] at hdisj
  exact atomOf_ne_bot V hdisj

private lemma eq_biSup_atomOf_of_mem_closedElements {emb : BoundedLatticeHom B Bδ}
    [IsCanonicalExtension emb] {x : Bδ} (hx : x ∈ closedElements emb) :
    x = ⨆ (U : StoneSpectrum B) (_ : atomOf emb U ≤ x), atomOf emb U := by
  obtain ⟨S, rfl⟩ := hx
  let w : Bδ := ⨆ (U : StoneSpectrum B) (_ : atomOf emb U ≤ ⨅ a ∈ S, emb a), atomOf emb U
  refine le_antisymm ?_ (iSup₂_le fun _ hUx ↦ hUx)
  obtain ⟨O, hO, hwO⟩ := IsCanonicalExtension.meet_of_joins (emb := emb) w
  change _ ≤ w
  rw [hwO]
  refine le_sInf fun y hyO ↦ ?_
  have hwy : w ≤ y := hwO ▸ sInf_le hyO
  obtain ⟨T, rfl⟩ := hO hyO
  by_contra hnotle
  classical
  let F : Order.PFilter B := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def
      (F := {a : B | ∃ X₀ : Finset B, (↑X₀ : Set B) ⊆ S ∧ X₀.inf id ≤ a})
      ⟨⊤, ∅, by simp, by simp⟩
      (fun a₁ ⟨X₁, hX₁, ha₁⟩ a₂ ⟨X₂, hX₂, ha₂⟩ ↦
        ⟨a₁ ⊓ a₂, ⟨X₁ ∪ X₂, by simp [hX₁, hX₂], by
          rw [Finset.inf_union]
          exact inf_le_inf ha₁ ha₂⟩, inf_le_left, inf_le_right⟩)
      (fun hab ⟨X₀, hX₀, ha⟩ ↦ ⟨X₀, hX₀, ha.trans hab⟩)
  let I : Order.Ideal B :=
    { carrier := {b : B | ∃ Y₀ : Finset B, (↑Y₀ : Set B) ⊆ T ∧ b ≤ Y₀.sup id}
      lower' := fun _ _ hab ⟨Y₀, hY₀, hb⟩ ↦ ⟨Y₀, hY₀, hab.trans hb⟩
      nonempty' := ⟨⊥, ∅, by simp, by simp⟩
      directed' := fun b₁ ⟨Y₁, hY₁, hb₁⟩ b₂ ⟨Y₂, hY₂, hb₂⟩ ↦
        ⟨b₁ ⊔ b₂, ⟨Y₁ ∪ Y₂, by simp [hY₁, hY₂], by
          rw [Finset.sup_union]
          exact sup_le_sup hb₁ hb₂⟩, le_sup_left, le_sup_right⟩ }
  have hdisj : Disjoint (F : Set B) (I : Set B) := by
    rw [Set.disjoint_left]
    rintro c ⟨X₀, hX₀, hcX⟩ ⟨Y₀, hY₀, hcY⟩
    apply hnotle
    have hfin : emb (X₀.inf id) ≤ emb (Y₀.sup id) := OrderHomClass.mono emb (hcX.trans hcY)
    rw [map_finset_inf_id, map_finset_sup_id, Finset.inf_eq_iInf, Finset.sup_eq_iSup] at hfin
    have hleft : (⨅ a ∈ S, emb a) ≤ ⨅ a ∈ X₀, emb a :=
      le_iInf₂ fun a ha ↦ biInf_le emb (hX₀ (Finset.mem_coe.mpr ha))
    have hright : (⨆ b ∈ Y₀, emb b) ≤ ⨆ b ∈ T, emb b :=
      iSup₂_le fun b hb ↦ le_biSup emb (hY₀ (Finset.mem_coe.mpr hb))
    exact hleft.trans (hfin.trans hright)
  obtain ⟨P, hP, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  let U : StoneSpectrum B := ⟨P, hP⟩
  have hUx : atomOf emb U ≤ ⨅ a ∈ S, emb a :=
    le_iInf₂ fun a haS ↦ atomOf_le_emb_iff.mpr (hFP ⟨{a}, by simpa using haS, by simp⟩)
  have hUy : atomOf emb U ≤ ⨆ b ∈ T, emb b :=
    (le_iSup₂ (f := fun (V : StoneSpectrum B) (_ : atomOf emb V ≤ ⨅ a ∈ S, emb a) ↦ atomOf emb V)
      U hUx).trans hwy
  obtain ⟨X₀, Y₀, hX₀U, hY₀T, hfin⟩ := exists_finset_inf_id_le_sup_id hUy
  exact Set.disjoint_left.mp hPI (U.mem_of_le hfin (finset_inf_mem_pfilter X₀ hX₀U))
    ⟨Y₀, hY₀T, le_rfl⟩

/-- Every element of a canonical extension `Bδ` is the supremum of the ultrafilter atoms below
it. -/
theorem eq_biSup_atomOf {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb] (u : Bδ) :
    u = ⨆ (U : StoneSpectrum B) (_ : atomOf emb U ≤ u), atomOf emb U := by
  refine le_antisymm ?_ (iSup₂_le fun _ hUu ↦ hUu)
  obtain ⟨K, hK, rfl⟩ := IsCanonicalExtension.join_of_meets (emb := emb) u
  refine sSup_le fun x hxK ↦ ?_
  rw [eq_biSup_atomOf_of_mem_closedElements (hK hxK)]
  exact iSup₂_le fun U hUx ↦
    le_iSup₂ (f := fun (V : StoneSpectrum B) (_ : atomOf emb V ≤ sSup K) ↦ atomOf emb V)
      U (hUx.trans (le_sSup hxK))

private lemma not_atomOf_le_biSup_of_notMem {emb : BoundedLatticeHom B Bδ}
    [IsCanonicalExtension emb] {S : Set (StoneSpectrum B)} {U : StoneSpectrum B} (hnotS : U ∉ S) :
    ¬ atomOf emb U ≤ ⨆ V ∈ S, atomOf emb V := by
  intro hle
  have hbot : atomOf emb U = ⊥ := by
    calc
      atomOf emb U = atomOf emb U ⊓ ⨆ V ∈ S, atomOf emb V := (inf_eq_left.mpr hle).symm
      _ = ⨆ V ∈ S, (atomOf emb U ⊓ atomOf emb V) := by simp_rw [inf_iSup_eq]
      _ = ⊥ := iSup₂_eq_bot.mpr fun V hVS ↦
        disjoint_iff.mp (disjoint_atomOf_of_ne fun hUV ↦ hnotS (hUV ▸ hVS))
  exact atomOf_ne_bot U hbot

/-- Canonical order isomorphism $\mathcal{P}(\mathrm{Spec}_{\mathrm{B}}(B)) \simeq_o B^\delta$
between the power set of the Stone spectrum of `B` and any canonical extension `Bδ` of `B`, sending
a set `S` of ultrafilters to `⨆ U ∈ S, atomOf emb U`. -/
noncomputable def stoneSetOrderIso (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb] :
    Set (StoneSpectrum B) ≃o Bδ where
  toFun S := ⨆ U ∈ S, atomOf emb U
  invFun u := {U : StoneSpectrum B | atomOf emb U ≤ u}
  left_inv S := by
    ext U
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ Classical.byContradiction fun hnotS ↦
      not_atomOf_le_biSup_of_notMem hnotS hle, fun hUS ↦ le_biSup (atomOf emb) hUS⟩
  right_inv u := (eq_biSup_atomOf u).symm
  map_rel_iff' {S₁ S₂} := by
    refine ⟨fun h U hU₁ ↦ ?_, fun h ↦ biSup_mono h⟩
    exact Classical.byContradiction fun hnotS₂ ↦
      not_atomOf_le_biSup_of_notMem hnotS₂ ((le_biSup (atomOf emb) hU₁).trans h)

@[simp, grind =]
lemma stoneSetOrderIso_apply (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb]
    (S : Set (StoneSpectrum B)) : stoneSetOrderIso emb S = ⨆ U ∈ S, atomOf emb U := rfl

@[simp, grind =]
lemma mem_stoneSetOrderIso_symm_iff {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    {u : Bδ} {U : StoneSpectrum B} :
    U ∈ (stoneSetOrderIso emb).symm u ↔ atomOf emb U ≤ u := Iff.rfl

/-- `stoneSetOrderIso emb` sends a singleton `{U}` to `atomOf emb U`. -/
@[grind =]
lemma stoneSetOrderIso_singleton (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb]
    (U : StoneSpectrum B) : stoneSetOrderIso emb {U} = atomOf emb U := by simp

/-- `(stoneSetOrderIso emb).symm` sends `emb a` to `StoneSpectrum.setEmbedding B a`. -/
@[simp, grind =]
theorem stoneSetOrderIso_symm_emb (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb]
    (a : B) : (stoneSetOrderIso emb).symm (emb a) = StoneSpectrum.setEmbedding B a := by
  ext U
  simp

/-- `stoneSetOrderIso emb` intertwines `StoneSpectrum.setEmbedding B` with `emb`. -/
@[grind =]
theorem stoneSetOrderIso_setEmbedding (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb]
    (a : B) : stoneSetOrderIso emb (StoneSpectrum.setEmbedding B a) = emb a := by
  rw [← stoneSetOrderIso_symm_emb emb a, OrderIso.apply_symm_apply]

/-- Every `atomOf emb U` is an atom of the canonical extension `Bδ`. -/
theorem isAtom_atomOf (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb]
    (U : StoneSpectrum B) : IsAtom (atomOf emb U) := by
  rw [← stoneSetOrderIso_singleton emb U, OrderIso.isAtom_iff]
  exact Set.isAtom_singleton U

/-- Perfection of canonical extensions: every canonical extension `Bδ` of a Boolean algebra `B` is
an atomic (hence complete atomic) Boolean algebra. -/
theorem IsCanonicalExtension.isAtomic (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb] :
    IsAtomic Bδ :=
  (stoneSetOrderIso emb).isAtomic_iff.mp (isAtomic_set_stoneSpectrum B)

/-- In a canonical extension, `atomOf emb U ≤ sSup S` holds iff `atomOf emb U ≤ u` for some
`u ∈ S`. -/
@[simp, grind =]
theorem atomOf_le_sSup_iff {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    {U : StoneSpectrum B} {S : Set Bδ} :
    atomOf emb U ≤ sSup S ↔ ∃ u ∈ S, atomOf emb U ≤ u :=
  (isAtom_atomOf emb U).le_sSup

/-- In a canonical extension, `atomOf emb U ≤ vᶜ` holds iff `¬ atomOf emb U ≤ v`. -/
@[simp, grind =]
theorem atomOf_le_compl_iff {emb : BoundedLatticeHom B Bδ} [IsCanonicalExtension emb]
    {U : StoneSpectrum B} {v : Bδ} :
    atomOf emb U ≤ vᶜ ↔ ¬ atomOf emb U ≤ v := by
  refine ⟨fun hle hlev ↦ atomOf_ne_bot U (le_bot_iff.mp ((le_inf hlev hle).trans (by simp))),
    fun hnot ↦ ?_⟩
  rcases (isAtom_atomOf emb U).le_iff.mp (inf_le_left (b := v)) with hbot | heq
  · exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)
  · exact (hnot (heq ▸ inf_le_right)).elim

/-- Uniqueness of canonical extensions up to order isomorphism: any two canonical extensions
`emb₁ : BoundedLatticeHom B Bδ₁` and `emb₂ : BoundedLatticeHom B Bδ₂` of the same Boolean algebra
`B` are canonically order-isomorphic via `(stoneSetOrderIso emb₁).symm` composed with
`stoneSetOrderIso emb₂`. -/
noncomputable def canonicalExtensionOrderIso
    (emb₁ : BoundedLatticeHom B Bδ₁) (emb₂ : BoundedLatticeHom B Bδ₂)
    [IsCanonicalExtension emb₁] [IsCanonicalExtension emb₂] : Bδ₁ ≃o Bδ₂ :=
  (stoneSetOrderIso emb₁).symm.trans (stoneSetOrderIso emb₂)

/-- Definitional unfolding of `CanExt.canonicalExtensionOrderIso`. -/
lemma canonicalExtensionOrderIso_def
    (emb₁ : BoundedLatticeHom B Bδ₁) (emb₂ : BoundedLatticeHom B Bδ₂)
    [IsCanonicalExtension emb₁] [IsCanonicalExtension emb₂] :
    canonicalExtensionOrderIso emb₁ emb₂ =
      (stoneSetOrderIso emb₁).symm.trans (stoneSetOrderIso emb₂) := rfl

/-- `canonicalExtensionOrderIso emb₁ emb₂` commutes with the canonical embeddings `emb₁` and
`emb₂`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIso_emb
    (emb₁ : BoundedLatticeHom B Bδ₁) (emb₂ : BoundedLatticeHom B Bδ₂)
    [IsCanonicalExtension emb₁] [IsCanonicalExtension emb₂] (a : B) :
    canonicalExtensionOrderIso emb₁ emb₂ (emb₁ a) = emb₂ a := by
  rw [canonicalExtensionOrderIso_def, OrderIso.trans_apply, stoneSetOrderIso_symm_emb,
    stoneSetOrderIso_setEmbedding]

/-- `canonicalExtensionOrderIso emb₁ emb₂` maps each ultrafilter atom `atomOf emb₁ U` to
`atomOf emb₂ U`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIso_atomOf
    (emb₁ : BoundedLatticeHom B Bδ₁) (emb₂ : BoundedLatticeHom B Bδ₂)
    [IsCanonicalExtension emb₁] [IsCanonicalExtension emb₂] (U : StoneSpectrum B) :
    canonicalExtensionOrderIso emb₁ emb₂ (atomOf emb₁ U) = atomOf emb₂ U := by
  rw [canonicalExtensionOrderIso_def, ← stoneSetOrderIso_singleton emb₁ U,
    OrderIso.trans_apply, OrderIso.symm_apply_apply, stoneSetOrderIso_singleton]

/-- Symmetry of `canonicalExtensionOrderIso`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIso_symm
    (emb₁ : BoundedLatticeHom B Bδ₁) (emb₂ : BoundedLatticeHom B Bδ₂)
    [IsCanonicalExtension emb₁] [IsCanonicalExtension emb₂] :
    (canonicalExtensionOrderIso emb₁ emb₂).symm = canonicalExtensionOrderIso emb₂ emb₁ := rfl

/-- Reflexivity of `canonicalExtensionOrderIso`. -/
@[simp, grind =]
theorem canonicalExtensionOrderIso_refl
    (emb : BoundedLatticeHom B Bδ) [IsCanonicalExtension emb] :
    canonicalExtensionOrderIso emb emb = OrderIso.refl Bδ := by
  ext u
  simp [canonicalExtensionOrderIso_def]

/-- Every finite complete Boolean algebra is its own canonical extension via
`BoundedLatticeHom.id`. -/
instance instIsCanonicalExtensionIdOfFinite {C : Type*} [CompleteBooleanAlgebra C] [Finite C] :
    IsCanonicalExtension (BoundedLatticeHom.id C) where
  injective := Function.injective_id
  join_of_meets u := ⟨{u}, fun x _ ↦ ⟨{x}, by simp⟩, by simp⟩
  meet_of_joins u := ⟨{u}, fun y _ ↦ ⟨{y}, by simp⟩, by simp⟩
  isCompact X Y hXY := by
    refine ⟨X.toFinite.toFinset, Y.toFinite.toFinset, by simp, by simp, ?_⟩
    rw [Finset.inf_eq_iInf, Finset.sup_eq_iSup]
    simpa using hXY

end UniquenessAndAtoms

/-! ### Unary $\sigma$- and $\pi$-extensions, smoothness, and complete join preservation -/

section UnaryExtensions

variable {A B Aδ Bδ : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
  [CompleteBooleanAlgebra Aδ] [CompleteBooleanAlgebra Bδ]

/-- The $\sigma$-extension $f^\sigma : A^\delta \to B^\delta$ of a map $f : A \to B$ along
`embA : BoundedLatticeHom A Aδ` and `embB : BoundedLatticeHom B Bδ`:
$$f^\sigma(u) = \bigvee_{x \in \mathsf{K}(A^\delta),\, x \le u}
  \bigwedge_{a \in A,\, x \le e_A(a)} e_B(f(a)).$$ -/
def sigmaExt (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    (f : A → B) (u : Aδ) : Bδ :=
  ⨆ (x ∈ closedElements embA) (_ : x ≤ u), ⨅ (a : A) (_ : x ≤ embA a), embB (f a)

/-- Definitional unfolding of `CanExt.sigmaExt`. -/
lemma sigmaExt_def (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    (f : A → B) (u : Aδ) :
    sigmaExt embA embB f u =
      ⨆ (x ∈ closedElements embA) (_ : x ≤ u), ⨅ (a : A) (_ : x ≤ embA a), embB (f a) := rfl

/-- The $\pi$-extension $f^\pi : A^\delta \to B^\delta$ of a map $f : A \to B$ along
`embA : BoundedLatticeHom A Aδ` and `embB : BoundedLatticeHom B Bδ`:
$$f^\pi(u) = \bigwedge_{y \in \mathsf{O}(A^\delta),\, u \le y}
  \bigvee_{a \in A,\, e_A(a) \le y} e_B(f(a)).$$ -/
def piExt (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    (f : A → B) (u : Aδ) : Bδ :=
  ⨅ (y ∈ openElements embA) (_ : u ≤ y), ⨆ (a : A) (_ : embA a ≤ y), embB (f a)

/-- Definitional unfolding of `CanExt.piExt`. -/
lemma piExt_def (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    (f : A → B) (u : Aδ) :
    piExt embA embB f u =
      ⨅ (y ∈ openElements embA) (_ : u ≤ y), ⨆ (a : A) (_ : embA a ≤ y), embB (f a) := rfl

/-- `CanExt.sigmaExt embA embB f` is monotone on `Aδ`. -/
theorem sigmaExt_mono (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    (f : A → B) : Monotone (sigmaExt embA embB f) :=
  fun _ _ hu ↦ iSup₂_le fun x hx ↦ iSup_le fun hxu₁ ↦
    le_iSup₂_of_le x hx (le_iSup_of_le (hxu₁.trans hu) le_rfl)

/-- `CanExt.piExt embA embB f` is monotone on `Aδ`. -/
theorem piExt_mono (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    (f : A → B) : Monotone (piExt embA embB f) :=
  fun _ _ hu ↦ le_iInf₂ fun y hy ↦ le_iInf fun hu₂y ↦
    iInf₂_le_of_le y hy (iInf_le_of_le (hu.trans hu₂y) le_rfl)

/-- For any monotone map `f : A → B`, `sigmaExt embA embB f` extends `f` along `embA` and `embB`. -/
@[simp, grind =]
theorem sigmaExt_emb (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] {f : A → B} (hf : Monotone f) (a : A) :
    sigmaExt embA embB f (embA a) = embB (f a) := by
  refine le_antisymm (iSup₂_le fun x _ ↦ iSup_le fun hxa ↦ iInf₂_le a hxa) ?_
  refine le_iSup₂_of_le (embA a) (emb_mem_closedElements embA a) (le_iSup_of_le le_rfl ?_)
  exact le_iInf₂ fun b hab ↦ OrderHomClass.mono embB (hf (emb_le_iff.mp hab))

/-- For any monotone map `f : A → B`, `piExt embA embB f` extends `f` along `embA` and `embB`. -/
@[simp, grind =]
theorem piExt_emb (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] {f : A → B} (hf : Monotone f) (a : A) :
    piExt embA embB f (embA a) = embB (f a) := by
  refine le_antisymm ?_
    (le_iInf₂ fun y _ ↦ le_iInf fun hay ↦
      le_iSup₂ (f := fun (b : A) (_ : embA b ≤ y) ↦ embB (f b)) a hay)
  refine iInf₂_le_of_le (embA a) (emb_mem_openElements embA a) (iInf_le_of_le le_rfl ?_)
  exact iSup₂_le fun b hba ↦ OrderHomClass.mono embB (hf (emb_le_iff.mp hba))

/-- In any canonical extension `embA`, the $\sigma$-extension lies pointwise below the
$\pi$-extension: `sigmaExt embA embB f u ≤ piExt embA embB f u`. -/
theorem sigmaExt_le_piExt (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] (f : A → B) (u : Aδ) :
    sigmaExt embA embB f u ≤ piExt embA embB f u := by
  refine iSup₂_le fun x hx ↦ iSup_le fun hxu ↦ le_iInf₂ fun y hy ↦ le_iInf fun huy ↦ ?_
  obtain ⟨c, hxc, hcy⟩ := exists_emb_mem_Icc_of_closed_le_open hx hy (hxu.trans huy)
  exact (iInf₂_le c hxc).trans (le_iSup₂ (f := fun (b : A) (_ : embA b ≤ y) ↦ embB (f b)) c hcy)

private lemma monotone_of_map_sup {f : A → B} (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) :
    Monotone f := fun a b hab ↦ by
  rw [← sup_eq_right.mpr hab, hsup]
  exact le_sup_left

private lemma piExt_le_biSup_atomOf (embA : BoundedLatticeHom A Aδ)
    (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (u : Aδ) :
    piExt embA embB f u ≤
      ⨆ (U : StoneSpectrum A) (_ : atomOf embA U ≤ u), ⨅ a ∈ (U : Set A), embB (f a) := by
  rw [eq_biSup_atomOf (emb := embB) (piExt embA embB f u)]
  refine iSup₂_le fun V hVpi ↦ ?_
  by_contra hnotle
  have hfmono : Monotone f := monotone_of_map_sup hsup
  let I : Order.Ideal A :=
    { carrier := {a : A | f a ∉ V}
      lower' := fun a b hab hb ha ↦ hb (V.mem_of_le (hfmono hab) ha)
      nonempty' := ⟨⊥, by rw [Set.mem_ofPred_eq, hbot]; exact V.bot_notMem⟩
      directed' := fun a ha b hb ↦ ⟨a ⊔ b, by
        rw [Set.mem_ofPred_eq, hsup, StoneSpectrum.sup_mem_iff]
        exact not_or.mpr ⟨ha, hb⟩, le_sup_left, le_sup_right⟩ }
  let y : Aδ := ⨆ a ∈ (I : Set A), embA a
  have hy_open : y ∈ openElements embA := ⟨(I : Set A), rfl⟩
  have huy : u ≤ y := by
    rw [eq_biSup_atomOf (emb := embA) u]
    refine iSup₂_le fun U hUu ↦ ?_
    have hnotVU : ¬ atomOf embB V ≤ ⨅ a ∈ (U : Set A), embB (f a) := fun hVU ↦
      hnotle (hVU.trans (le_iSup₂
        (f := fun (W : StoneSpectrum A) (_ : atomOf embA W ≤ u) ↦ ⨅ a ∈ (W : Set A), embB (f a))
        U hUu))
    obtain ⟨a, haU, hnotfa⟩ : ∃ a ∈ U, f a ∉ V := by
      by_contra! hall
      exact hnotVU (le_iInf₂ fun a haU ↦ atomOf_le_emb_iff.mpr (hall a haU))
    exact (atomOf_le_emb_iff.mpr haU).trans (le_biSup embA (show a ∈ (I : Set A) from hnotfa))
  have hpi_le : piExt embA embB f u ≤ ⨆ (b : A) (_ : embA b ≤ y), embB (f b) :=
    iInf₂_le_of_le y hy_open (iInf_le_of_le huy le_rfl)
  have hsup_le_compl : (⨆ (b : A) (_ : embA b ≤ y), embB (f b)) ≤ (atomOf embB V)ᶜ := by
    refine iSup₂_le fun b hby ↦ ?_
    have hby' : (⨅ x ∈ ({b} : Set A), embA x) ≤ ⨆ a ∈ (I : Set A), embA a := by simpa [y] using hby
    obtain ⟨X₀, Y₀, hX₀, hY₀, hfin⟩ := exists_finset_inf_id_le_sup_id hby'
    have hbx : b ≤ X₀.inf id := Finset.le_inf fun z hz ↦
      (Set.mem_singleton_iff.mp (hX₀ hz)) ▸ le_rfl
    have hfb : f b ∉ V := I.lower (hbx.trans hfin) (finset_sup_mem_ideal Y₀ hY₀)
    rw [le_compl_comm, ← map_compl, atomOf_le_emb_iff, StoneSpectrum.compl_mem_iff]
    exact hfb
  exact atomOf_le_compl_iff.mp (hVpi.trans (hpi_le.trans hsup_le_compl)) le_rfl

/-- Atom representation of `sigmaExt embA embB f u` for normal finitely additive `f : A → B`. -/
theorem sigmaExt_eq_biSup_atomOf (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (u : Aδ) :
    sigmaExt embA embB f u =
      ⨆ (U : StoneSpectrum A) (_ : atomOf embA U ≤ u), ⨅ a ∈ (U : Set A), embB (f a) := by
  refine le_antisymm
    ((sigmaExt_le_piExt embA embB f u).trans (piExt_le_biSup_atomOf embA embB hbot hsup u)) ?_
  refine iSup₂_le fun U hUu ↦
    le_iSup₂_of_le (atomOf embA U) (atomOf_mem_closedElements embA U) (le_iSup_of_le hUu ?_)
  exact le_iInf₂ fun a hUa ↦ biInf_le (fun b ↦ embB (f b)) (atomOf_le_emb_iff.mp hUa)

/-- Smoothness of normal finitely additive operators: if `f ⊥ = ⊥` and
`∀ a b, f (a ⊔ b) = f a ⊔ f b`, then the $\sigma$- and $\pi$-extensions of `f` coincide
(`sigmaExt embA embB f = piExt embA embB f`). -/
theorem sigmaExt_eq_piExt (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) :
    sigmaExt embA embB f = piExt embA embB f := by
  funext u
  refine le_antisymm (sigmaExt_le_piExt embA embB f u) ?_
  rw [sigmaExt_eq_biSup_atomOf embA embB hbot hsup u]
  exact piExt_le_biSup_atomOf embA embB hbot hsup u

/-- Pointwise evaluation of smoothness `sigmaExt embA embB f u = piExt embA embB f u` for normal
finitely additive `f`. -/
theorem sigmaExt_apply_eq_piExt_apply (embA : BoundedLatticeHom A Aδ)
    (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (u : Aδ) :
    sigmaExt embA embB f u = piExt embA embB f u :=
  congrFun (sigmaExt_eq_piExt embA embB hbot hsup) u

/-- Dual relational characterization of `sigmaExt` on atoms for normal finitely additive `f`:
`atomOf embB V ≤ sigmaExt embA embB f u` holds iff there exists `U : StoneSpectrum A` with
`atomOf embA U ≤ u` and `∀ a ∈ U, f a ∈ V`. -/
theorem atomOf_le_sigmaExt_iff (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b)
    {V : StoneSpectrum B} {u : Aδ} :
    atomOf embB V ≤ sigmaExt embA embB f u ↔
      ∃ U : StoneSpectrum A, atomOf embA U ≤ u ∧ ∀ a ∈ U, f a ∈ V := by
  rw [sigmaExt_eq_biSup_atomOf embA embB hbot hsup u]
  have hS : (⨆ (U : StoneSpectrum A) (_ : atomOf embA U ≤ u), ⨅ a ∈ (U : Set A), embB (f a)) =
      sSup ((fun U : StoneSpectrum A ↦ ⨅ a ∈ (U : Set A), embB (f a)) ''
        {U | atomOf embA U ≤ u}) := by
    rw [sSup_image]
    rfl
  rw [hS, atomOf_le_sSup_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦ by simp [le_iInf_iff]

/-- Complete join preservation of `sigmaExt` for normal finitely additive maps:
`sigmaExt embA embB f (sSup S) = ⨆ u ∈ S, sigmaExt embA embB f u` (including `S = ∅`). -/
theorem sigmaExt_sSup (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (S : Set Aδ) :
    sigmaExt embA embB f (sSup S) = ⨆ u ∈ S, sigmaExt embA embB f u := by
  simp_rw [sigmaExt_eq_biSup_atomOf embA embB hbot hsup, atomOf_le_sSup_iff]
  refine le_antisymm
    (iSup₂_le fun U ⟨u, huS, hUu⟩ ↦ le_iSup₂_of_le u huS
      (le_iSup₂ (f := fun (W : StoneSpectrum A) (_ : atomOf embA W ≤ u) ↦
        ⨅ a ∈ (W : Set A), embB (f a)) U hUu))
    (iSup₂_le fun u huS ↦ iSup₂_le fun U hUu ↦
      le_iSup₂ (f := fun (W : StoneSpectrum A) (_ : ∃ v ∈ S, atomOf embA W ≤ v) ↦
        ⨅ a ∈ (W : Set A), embB (f a)) U ⟨u, huS, hUu⟩)

/-- Image-supremum form of complete join preservation for `sigmaExt`. -/
theorem sigmaExt_sSup_eq_sSup_image (embA : BoundedLatticeHom A Aδ)
    (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (S : Set Aδ) :
    sigmaExt embA embB f (sSup S) = sSup (sigmaExt embA embB f '' S) := by
  rw [sSup_image, sigmaExt_sSup embA embB hbot hsup S]

/-- Indexed complete join preservation for `sigmaExt`. -/
theorem sigmaExt_iSup {ι : Sort*} (embA : BoundedLatticeHom A Aδ)
    (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (u : ι → Aδ) :
    sigmaExt embA embB f (⨆ i, u i) = ⨆ i, sigmaExt embA embB f (u i) := by
  rw [← sSup_range, sigmaExt_sSup embA embB hbot hsup, iSup_range]

/-- `sigmaExt embA embB f` preserves `⊥` when `f ⊥ = ⊥` and `f` is finitely additive. -/
theorem sigmaExt_bot (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) :
    sigmaExt embA embB f ⊥ = ⊥ := by
  simpa using sigmaExt_sSup embA embB hbot hsup (∅ : Set Aδ)

/-- `sigmaExt embA embB f` distributes over binary joins when `f ⊥ = ⊥` and `f` is finitely
additive. -/
theorem sigmaExt_sup (embA : BoundedLatticeHom A Aδ) (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embA] [IsCanonicalExtension embB]
    {f : A → B} (hbot : f ⊥ = ⊥) (hsup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) (u₁ u₂ : Aδ) :
    sigmaExt embA embB f (u₁ ⊔ u₂) =
      sigmaExt embA embB f u₁ ⊔ sigmaExt embA embB f u₂ := by
  rw [← sSup_pair, sigmaExt_sSup_eq_sSup_image embA embB hbot hsup, Set.image_pair, sSup_pair]

end UnaryExtensions

/-! ### Contravariant-covariant binary $\pi$-extension -/

section BinaryPiExtension

variable {B Bδ : Type*} [BooleanAlgebra B] [CompleteBooleanAlgebra Bδ]

/-- The contravariant-covariant $\pi$-extension $g^\pi : B^\delta \times B^\delta \to B^\delta$ of a
map $g : B^{\mathrm{op}} \times B \to B$ (such as the strict implication $\rightsquigarrow_\prec$ of
a subordination $\prec$):
$$g^\pi(u, v) = \bigwedge_{\substack{x \in \mathsf{K}(B^\delta),\, x \le u \\
  y \in \mathsf{O}(B^\delta),\, v \le y}}
  \bigvee_{\substack{a \in B,\, x \le e_B(a) \\ b \in B,\, e_B(b) \le y}} e_B(g(a, b)).$$ -/
def piExtBinaryOp (embB : BoundedLatticeHom B Bδ) (g : B → B → B) (u v : Bδ) : Bδ :=
  ⨅ (x ∈ closedElements embB) (_ : x ≤ u) (y ∈ openElements embB) (_ : v ≤ y),
    ⨆ (a : B) (_ : x ≤ embB a) (b : B) (_ : embB b ≤ y), embB (g a b)

/-- Definitional unfolding of `CanExt.piExtBinaryOp`. -/
lemma piExtBinaryOp_def (embB : BoundedLatticeHom B Bδ) (g : B → B → B) (u v : Bδ) :
    piExtBinaryOp embB g u v =
      ⨅ (x ∈ closedElements embB) (_ : x ≤ u) (y ∈ openElements embB) (_ : v ≤ y),
        ⨆ (a : B) (_ : x ≤ embB a) (b : B) (_ : embB b ≤ y), embB (g a b) := rfl

/-- `piExtBinaryOp embB g` is antitone in its first argument. -/
theorem piExtBinaryOp_anti_left (embB : BoundedLatticeHom B Bδ) (g : B → B → B) (v : Bδ) :
    Antitone (fun u ↦ piExtBinaryOp embB g u v) :=
  fun _ _ hu ↦ le_iInf₂ fun x hx ↦ le_iInf fun hxu₁ ↦ le_iInf₂ fun y hy ↦ le_iInf fun hvy ↦
    iInf₂_le_of_le x hx (iInf_le_of_le (hxu₁.trans hu)
      (iInf₂_le_of_le y hy (iInf_le_of_le hvy le_rfl)))

/-- `piExtBinaryOp embB g` is monotone in its second argument. -/
theorem piExtBinaryOp_mono_right (embB : BoundedLatticeHom B Bδ) (g : B → B → B) (u : Bδ) :
    Monotone (piExtBinaryOp embB g u) :=
  fun _ _ hv ↦ le_iInf₂ fun x hx ↦ le_iInf fun hxu ↦ le_iInf₂ fun y hy ↦ le_iInf fun hv₂y ↦
    iInf₂_le_of_le x hx (iInf_le_of_le hxu
      (iInf₂_le_of_le y hy (iInf_le_of_le (hv.trans hv₂y) le_rfl)))

/-- For any binary operation `g : B → B → B` that is antitone in its first argument and monotone in
its second argument, `piExtBinaryOp embB g` extends `g` along `embB`. -/
@[simp, grind =]
theorem piExtBinaryOp_emb (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg₁ : ∀ b : B, Antitone (fun a ↦ g a b))
    (hg₂ : ∀ a : B, Monotone (g a)) (a₀ b₀ : B) :
    piExtBinaryOp embB g (embB a₀) (embB b₀) = embB (g a₀ b₀) := by
  refine le_antisymm ?_ ?_
  · refine iInf₂_le_of_le (embB a₀) (emb_mem_closedElements embB a₀)
      (iInf_le_of_le le_rfl (iInf₂_le_of_le (embB b₀) (emb_mem_openElements embB b₀)
        (iInf_le_of_le le_rfl ?_)))
    exact iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ OrderHomClass.mono embB
      ((hg₁ b (emb_le_iff.mp ha)).trans (hg₂ a₀ (emb_le_iff.mp hb)))
  · exact le_iInf₂ fun x _ ↦ le_iInf fun hxa₀ ↦ le_iInf₂ fun y _ ↦ le_iInf fun hb₀y ↦
      le_iSup₂_of_le a₀ hxa₀ (le_iSup₂ (f := fun (b : B) (_ : embB b ≤ y) ↦ embB (g a₀ b)) b₀ hb₀y)

private lemma antitone_left_of_map_sup_left {g : B → B → B}
    (hg_sup : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b) (b : B) :
    Antitone (fun a ↦ g a b) := fun a₁ a₂ ha ↦ by
  change g a₂ b ≤ g a₁ b
  rw [← sup_eq_right.mpr ha, hg_sup]
  exact inf_le_left

private lemma monotone_right_of_map_inf_right {g : B → B → B}
    (hg_inf : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b') (a : B) :
    Monotone (g a) := fun b₁ b₂ hb ↦ by
  rw [← inf_eq_left.mpr hb, hg_inf]
  exact inf_le_right

/-- Atom-coatom representation of `piExtBinaryOp embB g u v` whenever `g` reverses finite joins in
its first argument and preserves finite meets in its second argument. -/
theorem piExtBinaryOp_eq_biInf_atomOf (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (u v : Bδ) :
    piExtBinaryOp embB g u v =
      ⨅ (U : StoneSpectrum B) (_ : atomOf embB U ≤ u)
        (V : StoneSpectrum B) (_ : atomOf embB V ≤ vᶜ),
        ⨆ (a : B) (_ : a ∈ U) (b : B) (_ : b ∉ V), embB (g a b) := by
  have hg₁ := antitone_left_of_map_sup_left hg_sup_left
  have hg₂ := monotone_right_of_map_inf_right hg_inf_right
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun U hUu ↦ le_iInf₂ fun V hVvc ↦ ?_
    have hy_open : (atomOf embB V)ᶜ ∈ openElements embB :=
      compl_mem_openElements_iff.mpr (atomOf_mem_closedElements embB V)
    refine iInf₂_le_of_le (atomOf embB U) (atomOf_mem_closedElements embB U)
      (iInf_le_of_le hUu (iInf₂_le_of_le (atomOf embB V)ᶜ hy_open
        (iInf_le_of_le (le_compl_comm.mp hVvc) ?_)))
    refine iSup₂_le fun a haU ↦ iSup₂_le fun b hbV ↦ ?_
    have hbV' : b ∉ V := by
      rw [le_compl_comm, ← map_compl, atomOf_le_emb_iff, StoneSpectrum.compl_mem_iff] at hbV
      exact hbV
    exact le_iSup₂_of_le a (atomOf_le_emb_iff.mp haU)
      (le_iSup₂ (f := fun (c : B) (_ : c ∉ V) ↦ embB (g a c)) b hbV')
  · refine le_iInf₂ fun x hx ↦ le_iInf fun hxu ↦ le_iInf₂ fun y hy ↦ le_iInf fun hvy ↦ ?_
    let Ψ : Bδ :=
      ⨅ (U : StoneSpectrum B) (_ : atomOf embB U ≤ u)
        (V : StoneSpectrum B) (_ : atomOf embB V ≤ vᶜ),
        ⨆ (a : B) (_ : a ∈ U) (b : B) (_ : b ∉ V), embB (g a b)
    change Ψ ≤ _
    rw [eq_biSup_atomOf (emb := embB) Ψ]
    refine iSup₂_le fun W hWΨ ↦ ?_
    by_contra hnotle
    have hall : ∀ a : B, x ≤ embB a → ∀ b : B, embB b ≤ y → g a b ∉ W := fun a hxa b hby hgab ↦
      hnotle ((atomOf_le_emb_iff.mpr hgab).trans
        (le_iSup₂_of_le a hxa (le_iSup₂ (f := fun (c : B) (_ : embB c ≤ y) ↦ embB (g a c)) b hby)))
    let Sx : Order.PFilter B := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {a : B | x ≤ embB a}) ⟨⊤, by simp⟩
        (fun a₁ ha₁ a₂ ha₂ ↦ ⟨a₁ ⊓ a₂, by
          rw [Set.mem_ofPred_eq, map_inf]; exact le_inf ha₁ ha₂, inf_le_left, inf_le_right⟩)
        (fun hab ha ↦ ha.trans (OrderHomClass.mono embB hab))
    let Iy : Order.Ideal B :=
      { carrier := {b : B | embB b ≤ y}
        lower' := fun _ _ hbb' hb' ↦ (OrderHomClass.mono embB hbb').trans hb'
        nonempty' := ⟨⊥, by simp⟩
        directed' := fun b₁ hb₁ b₂ hb₂ ↦ ⟨b₁ ⊔ b₂, by
          rw [Set.mem_ofPred_eq, map_sup]; exact sup_le hb₁ hb₂, le_sup_left, le_sup_right⟩ }
    let J₁ : Order.Ideal B :=
      { carrier := {a : B | ∃ b ∈ Iy, g a b ∈ W}
        lower' := fun a' a ha'a ⟨b, hbIy, hgab⟩ ↦ ⟨b, hbIy, W.mem_of_le (hg₁ b ha'a) hgab⟩
        nonempty' := ⟨⊥, ⊥, Iy.bot_mem, by rw [hg_bot_bot]; exact W.top_mem⟩
        directed' := fun a₁ ⟨b₁, hb₁, hg₁W⟩ a₂ ⟨b₂, hb₂, hg₂W⟩ ↦
          ⟨a₁ ⊔ a₂, ⟨b₁ ⊔ b₂, Iy.sup_mem hb₁ hb₂, by
            rw [hg_sup_left, StoneSpectrum.inf_mem_iff]
            exact ⟨W.mem_of_le (hg₂ a₁ le_sup_left) hg₁W,
              W.mem_of_le (hg₂ a₂ le_sup_right) hg₂W⟩⟩, le_sup_left, le_sup_right⟩ }
    have hdisj₁ : Disjoint (Sx : Set B) (J₁ : Set B) :=
      Set.disjoint_left.mpr fun a haSx ⟨b, hbIy, hgab⟩ ↦ hall a haSx b hbIy hgab
    obtain ⟨U₀, hU₀, hSxU, hUJ₁⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₁
    let U : StoneSpectrum B := ⟨U₀, hU₀⟩
    have hUx : atomOf embB U ≤ u :=
      (le_trans (le_iInf₂ fun a hxa ↦ atomOf_le_emb_iff.mpr (hSxU hxa))
        (eq_biInf_of_mem_closedElements hx).symm.le).trans hxu
    let F₂ : Order.PFilter B := Order.IsPFilter.toPFilter <|
      Order.IsPFilter.of_def (F := {b : B | ∃ a ∈ U, g a b ∈ W})
        ⟨⊤, ⊤, U.top_mem, by rw [hg_top_top]; exact W.top_mem⟩
        (fun b₁ ⟨a₁, ha₁, hgb₁⟩ b₂ ⟨a₂, ha₂, hgb₂⟩ ↦
          ⟨b₁ ⊓ b₂, ⟨a₁ ⊓ a₂, U.toPFilter.inf_mem ha₁ ha₂, by
            rw [hg_inf_right, StoneSpectrum.inf_mem_iff]
            exact ⟨W.mem_of_le (hg₁ b₁ inf_le_left) hgb₁,
              W.mem_of_le (hg₁ b₂ inf_le_right) hgb₂⟩⟩, inf_le_left, inf_le_right⟩)
        (fun hbb' ⟨a, haU, hgab⟩ ↦ ⟨a, haU, W.mem_of_le (hg₂ a hbb') hgab⟩)
    have hdisj₂ : Disjoint (F₂ : Set B) (Iy : Set B) :=
      Set.disjoint_left.mpr fun b ⟨a, haU, hgab⟩ hbIy ↦
        Set.disjoint_left.mp hUJ₁ haU ⟨b, hbIy, hgab⟩
    obtain ⟨V₀, hV₀, hF₂V, hVIy⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj₂
    let V : StoneSpectrum B := ⟨V₀, hV₀⟩
    have hVvc : atomOf embB V ≤ vᶜ := by
      rw [le_compl_comm]
      refine hvy.trans ?_
      rw [eq_biSup_of_mem_openElements hy]
      refine iSup₂_le fun b hby ↦ ?_
      rw [le_compl_comm, ← map_compl, atomOf_le_emb_iff, StoneSpectrum.compl_mem_iff]
      exact Set.disjoint_right.mp hVIy hby
    have hΨle : Ψ ≤ ⨆ (a : B) (_ : a ∈ U) (b : B) (_ : b ∉ V), embB (g a b) :=
      iInf₂_le_of_le U hUx (iInf₂_le V hVvc)
    have hsup_le_compl :
        (⨆ (a : B) (_ : a ∈ U) (b : B) (_ : b ∉ V), embB (g a b)) ≤ (atomOf embB W)ᶜ := by
      refine iSup₂_le fun a haU ↦ iSup₂_le fun b hbV ↦ ?_
      rw [le_compl_comm, ← map_compl, atomOf_le_emb_iff, StoneSpectrum.compl_mem_iff]
      exact fun hgW ↦ hbV (hF₂V ⟨a, haU, hgW⟩)
    exact atomOf_le_compl_iff.mp (hWΨ.trans (hΨle.trans hsup_le_compl)) le_rfl

/-- Complete join-reversing in the first coordinate of `piExtBinaryOp`:
`piExtBinaryOp embB g (sSup S) v = ⨅ u ∈ S, piExtBinaryOp embB g u v` (including `S = ∅`). -/
theorem piExtBinaryOp_sSup_left (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (S : Set Bδ) (v : Bδ) :
    piExtBinaryOp embB g (sSup S) v = ⨅ u ∈ S, piExtBinaryOp embB g u v := by
  simp_rw [piExtBinaryOp_eq_biInf_atomOf embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top,
    atomOf_le_sSup_iff]
  exact le_antisymm
    (le_iInf₂ fun u huS ↦ le_iInf₂ fun U hUu ↦ le_iInf₂ fun V hVvc ↦
      iInf₂_le_of_le U ⟨u, huS, hUu⟩ (iInf₂_le V hVvc))
    (le_iInf₂ fun U ⟨u, huS, hUu⟩ ↦ le_iInf₂ fun V hVvc ↦
      iInf₂_le_of_le u huS (iInf₂_le_of_le U hUu (iInf₂_le V hVvc)))

/-- Indexed complete join-reversing in the first coordinate of `piExtBinaryOp`. -/
theorem piExtBinaryOp_iSup_left {ι : Sort*} (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embB] {g : B → B → B}
    (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b) (hg_bot_bot : g ⊥ ⊥ = ⊤)
    (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b') (hg_top_top : g ⊤ ⊤ = ⊤)
    (u : ι → Bδ) (v : Bδ) :
    piExtBinaryOp embB g (⨆ i, u i) v = ⨅ i, piExtBinaryOp embB g (u i) v := by
  rw [← sSup_range,
    piExtBinaryOp_sSup_left embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top, iInf_range]

/-- `piExtBinaryOp embB g ⊥ v = ⊤` under the join-reversing and meet-preserving hypotheses on
`g`. -/
theorem piExtBinaryOp_bot_left (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (v : Bδ) :
    piExtBinaryOp embB g ⊥ v = ⊤ := by
  simpa using piExtBinaryOp_sSup_left embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top
    (∅ : Set Bδ) v

/-- Binary join-reversing in the first coordinate of `piExtBinaryOp`. -/
theorem piExtBinaryOp_sup_left (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (u₁ u₂ v : Bδ) :
    piExtBinaryOp embB g (u₁ ⊔ u₂) v =
      piExtBinaryOp embB g u₁ v ⊓ piExtBinaryOp embB g u₂ v := by
  have h := piExtBinaryOp_sSup_left embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top
    ({u₁, u₂} : Set Bδ) v
  rw [sSup_pair] at h
  exact h.trans <| le_antisymm
    (le_inf (iInf₂_le u₁ (Or.inl rfl)) (iInf₂_le u₂ (Or.inr rfl)))
    (le_iInf₂ fun u hu ↦ hu.elim (fun h1 ↦ h1 ▸ inf_le_left) (fun h2 ↦ h2 ▸ inf_le_right))

/-- Complete meet-preserving in the second coordinate of `piExtBinaryOp`:
`piExtBinaryOp embB g u (sInf T) = ⨅ v ∈ T, piExtBinaryOp embB g u v` (including `T = ∅`). -/
theorem piExtBinaryOp_sInf_right (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (u : Bδ) (T : Set Bδ) :
    piExtBinaryOp embB g u (sInf T) = ⨅ v ∈ T, piExtBinaryOp embB g u v := by
  simp_rw [piExtBinaryOp_eq_biInf_atomOf embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top]
  have hc : ∀ V : StoneSpectrum B,
      atomOf embB V ≤ (sInf T)ᶜ ↔ ∃ v ∈ T, atomOf embB V ≤ vᶜ := fun V ↦ by
    rw [compl_sInf, ← sSup_image, atomOf_le_sSup_iff]
    simp
  simp_rw [hc]
  exact le_antisymm
    (le_iInf₂ fun v hvT ↦ le_iInf₂ fun U hUu ↦ le_iInf₂ fun V hVvc ↦
      iInf₂_le_of_le U hUu (iInf₂_le V ⟨v, hvT, hVvc⟩))
    (le_iInf₂ fun U hUu ↦ le_iInf₂ fun V ⟨v, hvT, hVvc⟩ ↦
      iInf₂_le_of_le v hvT (iInf₂_le_of_le U hUu (iInf₂_le V hVvc)))

/-- Indexed complete meet-preserving in the second coordinate of `piExtBinaryOp`. -/
theorem piExtBinaryOp_iInf_right {ι : Sort*} (embB : BoundedLatticeHom B Bδ)
    [IsCanonicalExtension embB] {g : B → B → B}
    (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b) (hg_bot_bot : g ⊥ ⊥ = ⊤)
    (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b') (hg_top_top : g ⊤ ⊤ = ⊤)
    (u : Bδ) (v : ι → Bδ) :
    piExtBinaryOp embB g u (⨅ i, v i) = ⨅ i, piExtBinaryOp embB g u (v i) := by
  rw [← sInf_range,
    piExtBinaryOp_sInf_right embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top, iInf_range]

/-- `piExtBinaryOp embB g u ⊤ = ⊤` under the join-reversing and meet-preserving hypotheses on
`g`. -/
theorem piExtBinaryOp_top_right (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (u : Bδ) :
    piExtBinaryOp embB g u ⊤ = ⊤ := by
  simpa using piExtBinaryOp_sInf_right embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top
    u (∅ : Set Bδ)

/-- Binary meet-preserving in the second coordinate of `piExtBinaryOp`. -/
theorem piExtBinaryOp_inf_right (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b)
    (hg_bot_bot : g ⊥ ⊥ = ⊤) (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b')
    (hg_top_top : g ⊤ ⊤ = ⊤) (u v₁ v₂ : Bδ) :
    piExtBinaryOp embB g u (v₁ ⊓ v₂) =
      piExtBinaryOp embB g u v₁ ⊓ piExtBinaryOp embB g u v₂ := by
  have h := piExtBinaryOp_sInf_right embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top
    u ({v₁, v₂} : Set Bδ)
  rw [sInf_pair] at h
  exact h.trans <| le_antisymm
    (le_inf (iInf₂_le v₁ (Or.inl rfl)) (iInf₂_le v₂ (Or.inr rfl)))
    (le_iInf₂ fun v hv ↦ hv.elim (fun h1 ↦ h1 ▸ inf_le_left) (fun h2 ↦ h2 ▸ inf_le_right))

/-- Every two-valued (`{⊥, ⊤}`-valued) subordination implication `g : B → B → B` has a two-valued
$\pi$-extension `piExtBinaryOp embB g u v ∈ {⊥, ⊤}`. -/
theorem piExtBinaryOp_eq_bot_or_eq_top (embB : BoundedLatticeHom B Bδ)
    {g : B → B → B} (hval : ∀ a b : B, g a b = ⊥ ∨ g a b = ⊤) (u v : Bδ) :
    piExtBinaryOp embB g u v = ⊥ ∨ piExtBinaryOp embB g u v = ⊤ := by
  have hinner : ∀ x y : Bδ,
      (⨆ (a : B) (_ : x ≤ embB a) (b : B) (_ : embB b ≤ y), embB (g a b)) = ⊥ ∨
      (⨆ (a : B) (_ : x ≤ embB a) (b : B) (_ : embB b ≤ y), embB (g a b)) = ⊤ := fun x y ↦ by
    by_cases htop : ∃ a : B, x ≤ embB a ∧ ∃ b : B, embB b ≤ y ∧ g a b = ⊤
    · obtain ⟨a, hxa, b, hby, hgab⟩ := htop
      refine Or.inr (eq_top_iff.mpr ?_)
      have h1 : (⊤ : Bδ) ≤ embB (g a b) := by simp [hgab]
      exact h1.trans (le_iSup₂_of_le a hxa
        (le_iSup₂ (f := fun (c : B) (_ : embB c ≤ y) ↦ embB (g a c)) b hby))
    · push Not at htop
      refine Or.inl (iSup₂_eq_bot.mpr fun a hxa ↦ iSup₂_eq_bot.mpr fun b hby ↦ ?_)
      rcases hval a b with hbot | htop'
      · simp [hbot]
      · exact (htop a hxa b hby htop').elim
  by_cases hall : ∀ x ∈ closedElements embB, x ≤ u → ∀ y ∈ openElements embB, v ≤ y →
      (⨆ (a : B) (_ : x ≤ embB a) (b : B) (_ : embB b ≤ y), embB (g a b)) = ⊤
  · refine Or.inr (eq_top_iff.mpr ?_)
    exact le_iInf₂ fun x hx ↦ le_iInf fun hxu ↦ le_iInf₂ fun y hy ↦ le_iInf fun hvy ↦
      (hall x hx hxu y hy hvy).ge
  · push Not at hall
    obtain ⟨x, hx, hxu, y, hy, hvy, hnetop⟩ := hall
    have hbot := (hinner x y).resolve_right hnetop
    refine Or.inl (le_bot_iff.mp ?_)
    exact (iInf₂_le_of_le x hx (iInf_le_of_le hxu (iInf₂_le_of_le y hy (iInf_le _ hvy)))).trans
      hbot.le

/-- Dual relational characterization of `piExtBinaryOp embB g u v = ⊤` for `{⊥, ⊤}`-valued
subordination implications `g`: `piExtBinaryOp embB g u v = ⊤` holds iff for all ultrafilters
`U, V : StoneSpectrum B` with `atomOf embB U ≤ u` and `∀ a ∈ U, ∀ b, g a b = ⊤ → b ∈ V`, we have
`atomOf embB V ≤ v`. -/
theorem piExtBinaryOp_eq_top_iff (embB : BoundedLatticeHom B Bδ) [IsCanonicalExtension embB]
    {g : B → B → B} (hval : ∀ a b : B, g a b = ⊥ ∨ g a b = ⊤)
    (hg_sup_left : ∀ a a' b : B, g (a ⊔ a') b = g a b ⊓ g a' b) (hg_bot_bot : g ⊥ ⊥ = ⊤)
    (hg_inf_right : ∀ a b b' : B, g a (b ⊓ b') = g a b ⊓ g a b') (hg_top_top : g ⊤ ⊤ = ⊤)
    (u v : Bδ) :
    piExtBinaryOp embB g u v = ⊤ ↔
      ∀ U V : StoneSpectrum B, atomOf embB U ≤ u →
        (∀ a ∈ U, ∀ b : B, g a b = ⊤ → b ∈ V) → atomOf embB V ≤ v := by
  rw [piExtBinaryOp_eq_biInf_atomOf embB hg_sup_left hg_bot_bot hg_inf_right hg_top_top,
    eq_top_iff]
  simp only [le_iInf_iff]
  refine ⟨fun h U V hUu hrel ↦ ?_, fun h U hUu V hVvc ↦ ?_⟩
  · by_contra hnotVv
    have htop := h U hUu V (atomOf_le_compl_iff.mpr hnotVv)
    have hbot : (⨆ (a : B) (_ : a ∈ U) (b : B) (_ : b ∉ V), embB (g a b)) = ⊥ := by
      refine iSup₂_eq_bot.mpr fun a haU ↦ iSup₂_eq_bot.mpr fun b hbV ↦ ?_
      rcases hval a b with hgb | hgt
      · simp [hgb]
      · exact (hbV (hrel a haU b hgt)).elim
    rw [hbot] at htop
    have htop_bot : embB ⊤ ≤ embB ⊥ := by simpa using htop
    exact U.bot_notMem (U.mem_of_le (emb_le_iff.mp htop_bot) U.top_mem)
  · by_contra hnot
    have hrel : ∀ a ∈ U, ∀ b : B, g a b = ⊤ → b ∈ V := by
      intro a haU b hgt
      by_contra hbV
      apply hnot
      have h1 : (⊤ : Bδ) ≤ embB (g a b) := by simp [hgt]
      exact h1.trans (le_iSup₂_of_le a haU
        (le_iSup₂ (f := fun (c : B) (_ : c ∉ V) ↦ embB (g a c)) b hbV))
    exact (atomOf_le_compl_iff.mp hVvc) (h U V hUu hrel)

end BinaryPiExtension

/-! ### Concrete nontrivial witnesses and hypothesis-sharpness checks -/

section Witnesses

/-- Concrete nontrivial canonical extension check on the four-element Boolean algebra `Bool × Bool`:
its Stone power-set canonical extension `Set (StoneSpectrum (Bool × Bool))` is nontrivial, atomic,
and embeds `Bool × Bool` with clopen recovery. -/
theorem exists_nontrivial_canonicalExtension_bool_prod :
    ∃ (B Bδ : Type) (_ : BooleanAlgebra B) (_ : CompleteBooleanAlgebra Bδ) (_ : Nontrivial B)
      (_ : IsAtomic Bδ) (emb : BoundedLatticeHom B Bδ),
      IsCanonicalExtension emb ∧ closedElements emb ∩ openElements emb = Set.range emb :=
  ⟨Bool × Bool, Set (StoneSpectrum (Bool × Bool)), inferInstance, inferInstance, inferInstance,
    inferInstance, StoneSpectrum.setEmbedding (Bool × Bool), inferInstance,
    closedElements_inter_openElements (StoneSpectrum.setEmbedding (Bool × Bool))⟩

/-- Concrete nontrivial witness on the four-element complete Boolean algebra `Set Bool` confirming
simultaneous smoothness and complete join preservation for a non-identity normal finitely additive
operator (`f S = if false ∈ S then Set.univ else ∅`) and non-trivial evaluation of `piExtBinaryOp`
for set-inclusion implication (`g S T = Sᶜ ∪ T`). -/
theorem exists_nontrivial_smooth_sigmaExt_and_piExtBinaryOp :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B)
      (emb : BoundedLatticeHom B B) (_ : IsCanonicalExtension emb)
      (f : B → B) (g : B → B → B),
      f ⊥ = ⊥ ∧ (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧
      sigmaExt emb emb f = piExt emb emb f ∧
      (∀ S : Set B, sigmaExt emb emb f (sSup S) = ⨆ u ∈ S, sigmaExt emb emb f u) ∧
      sigmaExt emb emb f ≠ id ∧
      (∀ S : Set B, ∀ v : B, piExtBinaryOp emb g (sSup S) v = ⨅ u ∈ S, piExtBinaryOp emb g u v) ∧
      (∀ u : B, ∀ T : Set B, piExtBinaryOp emb g u (sInf T) =
        ⨅ v ∈ T, piExtBinaryOp emb g u v) := by
  classical
  let f : Set Bool → Set Bool := fun S ↦ if false ∈ S then Set.univ else ∅
  let g : Set Bool → Set Bool → Set Bool := fun S T ↦ Sᶜ ∪ T
  have hfbot : f ∅ = ∅ := by simp [f]
  have hfsup : ∀ a b : Set Bool, f (a ∪ b) = f a ∪ f b := fun a b ↦ by
    by_cases ha : false ∈ a <;> by_cases hb : false ∈ b <;> simp [f, ha, hb]
  have hgsup : ∀ a a' b : Set Bool, g (a ∪ a') b = g a b ∩ g a' b := fun a a' b ↦ by
    ext x; simp [g]; tauto
  have hgbot : g ∅ ∅ = Set.univ := by simp [g]
  have hginf : ∀ a b b' : Set Bool, g a (b ∩ b') = g a b ∩ g a b' := fun a b b' ↦ by
    ext x; simp [g]; tauto
  have hgtop : g Set.univ Set.univ = Set.univ := by simp [g]
  have hfne : sigmaExt (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool)) f ≠
      id := by
    intro h
    have heval := sigmaExt_emb (BoundedLatticeHom.id (Set Bool))
      (BoundedLatticeHom.id (Set Bool)) (monotone_of_map_sup hfsup) ({true} : Set Bool)
    change sigmaExt (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool)) f
      {true} = f {true} at heval
    rw [h] at heval
    have hmem : true ∈ (id ({true} : Set Bool)) := Set.mem_singleton true
    rw [heval] at hmem
    simp [f] at hmem
  exact ⟨Set Bool, inferInstance, inferInstance, BoundedLatticeHom.id (Set Bool), inferInstance,
    f, g, hfbot, hfsup, sigmaExt_eq_piExt _ _ hfbot hfsup, sigmaExt_sSup _ _ hfbot hfsup, hfne,
    piExtBinaryOp_sSup_left _ hgsup hgbot hginf hgtop,
    piExtBinaryOp_sInf_right _ hgsup hgbot hginf hgtop⟩

/-- Hypothesis-sharpness witness: on `Set Bool`, a monotone operator satisfying `f ⊥ = ⊥` that is
not finitely additive (`f S = if false ∈ S ∧ true ∈ S then Set.univ else ∅`) fails complete join
preservation of `sigmaExt`. -/
theorem exists_monotone_map_bot_not_sigmaExt_sSup :
    ∃ (B : Type) (_ : CompleteBooleanAlgebra B) (_ : Nontrivial B)
      (emb : BoundedLatticeHom B B) (_ : IsCanonicalExtension emb)
      (f : B → B) (S : Set B),
      Monotone f ∧ f ⊥ = ⊥ ∧
      sigmaExt emb emb f (sSup S) ≠ ⨆ u ∈ S, sigmaExt emb emb f u := by
  classical
  let f : Set Bool → Set Bool := fun S ↦ if false ∈ S ∧ true ∈ S then Set.univ else ∅
  have hfmono : Monotone f := fun a b hab ↦ by
    dsimp only [f]
    split_ifs with ha hb hb
    · exact Set.Subset.rfl
    · exact (hb ⟨hab ha.1, hab ha.2⟩).elim
    · exact Set.empty_subset _
    · exact Set.Subset.rfl
  have hfbot : f ∅ = ∅ := by simp [f]
  let S : Set (Set Bool) := {{false}, {true}}
  refine ⟨Set Bool, inferInstance, inferInstance, BoundedLatticeHom.id (Set Bool), inferInstance,
    f, S, hfmono, hfbot, ?_⟩
  have hS_sup : sSup S = (Set.univ : Set Bool) := by ext b; cases b <;> simp [S]
  have h1 : sigmaExt (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool)) f
      (sSup S) = Set.univ := by
    rw [hS_sup]
    exact (sigmaExt_emb (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool))
      hfmono Set.univ).trans (by simp [f])
  have h2 : (⨆ u ∈ S,
      sigmaExt (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool)) f u) = ∅ := by
    refine iSup₂_eq_bot.mpr ?_
    rintro u (rfl | rfl)
    · exact (sigmaExt_emb (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool))
        hfmono {false}).trans (by simp [f])
    · exact (sigmaExt_emb (BoundedLatticeHom.id (Set Bool)) (BoundedLatticeHom.id (Set Bool))
        hfmono {true}).trans (by simp [f])
  rw [h1, h2]
  exact Set.univ_nonempty.ne_empty

end Witnesses

end Papers.arxiv_2206_05509.CanExt
