module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Papers.arxiv_2210_00669.Defs
public import Papers.arxiv_2210_00669.CollisionExpectation
public import Papers.arxiv_2210_00669.CollisionAnalysis

import Mathlib.Tactic.FinCases

/-!
# MSTD Corollaries for Finitely Generated Abelian Groups

Formalization of Section 3.2 (`fingenabgroups`, Corollaries `cor_small_m`, `cor_large_n`, and
`cor_smaller_m`) of *Sum and Difference Sets in Generalized Dihedral Groups* (`arXiv:2210.00669`),
built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `fgQuotGroup`: the finite quotient group
  $G' = (\mathbb{Z}/\alpha\mathbb{Z})^J \times T$ associated to a decomposition
  $G \cong (J \to \mathbb{Z}) \times T$.
* `fgBoxGroup`, `fgDihBox`, `fgBoxSubsets`: the finite box $\mathrm{Dih}(G_\alpha)$ and its
  family $\mathcal{S}_m$ of `m`-element subsets inside `GeneralizedDihedral G`.
* `fgQuotHom`, `fgDihHom`: the canonical quotient homomorphisms $G \to G'$ and
  $\mathrm{Dih}(G) \to \mathrm{Dih}(G')$, restricting to a parity-preserving bijection
  $\phi : \mathrm{Dih}(G_\alpha) \to \mathrm{Dih}(G')$.
* `collisionHalfCount_le_image_fgDihHom`, `satisfiesCollisionMSTD_of_image_fgDihHom`: collision
  preservation showing $X_A \le X_{\phi(A)}$ and transferring `SatisfiesCollisionMSTD`.
* `cor_small_m`, `cor_large_n`, `cor_smaller_m`: the three main corollaries for finitely
  generated abelian groups, plus `fg_exists_decomp_corollaries` starting directly from
  `[Group.FG G]` via `CommGroup.equiv_free_prod_prod_multiplicative_zmod`.
-/

public section

namespace Papers.arxiv_2210_00669

open scoped Finset

/-! ### 1. Finite Box `Dih(G_α)`, Quotient `G'`, and Collision-Preserving Bijection `φ` -/

section BoxAndHomomorphism

/-- The finite quotient group $G' = (\mathbb{Z}/\alpha\mathbb{Z})^J \times T$ associated to a
free-times-torsion product decomposition $(J \to \mathbb{Z}) \times T$. -/
abbrev fgQuotGroup (J : Type*) (α : ℕ) (T : Type*) : Type _ :=
  (J → Multiplicative (ZMod α)) × T

private lemma fgBoxEmbed_injective {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) :
    Function.Injective (fun p : (J → Fin α) × T ↦
      ψ.symm (fun i ↦ Multiplicative.ofAdd ((p.1 i : ℕ) : ℤ), p.2)) := by
  intro p₁ p₂ h
  have h' := Prod.ext_iff.mp (ψ.symm.injective h)
  refine Prod.ext (funext fun i ↦ Fin.ext ?_) h'.2
  have hi := congrArg (fun f ↦ Multiplicative.toAdd (f i)) h'.1
  simpa using hi

/-- The finite box $G_\alpha \subseteq G$ of elements whose free coordinates lie in
`0 ≤ g_{0,b} < α`. -/
noncomputable def fgBoxGroup {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) : Finset G :=
  (Finset.univ : Finset ((J → Fin α) × T)).map
    ⟨fun p ↦ ψ.symm (fun i ↦ Multiplicative.ofAdd ((p.1 i : ℕ) : ℤ), p.2),
      fgBoxEmbed_injective ψ α⟩

/-- Membership characterization for `fgBoxGroup ψ α`. -/
theorem mem_fgBoxGroup_iff {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) (g : G) :
    g ∈ fgBoxGroup ψ α ↔
      ∀ i : J, 0 ≤ Multiplicative.toAdd ((ψ g).1 i) ∧
        Multiplicative.toAdd ((ψ g).1 i) < (α : ℤ) := by
  rw [fgBoxGroup, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, t⟩, _, rfl⟩ i
    simp only [Function.Embedding.coeFn_mk, ψ.apply_symm_apply, toAdd_ofAdd]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (f i).isLt⟩
  · intro hg
    refine ⟨(fun i ↦ ⟨(Multiplicative.toAdd ((ψ g).1 i)).toNat, ?_⟩, (ψ g).2),
        Finset.mem_univ _, ?_⟩
    · have := (hg i).1; have := (hg i).2; omega
    · apply ψ.injective
      dsimp only [Function.Embedding.coeFn_mk]
      rw [ψ.apply_symm_apply]
      ext i
      · simp only [toAdd_ofAdd]
        have := (hg i).1
        omega
      · rfl

/-- The finite subset $\mathrm{Dih}(G_\alpha) \subseteq \mathrm{Dih}(G)$ of elements whose
group coordinate lies in `fgBoxGroup ψ α`. -/
noncomputable def fgDihBox {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) :
    Finset (GeneralizedDihedral G) :=
  ((fgBoxGroup ψ α).map ⟨GeneralizedDihedral.rot, GeneralizedDihedral.rot_injective⟩).disjUnion
    ((fgBoxGroup ψ α).map ⟨GeneralizedDihedral.refl, GeneralizedDihedral.refl_injective⟩)
    (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
      exact GeneralizedDihedral.refl_ne_rot b a hb)

/-- Membership characterization for `fgDihBox ψ α`. -/
@[simp, grind =]
theorem mem_fgDihBox_iff {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ)
    (x : GeneralizedDihedral G) :
    x ∈ fgDihBox ψ α ↔
      ∀ i : J, 0 ≤ Multiplicative.toAdd ((ψ x.left).1 i) ∧
        Multiplicative.toAdd ((ψ x.left).1 i) < (α : ℤ) := by
  rw [fgDihBox, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map, ← mem_fgBoxGroup_iff ψ α]
  rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · simp [GeneralizedDihedral.refl_ne_rot]
  · simp [GeneralizedDihedral.rot_ne_refl]

/-- The family $\mathcal{S}_m$ of `m`-element subsets of $\mathrm{Dih}(G_\alpha)$. -/
noncomputable def fgBoxSubsets {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α m : ℕ) :
    Finset (Finset (GeneralizedDihedral G)) :=
  (fgDihBox ψ α).powersetCard m

/-- Definitional unfolding of `fgBoxSubsets`. -/
theorem fgBoxSubsets_def {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α m : ℕ) :
    fgBoxSubsets ψ α m = (fgDihBox ψ α).powersetCard m := by
  rfl

/-- Membership characterization for `fgBoxSubsets ψ α m`. -/
@[simp, grind =]
theorem mem_fgBoxSubsets_iff {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] {ψ : G ≃* (J → Multiplicative ℤ) × T} {α m : ℕ}
    {A : Finset (GeneralizedDihedral G)} :
    A ∈ fgBoxSubsets ψ α m ↔ A ⊆ fgDihBox ψ α ∧ #A = m := by
  rw [fgBoxSubsets_def, Finset.mem_powersetCard]

/-- Canonical quotient homomorphism $G \to G' = (\mathbb{Z}/\alpha\mathbb{Z})^J \times T$
reducing each $\mathbb{Z}$-coordinate modulo $\alpha$. -/
def fgQuotHom {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) : G →* fgQuotGroup J α T where
  toFun g := (fun i ↦ Multiplicative.ofAdd ((Multiplicative.toAdd ((ψ g).1 i) : ℤ) : ZMod α),
    (ψ g).2)
  map_one' := by
    apply Prod.ext
    · ext i; simp
    · simp
  map_mul' g₁ g₂ := by
    apply Prod.ext
    · ext i; simp
    · simp

/-- Evaluation of `fgQuotHom ψ α`. -/
@[simp]
theorem fgQuotHom_apply {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) (g : G) :
    fgQuotHom ψ α g =
      (fun i ↦ Multiplicative.ofAdd ((Multiplicative.toAdd ((ψ g).1 i) : ℤ) : ZMod α),
        (ψ g).2) := by
  rfl

/-- Canonical quotient homomorphism $\mathrm{Dih}(G) \to \mathrm{Dih}(G')$ induced by
`fgQuotHom ψ α`. -/
noncomputable def fgDihHom {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) :
    GeneralizedDihedral G →* GeneralizedDihedral (fgQuotGroup J α T) where
  toFun x := if x.right = 1 then GeneralizedDihedral.rot (fgQuotHom ψ α x.left)
    else GeneralizedDihedral.refl (fgQuotHom ψ α x.left)
  map_one' := by
    rw [← GeneralizedDihedral.rot_one, GeneralizedDihedral.right_rot,
      GeneralizedDihedral.left_rot, map_one]
    simp [GeneralizedDihedral.rot_one]
  map_mul' x y := by
    rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases GeneralizedDihedral.eq_rot_or_refl y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp [map_mul, map_inv]

/-- Action of `fgDihHom ψ α` on rotations. -/
@[simp]
theorem fgDihHom_rot {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) (g : G) :
    fgDihHom ψ α (GeneralizedDihedral.rot g) = GeneralizedDihedral.rot (fgQuotHom ψ α g) := by
  simp [fgDihHom]

/-- Action of `fgDihHom ψ α` on reflections. -/
@[simp]
theorem fgDihHom_refl {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) (g : G) :
    fgDihHom ψ α (GeneralizedDihedral.refl g) = GeneralizedDihedral.refl (fgQuotHom ψ α g) := by
  simp [fgDihHom, show (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 by decide]

/-- `fgDihHom ψ α` preserves the parity coordinate `right`. -/
@[simp]
theorem fgDihHom_right {G J T : Type*} [CommGroup G] [CommGroup T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) (x : GeneralizedDihedral G) :
    (fgDihHom ψ α x).right = x.right := by
  rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> simp

private lemma fgQuotHom_injOn_fgBoxGroup {G J T : Type*} [CommGroup G] [Fintype J]
    [DecidableEq J] [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T)
    (α : ℕ) :
    Set.InjOn (fgQuotHom ψ α) (fgBoxGroup ψ α : Set G) := by
  intro g₁ hg₁ g₂ hg₂ heq
  rw [Finset.mem_coe, mem_fgBoxGroup_iff] at hg₁ hg₂
  have h1 := Prod.ext_iff.mp heq
  apply ψ.injective
  refine Prod.ext (funext fun i ↦ ?_) h1.2
  have hmod := congrArg (fun f ↦ Multiplicative.toAdd (f i)) h1.1
  simp only [fgQuotHom_apply, toAdd_ofAdd] at hmod
  have h1i := hg₁ i
  have h2i := hg₂ i
  have hz1 : ((Multiplicative.toAdd ((ψ g₁).1 i)).toNat : ZMod α) =
      ((Multiplicative.toAdd ((ψ g₂).1 i)).toNat : ZMod α) := by
    have he₁ : ((Multiplicative.toAdd ((ψ g₁).1 i)).toNat : ℤ) =
        Multiplicative.toAdd ((ψ g₁).1 i) := by omega
    have he₂ : ((Multiplicative.toAdd ((ψ g₂).1 i)).toNat : ℤ) =
        Multiplicative.toAdd ((ψ g₂).1 i) := by omega
    rw [← Int.cast_natCast, he₁, ← Int.cast_natCast, he₂, hmod]
  have hv := congrArg ZMod.val hz1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega)] at hv
  apply Multiplicative.toAdd.injective
  omega

/-- The canonical quotient homomorphism `fgDihHom ψ α` restricts to a bijection
$\phi : \mathrm{Dih}(G_\alpha) \to \mathrm{Dih}(G')$. -/
theorem fgDihHom_bijOn {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α] :
    Set.BijOn (fgDihHom ψ α) (fgDihBox ψ α : Set (GeneralizedDihedral G)) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy heq
    rw [Finset.mem_coe, mem_fgDihBox_iff] at hx hy
    have hr : x.right = y.right := by
      rw [← fgDihHom_right ψ α x, heq, fgDihHom_right ψ α y]
    have hl : fgQuotHom ψ α x.left = fgQuotHom ψ α y.left := by
      rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases GeneralizedDihedral.eq_rot_or_refl y with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simpa using heq
      · simp only [GeneralizedDihedral.right_rot, GeneralizedDihedral.right_refl] at hr
        exact absurd hr (by decide)
      · simp only [GeneralizedDihedral.right_refl, GeneralizedDihedral.right_rot] at hr
        exact absurd hr.symm (by decide)
      · simpa using heq
    have hxl : x.left ∈ fgBoxGroup ψ α := (mem_fgBoxGroup_iff ψ α _).mpr hx
    have hyl : y.left ∈ fgBoxGroup ψ α := (mem_fgBoxGroup_iff ψ α _).mpr hy
    have hleft : x.left = y.left := fgQuotHom_injOn_fgBoxGroup ψ α hxl hyl hl
    exact SemidirectProduct.ext hleft hr
  · intro y _
    let liftG : fgQuotGroup J α T → G := fun p ↦
      ψ.symm (fun i ↦ Multiplicative.ofAdd ((p.1 i).toAdd.val : ℤ), p.2)
    have hlift_box : ∀ p : fgQuotGroup J α T, liftG p ∈ fgBoxGroup ψ α := fun p ↦ by
      rw [mem_fgBoxGroup_iff]
      intro i
      simp only [liftG, ψ.apply_symm_apply, toAdd_ofAdd]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (p.1 i).toAdd.val_lt⟩
    have hlift_hom : ∀ p : fgQuotGroup J α T, fgQuotHom ψ α (liftG p) = p := fun p ↦ by
      apply Prod.ext
      · ext i
        simp only [fgQuotHom_apply, liftG, ψ.apply_symm_apply, toAdd_ofAdd, Int.cast_natCast,
          ZMod.natCast_zmod_val, ofAdd_toAdd]
      · simp [liftG]
    rcases GeneralizedDihedral.eq_rot_or_refl y with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine ⟨GeneralizedDihedral.rot (liftG p), ?_, ?_⟩
      · exact Finset.mem_coe.mpr ((mem_fgDihBox_iff ψ α _).mpr
          ((mem_fgBoxGroup_iff ψ α _).mp (hlift_box p)))
      · rw [fgDihHom_rot, hlift_hom]
    · refine ⟨GeneralizedDihedral.refl (liftG p), ?_, ?_⟩
      · exact Finset.mem_coe.mpr ((mem_fgDihBox_iff ψ α _).mpr
          ((mem_fgBoxGroup_iff ψ α _).mp (hlift_box p)))
      · rw [fgDihHom_refl, hlift_hom]

/-- Cardinality of $\mathrm{Dih}(G_\alpha)$ equals $|\mathrm{Dih}(G')| = 2|G'|$. -/
@[simp]
theorem card_fgDihBox {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α] :
    #(fgDihBox ψ α) = 2 * Fintype.card (fgQuotGroup J α T) := by
  classical
  have hbij : #(fgDihBox ψ α) = #(Finset.univ : Finset (GeneralizedDihedral (fgQuotGroup J α T))) :=
    Finset.card_bij (fun x _ ↦ fgDihHom ψ α x)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x hx y hy h ↦ (fgDihHom_bijOn ψ α).injOn hx hy h)
      (fun y _ ↦ by
        obtain ⟨x, hx, hxy⟩ := (fgDihHom_bijOn ψ α).surjOn (Set.mem_univ y)
        exact ⟨x, hx, hxy⟩)
  rw [hbij, Finset.card_univ, GeneralizedDihedral.card_eq_two_mul]

/-- Cardinality of $\mathcal{S}_m$ equals $\binom{2|G'|}{m}$. -/
@[simp]
theorem card_fgBoxSubsets {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α m : ℕ) [NeZero α] :
    #(fgBoxSubsets ψ α m) = #(genDihCardSubsets (fgQuotGroup J α T) m) := by
  rw [fgBoxSubsets_def, Finset.card_powersetCard, card_fgDihBox, card_genDihCardSubsets]

end BoxAndHomomorphism

/-! ### 2. Collision Transfer and `SatisfiesCollisionMSTD` -/

section CollisionTransfer

/-- Mapping a subset `A ⊆ fgDihBox ψ α` by `fgDihHom ψ α` preserves its cardinality. -/
theorem card_image_fgDihHom {G J T : Type*} [CommGroup G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] [DecidableEq T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α]
    {A : Finset (GeneralizedDihedral G)} (hA : A ⊆ fgDihBox ψ α) :
    #(A.image (fgDihHom ψ α)) = #A :=
  Finset.card_image_of_injOn ((fgDihHom_bijOn ψ α).injOn.mono hA)

/-- Mapping `A ⊆ fgDihBox ψ α` by `fgDihHom ψ α` preserves `#(genReflPart A)`. -/
theorem card_genReflPart_image_fgDihHom {G J T : Type*} [CommGroup G] [Fintype J]
    [DecidableEq J] [CommGroup T] [Fintype T] [DecidableEq T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ)
    {A : Finset (GeneralizedDihedral G)} (hA : A ⊆ fgDihBox ψ α) :
    #(genReflPart (A.image (fgDihHom ψ α))) = #(genReflPart A) := by
  classical
  refine (Finset.card_bij (fun g _ ↦ fgQuotHom ψ α g) ?_ ?_ ?_).symm
  · intro g hg
    rw [mem_genReflPart_iff] at hg ⊢
    rw [← fgDihHom_refl ψ α g]
    exact Finset.mem_image_of_mem _ hg
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [mem_genReflPart_iff] at hg₁ hg₂
    have h1 : GeneralizedDihedral.refl g₁ ∈ fgDihBox ψ α := hA hg₁
    have h2 : GeneralizedDihedral.refl g₂ ∈ fgDihBox ψ α := hA hg₂
    rw [mem_fgDihBox_iff, GeneralizedDihedral.left_refl] at h1 h2
    exact fgQuotHom_injOn_fgBoxGroup ψ α
      ((mem_fgBoxGroup_iff ψ α _).mpr h1) ((mem_fgBoxGroup_iff ψ α _).mpr h2) heq
  · intro g' hg'
    rw [mem_genReflPart_iff, Finset.mem_image] at hg'
    obtain ⟨x, hxA, hxeq⟩ := hg'
    have hxr : x.right = Multiplicative.ofAdd 1 := by
      rw [← fgDihHom_right ψ α x, hxeq, GeneralizedDihedral.right_refl]
    have hx_refl : x = GeneralizedDihedral.refl x.left := SemidirectProduct.ext rfl hxr
    refine ⟨x.left, mem_genReflPart_iff.mpr (hx_refl ▸ hxA), ?_⟩
    rw [hx_refl, fgDihHom_refl] at hxeq
    exact GeneralizedDihedral.refl_injective hxeq

/-- Every non-redundant collision in `A ⊆ fgDihBox ψ α` maps to a non-redundant collision in
`A.image (fgDihHom ψ α)`, hence
`collisionHalfCount A ≤ collisionHalfCount (A.image (fgDihHom ψ α))`. -/
theorem collisionHalfCount_le_image_fgDihHom {G J T : Type*} [CommGroup G] [Fintype J]
    [DecidableEq J] [CommGroup T] [Fintype T] [DecidableEq T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α]
    {A : Finset (GeneralizedDihedral G)} (hA : A ⊆ fgDihBox ψ α) :
    collisionHalfCount A ≤ collisionHalfCount (A.image (fgDihHom ψ α)) := by
  rw [collisionHalfCount_def, collisionHalfCount_def]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  norm_cast
  let φ := fgDihHom ψ α
  refine Finset.card_le_card_of_injOn (fun q ↦ (φ q.1, φ q.2.1, φ q.2.2.1, φ q.2.2.2)) ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    rw [Finset.mem_coe, mem_nonredundantCollisions_iff, isCollision_iff] at hq ⊢
    rcases hq with ⟨ha, hb, hc, hd, hab, hnonred⟩
    refine ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb,
      Finset.mem_image_of_mem _ hc, Finset.mem_image_of_mem _ hd, ?_, ?_⟩
    · dsimp only
      rw [← map_mul, hab, map_mul]
    · rw [isRedundantQuad_iff_parity] at hnonred ⊢
      have hinj := (fgDihHom_bijOn ψ α).injOn
      rintro (⟨hac, hbd⟩ | ⟨had, hbc, ha1, hb1⟩ | ⟨ha1, hb1, hc1, hd1⟩)
      · exact hnonred (Or.inl ⟨hinj (hA ha) (hA hc) hac, hinj (hA hb) (hA hd) hbd⟩)
      · exact hnonred (Or.inr (Or.inl ⟨hinj (hA ha) (hA hd) had, hinj (hA hb) (hA hc) hbc,
          by simpa [φ] using ha1, by simpa [φ] using hb1⟩))
      · exact hnonred (Or.inr (Or.inr
          ⟨by simpa [φ] using ha1, by simpa [φ] using hb1,
            by simpa [φ] using hc1, by simpa [φ] using hd1⟩))
  · rintro ⟨a₁, b₁, c₁, d₁⟩ hq₁ ⟨a₂, b₂, c₂, d₂⟩ hq₂ heq
    rw [Finset.mem_coe, mem_nonredundantCollisions_iff] at hq₁ hq₂
    have hinj := (fgDihHom_bijOn ψ α).injOn
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hinj (hA hq₁.1) (hA hq₂.1) heq.1)
      (Prod.ext (hinj (hA hq₁.2.1) (hA hq₂.2.1) heq.2.1)
        (Prod.ext (hinj (hA hq₁.2.2.1) (hA hq₂.2.2.1) heq.2.2.1)
          (hinj (hA hq₁.2.2.2.1) (hA hq₂.2.2.2.1) heq.2.2.2)))

/-- Collision-MSTD criterion transfers backwards from `A.image (fgDihHom ψ α)` to `A`. -/
theorem satisfiesCollisionMSTD_of_image_fgDihHom {G J T : Type*} [CommGroup G] [Fintype J]
    [DecidableEq J] [CommGroup T] [Fintype T] [DecidableEq T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α]
    {A : Finset (GeneralizedDihedral G)} (hA : A ⊆ fgDihBox ψ α)
    (hsat : SatisfiesCollisionMSTD (A.image (fgDihHom ψ α))) :
    SatisfiesCollisionMSTD A := by
  rw [satisfiesCollisionMSTD_iff] at hsat ⊢
  have hcard : #(A.image (fgDihHom ψ α)) = #A := card_image_fgDihHom ψ α hA
  have hrefl : #(genReflPart (A.image (fgDihHom ψ α))) = #(genReflPart A) :=
    card_genReflPart_image_fgDihHom ψ α hA
  have hcol := collisionHalfCount_le_image_fgDihHom ψ α hA
  rw [hcard, hrefl] at hsat
  exact ⟨hsat.1, hsat.2.1, by linarith⟩

private theorem card_genDih_satisfied_le_box_isMulDominant {G J T : Type*} [CommGroup G]
    [DecidableEq G] [Fintype J] [DecidableEq J] [CommGroup T] [Fintype T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α m : ℕ) [NeZero α] :
    #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets (fgQuotGroup J α T) m)) ≤
      #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) := by
  classical
  let φ := fgDihHom ψ α
  let pull : Finset (GeneralizedDihedral (fgQuotGroup J α T)) → Finset (GeneralizedDihedral G) :=
    fun B ↦ (fgDihBox ψ α).filter fun x ↦ φ x ∈ B
  have hpull_img : ∀ B : Finset (GeneralizedDihedral (fgQuotGroup J α T)),
      (pull B).image φ = B := fun B ↦ by
    ext y
    simp only [Finset.mem_image, pull, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxB⟩, rfl⟩
      exact hxB
    · intro hyB
      obtain ⟨x, hxBox, hxy⟩ := (fgDihHom_bijOn ψ α).surjOn (Set.mem_univ y)
      exact ⟨x, ⟨Finset.mem_coe.mp hxBox, hxy.symm ▸ hyB⟩, hxy⟩
  refine Finset.card_le_card_of_injOn pull ?_ ?_
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_filter, mem_genDihCardSubsets_iff] at hB
    have hsub : pull B ⊆ fgDihBox ψ α := Finset.filter_subset _ _
    have hcard : #(pull B) = m := by
      rw [← card_image_fgDihHom ψ α hsub, hpull_img B, hB.1]
    have hsat : SatisfiesCollisionMSTD (pull B) :=
      satisfiesCollisionMSTD_of_image_fgDihHom ψ α hsub (by rw [hpull_img B]; exact hB.2)
    rw [Finset.mem_coe, Finset.mem_filter, mem_fgBoxSubsets_iff]
    exact ⟨⟨hsub, hcard⟩, hsat.isMulDominant⟩
  · intro B₁ _ B₂ _ heq
    rw [← hpull_img B₁, ← hpull_img B₂, heq]

private theorem card_box_isDivDominant_lt_isMulDominant_of_half_lt {G J T : Type*} [CommGroup G]
    [DecidableEq G] [Fintype J] [DecidableEq J] [CommGroup T] [Fintype T]
    (ψ : G ≃* (J → Multiplicative ℤ) × T) (α m : ℕ) [NeZero α]
    (hhalf : #(genDihCardSubsets (fgQuotGroup J α T) m) <
      2 * #(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets (fgQuotGroup J α T) m))) :
    #((fgBoxSubsets ψ α m).filter Finset.IsDivDominant) <
      #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) := by
  have hmul := card_genDih_satisfied_le_box_isMulDominant ψ α m
  have hdisj : Disjoint ((fgBoxSubsets ψ α m).filter Finset.IsMulDominant)
      ((fgBoxSubsets ψ α m).filter Finset.IsDivDominant) := by
    rw [Finset.disjoint_left]
    intro A hM hD
    rw [Finset.mem_filter, Finset.isMulDominant_iff] at hM
    rw [Finset.mem_filter, Finset.isDivDominant_iff] at hD
    omega
  have hunion : (fgBoxSubsets ψ α m).filter Finset.IsMulDominant ∪
      (fgBoxSubsets ψ α m).filter Finset.IsDivDominant ⊆ fgBoxSubsets ψ α m :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_fgBoxSubsets] at hsum
  omega

end CollisionTransfer

/-! ### 3. Corollaries `cor_small_m`, `cor_large_n`, `cor_smaller_m` -/

section MainCorollaries

/-- **Corollary `cor_small_m`** (Section 3.2): for a finitely generated abelian group
`G ≃* (J → Multiplicative ℤ) × T`, `α ≥ 1`, quotient `G' = fgQuotGroup J α T` of size `n` with
`j = orderAtMostTwoCount G'`, and `6 ≤ m ≤ c_j * √n`, strictly more than half of
`fgBoxSubsets ψ α m` is MSTD and hence there are strictly more MSTD sets than MDTS sets in
`fgBoxSubsets ψ α m`. -/
theorem cor_small_m {G J T : Type*} [CommGroup G] [DecidableEq G] [Fintype J] [DecidableEq J]
    [CommGroup T] [Fintype T] (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α]
    {m : ℕ} (hm6 : 6 ≤ m)
    (hm_le : (m : ℝ) ≤ cjConst (orderAtMostTwoCount (fgQuotGroup J α T)) *
      Real.sqrt (Fintype.card (fgQuotGroup J α T) : ℝ)) :
    #(fgBoxSubsets ψ α m) < 2 * #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) ∧
      #((fgBoxSubsets ψ α m).filter Finset.IsDivDominant) <
        #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) := by
  have hcnt := smallm_collision_count hm6 hm_le
  have hmul := card_genDih_satisfied_le_box_isMulDominant ψ α m
  rw [← card_fgBoxSubsets ψ α m] at hcnt
  exact ⟨by omega, card_box_isDivDominant_lt_isMulDominant_of_half_lt ψ α m
    (by rw [← card_fgBoxSubsets ψ α m]; exact hcnt)⟩

/-- **Corollary `cor_large_n`** (Section 3.2): for fixed `j₀ : ℕ` and `ε > 0`, there exists `n₀`
such that for any finitely generated abelian group `G ≃* (J → Multiplicative ℤ) × T`, `α ≥ 1`,
quotient `G' = fgQuotGroup J α T` with `n₀ ≤ |G'|`, `orderAtMostTwoCount G' ≤ j₀`, and
`6 ≤ m ≤ (√(2/7) - ε) * √|G'|`, there are strictly more MSTD sets than MDTS sets in
`fgBoxSubsets ψ α m`. -/
theorem cor_large_n.{u, v, w} (j₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (G : Type w) (J : Type u) (T : Type v) [CommGroup G] [DecidableEq G]
      [Fintype J] [DecidableEq J] [CommGroup T] [Fintype T]
      (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α] (m : ℕ),
      n₀ ≤ Fintype.card (fgQuotGroup J α T) →
      orderAtMostTwoCount (fgQuotGroup J α T) ≤ j₀ →
      6 ≤ m →
      (m : ℝ) ≤ (Real.sqrt (2 / 7) - ε) * Real.sqrt (Fintype.card (fgQuotGroup J α T) : ℝ) →
        #(fgBoxSubsets ψ α m) < 2 * #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) ∧
          #((fgBoxSubsets ψ α m).filter Finset.IsDivDominant) <
            #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) := by
  obtain ⟨n₀, hn₀⟩ := largen_collision_count.{max u v} j₀ hε
  refine ⟨n₀, fun G J T _ _ _ _ _ _ ψ α _ m hn hj hm6 hm_le ↦ ?_⟩
  have hcnt := hn₀ (fgQuotGroup J α T) m hn hj hm6 hm_le
  have hmul := card_genDih_satisfied_le_box_isMulDominant ψ α m
  have hlt := card_box_isDivDominant_lt_isMulDominant_of_half_lt ψ α m hcnt
  rw [← card_fgBoxSubsets ψ α m] at hcnt
  exact ⟨by omega, hlt⟩

/-- **Corollary `cor_smaller_m`** (Section 3.2): for any `ε > 0`, there exist `m_eps : ℕ` and
`c_eps : ℕ → ℝ` (`c_eps j > 0`) such that for any finitely generated abelian group
`G ≃* (J → Multiplicative ℤ) × T`, `α ≥ 1`, quotient `G' = fgQuotGroup J α T`, and
`m_eps ≤ m ≤ c_eps (orderAtMostTwoCount G') * √|G'|`, at least a `1 - ε` proportion of
`fgBoxSubsets ψ α m` is MSTD (`Finset.IsMulDominant`). -/
theorem cor_smaller_m.{u, v, w} {ε : ℝ} (hε : 0 < ε) :
    ∃ m_eps : ℕ, ∃ c_eps : ℕ → ℝ, (∀ j, 0 < c_eps j) ∧
      ∀ (G : Type w) (J : Type u) (T : Type v) [CommGroup G] [DecidableEq G]
        [Fintype J] [DecidableEq J] [CommGroup T] [Fintype T]
        (ψ : G ≃* (J → Multiplicative ℤ) × T) (α : ℕ) [NeZero α] (m : ℕ),
        m_eps ≤ m →
        (m : ℝ) ≤ c_eps (orderAtMostTwoCount (fgQuotGroup J α T)) *
          Real.sqrt (Fintype.card (fgQuotGroup J α T) : ℝ) →
          (1 - ε) * (#(fgBoxSubsets ψ α m) : ℝ) ≤
            (#((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) : ℝ) := by
  obtain ⟨m_eps, c_eps, hc_pos, hcnt⟩ := evensmallerm_collision_count.{max u v} hε
  refine ⟨m_eps, c_eps, hc_pos, fun G J T _ _ _ _ _ _ ψ α _ m hm_ge hm_le ↦ ?_⟩
  have h1 := hcnt (fgQuotGroup J α T) m hm_ge hm_le
  have hmul : (#(@Finset.filter _ SatisfiesCollisionMSTD (Classical.decPred _)
        (genDihCardSubsets (fgQuotGroup J α T) m)) : ℝ) ≤
      (#((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) : ℝ) := by
    exact_mod_cast card_genDih_satisfied_le_box_isMulDominant ψ α m
  rw [← card_fgBoxSubsets ψ α m] at h1
  exact h1.trans hmul

/-- Existence of a prime-power direct-product decomposition for an arbitrary finitely generated
commutative group `[CommGroup G] [Group.FG G]` (via
`CommGroup.equiv_free_prod_prod_multiplicative_zmod`) together with the `cor_small_m`,
`cor_large_n`, and `cor_smaller_m` conclusions on its box families `fgBoxSubsets`. -/
theorem fg_exists_decomp_corollaries.{u} (G : Type u) [CommGroup G] [DecidableEq G]
    [Group.FG G] :
    ∃ (ι J : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Fintype J) (_ : DecidableEq J)
      (p : ι → ℕ) (_ : ∀ i, Nat.Prime (p i)) (e : ι → ℕ)
      (_ : ∀ i, NeZero (p i ^ e i))
      (ψ : G ≃* (J → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))),
      (∀ (α : ℕ) [NeZero α] (m : ℕ), 6 ≤ m →
        (m : ℝ) ≤ cjConst (orderAtMostTwoCount
          (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i))))) *
            Real.sqrt (Fintype.card
              (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) : ℝ) →
          #((fgBoxSubsets ψ α m).filter Finset.IsDivDominant) <
            #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant)) ∧
      (∀ (j₀ : ℕ) {ε : ℝ}, 0 < ε → ∃ n₀ : ℕ, ∀ (α : ℕ) [NeZero α] (m : ℕ),
        n₀ ≤ Fintype.card (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) →
        orderAtMostTwoCount
          (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) ≤ j₀ →
        6 ≤ m →
        (m : ℝ) ≤ (Real.sqrt (2 / 7) - ε) * Real.sqrt (Fintype.card
          (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) : ℝ) →
          #((fgBoxSubsets ψ α m).filter Finset.IsDivDominant) <
            #((fgBoxSubsets ψ α m).filter Finset.IsMulDominant)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ m_eps : ℕ, ∃ c_eps : ℕ → ℝ, (∀ j, 0 < c_eps j) ∧
        ∀ (α : ℕ) [NeZero α] (m : ℕ), m_eps ≤ m →
        (m : ℝ) ≤ c_eps (orderAtMostTwoCount
          (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i))))) *
            Real.sqrt (Fintype.card
              (fgQuotGroup J α ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) : ℝ) →
          (1 - ε) * (#(fgBoxSubsets ψ α m) : ℝ) ≤
            (#((fgBoxSubsets ψ α m).filter Finset.IsMulDominant) : ℝ)) := by
  classical
  obtain ⟨ι, J, hι, hJ, p, hp, e, ⟨ψ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have hnz : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  refine ⟨ι, J, hι, inferInstance, hJ, inferInstance, p, hp, e, hnz, ψ, ?_, ?_, ?_⟩
  · intro α _ m hm6 hm_le
    exact (cor_small_m ψ α hm6 hm_le).2
  · intro j₀ ε hε
    obtain ⟨n₀, hn₀⟩ := cor_large_n.{0, 0, u} j₀ hε
    exact ⟨n₀, fun α _ m hn hj hm6 hm_le ↦
      (hn₀ G J ((i : ι) → Multiplicative (ZMod (p i ^ e i))) ψ α m hn hj hm6 hm_le).2⟩
  · intro ε hε
    obtain ⟨m_eps, c_eps, hc_pos, hm_ev⟩ := cor_smaller_m.{0, 0, u} hε
    exact ⟨m_eps, c_eps, hc_pos, fun α _ m hm_ge hm_le ↦
      hm_ev G J ((i : ι) → Multiplicative (ZMod (p i ^ e i))) ψ α m hm_ge hm_le⟩

end MainCorollaries

end Papers.arxiv_2210_00669

end
