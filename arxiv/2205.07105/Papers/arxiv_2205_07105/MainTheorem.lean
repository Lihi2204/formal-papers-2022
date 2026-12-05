module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Karassev, E. Shchepin, V. Valov, "On
   homogeneity of $\mathbb N^\tau$", arXiv:2205.07105, https://arxiv.org/abs/2205.07105.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.ZeroDimBaire.ZeroDimSelection
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2205_07105.AdmissibleSubsets

import Mathlib.SetTheory.Cardinal.Aleph
import Papers.arxiv_2205_07105.CountablePower
import Papers.arxiv_2205_07105.TransfiniteTower

/-!
# Theorem 1.1, Corollary 1.2, Homogeneity of $\mathbb{N}^\tau$, and Section 1 Sharpness

This module completes the formalization of Karassev--Shchepin--Valov (`arXiv:2205.07105`):

1. **Theorem 1.1 (`exists_homeomorph_prod_extending_isCompact_of_hasZeroDimCompactification` and
   `exists_homeomorph_prod_extending_isCompact`)**: for any zero-dimensional Tychonoff space `Y`
   (equivalently, a space admitting a zero-dimensional Hausdorff compactification) and any infinite
   index type `I` (`#I ≥ ℵ₀`), every `Y`-preserving homeomorphism `f : P ≃ₜ K` between compact
   subsets `P, K : Set (Y × (I → ℕ))` extends to a `Y`-preserving autohomeomorphism
   `F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ))`.
2. **Corollary 1.2 (`exists_homeomorph_piNat_extending_isCompact`)**: instantiating Theorem 1.1 at
   the one-point space `Y = PUnit`, every homeomorphism `f : P ≃ₜ K` between compact subsets
   `P, K : Set (I → ℕ)` (`[Infinite I]`) extends to an autohomeomorphism of `I → ℕ`.
3. **Homogeneity of $\mathbb{N}^\tau$ (`isTopologicallyHomogeneous_piNat`,
   `isNHomogeneous_piNat`)**: for every infinite index type `I`, the product `I → ℕ` is
   topologically homogeneous and $n$-homogeneous for every `n : ℕ`.
4. **Section 1 $G_\delta$ sharpness obstruction
   (`not_exists_homeomorph_extending_of_isGδ_ne`,
   `exists_closed_isNowhereDense_homeomorph_not_extendable_aleph1`)**: whenever exactly one of two
   homeomorphic subsets `P, K` of a space `X` is $G_\delta$, no homeomorphism `P ≃ₜ K` extends to
   an autohomeomorphism of `X`; on $\mathbb{N}^{\aleph_1}$, Pollard's extension theorem for
   arbitrary closed nowhere dense subsets fails because there exist homeomorphic closed nowhere
   dense subsets `P` ($G_\delta$) and `K` (non-$G_\delta$).
5. **Non-vacuity witnesses (`witness_theorem_1_1_uncountable`,
   `witness_corollary_1_2_uncountable`, `witness_lemma_2_1`, `witness_lemma_2_2_admissible`)**:
   explicit non-trivial compact subsets, homeomorphisms, and countable proper $f$-admissible
   subsets witnessing Lemma 2.1, Lemma 2.2, Theorem 1.1, and Corollary 1.2.

## Main declarations

* Theorem 1.1 (`TopologicalSpace.HasZeroDimCompactification Y` form):
  `exists_homeomorph_prod_extending_isCompact_of_hasZeroDimCompactification`.
* `Papers.arxiv_2205_07105.exists_homeomorph_prod_extending_isCompact`: Theorem 1.1 formulated via
  `[T35Space Y] [ZeroDimensionalSpace Y]`.
* `Papers.arxiv_2205_07105.exists_homeomorph_piNat_extending_isCompact`: Corollary 1.2.
* `Papers.arxiv_2205_07105.isTopologicallyHomogeneous_piNat`,
  `Papers.arxiv_2205_07105.isNHomogeneous_piNat`: homogeneity and $n$-homogeneity of `I → ℕ`.
* `Papers.arxiv_2205_07105.not_exists_homeomorph_extending_of_isGδ_ne`,
  `Papers.arxiv_2205_07105.exists_closed_isNowhereDense_homeomorph_not_extendable_aleph1`:
  general $G_\delta$ non-extendability obstruction and Section 1 counterexample on
  $\mathbb{N}^{\aleph_1}$ showing compactness cannot be weakened to closed nowhere dense.
* `Papers.arxiv_2205_07105.witness_theorem_1_1_uncountable`,
  `Papers.arxiv_2205_07105.witness_corollary_1_2_uncountable`,
  `Papers.arxiv_2205_07105.witness_lemma_2_1`,
  `Papers.arxiv_2205_07105.witness_lemma_2_2_admissible`: unconditional non-degenerate
  joint-hypothesis witnesses.

## Source correspondence

* `arXiv:2205.07105` (`main.tex`, Section 1, line 165): general
  $G_\delta$ obstruction (`not_exists_homeomorph_extending_of_isGδ_ne`) and failure of Pollard's
  theorem for closed nowhere dense sets in $\mathbb{N}^{\aleph_1}$ when one is $G_\delta$ and the
  other is not (`exists_closed_isNowhereDense_homeomorph_not_extendable_aleph1`).
* `arXiv:2205.07105` (`main.tex`, Theorem 1.1 ,
  lines 167–169, and Proof of Theorem 1.1, lines 278–312):
  `exists_homeomorph_prod_extending_isCompact_of_hasZeroDimCompactification`,
  `exists_homeomorph_prod_extending_isCompact`.
* `arXiv:2205.07105` (`main.tex`, Corollary 1.2, lines 171–174, and
  Proof of Corollary 1.2, line 314): `exists_homeomorph_piNat_extending_isCompact`,
  `isTopologicallyHomogeneous_piNat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07105

open Filter Function Set TopologicalSpace Topology
open scoped Cardinal Ordinal

section MainTheorem

/-- **Uncountable case of Theorem 1.1 (`arXiv:2205.07105`)** for an arbitrary uncountable index
type `I`, transferred from the initial ordinal `(Cardinal.mk I).ord.ToType` via a bijection
`I ≃ (Cardinal.mk I).ord.ToType`. -/
theorem exists_homeomorph_uncountable_extending_isCompact
    {Y I : Type*} [TopologicalSpace Y] [Uncountable I]
    (hY : TopologicalSpace.HasZeroDimCompactification Y)
    {P K : Set (Y × (I → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (hf : ∀ z : P, (f z).1.1 = z.1.1) :
    ∃ F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ)),
      (∀ p : Y × (I → ℕ), (F p).1 = p.1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  let e : I ≃ (Cardinal.mk I).ord.ToType :=
    (Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk I))).some.symm
  let ψ : (Y × (I → ℕ)) ≃ₜ (Y × ((Cardinal.mk I).ord.ToType → ℕ)) :=
    (Homeomorph.refl Y).prodCongr (@Homeomorph.piCongrLeft _ _ (fun _ ↦ ℕ) _ e)
  let P' : Set (Y × ((Cardinal.mk I).ord.ToType → ℕ)) := ψ '' P
  let K' : Set (Y × ((Cardinal.mk I).ord.ToType → ℕ)) := ψ '' K
  let eP : P ≃ₜ P' := ψ.image P
  let eK : K ≃ₜ K' := ψ.image K
  let f' : P' ≃ₜ K' := (eP.symm.trans f).trans eK
  have hf' : ∀ z : P', (f' z).1.1 = z.1.1 := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩
    have heP : eP.symm ⟨ψ w, Set.mem_image_of_mem ψ hw⟩ = ⟨w, hw⟩ :=
      eP.symm_apply_apply ⟨w, hw⟩
    change (ψ (f (eP.symm ⟨ψ w, Set.mem_image_of_mem ψ hw⟩)).1).1 = (ψ w).1
    rw [heP]
    exact hf ⟨w, hw⟩
  obtain ⟨F', hF'fst, hF'ext⟩ := exists_homeomorph_uncountable_ord_extending_isCompact
    hY (hP.image ψ.continuous) (hK.image ψ.continuous) f' hf'
  refine ⟨(ψ.trans F').trans ψ.symm, fun p ↦ ?_, fun z ↦ ?_⟩
  · change (ψ.symm (F' (ψ p))).1 = p.1
    dsimp [ψ]
    exact hF'fst (ψ p)
  · have h1 := hF'ext ⟨ψ z.1, Set.mem_image_of_mem ψ z.2⟩
    have heP : eP.symm ⟨ψ z.1, Set.mem_image_of_mem ψ z.2⟩ = z := eP.symm_apply_apply z
    change ψ.symm (F' (ψ z.1)) = (f z).1
    rw [h1]
    change ψ.symm (ψ (f (eP.symm ⟨ψ z.1, Set.mem_image_of_mem ψ z.2⟩)).1) = (f z).1
    rw [heP, ψ.symm_apply_apply]

/-- **Theorem 1.1 (`arXiv:2205.07105`, )** stated with the paper's explicit
definition of zero-dimensional Tychonoff space (`TopologicalSpace.HasZeroDimCompactification Y`):
for any zero-dimensional Tychonoff space `Y`, any infinite index type `I` (`#I ≥ ℵ₀`), and any
compact subsets `P, K : Set (Y × (I → ℕ))`, every homeomorphism `f : P ≃ₜ K` preserving the first
coordinate extends to an autohomeomorphism `F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ))` preserving the
first coordinate. -/
theorem exists_homeomorph_prod_extending_isCompact_of_hasZeroDimCompactification
    {Y I : Type*} [TopologicalSpace Y] [Infinite I]
    (hY : TopologicalSpace.HasZeroDimCompactification Y)
    {P K : Set (Y × (I → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (hf : ∀ z : P, (f z).1.1 = z.1.1) :
    ∃ F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ)),
      (∀ p : Y × (I → ℕ), (F p).1 = p.1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  by_cases hcnt : Countable I
  · obtain ⟨F, hFfst, hFext⟩ := exists_homeomorph_prod_countable_extending_isCompact
      hY hP hK f (Homeomorph.refl Y) (fun z ↦ (hf z).symm)
    exact ⟨F, fun p ↦ (hFfst p).symm, hFext⟩
  · have _ : Uncountable I := not_countable_iff.mp hcnt
    exact exists_homeomorph_uncountable_extending_isCompact hY hP hK f hf

/-- **Theorem 1.1 (`arXiv:2205.07105`, )** stated directly for a Tychonoff
zero-dimensional space `[T35Space Y] [ZeroDimensionalSpace Y]`: for any infinite index type `I`
and compact subsets `P, K : Set (Y × (I → ℕ))`, every `Y`-preserving homeomorphism `f : P ≃ₜ K`
extends to a `Y`-preserving autohomeomorphism `F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ))`. -/
theorem exists_homeomorph_prod_extending_isCompact
    {Y I : Type*} [TopologicalSpace Y] [T35Space Y] [ZeroDimensionalSpace Y] [Infinite I]
    {P K : Set (Y × (I → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (hf : ∀ z : P, (f z).1.1 = z.1.1) :
    ∃ F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ)),
      (∀ p : Y × (I → ℕ), (F p).1 = p.1) ∧ (∀ z : P, F z.1 = (f z).1) :=
  exists_homeomorph_prod_extending_isCompact_of_hasZeroDimCompactification
    (TopologicalSpace.hasZeroDimCompactification_iff_t35Space_and_zeroDimensionalSpace.mpr
      ⟨‹T35Space Y›, ‹ZeroDimensionalSpace Y›⟩)
    hP hK f hf

/-- **Corollary 1.2 (`arXiv:2205.07105`)**: let `P` and `K` be compact subsets of `I → ℕ` with
`[Infinite I]` (`#I ≥ ℵ₀`). Then every homeomorphism `f : P ≃ₜ K` can be extended to an
autohomeomorphism `F : (I → ℕ) ≃ₜ (I → ℕ)`.

Following the paper (`main.tex`, line 314), this is obtained from Theorem 1.1 by instantiating
`Y` to the one-point space `PUnit`. -/
theorem exists_homeomorph_piNat_extending_isCompact
    {I : Type*} [Infinite I]
    {P K : Set (I → ℕ)} (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) :
    ∃ F : (I → ℕ) ≃ₜ (I → ℕ), ∀ z : P, F z.1 = (f z).1 := by
  let ψ : (PUnit.{1} × (I → ℕ)) ≃ₜ (I → ℕ) := Homeomorph.punitProd (I → ℕ)
  let P' : Set (PUnit.{1} × (I → ℕ)) := ψ.symm '' P
  let K' : Set (PUnit.{1} × (I → ℕ)) := ψ.symm '' K
  let eP : P ≃ₜ P' := ψ.symm.image P
  let eK : K ≃ₜ K' := ψ.symm.image K
  let f' : P' ≃ₜ K' := (eP.symm.trans f).trans eK
  obtain ⟨F', _, hF'ext⟩ := exists_homeomorph_prod_extending_isCompact
    (hP.image ψ.symm.continuous) (hK.image ψ.symm.continuous) f' (fun _ ↦ rfl)
  refine ⟨(ψ.symm.trans F').trans ψ, fun z ↦ ?_⟩
  have h1 := hF'ext ⟨ψ.symm z.1, Set.mem_image_of_mem ψ.symm z.2⟩
  have heP : eP.symm ⟨ψ.symm z.1, Set.mem_image_of_mem ψ.symm z.2⟩ = z :=
    eP.symm_apply_apply z
  change ψ (F' (ψ.symm z.1)) = (f z).1
  rw [h1]
  change ψ (ψ.symm (f (eP.symm ⟨ψ.symm z.1, Set.mem_image_of_mem ψ.symm z.2⟩)).1) = (f z).1
  rw [heP, ψ.apply_symm_apply]

/-- **Homogeneity of $\mathbb{N}^\tau$ (point-transitivity)**: for any infinite index type `I` and
any `x y : I → ℕ`, there exists an autohomeomorphism `F : (I → ℕ) ≃ₜ (I → ℕ)` with `F x = y`. -/
theorem exists_homeomorph_piNat_apply_eq
    {I : Type*} [Infinite I] (x y : I → ℕ) :
    ∃ F : (I → ℕ) ≃ₜ (I → ℕ), F x = y := by
  let f : ({x} : Set (I → ℕ)) ≃ₜ ({y} : Set (I → ℕ)) :=
    { toFun := fun _ ↦ ⟨y, Set.mem_singleton y⟩
      invFun := fun _ ↦ ⟨x, Set.mem_singleton x⟩
      left_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hz).symm
      right_inv := fun ⟨_, hw⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hw).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  obtain ⟨F, hF⟩ := exists_homeomorph_piNat_extending_isCompact
    isCompact_singleton isCompact_singleton f
  exact ⟨F, hF ⟨x, Set.mem_singleton x⟩⟩

/-- **Main title theorem (`arXiv:2205.07105`, "On homogeneity of $\mathbb{N}^\tau$")**: for every
infinite index type `I`, the generalized Baire power `I → ℕ` is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_piNat (I : Type*) [Infinite I] :
    TopologicalSpace.IsTopologicallyHomogeneous (I → ℕ) where
  exists_homeomorph_apply_eq := exists_homeomorph_piNat_apply_eq

/-- **$n$-homogeneity of $\mathbb{N}^\tau$ (`arXiv:2205.07105`)**: for every infinite index type
`I` and every `n : ℕ`, any injective `n`-tuple in `I → ℕ` maps to any other injective `n`-tuple
via an autohomeomorphism of `I → ℕ` (extending the bijection between the two finite compact
ranges via Corollary 1.2). -/
theorem isNHomogeneous_piNat (I : Type*) [Infinite I] (n : ℕ) :
    TopologicalSpace.IsNHomogeneous (I → ℕ) n := by
  rw [TopologicalSpace.isNHomogeneous_iff]
  intro u v hu hv
  let e : Set.range u ≃ Set.range v :=
    (Equiv.ofInjective u hu).symm.trans (Equiv.ofInjective v hv)
  have he_apply : ∀ i : Fin n, e ⟨u i, Set.mem_range_self i⟩ = ⟨v i, Set.mem_range_self i⟩ := by
    intro i
    apply Subtype.ext
    change v ((Equiv.ofInjective u hu).symm ⟨u i, Set.mem_range_self i⟩) = v i
    rw [Equiv.ofInjective_symm_apply]
  have _ : Finite (Set.range u) := Set.finite_range u
  have _ : Finite (Set.range v) := Set.finite_range v
  let f : Set.range u ≃ₜ Set.range v :=
    { toEquiv := e
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  obtain ⟨F, hF⟩ := exists_homeomorph_piNat_extending_isCompact
    (Set.finite_range u).isCompact (Set.finite_range v).isCompact f
  refine ⟨F, fun i ↦ ?_⟩
  exact (hF ⟨u i, Set.mem_range_self i⟩).trans (congr_arg Subtype.val (he_apply i))

end MainTheorem

section Section1Sharpness

/-- **General $G_\delta$ non-extendability obstruction**: if `P, K : Set X` are subsets of a
topological space `X` such that exactly one of `P` and `K` is a $G_\delta$ set, then no
homeomorphism `g : P ≃ₜ K` extends to an autohomeomorphism `F : X ≃ₜ X`. -/
theorem not_exists_homeomorph_extending_of_isGδ_ne
    {X : Type*} [TopologicalSpace X] {P K : Set X}
    (hGδ : (IsGδ P ∧ ¬ IsGδ K) ∨ (¬ IsGδ P ∧ IsGδ K))
    (g : P ≃ₜ K) (F : X ≃ₜ X) :
    ¬ ∀ z : P, F z.1 = (g z).1 := by
  intro hFg
  have hFK : F '' P = K := by
    ext y
    constructor
    · rintro ⟨x, hxP, rfl⟩
      rw [hFg ⟨x, hxP⟩]
      exact (g ⟨x, hxP⟩).2
    · intro hyK
      refine ⟨(g.symm ⟨y, hyK⟩).1, (g.symm ⟨y, hyK⟩).2, ?_⟩
      rw [hFg (g.symm ⟨y, hyK⟩), Homeomorph.apply_symm_apply]
  rcases hGδ with ⟨hP, hK⟩ | ⟨hP, hK⟩
  · apply hK
    rw [← hFK, F.image_eq_preimage_symm P]
    exact hP.preimage F.symm.continuous
  · apply hP
    rw [← F.injective.preimage_image P, hFK]
    exact hK.preimage F.continuous

/-- Helper: on a sum `A ⊕ A` and an embedding `emb : ℕ ↪ A`, the sub-product fixing countably
many coordinates `Sum.inl (emb n)` is closed, nowhere dense, and $G_\delta$. -/
private theorem countable_slice_isClosed_isNowhereDense_isGδ
    {A : Type*} (emb : ℕ ↪ A) :
    let P : Set ((A ⊕ A) → ℕ) := {x | ∀ n : ℕ, x (Sum.inl (emb n)) = 0}
    IsClosed P ∧ IsNowhereDense P ∧ IsGδ P := by
  intro P
  classical
  have hP_eq : P = ⋂ n : ℕ, {x : (A ⊕ A) → ℕ | x (Sum.inl (emb n)) = 0} := by
    ext x
    simp [P]
  have hopen : ∀ n : ℕ, IsOpen {x : (A ⊕ A) → ℕ | x (Sum.inl (emb n)) = 0} := fun n ↦
    (continuous_apply (Sum.inl (emb n))).isOpen_preimage {0} (isOpen_discrete {0})
  have hclosed : ∀ n : ℕ, IsClosed {x : (A ⊕ A) → ℕ | x (Sum.inl (emb n)) = 0} := fun n ↦
    isClosed_eq (continuous_apply (Sum.inl (emb n))) continuous_const
  have hP_cl : IsClosed P := hP_eq ▸ isClosed_iInter hclosed
  refine ⟨hP_cl, ?_, hP_eq ▸ .iInter_of_isOpen hopen⟩
  change interior (closure P) = ∅
  rw [hP_cl.closure_eq]
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_interior_iff_mem_nhds, nhds_pi, Filter.mem_pi] at hx
  obtain ⟨I, hIfin, t, ht, htP⟩ := hx
  have hfin_pre : {n : ℕ | Sum.inl (emb n) ∈ I}.Finite :=
    hIfin.preimage (Sum.inl_injective.comp emb.injective).injOn
  obtain ⟨n₀, hn₀⟩ := Infinite.exists_notMem_finset hfin_pre.toFinset
  rw [Set.Finite.mem_toFinset] at hn₀
  let y : (A ⊕ A) → ℕ := Function.update x (Sum.inl (emb n₀)) (x (Sum.inl (emb n₀)) + 1)
  have hy_mem : y ∈ Set.pi I t := by
    intro j hj
    have hj_ne : j ≠ Sum.inl (emb n₀) := fun h ↦ hn₀ (show Sum.inl (emb n₀) ∈ I from h ▸ hj)
    simp only [y, Function.update_of_ne hj_ne]
    exact mem_of_mem_nhds (ht j)
  have hyn₀ : y (Sum.inl (emb n₀)) = 0 := htP hy_mem n₀
  simp [y] at hyn₀

/-- Helper: on a sum `A ⊕ A` with `[Uncountable A]`, the sub-product fixing all right-hand
coordinates `Sum.inr a` is closed, nowhere dense, and NOT $G_\delta$. -/
private theorem uncountable_slice_isClosed_isNowhereDense_not_isGδ
    {A : Type*} [Uncountable A] :
    let K : Set ((A ⊕ A) → ℕ) := {x | ∀ a : A, x (Sum.inr a) = 0}
    IsClosed K ∧ IsNowhereDense K ∧ ¬ IsGδ K := by
  intro K
  classical
  have hK_eq : K = ⋂ a : A, {x : (A ⊕ A) → ℕ | x (Sum.inr a) = 0} := by
    ext x
    simp [K]
  have hclosed : ∀ a : A, IsClosed {x : (A ⊕ A) → ℕ | x (Sum.inr a) = 0} := fun a ↦
    isClosed_eq (continuous_apply (Sum.inr a)) continuous_const
  have hK_cl : IsClosed K := hK_eq ▸ isClosed_iInter hclosed
  refine ⟨hK_cl, ?_, ?_⟩
  · change interior (closure K) = ∅
    rw [hK_cl.closure_eq]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [mem_interior_iff_mem_nhds, nhds_pi, Filter.mem_pi] at hx
    obtain ⟨I, hIfin, t, ht, htK⟩ := hx
    have hfin_pre : {a : A | Sum.inr a ∈ I}.Finite :=
      hIfin.preimage Sum.inr_injective.injOn
    obtain ⟨a₀, ha₀⟩ := Infinite.exists_notMem_finset hfin_pre.toFinset
    rw [Set.Finite.mem_toFinset] at ha₀
    let y : (A ⊕ A) → ℕ := Function.update x (Sum.inr a₀) (x (Sum.inr a₀) + 1)
    have hy_mem : y ∈ Set.pi I t := by
      intro j hj
      have hj_ne : j ≠ Sum.inr a₀ := fun h ↦ ha₀ (show Sum.inr a₀ ∈ I from h ▸ hj)
      simp only [y, Function.update_of_ne hj_ne]
      exact mem_of_mem_nhds (ht j)
    have hya₀ : y (Sum.inr a₀) = 0 := htK hy_mem a₀
    simp [y] at hya₀
  · rw [isGδ_iff_eq_iInter_nat]
    rintro ⟨U, hUopen, hKU⟩
    have h0K : (0 : (A ⊕ A) → ℕ) ∈ K := fun _ ↦ rfl
    have h0U : ∀ n : ℕ, (0 : (A ⊕ A) → ℕ) ∈ U n := fun n ↦
      Set.mem_iInter.mp (hKU ▸ h0K) n
    have hexF : ∀ n : ℕ, ∃ F : Finset (A ⊕ A),
        ∀ x : (A ⊕ A) → ℕ, (∀ j ∈ F, x j = 0) → x ∈ U n := by
      intro n
      have hnhds : U n ∈ 𝓝 (0 : (A ⊕ A) → ℕ) := (hUopen n).mem_nhds (h0U n)
      rw [nhds_pi, Filter.mem_pi] at hnhds
      obtain ⟨I, hIfin, t, ht, htU⟩ := hnhds
      refine ⟨hIfin.toFinset, fun x hx ↦ htU fun j hj ↦ ?_⟩
      have hxj : x j = 0 := hx j (hIfin.mem_toFinset.mpr hj)
      rw [hxj]
      exact mem_of_mem_nhds (ht j)
    choose F hF using hexF
    let S_used : Set A := ⋃ n : ℕ, {a : A | Sum.inr a ∈ F n}
    have hS_cnt : S_used.Countable :=
      Set.countable_iUnion fun n ↦
        ((F n).finite_toSet.preimage Sum.inr_injective.injOn).countable
    have hex_notMem : ∃ a₀ : A, a₀ ∉ S_used := by
      by_contra hall
      push Not at hall
      have huniv_cnt : (Set.univ : Set A).Countable := Set.eq_univ_of_forall hall ▸ hS_cnt
      exact not_countable_iff.mpr ‹Uncountable A› (Set.countable_univ_iff.mp huniv_cnt)
    obtain ⟨a₀, ha₀⟩ := hex_notMem
    let x₀ : (A ⊕ A) → ℕ := fun j ↦ if j = Sum.inr a₀ then 1 else 0
    have hx₀_U : ∀ n : ℕ, x₀ ∈ U n := by
      intro n
      refine hF n x₀ fun j hjF ↦ ?_
      simp only [x₀, ite_eq_right_iff, one_ne_zero, imp_false]
      intro hjeq
      subst hjeq
      exact ha₀ (Set.mem_iUnion.mpr ⟨n, hjF⟩)
    have hx₀_K : x₀ ∈ K := hKU.symm ▸ Set.mem_iInter.mpr hx₀_U
    have hx₀_a₀ : x₀ (Sum.inr a₀) = 0 := hx₀_K a₀
    simp [x₀] at hx₀_a₀

/-- **Section 1 $G_\delta$ sharpness obstruction (`arXiv:2205.07105`, line 165)**:
Pollard's extension theorem for arbitrary closed nowhere dense subsets fails on
$\mathbb{N}^{\aleph_1}$ (`(Cardinal.aleph 1).ord.ToType → ℕ`): there exist closed nowhere dense
subsets `P, K` and a homeomorphism `f : P ≃ₜ K` such that `P` is $G_\delta$ while `K` is not
$G_\delta$, and **no** homeomorphism `g : P ≃ₜ K` extends to an autohomeomorphism of
$\mathbb{N}^{\aleph_1}$. -/
theorem exists_closed_isNowhereDense_homeomorph_not_extendable_aleph1 :
    let I := (Cardinal.aleph 1).ord.ToType
    ∃ (P K : Set (I → ℕ)),
      IsClosed P ∧ IsNowhereDense P ∧ IsGδ P ∧
      IsClosed K ∧ IsNowhereDense K ∧ ¬ IsGδ K ∧
      Nonempty (P ≃ₜ K) ∧
      ∀ (g : P ≃ₜ K) (F : (I → ℕ) ≃ₜ (I → ℕ)), ¬ ∀ z : P, F z.1 = (g z).1 := by
  intro I
  classical
  have haleph1 : Cardinal.aleph0 < Cardinal.aleph 1 :=
    Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have hIcard : Cardinal.mk I = Cardinal.aleph 1 :=
    Cardinal.mk_ord_toType (Cardinal.aleph 1)
  have _ : Uncountable I :=
    Cardinal.aleph0_lt_mk_iff.mp (hIcard ▸ haleph1)
  have hsum_card : Cardinal.mk (I ⊕ I) = Cardinal.mk I := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, hIcard,
      Cardinal.add_eq_self haleph1.le]
  let e : (I ⊕ I) ≃ I := (Cardinal.eq.mp hsum_card).some
  let ψ : ((I ⊕ I) → ℕ) ≃ₜ (I → ℕ) := @Homeomorph.piCongrLeft _ _ (fun _ ↦ ℕ) _ e
  let emb : ℕ ↪ I := Infinite.natEmbedding I
  let P₀ : Set ((I ⊕ I) → ℕ) := {x | ∀ n : ℕ, x (Sum.inl (emb n)) = 0}
  let K₀ : Set ((I ⊕ I) → ℕ) := {x | ∀ a : I, x (Sum.inr a) = 0}
  obtain ⟨hP₀_cl, hP₀_nd, hP₀_gd⟩ := countable_slice_isClosed_isNowhereDense_isGδ emb
  obtain ⟨hK₀_cl, hK₀_nd, hK₀_ngd⟩ := uncountable_slice_isClosed_isNowhereDense_not_isGδ (A := I)
  -- Show `P₀ ≃ₜ (I → ℕ)` and `K₀ ≃ₜ (I → ℕ)`, hence `Nonempty (P₀ ≃ₜ K₀)`.
  let S_left : Set (I ⊕ I) := Set.range (Sum.inl ∘ emb)
  have hS_left_cnt : S_left.Countable := Set.countable_range _
  have hS_left_lt : Cardinal.mk S_left < Cardinal.mk (I ⊕ I) := by
    rw [hsum_card, hIcard]
    exact (Set.Countable.le_aleph0 hS_left_cnt).trans_lt haleph1
  have hcompl_card : Cardinal.mk ↑S_leftᶜ = Cardinal.mk I := by
    have hsum : Cardinal.mk S_left + Cardinal.mk ↑S_leftᶜ = Cardinal.mk (I ⊕ I) := by
      simpa using Cardinal.mk_sum_compl S_left
    rw [hsum_card, hIcard] at hsum hS_left_lt
    exact le_antisymm
      ((le_add_self.trans hsum.le).trans hIcard.ge)
      (by
        by_contra hlt
        rw [not_le] at hlt
        rw [hIcard] at hlt
        have hlt' := Cardinal.add_lt_of_lt haleph1.le hS_left_lt hlt
        rw [hsum] at hlt'
        exact lt_irrefl _ hlt')
  let eP_idx : ↑S_leftᶜ ≃ I := (Cardinal.eq.mp hcompl_card).some
  let hP₀_homeo : P₀ ≃ₜ (I → ℕ) :=
    { toFun := fun x i ↦ x.1 (eP_idx.symm i).1
      invFun := fun y ↦ ⟨fun j ↦ if hj : j ∈ S_left then 0 else y (eP_idx ⟨j, hj⟩), by
        intro n
        have hn : Sum.inl (emb n) ∈ S_left := ⟨n, rfl⟩
        exact dite_eq_left hn⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        funext j
        dsimp only
        by_cases hj : j ∈ S_left
        · rw [dite_eq_left hj]
          rcases hj with ⟨n, rfl⟩
          exact (x.2 n).symm
        · rw [dite_eq_right hj]
          have hj' : (eP_idx.symm (eP_idx ⟨j, hj⟩)).1 = j :=
            congr_arg Subtype.val (eP_idx.symm_apply_apply ⟨j, hj⟩)
          rw [hj']
      right_inv := fun y ↦ by
        funext i
        dsimp only
        have hi : (eP_idx.symm i).1 ∉ S_left := (eP_idx.symm i).2
        rw [dite_eq_right hi]
        have heq : (⟨(eP_idx.symm i).1, hi⟩ : ↑S_leftᶜ) = eP_idx.symm i := Subtype.ext rfl
        rw [heq, eP_idx.apply_symm_apply]
      continuous_toFun :=
        continuous_pi fun i ↦ (continuous_apply (eP_idx.symm i).1).comp continuous_subtype_val
      continuous_invFun := by
        refine (continuous_pi fun j ↦ ?_).subtype_mk _
        by_cases hj : j ∈ S_left
        · simp only [hj, ↓reduceDIte]
          exact continuous_const
        · simp only [hj, ↓reduceDIte]
          exact continuous_apply (eP_idx ⟨j, hj⟩) }
  let hK₀_homeo : K₀ ≃ₜ (I → ℕ) :=
    { toFun := fun x a ↦ x.1 (Sum.inl a)
      invFun := fun y ↦ ⟨Sum.elim y (fun _ ↦ 0), fun _ ↦ rfl⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        funext j
        rcases j with a | a
        · rfl
        · exact (x.2 a).symm
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        continuous_pi fun a ↦ (continuous_apply (Sum.inl a)).comp continuous_subtype_val
      continuous_invFun := by
        refine (continuous_pi fun j ↦ ?_).subtype_mk _
        rcases j with a | a
        · exact continuous_apply a
        · exact continuous_const }
  let P : Set (I → ℕ) := ψ '' P₀
  let K : Set (I → ℕ) := ψ '' K₀
  have hP_cl : IsClosed P := ψ.isClosedEmbedding.isClosedMap P₀ hP₀_cl
  have hK_cl : IsClosed K := ψ.isClosedEmbedding.isClosedMap K₀ hK₀_cl
  have hP_nd : IsNowhereDense P := by
    have hintP₀ : interior P₀ = ∅ := by
      change interior {x : (I ⊕ I) → ℕ | ∀ n : ℕ, x (Sum.inl (emb n)) = 0} = ∅
      rw [← hP₀_cl.closure_eq]
      exact hP₀_nd
    change interior (closure P) = ∅
    rw [hP_cl.closure_eq]
    change interior (ψ '' P₀) = ∅
    rw [← ψ.image_interior P₀, hintP₀, Set.image_empty]
  have hK_nd : IsNowhereDense K := by
    have hintK₀ : interior K₀ = ∅ := by
      change interior {x : (I ⊕ I) → ℕ | ∀ a : I, x (Sum.inr a) = 0} = ∅
      rw [← hK₀_cl.closure_eq]
      exact hK₀_nd
    change interior (closure K) = ∅
    rw [hK_cl.closure_eq]
    change interior (ψ '' K₀) = ∅
    rw [← ψ.image_interior K₀, hintK₀, Set.image_empty]
  have hP_gd : IsGδ P := by
    change IsGδ (ψ '' P₀)
    rw [ψ.image_eq_preimage_symm P₀]
    exact hP₀_gd.preimage ψ.symm.continuous
  have hK_ngd : ¬ IsGδ K := by
    intro hK_gd
    apply hK₀_ngd
    have h1 : K₀ = ψ ⁻¹' (ψ '' K₀) := (ψ.injective.preimage_image K₀).symm
    change IsGδ K₀
    rw [h1]
    exact hK_gd.preimage ψ.continuous
  let f₀ : P ≃ₜ K :=
    (((ψ.image P₀).symm.trans hP₀_homeo).trans hK₀_homeo.symm).trans (ψ.image K₀)
  refine ⟨P, K, hP_cl, hP_nd, hP_gd, hK_cl, hK_nd, hK_ngd, ⟨f₀⟩, fun g F ↦ ?_⟩
  exact not_exists_homeomorph_extending_of_isGδ_ne (Or.inl ⟨hP_gd, hK_ngd⟩) g F

end Section1Sharpness

section NonVacuityWitnesses

/-- Auxiliary non-degenerate two-point compact subsets `P ≠ K` in `(ℕ → Bool) × (I → ℕ)` and a
homeomorphism `f : P ≃ₜ K` covering an autohomeomorphism `g : (ℕ → Bool) ≃ₜ (ℕ → Bool)`. -/
private theorem exists_two_point_compact_homeomorph_prod {I : Type*} [Nonempty I]
    (g : (ℕ → Bool) ≃ₜ (ℕ → Bool)) :
    ∃ (P K : Set ((ℕ → Bool) × (I → ℕ))) (_ : IsCompact P) (_ : IsCompact K) (f : P ≃ₜ K),
      P ≠ K ∧ P.Nontrivial ∧ (∀ z : P, g z.1.1 = (f z).1.1) := by
  classical
  let i₀ : I := Classical.arbitrary I
  let y₀ : ℕ → Bool := fun _ ↦ false
  let y₁ : ℕ → Bool := fun _ ↦ true
  let x₀ : I → ℕ := fun _ ↦ 0
  let x₁ : I → ℕ := fun _ ↦ 1
  let x₂ : I → ℕ := fun _ ↦ 2
  let p₀ : (ℕ → Bool) × (I → ℕ) := (y₀, x₀)
  let p₁ : (ℕ → Bool) × (I → ℕ) := (y₁, x₀)
  let q₀ : (ℕ → Bool) × (I → ℕ) := (g y₀, x₁)
  let q₁ : (ℕ → Bool) × (I → ℕ) := (g y₁, x₂)
  have hy_ne : y₀ ≠ y₁ := fun h ↦ by
    have : y₀ 0 = y₁ 0 := congr_fun h 0
    simp [y₀, y₁] at this
  have hp_ne : p₀ ≠ p₁ := fun h ↦ hy_ne (congr_arg Prod.fst h)
  have hq_ne : q₀ ≠ q₁ := fun h ↦ hy_ne (g.injective (congr_arg Prod.fst h))
  let P : Set ((ℕ → Bool) × (I → ℕ)) := {p₀, p₁}
  let K : Set ((ℕ → Bool) × (I → ℕ)) := {q₀, q₁}
  have hP : IsCompact P := isCompact_singleton.union isCompact_singleton
  have hK : IsCompact K := isCompact_singleton.union isCompact_singleton
  have hPK : P ≠ K := fun h ↦ by
    have hp₀K : p₀ ∈ K := h ▸ Set.mem_insert p₀ {p₁}
    rcases hp₀K with h1 | h2
    · have : x₀ i₀ = x₁ i₀ := congr_fun (congr_arg Prod.snd h1) i₀
      simp [x₀, x₁] at this
    · have : x₀ i₀ = x₂ i₀ := congr_fun (congr_arg Prod.snd h2) i₀
      simp [x₀, x₂] at this
  have hPnt : P.Nontrivial :=
    ⟨p₀, Set.mem_insert p₀ {p₁}, p₁, Set.mem_insert_of_mem p₀ (Set.mem_singleton p₁), hp_ne⟩
  have _ : Finite P := ((Set.finite_singleton p₁).insert p₀).to_subtype
  have _ : Finite K := ((Set.finite_singleton q₁).insert q₀).to_subtype
  let fTo : P → K := fun z ↦
    if z.1 = p₀ then ⟨q₀, Set.mem_insert q₀ {q₁}⟩
    else ⟨q₁, Set.mem_insert_of_mem q₀ (Set.mem_singleton q₁)⟩
  let fInv : K → P := fun w ↦
    if w.1 = q₀ then ⟨p₀, Set.mem_insert p₀ {p₁}⟩
    else ⟨p₁, Set.mem_insert_of_mem p₀ (Set.mem_singleton p₁)⟩
  let f : P ≃ₜ K :=
    { toFun := fTo
      invFun := fInv
      left_inv := fun z ↦ by
        rcases z.2 with h | h
        · apply Subtype.ext
          simp [fTo, fInv, h]
        · rw [Set.mem_singleton_iff] at h
          apply Subtype.ext
          simp [fTo, fInv, h, hp_ne.symm, hq_ne.symm]
      right_inv := fun w ↦ by
        rcases w.2 with h | h
        · apply Subtype.ext
          simp [fTo, fInv, h]
        · rw [Set.mem_singleton_iff] at h
          apply Subtype.ext
          simp [fTo, fInv, h, hq_ne.symm, hp_ne.symm]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  have hfg : ∀ z : P, g z.1.1 = (f z).1.1 := by
    intro z
    rcases z.2 with h | h
    · simp [f, fTo, h, p₀, q₀]
    · rw [Set.mem_singleton_iff] at h
      simp [f, fTo, h, hp_ne.symm, p₁, q₁]
  exact ⟨P, K, hP, hK, f, hPK, hPnt, hfg⟩

/-- **Joint non-vacuity witness for Theorem 1.1 (`arXiv:2205.07105`)** on a non-degenerate
uncountable product: `Y = (ℕ → Bool)` (the Cantor space), `I = (Cardinal.aleph 1).ord.ToType`
(cardinality $\aleph_1$), distinct two-point compact subsets `P ≠ K`, and a non-trivial
fiber-preserving homeomorphism `f : P ≃ₜ K` extending to `F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ))`. -/
theorem witness_theorem_1_1_uncountable :
    let Y := ℕ → Bool
    let I := (Cardinal.aleph 1).ord.ToType
    ∃ (P K : Set (Y × (I → ℕ))) (_ : IsCompact P) (_ : IsCompact K) (f : P ≃ₜ K),
      P ≠ K ∧ (∀ z : P, (f z).1.1 = z.1.1) ∧
      ∃ F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ)),
        (∀ p : Y × (I → ℕ), (F p).1 = p.1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  intro Y I
  have haleph1 : Cardinal.aleph0 < Cardinal.aleph 1 :=
    Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have hIcard : Cardinal.mk I = Cardinal.aleph 1 :=
    Cardinal.mk_ord_toType (Cardinal.aleph 1)
  have _ : Uncountable I := Cardinal.aleph0_lt_mk_iff.mp (hIcard ▸ haleph1)
  obtain ⟨P, K, hP, hK, f, hPK, _, hfg⟩ :=
    exists_two_point_compact_homeomorph_prod (I := I) (Homeomorph.refl Y)
  have hf : ∀ z : P, (f z).1.1 = z.1.1 := fun z ↦ (hfg z).symm
  obtain ⟨F, hFfst, hFext⟩ := exists_homeomorph_prod_extending_isCompact hP hK f hf
  exact ⟨P, K, hP, hK, f, hPK, hf, F, hFfst, hFext⟩

/-- **Joint non-vacuity witness for Corollary 1.2 (`arXiv:2205.07105`)**: on
`I = (Cardinal.aleph 1).ord.ToType`, distinct singleton compact subsets `{x₀} ≠ {x₁}` and their
canonical homeomorphism extend to a non-trivial autohomeomorphism of `I → ℕ`. -/
theorem witness_corollary_1_2_uncountable :
    let I := (Cardinal.aleph 1).ord.ToType
    ∃ (P K : Set (I → ℕ)) (_ : IsCompact P) (_ : IsCompact K) (f : P ≃ₜ K),
      P ≠ K ∧ ∃ F : (I → ℕ) ≃ₜ (I → ℕ),
        (∀ z : P, F z.1 = (f z).1) ∧ F ≠ Homeomorph.refl (I → ℕ) := by
  intro I
  have haleph1 : Cardinal.aleph0 < Cardinal.aleph 1 :=
    Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have hIcard : Cardinal.mk I = Cardinal.aleph 1 :=
    Cardinal.mk_ord_toType (Cardinal.aleph 1)
  have _ : Uncountable I := Cardinal.aleph0_lt_mk_iff.mp (hIcard ▸ haleph1)
  let i₀ : I := Classical.arbitrary I
  let x₀ : I → ℕ := fun _ ↦ 0
  let x₁ : I → ℕ := fun _ ↦ 1
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    have : x₀ i₀ = x₁ i₀ := congr_fun h i₀
    simp [x₀, x₁] at this
  let P : Set (I → ℕ) := {x₀}
  let K : Set (I → ℕ) := {x₁}
  have hPK : P ≠ K := fun h ↦ hx_ne (Set.singleton_eq_singleton_iff.mp h)
  let f : P ≃ₜ K :=
    { toFun := fun _ ↦ ⟨x₁, Set.mem_singleton x₁⟩
      invFun := fun _ ↦ ⟨x₀, Set.mem_singleton x₀⟩
      left_inv := fun ⟨_, hz⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hz).symm
      right_inv := fun ⟨_, hw⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hw).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  obtain ⟨F, hFext⟩ := exists_homeomorph_piNat_extending_isCompact
    isCompact_singleton isCompact_singleton f
  refine ⟨P, K, isCompact_singleton, isCompact_singleton, f, hPK, F, hFext, fun hFrefl ↦ ?_⟩
  have h1 : F x₀ = x₁ := hFext ⟨x₀, Set.mem_singleton x₀⟩
  rw [hFrefl, Homeomorph.refl_apply] at h1
  exact hx_ne h1

/-- **Joint non-vacuity witness for Lemma 2.1 (`arXiv:2205.07105`)**: on the Cantor space
`X = (ℕ → Bool)` with the non-identity coordinate-flip autohomeomorphism `g : X ≃ₜ X`, distinct
two-point compact subsets `P ≠ K` in `X × (ℕ → ℕ)` and a homeomorphism `f : P ≃ₜ K` covering `g`
extend to a global autohomeomorphism `F : (X × (ℕ → ℕ)) ≃ₜ (X × (ℕ → ℕ))` covering `g`. -/
theorem witness_lemma_2_1 :
    let X := ℕ → Bool
    ∃ (P K : Set (X × (ℕ → ℕ))) (_ : IsCompact P) (_ : IsCompact K)
      (f : P ≃ₜ K) (g : X ≃ₜ X),
      g ≠ Homeomorph.refl X ∧ P ≠ K ∧ P.Nontrivial ∧ (∀ z : P, g z.1.1 = (f z).1.1) ∧
      ∃ F : (X × (ℕ → ℕ)) ≃ₜ (X × (ℕ → ℕ)),
        (∀ p : X × (ℕ → ℕ), g p.1 = (F p).1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  intro X
  let flip0 : X → X := fun x n ↦ if n = 0 then !x 0 else x n
  have hflip0_inv : Function.Involutive flip0 := fun x ↦ by
    funext n
    by_cases hn : n = 0
    · subst hn
      simp [flip0]
    · simp [flip0, hn]
  have hflip0_cont : Continuous flip0 := by
    refine continuous_pi fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp only [flip0, ↓reduceIte]
      exact (continuous_of_discreteTopology (f := not)).comp (continuous_apply 0)
    · simpa [flip0, hn] using continuous_apply n
  let g : X ≃ₜ X :=
    { toFun := flip0
      invFun := flip0
      left_inv := hflip0_inv
      right_inv := hflip0_inv
      continuous_toFun := hflip0_cont
      continuous_invFun := hflip0_cont }
  have hg_ne : g ≠ Homeomorph.refl X := fun h ↦ by
    have h0 : g (fun _ ↦ false) 0 = (Homeomorph.refl X) (fun _ ↦ false) 0 := by
      rw [h]
    change flip0 (fun _ ↦ false) 0 = false at h0
    simp [flip0] at h0
  obtain ⟨P, K, hP, hK, f, hPK, hPnt, hfg⟩ :=
    exists_two_point_compact_homeomorph_prod (I := ℕ) g
  have hX : TopologicalSpace.HasZeroDimCompactification X :=
    TopologicalSpace.hasZeroDimCompactification_iff_t35Space_and_zeroDimensionalSpace.mpr
      ⟨inferInstance, inferInstance⟩
  obtain ⟨F, hFg, hFext⟩ := exists_homeomorph_prod_piNat_extending_isCompact hX hP hK f g hfg
  exact ⟨P, K, hP, hK, f, g, hg_ne, hPK, hPnt, hfg, F, hFg, hFext⟩

/-- **Joint non-vacuity witness for Lemma 2.2 (`arXiv:2205.07105`)**: on `Y = (ℕ → Bool)` and
uncountable `A = (Cardinal.aleph 1).ord.ToType`, distinct two-point compact subsets `P ≠ K`, a
`Y`-preserving homeomorphism `f : P ≃ₜ K`, and a coordinate `a : A` yield a countable proper
nonempty $f$-admissible subset `B : Set A` containing `a`. -/
theorem witness_lemma_2_2_admissible :
    let Y := ℕ → Bool
    let A := (Cardinal.aleph 1).ord.ToType
    ∃ (P K : Set (Y × (A → ℕ))) (_ : IsCompact P) (_ : IsCompact K) (f : P ≃ₜ K) (a : A),
      P ≠ K ∧ P.Nontrivial ∧ (∀ z : P, (f z).1.1 = z.1.1) ∧
      ∃ B : Set A, a ∈ B ∧ B.Countable ∧ B ≠ Set.univ ∧ IsAdmissible f B := by
  intro Y A
  have haleph1 : Cardinal.aleph0 < Cardinal.aleph 1 :=
    Cardinal.aleph_zero ▸ Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have hAcard : Cardinal.mk A = Cardinal.aleph 1 :=
    Cardinal.mk_ord_toType (Cardinal.aleph 1)
  have _ : Uncountable A := Cardinal.aleph0_lt_mk_iff.mp (hAcard ▸ haleph1)
  obtain ⟨P, K, hP, hK, f, hPK, hPnt, hfg⟩ :=
    exists_two_point_compact_homeomorph_prod (I := A) (Homeomorph.refl Y)
  have hf : ∀ z : P, (f z).1.1 = z.1.1 := fun z ↦ (hfg z).symm
  let a : A := Classical.arbitrary A
  obtain ⟨B, haB, hBcnt, hBadm⟩ := exists_countable_isAdmissible_mem hP hK f hf a
  have hBne : B ≠ Set.univ := fun hBuniv ↦ by
    have hcnt : Countable A := Set.countable_univ_iff.mp (hBuniv ▸ hBcnt)
    exact not_countable_iff.mpr ‹Uncountable A› hcnt
  exact ⟨P, K, hP, hK, f, a, hPK, hPnt, hf, B, haB, hBcnt, hBne, hBadm⟩

end NonVacuityWitnesses

end Papers.arxiv_2205_07105
