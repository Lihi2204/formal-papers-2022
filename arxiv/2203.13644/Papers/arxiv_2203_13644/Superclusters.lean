module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

import Mathlib.Data.Fintype.Quotient

/-!
# Bipartite Supercluster Decomposition

This module formalizes the Section 3, Step 3 bipartite supercluster decomposition of
Hickman–Wright (`arXiv:2203.13644`):

Given `n`-tuples `x, y` in an ultrametric normed field, the `δ`-proximity relation
`‖x i - y j‖ ≤ δ` induces an equivalence relation `superclusterRel` on `Fin n ⊕ Fin n` whose
equivalence classes `(U_m, V_m)` form complete bipartite superclusters with invariant inter-cluster
distances `D_{m, m'} > δ` and a matching permutation whenever `|U_m| = |V_m|` for all `m`.

## Main declarations

- `Papers.«arxiv-2203.13644».evalSum`, `Papers.«arxiv-2203.13644».superclusterRel`,
  `Papers.«arxiv-2203.13644».Supercluster`, `Papers.«arxiv-2203.13644».superclusterU`,
  `Papers.«arxiv-2203.13644».superclusterV`: bipartite superclusters of `(x, y)` at scale `δ`.
- `Papers.«arxiv-2203.13644».exists_perm_of_supercluster_card_eq`: permutation extraction when
  every supercluster has equal left and right cardinalities.

## Source correspondence

- Section 3, Step 3 (`\eqref{eq: main prop 3 1}`, `\eqref{eq: main prop 3 2}`): `evalSum`,
  `superclusterRel`, `Supercluster`, `superclusterU`, `superclusterV`,
  `exists_perm_of_supercluster_card_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13644

noncomputable section

/-! ### Bipartite supercluster decomposition (Section 3, Step 3) -/

section Superclusters

variable {F : Type*} [NormedField F] [IsUltrametricDist F] {n : ℕ}

/-- Point evaluation on the disjoint union `Fin n ⊕ Fin n` sending `Sum.inl i ↦ x i` and
`Sum.inr j ↦ y j`. -/
def evalSum (x y : Fin n → F) : Fin n ⊕ Fin n → F
  | Sum.inl i => x i
  | Sum.inr j => y j

omit [NormedField F] [IsUltrametricDist F] in
@[simp, grind =]
theorem evalSum_inl (x y : Fin n → F) (i : Fin n) : evalSum x y (Sum.inl i) = x i := rfl

omit [NormedField F] [IsUltrametricDist F] in
@[simp, grind =]
theorem evalSum_inr (x y : Fin n → F) (j : Fin n) : evalSum x y (Sum.inr j) = y j := rfl

/-- Ultrametric `δ`-proximity relation on `Fin n ⊕ Fin n` associated to `x, y : Fin n → F`. -/
def superclusterRel (x y : Fin n → F) (δ : ℝ) (u v : Fin n ⊕ Fin n) : Prop :=
  ‖evalSum x y u - evalSum x y v‖ ≤ δ

omit [IsUltrametricDist F] in
/-- Unfolding identity for `superclusterRel`. -/
theorem superclusterRel_def (x y : Fin n → F) (δ : ℝ) (u v : Fin n ⊕ Fin n) :
    superclusterRel x y δ u v = (‖evalSum x y u - evalSum x y v‖ ≤ δ) := rfl

/-- For `0 ≤ δ`, `superclusterRel x y δ` is an equivalence relation on `Fin n ⊕ Fin n`. -/
theorem superclusterRel_equivalence (x y : Fin n → F) {δ : ℝ} (hδ : 0 ≤ δ) :
    Equivalence (superclusterRel x y δ) where
  refl u := by simp [superclusterRel, hδ]
  symm h := by simpa [superclusterRel, norm_sub_rev] using h
  trans {u v w} huv hvw := by
    have htri : ‖evalSum x y u - evalSum x y w‖ ≤
        max ‖evalSum x y u - evalSum x y v‖ ‖evalSum x y v - evalSum x y w‖ := by
      simpa [sub_add_sub_cancel] using
        IsUltrametricDist.norm_add_le_max (evalSum x y u - evalSum x y v)
          (evalSum x y v - evalSum x y w)
    exact htri.trans (max_le huv hvw)

/-- The setoid on `Fin n ⊕ Fin n` induced by `superclusterRel x y δ`. -/
def superclusterSetoid (x y : Fin n → F) {δ : ℝ} (hδ : 0 ≤ δ) : Setoid (Fin n ⊕ Fin n) :=
  ⟨superclusterRel x y δ, superclusterRel_equivalence x y hδ⟩

/-- The finite index type of bipartite superclusters of `(x, y)` at scale `δ`. -/
abbrev Supercluster (x y : Fin n → F) {δ : ℝ} (hδ : 0 ≤ δ) :=
  Quotient (superclusterSetoid x y hδ)

/-- Left supercluster `U_m ⊆ Fin n` of indices `i` belonging to supercluster `m`. -/
def superclusterU (x y : Fin n → F) {δ : ℝ} (hδ : 0 ≤ δ) (m : Supercluster x y hδ) :
    Finset (Fin n) :=
  @Finset.filter _ (fun i : Fin n ↦ Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i) = m)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Right supercluster `V_m ⊆ Fin n` of indices `j` belonging to supercluster `m`. -/
def superclusterV (x y : Fin n → F) {δ : ℝ} (hδ : 0 ≤ δ) (m : Supercluster x y hδ) :
    Finset (Fin n) :=
  @Finset.filter _ (fun j : Fin n ↦ Quotient.mk (superclusterSetoid x y hδ) (Sum.inr j) = m)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp, grind =]
theorem mem_superclusterU {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ} {m : Supercluster x y hδ}
    {i : Fin n} :
    i ∈ superclusterU x y hδ m ↔ Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i) = m := by
  simp [superclusterU]

@[simp, grind =]
theorem mem_superclusterV {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ} {m : Supercluster x y hδ}
    {j : Fin n} :
    j ∈ superclusterV x y hδ m ↔ Quotient.mk (superclusterSetoid x y hδ) (Sum.inr j) = m := by
  simp [superclusterV]

/-- Complete-bipartite proximity: any `i ∈ U_m` and `j ∈ V_m` satisfy `‖x i - y j‖ ≤ δ`. -/
theorem norm_sub_le_of_mem_supercluster {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ}
    {m : Supercluster x y hδ} {i j : Fin n}
    (hi : i ∈ superclusterU x y hδ m) (hj : j ∈ superclusterV x y hδ m) :
    ‖x i - y j‖ ≤ δ := by
  have hmk : Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i) =
      Quotient.mk (superclusterSetoid x y hδ) (Sum.inr j) :=
    (mem_superclusterU.mp hi).trans (mem_superclusterV.mp hj).symm
  exact Quotient.exact hmk

/-- Inter-supercluster separation: if `m ≠ m'`, then any `u` in supercluster `m` and `w` in
supercluster `m'` satisfy `δ < ‖evalSum x y u - evalSum x y w‖`. -/
theorem lt_norm_sub_of_ne_supercluster {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ}
    {u w : Fin n ⊕ Fin n}
    (hne : Quotient.mk (superclusterSetoid x y hδ) u ≠
      Quotient.mk (superclusterSetoid x y hδ) w) :
    δ < ‖evalSum x y u - evalSum x y w‖ := by
  by_contra hle
  push Not at hle
  exact hne (Quotient.sound hle)

/-- Ultrametric inter-cluster distance invariance: for distinct superclusters `m ≠ m'`, all pairs
`(u, w)` with `u` in `m` and `w` in `m'` have the exact same distance. -/
theorem norm_sub_eq_of_same_superclusters {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ}
    {u₁ u₂ w₁ w₂ : Fin n ⊕ Fin n}
    (hu : Quotient.mk (superclusterSetoid x y hδ) u₁ =
      Quotient.mk (superclusterSetoid x y hδ) u₂)
    (hw : Quotient.mk (superclusterSetoid x y hδ) w₁ =
      Quotient.mk (superclusterSetoid x y hδ) w₂)
    (hne : Quotient.mk (superclusterSetoid x y hδ) u₁ ≠
      Quotient.mk (superclusterSetoid x y hδ) w₁) :
    ‖evalSum x y u₁ - evalSum x y w₁‖ = ‖evalSum x y u₂ - evalSum x y w₂‖ := by
  suffices hle : ∀ (a₁ a₂ b₁ b₂ : Fin n ⊕ Fin n),
      Quotient.mk (superclusterSetoid x y hδ) a₁ = Quotient.mk (superclusterSetoid x y hδ) a₂ →
      Quotient.mk (superclusterSetoid x y hδ) b₁ = Quotient.mk (superclusterSetoid x y hδ) b₂ →
      Quotient.mk (superclusterSetoid x y hδ) a₁ ≠ Quotient.mk (superclusterSetoid x y hδ) b₁ →
      ‖evalSum x y a₁ - evalSum x y b₁‖ ≤ ‖evalSum x y a₂ - evalSum x y b₂‖ from
    le_antisymm (hle u₁ u₂ w₁ w₂ hu hw hne)
      (hle u₂ u₁ w₂ w₁ hu.symm hw.symm (by rwa [← hu, ← hw]))
  intro a₁ a₂ b₁ b₂ ha hb hab
  have ha_le : ‖evalSum x y a₁ - evalSum x y a₂‖ ≤ δ := Quotient.exact ha
  have hb_le : ‖evalSum x y b₂ - evalSum x y b₁‖ ≤ δ := Quotient.exact hb.symm
  have hgt : δ < ‖evalSum x y a₂ - evalSum x y b₂‖ :=
    lt_norm_sub_of_ne_supercluster (by rwa [← ha, ← hb])
  have htri1 : ‖evalSum x y a₁ - evalSum x y b₂‖ ≤
      max ‖evalSum x y a₁ - evalSum x y a₂‖ ‖evalSum x y a₂ - evalSum x y b₂‖ := by
    simpa [sub_add_sub_cancel] using
      IsUltrametricDist.norm_add_le_max (evalSum x y a₁ - evalSum x y a₂)
        (evalSum x y a₂ - evalSum x y b₂)
  have hle1 : ‖evalSum x y a₁ - evalSum x y b₂‖ ≤ ‖evalSum x y a₂ - evalSum x y b₂‖ :=
    htri1.trans (max_le (ha_le.trans hgt.le) le_rfl)
  have htri2 : ‖evalSum x y a₁ - evalSum x y b₁‖ ≤
      max ‖evalSum x y a₁ - evalSum x y b₂‖ ‖evalSum x y b₂ - evalSum x y b₁‖ := by
    simpa [sub_add_sub_cancel] using
      IsUltrametricDist.norm_add_le_max (evalSum x y a₁ - evalSum x y b₂)
        (evalSum x y b₂ - evalSum x y b₁)
  exact htri2.trans (max_le hle1 (hb_le.trans hgt.le))

/-- Under mutual `δ`-covering, every supercluster `m` has `U_m` nonempty iff `V_m` is nonempty. -/
theorem superclusterU_nonempty_iff_superclusterV_nonempty {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ}
    (hxy : ∀ i : Fin n, ∃ j : Fin n, ‖x i - y j‖ ≤ δ)
    (hyx : ∀ j : Fin n, ∃ i : Fin n, ‖x i - y j‖ ≤ δ)
    (m : Supercluster x y hδ) :
    (superclusterU x y hδ m).Nonempty ↔ (superclusterV x y hδ m).Nonempty := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · obtain ⟨j, hj_le⟩ := hxy i
    refine ⟨j, mem_superclusterV.mpr ?_⟩
    have hrel : superclusterRel x y δ (Sum.inr j) (Sum.inl i) := by
      simpa [superclusterRel, norm_sub_rev] using hj_le
    exact (Quotient.sound hrel).trans (mem_superclusterU.mp hi)
  · obtain ⟨i, hi_le⟩ := hyx j
    refine ⟨i, mem_superclusterU.mpr ?_⟩
    exact (Quotient.sound hi_le).trans (mem_superclusterV.mp hj)

/-- If every supercluster `m` has `|U_m| = |V_m|`, then there exists a permutation
`σ : Equiv.Perm (Fin n)` matching each `x i` to `y (σ i)` within distance `δ`. -/
theorem exists_perm_of_supercluster_card_eq {x y : Fin n → F} {δ : ℝ} {hδ : 0 ≤ δ}
    (hcard : ∀ m : Supercluster x y hδ,
      (superclusterU x y hδ m).card = (superclusterV x y hδ m).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, ‖x i - y (σ i)‖ ≤ δ := by
  classical
  let _ : Fintype (Supercluster x y hδ) := Quotient.fintype (superclusterSetoid x y hδ)
  have hbij : ∀ m : Supercluster x y hδ,
      ∃ e : superclusterU x y hδ m ≃ superclusterV x y hδ m, True := fun m ↦
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard m), trivial⟩
  choose e _ using hbij
  let f : Fin n → Fin n := fun i ↦
    (e (Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i))
      ⟨i, mem_superclusterU.mpr rfl⟩).1
  have hf_class : ∀ i : Fin n,
      Quotient.mk (superclusterSetoid x y hδ) (Sum.inr (f i)) =
        Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i) := fun i ↦
    mem_superclusterV.mp (e (Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i))
      ⟨i, mem_superclusterU.mpr rfl⟩).2
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    have hm : Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i₁) =
        Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i₂) := by
      rw [← hf_class i₁, ← hf_class i₂, hfeq]
    have h_e_eq : ∀ (m₁ m₂ : Supercluster x y hδ) (heq : m₁ = m₂)
        (u₁ : superclusterU x y hδ m₁) (u₂ : superclusterU x y hδ m₂),
        (u₁ : Fin n) = (u₂ : Fin n) →
        ((e m₁ u₁ : superclusterV x y hδ m₁) : Fin n) =
          ((e m₂ u₂ : superclusterV x y hδ m₂) : Fin n) := by
      rintro m₁ _ rfl ⟨u, hu₁⟩ ⟨_, hu₂⟩ rfl
      rfl
    have hsub : (⟨i₁, mem_superclusterU.mpr rfl⟩ :
        superclusterU x y hδ (Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i₁))) =
        ⟨i₂, mem_superclusterU.mpr hm.symm⟩ := by
      apply (e (Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i₁))).injective
      apply Subtype.ext
      have h2 := h_e_eq _ _ hm
        (⟨i₂, mem_superclusterU.mpr hm.symm⟩ :
          superclusterU x y hδ (Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i₁)))
        (⟨i₂, mem_superclusterU.mpr rfl⟩ :
          superclusterU x y hδ (Quotient.mk (superclusterSetoid x y hδ) (Sum.inl i₂)))
        rfl
      exact hfeq.trans h2.symm
    exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
    fun i ↦ ?_⟩
  exact norm_sub_le_of_mem_supercluster (mem_superclusterU.mpr rfl)
    (mem_superclusterV.mpr (hf_class i))

end Superclusters

end

end Papers.arxiv_2203_13644
