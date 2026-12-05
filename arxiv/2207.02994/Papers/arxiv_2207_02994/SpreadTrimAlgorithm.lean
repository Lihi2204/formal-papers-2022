module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Gao, Siman Yang, "Some results on
   locally repairable codes with minimum distance $7$ and locality $2$", arXiv:2207.02994 (v1),
   https://arxiv.org/abs/2207.02994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2207_02994.DimensionAndLengthBounds
public import Papers.arxiv_2207_02994.SpreadConstruction

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Spread-Trimming Algorithm and Construction of Almost Optimal $(3L, 2L - 4, 7, 2)_q$ LRCs

Formalization of Algorithm 1, Proposition 1, and Theorem 2 from Section 3.3 of Yuan Gao and
Siman Yang,
*Some results on locally repairable codes with minimum distance $7$ and locality $2$*
(`arXiv:2207.02994v1`), proved under standard Lean axioms.

## Main declarations

* `oneDimSubspaces`, `card_oneDimSubspaces`, `card_oneDimSubspaces_of_finrank_two`,
  `exists_basis_sub_of_three_oneDimSubspaces`: $1$-dimensional subspaces, cardinality, and
  extraction of $\boldsymbol{u}_0 = \boldsymbol{u}_1 - \boldsymbol{u}_2$ from three lines.
* `SpreadTrimState`, `IsSpreadTrimInit`, `SpreadTrimStep`, `SpreadTrimReachable`,
  `IsTerminatingExecution`, `exists_spreadTrimExecution`: Algorithm 1 and existence.
* `spreadTrimExecution_satisfies_C1_C2_C3`, `spreadTrimExecution_lrc_params`: Proposition 1.
* `spread_trim_eq6`, `spread_trim_eq7`, `spreadTrimExecution_length_lower_bound`,
  `spreadTrimExecution_code_properties`, `exists_almost_optimal_lrc_d7_r2_of_spread`: Theorem 2.

## Source correspondence (`arXiv:2207.02994v1`)

* `\label{alg1}` (L811--888): `SpreadTrimState` .. `exists_spreadTrimExecution`.
* `\label{prop1}` (L890--923): `spreadTrimExecution_satisfies_C1_C2_C3`,
  `spreadTrimExecution_lrc_params`.
* `\label{eq6}` (L953--955): `spread_trim_eq6`; `\label{eq7}` (L968--972): `spread_trim_eq7`.
* `\label{thm2}` (L925--1011): `spreadTrimExecution_length_lower_bound`,
  `spreadTrimExecution_code_properties`, `exists_almost_optimal_lrc_d7_r2_of_spread`.

## Formalization Notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization
open TauCeti InformationTheory

namespace Papers.arxiv_2207_02994

/-! ### 1. One-Dimensional Subspaces and Three-Line Basis Selection -/

section OneDimSubspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma eq_span_of_mem_finrank_one {L : Submodule F V} (hL : Module.finrank F L = 1)
    {v : V} (hv : v ∈ L) (hv0 : v ≠ 0) : Submodule.span F ({v} : Set V) = L := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)) ?_
  rw [finrank_span_singleton hv0, hL]

private lemma inf_eq_bot_of_ne_finrank_one {L₁ L₂ : Submodule F V}
    (h1 : Module.finrank F L₁ = 1) (h2 : Module.finrank F L₂ = 1) (h12 : L₁ ≠ L₂) :
    L₁ ⊓ L₂ = ⊥ := by
  rw [eq_bot_iff]; intro x hx; by_contra hx0; rw [Submodule.mem_bot] at hx0
  exact h12 ((eq_span_of_mem_finrank_one h1 hx.1 hx0).symm.trans
    (eq_span_of_mem_finrank_one h2 hx.2 hx0))

/-- Given three distinct `1`-dimensional subspaces `L₀, L₁, L₂` of a `2`-dimensional subspace `P`,
there exist spanning vectors `u₀, u₁, u₂` for `L₀, L₁, L₂` satisfying `u₀ = u₁ - u₂` and
`span {u₁, u₂} = P`. -/
theorem exists_basis_sub_of_three_oneDimSubspaces {P L₀ L₁ L₂ : Submodule F V}
    (hP : Module.finrank F P = 2) (h0P : L₀ ≤ P) (h1P : L₁ ≤ P) (h2P : L₂ ≤ P)
    (h0 : Module.finrank F L₀ = 1) (h1 : Module.finrank F L₁ = 1)
    (h2 : Module.finrank F L₂ = 1) (h01 : L₀ ≠ L₁) (h02 : L₀ ≠ L₂) (h12 : L₁ ≠ L₂) :
    ∃ u₀ u₁ u₂ : V, u₀ = u₁ - u₂ ∧
      Submodule.span F ({u₀} : Set V) = L₀ ∧ Submodule.span F ({u₁} : Set V) = L₁ ∧
      Submodule.span F ({u₂} : Set V) = L₂ ∧ Submodule.span F ({u₁, u₂} : Set V) = P := by
  have : Module.Finite F P := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite F L₀ := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite F L₁ := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite F L₂ := Module.finite_of_finrank_pos (by omega)
  have hne0 : L₀ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at h0; omega
  have hne1 : L₁ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at h1; omega
  have hne2 : L₂ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at h2; omega
  obtain ⟨v₀, hv₀L, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
  obtain ⟨v₁, hv₁L, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne1
  obtain ⟨v₂, hv₂L, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne2
  have hsp0 := eq_span_of_mem_finrank_one h0 hv₀L hv₀0
  have hsp1 := eq_span_of_mem_finrank_one h1 hv₁L hv₁0
  have hsp2 := eq_span_of_mem_finrank_one h2 hv₂L hv₂0
  have hsup_eq : L₁ ⊔ L₂ = P := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le h1P h2P) ?_
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [inf_eq_bot_of_ne_finrank_one h1 h2 h12, finrank_bot, add_zero, h1, h2] at hdim; omega
  rcases Submodule.mem_sup.mp (hsup_eq ▸ h0P hv₀L) with ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩
  rcases Submodule.mem_span_singleton.mp (hsp1.symm ▸ hw₁) with ⟨c₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp (hsp2.symm ▸ hw₂) with ⟨c₂, rfl⟩
  have hc₁ : c₁ ≠ 0 := fun hzero ↦ h02 (hsp0.symm.trans (eq_span_of_mem_finrank_one h2
    (by rw [hzero, zero_smul, zero_add] at hw_eq; exact hw_eq ▸ Submodule.smul_mem _ _ hv₂L) hv₀0))
  have hc₂ : c₂ ≠ 0 := fun hzero ↦ h01 (hsp0.symm.trans (eq_span_of_mem_finrank_one h1
    (by rw [hzero, zero_smul, add_zero] at hw_eq; exact hw_eq ▸ Submodule.smul_mem _ _ hv₁L) hv₀0))
  refine ⟨v₀, c₁ • v₁, -(c₂ • v₂), by rw [sub_neg_eq_add, hw_eq], hsp0,
    by rw [Submodule.span_singleton_smul_eq hc₁.isUnit, hsp1],
    by rw [← neg_smul, Submodule.span_singleton_smul_eq (neg_ne_zero.mpr hc₂).isUnit, hsp2], ?_⟩
  rw [Set.insert_eq, Submodule.span_union, Submodule.span_singleton_smul_eq hc₁.isUnit,
    ← neg_smul, Submodule.span_singleton_smul_eq (neg_ne_zero.mpr hc₂).isUnit, hsp1, hsp2, hsup_eq]

variable [Fintype F] [FiniteDimensional F V]

/-- The finite set of all `1`-dimensional `F`-subspaces contained in a subspace `W`. -/
noncomputable def oneDimSubspaces (W : Submodule F V) : Finset (Submodule F V) := by
  classical
  have : Finite W := Module.finite_of_finite F
  let : Fintype (ℙ F W) := Fintype.ofFinite (ℙ F W)
  exact Finset.univ.image (fun p : ℙ F W ↦ p.submodule.map W.subtype)

/-- Membership characterization for `oneDimSubspaces`. -/
@[simp, grind =]
theorem mem_oneDimSubspaces_iff {W L : Submodule F V} :
    L ∈ oneDimSubspaces W ↔ L ≤ W ∧ Module.finrank F L = 1 := by
  classical
  have : Finite W := Module.finite_of_finite F
  let : Fintype (ℙ F W) := Fintype.ofFinite (ℙ F W)
  unfold oneDimSubspaces; rw [Finset.mem_image]
  refine ⟨fun ⟨p, _, hp⟩ ↦ hp ▸ ⟨Submodule.map_subtype_le W p.submodule, by
    rw [Submodule.finrank_map_subtype_eq, p.finrank_submodule]⟩, fun ⟨hLW, hL1⟩ ↦ ?_⟩
  let L' : Submodule F W := L.comap W.subtype
  have hmap : L'.map W.subtype = L :=
    Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hLW)
  have hL'1 : Module.finrank F L' = 1 := by
    rw [← hL1, ← hmap, Submodule.finrank_map_subtype_eq]
  exact ⟨Projectivization.mk'' L' hL'1, Finset.mem_univ _,
    by rw [Projectivization.submodule_mk'', hmap]⟩

/-- Monotonicity of `oneDimSubspaces` under subspace inclusion. -/
theorem oneDimSubspaces_mono {W₁ W₂ : Submodule F V} (h : W₁ ≤ W₂) :
    oneDimSubspaces W₁ ⊆ oneDimSubspaces W₂ := fun _ hL ↦ by
  rw [mem_oneDimSubspaces_iff] at hL ⊢; exact ⟨hL.1.trans h, hL.2⟩

/-- For a nonzero vector `v`, `span F {v}` belongs to `oneDimSubspaces W` iff `v ∈ W`. -/
theorem span_singleton_mem_oneDimSubspaces_iff {W : Submodule F V} {v : V} (hv : v ≠ 0) :
    Submodule.span F ({v} : Set V) ∈ oneDimSubspaces W ↔ v ∈ W := by
  rw [mem_oneDimSubspaces_iff, Submodule.span_le, Set.singleton_subset_iff,
    finrank_span_singleton hv]
  exact and_iff_left rfl

private lemma card_oneDimSubspaces_eq_natCard_proj (W : Submodule F V) :
    (oneDimSubspaces W).card = Nat.card (ℙ F W) := by
  classical
  have : Finite W := Module.finite_of_finite F
  let : Fintype (ℙ F W) := Fintype.ofFinite (ℙ F W)
  have hinj : Function.Injective (fun p : ℙ F W ↦ p.submodule.map W.subtype) := fun _ _ h ↦
    Projectivization.submodule_injective
      (Submodule.map_injective_of_injective (Submodule.subtype_injective W) h)
  unfold oneDimSubspaces
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_eq_nat_card]

/-- Cardinality of `oneDimSubspaces W`: `(q ^ dim W - 1) / (q - 1)`. -/
theorem card_oneDimSubspaces (W : Submodule F V) :
    (oneDimSubspaces W).card =
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) := by
  have : Finite W := Module.finite_of_finite F; have : Fintype W := Fintype.ofFinite W
  have hW : Nat.card W = Fintype.card F ^ Module.finrank F W := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := W)]
  rw [card_oneDimSubspaces_eq_natCard_proj, Projectivization.card'' F W, hW,
    Nat.card_eq_fintype_card]

/-- A `2`-dimensional subspace over `F` contains exactly `Fintype.card F + 1` lines. -/
theorem card_oneDimSubspaces_of_finrank_two {W : Submodule F V} (hW : Module.finrank F W = 2) :
    (oneDimSubspaces W).card = Fintype.card F + 1 := by
  rw [card_oneDimSubspaces_eq_natCard_proj, Projectivization.card_of_finrank_two F W hW,
    Nat.card_eq_fintype_card]

/-- Disjoint subspaces have disjoint sets of `1`-dimensional subspaces. -/
theorem disjoint_oneDimSubspaces_of_disjoint {W₁ W₂ : Submodule F V} (h : Disjoint W₁ W₂) :
    Disjoint (oneDimSubspaces W₁) (oneDimSubspaces W₂) := by
  rw [Finset.disjoint_left]; intro L hL1 hL2; rw [mem_oneDimSubspaces_iff] at hL1 hL2
  have hle : L ≤ W₁ ⊓ W₂ := le_inf hL1.1 hL2.1
  rw [disjoint_iff.mp h, le_bot_iff] at hle
  have h0 : Module.finrank F L = 0 := by rw [hle, finrank_bot]
  omega

/-- Any `A ⊆ oneDimSubspaces P` of cardinality at least `3` inside a `2`-dimensional subspace `P`
yields three distinct lines `L₀, L₁, L₂ ∈ A` and vectors `u₀, u₁, u₂` with `u₀ = u₁ - u₂`. -/
theorem exists_basis_sub_of_finset_oneDimSubspaces {P : Submodule F V}
    {A : Finset (Submodule F V)} (hP : Module.finrank F P = 2)
    (hsub : A ⊆ oneDimSubspaces P) (hcard : 3 ≤ A.card) :
    ∃ L₀ L₁ L₂ : Submodule F V, ∃ u₀ u₁ u₂ : V,
      L₀ ∈ A ∧ L₁ ∈ A ∧ L₂ ∈ A ∧ L₀ ≠ L₁ ∧ L₀ ≠ L₂ ∧ L₁ ≠ L₂ ∧ u₀ = u₁ - u₂ ∧
      Submodule.span F ({u₀} : Set V) = L₀ ∧ Submodule.span F ({u₁} : Set V) = L₁ ∧
      Submodule.span F ({u₂} : Set V) = L₂ ∧ Submodule.span F ({u₁, u₂} : Set V) = P := by
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨L₁, hL₁'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hL₀]; omega : 0 < (A.erase L₀).card)
  rcases Finset.mem_erase.mp hL₁' with ⟨h10, hL₁⟩
  obtain ⟨L₂, hL₂''⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hL₁', Finset.card_erase_of_mem hL₀]; omega :
      0 < ((A.erase L₀).erase L₁).card)
  rcases Finset.mem_erase.mp hL₂'' with ⟨h21, hL₂'⟩
  rcases Finset.mem_erase.mp hL₂' with ⟨h20, hL₂⟩
  have hm0 := mem_oneDimSubspaces_iff.mp (hsub hL₀)
  have hm1 := mem_oneDimSubspaces_iff.mp (hsub hL₁)
  have hm2 := mem_oneDimSubspaces_iff.mp (hsub hL₂)
  obtain ⟨u₀, u₁, u₂, hu, hs0, hs1, hs2, hsp⟩ := exists_basis_sub_of_three_oneDimSubspaces
    hP hm0.1 hm1.1 hm2.1 hm0.2 hm1.2 hm2.2 h10.symm h20.symm h21.symm
  exact ⟨L₀, L₁, L₂, u₀, u₁, u₂, hL₀, hL₁, hL₂, h10.symm, h20.symm, h21.symm,
    hu, hs0, hs1, hs2, hsp⟩

end OneDimSubspaces

/-! ### 2. Algorithm 1 State Machine, Execution, and Invariants -/

section AlgorithmOne

/-- State of Algorithm 1 after `step` rounds of choosing and trimming. -/
structure SpreadTrimState (F : Type*) [Field F] [Fintype F] where
  /-- The initial `2`-spread `P` of `Fin 4 → F` of cardinality `q ^ 2 + 1`. -/
  planes : Finset (Submodule F (Fin 4 → F))
  /-- Number of rounds completed so far (`i` in Algorithm 1). -/
  step : ℕ
  /-- The distinct `2`-dimensional spread planes chosen in rounds `0, ..., step - 1`. -/
  chosen : Fin step → Submodule F (Fin 4 → F)
  /-- First spanning vector `u₁^(j)` selected in each completed round `j`. -/
  u₁ : Fin step → (Fin 4 → F)
  /-- Second spanning vector `u₂^(j)` selected in each completed round `j`. -/
  u₂ : Fin step → (Fin 4 → F)
  /-- Remaining family `M` of line sets of size at least `3` from unchosen spread planes. -/
  remaining : Finset (Finset (Submodule F (Fin 4 → F)))

variable {F : Type*} [Field F] [Fintype F]

private noncomputable def choicePairLines {n : ℕ} (u₁ u₂ : Fin n → (Fin 4 → F))
    (a b : Fin 3) (i j : Fin n) : Finset (Submodule F (Fin 4 → F)) :=
  oneDimSubspaces (Submodule.span F
    ({blockChoiceVec u₁ u₂ a i, blockChoiceVec u₁ u₂ b j} : Set (Fin 4 → F)))

/-- Initial line-set family `{oneDimSubspaces Q | Q ∈ planes}` formed in Step 1. -/
noncomputable def initLineFamily (planes : Finset (Submodule F (Fin 4 → F))) :
    Finset (Finset (Submodule F (Fin 4 → F))) := by
  classical
  exact planes.image oneDimSubspaces

@[simp, grind =] theorem mem_initLineFamily_iff {planes : Finset (Submodule F (Fin 4 → F))}
    {B : Finset (Submodule F (Fin 4 → F))} :
    B ∈ initLineFamily planes ↔ ∃ Q ∈ planes, oneDimSubspaces Q = B := by
  classical
  unfold initLineFamily; exact Finset.mem_image

/-- The `1`-dimensional subspaces removed during Step 3 of round `n + 1` (0-indexed `n`). -/
noncomputable def roundTrimSubspaces {n : ℕ} (u₁ u₂ : Fin (n + 1) → (Fin 4 → F)) :
    Finset (Submodule F (Fin 4 → F)) := by
  classical
  exact Finset.univ.biUnion fun j : Fin n ↦ Finset.univ.biUnion fun a : Fin 3 ↦
    Finset.univ.biUnion fun b : Fin 3 ↦ choicePairLines u₁ u₂ a b (Fin.last n) j.castSucc

/-- Cumulative union of `1`-dimensional subspaces trimmed across all pairs `j < i < n`. -/
noncomputable def totalTrimSubspaces {n : ℕ} (u₁ u₂ : Fin n → (Fin 4 → F)) :
    Finset (Submodule F (Fin 4 → F)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin n ↦
    (Finset.univ.filter fun j : Fin n ↦ j < i).biUnion fun j ↦
      Finset.univ.biUnion fun a : Fin 3 ↦ Finset.univ.biUnion fun b : Fin 3 ↦
        choicePairLines u₁ u₂ a b i j

@[simp, grind =] theorem mem_roundTrimSubspaces_iff {n : ℕ} {u₁ u₂ : Fin (n + 1) → (Fin 4 → F)}
    {L : Submodule F (Fin 4 → F)} :
    L ∈ roundTrimSubspaces u₁ u₂ ↔
      ∃ (j : Fin n) (a b : Fin 3), L ∈ oneDimSubspaces (Submodule.span F
        ({blockChoiceVec u₁ u₂ a (Fin.last n), blockChoiceVec u₁ u₂ b j.castSucc} :
          Set (Fin 4 → F))) := by
  classical
  unfold roundTrimSubspaces choicePairLines
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

@[simp, grind =] theorem mem_totalTrimSubspaces_iff {n : ℕ} {u₁ u₂ : Fin n → (Fin 4 → F)}
    {L : Submodule F (Fin 4 → F)} :
    L ∈ totalTrimSubspaces u₁ u₂ ↔
      ∃ (i j : Fin n), j < i ∧ ∃ (a b : Fin 3), L ∈ oneDimSubspaces (Submodule.span F
        ({blockChoiceVec u₁ u₂ a i, blockChoiceVec u₁ u₂ b j} : Set (Fin 4 → F))) := by
  classical
  unfold totalTrimSubspaces choicePairLines
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]

omit [Fintype F] in
private lemma blockChoiceVec_snoc_castSucc {n : ℕ} (u₁ u₂ : Fin n → (Fin 4 → F))
    (v₁ v₂ : Fin 4 → F) (a : Fin 3) (j : Fin n) :
    blockChoiceVec (Fin.snoc u₁ v₁) (Fin.snoc u₂ v₂) a j.castSucc = blockChoiceVec u₁ u₂ a j := by
  fin_cases a <;> simp [blockChoiceVec_def]

omit [Fintype F] in
private lemma blockChoiceVec_snoc_last {n : ℕ} (u₁ u₂ : Fin n → (Fin 4 → F))
    (v₁ v₂ : Fin 4 → F) (a : Fin 3) :
    blockChoiceVec (Fin.snoc u₁ v₁) (Fin.snoc u₂ v₂) a (Fin.last n) =
      match a with | 0 => v₁ - v₂ | 1 => v₁ | 2 => v₂ := by
  fin_cases a <;> simp [blockChoiceVec_def]

private lemma totalTrimSubspaces_snoc {n : ℕ} (u₁ u₂ : Fin n → (Fin 4 → F))
    (v₁ v₂ : Fin 4 → F) :
    totalTrimSubspaces (Fin.snoc u₁ v₁) (Fin.snoc u₂ v₂) =
      totalTrimSubspaces u₁ u₂ ∪ roundTrimSubspaces (Fin.snoc u₁ v₁) (Fin.snoc u₂ v₂) := by
  ext L; simp only [mem_totalTrimSubspaces_iff, Finset.mem_union, mem_roundTrimSubspaces_iff]
  constructor
  · rintro ⟨i, j, hij, a, b, hL⟩
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j' => exact Or.inr ⟨j', a, b, hL⟩
    | cast i' => cases j using Fin.lastCases with
      | last => have hlt : n < i'.1 := hij; have := i'.isLt; omega
      | cast j' =>
        rw [blockChoiceVec_snoc_castSucc, blockChoiceVec_snoc_castSucc] at hL
        exact Or.inl ⟨i', j', hij, a, b, hL⟩
  · rintro (⟨i, j, hij, a, b, hL⟩ | ⟨j, a, b, hL⟩)
    · exact ⟨i.castSucc, j.castSucc, hij, a, b, by simpa [blockChoiceVec_snoc_castSucc] using hL⟩
    · exact ⟨Fin.last n, j.castSucc, j.isLt, a, b, hL⟩

private lemma sdiff_totalTrimSubspaces_snoc [DecidableEq (Submodule F (Fin 4 → F))]
    {n : ℕ} (B : Finset (Submodule F (Fin 4 → F))) (u₁ u₂ : Fin n → (Fin 4 → F))
    (v₁ v₂ : Fin 4 → F) :
    (B \ totalTrimSubspaces u₁ u₂) \ roundTrimSubspaces (Fin.snoc u₁ v₁) (Fin.snoc u₂ v₂) =
      B \ totalTrimSubspaces (Fin.snoc u₁ v₁) (Fin.snoc u₂ v₂) := by
  rw [totalTrimSubspaces_snoc]; ext L; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- Step 3 trimming operation on the remaining set family `M'` after Step 2 removes `A`. -/
noncomputable def trimStep (n : ℕ) (u₁ u₂ : Fin (n + 1) → (Fin 4 → F))
    (M' : Finset (Finset (Submodule F (Fin 4 → F)))) :
    Finset (Finset (Submodule F (Fin 4 → F))) := by
  classical
  exact if 1 ≤ n ∧ M'.Nonempty then
    (M'.image (fun B ↦ B \ roundTrimSubspaces u₁ u₂)).filter (fun B ↦ 3 ≤ B.card)
  else M'

@[simp, grind =] theorem mem_trimStep_iff {n : ℕ} {u₁ u₂ : Fin (n + 1) → (Fin 4 → F)}
    {M' : Finset (Finset (Submodule F (Fin 4 → F)))} {B : Finset (Submodule F (Fin 4 → F))} :
    B ∈ trimStep n u₁ u₂ M' ↔
      if 1 ≤ n ∧ M'.Nonempty then
        (∃ B₀ ∈ M', B₀ \ roundTrimSubspaces u₁ u₂ = B) ∧ 3 ≤ B.card
      else B ∈ M' := by
  classical
  unfold trimStep; split_ifs <;> simp

private lemma card_trimStep_le (n : ℕ) (u₁ u₂ : Fin (n + 1) → (Fin 4 → F))
    (M' : Finset (Finset (Submodule F (Fin 4 → F)))) :
    (trimStep n u₁ u₂ M').card ≤ M'.card := by
  classical
  unfold trimStep; split_ifs
  · exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · exact le_rfl

/-- Next state produced by choosing `A` (with plane `P` and vectors `v₁, v₂`) and trimming. -/
@[expose] noncomputable def SpreadTrimState.nextRound (s : SpreadTrimState F)
    (A : Finset (Submodule F (Fin 4 → F))) (P : Submodule F (Fin 4 → F))
    (v₁ v₂ : Fin 4 → F) : SpreadTrimState F where
  planes := s.planes; step := s.step + 1; chosen := Fin.snoc s.chosen P
  u₁ := Fin.snoc s.u₁ v₁; u₂ := Fin.snoc s.u₂ v₂
  remaining := trimStep s.step (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂) (s.remaining.erase A)

@[simp] theorem nextRound_planes (s : SpreadTrimState F) (A P v₁ v₂) :
    (s.nextRound A P v₁ v₂).planes = s.planes := rfl
@[simp] theorem nextRound_step (s : SpreadTrimState F) (A P v₁ v₂) :
    (s.nextRound A P v₁ v₂).step = s.step + 1 := rfl
@[simp] theorem nextRound_chosen (s : SpreadTrimState F) (A P v₁ v₂) :
    (s.nextRound A P v₁ v₂).chosen = Fin.snoc s.chosen P := rfl
@[simp] theorem nextRound_u₁ (s : SpreadTrimState F) (A P v₁ v₂) :
    (s.nextRound A P v₁ v₂).u₁ = Fin.snoc s.u₁ v₁ := rfl
@[simp] theorem nextRound_u₂ (s : SpreadTrimState F) (A P v₁ v₂) :
    (s.nextRound A P v₁ v₂).u₂ = Fin.snoc s.u₂ v₂ := rfl
@[simp] theorem nextRound_remaining (s : SpreadTrimState F) (A P v₁ v₂) :
    (s.nextRound A P v₁ v₂).remaining =
      trimStep s.step (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂) (s.remaining.erase A) := rfl

/-- Step 1 initialization predicate for Algorithm 1. -/
def IsSpreadTrimInit (s : SpreadTrimState F) : Prop :=
  Projectivization.IsSpread 2 (s.planes : Set (Submodule F (Fin 4 → F))) ∧
    s.planes.card = Fintype.card F ^ 2 + 1 ∧ s.step = 0 ∧ s.remaining = initLineFamily s.planes

@[simp, grind =] theorem isSpreadTrimInit_iff {s : SpreadTrimState F} :
    IsSpreadTrimInit s ↔ Projectivization.IsSpread 2 (s.planes : Set (Submodule F (Fin 4 → F))) ∧
      s.planes.card = Fintype.card F ^ 2 + 1 ∧ s.step = 0 ∧ s.remaining = initLineFamily s.planes :=
  Iff.rfl

/-- Single round (Step 2 + Step 3) transition relation for Algorithm 1. -/
def SpreadTrimStep (s s' : SpreadTrimState F) : Prop :=
  ∃ (A : Finset (Submodule F (Fin 4 → F))) (L₀ L₁ L₂ : Submodule F (Fin 4 → F))
    (v₀ v₁ v₂ : Fin 4 → F), A ∈ s.remaining ∧ L₀ ∈ A ∧ L₁ ∈ A ∧ L₂ ∈ A ∧
    L₀ ≠ L₁ ∧ L₀ ≠ L₂ ∧ L₁ ≠ L₂ ∧ v₀ = v₁ - v₂ ∧
    Submodule.span F ({v₀} : Set (Fin 4 → F)) = L₀ ∧
    Submodule.span F ({v₁} : Set (Fin 4 → F)) = L₁ ∧
    Submodule.span F ({v₂} : Set (Fin 4 → F)) = L₂ ∧
    s' = s.nextRound A (Submodule.span F ({v₁, v₂} : Set (Fin 4 → F))) v₁ v₂

@[simp, grind =] theorem spreadTrimStep_iff {s s' : SpreadTrimState F} :
    SpreadTrimStep s s' ↔
      ∃ (A : Finset (Submodule F (Fin 4 → F))) (L₀ L₁ L₂ : Submodule F (Fin 4 → F))
        (v₀ v₁ v₂ : Fin 4 → F), A ∈ s.remaining ∧ L₀ ∈ A ∧ L₁ ∈ A ∧ L₂ ∈ A ∧
        L₀ ≠ L₁ ∧ L₀ ≠ L₂ ∧ L₁ ≠ L₂ ∧ v₀ = v₁ - v₂ ∧
        Submodule.span F ({v₀} : Set (Fin 4 → F)) = L₀ ∧
        Submodule.span F ({v₁} : Set (Fin 4 → F)) = L₁ ∧
        Submodule.span F ({v₂} : Set (Fin 4 → F)) = L₂ ∧
        s' = s.nextRound A (Submodule.span F ({v₁, v₂} : Set (Fin 4 → F))) v₁ v₂ := Iff.rfl

/-- Inductive reachability of states along arbitrary runs of Algorithm 1. -/
inductive SpreadTrimReachable : SpreadTrimState F → Prop
  | init {s : SpreadTrimState F} (hs : IsSpreadTrimInit s) : SpreadTrimReachable s
  | step {s s' : SpreadTrimState F} (hs : SpreadTrimReachable s)
      (hstep : SpreadTrimStep s s') : SpreadTrimReachable s'

/-- A state `s` is a valid terminating execution when reachable and `s.remaining = ∅`. -/
def IsTerminatingExecution (s : SpreadTrimState F) : Prop :=
  SpreadTrimReachable s ∧ s.remaining = ∅

@[simp, grind =] theorem isTerminatingExecution_iff {s : SpreadTrimState F} :
    IsTerminatingExecution s ↔ SpreadTrimReachable s ∧ s.remaining = ∅ := Iff.rfl

/-- Loop invariants maintained throughout Algorithm 1. -/
def SpreadTrimInvariant (s : SpreadTrimState F) : Prop :=
  Projectivization.IsSpread 2 (s.planes : Set (Submodule F (Fin 4 → F))) ∧
  s.planes.card = Fintype.card F ^ 2 + 1 ∧
  (∀ i : Fin s.step, s.chosen i ∈ s.planes) ∧ Function.Injective s.chosen ∧
  (∀ i : Fin s.step, Submodule.span F ({s.u₁ i, s.u₂ i} : Set (Fin 4 → F)) = s.chosen i) ∧
  (∀ i : Fin s.step, ∀ a : Fin 3, blockChoiceVec s.u₁ s.u₂ a i ≠ 0) ∧
  (∀ α β γ : Fin s.step, α < β → β < γ → ∀ a b c : Fin 3,
    Submodule.span F ({blockChoiceVec s.u₁ s.u₂ c γ} : Set (Fin 4 → F)) ∉
      choicePairLines s.u₁ s.u₂ a b α β) ∧
  (∀ B ∈ s.remaining, 3 ≤ B.card) ∧
  (∀ B ∈ s.remaining, ∃ Q ∈ s.planes, Q ∉ Set.range s.chosen ∧
    B = oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂) ∧
  (∀ Q ∈ s.planes, Q ∉ Set.range s.chosen →
    3 ≤ (oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂).card →
    (oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂) ∈ s.remaining)

private lemma roundTrimSubspaces_eq_empty_of_zero {n : ℕ} (hn : n = 0)
    (u₁ u₂ : Fin (n + 1) → (Fin 4 → F)) : roundTrimSubspaces u₁ u₂ = ∅ := by
  subst hn; ext L; simp only [mem_roundTrimSubspaces_iff, Finset.notMem_empty, iff_false]
  rintro ⟨j, _⟩; exact Fin.elim0 j

private lemma totalTrimSubspaces_eq_empty_of_zero {n : ℕ} (hn : n = 0)
    (u₁ u₂ : Fin n → (Fin 4 → F)) : totalTrimSubspaces u₁ u₂ = ∅ := by
  subst hn; ext L; simp only [mem_totalTrimSubspaces_iff, Finset.notMem_empty, iff_false]
  rintro ⟨i, _⟩; exact Fin.elim0 i

private lemma span_pair_eq_plane_of_lines {P L₁ L₂ : Submodule F (Fin 4 → F)}
    {v₁ v₂ : Fin 4 → F} (hP : Module.finrank F P = 2)
    (hL₁ : L₁ ∈ oneDimSubspaces P) (hL₂ : L₂ ∈ oneDimSubspaces P) (h12 : L₁ ≠ L₂)
    (hs1 : Submodule.span F ({v₁} : Set (Fin 4 → F)) = L₁)
    (hs2 : Submodule.span F ({v₂} : Set (Fin 4 → F)) = L₂) :
    Submodule.span F ({v₁, v₂} : Set (Fin 4 → F)) = P := by
  rw [mem_oneDimSubspaces_iff] at hL₁ hL₂
  have hsup : L₁ ⊔ L₂ = P := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le hL₁.1 hL₂.1) ?_
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
    rw [inf_eq_bot_of_ne_finrank_one hL₁.2 hL₂.2 h12, finrank_bot, add_zero, hL₁.2, hL₂.2] at hdim
    exact hdim.trans hP.symm
  rw [Set.insert_eq, Submodule.span_union, hs1, hs2, hsup]

/-- Every state reachable by Algorithm 1 satisfies `SpreadTrimInvariant`. -/
theorem spreadTrimInvariant_of_reachable {s : SpreadTrimState F}
    (hs : SpreadTrimReachable s) : SpreadTrimInvariant s := by
  classical
  induction hs with
  | @init s hinit =>
    rcases isSpreadTrimInit_iff.mp hinit with ⟨hsp, hcard, hstep, hrem⟩
    refine ⟨hsp, hcard, fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega),
      fun i ↦ absurd i.isLt (by omega), fun i ↦ absurd i.isLt (by omega),
      fun α ↦ absurd α.isLt (by omega), ?_, ?_, ?_⟩
    · intro B hB; rcases mem_initLineFamily_iff.mp (hrem ▸ hB) with ⟨Q, hQ, rfl⟩
      rw [card_oneDimSubspaces_of_finrank_two (hsp.1.1 Q hQ)]
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega
    · intro B hB; rcases mem_initLineFamily_iff.mp (hrem ▸ hB) with ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, fun ⟨i, _⟩ ↦ absurd i.isLt (by omega),
        by rw [totalTrimSubspaces_eq_empty_of_zero hstep, Finset.sdiff_empty]⟩
    · intro Q hQ _ _
      rw [totalTrimSubspaces_eq_empty_of_zero hstep, Finset.sdiff_empty, hrem,
        mem_initLineFamily_iff]; exact ⟨Q, hQ, rfl⟩
  | @step s s' _ hstep ih =>
    rcases ih with ⟨hsp, hcard, hch_mem, hch_inj, hspan_eq, hnz, htri, hB3, hB_rep, hQ_mem_ih⟩
    rcases spreadTrimStep_iff.mp hstep with
      ⟨A, L₀, L₁, L₂, v₀, v₁, v₂, hA, hL0, hL1, hL2, h01, h02, h12, hv0, hs0, hs1, hs2, rfl⟩
    obtain ⟨P, hP_mem, hP_not, hA_eq⟩ := hB_rep A hA
    have hA_sub : A ⊆ oneDimSubspaces P := by rw [hA_eq]; exact Finset.sdiff_subset
    have hspan_P := span_pair_eq_plane_of_lines (hsp.1.1 P hP_mem)
      (hA_sub hL1) (hA_sub hL2) h12 hs1 hs2
    rw [hspan_P]
    let uLast : Fin 3 → (Fin 4 → F) := fun a ↦
      blockChoiceVec (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂) a (Fin.last s.step)
    have hLast_in_A : ∀ a : Fin 3, Submodule.span F ({uLast a} : Set (Fin 4 → F)) ∈ A := fun a ↦ by
      dsimp only [uLast]; rw [blockChoiceVec_snoc_last]
      fin_cases a <;> simp [← hv0, hs0, hs1, hs2, hL0, hL1, hL2]
    have hrem_iff : ∀ B : Finset (Submodule F (Fin 4 → F)),
        B ∈ (s.nextRound A P v₁ v₂).remaining ↔
          (∃ B₀ ∈ s.remaining.erase A,
            B₀ \ roundTrimSubspaces (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂) = B) ∧
            3 ≤ B.card := fun B ↦ by
      rw [nextRound_remaining, mem_trimStep_iff]; split_ifs with hcond
      · rfl
      · rcases not_and_or.mp hcond with _ | hempty
        · have hrt := roundTrimSubspaces_eq_empty_of_zero (by omega : s.step = 0)
            (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂)
          simp only [hrt, Finset.sdiff_empty, exists_eq_right]
          exact ⟨fun hB ↦ ⟨hB, hB3 B (Finset.mem_of_mem_erase hB)⟩, fun h ↦ h.1⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty]
    refine ⟨hsp, hcard, Fin.lastCases (by simpa using hP_mem) (fun j ↦ by simpa using hch_mem j),
      by simpa [nextRound_chosen] using Fin.snoc_injective_of_injective hch_inj hP_not,
      Fin.lastCases (by simpa using hspan_P) (fun j ↦ by simpa using hspan_eq j), ?_, ?_,
      fun B hB ↦ ((hrem_iff B).mp hB).2, ?_, ?_⟩
    · refine Fin.lastCases (fun a hz ↦ ?_)
        (fun j a ↦ by simpa [blockChoiceVec_snoc_castSucc] using hnz j a)
      have hdim1 := (mem_oneDimSubspaces_iff.mp (hA_sub (hLast_in_A a))).2
      rw [nextRound_u₁, nextRound_u₂] at hz; change uLast a = 0 at hz
      rw [hz, Submodule.span_zero_singleton, finrank_bot] at hdim1; omega
    · dsimp only [SpreadTrimState.nextRound]; intro α β γ hαβ hβγ a b c
      cases γ using Fin.lastCases with
      | last => cases β using Fin.lastCases with
        | last => exact absurd hβγ (lt_irrefl _)
        | cast β' => cases α using Fin.lastCases with
          | last => have hlt : s.step < β'.1 := hαβ; have := β'.isLt; omega
          | cast α' =>
            have hLc := Finset.mem_sdiff.mp (hA_eq ▸ hLast_in_A c)
            dsimp only [choicePairLines]
            rw [blockChoiceVec_snoc_castSucc, blockChoiceVec_snoc_castSucc]
            exact fun hm ↦ hLc.2 (mem_totalTrimSubspaces_iff.mpr ⟨β', α', hαβ, b, a, by
              simpa [Set.pair_comm] using hm⟩)
      | cast γ' => cases β using Fin.lastCases with
        | last => have hlt : s.step < γ'.1 := hβγ; have := γ'.isLt; omega
        | cast β' => cases α using Fin.lastCases with
          | last => have hlt : s.step < β'.1 := hαβ; have := β'.isLt; omega
          | cast α' =>
            simpa [choicePairLines, blockChoiceVec_snoc_castSucc] using
              htri α' β' γ' hαβ hβγ a b c
    · intro B hB; rcases ((hrem_iff B).mp hB).1 with ⟨B₀, hB₀_er, rfl⟩
      obtain ⟨Q, hQ_mem, hQ_not, hB₀_eq⟩ := hB_rep B₀ (Finset.mem_of_mem_erase hB₀_er)
      have hQP : Q ≠ P := fun heq ↦
        (Finset.mem_erase.mp hB₀_er).1 (hB₀_eq.trans (by rw [heq, hA_eq]))
      refine ⟨Q, hQ_mem, fun ⟨i, hi⟩ ↦ ?_,
        hB₀_eq ▸ sdiff_totalTrimSubspaces_snoc (oneDimSubspaces Q) s.u₁ s.u₂ v₁ v₂⟩
      cases i using Fin.lastCases with
      | last => exact hQP (by simpa using hi.symm)
      | cast j => exact hQ_not ⟨j, by simpa using hi⟩
    · intro Q hQ_mem hQ_not hcardQ
      have hQP : Q ≠ P := fun h ↦ hQ_not ⟨Fin.last s.step, by simpa using h.symm⟩
      have hsub_sdiff : oneDimSubspaces Q \
          totalTrimSubspaces (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂) ⊆
          oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂ := by
        rw [totalTrimSubspaces_snoc]; intro L hL; rw [Finset.mem_sdiff] at hL ⊢
        exact ⟨hL.1, fun hm ↦ hL.2 (Finset.mem_union_left _ hm)⟩
      have hcard_old : 3 ≤ (oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂).card :=
        hcardQ.trans (Finset.card_le_card hsub_sdiff)
      have hmem_old := hQ_mem_ih Q hQ_mem (fun ⟨j, hj⟩ ↦ hQ_not ⟨j.castSucc, by simpa using hj⟩)
        hcard_old
      have hneA : oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂ ≠ A := fun heq ↦ by
        rcases Finset.card_pos.mp (by omega : 0 <
            (oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂).card) with ⟨L, hL⟩
        exact Finset.disjoint_left.mp
          (disjoint_oneDimSubspaces_of_disjoint (hsp.1.2 hQ_mem hP_mem hQP))
          (Finset.mem_sdiff.mp hL).1 (hA_sub (heq ▸ hL))
      exact (hrem_iff _).mpr ⟨⟨_, Finset.mem_erase.mpr ⟨hneA, hmem_old⟩,
        sdiff_totalTrimSubspaces_snoc (oneDimSubspaces Q) s.u₁ s.u₂ v₁ v₂⟩, hcardQ⟩

private lemma exists_terminating_from_reachable (s : SpreadTrimState F)
    (hs : SpreadTrimReachable s) : ∃ t : SpreadTrimState F, IsTerminatingExecution t := by
  classical
  have hmain : ∀ m : ℕ, ∀ s : SpreadTrimState F, s.remaining.card ≤ m →
      SpreadTrimReachable s → ∃ t : SpreadTrimState F, IsTerminatingExecution t := by
    intro m; induction m with
    | zero => intro s hm hs; exact ⟨s, hs, Finset.card_eq_zero.mp (Nat.le_zero.mp hm)⟩
    | succ m ih =>
      intro s hm hs
      by_cases hempty : s.remaining = ∅
      · exact ⟨s, hs, hempty⟩
      · obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have inv := spreadTrimInvariant_of_reachable hs
        obtain ⟨P, hP_mem, _, hA_eq⟩ := inv.2.2.2.2.2.2.2.2.1 A hA
        have hA_sub : A ⊆ oneDimSubspaces P := by rw [hA_eq]; exact Finset.sdiff_subset
        obtain ⟨L₀, L₁, L₂, v₀, v₁, v₂, hL0, hL1, hL2, h01, h02, h12, hv0, hs0, hs1, hs2, _⟩ :=
          exists_basis_sub_of_finset_oneDimSubspaces
            (inv.1.1.1 P hP_mem) hA_sub (inv.2.2.2.2.2.2.2.1 A hA)
        let s' := s.nextRound A (Submodule.span F ({v₁, v₂} : Set (Fin 4 → F))) v₁ v₂
        have hs' : SpreadTrimReachable s' := SpreadTrimReachable.step hs
          ⟨A, L₀, L₁, L₂, v₀, v₁, v₂, hA, hL0, hL1, hL2, h01, h02, h12, hv0, hs0, hs1, hs2, rfl⟩
        have h1 := card_trimStep_le s.step (Fin.snoc s.u₁ v₁) (Fin.snoc s.u₂ v₂)
          (s.remaining.erase A)
        rw [Finset.card_erase_of_mem hA] at h1
        have hpos : 0 < s.remaining.card := Finset.card_pos.mpr ⟨A, hA⟩
        have hlt : s'.remaining.card < s.remaining.card := lt_of_le_of_lt h1 (by omega)
        exact ih s' (by omega) hs'
  exact hmain s.remaining.card s le_rfl hs

/-- Any terminating execution of Algorithm 1 stops at `2 ≤ s.step ≤ Fintype.card F ^ 2 + 1`. -/
theorem spreadTrimExecution_step_bounds {s : SpreadTrimState F}
    (hs : IsTerminatingExecution s) : 2 ≤ s.step ∧ s.step ≤ Fintype.card F ^ 2 + 1 := by
  classical
  rcases spreadTrimInvariant_of_reachable hs.1 with
    ⟨hsp, hcard, hch_mem, hch_inj, _, _, _, _, _, hQ_mem⟩
  have hsub : Finset.univ.image s.chosen ⊆ s.planes := fun P hP ↦ by
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩; exact hch_mem i
  have hle : s.step ≤ Fintype.card F ^ 2 + 1 := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hch_inj, Finset.card_univ, Fintype.card_fin] at h1; omega
  refine ⟨?_, hle⟩; by_contra hlt
  have htot : totalTrimSubspaces s.u₁ s.u₂ = ∅ := by
    ext L; simp only [mem_totalTrimSubspaces_iff, Finset.notMem_empty, iff_false]
    rintro ⟨i, j, hij, _⟩; have := i.isLt; have hji : j.1 < i.1 := hij; omega
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqsq : 4 ≤ Fintype.card F ^ 2 := by nlinarith
  have hrem_pos : 0 < (s.planes \ Finset.univ.image s.chosen).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hch_inj,
      Finset.card_univ, Fintype.card_fin, hcard]; omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hrem_pos; rw [Finset.mem_sdiff, Finset.mem_image] at hQ
  have hcard_Q : 3 ≤ (oneDimSubspaces Q \ totalTrimSubspaces s.u₁ s.u₂).card := by
    rw [htot, Finset.sdiff_empty, card_oneDimSubspaces_of_finrank_two (hsp.1.1 Q hQ.1)]; omega
  have hmem := hQ_mem Q hQ.1 (fun ⟨i, hi⟩ ↦ hQ.2 ⟨i, Finset.mem_univ _, hi⟩) hcard_Q
  rw [hs.2] at hmem; exact Finset.notMem_empty _ hmem

end AlgorithmOne

/-- Existence of a valid terminating execution of Algorithm 1 over any finite field `F`. -/
theorem exists_spreadTrimExecution (F : Type*) [Field F] [Fintype F] :
    ∃ s : SpreadTrimState F,
      IsTerminatingExecution s ∧ 2 ≤ s.step ∧ s.step ≤ Fintype.card F ^ 2 + 1 := by
  classical
  obtain ⟨S, hS_sp, hS_card⟩ := two_spread_fin_four F
  let planes : Finset (Submodule F (Fin 4 → F)) := (Set.toFinite S).toFinset
  have hplanes_coe : (planes : Set (Submodule F (Fin 4 → F))) = S := (Set.toFinite S).coe_toFinset
  have hplanes_card : planes.card = Fintype.card F ^ 2 + 1 := by
    rw [← Set.ncard_coe_finset planes, hplanes_coe, hS_card]
  let s₀ : SpreadTrimState F :=
    { planes := planes, step := 0, chosen := Fin.elim0, u₁ := Fin.elim0, u₂ := Fin.elim0,
      remaining := initLineFamily planes }
  have hinit : IsSpreadTrimInit s₀ :=
    ⟨by simpa [s₀, hplanes_coe] using hS_sp, hplanes_card, rfl, rfl⟩
  obtain ⟨t, ht⟩ := exists_terminating_from_reachable s₀ (SpreadTrimReachable.init hinit)
  exact ⟨t, ht, spreadTrimExecution_step_bounds ht⟩

/-! ### 3. Proposition 1: Verification of Conditions C.1--C.3 -/

section PropositionOne

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private lemma blockChoiceVec_mem_chosen {L : ℕ}
    {u₁ u₂ : Fin L → (Fin 4 → F)} {chosen : Fin L → Submodule F (Fin 4 → F)}
    (hspan : ∀ i : Fin L, Submodule.span F ({u₁ i, u₂ i} : Set (Fin 4 → F)) = chosen i)
    (a : Fin 3) (i : Fin L) : blockChoiceVec u₁ u₂ a i ∈ chosen i := by
  rw [← hspan i]; fin_cases a
  · exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private lemma blockChoiceVec_pair_linearIndependent {s : SpreadTrimState F}
    (hs : SpreadTrimReachable s) {i j : Fin s.step} (hne : i ≠ j) (a b : Fin 3) :
    LinearIndependent F ![blockChoiceVec s.u₁ s.u₂ a i, blockChoiceVec s.u₁ s.u₂ b j] := by
  rcases spreadTrimInvariant_of_reachable hs with ⟨hsp, _, hch_mem, hch_inj, hspan_eq, hnz, _⟩
  rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
  have hmem : g 0 • blockChoiceVec s.u₁ s.u₂ a i ∈ s.chosen i ⊓ s.chosen j :=
    ⟨Submodule.smul_mem _ _ (blockChoiceVec_mem_chosen hspan_eq a i),
      (eq_neg_of_add_eq_zero_left hg) ▸
        Submodule.neg_mem _ (Submodule.smul_mem _ _ (blockChoiceVec_mem_chosen hspan_eq b j))⟩
  rw [disjoint_iff.mp (hsp.1.2 (hch_mem i) (hch_mem j) (hch_inj.ne hne)),
    Submodule.mem_bot, smul_eq_zero] at hmem
  have hg0 : g 0 = 0 := hmem.resolve_right (hnz i a)
  rw [hg0, zero_smul, zero_add, smul_eq_zero] at hg
  have hg1 : g 1 = 0 := hg.resolve_right (hnz j b)
  intro k; fin_cases k <;> assumption

/-- **Proposition 1**: every terminating execution of Algorithm 1 produces vectors
`s.u₁, s.u₂` satisfying Conditions **C.1**, **C.2**, and **C.3** of Lemma 5. -/
theorem spreadTrimExecution_satisfies_C1_C2_C3 {s : SpreadTrimState F}
    (hs : IsTerminatingExecution s) : SatisfiesParityBlockConditions s.u₁ s.u₂ := by
  rcases spreadTrimInvariant_of_reachable hs.1 with
    ⟨hsp, _, hch_mem, hch_inj, hspan_eq, hnz, htri, _⟩
  rw [satisfiesParityBlockConditions_iff]
  refine ⟨fun i ↦ by rw [hspan_eq i]; exact hsp.1.1 (s.chosen i) (hch_mem i),
    fun i j hij ↦ by
      rw [hspan_eq i, hspan_eq j]
      exact disjoint_iff.mp (hsp.1.2 (hch_mem i) (hch_mem j) (hch_inj.ne hij.ne)), ?_⟩
  intro α β γ hαβ hβγ a b c
  let uα := blockChoiceVec s.u₁ s.u₂ a α
  let uβ := blockChoiceVec s.u₁ s.u₂ b β
  let uγ := blockChoiceVec s.u₁ s.u₂ c γ
  have hli2 := Fintype.linearIndependent_iff.mp
    (blockChoiceVec_pair_linearIndependent hs.1 hαβ.ne a b)
  have hnot_mem : uγ ∉ Submodule.span F ({uα, uβ} : Set (Fin 4 → F)) := fun hmem ↦
    htri α β γ hαβ hβγ a b c ((span_singleton_mem_oneDimSubspaces_iff (hnz γ c)).mpr hmem)
  have hind : LinearIndependent F ![uα, uβ, uγ] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      have huγ_eq : uγ = (-(g 2)⁻¹ * g 0) • uα + (-(g 2)⁻¹ * g 1) • uβ := by
        have hg2' : g 2 • uγ = -(g 0 • uα + g 1 • uβ) := eq_neg_of_add_eq_zero_right hg
        rw [← one_smul F uγ, ← inv_mul_cancel₀ h2, mul_smul, hg2', smul_neg, smul_add, neg_add,
          ← mul_smul, ← mul_smul, ← neg_smul, ← neg_smul, neg_mul, neg_mul]
      exact hnot_mem (huγ_eq ▸ Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
    rw [hg2, zero_smul, add_zero] at hg
    have h01 := hli2 (fun k ↦ match k with | 0 => g 0 | 1 => g 1)
      (by simpa [Fin.sum_univ_two] using hg)
    have hg0 : g 0 = 0 := by simpa using h01 0
    have hg1 : g 1 = 0 := by simpa using h01 1
    intro k; fin_cases k <;> assumption
  have hr3 : Set.range ![uα, uβ, uγ] = ({uα, uβ, uγ} : Set (Fin 4 → F)) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, eq_comm]
  rw [← hr3, finrank_span_eq_card hind, Fintype.card_fin]

/-- Any terminating execution of Algorithm 1 with `3 ≤ s.step` yields an LRC with disjoint local
repair groups and parameters `(3 * s.step, 2 * s.step - 4, d, 2)` (`d = 7 ∨ d = 8`). -/
theorem spreadTrimExecution_lrc_params [DecidableEq F] {s : SpreadTrimState F}
    (hs : IsTerminatingExecution s) (hL : 3 ≤ s.step) :
    ∃ d : ℕ, (d = 7 ∨ d = 8) ∧
      IsLRCWithDisjointRepairGroups
        (constructionParityMatrix s.u₁ s.u₂).checkedBy (3 * s.step) (2 * s.step - 4) d 2 :=
  constructionParityMatrix_checkedBy_params hL (spreadTrimExecution_satisfies_C1_C2_C3 hs)

end PropositionOne

/-! ### 4. Theorem 2: Counting Bounds, Length Lower Bound, and Bound Attainment -/

section TheoremTwo

variable {F : Type*} [Field F] [Fintype F]

private lemma finrank_span_choice_pair_eq_two {s : SpreadTrimState F}
    (hs : SpreadTrimReachable s) {i j : Fin s.step} (hij : j < i) (a b : Fin 3) :
    Module.finrank F (Submodule.span F
      ({blockChoiceVec s.u₁ s.u₂ a i,
        blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F))) = 2 := by
  have hind := blockChoiceVec_pair_linearIndependent hs hij.ne' a b
  have hr2 : Set.range ![blockChoiceVec s.u₁ s.u₂ a i, blockChoiceVec s.u₁ s.u₂ b j] =
      ({blockChoiceVec s.u₁ s.u₂ a i, blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F)) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  rw [← hr2, finrank_span_eq_card hind, Fintype.card_fin]

/-- **Equation `\eqref{eq6}` of Theorem 2**: for every `j < i < L` and `a, b ∈ Fin 3`, the union
over unchosen spread planes `Q ∈ s.planes \ range s.chosen` of
`oneDimSubspaces Q ∩ oneDimSubspaces (span {u_a^(i), u_b^(j)})` has cardinality at most
`Fintype.card F - 1` (`q + 1 - 2`). -/
theorem spread_trim_eq6 [DecidableEq (Submodule F (Fin 4 → F))]
    {s : SpreadTrimState F} (hs : SpreadTrimReachable s)
    {i j : Fin s.step} (hij : j < i) (a b : Fin 3) :
    ((s.planes \ Finset.univ.image s.chosen).biUnion fun Q ↦
      oneDimSubspaces Q ∩ oneDimSubspaces (Submodule.span F
        ({blockChoiceVec s.u₁ s.u₂ a i, blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F)))).card
      ≤ Fintype.card F - 1 := by
  rcases spreadTrimInvariant_of_reachable hs with ⟨hsp, _, hch_mem, hch_inj, hspan_eq, hnz, _⟩
  let W := Submodule.span F
    ({blockChoiceVec s.u₁ s.u₂ a i, blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F))
  let Li := Submodule.span F ({blockChoiceVec s.u₁ s.u₂ a i} : Set (Fin 4 → F))
  let Lj := Submodule.span F ({blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F))
  have hW_card := card_oneDimSubspaces_of_finrank_two (finrank_span_choice_pair_eq_two hs hij a b)
  have hLi_mem : Li ∈ oneDimSubspaces W := (span_singleton_mem_oneDimSubspaces_iff (hnz i a)).mpr
    (Submodule.subset_span (Set.mem_insert _ _))
  have hLj_mem : Lj ∈ oneDimSubspaces W := (span_singleton_mem_oneDimSubspaces_iff (hnz j b)).mpr
    (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hLi_chosen : Li ≤ s.chosen i :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (blockChoiceVec_mem_chosen hspan_eq a i))
  have hLj_chosen : Lj ≤ s.chosen j :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (blockChoiceVec_mem_chosen hspan_eq b j))
  have hLi_ne_Lj : Li ≠ Lj := fun heq ↦ by
    have hle : Li ≤ s.chosen i ⊓ s.chosen j := le_inf hLi_chosen (heq ▸ hLj_chosen)
    rw [disjoint_iff.mp (hsp.1.2 (hch_mem i) (hch_mem j) (hch_inj.ne hij.ne')), le_bot_iff] at hle
    have hdim := (mem_oneDimSubspaces_iff.mp hLi_mem).2; rw [hle, finrank_bot] at hdim; omega
  have hsub : ((s.planes \ Finset.univ.image s.chosen).biUnion fun Q ↦
      oneDimSubspaces Q ∩ oneDimSubspaces W) ⊆ oneDimSubspaces W \ {Li, Lj} := by
    intro L hL; rcases Finset.mem_biUnion.mp hL with ⟨Q, hQ, hLQ⟩
    rw [Finset.mem_inter] at hLQ; rw [Finset.mem_sdiff, Finset.mem_image] at hQ
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hLQ.2, ?_⟩
    rintro (rfl | rfl)
    · exact Finset.disjoint_left.mp (disjoint_oneDimSubspaces_of_disjoint
        (hsp.1.2 hQ.1 (hch_mem i) (fun heq ↦ hQ.2 ⟨i, Finset.mem_univ _, heq.symm⟩)))
        hLQ.1 (mem_oneDimSubspaces_iff.mpr ⟨hLi_chosen, (mem_oneDimSubspaces_iff.mp hLi_mem).2⟩)
    · exact Finset.disjoint_left.mp (disjoint_oneDimSubspaces_of_disjoint
        (hsp.1.2 hQ.1 (hch_mem j) (fun heq ↦ hQ.2 ⟨j, Finset.mem_univ _, heq.symm⟩)))
        hLQ.1 (mem_oneDimSubspaces_iff.mpr ⟨hLj_chosen, (mem_oneDimSubspaces_iff.mp hLj_mem).2⟩)
  have hpair_sub : ({Li, Lj} : Finset (Submodule F (Fin 4 → F))) ⊆ oneDimSubspaces W := by
    intro L hL; rcases Finset.mem_insert.mp hL with rfl | hL'
    exacts [hLi_mem, (Finset.mem_singleton.mp hL') ▸ hLj_mem]
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Finset.card_sdiff_of_subset hpair_sub, hW_card, Finset.card_pair hLi_ne_Lj]; omega

/-- **Equation `\eqref{eq7}` of Theorem 2**: upon termination (`s.remaining = ∅`), the union over
all `j < i < L`, `a, b ∈ Fin 3`, and unchosen planes `Q ∈ s.planes \ range s.chosen` of
`oneDimSubspaces Q ∩ oneDimSubspaces (span {u_a^(i), u_b^(j)})` has cardinality at least
`(q ^ 2 + 1 - L) * (q - 1)`. -/
theorem spread_trim_eq7 [DecidableEq (Submodule F (Fin 4 → F))]
    {s : SpreadTrimState F} (hs : IsTerminatingExecution s) :
    (Fintype.card F ^ 2 + 1 - s.step) * (Fintype.card F - 1) ≤
      (Finset.univ.biUnion fun i : Fin s.step ↦
        (Finset.univ.filter fun j : Fin s.step ↦ j < i).biUnion fun j ↦
          Finset.univ.biUnion fun a : Fin 3 ↦ Finset.univ.biUnion fun b : Fin 3 ↦
            (s.planes \ Finset.univ.image s.chosen).biUnion fun Q ↦
              oneDimSubspaces Q ∩ oneDimSubspaces (Submodule.span F
                ({blockChoiceVec s.u₁ s.u₂ a i,
                  blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F)))).card := by
  rcases spreadTrimInvariant_of_reachable hs.1 with
    ⟨hsp, hcard, hch_mem, hch_inj, _, _, _, _, _, hQ_mem⟩
  let unchosen := s.planes \ Finset.univ.image s.chosen
  let T := totalTrimSubspaces s.u₁ s.u₂
  have hQ_trim : ∀ Q ∈ unchosen, Fintype.card F - 1 ≤ (oneDimSubspaces Q ∩ T).card := fun Q hQ ↦ by
    rw [Finset.mem_sdiff, Finset.mem_image] at hQ
    have hlt3 : (oneDimSubspaces Q \ T).card < 3 := by
      by_contra hge3; push Not at hge3
      have hmem := hQ_mem Q hQ.1 (fun ⟨i, hi⟩ ↦ hQ.2 ⟨i, Finset.mem_univ _, hi⟩) (by convert hge3)
      rw [hs.2] at hmem; exact Finset.notMem_empty _ hmem
    have hpart := Finset.card_sdiff_add_card_inter (oneDimSubspaces Q) T
    rw [card_oneDimSubspaces_of_finrank_two (hsp.1.1 Q hQ.1)] at hpart; omega
  have hdisj : (unchosen : Set (Submodule F (Fin 4 → F))).PairwiseDisjoint
      (fun Q ↦ oneDimSubspaces Q ∩ T) := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦
    ((disjoint_oneDimSubspaces_of_disjoint
      (hsp.1.2 (Finset.mem_sdiff.mp hQ₁).1 (Finset.mem_sdiff.mp hQ₂).1 hne)).mono_left
      Finset.inter_subset_left).mono_right Finset.inter_subset_left
  have hunchosen_card : unchosen.card = Fintype.card F ^ 2 + 1 - s.step := by
    have hsub : Finset.univ.image s.chosen ⊆ s.planes := fun P hP ↦ by
      rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩; exact hch_mem i
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hch_inj,
      Finset.card_univ, Fintype.card_fin, hcard]
  have heq_union : (unchosen.biUnion fun Q ↦ oneDimSubspaces Q ∩ T) =
      Finset.univ.biUnion fun i : Fin s.step ↦
        (Finset.univ.filter fun j : Fin s.step ↦ j < i).biUnion fun j ↦
          Finset.univ.biUnion fun a : Fin 3 ↦ Finset.univ.biUnion fun b : Fin 3 ↦
            (s.planes \ Finset.univ.image s.chosen).biUnion fun Q ↦
              oneDimSubspaces Q ∩ oneDimSubspaces (Submodule.span F
                ({blockChoiceVec s.u₁ s.u₂ a i,
                  blockChoiceVec s.u₁ s.u₂ b j} : Set (Fin 4 → F))) := by
    ext L
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_univ, Finset.mem_filter,
      true_and, T, mem_totalTrimSubspaces_iff, unchosen]
    exact ⟨fun ⟨Q, hQ, hLQ, i, j, hij, a, b, h⟩ ↦ ⟨i, j, hij, a, b, Q, hQ, hLQ, h⟩,
      fun ⟨i, j, hij, a, b, Q, hQ, hLQ, h⟩ ↦ ⟨Q, hQ, hLQ, i, j, hij, a, b, h⟩⟩
  rw [← heq_union, Finset.card_biUnion hdisj, ← hunchosen_card]
  exact ((Finset.sum_const (Fintype.card F - 1)).trans (smul_eq_mul _ _)).symm.trans_le
    (Finset.sum_le_sum hQ_trim)

private lemma sum_fin_val_mul_two (n : ℕ) : 2 * ∑ i : Fin n, i.1 = n * (n - 1) := by
  have h1 : ∑ i : Fin n, i.1 = ∑ i ∈ Finset.range n, i := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [h1, Finset.sum_range_id]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- **Length lower bound of Theorem 2**: when `4 ≤ Fintype.card F`, every terminating execution of
Algorithm 1 satisfies `3 ≤ s.step`, `(Real.sqrt 2 / 3) * q ≤ s.step`,
`Nat.ceil (Real.sqrt 2 / 3 * q) ≤ s.step`, and
`max (Nat.ceil (Real.sqrt 2 / 3 * q)) 3 ≤ s.step`. -/
theorem spreadTrimExecution_length_lower_bound {s : SpreadTrimState F}
    (hs : IsTerminatingExecution s) (hq : 4 ≤ Fintype.card F) :
    3 ≤ s.step ∧ Real.sqrt 2 / 3 * (Fintype.card F : ℝ) ≤ (s.step : ℝ) ∧
      Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ)) ≤ s.step ∧
      max (Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 3 ≤ s.step := by
  classical
  let q : ℕ := Fintype.card F; let L : ℕ := s.step
  have hbounds := spreadTrimExecution_step_bounds hs
  have hbound : (q ^ 2 + 1 - L) * (q - 1) ≤ (9 * ∑ i : Fin L, i.1) * (q - 1) := by
    refine (spread_trim_eq7 hs).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j hj ↦ Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun a _ ↦ Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun b _ ↦
            spread_trim_eq6 hs.1 (Finset.mem_filter.mp hj).2 a b)))).trans_eq ?_
    have hfilter : ∀ i : Fin s.step,
        (Finset.univ.filter (fun j : Fin s.step ↦ j < i)).card = i.1 := fun i ↦ by
      rw [← Finset.card_range i.1]
      exact Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hfilter, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcancel : q ^ 2 + 1 - L ≤ 9 * ∑ i : Fin L, i.1 :=
    Nat.le_of_mul_le_mul_right hbound (by omega : 0 < q - 1)
  have h2 : 2 * (q ^ 2 + 1 - L) ≤ 9 * (2 * ∑ i : Fin L, i.1) := by omega
  rw [sum_fin_val_mul_two L] at h2
  have hpoly : 2 * (q ^ 2 + 1) ≤ 9 * L * (L - 1) + 2 * L := by
    have hL_le : L ≤ q ^ 2 + 1 := hbounds.2; zify [hL_le] at h2 ⊢; linarith
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hL2 : L = 2 := by have := hbounds.1; omega
    rw [hL2] at hpoly; have h16 : 16 ≤ q ^ 2 := by nlinarith
    omega
  have hsq : 2 * (q : ℝ) ^ 2 < 9 * (L : ℝ) ^ 2 := by
    have hL1 : 1 ≤ L := by omega
    have hcast : ((2 * (q ^ 2 + 1) : ℕ) : ℝ) ≤ ((9 * L * (L - 1) + 2 * L : ℕ) : ℝ) := by
      exact_mod_cast hpoly
    push_cast [hL1] at hcast; have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
    nlinarith
  have hreal_lt : Real.sqrt 2 / 3 * (q : ℝ) < (L : ℝ) := by
    have hlt_sq : (Real.sqrt 2 / 3 * (q : ℝ)) ^ 2 < (L : ℝ) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := by
      have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3
      linarith
    have hprod_nn : 0 ≤ Real.sqrt 2 / 3 * (q : ℝ) := by positivity
    nlinarith [sq_nonneg ((L : ℝ) - Real.sqrt 2 / 3 * (q : ℝ))]
  have hceil_le : Nat.ceil (Real.sqrt 2 / 3 * (q : ℝ)) ≤ L := Nat.ceil_le.mpr hreal_lt.le
  exact ⟨hL3, hreal_lt.le, hceil_le, max_le hceil_le hL3⟩

private lemma card_finiteField_ne_six : Fintype.card F ≠ 6 := by
  intro h6; obtain ⟨p, k, hp, hk, hpk⟩ := isPrimePow_card_finiteField F
  rw [h6] at hpk; have hp_nat : Nat.Prime p := hp.nat_prime
  have hk_le : k ≤ 2 := by
    by_contra hk3
    have h2k : 2 ^ 3 ≤ p ^ k := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
      (Nat.pow_le_pow_left hp_nat.two_le k)
    omega
  have hp_le : p ≤ 6 := by simpa [pow_one, hpk] using Nat.pow_le_pow_right hp_nat.pos hk
  interval_cases p <;> interval_cases k <;>
    first | omega | (exfalso; exact absurd hp_nat (by decide))

private lemma ceil_sqrt2_div3_ge {q m : ℕ} (hq : (3 * m) ^ 2 < 2 * q ^ 2) :
    m + 1 ≤ Nat.ceil (Real.sqrt 2 / 3 * (q : ℝ)) := by
  have hlt : (m : ℝ) < Real.sqrt 2 / 3 * (q : ℝ) := by
    have hsq : ((3 * m : ℕ) : ℝ) ^ 2 < (q : ℝ) ^ 2 * 2 := by
      exact_mod_cast (by linarith : (3 * m) ^ 2 < q ^ 2 * 2)
    have h1 : (3 * (m : ℝ)) < Real.sqrt ((q : ℝ) ^ 2 * 2) := by
      simpa using Real.lt_sqrt_of_sq_lt hsq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1; linarith
  by_contra hle; have hle' : Nat.ceil (Real.sqrt 2 / 3 * (q : ℝ)) ≤ m := by omega
  linarith [Nat.ceil_le.mp hle']

private lemma length_ge_card_add_four_of_lower_bound (hq : 4 ≤ Fintype.card F) {L : ℕ}
    (hL : max (Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 3 ≤ L) :
    Fintype.card F + 4 ≤ 3 * L := by
  have hne6 : Fintype.card F ≠ 6 := card_finiteField_ne_six (F := F)
  generalize Fintype.card F = q at hq hL hne6 ⊢
  have hL3 : 3 ≤ L := (le_max_right _ _).trans hL
  have hLceil : Nat.ceil (Real.sqrt 2 / 3 * (q : ℝ)) ≤ L := (le_max_left _ _).trans hL
  by_cases hq10 : 10 ≤ q
  · have hsqrt : (q : ℝ) + 4 ≤ Real.sqrt 2 * (q : ℝ) := by
      have hq_real : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq10
      have hsq : ((q : ℝ) + 4) ^ 2 < 2 * (q : ℝ) ^ 2 := by
        have hdiff : 2 * (q : ℝ) ^ 2 - ((q : ℝ) + 4) ^ 2 = ((q : ℝ) - 4) ^ 2 - 32 := by ring
        nlinarith
      have h1 := Real.lt_sqrt_of_sq_lt hsq
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)] at h1; linarith
    have hceil_real : Real.sqrt 2 / 3 * (q : ℝ) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hLceil)
    exact_mod_cast (by push_cast; linarith : ((q + 4 : ℕ) : ℝ) ≤ ((3 * L : ℕ) : ℝ))
  · have hq_le9 : q ≤ 9 := by omega
    interval_cases q
    · omega
    · omega
    · exact absurd rfl hne6
    · exact le_trans (by omega)
        (Nat.mul_le_mul_left 3 ((ceil_sqrt2_div3_ge (q := 7) (m := 3) (by decide)).trans hLceil))
    · exact le_trans (by omega)
        (Nat.mul_le_mul_left 3 ((ceil_sqrt2_div3_ge (q := 8) (m := 3) (by decide)).trans hLceil))
    · exact le_trans (by omega)
        (Nat.mul_le_mul_left 3 ((ceil_sqrt2_div3_ge (q := 9) (m := 4) (by decide)).trans hLceil))

private lemma attains_dimension_bound_eq3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq F] {C : LinearCode F ι} {L d : ℕ} (hq : 4 ≤ Fintype.card F)
    (hL : max (Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 3 ≤ L)
    (hC : IsLRCWithDisjointRepairGroups C (3 * L) (2 * L - 4) d 2) (hd : 7 ≤ d) :
    ((2 * L - 4 : ℕ) : ℤ) = ((2 * (3 * L) / (2 + 1) : ℕ) : ℤ) -
      ⌈Real.logb (Fintype.card F : ℝ) ((Fintype.card F : ℝ) +
        ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) *
          (((2 : ℝ) / 2) * ((3 * L : ℕ) : ℝ) - (2 : ℝ)))⌉ := by
  have hL3 : 3 ≤ L := (le_max_right _ _).trans hL
  have hq4_le := length_ge_card_add_four_of_lower_bound hq hL
  have hub := dimension_upper_bound_min_dist_ge_seven hC
    (n := 3 * L) (k := 2 * L - 4) (r := 2) (L := L) (u := 4) (by ring) (by omega) hd
  let q : ℕ := Fintype.card F
  let X : ℝ := (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (((2 : ℝ) / 2) * ((3 * L : ℕ) : ℝ) - (2 : ℝ))
  have hq_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hn_real : (q : ℝ) + 4 ≤ ((3 * L : ℕ) : ℝ) := by exact_mod_cast hq4_le
  have hX_gt : (q : ℝ) ^ 3 < X := by
    have hX_eq : X = (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * (((3 * L : ℕ) : ℝ) - 2) := by
      dsimp only [X]; ring
    have hpos1 : (0 : ℝ) ≤ ((q : ℝ) - 1) * (q : ℝ) := by nlinarith
    have h1 : (q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * ((q : ℝ) + 2) ≤ X := by rw [hX_eq]; nlinarith
    have hdiff : ((q : ℝ) + ((q : ℝ) - 1) * (q : ℝ) * ((q : ℝ) + 2)) - (q : ℝ) ^ 3 =
        (q : ℝ) * ((q : ℝ) - 1) := by ring
    have hpos2 : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) := by nlinarith
    linarith
  have hlog_gt : (3 : ℝ) < Real.logb (q : ℝ) X := by
    rw [Real.lt_logb_iff_rpow_lt (by linarith) (lt_trans (by positivity) hX_gt),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hX_gt
  have hceil_ge4 : (4 : ℤ) ≤ ⌈Real.logb (q : ℝ) X⌉ := by
    have : (3 : ℤ) < ⌈Real.logb (q : ℝ) X⌉ := Int.lt_ceil.mpr (by exact_mod_cast hlog_gt); omega
  have hdiv_eq : 2 * (3 * L) / (2 + 1) = 2 * L := by
    rw [show 2 * (3 * L) = (2 * L) * 3 by ring, show 2 + 1 = 3 by decide,
      Nat.mul_div_left _ (by decide)]
  change ((2 * L - 4 : ℕ) : ℤ) ≤ ((2 * (3 * L) / (2 + 1) : ℕ) : ℤ) - ⌈Real.logb (q : ℝ) X⌉ at hub
  change ((2 * L - 4 : ℕ) : ℤ) = ((2 * (3 * L) / (2 + 1) : ℕ) : ℤ) - ⌈Real.logb (q : ℝ) X⌉
  rw [hdiv_eq] at hub ⊢; omega

/-- **Theorem 2 (`\label{thm2}`, arbitrary execution form)**: when `4 ≤ Fintype.card F`, for any
terminating execution `s` of Algorithm 1, `(constructionParityMatrix s.u₁ s.u₂).checkedBy` has
length `3 * s.step ≥ max (3 * ⌈(√2 / 3) * q⌉₊) 9`, dimension `2 * s.step - 4`, minimum distance
`d = 7 ∨ d = 8`, locality `2`, disjoint local repair groups, and attains `\eqref{eq3}` of Lemma 3;
moreover, when `q + 4 < 3 * s.step`, `d = 7`, the code is almost optimal, and `d ≤ 7` is best
possible for fixed `(n, k, r, q)`. -/
theorem spreadTrimExecution_code_properties [DecidableEq F] {s : SpreadTrimState F}
    (hs : IsTerminatingExecution s) (hq : 4 ≤ Fintype.card F) :
    max (Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 3 ≤ s.step ∧
      max (3 * Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 9 ≤ 3 * s.step ∧
      ∃ d : ℕ, (d = 7 ∨ d = 8) ∧
        IsLRCWithDisjointRepairGroups
          (constructionParityMatrix s.u₁ s.u₂).checkedBy (3 * s.step) (2 * s.step - 4) d 2 ∧
        ((2 * s.step - 4 : ℕ) : ℤ) =
          ((2 * (3 * s.step) / (2 + 1) : ℕ) : ℤ) -
            ⌈Real.logb (Fintype.card F : ℝ)
              ((Fintype.card F : ℝ) +
                ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) *
                  (((2 : ℝ) / 2) * ((3 * s.step : ℕ) : ℝ) - (2 : ℝ)))⌉ ∧
        (Fintype.card F + 4 < 3 * s.step →
          d = 7 ∧
            IsAlmostOptimalLRC
              (constructionParityMatrix s.u₁ s.u₂).checkedBy (3 * s.step) (2 * s.step - 4) 7 2 ∧
            ∀ {ι' : Type*} [Fintype ι'] (C' : LinearCode F ι') {d' : ℕ},
              IsLRCWithParameters C' (3 * s.step) (2 * s.step - 4) d' 2 → d' ≤ 7) := by
  have hlen := spreadTrimExecution_length_lower_bound hs hq
  have hL_max := hlen.2.2.2
  have hn_max : max (3 * Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 9 ≤ 3 * s.step := by
    have := hlen.1; have := hlen.2.2.1; omega
  obtain ⟨d, hd, hC⟩ := spreadTrimExecution_lrc_params hs hlen.1
  have hd7 : 7 ≤ d := by rcases hd with rfl | rfl <;> omega
  refine ⟨hL_max, hn_max, d, hd, hC, attains_dimension_bound_eq3 hq hL_max hC hd7, fun hgt ↦ ?_⟩
  have hk_eq : 2 * s.step - 4 = 2 * (s.step - 2) := by omega
  have hd_le := cor_min_dist_le_seven hC.isLRCWithParameters rfl rfl hgt hk_eq
  have hd_eq : d = 7 := by omega
  subst hd_eq
  have halm : IsAlmostOptimalLRC
      (constructionParityMatrix s.u₁ s.u₂).checkedBy (3 * s.step) (2 * s.step - 4) 7 2 := by
    refine isAlmostOptimalLRC_iff.mpr ⟨hC.isLRCWithParameters, ?_⟩
    have hceil_nat : ⌈((2 * s.step - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉₊ = s.step - 2 := by
      rw [hk_eq, ceil_rat_div_eq _ (by decide)]; omega
    have hceil_int : (⌈((2 * s.step - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉ : ℤ) =
        ((s.step - 2 : ℕ) : ℤ) := by
      have hnn : (0 : ℚ) ≤ ((2 * s.step - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by positivity
      rw [← Int.natCast_ceil_eq_ceil hnn, hceil_nat]
    change (7 : ℤ) = (3 * s.step : ℤ) - (2 * s.step - 4 : ℕ) -
      ⌈((2 * s.step - 4 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)⌉ + 1
    rw [hceil_int]; omega
  exact ⟨rfl, halm, fun {ι'} _ C' {d'} hC' ↦ cor_min_dist_le_seven hC' rfl rfl hgt hk_eq⟩

end TheoremTwo

/-- **Theorem 2 (`\label{thm2}`, existential form)**: for every finite field `F` of cardinality
`q ≥ 4`, there exist `L ≥ max (⌈(√2 / 3) * q⌉₊) 3`, vectors `u₁, u₂ : Fin L → (Fin 4 → F)`, and a
`(3L, 2L - 4, d, 2)_q` LRC with disjoint local repair groups and `d = 7 ∨ d = 8` attaining the
dimension bound `\eqref{eq3}`; when `q + 4 < 3 * L`, `d = 7` and the code is almost optimal with
best possible minimum distance for fixed `(n, k, r, q)`. -/
theorem exists_almost_optimal_lrc_d7_r2_of_spread (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hq : 4 ≤ Fintype.card F) :
    ∃ (L : ℕ) (u₁ u₂ : Fin L → (Fin 4 → F)) (d : ℕ),
      max (Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 3 ≤ L ∧
      max (3 * Nat.ceil (Real.sqrt 2 / 3 * (Fintype.card F : ℝ))) 9 ≤ 3 * L ∧
      (d = 7 ∨ d = 8) ∧
      IsLRCWithDisjointRepairGroups
        (constructionParityMatrix u₁ u₂).checkedBy (3 * L) (2 * L - 4) d 2 ∧
      ((2 * L - 4 : ℕ) : ℤ) =
        ((2 * (3 * L) / (2 + 1) : ℕ) : ℤ) -
          ⌈Real.logb (Fintype.card F : ℝ)
            ((Fintype.card F : ℝ) +
              ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) *
                (((2 : ℝ) / 2) * ((3 * L : ℕ) : ℝ) - (2 : ℝ)))⌉ ∧
      (Fintype.card F + 4 < 3 * L →
        d = 7 ∧
          IsAlmostOptimalLRC
            (constructionParityMatrix u₁ u₂).checkedBy (3 * L) (2 * L - 4) 7 2 ∧
          ∀ {ι' : Type*} [Fintype ι'] (C' : LinearCode F ι') {d' : ℕ},
            IsLRCWithParameters C' (3 * L) (2 * L - 4) d' 2 → d' ≤ 7) := by
  obtain ⟨s, hs, _, _⟩ := exists_spreadTrimExecution F
  obtain ⟨hL_max, hn_max, d, hd, hC, heq3, hopt⟩ := spreadTrimExecution_code_properties hs hq
  exact ⟨s.step, s.u₁, s.u₂, d, hL_max, hn_max, hd, hC, heq3, hopt⟩

end Papers.arxiv_2207_02994
