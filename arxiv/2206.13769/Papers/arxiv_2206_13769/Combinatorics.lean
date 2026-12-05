module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nate Harman, Christopher Ryba, "A
   Tensor-Cube Version of the Saxl Conjecture", arXiv:2206.13769,
   https://arxiv.org/abs/2206.13769, DOI: https://doi.org/10.5802/alco.267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.RepresentationTheory.Symmetric.InternalProduct
public import PaperLib.RepresentationTheory.SymmetricGroup.DistinctPartKronecker

import PaperLib.Combinatorics.Young.DominanceKostka
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.CharacterTable.SimpleModuleCount
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# Combinatorial Proof of the Tensor-Cube Version of the Saxl Conjecture

This module formalizes Section 1 (setup and first proof of Theorem 1) and Section 2 (Lemma 2,
Definition 3, Example 4, Theorem 5 with the `(10, 6, 4, 1)` illustration, Corollary 6, and the
first proof of Theorem 1) of Nate Harman and Christopher Ryba, *"A Tensor-Cube Version of the
Saxl Conjecture"* (`arXiv:2206.13769`, Algebraic Combinatorics 2023, DOI `10.5802/alco.267`),
unconditionally under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2206_13769`:

* Staircase partitions and dominance by `(1^N)`:
  `staircasePartition`, `staircasePartition_parts`, `staircasePartition_parts_nodup`,
  `sort_parts_staircasePartition`, `rowLen_ofPartition_staircasePartition`,
  `colLen_zero_ofPartition_staircasePartition`, `colLen_ofPartition_staircasePartition`,
  `staircasePartition_isTwoCore`, `dominates_ones`.
* Lemma 2 (Luo–Sellke Appendix B / Ikenmeyer) and permutation-module splitting:
  `lemma_luoSellke_kronecker_pos`, `lemma_luoSellke_rat`, `lemma_luoSellke_charZero`,
  `lemma_luoSellke_complex`, `lemma_luoSellke_fdRep_charZero`,
  `exists_injective_permutationModule_tprod_specht_rat`,
  `exists_injective_permutationModule_tprod_specht_charZero`,
  `exists_injective_permutationModule_tprod_specht_complex`.
* Definition 3 (`C(μ)`), Example 4, and the `(10, 6, 4, 1)` illustration:
  `partDiffPartition`, `partDiffPartition_def`, `partDiffPartition_parts`,
  `count_partDiffPartition_parts`, `hsymmPart_partDiffPartition`,
  `partDiffPartition_staircasePartition`, `examplePartition21`, `examplePartition21_parts`,
  `partDiffPartition_examplePartition21_parts`.
* Shifted Young-diagram chain and Theorem 5 (`M^{C(μ)} ↪ M^μ ⊗ S^μ`):
  `shiftedDiagram`, `mem_shiftedDiagram`, `rowLen_shiftedDiagram`, `colLen_shiftedDiagram`,
  `shiftedChain`, `shiftedChain_apply`, `isDiagramChain_shiftedChain`,
  `interlacedBy_shiftedChain_succ`, `chainSkewSchurPoly_shiftedChain`,
  `theorem_tensor_summand_finrank_le`, `theorem_tensor_summand_rat`,
  `theorem_tensor_summand_charZero`, `theorem_tensor_summand_complex`,
  `theorem_tensor_summand_fdRep_charZero`.
* Corollary 6 (`S^λ ↪ (S^μ)^{\otimes 3}` for distinct-part `μ` and `λ ⊵ C(μ)`):
  `corollary_general_constituents_rat`, `corollary_general_constituents_charZero`,
  `corollary_general_constituents_complex`, `corollary_general_constituents_finrank_pos`,
  `corollary_general_constituents_fdRep_charZero`.
* Theorem 1 (First Proof, combinatorial):
  `existsUnique_nonempty_iso_spechtModuleBaseChange`,
  `theorem_main_specht_rat`, `theorem_main_specht_complex`, `theorem_main_specht_charZero`,
  `theorem_main_combinatorial_rat`, `theorem_main_combinatorial_complex`,
  `theorem_main_combinatorial_charZero`, `theorem_main_combinatorial_fdRep_charZero`,
  `theorem_main_combinatorial_finrank_pos`.

## Source correspondence

`main.tex` (lines 45–141):

* Abstract & Section 1: `staircasePartition`, `theorem_main_specht_*`,
  `theorem_main_combinatorial_*`.
* Section 2, Lemma 2: `lemma_luoSellke_*`,
  `exists_injective_permutationModule_tprod_specht_*`.
* Section 2, Definition 3: `partDiffPartition`, `partDiffPartition_parts`,
  `count_partDiffPartition_parts`, `hsymmPart_partDiffPartition`.
* Section 2, Example 4: `partDiffPartition_staircasePartition`.
* Section 2, Theorem 5 & `(10, 6, 4, 1)` example:
  `examplePartition21`, `partDiffPartition_examplePartition21_parts`, `shiftedDiagram`,
  `shiftedChain`, `isDiagramChain_shiftedChain`, `interlacedBy_shiftedChain_succ`,
  `chainSkewSchurPoly_shiftedChain`, `theorem_tensor_summand_*`.
* Section 2, Corollary 6:
  `corollary_general_constituents_*`.
* Section 2, First Proof of Theorem 1: `dominates_ones`, `theorem_main_specht_*`,
  `theorem_main_combinatorial_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_13769

open CategoryTheory
open scoped BigOperators MonoidalCategory MonoidAlgebra TensorProduct

/-! ### 1. Staircase Partitions and Dominance by `(1^N)` -/

section Staircase

private theorem sum_Icc_one (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, i = (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Nat.choose_succ_succ (n + 1) 1,
      Nat.choose_one_right, add_comm]

/-- The staircase partition `ρ_n = (n, n - 1, …, 1)` of size `N = (n + 1).choose 2`. -/
def staircasePartition (n : ℕ) : Nat.Partition ((n + 1).choose 2) where
  parts := (Finset.Icc 1 n).val
  parts_pos hi := by
    have hmem : _ ∈ Finset.Icc 1 n := Finset.mem_val.mp hi
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hmem).1
  parts_sum := by
    rw [← Multiset.map_id (Finset.Icc 1 n).val]
    exact sum_Icc_one n

/-- The parts of `staircasePartition n` are `{1, 2, …, n}`. -/
@[simp]
theorem staircasePartition_parts (n : ℕ) :
    (staircasePartition n).parts = (Finset.Icc 1 n).val := (rfl)

/-- The staircase partition `ρ_n` has pairwise distinct parts. -/
theorem staircasePartition_parts_nodup (n : ℕ) :
    (staircasePartition n).parts.Nodup :=
  (Finset.Icc 1 n).nodup

/-- Sorting the parts of `staircasePartition n` in decreasing order yields `[n, n - 1, …, 1]`. -/
theorem sort_parts_staircasePartition (n : ℕ) :
    (staircasePartition n).parts.sort (· ≥ ·) = (List.range n).map (fun i ↦ n - i) := by
  let L : List ℕ := (List.range n).map (fun i ↦ n - i)
  have hL_nodup : L.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj hij ↦ ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    omega
  have hL_coe : (L : Multiset ℕ) = (staircasePartition n).parts := by
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hL_nodup)
      (staircasePartition_parts_nodup n)).mpr fun x ↦ ?_
    simp only [L, Multiset.mem_coe, List.mem_map, List.mem_range, staircasePartition_parts,
      Finset.mem_val, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi, hix⟩ ↦ by omega, fun ⟨hx1, hxn⟩ ↦ ⟨n - x, by omega, by omega⟩⟩
  have hL_pw : L.Pairwise (· ≥ ·) := by
    refine List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {i j} hij ↦ ?_)
    omega
  have hperm : ((staircasePartition n).parts.sort (· ≥ ·)).Perm L :=
    Multiset.coe_eq_coe.mp ((Multiset.sort_eq (staircasePartition n).parts (· ≥ ·)).trans
      hL_coe.symm)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort (staircasePartition n).parts (· ≥ ·)) hL_pw

/-- Row `i` of the staircase Young diagram `ofPartition ρ_n` has length `n - i`. -/
theorem rowLen_ofPartition_staircasePartition (n i : ℕ) :
    (YoungDiagram.ofPartition (staircasePartition n)).rowLen i = n - i := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_staircasePartition]
  by_cases hi : i < n
  · have hlt : i < ((List.range n).map (fun k ↦ n - k)).length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hlt]
    simp
  · have hge : ((List.range n).map (fun k ↦ n - k)).length ≤ i := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_default _ _ hge]
    omega

/-- The staircase Young diagram `ofPartition ρ_n` has `n` rows. -/
theorem colLen_zero_ofPartition_staircasePartition (n : ℕ) :
    (YoungDiagram.ofPartition (staircasePartition n)).colLen 0 = n := by
  rw [YoungDiagram.colLen_zero_ofPartition, staircasePartition_parts]
  change (Finset.Icc 1 n).card = n
  simp

/-- Column `j` of the staircase Young diagram `ofPartition ρ_n` has length `n - j`. -/
theorem colLen_ofPartition_staircasePartition (n j : ℕ) :
    (YoungDiagram.ofPartition (staircasePartition n)).colLen j = n - j := by
  rw [YoungDiagram.colLen_ofPartition, staircasePartition_parts]
  have hfilter : ((Finset.Icc 1 n).val.filter (j < ·)).card = (Finset.Icc (j + 1) n).card := by
    rw [← Finset.filter_val, Finset.card_val]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hfilter, Nat.card_Icc]
  omega

/-- Every staircase partition `ρ_n` is a `2`-core: every cell `(i, j)` of `ρ_n` has odd hook
length `2 * (n - i - j - 1) + 1`. -/
theorem staircasePartition_isTwoCore (n : ℕ) : (staircasePartition n).IsCore 2 := by
  rw [Nat.Partition.isCore_iff, YoungDiagram.isCore_iff]
  rintro ⟨i, j⟩ hmem
  have hij : j < n - i := by
    rw [← rowLen_ofPartition_staircasePartition n i]
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_ofPartition_staircasePartition, colLen_ofPartition_staircasePartition]
  omega

/-- Every partition `lam` of `N` dominates `(1^N)` in the dominance partial order. -/
theorem dominates_ones {N : ℕ} (lam : Nat.Partition N) :
    lam.Dominates (TauCeti.Nat.Partition.ones N) := by
  rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
  intro k
  by_cases hk : k ≤ (YoungDiagram.ofPartition lam).colLen 0
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_col : i < (YoungDiagram.ofPartition lam).colLen 0 :=
      (Finset.mem_range.mp hi).trans_le hk
    have hpos : 0 < (YoungDiagram.ofPartition lam).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi_col)
    have hle1 := YoungDiagram.rowLen_ofPartition_ones_le_one N i
    omega
  · have hge : (YoungDiagram.ofPartition lam).colLen 0 ≤ k := Nat.le_of_not_le hk
    rw [← YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam) hge,
      YoungDiagram.card_ofPartition]
    calc
      ∑ i ∈ Finset.range k,
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones N)).rowLen i
        ≤ ∑ i ∈ Finset.range
            (max k ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones N)).colLen 0)),
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones N)).rowLen i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
      _ = (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones N)).card :=
          (YoungDiagram.card_eq_sum_range_rowLen _ (le_max_right _ _)).symm
      _ = N := YoungDiagram.card_ofPartition _

end Staircase

/-! ### 2. Lemma 2 (Luo–Sellke / Ikenmeyer) and Permutation-Module Embeddings -/

section RepresentationHelpers

private noncomputable def tprodIntertwiningMap {k G V₁ V₂ W₁ W₂ : Type*}
    [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (f : Representation.IntertwiningMap ρ₁ σ₁)
    (g : Representation.IntertwiningMap ρ₂ σ₂) :
    Representation.IntertwiningMap (Representation.tprod ρ₁ ρ₂) (Representation.tprod σ₁ σ₂) where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  isIntertwining' γ := by
    apply TensorProduct.ext'
    intro v₁ v₂
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (f.isIntertwining' γ) v₁)
      (LinearMap.congr_fun (g.isIntertwining' γ) v₂)

private theorem tprodIntertwiningMap_injective_of_left {K G V₁ V₂ W : Type*}
    [Field K] [Monoid G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W] [Module K W]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    {σ : Representation K G W}
    (f : Representation.IntertwiningMap ρ₁ ρ₂) (hf : Function.Injective f) :
    Function.Injective (tprodIntertwiningMap f (Representation.IntertwiningMap.id σ)) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have hcomp : ∀ z : V₁ ⊗[K] W,
      TensorProduct.map r (LinearMap.id : W →ₗ[K] W)
        (tprodIntertwiningMap f (Representation.IntertwiningMap.id σ) z) = z := fun z ↦
    TensorProduct.inductionOn (motive := fun z ↦
        TensorProduct.map r (LinearMap.id : W →ₗ[K] W)
          (tprodIntertwiningMap f (Representation.IntertwiningMap.id σ) z) = z) z
      (fun v w ↦ by
        have hrv : r (f.toLinearMap v) = v := LinearMap.congr_fun hr v
        change TensorProduct.map r LinearMap.id (f.toLinearMap v ⊗ₜ[K] w) = v ⊗ₜ[K] w
        rw [TensorProduct.map_tmul, LinearMap.id_apply, hrv])
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
  simpa only [hcomp] using congrArg (TensorProduct.map r (LinearMap.id : W →ₗ[K] W)) hxy

private noncomputable def baseChangeTprodEquiv {K L G V W : Type*}
    [CommRing K] [CommRing L] [Algebra K L] [Monoid G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Representation.Equiv
      (Representation.baseChange L (Representation.tprod ρ σ))
      (Representation.tprod (Representation.baseChange L ρ) (Representation.baseChange L σ)) :=
  Representation.Equiv.mk (TensorProduct.AlgebraTensorModule.distribBaseChange K L V W) fun g ↦ by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      induction x using TensorProduct.inductionOn with
      | tmul p q =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.baseChange_apply,
          Representation.tprod_apply, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
      | add p q hp hq =>
        simp only [TensorProduct.tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢; rw [hx, hy]

private theorem baseChange_intertwiningMap_injective {K L G V W : Type*}
    [Field K] [CommRing L] [Algebra K L] [Monoid G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Injective (f.baseChange L) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr hf)
  intro x y hxy
  have hcomp : ∀ z, (r.baseChange L) ((f.baseChange L) z) = z := fun z ↦
    TensorProduct.inductionOn (motive := fun z ↦ (r.baseChange L) ((f.baseChange L) z) = z) z
      (fun a v ↦ by
        have hrv : r (f v) = v := LinearMap.congr_fun hr v
        rw [Representation.IntertwiningMap.baseChange_tmul, LinearMap.baseChange_tmul, hrv])
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
  simpa only [hcomp] using congrArg (r.baseChange L) hxy

private noncomputable def fdRepHomOfIntertwiningMap {K : Type*} [CommRing K] {G : Type*} [Monoid G]
    {X Y : FDRep K G} (f : Representation.IntertwiningMap X.ρ Y.ρ) : X ⟶ Y :=
  let φ : (forget₂ (FDRep K G) (Rep K G)).obj X ⟶ (forget₂ (FDRep K G) (Rep K G)).obj Y :=
    Rep.ofHom f
  FDRep.forget₂HomLinearEquiv X Y φ

private theorem mono_fdRepHomOfIntertwiningMap {K : Type*} [CommRing K] {G : Type*} [Monoid G]
    {X Y : FDRep K G} {f : Representation.IntertwiningMap X.ρ Y.ρ} (hf : Function.Injective f) :
    Mono (fdRepHomOfIntertwiningMap f) := by
  let φ : (forget₂ (FDRep K G) (Rep K G)).obj X ⟶ (forget₂ (FDRep K G) (Rep K G)).obj Y :=
    Rep.ofHom f
  have hmap : (forget₂ (FDRep K G) (Rep K G)).map (fdRepHomOfIntertwiningMap f) = φ :=
    FDRep.forget₂_map_forget₂HomLinearEquiv X Y φ
  have hmono : Mono ((forget₂ (FDRep K G) (Rep K G)).map (fdRepHomOfIntertwiningMap f)) := by
    rw [hmap, Rep.mono_iff_injective]
    exact hf
  exact (forget₂ (FDRep K G) (Rep K G)).mono_of_mono_map hmono

end RepresentationHelpers

section Lemma2

/-- **Lemma 2 (Luo–Sellke, Appendix B / Ikenmeyer), Kronecker-coefficient form**: if `μ` has
distinct parts and `ν` dominates `μ`, then the Kronecker coefficient `g_{μ, μ, ν}` is strictly
positive. -/
theorem lemma_luoSellke_kronecker_pos {N : ℕ} {μ ν : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    0 < TauCeti.spechtKroneckerCoeff μ μ ν :=
  RepresentationTheory.SymmetricGroup.spechtKroneckerCoeff_self_pos_of_nodup hμ hdom

/-- **Lemma 2 (Luo–Sellke, Appendix B / Ikenmeyer), rational form**: if `μ` has distinct parts
and `ν` dominates `μ`, then `S^ν` embeds `S_N`-equivariantly into `S^μ ⊗_ℚ S^μ`. -/
theorem lemma_luoSellke_rat {N : ℕ} {μ ν : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
        (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ),
      Function.Injective f :=
  RepresentationTheory.SymmetricGroup.exists_injective_spechtModule_tprod_self_of_nodup hμ hdom

/-- **Lemma 2 (Luo–Sellke, Appendix B / Ikenmeyer), characteristic-zero form**: over any field `K`
of characteristic zero, if `μ` has distinct parts and `ν` dominates `μ`, then `S_K^ν` embeds
`S_N`-equivariantly into `S_K^μ ⊗_K S_K^μ`. -/
theorem lemma_luoSellke_charZero (K : Type*) [Field K] [CharZero K] {N : ℕ} {μ ν : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K ν).ρ
        (Representation.tprod (TauCeti.spechtModuleBaseChange K μ).ρ
          (TauCeti.spechtModuleBaseChange K μ).ρ),
      Function.Injective f :=
  RepresentationTheory.SymmetricGroup.exists_injective_spechtModuleBaseChange_tprod_self_of_nodup
    K hμ hdom

/-- **Lemma 2 (Luo–Sellke, Appendix B / Ikenmeyer), complex form**: if `μ` has distinct parts and
`ν` dominates `μ`, then `S_ℂ^ν` embeds `S_N`-equivariantly into `S_ℂ^μ ⊗_ℂ S_ℂ^μ`. -/
theorem lemma_luoSellke_complex {N : ℕ} {μ ν : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleℂ ν).ρ
        (Representation.tprod (TauCeti.spechtModuleℂ μ).ρ (TauCeti.spechtModuleℂ μ).ρ),
      Function.Injective f :=
  RepresentationTheory.SymmetricGroup.exists_injective_spechtModuleℂ_tprod_self_of_nodup hμ hdom

/-- **Lemma 2 (Luo–Sellke, Appendix B / Ikenmeyer), `FDRep` monomorphism form**: over any
characteristic-zero field `K`, there is a monomorphism `S_K^ν ⟶ S_K^μ ⊗ S_K^μ` in
`FDRep K (Equiv.Perm (Fin N))`. -/
theorem lemma_luoSellke_fdRep_charZero (K : Type*) [Field K] [CharZero K] {N : ℕ}
    {μ ν : Nat.Partition N} (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : TauCeti.spechtModuleBaseChange K ν ⟶
        TauCeti.spechtModuleBaseChange K μ ⊗ TauCeti.spechtModuleBaseChange K μ,
      Mono f := by
  obtain ⟨f, hf⟩ := lemma_luoSellke_charZero K hμ hdom
  exact ⟨fdRepHomOfIntertwiningMap f, mono_fdRepHomOfIntertwiningMap hf⟩

/-- **Permutation-module embedding into the Specht tensor square over `ℚ`**: when `μ` has distinct
parts, the Young permutation module `M^μ` embeds `S_N`-equivariantly into `S^μ ⊗_ℚ S^μ`. -/
theorem exists_injective_permutationModule_tprod_specht_rat {N : ℕ} {μ : Nat.Partition N}
    (hμ : μ.parts.Nodup) :
    ∃ f : Representation.IntertwiningMap (TauCeti.permutationModuleFDRep (R := ℚ) μ).ρ
        (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ),
      Function.Injective f := by
  obtain ⟨s, _, hs⟩ :=
    RepresentationTheory.SymmetricGroup.exists_section_spechtTensorDiagMap_of_nodup hμ
  exact ⟨s, hs⟩

/-- **Permutation-module embedding into the Specht tensor square over any characteristic-zero
field `K`**: when `μ` has distinct parts, `M_K^μ` embeds `S_N`-equivariantly into
`S_K^μ ⊗_K S_K^μ`. -/
theorem exists_injective_permutationModule_tprod_specht_charZero
    (K : Type*) [Field K] [CharZero K] {N : ℕ} {μ : Nat.Partition N} (hμ : μ.parts.Nodup) :
    ∃ f : Representation.IntertwiningMap (TauCeti.permutationModuleFDRep (R := K) μ).ρ
        (Representation.tprod (TauCeti.spechtModuleBaseChange K μ).ρ
          (TauCeti.spechtModuleBaseChange K μ).ρ),
      Function.Injective f := by
  rw [TauCeti.spechtModuleBaseChange_def]
  obtain ⟨s, hs⟩ := exists_injective_permutationModule_tprod_specht_rat hμ
  let ePerm := TauCeti.baseChangeOfMulActionEquiv ℚ K (Equiv.Perm (Fin N))
    (Equiv.Perm (Fin N) ⧸ TauCeti.youngSubgroup μ)
  let eTprod := baseChangeTprodEquiv (L := K)
    (TauCeti.spechtModule (R := ℚ) μ).ρ (TauCeti.spechtModule (R := ℚ) μ).ρ
  let sK : Representation.IntertwiningMap (TauCeti.permutationModuleFDRep (R := K) μ).ρ
      (Representation.tprod
        (FDRep.of (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ)).ρ
        (FDRep.of (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ)).ρ) :=
    (eTprod.toIntertwiningMap.comp (s.baseChange K)).comp ePerm.symm.toIntertwiningMap
  refine ⟨sK, fun x y hxy ↦ ?_⟩
  exact ePerm.symm.toLinearEquiv.injective
    (baseChange_intertwiningMap_injective s hs (eTprod.toLinearEquiv.injective hxy))

/-- **Permutation-module embedding into the Specht tensor square over `ℂ`**: when `μ` has distinct
parts, `M_ℂ^μ` embeds `S_N`-equivariantly into `S_ℂ^μ ⊗_ℂ S_ℂ^μ`. -/
theorem exists_injective_permutationModule_tprod_specht_complex {N : ℕ} {μ : Nat.Partition N}
    (hμ : μ.parts.Nodup) :
    ∃ f : Representation.IntertwiningMap (TauCeti.permutationModuleFDRep (R := ℂ) μ).ρ
        (Representation.tprod (TauCeti.spechtModuleℂ μ).ρ (TauCeti.spechtModuleℂ μ).ρ),
      Function.Injective f := by
  have h := exists_injective_permutationModule_tprod_specht_charZero ℂ hμ
  rw [TauCeti.spechtModuleBaseChange_def] at h
  rw [TauCeti.spechtModuleℂ_def]
  exact h

end Lemma2

/-! ### 3. Definition 3 (`C(μ)`), Example 4, and the `(10, 6, 4, 1)` Illustration -/

section PartDiffPartition

private theorem sum_succ_mul_sub_antitone (a : ℕ → ℕ) (hanti : Antitone a) (r : ℕ) :
    (∑ j ∈ Finset.range r, (j + 1) * (a j - a (j + 1))) + r * a r =
      ∑ j ∈ Finset.range r, a j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hle : a (r + 1) ≤ a r := hanti (Nat.le_succ r)
    have hstep : (r + 1) * (a r - a (r + 1)) + (r + 1) * a (r + 1) = r * a r + a r := by
      rw [← mul_add, Nat.sub_add_cancel hle, add_mul, one_mul]
    omega

private theorem multiset_sum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

private theorem multiset_count_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) (m : ℕ) :
    Multiset.count m (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.count m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]

private theorem multiset_prod_map_finset_sum {ι M : Type*} [CommMonoid M]
    (s : Finset ι) (f : ι → Multiset ℕ) (g : ℕ → M) :
    ((∑ i ∈ s, f i).map g).prod = ∏ i ∈ s, ((f i).map g).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]

private theorem multiset_prod_map_hsymm_filter_pos {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (ms : Multiset ℕ) :
    ((ms.filter (0 < ·)).map (MvPolynomial.hsymm σ R)).prod =
      (ms.map (MvPolynomial.hsymm σ R)).prod := by
  have hzero : ((ms.filter fun k ↦ ¬ 0 < k).map (MvPolynomial.hsymm σ R)).prod = 1 :=
    Multiset.prod_eq_one fun _ hp ↦ by
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hp
      rw [Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hk).2, MvPolynomial.hsymm_zero]
  conv_rhs =>
    rw [← Multiset.filter_add_not (0 < ·) ms, Multiset.map_add, Multiset.prod_add, hzero, mul_one]

/-- **Definition 3 (`C(μ)`)**: given a partition `μ` of `N`, `partDiffPartition μ` is the partition
of `N` obtained by adding `i = j + 1` parts of size `μ_i - μ_{i+1}` for each `i ≥ 1` (omitting
zeros). -/
def partDiffPartition {N : ℕ} (μ : Nat.Partition N) : Nat.Partition N where
  parts :=
    ((Finset.range ((YoungDiagram.ofPartition μ).colLen 0)).sum fun j ↦
      Multiset.replicate (j + 1)
        ((YoungDiagram.ofPartition μ).rowLen j -
          (YoungDiagram.ofPartition μ).rowLen (j + 1))).filter (0 < ·)
  parts_pos hi := (Multiset.mem_filter.mp hi).2
  parts_sum := by
    let D := YoungDiagram.ofPartition μ
    let ms : Multiset ℕ :=
      (Finset.range (D.colLen 0)).sum fun j ↦
        Multiset.replicate (j + 1) (D.rowLen j - D.rowLen (j + 1))
    have hzero : (ms.filter fun k ↦ ¬ 0 < k).sum = 0 :=
      Multiset.sum_eq_zero fun _ hk ↦ Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hk).2
    have hfilt : (ms.filter (0 < ·)).sum = ms.sum := by
      have htot := congrArg Multiset.sum (Multiset.filter_add_not (0 < ·) ms)
      rw [Multiset.sum_add, hzero, add_zero] at htot
      exact htot
    have hms : ms.sum =
        ∑ j ∈ Finset.range (D.colLen 0), (j + 1) * (D.rowLen j - D.rowLen (j + 1)) := by
      rw [multiset_sum_finset_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Multiset.sum_replicate, smul_eq_mul]
    have htel := sum_succ_mul_sub_antitone D.rowLen D.rowLen_anti (D.colLen 0)
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl, mul_zero, add_zero,
      ← YoungDiagram.card_eq_sum_range_rowLen D le_rfl, YoungDiagram.card_ofPartition] at htel
    exact hfilt.trans (hms.trans htel)

/-- The multiset of parts of `partDiffPartition μ`. -/
@[simp]
theorem partDiffPartition_parts {N : ℕ} (μ : Nat.Partition N) :
    (partDiffPartition μ).parts =
      ((Finset.range ((YoungDiagram.ofPartition μ).colLen 0)).sum fun j ↦
        Multiset.replicate (j + 1)
          ((YoungDiagram.ofPartition μ).rowLen j -
            (YoungDiagram.ofPartition μ).rowLen (j + 1))).filter (0 < ·) := (rfl)

/-- Unfolding identity for `partDiffPartition`. -/
theorem partDiffPartition_def {N : ℕ} (μ : Nat.Partition N) :
    partDiffPartition μ =
      ⟨((Finset.range ((YoungDiagram.ofPartition μ).colLen 0)).sum fun j ↦
          Multiset.replicate (j + 1)
            ((YoungDiagram.ofPartition μ).rowLen j -
              (YoungDiagram.ofPartition μ).rowLen (j + 1))).filter (0 < ·),
        fun hi ↦ (Multiset.mem_filter.mp hi).2,
        by rw [← partDiffPartition_parts]; exact (partDiffPartition μ).parts_sum⟩ :=
  Nat.Partition.ext (partDiffPartition_parts μ)

/-- Exact multiplicity of any positive part `m` in `partDiffPartition μ`. -/
theorem count_partDiffPartition_parts {N : ℕ} (μ : Nat.Partition N) {m : ℕ} (hm : 0 < m) :
    Multiset.count m (partDiffPartition μ).parts =
      ∑ j ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0),
        if (YoungDiagram.ofPartition μ).rowLen j -
            (YoungDiagram.ofPartition μ).rowLen (j + 1) = m then
          j + 1
        else 0 := by
  rw [partDiffPartition_parts, Multiset.count_filter_of_pos hm, multiset_count_finset_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Multiset.count_replicate _ _ _

private theorem prod_range_pow_succ_eq_double_prod {M : Type*} [CommMonoid M]
    (r : ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.range r, f j ^ (j + 1) =
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range (r - i), f (j + i) := by
  have hlhs :
      (∏ j ∈ Finset.range r, f j ^ (j + 1)) =
        ∏ p ∈ (Finset.range r).sigma (fun j ↦ Finset.range (j + 1)), f p.1 := by
    rw [Finset.prod_sigma]
    exact Finset.prod_congr rfl fun j _ ↦ by
      dsimp only
      rw [Finset.prod_const, Finset.card_range]
  have hrhs :
      (∏ i ∈ Finset.range r, ∏ j ∈ Finset.range (r - i), f (j + i)) =
        ∏ q ∈ (Finset.range r).sigma (fun i ↦ Finset.range (r - i)), f (q.2 + q.1) := by
    rw [Finset.prod_sigma]
  rw [hlhs, hrhs]
  refine Finset.prod_nbij (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨j₁, i₁⟩ hp₁ ⟨j₂, i₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hi : i₁ = i₂ := congrArg Sigma.fst heq
    subst hi
    have hj : j₁ - i₁ = j₂ - i₁ := by
      simpa using congrArg Sigma.snd heq
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨j + i, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · intro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact congrArg f (by dsimp only; omega)

/-- Complete homogeneous symmetric polynomial factorization of `h_{C(μ)}`:
`h_{C(μ)} = ∏_{i < r} ∏_{j < r - i} h_{μ_{j+i} - μ_{j+i+1}}`, where `r = (ofPartition μ).colLen 0`.
-/
theorem hsymmPart_partDiffPartition (d : ℕ) (R : Type*) [CommSemiring R]
    {N : ℕ} (μ : Nat.Partition N) :
    MvPolynomial.hsymmPart (Fin d) R (partDiffPartition μ) =
      ∏ i ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0),
        ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0 - i),
          MvPolynomial.hsymm (Fin d) R
            ((YoungDiagram.ofPartition μ).rowLen (j + i) -
              (YoungDiagram.ofPartition μ).rowLen (j + i + 1)) := by
  rw [MvPolynomial.hsymmPart, partDiffPartition_parts, multiset_prod_map_hsymm_filter_pos,
    multiset_prod_map_finset_sum]
  have hpow :
      (∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0),
          ((Multiset.replicate (j + 1)
            ((YoungDiagram.ofPartition μ).rowLen j -
              (YoungDiagram.ofPartition μ).rowLen (j + 1))).map
            (MvPolynomial.hsymm (Fin d) R)).prod) =
        ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0),
          (MvPolynomial.hsymm (Fin d) R
            ((YoungDiagram.ofPartition μ).rowLen j -
              (YoungDiagram.ofPartition μ).rowLen (j + 1))) ^ (j + 1) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [Multiset.map_replicate, Multiset.prod_replicate]
  rw [hpow]
  exact prod_range_pow_succ_eq_double_prod ((YoungDiagram.ofPartition μ).colLen 0)
    (fun k ↦ MvPolynomial.hsymm (Fin d) R
      ((YoungDiagram.ofPartition μ).rowLen k - (YoungDiagram.ofPartition μ).rowLen (k + 1)))

/-- **Example 4**: for the staircase partition `ρ_n`, every
consecutive part difference is `1`, so `C(ρ_n) = (1^N)` where `N = (n + 1).choose 2`. -/
theorem partDiffPartition_staircasePartition (n : ℕ) :
    partDiffPartition (staircasePartition n) = TauCeti.Nat.Partition.ones ((n + 1).choose 2) := by
  ext
  rw [partDiffPartition_parts, TauCeti.Nat.Partition.ones_parts,
    colLen_zero_ofPartition_staircasePartition]
  have hsum :
      ((Finset.range n).sum fun j ↦
          Multiset.replicate (j + 1)
            ((YoungDiagram.ofPartition (staircasePartition n)).rowLen j -
              (YoungDiagram.ofPartition (staircasePartition n)).rowLen (j + 1))) =
        Multiset.replicate ((n + 1).choose 2) 1 := by
    have hdiff :
        ((Finset.range n).sum fun j ↦
            Multiset.replicate (j + 1)
              ((YoungDiagram.ofPartition (staircasePartition n)).rowLen j -
                (YoungDiagram.ofPartition (staircasePartition n)).rowLen (j + 1))) =
          (Finset.range n).sum fun j ↦ Multiset.replicate (j + 1) 1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [rowLen_ofPartition_staircasePartition, rowLen_ofPartition_staircasePartition]
      congr 1; omega
    rw [hdiff]
    have hrep : ∀ m : ℕ,
        ((Finset.range m).sum fun j ↦ Multiset.replicate (j + 1) 1) =
          Multiset.replicate ((m + 1).choose 2) 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, ← Multiset.replicate_add,
          Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]
    exact hrep n
  rw [hsum, Multiset.filter_eq_self.mpr]
  intro x hx
  rw [Multiset.eq_of_mem_replicate hx]
  exact Nat.zero_lt_one

/-- The explicit example partition `μ = (10, 6, 4, 1) ⊢ 21` from the proof of Theorem 5. -/
def examplePartition21 : Nat.Partition 21 where
  parts := ({10, 6, 4, 1} : Multiset ℕ)
  parts_pos := by decide
  parts_sum := by decide

/-- The parts of `examplePartition21` are `{10, 6, 4, 1}`. -/
@[simp]
theorem examplePartition21_parts :
    examplePartition21.parts = ({10, 6, 4, 1} : Multiset ℕ) := (rfl)

/-- In the `(10, 6, 4, 1)` example from the proof of Theorem 5, `C(10, 6, 4, 1)` consists of one
`4`, two `2`s, three `3`s, and four `1`s, i.e., `{4, 3, 3, 3, 2, 2, 1, 1, 1, 1}`. -/
theorem partDiffPartition_examplePartition21_parts :
    (partDiffPartition examplePartition21).parts =
      ({4, 3, 3, 3, 2, 2, 1, 1, 1, 1} : Multiset ℕ) := by
  have hsort : examplePartition21.parts.sort (· ≥ ·) = [10, 6, 4, 1] := by
    have hperm : (examplePartition21.parts.sort (· ≥ ·)).Perm [10, 6, 4, 1] :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq examplePartition21.parts (· ≥ ·))
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (Multiset.pairwise_sort examplePartition21.parts (· ≥ ·)) (by decide)
  have hcol : (YoungDiagram.ofPartition examplePartition21).colLen 0 = 4 := by
    rw [YoungDiagram.colLen_zero_ofPartition, examplePartition21_parts]; decide
  have hrow : ∀ i, (YoungDiagram.ofPartition examplePartition21).rowLen i =
      ([10, 6, 4, 1] : List ℕ).getD i 0 := fun i ↦ by
    rw [YoungDiagram.rowLen_ofPartition, hsort]
  rw [partDiffPartition_parts, hcol]
  simp only [hrow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  decide

end PartDiffPartition

/-! ### 4. Shifted Young-Diagram Chain and Theorem 5 (`M^{C(μ)} ↪ M^μ ⊗ S^μ`) -/

section Theorem5

/-- The Young diagram obtained from `D` by deleting its first `k` rows, so that
`(r, c) ∈ shiftedDiagram D k ↔ (r + k, c) ∈ D`. -/
def shiftedDiagram (D : YoungDiagram) (k : ℕ) : YoungDiagram where
  cells := (D.cells.filter fun c ↦ k ≤ c.1).image fun c ↦ (c.1 - k, c.2)
  isLowerSet := by
    rintro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      YoungDiagram.mem_cells] at hmem ⊢
    obtain ⟨⟨a, b⟩, ⟨hab, hka⟩, hsub⟩ := hmem
    have hr₂ : r₂ = a - k := (Prod.mk.inj hsub).1.symm
    have hc₂ : c₂ = b := (Prod.mk.inj hsub).2.symm
    have hmem2 : (r₂ + k, c₂) ∈ D := by
      have : r₂ + k = a := by omega
      rw [this, hc₂]; exact hab
    have hmem1 : (r₁ + k, c₁) ∈ D :=
      D.up_left_mem (Nat.add_le_add_right hle.1 k) hle.2 hmem2
    exact ⟨(r₁ + k, c₁), ⟨hmem1, Nat.le_add_left k r₁⟩, by simp⟩

/-- Cell membership in `shiftedDiagram D k`. -/
@[simp]
theorem mem_shiftedDiagram {D : YoungDiagram} {k r c : ℕ} :
    (r, c) ∈ shiftedDiagram D k ↔ (r + k, c) ∈ D := by
  change (r, c) ∈ (D.cells.filter fun p ↦ k ≤ p.1).image (fun p ↦ (p.1 - k, p.2)) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, hka⟩, hsub⟩
    have hr : a - k = r := (Prod.mk.inj hsub).1
    have hc : b = c := (Prod.mk.inj hsub).2
    have ha : r + k = a := by omega
    rw [ha, ← hc]; exact hab
  · intro h
    exact ⟨(r + k, c), ⟨h, Nat.le_add_left k r⟩, by simp⟩

/-- Row `r` of `shiftedDiagram D k` is row `r + k` of `D`. -/
@[simp]
theorem rowLen_shiftedDiagram (D : YoungDiagram) (k r : ℕ) :
    (shiftedDiagram D k).rowLen r = D.rowLen (r + k) := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hpos : D.rowLen (r + k) < (shiftedDiagram D k).rowLen r := Nat.lt_of_not_le hlt
    have hmem : (r + k, D.rowLen (r + k)) ∈ D :=
      mem_shiftedDiagram.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
  · by_contra hlt
    have hpos : (shiftedDiagram D k).rowLen r < D.rowLen (r + k) := Nat.lt_of_not_le hlt
    have hmem : (r, (shiftedDiagram D k).rowLen r) ∈ shiftedDiagram D k :=
      mem_shiftedDiagram.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp hmem)

/-- Column `c` of `shiftedDiagram D k` has length `D.colLen c - k`. -/
@[simp]
theorem colLen_shiftedDiagram (D : YoungDiagram) (k c : ℕ) :
    (shiftedDiagram D k).colLen c = D.colLen c - k := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hpos : D.colLen c - k < (shiftedDiagram D k).colLen c := Nat.lt_of_not_le hlt
    have hmem : (D.colLen c - k + k, c) ∈ D :=
      mem_shiftedDiagram.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos)
    have := YoungDiagram.mem_iff_lt_colLen.mp hmem
    omega
  · by_contra hlt
    have hpos : (shiftedDiagram D k).colLen c < D.colLen c - k := Nat.lt_of_not_le hlt
    have hmem : ((shiftedDiagram D k).colLen c, c) ∈ shiftedDiagram D k :=
      mem_shiftedDiagram.mpr (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp hmem)

private theorem shiftedDiagram_zero (D : YoungDiagram) : shiftedDiagram D 0 = D := by
  ext ⟨r, c⟩
  simp

private theorem shiftedDiagram_eq_bot_of_le (D : YoungDiagram) {k : ℕ} (hk : D.colLen 0 ≤ k) :
    shiftedDiagram D k = ⊥ := by
  ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, mem_shiftedDiagram, YoungDiagram.cells_bot,
    Finset.notMem_empty, iff_false]
  intro hmem
  have hlt := YoungDiagram.lt_colLen_zero_of_mem hmem
  omega

private theorem shiftedDiagram_succ_le (D : YoungDiagram) (k : ℕ) :
    shiftedDiagram D (k + 1) ≤ shiftedDiagram D k := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro r
  rw [rowLen_shiftedDiagram, rowLen_shiftedDiagram]
  exact D.rowLen_anti _ _ (by omega)

private theorem card_shiftedDiagram_sub_succ (D : YoungDiagram) (k : ℕ) :
    (shiftedDiagram D k).card - (shiftedDiagram D (k + 1)).card = D.rowLen k := by
  have hle1 : (shiftedDiagram D k).colLen 0 ≤ D.colLen 0 := by
    rw [colLen_shiftedDiagram]; exact Nat.sub_le _ _
  have hle2 : (shiftedDiagram D (k + 1)).colLen 0 ≤ D.colLen 0 := by
    rw [colLen_shiftedDiagram]; exact Nat.sub_le _ _
  rw [YoungDiagram.card_eq_sum_range_rowLen (shiftedDiagram D k) hle1,
    YoungDiagram.card_eq_sum_range_rowLen (shiftedDiagram D (k + 1)) hle2]
  simp_rw [rowLen_shiftedDiagram]
  have hsplit1 : ∑ j ∈ Finset.range (D.colLen 0 + 1), D.rowLen (j + k) =
      (∑ j ∈ Finset.range (D.colLen 0), D.rowLen (j + k)) + D.rowLen (D.colLen 0 + k) :=
    Finset.sum_range_succ _ _
  have hsplit2 : ∑ j ∈ Finset.range (D.colLen 0 + 1), D.rowLen (j + k) =
      (∑ j ∈ Finset.range (D.colLen 0), D.rowLen (j + (k + 1))) + D.rowLen k := by
    rw [Finset.sum_range_succ' (fun j ↦ D.rowLen (j + k)) (D.colLen 0), zero_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ congrArg D.rowLen (by omega)
  have hzero : D.rowLen (D.colLen 0 + k) = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.le_add_right _ _)
  rw [hzero, add_zero] at hsplit1
  omega

/-- The shifted Young-diagram chain `λ^{(1)} ⊃ λ^{(2)} ⊃ ⋯ ⊃ ∅` from the proof of Theorem 5,
where `shiftedChain μ i` is obtained from `ofPartition μ` by removing the first `i` rows. -/
def shiftedChain {N : ℕ} (μ : Nat.Partition N) :
    Fin ((μ.parts.sort (· ≥ ·)).length + 1) → YoungDiagram :=
  fun i ↦ shiftedDiagram (YoungDiagram.ofPartition μ) i.1

/-- Evaluation of `shiftedChain μ` at index `i`. -/
@[simp]
theorem shiftedChain_apply {N : ℕ} (μ : Nat.Partition N)
    (i : Fin ((μ.parts.sort (· ≥ ·)).length + 1)) :
    shiftedChain μ i = shiftedDiagram (YoungDiagram.ofPartition μ) i.1 := (rfl)

/-- `shiftedChain μ` is a valid decreasing Young-diagram chain from `ofPartition μ` to `⊥` with
step sizes `μ.parts.sort (· ≥ ·)`. -/
theorem isDiagramChain_shiftedChain {N : ℕ} (μ : Nat.Partition N) :
    RepresentationTheory.Symmetric.IsDiagramChain
      (YoungDiagram.ofPartition μ) (μ.parts.sort (· ≥ ·)) (shiftedChain μ) := by
  rw [RepresentationTheory.Symmetric.isDiagramChain_iff]
  refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact shiftedDiagram_zero (YoungDiagram.ofPartition μ)
  · refine shiftedDiagram_eq_bot_of_le (YoungDiagram.ofPartition μ) ?_
    rw [Fin.val_last, YoungDiagram.colLen_zero_ofPartition, Multiset.length_sort]
  · exact shiftedDiagram_succ_le (YoungDiagram.ofPartition μ) i.1
  · rw [shiftedChain_apply, shiftedChain_apply, Fin.val_castSucc, Fin.val_succ,
      card_shiftedDiagram_sub_succ, YoungDiagram.rowLen_ofPartition,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

/-- Every consecutive skew shape `λ^{(i)} / λ^{(i+1)}` in `shiftedChain μ` is a horizontal strip. -/
theorem interlacedBy_shiftedChain_succ {N : ℕ} (μ : Nat.Partition N)
    (i : Fin (μ.parts.sort (· ≥ ·)).length) :
    (shiftedChain μ i.castSucc).InterlacedBy (shiftedChain μ i.succ) := by
  rw [YoungDiagram.interlacedBy_iff]
  intro r
  simp only [shiftedChain_apply, Fin.val_castSucc, Fin.val_succ, rowLen_shiftedDiagram]
  refine ⟨le_of_eq (congrArg (YoungDiagram.ofPartition μ).rowLen (by omega)),
    (YoungDiagram.ofPartition μ).rowLen_anti _ _ (by omega)⟩

/-- Along `shiftedChain μ`, the product of consecutive skew Schur polynomials equals `h_{C(μ)}`. -/
theorem chainSkewSchurPoly_shiftedChain (d : ℕ) (R : Type*) [CommSemiring R]
    {N : ℕ} (μ : Nat.Partition N) :
    RepresentationTheory.Symmetric.chainSkewSchurPoly d R (shiftedChain μ) =
      MvPolynomial.hsymmPart (Fin d) R (partDiffPartition μ) := by
  rw [RepresentationTheory.Symmetric.chainSkewSchurPoly_def, hsymmPart_partDiffPartition]
  have hlen : (μ.parts.sort (· ≥ ·)).length = (YoungDiagram.ofPartition μ).colLen 0 := by
    rw [Multiset.length_sort, YoungDiagram.colLen_zero_ofPartition]
  have hterm : ∀ i : Fin (μ.parts.sort (· ≥ ·)).length,
      TauCeti.skewSchurPoly d R (shiftedChain μ i.succ) (shiftedChain μ i.castSucc) =
        ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0 - i.1),
          MvPolynomial.hsymm (Fin d) R
            ((YoungDiagram.ofPartition μ).rowLen (j + i.1) -
              (YoungDiagram.ofPartition μ).rowLen (j + i.1 + 1)) := fun i ↦ by
    rw [RepresentationTheory.Symmetric.skewSchurPoly_eq_prod_hsymm_of_interlacedBy d R
      (interlacedBy_shiftedChain_succ μ i)]
    simp only [shiftedChain_apply, Fin.val_castSucc, Fin.val_succ, colLen_shiftedDiagram,
      rowLen_shiftedDiagram]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [show j + (i.1 + 1) = j + i.1 + 1 by omega]
  simp_rw [hterm]
  rw [Fin.prod_univ_eq_prod_range
    (fun i ↦ ∏ j ∈ Finset.range ((YoungDiagram.ofPartition μ).colLen 0 - i),
      MvPolynomial.hsymm (Fin d) R
        ((YoungDiagram.ofPartition μ).rowLen (j + i) -
          (YoungDiagram.ofPartition μ).rowLen (j + i + 1))), hlen]

/-- **Theorem 5, Specht-multiplicity form**: for any partition `μ`
of `N` and any `γ ⊢ N`, the multiplicity of `S^γ` in `M^{C(μ)}` is at most its multiplicity in
`M^μ ⊗ S^μ`. -/
theorem theorem_tensor_summand_finrank_le {N : ℕ} (μ γ : Nat.Partition N) :
    Module.finrank ℚ
        (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) γ).ρ
          (TauCeti.permutationModuleFDRep (R := ℚ) (partDiffPartition μ)).ρ) ≤
      Module.finrank ℚ
        (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) γ).ρ
          (Representation.tprod (TauCeti.permutationModuleFDRep (R := ℚ) μ).ρ
            (TauCeti.spechtModule (R := ℚ) μ).ρ)) :=
  RepresentationTheory.Symmetric.finrank_intertwiningMap_spechtModule_permutationModule_le_of_chain
    (le_refl N) μ μ (partDiffPartition μ) (isDiagramChain_shiftedChain μ)
    (chainSkewSchurPoly_shiftedChain N ℚ μ) γ

/-- **Theorem 5, rational form**: for every partition `μ` of `N`,
`M^{C(μ)}` embeds `S_N`-equivariantly into `M^μ ⊗_ℚ S^μ`. -/
theorem theorem_tensor_summand_rat {N : ℕ} (μ : Nat.Partition N) :
    ∃ f : Representation.IntertwiningMap
        (TauCeti.permutationModuleFDRep (R := ℚ) (partDiffPartition μ)).ρ
        (Representation.tprod (TauCeti.permutationModuleFDRep (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ),
      Function.Injective f :=
  RepresentationTheory.Symmetric.exists_injective_intertwiningMap_permutationModule_rat
    (le_refl N) μ μ (partDiffPartition μ) (isDiagramChain_shiftedChain μ)
    (chainSkewSchurPoly_shiftedChain N ℚ μ)

/-- **Theorem 5, characteristic-zero form**: over any field `K` of
characteristic zero, for every partition `μ` of `N`, `M_K^{C(μ)}` embeds `S_N`-equivariantly into
`M_K^μ ⊗_K S_K^μ`. -/
theorem theorem_tensor_summand_charZero (K : Type*) [Field K] [CharZero K]
    {N : ℕ} (μ : Nat.Partition N) :
    ∃ f : Representation.IntertwiningMap
        (TauCeti.permutationModuleFDRep (R := K) (partDiffPartition μ)).ρ
        (Representation.tprod (TauCeti.permutationModuleFDRep (R := K) μ).ρ
          (TauCeti.spechtModuleBaseChange K μ).ρ),
      Function.Injective f :=
  RepresentationTheory.Symmetric.exists_injective_intertwiningMap_permutationModule_charZero
    K (le_refl N) μ μ (partDiffPartition μ) (isDiagramChain_shiftedChain μ)
    (chainSkewSchurPoly_shiftedChain N ℚ μ)

/-- **Theorem 5, complex form**: for every partition `μ` of `N`,
`M_ℂ^{C(μ)}` embeds `S_N`-equivariantly into `M_ℂ^μ ⊗_ℂ S_ℂ^μ`. -/
theorem theorem_tensor_summand_complex {N : ℕ} (μ : Nat.Partition N) :
    ∃ f : Representation.IntertwiningMap
        (TauCeti.permutationModuleFDRep (R := ℂ) (partDiffPartition μ)).ρ
        (Representation.tprod (TauCeti.permutationModuleFDRep (R := ℂ) μ).ρ
          (TauCeti.spechtModuleℂ μ).ρ),
      Function.Injective f :=
  RepresentationTheory.Symmetric.exists_injective_intertwiningMap_permutationModule_complex
    (le_refl N) μ μ (partDiffPartition μ) (isDiagramChain_shiftedChain μ)
    (chainSkewSchurPoly_shiftedChain N ℚ μ)

/-- **Theorem 5, `FDRep` monomorphism form**: over any field `K` of
characteristic zero, there is a monomorphism `M_K^{C(μ)} ⟶ M_K^μ ⊗ S_K^μ` in
`FDRep K (Equiv.Perm (Fin N))`. -/
theorem theorem_tensor_summand_fdRep_charZero (K : Type*) [Field K] [CharZero K]
    {N : ℕ} (μ : Nat.Partition N) :
    ∃ f : TauCeti.permutationModuleFDRep (R := K) (partDiffPartition μ) ⟶
        TauCeti.permutationModuleFDRep (R := K) μ ⊗ TauCeti.spechtModuleBaseChange K μ,
      Mono f := by
  obtain ⟨f, hf⟩ := theorem_tensor_summand_charZero K μ
  exact ⟨fdRepHomOfIntertwiningMap f, mono_fdRepHomOfIntertwiningMap hf⟩

end Theorem5

/-! ### 5. Corollary 6 (`S^λ ↪ (S^μ)^{\otimes 3}` for Distinct-Part `μ` and `λ ⊵ C(μ)`) -/

section Corollary6

private theorem exists_injective_spechtModule_permutationModule_rat
    {N : ℕ} {lam ν : Nat.Partition N} (hdom : lam.Dominates ν) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
        (TauCeti.permutationModuleFDRep (R := ℚ) ν).ρ,
      Function.Injective f := by
  have hfin : Module.finrank ℚ
      (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
        (TauCeti.permutationModuleFDRep (R := ℚ) ν).ρ) = TauCeti.kostkaNumber lam ν :=
    Nat.cast_injective (R := ℚ) (mul_left_cancel₀ (Nat.cast_ne_zero.mpr N.factorial_ne_zero) <| by
      rw [TauCeti.factorial_mul_finrank_intertwiningMap_spechtModule]
      exact TauCeti.sum_spechtChar_mul_char_permutationModule lam ν)
  have hpos : 0 < Module.finrank ℚ
      (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
        (TauCeti.permutationModuleFDRep (R := ℚ) ν).ρ) :=
    hfin ▸ TauCeti.kostkaNumber_pos_of_dominates hdom
  have : Nontrivial (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
      (TauCeti.permutationModuleFDRep (R := ℚ) ν).ρ) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : Representation.IntertwiningMap
      (TauCeti.spechtModule (R := ℚ) lam).ρ (TauCeti.permutationModuleFDRep (R := ℚ) ν).ρ)
  exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

private theorem exists_injective_spechtModuleBaseChange_permutationModule_charZero
    (K : Type*) [Field K] [CharZero K] {N : ℕ} {lam ν : Nat.Partition N}
    (hdom : lam.Dominates ν) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K lam).ρ
        (TauCeti.permutationModuleFDRep (R := K) ν).ρ,
      Function.Injective f := by
  rw [TauCeti.spechtModuleBaseChange_def]
  obtain ⟨g, hg⟩ := exists_injective_spechtModule_permutationModule_rat hdom
  let ePerm := TauCeti.baseChangeOfMulActionEquiv ℚ K (Equiv.Perm (Fin N))
    (Equiv.Perm (Fin N) ⧸ TauCeti.youngSubgroup ν)
  let gK : Representation.IntertwiningMap
      (FDRep.of (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) lam).ρ)).ρ
      (TauCeti.permutationModuleFDRep (R := K) ν).ρ :=
    ePerm.toIntertwiningMap.comp (g.baseChange K)
  refine ⟨gK, fun x y hxy ↦ ?_⟩
  exact baseChange_intertwiningMap_injective g hg (ePerm.toLinearEquiv.injective hxy)

/-- **Corollary 6, rational form**: if `μ ⊢ N` has distinct
parts and `lam ⊢ N` dominates `C(μ)`, then `S^lam` embeds `S_N`-equivariantly into
`(S^μ ⊗_ℚ S^μ) ⊗_ℚ S^μ`. -/
theorem corollary_general_constituents_rat {N : ℕ} {μ lam : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : lam.Dominates (partDiffPartition μ)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
            (TauCeti.spechtModule (R := ℚ) μ).ρ)
          (TauCeti.spechtModule (R := ℚ) μ).ρ),
      Function.Injective f := by
  obtain ⟨f₁, hf₁⟩ := exists_injective_spechtModule_permutationModule_rat hdom
  obtain ⟨f₂, hf₂⟩ := theorem_tensor_summand_rat μ
  obtain ⟨f₃, hf₃⟩ := exists_injective_permutationModule_tprod_specht_rat hμ
  let f₃' := tprodIntertwiningMap f₃
    (Representation.IntertwiningMap.id (TauCeti.spechtModule (R := ℚ) μ).ρ)
  exact ⟨(f₃'.comp f₂).comp f₁,
    (tprodIntertwiningMap_injective_of_left f₃ hf₃).comp (hf₂.comp hf₁)⟩

/-- **Corollary 6, characteristic-zero form**: over any field
`K` of characteristic zero, if `μ ⊢ N` has distinct parts and `lam ⊢ N` dominates `C(μ)`, then
`S_K^lam` embeds `S_N`-equivariantly into `(S_K^μ ⊗_K S_K^μ) ⊗_K S_K^μ`. -/
theorem corollary_general_constituents_charZero (K : Type*) [Field K] [CharZero K]
    {N : ℕ} {μ lam : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : lam.Dominates (partDiffPartition μ)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModuleBaseChange K μ).ρ
            (TauCeti.spechtModuleBaseChange K μ).ρ)
          (TauCeti.spechtModuleBaseChange K μ).ρ),
      Function.Injective f := by
  obtain ⟨f₁, hf₁⟩ := exists_injective_spechtModuleBaseChange_permutationModule_charZero K hdom
  obtain ⟨f₂, hf₂⟩ := theorem_tensor_summand_charZero K μ
  obtain ⟨f₃, hf₃⟩ := exists_injective_permutationModule_tprod_specht_charZero K hμ
  let f₃' := tprodIntertwiningMap f₃
    (Representation.IntertwiningMap.id (TauCeti.spechtModuleBaseChange K μ).ρ)
  exact ⟨(f₃'.comp f₂).comp f₁,
    (tprodIntertwiningMap_injective_of_left f₃ hf₃).comp (hf₂.comp hf₁)⟩

/-- **Corollary 6, complex form**: if `μ ⊢ N` has distinct
parts and `lam ⊢ N` dominates `C(μ)`, then `S_ℂ^lam` embeds `S_N`-equivariantly into
`(S_ℂ^μ ⊗_ℂ S_ℂ^μ) ⊗_ℂ S_ℂ^μ`. -/
theorem corollary_general_constituents_complex {N : ℕ} {μ lam : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : lam.Dominates (partDiffPartition μ)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModuleℂ μ).ρ (TauCeti.spechtModuleℂ μ).ρ)
          (TauCeti.spechtModuleℂ μ).ρ),
      Function.Injective f := by
  have h := corollary_general_constituents_charZero ℂ hμ hdom
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def] at h
  rw [TauCeti.spechtModuleℂ_def, TauCeti.spechtModuleℂ_def]
  exact h

/-- **Corollary 6, positive-multiplicity form**: over any
characteristic-zero field `K`, if `μ ⊢ N` has distinct parts and `lam ⊢ N` dominates `C(μ)`, then
`dim_K Hom_{S_N}(S_K^lam, (S_K^μ)^{\otimes 3}) > 0`. -/
theorem corollary_general_constituents_finrank_pos (K : Type*) [Field K] [CharZero K]
    {N : ℕ} {μ lam : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : lam.Dominates (partDiffPartition μ)) :
    0 < Module.finrank K
      (Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModuleBaseChange K μ).ρ
            (TauCeti.spechtModuleBaseChange K μ).ρ)
          (TauCeti.spechtModuleBaseChange K μ).ρ)) := by
  obtain ⟨f, hf⟩ := corollary_general_constituents_charZero K hμ hdom
  have hpos : 0 < Module.finrank K (TauCeti.spechtModuleBaseChange K lam) := by
    rw [TauCeti.finrank_spechtModuleBaseChange]
    exact TauCeti.finrank_spechtModule_pos lam
  have : Nontrivial (TauCeti.spechtModuleBaseChange K lam) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : TauCeti.spechtModuleBaseChange K lam)
  have hf_ne : f ≠ 0 := fun h0 ↦ hv <| hf <| by rw [h0, map_zero]; rfl
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf_ne⟩

/-- **Corollary 6, `FDRep` monomorphism form**: over any
characteristic-zero field `K`, there is a monomorphism
`S_K^lam ⟶ (S_K^μ ⊗ S_K^μ) ⊗ S_K^μ` in `FDRep K (Equiv.Perm (Fin N))`. -/
theorem corollary_general_constituents_fdRep_charZero (K : Type*) [Field K] [CharZero K]
    {N : ℕ} {μ lam : Nat.Partition N}
    (hμ : μ.parts.Nodup) (hdom : lam.Dominates (partDiffPartition μ)) :
    ∃ f : TauCeti.spechtModuleBaseChange K lam ⟶
        (TauCeti.spechtModuleBaseChange K μ ⊗ TauCeti.spechtModuleBaseChange K μ) ⊗
          TauCeti.spechtModuleBaseChange K μ,
      Mono f := by
  obtain ⟨f, hf⟩ := corollary_general_constituents_charZero K hμ hdom
  exact ⟨fdRepHomOfIntertwiningMap f, mono_fdRepHomOfIntertwiningMap hf⟩

end Corollary6

/-! ### 6. Theorem 1 — First (Combinatorial) Proof -/

section Theorem1

private theorem finrank_intertwiningMap_spechtModuleBaseChange
    (K : Type*) [Field K] [CharZero K] {N : ℕ} (μ ν : Nat.Partition N) :
    Module.finrank K
        (Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K μ).ρ
          (TauCeti.spechtModuleBaseChange K ν).ρ) =
      if μ = ν then 1 else 0 := by
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def]
  change Module.finrank K
      (Representation.IntertwiningMap
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ)
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) ν).ρ)) = _
  rw [Representation.finrank_intertwiningMap_baseChange]
  split_ifs with h
  · subst h
    rw [(TauCeti.spechtModuleIntertwiningEndAlgEquiv μ).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  · have : IsEmpty (Representation.Equiv (TauCeti.spechtModule (R := ℚ) μ).ρ
        (TauCeti.spechtModule (R := ℚ) ν).ρ) :=
      not_nonempty_iff.mp fun hne ↦ h ((TauCeti.spechtModule_iso_iff μ ν).mp
        (TauCeti.nonempty_fdRepIso_iff.mpr hne))
    have : Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) μ).ρ :=
      TauCeti.isIrreducible_spechtModule μ
    have : Representation.IsIrreducible (TauCeti.spechtModule (R := ℚ) ν).ρ :=
      TauCeti.isIrreducible_spechtModule ν
    have : Subsingleton (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) μ).ρ
        (TauCeti.spechtModule (R := ℚ) ν).ρ) := inferInstance
    exact Module.finrank_zero_of_subsingleton

private theorem simple_spechtModuleBaseChange (K : Type*) [Field K] [CharZero K]
    {N : ℕ} (μ : Nat.Partition N) :
    Simple (TauCeti.spechtModuleBaseChange K μ) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin N)) : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hirr : Representation.IsIrreducible (TauCeti.spechtModuleBaseChange K μ).ρ :=
    Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
      (by simpa using finrank_intertwiningMap_spechtModuleBaseChange K μ μ)
  exact (FDRep.simple_iff_isIrreducible _).mpr hirr

/-- Classification of simple objects of `FDRep K (Equiv.Perm (Fin N))` over any field `K` of
characteristic zero: every simple finite-dimensional `S_N`-representation is isomorphic to
`TauCeti.spechtModuleBaseChange K lam` for a unique partition `lam` of `N`. -/
theorem existsUnique_nonempty_iso_spechtModuleBaseChange
    (K : Type*) [Field K] [CharZero K] {N : ℕ}
    (V : FDRep K (Equiv.Perm (Fin N))) [Simple V] :
    ∃! lam : Nat.Partition N, Nonempty (V ≅ TauCeti.spechtModuleBaseChange K lam) := by
  have : NeZero (Nat.card (Equiv.Perm (Fin N)) : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hiso_iff : ∀ μ ν : Nat.Partition N,
      Nonempty (TauCeti.spechtModuleBaseChange K μ ≅ TauCeti.spechtModuleBaseChange K ν) ↔ μ = ν :=
    fun μ ν ↦ ⟨fun ⟨e⟩ ↦ by
      by_contra hne
      have h0 : Module.finrank K
          (Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K μ).ρ
            (TauCeti.spechtModuleBaseChange K ν).ρ) = 0 := by
        rw [finrank_intertwiningMap_spechtModuleBaseChange, ite_eq_right hne]
      have hpos : 0 < Module.finrank K (TauCeti.spechtModuleBaseChange K μ) := by
        rw [TauCeti.finrank_spechtModuleBaseChange]; exact TauCeti.finrank_spechtModule_pos μ
      have : Nontrivial (TauCeti.spechtModuleBaseChange K μ) :=
        Module.nontrivial_of_finrank_pos hpos
      obtain ⟨v, hv⟩ := exists_ne (0 : TauCeti.spechtModuleBaseChange K μ)
      let f := (FDRep.isoToEquiv e).toIntertwiningMap
      have hf_ne : f ≠ 0 := fun hzero ↦ hv <| (FDRep.isoToEquiv e).toLinearEquiv.injective <| by
        change f v = f 0; rw [hzero]; rfl
      exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf_ne⟩).ne' h0,
      by rintro rfl; exact ⟨Iso.refl _⟩⟩
  let cls : Nat.Partition N → TauCeti.SimpleFDRepClasses K (Equiv.Perm (Fin N)) := fun μ ↦
    let : Simple (TauCeti.spechtModuleBaseChange K μ) := simple_spechtModuleBaseChange K μ
    TauCeti.SimpleFDRepClasses.mk (TauCeti.spechtModuleBaseChange K μ)
  have hbij : Function.Bijective cls := by
    refine TauCeti.SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le (fun μ ν h ↦ ?_)
      (Nat.card_congr (TauCeti.partitionEquivConjClasses N).symm).le
    have : Simple (TauCeti.spechtModuleBaseChange K μ) := simple_spechtModuleBaseChange K μ
    have : Simple (TauCeti.spechtModuleBaseChange K ν) := simple_spechtModuleBaseChange K ν
    exact (hiso_iff μ ν).mp ((TauCeti.SimpleFDRepClasses.mk_eq_mk_iff _ _).mp h)
  obtain ⟨lam, hlam⟩ := hbij.surjective (TauCeti.SimpleFDRepClasses.mk V)
  have : Simple (TauCeti.spechtModuleBaseChange K lam) := simple_spechtModuleBaseChange K lam
  have hV : Nonempty (V ≅ TauCeti.spechtModuleBaseChange K lam) :=
    ⟨((TauCeti.SimpleFDRepClasses.mk_eq_mk_iff _ _).mp hlam).some.symm⟩
  refine ⟨lam, hV, fun ν hν ↦ (hiso_iff ν lam).mp ⟨hν.some.symm.trans hV.some⟩⟩

/-- **Theorem 1, first proof (rational Specht form)**: for every `n : ℕ` and
every partition `lam` of `N = (n + 1).choose 2`, `S^lam` embeds `S_N`-equivariantly into the
tensor cube `(S^{ρ_n})^{\otimes 3}` over `ℚ`. -/
theorem theorem_main_specht_rat (n : ℕ) (lam : Nat.Partition ((n + 1).choose 2)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ
            (TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ)
          (TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ),
      Function.Injective f :=
  corollary_general_constituents_rat (staircasePartition_parts_nodup n)
    (partDiffPartition_staircasePartition n ▸ dominates_ones lam)

/-- **Theorem 1, first proof (complex Specht form)**: for every `n : ℕ` and
every partition `lam` of `N = (n + 1).choose 2`, `S_ℂ^lam` embeds `S_N`-equivariantly into the
tensor cube `(S_ℂ^{ρ_n})^{\otimes 3}` over `ℂ`. -/
theorem theorem_main_specht_complex (n : ℕ) (lam : Nat.Partition ((n + 1).choose 2)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModuleℂ (staircasePartition n)).ρ
            (TauCeti.spechtModuleℂ (staircasePartition n)).ρ)
          (TauCeti.spechtModuleℂ (staircasePartition n)).ρ),
      Function.Injective f :=
  corollary_general_constituents_complex (staircasePartition_parts_nodup n)
    (partDiffPartition_staircasePartition n ▸ dominates_ones lam)

/-- **Theorem 1, first proof (characteristic-zero Specht form)**: over any
field `K` of characteristic zero, for every `n : ℕ` and every partition `lam` of
`N = (n + 1).choose 2`, `S_K^lam` embeds `S_N`-equivariantly into `(S_K^{ρ_n})^{\otimes 3}`. -/
theorem theorem_main_specht_charZero (K : Type*) [Field K] [CharZero K]
    (n : ℕ) (lam : Nat.Partition ((n + 1).choose 2)) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K lam).ρ
        (Representation.tprod
          (Representation.tprod (TauCeti.spechtModuleBaseChange K (staircasePartition n)).ρ
            (TauCeti.spechtModuleBaseChange K (staircasePartition n)).ρ)
          (TauCeti.spechtModuleBaseChange K (staircasePartition n)).ρ),
      Function.Injective f :=
  corollary_general_constituents_charZero K (staircasePartition_parts_nodup n)
    (partDiffPartition_staircasePartition n ▸ dominates_ones lam)

/-- **Theorem 1, first proof (arbitrary rational irreducible representation)**:
for every `n : ℕ` and every simple object `V : FDRep ℚ S_N` (`N = (n + 1).choose 2`), `V` embeds
`S_N`-equivariantly into `(S^{ρ_n})^{\otimes 3}`. -/
theorem theorem_main_combinatorial_rat (n : ℕ)
    (V : FDRep ℚ (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModule (R := ℚ) (staircasePartition n) ⊗
            TauCeti.spechtModule (R := ℚ) (staircasePartition n)) ⊗
          TauCeti.spechtModule (R := ℚ) (staircasePartition n)).ρ),
      Function.Injective f := by
  obtain ⟨lam, ⟨e⟩, _⟩ := TauCeti.existsUnique_nonempty_iso_spechtModule V
  obtain ⟨f, hf⟩ := theorem_main_specht_rat n lam
  exact ⟨f.comp (FDRep.isoToEquiv e).toIntertwiningMap,
    hf.comp (FDRep.isoToEquiv e).toLinearEquiv.injective⟩

/-- **Theorem 1, first proof (arbitrary complex irreducible representation)**:
for every `n : ℕ` and every simple object `V : FDRep ℂ S_N` (`N = (n + 1).choose 2`), `V` embeds
`S_N`-equivariantly into `(S_ℂ^{ρ_n})^{\otimes 3}`. -/
theorem theorem_main_combinatorial_complex (n : ℕ)
    (V : FDRep ℂ (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModuleℂ (staircasePartition n) ⊗
            TauCeti.spechtModuleℂ (staircasePartition n)) ⊗
          TauCeti.spechtModuleℂ (staircasePartition n)).ρ),
      Function.Injective f := by
  obtain ⟨lam, ⟨e⟩, _⟩ := TauCeti.existsUnique_nonempty_iso_spechtModuleℂ V
  obtain ⟨f, hf⟩ := theorem_main_specht_complex n lam
  exact ⟨f.comp (FDRep.isoToEquiv e).toIntertwiningMap,
    hf.comp (FDRep.isoToEquiv e).toLinearEquiv.injective⟩

/-- **Theorem 1, first proof (arbitrary characteristic-zero irreducible
representation)**: over any field `K` of characteristic zero, for every `n : ℕ` and every simple
object `V : FDRep K S_N` (`N = (n + 1).choose 2`), `V` embeds `S_N`-equivariantly into
`(S_K^{ρ_n})^{\otimes 3}`. -/
theorem theorem_main_combinatorial_charZero (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (V : FDRep K (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModuleBaseChange K (staircasePartition n) ⊗
            TauCeti.spechtModuleBaseChange K (staircasePartition n)) ⊗
          TauCeti.spechtModuleBaseChange K (staircasePartition n)).ρ),
      Function.Injective f := by
  obtain ⟨lam, ⟨e⟩, _⟩ := existsUnique_nonempty_iso_spechtModuleBaseChange K V
  obtain ⟨f, hf⟩ := theorem_main_specht_charZero K n lam
  exact ⟨f.comp (FDRep.isoToEquiv e).toIntertwiningMap,
    hf.comp (FDRep.isoToEquiv e).toLinearEquiv.injective⟩

/-- **Theorem 1, first proof (`FDRep` monomorphism form)**: over any field `K`
of characteristic zero, every simple `V : FDRep K S_N` admits a monomorphism into
`(S_K^{ρ_n} ⊗ S_K^{ρ_n}) ⊗ S_K^{ρ_n}`. -/
theorem theorem_main_combinatorial_fdRep_charZero (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (V : FDRep K (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    ∃ f : V ⟶
        (TauCeti.spechtModuleBaseChange K (staircasePartition n) ⊗
          TauCeti.spechtModuleBaseChange K (staircasePartition n)) ⊗
          TauCeti.spechtModuleBaseChange K (staircasePartition n),
      Mono f := by
  obtain ⟨f, hf⟩ := theorem_main_combinatorial_charZero K n V
  exact ⟨fdRepHomOfIntertwiningMap f, mono_fdRepHomOfIntertwiningMap hf⟩

/-- **Theorem 1, first proof (positive-multiplicity form)**: over any field
`K` of characteristic zero, every simple `V : FDRep K S_N` satisfies
`dim_K Hom_{S_N}(V, (S_K^{ρ_n})^{\otimes 3}) > 0`. -/
theorem theorem_main_combinatorial_finrank_pos (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (V : FDRep K (Equiv.Perm (Fin ((n + 1).choose 2)))) [Simple V] :
    0 < Module.finrank K
      (Representation.IntertwiningMap V.ρ
        (((TauCeti.spechtModuleBaseChange K (staircasePartition n) ⊗
            TauCeti.spechtModuleBaseChange K (staircasePartition n)) ⊗
          TauCeti.spechtModuleBaseChange K (staircasePartition n)).ρ)) := by
  obtain ⟨f, hf⟩ := theorem_main_combinatorial_charZero K n V
  have hirr : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
  have : Nontrivial V := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hf_ne : f ≠ 0 := fun h0 ↦ hv <| hf <| by rw [h0, map_zero]; rfl
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf_ne⟩

end Theorem1

end Papers.arxiv_2206_13769
