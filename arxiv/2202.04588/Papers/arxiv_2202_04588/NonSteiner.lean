module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.AffineLines
public import PaperLib.Combinatorics.BlockDesign.GroupRegularDesign
public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2202_04588.Defs
public import Papers.arxiv_2202_04588.DifferenceFamilies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2202_04588.SmallPoints

/-!
# Super-Regular Non-Steiner 2-Designs and Open Questions (`arXiv:2202.04588v2`, Sections 10–11)

Formalizes Sections 10 and 11 of Marco Buratti and Anamari Nakić,
*"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v2`), under standard Lean axioms.

## Main declarations

- **Section 10 predicates & universe transfer**:
  `ExistsSuperRegularBIBDUnder`, `ExistsSuperRegularBIBD`, `ExistsSuperRegularNonSimpleBIBD`,
  `existsSuperRegularBIBDUnder_of_blocks`, `existsSuperRegularBIBD_of_group`,
  `existsSuperRegularNonSimpleBIBD_of_group`.
- **Section 10 constructions**:
  - `prop_relativeDF_to_groupRegular_bibd`: relative `(v, k, k, λ)`-DFs yield
    `G`-regular `2-(v, k, λ)` designs (non-simple for `1 < λ`).
  - `lem_additive_kq_lam_superRegular`: additive
    `(G × F, G × {0}, k, λ)`-DFs with `ringChar F ∣ k` yield `(G × F)`-super-regular
    `2-(k * |F|, k, λ)` designs (non-simple for `1 < λ`).
  - `exists_zeroSum_subset_units`: constructive existence of a zero-sum `k`-subset of `Fˣ`
    when `2 ≤ k`, `¬ IsSinglyEven k`, `ringChar F ∣ k`, and `k < |F|`.
  - `thm_sdf_to_nonSteiner_superRegular`: lifting an additive `(G, k, λ)`-SDF in a zero-sum
    group of order `k` to a super-regular `2-(k * |F|, k, λ)` design (non-simple for `1 < λ`).
  - `ex_nonSteiner_15_q_42_of_sdf`, `ex_nonSteiner_15_q_21_of_symmSDF`,
    `ex_nonSteiner_375_15_21_of_symmSDF`: parametric `(15 * q, 15, 42)` and `(15 * q, 15, 21)`
    (and `2-(375, 15, 21)`) non-simple super-regular designs for `q = p^a ≥ 25`, `p ∈ {3, 5}`.
- **Section 11 open questions**:
  `OpenQuestionQ1`, `OpenQuestionQ2`, `OpenQuestionQ3`, `OpenProblemP`.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`):
  - Section 10 (`L1364–L1422`): , ,
    and the lifting theorem and `(15 * q, 15, 42)` / `(15 * q, 15, 21)` / `(375, 15, 21)`
    examples.
  - Section 11 (`L1438–L1455`): open questions `(Q1)`–`(Q3)` and problem `(P)`.

## Formalization Notes

- **Section 10 (`main.tex` L1388–L1413, Theorem 10.3)**: assumes only `¬ IsSinglyEven k` for an
  additive `(G, k, λ)`-SDF, whereas lifting `G × {0}` via Lemma 10.2 requires `IsZeroSumGroup G`
  (false for `G = ZMod 4`, which has `¬ IsSinglyEven 4` and admits an additive `(4, 4, 48)`-SDF;
  see `Papers/arxiv_2202_04588/Errata.lean`). `thm_sdf_to_nonSteiner_superRegular` formalizes the
  repaired statement with `(hGzs : IsZeroSumGroup G)`.
-/

public section

namespace Papers.arxiv_2202_04588

section SuperRegularBIBDPredicates

/-- Existence of a `G`-super-regular `(v, k, lam)`-BIBD (`2 ≤ k ≤ v`) on a fixed finite abelian
group `G`. -/
def ExistsSuperRegularBIBDUnder (G : Type*) [AddCommGroup G] [Fintype G] (v k lam : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (blocks : B → Finset G),
    2 ≤ k ∧ k ≤ v ∧ BlockIncidence.IsBIBD blocks v k lam ∧ BlockIncidence.IsSuperRegular G blocks

/-- Definitional unfolding of `ExistsSuperRegularBIBDUnder`. -/
lemma existsSuperRegularBIBDUnder_def (G : Type*) [AddCommGroup G] [Fintype G] (v k lam : ℕ) :
    ExistsSuperRegularBIBDUnder G v k lam =
      (∃ (B : Type) (_ : Fintype B) (blocks : B → Finset G),
        2 ≤ k ∧ k ≤ v ∧ BlockIncidence.IsBIBD blocks v k lam ∧
          BlockIncidence.IsSuperRegular G blocks) := by
  rfl

/-- Characterization of `ExistsSuperRegularBIBDUnder`. -/
lemma existsSuperRegularBIBDUnder_iff (G : Type*) [AddCommGroup G] [Fintype G] {v k lam : ℕ} :
    ExistsSuperRegularBIBDUnder G v k lam ↔
      ∃ (B : Type) (_ : Fintype B) (blocks : B → Finset G),
        2 ≤ k ∧ k ≤ v ∧ BlockIncidence.IsBIBD blocks v k lam ∧
          BlockIncidence.IsSuperRegular G blocks := by
  rfl

/-- Existence of a super-regular `(v, k, lam)`-BIBD (`2 ≤ k ≤ v`) for some finite abelian group
`G`. -/
def ExistsSuperRegularBIBD (v k lam : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
    ExistsSuperRegularBIBDUnder G v k lam

/-- Definitional unfolding of `ExistsSuperRegularBIBD`. -/
lemma existsSuperRegularBIBD_def (v k lam : ℕ) :
    ExistsSuperRegularBIBD v k lam =
      (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
        ExistsSuperRegularBIBDUnder G v k lam) := by
  rfl

/-- Characterization of `ExistsSuperRegularBIBD`. -/
lemma existsSuperRegularBIBD_iff {v k lam : ℕ} :
    ExistsSuperRegularBIBD v k lam ↔
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
        ExistsSuperRegularBIBDUnder G v k lam := by
  rfl

/-- Existence of a non-simple super-regular `(v, k, lam)`-BIBD (`2 ≤ k ≤ v`) for some finite
abelian group `G`. -/
def ExistsSuperRegularNonSimpleBIBD (v k lam : ℕ) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (B : Type) (_ : Fintype B)
    (blocks : B → Finset G),
    2 ≤ k ∧ k ≤ v ∧ BlockIncidence.IsBIBD blocks v k lam ∧
      BlockIncidence.IsSuperRegular G blocks ∧ ¬ BlockIncidence.IsSimple blocks

/-- Definitional unfolding of `ExistsSuperRegularNonSimpleBIBD`. -/
lemma existsSuperRegularNonSimpleBIBD_def (v k lam : ℕ) :
    ExistsSuperRegularNonSimpleBIBD v k lam =
      (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (B : Type) (_ : Fintype B)
        (blocks : B → Finset G),
        2 ≤ k ∧ k ≤ v ∧ BlockIncidence.IsBIBD blocks v k lam ∧
          BlockIncidence.IsSuperRegular G blocks ∧ ¬ BlockIncidence.IsSimple blocks) := by
  rfl

/-- Characterization of `ExistsSuperRegularNonSimpleBIBD`. -/
lemma existsSuperRegularNonSimpleBIBD_iff {v k lam : ℕ} :
    ExistsSuperRegularNonSimpleBIBD v k lam ↔
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (B : Type) (_ : Fintype B)
        (blocks : B → Finset G),
        2 ≤ k ∧ k ≤ v ∧ BlockIncidence.IsBIBD blocks v k lam ∧
          BlockIncidence.IsSuperRegular G blocks ∧ ¬ BlockIncidence.IsSimple blocks := by
  rfl

/-- Every non-simple super-regular `(v, k, lam)`-BIBD is in particular a super-regular
`(v, k, lam)`-BIBD. -/
theorem ExistsSuperRegularNonSimpleBIBD.existsSuperRegularBIBD {v k lam : ℕ}
    (h : ExistsSuperRegularNonSimpleBIBD v k lam) : ExistsSuperRegularBIBD v k lam := by
  rcases h with ⟨G, _, _, B, _, blocks, hk, hkv, hbibd, hsup, _⟩
  exact ⟨G, inferInstance, inferInstance, B, inferInstance, blocks, hk, hkv, hbibd, hsup⟩

private structure TransferPoint (v : ℕ) where
  idx : Fin v
  deriving DecidableEq

/-- Reindex an arbitrary-universe block index type `B : Type*` down to `Fin (Fintype.card B)` to
obtain `ExistsSuperRegularBIBDUnder G v k lam`. -/
theorem existsSuperRegularBIBDUnder_of_blocks {G B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype B] {blocks : B → Finset G} {v k lam : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v)
    (hbibd : BlockIncidence.IsBIBD blocks v k lam)
    (hsup : BlockIncidence.IsSuperRegular G blocks) :
    ExistsSuperRegularBIBDUnder G v k lam := by
  let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let blocks' : Fin (Fintype.card B) → Finset G := blocks ∘ eB
  have hbibd' : BlockIncidence.IsBIBD blocks' v k lam :=
    (BlockIncidence.equiv_isBIBD_comp_iff blocks eB).mpr hbibd
  let φ : BlockIncidence.Iso blocks' blocks :=
    BlockIncidence.Iso.mkOfEquivs (Equiv.refl G) eB fun _ _ ↦ Iff.rfl
  have hsup' : BlockIncidence.IsSuperRegular G blocks' :=
    (φ.isSuperRegular_iff_of_addEquiv (AddEquiv.refl G) fun _ ↦ rfl).mpr hsup
  exact ⟨Fin (Fintype.card B), inferInstance, blocks', hk, hkv, hbibd', hsup'⟩

/-- Transfer `ExistsSuperRegularBIBDUnder G v k lam` from any universe `G : Type*` down to
`TransferPoint v : Type`. -/
theorem existsSuperRegularBIBD_of_group {G : Type*} [AddCommGroup G] [Fintype G] {v k lam : ℕ}
    (h : ExistsSuperRegularBIBDUnder G v k lam) : ExistsSuperRegularBIBD v k lam := by
  rcases h with ⟨B, _, blocks, hk, hkv, hbibd, hsup⟩
  have hcard : Fintype.card G = v := hbibd.card_points
  let eFin : TransferPoint v ≃ Fin v :=
    ⟨TransferPoint.idx, TransferPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₀ : G ≃ TransferPoint v := (Fintype.equivFinOfCardEq hcard).trans eFin.symm
  let _ : Fintype (TransferPoint v) := Fintype.ofEquiv G e₀
  let instGrp : AddCommGroup (TransferPoint v) := e₀.symm.addCommGroup
  let e : G ≃+ TransferPoint v :=
    { toEquiv := e₀
      map_add' := fun x y ↦ by
        change e₀ (x + y) = e₀ (e₀.symm (e₀ x) + e₀.symm (e₀ y))
        rw [e₀.symm_apply_apply, e₀.symm_apply_apply] }
  let blocks' : B → Finset (TransferPoint v) := fun b ↦ (blocks b).map e₀.toEmbedding
  let φ : BlockIncidence.Iso blocks blocks' :=
    BlockIncidence.Iso.mkOfEquivs e₀ (Equiv.refl B) fun x b ↦ by simp [blocks']
  have hbibd' : BlockIncidence.IsBIBD blocks' v k lam := φ.isBIBD_iff.mp hbibd
  have hsup' : BlockIncidence.IsSuperRegular (TransferPoint v) blocks' :=
    (φ.isSuperRegular_iff_of_addEquiv e fun _ ↦ rfl).mp hsup
  exact ⟨TransferPoint v, instGrp, inferInstance, B, inferInstance, blocks', hk, hkv, hbibd',
    hsup'⟩

/-- Transfer a non-simple `G`-super-regular `(v, k, lam)`-BIBD from arbitrary universes
`G, B : Type*` down to `TransferPoint v : Type` and `Fin (Fintype.card B) : Type`. -/
theorem existsSuperRegularNonSimpleBIBD_of_group {G B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype B] {blocks : B → Finset G} {v k lam : ℕ} (hk : 2 ≤ k) (hkv : k ≤ v)
    (hbibd : BlockIncidence.IsBIBD blocks v k lam)
    (hsup : BlockIncidence.IsSuperRegular G blocks) (hnotsimp : ¬ BlockIncidence.IsSimple blocks) :
    ExistsSuperRegularNonSimpleBIBD v k lam := by
  let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let blocks₁ : Fin (Fintype.card B) → Finset G := blocks ∘ eB
  have hbibd₁ : BlockIncidence.IsBIBD blocks₁ v k lam :=
    (BlockIncidence.equiv_isBIBD_comp_iff blocks eB).mpr hbibd
  have hnotsimp₁ : ¬ BlockIncidence.IsSimple blocks₁ := by
    rwa [BlockIncidence.equiv_isSimple_comp_iff blocks eB]
  let φ₁ : BlockIncidence.Iso blocks₁ blocks :=
    BlockIncidence.Iso.mkOfEquivs (Equiv.refl G) eB fun _ _ ↦ Iff.rfl
  have hsup₁ : BlockIncidence.IsSuperRegular G blocks₁ :=
    (φ₁.isSuperRegular_iff_of_addEquiv (AddEquiv.refl G) fun _ ↦ rfl).mpr hsup
  have hcard : Fintype.card G = v := hbibd₁.card_points
  let eFin : TransferPoint v ≃ Fin v :=
    ⟨TransferPoint.idx, TransferPoint.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₀ : G ≃ TransferPoint v := (Fintype.equivFinOfCardEq hcard).trans eFin.symm
  let _ : Fintype (TransferPoint v) := Fintype.ofEquiv G e₀
  let instGrp : AddCommGroup (TransferPoint v) := e₀.symm.addCommGroup
  let e : G ≃+ TransferPoint v :=
    { toEquiv := e₀
      map_add' := fun x y ↦ by
        change e₀ (x + y) = e₀ (e₀.symm (e₀ x) + e₀.symm (e₀ y))
        rw [e₀.symm_apply_apply, e₀.symm_apply_apply] }
  let blocks₂ : Fin (Fintype.card B) → Finset (TransferPoint v) :=
    fun b ↦ (blocks₁ b).map e₀.toEmbedding
  let φ₂ : BlockIncidence.Iso blocks₁ blocks₂ :=
    BlockIncidence.Iso.mkOfEquivs e₀ (Equiv.refl (Fin (Fintype.card B))) fun x b ↦ by
      simp [blocks₂]
  have hbibd₂ : BlockIncidence.IsBIBD blocks₂ v k lam := φ₂.isBIBD_iff.mp hbibd₁
  have hsup₂ : BlockIncidence.IsSuperRegular (TransferPoint v) blocks₂ :=
    (φ₂.isSuperRegular_iff_of_addEquiv e fun _ ↦ rfl).mp hsup₁
  have hnotsimp₂ : ¬ BlockIncidence.IsSimple blocks₂ := fun hs ↦
    hnotsimp₁ (φ₂.isSimple_iff.mpr hs)
  exact ⟨TransferPoint v, instGrp, inferInstance, Fin (Fintype.card B), inferInstance, blocks₂,
    hk, hkv, hbibd₂, hsup₂, hnotsimp₂⟩

end SuperRegularBIBDPredicates

section Section10Constructions

/-- **Proposition 10.1**: Developing a `(v, k, k, lam)`-relative difference family
`(B, H)` in `G` produces a `G`-regular `(v, k, lam)`-BIBD, which is non-simple whenever
`1 < lam`. -/
theorem prop_relativeDF_to_groupRegular_bibd {G ι : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Fintype ι] (B : ι → Finset G) (H : AddSubgroup G) {k lam : ℕ}
    (hℱ : AddSubgroup.IsRelativeDF ((Finset.univ : Finset ι).val.map B) H k lam)
    (hH : Nat.card H = k) :
    BlockIncidence.IsBIBD (AddSubgroup.partialSpreadDevelopment B {H} lam)
        (Fintype.card G) k lam ∧
      BlockIncidence.IsGroupRegular G (AddSubgroup.partialSpreadDevelopment B {H} lam) ∧
      (1 < lam →
        ¬ BlockIncidence.IsSimple (AddSubgroup.partialSpreadDevelopment B {H} lam)) := by
  refine ⟨hℱ.isBIBD_partialSpreadDevelopment hH,
    AddSubgroup.isGroupRegular_partialSpreadDevelopment B {H} lam, fun hlam ↦ ?_⟩
  classical
  let C₀ : ↥(({H} : Finset (AddSubgroup G)).biUnion AddSubgroup.cosets) :=
    ⟨Finset.univ.filter (· ∈ H), Finset.mem_biUnion.mpr
      ⟨H, Finset.mem_singleton_self H, AddSubgroup.filter_mem_cosets H⟩⟩
  let b₁ : AddSubgroup.PartialSpreadDevIndex ι G {H} lam := Sum.inr (⟨0, by omega⟩, C₀)
  let b₂ : AddSubgroup.PartialSpreadDevIndex ι G {H} lam := Sum.inr (⟨1, hlam⟩, C₀)
  have hne : b₁ ≠ b₂ := by
    intro h
    have h01 : (⟨0, by omega⟩ : Fin lam) = ⟨1, hlam⟩ := (Prod.mk.inj (Sum.inr.inj h)).1
    exact Nat.zero_ne_one (congrArg Fin.val h01)
  have hblk : AddSubgroup.partialSpreadDevelopment B {H} lam b₁ =
      AddSubgroup.partialSpreadDevelopment B {H} lam b₂ := by
    dsimp only [b₁, b₂]
    rw [AddSubgroup.partialSpreadDevelopment_inr, AddSubgroup.partialSpreadDevelopment_inr]
  exact BlockIncidence.not_isSimple_of_eq hne hblk

/-- **Lemma 10.2**: If `G` is a zero-sum group of order `k`
(`2 ≤ k`), `F` is a finite field with `ringChar F ∣ k`, and `ℱ` is an additive
`(G × F, G × {0}, k, lam)`-relative DF, then there exists a `(G × F)`-super-regular
`2-(k * |F|, k, lam)` design (which is non-simple whenever `1 < lam`). -/
theorem lem_additive_kq_lam_superRegular {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {k lam : ℕ} (hk : 2 ≤ k) (hGcard : Fintype.card G = k)
    (hGzs : IsZeroSumGroup G) (hchar : ringChar F ∣ k) {ℱ : Multiset (Finset (G × F))}
    (hℱ : AddSubgroup.IsAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k lam) :
    ExistsSuperRegularBIBDUnder (G × F) (k * Fintype.card F) k lam ∧
      ExistsSuperRegularBIBD (k * Fintype.card F) k lam ∧
      (1 < lam → ExistsSuperRegularNonSimpleBIBD (k * Fintype.card F) k lam) := by
  classical
  have hlen : ℱ.toList.length = ℱ.card := Multiset.length_toList ℱ
  let B : Fin ℱ.card → Finset (G × F) := fun i ↦ ℱ.toList.get (finCongr hlen.symm i)
  have hmap_eq : (Finset.univ : Finset (Fin ℱ.card)).val.map B = ℱ := by
    have hmap : (Finset.univ : Finset (Fin ℱ.card)).val.map (finCongr hlen.symm) =
        (Finset.univ : Finset (Fin ℱ.toList.length)).val := by
      rw [← Finset.image_val_of_injOn (finCongr hlen.symm).injective.injOn,
        Finset.image_univ_of_surjective (finCongr hlen.symm).surjective]
    have hcomp : B = ℱ.toList.get ∘ finCongr hlen.symm := rfl
    rw [hcomp, ← Multiset.map_map, hmap, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hℱ_idx : AddSubgroup.IsAdditiveRelativeDF
      ((Finset.univ : Finset (Fin ℱ.card)).val.map B) (leftZeroSubgroup G F) k lam := by
    rwa [hmap_eq]
  have hHcard : Nat.card (leftZeroSubgroup G F) = k := by
    rw [natCard_leftZeroSubgroup, Nat.card_eq_fintype_card, hGcard]
  have hsumH : ((by classical exact ∑ x : leftZeroSubgroup G F, (x : G × F)) : G × F) = 0 :=
    sum_leftZeroSubgroup_eq_zero hGzs
  have htors : ∀ x : G × F, k • x = 0 := fun ⟨g, y⟩ ↦ by
    have hg : k • g = 0 := hGcard ▸ card_nsmul_eq_zero
    have hkF : (k : F) = 0 := (CharP.cast_eq_zero_iff F (ringChar F) k).mpr hchar
    have hy : k • y = 0 := by rw [nsmul_eq_mul, hkF, zero_mul]
    exact Prod.ext hg hy
  have hprop := prop_relativeDF_to_groupRegular_bibd B (leftZeroSubgroup G F) hℱ_idx.isRelativeDF
    hHcard
  have hcardProd : Fintype.card (G × F) = k * Fintype.card F := by
    rw [Fintype.card_prod, hGcard]
  have hbibd : BlockIncidence.IsBIBD
      (AddSubgroup.partialSpreadDevelopment B {leftZeroSubgroup G F} lam)
      (k * Fintype.card F) k lam := hcardProd ▸ hprop.1
  have hsup : BlockIncidence.IsSuperRegular (G × F)
      (AddSubgroup.partialSpreadDevelopment B {leftZeroSubgroup G F} lam) :=
    hℱ_idx.isSuperRegular_partialSpreadDevelopment hHcard hsumH htors
  have hkv : k ≤ k * Fintype.card F := Nat.le_mul_of_pos_right k Fintype.card_pos
  have hunder : ExistsSuperRegularBIBDUnder (G × F) (k * Fintype.card F) k lam :=
    existsSuperRegularBIBDUnder_of_blocks hk hkv hbibd hsup
  exact ⟨hunder, existsSuperRegularBIBD_of_group hunder, fun hlam ↦
    existsSuperRegularNonSimpleBIBD_of_group hk hkv hbibd hsup (hprop.2.2 hlam)⟩

private lemma exists_finset_neg_disjoint {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar2 : ringChar F ≠ 2) (Forb : Finset Fˣ) (_hForb : ∀ u ∈ Forb, -u ∈ Forb)
    (m : ℕ) (hm : Forb.card + 2 * m ≤ Fintype.card Fˣ) :
    ∃ A : Finset Fˣ, A.card = m ∧ Disjoint A Forb ∧ ∀ u ∈ A, -u ∉ A := by
  induction m with
  | zero => exact ⟨∅, rfl, Finset.disjoint_empty_left _, fun _ hu ↦ (Finset.notMem_empty _ hu).elim⟩
  | succ m ih =>
    obtain ⟨A, hAcard, hAdisj, hAneg⟩ := ih (by omega)
    let B : Finset Fˣ := Forb ∪ A ∪ A.image (-·)
    have hBcard : B.card ≤ Forb.card + 2 * m := by
      calc B.card ≤ (Forb ∪ A).card + (A.image (-·)).card := Finset.card_union_le _ _
        _ ≤ Forb.card + A.card + A.card :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
        _ = Forb.card + 2 * m := by rw [hAcard]; omega
    have hBlt : B.card < (Finset.univ : Finset Fˣ).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨u, _, huB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBlt
    have huF : u ∉ Forb := fun h ↦ huB (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have huA : u ∉ A := fun h ↦ huB (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnuA : -u ∉ A := fun h ↦ huB (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-u, h, neg_neg u⟩))
    have hnu_ne : -u ≠ u := fun heq ↦ by
      have h2u : (2 : F) * (u : F) = 0 := by
        have hval : ((-u : Fˣ) : F) = (u : F) := congrArg Units.val heq
        rw [Units.val_neg] at hval
        calc (2 : F) * (u : F) = (u : F) + (u : F) := two_mul _
          _ = -(u : F) + (u : F) := by nth_rw 1 [← hval]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2u).elim (Ring.two_ne_zero hchar2) u.ne_zero
    refine ⟨insert u A, Finset.card_insert_of_notMem huA ▸ congrArg Nat.succ hAcard,
      Finset.disjoint_insert_left.mpr ⟨huF, hAdisj⟩, fun x hx hnx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · rcases Finset.mem_insert.mp hnx with h | h
      · exact hnu_ne h
      · exact hnuA h
    · rcases Finset.mem_insert.mp hnx with h | h
      · exact huB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxA, h⟩))
      · exact hAneg x hxA h

private lemma zeroSum_units_char_two {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 2 ≤ k) (hns : ¬ IsSinglyEven k) (hchar : ringChar F ∣ k) (hrc2 : ringChar F = 2)
    (hq : k < Fintype.card F) :
    ∃ L : Finset F, L.card = k ∧ (∀ x ∈ L, x ≠ 0) ∧ ∑ x ∈ L, x = 0 := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hchar2 : CharP F 2 := hrc2 ▸ inferInstance
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have h2k : 2 ∣ k := hrc2 ▸ hchar
  have h4k : 4 ∣ k := by rw [isSinglyEven_iff] at hns; omega
  obtain ⟨m, rfl⟩ := h4k
  let n := Module.finrank (ZMod 2) F
  have hcardF : Fintype.card F = 2 ^ n := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  have h3n : 3 ≤ n := by
    by_contra hn
    have hpow : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] F :=
    LinearEquiv.ofFinrankEq (Fin n → ZMod 2) F (by simp [n])
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let u : Fin n → ZMod 2 := Pi.single i0 1
  let v : Fin n → ZMod 2 := Pi.single i1 1
  let W : Finset (Fin n → ZMod 2) := {0, u, v, u + v}
  have hu0 : u ≠ 0 := fun h ↦ by
    have hval := congrFun h i0
    simp [u] at hval
  have hv0 : v ≠ 0 := fun h ↦ by
    have hval := congrFun h i1
    simp [v] at hval
  have huv : u ≠ v := fun h ↦ by
    have hval := congrFun h i0
    simp [u, v, hi01.symm] at hval
  have huv0 : u + v ≠ 0 := fun h ↦ by
    have hval := congrFun h i0
    simp [u, v, hi01.symm] at hval
  have huv_u : u + v ≠ u := fun h ↦ hv0 (add_left_cancel (a := u) (h.trans (add_zero u).symm))
  have huv_v : u + v ≠ v := fun h ↦ hu0 (add_right_cancel (b := v) (h.trans (zero_add v).symm))
  have hWcard : W.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hu0.symm, hv0.symm, huv0.symm]),
      Finset.card_insert_of_notMem (by simp [huv, huv_u.symm]),
      Finset.card_pair huv_v.symm]
  have hWsum : ∑ w ∈ W, w = 0 := by
    rw [Finset.sum_insert (by simp [hu0.symm, hv0.symm, huv0.symm]),
      Finset.sum_insert (by simp [huv, huv_u.symm]),
      Finset.sum_pair huv_v.symm, zero_add]
    ext i
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.zero_apply]
    dsimp only [u, v]
    rw [Pi.single_apply, Pi.single_apply]
    by_cases h0 : i = i0 <;> by_cases h1 : i = i1
    · exact False.elim (hi01 (h0.symm.trans h1))
    · simp only [h0, hi01, ↓reduceIte]; rfl
    · simp only [h1, hi01.symm, ↓reduceIte]; rfl
    · simp only [h0, h1, ↓reduceIte]; rfl
  have hWge2 : ∀ w ∈ W, ∀ i : Fin n, 2 ≤ i.1 → w i = 0 := by
    intro w hw i hi
    have hi0 : i ≠ i0 := fun h ↦ by subst h; simp [i0] at hi
    have hi1 : i ≠ i1 := fun h ↦ by subst h; simp [i1] at hi
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rfl
    · simp [u, hi0]
    · simp [v, hi1]
    · simp [u, v, hi0.symm, hi1.symm]
  let C : Finset (Fin n → ZMod 2) := Finset.univ.filter fun c ↦ c i0 = 0 ∧ c i1 = 0
  let embedC : (Fin (n - 2) → ZMod 2) → (Fin n → ZMod 2) := fun y i ↦
    if h : i.1 < 2 then 0 else y ⟨i.1 - 2, by omega⟩
  have hCcard : C.card = 2 ^ (n - 2) := by
    have himg : C = Finset.univ.image embedC := by
      ext c
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hc0, hc1⟩ ↦ ⟨fun j ↦ c ⟨j.1 + 2, by omega⟩, ?_⟩, fun ⟨y, hy⟩ ↦ ?_⟩
      · ext i
        dsimp only [embedC]
        split_ifs with hlt
        · have hi01_cases : i = i0 ∨ i = i1 := by
            by_cases h0 : i.1 = 0
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by change i.1 = 1; omega))
          rcases hi01_cases with rfl | rfl <;> simp [hc0, hc1]
        · exact congrArg c (Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt hlt)))
      · rw [← hy]
        exact ⟨by simp [embedC, i0], by simp [embedC, i1]⟩
    have hinj : Function.Injective embedC := fun y₁ y₂ hy ↦ by
      ext j
      have hval := congrFun hy ⟨j.1 + 2, by omega⟩
      simp only [embedC, show ¬ (j.1 + 2 < 2) by omega, ↓reduceDIte] at hval
      simpa using hval
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  let C₀ := C.erase 0
  have h0C : (0 : Fin n → ZMod 2) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
  have hC₀card : C₀.card = 2 ^ (n - 2) - 1 := by rw [Finset.card_erase_of_mem h0C, hCcard]
  have hm_lt : m < 2 ^ (n - 2) := by
    have hpow_eq : 2 ^ n = 4 * 2 ^ (n - 2) := by
      rw [show n = 2 + (n - 2) by omega, pow_add]; norm_num
    omega
  obtain ⟨S, hSC₀, hScard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ C₀.card)
  have hS_spec : ∀ c ∈ S, c i0 = 0 ∧ c i1 = 0 ∧ c ≠ 0 := fun c hc ↦ by
    have hc' := Finset.mem_erase.mp (hSC₀ hc)
    have hcC := (Finset.mem_filter.mp hc'.2).2
    exact ⟨hcC.1, hcC.2, hc'.1⟩
  have hinjOn : Set.InjOn (fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ p.1 + p.2)
      (S ×ˢ W : Finset _) := by
    rintro ⟨c₁, w₁⟩ h₁ ⟨c₂, w₂⟩ h₂ heq
    rw [Finset.coe_product, Set.mem_prod] at h₁ h₂
    have hce : c₁ = c₂ := by
      ext i
      by_cases hi : i.1 < 2
      · have h1 : i = i0 ∨ i = i1 := by
          by_cases h0 : i.1 = 0
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext (by change i.1 = 1; omega))
        rcases h1 with rfl | rfl
        · exact (hS_spec c₁ h₁.1).1.trans (hS_spec c₂ h₂.1).1.symm
        · exact (hS_spec c₁ h₁.1).2.1.trans (hS_spec c₂ h₂.1).2.1.symm
      · have hval := congrFun heq i
        dsimp only at hval
        have hw1 : w₁ i = 0 := hWge2 w₁ h₁.2 i (Nat.le_of_not_lt hi)
        have hw2 : w₂ i = 0 := hWge2 w₂ h₂.2 i (Nat.le_of_not_lt hi)
        rw [Pi.add_apply, Pi.add_apply, hw1, hw2, add_zero, add_zero] at hval
        exact hval
    subst hce
    exact Prod.ext rfl (add_left_cancel heq)
  let L_V : Finset (Fin n → ZMod 2) := (S ×ˢ W).image fun p ↦ p.1 + p.2
  have hL_V_card : L_V.card = 4 * m := by
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_product, hScard, hWcard, mul_comm]
  have hL_V_ne0 : ∀ x ∈ L_V, x ≠ 0 := by
    intro x hx h0
    rcases Finset.mem_image.mp hx with ⟨⟨c, w⟩, hcw, hsum⟩
    rw [Finset.mem_product] at hcw
    have hc0 : c = 0 := by
      ext i
      by_cases hi : i.1 < 2
      · have h1 : i = i0 ∨ i = i1 := by
          by_cases h0' : i.1 = 0
          · exact Or.inl (Fin.ext h0')
          · exact Or.inr (Fin.ext (by change i.1 = 1; omega))
        rcases h1 with rfl | rfl
        · exact (hS_spec c hcw.1).1
        · exact (hS_spec c hcw.1).2.1
      · have hval := congrFun (hsum.trans h0) i
        dsimp only at hval
        have hw : w i = 0 := hWge2 w hcw.2 i (Nat.le_of_not_lt hi)
        rw [Pi.add_apply, Pi.zero_apply, hw, add_zero] at hval
        exact hval
    exact (hS_spec c hcw.1).2.2 hc0
  have hL_V_sum : ∑ x ∈ L_V, x = 0 := by
    rw [Finset.sum_image hinjOn, Finset.sum_product]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, hWcard, hWsum, add_zero]
    ext i
    rw [Pi.smul_apply, Pi.zero_apply, ← Nat.cast_smul_eq_nsmul (ZMod 2),
      show ((4 : ℕ) : ZMod 2) = 0 from rfl, zero_smul]
  refine ⟨L_V.map e.toEmbedding, by rw [Finset.card_map, hL_V_card], fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact fun h0 ↦ hL_V_ne0 y hy (e.injective (h0.trans (map_zero e).symm))
  · rw [Finset.sum_map]
    change ∑ y ∈ L_V, e y = 0
    rw [← map_sum e, hL_V_sum, map_zero]

private lemma zeroSum_units_odd_even {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hrc2 : ringChar F ≠ 2) (heven : Even k) (hq : k < Fintype.card F) :
    ∃ L : Finset F, L.card = k ∧ (∀ x ∈ L, x ≠ 0) ∧ ∑ x ∈ L, x = 0 := by
  classical
  obtain ⟨m, hm⟩ := heven
  have hm2 : 2 * m ≤ Fintype.card Fˣ := by rw [Fintype.card_units]; omega
  obtain ⟨A, hAcard, _, hAneg⟩ := exists_finset_neg_disjoint hrc2 ∅ (by simp) m (by simpa using hm2)
  have hdisj : Disjoint A (A.image (-·)) := Finset.disjoint_left.mpr fun u hu him ↦ by
    rcases Finset.mem_image.mp him with ⟨v, hv, rfl⟩
    exact hAneg v hv (by simpa using hu)
  let U : Finset Fˣ := A ∪ A.image (-·)
  have hUcard : U.card = k := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective, hAcard]; omega
  have hUsum : ∑ u ∈ U, (u : F) = 0 := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [add_neg_cancel]
  refine ⟨U.image Units.val, by rw [Finset.card_image_of_injective _ Units.val_injective,
    hUcard], fun x hx ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.ne_zero
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Units.ext h)]
    exact hUsum

private lemma zeroSum_units_odd_odd {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 2 ≤ k) (hp : (ringChar F).Prime) (hrc2 : ringChar F ≠ 2)
    (hchar : ringChar F ∣ k) (hodd : Odd k) (hq : k < Fintype.card F) :
    ∃ L : Finset F, L.card = k ∧ (∀ x ∈ L, x ≠ 0) ∧ ∑ x ∈ L, x = 0 := by
  classical
  set p := ringChar F
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨e, _, hFcard⟩ := FiniteField.card F p
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk : p ≤ k := Nat.le_of_dvd (by omega) hchar
  have h2e : 2 ≤ (e : ℕ) := by
    by_contra he
    have he1 : (e : ℕ) = 1 := by have := e.pos; omega
    rw [hFcard, he1, pow_one] at hq
    omega
  have hoddF : Odd (Fintype.card F) := by
    rw [hFcard]
    exact (hp.odd_of_ne_two hrc2).pow
  have h2dvd : 2 ∣ Fintype.card F - k := by
    obtain ⟨a, ha⟩ := hoddF
    obtain ⟨b, hb⟩ := hodd
    omega
  have hpdvd : p ∣ Fintype.card F - k := by
    have hpF : p ∣ Fintype.card F := by
      rw [hFcard]
      exact dvd_pow_self p e.pos.ne'
    exact Nat.dvd_sub hpF hchar
  have hcop : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun h ↦
    hrc2 (hp.eq_one_or_self_of_dvd 2 h |>.resolve_left (by decide)).symm
  have h2pdvd : 2 * p ∣ Fintype.card F - k := hcop.mul_dvd_of_dvd_of_dvd h2dvd hpdvd
  have hsub_pos : 0 < Fintype.card F - k := Nat.sub_pos_of_lt hq
  have hk6 : k + 6 ≤ Fintype.card F := by
    have hle : 2 * p ≤ Fintype.card F - k := Nat.le_of_dvd hsub_pos h2pdvd
    omega
  have hk3 : 3 ≤ k := by omega
  let S_prime : Finset F := (Finset.univ : Finset (ZMod p)).image (algebraMap (ZMod p) F)
  have hS_lt : S_prime.card < (Finset.univ : Finset F).card := by
    have hle : S_prime.card ≤ p := by
      calc S_prime.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_image_le
        _ = p := ZMod.card p
    have hp2 : p < p ^ 2 := by
      calc p = p * 1 := (mul_one p).symm
        _ < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
        _ = p ^ 2 := (sq p).symm
    have hp2e : p ^ 2 ≤ p ^ (e : ℕ) := Nat.pow_le_pow_right hp.pos h2e
    rw [Finset.card_univ, hFcard]
    omega
  obtain ⟨α, _, hα_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
  have hα_ne : ∀ z : ZMod p, algebraMap (ZMod p) F z ≠ α := fun z hz ↦
    hα_not (Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz⟩)
  have hα0 : α ≠ 0 := fun h ↦ hα_ne 0 (by simpa using h.symm)
  have hα1 : α ≠ 1 := fun h ↦ hα_ne 1 (by simpa using h.symm)
  have h3_0 : -1 - α ≠ 0 := fun h ↦ hα_ne (-1) (by
    have h1 : α = -1 := by
      have := congrArg (· + α) h
      simpa [sub_eq_add_neg, add_assoc] using this.symm
    simpa using h1.symm)
  have h1_3 : (1 : F) ≠ -1 - α := fun h ↦ hα_ne (-2) (by
    have h1 : α = -2 := by
      have := congrArg (· + α - 1) h
      have hsub : (1 : F) + α - 1 = α := by ring
      have hrhs : (-1 - α) + α - 1 = (-2 : F) := by ring
      rw [hsub, hrhs] at this
      exact this
    rw [map_neg, map_ofNat]
    exact h1.symm)
  have hα_3 : α ≠ -1 - α := fun h ↦ hα_ne (-(2 : ZMod p)⁻¹) (by
    have h2Z : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      exact hrc2 ((Nat.dvd_prime Nat.prime_two).mp hdv |>.resolve_left hp.ne_one)
    have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hrc2
    have h2α : (2 : F) * α = -1 := by
      calc (2 : F) * α = α + α := two_mul α
        _ = α + (-1 - α) := by nth_rw 2 [h]
        _ = -1 := by ring
    have h2map : (2 : F) * algebraMap (ZMod p) F (-(2 : ZMod p)⁻¹) = -1 := by
      have hcast : algebraMap (ZMod p) F (2 : ZMod p) = (2 : F) := map_ofNat _ 2
      rw [← hcast, ← map_mul, mul_neg, mul_inv_cancel₀ h2Z, map_neg, map_one]
    exact mul_left_cancel₀ h2F (h2map.trans h2α.symm))
  let u₁ : Fˣ := 1
  let uα : Fˣ := Units.mk0 α hα0
  let u₃ : Fˣ := Units.mk0 (-1 - α) h3_0
  let Forb : Finset Fˣ := {u₁, -u₁, uα, -uα, u₃, -u₃}
  have hForb_neg : ∀ u ∈ Forb, -u ∈ Forb := fun u hu ↦ by
    simp only [Forb, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [neg_neg]
  have hForb_card : Forb.card ≤ 6 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    simp
  have hm_eq : 2 * ((k - 3) / 2) = k - 3 := by
    obtain ⟨m, rfl⟩ := hodd
    omega
  have hm_le : Forb.card + 2 * ((k - 3) / 2) ≤ Fintype.card Fˣ := by
    rw [Fintype.card_units]
    omega
  obtain ⟨A, hAcard, hAdisj, hAneg⟩ := exists_finset_neg_disjoint hrc2 Forb hForb_neg
    ((k - 3) / 2) hm_le
  have hdisjA : Disjoint A (A.image (-·)) := Finset.disjoint_left.mpr fun u hu him ↦ by
    rcases Finset.mem_image.mp him with ⟨v, hv, rfl⟩
    exact hAneg v hv (by simpa using hu)
  let U : Finset Fˣ := A ∪ A.image (-·)
  have hU_disj : Disjoint U Forb := Finset.disjoint_union_left.mpr ⟨hAdisj,
    Finset.disjoint_left.mpr fun u hu hF ↦ by
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      exact Finset.disjoint_left.mp hAdisj hv (by simpa using hForb_neg (-v) hF)⟩
  let L₁ : Finset F := {1, α, -1 - α}
  have hL₁_card : L₁.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hα1.symm, h1_3]), Finset.card_pair hα_3]
  have hL₁_sum : ∑ x ∈ L₁, x = 0 := by
    rw [Finset.sum_insert (by simp [hα1.symm, h1_3]), Finset.sum_pair hα_3]
    ring
  have hL₁_ne0 : ∀ x ∈ L₁, x ≠ 0 := fun x hx ↦ by
    simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [one_ne_zero, hα0, h3_0]
  let L₂ : Finset F := U.image Units.val
  have hL₂_card : L₂.card = k - 3 := by
    rw [Finset.card_image_of_injective _ Units.val_injective,
      Finset.card_union_of_disjoint hdisjA,
      Finset.card_image_of_injective _ neg_injective, hAcard]
    omega
  have hL₂_sum : ∑ x ∈ L₂, x = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Units.ext h), Finset.sum_union hdisjA,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [add_neg_cancel]
  have hL_disj : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases Finset.mem_image.mp hx₂ with ⟨u, huU, rfl⟩
    have huF : u ∈ Forb := by
      simp only [L₁, Finset.mem_insert, Finset.mem_singleton] at hx₁
      rcases hx₁ with hx | hx | hx
      · have : u = u₁ := Units.ext hx
        subst this; simp [Forb]
      · have : u = uα := Units.ext hx
        subst this; simp [Forb]
      · have : u = u₃ := Units.ext hx
        subst this; simp [Forb]
    exact Finset.disjoint_left.mp hU_disj huU huF
  refine ⟨L₁ ∪ L₂, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hL_disj, hL₁_card, hL₂_card]
    omega
  · rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · exact hL₁_ne0 x hx₁
    · rcases Finset.mem_image.mp hx₂ with ⟨u, _, rfl⟩
      exact u.ne_zero
  · rw [Finset.sum_union hL_disj, hL₁_sum, hL₂_sum, add_zero]

/-- Constructive zero-sum `k`-subset of `Fˣ` for any finite field `F` and `k` with `2 ≤ k`,
`¬ IsSinglyEven k`, `ringChar F ∣ k`, and `k < |F|`. -/
theorem exists_zeroSum_subset_units {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 2 ≤ k) (hns : ¬ IsSinglyEven k) (hchar : ringChar F ∣ k) (hq : k < Fintype.card F) :
    ∃ L : Finset F, L.card = k ∧ (∀ x ∈ L, x ≠ 0) ∧ ∑ x ∈ L, x = 0 := by
  have hrc_prime : (ringChar F).Prime := by
    obtain ⟨p, hp⟩ := CharP.exists F
    have hrc : ringChar F = p := ringChar.eq F p
    obtain ⟨_, hp_prime, _⟩ := FiniteField.card F p
    exact hrc ▸ hp_prime
  by_cases hrc2 : ringChar F = 2
  · exact zeroSum_units_char_two hk hns hchar hrc2 hq
  · rcases Nat.even_or_odd k with heven | hodd
    · exact zeroSum_units_odd_even hrc2 heven hq
    · exact zeroSum_units_odd_odd hk hrc_prime hrc2 hchar hodd hq

private lemma count_diffMultiset_image_snd_zero {G F ι : Type*} [AddCommGroup G] [DecidableEq G]
    [Field F] [DecidableEq F] [Fintype ι] (b : ι → G) (ℓ : ι → F) (hℓ : Function.Injective ℓ)
    (m : Fˣ) (g : G) :
    (Finset.univ.image fun i : ι ↦ (b i, (m : F) * ℓ i)).diffMultiset.count (g, (0 : F)) = 0 := by
  classical
  rw [Multiset.count_eq_zero]
  intro hmem
  rcases Finset.mem_diffMultiset_iff.mp hmem with ⟨x, hx, y, hy, hne, hsub⟩
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  have hsnd : (m : F) * ℓ i - (m : F) * ℓ j = 0 := congrArg Prod.snd hsub
  have hij : i = j := hℓ (mul_left_cancel₀ m.ne_zero (sub_eq_zero.mp hsnd))
  exact hne (congrArg (fun t ↦ (b t, (m : F) * ℓ t)) hij)

private lemma sum_units_count_diffMultiset_image {G F ι : Type*} [AddCommGroup G] [DecidableEq G]
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    (b : ι → G) (ℓ : ι → F) (hℓ : Function.Injective ℓ) (g : G) {z : F} (hz : z ≠ 0) :
    ∑ m : Fˣ, (Finset.univ.image fun i : ι ↦ (b i, (m : F) * ℓ i)).diffMultiset.count (g, z) =
      ((Finset.univ : Finset ι).val.map b).diffMultiset.count g := by
  classical
  have hne0 : (g, z) ≠ 0 := fun h0 ↦ hz (congrArg Prod.snd h0)
  have hsingle : ∀ m : Fˣ,
      (Finset.univ.image fun i : ι ↦ (b i, (m : F) * ℓ i)).diffMultiset.count (g, z) =
        ((Finset.univ : Finset ι).offDiag.filter
          fun p ↦ b p.1 - b p.2 = g ∧ (m : F) * (ℓ p.1 - ℓ p.2) = z).card := fun m ↦ by
    let f : ι → G × F := fun i ↦ (b i, (m : F) * ℓ i)
    have hfinj : Function.Injective f := fun i j hij ↦
      hℓ (mul_left_cancel₀ m.ne_zero (congrArg Prod.snd hij))
    rw [Finset.count_diffMultiset_of_ne _ hne0]
    symm
    refine Finset.card_bij (fun p _ ↦ (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_offDiag] at hp
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem f (Finset.mem_univ p.1),
          Finset.mem_image_of_mem f (Finset.mem_univ p.2)⟩, ?_⟩
      ext
      · exact hp.2.1
      · dsimp only [Prod.snd_sub, f]
        rw [← mul_sub]
        exact hp.2.2
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (hfinj (Prod.mk.inj heq).1) (hfinj (Prod.mk.inj heq).2)
    · rintro ⟨x, y⟩ hxy
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_image] at hxy
      rcases hxy.1.1 with ⟨i, _, rfl⟩
      rcases hxy.1.2 with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ by
        subst h
        exact hne0 (hxy.2.symm.trans (sub_self (f i)))
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩, ?_, ?_⟩, rfl⟩
      · exact congrArg Prod.fst hxy.2
      · have hsnd := congrArg Prod.snd hxy.2
        dsimp only [Prod.snd_sub, f] at hsnd
        rwa [← mul_sub] at hsnd
  simp_rw [hsingle, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
      (∑ m : Fˣ, if b p.1 - b p.2 = g ∧ (m : F) * (ℓ p.1 - ℓ p.2) = z then 1 else 0) =
        if b p.1 - b p.2 = g then 1 else 0 := fun p hp ↦ by
    by_cases hbg : b p.1 - b p.2 = g
    · have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hℓne : ℓ p.1 - ℓ p.2 ≠ 0 := sub_ne_zero.mpr fun heq ↦ hpne (hℓ heq)
      let u_p : Fˣ := Units.mk0 (ℓ p.1 - ℓ p.2) hℓne
      let u_z : Fˣ := Units.mk0 z hz
      let m₀ : Fˣ := u_z * u_p⁻¹
      have hm_iff : ∀ m : Fˣ, (m : F) * (ℓ p.1 - ℓ p.2) = z ↔ m = m₀ := fun m ↦ by
        rw [Units.ext_iff, Units.val_mul]
        change (m : F) * (u_p : F) = (u_z : F) ↔ (m : F) = (u_z : F) * ((u_p⁻¹ : Fˣ) : F)
        rw [Units.val_inv_eq_inv_val]
        exact eq_mul_inv_iff_mul_eq₀ u_p.ne_zero |>.symm
      simp only [hbg, true_and, hm_iff, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hbg]
  rw [Finset.sum_congr rfl hinner, ← Finset.card_filter,
    Multiset.diffMultiset_map_univ b, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun p _ ↦ eq_comm

/-- **Theorem 10.3 (`main.tex` L1388–L1413)**: Any additive `(G, k, lam)`-SDF in a zero-sum group
`G` of order `k` lifts over any finite field `F` with `ringChar F ∣ k` and `k < |F|` to a
`(G × F)`-super-regular `2-(k * |F|, k, lam)` design (non-simple when `1 < lam`). -/
theorem thm_sdf_to_nonSteiner_superRegular {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {S : Multiset (Multiset G)} {k lam : ℕ}
    (hGcard : Fintype.card G = k) (hGzs : IsZeroSumGroup G) (hS : S.IsAdditiveSDF k lam)
    (hchar : ringChar F ∣ k) (hq : k < Fintype.card F) :
    ExistsSuperRegularBIBDUnder (G × F) (k * Fintype.card F) k lam ∧
      ExistsSuperRegularBIBD (k * Fintype.card F) k lam ∧
      (1 < lam → ExistsSuperRegularNonSimpleBIBD (k * Fintype.card F) k lam) := by
  classical
  have hk : 2 ≤ k := hS.isStrongDiffFamily.two_le_k
  have hns : ¬ IsSinglyEven k := fun hsing ↦
    not_isZeroSumGroup_of_isSinglyEven G (hGcard ▸ hsing) hGzs
  obtain ⟨L, hLcard, hLne0, hLsum⟩ := exists_zeroSum_subset_units hk hns hchar hq
  let eL : Fin k ≃ L := (Fintype.equivFinOfCardEq (by simp [hLcard])).symm
  let ℓ : Fin k → F := fun i ↦ (eL i).1
  have hℓ_inj : Function.Injective ℓ := fun i j h ↦ eL.injective (Subtype.ext h)
  have hℓ_sum : ∑ i : Fin k, ℓ i = 0 := by
    rw [← Finset.sum_coe_sort L fun x : F ↦ x] at hLsum
    exact (Fintype.sum_equiv eL ℓ (fun x : L ↦ (x : F)) fun _ ↦ rfl).trans hLsum
  have hSlen : S.toList.length = S.card := Multiset.length_toList S
  let B_idx : Fin S.card → Multiset G := fun h ↦ S.toList.get (finCongr hSlen.symm h)
  have hSmap : (Finset.univ : Finset (Fin S.card)).val.map B_idx = S := by
    have hmap : (Finset.univ : Finset (Fin S.card)).val.map (finCongr hSlen.symm) =
        (Finset.univ : Finset (Fin S.toList.length)).val := by
      rw [← Finset.image_val_of_injOn (finCongr hSlen.symm).injective.injOn,
        Finset.image_univ_of_surjective (finCongr hSlen.symm).surjective]
    have hcomp : B_idx = S.toList.get ∘ finCongr hSlen.symm := rfl
    rw [hcomp, ← Multiset.map_map, hmap, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hBmem : ∀ h : Fin S.card, B_idx h ∈ S := fun h ↦
    hSmap ▸ Multiset.mem_map_of_mem B_idx (Finset.mem_univ h)
  let b : Fin S.card → Fin k → G := fun h i ↦
    (B_idx h).toList.get (finCongr (by rw [Multiset.length_toList,
      hS.isStrongDiffFamily.card_mem (hBmem h)]) i)
  have hbmap : ∀ h : Fin S.card, (Finset.univ : Finset (Fin k)).val.map (b h) = B_idx h :=
      fun h ↦ by
    have hlen : (B_idx h).toList.length = k := by
      rw [Multiset.length_toList, hS.isStrongDiffFamily.card_mem (hBmem h)]
    have hmap : (Finset.univ : Finset (Fin k)).val.map (finCongr hlen.symm) =
        (Finset.univ : Finset (Fin (B_idx h).toList.length)).val := by
      rw [← Finset.image_val_of_injOn (finCongr hlen.symm).injective.injOn,
        Finset.image_univ_of_surjective (finCongr hlen.symm).surjective]
    have hcomp : b h = (B_idx h).toList.get ∘ finCongr hlen.symm := rfl
    rw [hcomp, ← Multiset.map_map, hmap, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  let L_blk : Fin S.card × Fˣ → Finset (G × F) :=
    fun p ↦ Finset.univ.image fun i : Fin k ↦ (b p.1 i, (p.2 : F) * ℓ i)
  let ℱ : Multiset (Finset (G × F)) := (Finset.univ : Finset (Fin S.card × Fˣ)).val.map L_blk
  have hℱ_rel : AddSubgroup.IsAdditiveRelativeDF ℱ (leftZeroSubgroup G F) k lam := by
    rw [AddSubgroup.isAdditiveRelativeDF_iff, AddSubgroup.isRelativeDF_iff,
      AddSubgroup.isPartialSpreadDF_iff]
    refine ⟨⟨AddSubgroup.isPartialSpread_singleton _, hS.isStrongDiffFamily.pos, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases Multiset.mem_map.mp hB with ⟨⟨h, m⟩, _, rfl⟩
      have hinj : Function.Injective (fun i : Fin k ↦ (b h i, (m : F) * ℓ i)) := fun i j hij ↦
        hℓ_inj (mul_left_cancel₀ m.ne_zero (congrArg Prod.snd hij))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · ext d
      rcases d with ⟨g, z⟩
      rw [Multiset.count_nsmul]
      suffices h_eq : (ℱ.bind Finset.diffMultiset).count (g, z) =
          lam * (if z = 0 then 0 else 1) by
        refine h_eq.trans (congrArg (lam * ·) ?_)
        symm
        by_cases hz : z = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim, Multiset.count_eq_zero]
          intro hmem
          simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
            forall_eq, mem_leftZeroSubgroup_iff, true_and] at hmem
          exact hmem hz
        · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
          refine Multiset.count_eq_one_of_mem (Finset.nodup _) ?_
          simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
            forall_eq, mem_leftZeroSubgroup_iff, true_and]
          exact hz
      have hcnt : (ℱ.bind Finset.diffMultiset).count (g, z) =
          ∑ h : Fin S.card, ∑ m : Fˣ, (L_blk (h, m)).diffMultiset.count (g, z) := by
        dsimp only [ℱ]
        rw [Multiset.bind_map, Multiset.count_bind]
        change (Multiset.map (fun p : Fin S.card × Fˣ ↦ (L_blk p).diffMultiset.count (g, z))
            Finset.univ.val).sum = _
        rw [← Finset.sum_eq_multiset_sum, Fintype.sum_prod_type]
      rw [hcnt]
      by_cases hz : z = 0
      · subst hz
        simp only [↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun m _ ↦
          count_diffMultiset_image_snd_zero (b h) ℓ hℓ_inj m g
      · simp only [hz, ↓reduceIte, mul_one]
        have hinner : ∀ h : Fin S.card,
            ∑ m : Fˣ, (L_blk (h, m)).diffMultiset.count (g, z) =
              (B_idx h).diffMultiset.count g := fun h ↦ by
          rw [← hbmap h]
          exact sum_units_count_diffMultiset_image (b h) ℓ hℓ_inj g hz
        rw [Finset.sum_congr rfl (fun h _ ↦ hinner h), Finset.sum_eq_multiset_sum,
          show (Finset.univ : Finset (Fin S.card)).val.map
              (fun h ↦ (B_idx h).diffMultiset.count g) =
            S.map (fun B : Multiset G ↦ B.diffMultiset.count g) by
            conv_rhs => rw [← hSmap]
            rw [Multiset.map_map]; rfl,
          ← Multiset.count_bind, hS.isStrongDiffFamily.bind_diffMultiset_eq, Multiset.count_nsmul,
          Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ g), mul_one]
    · intro B hB
      rcases Multiset.mem_map.mp hB with ⟨⟨h, m⟩, _, rfl⟩
      have hinj : Function.Injective (fun i : Fin k ↦ (b h i, (m : F) * ℓ i)) := fun i j hij ↦
        hℓ_inj (mul_left_cancel₀ m.ne_zero (congrArg Prod.snd hij))
      rw [Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
      have h1 : ∑ i : Fin k, b h i = 0 := by
        have hs := hS.sum_eq_zero (hBmem h)
        rw [← hbmap h] at hs
        change (Multiset.map (b h) (Finset.univ : Finset (Fin k)).val).sum = 0 at hs
        rwa [← Finset.sum_eq_multiset_sum] at hs
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact h1
      · rw [Prod.snd_sum, ← Finset.mul_sum, hℓ_sum, mul_zero]
        rfl
  exact lem_additive_kq_lam_superRegular hk hGcard hGzs hchar hℱ_rel

private def spFstMap (h : Fin 3) : Option (Fin 7 × Bool) → ZMod 15
  | none => 0
  | some (j, _) => sigmaPrimeBaseTuple h j

private lemma map_spFstMap_univ (h : Fin 3) :
    (Finset.univ : Finset (Option (Fin 7 × Bool))).val.map (spFstMap h) =
      sigmaPrimeBlocks h := by
  have hopt : (Finset.univ : Finset (Option (Fin 7 × Bool))).val.map (Option.map Prod.fst) =
      ({none} : Multiset (Option (Fin 7))) +
        2 • ((Finset.univ : Finset (Fin 7)).val.map some) := by
    decide
  have hmap := congrArg
    (Multiset.map fun o ↦ Option.elim o (0 : ZMod 15) (sigmaPrimeBaseTuple h)) hopt
  rw [Multiset.map_map, Multiset.map_add, Multiset.map_singleton, Multiset.map_nsmul,
    Multiset.map_map] at hmap
  have hL : ((fun o ↦ Option.elim o (0 : ZMod 15) (sigmaPrimeBaseTuple h)) ∘
      Option.map Prod.fst) = spFstMap h := by
    ext u
    rcases u with _ | ⟨j, b⟩ <;> rfl
  have hR : ((fun o ↦ Option.elim o (0 : ZMod 15) (sigmaPrimeBaseTuple h)) ∘
      (some : Fin 7 → Option (Fin 7))) = sigmaPrimeBaseTuple h := rfl
  rw [hL, hR] at hmap
  exact hmap.trans (sigmaPrimeBlocks_eq_map_baseTuple h).symm

private lemma filter_fst_card_eq_sum_units_count {G F : Type*} [DecidableEq G] [Field F]
    [Fintype F] [DecidableEq F] (s : Multiset (G × F)) (hs : ∀ d ∈ s, d.2 ≠ 0) (g : G)
    {z : F} (hz : z ≠ 0) :
    (s.filter fun d ↦ d.1 = g).card = ∑ m : Fˣ, s.count (g, (m : F)⁻¹ * z) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s' ih =>
    have hd2 : d.2 ≠ 0 := hs d (Multiset.mem_cons_self d s')
    have hs' : ∀ x ∈ s', x.2 ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have ih' := ih hs'
    simp only [Multiset.count_cons]
    rw [Finset.sum_add_distrib, ← ih']
    by_cases hdg : d.1 = g
    · rw [Multiset.filter_cons_of_pos s' (p := fun x : G × F ↦ x.1 = g) hdg,
        Multiset.card_cons]
      congr 1
      let m₀ : Fˣ := Units.mk0 z hz * (Units.mk0 d.2 hd2)⁻¹
      have huniq : ∀ m : Fˣ, (g, (m : F)⁻¹ * z) = d ↔ m = m₀ := fun m ↦ by
        rw [eq_comm, Units.ext_iff, Units.val_mul, Units.val_inv_eq_inv_val]
        change d = (g, (m : F)⁻¹ * z) ↔ (m : F) = z * d.2⁻¹
        refine ⟨fun h ↦ ?_, fun h ↦ Prod.ext hdg ?_⟩
        · have hsnd := congrArg Prod.snd h
          dsimp only at hsnd
          have hm : (m : F) * d.2 = z := by
            rw [hsnd, ← mul_assoc, mul_inv_cancel₀ m.ne_zero, one_mul]
          exact eq_mul_inv_iff_mul_eq₀ hd2 |>.mpr hm
        · rw [h, mul_inv, inv_inv, mul_comm z⁻¹ d.2]
          change d.2 = d.2 * z⁻¹ * z
          rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
      symm
      rw [Finset.sum_eq_single m₀]
      · rw [ite_eq_left]; exact (huniq m₀).mpr rfl
      · intro m _ hm; rw [ite_eq_right]; intro heq; exact absurd ((huniq m).mp heq) hm
      · intro hm0; exact absurd (Finset.mem_univ m₀) hm0
    · rw [Multiset.filter_cons_of_neg s' (p := fun x : G × F ↦ x.1 = g) hdg]
      conv_lhs => rw [← Nat.add_zero ((s'.filter fun d ↦ d.1 = g).card)]
      congr 1
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [ite_eq_right]
      intro heq
      exact absurd (congrArg Prod.fst heq).symm hdg

/-- **Section 10 (`main.tex` L1414–1415)**: Applying `thm_sdf_to_nonSteiner_superRegular` to
`sigmaPrime` yields a non-simple super-regular `2-(15 * q, 15, 42)` design for every power
`q = p ^ a ≥ 25` with `p ∈ {3, 5}`. -/
theorem ex_nonSteiner_15_q_42_of_sdf {p a : ℕ} (hp : p = 3 ∨ p = 5) (hq : 25 ≤ p ^ a) :
    ExistsSuperRegularNonSimpleBIBD (15 * p ^ a) 15 42 := by
  have hp_prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have ha0 : a ≠ 0 := fun ha ↦ by subst ha; norm_num at hq
  let F := GaloisField p a
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a ha0]
  have hGcard : Fintype.card (ZMod 15) = 15 := ZMod.card 15
  have hGzs : IsZeroSumGroup (ZMod 15) :=
    isZeroSumGroup_iff.mpr (by decide : (∑ x : ZMod 15, x) = 0)
  have hchar : ringChar F ∣ 15 := by
    rw [ringChar.eq F p]
    rcases hp with rfl | rfl <;> decide
  have h15_lt : 15 < Fintype.card F := by rw [hFcard]; omega
  have hmain := (thm_sdf_to_nonSteiner_superRegular hGcard hGzs ex_sigmaPrime_isAdditiveSDF hchar
    h15_lt).2.2 (by decide : 1 < 42)
  rwa [hFcard] at hmain

/-- **Section 10 (`main.tex` L1416–1420)**: Symmetric lifting of `sigmaPrime` scaled by a system
of representatives `M` for `Fˣ / {1, -1}` yields an additive
`(ZMod 15 × F, ZMod 15 × {0}, 15, 21)`-DF and hence a non-simple super-regular
`2-(15 * q, 15, 21)` design for every power `q = p ^ a ≥ 25` with `p ∈ {3, 5}`. -/
theorem ex_nonSteiner_15_q_21_of_symmSDF {p a : ℕ} (hp : p = 3 ∨ p = 5) (hq : 25 ≤ p ^ a) :
    ExistsSuperRegularNonSimpleBIBD (15 * p ^ a) 15 21 := by
  classical
  have hp_prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have ha0 : a ≠ 0 := fun ha ↦ by subst ha; norm_num at hq
  let F := GaloisField p a
  let _ : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ a := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p a ha0]
  have hrc : ringChar F = p := ringChar.eq F p
  have hrc2 : ringChar F ≠ 2 := by rw [hrc]; rcases hp with rfl | rfl <;> decide
  have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hrc2
  have hA_bound : (∅ : Finset Fˣ).card + 2 * 7 ≤ Fintype.card Fˣ := by
    rw [Finset.card_empty, Fintype.card_units, hFcard]; omega
  obtain ⟨A, hAcard, _, hAneg⟩ := exists_finset_neg_disjoint hrc2 ∅ (by simp) 7 hA_bound
  let eA : Fin 7 ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
  let ℓ : Fin 3 → Fin 7 → F := fun _ j ↦ ((eA j : Fˣ) : F)
  have hℓ_ne0 : ∀ h j, ℓ h j ≠ 0 := fun _ j ↦ (eA j).1.ne_zero
  have hℓ_inj : ∀ h : Fin 3, Function.Injective (ℓ h) := fun _ j₁ j₂ h ↦
    eA.injective (Subtype.ext (Units.ext (by dsimp only [ℓ] at h; exact h)))
  have hℓ_add_ne0 : ∀ h j₁ j₂, ℓ h j₁ + ℓ h j₂ ≠ 0 := fun _ j₁ j₂ h0 ↦ by
    dsimp only [ℓ] at h0
    have heq : (eA j₁ : Fˣ) = -(eA j₂ : Fˣ) := Units.ext (eq_neg_of_add_eq_zero_left h0)
    have hmem : -(eA j₂ : Fˣ) ∈ A := heq ▸ (eA j₁).2
    exact hAneg (eA j₂).1 (eA j₂).2 hmem
  let L : Fin 3 → Finset (ZMod 15 × F) := sigmaPrimeLiftBlock ℓ
  have hpt_inj : ∀ h : Fin 3, Function.Injective (sigmaPrimeLiftPt ℓ h) := fun h u v heq ↦ by
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rcases u with _ | ⟨j₁, b₁⟩ <;> rcases v with _ | ⟨j₂, b₂⟩
    · rfl
    · cases b₂ <;> exact False.elim (sigmaPrimeBaseTuple_ne_zero h j₂ (by simpa using h1.symm))
    · cases b₁ <;> exact False.elim (sigmaPrimeBaseTuple_ne_zero h j₁ (by simpa using h1))
    · have hfst : sigmaPrimeBaseTuple h j₁ = sigmaPrimeBaseTuple h j₂ := by
        cases b₁ <;> cases b₂ <;> simpa using h1
      obtain rfl : j₁ = j₂ := sigmaPrimeBaseTuple_injective h hfst
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h2' : ℓ h j₁ = -ℓ h j₁ := by simpa using h2
        exact (mul_ne_zero h2ne (hℓ_ne0 h j₁)) (by rw [two_mul]; nth_rw 2 [h2']; ring)
      · exfalso
        have h2' : -ℓ h j₁ = ℓ h j₁ := by simpa using h2
        exact (mul_ne_zero h2ne (hℓ_ne0 h j₁)) (by rw [two_mul]; nth_rw 1 [← h2']; ring)
      · rfl
  have hsnd_ne : ∀ (h : Fin 3) ⦃x y : ZMod 15 × F⦄,
      x ∈ L h → y ∈ L h → x ≠ y → x.2 - y.2 ≠ 0 := by
    intro h x y hx hy hne
    dsimp only [L] at hx hy
    rw [sigmaPrimeLiftBlock_def, Finset.mem_image] at hx hy
    rcases hx with ⟨u, _, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    have huv : u ≠ v := fun h0 ↦ hne (congrArg _ h0)
    rcases u with _ | ⟨j₁, b₁⟩ <;> rcases v with _ | ⟨j₂, b₂⟩
    · exact absurd rfl huv
    · cases b₂ <;> simp [hℓ_ne0]
    · cases b₁ <;> simp [hℓ_ne0]
    · by_cases hj : j₁ = j₂
      · subst hj
        cases b₁ <;> cases b₂
        · exact absurd rfl huv
        · simpa [two_mul] using mul_ne_zero h2ne (hℓ_ne0 h j₁)
        · simp only [sigmaPrimeLiftPt_some_true, sigmaPrimeLiftPt_some_false]
          intro h0
          have h2x : (2 : F) * ℓ h j₁ = 0 := by
            calc (2 : F) * ℓ h j₁ = -(-ℓ h j₁ - ℓ h j₁) := by ring
              _ = -0 := by rw [h0]
              _ = 0 := neg_zero
          exact mul_ne_zero h2ne (hℓ_ne0 h j₁) h2x
        · exact absurd rfl huv
      · cases b₁ <;> cases b₂
        · simp only [sigmaPrimeLiftPt_some_false]
          exact sub_ne_zero.mpr fun heq ↦ hj (hℓ_inj h heq)
        · simpa [sub_neg_eq_add] using hℓ_add_ne0 h j₁ j₂
        · simp only [sigmaPrimeLiftPt_some_true, sigmaPrimeLiftPt_some_false]
          intro h0
          apply hℓ_add_ne0 h j₁ j₂
          calc ℓ h j₁ + ℓ h j₂ = -(-ℓ h j₁ - ℓ h j₂) := by ring
            _ = -0 := by rw [h0]
            _ = 0 := neg_zero
        · simp only [sigmaPrimeLiftPt_some_true]
          intro h0
          exact hj (hℓ_inj h (by
            have : -ℓ h j₁ = -ℓ h j₂ := sub_eq_zero.mp h0
            exact neg_inj.mp this))
  have hL_card : ∀ h : Fin 3, (L h).card = 15 := fun h ↦ by
    dsimp only [L]
    rw [sigmaPrimeLiftBlock_def, Finset.card_image_of_injective _ (hpt_inj h), Finset.card_univ]
    simp
  have hL_sum : ∀ h : Fin 3, ∑ x ∈ L h, x = 0 := fun h ↦ by
    dsimp only [L]
    rw [sigmaPrimeLiftBlock_def, Finset.sum_image (fun u _ v _ huv ↦ hpt_inj h huv)]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      change (Finset.univ.val.map fun u ↦ (sigmaPrimeLiftPt ℓ h u).1).sum = 0
      have hmap : (Finset.univ : Finset (Option (Fin 7 × Bool))).val.map
          (fun u ↦ (sigmaPrimeLiftPt ℓ h u).1) = sigmaPrimeBlocks h := by
        rw [← map_spFstMap_univ h]
        refine Multiset.map_congr rfl fun u _ ↦ ?_
        rcases u with _ | ⟨j, _ | _⟩ <;> simp [spFstMap]
      rw [hmap]
      exact sum_sigmaPrimeBlocks h
    · rw [Prod.snd_sum]
      have hsnd_eq : ∀ u : Option (Fin 7 × Bool), (sigmaPrimeLiftPt ℓ h u).2 =
          match u with | none => 0 | some (j, false) => ℓ h j | some (j, true) => -ℓ h j := by
        rintro (_ | ⟨j, _ | _⟩) <;> simp
      simp_rw [hsnd_eq]
      simp [Fintype.sum_option, Fintype.sum_prod_type]
  have hL_fst : ((Finset.univ : Finset (Fin 3)).val.map fun h ↦ (L h).val.map Prod.fst) =
      sigmaPrime := by
    rw [sigmaPrime_eq_map]
    refine Multiset.map_congr rfl fun h _ ↦ ?_
    dsimp only [L]
    rw [sigmaPrimeLiftBlock_def, Finset.image_val_of_injOn (hpt_inj h).injOn, Multiset.map_map,
      ← map_spFstMap_univ h]
    refine Multiset.map_congr rfl fun u _ ↦ ?_
    rcases u with _ | ⟨j, _ | _⟩ <;> simp [spFstMap]
  let flip : (ZMod 15 × F) ≃+ (ZMod 15 × F) :=
    { toFun := fun x ↦ (x.1, -x.2)
      invFun := fun x ↦ (x.1, -x.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp
      map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ by ext <;> simp; abel }
  have hL_flip : ∀ h : Fin 3, (L h).map flip.toEquiv.toEmbedding = L h := fun h ↦ by
    ext ⟨a, b⟩
    simp only [L, Finset.mem_map, AddEquiv.toEquiv_eq_coe, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨a', b'⟩, hmem, heq⟩
      obtain rfl : a' = a := (Prod.mk.inj heq).1
      have hb' : -b' = b := (Prod.mk.inj heq).2
      obtain rfl : b' = -b := by rw [← hb', neg_neg]
      rw [mem_sigmaPrimeLiftBlock_iff] at hmem ⊢
      rcases hmem with h0 | ⟨j, hpos | hneg⟩
      · left
        have h0' := Prod.mk.inj h0
        exact Prod.ext h0'.1 (neg_eq_zero.mp h0'.2)
      · right; refine ⟨j, Or.inr ?_⟩
        have hp := Prod.mk.inj hpos
        exact Prod.ext hp.1 (by rw [← neg_neg b, hp.2])
      · right; refine ⟨j, Or.inl ?_⟩
        have hn := Prod.mk.inj hneg
        exact Prod.ext hn.1 (by rw [← neg_neg b, hn.2, neg_neg])
    · intro hmem
      refine ⟨(a, -b), ?_, by ext <;> simp [flip]⟩
      rw [mem_sigmaPrimeLiftBlock_iff] at hmem ⊢
      rcases hmem with h0 | ⟨j, hpos | hneg⟩
      · left
        have h0' := Prod.mk.inj h0
        exact Prod.ext h0'.1 (by rw [h0'.2, neg_zero])
      · right; refine ⟨j, Or.inr ?_⟩
        have hp := Prod.mk.inj hpos
        exact Prod.ext hp.1 (by rw [hp.2])
      · right; refine ⟨j, Or.inl ?_⟩
        have hn := Prod.mk.inj hneg
        exact Prod.ext hn.1 (by rw [hn.2, neg_neg])
  have hcount_neg : ∀ (h : Fin 3) (g : ZMod 15) (y : F),
      (L h).diffMultiset.count (g, -y) = (L h).diffMultiset.count (g, y) := fun h g y ↦ by
    have hmap : (L h).diffMultiset.map flip = (L h).diffMultiset := by
      rw [← AddEquiv.diffMultiset_map flip (L h)]
      congr 1
      exact hL_flip h
    have h1 := Multiset.count_map_eq_count' (⇑flip) (L h).diffMultiset flip.injective (g, y)
    have hflip : flip (g, y) = (g, -y) := rfl
    rw [hmap, hflip] at h1
    exact h1
  let eF : Fˣ ≃ Fin (Fintype.card Fˣ) := Fintype.equivFin Fˣ
  let M : Finset Fˣ := Finset.univ.filter fun m : Fˣ ↦ (eF m).1 < (eF (-m)).1
  have hM_part : M.val + (M.image (fun m : Fˣ ↦ -m)).val = (Finset.univ : Finset Fˣ).val := by
    have hdisj : Disjoint M (M.image (fun m : Fˣ ↦ -m)) := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      rcases Finset.mem_image.mp h2 with ⟨m', hm', rfl⟩
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp hm').2
      rw [neg_neg] at ha
      omega
    have hunion : M ∪ M.image (fun m : Fˣ ↦ -m) = Finset.univ := by
      ext m
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun _ ↦ Finset.mem_univ m, fun _ ↦ ?_⟩
      have hne : m ≠ -m := fun heq ↦ by
        have hval : (m : F) = -(m : F) := congrArg Units.val heq
        exact (mul_ne_zero h2ne m.ne_zero) (by rw [two_mul]; nth_rw 2 [hval]; ring)
      rcases lt_or_gt_of_ne fun hi ↦ hne (eF.injective (Fin.ext hi)) with hlt | hgt
      · exact Or.inl ⟨Finset.mem_univ m, hlt⟩
      · exact Or.inr ⟨-m, Finset.mem_filter.mpr ⟨Finset.mem_univ (-m), by rw [neg_neg]; exact hgt⟩,
          neg_neg m⟩
    rw [← hunion, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
  let mkBlock : Fin 3 × Fˣ → Finset (ZMod 15 × F) :=
    fun p ↦ (L p.1).image fun x ↦ (x.1, (p.2 : F) * x.2)
  let ℱ : Multiset (Finset (ZMod 15 × F)) := ((Finset.univ : Finset (Fin 3)) ×ˢ M).val.map mkBlock
  have hℱ_rel : AddSubgroup.IsAdditiveRelativeDF ℱ (leftZeroSubgroup (ZMod 15) F) 15 21 := by
    rw [AddSubgroup.isAdditiveRelativeDF_iff, AddSubgroup.isRelativeDF_iff,
      AddSubgroup.isPartialSpreadDF_iff]
    refine ⟨⟨AddSubgroup.isPartialSpread_singleton _, by decide, ?_, ?_⟩, ?_⟩
    · intro B hB
      rcases Multiset.mem_map.mp hB with ⟨⟨h, m⟩, _, rfl⟩
      have hinj : Function.Injective (fun x : ZMod 15 × F ↦ (x.1, (m : F) * x.2)) :=
        fun x y hxy ↦ Prod.ext (Prod.mk.inj hxy).1
          (mul_left_cancel₀ m.ne_zero (Prod.mk.inj hxy).2)
      change ((L h).image fun x ↦ (x.1, (m : F) * x.2)).card = 15
      rw [Finset.card_image_of_injective _ hinj, hL_card h]
    · ext ⟨g, z⟩
      rw [Multiset.count_nsmul]
      suffices h_eq : (ℱ.bind Finset.diffMultiset).count (g, z) = 21 * (if z = 0 then 0 else 1) by
        refine h_eq.trans (congrArg (21 * ·) ?_)
        symm
        by_cases hz : z = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim, Multiset.count_eq_zero]
          intro hmem
          simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
            forall_eq, mem_leftZeroSubgroup_iff, true_and] at hmem
          exact hmem hz
        · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
          refine Multiset.count_eq_one_of_mem (Finset.nodup _) ?_
          simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
            forall_eq, mem_leftZeroSubgroup_iff, true_and]
          exact hz
      have hcnt : (ℱ.bind Finset.diffMultiset).count (g, z) =
          ∑ m ∈ M, ∑ h : Fin 3, (mkBlock (h, m)).diffMultiset.count (g, z) := by
        dsimp only [ℱ]
        rw [Multiset.bind_map, Multiset.count_bind]
        change (Multiset.map (fun p : Fin 3 × Fˣ ↦ (mkBlock p).diffMultiset.count (g, z))
            ((Finset.univ : Finset (Fin 3)) ×ˢ M).val).sum = _
        rw [← Finset.sum_eq_multiset_sum, Finset.sum_product, Finset.sum_comm]
      have hterm : ∀ (h : Fin 3) (m : Fˣ),
          (mkBlock (h, m)).diffMultiset.count (g, z) =
            (L h).diffMultiset.count (g, (m : F)⁻¹ * z) := fun h m ↦ by
        let φ : ZMod 15 × F →+ ZMod 15 × F :=
          { toFun := fun x ↦ (x.1, (m : F) * x.2)
            map_zero' := by simp
            map_add' := fun x y ↦ by ext <;> simp [mul_add] }
        have hφ : Function.Injective φ := fun x y hxy ↦ Prod.ext (Prod.mk.inj hxy).1
          (mul_left_cancel₀ m.ne_zero (Prod.mk.inj hxy).2)
        have himg : mkBlock (h, m) = (L h).map ⟨φ, hφ⟩ := by
          ext x
          simp [mkBlock, φ]
        have hφ_eq : φ (g, (m : F)⁻¹ * z) = (g, z) := by
          ext
          · rfl
          · simp [φ]
        rw [himg, Finset.diffMultiset_map φ hφ (L h), ← hφ_eq,
          Multiset.count_map_eq_count' (⇑φ) (L h).diffMultiset hφ]
      rw [hcnt]
      simp_rw [hterm]
      by_cases hz : z = 0
      · subst hz
        simp only [↓reduceIte, mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun h _ ↦ ?_
        rw [Multiset.count_eq_zero]
        intro hmem
        rcases Finset.mem_diffMultiset_iff.mp hmem with ⟨x, hx, y, hy, hxy, hsub⟩
        exact hsnd_ne h hx hy hxy (by simpa [Prod.snd_sub] using congrArg Prod.snd hsub)
      · simp only [hz, ↓reduceIte, mul_one]
        set S_M : ℕ := ∑ m ∈ M, ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z)
        have hneg_sum :
            (∑ m ∈ M.image (fun m : Fˣ ↦ -m),
              ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z)) = S_M := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Units.val_neg, inv_neg, neg_mul]
          exact hcount_neg h g ((m : F)⁻¹ * z)
        have hfull_sum :
            2 * S_M = ∑ m : Fˣ, ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z) := by
          have hsum_add := congrArg (fun s : Multiset Fˣ ↦
            (s.map fun m : Fˣ ↦ ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z)).sum)
            hM_part
          rw [Multiset.map_add, Multiset.sum_add] at hsum_add
          change (∑ m ∈ M, ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z)) +
              (∑ m ∈ M.image (fun m : Fˣ ↦ -m),
                ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z)) =
              ∑ m : Fˣ, ∑ h : Fin 3, (L h).diffMultiset.count (g, (m : F)⁻¹ * z) at hsum_add
          rw [hneg_sum] at hsum_add
          omega
        rw [Finset.sum_comm] at hfull_sum
        have hper : ∀ h : Fin 3,
            (∑ m : Fˣ, (L h).diffMultiset.count (g, (m : F)⁻¹ * z)) =
              ((L h).val.map Prod.fst).diffMultiset.count g := fun h ↦ by
          have hnz : ∀ d ∈ (L h).diffMultiset, d.2 ≠ 0 := by
            intro d hd h0
            rcases Finset.mem_diffMultiset_iff.mp hd with ⟨x, hx, y, hy, hxy, hsub⟩
            exact hsnd_ne h hx hy hxy (sub_eq_zero.mpr (by
              have hsnd := congrArg Prod.snd hsub
              rw [Prod.snd_sub] at hsnd
              exact sub_eq_zero.mp (hsnd.trans h0)))
          rw [← filter_fst_card_eq_sum_units_count (L h).diffMultiset hnz g hz]
          have hfin_val : (L h).diffMultiset = (L h).val.diffMultiset := by
            rw [Finset.diffMultiset_eq, Multiset.diffMultiset_eq_sub]
            rfl
          have hmap_fst : ((L h).val.map Prod.fst).diffMultiset =
              (L h).diffMultiset.map Prod.fst := by
            rw [hfin_val]
            exact Multiset.diffMultiset_map (AddMonoidHom.fst (ZMod 15) F) (L h).val
          rw [hmap_fst, Multiset.count_map]
          congr 1
          exact Multiset.filter_congr fun d _ ↦ eq_comm
        rw [Finset.sum_congr rfl fun h _ ↦ hper h, Finset.sum_eq_multiset_sum,
          show (Finset.univ : Finset (Fin 3)).val.map
              (fun h ↦ ((L h).val.map Prod.fst).diffMultiset.count g) =
            sigmaPrime.map (fun B : Multiset (ZMod 15) ↦ B.diffMultiset.count g) by
            conv_rhs => rw [← hL_fst]
            rw [Multiset.map_map]
            rfl,
          ← Multiset.count_bind,
          ex_sigmaPrime_isAdditiveSDF.isStrongDiffFamily.bind_diffMultiset_eq,
          Multiset.count_nsmul,
          Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ g),
          mul_one] at hfull_sum
        omega
    · intro B hB
      rcases Multiset.mem_map.mp hB with ⟨⟨h, m⟩, _, rfl⟩
      have hinj : Function.Injective (fun x : ZMod 15 × F ↦ (x.1, (m : F) * x.2)) :=
        fun x y hxy ↦ Prod.ext (Prod.mk.inj hxy).1
          (mul_left_cancel₀ m.ne_zero (Prod.mk.inj hxy).2)
      change ∑ x ∈ (L h).image (fun x ↦ (x.1, (m : F) * x.2)), x = 0
      rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        have hf := congrArg Prod.fst (hL_sum h)
        rwa [Prod.fst_sum] at hf
      · rw [Prod.snd_sum, ← Finset.mul_sum]
        have hs := congrArg Prod.snd (hL_sum h)
        rw [Prod.snd_sum] at hs
        change (m : F) * (∑ x ∈ L h, x.2) = 0
        rw [hs, Prod.snd_zero, mul_zero]
  have hGcard : Fintype.card (ZMod 15) = 15 := ZMod.card 15
  have hGzs : IsZeroSumGroup (ZMod 15) :=
    isZeroSumGroup_iff.mpr (by decide : (∑ x : ZMod 15, x) = 0)
  have hchar : ringChar F ∣ 15 := by
    rw [hrc]
    rcases hp with rfl | rfl <;> decide
  have hmain := (lem_additive_kq_lam_superRegular (by decide : 2 ≤ 15) hGcard hGzs hchar
    hℱ_rel).2.2 (by decide : 1 < 21)
  rwa [hFcard] at hmain

/-- **Section 10 (`main.tex` L1421)**: Instantiating `ex_nonSteiner_15_q_21_of_symmSDF` at `q = 25`
(`p = 5, a = 2`) yields a non-simple super-regular `2-(375, 15, 21)` design. -/
theorem ex_nonSteiner_375_15_21_of_symmSDF :
    ExistsSuperRegularNonSimpleBIBD 375 15 21 := by
  simpa using ex_nonSteiner_15_q_21_of_symmSDF (p := 5) (a := 2) (Or.inr rfl) (by decide)

end Section10Constructions

section Section11OpenQuestions

/-- **Open Question `(Q1)` (`main.tex` L1443)**: Does there exist a strictly `G`-additive Steiner
`2`-design (`2-(v, k, 1)`) which is not `G`-regular? -/
def OpenQuestionQ1 : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (ℬ : Finset (Finset G)) (v k : ℕ),
    IsSteinerTwoDesign ℬ v k ∧ ℬ.IsZeroSumBlocks ∧ ¬ ℬ.IsGroupRegular G

/-- Definitional unfolding of `OpenQuestionQ1`. -/
lemma openQuestionQ1_def :
    OpenQuestionQ1 =
      (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (ℬ : Finset (Finset G)) (v k : ℕ),
        IsSteinerTwoDesign ℬ v k ∧ ℬ.IsZeroSumBlocks ∧ ¬ ℬ.IsGroupRegular G) := by
  rfl

/-- **Open Question `(Q2)` (`main.tex` L1447)**: Do there exist strictly additive `2-(v, k, 1)`
designs with `k` singly even? -/
def OpenQuestionQ2 : Prop :=
  ∃ v k : ℕ, IsSinglyEven k ∧ ExistsStrictlyAdditiveSteinerDesign v k

/-- Definitional unfolding of `OpenQuestionQ2`. -/
lemma openQuestionQ2_def :
    OpenQuestionQ2 = (∃ v k : ℕ, IsSinglyEven k ∧ ExistsStrictlyAdditiveSteinerDesign v k) := by
  rfl

/-- **Open Question `(Q3)` (`main.tex` L1448)**: Do there exist non-trivial (`k < v`)
super-regular Steiner `2`-designs with block size `k = 2 ^ n * 3 ≥ 12` (`n ≥ 2`)? -/
def OpenQuestionQ3 : Prop :=
  ∃ n v : ℕ, 2 ≤ n ∧ 2 ^ n * 3 < v ∧ ExistsSuperRegularSteinerDesign v (2 ^ n * 3)

/-- Definitional unfolding of `OpenQuestionQ3`. -/
lemma openQuestionQ3_def :
    OpenQuestionQ3 =
      (∃ n v : ℕ, 2 ≤ n ∧ 2 ^ n * 3 < v ∧ ExistsSuperRegularSteinerDesign v (2 ^ n * 3)) := by
  rfl

/-- **Open Problem `(P)` (`main.tex` L1452–1453)**: Existence of a non-trivial (`k < v`) additive
Steiner `2-(v, k, 1)` design with non-prime-power block size `k` and at most `N` points. -/
def OpenProblemP (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (ℬ : Finset (Finset V)) (v k : ℕ),
    IsSteinerTwoDesign ℬ v k ∧ k < v ∧ ¬ IsPrimePow k ∧ v ≤ N ∧ ℬ.IsAdditiveDesign

/-- Definitional unfolding of `OpenProblemP`. -/
lemma openProblemP_def (N : ℕ) :
    OpenProblemP N =
      (∃ (V : Type) (_ : Fintype V) (ℬ : Finset (Finset V)) (v k : ℕ),
        IsSteinerTwoDesign ℬ v k ∧ k < v ∧ ¬ IsPrimePow k ∧ v ≤ N ∧ ℬ.IsAdditiveDesign) := by
  rfl

end Section11OpenQuestions

end Papers.arxiv_2202_04588
