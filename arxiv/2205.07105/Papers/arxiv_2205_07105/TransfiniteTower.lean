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

public import PaperLib.Topology.ZeroDimBaire.ZeroDimSelection
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Papers.arxiv_2205_07105.AdmissibleSubsets
import Papers.arxiv_2205_07105.CountablePower

/-!
# Transfinite Tower of Fibered Homeomorphisms on Uncountable Powers

This module formalizes the transfinite induction step in the proof of Theorem 1.1 of
Karassev--Shchepin--Valov (`arXiv:2205.07105`) for uncountable index sets:

1. **Coherent inverse-limit gluing** (`exists_homeomorph_iUnion_of_compatible`): given a directed
   family `(S i)_{i : ι}` of coordinate subsets of `A` and a compatible family of `Y`-preserving
   autohomeomorphisms `F i : (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ))` commuting with the fibered
   transition projections `prodTrans Y`, there is a unique `Y`-preserving autohomeomorphism on
   `Y × (↑(⋃ i, S i) → ℕ)` projecting onto each `F i` and extending `admissibleHomeomorph` over
   `⋃ i, S i` whenever each `F i` extends `admissibleHomeomorph` over `S i`.
2. **Successor countable extension** (`exists_homeomorph_step_extending`): along any inclusion
   `B ⊆ C` of $f$-admissible subsets with `C \ B` countably infinite, any `Y`-preserving
   autohomeomorphism extending `admissibleHomeomorph` on `B` lifts to a compatible one on `C` via
   `prodDiffHomeomorph` and Lemma 2.1 (`exists_homeomorph_prod_countable_extending_isCompact`).
3. **Transfinite filtration and tower** (`exists_homeomorph_uncountable_ord_extending_isCompact`):
   for an uncountable type `A` with initial ordinal `κ = (Cardinal.mk A).ord`, transfinite
   recursion constructs an increasing continuous filtration of $f$-admissible subsets of `κ.ToType`
   of cardinality strictly less than `Cardinal.mk A` and a coherent tower of extending
   autohomeomorphisms whose inverse limit solves the extension problem on `Y × (κ.ToType → ℕ)`.

## Main declarations

* `Papers.arxiv_2205_07105.exists_homeomorph_uncountable_ord_extending_isCompact`: fibered
  compact-subset homeomorphism extension on `Y × ((Cardinal.mk A).ord.ToType → ℕ)` for an
  uncountable type `A`.

## Source correspondence

* `arXiv:2205.07105` (`main.tex`, Proof of Theorem 1.1,
  lines 281–312): transfinite filtration `(A(α))_{α < ω(τ)}`, limit-ordinal gluing via item (4),
  successor extension via Lemma 2.1, and compatibility conditions (7)–(8)
  (`exists_homeomorph_uncountable_ord_extending_isCompact`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07105

open Filter Function Set TopologicalSpace Topology
open scoped Cardinal Ordinal

section InverseLimitGluing

private def subtypeEquivOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If a family of autohomeomorphisms `F i : (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ))` commutes with
`prodTrans Y hij`, then their inverses `(F i).symm` also commute with `prodTrans Y hij`. -/
private theorem prodTrans_symm_of_comm {Y A ι : Type*} [TopologicalSpace Y]
    {S : ι → Set A} (F : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ)))
    (hcomm : ∀ {i j} (hij : S i ⊆ S j) (p : Y × (S j → ℕ)),
      prodTrans Y hij (F j p) = F i (prodTrans Y hij p))
    {i j : ι} (hij : S i ⊆ S j) (q : Y × (S j → ℕ)) :
    prodTrans Y hij ((F j).symm q) = (F i).symm (prodTrans Y hij q) := by
  have h1 : F i (prodTrans Y hij ((F j).symm q)) = prodTrans Y hij q := by
    rw [← hcomm hij ((F j).symm q), Homeomorph.apply_symm_apply]
  exact ((F i).eq_symm_apply).mpr h1

/-- Pointwise coordinate value of a compatible family `G : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ))`
is independent of the choice of index `i` containing a given coordinate `u ∈ ⋃ k, S k`. -/
private theorem compatible_coord_eq {Y A ι : Type*} [TopologicalSpace Y]
    {S : ι → Set A} (hdir : ∀ i j : ι, ∃ k : ι, S i ⊆ S k ∧ S j ⊆ S k)
    (G : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ)))
    (hcomm : ∀ {i j} (hij : S i ⊆ S j) (p : Y × (S j → ℕ)),
      prodTrans Y hij (G j p) = G i (prodTrans Y hij p))
    (p : Y × (↑(⋃ k, S k) → ℕ)) {i j : ι} {a : A} (hi : a ∈ S i) (hj : a ∈ S j) :
    (G i (prodTrans Y (Set.subset_iUnion S i) p)).2 ⟨a, hi⟩ =
      (G j (prodTrans Y (Set.subset_iUnion S j) p)).2 ⟨a, hj⟩ := by
  obtain ⟨k, hik, hjk⟩ := hdir i j
  have h1 : (G i (prodTrans Y (Set.subset_iUnion S i) p)).2 ⟨a, hi⟩ =
      (G k (prodTrans Y (Set.subset_iUnion S k) p)).2 ⟨a, hik hi⟩ := by
    have hc := congr_arg Prod.snd (hcomm hik (prodTrans Y (Set.subset_iUnion S k) p))
    rw [prodTrans_comp] at hc
    exact (congr_fun hc ⟨a, hi⟩).symm
  have h2 : (G j (prodTrans Y (Set.subset_iUnion S j) p)).2 ⟨a, hj⟩ =
      (G k (prodTrans Y (Set.subset_iUnion S k) p)).2 ⟨a, hjk hj⟩ := by
    have hc := congr_arg Prod.snd (hcomm hjk (prodTrans Y (Set.subset_iUnion S k) p))
    rw [prodTrans_comp] at hc
    exact (congr_fun hc ⟨a, hj⟩).symm
  exact h1.trans h2.symm

/-- Glued continuous map on `Y × (↑(⋃ i, S i) → ℕ)` induced by a compatible family `G`. -/
private noncomputable def glueProdMap {Y A ι : Type*} [TopologicalSpace Y]
    {S : ι → Set A} (G : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ)))
    (p : Y × (↑(⋃ i, S i) → ℕ)) : Y × (↑(⋃ i, S i) → ℕ) :=
  (p.1, fun u ↦
    let i := (Set.mem_iUnion.mp u.2).choose
    let hi : u.1 ∈ S i := (Set.mem_iUnion.mp u.2).choose_spec
    (G i (prodTrans Y (Set.subset_iUnion S i) p)).2 ⟨u.1, hi⟩)

private theorem continuous_glueProdMap {Y A ι : Type*} [TopologicalSpace Y]
    {S : ι → Set A} (G : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ))) :
    Continuous (glueProdMap G) := by
  refine continuous_fst.prodMk (continuous_pi fun u ↦ ?_)
  let i := (Set.mem_iUnion.mp u.2).choose
  let hi : u.1 ∈ S i := (Set.mem_iUnion.mp u.2).choose_spec
  exact (continuous_apply (⟨u.1, hi⟩ : S i)).comp
    (continuous_snd.comp ((G i).continuous.comp (continuous_prodTrans _)))

private theorem prodTrans_glueProdMap {Y A ι : Type*} [TopologicalSpace Y]
    {S : ι → Set A} (hdir : ∀ i j : ι, ∃ k : ι, S i ⊆ S k ∧ S j ⊆ S k)
    (G : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ)))
    (hGfst : ∀ i (q : Y × (S i → ℕ)), (G i q).1 = q.1)
    (hcomm : ∀ {i j} (hij : S i ⊆ S j) (q : Y × (S j → ℕ)),
      prodTrans Y hij (G j q) = G i (prodTrans Y hij q))
    (i : ι) (p : Y × (↑(⋃ k, S k) → ℕ)) :
    prodTrans Y (Set.subset_iUnion S i) (glueProdMap G p) =
      G i (prodTrans Y (Set.subset_iUnion S i) p) := by
  refine Prod.ext (hGfst i (prodTrans Y (Set.subset_iUnion S i) p)).symm (funext fun b ↦ ?_)
  let u : ↑(⋃ k, S k) := ⟨b.1, Set.subset_iUnion S i b.2⟩
  let j := (Set.mem_iUnion.mp u.2).choose
  let hj : u.1 ∈ S j := (Set.mem_iUnion.mp u.2).choose_spec
  exact compatible_coord_eq hdir G hcomm p hj b.2

/-- **Coherent inverse-limit gluing**: given a directed family `(S i)_{i : ι}` of subsets of `A`
and a compatible family of `Y`-preserving autohomeomorphisms
`F i : (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ))` commuting with `prodTrans Y`, there exists an
autohomeomorphism `Flim` on `Y × (↑(⋃ i, S i) → ℕ)` preserving `Y`, projecting onto every `F i`,
and extending `admissibleHomeomorph` over `⋃ i, S i` when each `F i` extends
`admissibleHomeomorph` over `S i`. -/
private theorem exists_homeomorph_iUnion_of_compatible {Y A ι : Type*} [TopologicalSpace Y]
    [T2Space Y]
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    {f : P ≃ₜ K} (hf : ∀ z : P, (f z).1.1 = z.1.1)
    {S : ι → Set A} (hdir : ∀ i j : ι, ∃ k : ι, S i ⊆ S k ∧ S j ⊆ S k)
    (hS : ∀ i, IsAdmissible f (S i))
    (F : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ)))
    (hFfst : ∀ i (p : Y × (S i → ℕ)), (F i p).1 = p.1)
    (hFext : ∀ i (u : projSet (S i) P), F i u.1 = (admissibleHomeomorph (hS i) u).1)
    (hFcomm : ∀ {i j} (hij : S i ⊆ S j) (p : Y × (S j → ℕ)),
      prodTrans Y hij (F j p) = F i (prodTrans Y hij p)) :
    ∃ Flim : (Y × (↑(⋃ i, S i) → ℕ)) ≃ₜ (Y × (↑(⋃ i, S i) → ℕ)),
      (∀ p, (Flim p).1 = p.1) ∧
      (∀ i p, prodTrans Y (Set.subset_iUnion S i) (Flim p) =
        F i (prodTrans Y (Set.subset_iUnion S i) p)) ∧
      (∀ u : projSet (⋃ i, S i) P,
        Flim u.1 = (admissibleHomeomorph (isAdmissible_iUnion hP hK hf hS) u).1) := by
  let Finv : ∀ i, (Y × (S i → ℕ)) ≃ₜ (Y × (S i → ℕ)) := fun i ↦ (F i).symm
  have hFinv_fst : ∀ i (q : Y × (S i → ℕ)), (Finv i q).1 = q.1 := fun i q ↦ by
    have h := hFfst i ((F i).symm q)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have hFinv_comm : ∀ {i j} (hij : S i ⊆ S j) (q : Y × (S j → ℕ)),
      prodTrans Y hij (Finv j q) = Finv i (prodTrans Y hij q) :=
    fun hij q ↦ prodTrans_symm_of_comm F hFcomm hij q
  let Flim : (Y × (↑(⋃ i, S i) → ℕ)) ≃ₜ (Y × (↑(⋃ i, S i) → ℕ)) :=
    { toFun := glueProdMap F
      invFun := glueProdMap Finv
      left_inv := fun p ↦ by
        refine Prod.ext rfl (funext fun u ↦ ?_)
        let i := (Set.mem_iUnion.mp u.2).choose
        let hi : u.1 ∈ S i := (Set.mem_iUnion.mp u.2).choose_spec
        change (Finv i (prodTrans Y (Set.subset_iUnion S i) (glueProdMap F p))).2 ⟨u.1, hi⟩ = p.2 u
        rw [prodTrans_glueProdMap hdir F hFfst hFcomm i p]
        dsimp [Finv]
        rw [Homeomorph.symm_apply_apply]
        rfl
      right_inv := fun q ↦ by
        refine Prod.ext rfl (funext fun u ↦ ?_)
        let i := (Set.mem_iUnion.mp u.2).choose
        let hi : u.1 ∈ S i := (Set.mem_iUnion.mp u.2).choose_spec
        change (F i (prodTrans Y (Set.subset_iUnion S i) (glueProdMap Finv q))).2 ⟨u.1, hi⟩ = q.2 u
        rw [prodTrans_glueProdMap hdir Finv hFinv_fst hFinv_comm i q]
        dsimp [Finv]
        rw [Homeomorph.apply_symm_apply]
        rfl
      continuous_toFun := continuous_glueProdMap F
      continuous_invFun := continuous_glueProdMap Finv }
  have hUnion := isAdmissible_iUnion hP hK hf hS
  refine ⟨Flim, fun _ ↦ rfl,
    fun i p ↦ prodTrans_glueProdMap hdir F hFfst hFcomm i p, fun u ↦ ?_⟩
  refine Prod.ext (fst_admissibleHomeomorph hUnion u).symm (funext fun b ↦ ?_)
  let i := (Set.mem_iUnion.mp b.2).choose
  let hi : b.1 ∈ S i := (Set.mem_iUnion.mp b.2).choose_spec
  let ui : projSet (S i) P :=
    ⟨prodTrans Y (Set.subset_iUnion S i) u.1,
     prodTrans_mem_projSet (Set.subset_iUnion S i) u.2⟩
  have h1 : (Flim u.1).2 b = (F i ui.1).2 ⟨b.1, hi⟩ := rfl
  rw [h1, hFext i ui]
  have h2 := congr_arg Prod.snd
    (prodTrans_admissibleHomeomorph (Set.subset_iUnion S i) (hS i) hUnion u)
  exact (congr_fun h2 ⟨b.1, hi⟩).symm

end InverseLimitGluing

section SuccessorStep

/-- **Single-step countable extension**: along any inclusion `hBC : B ⊆ C` of $f$-admissible
subsets with `C \ B` countably infinite, any `Y`-preserving autohomeomorphism `FB` extending
`admissibleHomeomorph hB` lifts to a `Y`-preserving autohomeomorphism `FC` extending
`admissibleHomeomorph hC` and commuting with `prodTrans Y hBC`. -/
private theorem exists_homeomorph_step_extending {Y A : Type*} [TopologicalSpace Y]
    (hY : TopologicalSpace.HasZeroDimCompactification Y)
    {P K : Set (Y × (A → ℕ))} (hP : IsCompact P) (hK : IsCompact K)
    {f : P ≃ₜ K} {B C : Set A} (hBC : B ⊆ C)
    (hB : IsAdmissible f B) (hC : IsAdmissible f C)
    (hdiff_cnt : (C \ B).Countable) (hdiff_inf : (C \ B).Infinite)
    (FB : (Y × (B → ℕ)) ≃ₜ (Y × (B → ℕ)))
    (hFBfst : ∀ p : Y × (B → ℕ), (FB p).1 = p.1)
    (hFBext : ∀ u : projSet B P, FB u.1 = (admissibleHomeomorph hB u).1) :
    ∃ FC : (Y × (C → ℕ)) ≃ₜ (Y × (C → ℕ)),
      (∀ p : Y × (C → ℕ), (FC p).1 = p.1) ∧
      (∀ u : projSet C P, FC u.1 = (admissibleHomeomorph hC u).1) ∧
      (∀ p : Y × (C → ℕ), prodTrans Y hBC (FC p) = FB (prodTrans Y hBC p)) := by
  let _ : Countable ↑(C \ B) := hdiff_cnt.to_subtype
  let _ : Infinite ↑(C \ B) := hdiff_inf.to_subtype
  have hYB : TopologicalSpace.HasZeroDimCompactification (Y × (B → ℕ)) :=
    hY.prod (TopologicalSpace.hasZeroDimCompactification_pi_nat B)
  let e : (Y × (C → ℕ)) ≃ₜ ((Y × (B → ℕ)) × (↑(C \ B) → ℕ)) :=
    prodDiffHomeomorph Y hBC
  let PC : Set (Y × (C → ℕ)) := projSet C P
  let KC : Set (Y × (C → ℕ)) := projSet C K
  let P' : Set ((Y × (B → ℕ)) × (↑(C \ B) → ℕ)) := e '' PC
  let K' : Set ((Y × (B → ℕ)) × (↑(C \ B) → ℕ)) := e '' KC
  let eP : PC ≃ₜ P' := e.image PC
  let eK : KC ≃ₜ K' := e.image KC
  let f' : P' ≃ₜ K' := (eP.symm.trans (admissibleHomeomorph hC)).trans eK
  have hf'g : ∀ z : P', FB z.1.1 = (f' z).1.1 := by
    rintro ⟨_, ⟨w, hw, rfl⟩⟩
    have heP : eP.symm ⟨e w, mem_image_of_mem e hw⟩ = ⟨w, hw⟩ :=
      eP.symm_apply_apply ⟨w, hw⟩
    have h1 : (e w).1 = prodTrans Y hBC w := fst_prodDiffHomeomorph hBC w
    change FB (e w).1 = (e (admissibleHomeomorph hC (eP.symm ⟨e w, mem_image_of_mem e hw⟩)).1).1
    rw [heP, h1]
    have h2 : (e (admissibleHomeomorph hC ⟨w, hw⟩).1).1 =
        prodTrans Y hBC (admissibleHomeomorph hC ⟨w, hw⟩).1 :=
      fst_prodDiffHomeomorph hBC _
    rw [h2, prodTrans_admissibleHomeomorph hBC hB hC ⟨w, hw⟩]
    exact hFBext ⟨prodTrans Y hBC w, prodTrans_mem_projSet hBC hw⟩
  obtain ⟨F', hF'g, hF'ext⟩ := exists_homeomorph_prod_countable_extending_isCompact
    hYB ((IsCompact.projSet hP).image e.continuous) ((IsCompact.projSet hK).image e.continuous)
    f' FB hf'g
  let FC : (Y × (C → ℕ)) ≃ₜ (Y × (C → ℕ)) := (e.trans F').trans e.symm
  have hcomm : ∀ p : Y × (C → ℕ), prodTrans Y hBC (FC p) = FB (prodTrans Y hBC p) := by
    intro p
    change prodTrans Y hBC (e.symm (F' (e p))) = FB (prodTrans Y hBC p)
    rw [prodTrans_prodDiffHomeomorph_symm, ← fst_prodDiffHomeomorph hBC p]
    exact (hF'g (e p)).symm
  refine ⟨FC, fun p ↦ ?_, fun u ↦ ?_, hcomm⟩
  · have h1 : (FC p).1 = (FB (prodTrans Y hBC p)).1 := congr_arg Prod.fst (hcomm p)
    exact h1.trans (hFBfst (prodTrans Y hBC p))
  · have heP : eP.symm ⟨e u.1, mem_image_of_mem e u.2⟩ = u := eP.symm_apply_apply u
    have h1 := hF'ext ⟨e u.1, mem_image_of_mem e u.2⟩
    change e.symm (F' (e u.1)) = (admissibleHomeomorph hC u).1
    rw [h1]
    change e.symm (e (admissibleHomeomorph hC (eP.symm ⟨e u.1, mem_image_of_mem e u.2⟩)).1) =
      (admissibleHomeomorph hC u).1
    rw [heP, e.symm_apply_apply]

end SuccessorStep

section TransfiniteTower

/-- Cardinality envelope `max ℵ₀ (card(ξ) + 1)` controlling the size of the `ξ`-th stage of the
transfinite filtration on `κ.ToType`. -/
private noncomputable def stageCardBound {κ : Ordinal} (ξ : κ.ToType) : Cardinal :=
  max Cardinal.aleph0 (((Ordinal.ToType.mk (o := κ)).symm ξ).1.card + 1)

private theorem aleph0_le_stageCardBound {κ : Ordinal} (ξ : κ.ToType) :
    Cardinal.aleph0 ≤ stageCardBound ξ :=
  le_max_left _ _

private theorem stageCardBound_mono {κ : Ordinal} {η ξ : κ.ToType} (h : η ≤ ξ) :
    stageCardBound η ≤ stageCardBound ξ := by
  apply max_le_max le_rfl
  exact add_le_add_left (Ordinal.card_le_card ((Ordinal.ToType.mk (o := κ)).symm.monotone h)) 1

private theorem stageCardBound_lt {A : Type*} [Uncountable A]
    (ξ : (Cardinal.mk A).ord.ToType) :
    stageCardBound ξ < Cardinal.mk A := by
  have haleph0 : Cardinal.aleph0 < Cardinal.mk A := Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable A›
  have hord : ((Ordinal.ToType.mk (o := (Cardinal.mk A).ord)).symm ξ).1 < (Cardinal.mk A).ord :=
    ((Ordinal.ToType.mk (o := (Cardinal.mk A).ord)).symm ξ).2
  have hcard : ((Ordinal.ToType.mk (o := (Cardinal.mk A).ord)).symm ξ).1.card < Cardinal.mk A :=
    Cardinal.lt_ord.mp hord
  exact max_lt haleph0
    (Cardinal.add_lt_of_lt haleph0.le hcard (Cardinal.one_lt_aleph0.trans haleph0))

/-- Downward-closed partial coherent tower of `Y`-preserving autohomeomorphisms over an
increasing family `S : I → Set I` of $f$-admissible coordinate subsets. -/
private structure PartialTower (Y : Type*) [TopologicalSpace Y] {I : Type*} [LinearOrder I]
    (S : I → Set I)
    (P : Set (Y × (I → ℕ))) (K : Set (Y × (I → ℕ))) (f : P ≃ₜ K)
    (hSadm : ∀ a, IsAdmissible f (S a)) where
  carrier : Set I
  downClosed : ∀ {a b : I}, a ≤ b → b ∈ carrier → a ∈ carrier
  homeo : ∀ a ∈ carrier, (Y × (S a → ℕ)) ≃ₜ (Y × (S a → ℕ))
  fst_eq : ∀ a (ha : a ∈ carrier) (p : Y × (S a → ℕ)), (homeo a ha p).1 = p.1
  extends_f : ∀ a (ha : a ∈ carrier) (u : projSet (S a) P),
    homeo a ha u.1 = (admissibleHomeomorph (hSadm a) u).1
  comm : ∀ a b (ha : a ∈ carrier) (hb : b ∈ carrier) (hab : S a ⊆ S b)
    (p : Y × (S b → ℕ)),
    prodTrans Y hab (homeo b hb p) = homeo a ha (prodTrans Y hab p)

/-- Extension order on `PartialTower`: `T₁ ≤ T₂` iff `T₁.carrier ⊆ T₂.carrier` and `T₂.homeo`
agrees with `T₁.homeo` on `T₁.carrier`. -/
private def PartialTower.Le {Y : Type*} [TopologicalSpace Y] {I : Type*} [LinearOrder I]
    {S : I → Set I} {P K : Set (Y × (I → ℕ))} {f : P ≃ₜ K}
    {hSadm : ∀ a, IsAdmissible f (S a)}
    (T₁ T₂ : PartialTower Y S P K f hSadm) : Prop :=
  ∃ hsub : T₁.carrier ⊆ T₂.carrier,
    ∀ a (ha : a ∈ T₁.carrier), T₂.homeo a (hsub ha) = T₁.homeo a ha

/-- **Theorem 1.1 on initial ordinal index types (`arXiv:2205.07105`)**: if `A` is uncountable and
`κ = (Cardinal.mk A).ord`, every `Y`-preserving homeomorphism `f : P ≃ₜ K` between compact subsets
of `Y × (κ.ToType → ℕ)` extends to a `Y`-preserving autohomeomorphism of `Y × (κ.ToType → ℕ)`. -/
theorem exists_homeomorph_uncountable_ord_extending_isCompact.{u, v}
    {Y : Type u} {A : Type v} [TopologicalSpace Y] [Uncountable A]
    (hY : TopologicalSpace.HasZeroDimCompactification Y)
    {P K : Set (Y × ((Cardinal.mk A).ord.ToType → ℕ))}
    (hP : IsCompact P) (hK : IsCompact K)
    (f : P ≃ₜ K) (hf : ∀ z : P, (f z).1.1 = z.1.1) :
    ∃ F : (Y × ((Cardinal.mk A).ord.ToType → ℕ)) ≃ₜ (Y × ((Cardinal.mk A).ord.ToType → ℕ)),
      (∀ p, (F p).1 = p.1) ∧ (∀ z : P, F z.1 = (f z).1) := by
  have _ : T2Space Y := hY.t2Space
  let κ : Ordinal := (Cardinal.mk A).ord
  let I := κ.ToType
  have haleph0 : Cardinal.aleph0 < Cardinal.mk A := Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable A›
  have hIcard : Cardinal.mk I = Cardinal.mk A := Cardinal.mk_ord_toType (Cardinal.mk A)
  have _ : Uncountable I := Cardinal.aleph0_lt_mk_iff.mp (hIcard ▸ haleph0)
  choose B hBmem hBcnt hBadm using
    fun ξ : I ↦ exists_countable_isAdmissible_mem hP hK f hf ξ
  let botI : I := WellFounded.min wellFounded_lt Set.univ Set.univ_nonempty
  have hbot_le : ∀ x : I, botI ≤ x := fun x ↦
    not_lt.mp fun hlt ↦
      WellFounded.not_lt_min wellFounded_lt Set.univ (Set.mem_univ x) hlt
  have hbot_isMin : IsMin botI := fun x _ ↦ hbot_le x
  -- For any subset `S ⊆ I` of cardinality `< #A`, choose a countable $f$-admissible set `extAdm S`
  -- whose difference `extAdm S \ S` is infinite.
  have hex_ext : ∀ S : Set I, Cardinal.mk S < Cardinal.mk A →
      ∃ C : Set I, IsAdmissible f C ∧ C.Countable ∧ (C \ S).Infinite := by
    intro S hScard
    have hcompl_inf : (Set.univ \ S : Set I).Infinite := by
      by_contra hfin
      have hfin' : (Set.univ \ S : Set I).Finite := Set.not_infinite.mp hfin
      have hcompl_lt : Cardinal.mk (Set.univ \ S : Set I) < Cardinal.mk A :=
        (hfin'.lt_aleph0).trans haleph0
      have hsum : Cardinal.mk S + Cardinal.mk (Set.univ \ S : Set I) = Cardinal.mk I := by
        rw [← Set.compl_eq_univ_sdiff]
        exact Cardinal.mk_sum_compl S
      have hlt : Cardinal.mk S + Cardinal.mk (Set.univ \ S : Set I) < Cardinal.mk A :=
        Cardinal.add_lt_of_lt haleph0.le hScard hcompl_lt
      rw [hsum, hIcard] at hlt
      exact lt_irrefl _ hlt
    let _ : Infinite ↑(Set.univ \ S : Set I) := hcompl_inf.to_subtype
    let emb : ℕ ↪ ↑(Set.univ \ S : Set I) := Infinite.natEmbedding _
    let D : Set I := Set.range fun n : ℕ ↦ (emb n).1
    have hDcnt : D.Countable := Set.countable_range _
    have hDsub : D ⊆ Set.univ \ S := by
      rintro _ ⟨n, rfl⟩
      exact (emb n).2
    have hDinf : D.Infinite := by
      refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
      exact emb.injective (Subtype.ext hmn)
    let C : Set I := ⋃ d : D, B d.1
    have _ : Countable D := hDcnt.to_subtype
    refine ⟨C, isAdmissible_iUnion hP hK hf fun d ↦ hBadm d.1,
      Set.countable_iUnion fun d ↦ hBcnt d.1, hDinf.mono fun x hxD ↦ ?_⟩
    exact ⟨Set.mem_iUnion.mpr ⟨⟨x, hxD⟩, hBmem x⟩, (hDsub hxD).2⟩
  let extAdm : Set I → Set I := fun S ↦
    if h : Cardinal.mk S < Cardinal.mk A then (hex_ext S h).choose else Set.univ
  have hextAdm_spec : ∀ {S : Set I} (h : Cardinal.mk S < Cardinal.mk A),
      IsAdmissible f (extAdm S) ∧ (extAdm S).Countable ∧ (extAdm S \ S).Infinite := by
    intro S h
    simp only [extAdm, h, ↓reduceDIte]
    exact (hex_ext S h).choose_spec
  -- Transfinite construction of the filtration `S_stage : I → Set I`.
  let S_stage : I → Set I := WellFounded.fix wellFounded_lt fun ξ ↦
    Order.isSuccLimitRecOn (motive := fun x ↦ (∀ y < x, Set I) → Set I) ξ
      (fun ξ' _ _ ↦ B ξ' ∪ extAdm (B ξ'))
      (fun η hη rec ↦
        let prev := rec η (Order.lt_succ_of_not_isMax hη)
        let base : Set I := prev ∪ B η ∪ B (Order.succ η)
        base ∪ extAdm base)
      (fun ξ' _ rec ↦ ⋃ η : Set.Iio ξ', rec η.1 (Set.mem_Iio.mp η.2))
  have hS_isMin : ∀ {ξ : I}, IsMin ξ → S_stage ξ = B ξ ∪ extAdm (B ξ) := by
    intro ξ hξ
    dsimp only [S_stage]
    rw [WellFounded.fix_eq, Order.isSuccLimitRecOn_of_isMin _ _ _ hξ]
  have hS_succ : ∀ {η : I} (hη : ¬ IsMax η),
      S_stage (Order.succ η) =
        (S_stage η ∪ B η ∪ B (Order.succ η)) ∪
          extAdm (S_stage η ∪ B η ∪ B (Order.succ η)) := by
    intro η hη
    dsimp only [S_stage]
    rw [WellFounded.fix_eq, Order.isSuccLimitRecOn_succ_of_not_isMax _ _ _ hη]
  have hS_limit : ∀ {ξ : I}, Order.IsSuccLimit ξ →
      S_stage ξ = ⋃ η : Set.Iio ξ, S_stage η.1 := by
    intro ξ hξ
    dsimp only [S_stage]
    rw [WellFounded.fix_eq, Order.isSuccLimitRecOn_of_isSuccLimit _ _ _ hξ]
  have hNoMax : NoMaxOrder I := by
    refine ⟨fun ξ ↦ ?_⟩
    let o := ((Ordinal.ToType.mk (o := κ)).symm ξ).1
    have ho : o < κ := ((Ordinal.ToType.mk (o := κ)).symm ξ).2
    have hsucc_lt : Order.succ o < κ :=
      Cardinal.lt_ord.mpr (by
        have hcard : o.card < Cardinal.mk A := Cardinal.lt_ord.mp ho
        have h1 : (Order.succ o).card = o.card + 1 := by
          rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
        rw [h1]
        exact Cardinal.add_lt_of_lt haleph0.le hcard (Cardinal.one_lt_aleph0.trans haleph0))
    refine ⟨Ordinal.ToType.mk ⟨Order.succ o, hsucc_lt⟩, ?_⟩
    rw [← (Ordinal.ToType.mk (o := κ)).apply_symm_apply ξ]
    exact (Ordinal.ToType.mk (o := κ)).strictMono (Order.lt_succ o)
  have hS_cov : (⋃ ξ : I, S_stage ξ) = Set.univ := by
    refine eq_univ_of_forall fun ξ ↦ Set.mem_iUnion.mpr ⟨Order.succ ξ, ?_⟩
    rw [hS_succ (not_isMax ξ)]
    exact Or.inl (Or.inl (Or.inr (hBmem ξ)))
  have hcnt_le : ∀ {S : Set I}, S.Countable → Cardinal.mk S ≤ Cardinal.aleph0 := by
    intro S hS
    let _ : Countable ↑S := hS.to_subtype
    exact Cardinal.mk_le_aleph0
  have hcnt_lt : ∀ {S : Set I}, S.Countable → Cardinal.mk S < Cardinal.mk A := fun hS ↦
    (hcnt_le hS).trans_lt haleph0
  have hS_mono : ∀ {η ξ : I}, η ≤ ξ → S_stage η ⊆ S_stage ξ := by
    intro η ξ
    revert η
    refine wellFounded_lt.induction (C := fun x ↦ ∀ {η : I}, η ≤ x → S_stage η ⊆ S_stage x)
      ξ fun ξ ih η hηξ ↦ ?_
    rcases eq_or_lt_of_le hηξ with rfl | hlt
    · exact Subset.rfl
    · revert ih
      refine Order.isSuccLimitRecOn
        (motive := fun x ↦ ∀ {η : I}, η < x →
          (∀ y < x, ∀ {η' : I}, η' ≤ y → S_stage η' ⊆ S_stage y) → S_stage η ⊆ S_stage x) ξ
        (fun ξ' hξ' η hlt' _ ↦ (not_lt_of_ge (hξ' (le_of_lt hlt')) hlt').elim)
        (fun ζ hζ η hlt' ih' ↦ ?_)
        (fun ξ' hξ' η hlt' _ ↦ ?_)
        hlt
      · rw [hS_succ hζ]
        have hηζ : η ≤ ζ := Order.le_of_lt_succ hlt'
        exact (ih' ζ (Order.lt_succ_of_not_isMax hζ) hηζ).trans
          ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
      · rw [hS_limit hξ']
        exact Set.subset_iUnion (fun x : Set.Iio ξ' ↦ S_stage x.1) ⟨η, hlt'⟩
  have hS_card_bound : ∀ ξ : I, Cardinal.mk (S_stage ξ) ≤ stageCardBound ξ := by
    intro ξ
    refine wellFounded_lt.induction (C := fun x ↦ Cardinal.mk (S_stage x) ≤ stageCardBound x)
      ξ fun ξ ih ↦ ?_
    revert ih
    refine Order.isSuccLimitRecOn
      (motive := fun x ↦ (∀ y < x, Cardinal.mk (S_stage y) ≤ stageCardBound y) →
        Cardinal.mk (S_stage x) ≤ stageCardBound x) ξ
      (fun ξ' hξ' _ ↦ ?_)
      (fun η hη ih' ↦ ?_)
      (fun ξ' hξ' ih' ↦ ?_)
    · rw [hS_isMin hξ']
      have hB_lt : Cardinal.mk (B ξ') < Cardinal.mk A := hcnt_lt (hBcnt ξ')
      have hB_le : Cardinal.mk (B ξ') ≤ stageCardBound ξ' :=
        (hcnt_le (hBcnt ξ')).trans (aleph0_le_stageCardBound ξ')
      have hext_le : Cardinal.mk (extAdm (B ξ')) ≤ stageCardBound ξ' :=
        (hcnt_le (hextAdm_spec hB_lt).2.1).trans (aleph0_le_stageCardBound ξ')
      calc Cardinal.mk ↑((B ξ' : Set I) ∪ extAdm (B ξ'))
          ≤ Cardinal.mk (B ξ') + Cardinal.mk (extAdm (B ξ')) := Cardinal.mk_union_le _ _
        _ ≤ stageCardBound ξ' + stageCardBound ξ' := add_le_add hB_le hext_le
        _ = stageCardBound ξ' := Cardinal.add_eq_self (aleph0_le_stageCardBound ξ')
    · rw [hS_succ hη]
      have hη_lt : η < Order.succ η := Order.lt_succ_of_not_isMax hη
      have hprev_le : Cardinal.mk (S_stage η) ≤ stageCardBound (Order.succ η) :=
        (ih' η hη_lt).trans (stageCardBound_mono hη_lt.le)
      have hB1_le : Cardinal.mk (B η) ≤ stageCardBound (Order.succ η) :=
        (hcnt_le (hBcnt η)).trans (aleph0_le_stageCardBound _)
      have hB2_le : Cardinal.mk (B (Order.succ η)) ≤ stageCardBound (Order.succ η) :=
        (hcnt_le (hBcnt (Order.succ η))).trans (aleph0_le_stageCardBound _)
      let base : Set I := (S_stage η ∪ (B η : Set I)) ∪ (B (Order.succ η) : Set I)
      have hbase_le : Cardinal.mk base ≤ stageCardBound (Order.succ η) := by
        calc Cardinal.mk base
            ≤ Cardinal.mk ↑(S_stage η ∪ (B η : Set I)) + Cardinal.mk (B (Order.succ η)) :=
              Cardinal.mk_union_le _ _
          _ ≤ (Cardinal.mk (S_stage η) + Cardinal.mk (B η)) +
                Cardinal.mk (B (Order.succ η)) :=
              add_le_add_left (Cardinal.mk_union_le _ _) _
          _ ≤ (stageCardBound (Order.succ η) + stageCardBound (Order.succ η)) +
                stageCardBound (Order.succ η) :=
              add_le_add (add_le_add hprev_le hB1_le) hB2_le
          _ = stageCardBound (Order.succ η) := by
              rw [Cardinal.add_eq_self (aleph0_le_stageCardBound _),
                Cardinal.add_eq_self (aleph0_le_stageCardBound _)]
      have hbase_lt : Cardinal.mk base < Cardinal.mk A :=
        hbase_le.trans_lt (stageCardBound_lt _)
      have hext_le : Cardinal.mk (extAdm base) ≤ stageCardBound (Order.succ η) :=
        (hcnt_le (hextAdm_spec hbase_lt).2.1).trans (aleph0_le_stageCardBound _)
      calc Cardinal.mk ↑(base ∪ extAdm base)
          ≤ Cardinal.mk base + Cardinal.mk (extAdm base) := Cardinal.mk_union_le _ _
        _ ≤ stageCardBound (Order.succ η) + stageCardBound (Order.succ η) :=
            add_le_add hbase_le hext_le
        _ = stageCardBound (Order.succ η) :=
            Cardinal.add_eq_self (aleph0_le_stageCardBound _)
    · rw [hS_limit hξ']
      have hIio_le : Cardinal.mk (Set.Iio ξ') ≤ stageCardBound ξ' := by
        let o₀ : Ordinal := ((Ordinal.ToType.mk (o := κ)).symm ξ').1
        let fIio : Set.Iio ξ' → Set.Iio o₀ :=
          fun x ↦ ⟨((Ordinal.ToType.mk (o := κ)).symm x.1).1,
            (Ordinal.ToType.mk (o := κ)).symm.strictMono x.2⟩
        have hfIio_inj : Function.Injective fIio := by
          intro x y hxy
          have hval := congr_arg (Subtype.val : Set.Iio o₀ → Ordinal) hxy
          exact Subtype.ext ((Ordinal.ToType.mk (o := κ)).symm.injective (Subtype.ext hval))
        have hle_lift : Cardinal.lift.{v + 1} (Cardinal.mk (Set.Iio ξ')) ≤
            Cardinal.lift.{v} (Cardinal.mk (Set.Iio o₀)) :=
          Cardinal.lift_mk_le'.mpr ⟨fIio, hfIio_inj⟩
        rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lift] at hle_lift
        have hle1 : Cardinal.mk (Set.Iio ξ') ≤ o₀.card := Cardinal.lift_le.mp hle_lift
        exact hle1.trans (le_self_add.trans (le_max_right _ _))
      calc Cardinal.mk (⋃ η : Set.Iio ξ', S_stage η.1)
          ≤ Cardinal.mk (Set.Iio ξ') * ⨆ η : Set.Iio ξ', Cardinal.mk (S_stage η.1) :=
            Cardinal.mk_iUnion_le _
        _ ≤ stageCardBound ξ' * stageCardBound ξ' := by
            refine mul_le_mul' hIio_le (ciSup_le' fun η ↦ ?_)
            exact (ih' η.1 η.2).trans (stageCardBound_mono η.2.le)
        _ = stageCardBound ξ' :=
            Cardinal.mul_eq_self (aleph0_le_stageCardBound ξ')
  have hS_card_lt : ∀ ξ : I, Cardinal.mk (S_stage ξ) < Cardinal.mk A :=
    fun ξ ↦ (hS_card_bound ξ).trans_lt (stageCardBound_lt ξ)
  have hS_adm : ∀ ξ : I, IsAdmissible f (S_stage ξ) := by
    intro ξ
    refine wellFounded_lt.induction (C := fun x ↦ IsAdmissible f (S_stage x)) ξ fun ξ ih ↦ ?_
    have hadm_union : ∀ {U V : Set I}, IsAdmissible f U → IsAdmissible f V →
        IsAdmissible f (U ∪ V) := by
      intro U V hU hV
      rw [Set.union_eq_iUnion]
      exact isAdmissible_iUnion hP hK hf fun b ↦ Bool.rec hV hU b
    revert ih
    refine Order.isSuccLimitRecOn
      (motive := fun x ↦ (∀ y < x, IsAdmissible f (S_stage y)) → IsAdmissible f (S_stage x)) ξ
      (fun ξ' hξ' _ ↦ ?_)
      (fun η hη ih' ↦ ?_)
      (fun ξ' hξ' ih' ↦ ?_)
    · rw [hS_isMin hξ']
      have hB_lt : Cardinal.mk (B ξ') < Cardinal.mk A := hcnt_lt (hBcnt ξ')
      exact hadm_union (hBadm ξ') (hextAdm_spec hB_lt).1
    · rw [hS_succ hη]
      have hη_lt : η < Order.succ η := Order.lt_succ_of_not_isMax hη
      let base : Set I := (S_stage η ∪ (B η : Set I)) ∪ (B (Order.succ η) : Set I)
      have hbase_adm : IsAdmissible f base :=
        hadm_union (hadm_union (ih' η hη_lt) (hBadm η)) (hBadm (Order.succ η))
      have hbase_lt : Cardinal.mk base < Cardinal.mk A :=
        (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt haleph0.le
            ((Cardinal.mk_union_le _ _).trans_lt
              (Cardinal.add_lt_of_lt haleph0.le (hS_card_lt η) (hcnt_lt (hBcnt η))))
            (hcnt_lt (hBcnt (Order.succ η))))
      exact hadm_union hbase_adm (hextAdm_spec hbase_lt).1
    · rw [hS_limit hξ']
      exact isAdmissible_iUnion hP hK hf fun η : Set.Iio ξ' ↦ ih' η.1 η.2
  have hS_bot_cnt : (S_stage botI).Countable := by
    rw [hS_isMin hbot_isMin]
    exact (hBcnt botI).union (hextAdm_spec (hcnt_lt (hBcnt botI))).2.1
  have hS_bot_inf : (S_stage botI).Infinite := by
    rw [hS_isMin hbot_isMin]
    exact (hextAdm_spec (hcnt_lt (hBcnt botI))).2.2.mono fun _ hx ↦ Or.inr (Set.sdiff_subset hx)
  have hS_diff_cnt : ∀ {η : I} (hη : ¬ IsMax η),
      (S_stage (Order.succ η) \ S_stage η).Countable := by
    intro η hη
    rw [hS_succ hη]
    let base : Set I := S_stage η ∪ B η ∪ B (Order.succ η)
    have hbase_lt : Cardinal.mk base < Cardinal.mk A :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt haleph0.le
          ((Cardinal.mk_union_le _ _).trans_lt
            (Cardinal.add_lt_of_lt haleph0.le (hS_card_lt η) (hcnt_lt (hBcnt η))))
          (hcnt_lt (hBcnt (Order.succ η))))
    refine (((hBcnt η).union (hBcnt (Order.succ η))).union (hextAdm_spec hbase_lt).2.1).mono ?_
    rintro x ⟨((hx | hx) | hx) | hx, hxnot⟩
    · exact (hxnot hx).elim
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hS_diff_inf : ∀ {η : I} (hη : ¬ IsMax η),
      (S_stage (Order.succ η) \ S_stage η).Infinite := by
    intro η hη
    rw [hS_succ hη]
    let base : Set I := S_stage η ∪ B η ∪ B (Order.succ η)
    have hbase_lt : Cardinal.mk base < Cardinal.mk A :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt haleph0.le
          ((Cardinal.mk_union_le _ _).trans_lt
            (Cardinal.add_lt_of_lt haleph0.le (hS_card_lt η) (hcnt_lt (hBcnt η))))
          (hcnt_lt (hBcnt (Order.succ η))))
    refine (hextAdm_spec hbase_lt).2.2.mono ?_
    rintro x ⟨hxext, hxnotbase⟩
    exact ⟨Or.inr hxext, fun hxη ↦ hxnotbase (Or.inl (Or.inl hxη))⟩
  -- Build a globally defined compatible family of extending autohomeomorphisms over `{S_stage a}`
  -- via Zorn's lemma on downward-closed partial coherent towers.
  let TowerObj := PartialTower Y S_stage P K f hS_adm
  let leT : TowerObj → TowerObj → Prop := PartialTower.Le
  have hleT_refl : ∀ T : TowerObj, leT T T := fun _ ↦ ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  have hleT_trans : ∀ {T₁ T₂ T₃ : TowerObj}, leT T₁ T₂ → leT T₂ T₃ → leT T₁ T₃ :=
    fun ⟨h12, heq12⟩ ⟨h23, heq23⟩ ↦
      ⟨h12.trans h23, fun a ha ↦ (heq23 a (h12 ha)).trans (heq12 a ha)⟩
  -- Base partial tower on `{botI}`.
  let _ : Countable ↑(S_stage botI) := hS_bot_cnt.to_subtype
  let _ : Infinite ↑(S_stage botI) := hS_bot_inf.to_subtype
  have hex0 := exists_homeomorph_prod_countable_extending_isCompact
    hY (IsCompact.projSet hP) (IsCompact.projSet hK)
    (admissibleHomeomorph (hS_adm botI)) (Homeomorph.refl Y)
    (fun u ↦ (fst_admissibleHomeomorph (hS_adm botI) u).symm)
  let T0 : TowerObj :=
    { carrier := {botI}
      downClosed := fun {a b} hab hb ↦ by
        rw [Set.mem_singleton_iff] at hb ⊢
        subst hb
        exact le_antisymm hab (hbot_le a)
      homeo := fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ hex0.choose
      fst_eq := fun a ha p ↦ by
        obtain rfl : a = botI := Set.mem_singleton_iff.mp ha
        exact (hex0.choose_spec.1 p).symm
      extends_f := fun a ha u ↦ by
        obtain rfl : a = botI := Set.mem_singleton_iff.mp ha
        exact hex0.choose_spec.2 u
      comm := fun a b ha hb hab p ↦ by
        obtain rfl : a = botI := Set.mem_singleton_iff.mp ha
        obtain rfl : b = botI := Set.mem_singleton_iff.mp hb
        rfl }
  -- Every nonempty chain of partial towers has an upper bound (their union).
  have hchain_ub : ∀ c : Set TowerObj, IsChain leT c → c.Nonempty →
      ∃ ub : TowerObj, ∀ T ∈ c, leT T ub := by
    intro c hc ⟨Tbase, hTbase⟩
    let D : Set I := ⋃ T : c, T.1.carrier
    have hexT : ∀ {a : I}, a ∈ D → ∃ T : c, a ∈ T.1.carrier := fun ha ↦
      Set.mem_iUnion.mp ha
    have hagree : ∀ (T₁ T₂ : c) (a : I) (ha₁ : a ∈ T₁.1.carrier) (ha₂ : a ∈ T₂.1.carrier),
        T₁.1.homeo a ha₁ = T₂.1.homeo a ha₂ := by
      intro T₁ T₂ a ha₁ ha₂
      by_cases hT12 : T₁ = T₂
      · subst hT12
        rfl
      · rcases hc T₁.2 T₂.2 (fun h ↦ hT12 (Subtype.ext h)) with ⟨hsub, heq⟩ | ⟨hsub, heq⟩
        · exact (heq a ha₁).symm
        · exact heq a ha₂
    let ub : TowerObj :=
      { carrier := D
        downClosed := fun {a b} hab hb ↦ by
          obtain ⟨T, hTb⟩ := hexT hb
          exact Set.mem_iUnion.mpr ⟨T, T.1.downClosed hab hTb⟩
        homeo := fun a ha ↦ (hexT ha).choose.1.homeo a (hexT ha).choose_spec
        fst_eq := fun a ha p ↦
          (hexT ha).choose.1.fst_eq a (hexT ha).choose_spec p
        extends_f := fun a ha u ↦
          (hexT ha).choose.1.extends_f a (hexT ha).choose_spec u
        comm := fun a b ha hb hab p ↦ by
          let Ta := (hexT ha).choose
          let Tb := (hexT hb).choose
          by_cases hTab : Ta = Tb
          · have ha_Tb : a ∈ Tb.1.carrier := hTab ▸ (hexT ha).choose_spec
            have h2 : Ta.1.homeo a (hexT ha).choose_spec = Tb.1.homeo a ha_Tb :=
              hagree Ta Tb a (hexT ha).choose_spec ha_Tb
            rw [h2]
            exact Tb.1.comm a b ha_Tb (hexT hb).choose_spec hab p
          · rcases hc Ta.2 Tb.2 (fun h ↦ hTab (Subtype.ext h)) with ⟨hsub, heq⟩ | ⟨hsub, heq⟩
            · have h2 : Ta.1.homeo a (hexT ha).choose_spec =
                  Tb.1.homeo a (hsub (hexT ha).choose_spec) :=
                (heq a (hexT ha).choose_spec).symm
              rw [h2]
              exact Tb.1.comm a b (hsub (hexT ha).choose_spec) (hexT hb).choose_spec hab p
            · have h1 : Tb.1.homeo b (hexT hb).choose_spec =
                  Ta.1.homeo b (hsub (hexT hb).choose_spec) :=
                (heq b (hexT hb).choose_spec).symm
              rw [h1]
              exact Ta.1.comm a b (hexT ha).choose_spec (hsub (hexT hb).choose_spec) hab p }
    refine ⟨ub, fun T hTc ↦ ⟨fun a ha ↦ Set.mem_iUnion.mpr ⟨⟨T, hTc⟩, ha⟩, fun a ha ↦ ?_⟩⟩
    have haD : a ∈ D := Set.mem_iUnion.mpr ⟨⟨T, hTc⟩, ha⟩
    exact hagree (hexT haD).choose ⟨T, hTc⟩ a (hexT haD).choose_spec ha
  let _ : Preorder TowerObj :=
    { le := leT
      le_refl := hleT_refl
      le_trans := fun _ _ _ ↦ hleT_trans }
  let _ : Nonempty TowerObj := ⟨T0⟩
  obtain ⟨Tmax, hTmax⟩ :=
    zorn_le_nonempty fun c hc hne ↦ hchain_ub c hc hne
  -- Helper: extending a downward-closed partial tower by one element `ξ ∉ T.carrier`
  -- containing all `a < ξ` contradicts maximality of `Tmax`.
  have extend_one : ∀ (T : TowerObj) (ξ : I) (hξ_not : ξ ∉ T.carrier)
      (hpred : ∀ a < ξ, a ∈ T.carrier)
      (Fξ : (Y × (S_stage ξ → ℕ)) ≃ₜ (Y × (S_stage ξ → ℕ)))
      (hFξ_fst : ∀ p, (Fξ p).1 = p.1)
      (hFξ_ext : ∀ u : projSet (S_stage ξ) P,
        Fξ u.1 = (admissibleHomeomorph (hS_adm ξ) u).1)
      (hFξ_comm : ∀ a (ha : a < ξ) (p : Y × (S_stage ξ → ℕ)),
        prodTrans Y (hS_mono ha.le) (Fξ p) =
          T.homeo a (hpred a ha) (prodTrans Y (hS_mono ha.le) p)),
      ∃ T' : TowerObj, leT T T' ∧ ¬ leT T' T := by
    intro T ξ hξ_not hpred Fξ hFξ_fst hFξ_ext hFξ_comm
    let D' : Set I := insert ξ T.carrier
    have hD'_down : ∀ {a b : I}, a ≤ b → b ∈ D' → a ∈ D' := by
      intro a b hab hb
      rcases Set.mem_insert_iff.mp hb with hbeq | hbT
      · obtain rfl := hbeq.symm
        rcases eq_or_lt_of_le hab with haeq | hlt
        · rw [haeq]
          exact Set.mem_insert ξ T.carrier
        · exact Set.mem_insert_of_mem ξ (hpred a hlt)
      · exact Set.mem_insert_of_mem ξ (T.downClosed hab hbT)
    let homeo' : ∀ a ∈ D', (Y × (S_stage a → ℕ)) ≃ₜ (Y × (S_stage a → ℕ)) :=
      fun a ha ↦ if hax : a = ξ then hax ▸ Fξ else T.homeo a (Set.mem_of_mem_insert_of_ne ha hax)
    have homeo'_self : homeo' ξ (Set.mem_insert ξ T.carrier) = Fξ := by
      simp [homeo']
    have homeo'_of_mem : ∀ {a : I} (ha : a ∈ T.carrier),
        homeo' a (Set.mem_insert_of_mem ξ ha) = T.homeo a ha := by
      intro a ha
      have hne : a ≠ ξ := fun h ↦ hξ_not (h ▸ ha)
      dsimp only [homeo']
      rw [dite_eq_right_of_eq_false (eq_false hne)]
    let T' : TowerObj :=
      { carrier := D'
        downClosed := hD'_down
        homeo := homeo'
        fst_eq := fun a ha p ↦ by
          rcases Set.mem_insert_iff.mp ha with haeq | haT
          · obtain rfl := haeq.symm
            rw [homeo'_self]
            exact hFξ_fst p
          · rw [homeo'_of_mem haT]
            exact T.fst_eq a haT p
        extends_f := fun a ha u ↦ by
          rcases Set.mem_insert_iff.mp ha with haeq | haT
          · obtain rfl := haeq.symm
            rw [homeo'_self]
            exact hFξ_ext u
          · rw [homeo'_of_mem haT]
            exact T.extends_f a haT u
        comm := fun a b ha hb hab p ↦ by
          rcases Set.mem_insert_iff.mp ha with haeq | haT <;>
            rcases Set.mem_insert_iff.mp hb with hbeq | hbT
          · obtain rfl := haeq.symm
            obtain rfl := hbeq.symm
            rw [homeo'_self, prodTrans_refl, prodTrans_refl]
          · obtain rfl := haeq.symm
            have hb_lt_ξ : b < ξ := by
              by_contra hle
              rw [not_lt] at hle
              exact hξ_not (T.downClosed hle hbT)
            have hS_eq : S_stage b = S_stage ξ := Subset.antisymm (hS_mono hb_lt_ξ.le) hab
            rw [homeo'_self, homeo'_of_mem hbT]
            have h1 := hFξ_comm b hb_lt_ξ (prodTrans Y hab p)
            set hsub1' : S_stage b ⊆ S_stage ξ := hS_mono hb_lt_ξ.le
            set hsub2' : S_stage ξ ⊆ S_stage b := hab
            clear_value hsub1' hsub2'
            clear hFξ_fst hFξ_ext hFξ_comm homeo'_self homeo'_of_mem homeo'
            revert Fξ p hsub1' hsub2' h1
            rw [← hS_eq]
            intro Fξ p hsub1' hsub2' h1
            rw [prodTrans_refl, prodTrans_refl] at h1 ⊢
            exact h1.symm
          · obtain rfl := hbeq.symm
            have ha_lt_ξ : a < ξ := by
              by_contra hle
              rw [not_lt] at hle
              exact hξ_not (T.downClosed hle haT)
            rw [homeo'_self, homeo'_of_mem haT]
            exact hFξ_comm a ha_lt_ξ p
          · rw [homeo'_of_mem haT, homeo'_of_mem hbT]
            exact T.comm a b haT hbT hab p }
    refine ⟨T', ⟨fun a ha ↦ Set.mem_insert_of_mem ξ ha, fun a ha ↦ homeo'_of_mem ha⟩, ?_⟩
    rintro ⟨hsub, _⟩
    exact hξ_not (hsub (Set.mem_insert ξ T.carrier))
  -- Show `Tmax.carrier = Set.univ`.
  have hTmax_univ : Tmax.carrier = Set.univ := by
    by_contra hne
    have hcompl_ne : (Set.univ \ Tmax.carrier).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Set.univ \ Tmax.carrier := ⟨trivial, hx⟩
      rw [hemp] at this
      exact this
    let ξ : I := WellFounded.min wellFounded_lt (Set.univ \ Tmax.carrier) hcompl_ne
    have hξ_mem : ξ ∈ Set.univ \ Tmax.carrier :=
      WellFounded.min_mem wellFounded_lt (Set.univ \ Tmax.carrier) hcompl_ne
    have hξ_not : ξ ∉ Tmax.carrier := hξ_mem.2
    have hpred : ∀ a < ξ, a ∈ Tmax.carrier := by
      intro a ha
      by_contra ha_not
      exact WellFounded.not_lt_min wellFounded_lt (Set.univ \ Tmax.carrier) ⟨trivial, ha_not⟩ ha
    refine Order.isSuccLimitRecOn
      (motive := fun x ↦ ∀ (hx_not : x ∉ Tmax.carrier) (hpred' : ∀ a < x, a ∈ Tmax.carrier), False)
      ξ
      (fun ξ' hξ' hx_not _ ↦ by
        have hξbot : ξ' = botI := le_antisymm (hξ' (hbot_le ξ')) (hbot_le ξ')
        subst hξbot
        obtain ⟨T', hle1, hle2⟩ := extend_one Tmax botI hx_not
          (fun a ha ↦ (not_lt_of_ge (hbot_le a) ha).elim)
          hex0.choose (fun p ↦ (hex0.choose_spec.1 p).symm) hex0.choose_spec.2
          (fun a ha _ ↦ (not_lt_of_ge (hbot_le a) ha).elim)
        exact hle2 (hTmax hle1))
      (fun η hη hx_not hpred' ↦ by
        have hη_lt : η < Order.succ η := Order.lt_succ_of_not_isMax hη
        have hηT : η ∈ Tmax.carrier := hpred' η hη_lt
        have hstep := exists_homeomorph_step_extending hY hP hK
          (hS_mono hη_lt.le) (hS_adm η) (hS_adm (Order.succ η))
          (hS_diff_cnt hη) (hS_diff_inf hη)
          (Tmax.homeo η hηT) (Tmax.fst_eq η hηT) (Tmax.extends_f η hηT)
        obtain ⟨T', hle1, hle2⟩ := extend_one Tmax (Order.succ η) hx_not hpred'
          hstep.choose hstep.choose_spec.1 hstep.choose_spec.2.1
          (fun a ha p ↦ by
            have ha_le_η : a ≤ η := Order.le_of_lt_succ ha
            have h1 : prodTrans Y (hS_mono ha.le) (hstep.choose p) =
                prodTrans Y (hS_mono ha_le_η)
                  (prodTrans Y (hS_mono hη_lt.le) (hstep.choose p)) := by
              rw [prodTrans_comp]
            rw [h1, hstep.choose_spec.2.2 p,
              Tmax.comm a η (hpred' a ha) hηT (hS_mono ha_le_η), prodTrans_comp])
        exact hle2 (hTmax hle1))
      (fun ξ' hξ' hx_not hpred' ↦ by
        have hdir : ∀ a b : Set.Iio ξ', ∃ c : Set.Iio ξ',
            S_stage a.1 ⊆ S_stage c.1 ∧ S_stage b.1 ⊆ S_stage c.1 := fun a b ↦
          ⟨⟨max a.1 b.1, Set.mem_Iio.mpr (max_lt a.2 b.2)⟩,
            hS_mono (le_max_left _ _), hS_mono (le_max_right _ _)⟩
        have hglue := exists_homeomorph_iUnion_of_compatible hP hK hf hdir
          (fun a : Set.Iio ξ' ↦ hS_adm a.1)
          (fun a : Set.Iio ξ' ↦ Tmax.homeo a.1 (hpred' a.1 a.2))
          (fun a p ↦ Tmax.fst_eq a.1 (hpred' a.1 a.2) p)
          (fun a u ↦ Tmax.extends_f a.1 (hpred' a.1 a.2) u)
          (fun {a b} hab p ↦ Tmax.comm a.1 b.1 (hpred' a.1 a.2) (hpred' b.1 b.2) hab p)
        let eLim : (Y × (S_stage ξ' → ℕ)) ≃ₜ (Y × (↑(⋃ a : Set.Iio ξ', S_stage a.1) → ℕ)) :=
          (Homeomorph.refl Y).prodCongr
            (@Homeomorph.piCongrLeft _ _ (fun _ ↦ ℕ) _ (subtypeEquivOfEq (hS_limit hξ')))
        let Fξ' : (Y × (S_stage ξ' → ℕ)) ≃ₜ (Y × (S_stage ξ' → ℕ)) :=
          (eLim.trans hglue.choose).trans eLim.symm
        obtain ⟨T', hle1, hle2⟩ := extend_one Tmax ξ' hx_not hpred' Fξ'
          (fun p ↦ hglue.choose_spec.1 (eLim p))
          (fun u ↦ by
            let u' : projSet (⋃ a : Set.Iio ξ', S_stage a.1) P :=
              ⟨eLim u.1, by
                rcases u with ⟨_, ⟨z, hz, rfl⟩⟩
                exact ⟨z, hz, rfl⟩⟩
            have h1 := hglue.choose_spec.2.2 u'
            have hadm_eq :
                (admissibleHomeomorph (hS_adm ξ') u).1 =
                  eLim.symm (admissibleHomeomorph
                    (isAdmissible_iUnion hP hK hf
                      fun a : Set.Iio ξ' ↦ hS_adm a.1) u').1 := by
              apply eLim.injective
              rw [eLim.apply_symm_apply]
              exact congr_arg Subtype.val
                (congr_fun
                  (admissibleHomeomorph_unique
                    (isAdmissible_iUnion hP hK hf fun a : Set.Iio ξ' ↦ hS_adm a.1)
                    (g := fun w ↦ ⟨eLim (admissibleHomeomorph (hS_adm ξ')
                      ⟨eLim.symm w.1, by
                        rcases w with ⟨_, ⟨z, hz, rfl⟩⟩
                        exact ⟨z, hz, rfl⟩⟩).1, by
                      rcases w with ⟨_, ⟨z, hz, rfl⟩⟩
                      exact ⟨(f ⟨z, hz⟩).1, (f ⟨z, hz⟩).2,
                        (congr_arg (fun q ↦ eLim q.1)
                          (admissibleHomeomorph_prodProj (hS_adm ξ') ⟨z, hz⟩)).symm⟩⟩)
                    (fun z ↦ Subtype.ext (congr_arg (fun q ↦ eLim q.1)
                      (admissibleHomeomorph_prodProj (hS_adm ξ') z))))
                  u')
            change eLim.symm (hglue.choose (eLim u.1)) =
              (admissibleHomeomorph (hS_adm ξ') u).1
            rw [h1, hadm_eq])
          (fun a ha p ↦ hglue.choose_spec.2.1 ⟨a, ha⟩ (eLim p))
        exact hle2 (hTmax hle1))
      hξ_not hpred
  -- Glue the entire family `{ Tmax.homeo a : a : I }` over `⋃ ξ : I, S_stage ξ = Set.univ`.
  have hmem_all : ∀ a : I, a ∈ Tmax.carrier := fun a ↦ by
    rw [hTmax_univ]
    exact Set.mem_univ a
  have hdir_all : ∀ a b : I, ∃ c : I, S_stage a ⊆ S_stage c ∧ S_stage b ⊆ S_stage c :=
    fun a b ↦ ⟨max a b, hS_mono (le_max_left a b), hS_mono (le_max_right a b)⟩
  obtain ⟨Funion, hFunion_fst, _, hFunion_ext⟩ :=
    exists_homeomorph_iUnion_of_compatible hP hK hf hdir_all hS_adm
      (fun a ↦ Tmax.homeo a (hmem_all a))
      (fun a p ↦ Tmax.fst_eq a (hmem_all a) p)
      (fun a u ↦ Tmax.extends_f a (hmem_all a) u)
      (fun {a b} hab p ↦ Tmax.comm a b (hmem_all a) (hmem_all b) hab p)
  let eTop : (Y × (I → ℕ)) ≃ₜ (Y × (↑(⋃ ξ : I, S_stage ξ) → ℕ)) :=
    (Homeomorph.refl Y).prodCongr
      (@Homeomorph.piCongrLeft _ _ (fun _ ↦ ℕ) _
        ((Equiv.Set.univ I).symm.trans (subtypeEquivOfEq hS_cov).symm))
  let F : (Y × (I → ℕ)) ≃ₜ (Y × (I → ℕ)) := (eTop.trans Funion).trans eTop.symm
  refine ⟨F, fun p ↦ ?_, fun z ↦ ?_⟩
  · change (eTop.symm (Funion (eTop p))).1 = p.1
    exact hFunion_fst (eTop p)
  · let uTop : projSet (⋃ ξ : I, S_stage ξ) P :=
      ⟨eTop z.1, ⟨z.1, z.2, rfl⟩⟩
    have h1 := hFunion_ext uTop
    have hadm_univ := isAdmissible_iUnion hP hK hf hS_adm
    have h2 : (admissibleHomeomorph hadm_univ uTop).1 = eTop (f z).1 :=
      congr_arg Subtype.val (admissibleHomeomorph_prodProj hadm_univ z)
    change eTop.symm (Funion (eTop z.1)) = (f z).1
    rw [h1, h2, eTop.symm_apply_apply]

end TransfiniteTower

end Papers.arxiv_2205_07105
