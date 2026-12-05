module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.MatroidExchanges
public import Papers.arxiv_2212_00508.UnweightedBFS
import Mathlib.Data.Finset.SymmDiff

/-!
# Cunningham Layer Monotonicity and Dead-End Persistence

This module proves the core matroid-exchange monotonicity and dead-end persistence invariants
for blocking-flow phases in Cunningham (1986) / Chakrabarty et al. (2019), reusing
`lemma_new_edges` from `Papers.«arxiv-2212.00508».MatroidExchanges` and
`IsShortestExchAugWalk.augment` from `CslibFrontier.Algorithms.Lean.Matroid.Intersection`.

## Main definitions

* `LayerPot`: 1-Lipschitz layer-potential invariant for an independent set `I` relative to a
  frozen BFS distance labeling `dist : α → Option ℕ` and even target distance `L`.
* `IsLayeredAugPath`: an `X₁(I)`-to-`X₂(I)` path advancing strictly one layer per arc
  (`dist p[i] = some i` for `0 ≤ i ≤ L`).

## Main results

* `LayerPot.of_bfsValid`: initializes `LayerPot` from a completed `unweightedBfsProg` run.
* `IsLayeredAugPath.isShortest`: every layered augmenting path is a shortest augmenting walk.
* `augment_preserves_layerPot`: augmenting `I` along a layered path `p` preserves `LayerPot`,
  shrinks both `X₁` and `X₂`, and preserves dead-end vertices (any new forward arc from `u ∉ p`
  at layer `d` to layer `d + 1` requires an old arc from `u` to `p[d + 1]`).
-/

public section

namespace Papers.arxiv_2212_00508

open Cslib Cslib.Algorithms.Lean.Matroid
open scoped symmDiff

section LayerMonotonicity

variable {α : Type} [DecidableEq α]

/-- Layer-potential invariant maintained across all augmentations in a single blocking-flow phase
of target distance `L` (`L % 2 = 0`) relative to the frozen initial BFS distance `dist`. -/
structure LayerPot (M₁ M₂ : Matroid α) (V : Finset α) (dist : α → Option ℕ) (L : ℕ)
    (I : Finset α) : Prop where
  hIsub : I ⊆ V
  hIind : IsCommonIndep M₁ M₂ I
  hsrc : ∀ x, IsExchSource M₁ V I x → dist x = some 0
  hsink : ∀ x, IsExchSink M₂ V I x → ∀ d, dist x = some d → L ≤ d
  harc : ∀ u v d, IsExchArc M₁ M₂ V I u v → dist u = some d →
    ∃ d', dist v = some d' ∧ d' ≤ d + 1

/-- A path `p` in `H(M₁, M₂, I)` starting in `X₁(I)`, ending in `X₂(I)`, and advancing strictly
from layer `0` to layer `L` (`dist p[i] = some i`). -/
structure IsLayeredAugPath (M₁ M₂ : Matroid α) (V : Finset α) (dist : α → Option ℕ) (L : ℕ)
    (I : Finset α) (p : List α) : Prop where
  hwalk : IsExchAugWalk M₁ M₂ V I p
  hlen : p.length = L + 1
  hdist : ∀ i (hi : i < p.length), dist (p[i]'hi) = some i

theorem LayerPot.of_bfsValid {M₁ M₂ : Matroid α} {V I : Finset α} {dist : α → Option ℕ} {L : ℕ}
    (hIV : I ⊆ V) (hI : IsCommonIndep M₁ M₂ I) (hb : BfsValid M₁ M₂ V I dist)
    (hmin : ∀ t, IsExchSink M₂ V I t → ∀ d, dist t = some d → L ≤ d) :
    LayerPot M₁ M₂ V dist L I := by
  have hb' := bfsValid_iff.mp hb
  exact ⟨hIV, hI, fun x hx ↦ (hb'.1 x).mpr hx, hmin, hb'.2.2⟩

/-- Any walk from `X₁(I)` under `LayerPot` satisfies `dist (p.getLast) ≤ p.length - 1`. -/
theorem LayerPot.walk_dist_le {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ} {L : ℕ}
    {I : Finset α} (hp : LayerPot M₁ M₂ V dist L I) :
    ∀ q : List α, ∀ hne : q ≠ [],
      IsExchSource M₁ V I (q.head hne) → IsExchWalk M₁ M₂ V I q →
      ∃ d, dist (q.getLast hne) = some d ∧ d + 1 ≤ q.length := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro hne; exact absurd rfl hne
  | append_singleton q y ih =>
    intro hne hsrc hwalk
    by_cases hq : q = []
    · subst hq
      simp only [List.nil_append, List.head_cons, List.getLast_singleton, List.length_singleton]
        at hsrc ⊢
      exact ⟨0, hp.hsrc y hsrc, le_rfl⟩
    · have hsrc_q : IsExchSource M₁ V I (q.head hq) := by
        rwa [List.head_append_of_ne_nil hq] at hsrc
      have hchain_app : List.IsChain (IsExchArc M₁ M₂ V I) (q ++ [y]) := hwalk.2
      have hchain_q : List.IsChain (IsExchArc M₁ M₂ V I) q := by
        rw [List.isChain_append] at hchain_app; exact hchain_app.1
      have hwalk_q : IsExchWalk M₁ M₂ V I q :=
        ⟨fun z hz ↦ hwalk.1 z (List.mem_append_left _ hz), hchain_q⟩
      obtain ⟨dq, hdq, hdq_le⟩ := ih hq hsrc_q hwalk_q
      have harc : IsExchArc M₁ M₂ V I (q.getLast hq) y := by
        rw [List.isChain_append] at hchain_app
        exact hchain_app.2.2 (q.getLast hq) (by simp [List.getLast?_eq_some_getLast hq])
          y (by simp)
      obtain ⟨dy, hdy, hdy_le⟩ := hp.harc (q.getLast hq) y dq harc hdq
      refine ⟨dy, by simpa using hdy, ?_⟩
      simp only [List.length_append, List.length_singleton]; omega

/-- Under `LayerPot`, every `X₁(I)`-to-`X₂(I)` walk has length `≥ L + 1`. -/
theorem LayerPot.augWalk_length_ge {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ} {L : ℕ}
    {I : Finset α} (hp : LayerPot M₁ M₂ V dist L I)
    {q : List α} (hq : IsExchAugWalk M₁ M₂ V I q) : L + 1 ≤ q.length := by
  obtain ⟨hne, hsrc, hsink, hwalk⟩ := hq
  obtain ⟨d, hd, hdle⟩ := hp.walk_dist_le q hne hsrc hwalk
  have hLd := hp.hsink (q.getLast hne) hsink d hd
  omega

/-- Every layered augmenting path of length `L + 1` is a shortest augmenting walk. -/
theorem IsLayeredAugPath.isShortest {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ}
    {L : ℕ} {I : Finset α} {p : List α}
    (hpot : LayerPot M₁ M₂ V dist L I) (hl : IsLayeredAugPath M₁ M₂ V dist L I p) :
    IsShortestExchAugWalk M₁ M₂ V I p :=
  ⟨hl.hwalk, fun _ hq ↦ hl.hlen.symm ▸ hpot.augWalk_length_ge hq⟩

/-- Every vertex of a shortest augmenting path of length `L + 1` satisfies
`i % 2 = 0 ↔ p[i] ∉ I`. -/
private lemma layered_mem_I_iff {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ}
    {L : ℕ} {I : Finset α} {p : List α}
    (hl : IsLayeredAugPath M₁ M₂ V dist L I p) :
    ∀ i (hi : i < p.length), i % 2 = 0 ↔ p[i]'hi ∉ I := by
  obtain ⟨⟨hne, hsrc, -, -, hchain⟩, -, -⟩ := hl
  intro i
  induction i with
  | zero =>
    intro hi
    have hhead : p[0]'hi = p.head hne := (List.head_eq_getElem hne).symm
    rw [hhead]
    exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hsrc.1).2, fun _ ↦ rfl⟩
  | succ i ih =>
    intro hi
    have hi' : i < p.length := Nat.lt_of_succ_lt hi
    have harc : IsExchArc M₁ M₂ V I (p[i]'hi') (p[i + 1]'hi) :=
      List.isChain_iff_getElem.mp hchain i hi
    have hprev := ih hi'
    rcases harc with ⟨huI, hvVI, -⟩ | ⟨huVI, hvI, -⟩
    · have hodd : i % 2 ≠ 0 := fun h0 ↦ hprev.mp h0 huI
      exact ⟨fun _ ↦ (Finset.mem_sdiff.mp hvVI).2, fun _ ↦ by omega⟩
    · have heven : i % 2 = 0 := hprev.mpr (Finset.mem_sdiff.mp huVI).2
      exact ⟨fun h0 ↦ by omega, fun hnot ↦ absurd hvI hnot⟩

/-- Every layered augmenting path has no duplicate vertices. -/
theorem IsLayeredAugPath.nodup {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ}
    {L : ℕ} {I : Finset α} {p : List α} (hl : IsLayeredAugPath M₁ M₂ V dist L I p) :
    p.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  have h1 := hl.hdist i hi
  have h2 := hl.hdist j hj
  rw [heq] at h1
  exact Fin.ext (Option.some.inj (h1.symm.trans h2))

omit [DecidableEq α] in
private lemma closure_eq_of_indep_subset_card {M : Matroid α} {A B : Finset α}
    (hA : M.Indep (A : Set α)) (hB : M.Indep (B : Set α))
    (hsub : (B : Set α) ⊆ M.closure (A : Set α)) (hcard : B.card = A.card) :
    M.closure (B : Set α) = M.closure (A : Set α) := by
  have hcl_sub : M.closure (B : Set α) ⊆ M.closure (A : Set α) :=
    M.closure_subset_closure_of_subset_closure hsub
  refine Set.Subset.antisymm hcl_sub ?_
  have heq_rk : M.eRk (B : Set α) = M.eRk (A : Set α) := by
    rw [hB.eRk_eq_encard, hA.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
      Set.encard_coe_eq_coe_finsetCard, hcard]
  have hfin : M.IsRkFinite (B : Set α) := M.isRkFinite_of_finite B.finite_toSet
  have h1 : M.closure (B : Set α) = M.closure (M.closure (A : Set α)) := by
    apply hfin.closure_eq_closure_of_subset_of_eRk_ge_eRk
    · exact hsub
    · rw [M.eRk_closure_eq, heq_rk]
  rw [M.closure_closure] at h1
  exact h1.symm.subset

private lemma symmDiff_eq_sdiff_union_M1 {I : Finset α} {p : List α} {m : ℕ}
    (hlen : p.length = 2 * m + 1)
    (hpar : ∀ i (hi : i < p.length), i % 2 = 0 ↔ p[i]'hi ∉ I) :
    let y₀ := p[0]'(by omega)
    let b : Fin m → α := fun i ↦ p[2 * i.1 + 1]'(by omega)
    let a : Fin m → α := fun i ↦ p[2 * i.1 + 2]'(by omega)
    I ∆ p.toFinset = ((insert y₀ I \ Finset.univ.image b) ∪ Finset.univ.image a) := by
  intro y₀ b a
  have hmem_p : ∀ z, z ∈ p ↔ z = y₀ ∨ (∃ i : Fin m, b i = z) ∨ (∃ i : Fin m, a i = z) := by
    intro z
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Or.inl rfl
      · by_cases hev : k % 2 = 0
        · right; right; exact ⟨⟨(k - 2) / 2, by omega⟩, by dsimp only [a]; congr 1; omega⟩
        · right; left; exact ⟨⟨k / 2, by omega⟩, by dsimp only [b]; congr 1; omega⟩
    · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨2 * i.1 + 1, by omega, rfl⟩
      · exact ⟨2 * i.1 + 2, by omega, rfl⟩
  have hy₀_notI : y₀ ∉ I := (hpar 0 (by omega)).mp rfl
  have hb_inI : ∀ i : Fin m, b i ∈ I := fun i ↦
    not_not.mp fun h ↦ by have := (hpar (2 * i.1 + 1) (by omega)).mpr h; omega
  have ha_notI : ∀ i : Fin m, a i ∉ I := fun i ↦ (hpar (2 * i.1 + 2) (by omega)).mp (by omega)
  have hby₀ : ∀ i : Fin m, b i ≠ y₀ := fun i h ↦ hy₀_notI (h ▸ hb_inI i)
  ext z
  simp only [Finset.mem_symmDiff, List.mem_toFinset, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, hmem_p]
  constructor
  · rintro (⟨hzI, hnotp⟩ | ⟨hpz, hznotI⟩)
    · left; refine ⟨Or.inr hzI, ?_⟩
      rintro ⟨i, rfl⟩; exact hnotp (Or.inr (Or.inl ⟨i, rfl⟩))
    · rcases hpz with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · left; exact ⟨Or.inl rfl, fun ⟨j, hj⟩ ↦ hby₀ j hj⟩
      · exact absurd (hb_inI i) hznotI
      · right; exact ⟨i, rfl⟩
  · rintro (⟨rfl | hzI, hnotb⟩ | ⟨i, rfl⟩)
    · right; exact ⟨Or.inl rfl, hy₀_notI⟩
    · left; refine ⟨hzI, ?_⟩
      rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hy₀_notI hzI
      · exact hnotb ⟨i, rfl⟩
      · exact ha_notI i hzI
    · right; exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), ha_notI i⟩

private lemma symmDiff_eq_sdiff_union_M2 {I : Finset α} {p : List α} {m : ℕ}
    (hlen : p.length = 2 * m + 1)
    (hpar : ∀ i (hi : i < p.length), i % 2 = 0 ↔ p[i]'hi ∉ I) :
    let ym := p[2 * m]'(by omega)
    let b : Fin m → α := fun i ↦ p[2 * (m - i.1) - 1]'(by omega)
    let a : Fin m → α := fun i ↦ p[2 * (m - i.1) - 2]'(by omega)
    I ∆ p.toFinset = ((insert ym I \ Finset.univ.image b) ∪ Finset.univ.image a) := by
  intro ym b a
  have hmem_p : ∀ z, z ∈ p ↔ z = ym ∨ (∃ i : Fin m, b i = z) ∨ (∃ i : Fin m, a i = z) := by
    intro z
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, rfl⟩
      by_cases hkm : k = 2 * m
      · subst hkm; exact Or.inl rfl
      · by_cases hev : k % 2 = 0
        · right; right; exact ⟨⟨m - 1 - k / 2, by omega⟩, by dsimp only [a]; congr 1; omega⟩
        · right; left; exact ⟨⟨m - 1 - k / 2, by omega⟩, by dsimp only [b]; congr 1; omega⟩
    · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨2 * m, by omega, rfl⟩
      · exact ⟨2 * (m - i.1) - 1, by omega, rfl⟩
      · exact ⟨2 * (m - i.1) - 2, by omega, rfl⟩
  have hym_notI : ym ∉ I := (hpar (2 * m) (by omega)).mp (by omega)
  have hb_inI : ∀ i : Fin m, b i ∈ I := fun i ↦
    not_not.mp fun h ↦ by have := (hpar (2 * (m - i.1) - 1) (by omega)).mpr h; omega
  have ha_notI : ∀ i : Fin m, a i ∉ I := fun i ↦ (hpar (2 * (m - i.1) - 2) (by omega)).mp (by omega)
  have hbym : ∀ i : Fin m, b i ≠ ym := fun i h ↦ hym_notI (h ▸ hb_inI i)
  ext z
  simp only [Finset.mem_symmDiff, List.mem_toFinset, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, hmem_p]
  constructor
  · rintro (⟨hzI, hnotp⟩ | ⟨hpz, hznotI⟩)
    · left; refine ⟨Or.inr hzI, ?_⟩
      rintro ⟨i, rfl⟩; exact hnotp (Or.inr (Or.inl ⟨i, rfl⟩))
    · rcases hpz with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · left; exact ⟨Or.inl rfl, fun ⟨j, hj⟩ ↦ hbym j hj⟩
      · exact absurd (hb_inI i) hznotI
      · right; exact ⟨i, rfl⟩
  · rintro (⟨rfl | hzI, hnotb⟩ | ⟨i, rfl⟩)
    · right; exact ⟨Or.inl rfl, hym_notI⟩
    · left; refine ⟨hzI, ?_⟩
      rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hym_notI hzI
      · exact hnotb ⟨i, rfl⟩
      · exact ha_notI i hzI
    · right; exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), ha_notI i⟩

private lemma insert_indep_of_notMem_closure {M : Matroid α} {I : Finset α} {x : α}
    (hI : M.Indep (I : Set α)) (hxE : x ∈ M.E) (hxcl : x ∉ M.closure (I : Set α)) :
    M.Indep ((insert x I : Finset α) : Set α) := by
  simpa [Finset.coe_insert] using hI.insert_indep_iff.mpr (Or.inl ⟨hxE, hxcl⟩)

private lemma mem_closure_of_not_insert_indep {M : Matroid α} {I : Finset α} {x : α}
    (hI : M.Indep (I : Set α)) (hxE : x ∈ M.E)
    (hnot : ¬ M.Indep ((insert x I : Finset α) : Set α)) :
    x ∈ M.closure (I : Set α) := by
  by_contra hcl
  exact hnot (insert_indep_of_notMem_closure hI hxE hcl)

private lemma indep_insert_erase_insert {M : Matroid α} {I : Finset α} {y₀ b a : α}
    (hS : M.Indep ((insert y₀ I : Finset α) : Set α)) (hbI : b ∈ I) (hy₀I : y₀ ∉ I)
    (ha_cl : a ∈ M.closure (I : Set α)) (haI : a ∉ I)
    (hba : M.Indep ((insert a (I.erase b) : Finset α) : Set α)) :
    M.Indep ((insert a ((insert y₀ I).erase b) : Finset α) : Set α) := by
  have hby₀ : b ≠ y₀ := fun h ↦ hy₀I (h ▸ hbI)
  have hI_ind : M.Indep (I : Set α) :=
    hS.subset (Finset.coe_subset.mpr (Finset.subset_insert y₀ I))
  have hcl_eq : M.closure ((insert a (I.erase b) : Finset α) : Set α) = M.closure (I : Set α) := by
    exact closure_eq_of_indep_subset_card hI_ind hba
      (by
        intro z hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | ⟨-, hzI⟩
        · exact ha_cl
        · exact M.subset_closure_of_subset' Set.Subset.rfl hI_ind.subset_ground
            (Finset.mem_coe.mpr hzI))
      (by
        rw [Finset.card_insert_of_notMem (fun h ↦ haI (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hbI])
  have hy₀_not_cl : y₀ ∉ M.closure (I : Set α) := by
    rcases (hI_ind.insert_indep_iff.mp (by simpa [Finset.coe_insert] using hS)) with ⟨-, hnot⟩ | hin
    · exact hnot
    · exact absurd (Finset.mem_coe.mp hin) hy₀I
  have hy₀E : y₀ ∈ M.E := hS.subset_ground (by simp)
  have hadd := insert_indep_of_notMem_closure hba hy₀E (hcl_eq.symm ▸ hy₀_not_cl)
  have hset : insert y₀ (insert a (I.erase b)) = insert a ((insert y₀ I).erase b) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact Or.inr ⟨hby₀.symm, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, Or.inr h2⟩
    · rintro (rfl | ⟨h1, rfl | h2⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  rwa [hset] at hadd

private lemma indep_insert_erase_of_insert {M : Matroid α} {I : Finset α} {y₀ b a : α}
    (hba : M.Indep ((insert a ((insert y₀ I).erase b) : Finset α) : Set α)) :
    M.Indep ((insert a (I.erase b) : Finset α) : Set α) := by
  have hsub : insert a (I.erase b) ⊆ insert a ((insert y₀ I).erase b) := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
    rcases hz with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, Or.inr h2⟩
  exact hba.subset (Finset.coe_subset.mpr hsub)

/-- **Main Layer-Monotonicity & Dead-End Persistence Theorem (Cunningham 1986; Chakrabarty et al.
2019)**: augmenting `I` along a layered path `p` of length `L + 1` (`L = 2m`) preserves `LayerPot`,
shrinks `X₁` and `X₂`, and ensures that any new forward arc `(u, v)` from `u ∉ p` at layer `d < L`
to layer `d + 1` implies an existing arc `(u, p[d + 1])` in `H(M₁, M₂, I)`. -/
theorem augment_preserves_layerPot
    {M₁ M₂ : Matroid α} {V : Finset α} {dist : α → Option ℕ} {L : ℕ} {I : Finset α} {p : List α}
    (hV₁ : M₁.E = (V : Set α)) (hV₂ : M₂.E = (V : Set α)) (hLeven : L % 2 = 0)
    (hpot : LayerPot M₁ M₂ V dist L I) (hl : IsLayeredAugPath M₁ M₂ V dist L I p) :
    let I' := I ∆ p.toFinset
    I'.card = I.card + 1 ∧
    LayerPot M₁ M₂ V dist L I' ∧
    (∀ x, IsExchSource M₁ V I' x → IsExchSource M₁ V I x) ∧
    (∀ x, IsExchSink M₂ V I' x → IsExchSink M₂ V I x) ∧
    (∀ u v d (hdL : d < L), u ∉ p → dist u = some d → dist v = some (d + 1) →
      IsExchArc M₁ M₂ V I' u v →
      IsExchArc M₁ M₂ V I u v ∨
        IsExchArc M₁ M₂ V I u (p[d + 1]'(hl.hlen.symm ▸ Nat.add_lt_add_right hdL 1))) := by
  set I' := I ∆ p.toFinset
  have hshort : IsShortestExchAugWalk M₁ M₂ V I p := hl.isShortest hpot
  obtain ⟨hI'sub, hI'ind, hI'card⟩ := hshort.augment hpot.hIsub
  have hpar := layered_mem_I_iff hl
  set m := L / 2
  have hL2m : L = 2 * m := by omega
  have hplen : p.length = 2 * m + 1 := by have := hl.hlen; omega
  obtain ⟨⟨hne, hsrc₀, hsink₀, hwalk₀⟩, -, hdist_p⟩ := hl
  set y₀ := p[0]'(by omega)
  set ym := p[2 * m]'(by omega)
  have hy₀_eq : y₀ = p.head hne := (List.head_eq_getElem hne).symm
  have hym_eq : ym = p.getLast hne := by
    dsimp only [ym]; rw [List.getLast_eq_getElem]; congr 1; omega
  have hy₀_src : IsExchSource M₁ V I y₀ := hy₀_eq ▸ hsrc₀
  have hym_sink : IsExchSink M₂ V I ym := hym_eq ▸ hsink₀
  have hy₀_notI : y₀ ∉ I := (Finset.mem_sdiff.mp hy₀_src.1).2
  have hym_notI : ym ∉ I := (Finset.mem_sdiff.mp hym_sink.1).2
  have hS₁_ind : M₁.Indep ((insert y₀ I : Finset α) : Set α) := hy₀_src.2
  have hS₂_ind : M₂.Indep ((insert ym I : Finset α) : Set α) := hym_sink.2
  -- Closure preservation for `M₁` (`M₁.closure I' = M₁.closure (insert y₀ I) ⊇ M₁.closure I`).
  have hI'_sub_cl₁ : (I' : Set α) ⊆ M₁.closure ((insert y₀ I : Finset α) : Set α) := by
    intro z hz
    have hz' := Finset.mem_coe.mp hz
    have hzE : z ∈ M₁.E := hV₁ ▸ Finset.mem_coe.mpr (hI'sub hz')
    rw [Finset.mem_symmDiff, List.mem_toFinset] at hz'
    rcases hz' with ⟨hzI, -⟩ | ⟨hzp, hznotI⟩
    · exact M₁.subset_closure_of_subset' Set.Subset.rfl hS₁_ind.subset_ground
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzI))
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzp
      by_cases hk0 : k = 0
      · subst hk0
        exact M₁.subset_closure_of_subset' Set.Subset.rfl hS₁_ind.subset_ground
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      · have hnot_src : ¬ IsExchSource M₁ V I (p[k]'hk) := fun hs ↦ by
          have := hpot.hsrc _ hs; rw [hdist_p k hk] at this; have := Option.some.inj this; omega
        have hnot_ind : ¬ M₁.Indep ((insert (p[k]'hk) I : Finset α) : Set α) := fun hi ↦
          hnot_src ⟨Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem hk), hznotI⟩, hi⟩
        have hclI := mem_closure_of_not_insert_indep hpot.hIind.indep_left hzE hnot_ind
        exact M₁.closure_subset_closure (Finset.coe_subset.mpr (Finset.subset_insert y₀ I)) hclI
  have hcl₁_eq : M₁.closure (I' : Set α) = M₁.closure ((insert y₀ I : Finset α) : Set α) :=
    closure_eq_of_indep_subset_card hS₁_ind hI'ind.indep_left hI'_sub_cl₁
      (by rw [hI'card, Finset.card_insert_of_notMem hy₀_notI])
  have hsrc_shrink : ∀ x, IsExchSource M₁ V I' x → IsExchSource M₁ V I x := by
    intro x hx
    have hxV : x ∈ V := (Finset.mem_sdiff.mp hx.1).1
    have hxE : x ∈ M₁.E := hV₁ ▸ Finset.mem_coe.mpr hxV
    have hxnotcl' : x ∉ M₁.closure (I' : Set α) := by
      rcases hI'ind.indep_left.insert_indep_iff.mp (by simpa only [Finset.coe_insert] using hx.2)
        with ⟨-, hnot⟩ | hin
      · exact hnot
      · exact absurd (Finset.mem_coe.mp hin) (Finset.mem_sdiff.mp hx.1).2
    have hxnotcl : x ∉ M₁.closure (I : Set α) := fun h ↦
      hxnotcl' (hcl₁_eq ▸ M₁.closure_subset_closure
        (Finset.coe_subset.mpr (Finset.subset_insert y₀ I)) h)
    have hxnotI : x ∉ I := fun h ↦
      hxnotcl (M₁.subset_closure_of_subset' Set.Subset.rfl hpot.hIind.indep_left.subset_ground
        (Finset.mem_coe.mpr h))
    exact ⟨Finset.mem_sdiff.mpr ⟨hxV, hxnotI⟩,
      insert_indep_of_notMem_closure hpot.hIind.indep_left hxE hxnotcl⟩
  -- Closure preservation for `M₂` (`M₂.closure I' = M₂.closure (insert ym I) ⊇ M₂.closure I`).
  have hI'_sub_cl₂ : (I' : Set α) ⊆ M₂.closure ((insert ym I : Finset α) : Set α) := by
    intro z hz
    have hz' := Finset.mem_coe.mp hz
    have hzE : z ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr (hI'sub hz')
    rw [Finset.mem_symmDiff, List.mem_toFinset] at hz'
    rcases hz' with ⟨hzI, -⟩ | ⟨hzp, hznotI⟩
    · exact M₂.subset_closure_of_subset' Set.Subset.rfl hS₂_ind.subset_ground
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzI))
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzp
      by_cases hkm : k = 2 * m
      · subst hkm
        exact M₂.subset_closure_of_subset' Set.Subset.rfl hS₂_ind.subset_ground
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      · have hnot_sink : ¬ IsExchSink M₂ V I (p[k]'hk) := fun hs ↦ by
          have := hpot.hsink _ hs k (hdist_p k hk); omega
        have hnot_ind : ¬ M₂.Indep ((insert (p[k]'hk) I : Finset α) : Set α) := fun hi ↦
          hnot_sink ⟨Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem hk), hznotI⟩, hi⟩
        have hclI := mem_closure_of_not_insert_indep hpot.hIind.indep_right hzE hnot_ind
        exact M₂.closure_subset_closure (Finset.coe_subset.mpr (Finset.subset_insert ym I)) hclI
  have hcl₂_eq : M₂.closure (I' : Set α) = M₂.closure ((insert ym I : Finset α) : Set α) :=
    closure_eq_of_indep_subset_card hS₂_ind hI'ind.indep_right hI'_sub_cl₂
      (by rw [hI'card, Finset.card_insert_of_notMem hym_notI])
  have hsink_shrink : ∀ x, IsExchSink M₂ V I' x → IsExchSink M₂ V I x := by
    intro x hx
    have hxV : x ∈ V := (Finset.mem_sdiff.mp hx.1).1
    have hxE : x ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr hxV
    have hxnotcl' : x ∉ M₂.closure (I' : Set α) := by
      rcases hI'ind.indep_right.insert_indep_iff.mp (by simpa only [Finset.coe_insert] using hx.2)
        with ⟨-, hnot⟩ | hin
      · exact hnot
      · exact absurd (Finset.mem_coe.mp hin) (Finset.mem_sdiff.mp hx.1).2
    have hxnotcl : x ∉ M₂.closure (I : Set α) := fun h ↦
      hxnotcl' (hcl₂_eq ▸ M₂.closure_subset_closure
        (Finset.coe_subset.mpr (Finset.subset_insert ym I)) h)
    have hxnotI : x ∉ I := fun h ↦
      hxnotcl (M₂.subset_closure_of_subset' Set.Subset.rfl hpot.hIind.indep_right.subset_ground
        (Finset.mem_coe.mpr h))
    exact ⟨Finset.mem_sdiff.mpr ⟨hxV, hxnotI⟩,
      insert_indep_of_notMem_closure hpot.hIind.indep_right hxE hxnotcl⟩
  -- Apply `lemma_new_edges` to `M₁`-arcs of `I'`.
  let b₁ : Fin m → α := fun i ↦ p[2 * i.1 + 1]'(by omega)
  let a₁ : Fin m → α := fun i ↦ p[2 * i.1 + 2]'(by omega)
  have hI'_eq₁ : I' = (insert y₀ I \ Finset.univ.image b₁) ∪ Finset.univ.image a₁ :=
    symmDiff_eq_sdiff_union_M1 hplen hpar
  have hb₁_mem : ∀ i : Fin m, b₁ i ∈ insert y₀ I := fun i ↦
    Finset.mem_insert_of_mem (not_not.mp fun h ↦ by
      have := (hpar (2 * i.1 + 1) (by omega)).mpr h; omega)
  have ha₁_notI : ∀ i : Fin m, a₁ i ∉ I := fun i ↦ (hpar (2 * i.1 + 2) (by omega)).mp (by omega)
  have ha₁_notS : ∀ i : Fin m, a₁ i ∉ insert y₀ I := fun i h ↦ by
    rcases Finset.mem_insert.mp h with heq | hin
    · have h1 := hdist_p (2 * i.1 + 2) (by omega); have h2 := hdist_p 0 (by omega)
      dsimp only [a₁, y₀] at heq
      rw [heq] at h1; have := Option.some.inj (h1.symm.trans h2); omega
    · exact ha₁_notI i hin
  have ha₁_cl : ∀ i : Fin m, a₁ i ∈ M₁.closure (I : Set α) := fun i ↦ by
    have hnot_src : ¬ IsExchSource M₁ V I (a₁ i) := fun hs ↦ by
      have := hpot.hsrc _ hs; rw [hdist_p (2 * i.1 + 2) (by omega)] at this
      have := Option.some.inj this; omega
    have hV : a₁ i ∈ V := hwalk₀.1 _ (List.getElem_mem (by omega))
    exact mem_closure_of_not_insert_indep hpot.hIind.indep_left (hV₁ ▸ Finset.mem_coe.mpr hV)
      (fun hi ↦ hnot_src ⟨Finset.mem_sdiff.mpr ⟨hV, ha₁_notI i⟩, hi⟩)
  have hdiag₁ : ∀ i : Fin m, M₁.Indep ((insert (a₁ i) ((insert y₀ I).erase (b₁ i)) : Finset α) :
      Set α) := fun i ↦ by
    have harc := List.isChain_iff_getElem.mp hwalk₀.2 (2 * i.1 + 1) (by omega)
    have hbI : b₁ i ∈ I := not_not.mp fun h ↦ by
      have := (hpar (2 * i.1 + 1) (by omega)).mpr h; omega
    rcases harc with ⟨-, -, hind⟩ | ⟨hnot, -, -⟩
    · exact indep_insert_erase_insert hS₁_ind hbI hy₀_notI (ha₁_cl i) (ha₁_notI i) hind
    · exact absurd hbI (Finset.mem_sdiff.mp hnot).2
  have hno₁ : ∀ i j : Fin m, i < j →
      ¬ M₁.Indep ((insert (a₁ j) ((insert y₀ I).erase (b₁ i)) : Finset α) : Set α) :=
    fun i j hij hind ↦ by
      have hbI : b₁ i ∈ I := not_not.mp fun h ↦ by
        have := (hpar (2 * i.1 + 1) (by omega)).mpr h; omega
      have hindI := indep_insert_erase_of_insert hind
      have harc : IsExchArc M₁ M₂ V I (b₁ i) (a₁ j) :=
        Or.inl ⟨hbI, Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem (by omega)), ha₁_notI j⟩,
          hindI⟩
      obtain ⟨d', hd', hd'le⟩ := hpot.harc (b₁ i) (a₁ j) (2 * i.1 + 1) harc (hdist_p _ _)
      rw [hdist_p (2 * j.1 + 2) (by omega)] at hd'
      have := Option.some.inj hd'; omega
  -- Apply `lemma_new_edges` to `M₂`-arcs of `I'`.
  let b₂ : Fin m → α := fun i ↦ p[2 * (m - i.1) - 1]'(by omega)
  let a₂ : Fin m → α := fun i ↦ p[2 * (m - i.1) - 2]'(by omega)
  have hI'_eq₂ : I' = (insert ym I \ Finset.univ.image b₂) ∪ Finset.univ.image a₂ :=
    symmDiff_eq_sdiff_union_M2 hplen hpar
  have hb₂_mem : ∀ i : Fin m, b₂ i ∈ insert ym I := fun i ↦
    Finset.mem_insert_of_mem (not_not.mp fun h ↦ by
      have := (hpar (2 * (m - i.1) - 1) (by omega)).mpr h; omega)
  have ha₂_notI : ∀ i : Fin m, a₂ i ∉ I := fun i ↦
    (hpar (2 * (m - i.1) - 2) (by omega)).mp (by omega)
  have ha₂_notS : ∀ i : Fin m, a₂ i ∉ insert ym I := fun i h ↦ by
    rcases Finset.mem_insert.mp h with heq | hin
    · have h1 := hdist_p (2 * (m - i.1) - 2) (by omega); have h2 := hdist_p (2 * m) (by omega)
      dsimp only [a₂, ym] at heq
      rw [heq] at h1; have := Option.some.inj (h1.symm.trans h2); omega
    · exact ha₂_notI i hin
  have ha₂_cl : ∀ i : Fin m, a₂ i ∈ M₂.closure (I : Set α) := fun i ↦ by
    have hnot_sink : ¬ IsExchSink M₂ V I (a₂ i) := fun hs ↦ by
      have := hpot.hsink _ hs (2 * (m - i.1) - 2) (hdist_p _ _); omega
    have hV : a₂ i ∈ V := hwalk₀.1 _ (List.getElem_mem (by omega))
    exact mem_closure_of_not_insert_indep hpot.hIind.indep_right (hV₂ ▸ Finset.mem_coe.mpr hV)
      (fun hi ↦ hnot_sink ⟨Finset.mem_sdiff.mpr ⟨hV, ha₂_notI i⟩, hi⟩)
  have hdiag₂ : ∀ i : Fin m, M₂.Indep ((insert (a₂ i) ((insert ym I).erase (b₂ i)) : Finset α) :
      Set α) := fun i ↦ by
    have harc := List.isChain_iff_getElem.mp hwalk₀.2 (2 * (m - i.1) - 2) (by omega)
    have hbI : b₂ i ∈ I := not_not.mp fun h ↦ by
      have := (hpar (2 * (m - i.1) - 1) (by omega)).mpr h; omega
    have hidx : 2 * (m - i.1) - 2 + 1 = 2 * (m - i.1) - 1 := by omega
    rcases harc with ⟨hI1, -, -⟩ | ⟨-, -, hind⟩
    · exact absurd hI1 (ha₂_notI i)
    · have hind' : M₂.Indep ((insert (a₂ i) (I.erase (b₂ i)) : Finset α) : Set α) := by
        simpa [a₂, b₂, hidx] using hind
      exact indep_insert_erase_insert hS₂_ind hbI hym_notI (ha₂_cl i) (ha₂_notI i) hind'
  have hno₂ : ∀ i j : Fin m, i < j →
      ¬ M₂.Indep ((insert (a₂ j) ((insert ym I).erase (b₂ i)) : Finset α) : Set α) :=
    fun i j hij hind ↦ by
      have hbI : b₂ i ∈ I := not_not.mp fun h ↦ by
        have := (hpar (2 * (m - i.1) - 1) (by omega)).mpr h; omega
      have hindI := indep_insert_erase_of_insert hind
      have harc : IsExchArc M₁ M₂ V I (a₂ j) (b₂ i) :=
        Or.inr ⟨Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem (by omega)), ha₂_notI j⟩,
          hbI, hindI⟩
      obtain ⟨d', hd', hd'le⟩ := hpot.harc (a₂ j) (b₂ i) (2 * (m - j.1) - 2) harc (hdist_p _ _)
      rw [hdist_p (2 * (m - i.1) - 1) (by omega)] at hd'
      have := Option.some.inj hd'; omega
  -- Helper: `M₁`-arc analysis for `u ∈ I'`, `v ∈ V \ I'`.
  have hm1_arc : ∀ u v d, u ∈ I' → v ∈ V \ I' →
      M₁.Indep ((insert v (I'.erase u) : Finset α) : Set α) → dist u = some d →
      (∃ d', dist v = some d' ∧ d' ≤ d + 1) ∧
      (∀ hdL : d < L, u ∉ p → dist v = some (d + 1) →
        IsExchArc M₁ M₂ V I u v ∨ IsExchArc M₁ M₂ V I u (p[d + 1]'(by omega))) := by
    intro u v d huI' hvVI' hind hdu
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hvVI').1
    have hvnotI' : v ∉ I' := (Finset.mem_sdiff.mp hvVI').2
    by_cases huy₀ : u = y₀
    · -- `u = y₀`: `M₁.closure (I'.erase y₀) = M₁.closure I`, so `v ∈ X₁(I)` (`dist v = some 0`).
      subst huy₀
      have hdu0 : d = 0 := Option.some.inj (hdu.symm.trans (hdist_p 0 (by omega)))
      have hy₀_in_I' : y₀ ∈ I' := by
        rw [Finset.mem_symmDiff, List.mem_toFinset]
        exact Or.inr ⟨List.getElem_mem (by omega), hy₀_notI⟩
      have hsub_clI : ((I'.erase y₀ : Finset α) : Set α) ⊆ M₁.closure (I : Set α) := by
        intro z hz
        have hze := Finset.mem_coe.mp hz
        have hzy₀ := (Finset.mem_erase.mp hze).1
        have hzI' := (Finset.mem_erase.mp hze).2
        rw [Finset.mem_symmDiff, List.mem_toFinset] at hzI'
        rcases hzI' with ⟨hzI, -⟩ | ⟨hzp, hznotI⟩
        · exact M₁.subset_closure_of_subset' Set.Subset.rfl hpot.hIind.indep_left.subset_ground
            (Finset.mem_coe.mpr hzI)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzp
          have hk0 : k ≠ 0 := fun h0 ↦ hzy₀ (by subst h0; rfl)
          have hnot_src : ¬ IsExchSource M₁ V I (p[k]'hk) := fun hs ↦ by
            have := hpot.hsrc _ hs; rw [hdist_p k hk] at this
            have := Option.some.inj this; omega
          have hzE : p[k]'hk ∈ M₁.E := hV₁ ▸ Finset.mem_coe.mpr (hwalk₀.1 _ (List.getElem_mem hk))
          exact mem_closure_of_not_insert_indep hpot.hIind.indep_left hzE (fun hi ↦
            hnot_src ⟨Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem hk), hznotI⟩, hi⟩)
      have hcl_er : M₁.closure ((I'.erase y₀ : Finset α) : Set α) = M₁.closure (I : Set α) :=
        closure_eq_of_indep_subset_card hpot.hIind.indep_left
          (hI'ind.indep_left.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
          hsub_clI (by rw [Finset.card_erase_of_mem hy₀_in_I', hI'card]; omega)
      have hv_notcl : v ∉ M₁.closure (I : Set α) := by
        rw [← hcl_er]
        have her_ind := hI'ind.indep_left.subset (Finset.coe_subset.mpr (Finset.erase_subset y₀ I'))
        rcases her_ind.insert_indep_iff.mp (by simpa [Finset.coe_insert] using hind) with
          ⟨-, hnot⟩ | hin
        · exact hnot
        · exact absurd (Finset.mem_of_mem_erase (Finset.mem_coe.mp hin)) hvnotI'
      have hv_notI : v ∉ I := fun h ↦
        hv_notcl (M₁.subset_closure_of_subset' Set.Subset.rfl hpot.hIind.indep_left.subset_ground
          (Finset.mem_coe.mpr h))
      have hv_src : IsExchSource M₁ V I v :=
        ⟨Finset.mem_sdiff.mpr ⟨hvV, hv_notI⟩,
         insert_indep_of_notMem_closure hpot.hIind.indep_left
           (hV₁ ▸ Finset.mem_coe.mpr hvV) hv_notcl⟩
      have hdv0 : dist v = some 0 := hpot.hsrc v hv_src
      exact ⟨⟨0, hdv0, by omega⟩, fun _ hunotp _ ↦ absurd (List.getElem_mem (by omega)) hunotp⟩
    · -- `u ≠ y₀`: apply `lemma_new_edges` to `S = insert y₀ I`.
      by_cases hdirect :
          v ∉ insert y₀ I ∧ M₁.Indep ((insert v ((insert y₀ I).erase u) : Finset α) : Set α)
      · have hv_notI : v ∉ I := fun h ↦ hdirect.1 (Finset.mem_insert_of_mem h)
        by_cases huI : u ∈ I
        · have hindI : M₁.Indep ((insert v (I.erase u) : Finset α) : Set α) := by
            refine hdirect.2.subset (Finset.coe_subset.mpr ?_)
            intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
            rcases hz with rfl | ⟨h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, Or.inr h2⟩
          have harc : IsExchArc M₁ M₂ V I u v :=
            Or.inl ⟨huI, Finset.mem_sdiff.mpr ⟨hvV, hv_notI⟩, hindI⟩
          exact ⟨hpot.harc u v d harc hdu, fun _ _ _ ↦ Or.inl harc⟩
        · have hu_notS : u ∉ insert y₀ I := fun h ↦
            (Finset.mem_insert.mp h).elim huy₀ huI
          have hindS : M₁.Indep ((insert v (insert y₀ I) : Finset α) : Set α) := by
            simpa [Finset.erase_eq_of_notMem hu_notS] using hdirect.2
          have hindI : M₁.Indep ((insert v I : Finset α) : Set α) :=
            hindS.subset (Finset.coe_subset.mpr
              (Finset.insert_subset_insert v (Finset.subset_insert y₀ I)))
          have hdv0 : dist v = some 0 := hpot.hsrc v ⟨Finset.mem_sdiff.mpr ⟨hvV, hv_notI⟩, hindI⟩
          have hup : u ∈ p := by
            rw [Finset.mem_symmDiff, List.mem_toFinset] at huI'
            exact huI'.elim (fun h ↦ absurd h.1 huI) And.left
          exact ⟨⟨0, hdv0, by omega⟩, fun _ hunotp _ ↦ absurd hup hunotp⟩
      · have hor : v ∈ insert y₀ I ∨
            ¬ M₁.Indep ((insert v ((insert y₀ I).erase u) : Finset α) : Set α) := by
          tauto
        obtain ⟨ℓ, k, hℓk, hk_or, hℓ_or⟩ :=
          lemma_new_edges hS₁_ind ha₁_notS hb₁_mem hdiag₁ hno₁
            (hI'_eq₁ ▸ huI') (hI'_eq₁ ▸ hvnotI') (hI'_eq₁ ▸ hind) hor
        have hk_bound : 2 * k.1 + 2 ≤ d + 1 ∧
            (u ∉ p → IsExchArc M₁ M₂ V I u (a₁ k)) := by
          rcases hk_or with haku | ⟨huS, hku_ind⟩
          · have hd_eq : d = 2 * k.1 + 2 := by
              have := hdist_p (2 * k.1 + 2) (by omega)
              rw [show p[2 * k.1 + 2]'(by omega) = u from haku, hdu] at this
              exact Option.some.inj this
            have hup : u ∈ p := haku ▸ List.getElem_mem (by omega)
            exact ⟨by omega, fun hunotp ↦ absurd hup hunotp⟩
          · have huI : u ∈ I := (Finset.mem_insert.mp huS).resolve_left huy₀
            have hindI : M₁.Indep ((insert (a₁ k) (I.erase u) : Finset α) : Set α) :=
              indep_insert_erase_of_insert hku_ind
            have harc : IsExchArc M₁ M₂ V I u (a₁ k) :=
              Or.inl ⟨huI,
                Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem (by omega)), ha₁_notI k⟩,
                hindI⟩
            obtain ⟨da, hda, hdale⟩ := hpot.harc u (a₁ k) d harc hdu
            rw [hdist_p (2 * k.1 + 2) (by omega)] at hda
            have := Option.some.inj hda
            exact ⟨by omega, fun _ ↦ harc⟩
        have hℓ_bound : ∃ d', dist v = some d' ∧ d' ≤ 2 * ℓ.1 + 2 := by
          rcases hℓ_or with hbℓv | ⟨hvnotS, hℓv_ind⟩
          · have hdv : dist v = some (2 * ℓ.1 + 1) := hbℓv ▸ hdist_p (2 * ℓ.1 + 1) (by omega)
            exact ⟨2 * ℓ.1 + 1, hdv, by omega⟩
          · have hvnotI : v ∉ I := fun h ↦ hvnotS (Finset.mem_insert_of_mem h)
            have hbI : b₁ ℓ ∈ I := not_not.mp fun h ↦ by
              have := (hpar (2 * ℓ.1 + 1) (by omega)).mpr h; omega
            have hindI : M₁.Indep ((insert v (I.erase (b₁ ℓ)) : Finset α) : Set α) := by
              refine hℓv_ind.subset (Finset.coe_subset.mpr ?_)
              intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
              rcases hz with rfl | ⟨h1, h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, Or.inr h2⟩
            have harc : IsExchArc M₁ M₂ V I (b₁ ℓ) v :=
              Or.inl ⟨hbI, Finset.mem_sdiff.mpr ⟨hvV, hvnotI⟩, hindI⟩
            obtain ⟨dv, hdv, hdvle⟩ := hpot.harc (b₁ ℓ) v (2 * ℓ.1 + 1) harc (hdist_p _ _)
            exact ⟨dv, hdv, by omega⟩
        obtain ⟨dv, hdv, hdvle⟩ := hℓ_bound
        have hℓk_val : ℓ.1 ≤ k.1 := hℓk
        refine ⟨⟨dv, hdv, by omega⟩, fun hdL hunotp hdv_eq ↦ ?_⟩
        have hdv_val : dv = d + 1 := Option.some.inj (hdv.symm.trans hdv_eq)
        have hidx : 2 * k.1 + 2 = d + 1 := by omega
        right
        have harc := hk_bound.2 hunotp
        simpa [a₁, hidx] using harc
  -- Helper: `M₂`-arc analysis for `u ∈ V \ I'`, `v ∈ I'`.
  have hm2_arc : ∀ u v d, u ∈ V \ I' → v ∈ I' →
      M₂.Indep ((insert u (I'.erase v) : Finset α) : Set α) → dist u = some d →
      (∃ d', dist v = some d' ∧ d' ≤ d + 1) ∧
      (∀ hdL : d < L, u ∉ p → dist v = some (d + 1) →
        IsExchArc M₁ M₂ V I u v ∨ IsExchArc M₁ M₂ V I u (p[d + 1]'(by omega))) := by
    intro u v d huVI' hvI' hind hdu
    have huV : u ∈ V := (Finset.mem_sdiff.mp huVI').1
    have hunotI' : u ∉ I' := (Finset.mem_sdiff.mp huVI').2
    by_cases hvym : v = ym
    · -- `v = ym`: `M₂.closure (I'.erase ym) = M₂.closure I`, so `u ∈ X₂(I)` (`L ≤ d`).
      subst hvym
      have hym_in_I' : ym ∈ I' := by
        rw [Finset.mem_symmDiff, List.mem_toFinset]
        exact Or.inr ⟨List.getElem_mem (by omega), hym_notI⟩
      have hsub_clI : ((I'.erase ym : Finset α) : Set α) ⊆ M₂.closure (I : Set α) := by
        intro z hz
        have hze := Finset.mem_coe.mp hz
        have hzym := (Finset.mem_erase.mp hze).1
        have hzI' := (Finset.mem_erase.mp hze).2
        rw [Finset.mem_symmDiff, List.mem_toFinset] at hzI'
        rcases hzI' with ⟨hzI, -⟩ | ⟨hzp, hznotI⟩
        · exact M₂.subset_closure_of_subset' Set.Subset.rfl hpot.hIind.indep_right.subset_ground
            (Finset.mem_coe.mpr hzI)
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzp
          have hkm : k ≠ 2 * m := fun hm ↦ hzym (by subst hm; rfl)
          have hnot_sink : ¬ IsExchSink M₂ V I (p[k]'hk) := fun hs ↦ by
            have := hpot.hsink _ hs k (hdist_p k hk); omega
          have hzE : p[k]'hk ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr (hwalk₀.1 _ (List.getElem_mem hk))
          exact mem_closure_of_not_insert_indep hpot.hIind.indep_right hzE (fun hi ↦
            hnot_sink ⟨Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem hk), hznotI⟩, hi⟩)
      have hcl_er : M₂.closure ((I'.erase ym : Finset α) : Set α) = M₂.closure (I : Set α) :=
        closure_eq_of_indep_subset_card hpot.hIind.indep_right
          (hI'ind.indep_right.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
          hsub_clI (by rw [Finset.card_erase_of_mem hym_in_I', hI'card]; omega)
      have hu_notcl : u ∉ M₂.closure (I : Set α) := by
        rw [← hcl_er]
        have her_ind :=
          hI'ind.indep_right.subset (Finset.coe_subset.mpr (Finset.erase_subset ym I'))
        rcases her_ind.insert_indep_iff.mp (by simpa [Finset.coe_insert] using hind) with
          ⟨-, hnot⟩ | hin
        · exact hnot
        · exact absurd (Finset.mem_of_mem_erase (Finset.mem_coe.mp hin)) hunotI'
      have hu_notI : u ∉ I := fun h ↦
        hu_notcl (M₂.subset_closure_of_subset' Set.Subset.rfl hpot.hIind.indep_right.subset_ground
          (Finset.mem_coe.mpr h))
      have hu_sink : IsExchSink M₂ V I u :=
        ⟨Finset.mem_sdiff.mpr ⟨huV, hu_notI⟩,
         insert_indep_of_notMem_closure hpot.hIind.indep_right
           (hV₂ ▸ Finset.mem_coe.mpr huV) hu_notcl⟩
      have hLd : L ≤ d := hpot.hsink u hu_sink d hdu
      exact ⟨⟨L, hL2m ▸ hdist_p (2 * m) (by omega), by omega⟩,
        fun hdL _ _ ↦ absurd hdL (by omega)⟩
    · -- `v ≠ ym`: apply `lemma_new_edges` to `S = insert ym I`.
      by_cases hdirect :
          u ∉ insert ym I ∧ M₂.Indep ((insert u ((insert ym I).erase v) : Finset α) : Set α)
      · have hu_notI : u ∉ I := fun h ↦ hdirect.1 (Finset.mem_insert_of_mem h)
        by_cases hvI : v ∈ I
        · have hindI : M₂.Indep ((insert u (I.erase v) : Finset α) : Set α) := by
            refine hdirect.2.subset (Finset.coe_subset.mpr ?_)
            intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
            rcases hz with rfl | ⟨h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, Or.inr h2⟩
          have harc : IsExchArc M₁ M₂ V I u v :=
            Or.inr ⟨Finset.mem_sdiff.mpr ⟨huV, hu_notI⟩, hvI, hindI⟩
          exact ⟨hpot.harc u v d harc hdu, fun _ _ _ ↦ Or.inl harc⟩
        · have hv_notS : v ∉ insert ym I := fun h ↦
            (Finset.mem_insert.mp h).elim hvym hvI
          have hindS : M₂.Indep ((insert u (insert ym I) : Finset α) : Set α) := by
            simpa [Finset.erase_eq_of_notMem hv_notS] using hdirect.2
          have hindI : M₂.Indep ((insert u I : Finset α) : Set α) :=
            hindS.subset (Finset.coe_subset.mpr
              (Finset.insert_subset_insert u (Finset.subset_insert ym I)))
          have hLd : L ≤ d := hpot.hsink u ⟨Finset.mem_sdiff.mpr ⟨huV, hu_notI⟩, hindI⟩ d hdu
          have hvp : v ∈ p := by
            rw [Finset.mem_symmDiff, List.mem_toFinset] at hvI'
            exact hvI'.elim (fun h ↦ absurd h.1 hvI) And.left
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvp
          exact ⟨⟨j, hdist_p j hj, by omega⟩, fun hdL _ _ ↦ absurd hdL (by omega)⟩
      · have hor : u ∈ insert ym I ∨
            ¬ M₂.Indep ((insert u ((insert ym I).erase v) : Finset α) : Set α) := by
          tauto
        obtain ⟨ℓ, k, hℓk, hk_or, hℓ_or⟩ :=
          lemma_new_edges hS₂_ind ha₂_notS hb₂_mem hdiag₂ hno₂
            (hI'_eq₂ ▸ hvI') (hI'_eq₂ ▸ hunotI') (hI'_eq₂ ▸ hind) hor
        have hk_bound : ∃ dv, dist v = some dv ∧ dv ≤ 2 * (m - k.1) - 1 := by
          rcases hk_or with hakv | ⟨hvS, hkv_ind⟩
          · exact ⟨2 * (m - k.1) - 2, hakv ▸ hdist_p (2 * (m - k.1) - 2) (by omega), by omega⟩
          · have hvI : v ∈ I := (Finset.mem_insert.mp hvS).resolve_left hvym
            have hindI : M₂.Indep ((insert (a₂ k) (I.erase v) : Finset α) : Set α) :=
              indep_insert_erase_of_insert hkv_ind
            have harc : IsExchArc M₁ M₂ V I (a₂ k) v :=
              Or.inr ⟨Finset.mem_sdiff.mpr ⟨hwalk₀.1 _ (List.getElem_mem (by omega)), ha₂_notI k⟩,
                hvI, hindI⟩
            obtain ⟨dv, hdv, hdvle⟩ := hpot.harc (a₂ k) v (2 * (m - k.1) - 2) harc (hdist_p _ _)
            exact ⟨dv, hdv, by omega⟩
        have hℓ_bound : 2 * (m - ℓ.1) - 1 ≤ d + 1 ∧
            (u ∉ p → IsExchArc M₁ M₂ V I u (b₂ ℓ)) := by
          rcases hℓ_or with hbℓu | ⟨hunotS, hℓu_ind⟩
          · have hd_eq : d = 2 * (m - ℓ.1) - 1 := by
              have := hdist_p (2 * (m - ℓ.1) - 1) (by omega)
              rw [show p[2 * (m - ℓ.1) - 1]'(by omega) = u from hbℓu, hdu] at this
              exact Option.some.inj this
            have hup : u ∈ p := hbℓu ▸ List.getElem_mem (by omega)
            exact ⟨by omega, fun hunotp ↦ absurd hup hunotp⟩
          · have hunotI : u ∉ I := fun h ↦ hunotS (Finset.mem_insert_of_mem h)
            have hbI : b₂ ℓ ∈ I := not_not.mp fun h ↦ by
              have := (hpar (2 * (m - ℓ.1) - 1) (by omega)).mpr h; omega
            have hindI : M₂.Indep ((insert u (I.erase (b₂ ℓ)) : Finset α) : Set α) := by
              refine hℓu_ind.subset (Finset.coe_subset.mpr ?_)
              intro z hz; simp only [Finset.mem_insert, Finset.mem_erase] at hz ⊢
              rcases hz with rfl | ⟨h1, h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, Or.inr h2⟩
            have harc : IsExchArc M₁ M₂ V I u (b₂ ℓ) :=
              Or.inr ⟨Finset.mem_sdiff.mpr ⟨huV, hunotI⟩, hbI, hindI⟩
            obtain ⟨db, hdb, hdble⟩ := hpot.harc u (b₂ ℓ) d harc hdu
            rw [hdist_p (2 * (m - ℓ.1) - 1) (by omega)] at hdb
            have := Option.some.inj hdb
            exact ⟨by omega, fun _ ↦ harc⟩
        obtain ⟨dv, hdv, hdvle⟩ := hk_bound
        have hℓk_val : ℓ.1 ≤ k.1 := hℓk
        refine ⟨⟨dv, hdv, by omega⟩, fun hdL hunotp hdv_eq ↦ ?_⟩
        have hdv_val : dv = d + 1 := Option.some.inj (hdv.symm.trans hdv_eq)
        have hidx : 2 * (m - ℓ.1) - 1 = d + 1 := by omega
        right
        have harc := hℓ_bound.2 hunotp
        simpa [b₂, hidx] using harc
  -- Assemble all 5 clauses of the theorem.
  refine ⟨hI'card, ⟨hI'sub, hI'ind, fun x hx ↦ hpot.hsrc x (hsrc_shrink x hx),
    fun x hx d hd ↦ hpot.hsink x (hsink_shrink x hx) d hd, ?_⟩, hsrc_shrink, hsink_shrink, ?_⟩
  · intro u v d harc hdu
    rcases harc with ⟨huI', hvVI', hind⟩ | ⟨huVI', hvI', hind⟩
    · exact (hm1_arc u v d huI' hvVI' hind hdu).1
    · exact (hm2_arc u v d huVI' hvI' hind hdu).1
  · intro u v d hdL hunotp hdu hdv harc
    rcases harc with ⟨huI', hvVI', hind⟩ | ⟨huVI', hvI', hind⟩
    · exact (hm1_arc u v d huI' hvVI' hind hdu).2 hdL hunotp hdv
    · exact (hm2_arc u v d huVI' hvI' hind hdu).2 hdL hunotp hdv

end LayerMonotonicity

end Papers.arxiv_2212_00508
