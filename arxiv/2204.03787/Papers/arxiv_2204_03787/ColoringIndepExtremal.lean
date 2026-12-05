module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_2204_03787.EigenvalueMonotonicity
public import Papers.arxiv_2204_03787.RowSumBounds

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Papers.arxiv_2204_03787.ClusterMultipartite

/-!
# Extremal Spectral Radius of $RD_\alpha(G)$ for Chromatic and Independence Numbers

This module establishes the sharp upper bounds and unique extremal graph characterizations for
the generalized reciprocal distance spectral radius $\rho(RD_\alpha(G))$ of connected finite
simple graphs with prescribed chromatic number or independence number under standard Lean axioms.

## Main declarations

- **Chromatic number extremal bound (`0 ≤ α ≤ 7 / 16`)**:
  `connected_turanGraph`, `chromaticNumber_turanGraph`,
  `Connected.genReciprocalDistSpectralRadius_le_turanGraph`,
  `Connected.genReciprocalDistSpectralRadius_eq_turanGraph_iff`,
  `max_spectralRadius_of_chromaticNumber_eq`.
- **Independence number extremal bound (`0 ≤ α < 1`)**:
  `indepNum_bot_join_top`,
  `Connected.genReciprocalDistSpectralRadius_le_of_indepNum`,
  `Connected.genReciprocalDistSpectralRadius_eq_iff_of_indepNum`,
  `max_spectralRadius_of_indepNum_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 4
(Lines 769–863):
- Theorem 4.4 (Lines 772–847): `Connected.genReciprocalDistSpectralRadius_le_turanGraph`,
  `Connected.genReciprocalDistSpectralRadius_eq_turanGraph_iff`,
  `max_spectralRadius_of_chromaticNumber_eq`.
- Theorem 4.5 (Lines 851–862): `Connected.genReciprocalDistSpectralRadius_le_of_indepNum`,
  `Connected.genReciprocalDistSpectralRadius_eq_iff_of_indepNum`,
  `max_spectralRadius_of_indepNum_eq`.

## Formalization Notes

None in Lines 769–863.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_03787

/-! ### 1. Coloring Partitions, Balanced Complete Multipartite Graphs, and Turán Graphs -/

section ColoringAndTuran

private lemma chromaticNumber_bounds_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n χ : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hG : G.Connected)
    (hχ : G.chromaticNumber = (χ : ℕ∞)) : 2 ≤ χ ∧ χ ≤ n := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hG u v
  have hadj : ∃ a b : V, G.Adj a b := by
    cases w with
    | nil => exact (huv rfl).elim
    | cons hadj _ => exact ⟨_, _, hadj⟩
  obtain ⟨a, b, hab⟩ := hadj
  have h2 : (2 : ℕ∞) ≤ (χ : ℕ∞) := hχ ▸ SimpleGraph.two_le_chromaticNumber_of_adj hab
  have hn_le : (χ : ℕ∞) ≤ (n : ℕ∞) := by
    rw [← hχ, ← hcard]; exact SimpleGraph.chromaticNumber_le_card
  exact ⟨Nat.cast_le.mp h2, Nat.cast_le.mp hn_le⟩

private lemma exists_coloring_parts_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : ℕ}
    (hχ : G.chromaticNumber = (χ : ℕ∞)) (hχ2 : 2 ≤ χ) :
    ∃ C : G.Coloring (Fin χ),
      ∀ i : Fin χ, 0 < (Finset.univ.filter fun v : V ↦ C v = i).card := by
  classical
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hχ)
  refine ⟨C, fun i ↦ ?_⟩
  by_contra h0
  have hne : ∀ v : V, C v ≠ i := fun v hv ↦
    h0 (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  let D : G.Coloring {j : Fin χ // j ≠ i} :=
    SimpleGraph.Coloring.mk (fun v ↦ ⟨C v, hne v⟩) fun {u v} huv hEq ↦
      C.valid huv (congrArg Subtype.val hEq)
  have hcard : Fintype.card {j : Fin χ // j ≠ i} = χ - 1 := by
    have heqv : {j : Fin χ // j ≠ i} ≃ ↥(Finset.univ.erase i) :=
      Equiv.subtypeEquivRight fun j ↦ by simp
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hle : G.chromaticNumber ≤ ((χ - 1 : ℕ) : ℕ∞) := (hcard ▸ D.colorable).chromaticNumber_le
  rw [hχ, Nat.cast_le] at hle
  omega

private lemma card_filter_sigma_fst {χ : ℕ} (p : Fin χ → ℕ) (i₀ : Fin χ) :
    (Finset.univ.filter fun u : Σ i : Fin χ, Fin (p i) ↦ u.1 = i₀).card = p i₀ := by
  let eqv : Fin (p i₀) ≃ {u : Σ i : Fin χ, Fin (p i) // u.1 = i₀} :=
    { toFun := fun x ↦ ⟨⟨i₀, x⟩, rfl⟩
      invFun := fun u ↦ u.2 ▸ u.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hj⟩ ↦ by dsimp only at hj; cases hj; rfl }
  simpa [Fintype.card_subtype] using (Fintype.card_congr eqv).symm

private noncomputable def comapTopIsoCompleteMultipartite {V : Type*} [Fintype V] {χ : ℕ}
    (c : V → Fin χ) (p : Fin χ → ℕ)
    (hp : ∀ i : Fin χ, (Finset.univ.filter fun v : V ↦ c v = i).card = p i) :
    SimpleGraph.comap c ⊤ ≃g
      SimpleGraph.completeMultipartiteGraph (fun i : Fin χ ↦ Fin (p i)) :=
  let S : ∀ i : Fin χ, Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ c v = i
  let ei : ∀ i : Fin χ, {v : V // c v = i} ≃ Fin (p i) := fun i ↦
    (Equiv.subtypeEquivRight fun v ↦ by simp [S]).trans ((S i).equivFin.trans (finCongr (hp i)))
  let e : V ≃ Σ i : Fin χ, Fin (p i) :=
    (Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight ei)
  ⟨e, @fun u v ↦ by
    change (e u).1 ≠ (e v).1 ↔ c u ≠ c v
    have hu : (e u).1 = c u := rfl
    have hv : (e v).1 = c v := rfl
    rw [hu, hv]⟩

private lemma comapTopIsoCompleteMultipartite_fst {V : Type*} [Fintype V] {χ : ℕ}
    (c : V → Fin χ) (p : Fin χ → ℕ)
    (hp : ∀ i : Fin χ, (Finset.univ.filter fun v : V ↦ c v = i).card = p i) (v : V) :
    (comapTopIsoCompleteMultipartite c p hp v).1 = c v := rfl

private lemma iso_turanGraph_of_balanced {χ n : ℕ} {p : Fin χ → ℕ}
    (hp : ∀ i : Fin χ, 1 ≤ p i) (hsum : ∑ i : Fin χ, p i = n)
    (hbal : ∀ i j : Fin χ, p i ≤ p j + 1) :
    Nonempty
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin χ ↦ Fin (p i)) ≃g
        SimpleGraph.turanGraph n χ) := by
  let Vp := Σ i : Fin χ, Fin (p i)
  have hcard_Vp : Fintype.card Vp = n := by simpa [Vp] using hsum
  let partOf : Fin χ → Finset Vp := fun i ↦ Finset.univ.filter fun u : Vp ↦ u.1 = i
  have hpartOf_inj : Function.Injective partOf := fun i j hij ↦ by
    have hmem : (⟨i, ⟨0, hp i⟩⟩ : Vp) ∈ partOf j := by rw [← hij]; simp [partOf]
    exact (Finset.mem_filter.mp hmem).2
  let fp : Finpartition (Finset.univ : Finset Vp) :=
    Finpartition.ofExistsUnique (Finset.univ.image partOf) (fun _ _ ↦ Finset.subset_univ _)
      (fun a _ ↦ ⟨partOf a.1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [partOf]⟩,
        fun t ⟨ht, hat⟩ ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
          rw [(Finset.mem_filter.mp hat).2]⟩)
      fun hbot ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hbot
        have hmem : (⟨i, ⟨0, hp i⟩⟩ : Vp) ∈ partOf i := by simp [partOf]
        exact Finset.notMem_empty _ (hi ▸ hmem)
  have hpart_val : ∀ a : Vp, fp.part a = partOf a.1 := fun a ↦
    fp.part_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (by simp [partOf])
  have hpart_eq : ∀ a b : Vp, fp.part a = fp.part b ↔ a.1 = b.1 := fun a b ↦ by
    rw [hpart_val a, hpart_val b]
    exact ⟨fun h ↦ hpartOf_inj h, fun h ↦ by rw [h]⟩
  have hpart_card : ∀ a : Vp, (fp.part a).card = p a.1 := fun a ↦ by
    rw [hpart_val a]; exact card_filter_sigma_fst p a.1
  have heqpart : fp.IsEquipartition := by
    by_contra hnot
    rw [Finpartition.not_isEquipartition] at hnot
    obtain ⟨A, hA, B, hB, hineq⟩ := hnot
    obtain ⟨a, -, rfl⟩ := fp.part_surjOn hA
    obtain ⟨b, -, rfl⟩ := fp.part_surjOn hB
    rw [hpart_card, hpart_card] at hineq
    have := hbal a.1 b.1
    omega
  have hcard_parts : fp.parts.card = χ := by
    change (Finset.univ.image partOf).card = χ
    rw [Finset.card_image_of_injective _ hpartOf_inj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨zm, hzm⟩ := heqpart.exists_partPreservingEquiv
  let e : Vp ≃ Fin n :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans (zm.trans (finCongr (by simp [hcard_Vp])))
  refine ⟨⟨e, @fun a b ↦ ?_⟩⟩
  have hz := hzm ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩
  change fp.part a = fp.part b ↔ (e a).val % fp.parts.card = (e b).val % fp.parts.card at hz
  have h1 : (e a).val % χ = (e a).val % fp.parts.card := congrArg ((e a).val % ·) hcard_parts.symm
  have h2 : (e b).val % χ = (e b).val % fp.parts.card := congrArg ((e b).val % ·) hcard_parts.symm
  rw [SimpleGraph.turanGraph_adj, ne_eq, h1, h2, ← hz, hpart_eq]
  exact Iff.rfl

end ColoringAndTuran

/-! ### 2. Strict Spectral Radius Increase under Imbalanced Part Shift -/

section MultipartiteShift

private noncomputable def swapInPartEquiv {χ : ℕ} (p : Fin χ → ℕ) (i₀ : Fin χ)
    (a b : Fin (p i₀)) : (Σ i : Fin χ, Fin (p i)) ≃ (Σ i : Fin χ, Fin (p i)) :=
  Equiv.sigmaCongrRight fun i ↦
    if h : i = i₀ then
      (Equiv.cast (by subst h; rfl)).trans ((Equiv.swap a b).trans (Equiv.cast (by subst h; rfl)))
    else Equiv.refl _

private lemma swapInPartEquiv_fst {χ : ℕ} (p : Fin χ → ℕ) (i₀ : Fin χ)
    (a b : Fin (p i₀)) (u : Σ i : Fin χ, Fin (p i)) :
    (swapInPartEquiv p i₀ a b u).1 = u.1 := rfl

private lemma swapInPartEquiv_apply_zero {χ : ℕ} (p : Fin χ → ℕ) (i₀ : Fin χ)
    (a b : Fin (p i₀)) :
    swapInPartEquiv p i₀ a b ⟨i₀, a⟩ = ⟨i₀, b⟩ := by
  simp [swapInPartEquiv]

private lemma sum_eq_add_add_erase_two {β : Type*} [AddCommMonoid β] {χ : ℕ}
    {i₁ i₂ : Fin χ} (hi12 : i₁ ≠ i₂) (f : Fin χ → β) :
    ∑ i : Fin χ, f i = f i₁ + (f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁),
    ← Finset.add_sum_erase (Finset.univ.erase i₁) f
      (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩)]

private lemma partShift_props {χ : ℕ} (p : Fin χ → ℕ) (hp : ∀ i, 1 ≤ p i) (i₁ i₂ : Fin χ)
    (hgap : p i₂ + 1 < p i₁) :
    let p' : Fin χ → ℕ := fun i ↦ if i = i₁ then p i₁ - 1 else if i = i₂ then p i₂ + 1 else p i
    i₁ ≠ i₂ ∧ (∀ i, 1 ≤ p' i) ∧ (∑ i : Fin χ, p' i = ∑ i : Fin χ, p i) ∧
      (∑ i : Fin χ, p' i ^ 2 < ∑ i : Fin χ, p i ^ 2) ∧ (p i₁ + p i₂ ≤ ∑ i : Fin χ, p i) := by
  intro p'
  have hi12 : i₁ ≠ i₂ := fun h ↦ by subst h; omega
  have hp' : ∀ i, 1 ≤ p' i := fun i ↦ by dsimp [p']; split_ifs <;> [omega; omega; exact hp i]
  have hp1 : p' i₁ = p i₁ - 1 := by simp [p']
  have hp2 : p' i₂ = p i₂ + 1 := by simp [p', hi12.symm]
  have hp_other : ∀ i ∈ (Finset.univ.erase i₁).erase i₂, p' i = p i := fun i hi ↦ by
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [p', hi1, hi2]
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, p' i =
      ∑ i ∈ (Finset.univ.erase i₁).erase i₂, p i := Finset.sum_congr rfl hp_other
  have hsum_p' : ∑ i : Fin χ, p' i = ∑ i : Fin χ, p i := by
    rw [sum_eq_add_add_erase_two hi12 p', sum_eq_add_add_erase_two hi12 p, hp1, hp2, hrest]
    have hpi1 : 1 ≤ p i₁ := hp i₁
    omega
  have hsq_lt : ∑ i : Fin χ, p' i ^ 2 < ∑ i : Fin χ, p i ^ 2 := by
    have hrest2 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, p' i ^ 2 =
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, p i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hp_other i hi]
    rw [sum_eq_add_add_erase_two hi12 (fun i ↦ p' i ^ 2),
      sum_eq_add_add_erase_two hi12 (fun i ↦ p i ^ 2), hp1, hp2, hrest2]
    have h12 : (p i₁ - 1) ^ 2 + (p i₂ + 1) ^ 2 < p i₁ ^ 2 + p i₂ ^ 2 := by
      zify [show 1 ≤ p i₁ by omega]; nlinarith
    omega
  exact ⟨hi12, hp', hsum_p', hsq_lt, by rw [sum_eq_add_add_erase_two hi12 p]; omega⟩

private lemma comap_shift_part_card {χ : ℕ} (p : Fin χ → ℕ) (hp : ∀ i, 1 ≤ p i)
    {i₁ i₂ : Fin χ} (hi12 : i₁ ≠ i₂) :
    let Vp := Σ i : Fin χ, Fin (p i)
    let v₁ : Vp := ⟨i₁, ⟨0, hp i₁⟩⟩
    let part' : Vp → Fin χ := fun u ↦ if u = v₁ then i₂ else u.1
    let p' : Fin χ → ℕ := fun i ↦ if i = i₁ then p i₁ - 1 else if i = i₂ then p i₂ + 1 else p i
    ∀ i : Fin χ, (Finset.univ.filter fun u : Vp ↦ part' u = i).card = p' i := by
  intro Vp v₁ part' p' i
  by_cases hi1 : i = i₁
  · rw [hi1]
    have hfilt : (Finset.univ.filter fun u : Vp ↦ part' u = i₁) =
        (Finset.univ.filter fun u : Vp ↦ u.1 = i₁).erase v₁ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, part']
      split_ifs with huv
      · simp [huv, hi12.symm]
      · exact ⟨fun h ↦ ⟨huv, h⟩, And.right⟩
    rw [hfilt, Finset.card_erase_of_mem (by simp [v₁]), card_filter_sigma_fst]
    simp [p']
  · by_cases hi2 : i = i₂
    · rw [hi2]
      have hfilt : (Finset.univ.filter fun u : Vp ↦ part' u = i₂) =
          insert v₁ (Finset.univ.filter fun u : Vp ↦ u.1 = i₂) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, part']
        split_ifs with huv
        · simp [huv]
        · exact ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ (huv h0).elim) id⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp [v₁, hi12]), card_filter_sigma_fst]
      simp [p', hi12.symm]
    · have hfilt : (Finset.univ.filter fun u : Vp ↦ part' u = i) =
          Finset.univ.filter fun u : Vp ↦ u.1 = i := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, part']
        split_ifs with huv
        · simp [huv, v₁, Ne.symm hi1, Ne.symm hi2]
        · rfl
      rw [hfilt, card_filter_sigma_fst]; simp [p', hi1, hi2]

private lemma multipartite_perronVec_const {χ : ℕ} (p : Fin χ → ℕ) (hp : ∀ i, 1 ≤ p i)
    {G : SimpleGraph (Σ i : Fin χ, Fin (p i))}
    (hG_eq : G = SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i))
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : Fin χ) (a : Fin (p i)) :
    Connected.genReciprocalDistPerronVec hG hα0 hα1 ⟨i, a⟩ =
      Connected.genReciprocalDistPerronVec hG hα0 hα1 ⟨i, ⟨0, hp i⟩⟩ := by
  let φ : G ≃g G :=
    { toEquiv := swapInPartEquiv p i ⟨0, hp i⟩ a
      map_rel_iff' := @fun u v ↦ by
        subst hG_eq
        change (swapInPartEquiv p i ⟨0, hp i⟩ a u).1 ≠ (swapInPartEquiv p i ⟨0, hp i⟩ a v).1 ↔
          u.1 ≠ v.1
        rw [swapInPartEquiv_fst, swapInPartEquiv_fst] }
  have hcomp := Connected.genReciprocalDistPerronVec_comp_aut hG φ hα0 hα1 ⟨i, ⟨0, hp i⟩⟩
  have hφ : φ ⟨i, ⟨0, hp i⟩⟩ = ⟨i, a⟩ := swapInPartEquiv_apply_zero p i ⟨0, hp i⟩ a
  rw [hφ] at hcomp
  exact hcomp

private lemma multipartiteShift_algebra_pos {α n n₁ n₂ x₁ x₂ R S ρ : ℝ}
    (hα1 : α ≤ 7 / 16) (hn2 : 1 ≤ n₂) (hgap : n₂ + 2 ≤ n₁) (hlen : n₁ + n₂ ≤ n)
    (hx1 : 0 < x₁) (hx2 : 0 < x₂) (hR : 0 ≤ R) (hS_pos : 0 < S)
    (hS_lb : (R + n₁ + n₂) * x₁ ≤ S)
    (heig1 : (ρ - α * n + (n₁ + 1) / 2) * x₁ = (1 - α) * S)
    (heig2 : (ρ - α * n + (n₂ + 1) / 2) * x₂ = (1 - α) * S)
    (hminc : n - (n₁ + 1) / 2 ≤ ρ) :
    0 < (n₁ - 1) * x₁ ^ 2 - n₂ * x₁ * x₂ - α * n₂ / 2 * (x₁ - x₂) ^ 2 := by
  have hα1_lt : α < 1 := lt_of_le_of_lt hα1 (by norm_num)
  set D₁ : ℝ := ρ - α * n + (n₁ + 1) / 2
  set D₂ : ℝ := ρ - α * n + (n₂ + 1) / 2
  have hD2_pos : 0 < D₂ := pos_of_mul_pos_left
    (heig2.symm ▸ mul_pos (sub_pos.mpr hα1_lt) hS_pos) hx2.le
  have h24 : D₁ * x₁ = D₂ * x₂ := heig1.trans heig2.symm
  have h1 : (1 - α) * (n₁ + n₂) ≤ (1 - α) * n :=
    mul_le_mul_of_nonneg_left hlen (sub_nonneg.mpr hα1_lt.le)
  have h2 : (1 / 2 - α) * 2 ≤ (1 / 2 - α) * (n₁ - n₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hD2_gt1 : 2 * (1 - α) * n₂ < D₂ := by dsimp [D₂]; linarith only [hminc, h1, h2, hα1]
  have hD2_gt2 : 2 * α * n₂ < D₂ := by
    have hcmp : 0 < (1 - 2 * α) * n₂ := mul_pos (by linarith) (by linarith)
    linarith only [hD2_gt1, hcmp]
  have hD2_ne : D₂ ≠ 0 := hD2_pos.ne'
  have hx2_eq : x₂ = (D₁ / D₂) * x₁ := by
    calc x₂ = (D₂ * x₂) / D₂ := by field_simp [hD2_ne]
      _ = (D₁ * x₁) / D₂ := by rw [← h24]
      _ = (D₁ / D₂) * x₁ := by ring
  have hD1_eq : D₁ = D₂ + (n₁ - n₂) / 2 := by dsimp [D₁, D₂]; ring
  have h25 :
      (n₁ - 1) * x₁ ^ 2 - n₂ * x₁ * x₂ - α * n₂ / 2 * (x₁ - x₂) ^ 2 =
        (x₁ ^ 2 / D₂) * ((n₁ - 1 - n₂) * D₁ - (n₁ - 1) * (n₁ - n₂) / 2 -
          (α * n₂ / 8) * (n₂ - n₁) ^ 2 / D₂) := by
    rw [hx2_eq, hD1_eq]; field_simp [hD2_ne]; ring
  have hsq_pos : 0 < (n₂ - n₁) ^ 2 := by nlinarith only [hgap]
  have hfrac : (α * n₂ / 8) * (n₂ - n₁) ^ 2 / D₂ < (n₂ - n₁) ^ 2 / 16 := by
    have hnum : 2 * α * n₂ * (n₂ - n₁) ^ 2 < D₂ * (n₂ - n₁) ^ 2 :=
      mul_lt_mul_of_pos_right hD2_gt2 hsq_pos
    rw [div_lt_div_iff₀ hD2_pos (by norm_num)]; linarith only [hnum]
  have hbr2 :
      (n₁ - 1 - n₂) * D₁ - (n₁ - 1) * (n₁ - n₂) / 2 - (n₂ - n₁) ^ 2 / 16 =
        (n₁ - 1 - n₂) * (ρ - α * n + 1 / 2 - (n₁ + 1 - n₂) / 16) - n₂ / 2 - 1 / 16 := by
    dsimp [D₁]; ring
  have hD1_lb : (1 - α) * (R + n₁ + n₂) ≤ D₁ := by
    have h := mul_le_mul_of_nonneg_left hS_lb (sub_nonneg.mpr hα1_lt.le)
    exact le_of_mul_le_mul_right (by linarith only [h, heig1]) hx1
  have hrho_lb : (1 - α) * (R + n₁ + n₂) - n₁ / 2 ≤ ρ - α * n + 1 / 2 := by
    dsimp [D₁] at hD1_lb; linarith only [hD1_lb]
  have hk_ge1 : (0 : ℝ) ≤ n₁ - 1 - n₂ := by linarith only [hgap]
  have hstep :
      (n₁ - 1 - n₂) * ((1 - α) * (R + n₁ + n₂) - n₁ / 2 - (n₁ + 1 - n₂) / 16) - n₂ / 2 - 1 / 16 ≤
        (n₁ - 1 - n₂) * (ρ - α * n + 1 / 2 - (n₁ + 1 - n₂) / 16) - n₂ / 2 - 1 / 16 :=
    sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hrho_lb _) hk_ge1) _) _
  have hid :
      (n₁ - 1 - n₂) * ((1 - α) * (R + n₁ + n₂) - n₁ / 2 - (n₁ + 1 - n₂) / 16) - n₂ / 2 - 1 / 16 =
        (n₁ - 1 - n₂) * ((1 - α) * R + (7 / 16 - α) * (n₁ + n₂) + (n₂ - 1) / 8) +
          (n₁ - 1 - n₂ - 1) * (n₂ / 2 + 1 / 16) := by ring
  have hnn1 : 0 ≤ (n₁ - 1 - n₂) * ((1 - α) * R + (7 / 16 - α) * (n₁ + n₂) + (n₂ - 1) / 8) :=
    mul_nonneg hk_ge1 (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hα1_lt.le) hR)
      (mul_nonneg (sub_nonneg.mpr hα1) (by linarith only [hn2, hgap]))) (by linarith only [hn2]))
  have hnn2 : 0 ≤ (n₁ - 1 - n₂ - 1) * (n₂ / 2 + 1 / 16) :=
    mul_nonneg (by linarith only [hgap]) (by linarith only [hn2])
  rw [h25]
  exact mul_pos (div_pos (sq_pos_of_ne_zero hx1.ne') hD2_pos)
    (by linarith only [hfrac, hbr2, hstep, hid, hnn1, hnn2])

private lemma spectralRadius_completeMultipartite_lt_shift {χ : ℕ} (hχ : 2 ≤ χ)
    (p : Fin χ → ℕ) (hp : ∀ i, 1 ≤ p i) (i₁ i₂ : Fin χ) (hi₁ : ∀ k, p k ≤ p i₁)
    (hgap : p i₂ + 1 < p i₁) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 7 / 16) :
    let p' : Fin χ → ℕ := fun i ↦ if i = i₁ then p i₁ - 1 else if i = i₂ then p i₂ + 1 else p i
    (∀ i, 1 ≤ p' i) ∧ (∑ i : Fin χ, p' i = ∑ i : Fin χ, p i) ∧
      (∑ i : Fin χ, p' i ^ 2 < ∑ i : Fin χ, p i ^ 2) ∧
      genReciprocalDistSpectralRadius α
          (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)) <
        genReciprocalDistSpectralRadius α
          (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p' i)) := by
  intro p'
  obtain ⟨hi12, hp', hsum_p', hsq_lt, hn_ge⟩ := partShift_props p hp i₁ i₂ hgap
  refine ⟨hp', hsum_p', hsq_lt, ?_⟩
  let Vp := Σ i : Fin χ, Fin (p i)
  let G : SimpleGraph Vp := SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)
  let n : ℕ := ∑ i : Fin χ, p i
  have hnt_chi : Nontrivial (Fin χ) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hne_p : ∀ i : Fin χ, Nonempty (Fin (p i)) := fun i ↦ ⟨⟨0, hp i⟩⟩
  have hne_p' : ∀ i : Fin χ, Nonempty (Fin (p' i)) := fun i ↦ ⟨⟨0, hp' i⟩⟩
  have hG : G.Connected := connected_completeMultipartiteGraph _
  have hnt_Vp : Nontrivial Vp :=
    ⟨⟨⟨i₁, ⟨0, hp i₁⟩⟩, ⟨i₂, ⟨0, hp i₂⟩⟩, fun h ↦ hi12 (congrArg Sigma.fst h)⟩⟩
  let v₁ : Vp := ⟨i₁, ⟨0, hp i₁⟩⟩
  let part' : Vp → Fin χ := fun u ↦ if u = v₁ then i₂ else u.1
  let G' : SimpleGraph Vp := SimpleGraph.comap part' ⊤
  have hp'_card := comap_shift_part_card p hp hi12
  let isoG' : G' ≃g SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p' i) :=
    comapTopIsoCompleteMultipartite part' p' hp'_card
  rw [← Iso.genReciprocalDistSpectralRadius_eq isoG' α]
  have hα1_lt : α < 1 := lt_of_le_of_lt hα1 (by norm_num)
  let x := Connected.genReciprocalDistPerronVec hG hα0 hα1_lt
  have hx_pos : ∀ u : Vp, 0 < x u := Connected.genReciprocalDistPerronVec_pos hG hα0 hα1_lt
  let xp : Fin χ → ℝ := fun i ↦ x ⟨i, ⟨0, hp i⟩⟩
  have hxp_eq : ∀ (i : Fin χ) (a : Fin (p i)), x ⟨i, a⟩ = xp i := fun i a ↦
    multipartite_perronVec_const p hp rfl hG hα0 hα1_lt i a
  have hpart_v1 : part' v₁ = i₂ := by simp [part']
  have hpart_ne : ∀ {u : Vp}, u ≠ v₁ → part' u = u.1 := fun hu ↦ by simp [part', hu]
  have hdistG : ∀ u v : Vp, G.dist u v = if u = v then 0 else if u.1 = v.1 then 2 else 1 :=
    dist_completeMultipartiteGraph _
  have hdistG' : ∀ u v : Vp,
      G'.dist u v = if u = v then 0 else if part' u = part' v then 2 else 1 := fun u v ↦ by
    have h1 := isoG'.dist_eq u v
    have h2 := dist_completeMultipartiteGraph (fun i : Fin χ ↦ Fin (p' i)) (isoG' u) (isoG' v)
    have hf1 : (isoG' u).1 = part' u := comapTopIsoCompleteMultipartite_fst part' p' hp'_card u
    have hf2 : (isoG' v).1 = part' v := comapTopIsoCompleteMultipartite_fst part' p' hp'_card v
    simp only [← h1, h2, hf1, hf2, isoG'.injective.eq_iff]
  have hrtrG : ∀ u : Vp, reciprocalTransmission G u = (n : ℝ) - (p u.1 : ℝ) / 2 - 1 / 2 :=
    fun u ↦ by simpa [G, Vp, n] using
      reciprocalTransmission_completeMultipartiteGraph (fun i ↦ Fin (p i)) u
  have hrtrG' : ∀ u : Vp,
      reciprocalTransmission G' u = (n : ℝ) - (p' (part' u) : ℝ) / 2 - 1 / 2 := fun u ↦ by
    have hcard_p' : Fintype.card (Σ i : Fin χ, Fin (p' i)) = n := by
      simpa [Fintype.card_sigma, n] using hsum_p'
    rw [← Iso.reciprocalTransmission_eq isoG' u,
      reciprocalTransmission_completeMultipartiteGraph (fun i : Fin χ ↦ Fin (p' i)) (isoG' u),
      hcard_p', comapTopIsoCompleteMultipartite_fst, Fintype.card_fin]
  have hp1 : (p' i₁ : ℝ) = (p i₁ : ℝ) - 1 := by
    simp only [p', ↓reduceIte, Nat.cast_sub (hp i₁), Nat.cast_one]
  have hp2 : (p' i₂ : ℝ) = (p i₂ : ℝ) + 1 := by
    simp only [p', hi12.symm, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  let a₁ : Fin (p i₁) := ⟨0, hp i₁⟩
  have hT1 :
      ∑ u : Vp, (reciprocalTransmission G' u - reciprocalTransmission G u) * x u ^ 2 =
        (((p i₁ : ℝ) - (p i₂ : ℝ) - 1) / 2 + ((p i₁ : ℝ) - 1) / 2) * xp i₁ ^ 2 -
          (p i₂ : ℝ) / 2 * xp i₂ ^ 2 := by
    rw [Fintype.sum_sigma, sum_eq_add_add_erase_two hi12]
    have h1 : ∑ a : Fin (p i₁),
          (reciprocalTransmission G' ⟨i₁, a⟩ - reciprocalTransmission G ⟨i₁, a⟩) * x ⟨i₁, a⟩ ^ 2 =
        (((p i₁ : ℝ) - (p i₂ : ℝ) - 1) / 2 + ((p i₁ : ℝ) - 1) / 2) * xp i₁ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁)]
      have hhead : (reciprocalTransmission G' ⟨i₁, a₁⟩ - reciprocalTransmission G ⟨i₁, a₁⟩) *
            x ⟨i₁, a₁⟩ ^ 2 = ((p i₁ : ℝ) - (p i₂ : ℝ) - 1) / 2 * xp i₁ ^ 2 := by
        rw [hrtrG', hrtrG, hxp_eq i₁ a₁, show (⟨i₁, a₁⟩ : Vp) = v₁ from rfl, hpart_v1, hp2]; ring
      have ht : ∀ a ∈ Finset.univ.erase a₁,
          (reciprocalTransmission G' ⟨i₁, a⟩ - reciprocalTransmission G ⟨i₁, a⟩) *
            x ⟨i₁, a⟩ ^ 2 = (1 / 2 : ℝ) * xp i₁ ^ 2 := fun a ha ↦ by
        have hne : (⟨i₁, a⟩ : Vp) ≠ v₁ := fun h ↦
          (Finset.mem_erase.mp ha).1 (eq_of_heq (Sigma.mk.inj h).2)
        rw [hrtrG', hrtrG, hxp_eq i₁ a, hpart_ne hne, hp1]; ring
      rw [hhead, Finset.sum_congr rfl ht, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (hp i₁), Nat.cast_one]; ring
    have h2 : ∑ a : Fin (p i₂),
          (reciprocalTransmission G' ⟨i₂, a⟩ - reciprocalTransmission G ⟨i₂, a⟩) * x ⟨i₂, a⟩ ^ 2 =
        -(p i₂ : ℝ) / 2 * xp i₂ ^ 2 := by
      have ht : ∀ a : Fin (p i₂),
          (reciprocalTransmission G' ⟨i₂, a⟩ - reciprocalTransmission G ⟨i₂, a⟩) *
            x ⟨i₂, a⟩ ^ 2 = (-1 / 2 : ℝ) * xp i₂ ^ 2 := fun a ↦ by
        have hne : (⟨i₂, a⟩ : Vp) ≠ v₁ := fun h ↦ hi12 (Sigma.mk.inj h).1.symm
        rw [hrtrG', hrtrG, hxp_eq i₂ a, hpart_ne hne, hp2]; ring
      rw [Finset.sum_congr rfl fun a _ ↦ ht a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, ∑ a : Fin (p i),
          (reciprocalTransmission G' ⟨i, a⟩ - reciprocalTransmission G ⟨i, a⟩) *
            x ⟨i, a⟩ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne : (⟨i, a⟩ : Vp) ≠ v₁ := fun h ↦ hi1 (Sigma.mk.inj h).1
      have hpi : p' i = p i := by simp [p', hi1, hi2]
      rw [hrtrG', hrtrG, hpart_ne hne, hpi, sub_self, zero_mul]
    rw [h1, h2, h3]; ring
  have hv1_row :
      ∑ v : Vp, (reciprocalDistMatrix G' v₁ v - reciprocalDistMatrix G v₁ v) * x v₁ * x v =
        ((p i₁ : ℝ) - 1) / 2 * xp i₁ ^ 2 - (p i₂ : ℝ) / 2 * xp i₁ * xp i₂ := by
    rw [Fintype.sum_sigma, sum_eq_add_add_erase_two hi12]
    have h1 : ∑ a : Fin (p i₁),
          (reciprocalDistMatrix G' v₁ ⟨i₁, a⟩ - reciprocalDistMatrix G v₁ ⟨i₁, a⟩) *
            x v₁ * x ⟨i₁, a⟩ = ((p i₁ : ℝ) - 1) / 2 * xp i₁ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₁)]
      have hhead : (reciprocalDistMatrix G' v₁ ⟨i₁, a₁⟩ - reciprocalDistMatrix G v₁ ⟨i₁, a₁⟩) *
            x v₁ * x ⟨i₁, a₁⟩ = 0 := by
        change (reciprocalDistMatrix G' v₁ v₁ - reciprocalDistMatrix G v₁ v₁) * x v₁ * x v₁ = 0
        rw [reciprocalDistMatrix_apply_self, reciprocalDistMatrix_apply_self]; ring
      have ht : ∀ a ∈ Finset.univ.erase a₁,
          (reciprocalDistMatrix G' v₁ ⟨i₁, a⟩ - reciprocalDistMatrix G v₁ ⟨i₁, a⟩) *
            x v₁ * x ⟨i₁, a⟩ = (1 / 2 : ℝ) * xp i₁ ^ 2 := fun a ha ↦ by
        have hne : v₁ ≠ ⟨i₁, a⟩ := fun h ↦
          (Finset.mem_erase.mp ha).1 (eq_of_heq (Sigma.mk.inj h).2).symm
        have hd' : G'.dist v₁ ⟨i₁, a⟩ = 1 := by
          rw [hdistG', ite_eq_right hne, hpart_v1, hpart_ne hne.symm]
          exact ite_eq_right hi12.symm
        have hd : G.dist v₁ ⟨i₁, a⟩ = 2 := by rw [hdistG, ite_eq_right hne]; exact ite_eq_left rfl
        rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, hd', hd, hxp_eq i₁ a₁,
          hxp_eq i₁ a]; norm_num; ring
      rw [hhead, zero_add, Finset.sum_congr rfl ht, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (hp i₁), Nat.cast_one]; ring
    have h2 : ∑ a : Fin (p i₂),
          (reciprocalDistMatrix G' v₁ ⟨i₂, a⟩ - reciprocalDistMatrix G v₁ ⟨i₂, a⟩) *
            x v₁ * x ⟨i₂, a⟩ = -(p i₂ : ℝ) / 2 * xp i₁ * xp i₂ := by
      have ht : ∀ a : Fin (p i₂),
          (reciprocalDistMatrix G' v₁ ⟨i₂, a⟩ - reciprocalDistMatrix G v₁ ⟨i₂, a⟩) *
            x v₁ * x ⟨i₂, a⟩ = (-1 / 2 : ℝ) * xp i₁ * xp i₂ := fun a ↦ by
        have hne : v₁ ≠ ⟨i₂, a⟩ := fun h ↦ hi12 (Sigma.mk.inj h).1
        have hd' : G'.dist v₁ ⟨i₂, a⟩ = 2 := by
          rw [hdistG', ite_eq_right hne, hpart_v1, hpart_ne hne.symm]; exact ite_eq_left rfl
        have hd : G.dist v₁ ⟨i₂, a⟩ = 1 := by
          rw [hdistG, ite_eq_right hne]; exact ite_eq_right hi12
        rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, hd', hd, hxp_eq i₁ a₁,
          hxp_eq i₂ a]; norm_num
      rw [Finset.sum_congr rfl fun a _ ↦ ht a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, ∑ a : Fin (p i),
          (reciprocalDistMatrix G' v₁ ⟨i, a⟩ - reciprocalDistMatrix G v₁ ⟨i, a⟩) *
            x v₁ * x ⟨i, a⟩ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hne : v₁ ≠ ⟨i, a⟩ := fun h ↦ hi1 (Sigma.mk.inj h).1.symm
      have hd' : G'.dist v₁ ⟨i, a⟩ = 1 := by
        rw [hdistG', ite_eq_right hne, hpart_v1, hpart_ne hne.symm]; exact ite_eq_right hi2.symm
      have hd : G.dist v₁ ⟨i, a⟩ = 1 := by
        rw [hdistG, ite_eq_right hne]; exact ite_eq_right hi1.symm
      rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, hd', hd, sub_self, zero_mul,
        zero_mul]
    rw [h1, h2, h3]; ring
  have hT2 :
      ∑ u : Vp, ∑ v : Vp, (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v =
        ((p i₁ : ℝ) - 1) * xp i₁ ^ 2 - (p i₂ : ℝ) * xp i₁ * xp i₂ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁), hv1_row]
    have hother : ∑ u ∈ Finset.univ.erase v₁, ∑ v : Vp,
          (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v =
        ∑ u ∈ Finset.univ.erase v₁,
          (reciprocalDistMatrix G' v₁ u - reciprocalDistMatrix G v₁ u) * x v₁ * x u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huv₁ : u ≠ v₁ := (Finset.mem_erase.mp hu).1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁)]
      have htail0 : ∑ v ∈ Finset.univ.erase v₁,
          (reciprocalDistMatrix G' u v - reciprocalDistMatrix G u v) * x u * x v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvv₁ : v ≠ v₁ := (Finset.mem_erase.mp hv).1
        rw [reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, hdistG', hdistG,
          hpart_ne huv₁, hpart_ne hvv₁, sub_self, zero_mul, zero_mul]
      rw [htail0, add_zero, reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
        reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
        G'.dist_comm (u := u) (v := v₁), G.dist_comm (u := u) (v := v₁)]; ring
    have hdiag0 : (reciprocalDistMatrix G' v₁ v₁ - reciprocalDistMatrix G v₁ v₁) * x v₁ * x v₁ =
        0 := by rw [reciprocalDistMatrix_apply_self, reciprocalDistMatrix_apply_self]; ring
    have hsum_all : ∑ u ∈ Finset.univ.erase v₁,
          (reciprocalDistMatrix G' v₁ u - reciprocalDistMatrix G v₁ u) * x v₁ * x u =
        ∑ u : Vp, (reciprocalDistMatrix G' v₁ u - reciprocalDistMatrix G v₁ u) * x v₁ * x u := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁), hdiag0, zero_add]
    rw [hother, hsum_all, hv1_row]; ring
  have hdiff_eq :
      x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) - x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) =
        ((p i₁ : ℝ) - 1) * xp i₁ ^ 2 - (p i₂ : ℝ) * xp i₁ * xp i₂ -
          α * (p i₂ : ℝ) / 2 * (xp i₁ - xp i₂) ^ 2 := by
    rw [dotProduct_genReciprocalDistMatrix_sub, hT1, hT2]; ring
  set ρ : ℝ := genReciprocalDistSpectralRadius α G
  let S : ℝ := ∑ k : Fin χ, (p k : ℝ) * xp k
  have heig_eq : ∀ i : Fin χ,
      (ρ - α * (n : ℝ) + ((p i : ℝ) + 1) / 2) * xp i = (1 - α) * S := fun i ↦ by
    let a₀ : Fin (p i) := ⟨0, hp i⟩
    have hrow := congrFun (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1_lt)
      ⟨i, a₀⟩
    rw [Pi.smul_apply, smul_eq_mul,
      show Connected.genReciprocalDistPerronVec hG hα0 hα1_lt ⟨i, a₀⟩ = xp i from hxp_eq i a₀]
      at hrow
    have hmul : (genReciprocalDistMatrix α G *ᵥ x) ⟨i, a₀⟩ =
        α * ((n : ℝ) - (p i : ℝ) / 2 - 1 / 2) * xp i +
          (1 - α) * (S - ((p i : ℝ) + 1) / 2 * xp i) := by
      rw [Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨i, a₀⟩)]
      have hdiag : genReciprocalDistMatrix α G ⟨i, a₀⟩ ⟨i, a₀⟩ * x ⟨i, a₀⟩ =
          α * ((n : ℝ) - (p i : ℝ) / 2 - 1 / 2) * xp i := by
        rw [genReciprocalDistMatrix_apply_self, hrtrG, hxp_eq i a₀]
      have ht : ∀ v ∈ Finset.univ.erase (⟨i, a₀⟩ : Vp),
          genReciprocalDistMatrix α G ⟨i, a₀⟩ v * x v =
            (1 - α) * (reciprocalDistMatrix G ⟨i, a₀⟩ v * x v) := fun v hv ↦ by
        rw [genReciprocalDistMatrix_apply_ne α G (Finset.mem_erase.mp hv).1.symm, mul_assoc]
      have hdiag0 : reciprocalDistMatrix G ⟨i, a₀⟩ ⟨i, a₀⟩ * x ⟨i, a₀⟩ = 0 := by
        rw [reciprocalDistMatrix_apply_self, zero_mul]
      have hsame : ∑ a : Fin (p i), reciprocalDistMatrix G ⟨i, a₀⟩ ⟨i, a⟩ * x ⟨i, a⟩ =
          ((p i : ℝ) - 1) / 2 * xp i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
          reciprocalDistMatrix_apply_self, zero_mul, zero_add]
        have ht' : ∀ a ∈ Finset.univ.erase a₀,
            reciprocalDistMatrix G ⟨i, a₀⟩ ⟨i, a⟩ * x ⟨i, a⟩ = (1 / 2 : ℝ) * xp i := fun a ha ↦ by
          have hne : (⟨i, a₀⟩ : Vp) ≠ ⟨i, a⟩ := fun h ↦
            (Finset.mem_erase.mp ha).1 (eq_of_heq (Sigma.mk.inj h).2).symm
          rw [reciprocalDistMatrix_apply, hdistG, ite_eq_right hne, ite_eq_left rfl, hxp_eq i a]
          norm_num
        rw [Finset.sum_congr rfl ht', Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (hp i), Nat.cast_one]; ring
      have hdiff : ∑ k ∈ Finset.univ.erase i,
            ∑ a : Fin (p k), reciprocalDistMatrix G ⟨i, a₀⟩ ⟨k, a⟩ * x ⟨k, a⟩ =
          ∑ k ∈ Finset.univ.erase i, (p k : ℝ) * xp k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have ht' : ∀ a : Fin (p k),
            reciprocalDistMatrix G ⟨i, a₀⟩ ⟨k, a⟩ * x ⟨k, a⟩ = xp k := fun a ↦ by
          have hne : (⟨i, a₀⟩ : Vp) ≠ ⟨k, a⟩ := fun h ↦ hki (Sigma.mk.inj h).1.symm
          rw [reciprocalDistMatrix_apply, hdistG, ite_eq_right hne, ite_eq_right hki.symm,
            hxp_eq k a]; norm_num
        rw [Finset.sum_congr rfl fun a _ ↦ ht' a, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hdiag, Finset.sum_congr rfl ht, ← Finset.mul_sum,
        ← zero_add (∑ v ∈ Finset.univ.erase (⟨i, a₀⟩ : Vp),
          reciprocalDistMatrix G ⟨i, a₀⟩ v * x v), ← hdiag0,
        Finset.add_sum_erase Finset.univ (fun v ↦ reciprocalDistMatrix G ⟨i, a₀⟩ v * x v)
          (Finset.mem_univ (⟨i, a₀⟩ : Vp)),
        Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        hsame, hdiff]
      have hS_split : S = (p i : ℝ) * xp i + ∑ k ∈ Finset.univ.erase i, (p k : ℝ) * xp k :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ (p k : ℝ) * xp k) (Finset.mem_univ i)).symm
      rw [hS_split]; ring
    rw [hmul] at hrow; change _ = ρ * xp i at hrow; linarith
  have hxp_pos : ∀ i : Fin χ, 0 < xp i := fun i ↦ hx_pos ⟨i, ⟨0, hp i⟩⟩
  have hS_pos : 0 < S := Finset.sum_pos
    (fun k _ ↦ mul_pos (Nat.cast_pos.mpr (hp k)) (hxp_pos k)) ⟨i₁, Finset.mem_univ _⟩
  have hxp_le : ∀ k : Fin χ, xp i₁ ≤ xp k := fun k ↦ by
    have hk_eq := (heig_eq i₁).trans (heig_eq k).symm
    have hDk_pos : 0 < ρ - α * (n : ℝ) + ((p k : ℝ) + 1) / 2 :=
      pos_of_mul_pos_left ((heig_eq k).symm ▸ mul_pos (sub_pos.mpr hα1_lt) hS_pos) (hxp_pos k).le
    have hpk : (p k : ℝ) ≤ (p i₁ : ℝ) := Nat.cast_le.mpr (hi₁ k)
    by_contra! hlt; nlinarith [hxp_pos k]
  have hminc : (n : ℝ) - ((p i₁ : ℝ) + 1) / 2 ≤ ρ := by
    have hirr := Connected.isIrreducible_genReciprocalDistMatrix hG hα0 hα1_lt
    have hinf := inf_rowSum_le_realSpectralRadius hirr
    rw [← genReciprocalDistSpectralRadius_def] at hinf
    refine le_trans ?_ hinf
    refine Finset.le_inf' _ _ fun u _ ↦ ?_
    rw [sum_genReciprocalDistMatrix_row, hrtrG]
    have hpu : (p u.1 : ℝ) ≤ (p i₁ : ℝ) := Nat.cast_le.mpr (hi₁ u.1)
    linarith
  let R : ℝ := ∑ k ∈ (Finset.univ.erase i₁).erase i₂, (p k : ℝ)
  have hS_lb : (R + (p i₁ : ℝ) + (p i₂ : ℝ)) * xp i₁ ≤ S := by
    have htot : R + (p i₁ : ℝ) + (p i₂ : ℝ) = ∑ k : Fin χ, (p k : ℝ) := by
      rw [sum_eq_add_add_erase_two hi12 (fun k ↦ (p k : ℝ))]; dsimp [R]; ring
    rw [htot, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hxp_le k) (Nat.cast_nonneg _)
  have hpos_alg := multipartiteShift_algebra_pos hα1
    (by exact_mod_cast hp i₂) (by exact_mod_cast (show p i₂ + 2 ≤ p i₁ by omega))
    (by exact_mod_cast hn_ge) (hxp_pos i₁) (hxp_pos i₂)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hS_pos hS_lb
    (heig_eq i₁) (heig_eq i₂) hminc
  have hpos :
      0 < x ⬝ᵥ (genReciprocalDistMatrix α G' *ᵥ x) -
        x ⬝ᵥ (genReciprocalDistMatrix α G *ᵥ x) := by
    rw [hdiff_eq]; exact hpos_alg
  exact genReciprocalDistSpectralRadius_lt_of_dotProduct_sub_pos hα0 hα1_lt.le
    (Connected.genReciprocalDistPerronVec_dotProduct_self hG hα0 hα1_lt)
    (Connected.genReciprocalDistMatrix_mulVec_perronVec hG hα0 hα1_lt) hpos

end MultipartiteShift

/-! ### 3. Maximal Spectral Radius for Fixed Chromatic Number -/

section ChromaticExtremal

private lemma spectralRadius_completeMultipartite_le_turanGraph_aux {χ n : ℕ} (hχ : 2 ≤ χ) :
    ∀ M : ℕ, ∀ p : Fin χ → ℕ, (∀ i, 1 ≤ p i) → ∑ i : Fin χ, p i = n →
      (∑ i : Fin χ, p i ^ 2 = M) → ∀ {α : ℝ}, 0 ≤ α → α ≤ 7 / 16 →
      genReciprocalDistSpectralRadius α
          (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)) ≤
        genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) ∧
      (genReciprocalDistSpectralRadius α
          (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)) =
        genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) →
        ∀ i j : Fin χ, p i ≤ p j + 1) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro p hp hsum hM α hα0 hα1
    by_cases hbal : ∀ i j : Fin χ, p i ≤ p j + 1
    · obtain ⟨iso⟩ := iso_turanGraph_of_balanced hp hsum hbal
      exact ⟨(Iso.genReciprocalDistSpectralRadius_eq iso α).le, fun _ ↦ hbal⟩
    · push Not at hbal
      obtain ⟨ia, ib, hba⟩ := hbal
      have hne_chi : (Finset.univ : Finset (Fin χ)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₁, -, hi₁_max⟩ := Finset.exists_mem_eq_sup' hne_chi p
      obtain ⟨i₂, -, hi₂_min⟩ := Finset.exists_mem_eq_inf' hne_chi p
      have hi₁ : ∀ k : Fin χ, p k ≤ p i₁ := fun k ↦
        hi₁_max ▸ Finset.le_sup' p (Finset.mem_univ k)
      have hi₂ : ∀ k : Fin χ, p i₂ ≤ p k := fun k ↦
        hi₂_min ▸ Finset.inf'_le p (Finset.mem_univ k)
      have hgap : p i₂ + 1 < p i₁ := by have h1 := hi₁ ia; have h2 := hi₂ ib; omega
      obtain ⟨hp', hsum', hsq', hlt⟩ :=
        spectralRadius_completeMultipartite_lt_shift hχ p hp i₁ i₂ hi₁ hgap hα0 hα1
      let p' : Fin χ → ℕ := fun i ↦ if i = i₁ then p i₁ - 1 else if i = i₂ then p i₂ + 1 else p i
      have hih := ih (∑ i : Fin χ, p' i ^ 2) (hM ▸ hsq') p' hp' (hsum'.trans hsum) rfl hα0 hα1
      exact ⟨(hlt.trans_le hih.1).le, fun heq ↦ False.elim (by linarith [hlt, hih.1])⟩

private lemma turanGraph_extremal_core {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n χ : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hG : G.Connected)
    (hχ : G.chromaticNumber = (χ : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 7 / 16) :
    genReciprocalDistSpectralRadius α G ≤
        genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) ∧
      (genReciprocalDistSpectralRadius α G =
          genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) →
        Nonempty (G ≃g SimpleGraph.turanGraph n χ)) := by
  obtain ⟨hχ2, _⟩ := chromaticNumber_bounds_of_connected hcard hn hG hχ
  obtain ⟨C, hC_pos⟩ := exists_coloring_parts_pos hχ hχ2
  let p : Fin χ → ℕ := fun i ↦ (Finset.univ.filter fun v : V ↦ C v = i).card
  have hp : ∀ i : Fin χ, 1 ≤ p i := hC_pos
  have hsum : ∑ i : Fin χ, p i = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := C) (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin χ))) (fun _ _ ↦ Finset.mem_univ _)
    simpa [p, hcard] using hfib.symm
  let K : SimpleGraph V := SimpleGraph.comap C ⊤
  have hGK : G ≤ K := fun _ _ hadj ↦ C.valid hadj
  let isoK : K ≃g SimpleGraph.completeMultipartiteGraph fun i : Fin χ ↦ Fin (p i) :=
    comapTopIsoCompleteMultipartite C p (fun _ ↦ rfl)
  have hα1_lt : α < 1 := lt_of_le_of_lt hα1 (by norm_num)
  have hmono := Connected.genReciprocalDistSpectralRadius_mono_of_le hG hGK hα0 hα1_lt.le
  rw [Iso.genReciprocalDistSpectralRadius_eq isoK α] at hmono
  have haux := spectralRadius_completeMultipartite_le_turanGraph_aux hχ2 _ p hp hsum rfl hα0 hα1
  refine ⟨hmono.trans haux.1, fun heq ↦ ?_⟩
  have hK_eq_turan :
      genReciprocalDistSpectralRadius α
          (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)) =
        genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) := by linarith [haux.1]
  have hbal := haux.2 hK_eq_turan
  have hG_eq_K : genReciprocalDistSpectralRadius α G = genReciprocalDistSpectralRadius α K := by
    rw [Iso.genReciprocalDistSpectralRadius_eq isoK α, hK_eq_turan, heq]
  have hGK_eq : G = K :=
    (Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGK hα0 hα1_lt).mp hG_eq_K
  obtain ⟨isoT⟩ := iso_turanGraph_of_balanced hp hsum hbal
  exact ⟨hGK_eq ▸ isoK.trans isoT⟩

/-- **Chromatic-number spectral radius upper bound** (`0 ≤ α ≤ 7 / 16`): among connected graphs on
`n ≥ 2` vertices with chromatic number `χ`, the generalized reciprocal distance spectral radius
`ρ(RD_α(G))` is bounded above by that of the Turán graph `SimpleGraph.turanGraph n χ`. -/
theorem Connected.genReciprocalDistSpectralRadius_le_turanGraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n χ : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n)
    (hG : G.Connected) (hχ : G.chromaticNumber = (χ : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 7 / 16) :
    genReciprocalDistSpectralRadius α G ≤
      genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) :=
  (turanGraph_extremal_core hcard hn hG hχ hα0 hα1).1

/-- **Chromatic-number extremal equality characterization** (`0 ≤ α ≤ 7 / 16`): a connected
graph on `n ≥ 2` vertices with chromatic number `χ` attains `ρ(RD_α(G)) = ρ(RD_α(T_{n, χ}))`
if and only if `G` is isomorphic to `SimpleGraph.turanGraph n χ`. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_turanGraph_iff {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n χ : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n)
    (hG : G.Connected) (hχ : G.chromaticNumber = (χ : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 7 / 16) :
    genReciprocalDistSpectralRadius α G =
        genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) ↔
      Nonempty (G ≃g SimpleGraph.turanGraph n χ) :=
  ⟨(turanGraph_extremal_core hcard hn hG hχ hα0 hα1).2,
    fun ⟨iso⟩ ↦ Iso.genReciprocalDistSpectralRadius_eq iso α⟩

/-- **Maximal $RD_\alpha$-spectral radius for fixed chromatic number** (`0 ≤ α ≤ 7 / 16`):
combines the sharp upper bound `ρ(RD_α(G)) ≤ ρ(RD_α(T_{n, χ}))` and unique Turán-graph
equality characterization for connected graphs of order `n ≥ 2` and chromatic number `χ`. -/
theorem max_spectralRadius_of_chromaticNumber_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n χ : ℕ} (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hG : G.Connected)
    (hχ : G.chromaticNumber = (χ : ℕ∞)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 7 / 16) :
    genReciprocalDistSpectralRadius α G ≤
        genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) ∧
      (genReciprocalDistSpectralRadius α G =
          genReciprocalDistSpectralRadius α (SimpleGraph.turanGraph n χ) ↔
        Nonempty (G ≃g SimpleGraph.turanGraph n χ)) :=
  ⟨Connected.genReciprocalDistSpectralRadius_le_turanGraph hcard hn hG hχ hα0 hα1,
    Connected.genReciprocalDistSpectralRadius_eq_turanGraph_iff hcard hn hG hχ hα0 hα1⟩

/-- The Turán graph `SimpleGraph.turanGraph n χ` is connected whenever `2 ≤ χ` and `χ ≤ n`. -/
theorem connected_turanGraph {n χ : ℕ} (hχ : 2 ≤ χ) (hχn : χ ≤ n) :
    (SimpleGraph.turanGraph n χ).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases hmod : u.val % χ = v.val % χ
  · let r := (u.val % χ + 1) % χ
    have hr_lt : r < χ := Nat.mod_lt _ (by omega)
    let w : Fin n := ⟨r, lt_of_lt_of_le hr_lt hχn⟩
    have hu_lt : u.val % χ < χ := Nat.mod_lt _ (by omega)
    have hr_ne : r ≠ u.val % χ := by
      dsimp [r]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hu_lt) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show u.val % χ + 1 = χ from heq, Nat.mod_self]; omega
    have hw_mod : w.val % χ = r := Nat.mod_eq_of_lt hr_lt
    have hadj1 : (SimpleGraph.turanGraph n χ).Adj u w := by
      rw [SimpleGraph.turanGraph_adj, hw_mod]; exact hr_ne.symm
    have hadj2 : (SimpleGraph.turanGraph n χ).Adj w v := by
      rw [SimpleGraph.turanGraph_adj, hw_mod, ← hmod]; exact hr_ne
    exact hadj1.reachable.trans hadj2.reachable
  · exact (SimpleGraph.turanGraph_adj.mpr hmod).reachable

/-- The Turán graph `SimpleGraph.turanGraph n χ` has chromatic number `χ` whenever `1 ≤ χ` and
`χ ≤ n`. -/
theorem chromaticNumber_turanGraph {n χ : ℕ} (hχ : 1 ≤ χ) (hχn : χ ≤ n) :
    (SimpleGraph.turanGraph n χ).chromaticNumber = (χ : ℕ∞) := by
  have hle : (SimpleGraph.turanGraph n χ).chromaticNumber ≤ (χ : ℕ∞) := by
    let C : (SimpleGraph.turanGraph n χ).Coloring (Fin χ) :=
      SimpleGraph.Coloring.mk (fun v ↦ ⟨v.val % χ, Nat.mod_lt _ hχ⟩)
        fun {u v} hadj heq ↦ hadj (congrArg Fin.val heq)
    simpa using C.colorable.chromaticNumber_le
  have hge : (χ : ℕ∞) ≤ (SimpleGraph.turanGraph n χ).chromaticNumber := by
    by_contra hlt; push Not at hlt
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, χ = m + 1 := ⟨χ - 1, by omega⟩
    have hle' : (SimpleGraph.turanGraph n (m + 1)).chromaticNumber ≤ (m : ℕ∞) :=
      ENat.lt_natCast_add_one_iff.mp (by simpa using hlt)
    obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle'
    let g : Fin (m + 1) → Fin m := fun i ↦ C ⟨i.val, lt_of_lt_of_le i.isLt hχn⟩
    have hginj : Function.Injective g := fun i j hij ↦ by
      by_contra hne
      have hadj : (SimpleGraph.turanGraph n (m + 1)).Adj ⟨i.val, lt_of_lt_of_le i.isLt hχn⟩
          ⟨j.val, lt_of_lt_of_le j.isLt hχn⟩ := by
        rw [SimpleGraph.turanGraph_adj]
        dsimp only
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]
        exact Fin.val_ne_of_ne hne
      exact C.valid hadj hij
    have hcard := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_fin] at hcard
    omega
  exact le_antisymm hle hge

end ChromaticExtremal

/-! ### 4. Maximal Spectral Radius for Fixed Independence Number -/

section IndependenceExtremal

private lemma indepNum_bounds_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ}
    (hcard : Fintype.card V = n) (hn : 2 ≤ n) (hG : G.Connected) (hk : G.indepNum = k) :
    1 ≤ k ∧ k ≤ n - 1 := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hk1 : 1 ≤ k := by
    have hs : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    simpa [hk] using hs.card_le_indepNum
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₁, hv₁⟩ := exists_ne v₀
  obtain ⟨w⟩ := hG v₀ v₁
  have hadj : ∃ a b : V, G.Adj a b := by
    cases w with
    | nil => exact (hv₁ rfl).elim
    | cons hadj _ => exact ⟨_, _, hadj⟩
  obtain ⟨a, b, hab⟩ := hadj
  obtain ⟨S, hS⟩ := hk ▸ G.exists_isNIndepSet_indepNum
  have hnot_univ : S ≠ Finset.univ := fun hSu ↦ by
    have ha : a ∈ S := hSu ▸ Finset.mem_univ a
    have hb : b ∈ S := hSu ▸ Finset.mem_univ b
    exact hS.isIndepSet ha hb (G.ne_of_adj hab) hab
  have hlt : S.card < Fintype.card V :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hnot_univ)
  rw [hS.card_eq, hcard] at hlt
  exact ⟨hk1, by omega⟩

private lemma exists_join_supergraph_of_indepNum {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hcard : Fintype.card V = n) (hk : G.indepNum = k) :
    ∃ H : SimpleGraph V, G ≤ H ∧
      Nonempty (H ≃g (⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k)))) := by
  classical
  obtain ⟨S, hS⟩ := hk ▸ G.exists_isNIndepSet_indepNum
  have hS_compl : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS.card_eq]
  let e1 : {v : V // v ∈ S} ≃ Fin k :=
    (Equiv.subtypeEquivRight fun v ↦ by simp).trans (S.equivFin.trans (finCongr hS.card_eq))
  let e2 : {v : V // v ∉ S} ≃ Fin (n - k) :=
    (Equiv.subtypeEquivRight fun v ↦ by simp).trans
      ((Finset.univ \ S).equivFin.trans (finCongr hS_compl))
  let eV : V ≃ Fin k ⊕ Fin (n - k) :=
    (Equiv.sumCompl (fun v : V ↦ v ∈ S)).symm.trans (Equiv.sumCongr e1 e2)
  let H : SimpleGraph V :=
    SimpleGraph.comap eV ((⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k))))
  have heV_in : ∀ {v : V} (hv : v ∈ S), eV v = Sum.inl (e1 ⟨v, hv⟩) := fun hv ↦ by simp [eV, hv]
  have heV_out : ∀ {v : V} (hv : v ∉ S), eV v = Sum.inr (e2 ⟨v, hv⟩) := fun hv ↦ by simp [eV, hv]
  have hGH : G ≤ H := fun u v hadj ↦ by
    change ((⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k)))).Adj (eV u) (eV v)
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact (hS.isIndepSet hu hv (G.ne_of_adj hadj) hadj).elim
    · rw [heV_in hu, heV_out hv]; exact SimpleGraph.join_adj_inl_inr _ _
    · rw [heV_out hu, heV_in hv]; exact SimpleGraph.join_adj_inr_inl _ _
    · rw [heV_out hu, heV_out hv, SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
      intro hEq
      exact G.ne_of_adj hadj (eV.injective ((heV_out hu).trans
        ((congrArg Sum.inr hEq).trans (heV_out hv).symm)))
  exact ⟨H, hGH, ⟨⟨eV, @fun _ _ ↦ Iff.rfl⟩⟩⟩

private lemma indepNum_eq_one_of_card_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hcard : Fintype.card V = 1) (hG : G.Connected) (hk : G.indepNum = k) : k = 1 := by
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨S, hS⟩ := hk ▸ G.exists_isNIndepSet_indepNum
  have hle : k ≤ 1 := by
    calc k = S.card := hS.card_eq.symm
      _ ≤ Fintype.card V := Finset.card_le_univ S
      _ = 1 := hcard
  have hge : 1 ≤ k := by
    have hs : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    simpa [hk] using hs.card_le_indepNum
  omega

private lemma indepNum_extremal_core {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n k : ℕ} (hcard : Fintype.card V = n) (hG : G.Connected) (hk : G.indepNum = k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
        ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
          Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
            4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 ∧
      (genReciprocalDistSpectralRadius α G =
          ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
            Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
              4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 ↔
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k))))) := by
  have : Nonempty V := hG.nonempty
  have hn_pos : 1 ≤ n := hcard ▸ Fintype.card_pos
  rcases eq_or_lt_of_le hn_pos with hn1 | hn2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hk1 := indepNum_eq_one_of_card_eq_one (by omega) hG hk
    have hrhs0 :
        ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
          Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
            4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 = 0 := by
      rw [← hn1, hk1]; simp only [Nat.cast_one]
      have hrad : ((1 - α) * 1 + 2 * α * 1 - 3 * 1 / 2 - 1 / 2) ^ 2 +
          4 * (1 - α) ^ 2 * 1 * (1 - 1) = (1 - α) ^ 2 := by ring
      rw [hrad, Real.sqrt_sq (sub_nonneg.mpr hα1.le)]; linarith
    rw [genReciprocalDistSpectralRadius_subsingleton, hrhs0]
    refine ⟨le_rfl, ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩⟩
    have hcard_eq : Fintype.card V = Fintype.card (Fin k ⊕ Fin (n - k)) := by
      simp [hcard, hk1, ← hn1]
    exact ⟨⟨Fintype.equivOfCardEq hcard_eq, @fun a b ↦ by
      have hab : a = b := Subsingleton.elim a b
      subst hab; simp⟩⟩
  · obtain ⟨hk1, hkn1⟩ := indepNum_bounds_of_connected hcard hn2 hG hk
    obtain ⟨H, hGH, ⟨isoH⟩⟩ := exists_join_supergraph_of_indepNum hcard hk
    have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
    have : Nonempty (Fin (n - k)) := ⟨⟨0, by omega⟩⟩
    have hH_val :
        genReciprocalDistSpectralRadius α H =
          ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
            Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
              4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 := by
      rw [Iso.genReciprocalDistSpectralRadius_eq isoH α,
        genReciprocalDistSpectralRadius_bot_join_top hα0 hα1.le]
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega : k ≤ n)
      have hkadd : (k : ℝ) + ((n : ℝ) - (k : ℝ)) = (n : ℝ) := by ring
      simp only [Fintype.card_fin, hsub, hkadd]
    rw [← hH_val]
    refine ⟨Connected.genReciprocalDistSpectralRadius_mono_of_le hG hGH hα0 hα1.le, ?_⟩
    rw [Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGH hα0 hα1]
    refine ⟨fun heq ↦ ⟨heq ▸ isoH⟩, fun ⟨isoG⟩ ↦ ?_⟩
    rw [← Connected.genReciprocalDistSpectralRadius_eq_iff_eq_of_le hG hGH hα0 hα1,
      Iso.genReciprocalDistSpectralRadius_eq isoG α,
      ← Iso.genReciprocalDistSpectralRadius_eq isoH α]

/-- **Independence-number spectral radius upper bound** (`0 ≤ α < 1`): for a connected graph `G`
on `n` vertices with independence number `k`, `ρ(RD_α(G))` is bounded above by the spectral radius
of `(⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k)))`. -/
theorem Connected.genReciprocalDistSpectralRadius_le_of_indepNum {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n k : ℕ} (hcard : Fintype.card V = n) (hG : G.Connected)
    (hk : G.indepNum = k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
      ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
        Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
          4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 :=
  (indepNum_extremal_core hcard hG hk hα0 hα1).1

/-- **Independence-number extremal equality characterization** (`0 ≤ α < 1`): equality holds in
the independence-number spectral radius bound if and only if `G` is isomorphic to
`(⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k)))`. -/
theorem Connected.genReciprocalDistSpectralRadius_eq_iff_of_indepNum {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {n k : ℕ} (hcard : Fintype.card V = n) (hG : G.Connected)
    (hk : G.indepNum = k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G =
        ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
          Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
            4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 ↔
      Nonempty (G ≃g (⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k)))) :=
  (indepNum_extremal_core hcard hG hk hα0 hα1).2

/-- **Maximal $RD_\alpha$-spectral radius for fixed independence number** (`0 ≤ α < 1`):
combines the sharp upper bound `ρ(RD_α(G)) ≤ ρ(RD_α(K̄_k ∨ K_{n-k}))` and unique extremal
characterization for connected graphs of order `n` and independence number `k`. -/
theorem max_spectralRadius_of_indepNum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n k : ℕ} (hcard : Fintype.card V = n) (hG : G.Connected)
    (hk : G.indepNum = k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    genReciprocalDistSpectralRadius α G ≤
        ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
          Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
            4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 ∧
      (genReciprocalDistSpectralRadius α G =
          ((1 + α) * (n : ℝ) - (k : ℝ) / 2 - 3 / 2 +
            Real.sqrt (((1 - α) * (n : ℝ) + 2 * α * (k : ℝ) - 3 * (k : ℝ) / 2 - 1 / 2) ^ 2 +
              4 * (1 - α) ^ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) / 2 ↔
        Nonempty (G ≃g (⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin (n - k))))) :=
  ⟨Connected.genReciprocalDistSpectralRadius_le_of_indepNum hcard hG hk hα0 hα1,
    Connected.genReciprocalDistSpectralRadius_eq_iff_of_indepNum hcard hG hk hα0 hα1⟩

/-- The join `(⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin m))` has independence number `k`
whenever `1 ≤ k`. -/
theorem indepNum_bot_join_top {k m : ℕ} (hk : 1 ≤ k) :
    ((⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin m))).indepNum = k := by
  classical
  let G := (⊥ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin m))
  let S : Finset (Fin k ⊕ Fin m) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  have hS_indep : G.IsIndepSet (S : Set (Fin k ⊕ Fin m)) := by
    intro u hu v hv _ hadj
    rw [Finset.mem_coe, Finset.mem_map] at hu hv
    obtain ⟨i, -, rfl⟩ := hu; obtain ⟨j, -, rfl⟩ := hv
    simp [G] at hadj
  have hge : k ≤ G.indepNum := by
    have h := hS_indep.card_le_indepNum
    simpa [S] using h
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  have hle : G.indepNum ≤ k := by
    rw [← hT.card_eq]
    by_cases hex : ∃ j : Fin m, Sum.inr j ∈ T
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsub : T ⊆ {Sum.inr j₀} := fun x hx ↦ by
        rw [Finset.mem_singleton]
        rcases x with i | j
        · exact absurd (SimpleGraph.join_adj_inl_inr i j₀)
            (hT.isIndepSet hx hj₀ Sum.inl_ne_inr)
        · by_contra hne
          exact hT.isIndepSet hx hj₀ hne
            (SimpleGraph.join_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne))
      exact (Finset.card_le_card hsub).trans (by simp [hk])
    · push Not at hex
      have hsub : T ⊆ S := fun x hx ↦ by
        rcases x with i | j
        · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        · exact absurd hx (hex j)
      exact (Finset.card_le_card hsub).trans_eq (by simp [S])
  exact le_antisymm hle hge

end IndependenceExtremal

end Papers.arxiv_2204_03787
