module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.ProjectiveSpace

import PaperLib.Combinatorics.Configuration.BlockDesign
import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.Domination.EdgeDomination
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_14339.DesignBounds
import Papers.arxiv_2211_14339.ProjectivePolarity
import Papers.arxiv_2211_14339.SymmetricMatching

/-!
# Projective Point-Hyperplane and Point-Subspace Edge Domination

Formalizes the remainder of Section 6.1 (`main.tex`, lines
722–802, `arXiv:2211.14339v1`) for finite Desarguesian projective spaces `PG(n, F)`:
1. Unconditional construction of equinumerous incidence-free point-hyperplane pairs of size
   `Θ(q ^ ((n + 1) / 2))` for all `2 ≤ n` and all finite fields `F` (splitting into explicit
   coordinate constructions for odd `n` and lifts from `PG(2, F)` for even `n`, with upper bound
   via symmetric design theory).
2. Unconditional lower bound `θ_n - (3 / 2) * q ^ ((n + 1) / 2) ≤ γ_e(PG(n, F))` and two-sided
   `θ_n - Θ_q(q ^ ((n + 1) / 2))` bounds for point-hyperplane designs whenever `100 ≤ θ_{n - 1}`
   (including `99 ≤ q` for all `2 ≤ n` and `7 ≤ n` for all finite fields `F`).
3. Exact edge domination number `γ_e = θ_n - q` for points and lines (`k = 1`, `3 ≤ n`) and
   `γ_e = θ_n` for points and `k`-spaces (`1 < k < n - 1`, `3 ≤ n`).

## Main declarations

- **Equinumerous incidence-free point-hyperplane pairs**:
  `Papers.arxiv_2211_14339.exists_equinumerous_incidenceFree_hyperplane_odd`,
  `Papers.arxiv_2211_14339.exists_equinumerous_incidenceFree_hyperplane_even`,
  `Papers.arxiv_2211_14339.exists_equinumerous_incidenceFree_hyperplane`.
- **Point-hyperplane edge domination bounds**:
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_ge`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_bounds`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_bounds_of_card_ge`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_bounds_of_dim_ge`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_asymptotic_field`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_asymptotic_dim`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_projHyperplane_bounds_all`.
- **Point-subspace exact edge domination (`1 ≤ k < n - 1`, `3 ≤ n`)**:
  `Papers.arxiv_2211_14339.edgeDominationNumber_projSubspace_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.14339v1`), Section 6.1:
- `\label{ResIncidenceFreeHyperplanes}` (`lines 724-727`):
  `exists_equinumerous_incidenceFree_hyperplane_odd`,
  `exists_equinumerous_incidenceFree_hyperplane_even`,
  `exists_equinumerous_incidenceFree_hyperplane`.
- Unlabelled point-hyperplane corollary (`lines 729-748`):
  `edgeDominationNumber_projHyperplane_ge`, `edgeDominationNumber_projHyperplane_bounds`,
  `edgeDominationNumber_projHyperplane_bounds_of_card_ge`,
  `edgeDominationNumber_projHyperplane_bounds_of_dim_ge`,
  `edgeDominationNumber_projHyperplane_asymptotic_field`,
  `edgeDominationNumber_projHyperplane_asymptotic_dim`,
  `edgeDominationNumber_projHyperplane_bounds_all`.
- Unlabelled point-`k`-space proposition (`lines 753-801`):
  `edgeDominationNumber_projSubspace_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Incidence-Free Point-Hyperplane Pairs in `PG(n, F)` -/

section IncidenceFreeHyperplanes

private def oddVec {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m)
    (x₀ : F) (u : Fin (m - 1) → F) (x₁ : F) (w : Fin (m - 1) → F) : Fin (n + 1) → F :=
  fun i ↦
    have hiLt : i.1 < n + 1 := i.2
    if h0 : i.1 = 0 then x₀
    else if h1 : i.1 < m then u ⟨i.1 - 1, by omega⟩
    else if h2 : i.1 = m then x₁
    else w ⟨i.1 - (m + 1), by omega⟩

private lemma oddVec_zero {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m)
    (x₀ : F) (u : Fin (m - 1) → F) (x₁ : F) (w : Fin (m - 1) → F) :
    oddVec hm hn x₀ u x₁ w ⟨0, by omega⟩ = x₀ := by
  simp [oddVec]

private lemma oddVec_mid {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m)
    (x₀ : F) (u : Fin (m - 1) → F) (x₁ : F) (w : Fin (m - 1) → F) :
    oddVec hm hn x₀ u x₁ w ⟨m, by omega⟩ = x₁ := by
  have hm0 : m ≠ 0 := by omega
  simp [oddVec, hm0]

private lemma oddVec_left {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m)
    (x₀ : F) (u : Fin (m - 1) → F) (x₁ : F) (w : Fin (m - 1) → F) (j : Fin (m - 1)) :
    oddVec hm hn x₀ u x₁ w ⟨j.1 + 1, by omega⟩ = u j := by
  have hj2 : j.1 + 1 < m := by omega
  simp [oddVec, hj2]

private lemma oddVec_right {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m)
    (x₀ : F) (u : Fin (m - 1) → F) (x₁ : F) (w : Fin (m - 1) → F) (j : Fin (m - 1)) :
    oddVec hm hn x₀ u x₁ w ⟨m + 1 + j.1, by omega⟩ = w j := by
  have hj2 : ¬ m + 1 + j.1 < m := by omega
  have hj3 : m + 1 + j.1 ≠ m := by omega
  simp [oddVec, hj2, hj3]

private lemma oddVec_ne_zero_left {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m)
    (hn : n + 1 = 2 * m) (u : Fin (m - 1) → F) (t : F) :
    oddVec hm hn (1 : F) u t 0 ≠ 0 := fun h0 ↦
  one_ne_zero ((oddVec_zero hm hn (1 : F) u t 0).symm.trans (congrFun h0 ⟨0, by omega⟩))

private lemma oddVec_ne_zero_right {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m)
    (hn : n + 1 = 2 * m) (s : F) (w : Fin (m - 1) → F) :
    oddVec hm hn s 0 (1 : F) w ≠ 0 := fun h0 ↦
  one_ne_zero ((oddVec_mid hm hn s 0 (1 : F) w).symm.trans (congrFun h0 ⟨m, by omega⟩))

private lemma oddVec_mk_left_inj {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m)
    (hn : n + 1 = 2 * m) :
    Function.Injective (fun p : F × (Fin (m - 1) → F) ↦
      Projectivization.mk F (oddVec hm hn 1 p.2 p.1 0) (oddVec_ne_zero_left hm hn p.2 p.1)) := by
  rintro ⟨t₁, u₁⟩ ⟨t₂, u₂⟩ heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hc0 : c * 1 = 1 := by
    have h0 := congrFun hc ⟨0, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, oddVec_zero] using h0
  have hc1 : c = 1 := by simpa only [mul_one] using hc0
  have ht : t₂ = t₁ := by
    have hm' := congrFun hc ⟨m, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, oddVec_mid] using hm'
  have hu : u₂ = u₁ := funext fun j ↦ by
    have hj := congrFun hc ⟨j.1 + 1, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, oddVec_left] using hj
  exact Prod.ext ht.symm hu.symm

private lemma oddVec_mk_right_inj {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m)
    (hn : n + 1 = 2 * m) :
    Function.Injective (fun p : F × (Fin (m - 1) → F) ↦
      Projectivization.mk F (oddVec hm hn p.1 0 1 p.2) (oddVec_ne_zero_right hm hn p.1 p.2)) := by
  rintro ⟨s₁, w₁⟩ ⟨s₂, w₂⟩ heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hcm : c * 1 = 1 := by
    have hm' := congrFun hc ⟨m, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, oddVec_mid] using hm'
  have hc1 : c = 1 := by simpa only [mul_one] using hcm
  have hs : s₂ = s₁ := by
    have h0 := congrFun hc ⟨0, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, oddVec_zero] using h0
  have hw : w₂ = w₁ := funext fun j ↦ by
    have hj := congrFun hc ⟨m + 1 + j.1, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, oddVec_right] using hj
  exact Prod.ext hs.symm hw.symm

private lemma oddVec_dot_eq {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m)
    (t s : F) (u w : Fin (m - 1) → F) :
    ∑ i : Fin (n + 1), oddVec hm hn 1 u t 0 i * oddVec hm hn s 0 1 w i = s + t := by
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let iₘ : Fin (n + 1) := ⟨m, by omega⟩
  have hne : iₘ ≠ i₀ := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [iₘ, i₀] at hv
    omega
  let f : Fin (n + 1) → F := fun i ↦ oddVec hm hn 1 u t 0 i * oddVec hm hn s 0 1 w i
  have hf0 : f i₀ = s := by
    dsimp only [f, i₀]
    rw [oddVec_zero, oddVec_zero, one_mul]
  have hfm : f iₘ = t := by
    dsimp only [f, iₘ]
    rw [oddVec_mid, oddVec_mid, mul_one]
  have hf_other : ∀ i : Fin (n + 1), i ≠ i₀ → i ≠ iₘ → f i = 0 := by
    intro i hi0 him
    have hi0' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    have him' : i.1 ≠ m := fun h ↦ him (Fin.ext h)
    dsimp only [f, oddVec]
    by_cases hlt : i.1 < m
    · simp [hi0', hlt]
    · simp [hi0', hlt, him']
  change ∑ i : Fin (n + 1), f i = s + t
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ iₘ⟩),
    hf0, hfm]
  have hzero : ∑ i ∈ (Finset.univ.erase i₀).erase iₘ, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact hf_other i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (Finset.mem_erase.mp hi).1
  rw [hzero, add_zero]

/-- **De Winter–Schillewaert–Verstraëte incidence-free pair (odd dimension)**: when
`n + 1 = 2 * m` (`1 ≤ m`), `PG(n, F)` admits an equinumerous incidence-free pair `(X, Y)` of
points and hyperplanes of size at least `(1 / 3) * q ^ m`. -/
theorem exists_equinumerous_incidenceFree_hyperplane_odd (F : Type*) [Field F] [Fintype F]
    {n m : ℕ} (hm : 1 ≤ m) (hn : n + 1 = 2 * m) :
    ∃ (X : Finset (ProjPoint F n)) (Y : Finset (ProjHyperplane F n)),
      IsEquinumerousIncidenceFree X Y ∧
        (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ m ≤ (X.card : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨A, -, hAcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (n := q / 2)
      (by rw [Finset.card_univ]; exact Nat.div_le_self q 2)
  let negA : Finset F := A.image (-·)
  have hnegA_card : negA.card ≤ q / 2 := Finset.card_image_le.trans hAcard.le
  have hcomp_card : q / 2 ≤ (Finset.univ \ negA).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ negA), Finset.card_univ]
    change q / 2 ≤ q - negA.card
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcomp_card
  have hn1 : 1 ≤ n := by omega
  let ptMap : F × (Fin (m - 1) → F) → ProjPoint F n := fun p ↦
    Projectivization.mk F (oddVec hm hn 1 p.2 p.1 0) (oddVec_ne_zero_left hm hn p.2 p.1)
  let hypMap : F × (Fin (m - 1) → F) → ProjHyperplane F n := fun p ↦
    Dual.ofDual ((projPolarity F n hn1).pointEquiv
      (Projectivization.mk F (oddVec hm hn p.1 0 1 p.2) (oddVec_ne_zero_right hm hn p.1 p.2)))
  have hhyp_inj : Function.Injective hypMap :=
    Dual.ofDual.injective.comp
      ((projPolarity F n hn1).pointEquiv.injective.comp (oddVec_mk_right_inj hm hn))
  let X : Finset (ProjPoint F n) := (A ×ˢ (Finset.univ : Finset (Fin (m - 1) → F))).image ptMap
  let Y : Finset (ProjHyperplane F n) :=
    (B ×ˢ (Finset.univ : Finset (Fin (m - 1) → F))).image hypMap
  refine ⟨X, Y, ⟨?_, ?_⟩, ?_⟩
  · intro p hp H hH hpH
    obtain ⟨⟨t, u⟩, htu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨⟨s, w⟩, hsw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
    have htA : t ∈ A := (Finset.mem_product.mp htu).1
    have hsB : s ∈ B := (Finset.mem_product.mp hsw).1
    have hnot : s ∉ negA := (Finset.mem_sdiff.mp (hBsub hsB)).2
    have hne0 : s + t ≠ 0 := fun h0 ↦
      hnot (Finset.mem_image.mpr ⟨t, htA, (eq_neg_of_add_eq_zero_left h0).symm⟩)
    have hadj : polarityAdj (projPolarity F n hn1)
        (Projectivization.mk F (oddVec hm hn 1 u t 0) (oddVec_ne_zero_left hm hn u t))
        (Projectivization.mk F (oddVec hm hn s 0 1 w) (oddVec_ne_zero_right hm hn s w)) :=
      polarityAdj_iff.mpr hpH
    rw [polarityAdj_projPolarity_iff hn1, oddVec_dot_eq] at hadj
    exact hne0 hadj
  · rw [Finset.card_image_of_injective _ (oddVec_mk_left_inj hm hn),
      Finset.card_image_of_injective _ hhyp_inj, Finset.card_product, Finset.card_product,
      hAcard, hBcard]
  · rw [Finset.card_image_of_injective _ (oddVec_mk_left_inj hm hn), Finset.card_product, hAcard,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hnat : q ≤ 3 * (q / 2) := by omega
    have hreal : (q : ℝ) ≤ 3 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have h13 : (1 / 3 : ℝ) * (q : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by linarith
    have hpow : (q : ℝ) ^ m = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    rw [Nat.cast_mul, Nat.cast_pow, hpow]
    nlinarith [pow_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ)) (m - 1)]

private def evenVec {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m)
    (a : Fin 3 → F) (u w : Fin (m - 1) → F) : Fin (n + 1) → F := fun i ↦
  if h3 : i.1 < 3 then a ⟨i.1, h3⟩
  else if hm2 : i.1 < m + 2 then u ⟨i.1 - 3, by omega⟩
  else w ⟨i.1 - (m + 2), by omega⟩

private lemma evenVec_castLE {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m)
    (a : Fin 3 → F) (u w : Fin (m - 1) → F) (j : Fin 3) :
    evenVec hm hn a u w (Fin.castLE (by omega : 3 ≤ n + 1) j) = a j := by
  simp [evenVec]

private lemma evenVec_mid {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m)
    (a : Fin 3 → F) (u w : Fin (m - 1) → F) (j : Fin (m - 1)) :
    evenVec hm hn a u w ⟨3 + j.1, by omega⟩ = u j := by
  have hj3 : ¬ (3 + j.1 < 3) := by omega
  have hjm : 3 + j.1 < m + 2 := by omega
  simp only [evenVec, hj3, ↓reduceDIte, hjm]
  congr 1
  ext
  simp

private lemma evenVec_right {F : Type*} {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m)
    (a : Fin 3 → F) (u w : Fin (m - 1) → F) (j : Fin (m - 1)) :
    evenVec hm hn a u w ⟨m + 2 + j.1, by omega⟩ = w j := by
  have hj3 : ¬ (m + 2 + j.1 < 3) := by omega
  have hjm : ¬ (m + 2 + j.1 < m + 2) := by omega
  simp only [evenVec, hj3, ↓reduceDIte, hjm]
  congr 1
  ext
  simp

private lemma evenVec_ne_zero {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m)
    {a : Fin 3 → F} (ha : a ≠ 0) (u w : Fin (m - 1) → F) :
    evenVec hm hn a u w ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  intro h0
  exact hj ((evenVec_castLE hm hn a u w j).symm.trans
    (congrFun h0 (Fin.castLE (by omega : 3 ≤ n + 1) j)))

private lemma evenVec_dot_eq {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m)
    (a b : Fin 3 → F) (u w : Fin (m - 1) → F) :
    ∑ i : Fin (n + 1), evenVec hm hn a u 0 i * evenVec hm hn b 0 w i =
      ∑ j : Fin 3, a j * b j := by
  let s : Finset (Fin (n + 1)) := Finset.univ.image (Fin.castLE (by omega : 3 ≤ n + 1))
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), i ∉ s →
      evenVec hm hn a u 0 i * evenVec hm hn b 0 w i = 0 := by
    intro i _ his
    have h3 : ¬ (i.1 < 3) := fun hlt ↦ his (Finset.mem_image.mpr
      ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    dsimp only [evenVec]
    by_cases hm2 : i.1 < m + 2
    · simp [h3, hm2]
    · simp [h3, hm2]
  rw [← Finset.sum_subset (Finset.subset_univ s) hzero,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.castLE_injective (by omega : 3 ≤ n + 1) h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evenVec_castLE, evenVec_castLE]

private lemma evenVec_mk_left_inj {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 * m) :
    Function.Injective (fun p : ProjPoint F 2 × (Fin (m - 1) → F) ↦
      Projectivization.mk F (evenVec hm hn p.1.rep p.2 0)
        (evenVec_ne_zero hm hn p.1.rep_ne_zero p.2 0)) := by
  rintro ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hrep : c • p₂.rep = p₁.rep := funext fun j ↦ by
    have hj := congrFun hc (Fin.castLE (by omega : 3 ≤ n + 1) j)
    simpa only [Pi.smul_apply, smul_eq_mul, evenVec_castLE] using hj
  have hp : p₁ = p₂ := by
    rw [← p₁.mk_rep, ← p₂.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, hrep⟩
  subst hp
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p₁.rep_ne_zero
  have hc1 : c = 1 := by
    have h0 := congrFun hrep j₀
    rw [Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hj₀ (h0.trans (one_mul _).symm)
  have hu : u₂ = u₁ := funext fun j ↦ by
    have hj := congrFun hc ⟨3 + j.1, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, evenVec_mid] using hj
  exact Prod.ext rfl hu.symm

private lemma evenVec_mk_right_inj {F : Type*} [Field F] {n m : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 * m) :
    Function.Injective (fun p : ProjPoint F 2 × (Fin (m - 1) → F) ↦
      Projectivization.mk F (evenVec hm hn p.1.rep 0 p.2)
        (evenVec_ne_zero hm hn p.1.rep_ne_zero 0 p.2)) := by
  rintro ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
  have hrep : c • p₂.rep = p₁.rep := funext fun j ↦ by
    have hj := congrFun hc (Fin.castLE (by omega : 3 ≤ n + 1) j)
    simpa only [Pi.smul_apply, smul_eq_mul, evenVec_castLE] using hj
  have hp : p₁ = p₂ := by
    rw [← p₁.mk_rep, ← p₂.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, hrep⟩
  subst hp
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p₁.rep_ne_zero
  have hc1 : c = 1 := by
    have h0 := congrFun hrep j₀
    rw [Pi.smul_apply, smul_eq_mul] at h0
    exact mul_right_cancel₀ hj₀ (h0.trans (one_mul _).symm)
  have hw : w₂ = w₁ := funext fun j ↦ by
    have hj := congrFun hc ⟨m + 2 + j.1, by omega⟩
    simpa only [Pi.smul_apply, smul_eq_mul, hc1, one_mul, evenVec_right] using hj
  exact Prod.ext rfl hw.symm

/-- **De Winter–Schillewaert–Verstraëte incidence-free pair (even dimension)**: when `n = 2 * m`
(`1 ≤ m`), lifting the uniform `PG(2, F)` incidence-free pair produces an equinumerous
incidence-free pair `(X, Y)` of points and hyperplanes in `PG(n, F)` of size at least
`(19 / 100) * q ^ ((n + 1) / 2)`. -/
theorem exists_equinumerous_incidenceFree_hyperplane_even (F : Type*) [Field F] [Fintype F]
    {n m : ℕ} (hm : 1 ≤ m) (hn : n = 2 * m) :
    ∃ (X : Finset (ProjPoint F n)) (Y : Finset (ProjHyperplane F n)),
      IsEquinumerousIncidenceFree X Y ∧
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤ (X.card : ℝ) := by
  classical
  obtain ⟨X₀, Y₀, hXY₀, hX₀⟩ := exists_equinumerous_incidenceFree_projPlane_uniform (F := F)
  let pole : ProjSubspace F 2 1 → ProjPoint F 2 := fun l ↦
    (projPolarity F 2 (by decide)).pointEquiv.symm (Dual.toDual l)
  have hpole_inj : Function.Injective pole :=
    (projPolarity F 2 (by decide)).pointEquiv.symm.injective.comp Dual.toDual.injective
  have hmem_pole_iff : ∀ (p : ProjPoint F 2) (l : ProjSubspace F 2 1),
      p ∈ l ↔ polarityAdj (projPolarity F 2 (by decide)) p (pole l) := by
    intro p l
    rw [polarityAdj_iff]
    simp only [pole, Equiv.apply_symm_apply, Dual.ofDual_toDual]
  have hn1 : 1 ≤ n := by omega
  let ptMap : ProjPoint F 2 × (Fin (m - 1) → F) → ProjPoint F n := fun p ↦
    Projectivization.mk F (evenVec hm hn p.1.rep p.2 0)
      (evenVec_ne_zero hm hn p.1.rep_ne_zero p.2 0)
  let hypMap : ProjSubspace F 2 1 × (Fin (m - 1) → F) → ProjHyperplane F n := fun p ↦
    Dual.ofDual ((projPolarity F n hn1).pointEquiv
      (Projectivization.mk F (evenVec hm hn (pole p.1).rep 0 p.2)
        (evenVec_ne_zero hm hn (pole p.1).rep_ne_zero 0 p.2)))
  have hhyp_inj : Function.Injective hypMap := by
    refine Dual.ofDual.injective.comp ((projPolarity F n hn1).pointEquiv.injective.comp ?_)
    have hcomp : (fun p : ProjSubspace F 2 1 × (Fin (m - 1) → F) ↦
        Projectivization.mk F (evenVec hm hn (pole p.1).rep 0 p.2)
          (evenVec_ne_zero hm hn (pole p.1).rep_ne_zero 0 p.2)) =
        (fun q : ProjPoint F 2 × (Fin (m - 1) → F) ↦
          Projectivization.mk F (evenVec hm hn q.1.rep 0 q.2)
            (evenVec_ne_zero hm hn q.1.rep_ne_zero 0 q.2)) ∘ Prod.map pole id := rfl
    rw [hcomp]
    exact (evenVec_mk_right_inj hm hn).comp (hpole_inj.prodMap Function.injective_id)
  let X : Finset (ProjPoint F n) :=
    (X₀ ×ˢ (Finset.univ : Finset (Fin (m - 1) → F))).image ptMap
  let Y : Finset (ProjHyperplane F n) :=
    (Y₀ ×ˢ (Finset.univ : Finset (Fin (m - 1) → F))).image hypMap
  refine ⟨X, Y, ⟨?_, ?_⟩, ?_⟩
  · intro p hp H hH hpH
    obtain ⟨⟨p₀, u⟩, hp₀u, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨⟨l₀, w⟩, hl₀w, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
    have hadj : polarityAdj (projPolarity F n hn1) (ptMap (p₀, u))
        (Projectivization.mk F (evenVec hm hn (pole l₀).rep 0 w)
          (evenVec_ne_zero hm hn (pole l₀).rep_ne_zero 0 w)) :=
      polarityAdj_iff.mpr hpH
    rw [polarityAdj_projPolarity_iff hn1, evenVec_dot_eq] at hadj
    have hadj2 : polarityAdj (projPolarity F 2 (by decide)) p₀ (pole l₀) := by
      rw [← p₀.mk_rep, ← (pole l₀).mk_rep, polarityAdj_projPolarity_iff (by decide)]
      exact hadj
    have hmem2 : p₀ ∈ l₀ := (hmem_pole_iff p₀ l₀).mpr hadj2
    exact hXY₀.1 p₀ (Finset.mem_coe.mpr (Finset.mem_product.mp hp₀u).1)
      l₀ (Finset.mem_coe.mpr (Finset.mem_product.mp hl₀w).1) hmem2
  · rw [Finset.card_image_of_injective _ (evenVec_mk_left_inj hm hn),
      Finset.card_image_of_injective _ hhyp_inj, Finset.card_product, Finset.card_product,
      hXY₀.2]
  · rw [Finset.card_image_of_injective _ (evenVec_mk_left_inj hm hn), Finset.card_product,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    set q : ℕ := Fintype.card F
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_eq : (q : ℝ) ^ (((n : ℝ) + 1) / 2) =
        (q : ℝ) * Real.sqrt (q : ℝ) * (q : ℝ) ^ (m - 1) := by
      have hexp : ((n : ℝ) + 1) / 2 = (((m - 1 : ℕ) : ℝ) + 1) + 1 / (2 : ℝ) := by
        have hn_r : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn
        have hm_r : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
        rw [hm_r, hn_r]
        ring
      rw [hexp, Real.rpow_add hq_pos, ← Real.sqrt_eq_rpow, Real.rpow_add hq_pos, Real.rpow_one,
        Real.rpow_natCast]
      ring
    have hX₀' : (19 / 100 : ℝ) * ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ (X₀.card : ℝ) := by
      linarith [hX₀]
    rw [hpow_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hX₀' (pow_nonneg hq_pos.le _)

private lemma theta_eq_mul_add_one (q k : ℕ) : theta q (k + 1) = q * theta q k + 1 := by
  rw [theta_eq_sum, theta_eq_sum, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range (k + 1), q ^ (i + 1) =
      ∑ i ∈ Finset.range (k + 1), q * q ^ i :=
    Finset.sum_congr rfl fun i _ ↦ pow_succ' q i
  rw [hsum]

private lemma theta_eq_add_pow (q k : ℕ) : theta q (k + 1) = theta q k + q ^ (k + 1) := by
  rw [theta_eq_sum, theta_eq_sum, Finset.sum_range_succ]

private lemma isBlockDesign_projHyperplane (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 2 ≤ n) :
    IsBlockDesign (ProjPoint F n) (ProjHyperplane F n)
      (theta (Fintype.card F) (n - 1)) (theta (Fintype.card F) (n - 2)) := by
  have hbd := isBlockDesign_projSubspace F (n := n) (k := n - 1) (by omega)
  have hsym := qBinom_symm (Nat.card F) (show 1 ≤ n - 1 by omega)
  have htheta : qBinom (Nat.card F) (n - 1) 1 = theta (Nat.card F) (n - 2) := by
    rw [theta_def, show n - 2 + 1 = n - 1 by omega]
  rw [hsym, htheta, Nat.card_eq_fintype_card] at hbd
  exact hbd

private lemma card_projHyperplane_eq_card_projPoint (F : Type*) [Field F] [Finite F] {n : ℕ}
    [Fintype (ProjPoint F n)] (hn : 1 ≤ n) :
    Fintype.card (ProjPoint F n) = Fintype.card (ProjHyperplane F n) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (natCard_projHyperplane_eq_natCard_projPoint F hn).symm

private lemma card_projPoint_eq_theta (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [Fintype (ProjPoint F n)] :
    Fintype.card (ProjPoint F n) = theta (Fintype.card F) n := by
  rw [← Nat.card_eq_fintype_card, natCard_projPoint, Nat.card_eq_fintype_card]

private lemma projHyperplane_design_bound_le (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) :
    ((theta (Fintype.card F) (n - 1) : ℝ) *
          Real.sqrt ((theta (Fintype.card F) (n - 1) : ℝ) -
            (theta (Fintype.card F) (n - 2) : ℝ)) -
        (theta (Fintype.card F) (n - 1) : ℝ)) /
        (theta (Fintype.card F) (n - 2) : ℝ) + 1 ≤
      (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  set q : ℕ := Fintype.card F
  set k : ℕ := theta q (n - 1)
  set lam : ℕ := theta q (n - 2)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hlam1 : 1 ≤ lam :=
    Nat.succ_le_of_lt (Nat.qBinom_pos q (show 1 ≤ n - 2 + 1 by omega))
  have hk_mul : (k : ℝ) = (q : ℝ) * (lam : ℝ) + 1 := by
    have hnat : k = q * lam + 1 := by
      have h := theta_eq_mul_add_one q (n - 2)
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    exact_mod_cast hnat
  have hk_sub_lam : (k : ℝ) - (lam : ℝ) = (q : ℝ) ^ (n - 1) := by
    have hnat : k = lam + q ^ (n - 1) := by
      have h := theta_eq_add_pow q (n - 2)
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    have hcast : (k : ℝ) = (lam : ℝ) + (q : ℝ) ^ (n - 1) := by exact_mod_cast hnat
    linarith
  set S : ℝ := Real.sqrt ((q : ℝ) ^ (n - 1))
  have hS_le : S ≤ (lam : ℝ) ∨ n = 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · right; rfl
    · left
      have hpow_le : (q : ℝ) ^ (n - 1) ≤ ((lam : ℝ)) ^ 2 := by
        have hexp : n - 1 ≤ 2 * (n - 2) := by omega
        have h1 : (q : ℝ) ^ (n - 1) ≤ (q : ℝ) ^ (2 * (n - 2)) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hexp
        have h2 : (q : ℝ) ^ (2 * (n - 2)) = ((q : ℝ) ^ (n - 2)) ^ 2 := by
          rw [← pow_mul, mul_comm]
        have hq_le_lam : q ^ (n - 2) ≤ lam := by
          change q ^ (n - 2) ≤ theta q (n - 2)
          rw [theta_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        have hsq : ((q : ℝ) ^ (n - 2)) ^ 2 ≤ (lam : ℝ) ^ 2 := by
          have hsq_nat : (q ^ (n - 2)) ^ 2 ≤ lam ^ 2 := Nat.pow_le_pow_left hq_le_lam 2
          exact_mod_cast hsq_nat
        exact h1.trans (h2.symm ▸ hsq)
      calc S ≤ Real.sqrt ((lam : ℝ) ^ 2) := Real.sqrt_le_sqrt hpow_le
        _ = (lam : ℝ) := Real.sqrt_sq (Nat.cast_nonneg lam)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam1
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have herr_le : ((k : ℝ) * S - (k : ℝ)) / (lam : ℝ) + 1 ≤ (q : ℝ) * S := by
    rw [hk_mul]
    have hsplit : (((q : ℝ) * (lam : ℝ) + 1) * S - ((q : ℝ) * (lam : ℝ) + 1)) / (lam : ℝ) + 1 =
        (q : ℝ) * S + (S - 1) / (lam : ℝ) - (q : ℝ) + 1 := by
      field_simp [hlam_pos.ne']
      ring
    rw [hsplit]
    rcases hS_le with hSle | rfl
    · have hdiv1 : (S - 1) / (lam : ℝ) ≤ 1 := (div_le_one hlam_pos).mpr (by linarith)
      linarith
    · have hlam_eq : (lam : ℝ) = 1 := by simp [lam]
      have hS_eq : S = Real.sqrt (q : ℝ) := by simp [S]
      have hsqrt_le : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (q : ℝ) := Real.sqrt_sq (Nat.cast_nonneg q)
      rw [hlam_eq, hS_eq, div_one]
      linarith
  have hqS_eq : (q : ℝ) * S = (q : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hexp : ((n : ℝ) + 1) / 2 = 1 + ((n - 1 : ℕ) : ℝ) / 2 := by
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
      linarith
    have hsqrt_pow : S = (Real.sqrt (q : ℝ)) ^ (n - 1) := by
      have hsq : ((Real.sqrt (q : ℝ)) ^ (n - 1)) ^ 2 = (q : ℝ) ^ (n - 1) := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq_pos.le]
      dsimp only [S]
      rw [← hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_one, Real.rpow_div_two_eq_sqrt _ hq_pos.le,
      Real.rpow_natCast, hsqrt_pow]
  have hqS_nonneg : 0 ≤ (q : ℝ) * S := by
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    nlinarith
  have h32 : (q : ℝ) * S ≤ (3 / 2 : ℝ) * ((q : ℝ) * S) := by linarith [hqS_nonneg]
  rw [hk_sub_lam]
  exact herr_le.trans (h32.trans_eq (congrArg ((3 / 2 : ℝ) * ·) hqS_eq))

/-- **De Winter–Schillewaert–Verstraëte incidence-free pair**: for every `n ≥ 2` and every
finite field `F` of
cardinality `q`, `PG(n, F)` admits an equinumerous incidence-free pair `(X, Y)` of points and
hyperplanes of size `Θ(q ^ ((n + 1) / 2))`, specifically
`(19 / 100) * q ^ ((n + 1) / 2) ≤ |X| ≤ (3 / 2) * q ^ ((n + 1) / 2)`. -/
theorem exists_equinumerous_incidenceFree_hyperplane (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (X : Finset (ProjPoint F n)) (Y : Finset (ProjHyperplane F n)),
      IsEquinumerousIncidenceFree X Y ∧
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤ (X.card : ℝ) ∧
        (X.card : ℝ) ≤ (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have hupper : ∀ {X : Finset (ProjPoint F n)} {Y : Finset (ProjHyperplane F n)},
      IsEquinumerousIncidenceFree X Y →
        (X.card : ℝ) ≤ (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    intro X Y hXY
    let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
    set q : ℕ := Fintype.card F
    set k : ℕ := theta q (n - 1)
    set lam : ℕ := theta q (n - 2)
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hbd : IsBlockDesign (ProjPoint F n) (ProjHyperplane F n) k lam :=
      isBlockDesign_projHyperplane F hn
    have hcard : Fintype.card (ProjPoint F n) = Fintype.card (ProjHyperplane F n) :=
      card_projHyperplane_eq_card_projPoint F (by omega)
    have hP_eq : Fintype.card (ProjPoint F n) = theta q n := card_projPoint_eq_theta F n
    have hk_add : theta q n = k + q ^ n := by
      have h := theta_eq_add_pow q (n - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    have hk_lt : k < Fintype.card (ProjPoint F n) := by
      rw [hP_eq, hk_add]
      exact lt_add_of_pos_right k (pow_pos (by omega) n)
    have hlam1 : 1 ≤ lam :=
      Nat.succ_le_of_lt (Nat.qBinom_pos q (show 1 ≤ n - 2 + 1 by omega))
    have hk2 : 2 ≤ k := by
      have h1 : k = q * lam + 1 := by
        have h := theta_eq_mul_add_one q (n - 2)
        rwa [show n - 2 + 1 = n - 1 by omega] at h
      nlinarith
    have hP2 : 2 ≤ Fintype.card (ProjPoint F n) := by omega
    have hsym := card_le_of_isIncidenceFree_symmetric_design
      (P := ProjPoint F n) (L := ProjHyperplane F n) hcard hP2 hk_lt hlam1 hXY.1 hXY.2
    have hrew : (k : ℝ) * ((Real.sqrt ((k : ℝ) - (lam : ℝ)) - 1) / (lam : ℝ)) + 1 =
        ((k : ℝ) * Real.sqrt ((k : ℝ) - (lam : ℝ)) - (k : ℝ)) / (lam : ℝ) + 1 := by ring
    rw [hrew] at hsym
    exact hsym.trans (projHyperplane_design_bound_le F hn)
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_eq : n = 2 * m := by omega
    obtain ⟨X, Y, hXY, hcard⟩ :=
      exists_equinumerous_incidenceFree_hyperplane_even F (by omega) hm_eq
    exact ⟨X, Y, hXY, hcard, hupper hXY⟩
  · have hm_eq : n + 1 = 2 * (m + 1) := by omega
    obtain ⟨X, Y, hXY, hcard⟩ :=
      exists_equinumerous_incidenceFree_hyperplane_odd F (by omega) hm_eq
    refine ⟨X, Y, hXY, ?_, hupper hXY⟩
    have hexp : (((n : ℝ) + 1) / 2) = ((m + 1 : ℕ) : ℝ) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm_eq
      push_cast at hcast ⊢
      linarith
    rw [hexp, Real.rpow_natCast]
    have hpow0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (m + 1) := pow_nonneg (Nat.cast_nonneg _) _
    nlinarith

end IncidenceFreeHyperplanes

/-! ### Point-Hyperplane Edge Domination Bounds (`main.tex:729-735`) -/

section HyperplaneDominationBounds

/-- **Unconditional point-hyperplane edge domination lower bound**: for all `2 ≤ n` and every
finite field `F` of cardinality `q`,
`θ_n(q) - (3 / 2) * q ^ ((n + 1) / 2) ≤ γ_e(PG(n, F))`. -/
theorem edgeDominationNumber_projHyperplane_ge (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) :
    (theta (Fintype.card F) n : ℝ) -
        (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
      (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) := by
  let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
  set q : ℕ := Fintype.card F
  set k : ℕ := theta q (n - 1)
  set lam : ℕ := theta q (n - 2)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hbd : IsBlockDesign (ProjPoint F n) (ProjHyperplane F n) k lam :=
    isBlockDesign_projHyperplane F hn
  have hcard : Fintype.card (ProjPoint F n) = Fintype.card (ProjHyperplane F n) :=
    card_projHyperplane_eq_card_projPoint F (by omega)
  have hP_eq : Fintype.card (ProjPoint F n) = theta q n := card_projPoint_eq_theta F n
  have hk_add : theta q n = k + q ^ n := by
    have h := theta_eq_add_pow q (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  have hk_lt : k < Fintype.card (ProjPoint F n) := by
    rw [hP_eq, hk_add]
    exact lt_add_of_pos_right k (pow_pos (by omega) n)
  have hlam1 : 1 ≤ lam :=
    Nat.succ_le_of_lt (Nat.qBinom_pos q (show 1 ≤ n - 2 + 1 by omega))
  have hk2 : 2 ≤ k := by
    have h1 : k = q * lam + 1 := by
      have h := theta_eq_mul_add_one q (n - 2)
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    nlinarith
  have hP2 : 2 ≤ Fintype.card (ProjPoint F n) := by omega
  have hlow := edgeDominationNumber_ge_sub_of_symmetric_design
    (P := ProjPoint F n) (L := ProjHyperplane F n) (k := k) (lam := lam) hcard hP2 hk_lt hlam1
  have herr_le' := projHyperplane_design_bound_le F hn
  rw [hP_eq] at hlow
  linarith only [hlow, herr_le']

/-- **Two-sided point-hyperplane edge domination bounds**: for every `2 ≤ n` and finite field `F`
with `100 ≤ theta (Fintype.card F) (n - 1)`,
`θ_n(q) - (3 / 2) * q ^ ((n + 1) / 2) ≤ γ_e(PG(n, F)) ≤ θ_n(q) - (19 / 100) * q ^ ((n + 1) / 2)`.
-/
theorem edgeDominationNumber_projHyperplane_bounds (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) (hk : 100 ≤ theta (Fintype.card F) (n - 1)) :
    (theta (Fintype.card F) n : ℝ) -
        (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
      (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ∧
    (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
      (theta (Fintype.card F) n : ℝ) -
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  refine ⟨edgeDominationNumber_projHyperplane_ge F hn, ?_⟩
  let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
  set q : ℕ := Fintype.card F
  have hbd : IsBlockDesign (ProjPoint F n) (ProjHyperplane F n)
      (theta q (n - 1)) (theta q (n - 2)) := isBlockDesign_projHyperplane F hn
  have hcard : Fintype.card (ProjPoint F n) = Fintype.card (ProjHyperplane F n) :=
    card_projHyperplane_eq_card_projPoint F (by omega)
  have hlam1 : 1 ≤ theta q (n - 2) :=
    Nat.succ_le_of_lt (Nat.qBinom_pos q (show 1 ≤ n - 2 + 1 by omega))
  have heq := edgeDominationNumber_eq_card_sub_maxEquinumerousIncidenceFree
    (P := ProjPoint F n) (L := ProjHyperplane F n) (k := theta q (n - 1))
    (lam := theta q (n - 2)) hcard hlam1 hk
  obtain ⟨X, Y, hXY, hXcard, -⟩ := exists_equinumerous_incidenceFree_hyperplane F hn
  have hX_le : X.card ≤ maxEquinumerousIncidenceFree (ProjPoint F n) (ProjHyperplane F n) :=
    le_maxEquinumerousIncidenceFree hXY
  have hmax_le : maxEquinumerousIncidenceFree (ProjPoint F n) (ProjHyperplane F n) ≤
      Fintype.card (ProjPoint F n) := maxEquinumerousIncidenceFree_le_card_points _ _
  have hle_nat : edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) ≤
      Fintype.card (ProjPoint F n) - X.card := by
    change (leviGraph (ProjPoint F n) (ProjHyperplane F n)).edgeDominationNumber ≤ _
    rw [heq]
    omega
  have hle_real : (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
      (Fintype.card (ProjPoint F n) : ℝ) - (X.card : ℝ) := by
    have hcast : (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
        ((Fintype.card (ProjPoint F n) - X.card : ℕ) : ℝ) := by exact_mod_cast hle_nat
    rwa [Nat.cast_sub (hX_le.trans hmax_le)] at hcast
  have hP_real : (Fintype.card (ProjPoint F n) : ℝ) = (theta q n : ℝ) := by
    exact_mod_cast card_projPoint_eq_theta F n
  linarith

/-- **Point-hyperplane edge domination bounds for `99 ≤ q`**: for every `2 ≤ n` and finite field
`F` with `99 ≤ Fintype.card F`, both asymptotic bounds hold explicitly. -/
theorem edgeDominationNumber_projHyperplane_bounds_of_card_ge (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) (hq : 99 ≤ Fintype.card F) :
    (theta (Fintype.card F) n : ℝ) -
        (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
      (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ∧
    (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
      (theta (Fintype.card F) n : ℝ) -
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have hk : 100 ≤ theta (Fintype.card F) (n - 1) := by
    rw [theta_eq_sum]
    have h01 : (Finset.range n).sum (fun i ↦ Fintype.card F ^ i) ≥
        Fintype.card F ^ 0 + Fintype.card F ^ 1 := by
      have hdisj : Disjoint ({0} : Finset ℕ) ({1} : Finset ℕ) := by decide
      have hsub : ({0} ∪ {1} : Finset ℕ) ⊆ Finset.range n := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_singleton.mp h] <;>
          exact Finset.mem_range.mpr (by omega)
      calc (Finset.range n).sum (fun i ↦ Fintype.card F ^ i)
          ≥ ({0} ∪ {1} : Finset ℕ).sum (fun i ↦ Fintype.card F ^ i) :=
            Finset.sum_le_sum_of_subset hsub
        _ = Fintype.card F ^ 0 + Fintype.card F ^ 1 := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton]
    have h100 : 100 ≤ Fintype.card F ^ 0 + Fintype.card F ^ 1 := by simp; omega
    have hle : Fintype.card F ^ 0 + Fintype.card F ^ 1 ≤
        ∑ i ∈ Finset.range (n - 1 + 1), Fintype.card F ^ i := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact h01
    exact h100.trans hle
  exact edgeDominationNumber_projHyperplane_bounds F hn hk

/-- **Point-hyperplane edge domination bounds for `7 ≤ n`**: for every finite field `F` and every
dimension `7 ≤ n`, `100 ≤ θ_{n - 1}(q)` holds automatically and both bounds hold. -/
theorem edgeDominationNumber_projHyperplane_bounds_of_dim_ge (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 7 ≤ n) :
    (theta (Fintype.card F) n : ℝ) -
        (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
      (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ∧
    (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
      (theta (Fintype.card F) n : ℝ) -
        (19 / 100 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  have hk : 100 ≤ theta (Fintype.card F) (n - 1) := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hmono : theta 2 6 ≤ theta (Fintype.card F) (n - 1) := by
      rw [theta_eq_sum, theta_eq_sum]
      calc ∑ i ∈ Finset.range 7, (2 : ℕ) ^ i
          ≤ ∑ i ∈ Finset.range 7, Fintype.card F ^ i :=
            Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hq2 i
        _ ≤ ∑ i ∈ Finset.range (n - 1 + 1), Fintype.card F ^ i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have h127 : theta 2 6 = 127 := by
      rw [theta_eq_sum]
      decide
    omega
  exact edgeDominationNumber_projHyperplane_bounds F (by omega) hk

/-- **Fixed-dimension `Θ_q` asymptotics for point-hyperplane designs**: for every `2 ≤ n`,
`γ_e(PG(n, q)) = θ_n(q) - Θ(q ^ ((n + 1) / 2))` as `q → ∞`. -/
theorem edgeDominationNumber_projHyperplane_asymptotic_field {n : ℕ} (hn : 2 ≤ n) :
    ∃ (q₀ : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (F : Type*) [Field F] [Fintype F], q₀ ≤ Fintype.card F →
        (theta (Fintype.card F) n : ℝ) - c₂ * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
          (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ∧
        (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
          (theta (Fintype.card F) n : ℝ) - c₁ * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) :=
  ⟨99, 19 / 100, 3 / 2, by norm_num, by norm_num,
    fun F _ _ hq ↦ edgeDominationNumber_projHyperplane_bounds_of_card_ge F hn hq⟩

/-- **Fixed-field `Θ_q` asymptotics for point-hyperplane designs**: for every finite field `F`,
`γ_e(PG(n, F)) = θ_n(q) - Θ(q ^ ((n + 1) / 2))` as `n → ∞`. -/
theorem edgeDominationNumber_projHyperplane_asymptotic_dim (F : Type*) [Field F] [Fintype F] :
    ∃ (n₀ : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        (theta (Fintype.card F) n : ℝ) - c₂ * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
          (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ∧
        (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
          (theta (Fintype.card F) n : ℝ) - c₁ * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) :=
  ⟨7, 19 / 100, 3 / 2, by norm_num, by norm_num,
    fun {_} hn ↦ edgeDominationNumber_projHyperplane_bounds_of_dim_ge F hn⟩

/-- **Unconditional two-sided point-hyperplane edge domination bounds**: for every `2 ≤ n`
and every finite field `F` (without any cutoff on `n` or `|F|`),
`θ_n(q) - (3 / 2) * q ^ ((n + 1) / 2) ≤ γ_e(PG(n, F)) ≤ θ_n(q) - (1 / 1000) * q ^ ((n + 1) / 2)`.
This covers both the large-degree regime (`100 ≤ θ_{n-1}(q)`) and the finitely many small
pairs `(n, q)` with `θ_{n-1}(q) < 100`. -/
theorem edgeDominationNumber_projHyperplane_bounds_all (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) :
    (theta (Fintype.card F) n : ℝ) -
        (3 / 2 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
      (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ∧
    (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
      (theta (Fintype.card F) n : ℝ) -
        (1 / 1000 : ℝ) * (Fintype.card F : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  refine ⟨edgeDominationNumber_projHyperplane_ge F hn, ?_⟩
  set q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hrpow_nn : 0 ≤ (q : ℝ) ^ (((n : ℝ) + 1) / 2) := Real.rpow_nonneg hq_pos.le _
  by_cases hk : 100 ≤ theta q (n - 1)
  · have hup := (edgeDominationNumber_projHyperplane_bounds F hn hk).2
    have hcoeff : (1 / 1000 : ℝ) * (q : ℝ) ^ (((n : ℝ) + 1) / 2) ≤
        (19 / 100 : ℝ) * (q : ℝ) ^ (((n : ℝ) + 1) / 2) := by nlinarith
    linarith
  · have hk_lt100 : theta q (n - 1) < 100 := Nat.lt_of_not_le hk
    let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
    have hbd : IsBlockDesign (ProjPoint F n) (ProjHyperplane F n)
        (theta q (n - 1)) (theta q (n - 2)) := isBlockDesign_projHyperplane F hn
    have hcard : Fintype.card (ProjPoint F n) = Fintype.card (ProjHyperplane F n) :=
      card_projHyperplane_eq_card_projPoint F (by omega)
    have hP_eq : Fintype.card (ProjPoint F n) = theta q n := card_projPoint_eq_theta F n
    have hk_add : theta q n = theta q (n - 1) + q ^ n := by
      have h := theta_eq_add_pow q (n - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hP2 : 2 ≤ Fintype.card (ProjPoint F n) := by
      have hqpow : 4 ≤ q ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
          _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
    have hlam1 : 1 ≤ theta q (n - 2) :=
      Nat.succ_le_of_lt (Nat.qBinom_pos q (show 1 ≤ n - 2 + 1 by omega))
    have hrep : replicationNumber (ProjPoint F n) (theta q (n - 1)) (theta q (n - 2)) =
        theta q (n - 1) :=
      IsBlockDesign.replicationNumber_eq_of_card_eq (L := ProjHyperplane F n)
        (by simpa only [Nat.card_eq_fintype_card] using hcard)
        (by rwa [Nat.card_eq_fintype_card]) hlam1
    have hne : edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) ≠
        Fintype.card (ProjPoint F n) := by
      intro heq
      have hle_rep := (edgeDominationNumber_eq_card_points_iff (L := ProjHyperplane F n)
        (k := theta q (n - 1)) (lam := theta q (n - 2)) hP2 hlam1).mp heq
      rw [hrep, hP_eq, hk_add] at hle_rep
      have hqpow_pos : 0 < q ^ n := pow_pos (by omega) n
      omega
    have hle_P : edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) ≤
        Fintype.card (ProjPoint F n) := edgeDominationNumber_le_card_points
    have hle_sub1 : (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
        (theta q n : ℝ) - 1 := by
      have h1 : 1 ≤ theta q n := by omega
      have hnat : edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) ≤ theta q n - 1 := by
        omega
      have hcast : (edgeDominationNumber (ProjPoint F n) (ProjHyperplane F n) : ℝ) ≤
          ((theta q n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub h1, Nat.cast_one] at hcast
      exact hcast
    have hpow_nat : q ^ (n + 1) ≤ 1000 ^ 2 := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · have htheta1 : theta q (2 - 1) = q + 1 := by
          rw [theta_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
          ring
        have hq98 : q ≤ 98 := by omega
        calc q ^ (2 + 1) = q ^ 3 := rfl
          _ ≤ 98 ^ 3 := Nat.pow_le_pow_left hq98 3
          _ ≤ 1000 ^ 2 := by decide
      · have hq_le : q ^ (n - 1) ≤ theta q (n - 1) := by
          rw [theta_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        have hq99 : q ^ (n - 1) ≤ 99 := by omega
        calc q ^ (n + 1)
            ≤ q ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (q ^ (n - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ 99 ^ 2 := Nat.pow_le_pow_left hq99 2
          _ ≤ 1000 ^ 2 := by decide
    have hpow_real : (q : ℝ) ^ (n + 1) ≤ (1000 : ℝ) ^ 2 := by exact_mod_cast hpow_nat
    have hsq : ((q : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 = (q : ℝ) ^ (n + 1) := by
      have hexp : (((n : ℝ) + 1) / 2) * (2 : ℕ) = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [← Real.rpow_natCast ((q : ℝ) ^ (((n : ℝ) + 1) / 2)) 2,
        ← Real.rpow_mul hq_pos.le, hexp, Real.rpow_natCast]
    have hrpow_le : (q : ℝ) ^ (((n : ℝ) + 1) / 2) ≤ 1000 := by
      nlinarith [sq_nonneg ((q : ℝ) ^ (((n : ℝ) + 1) / 2) - 1000)]
    linarith

end HyperplaneDominationBounds

/-! ### Exact Edge Domination of Point-`k`-Space Designs (`main.tex:753-801`) -/

section ProjectiveSubspaceDomination

private lemma replicationNumber_projSubspace (F : Type*) [Field F] [Fintype F]
    {n k : ℕ} (hk1 : 1 ≤ k) :
    replicationNumber (ProjPoint F n) (theta (Fintype.card F) k)
        (qBinom (Fintype.card F) (n - 1) (k - 1)) =
      qBinom (Fintype.card F) n k := by
  let _ : IsBlockDesign (ProjPoint F n) (ProjSubspace F n k)
      (theta (Fintype.card F) k) (qBinom (Fintype.card F) (n - 1) (k - 1)) := by
    simpa only [Nat.card_eq_fintype_card] using isBlockDesign_projSubspace F (n := n) (k := k) hk1
  have hk₂ : 2 ≤ theta (Fintype.card F) k := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [theta_eq_sum]
    have hdisj : Disjoint ({0} : Finset ℕ) ({1} : Finset ℕ) := by decide
    have hsub : ({0} ∪ {1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_singleton.mp h] <;>
        exact Finset.mem_range.mpr (by omega)
    calc 2 ≤ Fintype.card F ^ 0 + Fintype.card F ^ 1 := by simp; omega
      _ = ({0} ∪ {1} : Finset ℕ).sum (fun i ↦ Fintype.card F ^ i) := by
          rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton]
      _ ≤ ∑ i ∈ Finset.range (k + 1), Fintype.card F ^ i := Finset.sum_le_sum_of_subset hsub
  have hp₀_ne : (fun _ : Fin (n + 1) ↦ (1 : F)) ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun h0 0)
  let p₀ : ProjPoint F n :=
    Projectivization.mk F (fun _ : Fin (n + 1) ↦ (1 : F)) hp₀_ne
  have hrep := IsBlockDesign.lineCount_eq_replicationNumber
    (P := ProjPoint F n) (L := ProjSubspace F n k)
    (k := theta (Fintype.card F) k) (m := qBinom (Fintype.card F) (n - 1) (k - 1)) hk₂ p₀
  have hdim_p₀ : Module.finrank F p₀.submodule = 1 := p₀.finrank_submodule
  have hk_add : Module.finrank F p₀.submodule + k = k + 1 := by omega
  let e : {W : ProjSubspace F n k // p₀ ∈ W} ≃
      {M : Submodule F (Fin (n + 1) → F) //
        p₀.submodule ≤ M ∧ M ≤ ⊤ ∧ Module.finrank F M = Module.finrank F p₀.submodule + k} :=
    { toFun := fun W ↦ ⟨W.1.toSubspace.submodule,
        mem_projSubspace_iff_submodule_le.mp W.2, le_top, W.1.finrank_eq.trans hk_add.symm⟩
      invFun := fun M ↦ ⟨ProjSubspace.ofSubmodule M.1 (M.2.2.2.trans hk_add), by
        rw [ProjSubspace.mem_ofSubmodule_iff]
        exact M.2.1⟩
      left_inv := fun W ↦ Subtype.ext (by
        ext : 1
        exact Projectivization.Subspace.submodule.symm_apply_apply W.1.toSubspace)
      right_inv := fun M ↦
        Subtype.ext (ProjSubspace.submodule_ofSubmodule M.1 (M.2.2.2.trans hk_add)) }
  rw [← hrep, lineCount, Nat.card_congr e,
    Submodule.natCard_le_and_le_and_finrank_eq (u := p₀.submodule) (a := ⊤) le_top k,
    finrank_top, Module.finrank_fin_fun, hdim_p₀, Nat.add_sub_cancel, Nat.card_eq_fintype_card]

private lemma theta_lt_qBinom_two {q n : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) :
    theta q n < qBinom q n 2 := by
  have hstep1 : theta q n * (q - 1) = q ^ (n + 1) - 1 := theta_mul_sub_one q n
  have hstep2 : qBinom q n 2 * (q ^ 2 - 1) = qBinom q n 1 * (q ^ (n - 1) - 1) :=
    qBinom_mul_pow_sub_one q n 1
  have hstep3 : qBinom q n 1 * (q - 1) = q ^ n - 1 := qBinom_one_right_mul_sub_one q n
  have hden_pos : 0 < (q ^ 2 - 1) * (q - 1) := by
    have hq4 : 4 ≤ q ^ 2 := by nlinarith
    exact Nat.mul_pos (by omega) (by omega)
  have hlhs_eq : theta q n * ((q ^ 2 - 1) * (q - 1)) = (q ^ (n + 1) - 1) * (q ^ 2 - 1) := by
    calc theta q n * ((q ^ 2 - 1) * (q - 1))
        = (theta q n * (q - 1)) * (q ^ 2 - 1) := by ring
      _ = (q ^ (n + 1) - 1) * (q ^ 2 - 1) := by rw [hstep1]
  have hrhs_eq : qBinom q n 2 * ((q ^ 2 - 1) * (q - 1)) = (q ^ n - 1) * (q ^ (n - 1) - 1) := by
    calc qBinom q n 2 * ((q ^ 2 - 1) * (q - 1))
        = (qBinom q n 2 * (q ^ 2 - 1)) * (q - 1) := by ring
      _ = (qBinom q n 1 * (q - 1)) * (q ^ (n - 1) - 1) := by rw [hstep2]; ring
      _ = (q ^ n - 1) * (q ^ (n - 1) - 1) := by rw [hstep3]
  have hpow_ge : ∀ m : ℕ, 1 ≤ q ^ m := fun m ↦ Nat.one_le_pow m q (by omega)
  have hcmp : (q ^ (n + 1) - 1) * (q ^ 2 - 1) < (q ^ n - 1) * (q ^ (n - 1) - 1) := by
    have hn4 : n - 1 = (n - 4) + 3 := by omega
    have hq2_gt : 1 ≤ q ^ (n - 4) := hpow_ge (n - 4)
    have h1 : 1 ≤ q ^ (n + 1) := hpow_ge (n + 1)
    have h2 : 1 ≤ q ^ 2 := hpow_ge 2
    have h3 : 1 ≤ q ^ n := hpow_ge n
    have h4 : 1 ≤ q ^ (n - 1) := hpow_ge (n - 1)
    zify [h1, h2, h3, h4]
    have hpow_n : (q : ℤ) ^ n = (q : ℤ) ^ (n - 1) * (q : ℤ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    have hpow_n1 : (q : ℤ) ^ (n + 1) = (q : ℤ) ^ (n - 1) * (q : ℤ) ^ 2 := by
      conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
    have hpow_2n1 : (q : ℤ) ^ n * (q : ℤ) ^ (n - 1) =
        (q : ℤ) ^ (n - 1) * (q : ℤ) ^ 4 * (q : ℤ) ^ (n - 4) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have hpow_n3 : (q : ℤ) ^ (n + 1) * (q : ℤ) ^ 2 = (q : ℤ) ^ (n - 1) * (q : ℤ) ^ 4 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hq_z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hqn4_z : (1 : ℤ) ≤ (q : ℤ) ^ (n - 4) := by exact_mod_cast hq2_gt
    have hqn1_z : (1 : ℤ) ≤ (q : ℤ) ^ (n - 1) := by exact_mod_cast h4
    have hprod_ge : (q : ℤ) ^ (n - 1) * (q : ℤ) ^ 4 ≤
        (q : ℤ) ^ (n - 1) * (q : ℤ) ^ 4 * (q : ℤ) ^ (n - 4) :=
      le_mul_of_one_le_right (by positivity) hqn4_z
    have hquad_pos : (0 : ℤ) < (q : ℤ) ^ (n - 1) * ((q : ℤ) ^ 2 - (q : ℤ) - 1) :=
      mul_pos (by linarith) (by nlinarith)
    have hdiff : ((q : ℤ) ^ n - 1) * ((q : ℤ) ^ (n - 1) - 1) -
        ((q : ℤ) ^ (n + 1) - 1) * ((q : ℤ) ^ 2 - 1) =
        ((q : ℤ) ^ (n - 1) * (q : ℤ) ^ 4 * (q : ℤ) ^ (n - 4) -
          (q : ℤ) ^ (n - 1) * (q : ℤ) ^ 4) +
          (q : ℤ) ^ (n - 1) * ((q : ℤ) ^ 2 - (q : ℤ) - 1) + (q : ℤ) ^ 2 := by
      rw [← hpow_2n1, ← hpow_n3, hpow_n, hpow_n1]
      ring
    nlinarith [sq_pos_of_pos (by linarith : (0 : ℤ) < (q : ℤ))]
  rw [← hlhs_eq, ← hrhs_eq] at hcmp
  exact Nat.lt_of_mul_lt_mul_right hcmp

private lemma qBinom_le_succ_of_two_mul_lt {q n j : ℕ} (hq : 2 ≤ q) (hj : 2 * j + 1 ≤ n) :
    qBinom q n j ≤ qBinom q n (j + 1) := by
  have hstep := qBinom_mul_pow_sub_one q n j
  have hpow_le : q ^ (j + 1) ≤ q ^ (n - j) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < q ^ (j + 1) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by omega) (by omega))
  have hmul : qBinom q n j * (q ^ (j + 1) - 1) ≤ qBinom q n (j + 1) * (q ^ (j + 1) - 1) := by
    rw [hstep]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hpow_le 1)
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma qBinom_two_le_of_le_sub_two {q n k : ℕ} (hq : 2 ≤ q) (hk2 : 2 ≤ k)
    (hkn : k ≤ n - 2) :
    qBinom q n 2 ≤ qBinom q n k := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → b ≤ (n + 1) / 2 → qBinom q n a ≤ qBinom q n b := by
    intro a b hab hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans
          (qBinom_le_succ_of_two_mul_lt hq (by omega))
  by_cases hmid : k ≤ (n + 1) / 2
  · exact hmono hk2 hmid
  · rw [← qBinom_symm q (show k ≤ n by omega)]
    exact hmono (by omega) (by omega)

private lemma edgeDominationNumber_projSubspace_eq_theta (F : Type*) [Field F] [Fintype F]
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n - 1) :
    edgeDominationNumber (ProjPoint F n) (ProjSubspace F n k) = theta (Fintype.card F) n := by
  let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hn4 : 4 ≤ n := by omega
  let _ : IsBlockDesign (ProjPoint F n) (ProjSubspace F n k)
      (theta q k) (qBinom q (n - 1) (k - 1)) := by
    simpa only [Nat.card_eq_fintype_card] using
      isBlockDesign_projSubspace F (n := n) (k := k) (by omega)
  have hP_eq : Fintype.card (ProjPoint F n) = theta q n := card_projPoint_eq_theta F n
  have hP2 : 2 ≤ Fintype.card (ProjPoint F n) := by
    rw [hP_eq, theta_eq_sum]
    have h01 : q ^ 0 + q ^ 1 ≤ ∑ i ∈ Finset.range (n + 1), q ^ i := by
      have hdisj : Disjoint ({0} : Finset ℕ) ({1} : Finset ℕ) := by decide
      have hsub : ({0} ∪ {1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h <;> rw [Finset.mem_singleton.mp h] <;>
          exact Finset.mem_range.mpr (by omega)
      calc q ^ 0 + q ^ 1
          = ({0} ∪ {1} : Finset ℕ).sum (fun i ↦ q ^ i) := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_singleton]
        _ ≤ ∑ i ∈ Finset.range (n + 1), q ^ i := Finset.sum_le_sum_of_subset hsub
    have h2 : 2 ≤ q ^ 0 + q ^ 1 := by simp; omega
    exact h2.trans h01
  have hlam : 1 ≤ qBinom q (n - 1) (k - 1) :=
    Nat.succ_le_of_lt (Nat.qBinom_pos q (by omega))
  have hrep : replicationNumber (ProjPoint F n) (theta q k) (qBinom q (n - 1) (k - 1)) =
      qBinom q n k :=
    replicationNumber_projSubspace F (by omega)
  have hlt : Fintype.card (ProjPoint F n) ≤
      replicationNumber (ProjPoint F n) (theta q k) (qBinom q (n - 1) (k - 1)) := by
    rw [hP_eq, hrep]
    exact (theta_lt_qBinom_two hq2 hn4).le.trans (qBinom_two_le_of_le_sub_two hq2 hk2 (by omega))
  rw [← hP_eq]
  exact (edgeDominationNumber_eq_card_points_iff hP2 hlam).mpr hlt

private lemma edgeDominationNumber_projSubspace_one_ge (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 3 ≤ n) :
    theta (Fintype.card F) n - Fintype.card F ≤
      edgeDominationNumber (ProjPoint F n) (ProjSubspace F n 1) := by
  let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let _ : IsBlockDesign (ProjPoint F n) (ProjSubspace F n 1) (q + 1) 1 := by
    have h := isBlockDesign_projSubspace F (n := n) (k := 1) le_rfl
    simpa only [Nat.card_eq_fintype_card, theta_one, Nat.sub_self, qBinom_zero_right] using h
  have hP_eq : Fintype.card (ProjPoint F n) = theta q n := card_projPoint_eq_theta F n
  have hL_eq : Fintype.card (ProjSubspace F n 1) = qBinom q (n + 1) 2 :=
    fintypeCard_projSubspace F n 1
  have hr_eq : theta q n = q * theta q (n - 1) + 1 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, theta_eq_mul_add_one]
  have hP_ge : q + 1 ≤ theta q n := by
    have hr1 : 1 ≤ theta q (n - 1) :=
      Nat.succ_le_of_lt (Nat.qBinom_pos q (by omega : 1 ≤ n - 1 + 1))
    nlinarith
  have hP2 : 2 ≤ Fintype.card (ProjPoint F n) := by omega
  let _ : IsIncidenceType (ProjPoint F n) (ProjSubspace F n 1) (theta q n) (qBinom q (n + 1) 2)
      (q + 1) (replicationNumber (ProjPoint F n) (q + 1) 1) 1 := by
    have hi := IsBlockDesign.isIncidenceType
      (P := ProjPoint F n) (L := ProjSubspace F n 1) (k := q + 1) (lam := 1) hP2 le_rfl
    rwa [hP_eq, hL_eq] at hi
  have hrep : replicationNumber (ProjPoint F n) (q + 1) 1 = theta q (n - 1) := by
    rw [replicationNumber_eq_fintypeCard, hP_eq, hr_eq]
    simp only [Nat.add_sub_cancel, mul_one]
    exact Nat.mul_div_cancel_left (theta q (n - 1)) (Nat.lt_of_lt_of_le Nat.zero_lt_two hq2)
  by_contra hlt
  push Not at hlt
  have hle_sub : edgeDominationNumber (ProjPoint F n) (ProjSubspace F n 1) ≤
      theta q n - (q + 1) := by omega
  obtain ⟨X, Y, hXY, hXadd, hYadd⟩ := exists_isIncidenceFree_add_of_edgeDominationNumber
    (P := ProjPoint F n) (L := ProjSubspace F n 1)
  have hX_ge : q + 1 ≤ X.card := by omega
  obtain ⟨S, hSX, hScard⟩ := Finset.exists_subset_card_eq hX_ge
  have hSY : IsIncidenceFree (ProjPoint F n) (ProjSubspace F n 1)
      (S : Set (ProjPoint F n)) (Y : Set (ProjSubspace F n 1)) :=
    hXY.mono (Finset.coe_subset.mpr hSX) Set.Subset.rfl
  have hbi_add := card_blocksIntersecting_add_le_of_isIncidenceFree hSY
  have hbi_le : (blocksIntersecting (ProjSubspace F n 1) S).card ≤ theta q n - (q + 1) := by
    omega
  have hlin := card_blocksIntersecting_ge_linear_of_isIncidenceType
    (P := ProjPoint F n) (L := ProjSubspace F n 1) (v := theta q n) (b := qBinom q (n + 1) 2)
    (k := q + 1) (r := replicationNumber (ProjPoint F n) (q + 1) 1) (lam := 1) S
  rw [hrep, hScard] at hlin
  push_cast at hlin
  have hr_ge : q ^ 2 + q + 1 ≤ theta q (n - 1) := by
    rw [← theta_two, theta_eq_sum, theta_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : 3 ≤ n - 1 + 1))
  have hchoose : 2 * (q + 1).choose 2 = (q + 1) * q := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hdvd : 2 ∣ (q + 1) * q := by
      rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(t + t + 1) * t, by rw [ht]; ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by rw [ht]; ring⟩
    exact Nat.mul_div_cancel' hdvd
  have hbi_int : ((blocksIntersecting (ProjSubspace F n 1) S).card : ℤ) ≤
      (theta q n : ℤ) - ((q : ℤ) + 1) := by
    have hcast : ((blocksIntersecting (ProjSubspace F n 1) S).card : ℤ) ≤
        ((theta q n - (q + 1) : ℕ) : ℤ) := by exact_mod_cast hbi_le
    rwa [Nat.cast_sub hP_ge, Nat.cast_add, Nat.cast_one] at hcast
  have hchoose_z : 2 * ((q + 1).choose 2 : ℤ) = ((q : ℤ) + 1) * (q : ℤ) := by
    exact_mod_cast hchoose
  have hrz : (q : ℤ) ^ 2 + (q : ℤ) + 1 ≤ (theta q (n - 1) : ℤ) := by exact_mod_cast hr_ge
  have hqz : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
  have htheta_z : (theta q n : ℤ) = (q : ℤ) * (theta q (n - 1) : ℤ) + 1 := by
    exact_mod_cast hr_eq
  have hdiff : (0 : ℤ) < 2 * (((theta q (n - 1) : ℤ) * ((q : ℤ) + 1) -
      (1 : ℤ) * ((q + 1).choose 2 : ℤ)) - ((theta q n : ℤ) - ((q : ℤ) + 1))) := by
    have hexp : 2 * (((theta q (n - 1) : ℤ) * ((q : ℤ) + 1) -
        (1 : ℤ) * ((q + 1).choose 2 : ℤ)) - ((theta q n : ℤ) - ((q : ℤ) + 1))) =
        2 * (theta q (n - 1) : ℤ) - (q : ℤ) ^ 2 + (q : ℤ) := by
      rw [htheta_z]
      linarith [hchoose_z]
    rw [hexp]
    nlinarith
  linarith only [hlin, hbi_int, hdiff]

private lemma edgeDominationNumber_projSubspace_one_le (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 3 ≤ n) :
    edgeDominationNumber (ProjPoint F n) (ProjSubspace F n 1) ≤
      theta (Fintype.card F) n - Fintype.card F := by
  classical
  let _ : Fintype (ProjPoint F n) := Fintype.ofFinite _
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let _ : IsBlockDesign (ProjPoint F n) (ProjSubspace F n 1) (q + 1) 1 := by
    have h := isBlockDesign_projSubspace F (n := n) (k := 1) le_rfl
    simpa only [Nat.card_eq_fintype_card, theta_one, Nat.sub_self, qBinom_zero_right] using h
  have hP_eq : Fintype.card (ProjPoint F n) = theta q n := card_projPoint_eq_theta F n
  have hr_eq : theta q n = q * theta q (n - 1) + 1 := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, theta_eq_mul_add_one]
  have hP_ge : q + 1 ≤ theta q n := by
    have hr1 : 1 ≤ theta q (n - 1) :=
      Nat.succ_le_of_lt (Nat.qBinom_pos q (by omega : 1 ≤ n - 1 + 1))
    nlinarith
  have hNontriv : Nontrivial (ProjPoint F n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, x', hxx'⟩ := exists_pair_ne (ProjPoint F n)
  obtain ⟨ℓ, ⟨hxℓ, _⟩, -⟩ :=
    IsPairwiseBalanced.existsUnique_line (P := ProjPoint F n) (L := ProjSubspace F n 1) hxx'
  let S : Finset (ProjPoint F n) := Finset.univ.filter fun p ↦ p ∉ ℓ
  let T : Finset (ProjSubspace F n 1) :=
    Finset.univ.filter fun m ↦ m ≠ ℓ ∧ ∃ y ∈ ℓ, y ≠ x ∧ y ∈ m
  have hcard_line : ∀ m : ProjSubspace F n 1,
      (Finset.univ.filter fun p : ProjPoint F n ↦ p ∈ m).card = q + 1 := fun m ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
    exact IsLineRegular.pointCount_eq (P := ProjPoint F n) (k := q + 1) m
  have hS_card : S.card = theta q n - (q + 1) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ProjPoint F n))) (p := fun p ↦ p ∈ ℓ)
    rw [Finset.card_univ, hP_eq, hcard_line ℓ] at hsum
    change (q + 1) + S.card = theta q n at hsum
    omega
  have hxS : x ∉ S := fun hx ↦ (Finset.mem_filter.mp hx).2 hxℓ
  let S' : Finset (ProjPoint F n) := insert x S
  let T' : Finset (ProjSubspace F n 1) := insert ℓ T
  have hdegS : ∀ p : S, (Finset.univ.filter fun m : T ↦ p.1 ∈ m.1).card = q := by
    intro p
    have hpℓ : p.1 ∉ ℓ := (Finset.mem_filter.mp p.2).2
    let Yℓ : Finset (ProjPoint F n) := (Finset.univ.filter fun y : ProjPoint F n ↦ y ∈ ℓ).erase x
    have hYℓ_card : Yℓ.card = q := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxℓ⟩),
        hcard_line ℓ, Nat.add_sub_cancel]
    have hbij : {m : T // p.1 ∈ m.1} ≃ {y : ProjPoint F n // y ∈ Yℓ} :=
      { toFun := fun m ↦
          let hy := (Finset.mem_filter.mp m.1.2).2.2
          ⟨Classical.choose hy, Finset.mem_erase.mpr
            ⟨(Classical.choose_spec hy).2.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hy).1⟩⟩⟩
        invFun := fun y ↦
          have hy_mem : y.1 ∈ ℓ := (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2
          have hy_ne_x : y.1 ≠ x := (Finset.mem_erase.mp y.2).1
          have hpy : p.1 ≠ y.1 := fun h ↦ hpℓ (h ▸ hy_mem)
          let hex := (IsPairwiseBalanced.existsUnique_line
            (P := ProjPoint F n) (L := ProjSubspace F n 1) hpy).exists
          let m := Classical.choose hex
          have hm : p.1 ∈ m ∧ y.1 ∈ m := Classical.choose_spec hex
          have hmℓ : m ≠ ℓ := fun h ↦ hpℓ (h ▸ hm.1)
          ⟨⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmℓ, y.1, hy_mem, hy_ne_x, hm.2⟩⟩, hm.1⟩
        left_inv := fun m ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hmT := (Finset.mem_filter.mp m.1.2).2
          set y := Classical.choose hmT.2
          have hy : y ∈ ℓ ∧ y ≠ x ∧ y ∈ m.1.1 := Classical.choose_spec hmT.2
          have hpy : p.1 ≠ y := fun h ↦ hpℓ (h ▸ hy.1)
          let hex := (IsPairwiseBalanced.existsUnique_line
            (P := ProjPoint F n) (L := ProjSubspace F n 1) hpy).exists
          have hspec := Classical.choose_spec hex
          exact PartialLinear.eq_of_ne_point hpy hspec.1 hspec.2 m.2 hy.2.2
        right_inv := fun y ↦ by
          apply Subtype.ext
          have hy_mem : y.1 ∈ ℓ := (Finset.mem_filter.mp (Finset.mem_erase.mp y.2).2).2
          have hpy : p.1 ≠ y.1 := fun h ↦ hpℓ (h ▸ hy_mem)
          let hex := (IsPairwiseBalanced.existsUnique_line
            (P := ProjPoint F n) (L := ProjSubspace F n 1) hpy).exists
          let m := Classical.choose hex
          have hm : p.1 ∈ m ∧ y.1 ∈ m := Classical.choose_spec hex
          have hmℓ : m ≠ ℓ := fun h ↦ hpℓ (h ▸ hm.1)
          have hy' : ∃ y' ∈ ℓ, y' ≠ x ∧ y' ∈ m :=
            ⟨y.1, hy_mem, (Finset.mem_erase.mp y.2).1, hm.2⟩
          have hspec := Classical.choose_spec hy'
          exact PartialLinear.eq_of_ne_line hmℓ hspec.2.2 hm.2 hspec.1 hy_mem }
    rw [← Fintype.card_subtype, Fintype.card_congr hbij, Fintype.card_coe, hYℓ_card]
  have hdegT : ∀ m : T, (Finset.univ.filter fun p : S ↦ p.1 ∈ m.1).card = q := by
    intro m
    have hmℓ : m.1 ≠ ℓ := (Finset.mem_filter.mp m.2).2.1
    obtain ⟨y, hyℓ, -, hym⟩ := (Finset.mem_filter.mp m.2).2.2
    have huniq_inter : ∀ p : ProjPoint F n, p ∈ m.1 → p ∈ ℓ → p = y := fun p hpm hpℓ ↦
      PartialLinear.eq_of_ne_line hmℓ hpm hym hpℓ hyℓ
    let Pm : Finset (ProjPoint F n) := Finset.univ.filter fun p ↦ p ∈ m.1
    have he : {p : S // p.1 ∈ m.1} ≃ {p : ProjPoint F n // p ∈ Pm.erase y} :=
      { toFun := fun p ↦ ⟨p.1.1, Finset.mem_erase.mpr
          ⟨fun hpy ↦ (Finset.mem_filter.mp p.1.2).2 (hpy ▸ hyℓ),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩⟩
        invFun := fun p ↦
          have hpm : p.1 ∈ m.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp p.2).2).2
          have hpℓ : p.1 ∉ ℓ := fun h ↦ (Finset.mem_erase.mp p.2).1 (huniq_inter p.1 hpm h)
          ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpℓ⟩⟩, hpm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr he, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hym⟩),
      hcard_line m.1, Nat.add_sub_cancel]
  obtain ⟨e, he⟩ := SimpleGraph.exists_equiv_of_regular_bipartite
    (adj := fun (p : S) (m : T) ↦ p.1 ∈ m.1) (d := q) (by omega) hdegS hdegT
  let e' : S' ≃ T' :=
    { toFun := fun u ↦
        if hu : u.1 = x then ⟨ℓ, Finset.mem_insert_self ℓ T⟩
        else ⟨(e ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩).1,
          Finset.mem_insert_of_mem (e ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩).2⟩
      invFun := fun w ↦
        if hw : w.1 = ℓ then ⟨x, Finset.mem_insert_self x S⟩
        else ⟨(e.symm ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩).1,
          Finset.mem_insert_of_mem (e.symm ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩).2⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        by_cases hu : u.1 = x
        · simp only [hu, ↓reduceDIte]
        · have heℓ : (e ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩).1 ≠ ℓ :=
            (Finset.mem_filter.mp (e ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩).2).2.1
          simp only [hu, ↓reduceDIte, heℓ, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun w ↦ by
        apply Subtype.ext
        by_cases hw : w.1 = ℓ
        · simp only [hw, ↓reduceDIte]
        · have hex : (e.symm ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩).1 ≠ x := by
            intro h
            exact hxS (h ▸ (e.symm ⟨w.1, (Finset.mem_insert.mp w.2).resolve_left hw⟩).2)
          simp only [hw, ↓reduceDIte, hex, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have hno : ∀ (p : ProjPoint F n) (m : ProjSubspace F n 1),
      (leviGraph (ProjPoint F n) (ProjSubspace F n 1)).Adj (Sum.inl p) (Sum.inr m) →
        p ∈ S' ∨ m ∈ T' := by
    intro p m hpm
    by_cases hpℓ : p ∈ ℓ
    · by_cases hpx : p = x
      · exact Or.inl (hpx ▸ Finset.mem_insert_self x S)
      · by_cases hmℓ : m = ℓ
        · exact Or.inr (hmℓ ▸ Finset.mem_insert_self ℓ T)
        · exact Or.inr (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmℓ, p, hpℓ, hpx, hpm⟩))
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpℓ⟩))
  have hadj : ∀ u : S',
      (leviGraph (ProjPoint F n) (ProjSubspace F n 1)).Adj (Sum.inl u.1) (Sum.inr (e' u).1) := by
    intro u
    rw [leviGraph_adj_inl_inr]
    simp only [e', Equiv.coe_fn_mk]
    split_ifs with hu
    · exact hu ▸ hxℓ
    · exact he ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hu⟩
  have hle := SimpleGraph.edgeDominationNumber_le_of_bipartite_bijection
    (G := leviGraph (ProjPoint F n) (ProjSubspace F n 1))
    (fun _ _ ↦ not_leviGraph_adj_inl_inl) (fun _ _ ↦ not_leviGraph_adj_inr_inr)
    S' T' hno e' hadj
  have hS'_card : S'.card = theta q n - q := by
    rw [show S' = insert x S from rfl, Finset.card_insert_of_notMem hxS, hS_card]
    omega
  exact hle.trans_eq hS'_card

/-- **Exact edge domination number of point-`k`-space designs**:
for `3 ≤ n` and `1 ≤ k < n - 1`, `γ_e(PG(n, F)) = θ_n(q) - q` when `k = 1` (points and lines),
and `γ_e(PG(n, F)) = θ_n(q)` when `1 < k < n - 1`. -/
theorem edgeDominationNumber_projSubspace_eq (F : Type*) [Field F] [Fintype F]
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n - 1) :
    edgeDominationNumber (ProjPoint F n) (ProjSubspace F n k) =
      if k = 1 then theta (Fintype.card F) n - Fintype.card F
      else theta (Fintype.card F) n := by
  by_cases hk : k = 1
  · subst hk
    simp only [↓reduceIte]
    exact le_antisymm (edgeDominationNumber_projSubspace_one_le F hn)
      (edgeDominationNumber_projSubspace_one_ge F hn)
  · simp only [hk, ↓reduceIte]
    exact edgeDominationNumber_projSubspace_eq_theta F (by omega) hkn

end ProjectiveSubspaceDomination

end Papers.arxiv_2211_14339

end
