module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Lund, Thang Pham, Vu Thu, "Radial
   projection theorems in finite spaces", arXiv:2205.07431, https://arxiv.org/abs/2205.07431,
   DOI: https://doi.org/10.1090/proc/17195. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.PointLine.SzemerediTrotter
public import Papers.arxiv_2205_07431.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Real Radial Projection Bounds via Szemerédi–Trotter

Formalizes the real-plane radial projection theorems, the planar linear-visibility corollary,
square-grid instantiations, and the small-threshold star-of-rays counterexample under standard
Lean axioms for Ben Lund, Thang Pham, and Vu Thi Huong Thu, *Radial projection theorems in finite
spaces* (`arXiv:2205.07431v2`).

## Main declarations

- `szemerediTrotter_incidences_le`, `szemerediTrotter_richLines_le`,
  `exists_consts_sum_sq_exactRichLines_lt_tenth`.
- `card_subset_radialExceptionalLtSet_real_le`, `finite_radialExceptionalLtSet_real`,
  `exists_const_radialExceptionalLtSet_real_of_sq_bound`,
  `ncard_radialExceptionalLtSet_real_le`, `ncard_radialExceptionalLtSet_real_lt_of_card_le_sq`,
  `exists_mem_card_radialProj_ge_linear`.
- `counterexample_radial_real_without_additive_one`,
  `not_exists_consts_ncard_radialExceptionalLtSet_le_pure`,
  `pointCount_gridPoints_le`, `ncard_radialExceptionalLtSet_gridPoints_lt`.

## Source correspondence

- `main.tex` (`arXiv:2205.07431v2`):
  - Theorem 1.9 (`\label{radial-real-intro}`, lines 228–232) and line 234:
    `ncard_radialExceptionalLtSet_real_le`, `ncard_radialExceptionalLtSet_real_lt_of_card_le_sq`,
    `exists_mem_card_radialProj_ge_linear`
  - Theorem 5.1 (`\label{th:SzTr}`, lines 562–572):
    `szemerediTrotter_incidences_le`, `szemerediTrotter_richLines_le`
  - Lemma 5.2 (`\label{th:SzTrSquareBound}`, lines 577–593):
    `exists_consts_sum_sq_exactRichLines_lt_tenth`
  - Theorem 5.3 (`\label{radial-real}`, lines 594–644):
    `exists_const_radialExceptionalLtSet_real_of_sq_bound`

## Formalization Notes

In Section 5.1 (lines 637–643), the proof of Theorem 5.3 (`\label{radial-real}`, restated as
Theorem 1.9 `\label{radial-real-intro}`) drops the additive $+ O(|E|)$ term from
Szemerédi–Trotter when passing from
$|E|\,|T| \le (c_1 c_3 + 5^{-1/2})|E|\,|T| + O((M|E|\,|T|)^{2/3} + c_3|E|\,|T| + |E|)$ to
$|E|\,|T| = O((M|E|\,|T|)^{2/3})$. Retaining $+ O(|E|)$ yields $|T| \le C(M^2 |E|^{-1} + 1)$ for
all $M \le c_2 |E|$ and $|T| < C' M^2 |E|^{-1}$ whenever $|E| \le M^2$, whereas without $+ 1$ or
$|E| \le M^2$ the pure bound fails for all $0 < c_1, c_2 < 1$ and $C > 0$
(`counterexample_radial_real_without_additive_one`). See `README.md#formalization-notes`.
-/

public section

open scoped Affine

namespace Papers.arxiv_2205_07431

/-! ### 1. Szemerédi–Trotter Incidence and Truncated $L^2$ Moment Bounds -/

/-- Planar Szemerédi–Trotter point–line incidence bound in `EuclideanSpace ℝ (Fin 2)`. -/
theorem szemerediTrotter_incidences_le (E : Finset (EuclideanSpace ℝ (Fin 2)))
    {L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))} (hL : ∀ ℓ ∈ L, ℓ.IsLine) :
    (AffineSubspace.incidences E L : ℝ) ≤
      4 * ((E.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
        (E.card : ℝ) + (L.card : ℝ)) :=
  AffineSubspace.incidences_le_four_mul_szemerediTrotter (by simp) E hL

/-- Planar Szemerédi–Trotter `k`-rich line bound in `EuclideanSpace ℝ (Fin 2)` for `k ≥ 2`. -/
theorem szemerediTrotter_richLines_le (E : Finset (EuclideanSpace ℝ (Fin 2))) {k : ℕ} (hk : 2 ≤ k) :
    ((AffineSubspace.richLines ℝ E k).ncard : ℝ) ≤
      4096 * ((E.card : ℝ) ^ 2 * (k : ℝ) ^ (-3 : ℝ) + (E.card : ℝ) * (k : ℝ)⁻¹) :=
  AffineSubspace.ncard_richLines_le_szemerediTrotter (by simp) E hk

/-- Truncated $L^2$ rich-line moment bound in `EuclideanSpace ℝ (Fin 2)`: there exist `c₁ ≥ 2` and
`0 < c₂ < 1` such that every nonempty finite point set `E` satisfies
`∑ k ∈ Icc c₁ ⌊c₂ * |E|⌋₊, k ^ 2 * |exactRichLinesFinset ℝ E k| < 10⁻¹ * |E| ^ 2`. -/
theorem exists_consts_sum_sq_exactRichLines_lt_tenth :
    ∃ (c₁ : ℕ) (c₂ : ℝ), 2 ≤ c₁ ∧ 0 < c₂ ∧ c₂ < 1 ∧
      ∀ E : Finset (EuclideanSpace ℝ (Fin 2)), E.Nonempty →
        ∑ k ∈ Finset.Icc c₁ ⌊c₂ * (E.card : ℝ)⌋₊,
            (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) <
          (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2 :=
  AffineSubspace.sum_sq_card_exactRichLinesFinset_lt_szemerediTrotter
    (V := EuclideanSpace ℝ (Fin 2)) (by simp) (by positivity)

/-! ### 2. Three-Part Radial-Incidence Partition and Exceptional-Set Bounds in $\mathbb{R}^2$ -/

private lemma two_le_card_of_forall_isLine_pointCount_lt {c : ℝ} (hc : c < 1)
    {E : Finset (EuclideanSpace ℝ (Fin 2))}
    (hLineCap : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c * (E.card : ℝ)) : 2 ≤ E.card := by
  by_contra hlt
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · have hne : AffineSubspace.gridPt 0 0 ≠ AffineSubspace.gridPt 1 0 := fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    have hcap := hLineCap line[ℝ, AffineSubspace.gridPt 0 0, AffineSubspace.gridPt 1 0]
      (AffineSubspace.isLine_affineSpan_pair hne)
    rw [h0, Nat.cast_zero, mul_zero] at hcap; exact not_lt_of_ge (Nat.cast_nonneg _) hcap
  · have hcard1 : E.card = 1 := by omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcard1
    have hne : x₀ ≠ x₀ + AffineSubspace.gridPt 1 0 := fun h ↦ by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    let ℓ := line[ℝ, x₀, x₀ + AffineSubspace.gridPt 1 0]
    have hcap := hLineCap ℓ (AffineSubspace.isLine_affineSpan_pair hne)
    have hge1 : 1 ≤ ℓ.pointCount E := by
      classical
      rw [AffineSubspace.pointCount_def, Finset.one_le_card]
      exact ⟨x₀, Finset.mem_filter.mpr
        ⟨hx₀ ▸ Finset.mem_singleton_self x₀, left_mem_affineSpan_pair ℝ x₀ _⟩⟩
    rw [hcard1, Nat.cast_one, mul_one] at hcap
    linarith [show (1 : ℝ) ≤ (ℓ.pointCount E : ℝ) by exact_mod_cast hge1]

/-- Core 3-part partition estimate on `radialLineSet ℝ E T₀`: every finite subset `T₀` of
`radialExceptionalLtSet ℝ E M` has cardinality at most `32768 * (M ^ 2 * |E|⁻¹ + 1)`. -/
theorem card_subset_radialExceptionalLtSet_real_le
    {c₁ : ℕ} {c₂ : ℝ} (hc₁ : 2 ≤ c₁) (hc₂_lt : c₂ < 1)
    (hSq : ∀ E : Finset (EuclideanSpace ℝ (Fin 2)), E.Nonempty →
      ∑ k ∈ Finset.Icc c₁ ⌊c₂ * (E.card : ℝ)⌋₊,
          (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) <
        (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2)
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {M : ℝ}
    (hLineCap : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₂ * (E.card : ℝ))
    (hM : M ≤ min (1 / 2 : ℝ) (1 / (4 * ((c₁ : ℝ) + 4))) * (E.card : ℝ))
    {T₀ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hT₀ : (T₀ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ radialExceptionalLtSet ℝ E M) :
    (T₀.card : ℝ) ≤ 32768 * (M ^ 2 * (E.card : ℝ)⁻¹ + 1) := by
  classical
  let c₃ : ℝ := min (1 / 2 : ℝ) (1 / (4 * ((c₁ : ℝ) + 4)))
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) + 4 := by positivity
  have hc₃_pos : 0 < c₃ := lt_min (by norm_num) (by positivity)
  have hc₃_mul : ((c₁ : ℝ) + 4) * c₃ ≤ 1 / 4 := by
    calc ((c₁ : ℝ) + 4) * c₃ ≤ ((c₁ : ℝ) + 4) * (1 / (4 * ((c₁ : ℝ) + 4))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁_pos.le
      _ = 1 / 4 := by field_simp [hc₁_pos.ne']
  have hE2 : 2 ≤ E.card := two_le_card_of_forall_isLine_pointCount_lt hc₂_lt hLineCap
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
  let N : ℝ := (E.card : ℝ)
  let t : ℝ := (T₀.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have ht_nonneg : 0 ≤ t := Nat.cast_nonneg _
  by_cases hM_pos : M ≤ 0
  · have hT₀_empty : T₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      have hyM := (mem_radialExceptionalLtSet_iff ℝ E M y).mp (hT₀ hy)
      have hnn : (0 : ℝ) ≤ ((AffineSubspace.radialProjFinset ℝ y E).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    simpa [t, hT₀_empty] using (show (0 : ℝ) ≤ 32768 * (M ^ 2 * N⁻¹ + 1) by positivity)
  · push Not at hM_pos
    have hT₀_le : ∀ y ∈ T₀, ((AffineSubspace.radialProjFinset ℝ y E).card : ℝ) ≤ M :=
      fun y hy ↦ ((mem_radialExceptionalLtSet_iff ℝ E M y).mp (hT₀ hy)).le
    let L := radialLineSet ℝ E T₀
    let L₁ := L.filter fun ℓ ↦ ℓ.pointCount E < c₁
    let L₂ := L.filter fun ℓ ↦ c₁ ≤ ℓ.pointCount E ∧ 2 ≤ radialMult ℝ E T₀ ℓ
    let L₃ := L.filter fun ℓ ↦ c₁ ≤ ℓ.pointCount E ∧ radialMult ℝ E T₀ ℓ = 1
    let w : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun ℓ ↦ (ℓ.pointCount E : ℝ) * (radialMult ℝ E T₀ ℓ : ℝ)
    have hLower : N * t ≤ ∑ ℓ ∈ L, w ℓ := by
      dsimp only [N, t, L, w]
      exact_mod_cast card_mul_le_sum_pointCount_mul_radialMult ℝ hE2 T₀
    have hPart : ∑ ℓ ∈ L, w ℓ = (∑ ℓ ∈ L₁, w ℓ) + (∑ ℓ ∈ L₂, w ℓ) + ∑ ℓ ∈ L₃, w ℓ := by
      have hd1 : Disjoint L₁ (L₂ ∪ L₃) := Finset.disjoint_left.mpr fun ℓ h₁ h₂₃ ↦ by
        have hlt := (Finset.mem_filter.mp h₁).2
        rcases Finset.mem_union.mp h₂₃ with h₂ | h₃
        · exact absurd (Finset.mem_filter.mp h₂).2.1 (by omega)
        · exact absurd (Finset.mem_filter.mp h₃).2.1 (by omega)
      have hd2 : Disjoint L₂ L₃ := Finset.disjoint_left.mpr fun ℓ h₂ h₃ ↦ by
        have hm2 := (Finset.mem_filter.mp h₂).2.2
        have hm1 := (Finset.mem_filter.mp h₃).2.2; omega
      have hEq : L = L₁ ∪ (L₂ ∪ L₃) := by
        ext ℓ; simp only [L₁, L₂, L₃, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hℓ ↦ ?_, fun h ↦ by rcases h with ⟨hℓ, _⟩ | ⟨hℓ, _⟩ | ⟨hℓ, _⟩ <;> exact hℓ⟩
        have hm := (one_le_radialMult_iff ℝ E T₀ ℓ).mpr hℓ
        by_cases hlt : ℓ.pointCount E < c₁
        · exact Or.inl ⟨hℓ, hlt⟩
        · by_cases h2 : 2 ≤ radialMult ℝ E T₀ ℓ
          · exact Or.inr (Or.inl ⟨hℓ, by omega, h2⟩)
          · exact Or.inr (Or.inr ⟨hℓ, by omega, by omega⟩)
      rw [hEq, Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    have hBound1 : ∑ ℓ ∈ L₁, w ℓ ≤ (c₁ : ℝ) * c₃ * N * t := by
      have hpt : ∀ ℓ ∈ L₁, w ℓ ≤ (c₁ : ℝ) * (radialMult ℝ E T₀ ℓ : ℝ) := fun ℓ hℓ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hℓ).2.le)
          (Nat.cast_nonneg _)
      have hsubL₁ : ∑ ℓ ∈ L₁, (radialMult ℝ E T₀ ℓ : ℝ) ≤ M * t :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.cast_nonneg _).trans (sum_radialMult_le_mul ℝ E T₀ hT₀_le)
      calc ∑ ℓ ∈ L₁, w ℓ ≤ ∑ ℓ ∈ L₁, (c₁ : ℝ) * (radialMult ℝ E T₀ ℓ : ℝ) := Finset.sum_le_sum hpt
        _ = (c₁ : ℝ) * ∑ ℓ ∈ L₁, (radialMult ℝ E T₀ ℓ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (c₁ : ℝ) * (M * t) := mul_le_mul_of_nonneg_left hsubL₁ (Nat.cast_nonneg _)
        _ ≤ (c₁ : ℝ) * ((c₃ * N) * t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM ht_nonneg) (Nat.cast_nonneg _)
        _ = (c₁ : ℝ) * c₃ * N * t := by ring
    have hBound2 : ∑ ℓ ∈ L₂, w ℓ ≤ Real.sqrt ((5 : ℝ)⁻¹) * N * t := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq L₂
        (fun ℓ ↦ (ℓ.pointCount E : ℝ)) (fun ℓ ↦ (radialMult ℝ E T₀ ℓ : ℝ))
      let B : ℕ := ⌊c₂ * N⌋₊
      have hL₂_sub : L₂ ⊆ (Finset.Icc c₁ B).biUnion (AffineSubspace.exactRichLinesFinset ℝ E) :=
        fun ℓ hℓ ↦ by
          obtain ⟨hℓL, hge, _⟩ := Finset.mem_filter.mp hℓ
          have hLine : ℓ.IsLine := isLine_of_mem_radialLineSet hℓL
          refine Finset.mem_biUnion.mpr
            ⟨ℓ.pointCount E, Finset.mem_Icc.mpr ⟨hge, Nat.le_floor (hLineCap ℓ hLine).le⟩, ?_⟩
          exact (AffineSubspace.mem_exactRichLinesFinset_iff ℝ E (ℓ.pointCount E) ℓ).mpr
            ⟨hLine, by omega, rfl⟩
      have hDisj : (Finset.Icc c₁ B : Set ℕ).PairwiseDisjoint
          (AffineSubspace.exactRichLinesFinset ℝ E) := fun k₁ _ k₂ _ hne ↦
        Finset.disjoint_left.mpr fun ℓ h₁ h₂ ↦ hne
          (((AffineSubspace.mem_exactRichLinesFinset_iff ℝ E k₁ ℓ).mp h₁).2.2.symm.trans
            ((AffineSubspace.mem_exactRichLinesFinset_iff ℝ E k₂ ℓ).mp h₂).2.2)
      have hE_sq : ∑ ℓ ∈ L₂, (ℓ.pointCount E : ℝ) ^ 2 ≤ (10 : ℝ)⁻¹ * N ^ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hL₂_sub
          fun ℓ _ _ ↦ sq_nonneg (ℓ.pointCount E : ℝ)
        rw [Finset.sum_biUnion hDisj] at h1
        have h2 : ∀ k ∈ Finset.Icc c₁ B,
            ∑ ℓ ∈ AffineSubspace.exactRichLinesFinset ℝ E k, (ℓ.pointCount E : ℝ) ^ 2 =
              (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) := fun k _ ↦ by
          have hc : ∀ ℓ ∈ AffineSubspace.exactRichLinesFinset ℝ E k,
              (ℓ.pointCount E : ℝ) ^ 2 = (k : ℝ) ^ 2 := fun ℓ hℓ ↦ by
            rw [((AffineSubspace.mem_exactRichLinesFinset_iff ℝ E k ℓ).mp hℓ).2.2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [Finset.sum_congr rfl h2] at h1
        exact h1.trans (hSq E hE_ne).le
      have hT_sq : ∑ ℓ ∈ L₂, (radialMult ℝ E T₀ ℓ : ℝ) ^ 2 ≤ 2 * t ^ 2 := by
        have hsub2 : L₂ ⊆ L.filter (fun ℓ ↦ 2 ≤ radialMult ℝ E T₀ ℓ) := fun ℓ hℓ ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓ).1, (Finset.mem_filter.mp hℓ).2.2⟩
        have hnat : ∑ ℓ ∈ L.filter (fun ℓ ↦ 2 ≤ radialMult ℝ E T₀ ℓ), radialMult ℝ E T₀ ℓ ^ 2 ≤
            2 * T₀.card ^ 2 := by
          refine (sum_radialMult_sq_filter_two_le ℝ E T₀).trans (Nat.mul_le_mul_left 2 ?_)
          rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ sq_nonneg _).trans
          (by dsimp only [t]; exact_mod_cast hnat)
      have hProd : (∑ ℓ ∈ L₂, w ℓ) ^ 2 ≤ (Real.sqrt ((5 : ℝ)⁻¹) * N * t) ^ 2 := by
        have hm := mul_le_mul hE_sq hT_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        have hrw : ((10 : ℝ)⁻¹ * N ^ 2) * (2 * t ^ 2) = (Real.sqrt ((5 : ℝ)⁻¹) * N * t) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        exact hCS.trans (hrw ▸ hm)
      have hrhs_nn : 0 ≤ Real.sqrt ((5 : ℝ)⁻¹) * N * t := by positivity
      by_contra! hgt; nlinarith
    have hBound3 : ∑ ℓ ∈ L₃, w ℓ ≤
        4 * N ^ ((2 : ℝ) / 3) * (M * t) ^ ((2 : ℝ) / 3) + 4 * N + c₃ * N * t := by
      have hL₃_card : (L₃.card : ℝ) ≤ M * t := by
        have h1 : ∀ ℓ ∈ L₃, (1 : ℝ) = (radialMult ℝ E T₀ ℓ : ℝ) := fun ℓ hℓ ↦ by
          simp [(Finset.mem_filter.mp hℓ).2.2]
        have hsub : L₃ ⊆ L := Finset.filter_subset _ L
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun ℓ _ _ ↦ Nat.cast_nonneg (α := ℝ) (radialMult ℝ E T₀ ℓ)
        have hcard : (L₃.card : ℝ) = ∑ ℓ ∈ L₃, (radialMult ℝ E T₀ ℓ : ℝ) := by
          rw [← Finset.sum_congr rfl h1]; simp
        exact (hcard ▸ hle).trans (sum_radialMult_le_mul ℝ E T₀ hT₀_le)
      have hEqInc : ∑ ℓ ∈ L₃, w ℓ = (AffineSubspace.incidences E L₃ : ℝ) := by
        rw [AffineSubspace.incidences_def, Nat.cast_sum]
        exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [w, (Finset.mem_filter.mp hℓ).2.2]
      have hST := AffineSubspace.incidences_le_szemerediTrotter (L := L₃) (by simp) E fun ℓ hℓ ↦
        isLine_of_mem_radialLineSet (Finset.mem_of_mem_filter ℓ hℓ)
      have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hL₃_card (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hMt_le : M * t ≤ c₃ * N * t := by
        linarith [mul_le_mul_of_nonneg_right hM ht_nonneg, show (c₃ * N) * t = c₃ * N * t by ring]
      rw [hEqInc]
      have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ 4 * N ^ ((2 : ℝ) / 3))
      linarith [hST, hL₃_card.trans hMt_le]
    have hSqrt5 : Real.sqrt ((5 : ℝ)⁻¹) ≤ 1 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hCoeff : (c₁ : ℝ) * c₃ + Real.sqrt ((5 : ℝ)⁻¹) + c₃ ≤ 3 / 4 := by linarith [hc₃_pos]
    have hMain : N * t ≤ 16 * N ^ ((2 : ℝ) / 3) * (M * t) ^ ((2 : ℝ) / 3) + 16 * N := by
      linarith [mul_le_mul_of_nonneg_right hCoeff (by positivity : 0 ≤ N * t)]
    by_cases ht32 : t ≤ 32
    · linarith [show 0 ≤ M ^ 2 * N⁻¹ by positivity]
    · push Not at ht32
      have ht_pos : 0 < t := by linarith
      have hHalf : N * t ≤ 32 * N ^ ((2 : ℝ) / 3) * (M * t) ^ ((2 : ℝ) / 3) := by
        nlinarith [show 16 * N ≤ (1 / 2 : ℝ) * (N * t) by nlinarith]
      have hCube := pow_le_pow_left₀ (by positivity) hHalf 3
      have hN3 : (N ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = N ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hMt3 : ((M * t) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (M * t) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [mul_pow, mul_pow, mul_pow, hN3, hMt3] at hCube
      have hCube' : (N * t) * (N ^ 2 * t ^ 2) ≤ (32768 * M ^ 2) * (N ^ 2 * t ^ 2) := by
        linarith [show N ^ 3 * t ^ 3 = (N * t) * (N ^ 2 * t ^ 2) by ring,
          show (32 : ℝ) ^ 3 * N ^ 2 * (M * t) ^ 2 = (32768 * M ^ 2) * (N ^ 2 * t ^ 2) by ring]
      have hNt_le := le_of_mul_le_mul_right hCube' (by positivity : 0 < N ^ 2 * t ^ 2)
      have ht_le : t ≤ 32768 * (M ^ 2 * N⁻¹) := by
        have hm := mul_le_mul_of_nonneg_right hNt_le (inv_nonneg.mpr hN_pos.le)
        have hlhs : (N * t) * N⁻¹ = t := by field_simp [hN_pos.ne']
        linarith [hlhs, show (32768 * M ^ 2) * N⁻¹ = 32768 * (M ^ 2 * N⁻¹) by ring]
      linarith

/-- Finiteness of `radialExceptionalLtSet ℝ E M` under the planar line-cap and threshold bounds. -/
theorem finite_radialExceptionalLtSet_real {c₁ : ℕ} {c₂ : ℝ} (hc₁ : 2 ≤ c₁) (hc₂_lt : c₂ < 1)
    (hSq : ∀ E : Finset (EuclideanSpace ℝ (Fin 2)), E.Nonempty →
      ∑ k ∈ Finset.Icc c₁ ⌊c₂ * (E.card : ℝ)⌋₊,
          (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) <
        (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2)
    {E : Finset (EuclideanSpace ℝ (Fin 2))} {M : ℝ}
    (hLineCap : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₂ * (E.card : ℝ))
    (hM : M ≤ min (1 / 2 : ℝ) (1 / (4 * ((c₁ : ℝ) + 4))) * (E.card : ℝ)) :
    (radialExceptionalLtSet ℝ E M).Finite := by
  rw [← Set.not_infinite]; intro hInf
  let B : ℝ := 32768 * (M ^ 2 * (E.card : ℝ)⁻¹ + 1)
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := hInf.exists_subset_card_eq (⌊B⌋₊ + 1)
  have hle := card_subset_radialExceptionalLtSet_real_le hc₁ hc₂_lt hSq hLineCap hM hT₀_sub
  linarith [show B < (T₀.card : ℝ) by
    rw [hT₀_card, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one B]

/-- Planar real radial projection bound parameterized by the truncated $L^2$ moment constants
`(c₁, c₂)` (`0 < c₃ < 1`, `C > 0`), giving both `ncard ≤ C * (M ^ 2 * |E|⁻¹ + 1)` and the strict
high-threshold bound `ncard < (2 * C + 1) * M ^ 2 * |E|⁻¹` when `|E| ≤ M ^ 2`. -/
theorem exists_const_radialExceptionalLtSet_real_of_sq_bound {c₁ : ℕ} {c₂ : ℝ} (hc₁ : 2 ≤ c₁)
    (hc₂_lt : c₂ < 1)
    (hSq : ∀ E : Finset (EuclideanSpace ℝ (Fin 2)), E.Nonempty →
      ∑ k ∈ Finset.Icc c₁ ⌊c₂ * (E.card : ℝ)⌋₊,
          (k : ℝ) ^ 2 * ((AffineSubspace.exactRichLinesFinset ℝ E k).card : ℝ) <
        (10 : ℝ)⁻¹ * (E.card : ℝ) ^ 2) :
    ∃ (c₃ C : ℝ), 0 < c₃ ∧ c₃ < 1 ∧ 0 < C ∧
      ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))) (M : ℝ),
        (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₂ * (E.card : ℝ)) →
        M ≤ c₃ * (E.card : ℝ) →
        (radialExceptionalLtSet ℝ E M).Finite ∧
          ((radialExceptionalLtSet ℝ E M).ncard : ℝ) ≤ C * (M ^ 2 * (E.card : ℝ)⁻¹ + 1) ∧
          ((E.card : ℝ) ≤ M ^ 2 →
            ((radialExceptionalLtSet ℝ E M).ncard : ℝ) < (2 * C + 1) * M ^ 2 * (E.card : ℝ)⁻¹) := by
  let c₃ : ℝ := min (1 / 2 : ℝ) (1 / (4 * ((c₁ : ℝ) + 4)))
  refine ⟨c₃, 32768, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), by norm_num, fun E M hLineCap hM ↦ ?_⟩
  have hFin := finite_radialExceptionalLtSet_real hc₁ hc₂_lt hSq hLineCap hM
  have hLe : ((radialExceptionalLtSet ℝ E M).ncard : ℝ) ≤
      32768 * (M ^ 2 * (E.card : ℝ)⁻¹ + 1) := by
    rw [Set.ncard_eq_toFinset_card _ hFin]
    exact card_subset_radialExceptionalLtSet_real_le hc₁ hc₂_lt hSq hLineCap hM
      (by rw [Set.Finite.coe_toFinset])
  refine ⟨hFin, hLe, fun hEM2 ↦ ?_⟩
  have hE2 := two_le_card_of_forall_isLine_pointCount_lt hc₂_lt hLineCap
  have hN_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [mul_le_mul_of_nonneg_right hEM2 (inv_nonneg.mpr hN_pos.le),
    mul_inv_cancel₀ hN_pos.ne']

/-- General planar real radial projection theorem: there exist constants `0 < c₁, c₂ < 1` and
`C > 0` such that for every finite `E ⊆ ℝ^2` with `ℓ.pointCount E < c₁ * |E|` for all lines `ℓ`
and every `M ≤ c₂ * |E|`, `radialExceptionalLtSet ℝ E M` is finite and has cardinality at most
`C * (M ^ 2 * |E|⁻¹ + 1)`. -/
theorem ncard_radialExceptionalLtSet_real_le :
    ∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C ∧
      ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))) (M : ℝ),
        (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) →
        M ≤ c₂ * (E.card : ℝ) →
        (radialExceptionalLtSet ℝ E M).Finite ∧
          ((radialExceptionalLtSet ℝ E M).ncard : ℝ) ≤ C * (M ^ 2 * (E.card : ℝ)⁻¹ + 1) := by
  obtain ⟨k₁, c_line, hk₁, hc_pos, hc_lt, hSq⟩ := exists_consts_sum_sq_exactRichLines_lt_tenth
  obtain ⟨c₃, C, hc₃_pos, hc₃_lt, hC_pos, hBound⟩ :=
    exists_const_radialExceptionalLtSet_real_of_sq_bound hk₁ hc_lt hSq
  exact ⟨c_line, c₃, C, hc_pos, hc_lt, hc₃_pos, hc₃_lt, hC_pos, fun E M hL hM ↦
    ⟨(hBound E M hL hM).1, (hBound E M hL hM).2.1⟩⟩

/-- Pure-term planar real radial projection theorem in the large-threshold regime `|E| ≤ M ^ 2`:
there exist constants `0 < c₁, c₂ < 1` and `C' > 0` such that whenever `ℓ.pointCount E < c₁ * |E|`
for every line `ℓ`, `M ≤ c₂ * |E|`, and `|E| ≤ M ^ 2`, `radialExceptionalLtSet ℝ E M` is finite and
satisfies `ncard < C' * M ^ 2 * |E|⁻¹`. -/
theorem ncard_radialExceptionalLtSet_real_lt_of_card_le_sq :
    ∃ (c₁ c₂ C' : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C' ∧
      ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))) (M : ℝ),
        (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) →
        M ≤ c₂ * (E.card : ℝ) → (E.card : ℝ) ≤ M ^ 2 →
        (radialExceptionalLtSet ℝ E M).Finite ∧
          ((radialExceptionalLtSet ℝ E M).ncard : ℝ) < C' * M ^ 2 * (E.card : ℝ)⁻¹ := by
  obtain ⟨k₁, c_line, hk₁, hc_pos, hc_lt, hSq⟩ := exists_consts_sum_sq_exactRichLines_lt_tenth
  obtain ⟨c₃, C, hc₃_pos, hc₃_lt, hC_pos, hBound⟩ :=
    exists_const_radialExceptionalLtSet_real_of_sq_bound hk₁ hc_lt hSq
  exact ⟨c_line, c₃, 2 * C + 1, hc_pos, hc_lt, hc₃_pos, hc₃_lt, by positivity, fun E M hL hM hEM ↦
    ⟨(hBound E M hL hM).1, (hBound E M hL hM).2.2 hEM⟩⟩

/-! ### 3. Planar Linear-Visibility Corollary -/

/-- Planar linear-visibility corollary: there exist constants `0 < c_line < 1` and `0 < c_vis` such
that every finite point set `E ⊆ ℝ^2` with fewer than `c_line * |E|` points on each affine line
contains a point `y ∈ E` from which `E` determines at least `c_vis * |E|` radial directions. -/
theorem exists_mem_card_radialProj_ge_linear :
    ∃ (c_line c_vis : ℝ), 0 < c_line ∧ c_line < 1 ∧ 0 < c_vis ∧
      ∀ E : Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c_line * (E.card : ℝ)) →
        ∃ y ∈ E, c_vis * (E.card : ℝ) ≤
          ((AffineSubspace.radialProjFinset ℝ y E).card : ℝ) := by
  obtain ⟨c₁, c₂, C, hc₁_pos, hc₁_lt, hc₂_pos, _, hC_pos, hBound⟩ :=
    ncard_radialExceptionalLtSet_real_le
  let c_vis : ℝ := min c₂ (1 / (2 * C + 2))
  have hc_vis_pos : 0 < c_vis := lt_min hc₂_pos (by positivity)
  have hc_vis_le_c₂ : c_vis ≤ c₂ := min_le_left _ _
  have hc_vis_le_inv : c_vis ≤ 1 / (2 * C + 2) := min_le_right _ _
  have hc_vis_le_one : c_vis ≤ 1 :=
    hc_vis_le_inv.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  refine ⟨c₁, c_vis, hc₁_pos, hc₁_lt, hc_vis_pos, fun E hLineCap ↦ ?_⟩
  have hE2 : 2 ≤ E.card := two_le_card_of_forall_isLine_pointCount_lt hc₁_lt hLineCap
  let N : ℝ := (E.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  by_cases hSmall : N ≤ 2 * C + 2
  · obtain ⟨y, hyE, x, hxE, hyx⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
    have hmem : line[ℝ, y, x] ∈ AffineSubspace.radialProjFinset ℝ y E :=
      (AffineSubspace.mem_radialProjFinset_iff ℝ y E line[ℝ, y, x]).mpr
        ⟨AffineSubspace.isLine_affineSpan_pair hyx, left_mem_affineSpan_pair ℝ y x,
          x, hxE, hyx.symm, right_mem_affineSpan_pair ℝ y x⟩
    have hcard1 : (1 : ℝ) ≤ ((AffineSubspace.radialProjFinset ℝ y E).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨line[ℝ, y, x], hmem⟩
    have hle1 : c_vis * N ≤ 1 :=
      (mul_le_mul hc_vis_le_inv hSmall hN_pos.le (by positivity)).trans_eq
        (one_div_mul_cancel (by positivity))
    exact ⟨y, hyE, hle1.trans hcard1⟩
  · push Not at hSmall; by_contra! hAllLt
    let M : ℝ := c_vis * N
    obtain ⟨hFin, hNcard⟩ :=
      hBound E M hLineCap (mul_le_mul_of_nonneg_right hc_vis_le_c₂ hN_pos.le)
    have hSub : (E : Set (EuclideanSpace ℝ (Fin 2))) ⊆ radialExceptionalLtSet ℝ E M :=
      fun y hy ↦ (mem_radialExceptionalLtSet_iff ℝ E M y).mpr (hAllLt y hy)
    have hCard_le : N ≤ ((radialExceptionalLtSet ℝ E M).ncard : ℝ) := by
      have hnat : E.card ≤ (radialExceptionalLtSet ℝ E M).ncard := by
        rw [← Set.ncard_coe_finset E]; exact Set.ncard_le_ncard hSub hFin
      dsimp only [N]; exact_mod_cast hnat
    have hM_sq : M ^ 2 * N⁻¹ = c_vis ^ 2 * N := by dsimp only [M]; field_simp [hN_pos.ne']
    have hc_vis_sq : c_vis ^ 2 ≤ 1 / (2 * C + 2) :=
      (show c_vis ^ 2 ≤ c_vis by nlinarith).trans hc_vis_le_inv
    have hUpper : C * (M ^ 2 * N⁻¹ + 1) < N := by
      rw [hM_sq]
      have h1 := mul_le_mul_of_nonneg_right hc_vis_sq hN_pos.le
      have hpos_den : 0 < 2 * C + 2 := by positivity
      have hmul_eq : (2 * C + 2) * (C * ((1 / (2 * C + 2)) * N + 1)) =
          C * N + 2 * C ^ 2 + 2 * C := by field_simp [hpos_den.ne']; ring
      nlinarith
    linarith

/-! ### 4. Star-of-Rays Counterexample Without the $+ 1$ Term or $|E| \le M^2$ -/

private lemma lt_cast_of_ceil_add_one_le {x : ℝ} {n : ℕ} (h : Nat.ceil x + 1 ≤ n) : x < (n : ℝ) :=
  (Nat.le_ceil x).trans_lt (by exact_mod_cast (by omega : Nat.ceil x < n))

private noncomputable def starPt (jk : ℕ × ℕ) : EuclideanSpace ℝ (Fin 2) :=
  AffineSubspace.gridPt jk.2 (jk.2 * jk.1)

private noncomputable def starRayLine (j : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  line[ℝ, (0 : EuclideanSpace ℝ (Fin 2)), AffineSubspace.gridPt 1 j]

private lemma starRayLine_isLine (j : ℕ) : (starRayLine j).IsLine :=
  AffineSubspace.isLine_affineSpan_pair fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h

private lemma mem_starRayLine_iff (j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ starRayLine j ↔ p 1 = (j : ℝ) * p 0 := by
  constructor
  · intro hp
    have hdir := AffineSubspace.vsub_mem_direction hp
      (left_mem_affineSpan_pair ℝ (0 : EuclideanSpace ℝ (Fin 2)) _)
    rw [starRayLine, direction_affineSpan, vectorSpan_pair] at hdir
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdir
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ht
    simp at h0 h1; nlinarith
  · intro hp1
    have hsub : p -ᵥ (0 : EuclideanSpace ℝ (Fin 2)) =
        (-p 0) • ((0 : EuclideanSpace ℝ (Fin 2)) -ᵥ AffineSubspace.gridPt 1 j) := by
      ext i; fin_cases i <;> simp [hp1]; ring
    rw [starRayLine, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (left_mem_affineSpan_pair ℝ (0 : EuclideanSpace ℝ (Fin 2)) _) p,
      direction_affineSpan, vectorSpan_pair, hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma starPt_mem_starRayLine_iff {j₁ j₂ k : ℕ} (hk : 1 ≤ k) :
    starPt (j₁, k) ∈ starRayLine j₂ ↔ j₁ = j₂ := by
  rw [mem_starRayLine_iff]
  simp only [starPt, AffineSubspace.gridPt_apply_zero, AffineSubspace.gridPt_apply_one,
    Nat.cast_mul]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  exact ⟨fun h ↦ Nat.cast_injective (mul_left_cancel₀ hk_ne (by linarith)),
    fun h ↦ by subst h; ring⟩

private lemma starPt_mem_starRayLine_self {j k : ℕ} (hk : 1 ≤ k) :
    starPt (j, k) ∈ starRayLine j := (starPt_mem_starRayLine_iff hk).mpr rfl

private lemma eq_starRayLine_of_mem {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ.IsLine) {j : ℕ} {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hpℓ : p ∈ ℓ) (hqℓ : q ∈ ℓ) (hpR : p ∈ starRayLine j) (hqR : q ∈ starRayLine j) :
    ℓ = starRayLine j :=
  (hℓ.eq_affineSpan_pair hpℓ hqℓ hpq).symm.trans
    ((starRayLine_isLine j).eq_affineSpan_pair hpR hqR hpq)

private lemma starPt_injOn (m R : ℕ) :
    Set.InjOn starPt (((Finset.Icc 1 m ×ˢ Finset.Icc 1 R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  rintro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ _ heq
  have hk₁ : 1 ≤ k₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2).1
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
  simp only [starPt, AffineSubspace.gridPt_apply_zero, AffineSubspace.gridPt_apply_one] at h0 h1
  have hk_eq : k₁ = k₂ := Nat.cast_injective h0; subst hk_eq
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.cast_injective h1)) rfl

/-- Star-of-rays counterexample showing that for every `c₁ > 0`, `c₂ > 0`, and `C : ℝ`, there exist
a finite set `E ⊆ EuclideanSpace ℝ (Fin 2)` and an integer `M ≥ 3` satisfying the line-cap
condition `ℓ.pointCount E < c₁ * |E|` for every affine line `ℓ` and `M ≤ c₂ * |E|`, while
`radialExceptionalLtSet ℝ E M = {0}` has cardinality `1 > C * (M ^ 2 * |E|⁻¹)`. -/
theorem counterexample_radial_real_without_additive_one
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (C : ℝ) :
    ∃ (E : Finset (EuclideanSpace ℝ (Fin 2))) (M : ℕ),
      3 ≤ M ∧
      (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) ∧
      (M : ℝ) ≤ c₂ * (E.card : ℝ) ∧
      radialExceptionalLtSet ℝ E (M : ℝ) = {0} ∧
      C * ((M : ℝ) ^ 2 * (E.card : ℝ)⁻¹) <
        ((radialExceptionalLtSet ℝ E (M : ℝ)).ncard : ℝ) := by
  classical
  let m : ℕ := Nat.ceil (2 / c₁) + 2
  let M : ℕ := m + 1
  let R : ℕ := max M (max (Nat.ceil (2 / c₁) + 1)
    (max (Nat.ceil ((M : ℝ) / c₂) + 1) (Nat.ceil (C * (M : ℝ) ^ 2) + 1)))
  let E : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.Icc 1 m ×ˢ Finset.Icc 1 R).image starPt
  have hm2 : 2 ≤ m := by omega
  have hM3 : 3 ≤ M := by omega
  have hMR : M ≤ R := le_max_left _ _
  have hE_card : E.card = m * R := by
    rw [Finset.card_image_of_injOn (starPt_injOn m R), Finset.card_product]; simp
  have h0_ray : ∀ j, (0 : EuclideanSpace ℝ (Fin 2)) ∈ starRayLine j := fun j ↦
    (mem_starRayLine_iff j 0).mpr (by simp)
  have hLine_max : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ℓ.IsLine → ℓ.pointCount E ≤ max m R := fun ℓ hℓ ↦ by
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ℓ
    · by_cases hne : (E.filter (· ∈ ℓ)).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        obtain ⟨hp₀E, hp₀ℓ⟩ := Finset.mem_filter.mp hp₀
        obtain ⟨⟨j₀, k₀⟩, hjk₀, rfl⟩ := Finset.mem_image.mp hp₀E
        have hk₀ : 1 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_product.mp hjk₀).2).1
        have hp₀_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ starPt (j₀, k₀) := fun h ↦ by
          have hc : (0 : ℝ) = (k₀ : ℝ) := by
            simpa [starPt] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
          norm_cast at hc; omega
        have hℓ_eq := eq_starRayLine_of_mem hℓ hp₀_ne h0 hp₀ℓ (h0_ray j₀)
          (starPt_mem_starRayLine_self hk₀)
        have hSub : E.filter (· ∈ ℓ) ⊆ (Finset.Icc 1 R).image (fun k ↦ starPt (j₀, k)) :=
          fun p hp ↦ by
            obtain ⟨hpE, hpℓ⟩ := Finset.mem_filter.mp hp
            obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hpE
            have hk := (Finset.mem_product.mp hjk).2
            exact (starPt_mem_starRayLine_iff (Finset.mem_Icc.mp hk).1).mp (hℓ_eq ▸ hpℓ) ▸
              Finset.mem_image_of_mem _ hk
        rw [AffineSubspace.pointCount_def]
        exact ((Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))).trans
          (le_max_right m R)
      · rw [AffineSubspace.pointCount_def, Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    · let S : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
        fun j ↦ ((Finset.Icc 1 R).image (fun k ↦ starPt (j, k))).filter (· ∈ ℓ)
      have hSub : E.filter (· ∈ ℓ) ⊆ (Finset.Icc 1 m).biUnion S := fun p hp ↦ by
        obtain ⟨hpE, hpℓ⟩ := Finset.mem_filter.mp hp
        obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hpE
        exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_product.mp hjk).1,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hjk).2, hpℓ⟩⟩
      have hCard1 : ∀ j ∈ Finset.Icc 1 m, (S j).card ≤ 1 := fun j _ ↦
        Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
          by_contra hne
          obtain ⟨hp₁R, hp₁ℓ⟩ := Finset.mem_filter.mp hp₁
          obtain ⟨hp₂R, hp₂ℓ⟩ := Finset.mem_filter.mp hp₂
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp₁R
          obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hp₂R
          exact h0 (eq_starRayLine_of_mem hℓ hne hp₁ℓ hp₂ℓ
            (starPt_mem_starRayLine_self (Finset.mem_Icc.mp hk₁).1)
            (starPt_mem_starRayLine_self (Finset.mem_Icc.mp hk₂).1) ▸ h0_ray j)
      rw [AffineSubspace.pointCount_def]
      exact ((Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum hCard1).trans (by simp)))).trans (le_max_left m R)
  have hExc_eq : radialExceptionalLtSet ℝ E (M : ℝ) = {0} := by
    ext y; rw [mem_radialExceptionalLtSet_iff, Set.mem_singleton_iff]; constructor
    · intro hyM; by_contra hy0
      have hj_ex : ∃ j ∈ Finset.Icc 1 m, y ∉ starRayLine j := by
        by_cases hy1 : y ∈ starRayLine 1
        · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hm2⟩, fun hy2 ↦ hy0 ?_⟩
          rw [mem_starRayLine_iff] at hy1 hy2; norm_num at hy1 hy2
          ext i; fin_cases i <;> simp <;> linarith
        · exact ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hy1⟩
      obtain ⟨j, hj, hy_not_ray⟩ := hj_ex
      let g : ℕ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := fun k ↦ line[ℝ, y, starPt (j, k)]
      have hg_mem : ∀ k ∈ Finset.Icc 1 R, g k ∈ AffineSubspace.radialProjFinset ℝ y E :=
        fun k hk ↦ by
        have hp_ray := starPt_mem_starRayLine_self (j := j) (Finset.mem_Icc.mp hk).1
        have hne : y ≠ starPt (j, k) := fun heq ↦ hy_not_ray (heq ▸ hp_ray)
        exact (AffineSubspace.mem_radialProjFinset_iff ℝ y E (g k)).mpr
          ⟨AffineSubspace.isLine_affineSpan_pair hne, left_mem_affineSpan_pair ℝ y _,
            starPt (j, k), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hj, hk⟩),
            hne.symm, right_mem_affineSpan_pair ℝ y _⟩
      have hg_inj : Set.InjOn g (Finset.Icc 1 R : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
        by_contra hkne
        have hp_ne : starPt (j, k₁) ≠ starPt (j, k₂) := fun hp ↦
          hkne (congrArg Prod.snd (starPt_injOn m R
            (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hj, hk₁⟩))
            (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hj, hk₂⟩)) hp))
        have hp₁_ray := starPt_mem_starRayLine_self (j := j) (Finset.mem_Icc.mp hk₁).1
        have hp₂_ray := starPt_mem_starRayLine_self (j := j) (Finset.mem_Icc.mp hk₂).1
        have hp₂_mem : starPt (j, k₂) ∈ g k₁ := by rw [heq]; exact right_mem_affineSpan_pair ℝ y _
        have hne₁ : y ≠ starPt (j, k₁) := fun hy_eq ↦ hy_not_ray (hy_eq ▸ hp₁_ray)
        exact hy_not_ray (eq_starRayLine_of_mem (AffineSubspace.isLine_affineSpan_pair hne₁) hp_ne
          (right_mem_affineSpan_pair ℝ y _) hp₂_mem hp₁_ray hp₂_ray ▸
            left_mem_affineSpan_pair ℝ y _)
      have hcard_ge : R ≤ (AffineSubspace.radialProjFinset ℝ y E).card := by
        simpa using Finset.card_le_card_of_injOn g hg_mem hg_inj
      linarith [show (M : ℝ) ≤ ((AffineSubspace.radialProjFinset ℝ y E).card : ℝ) from
        by exact_mod_cast hMR.trans hcard_ge]
    · rintro rfl
      have hSub : AffineSubspace.radialProjFinset ℝ 0 E ⊆ (Finset.Icc 1 m).image starRayLine :=
        fun ℓ hℓ ↦ by
          obtain ⟨hLine, h0ℓ, p, hpE, hp0, hpℓ⟩ :=
            (AffineSubspace.mem_radialProjFinset_iff ℝ (0 : EuclideanSpace ℝ (Fin 2)) E ℓ).mp hℓ
          obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.mp hpE
          obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
          exact eq_starRayLine_of_mem hLine hp0.symm h0ℓ hpℓ (h0_ray j)
            (starPt_mem_starRayLine_self (Finset.mem_Icc.mp hk).1) ▸ Finset.mem_image_of_mem _ hj
      have hcard_le : (AffineSubspace.radialProjFinset ℝ 0 E).card ≤ m :=
        (Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast (show (AffineSubspace.radialProjFinset ℝ 0 E).card < m + 1 by omega)
  have hc₁_m : 1 < c₁ * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc₁).mp (lt_cast_of_ceil_add_one_le (x := 2 / c₁) (n := m) (by omega))]
  have hc₁_R : 1 < c₁ * (R : ℝ) := by
    linarith [(div_lt_iff₀ hc₁).mp (lt_cast_of_ceil_add_one_le (x := 2 / c₁) (n := R) (by omega))]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hE_cast : (E.card : ℝ) = (m : ℝ) * (R : ℝ) := by rw [hE_card, Nat.cast_mul]
  refine ⟨E, M, hM3, fun ℓ hℓ ↦ ?_, ?_, hExc_eq, ?_⟩
  · have hle : (ℓ.pointCount E : ℝ) ≤ max (m : ℝ) (R : ℝ) := by
      rw [← Nat.cast_max]; exact_mod_cast hLine_max ℓ hℓ
    rw [hE_cast]; exact hle.trans_lt (max_lt (by nlinarith) (by nlinarith))
  · rw [hE_cast]
    have hMc₂ : (M : ℝ) / c₂ < (R : ℝ) := lt_cast_of_ceil_add_one_le
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    nlinarith [(div_lt_iff₀ hc₂).mp hMc₂, mul_nonneg hc₂.le hR_pos.le]
  · rw [hExc_eq, Set.ncard_singleton, Nat.cast_one, hE_cast]
    have hCM_lt : C * (M : ℝ) ^ 2 < (R : ℝ) := lt_cast_of_ceil_add_one_le
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hE_pos : 0 < (m : ℝ) * (R : ℝ) := mul_pos hm_pos hR_pos
    have hlt := mul_lt_mul_of_pos_right (show C * (M : ℝ) ^ 2 < (m : ℝ) * (R : ℝ) by nlinarith)
      (inv_pos.mpr hE_pos)
    linarith [mul_inv_cancel₀ hE_pos.ne',
      show C * ((M : ℝ) ^ 2 * ((m : ℝ) * (R : ℝ))⁻¹) =
        (C * (M : ℝ) ^ 2) * ((m : ℝ) * (R : ℝ))⁻¹ by ring]

/-- Refutation of the unguarded pure-term bound `ncard ≤ C * (M ^ 2 * |E|⁻¹)` without `+ 1` or
`|E| ≤ M ^ 2`. -/
theorem not_exists_consts_ncard_radialExceptionalLtSet_le_pure :
    ¬ ∃ (c₁ c₂ C : ℝ), 0 < c₁ ∧ c₁ < 1 ∧ 0 < c₂ ∧ c₂ < 1 ∧ 0 < C ∧
      ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))) (M : ℝ),
        (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          ℓ.IsLine → (ℓ.pointCount E : ℝ) < c₁ * (E.card : ℝ)) →
        0 < M → M ≤ c₂ * (E.card : ℝ) →
        ((radialExceptionalLtSet ℝ E M).ncard : ℝ) ≤ C * (M ^ 2 * (E.card : ℝ)⁻¹) := by
  rintro ⟨c₁, c₂, C, hc₁, _, hc₂, _, _, hAll⟩
  obtain ⟨E, M, hM3, hLine, hM_le, _, hGt⟩ :=
    counterexample_radial_real_without_additive_one hc₁ hc₂ C
  linarith [hAll E (M : ℝ) hLine (Nat.cast_pos.mpr (by omega)) hM_le]

/-! ### 5. Square-Grid Specialization in $\mathbb{R}^2$ -/

/-- Every affine line in `ℝ^2` meets `AffineSubspace.gridPoints m` in at most `m` points. -/
theorem pointCount_gridPoints_le (m : ℕ) {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : ℓ.IsLine) : ℓ.pointCount (AffineSubspace.gridPoints m) ≤ m := by
  classical
  by_cases hEqH : ∃ j ∈ Finset.Ico 0 m, ℓ = AffineSubspace.horizGridLine j
  · obtain ⟨j₀, _, rfl⟩ := hEqH
    have hSub : (AffineSubspace.gridPoints m).filter (· ∈ AffineSubspace.horizGridLine j₀) ⊆
        (Finset.Ico 0 m).image (fun i ↦ AffineSubspace.gridPt i j₀) := fun p hp ↦ by
      obtain ⟨hpG, hpH⟩ := Finset.mem_filter.mp hp
      obtain ⟨i, hi, j, _, rfl⟩ := (AffineSubspace.mem_gridPoints_iff m p).mp hpG
      rw [AffineSubspace.mem_horizGridLine_iff, AffineSubspace.gridPt_apply_one] at hpH
      exact Nat.cast_injective hpH ▸
        Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi⟩)
    rw [AffineSubspace.pointCount_def]
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans (by simp))
  · push Not at hEqH
    let row : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun j ↦ ((Finset.Ico 0 m).image (fun i ↦ AffineSubspace.gridPt i j)).filter (· ∈ ℓ)
    have hSub : (AffineSubspace.gridPoints m).filter (· ∈ ℓ) ⊆ (Finset.Ico 0 m).biUnion row :=
      fun p hp ↦ by
        obtain ⟨hpG, hpℓ⟩ := Finset.mem_filter.mp hp
        obtain ⟨i, hi, j, hj, rfl⟩ := (AffineSubspace.mem_gridPoints_iff m p).mp hpG
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi⟩), hpℓ⟩⟩
    have hRow_le : ∀ j ∈ Finset.Ico 0 m, (row j).card ≤ 1 := fun j hj ↦
      Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
        obtain ⟨hp₁R, hp₁ℓ⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp₂R, hp₂ℓ⟩ := Finset.mem_filter.mp hp₂
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁R
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hp₂R
        exact AffineSubspace.subsingleton_inter_of_isLine_ne hℓ
          (AffineSubspace.isLine_horizGridLine j) (hEqH j hj)
          ⟨hp₁ℓ, (AffineSubspace.mem_horizGridLine_iff j _).mpr (by simp)⟩
          ⟨hp₂ℓ, (AffineSubspace.mem_horizGridLine_iff j _).mpr (by simp)⟩
    rw [AffineSubspace.pointCount_def]
    exact (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hRow_le).trans (by simp)))

/-- Uniform constant bound for `AffineSubspace.gridPoints m` at threshold `M = m = |E| ^ (1/2)`:
there exist `m₀ ≥ 2` and `C' > 0` such that for every `m ≥ m₀`, `gridPoints m` jointly satisfies
all planar real radial projection hypotheses and has `ncard < C'`. -/
theorem ncard_radialExceptionalLtSet_gridPoints_lt :
    ∃ (m₀ : ℕ) (C' : ℝ), 2 ≤ m₀ ∧ 0 < C' ∧ ∀ m : ℕ, m₀ ≤ m →
      (radialExceptionalLtSet ℝ (AffineSubspace.gridPoints m) (m : ℝ)).Finite ∧
        ((radialExceptionalLtSet ℝ (AffineSubspace.gridPoints m) (m : ℝ)).ncard : ℝ) < C' := by
  obtain ⟨c₁, c₂, C', hc₁_pos, _, hc₂_pos, _, hC'_pos, hBound⟩ :=
    ncard_radialExceptionalLtSet_real_lt_of_card_le_sq
  let m₀ : ℕ := max 2 (max (Nat.ceil (1 / c₁) + 1) (Nat.ceil (1 / c₂) + 1))
  refine ⟨m₀, C', le_max_left _ _, hC'_pos, fun m hm ↦ ?_⟩
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc₁_m : 1 < c₁ * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc₁_pos).mp
      (lt_cast_of_ceil_add_one_le (((le_max_left _ _).trans (le_max_right _ _)).trans hm))]
  have hc₂_m : 1 ≤ c₂ * (m : ℝ) := by
    linarith [(div_lt_iff₀ hc₂_pos).mp
      (lt_cast_of_ceil_add_one_le (((le_max_right _ _).trans (le_max_right _ _)).trans hm))]
  have hCard : ((AffineSubspace.gridPoints m).card : ℝ) = (m : ℝ) ^ 2 := by
    rw [AffineSubspace.card_gridPoints, Nat.cast_pow]
  have hLineCap : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), ℓ.IsLine →
      (ℓ.pointCount (AffineSubspace.gridPoints m) : ℝ) <
        c₁ * ((AffineSubspace.gridPoints m).card : ℝ) := fun ℓ hℓ ↦ by
    have hle : (ℓ.pointCount (AffineSubspace.gridPoints m) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast pointCount_gridPoints_le m hℓ
    rw [hCard]; exact hle.trans_lt (by nlinarith)
  obtain ⟨hFin, hLt⟩ := hBound (AffineSubspace.gridPoints m) (m : ℝ) hLineCap
    (by rw [hCard]; nlinarith) (by rw [hCard])
  rw [hCard, show C' * (m : ℝ) ^ 2 * ((m : ℝ) ^ 2)⁻¹ = C' by field_simp [(pow_pos hm_pos 2).ne']]
    at hLt
  exact ⟨hFin, hLt⟩

end Papers.arxiv_2205_07431
