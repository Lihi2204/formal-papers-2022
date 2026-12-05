module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import TauCeti.Topology.MetricSpace.CATZero

import Papers.arxiv_2211_17155.Considerations

/-!
# Breakdown Point of the Quadratic Geometric-Median-of-Means Estimator

This module formalizes the finite-sample breakdown point of the quadratic
geometric-median-of-means estimator (`IsGeometricMoM` with $\eta = d^2$) on unbounded
$\mathrm{CAT}(0)$ metric spaces (`TauCeti.IsCATZeroSpace`), under standard Lean axioms:

## Main declarations

- `nonempty_of_not_isBounded_univ`: any space whose `Set.univ` is unbounded is nonempty.
- `ceil_half_nat_eq`: `(k + 1) / 2 = ⌈(k : ℝ) / 2⌉₊` for every natural number $k$.
- `not_estimatorBreaksAt_lt`: lower bound showing that fewer than $\lceil k / 2 \rceil$ sample
  corruptions cannot break the quadratic geometric-median-of-means estimator in any pseudometric
  space and for any `BlockPartition n k`.
- `estimatorBreaksAt_ceil_half`: upper bound showing that $\lceil k / 2 \rceil$ sample
  corruptions break the quadratic geometric-median-of-means estimator in any unbounded
  $\mathrm{CAT}(0)$ metric space and for every `BlockPartition n k`.
- `mom_breakdown`, `mom_breakdown_eq_ceil_half`: exact finite-sample breakdown point
  $\varepsilon_n^* = n^{-1} \lceil k / 2 \rceil = (((k + 1) / 2 : \mathbb{N}) : \mathbb{R}) / n$.

## Source correspondence

Corresponds to Ho Yun and Byeong U. Park (`arXiv:2211.17155`), Section 5.1, Theorem 5
(`\label{mom_breakdown}`, `Med-Mean-arXiv.tex:1019-1024, 1422-1556`).

## Formalization Notes

In `Med-Mean-arXiv.tex:1023`, Theorem 5 states $\varepsilon_n^* = n^{-1}\lceil (k + 1) / 2 \rceil$,
which strictly exceeds the true breakdown point $n^{-1}\lceil k / 2 \rceil$ whenever $k \ge 2$ is
even, and `Med-Mean-arXiv.tex:1488-1489` states an incorrect asymptotic coefficient $\sqrt{2}/m$
in the uniform-block calculation. Here we prove the sharp formula
$\varepsilon_n^* = n^{-1}\lceil k / 2 \rceil$ for all $k \ge 1$ and all block partitions
`B : BlockPartition n k` via a direct CN-inequality argument without completeness.
-/

public section

namespace Papers.arxiv_2211_17155

open Metric Set

/-- Any space in which `Set.univ` is not bounded is nonempty. -/
theorem nonempty_of_not_isBounded_univ {M : Type*} [Bornology M]
    (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set M)) : Nonempty M := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : (Set.univ : Set M) = ∅ := Set.eq_empty_of_isEmpty _
  exact hunbdd (huniv ▸ Bornology.isBounded_empty)

/-- For every natural number $k$, `(k + 1) / 2 = ⌈(k : ℝ) / 2⌉₊`. -/
theorem ceil_half_nat_eq (k : ℕ) : (k + 1) / 2 = ⌈(k : ℝ) / 2⌉₊ := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · symm
    rw [Nat.ceil_eq_iff (Nat.div_pos (by omega) two_pos).ne']
    have h1pos : 1 ≤ (k + 1) / 2 := by omega
    rw [Nat.cast_sub h1pos, Nat.cast_one]
    constructor
    · have h1 : 2 * ((k + 1) / 2) < k + 2 := by omega
      have h1r : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) < (k : ℝ) + 2 := by exact_mod_cast h1
      linarith
    · have h2 : k ≤ 2 * ((k + 1) / 2) := by omega
      have h2r : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
      linarith

private lemma dist_origin_le_of_isGeometricMoM {M : Type*} [PseudoMetricSpace M]
    {n k : ℕ} (hk : 0 < k) (B : BlockPartition n k) {ℓ : ℕ} (hℓ : ℓ < (k + 1) / 2)
    {X X' : Fin n → M} (hcorr : IsCorruptedAtMost ℓ X X') {xMM' : M}
    (hxMM' : IsGeometricMoM B X' (fun u v : M ↦ dist u v ^ 2) xMM') :
    dist (X ⟨0, hk.trans_le B.le_n⟩) xMM' ≤
      (1 + Real.sqrt (n : ℝ)) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk.trans_le B.le_n⟩⟩)
          fun i : Fin n ↦ dist (X ⟨0, hk.trans_le B.le_n⟩) (X i) := by
  classical
  have hk_n : 0 < n := hk.trans_le B.le_n
  let O : M := X ⟨0, hk_n⟩
  let D_O : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_n⟩⟩) fun i : Fin n ↦
    dist O (X i)
  change dist O xMM' ≤ (1 + Real.sqrt (n : ℝ)) * D_O
  have hle_D (i : Fin n) : dist O (X i) ≤ D_O :=
    Finset.le_sup' (fun j : Fin n ↦ dist O (X j)) (Finset.mem_univ i)
  have hD_nonneg : 0 ≤ D_O :=
    (dist_nonneg (x := O) (y := X ⟨0, hk_n⟩)).trans (hle_D ⟨0, hk_n⟩)
  let U : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ ∀ i ∈ B.blocks j, X i = X' i
  let Bbad : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ ¬ ∀ i ∈ B.blocks j, X i = X' i
  let C : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i ≠ X' i
  have hC : C.card ≤ ℓ := by convert isCorruptedAtMost_iff'.mp hcorr
  have hBbad_le : Bbad.card ≤ ℓ := by
    let f : Fin k → Fin n := fun j ↦
      if hj : ∃ i ∈ B.blocks j, X i ≠ X' i then Classical.choose hj else ⟨0, hk_n⟩
    have hf_spec {j : Fin k} (hj : ∃ i ∈ B.blocks j, X i ≠ X' i) :
        f j ∈ B.blocks j ∧ X (f j) ≠ X' (f j) := by
      dsimp only [f]
      rw [dite_eq_left hj]
      exact Classical.choose_spec hj
    have hf_mem : ∀ j ∈ Bbad, f j ∈ C := by
      intro j hj
      have hj' : ∃ i ∈ B.blocks j, X i ≠ X' i := by
        simpa [Bbad] using (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_spec hj').2⟩
    have hf_inj : Set.InjOn f (Bbad : Set (Fin k)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : ∃ i ∈ B.blocks j₁, X i ≠ X' i := by
        simpa [Bbad] using (Finset.mem_filter.mp hj₁).2
      have h2 : ∃ i ∈ B.blocks j₂, X i ≠ X' i := by
        simpa [Bbad] using (Finset.mem_filter.mp hj₂).2
      by_contra hne
      exact Finset.disjoint_left.mp (B.pairwise_disjoint hne)
        (hf_spec h1).1 (heq ▸ (hf_spec h2).1)
    exact (Finset.card_le_card_of_injOn f hf_mem hf_inj).trans hC
  have hU_maj : k < 2 * U.card := by
    have hsum : U.card + Bbad.card = k := by
      simpa [U, Bbad] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (p := fun j ↦ ∀ i ∈ B.blocks j, X i = X' i)
    have h2ℓ : 2 * ℓ < k := by omega
    omega
  have hblock_eq {j : Fin k} (hj : j ∈ U) (z : M) :
      blockObjective B X' (fun u v ↦ dist u v ^ 2) j z =
        blockObjective B X (fun u v ↦ dist u v ^ 2) j z := by
    have hfun : ∀ i ∈ B.blocks j, X i = X' i := (Finset.mem_filter.mp hj).2
    rw [blockObjective_apply, blockObjective_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hfun i hi]
  have hO_bound (l : Fin k) :
      blockObjective B X (fun u v ↦ dist u v ^ 2) l O ≤ D_O ^ 2 := by
    rw [blockObjective_apply]
    have hcard_pos : (0 : ℝ) < (B.blocks l).card := Nat.cast_pos.mpr (B.card_pos l)
    have hsum_le : ∑ i ∈ B.blocks l, dist O (X i) ^ 2 ≤ ((B.blocks l).card : ℝ) * D_O ^ 2 := by
      calc
        ∑ i ∈ B.blocks l, dist O (X i) ^ 2
            ≤ ∑ _i ∈ B.blocks l, D_O ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hle_D i) 2
        _ = ((B.blocks l).card : ℝ) * D_O ^ 2 := by simp
    calc
      ((B.blocks l).card : ℝ)⁻¹ * ∑ i ∈ B.blocks l, dist O (X i) ^ 2
          ≤ ((B.blocks l).card : ℝ)⁻¹ * (((B.blocks l).card : ℝ) * D_O ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = D_O ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have hr_O : defeatingRadius B X' (fun u v ↦ dist u v ^ 2) 1 O ≤
      (1 + Real.sqrt (n : ℝ)) * D_O := by
    rw [defeatingRadius_def]
    have hne_reg : (defeatingRegion B X' (fun u v ↦ dist u v ^ 2) 1 O).Nonempty :=
      ⟨O, mem_defeatingRegion.mpr (by rw [← defeats_def]; exact defeats_self B X' _ hk O)⟩
    refine Metric.circumradius_le hne_reg fun a ha ↦ ?_
    rw [mem_defeatingRegion, defeatsByFraction_iff_nat] at ha
    let S₁ := Finset.univ.filter fun j : Fin k ↦
      blockObjective B X' (fun u v ↦ dist u v ^ 2) j a ≤
        1 * blockObjective B X' (fun u v ↦ dist u v ^ 2) j O
    have hunion : (S₁ ∪ U).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hinter : 0 < (S₁ ∩ U).card := by
      have hcard := Finset.card_union_add_card_inter S₁ U
      have hS1 : k < 2 * S₁.card := ha
      omega
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hinter
    obtain ⟨hlS, hlU⟩ := Finset.mem_inter.mp hl
    have hla : blockObjective B X (fun u v ↦ dist u v ^ 2) l a ≤ D_O ^ 2 := by
      have h1 := (Finset.mem_filter.mp hlS).2
      rw [one_mul, hblock_eq hlU a, hblock_eq hlU O] at h1
      exact h1.trans (hO_bound l)
    obtain ⟨i₀, hi₀⟩ := B.nonempty l
    have hcard_pos : (0 : ℝ) < (B.blocks l).card := Nat.cast_pos.mpr (B.card_pos l)
    have hcard_le_n : ((B.blocks l).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (B.blocks l)).trans_eq (Fintype.card_fin n)
    have hdist_sq : dist a (X i₀) ^ 2 ≤ (Real.sqrt (n : ℝ) * D_O) ^ 2 := by
      have hsingle : dist a (X i₀) ^ 2 ≤ ∑ i ∈ B.blocks l, dist a (X i) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ dist a (X i) ^ 2) (fun _ _ ↦ sq_nonneg _) hi₀
      have hsum_eq : ∑ i ∈ B.blocks l, dist a (X i) ^ 2 =
          ((B.blocks l).card : ℝ) * blockObjective B X (fun u v ↦ dist u v ^ 2) l a := by
        rw [blockObjective_apply, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
      calc
        dist a (X i₀) ^ 2
            ≤ ((B.blocks l).card : ℝ) * blockObjective B X (fun u v ↦ dist u v ^ 2) l a :=
          hsingle.trans_eq hsum_eq
        _ ≤ ((B.blocks l).card : ℝ) * D_O ^ 2 := mul_le_mul_of_nonneg_left hla hcard_pos.le
        _ ≤ (n : ℝ) * D_O ^ 2 := mul_le_mul_of_nonneg_right hcard_le_n (sq_nonneg D_O)
        _ = (Real.sqrt (n : ℝ) * D_O) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hdist_i₀ : dist a (X i₀) ≤ Real.sqrt (n : ℝ) * D_O := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hD_nonneg,
        dist_nonneg (x := a) (y := X i₀)]
    calc
      dist O a ≤ dist O (X i₀) + dist (X i₀) a := dist_triangle O (X i₀) a
      _ = dist O (X i₀) + dist a (X i₀) := by rw [dist_comm (X i₀) a]
      _ ≤ D_O + Real.sqrt (n : ℝ) * D_O := add_le_add (hle_D i₀) hdist_i₀
      _ = (1 + Real.sqrt (n : ℝ)) * D_O := by ring
  have hr_xMM' : defeatingRadius B X' (fun u v ↦ dist u v ^ 2) 1 xMM' ≤
      (1 + Real.sqrt (n : ℝ)) * D_O :=
    ((isGeometricMoM_iff.mp hxMM').2 O
      (isBounded_defeatingRegion_dist_sq B X' hk 1 O)).trans hr_O
  by_cases h_far : 2 * D_O ≤ dist O xMM'
  · have hO_mem : O ∈ defeatingRegion B X' (fun u v ↦ dist u v ^ 2) 1 xMM' := by
      rw [mem_defeatingRegion, defeatsByFraction_iff_nat]
      let S' := Finset.univ.filter fun j : Fin k ↦
        blockObjective B X' (fun u v ↦ dist u v ^ 2) j O ≤
          1 * blockObjective B X' (fun u v ↦ dist u v ^ 2) j xMM'
      have hsub : U ⊆ S' := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        rw [one_mul, blockObjective_apply, blockObjective_apply]
        have hcard_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
          (inv_nonneg.mpr hcard_pos.le)
        have hXi : X i = X' i := (Finset.mem_filter.mp hj).2 i hi
        have hdi : dist O (X' i) ≤ D_O := by rw [← hXi]; exact hle_D i
        have htri := dist_triangle O (X' i) xMM'
        rw [dist_comm (X' i) xMM'] at htri
        have hdist_le : dist O (X' i) ≤ dist xMM' (X' i) := by linarith
        nlinarith [dist_nonneg (x := O) (y := X' i), dist_nonneg (x := xMM') (y := X' i)]
      exact lt_of_lt_of_le hU_maj (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have hdist_le := Metric.dist_le_circumradius (isGeometricMoM_iff.mp hxMM').1 hO_mem xMM'
    rw [← defeatingRadius_def, dist_comm xMM' O] at hdist_le
    exact hdist_le.trans hr_xMM'
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_n
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
    have h2 : 2 * D_O ≤ (1 + Real.sqrt (n : ℝ)) * D_O := by nlinarith
    linarith

/-- If strictly fewer than `(k + 1) / 2 = ⌈k / 2⌉` samples are corrupted, the quadratic
geometric-median-of-means estimator on any pseudometric space does not break down, independently
of the block partition. -/
theorem not_estimatorBreaksAt_lt {M : Type*} [PseudoMetricSpace M]
    {n k : ℕ} (hk : 0 < k) (B : BlockPartition n k) {ℓ : ℕ} (hℓ : ℓ < (k + 1) / 2) :
    ¬ EstimatorBreaksAt B (fun u v : M ↦ dist u v ^ 2) ℓ := by
  intro hbreaks
  rw [estimatorBreaksAt_iff] at hbreaks
  rcases hbreaks with ⟨X, hX⟩
  have hk_n : 0 < n := hk.trans_le B.le_n
  let O : M := X ⟨0, hk_n⟩
  let D_O : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_n⟩⟩) fun i : Fin n ↦
    dist O (X i)
  let R : ℝ := 2 * ((1 + Real.sqrt (n : ℝ)) * D_O)
  rcases hX R with ⟨X', xMM, xMM', hcorr, hxMM, hxMM', hR⟩
  have hself : IsCorruptedAtMost ℓ X X := by
    rw [isCorruptedAtMost_iff']
    simp
  have hx1 := dist_origin_le_of_isGeometricMoM hk B hℓ hself hxMM
  have hx2 := dist_origin_le_of_isGeometricMoM hk B hℓ hcorr hxMM'
  have htri : dist xMM xMM' ≤ dist O xMM + dist O xMM' := by
    rw [dist_comm O xMM]
    exact dist_triangle xMM O xMM'
  linarith

/-- On any unbounded $\mathrm{CAT}(0)$ metric space and for any `BlockPartition n k` with $k > 0$,
corrupting `(k + 1) / 2 = ⌈k / 2⌉` samples breaks the quadratic geometric-median-of-means
estimator. -/
theorem estimatorBreaksAt_ceil_half {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] {n k : ℕ} (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set M))
    (hk : 0 < k) (B : BlockPartition n k) :
    EstimatorBreaksAt B (fun u v : M ↦ dist u v ^ 2) ((k + 1) / 2) := by
  classical
  obtain ⟨O⟩ := nonempty_of_not_isBounded_univ hunbdd
  let X : Fin n → M := fun _ ↦ O
  have hreg_O : defeatingRegion B X (fun u v : M ↦ dist u v ^ 2) 1 O = {O} := by
    ext a
    simp only [Set.mem_singleton_iff]
    constructor
    · intro ha
      rw [mem_defeatingRegion, defeatsByFraction_iff_nat] at ha
      have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦
          blockObjective B X (fun u v : M ↦ dist u v ^ 2) j a ≤
            1 * blockObjective B X (fun u v : M ↦ dist u v ^ 2) j O).card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      have hj_le := (Finset.mem_filter.mp hj).2
      have hcard_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
      have hobj (z : M) : blockObjective B X (fun u v : M ↦ dist u v ^ 2) j z = dist z O ^ 2 := by
        rw [blockObjective_apply]
        simp only [X, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', one_mul]
      rw [hobj a, hobj O, dist_self, zero_pow two_ne_zero, mul_zero] at hj_le
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj_le (sq_nonneg _)))
    · rintro rfl
      rw [mem_defeatingRegion, ← defeats_def]
      exact defeats_self B X _ hk a
  have hX_mom : IsGeometricMoM B X (fun u v : M ↦ dist u v ^ 2) O := by
    rw [isGeometricMoM_iff]
    refine ⟨isBounded_defeatingRegion_dist_sq B X hk 1 O, fun x _ ↦ ?_⟩
    rw [defeatingRadius_def, hreg_O, Metric.circumradius_singleton, dist_self]
    exact defeatingRadius_nonneg B X _ 1 x
  rw [estimatorBreaksAt_iff]
  refine ⟨X, fun R ↦ ?_⟩
  let L : ℕ := (k + 1) / 2
  have hL_le : L ≤ k := by omega
  let M_max : ℕ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun j : Fin k ↦
    (B.blocks j).card
  have hm_pos (j : Fin k) : 0 < (B.blocks j).card := B.card_pos j
  have hm_le (j : Fin k) : (B.blocks j).card ≤ M_max :=
    Finset.le_sup' (fun j : Fin k ↦ (B.blocks j).card) (Finset.mem_univ j)
  have hM_pos : 0 < M_max := (hm_pos ⟨0, hk⟩).trans_le (hm_le ⟨0, hk⟩)
  have hM_posR : (0 : ℝ) < (M_max : ℝ) := Nat.cast_pos.mpr hM_pos
  have hnot_sub : ¬ (Set.univ : Set M) ⊆ Metric.closedBall O ((M_max : ℝ) * max R 0) :=
    fun hsub ↦ hunbdd ((Metric.isBounded_iff_subset_closedBall O).mpr
      ⟨(M_max : ℝ) * max R 0, hsub⟩)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨y, -, hy_not⟩ := hnot_sub
  rw [Metric.mem_closedBall', not_le] at hy_not
  let D : ℝ := dist O y
  have hD_gt : (M_max : ℝ) * max R 0 < D := hy_not
  have hD_pos : 0 < D := lt_of_le_of_lt (mul_nonneg hM_posR.le (le_max_right R 0)) hD_gt
  let γ : ℝ → M := TauCeti.catZeroGeodesic O y
  have hγ : TauCeti.IsGeodesicSegment γ O y := TauCeti.isGeodesicSegment_catZeroGeodesic O y
  let u : M := γ ((1 : ℝ) / (M_max : ℝ))
  have h1M_mem : (1 : ℝ) / (M_max : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨one_div_nonneg.mpr hM_posR.le, div_le_one_of_le₀ (by exact_mod_cast hM_pos) hM_posR.le⟩
  have hdist_Ou : dist O u = D / (M_max : ℝ) := by
    rw [hγ.dist_source_apply h1M_mem, one_div, inv_mul_eq_div]
  have hR_lt : R < dist O u := by
    rw [hdist_Ou, lt_div_iff₀ hM_posR]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left R 0) hM_posR.le) (by linarith)
  let rep : Fin k → Fin n := fun j ↦ Classical.choose (B.nonempty j)
  have rep_mem (j : Fin k) : rep j ∈ B.blocks j := Classical.choose_spec (B.nonempty j)
  have rep_inj : Function.Injective rep := by
    intro j₁ j₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (B.pairwise_disjoint hne) (rep_mem j₁) (heq ▸ rep_mem j₂)
  let J_corr : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.1 < L
  let xtilde : Fin k → M := fun j ↦ γ (((B.blocks j).card : ℝ) / (M_max : ℝ))
  let X' : Fin n → M := fun i ↦
    if h : ∃ j ∈ J_corr, rep j = i then xtilde (Classical.choose h) else O
  have hcorr : IsCorruptedAtMost L X X' := by
    rw [isCorruptedAtMost_iff']
    have hsub : (Finset.univ.filter fun i : Fin n ↦ X i ≠ X' i) ⊆ J_corr.image rep := by
      intro i hi
      have hne : O ≠ X' i := (Finset.mem_filter.mp hi).2
      by_contra hnot
      have hno : ¬ ∃ j ∈ J_corr, rep j = i :=
        fun ⟨j, hj, heq⟩ ↦ hnot (Finset.mem_image.mpr ⟨j, hj, heq⟩)
      exact hne (by simp [X', hno])
    have hJ_le : J_corr.card ≤ L := by
      have hinj : Set.InjOn Fin.val (J_corr : Set (Fin k)) := fun _ _ _ _ h ↦ Fin.ext h
      have himg : ∀ j ∈ J_corr, j.1 ∈ Finset.range L :=
        fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      exact (Finset.card_le_card_of_injOn Fin.val himg hinj).trans_eq (Finset.card_range L)
    convert ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hJ_le
  have hX'_rep {j : Fin k} (hj : j ∈ J_corr) : X' (rep j) = xtilde j := by
    have hex : ∃ j' ∈ J_corr, rep j' = rep j := ⟨j, hj, rfl⟩
    dsimp only [X']
    rw [dite_eq_left hex]
    congr 1
    exact rep_inj (Classical.choose_spec hex).2
  have hX'_other {j : Fin k} {i : Fin n} (hi : i ∈ B.blocks j) (hine : i ≠ rep j) :
      X' i = O := by
    have hno : ¬ ∃ j' ∈ J_corr, rep j' = i := by
      rintro ⟨j', _, heq⟩
      have hj' : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (B.pairwise_disjoint hne) (heq ▸ rep_mem j') hi
      exact hine (by rw [← heq, hj'])
    dsimp only [X']
    rw [dite_eq_right hno]
  have hblock_X' {j : Fin k} (hj : j ∈ J_corr) (z : M) :
      blockObjective B X' (fun p q ↦ dist p q ^ 2) j z =
        (1 / ((B.blocks j).card : ℝ)) * dist (xtilde j) z ^ 2 +
          (1 - 1 / ((B.blocks j).card : ℝ)) * dist O z ^ 2 := by
    rw [blockObjective_apply]
    have hm_posR : (0 : ℝ) < ((B.blocks j).card : ℝ) := Nat.cast_pos.mpr (hm_pos j)
    have herase : ∑ i ∈ B.blocks j, dist z (X' i) ^ 2 =
        dist z (X' (rep j)) ^ 2 + ∑ i ∈ (B.blocks j).erase (rep j), dist z (X' i) ^ 2 :=
      (Finset.add_sum_erase (B.blocks j) (fun i ↦ dist z (X' i) ^ 2) (rep_mem j)).symm
    have hsum_erase : ∑ i ∈ (B.blocks j).erase (rep j), dist z (X' i) ^ 2 =
        (((B.blocks j).card : ℝ) - 1) * dist z O ^ 2 := by
      have hcongr : ∑ i ∈ (B.blocks j).erase (rep j), dist z (X' i) ^ 2 =
          ∑ _i ∈ (B.blocks j).erase (rep j), dist z O ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_erase] at hi
        rw [hX'_other hi.2 hi.1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (rep_mem j), nsmul_eq_mul,
        Nat.cast_sub (hm_pos j), Nat.cast_one]
    rw [herase, hX'_rep hj, hsum_erase, dist_comm z (xtilde j), dist_comm z O]
    field_simp [hm_posR.ne']
  have hcn_block {j : Fin k} (hj : j ∈ J_corr) (x : M) :
      dist x u ^ 2 ≤
        blockObjective B X' (fun p q ↦ dist p q ^ 2) j x -
          blockObjective B X' (fun p q ↦ dist p q ^ 2) j u := by
    let mj : ℕ := (B.blocks j).card
    have hmj_posR : (0 : ℝ) < (mj : ℝ) := Nat.cast_pos.mpr (hm_pos j)
    have hmj_ge1 : (1 : ℝ) ≤ (mj : ℝ) := by exact_mod_cast hm_pos j
    have htj_mem : (mj : ℝ) / (M_max : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hmj_posR.le hM_posR.le,
        div_le_one_of_le₀ (by exact_mod_cast hm_le j) hM_posR.le⟩
    have hsj_mem : (1 : ℝ) / (mj : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨one_div_nonneg.mpr hmj_posR.le, div_le_one_of_le₀ hmj_ge1 hmj_posR.le⟩
    have hdist_Oxj : dist O (xtilde j) = ((mj : ℝ) / (M_max : ℝ)) * D :=
      hγ.dist_source_apply htj_mem
    have hdist_xju : dist (xtilde j) u = (((mj : ℝ) - 1) / (M_max : ℝ)) * D := by
      have heq := hγ.dist_eq ((mj : ℝ) / (M_max : ℝ)) htj_mem ((1 : ℝ) / (M_max : ℝ)) h1M_mem
      have hnonneg : 0 ≤ (mj : ℝ) / (M_max : ℝ) - (1 : ℝ) / (M_max : ℝ) :=
        sub_nonneg.mpr (div_le_div_of_nonneg_right hmj_ge1 hM_posR.le)
      rw [heq, abs_of_nonneg hnonneg, sub_div]
    let γ_j : ℝ → M := TauCeti.catZeroGeodesic O (xtilde j)
    have hγ_j : TauCeti.IsGeodesicSegment γ_j O (xtilde j) :=
      TauCeti.isGeodesicSegment_catZeroGeodesic O (xtilde j)
    have hγ_j_eq : γ_j (1 / (mj : ℝ)) = u := by
      have hcn := catZero_cn_inequality hγ_j u hsj_mem
      rw [hdist_Ou, hdist_xju, hdist_Oxj] at hcn
      have hrhs : (1 - 1 / (mj : ℝ)) * (D / (M_max : ℝ)) ^ 2 +
          1 / (mj : ℝ) * (((mj : ℝ) - 1) / (M_max : ℝ) * D) ^ 2 -
          1 / (mj : ℝ) * (1 - 1 / (mj : ℝ)) * ((mj : ℝ) / (M_max : ℝ) * D) ^ 2 = 0 := by
        field_simp
        ring
      rw [hrhs] at hcn
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcn (sq_nonneg _)))
    have hcn_x := catZero_cn_inequality hγ_j x hsj_mem
    rw [hγ_j_eq, dist_comm u x, hdist_Oxj] at hcn_x
    have hu_obj : blockObjective B X' (fun p q ↦ dist p q ^ 2) j u =
        (1 / (mj : ℝ)) * (1 - 1 / (mj : ℝ)) * (((mj : ℝ) / (M_max : ℝ)) * D) ^ 2 := by
      rw [hblock_X' hj u, hdist_xju, hdist_Ou]
      dsimp only [mj]
      field_simp [Nat.cast_ne_zero.mpr (hm_pos j).ne']
      ring
    rw [hblock_X' hj x, hu_obj]
    linarith
  have hreg_u : defeatingRegion B X' (fun p q ↦ dist p q ^ 2) 1 u = {u} := by
    ext a
    simp only [Set.mem_singleton_iff]
    constructor
    · intro ha
      rw [mem_defeatingRegion, defeatsByFraction_iff_nat] at ha
      let S' := Finset.univ.filter fun j : Fin k ↦
        blockObjective B X' (fun p q ↦ dist p q ^ 2) j a ≤
          1 * blockObjective B X' (fun p q ↦ dist p q ^ 2) j u
      have hL_card : L ≤ J_corr.card := by
        let g : Fin L → Fin k := fun r ↦ ⟨r.1, lt_of_lt_of_le r.isLt hL_le⟩
        have hg_mem : ∀ r ∈ (Finset.univ : Finset (Fin L)), g r ∈ J_corr :=
          fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
        have hg_inj : Set.InjOn g (Finset.univ : Finset (Fin L)) :=
          fun r₁ _ r₂ _ h ↦ Fin.ext (Fin.mk.inj h)
        have hle := Finset.card_le_card_of_injOn g hg_mem hg_inj
        simpa using hle
      have hunion : (S' ∪ J_corr).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hinter : 0 < (S' ∩ J_corr).card := by
        have hcard := Finset.card_union_add_card_inter S' J_corr
        have hS' : k < 2 * S'.card := ha
        have h2L : k ≤ 2 * L := by omega
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hinter
      obtain ⟨hjS, hjJ⟩ := Finset.mem_inter.mp hj
      have hobj_le := (Finset.mem_filter.mp hjS).2
      rw [one_mul] at hobj_le
      have hsq_le : dist a u ^ 2 ≤ 0 := by linarith [hcn_block hjJ a]
      exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
    · rintro rfl
      rw [mem_defeatingRegion, ← defeats_def]
      exact defeats_self B X' _ hk u
  have hX'_mom : IsGeometricMoM B X' (fun p q : M ↦ dist p q ^ 2) u := by
    rw [isGeometricMoM_iff]
    refine ⟨isBounded_defeatingRegion_dist_sq B X' hk 1 u, fun x _ ↦ ?_⟩
    rw [defeatingRadius_def, hreg_u, Metric.circumradius_singleton, dist_self]
    exact defeatingRadius_nonneg B X' _ 1 x
  exact ⟨X', O, u, hcorr, hX_mom, hX'_mom, hR_lt⟩

/-- Sharp finite-sample breakdown point of the quadratic geometric-median-of-means estimator
in any unbounded $\mathrm{CAT}(0)$ metric space and for any block partition `B : BlockPartition n k`
with $k > 0$: $\varepsilon_n^* = n^{-1} \lceil k / 2 \rceil = (((k + 1) / 2 : \mathbb{N}) :
\mathbb{R}) / n$. -/
theorem mom_breakdown {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    {n k : ℕ} (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set M)) (hk : 0 < k)
    (B : BlockPartition n k) :
    breakdownPoint B (fun u v : M ↦ dist u v ^ 2) = (((k + 1) / 2 : ℕ) : ℝ) / (n : ℝ) :=
  breakdownPoint_eq_of_isLeast B _ (estimatorBreaksAt_ceil_half hunbdd hk B)
    fun _ hℓ ↦ not_estimatorBreaksAt_lt hk B hℓ

/-- Equivalent ceiling formulation of the sharp finite-sample breakdown point:
$\varepsilon_n^* = n^{-1} \lceil k / 2 \rceil$. -/
theorem mom_breakdown_eq_ceil_half {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] {n k : ℕ}
    (hunbdd : ¬ Bornology.IsBounded (Set.univ : Set M)) (hk : 0 < k)
    (B : BlockPartition n k) :
    breakdownPoint B (fun u v : M ↦ dist u v ^ 2) = (Nat.ceil ((k : ℝ) / 2) : ℝ) / (n : ℝ) := by
  rw [mom_breakdown hunbdd hk B, ceil_half_nat_eq]

end Papers.arxiv_2211_17155
