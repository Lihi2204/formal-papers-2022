module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor S. Sergeev, "Notes on the complexity
   of coverings for Kronecker powers of symmetric matrices", arXiv:2212.01776,
   https://arxiv.org/abs/2212.01776. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01776.Synthesis
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kneser–Sierpiński Matrices and General Width-1 Coverings `F_t`, `G_t`

This module formalizes the general Kneser–Sierpiński (disjointness) matrices `D_{2^t}`, their
Kronecker-power representation (`main.tex` eq. `(\ref{D})`, lines 133–145), block-splitting
complexity lifting from `D_{2^t}^{⊗q}` to all `D_{2^n}`, and the general width-1 greedy and
column coverings `F_t`, `G_t` with their exact spectral-weight, characteristic-function, and
quality-coefficient formulas (`main.tex` Section 3, lines 788–822).

## Main definitions

* `Papers.arxiv_2212_01776.kneserBase` and `Papers.arxiv_2212_01776.kneserSierpinskiMatrix`:
  the Kneser–Sierpiński matrices `D_2` and `D_{2^t}`.
* `Papers.arxiv_2212_01776.binomTailSum`: binomial tail sum `s(m, k) = ∑_{j=k}^m C(m, j)`.
* `Papers.arxiv_2212_01776.greedyCovering` (`F_t`) and
  `Papers.arxiv_2212_01776.columnCovering` (`G_t`).

## Main results

* `Papers.arxiv_2212_01776.kneserSierpinskiMatrix_eq_reindex_kroneckerPow`: `D_{2^t} ≅ D_2^{⊗t}`.
* `Papers.arxiv_2212_01776.kneserSierpinskiMatrix_lift_of_block`: lifts an upper bound on
  `D_{2^t}^{⊗q}` to all `D_{2^n}` (`n : ℕ`).
* `Papers.arxiv_2212_01776.isCovering_sum_greedyCovering` and
  `Papers.arxiv_2212_01776.coveringSpectralWeight_greedyCovering`: `F_t` is a `SUM`-covering
  with `σ(F_t) = ∑_{k=0}^{⌊t/2⌋} C(t, k) (√s(t - k, k) + √s(t - k, k + 1))`.
* `Papers.arxiv_2212_01776.coveringSpectralWeight_columnCovering` and
  `Papers.arxiv_2212_01776.muCoeff_columnCovering`: `σ(G_t) = (√2 + 1)^t` and
  `μ_{G_t} = (2 / (√2 + 1))^t`.
-/

public section

namespace Papers.arxiv_2212_01776

open Finset Matrix

/-! ### Kneser–Sierpiński (disjointness) matrices `D_{2^t}` (`main.tex` lines 133–145) -/

/-- The `2 × 2` base disjointness matrix `D_2 = [[1, 1], [1, 0]]` (`main.tex` eq. `(\ref{D})`). -/
@[expose] def kneserBase : Matrix (Fin 2) (Fin 2) Bool :=
  Matrix.of fun i j ↦ decide (¬ (i = 1 ∧ j = 1))

/-- The `2^t × 2^t` Kneser–Sierpiński (disjointness) matrix `D_{2^t}`, indexed by subsets of
`Fin t` with `D[u, v] = 1 ↔ Disjoint u v` (`main.tex` lines 135–139). -/
@[expose] def kneserSierpinskiMatrix (t : ℕ) : Matrix (Finset (Fin t)) (Finset (Fin t)) Bool :=
  Matrix.of fun u v ↦ decide (Disjoint u v)

/-- `D_{2^t}` is symmetric for every `t`. -/
theorem isSymm_kneserSierpinskiMatrix (t : ℕ) : (kneserSierpinskiMatrix t).IsSymm := by
  ext u v
  simp [kneserSierpinskiMatrix, disjoint_comm]

/-- Canonical indicator bijection `Finset (Fin t) ≃ (Fin t → Fin 2)`. -/
def finsetEquivFinBool (t : ℕ) : Finset (Fin t) ≃ (Fin t → Fin 2) where
  toFun u i := if i ∈ u then 1 else 0
  invFun f := univ.filter fun i ↦ f i = 1
  left_inv u := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i ∈ u
    · simp [hi]
    · simp [hi]
  right_inv f := by
    funext i
    simp only [mem_filter, mem_univ, true_and]
    match h : f i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp

/-- `D_{2^t}` is isomorphic by simultaneous row/column reindexing to `D_2^{⊗t}`
(`main.tex` eq. `(\ref{D})`, lines 140–145). -/
theorem kneserSierpinskiMatrix_eq_reindex_kroneckerPow (t : ℕ) :
    kneserSierpinskiMatrix t =
      Matrix.reindex (finsetEquivFinBool t).symm (finsetEquivFinBool t).symm
        (kroneckerPowBool kneserBase t) := by
  ext u v
  rw [Bool.eq_iff_iff]
  simp only [kneserSierpinskiMatrix, Matrix.of_apply, decide_eq_true_eq, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, kroneckerPowBool_apply, kneserBase,
    finsetEquivFinBool, Equiv.coe_fn_mk, Finset.disjoint_left]
  refine forall_congr' fun i ↦ ?_
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp [hu, hv]

private def splitIndexEquiv (t q rem : ℕ) : (Fin q × Fin t) ⊕ Fin rem ≃ Fin (q * t + rem) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin rem))).trans finSumFinEquiv

private def splitFinsetEquiv (t q rem : ℕ) :
    ((Fin q → Finset (Fin t)) × Finset (Fin rem)) ≃ Finset (Fin (q * t + rem)) where
  toFun p :=
    univ.filter fun k ↦
      Sum.elim (fun ji : Fin q × Fin t ↦ decide (ji.2 ∈ p.1 ji.1))
        (fun i : Fin rem ↦ decide (i ∈ p.2)) ((splitIndexEquiv t q rem).symm k) = true
  invFun u :=
    (fun j ↦ univ.filter fun i ↦ splitIndexEquiv t q rem (Sum.inl (j, i)) ∈ u,
      univ.filter fun i ↦ splitIndexEquiv t q rem (Sum.inr i) ∈ u)
  left_inv p := by
    ext j i
    · simp
    · simp
  right_inv u := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    cases h : (splitIndexEquiv t q rem).symm k with
    | inl ji =>
      rcases ji with ⟨j, i⟩
      have hk : splitIndexEquiv t q rem (Sum.inl (j, i)) = k := by
        simpa [h] using (splitIndexEquiv t q rem).apply_symm_apply k
      simp [hk]
    | inr i =>
      have hk : splitIndexEquiv t q rem (Sum.inr i) = k := by
        simpa [h] using (splitIndexEquiv t q rem).apply_symm_apply k
      simp [hk]

private theorem kneserSierpinskiMatrix_split_eq (t q rem : ℕ) :
    kneserSierpinskiMatrix (q * t + rem) =
      Matrix.reindex (splitFinsetEquiv t q rem) (splitFinsetEquiv t q rem)
        (kroneckerBool (kroneckerPowBool (kneserSierpinskiMatrix t) q)
          (kneserSierpinskiMatrix rem)) := by
  ext u v
  rw [Bool.eq_iff_iff]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change decide (Disjoint u v) = true ↔ _
  rcases hpu : (splitFinsetEquiv t q rem).symm u with ⟨fu, ru⟩
  rcases hpv : (splitFinsetEquiv t q rem).symm v with ⟨fv, rv⟩
  rw [kroneckerBool_apply, Bool.and_eq_true, kroneckerPowBool_apply]
  simp only [kneserSierpinskiMatrix, Matrix.of_apply, decide_eq_true_eq, Finset.disjoint_left]
  have hfu : ∀ j i, i ∈ fu j ↔ splitIndexEquiv t q rem (Sum.inl (j, i)) ∈ u := by
    intro j i
    have h1 := congrFun (congrArg Prod.fst hpu) j
    have h2 : i ∈ fu j ↔ i ∈ ((splitFinsetEquiv t q rem).symm u).1 j := by rw [h1]
    simpa [splitFinsetEquiv] using h2
  have hru : ∀ i, i ∈ ru ↔ splitIndexEquiv t q rem (Sum.inr i) ∈ u := by
    intro i
    have h1 := congrArg Prod.snd hpu
    have h2 : i ∈ ru ↔ i ∈ ((splitFinsetEquiv t q rem).symm u).2 := by rw [h1]
    simpa [splitFinsetEquiv] using h2
  have hfv : ∀ j i, i ∈ fv j ↔ splitIndexEquiv t q rem (Sum.inl (j, i)) ∈ v := by
    intro j i
    have h1 := congrFun (congrArg Prod.fst hpv) j
    have h2 : i ∈ fv j ↔ i ∈ ((splitFinsetEquiv t q rem).symm v).1 j := by rw [h1]
    simpa [splitFinsetEquiv] using h2
  have hrv : ∀ i, i ∈ rv ↔ splitIndexEquiv t q rem (Sum.inr i) ∈ v := by
    intro i
    have h1 := congrArg Prod.snd hpv
    have h2 : i ∈ rv ↔ i ∈ ((splitFinsetEquiv t q rem).symm v).2 := by rw [h1]
    simpa [splitFinsetEquiv] using h2
  constructor
  · intro huv
    exact ⟨fun j i hi hv_in ↦ huv ((hfu j i).mp hi) ((hfv j i).mp hv_in),
      fun i hi hv_in ↦ huv ((hru i).mp hi) ((hrv i).mp hv_in)⟩
  · rintro ⟨h1, h2⟩ k hku hkv
    cases h : (splitIndexEquiv t q rem).symm k with
    | inl ji =>
      rcases ji with ⟨j, i⟩
      have hk : splitIndexEquiv t q rem (Sum.inl (j, i)) = k := by
        simpa [h] using (splitIndexEquiv t q rem).apply_symm_apply k
      exact h1 j ((hfu j i).mpr (hk.symm ▸ hku)) ((hfv j i).mpr (hk.symm ▸ hkv))
    | inr i =>
      have hk : splitIndexEquiv t q rem (Sum.inr i) = k := by
        simpa [h] using (splitIndexEquiv t q rem).apply_symm_apply k
      exact h2 ((hru i).mpr (hk.symm ▸ hku)) ((hrv i).mpr (hk.symm ▸ hkv))

private noncomputable def disjointSingletons (rem : ℕ) :
    Finset (Rectangle (Finset (Fin rem)) (Finset (Fin rem))) := by
  classical
  exact ((univ : Finset (Finset (Fin rem) × Finset (Fin rem))).filter
    fun p ↦ Disjoint p.1 p.2).image fun p ↦ Rectangle.singleton p.1 p.2

private theorem isCovering_disjointSingletons (mode : CoveringMode) (rem : ℕ) :
    IsCovering mode (kneserSierpinskiMatrix rem) (disjointSingletons rem) := by
  classical
  suffices h : IsCovering .sum (kneserSierpinskiMatrix rem) (disjointSingletons rem) from
    h.of_sum mode
  intro u v
  rw [countCover_eq_sum]
  unfold disjointSingletons
  have hinj : Function.Injective
      (fun p : Finset (Fin rem) × Finset (Fin rem) ↦ Rectangle.singleton p.1 p.2) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hr := congrArg Rectangle.rows h
    have hc := congrArg Rectangle.cols h
    simp only [Rectangle.singleton_rows, Rectangle.singleton_cols, singleton_inj] at hr hc
    exact Prod.ext hr hc
  rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
  by_cases huv : Disjoint u v
  · rw [Finset.sum_eq_single (u, v)]
    · simp [kneserSierpinskiMatrix, huv]
    · intro p _ hne
      split_ifs with hmem
      · simp only [Rectangle.singleton_rows, Rectangle.singleton_cols, mem_singleton] at hmem
        exact absurd (Prod.ext hmem.1.symm hmem.2.symm) hne
      · rfl
    · intro hnot
      exact absurd (mem_filter.mpr ⟨mem_univ (u, v), huv⟩) hnot
  · have h0 : (kneserSierpinskiMatrix rem u v).toNat = 0 := by
      simp [kneserSierpinskiMatrix, huv]
    rw [h0]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [mem_filter] at hp
    split_ifs with hmem
    · simp only [Rectangle.singleton_rows, Rectangle.singleton_cols, mem_singleton] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact absurd hp.2 huv
    · rfl

private theorem card_disjointSingletons_le (rem : ℕ) :
    (disjointSingletons rem).card ≤ 4 ^ rem := by
  classical
  unfold disjointSingletons
  calc _ ≤ ((univ : Finset (Finset (Fin rem) × Finset (Fin rem))).filter
        fun p ↦ Disjoint p.1 p.2).card := card_image_le
    _ ≤ (univ : Finset (Finset (Fin rem) × Finset (Fin rem))).card := card_filter_le _ _
    _ = 4 ^ rem := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
        norm_num

/-- Lifting a block complexity bound on `D_{2^t}^{⊗q}` to all powers `D_{2^n}` (`n : ℕ`). -/
theorem kneserSierpinskiMatrix_lift_of_block {mode : CoveringMode} {t : ℕ} (ht : 1 ≤ t)
    {α C₀ : ℝ} (hα : 0 ≤ α) (hC₀ : 0 < C₀)
    (hblock : ∀ q : ℕ,
      (matrixComplexity mode (kroneckerPowBool (kneserSierpinskiMatrix t) q) : ℝ) ≤
        C₀ * (((Fintype.card (Finset (Fin t)) ^ q : ℕ) : ℝ)) ^ α) :
    ∃ C > 0, ∀ n : ℕ,
      (matrixComplexity mode (kneserSierpinskiMatrix n) : ℝ) ≤
        C * ((2 ^ n : ℕ) : ℝ) ^ α := by
  classical
  refine ⟨(4 ^ t : ℝ) * C₀, mul_pos (by positivity) hC₀, fun n ↦ ?_⟩
  set q := n / t
  set rem := n % t
  have hn_eq : q * t + rem = n := by
    have := Nat.div_add_mod n t
    rw [Nat.mul_comm] at this
    exact this
  have hrem_lt : rem < t := Nat.mod_lt n (by omega)
  have hsplit : matrixComplexity mode (kneserSierpinskiMatrix n) =
      matrixComplexity mode
        (kroneckerBool (kroneckerPowBool (kneserSierpinskiMatrix t) q)
          (kneserSierpinskiMatrix rem)) := by
    have hEq0 : matrixComplexity mode (kneserSierpinskiMatrix n) =
        matrixComplexity mode (kneserSierpinskiMatrix (q * t + rem)) := by
      rw [hn_eq]
    rw [hEq0, kneserSierpinskiMatrix_split_eq t q rem, matrixComplexity_reindex]
  obtain ⟨F, hFcov, hFw⟩ :=
    exists_optimal_covering mode (kroneckerPowBool (kneserSierpinskiMatrix t) q)
  have hkr_cov : IsCovering mode
      (kroneckerBool (kroneckerPowBool (kneserSierpinskiMatrix t) q)
        (kneserSierpinskiMatrix rem))
      (kroneckerCovering F (disjointSingletons rem)) :=
    hFcov.kroneckerCovering (isCovering_disjointSingletons mode rem)
  have hsing : ∀ R ∈ disjointSingletons rem, R.rows.card = 1 ∧ R.cols.card = 1 := by
    intro R hR
    unfold disjointSingletons at hR
    obtain ⟨p, _, rfl⟩ := mem_image.mp hR
    simp
  have hcomp_le : matrixComplexity mode (kneserSierpinskiMatrix n) ≤
      4 ^ t * matrixComplexity mode (kroneckerPowBool (kneserSierpinskiMatrix t) q) := by
    rw [hsplit]
    have h1 := hkr_cov.matrixComplexity_le
    rw [coveringComplexity_kroneckerCovering_of_singletons F (disjointSingletons rem) hsing,
      hFw] at h1
    have hcard : (disjointSingletons rem).card ≤ 4 ^ t :=
      (card_disjointSingletons_le rem).trans (Nat.pow_le_pow_right (by norm_num) hrem_lt.le)
    exact h1.trans (Nat.mul_le_mul_right _ hcard)
  have hcard_eq : Fintype.card (Finset (Fin t)) ^ q = 2 ^ (q * t) := by
    rw [Fintype.card_finset, Fintype.card_fin, ← pow_mul, mul_comm]
  have hpow_le : ((2 ^ (q * t) : ℕ) : ℝ) ^ α ≤ ((2 ^ n : ℕ) : ℝ) ^ α := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hα
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : q * t ≤ n)
  have hblk := hblock q
  rw [hcard_eq] at hblk
  calc (matrixComplexity mode (kneserSierpinskiMatrix n) : ℝ)
      ≤ ((4 ^ t * matrixComplexity mode
          (kroneckerPowBool (kneserSierpinskiMatrix t) q) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcomp_le
    _ = (4 ^ t : ℝ) *
          (matrixComplexity mode (kroneckerPowBool (kneserSierpinskiMatrix t) q) : ℝ) := by
        push_cast; ring
    _ ≤ (4 ^ t : ℝ) * (C₀ * ((2 ^ (q * t) : ℕ) : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hblk (by positivity)
    _ ≤ (4 ^ t : ℝ) * (C₀ * ((2 ^ n : ℕ) : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le hC₀.le) (by positivity)
    _ = (4 ^ t : ℝ) * C₀ * ((2 ^ n : ℕ) : ℝ) ^ α := by ring

/-! ### Binomial tail sums `s(m, k)` and greedy coverings `F_t` (`main.tex` lines 790–813) -/

/-- Binomial tail sum `s(m, k) = ∑_{j=k}^m C(m, j)` (`main.tex` line 806). -/
@[expose] def binomTailSum (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc k m, m.choose j

private theorem card_disjoint_filter_ge (t : ℕ) (v : Finset (Fin t)) (k : ℕ) :
    ((univ : Finset (Finset (Fin t))).filter fun u ↦ Disjoint u v ∧ k ≤ u.card).card =
      binomTailSum (t - v.card) k := by
  have hcomp_card : vᶜ.card = t - v.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hset : ((univ : Finset (Finset (Fin t))).filter fun u ↦ Disjoint u v ∧ k ≤ u.card) =
      (Finset.Icc k vᶜ.card).biUnion fun j ↦ vᶜ.powersetCard j := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hdisj, hge⟩
      have hsub : u ⊆ vᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
      exact ⟨u.card, ⟨hge, card_le_card hsub⟩, hsub, rfl⟩
    · rintro ⟨j, ⟨hge, _⟩, hsub, rfl⟩
      exact ⟨Finset.subset_compl_iff_disjoint_right.mp hsub, hge⟩
  rw [hset, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, hcomp_card]
    rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro u hui huj
    rw [mem_powersetCard] at hui huj
    exact hij (hui.2.symm.trans huj.2)

/-- Column rectangle in `F_t` for `v` with `2 |v| ≤ t`: height `s(t - |v|, |v|)`, width `1`. -/
def greedyColRect (t : ℕ) (v : Finset (Fin t)) (hv : 2 * v.card ≤ t) :
    Rectangle (Finset (Fin t)) (Finset (Fin t)) where
  rows := univ.filter fun u ↦ Disjoint u v ∧ v.card ≤ u.card
  cols := {v}
  rows_nonempty := ⟨vᶜ, by
    simp only [mem_filter, mem_univ, true_and, Finset.card_compl, Fintype.card_fin]
    exact ⟨disjoint_compl_left, by omega⟩⟩
  cols_nonempty := singleton_nonempty v

/-- Row rectangle in `F_t` for `u` with `2 |u| + 1 ≤ t`: height `1`, width `s(t - |u|, |u| + 1)`. -/
def greedyRowRect (t : ℕ) (u : Finset (Fin t)) (hu : 2 * u.card + 1 ≤ t) :
    Rectangle (Finset (Fin t)) (Finset (Fin t)) where
  rows := {u}
  cols := univ.filter fun v ↦ Disjoint u v ∧ u.card + 1 ≤ v.card
  rows_nonempty := singleton_nonempty u
  cols_nonempty := ⟨uᶜ, by
    simp only [mem_filter, mem_univ, true_and, Finset.card_compl, Fintype.card_fin]
    exact ⟨disjoint_compl_right, by omega⟩⟩

@[simp] theorem greedyColRect_rows_card (t : ℕ) (v : Finset (Fin t)) (hv : 2 * v.card ≤ t) :
    (greedyColRect t v hv).rows.card = binomTailSum (t - v.card) v.card :=
  card_disjoint_filter_ge t v v.card

@[simp] theorem greedyColRect_cols_card (t : ℕ) (v : Finset (Fin t)) (hv : 2 * v.card ≤ t) :
    (greedyColRect t v hv).cols.card = 1 := by
  simp [greedyColRect]

@[simp] theorem greedyRowRect_rows_card (t : ℕ) (u : Finset (Fin t)) (hu : 2 * u.card + 1 ≤ t) :
    (greedyRowRect t u hu).rows.card = 1 := by
  simp [greedyRowRect]

@[simp] theorem greedyRowRect_cols_card (t : ℕ) (u : Finset (Fin t)) (hu : 2 * u.card + 1 ≤ t) :
    (greedyRowRect t u hu).cols.card = binomTailSum (t - u.card) (u.card + 1) := by
  have heq : ((univ : Finset (Finset (Fin t))).filter fun v ↦ Disjoint u v ∧ u.card + 1 ≤ v.card) =
      ((univ : Finset (Finset (Fin t))).filter fun v ↦ Disjoint v u ∧ u.card + 1 ≤ v.card) := by
    ext v; simp [disjoint_comm]
  change ((univ : Finset (Finset (Fin t))).filter fun v ↦ Disjoint u v ∧ u.card + 1 ≤ v.card).card =
    _
  rw [heq]
  exact card_disjoint_filter_ge t u (u.card + 1)

private noncomputable def greedyColFinset (t : ℕ) :
    Finset (Rectangle (Finset (Fin t)) (Finset (Fin t))) := by
  classical
  exact ((univ : Finset (Finset (Fin t))).filter fun v ↦ 2 * v.card ≤ t).attach.image
    fun ⟨v, hv⟩ ↦ greedyColRect t v (mem_filter.mp hv).2

private noncomputable def greedyRowFinset (t : ℕ) :
    Finset (Rectangle (Finset (Fin t)) (Finset (Fin t))) := by
  classical
  exact ((univ : Finset (Finset (Fin t))).filter fun u ↦ 2 * u.card + 1 ≤ t).attach.image
    fun ⟨u, hu⟩ ↦ greedyRowRect t u (mem_filter.mp hu).2

/-- Greedy width-1 covering `F_t` of `D_{2^t}` (`main.tex` lines 790–812). -/
@[irreducible] noncomputable def greedyCovering (t : ℕ) :
    Finset (Rectangle (Finset (Fin t)) (Finset (Fin t))) := by
  classical
  exact greedyColFinset t ∪ greedyRowFinset t

/-- Every row rectangle `greedyRowRect t u hu` belongs to `greedyCovering t`. -/
theorem greedyRowRect_mem_greedyCovering (t : ℕ) (u : Finset (Fin t)) (hu : 2 * u.card + 1 ≤ t) :
    greedyRowRect t u hu ∈ greedyCovering t := by
  classical
  unfold greedyCovering greedyRowFinset
  exact mem_union_right _
    (mem_image.mpr ⟨⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩, mem_attach _ _, rfl⟩)

private theorem disjoint_greedyCol_greedyRow (t : ℕ) :
    Disjoint (greedyColFinset t) (greedyRowFinset t) := by
  classical
  rw [Finset.disjoint_left]
  intro R hRc hRr
  unfold greedyColFinset at hRc
  unfold greedyRowFinset at hRr
  obtain ⟨⟨v, hv⟩, _, rfl⟩ := mem_image.mp hRc
  obtain ⟨⟨u, hu⟩, _, hEq⟩ := mem_image.mp hRr
  have hrow := congrArg Rectangle.rows hEq
  have hcol := congrArg Rectangle.cols hEq
  have hu_mem : u ∈ (greedyColRect t v (mem_filter.mp hv).2).rows := by
    rw [← hrow]; simp [greedyRowRect]
  have hv_mem : v ∈ (greedyRowRect t u (mem_filter.mp hu).2).cols := by
    rw [hcol]; simp [greedyColRect]
  simp only [greedyColRect, greedyRowRect, mem_filter, mem_univ, true_and] at hu_mem hv_mem
  omega

/-- `F_t` is an exact `SUM`-covering (partition of 1-entries) of `D_{2^t}` (`main.tex` line 803). -/
theorem isCovering_sum_greedyCovering (t : ℕ) :
    IsCovering .sum (kneserSierpinskiMatrix t) (greedyCovering t) := by
  classical
  intro u v
  rw [countCover_eq_sum]
  unfold greedyCovering
  rw [Finset.sum_union (disjoint_greedyCol_greedyRow t)]
  have hcol_inj : Function.Injective (fun x : {v : Finset (Fin t) //
      v ∈ (univ : Finset (Finset (Fin t))).filter fun v ↦ 2 * v.card ≤ t} ↦
      greedyColRect t x.1 (mem_filter.mp x.2).2) := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    have hc := congrArg Rectangle.cols h
    simp only [greedyColRect, singleton_inj] at hc
    exact Subtype.ext hc
  have hrow_inj : Function.Injective (fun x : {u : Finset (Fin t) //
      u ∈ (univ : Finset (Finset (Fin t))).filter fun u ↦ 2 * u.card + 1 ≤ t} ↦
      greedyRowRect t x.1 (mem_filter.mp x.2).2) := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    have hr := congrArg Rectangle.rows h
    simp only [greedyRowRect, singleton_inj] at hr
    exact Subtype.ext hr
  unfold greedyColFinset greedyRowFinset
  rw [Finset.sum_image (fun x _ y _ h ↦ hcol_inj h),
    Finset.sum_image (fun x _ y _ h ↦ hrow_inj h)]
  by_cases huv : Disjoint u v
  · have hsum_le : u.card + v.card ≤ t := by
      have hsub : u ⊆ vᶜ := Finset.subset_compl_iff_disjoint_right.mpr huv
      have hle := card_le_card hsub
      have hv_le : v.card ≤ t := by simpa using card_le_univ v
      rw [Finset.card_compl, Fintype.card_fin] at hle
      omega
    have h1 : (kneserSierpinskiMatrix t u v).toNat = 1 := by simp [kneserSierpinskiMatrix, huv]
    rw [h1]
    by_cases hle : v.card ≤ u.card
    · have hv_ok : v ∈ (univ : Finset (Finset (Fin t))).filter fun w ↦ 2 * w.card ≤ t := by
        simp only [mem_filter, mem_univ, true_and]; omega
      have hcol_sum : (∑ x ∈ ((univ : Finset (Finset (Fin t))).filter
          fun w ↦ 2 * w.card ≤ t).attach,
          if u ∈ (greedyColRect t x.1 (mem_filter.mp x.2).2).rows ∧
              v ∈ (greedyColRect t x.1 (mem_filter.mp x.2).2).cols then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨v, hv_ok⟩]
        · simp [greedyColRect, huv, hle]
        · rintro ⟨w, hw⟩ _ hne
          split_ifs with hmem
          · simp only [greedyColRect, mem_singleton] at hmem
            exact absurd (Subtype.ext hmem.2.symm) hne
          · rfl
        · intro hnot; exact absurd (mem_attach _ _) hnot
      have hrow_sum : (∑ x ∈ ((univ : Finset (Finset (Fin t))).filter
          fun w ↦ 2 * w.card + 1 ≤ t).attach,
          if u ∈ (greedyRowRect t x.1 (mem_filter.mp x.2).2).rows ∧
              v ∈ (greedyRowRect t x.1 (mem_filter.mp x.2).2).cols then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun ⟨w, hw⟩ _ ↦ ?_
        split_ifs with hmem
        · simp only [greedyRowRect, mem_singleton, mem_filter, mem_univ, true_and] at hmem
          rcases hmem with ⟨rfl, _, hlt⟩
          omega
        · rfl
      rw [hcol_sum, hrow_sum]
    · have hu_ok : u ∈ (univ : Finset (Finset (Fin t))).filter fun w ↦ 2 * w.card + 1 ≤ t := by
        simp only [mem_filter, mem_univ, true_and]; omega
      have hcol_sum : (∑ x ∈ ((univ : Finset (Finset (Fin t))).filter
          fun w ↦ 2 * w.card ≤ t).attach,
          if u ∈ (greedyColRect t x.1 (mem_filter.mp x.2).2).rows ∧
              v ∈ (greedyColRect t x.1 (mem_filter.mp x.2).2).cols then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun ⟨w, hw⟩ _ ↦ ?_
        split_ifs with hmem
        · simp only [greedyColRect, mem_singleton, mem_filter, mem_univ, true_and] at hmem
          rcases hmem with ⟨⟨_, hge⟩, rfl⟩
          omega
        · rfl
      have hrow_sum : (∑ x ∈ ((univ : Finset (Finset (Fin t))).filter
          fun w ↦ 2 * w.card + 1 ≤ t).attach,
          if u ∈ (greedyRowRect t x.1 (mem_filter.mp x.2).2).rows ∧
              v ∈ (greedyRowRect t x.1 (mem_filter.mp x.2).2).cols then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨u, hu_ok⟩]
        · simp only [greedyRowRect, mem_singleton, true_and, mem_filter, mem_univ, huv,
            ↓reduceIte, show u.card + 1 ≤ v.card by omega]
        · rintro ⟨w, hw⟩ _ hne
          split_ifs with hmem
          · simp only [greedyRowRect, mem_singleton] at hmem
            exact absurd (Subtype.ext hmem.1.symm) hne
          · rfl
        · intro hnot; exact absurd (mem_attach _ _) hnot
      rw [hcol_sum, hrow_sum]
  · have h0 : (kneserSierpinskiMatrix t u v).toNat = 0 := by simp [kneserSierpinskiMatrix, huv]
    rw [h0]
    have hcol_zero : (∑ x ∈ ((univ : Finset (Finset (Fin t))).filter
        fun w ↦ 2 * w.card ≤ t).attach,
        if u ∈ (greedyColRect t x.1 (mem_filter.mp x.2).2).rows ∧
            v ∈ (greedyColRect t x.1 (mem_filter.mp x.2).2).cols then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun ⟨w, hw⟩ _ ↦ ?_
      split_ifs with hmem
      · simp only [greedyColRect, mem_singleton, mem_filter, mem_univ, true_and] at hmem
        rcases hmem with ⟨⟨hd, _⟩, rfl⟩
        exact absurd hd huv
      · rfl
    have hrow_zero : (∑ x ∈ ((univ : Finset (Finset (Fin t))).filter
        fun w ↦ 2 * w.card + 1 ≤ t).attach,
        if u ∈ (greedyRowRect t x.1 (mem_filter.mp x.2).2).rows ∧
            v ∈ (greedyRowRect t x.1 (mem_filter.mp x.2).2).cols then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun ⟨w, hw⟩ _ ↦ ?_
      split_ifs with hmem
      · simp only [greedyRowRect, mem_singleton, mem_filter, mem_univ, true_and] at hmem
        rcases hmem with ⟨rfl, hd, _⟩
        exact absurd hd huv
      · rfl
    rw [hcol_zero, hrow_zero]

private theorem sum_finset_by_card {t : ℕ} (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) :
    (∑ s ∈ (univ : Finset (Finset (Fin t))).filter (fun s ↦ P s.card), f s.card) =
      ∑ k ∈ (Finset.Icc 0 t).filter P, (t.choose k : ℝ) * f k := by
  have hpart : ((univ : Finset (Finset (Fin t))).filter fun s ↦ P s.card) =
      ((Finset.Icc 0 t).filter P).biUnion fun k ↦ (univ : Finset (Fin t)).powersetCard k := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · intro hP
      exact ⟨s.card, ⟨⟨Nat.zero_le _, by simpa using card_le_univ s⟩, hP⟩, rfl⟩
    · rintro ⟨k, ⟨_, hP⟩, rfl⟩
      exact hP
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcongr : (∑ s ∈ (univ : Finset (Fin t)).powersetCard k, f s.card) =
        ∑ _ ∈ (univ : Finset (Fin t)).powersetCard k, f k :=
      Finset.sum_congr rfl fun s hs ↦ by rw [(mem_powersetCard.mp hs).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro s hsi hsj
    exact hij ((mem_powersetCard.mp hsi).2.symm.trans (mem_powersetCard.mp hsj).2)

private theorem sum_greedyCovering (t : ℕ) (g : ℕ × ℕ → ℝ) :
    (∑ R ∈ greedyCovering t, g (R.rows.card, R.cols.card)) =
      ∑ k ∈ Finset.Icc 0 (t / 2),
        (t.choose k : ℝ) *
          (g (binomTailSum (t - k) k, 1) +
            if 2 * k + 1 ≤ t then g (1, binomTailSum (t - k) (k + 1)) else 0) := by
  classical
  unfold greedyCovering
  rw [Finset.sum_union (disjoint_greedyCol_greedyRow t)]
  have hcol_inj : Function.Injective (fun x : {v : Finset (Fin t) //
      v ∈ (univ : Finset (Finset (Fin t))).filter fun v ↦ 2 * v.card ≤ t} ↦
      greedyColRect t x.1 (mem_filter.mp x.2).2) := by
    rintro ⟨v₁, _⟩ ⟨v₂, _⟩ h
    have hc := congrArg Rectangle.cols h
    simp only [greedyColRect, singleton_inj] at hc
    exact Subtype.ext hc
  have hrow_inj : Function.Injective (fun x : {u : Finset (Fin t) //
      u ∈ (univ : Finset (Finset (Fin t))).filter fun u ↦ 2 * u.card + 1 ≤ t} ↦
      greedyRowRect t x.1 (mem_filter.mp x.2).2) := by
    rintro ⟨u₁, _⟩ ⟨u₂, _⟩ h
    have hr := congrArg Rectangle.rows h
    simp only [greedyRowRect, singleton_inj] at hr
    exact Subtype.ext hr
  unfold greedyColFinset greedyRowFinset
  rw [Finset.sum_image (fun x _ y _ h ↦ hcol_inj h),
    Finset.sum_image (fun x _ y _ h ↦ hrow_inj h)]
  set Sc := (univ : Finset (Finset (Fin t))).filter fun v ↦ 2 * v.card ≤ t
  set Sr := (univ : Finset (Finset (Fin t))).filter fun u ↦ 2 * u.card + 1 ≤ t
  have hcol_eq : (∑ x ∈ Sc.attach,
      g ((greedyColRect t x.1 (mem_filter.mp x.2).2).rows.card,
        (greedyColRect t x.1 (mem_filter.mp x.2).2).cols.card)) =
      ∑ k ∈ Finset.Icc 0 (t / 2), (t.choose k : ℝ) * g (binomTailSum (t - k) k, 1) := by
    have h1 : (∑ x ∈ Sc.attach,
        g ((greedyColRect t x.1 (mem_filter.mp x.2).2).rows.card,
          (greedyColRect t x.1 (mem_filter.mp x.2).2).cols.card)) =
        ∑ v ∈ Sc, g (binomTailSum (t - v.card) v.card, 1) := by
      have hcongr : (∑ x ∈ Sc.attach,
          g ((greedyColRect t x.1 (mem_filter.mp x.2).2).rows.card,
            (greedyColRect t x.1 (mem_filter.mp x.2).2).cols.card)) =
          ∑ x ∈ Sc.attach, g (binomTailSum (t - x.1.card) x.1.card, 1) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [greedyColRect_rows_card, greedyColRect_cols_card]
      rw [hcongr]
      exact Finset.sum_attach Sc (fun v : Finset (Fin t) ↦ g (binomTailSum (t - v.card) v.card, 1))
    rw [h1, sum_finset_by_card (fun k ↦ 2 * k ≤ t) (fun k ↦ g (binomTailSum (t - k) k, 1))]
    congr 1
    ext k; simp only [mem_filter, mem_Icc]; omega
  have hrow_eq : (∑ x ∈ Sr.attach,
      g ((greedyRowRect t x.1 (mem_filter.mp x.2).2).rows.card,
        (greedyRowRect t x.1 (mem_filter.mp x.2).2).cols.card)) =
      ∑ k ∈ Finset.Icc 0 (t / 2),
        (t.choose k : ℝ) *
          (if 2 * k + 1 ≤ t then g (1, binomTailSum (t - k) (k + 1)) else 0) := by
    have h1 : (∑ x ∈ Sr.attach,
        g ((greedyRowRect t x.1 (mem_filter.mp x.2).2).rows.card,
          (greedyRowRect t x.1 (mem_filter.mp x.2).2).cols.card)) =
        ∑ u ∈ Sr, g (1, binomTailSum (t - u.card) (u.card + 1)) := by
      have hcongr : (∑ x ∈ Sr.attach,
          g ((greedyRowRect t x.1 (mem_filter.mp x.2).2).rows.card,
            (greedyRowRect t x.1 (mem_filter.mp x.2).2).cols.card)) =
          ∑ x ∈ Sr.attach, g (1, binomTailSum (t - x.1.card) (x.1.card + 1)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [greedyRowRect_rows_card, greedyRowRect_cols_card]
      rw [hcongr]
      exact Finset.sum_attach Sr
        (fun u : Finset (Fin t) ↦ g (1, binomTailSum (t - u.card) (u.card + 1)))
    rw [h1, sum_finset_by_card (fun k ↦ 2 * k + 1 ≤ t)
      (fun k ↦ g (1, binomTailSum (t - k) (k + 1)))]
    have hsub : (Finset.Icc 0 t).filter (fun k ↦ 2 * k + 1 ≤ t) =
        (Finset.Icc 0 (t / 2)).filter (fun k ↦ 2 * k + 1 ≤ t) := by
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  rw [hcol_eq, hrow_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact spectral weight formula for `F_t` (`main.tex` line 812):
`σ(F_t) = ∑_{k=0}^{⌊t/2⌋} C(t, k) (√s(t - k, k) + √s(t - k, k + 1))`. -/
theorem coveringSpectralWeight_greedyCovering (t : ℕ) :
    coveringSpectralWeight (greedyCovering t) =
      ∑ k ∈ Finset.Icc 0 (t / 2),
        (t.choose k : ℝ) *
          (Real.sqrt (binomTailSum (t - k) k) + Real.sqrt (binomTailSum (t - k) (k + 1))) := by
  have h := sum_greedyCovering t (fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2))
  change (∑ R ∈ greedyCovering t, Real.sqrt ((R.rows.card : ℝ) * R.cols.card)) = _
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  congr 1
  simp only [Nat.cast_one, mul_one, one_mul]
  by_cases hodd : 2 * k + 1 ≤ t
  · simp [hodd]
  · simp only [hodd, ↓reduceIte]
    have hzero : binomTailSum (t - k) (k + 1) = 0 := by
      unfold binomTailSum
      have hemp : Finset.Icc (k + 1) (t - k) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
    simp [hzero]

/-- Exact characteristic function formula for `F_t`. -/
theorem charFun_greedyCovering (t : ℕ) (x : ℝ) :
    charFun (greedyCovering t) x =
      (∑ k ∈ Finset.Icc 0 (t / 2),
        (t.choose k : ℝ) *
          (Real.sqrt (binomTailSum (t - k) k) * (binomTailSum (t - k) k : ℝ) ^ x +
            if 2 * k + 1 ≤ t then
              Real.sqrt (binomTailSum (t - k) (k + 1)) *
                ((binomTailSum (t - k) (k + 1) : ℝ) ^ (-x))
            else 0)) -
      coveringSpectralWeight (greedyCovering t) := by
  rw [charFun_eq_sub]
  have h := sum_greedyCovering t (fun p ↦ Real.sqrt ((p.1 : ℝ) * p.2) * ((p.1 : ℝ) / p.2) ^ x)
  have hterm : ∀ R ∈ greedyCovering t,
      R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ x =
        Real.sqrt ((R.rows.card : ℝ) * R.cols.card) * ((R.rows.card : ℝ) / R.cols.card) ^ x :=
    fun R _ ↦ by rw [Rectangle.spectralWeight_eq_sqrt]
  rw [Finset.sum_congr rfl hterm, h]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [Nat.cast_one, mul_one, one_mul, div_one]
  congr 1
  split_ifs
  · rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
  · rfl

/-! ### Column compensating covering `G_t` (`main.tex` lines 818–822) -/

/-- Column rectangle of `D_{2^t}` for column `v`: height `2^{t - |v|}`, width `1`. -/
def colRect (t : ℕ) (v : Finset (Fin t)) : Rectangle (Finset (Fin t)) (Finset (Fin t)) where
  rows := univ.filter fun u ↦ Disjoint u v
  cols := {v}
  rows_nonempty := ⟨∅, by simp⟩
  cols_nonempty := singleton_nonempty v

@[simp] theorem colRect_rows_card (t : ℕ) (v : Finset (Fin t)) :
    (colRect t v).rows.card = 2 ^ (t - v.card) := by
  have hset : ((univ : Finset (Finset (Fin t))).filter fun u ↦ Disjoint u v) = vᶜ.powerset := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    exact Finset.subset_compl_iff_disjoint_right.symm
  change ((univ : Finset (Finset (Fin t))).filter fun u ↦ Disjoint u v).card = _
  rw [hset, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

@[simp] theorem colRect_cols_card (t : ℕ) (v : Finset (Fin t)) :
    (colRect t v).cols.card = 1 := by
  simp [colRect]

private theorem colRect_injective (t : ℕ) : Function.Injective (colRect t) := by
  intro v₁ v₂ h
  have hc := congrArg Rectangle.cols h
  simp only [colRect, singleton_inj] at hc
  exact hc

/-- One-sided column covering `G_t` of `D_{2^t}` (`main.tex` lines 818–821). -/
@[irreducible] noncomputable def columnCovering (t : ℕ) :
    Finset (Rectangle (Finset (Fin t)) (Finset (Fin t))) := by
  classical
  exact univ.image (colRect t)

/-- `G_t` is an exact `SUM`-covering of `D_{2^t}`. -/
theorem isCovering_sum_columnCovering (t : ℕ) :
    IsCovering .sum (kneserSierpinskiMatrix t) (columnCovering t) := by
  classical
  intro u v
  rw [countCover_eq_sum]
  unfold columnCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ colRect_injective t h)]
  rw [Finset.sum_eq_single v]
  · by_cases huv : Disjoint u v <;> simp [colRect, kneserSierpinskiMatrix, huv]
  · intro w _ hne
    split_ifs with hmem
    · simp only [colRect, mem_singleton] at hmem
      exact absurd hmem.2.symm hne
    · rfl
  · intro hnot; exact absurd (mem_univ v) hnot

/-- `G_t` is one-sided (`a_R ≥ b_R = 1` for every `R ∈ G_t`). -/
theorem isOneSided_columnCovering (t : ℕ) : IsOneSided (columnCovering t) := by
  classical
  intro R hR
  unfold columnCovering at hR
  obtain ⟨v, _, rfl⟩ := mem_image.mp hR
  simp [Nat.one_le_two_pow]

/-- `G_t` is compact whenever `t ≥ 1`. -/
theorem isCompact_columnCovering {t : ℕ} (ht : 1 ≤ t) : IsCompact (columnCovering t) := by
  classical
  refine ⟨-1, by norm_num, ?_⟩
  rw [charFun_eq_sub, coveringSpectralWeight_eq_sum]
  have hle : ∀ R ∈ columnCovering t,
      R.spectralWeight * ((R.rows.card : ℝ) / R.cols.card) ^ (-1 : ℝ) ≤ R.spectralWeight := by
    intro R hR
    have h1 : 1 ≤ (R.rows.card : ℝ) / R.cols.card :=
      (one_le_div (Nat.cast_pos.mpr R.cols_card_pos)).mpr
        (Nat.cast_le.mpr (isOneSided_columnCovering t R hR))
    have hpow : ((R.rows.card : ℝ) / R.cols.card) ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    nlinarith [R.spectralWeight_pos]
  have hR0 : colRect t ∅ ∈ columnCovering t := by
    unfold columnCovering
    exact mem_image.mpr ⟨∅, mem_univ ∅, rfl⟩
  have hstrict : (colRect t ∅).spectralWeight *
      (((colRect t ∅).rows.card : ℝ) / (colRect t ∅).cols.card) ^ (-1 : ℝ) <
      (colRect t ∅).spectralWeight := by
    have hgt : (1 : ℝ) < ((colRect t ∅).rows.card : ℝ) / (colRect t ∅).cols.card := by
      simp only [colRect_rows_card, card_empty, Nat.sub_zero, colRect_cols_card, Nat.cast_one,
        div_one]
      have : 2 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht)
      exact_mod_cast (by omega : 1 < 2 ^ t)
    have hpow : (((colRect t ∅).rows.card : ℝ) / (colRect t ∅).cols.card) ^ (-1 : ℝ) < 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt hgt (show (-1 : ℝ) < 0 by norm_num)
      simpa using this
    nlinarith [(colRect t ∅).spectralWeight_pos]
  have hsum := Finset.sum_lt_sum hle ⟨colRect t ∅, hR0, hstrict⟩
  linarith

/-- Exact spectral weight `σ(G_t) = (√2 + 1)^t` (`main.tex` line 821). -/
theorem coveringSpectralWeight_columnCovering (t : ℕ) :
    coveringSpectralWeight (columnCovering t) = (Real.sqrt 2 + 1) ^ t := by
  classical
  rw [coveringSpectralWeight_eq_sum]
  unfold columnCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ colRect_injective t h)]
  have hterm : ∀ v : Finset (Fin t), (colRect t v).spectralWeight = Real.sqrt 2 ^ (t - v.card) := by
    intro v
    rw [Rectangle.spectralWeight_eq_sqrt, colRect_rows_card, colRect_cols_card, Nat.cast_one,
      mul_one, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), ← Real.sqrt_eq_rpow,
      Real.rpow_natCast]
  simp_rw [hterm]
  have hbycard := sum_finset_by_card (t := t) (fun _ ↦ True) (fun k ↦ Real.sqrt 2 ^ (t - k))
  simp only [filter_true] at hbycard
  rw [hbycard]
  have hIcc : Finset.Icc 0 t = Finset.range (t + 1) := by
    ext k; simp only [mem_Icc, mem_range]; omega
  rw [hIcc, add_pow]
  have hrev := Finset.sum_range_reflect
    (fun k ↦ Real.sqrt 2 ^ k * (1 : ℝ) ^ (t - k) * (t.choose k : ℝ)) (t + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have hsub : t + 1 - 1 - k = t - k := by omega
  rw [hsub, Nat.choose_symm (by omega : k ≤ t), one_pow, mul_one, mul_comm]

/-- Exact characteristic function formula for `G_t`. -/
theorem charFun_columnCovering (t : ℕ) (x : ℝ) :
    charFun (columnCovering t) x =
      (∑ k ∈ Finset.Icc 0 t,
        (t.choose k : ℝ) * (Real.sqrt (2 ^ (t - k) : ℕ) * ((2 ^ (t - k) : ℕ) : ℝ) ^ x)) -
      coveringSpectralWeight (columnCovering t) := by
  classical
  rw [charFun_eq_sub]
  congr 1
  unfold columnCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ colRect_injective t h)]
  have hterm : ∀ v : Finset (Fin t),
      (colRect t v).spectralWeight *
        (((colRect t v).rows.card : ℝ) / (colRect t v).cols.card) ^ x =
      Real.sqrt (2 ^ (t - v.card) : ℕ) * ((2 ^ (t - v.card) : ℕ) : ℝ) ^ x := by
    intro v
    rw [Rectangle.spectralWeight_eq_sqrt]
    simp [colRect_rows_card, colRect_cols_card]
  simp_rw [hterm]
  have hbycard := sum_finset_by_card (t := t) (fun _ ↦ True)
    (fun k ↦ Real.sqrt (2 ^ (t - k) : ℕ) * ((2 ^ (t - k) : ℕ) : ℝ) ^ x)
  simpa only [filter_true] using hbycard

/-- Exact quality coefficient `μ_{G_t} = (2 / (√2 + 1))^t` (`main.tex` line 821). -/
theorem muCoeff_columnCovering (t : ℕ) :
    muCoeff (columnCovering t) = (2 / (Real.sqrt 2 + 1)) ^ t := by
  classical
  rw [muCoeff_eq_sum_cols_div (isOneSided_columnCovering t),
    coveringSpectralWeight_columnCovering t]
  unfold columnCovering
  rw [Finset.sum_image (fun _ _ _ _ h ↦ colRect_injective t h)]
  have hsum : (∑ v : Finset (Fin t), ((colRect t v).cols.card : ℝ)) = (2 : ℝ) ^ t := by
    simp [Fintype.card_finset, Fintype.card_fin]
  rw [hsum, div_pow, one_div_mul_eq_div]

end Papers.arxiv_2212_01776
