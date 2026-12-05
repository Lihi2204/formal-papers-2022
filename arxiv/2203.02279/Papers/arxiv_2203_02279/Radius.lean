module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.List.Sort

/-!
# Non-Archimedean Gauss--Lucas Radii and Norm-Sorted Root Enumerations

This module defines the non-Archimedean Gauss--Lucas disk radii `nonarchimedeanGaussLucasRadius`
inside `Papers.arxiv_2203_02279` and proves the root-ordering equivalence used in the inductive
disk bound:
1. **Disk radii (`nonarchimedeanGaussLucasRadius`)**:
   $r_k = \max \{ r \cdot \|j / n\|^{1 / (n - j)} : 1 \le j \le k \}$ for $1 \le k < n$, together
   with monotonicity, the $k = 1$ specialization $r \|n\|^{-1/(n-1)}$, the uniform upper bound
   $r \|n\|^{-1}$ over ultrametric characteristic-zero normed fields, and reduction to $r$ when
   $\|n\| = 1$.
2. **Norm-sorted root enumerations**: any finite multiset `s` in a seminormed additive group admits
   a norm-monotone enumeration `ω : Fin s.card → E` (`exists_norm_sorted_enum`), and for
   `1 ≤ k ≤ s.card`, `closedBall 0 R` contains at least `k` elements of `s` (with multiplicity) iff
   `‖ω ⟨k - 1, _⟩‖ ≤ R` (`card_filter_closedBall_zero_ge_iff_norm_le`).

## Main declarations

- `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_def`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_of_not`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_of_mem`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_one`,
  `Papers.arxiv_2203_02279.le_nonarchimedeanGaussLucasRadius`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_mono`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_nonneg`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_le_mul_inv`,
  `Papers.arxiv_2203_02279.nonarchimedeanGaussLucasRadius_le_of_norm_natCast_eq_one`
- `Papers.arxiv_2203_02279.exists_norm_sorted_enum`,
  `Papers.arxiv_2203_02279.card_filter_closedBall_zero_ge_iff_norm_le`

## Source correspondence

Corresponds to Section 2 (, , , , lines 52--83)
and Section 3 (, , lines 89--97) of
`main.tex` (`arXiv:2203.02279`).
-/

public section

namespace Papers.arxiv_2203_02279

section Radius

/-- The $k$-th non-Archimedean Gauss--Lucas disk radius
`r_k = max { r * ‖j / n‖ ^ (1 / (n - j)) : 1 ≤ j ≤ k }` for `1 ≤ k < n` (and `0` outside this
range). -/
noncomputable def nonarchimedeanGaussLucasRadius (K : Type*) [NormedField K]
    (n : ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k < n then
    (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk.1⟩⟩ fun j ↦
      r * ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ))
  else 0

/-- Definitional unfolding of `nonarchimedeanGaussLucasRadius`. -/
theorem nonarchimedeanGaussLucasRadius_def (K : Type*) [NormedField K]
    (n : ℕ) (r : ℝ) (k : ℕ) :
    nonarchimedeanGaussLucasRadius K n r k =
      if hk : 1 ≤ k ∧ k < n then
        (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk.1⟩⟩ fun j ↦
          r * ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ))
      else 0 := by
  rw [nonarchimedeanGaussLucasRadius]

/-- Outside `1 ≤ k ∧ k < n`, `nonarchimedeanGaussLucasRadius` vanishes. -/
@[simp]
theorem nonarchimedeanGaussLucasRadius_of_not (K : Type*) [NormedField K]
    (n : ℕ) (r : ℝ) {k : ℕ} (hk : ¬ (1 ≤ k ∧ k < n)) :
    nonarchimedeanGaussLucasRadius K n r k = 0 := by
  rw [nonarchimedeanGaussLucasRadius_def, dite_eq_right hk]

/-- Unfolding on the valid index range `1 ≤ k < n`. -/
theorem nonarchimedeanGaussLucasRadius_of_mem (K : Type*) [NormedField K]
    {n : ℕ} (r : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    nonarchimedeanGaussLucasRadius K n r k =
      (Finset.Icc 1 k).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩ fun j ↦
        r * ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ)) := by
  rw [nonarchimedeanGaussLucasRadius_def, dite_eq_left ⟨hk1, hkn⟩]

/-- For `k = 1` and `n ≥ 2`, `r₁ = r * ‖n‖ ^ (-(1 / (n - 1)))`. -/
theorem nonarchimedeanGaussLucasRadius_one (K : Type*) [NormedField K]
    {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    nonarchimedeanGaussLucasRadius K n r 1 =
      r * ‖(n : K)‖ ^ (-(1 / ((n - 1 : ℕ) : ℝ))) := by
  have h1n : 1 < n := by omega
  rw [nonarchimedeanGaussLucasRadius_of_mem K r le_rfl h1n]
  simp only [Finset.Icc_self, Finset.sup'_singleton, Nat.cast_one, one_div, norm_inv]
  rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- Each term `r * ‖j / n‖ ^ (1 / (n - j))` with `1 ≤ j ≤ k < n` is at most
`nonarchimedeanGaussLucasRadius K n r k`. -/
theorem le_nonarchimedeanGaussLucasRadius (K : Type*) [NormedField K]
    {n : ℕ} (r : ℝ) {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkn : k < n) :
    r * ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ)) ≤
      nonarchimedeanGaussLucasRadius K n r k := by
  rw [nonarchimedeanGaussLucasRadius_of_mem K r (hj1.trans hjk) hkn]
  exact Finset.le_sup'
    (fun (i : ℕ) ↦ r * ‖(i : K) / (n : K)‖ ^ (1 / ((n - i : ℕ) : ℝ)))
    (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)

/-- Monotonicity of `nonarchimedeanGaussLucasRadius` in `k` over `1 ≤ k₁ ≤ k₂ < n`. -/
theorem nonarchimedeanGaussLucasRadius_mono (K : Type*) [NormedField K]
    {n : ℕ} (r : ℝ) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2n : k₂ < n) :
    nonarchimedeanGaussLucasRadius K n r k₁ ≤ nonarchimedeanGaussLucasRadius K n r k₂ := by
  rw [nonarchimedeanGaussLucasRadius_of_mem K r hk1 (hk12.trans_lt hk2n),
    nonarchimedeanGaussLucasRadius_of_mem K r (hk1.trans hk12) hk2n]
  exact Finset.sup'_mono _ (Finset.Icc_subset_Icc_right hk12) _

/-- Nonnegativity of `nonarchimedeanGaussLucasRadius` when `0 ≤ r`. -/
theorem nonarchimedeanGaussLucasRadius_nonneg (K : Type*) [NormedField K]
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ nonarchimedeanGaussLucasRadius K n r k := by
  by_cases hk : 1 ≤ k ∧ k < n
  · have hterm : 0 ≤ r * ‖(1 : K) / (n : K)‖ ^ (1 / ((n - 1 : ℕ) : ℝ)) :=
      mul_nonneg hr (Real.rpow_nonneg (norm_nonneg _) _)
    exact hterm.trans (by
      simpa using le_nonarchimedeanGaussLucasRadius K r le_rfl hk.1 hk.2)
  · rw [nonarchimedeanGaussLucasRadius_of_not K n r hk]

/-- In an ultrametric characteristic-zero normed field, `r_k ≤ r * ‖n‖⁻¹` for `0 ≤ r` and
`1 ≤ k < n`. -/
theorem nonarchimedeanGaussLucasRadius_le_mul_inv (K : Type*) [NormedField K]
    [IsUltrametricDist K] [CharZero K] {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    nonarchimedeanGaussLucasRadius K n r k ≤ r * ‖(n : K)‖⁻¹ := by
  rw [nonarchimedeanGaussLucasRadius_of_mem K r hk1 hkn]
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm_n_pos : 0 < ‖(n : K)‖ := norm_pos_iff.mpr hn0
  have hnorm_n_le : ‖(n : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K n
  have hinv_ge_one : 1 ≤ ‖(n : K)‖⁻¹ := one_le_inv₀ hnorm_n_pos |>.mpr hnorm_n_le
  have hdiv_le : ‖(j : K) / (n : K)‖ ≤ ‖(n : K)‖⁻¹ := by
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _))
      (IsUltrametricDist.norm_natCast_le_one K j)
  have hexp_pos : 0 ≤ 1 / ((n - j : ℕ) : ℝ) := by positivity
  have hexp_le : 1 / ((n - j : ℕ) : ℝ) ≤ 1 := by
    have hnj : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n - j)
    exact div_le_one_of_le₀ hnj (by positivity)
  have hrpow1 : ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ)) ≤
      (‖(n : K)‖⁻¹) ^ (1 / ((n - j : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (norm_nonneg _) hdiv_le hexp_pos
  have hrpow2 : (‖(n : K)‖⁻¹) ^ (1 / ((n - j : ℕ) : ℝ)) ≤ (‖(n : K)‖⁻¹) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hinv_ge_one hexp_le
  have hrpow : ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ)) ≤ ‖(n : K)‖⁻¹ := by
    simpa only [Real.rpow_one] using hrpow1.trans hrpow2
  exact mul_le_mul_of_nonneg_left hrpow hr

/-- When `‖(n : K)‖ = 1` over an ultrametric normed field and `0 ≤ r`, `r_k ≤ r`. -/
theorem nonarchimedeanGaussLucasRadius_le_of_norm_natCast_eq_one (K : Type*) [NormedField K]
    [IsUltrametricDist K] {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (hn : ‖(n : K)‖ = 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    nonarchimedeanGaussLucasRadius K n r k ≤ r := by
  rw [nonarchimedeanGaussLucasRadius_of_mem K r hk1 hkn]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hdiv_le : ‖(j : K) / (n : K)‖ ≤ 1 := by
    rw [norm_div, hn, div_one]
    exact IsUltrametricDist.norm_natCast_le_one K j
  have hrpow : ‖(j : K) / (n : K)‖ ^ (1 / ((n - j : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) hdiv_le (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow hr

end Radius

section SortedRoots

/-- Every finite multiset `s : Multiset E` in a seminormed additive group can be enumerated by
`ω : Fin s.card → E` in non-decreasing norm order. -/
theorem exists_norm_sorted_enum {E : Type*} [SeminormedAddCommGroup E] (s : Multiset E) :
    ∃ ω : Fin s.card → E, Finset.univ.val.map ω = s ∧ Monotone (fun i ↦ ‖ω i‖) := by
  obtain ⟨l₀, rfl⟩ : ∃ l₀ : List E, (l₀ : Multiset E) = s := Quot.inductionOn s fun l ↦ ⟨l, rfl⟩
  let r : E → E → Prop := fun x y ↦ ‖x‖ ≤ ‖y‖
  have hr_total : Std.Total r := ⟨fun x y ↦ le_total ‖x‖ ‖y‖⟩
  have hr_trans : IsTrans E r := ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩
  let l : List E := List.insertionSort r l₀
  have hperm : List.Perm l l₀ := List.perm_insertionSort r l₀
  have hlen : l.length = (l₀ : Multiset E).card :=
    hperm.length_eq.trans (Multiset.coe_card l₀).symm
  have hpair : l.Pairwise r := List.pairwise_insertionSort r l₀
  let ω : Fin (l₀ : Multiset E).card → E := fun i ↦ l[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)
  refine ⟨ω, ?_, ?_⟩
  · have hlist : (List.finRange (l₀ : Multiset E).card).map ω = l := by
      refine List.ext_getElem (by rw [List.length_map, List.length_finRange, hlen])
        fun i hi1 hi2 ↦ ?_
      simp [ω]
    have huniv : (Finset.univ : Finset (Fin (l₀ : Multiset E).card)).val =
        (List.finRange (l₀ : Multiset E).card : Multiset (Fin (l₀ : Multiset E).card)) := rfl
    rw [huniv, Multiset.map_coe, hlist]
    exact Multiset.coe_eq_coe.mpr hperm
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpair) i.1 j.1
        (Nat.lt_of_lt_of_eq i.2 hlen.symm) (Nat.lt_of_lt_of_eq j.2 hlen.symm) hlt

/-- For a norm-monotone enumeration `ω : Fin s.card → E` of `s` and `1 ≤ k ≤ s.card`, the closed
ball `closedBall 0 R` contains at least `k` elements of `s` (counted with multiplicity) iff
`‖ω ⟨k - 1, _⟩‖ ≤ R`. -/
theorem card_filter_closedBall_zero_ge_iff_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {s : Multiset E} {ω : Fin s.card → E} (hmap : Finset.univ.val.map ω = s)
    (hmono : Monotone (fun i ↦ ‖ω i‖)) {k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s.card) (R : ℝ) :
    k ≤ (s.filter (dist · (0 : E) ≤ R)).card ↔
      ‖ω ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hks⟩‖ ≤ R := by
  let idx : Fin s.card := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hks⟩
  have hcard_eq : (s.filter (dist · (0 : E) ≤ R)).card =
      (Finset.univ.filter fun i : Fin s.card ↦ ‖ω i‖ ≤ R).card := by
    conv_lhs => rw [← hmap, Multiset.filter_map, Multiset.card_map]
    simp only [Finset.filter_val, Finset.card_def]
    congr 1
    exact Multiset.filter_congr fun i _ ↦ by simp [dist_zero_right]
  rw [hcard_eq]
  constructor
  · intro hle
    by_contra! hlt
    have hsub : (Finset.univ.filter fun i : Fin s.card ↦ ‖ω i‖ ≤ R) ⊆
        Finset.univ.filter fun i : Fin s.card ↦ i.1 < k - 1 := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      by_contra! hge
      have hi_ge : idx ≤ i := hge
      exact hlt.not_ge ((hmono hi_ge).trans hi.2)
    have hbound : (Finset.univ.filter fun i : Fin s.card ↦ ‖ω i‖ ≤ R).card ≤
        (Finset.univ.filter fun i : Fin s.card ↦ i.1 < k - 1).card :=
      Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter fun i : Fin s.card ↦ i.1 < k - 1).card = k - 1 := by
      have himg : (Finset.univ.filter fun i : Fin s.card ↦ i.1 < k - 1) =
          (Finset.range (k - 1)).attach.image
            (fun m ↦ ⟨m.1, (Finset.mem_range.mp m.2).trans_le (by omega)⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          exact ⟨i.1, hi, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact hm
      rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    omega
  · intro hle
    have hsub : (Finset.univ.filter fun i : Fin s.card ↦ i.1 < k) ⊆
        Finset.univ.filter fun i : Fin s.card ↦ ‖ω i‖ ≤ R := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hi_le : i ≤ idx := by
        change i.1 ≤ k - 1
        omega
      exact (hmono hi_le).trans hle
    have hlt_card : (Finset.univ.filter fun i : Fin s.card ↦ i.1 < k).card = k := by
      have himg : (Finset.univ.filter fun i : Fin s.card ↦ i.1 < k) =
          (Finset.range k).attach.image
            (fun m ↦ ⟨m.1, (Finset.mem_range.mp m.2).trans_le hks⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          exact ⟨i.1, hi, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact hm
      rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    exact hlt_card ▸ Finset.card_le_card hsub

end SortedRoots

end Papers.arxiv_2203_02279
