module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07425.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pythagorean Theorem and Reversed-KL Alternating Minimization

Formalization of the discrete KL Pythagorean inequality (,
`matrixscaling_rev.tex:322-332`) and reversed-argument (`D(N ‖ M)`) alternating minimization
(`subsec:KL`, , , ,
, `matrixscaling_rev.tex:649-751, 1526-1562`) of Koyo Hayashi, Hiroshi Hirai,
and Keiya Sakabe, *"Finding Hall Blockers by Matrix Scaling"* (`arXiv:2204.07425v2`), proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_07425

open Filter Matrix
open scoped BigOperators Topology

/-! ### Pythagorean theorem for discrete KL divergence -/

section Pythagorean
private lemma mul_log_sub_le_sub {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) :
    u * Real.log x - u * Real.log u ≤ x - u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [zero_mul, sub_self, sub_zero, hx.le]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hu_pos)) hu_pos.le
    rw [Real.log_div hx.ne' hu_pos.ne', mul_sub, mul_sub, mul_div_cancel₀ x hu_pos.ne',
      mul_one] at h
    linarith only [h]

private lemma kl_summand_convex_le {a b r t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b) -
        ((1 - t) * a + t * b) * Real.log r - (a * Real.log a - a * Real.log r) ≤
      t * ((b * Real.log b - b * Real.log r) - (a * Real.log a - a * Real.log r)) := by
  set x : ℝ := (1 - t) * a + t * b
  have ha0 := mul_nonneg (sub_nonneg.mpr ht1) ha; have hb0 := mul_nonneg ht0 hb
  have hmul_log : x * Real.log x ≤ (1 - t) * (a * Real.log a) + t * (b * Real.log b) := by
    rcases (add_nonneg ha0 hb0).eq_or_lt with hx0 | hx_pos
    · have h1 : (1 - t) * a = 0 := by linarith only [hx0, ha0, hb0]
      have h2 : t * b = 0 := by linarith only [hx0, h1]
      have hx_zero : x = 0 := hx0.symm
      rw [hx_zero, zero_mul, ← mul_assoc, h1, zero_mul, ← mul_assoc, h2, zero_mul, add_zero]
    · have h1 := mul_le_mul_of_nonneg_left (mul_log_sub_le_sub ha hx_pos) (sub_nonneg.mpr ht1)
      have h2 := mul_le_mul_of_nonneg_left (mul_log_sub_le_sub hb hx_pos) ht0
      have hcomb : (1 - t) * (a * Real.log x - a * Real.log a) +
          t * (b * Real.log x - b * Real.log b) =
          x * Real.log x - ((1 - t) * (a * Real.log a) + t * (b * Real.log b)) := by
        dsimp only [x]; ring
      have hrhs : (1 - t) * (x - a) + t * (x - b) = 0 := by dsimp only [x]; ring
      linarith only [h1, h2, hcomb, hrhs]
  have hr : x * Real.log r = (1 - t) * (a * Real.log r) + t * (b * Real.log r) := by
    dsimp only [x]; ring
  linarith only [hmul_log, hr]

private lemma kl_summand_tangent_le {a b r t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b) -
        ((1 - t) * a + t * b) * Real.log r - (a * Real.log a - a * Real.log r) ≤
      t * ((b - a) * (Real.log a - Real.log r + 1)) + t ^ 2 * ((b - a) ^ 2 / a) := by
  set x : ℝ := (1 - t) * a + t * b
  have hx : 0 < x := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) ha) (mul_nonneg ht0.le hb)
  have hmul : x * Real.log (x / a) ≤ x * (x / a - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx ha)) hx.le
  rw [Real.log_div hx.ne' ha.ne'] at hmul
  have h1 : x / a - 1 = t * (b - a) / a := by rw [div_sub_one ha.ne']; congr 1; dsimp only [x]; ring
  have h2 : x * (t * (b - a) / a) = (a + t * (b - a)) * (t * (b - a)) / a := by
    rw [mul_div_assoc']; congr 1; dsimp only [x]; ring
  have halg : x * (x / a - 1) = t * (b - a) + t ^ 2 * ((b - a) ^ 2 / a) := by
    rw [h1, h2, add_mul, add_div, mul_div_cancel_left₀ _ ha.ne']; ring
  have hsplit : x * Real.log x - x * Real.log r - (a * Real.log a - a * Real.log r) =
      x * (Real.log x - Real.log a) + t * (b - a) * (Real.log a - Real.log r) := by
    dsimp only [x]; ring
  linarith only [hmul, halg, hsplit]

/-- Pythagorean inequality for extended discrete KL divergence on a convex constant-mass set. -/
theorem kl_pythagorean {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {C : ℝ}
    (hP_conv : Convex ℝ P) (hP_sub : P ⊆ {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = C})
    {r p_star p : ι → ℝ} (hp_star : p_star ∈ P)
    (hmin : IsMinOn (fun q ↦ InformationTheory.klDivWithTop q r) P p_star) (hp : p ∈ P) :
    InformationTheory.klDivWithTop p p_star + InformationTheory.klDivWithTop p_star r ≤
      InformationTheory.klDivWithTop p r := by
  classical
  by_cases htop : InformationTheory.klDivWithTop p r = ⊤
  · rw [htop]; exact le_top
  have hp_supp := (InformationTheory.klDivWithTop_ne_top_iff p r).1 htop
  have hps_supp := (InformationTheory.klDivWithTop_ne_top_iff p_star r).1
    (ne_top_of_le_ne_top htop (isMinOn_iff.1 hmin p hp))
  obtain ⟨hp_nn, hp_sum⟩ := hP_sub hp; obtain ⟨hps_nn, hps_sum⟩ := hP_sub hp_star
  let f : ι → ℝ → ℝ := fun i t ↦ ((1 - t) * p_star i + t * p i) *
    Real.log ((1 - t) * p_star i + t * p i) - ((1 - t) * p_star i + t * p i) * Real.log (r i)
  have hdiff_nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ ∑ i, (f i t - f i 0) := fun t ht0 ht1 ↦ by
    let q : ι → ℝ := (1 - t) • p_star + t • p
    have hq_supp : ∀ i, r i = 0 → q i = 0 := fun i hri ↦ by
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hps_supp i hri, hp_supp i hri,
        mul_zero, add_zero]
    have hle := isMinOn_iff.1 hmin q (hP_conv hp_star hp (sub_nonneg.mpr ht1) ht0 (by ring))
    rw [InformationTheory.klDivWithTop_eq_coe_sum_sub hps_supp,
      InformationTheory.klDivWithTop_eq_coe_sum_sub hq_supp, WithTop.coe_le_coe] at hle
    rw [Finset.sum_sub_distrib, sub_nonneg]
    have h0 : ∑ i, f i 0 = ∑ i, (p_star i * Real.log (p_star i) - p_star i * Real.log (r i)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [f, sub_zero, one_mul, zero_mul, add_zero]
    have ht_eq : ∑ i, f i t = ∑ i, (q i * Real.log (q i) - q i * Real.log (r i)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [f, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hle, h0, ht_eq]
  have hps_p_supp : ∀ i, p_star i = 0 → p i = 0 := fun i₀ hps0 ↦ by
    by_contra hp0
    have hpi₀_pos : 0 < p i₀ := (hp_nn i₀).lt_of_ne' hp0
    set K : ℝ := p i₀ * (Real.log (p i₀) - Real.log (r i₀)) +
      ∑ i ∈ Finset.univ.erase i₀, (f i 1 - f i 0)
    set M : ℝ := max 0 (K / p i₀) + 1; set t : ℝ := Real.exp (-M)
    have ht0 : 0 < t := Real.exp_pos (-M)
    have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr
      (by linarith only [add_pos_of_nonneg_of_pos (le_max_left 0 (K / p i₀)) zero_lt_one])
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ f i t - f i 0) (Finset.mem_univ i₀)
    have hi₀_eq : f i₀ t - f i₀ 0 =
        t * (p i₀ * Real.log t + p i₀ * (Real.log (p i₀) - Real.log (r i₀))) := by
      simp only [f, hps0, mul_zero, zero_add, zero_mul, sub_zero]
      rw [Real.log_mul ht0.ne' hpi₀_pos.ne']; ring
    have herase_le : ∑ i ∈ Finset.univ.erase i₀, (f i t - f i 0) ≤
        t * ∑ i ∈ Finset.univ.erase i₀, (f i 1 - f i 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [f, sub_self, zero_mul, zero_add, one_mul, sub_zero, add_zero] using
          kl_summand_convex_le (r := r i) (hps_nn i) (hp_nn i) ht0.le ht1
    have hnonneg : 0 ≤ p i₀ * Real.log t + K := nonneg_of_mul_nonneg_right
      ((hdiff_nonneg t ht0.le ht1).trans (by
        rw [← hsplit, hi₀_eq]; dsimp only [K]; linarith only [herase_le])) ht0
    have hK_le : K ≤ p i₀ * max 0 (K / p i₀) := by
      have := mul_le_mul_of_nonneg_left (le_max_right 0 (K / p i₀)) hpi₀_pos.le
      rwa [mul_div_cancel₀ K hpi₀_pos.ne'] at this
    have hlog_eq : p i₀ * Real.log t = -(p i₀ * max 0 (K / p i₀)) - p i₀ := by
      rw [Real.log_exp (-M)]; dsimp only [M]; ring
    linarith only [hnonneg, hK_le, hlog_eq, hpi₀_pos]
  set S : ℝ := ∑ i, (p i - p_star i) * (Real.log (p_star i) - Real.log (r i) + 1)
  set Q : ℝ := ∑ i, if p_star i = 0 then 0 else (p i - p_star i) ^ 2 / p_star i
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact le_rfl; exact div_nonneg (sq_nonneg _) (hps_nn i)]
  have hS_nn : 0 ≤ S := by
    by_contra hS_neg; push Not at hS_neg
    set t : ℝ := min (1 / 2) (-S / (2 * (Q + 1)))
    have hQ1_pos : 0 < 2 * (Q + 1) := by linarith only [hQ_nn]
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith only [hS_neg]) hQ1_pos)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsum_le : ∑ i, (f i t - f i 0) ≤ t * S + t ^ 2 * Q := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h0 : p_star i = 0
      · simp only [f, h0, hps_p_supp i h0, mul_zero, add_zero, zero_mul, sub_zero, sub_self,
          ↓reduceIte, le_rfl]
      · simpa only [f, h0, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero] using
          kl_summand_tangent_le (r := r i) ((hps_nn i).lt_of_ne' h0) (hp_nn i) ht0 ht1
    have hStQ : 0 ≤ S + t * Q := nonneg_of_mul_nonneg_right
      (by have hfac : t * (S + t * Q) = t * S + t ^ 2 * Q := by ring
          linarith only [hdiff_nonneg t ht0.le ht1.le, hsum_le, hfac]) ht0
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (-S / (2 * (Q + 1)))) hQ_nn
    have h2 := mul_le_mul_of_nonneg_left (show Q ≤ Q + 1 by linarith only)
      (div_nonneg (show 0 ≤ -S by linarith only [hS_neg]) hQ1_pos.le)
    have h3 : (-S / (2 * (Q + 1))) * (Q + 1) = -S / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (show Q + 1 ≠ 0 by linarith only [hQ_nn])]
    linarith only [hStQ, h1, h2, h3, hS_neg]
  have hS_eq : S = InformationTheory.discreteKLDiv p r -
      (InformationTheory.discreteKLDiv p p_star + InformationTheory.discreteKLDiv p_star r) := by
    rw [InformationTheory.discreteKLDiv_eq_sum_sub hp_supp,
      InformationTheory.discreteKLDiv_eq_sum_sub hps_p_supp,
      InformationTheory.discreteKLDiv_eq_sum_sub hps_supp]
    have hzero : ∑ i, (p i - p_star i) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, hps_sum, sub_self]
    have hexp : S = ∑ i, (p i - p_star i) * (Real.log (p_star i) - Real.log (r i)) +
        ∑ i, (p i - p_star i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hzero, add_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [InformationTheory.klDivWithTop_eq_coe hps_p_supp,
    InformationTheory.klDivWithTop_eq_coe hps_supp,
    InformationTheory.klDivWithTop_eq_coe hp_supp, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith only [hS_nn, hS_eq]

/-- Finite-valued Pythagorean inequality for `discreteKLDiv` when `r` is strictly positive. -/
theorem discreteKLDiv_pythagorean {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {C : ℝ}
    (hP_conv : Convex ℝ P) (hP_sub : P ⊆ {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = C})
    {r p_star p : ι → ℝ} (hr : ∀ i, 0 < r i) (hp_star : p_star ∈ P)
    (hmin : IsMinOn (fun q ↦ InformationTheory.klDivWithTop q r) P p_star) (hp : p ∈ P) :
    InformationTheory.discreteKLDiv p p_star + InformationTheory.discreteKLDiv p_star r ≤
      InformationTheory.discreteKLDiv p r := by
  have h := kl_pythagorean hP_conv hP_sub hp_star hmin hp
  rw [InformationTheory.klDivWithTop_eq_coe (fun i hi ↦ absurd hi (hr i).ne'),
    InformationTheory.klDivWithTop_eq_coe (fun i hi ↦ absurd hi (hr i).ne')] at h
  have hne : InformationTheory.klDivWithTop p p_star ≠ ⊤ := fun htop ↦ by
    rw [htop, WithTop.top_add] at h; exact WithTop.coe_ne_top (top_unique h)
  have hsupp := (InformationTheory.klDivWithTop_ne_top_iff p p_star).1 hne
  rwa [InformationTheory.klDivWithTop_eq_coe hsupp, ← WithTop.coe_add, WithTop.coe_le_coe] at h
end Pythagorean

/-! ### Reversed-KL alternating minimization characterizations -/

section ReversedAlternating
private lemma eq_zero_of_rowMargScale_eq_zero {ι κ : Type*} [Fintype κ] {N : Matrix ι κ ℝ}
    {r : ι → ℝ} (hN0 : ∀ i j, 0 ≤ N i j) (hr : ∀ i, 0 < r i) {i : ι} {j : κ}
    (hz : rowMargScale r N i j = 0) : N i j = 0 := by
  by_cases hsum : ∑ j', N i j' = 0
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hN0 i j').1 hsum j (Finset.mem_univ j)
  · rw [rowMargScale_apply_of_sum_ne_zero hsum] at hz
    exact (mul_eq_zero.1 hz).resolve_left
      (div_pos (hr i) ((Finset.sum_nonneg fun j' _ ↦ hN0 i j').lt_of_ne' hsum)).ne'

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A M N : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
/-- Unconditional row-scaling identity `extRelEntropy N (rowMargScale r N) = D(N 1 ‖ r)`. -/
theorem extRelEntropy_rowMargScale_rev_eq_klDivWithTop (hr : ∀ i, 0 < r i)
    (hN : N ∈ supportCone A) :
    extRelEntropy N (rowMargScale r N) =
      InformationTheory.klDivWithTop (fun i ↦ ∑ j, N i j) r := by
  obtain ⟨hN0, _⟩ := mem_supportCone_iff.1 hN
  have hsupp : ∀ i j, rowMargScale r N i j = 0 → N i j = 0 :=
    fun _ _ ↦ eq_zero_of_rowMargScale_eq_zero hN0 hr
  rw [extRelEntropy_eq_relEntropy hsupp,
    InformationTheory.klDivWithTop_eq_coe_sum_sub (fun i hi ↦ absurd hi (hr i).ne'),
    WithTop.coe_inj, relEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hsum : ∑ j, N i j = 0
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hN0 i j').1 hsum
    rw [hsum, zero_mul, zero_mul, sub_self]
    exact Finset.sum_eq_zero fun j _ ↦ by simp only [hz j (Finset.mem_univ j), zero_mul, sub_self]
  · have hpos : 0 < ∑ j, N i j := (Finset.sum_nonneg fun j' _ ↦ hN0 i j').lt_of_ne' hsum
    have hcell : ∀ j, N i j * Real.log (N i j) - N i j * Real.log (rowMargScale r N i j) =
        N i j * (Real.log (∑ j', N i j') - Real.log (r i)) := fun j ↦ by
      by_cases hNij : N i j = 0
      · simp only [hNij, zero_mul, sub_self]
      · rw [rowMargScale_apply_of_sum_ne_zero hsum,
          Real.log_mul (div_pos (hr i) hpos).ne' hNij, Real.log_div (hr i).ne' hsum]; ring
    simp_rw [hcell, ← Finset.sum_mul]; ring
/-- Finite row-scaling identity `relEntropy N (rowMargScale r N) = discreteKLDiv (N 1) r`. -/
theorem relEntropy_rowMargScale_rev_eq_discreteKLDiv (hr : ∀ i, 0 < r i)
    (hN : N ∈ supportCone A) :
    relEntropy N (rowMargScale r N) = InformationTheory.discreteKLDiv (fun i ↦ ∑ j, N i j) r := by
  have hsupp : ∀ i j, rowMargScale r N i j = 0 → N i j = 0 :=
    fun _ _ ↦ eq_zero_of_rowMargScale_eq_zero (mem_supportCone_iff.1 hN).1 hr
  have h := extRelEntropy_rowMargScale_rev_eq_klDivWithTop hr hN
  rwa [extRelEntropy_eq_relEntropy hsupp,
    InformationTheory.klDivWithTop_eq_coe (fun i hi ↦ absurd hi (hr i).ne'), WithTop.coe_inj] at h
/-- Unconditional variational characterization of row normalization for `D(N ‖ ·)`. -/
theorem alternating_row_inf_rev (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j)
    (hr : ∀ i, 0 < r i) (hN : N ∈ supportCone A) :
    IsLeast ((fun M ↦ extRelEntropy N M) '' rowMarginSlice A r)
      (extRelEntropy N (rowMargScale r N)) := by
  obtain ⟨hN0, _⟩ := mem_supportCone_iff.1 hN
  let M_star : Matrix ι κ ℝ :=
    of fun i j ↦ if ∑ j', N i j' = 0 then rowMargScale r A i j else rowMargScale r N i j
  have hA_rowS := rowMargScale_mem_rowMarginSlice (mem_supportCone_iff.2 ⟨hA, fun _ _ h ↦ h⟩)
    (fun i ↦ (hr i).le) hA_row
  have hN_cone := rowMargScale_mem_supportCone hN (fun i ↦ (hr i).le)
  have hM_star_mem : M_star ∈ rowMarginSlice A r := by
    refine mem_rowMarginSlice_iff.2 ⟨mem_supportCone_iff.2 ⟨fun i j ↦ ?_, fun i j hk ↦ ?_⟩,
      fun i ↦ ?_⟩
    · simp only [M_star, of_apply]; split_ifs <;> [exact hA_rowS.1.1 i j; exact hN_cone.1 i j]
    · simp only [M_star, of_apply]; split_ifs <;> [exact hA_rowS.1.2 i j hk; exact hN_cone.2 i j hk]
    · by_cases hsum : ∑ j', N i j' = 0
      · simp_rw [show ∀ j, M_star i j = rowMargScale r A i j from
          fun _ ↦ ite_eq_left_iff.2 fun h' ↦ absurd hsum h']; exact hA_rowS.2 i
      · simp_rw [show ∀ j, M_star i j = rowMargScale r N i j from
          fun _ ↦ ite_eq_right_iff.2 fun h' ↦ absurd h' hsum]; exact sum_rowMargScale_eq hsum
  have hsupp_star : ∀ i j, M_star i j = 0 → N i j = 0 := fun i j hz ↦ by
    by_cases hsum : ∑ j', N i j' = 0
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hN0 i j').1 hsum j (Finset.mem_univ j)
    · exact eq_zero_of_rowMargScale_eq_zero hN0 hr
        ((show M_star i j = rowMargScale r N i j from ite_eq_right_iff.2 fun h' ↦ absurd h' hsum) ▸
          hz)
  have hsupp_row : ∀ i j, rowMargScale r N i j = 0 → N i j = 0 :=
    fun _ _ ↦ eq_zero_of_rowMargScale_eq_zero hN0 hr
  have heq_star : extRelEntropy N M_star = extRelEntropy N (rowMargScale r N) := by
    rw [extRelEntropy_eq_relEntropy hsupp_star, extRelEntropy_eq_relEntropy hsupp_row,
      WithTop.coe_inj, relEntropy_def, relEntropy_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hsum : ∑ j', N i j' = 0
    · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hN0 i j').1 hsum j (Finset.mem_univ j)
      simp only [hz, zero_mul, sub_self]
    · rw [show M_star i j = rowMargScale r N i j from ite_eq_right_iff.2 fun h' ↦ absurd h' hsum]
  refine ⟨⟨M_star, hM_star_mem, heq_star⟩, ?_⟩
  rintro _ ⟨M, hM, rfl⟩; obtain ⟨⟨hM0, _⟩, hMr⟩ := mem_rowMarginSlice_iff.1 hM
  rw [extRelEntropy_rowMargScale_rev_eq_klDivWithTop hr hN,
    show r = fun i ↦ ∑ j, M i j from funext fun i ↦ (hMr i).symm]
  exact klDivWithTop_rowSum_le_extRelEntropy hN0 hM0
/-- When all row sums of `N ∈ supportCone A` are positive, `rowMargScale r N` minimizes
`extRelEntropy N ·` on `rowMarginSlice A r`. -/
theorem alternating_row_min_rev_of_pos (hr : ∀ i, 0 < r i) (hN : N ∈ supportCone A)
    (hpos : ∀ i, 0 < ∑ j, N i j) :
    rowMargScale r N ∈ rowMarginSlice A r ∧
      IsMinOn (fun M ↦ extRelEntropy N M) (rowMarginSlice A r) (rowMargScale r N) := by
  refine ⟨rowMargScale_mem_rowMarginSlice hN (fun i ↦ (hr i).le) hpos, isMinOn_iff.2 fun M hM ↦ ?_⟩
  obtain ⟨⟨hM0, _⟩, hMr⟩ := mem_rowMarginSlice_iff.1 hM
  rw [extRelEntropy_rowMargScale_rev_eq_klDivWithTop hr hN,
    show r = fun i ↦ ∑ j, M i j from funext fun i ↦ (hMr i).symm]
  exact klDivWithTop_rowSum_le_extRelEntropy (mem_supportCone_iff.1 hN).1 hM0
private lemma extRelEntropy_colMargScale_rev_eq_of_col_pos (hc : ∀ j, 0 < c j)
    (hpos : ∀ j, 0 < ∑ i, M i j) :
    extRelEntropy (colMargScale c M) M = InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) := by
  have hsupp : ∀ i j, M i j = 0 → colMargScale c M i j = 0 := fun i j hz ↦ by
    rw [colMargScale_apply, hz, mul_zero, ite_self]
  rw [extRelEntropy_eq_relEntropy hsupp,
    InformationTheory.klDivWithTop_eq_coe_sum_sub (fun j hj ↦ absurd hj (hpos j).ne'),
    WithTop.coe_inj, relEntropy_def, Finset.sum_comm (f := fun i j ↦
      colMargScale c M i j * Real.log (colMargScale c M i j) -
        colMargScale c M i j * Real.log (M i j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcell : ∀ i, colMargScale c M i j * Real.log (colMargScale c M i j) -
      colMargScale c M i j * Real.log (M i j) =
      ((c j / ∑ i', M i' j) * (Real.log (c j) - Real.log (∑ i', M i' j))) * M i j := fun i ↦ by
    by_cases hMij : M i j = 0
    · simp only [hMij, colMargScale_apply, mul_zero, ite_self, zero_mul, sub_self]
    · rw [colMargScale_apply_of_sum_ne_zero (hpos j).ne',
        Real.log_mul (div_pos (hc j) (hpos j)).ne' hMij,
        Real.log_div (hc j).ne' (hpos j).ne']; ring
  simp_rw [hcell, ← Finset.mul_sum]; rw [mul_right_comm, div_mul_cancel₀ (c j) (hpos j).ne']; ring
/-- Unconditional column-slice infimum `inf_{N ∈ C} D(N ‖ M) = D(c ‖ Mᵀ 1)`. -/
theorem alternating_col_inf_rev (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hc : ∀ j, 0 < c j) (hM : M ∈ supportCone A) :
    IsLeast ((fun N ↦ extRelEntropy N M) '' colMarginSlice A c)
      (InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j)) := by
  obtain ⟨hM0, _⟩ := mem_supportCone_iff.1 hM
  have hlb : ∀ N ∈ colMarginSlice A c,
      InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) ≤ extRelEntropy N M := fun N hN ↦ by
    obtain ⟨⟨hN0, _⟩, hNc⟩ := mem_colMarginSlice_iff.1 hN
    rw [show c = fun j ↦ ∑ i, N i j from funext fun j ↦ (hNc j).symm]
    exact klDivWithTop_colSum_le_extRelEntropy hN0 hM0
  by_cases hpos : ∀ j, 0 < ∑ i, M i j
  · refine ⟨⟨colMargScale c M, colMargScale_mem_colMarginSlice hM (fun j ↦ (hc j).le) hpos,
      extRelEntropy_colMargScale_rev_eq_of_col_pos hc hpos⟩, ?_⟩
    rintro _ ⟨N, hN, rfl⟩; exact hlb N hN
  · push Not at hpos; obtain ⟨j₀, hj₀⟩ := hpos
    have htop := (InformationTheory.klDivWithTop_eq_top_iff c (fun j ↦ ∑ i, M i j)).2
      ⟨j₀, (hc j₀).ne', le_antisymm hj₀ (Finset.sum_nonneg fun i _ ↦ hM0 i j₀)⟩
    have hA_mem := colMargScale_mem_colMarginSlice (mem_supportCone_iff.2 ⟨hA, fun _ _ h ↦ h⟩)
      (fun j ↦ (hc j).le) hA_col
    refine ⟨⟨colMargScale c A, hA_mem, (top_unique (htop ▸ hlb _ hA_mem)).trans htop.symm⟩, ?_⟩
    rintro _ ⟨N, hN, rfl⟩; exact hlb N hN
/-- Sharp zero-column-sum boundary for `extRelEntropy (colMargScale c M) M`. -/
theorem extRelEntropy_colMargScale_rev_eq_klDivWithTop_iff (hc : ∀ j, 0 < c j)
    (hM : M ∈ supportCone A) :
    extRelEntropy (colMargScale c M) M = InformationTheory.klDivWithTop c (fun j ↦ ∑ i, M i j) ↔
      ∀ j, 0 < ∑ i, M i j := by
  refine ⟨fun heq j ↦ ?_, extRelEntropy_colMargScale_rev_eq_of_col_pos hc⟩
  refine (Finset.sum_nonneg fun i _ ↦ (mem_supportCone_iff.1 hM).1 i j).lt_of_ne' fun hsum0 ↦ ?_
  have hne := (extRelEntropy_ne_top_iff (colMargScale c M) M).2 fun i' j' hz ↦ by
    rw [colMargScale_apply, hz, mul_zero, ite_self]
  exact hne (heq.trans ((InformationTheory.klDivWithTop_eq_top_iff _ _).2 ⟨j, (hc j).ne', hsum0⟩))
/-- Sharp variational characterization of `colMargScale c M` over `colMarginSlice A c`. -/
theorem alternating_col_min_rev_iff (hA : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
    (hc : ∀ j, 0 < c j) (hM : M ∈ supportCone A) :
    IsLeast ((fun N ↦ extRelEntropy N M) '' colMarginSlice A c)
        (extRelEntropy (colMargScale c M) M) ↔ ∀ j, 0 < ∑ i, M i j := by
  have hleast := alternating_col_inf_rev hA hA_col hc hM
  rw [← extRelEntropy_colMargScale_rev_eq_klDivWithTop_iff hc hM]
  exact ⟨fun h ↦ h.unique hleast, fun h ↦ h ▸ hleast⟩
end ReversedAlternating

/-! ### Reversed-KL five-point property, sublinear decay, and Sinkhorn limit optimality -/

private lemma relEntropy_smul_right_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : Matrix ι κ ℝ} {α : ℝ} (hα : 0 < α) (hPQ : ∀ i j, Q i j = 0 → P i j = 0) :
    relEntropy P (α • Q) = relEntropy P Q - (∑ i, ∑ j, P i j) * Real.log α := by
  rw [relEntropy_def, relEntropy_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hPij : P i j = 0
  · simp only [hPij, zero_mul, sub_self]
  · rw [show (α • Q) i j = α * Q i j from rfl,
      Real.log_mul hα.ne' (fun h0 ↦ hPij (hPQ i j h0))]; ring

section ReversedSinkhornStanding
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A M N M_star N_star : Matrix ι κ ℝ} {r : ι → ℝ} {c : κ → ℝ}
  (hA : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, 0 < ∑ j, A i j) (hA_col : ∀ j, 0 < ∑ i, A i j)
  (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j)
include hA hA_row hA_col hr hc

private lemma extRelEntropy_sinkhornPair_snd_fst_eq (k m : ℕ) :
    extRelEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c m).1 =
      ↑(relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c m).1) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (sinkhornPair_snd_eq_zero_iff hA hA_row hA_col hr hc k
    i j).2 ((sinkhornPair_fst_eq_zero_iff hA hA_row hA_col hr hc m i j).1 h0)
private lemma extRelEntropy_of_colMarginSlice_fst_eq (hN : N ∈ colMarginSlice A c) (k : ℕ) :
    extRelEntropy N (sinkhornPair A r c k).1 = ↑(relEntropy N (sinkhornPair A r c k).1) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (mem_supportCone_iff.1 (mem_colMarginSlice_iff.1 hN).1).2
    i j ((sinkhornPair_fst_eq_zero_iff hA hA_row hA_col hr hc k i j).1 h0)
private lemma extRelEntropy_of_colMarginSlice_snd_eq (hN : N ∈ colMarginSlice A c) (k : ℕ) :
    extRelEntropy N (sinkhornPair A r c k).2 = ↑(relEntropy N (sinkhornPair A r c k).2) :=
  extRelEntropy_eq_relEntropy fun i j h0 ↦ (mem_supportCone_iff.1 (mem_colMarginSlice_iff.1 hN).1).2
    i j ((sinkhornPair_snd_eq_zero_iff hA hA_row hA_col hr hc k i j).1 h0)
private lemma extRelEntropy_rev_ne_top_of_isMinOn
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.2 PQ.1)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) (M_star, N_star)) :
    extRelEntropy N_star M_star ≠ ⊤ := by
  have hle := isMinOn_iff.1 hmin (sinkhornPair A r c 0)
    ⟨sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc 0,
      sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc 0⟩
  rw [extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc 0 0] at hle
  exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
private lemma relEntropy_sub_relEntropy_sinkhornPair_succ_snd (hN : N ∈ colMarginSlice A c)
    (k : ℕ) :
    relEntropy N (sinkhornPair A r c k).1 - relEntropy N (sinkhornPair A r c (k + 1)).2 =
      ∑ j, c j * Real.log (c j / ∑ i, (sinkhornPair A r c k).1 i j) := by
  obtain ⟨⟨_, hNA⟩, hNc⟩ := mem_colMarginSlice_iff.1 hN
  have hc_pos := sum_sinkhornPair_fst_col_pos hA hA_row hA_col hr hc k
  rw [relEntropy_def, relEntropy_def, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦
    (N i j * Real.log (N i j) - N i j * Real.log ((sinkhornPair A r c k).1 i j)) -
      (N i j * Real.log (N i j) - N i j * Real.log ((sinkhornPair A r c (k + 1)).2 i j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcell : ∀ i, (N i j * Real.log (N i j) - N i j * Real.log ((sinkhornPair A r c k).1 i j)) -
      (N i j * Real.log (N i j) - N i j * Real.log ((sinkhornPair A r c (k + 1)).2 i j)) =
      N i j * Real.log (c j / ∑ i', (sinkhornPair A r c k).1 i' j) := fun i ↦ by
    by_cases hNij : N i j = 0
    · simp only [hNij, zero_mul, sub_self]
    · have hMk_ne : (sinkhornPair A r c k).1 i j ≠ 0 := fun h0 ↦
        hNij (hNA i j ((sinkhornPair_fst_eq_zero_iff hA hA_row hA_col hr hc k i j).1 h0))
      rw [sinkhornPair_succ_snd, colMargScale_apply_of_sum_ne_zero (hc_pos j).ne',
        Real.log_mul (div_pos (hc j) (hc_pos j)).ne' hMk_ne]; ring
  simp_rw [hcell, ← Finset.sum_mul, hNc j]
/-- Reversed-KL three-point identity in finite `Matrix.relEntropy`. -/
theorem three_point_property_rev_relEntropy (hN : N ∈ colMarginSlice A c) (k : ℕ) :
    relEntropy N (sinkhornPair A r c (k + 1)).2 +
        relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 =
      relEntropy N (sinkhornPair A r c k).1 := by
  have h1 := relEntropy_sub_relEntropy_sinkhornPair_succ_snd hA hA_row hA_col hr hc hN k
  have h2 := relEntropy_sub_relEntropy_sinkhornPair_succ_snd hA hA_row hA_col hr hc
    (sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc (k + 1)) k
  rw [relEntropy_self, sub_zero] at h2; linarith only [h1, h2]
/-- Reversed-KL three-point identity in `extRelEntropy`. -/
theorem three_point_property_rev (hN : N ∈ colMarginSlice A c) (k : ℕ) :
    extRelEntropy N (sinkhornPair A r c (k + 1)).2 +
        extRelEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 =
      extRelEntropy N (sinkhornPair A r c k).1 := by
  rw [extRelEntropy_of_colMarginSlice_snd_eq hA hA_row hA_col hr hc hN (k + 1),
    extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc (k + 1) k,
    extRelEntropy_of_colMarginSlice_fst_eq hA hA_row hA_col hr hc hN k, ← WithTop.coe_add,
    three_point_property_rev_relEntropy hA hA_row hA_col hr hc hN k]
/-- Reversed-KL four-point inequality in finite `Matrix.relEntropy`. -/
theorem four_point_property_rev_relEntropy (hM : M ∈ rowMarginSlice A r)
    (hN : N ∈ colMarginSlice A c) (hNM : ∀ i j, M i j = 0 → N i j = 0) (k : ℕ) :
    relEntropy N (sinkhornPair A r c k).1 ≤
      relEntropy N (sinkhornPair A r c k).2 + relEntropy N M := by
  obtain ⟨⟨hM0, _⟩, hMr⟩ := mem_rowMarginSlice_iff.1 hM
  obtain ⟨⟨hN0, hNA⟩, hNc⟩ := mem_colMarginSlice_iff.1 hN
  let p : ι → ℝ := fun i ↦ ∑ j, N i j; let q : ι → ℝ := fun i ↦ ∑ j, (sinkhornPair A r c k).2 i j
  have hq_pos : ∀ i, 0 < q i := sum_sinkhornPair_snd_row_pos hA hA_row hA_col hr hc k
  have hdiff : relEntropy N (sinkhornPair A r c k).1 - relEntropy N (sinkhornPair A r c k).2 =
      ∑ i, p i * (Real.log (q i) - Real.log (r i)) := by
    rw [relEntropy_def, relEntropy_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    have hcell : ∀ j, (N i j * Real.log (N i j) - N i j * Real.log ((sinkhornPair A r c k).1 i j)) -
        (N i j * Real.log (N i j) - N i j * Real.log ((sinkhornPair A r c k).2 i j)) =
        N i j * (Real.log (q i) - Real.log (r i)) := fun j ↦ by
      by_cases hNij : N i j = 0
      · simp only [hNij, zero_mul, sub_self]
      · have hNk_ne : (sinkhornPair A r c k).2 i j ≠ 0 := fun h0 ↦
          hNij (hNA i j ((sinkhornPair_snd_eq_zero_iff hA hA_row hA_col hr hc k i j).1 h0))
        rw [sinkhornPair_fst, rowMargScale_apply_of_sum_ne_zero (hq_pos i).ne',
          Real.log_mul (div_pos (hr i) (hq_pos i)).ne' hNk_ne,
          Real.log_div (hr i).ne' (hq_pos i).ne']; ring
    simp_rw [hcell, ← Finset.sum_mul]; rfl
  have hrow_le : ∑ i, (p i * Real.log (p i) - p i * Real.log (r i)) ≤ relEntropy N M := by
    have h1 := klDivWithTop_rowSum_le_extRelEntropy hN0 hM0
    rwa [show (fun i ↦ ∑ j, M i j) = r from funext hMr,
      InformationTheory.klDivWithTop_eq_coe_sum_sub (fun i hi ↦ absurd hi (hr i).ne'),
      extRelEntropy_eq_relEntropy hNM, WithTop.coe_le_coe] at h1
  have hpq_nonneg : 0 ≤ ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
    have hp_sum : ∑ i, p i = ∑ j, c j := by
      change (∑ i, ∑ j, N i j) = ∑ j, c j
      rw [Finset.sum_comm (f := fun i j ↦ N i j)]; exact Finset.sum_congr rfl fun j _ ↦ hNc j
    have hq_sum : ∑ i, q i = ∑ j, c j := by
      change (∑ i, ∑ j, (sinkhornPair A r c k).2 i j) = ∑ j, c j
      rw [Finset.sum_comm (f := fun i j ↦ (sinkhornPair A r c k).2 i j)]
      exact Finset.sum_congr rfl fun j _ ↦ sum_sinkhornPair_snd_col hA hA_row hA_col hr hc k j
    have hkl := InformationTheory.klDivWithTop_nonneg_of_sum_le
      (fun i ↦ Finset.sum_nonneg fun j _ ↦ hN0 i j) (fun i ↦ (hq_pos i).le) (by rw [hp_sum, hq_sum])
    rwa [InformationTheory.klDivWithTop_eq_coe_sum_sub (fun i hi ↦ absurd hi (hq_pos i).ne'),
      WithTop.coe_nonneg] at hkl
  have hcomb : ∑ i, (p i * Real.log (p i) - p i * Real.log (r i)) =
      (∑ i, p i * (Real.log (q i) - Real.log (r i))) +
        ∑ i, (p i * Real.log (p i) - p i * Real.log (q i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith only [hdiff, hrow_le, hpq_nonneg, hcomb]
/-- Reversed-KL four-point inequality in `extRelEntropy`. -/
theorem four_point_property_rev (hM : M ∈ rowMarginSlice A r) (hN : N ∈ colMarginSlice A c)
    (k : ℕ) :
    extRelEntropy N (sinkhornPair A r c k).1 ≤
      extRelEntropy N (sinkhornPair A r c k).2 + extRelEntropy N M := by
  rw [extRelEntropy_of_colMarginSlice_fst_eq hA hA_row hA_col hr hc hN k,
    extRelEntropy_of_colMarginSlice_snd_eq hA hA_row hA_col hr hc hN k]
  by_cases htop : extRelEntropy N M = ⊤
  · rw [htop, WithTop.add_top]; exact le_top
  · have hNM := (extRelEntropy_ne_top_iff N M).1 htop
    rw [extRelEntropy_eq_relEntropy hNM, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact four_point_property_rev_relEntropy hA hA_row hA_col hr hc hM hN hNM k
/-- Reversed-KL five-point inequality in finite `Matrix.relEntropy`. -/
theorem five_point_property_rev_relEntropy (hM : M ∈ rowMarginSlice A r)
    (hN : N ∈ colMarginSlice A c) (hNM : ∀ i j, M i j = 0 → N i j = 0) (k : ℕ) :
    relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 +
        relEntropy N (sinkhornPair A r c (k + 1)).1 ≤
      relEntropy N M + relEntropy N (sinkhornPair A r c k).1 := by
  linarith only [three_point_property_rev_relEntropy hA hA_row hA_col hr hc hN k,
    four_point_property_rev_relEntropy hA hA_row hA_col hr hc hM hN hNM (k + 1)]
/-- Reversed-KL five-point inequality in `extRelEntropy`. -/
theorem five_point_property_rev (hM : M ∈ rowMarginSlice A r) (hN : N ∈ colMarginSlice A c)
    (k : ℕ) :
    extRelEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 +
        extRelEntropy N (sinkhornPair A r c (k + 1)).1 ≤
      extRelEntropy N M + extRelEntropy N (sinkhornPair A r c k).1 := by
  rw [extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc (k + 1) k,
    extRelEntropy_of_colMarginSlice_fst_eq hA hA_row hA_col hr hc hN (k + 1),
    extRelEntropy_of_colMarginSlice_fst_eq hA hA_row hA_col hr hc hN k, ← WithTop.coe_add]
  by_cases htop : extRelEntropy N M = ⊤
  · rw [htop, WithTop.top_add]; exact le_top
  · have hNM := (extRelEntropy_ne_top_iff N M).1 htop
    rw [extRelEntropy_eq_relEntropy hNM, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact five_point_property_rev_relEntropy hA hA_row hA_col hr hc hM hN hNM k
/-- Column-step monotonicity in reversed KL: `D(N_{k+1} ‖ M_k) ≤ D(N_k ‖ M_k)`. -/
theorem relEntropy_sinkhornPair_rev_succ_snd_le (k : ℕ) :
    relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 ≤
      relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1 := by
  have hleast := (alternating_col_min_rev_iff hA hA_col hc (mem_rowMarginSlice_iff.1
    (sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc k)).1).2
    (sum_sinkhornPair_fst_col_pos hA hA_row hA_col hr hc k)
  have hle := hleast.2 ⟨(sinkhornPair A r c k).2,
    sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc k, rfl⟩
  dsimp only at hle
  rwa [← sinkhornPair_succ_snd,
    extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc (k + 1) k,
    extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc k k, WithTop.coe_le_coe] at hle
/-- Row-step monotonicity in reversed KL: `D(N_{k+1} ‖ M_{k+1}) ≤ D(N_{k+1} ‖ M_k)`. -/
theorem relEntropy_sinkhornPair_rev_succ_le_succ_snd (k : ℕ) :
    relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c (k + 1)).1 ≤
      relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 := by
  have hmin := (alternating_row_min_rev_of_pos hr (mem_colMarginSlice_iff.1
    (sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc (k + 1))).1
    (sum_sinkhornPair_snd_row_pos hA hA_row hA_col hr hc (k + 1))).2
  have hle := isMinOn_iff.1 hmin (sinkhornPair A r c k).1
    (sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc k)
  rwa [← sinkhornPair_fst,
    extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc (k + 1) (k + 1),
    extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc (k + 1) k,
    WithTop.coe_le_coe] at hle
/-- Combined alternating-step monotonicity inequalities for the reversed-KL Sinkhorn objective. -/
theorem relEntropy_sinkhornPair_rev_succ_le (k : ℕ) :
    relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 ≤
        relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1 ∧
      relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c (k + 1)).1 ≤
        relEntropy (sinkhornPair A r c (k + 1)).2 (sinkhornPair A r c k).1 :=
  ⟨relEntropy_sinkhornPair_rev_succ_snd_le hA hA_row hA_col hr hc k,
    relEntropy_sinkhornPair_rev_succ_le_succ_snd hA hA_row hA_col hr hc k⟩
/-- Monotonicity of the reversed-KL Sinkhorn objective `k ↦ D(N_k ‖ M_k)`. -/
theorem antitone_relEntropy_sinkhorn_rev :
    Antitone fun k ↦ relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1 :=
  antitone_nat_of_succ_le fun k ↦
    (relEntropy_sinkhornPair_rev_succ_le_succ_snd hA hA_row hA_col hr hc k).trans
      (relEntropy_sinkhornPair_rev_succ_snd_le hA hA_row hA_col hr hc k)
/-- Sublinear `O(1 / ℓ)` decay of the reversed-KL Sinkhorn objective for any joint minimizer. -/
theorem sublinear_rate_rev (hM_star : M_star ∈ rowMarginSlice A r)
    (hN_star : N_star ∈ colMarginSlice A c)
    (hmin : IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.2 PQ.1)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) (M_star, N_star)) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    relEntropy (sinkhornPair A r c ℓ).2 (sinkhornPair A r c ℓ).1 - relEntropy N_star M_star ≤
      relEntropy N_star (((∑ j, c j) / (∑ i, r i)) • (sinkhornPair A r c 0).1) / (ℓ : ℝ) := by
  by_cases hne : IsEmpty ι
  · simp only [relEntropy_def, Finset.univ_eq_empty, Finset.sum_empty, sub_self, zero_div, le_rfl]
  have : Nonempty ι := not_isEmpty_iff.mp hne; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hR_pos : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  have : Nonempty κ := by
    by_contra hκ_empty; rw [not_nonempty_iff] at hκ_empty
    exact (hA_row i₀).ne' (Finset.sum_eq_zero fun j _ ↦ (IsEmpty.false j).elim)
  have hC_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hsupp : ∀ i j, M_star i j = 0 → N_star i j = 0 := (extRelEntropy_ne_top_iff _ _).1
    (extRelEntropy_rev_ne_top_of_isMinOn hA hA_row hA_col hr hc hmin)
  have hanti := antitone_relEntropy_sinkhorn_rev hA hA_row hA_col hr hc
  have htel : (ℓ : ℝ) * (relEntropy (sinkhornPair A r c ℓ).2 (sinkhornPair A r c ℓ).1 -
      relEntropy N_star M_star) ≤
      relEntropy N_star (sinkhornPair A r c 0).1 - relEntropy N_star (sinkhornPair A r c ℓ).1 := by
    calc (ℓ : ℝ) * (relEntropy (sinkhornPair A r c ℓ).2 (sinkhornPair A r c ℓ).1 -
            relEntropy N_star M_star)
        = ∑ _k ∈ Finset.range ℓ, (relEntropy (sinkhornPair A r c ℓ).2 (sinkhornPair A r c ℓ).1 -
            relEntropy N_star M_star) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range ℓ, (relEntropy (sinkhornPair A r c (k + 1)).2
            (sinkhornPair A r c k).1 - relEntropy N_star M_star) := Finset.sum_le_sum fun k hk ↦
          sub_le_sub_right ((hanti (Nat.succ_le_of_lt (Finset.mem_range.1 hk))).trans
            (relEntropy_sinkhornPair_rev_succ_le_succ_snd hA hA_row hA_col hr hc k)) _
      _ ≤ ∑ k ∈ Finset.range ℓ, (relEntropy N_star (sinkhornPair A r c k).1 -
            relEntropy N_star (sinkhornPair A r c (k + 1)).1) := Finset.sum_le_sum fun k _ ↦ by
          linarith only [five_point_property_rev_relEntropy hA hA_row hA_col hr hc hM_star hN_star
            hsupp k]
      _ = relEntropy N_star (sinkhornPair A r c 0).1 -
            relEntropy N_star (sinkhornPair A r c ℓ).1 :=
          Finset.sum_range_sub' (fun k ↦ relEntropy N_star (sinkhornPair A r c k).1) ℓ
  set α : ℝ := (∑ j, c j) / (∑ i, r i); have hα_pos : 0 < α := div_pos hC_pos hR_pos
  have hsupp_k : ∀ k i j, (sinkhornPair A r c k).1 i j = 0 → N_star i j = 0 := fun k i j h0 ↦
    (mem_supportCone_iff.1 (mem_colMarginSlice_iff.1 hN_star).1).2 i j
      ((sinkhornPair_fst_eq_zero_iff hA hA_row hA_col hr hc k i j).1 h0)
  have hdiff_eq : relEntropy N_star (sinkhornPair A r c 0).1 -
      relEntropy N_star (sinkhornPair A r c ℓ).1 =
      relEntropy N_star (α • (sinkhornPair A r c 0).1) -
        relEntropy N_star (α • (sinkhornPair A r c ℓ).1) := by
    rw [relEntropy_smul_right_eq hα_pos (hsupp_k 0), relEntropy_smul_right_eq hα_pos (hsupp_k ℓ)]
    ring
  have hnonnegℓ : 0 ≤ relEntropy N_star (α • (sinkhornPair A r c ℓ).1) := by
    obtain ⟨⟨hN0, _⟩, hNc⟩ := mem_colMarginSlice_iff.1 hN_star
    have hMℓ_nn : ∀ i j, 0 ≤ (α • (sinkhornPair A r c ℓ).1) i j := fun i j ↦ mul_nonneg hα_pos.le
      ((mem_supportCone_iff.1 (mem_rowMarginSlice_iff.1
        (sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc ℓ)).1).1 i j)
    have hsupp_smul : ∀ i j, (α • (sinkhornPair A r c ℓ).1) i j = 0 → N_star i j = 0 :=
      fun i j h0 ↦ by
        rw [show (α • (sinkhornPair A r c ℓ).1) i j = α * (sinkhornPair A r c ℓ).1 i j from rfl]
          at h0
        exact hsupp_k ℓ i j ((mul_eq_zero.1 h0).resolve_left hα_pos.ne')
    have hmass : ∑ i, ∑ j, N_star i j = ∑ i, ∑ j, (α • (sinkhornPair A r c ℓ).1) i j := by
      have hN_sum : ∑ i, ∑ j, N_star i j = ∑ j, c j := by
        rw [Finset.sum_comm (f := fun i j ↦ N_star i j)]; exact Finset.sum_congr rfl fun j _ ↦ hNc j
      have hM_sum : ∑ i, ∑ j, (α • (sinkhornPair A r c ℓ).1) i j = ∑ j, c j := by
        have h1 : ∀ i, ∑ j, (α • (sinkhornPair A r c ℓ).1) i j = α * r i := fun i ↦ by
          calc ∑ j, (α • (sinkhornPair A r c ℓ).1) i j
              = ∑ j, α * (sinkhornPair A r c ℓ).1 i j := rfl
            _ = α * ∑ j, (sinkhornPair A r c ℓ).1 i j := (Finset.mul_sum _ _ _).symm
            _ = α * r i := by rw [sum_sinkhornPair_fst_row hA hA_row hA_col hr hc ℓ i]
        simp_rw [h1, ← Finset.mul_sum]; dsimp only [α]; exact div_mul_cancel₀ _ hR_pos.ne'
      rw [hN_sum, hM_sum]
    have h := extRelEntropy_nonneg_of_sum_eq hN0 hMℓ_nn hmass
    rwa [extRelEntropy_eq_relEntropy hsupp_smul, WithTop.coe_nonneg] at h
  rw [le_div_iff₀ (Nat.cast_pos.2 hℓ), mul_comm]
  exact htel.trans (hdiff_eq ▸ sub_le_self _ hnonnegℓ)
/-- `sinkhornLimit A r c` minimizes `(M, N) ↦ extRelEntropy N M` on
`rowMarginSlice A r ×ˢ colMarginSlice A c`. -/
theorem isMinOn_extRelEntropy_rev_sinkhornLimit :
    IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.2 PQ.1)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) (sinkhornLimit A r c) := by
  have hlsc : LowerSemicontinuousOn
      (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.2 PQ.1)
      (rowMarginSlice A r ×ˢ colMarginSlice A c) :=
    lowerSemicontinuousOn_extRelEntropy.comp continuous_swap.continuousOn
      fun _ hPQ ↦ ⟨hPQ.2.1.1, hPQ.1.1.1⟩
  obtain ⟨⟨M₀, N₀⟩, hMN₀, hmin₀⟩ := hlsc.exists_isMinOn
    (Set.Nonempty.prod
      ⟨(sinkhornPair A r c 0).1, sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc 0⟩
      ⟨(sinkhornPair A r c 0).2, sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc 0⟩)
    ((isCompact_rowMarginSlice A r).prod (isCompact_colMarginSlice A c))
  have hsupp₀ := (extRelEntropy_ne_top_iff N₀ M₀).1
    (extRelEntropy_rev_ne_top_of_isMinOn hA hA_row hA_col hr hc hmin₀)
  let α : ℝ := relEntropy N₀ M₀
  have hobj_ge : ∀ k, α ≤ relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1 := fun k ↦ by
    have h := isMinOn_iff.1 hmin₀ (sinkhornPair A r c k)
      ⟨sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc k,
        sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc k⟩
    rwa [extRelEntropy_eq_relEntropy hsupp₀,
      extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc k k, WithTop.coe_le_coe] at h
  have hobj_tendsto : Tendsto
      (fun k ↦ relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1) atTop (𝓝 α) := by
    set C_num : ℝ := relEntropy N₀ (((∑ j, c j) / (∑ i, r i)) • (sinkhornPair A r c 0).1)
    have hdiv : Tendsto (fun k : ℕ ↦ α + C_num / (k : ℝ)) atTop (𝓝 α) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := C_num)).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Filter.Eventually.of_forall hobj_ge) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h := sublinear_rate_rev hA hA_row hA_col hr hc hMN₀.1 hMN₀.2 hmin₀ hk
    dsimp only [α, C_num] at h ⊢; linarith only [h]
  have hsupp_lim : ∀ i j, (sinkhornLimit A r c).1 i j = 0 → (sinkhornLimit A r c).2 i j = 0 :=
    fun i j ↦ (sinkhornLimit_eq_zero_iff hA hA_row hA_col hr hc i j).1
  have hlim_le : relEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1 ≤ α := by
    refine le_of_not_gt fun hgt ↦ ?_
    set γ : ℝ := (α + relEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1) / 2
    have hlt : (γ : WithTop ℝ) < extRelEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1 := by
      rw [extRelEntropy_eq_relEntropy hsupp_lim, WithTop.coe_lt_coe]; dsimp only [γ]
      linarith only [hgt]
    have htendW : Tendsto (sinkhornPair A r c) atTop
        (𝓝[rowMarginSlice A r ×ˢ colMarginSlice A c] (sinkhornLimit A r c)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_sinkhornPair_sinkhornLimit hA hA_row hA_col hr hc,
        Filter.Eventually.of_forall fun k ↦
          ⟨sinkhornPair_fst_mem_rowMarginSlice hA hA_row hA_col hr hc k,
            sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc k⟩⟩
    have hev := htendW.eventually (hlsc (sinkhornLimit A r c)
      (sinkhornLimit_mem_prod hA hA_row hA_col hr hc) (γ : WithTop ℝ) hlt)
    have hγ_le : γ ≤ α := ge_of_tendsto hobj_tendsto (hev.mono fun k hk ↦ by
      change (γ : WithTop ℝ) < extRelEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1 at hk
      rw [extRelEntropy_sinkhornPair_snd_fst_eq hA hA_row hA_col hr hc k k,
        WithTop.coe_lt_coe] at hk; exact hk.le)
    dsimp only [γ] at hγ_le; linarith only [hgt, hγ_le]
  rw [isMinOn_iff]; intro PQ hPQ; have h := isMinOn_iff.1 hmin₀ PQ hPQ
  rw [extRelEntropy_eq_relEntropy hsupp₀] at h; rw [extRelEntropy_eq_relEntropy hsupp_lim]
  exact (WithTop.coe_le_coe.2 hlim_le).trans h
/-- Sublinear `O(1 / ℓ)` decay of the reversed-KL objective relative to `sinkhornLimit A r c`. -/
theorem sublinear_rate_rev_sinkhornLimit {ℓ : ℕ} (hℓ : 0 < ℓ) :
    relEntropy (sinkhornPair A r c ℓ).2 (sinkhornPair A r c ℓ).1 -
        relEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1 ≤
      relEntropy (sinkhornLimit A r c).2
        (((∑ j, c j) / (∑ i, r i)) • (sinkhornPair A r c 0).1) / (ℓ : ℝ) :=
  sublinear_rate_rev hA hA_row hA_col hr hc
    (sinkhornLimit_fst_mem_rowMarginSlice hA hA_row hA_col hr hc)
    (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)
    (isMinOn_extRelEntropy_rev_sinkhornLimit hA hA_row hA_col hr hc) hℓ
/-- Reversed-KL Sinkhorn objective at iterate `k` equals `discreteKLDiv (N_k 1) r`. -/
theorem relEntropy_sinkhornPair_rev_eq_discreteKLDiv (k : ℕ) :
    relEntropy (sinkhornPair A r c k).2 (sinkhornPair A r c k).1 =
      InformationTheory.discreteKLDiv (fun i ↦ ∑ j, (sinkhornPair A r c k).2 i j) r := by
  rw [sinkhornPair_fst]
  exact relEntropy_rowMargScale_rev_eq_discreteKLDiv hr
    (mem_colMarginSlice_iff.1 (sinkhornPair_snd_mem_colMarginSlice hA hA_row hA_col hr hc k)).1
/-- Reversed-KL objective at `sinkhornLimit A r c` equals `discreteKLDiv (N* 1) r`. -/
theorem relEntropy_sinkhornLimit_rev_eq_discreteKLDiv :
    relEntropy (sinkhornLimit A r c).2 (sinkhornLimit A r c).1 =
      InformationTheory.discreteKLDiv (fun i ↦ ∑ j, (sinkhornLimit A r c).2 i j) r := by
  rw [sinkhornLimit_fst_eq_rowMargScale hA hA_row hA_col hr hc]
  exact relEntropy_rowMargScale_rev_eq_discreteKLDiv hr
    (mem_colMarginSlice_iff.1 (sinkhornLimit_snd_mem_colMarginSlice hA hA_row hA_col hr hc)).1
end ReversedSinkhornStanding

end Papers.arxiv_2204_07425
