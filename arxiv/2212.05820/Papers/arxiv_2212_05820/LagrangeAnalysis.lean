module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2212_05820.DiscreteOptimality

/-!
# KKT Multiplier Polynomials, Support Classification, and Appendix B

This module formalizes the polynomial and algebraic core of Section 3.1 and Appendix B of
Tomohiro Nishiyama, *"Lower Bounds for the Total Variation Distance Given Means and Variances
of Distributions"* (`arXiv:2212.05820v2`):

- Section 3.1, Lemma 5 (`lem_lagrange`, lines 394–405):
  `lagrange_multiplier_polys_ne_zero`, showing that the quadratic multiplier polynomials
  `ϕ(x) - 1`, `ψ(x) - 1`, and `ϕ(x) + ψ(x)` are non-zero whenever `p ≠ q` on active support
  indices `KKTSupportConds`.
- Appendix B (`deri_appendix`, lines 587–618) and Cases (C)–(D) of Lemma 3 (Eqs. (40)–(41),
  lines 425–439): `caseC_probTvDist_eq_and_gt` and `caseD_probTvDist_eq_and_gt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Quadratic Multiplier Polynomials -/

/-- Quadratic multiplier polynomial `c₀ + c₁ t + c₂ t²`. -/
@[nolint defsWithUnderscore]
def qPoly (c : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  c 0 + c 1 * t + c 2 * t ^ 2

@[simp] lemma qPoly_apply (c : Fin 3 → ℝ) (t : ℝ) :
    qPoly c t = c 0 + c 1 * t + c 2 * t ^ 2 := by
  rfl

/-- Derivative `c₁ + 2 c₂ t` of `qPoly c`. -/
@[nolint defsWithUnderscore]
def qPolyDeriv (c : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  c 1 + 2 * c 2 * t

@[simp] lemma qPolyDeriv_apply (c : Fin 3 → ℝ) (t : ℝ) :
    qPolyDeriv c t = c 1 + 2 * c 2 * t := by
  rfl

private lemma qPoly_eq_vertex {c : Fin 3 → ℝ} {x0 v0 : ℝ}
    (hv : qPoly c x0 = v0) (hd : qPolyDeriv c x0 = 0) (t : ℝ) :
    qPoly c t = c 2 * (t - x0) ^ 2 + v0 := by
  dsimp [qPoly, qPolyDeriv] at hv hd ⊢
  linear_combination hv + (t - x0) * hd

private lemma qPoly_eq_two_roots {c : Fin 3 → ℝ} {x1 x2 v0 : ℝ} (hne : x1 ≠ x2)
    (h1 : qPoly c x1 = v0) (h2 : qPoly c x2 = v0) (t : ℝ) :
    qPoly c t = c 2 * (t - x1) * (t - x2) + v0 := by
  dsimp [qPoly] at h1 h2 ⊢
  have hlin : c 1 + c 2 * (x1 + x2) = 0 := by
    have hd : (x2 - x1) * (c 1 + c 2 * (x1 + x2)) = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne.symm)
  linear_combination h1 + (t - x1) * hlin

private lemma qPoly_three_roots_const {c : Fin 3 → ℝ} {x1 x2 x3 v0 : ℝ}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (h1 : qPoly c x1 = v0) (h2 : qPoly c x2 = v0) (h3 : qPoly c x3 = v0) :
    c 2 = 0 ∧ c 1 = 0 ∧ c 0 = v0 := by
  have h3' := qPoly_eq_two_roots h12 h1 h2 x3
  rw [h3] at h3'
  have hc2 : c 2 = 0 := by
    have hm : c 2 * (x3 - x1) * (x3 - x2) = 0 := by linarith
    rcases mul_eq_zero.mp hm with hm1 | h0
    · exact (mul_eq_zero.mp hm1).resolve_right (sub_ne_zero.mpr h13.symm)
    · exact False.elim ((sub_ne_zero.mpr h23.symm) h0)
  have hv1 := qPoly_eq_two_roots h12 h1 h2 (x1 + 1)
  dsimp [qPoly] at h1 hv1
  have hc1 : c 1 = 0 := by rw [hc2] at h1 hv1; linarith
  have hc0 : c 0 = v0 := by rw [hc2, hc1] at h1; linarith
  exact ⟨hc2, hc1, hc0⟩

private lemma qPoly_vertex_and_other_const {c : Fin 3 → ℝ} {x1 x2 v0 : ℝ}
    (h12 : x1 ≠ x2) (hv : qPoly c x1 = v0) (hd : qPolyDeriv c x1 = 0)
    (h2 : qPoly c x2 = v0) :
    c 2 = 0 ∧ c 1 = 0 ∧ c 0 = v0 := by
  have h2' := qPoly_eq_vertex hv hd x2
  rw [h2] at h2'
  have hc2 : c 2 = 0 :=
    (mul_eq_zero.mp (by linarith : c 2 * (x2 - x1) ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 (sub_ne_zero.mpr h12.symm))
  dsimp [qPoly, qPolyDeriv] at hv hd
  have hc1 : c 1 = 0 := by rw [hc2] at hd; linarith
  have hc0 : c 0 = v0 := by rw [hc2, hc1] at hv; linarith
  exact ⟨hc2, hc1, hc0⟩

private lemma qPoly_two_vertices_const {c : Fin 3 → ℝ} {x1 x2 v0 : ℝ}
    (h12 : x1 ≠ x2) (hv : qPoly c x1 = v0) (hd1 : qPolyDeriv c x1 = 0)
    (hd2 : qPolyDeriv c x2 = 0) :
    c 2 = 0 ∧ c 1 = 0 ∧ c 0 = v0 := by
  dsimp [qPoly, qPolyDeriv] at hv hd1 hd2
  have hc2 : c 2 = 0 := by
    have hm : 2 * c 2 * (x2 - x1) = 0 := by linarith
    rcases mul_eq_zero.mp hm with hm1 | h0
    · exact (mul_eq_zero.mp hm1).resolve_left two_ne_zero
    · exact False.elim ((sub_ne_zero.mpr h12.symm) h0)
  have hc1 : c 1 = 0 := by rw [hc2] at hd1; linarith
  have hc0 : c 0 = v0 := by rw [hc2, hc1] at hv; linarith
  exact ⟨hc2, hc1, hc0⟩

private lemma qPoly_sum_vertices_plus_one_impossible {l n : Fin 3 → ℝ} {x1 x2 : ℝ}
    (h12 : x1 ≠ x2)
    (hlv : qPoly l x1 = 1) (hld : qPolyDeriv l x1 = 0)
    (hnv : qPoly n x2 = 1) (hnd : qPolyDeriv n x2 = 0)
    (hsum : ∀ t, qPoly l t + qPoly n t = 0) : False := by
  have hs0 := hsum 0
  have hs1 := hsum 1
  have hsm1 := hsum (-1)
  dsimp [qPoly] at hs0 hs1 hsm1
  have hc0 : l 0 + n 0 = 0 := by linarith
  have hc2 : l 2 + n 2 = 0 := by linarith
  have hc1 : l 1 + n 1 = 0 := by linarith
  dsimp [qPoly, qPolyDeriv] at hlv hld hnv hnd
  have hl2 : l 2 = 0 := by
    have hm : 2 * l 2 * (x1 - x2) = 0 := by linear_combination hld + hnd - hc1 - 2 * x2 * hc2
    rcases mul_eq_zero.mp hm with hm1 | h0
    · exact (mul_eq_zero.mp hm1).resolve_left two_ne_zero
    · exact False.elim ((sub_ne_zero.mpr h12) h0)
  have hn2 : n 2 = 0 := by linarith
  have hl1 : l 1 = 0 := by rw [hl2] at hld; linarith
  have hn1 : n 1 = 0 := by rw [hn2] at hnd; linarith
  rw [hl2, hl1] at hlv
  rw [hn2, hn1] at hnv
  linarith

private lemma exists_pos_sub_of_ne {m : ℕ} {p q : Fin m → ℝ}
    (hp_sum : ∑ i, p i = 1) (hq_sum : ∑ i, q i = 1) (hpq_ne : p ≠ q) :
    ∃ i, q i < p i := by
  by_contra hno
  push Not at hno
  have heq : ∀ i ∈ Finset.univ, q i - p i = 0 := by
    rw [← Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hno i))]
    simp [Finset.sum_sub_distrib, hp_sum, hq_sum]
  exact hpq_ne (funext fun i ↦ (sub_eq_zero.mp (heq i (Finset.mem_univ i))).symm)

/-! ### KKT Stationarity System on Active Support Points (Lemma 5) -/

/-- KKT multiplier conditions for `(x, p, q)` on active support indices `i : Fin m`
(`p i + q i > 0` for all `i`) with quadratic multiplier coefficients `lam, nu : Fin 3 → ℝ`
and signs `s : Fin m → ℝ`. -/
structure KKTSupportConds {m : ℕ} (x p q : Fin m → ℝ)
    (lam nu : Fin 3 → ℝ) (s : Fin m → ℝ) : Prop where
  hx_inj : Function.Injective x
  hp_nn : ∀ i, 0 ≤ p i
  hp_sum : ∑ i, p i = 1
  hq_nn : ∀ i, 0 ≤ q i
  hq_sum : ∑ i, q i = 1
  hactive : ∀ i, 0 < p i + q i
  hpq_ne : p ≠ q
  hsign : ∀ i, s i = 1 ∨ s i = -1
  hpq_cond : ∀ i, 0 < p i → 0 < q i → p i ≠ q i →
    0 < s i * (p i - q i) ∧
    qPoly lam (x i) = s i ∧ qPoly nu (x i) = -s i ∧
    p i * qPolyDeriv lam (x i) + q i * qPolyDeriv nu (x i) = 0
  heq_cond : ∀ i, 0 < p i → p i = q i →
    qPoly lam (x i) + qPoly nu (x i) = 0 ∧
    qPolyDeriv lam (x i) + qPolyDeriv nu (x i) = 0
  hq0_cond : ∀ i, 0 < p i → q i = 0 →
    qPoly lam (x i) = 1 ∧ qPolyDeriv lam (x i) = 0 ∧ qPoly nu (x i) ≤ -1
  hp0_cond : ∀ i, p i = 0 → 0 < q i →
    qPoly nu (x i) = 1 ∧ qPolyDeriv nu (x i) = 0 ∧ qPoly lam (x i) ≤ -1

private lemma KKTSupportConds.swap {m : ℕ} {x p q : Fin m → ℝ}
    {lam nu : Fin 3 → ℝ} {s : Fin m → ℝ}
    (h : KKTSupportConds x p q lam nu s) :
    KKTSupportConds x q p nu lam (fun i ↦ -s i) where
  hx_inj := h.hx_inj
  hp_nn := h.hq_nn
  hp_sum := h.hq_sum
  hq_nn := h.hp_nn
  hq_sum := h.hp_sum
  hactive i := by linarith [h.hactive i]
  hpq_ne := h.hpq_ne.symm
  hsign i := (h.hsign i).elim (fun h1 ↦ Or.inr (by simp [h1])) (fun h1 ↦ Or.inl (by simp [h1]))
  hpq_cond i hq hp hqp := by
    obtain ⟨hs, hl, hn, hd⟩ := h.hpq_cond i hp hq hqp.symm
    exact ⟨by linarith, by simpa using hn, by simpa using hl, by linarith⟩
  heq_cond i hq hqp := by
    obtain ⟨hl, hd⟩ := h.heq_cond i (hqp ▸ hq) hqp.symm
    exact ⟨by linarith, by linarith⟩
  hq0_cond i hq hp := h.hp0_cond i hp hq
  hp0_cond i hq hp := h.hq0_cond i hp hq

private lemma qPolyDeriv_eq_neg_of_sum_zero {l n : Fin 3 → ℝ}
    (hsum : ∀ t, qPoly l t + qPoly n t = 0) (t : ℝ) :
    qPolyDeriv n t = -qPolyDeriv l t := by
  have h0 := hsum 0
  have h1 := hsum 1
  have hm1 := hsum (-1)
  dsimp [qPoly] at h0 h1 hm1
  have hc1 : l 1 + n 1 = 0 := by linarith
  have hc2 : l 2 + n 2 = 0 := by linarith
  dsimp [qPolyDeriv]
  linear_combination hc1 + 2 * t * hc2

/-- **Non-vanishing of quadratic multiplier polynomials (Lemma 5, `lem_lagrange`)**:
for any KKT support system (`p ≠ q`), none of `ϕ(t) - 1`, `ψ(t) - 1`, or `ϕ(t) + ψ(t)` is
identically zero. -/
theorem lagrange_multiplier_polys_ne_zero {m : ℕ} {x p q : Fin m → ℝ}
    {lam nu : Fin 3 → ℝ} {s : Fin m → ℝ}
    (h : KKTSupportConds x p q lam nu s) :
    (∃ t, qPoly lam t ≠ 1) ∧
    (∃ t, qPoly nu t ≠ 1) ∧
    (∃ t, qPoly lam t + qPoly nu t ≠ 0) := by
  have hphi1 : ∃ t, qPoly lam t ≠ 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨k, hqk_gt⟩ := exists_pos_sub_of_ne h.hq_sum h.hp_sum h.hpq_ne.symm
    have hqk_pos : 0 < q k := lt_of_le_of_lt (h.hp_nn k) hqk_gt
    by_cases hpk0 : p k = 0
    · have hle := (h.hp0_cond k hpk0 hqk_pos).2.2
      linarith [hall (x k)]
    · have hpk_pos : 0 < p k := lt_of_le_of_ne (h.hp_nn k) (Ne.symm hpk0)
      obtain ⟨hs, hl, _, _⟩ := h.hpq_cond k hpk_pos hqk_pos hqk_gt.ne
      have hs1 : s k = 1 := by linarith [hall (x k)]
      rw [hs1, one_mul] at hs
      linarith
  have hpsi1 : ∃ t, qPoly nu t ≠ 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨j, hpj_gt⟩ := exists_pos_sub_of_ne h.hp_sum h.hq_sum h.hpq_ne
    have hpj_pos : 0 < p j := lt_of_le_of_lt (h.hq_nn j) hpj_gt
    by_cases hqj0 : q j = 0
    · have hle := (h.hq0_cond j hpj_pos hqj0).2.2
      linarith [hall (x j)]
    · have hqj_pos : 0 < q j := lt_of_le_of_ne (h.hq_nn j) (Ne.symm hqj0)
      obtain ⟨hs, _, hn, _⟩ := h.hpq_cond j hpj_pos hqj_pos hpj_gt.ne'
      have hsn1 : s j = -1 := by linarith [hall (x j)]
      rw [hsn1] at hs
      linarith
  refine ⟨hphi1, hpsi1, ?_⟩
  by_contra hsum0
  push Not at hsum0
  have hex_j : ∃ j, q j < p j ∧ qPoly lam (x j) = 1 ∧ qPolyDeriv lam (x j) = 0 := by
    obtain ⟨j, hpj_gt⟩ := exists_pos_sub_of_ne h.hp_sum h.hq_sum h.hpq_ne
    have hpj_pos : 0 < p j := lt_of_le_of_lt (h.hq_nn j) hpj_gt
    by_cases hqj0 : q j = 0
    · obtain ⟨hl, hd, _⟩ := h.hq0_cond j hpj_pos hqj0
      exact ⟨j, hpj_gt, hl, hd⟩
    · have hqj_pos : 0 < q j := lt_of_le_of_ne (h.hq_nn j) (Ne.symm hqj0)
      obtain ⟨hs, hl, _, hd⟩ := h.hpq_cond j hpj_pos hqj_pos hpj_gt.ne'
      have hs1 : s j = 1 := by
        rcases h.hsign j with h1 | hm1
        · exact h1
        · rw [hm1] at hs; linarith
      rw [qPolyDeriv_eq_neg_of_sum_zero hsum0 (x j)] at hd
      have hdl : qPolyDeriv lam (x j) = 0 := by
        have hm : (p j - q j) * qPolyDeriv lam (x j) = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hpj_gt.ne')
      exact ⟨j, hpj_gt, by rw [hl, hs1], hdl⟩
  have hex_k : ∃ k, p k < q k ∧ qPoly nu (x k) = 1 ∧ qPolyDeriv nu (x k) = 0 := by
    obtain ⟨k, hqk_gt⟩ := exists_pos_sub_of_ne h.hq_sum h.hp_sum h.hpq_ne.symm
    have hqk_pos : 0 < q k := lt_of_le_of_lt (h.hp_nn k) hqk_gt
    by_cases hpk0 : p k = 0
    · obtain ⟨hn, hd, _⟩ := h.hp0_cond k hpk0 hqk_pos
      exact ⟨k, hqk_gt, hn, hd⟩
    · have hpk_pos : 0 < p k := lt_of_le_of_ne (h.hp_nn k) (Ne.symm hpk0)
      obtain ⟨hs, _, hn, hd⟩ := h.hpq_cond k hpk_pos hqk_pos hqk_gt.ne
      have hsn1 : s k = -1 := by
        rcases h.hsign k with h1 | hm1
        · rw [h1] at hs; linarith
        · exact hm1
      have hd_lam : qPolyDeriv lam (x k) = -qPolyDeriv nu (x k) := by
        linarith [qPolyDeriv_eq_neg_of_sum_zero hsum0 (x k)]
      rw [hd_lam] at hd
      have hdn : qPolyDeriv nu (x k) = 0 := by
        have hm : (q k - p k) * qPolyDeriv nu (x k) = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hqk_gt.ne')
      exact ⟨k, hqk_gt, by rw [hn, hsn1]; ring, hdn⟩
  rcases hex_j with ⟨j, hpj_gt, hlv, hld⟩
  rcases hex_k with ⟨k, hqk_gt, hnv, hnd⟩
  have hjk : j ≠ k := fun heq ↦ by rw [heq] at hpj_gt; linarith
  exact qPoly_sum_vertices_plus_one_impossible (h.hx_inj.ne hjk) hlv hld hnv hnd hsum0

/-- Explicit non-degenerate joint-hypothesis witness for `KKTSupportConds` and `momentPairSet` on
three distinct support points `x = ![0, 2, -2]` with `mP = 1`, `σP = 1`, `mQ = -1`, `σQ = 1`. -/
theorem exists_kktSupportConds_witness :
    ∃ (x p q : Fin 3 → ℝ) (lam nu : Fin 3 → ℝ) (s : Fin 3 → ℝ),
      KKTSupportConds x p q lam nu s ∧
      (finiteAtomicMeasure p x, finiteAtomicMeasure q x) ∈ momentPairSet 1 1 (-1) 1 := by
  let x : Fin 3 → ℝ := ![0, 2, -2]
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let q : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
  let lam : Fin 3 → ℝ := ![0, 1, -1 / 4]
  let nu : Fin 3 → ℝ := ![0, -1, -1 / 4]
  let s : Fin 3 → ℝ := ![1, 1, -1]
  have hp_nn : ∀ i, 0 ≤ p i := by intro i; fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i, p i = 1 := by simp [Fin.sum_univ_three, p]; norm_num
  have hq_nn : ∀ i, 0 ≤ q i := by intro i; fin_cases i <;> norm_num [q]
  have hq_sum : ∑ i, q i = 1 := by simp [Fin.sum_univ_three, q]; norm_num
  refine ⟨x, p, q, lam, nu, s, ?_, ?_⟩
  · refine
      { hx_inj := ?_
        hp_nn := hp_nn
        hp_sum := hp_sum
        hq_nn := hq_nn
        hq_sum := hq_sum
        hactive := fun i ↦ by fin_cases i <;> norm_num [p, q]
        hpq_ne := fun h ↦ by have h1 := congr_fun h 1; norm_num [p, q] at h1
        hsign := fun i ↦ by fin_cases i <;> norm_num [s]
        hpq_cond := fun i hp hq hpq ↦ by
          fin_cases i <;> norm_num [p, q] at *
        heq_cond := fun i hp heq ↦ by
          fin_cases i <;> norm_num [x, p, q, lam, nu, qPoly, qPolyDeriv] at *
        hq0_cond := fun i hp hq0 ↦ by
          fin_cases i <;> norm_num [x, p, q, lam, nu, qPoly, qPolyDeriv] at *
        hp0_cond := fun i hp0 hq ↦ by
          fin_cases i <;> norm_num [x, p, q, lam, nu, qPoly, qPolyDeriv] at * }
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> norm_num at hij
  · rw [mem_momentPairSet_iff]
    refine ⟨isProbabilityMeasure_finiteAtomicMeasure x hp_nn hp_sum,
      isProbabilityMeasure_finiteAtomicMeasure x hq_nn hq_sum,
      memLp_finiteAtomicMeasure p x id 2, memLp_finiteAtomicMeasure q x id 2, ?_, ?_,
      by norm_num, by norm_num, ?_, ?_⟩
    · rw [integral_finiteAtomicMeasure_real x hp_nn]
      simp [Fin.sum_univ_three, x, p]
    · rw [integral_finiteAtomicMeasure_real x hq_nn]
      simp [Fin.sum_univ_three, x, q]
    · rw [variance_finiteAtomicMeasure x hp_nn hp_sum]
      simp [Fin.sum_univ_three, x, p]
      norm_num
    · rw [variance_finiteAtomicMeasure x hq_nn hq_sum]
      simp [Fin.sum_univ_three, x, q]
      norm_num

/-! ### Appendix B: Exact TV Formula and Strict Lower Bound for Cases (C) and (D) -/

/-- **Case (C) TV formula and strict lower bound (Lemma 3, Eq. (40) & Appendix B)**:
when `(P, Q)` is supported on three distinct points `{x₀, x₁, x₂}` with `P` having weights
`((1 - p)(1 - q), (1 - p)q, p)` and `Q` having weights `(1 - q, q, 0)` for `0 < p < 1`,
`0 < q < 1`, and `(P, Q) ∈ momentPairSet mP σP mQ σQ` with `σP > 0`, `σQ > 0`, `mP ≠ mQ`, we have
`probTvDist P Q = 2 a² / (v + σP² - σQ² + a²) > a² / ((σP + σQ)² + a²)`. -/
theorem caseC_probTvDist_eq_and_gt {mP σP mQ σQ p q : ℝ} {x : Fin 3 → ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hx_inj : Function.Injective x)
    (hmem : (finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x,
        finiteAtomicMeasure ![1 - q, q, 0] x) ∈ momentPairSet mP σP mQ σQ) :
    probTvDist (finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x)
        (finiteAtomicMeasure ![1 - q, q, 0] x) =
      2 * (mP - mQ) ^ 2 /
        (twoPointMomentDenom mP σP mQ σQ + σP ^ 2 - σQ ^ 2 + (mP - mQ) ^ 2) ∧
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) <
      probTvDist (finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x)
        (finiteAtomicMeasure ![1 - q, q, 0] x) := by
  rw [mem_momentPairSet_iff] at hmem
  rcases hmem with ⟨_, _, _, _, hmP, hmQ, _, _, hvP, hvQ⟩
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hwp_nn : ∀ i, 0 ≤ (![(1 - p) * (1 - q), (1 - p) * q, p] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [mul_nonneg, h1mp.le, h1mq.le, hq0.le, hp0.le]
  have hwp_sum : ∑ i, (![(1 - p) * (1 - q), (1 - p) * q, p] : Fin 3 → ℝ) i = 1 := by
    simp [Fin.sum_univ_three]; ring
  have hwq_nn : ∀ i, 0 ≤ (![1 - q, q, 0] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [h1mq.le, hq0.le]
  have hwq_sum : ∑ i, (![1 - q, q, 0] : Fin 3 → ℝ) i = 1 := by
    simp [Fin.sum_univ_three]
  have eq1 : (1 - p) * (1 - q) * x 0 + (1 - p) * q * x 1 + p * x 2 = mP := by
    rw [integral_finiteAtomicMeasure_real x hwp_nn, Fin.sum_univ_three] at hmP
    simpa using hmP
  have eq2 : (1 - p) * (1 - q) * x 0 ^ 2 + (1 - p) * q * x 1 ^ 2 + p * x 2 ^ 2 =
      mP ^ 2 + σP ^ 2 := by
    rw [variance_finiteAtomicMeasure x hwp_nn hwp_sum,
      Fin.sum_univ_three, Fin.sum_univ_three] at hvP
    change (1 - p) * (1 - q) * x 0 ^ 2 + (1 - p) * q * x 1 ^ 2 + p * x 2 ^ 2 -
      ((1 - p) * (1 - q) * x 0 + (1 - p) * q * x 1 + p * x 2) ^ 2 = σP ^ 2 at hvP
    linear_combination hvP + ((1 - p) * (1 - q) * x 0 + (1 - p) * q * x 1 + p * x 2 + mP) * eq1
  have eq3 : (1 - q) * x 0 + q * x 1 = mQ := by
    rw [integral_finiteAtomicMeasure_real x hwq_nn, Fin.sum_univ_three] at hmQ
    simpa using hmQ
  have eq4 : (1 - q) * x 0 ^ 2 + q * x 1 ^ 2 = mQ ^ 2 + σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure x hwq_nn hwq_sum,
      Fin.sum_univ_three, Fin.sum_univ_three] at hvQ
    change (1 - q) * x 0 ^ 2 + q * x 1 ^ 2 + 0 * x 2 ^ 2 -
      ((1 - q) * x 0 + q * x 1 + 0 * x 2) ^ 2 = σQ ^ 2 at hvQ
    linear_combination hvQ + ((1 - q) * x 0 + q * x 1 + mQ) * eq3
  let a := mP - mQ
  have ha : a ≠ 0 := sub_ne_zero.mpr hm_ne
  have hpx2 : p * x 2 = a + p * mQ := by
    dsimp [a]; linear_combination eq1 - (1 - p) * eq3
  have hpx2_sq : p * x 2 ^ 2 = a * (mP + mQ) + σP ^ 2 - σQ ^ 2 + p * (mQ ^ 2 + σQ ^ 2) := by
    dsimp [a]; linear_combination eq2 - (1 - p) * eq4
  have hquad : σQ ^ 2 * p ^ 2 + (σP ^ 2 - σQ ^ 2 + a ^ 2) * p - a ^ 2 = 0 := by
    have h0 : p * (p * x 2 ^ 2) - (p * x 2) ^ 2 = 0 := by ring
    rw [hpx2_sq, hpx2] at h0
    dsimp [a] at h0 ⊢
    linear_combination h0
  let v := twoPointMomentDenom mP σP mQ σQ
  have hv_pos : 0 < v := twoPointMomentDenom_pos (σP := σP) (σQ := σQ) hm_ne
  have hv_sq : v ^ 2 = (σQ ^ 2 - σP ^ 2) ^ 2 + 2 * a ^ 2 * (σP ^ 2 + σQ ^ 2) + a ^ 4 :=
    twoPointMomentDenom_sq mP σP mQ σQ
  have hden_pos : 0 < v + σP ^ 2 - σQ ^ 2 + a ^ 2 := by
    have hv_gt : |σP ^ 2 - σQ ^ 2 + a ^ 2| < v := by
      have hsq_lt : (σP ^ 2 - σQ ^ 2 + a ^ 2) ^ 2 < v ^ 2 := by
        rw [hv_sq]
        have hpos : 0 < 4 * a ^ 2 * σQ ^ 2 := by positivity
        have hid : (σQ ^ 2 - σP ^ 2) ^ 2 + 2 * a ^ 2 * (σP ^ 2 + σQ ^ 2) + a ^ 4 -
            (σP ^ 2 - σQ ^ 2 + a ^ 2) ^ 2 = 4 * a ^ 2 * σQ ^ 2 := by ring
        linarith only [hpos, hid]
      nlinarith [abs_nonneg (σP ^ 2 - σQ ^ 2 + a ^ 2), sq_abs (σP ^ 2 - σQ ^ 2 + a ^ 2)]
    linarith [neg_abs_le (σP ^ 2 - σQ ^ 2 + a ^ 2)]
  have hp_val : p = 2 * a ^ 2 / (v + σP ^ 2 - σQ ^ 2 + a ^ 2) := by
    have hfac : (2 * σQ ^ 2 * p + (σP ^ 2 - σQ ^ 2 + a ^ 2) - v) *
        (2 * σQ ^ 2 * p + (σP ^ 2 - σQ ^ 2 + a ^ 2) + v) = 0 := by
      have hid : (2 * σQ ^ 2 * p + (σP ^ 2 - σQ ^ 2 + a ^ 2) - v) *
          (2 * σQ ^ 2 * p + (σP ^ 2 - σQ ^ 2 + a ^ 2) + v) =
          4 * σQ ^ 2 * (σQ ^ 2 * p ^ 2 + (σP ^ 2 - σQ ^ 2 + a ^ 2) * p - a ^ 2) -
          (v ^ 2 - ((σQ ^ 2 - σP ^ 2) ^ 2 + 2 * a ^ 2 * (σP ^ 2 + σQ ^ 2) + a ^ 4)) := by ring
      rw [hid, hquad, hv_sq]; ring
    have hpos2 : 0 < 2 * σQ ^ 2 * p + (σP ^ 2 - σQ ^ 2 + a ^ 2) + v := by
      have : 0 < 2 * σQ ^ 2 * p := by positivity
      linarith only [this, hden_pos]
    have hlin1 : 2 * σQ ^ 2 * p + (σP ^ 2 - σQ ^ 2 + a ^ 2) - v = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hpos2.ne'
    have hprod_id : (v - (σP ^ 2 - σQ ^ 2 + a ^ 2)) * (v + σP ^ 2 - σQ ^ 2 + a ^ 2) =
        4 * σQ ^ 2 * a ^ 2 := by
      have hid : (v - (σP ^ 2 - σQ ^ 2 + a ^ 2)) * (v + σP ^ 2 - σQ ^ 2 + a ^ 2) =
          v ^ 2 - ((σQ ^ 2 - σP ^ 2) ^ 2 + 2 * a ^ 2 * (σP ^ 2 + σQ ^ 2) + a ^ 4) +
          4 * σQ ^ 2 * a ^ 2 := by ring
      rw [hid, hv_sq]; ring
    rw [eq_div_iff hden_pos.ne']
    have h2sq : 2 * σQ ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h2sq
    calc 2 * σQ ^ 2 * (p * (v + σP ^ 2 - σQ ^ 2 + a ^ 2))
        = (2 * σQ ^ 2 * p) * (v + σP ^ 2 - σQ ^ 2 + a ^ 2) := by ring
      _ = (v - (σP ^ 2 - σQ ^ 2 + a ^ 2)) * (v + σP ^ 2 - σQ ^ 2 + a ^ 2) := by
          rw [show 2 * σQ ^ 2 * p = v - (σP ^ 2 - σQ ^ 2 + a ^ 2) by linarith only [hlin1]]
      _ = 4 * σQ ^ 2 * a ^ 2 := hprod_id
      _ = 2 * σQ ^ 2 * (2 * a ^ 2) := by ring
  have htv : probTvDist (finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x)
      (finiteAtomicMeasure ![1 - q, q, 0] x) = p := by
    rw [probTvDist_finiteAtomicMeasure_of_injective hx_inj hwp_nn hwq_nn,
      Fin.sum_univ_three]
    change 1 / 2 * (|(1 - p) * (1 - q) - (1 - q)| + |(1 - p) * q - q| + |p - 0|) = p
    have ha1 : |(1 - p) * (1 - q) - (1 - q)| = p * (1 - q) := by
      rw [show (1 - p) * (1 - q) - (1 - q) = -(p * (1 - q)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hp0.le h1mq.le)]
    have ha2 : |(1 - p) * q - q| = p * q := by
      rw [show (1 - p) * q - q = -(p * q) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hp0.le hq0.le)]
    rw [ha1, ha2, sub_zero, abs_of_nonneg hp0.le]
    ring
  refine ⟨htv.trans hp_val, ?_⟩
  rw [htv, hp_val]
  have hd_left : 0 < (σP + σQ) ^ 2 + a ^ 2 := by positivity
  rw [div_lt_div_iff₀ hd_left hden_pos]
  have hv_lt := twoPointMomentDenom_lt_add_sq hσP hσQ hm_ne
  change v < (σP + σQ) ^ 2 + a ^ 2 at hv_lt
  have ha_sq : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hrem : 0 < 2 * σQ ^ 2 + 2 * σP * σQ := by positivity
  have hden_lt : v + σP ^ 2 - σQ ^ 2 + a ^ 2 < 2 * ((σP + σQ) ^ 2 + a ^ 2) := by
    have h1 : v + (σP ^ 2 - σQ ^ 2 + a ^ 2) < ((σP + σQ) ^ 2 + a ^ 2) + (σP ^ 2 - σQ ^ 2 + a ^ 2) :=
      add_lt_add_left hv_lt _
    have hid : 2 * ((σP + σQ) ^ 2 + a ^ 2) - (((σP + σQ) ^ 2 + a ^ 2) + (σP ^ 2 - σQ ^ 2 + a ^ 2)) =
        2 * σQ ^ 2 + 2 * σP * σQ := by ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hden_lt ha_sq
  linarith only [hmul, show a ^ 2 * (2 * ((σP + σQ) ^ 2 + a ^ 2)) =
    2 * a ^ 2 * ((σP + σQ) ^ 2 + a ^ 2) by ring]

/-- **Case (D) TV formula and strict lower bound (Lemma 3, Eq. (41))**:
symmetric counterpart of `caseC_probTvDist_eq_and_gt` obtained by exchanging `P` and `Q`. -/
theorem caseD_probTvDist_eq_and_gt {mP σP mQ σQ p q : ℝ} {x : Fin 3 → ℝ}
    (hσP : 0 < σP) (hσQ : 0 < σQ) (hm_ne : mP ≠ mQ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hx_inj : Function.Injective x)
    (hmem : (finiteAtomicMeasure ![1 - q, q, 0] x,
        finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x) ∈
      momentPairSet mP σP mQ σQ) :
    probTvDist (finiteAtomicMeasure ![1 - q, q, 0] x)
        (finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x) =
      2 * (mP - mQ) ^ 2 /
        (twoPointMomentDenom mP σP mQ σQ + σQ ^ 2 - σP ^ 2 + (mP - mQ) ^ 2) ∧
    (mP - mQ) ^ 2 / ((σP + σQ) ^ 2 + (mP - mQ) ^ 2) <
      probTvDist (finiteAtomicMeasure ![1 - q, q, 0] x)
        (finiteAtomicMeasure ![(1 - p) * (1 - q), (1 - p) * q, p] x) := by
  have hswap := momentPairSet_swap_iff.mp hmem
  obtain ⟨heq, hgt⟩ :=
    caseC_probTvDist_eq_and_gt hσQ hσP hm_ne.symm hp0 hp1 hq0 hq1 hx_inj hswap
  have hv_symm : twoPointMomentDenom mQ σQ mP σP = twoPointMomentDenom mP σP mQ σQ := by
    simp only [twoPointMomentDenom_def]
    congr 1; ring
  have ha_symm : (mQ - mP) ^ 2 = (mP - mQ) ^ 2 := by ring
  rw [probTvDist_comm] at heq hgt
  rw [hv_symm] at heq
  rw [ha_symm] at heq hgt
  rw [add_comm σQ σP] at hgt
  exact ⟨heq, hgt⟩

end Papers.arxiv_2212_05820
