module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2201_03103.Duality
public import Papers.arxiv_2201_03103.Preliminary

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Induced Matrix Seminorm Equivalences, Explicit Formulas, and Optimal Deflation

Formalization of `arXiv:2201.03103v3` (`main.tex:902-908, 984-1077, 2387-2393`) and compatible
sound $(p, q) \in \{(\infty, 1), (2, 2)\}$ equivalences under standard Lean axioms.

## Main declarations

* `lpMatrixNorm_transpose_eq`: Hölder duality $\|A^\top\|_q = \|A\|_p$ for conjugate exponents.
* `ergodicityCoeffLp_top_eq_deflatedInducedNorm_one`,
  `ergodicityCoeffLp_two_eq_lpMatrixNorm_orthProj`, `deflatedInducedNorm_two_isMin`,
  `deflatedInducedNorm_two_eq_lpMatrixNorm_orthProj`, `main_the_two`: sound equivalences at
  $(\infty, 1)$ and $(2, 2)$, together with `orthProjMatrix_span_singleton`,
  `projSeminorm_span_singleton`, and `inducedSeminorm_weightedSeminorm_two_orthProjVec`.
* `inducedSeminorm_dist_one_rowStochastic`, `inducedSeminorm_dist_two_rowStochastic`,
  `inducedSeminorm_dist_top_rowStochastic`: explicit consensus distance induced matrix seminorm
  formulas for row-stochastic matrices.
* `inducedSeminorm_proj_one_colStochastic`, `exists_not_ind_norm_pi2_literal`,
  `inducedSeminorm_proj_two_colStochastic`, `inducedSeminorm_proj_top_colStochastic`: explicit
  consensus projection induced matrix seminorm formulas for column-stochastic matrices, with a
  $2 \times 2$ counterexample and sharp repair for the $p = 2$ column-stochastic case.
* `inducedSeminorm_dist_le_deflatedInducedNorm_le_lpMatrixNorm`:
  $\seminorm{A}{\dist, p} \le |A|_p \le \|A\|_p$ for row-stochastic $A$.
* `deflatedInducedNorm_one_eq_inducedSeminorm_dist`,
  `deflatedInducedNorm_two_eq_inducedSeminorm_dist`, `exists_not_conj_distdefl`: proofs at $p =
  1, 2$ and $4 \times 4$ positive primitive disproof at
  $p = \infty$.
-/

public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace MatrixOrder

namespace Papers.arxiv_2201_03103

/-! ### 1. Hölder duality for induced matrix norms (`main.tex:902-908`) -/

private theorem lpMatrixNorm_transpose_le {m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : ENNReal.HolderConjugate p q)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm q Bᵀ ≤ lpMatrixNorm p B := by
  refine (lpMatrixNorm_le_iff q Bᵀ (lpMatrixNorm_nonneg p B)).mpr fun x ↦ ?_
  rw [lpNorm_eq_sSup_dotProduct p q hpq (Bᵀ *ᵥ x)]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro r ⟨y, hyp, rfl⟩
  have hdot : dotProduct (Bᵀ *ᵥ x) y = dotProduct x (B *ᵥ y) := by
    rw [dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hdot]
  calc dotProduct x (B *ᵥ y)
      ≤ |dotProduct x (B *ᵥ y)| := le_abs_self _
    _ ≤ ‖WithLp.toLp q x‖ * ‖WithLp.toLp p (B *ᵥ y)‖ :=
        abs_dotProduct_le_lpNorm_mul p q hpq x (B *ᵥ y)
    _ ≤ ‖WithLp.toLp q x‖ * (lpMatrixNorm p B * ‖WithLp.toLp p y‖) :=
        mul_le_mul_of_nonneg_left (lpMatrixNorm_apply_le p B y) (norm_nonneg _)
    _ ≤ ‖WithLp.toLp q x‖ * (lpMatrixNorm p B * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyp (lpMatrixNorm_nonneg p B))
          (norm_nonneg _)
    _ = lpMatrixNorm p B * ‖WithLp.toLp q x‖ := by ring

/-- Hölder duality for induced $\ell_p$ matrix norms (, `main.tex:904-907`):
$\|A^\top\|_q = \|A\|_p$ whenever $p^{-1} + q^{-1} = 1$. -/
theorem lpMatrixNorm_transpose_eq {m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : ENNReal.HolderConjugate p q) (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm q Aᵀ = lpMatrixNorm p A := by
  refine le_antisymm (lpMatrixNorm_transpose_le p q hpq A) ?_
  simpa using lpMatrixNorm_transpose_le q p hpq.symm Aᵀ

/-! ### 2. Sound equivalences at `(p = ∞, q = 1)` and `(p = 2, q = 2)` -/

private theorem lpMatrixNorm_one_le_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    lpMatrixNorm 1 M ≤ C ↔ ∀ j : Fin n, ∑ i : Fin m, |M i j| ≤ C := by
  refine ⟨fun hM j ↦ ?_, fun hcol ↦ (lpMatrixNorm_le_iff 1 M hC).mpr fun y ↦ ?_⟩
  · let e : Fin n → ℝ := Pi.single j 1
    have he : ‖WithLp.toLp 1 e‖ = 1 := by
      rw [PiLp.norm_eq_of_L1]
      simp only [e, Real.norm_eq_abs]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp
    have hMe : ‖WithLp.toLp 1 (M *ᵥ e)‖ = ∑ i : Fin m, |M i j| := by
      rw [PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e, mulVec, dotProduct, Real.norm_eq_abs, Pi.single_apply]
    calc ∑ i : Fin m, |M i j| = ‖WithLp.toLp 1 (M *ᵥ e)‖ := hMe.symm
      _ ≤ lpMatrixNorm 1 M * ‖WithLp.toLp 1 e‖ := lpMatrixNorm_apply_le 1 M e
      _ ≤ C * 1 := by rw [he]; exact mul_le_mul_of_nonneg_right hM zero_le_one
      _ = C := mul_one C
  · rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs]
    calc ∑ i : Fin m, |(M *ᵥ y) i|
        = ∑ i : Fin m, |∑ j : Fin n, M i j * y j| := rfl
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j| * |y j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ M i j * y j) Finset.univ
      _ = ∑ j : Fin n, (∑ i : Fin m, |M i j|) * |y j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ ∑ j : Fin n, C * |y j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)
      _ = C * ∑ j : Fin n, |y j| := (Finset.mul_sum _ _ _).symm

private lemma le_lpMatrixNorm_top {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j : Fin n, |M i j| ≤ lpMatrixNorm ∞ M := by
  let y : Fin n → ℝ := fun j ↦ if 0 ≤ M i j then 1 else -1
  have hyp : ‖WithLp.toLp ∞ y‖ ≤ 1 := by
    rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun j ↦ by dsimp only [y]; split_ifs <;> norm_num) zero_le_one
  have hrow_i : ∑ j : Fin n, |M i j| = (M *ᵥ y) i := by
    simp only [mulVec, dotProduct, y]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [mul_one, abs_of_nonneg hij]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hij)]
  calc ∑ j : Fin n, |M i j| = (M *ᵥ y) i := hrow_i
    _ ≤ |(M *ᵥ y) i| := le_abs_self _
    _ ≤ ‖WithLp.toLp ∞ (M *ᵥ y)‖ :=
        (Real.norm_eq_abs ((M *ᵥ y) i)) ▸ PiLp.norm_apply_le (WithLp.toLp ∞ (M *ᵥ y)) i
    _ ≤ lpMatrixNorm ∞ M * ‖WithLp.toLp ∞ y‖ := lpMatrixNorm_apply_le ∞ M y
    _ ≤ lpMatrixNorm ∞ M * 1 := mul_le_mul_of_nonneg_left hyp (lpMatrixNorm_nonneg ∞ M)
    _ = lpMatrixNorm ∞ M := mul_one _

private theorem exists_l1_column_minimizer {m : ℕ} (v a : Fin m → ℝ) :
    ∃ (c₀ : ℝ) (x : Fin m → ℝ),
      (∀ i, |x i| ≤ 1) ∧ dotProduct v x = 0 ∧ ∑ i : Fin m, |a i - c₀ * v i| = dotProduct a x := by
  by_cases hv : v = 0
  · subst hv
    let x : Fin m → ℝ := fun i ↦ if 0 ≤ a i then 1 else -1
    refine ⟨0, x, fun i ↦ by dsimp only [x]; split_ifs <;> norm_num, by simp, ?_⟩
    simp only [zero_mul, sub_zero, dotProduct, x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with ha
    · rw [mul_one, abs_of_nonneg ha]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge ha)]
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let f : ℝ → ℝ := fun c ↦ ∑ i : Fin m, |a i - c * v i|
    have hf_cont : Continuous f := by fun_prop
    let R : ℝ := (f 0 + |a i₀|) / |v i₀| + 1
    have hv₀ : 0 < |v i₀| := abs_pos.mpr hi₀
    have hR_nonneg : 0 ≤ R := by positivity
    obtain ⟨c₀, _, hc₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), neg_nonpos.mpr hR_nonneg, hR_nonneg⟩ hf_cont.continuousOn
    have hc₀_glob : ∀ c : ℝ, f c₀ ≤ f c := by
      intro c
      by_cases hc : c ∈ Set.Icc (-R) R
      · exact hc₀_min hc
      · have h0_le : f c₀ ≤ f 0 := hc₀_min ⟨neg_nonpos.mpr hR_nonneg, hR_nonneg⟩
        have hc_abs : R ≤ |c| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
          rcases hc with hlt | hgt
          · rw [abs_of_neg (hlt.trans_le (neg_nonpos.mpr hR_nonneg))]; linarith
          · rw [abs_of_pos (hR_nonneg.trans_lt hgt)]; exact hgt.le
        have hterm : f 0 + |v i₀| ≤ f c := by
          have h1 : |c| * |v i₀| - |a i₀| ≤ |a i₀ - c * v i₀| := by
            have := abs_sub_abs_le_abs_sub (c * v i₀) (a i₀)
            rw [abs_sub_comm, abs_mul] at this
            linarith
          have h2 : |a i₀ - c * v i₀| ≤ f c := Finset.single_le_sum
            (fun i _ ↦ abs_nonneg (a i - c * v i)) (Finset.mem_univ i₀)
          have h3 : f 0 + |a i₀| + |v i₀| ≤ |c| * |v i₀| := by
            calc f 0 + |a i₀| + |v i₀| = ((f 0 + |a i₀|) / |v i₀| + 1) * |v i₀| := by
                  field_simp [hv₀.ne']
              _ = R * |v i₀| := rfl
              _ ≤ |c| * |v i₀| := mul_le_mul_of_nonneg_right hc_abs hv₀.le
          linarith
        linarith
    let r : Fin m → ℝ := fun i ↦ a i - c₀ * v i
    let Spos : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < r i
    let Sneg : Finset (Fin m) := Finset.univ.filter fun i ↦ r i < 0
    let Szero : Finset (Fin m) := Finset.univ.filter fun i ↦ r i = 0
    let Snz : Finset (Fin m) := Finset.univ.filter fun i ↦ r i ≠ 0
    let t : ℝ := if hne : Snz.Nonempty then
      Snz.inf' hne (fun i ↦ |r i| / (|v i| + 1)) else 1
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]
        intro i hi
        have hri : r i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact div_pos (abs_pos.mpr hri) (by positivity)
      · exact one_pos
    have ht_bound : ∀ i : Fin m, r i ≠ 0 → t * |v i| ≤ |r i| := by
      intro i hi
      have hi_mem : i ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hne : Snz.Nonempty := ⟨i, hi_mem⟩
      have hti : t ≤ |r i| / (|v i| + 1) := by
        simpa only [t, dite_eq_left hne] using Finset.inf'_le (fun j ↦ |r j| / (|v j| + 1)) hi_mem
      have hden : 0 < |v i| + 1 := by positivity
      calc t * |v i| ≤ t * (|v i| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ ≤ (|r i| / (|v i| + 1)) * (|v i| + 1) := mul_le_mul_of_nonneg_right hti hden.le
        _ = |r i| := div_mul_cancel₀ _ hden.ne'
    have hsplit : ∀ g : Fin m → ℝ,
        ∑ i : Fin m, g i = (∑ i ∈ Spos, g i) + (∑ i ∈ Sneg, g i) + ∑ i ∈ Szero, g i := by
      intro g
      have hd1 : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Spos, Sneg, Finset.mem_filter] at h1 h2
        linarith
      have hd2 : Disjoint (Spos ∪ Sneg) Szero := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Spos, Sneg, Szero, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      have hunion : Spos ∪ Sneg ∪ Szero = Finset.univ := by
        ext i
        simp only [Spos, Sneg, Szero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases lt_trichotomy (r i) 0 with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl h)
      rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hpert : ∀ sgn : ℝ, |sgn| = 1 →
        ∑ i : Fin m, |r i - (sgn * t) * v i| - ∑ i : Fin m, |r i| =
          t * ((-sgn) * ∑ i ∈ Spos, v i + sgn * ∑ i ∈ Sneg, v i + ∑ i ∈ Szero, |v i|) := by
      intro sgn hsgn
      have hterm : ∀ i : Fin m, |r i - (sgn * t) * v i| - |r i| =
          if 0 < r i then -sgn * t * v i
          else if r i < 0 then sgn * t * v i
          else t * |v i| := by
        intro i
        have hbd : |sgn * t * v i| = t * |v i| := by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos ht_pos]
        rcases lt_trichotomy (r i) 0 with hlt | heq | hgt
        · have hle0 : r i - sgn * t * v i ≤ 0 := by
            have h1 := ht_bound i hlt.ne
            have h2 := neg_le_abs (sgn * t * v i)
            rw [abs_of_neg hlt] at h1
            rw [hbd] at h2
            linarith
          simp only [hlt.not_gt, ↓reduceIte, hlt]
          rw [abs_of_nonpos hle0, abs_of_neg hlt]
          ring
        · simp only [heq, lt_self_iff_false, ↓reduceIte, zero_sub, abs_neg, abs_zero, sub_zero]
          exact hbd
        · have hge0 : 0 ≤ r i - sgn * t * v i := by
            have h1 := ht_bound i hgt.ne'
            have h2 := le_abs_self (sgn * t * v i)
            rw [abs_of_pos hgt] at h1
            rw [hbd] at h2
            linarith
          simp only [hgt, ↓reduceIte]
          rw [abs_of_nonneg hge0, abs_of_pos hgt]
          ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [hsplit]
      have h1 : ∑ i ∈ Spos, (if 0 < r i then -sgn * t * v i
          else if r i < 0 then sgn * t * v i else t * |v i|) = t * (-sgn * ∑ i ∈ Spos, v i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos : 0 < r i := (Finset.mem_filter.mp hi).2
        simp only [hpos, ↓reduceIte]; ring
      have h2 : ∑ i ∈ Sneg, (if 0 < r i then -sgn * t * v i
          else if r i < 0 then sgn * t * v i else t * |v i|) = t * (sgn * ∑ i ∈ Sneg, v i) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hneg : r i < 0 := (Finset.mem_filter.mp hi).2
        simp only [hneg.not_gt, ↓reduceIte, hneg]; ring
      have h3 : ∑ i ∈ Szero, (if 0 < r i then -sgn * t * v i
          else if r i < 0 then sgn * t * v i else t * |v i|) = t * ∑ i ∈ Szero, |v i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hz : r i = 0 := (Finset.mem_filter.mp hi).2
        simp [hz]
      rw [h1, h2, h3]
      ring
    let D : ℝ := (∑ i ∈ Spos, v i) - ∑ i ∈ Sneg, v i
    let Z : ℝ := ∑ i ∈ Szero, |v i|
    have hD_le_Z : |D| ≤ Z := by
      have hp1 : 0 ≤ f (c₀ + t) - f c₀ := sub_nonneg.mpr (hc₀_glob (c₀ + t))
      have hm1 : 0 ≤ f (c₀ - t) - f c₀ := sub_nonneg.mpr (hc₀_glob (c₀ - t))
      have hfp : f (c₀ + t) - f c₀ = t * (-D + Z) := by
        have hsub : ∀ i, a i - (c₀ + t) * v i = r i - 1 * t * v i := fun i ↦ by
          dsimp only [r]; ring
        calc f (c₀ + t) - f c₀
            = ∑ i, |r i - 1 * t * v i| - ∑ i, |r i| := by simp only [f, hsub, r]
          _ = t * (-1 * ∑ i ∈ Spos, v i + 1 * ∑ i ∈ Sneg, v i + ∑ i ∈ Szero, |v i|) :=
              hpert 1 abs_one
          _ = t * (-D + Z) := by dsimp only [D, Z]; ring
      have hfm : f (c₀ - t) - f c₀ = t * (D + Z) := by
        have hsub : ∀ i, a i - (c₀ - t) * v i = r i - (-1) * t * v i := fun i ↦ by
          dsimp only [r]; ring
        calc f (c₀ - t) - f c₀
            = ∑ i, |r i - (-1) * t * v i| - ∑ i, |r i| := by simp only [f, hsub, r]
          _ = t * (-(-1) * ∑ i ∈ Spos, v i + (-1) * ∑ i ∈ Sneg, v i + ∑ i ∈ Szero, |v i|) :=
              hpert (-1) (by norm_num)
          _ = t * (D + Z) := by dsimp only [D, Z]; ring
      have hDZ1 : -D + Z ≥ 0 := by nlinarith
      have hDZ2 : D + Z ≥ 0 := by nlinarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    let x : Fin m → ℝ := fun i ↦
      if 0 < r i then 1
      else if r i < 0 then -1
      else if Z = 0 then 0
      else -(D / Z) * (if 0 ≤ v i then 1 else -1)
    have hvx : dotProduct v x = 0 := by
      rw [dotProduct, hsplit]
      have h1 : ∑ i ∈ Spos, v i * x i = ∑ i ∈ Spos, v i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [x, (Finset.mem_filter.mp hi).2]
      have h2 : ∑ i ∈ Sneg, v i * x i = -∑ i ∈ Sneg, v i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hneg : r i < 0 := (Finset.mem_filter.mp hi).2
        simp [x, hneg.not_gt, hneg]
      have h3 : ∑ i ∈ Szero, v i * x i = -D := by
        by_cases hZ : Z = 0
        · have hD0 : D = 0 := abs_eq_zero.mp (le_antisymm (hD_le_Z.trans_eq hZ) (abs_nonneg _))
          rw [hD0, neg_zero]
          exact Finset.sum_eq_zero fun i hi ↦ by simp [x, (Finset.mem_filter.mp hi).2, hZ]
        · have hterm : ∀ i ∈ Szero, v i * x i = -(D / Z) * |v i| := by
            intro i hi
            have hz : r i = 0 := (Finset.mem_filter.mp hi).2
            simp only [x, hz, lt_self_iff_false, ↓reduceIte, hZ]
            split_ifs with hv0
            · rw [abs_of_nonneg hv0]; ring
            · rw [abs_of_neg (lt_of_not_ge hv0)]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          change -(D / Z) * Z = -D
          field_simp [hZ]
      rw [h1, h2, h3]
      dsimp only [D]
      ring
    refine ⟨c₀, x, ?_, hvx, ?_⟩
    · intro i
      dsimp only [x]
      split_ifs with h1 h2 h3 _
      · norm_num
      · norm_num
      · norm_num
      · rw [abs_mul, abs_neg, abs_div, abs_of_pos (lt_of_le_of_ne
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm h3)), abs_one, mul_one]
        exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Ne.symm h3))).mpr hD_le_Z
      · rw [abs_mul, abs_neg, abs_div, abs_of_pos (lt_of_le_of_ne
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm h3)), abs_neg, abs_one, mul_one]
        exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Ne.symm h3))).mpr hD_le_Z
    · have hdot_sub : dotProduct a x = dotProduct r x := by
        have ha_eq : a = r + c₀ • v := funext fun i ↦ by
          dsimp only [r]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [ha_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hvx, mul_zero, add_zero]
      rw [hdot_sub, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |r i| = r i * x i
      by_cases h1 : 0 < r i
      · have hx1 : x i = 1 := by simp [x, h1]
        rw [hx1, mul_one, abs_of_pos h1]
      · by_cases h2 : r i < 0
        · have hx2 : x i = -1 := by simp [x, h1, h2]
          rw [hx2, mul_neg_one, abs_of_neg h2]
        · have hr0 : r i = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
          rw [hr0, zero_mul, abs_zero]

/-- For $(p, q) = (\infty, 1)$, the $\ell_\infty$ ergodicity coefficient equals the $\ell_1$
deflated induced norm unconditionally: $\tau_\infty(v, A) = \Psi_1(v, A)$. -/
theorem ergodicityCoeffLp_top_eq_deflatedInducedNorm_one {m n : ℕ}
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ergodicityCoeffLp ∞ v A = deflatedInducedNorm 1 v A := by
  refine le_antisymm ?_ ?_
  · rw [deflatedInducedNorm_def]
    refine le_csInf ⟨lpMatrixNorm 1 (A - Matrix.vecMulVec v 0), 0, rfl⟩ ?_
    rintro r ⟨c, rfl⟩
    calc ergodicityCoeffLp ∞ v A
        ≤ lpMatrixNorm ∞ (A - Matrix.vecMulVec v c)ᵀ :=
          ergodicityCoeffLp_le_lpMatrixNorm_transpose_sub_vecMulVec ∞ v A c
      _ = lpMatrixNorm 1 (A - Matrix.vecMulVec v c) :=
          lpMatrixNorm_transpose_eq 1 ∞ ENNReal.HolderConjugate.one_top _
  · have hcol : ∀ j : Fin n, ∃ c₀ : ℝ,
        ∑ i : Fin m, |A i j - v i * c₀| ≤ ergodicityCoeffLp ∞ v A := by
      intro j
      obtain ⟨c₀, x, hx_bd, hvx, hdot⟩ := exists_l1_column_minimizer v (fun i ↦ A i j)
      have hxp : ‖WithLp.toLp ∞ x‖ ≤ 1 := by
        rw [PiLp.norm_eq_ciSup]
        exact Real.iSup_le (fun i ↦ by simpa [Real.norm_eq_abs] using hx_bd i) zero_le_one
      have hAx_j : (Aᵀ *ᵥ x) j = dotProduct (fun i ↦ A i j) x := by
        simp [mulVec, dotProduct]
      have hle : dotProduct (fun i ↦ A i j) x ≤ ‖WithLp.toLp ∞ (Aᵀ *ᵥ x)‖ := by
        rw [← hAx_j]
        exact (le_abs_self _).trans
          ((Real.norm_eq_abs ((Aᵀ *ᵥ x) j)) ▸ PiLp.norm_apply_le (WithLp.toLp ∞ (Aᵀ *ᵥ x)) j)
      refine ⟨c₀, ?_⟩
      calc ∑ i : Fin m, |A i j - v i * c₀|
          = ∑ i : Fin m, |A i j - c₀ * v i| := by simp_rw [mul_comm (v _) c₀]
        _ = dotProduct (fun i ↦ A i j) x := hdot
        _ ≤ ‖WithLp.toLp ∞ (Aᵀ *ᵥ x)‖ := hle
        _ ≤ ergodicityCoeffLp ∞ v A := le_ergodicityCoeffLp ∞ hxp hvx
    choose c hc using hcol
    have hnorm : lpMatrixNorm 1 (A - Matrix.vecMulVec v c) ≤ ergodicityCoeffLp ∞ v A := by
      refine (lpMatrixNorm_one_le_iff _ (ergodicityCoeffLp_nonneg ∞ v A)).mpr fun j ↦ ?_
      simpa [Matrix.sub_apply, Matrix.vecMulVec_apply] using hc j
    exact (deflatedInducedNorm_le 1 v A c).trans hnorm

private lemma lpMatrixNorm_two_le_one_of_symm_idem {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hsymm : Mᵀ = M) (hidem : M * M = M) :
    lpMatrixNorm 2 M ≤ 1 := by
  refine (lpMatrixNorm_le_iff 2 M zero_le_one).mpr fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖WithLp.toLp 2 (M *ᵥ x)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [norm_toLp_two_sq, norm_toLp_two_sq]
    have horth : dotProduct (M *ᵥ x) (x - M *ᵥ x) = 0 := by
      have hm2 : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) ⬝ᵥ x := by
        rw [dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, hsymm, mulVec_mulVec, hidem]
      rw [dotProduct_sub, hm2, sub_self]
    have hpyth : dotProduct x x =
        dotProduct (M *ᵥ x) (M *ᵥ x) + dotProduct (x - M *ᵥ x) (x - M *ᵥ x) := by
      have hx : x = M *ᵥ x + (x - M *ᵥ x) := (add_sub_cancel (M *ᵥ x) x).symm
      nth_rw 1 2 [hx]
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (x - M *ᵥ x) (M *ᵥ x),
        horth]
      ring
    have hrem : 0 ≤ dotProduct (x - M *ᵥ x) (x - M *ᵥ x) := by
      rw [← norm_toLp_two_sq]; exact sq_nonneg _
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ x)), norm_nonneg (WithLp.toLp 2 x)]

/-- At $p = 2$, $\tau_2(v, A) = \|P_v A\|_2$ unconditionally. -/
theorem ergodicityCoeffLp_two_eq_lpMatrixNorm_orthProj {m n : ℕ}
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    ergodicityCoeffLp 2 v A = lpMatrixNorm 2 (orthProjVec v * A) := by
  have hdual : lpMatrixNorm 2 (orthProjVec v * A) = lpMatrixNorm 2 (Aᵀ * orthProjVec v) := by
    rw [← lpMatrixNorm_transpose_eq 2 2 ENNReal.HolderConjugate.instTwoTwo (orthProjVec v * A),
      Matrix.transpose_mul, orthProjVec_transpose]
  rw [hdual]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxp, hxv, hmax⟩ := exists_isMaxOn_ergodicityCoeffLp 2 v A
    rw [hmax, ← orthProjVec_mulVec_of_dotProduct_eq_zero hxv, mulVec_mulVec]
    calc ‖WithLp.toLp 2 ((Aᵀ * orthProjVec v) *ᵥ x)‖
        ≤ lpMatrixNorm 2 (Aᵀ * orthProjVec v) * ‖WithLp.toLp 2 x‖ :=
          lpMatrixNorm_apply_le 2 _ x
      _ ≤ lpMatrixNorm 2 (Aᵀ * orthProjVec v) * 1 :=
          mul_le_mul_of_nonneg_left hxp (lpMatrixNorm_nonneg 2 _)
      _ = lpMatrixNorm 2 (Aᵀ * orthProjVec v) := mul_one _
  · refine (lpMatrixNorm_le_iff 2 (Aᵀ * orthProjVec v) (ergodicityCoeffLp_nonneg 2 v A)).mpr
      fun y ↦ ?_
    let z : Fin m → ℝ := orthProjVec v *ᵥ y
    by_cases hz : z = 0
    · simp only [← mulVec_mulVec]
      change ‖WithLp.toLp 2 (Aᵀ *ᵥ z)‖ ≤ ergodicityCoeffLp 2 v A * ‖WithLp.toLp 2 y‖
      rw [hz, mulVec_zero, WithLp.toLp_zero, norm_zero]
      exact mul_nonneg (ergodicityCoeffLp_nonneg 2 v A) (norm_nonneg _)
    · have hnz_pos : 0 < ‖WithLp.toLp 2 z‖ := by
        rw [norm_pos_iff]
        exact fun h0 ↦ hz (congrArg WithLp.ofLp h0)
      let u : Fin m → ℝ := ‖WithLp.toLp 2 z‖⁻¹ • z
      have hup : ‖WithLp.toLp 2 u‖ ≤ 1 := by
        change ‖‖WithLp.toLp 2 z‖⁻¹ • WithLp.toLp 2 z‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz_pos),
          inv_mul_cancel₀ hnz_pos.ne']
      have huv : dotProduct v u = 0 := by
        dsimp only [u, z]
        rw [dotProduct_smul, smul_eq_mul, dotProduct_orthProjVec_mulVec, mul_zero]
      have hAu : ‖WithLp.toLp 2 (Aᵀ *ᵥ u)‖ ≤ ergodicityCoeffLp 2 v A :=
        le_ergodicityCoeffLp 2 hup huv
      have hz_le_y : ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 y‖ := by
        have hP : lpMatrixNorm 2 (orthProjVec v) ≤ 1 :=
          lpMatrixNorm_two_le_one_of_symm_idem (orthProjVec_transpose v) (orthProjVec_mul_self v)
        calc ‖WithLp.toLp 2 z‖
            ≤ lpMatrixNorm 2 (orthProjVec v) * ‖WithLp.toLp 2 y‖ :=
              lpMatrixNorm_apply_le 2 (orthProjVec v) y
          _ ≤ 1 * ‖WithLp.toLp 2 y‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
          _ = ‖WithLp.toLp 2 y‖ := one_mul _
      have hscale : ‖WithLp.toLp 2 ((Aᵀ * orthProjVec v) *ᵥ y)‖ =
          ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 (Aᵀ *ᵥ u)‖ := by
        rw [← mulVec_mulVec]
        change ‖WithLp.toLp 2 (Aᵀ *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ * ‖WithLp.toLp 2 (Aᵀ *ᵥ u)‖
        have hzu : z = ‖WithLp.toLp 2 z‖ • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ hnz_pos.ne', one_smul]
        conv_lhs => rw [hzu, mulVec_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos hnz_pos]
      rw [hscale, mul_comm]
      exact mul_le_mul hAu hz_le_y (norm_nonneg _) (ergodicityCoeffLp_nonneg 2 v A)

private lemma orthProjVec_mul_eq_sub_vecMulVec {m n : ℕ}
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    orthProjVec v * A = A - Matrix.vecMulVec v ((‖WithLp.toLp 2 v‖ ^ 2)⁻¹ • (Aᵀ *ᵥ v)) := by
  rw [orthProjVec_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.smul_apply, mulVec, dotProduct, transpose_apply]
  refine congrArg (A i j - ·) ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma orthProjVec_mul_vecMulVec {m n : ℕ} (v : Fin m → ℝ) (c : Fin n → ℝ) :
    orthProjVec v * Matrix.vecMulVec v c = 0 := by
  ext i j
  have hi : (orthProjVec v *ᵥ v) i = 0 := congrFun (orthProjVec_mulVec_self v) i
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k : Fin m, orthProjVec v i k * (v k * c j)
      = (∑ k : Fin m, orthProjVec v i k * v k) * c j := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (orthProjVec v *ᵥ v) i * c j := rfl
    _ = 0 := by rw [hi, zero_mul]

/-- The Euclidean rank-one projection vector $c^* = A^\top v / \|v\|_2^2$ minimizes
$\|A - v c^\top\|_2$ with minimum $\|P_v A\|_2$. -/
theorem deflatedInducedNorm_two_isMin {m n : ℕ} (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    let cstar := (‖WithLp.toLp 2 v‖ ^ 2)⁻¹ • (Aᵀ *ᵥ v)
    lpMatrixNorm 2 (A - Matrix.vecMulVec v cstar) = lpMatrixNorm 2 (orthProjVec v * A) ∧
      ∀ c : Fin n → ℝ,
        lpMatrixNorm 2 (orthProjVec v * A) ≤ lpMatrixNorm 2 (A - Matrix.vecMulVec v c) := by
  refine ⟨congrArg (lpMatrixNorm 2) (orthProjVec_mul_eq_sub_vecMulVec v A).symm, fun c ↦ ?_⟩
  have hfac : orthProjVec v * A = orthProjVec v * (A - Matrix.vecMulVec v c) := by
    rw [Matrix.mul_sub, orthProjVec_mul_vecMulVec, sub_zero]
  have hP : lpMatrixNorm 2 (orthProjVec v) ≤ 1 :=
    lpMatrixNorm_two_le_one_of_symm_idem (orthProjVec_transpose v) (orthProjVec_mul_self v)
  rw [hfac]
  calc lpMatrixNorm 2 (orthProjVec v * (A - Matrix.vecMulVec v c))
      ≤ lpMatrixNorm 2 (orthProjVec v) * lpMatrixNorm 2 (A - Matrix.vecMulVec v c) :=
        lpMatrixNorm_mul 2 _ _
    _ ≤ 1 * lpMatrixNorm 2 (A - Matrix.vecMulVec v c) :=
        mul_le_mul_of_nonneg_right hP (lpMatrixNorm_nonneg 2 _)
    _ = lpMatrixNorm 2 (A - Matrix.vecMulVec v c) := one_mul _

/-- At $q = 2$, $\Psi_2(v, A) = \|P_v A\|_2$ unconditionally. -/
theorem deflatedInducedNorm_two_eq_lpMatrixNorm_orthProj {m n : ℕ}
    (v : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    deflatedInducedNorm 2 v A = lpMatrixNorm 2 (orthProjVec v * A) := by
  have hmin := deflatedInducedNorm_two_isMin v A
  refine le_antisymm ?_ ?_
  · rw [← hmin.1]
    exact deflatedInducedNorm_le 2 v A _
  · rw [deflatedInducedNorm_def]
    refine le_csInf ⟨lpMatrixNorm 2 (A - Matrix.vecMulVec v 0), 0, rfl⟩ ?_
    rintro r ⟨c, rfl⟩
    exact hmin.2 c

/-- The orthogonal projection matrix onto $\mathrm{span}\{v\}$ equals $P_v$. -/
theorem orthProjMatrix_span_singleton {n : ℕ} (v : Fin n → ℝ) :
    orthProjMatrix (Submodule.span ℝ {v}) = orthProjVec v := by
  ext i j
  let e : Fin n → ℝ := Pi.single j 1
  have hcol : orthProjMatrix (Submodule.span ℝ {v}) *ᵥ e = orthProjVec v *ᵥ e := by
    let p₁ := orthProjMatrix (Submodule.span ℝ {v}) *ᵥ e
    let p₂ := orthProjVec v *ᵥ e
    have hp₁O : p₁ ∈ orthComplement (Submodule.span ℝ {v}) :=
      orthProjMatrix_mulVec_mem_orthComplement _ _
    have hp₂O : p₂ ∈ orthComplement (Submodule.span ℝ {v}) := by
      rw [mem_orthComplement_iff]
      rintro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [smul_dotProduct, smul_eq_mul, dotProduct_orthProjVec_mulVec, mul_zero]
    have hp₁K : e - p₁ ∈ Submodule.span ℝ {v} := sub_orthProjMatrix_mulVec_mem _ _
    have hp₂K : e - p₂ ∈ Submodule.span ℝ {v} := by
      rw [Submodule.mem_span_singleton]
      refine ⟨(‖WithLp.toLp 2 v‖ ^ 2)⁻¹ * dotProduct v e, ?_⟩
      dsimp only [p₂]
      rw [orthProjVec_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
        op_smul_eq_smul, smul_smul]
      abel
    exact sub_eq_zero.mp (eq_zero_of_mem_inter_orthComplement
      (by simpa using (Submodule.span ℝ {v}).sub_mem hp₂K hp₁K)
      ((orthComplement _).sub_mem hp₁O hp₂O))
  simpa [e, mulVec_single] using congrFun hcol i

/-- For every vector $v \in \mathbb{R}^n$, the $\ell_p$ projection seminorm with kernel
$\mathrm{span}\{v\}$ equals `weightedSeminorm p (orthProjVec v)`. -/
theorem projSeminorm_span_singleton {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : Fin n → ℝ) :
    projSeminorm p (Submodule.span ℝ {v}) = weightedSeminorm p (orthProjVec v) := by
  ext x
  rw [projSeminorm_apply, orthProjMatrix_span_singleton, weightedSeminorm_apply]

private lemma inducedSeminorm_weightedSeminorm_two_of_symm_idem {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hT : Pᵀ = P) (hI : P * P = P)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm (weightedSeminorm 2 P) A = lpMatrixNorm 2 (P * A * P) := by
  let s := weightedSeminorm 2 P
  have hmem_iff : ∀ x : Fin n → ℝ, x ∈ orthComplement (seminormKernel s) ↔ P *ᵥ x = x := by
    intro x
    refine ⟨fun hxO ↦ ?_, fun hPx w hw ↦ ?_⟩
    · let r : Fin n → ℝ := x - P *ᵥ x
      have hr_ker : r ∈ seminormKernel s := by
        rw [mem_seminormKernel_weightedSeminorm_iff, mulVec_sub, mulVec_mulVec, hI, sub_self]
      have hrx : dotProduct r x = 0 := (mem_orthComplement_iff.mp hxO) r hr_ker
      have hrPx : dotProduct r (P *ᵥ x) = 0 := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
        have hPr : P *ᵥ r = 0 := (mem_seminormKernel_weightedSeminorm_iff 2 P r).mp hr_ker
        rw [hPr, zero_dotProduct]
      have hrr : dotProduct r r = 0 := by
        change dotProduct r (x - P *ᵥ x) = 0
        rw [dotProduct_sub, hrx, hrPx, sub_zero]
      have h0 : r = 0 := congrArg WithLp.ofLp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_toLp_two_sq, hrr])))
      exact (sub_eq_zero.mp h0).symm
    · have hPw : P *ᵥ w = 0 := (mem_seminormKernel_weightedSeminorm_iff 2 P w).mp hw
      rw [← hPx, dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hPw, zero_dotProduct]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxO, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s A
    have hPx : P *ᵥ x = x := (hmem_iff x).mp hxO
    have hx2 : ‖WithLp.toLp 2 x‖ ≤ 1 := by
      simpa [s, weightedSeminorm_apply, hPx] using hxs
    calc inducedSeminorm s A = s (A *ᵥ x) := hmax
      _ = ‖WithLp.toLp 2 (P *ᵥ (A *ᵥ x))‖ := rfl
      _ = ‖WithLp.toLp 2 ((P * A * P) *ᵥ x)‖ := by
          rw [← mulVec_mulVec, ← mulVec_mulVec, hPx]
      _ ≤ lpMatrixNorm 2 (P * A * P) * ‖WithLp.toLp 2 x‖ := lpMatrixNorm_apply_le 2 _ x
      _ ≤ lpMatrixNorm 2 (P * A * P) * 1 :=
          mul_le_mul_of_nonneg_left hx2 (lpMatrixNorm_nonneg 2 _)
      _ = lpMatrixNorm 2 (P * A * P) := mul_one _
  · refine (lpMatrixNorm_le_iff 2 (P * A * P) (inducedSeminorm_nonneg s A)).mpr fun y ↦ ?_
    let z : Fin n → ℝ := P *ᵥ y
    have hPz : P *ᵥ z = z := by dsimp only [z]; rw [mulVec_mulVec, hI]
    have hzO : z ∈ orthComplement (seminormKernel s) := (hmem_iff z).mpr hPz
    have hP_le : lpMatrixNorm 2 P ≤ 1 := lpMatrixNorm_two_le_one_of_symm_idem hT hI
    have hz_le : ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 y‖ :=
      (lpMatrixNorm_apply_le 2 P y).trans (mul_le_of_le_one_left (norm_nonneg _) hP_le)
    calc ‖WithLp.toLp 2 ((P * A * P) *ᵥ y)‖
        = ‖WithLp.toLp 2 (P *ᵥ (A *ᵥ z))‖ := by
          dsimp only [z]; rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = s (A *ᵥ z) := rfl
      _ ≤ inducedSeminorm s A * s z := inducedSeminorm_mulVec_le s A hzO
      _ = inducedSeminorm s A * ‖WithLp.toLp 2 z‖ := by
          simp only [s, weightedSeminorm_apply, hPz]
      _ ≤ inducedSeminorm s A * ‖WithLp.toLp 2 y‖ :=
          mul_le_mul_of_nonneg_left hz_le (inducedSeminorm_nonneg s A)

/-- For every vector $v \in \mathbb{R}^n$ and matrix $A \in \mathbb{R}^{n \times n}$,
$\seminorm{A}{2, P_v} = \|P_v A P_v\|_2$. -/
theorem inducedSeminorm_weightedSeminorm_two_orthProjVec {n : ℕ}
    (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm (weightedSeminorm 2 (orthProjVec v)) A =
      lpMatrixNorm 2 (orthProjVec v * A * orthProjVec v) :=
  inducedSeminorm_weightedSeminorm_two_of_symm_idem
    (orthProjVec_transpose v) (orthProjVec_mul_self v) A

private lemma orthProjVec_mul_eig_mul_orthProjVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} {μ : ℝ} (hv_eig : A *ᵥ v = μ • v) :
    orthProjVec v * A * orthProjVec v = orthProjVec v * A := by
  ext i j
  have h_col : (orthProjVec v * A * orthProjVec v) *ᵥ (Pi.single j 1) =
      (orthProjVec v * A) *ᵥ (Pi.single j 1) := by
    have hPv : (orthProjVec v * A) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, hv_eig, mulVec_smul, orthProjVec_mulVec_self, smul_zero]
    have hPx : ∃ a : ℝ, orthProjVec v *ᵥ (Pi.single j (1 : ℝ)) = Pi.single j 1 - a • v := by
      refine ⟨(‖WithLp.toLp 2 v‖ ^ 2)⁻¹ * dotProduct v (Pi.single j 1), ?_⟩
      rw [orthProjVec_def, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
        op_smul_eq_smul, smul_smul]
    obtain ⟨a, ha⟩ := hPx
    rw [← mulVec_mulVec, ha, mulVec_sub, mulVec_smul, hPv, smul_zero, sub_zero]
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun h_col i

/-- Euclidean equivalence at $(p, q) = (2, 2)$: whenever $A v = \mu v$,
$\tau_2(v, A) = \Psi_2(v, A) = \seminorm{A}{2, P_v} = \|P_v A\|_2$. -/
theorem main_the_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} {μ : ℝ}
    (hv_eig : A *ᵥ v = μ • v) :
    ergodicityCoeffLp 2 v A = deflatedInducedNorm 2 v A ∧
      deflatedInducedNorm 2 v A = inducedSeminorm (weightedSeminorm 2 (orthProjVec v)) A ∧
      deflatedInducedNorm 2 v A = lpMatrixNorm 2 (orthProjVec v * A) := by
  have htau : ergodicityCoeffLp 2 v A = lpMatrixNorm 2 (orthProjVec v * A) :=
    ergodicityCoeffLp_two_eq_lpMatrixNorm_orthProj v A
  have hpsi : deflatedInducedNorm 2 v A = lpMatrixNorm 2 (orthProjVec v * A) :=
    deflatedInducedNorm_two_eq_lpMatrixNorm_orthProj v A
  have hsemi : inducedSeminorm (weightedSeminorm 2 (orthProjVec v)) A =
      lpMatrixNorm 2 (orthProjVec v * A) := by
    rw [inducedSeminorm_weightedSeminorm_two_orthProjVec,
      orthProjVec_mul_eig_mul_orthProjVec hv_eig]
  exact ⟨htau.trans hpsi.symm, hpsi.trans hsemi.symm, hpsi⟩

/-! ### 3. Explicit consensus matrix seminorm formulas (`main.tex:984-1037`) -/

private lemma isKernelInvariant_span_onesVec_of_rowStochastic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    ∀ w ∈ Submodule.span ℝ {onesVec n}, A *ᵥ w ∈ Submodule.span ℝ {onesVec n} := by
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hA1 : A *ᵥ onesVec n = onesVec n := Matrix.one_vecMul_of_mem_rowStochastic hA
  rw [mulVec_smul, hA1]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))

/-- Row-stochastic $\ell_1$-distance formula (`\eqref{eq:ind-norm-d1}`, `main.tex:998-1000`):
for `0 < n` (`[NeZero n]`) and row-stochastic $A$, $\seminorm{A}{\dist, 1}$ equals the maximum
over columns $j$ of the consensus $\ell_1$-distance seminorm of column $j$, and equals the sorted
column anti-median expression. -/
theorem inducedSeminorm_dist_one_rowStochastic {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n))
    {σ : Fin n → Equiv.Perm (Fin n)} (hσ : ∀ j : Fin n, Antitone (fun i ↦ A (σ j i) j)) :
    inducedSeminorm (distSeminorm 1 (Submodule.span ℝ {onesVec n})) A =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦ distSeminorm 1 (Submodule.span ℝ {onesVec n}) (fun i ↦ A i j)) ∧
      inducedSeminorm (distSeminorm 1 (Submodule.span ℝ {onesVec n})) A =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin n ↦
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2), A (σ j i) j) -
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (n + 1) / 2 ≤ i.1), A (σ j i) j) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hAK : ∀ w ∈ K, A *ᵥ w ∈ K := isKernelInvariant_span_onesVec_of_rowStochastic hA
  have hmain := (ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist 1 ∞
    ENNReal.HolderConjugate.one_top hAK)
  have htau_eq : inducedSeminorm (distSeminorm 1 K) A = ergodicityCoeffLpSubspace ∞ K A :=
    hmain.2.symm.trans hmain.1.symm
  have hdual : distSeminorm 1 K = dualSeminorm (projSeminorm ∞ K) :=
    distSeminorm_eq_dualSeminorm_projSeminorm 1 ∞ ENNReal.HolderConjugate.one_top K
  have hfirst : inducedSeminorm (distSeminorm 1 K) A =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin n ↦ distSeminorm 1 K (fun i ↦ A i j)) := by
    rw [htau_eq]
    refine le_antisymm ?_ ?_
    · rw [ergodicityCoeffLpSubspace_def]
      refine csSup_le ⟨0, 0, by simp, (orthComplement K).zero_mem, by simp⟩ ?_
      rintro r ⟨x, hxp, hxO, rfl⟩
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun j ↦ ?_) (le_trans (apply_nonneg _ _)
        (Finset.le_sup' (fun j : Fin n ↦ distSeminorm 1 K (fun i ↦ A i j))
          (Finset.mem_univ (0 : Fin n))))
      rw [PiLp.toLp_apply, Real.norm_eq_abs]
      have hxO' : x ∈ orthComplement (seminormKernel (projSeminorm ∞ K)) := by
        rwa [seminormKernel_projSeminorm]
      have hxs : projSeminorm ∞ K x ≤ 1 := by
        rwa [projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hxO]
      have hpos : (Aᵀ *ᵥ x) j ≤ distSeminorm 1 K (fun i ↦ A i j) := by
        have hdot : (Aᵀ *ᵥ x) j = dotProduct (fun i ↦ A i j) x := by simp [mulVec, dotProduct]
        rw [hdot, hdual]
        exact le_dualSeminorm hxO' hxs
      have hneg : -((Aᵀ *ᵥ x) j) ≤ distSeminorm 1 K (fun i ↦ A i j) := by
        have hdot : -((Aᵀ *ᵥ x) j) = dotProduct (fun i ↦ A i j) (-x) := by
          simp [mulVec, dotProduct]
        rw [hdot, hdual]
        exact le_dualSeminorm ((orthComplement _).neg_mem hxO')
          (by simpa [map_neg_eq_map] using hxs)
      exact (abs_le.mpr ⟨by linarith, hpos⟩).trans
        (Finset.le_sup' (fun j : Fin n ↦ distSeminorm 1 K (fun i ↦ A i j)) (Finset.mem_univ j))
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      obtain ⟨x, hxO', hxs, hmax⟩ := exists_isMaxOn_dualSeminorm (projSeminorm ∞ K) (fun i ↦ A i j)
      have hxO : x ∈ orthComplement K := by rwa [seminormKernel_projSeminorm] at hxO'
      have hxp : ‖WithLp.toLp ∞ x‖ ≤ 1 := by
        rwa [projSeminorm_apply, orthProjMatrix_mulVec_of_mem_orthComplement hxO] at hxs
      have hdot : dotProduct (fun i ↦ A i j) x = (Aᵀ *ᵥ x) j := by simp [mulVec, dotProduct]
      have hle_sup : ‖WithLp.toLp ∞ (Aᵀ *ᵥ x)‖ ≤ ergodicityCoeffLpSubspace ∞ K A := by
        rw [ergodicityCoeffLpSubspace_def]
        refine le_csSup ⟨lpMatrixNorm ∞ Aᵀ, ?_⟩ ⟨x, hxp, hxO, rfl⟩
        rintro _ ⟨y, hyp, _, rfl⟩
        exact (lpMatrixNorm_apply_le ∞ Aᵀ y).trans
          (mul_le_of_le_one_right (lpMatrixNorm_nonneg ∞ Aᵀ) hyp)
      calc distSeminorm 1 K (fun i ↦ A i j)
          = dualSeminorm (projSeminorm ∞ K) (fun i ↦ A i j) := by rw [hdual]
        _ = dotProduct (fun i ↦ A i j) x := hmax
        _ = (Aᵀ *ᵥ x) j := hdot
        _ ≤ |(Aᵀ *ᵥ x) j| := le_abs_self _
        _ ≤ ‖WithLp.toLp ∞ (Aᵀ *ᵥ x)‖ :=
            (Real.norm_eq_abs ((Aᵀ *ᵥ x) j)) ▸ PiLp.norm_apply_le (WithLp.toLp ∞ (Aᵀ *ᵥ x)) j
        _ ≤ ergodicityCoeffLpSubspace ∞ K A := hle_sup
  refine ⟨hfirst, hfirst.trans ?_⟩
  congr 1
  ext j
  exact distSeminorm_one_consensus_eq (NeZero.pos n) (fun i ↦ A i j) (hσ j)

/-- Row-stochastic $\ell_2$-distance formula (`\eqref{eq:ind-norm-d2}`, `main.tex:1001`):
for `0 < n` and row-stochastic $A$, $\seminorm{A}{\dist, 2} = \|\Pi_n A\|_2 =
\min \{b \ge 0 : A^\top \Pi_n A \preceq b^2 \Pi_n\}$. -/
theorem inducedSeminorm_dist_two_rowStochastic {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    inducedSeminorm (distSeminorm 2 (Submodule.span ℝ {onesVec n})) A =
        lpMatrixNorm 2 (centeringProj n * A) ∧
      IsLeast {b : ℝ | 0 ≤ b ∧ Aᵀ * centeringProj n * A ≤ (b ^ 2) • centeringProj n}
        (inducedSeminorm (distSeminorm 2 (Submodule.span ℝ {onesVec n})) A) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hdist : distSeminorm 2 K = projSeminorm 2 K := by
    ext x
    exact (distSeminorm_two_consensus_eq hn x).1
  have hA1 : A *ᵥ onesVec n = (1 : ℝ) • onesVec n := by
    rw [one_smul]
    exact Matrix.one_vecMul_of_mem_rowStochastic hA
  have hPi_symm : (centeringProj n)ᵀ = centeringProj n := orthProjVec_transpose _
  have hPi_idem : centeringProj n * centeringProj n = centeringProj n := orthProjVec_mul_self _
  have hPiA : centeringProj n * A * centeringProj n = centeringProj n * A :=
    orthProjVec_mul_eig_mul_orthProjVec hA1
  have hfirst : inducedSeminorm (distSeminorm 2 K) A = lpMatrixNorm 2 (centeringProj n * A) := by
    rw [hdist, projSeminorm_span_onesVec, centeringProj_def,
      inducedSeminorm_weightedSeminorm_two_orthProjVec, ← centeringProj_def, hPiA]
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hLMI := lpMatrixNorm_two_eq_isLeast (centeringProj n * A)
  have hPiAT : (centeringProj n * A)ᵀ * (centeringProj n * A) = Aᵀ * centeringProj n * A := by
    rw [Matrix.transpose_mul, hPi_symm, Matrix.mul_assoc, ← Matrix.mul_assoc (centeringProj n),
      hPi_idem, ← Matrix.mul_assoc]
  have hequiv : ∀ b : ℝ, 0 ≤ b →
      (Aᵀ * centeringProj n * A ≤ (b ^ 2) • centeringProj n ↔
        (centeringProj n * A)ᵀ * (centeringProj n * A) ≤
          (b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    intro b _
    rw [hPiAT, Matrix.le_iff, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    have hH1 : ((b ^ 2) • centeringProj n - Aᵀ * centeringProj n * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_smul, hPi_symm, transpose_mul, transpose_mul, transpose_transpose, hPi_symm,
        Matrix.mul_assoc]
    have hH2 :
        ((b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * centeringProj n * A).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_smul, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
        hPi_symm, Matrix.mul_assoc]
    have hsym : ∀ u : Fin n → ℝ,
        dotProduct (centeringProj n *ᵥ u) u = dotProduct u (centeringProj n *ᵥ u) :=
      fun u ↦ dotProduct_comm _ _
    have hid : ∀ u : Fin n → ℝ,
        dotProduct (centeringProj n *ᵥ u) (centeringProj n *ᵥ u) =
          dotProduct u (centeringProj n *ᵥ u) := fun u ↦ by
      rw [dotProduct_mulVec, ← hPi_symm, Matrix.vecMul_transpose, hPi_symm, mulVec_mulVec, hPi_idem,
        hsym]
    refine ⟨fun ⟨_, hquad⟩ ↦ ⟨hH2, fun u ↦ ?_⟩, fun ⟨_, hquad⟩ ↦ ⟨hH1, fun u ↦ ?_⟩⟩
    · have hu := hquad u
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hu ⊢
      have hPi_le : dotProduct u (centeringProj n *ᵥ u) ≤ dotProduct u u := by
        have hnn : 0 ≤ dotProduct (u - centeringProj n *ᵥ u) (u - centeringProj n *ᵥ u) := by
          rw [← norm_toLp_two_sq]; exact sq_nonneg _
        rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hsym u, hid u] at hnn
        linarith
      nlinarith [sq_nonneg b]
    · have hu := hquad (centeringProj n *ᵥ u)
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hu ⊢
      have hconj : Aᵀ * centeringProj n * A =
          centeringProj n * (Aᵀ * centeringProj n * A) * centeringProj n := by
        have h1 : (centeringProj n * A * centeringProj n)ᵀ *
            (centeringProj n * A * centeringProj n) =
            centeringProj n * (Aᵀ * centeringProj n * A) * centeringProj n := by
          simp only [Matrix.transpose_mul, hPi_symm, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (centeringProj n) (centeringProj n), hPi_idem]
        rwa [hPiA, hPiAT] at h1
      have hq1 : dotProduct (centeringProj n *ᵥ u)
          ((Aᵀ * centeringProj n * A) *ᵥ (centeringProj n *ᵥ u)) =
          dotProduct u ((Aᵀ * centeringProj n * A) *ᵥ u) := by
        conv_rhs =>
          rw [hconj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            ← Matrix.mulVec_transpose, hPi_symm]
      rwa [hq1, hid u] at hu
  refine ⟨⟨hLMI.1.1, (hequiv _ hLMI.1.1).mpr hLMI.1.2⟩, fun b ⟨hb0, hble⟩ ↦ ?_⟩
  exact hLMI.2 ⟨hb0, (hequiv b hb0).mp hble⟩

/-- Row-stochastic $\ell_\infty$-distance formula (`\eqref{eq:ind-norm-dinf}`,
`main.tex:1002-1003`): for `2 ≤ n` and row-stochastic $A$, $\seminorm{A}{\dist, \infty}$ equals
half the maximum $\ell_1$ row difference over $i \ne j$,
$1 - \min_{i \ne j} \sum_k \min(A_{ik}, A_{jk})$, and `Matrix.dobrushinCoeff A`. -/
theorem inducedSeminorm_dist_top_rowStochastic {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    have : NeZero n := ⟨by omega⟩
    let off : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
    have hoff : off.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, hn⟩), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec n})) A =
        (1 / 2 : ℝ) * off.sup' hoff (fun p ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|) ∧
      inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec n})) A =
        1 - off.inf' hoff (fun p ↦ ∑ k : Fin n, min (A p.1 k) (A p.2 k)) ∧
      inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec n})) A =
        Matrix.dobrushinCoeff A := by
  intro _ off hoff
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hAK : ∀ w ∈ K, A *ᵥ w ∈ K := isKernelInvariant_span_onesVec_of_rowStochastic hA
  have hmain := ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist ∞ 1
    ENNReal.HolderConjugate.top_one hAK
  have hbridge : inducedSeminorm (distSeminorm ∞ K) A = stochErgodicityCoeffLp 1 A := by
    rw [← hmain.2, ← hmain.1, ← ergodicityCoeffLp_eq_subspace, ← stochErgodicityCoeffLp_def]
  obtain ⟨hsup_full, hdob⟩ := stochErgodicityCoeffLp_one_eq hA
  have hsup_off :
      Finset.univ.sup' Finset.univ_nonempty
          (fun p : Fin n × Fin n ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|) =
        off.sup' hoff (fun p ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|) := by
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_)
      (Finset.sup'_le _ _ fun p _ ↦ Finset.le_sup'
        (fun q : Fin n × Fin n ↦ ∑ k : Fin n, |A q.1 k - A q.2 k|) (Finset.mem_univ p))
    by_cases hij : i = j
    · subst hij
      obtain ⟨q, hq⟩ := hoff
      simpa using (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
        (Finset.le_sup' (fun p : Fin n × Fin n ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|) hq)
    · exact Finset.le_sup' (fun p : Fin n × Fin n ↦ ∑ k : Fin n, |A p.1 k - A p.2 k|)
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  have hinf_off :
      Finset.univ.inf' Finset.univ_nonempty
          (fun p : Fin n × Fin n ↦ ∑ k : Fin n, min (A p.1 k) (A p.2 k)) =
        off.inf' hoff (fun p ↦ ∑ k : Fin n, min (A p.1 k) (A p.2 k)) := by
    refine le_antisymm
      (Finset.le_inf' _ _ fun p _ ↦ Finset.inf'_le
        (fun q : Fin n × Fin n ↦ ∑ k : Fin n, min (A q.1 k) (A q.2 k)) (Finset.mem_univ p))
      (Finset.le_inf' _ _ fun ⟨i, j⟩ _ ↦ ?_)
    by_cases hij : i = j
    · subst hij
      obtain ⟨q, hq⟩ := hoff
      have h1 : ∑ k : Fin n, min (A i k) (A i k) = 1 := by
        simp_rw [min_self]; exact Matrix.sum_row_of_mem_rowStochastic hA i
      have hq_le : ∑ k : Fin n, min (A q.1 k) (A q.2 k) ≤ 1 :=
        (Finset.sum_le_sum fun k _ ↦ min_le_left _ _).trans_eq
          (Matrix.sum_row_of_mem_rowStochastic hA q.1)
      exact h1 ▸ (Finset.inf'_le _ hq).trans hq_le
    · exact Finset.inf'_le (fun p : Fin n × Fin n ↦ ∑ k : Fin n, min (A p.1 k) (A p.2 k))
        (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  exact ⟨by rw [hbridge, hsup_full, hsup_off],
    by rw [hbridge, hdob, Matrix.dobrushinCoeff_def, hinf_off], by rw [hbridge, hdob]⟩

/-- Column-stochastic $\ell_1$-projection formula (`\eqref{eq:ind-norm-pi1}`,
`main.tex:1008-1009`): for `2 ≤ n` and column-stochastic $A$ ($A^\top$ row-stochastic),
$\seminorm{A}{\proj, 1} = \frac{1}{2} \max_{i \ne j} \sum_k |A_{ki} - A_{kj}| =
1 - \min_{i \ne j} \sum_k \min(A_{ki}, A_{kj})$. -/
theorem inducedSeminorm_proj_one_colStochastic {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ ∈ Matrix.rowStochastic ℝ (Fin n)) :
    let off : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
    have hoff : off.Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, hn⟩), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
    inducedSeminorm (projSeminorm 1 (Submodule.span ℝ {onesVec n})) A =
        (1 / 2 : ℝ) * off.sup' hoff (fun p ↦ ∑ k : Fin n, |A k p.1 - A k p.2|) ∧
      inducedSeminorm (projSeminorm 1 (Submodule.span ℝ {onesVec n})) A =
        1 - off.inf' hoff (fun p ↦ ∑ k : Fin n, min (A k p.1) (A k p.2)) := by
  intro off hoff
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hdual : inducedSeminorm (projSeminorm 1 K) A = inducedSeminorm (distSeminorm ∞ K) Aᵀ := by
    simpa using inducedSeminorm_proj_transpose_eq_dist ∞ 1 ENNReal.HolderConjugate.top_one K Aᵀ
  obtain ⟨h1, h2, _⟩ := inducedSeminorm_dist_top_rowStochastic hn hA
  exact ⟨hdual.trans h1, hdual.trans h2⟩

/-- Explicit $2 \times 2$ column-stochastic counterexample $A = \begin{bmatrix}1 & 1 \\
0 & 0\end{bmatrix}$ refuting both literal claims in `\eqref{eq:ind-norm-pi2}`
(`main.tex:1010-1012`): $\seminorm{A}{\proj, 2} = 0 \ne 1 = \|\Pi_2 A\|_2$ and no $b \ge 0$
satisfies $A^\top \Pi_2 A \preceq b^2 \Pi_2$. -/
theorem exists_not_ind_norm_pi2_literal :
    ∃ (n : ℕ) (_ : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ ∈ Matrix.rowStochastic ℝ (Fin n) ∧ A ∈ Matrix.colStochastic ℝ (Fin n) ∧
      inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec n})) A = 0 ∧
      lpMatrixNorm 2 (centeringProj n * A) = 1 ∧
      inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec n})) A ≠
        lpMatrixNorm 2 (centeringProj n * A) ∧
      ¬ ∃ b : ℝ, 0 ≤ b ∧ Aᵀ * centeringProj n * A ≤ (b ^ 2) • centeringProj n := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
  have hAT_row : Aᵀ ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [A]
    · simp only [Fin.sum_univ_two, Matrix.transpose_apply]; fin_cases i <;> simp [A]
  have hA_col : A ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mp hAT_row
  have hsemi : inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec 2})) A = 0 := by
    obtain ⟨x, hxO, _, hmax⟩ :=
      exists_isMaxOn_inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec 2})) A
    rw [seminormKernel_projSeminorm, mem_orthComplement_iff] at hxO
    have hx_sum : x 0 + x 1 = 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using
        hxO (onesVec 2) (Submodule.subset_span (Set.mem_singleton _))
    have hAx : A *ᵥ x = 0 := by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two, hx_sum]
    rw [hmax, projSeminorm_apply, hAx, mulVec_zero, WithLp.toLp_zero, norm_zero]
  have hPiA : lpMatrixNorm 2 (centeringProj 2 * A) = 1 := by
    refine le_antisymm ?_ ?_
    · refine (lpMatrixNorm_le_iff 2 (centeringProj 2 * A) zero_le_one).mpr fun x ↦ ?_
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ((centeringProj 2 * A) *ᵥ x)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [norm_toLp_two_sq, norm_toLp_two_sq, ← mulVec_mulVec]
        have hcoord : ∀ i : Fin 2, (centeringProj 2 *ᵥ (A *ᵥ x)) i =
            if i = 0 then (x 0 + x 1) / 2 else -((x 0 + x 1) / 2) := fun i ↦ by
          rw [centeringProj_mulVec_apply (by norm_num)]
          fin_cases i <;> simp [avgVec_def, mulVec, dotProduct, Fin.sum_univ_two, A]
          ring
        simp only [dotProduct, Fin.sum_univ_two, hcoord 0, hcoord 1]
        norm_num; linarith [sq_nonneg (x 0 - x 1)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ((centeringProj 2 * A) *ᵥ x)),
        norm_nonneg (WithLp.toLp 2 x)]
    · let x : Fin 2 → ℝ := ![1, 1]
      have hx2 : ‖WithLp.toLp 2 x‖ ^ 2 = 2 := by
        rw [norm_toLp_two_sq, dotProduct]; norm_num [Fin.sum_univ_two, x]
      have hAx2 : ‖WithLp.toLp 2 ((centeringProj 2 * A) *ᵥ x)‖ ^ 2 = 2 := by
        rw [norm_toLp_two_sq, ← mulVec_mulVec, dotProduct, Fin.sum_univ_two]
        have hc : ∀ i : Fin 2, (centeringProj 2 *ᵥ (A *ᵥ x)) i = if i = 0 then 1 else -1 :=
          fun i ↦ by
            rw [centeringProj_mulVec_apply (by norm_num)]
            fin_cases i <;> simp [avgVec_def, mulVec, dotProduct, Fin.sum_univ_two, A, x]
        rw [hc 0, hc 1]; norm_num
      have hsq : ‖WithLp.toLp 2 ((centeringProj 2 * A) *ᵥ x)‖ ^ 2 ≤
          (lpMatrixNorm 2 (centeringProj 2 * A) * ‖WithLp.toLp 2 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (lpMatrixNorm_apply_le 2 (centeringProj 2 * A) x) 2
      rw [mul_pow, hx2, hAx2] at hsq
      nlinarith [lpMatrixNorm_nonneg 2 (centeringProj 2 * A)]
  have hno_lmi : ¬ ∃ b : ℝ, 0 ≤ b ∧ Aᵀ * centeringProj 2 * A ≤ (b ^ 2) • centeringProj 2 := by
    rintro ⟨b, _, hle⟩
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hle
    have hu := hle.2 (onesVec 2)
    have hPi1 : centeringProj 2 *ᵥ onesVec 2 = 0 := by
      rw [centeringProj_def, orthProjVec_mulVec_self]
    have hAPiA : (Aᵀ * centeringProj 2 * A) *ᵥ onesVec 2 = onesVec 2 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      have hA1 : A *ᵥ onesVec 2 = ![2, 0] := by
        ext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      have hPiA1 : centeringProj 2 *ᵥ (A *ᵥ onesVec 2) = ![1, -1] := by
        rw [hA1]; ext j; rw [centeringProj_mulVec_apply (by norm_num)]
        fin_cases j <;> simp [avgVec_def, Fin.sum_univ_two]; norm_num
      rw [hPiA1]; ext i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
      fin_cases i <;> simp [A]
    simp only [star_trivial, sub_mulVec, smul_mulVec, hPi1, hAPiA, smul_zero, zero_sub,
      dotProduct] at hu
    norm_num [Fin.sum_univ_two] at hu
  refine ⟨2, by norm_num, A, hAT_row, hA_col, hsemi, hPiA, by rw [hsemi, hPiA]; norm_num, hno_lmi⟩

/-- Sharp repair of `\eqref{eq:ind-norm-pi2}` (`main.tex:1010-1012`): for `0 < n` and
column-stochastic $A$ ($A^\top$ row-stochastic), $\seminorm{A}{\proj, 2} = \|A \Pi_n\|_2 =
\|\Pi_n A^\top\|_2 = \min \{b \ge 0 : A \Pi_n A^\top \preceq b^2 \Pi_n\}$. -/
theorem inducedSeminorm_proj_two_colStochastic {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ ∈ Matrix.rowStochastic ℝ (Fin n)) :
    inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec n})) A =
        lpMatrixNorm 2 (A * centeringProj n) ∧
      inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec n})) A =
        lpMatrixNorm 2 (centeringProj n * Aᵀ) ∧
      IsLeast {b : ℝ | 0 ≤ b ∧ A * centeringProj n * Aᵀ ≤ (b ^ 2) • centeringProj n}
        (inducedSeminorm (projSeminorm 2 (Submodule.span ℝ {onesVec n})) A) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hdual : inducedSeminorm (projSeminorm 2 K) A = inducedSeminorm (distSeminorm 2 K) Aᵀ := by
    simpa using inducedSeminorm_proj_transpose_eq_dist 2 2 ENNReal.HolderConjugate.instTwoTwo K Aᵀ
  obtain ⟨hPiAT, hleast⟩ := inducedSeminorm_dist_two_rowStochastic hn hA
  have hnorm_eq : lpMatrixNorm 2 (A * centeringProj n) = lpMatrixNorm 2 (centeringProj n * Aᵀ) := by
    rw [← lpMatrixNorm_transpose_eq 2 2 ENNReal.HolderConjugate.instTwoTwo (A * centeringProj n),
      Matrix.transpose_mul, centeringProj_def, orthProjVec_transpose, ← centeringProj_def]
  rw [← hdual] at hPiAT hleast
  rw [transpose_transpose] at hleast
  exact ⟨hPiAT.trans hnorm_eq.symm, hPiAT, hleast⟩

/-- Column-stochastic $\ell_\infty$-projection formula (`\eqref{eq:ind-norm-piinf}`,
`main.tex:1013-1015`): for `0 < n` (`[NeZero n]`) and column-stochastic $A$ ($A^\top$
row-stochastic), $\seminorm{A}{\proj, \infty}$ equals the maximum over rows $i$ of the consensus
$\ell_1$-distance seminorm of row $i$, and equals the sorted row anti-median expression. -/
theorem inducedSeminorm_proj_top_colStochastic {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ ∈ Matrix.rowStochastic ℝ (Fin n))
    {σ : Fin n → Equiv.Perm (Fin n)} (hσ : ∀ i : Fin n, Antitone (fun j ↦ A i (σ i j))) :
    inducedSeminorm (projSeminorm ∞ (Submodule.span ℝ {onesVec n})) A =
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin n ↦ distSeminorm 1 (Submodule.span ℝ {onesVec n}) (fun j ↦ A i j)) ∧
      inducedSeminorm (projSeminorm ∞ (Submodule.span ℝ {onesVec n})) A =
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin n ↦
            (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < n / 2), A i (σ i j)) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (n + 1) / 2 ≤ j.1), A i (σ i j)) := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  have hdual : inducedSeminorm (projSeminorm ∞ K) A = inducedSeminorm (distSeminorm 1 K) Aᵀ := by
    simpa using inducedSeminorm_proj_transpose_eq_dist 1 ∞ ENNReal.HolderConjugate.one_top K Aᵀ
  obtain ⟨h1, h2⟩ := inducedSeminorm_dist_one_rowStochastic hA (σ := σ) (fun i ↦ hσ i)
  exact ⟨hdual.trans h1, hdual.trans h2⟩

/-! ### 4. Bounds on matrix seminorms (`lem/prop:inequalities`, `main.tex:1050-1077`) -/

/-- Lemma  (`main.tex:1050-1077`): for any row-stochastic matrix
$A \in \mathbb{R}^{n \times n}$ and $p \in [1, \infty]$,
$\seminorm{A}{\dist, p} \le |A|_p \le \|A\|_p$. -/
theorem inducedSeminorm_dist_le_deflatedInducedNorm_le_lpMatrixNorm {n : ℕ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    inducedSeminorm (distSeminorm p (Submodule.span ℝ {onesVec n})) A ≤
        deflatedInducedNorm p (onesVec n) A ∧
      deflatedInducedNorm p (onesVec n) A ≤ lpMatrixNorm p A := by
  let K : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {onesVec n}
  refine ⟨?_, ?_⟩
  · rw [deflatedInducedNorm_def]
    refine le_csInf ⟨lpMatrixNorm p (A - Matrix.vecMulVec (onesVec n) 0), 0, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨x, _, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm (distSeminorm p K) A
    obtain ⟨u, huK, hdist⟩ := exists_distSeminorm_eq_norm_sub p K x
    have hu_norm : ‖WithLp.toLp p (x - u)‖ ≤ 1 := hdist ▸ hxs
    have hAuK : A *ᵥ u ∈ K := isKernelInvariant_span_onesVec_of_rowStochastic hA u huK
    have hcuK : Matrix.vecMulVec (onesVec n) c *ᵥ (x - u) ∈ K := by
      rw [vecMulVec_mulVec, op_smul_eq_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hwK : A *ᵥ u + Matrix.vecMulVec (onesVec n) c *ᵥ (x - u) ∈ K := K.add_mem hAuK hcuK
    have heq : A *ᵥ x - (A *ᵥ u + Matrix.vecMulVec (onesVec n) c *ᵥ (x - u)) =
        (A - Matrix.vecMulVec (onesVec n) c) *ᵥ (x - u) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, sub_mulVec, mulVec_sub]; ring
    calc inducedSeminorm (distSeminorm p K) A = distSeminorm p K (A *ᵥ x) := hmax
      _ ≤ ‖WithLp.toLp p (A *ᵥ x - (A *ᵥ u + Matrix.vecMulVec (onesVec n) c *ᵥ (x - u)))‖ :=
          distSeminorm_le_norm_sub hwK
      _ = ‖WithLp.toLp p ((A - Matrix.vecMulVec (onesVec n) c) *ᵥ (x - u))‖ := by rw [heq]
      _ ≤ lpMatrixNorm p (A - Matrix.vecMulVec (onesVec n) c) * ‖WithLp.toLp p (x - u)‖ :=
          lpMatrixNorm_apply_le p _ _
      _ ≤ lpMatrixNorm p (A - Matrix.vecMulVec (onesVec n) c) * 1 :=
          mul_le_mul_of_nonneg_left hu_norm (lpMatrixNorm_nonneg p _)
      _ = lpMatrixNorm p (A - Matrix.vecMulVec (onesVec n) c) := mul_one _
  · simpa using deflatedInducedNorm_le p (onesVec n) A 0

/-! ### 5. Conjecture  (`main.tex:2387-2393`) -/

/-- Case $p = 1$ of Conjecture : for every row-stochastic matrix
$A \in \mathbb{R}^{n \times n}$, $|A|_1 = \seminorm{A}{\dist, 1}$. -/
theorem deflatedInducedNorm_one_eq_inducedSeminorm_dist {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    deflatedInducedNorm 1 (onesVec n) A =
      inducedSeminorm (distSeminorm 1 (Submodule.span ℝ {onesVec n})) A := by
  have hAK := isKernelInvariant_span_onesVec_of_rowStochastic hA
  have hmain := ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist 1 ∞
    ENNReal.HolderConjugate.one_top hAK
  rw [← ergodicityCoeffLp_top_eq_deflatedInducedNorm_one (onesVec n) A,
    ergodicityCoeffLp_eq_subspace, hmain.1, hmain.2]

/-- Case $p = 2$ of Conjecture : for every row-stochastic matrix
$A \in \mathbb{R}^{n \times n}$, $|A|_2 = \seminorm{A}{\dist, 2}$. -/
theorem deflatedInducedNorm_two_eq_inducedSeminorm_dist {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.rowStochastic ℝ (Fin n)) :
    deflatedInducedNorm 2 (onesVec n) A =
      inducedSeminorm (distSeminorm 2 (Submodule.span ℝ {onesVec n})) A := by
  have hAK := isKernelInvariant_span_onesVec_of_rowStochastic hA
  have hmain := ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist 2 2
    ENNReal.HolderConjugate.instTwoTwo hAK
  rw [deflatedInducedNorm_two_eq_lpMatrixNorm_orthProj (onesVec n) A,
    ← ergodicityCoeffLp_two_eq_lpMatrixNorm_orthProj (onesVec n) A,
    ergodicityCoeffLp_eq_subspace, hmain.1, hmain.2]

/-- Disproof of Conjecture  (`main.tex:2387-2393`) at $p = \infty$ on a
$4 \times 4$ strictly positive primitive row-stochastic matrix:
$\seminorm{A}{\dist, \infty} = 2/5 < 1/2 \le |A|_\infty$. -/
theorem exists_not_conj_distdefl :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      0 < n ∧ A ∈ Matrix.rowStochastic ℝ (Fin n) ∧ A.IsPrimitive ∧ (∀ i j, 0 < A i j) ∧
      inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec n})) A <
        deflatedInducedNorm ∞ (onesVec n) A := by
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1 / 20, 9 / 20, 9 / 20, 1 / 20], ![1 / 20, 9 / 20, 1 / 20, 9 / 20],
      ![1 / 20, 1 / 20, 9 / 20, 9 / 20], ![1 / 4, 1 / 4, 1 / 4, 1 / 4]]
  have hpos : ∀ i j : Fin 4, 0 < A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A ∈ Matrix.rowStochastic ℝ (Fin 4) :=
    (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun i j ↦ (hpos i j).le,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_four, A] <;> norm_num⟩
  have hprim : A.IsPrimitive :=
    ⟨fun i j ↦ (hpos i j).le, ⟨1, one_pos, fun i j ↦ by simpa using hpos i j⟩⟩
  have hdist : inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec 4})) A = 2 / 5 := by
    have hmain := ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist ∞ 1
      ENNReal.HolderConjugate.top_one (isKernelInvariant_span_onesVec_of_rowStochastic hA)
    have hbridge : inducedSeminorm (distSeminorm ∞ (Submodule.span ℝ {onesVec 4})) A =
        stochErgodicityCoeffLp 1 A := by
      rw [← hmain.2, ← hmain.1, ← ergodicityCoeffLp_eq_subspace, ← stochErgodicityCoeffLp_def]
    rw [hbridge, (stochErgodicityCoeffLp_one_eq hA).1]
    have hle : Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 4 × Fin 4 ↦ ∑ k : Fin 4, |A p.1 k - A p.2 k|) ≤ 4 / 5 :=
      Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ by
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, A] <;> norm_num
    have hge : 4 / 5 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 4 × Fin 4 ↦ ∑ k : Fin 4, |A p.1 k - A p.2 k|) := by
      have h01 : ∑ k : Fin 4, |A 0 k - A 1 k| = 4 / 5 := by
        simp [Fin.sum_univ_four, A]; norm_num
      exact h01 ▸ Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ ∑ k : Fin 4, |A p.1 k - A p.2 k|)
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    linarith [le_antisymm hle hge]
  have hpsi : (1 / 2 : ℝ) ≤ deflatedInducedNorm ∞ (onesVec 4) A := by
    rw [deflatedInducedNorm_def]
    refine le_csInf ⟨lpMatrixNorm ∞ (A - Matrix.vecMulVec (onesVec 4) 0), 0, rfl⟩ ?_
    rintro r ⟨c, rfl⟩
    let B : Matrix (Fin 4) (Fin 4) ℝ := A - Matrix.vecMulVec (onesVec 4) c
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4, |B i j| ≤ 4 * lpMatrixNorm ∞ B :=
      (Finset.sum_le_sum fun i _ ↦ le_lpMatrixNorm_top B i).trans_eq
        (by simp [Finset.sum_const])
    have hc0 : (1 / 5 : ℝ) ≤ ∑ i : Fin 4, |B i 0| := by
      have htri : (1 / 5 : ℝ) ≤ |(20⁻¹ : ℝ) - c 0| + |(4⁻¹ : ℝ) - c 0| := by
        have := abs_sub_le (20⁻¹ : ℝ) (c 0) 4⁻¹
        rw [abs_sub_comm (c 0) 4⁻¹] at this; norm_num at this; linarith
      dsimp only [B]
      simp_rw [Fin.sum_univ_four, Matrix.sub_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul]
      simp [A]; linarith [abs_nonneg ((20⁻¹ : ℝ) - c 0)]
    have hc_other : ∀ j ∈ ({1, 2, 3} : Finset (Fin 4)), (3 / 5 : ℝ) ≤ ∑ i : Fin 4, |B i j| := by
      have htri : ∀ y : ℝ,
          (3 / 5 : ℝ) ≤ |9 / 20 - y| + |9 / 20 - y| + |(20⁻¹ : ℝ) - y| + |(4⁻¹ : ℝ) - y| :=
        fun y ↦ by
          have h1 := abs_sub_le (9 / 20 : ℝ) y 20⁻¹
          have h2 := abs_sub_le (9 / 20 : ℝ) y 4⁻¹
          rw [abs_sub_comm y 20⁻¹] at h1; rw [abs_sub_comm y 4⁻¹] at h2
          norm_num at h1 h2; linarith
      intro j hj
      fin_cases hj <;>
        · dsimp only [B]
          simp_rw [Fin.sum_univ_four, Matrix.sub_apply, Matrix.vecMulVec_apply, onesVec_apply,
            one_mul]
          simp [A]; linarith [htri (c 1), htri (c 2), htri (c 3)]
    have htot : (2 : ℝ) ≤ ∑ i : Fin 4, ∑ j : Fin 4, |B i j| := by
      rw [Finset.sum_comm, Fin.sum_univ_four]
      linarith [hc_other 1 (by simp), hc_other 2 (by simp), hc_other 3 (by simp)]
    linarith
  exact ⟨4, A, by norm_num, hA, hprim, hpos, by linarith⟩

end Papers.arxiv_2201_03103
