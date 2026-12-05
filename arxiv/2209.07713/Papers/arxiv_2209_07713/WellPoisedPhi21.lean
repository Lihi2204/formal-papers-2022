module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Analysis.QCalculus.Summation
public import Papers.arxiv_2209_07713.HypergeometricLemmas
import PaperLib.Analysis.QCalculus.AnalyticBailey
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Evaluation of the Well-Poised ${}_2\phi_1(a, b; a q^2 / b; q^2, q / b)$ Series

This module proves the well-poised ${}_2\phi_1$ evaluation established in Section 2.3 of
`arXiv:2209.07713` under standard Lean axioms, first over any complete characteristic-zero
nontrivially normed field for $\lVert u \rVert < 1$ with $u^2 = a$, and then for arbitrary
$u \in \mathbb{C}$ via analytic continuation of entire holomorphic functions.

## Main declarations

- `phi21_wellPoised_eval_of_norm_lt_one`: evaluation of
  ${}_2\phi_1(a, b; a q^2 / b \mid q^2; q / b)$ when $\lVert u \rVert < 1$ and $u^2 = a$.
- `phi21_wellPoised_mul_qPochhammerInf`: entire denominator-cleared identity over $\mathbb{C}$.
- `phi21_wellPoised_eval`: unrestricted evaluation over $\mathbb{C}$ for any $u^2 = a$.
- `phi21_wellPoised_eval_cpow`: principal-square-root specialization using `a ^ (1 / 2 : ℂ)`.

## Source correspondence

- `main.tex` Section 2.3 (`lines 474–492`), `\label{71+}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07713

/-- Well-poised ${}_2\phi_1(a, b; a q^2 / b \mid q^2; q / b)$ evaluation over any complete
characteristic-zero nontrivially normed field when $\lVert u \rVert < 1$ and $u^2 = a$. -/
theorem phi21_wellPoised_eval_of_norm_lt_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {a b q u : 𝕜} (hu : u ^ 2 = a) (hq : ‖q‖ < 1)
    (hb0 : b ≠ 0) (hqb : ‖q / b‖ < 1) (hu1 : ‖u‖ < 1)
    (hden : ∀ k : ℕ, a * q ^ 2 / b * (q ^ 2) ^ k ≠ 1) :
    QCalculus.phi21 a b (a * q ^ 2 / b) (q ^ 2) (q / b) =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (-u) q * TauCeti.qPochhammerInf (q * u / b) q +
          TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (-(q * u / b)) q) /
        (2 * TauCeti.qPochhammerInf (a * q ^ 2 / b) (q ^ 2) *
          TauCeti.qPochhammerInf (q / b) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  by_cases hu0 : u = 0
  · subst hu0
    have ha0 : a = 0 := by rw [← hu]; ring
    subst ha0
    rw [QCalculus.phi21_eq_tsum]
    simp only [zero_mul, zero_div]
    have hterm : (fun k : ℕ ↦
        TauCeti.qPochhammer (0 : 𝕜) (q ^ 2) k * TauCeti.qPochhammer b (q ^ 2) k /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer 0 (q ^ 2) k) *
          (q / b) ^ k) =
        fun k : ℕ ↦
          TauCeti.qPochhammer b (q ^ 2) k / TauCeti.qPochhammer (q ^ 2) (q ^ 2) k *
            (q / b) ^ k := funext fun k ↦ by simp
    rw [hterm, QCalculus.tsum_qBinomial b hq2 hqb,
      show b * (q / b) = q by field_simp [hb0]]
    simp only [neg_zero, mul_zero, zero_div, TauCeti.qPochhammerInf_zero_left, mul_one]
    have hqb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hqb
    field_simp [htwo, hqb_inf]
    ring
  · have ha0 : a ≠ 0 := by rw [← hu]; exact pow_ne_zero 2 hu0
    have ha1 : ‖a‖ < 1 := by rw [← hu, norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu1 two_ne_zero
    have hbz : ∀ k : ℕ, b * (q / b) * (q ^ 2) ^ k ≠ 1 := fun k ↦ by
      rw [show b * (q / b) * (q ^ 2) ^ k = q ^ (2 * k + 1) by
        rw [show b * (q / b) = q by field_simp [hb0]]; ring]
      intro h1
      have hnorm : ‖q ^ (2 * k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [h1, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    rw [phi21_comm a b, QCalculus.heine_first_transform b hq2 hqb ha1 ha0 hden hbz,
      show b * (q / b) = q by field_simp [hb0],
      show a * q ^ 2 / b / a = q ^ 2 / b by field_simp [ha0, hb0],
      QCalculus.phi21_eq_tsum]
    have heven_term : ∀ k : ℕ,
        TauCeti.qPochhammer (q ^ 2 / b) (q ^ 2) k * TauCeti.qPochhammer (q / b) (q ^ 2) k /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k) *
            a ^ k =
          TauCeti.qPochhammer (q / b) q (2 * k) / TauCeti.qPochhammer q q (2 * k) *
            a ^ k := fun k ↦ by
      have hnum : TauCeti.qPochhammer (q ^ 2 / b) (q ^ 2) k *
          TauCeti.qPochhammer (q / b) (q ^ 2) k = TauCeti.qPochhammer (q / b) q (2 * k) := by
        rw [QCalculus.qPochhammer_two_mul (q / b) q k,
          show q / b * q = q ^ 2 / b by ring, mul_comm]
      have hden' : TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * TauCeti.qPochhammer q (q ^ 2) k =
          TauCeti.qPochhammer q q (2 * k) := by
        simpa [sq, mul_comm] using (QCalculus.qPochhammer_two_mul q q k).symm
      rw [hnum, hden']
    simp_rw [heven_term]
    have hnu1 : ‖-u‖ < 1 := by simpa using hu1
    have hsum_pos := QCalculus.summable_qBinomial_term (q / b) hq hu1
    have hsum_neg := QCalculus.summable_qBinomial_term (q / b) hq hnu1
    have heven_sum :
        (∑' k : ℕ, TauCeti.qPochhammer (q / b) q (2 * k) / TauCeti.qPochhammer q q (2 * k) *
            a ^ k) =
          ((∑' n : ℕ, TauCeti.qPochhammer (q / b) q n / TauCeti.qPochhammer q q n * u ^ n) +
            ∑' n : ℕ, TauCeti.qPochhammer (q / b) q n / TauCeti.qPochhammer q q n * (-u) ^ n) /
            2 := by
      rw [← hsum_pos.tsum_add hsum_neg]
      set g : ℕ → 𝕜 := fun n ↦
        TauCeti.qPochhammer (q / b) q n / TauCeti.qPochhammer q q n * u ^ n +
          TauCeti.qPochhammer (q / b) q n / TauCeti.qPochhammer q q n * (-u) ^ n
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
        fun _ _ (h : 2 * _ = 2 * _) ↦ by omega
      have hsupp : Function.support g ⊆ Set.range (fun k : ℕ ↦ 2 * k) := by
        intro n hn
        by_cases hpar : n % 2 = 0
        · exact ⟨n / 2, by dsimp; omega⟩
        · exfalso
          apply hn
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m + 1 := ⟨n / 2, by omega⟩
          dsimp only [g]
          have hodd : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := Odd.neg_pow ⟨m, rfl⟩ u
          rw [hodd]
          ring
      rw [← hinj.tsum_eq hsupp]
      have hg2 : ∀ k : ℕ, g (2 * k) =
          2 * (TauCeti.qPochhammer (q / b) q (2 * k) / TauCeti.qPochhammer q q (2 * k) *
            a ^ k) := fun k ↦ by
        dsimp only [g]
        rw [← hu, pow_mul, pow_mul, neg_sq]
        ring
      simp_rw [hg2]
      rw [tsum_mul_left, mul_div_cancel_left₀ _ htwo]
    rw [heven_sum, QCalculus.tsum_qBinomial (q / b) hq hu1,
      QCalculus.tsum_qBinomial (q / b) hq hnu1, ← hu, QCalculus.qPochhammerInf_sq_eq_mul_neg u hq]
    have hu_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hu1
    have hnu_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hnu1
    have hden_inf := TauCeti.qPochhammerInf_ne_zero hq2 (by simpa [← hu] using hden)
    have hqb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hqb
    rw [show q / b * u = q * u / b by ring, show q / b * -u = -(q * u / b) by ring]
    field_simp [htwo, hu_inf, hnu_inf, hden_inf, hqb_inf]

private theorem differentiable_qPochhammer_sq_left (Q : ℂ) (k : ℕ) :
    Differentiable ℂ fun u : ℂ ↦ TauCeti.qPochhammer (u ^ 2) Q k := by
  induction k with
  | zero =>
    simp [TauCeti.qPochhammer_zero]
  | succ k ih =>
    have hstep : (fun u : ℂ ↦ TauCeti.qPochhammer (u ^ 2) Q (k + 1)) =
        fun u : ℂ ↦ TauCeti.qPochhammer (u ^ 2) Q k * (1 - u ^ 2 * Q ^ k) :=
      funext fun u ↦ TauCeti.qPochhammer_succ (u ^ 2) Q k
    rw [hstep]
    exact ih.mul (differentiable_const 1 |>.sub ((differentiable_id.pow 2).mul_const (Q ^ k)))

/-- Entire denominator-cleared form of the well-poised ${}_2\phi_1$ evaluation for all
$u \in \mathbb{C}$ when $\lVert q \rVert < 1$, $b \ne 0$, and $\lVert q / b \rVert < 1$. -/
theorem phi21_wellPoised_mul_qPochhammerInf {b q : ℂ} (hq : ‖q‖ < 1) (hb0 : b ≠ 0)
    (hqb : ‖q / b‖ < 1) (u : ℂ) :
    (∑' k : ℕ,
        TauCeti.qPochhammer (u ^ 2) (q ^ 2) k * TauCeti.qPochhammer b (q ^ 2) k *
          TauCeti.qPochhammerInf (u ^ 2 * q ^ 2 / b * (q ^ 2) ^ k) (q ^ 2) /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * (q / b) ^ k) =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (-u) q * TauCeti.qPochhammerInf (q * u / b) q +
          TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (-(q * u / b)) q) /
        (2 * TauCeti.qPochhammerInf (q / b) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  set F : ℕ → ℂ → ℂ := fun k w ↦
    TauCeti.qPochhammer (w ^ 2) (q ^ 2) k * TauCeti.qPochhammer b (q ^ 2) k *
      TauCeti.qPochhammerInf (w ^ 2 * q ^ 2 / b * (q ^ 2) ^ k) (q ^ 2) /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * (q / b) ^ k
  set G : ℂ → ℂ := fun w ↦ ∑' k : ℕ, F k w
  set H : ℂ → ℂ := fun w ↦
    TauCeti.qPochhammerInf q (q ^ 2) *
      (TauCeti.qPochhammerInf (-w) q * TauCeti.qPochhammerInf (q * w / b) q +
        TauCeti.qPochhammerInf w q * TauCeti.qPochhammerInf (-(q * w / b)) q) /
      (2 * TauCeti.qPochhammerInf (q / b) (q ^ 2))
  have hF_diff : ∀ k : ℕ, Differentiable ℂ (F k) := fun k ↦ by
    dsimp only [F]
    have h1 := (differentiable_qPochhammer_sq_left (q ^ 2) k).mul_const
      (TauCeti.qPochhammer b (q ^ 2) k)
    have h2 : Differentiable ℂ (fun w : ℂ ↦
        TauCeti.qPochhammerInf (w ^ 2 * q ^ 2 / b * (q ^ 2) ^ k) (q ^ 2)) :=
      (TauCeti.differentiable_qPochhammerInf_left hq2).comp
        ((((differentiable_id.pow 2).mul_const (q ^ 2)).div_const b).mul_const ((q ^ 2) ^ k))
    exact ((h1.mul h2).div_const (TauCeti.qPochhammer (q ^ 2) (q ^ 2) k)).mul_const ((q / b) ^ k)
  have hG_diff : Differentiable ℂ G := by
    intro z
    set R : ℝ := ‖z‖ + 1
    have hR0 : 0 < R := by positivity
    have hq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    set M_R : ℝ :=
      Real.exp (R ^ 2 / (1 - ‖q ^ 2‖)) * Real.exp (‖b‖ / (1 - ‖q ^ 2‖)) *
        ((1 + R ^ 2 * ‖q ^ 2 / b‖) *
          Real.exp (‖q ^ 2‖ * (R ^ 2 * ‖q ^ 2 / b‖) / (1 - ‖q ^ 2‖))) *
        ((1 + ‖q ^ 2‖) * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) /
          ‖TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)‖)
    have hsum : Summable fun k : ℕ ↦ M_R * ‖q / b‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg _) hqb).mul_left M_R
    have hbound : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R →
        ‖F k w‖ ≤ M_R * ‖q / b‖ ^ k := by
      intro k w hw
      have hwR : ‖w‖ ≤ R := (by simpa using hw : ‖w‖ < R).le
      have hw2 : ‖w ^ 2‖ ≤ R ^ 2 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hwR 2
      have hb1 : ‖TauCeti.qPochhammer (w ^ 2) (q ^ 2) k‖ ≤
          Real.exp (R ^ 2 / (1 - ‖q ^ 2‖)) :=
        (QCalculus.norm_qPochhammer_le_exp (w ^ 2) hq2 k).trans <|
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hw2 (by linarith))
      have hb2 := QCalculus.norm_qPochhammer_le_exp b hq2 k
      have hwqb : ‖w ^ 2 * q ^ 2 / b‖ ≤ R ^ 2 * ‖q ^ 2 / b‖ := by
        rw [mul_div_assoc, norm_mul]
        exact mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)
      have hb3 : ‖TauCeti.qPochhammerInf (w ^ 2 * q ^ 2 / b * (q ^ 2) ^ k) (q ^ 2)‖ ≤
          (1 + R ^ 2 * ‖q ^ 2 / b‖) *
            Real.exp (‖q ^ 2‖ * (R ^ 2 * ‖q ^ 2 / b‖) / (1 - ‖q ^ 2‖)) := by
        refine (norm_qPochhammerInf_mul_pow_le hq2 (w ^ 2 * q ^ 2 / b) k).trans ?_
        refine mul_le_mul (by linarith) ?_ (Real.exp_nonneg _) (by positivity)
        exact Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwqb (norm_nonneg _)) (by linarith)
      have hb4 := QCalculus.norm_inv_qPochhammer_le hq2 hq2_inf k
      rw [norm_inv] at hb4
      dsimp only [F]
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow]
      have hprod12 : ‖TauCeti.qPochhammer (w ^ 2) (q ^ 2) k‖ *
            ‖TauCeti.qPochhammer b (q ^ 2) k‖ ≤
          Real.exp (R ^ 2 / (1 - ‖q ^ 2‖)) * Real.exp (‖b‖ / (1 - ‖q ^ 2‖)) :=
        mul_le_mul hb1 hb2 (norm_nonneg _) (Real.exp_nonneg _)
      have hprod123 := mul_le_mul hprod12 hb3 (norm_nonneg _) (by positivity)
      have hprod1234 := mul_le_mul hprod123 hb4 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hprod1234 (pow_nonneg (norm_nonneg _) k)
    have hDiffOn : DifferentiableOn ℂ G (Metric.ball 0 R) :=
      Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun k ↦ (hF_diff k).differentiableOn) Metric.isOpen_ball hbound
    exact hDiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  have hH_diff : Differentiable ℂ H := by
    dsimp only [H]
    have hd := TauCeti.differentiable_qPochhammerInf_left hq
    have h1 := (hd.comp differentiable_id.neg).mul
      (hd.comp ((differentiable_id.const_mul q).div_const b))
    have h2 := hd.mul (hd.comp (((differentiable_id.const_mul q).div_const b).neg))
    exact ((h1.add h2).const_mul (TauCeti.qPochhammerInf q (q ^ 2))).div_const _
  set δ : ℝ := min (1 / 2) (1 / (‖q ^ 2 / b‖ + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have heq_nhds : G =ᶠ[nhds (0 : ℂ)] H := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
    have hwδ : ‖w‖ < δ := by simpa using hw
    have hw1 : ‖w‖ < 1 := hwδ.trans_le ((min_le_left _ _).trans (by norm_num))
    have hw_den_norm : ‖w ^ 2 * q ^ 2 / b‖ < 1 := by
      have hw_bound : ‖w‖ < 1 / (‖q ^ 2 / b‖ + 1) := hwδ.trans_le (min_le_right _ _)
      have hw2_le : ‖w ^ 2‖ ≤ ‖w‖ := by
        rw [norm_pow, sq]
        exact mul_le_of_le_one_right (norm_nonneg w) hw1.le
      rw [mul_div_assoc, norm_mul]
      calc ‖w ^ 2‖ * ‖q ^ 2 / b‖
          ≤ ‖w‖ * ‖q ^ 2 / b‖ := mul_le_mul_of_nonneg_right hw2_le (norm_nonneg _)
        _ < (1 / (‖q ^ 2 / b‖ + 1)) * (‖q ^ 2 / b‖ + 1) := by
            have h1 : ‖w‖ * ‖q ^ 2 / b‖ ≤ ‖w‖ * (‖q ^ 2 / b‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg w)
            exact h1.trans_lt (mul_lt_mul_of_pos_right hw_bound (by positivity))
        _ = 1 := one_div_mul_cancel (by positivity)
    have hden_w : ∀ k : ℕ, w ^ 2 * q ^ 2 / b * (q ^ 2) ^ k ≠ 1 := fun k h1 ↦ by
      have hpow : ‖(q ^ 2) ^ k‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq2.le
      have hlt : ‖w ^ 2 * q ^ 2 / b * (q ^ 2) ^ k‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans_lt hw_den_norm
      rw [h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hden_inf : TauCeti.qPochhammerInf (w ^ 2 * q ^ 2 / b) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq2 hden_w
    have heval := phi21_wellPoised_eval_of_norm_lt_one rfl hq hb0 hqb hw1 hden_w
    have hclear : G w =
        TauCeti.qPochhammerInf (w ^ 2 * q ^ 2 / b) (q ^ 2) *
          QCalculus.phi21 (w ^ 2) b (w ^ 2 * q ^ 2 / b) (q ^ 2) (q / b) := by
      dsimp only [G, F]
      rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hk_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hden_inf k
      have hq2k_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2) k
      rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (w ^ 2 * q ^ 2 / b) k]
      field_simp [hk_ne, hq2k_ne]
    rw [hclear, heval]
    dsimp only [H]
    have hqb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hqb
    field_simp [hden_inf, hqb_inf]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hG_diff.differentiableOn.analyticOnNhd isOpen_univ)
    (hH_diff.differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) heq_nhds (Set.mem_univ u)

/-- Well-poised ${}_2\phi_1(a, b; a q^2 / b \mid q^2; q / b)$ evaluation over $\mathbb{C}$ for
all $u \in \mathbb{C}$ with $u^2 = a$ (without $\lVert u \rVert < 1$). -/
theorem phi21_wellPoised_eval {a b q u : ℂ} (hu : u ^ 2 = a) (hq : ‖q‖ < 1) (hb0 : b ≠ 0)
    (hqb : ‖q / b‖ < 1) (hden : ∀ k : ℕ, a * q ^ 2 / b * (q ^ 2) ^ k ≠ 1) :
    QCalculus.phi21 a b (a * q ^ 2 / b) (q ^ 2) (q / b) =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (-u) q * TauCeti.qPochhammerInf (q * u / b) q +
          TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (-(q * u / b)) q) /
        (2 * TauCeti.qPochhammerInf (a * q ^ 2 / b) (q ^ 2) *
          TauCeti.qPochhammerInf (q / b) (q ^ 2)) := by
  subst hu
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hden_inf : TauCeti.qPochhammerInf (u ^ 2 * q ^ 2 / b) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq2 hden
  have hqb_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hqb
  have hclear :
      TauCeti.qPochhammerInf (u ^ 2 * q ^ 2 / b) (q ^ 2) *
          QCalculus.phi21 (u ^ 2) b (u ^ 2 * q ^ 2 / b) (q ^ 2) (q / b) =
        ∑' k : ℕ,
          TauCeti.qPochhammer (u ^ 2) (q ^ 2) k * TauCeti.qPochhammer b (q ^ 2) k *
            TauCeti.qPochhammerInf (u ^ 2 * q ^ 2 / b * (q ^ 2) ^ k) (q ^ 2) /
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) k * (q / b) ^ k := by
    rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hden_inf k
    have hq2k_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2) k
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (u ^ 2 * q ^ 2 / b) k]
    field_simp [hk_ne, hq2k_ne]
  rw [phi21_wellPoised_mul_qPochhammerInf hq hb0 hqb u] at hclear
  apply mul_left_cancel₀ hden_inf
  rw [hclear]
  field_simp [hden_inf, hqb_inf]
  rw [mul_comm (q ^ 2) (u ^ 2), mul_div_cancel_right₀ _ hden_inf]

/-- Principal-square-root form of the well-poised ${}_2\phi_1$ evaluation over $\mathbb{C}$ using
`a ^ (1 / 2 : ℂ)`. -/
theorem phi21_wellPoised_eval_cpow (a : ℂ) {b q : ℂ} (hq : ‖q‖ < 1) (hb0 : b ≠ 0)
    (hqb : ‖q / b‖ < 1) (hden : ∀ k : ℕ, a * q ^ 2 / b * (q ^ 2) ^ k ≠ 1) :
    QCalculus.phi21 a b (a * q ^ 2 / b) (q ^ 2) (q / b) =
      TauCeti.qPochhammerInf q (q ^ 2) *
        (TauCeti.qPochhammerInf (-(a ^ (1 / 2 : ℂ))) q *
            TauCeti.qPochhammerInf (q * a ^ (1 / 2 : ℂ) / b) q +
          TauCeti.qPochhammerInf (a ^ (1 / 2 : ℂ)) q *
            TauCeti.qPochhammerInf (-(q * a ^ (1 / 2 : ℂ) / b)) q) /
        (2 * TauCeti.qPochhammerInf (a * q ^ 2 / b) (q ^ 2) *
          TauCeti.qPochhammerInf (q / b) (q ^ 2)) := by
  have hsq : (a ^ (1 / 2 : ℂ)) ^ 2 = a := by
    by_cases ha : a = 0
    · subst ha
      rw [Complex.zero_cpow (by norm_num), zero_pow two_ne_zero]
    · rw [sq, ← Complex.cpow_add _ _ ha, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
        Complex.cpow_one]
  exact phi21_wellPoised_eval hsq hq hb0 hqb hden

end Papers.arxiv_2209_07713
