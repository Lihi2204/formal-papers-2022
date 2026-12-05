module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Normal ordering of degenerate integral powers of number operator and its applications",
   arXiv:2204.02595 (arXiv:2204.02595v1), https://arxiv.org/abs/2204.02595.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02595.Applications
public import Papers.arxiv_2204_02595.BosonFock
public import Papers.arxiv_2204_02595.DegenerateCombinatorics

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coherent-State Degenerate Bell Recurrences, Dobiński Series, and Witness

Binomial recurrences for $\phi_{k, \lambda}(|z|^2)$ and $\phi_{k, \lambda}$ via term-by-term
differentiation of $f_{\lambda, z}(t) = \mathrm{Re}\,\langle z | e_\lambda^{a^\dagger a}(t) | z
\rangle$, Dobiński-like series for $\phi_{k, \lambda}(|z|^2)$ and $\phi_{k, \lambda}$ via the
occupation-number expansion of $\langle z | (a^\dagger a)_{k, \lambda} | z \rangle$, and a joint
intended-domain witness in Lean with standard axioms.

## Main declarations

In `Papers.arxiv_2204_02595`:
- Recurrences: `hasSum_deriv_coherentDegExpFun`, `hasSum_subtype_ge_one_deriv_coherentDegExpFun`,
  `hasSum_deriv_coherentDegExpFun_cauchy`, `degenerateBellPoly_norm_sq_succ`,
  `degenerateBellPoly_norm_sq_succ_of_norm_eq_one`, `degenerateBellNumber_succ_via_coherent`.
- Dobiński series & witness: `hasSum_prod_inner_coherentState_bosonDegPower`,
  `inner_coherentState_bosonDegPower_eq_tsum`, `re_inner_coherentState_bosonDegPower_eq_tsum`,
  `degenerateBellPoly_norm_sq_eq_dobinski`, `degenerateBellPoly_norm_sq_eq_dobinski_shift`,
  `degenerateBellPoly_norm_sq_eq_dobinski_subtype_ge_one`,
  `degenerateBellNumber_eq_dobinski_via_coherent`,
  `degenerateBellNumber_eq_dobinski_shift_via_coherent`,
  `degenerateBellNumber_eq_dobinski_subtype_ge_one_via_coherent`,
  `exists_bosonNormalOrdering_intended_witness`.

## Source correspondence

`main.tex` (Section 2, lines 256--290):
- Eqs. (33)--(34): `hasSum_deriv_coherentDegExpFun`,
  `hasSum_subtype_ge_one_deriv_coherentDegExpFun`, `hasSum_deriv_coherentDegExpFun_cauchy`,
  `degenerateBellPoly_norm_sq_succ`, `degenerateBellPoly_norm_sq_succ_of_norm_eq_one`,
  `degenerateBellNumber_succ_via_coherent`.
- Eqs. (35)--(37): `hasSum_prod_inner_coherentState_bosonDegPower`,
  `inner_coherentState_bosonDegPower_eq_tsum`, `re_inner_coherentState_bosonDegPower_eq_tsum`,
  `degenerateBellPoly_norm_sq_eq_dobinski`, `degenerateBellPoly_norm_sq_eq_dobinski_shift`,
  `degenerateBellPoly_norm_sq_eq_dobinski_subtype_ge_one`,
  `degenerateBellNumber_eq_dobinski_via_coherent`,
  `degenerateBellNumber_eq_dobinski_shift_via_coherent`,
  `degenerateBellNumber_eq_dobinski_subtype_ge_one_via_coherent`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2204_02595

private lemma ofReal_degenerateBellPoly_norm_sq (lam : ℝ) (z : ℂ) (n : ℕ) :
    ((degenerateBellPoly lam (‖z‖ ^ 2) n : ℝ) : ℂ) =
      degenerateBellPoly (lam : ℂ) ((‖z‖ : ℂ) ^ 2) n := by
  rw [← Complex.ofReal_pow ‖z‖ 2]
  simpa only [Complex.coe_algebraMap] using
    (algebraMap ℝ ℂ).map_degenerateBellPoly lam (‖z‖ ^ 2) n

private lemma conj_mul_self_eq_norm_sq'' (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa using (RCLike.inner_apply' z z).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z)

/-! ### Degenerate Bell recurrences via term-by-term differentiation -/

section BellRecurrences

private lemma abs_degenerateBellPoly_le_neg_abs (lam x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    |degenerateBellPoly lam x n| ≤ degenerateBellPoly (-|lam|) x n := by
  have h1 : ∀ m : ℕ, |degenerateStirlingFirst lam n m| ≤ degenerateStirlingFirst (-|lam|) n m :=
    fun m ↦ by
      rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
      push_cast
      have hnn : |(n.stirlingFirst m : ℝ)| = (n.stirlingFirst m : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hnn, abs_pow,
        neg_pow |lam|]
      have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
      linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq.symm
  have h2 : ∀ k : ℕ,
      |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := fun k ↦ by
    rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
    have hnn : |(m.stirlingSecond k : ℝ)| = (m.stirlingSecond k : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, hnn]; exact mul_le_mul_of_nonneg_right (h1 m) (Nat.cast_nonneg _)
  rw [degenerateBellPoly_def, degenerateBellPoly_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  have hnn : |x ^ k| = x ^ k := abs_of_nonneg (pow_nonneg hx _)
  rw [abs_mul, hnn]; exact mul_le_mul_of_nonneg_right (h2 k) (pow_nonneg hx _)

private lemma exists_abs_le_of_summable {a : ℕ → ℝ} (ha : Summable a) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, |a j| ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha.tendsto_atTop_zero 1 zero_lt_one
  refine ⟨1 + ∑ j ∈ Finset.range N, |a j|, by positivity, fun j ↦ ?_⟩
  by_cases hj : j < N
  · linarith [Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hj)]
  · have h1 : |a j| < 1 := by simpa [Real.dist_eq, sub_zero] using hN j (not_lt.mp hj)
    linarith [Finset.sum_nonneg (f := fun i ↦ |a i|) (s := Finset.range N) fun _ _ ↦ abs_nonneg _]

private lemma exists_radius_between_real {lam t : ℝ} (ht : |lam * t| < 1) :
    ∃ s : ℝ, |t| < s ∧ |lam * s| < 1 := by
  by_cases hlam : lam = 0
  · exact ⟨|t| + 1, by linarith, by simp [hlam]⟩
  · have hpos : 0 < |lam| := abs_pos.mpr hlam
    have hmul_inv : |lam| * |lam|⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have hlt_inv : |t| < |lam|⁻¹ := by
      rw [abs_mul] at ht; by_contra hge
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp hge) hpos.le]
    refine ⟨(|t| + |lam|⁻¹) / 2, by linarith, ?_⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < (|t| + |lam|⁻¹) / 2)]; nlinarith

private lemma bell_r_div_s_term_eq (a r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (m : ℕ) :
    a * (r ^ m / (m.factorial : ℝ)) =
      (a * (s ^ (m + 1) / ((m + 1).factorial : ℝ))) * (((m + 1 : ℕ) : ℝ) / r) *
        (r / s) ^ (m + 1) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.factorial_succ, div_pow, pow_succ r m, pow_succ s m]; push_cast
  field_simp [hr, hs, hm1, hm0]

/-- Term-by-term derivative series of $f_{\lambda, z}(t)$:
$f_{\lambda, z}'(t) = \sum_{k=0}^{\infty} \phi_{k + 1, \lambda}(|z|^2) \frac{t^k}{k!}$ for
$|\lambda t| < 1$. -/
theorem hasSum_deriv_coherentDegExpFun {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun k : ℕ ↦ degenerateBellPoly lam (‖z‖ ^ 2) (k + 1) * (t ^ k / (k.factorial : ℝ)))
      (deriv (coherentDegExpFun lam z) t) := by
  obtain ⟨s, hts, hls⟩ := exists_radius_between_real ht
  have hs_pos : 0 < s := (abs_nonneg t).trans_lt hts
  let r : ℝ := (|t| + s) / 2
  have htr : |t| < r := by dsimp only [r]; linarith
  have hrs : r < s := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (abs_nonneg t).trans_lt htr
  let mu : ℝ := -|lam|
  have hmus : |mu * s| < 1 := by simpa [mu, abs_mul, abs_of_pos hs_pos] using hls
  obtain ⟨C, _, hC_bound⟩ := exists_abs_le_of_summable
    ((hasSum_coherentDegExpFun_degenerateBellPoly hmus z).summable)
  let g : ℕ → ℝ → ℝ := fun k y ↦ degenerateBellPoly lam (‖z‖ ^ 2) k * (y ^ k / (k.factorial : ℝ))
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    Nat.rec 0 (fun m _ ↦ degenerateBellPoly lam (‖z‖ ^ 2) (m + 1) * (y ^ m / (m.factorial : ℝ))) k
  let u : ℕ → ℝ := fun k ↦ (C / r) * (k : ℝ) * (r / s) ^ k
  have hu_sum : Summable u := by
    have hq : ‖r / s‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hs_pos), div_lt_one hs_pos]; exact hrs
    exact ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (C / r)).congr fun k ↦ by
      dsimp only [u]; ring
  have hgd : ∀ k : ℕ, ∀ y : ℝ, y ∈ Metric.ball (0 : ℝ) r → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero => simpa [g, g'] using hasDerivAt_const y (1 : ℝ)
    | succ m =>
      dsimp only [g, g']
      refine ((hasDerivAt_pow (m + 1) y).div_const ((m + 1).factorial : ℝ) |>.const_mul
        (degenerateBellPoly lam (‖z‖ ^ 2) (m + 1))).congr_deriv ?_
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ]; push_cast; field_simp [hm1, hm0]
  have hg'_bound : ∀ k : ℕ, ∀ y : ℝ, y ∈ Metric.ball (0 : ℝ) r → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hy_abs : |y| < r := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
    cases k with
    | zero => simp [g', u]
    | succ m =>
      dsimp only [g', u]
      let am := degenerateBellPoly mu (‖z‖ ^ 2) (m + 1)
      have hbell := abs_degenerateBellPoly_le_neg_abs lam (‖z‖ ^ 2) (sq_nonneg _) (m + 1)
      have ha_m1 : am * (s ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤ C := by
        have hnn : 0 ≤ am * (s ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
          mul_nonneg ((abs_nonneg _).trans hbell) (by positivity)
        have hb := hC_bound (m + 1); rwa [abs_of_nonneg hnn] at hb
      have hfac_abs : |(m.factorial : ℝ)| = (m.factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg m.factorial)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac_abs]
      calc |degenerateBellPoly lam (‖z‖ ^ 2) (m + 1)| * (|y| ^ m / (m.factorial : ℝ))
          ≤ am * (r ^ m / (m.factorial : ℝ)) := mul_le_mul hbell
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy_abs.le _)
              (Nat.cast_nonneg _)) (by positivity) ((abs_nonneg _).trans hbell)
        _ = (am * (s ^ (m + 1) / ((m + 1).factorial : ℝ))) *
              (((m + 1 : ℕ) : ℝ) / r) * (r / s) ^ (m + 1) :=
            bell_r_div_s_term_eq _ r s hr_pos.ne' hs_pos.ne' m
        _ ≤ C * (((m + 1 : ℕ) : ℝ) / r) * (r / s) ^ (m + 1) := by gcongr
        _ = (C / r) * ((m + 1 : ℕ) : ℝ) * (r / s) ^ (m + 1) := by ring
  have hg0 : Summable (fun k ↦ g k 0) := summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; simp [g, zero_pow hk]
  have ht_mem : t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using htr
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hgd hg'_bound (Metric.mem_ball_self hr_pos) hg0 ht_mem
  have hev_eq : (fun y ↦ ∑' k : ℕ, g k y) =ᶠ[𝓝 t] coherentDegExpFun lam z := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht_mem) fun y hy ↦ ?_
    have hy_abs : |y| < r := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
    have hly : |lam * y| < 1 := by
      rw [abs_mul]
      calc |lam| * |y| ≤ |lam| * s := mul_le_mul_of_nonneg_left (hy_abs.trans hrs).le (abs_nonneg _)
        _ < 1 := by rwa [abs_mul, abs_of_pos hs_pos] at hls
    exact (tsum_coherentDegExpFun_degenerateBellPoly hly z).symm
  have hderiv_f := htsum_deriv.congr_of_eventuallyEq hev_eq.symm
  rw [hderiv_f.deriv]
  simpa [Finset.sum_range_one, g'] using (hasSum_nat_add_iff' 1).mpr
    (Summable.of_norm_bounded hu_sum fun k ↦ hg'_bound k t ht_mem).hasSum

private def natGeOneEquiv : ℕ ≃ {k : ℕ // 1 ≤ k} where
  toFun m := ⟨m + 1, Nat.le_add_left 1 m⟩
  invFun k := (k : ℕ) - 1
  left_inv m := Nat.add_sub_cancel m 1
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

/-- Subtype-indexed derivative series
$f_{\lambda, z}'(t) = \sum_{k \ge 1} \frac{t^{k - 1}}{(k - 1)!} \phi_{k, \lambda}(|z|^2)$ for
$|\lambda t| < 1$. -/
theorem hasSum_subtype_ge_one_deriv_coherentDegExpFun {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun k : {k : ℕ // 1 ≤ k} ↦
        (t ^ ((k : ℕ) - 1) / (((k : ℕ) - 1).factorial : ℝ)) *
          degenerateBellPoly lam (‖z‖ ^ 2) (k : ℕ))
      (deriv (coherentDegExpFun lam z) t) := by
  rw [← natGeOneEquiv.hasSum_iff]
  exact (hasSum_deriv_coherentDegExpFun ht z).congr_fun fun m ↦ by simp [natGeOneEquiv, mul_comm]

private lemma abs_degenerateDescFactorial_one_sub_le (lam : ℝ) (m : ℕ) :
    |degenerateDescFactorial lam (1 - lam) m| ≤
      degenerateDescFactorial (-|lam|) (1 + |lam|) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
    have hfac : |(1 - lam) - (m : ℝ) * lam| ≤ (1 + |lam|) - (m : ℝ) * (-|lam|) := calc
      |(1 - lam) - (m : ℝ) * lam| = |1 + (-lam + -((m : ℝ) * lam))| := by ring_nf
      _ ≤ |(1 : ℝ)| + |-lam + -((m : ℝ) * lam)| := abs_add_le _ _
      _ ≤ 1 + (|-lam| + |-((m : ℝ) * lam)|) := by rw [abs_one]; gcongr; exact abs_add_le _ _
      _ = (1 + |lam|) - (m : ℝ) * (-|lam|) := by rw [abs_neg, abs_neg, abs_mul, hm_abs]; ring
    exact mul_le_mul ih hfac (abs_nonneg _) ((abs_nonneg _).trans ih)

/-- Cauchy-product derivative series
$f_{\lambda, z}'(t) = |z|^2 \sum_{k=0}^{\infty} \Bigl(\sum_{l=0}^{k} \binom{k}{l}
(1 - \lambda)_{k - l, \lambda}\, \phi_{l, \lambda}(|z|^2)\Bigr) \frac{t^k}{k!}$ for
$|\lambda t| < 1$. -/
theorem hasSum_deriv_coherentDegExpFun_cauchy {lam t : ℝ} (ht : |lam * t| < 1) (z : ℂ) :
    HasSum (fun k : ℕ ↦
        ‖z‖ ^ 2 *
          ((∑ l ∈ Finset.range (k + 1),
              (k.choose l : ℝ) * degenerateDescFactorial lam (1 - lam) (k - l) *
                degenerateBellPoly lam (‖z‖ ^ 2) l) *
            (t ^ k / (k.factorial : ℝ))))
      (deriv (coherentDegExpFun lam z) t) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  let mu : ℝ := -|lam|
  have hmu : |mu * (|t|)| < 1 := by simpa [mu, abs_mul] using ht
  let f : ℕ → ℝ := fun l ↦ degenerateBellPoly lam (‖z‖ ^ 2) l * (t ^ l / (l.factorial : ℝ))
  let g : ℕ → ℝ := fun m ↦ degenerateDescFactorial lam (1 - lam) m * (t ^ m / (m.factorial : ℝ))
  have hf_sum : Summable (fun l ↦ ‖f l‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      (hasSum_coherentDegExpFun_degenerateBellPoly hmu z).summable
    have hfac : |(l.factorial : ℝ)| = (l.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul_of_nonneg_right
      (abs_degenerateBellPoly_le_neg_abs lam (‖z‖ ^ 2) (sq_nonneg _) l) (by positivity)
  have hg_sum : Summable (fun m ↦ ‖g m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.hasSum_degenerateExp (x := 1 + |lam|) hmu).summable
    have hfac : |(m.factorial : ℝ)| = (m.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
    exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_one_sub_le lam m) (by positivity)
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm hf_sum hg_sum).mul_left (‖z‖ ^ 2)
  have hval : ‖z‖ ^ 2 * ((∑' l, f l) * (∑' m, g m)) = deriv (coherentDegExpFun lam z) t := by
    rw [(hasSum_coherentDegExpFun_degenerateBellPoly ht z).tsum_eq,
      (Real.hasSum_degenerateExp (x := 1 - lam) ht).tsum_eq, deriv_coherentDegExpFun hpos z]; ring
  rw [hval] at hcauchy
  refine hcauchy.congr_fun fun k ↦ ?_
  congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ Eq.symm ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hch : (k.choose l : ℝ) * (l.factorial : ℝ) * ((k - l).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
  have hch0 : (k.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlk).ne'
  have hpow : t ^ l * t ^ (k - l) = t ^ k := by rw [← pow_add, Nat.add_sub_of_le hlk]
  have hfac : (t ^ l / (l.factorial : ℝ)) * (t ^ (k - l) / ((k - l).factorial : ℝ)) =
      (k.choose l : ℝ) * (t ^ k / (k.factorial : ℝ)) := by
    rw [div_mul_div_comm, hpow, ← hch]; field_simp [hch0]
  dsimp only [f, g]; linear_combination
    degenerateBellPoly lam (‖z‖ ^ 2) l * degenerateDescFactorial lam (1 - lam) (k - l) * hfac

private lemma hasFPowerSeriesAt_ofScalars {a : ℕ → ℝ} {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ u : ℝ, ‖u‖ ≤ r → HasSum (fun n ↦ a n * u ^ n) (g u)) :
    HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  have hrad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa only [norm_zero] using
      (ha r (by simp [Real.norm_of_nonneg hr.le])).summable.tendsto_atTop_zero.norm.congr
        fun n ↦ by
          rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg hr.le]; rfl
  have hp := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hr) hrad)).mono
    (ENNReal.coe_pos.mpr hr) hrad
  refine (hp.congr fun u hu ↦ ?_).hasFPowerSeriesAt
  have hu' : ‖u‖ ≤ r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_coe_iff (norm_nonneg u)] at hu
    exact hu.le
  rw [← (ha u hu').tsum_eq, FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ FormalMultilinearSeries.ofScalars_apply_eq a u n

/-- Binomial recurrence for degenerate Bell polynomials evaluated at $|z|^2$:
$\phi_{k + 1, \lambda}(|z|^2) = |z|^2 \sum_{l=0}^{k} \binom{k}{l}
(1 - \lambda)_{k - l, \lambda}\, \phi_{l, \lambda}(|z|^2)$. -/
theorem degenerateBellPoly_norm_sq_succ (lam : ℝ) (z : ℂ) (k : ℕ) :
    degenerateBellPoly lam (‖z‖ ^ 2) (k + 1) =
      ‖z‖ ^ 2 *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : ℝ) * degenerateDescFactorial lam (1 - lam) (k - l) *
            degenerateBellPoly lam (‖z‖ ^ 2) l := by
  let R : ℝ := (1 + |lam|)⁻¹ / 2
  have hR : 0 < R := by positivity
  have hlt : ∀ u : ℝ, ‖u‖ ≤ R → |lam * u| < 1 := fun u hu ↦ by
    rw [abs_mul, ← Real.norm_eq_abs u]
    have hpos1 : 0 < 1 + |lam| := by positivity
    calc |lam| * ‖u‖ ≤ (1 + |lam|) * ((1 + |lam|)⁻¹ / 2) :=
        mul_le_mul (by linarith) hu (norm_nonneg _) hpos1.le
      _ = 1 / 2 := by rw [← mul_div_assoc, mul_inv_cancel₀ hpos1.ne']
      _ < 1 := by norm_num
  have hp := hasFPowerSeriesAt_ofScalars hR
    (a := fun j ↦ degenerateBellPoly lam (‖z‖ ^ 2) (j + 1) * (1 / (j.factorial : ℝ)))
    (g := fun u ↦ deriv (coherentDegExpFun lam z) u)
    fun u hu ↦ (hasSum_deriv_coherentDegExpFun (hlt u hu) z).congr_fun fun j ↦ by ring
  have hq := hasFPowerSeriesAt_ofScalars hR
    (a := fun j ↦ ‖z‖ ^ 2 *
      (∑ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * degenerateDescFactorial lam (1 - lam) (j - l) *
          degenerateBellPoly lam (‖z‖ ^ 2) l) * (1 / (j.factorial : ℝ)))
    (g := fun u ↦ deriv (coherentDegExpFun lam z) u)
    fun u hu ↦ (hasSum_deriv_coherentDegExpFun_cauchy (hlt u hu) z).congr_fun fun j ↦ by ring
  have hcoeff := congrArg (fun s ↦ s k (fun _ ↦ (1 : ℝ))) (hp.eq_formalMultilinearSeries hq)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hcoeff
  exact mul_right_cancel₀ (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hcoeff

/-- Binomial recurrence for degenerate Bell numbers
$\phi_{k + 1, \lambda} = \sum_{l=0}^{k} \binom{k}{l}
(1 - \lambda)_{k - l, \lambda}\, \phi_{l, \lambda}$, obtained by setting $|z| = 1$. -/
theorem degenerateBellPoly_norm_sq_succ_of_norm_eq_one (lam : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    degenerateBellNumber lam (k + 1) =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * degenerateDescFactorial lam (1 - lam) (k - l) *
          degenerateBellNumber lam l := by
  simpa [degenerateBellNumber_def, hz] using degenerateBellPoly_norm_sq_succ lam z k

/-- Binomial recurrence for degenerate Bell numbers
$\phi_{k + 1, \lambda} = \sum_{l=0}^{k} \binom{k}{l}
(1 - \lambda)_{k - l, \lambda}\, \phi_{l, \lambda}$, deduced at $z = 1$. -/
theorem degenerateBellNumber_succ_via_coherent (lam : ℝ) (k : ℕ) :
    degenerateBellNumber lam (k + 1) =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * degenerateDescFactorial lam (1 - lam) (k - l) *
          degenerateBellNumber lam l :=
  degenerateBellPoly_norm_sq_succ_of_norm_eq_one lam (z := 1) (by simp) k

end BellRecurrences

/-! ### Coherent-state occupation expansion and Dobiński-like formulas -/

section CoherentDobinski

/-- Double-sum occupation expansion of the coherent-state expectation:
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle =
e^{-|z|^2 / 2} e^{-|z|^2 / 2} \sum_{m, n = 0}^{\infty}
\frac{\overline{z}^m z^n}{\sqrt{m!}\sqrt{n!}} (n)_{k, \lambda} \langle m | n \rangle$. -/
theorem hasSum_prod_inner_coherentState_bosonDegPower (lam : ℝ) (k : ℕ) (z : ℂ) :
    HasSum (fun p : ℕ × ℕ ↦
        ((Real.exp (-(‖z‖ ^ 2) / 2) * Real.exp (-(‖z‖ ^ 2) / 2) : ℝ) : ℂ) *
          ((starRingEnd ℂ z ^ p.1 * z ^ p.2) /
            ((Real.sqrt (p.1.factorial : ℝ) : ℂ) * (Real.sqrt (p.2.factorial : ℝ) : ℂ))) *
          (degenerateDescFactorial lam (p.2 : ℝ) k : ℂ) *
          ⟪numberStateVec p.1, numberStateVec p.2⟫_ℂ)
      ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ := by
  let diag : ℕ → ℕ × ℕ := fun n ↦ (n, n)
  have hdiag : Function.Injective diag := fun _ _ h ↦ (Prod.mk.inj h).1
  refine (Function.Injective.hasSum_iff hdiag ?_).mp ?_
  · rintro ⟨m, n⟩ hmn
    have hne : m ≠ n := fun h ↦ hmn ⟨n, by simp [diag, h]⟩
    simp [inner_numberStateVec, hne]
  · refine (hasSum_inner_coherentState_bosonDegPower lam k z).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def, diag]
    have hexp : Real.exp (-(‖z‖ ^ 2) / 2) * Real.exp (-(‖z‖ ^ 2) / 2) =
        Real.exp (-(‖z‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hnum : starRingEnd ℂ z ^ n * z ^ n = (((‖z‖ ^ 2) ^ n : ℝ) : ℂ) := by
      rw [← mul_pow, conj_mul_self_eq_norm_sq'', ← Complex.ofReal_pow]
    have hden : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) =
        ((n.factorial : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hdesc : degenerateDescFactorial (lam : ℂ) ((n : ℝ) : ℂ) k =
        ((degenerateDescFactorial lam (n : ℝ) k : ℝ) : ℂ) := by
      simpa using ((algebraMap ℝ ℂ).map_degenerateDescFactorial lam (n : ℝ) k).symm
    rw [inner_numberStateVec]; simp only [↓reduceIte, mul_one]
    rw [hexp, hnum, hden, hdesc, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

private lemma summable_re_inner_coherentState_bosonDegPower (lam : ℝ) (k : ℕ) (z : ℂ) :
    Summable (fun n : ℕ ↦
      (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k) := by
  have hR := (Complex.reCLM.hasSum (hasSum_inner_coherentState_bosonDegPower lam k z)).summable
  refine (hR.mul_left (Real.exp (‖z‖ ^ 2))).congr fun n ↦ ?_
  rw [Complex.reCLM_apply, Complex.ofReal_re, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]

/-- Occupation-number series for the coherent-state expectation:
$\langle z | (a^\dagger a)_{k, \lambda} | z \rangle =
e^{-|z|^2} \sum_{n=0}^{\infty} \frac{|z|^{2n}}{n!} (n)_{k, \lambda}$ in $\mathbb{C}$. -/
theorem inner_coherentState_bosonDegPower_eq_tsum (lam : ℝ) (k : ℕ) (z : ℂ) :
    ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
      (Real.exp (-(‖z‖ ^ 2)) : ℂ) *
        ∑' n : ℕ, (((‖z‖ ^ 2) ^ n / (n.factorial : ℝ) *
          degenerateDescFactorial lam (n : ℝ) k : ℝ) : ℂ) := by
  rw [(hasSum_inner_coherentState_bosonDegPower lam k z).tsum_eq.symm,
    ← Complex.ofReal_tsum, ← Complex.ofReal_tsum]
  have hmul : ∀ n : ℕ,
      Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
          degenerateDescFactorial lam (n : ℝ) k =
        Real.exp (-(‖z‖ ^ 2)) * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ) *
          degenerateDescFactorial lam (n : ℝ) k) := fun _ ↦ by ring
  simp_rw [hmul]; rw [tsum_mul_left, Complex.ofReal_mul]

/-- Real-part occupation-number series $\mathrm{Re}\,\langle z | (a^\dagger a)_{k, \lambda} | z
\rangle = e^{-|z|^2} \sum_{n=0}^{\infty} \frac{|z|^{2n}}{n!} (n)_{k, \lambda}$. -/
theorem re_inner_coherentState_bosonDegPower_eq_tsum (lam : ℝ) (k : ℕ) (z : ℂ) :
    (⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ).re =
      Real.exp (-(‖z‖ ^ 2)) *
        ∑' n : ℕ, (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k := by
  have h := congrArg Complex.re (inner_coherentState_bosonDegPower_eq_tsum lam k z)
  rwa [← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re] at h

/-- Dobiński-like series for degenerate Bell polynomials evaluated at $|z|^2$:
$\phi_{k, \lambda}(|z|^2) =
e^{-|z|^2} \sum_{n=0}^{\infty} \frac{|z|^{2n}}{n!} (n)_{k, \lambda}$. -/
theorem degenerateBellPoly_norm_sq_eq_dobinski (lam : ℝ) (z : ℂ) (k : ℕ) :
    degenerateBellPoly lam (‖z‖ ^ 2) k =
      Real.exp (-(‖z‖ ^ 2)) *
        ∑' n : ℕ, (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k := by
  have h := (inner_coherentState_bosonDegPower_eq_degenerateBellPoly lam k z).symm.trans
    (inner_coherentState_bosonDegPower_eq_tsum lam k z)
  rw [← ofReal_degenerateBellPoly_norm_sq, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_inj.mp h

/-- Shifted Dobiński-like series for degenerate Bell polynomials at $|z|^2$ when $k \ge 1$:
$\phi_{k, \lambda}(|z|^2) =
e^{-|z|^2} \sum_{m=0}^{\infty} \frac{|z|^{2(m + 1)}}{m!} (m + 1 - \lambda)_{k - 1, \lambda}$. -/
theorem degenerateBellPoly_norm_sq_eq_dobinski_shift (lam : ℝ) (z : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    degenerateBellPoly lam (‖z‖ ^ 2) k =
      Real.exp (-(‖z‖ ^ 2)) *
        ∑' m : ℕ, (‖z‖ ^ 2) ^ (m + 1) / (m.factorial : ℝ) *
          degenerateDescFactorial lam ((m + 1 : ℝ) - lam) (k - 1) := by
  rw [degenerateBellPoly_norm_sq_eq_dobinski]; congr 1
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (summable_re_inner_coherentState_bosonDegPower lam k z).hasSum
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Finset.sum_range_one, Nat.cast_zero, degenerateDescFactorial_zero_arg_succ, mul_zero,
    sub_zero] at hshift
  rw [hshift.tsum_eq.symm]
  refine tsum_congr fun m ↦ ?_
  simp only [Nat.add_sub_cancel]
  rw [degenerateDescFactorial_succ_shift lam ((m + 1 : ℕ) : ℝ) (by omega), Nat.factorial_succ]
  push_cast; field_simp

/-- Subtype-indexed Dobiński-like series for degenerate Bell polynomials at $|z|^2$ when $k \ge 1$:
$\phi_{k, \lambda}(|z|^2) =
e^{-|z|^2} \sum_{n \ge 1} \frac{|z|^{2n}}{(n - 1)!} (n - \lambda)_{k - 1, \lambda}$. -/
theorem degenerateBellPoly_norm_sq_eq_dobinski_subtype_ge_one (lam : ℝ) (z : ℂ) {k : ℕ}
    (hk : 1 ≤ k) :
    degenerateBellPoly lam (‖z‖ ^ 2) k =
      Real.exp (-(‖z‖ ^ 2)) *
        ∑' n : {n : ℕ // 1 ≤ n},
          (‖z‖ ^ 2) ^ (n : ℕ) / (((n : ℕ) - 1).factorial : ℝ) *
            degenerateDescFactorial lam (((n : ℕ) : ℝ) - lam) (k - 1) := by
  rw [degenerateBellPoly_norm_sq_eq_dobinski_shift lam z hk, ← natGeOneEquiv.tsum_eq]
  congr 1; exact tsum_congr fun m ↦ by simp [natGeOneEquiv]

/-- Dobiński-like formula for degenerate Bell numbers
$\phi_{k, \lambda} = \frac{1}{e} \sum_{n=0}^{\infty} \frac{1}{n!} (n)_{k, \lambda}$. -/
theorem degenerateBellNumber_eq_dobinski_via_coherent (lam : ℝ) (k : ℕ) :
    degenerateBellNumber lam k =
      (1 / Real.exp 1) *
        ∑' n : ℕ, 1 / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k := by
  simpa [degenerateBellNumber_def, Real.exp_neg, one_div] using
    degenerateBellPoly_norm_sq_eq_dobinski lam (1 : ℂ) k

/-- Shifted Dobiński-like formula for degenerate Bell numbers when $k \ge 1$:
$\phi_{k, \lambda} =
\frac{1}{e} \sum_{m=0}^{\infty} \frac{1}{m!} (m + 1 - \lambda)_{k - 1, \lambda}$. -/
theorem degenerateBellNumber_eq_dobinski_shift_via_coherent (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    degenerateBellNumber lam k =
      (1 / Real.exp 1) *
        ∑' m : ℕ,
          1 / (m.factorial : ℝ) * degenerateDescFactorial lam ((m + 1 : ℝ) - lam) (k - 1) := by
  simpa [degenerateBellNumber_def, Real.exp_neg, one_div] using
    degenerateBellPoly_norm_sq_eq_dobinski_shift lam (1 : ℂ) hk

/-- Subtype-indexed Dobiński-like formula for degenerate Bell numbers when $k \ge 1$:
$\phi_{k, \lambda} =
\frac{1}{e} \sum_{n \ge 1} \frac{1}{(n - 1)!} (n - \lambda)_{k - 1, \lambda}$. -/
theorem degenerateBellNumber_eq_dobinski_subtype_ge_one_via_coherent (lam : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    degenerateBellNumber lam k =
      (1 / Real.exp 1) *
        ∑' n : {n : ℕ // 1 ≤ n},
          1 / (((n : ℕ) - 1).factorial : ℝ) *
            degenerateDescFactorial lam (((n : ℕ) : ℝ) - lam) (k - 1) := by
  simpa [degenerateBellNumber_def, Real.exp_neg, one_div] using
    degenerateBellPoly_norm_sq_eq_dobinski_subtype_ge_one lam (1 : ℂ) hk

end CoherentDobinski

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness instantiating $|1 + i\rangle$, $|3\rangle$,
$\lambda = 1/2$, $t = 1/2$, and $k = 2$ inside `bosonDomain`. -/
theorem exists_bosonNormalOrdering_intended_witness :
    ∃ (lam : ℝ) (z : ℂ) (t : ℝ) (k m : ℕ),
      lam = 1 / 2 ∧ z = 1 + Complex.I ∧ t = 1 / 2 ∧ k = 2 ∧ m = 3 ∧
        (coherentState z : BosonFockSpace) ∈ bosonDomain ∧
        coherentStateVec z ≠ numberStateVec 0 ∧
        bosonAnnihilate (coherentState z) = z • coherentState z ∧
        0 < 1 + lam * t ∧ |lam * t| < 1 ∧
        ⟪coherentStateVec z, (bosonDegPower lam k (coherentState z) : BosonFockSpace)⟫_ℂ =
          (5 : ℂ) ∧
        degenerateBellPoly lam (‖z‖ ^ 2) k = 5 ∧
        degenerateBellNumber lam k = 3 / 2 ∧
        coherentDegExpFun lam z t = Real.exp (9 / 8) ∧
        bosonDegPower lam k (numberState m) = (15 / 2 : ℂ) • numberState m := by
  refine ⟨1 / 2, 1 + Complex.I, 1 / 2, 2, 3, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hmem := coherentStateVec_mem_bosonDomain (1 + Complex.I)
  have hne : coherentStateVec (1 + Complex.I) ≠ numberStateVec 0 := by
    intro h; have h1 := congrArg (fun v : BosonFockSpace ↦ v 1) h
    simp only [coherentStateVec_apply, pow_one, Nat.factorial_one, Nat.cast_one, Real.sqrt_one,
      Complex.ofReal_one, div_one, numberStateVec_apply, one_ne_zero, ↓reduceIte, mul_eq_zero,
      Complex.ofReal_eq_zero] at h1
    rcases h1 with hexp | hz0
    · exact (Real.exp_pos _).ne' hexp
    · have hre := congrArg Complex.re hz0; norm_num at hre
  have hnorm_sq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hpos : 0 < 1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
  have hlt : |(1 / 2 : ℝ) * (1 / 2 : ℝ)| < 1 := by norm_num
  have hs20 : degenerateStirlingSecond (1 / 2 : ℝ) 2 0 = 0 := by simp
  have hs21 : degenerateStirlingSecond (1 / 2 : ℝ) 2 1 = 1 / 2 := by
    have h := degenerateStirlingSecond_succ_succ (1 / 2 : ℝ) 1 0; norm_num at h; exact h
  have hs22 := degenerateStirlingSecond_self (1 / 2 : ℝ) 2
  have hbell : degenerateBellPoly (1 / 2 : ℝ) (‖(1 : ℂ) + Complex.I‖ ^ 2) 2 = 5 := by
    rw [hnorm_sq, degenerateBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hs20, hs21, hs22]; norm_num
  have hbell_num : degenerateBellNumber (1 / 2 : ℝ) 2 = 3 / 2 := by
    rw [degenerateBellNumber_def, degenerateBellPoly_def, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hs20, hs21, hs22]; norm_num
  have hinner : ⟪coherentStateVec (1 + Complex.I),
      (bosonDegPower (1 / 2) 2 (coherentState (1 + Complex.I)) : BosonFockSpace)⟫_ℂ =
        (5 : ℂ) := by
    rw [inner_coherentState_bosonDegPower_eq_degenerateBellPoly,
      ← ofReal_degenerateBellPoly_norm_sq, hbell]; norm_num
  have hexp : coherentDegExpFun (1 / 2) (1 + Complex.I) (1 / 2) = Real.exp (9 / 8) := by
    rw [coherentDegExpFun_eq_exp_of_pos hpos, hnorm_sq,
      Real.degenerateExp_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)]; norm_num
  have hnum3 : bosonDegPower (1 / 2) 2 (numberState 3) = (15 / 2 : ℂ) • numberState 3 := by
    rw [bosonDegPower_numberState, degenerateDescFactorial_two]; norm_num
  exact ⟨hmem, hne, bosonAnnihilate_coherentState _, hpos, hlt, hinner, hbell, hbell_num,
    hexp, hnum3⟩

end NonVacuity

end Papers.arxiv_2204_02595
