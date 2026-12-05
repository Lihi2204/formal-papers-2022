module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13601.AlSalamChihara

/-!
# Generating Function of Symmetric Al--Salam--Chihara Polynomials

Formalization of the generating function identity (Eqs. (319) and (323)) of El Moize, Mouayn, and
Ahbli (`arXiv:2212.13601v1`):
$$\sum_{n=0}^\infty \frac{t^n}{\sqrt{x_n^{q,\alpha}!}} \varphi_n^{(q)}(x) =
\frac{1}{(t\sqrt{1-q}\,e^{i\theta}; q)_\infty}
{}_2\phi_1\left(\begin{matrix} \sqrt{\alpha}\,e^{i\theta}, -\sqrt{\alpha}\,e^{i\theta} \\
-\alpha \end{matrix} \;\middle|\; q; t\sqrt{1-q}\,e^{-i\theta}\right)$$
for $0 < q < 1$, $-1 < \alpha < q$, $\lVert t\sqrt{1-q} \rVert < 1$, and
$x = \frac{2}{\sqrt{1-q}}\cos\theta$.

## Main declarations

* `Papers.arxiv_2212_13601.hasSum_polyBasis_generating`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open Filter
open scoped BigOperators

section GeneratingFunction

private lemma exp_mul_I_add_exp_neg_mul_I' (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * (Real.cos θ : ℂ) := by
  rw [show -((θ : ℂ) * Complex.I) = (-θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

private noncomputable def ascGenCoeff (θ : ℝ) (a q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (Complex.exp (((n - k : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) / TauCeti.qPochhammer q q (n - k)) *
      ((TauCeti.qPochhammer (a * Complex.exp ((θ : ℂ) * Complex.I)) q k *
        TauCeti.qPochhammer (-a * Complex.exp ((θ : ℂ) * Complex.I)) q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (-(a ^ 2)) q k)) *
        Complex.exp (-((k : ℂ) * ((θ : ℂ) * Complex.I))))

private lemma hasSum_ascGenCoeff_prod {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (a : ℂ) (hab : ∀ k : ℕ, -(a ^ 2) * q ^ k ≠ 1) (θ : ℝ) :
    HasSum (fun n : ℕ ↦ ascGenCoeff θ a q n * t ^ n)
      ((TauCeti.qPochhammerInf (t * Complex.exp ((θ : ℂ) * Complex.I)) q)⁻¹ *
        QCalculus.phi21 (a * Complex.exp ((θ : ℂ) * Complex.I))
          (-a * Complex.exp ((θ : ℂ) * Complex.I)) (-(a ^ 2)) q
          (t * Complex.exp (-((θ : ℂ) * Complex.I)))) := by
  have hte1 : ‖t * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht
  have hte2 : ‖t * Complex.exp (-((θ : ℂ) * Complex.I))‖ < 1 := by
    have hnorm : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-θ)
    rw [norm_mul, hnorm, mul_one]; exact ht
  have hs1 : Summable fun m : ℕ ↦
      ‖(t * Complex.exp ((θ : ℂ) * Complex.I)) ^ m / TauCeti.qPochhammer q q m‖ := by
    refine (QCalculus.summable_norm_qBinomial_term (0 : ℂ) hq hte1).congr fun m ↦ ?_
    simp [div_eq_mul_inv, mul_comm]
  have hs2 : Summable fun k : ℕ ↦
      ‖QCalculus.basicHypergeomTerm
        ![a * Complex.exp ((θ : ℂ) * Complex.I), -a * Complex.exp ((θ : ℂ) * Complex.I)]
        ![-(a ^ 2)] q (t * Complex.exp (-((θ : ℂ) * Complex.I))) k‖ :=
    QCalculus.summable_norm_basicHypergeomTerm_of_eq_succ (r := 2) (s := 1) rfl _
      (b := ![-(a ^ 2)]) hq hte2 fun j k ↦ by fin_cases j; exact hab k
  have hprod := hasSum_sum_range_mul_of_summable_norm hs2 hs1
  rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hte1, ← QCalculus.basicHypergeom_def,
    ← QCalculus.phi21_def, one_div,
    mul_comm (QCalculus.phi21 _ _ _ _ _)] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [ascGenCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hexp, zpow_zero, mul_one]
  have htk : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [mul_pow t, mul_pow t, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, htk]
  simp only [neg_mul, mul_neg]
  ring

private lemma powerSeries_coeff_eq_zero {d : ℕ → ℂ}
    (hd_sum : ∀ {t : ℂ}, ‖t‖ < 1 → Summable fun k : ℕ ↦ d k * t ^ k)
    (hd_zero : ∀ {t : ℂ}, ‖t‖ < 1 → ∑' k : ℕ, d k * t ^ k = 0) (k : ℕ) : d k = 0 := by
  have hfrom : ∀ m : ℕ, (∀ j < m, d j = 0) → d m = 0 := by
    intro m hprev
    by_contra hdm
    have hs_half : Summable fun r : ℕ ↦ d (m + 1 + r) * ((1 / 2 : ℂ)) ^ r := by
      have hs := hd_sum (t := (1 / 2 : ℂ)) (by norm_num)
      have hshift := (summable_nat_add_iff (m + 1)).mpr hs
      refine (hshift.mul_right ((2 : ℂ) ^ (m + 1))).congr fun r ↦ ?_
      rw [pow_add, Nat.add_comm r (m + 1)]
      calc d (m + 1 + r) * ((1 / 2 : ℂ) ^ r * (1 / 2 : ℂ) ^ (m + 1)) * (2 : ℂ) ^ (m + 1)
          = d (m + 1 + r) * (1 / 2 : ℂ) ^ r * (((1 / 2 : ℂ) * 2) ^ (m + 1)) := by
            rw [mul_pow]; ring
        _ = d (m + 1 + r) * (1 / 2 : ℂ) ^ r := by norm_num
    obtain ⟨B, hB⟩ := hs_half.tendsto_atTop_zero.norm.bddAbove_range
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB ⟨0, rfl⟩)
    let r : ℝ := min (1 / 4) (‖d m‖ / (2 * (B + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (norm_pos_iff.mpr hdm) (by positivity))
    have hr_le_quarter : r ≤ 1 / 4 := min_le_left _ _
    have hr_lt : r < 1 := hr_le_quarter.trans_lt (by norm_num)
    have hrc_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hz0 := hd_zero hrc_norm
    have hsplit := (hd_sum hrc_norm).sum_add_tsum_nat_add (m + 1)
    rw [hz0, Finset.sum_range_succ] at hsplit
    have hprev_sum : ∑ j ∈ Finset.range m, d j * (r : ℂ) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hprev j (Finset.mem_range.mp hj), zero_mul]
    rw [hprev_sum, zero_add] at hsplit
    simp_rw [Nat.add_comm _ (m + 1)] at hsplit
    have hgeom_sum : HasSum (fun n : ℕ ↦ (B * r ^ (m + 1)) * (1 / 2 : ℝ) ^ n)
        ((B * r ^ (m + 1)) * 2) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (B * r ^ (m + 1))
      convert hg using 1; norm_num
    have hterm_le : ∀ n : ℕ,
        ‖d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ ≤ (B * r ^ (m + 1)) * (1 / 2 : ℝ) ^ n := by
      intro n
      have hBm : ‖d (m + 1 + n)‖ * (1 / 2 : ℝ) ^ n ≤ B := by
        simpa [norm_mul, norm_pow] using hB ⟨n, rfl⟩
      have hr_split : r ^ n = (1 / 2 : ℝ) ^ n * (2 * r) ^ n := by
        rw [← mul_pow]; congr 1; ring
      have h2r : (2 * r) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, pow_add,
        hr_split]
      calc ‖d (m + 1 + n)‖ * (r ^ (m + 1) * ((1 / 2 : ℝ) ^ n * (2 * r) ^ n))
          = r ^ (m + 1) * (‖d (m + 1 + n)‖ * (1 / 2 : ℝ) ^ n) * (2 * r) ^ n := by ring
        _ ≤ r ^ (m + 1) * B * (1 / 2 : ℝ) ^ n := by gcongr
        _ = (B * r ^ (m + 1)) * (1 / 2 : ℝ) ^ n := by ring
    have hs_tail : Summable fun n : ℕ ↦ ‖d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom_sum.summable
    have htail_bound : ‖∑' n : ℕ, d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ ≤
        (B * r ^ (m + 1)) * 2 :=
      (norm_tsum_le_tsum_norm hs_tail).trans
        (hgeom_sum.tsum_eq ▸ hs_tail.tsum_le_tsum hterm_le hgeom_sum.summable)
    have heq_norm : ‖d m * (r : ℂ) ^ m‖ =
        ‖∑' n : ℕ, d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)‖ := by
      have heq_neg : d m * (r : ℂ) ^ m =
          -(∑' n : ℕ, d (m + 1 + n) * (r : ℂ) ^ (m + 1 + n)) :=
        eq_neg_of_add_eq_zero_left hsplit
      rw [heq_neg, norm_neg]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at heq_norm
    have hlt_strict : (B * r ^ (m + 1)) * 2 < ‖d m‖ * r ^ m := by
      have hr_bound : r ≤ ‖d m‖ / (2 * (B + 1)) := min_le_right _ _
      have hr_mul : r * (2 * (B + 1)) ≤ ‖d m‖ := (le_div_iff₀ (by positivity)).mp hr_bound
      have hrm : 0 < r ^ m := pow_pos hr_pos m
      rw [pow_succ]
      nlinarith
    linarith
  exact Nat.strongRecOn k hfrom

private lemma ascGenCoeff_qDiff {q α : ℝ} (h : IsValidParam q α)
    {a : ℂ} (ha2 : a ^ 2 = (α : ℂ)) (θ : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    (1 - 2 * (Real.cos θ : ℂ) * t + t ^ 2) * (∑' m : ℕ, ascGenCoeff θ a q m * t ^ m) =
      (1 - a ^ 2 * (q : ℂ)⁻¹) * (∑' m : ℕ, ascGenCoeff θ a q m * ((q : ℂ) * t) ^ m) +
        a ^ 2 * (q : ℂ)⁻¹ * (∑' m : ℕ, ascGenCoeff θ a q m * ((q : ℂ) ^ 2 * t) ^ m) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_ne_zero
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using h.norm_q_lt_one
  have hq_ne : ∀ m : ℕ, 1 - (q : ℂ) ^ (m + 1) ≠ 0 := by
    intro m hm
    have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ h.q_pos.le h.q_lt_one (Nat.succ_ne_zero m)
    have hr : (1 - q ^ (m + 1) : ℝ) = 0 := by exact_mod_cast hm
    linarith
  have hab_ne : ∀ m : ℕ, 1 + a ^ 2 * (q : ℂ) ^ m ≠ 0 := by
    intro m hm; rw [ha2] at hm
    have hr : 1 + α * q ^ m = 0 := by exact_mod_cast hm
    linarith [h.one_add_alpha_mul_pow_pos m]
  have hab_cond : ∀ k : ℕ, -(a ^ 2) * (q : ℂ) ^ k ≠ 1 := by
    intro k hk; apply hab_ne k; linear_combination -hk
  have hpoch : ∀ m : ℕ, TauCeti.qPochhammer (-(a ^ 2)) q m ≠ 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ]
      exact mul_ne_zero ih (by simpa [sub_neg_eq_add] using hab_ne m)
  let e1 : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let e2 : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have he12 : e1 * e2 = 1 := by
    dsimp only [e1, e2]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he_sum : e1 + e2 = 2 * (Real.cos θ : ℂ) := exp_mul_I_add_exp_neg_mul_I' θ
  have he1_norm : ‖e1‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he2_norm : ‖e2‖ = 1 := by
    simpa [e2] using Complex.norm_exp_ofReal_mul_I (-θ)
  let hcoeff : ℕ → ℂ := fun k ↦
    TauCeti.qPochhammer (a * e1) q k * TauCeti.qPochhammer (-a * e1) q k /
      (TauCeti.qPochhammer (q : ℂ) q k * TauCeti.qPochhammer (-(a ^ 2)) q k)
  let H : ℂ → ℂ := fun x ↦ ∑' k : ℕ, hcoeff k * x ^ k
  have hh_step : ∀ k : ℕ,
      (1 - (q : ℂ) ^ (k + 1)) * (1 + a ^ 2 * (q : ℂ) ^ k) * hcoeff (k + 1) =
        (1 - a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k)) * hcoeff k := by
    intro k
    dsimp only [hcoeff]
    rw [TauCeti.qPochhammer_succ (a * e1), TauCeti.qPochhammer_succ (-a * e1),
      TauCeti.qPochhammer_succ (q : ℂ), TauCeti.qPochhammer_succ (-(a ^ 2)), ← pow_succ' (q : ℂ) k]
    have hqqk : TauCeti.qPochhammer (q : ℂ) q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm k
    have h1 : 1 - (q : ℂ) ^ (k + 1) ≠ 0 := hq_ne k
    have h2 : 1 - -(a ^ 2) * (q : ℂ) ^ k ≠ 0 := by simpa [sub_neg_eq_add] using hab_ne k
    field_simp [hqqk, hpoch k, h1, h2, hab_ne k]
    rw [two_mul, pow_add (q : ℂ) k k]
    ring
  have hH_summable : ∀ {x : ℂ}, ‖x‖ < 1 → Summable fun k : ℕ ↦ hcoeff k * x ^ k := by
    intro x hx
    refine (QCalculus.summable_norm_basicHypergeomTerm_of_eq_succ (r := 2) (s := 1) rfl
      ![a * e1, -a * e1] (b := ![-(a ^ 2)]) hq_norm hx
      (fun j k ↦ by fin_cases j; exact hab_cond k)).of_norm.congr fun k ↦ ?_
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
    have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hexp, zpow_zero, mul_one, hcoeff]
  have hH_eq : ∀ {x : ℂ}, ‖x‖ < 1 →
      (1 - x) * H x =
        (1 - a ^ 2 * (q : ℂ)⁻¹) * H (q * x) +
          a ^ 2 * (q : ℂ)⁻¹ * (1 - (q : ℂ) * e1 ^ 2 * x) * H (q ^ 2 * x) := by
    intro x hx
    have hqx : ‖(q : ℂ) * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg x) hq_norm.le).trans_lt hx
    have hq2x : ‖(q : ℂ) ^ 2 * x‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg x)
        (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt hx
    have hs0 := hH_summable hx
    have hs1 := hH_summable hqx
    have hs2 := hH_summable hq2x
    have hL : (1 - x) * H x = 1 + ∑' k : ℕ, (hcoeff (k + 1) - hcoeff k) * x ^ (k + 1) := by
      have hsx : Summable fun k : ℕ ↦ hcoeff k * x ^ (k + 1) :=
        (hs0.mul_right x).congr fun k ↦ by rw [pow_succ]; ring
      calc (1 - x) * H x = H x - x * H x := by ring
        _ = (hcoeff 0 * x ^ 0 + ∑' k : ℕ, hcoeff (k + 1) * x ^ (k + 1)) -
              ∑' k : ℕ, hcoeff k * x ^ (k + 1) := by
            dsimp only [H]
            rw [← tsum_mul_left, hs0.tsum_eq_zero_add]
            congr 1
            exact tsum_congr fun k ↦ by rw [pow_succ]; ring
        _ = 1 + ∑' k : ℕ, (hcoeff (k + 1) - hcoeff k) * x ^ (k + 1) := by
            rw [add_sub_assoc, ← ((summable_nat_add_iff 1).mpr hs0).tsum_sub hsx]
            simp only [hcoeff, TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]
            congr 1; exact tsum_congr fun k ↦ by ring
    have hR : (1 - a ^ 2 * (q : ℂ)⁻¹) * H (q * x) +
          a ^ 2 * (q : ℂ)⁻¹ * (1 - (q : ℂ) * e1 ^ 2 * x) * H (q ^ 2 * x) =
        1 + ∑' k : ℕ,
          ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ (k + 1) * hcoeff (k + 1) +
           a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (k + 1)) * hcoeff (k + 1) -
           a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k) * hcoeff k) * x ^ (k + 1) := by
      have h1 : (1 - a ^ 2 * (q : ℂ)⁻¹) * H (q * x) =
          (1 - a ^ 2 * (q : ℂ)⁻¹) +
          ∑' k : ℕ,
            ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ (k + 1) * hcoeff (k + 1)) * x ^ (k + 1) := by
        dsimp only [H]
        rw [hs1.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
        simp only [hcoeff, TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]
        congr 1; exact tsum_congr fun k ↦ by rw [mul_pow]; ring
      have h2b' : Summable fun k : ℕ ↦
          ((q : ℂ) * e1 ^ 2 * x) * (hcoeff k * ((q : ℂ) ^ 2 * x) ^ k) :=
        hs2.mul_left _
      have hsub : H (q ^ 2 * x) - (q : ℂ) * e1 ^ 2 * x * H (q ^ 2 * x) =
          1 + ∑' k : ℕ, (hcoeff (k + 1) * (q : ℂ) ^ (2 * (k + 1)) -
            hcoeff k * (q : ℂ) ^ (2 * k) * (q : ℂ) * e1 ^ 2) * x ^ (k + 1) := by
        calc H (q ^ 2 * x) - (q : ℂ) * e1 ^ 2 * x * H (q ^ 2 * x)
            = (hcoeff 0 * ((q : ℂ) ^ 2 * x) ^ 0 +
                ∑' k : ℕ, hcoeff (k + 1) * ((q : ℂ) ^ 2 * x) ^ (k + 1)) -
              ∑' k : ℕ, ((q : ℂ) * e1 ^ 2 * x) *
                (hcoeff k * ((q : ℂ) ^ 2 * x) ^ k) := by
              dsimp only [H]
              rw [← tsum_mul_left, hs2.tsum_eq_zero_add]
          _ = 1 + ∑' k : ℕ, (hcoeff (k + 1) * (q : ℂ) ^ (2 * (k + 1)) -
                hcoeff k * (q : ℂ) ^ (2 * k) * (q : ℂ) * e1 ^ 2) * x ^ (k + 1) := by
              rw [add_sub_assoc, ← ((summable_nat_add_iff 1).mpr hs2).tsum_sub h2b']
              simp only [hcoeff, TauCeti.qPochhammer_zero, mul_one, div_one, pow_zero]
              congr 1
              exact tsum_congr fun k ↦ by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_succ x k]; ring
      have h2 : a ^ 2 * (q : ℂ)⁻¹ * (1 - (q : ℂ) * e1 ^ 2 * x) * H (q ^ 2 * x) =
          a ^ 2 * (q : ℂ)⁻¹ +
          ∑' k : ℕ, (a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (k + 1)) * hcoeff (k + 1) -
            a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k) * hcoeff k) * x ^ (k + 1) := by
        calc a ^ 2 * (q : ℂ)⁻¹ * (1 - (q : ℂ) * e1 ^ 2 * x) * H (q ^ 2 * x)
            = (a ^ 2 * (q : ℂ)⁻¹) *
                (H (q ^ 2 * x) - (q : ℂ) * e1 ^ 2 * x * H (q ^ 2 * x)) := by ring
          _ = (a ^ 2 * (q : ℂ)⁻¹) * (1 + ∑' k : ℕ, (hcoeff (k + 1) * (q : ℂ) ^ (2 * (k + 1)) -
                hcoeff k * (q : ℂ) ^ (2 * k) * (q : ℂ) * e1 ^ 2) * x ^ (k + 1)) := by rw [hsub]
          _ = a ^ 2 * (q : ℂ)⁻¹ + ∑' k : ℕ, (a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (k + 1)) *
                hcoeff (k + 1) - a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k) * hcoeff k) * x ^ (k + 1) := by
              rw [mul_add, mul_one, ← tsum_mul_left]
              congr 1
              refine tsum_congr fun k ↦ ?_
              field_simp [hq0]
      rw [h1, h2]
      have hs1' : Summable fun k : ℕ ↦
          ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ (k + 1) * hcoeff (k + 1)) * x ^ (k + 1) := by
        refine (((summable_nat_add_iff 1).mpr hs1).mul_left
          (1 - a ^ 2 * (q : ℂ)⁻¹)).congr fun k ↦ ?_
        rw [mul_pow]; ring
      have hs2' : Summable fun k : ℕ ↦
          (a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (k + 1)) * hcoeff (k + 1) -
            a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k) * hcoeff k) * x ^ (k + 1) := by
        have ha' : Summable fun k : ℕ ↦
            (a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (k + 1)) * hcoeff (k + 1)) * x ^ (k + 1) := by
          refine ((summable_nat_add_iff 1).mpr hs2).mul_left (a ^ 2 * (q : ℂ)⁻¹) |>.congr fun k ↦ ?_
          rw [mul_pow, ← pow_mul]; ring
        have hb' : Summable fun k : ℕ ↦
            (a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k) * hcoeff k) * x ^ (k + 1) := by
          refine (hs2.mul_left (a ^ 2 * e1 ^ 2 * x)).congr fun k ↦ ?_
          rw [mul_pow, ← pow_mul, pow_succ x k]; ring
        exact (ha'.sub hb').congr fun k ↦ by ring
      have hinit : (1 - a ^ 2 * (q : ℂ)⁻¹) + a ^ 2 * (q : ℂ)⁻¹ = 1 := by ring
      rw [add_add_add_comm, hinit, ← hs1'.tsum_add hs2']
      congr 1; exact tsum_congr fun k ↦ by ring
    rw [hL, hR]
    congr 1
    refine tsum_congr fun k ↦ ?_
    congr 1
    have hs := hh_step k
    rw [pow_succ' (q : ℂ) k, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      pow_succ (q : ℂ) (2 * k + 1), pow_succ (q : ℂ) (2 * k)]
    have halg : (hcoeff (k + 1) - hcoeff k) -
          ((1 - a ^ 2 * (q : ℂ)⁻¹) * ((q : ℂ) * (q : ℂ) ^ k) * hcoeff (k + 1) +
           a ^ 2 * (q : ℂ)⁻¹ * ((q : ℂ) ^ (2 * k) * (q : ℂ) * (q : ℂ)) * hcoeff (k + 1) -
           a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k) * hcoeff k) =
        ((1 - (q : ℂ) * (q : ℂ) ^ k) * (1 + a ^ 2 * (q : ℂ) ^ k) * hcoeff (k + 1) -
          (1 - a ^ 2 * e1 ^ 2 * (q : ℂ) ^ (2 * k)) * hcoeff k) := by
      field_simp [hq0]; ring
    rw [pow_succ' (q : ℂ) k] at hs
    linear_combination halg + hs
  have hG_eq : ∀ {s : ℂ}, ‖s‖ < 1 →
      (∑' m : ℕ, ascGenCoeff θ a q m * s ^ m) =
        (TauCeti.qPochhammerInf (s * e1) q)⁻¹ * H (s * e2) := by
    intro s hs
    have hprod := hasSum_ascGenCoeff_prod hq_norm hs a hab_cond θ
    rw [hprod.tsum_eq, QCalculus.phi21_eq_tsum]
  have hqt : ‖(q : ℂ) * t‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) hq_norm.le).trans_lt ht
  have hq2t : ‖(q : ℂ) ^ 2 * t‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg t)
      (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt ht
  have hte2 : ‖t * e2‖ < 1 := by rw [norm_mul, he2_norm, mul_one]; exact ht
  rw [hG_eq ht, hG_eq hqt, hG_eq hq2t]
  have hpoch1 : TauCeti.qPochhammerInf (t * e1) q =
      (1 - t * e1) * TauCeti.qPochhammerInf (((q : ℂ) * t) * e1) q := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq_norm (t * e1)
    rw [show t * e1 * q = ((q : ℂ) * t) * e1 by ring] at hs
    exact hs
  have hpoch2 : TauCeti.qPochhammerInf (((q : ℂ) * t) * e1) q =
      (1 - ((q : ℂ) * t) * e1) * TauCeti.qPochhammerInf (((q : ℂ) ^ 2 * t) * e1) q := by
    have hs := TauCeti.qPochhammerInf_eq_mul_shift hq_norm (((q : ℂ) * t) * e1)
    rw [show ((q : ℂ) * t) * e1 * q = ((q : ℂ) ^ 2 * t) * e1 by ring] at hs
    exact hs
  have hinf_ne : TauCeti.qPochhammerInf (((q : ℂ) ^ 2 * t) * e1) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm ?_
    rw [norm_mul, he1_norm, mul_one]; exact hq2t
  have h1te1 : 1 - t * e1 ≠ 0 := by
    intro h0
    have : ‖t * e1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, he1_norm, mul_one] at this
    linarith
  have h1qte1 : 1 - ((q : ℂ) * t) * e1 ≠ 0 := by
    intro h0
    have : ‖((q : ℂ) * t) * e1‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, he1_norm, mul_one] at this
    linarith
  have hquad : 1 - 2 * (Real.cos θ : ℂ) * t + t ^ 2 = (1 - t * e1) * (1 - t * e2) := by
    rw [← he_sum]
    calc 1 - (e1 + e2) * t + t ^ 2
          = 1 - t * e1 - t * e2 + t ^ 2 * (e1 * e2) := by rw [he12]; ring
      _ = (1 - t * e1) * (1 - t * e2) := by ring
  rw [hquad, hpoch1, hpoch2]
  have hHe := hH_eq hte2
  rw [show (q : ℂ) * (t * e2) = ((q : ℂ) * t) * e2 by ring,
    show (q : ℂ) ^ 2 * (t * e2) = ((q : ℂ) ^ 2 * t) * e2 by ring,
    show (q : ℂ) * e1 ^ 2 * (t * e2) = ((q : ℂ) * t) * e1 * (e1 * e2) by ring, he12, mul_one] at hHe
  let P2 := TauCeti.qPochhammerInf (((q : ℂ) ^ 2 * t) * e1) q
  have hscale : (1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1te1 h1qte1) hinf_ne
  apply mul_right_cancel₀ hscale
  have hc1 : ((1 - t * e1) * ((1 - ((q : ℂ) * t) * e1) * P2))⁻¹ *
      ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2) = 1 := by
    rw [mul_assoc (1 - t * e1)]
    exact inv_mul_cancel₀ (mul_ne_zero h1te1 (mul_ne_zero h1qte1 hinf_ne))
  have hc2 : (((1 - ((q : ℂ) * t) * e1) * P2)⁻¹ * H (((q : ℂ) * t) * e2)) *
      ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2) =
      (1 - t * e1) * H (((q : ℂ) * t) * e2) := by
    calc (((1 - ((q : ℂ) * t) * e1) * P2)⁻¹ * H (((q : ℂ) * t) * e2)) *
          ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2)
        = (((1 - ((q : ℂ) * t) * e1) * P2)⁻¹ * ((1 - ((q : ℂ) * t) * e1) * P2)) *
            ((1 - t * e1) * H (((q : ℂ) * t) * e2)) := by ring
      _ = (1 - t * e1) * H (((q : ℂ) * t) * e2) := by
          rw [inv_mul_cancel₀ (mul_ne_zero h1qte1 hinf_ne), one_mul]
  have hc3 : (P2⁻¹ * H (((q : ℂ) ^ 2 * t) * e2)) *
      ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2) =
      (1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * H (((q : ℂ) ^ 2 * t) * e2) := by
    calc (P2⁻¹ * H (((q : ℂ) ^ 2 * t) * e2)) *
          ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2)
        = (P2⁻¹ * P2) * ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) *
            H (((q : ℂ) ^ 2 * t) * e2)) := by ring
      _ = (1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * H (((q : ℂ) ^ 2 * t) * e2) := by
          rw [inv_mul_cancel₀ hinf_ne, one_mul]
  calc ((1 - t * e1) * (1 - t * e2) *
          (((1 - t * e1) * ((1 - ((q : ℂ) * t) * e1) * P2))⁻¹ * H (t * e2))) *
        ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2)
      = (1 - t * e1) * (((1 - t * e1) * ((1 - ((q : ℂ) * t) * e1) * P2))⁻¹ *
          ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2)) * ((1 - t * e2) * H (t * e2)) := by
        ring
    _ = (1 - t * e1) * ((1 - a ^ 2 * (q : ℂ)⁻¹) * H (((q : ℂ) * t) * e2) +
          a ^ 2 * (q : ℂ)⁻¹ * (1 - ((q : ℂ) * t) * e1) * H (((q : ℂ) ^ 2 * t) * e2)) := by
        rw [hc1, mul_one, hHe]
    _ = (1 - a ^ 2 * (q : ℂ)⁻¹) *
          ((((1 - ((q : ℂ) * t) * e1) * P2)⁻¹ * H (((q : ℂ) * t) * e2)) *
            ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2)) +
        a ^ 2 * (q : ℂ)⁻¹ *
          ((P2⁻¹ * H (((q : ℂ) ^ 2 * t) * e2)) *
            ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2)) := by
        rw [hc2, hc3]; ring
    _ = ((1 - a ^ 2 * (q : ℂ)⁻¹) * (((1 - ((q : ℂ) * t) * e1) * P2)⁻¹ * H (((q : ℂ) * t) * e2)) +
          a ^ 2 * (q : ℂ)⁻¹ * (P2⁻¹ * H (((q : ℂ) ^ 2 * t) * e2))) *
        ((1 - t * e1) * (1 - ((q : ℂ) * t) * e1) * P2) := by ring

private lemma ascGenCoeff_rec {q α : ℝ} (h : IsValidParam q α)
    {a : ℂ} (ha2 : a ^ 2 = (α : ℂ)) (θ : ℝ) (m : ℕ) :
    (1 - (q : ℂ) ^ (m + 2)) * (1 + a ^ 2 * (q : ℂ) ^ (m + 1)) * ascGenCoeff θ a q (m + 2) =
      2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (m + 1) - ascGenCoeff θ a q m := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.q_ne_zero
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using h.norm_q_lt_one
  have hab_cond : ∀ k : ℕ, -(a ^ 2) * (q : ℂ) ^ k ≠ 1 := by
    intro k hk; rw [ha2] at hk
    have hr : -α * q ^ k = 1 := by exact_mod_cast hk
    linarith [h.one_add_alpha_mul_pow_pos k]
  have hG_summable : ∀ {t : ℂ}, ‖t‖ < 1 → Summable fun k : ℕ ↦ ascGenCoeff θ a q k * t ^ k :=
    fun ht ↦ (hasSum_ascGenCoeff_prod hq_norm ht a hab_cond θ).summable
  let d : ℕ → ℂ := fun k ↦
    (match k with
      | 0 => ascGenCoeff θ a q 0
      | 1 => ascGenCoeff θ a q 1 - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q 0
      | n + 2 => ascGenCoeff θ a q (n + 2) - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (n + 1) +
          ascGenCoeff θ a q n) -
    ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ k + a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * k)) *
      ascGenCoeff θ a q k
  have hd_sum : ∀ {t : ℂ}, ‖t‖ < 1 → Summable fun k : ℕ ↦ d k * t ^ k := by
    intro t ht
    have hqt : ‖(q : ℂ) * t‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) hq_norm.le).trans_lt ht
    have hq2t : ‖(q : ℂ) ^ 2 * t‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg t)
        (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt ht
    have hs0 := hG_summable ht
    have hs1 : Summable fun k : ℕ ↦ ascGenCoeff θ a q (k + 1) * t ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hs0
    have hs2 : Summable fun k : ℕ ↦ ascGenCoeff θ a q (k + 2) * t ^ (k + 2) :=
      (summable_nat_add_iff 2).mpr hs0
    have htail : Summable fun k : ℕ ↦ d (k + 2) * t ^ (k + 2) := by
      have hB : Summable fun k : ℕ ↦
          (2 * (Real.cos θ : ℂ)) * (ascGenCoeff θ a q (k + 1) * t ^ (k + 1)) * t :=
        (hs1.mul_left _).mul_right _
      have hC : Summable fun k : ℕ ↦ (ascGenCoeff θ a q k * t ^ k) * t ^ 2 :=
        hs0.mul_right _
      have hD : Summable fun k : ℕ ↦
          (1 - a ^ 2 * (q : ℂ)⁻¹) * (ascGenCoeff θ a q (k + 2) * ((q : ℂ) * t) ^ (k + 2)) :=
        ((summable_nat_add_iff 2).mpr (hG_summable hqt)).mul_left _
      have hE : Summable fun k : ℕ ↦
          (a ^ 2 * (q : ℂ)⁻¹) * (ascGenCoeff θ a q (k + 2) * ((q : ℂ) ^ 2 * t) ^ (k + 2)) :=
        ((summable_nat_add_iff 2).mpr (hG_summable hq2t)).mul_left _
      exact (((hs2.sub hB).add hC).sub (hD.add hE)).congr fun k ↦ by
        dsimp only [d]
        rw [mul_pow, mul_pow, ← pow_mul, show k + 2 = (k + 1) + 1 by omega,
          pow_succ t (k + 1), pow_succ t k]
        ring
    exact (summable_nat_add_iff 2).mp htail
  have hd_tsum_zero : ∀ {t : ℂ}, ‖t‖ < 1 → ∑' k : ℕ, d k * t ^ k = 0 := by
    intro t ht
    have hqt : ‖(q : ℂ) * t‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) hq_norm.le).trans_lt ht
    have hq2t : ‖(q : ℂ) ^ 2 * t‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg t)
        (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt ht
    have hs0 := hG_summable ht
    have hG1' : Summable fun k : ℕ ↦ ascGenCoeff θ a q (k + 1) * t ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr hs0
    have hG2' : Summable fun k : ℕ ↦ ascGenCoeff θ a q (k + 2) * t ^ (k + 2) :=
      (summable_nat_add_iff 2).mpr hs0
    have h2a : Summable fun k : ℕ ↦
        2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (k + 1) * t ^ (k + 2) :=
      (hG1'.mul_left (2 * (Real.cos θ : ℂ) * t)).congr fun k ↦ by
        rw [pow_succ t (k + 1)]; ring
    have h2b : Summable fun k : ℕ ↦ ascGenCoeff θ a q k * t ^ (k + 2) :=
      (hs0.mul_left (t ^ 2)).congr fun k ↦ by rw [pow_add t k 2]; ring
    have hL : (1 - 2 * (Real.cos θ : ℂ) * t + t ^ 2) * (∑' k : ℕ, ascGenCoeff θ a q k * t ^ k) =
        (ascGenCoeff θ a q 0 * t ^ 0 +
          (ascGenCoeff θ a q 1 - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q 0) * t ^ 1) +
        ∑' k : ℕ, (ascGenCoeff θ a q (k + 2) - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (k + 1) +
          ascGenCoeff θ a q k) * t ^ (k + 2) := by
      have ha' : (∑' k : ℕ, (2 * (Real.cos θ : ℂ) * t) *
          (ascGenCoeff θ a q (k + 1) * t ^ (k + 1))) =
          ∑' k : ℕ, 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (k + 1) * t ^ (k + 2) :=
        tsum_congr fun k ↦ by rw [pow_succ t (k + 1)]; ring
      have hb' : (∑' k : ℕ, t ^ 2 * (ascGenCoeff θ a q k * t ^ k)) =
          ∑' k : ℕ, ascGenCoeff θ a q k * t ^ (k + 2) :=
        tsum_congr fun k ↦ by rw [pow_add t k 2]; ring
      calc (1 - 2 * (Real.cos θ : ℂ) * t + t ^ 2) * (∑' k : ℕ, ascGenCoeff θ a q k * t ^ k)
          = (∑' k : ℕ, ascGenCoeff θ a q k * t ^ k) -
              (2 * (Real.cos θ : ℂ) * t) * (∑' k : ℕ, ascGenCoeff θ a q k * t ^ k) +
              t ^ 2 * (∑' k : ℕ, ascGenCoeff θ a q k * t ^ k) := by ring
        _ = (ascGenCoeff θ a q 0 * t ^ 0 +
              (ascGenCoeff θ a q 1 * t ^ 1 + ∑' k : ℕ, ascGenCoeff θ a q (k + 2) * t ^ (k + 2))) -
            (2 * (Real.cos θ : ℂ) * t) *
              (ascGenCoeff θ a q 0 * t ^ 0 + ∑' k : ℕ, ascGenCoeff θ a q (k + 1) * t ^ (k + 1)) +
            t ^ 2 * (∑' k : ℕ, ascGenCoeff θ a q k * t ^ k) := by
              rw [hs0.tsum_eq_zero_add, hG1'.tsum_eq_zero_add]
        _ = (ascGenCoeff θ a q 0 * t ^ 0 +
              (ascGenCoeff θ a q 1 - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q 0) * t ^ 1) +
            (∑' k : ℕ, ascGenCoeff θ a q (k + 2) * t ^ (k + 2) -
             ∑' k : ℕ, 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (k + 1) * t ^ (k + 2) +
             ∑' k : ℕ, ascGenCoeff θ a q k * t ^ (k + 2)) := by
              rw [mul_add, ← tsum_mul_left, ← tsum_mul_left, ha', hb']
              simp only [pow_zero, pow_one]; ring
        _ = _ := by
              rw [← hG2'.tsum_sub h2a, ← (hG2'.sub h2a).tsum_add h2b]
              congr 1; exact tsum_congr fun k ↦ by ring
    have ha' : Summable fun k : ℕ ↦
        (1 - a ^ 2 * (q : ℂ)⁻¹) * (ascGenCoeff θ a q k * ((q : ℂ) * t) ^ k) :=
      (hG_summable hqt).mul_left _
    have hb' : Summable fun k : ℕ ↦
        (a ^ 2 * (q : ℂ)⁻¹) * (ascGenCoeff θ a q k * ((q : ℂ) ^ 2 * t) ^ k) :=
      (hG_summable hq2t).mul_left _
    have hR : (1 - a ^ 2 * (q : ℂ)⁻¹) * (∑' k : ℕ, ascGenCoeff θ a q k * ((q : ℂ) * t) ^ k) +
          a ^ 2 * (q : ℂ)⁻¹ * (∑' k : ℕ, ascGenCoeff θ a q k * ((q : ℂ) ^ 2 * t) ^ k) =
        ∑' k : ℕ, ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ k +
          a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * k)) * ascGenCoeff θ a q k * t ^ k := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← ha'.tsum_add hb']
      exact tsum_congr fun k ↦ by rw [mul_pow, mul_pow, ← pow_mul]; ring
    have hR_tail : Summable fun k : ℕ ↦
        ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ k +
          a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * k)) * ascGenCoeff θ a q k * t ^ k :=
      (ha'.add hb').congr fun k ↦ by rw [mul_pow, mul_pow, ← pow_mul]; ring
    have hdiff := sub_eq_zero.mpr (ascGenCoeff_qDiff h ha2 θ ht)
    rw [hL, hR, hR_tail.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hR_tail).tsum_eq_zero_add]
      at hdiff
    have hsA := (hG2'.sub h2a).add h2b
    have hsB := (summable_nat_add_iff 2).mpr hR_tail
    rw [(hd_sum ht).tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr (hd_sum ht)).tsum_eq_zero_add]
    have hd_sub : (∑' k : ℕ, d (k + 2) * t ^ (k + 2)) =
        (∑' k : ℕ, (ascGenCoeff θ a q (k + 2) - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (k + 1) +
            ascGenCoeff θ a q k) * t ^ (k + 2)) -
          ∑' k : ℕ, ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ (k + 2) +
            a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (k + 2))) * ascGenCoeff θ a q (k + 2) *
              t ^ (k + 2) := by
      have hsA' : Summable fun k : ℕ ↦
          (ascGenCoeff θ a q (k + 2) - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (k + 1) +
            ascGenCoeff θ a q k) * t ^ (k + 2) :=
        hsA.congr fun k ↦ by ring
      rw [← hsA'.tsum_sub hsB]
      refine tsum_congr fun k ↦ ?_
      dsimp only [d]
      ring
    simp only [Nat.add_assoc] at hdiff ⊢
    rw [hd_sub]
    dsimp only [d] at hdiff ⊢
    simp only [pow_zero, pow_one, mul_zero, zero_add] at hdiff ⊢
    linear_combination hdiff
  have hdm := powerSeries_coeff_eq_zero hd_sum hd_tsum_zero (m + 2)
  dsimp only [d] at hdm
  have hdm' : ascGenCoeff θ a q (m + 2) - 2 * (Real.cos θ : ℂ) * ascGenCoeff θ a q (m + 1) +
      ascGenCoeff θ a q m =
      ((1 - a ^ 2 * (q : ℂ)⁻¹) * (q : ℂ) ^ (m + 2) +
        a ^ 2 * (q : ℂ)⁻¹ * (q : ℂ) ^ (2 * (m + 2))) * ascGenCoeff θ a q (m + 2) :=
    sub_eq_zero.mp hdm
  rw [show 2 * (m + 2) = (m + 1) + (m + 2) + 1 by omega, pow_succ (q : ℂ) (m + 1 + (m + 2)),
    pow_add (q : ℂ) (m + 1) (m + 2), pow_succ (q : ℂ) (m + 1), pow_succ (q : ℂ) m] at hdm'
  rw [pow_succ (q : ℂ) (m + 1), pow_succ (q : ℂ) m]
  field_simp [hq0] at hdm' ⊢
  ring_nf at hdm' ⊢
  linear_combination hdm'

private lemma ascGenCoeff_eq_monicPoly {q α : ℝ} (h : IsValidParam q α)
    {a : ℂ} (ha2 : a ^ 2 = (α : ℂ)) (θ : ℝ) (n : ℕ) :
    ascGenCoeff θ a q n =
      ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ n *
        (monicPolyRealization q α (2 * Real.cos θ / Real.sqrt (1 - q)) n : ℂ) /
        ((TauCeti.qPochhammer (-α) q n * TauCeti.qPochhammer q q n : ℝ) : ℂ) := by
  have h1q : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.one_sub_q_pos).ne'
  have hq_ne : ∀ m : ℕ, 1 - (q : ℂ) ^ (m + 1) ≠ 0 := by
    intro m hm
    have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ h.q_pos.le h.q_lt_one (Nat.succ_ne_zero m)
    have hr : (1 - q ^ (m + 1) : ℝ) = 0 := by exact_mod_cast hm
    linarith
  have hab_ne : ∀ m : ℕ, 1 + a ^ 2 * (q : ℂ) ^ m ≠ 0 := by
    intro m hm; rw [ha2] at hm
    have hr : 1 + α * q ^ m = 0 := by exact_mod_cast hm
    linarith [h.one_add_alpha_mul_pow_pos m]
  let e1 : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let e2 : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have he12 : e1 * e2 = 1 := by
    dsimp only [e1, e2]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he_sum : e1 + e2 = 2 * (Real.cos θ : ℂ) := exp_mul_I_add_exp_neg_mul_I' θ
  have hpair : ∀ m : ℕ,
      ascGenCoeff θ a q m =
        ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ m *
          (monicPolyRealization q α (2 * Real.cos θ / Real.sqrt (1 - q)) m : ℂ) /
          ((TauCeti.qPochhammer (-α) q m * TauCeti.qPochhammer q q m : ℝ) : ℂ) ∧
      ascGenCoeff θ a q (m + 1) =
        ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ (m + 1) *
          (monicPolyRealization q α (2 * Real.cos θ / Real.sqrt (1 - q)) (m + 1) : ℂ) /
          ((TauCeti.qPochhammer (-α) q (m + 1) * TauCeti.qPochhammer q q (m + 1) : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [ascGenCoeff, monicPolyRealization_zero]
      · rw [ascGenCoeff, Finset.sum_range_succ, Finset.sum_range_one, monicPolyRealization_one]
        simp only [zero_add, tsub_zero, Nat.cast_one, one_mul, TauCeti.qPochhammer_one,
          TauCeti.qPochhammer_zero, neg_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
          div_self, CharP.cast_eq_zero, zero_mul, neg_zero, Complex.exp_zero, tsub_self,
          sub_neg_eq_add, pow_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub]
        rw [← he_sum, ha2]
        have h1 : 1 - (q : ℂ) ≠ 0 := by simpa using hq_ne 0
        have h2 : 1 + (α : ℂ) ≠ 0 := by
          have h0 := hab_ne 0
          rw [ha2, pow_zero, mul_one] at h0
          exact h0
        field_simp [h1, h2, h1q]
        change e1 * (1 + (α : ℂ)) + (1 - e1 * a) * (1 + e1 * a) * e2 = e1 + e2
        calc e1 * (1 + (α : ℂ)) + (1 - e1 * a) * (1 + e1 * a) * e2
              = e1 + e2 + (α : ℂ) * e1 * (1 - e1 * e2) := by
                  rw [show (1 - e1 * a) * (1 + e1 * a) = 1 - a ^ 2 * e1 ^ 2 by ring, ha2]; ring
            _ = e1 + e2 := by rw [he12]; ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hr := ascGenCoeff_rec h ha2 θ m
      rw [ih.1, ih.2] at hr
      have h1 : 1 - (q : ℂ) ^ (m + 2) ≠ 0 := hq_ne (m + 1)
      have h2 : 1 + a ^ 2 * (q : ℂ) ^ (m + 1) ≠ 0 := hab_ne (m + 1)
      have hp_m : ((TauCeti.qPochhammer (-α) q m : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (TauCeti.qPochhammer_pos h.neg_alpha_lt_one h.q_pos.le h.q_lt_one.le m).ne'
      have hqq_m : ((TauCeti.qPochhammer q q m : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (TauCeti.qPochhammer_pos h.q_lt_one h.q_pos.le h.q_lt_one.le m).ne'
      have hsq : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ 2 = 1 - (q : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt h.one_sub_q_pos.le]; push_cast; ring
      have hsq_m2 : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ (m + 2) =
          (1 - (q : ℂ)) * ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ m := by
        rw [pow_add, hsq]; ring
      have hsq_m1 : ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ (m + 1) =
          ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) ^ m :=
        pow_succ' _ m
      have h1q_c : 1 - (q : ℂ) ≠ 0 := by exact_mod_cast h.one_sub_q_pos.ne'
      have h2' : 1 + (α : ℂ) * (q : ℂ) ^ (m + 1) ≠ 0 := by rwa [ha2] at h2
      have h3' : 1 + (α : ℂ) * (q : ℂ) ^ m ≠ 0 := by
        have := hab_ne m; rwa [ha2] at this
      have h4' : 1 - (q : ℂ) ^ (m + 1) ≠ 0 := hq_ne m
      have hstep : (1 - (q : ℂ) ^ (m + 2)) * (1 + a ^ 2 * (q : ℂ) ^ (m + 1)) *
          ascGenCoeff θ a q (m + 2) =
          (1 - (q : ℂ) ^ (m + 2)) * (1 + a ^ 2 * (q : ℂ) ^ (m + 1)) *
            (((Real.sqrt (1 - q) : ℝ) : ℂ) ^ (m + 2) *
              (monicPolyRealization q α (2 * Real.cos θ / Real.sqrt (1 - q)) (m + 2) : ℂ) /
              ((TauCeti.qPochhammer (-α) q (m + 2) *
                TauCeti.qPochhammer q q (m + 2) : ℝ) : ℂ)) := by
        rw [hr, monicPolyRealization_succ_succ]
        rw [TauCeti.qPochhammer_succ (-α) q (m + 1), TauCeti.qPochhammer_succ (-α) q m,
          TauCeti.qPochhammer_succ q q (m + 1), TauCeti.qPochhammer_succ q q m,
          qAlphaSeq_succ, QCalculus.qInt_eq_one_sub_pow_div h.q_ne_one]
        push_cast
        rw [ha2, hsq_m2, hsq_m1, ← pow_succ' (q : ℂ) (m + 1), ← pow_succ' (q : ℂ) m]
        field_simp [h1, h2', h3', h4', h1q, h1q_c, hp_m, hqq_m]
        have hsq_elim : ((Real.sqrt (1 - q) : ℝ) : ℂ) *
            (((Real.sqrt (1 - q) : ℝ) : ℂ) *
              (monicPolyRealization q α (2 * Real.cos θ / Real.sqrt (1 - q)) (m + 1) : ℂ)) =
            (1 - (q : ℂ)) *
              (monicPolyRealization q α (2 * Real.cos θ / Real.sqrt (1 - q)) (m + 1) : ℂ) := by
          rw [← mul_assoc, ← sq, hsq]
        linear_combination 2 * Complex.cos (θ : ℂ) * (1 + (α : ℂ) * (q : ℂ) ^ (m + 1)) * hsq_elim
      exact mul_left_cancel₀ (mul_ne_zero h1 h2) hstep
  exact (hpair n).1

/-- **Generating function for the polynomial basis $\varphi_n^{(q)}(x)$ (Eqs. (319) and (323))**:
for $0 < q < 1$, $-1 < \alpha < q$, $\lVert t\sqrt{1-q} \rVert < 1$, and $\theta \in \mathbb{R}$
with $x = \frac{2}{\sqrt{1-q}}\cos\theta$,
$\sum_{n=0}^\infty \frac{t^n}{\sqrt{x_n^{q,\alpha}!}} \varphi_n^{(q)}(x) =
\frac{1}{(t\sqrt{1-q} e^{i\theta}; q)_\infty}
{}_2\phi_1\left(\begin{matrix} \sqrt{\alpha} e^{i\theta}, -\sqrt{\alpha} e^{i\theta} \\
-\alpha \end{matrix} \;\middle|\; q; t\sqrt{1-q} e^{-i\theta}\right)$. -/
theorem hasSum_polyBasis_generating {q α : ℝ} (h : IsValidParam q α)
    {t : ℂ} (ht : ‖t * ((Real.sqrt (1 - q) : ℝ) : ℂ)‖ < 1) (θ : ℝ) :
    HasSum
      (fun n : ℕ ↦ (t ^ n / (Real.sqrt (qAlphaFactorial q α n) : ℂ)) *
        (polyBasis q α n (2 * Real.cos θ / Real.sqrt (1 - q)) : ℂ))
      ((TauCeti.qPochhammerInf
          (t * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) q)⁻¹ *
        QCalculus.phi21 ((α : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (-((α : ℂ) ^ (1 / 2 : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) (-(α : ℂ)) q
          (t * ((Real.sqrt (1 - q) : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)))) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using h.norm_q_lt_one
  have ha2 : ((α : ℂ) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = (α : ℂ) := by
    rw [← Complex.cpow_nat_mul]; norm_num
  have hab_cond : ∀ k : ℕ, -(((α : ℂ) ^ (1 / 2 : ℂ)) ^ 2) * (q : ℂ) ^ k ≠ 1 := by
    intro k hk; rw [ha2] at hk
    have hr : -α * q ^ k = 1 := by exact_mod_cast hk
    linarith [h.one_add_alpha_mul_pow_pos k]
  have hprod := hasSum_ascGenCoeff_prod hq_norm ht ((α : ℂ) ^ (1 / 2 : ℂ)) hab_cond θ
  rw [ha2] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hfac_pos : 0 < TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n := by
    simpa [qAlphaFactorial_def] using qAlphaFactorial_pos h n
  have hsqrt_ne :
      ((Real.sqrt (TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfac_pos).ne'
  have h1q_ne : ((Real.sqrt (1 - q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h.one_sub_q_pos).ne'
  have hqp_ne : ((TauCeti.qPochhammer (-α) q n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hfac_pos.ne')
  have hqf_ne : ((QAnalogue.qFactorial q n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hfac_pos.ne')
  have hsq_rt :
      ((Real.sqrt (TauCeti.qPochhammer (-α) q n * QAnalogue.qFactorial q n) : ℝ) : ℂ) ^ 2 =
      ((TauCeti.qPochhammer (-α) q n : ℝ) : ℂ) * ((QAnalogue.qFactorial q n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hfac_pos.le, Complex.ofReal_mul]
  have hpow : (1 - q) ^ n = (Real.sqrt (1 - q) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt h.one_sub_q_pos.le]
  rw [ascGenCoeff_eq_monicPoly h ha2 θ n, polyBasis_def, qAlphaFactorial_def,
    QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, hpow, mul_pow]
  push_cast
  field_simp [hsqrt_ne, h1q_ne, hqp_ne, hqf_ne]
  rw [hsq_rt]
  ring

end GeneratingFunction

end Papers.arxiv_2212_13601
