module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.StirlingInv

/-!
# Hypergeometric and Complex Bessel Large-Order Asymptotic Expansions

Rigorous large-order asymptotic expansions (`O(‖μ‖⁻⁷)`) for the hypergeometric series
`₀F₁(-; 1 + iμ; u)` and the complex Bessel functions `I_{±iμ}(x)` and `J_{±iμ}(x)` on the
sectorial right half-plane `0 < Re μ`, `|Im μ| ≤ Re μ / 2`, as well as along the positive real
ray `±iν`.

## Main declarations

* `Papers.arxiv_2204_09306.hypergeomSeries`, `Papers.arxiv_2204_09306.hypergeomSeries_def`,
  `Papers.arxiv_2204_09306.hypergeomAsympSum`, `Papers.arxiv_2204_09306.hypergeomAsympSum_def`,
  `Papers.arxiv_2204_09306.besselAsympSum`,
  `Papers.arxiv_2204_09306.besselAsympSum_def`: hypergeometric series and truncated
  hypergeometric and Bessel asymptotic sums.
* `Papers.arxiv_2204_09306.besselI_eq_prefactor_mul_hypergeomSeries`,
  `Papers.arxiv_2204_09306.besselJ_eq_prefactor_mul_hypergeomSeries`: hypergeometric series
  representations.
* `Papers.arxiv_2204_09306.exists_norm_hypergeomSeries_sub_le`: uniform sectorial
  `O(‖μ‖⁻⁷)` asymptotic expansion of `hypergeomSeries u μ`.
* `Papers.arxiv_2204_09306.exists_norm_besselI_div_besselPrefactor_sub_le`,
  `Papers.arxiv_2204_09306.exists_norm_besselJ_div_besselPrefactor_sub_le`,
  `Papers.arxiv_2204_09306.conj_besselPrefactor_ofReal`,
  `Papers.arxiv_2204_09306.exists_norm_besselI_neg_div_conj_besselPrefactor_sub_le`,
  `Papers.arxiv_2204_09306.exists_norm_besselJ_neg_div_conj_besselPrefactor_sub_le`: complex
  Bessel expansions for orders `±iμ` and `±iν`.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 2:
    `besselI_eq_prefactor_mul_hypergeomSeries`, `exists_norm_hypergeomSeries_sub_le`,
    `exists_norm_besselI_div_besselPrefactor_sub_le`,
    `exists_norm_besselI_neg_div_conj_besselPrefactor_sub_le`.
  - Section 3: `besselJ_eq_prefactor_mul_hypergeomSeries`,
    `exists_norm_besselJ_div_besselPrefactor_sub_le`,
    `exists_norm_besselJ_neg_div_conj_besselPrefactor_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Hypergeometric series and truncated asymptotic sums -/

/-- Hypergeometric series `₀F₁(-; 1 + i μ; u)` appearing in `I_{i μ}(x)` and `J_{i μ}(x)`. -/
def hypergeomSeries (u : ℝ) (μ : ℂ) : ℂ :=
  ∑' k : ℕ,
    (u : ℂ) ^ k / ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ)))

/-- Definitional unfolding of `hypergeomSeries`. -/
theorem hypergeomSeries_def (u : ℝ) (μ : ℂ) :
    hypergeomSeries u μ =
      ∑' k : ℕ,
        (u : ℂ) ^ k /
          ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ))) := by
  rfl

/-- Truncated hypergeometric large-order asymptotic sum `∑ k ≤ N, C_k(u) / s^k`. -/
def hypergeomAsympSum (u : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (hypergeomAsympCoeff k u : ℂ) / s ^ k

/-- Definitional unfolding of `hypergeomAsympSum`. -/
theorem hypergeomAsympSum_def (u : ℝ) (N : ℕ) (s : ℂ) :
    hypergeomAsympSum u N s =
      ∑ k ∈ Finset.range (N + 1), (hypergeomAsympCoeff k u : ℂ) / s ^ k := by
  rfl

/-- Truncated Bessel large-order asymptotic sum `∑ k ≤ N, a_k(u) / s^k`. -/
def besselAsympSum (u : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (besselAsympCoeff k u : ℂ) / s ^ k

/-- Definitional unfolding of `besselAsympSum`. -/
theorem besselAsympSum_def (u : ℝ) (N : ℕ) (s : ℂ) :
    besselAsympSum u N s = ∑ k ∈ Finset.range (N + 1), (besselAsympCoeff k u : ℂ) / s ^ k := by
  rfl

/-! ### Hypergeometric series representations and `O(‖μ‖⁻⁷)` sectorial expansion -/

private lemma gamma_add_natCast_eq_prod {z : ℂ} (hz : ∀ j : ℕ, z + (j : ℂ) ≠ 0) (k : ℕ) :
    Complex.Gamma (z + (k : ℂ)) = (∏ j ∈ Finset.range k, (z + (j : ℂ))) * Complex.Gamma z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hz k), ih]
    ring

private lemma besselSeries_eq_prefactor_mul_hypergeomSeries {x : ℝ} (hx : 0 < x) {μ : ℂ}
    (hre : 0 < μ.re) {u : ℝ} {sSign val : ℂ} (hu : (u : ℂ) = sSign * ((x : ℂ) / 2) ^ 2)
    (hsum : HasSum (fun k : ℕ ↦
      sSign ^ k * ((x : ℂ) / 2) ^ (2 * (k : ℂ) + Complex.I * μ) /
        ((k.factorial : ℂ) * Complex.Gamma ((k : ℂ) + Complex.I * μ + 1))) val) :
    val = ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) *
      hypergeomSeries u μ := by
  have hz_ne : ∀ j : ℕ, 1 + Complex.I * μ + (j : ℂ) ≠ 0 := fun j h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.I_mul_im, Complex.natCast_im,
      Complex.zero_im, zero_add, add_zero] at him
    linarith
  have hGamma_ne : Complex.Gamma (1 + Complex.I * μ) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.one_im, Complex.I_mul_im, Complex.neg_im,
      Complex.natCast_im, zero_add, neg_zero] at him
    linarith
  have hx2_ne : (x : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') two_ne_zero
  have hpre_ne : ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) ≠ 0 :=
    div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hx2_ne)) hGamma_ne
  let c : ℂ := ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ)
  have hsum_term : HasSum (fun k : ℕ ↦ c * ((u : ℂ) ^ k /
      ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ))))) val := by
    refine hsum.congr_fun fun k ↦ ?_
    have hpow : ((x : ℂ) / 2) ^ (2 * (k : ℂ) + Complex.I * μ) =
        ((x : ℂ) / 2) ^ (Complex.I * μ) * (((x : ℂ) / 2) ^ 2) ^ k := by
      have hexp : 2 * (k : ℂ) + Complex.I * μ = Complex.I * μ + ((2 * k : ℕ) : ℂ) := by
        push_cast; ring
      rw [hexp, Complex.cpow_add _ _ hx2_ne, Complex.cpow_natCast, pow_mul]
    have hgam : Complex.Gamma ((k : ℂ) + Complex.I * μ + 1) =
        (∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ))) *
          Complex.Gamma (1 + Complex.I * μ) := by
      rw [show (k : ℂ) + Complex.I * μ + 1 = (1 + Complex.I * μ) + (k : ℂ) by ring]
      exact gamma_add_natCast_eq_prod hz_ne k
    rw [hpow, hgam, hu, mul_pow]
    dsimp only [c]
    ring
  have hinv : HasSum (fun k : ℕ ↦ (u : ℂ) ^ k /
      ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ))))
      (c⁻¹ * val) := by
    refine (hsum_term.mul_left c⁻¹).congr_fun fun k ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hpre_ne, one_mul]
  rw [hypergeomSeries_def, hinv.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hpre_ne, one_mul]

/-- Hypergeometric series identity  for `Complex.besselI (I * μ) x` when `0 < x`
and `0 < μ.re`. -/
theorem besselI_eq_prefactor_mul_hypergeomSeries {x : ℝ} (hx : 0 < x) {μ : ℂ} (hre : 0 < μ.re) :
    Complex.besselI (Complex.I * μ) (x : ℂ) =
      ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) *
        hypergeomSeries (x ^ 2 / 4) μ := by
  refine besselSeries_eq_prefactor_mul_hypergeomSeries hx hre (sSign := 1)
    (by push_cast; ring) ?_
  simpa only [one_pow, one_mul] using Complex.hasSum_besselI (Complex.I * μ) (x : ℂ)

/-- Hypergeometric series identity (Section 3) for `Complex.besselJ (I * μ) x` when `0 < x` and
`0 < μ.re`. -/
theorem besselJ_eq_prefactor_mul_hypergeomSeries {x : ℝ} (hx : 0 < x) {μ : ℂ} (hre : 0 < μ.re) :
    Complex.besselJ (Complex.I * μ) (x : ℂ) =
      ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) *
        hypergeomSeries (-(x ^ 2 / 4)) μ :=
  besselSeries_eq_prefactor_mul_hypergeomSeries hx hre (sSign := -1)
    (by push_cast; ring) (Complex.hasSum_besselJ (Complex.I * μ) (x : ℂ))

private lemma re_ge_half_norm_of_sector {μ : ℂ} (hre : 0 < μ.re) (him : |μ.im| ≤ μ.re / 2) :
    ‖μ‖ / 2 ≤ μ.re := by
  have hsq : ‖μ‖ ^ 2 ≤ (2 * μ.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have him_sq : μ.im ^ 2 ≤ (μ.re / 2) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg μ.im) him 2
    nlinarith
  have hle : ‖μ‖ ≤ 2 * μ.re :=
    le_of_sq_le_sq hsq (by positivity)
  linarith

private lemma norm_hypergeomFactor_ge {μ : ℂ} (hre : 0 < μ.re) (him : |μ.im| ≤ μ.re / 2)
    (j : ℕ) : ‖μ‖ / 2 ≤ ‖1 + Complex.I * μ + (j : ℂ)‖ := by
  have him_eq : (1 + Complex.I * μ + (j : ℂ)).im = μ.re := by simp
  calc ‖μ‖ / 2 ≤ μ.re := re_ge_half_norm_of_sector hre him
    _ ≤ |(1 + Complex.I * μ + (j : ℂ)).im| := him_eq ▸ le_abs_self _
    _ ≤ ‖1 + Complex.I * μ + (j : ℂ)‖ := Complex.abs_im_le_norm _

private def hgTerm (u : ℝ) (μ : ℂ) (k : ℕ) : ℂ :=
  (u : ℂ) ^ k / ((k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ)))

private lemma norm_hgTerm_le (u : ℝ) {μ : ℂ} (h2 : 2 ≤ ‖μ‖) (hre : 0 < μ.re)
    (him : |μ.im| ≤ μ.re / 2) (k : ℕ) :
    ‖hgTerm u μ k‖ ≤ (2 * |u| / ‖μ‖) ^ k / (k.factorial : ℝ) := by
  have hμ2_ge1 : 1 ≤ ‖μ‖ / 2 := by linarith
  have hprod_ge : (‖μ‖ / 2) ^ k ≤ ∏ j ∈ Finset.range k, ‖1 + Complex.I * μ + (j : ℂ)‖ := by
    calc (‖μ‖ / 2) ^ k = ∏ _ ∈ Finset.range k, (‖μ‖ / 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range k, ‖1 + Complex.I * μ + (j : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
            norm_hypergeomFactor_ge hre him j
  have hden_ge : (k.factorial : ℝ) * (‖μ‖ / 2) ^ k ≤
      ‖(k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ))‖ := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_prod]
    exact mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)
  have hnum : ‖(u : ℂ) ^ k‖ = |u| ^ k := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [hgTerm, norm_div, hnum]
  have hpos_den : 0 < (k.factorial : ℝ) * (‖μ‖ / 2) ^ k :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos (by linarith) k)
  calc |u| ^ k / ‖(k.factorial : ℂ) * ∏ j ∈ Finset.range k, (1 + Complex.I * μ + (j : ℂ))‖
      ≤ |u| ^ k / ((k.factorial : ℝ) * (‖μ‖ / 2) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) hpos_den hden_ge
    _ = (2 * |u| / ‖μ‖) ^ k / (k.factorial : ℝ) := by
        rw [div_pow, div_pow, mul_pow]; field_simp [(by linarith : ‖μ‖ ≠ 0)]

private lemma norm_hgTail_le (u : ℝ) {μ : ℂ} (h2 : 2 ≤ ‖μ‖) (hre : 0 < μ.re)
    (him : |μ.im| ≤ μ.re / 2) :
    Summable (hgTerm u μ) ∧
      ‖∑' k : ℕ, hgTerm u μ (k + 7)‖ ≤ Real.exp |u| * (2 * |u|) ^ 7 / ‖μ‖ ^ 7 := by
  have hμ_pos : 0 < ‖μ‖ := by linarith
  have hdom_sum : Summable (fun k : ℕ ↦ (2 * |u| / ‖μ‖) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (2 * |u| / ‖μ‖)
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖hgTerm u μ k‖) :=
    hdom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_hgTerm_le u h2 hre him)
  have hsumm : Summable (hgTerm u μ) := hsumm_norm.of_norm
  have htail_le (k : ℕ) : ‖hgTerm u μ (k + 7)‖ ≤
      ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * (|u| ^ k / (k.factorial : ℝ)) := by
    have hbase : 2 * |u| / ‖μ‖ ≤ |u| := by rw [div_le_iff₀ hμ_pos]; nlinarith [abs_nonneg u]
    have hfac : (k.factorial : ℝ) ≤ ((k + 7).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right k 7))
    calc ‖hgTerm u μ (k + 7)‖
        ≤ (2 * |u| / ‖μ‖) ^ (k + 7) / ((k + 7).factorial : ℝ) :=
          norm_hgTerm_le u h2 hre him (k + 7)
      _ = ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * ((2 * |u| / ‖μ‖) ^ k / ((k + 7).factorial : ℝ)) := by
          rw [pow_add, div_pow, mul_pow]; ring
      _ ≤ ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * (|u| ^ k / (k.factorial : ℝ)) := by
          gcongr
  have htsum_le : ‖∑' k : ℕ, hgTerm u μ (k + 7)‖ ≤
      ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * ∑' k : ℕ, |u| ^ k / (k.factorial : ℝ) := by
    have hsumm_shift := hsumm_norm.comp_injective (add_left_injective 7)
    have hdom_u :
        Summable (fun k : ℕ ↦ ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * (|u| ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial |u|).mul_left _
    calc ‖∑' k : ℕ, hgTerm u μ (k + 7)‖
        ≤ ∑' k : ℕ, ‖hgTerm u μ (k + 7)‖ := norm_tsum_le_tsum_norm hsumm_shift
      _ ≤ ∑' k : ℕ, ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * (|u| ^ k / (k.factorial : ℝ)) :=
          hsumm_shift.tsum_le_tsum htail_le hdom_u
      _ = ((2 * |u|) ^ 7 / ‖μ‖ ^ 7) * ∑' k : ℕ, |u| ^ k / (k.factorial : ℝ) := tsum_mul_left
  have hexp_eq : ∑' k : ℕ, |u| ^ k / (k.factorial : ℝ) = Real.exp |u| := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp |u|).tsum_eq
  rw [hexp_eq] at htsum_le
  exact ⟨hsumm, htsum_le.trans_eq (by ring)⟩

private def clearDenomCoeff (j : ℕ) : ℂ :=
  match j with
  | 0 => 1
  | 1 => 21
  | 2 => 175
  | 3 => 735
  | 4 => 1624
  | 5 => 1764
  | 6 => 720
  | _ => 0

private def remQuotPoly (u w : ℂ) : ℂ :=
  let c : ℕ → ℂ := fun k ↦ (hypergeomAsympCoeff k (u.re) : ℂ);
  -(clearDenomCoeff 1 * c 6 +
    clearDenomCoeff 2 * (c 5 + c 6 * w) +
    clearDenomCoeff 3 * (c 4 + c 5 * w + c 6 * w ^ 2) +
    clearDenomCoeff 4 * (c 3 + c 4 * w + c 5 * w ^ 2 + c 6 * w ^ 3) +
    clearDenomCoeff 5 * (c 2 + c 3 * w + c 4 * w ^ 2 + c 5 * w ^ 3 + c 6 * w ^ 4) +
    clearDenomCoeff 6 * (c 1 + c 2 * w + c 3 * w ^ 2 + c 4 * w ^ 3 + c 5 * w ^ 4 + c 6 * w ^ 5))

private lemma hypergeomHead_cleared_id (u : ℝ) (w : ℂ) :
    (∑ k ∈ Finset.range 7, ((u : ℂ) ^ k / (k.factorial : ℂ)) * w ^ k *
        ∏ r ∈ Finset.Ico k 6, (1 + ((r + 1 : ℕ) : ℂ) * w)) -
      (∏ r ∈ Finset.range 6, (1 + ((r + 1 : ℕ) : ℂ) * w)) *
        (∑ k ∈ Finset.range 7, (hypergeomAsympCoeff k u : ℂ) * w ^ k) =
      w ^ 7 * remQuotPoly (u : ℂ) w := by
  have hprod_Ico (k : ℕ) (hk : k ≤ 6) :
      ∏ r ∈ Finset.Ico k 6, (1 + ((r + 1 : ℕ) : ℂ) * w) =
        ∏ r ∈ Finset.range (6 - k), (1 + ((k + r + 1 : ℕ) : ℂ) * w) := by
    rw [Finset.prod_Ico_eq_prod_range]
  have hc0 : hypergeomAsympCoeff 0 u = 1 := hypergeomAsympCoeff_zero u
  have hc1 : hypergeomAsympCoeff 1 u = u := hypergeomAsympCoeff_one u
  have hc2 : hypergeomAsympCoeff 2 u = u / 2 * (-2 + u) := hypergeomAsympCoeff_two u
  have hc3 : hypergeomAsympCoeff 3 u = u / 6 * (6 - 9 * u + u ^ 2) := hypergeomAsympCoeff_three u
  have hc4 : hypergeomAsympCoeff 4 u = u / 24 * (-24 + 84 * u - 24 * u ^ 2 + u ^ 3) :=
    hypergeomAsympCoeff_four u
  have hc5 : hypergeomAsympCoeff 5 u =
      u / 120 * (120 - 900 * u + 500 * u ^ 2 - 50 * u ^ 3 + u ^ 4) :=
    hypergeomAsympCoeff_five u
  have hc6 : hypergeomAsympCoeff 6 u =
      -u + 31 / 2 * u ^ 2 - 15 * u ^ 3 + 65 / 24 * u ^ 4 - 1 / 8 * u ^ 5 + 1 / 720 * u ^ 6 :=
    hypergeomAsympCoeff_six u
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [hprod_Ico 0 (by omega), hprod_Ico 1 (by omega), hprod_Ico 2 (by omega),
    hprod_Ico 3 (by omega), hprod_Ico 4 (by omega), hprod_Ico 5 (by omega),
    hprod_Ico 6 (by omega), Nat.reduceSub]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, mul_one, remQuotPoly, clearDenomCoeff, Complex.ofReal_re,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  push_cast
  ring

private lemma norm_remQuotPoly_le (u : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖remQuotPoly (u : ℂ) w‖ ≤ 22212 * ∑ k ∈ Finset.Icc 1 6, |hypergeomAsympCoeff k u| := by
  let M : ℝ := ∑ k ∈ Finset.Icc 1 6, |hypergeomAsympCoeff k u|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hc {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) : ‖(hypergeomAsympCoeff k u : ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (hypergeomAsympCoeff j u))
      (Finset.mem_Icc.mpr ⟨hk1, hk6⟩)
  have hcw {k m : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
      ‖(hypergeomAsympCoeff k u : ℂ) * w ^ m‖ ≤ M := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw)).trans
      (hc hk1 hk6)
  have hcw1 {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) : ‖(hypergeomAsympCoeff k u : ℂ) * w‖ ≤ M := by
    simpa only [pow_one] using hcw (m := 1) hk1 hk6
  have h1 : ‖(hypergeomAsympCoeff 6 u : ℂ)‖ ≤ M := hc (by omega) (by omega)
  have h2 : ‖(hypergeomAsympCoeff 5 u : ℂ) + (hypergeomAsympCoeff 6 u : ℂ) * w‖ ≤ 2 * M := by
    grw [norm_add_le, hc (by omega) (by omega), hcw1 (by omega) (by omega)]; linarith
  have h3 : ‖(hypergeomAsympCoeff 4 u : ℂ) + (hypergeomAsympCoeff 5 u : ℂ) * w +
      (hypergeomAsympCoeff 6 u : ℂ) * w ^ 2‖ ≤ 3 * M := by
    grw [norm_add_le, norm_add_le, hc (by omega) (by omega), hcw1 (by omega) (by omega),
      hcw (by omega) (by omega)]; linarith
  have h4 : ‖(hypergeomAsympCoeff 3 u : ℂ) + (hypergeomAsympCoeff 4 u : ℂ) * w +
      (hypergeomAsympCoeff 5 u : ℂ) * w ^ 2 + (hypergeomAsympCoeff 6 u : ℂ) * w ^ 3‖ ≤ 4 * M := by
    grw [norm_add_le, norm_add_le, norm_add_le, hc (by omega) (by omega),
      hcw1 (by omega) (by omega), hcw (by omega) (by omega), hcw (by omega) (by omega)]; linarith
  have h5 : ‖(hypergeomAsympCoeff 2 u : ℂ) + (hypergeomAsympCoeff 3 u : ℂ) * w +
      (hypergeomAsympCoeff 4 u : ℂ) * w ^ 2 + (hypergeomAsympCoeff 5 u : ℂ) * w ^ 3 +
      (hypergeomAsympCoeff 6 u : ℂ) * w ^ 4‖ ≤ 5 * M := by
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, hc (by omega) (by omega),
      hcw1 (by omega) (by omega), hcw (by omega) (by omega), hcw (by omega) (by omega),
      hcw (by omega) (by omega)]; linarith
  have h6 : ‖(hypergeomAsympCoeff 1 u : ℂ) + (hypergeomAsympCoeff 2 u : ℂ) * w +
      (hypergeomAsympCoeff 3 u : ℂ) * w ^ 2 + (hypergeomAsympCoeff 4 u : ℂ) * w ^ 3 +
      (hypergeomAsympCoeff 5 u : ℂ) * w ^ 4 + (hypergeomAsympCoeff 6 u : ℂ) * w ^ 5‖ ≤ 6 * M := by
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le,
      hc (by omega) (by omega), hcw1 (by omega) (by omega), hcw (by omega) (by omega),
      hcw (by omega) (by omega), hcw (by omega) (by omega), hcw (by omega) (by omega)]; linarith
  dsimp only [remQuotPoly]
  rw [Complex.ofReal_re, norm_neg]
  grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
  simp only [norm_mul, clearDenomCoeff, Complex.norm_ofNat]
  grw [h1, h2, h3, h4, h5, h6]
  linarith

/-- Uniform sectorial `O(‖μ‖⁻⁷)` asymptotic expansion of `hypergeomSeries u μ` on
`{μ : ℂ | 0 < μ.re ∧ |μ.im| ≤ μ.re / 2}`. -/
theorem exists_norm_hypergeomSeries_sub_le (u : ℝ) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖hypergeomSeries u μ - hypergeomAsympSum u 6 (Complex.I * μ)‖ ≤ C / ‖μ‖ ^ 7 := by
  let M : ℝ := ∑ k ∈ Finset.Icc 1 6, |hypergeomAsympCoeff k u|
  let C_head : ℝ := 64 * (22212 * M)
  let C_tail : ℝ := Real.exp |u| * (2 * |u|) ^ 7
  refine ⟨12, by norm_num, C_head + C_tail, by positivity, fun μ hR hre him ↦ ?_⟩
  have h2 : 2 ≤ ‖μ‖ := by linarith
  obtain ⟨hsumm, htail_bd⟩ := norm_hgTail_le u h2 hre him
  have hsplit : hypergeomSeries u μ =
      (∑ k ∈ Finset.range 7, hgTerm u μ k) + ∑' k : ℕ, hgTerm u μ (k + 7) := by
    rw [hypergeomSeries_def]
    exact (hsumm.sum_add_tsum_nat_add 7).symm
  set s : ℂ := Complex.I * μ
  set w : ℂ := s⁻¹
  have hs_norm : ‖s‖ = ‖μ‖ := by simp [s]
  have hw_norm : ‖w‖ = ‖μ‖⁻¹ := by rw [norm_inv, hs_norm]
  have hw_le_twelfth : ‖w‖ ≤ 1 / 12 := by
    rw [hw_norm, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hR
  have hw_le1 : ‖w‖ ≤ 1 := hw_le_twelfth.trans (by norm_num)
  have hs_ne : s ≠ 0 := by rw [← norm_pos_iff, hs_norm]; linarith
  let D : ℂ := ∏ r ∈ Finset.range 6, (1 + ((r + 1 : ℕ) : ℂ) * w)
  have hfac_ge (r : ℕ) (hr : r ∈ Finset.range 6) :
      (1 / 2 : ℝ) ≤ ‖1 + ((r + 1 : ℕ) : ℂ) * w‖ := by
    have hr6 : (r + 1 : ℝ) ≤ 6 := by exact_mod_cast Finset.mem_range.mp hr
    have hnorm_rw : ‖((r + 1 : ℕ) : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_natCast]
      push_cast
      nlinarith [hw_le_twelfth, norm_nonneg w]
    have hsub := norm_sub_norm_le (1 : ℂ) (-(((r + 1 : ℕ) : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at hsub
    linarith
  have hD_ge : (1 / 64 : ℝ) ≤ ‖D‖ := by
    rw [Complex.norm_prod]
    calc (1 / 64 : ℝ) = ∏ _ ∈ Finset.range 6, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_range]; norm_num
      _ ≤ ∏ r ∈ Finset.range 6, ‖1 + ((r + 1 : ℕ) : ℂ) * w‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) hfac_ge
  have hD_ne : D ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hterm_eq (k : ℕ) (hk : k ∈ Finset.range 7) :
      D * hgTerm u μ k = ((u : ℂ) ^ k / (k.factorial : ℂ)) * w ^ k *
        ∏ r ∈ Finset.Ico k 6, (1 + ((r + 1 : ℕ) : ℂ) * w) := by
    have hk6 : k ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hD_split : D = (∏ r ∈ Finset.range k, (1 + ((r + 1 : ℕ) : ℂ) * w)) *
        ∏ r ∈ Finset.Ico k 6, (1 + ((r + 1 : ℕ) : ℂ) * w) := by
      dsimp only [D]
      exact (Finset.prod_range_mul_prod_Ico (fun r ↦ (1 + ((r + 1 : ℕ) : ℂ) * w)) hk6).symm
    have hprod_s : ∏ j ∈ Finset.range k, (1 + s + (j : ℂ)) =
        s ^ k * ∏ r ∈ Finset.range k, (1 + ((r + 1 : ℕ) : ℂ) * w) := by
      calc ∏ j ∈ Finset.range k, (1 + s + (j : ℂ))
          = ∏ r ∈ Finset.range k, (s * (1 + ((r + 1 : ℕ) : ℂ) * w)) := by
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            push_cast
            dsimp only [w]
            field_simp [hs_ne]
            ring
        _ = s ^ k * ∏ r ∈ Finset.range k, (1 + ((r + 1 : ℕ) : ℂ) * w) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprod_ne : ∏ r ∈ Finset.range k, (1 + ((r + 1 : ℕ) : ℂ) * w) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro r hr
      rw [← norm_pos_iff]
      linarith [hfac_ge r (Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le hk6))]
    rw [hgTerm, show Complex.I * μ = s from rfl, hD_split, hprod_s]
    set P1 : ℂ := ∏ r ∈ Finset.range k, (1 + ((r + 1 : ℕ) : ℂ) * w)
    set P2 : ℂ := ∏ r ∈ Finset.Ico k 6, (1 + ((r + 1 : ℕ) : ℂ) * w)
    calc (P1 * P2) * ((u : ℂ) ^ k / ((k.factorial : ℂ) * (s ^ k * P1)))
        = ((u : ℂ) ^ k / (k.factorial : ℂ)) * (s ^ k)⁻¹ * (P1 * P1⁻¹) * P2 := by
          rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
      _ = ((u : ℂ) ^ k / (k.factorial : ℂ)) * w ^ k * 1 * P2 := by
          rw [mul_inv_cancel₀ hprod_ne, inv_pow]
      _ = ((u : ℂ) ^ k / (k.factorial : ℂ)) * w ^ k * P2 := by ring
  have hhead_id : D * ((∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s) =
      w ^ 7 * remQuotPoly (u : ℂ) w := by
    rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl hterm_eq, hypergeomAsympSum_def]
    have hasymp_w : ∑ k ∈ Finset.range 7, (hypergeomAsympCoeff k u : ℂ) / s ^ k =
        ∑ k ∈ Finset.range 7, (hypergeomAsympCoeff k u : ℂ) * w ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [div_eq_mul_inv, ← inv_pow]
    rw [hasymp_w]
    exact hypergeomHead_cleared_id u w
  have hhead_bd : ‖(∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s‖ ≤
      C_head / ‖μ‖ ^ 7 := by
    have hnorm_id : ‖D‖ * ‖(∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s‖ =
        ‖w‖ ^ 7 * ‖remQuotPoly (u : ℂ) w‖ := by
      rw [← norm_mul, hhead_id, norm_mul, norm_pow]
    have hnum_le : ‖w‖ ^ 7 * ‖remQuotPoly (u : ℂ) w‖ ≤ (22212 * M) / ‖μ‖ ^ 7 := by
      rw [hw_norm, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (norm_remQuotPoly_le u hw_le1) (by positivity)
    have hdiv : ‖(∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s‖ ≤
        ((22212 * M) / ‖μ‖ ^ 7) / (1 / 64) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 64)]
      calc ‖(∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s‖ * (1 / 64)
          ≤ ‖(∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s‖ * ‖D‖ :=
            mul_le_mul_of_nonneg_left hD_ge (norm_nonneg _)
        _ = ‖w‖ ^ 7 * ‖remQuotPoly (u : ℂ) w‖ := by rw [mul_comm]; exact hnorm_id
        _ ≤ (22212 * M) / ‖μ‖ ^ 7 := hnum_le
    exact hdiv.trans_eq (by dsimp only [C_head]; ring)
  rw [hsplit, show ((∑ k ∈ Finset.range 7, hgTerm u μ k) + ∑' k : ℕ, hgTerm u μ (k + 7)) -
      hypergeomAsympSum u 6 s =
    ((∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s) +
      ∑' k : ℕ, hgTerm u μ (k + 7) by ring]
  calc ‖((∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s) +
        ∑' k : ℕ, hgTerm u μ (k + 7)‖
      ≤ ‖(∑ k ∈ Finset.range 7, hgTerm u μ k) - hypergeomAsympSum u 6 s‖ +
          ‖∑' k : ℕ, hgTerm u μ (k + 7)‖ := norm_add_le _ _
    _ ≤ C_head / ‖μ‖ ^ 7 + C_tail / ‖μ‖ ^ 7 := add_le_add hhead_bd htail_bd
    _ = (C_head + C_tail) / ‖μ‖ ^ 7 := by ring

/-! ### Cauchy product and complex Bessel asymptotic expansions (`±iμ`, `±iν`) -/

private lemma cauchy_prod_stirling_hypergeom_sub_le (u : ℝ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖stirlingInvSum 6 s * hypergeomAsympSum u 6 s - besselAsympSum u 6 s‖ ≤
      (∑ p ∈ Finset.range 7 ×ˢ Finset.range 7,
        |stirlingInvCoeff p.1 * hypergeomAsympCoeff p.2 u|) / ‖s‖ ^ 7 := by
  let w : ℂ := s⁻¹
  have hw_norm : ‖w‖ = ‖s‖⁻¹ := norm_inv s
  have hw_le1 : ‖w‖ ≤ 1 := by rw [hw_norm]; exact inv_le_one_of_one_le₀ hs
  have hS : stirlingInvSum 6 s = ∑ r ∈ Finset.range 7, (stirlingInvCoeff r : ℂ) * w ^ r := by
    rw [stirlingInvSum_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [div_eq_mul_inv, ← inv_pow]
  have hA : hypergeomAsympSum u 6 s =
      ∑ k ∈ Finset.range 7, (hypergeomAsympCoeff k u : ℂ) * w ^ k := by
    rw [hypergeomAsympSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_eq_mul_inv, ← inv_pow]
  have hB : besselAsympSum u 6 s = ∑ m ∈ Finset.range 7, (besselAsympCoeff m u : ℂ) * w ^ m := by
    rw [besselAsympSum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [div_eq_mul_inv, ← inv_pow]
  have hprod : stirlingInvSum 6 s * hypergeomAsympSum u 6 s =
      ∑ p ∈ Finset.range 7 ×ˢ Finset.range 7,
        (stirlingInvCoeff p.1 : ℂ) * (hypergeomAsympCoeff p.2 u : ℂ) * w ^ (p.1 + p.2) := by
    rw [hS, hA, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pow_add]; ring
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not (Finset.range 7 ×ˢ Finset.range 7)
    (fun p ↦ p.1 + p.2 < 7)]
  have hlow : ∑ p ∈ (Finset.range 7 ×ˢ Finset.range 7).filter (fun p ↦ p.1 + p.2 < 7),
        (stirlingInvCoeff p.1 : ℂ) * (hypergeomAsympCoeff p.2 u : ℂ) * w ^ (p.1 + p.2) =
      besselAsympSum u 6 s := by
    rw [hB]
    have hsigma :
        ∑ m ∈ Finset.range 7, (besselAsympCoeff m u : ℂ) * w ^ m =
          ∑ x ∈ (Finset.range 7).sigma (fun m ↦ Finset.range (m + 1)),
            (stirlingInvCoeff x.2 : ℂ) * (hypergeomAsympCoeff (x.1 - x.2) u : ℂ) * w ^ x.1 := by
      simp_rw [besselAsympCoeff_def, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul]
      exact Finset.sum_sigma' (Finset.range 7) (fun m ↦ Finset.range (m + 1))
        (fun m r ↦ (stirlingInvCoeff r : ℂ) *
          (hypergeomAsympCoeff (m - r) u : ℂ) * w ^ m)
    rw [hsigma]
    symm
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro ⟨m, r⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro ⟨m₁, r₁⟩ hx₁ ⟨m₂, r₂⟩ hx₂ h
      simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      simp only [Prod.mk.injEq] at h
      have hr : r₁ = r₂ := h.1
      have hm : m₁ = m₂ := by omega
      subst hr hm
      rfl
    · intro ⟨r, k⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨r + k, r⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Nat.add_sub_cancel_left]
    · intro ⟨m, r⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      rw [show r + (m - r) = m by omega]
  rw [hlow, add_sub_cancel_left]
  calc ‖∑ p ∈ (Finset.range 7 ×ˢ Finset.range 7).filter (fun p ↦ ¬ p.1 + p.2 < 7),
        (stirlingInvCoeff p.1 : ℂ) * (hypergeomAsympCoeff p.2 u : ℂ) * w ^ (p.1 + p.2)‖
      ≤ ∑ p ∈ (Finset.range 7 ×ˢ Finset.range 7).filter (fun p ↦ ¬ p.1 + p.2 < 7),
          ‖(stirlingInvCoeff p.1 : ℂ) * (hypergeomAsympCoeff p.2 u : ℂ) * w ^ (p.1 + p.2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ (Finset.range 7 ×ˢ Finset.range 7).filter (fun p ↦ ¬ p.1 + p.2 < 7),
          |stirlingInvCoeff p.1 * hypergeomAsympCoeff p.2 u| * ‖w‖ ^ 7 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp7 : 7 ≤ p.1 + p.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
        rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw_le1 hp7)
          (abs_nonneg _)
    _ ≤ ∑ p ∈ Finset.range 7 ×ˢ Finset.range 7,
          |stirlingInvCoeff p.1 * hypergeomAsympCoeff p.2 u| * ‖w‖ ^ 7 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = (∑ p ∈ Finset.range 7 ×ˢ Finset.range 7,
          |stirlingInvCoeff p.1 * hypergeomAsympCoeff p.2 u|) / ‖s‖ ^ 7 := by
        rw [← Finset.sum_mul, hw_norm, inv_pow, div_eq_mul_inv]

private lemma exists_norm_gamma_mul_hypergeom_div_prefactor_sub_le {x : ℝ} (hx : 0 < x) (u : ℝ) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖(((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) *
          hypergeomSeries u μ) / besselPrefactor μ x -
        besselAsympSum u 6 (Complex.I * μ)‖ ≤ C / ‖μ‖ ^ 7 := by
  obtain ⟨R₁, hR₁, C₁, hC₁, hG⟩ := exists_norm_cpow_div_Gamma_div_besselPrefactor_sub_le hx
  obtain ⟨R₂, hR₂, C₂, hC₂, hH⟩ := exists_norm_hypergeomSeries_sub_le u
  let M_S : ℝ := ∑ r ∈ Finset.range 7, |stirlingInvCoeff r|
  let M_A : ℝ := ∑ k ∈ Finset.range 7, |hypergeomAsympCoeff k u|
  let C_cauchy : ℝ :=
    ∑ p ∈ Finset.range 7 ×ˢ Finset.range 7, |stirlingInvCoeff p.1 * hypergeomAsympCoeff p.2 u|
  let C : ℝ := C₁ * (M_A + C₂) + M_S * C₂ + C_cauchy
  refine ⟨max R₁ R₂, le_trans hR₁ (le_max_left _ _), C, by positivity, fun μ hR hre him ↦ ?_⟩
  have hμR₁ : R₁ ≤ ‖μ‖ := (le_max_left R₁ R₂).trans hR
  have hμR₂ : R₂ ≤ ‖μ‖ := (le_max_right R₁ R₂).trans hR
  have hμ1 : 1 ≤ ‖μ‖ := by linarith [hR₁.trans hμR₁]
  set s : ℂ := Complex.I * μ
  have hs_norm : ‖s‖ = ‖μ‖ := by simp [s]
  have hs1 : 1 ≤ ‖s‖ := by rwa [hs_norm]
  set G : ℂ := ((x : ℂ) / 2) ^ s / Complex.Gamma (1 + s) / besselPrefactor μ x
  set H : ℂ := hypergeomSeries u μ
  set S : ℂ := stirlingInvSum 6 s
  set A : ℂ := hypergeomAsympSum u 6 s
  set B : ℂ := besselAsympSum u 6 s
  have hG_bd : ‖G - S‖ ≤ C₁ / ‖μ‖ ^ 7 := hG μ hμR₁ hre him
  have hH_bd : ‖H - A‖ ≤ C₂ / ‖μ‖ ^ 7 := hH μ hμR₂ hre him
  have hS_le : ‖S‖ ≤ M_S := by
    dsimp only [S]
    rw [stirlingInvSum_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hs1)
  have hA_le : ‖A‖ ≤ M_A := by
    dsimp only [A]
    rw [hypergeomAsympSum_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hs1)
  have hH_le : ‖H‖ ≤ M_A + C₂ := by
    have h1 : ‖H - A‖ ≤ C₂ := hH_bd.trans (div_le_self hC₂ (one_le_pow₀ hμ1))
    calc ‖H‖ = ‖A + (H - A)‖ := by ring_nf
      _ ≤ ‖A‖ + ‖H - A‖ := norm_add_le _ _
      _ ≤ M_A + C₂ := add_le_add hA_le h1
  have hC_bd : ‖S * A - B‖ ≤ C_cauchy / ‖μ‖ ^ 7 := by
    rw [← hs_norm]; exact cauchy_prod_stirling_hypergeom_sub_le u hs1
  have hmul_div : (((x : ℂ) / 2) ^ s / Complex.Gamma (1 + s) * H) / besselPrefactor μ x = G * H :=
    by dsimp only [G]; ring
  rw [hmul_div, show G * H - B = (G - S) * H + S * (H - A) + (S * A - B) by ring]
  calc ‖(G - S) * H + S * (H - A) + (S * A - B)‖
      ≤ ‖(G - S) * H‖ + ‖S * (H - A)‖ + ‖S * A - B‖ := by
        grw [norm_add_le, norm_add_le]
    _ = ‖G - S‖ * ‖H‖ + ‖S‖ * ‖H - A‖ + ‖S * A - B‖ := by simp only [norm_mul]
    _ ≤ (C₁ / ‖μ‖ ^ 7) * (M_A + C₂) + M_S * (C₂ / ‖μ‖ ^ 7) + C_cauchy / ‖μ‖ ^ 7 := by
        gcongr
    _ = C / ‖μ‖ ^ 7 := by dsimp only [C]; ring

/-- Large-order sectorial asymptotic expansion  of
`Complex.besselI (I * μ) x / besselPrefactor μ x`. -/
theorem exists_norm_besselI_div_besselPrefactor_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖Complex.besselI (Complex.I * μ) (x : ℂ) / besselPrefactor μ x -
          besselAsympSum (x ^ 2 / 4) 6 (Complex.I * μ)‖ ≤
        C / ‖μ‖ ^ 7 := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    exists_norm_gamma_mul_hypergeom_div_prefactor_sub_le hx (x ^ 2 / 4)
  refine ⟨R₀, hR₀, C, hC, fun μ hR hre him ↦ ?_⟩
  rw [besselI_eq_prefactor_mul_hypergeomSeries hx hre]
  exact hbd μ hR hre him

/-- Large-order sectorial asymptotic expansion (Section 3, ) of
`Complex.besselJ (I * μ) x / besselPrefactor μ x`. -/
theorem exists_norm_besselJ_div_besselPrefactor_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖Complex.besselJ (Complex.I * μ) (x : ℂ) / besselPrefactor μ x -
          besselAsympSum (-(x ^ 2 / 4)) 6 (Complex.I * μ)‖ ≤
        C / ‖μ‖ ^ 7 := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ :=
    exists_norm_gamma_mul_hypergeom_div_prefactor_sub_le hx (-(x ^ 2 / 4))
  refine ⟨R₀, hR₀, C, hC, fun μ hR hre him ↦ ?_⟩
  rw [besselJ_eq_prefactor_mul_hypergeomSeries hx hre]
  exact hbd μ hR hre him

/-- Positive-real evaluation of `starRingEnd ℂ (besselPrefactor (ν : ℂ) x)` for `0 < ν` and
`0 < x`. -/
theorem conj_besselPrefactor_ofReal {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    starRingEnd ℂ (besselPrefactor (ν : ℂ) x) =
      ((Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (phaseFn ν x : ℂ)) := by
  rw [besselPrefactor_ofReal hν hx, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

private lemma starRingEnd_besselAsympSum (u : ℝ) (N : ℕ) (ν : ℝ) :
    starRingEnd ℂ (besselAsympSum u N (Complex.I * (ν : ℂ))) =
      besselAsympSum u N (-(Complex.I * (ν : ℂ))) := by
  rw [besselAsympSum_def, besselAsympSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_div₀, Complex.conj_ofReal, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul]

private lemma exists_norm_neg_conj_of_sector {B : ℂ → ℂ} {u x : ℝ}
    (hconj : ∀ ν : ℝ, B (-(Complex.I * (ν : ℂ))) = starRingEnd ℂ (B (Complex.I * (ν : ℂ))))
    (hpos : ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖B (Complex.I * μ) / besselPrefactor μ x - besselAsympSum u 6 (Complex.I * μ)‖ ≤
        C / ‖μ‖ ^ 7) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      ‖B (-(Complex.I * (ν : ℂ))) / starRingEnd ℂ (besselPrefactor (ν : ℂ) x) -
          besselAsympSum u 6 (-(Complex.I * (ν : ℂ)))‖ ≤ C / ν ^ 7 := by
  obtain ⟨R₀, hR₀, C, hC, hbd⟩ := hpos
  refine ⟨R₀, hR₀, C, hC, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith
  have hnorm : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_of_nonneg hν_pos.le]
  have hre : 0 < (ν : ℂ).re := by simpa using hν_pos
  have him : |(ν : ℂ).im| ≤ (ν : ℂ).re / 2 := by
    simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
    exact div_nonneg hν_pos.le zero_le_two
  have hmain := hbd (ν : ℂ) (by rwa [hnorm]) hre him
  rw [hnorm] at hmain
  rw [hconj ν, ← starRingEnd_besselAsympSum u 6 ν, ← map_div₀, ← map_sub, Complex.norm_conj]
  exact hmain

/-- Large-order expansion  of `Complex.besselI (-I * ν) x` for positive real
`ν`. -/
theorem exists_norm_besselI_neg_div_conj_besselPrefactor_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      ‖Complex.besselI (-(Complex.I * (ν : ℂ))) (x : ℂ) /
            starRingEnd ℂ (besselPrefactor (ν : ℂ) x) -
          besselAsympSum (x ^ 2 / 4) 6 (-(Complex.I * (ν : ℂ)))‖ ≤
        C / ν ^ 7 :=
  exists_norm_neg_conj_of_sector (B := fun μ ↦ Complex.besselI μ (x : ℂ))
    (fun ν ↦ by
      rw [show -(Complex.I * (ν : ℂ)) = starRingEnd ℂ (Complex.I * (ν : ℂ)) by simp [mul_comm]]
      exact besselI_conj_of_nonneg (Complex.I * (ν : ℂ)) hx.le)
    (exists_norm_besselI_div_besselPrefactor_sub_le hx)

/-- Large-order expansion  of `Complex.besselJ (-I * ν) x` for positive real
`ν`. -/
theorem exists_norm_besselJ_neg_div_conj_besselPrefactor_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      ‖Complex.besselJ (-(Complex.I * (ν : ℂ))) (x : ℂ) /
            starRingEnd ℂ (besselPrefactor (ν : ℂ) x) -
          besselAsympSum (-(x ^ 2 / 4)) 6 (-(Complex.I * (ν : ℂ)))‖ ≤
        C / ν ^ 7 :=
  exists_norm_neg_conj_of_sector (B := fun μ ↦ Complex.besselJ μ (x : ℂ))
    (fun ν ↦ by
      rw [show -(Complex.I * (ν : ℂ)) = starRingEnd ℂ (Complex.I * (ν : ℂ)) by simp [mul_comm]]
      exact besselJ_conj_of_nonneg (Complex.I * (ν : ℂ)) hx.le)
    (exists_norm_besselJ_div_besselPrefactor_sub_le hx)

end Papers.arxiv_2204_09306

end
