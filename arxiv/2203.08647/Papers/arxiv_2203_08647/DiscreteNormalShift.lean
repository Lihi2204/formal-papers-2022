module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08647.DiscreteNormalHyper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shifted Discrete Normal Total Variation Continuity

Formalizes the parameter stability and shifted discrete normal continuity bounds for Section 5.2
(`Lemma 5.5`, , , `lines 938–980`) of
`mixing_penultimate.tex` (`arXiv:2203.08647`):

* `discreteNormal_params_eventual`: eventual parameter, scale, and normalization constant bounds
  for $n/2 + O(\sqrt{n})$ sequences under `BLSwapAssump`.
* `discreteNormal_shift_tv_tendsto_zero`: total variation continuity
  $\|\mu_{\eta_n + Z_a} - \mu_{Z_b}\|_{\mathrm{TV}} \to 0$ for $a_n, b_n = n/2 + O(\sqrt{n})$,
  $|a_n - b_n| = o(\sqrt{n})$, and $\eta_n = o(\sqrt{n})$.

## Source correspondence

`mixing_penultimate.tex` (`arXiv:2203.08647`):
* Section 5.2 (, , `lines 938–980`).
-/

@[expose] public section
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
namespace Papers.arxiv_2203_08647

/-! ### 1. Gaussian Density Lipschitz Bound, Tail Sums, and Eventual Parameters -/

private lemma abs_stdNormalPDF_sub_le (x y : ℝ) : |stdNormalPDF x - stdNormalPDF y| ≤ |x - y| := by
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2))
  have hg_eq : stdNormalPDF = g := funext stdNormalPDF_eq
  let g' : ℝ → ℝ := fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (-t * Real.exp (-(t ^ 2 / 2)))
  have hderiv : ∀ t ∈ Set.univ, HasDerivWithinAt g (g' t) Set.univ t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-t) t := by
      have h0 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        simpa [two_mul] using (hasDerivAt_pow 2 t).div_const 2
      exact HasDerivAt.neg h0
    have hd2 := ((Real.hasDerivAt_exp _).comp t hd1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(t ^ 2 / 2)) * (-t)) = g' t := by
      dsimp [g']; ring
    rw [hmul] at hd2; exact hd2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.univ, ‖g' t‖ ≤ 1 := fun t _ ↦ by
    rw [Real.norm_eq_abs]; dsimp [g']
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
      abs_of_pos (Real.exp_pos _)]
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).mpr (Real.sqrt_one ▸ Real.sqrt_le_sqrt
        (by linarith [Real.two_le_pi]))
    have hexp : |t| * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
      have h1 : 1 + t ^ 2 / 2 ≤ Real.exp (t ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (t ^ 2 / 2)]
      rw [show -(t ^ 2 / 2) = -(t ^ 2 / 2) by rfl, Real.exp_neg, ← div_eq_mul_inv,
        div_le_one (Real.exp_pos _)]
      nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    nlinarith [abs_nonneg t, Real.exp_pos (-(t ^ 2 / 2)),
      inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  rw [← hg_eq, Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at hmvt
  exact hmvt

private lemma sum_exp_neg_sq_div_four_le {m σ : ℝ} (hσ1 : 1 ≤ σ) (T : Finset ℤ) :
    ∑ j ∈ T, (1 / σ) * Real.exp (-(((j : ℝ) - m) / σ) ^ 2 / 4) ≤ 10 := by
  have hσ : 0 < σ := by linarith
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2 / 4)
  let φ : ℤ → ℝ := fun j ↦ ((j : ℝ) - m) / σ
  let v : ℝ≥0 := 2
  have hv : v ≠ 0 := by norm_num
  have hg_eq : g = fun u ↦ Real.sqrt (4 * Real.pi) * gaussianPDFReal 0 v u := by
    ext u; dsimp only [g, gaussianPDFReal]; have hv_r : (v : ℝ) = 2 := rfl
    have hpi : 0 < Real.sqrt (4 * Real.pi) := by positivity
    rw [hv_r, show (2 : ℝ) * Real.pi * 2 = 4 * Real.pi by ring,
      show -(u - 0) ^ 2 / (2 * 2) = -u ^ 2 / 4 by ring]; field_simp [hpi.ne']
  obtain ⟨hg_pos, hg_le1, hg_int, hg_tot⟩ :
      (∀ u, 0 < g u) ∧ (∀ u, g u ≤ 1) ∧ Integrable g ∧ ∫ u : ℝ, g u = Real.sqrt (4 * Real.pi) :=
    ⟨fun _ ↦ Real.exp_pos _, fun u ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]),
     by rw [hg_eq]; exact (integrable_gaussianPDFReal 0 v).const_mul _,
     by rw [hg_eq, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]⟩
  have hsqrt_le4 : Real.sqrt (4 * Real.pi) ≤ 4 :=
    (Real.sqrt_le_sqrt (by linarith [Real.pi_le_four] : 4 * Real.pi ≤ 4 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  rcases T.eq_empty_or_nonempty with rfl | hne; · simp
  set a := T.min' hne; set b := T.max' hne
  have hsub : ∑ j ∈ T, (1 / σ) * g (φ j) ≤ ∑ j ∈ Finset.Ico a (b + 1), (1 / σ) * g (φ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Ico.mpr
      ⟨T.min'_le j hj, Int.lt_add_one_iff.mpr (T.le_max' j hj)⟩) fun _ _ _ ↦ by positivity
  set k₀ : ℤ := ⌊m⌋
  have hk₀_le : (k₀ : ℝ) ≤ m := Int.floor_le m
  have hk₀_gt : m < (k₀ : ℝ) + 1 := Int.lt_floor_add_one m
  let lo : ℤ := min a k₀; let hi : ℤ := max (b + 1) (k₀ + 2)
  have hlo_k₀ : lo ≤ k₀ := min_le_right a k₀; have hk₀2_hi : k₀ + 2 ≤ hi := le_max_right _ _
  have hsub2 : ∑ j ∈ Finset.Ico a (b + 1), (1 / σ) * g (φ j) ≤
      ∑ j ∈ Finset.Ico lo hi, (1 / σ) * g (φ j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Ico.mpr
      ⟨le_trans (min_le_left _ _) (Finset.mem_Ico.mp hj).1,
       lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (le_max_left _ _)⟩) fun _ _ _ ↦ by positivity
  obtain ⟨d₁, hd₁⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hlo_k₀)
  obtain ⟨d₂, hd₂⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk₀2_hi)
  have hsplit : ∑ j ∈ Finset.Ico lo hi, (1 / σ) * g (φ j) =
      (∑ j ∈ Finset.Ico lo k₀, (1 / σ) * g (φ j)) +
        ((1 / σ) * g (φ k₀) + (1 / σ) * g (φ (k₀ + 1))) +
        ∑ j ∈ Finset.Ico (k₀ + 2) hi, (1 / σ) * g (φ j) := by
    have hdisj : Disjoint (Finset.Ico lo k₀) (Finset.Ico k₀ hi) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        have := (Finset.mem_Ico.mp hj1).2; have := (Finset.mem_Ico.mp hj2).1; omega
    have hu1 : Finset.Ico lo hi = Finset.Ico lo k₀ ∪ Finset.Ico k₀ hi := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hu2 : Finset.Ico k₀ hi = insert k₀ (Finset.Ico (k₀ + 1) hi) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hu3 : Finset.Ico (k₀ + 1) hi = insert (k₀ + 1) (Finset.Ico (k₀ + 2) hi) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hu1, Finset.sum_union hdisj, hu2,
      Finset.sum_insert (fun hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega),
      hu3, Finset.sum_insert (fun hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega)]
    ring
  have hstep_left (j : ℤ) (hj : j ∈ Finset.Ico lo k₀) :
      (1 / σ) * g (φ j) ≤ ∫ u in (φ j)..(φ (j + 1)), g u := by
    have hj_lt := (Finset.mem_Ico.mp hj).2
    have hj1_le : φ (j + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by have : ((j + 1 : ℤ) : ℝ) ≤ (k₀ : ℝ) := Int.cast_le.mpr (by omega)
          linarith only [this, hk₀_le]) hσ.le
    have hlo_hi : φ j ≤ φ (j + 1) := div_le_div_of_nonneg_right (by push_cast; linarith) hσ.le
    have hconst : (1 / σ) * g (φ j) = ∫ _u in (φ j)..(φ (j + 1)), g (φ j) := by
      dsimp only [φ]; rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast
      field_simp [hσ.ne']; ring
    exact hconst.trans_le (intervalIntegral.integral_mono_on hlo_hi intervalIntegrable_const
      hg_int.intervalIntegrable fun u hu ↦ Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hj1_le]))
  have hstep_right (j : ℤ) (hj : j ∈ Finset.Ico (k₀ + 2) hi) :
      (1 / σ) * g (φ j) ≤ ∫ u in (φ (j - 1))..(φ j), g u := by
    have hj_ge := (Finset.mem_Ico.mp hj).1
    have hj0_ge : 0 ≤ φ (j - 1) := div_nonneg
      (by have : (k₀ : ℝ) + 1 ≤ ((j - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : k₀ + 1 ≤ j - 1)
          linarith only [this, hk₀_gt]) hσ.le
    have hlo_hi : φ (j - 1) ≤ φ j := div_le_div_of_nonneg_right (by push_cast; linarith) hσ.le
    have hconst : (1 / σ) * g (φ j) = ∫ _u in (φ (j - 1))..(φ j), g (φ j) := by
      dsimp only [φ]; rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast
      field_simp [hσ.ne']; ring
    exact hconst.trans_le (intervalIntegral.integral_mono_on hlo_hi intervalIntegrable_const
      hg_int.intervalIntegrable fun u hu ↦ Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2, hj0_ge]))
  have hIco_int (s : ℤ) (d : ℕ) (f : ℤ → ℝ) :
      (∑ j ∈ Finset.Ico s (s + d), f j) = ∑ r ∈ Finset.range d, f (s + r) := by
    refine Finset.sum_bij (fun j _ ↦ (j - s).toNat)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := (Finset.mem_Ico.mp hj₁).1; have h2 := (Finset.mem_Ico.mp hj₂).1; omega)
      (fun r hr ↦ ⟨s + r, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
        by omega⟩)
      (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; congr 1; omega)
  have hleft_tot : ∑ j ∈ Finset.Ico lo k₀, (1 / σ) * g (φ j) ≤ 4 := by
    have h1 := Finset.sum_le_sum hstep_left
    have hIco_eq : ∑ j ∈ Finset.Ico lo k₀, ∫ u in (φ j)..(φ (j + 1)), g u =
        ∑ r ∈ Finset.range d₁, ∫ u in (φ (lo + r))..(φ (lo + (r + 1 : ℕ))), g u := by
      rw [show k₀ = lo + d₁ by omega, hIco_int lo d₁]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show lo + (r : ℤ) + 1 = lo + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [hIco_eq, intervalIntegral.sum_integral_adjacent_intervals
      (a := fun r : ℕ ↦ φ (lo + r)) (n := d₁) (f := g) (fun _ _ ↦ hg_int.intervalIntegrable)] at h1
    have hphi_lo : φ (lo + (0 : ℕ)) ≤ φ (lo + d₁) := div_le_div_of_nonneg_right
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d₁]) hσ.le
    rw [intervalIntegral.integral_of_le hphi_lo] at h1
    exact h1.trans ((setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ (hg_pos u).le)).trans
      (hg_tot.le.trans hsqrt_le4))
  have hright_tot : ∑ j ∈ Finset.Ico (k₀ + 2) hi, (1 / σ) * g (φ j) ≤ 4 := by
    have h1 := Finset.sum_le_sum hstep_right
    have hIco_eq : ∑ j ∈ Finset.Ico (k₀ + 2) hi, ∫ u in (φ (j - 1))..(φ j), g u =
        ∑ r ∈ Finset.range d₂,
          ∫ u in (φ ((k₀ + 1) + r))..(φ ((k₀ + 1) + (r + 1 : ℕ))), g u := by
      rw [show hi = (k₀ + 2) + d₂ by omega, hIco_int (k₀ + 2) d₂]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show k₀ + 2 + (r : ℤ) - 1 = k₀ + 1 + (r : ℤ) by ring,
        show k₀ + 2 + (r : ℤ) = k₀ + 1 + ((r + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [hIco_eq, intervalIntegral.sum_integral_adjacent_intervals
      (a := fun r : ℕ ↦ φ ((k₀ + 1) + r)) (n := d₂) (f := g)
      (fun _ _ ↦ hg_int.intervalIntegrable)] at h1
    have hphi_hi : φ ((k₀ + 1) + (0 : ℕ)) ≤ φ ((k₀ + 1) + d₂) := div_le_div_of_nonneg_right
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d₂]) hσ.le
    rw [intervalIntegral.integral_of_le hphi_hi] at h1
    exact h1.trans ((setIntegral_le_integral hg_int (ae_of_all _ fun u ↦ (hg_pos u).le)).trans
      (hg_tot.le.trans hsqrt_le4))
  have hk₀_le1 : (1 / σ) * g (φ k₀) ≤ 1 :=
    (mul_le_mul (div_le_one_of_le₀ hσ1 hσ.le) (hg_le1 _) (hg_pos _).le zero_le_one).trans_eq
      (one_mul 1)
  have hk₀1_le1 : (1 / σ) * g (φ (k₀ + 1)) ≤ 1 :=
    (mul_le_mul (div_le_one_of_le₀ hσ1 hσ.le) (hg_le1 _) (hg_pos _).le zero_le_one).trans_eq
      (one_mul 1)
  linarith [hsub, hsub2, hsplit, hleft_tot, hk₀_le1, hk₀1_le1, hright_tot]

/-- Eventual parameter, scale, and normalization bounds for a sequence $l_n = n / 2 + O(\sqrt{n})$
under `BLSwapAssump`. -/
theorem discreteNormal_params_eventual {k l : ℕ → ℕ} {lam C : ℝ}
    (hk : BLSwapAssump k lam)
    (hl : ∀ᶠ n : ℕ in atTop, |(l n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n) :
    ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧ 0 < k n ∧ k n < n ∧ 0 < l n ∧ l n < n ∧
      (1 / 4 : ℝ) ≤ (l n : ℝ) / n ∧ (l n : ℝ) / n ≤ 3 / 4 ∧
      (lam / 2 : ℝ) ≤ (k n : ℝ) / n ∧ (k n : ℝ) / n ≤ 3 / 4 ∧
      1 ≤ blSigma n (k n) (l n) ∧
      c₀ * Real.sqrt n ≤ blSigma n (k n) (l n) ∧
      blSigma n (k n) (l n) ≤ Real.sqrt n ∧
      (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k n : ℝ) * ((l n : ℝ) / n))
        (blSigma n (k n) (l n)) (Finset.Icc (0 : ℤ) (k n)) := by
  have ⟨hlam0, hlam12, htend, _, _⟩ := hk
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := discreteNormalNormConst_sub_one_le hk hl
  set c₀ := Real.sqrt ((lam / 2) * (3 / 16) * ((1 / 2 - lam) / 2))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hev_k : ∀ᶠ n : ℕ in atTop,
      (lam / 2 : ℝ) ≤ (k n : ℝ) / n ∧ (k n : ℝ) / n ≤ (lam + 1 / 2) / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp htend) (min (lam / 2) ((1 / 2 - lam) / 2))
      (by positivity)] with n hn
    rw [dist_eq, abs_lt] at hn
    exact ⟨by linarith [min_le_left (lam / 2) ((1 / 2 - lam) / 2)],
      by linarith [min_le_right (lam / 2) ((1 / 2 - lam) / 2)]⟩
  let M : ℕ := max N₁ (Nat.ceil ((4 * |C| + 4) ^ 2) + Nat.ceil ((1 / c₀) ^ 2) +
    Nat.ceil ((2 * C₁) ^ 2) + 16)
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [hev_k, hl, eventually_ge_atTop M] with n ⟨hk_lo, hk_hi⟩ hl_n hnM
  have hn16 : 16 ≤ n := le_trans (by omega : 16 ≤ M) hnM
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hnM
  let n' : ℝ := n; let k' : ℝ := k n; let l' : ℝ := l n
  have hn_pos : 0 < n' := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n' := Real.sqrt_pos.mpr hn_pos
  have hk_hi34 : k' / n' ≤ 3 / 4 := by linarith
  have hM_C : 4 * |C| + 4 ≤ Real.sqrt n' := (Real.sqrt_sq (by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (show Nat.ceil ((4 * |C| + 4) ^ 2) ≤ n by omega))))
  have hM_c₀ : 1 / c₀ ≤ Real.sqrt n' := (Real.sqrt_sq (by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (show Nat.ceil ((1 / c₀) ^ 2) ≤ n by omega))))
  have hM_C₁ : 2 * C₁ ≤ Real.sqrt n' := (Real.sqrt_sq (by positivity)).symm.trans_le
    (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      (show Nat.ceil ((2 * C₁) ^ 2) ≤ n by omega))))
  have hl_bounds : -(n' / 4) ≤ l' - n' / 2 ∧ l' - n' / 2 ≤ n' / 4 := abs_le.mp <| by
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 4 * |C| ≤ Real.sqrt n') hsqrt_pos.le
    rw [Real.mul_self_sqrt hn_pos.le] at h3
    exact hl_n.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt_pos.le).trans (by linarith))
  have hp_lo : (1 / 4 : ℝ) ≤ l' / n' := by rw [le_div_iff₀ hn_pos]; linarith
  have hp_hi : l' / n' ≤ 3 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
  have hkn_lo : (lam / 2) * n' ≤ k' := (le_div_iff₀ hn_pos).mp hk_lo
  have hkn_hi : k' ≤ (3 / 4) * n' := (div_le_iff₀ hn_pos).mp hk_hi34
  have hk_pos : 0 < k' := lt_of_lt_of_le (mul_pos (half_pos hlam0) hn_pos) hkn_lo
  have hkn : k n < n := Nat.cast_lt.mp (by linarith : k' < n')
  have hl0 : 0 < l n := Nat.cast_pos.mp (by linarith [hl_bounds.1, hn_pos] : 0 < l')
  have hln : l n < n := Nat.cast_lt.mp (by linarith [hl_bounds.2, hn_pos] : l' < n')
  have hsig : c₀ * Real.sqrt n' ≤ blSigma n (k n) (l n) := by
    dsimp only [c₀]; rw [← Real.sqrt_mul (by positivity), blSigma_def]
    refine Real.sqrt_le_sqrt ?_
    have hb1 : ((lam / 2) * n') * (3 / 16) ≤ k' * ((l' / n') * (1 - l' / n')) :=
      mul_le_mul hkn_lo (by nlinarith [hp_lo, hp_hi]) (by norm_num) (by positivity)
    have hb2 := mul_le_mul hb1 (by linarith : (1 / 2 - lam) / 2 ≤ 1 - k' / n') (by positivity)
      (mul_nonneg hk_pos.le (mul_nonneg (by linarith [hp_lo]) (by linarith [hp_hi])))
    exact ((by ring : (lam / 2) * (3 / 16) * ((1 / 2 - lam) / 2) * n' =
      (((lam / 2) * n') * (3 / 16)) * ((1 / 2 - lam) / 2)).trans_le hb2).trans_eq (by ring)
  have hsig1 : 1 ≤ blSigma n (k n) (l n) := by
    have h1 : 1 ≤ c₀ * Real.sqrt n' := by
      have := mul_le_mul_of_nonneg_left hM_c₀ hc₀.le; rwa [mul_one_div_cancel hc₀.ne'] at this
    exact h1.trans hsig
  have hsig_le : blSigma n (k n) (l n) ≤ Real.sqrt n' := by
    rw [blSigma_def]; refine Real.sqrt_le_sqrt ?_
    have hp1 : l' / n' ≤ 1 := by linarith
    have hf1 : k' / n' ≤ 1 := by linarith
    have hq : (l' / n') * (1 - l' / n') ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) hp1).trans (by linarith)
    rw [mul_assoc k']; exact ((mul_le_of_le_one_right (by positivity) (by linarith)).trans
      (mul_le_mul (Nat.cast_le.mpr hkn.le) hq (by positivity) hn_pos.le)).trans_eq (mul_one _)
  have hnorm : (1 / 2 : ℝ) ≤ discreteNormalNormConst (k' * (l' / n'))
      (blSigma n (k n) (l n)) (Finset.Icc (0 : ℤ) (k n)) := by
    have herr := hN₁ n hnN₁
    have h1 : C₁ / Real.sqrt n' ≤ 1 / 2 := by rw [div_le_iff₀ hsqrt_pos]; linarith
    linarith [(abs_le.mp herr).1]
  exact ⟨hn16, Nat.cast_pos.mp hk_pos, hkn, hl0, hln, hp_lo, hp_hi, hk_lo, hk_hi34,
    hsig1, hsig, hsig_le, hnorm⟩

/-! ### 2. Region Estimates and Shifted Discrete Normal TV Continuity -/

private lemma discreteNormal_shift_edge_sum_le
    {n k a b : ℕ} {lam c₀ : ℝ} {η : ℤ}
    (hlam0 : 0 < lam) (hc₀ : 0 < c₀)
    (hn16 : 16 ≤ n) (hkn : k < n)
    (hpa_lo : (1 / 4 : ℝ) ≤ (a : ℝ) / n) (hpa_hi : (a : ℝ) / n ≤ 3 / 4)
    (hpb_lo : (1 / 4 : ℝ) ≤ (b : ℝ) / n) (hpb_hi : (b : ℝ) / n ≤ 3 / 4)
    (hfk_lo : (lam / 2 : ℝ) ≤ (k : ℝ) / n)
    (hsiga1 : 1 ≤ blSigma n k a) (hsiga_c₀ : c₀ * Real.sqrt n ≤ blSigma n k a)
    (hsiga_le : blSigma n k a ≤ Real.sqrt n)
    (hna : (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k : ℝ) * ((a : ℝ) / n))
      (blSigma n k a) (Finset.Icc (0 : ℤ) k))
    (hsigb1 : 1 ≤ blSigma n k b) (hsigb_c₀ : c₀ * Real.sqrt n ≤ blSigma n k b)
    (hsigb_le : blSigma n k b ≤ Real.sqrt n)
    (hnb : (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k : ℝ) * ((b : ℝ) / n))
      (blSigma n k b) (Finset.Icc (0 : ℤ) k))
    (hη_le_lam : |(η : ℝ)| ≤ (lam / 16) * (n : ℝ)) :
    let S := Finset.Icc (0 : ℤ) k
    let T := S ∪ S.image (· + η)
    ∑ j ∈ T.filter (fun j : ℤ ↦ ¬ (j ∈ S ∧ j - η ∈ S)),
      |discreteNormalPMF ((k : ℝ) * ((a : ℝ) / n)) (blSigma n k a) S (j - η) -
        discreteNormalPMF ((k : ℝ) * ((b : ℝ) / n)) (blSigma n k b) S j| ≤
      (8 / c₀) * Real.sqrt n * Real.exp (-(lam ^ 2 / 512) * (n : ℝ)) := by
  intro S T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsingle_exp {l₁ : ℕ} {σ₁ N₁ : ℝ} (hpl : (1 / 4 : ℝ) ≤ (l₁ : ℝ) / n)
      (hpl_hi : (l₁ : ℝ) / n ≤ 3 / 4) (hσ_lo : c₀ * Real.sqrt n ≤ σ₁)
      (hσ_hi : σ₁ ≤ Real.sqrt n) (hN_eq : N₁ = discreteNormalNormConst ((k : ℝ) * ((l₁ : ℝ) / n))
        σ₁ S) (hN_lo : (1 / 2 : ℝ) ≤ N₁) {u : ℤ}
      (hu_ge : 0 ≤ u) (hu_le : u ≤ k)
      (hu_edge : u < |η| ∨ (k : ℤ) - |η| < u) :
      discreteNormalPMF ((k : ℝ) * ((l₁ : ℝ) / n)) σ₁ S u ≤
        (2 / (c₀ * Real.sqrt n)) * Real.exp (-(lam ^ 2 / 512) * (n : ℝ)) := by
    have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le (by positivity) hσ_lo
    have hN₁_pos : 0 < N₁ := by linarith
    have huS : u ∈ S := Finset.mem_Icc.mpr ⟨hu_ge, hu_le⟩
    rw [discreteNormalPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd huS h, ← hN_eq]
    have hdist : (lam / 16) * (n : ℝ) ≤ |(u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n)| := by
      have hkn_lo : (lam / 2) * (n : ℝ) ≤ (k : ℝ) := (le_div_iff₀ hn_pos).mp hfk_lo
      rcases hu_edge with hlo | hhi
      · have huR : (u : ℝ) ≤ |(η : ℝ)| := by exact_mod_cast (hlo.le : (u : ℤ) ≤ |η|)
        have hkp : (lam / 8) * (n : ℝ) ≤ (k : ℝ) * ((l₁ : ℝ) / n) :=
          (by ring : (lam / 8) * (n : ℝ) = ((lam / 2) * (n : ℝ)) * (1 / 4 : ℝ)).trans_le
            (mul_le_mul hkn_lo hpl (by norm_num) (Nat.cast_nonneg k))
        have h16 : (lam / 16) * (n : ℝ) ≤ (k : ℝ) * ((l₁ : ℝ) / n) - (u : ℝ) := by linarith
        have hpos_sub : 0 ≤ (k : ℝ) * ((l₁ : ℝ) / n) - (u : ℝ) :=
          (by positivity : 0 ≤ (lam / 16) * (n : ℝ)).trans h16
        rw [abs_sub_comm, abs_of_nonneg hpos_sub]; exact h16
      · have huR : (k : ℝ) - |(η : ℝ)| ≤ (u : ℝ) := by exact_mod_cast (hhi.le : (k : ℤ) - |η| ≤ u)
        have hkp : (lam / 8) * (n : ℝ) ≤ (k : ℝ) * (1 - (l₁ : ℝ) / n) :=
          (by ring : (lam / 8) * (n : ℝ) = ((lam / 2) * (n : ℝ)) * (1 / 4 : ℝ)).trans_le
            (mul_le_mul hkn_lo (by linarith) (by norm_num) (Nat.cast_nonneg k))
        have hid_k : (k : ℝ) * ((l₁ : ℝ) / n) = (k : ℝ) - (k : ℝ) * (1 - (l₁ : ℝ) / n) := by ring
        have h16 : (lam / 16) * (n : ℝ) ≤ (u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n) := by linarith
        have hpos_sub : 0 ≤ (u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n) :=
          (by positivity : 0 ≤ (lam / 16) * (n : ℝ)).trans h16
        rw [abs_of_nonneg hpos_sub]; exact h16
    have hz_ge : (lam / 16) * Real.sqrt n ≤ |((u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n)) / σ₁| := by
      rw [abs_div, abs_of_pos hσ₁_pos, le_div_iff₀ hσ₁_pos]
      calc ((lam / 16) * Real.sqrt n) * σ₁
          ≤ ((lam / 16) * Real.sqrt n) * Real.sqrt n :=
            mul_le_mul_of_nonneg_left hσ_hi (by positivity)
        _ = (lam / 16) * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
        _ ≤ |(u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n)| := hdist
    have hz_sq : (lam ^ 2 / 512) * (n : ℝ) ≤
        (((u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n)) / σ₁) ^ 2 / 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hz_ge 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hn_pos.le] at hsq; linarith
    have hpdf : stdNormalPDF (((u : ℝ) - (k : ℝ) * ((l₁ : ℝ) / n)) / σ₁) ≤
        Real.exp (-(lam ^ 2 / 512) * (n : ℝ)) := by
      rw [stdNormalPDF_eq]
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        (inv_le_one₀ (by positivity)).mpr (Real.sqrt_one ▸ Real.sqrt_le_sqrt
          (by linarith [Real.two_le_pi]))
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hinv).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hden_ge : (1 / 2 : ℝ) * (c₀ * Real.sqrt n) ≤ σ₁ * N₁ :=
      (mul_le_mul hN_lo hσ_lo (by positivity) (by positivity)).trans_eq (mul_comm N₁ σ₁)
    rw [div_div]
    refine (div_le_div₀ (by positivity) hpdf (by positivity) hden_ge).trans_eq ?_
    ring
  have hterm (j : ℤ) (hj : j ∈ T.filter (fun j : ℤ ↦ ¬ (j ∈ S ∧ j - η ∈ S))) :
      |discreteNormalPMF ((k : ℝ) * ((a : ℝ) / n)) (blSigma n k a) S (j - η) -
        discreteNormalPMF ((k : ℝ) * ((b : ℝ) / n)) (blSigma n k b) S j| ≤
        (2 / (c₀ * Real.sqrt n)) * Real.exp (-(lam ^ 2 / 512) * (n : ℝ)) := by
    obtain ⟨hjT, hnot⟩ := Finset.mem_filter.mp hj
    by_cases hjS : j ∈ S
    · have hjη : j - η ∉ S := fun hmem ↦ hnot ⟨hjS, hmem⟩
      have hzero : discreteNormalPMF ((k : ℝ) * ((a : ℝ) / n)) (blSigma n k a) S (j - η) = 0 := by
        rw [discreteNormalPMF_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hjη
      rw [hzero, zero_sub, abs_neg,
        abs_of_nonneg (discreteNormalPMF_nonneg (by linarith) _ _)]
      obtain ⟨hj0, hjk⟩ := Finset.mem_Icc.mp hjS
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hjη
      have hedge : j < |η| ∨ (k : ℤ) - |η| < j := by
        rcases hjη with h1 | h2
        · left; have := le_abs_self η; omega
        · right; have := neg_abs_le η; omega
      exact hsingle_exp hpb_lo hpb_hi hsigb_c₀ hsigb_le rfl hnb hj0 hjk hedge
    · have hj_im : j ∈ S.image (· + η) := (Finset.mem_union.mp hjT).resolve_left hjS
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hj_im
      have hzero : discreteNormalPMF ((k : ℝ) * ((b : ℝ) / n)) (blSigma n k b) S (u + η) = 0 := by
        rw [discreteNormalPMF_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hjS
      have hsub_eq : u + η - η = u := by omega
      rw [hzero, sub_zero, hsub_eq,
        abs_of_nonneg (discreteNormalPMF_nonneg (by linarith) _ _)]
      obtain ⟨hu0, huk⟩ := Finset.mem_Icc.mp huS
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hjS
      have hedge : u < |η| ∨ (k : ℤ) - |η| < u := by
        rcases hjS with h1 | h2
        · left; have := neg_abs_le η; omega
        · right; have := le_abs_self η; omega
      exact hsingle_exp hpa_lo hpa_hi hsiga_c₀ hsiga_le rfl hna hu0 huk hedge
  have hcard : (#(T.filter (fun j : ℤ ↦ ¬ (j ∈ S ∧ j - η ∈ S))) : ℝ) ≤ 4 * (n : ℝ) := by
    have hsub : T.filter (fun j : ℤ ↦ ¬ (j ∈ S ∧ j - η ∈ S)) ⊆ T := Finset.filter_subset _ _
    have hcardT : #T ≤ #S + #S :=
      (Finset.card_union_le _ _).trans (add_le_add (le_refl _) Finset.card_image_le)
    have hcardIcc : (#S : ℝ) = (k : ℝ) + 1 := by
      dsimp only [S]
      rw [Int.card_Icc, show (k : ℤ) + 1 - 0 = ((k + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
      push_cast; ring
    have h1 : (#(T.filter (fun j : ℤ ↦ ¬ (j ∈ S ∧ j - η ∈ S))) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      have h2 := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card hsub).trans hcardT)
      push_cast at h2; linarith
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  have hn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc (4 * (n : ℝ)) * ((2 / (c₀ * Real.sqrt n)) * Real.exp (-(lam ^ 2 / 512) * (n : ℝ)))
      = 4 * (Real.sqrt n * Real.sqrt n) *
          ((2 / (c₀ * Real.sqrt n)) * Real.exp (-(lam ^ 2 / 512) * (n : ℝ))) := by rw [hn_sq]
    _ = (8 / c₀) * Real.sqrt n * Real.exp (-(lam ^ 2 / 512) * (n : ℝ)) := by
          field_simp [hsqrt_pos.ne', hc₀.ne']; ring

private lemma discreteNormal_shift_tail_sum_le
    {n k a b : ℕ} {C K c₀ : ℝ} {η : ℤ}
    (hc₀ : 0 < c₀) (hn16 : 16 ≤ n) (hkn : k < n)
    (ha : |(a : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hb : |(b : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hK_C : 2 * (|C| + 2) ≤ K)
    (hsiga1 : 1 ≤ blSigma n k a) (hsiga_c₀ : c₀ * Real.sqrt n ≤ blSigma n k a)
    (hsiga_le : blSigma n k a ≤ Real.sqrt n)
    (hna : (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k : ℝ) * ((a : ℝ) / n))
      (blSigma n k a) (Finset.Icc (0 : ℤ) k))
    (hsigb1 : 1 ≤ blSigma n k b) (hsigb_c₀ : c₀ * Real.sqrt n ≤ blSigma n k b)
    (hsigb_le : blSigma n k b ≤ Real.sqrt n)
    (hnb : (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k : ℝ) * ((b : ℝ) / n))
      (blSigma n k b) (Finset.Icc (0 : ℤ) k))
    (hη_le_sqrt : |(η : ℝ)| ≤ Real.sqrt n) :
    let S := Finset.Icc (0 : ℤ) k
    let T := S ∪ S.image (· + η)
    ∑ j ∈ (T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
      (fun j : ℤ ↦ ¬ (|(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n)),
      |discreteNormalPMF ((k : ℝ) * ((a : ℝ) / n)) (blSigma n k a) S (j - η) -
        discreteNormalPMF ((k : ℝ) * ((b : ℝ) / n)) (blSigma n k b) S j| ≤
      40 * Real.exp (-K ^ 2 / 16) := by
  intro S T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  set σₐ := blSigma n k a; set σ_b := blSigma n k b
  set μₐ := (k : ℝ) * ((a : ℝ) / n); set μ_b := (k : ℝ) * ((b : ℝ) / n)
  set Na := discreteNormalNormConst μₐ σₐ S; set Nb := discreteNormalNormConst μ_b σ_b S
  have hNa_pos : 0 < Na := by linarith
  have hNb_pos : 0 < Nb := by linarith
  have hK_pos : 0 < K := by linarith [abs_nonneg C]
  set F_tail := (T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
    (fun j : ℤ ↦ ¬ (|(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n))
  have hterm (j : ℤ) (hj : j ∈ F_tail) :
      |discreteNormalPMF μₐ σₐ S (j - η) - discreteNormalPMF μ_b σ_b S j| ≤
        (2 / σₐ) * Real.exp (-K ^ 2 / 16) * Real.exp (-(((j : ℝ) - η - μₐ) / σₐ) ^ 2 / 4) +
          (2 / σ_b) * Real.exp (-K ^ 2 / 16) * Real.exp (-(((j : ℝ) - μ_b) / σ_b) ^ 2 / 4) := by
    obtain ⟨hjB, hnot⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hjS, hjηS⟩ := Finset.mem_filter.mp hjB; push Not at hnot
    have hμb_diff : |μ_b - (k : ℝ) / 2| ≤ |C| * Real.sqrt n := by
      have hid : μ_b - (k : ℝ) / 2 = ((k : ℝ) / n) * ((b : ℝ) - (n : ℝ) / 2) := by
        dsimp only [μ_b]; field_simp [hn_pos.ne']
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul ((div_le_one hn_pos).mpr hk_le_n)
        (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt_pos.le))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hμa_diff : |μₐ + (η : ℝ) - (k : ℝ) / 2| ≤ (|C| + 1) * Real.sqrt n := by
      have hid : μₐ - (k : ℝ) / 2 = ((k : ℝ) / n) * ((a : ℝ) - (n : ℝ) / 2) := by
        dsimp only [μₐ]; field_simp [hn_pos.ne']
      have h1 : |μₐ - (k : ℝ) / 2| ≤ |C| * Real.sqrt n := by
        rw [hid, abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul ((div_le_one hn_pos).mpr hk_le_n)
          (ha.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt_pos.le))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      calc |μₐ + (η : ℝ) - (k : ℝ) / 2| = |(μₐ - (k : ℝ) / 2) + (η : ℝ)| := by ring_nf
        _ ≤ |μₐ - (k : ℝ) / 2| + |(η : ℝ)| := abs_add_le _ _
        _ ≤ |C| * Real.sqrt n + Real.sqrt n := add_le_add h1 hη_le_sqrt
        _ = (|C| + 1) * Real.sqrt n := by ring
    have hzb : K / 2 ≤ |((j : ℝ) - μ_b) / σ_b| := by
      have hd : (K / 2) * Real.sqrt n ≤ |(j : ℝ) - μ_b| := by
        have htri : |(j : ℝ) - (k : ℝ) / 2| ≤ |(j : ℝ) - μ_b| + |μ_b - (k : ℝ) / 2| := by
          simpa [sub_add_sub_cancel] using abs_add_le ((j : ℝ) - μ_b) (μ_b - (k : ℝ) / 2)
        nlinarith
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hsigb_c₀),
        le_div_iff₀ (lt_of_lt_of_le (by positivity) hsigb_c₀)]
      exact (mul_le_mul_of_nonneg_left hsigb_le (by positivity)).trans hd
    have hza : K / 2 ≤ |((j : ℝ) - η - μₐ) / σₐ| := by
      have hd : (K / 2) * Real.sqrt n ≤ |(j : ℝ) - η - μₐ| := by
        have htri : |(j : ℝ) - (k : ℝ) / 2| ≤
            |(j : ℝ) - η - μₐ| + |μₐ + (η : ℝ) - (k : ℝ) / 2| := by
          have heq : ((j : ℝ) - η - μₐ) + (μₐ + (η : ℝ) - (k : ℝ) / 2) = (j : ℝ) - (k : ℝ) / 2 := by
            ring
          simpa [heq] using abs_add_le ((j : ℝ) - η - μₐ) (μₐ + (η : ℝ) - (k : ℝ) / 2)
        nlinarith
      rw [abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hsiga_c₀),
        le_div_iff₀ (lt_of_lt_of_le (by positivity) hsiga_c₀)]
      exact (mul_le_mul_of_nonneg_left hsiga_le (by positivity)).trans hd
    have htail_exp {u : ℝ} (hu : K / 2 ≤ |u|) :
        stdNormalPDF u ≤ Real.exp (-K ^ 2 / 16) * Real.exp (-u ^ 2 / 4) := by
      rw [stdNormalPDF_eq, ← Real.exp_add]
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        (inv_le_one₀ (by positivity)).mpr (Real.sqrt_one ▸ Real.sqrt_le_sqrt
          (by linarith [Real.two_le_pi]))
      have hsq := pow_le_pow_left₀ (by positivity) hu 2; rw [sq_abs] at hsq
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hinv).trans
        (Real.exp_le_exp.mpr (by linarith))
    rw [discreteNormalPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hjηS h,
      discreteNormalPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hjS h, Int.cast_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (div_nonneg (div_nonneg (stdNormalPDF_nonneg _) (by linarith)) hNa_pos.le)]
      have h1 : stdNormalPDF (((j : ℝ) - η - μₐ) / σₐ) / σₐ / Na ≤
          (2 / σₐ) * stdNormalPDF (((j : ℝ) - η - μₐ) / σₐ) := by
        rw [div_le_iff₀ hNa_pos]
        calc stdNormalPDF (((j : ℝ) - η - μₐ) / σₐ) / σₐ
            = (1 / σₐ) * stdNormalPDF (((j : ℝ) - η - μₐ) / σₐ) * 1 := by ring
          _ ≤ (1 / σₐ) * stdNormalPDF (((j : ℝ) - η - μₐ) / σₐ) * (2 * Na) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (one_div_nonneg.mpr (by linarith)) (stdNormalPDF_nonneg _))
          _ = (2 / σₐ) * stdNormalPDF (((j : ℝ) - η - μₐ) / σₐ) * Na := by ring
      exact h1.trans
        ((mul_le_mul_of_nonneg_left (htail_exp hza) (by positivity)).trans_eq (by ring))
    · rw [abs_of_nonneg (div_nonneg (div_nonneg (stdNormalPDF_nonneg _) (by linarith)) hNb_pos.le)]
      have h1 : stdNormalPDF (((j : ℝ) - μ_b) / σ_b) / σ_b / Nb ≤
          (2 / σ_b) * stdNormalPDF (((j : ℝ) - μ_b) / σ_b) := by
        rw [div_le_iff₀ hNb_pos]
        calc stdNormalPDF (((j : ℝ) - μ_b) / σ_b) / σ_b
            = (1 / σ_b) * stdNormalPDF (((j : ℝ) - μ_b) / σ_b) * 1 := by ring
          _ ≤ (1 / σ_b) * stdNormalPDF (((j : ℝ) - μ_b) / σ_b) * (2 * Nb) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (one_div_nonneg.mpr (by linarith)) (stdNormalPDF_nonneg _))
          _ = (2 / σ_b) * stdNormalPDF (((j : ℝ) - μ_b) / σ_b) * Nb := by ring
      exact h1.trans
        ((mul_le_mul_of_nonneg_left (htail_exp hzb) (by positivity)).trans_eq (by ring))
  have hsum_a : ∑ j ∈ F_tail,
      (2 / σₐ) * Real.exp (-K ^ 2 / 16) * Real.exp (-(((j : ℝ) - η - μₐ) / σₐ) ^ 2 / 4) ≤
      20 * Real.exp (-K ^ 2 / 16) := by
    have hrew : ∑ j ∈ F_tail,
        (2 / σₐ) * Real.exp (-K ^ 2 / 16) * Real.exp (-(((j : ℝ) - η - μₐ) / σₐ) ^ 2 / 4) =
        (2 * Real.exp (-K ^ 2 / 16)) *
          ∑ j ∈ F_tail, (1 / σₐ) * Real.exp (-(((j : ℝ) - (μₐ + η)) / σₐ) ^ 2 / 4) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (sum_exp_neg_sq_div_four_le (m := μₐ + η) hsiga1 F_tail)
      (by positivity)).trans_eq (by ring)
  have hsum_b : ∑ j ∈ F_tail,
      (2 / σ_b) * Real.exp (-K ^ 2 / 16) * Real.exp (-(((j : ℝ) - μ_b) / σ_b) ^ 2 / 4) ≤
      20 * Real.exp (-K ^ 2 / 16) := by
    have hrew : ∑ j ∈ F_tail,
        (2 / σ_b) * Real.exp (-K ^ 2 / 16) * Real.exp (-(((j : ℝ) - μ_b) / σ_b) ^ 2 / 4) =
        (2 * Real.exp (-K ^ 2 / 16)) *
          ∑ j ∈ F_tail, (1 / σ_b) * Real.exp (-(((j : ℝ) - μ_b) / σ_b) ^ 2 / 4) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (sum_exp_neg_sq_div_four_le (m := μ_b) hsigb1 F_tail)
      (by positivity)).trans_eq (by ring)
  exact ((Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib).trans (by linarith)

private lemma discreteNormal_shift_mid_sum_le
    {n k a b : ℕ} {C K c₀ C₁ C₂ : ℝ} {η : ℤ}
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hn16 : 16 ≤ n) (hkn : k < n) (ha_le : a ≤ n) (hb_le : b ≤ n) (hK_pos : 0 < K)
    (hb : |(b : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hsiga_c₀ : c₀ * Real.sqrt n ≤ blSigma n k a)
    (hna : (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k : ℝ) * ((a : ℝ) / n))
      (blSigma n k a) (Finset.Icc (0 : ℤ) k))
    (hna_err : |discreteNormalNormConst ((k : ℝ) * ((a : ℝ) / n))
      (blSigma n k a) (Finset.Icc (0 : ℤ) k) - 1| ≤ C₁ / Real.sqrt n)
    (hsigb_c₀ : c₀ * Real.sqrt n ≤ blSigma n k b) (hsigb_le : blSigma n k b ≤ Real.sqrt n)
    (hnb : (1 / 2 : ℝ) ≤ discreteNormalNormConst ((k : ℝ) * ((b : ℝ) / n))
      (blSigma n k b) (Finset.Icc (0 : ℤ) k))
    (hnb_err : |discreteNormalNormConst ((k : ℝ) * ((b : ℝ) / n))
      (blSigma n k b) (Finset.Icc (0 : ℤ) k) - 1| ≤ C₂ / Real.sqrt n) :
    let S := Finset.Icc (0 : ℤ) k
    let T := S ∪ S.image (· + η)
    let M_K := (K + |C| + 1) / c₀
    let C_mid := (4 * K + 4) * (2 / c₀)
    let C_norm := (4 * K + 4) * (4 * (C₁ + C₂) / c₀)
    ∑ j ∈ (T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
      (fun j : ℤ ↦ |(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n),
      |discreteNormalPMF ((k : ℝ) * ((a : ℝ) / n)) (blSigma n k a) S (j - η) -
        discreteNormalPMF ((k : ℝ) * ((b : ℝ) / n)) (blSigma n k b) S j| ≤
      C_mid * ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
        (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
        (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
      C_norm * ((1 : ℝ) / Real.sqrt n) := by
  intro S T M_K C_mid C_norm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn.le
  have ha_le_n : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ha_le
  have hb_le_n : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hb_le
  have hMK_pos : 0 < M_K := by positivity
  set σₐ := blSigma n k a; set σ_b := blSigma n k b
  set μₐ := (k : ℝ) * ((a : ℝ) / n); set μ_b := (k : ℝ) * ((b : ℝ) / n)
  set Na := discreteNormalNormConst μₐ σₐ S; set Nb := discreteNormalNormConst μ_b σ_b S
  have hNa_pos : 0 < Na := by linarith
  have hNb_pos : 0 < Nb := by linarith
  have hσₐ_pos : 0 < σₐ := lt_of_lt_of_le (mul_pos hc₀ hsqrt_pos) hsiga_c₀
  have hσb_pos : 0 < σ_b := lt_of_lt_of_le (mul_pos hc₀ hsqrt_pos) hsigb_c₀
  have hσ_diff : |σₐ - σ_b| ≤ (1 / c₀) * |(a : ℝ) - (b : ℝ)| := by
    have hk_div1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hk_le_n
    have ha_div1 : (a : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr ha_le_n
    have hb_div1 : (b : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hb_le_n
    have hsq_id : σₐ ^ 2 - σ_b ^ 2 =
        ((k : ℝ) / n) * (1 - (k : ℝ) / n) * ((a : ℝ) - (b : ℝ)) *
          (1 - (a : ℝ) / n - (b : ℝ) / n) := by
      dsimp only [σₐ, σ_b]; rw [blSigma_def, blSigma_def]
      have hna_nn : 0 ≤ (k : ℝ) * ((a : ℝ) / n) * (1 - (a : ℝ) / n) * (1 - (k : ℝ) / n) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha_div1)) (sub_nonneg.mpr hk_div1)
      have hnb_nn : 0 ≤ (k : ℝ) * ((b : ℝ) / n) * (1 - (b : ℝ) / n) * (1 - (k : ℝ) / n) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hb_div1)) (sub_nonneg.mpr hk_div1)
      rw [Real.sq_sqrt hna_nn, Real.sq_sqrt hnb_nn]
      field_simp [hn_pos.ne']; ring
    have hsq_le : |σₐ ^ 2 - σ_b ^ 2| ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [hsq_id, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (sub_nonneg.mpr hk_div1)]
      have h1 : ((k : ℝ) / n) * (1 - (k : ℝ) / n) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.mpr hk_div1) hk_div1).trans
          (by linarith [show (0 : ℝ) ≤ (k : ℝ) / n by positivity])
      have h2 : |1 - (a : ℝ) / n - (b : ℝ) / n| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (a : ℝ) / n by positivity,
          show (0 : ℝ) ≤ (b : ℝ) / n by positivity]
      calc ((k : ℝ) / n) * (1 - (k : ℝ) / n) * |(a : ℝ) - (b : ℝ)| *
              |1 - (a : ℝ) / n - (b : ℝ) / n|
          ≤ (1 * |(a : ℝ) - (b : ℝ)|) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2 (abs_nonneg _)
              (by positivity)
        _ = |(a : ℝ) - (b : ℝ)| := by ring
    have hpos_sum : c₀ * Real.sqrt n ≤ σₐ + σ_b := by linarith [mul_pos hc₀ hsqrt_pos]
    have hfac : |σₐ ^ 2 - σ_b ^ 2| = |σₐ - σ_b| * (σₐ + σ_b) := by
      rw [show σₐ ^ 2 - σ_b ^ 2 = (σₐ - σ_b) * (σₐ + σ_b) by ring, abs_mul,
        abs_of_pos (lt_of_lt_of_le (mul_pos hc₀ hsqrt_pos) hpos_sum)]
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt n :=
      (Real.sqrt_one).symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
    rw [one_div_mul_eq_div, le_div_iff₀' hc₀]
    calc c₀ * |σₐ - σ_b| ≤ ((σₐ + σ_b) / Real.sqrt n) * |σₐ - σ_b| :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀ hsqrt_pos).mpr hpos_sum) (abs_nonneg _)
      _ = |σₐ ^ 2 - σ_b ^ 2| / Real.sqrt n := by rw [hfac]; ring
      _ ≤ |(a : ℝ) - (b : ℝ)| / Real.sqrt n := div_le_div_of_nonneg_right hsq_le hsqrt_pos.le
      _ ≤ |(a : ℝ) - (b : ℝ)| := div_le_self (abs_nonneg _) h1_sqrt
  have hinv_σ : |1 / σₐ - 1 / σ_b| ≤ (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (n : ℝ)) := by
    have hrew_inv : 1 / σₐ - 1 / σ_b = (σ_b - σₐ) / (σₐ * σ_b) := by
      field_simp [hσₐ_pos.ne', hσb_pos.ne']
    rw [hrew_inv, abs_div, abs_of_pos (mul_pos hσₐ_pos hσb_pos)]
    have hden : c₀ ^ 2 * (n : ℝ) ≤ σₐ * σ_b := by
      have := mul_le_mul hsiga_c₀ hsigb_c₀ (by positivity) (by positivity)
      calc c₀ ^ 2 * (n : ℝ) = (c₀ * Real.sqrt n) * (c₀ * Real.sqrt n) := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt hn_pos.le]; ring
        _ ≤ σₐ * σ_b := this
    calc |σ_b - σₐ| / (σₐ * σ_b) = |σₐ - σ_b| / (σₐ * σ_b) := by rw [abs_sub_comm]
      _ ≤ ((1 / c₀) * |(a : ℝ) - (b : ℝ)|) / (c₀ ^ 2 * (n : ℝ)) :=
          div_le_div₀ (by positivity) hσ_diff (by positivity) hden
      _ = (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (n : ℝ)) := by field_simp [hc₀.ne', hn_pos.ne']
  have hnorm_diff : |1 / Na - 1 / Nb| ≤ 4 * (C₁ + C₂) / Real.sqrt n := by
    have hrew_n : 1 / Na - 1 / Nb = (Nb - Na) / (Na * Nb) := by
      field_simp [hNa_pos.ne', hNb_pos.ne']
    rw [hrew_n, abs_div, abs_of_pos (mul_pos hNa_pos hNb_pos)]
    have hnum : |Nb - Na| ≤ (C₁ + C₂) / Real.sqrt n := by
      have htri : |Nb - Na| ≤ |Nb - 1| + |Na - 1| := by
        simpa [sub_add_sub_cancel, abs_sub_comm] using abs_add_le (Nb - 1) (1 - Na)
      linarith [show C₁ / Real.sqrt n + C₂ / Real.sqrt n = (C₁ + C₂) / Real.sqrt n by ring]
    have hden : (1 / 4 : ℝ) ≤ Na * Nb := by nlinarith
    calc |Nb - Na| / (Na * Nb) ≤ ((C₁ + C₂) / Real.sqrt n) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 4 * (C₁ + C₂) / Real.sqrt n := by ring
  have hcoeff_diff : |1 / (Na * σₐ) - 1 / (Nb * σ_b)| ≤
      (2 / c₀) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (n : ℝ))) +
        (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ)) := by
    have hsp : 1 / (Na * σₐ) - 1 / (Nb * σ_b) =
        (1 / Na) * (1 / σₐ - 1 / σ_b) + (1 / Na - 1 / Nb) * (1 / σ_b) := by ring
    rw [hsp]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Na)]
      have h1Na : 1 / Na ≤ 2 / c₀ := by
        have h1 : 1 / Na ≤ 2 := by rw [div_le_iff₀ hNa_pos]; linarith
        have h2 : (1 : ℝ) ≤ 1 / c₀ := (one_le_div hc₀).mpr hc₀1
        calc 1 / Na ≤ 2 * 1 := by linarith
          _ ≤ 2 * (1 / c₀) := mul_le_mul_of_nonneg_left h2 zero_le_two
          _ = 2 / c₀ := by ring
      exact mul_le_mul h1Na hinv_σ (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / σ_b)]
      have h1σ : 1 / σ_b ≤ 1 / (c₀ * Real.sqrt n) :=
        one_div_le_one_div_of_le (by positivity) hsigb_c₀
      calc |1 / Na - 1 / Nb| * (1 / σ_b)
          ≤ (4 * (C₁ + C₂) / Real.sqrt n) * (1 / (c₀ * Real.sqrt n)) :=
            mul_le_mul hnorm_diff h1σ (by positivity) (by positivity)
        _ = (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ)) := by
            have hn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            calc (4 * (C₁ + C₂) / Real.sqrt n) * (1 / (c₀ * Real.sqrt n))
                = (4 * (C₁ + C₂) / c₀) * (1 / (Real.sqrt n * Real.sqrt n)) := by ring
              _ = (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ)) := by rw [hn_sq]
  have hterm (j : ℤ) (hj : j ∈ (T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
      (fun j : ℤ ↦ |(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n)) :
      |discreteNormalPMF μₐ σₐ S (j - η) - discreteNormalPMF μ_b σ_b S j| ≤
        (2 / (c₀ * Real.sqrt n)) *
          ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
            (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
            (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
          (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ)) := by
    obtain ⟨hjB, hjW⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hjS, hjηS⟩ := Finset.mem_filter.mp hjB
    set za := ((j : ℝ) - η - μₐ) / σₐ; set zb := ((j : ℝ) - μ_b) / σ_b
    have hμb_diff : |μ_b - (k : ℝ) / 2| ≤ |C| * Real.sqrt n := by
      have hid : μ_b - (k : ℝ) / 2 = ((k : ℝ) / n) * ((b : ℝ) - (n : ℝ) / 2) := by
        dsimp only [μ_b]; field_simp [hn_pos.ne']
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      calc ((k : ℝ) / n) * |(b : ℝ) - (n : ℝ) / 2| ≤ 1 * (|C| * Real.sqrt n) :=
            mul_le_mul ((div_le_one hn_pos).mpr hk_le_n)
              (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt_pos.le))
              (abs_nonneg _) zero_le_one
        _ = |C| * Real.sqrt n := one_mul _
    have hzb_le : |zb| ≤ M_K := by
      have hnum : |(j : ℝ) - μ_b| ≤ (K + |C| + 1) * Real.sqrt n := by
        have htri : |(j : ℝ) - μ_b| ≤ |(j : ℝ) - (k : ℝ) / 2| + |μ_b - (k : ℝ) / 2| := by
          simpa [sub_add_sub_cancel, abs_sub_comm] using
            abs_add_le ((j : ℝ) - (k : ℝ) / 2) ((k : ℝ) / 2 - μ_b)
        linarith
      dsimp only [zb, M_K]; rw [abs_div, abs_of_pos hσb_pos]
      calc |(j : ℝ) - μ_b| / σ_b
          ≤ ((K + |C| + 1) * Real.sqrt n) / (c₀ * Real.sqrt n) :=
            div_le_div₀ (by positivity) hnum (mul_pos hc₀ hsqrt_pos) hsigb_c₀
        _ = (K + |C| + 1) / c₀ := mul_div_mul_right _ _ hsqrt_pos.ne'
    have hza_zb : |za - zb| ≤
        (M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
          (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) := by
      have hid : za - zb = zb * σ_b * (1 / σₐ - 1 / σ_b) +
          (-((η : ℝ) + (μₐ - μ_b))) / σₐ := by
        dsimp only [za, zb]; field_simp [hσₐ_pos.ne', hσb_pos.ne']; ring
      have hμ_ab : |μₐ - μ_b| ≤ |(a : ℝ) - (b : ℝ)| := by
        have hid2 : μₐ - μ_b = ((k : ℝ) / n) * ((a : ℝ) - (b : ℝ)) := by
          dsimp only [μₐ, μ_b]; field_simp [hn_pos.ne']
        rw [hid2, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn_pos).mpr hk_le_n)
      have ht1 : |zb * σ_b * (1 / σₐ - 1 / σ_b)| ≤
          (M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) := by
        rw [abs_mul, abs_mul, abs_of_pos hσb_pos]
        calc |zb| * σ_b * |1 / σₐ - 1 / σ_b|
            ≤ M_K * Real.sqrt n * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (n : ℝ))) :=
              mul_le_mul (mul_le_mul hzb_le hsigb_le (by positivity) hMK_pos.le) hinv_σ
                (abs_nonneg _) (by positivity)
          _ = (M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| *
                (Real.sqrt n / (Real.sqrt n * Real.sqrt n))) := by
              rw [Real.mul_self_sqrt hn_pos.le]; ring
          _ = (M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) := by
              field_simp [hsqrt_pos.ne']
      have ht2 : |(-((η : ℝ) + (μₐ - μ_b))) / σₐ| ≤
          (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) := by
        rw [abs_div, abs_neg, abs_of_pos hσₐ_pos]
        calc |(η : ℝ) + (μₐ - μ_b)| / σₐ
            ≤ (|(η : ℝ)| + |(a : ℝ) - (b : ℝ)|) / (c₀ * Real.sqrt n) :=
              div_le_div₀ (by positivity)
                ((abs_add_le _ _).trans (add_le_add (le_refl _) hμ_ab))
                (by positivity) hsiga_c₀
          _ = (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) := by
              field_simp [hc₀.ne', hsqrt_pos.ne']
      rw [hid]; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hsp_f : |discreteNormalPMF μₐ σₐ S (j - η) - discreteNormalPMF μ_b σ_b S j| ≤
        (2 / (c₀ * Real.sqrt n)) * |za - zb| + |1 / (Na * σₐ) - 1 / (Nb * σ_b)| := by
      rw [discreteNormalPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hjηS h,
        discreteNormalPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd hjS h, Int.cast_sub]
      have hrew : stdNormalPDF za / σₐ / Na - stdNormalPDF zb / σ_b / Nb =
          (1 / (Na * σₐ)) * (stdNormalPDF za - stdNormalPDF zb) +
            (1 / (Na * σₐ) - 1 / (Nb * σ_b)) * stdNormalPDF zb := by ring
      rw [hrew]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : 1 / (Na * σₐ) ≤ 2 / (c₀ * Real.sqrt n) := by
          rw [div_le_div_iff₀ (mul_pos hNa_pos hσₐ_pos) (by positivity)]
          calc 1 * (c₀ * Real.sqrt n) ≤ 1 * σₐ := mul_le_mul_of_nonneg_left hsiga_c₀ zero_le_one
            _ ≤ (2 * Na) * σₐ := mul_le_mul_of_nonneg_right (by linarith) hσₐ_pos.le
            _ = 2 * (Na * σₐ) := by ring
        exact mul_le_mul h1 (abs_stdNormalPDF_sub_le za zb) (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg (stdNormalPDF_nonneg zb)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by
          rw [stdNormalPDF_eq]
          have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
            (inv_le_one₀ (by positivity)).mpr (Real.sqrt_one ▸ Real.sqrt_le_sqrt
              (by linarith [Real.two_le_pi]))
          exact (mul_le_of_le_one_left (Real.exp_pos _).le hinv).trans
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg zb])))
    have hrel : (2 / c₀) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (n : ℝ))) ≤
        (2 / (c₀ * Real.sqrt n)) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) := by
      have hn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      conv_lhs => rw [← hn_sq]
      exact (by field_simp [hc₀.ne', hsqrt_pos.ne'] :
        (2 / c₀) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (Real.sqrt n * Real.sqrt n))) =
        (2 / (c₀ * Real.sqrt n)) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n))).le
    have hza_mul := mul_le_mul_of_nonneg_left hza_zb (by positivity : 0 ≤ 2 / (c₀ * Real.sqrt n))
    calc |discreteNormalPMF μₐ σₐ S (j - η) - discreteNormalPMF μ_b σ_b S j|
        ≤ (2 / (c₀ * Real.sqrt n)) * |za - zb| + |1 / (Na * σₐ) - 1 / (Nb * σ_b)| := hsp_f
      _ ≤ (2 / (c₀ * Real.sqrt n)) *
            ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
              (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
          ((2 / c₀) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / (n : ℝ))) +
            (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ))) := add_le_add hza_mul hcoeff_diff
      _ ≤ (2 / (c₀ * Real.sqrt n)) *
            ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
              (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
          ((2 / (c₀ * Real.sqrt n)) * ((1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
            (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ))) :=
          add_le_add (le_refl _) (add_le_add hrel (le_refl _))
      _ = (2 / (c₀ * Real.sqrt n)) *
            ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
              (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
              (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
            (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ)) := by ring
  have hcard_win : (#((T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
      (fun j : ℤ ↦ |(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n)) : ℝ) ≤
      (4 * K + 4) * Real.sqrt n := by
    set lo : ℤ := ⌈(k : ℝ) / 2 - K * Real.sqrt n⌉
    set hi : ℤ := ⌊(k : ℝ) / 2 + K * Real.sqrt n⌋
    have hsub : (T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
        (fun j : ℤ ↦ |(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n) ⊆ Finset.Icc lo hi := fun j hj ↦ by
      have hjW := (Finset.mem_filter.mp hj).2; rw [abs_le] at hjW
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
    rcases lt_or_ge hi lo with hlt | hle
    · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (not_le.mpr hlt)
      have h0 : #((T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
          (fun j : ℤ ↦ |(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n)) = 0 :=
        Finset.card_eq_zero.mpr (Finset.subset_empty.mp (hemp ▸ hsub))
      rw [h0]; simp only [CharP.cast_eq_zero]; positivity
    · have hcard1 : (#((T.filter (fun j : ℤ ↦ j ∈ S ∧ j - η ∈ S)).filter
          (fun j : ℤ ↦ |(j : ℝ) - (k : ℝ) / 2| ≤ K * Real.sqrt n)) : ℝ) ≤
          (hi : ℝ) - (lo : ℝ) + 1 := by
        have hc := Nat.cast_le (α := ℝ).mpr
          ((Finset.card_le_card hsub).trans_eq (Int.card_Icc lo hi))
        have htoNat : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
          have h1 : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg (by omega)
          have h2 : (((hi + 1 - lo).toNat : ℤ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
            exact_mod_cast h1
          push_cast at h2; linarith
        linarith
      have hhi_le : (hi : ℝ) ≤ (k : ℝ) / 2 + K * Real.sqrt n := Int.floor_le _
      have hlo_ge : (k : ℝ) / 2 - K * Real.sqrt n ≤ (lo : ℝ) := Int.le_ceil _
      have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n :=
        (Real.sqrt_one).symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
      linarith
  have hprod_bound : ((4 * K + 4) * Real.sqrt n) *
      ((2 / (c₀ * Real.sqrt n)) *
        ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
          (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
          (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
        (4 * (C₁ + C₂) / c₀) * (1 / (n : ℝ))) =
      C_mid * ((M_K / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
        (1 / c₀) * (|(η : ℝ)| / Real.sqrt n + |(a : ℝ) - (b : ℝ)| / Real.sqrt n) +
        (1 / c₀ ^ 3) * (|(a : ℝ) - (b : ℝ)| / Real.sqrt n)) +
      C_norm * ((1 : ℝ) / Real.sqrt n) := by
    have hn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    dsimp only [C_mid, C_norm]; rw [← hn_sq]
    field_simp [hsqrt_pos.ne', hc₀.ne']
    rw [Real.sqrt_sq hsqrt_pos.le]; ring_nf
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hcard_win (by positivity)).trans_eq hprod_bound

/-- Shifted discrete normal total variation continuity: if $a_n, b_n = n/2 + O(\sqrt{n})$,
$|a_n - b_n| = o(\sqrt{n})$, and $\eta_n = o(\sqrt{n})$, then
$\|\mu_{\eta_n + Z_a} - \mu_{Z_b}\|_{\mathrm{TV}} \to 0$. -/
theorem discreteNormal_shift_tv_tendsto_zero {k a b : ℕ → ℕ} {lam C : ℝ}
    (hk : BLSwapAssump k lam)
    (ha : ∀ᶠ n : ℕ in atTop, |(a n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hb : ∀ᶠ n : ℕ in atTop, |(b n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hab : Tendsto (fun n : ℕ ↦ |(a n : ℝ) - (b n : ℝ)| / Real.sqrt n) atTop (𝓝 0))
    {η : ℕ → ℤ}
    (hη : Tendsto (fun n : ℕ ↦ |(η n : ℝ)| / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      let S := Finset.Icc (0 : ℤ) (k n)
      (1 / 2 : ℝ) * ∑ j ∈ S ∪ S.image (· + η n),
        |discreteNormalPMF ((k n : ℝ) * ((a n : ℝ) / n)) (blSigma n (k n) (a n)) S (j - η n) -
          discreteNormalPMF ((k n : ℝ) * ((b n : ℝ) / n)) (blSigma n (k n) (b n)) S j|)
      atTop (𝓝 0) := by
  have hlam0 : 0 < lam := hk.1
  have hlam12 : lam < 1 / 2 := hk.2.1
  obtain ⟨cₐ, hcₐ, hev_a⟩ := discreteNormal_params_eventual hk ha
  obtain ⟨c_b, hc_b, hev_b⟩ := discreteNormal_params_eventual hk hb
  set c₀ := min cₐ c_b; have hc₀ : 0 < c₀ := lt_min hcₐ hc_b
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hK_lim : Tendsto (fun K : ℝ ↦ 40 * Real.exp (-K ^ 2 / 16)) atTop (𝓝 0) := by
    have hsq := (tendsto_id.atTop_mul_atTop₀ tendsto_id).congr (fun x : ℝ ↦ (sq x).symm)
    have hdiv : Tendsto (fun K : ℝ ↦ K ^ 2 / 16) atTop atTop := hsq.atTop_div_const (by norm_num)
    have h1 : Tendsto (fun K : ℝ ↦ -(K ^ 2 / 16)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hdiv
    simpa [neg_div] using (tendsto_const_nhds (x := (40 : ℝ))).mul (Real.tendsto_exp_atBot.comp h1)
  obtain ⟨K, hK_ge, hK_tail⟩ := ((eventually_ge_atTop (max (2 * (|C| + 2)) 4)).and
    (hK_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)))).exists
  have hK_C : 2 * (|C| + 2) ≤ K := le_trans (le_max_left _ _) hK_ge
  have hK_4 : 4 ≤ K := le_trans (le_max_right _ _) hK_ge; have hK_pos : 0 < K := by linarith
  have hlim_sym : Tendsto (fun n : ℕ ↦
      (8 / c₀) * Real.sqrt n * Real.exp (-(lam ^ 2 / 512) * (n : ℝ))) atTop (𝓝 0) := by
    have h_exp : Tendsto (fun n : ℕ ↦
        ((lam ^ 2 / 512) * (n : ℝ)) ^ 1 * Real.exp (-((lam ^ 2 / 512) * (n : ℝ)))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
    have h_mul : Tendsto (fun n : ℕ ↦
        ((8 / c₀) * (lam ^ 2 / 512)⁻¹) *
          (((lam ^ 2 / 512) * (n : ℝ)) ^ 1 * Real.exp (-((lam ^ 2 / 512) * (n : ℝ)))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (8 / c₀) * (lam ^ 2 / 512)⁻¹)).mul h_exp
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h_mul))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1; nlinarith)).trans_eq
        (Real.sqrt_sq hn_pos.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 8 / c₀)
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
    rw [pow_one, neg_mul]; field_simp [hlam0.ne']
  set M_K := (K + |C| + 1) / c₀
  obtain ⟨C₁, hC₁, N₁, hN₁⟩ := discreteNormalNormConst_sub_one_le hk ha
  obtain ⟨C₂, hC₂, N₂, hN₂⟩ := discreteNormalNormConst_sub_one_le hk hb
  set C_mid := (4 * K + 4) * (2 / c₀); set C_norm := (4 * K + 4) * (4 * (C₁ + C₂) / c₀)
  have hmid_lim : Tendsto (fun n : ℕ ↦
      C_mid * ((M_K / c₀ ^ 3) * (|(a n : ℝ) - (b n : ℝ)| / Real.sqrt n) +
        (1 / c₀) * (|(η n : ℝ)| / Real.sqrt n + |(a n : ℝ) - (b n : ℝ)| / Real.sqrt n) +
        (1 / c₀ ^ 3) * (|(a n : ℝ) - (b n : ℝ)| / Real.sqrt n)) +
      C_norm * ((1 : ℝ) / Real.sqrt n)) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := M_K / c₀ ^ 3)).mul hab).add
      (((tendsto_const_nhds (x := 1 / c₀)).mul (hη.add hab)).add
        ((tendsto_const_nhds (x := 1 / c₀ ^ 3)).mul hab))
    have hinv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hcomb := ((tendsto_const_nhds (x := C_mid)).mul h1).add
      ((tendsto_const_nhds (x := C_norm)).mul hinv_lim)
    simpa only [mul_zero, add_zero] using hcomb.congr fun n ↦ by ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_a.and (hev_b.and (ha.and (hb.and
    ((eventually_ge_atTop (max N₁ N₂)).and
      ((hη.eventually (Iio_mem_nhds (by positivity : 0 < min 1 (lam / 16)))).and
        ((hlim_sym.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).and
          (hmid_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))))))))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hn16, _, hkn, _, ha_lt, hpa_lo, hpa_hi, hfk_lo, _, hsiga1, hsiga, hsiga_le, hna⟩,
    ⟨_, _, _, _, hb_lt, hpb_lo, hpb_hi, _, _, hsigb1, hsigb, hsigb_le, hnb⟩,
    ha_n, hb_n, hn12, hη_sm, hsym_lt, hmid_lt⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsiga_c₀ : c₀ * Real.sqrt n ≤ blSigma n (k n) (a n) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt_pos.le).trans hsiga
  have hsigb_c₀ : c₀ * Real.sqrt n ≤ blSigma n (k n) (b n) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hsqrt_pos.le).trans hsigb
  have hc₀1 : c₀ ≤ 1 := by
    have hmul_le : c₀ * Real.sqrt n ≤ 1 * Real.sqrt n :=
      (hsiga_c₀.trans hsiga_le).trans_eq (one_mul _).symm
    exact le_of_mul_le_mul_right hmul_le hsqrt_pos
  have hη_le_sqrt : |(η n : ℝ)| ≤ Real.sqrt n := by
    have h1 := lt_of_lt_of_le hη_sm (min_le_left _ _)
    rw [div_lt_iff₀ hsqrt_pos] at h1; linarith
  have hη_le_lam : |(η n : ℝ)| ≤ (lam / 16) * (n : ℝ) := by
    have h1 := lt_of_lt_of_le hη_sm (min_le_right _ _)
    rw [div_lt_iff₀ hsqrt_pos] at h1
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega); nlinarith)).trans_eq
        (Real.sqrt_sq hn_pos.le)
    calc |(η n : ℝ)| ≤ (lam / 16) * Real.sqrt n := h1.le
      _ ≤ (lam / 16) * (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  set S := Finset.Icc (0 : ℤ) (k n); set T := S ∪ S.image (· + η n)
  let f : ℤ → ℝ := fun j ↦
    |discreteNormalPMF ((k n : ℝ) * ((a n : ℝ) / n)) (blSigma n (k n) (a n)) S (j - η n) -
      discreteNormalPMF ((k n : ℝ) * ((b n : ℝ) / n)) (blSigma n (k n) (b n)) S j|
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _))]
  let P_both : ℤ → Prop := fun j ↦ j ∈ S ∧ j - η n ∈ S
  let P_win : ℤ → Prop := fun j ↦ |(j : ℝ) - (k n : ℝ) / 2| ≤ K * Real.sqrt n
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not T P_both f).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not (T.filter P_both) P_win f).symm
  have hsum_sym : ∑ j ∈ T.filter (fun j : ℤ ↦ ¬ P_both j), f j < ε / 4 :=
    (discreteNormal_shift_edge_sum_le hlam0 hc₀ hn16 hkn hpa_lo hpa_hi hpb_lo hpb_hi hfk_lo
      hsiga1 hsiga_c₀ hsiga_le hna hsigb1 hsigb_c₀ hsigb_le hnb hη_le_lam).trans_lt hsym_lt
  have hsum_tail : ∑ j ∈ (T.filter P_both).filter (fun j : ℤ ↦ ¬ P_win j), f j < ε / 4 :=
    (discreteNormal_shift_tail_sum_le hc₀ hn16 hkn ha_n hb_n hK_C
      hsiga1 hsiga_c₀ hsiga_le hna hsigb1 hsigb_c₀ hsigb_le hnb hη_le_sqrt).trans_lt hK_tail
  have hsum_mid : ∑ j ∈ (T.filter P_both).filter P_win, f j < ε / 4 :=
    (discreteNormal_shift_mid_sum_le hc₀ hc₀1 hC₁ hC₂ hn16 hkn ha_lt.le hb_lt.le hK_pos hb_n
      hsiga_c₀ hna (hN₁ n (le_trans (le_max_left _ _) hn12))
      hsigb_c₀ hsigb_le hnb (hN₂ n (le_trans (le_max_right _ _) hn12))).trans_lt hmid_lt
  have hsum_tot : ∑ j ∈ T, f j < 3 * (ε / 4) := by
    calc ∑ j ∈ T, f j
        = ∑ j ∈ T.filter P_both, f j + ∑ j ∈ T.filter (fun j : ℤ ↦ ¬ P_both j), f j := hsplit1
      _ = (∑ j ∈ (T.filter P_both).filter P_win, f j +
            ∑ j ∈ (T.filter P_both).filter (fun j : ℤ ↦ ¬ P_win j), f j) +
          ∑ j ∈ T.filter (fun j : ℤ ↦ ¬ P_both j), f j := by rw [hsplit2]
      _ < (ε / 4 + ε / 4) + ε / 4 := add_lt_add (add_lt_add hsum_mid hsum_tail) hsum_sym
      _ = 3 * (ε / 4) := by ring
  linarith

end Papers.arxiv_2203_08647
