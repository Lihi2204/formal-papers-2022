module

public import Papers.arxiv_2209_12294.PropositionFour
public import Papers.arxiv_2209_12294.TrigPoly

/-!
# Bounded Inverse Measure Operator `A_u⁻¹` and Exact Norms (`Proposition 5`)

Constructs the discrete regular Borel measure
$$\mu = \sum_{m=-N+1}^{N} \tau_m \, \delta_{\pi m / N} \in M(\mathbb{T})$$
for `Proposition 5` and establishes that convolution with $\mu$ provides the bounded two-sided
inverse $A_u^{-1}(s) = s * \mu$ on $T_N^p$ with exact operator, total-variation, and coefficient
norms
$$\|A_u^{-1}\|_{T_N^p} = \|\mu\|_{M(\mathbb{T})} = \sum_{m=-N+1}^N |\tau_m| =
  \frac{1}{\widehat{u}(N)}.$$

## Main declarations

* `Papers.arxiv_2209_12294.invDiracMeasure`: the discrete complex regular Borel measure
  $\mu = \sum_{m=-N+1}^N \tau_m \delta_{\pi m / N}$ in $M(\mathbb{T})$.
* `Papers.arxiv_2209_12294.fourierMeasure_invDiracMeasure`,
  `Papers.arxiv_2209_12294.norm_invDiracMeasure`: exact Fourier transform
  $\widehat{\mu}(k) = p_u(k)$ and total-variation norm
  $\|\mu\|_{M(\mathbb{T})} = \sum_{m=-N+1}^N |\tau_m| = \widehat{u}(N)^{-1}$.
* `Papers.arxiv_2209_12294.norm_measureConvCLM_invDiracMeasure`: exact operator norm
  $\|M_\mu\|_{T_N^p \to T_N^p} = \widehat{u}(N)^{-1}$ for every $1 \le p \le \infty$.
* `Papers.arxiv_2209_12294.proposition_five`, `Papers.arxiv_2209_12294.proposition_five_real`:
  Proposition 5 in full $1 \le p \le \infty$ and conjugate real-exponent $1/p + 1/q = 1$ forms.
* `Papers.arxiv_2209_12294.proposition_four_five_nonvacuous`: non-degenerate joint-hypothesis
  witness for Propositions 4 and 5.
-/

public section

namespace Papers.arxiv_2209_12294

open scoped ENNReal Real
open MeasureTheory

/-- The discrete complex regular Borel measure
`μ = ∑_{m=-N+1}^N τ_m δ_{π m / N}` in `M(𝕋)`. -/
noncomputable def invDiracMeasure (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) :
    VectorMeasure.regularSubmodule (AddCircle (2 * Real.pi)) ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
    (tauCoeff N u m : ℂ) •
      VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ)
        ((Real.pi * m / N : ℝ) : AddCircle (2 * Real.pi))

/-- Definitional formula for `invDiracMeasure`. -/
theorem invDiracMeasure_def (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) :
    invDiracMeasure N u =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
        (tauCoeff N u m : ℂ) •
          VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ)
            ((Real.pi * m / N : ℝ) : AddCircle (2 * Real.pi)) := by
  rfl

/-- The `2N` points `π * m / N` for `m ∈ [-N + 1, N]` represent distinct points on
`AddCircle (2 * π)`. -/
theorem injOn_pi_mul_div {N : ℕ} (hN : 0 < N) :
    Set.InjOn (fun m : ℤ ↦ ((Real.pi * m / N : ℝ) : AddCircle (2 * Real.pi)))
      (Finset.Icc (-(N : ℤ) + 1) N : Set ℤ) := by
  intro m₁ hm₁ m₂ hm₂ h_eq
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem : ∀ m ∈ (Finset.Icc (-(N : ℤ) + 1) N : Set ℤ),
      Real.pi * m / N ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    have hm_gt : -(N : ℝ) < m := by exact_mod_cast (by omega : -(N : ℤ) < m)
    have hm_le : (m : ℝ) ≤ N := by exact_mod_cast hm.2
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    · rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, div_le_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
  have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hmem m₁ hm₁) (hmem m₂ hm₂)).mp h_eq
  have hm_real : (m₁ : ℝ) = (m₂ : ℝ) := by
    have hmul : Real.pi * (m₁ : ℝ) = Real.pi * (m₂ : ℝ) := by
      have h1 := congrArg (· * (N : ℝ)) hreal
      simpa only [div_mul_cancel₀ _ hN_pos.ne'] using h1
    exact mul_left_cancel₀ Real.pi_ne_zero hmul
  exact_mod_cast hm_real

private lemma coe_invDiracMeasure (N : ℕ) (u : AddCircle (2 * Real.pi) → ℝ) :
    (invDiracMeasure N u : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N,
        (tauCoeff N u m : ℂ) •
          (VectorMeasure.regularSubmodule.dirac (X := AddCircle (2 * Real.pi)) (𝕜 := ℂ)
            ((Real.pi * m / N : ℝ) : AddCircle (2 * Real.pi)) :
            VectorMeasure (AddCircle (2 * Real.pi)) ℂ) := by
  simp [invDiracMeasure_def]

/-- At every integer frequency `k`, `fourierMeasure (invDiracMeasure N u) k` agrees with
`trigSumPu N (tauCoeff N u) k`. -/
theorem fourierMeasure_invDiracMeasure {N : ℕ} (hN : 0 < N)
    (u : AddCircle (2 * Real.pi) → ℝ) (k : ℤ) :
    fourierMeasure (invDiracMeasure N u : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k =
      trigSumPu N (tauCoeff N u) k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [coe_invDiracMeasure, fourierMeasure_sum_dirac_int, trigSumPu_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  rw [fourier_coe_apply]
  push_cast
  field_simp [hpi_ne, hN_ne]

/-- For `N > 0`, `1 ≤ q ≤ ∞`, nonzero continuous nonnegative even `u` supported in
`[-π/(2N), π/(2N)]`, and `k ∈ [-N, N]`, `fourierMeasure (invDiracMeasure N u) k = (û(k))⁻¹`. -/
theorem fourierMeasure_invDiracMeasure_eq_inv {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N)))
    {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    fourierMeasure (invDiracMeasure N u : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k =
      (fourierTorus (fun t ↦ (u t : ℂ)) k)⁻¹ := by
  rw [fourierMeasure_invDiracMeasure hN u k]
  exact trigSumPu_eval_int hN hq hu_ne hu_nn hu_even hu_supp hk

/-- Exact coefficient `ℓ¹` sum identity: `∑_{m=-N+1}^N |τ_m| = (uHatReal N u N)⁻¹`. -/
theorem sum_abs_tauCoeff_eq_inv_uHatReal {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| = (uHatReal N u N)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have h_abs : ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, (-1 : ℝ) ^ m * tauCoeff N u m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpos := sign_tauCoeff hN hq hu_ne hu_nn hu_even hu_supp m
    rw [← abs_of_pos hpos, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [h_abs]
  apply Complex.ofReal_injective
  push_cast
  have hpu := trigSumPu_eval_int hN hq hu_ne hu_nn hu_even hu_supp
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [fourierTorus_eq_uHatReal hN hu_even hu_supp (N : ℤ)] at hpu
  simp only [Int.cast_natCast] at hpu
  have h_sum_c : (∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, (-1 : ℂ) ^ m * (tauCoeff N u m : ℂ)) =
      trigSumPu N (tauCoeff N u) N := by
    rw [trigSumPu_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm ((-1 : ℂ) ^ m)]
    congr 1
    push_cast
    have harg : -Complex.I * (Real.pi : ℂ) * (m : ℂ) * (N : ℂ) / (N : ℂ) =
        ((-m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hN_ne]
    rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow,
      show (-1 : ℂ)⁻¹ = -1 by norm_num]
  rw [h_sum_c, hpu]

/-- Exact total-variation norm of `invDiracMeasure N u`:
`‖μ‖ = ∑_{m=-N+1}^N |τ_m| = (uHatReal N u N)⁻¹`. -/
theorem norm_invDiracMeasure {N : ℕ} (hN : 0 < N) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ‖invDiracMeasure N u‖ = ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| ∧
      ‖invDiracMeasure N u‖ = (uHatReal N u N)⁻¹ := by
  have hnorm : ‖invDiracMeasure N u‖ =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| := by
    rw [invDiracMeasure_def, norm_sum_dirac_regularSubmodule _ _ _ (injOn_pi_mul_div hN)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact ⟨hnorm, hnorm.trans (sum_abs_tauCoeff_eq_inv_uHatReal hN hq hu_ne hu_nn hu_even hu_supp)⟩

/-- Exact operator norm on `T_N^p` for `1 ≤ p ≤ ∞`:
`‖measureConvCLM N p (invDiracMeasure N u)‖ = (uHatReal N u N)⁻¹`. -/
theorem norm_measureConvCLM_invDiracMeasure {N : ℕ} (hN : 0 < N) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    ‖measureConvCLM N p (invDiracMeasure N u)‖ = (uHatReal N u N)⁻¹ := by
  refine le_antisymm ?_ ?_
  · have hle := norm_measureConvCLM_sum_dirac_le (Finset.Icc (-(N : ℤ) + 1) N)
      (fun m ↦ (tauCoeff N u m : ℂ))
      (fun m ↦ ((Real.pi * m / N : ℝ) : AddCircle (2 * Real.pi))) N p
    rw [← invDiracMeasure_def] at hle
    refine hle.trans_eq ?_
    calc ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, ‖(tauCoeff N u m : ℂ)‖
        = ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs]
      _ = (uHatReal N u N)⁻¹ :=
            sum_abs_tauCoeff_eq_inv_uHatReal hN hq hu_ne hu_nn hu_even hu_supp
  · have hN_mem : (N : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    let eN : trigPolyLp N p :=
      trigPolyToLp N p ⟨fourier (T := 2 * Real.pi) N, fourier_mem_trigPolySubmodule hN_mem⟩
    have heN_ne : eN ≠ 0 := by
      intro h0
      have hsub : (⟨fourier (T := 2 * Real.pi) N, fourier_mem_trigPolySubmodule hN_mem⟩ :
          trigPolySubmodule N) = 0 := (trigPolyToLp N p).injective (h0.trans (map_zero _).symm)
      have hfn : fourier (T := 2 * Real.pi) N (0 : AddCircle (2 * Real.pi)) = 0 :=
        congrArg (fun x : trigPolySubmodule N ↦ (x : C(AddCircle (2 * Real.pi), ℂ)) 0) hsub
      simp at hfn
    have heN_pos : 0 < ‖eN‖ := norm_pos_iff.mpr heN_ne
    have happly := measureConvCLM_apply_fourier N p (invDiracMeasure N u) hN_mem
    have hval : fourierMeasure (invDiracMeasure N u : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)
        (N : ℤ) = (((uHatReal N u N)⁻¹ : ℝ) : ℂ) := by
      rw [fourierMeasure_invDiracMeasure_eq_inv hN hq hu_ne hu_nn hu_even hu_supp hN_mem,
        fourierTorus_eq_uHatReal hN hu_even hu_supp (N : ℤ), Complex.ofReal_inv]
      simp only [Int.cast_natCast]
    have hnorm_eq : ‖measureConvCLM N p (invDiracMeasure N u) eN‖ =
        (uHatReal N u N)⁻¹ * ‖eN‖ := by
      rw [happly, hval, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
      exact inv_pos.mpr (uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp
        ⟨by linarith [show (0 : ℝ) < N from Nat.cast_pos.mpr hN], le_rfl⟩)
    have hle_op := (measureConvCLM N p (invDiracMeasure N u)).le_opNorm eN
    rw [hnorm_eq] at hle_op
    exact le_of_mul_le_mul_right hle_op heN_pos

/-- Bounded two-sided inverse convolution measure operator on `T_N^p` for general `1 ≤ p ≤ ∞`
and `1 ≤ q ≤ ∞`: for positive integer `N` and nonzero continuous nonnegative even `u` supported
in `[-π/(2N), π/(2N)]`, `measureConvCLM N p (invDiracMeasure N u)` is the two-sided inverse of
`convCLM N p u` on `T_N^p`, acts pointwise by `s * μ`, and satisfies
`‖A_u⁻¹‖ = ‖μ‖ = ∑ |τ_m| = (û(N))⁻¹`. -/
theorem proposition_five {N : ℕ} (hN : 0 < N) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) q (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    let hu_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (u t : ℂ))
        (volume : Measure (AddCircle (2 * Real.pi))) :=
      (Complex.continuous_ofReal.comp u.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let μ := invDiracMeasure N u
    (measureConvCLM N p μ).comp (convCLM N p (fun t ↦ (u t : ℂ)) hu_int) =
        ContinuousLinearMap.id ℂ (trigPolyLp N p) ∧
      (convCLM N p (fun t ↦ (u t : ℂ)) hu_int).comp (measureConvCLM N p μ) =
        ContinuousLinearMap.id ℂ (trigPolyLp N p) ∧
      (∀ (s : trigPolySubmodule N) (x : AddCircle (2 * Real.pi)),
        ((trigPolyToLp N p).symm (measureConvCLM N p μ (trigPolyToLp N p s)) :
            C(AddCircle (2 * Real.pi), ℂ)) x =
          ∫ᵛ t, (s : C(AddCircle (2 * Real.pi), ℂ)) (x - t)
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)]) ∧
      ‖measureConvCLM N p μ‖ = ‖μ‖ ∧
      ‖μ‖ = ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| ∧
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| = (uHatReal N u N)⁻¹ ∧
      ((uHatReal N u N : ℝ)⁻¹ : ℂ) = (fourierTorus (fun t ↦ (u t : ℂ)) N)⁻¹ := by
  intro hu_int μ
  have hinv_k : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      fourierMeasure (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ) k *
        fourierTorus (fun t ↦ (u t : ℂ)) k = 1 := by
    intro k hk
    rw [fourierMeasure_invDiracMeasure_eq_inv hN hq hu_ne hu_nn hu_even hu_supp hk]
    have hpos : 0 < uHatReal N u k := uHatReal_pos hN hq hu_ne hu_nn hu_even hu_supp (by
      have hk' := Finset.mem_Icc.mp hk
      exact ⟨by exact_mod_cast hk'.1, by exact_mod_cast hk'.2⟩)
    have hne : fourierTorus (fun t ↦ (u t : ℂ)) k ≠ 0 := by
      rw [fourierTorus_eq_uHatReal hN hu_even hu_supp k]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    exact inv_mul_cancel₀ hne
  obtain ⟨hc1, hc2⟩ := measureConvCLM_comp_convCLM_eq_id p hu_int hinv_k
  have hnorm_clm := norm_measureConvCLM_invDiracMeasure hN p hq hu_ne hu_nn hu_even hu_supp
  obtain ⟨hnorm_mu, hnorm_mu_inv⟩ := norm_invDiracMeasure hN hq hu_ne hu_nn hu_even hu_supp
  have hsum_inv := sum_abs_tauCoeff_eq_inv_uHatReal hN hq hu_ne hu_nn hu_even hu_supp
  refine ⟨hc1, hc2, ?_, hnorm_clm.trans hnorm_mu_inv.symm, hnorm_mu, hsum_inv, ?_⟩
  · intro s x
    rw [measureConvCLM_apply_trigPolyToLp, (trigPolyToLp N p).symm_apply_apply,
      coe_measureConvTrigPoly_apply, measureConvTorus_def]
  · rw [fourierTorus_eq_uHatReal hN hu_even hu_supp (N : ℝ)]

/-- Bounded two-sided inverse convolution measure operator on `T_N^p` for positive real conjugate
exponents `p, q > 0` with `1 / p + 1 / q = 1`: for positive integer `N` and nonzero continuous
nonnegative even `u ∈ L^q(𝕋)` supported in `[-π/(2N), π/(2N)]`,
`measureConvCLM N (ENNReal.ofReal p) (invDiracMeasure N u)` is the two-sided bounded inverse of
`convCLM N (ENNReal.ofReal p) u` on `T_N^p`, acts pointwise by `s * μ`, and satisfies
`‖A_u⁻¹‖ = ‖μ‖ = ∑ |τ_m| = (û(N))⁻¹`. -/
theorem proposition_five_real {N : ℕ} (hN : 0 < N) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / p + 1 / q = 1) {u : C(AddCircle (2 * Real.pi), ℝ)}
    (hu_ne : eLpNorm (⇑u) (ENNReal.ofReal q) (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0)
    (hu_nn : ∀ t, 0 ≤ u t) (hu_even : ∀ t, u (-t) = u t)
    (hu_supp : tsupport (⇑u) ⊆
      ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
        Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) :
    have hp1 : 1 ≤ ENNReal.ofReal p :=
      ENNReal.one_le_ofReal.mpr (by
        have hqinv : 0 < 1 / q := one_div_pos.mpr hq
        have hpinv : 1 / p < 1 := by linarith
        exact ((div_lt_one hp).mp hpinv).le)
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
    let hu_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (u t : ℂ))
        (volume : Measure (AddCircle (2 * Real.pi))) :=
      (Complex.continuous_ofReal.comp u.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let μ := invDiracMeasure N u
    (measureConvCLM N (ENNReal.ofReal p) μ).comp
        (convCLM N (ENNReal.ofReal p) (fun t ↦ (u t : ℂ)) hu_int) =
        ContinuousLinearMap.id ℂ (trigPolyLp N (ENNReal.ofReal p)) ∧
      (convCLM N (ENNReal.ofReal p) (fun t ↦ (u t : ℂ)) hu_int).comp
        (measureConvCLM N (ENNReal.ofReal p) μ) =
        ContinuousLinearMap.id ℂ (trigPolyLp N (ENNReal.ofReal p)) ∧
      (∀ (s : trigPolySubmodule N) (x : AddCircle (2 * Real.pi)),
        ((trigPolyToLp N (ENNReal.ofReal p)).symm
            (measureConvCLM N (ENNReal.ofReal p) μ (trigPolyToLp N (ENNReal.ofReal p) s)) :
            C(AddCircle (2 * Real.pi), ℂ)) x =
          ∫ᵛ t, (s : C(AddCircle (2 * Real.pi), ℂ)) (x - t)
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              (μ : VectorMeasure (AddCircle (2 * Real.pi)) ℂ)]) ∧
      ‖measureConvCLM N (ENNReal.ofReal p) μ‖ = ‖μ‖ ∧
      ‖μ‖ = ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| ∧
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) N, |tauCoeff N u m| = (uHatReal N u N)⁻¹ ∧
      ((uHatReal N u N : ℝ)⁻¹ : ℂ) = (fourierTorus (fun t ↦ (u t : ℂ)) N)⁻¹ := by
  intro hp1 _
  have hq1 : 1 ≤ ENNReal.ofReal q :=
    ENNReal.one_le_ofReal.mpr (by
      have hpinv : 0 < 1 / p := one_div_pos.mpr hp
      have hqinv : 1 / q < 1 := by linarith
      exact ((div_lt_one hq).mp hqinv).le)
  exact proposition_five hN (ENNReal.ofReal p) hq1 hu_ne hu_nn hu_even hu_supp

/-- Non-degenerate joint-hypothesis witness for `proposition_four`, `proposition_five`, and
`proposition_five_real`: for `N = 1`, `p = 2`, `q = 2`, the continuous nonnegative even kernel
`u(θ) = max 0 (fourier 1 θ).re` (`= max 0 (cos θ)`) is nonzero in `L²(𝕋)` and supported in
`[-π/2, π/2]`. -/
theorem proposition_four_five_nonvacuous :
    ∃ (N : ℕ) (p q : ℝ) (u : C(AddCircle (2 * Real.pi), ℝ)),
      0 < N ∧ 0 < p ∧ 0 < q ∧ 1 / p + 1 / q = 1 ∧
      eLpNorm (⇑u) (ENNReal.ofReal q) (volume : Measure (AddCircle (2 * Real.pi))) ≠ 0 ∧
      (∀ t, 0 ≤ u t) ∧ (∀ t, u (-t) = u t) ∧
      (tsupport (⇑u) ⊆
        ((↑) : ℝ → AddCircle (2 * Real.pi)) ''
          Set.Icc (-(Real.pi / (2 * N))) (Real.pi / (2 * N))) := by
  let u : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨fun θ ↦ max 0 (fourier (T := 2 * Real.pi) 1 θ).re, by fun_prop⟩
  have hre : ∀ x : ℝ, (fourier (T := 2 * Real.pi) 1 (x : AddCircle (2 * Real.pi))).re =
      Real.cos x := by
    intro x
    rw [fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = (x : ℂ) * Complex.I := by
      push_cast
      field_simp [hpi]
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, Complex.cos_ofReal_re, Complex.sin_ofReal_im, sub_zero, add_zero]
  refine ⟨1, 2, 2, u, Nat.one_pos, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hae : (⇑u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (by norm_num)).ne').mp heq
    have hzero : (⇑u : AddCircle (2 * Real.pi) → ℝ) = 0 :=
      (Continuous.ae_eq_iff_eq volume u.continuous continuous_zero).mp hae
    have hu0 : u 0 = 0 := congrFun hzero 0
    have hu0_val : u 0 = 1 := by
      change max 0 (fourier (T := 2 * Real.pi) 1 (0 : AddCircle (2 * Real.pi))).re = 1
      rw [← AddCircle.coe_zero, hre 0, Real.cos_zero]
      norm_num
    exact one_ne_zero (hu0_val.symm.trans hu0)
  · intro t
    exact le_max_left 0 _
  · intro t
    have ht : (circleAngle t : AddCircle (2 * Real.pi)) = t := coe_circleAngle t
    change max 0 (fourier (T := 2 * Real.pi) 1 (-t)).re =
      max 0 (fourier (T := 2 * Real.pi) 1 t).re
    rw [← ht, ← AddCircle.coe_neg, hre (-circleAngle t), hre (circleAngle t), Real.cos_neg]
  · simp only [Nat.cast_one, mul_one]
    have hclosed : IsClosed
        (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      (isCompact_Icc.image (AddCircle.continuous_mk' (2 * Real.pi))).isClosed
    refine closure_minimal (fun θ hθ ↦ ?_) hclosed
    rw [Function.mem_support] at hθ
    have hpos : 0 < (fourier (T := 2 * Real.pi) 1 θ).re := by
      by_contra! hle
      exact hθ (max_eq_left hle)
    have hIoc := circleAngle_mem_Ioc θ
    have hcos : 0 < Real.cos (circleAngle θ) := by
      rwa [← coe_circleAngle θ, hre] at hpos
    have hge : -(Real.pi / 2) ≤ circleAngle θ := by
      by_contra! hlt
      have h1 : Real.pi / 2 ≤ -circleAngle θ := by linarith
      have h2 : -circleAngle θ ≤ Real.pi + Real.pi / 2 := by linarith [hIoc.1, Real.pi_pos]
      have hle : Real.cos (-circleAngle θ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le h1 h2
      rw [Real.cos_neg] at hle
      linarith
    have hle : circleAngle θ ≤ Real.pi / 2 := by
      by_contra! hlt
      have h2 : circleAngle θ ≤ Real.pi + Real.pi / 2 := by linarith [hIoc.2, Real.pi_pos]
      have hcos_le : Real.cos (circleAngle θ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hlt.le h2
      linarith
    exact ⟨circleAngle θ, ⟨hge, hle⟩, coe_circleAngle θ⟩

end Papers.arxiv_2209_12294
