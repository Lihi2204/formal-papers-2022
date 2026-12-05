module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Dhruv Bhasin,
   "Combinatorial games on Galton-Watson trees involving several-generation-jump moves",
   arXiv:2205.02124 (v1), https://arxiv.org/abs/2205.02124, DOI:
   https://doi.org/10.2140/cnt.2024.13.1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction

/-!
# Survival-Difference Maps and Fixed Points for Jump Galton–Watson Games

PGF analyticity and monotonicity on $[-1, 1]$, intermediate-value fixed-point comparison lemmas,
and the iterated survival-difference maps $F_i$ (`jumpF`) together with their unique fixed points
$c_i$ (`jumpFixedPt`) for arbitrary offspring probability measures $\mu$ on $\mathbb{N}$
satisfying $0 < \mu(\{0\}) < 1$ (without finite offspring-mean assumptions), proved under
standard Lean axioms.

## Main declarations

- **PGF & IVT**: `pgf_continuousOn_Icc_neg_one_one`, `pgf_continuousOn`, `pgf_mapsTo_Icc`,
  `pgf_differentiableAt_of_mem_Ioo`, `hasDerivAt_pgf_of_abs_lt_one`, `deriv_pgf_eq_tsum`,
  `summable_deriv_pgf_of_abs_lt_one`, `pgf_deriv_nonneg`, `pgf_deriv_pos`, `pgf_deriv_monotoneOn`,
  `pgf_monotoneOn`, `pgf_strictMonoOn`, `exists_fixedPt_Ioo_of_lt`, `exists_fixedPt_Ioc_of_le`,
  `lt_of_isMin_fixedPt_of_lt`, `lt_apply_of_lt_min_fixedPt`, `deriv_le_one_of_min_fixedPt`,
  `exists_fixedPt_Ioo_of_one_lt_deriv`, `tendsto_iterate_zero_min_fixedPt`.
- **$F_i$ and $c_i$**: `jumpF`, `jumpFixedPt`, `jumpF_strictAntiOn`, `jumpF_continuousOn`,
  `jumpF_sub_self_mapsTo_Icc`, `jumpF_jumpFixedPt_eq`, `measureReal_zero_lt_jumpFixedPt`,
  `jumpFixedPt_lt_pred`, `existsUnique_jumpFixedPt`, `deriv_jumpF_neg`.

## Source correspondence

- `Paper_draft_after_RSA_review.tex` (`arXiv:2205.02124v1`):
  `\S 1.4` (`\eqref{F_{i}_defn}`, L212–216), Lemma `\ref{lem:main_thm_1_1}` (L421–423),
  `\S 2.2` (L446–506), Appendix A (L1195–1217).

## Formalization Notes

- None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_02124

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. PGF analyticity, derivatives, and monotonicity -/
section PGFProperties

/-- Continuity of $G_\mu(t) = \int t^k\,\mathrm{d}\mu(k)$ on $[-1, 1]$ for finite $\mu$. -/
theorem pgf_continuousOn_Icc_neg_one_one (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Icc (-1 : ℝ) 1) := by
  have hsum : Summable (fun k : ℕ ↦ μ.real {k}) := by
    simpa using (TauCeti.Probability.hasSum_pgf μ (t := (1 : ℝ)) (by norm_num)).summable
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, μ.real {k} * t ^ k)
      (fun t : ℝ ↦ ∑' k : ℕ, μ.real {k} * t ^ k) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum hsum fun k t ht ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  exact (hunif.continuousOn ((Eventually.of_forall fun s : Finset ℕ ↦
    continuousOn_finsetSum s fun k _ ↦
      continuousOn_const.mul (continuousOn_pow k)).frequently)).congr fun t ht ↦
    TauCeti.Probability.pgf_eq_tsum μ (abs_le.mpr ht)

/-- Continuity of $G_\mu$ on $[0, 1]$ for any finite measure $\mu$ on $\mathbb{N}$. -/
theorem pgf_continuousOn (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) :=
  (pgf_continuousOn_Icc_neg_one_one μ).mono (Icc_subset_Icc (by norm_num) le_rfl)

/-- For a probability measure $\mu$ on $\mathbb{N}$, $G_\mu$ maps $[0, 1]$ into $[0, 1]$. -/
theorem pgf_mapsTo_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MapsTo (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun x hx ↦
  ⟨by rw [TauCeti.Probability.pgf_def]; exact integral_nonneg fun k ↦ pow_nonneg hx.1 k,
   (le_abs_self _).trans (abs_pgf_le_one μ (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))⟩

/-- Differentiability of $G_\mu$ on $(-1, 1)$ for any finite measure $\mu$ on $\mathbb{N}$. -/
theorem pgf_differentiableAt_of_mem_Ioo (μ : Measure ℕ) [IsFiniteMeasure μ] {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ (TauCeti.Probability.pgf id μ) x :=
  (TauCeti.Probability.analyticOnNhd_pgf μ x hx).differentiableAt

/-- `HasDerivAt` for $G_\mu$ at any $|x| < 1$ and finite measure $\mu$ on $\mathbb{N}$. -/
theorem hasDerivAt_pgf_of_abs_lt_one (μ : Measure ℕ) [IsFiniteMeasure μ] {x : ℝ}
    (hx : |x| < 1) :
    HasDerivAt (TauCeti.Probability.pgf id μ) (deriv (TauCeti.Probability.pgf id μ) x) x :=
  (pgf_differentiableAt_of_mem_Ioo μ (abs_lt.mp hx)).hasDerivAt

/-- Series representation of $G_\mu'(x)$ for $|x| < 1$ and finite $\mu$ on $\mathbb{N}$. -/
theorem deriv_pgf_eq_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] {x : ℝ} (hx : |x| < 1) :
    deriv (TauCeti.Probability.pgf id μ) x = ∑' k : ℕ, (k : ℝ) * μ.real {k} * x ^ (k - 1) := by
  have hx_ball : ‖x‖ₑ < (1 : ENNReal) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs]; exact hx
  rw [← iteratedDeriv_one, (TauCeti.Probability.hasFPowerSeriesOnBall_pgf μ)
    |>.iteratedDeriv_eq_tsum_descFactorial_mul_pow hx_ball 1]; simp

/-- Summability of the termwise derivative series of $G_\mu$ for $|x| < 1$. -/
theorem summable_deriv_pgf_of_abs_lt_one (μ : Measure ℕ) [IsFiniteMeasure μ] {x : ℝ}
    (hx : |x| < 1) : Summable (fun k : ℕ ↦ (k : ℝ) * μ.real {k} * x ^ (k - 1)) := by
  rw [← summable_nat_add_iff 1]
  have hgeom1 : Summable (fun m : ℕ ↦ (m : ℝ) * |x| ^ m) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := |x|) (by simpa using hx)).summable
  have hdom : Summable (fun m : ℕ ↦ μ.real Set.univ * (((m : ℝ) + 1) * |x| ^ m)) :=
    ((hgeom1.add (summable_geometric_of_lt_one (abs_nonneg x) hx)).congr
      fun m ↦ by ring).mul_left _
  refine hdom.of_norm_bounded fun m ↦ ?_
  rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg measureReal_nonneg, Nat.cast_add, Nat.cast_one]
  calc ((m : ℝ) + 1) * μ.real {m + 1} * |x| ^ m
      = μ.real {m + 1} * (((m : ℝ) + 1) * |x| ^ m) := by ring
    _ ≤ μ.real Set.univ * (((m : ℝ) + 1) * |x| ^ m) :=
        mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (by positivity)

/-- Nonnegativity of $G_\mu'$ on $[0, 1)$ for any finite measure $\mu$ on $\mathbb{N}$. -/
theorem pgf_deriv_nonneg (μ : Measure ℕ) [IsFiniteMeasure μ] {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ deriv (TauCeti.Probability.pgf id μ) x := by
  rw [deriv_pgf_eq_tsum μ (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)]
  exact tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg) (pow_nonneg hx.1 (k - 1))

/-- Strict positivity of $G_\mu'$ on $(0, 1)$ when $\mu(\{0\}) < 1$. -/
theorem pgf_deriv_pos (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0_lt : μ.real {0} < 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < deriv (TauCeti.Probability.pgf id μ) x := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 0 < μ.real {k} := by
    by_contra hnone; push Not at hnone
    have h1 : ∑' k : ℕ, μ.real {k} = 1 := by
      simpa [probReal_univ] using
        (TauCeti.Probability.pgf_eq_tsum μ (t := (1 : ℝ)) (by norm_num)).symm
    rw [tsum_eq_single 0 fun k hk ↦ le_antisymm
      (hnone k (Nat.one_le_iff_ne_zero.mpr hk)) measureReal_nonneg] at h1; linarith
  obtain ⟨k, hk1, hk_pos⟩ := hex
  rw [deriv_pgf_eq_tsum μ hx_abs]
  exact (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hk_pos) (pow_pos hx.1 (k - 1))).trans_le
    ((summable_deriv_pgf_of_abs_lt_one μ hx_abs).le_tsum k fun n _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) (pow_nonneg hx.1.le (n - 1)))

/-- Monotonicity of $G_\mu'$ on $[0, 1)$ for any finite measure $\mu$ on $\mathbb{N}$. -/
theorem pgf_deriv_monotoneOn (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (deriv (TauCeti.Probability.pgf id μ)) (Ico (0 : ℝ) 1) := by
  have han := (TauCeti.Probability.analyticOnNhd_pgf μ).deriv
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    (han.continuousOn.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    (han.differentiableOn.mono fun x hx ↦ by
      rw [interior_Ico] at hx; exact ⟨by linarith [hx.1], hx.2⟩) fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx_ball : ‖x‖ₑ < (1 : ENNReal) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have h2 : deriv (deriv (TauCeti.Probability.pgf id μ)) x =
      iteratedDeriv 2 (TauCeti.Probability.pgf id μ) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, (TauCeti.Probability.hasFPowerSeriesOnBall_pgf μ)
    |>.iteratedDeriv_eq_tsum_descFactorial_mul_pow hx_ball 2]
  exact tsum_nonneg fun k ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hx.1.le _)

/-- Monotonicity of $G_\mu$ on $[0, 1]$ for any finite measure $\mu$ on $\mathbb{N}$. -/
theorem pgf_monotoneOn (μ : Measure ℕ) [IsFiniteMeasure μ] :
    MonotoneOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (pgf_continuousOn μ)
    ((TauCeti.Probability.analyticOnNhd_pgf μ).differentiableOn.mono fun x hx ↦ by
      rw [interior_Icc] at hx; exact ⟨by linarith [hx.1], hx.2⟩) fun x hx ↦ by
    rw [interior_Icc] at hx; exact pgf_deriv_nonneg μ ⟨hx.1.le, hx.2⟩

/-- Strict monotonicity of $G_\mu$ on $[0, 1]$ when $\mu(\{0\}) < 1$. -/
theorem pgf_strictMonoOn (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0_lt : μ.real {0} < 1) :
    StrictMonoOn (TauCeti.Probability.pgf id μ) (Icc (0 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) (pgf_continuousOn μ) fun x hx ↦ by
    rw [interior_Icc] at hx; exact pgf_deriv_pos μ hμ0_lt hx

end PGFProperties

/-! ### 2. Intermediate-value fixed-point comparison helpers -/
section IVTFixedPoint

/-- Fixed point in $(0, x]$ for continuous $h$ with $0 < h(0)$ and $h(x) \le x$. -/
theorem exists_fixedPt_Ioc_of_le {h : ℝ → ℝ} {x : ℝ} (hcont : ContinuousOn h (Icc 0 x))
    (hx0 : 0 < x) (h0 : 0 < h 0) (hx : h x ≤ x) : ∃ y ∈ Ioc 0 x, h y = y := by
  obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc hx0.le (continuousOn_id.sub hcont)
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (0 - h 0) (x - h x))
  have hy_fix : h y = y := (sub_eq_zero.mp (by simpa using hy_eq)).symm
  refine ⟨y, ⟨lt_of_le_of_ne hy.1 ?_, hy.2⟩, hy_fix⟩; rintro rfl; linarith

/-- Fixed point in $(0, x)$ for continuous $h$ with $0 < h(0)$ and $h(x) < x$. -/
theorem exists_fixedPt_Ioo_of_lt {h : ℝ → ℝ} {x : ℝ} (hcont : ContinuousOn h (Icc 0 x))
    (hx0 : 0 < x) (h0 : 0 < h 0) (hx : h x < x) : ∃ y ∈ Ioo 0 x, h y = y :=
  let ⟨y, hy, hy_fix⟩ := exists_fixedPt_Ioc_of_le hcont hx0 h0 hx.le
  ⟨y, ⟨hy.1, lt_of_le_of_ne hy.2 fun heq ↦ by rw [heq] at hy_fix; linarith⟩, hy_fix⟩

/-- Lower bound comparison for minimal fixed points when $h(x) < x$. -/
theorem lt_of_isMin_fixedPt_of_lt {h : ℝ → ℝ} {x p : ℝ} (hcont : ContinuousOn h (Icc 0 x))
    (hx0 : 0 < x) (h0 : 0 < h 0) (hx : h x < x) (hp : ∀ y ∈ Ioo 0 x, h y = y → p ≤ y) :
    p < x :=
  let ⟨y, hy, hy_fix⟩ := exists_fixedPt_Ioo_of_lt hcont hx0 h0 hx; (hp y hy hy_fix).trans_lt hy.2

/-- Below a positive fixed point $p$ with no smaller fixed points, $y < h(y)$ on $[0, p)$. -/
theorem lt_apply_of_lt_min_fixedPt {h : ℝ → ℝ} {p : ℝ} (hcont : ContinuousOn h (Icc 0 p))
    (h0 : 0 < h 0) (hmin : ∀ y ∈ Ioo 0 p, h y ≠ y) {y : ℝ} (hy : y ∈ Ico 0 p) : y < h y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · exact h0
  · by_contra hle; push Not at hle
    obtain ⟨z, hz, hz_fix⟩ :=
      exists_fixedPt_Ioc_of_le (hcont.mono (Icc_subset_Icc_right hy.2.le)) hy0 h0 hle
    exact hmin z ⟨hz.1, hz.2.trans_lt hy.2⟩ hz_fix

/-- At a least positive fixed point $p$ of a differentiable $h$ with $0 < h(0)$, $h'(p) \le 1$. -/
theorem deriv_le_one_of_min_fixedPt {h : ℝ → ℝ} {p : ℝ} (hcont : ContinuousOn h (Icc 0 p))
    (hp0 : 0 < p) (h0 : 0 < h 0) (hp : h p = p) (hmin : ∀ y ∈ Ioo 0 p, h y ≠ y)
    (hdiff : DifferentiableAt ℝ h p) : deriv h p ≤ 1 := by
  have htend : Tendsto (fun y : ℝ ↦ (h y - p) / (y - p)) (𝓝[<] p) (𝓝 (deriv h p)) :=
    (hdiff.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono p fun _ hy ↦ (mem_Iio.mp hy).ne)).congr fun y ↦ by
        simp [slope_def_field, hp]
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hp0] with y hy
  have hgt := lt_apply_of_lt_min_fixedPt hcont h0 hmin ⟨hy.1.le, hy.2⟩
  rw [div_le_iff_of_neg (sub_neg.mpr hy.2), one_mul]; linarith

/-- If $h$ is continuous on $[0, x]$ with $0 < h(0)$, $h(x) = x$, and $h'(x) > 1$, then $h$ has a
fixed point in $(0, x)$. -/
theorem exists_fixedPt_Ioo_of_one_lt_deriv {h : ℝ → ℝ} {x : ℝ}
    (hcont : ContinuousOn h (Icc 0 x)) (hx0 : 0 < x) (h0 : 0 < h 0) (hx : h x = x)
    (hdiff : DifferentiableAt ℝ h x) (hderiv : 1 < deriv h x) : ∃ y ∈ Ioo 0 x, h y = y := by
  have htend : Tendsto (fun y : ℝ ↦ (h y - x) / (y - x)) (𝓝[<] x) (𝓝 (deriv h x)) :=
    (hdiff.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono x fun _ hy ↦ (mem_Iio.mp hy).ne)).congr fun y ↦ by
        simp [slope_def_field, hx]
  have hp : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo 0 x := Ioo_mem_nhdsLT hx0
  have hq : ∀ᶠ y in 𝓝[<] x, 1 < (h y - x) / (y - x) := htend.eventually (lt_mem_nhds hderiv)
  obtain ⟨y, hy, hratio⟩ := (hp.and hq).exists
  have hmul : h y - x < y - x := by rwa [one_lt_div_of_neg (sub_neg.mpr hy.2)] at hratio
  obtain ⟨z, hz, hz_fix⟩ :=
    exists_fixedPt_Ioo_of_lt (hcont.mono (Icc_subset_Icc_right hy.2.le)) hy.1 h0 (by linarith)
  exact ⟨z, ⟨hz.1, hz.2.trans hy.2⟩, hz_fix⟩

/-- Forward Kleene iteration on $[0, b]$ converges to the least fixed point in $[0, b]$. -/
theorem tendsto_iterate_zero_min_fixedPt {h : ℝ → ℝ} {b : ℝ} (hcont : ContinuousOn h (Icc 0 b))
    (hmono : MonotoneOn h (Icc 0 b)) (hb0 : 0 ≤ b) (h0 : 0 ≤ h 0) (hb : h b ≤ b) :
    let p := ⨆ n : ℕ, h^[n] 0
    p ∈ Icc 0 b ∧ h p = p ∧ (∀ y ∈ Icc 0 b, h y ≤ y → p ≤ y) ∧
      Tendsto (fun n : ℕ ↦ h^[n] 0) atTop (𝓝 p) := by
  have hmem : ∀ n : ℕ, h^[n] 0 ∈ Icc 0 b := fun n ↦ by
    induction n with | zero => exact ⟨le_rfl, hb0⟩ | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨h0.trans (hmono ⟨le_rfl, hb0⟩ ih ih.1), (hmono ih ⟨hb0, le_rfl⟩ ih.2).trans hb⟩
  have hmono_seq : Monotone (fun n : ℕ ↦ h^[n] 0) := monotone_nat_of_le_succ fun n ↦ by
    induction n with | zero => simpa using h0 | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (hmem n) (hmem (n + 1)) ih
  have hbdd : BddAbove (range fun n : ℕ ↦ h^[n] 0) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  set p := ⨆ n : ℕ, h^[n] 0
  have hp_tend := tendsto_atTop_ciSup hmono_seq hbdd
  have hp_mem : p ∈ Icc 0 b := ⟨by simpa using le_ciSup hbdd 0, ciSup_le fun n ↦ (hmem n).2⟩
  have hp_fix : h p = p := by
    have h1 := (hcont p hp_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
        (Eventually.of_forall hmem))
    have h2 : Tendsto (fun n : ℕ ↦ h (h^[n] 0)) atTop (𝓝 p) := by
      simpa only [Function.iterate_succ_apply'] using (tendsto_add_atTop_iff_nat 1).mpr hp_tend
    exact tendsto_nhds_unique h1 h2
  refine ⟨hp_mem, hp_fix, fun y hy hy_sub ↦ ciSup_le fun n ↦ ?_, hp_tend⟩
  induction n with | zero => exact hy.1 | succ n ih =>
    rw [Function.iterate_succ_apply']; exact (hmono (hmem n) hy ih).trans hy_sub

end IVTFixedPoint

/-! ### 3. Iterated survival-difference maps `Fᵢ` and their fixed points `cᵢ` -/
section JumpFAndFixedPt

/-- Iterated survival-difference functions $F_0(x) = 1$, $F_{i+1}(x) = G_\mu(F_i(x) - x)$. -/
def jumpF (μ : Measure ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i + 1, x => TauCeti.Probability.pgf id μ (jumpF μ i x - x)

/-- Definitional unfolding of `jumpF`. -/
theorem jumpF_def (μ : Measure ℕ) :
    jumpF μ = Nat.rec (fun _ ↦ 1) (fun _ F x ↦ TauCeti.Probability.pgf id μ (F x - x)) := by
  funext i x; induction i generalizing x with | zero => rfl | succ i ih => simp [jumpF, ih]

@[simp, grind =] theorem jumpF_zero (μ : Measure ℕ) (x : ℝ) : jumpF μ 0 x = 1 := rfl
@[simp, grind =] theorem jumpF_succ (μ : Measure ℕ) (i : ℕ) (x : ℝ) :
    jumpF μ (i + 1) x = TauCeti.Probability.pgf id μ (jumpF μ i x - x) := rfl
@[simp, grind =] theorem jumpF_eval_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (i : ℕ) :
    jumpF μ i 0 = 1 := by induction i with | zero => rfl | succ i ih => simp [ih]

/-- Nested fixed points $c_0 = 1$ and $c_{i+1} \in (0, c_i)$ with $F_{i+1}(c_{i+1}) = c_{i+1}$. -/
def jumpFixedPt (μ : Measure ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => Classical.epsilon fun c ↦ c ∈ Ioo 0 (jumpFixedPt μ i) ∧ jumpF μ (i + 1) c = c

/-- Definitional unfolding of `jumpFixedPt`. -/
theorem jumpFixedPt_def (μ : Measure ℕ) (i : ℕ) : jumpFixedPt μ i = match i with
    | 0 => 1
    | j + 1 =>
        Classical.epsilon fun c ↦ c ∈ Ioo 0 (jumpFixedPt μ j) ∧ jumpF μ (j + 1) c = c := by
  cases i <;> rfl

@[simp, grind =] theorem jumpFixedPt_zero (μ : Measure ℕ) : jumpFixedPt μ 0 = 1 := rfl

private lemma jumpF_induction_bundle (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1) (i : ℕ) :
    μ.real {0} < jumpFixedPt μ i ∧ jumpF μ i (jumpFixedPt μ i) = jumpFixedPt μ i ∧
      ContinuousOn (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) ∧
      AntitoneOn (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) ∧
      (1 ≤ i → StrictAntiOn (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1)))) ∧
      MapsTo (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) (Icc 0 1) ∧
      (1 ≤ i → jumpFixedPt μ i < jumpFixedPt μ (i - 1)) := by
  induction i with
  | zero =>
    exact ⟨hμ0_lt, rfl, continuousOn_const, fun _ _ _ _ _ ↦ le_rfl,
      fun h ↦ absurd h (by omega), fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun h ↦ absurd h (by omega)⟩
  | succ i ih =>
    rcases ih with ⟨ih_gt, ih_fix, ih_cont, ih_anti, _, ih_maps, ih_lt⟩
    have hci_pos : 0 < jumpFixedPt μ i := hμ0.trans ih_gt
    have hci_le : jumpFixedPt μ i ≤ jumpFixedPt μ (i - 1) := by
      cases i with
      | zero => exact le_rfl
      | succ _ => exact (ih_lt (Nat.succ_le_succ (Nat.zero_le _))).le
    have hsub_maps : MapsTo (fun x ↦ jumpF μ i x - x) (Icc 0 (jumpFixedPt μ i)) (Icc 0 1) :=
      fun x hx ↦ by
        have hx_dom : x ∈ Icc 0 (jumpFixedPt μ (i - 1)) := ⟨hx.1, hx.2.trans hci_le⟩
        have hfx_ge : jumpFixedPt μ i ≤ jumpF μ i x := by
          rw [← ih_fix]; exact ih_anti hx_dom ⟨hci_pos.le, hci_le⟩ hx.2
        exact ⟨sub_nonneg.mpr (hx.2.trans hfx_ge), by linarith [hx.1, (ih_maps hx_dom).2]⟩
    have hsub_santi : StrictAntiOn (fun x ↦ jumpF μ i x - x) (Icc 0 (jumpFixedPt μ i)) :=
      fun x hx y hy hxy ↦ by
        have hle := ih_anti ⟨hx.1, hx.2.trans hci_le⟩ ⟨hy.1, hy.2.trans hci_le⟩ hxy.le
        dsimp only; linarith
    have hcont_succ : ContinuousOn (jumpF μ (i + 1)) (Icc 0 (jumpFixedPt μ i)) :=
      (pgf_continuousOn μ).comp
        ((ih_cont.mono (Icc_subset_Icc_right hci_le)).sub continuousOn_id) hsub_maps
    have hsanti_succ : StrictAntiOn (jumpF μ (i + 1)) (Icc 0 (jumpFixedPt μ i)) :=
      fun x hx y hy hxy ↦
        pgf_strictMonoOn μ hμ0_lt (hsub_maps hy) (hsub_maps hx) (hsub_santi hx hy hxy)
    have hspec := Classical.epsilon_spec (exists_fixedPt_Ioo_of_lt hcont_succ hci_pos (by simp)
      (by rw [jumpF_succ, ih_fix, sub_self, TauCeti.Probability.pgf_zero]; exact ih_gt))
    have hc_mem : jumpFixedPt μ (i + 1) ∈ Ioo 0 (jumpFixedPt μ i) := hspec.1
    have hc_fix : jumpF μ (i + 1) (jumpFixedPt μ (i + 1)) = jumpFixedPt μ (i + 1) := hspec.2
    have hmu_lt_next : μ.real {0} < jumpFixedPt μ (i + 1) := by
      set a := μ.real {0}; have ha_mem : a ∈ Icc 0 (jumpFixedPt μ i) := ⟨hμ0.le, ih_gt.le⟩
      have hsub_pos : 0 < jumpF μ i a - a := by
        have hlt := hsub_santi ha_mem ⟨hci_pos.le, le_rfl⟩ ih_gt
        dsimp only at hlt; rwa [ih_fix, sub_self] at hlt
      have hfa_gt : a < jumpF μ (i + 1) a := by
        simpa [TauCeti.Probability.pgf_zero] using
          pgf_strictMonoOn μ hμ0_lt ⟨le_rfl, zero_le_one⟩ (hsub_maps ha_mem) hsub_pos
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
      · have : jumpF μ (i + 1) a = a := by rw [← heq]; exact hc_fix
        linarith
      · have hs := hsanti_succ ⟨hc_mem.1.le, hc_mem.2.le⟩ ha_mem hlt; rw [hc_fix] at hs; linarith
    refine ⟨hmu_lt_next, hc_fix, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.add_sub_cancel]
    · exact hcont_succ
    · exact hsanti_succ.antitoneOn
    · exact fun _ ↦ hsanti_succ
    · exact fun x hx ↦ pgf_mapsTo_Icc μ (hsub_maps hx)
    · exact fun _ ↦ hc_mem.2

section BundleCorollaries

variable (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ0 : 0 < μ.real {0}) (hμ0_lt : μ.real {0} < 1)
include hμ0 hμ0_lt

/-- For every $i \in \mathbb{N}$, $\mu(\{0\}) < c_i$. -/
theorem measureReal_zero_lt_jumpFixedPt (i : ℕ) : μ.real {0} < jumpFixedPt μ i :=
  (jumpF_induction_bundle μ hμ0 hμ0_lt i).1
/-- For every $i \in \mathbb{N}$, $0 < c_i$. -/
theorem jumpFixedPt_pos (i : ℕ) : 0 < jumpFixedPt μ i :=
  hμ0.trans (measureReal_zero_lt_jumpFixedPt μ hμ0 hμ0_lt i)
/-- For every $i \in \mathbb{N}$, $F_i(c_i) = c_i$. -/
theorem jumpF_jumpFixedPt_eq (i : ℕ) : jumpF μ i (jumpFixedPt μ i) = jumpFixedPt μ i :=
  (jumpF_induction_bundle μ hμ0 hμ0_lt i).2.1
/-- For every $i \in \mathbb{N}$, $F_i$ is continuous on $[0, c_{i-1}]$. -/
theorem jumpF_continuousOn (i : ℕ) : ContinuousOn (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) :=
  (jumpF_induction_bundle μ hμ0 hμ0_lt i).2.2.1
/-- For every $i \in \mathbb{N}$, $F_i$ is antitone on $[0, c_{i-1}]$. -/
theorem jumpF_antitoneOn (i : ℕ) : AntitoneOn (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) :=
  (jumpF_induction_bundle μ hμ0 hμ0_lt i).2.2.2.1
/-- For every $i \ge 1$, $F_i$ is strictly decreasing on $[0, c_{i-1}]$. -/
theorem jumpF_strictAntiOn {i : ℕ} (hi : 1 ≤ i) :
    StrictAntiOn (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) :=
  (jumpF_induction_bundle μ hμ0 hμ0_lt i).2.2.2.2.1 hi
/-- For every $i \in \mathbb{N}$, $F_i$ maps $[0, c_{i-1}]$ into $[0, 1]$. -/
theorem jumpF_mapsTo_Icc (i : ℕ) :
    MapsTo (jumpF μ i) (Icc 0 (jumpFixedPt μ (i - 1))) (Icc 0 1) :=
  (jumpF_induction_bundle μ hμ0 hμ0_lt i).2.2.2.2.2.1
/-- For every $i \in \mathbb{N}$, $c_{i+1} < c_i$. -/
theorem jumpFixedPt_lt_pred (i : ℕ) : jumpFixedPt μ (i + 1) < jumpFixedPt μ i := by
  simpa only [Nat.add_sub_cancel] using
    (jumpF_induction_bundle μ hμ0 hμ0_lt (i + 1)).2.2.2.2.2.2 (Nat.succ_le_succ (Nat.zero_le _))
/-- The fixed-point sequence $i \mapsto c_i$ is strictly decreasing. -/
theorem jumpFixedPt_strictAnti : StrictAnti (jumpFixedPt μ) :=
  strictAnti_nat_of_succ_lt (jumpFixedPt_lt_pred μ hμ0 hμ0_lt)
/-- The fixed-point sequence $i \mapsto c_i$ is antitone. -/
theorem jumpFixedPt_antitone : Antitone (jumpFixedPt μ) :=
  (jumpFixedPt_strictAnti μ hμ0 hμ0_lt).antitone

/-- For every $i \in \mathbb{N}$, $x \mapsto F_i(x) - x$ maps $[0, c_i]$ into $[0, 1]$. -/
theorem jumpF_sub_self_mapsTo_Icc (i : ℕ) :
    MapsTo (fun x ↦ jumpF μ i x - x) (Icc 0 (jumpFixedPt μ i)) (Icc 0 1) := fun x hx ↦ by
  have hle := jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1)
  have hx_dom : x ∈ Icc 0 (jumpFixedPt μ (i - 1)) := ⟨hx.1, hx.2.trans hle⟩
  have hfx_ge : jumpFixedPt μ i ≤ jumpF μ i x := by
    rw [← jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i]
    exact jumpF_antitoneOn μ hμ0 hμ0_lt i hx_dom ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hle⟩ hx.2
  exact ⟨sub_nonneg.mpr (hx.2.trans hfx_ge),
    by linarith [hx.1, (jumpF_mapsTo_Icc μ hμ0 hμ0_lt i hx_dom).2]⟩
/-- Uniqueness of the fixed point $c_i$ of $F_i$ in $[0, c_{i-1}]$ for all $i \in \mathbb{N}$. -/
theorem existsUnique_jumpFixedPt (i : ℕ) :
    ∃! c ∈ Icc 0 (jumpFixedPt μ (i - 1)), jumpF μ i c = c := by
  have hle := jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1)
  refine ⟨jumpFixedPt μ i, ⟨⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hle⟩,
    jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i⟩, fun c hc ↦ ?_⟩
  rcases lt_trichotomy c (jumpFixedPt μ i) with hlt | rfl | hgt
  · have h := jumpF_antitoneOn μ hμ0 hμ0_lt i hc.1 ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hle⟩ hlt.le
    rw [jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i, hc.2] at h; linarith
  · rfl
  · have h := jumpF_antitoneOn μ hμ0 hμ0_lt i ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hle⟩ hc.1 hgt.le
    rw [jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i, hc.2] at h; linarith
/-- Uniqueness of the fixed point $c_i$ of $F_i$ in $(0, c_{i-1})$ for $i \ge 1$. -/
theorem existsUnique_jumpFixedPt_Ioo {i : ℕ} (hi : 1 ≤ i) :
    ∃! c ∈ Ioo 0 (jumpFixedPt μ (i - 1)), jumpF μ i c = c :=
  have hlt := jumpFixedPt_strictAnti μ hμ0 hμ0_lt (by omega : i - 1 < i)
  ⟨jumpFixedPt μ i, ⟨⟨jumpFixedPt_pos μ hμ0 hμ0_lt i, hlt⟩, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i⟩,
    fun _ hc ↦ (existsUnique_jumpFixedPt μ hμ0 hμ0_lt i).unique ⟨⟨hc.1.1.le, hc.1.2.le⟩, hc.2⟩
      ⟨⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hlt.le⟩, jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i⟩⟩
/-- Any fixed point $c \in [0, c_{i-1}]$ of $F_i$ equals $c_i$. -/
theorem jumpFixedPt_eq_of_mem {i : ℕ} {c : ℝ} (hc_mem : c ∈ Icc 0 (jumpFixedPt μ (i - 1)))
    (hc_fix : jumpF μ i c = c) : jumpFixedPt μ i = c :=
  (existsUnique_jumpFixedPt μ hμ0 hμ0_lt i).unique
    ⟨⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1)⟩,
      jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i⟩ ⟨hc_mem, hc_fix⟩
/-- Below $c_i$, $x < F_i(x)$ for all $x \in [0, c_i)$. -/
theorem jumpF_gt_self_of_lt {i : ℕ} {x : ℝ} (hx : x ∈ Ico 0 (jumpFixedPt μ i)) :
    x < jumpF μ i x := by
  have hle := jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1)
  refine hx.2.trans_le ?_; rw [← jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i]
  exact jumpF_antitoneOn μ hμ0 hμ0_lt i ⟨hx.1, hx.2.le.trans hle⟩
    ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hle⟩ hx.2.le
/-- Above $c_i$ inside $[0, c_{i-1}]$, $F_i(x) < x$. -/
theorem jumpF_lt_self_of_gt {i : ℕ} {x : ℝ}
    (hx : x ∈ Ioc (jumpFixedPt μ i) (jumpFixedPt μ (i - 1))) : jumpF μ i x < x := by
  have hle := jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1)
  refine lt_of_le_of_lt ?_ hx.1; rw [← jumpF_jumpFixedPt_eq μ hμ0 hμ0_lt i]
  exact jumpF_antitoneOn μ hμ0 hμ0_lt i ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le, hle⟩
    ⟨(jumpFixedPt_pos μ hμ0 hμ0_lt i).le.trans hx.1.le, hx.2⟩ hx.1.le
/-- For $i \ge 1$ and $x \in [0, c_{i-1}]$, $\mu(\{0\}) \le F_i(x)$. -/
theorem measureReal_zero_le_jumpF {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Icc 0 (jumpFixedPt μ (i - 1))) : μ.real {0} ≤ jumpF μ i x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp only [Nat.add_sub_cancel] at hx
  rw [jumpF_succ, ← TauCeti.Probability.pgf_zero μ]
  have hsub := jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt j hx
  exact pgf_monotoneOn μ ⟨le_rfl, zero_le_one⟩ hsub hsub.1
/-- For $i \ge 1$ and $x \in [0, c_{i-1})$, $\mu(\{0\}) < F_i(x)$. -/
theorem measureReal_zero_lt_jumpF {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Ico 0 (jumpFixedPt μ (i - 1))) : μ.real {0} < jumpF μ i x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp only [Nat.add_sub_cancel] at hx
  rw [jumpF_succ, ← TauCeti.Probability.pgf_zero μ]
  exact pgf_strictMonoOn μ hμ0_lt ⟨le_rfl, zero_le_one⟩
    (jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt j ⟨hx.1, hx.2.le⟩)
    (sub_pos.mpr (jumpF_gt_self_of_lt μ hμ0 hμ0_lt hx))
/-- Stepwise monotonicity in the index: $F_{i+1}(x) \le F_i(x)$ for $x \in [0, c_i]$. -/
theorem jumpF_succ_le (i : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (jumpFixedPt μ i)) :
    jumpF μ (i + 1) x ≤ jumpF μ i x := by
  induction i generalizing x with
  | zero => rw [jumpF_zero]; exact (jumpF_mapsTo_Icc μ hμ0 hμ0_lt 1 (by simpa using hx)).2
  | succ i ih =>
    have hx_pred : x ∈ Icc 0 (jumpFixedPt μ i) :=
      ⟨hx.1, hx.2.trans (jumpFixedPt_lt_pred μ hμ0 hμ0_lt i).le⟩
    rw [jumpF_succ, jumpF_succ]
    exact pgf_monotoneOn μ (jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt (i + 1) hx)
      (jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt i hx_pred) (sub_le_sub_right (ih hx_pred) x)
/-- Monotonicity of $i \mapsto F_i(x)$ on $[0, c_{i'-1}]$: $F_{i'}(x) \le F_i(x)$ for $i \le i'$. -/
theorem jumpF_antitone_in_index {i i' : ℕ} (hii' : i ≤ i') {x : ℝ}
    (hx : x ∈ Icc 0 (jumpFixedPt μ (i' - 1))) : jumpF μ i' x ≤ jumpF μ i x := by
  induction i' with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp hii'; exact le_rfl
  | succ i' ih =>
    rcases Nat.eq_or_lt_of_le hii' with rfl | hlt
    · exact le_rfl
    · simp only [Nat.add_sub_cancel] at hx
      exact (jumpF_succ_le μ hμ0 hμ0_lt i' hx).trans (ih (Nat.lt_succ_iff.mp hlt)
        ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i' 1))⟩)
/-- Differentiability of $F_i$ on $(0, c_{i-1}]$ for every $i \in \mathbb{N}$. -/
theorem jumpF_differentiableAt (i : ℕ) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (i - 1))) : DifferentiableAt ℝ (jumpF μ i) x := by
  induction i with
  | zero => change DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) x; exact differentiableAt_const 1
  | succ i ih =>
    simp only [Nat.add_sub_cancel] at hx
    have hx_prev : x ∈ Ioc 0 (jumpFixedPt μ (i - 1)) :=
      ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1))⟩
    have hsub := jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx.2⟩
    have hfx_le := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx_prev.2⟩).2
    exact (pgf_differentiableAt_of_mem_Ioo μ ⟨by linarith [hsub.1],
      by linarith [hx.1, hfx_le]⟩).comp (f := fun t ↦ jumpF μ i t - t) x
      ((ih hx_prev).sub differentiableAt_id)
/-- Differentiability of $F_i$ on $(0, c_{k-1}]$ whenever $i \le k$. -/
theorem jumpF_differentiableAt_of_le {i k : ℕ} (hik : i ≤ k) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) : DifferentiableAt ℝ (jumpF μ i) x :=
  jumpF_differentiableAt μ hμ0 hμ0_lt i
    ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le_sub_right hik 1))⟩
/-- Chain-rule derivative formula for $F_{i+1}$ on $(0, c_i]$. -/
theorem deriv_jumpF_succ (i : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ i)) :
    deriv (jumpF μ (i + 1)) x =
      deriv (TauCeti.Probability.pgf id μ) (jumpF μ i x - x) * (deriv (jumpF μ i) x - 1) := by
  have hx_prev : x ∈ Ioc 0 (jumpFixedPt μ (i - 1)) :=
    ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1))⟩
  have hsub := jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx.2⟩
  have hfx_le := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx_prev.2⟩).2
  have hg := hasDerivAt_pgf_of_abs_lt_one μ (x := jumpF μ i x - x)
    (abs_lt.mpr ⟨by linarith [hsub.1], by linarith [hx.1, hfx_le]⟩)
  exact (hg.comp (h := fun t ↦ jumpF μ i t - t) x
    ((jumpF_differentiableAt μ hμ0 hμ0_lt i hx_prev).hasDerivAt.sub (hasDerivAt_id x))).deriv
/-- Nonpositivity of $F_i'$ on $(0, c_{i-1}]$. -/
theorem deriv_jumpF_nonpos (i : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 (jumpFixedPt μ (i - 1))) :
    deriv (jumpF μ i) x ≤ 0 := by
  induction i with
  | zero => change deriv (fun _ : ℝ ↦ (1 : ℝ)) x ≤ 0; simp
  | succ i ih =>
    simp only [Nat.add_sub_cancel] at hx
    have hx_prev : x ∈ Ioc 0 (jumpFixedPt μ (i - 1)) :=
      ⟨hx.1, hx.2.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le i 1))⟩
    have hsub := jumpF_sub_self_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx.2⟩
    have hfx_le := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt i ⟨hx.1.le, hx_prev.2⟩).2
    rw [deriv_jumpF_succ μ hμ0 hμ0_lt i hx]
    exact mul_nonpos_of_nonneg_of_nonpos
      (pgf_deriv_nonneg μ ⟨hsub.1, by linarith [hx.1, hfx_le]⟩) (by linarith [ih hx_prev])
/-- Strict negativity of $F_i'$ on $(0, c_{i-1})$ for all $i \ge 1$. -/
theorem deriv_jumpF_neg {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Ioo 0 (jumpFixedPt μ (i - 1))) : deriv (jumpF μ i) x < 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi; simp only [Nat.add_sub_cancel] at hx
  have hx_prev : x ∈ Ioc 0 (jumpFixedPt μ (j - 1)) :=
    ⟨hx.1, hx.2.le.trans (jumpFixedPt_antitone μ hμ0 hμ0_lt (Nat.sub_le j 1))⟩
  have hsub_pos := sub_pos.mpr (jumpF_gt_self_of_lt μ hμ0 hμ0_lt ⟨hx.1.le, hx.2⟩)
  have hfx_le := (jumpF_mapsTo_Icc μ hμ0 hμ0_lt j ⟨hx.1.le, hx_prev.2⟩).2
  rw [deriv_jumpF_succ μ hμ0 hμ0_lt j ⟨hx.1, hx.2.le⟩]
  exact mul_neg_of_pos_of_neg
    (pgf_deriv_pos μ hμ0_lt ⟨hsub_pos, by linarith [hx.1, hfx_le]⟩)
    (by linarith [deriv_jumpF_nonpos μ hμ0 hμ0_lt j hx_prev])
/-- Strict negativity of $F_i'$ on $(0, c_{k-1}]$ whenever $1 \le i < k$. -/
theorem deriv_jumpF_neg_of_lt {i k : ℕ} (hi : 1 ≤ i) (hik : i < k) {x : ℝ}
    (hx : x ∈ Ioc 0 (jumpFixedPt μ (k - 1))) : deriv (jumpF μ i) x < 0 :=
  deriv_jumpF_neg μ hμ0 hμ0_lt hi
    ⟨hx.1, hx.2.trans_lt (jumpFixedPt_strictAnti μ hμ0 hμ0_lt (by omega))⟩

end BundleCorollaries
end JumpFAndFixedPt

end Papers.arxiv_2205_02124
