module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington,
   "Boundedness and compactness of weighted composition operators and monomial operators",
   arXiv:2212.02172, https://arxiv.org/abs/2212.02172, DOI:
   https://doi.org/10.1007/s00013-023-01909-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02172.WeightedComposition

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Affine-Index Monomial Operators, Necessary Conditions, and Section 2 Examples

Formalizes the Müntz–Szász symbol-uniqueness remark, norm-ratio and weak-null necessary
conditions for boundedness and compactness, Agler–McCarthy non-compactness of diagonal monomial
operators, the affine-index boundedness and compactness criteria (Corollaries 2.2 and 2.5), the
exponentially decaying counterexample $c_n = (n + 1/2)e^{-(n + 1/2)}$, and the $\beta \le 0$
erratum witnesses in Chalendar and Partington, *Boundedness and compactness of weighted
composition operators and monomial operators* (`arXiv:2212.02172v1`), Section 2
(`main.tex` lines 192–198, 256–307, 366–385) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02172

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 1. Müntz–Szász Symbol Uniqueness (`main.tex:192-198`) -/

private lemma injective_nat_add_half_sub (S : Set ℕ) :
    Function.Injective (fun n : S ↦ (((n : ℕ) : ℝ) + 1 / 2 : ℂ)) := by
  intro ⟨n₁, _⟩ ⟨n₂, _⟩ h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, add_left_inj,
    Nat.cast_inj] at hre
  exact Subtype.ext hre

private lemma injective_nat_add_half_real :
    Function.Injective (fun n : ℕ ↦ ((n : ℝ) + 1 / 2 : ℂ)) := by
  intro m n h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, add_left_inj,
    Nat.cast_inj] at hre
  exact hre

private lemma nat_add_half_mem_rightHalfPlane (n : ℕ) :
    ((n : ℂ) + 1 / 2) ∈ openRightHalfPlane := by
  rw [mem_openRightHalfPlane_iff]
  simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat]
  positivity

/-- **Müntz–Szász uniqueness for Smirnov weights**: if two Smirnov weights $h_1, h_2$ agree at
$n + 1/2$ for all $n \in S$ where $\sum_{n \in S} \frac{1}{n + 1} = \infty$, then $h_1 = h_2$ on
$\mathbb{C}_+$ and a.e. on $i\mathbb{R}$. -/
theorem eqOn_and_ae_eq_of_isInHalfPlaneSmirnov_of_eqOn_subset {S : Set ℕ}
    (hS : ¬ Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1)))
    {h₁ h₂ : ℂ → ℂ} (hh₁ : IsInHalfPlaneSmirnov h₁) (hh₂ : IsInHalfPlaneSmirnov h₂)
    (heq : ∀ n ∈ S, h₁ ((n : ℂ) + 1 / 2) = h₂ ((n : ℂ) + 1 / 2)) :
    EqOn h₁ h₂ openRightHalfPlane ∧ ∀ᵐ ω : ℝ, h₁ (I * (ω : ℂ)) = h₂ (I * (ω : ℂ)) := by
  have heq_open : EqOn h₁ h₂ openRightHalfPlane :=
    eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hh₁ hh₂
      (injective_nat_add_half_sub S) (not_isHalfPlaneBlaschkeSeq_of_subset hS)
      (fun n ↦ by simpa using nat_add_half_mem_rightHalfPlane n.1)
      (fun n ↦ by simpa only [ofReal_natCast] using heq n.1 n.2)
  exact ⟨heq_open, hh₁.ae_eq_boundary_of_eqOn hh₂ heq_open⟩

/-- **Müntz–Szász uniqueness for composition symbols**: if $h$ is a Smirnov weight matching
$\overline{c_n}$ on $S$ with $\sum_{n \in S} \frac{1}{n + 1} = \infty$ and $c_{n_0} \ne 0$ for
some $n_0 \in S$, then any two composition symbols $\varphi_1, \varphi_2$ matching
$\overline{p_n} + 1/2$ on $\{n \in S : c_n \ne 0\}$ agree on $\mathbb{C}_+$ and a.e. on
$i\mathbb{R}$. -/
theorem eqOn_and_ae_eq_phi_of_subset {S : Set ℕ}
    (hS : ¬ Summable (fun n : S ↦ (1 : ℝ) / ((n : ℝ) + 1)))
    {c p : ℕ → ℂ} (hne : ∃ n ∈ S, c n ≠ 0) {h φ₁ φ₂ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h)
    (hφ₁ : IsHalfPlaneCompositionSymbol φ₁) (hφ₂ : IsHalfPlaneCompositionSymbol φ₂)
    (hh_eq : ∀ n ∈ S, h ((n : ℂ) + 1 / 2) = star (c n))
    (hφ₁_eq : ∀ n ∈ S, c n ≠ 0 → φ₁ ((n : ℂ) + 1 / 2) = star (p n) + 1 / 2)
    (hφ₂_eq : ∀ n ∈ S, c n ≠ 0 → φ₂ ((n : ℂ) + 1 / 2) = star (p n) + 1 / 2) :
    EqOn φ₁ φ₂ openRightHalfPlane ∧ ∀ᵐ ω : ℝ, φ₁ (I * (ω : ℂ)) = φ₂ (I * (ω : ℂ)) := by
  have hg₁ : IsInHalfPlaneSmirnov (fun s : ℂ ↦ h s / (φ₁ s + 1)) :=
    hh.div_add_one hφ₁.differentiableOn hφ₁.mapsTo_closedRightHalfPlane
      (fun _ hu hl ↦ hφ₁.tendsto_boundary hu hl)
  have hg₂ : IsInHalfPlaneSmirnov (fun s : ℂ ↦ h s / (φ₂ s + 1)) :=
    hh.div_add_one hφ₂.differentiableOn hφ₂.mapsTo_closedRightHalfPlane
      (fun _ hu hl ↦ hφ₂.tendsto_boundary hu hl)
  have hg_eq : EqOn (fun s : ℂ ↦ h s / (φ₁ s + 1)) (fun s : ℂ ↦ h s / (φ₂ s + 1))
      openRightHalfPlane :=
    eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hg₁ hg₂
      (injective_nat_add_half_sub S) (not_isHalfPlaneBlaschkeSeq_of_subset hS)
      (fun n ↦ by simpa using nat_add_half_mem_rightHalfPlane n.1)
      (fun n ↦ by
        simp only [ofReal_natCast]
        by_cases hcn : c n.1 = 0
        · rw [hh_eq n.1 n.2, hcn, star_zero, zero_div, zero_div]
        · rw [hφ₁_eq n.1 n.2 hcn, hφ₂_eq n.1 n.2 hcn])
  obtain ⟨n₀, hn₀S, hcn₀⟩ := hne
  let s₀ : ℂ := (n₀ : ℂ) + 1 / 2
  have hs₀_mem : s₀ ∈ openRightHalfPlane := nat_add_half_mem_rightHalfPlane n₀
  have hs₀_ne : h s₀ ≠ 0 := by rw [hh_eq n₀ hn₀S]; exact star_ne_zero.mpr hcn₀
  have hcont_h : ContinuousAt h s₀ :=
    (hh.differentiableOn.differentiableAt
      (isOpen_openRightHalfPlane.mem_nhds hs₀_mem)).continuousAt
  have hev_eq : φ₁ =ᶠ[𝓝 s₀] φ₂ := by
    filter_upwards [isOpen_openRightHalfPlane.mem_nhds hs₀_mem,
      hcont_h.eventually_ne hs₀_ne] with s hs h_ne
    have hφ₁_ne : φ₁ s + 1 ≠ 0 := fun h0 ↦ by
      have hre := mem_openRightHalfPlane_iff.mp (hφ₁.mapsTo hs)
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith
    have hφ₂_ne : φ₂ s + 1 ≠ 0 := fun h0 ↦ by
      have hre := mem_openRightHalfPlane_iff.mp (hφ₂.mapsTo hs)
      have := congrArg Complex.re h0; simp only [add_re, one_re, zero_re] at this; linarith
    have := (div_eq_div_iff hφ₁_ne hφ₂_ne).mp (hg_eq hs)
    exact add_right_cancel (mul_left_cancel₀ h_ne (by linear_combination this.symm))
  have hpre : IsPreconnected openRightHalfPlane := by
    rw [openRightHalfPlane_def]
    exact (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected
  have heq_open : EqOn φ₁ φ₂ openRightHalfPlane :=
    (hφ₁.differentiableOn.analyticOnNhd
      isOpen_openRightHalfPlane).eqOn_of_preconnected_of_eventuallyEq
      (hφ₂.differentiableOn.analyticOnNhd isOpen_openRightHalfPlane) hpre hs₀_mem hev_eq
  refine ⟨heq_open, ?_⟩
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ inv_pos.mpr (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨sub₁, hsub₁, hae₁⟩ := hφ₁.tendsto_boundary hu_pos hu_lim
  obtain ⟨sub₂, hsub₂, hae₂⟩ := hφ₂.tendsto_boundary
    (fun k ↦ hu_pos (sub₁ k)) (hu_lim.comp hsub₁.tendsto_atTop)
  filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
  have hseq_eq : (fun k : ℕ ↦ φ₁ ((u (sub₁ (sub₂ k)) : ℂ) + I * (ω : ℂ))) =
      fun k : ℕ ↦ φ₂ ((u (sub₁ (sub₂ k)) : ℂ) + I * (ω : ℂ)) := by
    ext k; apply heq_open
    rw [mem_openRightHalfPlane_iff, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul,
      ofReal_im, sub_zero, add_zero]
    exact hu_pos (sub₁ (sub₂ k))
  exact tendsto_nhds_unique (hω₁.comp hsub₂.tendsto_atTop)
    (by simpa [Function.comp_def, ← hseq_eq] using hω₂)

/-! ### 2. Norm Ratio and Weak-Null Necessary Conditions (`main.tex:294-307`) -/

/-- **Norm-ratio necessary condition**: for a bounded monomial operator $T(x^n) = c_n x^{p_n}$,
$|c_n| \sqrt{\frac{2n + 1}{2\,\mathrm{Re}(p_n) + 1}} \le \|T\|$. -/
theorem IsMonomialOperator.norm_mul_sqrt_le
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c p : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < (p n).re} (hT : IsMonomialOperator T c p hp)
    (n : ℕ) :
    ‖c n‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (p n).re + 1)) ≤ ‖T‖ := by
  have hpos : 0 < ‖natMonomialLp n‖ := by
    rw [norm_natMonomialLp]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [← norm_smul_monomialLp_div_norm_natMonomialLp (c n) (hp n) n,
    ← isMonomialOperator_iff.mp hT n]
  exact (div_le_iff₀ hpos).mpr (T.le_opNorm (natMonomialLp n))

private lemma one_le_affine_ratio_mul {a b : ℝ} (ha : 0 ≤ a) (hb : -1 / 2 < b) (n : ℕ) :
    1 ≤ (a + 2 * b + 1) * ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : 0 < 2 * (a * (n : ℝ) + b) + 1 := by nlinarith
  rw [mul_div_assoc', one_le_div hden]
  nlinarith

/-- For any bounded affine-index monomial operator $T(x^n) = c_n x^{a n + b}$ ($a \ge 0$,
$b > -1/2$), the coefficient sequence $(c_n)$ is bounded. -/
theorem IsAffineIndexMonomialOperator.norm_le
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb) :
    ∃ M : ℝ, ∀ n : ℕ, ‖c n‖ ≤ M := by
  refine ⟨‖T‖ * Real.sqrt (a + 2 * b + 1), fun n ↦ ?_⟩
  have hconst_pos : 0 < a + 2 * b + 1 := by linarith
  have hratio_le : 1 ≤ Real.sqrt (a + 2 * b + 1) *
      Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1)) := by
    have hsqrt_le := Real.sqrt_le_sqrt (one_le_affine_ratio_mul ha hb n)
    rwa [Real.sqrt_one, Real.sqrt_mul hconst_pos.le] at hsqrt_le
  have hT_mon : IsMonomialOperator T c (fun k : ℕ ↦ ((a * (k : ℝ) + b : ℝ) : ℂ))
      (fun k ↦ by simp only [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) :=
    isMonomialOperator_iff.mpr (isAffineIndexMonomialOperator_iff.mp hT)
  have hnorm_le := hT_mon.norm_mul_sqrt_le n
  simp only [ofReal_re] at hnorm_le
  calc ‖c n‖ = ‖c n‖ * 1 := (mul_one _).symm
    _ ≤ ‖c n‖ * (Real.sqrt (a + 2 * b + 1) *
          Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1))) :=
        mul_le_mul_of_nonneg_left hratio_le (norm_nonneg _)
    _ = Real.sqrt (a + 2 * b + 1) *
          (‖c n‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1))) := by ring
    _ ≤ Real.sqrt (a + 2 * b + 1) * ‖T‖ :=
        mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)
    _ = ‖T‖ * Real.sqrt (a + 2 * b + 1) := mul_comm _ _

/-- **Complete continuity of compact Hilbert-space operators**: if $T : H_1 \to H_2$ is compact
and $(e_n)$ is a bounded sequence converging weakly to $0$, then $\|T e_n\| \to 0$. -/
theorem tendsto_norm_apply_zero_of_isCompactOperator
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} (hT : IsCompactOperator T) {e : ℕ → H₁}
    (hbdd : ∃ B : ℝ, ∀ n : ℕ, ‖e n‖ ≤ B)
    (hweak : ∀ g : H₁, Tendsto (fun n : ℕ ↦ ⟪g, e n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ‖T (e n)‖) atTop (𝓝 0) := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  let B' : ℝ := max B 1
  have he_mem : ∀ n : ℕ, e n ∈ closedBall (0 : H₁) B' := fun n ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (hB n).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε ^ 2 / (2 * (‖T‖ * B' + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K, hK_comp, hTK⟩ := hT.image_closedBall_subset_compact B'
  have htb : TotallyBounded (T '' closedBall (0 : H₁) B') := hK_comp.totallyBounded.subset hTK
  obtain ⟨t, _, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ_pos
  have hfin_ev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ ht_fin.toFinset, ‖⟪T.adjoint y, e n⟫_ℂ‖ < ε ^ 2 / 2 :=
    (Finset.eventually_all ht_fin.toFinset).mpr fun y _ ↦ by
      have hlim : Tendsto (fun n : ℕ ↦ ‖⟪T.adjoint y, e n⟫_ℂ‖) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (continuous_norm.continuousAt.tendsto.comp (hweak (T.adjoint y)))
      exact hlim.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hfin_ev
  obtain ⟨N, hN⟩ := hfin_ev
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hTen_mem : T (e n) ∈ T '' closedBall (0 : H₁) B' := ⟨e n, he_mem n, rfl⟩
  obtain ⟨y, hy_mem, hy_dist⟩ := mem_iUnion₂.mp (ht_cov hTen_mem)
  have hy_ball : ‖T (e n) - y‖ < δ := by simpa [dist_eq_norm] using hy_dist
  have hTen_le : ‖T (e n)‖ ≤ ‖T‖ * B' :=
    (T.le_opNorm (e n)).trans (mul_le_mul_of_nonneg_left ((hB n).trans (le_max_left _ _))
      (norm_nonneg T))
  have hsq_eq : ‖T (e n)‖ ^ 2 = ‖⟪T (e n), T (e n)⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]; simp [Complex.norm_real, ← Complex.ofReal_pow]
  have hsplit : ⟪T (e n), T (e n)⟫_ℂ = ⟪y, T (e n)⟫_ℂ + ⟪T (e n) - y, T (e n)⟫_ℂ := by
    rw [← inner_add_left, add_sub_cancel]
  have hterm1 : ‖⟪y, T (e n)⟫_ℂ‖ < ε ^ 2 / 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hN n hn y (ht_fin.mem_toFinset.mpr hy_mem)
  have hterm2 : ‖⟪T (e n) - y, T (e n)⟫_ℂ‖ < ε ^ 2 / 2 := by
    calc ‖⟪T (e n) - y, T (e n)⟫_ℂ‖
        ≤ ‖T (e n) - y‖ * ‖T (e n)‖ := norm_inner_le_norm _ _
      _ ≤ δ * (‖T‖ * B') := by gcongr
      _ < δ * (‖T‖ * B' + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
      _ = ε ^ 2 / 2 := by
          dsimp [δ]; field_simp [show ‖T‖ * B' + 1 ≠ 0 by positivity]
  have hsq_lt : ‖T (e n)‖ ^ 2 < ε ^ 2 := by
    rw [hsq_eq, hsplit]; exact (norm_add_le _ _).trans_lt (by linarith)
  nlinarith [norm_nonneg (T (e n))]

/-- For a compact monomial operator $T(x^n) = c_n x^{p_n}$,
$|c_n| \sqrt{\frac{2n + 1}{2\,\mathrm{Re}(p_n) + 1}} \to 0$. -/
theorem IsMonomialOperator.tendsto_norm_mul_sqrt_zero_of_isCompactOperator
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c p : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < (p n).re} (hT : IsMonomialOperator T c p hp)
    (hcomp : IsCompactOperator T) :
    Tendsto (fun n : ℕ ↦ ‖c n‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (p n).re + 1)))
      atTop (𝓝 0) := by
  have hlim := tendsto_norm_apply_zero_of_isCompactOperator hcomp
    ⟨1, fun n ↦ (norm_normalizedNatMonomialLp n).le⟩ tendsto_inner_normalizedNatMonomialLp_zero
  have heq : (fun n : ℕ ↦ ‖T (normalizedNatMonomialLp n)‖) =
      fun n : ℕ ↦ ‖c n‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (p n).re + 1)) := by
    ext n
    rw [normalizedNatMonomialLp_def, map_smul, norm_smul, isMonomialOperator_iff.mp hT n,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← norm_smul_monomialLp_div_norm_natMonomialLp, norm_natMonomialLp, div_inv_eq_mul,
      mul_comm (Real.sqrt _)]
  rwa [heq] at hlim

/-- For any compact affine-index monomial operator $T(x^n) = c_n x^{a n + b}$ ($a \ge 0$,
$b > -1/2$), $c_n \to 0$. -/
theorem IsAffineIndexMonomialOperator.tendsto_zero_of_isCompactOperator
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb) (hcomp : IsCompactOperator T) :
    Tendsto c atTop (𝓝 0) := by
  have hT_mon : IsMonomialOperator T c (fun k : ℕ ↦ ((a * (k : ℝ) + b : ℝ) : ℂ))
      (fun k ↦ by simp only [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) :=
    isMonomialOperator_iff.mpr (isAffineIndexMonomialOperator_iff.mp hT)
  have hratio : Tendsto
      (fun n : ℕ ↦ Real.sqrt (a + 2 * b + 1) *
        (‖c n‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1))))
      atTop (𝓝 0) := by
    simpa using (hT_mon.tendsto_norm_mul_sqrt_zero_of_isCompactOperator hcomp).const_mul
      (Real.sqrt (a + 2 * b + 1))
  have hconst_pos : 0 < a + 2 * b + 1 := by linarith
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    hratio)
  have hsqrt_le := Real.sqrt_le_sqrt (one_le_affine_ratio_mul ha hb n)
  rw [Real.sqrt_one, Real.sqrt_mul hconst_pos.le] at hsqrt_le
  calc ‖c n‖ = ‖c n‖ * 1 := (mul_one _).symm
    _ ≤ ‖c n‖ * (Real.sqrt (a + 2 * b + 1) *
          Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _)
    _ = Real.sqrt (a + 2 * b + 1) *
          (‖c n‖ * Real.sqrt ((2 * (n : ℝ) + 1) / (2 * (a * (n : ℝ) + b) + 1))) := by ring

/-! ### 3. Diagonal Monomial Non-Compactness (`main.tex:288-290`) -/

private lemma setLIntegral_iUnion_fin_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : α → ℝ≥0∞) : ∀ (N : ℕ) (s : Fin N → Set α),
      ∫⁻ x in ⋃ k : Fin N, s k, w x ∂μ ≤ ∑ k : Fin N, ∫⁻ x in s k, w x ∂μ
  | 0, _ => by simp
  | N + 1, s => by
    rw [Set.iUnion_fin_add_one_eq_iUnion_succ, Fin.sum_univ_succ]
    exact (lintegral_union_le w _ _).trans
      (add_le_add le_rfl (setLIntegral_iUnion_fin_le w N (s ∘ Fin.succ)))

private lemma Icc_subset_iUnion_fin_subinterval {A B : ℝ} (hAB : A < B) {N : ℕ} (hN : 0 < N) :
    Icc A B ⊆
      ⋃ k : Fin N,
        Icc (A + 2 * (k : ℝ) * ((B - A) / (2 * N)))
          (A + 2 * ((k : ℝ) + 1) * ((B - A) / (2 * N))) := by
  let L : ℝ := (B - A) / (2 * N)
  have hL : 0 < L := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro ω ⟨hA, hB⟩
  rw [mem_iUnion]
  let idx : ℕ := min (N - 1) (Nat.floor ((ω - A) / (2 * L)))
  have hidx_lt : idx < N := (min_le_left _ _).trans_lt (Nat.sub_lt hN zero_lt_one)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  have hfrac_nonneg : 0 ≤ (ω - A) / (2 * L) := div_nonneg (sub_nonneg.mpr hA) (by positivity)
  have hfrac_le : (ω - A) / (2 * L) ≤ N := by
    rw [div_le_iff₀ (by positivity)]
    have h2NL : 2 * (N : ℝ) * L = B - A := by dsimp [L]; field_simp [hN_pos.ne']
    nlinarith
  have hlo : (idx : ℝ) ≤ (ω - A) / (2 * L) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hfrac_nonneg)
  have hhi : (ω - A) / (2 * L) ≤ (idx : ℝ) + 1 := by
    rcases le_or_gt (N - 1) (Nat.floor ((ω - A) / (2 * L))) with hle | hlt
    · have hidx_eq : idx = N - 1 := min_eq_left hle
      rw [hidx_eq, Nat.cast_sub hN, Nat.cast_one]; linarith
    · have hidx_eq : idx = Nat.floor ((ω - A) / (2 * L)) := min_eq_right hlt.le
      rw [hidx_eq]; exact (Nat.lt_floor_add_one _).le
  have hlo' : 2 * (idx : ℝ) * L ≤ ω - A := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp hlo; linarith
  have hhi' : ω - A ≤ 2 * ((idx : ℝ) + 1) * L := by
    have := (div_le_iff₀ (by positivity : 0 < 2 * L)).mp hhi; linarith
  exact ⟨by linarith, by linarith⟩

/-- **Agler–McCarthy diagonal monomial non-compactness**: no nonzero compact monomial operator on
$L^2(0, 1)$ has diagonal exponents $p_n = n$. -/
theorem IsMonomialOperator.eq_zero_of_id_of_isCompactOperator
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < ((n : ℂ)).re}
    (hT : IsMonomialOperator T c (fun n : ℕ ↦ (n : ℂ)) hp) (hcomp : IsCompactOperator T) :
    T = 0 := by
  have hT_aff : IsAffineIndexMonomialOperator T c 1 0 (by norm_num) (by norm_num) := by
    rw [isAffineIndexMonomialOperator_iff]
    intro n; simpa using isMonomialOperator_iff.mp hT n
  have hpair : IsMonomialSymbolPair c (fun n : ℕ ↦ (n : ℂ))
      (affineMonomialSymbolH T 1 0) (affineMonomialSymbolPhi 1 0) := by
    simpa using isMonomialSymbolPair_affine (by norm_num) (by norm_num)
      (Or.inl zero_lt_one) (by norm_num) hT_aff
  rcases isMonomialSymbolPair_iff.mp hpair with ⟨hh_sm, hφ_sym, _, _⟩
  let h := affineMonomialSymbolH T 1 0
  let φ := affineMonomialSymbolPhi 1 0
  have hφ_id : φ = id := by ext s; simp [φ, affineMonomialSymbolPhi_apply]
  have hvan : IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) :=
    (isCompactOperator_monomialOperator_iff hT hpair).mp hcomp
  have hμ_sq : ∀ (t : ℝ) {L : ℝ}, 0 < L →
      weightedCompMeasure h φ (halfPlaneCarlesonSquare t L) =
        ∫⁻ ω in Icc (t - L) (t + L), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) := by
    intro t L hL
    rw [weightedCompMeasure_apply h hφ_sym (measurableSet_halfPlaneCarlesonSquare t L)]
    have hset :
        {ω : ℝ | φ (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L} = Icc (t - L) (t + L) := by
      ext ω
      simp only [hφ_id, id_eq, mem_ofPred_eq, mem_halfPlaneCarlesonSquare_iff, mem_Icc,
        mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero, mul_im, ofReal_re, zero_add]
      exact ⟨fun hm ↦ ⟨hm.2.2.1, hm.2.2.2⟩, fun hm ↦ ⟨le_rfl, by linarith, hm.1, hm.2⟩⟩
    rw [hset]
  have hIcc_zero : ∀ A B : ℝ, A < B →
      ∫⁻ ω in Icc A B, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) = 0 := by
    intro A B hAB
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) (zero_le)
    let ε : ℝ := (δ : ℝ) / (2 * (B - A))
    have hε : 0 < ε := div_pos hδ (by positivity)
    obtain ⟨r, ⟨hr0, _⟩, hbound⟩ := (isVanishingHalfPlaneCarlesonMeasure_iff.mp hvan).2 ε hε
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((B - A) / (2 * r))
    have hN_pos : 0 < N := by
      by_contra h0
      have h0' : N = 0 := Nat.eq_zero_of_not_pos h0
      subst h0'; simp only [Nat.cast_zero] at hN_gt
      linarith [show 0 < (B - A) / (2 * r) by positivity]
    let L : ℝ := (B - A) / (2 * N)
    have hL_pos : 0 < L := by positivity
    have hL_lt : L < r := by
      dsimp [L]; rw [div_lt_iff₀ (by positivity)]
      have h1 : (B - A) / (2 * r) < N := hN_gt
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * r)).mp h1]
    let t : Fin N → ℝ := fun k ↦ A + (2 * (k : ℝ) + 1) * L
    have hcov : Icc A B ⊆ ⋃ k : Fin N, Icc (t k - L) (t k + L) := by
      refine (Icc_subset_iUnion_fin_subinterval hAB hN_pos).trans ?_
      intro ω hω; rw [mem_iUnion] at hω ⊢
      rcases hω with ⟨k, hk⟩
      dsimp only [t, L] at hk ⊢
      exact ⟨k, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
    have hle_sum : ∫⁻ ω in Icc A B, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) ≤
        ∑ k : Fin N, ∫⁻ ω in Icc (t k - L) (t k + L), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) :=
      (lintegral_mono_set hcov).trans (setLIntegral_iUnion_fin_le _ N _)
    have hterm : ∀ k : Fin N,
        ∫⁻ ω in Icc (t k - L) (t k + L), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) ≤
          ENNReal.ofReal (ε * (2 * L)) := fun k ↦ by
      rw [← hμ_sq (t k) hL_pos]
      refine hbound (t k) hL_pos (mem_vanishingCarlesonRegion_iff.mpr ?_)
      exact ⟨by rw [mem_openRightHalfPlane_iff]; simp [hL_pos], Or.inl (by simp [hL_lt])⟩
    calc ∫⁻ ω in Icc A B, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
        ≤ ∑ _ : Fin N, ENNReal.ofReal (ε * (2 * L)) :=
          hle_sum.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (ε * (2 * L)) := by simp
      _ = ENNReal.ofReal ((N : ℝ) * (ε * (2 * L))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ = ENNReal.ofReal ((δ : ℝ) / 2) := by
          congr 1; dsimp [ε, L]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          field_simp [hN_ne, show B - A ≠ 0 by linarith]
      _ ≤ (δ : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_nonneg δ])
      _ = 0 + (δ : ℝ≥0∞) := (zero_add _).symm
  have hae_zero : ∀ᵐ ω : ℝ, h (I * (ω : ℂ)) = 0 := by
    let s : ℕ → Set ℝ := fun n ↦ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
    have hs_mono : Monotone s := fun m n hmn ω hω ↦
      ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hω.1],
       by linarith [Nat.cast_le (α := ℝ).mpr hmn, hω.2]⟩
    have hs_dir : Directed (· ⊆ ·) s := hs_mono.directed_le
    have huniv : ⋃ n : ℕ, s n = Set.univ := by
      ext ω; simp only [mem_iUnion, s, mem_Icc, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge |ω|
      exact ⟨n, by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
    have hlint_univ : ∫⁻ ω : ℝ, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) = 0 := by
      rw [← setLIntegral_univ, ← huniv, setLIntegral_iUnion_of_directed _ hs_dir]
      have h0 : ∀ n : ℕ, ∫⁻ ω in s n, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) = 0 := fun n ↦
        hIcc_zero _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp_rw [h0]; simp
    have hae_ofReal : ∀ᵐ ω : ℝ, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) = 0 :=
      (lintegral_eq_zero_iff'
        (hh_sm.aestronglyMeasurable_boundary.norm.pow 2).aemeasurable.ennreal_ofReal).mp
        hlint_univ
    filter_upwards [hae_ofReal] with ω hω
    rw [ENNReal.ofReal_eq_zero] at hω
    exact norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (h (I * (ω : ℂ)))]) (norm_nonneg _))
  have hμ := (exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure hp hpair).mp ⟨T, hT⟩
  have hadj_eq : (hardyConj T).adjoint = weightedCompCLM hh_sm hφ_sym hμ :=
    eq_weightedCompCLM hh_sm hφ_sym hμ (hardyConj T).adjoint
      (fun G _ hs ↦ hardyConj_adjoint_eval_eq_weightedComp hT hpair G hs)
  have hadj_zero : (hardyConj T).adjoint = 0 := by
    refine ContinuousLinearMap.ext fun F ↦ ?_
    have hbdry : ∀ᵐ ω : ℝ,
        HalfPlaneH2Space.canonicalExt (weightedCompCLM hh_sm hφ_sym hμ F) (I * (ω : ℂ)) =
          0 := by
      filter_upwards [weightedCompCLM_canonicalExt_ae hh_sm hφ_sym hμ F, hae_zero] with ω hF hh0
      dsimp only [h] at hh0
      rw [hF, hh0, zero_mul]
    have hsq : ‖(hardyConj T).adjoint F‖ ^ 2 = 0 := by
      rw [hadj_eq, HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt]
      have h0_int :
          (fun ω : ℝ ↦
            ‖HalfPlaneH2Space.canonicalExt (weightedCompCLM hh_sm hφ_sym hμ F)
              (I * (ω : ℂ))‖ ^ 2) =ᵐ[volume] fun _ : ℝ ↦ (0 : ℝ) :=
        hbdry.mono fun _ hω ↦ by simp [hω]
      rw [integral_congr_ae h0_int]
      simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hconj_zero : hardyConj T = 0 := by
    rw [← ContinuousLinearMap.adjoint_adjoint (hardyConj T), hadj_zero, map_zero]
  have hzero : unitIntervalConj (hardyConj T) = 0 := by
    rw [hconj_zero]; ext u; simp [unitIntervalConj_apply]
  rwa [unitIntervalConj_hardyConj] at hzero

/-- For a compact monomial operator with diagonal exponents $p_n = n$, all coefficients vanish. -/
theorem IsMonomialOperator.coeff_eq_zero_of_id_of_isCompactOperator
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < ((n : ℂ)).re}
    (hT : IsMonomialOperator T c (fun n : ℕ ↦ (n : ℂ)) hp) (hcomp : IsCompactOperator T)
    (n : ℕ) : c n = 0 := by
  have h0 := hT.eq_zero_of_id_of_isCompactOperator hcomp
  have hn := isMonomialOperator_iff.mp hT n
  rw [h0, zero_apply] at hn
  have hmon_ne : monomialLp (n : ℂ) (hp n) ≠ 0 := by
    intro hm0
    have hinner := inner_monomialLp (hp n) (hp n)
    rw [hm0, inner_zero_left] at hinner
    have hne : star (n : ℂ) + (n : ℂ) + 1 ≠ 0 := fun hzero ↦ by
      have hre := congrArg Complex.re hzero
      simp only [add_re, star_def, conj_re, natCast_re, one_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_ne_zero hne hinner.symm
  by_contra hcn
  exact hmon_ne ((smul_eq_zero.mp hn.symm).resolve_left hcn)

/-! ### 4. Affine-Index Boundedness Criterion (Corollary 2.2, `main.tex:256-273`) -/

/-- Uniform unit-interval $L^2$ condition:
$\sup_{t \in \mathbb{R}} \int_t^{t+1} |h(i\omega)|^2\,d\omega < \infty$. -/
def HasUniformUnitIntervalL2Bound (h : ℂ → ℂ) : Prop :=
  (∀ t : ℝ, IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) (Icc t (t + 1)) volume) ∧
    ∃ M : ℝ, ∀ t : ℝ, ∫ ω in Icc t (t + 1), ‖h (I * (ω : ℂ))‖ ^ 2 ≤ M

/-- Definitional formula for `HasUniformUnitIntervalL2Bound`. -/
theorem hasUniformUnitIntervalL2Bound_def (h : ℂ → ℂ) :
    HasUniformUnitIntervalL2Bound h =
      ((∀ t : ℝ, IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) (Icc t (t + 1)) volume) ∧
        ∃ M : ℝ, ∀ t : ℝ, ∫ ω in Icc t (t + 1), ‖h (I * (ω : ℂ))‖ ^ 2 ≤ M) := by rfl

/-- Equivalence characterization for `HasUniformUnitIntervalL2Bound`. -/
@[simp, grind =]
theorem hasUniformUnitIntervalL2Bound_iff {h : ℂ → ℂ} :
    HasUniformUnitIntervalL2Bound h ↔
      (∀ t : ℝ, IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) (Icc t (t + 1)) volume) ∧
        ∃ M : ℝ, ∀ t : ℝ, ∫ ω in Icc t (t + 1), ‖h (I * (ω : ℂ))‖ ^ 2 ≤ M := Iff.rfl

/-- `lintegral` characterization of `HasUniformUnitIntervalL2Bound` under boundary
a.e.-measurability. -/
theorem hasUniformUnitIntervalL2Bound_iff_lintegral {h : ℂ → ℂ}
    (hh : AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume) :
    HasUniformUnitIntervalL2Bound h ↔
      ∃ M : ℝ≥0, ∀ t : ℝ,
        ∫⁻ ω in Icc t (t + 1), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) ≤ (M : ℝ≥0∞) := by
  constructor
  · rintro ⟨hint, M, hM⟩
    refine ⟨Real.toNNReal (max M 0), fun t ↦ ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (hint t)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hM t).trans ((le_max_left M 0).trans_eq
      (Real.coe_toNNReal _ (le_max_right M 0)).symm))
  · rintro ⟨M, hM⟩
    have hint : ∀ t : ℝ,
        IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) (Icc t (t + 1)) volume := fun t ↦ by
      refine ⟨(hh.norm.pow 2).restrict, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact (hM t).trans_lt ENNReal.coe_lt_top
    refine ⟨hint, (M : ℝ), fun t ↦ ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hh.norm.pow 2).restrict]
    exact ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg M)
      (by simpa [ENNReal.ofReal_coe_nnreal] using hM t)

private lemma aestronglyMeasurable_affine_boundary (a b : ℝ) :
    AEStronglyMeasurable (fun ω : ℝ ↦ affineMonomialSymbolPhi a b (I * (ω : ℂ))) volume := by
  have hcont : Continuous (fun ω : ℝ ↦ affineMonomialSymbolPhi a b (I * (ω : ℂ))) := by
    rw [affineMonomialSymbolPhi_def]
    exact (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).add
      continuous_const
  exact hcont.aestronglyMeasurable

/-- For $2 L < \beta := b + (1 - a) / 2$, the Carleson square $Q_{t, L}$ is disjoint from the
line $\mathrm{Re}(s) = \beta$ supporting $\mu_{h, \varphi_{a, b}}$. -/
theorem weightedCompMeasure_affine_carlesonSquare_of_lt (h : ℂ → ℂ) {a b t L : ℝ}
    (hL : 2 * L < b + (1 - a) / 2) :
    weightedCompMeasure h (affineMonomialSymbolPhi a b) (halfPlaneCarlesonSquare t L) = 0 := by
  rw [weightedCompMeasure_apply_of_aemeasurable h
    (aestronglyMeasurable_affine_boundary a b).aemeasurable
    (measurableSet_halfPlaneCarlesonSquare t L)]
  have hempty :
      {ω : ℝ | affineMonomialSymbolPhi a b (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hm
    rcases mem_halfPlaneCarlesonSquare_iff.mp hm with ⟨_, hre, _, _⟩
    simp only [affineMonomialSymbolPhi_apply, add_re, mul_re, ofReal_re, I_re, zero_mul, I_im,
      ofReal_im, mul_zero, sub_zero] at hre
    linarith
  rw [hempty, setLIntegral_empty]

/-- For $a > 0$ and $0 \le \beta \le 2 L$,
$\mu_{h, \varphi_{a, b}}(Q_{t, L}) = \int_{(t - L)/a}^{(t + L)/a} |h(i\omega)|^2\,d\omega$. -/
theorem weightedCompMeasure_affine_carlesonSquare_of_le (h : ℂ → ℂ) {a b t L : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ b + (1 - a) / 2) (hL : b + (1 - a) / 2 ≤ 2 * L) :
    weightedCompMeasure h (affineMonomialSymbolPhi a b) (halfPlaneCarlesonSquare t L) =
      ∫⁻ ω in Icc ((t - L) / a) ((t + L) / a), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) := by
  rw [weightedCompMeasure_apply_of_aemeasurable h
    (aestronglyMeasurable_affine_boundary a b).aemeasurable
    (measurableSet_halfPlaneCarlesonSquare t L)]
  have hset : {ω : ℝ | affineMonomialSymbolPhi a b (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L} =
      Icc ((t - L) / a) ((t + L) / a) := by
    ext ω
    simp only [mem_ofPred_eq, mem_halfPlaneCarlesonSquare_iff, mem_Icc,
      affineMonomialSymbolPhi_apply, add_re, mul_re, ofReal_re, I_re, zero_mul, I_im, one_mul,
      ofReal_im, mul_zero, sub_zero, add_zero, add_im, mul_im, zero_add]
    exact ⟨fun ⟨_, _, him1, him2⟩ ↦ ⟨(div_le_iff₀' ha).mpr him1, (le_div_iff₀' ha).mpr him2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hβ, hL, (div_le_iff₀' ha).mp h1, (le_div_iff₀' ha).mp h2⟩⟩
  rw [hset]

private lemma Icc_len_subset_iUnion_unit (u R : ℝ) :
    Icc u (u + R) ⊆ ⋃ k : Fin (Nat.floor R + 1), Icc (u + (k : ℝ)) (u + (k : ℝ) + 1) := by
  intro ω ⟨h1, h2⟩
  rw [mem_iUnion]
  let idx : ℕ := min (Nat.floor R) (Nat.floor (ω - u))
  have hidx_lt : idx < Nat.floor R + 1 := (min_le_left _ _).trans_lt (Nat.lt_succ_self _)
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  have hlo : (idx : ℝ) ≤ ω - u :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (sub_nonneg.mpr h1))
  have hhi : ω - u ≤ (idx : ℝ) + 1 := by
    dsimp only [idx]
    rcases le_or_gt (Nat.floor R) (Nat.floor (ω - u)) with hle | hlt
    · rw [min_eq_left hle]; exact (by linarith : ω - u ≤ R).trans (Nat.lt_floor_add_one R).le
    · rw [min_eq_right hlt.le]; exact (Nat.lt_floor_add_one _).le
  exact ⟨by linarith, by linarith⟩

/-- **Carleson equivalence for affine-index symbols**: for $a > 0$ and
$\beta = b + (1 - a)/2 > 0$, $\mu_{h, \varphi_{a, b}}$ is a half-plane Carleson measure if and
only if $h$ satisfies `HasUniformUnitIntervalL2Bound h`. -/
theorem isHalfPlaneCarlesonMeasure_affine_iff {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    {a b : ℝ} (ha : 0 < a) (hβ : 0 < b + (1 - a) / 2) :
    IsHalfPlaneCarlesonMeasure (weightedCompMeasure h (affineMonomialSymbolPhi a b)) ↔
      HasUniformUnitIntervalL2Bound h := by
  let β : ℝ := b + (1 - a) / 2
  have hφ : IsHalfPlaneCompositionSymbol (affineMonomialSymbolPhi a b) :=
    (isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff a b).mpr
      ⟨ha.le, hβ.le, Or.inl ha⟩
  rw [hasUniformUnitIntervalL2Bound_iff_lintegral hh.aestronglyMeasurable_boundary,
    isHalfPlaneCarlesonMeasure_iff]
  constructor
  · rintro ⟨C, hC⟩
    rcases isHalfPlaneCarlesonMeasureWith_iff.mp hC with ⟨_, hC_sq⟩
    let L₀ : ℝ := max (a / 2) (β / 2)
    have hL₀_pos : 0 < L₀ := by positivity
    have hβ_le : β ≤ 2 * L₀ := by linarith [le_max_right (a / 2) (β / 2)]
    have ha_le : a / 2 ≤ L₀ := le_max_left _ _
    refine ⟨C * Real.toNNReal (2 * L₀), fun u ↦ ?_⟩
    let t : ℝ := a * (u + 1 / 2)
    have hsub : Icc u (u + 1) ⊆ Icc ((t - L₀) / a) ((t + L₀) / a) := fun ω ⟨h1, h2⟩ ↦
      ⟨(div_le_iff₀ ha).mpr (by dsimp [t]; nlinarith),
       (le_div_iff₀ ha).mpr (by dsimp [t]; nlinarith)⟩
    calc ∫⁻ ω in Icc u (u + 1), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
        ≤ ∫⁻ ω in Icc ((t - L₀) / a) ((t + L₀) / a), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) :=
          lintegral_mono_set hsub
      _ = weightedCompMeasure h (affineMonomialSymbolPhi a b) (halfPlaneCarlesonSquare t L₀) :=
          (weightedCompMeasure_affine_carlesonSquare_of_le h ha hβ.le hβ_le).symm
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (2 * L₀) := hC_sq t hL₀_pos
      _ = ((C * Real.toNNReal (2 * L₀) : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.coe_mul]; congr 1
  · rintro ⟨M, hM⟩
    let C : ℝ≥0 := M * Real.toNNReal (1 / a + 1 / β)
    refine ⟨C, isHalfPlaneCarlesonMeasureWith_iff.mpr
      ⟨weightedCompMeasure_compl_closedRightHalfPlane h hφ, fun t L hL ↦ ?_⟩⟩
    by_cases hlt : 2 * L < β
    · rw [weightedCompMeasure_affine_carlesonSquare_of_lt h hlt]; exact zero_le
    · have hβ_le : β ≤ 2 * L := not_lt.mp hlt
      rw [weightedCompMeasure_affine_carlesonSquare_of_le h ha hβ.le hβ_le]
      let u : ℝ := (t - L) / a
      let R : ℝ := 2 * L / a
      have hR_nonneg : 0 ≤ R := by positivity
      have hcov : Icc ((t - L) / a) ((t + L) / a) ⊆
          ⋃ k : Fin (Nat.floor R + 1), Icc (u + (k : ℝ)) (u + (k : ℝ) + 1) := by
        have heq : (t + L) / a = u + R := by dsimp [u, R]; field_simp [ha.ne']; ring
        rw [heq]; exact Icc_len_subset_iUnion_unit u R
      have hN_le : ((Nat.floor R + 1 : ℕ) : ℝ) ≤ (1 / a + 1 / β) * (2 * L) := by
        have hfl : (Nat.floor R : ℝ) ≤ R := Nat.floor_le hR_nonneg
        have h1_le : 1 ≤ (1 / β) * (2 * L) := by
          rw [one_div_mul_eq_div, one_le_div hβ]; exact hβ_le
        calc ((Nat.floor R + 1 : ℕ) : ℝ) = (Nat.floor R : ℝ) + 1 := by push_cast; ring
          _ ≤ R + 1 := add_le_add_left hfl 1
          _ ≤ (1 / a) * (2 * L) + (1 / β) * (2 * L) := by
              refine add_le_add ?_ h1_le; dsimp [R]; rw [one_div_mul_eq_div]
          _ = (1 / a + 1 / β) * (2 * L) := by ring
      calc ∫⁻ ω in Icc ((t - L) / a) ((t + L) / a), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
          ≤ ∑ k : Fin (Nat.floor R + 1),
              ∫⁻ ω in Icc (u + (k : ℝ)) (u + (k : ℝ) + 1),
                ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) :=
            (lintegral_mono_set hcov).trans (setLIntegral_iUnion_fin_le _ _ _)
        _ ≤ ∑ _ : Fin (Nat.floor R + 1), (M : ℝ≥0∞) := Finset.sum_le_sum fun k _ ↦ hM (u + k)
        _ = ((Nat.floor R + 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by simp
        _ = (M : ℝ≥0∞) * ENNReal.ofReal ((Nat.floor R + 1 : ℕ) : ℝ) := by
            rw [mul_comm, ENNReal.ofReal_natCast]
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal ((1 / a + 1 / β) * (2 * L)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hN_le) (M : ℝ≥0∞)
        _ = (C : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by
            rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc]; congr 1

/-- **Affine-index boundedness criterion**: for $a > 0$ and $\beta = b + (1 - a)/2 > 0$ with
Smirnov interpolant $h(n + 1/2) = \overline{c_n}$, a bounded monomial operator
$T(x^n) = c_n x^{a n + b}$ exists on $L^2(0, 1)$ if and only if
`HasUniformUnitIntervalL2Bound h`. -/
theorem exists_affineIndexMonomialOperator_iff_hasUniformUnitIntervalL2Bound
    {c : ℕ → ℂ} {a b : ℝ} (ha : 0 < a) (hβ : 0 < b + (1 - a) / 2)
    {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hc : ∀ n : ℕ, h ((n : ℂ) + 1 / 2) = star (c n)) :
    (∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      IsAffineIndexMonomialOperator T c a b ha.le (by linarith)) ↔
      HasUniformUnitIntervalL2Bound h := by
  let p : ℕ → ℂ := fun n ↦ ((a * (n : ℝ) + b : ℝ) : ℂ)
  have hb : -1 / 2 < b := by linarith
  have hp : ∀ n : ℕ, -1 / 2 < (p n).re := fun n ↦ by
    simp only [p, ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hφ : IsHalfPlaneCompositionSymbol (affineMonomialSymbolPhi a b) :=
    (isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff a b).mpr
      ⟨ha.le, hβ.le, Or.inl ha⟩
  have hpair : IsMonomialSymbolPair c p h (affineMonomialSymbolPhi a b) := by
    rw [isMonomialSymbolPair_iff]
    refine ⟨hh, hφ, hc, fun n _ ↦ ?_⟩
    rw [affineMonomialSymbolPhi_nat_add_half]
    simp [p, Complex.conj_ofReal]
  have hequiv :
      (∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
        IsAffineIndexMonomialOperator T c a b ha.le hb) ↔
      (∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
        IsMonomialOperator T c p hp) :=
    exists_congr fun T ↦ isAffineIndexMonomialOperator_iff.trans isMonomialOperator_iff.symm
  rw [hequiv, exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure hp hpair,
    isHalfPlaneCarlesonMeasure_affine_iff hh ha hβ]

/-- Any bounded affine-index monomial operator $T(x^n) = c_n x^{a n + b}$ ($a > 0$,
$b + (1 - a)/2 > 0$) has `HasUniformUnitIntervalL2Bound (affineMonomialSymbolH T a b)`. -/
theorem IsAffineIndexMonomialOperator.hasUniformUnitIntervalL2Bound_affineMonomialSymbolH
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb)
    (ha_pos : 0 < a) (hβ_pos : 0 < b + (1 - a) / 2) :
    HasUniformUnitIntervalL2Bound (affineMonomialSymbolH T a b) :=
  (exists_affineIndexMonomialOperator_iff_hasUniformUnitIntervalL2Bound
    ha_pos hβ_pos (isInHalfPlaneSmirnov_affineMonomialSymbolH T a b)
    (affineMonomialSymbolH_nat_add_half hT)).mp ⟨T, hT⟩

/-! ### 5. Section 2 Example: $c_n \to 0$ yet Unbounded (`main.tex:275-282`) -/

/-- Coefficients $c_n = (n + 1/2) e^{-(n + 1/2)}$ for the decaying-coefficient unbounded example. -/
def expDecayCoeff (n : ℕ) : ℂ :=
  ((n : ℂ) + 1 / 2) * Complex.exp (-((n : ℂ) + 1 / 2))

/-- Definitional formula for `expDecayCoeff`. -/
theorem expDecayCoeff_def :
    expDecayCoeff = fun n : ℕ ↦ ((n : ℂ) + 1 / 2) * Complex.exp (-((n : ℂ) + 1 / 2)) := by rfl

/-- Evaluation formula for `expDecayCoeff`. -/
@[simp]
theorem expDecayCoeff_apply (n : ℕ) :
    expDecayCoeff n = ((n : ℂ) + 2⁻¹) * Complex.exp (-((n : ℂ) + 2⁻¹)) := by
  simp [expDecayCoeff]

/-- Associated Smirnov symbol $h(s) = s e^{-s}$ for `expDecayCoeff`. -/
def expDecaySymbol (s : ℂ) : ℂ :=
  s * Complex.exp (-s)

/-- Definitional formula for `expDecaySymbol`. -/
theorem expDecaySymbol_def : expDecaySymbol = fun s : ℂ ↦ s * Complex.exp (-s) := by rfl

/-- Evaluation formula for `expDecaySymbol`. -/
@[simp]
theorem expDecaySymbol_apply (s : ℂ) : expDecaySymbol s = s * Complex.exp (-s) := by rfl

/-- The coefficients $c_n = (n + 1/2) e^{-(n + 1/2)}$ tend to $0$. -/
theorem tendsto_expDecayCoeff_zero : Tendsto expDecayCoeff atTop (𝓝 0) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2)))
      atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    simpa [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hadd
  have heq : expDecayCoeff =
      fun n : ℕ ↦ ((((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
    ext n
    rw [expDecayCoeff, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [heq]
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal

/-- $s \mapsto s e^{-s}$ belongs to the Smirnov class `IsInHalfPlaneSmirnov`. -/
theorem isInHalfPlaneSmirnov_expDecaySymbol : IsInHalfPlaneSmirnov expDecaySymbol := by
  have hcont : Continuous expDecaySymbol := by
    rw [expDecaySymbol_def]; exact continuous_id.mul (Complex.continuous_exp.comp continuous_neg)
  have hdiff : DifferentiableOn ℂ expDecaySymbol openRightHalfPlane := by
    rw [expDecaySymbol_def]
    exact (differentiable_id.mul
      (Complex.differentiable_exp.comp differentiable_neg)).differentiableOn
  have hlim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ expDecaySymbol ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (expDecaySymbol (I * (ω : ℂ)))) := fun u _ hu_lim ↦ by
    refine ⟨id, strictMono_id, Filter.Eventually.of_forall fun ω ↦ ?_⟩
    have hpt : Tendsto (fun k : ℕ ↦ (u k : ℂ) + I * (ω : ℂ)) atTop (𝓝 (I * (ω : ℂ))) := by
      simpa using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim).add tendsto_const_nhds
    exact hcont.continuousAt.tendsto.comp hpt
  let g : ℂ → ℂ := fun s ↦ s ^ 0 * expDecaySymbol s / (s + 1) ^ 2
  have hs1_ne : ∀ s ∈ openRightHalfPlane, s + 1 ≠ 0 := fun s hs h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at this; linarith [mem_openRightHalfPlane_iff.mp hs]
  have hg_diff : DifferentiableOn ℂ g openRightHalfPlane :=
    ((differentiableOn_const 1).mul hdiff).div
      ((differentiableOn_id.add (differentiableOn_const 1)).pow 2)
      (fun s hs ↦ pow_ne_zero 2 (hs1_ne s hs))
  have hg_le : ∀ x : ℝ, 0 < x → ∀ ω : ℝ,
      ‖g ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤ (1 + ω ^ 2)⁻¹ := by
    intro x hx ω
    let s : ℂ := (x : ℂ) + I * (ω : ℂ)
    have hs_re : s.re = x := by simp [s]
    have hs_im : s.im = ω := by simp [s]
    have hs_le : ‖s‖ ≤ ‖s + 1‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      simp only [Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero, hs_re, hs_im]
      nlinarith
    have hexp_le : ‖Complex.exp (-s)‖ ≤ 1 := by
      rw [Complex.norm_exp, neg_re, hs_re]; exact Real.exp_le_one_iff.mpr (by linarith)
    have h1ω_le : 1 + ω ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero, hs_re, hs_im]; nlinarith
    have hg_norm : ‖g s‖ ≤ ‖s + 1‖⁻¹ := by
      dsimp [g]; rw [pow_zero, one_mul, expDecaySymbol_apply, norm_div, norm_mul, norm_pow]
      have hs1_pos : 0 < ‖s + 1‖ :=
        norm_pos_iff.mpr (hs1_ne s (mem_openRightHalfPlane_iff.mpr (by linarith)))
      calc (‖s‖ * ‖Complex.exp (-s)‖) / ‖s + 1‖ ^ 2
          ≤ (‖s + 1‖ * 1) / ‖s + 1‖ ^ 2 := by gcongr
        _ = ‖s + 1‖⁻¹ := by
            rw [mul_one, sq, div_mul_eq_div_div, div_self hs1_pos.ne', one_div]
    calc ‖g s‖ ^ 2 ≤ (‖s + 1‖⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
      _ = (‖s + 1‖ ^ 2)⁻¹ := inv_pow _ 2
      _ ≤ (1 + ω ^ 2)⁻¹ := inv_anti₀ (by positivity) h1ω_le
  have hbound : HasHalfPlaneVerticalL2Bound g := by
    rw [hasHalfPlaneVerticalL2Bound_iff]
    refine ⟨hg_diff, ∫ ω : ℝ, (1 + ω ^ 2)⁻¹, integral_nonneg fun _ ↦ by positivity, fun x hx ↦ ?_⟩
    have hg_cont : Continuous (fun ω : ℝ ↦ ‖g ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) := by
      let line : ℝ → ℂ := fun ω ↦ (x : ℂ) + I * (ω : ℂ)
      have hline : Continuous line :=
        continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
      refine (Continuous.norm ?_).pow 2
      exact (((hline.pow 0).mul (hcont.comp hline)).div ((hline.add continuous_const).pow 2)
        fun ω ↦ pow_ne_zero 2 (hs1_ne (line ω)
          (mem_openRightHalfPlane_iff.mpr (by simp [line, hx]))))
    have hint : Integrable (fun ω : ℝ ↦ ‖g ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume :=
      integrable_inv_one_add_sq.mono' hg_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg_le x hx ω)
    exact ⟨hint, integral_mono hint integrable_inv_one_add_sq (hg_le x hx)⟩
  exact IsInHalfPlaneSmirnov.of_rational_hasHalfPlaneVerticalL2Bound hdiff hlim hbound

/-- Interpolation identity $h(n + 1/2) = \overline{c_n}$ for `expDecaySymbol`. -/
theorem expDecaySymbol_nat_add_half (n : ℕ) :
    expDecaySymbol ((n : ℂ) + 1 / 2) = star (expDecayCoeff n) := by
  have hreal : expDecayCoeff n =
      ((((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2)) : ℝ) : ℂ) := by
    rw [expDecayCoeff, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [hreal, Complex.star_def, Complex.conj_ofReal, ← hreal, expDecaySymbol_apply, expDecayCoeff]

/-- Uniqueness of `expDecaySymbol`: any Smirnov interpolant of $\overline{c_n}$ agrees with
`expDecaySymbol` on $\mathbb{C}_+$ and a.e. on $i\mathbb{R}$. -/
theorem eqOn_expDecaySymbol_of_isInHalfPlaneSmirnov {h' : ℂ → ℂ} (hh' : IsInHalfPlaneSmirnov h')
    (hc : ∀ n : ℕ, h' ((n : ℂ) + 1 / 2) = star (expDecayCoeff n)) :
    EqOn h' expDecaySymbol openRightHalfPlane ∧
      ∀ᵐ ω : ℝ, h' (I * (ω : ℂ)) = expDecaySymbol (I * (ω : ℂ)) := by
  have heq_open : EqOn h' expDecaySymbol openRightHalfPlane :=
    eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hh'
      isInHalfPlaneSmirnov_expDecaySymbol injective_nat_add_half_real
      not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by simpa using nat_add_half_mem_rightHalfPlane n)
      (fun n ↦ by simp only [ofReal_natCast]; rw [hc n, expDecaySymbol_nat_add_half n])
  exact ⟨heq_open, hh'.ae_eq_boundary_of_eqOn isInHalfPlaneSmirnov_expDecaySymbol heq_open⟩

/-- `expDecaySymbol` fails `HasUniformUnitIntervalL2Bound` since $|h(iy)|^2 = y^2$. -/
theorem not_hasUniformUnitIntervalL2Bound_expDecaySymbol :
    ¬ HasUniformUnitIntervalL2Bound expDecaySymbol := by
  rintro ⟨hint, M, hM⟩
  have hsq : ∀ ω : ℝ, ‖expDecaySymbol (I * (ω : ℂ))‖ ^ 2 = ω ^ 2 := fun ω ↦ by
    simp [expDecaySymbol_apply, Complex.norm_exp, mul_re, sq_abs]
  let t : ℝ := max 0 (Real.sqrt (max M 0) + 1)
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have hmono : ∀ ω ∈ Icc t (t + 1), t ^ 2 ≤ ‖expDecaySymbol (I * (ω : ℂ))‖ ^ 2 := fun ω hω ↦ by
    rw [hsq ω]; nlinarith [hω.1]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ t ^ 2) (Icc t (t + 1)) volume :=
    integrableOn_const (by simp)
  have hlow : t ^ 2 ≤ ∫ ω in Icc t (t + 1), ‖expDecaySymbol (I * (ω : ℂ))‖ ^ 2 := by
    have h := setIntegral_mono_on hint_const (hint t) measurableSet_Icc hmono
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h
    linarith
  have hM_lt : max M 0 < t ^ 2 := by
    have h1 : Real.sqrt (max M 0) + 1 ≤ t := le_max_right _ _
    have h2 : (Real.sqrt (max M 0)) ^ 2 = max M 0 := Real.sq_sqrt (le_max_right M 0)
    nlinarith [Real.sqrt_nonneg (max M 0)]
  linarith [hM t, le_max_left M 0]

/-- Even though `expDecayCoeff n → 0`, no bounded affine-index monomial operator on $L^2(0, 1)$
with $a > 0$ and $\beta = b + (1 - a)/2 > 0$ has coefficients `expDecayCoeff`. -/
theorem not_exists_affineIndexMonomialOperator_expDecayCoeff
    {a b : ℝ} (ha : 0 < a) (hβ : 0 < b + (1 - a) / 2) :
    ¬ ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      IsAffineIndexMonomialOperator T expDecayCoeff a b ha.le (by linarith) := by
  rw [exists_affineIndexMonomialOperator_iff_hasUniformUnitIntervalL2Bound ha hβ
    isInHalfPlaneSmirnov_expDecaySymbol expDecaySymbol_nat_add_half]
  exact not_hasUniformUnitIntervalL2Bound_expDecaySymbol

/-! ### 6. Affine-Index Compactness Criterion (Corollary 2.5, `main.tex:366-385`) -/

/-- Vanishing affine-integral compactness condition: for all $t \in \mathbb{R}$ and $L > 0$,
$|h(i\omega)|^2$ is integrable on $[(t - L)/a, (t + L)/a]$, and for every $\varepsilon > 0$ there
is $M > 0$ such that
$\int_{(t - L)/a}^{(t + L)/a} |h(i\omega)|^2\,d\omega < \varepsilon L$ whenever $|t| \ge M$
and $L \ge \beta / 2$. -/
def HasVanishingAffineIntegralCond (a β : ℝ) (h : ℂ → ℂ) : Prop :=
  (∀ t L : ℝ, 0 < L →
    IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) (Icc ((t - L) / a) ((t + L) / a)) volume) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ t L : ℝ, M ≤ |t| → β / 2 ≤ L →
      ∫ ω in Icc ((t - L) / a) ((t + L) / a), ‖h (I * (ω : ℂ))‖ ^ 2 < ε * L

/-- Definitional formula for `HasVanishingAffineIntegralCond`. -/
theorem hasVanishingAffineIntegralCond_def (a β : ℝ) (h : ℂ → ℂ) :
    HasVanishingAffineIntegralCond a β h =
      ((∀ t L : ℝ, 0 < L → IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2)
        (Icc ((t - L) / a) ((t + L) / a)) volume) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ t L : ℝ, M ≤ |t| → β / 2 ≤ L →
          ∫ ω in Icc ((t - L) / a) ((t + L) / a), ‖h (I * (ω : ℂ))‖ ^ 2 < ε * L) := by rfl

/-- Equivalence characterization for `HasVanishingAffineIntegralCond`. -/
@[simp, grind =]
theorem hasVanishingAffineIntegralCond_iff {a β : ℝ} {h : ℂ → ℂ} :
    HasVanishingAffineIntegralCond a β h ↔
      (∀ t L : ℝ, 0 < L → IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2)
        (Icc ((t - L) / a) ((t + L) / a)) volume) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ t L : ℝ, M ≤ |t| → β / 2 ≤ L →
          ∫ ω in Icc ((t - L) / a) ((t + L) / a), ‖h (I * (ω : ℂ))‖ ^ 2 < ε * L := Iff.rfl

/-- `lintegral` characterization of `HasVanishingAffineIntegralCond` for $a, \beta > 0$ under
boundary a.e.-measurability. -/
theorem hasVanishingAffineIntegralCond_iff_lintegral {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {h : ℂ → ℂ} (hh : AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume) :
    HasVanishingAffineIntegralCond a β h ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ t L : ℝ, M ≤ |t| → β / 2 ≤ L →
        ∫⁻ ω in Icc ((t - L) / a) ((t + L) / a), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) ≤
          ENNReal.ofReal (ε * L) := by
  constructor
  · rintro ⟨hint, hvan⟩ ε hε
    obtain ⟨M, hM_pos, hM⟩ := hvan ε hε
    refine ⟨M, hM_pos, fun t L ht hL ↦ ?_⟩
    have hL_pos : 0 < L := by linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hint t L hL_pos)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hM t L ht hL).le
  · intro hvan
    have hint : ∀ t L : ℝ, 0 < L →
        IntegrableOn (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2)
          (Icc ((t - L) / a) ((t + L) / a)) volume := by
      intro t₀ L₀ hL₀
      obtain ⟨M, hM_pos, hM⟩ := hvan 1 zero_lt_one
      let L' : ℝ := max (β / 2) (|t₀ - M| + L₀)
      have hL'_ge : β / 2 ≤ L' := le_max_left _ _
      have hsub : Icc ((t₀ - L₀) / a) ((t₀ + L₀) / a) ⊆
          Icc ((M - L') / a) ((M + L') / a) := fun ω ⟨h1, h2⟩ ↦ by
        have hdiff_le : |t₀ - M| + L₀ ≤ L' := le_max_right _ _
        have hlo_t : M - L' ≤ t₀ - L₀ := by linarith [neg_abs_le (t₀ - M)]
        have hhi_t : t₀ + L₀ ≤ M + L' := by linarith [le_abs_self (t₀ - M)]
        exact ⟨(div_le_div_of_nonneg_right hlo_t ha.le).trans h1,
          h2.trans (div_le_div_of_nonneg_right hhi_t ha.le)⟩
      refine ⟨(hh.norm.pow 2).restrict, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      have hle := (lintegral_mono_set hsub).trans (hM M L' (by rw [abs_of_pos hM_pos]) hL'_ge)
      exact hle.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, fun ε hε ↦ ?_⟩
    obtain ⟨M, hM_pos, hM⟩ := hvan (ε / 2) (half_pos hε)
    refine ⟨M, hM_pos, fun t L ht hL ↦ ?_⟩
    have hL_pos : 0 < L := by linarith
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hh.norm.pow 2).restrict]
    have hle := ENNReal.toReal_le_of_le_ofReal (by positivity) (hM t L ht hL)
    have hlt : (ε / 2) * L < ε * L := by nlinarith
    exact hle.trans_lt hlt

/-- Boundary a.e. invariance of `HasVanishingAffineIntegralCond`. -/
theorem HasVanishingAffineIntegralCond.congr_ae {a β : ℝ} {h₁ h₂ : ℂ → ℂ}
    (hae : ∀ᵐ ω : ℝ, h₁ (I * (ω : ℂ)) = h₂ (I * (ω : ℂ))) :
    HasVanishingAffineIntegralCond a β h₁ ↔ HasVanishingAffineIntegralCond a β h₂ := by
  have hsq_ae : (fun ω : ℝ ↦ ‖h₁ (I * (ω : ℂ))‖ ^ 2) =ᵐ[volume]
      fun ω : ℝ ↦ ‖h₂ (I * (ω : ℂ))‖ ^ 2 :=
    hae.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hint_iff : ∀ t L : ℝ,
      IntegrableOn (fun ω : ℝ ↦ ‖h₁ (I * (ω : ℂ))‖ ^ 2)
        (Icc ((t - L) / a) ((t + L) / a)) volume ↔
      IntegrableOn (fun ω : ℝ ↦ ‖h₂ (I * (ω : ℂ))‖ ^ 2)
        (Icc ((t - L) / a) ((t + L) / a)) volume := fun t L ↦
    integrableOn_congr_fun_ae (hsq_ae.restrict)
  have hint_eq : ∀ t L : ℝ,
      (∫ ω in Icc ((t - L) / a) ((t + L) / a), ‖h₁ (I * (ω : ℂ))‖ ^ 2) =
        ∫ ω in Icc ((t - L) / a) ((t + L) / a), ‖h₂ (I * (ω : ℂ))‖ ^ 2 := fun t L ↦
    integral_congr_ae (hsq_ae.restrict)
  constructor <;> rintro ⟨h1, h2⟩
  · refine ⟨fun t L hL ↦ (hint_iff t L).mp (h1 t L hL), fun ε hε ↦ ?_⟩
    obtain ⟨M, hM0, hM⟩ := h2 ε hε
    exact ⟨M, hM0, fun t L ht hL ↦ by rw [← hint_eq t L]; exact hM t L ht hL⟩
  · refine ⟨fun t L hL ↦ (hint_iff t L).mpr (h1 t L hL), fun ε hε ↦ ?_⟩
    obtain ⟨M, hM0, hM⟩ := h2 ε hε
    exact ⟨M, hM0, fun t L ht hL ↦ by rw [hint_eq t L]; exact hM t L ht hL⟩

/-- **Vanishing Carleson equivalence for affine-index symbols**: for $a > 0$ and
$\beta = b + (1 - a)/2 > 0$, $\mu_{h, \varphi_{a, b}}$ is a vanishing half-plane Carleson measure
if and only if `HasVanishingAffineIntegralCond a (b + (1 - a) / 2) h`. -/
theorem isVanishingHalfPlaneCarlesonMeasure_affine_iff {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    {a b : ℝ} (ha : 0 < a) (hβ : 0 < b + (1 - a) / 2) :
    IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure h (affineMonomialSymbolPhi a b)) ↔
      HasVanishingAffineIntegralCond a (b + (1 - a) / 2) h := by
  let β : ℝ := b + (1 - a) / 2
  have hφ : IsHalfPlaneCompositionSymbol (affineMonomialSymbolPhi a b) :=
    (isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff a b).mpr
      ⟨ha.le, hβ.le, Or.inl ha⟩
  rw [hasVanishingAffineIntegralCond_iff_lintegral ha hβ hh.aestronglyMeasurable_boundary,
    isVanishingHalfPlaneCarlesonMeasure_iff]
  constructor
  · rintro ⟨_, hvan⟩ ε hε
    obtain ⟨r, ⟨hr0, _⟩, hbound⟩ := hvan (ε / 2) (half_pos hε)
    refine ⟨1 / r + 1, by positivity, fun t L ht hL ↦ ?_⟩
    have hL_pos : 0 < L := by linarith
    have hβ_le : β ≤ 2 * L := by dsimp [β]; linarith
    have hnorm : 1 / r < ‖(L : ℂ) + I * (t : ℂ)‖ := by
      have him : |t| ≤ ‖(L : ℂ) + I * (t : ℂ)‖ := by
        simpa [add_im, ofReal_im, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul, add_zero,
          zero_add] using Complex.abs_im_le_norm ((L : ℂ) + I * (t : ℂ))
      linarith
    have hreg : (L : ℂ) + I * (t : ℂ) ∈ vanishingCarlesonRegion r :=
      mem_vanishingCarlesonRegion_iff.mpr
        ⟨by simp [mem_openRightHalfPlane_iff, hL_pos], Or.inr hnorm⟩
    rw [← weightedCompMeasure_affine_carlesonSquare_of_le h ha hβ.le hβ_le]
    simpa [show (ε / 2) * (2 * L) = ε * L by ring] using hbound t hL_pos hreg
  · intro hvan
    refine ⟨weightedCompMeasure_compl_closedRightHalfPlane h hφ, fun ε hε ↦ ?_⟩
    obtain ⟨M, hM_pos, hM⟩ := hvan (ε / 2) (half_pos hε)
    have hI₀_lt : ∫⁻ ω in Icc (-(M + β) / a) ((M + β) / a),
        ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) < ⊤ := by
      have hsub : Icc (-(M + β) / a) ((M + β) / a) ⊆
          Icc ((M - (2 * M + β)) / a) ((M + (2 * M + β)) / a) := fun ω ⟨h1, h2⟩ ↦
        ⟨le_trans (div_le_div_of_nonneg_right (by linarith) ha.le) h1,
         le_trans h2 (div_le_div_of_nonneg_right (by linarith) ha.le)⟩
      have hL₀_ge : (b + (1 - a) / 2) / 2 ≤ 2 * M + β := by dsimp [β]; linarith
      exact (lintegral_mono_set hsub).trans_lt
        ((hM M (2 * M + β) (by rw [abs_of_pos hM_pos]) hL₀_ge).trans_lt ENNReal.ofReal_lt_top)
    let C₀_real : ℝ :=
      (∫⁻ ω in Icc (-(M + β) / a) ((M + β) / a), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)).toReal
    have hC₀_eq : ∫⁻ ω in Icc (-(M + β) / a) ((M + β) / a),
        ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) = ENNReal.ofReal C₀_real :=
      (ENNReal.ofReal_toReal hI₀_lt.ne).symm
    let L_min : ℝ := max (2 * M + 2 * β) (C₀_real / ε + 1)
    let r : ℝ := min (1 / 2) (min (β / 4) (1 / (M + L_min + 1)))
    have hr0 : 0 < r := by
      have hL_pos : 0 < L_min := by positivity
      positivity
    have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨r, ⟨hr0, hr1⟩, fun t L hL hz ↦ ?_⟩
    by_cases hlt : 2 * L < β
    · rw [weightedCompMeasure_affine_carlesonSquare_of_lt h hlt]; exact zero_le
    · have hβ_le : β ≤ 2 * L := not_lt.mp hlt
      rw [weightedCompMeasure_affine_carlesonSquare_of_le h ha hβ.le hβ_le]
      have hr_β : r ≤ β / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hL_not_lt : ¬ ((L : ℂ) + I * (t : ℂ)).re < r := by
        simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero,
          add_zero]
        linarith
      have hnorm : 1 / r < ‖(L : ℂ) + I * (t : ℂ)‖ :=
        ((mem_vanishingCarlesonRegion_iff.mp hz).2).resolve_left hL_not_lt
      by_cases ht : M ≤ |t|
      · have hL_ge_half : (b + (1 - a) / 2) / 2 ≤ L := by dsimp [β] at hβ_le; linarith
        exact (hM t L ht hL_ge_half).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
      · have ht_lt : |t| < M := not_le.mp ht
        have hnorm_le : ‖(L : ℂ) + I * (t : ℂ)‖ ≤ L + |t| := by
          calc ‖(L : ℂ) + I * (t : ℂ)‖
              ≤ ‖(L : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
            _ = L + |t| := by
                rw [Complex.norm_real, Real.norm_of_nonneg hL.le, norm_mul, Complex.norm_I,
                  one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hr_inv : M + L_min + 1 ≤ 1 / r := by
          have hr_le : r ≤ (M + L_min + 1)⁻¹ :=
            calc r ≤ min (β / 4) (1 / (M + L_min + 1)) := min_le_right _ _
              _ ≤ 1 / (M + L_min + 1) := min_le_right _ _
              _ = (M + L_min + 1)⁻¹ := one_div _
          have hL_pos : 0 < L_min := by positivity
          rw [one_div, le_inv_comm₀ (by positivity) hr0]
          exact hr_le
        have hL_ge : L_min ≤ L := by linarith
        have hL_large : 2 * M + 2 * β ≤ L := (le_max_left _ _).trans hL_ge
        have hC₀_le : C₀_real ≤ ε * L := by
          have h1 : C₀_real / ε + 1 ≤ L := (le_max_right _ _).trans hL_ge
          have h2 : C₀_real / ε ≤ L := by linarith
          linarith [(div_le_iff₀ hε).mp h2]
        let t_L : ℝ := (t - L - (M + β)) / 2
        let L_L : ℝ := (-(M + β) - (t - L)) / 2
        let t_R : ℝ := (M + β + t + L) / 2
        let L_R : ℝ := (t + L - M - β) / 2
        have htL : M ≤ |t_L| := by
          have hle : t_L ≤ -M := by dsimp [t_L]; linarith [(abs_lt.mp ht_lt).2]
          linarith [neg_le_abs t_L]
        have hLL : (b + (1 - a) / 2) / 2 ≤ L_L := by
          dsimp [L_L, β] at *; linarith [(abs_lt.mp ht_lt).2]
        have htR : M ≤ |t_R| := by
          have hge : M ≤ t_R := by dsimp [t_R]; linarith [(abs_lt.mp ht_lt).1]
          exact hge.trans (le_abs_self t_R)
        have hLR : (b + (1 - a) / 2) / 2 ≤ L_R := by
          dsimp [L_R, β] at *; linarith [(abs_lt.mp ht_lt).1]
        have hcov : Icc ((t - L) / a) ((t + L) / a) ⊆
            Icc ((t_L - L_L) / a) ((t_L + L_L) / a) ∪
              (Icc (-(M + β) / a) ((M + β) / a) ∪
                Icc ((t_R - L_R) / a) ((t_R + L_R) / a)) := fun ω ⟨h1, h2⟩ ↦ by
          by_cases hlow : ω ≤ -(M + β) / a
          · exact Or.inl ⟨by convert h1 using 2; dsimp [t_L, L_L]; ring,
              by convert hlow using 2; dsimp [t_L, L_L]; ring⟩
          · by_cases hhigh : (M + β) / a ≤ ω
            · exact Or.inr (Or.inr ⟨by convert hhigh using 2; dsimp [t_R, L_R]; ring,
                by convert h2 using 2; dsimp [t_R, L_R]; ring⟩)
            · exact Or.inr (Or.inl ⟨(not_le.mp hlow).le, (not_le.mp hhigh).le⟩)
        have hsum_L : L_L + L_R ≤ L := by dsimp [L_L, L_R]; linarith
        have hL_L0 : 0 ≤ L_L := by linarith
        have hL_R0 : 0 ≤ L_R := by linarith
        calc ∫⁻ ω in Icc ((t - L) / a) ((t + L) / a), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
            ≤ (∫⁻ ω in Icc ((t_L - L_L) / a) ((t_L + L_L) / a),
                  ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)) +
                ((∫⁻ ω in Icc (-(M + β) / a) ((M + β) / a),
                  ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)) +
                (∫⁻ ω in Icc ((t_R - L_R) / a) ((t_R + L_R) / a),
                  ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2))) :=
              (lintegral_mono_set hcov).trans ((lintegral_union_le _ _ _).trans
                (add_le_add le_rfl (lintegral_union_le _ _ _)))
          _ ≤ ENNReal.ofReal ((ε / 2) * L_L) +
                (ENNReal.ofReal C₀_real + ENNReal.ofReal ((ε / 2) * L_R)) := by
              refine add_le_add (hM t_L L_L htL hLL)
                (add_le_add hC₀_eq.le (hM t_R L_R htR hLR))
          _ = ENNReal.ofReal ((ε / 2) * (L_L + L_R) + C₀_real) := by
              rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
          _ ≤ ENNReal.ofReal (ε * (2 * L)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : (ε / 2) * (L_L + L_R) ≤ (ε / 2) * L :=
                mul_le_mul_of_nonneg_left hsum_L (by positivity)
              nlinarith

/-- **Affine-index compactness criterion**: an affine-index monomial operator
$T(x^n) = c_n x^{a n + b}$ ($a > 0$, $\beta = b + (1 - a)/2 > 0$) is compact if and only if
`HasVanishingAffineIntegralCond a (b + (1 - a) / 2) (affineMonomialSymbolH T a b)`. -/
theorem isCompactOperator_affineIndexMonomialOperator_iff
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb)
    (ha_pos : 0 < a) (hβ_pos : 0 < b + (1 - a) / 2) :
    IsCompactOperator T ↔
      HasVanishingAffineIntegralCond a (b + (1 - a) / 2) (affineMonomialSymbolH T a b) := by
  have hT_mon : IsMonomialOperator T c (fun k : ℕ ↦ ((a * (k : ℝ) + b : ℝ) : ℂ))
      (fun k ↦ by simp only [ofReal_re]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) :=
    isMonomialOperator_iff.mpr (isAffineIndexMonomialOperator_iff.mp hT)
  have hpair := isMonomialSymbolPair_affine ha hβ_pos.le (Or.inl ha_pos) hb hT
  rw [isCompactOperator_monomialOperator_iff hT_mon hpair,
    isVanishingHalfPlaneCarlesonMeasure_affine_iff
      (isInHalfPlaneSmirnov_affineMonomialSymbolH T a b) ha_pos hβ_pos]

/-- **Affine-index compactness criterion for an arbitrary Smirnov interpolant $h$**: if $h$ is a
Smirnov function interpolating $\overline{c_n}$, then $T$ is compact if and only if
`HasVanishingAffineIntegralCond a (b + (1 - a) / 2) h`. -/
theorem isCompactOperator_affineIndexMonomialOperator_iff_of_isInHalfPlaneSmirnov
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb)
    (ha_pos : 0 < a) (hβ_pos : 0 < b + (1 - a) / 2)
    {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hc : ∀ n : ℕ, h ((n : ℂ) + 1 / 2) = star (c n)) :
    IsCompactOperator T ↔ HasVanishingAffineIntegralCond a (b + (1 - a) / 2) h := by
  have heq_open : EqOn (affineMonomialSymbolH T a b) h openRightHalfPlane :=
    eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq
      (isInHalfPlaneSmirnov_affineMonomialSymbolH T a b) hh injective_nat_add_half_real
      not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by simpa using nat_add_half_mem_rightHalfPlane n)
      (fun n ↦ by simp only [ofReal_natCast]; rw [affineMonomialSymbolH_nat_add_half hT n, hc n])
  have hae : ∀ᵐ ω : ℝ, affineMonomialSymbolH T a b (I * (ω : ℂ)) = h (I * (ω : ℂ)) :=
    (isInHalfPlaneSmirnov_affineMonomialSymbolH T a b).ae_eq_boundary_of_eqOn hh heq_open
  exact (isCompactOperator_affineIndexMonomialOperator_iff hT ha_pos hβ_pos).trans
    (HasVanishingAffineIntegralCond.congr_ae hae)

/-- Sufficient $L^2(i\mathbb{R})$ condition for `HasVanishingAffineIntegralCond`. -/
theorem hasVanishingAffineIntegralCond_of_integrable {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    {h : ℂ → ℂ} (hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) volume) :
    HasVanishingAffineIntegralCond a β h := by
  refine ⟨fun _ _ _ ↦ hL2.integrableOn, fun ε hε ↦ ?_⟩
  let f : ℝ → ℝ := fun ω ↦ ‖h (I * (ω : ℂ))‖ ^ 2
  have hf_nonneg : ∀ ω : ℝ, 0 ≤ f ω := fun _ ↦ sq_nonneg _
  let I_tot : ℝ := ∫ ω : ℝ, f ω
  have hI_nonneg : 0 ≤ I_tot := integral_nonneg hf_nonneg
  let L₀ : ℝ := (I_tot + 1) / ε
  have hL₀_pos : 0 < L₀ := by positivity
  let s : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) (n : ℝ)
  have hs_mono : Monotone s := fun m n hmn ω hω ↦
    ⟨by linarith [Nat.cast_le (α := ℝ).mpr hmn, hω.1],
      by linarith [Nat.cast_le (α := ℝ).mpr hmn, hω.2]⟩
  have hs_union : ⋃ n : ℕ, s n = Set.univ := by
    ext ω; simp only [mem_iUnion, s, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |ω|
    exact ⟨n, by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
  have htend_set := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc) hs_mono
    (by rw [hs_union]; exact hL2.integrableOn)
  rw [hs_union, setIntegral_univ] at htend_set
  have htend_compl : Tendsto (fun n : ℕ ↦ ∫ ω in (s n)ᶜ, f ω) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ ω in (s n)ᶜ, f ω) = fun n : ℕ ↦ I_tot - ∫ ω in s n, f ω := by
      ext n; linarith [integral_add_compl (s := s n) measurableSet_Icc hL2]
    rw [heq, ← sub_self I_tot]
    exact tendsto_const_nhds.sub htend_set
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_compl) (ε * (β / 2)) (by positivity)
  have hN_lt : ∫ ω in (s N)ᶜ, f ω < ε * (β / 2) := by
    have hN0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg hf_nonneg)] at hN0
  refine ⟨a * (N : ℝ) + L₀ + 1, by positivity, fun t L ht hL ↦ ?_⟩
  by_cases hL_big : L₀ < L
  · have hle_tot : ∫ ω in Icc ((t - L) / a) ((t + L) / a), f ω ≤ I_tot :=
      setIntegral_le_integral hL2 (Filter.Eventually.of_forall hf_nonneg)
    have hlt_εL : I_tot < ε * L := by
      have : I_tot + 1 = ε * L₀ := by dsimp [L₀]; field_simp [hε.ne']
      nlinarith
    exact hle_tot.trans_lt hlt_εL
  · have hL_le : L ≤ L₀ := not_lt.mp hL_big
    have hsub : Icc ((t - L) / a) ((t + L) / a) ⊆ (s N)ᶜ := fun ω ⟨h1, h2⟩ hω ↦ by
      have hω_abs : |ω| ≤ (N : ℝ) := abs_le.mpr hω
      have haω_le : |a * ω| ≤ a * (N : ℝ) := by
        rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hω_abs ha.le
      have h_t_le : |t| ≤ |a * ω| + L := by
        have h1' : t - L ≤ a * ω := by linarith [(div_le_iff₀ ha).mp h1]
        have h2' : a * ω ≤ t + L := by linarith [(le_div_iff₀ ha).mp h2]
        exact abs_le.mpr ⟨by linarith [neg_abs_le (a * ω)], by linarith [le_abs_self (a * ω)]⟩
      linarith
    have hle_compl : ∫ ω in Icc ((t - L) / a) ((t + L) / a), f ω ≤ ∫ ω in (s N)ᶜ, f ω :=
      setIntegral_mono_set hL2.integrableOn (Filter.Eventually.of_forall hf_nonneg)
        hsub.eventuallySubset
    have hε_le : ε * (β / 2) ≤ ε * L := mul_le_mul_of_nonneg_left hL hε.le
    exact (hle_compl.trans_lt hN_lt).trans_le hε_le

/-- If $T(x^n) = c_n x^{a n + b}$ ($a > 0$, $\beta = b + (1 - a)/2 > 0$) has Smirnov symbol
$h_{T, a, b} \in L^2(i\mathbb{R})$, then $T$ is compact. -/
theorem isCompactOperator_affineIndexMonomialOperator_of_integrable
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb)
    (ha_pos : 0 < a) (hβ_pos : 0 < b + (1 - a) / 2)
    (hL2 : Integrable (fun ω : ℝ ↦ ‖affineMonomialSymbolH T a b (I * (ω : ℂ))‖ ^ 2) volume) :
    IsCompactOperator T :=
  (isCompactOperator_affineIndexMonomialOperator_iff hT ha_pos hβ_pos).mpr
    (hasVanishingAffineIntegralCond_of_integrable ha_pos hβ_pos hL2)

/-- If $T(x^n) = c_n x^{a n + b}$ ($a > 0$, $\beta = b + (1 - a)/2 > 0$) has a Smirnov
interpolant $h \in L^2(i\mathbb{R})$, then $T$ is compact. -/
theorem isCompactOperator_affineIndexMonomialOperator_of_isInHalfPlaneSmirnov_integrable
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c : ℕ → ℂ} {a b : ℝ} {ha : 0 ≤ a} {hb : -1 / 2 < b}
    (hT : IsAffineIndexMonomialOperator T c a b ha hb)
    (ha_pos : 0 < a) (hβ_pos : 0 < b + (1 - a) / 2)
    {h : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hc : ∀ n : ℕ, h ((n : ℂ) + 1 / 2) = star (c n))
    (hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) volume) :
    IsCompactOperator T :=
  (isCompactOperator_affineIndexMonomialOperator_iff_of_isInHalfPlaneSmirnov
    hT ha_pos hβ_pos hh hc).mpr
    (hasVanishingAffineIntegralCond_of_integrable ha_pos hβ_pos hL2)

/-! ### 7. Erratum 2 Counterexamples (`main.tex:256-273, 366-385`) -/

/-- **Boundary-sign witness for boundedness (`a = 3, b = 1/2`, $\beta = -1/2 < 0$)**: $h \equiv 1$
satisfies `HasUniformUnitIntervalL2Bound h` and interpolates $c_n \equiv 1$, yet no bounded
monomial operator $T(x^n) = x^{3 n + 1/2}$ exists on $L^2(0, 1)$. -/
theorem not_exists_monomialOperator_const_one_three_half :
    IsInHalfPlaneSmirnov (fun _ : ℂ ↦ (1 : ℂ)) ∧
      (∀ _ : ℕ, (1 : ℂ) = star (1 : ℂ)) ∧
      HasUniformUnitIntervalL2Bound (fun _ : ℂ ↦ (1 : ℂ)) ∧
      ¬ ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
        IsAffineIndexMonomialOperator T (fun _ ↦ (1 : ℂ)) 3 (1 / 2)
          (by norm_num) (by norm_num) := by
  refine ⟨isInHalfPlaneSmirnov_const 1, fun _ ↦ by simp, ⟨fun _ ↦ integrableOn_const (by simp),
    1, fun t ↦ by rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; norm_num⟩, ?_⟩
  rintro ⟨T, hT⟩
  have hw : (1 / 4 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  let G : HalfPlaneH2Space := HalfPlaneH2Space.reproducingKernel (1 / 4 : ℂ)
  let F : HalfPlaneH2Space := (hardyConj T).adjoint G
  let m : ℂ → ℂ := fun s ↦ (3 * s - 1 / 4) / (s + 1)
  have hm_cont : ContinuousOn m closedRightHalfPlane := by
    refine (continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).div
      (continuousOn_id.add continuousOn_const) fun s hs h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre; linarith [mem_closedRightHalfPlane_iff.mp hs]
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane := by
    refine (((differentiableOn_const 3).mul differentiableOn_id).sub
      (differentiableOn_const _)).div (differentiableOn_id.add (differentiableOn_const 1))
      fun s hs h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre; linarith [mem_openRightHalfPlane_iff.mp hs]
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ 3 + 13 / 4 := fun s hs ↦ by
    have hs1 : s + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, zero_re] at hre; linarith [mem_openRightHalfPlane_iff.mp hs]
    have hsplit : m s = 3 - (13 / 4 : ℂ) / (s + 1) := by dsimp [m]; field_simp [hs1]; ring
    have hden : 1 ≤ ‖s + 1‖ := by
      calc (1 : ℝ) ≤ (s + 1).re := by simp; linarith [mem_openRightHalfPlane_iff.mp hs]
        _ ≤ ‖s + 1‖ := Complex.re_le_norm _
    rw [hsplit]
    calc ‖(3 : ℂ) - (13 / 4 : ℂ) / (s + 1)‖
        ≤ ‖(3 : ℂ)‖ + ‖(13 / 4 : ℂ) / (s + 1)‖ := norm_sub_le _ _
      _ = 3 + (13 / 4) / ‖s + 1‖ := by rw [norm_div]; norm_num
      _ ≤ 3 + (13 / 4) / 1 := by gcongr
      _ = 3 + 13 / 4 := by ring
  have hsm0 : IsInHalfPlaneSmirnov (fun s : ℂ ↦ m s * HalfPlaneH2Space.canonicalExt F s) :=
    (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt F).mul_of_continuousOn_of_norm_le
      hm_cont hm_diff hm_le
  have hsm1 : IsInHalfPlaneSmirnov
      (HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.reproducingKernel 1)) :=
    HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt _
  have h1_open : (1 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have heq_open : EqOn (fun s : ℂ ↦ m s * HalfPlaneH2Space.canonicalExt F s)
      (HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.reproducingKernel 1))
      openRightHalfPlane := by
    refine eqOn_of_isInHalfPlaneSmirnov_of_not_isHalfPlaneBlaschkeSeq hsm0 hsm1
      injective_nat_add_half_real not_isHalfPlaneBlaschkeSeq_nat_add_half
      (fun n ↦ by simpa using nat_add_half_mem_rightHalfPlane n) (fun n ↦ ?_)
    have hn_mem := nat_add_half_mem_rightHalfPlane n
    have hp_mem : star (((3 * (n : ℝ) + 1 / 2 : ℝ) : ℂ)) + 1 / 2 ∈ openRightHalfPlane := by
      rw [mem_openRightHalfPlane_iff]
      simp only [add_re, star_def, conj_re, ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [ofReal_natCast]
    rw [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane F hn_mem,
      HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hn_mem,
      hardyConj_adjoint_eval_nat_add_half ((isAffineIndexMonomialOperator_iff.mp hT) n),
      HalfPlaneH2Space.reproducingKernel_eval hw hp_mem,
      HalfPlaneH2Space.reproducingKernel_eval h1_open hn_mem,
      star_one, one_mul]
    have hden1 : 3 * ((n : ℂ) + 1 / 2) - 1 / 4 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_re, natCast_re,
        one_div, inv_re, normSq_ofNat, zero_re] at hre
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hden2 : star (((3 * (n : ℝ) + 1 / 2 : ℝ) : ℂ)) + 1 / 2 + star (1 / 4 : ℂ) =
        3 * ((n : ℂ) + 1 / 2) - 1 / 4 := by
      simp only [Complex.star_def]
      rw [Complex.conj_ofReal, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
        Complex.conj_ofReal]
      push_cast; ring
    rw [hden2]
    dsimp [m]
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hden1, one_div]
  have hs0 : (1 / 12 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hval := heq_open hs0
  dsimp only at hval
  have hm0 : m (1 / 12 : ℂ) = 0 := by dsimp [m]; norm_num
  rw [hm0, zero_mul, HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hs0,
    HalfPlaneH2Space.reproducingKernel_eval h1_open hs0] at hval
  norm_num at hval

private lemma norm_sq_inv_I_mul_add_one (ω : ℝ) :
    ‖(I * (ω : ℂ) + 1)⁻¹‖ ^ 2 = (1 + ω ^ 2)⁻¹ := by
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero, one_re,
    add_im, mul_im, ofReal_re, add_zero, one_im]
  ring_nf

/-- **Critical-shift witness for compactness (`a = 3, b = 1`, $\beta = 0$)**: $h(s) = (s + 1)^{-1}$
lies in `IsInHalfPlaneSmirnov` and $L^2(i\mathbb{R})$ and satisfies
`HasVanishingAffineIntegralCond 3 1 h`, generating a bounded operator
$T(x^n) = (n + 3/2)^{-1} x^{3 n + 1}$, yet $T$ is not compact. -/
theorem exists_affineIndexMonomialOperator_integrable_not_compact_beta_zero :
    IsInHalfPlaneSmirnov (fun s : ℂ ↦ (s + 1)⁻¹) ∧
      Integrable (fun ω : ℝ ↦ ‖(I * (ω : ℂ) + 1)⁻¹‖ ^ 2) volume ∧
      HasVanishingAffineIntegralCond 3 1 (fun s : ℂ ↦ (s + 1)⁻¹) ∧
      ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
        IsAffineIndexMonomialOperator T (fun n : ℕ ↦ ((n : ℂ) + 3 / 2)⁻¹) 3 1
          (by norm_num) (by norm_num) ∧
        ¬ IsCompactOperator T := by
  let h : ℂ → ℂ := fun s ↦ (s + 1)⁻¹
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 3 / 2)⁻¹
  let φ : ℂ → ℂ := affineMonomialSymbolPhi 3 1
  have h1_open : (1 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hh : IsInHalfPlaneSmirnov h :=
    (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt
      (HalfPlaneH2Space.reproducingKernel 1)).congr fun s hs ↦ by
        rw [HalfPlaneH2Space.reproducingKernel_canonicalExt h1_open hs]; simp [h]
  have hL2 : Integrable (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) volume := by
    have heq : (fun ω : ℝ ↦ ‖h (I * (ω : ℂ))‖ ^ 2) = fun ω : ℝ ↦ (1 + ω ^ 2)⁻¹ :=
      funext norm_sq_inv_I_mul_add_one
    rw [heq]
    exact integrable_inv_one_add_sq
  have hvan_1 : HasVanishingAffineIntegralCond 3 1 h :=
    hasVanishingAffineIntegralCond_of_integrable (by norm_num) (by norm_num) hL2
  have hφ : IsHalfPlaneCompositionSymbol φ := by
    rw [isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff]
    exact ⟨by norm_num, by norm_num, Or.inl (by norm_num)⟩
  let p : ℕ → ℂ := fun n ↦ ((3 * (n : ℝ) + 1 : ℝ) : ℂ)
  have hp : ∀ n : ℕ, -1 / 2 < (p n).re := fun n ↦ by
    simp only [p, ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpair : IsMonomialSymbolPair c p h φ := by
    rw [isMonomialSymbolPair_iff]
    refine ⟨hh, hφ, fun n ↦ ?_, fun n _ ↦ ?_⟩
    · dsimp only [h, c]
      have hreal : ((n : ℂ) + 3 / 2) = (((n : ℝ) + 3 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      congr 1; push_cast; ring
    · dsimp only [φ]
      rw [affineMonomialSymbolPhi_nat_add_half]
      dsimp only [p]
      rw [Complex.star_def, Complex.conj_ofReal]
  have hcarl : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) := by
    refine IsHalfPlaneCarlesonMeasureWith.isHalfPlaneCarlesonMeasure (C := 1)
      (isHalfPlaneCarlesonMeasureWith_iff.mpr
        ⟨weightedCompMeasure_compl_closedRightHalfPlane h hφ, fun t L hL ↦ ?_⟩)
    rw [weightedCompMeasure_affine_carlesonSquare_of_le h (by norm_num) (by norm_num)
      (by linarith), ENNReal.coe_one, one_mul]
    have hle1 : ∀ ω : ℝ, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) ≤ 1 := fun ω ↦ by
      rw [show ‖h (I * (ω : ℂ))‖ ^ 2 = (1 + ω ^ 2)⁻¹ from norm_sq_inv_I_mul_add_one ω,
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ω]))
    calc ∫⁻ ω in Icc ((t - L) / 3) ((t + L) / 3), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
        ≤ ∫⁻ _ in Icc ((t - L) / 3) ((t + L) / 3), (1 : ℝ≥0∞) :=
          setLIntegral_mono_ae (by simp) (Filter.Eventually.of_forall fun ω _ ↦ hle1 ω)
      _ = volume (Icc ((t - L) / 3) ((t + L) / 3)) := by rw [setLIntegral_one]
      _ = ENNReal.ofReal ((t + L) / 3 - (t - L) / 3) := by rw [Real.volume_Icc]
      _ ≤ ENNReal.ofReal (2 * L) := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨T, hT⟩ := (exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure hp hpair).mpr hcarl
  have hT_aff : IsAffineIndexMonomialOperator T c 3 1 (by norm_num) (by norm_num) := by
    rw [isAffineIndexMonomialOperator_iff]
    intro n; simpa [p] using isMonomialOperator_iff.mp hT n
  refine ⟨hh, hL2, hvan_1, T, hT_aff, fun hcomp ↦ ?_⟩
  have hvan_μ : IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) :=
    (isCompactOperator_monomialOperator_iff hT hpair).mp hcomp
  obtain ⟨r, ⟨hr0, _⟩, hbound⟩ :=
    (isVanishingHalfPlaneCarlesonMeasure_iff.mp hvan_μ).2 (1 / 12) (by norm_num)
  let L : ℝ := min (r / 2) 1
  have hL_pos : 0 < L := by positivity
  have hL_lt : L < r := (min_le_left _ _).trans_lt (by linarith)
  have hL_le1 : L ≤ 1 := min_le_right _ _
  have hreg : (L : ℂ) + I * ((0 : ℝ) : ℂ) ∈ vanishingCarlesonRegion r := by
    rw [mem_vanishingCarlesonRegion_iff]
    refine ⟨by simp [mem_openRightHalfPlane_iff, hL_pos], Or.inl (by simp [hL_lt])⟩
  have hup := hbound 0 hL_pos hreg
  rw [weightedCompMeasure_affine_carlesonSquare_of_le h (by norm_num) (by norm_num) (by linarith),
    zero_sub, zero_add] at hup
  have hlow_pt : ∀ ω ∈ Icc (-L / 3) (L / 3),
      ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) := fun ω hω ↦ by
    rw [show ‖h (I * (ω : ℂ))‖ ^ 2 = (1 + ω ^ 2)⁻¹ from norm_sq_inv_I_mul_add_one ω]
    refine ENNReal.ofReal_le_ofReal ?_
    have hω_abs : |ω| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hω2 : ω ^ 2 ≤ 1 := by nlinarith [abs_le.mp hω_abs]
    rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
    linarith
  have hlow : ENNReal.ofReal (L / 3) ≤
      ∫⁻ ω in Icc (-L / 3) (L / 3), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) := by
    calc ENNReal.ofReal (L / 3)
        = ENNReal.ofReal (1 / 2) * volume (Icc (-L / 3) (L / 3)) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = ∫⁻ _ in Icc (-L / 3) (L / 3), ENNReal.ofReal (1 / 2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in Icc (-L / 3) (L / 3), ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) :=
          setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall hlow_pt)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans hup)
  linarith

end Papers.arxiv_2212_02172

end
