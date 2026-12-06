module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Nasir, Khadija Al Hasani, "Analysis
   of a new type of fractional linear multistep method of order two with improved stability",
   arXiv:2201.09103 (v1), https://arxiv.org/abs/2201.09103. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09103.AnalyticalStability

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A-Stability of NFLMM2 and Stability Region Comparisons (FT2, FBDF2, NFLMM2, FAM1)

Formalizes the linear stability analysis of NFLMM2 (boundedness, real-axis symmetry, unit-circle
boundary trigonometric formulas, closed-upper-half-disk sign and sector inequalities, Theorem 5
with its closed-unit-disk repair, and Theorem 6 establishing $A$-stability, $A(\pi/2)$-stability,
and unconditional stability across $0 < \beta \le 1$) together with the Section 6 comparison
against FT2, FBDF2, and FAM1 (FT2 blowup and sector boundary, strict negative-one intercept
ordering $0 < \delta_{\mathrm{FBDF2}}(-1) < \delta_{\mathrm{NFLMM2}}(-1) <
\delta_{\mathrm{FAM1}}(-1)$, $\beta = 1$ boundary, and $\beta \to 1^-$ convergence) from
Sections 5 and 6 of H. M. Nasir and Khadija Al Hasani, *Analysis of a new type of fractional
linear multistep method of order two with improved stability*, `arXiv:2201.09103v1`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2201_09103.nflmm2UnstableRegion`,
  `Papers.arxiv_2201_09103.norm_nflmm2Gen_le`,
  `Papers.arxiv_2201_09103.isBounded_nflmm2UnstableRegion`,
  `Papers.arxiv_2201_09103.nflmm2Gen_conj_of_norm_le_one`,
  `Papers.arxiv_2201_09103.mem_nflmm2UnstableRegion_conj_iff`,
  `Papers.arxiv_2201_09103.nflmm2CirclePhi`,
  `Papers.arxiv_2201_09103.nflmm2CircleB`,
  `Papers.arxiv_2201_09103.nflmm2CircleG`,
  `Papers.arxiv_2201_09103.nflmm2CircleH`,
  `Papers.arxiv_2201_09103.hasDerivAt_nflmm2CircleH_div_G`,
  `Papers.arxiv_2201_09103.re_nflmm2Gen_pos_of_im_pos`,
  `Papers.arxiv_2201_09103.im_nflmm2Gen_neg_of_im_pos`,
  `Papers.arxiv_2201_09103.errata_thm4_outside_disk`,
  `Papers.arxiv_2201_09103.abs_arg_nflmm2Gen_le`,
  `Papers.arxiv_2201_09103.isAStable_nflmm2`,
  `Papers.arxiv_2201_09103.isAAlphaStable_pi_div_two_nflmm2`,
  `Papers.arxiv_2201_09103.isUnconditionallyStable_nflmm2`:
  boundedness, symmetry, unit-circle boundary trigonometric identities, closed-upper-half-disk
  sign and argument theorems, $A$-stability, $A(\pi/2)$-stability, and unconditional stability of
  NFLMM2.
- `Papers.arxiv_2201_09103.tendsto_re_ft2Gen_nhdsGT_neg_one`,
  `Papers.arxiv_2201_09103.abs_arg_ft2Gen_exp_I_mul`,
  `Papers.arxiv_2201_09103.fbdf2Gen_neg_one`,
  `Papers.arxiv_2201_09103.nflmm2Gen_neg_one`,
  `Papers.arxiv_2201_09103.fam1Gen_neg_one`,
  `Papers.arxiv_2201_09103.fbdf2Gen_neg_one_lt_nflmm2Gen_neg_one`,
  `Papers.arxiv_2201_09103.nflmm2Gen_neg_one_lt_fam1Gen_neg_one`,
  `Papers.arxiv_2201_09103.tendsto_fam1Gen_neg_one_nhdsLT_one`,
  `Papers.arxiv_2201_09103.errata_sec6_fbdf2_typo`,
  `Papers.arxiv_2201_09103.tendsto_nflmm2Gen_nhdsLT_one`,
  `Papers.arxiv_2201_09103.tendsto_fam1Gen_nhdsLT_one`:
  FT2 unboundedness and sector boundary, negative-one intercept ordering
  $0 < \delta_{\mathrm{FBDF2}}(-1) < \delta_{\mathrm{NFLMM2}}(-1) < \delta_{\mathrm{FAM1}}(-1)$,
  $\beta = 1$ boundary, typographic witness, and $\beta \to 1^-$ convergence.

## Source correspondence

- `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`):
  - Section 5 (Theorem 5, Theorem 6, lines 690–811): `nflmm2UnstableRegion`,
    unit-circle boundary functions, closed upper-half-disk sign and sector theorems, and
    $A$-stability.
  - Section 6 (lines 813–870): FT2 blowup and unit-circle argument,
    negative-one intercept formulas and strict ordering, $\beta = 1$ boundary, and $\beta \to 1^-$
    generating-function convergence.

## Formalization Notes

- In Section 5 (`arXiv:2201.09103v1`, Theorem 5, lines 701–703), the text
  states the sign inequalities $\mathrm{Re}\,\delta(\xi) > 0$ and $\mathrm{Im}\,\delta(\xi) < 0$
  assuming only $\mathrm{Im}(\xi) > 0$ without restricting to $|\xi| \le 1$, whereas they fail
  outside the unit disk; witnessed by `errata_thm4_outside_disk`, and proved for all $|\xi| \le 1$
  with $\mathrm{Im}(\xi) > 0$ in `re_nflmm2Gen_pos_of_im_pos` and `im_nflmm2Gen_neg_of_im_pos`.
- In Section 6 (`arXiv:2201.09103v1`, line 820), the display for $\delta_{\mathrm{FBDF2}}(\xi)$
  omits $\xi^2$ on the quadratic term; witnessed by `errata_sec6_fbdf2_typo`.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2201_09103

/-! ### 1. Boundedness, Symmetry, Theorem 5 (Half-Disk Signs), and Theorem 6 (A-Stability) -/

section NFLMM2Stability

/-- The unstable region $U_\beta = \{\delta(\xi) : \|\xi\| \le 1\}$ of NFLMM2 (so
`flmmStabilityRegion (nflmm2Weight β) = U_βᶜ` for $0 < \beta \le 1$). -/
def nflmm2UnstableRegion (β : ℝ) : Set ℂ :=
  {z : ℂ | ∃ ξ : ℂ, ‖ξ‖ ≤ 1 ∧ nflmm2Gen β ξ = z}

lemma mem_nflmm2UnstableRegion_iff (β : ℝ) (z : ℂ) :
    z ∈ nflmm2UnstableRegion β ↔ ∃ ξ : ℂ, ‖ξ‖ ≤ 1 ∧ nflmm2Gen β ξ = z := by rfl

/-- Explicit norm bound on the closed unit disk: for $0 \le \beta$ and $\|\xi\| \le 1$,
`‖nflmm2Gen β ξ‖ ≤ 2 ^ β * (1 + β)`. -/
theorem norm_nflmm2Gen_le {β : ℝ} (hβ₀ : 0 ≤ β) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    ‖nflmm2Gen β ξ‖ ≤ 2 ^ β * (1 + β) := by
  rw [nflmm2Gen_def, norm_mul]
  have hpow : ‖(1 - ξ) ^ (β : ℂ)‖ ≤ 2 ^ β := by
    have h1ξ : ‖1 - ξ‖ ≤ 2 := by
      calc ‖1 - ξ‖ ≤ ‖(1 : ℂ)‖ + ‖ξ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by simpa using add_le_add_left hξ 1
        _ = 2 := by norm_num
    rcases eq_or_ne (1 - ξ) 0 with h0 | hne
    · rw [h0]
      rcases eq_or_lt_of_le hβ₀ with rfl | hpos
      · simp
      · rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hpos.ne'), norm_zero]
        exact Real.rpow_nonneg zero_le_two β
    · have hnorm_cpow : ‖(1 - ξ) ^ (β : ℂ)‖ = ‖1 - ξ‖ ^ β := by
        rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re,
          Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          ← Real.rpow_def_of_pos (norm_pos_iff.mpr hne)]
      rw [hnorm_cpow]
      exact Real.rpow_le_rpow (norm_nonneg _) h1ξ hβ₀
  have hpoly : ‖nflmm2Poly β ξ‖ ≤ 1 + β := by
    rw [nflmm2Poly_def]
    calc ‖(1 + (β : ℂ) / 2) - ((β : ℂ) / 2) * ξ‖
        ≤ ‖(1 + (β : ℂ) / 2)‖ + ‖((β : ℂ) / 2) * ξ‖ := norm_sub_le _ _
      _ = (1 + β / 2) + (β / 2) * ‖ξ‖ := by
          rw [show (1 + (β : ℂ) / 2) = ((1 + β / 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
            show ((β : ℂ) / 2) = ((β / 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 + β / 2) + (β / 2) * 1 := by gcongr
      _ = 1 + β := by ring
  exact mul_le_mul hpow hpoly (norm_nonneg _) (Real.rpow_nonneg zero_le_two β)

/-- **Boundedness** (Theorem 5 part 1): for $\beta \ge 0$, `nflmm2UnstableRegion β` is bounded. -/
theorem isBounded_nflmm2UnstableRegion {β : ℝ} (hβ₀ : 0 ≤ β) :
    Bornology.IsBounded (nflmm2UnstableRegion β) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 ^ β * (1 + β), ?_⟩
  rintro z ⟨ξ, hξ, rfl⟩
  exact norm_nflmm2Gen_le hβ₀ hξ

private lemma one_sub_arg_ne_pi_of_norm_le_one {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    (1 - ξ).arg ≠ Real.pi := by
  intro hpi
  rw [Complex.arg_eq_pi_iff] at hpi
  have hre_ξ : 1 < ξ.re := by simpa [Complex.sub_re] using hpi.1
  have hre_le : ξ.re ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg ξ.im]
  nlinarith [norm_nonneg ξ]

/-- Conjugate symmetry of `nflmm2Gen` on the closed unit disk `‖ξ‖ ≤ 1`:
`δ(conj ξ) = conj (δ(ξ))`. -/
theorem nflmm2Gen_conj_of_norm_le_one (β : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    nflmm2Gen β (starRingEnd ℂ ξ) = starRingEnd ℂ (nflmm2Gen β ξ) := by
  rw [nflmm2Gen_def, nflmm2Gen_def, map_mul]
  have h1 : (1 - starRingEnd ℂ ξ) ^ (β : ℂ) = starRingEnd ℂ ((1 - ξ) ^ (β : ℂ)) := by
    have hconj_sub : 1 - starRingEnd ℂ ξ = starRingEnd ℂ (1 - ξ) := by simp
    rw [hconj_sub, Complex.conj_cpow (1 - ξ) (β : ℂ) (one_sub_arg_ne_pi_of_norm_le_one hξ),
      Complex.conj_ofReal]
  have h2 : nflmm2Poly β (starRingEnd ℂ ξ) = starRingEnd ℂ (nflmm2Poly β ξ) := by
    rw [nflmm2Poly_def, nflmm2Poly_def]
    simp only [map_sub, map_add, map_one, map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  rw [h1, h2]

/-- **Symmetry about the real axis** (Theorem 5 part 2): `z ∈ nflmm2UnstableRegion β` iff
`conj z ∈ nflmm2UnstableRegion β`. -/
theorem mem_nflmm2UnstableRegion_conj_iff (β : ℝ) (z : ℂ) :
    starRingEnd ℂ z ∈ nflmm2UnstableRegion β ↔ z ∈ nflmm2UnstableRegion β := by
  constructor
  · rintro ⟨ξ, hξ, hgen⟩
    refine ⟨starRingEnd ℂ ξ, by simpa using hξ, ?_⟩
    rw [nflmm2Gen_conj_of_norm_le_one β hξ, hgen, RingHomCompTriple.comp_apply]
    simp
  · rintro ⟨ξ, hξ, hgen⟩
    refine ⟨starRingEnd ℂ ξ, by simpa using hξ, ?_⟩
    rw [nflmm2Gen_conj_of_norm_le_one β hξ, hgen]

/-- Symmetry of the NFLMM2 stability region about the real axis. -/
theorem mem_flmmStabilityRegion_nflmm2Weight_conj_iff {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (z : ℂ) :
    starRingEnd ℂ z ∈ flmmStabilityRegion (nflmm2Weight β) ↔
      z ∈ flmmStabilityRegion (nflmm2Weight β) := by
  rw [flmmStabilityRegion_nflmm2Weight hβ₀ hβ₁, Set.mem_compl_iff, Set.mem_compl_iff]
  exact not_congr (mem_nflmm2UnstableRegion_conj_iff β z)

/-- Auxiliary boundary angle $\phi(\theta) = \frac{\beta(\theta - \pi)}{2} + \arctan\!\left(
\frac{-\frac{\beta}{2}\sin\theta}{1 + \frac{\beta}{2}(1 - \cos\theta)}\right)$ for the unit
circle image $\delta(e^{i\theta})$ on $\theta \in (0, \pi]$. -/
noncomputable def nflmm2CirclePhi (β θ : ℝ) : ℝ :=
  β * (θ - Real.pi) / 2 +
    Real.arctan (-(β / 2 * Real.sin θ) / (1 + β / 2 * (1 - Real.cos θ)))

lemma nflmm2CirclePhi_def (β θ : ℝ) :
    nflmm2CirclePhi β θ =
      β * (θ - Real.pi) / 2 +
        Real.arctan (-(β / 2 * Real.sin θ) / (1 + β / 2 * (1 - Real.cos θ))) := by rfl

/-- Boundary denominator $b(\theta) = 1 + \frac{\beta}{2}(1 - \cos\theta) > 0$. -/
noncomputable def nflmm2CircleB (β θ : ℝ) : ℝ :=
  1 + β / 2 * (1 - Real.cos θ)

lemma nflmm2CircleB_def (β θ : ℝ) :
    nflmm2CircleB β θ = 1 + β / 2 * (1 - Real.cos θ) := by rfl

/-- Auxiliary boundary numerator $h(\theta) = -\frac{\beta}{2}\sin\theta$ in
$\phi(\theta) = \frac{\beta(\theta - \pi)}{2} + \arctan(h(\theta) / g(\theta))$. -/
noncomputable def nflmm2CircleH (β θ : ℝ) : ℝ :=
  -(β / 2 * Real.sin θ)

lemma nflmm2CircleH_def (β θ : ℝ) :
    nflmm2CircleH β θ = -(β / 2 * Real.sin θ) := by rfl

/-- Alias for the boundary denominator $g(\theta) = 1 + \frac{\beta}{2}(1 - \cos\theta)$. -/
noncomputable def nflmm2CircleG (β θ : ℝ) : ℝ :=
  nflmm2CircleB β θ

lemma nflmm2CircleG_def (β θ : ℝ) :
    nflmm2CircleG β θ = 1 + β / 2 * (1 - Real.cos θ) := by rfl

lemma nflmm2CircleG_pos {β : ℝ} (hβ₀ : 0 ≤ β) (θ : ℝ) : 0 < nflmm2CircleG β θ := by
  rw [nflmm2CircleG_def]
  have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  linarith [mul_nonneg (div_nonneg hβ₀ zero_le_two) h1]

/-- Exact derivative of the rational tangent $h(\theta) / g(\theta)$ on $\mathbb{R}$. -/
theorem hasDerivAt_nflmm2CircleH_div_G {β : ℝ} (hβ₀ : 0 ≤ β) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ nflmm2CircleH β t / nflmm2CircleG β t)
      (-(β / 2) * ((1 + β / 2) * Real.cos θ - β / 2) / nflmm2CircleG β θ ^ 2) θ := by
  have hg_pos : nflmm2CircleG β θ ≠ 0 := (nflmm2CircleG_pos hβ₀ θ).ne'
  have hH : HasDerivAt (nflmm2CircleH β) (-(β / 2 * Real.cos θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_mul (β / 2)).neg
  have hG : HasDerivAt (nflmm2CircleG β) (β / 2 * Real.sin θ) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (0 - (-Real.sin θ)) θ :=
      (hasDerivAt_const θ 1).sub (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 + β / 2 * (1 - Real.cos t))
        (0 + β / 2 * (0 - (-Real.sin θ))) θ :=
      (hasDerivAt_const θ 1).add (h1.const_mul (β / 2))
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  refine (hH.div hG hg_pos).congr_deriv ?_
  rw [nflmm2CircleH_def, nflmm2CircleG_def]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hnum : -(β / 2 * Real.cos θ) * (1 + β / 2 * (1 - Real.cos θ)) -
      -(β / 2 * Real.sin θ) * (β / 2 * Real.sin θ) =
      -(β / 2) * ((1 + β / 2) * Real.cos θ - β / 2) := by
    linear_combination (β ^ 2 / 4) * hsc
  rw [hnum]

/-- Exact derivative of $\phi(\theta)$ on $\mathbb{R}$. -/
theorem hasDerivAt_nflmm2CirclePhi {β : ℝ} (hβ₀ : 0 ≤ β) (θ : ℝ) :
    let D : ℝ := nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2
    HasDerivAt (nflmm2CirclePhi β)
      (β * (1 + β) * (1 + β / 2) * (1 - Real.cos θ) / (2 * D)) θ := by
  intro D
  have hg_pos : 0 < nflmm2CircleG β θ := nflmm2CircleG_pos hβ₀ θ
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hd_lin : HasDerivAt (fun t : ℝ ↦ β * (t - Real.pi) / 2) (β / 2) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - Real.pi) 1 θ := (hasDerivAt_id θ).sub_const Real.pi
    refine ((h1.const_mul β).div_const 2).congr_deriv ?_; ring
  have hd_atan := (hasDerivAt_nflmm2CircleH_div_G hβ₀ θ).arctan
  have hsum := hd_lin.add hd_atan
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hg_ne : nflmm2CircleG β θ ≠ 0 := hg_pos.ne'
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden_eq : 1 + (nflmm2CircleH β θ / nflmm2CircleG β θ) ^ 2 = D / nflmm2CircleG β θ ^ 2 := by
    dsimp [D]; field_simp [hg_ne]
  rw [hden_eq]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hnum_eq : β / 2 * D - (β / 2) * ((1 + β / 2) * Real.cos θ - β / 2) =
      β * (1 + β) * (1 + β / 2) * (1 - Real.cos θ) / 2 := by
    dsimp [D]
    rw [nflmm2CircleG_def, nflmm2CircleH_def]
    linear_combination (β ^ 3 / 8) * hsc
  calc β / 2 + 1 / (D / nflmm2CircleG β θ ^ 2) *
        (-(β / 2) * ((1 + β / 2) * Real.cos θ - β / 2) / nflmm2CircleG β θ ^ 2)
      = (β / 2 * D - (β / 2) * ((1 + β / 2) * Real.cos θ - β / 2)) / D := by
        field_simp [hg_ne, hD_ne]; ring
    _ = (β * (1 + β) * (1 + β / 2) * (1 - Real.cos θ) / 2) / D := by rw [hnum_eq]
    _ = β * (1 + β) * (1 + β / 2) * (1 - Real.cos θ) / (2 * D) := by rw [div_div]

private lemma deriv_nflmm2CirclePhi_nonneg {β : ℝ} (hβ₀ : 0 ≤ β) (θ : ℝ) :
    0 ≤ deriv (nflmm2CirclePhi β) θ := by
  rw [(hasDerivAt_nflmm2CirclePhi hβ₀ θ).deriv]
  have hg_pos : 0 < nflmm2CircleG β θ := nflmm2CircleG_pos hβ₀ θ
  have hD_pos : 0 < nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2 := by positivity
  have h1c : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
  positivity

/-- On $[0, \pi]$, `nflmm2CirclePhi β` is monotone nondecreasing and satisfies
`-β * π / 2 ≤ nflmm2CirclePhi β θ ≤ 0`. -/
theorem nflmm2CirclePhi_mem_Icc {β : ℝ} (hβ₀ : 0 ≤ β) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    nflmm2CirclePhi β θ ∈ Set.Icc (-(β * Real.pi / 2)) 0 := by
  have hdiff : Differentiable ℝ (nflmm2CirclePhi β) := fun t ↦
    (hasDerivAt_nflmm2CirclePhi hβ₀ t).differentiableAt
  have hmono : Monotone (nflmm2CirclePhi β) :=
    monotone_of_deriv_nonneg hdiff (deriv_nflmm2CirclePhi_nonneg hβ₀)
  have h0 : nflmm2CirclePhi β 0 = -(β * Real.pi / 2) := by
    rw [nflmm2CirclePhi_def, Real.sin_zero, Real.cos_zero]
    simp; ring
  have hπ : nflmm2CirclePhi β Real.pi = 0 := by
    rw [nflmm2CirclePhi_def, Real.sin_pi, Real.cos_pi]
    simp
  exact ⟨h0 ▸ hmono hθ₀, hπ ▸ hmono hθπ⟩

/-- Strict bounds on `nflmm2CirclePhi β θ` for $0 < \beta$ and $0 < \theta < \pi$:
`-(β * π / 2) < nflmm2CirclePhi β θ < 0`. -/
theorem nflmm2CirclePhi_mem_Ioo {β : ℝ} (hβ₀ : 0 < β) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    nflmm2CirclePhi β θ ∈ Set.Ioo (-(β * Real.pi / 2)) 0 := by
  have hd_pos : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < deriv (nflmm2CirclePhi β) t := by
    intro t ht
    rw [(hasDerivAt_nflmm2CirclePhi hβ₀.le t).deriv]
    have hg_pos : 0 < nflmm2CircleG β t := nflmm2CircleG_pos hβ₀.le t
    have hD_pos : 0 < nflmm2CircleG β t ^ 2 + nflmm2CircleH β t ^ 2 := by positivity
    have hcos_lt : Real.cos t < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
    have h1c : 0 < 1 - Real.cos t := sub_pos.mpr hcos_lt
    positivity
  have hstrict : StrictMonoOn (nflmm2CirclePhi β) (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · have hdiff : Differentiable ℝ (nflmm2CirclePhi β) := fun t ↦
        (hasDerivAt_nflmm2CirclePhi hβ₀.le t).differentiableAt
      exact hdiff.continuous.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact hd_pos t ht
  have h0 : nflmm2CirclePhi β 0 = -(β * Real.pi / 2) := by
    rw [nflmm2CirclePhi_def, Real.sin_zero, Real.cos_zero]; simp; ring
  have hπ : nflmm2CirclePhi β Real.pi = 0 := by
    rw [nflmm2CirclePhi_def, Real.sin_pi, Real.cos_pi]; simp
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hmemθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ₀.le, hθπ.le⟩
  have hmemπ : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  exact ⟨h0 ▸ hstrict hmem0 hmemθ hθ₀, hπ ▸ hstrict hmemθ hmemπ hθπ⟩

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (((-(Real.pi / 2 : ℝ) : ℂ)) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma one_sub_exp_mul_I_polar' (θ : ℝ) :
    1 - Complex.exp ((θ : ℂ) * Complex.I) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hneg : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (((θ / 2 : ℝ) : ℂ) * Complex.I +
      (-((θ / 2 : ℝ) : ℂ)) * Complex.I) = 0 by ring, Complex.exp_zero]
  have hdiff : Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) -
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show (-((θ / 2 : ℝ) : ℂ)) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  calc 1 - Complex.exp ((θ : ℂ) * Complex.I)
      = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) -
            Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, hneg, h1]
    _ = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          (-Complex.I * ((2 * Real.sin (θ / 2) : ℝ) : ℂ)) := by
        rw [hdiff]; push_cast; ring
    _ = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
          (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 2 : ℝ) : ℂ)) * Complex.I)) := by
        rw [exp_neg_pi_div_two_mul_I]; ring
    _ = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
          Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Polar decomposition of `nflmm2Gen β (exp (θ * I))` for $0 \le \beta$ and $0 < \theta \le \pi$:
`nflmm2Gen β (exp (θ * I)) = (2 * sin (θ / 2)) ^ β * sqrt (G^2 + H^2) * exp (Phi * I)`. -/
theorem nflmm2Gen_exp_I_mul {β : ℝ} (hβ₀ : 0 ≤ β) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi) :
    nflmm2Gen β (Complex.exp ((θ : ℂ) * Complex.I)) =
      (((2 * Real.sin (θ / 2)) ^ β *
          Real.sqrt (nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2) : ℝ) : ℂ) *
        Complex.exp ((nflmm2CirclePhi β θ : ℂ) * Complex.I) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith)
  have h2sin_pos : 0 < 2 * Real.sin (θ / 2) := by positivity
  have hpol := one_sub_exp_mul_I_polar' θ
  have hcpow_one_sub : (1 - Complex.exp ((θ : ℂ) * Complex.I)) ^ (β : ℂ) =
      (((2 * Real.sin (θ / 2)) ^ β : ℝ) : ℂ) *
        Complex.exp (((β * (θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [hpol]
    have hlog_eq : Complex.log (((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I)) =
        (Real.log (2 * Real.sin (θ / 2)) : ℂ) +
          ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) := by
      have hexp_ne : Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        Complex.exp_ne_zero _
      rw [Complex.log_ofReal_mul h2sin_pos hexp_ne, Complex.ofReal_log h2sin_pos.le]
      congr 1
      refine Complex.log_exp ?_ ?_
      · simp; linarith [Real.pi_pos]
      · simp; linarith [Real.pi_pos]
    have hne : ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr h2sin_pos.ne') (Complex.exp_ne_zero _)
    rw [Complex.cpow_def_of_ne_zero hne, hlog_eq, add_mul, Complex.exp_add]
    congr 1
    · rw [Real.rpow_def_of_pos h2sin_pos, Complex.ofReal_exp]; push_cast; rfl
    · congr 1; push_cast; ring
  have hpoly_eq : nflmm2Poly β (Complex.exp ((θ : ℂ) * Complex.I)) =
      (nflmm2CircleG β θ : ℂ) + (nflmm2CircleH β θ : ℂ) * Complex.I := by
    rw [nflmm2Poly_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      nflmm2CircleG_def, nflmm2CircleH_def]
    push_cast; ring
  have hg_pos : 0 < nflmm2CircleG β θ := nflmm2CircleG_pos hβ₀ θ
  let α : ℝ := Real.arctan (nflmm2CircleH β θ / nflmm2CircleG β θ)
  let R : ℝ := Real.sqrt (nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hpoly_polar : (nflmm2CircleG β θ : ℂ) + (nflmm2CircleH β θ : ℂ) * Complex.I =
      (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    have hcos : Real.cos α = nflmm2CircleG β θ / R := by
      rw [show α = Real.arctan (nflmm2CircleH β θ / nflmm2CircleG β θ) from rfl,
        Real.cos_arctan]
      have hsq : Real.sqrt (1 + (nflmm2CircleH β θ / nflmm2CircleG β θ) ^ 2) =
          R / nflmm2CircleG β θ := by
        rw [show 1 + (nflmm2CircleH β θ / nflmm2CircleG β θ) ^ 2 =
            (nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2) / nflmm2CircleG β θ ^ 2 by
          field_simp [hg_pos.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq hg_pos.le]
      rw [hsq, one_div_div]
    have hsin : Real.sin α = nflmm2CircleH β θ / R := by
      rw [show α = Real.arctan (nflmm2CircleH β θ / nflmm2CircleG β θ) from rfl,
        Real.sin_arctan]
      have hsq : Real.sqrt (1 + (nflmm2CircleH β θ / nflmm2CircleG β θ) ^ 2) =
          R / nflmm2CircleG β θ := by
        rw [show 1 + (nflmm2CircleH β θ / nflmm2CircleG β θ) ^ 2 =
            (nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2) / nflmm2CircleG β θ ^ 2 by
          field_simp [hg_pos.ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq hg_pos.le]
      rw [hsq]
      field_simp [hg_pos.ne', hR_pos.ne']
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext
    · simp; field_simp [hR_pos.ne']
    · simp; field_simp [hR_pos.ne']
  rw [nflmm2Gen_def, hcpow_one_sub, hpoly_eq, hpoly_polar]
  have hphi_eq : (nflmm2CirclePhi β θ : ℂ) =
      ((β * (θ - Real.pi) / 2 : ℝ) : ℂ) + (α : ℂ) := by
    rw [nflmm2CirclePhi_def, ← nflmm2CircleG_def, ← nflmm2CircleH_def]
    push_cast; rfl
  calc (((2 * Real.sin (θ / 2)) ^ β : ℝ) : ℂ) *
        Complex.exp (((β * (θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) *
        ((R : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
      = (((2 * Real.sin (θ / 2)) ^ β * R : ℝ) : ℂ) *
          (Complex.exp (((β * (θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((α : ℂ) * Complex.I)) := by
        push_cast; ring
    _ = (((2 * Real.sin (θ / 2)) ^ β * R : ℝ) : ℂ) *
          Complex.exp ((nflmm2CirclePhi β θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, hphi_eq, add_mul]

/-- Explicit real-part trigonometric formula along the unit circle
$\xi = e^{i\theta}$ for $0 \le \beta$ and $0 < \theta \le \pi$. -/
theorem re_nflmm2Gen_exp_I_mul {β : ℝ} (hβ₀ : 0 ≤ β) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi) :
    (nflmm2Gen β (Complex.exp ((θ : ℂ) * Complex.I))).re =
      (2 * Real.sin (θ / 2)) ^ β *
        Real.sqrt (nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2) *
        Real.cos (nflmm2CirclePhi β θ) := by
  rw [nflmm2Gen_exp_I_mul hβ₀ hθ₀ hθπ, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Explicit imaginary-part trigonometric formula along the unit circle
$\xi = e^{i\theta}$ for $0 \le \beta$ and $0 < \theta \le \pi$. -/
theorem im_nflmm2Gen_exp_I_mul {β : ℝ} (hβ₀ : 0 ≤ β) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ ≤ Real.pi) :
    (nflmm2Gen β (Complex.exp ((θ : ℂ) * Complex.I))).im =
      (2 * Real.sin (θ / 2)) ^ β *
        Real.sqrt (nflmm2CircleG β θ ^ 2 + nflmm2CircleH β θ ^ 2) *
        Real.sin (nflmm2CirclePhi β θ) := by
  rw [nflmm2Gen_exp_I_mul hβ₀ hθ₀ hθπ, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hnz : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; linarith
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hnz
  have hdiv_mem : z.im / z.re = Real.tan (z.arg) := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hnz]
    exact (div_div_div_cancel_right₀ hnorm_pos.ne' z.im z.re).symm
  have hlt : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [hdiv_mem, Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]

/-- Argument bound on the closed upper half of the closed unit disk `{ξ : ‖ξ‖ ≤ 1 ∧ 0 ≤ ξ.im}`:
for $0 < \beta \le 1$, any $\xi \ne 1$ with $\|\xi\| \le 1$ and $\mathrm{Im}(\xi) \ge 0$ satisfies
`nflmm2Gen β ξ ≠ 0` and `(nflmm2Gen β ξ).arg ∈ Set.Icc (-(β * π / 2)) 0`. -/
theorem arg_nflmm2Gen_mem_Icc_of_im_nonneg {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) (him : 0 ≤ ξ.im) (hne1 : ξ ≠ 1) :
    nflmm2Gen β ξ ≠ 0 ∧ (nflmm2Gen β ξ).arg ∈ Set.Icc (-(β * Real.pi / 2)) 0 := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hξ_re_le : ξ.re ≤ 1 := by
    have hsq : ξ.re ^ 2 ≤ 1 := by
      have := Complex.normSq_apply ξ
      rw [← Complex.sq_norm] at this
      nlinarith [sq_nonneg ξ.im, norm_nonneg ξ]
    nlinarith
  have h1ξ_re : 0 ≤ (1 - ξ).re := by simpa [Complex.sub_re] using sub_nonneg.mpr hξ_re_le
  have h1ξ_im : (1 - ξ).im ≤ 0 := by simpa [Complex.sub_im] using him
  have h1ξ_arg : (1 - ξ).arg ∈ Set.Icc (-(Real.pi / 2)) 0 := by
    have hre_nn : -(Real.pi / 2) ≤ (1 - ξ).arg := by
      rw [Complex.neg_pi_div_two_le_arg_iff]; exact Or.inl h1ξ_re
    have him_np : (1 - ξ).arg ≤ 0 := by
      rcases eq_or_lt_of_le h1ξ_im with him0 | him_lt
      · have harg0 : (1 - ξ).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨h1ξ_re, him0⟩
        rw [harg0]
      · exact (Complex.arg_neg_iff.mpr him_lt).le
    exact ⟨hre_nn, him_np⟩
  have hcpow_arg : ((1 - ξ) ^ (β : ℂ)).arg = β * (1 - ξ).arg := by
    rw [Complex.cpow_def_of_ne_zero h1ξ, Complex.arg_exp]
    have him_prod : ((1 - ξ).log * (β : ℂ)).im = β * (1 - ξ).arg := by
      simp [Complex.log_im]; ring
    rw [him_prod]
    refine toIocMod_eq_self Real.two_pi_pos |>.mpr ?_
    constructor
    · nlinarith [h1ξ_arg.1, Real.pi_pos]
    · nlinarith [h1ξ_arg.2, Real.pi_pos]
  have hcpow_ne : (1 - ξ) ^ (β : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1ξ]; exact Complex.exp_ne_zero _
  have hpoly_re : 0 < (nflmm2Poly β ξ).re := by
    rw [nflmm2Poly_def]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_im, Complex.ofReal_im]
    have h1 : 0 ≤ 1 - ξ.re := sub_nonneg.mpr hξ_re_le
    nlinarith
  have hpoly_im : (nflmm2Poly β ξ).im ≤ 0 := by
    rw [nflmm2Poly_def]
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im,
      Complex.ofReal_im, zero_div, add_zero, Complex.mul_im, Complex.div_ofNat_re,
      Complex.ofReal_re, zero_mul, zero_sub]
    nlinarith
  have hpoly_ne : nflmm2Poly β ξ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hpoly_re; exact lt_irrefl 0 hpoly_re
  have hpoly_arg_gt : -(Real.pi / 2) < (nflmm2Poly β ξ).arg := by
    rw [Complex.neg_pi_div_two_lt_arg_iff]; exact Or.inl hpoly_re
  have hpoly_arg_le0 : (nflmm2Poly β ξ).arg ≤ 0 := by
    rcases eq_or_lt_of_le hpoly_im with him0 | him_lt
    · exact (Complex.arg_eq_zero_iff.mpr ⟨hpoly_re.le, him0⟩).le
    · exact (Complex.arg_neg_iff.mpr him_lt).le
  have hsum_arg : ((1 - ξ) ^ (β : ℂ) * nflmm2Poly β ξ).arg =
      ((1 - ξ) ^ (β : ℂ)).arg + (nflmm2Poly β ξ).arg := by
    refine Complex.arg_mul hcpow_ne hpoly_ne ?_
    constructor
    · rw [hcpow_arg]; nlinarith [h1ξ_arg.1, hpoly_arg_gt, Real.pi_pos]
    · rw [hcpow_arg]; nlinarith [h1ξ_arg.2, hpoly_arg_le0, Real.pi_pos]
  have hgen_ne : nflmm2Gen β ξ ≠ 0 := by rw [nflmm2Gen_def]; exact mul_ne_zero hcpow_ne hpoly_ne
  refine ⟨hgen_ne, ?_, ?_⟩
  · by_cases him0 : ξ.im = 0
    · have harg_re : (1 - ξ).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨h1ξ_re, by simp [him0]⟩
      have hpoly_arg_eq : (nflmm2Poly β ξ).arg = 0 := by
        refine Complex.arg_eq_zero_iff.mpr ⟨hpoly_re.le, ?_⟩
        simp [nflmm2Poly_def, him0]
      rw [nflmm2Gen_def, hsum_arg, hcpow_arg, harg_re, hpoly_arg_eq, mul_zero, add_zero]
      nlinarith [Real.pi_pos]
    · have him_pos : 0 < ξ.im := lt_of_le_of_ne him (Ne.symm him0)
      have hξim_le : ξ.im ≤ 1 := by
        have hsq : ξ.im ^ 2 ≤ 1 := by
          have := Complex.normSq_apply ξ
          rw [← Complex.sq_norm] at this
          nlinarith [sq_nonneg ξ.re, norm_nonneg ξ]
        nlinarith
      let θ : ℝ := Real.arcsin ξ.im
      have hθ₀ : 0 < θ := by simpa [θ] using Real.arcsin_pos.mpr him_pos
      have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two ξ.im
      have hθπ : θ < Real.pi := hθ_le.trans_lt (by linarith [Real.pi_pos])
      have hsinθ : Real.sin θ = ξ.im := Real.sin_arcsin (by linarith) hξim_le
      have hcosθ : Real.cos θ = Real.sqrt (1 - ξ.im ^ 2) := Real.cos_arcsin ξ.im
      have hξre_le : ξ.re ≤ Real.cos θ := by
        rw [hcosθ]
        have hsq : ξ.re ^ 2 ≤ 1 - ξ.im ^ 2 := by
          have := Complex.normSq_apply ξ
          rw [← Complex.sq_norm] at this
          nlinarith [norm_nonneg ξ]
        exact Real.le_sqrt_of_sq_le hsq
      have ha_ge : 1 - Real.cos θ ≤ (1 - ξ).re := by
        simpa [Complex.sub_re] using sub_le_sub_left hξre_le 1
      have hcos_lt : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ₀.le, hθπ.le⟩ hθ₀
      have ha₀_pos : 0 < 1 - Real.cos θ := sub_pos.mpr hcos_lt
      have ha_pos : 0 < (1 - ξ).re := lt_of_lt_of_le ha₀_pos ha_ge
      have harg_1ξ : (1 - ξ).arg = -Real.arctan (ξ.im / (1 - ξ).re) := by
        have hneg_im : (1 - ξ).im = -ξ.im := by simp [Complex.sub_im]
        have hdiv_im : (1 - ξ).im / (1 - ξ).re = -(ξ.im / (1 - ξ).re) := by
          rw [hneg_im, neg_div]
        rw [arg_eq_arctan_of_re_pos ha_pos, hdiv_im, Real.arctan_neg]
      have harg_1ξ_circle : (1 - Complex.exp ((θ : ℂ) * Complex.I)).arg = (θ - Real.pi) / 2 := by
        rw [one_sub_exp_mul_I_polar' θ]
        have hsin_pos : 0 < 2 * Real.sin (θ / 2) :=
          mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith))
        rw [Complex.arg_real_mul _ hsin_pos, Complex.arg_exp]
        have him_eq : (((((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I).im) = (θ - Real.pi) / 2 := by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [him_eq]
        refine toIocMod_eq_self Real.two_pi_pos |>.mpr ?_
        constructor
        · linarith [Real.pi_pos]
        · linarith [Real.pi_pos]
      have harg_1ξ_circle' : (1 - Complex.exp ((θ : ℂ) * Complex.I)).arg =
          -Real.arctan (Real.sin θ / (1 - Real.cos θ)) := by
        have hc_re : (1 - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
          rw [Complex.sub_re, Complex.one_re, Complex.exp_mul_I, Complex.add_re,
            ← Complex.ofReal_cos, Complex.ofReal_re, Complex.mul_re, ← Complex.ofReal_sin,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        have hc_im : (1 - Complex.exp ((θ : ℂ) * Complex.I)).im = -Real.sin θ := by
          rw [Complex.sub_im, Complex.one_im, Complex.exp_mul_I, Complex.add_im,
            ← Complex.ofReal_cos, Complex.ofReal_im, Complex.mul_im, ← Complex.ofReal_sin,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [arg_eq_arctan_of_re_pos (by rw [hc_re]; exact ha₀_pos), hc_re, hc_im, neg_div,
          Real.arctan_neg]
      have harg_1ξ_ge : (θ - Real.pi) / 2 ≤ (1 - ξ).arg := by
        rw [← harg_1ξ_circle, harg_1ξ_circle', harg_1ξ, neg_le_neg_iff, Real.arctan_le_arctan_iff]
        rw [hsinθ]
        exact div_le_div_of_nonneg_left him_pos.le ha₀_pos ha_ge
      have hpoly_arg_eq : (nflmm2Poly β ξ).arg =
          Real.arctan (-(β / 2 * ξ.im) / (1 + β / 2 * (1 - ξ.re))) := by
        rw [arg_eq_arctan_of_re_pos hpoly_re]
        congr 1
        simp only [nflmm2Poly_def, Complex.sub_im, Complex.add_im, Complex.one_im,
          Complex.div_ofNat_im, Complex.ofReal_im, zero_div, add_zero, Complex.mul_im,
          Complex.div_ofNat_re, Complex.ofReal_re, zero_mul, zero_sub, Complex.sub_re,
          Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re]
        ring
      have hpoly_arg_ge :
          Real.arctan (nflmm2CircleH β θ / nflmm2CircleG β θ) ≤ (nflmm2Poly β ξ).arg := by
        rw [hpoly_arg_eq, nflmm2CircleH_def, nflmm2CircleG_def, Real.arctan_le_arctan_iff,
          hsinθ, neg_div, neg_div, neg_le_neg_iff]
        have hg_le : 1 + β / 2 * (1 - Real.cos θ) ≤ 1 + β / 2 * (1 - ξ.re) := by
          have : 1 - Real.cos θ ≤ 1 - ξ.re := sub_le_sub_left hξre_le 1
          gcongr
        have hg0 : 0 < 1 + β / 2 * (1 - Real.cos θ) := by
          simpa [nflmm2CircleG_def] using nflmm2CircleG_pos hβ₀.le θ
        exact div_le_div_of_nonneg_left (mul_nonneg (div_nonneg hβ₀.le zero_le_two) him_pos.le)
          hg0 hg_le
      have hphi_lb := (nflmm2CirclePhi_mem_Icc hβ₀.le hθ₀.le hθπ.le).1
      rw [nflmm2CirclePhi_def, ← nflmm2CircleH_def, ← nflmm2CircleG_def] at hphi_lb
      rw [nflmm2Gen_def, hsum_arg, hcpow_arg]
      nlinarith
  · rw [nflmm2Gen_def, hsum_arg, hcpow_arg]
    nlinarith [h1ξ_arg.2, hpoly_arg_le0]

/-- **Repaired Theorem 5 positive real part**: for $0 < \beta \le 1$,
every $\xi$ in the open upper half of the closed unit disk (`‖ξ‖ ≤ 1` and `0 < ξ.im`) satisfies
`(nflmm2Gen β ξ).re > 0`. -/
theorem re_nflmm2Gen_pos_of_im_pos {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) (him : 0 < ξ.im) :
    0 < (nflmm2Gen β ξ).re := by
  have hne1 : ξ ≠ 1 := by intro h1; rw [h1, Complex.one_im] at him; exact lt_irrefl 0 him
  obtain ⟨hne, hlo, hhi⟩ := arg_nflmm2Gen_mem_Icc_of_im_nonneg hβ₀ hβ₁ hξ him.le hne1
  rcases eq_or_lt_of_le hβ₁ with rfl | hβ_lt
  · have hre_one : (nflmm2Gen 1 ξ).re = 3 / 2 - 2 * ξ.re + (ξ.re ^ 2 - ξ.im ^ 2) / 2 := by
      rw [nflmm2Gen_one]
      simp [sq, Complex.mul_re]
      ring
    have hsq : ξ.re ^ 2 + ξ.im ^ 2 ≤ 1 := by
      have hns : Complex.normSq ξ ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg ξ]
      simpa [Complex.normSq_apply, sq] using hns
    have him_sq : 0 < ξ.im ^ 2 := sq_pos_of_pos him
    nlinarith [sq_nonneg (1 - ξ.re)]
  · have hlt : -(Real.pi / 2) < (nflmm2Gen β ξ).arg := by
      have h1 : -(Real.pi / 2) < -(β * Real.pi / 2) := by nlinarith [Real.pi_pos]
      exact h1.trans_le hlo
    have hlt2 : (nflmm2Gen β ξ).arg < Real.pi / 2 := hhi.trans_lt (by positivity)
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp (abs_lt.mpr ⟨hlt, hlt2⟩) with hre | h0
    · exact hre
    · exact absurd h0 hne

/-- **Repaired Theorem 5 negative imaginary part**: for $0 < \beta \le
1$, every $\xi$ in the open upper half of the closed unit disk (`‖ξ‖ ≤ 1` and `0 < ξ.im`) satisfies
`(nflmm2Gen β ξ).im < 0`. -/
theorem im_nflmm2Gen_neg_of_im_pos {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) (him : 0 < ξ.im) :
    (nflmm2Gen β ξ).im < 0 := by
  have hne1 : ξ ≠ 1 := by intro h1; rw [h1, Complex.one_im] at him; exact lt_irrefl 0 him
  obtain ⟨_, _, hhi⟩ := arg_nflmm2Gen_mem_Icc_of_im_nonneg hβ₀ hβ₁ hξ him.le hne1
  rw [← Complex.arg_neg_iff]
  refine lt_of_le_of_ne hhi ?_
  intro harg0
  have h1ξ_re : 0 < (1 - ξ).re := by
    have hsq : ξ.re ^ 2 + ξ.im ^ 2 ≤ 1 := by
      have hns : Complex.normSq ξ ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg ξ]
      simpa [Complex.normSq_apply, sq] using hns
    have him_sq : 0 < ξ.im ^ 2 := sq_pos_of_pos him
    simpa [Complex.sub_re] using show (0 : ℝ) < 1 - ξ.re by nlinarith
  have h1ξ_arg_neg : (1 - ξ).arg < 0 :=
    Complex.arg_neg_iff.mpr (by simpa [Complex.sub_im] using him)
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hne1.symm
  have h1ξ_arg_lb : -(Real.pi / 2) ≤ (1 - ξ).arg := by
    rw [Complex.neg_pi_div_two_le_arg_iff]; exact Or.inl h1ξ_re.le
  have hcpow_arg : ((1 - ξ) ^ (β : ℂ)).arg = β * (1 - ξ).arg := by
    rw [Complex.cpow_def_of_ne_zero h1ξ, Complex.arg_exp]
    have him_prod : ((1 - ξ).log * (β : ℂ)).im = β * (1 - ξ).arg := by
      simp [Complex.log_im]; ring
    rw [him_prod]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by nlinarith [h1ξ_arg_lb, Real.pi_pos], by nlinarith [h1ξ_arg_neg, Real.pi_pos]⟩
  have hpoly_re : 0 < (nflmm2Poly β ξ).re := by
    rw [nflmm2Poly_def]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_im, Complex.ofReal_im]
    have h1 : 0 < 1 - ξ.re := by simpa [Complex.sub_re] using h1ξ_re
    nlinarith
  have hpoly_im : (nflmm2Poly β ξ).im < 0 := by
    rw [nflmm2Poly_def]
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.div_ofNat_im,
      Complex.ofReal_im, zero_div, add_zero, Complex.mul_im, Complex.div_ofNat_re,
      Complex.ofReal_re, zero_mul, zero_sub]
    nlinarith
  have hpoly_arg_neg : (nflmm2Poly β ξ).arg < 0 := Complex.arg_neg_iff.mpr hpoly_im
  have hpoly_arg_gt : -(Real.pi / 2) < (nflmm2Poly β ξ).arg := by
    rw [Complex.neg_pi_div_two_lt_arg_iff]; exact Or.inl hpoly_re
  have hcpow_ne : (1 - ξ) ^ (β : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h1ξ]; exact Complex.exp_ne_zero _
  have hpoly_ne : nflmm2Poly β ξ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hpoly_re; exact lt_irrefl 0 hpoly_re
  have hsum_arg : (nflmm2Gen β ξ).arg = ((1 - ξ) ^ (β : ℂ)).arg + (nflmm2Poly β ξ).arg := by
    rw [nflmm2Gen_def]
    refine Complex.arg_mul hcpow_ne hpoly_ne ?_
    constructor
    · rw [hcpow_arg]; nlinarith [h1ξ_arg_lb, hpoly_arg_gt, Real.pi_pos]
    · rw [hcpow_arg]; nlinarith [h1ξ_arg_neg, hpoly_arg_neg, Real.pi_pos]
  have hneg : (nflmm2Gen β ξ).arg < 0 := by
    rw [hsum_arg, hcpow_arg]; nlinarith [h1ξ_arg_neg, hpoly_arg_neg]
  linarith

/-- **Section 5 Theorem 5 counterexample outside the unit disk**: in Section 5
(`arXiv:2201.09103v1`, lines 701–703), Theorem 5 omits the unit-disk restriction $|\xi| \le 1$
when claiming $\mathrm{Re}\,\delta(\xi) > 0$ and $\mathrm{Im}\,\delta(\xi) < 0$ for
$\mathrm{Im}(\xi) > 0$. At $\beta = 1$ and $\xi = 2 + i$ (`0 < (2 + I).im`, `‖2 + I‖ > 1`),
$\delta(2 + i) = -1$ has `re = -1 < 0` and `im = 0`. -/
theorem errata_thm4_outside_disk :
    0 < (2 + Complex.I).im ∧ (nflmm2Gen 1 (2 + Complex.I)).re < 0 ∧
      (nflmm2Gen 1 (2 + Complex.I)).im = 0 := by
  have him : 0 < (2 + Complex.I).im := by simp
  have hval : nflmm2Gen 1 (2 + Complex.I) = -1 := by
    rw [nflmm2Gen_one]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * hi
  refine ⟨him, ?_, ?_⟩
  · rw [hval]; norm_num
  · rw [hval]; simp

/-- Full closed-disk argument bound: for $0 < \beta \le 1$ and every $\xi \neq 1$ with $\|\xi\|
\le 1$, `|(nflmm2Gen β ξ).arg| ≤ β * π / 2`. -/
theorem abs_arg_nflmm2Gen_le {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) (hne1 : ξ ≠ 1) :
    |(nflmm2Gen β ξ).arg| ≤ β * Real.pi / 2 := by
  rcases le_or_gt 0 ξ.im with him | him
  · obtain ⟨_, hlo, hhi⟩ := arg_nflmm2Gen_mem_Icc_of_im_nonneg hβ₀ hβ₁ hξ him hne1
    exact abs_le.mpr ⟨hlo, by linarith [mul_nonneg hβ₀.le Real.pi_pos.le]⟩
  · have him_conj : 0 ≤ (starRingEnd ℂ ξ).im := by simp [him.le]
    have hne_conj : starRingEnd ℂ ξ ≠ 1 := by
      intro h1
      have := congrArg (starRingEnd ℂ) h1
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_one] at this
      exact hne1 this
    obtain ⟨_, hlo, hhi⟩ :=
      arg_nflmm2Gen_mem_Icc_of_im_nonneg hβ₀ hβ₁ (by simpa using hξ) him_conj hne_conj
    have hconj_eq := nflmm2Gen_conj_of_norm_le_one β hξ
    have harg_ne_pi : (nflmm2Gen β ξ).arg ≠ Real.pi := by
      intro hpi
      have harg_conj : (starRingEnd ℂ (nflmm2Gen β ξ)).arg = Real.pi := by
        rw [Complex.arg_conj]; exact ite_eq_left hpi
      rw [← hconj_eq] at harg_conj
      rw [harg_conj] at hhi
      linarith [Real.pi_pos]
    have harg_conj_eq : (starRingEnd ℂ (nflmm2Gen β ξ)).arg = -(nflmm2Gen β ξ).arg := by
      rw [Complex.arg_conj]; exact ite_eq_right harg_ne_pi
    rw [hconj_eq, harg_conj_eq] at hlo hhi
    exact abs_le.mpr ⟨by linarith [mul_nonneg hβ₀.le Real.pi_pos.le], by linarith⟩

/-- **Theorem 6 ($A$-stability of NFLMM2)**: for every $0 < \beta \le 1$, NFLMM2 is $A$-stable
($\Sigma_\beta \subseteq S$, i.e.,
`analyticalStableRegion β ⊆ flmmStabilityRegion (nflmm2Weight β)`). -/
theorem isAStable_nflmm2 {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    IsAStable (nflmm2Weight β) β := by
  rw [isAStable_def]
  intro z hz
  rw [mem_analyticalStableRegion_iff] at hz
  rw [flmmStabilityRegion_nflmm2Weight hβ₀ hβ₁]
  rintro ⟨ξ, hξ, hgen⟩
  rcases eq_or_ne ξ 1 with rfl | hne1
  · rw [nflmm2Gen_def, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ₀.ne'),
      zero_mul] at hgen
    exact hz.1 hgen.symm
  · have harg_le := abs_arg_nflmm2Gen_le hβ₀ hβ₁ hξ hne1
    rw [hgen] at harg_le
    exact hz.2.not_ge harg_le

/-- For every $0 < \beta \le 1$, NFLMM2 is $A(\pi / 2)$-stable (`{z : z.re < 0} ⊆ S`). -/
theorem isAAlphaStable_pi_div_two_nflmm2 {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    IsAAlphaStable (nflmm2Weight β) (Real.pi / 2) :=
  (isAStable_nflmm2 hβ₀ hβ₁).isAAlphaStable_pi_div_two hβ₁

/-- For every $0 < \beta \le 1$, NFLMM2 is unconditionally stable (`(-∞, 0) ⊆ S`). -/
theorem isUnconditionallyStable_nflmm2 {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    IsUnconditionallyStable (nflmm2Weight β) :=
  (isAStable_nflmm2 hβ₀ hβ₁).isUnconditionallyStable hβ₁

end NFLMM2Stability

/-! ### 2. Stability Region Comparisons (FT2, FBDF2, NFLMM2, FAM1) and $\beta \to 1^-$ -/

section MethodComparisons

/-- Along the negative real axis as $\xi \to (-1)^+$, the FT2 generating function blows up:
`Re(δ_{FT2}(r)) → +∞` as `r → (-1)^+` in `ℝ` (witnessing the unbounded unstable region of FT2). -/
theorem tendsto_re_ft2Gen_nhdsGT_neg_one {β : ℝ} (hβ₀ : 0 < β) :
    Tendsto (fun r : ℝ ↦ (ft2Gen β (r : ℂ)).re) (𝓝[>] (-1 : ℝ)) atTop := by
  have hreal : ∀ᶠ r : ℝ in 𝓝[>] (-1 : ℝ),
      (ft2Gen β (r : ℂ)).re = (2 * (1 - r) / (1 + r)) ^ β := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)
    filter_upwards [hmem] with r hr
    have hr_pos : 0 < 2 * (1 - r) / (1 + r) := by
      have h1 : 0 < 1 - r := sub_pos.mpr hr.2
      have h2 : 0 < 1 + r := by linarith [hr.1]
      positivity
    rw [ft2Gen_def]
    have hdiv : 2 * (1 - (r : ℂ)) / (1 + (r : ℂ)) = ((2 * (1 - r) / (1 + r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv, ← Complex.ofReal_cpow hr_pos.le, Complex.ofReal_re]
  rw [tendsto_congr' hreal]
  have h1r : Tendsto (fun r : ℝ ↦ 2 * (1 - r)) (𝓝[>] (-1 : ℝ)) (𝓝 4) := by
    have hc : Continuous (fun r : ℝ ↦ 2 * (1 - r)) := by fun_prop
    have hca : ContinuousAt (fun r : ℝ ↦ 2 * (1 - r)) (-1) := hc.continuousAt
    rw [show (4 : ℝ) = 2 * (1 - (-1 : ℝ)) by norm_num]
    exact hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (-1 : ℝ) ≤ 𝓝 (-1))
  have hadd : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[>] (-1 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ 1 + r) := by fun_prop
      have hca : ContinuousAt (fun r : ℝ ↦ 1 + r) (-1) := hc.continuousAt
      simpa using hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (-1 : ℝ) ≤ 𝓝 (-1))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [Set.mem_Ioi] using by linarith [Set.mem_Ioi.mp hr]
  have hfrac : Tendsto (fun r : ℝ ↦ 2 * (1 - r) / (1 + r)) (𝓝[>] (-1 : ℝ)) atTop :=
    Filter.Tendsto.pos_mul_atTop (by norm_num) h1r (tendsto_inv_nhdsGT_zero.comp hadd)
  exact (tendsto_rpow_atTop hβ₀).comp hfrac

/-- Along the unit circle $\xi = e^{i\theta}$ for $0 < \theta < \pi$, the FT2 generating
function lies on the boundary of $\Sigma_\beta$: `|(ft2Gen β (exp (θ * I))).arg| = β * π / 2`. -/
theorem abs_arg_ft2Gen_exp_I_mul {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) {θ : ℝ}
    (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    |(ft2Gen β (Complex.exp ((θ : ℂ) * Complex.I))).arg| = β * Real.pi / 2 := by
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith)
  have htan_pos : 0 < Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hquo : 2 * (1 - Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 + Complex.exp ((θ : ℂ) * Complex.I)) =
      ((2 * Real.tan (θ / 2) : ℝ) : ℂ) * (-Complex.I) := by
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hneg : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show (((θ / 2 : ℝ) : ℂ) * Complex.I +
        (-((θ / 2 : ℝ) : ℂ)) * Complex.I) = 0 by ring, Complex.exp_zero]
    have hpol1 : 1 - Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          (((-2 : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ)) := by
      have hdiff : Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) -
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
          ((-2 : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
        rw [show (-((θ / 2 : ℝ) : ℂ)) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [← hdiff, mul_sub, hneg, h1]
    have hpol2 : 1 + Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * ((2 : ℂ) * (Real.cos (θ / 2) : ℂ)) := by
      have hsum : Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) +
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
          (2 : ℂ) * (Real.cos (θ / 2) : ℂ) := by
        rw [show (-((θ / 2 : ℝ) : ℂ)) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [← hsum, mul_add, hneg, h1]
    have hexp_ne : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hcos_ne : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    rw [hpol1, hpol2, Real.tan_eq_sin_div_cos, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    field_simp [hexp_ne, hcos_ne]
    rw [Complex.ofReal_div, mul_div_cancel₀ _ hcos_ne]
  have harg_quo : (2 * (1 - Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 + Complex.exp ((θ : ℂ) * Complex.I))).arg = -(Real.pi / 2) := by
    rw [hquo, Complex.arg_real_mul (-Complex.I) (mul_pos two_pos htan_pos), Complex.arg_neg_I]
  have hne_quo : 2 * (1 - Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 + Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
    rw [hquo]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos two_pos htan_pos).ne')
      (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [ft2Gen_def, Complex.cpow_def_of_ne_zero hne_quo, Complex.arg_exp]
  have him_eq : ((2 * (1 - Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 + Complex.exp ((θ : ℂ) * Complex.I))).log * (β : ℂ)).im = -(β * Real.pi / 2) := by
    simp [Complex.log_im, harg_quo]; ring
  rw [him_eq, toIocMod_eq_self Real.two_pi_pos |>.mpr
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, abs_neg,
    abs_of_nonneg (by positivity)]

/-- Exact negative-one intercept of FBDF2: `fbdf2Gen β (-1) = 4 ^ β`. -/
theorem fbdf2Gen_neg_one (β : ℝ) : fbdf2Gen β (-1) = ((4 ^ β : ℝ) : ℂ) := by
  rw [fbdf2Gen_eq]
  have hval : (3 / 2 - 2 * (-1 : ℂ) + (1 / 2) * (-1 : ℂ) ^ 2) = (4 : ℝ) := by norm_num
  rw [hval, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]

/-- Exact negative-one intercept of NFLMM2: `nflmm2Gen β (-1) = 2 ^ β * (1 + β)`. -/
theorem nflmm2Gen_neg_one (β : ℝ) : nflmm2Gen β (-1) = ((2 ^ β * (1 + β) : ℝ) : ℂ) := by
  rw [nflmm2Gen_def, nflmm2Poly_def]
  have h1 : (1 - (-1 : ℂ)) = (2 : ℝ) := by norm_num
  have h2 : (1 + (β : ℂ) / 2 - (β : ℂ) / 2 * (-1 : ℂ)) = ((1 + β : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow zero_le_two]
  push_cast; rfl

/-- Exact negative-one intercept of FAM1: `fam1Gen β (-1) = 2 ^ β / (1 - β)`. -/
theorem fam1Gen_neg_one (β : ℝ) : fam1Gen β (-1) = ((2 ^ β / (1 - β) : ℝ) : ℂ) := by
  rw [fam1Gen_def]
  have h1 : (1 - (-1 : ℂ)) = (2 : ℝ) := by norm_num
  have h2 : (1 - (β : ℂ) / 2 + (β : ℂ) / 2 * (-1 : ℂ)) = ((1 - β : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, ← Complex.ofReal_cpow zero_le_two]
  push_cast; rfl

/-- Strict ordering of the positive real-axis unstable-region intercepts at `ξ = -1`,
`δ_{FBDF2}(-1) < δ_{NFLMM2}(-1)` for `0 < β < 1` (since `2^β < 1 + β` by strict convexity of
`t ↦ 2^t` on `[0, 1]`, giving `4^β < 2^β (1 + β)`). -/
theorem fbdf2Gen_neg_one_lt_nflmm2Gen_neg_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    (fbdf2Gen β (-1)).re < (nflmm2Gen β (-1)).re := by
  rw [fbdf2Gen_neg_one, nflmm2Gen_neg_one, Complex.ofReal_re, Complex.ofReal_re,
    show (4 : ℝ) ^ β = 2 ^ β * 2 ^ β by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow zero_le_two zero_le_two]]
  have h2β_pos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos zero_lt_two β
  refine mul_lt_mul_of_pos_left ?_ h2β_pos
  have hsc : StrictConvexOn ℝ Set.univ Real.exp := strictConvexOn_exp
  have ha : (0 : ℝ) < 1 - β := sub_pos.mpr hβ₁
  have hsum : (1 - β) + β = 1 := by ring
  have hne : (0 : ℝ) ≠ Real.log 2 := (Real.log_pos one_lt_two).ne'.symm
  have hcv := hsc.2 (Set.mem_univ 0) (Set.mem_univ (Real.log 2)) hne ha hβ₀ hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log zero_lt_two] at hcv
  rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  linarith

/-- Strict negative-one intercept ordering `δ_{NFLMM2}(-1) < δ_{FAM1}(-1)` for `0 < β < 1`
(since `1 - β^2 < 1`, so `1 + β < 1 / (1 - β)`). -/
theorem nflmm2Gen_neg_one_lt_fam1Gen_neg_one {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    (nflmm2Gen β (-1)).re < (fam1Gen β (-1)).re := by
  rw [nflmm2Gen_neg_one, fam1Gen_neg_one, Complex.ofReal_re, Complex.ofReal_re]
  have h2β_pos : 0 < (2 : ℝ) ^ β := Real.rpow_pos_of_pos zero_lt_two β
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ₁
  rw [lt_div_iff₀ h1β_pos]
  nlinarith [sq_pos_of_pos hβ₀]

/-- As `β → 1⁻`, the positive real-axis unstable-region intercept `δ_{FAM1}(-1)` of FAM1 blows up
to `+∞`, reflecting the unbounded expansion of FAM1's unstable region along `[0, +∞)` toward the
right-half-plane unstable region of FT2 as `β → 1⁻`. -/
theorem tendsto_fam1Gen_neg_one_nhdsLT_one :
    Tendsto (fun β : ℝ ↦ (fam1Gen β (-1)).re) (𝓝[<] 1) atTop := by
  have heq : (fun β : ℝ ↦ (fam1Gen β (-1)).re) = fun β ↦ 2 ^ β / (1 - β) := by
    ext β; rw [fam1Gen_neg_one, Complex.ofReal_re]
  rw [heq]
  have hnum : Tendsto (fun β : ℝ ↦ (2 : ℝ) ^ β) (𝓝[<] 1) (𝓝 2) := by
    have hc : Continuous (fun β : ℝ ↦ (2 : ℝ) ^ β) := continuous_const.rpow continuous_id
      (fun _ ↦ Or.inl (by norm_num))
    have hca : ContinuousAt (fun β : ℝ ↦ (2 : ℝ) ^ β) 1 := hc.continuousAt
    simpa using hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hden : Tendsto (fun β : ℝ ↦ 1 - β) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun β : ℝ ↦ 1 - β) := by fun_prop
      have hca : ContinuousAt (fun β : ℝ ↦ 1 - β) 1 := hc.continuousAt
      simpa using hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      simpa [Set.mem_Iio, Set.mem_Ioi] using sub_pos.mpr hβ
  exact Filter.Tendsto.pos_mul_atTop zero_lt_two hnum (tendsto_inv_nhdsGT_zero.comp hden)

/-- **Errata Item 4 witness**: in Section 6 (`arXiv:2201.09103v1`, line 820), the displayed formula
for $\delta_{\mathrm{FBDF2}}(\xi)$ prints $\frac{3}{2} - 2\xi + \frac{1}{2}$ (omitting $\xi^2$),
which disagrees with the true $\delta_{\mathrm{FBDF2}}(\xi) = (\frac{3}{2} - 2\xi +
\frac{1}{2}\xi^2)^\beta$ at $\xi = 2$ and $\xi = i$. -/
theorem errata_sec6_fbdf2_typo :
    ((3 / 2 - 2 * (2 : ℂ) + 1 / 2) ^ (1 : ℂ) ≠ fbdf2Gen 1 2) ∧
      ((3 / 2 - 2 * Complex.I + 1 / 2) ^ (1 : ℂ) ≠ fbdf2Gen 1 Complex.I) := by
  rw [fbdf2Gen_eq, Complex.ofReal_one, Complex.cpow_one, Complex.cpow_one, Complex.cpow_one]
  refine ⟨by norm_num, ?_⟩
  intro h
  have hi := Complex.I_sq
  have hdiff : (3 / 2 - 2 * Complex.I + 1 / 2) - fbdf2Gen 1 Complex.I =
      -(1 / 2 : ℂ) * Complex.I ^ 2 + (1 / 2 : ℂ) := by
    rw [fbdf2Gen_eq, Complex.ofReal_one, Complex.cpow_one]; ring
  rw [h, sub_self, hi] at hdiff
  norm_num at hdiff

/-- Pointwise $\beta \to 1^-$ convergence of NFLMM2 generating function to the classical BDF2
polynomial `nflmm2Gen 1 ξ` for every `ξ : ℂ`. -/
theorem tendsto_nflmm2Gen_nhdsLT_one (ξ : ℂ) :
    Tendsto (fun β : ℝ ↦ nflmm2Gen β ξ) (𝓝[<] 1) (𝓝 (nflmm2Gen 1 ξ)) := by
  have hlim1 : Tendsto (fun β : ℝ ↦ (1 - ξ) ^ (β : ℂ)) (𝓝[<] 1) (𝓝 ((1 - ξ) ^ (1 : ℂ))) := by
    by_cases h1 : 1 - ξ = 0
    · rw [h1]
      have hev : (fun β : ℝ ↦ (0 : ℂ) ^ (β : ℂ)) =ᶠ[𝓝[<] 1] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
        rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ.1.ne')]
      rw [tendsto_congr' hev, Complex.zero_cpow one_ne_zero]
      exact tendsto_const_nhds
    · have hct : ContinuousAt (fun z : ℂ ↦ (1 - ξ) ^ z) ((1 : ℝ) : ℂ) := continuousAt_const_cpow h1
      have hct' : ContinuousAt (fun β : ℝ ↦ (1 - ξ) ^ (β : ℂ)) 1 :=
        hct.comp (continuousAt_id.ofReal)
      simpa using hct'.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hlim2 : Tendsto (fun β : ℝ ↦ nflmm2Poly β ξ) (𝓝[<] 1) (𝓝 (nflmm2Poly 1 ξ)) := by
    have hc : Continuous (fun β : ℝ ↦ nflmm2Poly β ξ) := by simp only [nflmm2Poly_def]; fun_prop
    have hca : ContinuousAt (fun β : ℝ ↦ nflmm2Poly β ξ) 1 := hc.continuousAt
    exact hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  simpa only [nflmm2Gen_def, Complex.ofReal_one] using hlim1.mul hlim2

/-- Pointwise $\beta \to 1^-$ convergence of FAM1 generating function to the trapezoidal
generating function `2 * (1 - ξ) / (1 + ξ)` for every `ξ ≠ -1`. -/
theorem tendsto_fam1Gen_nhdsLT_one {ξ : ℂ} (hξ : ξ ≠ -1) :
    Tendsto (fun β : ℝ ↦ fam1Gen β ξ) (𝓝[<] 1) (𝓝 (2 * (1 - ξ) / (1 + ξ))) := by
  have hlim_num : Tendsto (fun β : ℝ ↦ (1 - ξ) ^ (β : ℂ)) (𝓝[<] 1) (𝓝 (1 - ξ)) := by
    by_cases h1 : 1 - ξ = 0
    · have hξ1 : ξ = 1 := (sub_eq_zero.mp h1).symm
      subst hξ1
      have hev : (fun β : ℝ ↦ (1 - (1 : ℂ)) ^ (β : ℂ)) =ᶠ[𝓝[<] 1] fun _ ↦ 0 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with β hβ
        rw [sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hβ.1.ne')]
      rw [tendsto_congr' hev]
      simp [sub_self]
    · have hct : ContinuousAt (fun z : ℂ ↦ (1 - ξ) ^ z) ((1 : ℝ) : ℂ) := continuousAt_const_cpow h1
      have hct' : ContinuousAt (fun β : ℝ ↦ (1 - ξ) ^ (β : ℂ)) 1 :=
        hct.comp (continuousAt_id.ofReal)
      simpa using hct'.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hlim_den : Tendsto (fun β : ℝ ↦ (1 - (β : ℂ) / 2) + ((β : ℂ) / 2) * ξ) (𝓝[<] 1)
      (𝓝 ((1 + ξ) / 2)) := by
    have hc : Continuous (fun β : ℝ ↦ (1 - (β : ℂ) / 2) + ((β : ℂ) / 2) * ξ) := by fun_prop
    have hca : ContinuousAt (fun β : ℝ ↦ (1 - (β : ℂ) / 2) + ((β : ℂ) / 2) * ξ) 1 :=
      hc.continuousAt
    rw [show ((1 + ξ) / 2 : ℂ) = (1 - ((1 : ℝ) : ℂ) / 2) + (((1 : ℝ) : ℂ) / 2) * ξ by
      push_cast; ring]
    exact hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have hden_ne : (1 + ξ) / 2 ≠ 0 := by
    intro h0; exact hξ (by linear_combination 2 * h0)
  have h1ξ : 1 + ξ ≠ 0 := by
    intro h0; exact hξ (by linear_combination h0)
  have hdiv := hlim_num.div hlim_den hden_ne
  rw [show (2 * (1 - ξ) / (1 + ξ) : ℂ) = (1 - ξ) / ((1 + ξ) / 2) by
    field_simp [hden_ne, h1ξ]]
  refine hdiv.congr' (Eventually.of_forall fun β ↦ ?_)
  change (1 - ξ) ^ (β : ℂ) / ((1 - (β : ℂ) / 2) + (β : ℂ) / 2 * ξ) = fam1Gen β ξ
  rw [fam1Gen_def]

end MethodComparisons

end Papers.arxiv_2201_09103
