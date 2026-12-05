module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Root-Counting, Minimum-Time IFT, and Symmetry Involution Engines

Provides three reusable analytical engines underlying the existence, multiplicity, and symmetry
classification of $n$-ejection-collision ($n$-EC) orbits in the restricted three-body problem and
the Hill problem (`arXiv:2203.02950v1`):

1. **1D Minimum-Time Implicit Function Theorem (`implicitRootIcc`)**: quantitative existence,
   uniqueness, affine-approximation error bounds, and parameter-Lipschitz continuity on
   $[T_0 - \delta, T_0 + \delta]$.
2. **Exact 4-Root Theorem on $[0, \pi)$ (`perturbedSinFourRoot`, `perturbedSinFourRootIco`)**:
   proves `Nat.card = 4` roots in $[0, \pi)$ unconditionally and an explicit strictly increasing
   4-tuple in $(0, \pi)$ with $|\theta_m - m\pi/4| \le B / (2A)$ under $0 < M(0)$.
3. **Involution-on-4-Boxes Symmetry Classifier (`fin_four_x_refl_classify`,
   `fin_four_y_refl_classify`)**: classifies $x$-axis and $y$-axis time-reversal involutions on
   the four root boxes around $m\pi / 4$.

## Main declarations

- `Papers.arxiv_2203_02950.implicitRootIcc`,
  `Papers.arxiv_2203_02950.implicitRootIcc_mem_Ioo_of_strictMonoOn`,
  `Papers.arxiv_2203_02950.implicitRootIcc_mem_Icc_of_lowerSlope`,
  `Papers.arxiv_2203_02950.implicitRootIcc_mem_Ioo_of_lowerSlope`,
  `Papers.arxiv_2203_02950.abs_implicitRootIcc_sub_affine_le`,
  `Papers.arxiv_2203_02950.abs_implicitRootIcc_sub_affine_on_ball_le`,
  `Papers.arxiv_2203_02950.abs_implicitRootIcc_sub_implicitRootIcc_le`,
  `Papers.arxiv_2203_02950.implicitRoot_param_lipschitz`.
- `Papers.arxiv_2203_02950.perturbedSinFourRoot`,
  `Papers.arxiv_2203_02950.wrapAngleZeroPi`,
  `Papers.arxiv_2203_02950.perturbedSinFourRootIco`,
  `Papers.arxiv_2203_02950.perturbedSinFourRoot_spec`,
  `Papers.arxiv_2203_02950.natCard_roots_Ico_zero_pi_eq_four`,
  `Papers.arxiv_2203_02950.perturbedSinFourRootIco_spec`,
  `Papers.arxiv_2203_02950.perturbedSinFourRoot_pos_zero_spec`,
  `Papers.arxiv_2203_02950.exists_four_roots_Ico_zero_pi_of_pos_zero`.
- `Papers.arxiv_2203_02950.reflAngleX`,
  `Papers.arxiv_2203_02950.reflAngleX_mem_Ico_and_involutive`,
  `Papers.arxiv_2203_02950.fin_four_x_refl_classify`,
  `Papers.arxiv_2203_02950.fin_four_y_refl_classify`,
  `Papers.arxiv_2203_02950.fin_four_x_refl_classify_mod_pi`,
  `Papers.arxiv_2203_02950.fin_four_y_refl_classify_mod_pi`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Equations `\eqref{eqppal}`–`\eqref{zerosTFI}` (`main.tex:847–863`) and Section 7
  (`main.tex:1689–1695`): exact 4-root theorem on $[0, \pi)$ and $x$-axis symmetry pairing.
- Lemma 6 (`main.tex:1553–1635`): 1D implicit function theorem for $\hat{\mathcal{T}}^*(\theta_0)$.
- Section 8, Corollary 8.1 (`main.tex:1732–1741`): Hill problem $x$- and $y$-axis symmetries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

noncomputable section

/-! ### Shared trigonometric and cardinality helpers -/

private lemma cos_ge_half_of_abs_le_pi_div_three {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx

private lemma cos_gt_half_of_abs_lt_pi_div_three {x : ℝ} (hx : |x| < Real.pi / 3) :
    1 / 2 < Real.cos x := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos
    ⟨abs_nonneg x, by linarith [Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx

private lemma sin_gt_half_of_mem_Icc_third_two_thirds {x : ℝ}
    (hx : x ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3)) : 1 / 2 < Real.sin x := by
  rw [← Real.cos_pi_div_two_sub]
  exact cos_gt_half_of_abs_lt_pi_div_three
    (abs_lt.mpr ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1, Real.pi_pos]⟩)

private lemma sin_sub_sin_ge_half {x y : ℝ} (hx : |x| ≤ Real.pi / 3) (hy : |y| ≤ Real.pi / 3)
    (hxy : x ≤ y) : (1 / 2) * (y - x) ≤ Real.sin y - Real.sin x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
      Real.continuous_sin.continuousOn (fun t _ ↦ Real.hasDerivAt_sin t)
    have hc_abs : |c| ≤ Real.pi / 3 := by
      rw [abs_le] at hx hy ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hcos : 1 / 2 ≤ Real.cos c := cos_ge_half_of_abs_le_pi_div_three hc_abs
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
    nlinarith [sub_pos.mpr hlt]

private lemma abs_sin_ge_half_abs {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    (1 / 2) * |x| ≤ |Real.sin x| := by
  have h0 : |(0 : ℝ)| ≤ Real.pi / 3 := by rw [abs_zero]; positivity
  rcases le_total 0 x with hnonneg | hnonpos
  · have h := sin_sub_sin_ge_half h0 hx hnonneg
    rw [Real.sin_zero, sub_zero, sub_zero] at h
    rw [abs_of_nonneg hnonneg]; exact h.trans (le_abs_self _)
  · have h := sin_sub_sin_ge_half hx h0 hnonpos
    rw [Real.sin_zero, zero_sub, zero_sub] at h
    rw [abs_of_nonpos hnonpos, ← abs_neg (Real.sin x)]; exact h.trans (le_abs_self _)

private lemma natCard_eq_of_eq_range_fin {n : ℕ} {S : Set ℝ} {f : Fin n → ℝ}
    (hinj : Function.Injective f) (hS : S = Set.range f) : Nat.card S = n := by
  rw [hS]
  exact (Nat.card_congr (Equiv.ofInjective f hinj).symm).trans (Nat.card_fin n)

/-! ### Engine 0: 1D Minimum-Time IFT and Parameter-Lipschitz Dependence -/

/-- Canonical root selector on `[T₀ - δ, T₀ + δ]`, returning a root in `[T₀ - δ, T₀ + δ]` when one
exists and `T₀` otherwise. -/
@[expose] def implicitRootIcc (g : ℝ → ℝ) (T₀ δ : ℝ) : ℝ :=
  @dite ℝ (∃ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), g t = 0) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ T₀)

/-- Unfolding equation for `implicitRootIcc`. -/
theorem implicitRootIcc_def (g : ℝ → ℝ) (T₀ δ : ℝ) :
    implicitRootIcc g T₀ δ =
      @dite ℝ (∃ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), g t = 0) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ T₀) := rfl

private lemma implicitRootIcc_mem_and_zero {g : ℝ → ℝ} {T₀ δ : ℝ}
    (hex : ∃ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), g t = 0) :
    implicitRootIcc g T₀ δ ∈ Set.Icc (T₀ - δ) (T₀ + δ) ∧ g (implicitRootIcc g T₀ δ) = 0 := by
  rw [implicitRootIcc_def]
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

/-- Unique interior root characterization for `implicitRootIcc` under continuity, strict
monotonicity on `[T₀ - δ, T₀ + δ]`, and strict opposite signs at the endpoints. -/
theorem implicitRootIcc_mem_Ioo_of_strictMonoOn {g : ℝ → ℝ} {T₀ δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn g (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hmono : StrictMonoOn g (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hleft : g (T₀ - δ) < 0) (hright : 0 < g (T₀ + δ)) :
    implicitRootIcc g T₀ δ ∈ Set.Ioo (T₀ - δ) (T₀ + δ) ∧
      g (implicitRootIcc g T₀ δ) = 0 ∧
      ∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), g t = 0 → t = implicitRootIcc g T₀ δ := by
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by linarith) hcont ⟨hleft.le, hright.le⟩
  obtain ⟨hIcc, hzero⟩ := implicitRootIcc_mem_and_zero ⟨t, ht, hgt⟩
  refine ⟨⟨lt_of_le_of_ne hIcc.1 fun heq ↦ by rw [← heq] at hzero; linarith,
    lt_of_le_of_ne hIcc.2 fun heq ↦ by rw [heq] at hzero; linarith⟩, hzero,
    fun s hs hgs ↦ hmono.injOn hs hIcc (hgs.trans hzero.symm)⟩

private lemma lowerSlope_abs_le {g : ℝ → ℝ} {a b c : ℝ}
    (hslope : ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ ≤ t₂ → c * (t₂ - t₁) ≤ g t₂ - g t₁)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    c * |t₁ - t₂| ≤ |g t₁ - g t₂| := by
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_sub_comm]
    exact (hslope t₁ ht₁ t₂ ht₂ hle).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (hslope t₂ ht₂ t₁ ht₁ hle).trans (le_abs_self _)

/-- Weak-inequality 1D implicit function theorem on `[T₀ - δ, T₀ + δ]` when `|g T₀| ≤ c * δ`. -/
theorem implicitRootIcc_mem_Icc_of_lowerSlope {g : ℝ → ℝ} {T₀ δ c : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c) (hcont : ContinuousOn g (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hslope : ∀ t₁ ∈ Set.Icc (T₀ - δ) (T₀ + δ), ∀ t₂ ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      t₁ ≤ t₂ → c * (t₂ - t₁) ≤ g t₂ - g t₁)
    (hT₀ : |g T₀| ≤ c * δ) :
    implicitRootIcc g T₀ δ ∈ Set.Icc (T₀ - δ) (T₀ + δ) ∧
      g (implicitRootIcc g T₀ δ) = 0 ∧
      (∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), g t = 0 → t = implicitRootIcc g T₀ δ) ∧
      |implicitRootIcc g T₀ δ - T₀| ≤ |g T₀| / c := by
  have hmono : StrictMonoOn g (Set.Icc (T₀ - δ) (T₀ + δ)) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    linarith [hslope t₁ ht₁ t₂ ht₂ hlt.le, mul_pos hc (sub_pos.mpr hlt)]
  have hT₀_mem : T₀ ∈ Set.Icc (T₀ - δ) (T₀ + δ) := ⟨by linarith, by linarith⟩
  have hT₀_abs := abs_le.mp hT₀
  have hleft : g (T₀ - δ) ≤ 0 := by
    linarith [hslope (T₀ - δ) ⟨le_rfl, by linarith⟩ T₀ hT₀_mem (by linarith)]
  have hright : 0 ≤ g (T₀ + δ) := by
    linarith [hslope T₀ hT₀_mem (T₀ + δ) ⟨by linarith, le_rfl⟩ (by linarith)]
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by linarith) hcont ⟨hleft, hright⟩
  obtain ⟨hIcc, hzero⟩ := implicitRootIcc_mem_and_zero ⟨t, ht, hgt⟩
  refine ⟨hIcc, hzero, fun s hs hgs ↦ hmono.injOn hs hIcc (hgs.trans hzero.symm), ?_⟩
  rw [le_div_iff₀ hc, mul_comm]
  simpa [hzero] using lowerSlope_abs_le hslope hIcc hT₀_mem

/-- Quantitative 1D implicit function theorem on `[T₀ - δ, T₀ + δ]` under a uniform positive lower
slope bound `c > 0` and center residual `|g T₀| ≤ B < c * δ`. -/
theorem implicitRootIcc_mem_Ioo_of_lowerSlope {g : ℝ → ℝ} {T₀ δ c B : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hcont : ContinuousOn g (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hslope : ∀ t₁ ∈ Set.Icc (T₀ - δ) (T₀ + δ), ∀ t₂ ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      t₁ ≤ t₂ → c * (t₂ - t₁) ≤ g t₂ - g t₁)
    (hT₀ : |g T₀| ≤ B) (hB : B < c * δ) :
    implicitRootIcc g T₀ δ ∈ Set.Ioo (T₀ - δ) (T₀ + δ) ∧
      g (implicitRootIcc g T₀ δ) = 0 ∧
      (∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), g t = 0 → t = implicitRootIcc g T₀ δ) ∧
      |implicitRootIcc g T₀ δ - T₀| ≤ |g T₀| / c := by
  obtain ⟨hIcc, hzero, huniq, hloc⟩ :=
    implicitRootIcc_mem_Icc_of_lowerSlope hδ.le hc hcont hslope (hT₀.trans hB.le)
  have hlt_rad : |implicitRootIcc g T₀ δ - T₀| < δ :=
    hloc.trans_lt ((div_lt_iff₀ hc).mpr (by linarith))
  have habs := abs_lt.mp hlt_rad
  exact ⟨⟨by linarith, by linarith⟩, hzero, huniq, hloc⟩

/-- Affine-approximation error estimate for `implicitRootIcc`: if `g` is approximated at its root
by an affine model `c₀ * (t - T₀) + b` (`c₀ > 0`) with error `≤ E`, then the root lies within
`E / c₀` of `T₀ - b / c₀`. -/
theorem abs_implicitRootIcc_sub_affine_le {g : ℝ → ℝ} {T₀ δ c₀ b E : ℝ} (hc₀ : 0 < c₀)
    (hzero : g (implicitRootIcc g T₀ δ) = 0)
    (haff : |g (implicitRootIcc g T₀ δ) - (c₀ * (implicitRootIcc g T₀ δ - T₀) + b)| ≤ E) :
    |implicitRootIcc g T₀ δ - (T₀ - b / c₀)| ≤ E / c₀ := by
  rw [le_div_iff₀ hc₀]
  have hmul : |implicitRootIcc g T₀ δ - (T₀ - b / c₀)| * c₀ =
      |(implicitRootIcc g T₀ δ - (T₀ - b / c₀)) * c₀| := by rw [abs_mul, abs_of_pos hc₀]
  have hid : (implicitRootIcc g T₀ δ - (T₀ - b / c₀)) * c₀ =
      -(g (implicitRootIcc g T₀ δ) - (c₀ * (implicitRootIcc g T₀ δ - T₀) + b)) := by
    rw [hzero]; field_simp [hc₀.ne']; ring
  rw [hmul, hid, abs_neg]
  exact haff

/-- Affine-approximation error estimate on a local radius `|t - T₀| ≤ r` around `T₀`. -/
theorem abs_implicitRootIcc_sub_affine_on_ball_le {g : ℝ → ℝ} {T₀ δ c c₀ b r E : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hcont : ContinuousOn g (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hslope : ∀ t₁ ∈ Set.Icc (T₀ - δ) (T₀ + δ), ∀ t₂ ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      t₁ ≤ t₂ → c * (t₂ - t₁) ≤ g t₂ - g t₁)
    (hT₀ : |g T₀| ≤ c * δ) (hr : |g T₀| / c ≤ r)
    (haff : ∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), |t - T₀| ≤ r →
      |g t - (c₀ * (t - T₀) + b)| ≤ E) :
    |implicitRootIcc g T₀ δ - (T₀ - b / c₀)| ≤ E / c₀ := by
  obtain ⟨hIcc, hzero, _, hloc⟩ := implicitRootIcc_mem_Icc_of_lowerSlope hδ hc hcont hslope hT₀
  exact abs_implicitRootIcc_sub_affine_le hc₀ hzero (haff _ hIcc (hloc.trans hr))

/-- Stability of `implicitRootIcc` under perturbations of `g`. -/
theorem abs_implicitRootIcc_sub_implicitRootIcc_le {g₁ g₂ : ℝ → ℝ} {T₀ δ c : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c)
    (hcont₁ : ContinuousOn g₁ (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hslope₁ : ∀ t₁ ∈ Set.Icc (T₀ - δ) (T₀ + δ), ∀ t₂ ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      t₁ ≤ t₂ → c * (t₂ - t₁) ≤ g₁ t₂ - g₁ t₁)
    (hT₀₁ : |g₁ T₀| ≤ c * δ)
    (hcont₂ : ContinuousOn g₂ (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hslope₂ : ∀ t₁ ∈ Set.Icc (T₀ - δ) (T₀ + δ), ∀ t₂ ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      t₁ ≤ t₂ → c * (t₂ - t₁) ≤ g₂ t₂ - g₂ t₁)
    (hT₀₂ : |g₂ T₀| ≤ c * δ) :
    |implicitRootIcc g₁ T₀ δ - implicitRootIcc g₂ T₀ δ| ≤
      |g₁ (implicitRootIcc g₂ T₀ δ) - g₂ (implicitRootIcc g₂ T₀ δ)| / c := by
  obtain ⟨hIcc₁, hzero₁, _, _⟩ := implicitRootIcc_mem_Icc_of_lowerSlope hδ hc hcont₁ hslope₁ hT₀₁
  obtain ⟨hIcc₂, hzero₂, _, _⟩ := implicitRootIcc_mem_Icc_of_lowerSlope hδ hc hcont₂ hslope₂ hT₀₂
  rw [le_div_iff₀ hc, mul_comm]
  have habs := lowerSlope_abs_le hslope₁ hIcc₁ hIcc₂
  rw [hzero₁, zero_sub, abs_neg] at habs
  simpa [hzero₂] using habs

/-- Parameterized 1D minimum-time IFT with location, affine-approximation, and parameter-Lipschitz
estimates on `[T₀ - δ, T₀ + δ]`. -/
theorem implicitRoot_param_lipschitz {f : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {T₀ δ c B E K_lip : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hcont : ∀ p : ℝ, ContinuousOn (f p) (Set.Icc (T₀ - δ) (T₀ + δ)))
    (hslope : ∀ p : ℝ, ∀ t₁ ∈ Set.Icc (T₀ - δ) (T₀ + δ), ∀ t₂ ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      t₁ ≤ t₂ → c * (t₂ - t₁) ≤ f p t₂ - f p t₁)
    (hT₀ : ∀ p : ℝ, |f p T₀| ≤ B) (hB : B < c * δ)
    (haff : ∀ p : ℝ, ∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), |f p t - (c * (t - T₀) + b p)| ≤ E)
    (hlip : ∀ p₁ p₂ : ℝ, ∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ),
      |f p₁ t - f p₂ t| ≤ K_lip * |p₁ - p₂|) :
    let t_star := fun p ↦ implicitRootIcc (f p) T₀ δ
    (∀ p : ℝ, t_star p ∈ Set.Ioo (T₀ - δ) (T₀ + δ) ∧ f p (t_star p) = 0 ∧
      (∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), f p t = 0 → t = t_star p) ∧
      |t_star p - T₀| ≤ |f p T₀| / c ∧
      |t_star p - (T₀ - b p / c)| ≤ E / c) ∧
    (∀ p₁ p₂ : ℝ, |t_star p₁ - t_star p₂| ≤ (K_lip / c) * |p₁ - p₂|) ∧
    Continuous t_star := by
  intro t_star
  have hmain : ∀ p : ℝ, t_star p ∈ Set.Ioo (T₀ - δ) (T₀ + δ) ∧ f p (t_star p) = 0 ∧
      (∀ t ∈ Set.Icc (T₀ - δ) (T₀ + δ), f p t = 0 → t = t_star p) ∧
      |t_star p - T₀| ≤ |f p T₀| / c ∧ |t_star p - (T₀ - b p / c)| ≤ E / c := fun p ↦ by
    obtain ⟨hIoo, hzero, huniq, hloc⟩ :=
      implicitRootIcc_mem_Ioo_of_lowerSlope hδ hc (hcont p) (hslope p) (hT₀ p) hB
    exact ⟨hIoo, hzero, huniq, hloc,
      abs_implicitRootIcc_sub_affine_le hc hzero (haff p _ (Set.Ioo_subset_Icc_self hIoo))⟩
  have hparam_lip : ∀ p₁ p₂ : ℝ, |t_star p₁ - t_star p₂| ≤ (K_lip / c) * |p₁ - p₂| := by
    intro p₁ p₂
    have hstep := abs_implicitRootIcc_sub_implicitRootIcc_le hδ.le hc
      (hcont p₁) (hslope p₁) ((hT₀ p₁).trans hB.le) (hcont p₂) (hslope p₂) ((hT₀ p₂).trans hB.le)
    have hfp := hlip p₁ p₂ (t_star p₂) (Set.Ioo_subset_Icc_self (hmain p₂).1)
    exact hstep.trans ((div_le_iff₀ hc).mpr
      (by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hc.ne']; exact hfp))
  refine ⟨hmain, hparam_lip, continuous_iff_continuousAt.mpr fun p₀ ↦ ?_⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hK0 : 0 ≤ K_lip / c := by
    have h := hparam_lip 1 0; norm_num at h; linarith [abs_nonneg (t_star 1 - t_star 0)]
  refine ⟨ε / (K_lip / c + 1), div_pos hε (by linarith), fun p hp ↦ ?_⟩
  rw [Real.dist_eq] at hp ⊢
  calc |t_star p - t_star p₀| ≤ (K_lip / c) * |p - p₀| := hparam_lip p p₀
    _ ≤ (K_lip / c + 1) * |p - p₀| := by nlinarith [abs_nonneg (p - p₀)]
    _ < (K_lip / c + 1) * (ε / (K_lip / c + 1)) := mul_lt_mul_of_pos_left hp (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-! ### Engine 1: Exact 4-Root Theorem for Perturbed `-A sin(4θ)` on `[0, π)` -/

/-- Canonical `m`-th root (`m ∈ Fin 4`) of a perturbed `-A sin(4θ)` function inside
`[m * π / 4 - π / 12, m * π / 4 + π / 12] ⊆ [-π / 8, 7 * π / 8)`. -/
@[expose] def perturbedSinFourRoot (M : ℝ → ℝ) (m : Fin 4) : ℝ :=
  implicitRootIcc (fun θ ↦ -((-1 : ℝ) ^ (m : ℕ)) * M θ)
    ((m : ℝ) * Real.pi / 4) (Real.pi / 12)

/-- Unfolding equation for `perturbedSinFourRoot`. -/
theorem perturbedSinFourRoot_def (M : ℝ → ℝ) (m : Fin 4) :
    perturbedSinFourRoot M m =
      implicitRootIcc (fun θ ↦ -((-1 : ℝ) ^ (m : ℕ)) * M θ)
        ((m : ℝ) * Real.pi / 4) (Real.pi / 12) := rfl

/-- Wraps an angle from `[-π / 8, 7 * π / 8)` into `[0, π)` by adding `π` on `[-π / 8, 0)`. -/
@[expose] def wrapAngleZeroPi (θ : ℝ) : ℝ :=
  if θ < 0 then θ + Real.pi else θ

/-- Unfolding equation for `wrapAngleZeroPi`. -/
theorem wrapAngleZeroPi_def (θ : ℝ) :
    wrapAngleZeroPi θ = if θ < 0 then θ + Real.pi else θ := rfl

/-- Canonical 4-tuple of roots in `[0, π)` obtained by wrapping `perturbedSinFourRoot` modulo
`π`. -/
@[expose] def perturbedSinFourRootIco (M : ℝ → ℝ) (m : Fin 4) : ℝ :=
  wrapAngleZeroPi (perturbedSinFourRoot M m)

/-- Unfolding equation for `perturbedSinFourRootIco`. -/
theorem perturbedSinFourRootIco_def (M : ℝ → ℝ) (m : Fin 4) :
    perturbedSinFourRootIco M m = wrapAngleZeroPi (perturbedSinFourRoot M m) := rfl

private lemma sign_sin_four_shift (m : ℕ) (θ : ℝ) :
    -((-1 : ℝ) ^ m) * (-Real.sin (4 * θ)) =
      Real.sin (4 * (θ - (m : ℝ) * Real.pi / 4)) := by
  have harg : 4 * θ = 4 * (θ - (m : ℝ) * Real.pi / 4) + (m : ℕ) * Real.pi := by ring
  have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [harg, Real.sin_add_nat_mul_pi, neg_mul_neg, ← mul_assoc, hsq, one_mul]

private lemma perturbedSin_box_root {M : ℝ → ℝ} {A B L : ℝ}
    (hcont : Continuous M) (hA : 0 < A) (hBA : B ≤ A / 4) (hLA : L ≤ A)
    (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|)
    (m : Fin 4) :
    perturbedSinFourRoot M m ∈
        Set.Ioo ((m : ℝ) * Real.pi / 4 - Real.pi / 12) ((m : ℝ) * Real.pi / 4 + Real.pi / 12) ∧
      M (perturbedSinFourRoot M m) = 0 ∧
      (∀ θ ∈ Set.Icc ((m : ℝ) * Real.pi / 4 - Real.pi / 12)
        ((m : ℝ) * Real.pi / 4 + Real.pi / 12), M θ = 0 → θ = perturbedSinFourRoot M m) ∧
      |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| ≤ B / (2 * A) ∧
      |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| < Real.pi / 24 := by
  let c_m : ℝ := (m : ℝ) * Real.pi / 4
  let σ : ℝ := -((-1 : ℝ) ^ (m : ℕ))
  have hσ_abs : |σ| = 1 := by simp [σ]
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hσ_abs; norm_num at hσ_abs
  let g : ℝ → ℝ := fun θ ↦ σ * M θ
  have hg_slope : ∀ θ₁ ∈ Set.Icc (c_m - Real.pi / 12) (c_m + Real.pi / 12),
      ∀ θ₂ ∈ Set.Icc (c_m - Real.pi / 12) (c_m + Real.pi / 12),
      θ₁ ≤ θ₂ → A * (θ₂ - θ₁) ≤ g θ₂ - g θ₁ := by
    intro θ₁ hθ₁ θ₂ hθ₂ hle
    have hd₁ : |4 * (θ₁ - c_m)| ≤ Real.pi / 3 :=
      abs_le.mpr ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
    have hd₂ : |4 * (θ₂ - c_m)| ≤ Real.pi / 3 :=
      abs_le.mpr ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
    have hsin : 2 * (θ₂ - θ₁) ≤ Real.sin (4 * (θ₂ - c_m)) - Real.sin (4 * (θ₁ - c_m)) := by
      linarith [sin_sub_sin_ge_half hd₁ hd₂ (by linarith)]
    have hid : (g θ₂ - g θ₁) - A * (Real.sin (4 * (θ₂ - c_m)) - Real.sin (4 * (θ₁ - c_m))) =
        σ * ((M θ₂ - M θ₁) - (-A * (Real.sin (4 * θ₂) - Real.sin (4 * θ₁)))) := by
      have hs1 := sign_sin_four_shift (m : ℕ) θ₁
      have hs2 := sign_sin_four_shift (m : ℕ) θ₂
      dsimp only [g, σ, c_m]
      rw [← hs1, ← hs2]; ring
    have hrem : |(g θ₂ - g θ₁) - A * (Real.sin (4 * (θ₂ - c_m)) - Real.sin (4 * (θ₁ - c_m)))| ≤
        A * (θ₂ - θ₁) := by
      rw [hid, abs_mul, hσ_abs, one_mul]
      exact (hlip θ₂ θ₁).trans (by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                                   exact mul_le_mul_of_nonneg_right hLA (sub_nonneg.mpr hle))
    nlinarith [(abs_le.mp hrem).1]
  have hg_center : |g c_m| ≤ B := by
    have h0 := hpt c_m
    have hsin0 : Real.sin (4 * c_m) = 0 := by
      rw [show 4 * c_m = 0 + (m : ℕ) * Real.pi by dsimp [c_m]; ring,
        Real.sin_add_nat_mul_pi, Real.sin_zero, mul_zero]
    rw [hsin0, mul_zero, sub_zero] at h0
    simpa [g, abs_mul, hσ_abs] using h0
  obtain ⟨hIoo, hg_zero, hg_uniq, _⟩ := implicitRootIcc_mem_Ioo_of_lowerSlope (g := g)
    (by positivity) hA (hcont.const_mul σ).continuousOn hg_slope hg_center
    (by nlinarith [Real.pi_gt_three])
  change perturbedSinFourRoot M m ∈ Set.Ioo (c_m - Real.pi / 12) (c_m + Real.pi / 12) at hIoo
  have hr_zero : M (perturbedSinFourRoot M m) = 0 := (mul_eq_zero.mp hg_zero).resolve_left hσ_ne
  have hr_est : |perturbedSinFourRoot M m - c_m| ≤ B / (2 * A) := by
    have hd : |4 * (perturbedSinFourRoot M m - c_m)| ≤ Real.pi / 3 :=
      abs_le.mpr ⟨by linarith [hIoo.1], by linarith [hIoo.2]⟩
    have hsin_lb : 2 * |perturbedSinFourRoot M m - c_m| ≤
        |Real.sin (4 * perturbedSinFourRoot M m)| := by
      rw [show 4 * perturbedSinFourRoot M m =
          4 * (perturbedSinFourRoot M m - c_m) + (m : ℕ) * Real.pi by dsimp [c_m]; ring,
        Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have habs4 : |4 * (perturbedSinFourRoot M m - c_m)| =
          4 * |perturbedSinFourRoot M m - c_m| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_sin_ge_half_abs hd]
    have hpt_r := hpt (perturbedSinFourRoot M m)
    rw [hr_zero, zero_sub, abs_neg, abs_mul, abs_neg, abs_of_pos hA] at hpt_r
    rw [le_div_iff₀ (by positivity : 0 < 2 * A)]; nlinarith
  have hr_lt24 : |perturbedSinFourRoot M m - c_m| < Real.pi / 24 := by
    have h1 : B / (2 * A) ≤ 1 / 8 := (div_le_iff₀ (by positivity : 0 < 2 * A)).mpr (by linarith)
    linarith [Real.pi_gt_three]
  exact ⟨hIoo, hr_zero, fun θ hθ hMθ ↦ hg_uniq θ hθ (mul_eq_zero_of_right σ hMθ), hr_est, hr_lt24⟩

private lemma perturbedSin_nonzero_outside_boxes {M : ℝ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hBA : B ≤ A / 4) (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi / 8) (7 * Real.pi / 8))
    (hnot : ∀ m : Fin 4, θ ∉ Set.Icc ((m : ℝ) * Real.pi / 4 - Real.pi / 12)
      ((m : ℝ) * Real.pi / 4 + Real.pi / 12)) : M θ ≠ 0 := by
  have hex_k : ∃ k : ℤ, 4 * θ - (k : ℝ) * Real.pi ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3) := by
    have h0 := hnot 0; have h1 := hnot 1; have h2 := hnot 2; have h3 := hnot 3
    simp only [Set.mem_Icc, not_and_or, not_le, Fin.val_zero, CharP.cast_eq_zero, zero_mul,
      zero_div, Fin.val_one, Nat.cast_one, one_mul, Fin.val_two, Nat.cast_ofNat] at h0 h1 h2 h3
    rw [show ((3 : Fin 4) : ℝ) = 3 by norm_num] at h3
    rcases lt_or_ge θ (0 - Real.pi / 12) with hlt0 | hge0
    · refine ⟨-1, ?_, ?_⟩ <;> push_cast <;> linarith [hθ.1, Real.pi_pos]
    · have hgt0 : 0 + Real.pi / 12 < θ := h0.resolve_left (not_lt.mpr hge0)
      rcases lt_or_ge θ (Real.pi / 4 - Real.pi / 12) with hlt1 | hge1
      · refine ⟨0, ?_, ?_⟩ <;> push_cast <;> linarith
      · have hgt1 : Real.pi / 4 + Real.pi / 12 < θ := h1.resolve_left (not_lt.mpr hge1)
        rcases lt_or_ge θ (2 * Real.pi / 4 - Real.pi / 12) with hlt2 | hge2
        · refine ⟨1, ?_, ?_⟩ <;> push_cast <;> linarith
        · have hgt2 : 2 * Real.pi / 4 + Real.pi / 12 < θ := h2.resolve_left (not_lt.mpr hge2)
          rcases lt_or_ge θ (3 * Real.pi / 4 - Real.pi / 12) with hlt3 | hge3
          · refine ⟨2, ?_, ?_⟩ <;> push_cast <;> linarith
          · have hgt3 : 3 * Real.pi / 4 + Real.pi / 12 < θ := h3.resolve_left (not_lt.mpr hge3)
            refine ⟨3, ?_, ?_⟩ <;> push_cast <;> linarith [hθ.2]
  obtain ⟨k, hk⟩ := hex_k
  have hsin_gt : 1 / 2 < |Real.sin (4 * θ)| := by
    rw [show 4 * θ = (4 * θ - (k : ℝ) * Real.pi) + k * Real.pi by ring, Real.sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    exact (sin_gt_half_of_mem_Icc_third_two_thirds hk).trans_le (le_abs_self _)
  intro hzero
  have hpt_θ := hpt θ
  rw [hzero, zero_sub, abs_neg, abs_mul, abs_neg, abs_of_pos hA] at hpt_θ
  nlinarith

/-- Complete root characterization of `M` on the shifted period `[-π / 8, 7 * π / 8)`. -/
theorem perturbedSinFourRoot_spec {M : ℝ → ℝ} {A B L : ℝ}
    (hcont : Continuous M) (hA : 0 < A) (hBA : B ≤ A / 4) (hLA : L ≤ A)
    (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|) :
    StrictMono (perturbedSinFourRoot M) ∧
      (∀ m : Fin 4, M (perturbedSinFourRoot M m) = 0 ∧
        |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| ≤ B / (2 * A) ∧
        |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| < Real.pi / 24 ∧
        |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| < Real.pi / 12) ∧
      {θ : ℝ | θ ∈ Set.Ico (-Real.pi / 8) (7 * Real.pi / 8) ∧ M θ = 0} =
        Set.range (perturbedSinFourRoot M) := by
  have hbox := fun m ↦ perturbedSin_box_root hcont hA hBA hLA hpt hlip m
  have hmono : StrictMono (perturbedSinFourRoot M) := fun m₁ m₂ hlt ↦ by
    have hm_le : ((m₁ : ℕ) : ℝ) + 1 ≤ ((m₂ : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hgap : (m₁ : ℝ) * Real.pi / 4 + Real.pi / 12 <
        (m₂ : ℝ) * Real.pi / 4 - Real.pi / 12 := by nlinarith [Real.pi_pos]
    linarith [(hbox m₁).1.2, (hbox m₂).1.1]
  refine ⟨hmono, fun m ↦ ⟨(hbox m).2.1, (hbox m).2.2.2.1, (hbox m).2.2.2.2,
    (hbox m).2.2.2.2.trans (by linarith [Real.pi_pos])⟩, ?_⟩
  ext θ
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hIco, hMθ⟩
    by_contra hno
    push Not at hno
    exact perturbedSin_nonzero_outside_boxes hA hBA hpt hIco
      (fun m hm ↦ hno m ((hbox m).2.2.1 θ hm hMθ).symm) hMθ
  · rintro ⟨m, rfl⟩
    obtain ⟨hIoo, hz, _, _, _⟩ := hbox m
    have hm_le : ((m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_sub_one_of_lt m.isLt
    have hm_ge : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨⟨by nlinarith [hIoo.1, Real.pi_pos], by nlinarith [hIoo.2, Real.pi_pos]⟩, hz⟩

private def shiftZeroEquiv {M : ℝ → ℝ} (hper : ∀ θ : ℝ, M (θ + Real.pi) = M θ) :
    {θ : ℝ | θ ∈ Set.Ico (-Real.pi / 8) (7 * Real.pi / 8) ∧ M θ = 0} ≃
      {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧ M θ = 0} where
  toFun x := ⟨wrapAngleZeroPi x.1, by
    have hx := x.2
    dsimp only [wrapAngleZeroPi]
    split_ifs with hlt
    · exact ⟨⟨by linarith [hx.1.1], by linarith⟩, (hper x.1).trans hx.2⟩
    · exact ⟨⟨by linarith, by linarith [hx.1.2, Real.pi_pos]⟩, hx.2⟩⟩
  invFun y := ⟨if 7 * Real.pi / 8 ≤ y.1 then y.1 - Real.pi else y.1, by
    have hy := y.2
    split_ifs with hge
    · have hp := hper (y.1 - Real.pi); rw [sub_add_cancel] at hp
      exact ⟨⟨by linarith, by linarith [hy.1.2]⟩, hp.symm.trans hy.2⟩
    · exact ⟨⟨by linarith [hy.1.1, Real.pi_pos], by linarith⟩, hy.2⟩⟩
  left_inv x := by
    ext; dsimp only [wrapAngleZeroPi]
    split_ifs <;> linarith [x.2.1.1, x.2.1.2]
  right_inv y := by
    ext; dsimp only [wrapAngleZeroPi]
    split_ifs <;> linarith [y.2.1.1, y.2.1.2]

/-- Unconditional 4-root cardinality theorem on `[0, π)`. -/
theorem natCard_roots_Ico_zero_pi_eq_four {M : ℝ → ℝ} {A B L : ℝ}
    (hcont : Continuous M) (hper : ∀ θ : ℝ, M (θ + Real.pi) = M θ)
    (hA : 0 < A) (hBA : B ≤ A / 4) (hLA : L ≤ A)
    (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|) :
    Nat.card {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧ M θ = 0} = 4 := by
  obtain ⟨hmono, _, hrange⟩ := perturbedSinFourRoot_spec hcont hA hBA hLA hpt hlip
  exact (Nat.card_congr (shiftZeroEquiv hper).symm).trans
    (natCard_eq_of_eq_range_fin hmono.injective hrange)

/-- Unconditional wrapped 4-root parameterization in `[0, π)` with modulo-`π` box estimates. -/
theorem perturbedSinFourRootIco_spec {M : ℝ → ℝ} {A B L : ℝ}
    (hcont : Continuous M) (hper : ∀ θ : ℝ, M (θ + Real.pi) = M θ)
    (hA : 0 < A) (hBA : B ≤ A / 4) (hLA : L ≤ A)
    (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|) :
    Function.Injective (perturbedSinFourRootIco M) ∧
      (∀ m : Fin 4, perturbedSinFourRootIco M m ∈ Set.Ico 0 Real.pi ∧
        M (perturbedSinFourRootIco M m) = 0 ∧
        ∃ k : ℤ,
          |perturbedSinFourRootIco M m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| ≤
            B / (2 * A) ∧
          |perturbedSinFourRootIco M m - ((m : ℝ) * Real.pi / 4 + (k : ℝ) * Real.pi)| <
            Real.pi / 24) ∧
      {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧ M θ = 0} = Set.range (perturbedSinFourRootIco M) := by
  obtain ⟨hmono, hprops, hrange⟩ := perturbedSinFourRoot_spec hcont hA hBA hLA hpt hlip
  have hmem_shift : ∀ m : Fin 4,
      perturbedSinFourRoot M m ∈ Set.Ico (-Real.pi / 8) (7 * Real.pi / 8) ∧
      M (perturbedSinFourRoot M m) = 0 := fun m ↦ by
    have hmem : perturbedSinFourRoot M m ∈ Set.range (perturbedSinFourRoot M) := ⟨m, rfl⟩
    rwa [← hrange] at hmem
  have hinj : Function.Injective (perturbedSinFourRootIco M) := fun m₁ m₂ heq ↦ by
    have hsub : shiftZeroEquiv hper ⟨perturbedSinFourRoot M m₁, hmem_shift m₁⟩ =
        shiftZeroEquiv hper ⟨perturbedSinFourRoot M m₂, hmem_shift m₂⟩ := Subtype.ext heq
    exact hmono.injective (congrArg Subtype.val ((shiftZeroEquiv hper).injective hsub))
  refine ⟨hinj, fun m ↦ ?_, ?_⟩
  · have hy := (shiftZeroEquiv hper ⟨perturbedSinFourRoot M m, hmem_shift m⟩).2
    refine ⟨hy.1, hy.2, ?_⟩
    dsimp only [perturbedSinFourRootIco, wrapAngleZeroPi]
    split_ifs
    · refine ⟨1, ?_, ?_⟩
      · convert (hprops m).2.1 using 2; push_cast; ring
      · convert (hprops m).2.2.1 using 2; push_cast; ring
    · refine ⟨0, ?_, ?_⟩
      · convert (hprops m).2.1 using 2; push_cast; ring
      · convert (hprops m).2.2.1 using 2; push_cast; ring
  · ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun hθ ↦ ?_, ?_⟩
    · obtain ⟨⟨x, hx⟩, hxeq⟩ := (shiftZeroEquiv hper).surjective ⟨θ, hθ⟩
      rw [hrange] at hx; obtain ⟨m, rfl⟩ := hx
      exact ⟨m, congrArg Subtype.val hxeq⟩
    · rintro ⟨m, rfl⟩
      exact (shiftZeroEquiv hper ⟨perturbedSinFourRoot M m, hmem_shift m⟩).2

/-- Sharp ordered 4-root theorem on `(0, π)` when `0 < M 0`. -/
theorem perturbedSinFourRoot_pos_zero_spec {M : ℝ → ℝ} {A B L : ℝ}
    (hcont : Continuous M) (hper : ∀ θ : ℝ, M (θ + Real.pi) = M θ)
    (hA : 0 < A) (hBA : B ≤ A / 4) (hLA : L ≤ A)
    (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|)
    (hM0 : 0 < M 0) :
    0 < perturbedSinFourRoot M 0 ∧
      StrictMono (perturbedSinFourRoot M) ∧
      perturbedSinFourRoot M 3 < Real.pi ∧
      (∀ m : Fin 4, M (perturbedSinFourRoot M m) = 0 ∧
        |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| ≤ B / (2 * A) ∧
        |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| < Real.pi / 24 ∧
        |perturbedSinFourRoot M m - (m : ℝ) * Real.pi / 4| < Real.pi / 12) ∧
      {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧ M θ = 0} = Set.range (perturbedSinFourRoot M) := by
  obtain ⟨hmono, hprops, _⟩ := perturbedSinFourRoot_spec hcont hA hBA hLA hpt hlip
  have hpos0 : 0 < perturbedSinFourRoot M 0 := by
    by_contra hle
    push Not at hle
    let r₀ := perturbedSinFourRoot M 0
    have hr0_zero : M r₀ = 0 := (hprops 0).1
    have hr0_abs : |r₀| < Real.pi / 12 := by
      have h := (hprops 0).2.2.2; simpa [r₀] using h
    have hd0 : |(0 : ℝ)| ≤ Real.pi / 3 := by rw [abs_zero]; positivity
    have hdr : |4 * r₀| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hsin : -2 * r₀ ≤ -Real.sin (4 * r₀) := by
      have h := sin_sub_sin_ge_half hdr hd0 (by linarith)
      rw [Real.sin_zero] at h; linarith
    have hA_sin : 2 * A * (-r₀) ≤ -A * Real.sin (4 * r₀) := by
      have h := mul_le_mul_of_nonneg_left hsin hA.le; linarith
    have hlip0 := hlip 0 r₀
    have hsin40 : Real.sin (4 * (0 : ℝ)) = 0 := by norm_num
    have hlhs : (M 0 - M r₀) - (-A * (Real.sin (4 * (0 : ℝ)) - Real.sin (4 * r₀))) =
        M 0 - A * Real.sin (4 * r₀) := by rw [hr0_zero, hsin40]; ring
    have hrhs : |0 - r₀| = -r₀ := by
      rw [zero_sub, abs_neg, abs_of_nonpos hle]
    rw [hlhs, hrhs] at hlip0
    have hrem : M 0 - A * Real.sin (4 * r₀) ≤ L * (-r₀) := (le_abs_self _).trans hlip0
    have hL_le : L * (-r₀) ≤ A * (-r₀) :=
      mul_le_mul_of_nonneg_right hLA (by linarith)
    have hA_nonneg : 0 ≤ A * (-r₀) := mul_nonneg hA.le (by linarith)
    linarith
  have hlt3 : perturbedSinFourRoot M 3 < Real.pi := by
    have h3 := (abs_lt.mp (hprops 3).2.2.2).2
    rw [show ((3 : Fin 4) : ℝ) = 3 by norm_num] at h3
    linarith [Real.pi_pos]
  have heq_ico : perturbedSinFourRootIco M = perturbedSinFourRoot M := by
    ext m; dsimp only [perturbedSinFourRootIco, wrapAngleZeroPi]
    have hm_pos : 0 < perturbedSinFourRoot M m := by
      rcases eq_or_lt_of_le (Fin.zero_le m) with rfl | hlt
      · exact hpos0
      · exact hpos0.trans (hmono hlt)
    split_ifs <;> linarith
  obtain ⟨_, _, hrange_ico⟩ := perturbedSinFourRootIco_spec hcont hper hA hBA hLA hpt hlip
  rw [heq_ico] at hrange_ico
  exact ⟨hpos0, hmono, hlt3, hprops, hrange_ico⟩

/-- Existential packaging of the ordered 4-root theorem on `[0, π)` under `0 < M 0`. -/
theorem exists_four_roots_Ico_zero_pi_of_pos_zero {M : ℝ → ℝ} {A B L : ℝ}
    (hcont : Continuous M) (hper : ∀ θ : ℝ, M (θ + Real.pi) = M θ)
    (hA : 0 < A) (hBA : B ≤ A / 4) (hLA : L ≤ A)
    (hpt : ∀ θ : ℝ, |M θ - (-A * Real.sin (4 * θ))| ≤ B)
    (hlip : ∀ θ₁ θ₂ : ℝ,
      |(M θ₁ - M θ₂) - (-A * (Real.sin (4 * θ₁) - Real.sin (4 * θ₂)))| ≤ L * |θ₁ - θ₂|)
    (hM0 : 0 < M 0) :
    ∃ θ_root : Fin 4 → ℝ,
      0 < θ_root 0 ∧ StrictMono θ_root ∧ θ_root 3 < Real.pi ∧
      (∀ m : Fin 4, M (θ_root m) = 0 ∧
        |θ_root m - (m : ℝ) * Real.pi / 4| ≤ B / (2 * A) ∧
        |θ_root m - (m : ℝ) * Real.pi / 4| < Real.pi / 12) ∧
      {θ : ℝ | θ ∈ Set.Ico 0 Real.pi ∧ M θ = 0} = Set.range θ_root := by
  obtain ⟨h0, hmono, h3, hprops, hrange⟩ :=
    perturbedSinFourRoot_pos_zero_spec hcont hper hA hBA hLA hpt hlip hM0
  exact ⟨perturbedSinFourRoot M, h0, hmono, h3,
    fun m ↦ ⟨(hprops m).1, (hprops m).2.1, (hprops m).2.2.2⟩, hrange⟩

/-! ### Engine 2: Symmetry Classification via Involutions on Four Root Boxes -/

/-- Canonical $x$-axis reflection angle map on `[0, π)`, fixing `0` and sending `θ ∈ (0, π)` to
`π - θ`. -/
@[expose] def reflAngleX (θ : ℝ) : ℝ :=
  if θ = 0 then 0 else Real.pi - θ

/-- Unfolding equation for `reflAngleX`. -/
theorem reflAngleX_def (θ : ℝ) :
    reflAngleX θ = if θ = 0 then 0 else Real.pi - θ := rfl

/-- `reflAngleX` maps `[0, π)` into itself and is an involution on `[0, π)`. -/
theorem reflAngleX_mem_Ico_and_involutive {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) :
    reflAngleX θ ∈ Set.Ico 0 Real.pi ∧ reflAngleX (reflAngleX θ) = θ := by
  dsimp only [reflAngleX]
  split_ifs with h0 h1 h2
  · exact ⟨⟨le_rfl, Real.pi_pos⟩, h0.symm⟩
  · exact absurd rfl h1
  · linarith [hθ.2]
  · have hgt : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
    exact ⟨⟨by linarith [hθ.2], by linarith⟩, by ring⟩

private lemma fin_four_sum_mod_four {θ : Fin 4 → ℝ} {ι : Fin 4 → Fin 4} {δ₁ δ₂ : ℝ} (s : ℤ)
    (hθ : ∀ m : Fin 4, ∃ j : ℤ, |θ m - ((m : ℝ) * Real.pi / 4 + (j : ℝ) * Real.pi)| ≤ δ₁)
    (hbound : 2 * δ₁ + δ₂ ≤ Real.pi / 4)
    (hsym : ∀ m : Fin 4,
      ∃ k : ℤ, |(θ (ι m) + θ m - (s : ℝ) * (Real.pi / 4)) - (k : ℝ) * Real.pi| < δ₂)
    (m : Fin 4) :
    ∃ K : ℤ, ((ι m : ℕ) : ℤ) + ((m : ℕ) : ℤ) = s + 4 * K := by
  obtain ⟨jm, hjm⟩ := hθ m
  obtain ⟨jr, hjr⟩ := hθ (ι m)
  obtain ⟨k, hk⟩ := hsym m
  refine ⟨k - jr - jm, ?_⟩
  set N : ℤ := ((ι m : ℕ) : ℤ) + ((m : ℕ) : ℤ) - s - 4 * (k - jr - jm)
  suffices hN : N = 0 by omega
  have hpi4 : 0 < Real.pi / 4 := by positivity
  have hid : (N : ℝ) * (Real.pi / 4) =
      ((θ (ι m) + θ m - (s : ℝ) * (Real.pi / 4)) - (k : ℝ) * Real.pi) -
        (θ (ι m) - ((ι m : ℝ) * Real.pi / 4 + (jr : ℝ) * Real.pi)) -
        (θ m - ((m : ℝ) * Real.pi / 4 + (jm : ℝ) * Real.pi)) := by
    dsimp [N]; push_cast; ring
  have habs_lt : |(N : ℝ) * (Real.pi / 4)| < Real.pi / 4 := by
    rw [hid, abs_lt]
    obtain ⟨hjm1, hjm2⟩ := abs_le.mp hjm
    obtain ⟨hjr1, hjr2⟩ := abs_le.mp hjr
    obtain ⟨hk1, hk2⟩ := abs_lt.mp hk
    exact ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hpi4, mul_lt_iff_lt_one_left hpi4, ← Int.cast_abs] at habs_lt
  have hlt1 : |N| < 1 := by exact_mod_cast habs_lt
  have hge0 : 0 ≤ |N| := abs_nonneg N
  exact abs_eq_zero.mp (by omega)

/-- Modulo-`π` classification of the $x$-axis reflection map on four root boxes (`2δ₁ + δ₂ ≤ π/4`):
`θ (ι m) + θ m ≡ 0 (mod π)` up to `< δ₂` forces `ι 0 = 0`, `ι 2 = 2`, `ι 1 = 3`, `ι 3 = 1`. -/
theorem fin_four_x_refl_classify_mod_pi {θ : Fin 4 → ℝ} {ι : Fin 4 → Fin 4} {δ₁ δ₂ : ℝ}
    (hθ : ∀ m : Fin 4, ∃ j : ℤ, |θ m - ((m : ℝ) * Real.pi / 4 + (j : ℝ) * Real.pi)| ≤ δ₁)
    (hbound : 2 * δ₁ + δ₂ ≤ Real.pi / 4)
    (hx : ∀ m : Fin 4, ∃ k : ℤ, |(θ (ι m) + θ m) - (k : ℝ) * Real.pi| < δ₂) :
    ι 0 = 0 ∧ ι 2 = 2 ∧ ι 1 = 3 ∧ ι 3 = 1 := by
  have hmod := fin_four_sum_mod_four 0 hθ hbound (fun m ↦ by simpa using hx m)
  obtain ⟨K0, hK0⟩ := hmod 0; obtain ⟨K2, hK2⟩ := hmod 2
  obtain ⟨K1, hK1⟩ := hmod 1; obtain ⟨K3, hK3⟩ := hmod 3
  have hb0 := (ι 0).isLt; have hb2 := (ι 2).isLt; have hb1 := (ι 1).isLt; have hb3 := (ι 3).isLt
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_two, Fin.val_one, hv3] at hK0 hK2 hK1 hK3
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Classification of the $x$-axis reflection map on four root boxes around `m * π / 4`. -/
theorem fin_four_x_refl_classify {θ : Fin 4 → ℝ} {ι : Fin 4 → Fin 4} {δ₁ δ₂ : ℝ}
    (hθ : ∀ m : Fin 4, |θ m - (m : ℝ) * Real.pi / 4| ≤ δ₁) (hbound : 2 * δ₁ + δ₂ ≤ Real.pi / 4)
    (hx : ∀ m : Fin 4, ∃ k : ℤ, |(θ (ι m) + θ m) - (k : ℝ) * Real.pi| < δ₂) :
    ι 0 = 0 ∧ ι 2 = 2 ∧ ι 1 = 3 ∧ ι 3 = 1 :=
  fin_four_x_refl_classify_mod_pi (fun m ↦ ⟨0, by simpa using hθ m⟩) hbound hx

/-- Modulo-`π` classification of the $y$-axis reflection map on four root boxes (`2δ₁ + δ₂ ≤ π/4`):
`θ (ι m) + θ m ≡ π / 2 (mod π)` up to `< δ₂` forces `ι 0 = 2`, `ι 2 = 0`, `ι 1 = 1`, `ι 3 = 3`. -/
theorem fin_four_y_refl_classify_mod_pi {θ : Fin 4 → ℝ} {ι : Fin 4 → Fin 4} {δ₁ δ₂ : ℝ}
    (hθ : ∀ m : Fin 4, ∃ j : ℤ, |θ m - ((m : ℝ) * Real.pi / 4 + (j : ℝ) * Real.pi)| ≤ δ₁)
    (hbound : 2 * δ₁ + δ₂ ≤ Real.pi / 4)
    (hy : ∀ m : Fin 4, ∃ k : ℤ, |(θ (ι m) + θ m - Real.pi / 2) - (k : ℝ) * Real.pi| < δ₂) :
    ι 0 = 2 ∧ ι 2 = 0 ∧ ι 1 = 1 ∧ ι 3 = 3 := by
  have hmod := fin_four_sum_mod_four 2 hθ hbound (fun m ↦ by
    obtain ⟨k, hk⟩ := hy m
    have heq : (θ (ι m) + θ m - ((2 : ℤ) : ℝ) * (Real.pi / 4)) - (k : ℝ) * Real.pi =
        (θ (ι m) + θ m - Real.pi / 2) - (k : ℝ) * Real.pi := by push_cast; ring
    exact ⟨k, heq ▸ hk⟩)
  obtain ⟨K0, hK0⟩ := hmod 0; obtain ⟨K2, hK2⟩ := hmod 2
  obtain ⟨K1, hK1⟩ := hmod 1; obtain ⟨K3, hK3⟩ := hmod 3
  have hb0 := (ι 0).isLt; have hb2 := (ι 2).isLt; have hb1 := (ι 1).isLt; have hb3 := (ι 3).isLt
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_two, Fin.val_one, hv3] at hK0 hK2 hK1 hK3
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Classification of the $y$-axis reflection map on four root boxes around `m * π / 4`. -/
theorem fin_four_y_refl_classify {θ : Fin 4 → ℝ} {ι : Fin 4 → Fin 4} {δ₁ δ₂ : ℝ}
    (hθ : ∀ m : Fin 4, |θ m - (m : ℝ) * Real.pi / 4| ≤ δ₁) (hbound : 2 * δ₁ + δ₂ ≤ Real.pi / 4)
    (hy : ∀ m : Fin 4, ∃ k : ℤ, |(θ (ι m) + θ m - Real.pi / 2) - (k : ℝ) * Real.pi| < δ₂) :
    ι 0 = 2 ∧ ι 2 = 0 ∧ ι 1 = 1 ∧ ι 3 = 3 :=
  fin_four_y_refl_classify_mod_pi (fun m ↦ ⟨0, by simpa using hθ m⟩) hbound hy

end

end Papers.arxiv_2203_02950
