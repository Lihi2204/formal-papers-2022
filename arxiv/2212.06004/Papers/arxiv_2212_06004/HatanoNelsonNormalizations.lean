module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabet Edvardsson, J Lukas K König,
   Marcus Stålhammar, "Biorthogonal Renormalization", arXiv:2212.06004 (v2),
   https://arxiv.org/abs/2212.06004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06004.HatanoNelson
public import Papers.arxiv_2212_06004.BasisIndependentMetric

/-!
# Hatano–Nelson Normalizations and Gauge Invariance (`arXiv:2212.06004v2`)

Formalization of the three eigenvector normalizations and basis-independent gauge invariance of
the Hatano–Nelson model from Sections 2.2 and 3.1 (Figure 3) of *Biorthogonal Renormalization*
(`arXiv:2212.06004v2`):

* Option 1 (`hnRightUnitR`, `hnRightUnitL`, `hnRightUnitPair`): normalized so `‖R¹_m‖ = 1` and
  `⟪L¹_m, R¹_m⟫_ℂ = 1`.
* Option 2 (`hnLeftUnitL`, `hnLeftUnitR`, `hnLeftUnitPair`): normalized so `‖L²_m‖ = 1` and
  `⟪L²_m, R²_m⟫_ℂ = 1`.
* Option 3 (`hnRandR`, `hnRandL`, `hnRandPair`): normalized so `‖R³_m‖² = t_m` (`0 < t_m`) and
  `⟪L³_m, R³_m⟫_ℂ = 1`.
* `hatanoNelson_basisIndepMetric_invariant`: invariance of `basisIndepMetric` and
  `metricExpectation` across the unnormalized eigenbasis and all three normalizations (Fig. 3),
  together with agreement with Option 1's `biorthogonalExpectation`.
* `hatanoNelson_gamma_zero_metric_eq_one` and `hatanoNelson_gamma_zero_intercept`: Hermitian
  limit `G = 1` at `γ = 0` and expectation value `1` in `e₀ + e₁` (`N ≥ 2`, Figs. 2–3).

## Source correspondence

Cites `main-IOP.tex` (`arXiv:2212.06004v2`):
* `\label{sec:compham}` (L227–229): Option 1–3 definitions and biorthogonal pairs.
* `\label{sec:indepIP}` (L354–361, Fig. 3): `hatanoNelson_basisIndepMetric_invariant`,
  `hatanoNelson_gamma_zero_metric_eq_one`, `hatanoNelson_gamma_zero_intercept`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_06004

open Complex ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

/-! ### Three Normalizations (L227–229) and Fig. 3 Gauge Invariance (L354–361) -/

section NormalizationsAndGaugeInvariance

/-- Option 1 right eigenvectors normalized to `‖R¹_m‖ = 1` (`main-IOP.tex`, line 227). -/
noncomputable def hnRightUnitR (N : ℕ) (γ : ℝ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  ((‖hnRightVec N γ m‖⁻¹ : ℝ) : ℂ) • hnRightVec N γ m

/-- Definitional equation for `hnRightUnitR`. -/
theorem hnRightUnitR_def (N : ℕ) (γ : ℝ) :
    hnRightUnitR N γ = fun m ↦ ((‖hnRightVec N γ m‖⁻¹ : ℝ) : ℂ) • hnRightVec N γ m := by
  funext m; rw [hnRightUnitR]

/-- Pointwise evaluation of `hnRightUnitR`. -/
@[simp, grind =]
theorem hnRightUnitR_apply (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnRightUnitR N γ m = ((‖hnRightVec N γ m‖⁻¹ : ℝ) : ℂ) • hnRightVec N γ m := by
  rw [hnRightUnitR]

/-- Option 1 dual left eigenvectors satisfying `⟪L¹_m, R¹_m⟫_ℂ = 1` (`main-IOP.tex`, line 227).
-/
noncomputable def hnRightUnitL (N : ℕ) (γ : ℝ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  IsBiorthogonalPair.normalizeLeft (hnRightUnitR N γ) (hnLeftVec N γ) m

/-- Definitional equation for `hnRightUnitL`. -/
theorem hnRightUnitL_def (N : ℕ) (γ : ℝ) :
    hnRightUnitL N γ =
      fun m ↦ (⟪hnRightUnitR N γ m, hnLeftVec N γ m⟫_ℂ)⁻¹ • hnLeftVec N γ m := by
  funext m; rw [hnRightUnitL, IsBiorthogonalPair.normalizeLeft_apply]

/-- Pointwise evaluation of `hnRightUnitL`. -/
@[simp, grind =]
theorem hnRightUnitL_apply (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnRightUnitL N γ m = (⟪hnRightUnitR N γ m, hnLeftVec N γ m⟫_ℂ)⁻¹ • hnLeftVec N γ m := by
  rw [hnRightUnitL, IsBiorthogonalPair.normalizeLeft_apply]

/-- Option 1 normalized biorthogonal pair `(R¹, L¹)` with `‖R¹_m‖ = 1` (`main-IOP.tex`, L227).
-/
noncomputable def hnRightUnitPair (N : ℕ) (γ : ℝ) :
    (Fin N → EuclideanSpace ℂ (Fin N)) × (Fin N → EuclideanSpace ℂ (Fin N)) :=
  (hnRightUnitR N γ, hnRightUnitL N γ)

/-- Definitional equation for `hnRightUnitPair`. -/
theorem hnRightUnitPair_def (N : ℕ) (γ : ℝ) :
    hnRightUnitPair N γ = (hnRightUnitR N γ, hnRightUnitL N γ) := by rw [hnRightUnitPair]

/-- Unit-norm property `‖hnRightUnitR N γ m‖ = 1` for Option 1. -/
theorem norm_hnRightUnitR (N : ℕ) (γ : ℝ) (m : Fin N) : ‖hnRightUnitR N γ m‖ = 1 := by
  rw [hnRightUnitR_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnRightVec_ne_zero N γ m))]

private lemma isBiorthogonalPair_hnRightUnit_raw {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsBiorthogonalPair (hnRightUnitR N γ) (hnLeftVec N γ) := by
  have hc : ∀ m : Fin N, ((‖hnRightVec N γ m‖⁻¹ : ℝ) : ℂ) ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hnRightVec_ne_zero N γ m)))
  have hr := (isBiorthogonalPair_hn (N := N) hγ).rescale hc (fun _ ↦ one_ne_zero)
  simpa only [hnRightUnitR_def, one_smul] using hr

/-- Normalized biorthogonality `IsBiorthogonal ℂ (hnRightUnitL N γ) (hnRightUnitR N γ)`. -/
theorem isBiorthogonal_hnRightUnit {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsBiorthogonal ℂ (hnRightUnitL N γ) (hnRightUnitR N γ) :=
  (isBiorthogonalPair_hnRightUnit_raw hγ).isBiorthogonal_normalizeLeft

/-- Option 1 forms a normalized biorthogonal spanning pair for `|γ| < 1`. -/
theorem isBiorthogonalPair_hnRightUnit {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsBiorthogonalPair (hnRightUnitR N γ) (hnRightUnitL N γ) :=
  IsBiorthogonalPair.of_isBiorthogonal (isBiorthogonal_hnRightUnit hγ)
    (isBiorthogonalPair_hnRightUnit_raw hγ).span_right_eq_top

/-- Option 2 left eigenvectors normalized to `‖L²_m‖ = 1` (`main-IOP.tex`, line 228). -/
noncomputable def hnLeftUnitL (N : ℕ) (γ : ℝ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  ((‖hnLeftVec N γ m‖⁻¹ : ℝ) : ℂ) • hnLeftVec N γ m

/-- Definitional equation for `hnLeftUnitL`. -/
theorem hnLeftUnitL_def (N : ℕ) (γ : ℝ) :
    hnLeftUnitL N γ = fun m ↦ ((‖hnLeftVec N γ m‖⁻¹ : ℝ) : ℂ) • hnLeftVec N γ m := by
  funext m; rw [hnLeftUnitL]

/-- Pointwise evaluation of `hnLeftUnitL`. -/
@[simp, grind =]
theorem hnLeftUnitL_apply (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnLeftUnitL N γ m = ((‖hnLeftVec N γ m‖⁻¹ : ℝ) : ℂ) • hnLeftVec N γ m := by
  rw [hnLeftUnitL]

/-- Option 2 dual right eigenvectors satisfying `⟪L²_m, R²_m⟫_ℂ = 1` (`main-IOP.tex`, line 228).
-/
noncomputable def hnLeftUnitR (N : ℕ) (γ : ℝ) (m : Fin N) : EuclideanSpace ℂ (Fin N) :=
  (⟪hnLeftUnitL N γ m, hnRightVec N γ m⟫_ℂ)⁻¹ • hnRightVec N γ m

/-- Definitional equation for `hnLeftUnitR`. -/
theorem hnLeftUnitR_def (N : ℕ) (γ : ℝ) :
    hnLeftUnitR N γ =
      fun m ↦ (⟪hnLeftUnitL N γ m, hnRightVec N γ m⟫_ℂ)⁻¹ • hnRightVec N γ m := by
  funext m; rw [hnLeftUnitR]

/-- Pointwise evaluation of `hnLeftUnitR`. -/
@[simp, grind =]
theorem hnLeftUnitR_apply (N : ℕ) (γ : ℝ) (m : Fin N) :
    hnLeftUnitR N γ m = (⟪hnLeftUnitL N γ m, hnRightVec N γ m⟫_ℂ)⁻¹ • hnRightVec N γ m := by
  rw [hnLeftUnitR]

/-- Option 2 normalized biorthogonal pair `(R², L²)` with `‖L²_m‖ = 1` (`main-IOP.tex`, L228).
-/
noncomputable def hnLeftUnitPair (N : ℕ) (γ : ℝ) :
    (Fin N → EuclideanSpace ℂ (Fin N)) × (Fin N → EuclideanSpace ℂ (Fin N)) :=
  (hnLeftUnitR N γ, hnLeftUnitL N γ)

/-- Definitional equation for `hnLeftUnitPair`. -/
theorem hnLeftUnitPair_def (N : ℕ) (γ : ℝ) :
    hnLeftUnitPair N γ = (hnLeftUnitR N γ, hnLeftUnitL N γ) := by rw [hnLeftUnitPair]

/-- Unit-norm property `‖hnLeftUnitL N γ m‖ = 1` for Option 2. -/
theorem norm_hnLeftUnitL (N : ℕ) (γ : ℝ) (m : Fin N) : ‖hnLeftUnitL N γ m‖ = 1 := by
  rw [hnLeftUnitL_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnLeftVec_ne_zero N γ m))]

/-- Normalized biorthogonality `IsBiorthogonal ℂ (hnLeftUnitL N γ) (hnLeftUnitR N γ)`. -/
theorem isBiorthogonal_hnLeftUnit {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsBiorthogonal ℂ (hnLeftUnitL N γ) (hnLeftUnitR N γ) := by
  classical
  have hpair := isBiorthogonalPair_hn (N := N) hγ
  rw [isBiorthogonal_iff_ite]; intro i j
  have hne : ⟪hnLeftUnitL N γ j, hnRightVec N γ j⟫_ℂ ≠ 0 := by
    rw [hnLeftUnitL_apply, inner_smul_left, Complex.conj_ofReal]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hnLeftVec_ne_zero N γ j))))
      (hpair.inner_self_ne_zero j)
  rw [hnLeftUnitR_apply, inner_smul_right]
  split_ifs with hij
  · subst hij; exact inv_mul_cancel₀ hne
  · rw [hnLeftUnitL_apply N γ i, inner_smul_left, hpair.inner_ne hij, mul_zero, mul_zero]

/-- Option 2 forms a normalized biorthogonal spanning pair for `|γ| < 1`. -/
theorem isBiorthogonalPair_hnLeftUnit {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) :
    IsBiorthogonalPair (hnLeftUnitR N γ) (hnLeftUnitL N γ) := by
  have hpair := isBiorthogonalPair_hn (N := N) hγ
  have hd : ∀ m : Fin N, ((‖hnLeftVec N γ m‖⁻¹ : ℝ) : ℂ) ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hnLeftVec_ne_zero N γ m)))
  have hc : ∀ m : Fin N, (⟪hnLeftUnitL N γ m, hnRightVec N γ m⟫_ℂ)⁻¹ ≠ 0 := fun m ↦ by
    refine inv_ne_zero ?_
    rw [hnLeftUnitL_apply, inner_smul_left, Complex.conj_ofReal]
    exact mul_ne_zero (hd m) (hpair.inner_self_ne_zero m)
  simpa only [hnLeftUnitR_def, hnLeftUnitL_def] using hpair.rescale hc hd

/-- Option 3 right eigenvectors scaled so `‖R³_m‖² = t_m` (`main-IOP.tex`, line 229). -/
noncomputable def hnRandR (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) (m : Fin N) :
    EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt (t m) / ‖hnRightVec N γ m‖ : ℝ) : ℂ) • hnRightVec N γ m

/-- Definitional equation for `hnRandR`. -/
theorem hnRandR_def (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) :
    hnRandR N γ t =
      fun m ↦ ((Real.sqrt (t m) / ‖hnRightVec N γ m‖ : ℝ) : ℂ) • hnRightVec N γ m := by
  funext m; rw [hnRandR]

/-- Pointwise evaluation of `hnRandR`. -/
@[simp, grind =]
theorem hnRandR_apply (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) (m : Fin N) :
    hnRandR N γ t m = ((Real.sqrt (t m) / ‖hnRightVec N γ m‖ : ℝ) : ℂ) • hnRightVec N γ m := by
  rw [hnRandR]

/-- Option 3 dual left eigenvectors satisfying `⟪L³_m, R³_m⟫_ℂ = 1` (`main-IOP.tex`, line 229).
-/
noncomputable def hnRandL (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) (m : Fin N) :
    EuclideanSpace ℂ (Fin N) :=
  IsBiorthogonalPair.normalizeLeft (hnRandR N γ t) (hnLeftVec N γ) m

/-- Definitional equation for `hnRandL`. -/
theorem hnRandL_def (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) :
    hnRandL N γ t =
      fun m ↦ (⟪hnRandR N γ t m, hnLeftVec N γ m⟫_ℂ)⁻¹ • hnLeftVec N γ m := by
  funext m; rw [hnRandL, IsBiorthogonalPair.normalizeLeft_apply]

/-- Pointwise evaluation of `hnRandL`. -/
@[simp, grind =]
theorem hnRandL_apply (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) (m : Fin N) :
    hnRandL N γ t m = (⟪hnRandR N γ t m, hnLeftVec N γ m⟫_ℂ)⁻¹ • hnLeftVec N γ m := by
  rw [hnRandL, IsBiorthogonalPair.normalizeLeft_apply]

/-- Option 3 normalized biorthogonal pair `(R³, L³)` with `‖R³_m‖² = t_m` (`main-IOP.tex`, L229).
-/
noncomputable def hnRandPair (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) :
    (Fin N → EuclideanSpace ℂ (Fin N)) × (Fin N → EuclideanSpace ℂ (Fin N)) :=
  (hnRandR N γ t, hnRandL N γ t)

/-- Definitional equation for `hnRandPair`. -/
theorem hnRandPair_def (N : ℕ) (γ : ℝ) (t : Fin N → ℝ) :
    hnRandPair N γ t = (hnRandR N γ t, hnRandL N γ t) := by rw [hnRandPair]

/-- Squared-norm property `‖hnRandR N γ t m‖ ^ 2 = t m` for positive `t m`. -/
theorem norm_sq_hnRandR (N : ℕ) (γ : ℝ) {t : Fin N → ℝ} (ht : ∀ m, 0 < t m) (m : Fin N) :
    ‖hnRandR N γ t m‖ ^ 2 = t m := by
  have hnorm : ‖hnRightVec N γ m‖ ≠ 0 := norm_ne_zero_iff.mpr (hnRightVec_ne_zero N γ m)
  rw [hnRandR_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ hnorm, Real.sq_sqrt (ht m).le]

private lemma isBiorthogonalPair_hnRand_raw {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) {t : Fin N → ℝ}
    (ht : ∀ m, 0 < t m) : IsBiorthogonalPair (hnRandR N γ t) (hnLeftVec N γ) := by
  have hc : ∀ m : Fin N, ((Real.sqrt (t m) / ‖hnRightVec N γ m‖ : ℝ) : ℂ) ≠ 0 := fun m ↦
    Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr (ht m))
      (norm_pos_iff.mpr (hnRightVec_ne_zero N γ m))).ne'
  have hr := (isBiorthogonalPair_hn (N := N) hγ).rescale hc (fun _ ↦ one_ne_zero)
  simpa only [hnRandR_def, one_smul] using hr

/-- Normalized biorthogonality `IsBiorthogonal ℂ (hnRandL N γ t) (hnRandR N γ t)`. -/
theorem isBiorthogonal_hnRand {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) {t : Fin N → ℝ}
    (ht : ∀ m, 0 < t m) : IsBiorthogonal ℂ (hnRandL N γ t) (hnRandR N γ t) :=
  (isBiorthogonalPair_hnRand_raw hγ ht).isBiorthogonal_normalizeLeft

/-- Option 3 forms a normalized biorthogonal spanning pair for `|γ| < 1` and `0 < t m`. -/
theorem isBiorthogonalPair_hnRand {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) {t : Fin N → ℝ}
    (ht : ∀ m, 0 < t m) : IsBiorthogonalPair (hnRandR N γ t) (hnRandL N γ t) :=
  IsBiorthogonalPair.of_isBiorthogonal (isBiorthogonal_hnRand hγ ht)
    (isBiorthogonalPair_hnRand_raw hγ ht).span_right_eq_top

/-- Gauge invariance of `basisIndepMetric` and `metricExpectation` across all three
normalizations (Fig. 3, `main-IOP.tex`, lines 354–361), together with agreement of Option 1's
biorthogonal expectation with `metricExpectation`. -/
theorem hatanoNelson_basisIndepMetric_invariant {N : ℕ} {γ : ℝ} (hγ : |γ| < 1) {t : Fin N → ℝ}
    (ht : ∀ m, 0 < t m) (α : EuclideanSpace ℂ (Fin N)) :
    let G := basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ)
    let G₁ := basisIndepMetric (hnRightUnitR N γ) (hnRightUnitL N γ)
    let G₂ := basisIndepMetric (hnLeftUnitR N γ) (hnLeftUnitL N γ)
    let G₃ := basisIndepMetric (hnRandR N γ t) (hnRandL N γ t)
    G₁ = G ∧ G₂ = G ∧ G₃ = G ∧
      metricExpectation G₁ α (hatanoNelsonOp N (γ : ℂ)) =
        metricExpectation G α (hatanoNelsonOp N (γ : ℂ)) ∧
      metricExpectation G₂ α (hatanoNelsonOp N (γ : ℂ)) =
        metricExpectation G α (hatanoNelsonOp N (γ : ℂ)) ∧
      metricExpectation G₃ α (hatanoNelsonOp N (γ : ℂ)) =
        metricExpectation G α (hatanoNelsonOp N (γ : ℂ)) ∧
      biorthogonalExpectation (hnRightUnitL N γ) α (hatanoNelsonOp N (γ : ℂ)) =
        metricExpectation G α (hatanoNelsonOp N (γ : ℂ)) := by
  have hpair := isBiorthogonalPair_hn (N := N) hγ
  have hG₁ : basisIndepMetric (hnRightUnitR N γ) (hnRightUnitL N γ) =
      basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ) := by
    have hc : ∀ m : Fin N, ((‖hnRightVec N γ m‖⁻¹ : ℝ) : ℂ) ≠ 0 := fun m ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hnRightVec_ne_zero N γ m)))
    have hd : ∀ m : Fin N, (⟪hnRightUnitR N γ m, hnLeftVec N γ m⟫_ℂ)⁻¹ ≠ 0 := fun m ↦ by
      refine inv_ne_zero ?_
      rw [hnRightUnitR_apply, inner_smul_left, Complex.conj_ofReal]
      exact mul_ne_zero (hc m) (hpair.inner_right_left_ne_zero m)
    simpa only [hnRightUnitR_def, hnRightUnitL_def] using
      basisIndepMetric_rescale (hnRightVec N γ) (hnLeftVec N γ) hc hd
  have hG₂ : basisIndepMetric (hnLeftUnitR N γ) (hnLeftUnitL N γ) =
      basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ) := by
    have hd : ∀ m : Fin N, ((‖hnLeftVec N γ m‖⁻¹ : ℝ) : ℂ) ≠ 0 := fun m ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hnLeftVec_ne_zero N γ m)))
    have hc : ∀ m : Fin N, (⟪hnLeftUnitL N γ m, hnRightVec N γ m⟫_ℂ)⁻¹ ≠ 0 := fun m ↦ by
      refine inv_ne_zero ?_
      rw [hnLeftUnitL_apply, inner_smul_left, Complex.conj_ofReal]
      exact mul_ne_zero (hd m) (hpair.inner_self_ne_zero m)
    simpa only [hnLeftUnitR_def, hnLeftUnitL_def] using
      basisIndepMetric_rescale (hnRightVec N γ) (hnLeftVec N γ) hc hd
  have hG₃ : basisIndepMetric (hnRandR N γ t) (hnRandL N γ t) =
      basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ) := by
    have hc : ∀ m : Fin N, ((Real.sqrt (t m) / ‖hnRightVec N γ m‖ : ℝ) : ℂ) ≠ 0 := fun m ↦
      Complex.ofReal_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr (ht m))
        (norm_pos_iff.mpr (hnRightVec_ne_zero N γ m))).ne'
    have hd : ∀ m : Fin N, (⟪hnRandR N γ t m, hnLeftVec N γ m⟫_ℂ)⁻¹ ≠ 0 := fun m ↦ by
      refine inv_ne_zero ?_
      rw [hnRandR_apply, inner_smul_left, Complex.conj_ofReal]
      exact mul_ne_zero (hc m) (hpair.inner_right_left_ne_zero m)
    simpa only [hnRandR_def, hnRandL_def] using
      basisIndepMetric_rescale (hnRightVec N γ) (hnLeftVec N γ) hc hd
  have hbo₁ : biorthogonalExpectation (hnRightUnitL N γ) α (hatanoNelsonOp N (γ : ℂ)) =
      metricExpectation (basisIndepMetric (hnRightVec N γ) (hnLeftVec N γ)) α
        (hatanoNelsonOp N (γ : ℂ)) := by
    rw [biorthogonalExpectation_eq_metricExpectation, ← hG₁]
    have hframe : basisIndepMetric (hnRightUnitR N γ) (hnRightUnitL N γ) =
        FiniteFrame.frameOp ℂ (hnRightUnitL N γ) := by
      rw [basisIndepMetric_def, ← weightedGramOperator_one]
      congr 1; funext m
      simp only [norm_hnRightUnitR, (isBiorthogonal_hnRightUnit hγ).inner_self m,
        one_pow, Complex.normSq_one, div_one, Complex.ofReal_one, Pi.one_apply]
    rw [hframe]
  refine ⟨hG₁, hG₂, hG₃, by rw [hG₁], by rw [hG₂], by rw [hG₃], hbo₁⟩

/-- At the Hermitian limit `γ = 0`, `basisIndepMetric (hnRightVec N 0) (hnLeftVec N 0) = 1`. -/
theorem hatanoNelson_gamma_zero_metric_eq_one (N : ℕ) :
    basisIndepMetric (hnRightVec N 0) (hnLeftVec N 0) = 1 := by
  have hpair := isBiorthogonalPair_hn (N := N) (by norm_num : |(0 : ℝ)| < 1)
  refine hpair.clm_ext_right fun m ↦ ?_
  rw [one_apply_eq_self, basisIndepMetric_apply]
  have hsingle : ∀ k : Fin N, k ≠ m →
      ((((‖hnRightVec N 0 k‖ ^ 2 / Complex.normSq ⟪hnLeftVec N 0 k, hnRightVec N 0 k⟫_ℂ : ℝ) :
        ℂ) * ⟪hnLeftVec N 0 k, hnRightVec N 0 m⟫_ℂ) • hnLeftVec N 0 k) = 0 := fun k hkm ↦ by
    rw [hpair.inner_ne hkm, mul_zero, zero_smul]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ hsingle k hkm)
    (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
  have hLR : hnLeftVec N 0 m = hnRightVec N 0 m := hnLeftVec_zero_eq_hnRightVec m
  have hinner : ⟪hnLeftVec N 0 m, hnRightVec N 0 m⟫_ℂ = ((‖hnRightVec N 0 m‖ ^ 2 : ℝ) : ℂ) := by
    rw [hLR, inner_self_eq_norm_sq_to_K]; norm_cast
  have hnorm_ne : (‖hnRightVec N 0 m‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnRightVec_ne_zero N 0 m))
  rw [hinner, hLR, Complex.normSq_ofReal]
  push_cast
  have hsc : (‖hnRightVec N 0 m‖ : ℂ) ^ 2 /
      ((‖hnRightVec N 0 m‖ : ℂ) ^ 2 * (‖hnRightVec N 0 m‖ : ℂ) ^ 2) *
      (‖hnRightVec N 0 m‖ : ℂ) ^ 2 = 1 := by
    field_simp [hnorm_ne]
  rw [hsc, one_smul]

/-- At `γ = 0` (`N ≥ 2`), the expectation value of `hatanoNelsonOp N 0` in `e₀ + e₁` equals `1`,
matching the `γ = 0` intercept in Figures 2–3. -/
theorem hatanoNelson_gamma_zero_intercept {N : ℕ} (hN : 2 ≤ N) :
    let e₀ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e₁ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single ⟨1, by omega⟩ 1
    metricExpectation (basisIndepMetric (hnRightVec N 0) (hnLeftVec N 0)) (e₀ + e₁)
      (hatanoNelsonOp N 0) = 1 := by
  intro e₀ e₁
  rw [hatanoNelson_gamma_zero_metric_eq_one, metricExpectation_def, one_apply_eq_self,
    one_apply_eq_self]
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hden : ⟪e₀ + e₁, e₀ + e₁⟫_ℂ = 2 := by
    have horth := orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin N))
    simp only [e₀, e₁, inner_add_left, inner_add_right, horth ⟨0, by omega⟩ ⟨0, by omega⟩,
      horth ⟨0, by omega⟩ ⟨1, by omega⟩, horth ⟨1, by omega⟩ ⟨0, by omega⟩,
      horth ⟨1, by omega⟩ ⟨1, by omega⟩]
    simp [h01, h01.symm]; norm_num
  have hnum : ⟪e₀ + e₁, hatanoNelsonOp N 0 (e₀ + e₁)⟫_ℂ = 2 := by
    have hv0 : hatanoNelsonOp N 0 (e₀ + e₁) ⟨0, by omega⟩ = 1 := by
      rw [hatanoNelsonOp_component]
      have h01' : (0 : ℕ) + 1 < N := by omega
      simp [e₀, e₁, h01', Fin.ext_iff]
    have hv1 : hatanoNelsonOp N 0 (e₀ + e₁) ⟨1, by omega⟩ = 1 := by
      rw [hatanoNelsonOp_component]
      simp only [Nat.zero_lt_one, ↓reduceDIte]
      split_ifs <;> simp [e₀, e₁, Fin.ext_iff]
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
      map_one, one_mul, one_mul, hv0, hv1]
    norm_num
  rw [hnum, hden]; norm_num

end NormalizationsAndGaugeInvariance

end Papers.arxiv_2212_06004

end
