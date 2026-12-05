module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Perturbation of
   discriminant for one-dimensional discrete Schr\"odinger operator with sparse periodic
   potential", arXiv:2211.03326 (v1), https://arxiv.org/abs/2211.03326. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03326.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralSeparation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGap

/-!
# Kato's Spectral Perturbation Theorem and Coarse Sparse Spectral Bounds

Formalizes the first two results of Section 5 of Kaminaga (`arXiv:2211.03326v1`):

1. `thm:Kato`: Kato's spectral perturbation theorem for an arbitrary (possibly unbounded, densely
   defined) self-adjoint operator $T : H \to_\ell.[\mathbb{C}] H$ and a bounded
   symmetric/self-adjoint perturbation $A : H \toL[\mathbb{C}] H$, proving self-adjointness of
   $S = A + T$ (`LinearPMap.isSelfAdjoint_perturb_bounded`), empty-spectrum preservation, and
   $\sup_{\zeta \in \sigma(S)} \mathrm{dist}(\zeta, \sigma(T)) \le \|A\|$ (in both complex
   `LinearPMap.spectrum` and `LinearPMap.realSpectrum` forms, plus the bounded specialization).
2. Proposition (lines 637–644): the coarse spectral bound $\sup_{\zeta \in \sigma(H)}
   \mathrm{dist}(\zeta, [-2, 2]) \le |v|$ and $\sigma(H) \subseteq [-2 - |v|, 2 + |v|]$ for the
   sparse discrete Schrödinger operator with real coupling $v$.

## Main declarations

- `kato_spectrum_eq_empty_iff`, `kato_spectrum_dist_le`, `kato_spectrum_dist_le_of_isSymmetric`,
  `kato_spectrum_sSup_dist_le`, `kato_spectrum_sSup_dist_le_of_isSymmetric`: Kato's perturbation
  theorem (`thm:Kato`) on `LinearPMap` (`H →ₗ.[ℂ] H`).
- `kato_realSpectrum_dist_le`, `kato_realSpectrum_dist_le_of_isSymmetric`,
  `kato_realSpectrum_sSup_dist_le`, `kato_realSpectrum_sSup_dist_le_of_isSymmetric`: real-spectrum
  formulations using `LinearPMap.realSpectrum`.
- `kato_bounded_spectrum_dist_le`, `kato_bounded_spectrum_sSup_dist_le`:
  bounded specializations via `LinearPMap.isSelfAdjoint_toPMap_top` and
  `ContinuousLinearMap.spectrum_toPMap_top`.
- `sparse_spectrum_real_infDist_le`, `sparse_spectrum_real_sSup_infDist_le`,
  `sparse_spectrum_real_subset_Icc`, `sparse_spectrum_complex_subset_Icc`: Proposition L637–644.

## Source correspondence

Corresponds to `SparsePeriodicPotentialArXiv.tex`
(`arXiv:2211.03326v1`), Section 5, `thm:Kato` and Proposition (lines 627–644).
-/

public section

noncomputable section

open Metric Set

namespace Papers.arxiv_2211_03326

/-! ### 1. Kato's Spectral Perturbation Theorem (`thm:Kato`) -/

private lemma vadd_neg_vadd_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (T : H →ₗ.[ℂ] H) :
    ((-A : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ ((A : H →ₗ[ℂ] H) +ᵥ T) = T := by
  refine LinearPMap.ext (by simp) fun x hx₁ hx₂ ↦ ?_
  rw [LinearPMap.vadd_apply, LinearPMap.vadd_apply]
  simp only [ContinuousLinearMap.coe_coe, neg_apply]
  abel

private lemma notMem_spectrum_vadd_of_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (A : H →L[ℂ] H) {c s : ℝ} (hs : 0 < s) (hA_lt : ‖A‖ < s)
    (hgap : ∀ t : ℝ, |t - c| < s → (t : ℂ) ∉ T.spectrum) :
    (c : ℂ) ∉ ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum := by
  have hc : (c : ℂ) ∈ T.resolventSet := by
    by_contra hnot
    exact hgap c (by simpa using hs) ((T.mem_spectrum_iff _).mpr hnot)
  have hnorm_res : ‖T.resolvent (c : ℂ)‖ ≤ s⁻¹ :=
    hT.norm_resolvent_le_of_spectrum_gap hs hgap
  have hnorm_lt : ‖A * T.resolvent (c : ℂ)‖ < 1 := calc
    ‖A * T.resolvent (c : ℂ)‖ ≤ ‖A‖ * ‖T.resolvent (c : ℂ)‖ := norm_mul_le _ _
    _ ≤ ‖A‖ * s⁻¹ := mul_le_mul_of_nonneg_left hnorm_res (norm_nonneg A)
    _ < s * s⁻¹ := mul_lt_mul_of_pos_right hA_lt (inv_pos.mpr hs)
    _ = 1 := mul_inv_cancel₀ hs.ne'
  have hres := ContinuousLinearMap.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent
    A hc (isUnit_one_sub_of_norm_lt_one hnorm_lt)
  exact fun hmem ↦ (((A : H →ₗ[ℂ] H) +ᵥ T).mem_spectrum_iff _).mp hmem hres.mem_resolventSet

private lemma spectrum_vadd_eq_empty_of_eq_empty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h0 : T.spectrum = ∅) :
    ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum = ∅ := by
  have hS : IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) :=
    LinearPMap.isSelfAdjoint_perturb_bounded hT hA
  ext ζ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hζ
  have him : ζ.im = 0 := hS.spectrum_subset_im_eq_zero hζ
  have hζ_eq : (ζ.re : ℂ) = ζ := Complex.ext rfl (by simp [him])
  have hnot := notMem_spectrum_vadd_of_gap hT A (c := ζ.re) (s := ‖A‖ + 1)
    (by positivity) (by linarith) (fun t _ ↦ by simp [h0])
  exact hnot (hζ_eq ▸ hζ)

/-- Empty-spectrum equivalence under bounded self-adjoint perturbation:
$\sigma(A + T) = \emptyset \iff \sigma(T) = \emptyset$. -/
theorem kato_spectrum_eq_empty_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum = ∅ ↔ T.spectrum = ∅ := by
  refine ⟨fun hS0 ↦ ?_, spectrum_vadd_eq_empty_of_eq_empty hT hA⟩
  have hS : IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) :=
    LinearPMap.isSelfAdjoint_perturb_bounded hT hA
  simpa [vadd_neg_vadd_eq_self A T] using
    spectrum_vadd_eq_empty_of_eq_empty hS hA.neg hS0

/-- **Kato's Spectral Perturbation Theorem (`thm:Kato`)**: if `T : H →ₗ.[ℂ] H` is a (possibly
unbounded) self-adjoint operator and `A : H →L[ℂ] H` is bounded self-adjoint, then $S = A + T$ is
self-adjoint and every $\zeta \in \sigma(S)$ satisfies
$\mathrm{dist}(\zeta, \sigma(T)) \le \|A\|$. -/
theorem kato_spectrum_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) ∧
      ∀ ζ ∈ ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum, Metric.infDist ζ T.spectrum ≤ ‖A‖ := by
  have hS : IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) :=
    LinearPMap.isSelfAdjoint_perturb_bounded hT hA
  refine ⟨hS, fun ζ hζ ↦ ?_⟩
  by_contra! hlt
  have hs : 0 < Metric.infDist ζ T.spectrum := lt_of_le_of_lt (norm_nonneg A) hlt
  have him : ζ.im = 0 := hS.spectrum_subset_im_eq_zero hζ
  have hζ_eq : (ζ.re : ℂ) = ζ := Complex.ext rfl (by simp [him])
  have hgap : ∀ t : ℝ, |t - ζ.re| < Metric.infDist ζ T.spectrum → (t : ℂ) ∉ T.spectrum := by
    intro t ht hmem
    have hdist_lt : dist ζ (t : ℂ) < Metric.infDist ζ T.spectrum := by
      rw [← hζ_eq] at ht ⊢
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
      exact ht
    exact (Metric.infDist_le_dist_of_mem hmem).not_gt hdist_lt
  exact (notMem_spectrum_vadd_of_gap hT A hs hlt hgap) (hζ_eq ▸ hζ)

/-- Variant of Kato's spectral perturbation theorem assuming bounded symmetry
`(A : H →ₗ[ℂ] H).IsSymmetric` directly as in `thm:Kato`. -/
theorem kato_spectrum_dist_le_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : (A : H →ₗ[ℂ] H).IsSymmetric) :
    IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) ∧
      ∀ ζ ∈ ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum, Metric.infDist ζ T.spectrum ≤ ‖A‖ :=
  kato_spectrum_dist_le hT (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA)

/-- Supremum formulation of Kato's spectral perturbation theorem (`thm:Kato`):
$\sup_{\zeta \in \sigma(A + T)} \mathrm{dist}(\zeta, \sigma(T)) \le \|A\|$. -/
theorem kato_spectrum_sSup_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) :
    sSup ((fun ζ : ℂ ↦ Metric.infDist ζ T.spectrum) '' ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum) ≤
      ‖A‖ :=
  Real.sSup_le (by rintro _ ⟨ζ, hζ, rfl⟩; exact (kato_spectrum_dist_le hT hA).2 ζ hζ)
    (norm_nonneg A)

/-- Supremum formulation of Kato's spectral perturbation theorem (`thm:Kato`) with bounded
symmetric perturbation $A$. -/
theorem kato_spectrum_sSup_dist_le_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : (A : H →ₗ[ℂ] H).IsSymmetric) :
    sSup ((fun ζ : ℂ ↦ Metric.infDist ζ T.spectrum) '' ((A : H →ₗ[ℂ] H) +ᵥ T).spectrum) ≤
      ‖A‖ :=
  kato_spectrum_sSup_dist_le hT (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA)

private lemma infDist_realSpectrum_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (ζ : ℝ) :
    Metric.infDist ζ T.realSpectrum = Metric.infDist (ζ : ℂ) T.spectrum := by
  have himage : ((↑) : ℝ → ℂ) '' T.realSpectrum = T.spectrum := by
    ext z
    simp only [Set.mem_image, LinearPMap.mem_realSpectrum_iff]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
    · have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hz
      have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      exact ⟨z.re, hz_eq.symm ▸ hz, hz_eq⟩
  rcases T.realSpectrum.eq_empty_or_nonempty with h0 | hne
  · simp [h0, ← himage]
  · have hneC : T.spectrum.Nonempty := himage ▸ hne.image _
    refine le_antisymm ((Metric.le_infDist hneC).mpr fun z hz ↦ ?_)
      ((Metric.le_infDist hne).mpr fun x hx ↦ ?_)
    · obtain ⟨x, hx, rfl⟩ := himage ▸ hz
      simpa [Complex.dist_eq, ← Complex.ofReal_sub, Real.dist_eq] using
        Metric.infDist_le_dist_of_mem hx
    · have hmem' : (x : ℂ) ∈ T.spectrum := himage ▸ Set.mem_image_of_mem _ hx
      simpa [Complex.dist_eq, ← Complex.ofReal_sub, Real.dist_eq] using
        Metric.infDist_le_dist_of_mem (x := (ζ : ℂ)) hmem'

/-- Real-spectrum formulation of Kato's spectral perturbation theorem (`thm:Kato`) using
`LinearPMap.realSpectrum`. -/
theorem kato_realSpectrum_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) ∧
      ∀ ζ ∈ ((A : H →ₗ[ℂ] H) +ᵥ T).realSpectrum, Metric.infDist ζ T.realSpectrum ≤ ‖A‖ := by
  obtain ⟨hS, hk⟩ := kato_spectrum_dist_le hT hA
  refine ⟨hS, fun ζ hζ ↦ ?_⟩
  rw [infDist_realSpectrum_eq hT ζ]
  exact hk (ζ : ℂ) (LinearPMap.mem_realSpectrum_iff.mp hζ)

/-- Real-spectrum variant of `kato_realSpectrum_dist_le` assuming bounded symmetry
`(A : H →ₗ[ℂ] H).IsSymmetric`. -/
theorem kato_realSpectrum_dist_le_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : (A : H →ₗ[ℂ] H).IsSymmetric) :
    IsSelfAdjoint ((A : H →ₗ[ℂ] H) +ᵥ T) ∧
      ∀ ζ ∈ ((A : H →ₗ[ℂ] H) +ᵥ T).realSpectrum, Metric.infDist ζ T.realSpectrum ≤ ‖A‖ :=
  kato_realSpectrum_dist_le hT (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA)

/-- Real-spectrum supremum formulation of Kato's spectral perturbation theorem (`thm:Kato`). -/
theorem kato_realSpectrum_sSup_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) :
    sSup ((fun ζ : ℝ ↦ Metric.infDist ζ T.realSpectrum) ''
        ((A : H →ₗ[ℂ] H) +ᵥ T).realSpectrum) ≤ ‖A‖ :=
  Real.sSup_le (by rintro _ ⟨ζ, hζ, rfl⟩; exact (kato_realSpectrum_dist_le hT hA).2 ζ hζ)
    (norm_nonneg A)

/-- Real-spectrum supremum formulation of Kato's spectral perturbation theorem (`thm:Kato`) with
bounded symmetric perturbation $A$. -/
theorem kato_realSpectrum_sSup_dist_le_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} {A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : (A : H →ₗ[ℂ] H).IsSymmetric) :
    sSup ((fun ζ : ℝ ↦ Metric.infDist ζ T.realSpectrum) ''
        ((A : H →ₗ[ℂ] H) +ᵥ T).realSpectrum) ≤ ‖A‖ :=
  kato_realSpectrum_sSup_dist_le hT (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA)

private lemma vadd_toPMap_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T A : H →L[ℂ] H) :
    (A : H →ₗ[ℂ] H) +ᵥ ((T : H →ₗ[ℂ] H).toPMap ⊤) =
      (((T + A : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤) := by
  refine LinearPMap.ext (by simp) fun x _ _ ↦ ?_
  rw [LinearPMap.vadd_apply]
  simp [add_comm]

private lemma realSpectrum_toPMap_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    ((T : H →ₗ[ℂ] H).toPMap ⊤).realSpectrum = spectrum ℝ T := by
  ext r
  rw [LinearPMap.mem_realSpectrum_iff, ContinuousLinearMap.spectrum_toPMap_top,
    ← spectrum.algebraMap_mem_iff ℂ]
  rfl

/-- Bounded-operator specialization of Kato's spectral perturbation theorem (`thm:Kato`),
deduced from `kato_realSpectrum_dist_le` via `LinearPMap.isSelfAdjoint_toPMap_top` and
`ContinuousLinearMap.spectrum_toPMap_top`. -/
theorem kato_bounded_spectrum_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (T + A) ∧
      ∀ ζ ∈ spectrum ℝ (T + A), Metric.infDist ζ (spectrum ℝ T) ≤ ‖A‖ := by
  refine ⟨hT.add hA, fun ζ hζ ↦ ?_⟩
  have hk := (kato_realSpectrum_dist_le (LinearPMap.isSelfAdjoint_toPMap_top hT) hA).2 ζ
    (by rwa [vadd_toPMap_top, realSpectrum_toPMap_top])
  rwa [realSpectrum_toPMap_top] at hk

/-- Bounded-operator supremum specialization of Kato's spectral perturbation theorem (`thm:Kato`).
-/
theorem kato_bounded_spectrum_sSup_dist_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T A : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) :
    sSup ((fun ζ : ℝ ↦ Metric.infDist ζ (spectrum ℝ T)) '' spectrum ℝ (T + A)) ≤ ‖A‖ :=
  Real.sSup_le (by rintro _ ⟨ζ, hζ, rfl⟩; exact (kato_bounded_spectrum_dist_le hT hA).2 ζ hζ)
    (norm_nonneg A)

/-! ### 2. Sparse Perturbation Estimate (Proposition L637–644) -/

private lemma sparseSchrodinger_eq_free_add_diag (L : ℕ) (v : ℝ) :
    sparseSchrodinger L (v : ℂ) =
      sparseSchrodinger L 0 + lp.diagonalCLM (p := 2) (sparsePotential L (v : ℂ)) := by
  have h0 : sparsePotential L 0 = 0 := by ext n; simp [sparsePotentialFun_def]
  simp only [sparseSchrodinger_def, complexDiscreteSchrodinger_def, h0, lp.diagonalCLM_zero,
    add_zero]

/-- Coarse spectral distance estimate (Proposition L637–644): for every $L \in \mathbb{N}$ and
$v \in \mathbb{R}$, every $\zeta \in \sigma_{\mathbb{R}}(H)$ satisfies
$\mathrm{dist}(\zeta, [-2, 2]) \le |v|$. -/
theorem sparse_spectrum_real_infDist_le (L : ℕ) (v : ℝ) :
    ∀ ζ ∈ spectrum ℝ (sparseSchrodinger L (v : ℂ)),
      Metric.infDist ζ (Set.Icc (-2 : ℝ) 2) ≤ |v| := by
  let T := sparseSchrodinger L 0
  let A := lp.diagonalCLM (p := 2) (sparsePotential L (v : ℂ))
  have hT : IsSelfAdjoint T := by simpa [T] using isSelfAdjoint_sparseSchrodinger_ofReal L 0
  have hA : IsSelfAdjoint A := by
    rw [show A = sparseSchrodinger L (v : ℂ) - sparseSchrodinger L 0 by
      rw [sparseSchrodinger_eq_free_add_diag L v, add_sub_cancel_left]]
    exact (isSelfAdjoint_sparseSchrodinger_ofReal L v).sub hT
  have hk := (kato_bounded_spectrum_dist_le hT hA).2
  dsimp only [T, A] at hk
  rw [← sparseSchrodinger_eq_free_add_diag L v,
    show ‖lp.diagonalCLM (p := 2) (sparsePotential L (v : ℂ))‖ = |v| by
      simp [lp.norm_diagonalCLM, norm_sparsePotential]] at hk
  erw [spectrum_real_sparseSchrodinger_zero L] at hk
  exact hk

/-- Supremum distance bound (Proposition L637–644):
$\sup_{\zeta \in \sigma_{\mathbb{R}}(H)} \mathrm{dist}(\zeta, [-2, 2]) \le |v|$. -/
theorem sparse_spectrum_real_sSup_infDist_le (L : ℕ) (v : ℝ) :
    sSup ((fun ζ : ℝ ↦ Metric.infDist ζ (Set.Icc (-2 : ℝ) 2)) ''
      spectrum ℝ (sparseSchrodinger L (v : ℂ))) ≤ |v| :=
  Real.sSup_le (by rintro _ ⟨ζ, hζ, rfl⟩; exact sparse_spectrum_real_infDist_le L v ζ hζ)
    (abs_nonneg v)

/-- Coarse spectral localization $\sigma_{\mathbb{R}}(H) \subseteq [-2 - |v|, 2 + |v|]$
(Proposition L637–644). -/
theorem sparse_spectrum_real_subset_Icc (L : ℕ) (v : ℝ) :
    spectrum ℝ (sparseSchrodinger L (v : ℂ)) ⊆ Set.Icc (-2 - |v|) (2 + |v|) := by
  intro ζ hζ
  have hdist := sparse_spectrum_real_infDist_le L v ζ hζ
  have hne : (Set.Icc (-2 : ℝ) 2).Nonempty := ⟨0, by norm_num⟩
  constructor <;> by_contra! h
  · have hle : -2 - ζ ≤ Metric.infDist ζ (Set.Icc (-2 : ℝ) 2) := (Metric.le_infDist hne).mpr
      fun x hx ↦ by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.1, abs_nonneg v])]; linarith [hx.1]
    linarith
  · have hle : ζ - 2 ≤ Metric.infDist ζ (Set.Icc (-2 : ℝ) 2) := (Metric.le_infDist hne).mpr
      fun x hx ↦ by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2, abs_nonneg v])]; linarith [hx.2]
    linarith

/-- Complex spectral localization $\sigma(H) \subseteq [-2 - |v|, 2 + |v|]$ for real $v$. -/
theorem sparse_spectrum_complex_subset_Icc (L : ℕ) (v : ℝ) :
    spectrum ℂ (sparseSchrodinger L (v : ℂ)) ⊆
      ((↑) : ℝ → ℂ) '' Set.Icc (-2 - |v|) (2 + |v|) := by
  rw [spectrum_complex_sparseSchrodinger_ofReal]
  exact Set.image_mono (sparse_spectrum_real_subset_Icc L v)

end Papers.arxiv_2211_03326
