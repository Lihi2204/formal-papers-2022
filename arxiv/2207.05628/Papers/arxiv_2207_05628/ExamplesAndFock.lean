module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Non-Uniqueness
   Theory in Sampled STFT Phase Retrieval", arXiv:2207.05628, https://arxiv.org/abs/2207.05628,
   DOI: https://doi.org/10.1137/22m1510224. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Papers.arxiv_2207_05628.SpectrogramEquality

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Planar Gaussian Examples, Univariate Lattices, and Bargmann–Fock Non-Uniqueness

This module formalizes planar Gaussian shift-invariant counterexamples to sampled STFT phase
retrieval, univariate (`d = 1`) failure of uniqueness on arbitrary lattices in `ℝ^2`, and
Bargmann–Fock phase-retrieval non-uniqueness on arbitrary planar lattices in `ℂ`, under standard
Lean axioms.

## Main declarations

* `planarGaussianFun`, `planarGaussianLp`, `coeFn_planarGaussianLp`, `reflect_planarGaussianLp`,
  `planarGaussianLp_ne_zero`, `euclidStft_translate_planarGaussianLp_zero_left`: planar Gaussian
  `exp(-x^2 - y^2)` in `L²(ℝ^2, ℂ)` and exact STFT overlap formulas.
* `spectrogramDiffSq`, `spectrogramDiffSq_eq_zero_on_reciprocalLattice`, `finiteLatticeSeq`,
  `not_lpPhaseEquiv_and_spectrogramDiffSq_eq_zero_of_finiteLatticeSeq`: squared-modulus discrepancy
  `Q_x f` and dual-lattice vanishing for finite lattice shift sums.
* `example1LiteralF`, `example1_literal_errata_counterexample`, `example1RepairedF`,
  `example1_repaired_vanishes_on_eighth_intLattice`: Example I counterexample and `8 ℤ^2` repair.
* `example2Matrix`, `coe_dualMatrix_example2Matrix`, `example2F2`, `example2F3`,
  `spectrogramDiffSq_example2_eq_zero`: Example II scaled hexagonal dual lattice.
* `not_isUniquenessPair_fin_one`, `exists_not_lpPhaseEquiv_norm_stft_eq_phaseLattice`,
  `stft_gaussianWindowLp_eq_exp_mul_bargmannTransformPi`,
  `forall_norm_stft_gaussianWindowLp_neg_eq_iff_bargmann`, `planarComplexLattice`,
  `exists_bargmannFockSpace_norm_eq_not_phaseEquiv`: `d = 1` and Bargmann–Fock non-uniqueness.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`): Section 3.4
(`\label{sec:examples_v}`, `\label{fig:rectangular}`, `\label{fig:hexagonal}`, lines 930–1030) and
Section 3.6 (`\label{thm:1d_case}`, `\label{fock_eq}`, lines 1198–1240).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal FourierTransform InnerProductSpace RealInnerProductSpace
  ComplexConjugate SchwartzMap

/-! ### 1. Planar Gaussian window `g(x, y) = exp(-x^2 - y^2)` and exact STFT overlap -/

section PlanarGaussian

/-- Pointwise planar Gaussian `g(x, y) = exp(-x^2 - y^2)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarGaussianFun (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-((v 0 : ℂ) ^ 2) - ((v 1 : ℂ) ^ 2))
theorem planarGaussianFun_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarGaussianFun v = Complex.exp (-((v 0 : ℂ) ^ 2) - ((v 1 : ℂ) ^ 2)) := by rfl
@[simp, grind =] theorem planarGaussianFun_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planarGaussianFun v = Complex.exp (-((v 0 : ℂ) ^ 2) - ((v 1 : ℂ) ^ 2)) := by rfl

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Norm-squared representation `planarGaussianFun v = exp(-‖v‖^2)` on `ℝ^2`. -/
theorem planarGaussianFun_eq_exp_neg_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    planarGaussianFun v = Complex.exp (-(‖v‖ ^ 2 : ℂ)) := by
  rw [planarGaussianFun_apply]; congr 1
  simp only [← Complex.ofReal_pow, norm_sq_fin_two]; push_cast; ring

/-- Planar Gaussian window `g(x, y) = exp(-x^2 - y^2)` as an element of `L²(ℝ^2, ℂ)`. -/
def planarGaussianLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1) (by simp)).toLp 2 volume

/-- Almost-everywhere representative `(planarGaussianLp : ℝ^2 → ℂ) =ᵐ[volume] planarGaussianFun`. -/
theorem coeFn_planarGaussianLp :
    (planarGaussianLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] planarGaussianFun := by
  refine ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1)
    (by simp)).coeFn_toLp 2 volume).mono fun v hv ↦ ?_
  change (((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := 1)
    (by simp)).toLp 2 volume : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin 2) → ℂ) v = _
  rw [hv, SchwartzMap.gaussian_apply, planarGaussianFun_eq_exp_neg_norm_sq, neg_one_mul]

/-- Reflection symmetry `R g = g` of the planar Gaussian window in `L²(ℝ^2, ℂ)`. -/
@[simp] theorem reflect_planarGaussianLp :
    Gabor.euclidReflectLp planarGaussianLp = planarGaussianLp := by
  apply Lp.ext
  have hneg := (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))).quasiMeasurePreserving.ae_eq_comp
    coeFn_planarGaussianLp
  filter_upwards [Gabor.coeFn_euclidReflectLp planarGaussianLp, hneg, coeFn_planarGaussianLp] with
    v hv1 hv2 hv3
  dsimp only [Function.comp_apply] at hv2
  rw [hv1, Gabor.euclidReflectFun_apply, hv2, hv3, planarGaussianFun_eq_exp_neg_norm_sq,
    planarGaussianFun_eq_exp_neg_norm_sq, norm_neg]

private lemma euclidStft_translate_planarGaussianLp_explicit (u ω : EuclideanSpace ℝ (Fin 2)) :
    Gabor.euclidStft planarGaussianLp (Gabor.euclidTranslateLp u planarGaussianLp) 0 ω =
      ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (-Real.pi * Complex.I * (⟪u, ω⟫_ℝ : ℂ)) *
        ((Real.pi / 2 * Real.exp (-Real.pi ^ 2 * ‖ω‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hsub := (measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) u).quasiMeasurePreserving.ae_eq_comp
    coeFn_planarGaussianLp
  let c : ℂ := ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ) *
    Complex.exp (-Real.pi * Complex.I * (⟪u, ω⟫_ℝ : ℂ))
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun s ↦
    Complex.exp (↑(-2 * Real.pi * ⟪s, ω⟫_ℝ) * Complex.I) • Complex.exp (-(2 : ℂ) * (‖s‖ : ℂ) ^ 2)
  have hae : (fun t : EuclideanSpace ℝ (Fin 2) ↦
      (Gabor.euclidTranslateLp u planarGaussianLp : EuclideanSpace ℝ (Fin 2) → ℂ) t *
        star ((planarGaussianLp : EuclideanSpace ℝ (Fin 2) → ℂ) (t - 0)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (⟪ω, t⟫_ℝ : ℂ)))) =ᵐ[volume]
      fun t ↦ c * F (t - (1 / 2 : ℝ) • u) := by
    filter_upwards [Gabor.coeFn_euclidTranslateLp u planarGaussianLp, hsub,
      coeFn_planarGaussianLp] with t ht1 ht2 ht3
    have hst : star (planarGaussianFun t) = Complex.exp (-(‖t‖ ^ 2 : ℂ)) := by
      rw [planarGaussianFun_eq_exp_neg_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal]
    dsimp only [Function.comp_apply, c, F] at ht2 ⊢
    rw [ht1, Gabor.euclidTranslateFun_apply, ht2, sub_zero, ht3, hst,
      planarGaussianFun_eq_exp_neg_norm_sq, smul_eq_mul, Complex.ofReal_exp]
    have hnorm : ‖t - u‖ ^ 2 + ‖t‖ ^ 2 = 2 * ‖t - (1 / 2 : ℝ) • u‖ ^ 2 + ‖u‖ ^ 2 / 2 := by
      simp only [norm_sq_fin_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hinner : ⟪ω, t⟫_ℝ = ⟪t - (1 / 2 : ℝ) • u, ω⟫_ℝ + (1 / 2 : ℝ) * ⟪u, ω⟫_ℝ := by
      rw [real_inner_comm, inner_sub_left, real_inner_smul_left]; ring
    simp only [← Complex.exp_add, ← Complex.ofReal_pow]; congr 1
    have hnc := congrArg (fun r : ℝ ↦ (r : ℂ)) hnorm
    push_cast at hnc ⊢; rw [hinner]; push_cast; linear_combination -hnc
  rw [Gabor.euclidStft_eq_integral, integral_congr_ae hae, integral_const_mul,
    integral_sub_right_eq_self F ((1 / 2 : ℝ) • u), ← Real.fourier_eq',
    fourier_gaussian_innerProductSpace (b := (2 : ℂ)) (by norm_num)]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) / 2 : ℂ) = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]; norm_num
  congr 1; rw [hdim, Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2 <;> push_cast <;> ring

/-- Exact self-STFT `V_g g (0, ω) = (π / 2) * exp(-π^2 ‖ω‖^2 / 2)` for `g = planarGaussianLp`. -/
theorem euclidStft_planarGaussianLp_self_zero_left (ω : EuclideanSpace ℝ (Fin 2)) :
    Gabor.euclidStft planarGaussianLp planarGaussianLp 0 ω =
      ((Real.pi / 2 * Real.exp (-Real.pi ^ 2 * ‖ω‖ ^ 2 / 2) : ℝ) : ℂ) := by
  simpa using euclidStft_translate_planarGaussianLp_explicit 0 ω

/-- Exact Gaussian overlap `V_g(T_u g)(0, ω) = exp(-‖u‖^2 / 2) exp(-π i ⟪u, ω⟫) V_g g(0, ω)`. -/
theorem euclidStft_translate_planarGaussianLp_zero_left (u ω : EuclideanSpace ℝ (Fin 2)) :
    Gabor.euclidStft planarGaussianLp (Gabor.euclidTranslateLp u planarGaussianLp) 0 ω =
      ((Real.exp (-‖u‖ ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (-Real.pi * Complex.I * (⟪u, ω⟫_ℝ : ℂ)) *
        Gabor.euclidStft planarGaussianLp planarGaussianLp 0 ω := by
  rw [euclidStft_translate_planarGaussianLp_explicit, euclidStft_planarGaussianLp_self_zero_left]

/-- Nonvanishing witness `planarGaussianLp ≠ 0`. -/
theorem planarGaussianLp_ne_zero : planarGaussianLp ≠ 0 := fun h0 ↦ by
  have h := congrArg Complex.re (euclidStft_planarGaussianLp_self_zero_left 0)
  rw [h0, Gabor.euclidStft_zero_left, norm_zero] at h; norm_num at h; linarith [Real.pi_pos]

end PlanarGaussian

/-! ### 2. Spectrogram squared-modulus difference `Q_x f` and finite lattice sums -/

section SpectrogramDiffAndFiniteSums

variable (g f f_cross : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  (x ω : EuclideanSpace ℝ (Fin 2))

/-- Squared-modulus spectrogram difference `Q_x f(ω) = |‖V_g f(x, ω)‖^2 - ‖V_g f_×(x, ω)‖^2|`. -/
def spectrogramDiffSq : ℝ :=
  |‖Gabor.euclidStft g f x ω‖ ^ 2 - ‖Gabor.euclidStft g f_cross x ω‖ ^ 2|
theorem spectrogramDiffSq_def : spectrogramDiffSq g f f_cross x ω =
    |‖Gabor.euclidStft g f x ω‖ ^ 2 - ‖Gabor.euclidStft g f_cross x ω‖ ^ 2| := by rfl
@[simp, grind =] theorem spectrogramDiffSq_apply : spectrogramDiffSq g f f_cross x ω =
    |‖Gabor.euclidStft g f x ω‖ ^ 2 - ‖Gabor.euclidStft g f_cross x ω‖ ^ 2| := by rfl
/-- Nonnegativity `0 ≤ spectrogramDiffSq g f f_cross x ω`. -/
theorem spectrogramDiffSq_nonneg : 0 ≤ spectrogramDiffSq g f f_cross x ω := abs_nonneg _
/-- `spectrogramDiffSq g f f_cross x ω = 0` iff the STFT moduli at `(x, ω)` agree. -/
theorem spectrogramDiffSq_eq_zero_iff : spectrogramDiffSq g f f_cross x ω = 0 ↔
    ‖Gabor.euclidStft g f x ω‖ = ‖Gabor.euclidStft g f_cross x ω‖ := by
  rw [spectrogramDiffSq_apply, abs_eq_zero, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- For any planar lattice `Λ ⊆ ℝ^2` and `c ∈ c₀₀(Λ) ∩ ℓ²_𝒪(Λ)`, `f = metaplecticSeries 1 Λ (R g) c`
and `f_×` satisfy `f ≁ f_×` while `Q_x f` vanishes on `reciprocalLattice Λ`. -/
theorem spectrogramDiffSq_eq_zero_on_reciprocalLattice
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (_hΛ : IsEuclidLattice Λ)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ ∩ nonCollinearSeqSet Λ) :
    let f₀ := metaplecticSeries 1 Λ (Gabor.euclidReflectLp planarGaussianLp) c
    let f₀_cross := metaplecticConjSeries 1 Λ (Gabor.euclidReflectLp planarGaussianLp) c
    ¬ Gabor.LpPhaseEquiv f₀ f₀_cross ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ω ∈ reciprocalLattice Λ,
      spectrogramDiffSq planarGaussianLp f₀ f₀_cross x ω = 0 := by
  have hRg : Gabor.euclidReflectLp planarGaussianLp ≠ 0 := by
    rw [reflect_planarGaussianLp]; exact planarGaussianLp_ne_zero
  refine ⟨(not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported 1 Λ hRg hc.1).mpr hc.2,
    fun x ω hω ↦ (spectrogramDiffSq_eq_zero_iff _ _ _ x ω).mpr ?_⟩
  exact norm_stft_metaplecticSeries_eq_of_finitelySupported planarGaussianLp 1 Λ hc.1 (z := (x, ω))
    ⟨(x, ω), ⟨Set.mem_univ x, hω⟩, by simp⟩

/-- Finite-point sequence `∑ j : Fin N, lp.single 2 (pts j) (w j)` in `ℓ²(Λ)`. -/
def finiteLatticeSeq {d N : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (pts : Fin N → ↥Λ) (w : Fin N → ℂ) : lp (fun _ : ↥Λ ↦ ℂ) 2 :=
  ∑ j : Fin N, lp.single 2 (pts j) (w j)
theorem finiteLatticeSeq_def {d N : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (pts : Fin N → ↥Λ) (w : Fin N → ℂ) :
    finiteLatticeSeq pts w = ∑ j : Fin N, lp.single 2 (pts j) (w j) := by rfl

private lemma lp_finset_sum_apply {ι α : Type*} (s : Finset α)
    (h : α → lp (fun _ : ι ↦ ℂ) 2) (i : ι) : (∑ a ∈ s, h a) i = ∑ a ∈ s, h a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma finiteLatticeSeq_apply_pts {d N : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {pts : Fin N → ↥Λ} (hpts : Function.Injective pts) (w : Fin N → ℂ) (j : Fin N) :
    finiteLatticeSeq pts w (pts j) = w j := by
  rw [finiteLatticeSeq_def, lp_finset_sum_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [lp.single_apply, Pi.single_eq_of_ne (fun h ↦ hkj (hpts h.symm))]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma finiteLatticeSeq_apply_of_notMem_range {d N : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (pts : Fin N → ↥Λ) (w : Fin N → ℂ) {v : ↥Λ} (hv : v ∉ Set.range pts) :
    finiteLatticeSeq pts w v = 0 := by
  rw [finiteLatticeSeq_def, lp_finset_sum_apply]; exact Finset.sum_eq_zero fun j _ ↦ by
    simp [lp.single_apply, Pi.single_eq_of_ne (fun h : v = pts j ↦ hv ⟨j, h.symm⟩)]

private lemma sum_single_mem_and_series {d N : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (pts : Fin N → ↥Λ) (w : Fin N → ℂ) (s : Finset (Fin N)) :
    (∑ j ∈ s, lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 (pts j) (w j)) ∈ finitelySupportedSeqSet Λ ∧
      metaplecticSeries 1 Λ φ ((∑ j ∈ s, lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 (pts j) (w j) :
        lp (fun _ : ↥Λ ↦ ℂ) 2)) = ∑ j ∈ s, w j • Gabor.euclidTranslateLp (pts j).1 φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using zero_mem_finitelySupportedSeqSet Λ, by
      rw [Finset.sum_empty, Finset.sum_empty, lp.coeFn_zero, metaplecticSeries_zero_seq]⟩
  | insert a s ha ih =>
      have hsingle := single_mem_finitelySupportedSeqSet (pts a) (w a)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨add_mem_finitelySupportedSeqSet hsingle ih.1, by
        rw [metaplecticSeries_add_of_finitelySupported 1 φ hsingle ih.1, metaplecticSeries_single,
          metaplecticTranslate_one, ih.2]⟩

private lemma mem_nonCollinearSeqSet_finiteLatticeSeq_iff {d N : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {pts : Fin N → ↥Λ} (hpts : Function.Injective pts)
    (w : Fin N → ℂ) : finiteLatticeSeq pts w ∈ nonCollinearSeqSet Λ ↔
      ¬ ∃ α : ℝ, ∀ j : Fin N, ∃ r : ℝ, w j = Complex.exp (Complex.I * α) * r := by
  rw [mem_nonCollinearSeqSet_iff]
  refine not_congr ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun j ↦ ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α, fun v ↦ ?_⟩⟩
  · simpa only [finiteLatticeSeq_apply_pts hpts w j] using hα (pts j)
  · by_cases hv : v ∈ Set.range pts
    · rcases hv with ⟨j, rfl⟩; simpa only [finiteLatticeSeq_apply_pts hpts w j] using hα j
    · exact ⟨0, by simp [finiteLatticeSeq_apply_of_notMem_range pts w hv]⟩

private lemma not_exists_line_of_one_I {N : ℕ} {w : Fin N → ℂ} {j₁ j₂ : Fin N}
    (hw₁ : w j₁ = 1) (hw₂ : w j₂ = Complex.I) :
    ¬ ∃ α : ℝ, ∀ j : Fin N, ∃ r : ℝ, w j = Complex.exp (Complex.I * α) * r := by
  rintro ⟨α, hα⟩; obtain ⟨r₁, hr₁⟩ := hα j₁; obtain ⟨r₂, hr₂⟩ := hα j₂
  rw [hw₁] at hr₁; rw [hw₂, eq_inv_of_mul_eq_one_left hr₁.symm] at hr₂
  have him := congrArg Complex.im hr₂; simp at him

/-- Non-equivalence and dual-lattice vanishing of `spectrogramDiffSq` for finite sums of planar
Gaussian shifts over distinct lattice points whose coefficients do not lie on a line through `0`. -/
theorem not_lpPhaseEquiv_and_spectrogramDiffSq_eq_zero_of_finiteLatticeSeq
    {N : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsEuclidLattice Λ)
    {pts : Fin N → ↥Λ} (hpts : Function.Injective pts) {w : Fin N → ℂ}
    (hw : ¬ ∃ α : ℝ, ∀ j : Fin N, ∃ r : ℝ, w j = Complex.exp (Complex.I * α) * r) :
    let f₀ := ∑ j : Fin N, w j • Gabor.euclidTranslateLp (pts j).1 planarGaussianLp
    let f₀_cross := ∑ j : Fin N, star (w j) • Gabor.euclidTranslateLp (pts j).1 planarGaussianLp
    ¬ Gabor.LpPhaseEquiv f₀ f₀_cross ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ω ∈ reciprocalLattice Λ,
      spectrogramDiffSq planarGaussianLp f₀ f₀_cross x ω = 0 := by
  have hmain := spectrogramDiffSq_eq_zero_on_reciprocalLattice hΛ (c := finiteLatticeSeq pts w)
    ⟨(sum_single_mem_and_series 0 pts w Finset.univ).1,
      (mem_nonCollinearSeqSet_finiteLatticeSeq_iff hpts w).mpr hw⟩
  have hconj : lpConj (finiteLatticeSeq pts w) = finiteLatticeSeq pts (fun j ↦ star (w j)) := by
    apply Subtype.ext; funext v
    rw [lpConj_apply, finiteLatticeSeq_def, finiteLatticeSeq_def, lp_finset_sum_apply,
      lp_finset_sum_apply, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases h : v = pts j <;> simp [lp.single_apply, h]
  have hs1 := (sum_single_mem_and_series planarGaussianLp pts w Finset.univ).2
  have hs2 := (sum_single_mem_and_series planarGaussianLp pts (fun j ↦ star (w j)) Finset.univ).2
  dsimp only at hmain
  rwa [reflect_planarGaussianLp, metaplecticConjSeries_eq_metaplecticSeries_lpConj, hconj,
    finiteLatticeSeq_def, finiteLatticeSeq_def, hs1, hs2] at hmain

private lemma threeTerm_nonEquiv_and_diffSq {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsEuclidLattice Λ) {pts : Fin 3 → ↥Λ} (hpts : Function.Injective pts) :
    let f₀ := Gabor.euclidTranslateLp (pts 0).1 planarGaussianLp +
      Complex.I • Gabor.euclidTranslateLp (pts 1).1 planarGaussianLp +
      (1 + Complex.I) • Gabor.euclidTranslateLp (pts 2).1 planarGaussianLp
    let f₀_cross := Gabor.euclidTranslateLp (pts 0).1 planarGaussianLp -
      Complex.I • Gabor.euclidTranslateLp (pts 1).1 planarGaussianLp +
      (1 - Complex.I) • Gabor.euclidTranslateLp (pts 2).1 planarGaussianLp
    ¬ Gabor.LpPhaseEquiv f₀ f₀_cross ∧ ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ω ∈ reciprocalLattice Λ,
      spectrogramDiffSq planarGaussianLp f₀ f₀_cross x ω = 0 := by
  let w : Fin 3 → ℂ := ![1, Complex.I, 1 + Complex.I]
  have h := not_lpPhaseEquiv_and_spectrogramDiffSq_eq_zero_of_finiteLatticeSeq hΛ hpts
    (not_exists_line_of_one_I (w := w) (j₁ := 0) (j₂ := 1) rfl rfl)
  dsimp only at h; rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  simpa [w, sub_eq_add_neg] using h

end SpectrogramDiffAndFiniteSums

/-! ### 3. Example I: rectangular lattice errata counterexample and sharp repair -/

section Example1

/-- Shift vector `λ₁ = (0, 0)` of Example I in `ℝ^2`. -/
def example1Pt1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
/-- Shift vector `λ₂ = (1, 0)` of Example I in `ℝ^2`. -/
def example1Pt2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
/-- Shift vector `λ₃ = (0, 1)` of Example I in `ℝ^2`. -/
def example1Pt3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Literal Example I signal `f₁ = T_{(0,0)} g + i T_{(1,0)} g + (1 + i) T_{(0,1)} g`. -/
def example1LiteralF : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Gabor.euclidTranslateLp example1Pt1 planarGaussianLp +
    Complex.I • Gabor.euclidTranslateLp example1Pt2 planarGaussianLp +
    (1 + Complex.I) • Gabor.euclidTranslateLp example1Pt3 planarGaussianLp
/-- Conjugate-coefficient companion `(f₁)_× = T_{(0,0)} g - i T_{(1,0)} g + (1 - i) T_{(0,1)} g`. -/
def example1LiteralFCross : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Gabor.euclidTranslateLp example1Pt1 planarGaussianLp -
    Complex.I • Gabor.euclidTranslateLp example1Pt2 planarGaussianLp +
    (1 - Complex.I) • Gabor.euclidTranslateLp example1Pt3 planarGaussianLp

private lemma not_exists_int_eight_mul_eq_one : ¬ ∃ n : ℤ, (1 : ℝ) = 8 * (n : ℝ) := by
  rintro ⟨n, hn⟩; rcases le_or_gt n 0 with hn0 | hn1
  · have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn0; linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith

/-- Errata counterexample for literal Example I: `(1, 0), (0, 1) ∉ scaledIntLattice 2 8 = 8 ℤ^2`,
and at `ω₀ = (1/8, 0) ∈ (1/8) ℤ^2 = (8 ℤ^2)^*` one has `Q_0 f_1(ω₀) > 0`. -/
theorem example1_literal_errata_counterexample :
    (example1Pt2 ∉ scaledIntLattice 2 8 ∧ example1Pt3 ∉ scaledIntLattice 2 8) ∧
      reciprocalLattice (scaledIntLattice 2 8) = scaledIntLattice 2 (1 / 8) ∧
      WithLp.toLp 2 ![1 / 8, 0] ∈ scaledIntLattice 2 (1 / 8) ∧
      0 < spectrogramDiffSq planarGaussianLp example1LiteralF example1LiteralFCross
        0 (WithLp.toLp 2 ![1 / 8, 0]) := by
  refine ⟨⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩,
    by simpa only [one_div] using reciprocalLattice_scaledIntLattice 2 (by norm_num : (8 : ℝ) ≠ 0),
    mem_scaledIntLattice_iff.mpr ⟨![1, 0], by ext i; fin_cases i <;> simp⟩, ?_⟩
  · obtain ⟨z, hz⟩ := mem_scaledIntLattice_iff.mp h2
    exact not_exists_int_eight_mul_eq_one
      ⟨z 0, by simpa [example1Pt2] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hz⟩
  · obtain ⟨z, hz⟩ := mem_scaledIntLattice_iff.mp h3
    exact not_exists_int_eight_mul_eq_one
      ⟨z 1, by simpa [example1Pt3] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz⟩
  · let ω₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 8, 0]
    let r : ℝ := Real.exp (-1 / 2)
    let I₀ : ℝ := Real.pi / 2 * Real.exp (-Real.pi ^ 2 * ‖ω₀‖ ^ 2 / 2)
    let s : ℝ := Real.sin (Real.pi / 8); let c : ℝ := Real.cos (Real.pi / 8)
    have hr_pos : 0 < r := Real.exp_pos _
    have hI₀_pos : 0 < I₀ := mul_pos (half_pos Real.pi_pos) (Real.exp_pos _)
    have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hI := euclidStft_planarGaussianLp_self_zero_left ω₀
    have hp1 : example1Pt1 = 0 := by ext i; fin_cases i <;> simp [example1Pt1]
    have ht1 : Gabor.euclidStft planarGaussianLp
        (Gabor.euclidTranslateLp example1Pt1 planarGaussianLp) 0 ω₀ = (I₀ : ℂ) := by
      rw [hp1, Gabor.euclidTranslateLp_zero, hI]
    have ht2 : Gabor.euclidStft planarGaussianLp
        (Gabor.euclidTranslateLp example1Pt2 planarGaussianLp) 0 ω₀ =
        (r : ℂ) * ((c : ℂ) - (s : ℂ) * Complex.I) * (I₀ : ℂ) := by
      have hn : -‖example1Pt2‖ ^ 2 / 2 = -1 / 2 := by rw [norm_sq_fin_two]; simp [example1Pt2]
      have hi : ⟪example1Pt2, ω₀⟫_ℝ = 1 / 8 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [example1Pt2, ω₀]
      have ha : -Real.pi * Complex.I * ((1 / 8 : ℝ) : ℂ) =
          ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [euclidStft_translate_planarGaussianLp_zero_left, hn, hi, hI, ha, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      dsimp only [r, c, s, I₀]; ring
    have ht3 : Gabor.euclidStft planarGaussianLp
        (Gabor.euclidTranslateLp example1Pt3 planarGaussianLp) 0 ω₀ = (r : ℂ) * (I₀ : ℂ) := by
      have hn : -‖example1Pt3‖ ^ 2 / 2 = -1 / 2 := by rw [norm_sq_fin_two]; simp [example1Pt3]
      have hi : ⟪example1Pt3, ω₀⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [example1Pt3, ω₀]
      rw [euclidStft_translate_planarGaussianLp_zero_left, hn, hi, hI]; simp [r, I₀]
    have hVf : Gabor.euclidStft planarGaussianLp example1LiteralF 0 ω₀ =
        (((1 + r + r * s) * I₀ : ℝ) : ℂ) + (((r + r * c) * I₀ : ℝ) : ℂ) * Complex.I := by
      rw [example1LiteralF, Gabor.euclidStft_add_right, Gabor.euclidStft_add_right,
        Gabor.euclidStft_smul_right, Gabor.euclidStft_smul_right, ht1, ht2, ht3]
      push_cast; linear_combination ((r : ℂ) * (s : ℂ) * (I₀ : ℂ)) * Complex.I_sq.symm
    have hVfc : Gabor.euclidStft planarGaussianLp example1LiteralFCross 0 ω₀ =
        (((1 + r - r * s) * I₀ : ℝ) : ℂ) + (-(((r + r * c) * I₀ : ℝ)) : ℂ) * Complex.I := by
      rw [example1LiteralFCross, Gabor.euclidStft_add_right, Gabor.euclidStft_sub_right,
        Gabor.euclidStft_smul_right, Gabor.euclidStft_smul_right, ht1, ht2, ht3]
      push_cast; linear_combination (-((r : ℂ) * (s : ℂ) * (I₀ : ℂ))) * Complex.I_sq.symm
    have hsq : ‖Gabor.euclidStft planarGaussianLp example1LiteralF 0 ω₀‖ ^ 2 -
        ‖Gabor.euclidStft planarGaussianLp example1LiteralFCross 0 ω₀‖ ^ 2 =
        4 * (1 + r) * r * s * I₀ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, hVf, hVfc, ← Complex.ofReal_neg,
        Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]; ring
    change 0 < spectrogramDiffSq planarGaussianLp example1LiteralF example1LiteralFCross 0 ω₀
    rw [spectrogramDiffSq_apply, hsq]; exact lt_of_lt_of_le (by positivity) (le_abs_self _)

/-- Repaired Example I signal with lattice shifts `8 • λ_j ∈ 8 ℤ^2` (`(0, 0), (8, 0), (0, 8)`). -/
def example1RepairedF : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Gabor.euclidTranslateLp ((8 : ℝ) • example1Pt1) planarGaussianLp +
    Complex.I • Gabor.euclidTranslateLp ((8 : ℝ) • example1Pt2) planarGaussianLp +
    (1 + Complex.I) • Gabor.euclidTranslateLp ((8 : ℝ) • example1Pt3) planarGaussianLp
/-- Conjugate-coefficient companion of `example1RepairedF`. -/
def example1RepairedFCross : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Gabor.euclidTranslateLp ((8 : ℝ) • example1Pt1) planarGaussianLp -
    Complex.I • Gabor.euclidTranslateLp ((8 : ℝ) • example1Pt2) planarGaussianLp +
    (1 - Complex.I) • Gabor.euclidTranslateLp ((8 : ℝ) • example1Pt3) planarGaussianLp

/-- Sharp repair of Example I: scaling `λ_1, λ_2, λ_3` into `8 ℤ^2` yields `example1RepairedF ≁
example1RepairedFCross` with `spectrogramDiffSq = 0` on `(1/8) ℤ^2`. -/
theorem example1_repaired_vanishes_on_eighth_intLattice :
    (8 : ℝ) • example1Pt1 ∈ scaledIntLattice 2 8 ∧
      (8 : ℝ) • example1Pt2 ∈ scaledIntLattice 2 8 ∧
      (8 : ℝ) • example1Pt3 ∈ scaledIntLattice 2 8 ∧
      ¬ Gabor.LpPhaseEquiv example1RepairedF example1RepairedFCross ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ω ∈ scaledIntLattice 2 (1 / 8),
        spectrogramDiffSq planarGaussianLp example1RepairedF example1RepairedFCross x ω = 0 := by
  have hm1 : (8 : ℝ) • example1Pt1 ∈ scaledIntLattice 2 8 :=
    mem_scaledIntLattice_iff.mpr ⟨![0, 0], by ext i; fin_cases i <;> simp [example1Pt1]⟩
  have hm2 : (8 : ℝ) • example1Pt2 ∈ scaledIntLattice 2 8 :=
    mem_scaledIntLattice_iff.mpr ⟨![1, 0], by ext i; fin_cases i <;> simp [example1Pt2]⟩
  have hm3 : (8 : ℝ) • example1Pt3 ∈ scaledIntLattice 2 8 :=
    mem_scaledIntLattice_iff.mpr ⟨![0, 1], by ext i; fin_cases i <;> simp [example1Pt3]⟩
  let pts : Fin 3 → ↥(scaledIntLattice 2 8) :=
    ![⟨(8 : ℝ) • example1Pt1, hm1⟩, ⟨(8 : ℝ) • example1Pt2, hm2⟩, ⟨(8 : ℝ) • example1Pt3, hm3⟩]
  have hpts : Function.Injective pts := fun i j hij ↦ by
    have h0 := congrArg (fun p : ↥(scaledIntLattice 2 8) ↦ p.1 0) hij
    have h1 := congrArg (fun p : ↥(scaledIntLattice 2 8) ↦ p.1 1) hij
    fin_cases i <;> fin_cases j <;> simp [pts, example1Pt1, example1Pt2, example1Pt3] at h0 h1 ⊢
  have hgen := threeTerm_nonEquiv_and_diffSq
    (isEuclidLattice_scaledIntLattice 2 (by norm_num : (8 : ℝ) ≠ 0)) hpts
  have hrec : reciprocalLattice (scaledIntLattice 2 8) = scaledIntLattice 2 (1 / 8) := by
    simpa only [one_div] using reciprocalLattice_scaledIntLattice 2 (by norm_num : (8 : ℝ) ≠ 0)
  dsimp only [pts] at hgen; rw [hrec] at hgen
  exact ⟨hm1, hm2, hm3, by simpa [example1RepairedF, example1RepairedFCross] using hgen⟩

end Example1

/-! ### 4. Example II: scaled hexagonal lattice -/

section Example2

/-- Generating matrix `B = 5 * [[1, 0], [-1/√3, 2/√3]] ∈ GL_2(ℝ)` of Example II. -/
def example2Matrix : Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := (5 : ℝ) • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then -1 / Real.sqrt 3 else 2 / Real.sqrt 3)
  inv := (1 / 5 : ℝ) • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 / 2 else Real.sqrt 3 / 2)
  val_inv := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hs3]; ring
    · field_simp [hs3]
  inv_val := by
    have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hs3]; ring
    · field_simp [hs3]

/-- Scaled hexagonal dual generating matrix `B^{-T} = (1 / 5) * [[1, 1/2], [0, √3 / 2]]`. -/
theorem coe_dualMatrix_example2Matrix :
    (dualMatrix example2Matrix : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 5 : ℝ) • Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 1 / 2)
        else (if j = 0 then 0 else Real.sqrt 3 / 2) := by
  rw [coe_dualMatrix_eq_transpose_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [example2Matrix]

/-- First column vector `a = (5, -5 / √3)` of `example2Matrix` in `ℝ^2`. -/
def example2VecA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, -5 / Real.sqrt 3]
/-- Second column vector `b = (0, 10 / √3)` of `example2Matrix` in `ℝ^2`. -/
def example2VecB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10 / Real.sqrt 3]

private lemma example2Vec_eq_matrixAct :
    example2VecA = euclidMatrixAct example2Matrix.1 (intEuclidVec ![1, 0]) ∧
      example2VecB = euclidMatrixAct example2Matrix.1 (intEuclidVec ![0, 1]) :=
  ⟨by ext i; fin_cases i <;>
        simp [example2VecA, example2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring,
    by ext i; fin_cases i <;>
        simp [example2VecB, example2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩

/-- Membership `example2VecA ∈ matrixLattice example2Matrix`. -/
theorem example2VecA_mem_matrixLattice : example2VecA ∈ matrixLattice example2Matrix :=
  mem_matrixLattice_iff.mpr ⟨![1, 0], example2Vec_eq_matrixAct.1⟩
/-- Membership `example2VecB ∈ matrixLattice example2Matrix`. -/
theorem example2VecB_mem_matrixLattice : example2VecB ∈ matrixLattice example2Matrix :=
  mem_matrixLattice_iff.mpr ⟨![0, 1], example2Vec_eq_matrixAct.2⟩

/-- Three-term Example II signal `f₂ = T_0 g + i T_a g + (1 + i) T_b g`. -/
def example2F2 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Gabor.euclidTranslateLp 0 planarGaussianLp +
    Complex.I • Gabor.euclidTranslateLp example2VecA planarGaussianLp +
    (1 + Complex.I) • Gabor.euclidTranslateLp example2VecB planarGaussianLp
/-- Conjugate-coefficient companion `(f₂)_×` of `example2F2`. -/
def example2F2Cross : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Gabor.euclidTranslateLp 0 planarGaussianLp -
    Complex.I • Gabor.euclidTranslateLp example2VecA planarGaussianLp +
    (1 - Complex.I) • Gabor.euclidTranslateLp example2VecB planarGaussianLp
/-- Four-term Example II signal `f₃ = f₂ + (1/2 + 1/2 i) T_{a + b} g`. -/
def example2F3 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  example2F2 + (1 / 2 + (1 / 2 : ℂ) * Complex.I) •
    Gabor.euclidTranslateLp (example2VecA + example2VecB) planarGaussianLp
/-- Conjugate-coefficient companion `(f₃)_×` of `example2F3`. -/
def example2F3Cross : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  example2F2Cross + (1 / 2 - (1 / 2 : ℂ) * Complex.I) •
    Gabor.euclidTranslateLp (example2VecA + example2VecB) planarGaussianLp

private lemma example2_f2_and_f3_main :
    (¬ Gabor.LpPhaseEquiv example2F2 example2F2Cross ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      ∀ ω ∈ (matrixLattice (dualMatrix example2Matrix) : Set (EuclideanSpace ℝ (Fin 2))),
        spectrogramDiffSq planarGaussianLp example2F2 example2F2Cross x ω = 0) ∧
    (¬ Gabor.LpPhaseEquiv example2F3 example2F3Cross ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      ∀ ω ∈ (matrixLattice (dualMatrix example2Matrix) : Set (EuclideanSpace ℝ (Fin 2))),
        spectrogramDiffSq planarGaussianLp example2F3 example2F3Cross x ω = 0) := by
  let pts4 : Fin 4 → ↥(matrixLattice example2Matrix) :=
    fun k ↦ matrixLatticeEquiv example2Matrix (![![0, 0], ![1, 0], ![0, 1], ![1, 1]] k)
  have hpts4 : Function.Injective pts4 :=
    (matrixLatticeEquiv example2Matrix).injective.comp fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
      | rfl | (exfalso; have h0 := congrFun hij 0; have h1 := congrFun hij 1; simp at h0 h1)
  have hv0 : (pts4 0).1 = 0 := by
    have h0 : intEuclidVec (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> simp
    simp [pts4, h0]
  have hv1 : (pts4 1).1 = example2VecA := example2Vec_eq_matrixAct.1.symm
  have hv2 : (pts4 2).1 = example2VecB := example2Vec_eq_matrixAct.2.symm
  have hv3 : (pts4 3).1 = example2VecA + example2VecB := by
    have h11 : intEuclidVec (![1, 1] : Fin 2 → ℤ) = intEuclidVec ![1, 0] + intEuclidVec ![0, 1] :=
      by ext i; fin_cases i <;> simp
    simp [pts4, h11, euclidMatrixAct_add, ← hv1, ← hv2]
  let pts3 : Fin 3 → ↥(matrixLattice example2Matrix) := fun i ↦ pts4 (Fin.castSucc i)
  have hlat := isEuclidLattice_matrixLattice example2Matrix
  have hg2 := threeTerm_nonEquiv_and_diffSq (pts := pts3) hlat
    (hpts4.comp (Fin.castSucc_injective 3))
  have hc2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  have hf2 : Gabor.euclidTranslateLp (pts3 0).1 planarGaussianLp +
      Complex.I • Gabor.euclidTranslateLp (pts3 1).1 planarGaussianLp +
      (1 + Complex.I) • Gabor.euclidTranslateLp (pts3 2).1 planarGaussianLp = example2F2 := by
    simp [example2F2, pts3, hc2, hv0, hv1, hv2]
  have hfc2 : Gabor.euclidTranslateLp (pts3 0).1 planarGaussianLp -
      Complex.I • Gabor.euclidTranslateLp (pts3 1).1 planarGaussianLp +
      (1 - Complex.I) • Gabor.euclidTranslateLp (pts3 2).1 planarGaussianLp = example2F2Cross := by
    simp [example2F2Cross, pts3, hc2, hv0, hv1, hv2]
  let w4 : Fin 4 → ℂ := ![1, Complex.I, 1 + Complex.I, 1 / 2 + (1 / 2 : ℂ) * Complex.I]
  have hg3 := not_lpPhaseEquiv_and_spectrogramDiffSq_eq_zero_of_finiteLatticeSeq hlat hpts4
    (not_exists_line_of_one_I (w := w4) (j₁ := 0) (j₂ := 1) rfl rfl)
  have hf3 : (∑ j : Fin 4, w4 j • Gabor.euclidTranslateLp (pts4 j).1 planarGaussianLp) =
      example2F3 := by
    rw [Fin.sum_univ_four, example2F3, example2F2]; simp [w4, hv0, hv1, hv2, hv3, add_assoc]
  have hfc3 : (∑ j : Fin 4, star (w4 j) • Gabor.euclidTranslateLp (pts4 j).1 planarGaussianLp) =
      example2F3Cross := by
    rw [Fin.sum_univ_four, example2F3Cross, example2F2Cross]
    simp [w4, hv0, hv1, hv2, hv3, sub_eq_add_neg, add_assoc]
  dsimp only at hg2 hg3
  rw [hf2, hfc2, reciprocalLattice_matrixLattice] at hg2
  rw [hf3, hfc3, reciprocalLattice_matrixLattice] at hg3
  exact ⟨hg2, hg3⟩

/-- Non-equivalence `example2F2 ≁ example2F2Cross` for the 3-term hexagonal-lattice example. -/
theorem not_lpPhaseEquiv_example2F2 : ¬ Gabor.LpPhaseEquiv example2F2 example2F2Cross :=
  example2_f2_and_f3_main.1.1
/-- Non-equivalence `example2F3 ≁ example2F3Cross` for the 4-term hexagonal-lattice example. -/
theorem not_lpPhaseEquiv_example2F3 : ¬ Gabor.LpPhaseEquiv example2F3 example2F3Cross :=
  example2_f2_and_f3_main.2.1

/-- Both `spectrogramDiffSq` pairs for `example2F2` and `example2F3` vanish on the scaled hexagonal
dual lattice `matrixLattice (dualMatrix example2Matrix)`. -/
theorem spectrogramDiffSq_example2_eq_zero (x : EuclideanSpace ℝ (Fin 2))
    {ω : EuclideanSpace ℝ (Fin 2)}
    (hω : ω ∈ (matrixLattice (dualMatrix example2Matrix) : Set (EuclideanSpace ℝ (Fin 2)))) :
    spectrogramDiffSq planarGaussianLp example2F2 example2F2Cross x ω = 0 ∧
      spectrogramDiffSq planarGaussianLp example2F3 example2F3Cross x ω = 0 :=
  ⟨example2_f2_and_f3_main.1.2 x ω hω, example2_f2_and_f3_main.2.2 x ω hω⟩

end Example2

/-! ### 5. Univariate case `d = 1` and Bargmann–Fock spaces -/

section UnivariateAndFock

/-- Constructive univariate (`d = 1`) non-uniqueness on `EuclideanSpace ℝ (Fin 1)` over
`phaseLattice L` for arbitrary `g ∈ L²(ℝ^1, ℂ)` and `L ∈ GL_2(ℝ)`. -/
theorem exists_not_lpPhaseEquiv_norm_euclidStft_eq_fin_one
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧ ∀ z ∈ phaseLattice L,
        ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖ := by
  by_cases hg : g = 0
  · subst hg; refine ⟨Gabor.lpRealEquivEuclideanFinOne Gabor.gaussianWindowLp, 0, ?_, fun z _ ↦ by
      rw [Gabor.euclidStft_zero_left, Gabor.euclidStft_zero_left]⟩
    rw [Gabor.lpPhaseEquiv_iff]; rintro ⟨θ, hθ⟩; rw [smul_zero] at hθ
    have hnorm := congrArg norm hθ
    rw [Gabor.lpRealEquivEuclideanFinOne.norm_map, Gabor.norm_gaussianWindowLp, norm_zero] at hnorm
    exact one_ne_zero hnorm
  · obtain ⟨_, S, hβ_ne, _, hspec, _⟩ := exists_symplectic_fin_one_spectrogram_eq L g
    obtain ⟨⟨c, hc_fin, hc_nc⟩, -⟩ := nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear
      (by omega : 0 < 1) (isEuclidLattice_scaledIntLattice 1 (inv_ne_zero hβ_ne))
    have hRg : Gabor.euclidReflectLp g ≠ 0 := fun h0 ↦
      hg (Gabor.euclidReflectLp.injective (h0.trans (map_zero _).symm))
    exact ⟨metaplecticSeries S _ (Gabor.euclidReflectLp g) c,
      metaplecticConjSeries S _ (Gabor.euclidReflectLp g) c,
      (not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported S _ hRg hc_fin).mpr hc_nc,
      fun z hz ↦ hspec c hc_fin z hz⟩

/-- Univariate non-uniqueness (`d = 1`): for every `g ∈ L²(ℝ^1, ℂ)` and every phase-space lattice
`ℒ` (`IsPhaseLattice ℒ`), `(g, ℒ)` is not a uniqueness pair. -/
theorem not_isUniquenessPair_fin_one (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    {ℒ : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))} (hℒ : IsPhaseLattice ℒ) :
    ¬ IsUniquenessPair g ℒ := by
  obtain ⟨L, rfl⟩ := hℒ
  obtain ⟨f₁, f₂, hnot, heq⟩ := exists_not_lpPhaseEquiv_norm_euclidStft_eq_fin_one g L
  exact fun hu ↦ hnot (isUniquenessPair_iff.mp hu f₁ f₂ heq)

/-- Univariate STFT non-uniqueness on `L²(ℝ, ℂ)` (`Gabor.stft`) over `phaseLattice L`. -/
theorem exists_not_lpPhaseEquiv_norm_stft_eq_phaseLattice
    (g : Lp ℂ 2 (volume : Measure ℝ)) (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ), ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧
      ∀ p ∈ phaseLattice L, ‖Gabor.stft g f₁ (p.1 0) (p.2 0)‖ = ‖Gabor.stft g f₂ (p.1 0) (p.2 0)‖ :=
  by
  obtain ⟨u₁, u₂, hnot, heq⟩ :=
    exists_not_lpPhaseEquiv_norm_euclidStft_eq_fin_one (Gabor.lpRealEquivEuclideanFinOne g) L
  refine ⟨Gabor.lpRealEquivEuclideanFinOne.symm u₁, Gabor.lpRealEquivEuclideanFinOne.symm u₂,
    fun hpe ↦ hnot ?_, fun p hp ↦ ?_⟩
  · obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hpe
    exact Gabor.lpPhaseEquiv_iff.mpr ⟨θ, Gabor.lpRealEquivEuclideanFinOne.symm.injective
      (by simpa only [map_smul] using hθ)⟩
  · have hr : ∀ v : EuclideanSpace ℝ (Fin 1), Gabor.realEquivEuclideanFinOne (v 0) = v :=
      fun v ↦ by ext i; fin_cases i; exact Gabor.realEquivEuclideanFinOne_apply (v 0) 0
    have h1 := Gabor.euclidStft_lpRealEquivEuclideanFinOne g
      (Gabor.lpRealEquivEuclideanFinOne.symm u₁) (p.1 0) (p.2 0)
    have h2 := Gabor.euclidStft_lpRealEquivEuclideanFinOne g
      (Gabor.lpRealEquivEuclideanFinOne.symm u₂) (p.1 0) (p.2 0)
    rw [LinearIsometryEquiv.apply_symm_apply, hr, hr] at h1 h2; rw [← h1, ← h2]; exact heq p hp

/-- Exact Bargmann–STFT identity
`V_φ f (x, -ω) = exp(π i x ω - (π/2) ‖x + i ω‖^2) B_π f(x + i ω)`. -/
theorem stft_gaussianWindowLp_eq_exp_mul_bargmannTransformPi
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    Gabor.stft Gabor.gaussianWindowLp f x (-ω) =
      Complex.exp (Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) -
          (Real.pi / 2 : ℂ) * (‖(x : ℂ) + (ω : ℂ) * Complex.I‖ ^ 2 : ℂ)) *
        Gabor.bargmannTransformPi f ((x : ℂ) + (ω : ℂ) * Complex.I) := by
  let z : ℂ := (x : ℂ) + (ω : ℂ) * Complex.I
  have hid := Gabor.stft_gaussianWindowLp_mul_bargmannEta f z
  have hre : z.re = x := by simp [z]
  have him : z.im = ω := by simp [z]
  rw [hre, him] at hid; rw [← hid, Gabor.bargmannEta_apply, hre, him,
    mul_comm (Gabor.stft _ _ _ _), ← mul_assoc, ← Complex.exp_add]
  have h0 : Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) - (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ) +
      (-Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) + (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Equivalence on `ℒ ⊆ ℝ × ℝ` between equality of reflected Gaussian STFT moduli and equality of
Bargmann transform moduli. -/
theorem forall_norm_stft_gaussianWindowLp_neg_eq_iff_bargmann
    (ℒ : Set (ℝ × ℝ)) (f h : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ p ∈ ℒ, ‖Gabor.stft Gabor.gaussianWindowLp f p.1 (-p.2)‖ =
        ‖Gabor.stft Gabor.gaussianWindowLp h p.1 (-p.2)‖) ↔
      (∀ p ∈ ℒ, ‖Gabor.bargmannTransformPi f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ =
        ‖Gabor.bargmannTransformPi h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) := by
  refine forall₂_congr fun p _ ↦ ?_
  rw [stft_gaussianWindowLp_eq_exp_mul_bargmannTransformPi,
    stft_gaussianWindowLp_eq_exp_mul_bargmannTransformPi, norm_mul, norm_mul]
  exact mul_right_inj' (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))

/-- Equivalence on `Complex.BargmannFockSpace Real.pi` between `Gabor.PhaseEquiv` and unimodular
scalar proportionality `a = ν • b`. -/
theorem phaseEquiv_bargmannFockSpace_iff (a b : Complex.BargmannFockSpace Real.pi) :
    Gabor.PhaseEquiv (a : ℂ → ℂ) (b : ℂ → ℂ) ↔ ∃ ν : ℂ, ‖ν‖ = 1 ∧ a = ν • b := by
  rw [Gabor.phaseEquiv_iff]
  exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨Complex.exp (Complex.I * (θ : ℂ)),
      by rw [mul_comm, Complex.norm_exp_ofReal_mul_I], by ext z; simpa using hθ z⟩,
    fun ⟨ν, hν, hEq⟩ ↦ hEq ▸ Gabor.phaseEquiv_iff.mp
      (Gabor.phaseEquiv_of_const_mul_unit_norm hν fun z ↦ by simp)⟩

/-- Planar lattice in `ℂ` associated with `phaseLattice L ⊆ ℝ^1 × ℝ^1` under `(x, ω) ↦ x + i ω`. -/
def planarComplexLattice (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) : Set ℂ :=
  (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    (p.1 0 : ℂ) + (p.2 0 : ℂ) * Complex.I) '' phaseLattice L
theorem planarComplexLattice_def (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    planarComplexLattice L = (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      (p.1 0 : ℂ) + (p.2 0 : ℂ) * Complex.I) '' phaseLattice L := by rfl
@[simp, grind =]
theorem mem_planarComplexLattice_iff {L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ} {z : ℂ} :
    z ∈ planarComplexLattice L ↔
      ∃ p ∈ phaseLattice L, (p.1 0 : ℂ) + (p.2 0 : ℂ) * Complex.I = z := by rfl

private lemma phaseMatrixAct_freqFlip (x ω : EuclideanSpace ℝ (Fin 1)) :
    phaseMatrixAct (blockDiagGL (1 : Matrix.GeneralLinearGroup (Fin 1) ℝ)
      (scalarGL (Fin 1) (-1) (by norm_num))).1 (x, ω) = (x, -ω) := by
  simp only [coe_blockDiagGL, Units.val_one, coe_scalarGL, phaseMatrixAct_blockDiagMatrix,
    euclidMatrixAct_one, neg_one_smul]
  congr 1; ext i; fin_cases i; simp [euclidMatrixAct_def, Matrix.mulVec, dotProduct]

/-- Frequency reflection `ℒ' = {(x, -ω) : (x, ω) ∈ ℒ}` preserves `IsPhaseLattice`. -/
theorem isPhaseLattice_freqNeg
    {ℒ : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))} (hℒ : IsPhaseLattice ℒ) :
    IsPhaseLattice ((fun p ↦ (p.1, -p.2)) '' ℒ) := by
  obtain ⟨L, rfl⟩ := hℒ; refine ⟨blockDiagGL 1 (scalarGL (Fin 1) (-1) (by norm_num)) * L, ?_⟩
  rw [phaseLattice_mul_eq_image]
  exact Set.image_congr' fun ⟨x, ω⟩ ↦ (phaseMatrixAct_freqFlip x ω).symm

/-- Bargmann–Fock lattice non-uniqueness: for every `L ∈ GL_2(ℝ)` (`Fin 1 ⊕ Fin 1`), there exist
entire functions `a, b ∈ Complex.BargmannFockSpace Real.pi` with equal moduli on
`planarComplexLattice L` that are neither unimodular scalar multiples nor phase-equivalent. -/
theorem exists_bargmannFockSpace_norm_eq_not_phaseEquiv
    (L : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ) :
    ∃ a b : Complex.BargmannFockSpace Real.pi,
      (∀ z ∈ planarComplexLattice L, ‖(a : ℂ → ℂ) z‖ = ‖(b : ℂ → ℂ) z‖) ∧
        (¬ ∃ ν : ℂ, ‖ν‖ = 1 ∧ a = ν • b) ∧ ¬ Gabor.PhaseEquiv (a : ℂ → ℂ) (b : ℂ → ℂ) := by
  let J_flip : Matrix.GeneralLinearGroup (Fin 1 ⊕ Fin 1) ℝ :=
    blockDiagGL 1 (scalarGL (Fin 1) (-1) (by norm_num))
  obtain ⟨f₁, f₂, hnot, heq_flip⟩ :=
    exists_not_lpPhaseEquiv_norm_stft_eq_phaseLattice Gabor.gaussianWindowLp (J_flip * L)
  let a := Gabor.bargmannTransformPi f₁; let b := Gabor.bargmannTransformPi f₂
  have hnot_unit : ¬ ∃ ν : ℂ, ‖ν‖ = 1 ∧ a = ν • b := fun ⟨ν, hν, heq⟩ ↦
    hnot (Gabor.lpPhaseEquiv_of_const_smul_unit_norm hν
      (Gabor.bargmannTransformPi.injective (by rwa [map_smul])))
  refine ⟨a, b, ?_, hnot_unit, fun hpe ↦ hnot_unit ((phaseEquiv_bargmannFockSpace_iff a b).mp hpe)⟩
  let ℒ_real : Set (ℝ × ℝ) := (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
    (p.1 0, p.2 0)) '' phaseLattice L
  have hstft_neg : ∀ q ∈ ℒ_real, ‖Gabor.stft Gabor.gaussianWindowLp f₁ q.1 (-q.2)‖ =
      ‖Gabor.stft Gabor.gaussianWindowLp f₂ q.1 (-q.2)‖ := by
    rintro _ ⟨⟨x, ω⟩, hp, rfl⟩
    simpa [PiLp.neg_apply] using heq_flip (x, -ω)
      (by rw [phaseLattice_mul_eq_image]; exact ⟨(x, ω), hp, phaseMatrixAct_freqFlip x ω⟩)
  have hbarg := (forall_norm_stft_gaussianWindowLp_neg_eq_iff_bargmann ℒ_real f₁ f₂).mp hstft_neg
  rintro _ ⟨p, hp, rfl⟩; exact hbarg (p.1 0, p.2 0) ⟨p, hp, rfl⟩

end UnivariateAndFock

end Papers.arxiv_2207_05628
