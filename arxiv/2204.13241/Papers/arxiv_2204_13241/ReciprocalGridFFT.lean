module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import Papers.arxiv_2204_13241.GaussianSmearing
public import Papers.arxiv_2204_13241.ReciprocalLattice

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete 3D Torus FFT Evaluation, Multi-Species Deconvolution, and Grid Convergence

Formalization (under standard Lean axioms) of the $\pm 5\eta$ Particle-Mesh-Ewald (PME) Fourier
truncation bound, single- and multi-species discrete 3D torus FFT evaluation and exact
kernel-FFT deconvolution, strict discrepancy against analytic Gaussian form-factor division on
discrete grids, and off-grid $N_{\mathrm{grid}} \to \infty$ convergence on cubic lattices in
`namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B. Cooper, Hui Wang,
Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon Correlation
Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Sections 3.2 and 4.2).

## Main declarations

- **PME $\pm 5\eta$ specialization**:
  `norm_spatialFourierTransform_smearedAtomicDensity_sub_le_five_sigma`.
- **Single-species discrete 3D torus FFT**: `gridPosition`, `gridPosition_def`,
  `gridPosition_apply`, `gridWavevector`, `gridWavevector_def`, `gridWavevector_apply`,
  `gridWavevector_mem_reciprocalLattice`, `discreteSmearedDensity`, `discreteSmearedDensity_def`,
  `discreteSmearedDensity_apply`, `fftDeconvolvedStructureFactor`,
  `fftDeconvolvedStructureFactor_def`, `fftDeconvolvedIntensity`, `fftDeconvolvedIntensity_def`,
  `piDFT_discreteSmearedDensity`, `fftDeconvolvedStructureFactor_eq_pureStructureFactor`,
  `fftDeconvolvedIntensity_eq_scatteringIntensity`.
- **Multi-species discrete 3D torus FFT**: `discreteSpeciesSmearedDensity`,
  `discreteSpeciesSmearedDensity_def`, `discreteSpeciesSmearedDensity_apply`,
  `piDFT_discreteSpeciesSmearedDensity`, `fftDeconvolvedMultiSpeciesAmplitude`,
  `fftDeconvolvedMultiSpeciesAmplitude_def`, `fftDeconvolvedMultiSpeciesIntensity`,
  `fftDeconvolvedMultiSpeciesIntensity_def`,
  `fftDeconvolvedMultiSpeciesAmplitude_eq_electronStructureAmplitude`,
  `fftDeconvolvedMultiSpeciesIntensity_eq_scatteringIntensity`.
- **Discrete Gaussian kernel, discrepancy, and non-vacuity**: `discreteGaussianKernel`,
  `discreteGaussianKernel_def`, `discreteGaussianKernel_apply`, `discreteGaussianKernel_pos`,
  `piDFT_discreteGaussianKernel_finFour_ne_zero`, `exists_analytic_vs_kernel_fft_discrepancy`,
  `exists_multiAtom_periodicGrid_fft_witness`.
- **Off-grid $N_{\mathrm{grid}} \to \infty$ convergence**: `nearestGridNode`,
  `nearestGridNode_def`, `nearestGridNode_apply`,
  `exists_mem_cubicLattice_norm_gridPosition_nearestGridNode_sub_le`,
  `tendsto_pureStructureFactor_nearestGridNode`,
  `tendsto_fftDeconvolvedStructureFactor_nearestGridNode`,
  `tendsto_fftDeconvolvedIntensity_nearestGridNode`, `piDFT_kroneckerDelta_ne_zero`,
  `tendsto_fftDeconvolvedStructureFactor_nearestGridNode_kroneckerDelta`,
  `tendsto_fftDeconvolvedIntensity_nearestGridNode_kroneckerDelta`.

## Source correspondence

- `XPCS_paper.tex`:
  - Section 3, line 459 (multi-species extension of the FFT deconvolution algorithm).
  - Section 3.2, lines 533--538 (PME $\pm 5\eta$ truncation bound) and lines 581--615
    (, , discrete-grid $f^\eta(\bm{q})$ FFT
    deconvolution vs. analytic Gaussian division on lines 583--586, and Algorithm 2 on lines
    598--615).
  - Section 4.2, lines 656--682 (convergence of the FFT-based method to the direct method as
    $N_{\mathrm{grid}} \to \infty$ and importance of kernel-FFT deconvolution on line 682;
    `figures/validation_position.pdf`, `figures/convergence_position.pdf`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2204_13241

/-! ### 1. Particle-Mesh-Ewald (PME) $\pm 5\eta$ Truncation Bound -/

/-- Specialization of the PME cubic truncation error bound at cutoff half-width $R = 5\eta$
(`0 < η`): $\lvert p^\eta(\bm{q}) - p^{\eta,5\eta}(\bm{q}) \rvert \le 6 N \exp(-25/2)$. -/
theorem norm_spatialFourierTransform_smearedAtomicDensity_sub_le_five_sigma {N : ℕ} {η : ℝ}
    (hη : 0 < η) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) :
    ‖spatialFourierTransform (smearedAtomicDensity η r) q -
        spatialFourierTransform (truncatedSmearedAtomicDensity η (5 * η) r) q‖ ≤
      6 * (N : ℝ) * Real.exp (-25 / 2) := by
  have hbound := norm_spatialFourierTransform_smearedAtomicDensity_sub_le
    (R := 5 * η) hη (by positivity) r q
  have hexp : -(5 * η) ^ 2 / (2 * η ^ 2) = (-25 / 2 : ℝ) := by
    have hη_ne : η ≠ 0 := hη.ne'
    field_simp [hη_ne]; norm_num
  simpa [hexp] using hbound

/-! ### 2. Discrete 3D Torus FFT Formulation (Algorithm 2) and Exact Kernel-FFT Deconvolution -/

/-- Real-space position $\bm{r}_{\bm{g}} = (g_1, g_2, g_3)\,(L_{\mathrm{box}} / N_{\mathrm{grid}})$
of a discrete 3D torus grid node `g : Fin 3 → ZMod N_grid`. -/
noncomputable def gridPosition (L_box : ℝ) (N_grid : ℕ) (g : Fin 3 → ZMod N_grid) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun μ ↦ ((g μ).val : ℝ) * (L_box / (N_grid : ℝ))

theorem gridPosition_def (L_box : ℝ) (N_grid : ℕ) (g : Fin 3 → ZMod N_grid) :
    gridPosition L_box N_grid g =
      WithLp.toLp 2 fun μ ↦ ((g μ).val : ℝ) * (L_box / (N_grid : ℝ)) := by unfold gridPosition; rfl

@[simp, grind =]
theorem gridPosition_apply (L_box : ℝ) (N_grid : ℕ) (g : Fin 3 → ZMod N_grid) (μ : Fin 3) :
    gridPosition L_box N_grid g μ = ((g μ).val : ℝ) * (L_box / (N_grid : ℝ)) := by
  rw [gridPosition_def, PiLp.toLp_apply]

/-- Discretized reciprocal-lattice wavevector
$\bm{q}_{\bm{m}} = (m_1, m_2, m_3)\,(2\pi / L_{\mathrm{box}})$ for integer mode `m`. -/
noncomputable def gridWavevector (L_box : ℝ) (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun μ ↦ (m μ : ℝ) * (2 * Real.pi / L_box)

theorem gridWavevector_def (L_box : ℝ) (m : Fin 3 → ℤ) :
    gridWavevector L_box m = WithLp.toLp 2 fun μ ↦ (m μ : ℝ) * (2 * Real.pi / L_box) := by
  unfold gridWavevector; rfl

@[simp, grind =]
theorem gridWavevector_apply (L_box : ℝ) (m : Fin 3 → ℤ) (μ : Fin 3) :
    gridWavevector L_box m μ = (m μ : ℝ) * (2 * Real.pi / L_box) := by
  rw [gridWavevector_def, PiLp.toLp_apply]

/-- Every discretized grid wavevector `gridWavevector L_box m` (`L_box > 0`) lies in
`reciprocalLattice (cubicLattice L_box)`. -/
theorem gridWavevector_mem_reciprocalLattice {L_box : ℝ} (hL : 0 < L_box) (m : Fin 3 → ℤ) :
    gridWavevector L_box m ∈ reciprocalLattice (cubicLattice L_box) :=
  (mem_reciprocalLattice_cubicLattice_iff hL).mpr fun μ ↦ ⟨m μ, rfl⟩

/-- Discrete smeared atomic density field on `Fin 3 → ZMod N_grid`. -/
noncomputable def discreteSmearedDensity {N N_grid : ℕ}
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (g : Fin 3 → ZMod N_grid) : ℂ :=
  ∑ i : Fin N, (K_grid (g - g_atom i) : ℂ)

theorem discreteSmearedDensity_def {N N_grid : ℕ}
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid) :
    discreteSmearedDensity K_grid g_atom =
      fun g ↦ ∑ i : Fin N, (K_grid (g - g_atom i) : ℂ) := by unfold discreteSmearedDensity; rfl

@[simp, grind =]
theorem discreteSmearedDensity_apply {N N_grid : ℕ}
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (g : Fin 3 → ZMod N_grid) :
    discreteSmearedDensity K_grid g_atom g = ∑ i : Fin N, (K_grid (g - g_atom i) : ℂ) := by
  rw [discreteSmearedDensity_def]

/-- Discrete 3D torus FFT-deconvolved single-species structure factor at torus frequency `m`. -/
noncomputable def fftDeconvolvedStructureFactor {N N_grid : ℕ} [NeZero N_grid]
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) : ℝ :=
  ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m‖ ^ 2 /
    ((N : ℝ) * ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m‖ ^ 2)

theorem fftDeconvolvedStructureFactor_def {N N_grid : ℕ} [NeZero N_grid]
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) :
    fftDeconvolvedStructureFactor K_grid g_atom m =
      ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m‖ ^ 2 /
        ((N : ℝ) * ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m‖ ^ 2) := by
  unfold fftDeconvolvedStructureFactor; rfl

/-- Discrete 3D torus FFT-deconvolved diffracted X-ray intensity at torus frequency `m`. -/
noncomputable def fftDeconvolvedIntensity {N N_grid : ℕ} [NeZero N_grid]
    (f₀ : ℝ) (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) : ℝ :=
  (f₀ ^ 2 / ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m‖ ^ 2) *
    ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m‖ ^ 2

theorem fftDeconvolvedIntensity_def {N N_grid : ℕ} [NeZero N_grid]
    (f₀ : ℝ) (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ZMod N_grid) :
    fftDeconvolvedIntensity f₀ K_grid g_atom m =
      (f₀ ^ 2 / ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m‖ ^ 2) *
        ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m‖ ^ 2 := by
  unfold fftDeconvolvedIntensity; rfl

private lemma piDFT_finset_sum {α : Type*} {N_grid : ℕ} [NeZero N_grid]
    (s : Finset α) (F : α → (Fin 3 → ZMod N_grid) → ℂ) (m : Fin 3 → ZMod N_grid) :
    ZMod.piDFT (fun g ↦ ∑ i ∈ s, F i g) m = ∑ i ∈ s, ZMod.piDFT (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => have h0 : (fun _ : Fin 3 → ZMod N_grid ↦ (0 : ℂ)) = 0 := rfl; simp [h0]
  | @insert a s ha ih =>
    have hsplit : (fun g : Fin 3 → ZMod N_grid ↦ ∑ i ∈ insert a s, F i g) =
        F a + fun g ↦ ∑ i ∈ s, F i g := by ext g; simp [Finset.sum_insert ha]
    rw [hsplit, ZMod.piDFT_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma star_piAddChar_eq_grid_phase {L_box : ℝ} (hL : 0 < L_box)
    {N_grid : ℕ} [NeZero N_grid] (m : Fin 3 → ℤ) (g : Fin 3 → ZMod N_grid) :
    star (ZMod.piAddChar N_grid (fun μ ↦ (m μ : ZMod N_grid)) g) =
      Complex.exp
        (-Complex.I * ↑(inner ℝ (gridWavevector L_box m) (gridPosition L_box N_grid g))) := by
  have hL_ne : L_box ≠ 0 := hL.ne'
  have hN_ne : (N_grid : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N_grid)
  rw [ZMod.star_piAddChar, ZMod.piAddChar_apply]
  have hdot : (-(fun μ : Fin 3 ↦ (m μ : ZMod N_grid))) ⬝ᵥ g =
      ((-(∑ μ : Fin 3, m μ * ((g μ).val : ℤ)) : ℤ) : ZMod N_grid) := by
    rw [Int.cast_neg, Int.cast_sum]
    simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hdot, ZMod.stdAddChar_coe]
  have hinner : inner ℝ (gridWavevector L_box m) (gridPosition L_box N_grid g) =
      (2 * Real.pi / (N_grid : ℝ)) * ∑ μ : Fin 3, (m μ : ℝ) * ((g μ).val : ℝ) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [gridPosition_apply, gridWavevector_apply, RCLike.inner_apply, conj_trivial]
      field_simp [hL_ne]
  rw [hinner]; congr 1; push_cast; field_simp [hN_ne]

/-- **Exact Discrete Torus Convolution-Modulation Theorem**. -/
theorem piDFT_discreteSmearedDensity {N N_grid : ℕ} [NeZero N_grid] {L_box : ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ) :
    ZMod.piDFT (discreteSmearedDensity K_grid g_atom) (fun μ ↦ (m μ : ZMod N_grid)) =
      ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) *
        atomicStructureAmplitude (fun i ↦ gridPosition L_box N_grid (g_atom i))
          (gridWavevector L_box m) := by
  let K_lp : EuclideanSpace ℂ (Fin 3 → ZMod N_grid) := WithLp.toLp 2 fun g ↦ (K_grid g : ℂ)
  have hK_coe : (⇑K_lp : (Fin 3 → ZMod N_grid) → ℂ) = fun g ↦ (K_grid g : ℂ) := rfl
  have hsum : discreteSmearedDensity K_grid g_atom =
      fun g ↦ ∑ i : Fin N, (ZMod.piTranslate (g_atom i) K_lp) g := by
    ext g; rw [discreteSmearedDensity_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (ZMod.piTranslate_apply (g_atom i) K_lp g).symm
  rw [hsum, piDFT_finset_sum, atomicStructureAmplitude_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ZMod.piDFT_piTranslate, hK_coe, star_piAddChar_eq_grid_phase hL m (g_atom i), mul_comm]

/-- **Exact FFT-to-Direct Equivalence for Structure Factor**. -/
theorem fftDeconvolvedStructureFactor_eq_pureStructureFactor {N N_grid : ℕ} [NeZero N_grid]
    {L_box : ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0) :
    fftDeconvolvedStructureFactor K_grid g_atom (fun μ ↦ (m μ : ZMod N_grid)) =
      pureStructureFactor (fun i ↦ gridPosition L_box N_grid (g_atom i))
        (gridWavevector L_box m) := by
  have hK_sq : ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hK)
  rw [fftDeconvolvedStructureFactor_def, piDFT_discreteSmearedDensity hL K_grid g_atom m,
    pureStructureFactor_def, norm_mul, mul_pow, mul_comm (N : ℝ) _,
    mul_div_mul_left _ _ hK_sq, one_div_mul_eq_div]

/-- **Exact FFT-to-Direct Equivalence for Scattering Intensity**. -/
theorem fftDeconvolvedIntensity_eq_scatteringIntensity {N N_grid : ℕ} [NeZero N_grid]
    {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (g_atom : Fin N → Fin 3 → ZMod N_grid)
    (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) :
    fftDeconvolvedIntensity f₀ K_grid g_atom (fun μ ↦ (m μ : ZMod N_grid)) =
      scatteringIntensity f (fun i ↦ gridPosition L_box N_grid (g_atom i))
        (gridWavevector L_box m) := by
  have hK_sq : ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hK)
  rw [fftDeconvolvedIntensity_def, piDFT_discreteSmearedDensity hL K_grid g_atom m,
    scatteringIntensity_eq_norm_sq, electronStructureAmplitude_const _ hf, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  field_simp [hK_sq]

/-! ### 3. Multi-Species Discrete 3D Torus FFT Deconvolution -/

/-- Species-partial discrete smeared atomic density field on `Fin 3 → ZMod N_grid`. -/
noncomputable def discreteSpeciesSmearedDensity {N N_grid : ℕ} {S : Type*} [DecidableEq S]
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S) (s : S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (g : Fin 3 → ZMod N_grid) : ℂ :=
  ∑ i : Fin N, if species i = s then (K_grid (g - g_atom i) : ℂ) else 0

theorem discreteSpeciesSmearedDensity_def {N N_grid : ℕ} {S : Type*} [DecidableEq S]
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S) (s : S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) :
    discreteSpeciesSmearedDensity K_grid species s g_atom =
      fun g ↦ ∑ i : Fin N, if species i = s then (K_grid (g - g_atom i) : ℂ) else 0 := by
  unfold discreteSpeciesSmearedDensity; rfl

@[simp, grind =]
theorem discreteSpeciesSmearedDensity_apply {N N_grid : ℕ} {S : Type*} [DecidableEq S]
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S) (s : S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (g : Fin 3 → ZMod N_grid) :
    discreteSpeciesSmearedDensity K_grid species s g_atom g =
      ∑ i : Fin N, if species i = s then (K_grid (g - g_atom i) : ℂ) else 0 := by
  rw [discreteSpeciesSmearedDensity_def]

/-- Exact 3D discrete torus DFT factorization for species-partial smeared density. -/
theorem piDFT_discreteSpeciesSmearedDensity {N N_grid : ℕ} {S : Type*} [DecidableEq S]
    [NeZero N_grid] {L_box : ℝ} (hL : 0 < L_box)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S) (s : S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ℤ) :
    ZMod.piDFT (discreteSpeciesSmearedDensity K_grid species s g_atom)
        (fun μ ↦ (m μ : ZMod N_grid)) =
      ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) *
        ∑ i : Fin N,
          if species i = s then
            Complex.exp (-Complex.I *
              ↑(inner ℝ (gridWavevector L_box m) (gridPosition L_box N_grid (g_atom i))))
          else 0 := by
  let K_lp : EuclideanSpace ℂ (Fin 3 → ZMod N_grid) := WithLp.toLp 2 fun g ↦ (K_grid g : ℂ)
  have hK_coe : (⇑K_lp : (Fin 3 → ZMod N_grid) → ℂ) = fun g ↦ (K_grid g : ℂ) := rfl
  have hsum : discreteSpeciesSmearedDensity K_grid species s g_atom =
      fun g ↦ ∑ i : Fin N,
        (if species i = s then (ZMod.piTranslate (g_atom i) K_lp) g else 0) := by
    ext g; rw [discreteSpeciesSmearedDensity_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : species i = s <;> simp [hi, ZMod.piTranslate_apply, K_lp]
  rw [hsum, piDFT_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : species i = s
  · simp only [hi, ↓reduceIte]
    have hfun : (fun g : Fin 3 → ZMod N_grid ↦ (ZMod.piTranslate (g_atom i) K_lp) g) =
        ⇑(ZMod.piTranslate (g_atom i) K_lp) := rfl
    rw [hfun, ZMod.piDFT_piTranslate, hK_coe, star_piAddChar_eq_grid_phase hL m (g_atom i),
      mul_comm]
  · simp [hi]

/-- Discrete 3D torus FFT-deconvolved multi-species electronic structure amplitude. -/
noncomputable def fftDeconvolvedMultiSpeciesAmplitude {N N_grid : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] [NeZero N_grid] (fSpec : S → ℝ)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ZMod N_grid) : ℂ :=
  ∑ s : S, (fSpec s : ℂ) *
    (ZMod.piDFT (discreteSpeciesSmearedDensity K_grid species s g_atom) m /
      ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m)

theorem fftDeconvolvedMultiSpeciesAmplitude_def {N N_grid : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] [NeZero N_grid] (fSpec : S → ℝ)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ZMod N_grid) :
    fftDeconvolvedMultiSpeciesAmplitude fSpec K_grid species g_atom m =
      ∑ s : S, (fSpec s : ℂ) *
        (ZMod.piDFT (discreteSpeciesSmearedDensity K_grid species s g_atom) m /
          ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m) := by
  unfold fftDeconvolvedMultiSpeciesAmplitude; rfl

/-- Discrete 3D torus FFT-deconvolved multi-species diffracted X-ray intensity. -/
noncomputable def fftDeconvolvedMultiSpeciesIntensity {N N_grid : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] [NeZero N_grid] (fSpec : S → ℝ)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ZMod N_grid) : ℝ :=
  ‖fftDeconvolvedMultiSpeciesAmplitude fSpec K_grid species g_atom m‖ ^ 2

theorem fftDeconvolvedMultiSpeciesIntensity_def {N N_grid : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] [NeZero N_grid] (fSpec : S → ℝ)
    (K_grid : (Fin 3 → ZMod N_grid) → ℝ) (species : Fin N → S)
    (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ZMod N_grid) :
    fftDeconvolvedMultiSpeciesIntensity fSpec K_grid species g_atom m =
      ‖fftDeconvolvedMultiSpeciesAmplitude fSpec K_grid species g_atom m‖ ^ 2 := by
  unfold fftDeconvolvedMultiSpeciesIntensity; rfl

/-- **Exact Multi-Species FFT-to-Direct Amplitude Equivalence**: dividing species-partial DFTs
by a nonzero kernel DFT recovers `electronStructureAmplitude` identically (`L_box > 0`). -/
theorem fftDeconvolvedMultiSpeciesAmplitude_eq_electronStructureAmplitude {N N_grid : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S] [NeZero N_grid] {L_box : ℝ} (hL : 0 < L_box)
    (fSpec : S → EuclideanSpace ℝ (Fin 3) → ℝ) (K_grid : (Fin 3 → ZMod N_grid) → ℝ)
    (species : Fin N → S) (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0) :
    fftDeconvolvedMultiSpeciesAmplitude (fun s ↦ fSpec s (gridWavevector L_box m))
        K_grid species g_atom (fun μ ↦ (m μ : ZMod N_grid)) =
      electronStructureAmplitude (fun i ↦ fSpec (species i))
        (fun i ↦ gridPosition L_box N_grid (g_atom i)) (gridWavevector L_box m) := by
  rw [fftDeconvolvedMultiSpeciesAmplitude_def]
  have hterm : ∀ s : S,
      (fSpec s (gridWavevector L_box m) : ℂ) *
          (ZMod.piDFT (discreteSpeciesSmearedDensity K_grid species s g_atom)
            (fun μ ↦ (m μ : ZMod N_grid)) /
            ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid))) =
        ∑ i : Fin N, if species i = s then
          (fSpec s (gridWavevector L_box m) : ℂ) *
            Complex.exp (-Complex.I *
              ↑(inner ℝ (gridWavevector L_box m) (gridPosition L_box N_grid (g_atom i))))
        else 0 := fun s ↦ by
    rw [piDFT_discreteSpeciesSmearedDensity hL K_grid species s g_atom m,
      mul_div_cancel_left₀ _ hK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : species i = s <;> simp [hi]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_comm, electronStructureAmplitude_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- **Exact Multi-Species FFT-to-Direct Intensity Equivalence**: squared modulus of the
multi-species deconvolved FFT amplitude equals `scatteringIntensity` (`L_box > 0`). -/
theorem fftDeconvolvedMultiSpeciesIntensity_eq_scatteringIntensity {N N_grid : ℕ}
    {S : Type*} [Fintype S] [DecidableEq S] [NeZero N_grid] {L_box : ℝ} (hL : 0 < L_box)
    (fSpec : S → EuclideanSpace ℝ (Fin 3) → ℝ) (K_grid : (Fin 3 → ZMod N_grid) → ℝ)
    (species : Fin N → S) (g_atom : Fin N → Fin 3 → ZMod N_grid) (m : Fin 3 → ℤ)
    (hK : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) (fun μ ↦ (m μ : ZMod N_grid)) ≠ 0) :
    fftDeconvolvedMultiSpeciesIntensity (fun s ↦ fSpec s (gridWavevector L_box m))
        K_grid species g_atom (fun μ ↦ (m μ : ZMod N_grid)) =
      scatteringIntensity (fun i ↦ fSpec (species i))
        (fun i ↦ gridPosition L_box N_grid (g_atom i)) (gridWavevector L_box m) := by
  rw [fftDeconvolvedMultiSpeciesIntensity_def,
    fftDeconvolvedMultiSpeciesAmplitude_eq_electronStructureAmplitude hL fSpec K_grid species
      g_atom m hK,
    scatteringIntensity_eq_norm_sq]

/-! ### 4. Minimum-Image Discrete Gaussian Kernel, Discrepancy, and Non-Vacuity Witness -/

/-- Minimum-image periodic 3D discrete Gaussian kernel on `Fin 3 → ZMod N_grid` with width `η`
and real-space grid spacing `δ`. -/
noncomputable def discreteGaussianKernel {N_grid : ℕ} (η δ : ℝ)
    (g : Fin 3 → ZMod N_grid) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 *
    Real.exp (-(∑ μ : Fin 3, ((min (g μ).val (N_grid - (g μ).val) : ℕ) : ℝ) ^ 2 * δ ^ 2) /
      (2 * η ^ 2))

theorem discreteGaussianKernel_def {N_grid : ℕ} (η δ : ℝ) :
    discreteGaussianKernel (N_grid := N_grid) η δ = fun g ↦
      (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 *
        Real.exp (-(∑ μ : Fin 3, ((min (g μ).val (N_grid - (g μ).val) : ℕ) : ℝ) ^ 2 * δ ^ 2) /
          (2 * η ^ 2)) := by unfold discreteGaussianKernel; rfl

@[simp, grind =]
theorem discreteGaussianKernel_apply {N_grid : ℕ} (η δ : ℝ) (g : Fin 3 → ZMod N_grid) :
    discreteGaussianKernel η δ g =
      (1 / (Real.sqrt (2 * Real.pi) * η)) ^ 3 *
        Real.exp (-(∑ μ : Fin 3, ((min (g μ).val (N_grid - (g μ).val) : ℕ) : ℝ) ^ 2 * δ ^ 2) /
          (2 * η ^ 2)) := by rw [discreteGaussianKernel_def]

/-- For `0 < η`, `discreteGaussianKernel η δ` is everywhere strictly positive on the 3D torus. -/
theorem discreteGaussianKernel_pos {N_grid : ℕ} {η : ℝ} (hη : 0 < η) (δ : ℝ)
    (g : Fin 3 → ZMod N_grid) : 0 < discreteGaussianKernel η δ g := by
  rw [discreteGaussianKernel_apply]; positivity

private lemma piDFT_discreteGaussianKernel_finFour_eq {η δ : ℝ} :
    let w : ZMod 4 → ℝ := fun s ↦ (1 / (Real.sqrt (2 * Real.pi) * η)) *
      Real.exp (-(((min s.val (4 - s.val) : ℕ) : ℝ) ^ 2 * δ ^ 2) / (2 * η ^ 2))
    ZMod.piDFT (fun g : Fin 3 → ZMod 4 ↦ (discreteGaussianKernel η δ g : ℂ)) (Pi.single 0 1) =
      (((w 0 - w 2) * (w 0 + 2 * w 1 + w 2) ^ 2 : ℝ) : ℂ) := by
  intro w
  have hprod : ∀ g : Fin 3 → ZMod 4,
      (discreteGaussianKernel η δ g : ℂ) = ∏ μ : Fin 3, (w (g μ) : ℂ) := fun g ↦ by
    rw [← Complex.ofReal_prod, discreteGaussianKernel_apply]; congr 1
    simp only [w, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  let φ : Fin 3 → ZMod 4 → ℂ :=
    fun μ s ↦ if μ = 0 then ZMod.stdAddChar (-s) * (w s : ℂ) else (w s : ℂ)
  have hdft_fact :
      ZMod.piDFT (fun g : Fin 3 → ZMod 4 ↦ (discreteGaussianKernel η δ g : ℂ)) (Pi.single 0 1) =
        (∑ s : ZMod 4, ZMod.stdAddChar (-s) * (w s : ℂ)) *
          (∑ s : ZMod 4, (w s : ℂ)) * (∑ s : ZMod 4, (w s : ℂ)) := by
    rw [ZMod.piDFT_apply_stdAddChar]
    have hterm : (∑ g : Fin 3 → ZMod 4,
          ZMod.stdAddChar (-((Pi.single 0 1 : Fin 3 → ZMod 4) ⬝ᵥ g)) *
            (discreteGaussianKernel η δ g : ℂ)) =
        ∑ g : Fin 3 → ZMod 4, ∏ μ : Fin 3, φ μ (g μ) := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hdot : (Pi.single 0 1 : Fin 3 → ZMod 4) ⬝ᵥ g = g 0 := by
        simp [dotProduct, Fin.sum_univ_three]
      rw [hdot, hprod g, Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [φ, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
      ring
    rw [hterm, ← Fintype.prod_sum φ, Fin.prod_univ_three]
    simp only [φ, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      mul_assoc]
  have hc0 : ZMod.stdAddChar (-(0 : ZMod 4)) = 1 := by simp
  have hc1 : ZMod.stdAddChar (-(1 : ZMod 4)) = -Complex.I := by
    rw [show -(1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe,
      show 2 * ↑Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
        ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hc2 : ZMod.stdAddChar (-(2 : ZMod 4)) = -1 := by
    rw [show -(2 : ZMod 4) = ((-2 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe,
      show 2 * ↑Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
        ↑(-Real.pi) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    simp
  have hc3 : ZMod.stdAddChar (-(3 : ZMod 4)) = Complex.I := by
    rw [show -(3 : ZMod 4) = ((1 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe,
      show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
        ↑(Real.pi / 2) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hw13 : w 1 = w 3 := by
    dsimp only [w]
    rw [show (1 : ZMod 4).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl,
      show min 1 (4 - 1) = 1 from rfl, show min 3 (4 - 3) = 1 from rfl]
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [hdft_fact, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hc0, hc1, hc2, hc3, hw13]
  push_cast; ring

/-- On the $4 \times 4 \times 4$ torus `Fin 3 → ZMod 4`, for `η > 0` and `δ > 0`, the DFT of
`discreteGaussianKernel η δ` at `Pi.single 0 1` is nonzero. -/
theorem piDFT_discreteGaussianKernel_finFour_ne_zero {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ZMod.piDFT (fun g : Fin 3 → ZMod 4 ↦ (discreteGaussianKernel η δ g : ℂ))
      (Pi.single 0 1) ≠ 0 := by
  let w : ZMod 4 → ℝ := fun s ↦ (1 / (Real.sqrt (2 * Real.pi) * η)) *
    Real.exp (-(((min s.val (4 - s.val) : ℕ) : ℝ) ^ 2 * δ ^ 2) / (2 * η ^ 2))
  have hw_pos : ∀ s : ZMod 4, 0 < w s := fun s ↦ by dsimp only [w]; positivity
  have hw02 : w 2 < w 0 := by
    dsimp only [w]
    rw [show (0 : ZMod 4).val = 0 from rfl, show (2 : ZMod 4).val = 2 from rfl]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
    rw [show min 0 (4 - 0) = 0 from rfl, show min 2 (4 - 2) = 2 from rfl]
    have hpos : 0 < (2 : ℝ) ^ 2 * δ ^ 2 / (2 * η ^ 2) := by positivity
    simpa [Nat.cast_zero, Nat.cast_ofNat, zero_pow, zero_mul, neg_zero, zero_div, neg_div]
      using hpos
  have hval : 0 < (w 0 - w 2) * (w 0 + 2 * w 1 + w 2) ^ 2 :=
    mul_pos (sub_pos.mpr hw02) (sq_pos_of_pos (by linarith [hw_pos 0, hw_pos 1, hw_pos 2]))
  rw [piDFT_discreteGaussianKernel_finFour_eq]
  exact Complex.ofReal_ne_zero.mpr hval.ne'

private lemma finFour_twoAtom_phases {L_box : ℝ} (hL : 0 < L_box) :
    let g_atom : Fin 2 → Fin 3 → ZMod 4 := ![0, Pi.single 0 1]
    let m : Fin 3 → ℤ := Pi.single 0 1
    let q := gridWavevector L_box m
    let r := fun i : Fin 2 ↦ gridPosition L_box 4 (g_atom i)
    Complex.exp (-Complex.I * ↑(inner ℝ q (r 0))) = 1 ∧
      Complex.exp (-Complex.I * ↑(inner ℝ q (r 1))) = -Complex.I ∧
      atomicStructureAmplitude r q = 1 - Complex.I ∧
      pureStructureFactor r q = 1 := by
  intro g_atom m q r
  have hphase0 : Complex.exp (-Complex.I * ↑(inner ℝ q (r 0))) = 1 := by
    rw [show r 0 = 0 by ext μ; simp [r, g_atom, gridPosition_apply]]; simp
  have hphase1 : Complex.exp (-Complex.I * ↑(inner ℝ q (r 1))) = -Complex.I := by
    have hinner : inner ℝ q (r 1) = Real.pi / 2 := by
      have hL_ne : L_box ≠ 0 := hL.ne'
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [q, r, g_atom, m, show (1 : ZMod 4).val = 1 from rfl, show (0 : ZMod 4).val = 0 from rfl]
      field_simp [hL_ne]; norm_num
    rw [hinner, show -Complex.I * ↑(Real.pi / 2) = ↑(-(Real.pi / 2)) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hp : atomicStructureAmplitude r q = 1 - Complex.I := by
    rw [atomicStructureAmplitude_def, Fin.sum_univ_two, hphase0, hphase1, sub_eq_add_neg]
  have hpure : pureStructureFactor r q = 1 := by
    rw [pureStructureFactor_def, hp, show ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num]
    norm_num
  exact ⟨hphase0, hphase1, hp, hpure⟩

/-- **Discrete-Grid Kernel-FFT vs. Analytic Gaussian Deconvolution Discrepancy**: there exists a
non-degenerate 2-atom grid configuration where dividing the discrete density DFT by the analytic
continuum form factor `gaussianSmearingFormFactor η q` disagrees strictly with
`pureStructureFactor`, whereas `fftDeconvolvedStructureFactor` recovers it identically. -/
theorem exists_analytic_vs_kernel_fft_discrepancy :
    ∃ (L_box η : ℝ) (g_atom : Fin 2 → Fin 3 → ZMod 4) (m : Fin 3 → ℤ),
      let q := gridWavevector L_box m
      let r := fun i ↦ gridPosition L_box 4 (g_atom i)
      let K_grid := discreteGaussianKernel (N_grid := 4) η (L_box / 4)
      let m_mod : Fin 3 → ZMod 4 := fun μ ↦ (m μ : ZMod 4)
      0 < L_box ∧ 0 < η ∧
      ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m_mod‖ ^ 2 /
          ((2 : ℝ) * gaussianSmearingFormFactor η q ^ 2) ≠ pureStructureFactor r q ∧
      fftDeconvolvedStructureFactor K_grid g_atom m_mod = pureStructureFactor r q := by
  let L_box : ℝ := 4; let η : ℝ := 1 / 10
  let g_atom : Fin 2 → Fin 3 → ZMod 4 := ![0, Pi.single 0 1]; let m : Fin 3 → ℤ := Pi.single 0 1
  let K_grid := discreteGaussianKernel (N_grid := 4) η (L_box / 4)
  let q := gridWavevector L_box m; let r := fun i : Fin 2 ↦ gridPosition L_box 4 (g_atom i)
  let m_mod : Fin 3 → ZMod 4 := fun μ ↦ (m μ : ZMod 4)
  have hL : 0 < L_box := by norm_num [L_box]
  have hη : 0 < η := by norm_num [η]
  have hm_mod : m_mod = Pi.single 0 1 := by ext μ; fin_cases μ <;> simp [m_mod, m]
  have hK_dft : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod ≠ 0 := by
    rw [hm_mod]; exact piDFT_discreteGaussianKernel_finFour_ne_zero hη (div_pos hL (by positivity))
  obtain ⟨_, _, hp, hpure⟩ := finFour_twoAtom_phases hL
  have hnorm_K_gt_one : 1 < ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod‖ := by
    let w : ZMod 4 → ℝ := fun s ↦ (1 / (Real.sqrt (2 * Real.pi) * η)) *
      Real.exp (-(((min s.val (4 - s.val) : ℕ) : ℝ) ^ 2 * (L_box / 4) ^ 2) / (2 * η ^ 2))
    have hw_pos : ∀ s : ZMod 4, 0 < w s := fun s ↦ by dsimp only [w]; positivity
    have hw0_gt : 3 < w 0 := by
      have hpi : Real.sqrt (2 * Real.pi) < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
      have hden_pos : 0 < Real.sqrt (2 * Real.pi) * η := by positivity
      have hw0_eq : w 0 = 1 / (Real.sqrt (2 * Real.pi) * η) := by
        dsimp only [w]
        rw [show (0 : ZMod 4).val = 0 from rfl, show min 0 (4 - 0) = 0 from rfl]; simp
      rw [hw0_eq, lt_div_iff₀ hden_pos]; dsimp only [η]; nlinarith
    have hw2_lt : w 2 < 1 := by
      dsimp only [w]
      rw [show (2 : ZMod 4).val = 2 from rfl, show min 2 (4 - 2) = 2 from rfl]
      have hpi : 2 < Real.sqrt (2 * Real.pi) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
      have hpref : 1 / (Real.sqrt (2 * Real.pi) * η) < 5 := by
        rw [div_lt_iff₀ (by positivity)]; dsimp only [η]; nlinarith
      have hexp_val : -(((2 : ℕ) : ℝ) ^ 2 * (L_box / 4) ^ 2) / (2 * η ^ 2) = -200 := by
        dsimp only [L_box, η]; norm_num
      have hexp_lt : Real.exp (-200 : ℝ) < 1 / 5 := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
        have hgt5 : (5 : ℝ) < Real.exp 200 := by
          have hpow : (2 : ℝ) ^ 200 ≤ Real.exp 1 ^ 200 := pow_le_pow_left₀ (by norm_num) he1.le 200
          rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
          linarith [show (5 : ℝ) < 2 ^ 200 by norm_num]
        rw [Real.exp_neg, one_div]
        exact (inv_lt_inv₀ (Real.exp_pos 200) (by norm_num)).mpr hgt5
      rw [hexp_val]; nlinarith [Real.exp_pos (-200 : ℝ)]
    have hval_gt : 1 < (w 0 - w 2) * (w 0 + 2 * w 1 + w 2) ^ 2 := by
      have h1 : 2 < w 0 - w 2 := by linarith
      have h2 : 3 < w 0 + 2 * w 1 + w 2 := by linarith [hw_pos 1, hw_pos 2]
      nlinarith
    rw [hm_mod]
    change 1 < ‖ZMod.piDFT (fun g : Fin 3 → ZMod 4 ↦ (discreteGaussianKernel η (L_box / 4) g : ℂ))
      (Pi.single 0 1)‖
    rw [piDFT_discreteGaussianKernel_finFour_eq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact hval_gt
  have hdiscrep :
      ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m_mod‖ ^ 2 /
          ((2 : ℝ) * gaussianSmearingFormFactor η q ^ 2) ≠ pureStructureFactor r q := by
    have hnum_eq : ‖ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m_mod‖ ^ 2 =
        ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod‖ ^ 2 * 2 := by
      have hft := piDFT_discreteSmearedDensity hL K_grid g_atom m
      change ZMod.piDFT (discreteSmearedDensity K_grid g_atom) m_mod =
        ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod * atomicStructureAmplitude r q at hft
      rw [hft, norm_mul, mul_pow, show ‖atomicStructureAmplitude r q‖ ^ 2 = 2 by
        rw [hp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num]
    have hfη_le : gaussianSmearingFormFactor η q ^ 2 ≤ 1 := by
      rw [gaussianSmearingFormFactor_def]
      have hle : Real.exp (-‖q‖ ^ 2 * η ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖q‖, sq_nonneg η])
      nlinarith [Real.exp_pos (-‖q‖ ^ 2 * η ^ 2 / 2)]
    have hfη_pos : 0 < gaussianSmearingFormFactor η q ^ 2 :=
      pow_pos (gaussianSmearingFormFactor_pos η q) 2
    have hratio_gt : 1 < ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod‖ ^ 2 /
        gaussianSmearingFormFactor η q ^ 2 := by
      rw [lt_div_iff₀ hfη_pos, one_mul]
      exact lt_of_le_of_lt hfη_le (by nlinarith)
    rw [hnum_eq, hpure]
    have hsimp : ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod‖ ^ 2 * 2 /
        ((2 : ℝ) * gaussianSmearingFormFactor η q ^ 2) =
        ‖ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod‖ ^ 2 /
          gaussianSmearingFormFactor η q ^ 2 := by ring
    rw [hsimp]; exact hratio_gt.ne'
  refine ⟨L_box, η, g_atom, m, hL, hη, hdiscrep,
    fftDeconvolvedStructureFactor_eq_pureStructureFactor hL K_grid g_atom m hK_dft⟩

/-- **Intended-Domain Multi-Atom 3D Periodic Grid Non-Vacuity Theorem**: for every `L_box > 0`
and `η > 0`, there exists a non-degenerate 2-atom configuration on the $4 \times 4 \times 4$ 3D
periodic grid with exact agreement between discrete torus FFT estimators and direct evaluation. -/
theorem exists_multiAtom_periodicGrid_fft_witness {L_box η : ℝ} (hL : 0 < L_box) (hη : 0 < η) :
    ∃ (g_atom : Fin 2 → Fin 3 → ZMod 4) (m : Fin 3 → ℤ)
      (K_grid : (Fin 3 → ZMod 4) → ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ) (f₀ : ℝ),
      let q := gridWavevector L_box m
      let r := fun i ↦ gridPosition L_box 4 (g_atom i)
      let m_mod : Fin 3 → ZMod 4 := fun μ ↦ (m μ : ZMod 4)
      q ≠ 0 ∧ q ∈ reciprocalLattice (cubicLattice L_box) ∧
      Complex.exp (-Complex.I * ↑(inner ℝ q (r 0))) ≠
        Complex.exp (-Complex.I * ↑(inner ℝ q (r 1))) ∧
      (∀ g, 0 < K_grid g) ∧ ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod ≠ 0 ∧
      (∀ i, f i q = f₀) ∧ 0 < pureStructureFactor r q ∧ 0 < scatteringIntensity f r q ∧
      fftDeconvolvedStructureFactor K_grid g_atom m_mod = pureStructureFactor r q ∧
      fftDeconvolvedIntensity f₀ K_grid g_atom m_mod = scatteringIntensity f r q := by
  let g_atom : Fin 2 → Fin 3 → ZMod 4 := ![0, Pi.single 0 1]; let m : Fin 3 → ℤ := Pi.single 0 1
  let K_grid := discreteGaussianKernel (N_grid := 4) η (L_box / 4)
  let fAtom := gaussianSumFormFactor (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) 1
  let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ fAtom
  let q := gridWavevector L_box m; let r := fun i : Fin 2 ↦ gridPosition L_box 4 (g_atom i)
  let m_mod : Fin 3 → ZMod 4 := fun μ ↦ (m μ : ZMod 4)
  have hm_mod : m_mod = Pi.single 0 1 := by ext μ; fin_cases μ <;> simp [m_mod, m]
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hq0
    simp only [q, m, gridWavevector_apply, Pi.single_eq_same, Int.cast_one, one_mul,
      PiLp.zero_apply] at h0
    linarith [div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hL]
  obtain ⟨hphase0, hphase1, _, hpure⟩ := finFour_twoAtom_phases hL
  have hphase_ne : Complex.exp (-Complex.I * ↑(inner ℝ q (r 0))) ≠
      Complex.exp (-Complex.I * ↑(inner ℝ q (r 1))) := by
    rw [hphase0, hphase1]; intro heq; simpa using congrArg Complex.re heq
  have hf₀_pos : 0 < fAtom q :=
    gaussianSumFormFactor_pos (fun _ ↦ 1) zero_lt_one (fun _ ↦ zero_le_one) q
  have hK_dft : ZMod.piDFT (fun g ↦ (K_grid g : ℂ)) m_mod ≠ 0 := by
    rw [hm_mod]; exact piDFT_discreteGaussianKernel_finFour_ne_zero hη (div_pos hL (by positivity))
  have hI_pos : 0 < scatteringIntensity f r q := by
    rw [scatteringIntensity_eq_mul_pureStructureFactor (by decide : 0 < 2) r fun _ ↦ rfl, hpure]
    positivity
  refine ⟨g_atom, m, K_grid, f, fAtom q, hq_ne, gridWavevector_mem_reciprocalLattice hL m,
    hphase_ne, discreteGaussianKernel_pos hη (L_box / 4), hK_dft, fun _ ↦ rfl,
    by rw [hpure]; exact zero_lt_one, hI_pos,
    fftDeconvolvedStructureFactor_eq_pureStructureFactor hL K_grid g_atom m hK_dft,
    fftDeconvolvedIntensity_eq_scatteringIntensity hL K_grid g_atom m hK_dft (fun _ ↦ rfl)⟩

/-! ### 5. Off-Grid $N_{\mathrm{grid}} \to \infty$ Convergence on Cubic Lattices -/

/-- Nearest discrete 3D torus grid node assigned by coordinatewise floor discretization
$\lfloor x_\mu / (L_{\mathrm{box}} / N_{\mathrm{grid}}) \rfloor \bmod N_{\mathrm{grid}}$. -/
noncomputable def nearestGridNode (L_box : ℝ) (N_grid : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    Fin 3 → ZMod N_grid :=
  fun μ ↦ (Int.floor (x μ / (L_box / (N_grid : ℝ))) : ZMod N_grid)

theorem nearestGridNode_def (L_box : ℝ) (N_grid : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    nearestGridNode L_box N_grid x =
      fun μ ↦ (Int.floor (x μ / (L_box / (N_grid : ℝ))) : ZMod N_grid) := by
  unfold nearestGridNode; rfl

@[simp, grind =]
theorem nearestGridNode_apply (L_box : ℝ) (N_grid : ℕ) (x : EuclideanSpace ℝ (Fin 3))
    (μ : Fin 3) :
    nearestGridNode L_box N_grid x μ =
      (Int.floor (x μ / (L_box / (N_grid : ℝ))) : ZMod N_grid) := by rw [nearestGridNode_def]

/-- Every point `x : EuclideanSpace ℝ (Fin 3)` lies within Euclidean distance
`Real.sqrt 3 * (L_box / N_grid)` of a periodic cubic-lattice image of `nearestGridNode`. -/
theorem exists_mem_cubicLattice_norm_gridPosition_nearestGridNode_sub_le
    {L_box : ℝ} (hL : 0 < L_box) {N_grid : ℕ} (hN : 0 < N_grid)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ R ∈ cubicLattice L_box,
      ‖gridPosition L_box N_grid (nearestGridNode L_box N_grid x) + R - x‖ ≤
        Real.sqrt 3 * (L_box / (N_grid : ℝ)) := by
  have : NeZero N_grid := ⟨hN.ne'⟩
  let δ : ℝ := L_box / (N_grid : ℝ)
  have hδ : 0 < δ := div_pos hL (Nat.cast_pos.mpr hN)
  let k : Fin 3 → ℤ := fun μ ↦ Int.floor (x μ / δ)
  let qn : Fin 3 → ℤ := fun μ ↦ k μ / (N_grid : ℤ)
  let R : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun μ ↦ (qn μ : ℝ) * L_box
  have hR_mem : R ∈ cubicLattice L_box := mem_cubicLattice_iff.mpr fun μ ↦ ⟨qn μ, rfl⟩
  have hcomp_eq : ∀ μ : Fin 3,
      (gridPosition L_box N_grid (nearestGridNode L_box N_grid x) + R - x) μ =
        (k μ : ℝ) * δ - x μ := fun μ ↦ by
    have hZ : (((k μ : ZMod N_grid).val : ℤ) + qn μ * (N_grid : ℤ)) = k μ := by
      rw [ZMod.val_intCast]; simpa [qn, mul_comm] using Int.emod_add_mul_ediv (k μ) (N_grid : ℤ)
    have hRreal : ((k μ : ZMod N_grid).val : ℝ) * δ + (qn μ : ℝ) * L_box = (k μ : ℝ) * δ := by
      have hN_ne : (N_grid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hZ_real : (((k μ : ZMod N_grid).val : ℝ) + (qn μ : ℝ) * (N_grid : ℝ)) = (k μ : ℝ) := by
        exact_mod_cast hZ
      calc ((k μ : ZMod N_grid).val : ℝ) * δ + (qn μ : ℝ) * L_box
          = (((k μ : ZMod N_grid).val : ℝ) + (qn μ : ℝ) * (N_grid : ℝ)) * δ := by
            dsimp only [δ]; field_simp [hN_ne]
        _ = (k μ : ℝ) * δ := by rw [hZ_real]
    simp only [PiLp.sub_apply, PiLp.add_apply, gridPosition_apply, nearestGridNode_apply]
    change (((k μ : ZMod N_grid).val : ℝ) * δ + (qn μ : ℝ) * L_box) - x μ = (k μ : ℝ) * δ - x μ
    rw [hRreal]
  have hcomp_abs : ∀ μ : Fin 3,
      |(gridPosition L_box N_grid (nearestGridNode L_box N_grid x) + R - x) μ| ≤ δ := fun μ ↦ by
    rw [hcomp_eq μ]
    have hlo : (k μ : ℝ) * δ ≤ x μ := (le_div_iff₀ hδ).mp (Int.floor_le (x μ / δ))
    have hhi : x μ < ((k μ : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x μ / δ))
    rw [abs_le]; constructor <;> linarith
  have hsq : ‖gridPosition L_box N_grid (nearestGridNode L_box N_grid x) + R - x‖ ^ 2 ≤
      (Real.sqrt 3 * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_le :
        (∑ μ : Fin 3,
            ‖(gridPosition L_box N_grid (nearestGridNode L_box N_grid x) + R - x) μ‖ ^ 2) ≤
          ∑ _μ : Fin 3, δ ^ 2 := by
      refine Finset.sum_le_sum fun μ _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      have hle := abs_le.mp (hcomp_abs μ)
      exact sq_le_sq' hle.1 hle.2
    have h3 : (∑ _μ : Fin 3, δ ^ 2) = (Real.sqrt 3 * δ) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact hsum_le.trans_eq h3
  exact ⟨R, hR_mem, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq⟩

private lemma tendsto_finset_sum_complex {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {c : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_atomicStructureAmplitude_nearestGridNode {N : ℕ} {L_box : ℝ} (hL : 0 < L_box)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ) :
    Tendsto
      (fun N_grid : ℕ ↦
        atomicStructureAmplitude
          (fun i ↦ gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i)))
          (gridWavevector L_box m))
      atTop (nhds (atomicStructureAmplitude r (gridWavevector L_box m))) := by
  let q := gridWavevector L_box m
  have hq : q ∈ reciprocalLattice (cubicLattice L_box) := gridWavevector_mem_reciprocalLattice hL m
  have hterm : ∀ i : Fin N,
      Tendsto
        (fun N_grid : ℕ ↦
          Complex.exp (-Complex.I *
            ↑(inner ℝ q (gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i))))))
        atTop (nhds (Complex.exp (-Complex.I * ↑(inner ℝ q (r i))))) := fun i ↦ by
    have hcont : ContinuousAt
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (-Complex.I * ↑(inner ℝ q y))) (r i) :=
      ((Complex.continuous_ofReal.comp (continuous_inner.comp
        (continuous_const.prodMk continuous_id))).const_mul (-Complex.I)).cexp.continuousAt
    let ySeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦
      if hn : 0 < n then
        Classical.choose
          (exists_mem_cubicLattice_norm_gridPosition_nearestGridNode_sub_le hL hn (r i)) +
          gridPosition L_box n (nearestGridNode L_box n (r i))
      else r i
    have hy_tend : Tendsto ySeq atTop (nhds (r i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun n : ℕ ↦ Real.sqrt 3 * (L_box / (n : ℝ)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
        dsimp only [ySeq]; rw [dite_eq_left hn, add_comm]
        exact (Classical.choose_spec
          (exists_mem_cubicLattice_norm_gridPosition_nearestGridNode_sub_le hL hn (r i))).2
      · simpa [mul_zero] using (tendsto_const_div_atTop_nhds_zero_nat L_box).const_mul (Real.sqrt 3)
    have hev_eq : (fun n : ℕ ↦
        Complex.exp (-Complex.I *
          ↑(inner ℝ q (gridPosition L_box n (nearestGridNode L_box n (r i)))))) =ᶠ[atTop]
        fun n ↦ Complex.exp (-Complex.I * ↑(inner ℝ q (ySeq n))) := by
      refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
      dsimp only [ySeq]; rw [dite_eq_left hn, add_comm]
      exact (exp_neg_I_mul_inner_add_of_mem_reciprocalLattice hq
        (Classical.choose_spec
          (exists_mem_cubicLattice_norm_gridPosition_nearestGridNode_sub_le hL hn (r i))).1
        (gridPosition L_box n (nearestGridNode L_box n (r i)))).symm
    exact (hcont.tendsto.comp hy_tend).congr' hev_eq.symm
  simp_rw [atomicStructureAmplitude_def]
  exact tendsto_finset_sum_complex Finset.univ fun i _ ↦ hterm i

/-- As `N_grid → ∞`, the nearest-grid-node discretized `pureStructureFactor` converges to the
exact off-grid `pureStructureFactor` at every reciprocal wavevector `gridWavevector L_box m`. -/
theorem tendsto_pureStructureFactor_nearestGridNode {N : ℕ} {L_box : ℝ} (hL : 0 < L_box)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ) :
    Tendsto
      (fun N_grid : ℕ ↦
        pureStructureFactor
          (fun i ↦ gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i)))
          (gridWavevector L_box m))
      atTop (nhds (pureStructureFactor r (gridWavevector L_box m))) := by
  have hnorm_sq : Tendsto
      (fun N_grid : ℕ ↦
        ‖atomicStructureAmplitude
          (fun i ↦ gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i)))
          (gridWavevector L_box m)‖ ^ 2)
      atTop (nhds (‖atomicStructureAmplitude r (gridWavevector L_box m)‖ ^ 2)) :=
    ((tendsto_atomicStructureAmplitude_nearestGridNode hL r m).norm).pow 2
  simpa [pureStructureFactor_def] using hnorm_sq.const_mul (1 / (N : ℝ))

/-- As `N_grid → ∞`, `fftDeconvolvedStructureFactor` on `nearestGridNode` converges to the exact
off-grid `pureStructureFactor` for any kernel sequence with nonzero DFT at mode `m`. -/
theorem tendsto_fftDeconvolvedStructureFactor_nearestGridNode {N : ℕ} {L_box : ℝ} (hL : 0 < L_box)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ)
    (K_grid : (N_grid : ℕ) → [NeZero N_grid] → (Fin 3 → ZMod N_grid) → ℝ)
    (hK : ∀ n : ℕ, [NeZero n] →
      ZMod.piDFT (fun g ↦ (K_grid n g : ℂ)) (fun μ ↦ (m μ : ZMod n)) ≠ 0) :
    Tendsto
      (fun N_grid : ℕ ↦
        if hn : N_grid = 0 then 0 else
          have : NeZero N_grid := ⟨hn⟩
          fftDeconvolvedStructureFactor (K_grid N_grid)
            (fun i ↦ nearestGridNode L_box N_grid (r i)) (fun μ ↦ (m μ : ZMod N_grid)))
      atTop (nhds (pureStructureFactor r (gridWavevector L_box m))) := by
  have hev : (fun N_grid : ℕ ↦
      if hn : N_grid = 0 then 0 else
        have : NeZero N_grid := ⟨hn⟩
        fftDeconvolvedStructureFactor (K_grid N_grid)
          (fun i ↦ nearestGridNode L_box N_grid (r i)) (fun μ ↦ (m μ : ZMod N_grid))) =ᶠ[atTop]
      fun N_grid : ℕ ↦
        pureStructureFactor
          (fun i ↦ gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i)))
          (gridWavevector L_box m) := by
    refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hn_ne : n ≠ 0 := hn.ne'
    have : NeZero n := ⟨hn_ne⟩
    simp only [hn_ne, ↓reduceDIte]
    exact fftDeconvolvedStructureFactor_eq_pureStructureFactor hL (K_grid n)
      (fun i ↦ nearestGridNode L_box n (r i)) m (hK n)
  exact (tendsto_pureStructureFactor_nearestGridNode hL r m).congr' hev.symm

/-- As `N_grid → ∞`, `fftDeconvolvedIntensity` on `nearestGridNode` converges to the exact
off-grid `scatteringIntensity` for any kernel sequence with nonzero DFT at mode `m`. -/
theorem tendsto_fftDeconvolvedIntensity_nearestGridNode {N : ℕ} {L_box f₀ : ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ)
    (K_grid : (N_grid : ℕ) → [NeZero N_grid] → (Fin 3 → ZMod N_grid) → ℝ)
    (hK : ∀ n : ℕ, [NeZero n] →
      ZMod.piDFT (fun g ↦ (K_grid n g : ℂ)) (fun μ ↦ (m μ : ZMod n)) ≠ 0)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) :
    Tendsto
      (fun N_grid : ℕ ↦
        if hn : N_grid = 0 then 0 else
          have : NeZero N_grid := ⟨hn⟩
          fftDeconvolvedIntensity f₀ (K_grid N_grid)
            (fun i ↦ nearestGridNode L_box N_grid (r i)) (fun μ ↦ (m μ : ZMod N_grid)))
      atTop (nhds (scatteringIntensity f r (gridWavevector L_box m))) := by
  have hnorm_sq : Tendsto
      (fun N_grid : ℕ ↦
        f₀ ^ 2 * ‖atomicStructureAmplitude
          (fun i ↦ gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i)))
          (gridWavevector L_box m)‖ ^ 2)
      atTop (nhds (f₀ ^ 2 * ‖atomicStructureAmplitude r (gridWavevector L_box m)‖ ^ 2)) :=
    (((tendsto_atomicStructureAmplitude_nearestGridNode hL r m).norm).pow 2).const_mul (f₀ ^ 2)
  have hI_lim : f₀ ^ 2 * ‖atomicStructureAmplitude r (gridWavevector L_box m)‖ ^ 2 =
      scatteringIntensity f r (gridWavevector L_box m) := by
    rw [scatteringIntensity_eq_norm_sq, electronStructureAmplitude_const r hf, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hI_lim] at hnorm_sq
  have hev : (fun N_grid : ℕ ↦
      if hn : N_grid = 0 then 0 else
        have : NeZero N_grid := ⟨hn⟩
        fftDeconvolvedIntensity f₀ (K_grid N_grid)
          (fun i ↦ nearestGridNode L_box N_grid (r i)) (fun μ ↦ (m μ : ZMod N_grid))) =ᶠ[atTop]
      fun N_grid : ℕ ↦
        f₀ ^ 2 * ‖atomicStructureAmplitude
          (fun i ↦ gridPosition L_box N_grid (nearestGridNode L_box N_grid (r i)))
          (gridWavevector L_box m)‖ ^ 2 := by
    refine (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hn_ne : n ≠ 0 := hn.ne'
    have : NeZero n := ⟨hn_ne⟩
    simp only [hn_ne, ↓reduceDIte]
    rw [fftDeconvolvedIntensity_eq_scatteringIntensity hL (K_grid n)
      (fun i ↦ nearestGridNode L_box n (r i)) m (hK n) hf,
      scatteringIntensity_eq_norm_sq, electronStructureAmplitude_const _ hf, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact hnorm_sq.congr' hev.symm

/-- The discrete Kronecker-delta kernel `if g = 0 then 1 else 0` has everywhere nonzero DFT (`= 1`)
on every 3D discrete torus `Fin 3 → ZMod N_grid`. -/
theorem piDFT_kroneckerDelta_ne_zero (N_grid : ℕ) [NeZero N_grid] (m : Fin 3 → ZMod N_grid) :
    ZMod.piDFT (fun g : Fin 3 → ZMod N_grid ↦ ((if g = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) m ≠ 0 := by
  have heq : (fun g : Fin 3 → ZMod N_grid ↦ ((if g = 0 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      ⇑(EuclideanSpace.basisFun (Fin 3 → ZMod N_grid) ℂ 0) := by
    ext g; by_cases hg : g = 0 <;> simp [hg, EuclideanSpace.basisFun_apply]
  rw [heq, ZMod.piDFT_basisFun_zero]; exact one_ne_zero

/-- Zero-kernel-hypothesis convergence of `fftDeconvolvedStructureFactor` on `nearestGridNode`
instantiated with the discrete Kronecker-delta kernel. -/
theorem tendsto_fftDeconvolvedStructureFactor_nearestGridNode_kroneckerDelta {N : ℕ}
    {L_box : ℝ} (hL : 0 < L_box) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ) :
    Tendsto
      (fun N_grid : ℕ ↦
        if hn : N_grid = 0 then 0 else
          have : NeZero N_grid := ⟨hn⟩
          fftDeconvolvedStructureFactor (fun g : Fin 3 → ZMod N_grid ↦ if g = 0 then 1 else 0)
            (fun i ↦ nearestGridNode L_box N_grid (r i)) (fun μ ↦ (m μ : ZMod N_grid)))
      atTop (nhds (pureStructureFactor r (gridWavevector L_box m))) :=
  tendsto_fftDeconvolvedStructureFactor_nearestGridNode hL r m
    (fun _ _ g ↦ if g = 0 then 1 else 0) (fun n _ ↦ piDFT_kroneckerDelta_ne_zero n _)

/-- Zero-kernel-hypothesis convergence of `fftDeconvolvedIntensity` on `nearestGridNode`
instantiated with the discrete Kronecker-delta kernel. -/
theorem tendsto_fftDeconvolvedIntensity_nearestGridNode_kroneckerDelta {N : ℕ}
    {L_box f₀ : ℝ} {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} (hL : 0 < L_box)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 3 → ℤ)
    (hf : ∀ i : Fin N, f i (gridWavevector L_box m) = f₀) :
    Tendsto
      (fun N_grid : ℕ ↦
        if hn : N_grid = 0 then 0 else
          have : NeZero N_grid := ⟨hn⟩
          fftDeconvolvedIntensity f₀ (fun g : Fin 3 → ZMod N_grid ↦ if g = 0 then 1 else 0)
            (fun i ↦ nearestGridNode L_box N_grid (r i)) (fun μ ↦ (m μ : ZMod N_grid)))
      atTop (nhds (scatteringIntensity f r (gridWavevector L_box m))) :=
  tendsto_fftDeconvolvedIntensity_nearestGridNode hL r m
    (fun _ _ g ↦ if g = 0 then 1 else 0) (fun n _ ↦ piDFT_kroneckerDelta_ne_zero n _) hf

end Papers.arxiv_2204_13241
