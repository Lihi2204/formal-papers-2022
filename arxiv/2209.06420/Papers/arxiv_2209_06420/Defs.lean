module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaditya V. Rangan, Leslie Greengard,
   "Robust ab initio solution of the cryo-EM reconstruction problem at low resolution with small
   data sets", arXiv:2209.06420, https://arxiv.org/abs/2209.06420. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FourierBessel
public import PaperLib.Geometry.Euclidean.EulerAngles

/-!
# Core Cryo-EM Fourier, Template, Correlation, Rank, and Principal-Mode Definitions

This module defines the shared mathematical objects of Rangan and Greengard (`arXiv:2209.06420v2`)
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved under standard Lean axioms:

* **2D image symmetries, discretization, and bandlimited inner products**:
  planar rotation `rotateImage2D`, spatial shift `translateImage2D`, Fourier translation kernel
  `fourierTranslationKernel` and shift phase `fourierShiftPhase`, frequency disk `freqDisk2D`,
  pixel-averaged samples `pixelAvgSample`, midpoint discrete Fourier sum `discreteFourier2D`,
  trapezoidal Fourier–Bessel sum `trapezoidalFBCoeff`, and spatial/bandlimited inner products
  `spatialInner2D`, `bandlimitedInner2D`, `imageAlignInnerSpatial`, `imageAlignInnerBandlimited`.
* **3D ZYZ Euler angles, CTF-modulated slice templates, correlations, and ranks**:
  `EulerAngles`, rotated volume `rotateVolume3D`, equatorial Fourier slice `fourierSlice2D`,
  CTF-modulated templates `ctfTemplate` and `shiftedCtfTemplate`, volumetric correlations
  `volInner`, `volCorr`, `volMaxCorr`, spherical-mask correlations `sphericalMask3D`,
  `maskedVolInner`, `maskedVolCorr`, `maskedVolMaxCorr`, image-template correlations
  `imgTemplateInner`, `imgTemplateCorr`, `viewingDirCorr`, `corrMatrix`, tie-broken rank
  permutation `sortRank`, `templateRank`, `imageRank`, and `imageQuality`.
* **Radial principal image rings, principal volume shells, and multi-mode projections**:
  `principalImageRing`, `principalVolumeShell`, `principalImageModes`, and `principalVolumeModes`.

## Main declarations

* `Papers.arxiv_2209_06420.rotateImage2D`, `Papers.arxiv_2209_06420.translateImage2D`
* `Papers.arxiv_2209_06420.fourierTranslationKernel`,
  `Papers.arxiv_2209_06420.fourierShiftPhase`
* `Papers.arxiv_2209_06420.bandlimitedInner2D`, `Papers.arxiv_2209_06420.trapezoidalFBCoeff`
* `Papers.arxiv_2209_06420.EulerAngles`, `Papers.arxiv_2209_06420.ctfTemplate`
* `Papers.arxiv_2209_06420.volMaxCorr`, `Papers.arxiv_2209_06420.maskedVolMaxCorr`
* `Papers.arxiv_2209_06420.viewingDirCorr`, `Papers.arxiv_2209_06420.sortRank`
* `Papers.arxiv_2209_06420.templateRank`, `Papers.arxiv_2209_06420.imageRank`
* `Papers.arxiv_2209_06420.principalImageRing`,
  `Papers.arxiv_2209_06420.principalVolumeShell`

## Source correspondence

* `main.tex` (`arXiv:2209.06420v2`):
  - Section `\ref{sec:correlations}` (`\label{Eq_innerprod}`, lines 457–556) and
    on-the-fly particle quality `\mathcal{Q}_j` (lines 872–875).
  - Appendix A (`\ref{sec:notation}`): `\ref{sec_Image_notation}` (`\label{eq_Ahat}`, lines
    1175–1372),
    `\ref{sec_Volume_notation}` (lines 1373–1418), `\ref{sec_Image_noise_model}` (lines 1480–1489),
    `\ref{sec_Principal_image_rings}` and multiple principal modes (`\label{eq_UfA}`, lines
    1576–1605, 1732–1752), and `\sort` rank operator (lines 2066–2072).

## Formalization notes

None in this definitions module; see `Papers/arxiv_2209_06420/README.md` (`## Formalization Notes`)
for downstream analytical statement notes verified in companion modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06420

open MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Real

/-! ### Section 1: 2D Image Symmetries, Discretization, and Bandlimited Inner Products -/

/-- Planar rotation `(ℛ(γ) ∘ A)(x) = A(R₂(γ)⁻¹ x)` of a 2D function by angle `γ`. -/
def rotateImage2D (γ : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  A (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
    (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ x)

theorem rotateImage2D_def (γ : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℂ) :
    rotateImage2D γ A = fun x ↦
      A (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ x) := by rfl

@[simp, grind =]
theorem rotateImage2D_apply (γ : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotateImage2D γ A x =
      A (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.so2Rotation γ)⁻¹ x) := by rfl

/-- Planar translation `(𝒯(δ) ∘ A)(x) = A(x - δ)` of a 2D function by shift vector `δ`. -/
def translateImage2D (δ : EuclideanSpace ℝ (Fin 2)) (A : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  A (x - δ)

theorem translateImage2D_def (δ : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) → ℂ) :
    translateImage2D δ A = fun x ↦ A (x - δ) := by rfl

@[simp, grind =]
theorem translateImage2D_apply (δ : EuclideanSpace ℝ (Fin 2))
    (A : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    translateImage2D δ A x = A (x - δ) := by rfl

/-- Fourier translation kernel `𝒯̂(δ, k) = exp(-i ⟨δ, k⟩)` associated with spatial shift `+δ`. -/
def fourierTranslationKernel (δ k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-Complex.I * (⟪δ, k⟫_ℝ : ℂ))

theorem fourierTranslationKernel_def (δ : EuclideanSpace ℝ (Fin 2)) :
    fourierTranslationKernel δ = fun k ↦ Complex.exp (-Complex.I * (⟪δ, k⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem fourierTranslationKernel_apply (δ k : EuclideanSpace ℝ (Fin 2)) :
    fourierTranslationKernel δ k = Complex.exp (-Complex.I * (⟪δ, k⟫_ℝ : ℂ)) := by rfl

/-- Fourier phase factor `𝒯(+δ, k) = exp(+i ⟨δ, k⟩)` used in template displacement notation. -/
def fourierShiftPhase (δ k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (⟪δ, k⟫_ℝ : ℂ))

theorem fourierShiftPhase_def (δ : EuclideanSpace ℝ (Fin 2)) :
    fourierShiftPhase δ = fun k ↦ Complex.exp (Complex.I * (⟪δ, k⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem fourierShiftPhase_apply (δ k : EuclideanSpace ℝ (Fin 2)) :
    fourierShiftPhase δ k = Complex.exp (Complex.I * (⟪δ, k⟫_ℝ : ℂ)) := by rfl

/-- Closed disk `Ω(K) = {x ∈ ℝ² | ‖x‖ ≤ K}` in 2D real or frequency space. -/
def freqDisk2D (K : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 K

theorem freqDisk2D_def (K : ℝ) :
    freqDisk2D K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) K := by rfl

@[simp, grind =]
theorem mem_freqDisk2D_iff (K : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    k ∈ freqDisk2D K ↔ ‖k‖ ≤ K := by
  simp [freqDisk2D]

/-- Conjugate-linear-first 2D $L^2$ inner product `⟨A, B⟩ = ∫ x, conj(A x) * B x`. -/
def spatialInner2D (A B : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), star (A x) * B x

theorem spatialInner2D_def (A B : EuclideanSpace ℝ (Fin 2) → ℂ) :
    spatialInner2D A B = ∫ x : EuclideanSpace ℝ (Fin 2), star (A x) * B x := by rfl

/-- Bandlimited 2D frequency inner product over `Ω(K)`: `∫_{‖k‖ ≤ K} conj(fA k) * fB k dk`. -/
def bandlimitedInner2D (K : ℝ) (fA fB : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  ∫ k in freqDisk2D K, star (fA k) * fB k

theorem bandlimitedInner2D_def (K : ℝ) (fA fB : EuclideanSpace ℝ (Fin 2) → ℂ) :
    bandlimitedInner2D K fA fB = ∫ k in freqDisk2D K, star (fA k) * fB k := by rfl

/-- Spatial alignment inner product `𝒳(γ, δ; A, B) = ⟨ℛ(γ) ∘ A, 𝒯(δ) ∘ B⟩`. -/
def imageAlignInnerSpatial (γ : ℝ) (δ : EuclideanSpace ℝ (Fin 2))
    (A B : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  spatialInner2D (rotateImage2D γ A) (translateImage2D δ B)

theorem imageAlignInnerSpatial_def (γ : ℝ) (δ : EuclideanSpace ℝ (Fin 2))
    (A B : EuclideanSpace ℝ (Fin 2) → ℂ) :
    imageAlignInnerSpatial γ δ A B =
      spatialInner2D (rotateImage2D γ A) (translateImage2D δ B) := by rfl

/-- Bandlimited Fourier alignment inner product `∫_{Ω(K)} conj((ℛ(γ) ∘ fA)(k)) (𝒯̂(δ,k) fB(k))`. -/
def imageAlignInnerBandlimited (K γ : ℝ) (δ : EuclideanSpace ℝ (Fin 2))
    (fA fB : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  bandlimitedInner2D K (rotateImage2D γ fA) (fun k ↦ fourierTranslationKernel δ k * fB k)

theorem imageAlignInnerBandlimited_def (K γ : ℝ) (δ : EuclideanSpace ℝ (Fin 2))
    (fA fB : EuclideanSpace ℝ (Fin 2) → ℂ) :
    imageAlignInnerBandlimited K γ δ fA fB =
      bandlimitedInner2D K (rotateImage2D γ fA)
        (fun k ↦ fourierTranslationKernel δ k * fB k) := by rfl

/-- Pixel-averaged sample `(Δx)⁻² ∫_{n₁ Δx}^{(n₁+1)Δx} ∫_{n₂ Δx}^{(n₂+1)Δx} A(x₁, x₂) dx₂ dx₁`
shifted onto `[-1, 1]²` with origin `x₀` (supporting both `[0, N Δx]²` and `[-1, 1]²` origins). -/
def pixelAvgSample (x₀ Δx : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℂ) (n₁ n₂ : ℕ) : ℂ :=
  ((Δx ^ 2 : ℝ) : ℂ)⁻¹ *
    ∫ x₁ in (x₀ + n₁ * Δx)..(x₀ + (n₁ + 1) * Δx),
      ∫ x₂ in (x₀ + n₂ * Δx)..(x₀ + (n₂ + 1) * Δx),
        A (WithLp.toLp 2 ![x₁, x₂])

theorem pixelAvgSample_def (x₀ Δx : ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℂ) (n₁ n₂ : ℕ) :
    pixelAvgSample x₀ Δx A n₁ n₂ =
      ((Δx ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ x₁ in (x₀ + n₁ * Δx)..(x₀ + (n₁ + 1) * Δx),
          ∫ x₂ in (x₀ + n₂ * Δx)..(x₀ + (n₂ + 1) * Δx),
            A (WithLp.toLp 2 ![x₁, x₂]) := by rfl

/-- Midpoint discrete Fourier sum `(Δx)² ∑_{n₂=0}^{N-1} ∑_{n₁=0}^{N-1} A_{n₁,n₂} e^{-i k·x}`. -/
def discreteFourier2D (N : ℕ) (x₀ Δx : ℝ) (samples : Fin N → Fin N → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Δx ^ 2 : ℝ) : ℂ) *
    ∑ n₂ : Fin N, ∑ n₁ : Fin N,
      samples n₁ n₂ *
        Complex.exp (-Complex.I *
          (⟪k, WithLp.toLp 2 ![x₀ + (n₁.val + (1 / 2 : ℝ)) * Δx,
              x₀ + (n₂.val + (1 / 2 : ℝ)) * Δx]⟫_ℝ : ℂ))

theorem discreteFourier2D_def (N : ℕ) (x₀ Δx : ℝ) (samples : Fin N → Fin N → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    discreteFourier2D N x₀ Δx samples k =
      ((Δx ^ 2 : ℝ) : ℂ) *
        ∑ n₂ : Fin N, ∑ n₁ : Fin N,
          samples n₁ n₂ *
            Complex.exp (-Complex.I *
              (⟪k, WithLp.toLp 2 ![x₀ + (n₁.val + (1 / 2 : ℝ)) * Δx,
                  x₀ + (n₂.val + (1 / 2 : ℝ)) * Δx]⟫_ℝ : ℂ)) := by rfl

/-- Normalized `Q`-node equispaced trapezoidal Fourier–Bessel approximation on ring radius `k`:
`Q⁻¹ ∑_{q'=0}^{Q-1} fA(polarVec2D k (2π q' / Q)) exp(-i q (2π q' / Q))` (note `(Δψ)/(2π) = 1/Q`,
while the unnormalized sum with `Δψ = 2π/Q` differs by the scalar factor `2π`). -/
def trapezoidalFBCoeff (Q : ℕ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℝ) (q : ℤ) : ℂ :=
  (Q : ℂ)⁻¹ *
    ∑ q' : Fin Q,
      fA (polarVec2D k ((q'.val : ℝ) * (2 * π / Q))) *
        Complex.exp (-Complex.I * (q : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ))

theorem trapezoidalFBCoeff_def (Q : ℕ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℝ) (q : ℤ) :
    trapezoidalFBCoeff Q fA k q =
      (Q : ℂ)⁻¹ *
        ∑ q' : Fin Q,
          fA (polarVec2D k ((q'.val : ℝ) * (2 * π / Q))) *
            Complex.exp (-Complex.I * (q : ℂ) * (((q'.val : ℝ) * (2 * π / Q) : ℝ) : ℂ)) := by rfl

/-! ### Section 2: 3D ZYZ Euler Angles, CTF Templates, Correlations, and Ranks -/

/-- ZYZ Euler angle triple `τ = (α, β, γ)` with azimuthal angle `α`, polar viewing angle `β`,
and in-plane rotation `γ`. -/
@[ext]
structure EulerAngles where
  /-- Azimuthal viewing angle `α`. -/
  α : ℝ
  /-- Polar viewing angle `β`. -/
  β : ℝ
  /-- In-plane rotation angle `γ`. -/
  γ : ℝ

/-- Zero Euler angle triple `(0, 0, 0)`. -/
instance instInhabitedEulerAngles : Inhabited EulerAngles := ⟨⟨0, 0, 0⟩⟩

/-- Canonical `SO(3)` rotation matrix `ℛ(τ) = R_z(α) R_y(β) R_z(γ)` associated with `τ`. -/
def EulerAngles.toSO3 (τ : EulerAngles) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.SpecialOrthogonalGroup.eulerZYZ τ.α τ.β τ.γ

theorem EulerAngles.toSO3_def (τ : EulerAngles) :
    τ.toSO3 = Matrix.SpecialOrthogonalGroup.eulerZYZ τ.α τ.β τ.γ := by rfl

/-- Inverse Euler angle triple `τ⁻¹ = (-γ, -β, -α)` satisfying `(τ⁻¹).toSO3 = τ.toSO3⁻¹`. -/
def EulerAngles.invAngles (τ : EulerAngles) : EulerAngles :=
  ⟨-τ.γ, -τ.β, -τ.α⟩

@[simp, grind =]
theorem EulerAngles.invAngles_α (τ : EulerAngles) : τ.invAngles.α = -τ.γ := by rfl

@[simp, grind =]
theorem EulerAngles.invAngles_β (τ : EulerAngles) : τ.invAngles.β = -τ.β := by rfl

@[simp, grind =]
theorem EulerAngles.invAngles_γ (τ : EulerAngles) : τ.invAngles.γ = -τ.α := by rfl

/-- Active rotation `(ℛ ∘ F)(k) = F(ℛ⁻¹ k)` of a 3D function by `R ∈ SO(3)`. -/
def rotateVolume3D (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹ k)

theorem rotateVolume3D_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) :
    rotateVolume3D R F = fun k ↦
      F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹ k) := by rfl

@[simp, grind =]
theorem rotateVolume3D_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 3)) :
    rotateVolume3D R F k =
      F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹ k) := by rfl

/-- Equatorial slice `(Sl̂(fF))(k) = fF(k₁, k₂, 0)` of a 3D Fourier volume. -/
def fourierSlice2D (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fF (equatorialEmbed k)

theorem fourierSlice2D_def (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    fourierSlice2D fF = fun k ↦ fF (equatorialEmbed k) := by rfl

@[simp, grind =]
theorem fourierSlice2D_apply (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    fourierSlice2D fF k = fF (equatorialEmbed k) := by rfl

/-- Centered CTF-modulated noiseless 2D Fourier template `Ŝ(R; CTF; fF)(k) =
CTF(k) · (Sl̂ ∘ ℛ(R) ∘ fF)(k)`. -/
def ctfTemplate (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ctf : EuclideanSpace ℝ (Fin 2) → ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (ctf k : ℂ) * fourierSlice2D (rotateVolume3D R fF) k

theorem ctfTemplate_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ctf : EuclideanSpace ℝ (Fin 2) → ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    ctfTemplate R ctf fF = fun k ↦ (ctf k : ℂ) * fourierSlice2D (rotateVolume3D R fF) k := by rfl

@[simp, grind =]
theorem ctfTemplate_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ctf : EuclideanSpace ℝ (Fin 2) → ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    ctfTemplate R ctf fF k = (ctf k : ℂ) * fourierSlice2D (rotateVolume3D R fF) k := by rfl

/-- Displaced CTF-modulated noiseless 2D Fourier template
`Ŝ(R, δ; CTF; fF)(k) = exp(+i ⟨δ, k⟩) · Ŝ(R; CTF; fF)(k)`. -/
def shiftedCtfTemplate (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (δ : EuclideanSpace ℝ (Fin 2)) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fourierShiftPhase δ k * ctfTemplate R ctf fF k

theorem shiftedCtfTemplate_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (δ : EuclideanSpace ℝ (Fin 2)) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    shiftedCtfTemplate R δ ctf fF =
      fun k ↦ fourierShiftPhase δ k * ctfTemplate R ctf fF k := by rfl

@[simp, grind =]
theorem shiftedCtfTemplate_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (δ : EuclideanSpace ℝ (Fin 2)) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    shiftedCtfTemplate R δ ctf fF k =
      fourierShiftPhase δ k * ctfTemplate R ctf fF k := by rfl

/-- 3D volumetric alignment inner product `𝒳(R; fF, fG) = Re ∫ conj((ℛ(R) ∘ fF)(k)) fG(k) dk`
(whose imaginary part vanishes identically on Hermitian-symmetric Fourier volumes). -/
def volInner (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (fF fG : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  (∫ k : EuclideanSpace ℝ (Fin 3), star (rotateVolume3D R fF k) * fG k).re

theorem volInner_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (fF fG : EuclideanSpace ℝ (Fin 3) → ℂ) :
    volInner R fF fG =
      (∫ k : EuclideanSpace ℝ (Fin 3), star (rotateVolume3D R fF k) * fG k).re := by rfl

/-- 3D $L^2$ norm `‖fF‖_{L²(ℝ³)} = √(∫ ‖fF(k)‖² dk)` on continuous/square-integrable volumes. -/
def volL2Norm (fF : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  Real.sqrt (∫ k : EuclideanSpace ℝ (Fin 3), ‖fF k‖ ^ 2)

theorem volL2Norm_def (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    volL2Norm fF = Real.sqrt (∫ k : EuclideanSpace ℝ (Fin 3), ‖fF k‖ ^ 2) := by rfl

/-- Normalized volumetric correlation `𝒳(R; fF, fG) / (‖fF‖ · ‖fG‖)`. -/
def volCorr (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (fF fG : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  volInner R fF fG / (volL2Norm fF * volL2Norm fG)

theorem volCorr_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (fF fG : EuclideanSpace ℝ (Fin 3) → ℂ) :
    volCorr R fF fG = volInner R fF fG / (volL2Norm fF * volL2Norm fG) := by rfl

/-- Optimal volumetric correlation `𝒵(fF, fG) = sup_{R ∈ SO(3)} volCorr R fF fG`. -/
def volMaxCorr (fF fG : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  sSup (Set.range fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ volCorr R fF fG)

theorem volMaxCorr_def (fF fG : EuclideanSpace ℝ (Fin 3) → ℂ) :
    volMaxCorr fF fG =
      sSup (Set.range fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ volCorr R fF fG) := by rfl

/-- Sharp spherical mask `G_r(x) = 1_{‖x‖ ≤ r}` in 3D real space. -/
def sphericalMask3D (rad : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) rad).indicator (fun _ ↦ (1 : ℝ)) x

theorem sphericalMask3D_def (rad : ℝ) :
    sphericalMask3D rad =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) rad).indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- Masked real-space volumetric inner product `⟨(ℛ(R) ∘ F) · G_rad, F_true⟩`. -/
def maskedVolInner (rad : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F Ftrue : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 3),
    F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹ x) *
      sphericalMask3D rad x * Ftrue x

theorem maskedVolInner_def (rad : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F Ftrue : EuclideanSpace ℝ (Fin 3) → ℝ) :
    maskedVolInner rad R F Ftrue =
      ∫ x : EuclideanSpace ℝ (Fin 3),
        F (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R⁻¹ x) *
          sphericalMask3D rad x * Ftrue x := by rfl

/-- Masked volumetric correlation `𝒳^mask / (‖F · G_rad‖ · ‖F_true‖)` in 3D real space
(note `‖(ℛ(R) ∘ F) · G_rad‖ = ‖F · G_rad‖` since `G_rad` is rotationally invariant). -/
def maskedVolCorr (rad : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F Ftrue : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  maskedVolInner rad R F Ftrue /
    (Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), (F x * sphericalMask3D rad x) ^ 2) *
      Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), Ftrue x ^ 2))

theorem maskedVolCorr_def (rad : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (F Ftrue : EuclideanSpace ℝ (Fin 3) → ℝ) :
    maskedVolCorr rad R F Ftrue =
      maskedVolInner rad R F Ftrue /
        (Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), (F x * sphericalMask3D rad x) ^ 2) *
          Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 3), Ftrue x ^ 2)) := by rfl

/-- Optimal masked volumetric correlation `𝒵^mask(F, F_true) = sup_{R ∈ SO(3)} maskedVolCorr`. -/
def maskedVolMaxCorr (rad : ℝ) (F Ftrue : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  sSup (Set.range fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ maskedVolCorr rad R F Ftrue)

theorem maskedVolMaxCorr_def (rad : ℝ) (F Ftrue : EuclideanSpace ℝ (Fin 3) → ℝ) :
    maskedVolMaxCorr rad F Ftrue =
      sSup (Set.range fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        maskedVolCorr rad R F Ftrue) := by rfl

/-- 2D $L^2$ norm `‖fA‖_{L²(ℝ²)} = √(∫ ‖fA(k)‖² dk)`. -/
def imgL2Norm (fA : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  Real.sqrt (∫ k : EuclideanSpace ℝ (Fin 2), ‖fA k‖ ^ 2)

theorem imgL2Norm_def (fA : EuclideanSpace ℝ (Fin 2) → ℂ) :
    imgL2Norm fA = Real.sqrt (∫ k : EuclideanSpace ℝ (Fin 2), ‖fA k‖ ^ 2) := by rfl

/-- Image-template inner product `𝒳(τ, δ; fA; CTF; fF) = Re ⟨Ŝ(τ; CTF; fF), 𝒯(-δ,k) ⊙ fA⟩`. -/
def imgTemplateInner (τ : EulerAngles) (δ : EuclideanSpace ℝ (Fin 2))
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  (spatialInner2D (ctfTemplate τ.toSO3 ctf fF)
    (fun k ↦ fourierTranslationKernel δ k * fA k)).re

theorem imgTemplateInner_def (τ : EulerAngles) (δ : EuclideanSpace ℝ (Fin 2))
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    imgTemplateInner τ δ fA ctf fF =
      (spatialInner2D (ctfTemplate τ.toSO3 ctf fF)
        (fun k ↦ fourierTranslationKernel δ k * fA k)).re := by rfl

/-- Normalized image-template correlation
`𝒴(τ, δ; fA; CTF; fF) = 𝒳(τ, δ; fA; CTF; fF) / (‖Ŝ(τ; CTF; fF)‖ · ‖fA‖)`. -/
def imgTemplateCorr (τ : EulerAngles) (δ : EuclideanSpace ℝ (Fin 2))
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  imgTemplateInner τ δ fA ctf fF / (imgL2Norm (ctfTemplate τ.toSO3 ctf fF) * imgL2Norm fA)

theorem imgTemplateCorr_def (τ : EulerAngles) (δ : EuclideanSpace ℝ (Fin 2))
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (ctf : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    imgTemplateCorr τ δ fA ctf fF =
      imgTemplateInner τ δ fA ctf fF /
        (imgL2Norm (ctfTemplate τ.toSO3 ctf fF) * imgL2Norm fA) := by rfl

/-- Directional correlation `𝒵(α, β; fA; CTF; fF) = sup_{γ ∈ [0,2π], ‖δ‖ ≤ δ_max} 𝒴`. -/
def viewingDirCorr (δmax α β : ℝ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ctf : EuclideanSpace ℝ (Fin 2) → ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  sSup ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      imgTemplateCorr ⟨α, β, p.1⟩ p.2 fA ctf fF) ''
    (Set.Icc 0 (2 * π) ×ˢ freqDisk2D δmax))

theorem viewingDirCorr_def (δmax α β : ℝ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ctf : EuclideanSpace ℝ (Fin 2) → ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    viewingDirCorr δmax α β fA ctf fF =
      sSup ((fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          imgTemplateCorr ⟨α, β, p.1⟩ p.2 fA ctf fF) ''
        (Set.Icc 0 (2 * π) ×ˢ freqDisk2D δmax)) := by rfl

/-- `N_S × N_A` directional correlation matrix `𝒵_{l, j} = 𝒵(α_l, β_l; fA_j; CTF_j; fF)`. -/
def corrMatrix {NS NA : ℕ} (δmax : ℝ) (dirs : Fin NS → ℝ × ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ)
    (ctf : Fin NA → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) : Matrix (Fin NS) (Fin NA) ℝ :=
  Matrix.of fun l j ↦ viewingDirCorr δmax (dirs l).1 (dirs l).2 (fA j) (ctf j) fF

@[simp, grind =]
theorem corrMatrix_apply {NS NA : ℕ} (δmax : ℝ) (dirs : Fin NS → ℝ × ℝ)
    (fA : Fin NA → EuclideanSpace ℝ (Fin 2) → ℂ)
    (ctf : Fin NA → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) (l : Fin NS) (j : Fin NA) :
    corrMatrix δmax dirs fA ctf fF l j =
      viewingDirCorr δmax (dirs l).1 (dirs l).2 (fA j) (ctf j) fF := by rfl

/-- Positive integer rank `Sort[a]_l ∈ {1, ..., L}` of entry `l` in `a : Fin L → ℝ`, with
canonical index tie-breaking so `sortRank a` is always a bijection onto `{1, ..., L}`. -/
def sortRank {L : ℕ} (a : Fin L → ℝ) (l : Fin L) : ℕ :=
  1 + (Finset.univ.filter fun l' : Fin L ↦ a l' < a l ∨ (a l' = a l ∧ l' < l)).card

theorem sortRank_def {L : ℕ} (a : Fin L → ℝ) (l : Fin L) :
    sortRank a l =
      1 + (Finset.univ.filter fun l' : Fin L ↦ a l' < a l ∨ (a l' = a l ∧ l' < l)).card := by rfl

/-- Template rank of template `l` for fixed image `j` (column-wise rank of `Z`). -/
def templateRank {NS NA : ℕ} (Z : Matrix (Fin NS) (Fin NA) ℝ) (l : Fin NS) (j : Fin NA) : ℕ :=
  sortRank (fun l' : Fin NS ↦ Z l' j) l

theorem templateRank_def {NS NA : ℕ} (Z : Matrix (Fin NS) (Fin NA) ℝ)
    (l : Fin NS) (j : Fin NA) :
    templateRank Z l j = sortRank (fun l' : Fin NS ↦ Z l' j) l := by rfl

/-- Image rank of image `j` for fixed template `l` (row-wise rank of `Z`). -/
def imageRank {NS NA : ℕ} (Z : Matrix (Fin NS) (Fin NA) ℝ) (l : Fin NS) (j : Fin NA) : ℕ :=
  sortRank (fun j' : Fin NA ↦ Z l j') j

theorem imageRank_def {NS NA : ℕ} (Z : Matrix (Fin NS) (Fin NA) ℝ)
    (l : Fin NS) (j : Fin NA) :
    imageRank Z l j = sortRank (fun j' : Fin NA ↦ Z l j') j := by rfl

/-- Image quality proxy `𝒬_j = max_t Z_{t, j}` over a nonempty template family `Fin NS`. -/
def imageQuality {NS NA : ℕ} [NeZero NS] (Z : Matrix (Fin NS) (Fin NA) ℝ) (j : Fin NA) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t : Fin NS ↦ Z t j)

theorem imageQuality_def {NS NA : ℕ} [NeZero NS]
    (Z : Matrix (Fin NS) (Fin NA) ℝ) (j : Fin NA) :
    imageQuality Z j = Finset.univ.sup' Finset.univ_nonempty (fun t : Fin NS ↦ Z t j) := by rfl

/-! ### Section 3: Principal Image Rings, Principal Volume Shells, and Multi-Mode Projections -/

/-- Principal image ring `[uᵀ fA](ψ) = ∑_{r=1}^R u_r fA(polarVec2D k_r ψ) √(w_r Δψ)`. -/
def principalImageRing {R : ℕ} (w kNodes u : Fin R → ℝ) (dpsi : ℝ)
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (ψ : ℝ) : ℂ :=
  ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * fA (polarVec2D (kNodes r) ψ)

theorem principalImageRing_def {R : ℕ} (w kNodes u : Fin R → ℝ) (dpsi : ℝ)
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) :
    principalImageRing w kNodes u dpsi fA = fun ψ ↦
      ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * fA (polarVec2D (kNodes r) ψ) := by rfl

@[simp, grind =]
theorem principalImageRing_apply {R : ℕ} (w kNodes u : Fin R → ℝ) (dpsi : ℝ)
    (fA : EuclideanSpace ℝ (Fin 2) → ℂ) (ψ : ℝ) :
    principalImageRing w kNodes u dpsi fA ψ =
      ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) * fA (polarVec2D (kNodes r) ψ) := by rfl

/-- Principal volume shell `[uᵀ fF](η) = ∑_{r=1}^R u_r fF(k_r η) √(w_r Δψ)` for `η ∈ 𝕊²`. -/
def principalVolumeShell {R : ℕ} (w kNodes u : Fin R → ℝ) (dpsi : ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ :=
  ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) *
    fF (kNodes r • (η : EuclideanSpace ℝ (Fin 3)))

theorem principalVolumeShell_def {R : ℕ} (w kNodes u : Fin R → ℝ) (dpsi : ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    principalVolumeShell w kNodes u dpsi fF =
      fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) *
          fF (kNodes r • (η : EuclideanSpace ℝ (Fin 3))) := by rfl

@[simp, grind =]
theorem principalVolumeShell_apply {R : ℕ} (w kNodes u : Fin R → ℝ) (dpsi : ℝ)
    (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    principalVolumeShell w kNodes u dpsi fF η =
      ∑ r : Fin R, ((u r * Real.sqrt (w r * dpsi) : ℝ) : ℂ) *
        fF (kNodes r • (η : EuclideanSpace ℝ (Fin 3))) := by rfl

/-- Multi-mode principal image projection `[Uᵀ fA](h, ψ) = [u_hᵀ fA](ψ)` for `U ∈ ℝ^{R × H}`. -/
def principalImageModes {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ)
    (h : Fin H) (ψ : ℝ) : ℂ :=
  principalImageRing w kNodes (fun r ↦ U r h) dpsi fA ψ

theorem principalImageModes_def {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ) :
    principalImageModes w kNodes dpsi U fA =
      fun h ψ ↦ principalImageRing w kNodes (fun r ↦ U r h) dpsi fA ψ := by rfl

@[simp, grind =]
theorem principalImageModes_apply {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fA : EuclideanSpace ℝ (Fin 2) → ℂ)
    (h : Fin H) (ψ : ℝ) :
    principalImageModes w kNodes dpsi U fA h ψ =
      principalImageRing w kNodes (fun r ↦ U r h) dpsi fA ψ := by rfl

/-- Multi-mode principal volume projection `[Uᵀ fF](h, η) = [u_hᵀ fF](η)` for `U ∈ ℝ^{R × H}`. -/
def principalVolumeModes {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (h : Fin H) (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℂ :=
  principalVolumeShell w kNodes (fun r ↦ U r h) dpsi fF η

theorem principalVolumeModes_def {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ) :
    principalVolumeModes w kNodes dpsi U fF =
      fun h η ↦ principalVolumeShell w kNodes (fun r ↦ U r h) dpsi fF η := by rfl

@[simp, grind =]
theorem principalVolumeModes_apply {R H : ℕ} (w kNodes : Fin R → ℝ) (dpsi : ℝ)
    (U : Matrix (Fin R) (Fin H) ℝ) (fF : EuclideanSpace ℝ (Fin 3) → ℂ)
    (h : Fin H) (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    principalVolumeModes w kNodes dpsi U fF h η =
      principalVolumeShell w kNodes (fun r ↦ U r h) dpsi fF η := by rfl

/-- General principal-mode objective functional integrating the angular $L^2[0, 2\pi]$ distance
between principal image rings of independent template draws `(θ, θ') ~ ν ⊗ ν`. -/
def principalModeCost {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) (u : Fin R → ℝ) : ℝ :=
  ∫ p : Θ × Θ, (∫ ψ in (0 : ℝ)..(2 * π),
    ‖principalImageRing w kNodes u dpsi (S p.1) ψ -
      principalImageRing w kNodes u dpsi (S p.2) ψ‖ ^ 2) ∂(ν.prod ν)

theorem principalModeCost_def {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) :
    principalModeCost w kNodes dpsi ν S = fun u ↦
      ∫ p : Θ × Θ, (∫ ψ in (0 : ℝ)..(2 * π),
        ‖principalImageRing w kNodes u dpsi (S p.1) ψ -
          principalImageRing w kNodes u dpsi (S p.2) ψ‖ ^ 2) ∂(ν.prod ν) := by rfl

@[simp, grind =]
theorem principalModeCost_apply {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) (u : Fin R → ℝ) :
    principalModeCost w kNodes dpsi ν S u =
      ∫ p : Θ × Θ, (∫ ψ in (0 : ℝ)..(2 * π),
        ‖principalImageRing w kNodes u dpsi (S p.1) ψ -
          principalImageRing w kNodes u dpsi (S p.2) ψ‖ ^ 2) ∂(ν.prod ν) := by rfl

/-- Symmetric `R × R` principal-mode kernel matrix associated with `principalModeCost`. -/
def principalModeKernel {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) : Matrix (Fin R) (Fin R) ℝ :=
  Matrix.of fun r r' ↦
    Real.sqrt (w r * dpsi) * Real.sqrt (w r' * dpsi) *
      ∫ p : Θ × Θ, (∫ ψ in (0 : ℝ)..(2 * π),
        (star (S p.1 (polarVec2D (kNodes r) ψ) - S p.2 (polarVec2D (kNodes r) ψ)) *
          (S p.1 (polarVec2D (kNodes r') ψ) - S p.2 (polarVec2D (kNodes r') ψ))).re)
        ∂(ν.prod ν)

@[simp, grind =]
theorem principalModeKernel_apply {R : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (w kNodes : Fin R → ℝ) (dpsi : ℝ) (ν : Measure Θ)
    (S : Θ → EuclideanSpace ℝ (Fin 2) → ℂ) (r r' : Fin R) :
    principalModeKernel w kNodes dpsi ν S r r' =
      Real.sqrt (w r * dpsi) * Real.sqrt (w r' * dpsi) *
        ∫ p : Θ × Θ, (∫ ψ in (0 : ℝ)..(2 * π),
          (star (S p.1 (polarVec2D (kNodes r) ψ) - S p.2 (polarVec2D (kNodes r) ψ)) *
            (S p.1 (polarVec2D (kNodes r') ψ) - S p.2 (polarVec2D (kNodes r') ψ))).re)
          ∂(ν.prod ν) := by rfl

end Papers.arxiv_2209_06420
