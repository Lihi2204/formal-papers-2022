module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.CoframeVolume
public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior

/-!
# Complex Scalar Field

This module formalizes Section 4.1 ("Applications: Scalar field", `main.tex` lines 668–726,
Eqs. (97)–(104)) of Yakov Itin, *Hilbert's energy-momentum tensor extended*
(`arXiv:2211.03092v1`), building on `CoframeVolume` (canonical coframe volumes and concrete
Minkowski spacetime):

- Complex-valued smooth and twisted differential forms (`complexFormConj`,
  `complexCoframeHodgeDual`, `wedgeComplexLeft`), complex scalar Lagrangian `n`-form
  `complexScalarLagrangian`, proof that its imaginary part vanishes and its real
  part equals `L • vol`, and holonomic metric identity
  `η^{μν} φ_μ \overline{φ}_ν = g^{ij} φ_{,i} \overline{φ}_{,j}`.
- Variational Euler–Lagrange characterization of `d(*d\overline{φ}) = m^2 *\overline{φ}`
  (`complexScalar_eulerLagrange_iff` from `complexScalarLagrangian` via `complexScalarActionDiff`,
  and real/imaginary splitting `complexScalar_fieldEquation_iff_re_im`).
- Kinetic energy-momentum current `{}^{(1)}Σ_α` and its explicit
  coframe component identity Eq. (102), plus mass energy-momentum currents `{}^{(2)}Σ_α`
  and `4`-dimensional trace formulas (Eq. (104), `main.tex` line 721) for both mass-term
  sign conventions.

## Main declarations

- `Papers.arxiv_2211_03092.complexScalarLagrangian`,
  `Papers.arxiv_2211_03092.complexScalarLagrangian_eq_scalar_vol`,
  `Papers.arxiv_2211_03092.complexScalarActionDiff`,
  `Papers.arxiv_2211_03092.complexScalar_eulerLagrange_iff`,
  `Papers.arxiv_2211_03092.complexScalar_fieldEquation_iff_re_im`,
  `Papers.arxiv_2211_03092.complexScalarKineticCurrent_eq_components`,
  `Papers.arxiv_2211_03092.complexScalar_trace_positiveDual`,
  `Papers.arxiv_2211_03092.complexScalar_trace_canonical`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Eqs. (97)–(104) (lines 670–726): `complexScalarLagrangian_eq_scalar_vol`,
    `complexScalar_holonomic_kinetic_eq`, `complexScalar_eulerLagrange_iff`,
    `complexScalar_fieldEquation_iff_re_im`, `complexScalarKineticCurrent_eq_components`,
    `scalarMassCurrent_canonical`, `scalarMassCurrent_positiveDual`,
    `complexScalar_trace_positiveDual`, `complexScalar_trace_canonical`.

## Formalization Notes

1. In Section 4.1 (`main.tex` lines 671, 709–722), `{}^{(2)}L = +(1 / 2) m^2 φ *\overline{φ}` in
   Eq. (97) matches canonical `-(1 / 2) F ∧ ⋄F` via `⋄φ = -m^2 *\overline{φ}`, giving
   `{}^{(2)}Σ_α = -(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)` (`scalarMassCurrent_canonical`) and trace
   `(-η^{μν} φ_μ \overline{φ}_ν - 2 m^2 |φ|^2) vol` (`complexScalar_trace_canonical`); choosing
   `⋄φ = +m^2 *\overline{φ}` (`main.tex` line 709, corresponding to `-(1 / 2) m^2 φ *\overline{φ}`)
   gives Eq. (103) (`+(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)`, `scalarMassCurrent_positiveDual`) and
   trace `(-η^{μν} φ_μ \overline{φ}_ν + 2 m^2 |φ|^2) vol` (`complexScalar_trace_positiveDual`).
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ComplexConjugate ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

/-! ### Section 4.1: Complex Scalar Field -/

section ComplexScalarField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise multiplication of smooth `ℂ`-valued maps on a real manifold is smooth. -/
theorem contMDiff_complex_mul {f g : M → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x ↦ f x * g x) :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hf.prodMk_space hg)

private theorem smoothForm_sum_apply_any {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → SmoothForm I' N F k)
    (x : N) (v : Fin k → TangentSpace I' x) :
    (∑ i ∈ s, f i).1 x v = ∑ i ∈ s, (f i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]

/-- Functorial coefficient pushforward `L : F₁ →L[ℝ] F₂` on twisted `k`-forms. -/
def twistedMapCoeff {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k : ℕ} (L : F₁ →L[ℝ] F₂) :
    TwistedForm I M F₁ k →ₗ[ℝ] TwistedForm I M F₂ k where
  toFun η :=
    ⟨SmoothForm.mapCoeff L η.toCoverForm, by
      rw [SmoothForm.mpullback_mapCoeff, η.mpullback_deck, map_neg]⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp

@[simp]
theorem toCoverForm_twistedMapCoeff {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {k : ℕ} (L : F₁ →L[ℝ] F₂)
    (η : TwistedForm I M F₁ k) :
    (twistedMapCoeff L η).toCoverForm = SmoothForm.mapCoeff L η.toCoverForm := by rfl

/-- Complex conjugation `w ↦ \overline{w}` on complex-valued untwisted `k`-forms. -/
def complexFormConj {k : ℕ} : SmoothForm I M ℂ k →ₗ[ℝ] SmoothForm I M ℂ k :=
  SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Complexification `ηRe + i ηIm` of real twisted `k`-forms into `TwistedForm I M ℂ k`. -/
def complexTwistedOfReIm {k : ℕ} (ηRe ηIm : TwistedForm I M ℝ k) : TwistedForm I M ℂ k :=
  twistedMapCoeff Complex.ofRealCLM ηRe + twistedMapCoeff (Complex.I • Complex.ofRealCLM) ηIm

@[simp]
theorem twistedMapCoeff_re_complexTwistedOfReIm {k : ℕ} (ηRe ηIm : TwistedForm I M ℝ k) :
    twistedMapCoeff Complex.reCLM (complexTwistedOfReIm ηRe ηIm) = ηRe := by
  ext1; apply Subtype.ext; funext p; ext v; simp [complexTwistedOfReIm, RoughForm.mapCoeff_apply]

@[simp]
theorem twistedMapCoeff_im_complexTwistedOfReIm {k : ℕ} (ηRe ηIm : TwistedForm I M ℝ k) :
    twistedMapCoeff Complex.imCLM (complexTwistedOfReIm ηRe ηIm) = ηIm := by
  ext1; apply Subtype.ext; funext p; ext v; simp [complexTwistedOfReIm, RoughForm.mapCoeff_apply]

theorem ext_complexTwisted {k : ℕ} {η₁ η₂ : TwistedForm I M ℂ k}
    (hre : twistedMapCoeff Complex.reCLM η₁ = twistedMapCoeff Complex.reCLM η₂)
    (him : twistedMapCoeff Complex.imCLM η₁ = twistedMapCoeff Complex.imCLM η₂) :
    η₁ = η₂ := by
  ext1; apply Subtype.ext; funext p; ext v
  have h1 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) hre
  have h2 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) him
  simp only [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff,
    RoughForm.mapCoeff_apply] at h1 h2
  exact Complex.ext h1 h2

/-- Complex-linear extension of the coframe Hodge dual `*` to complex-valued `p`-forms
(`main.tex` line 675). -/
def complexCoframeHodgeDual {n : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) {p q : ℕ} (hpq : p + q = n) :
    SmoothForm I M ℂ p →ₗ[ℝ] TwistedForm I M ℂ q where
  toFun w :=
    complexTwistedOfReIm
      (C.coframeHodgeDual ηInv vol hpq (SmoothForm.mapCoeff Complex.reCLM w))
      (C.coframeHodgeDual ηInv vol hpq (SmoothForm.mapCoeff Complex.imCLM w))
  map_add' w₁ w₂ := by
    simp only [complexTwistedOfReIm, map_add]
    abel
  map_smul' c w := by
    simp only [complexTwistedOfReIm, LinearMap.map_smul, RingHom.id_apply]
    have hsmul (u : SmoothForm I M ℝ p) :
        C.coframeHodgeDual ηInv vol hpq (c • u) = c • C.coframeHodgeDual ηInv vol hpq u :=
      (C.coframeHodgeDual ηInv vol hpq).restrictScalars ℝ |>.map_smul c u
    rw [hsmul, hsmul, LinearMap.map_smul, LinearMap.map_smul, smul_add]

/-- Complex multiplication wedge pairing `Ω^k(M; ℂ) × Ω^l_tw(M; ℂ) → Ω^{k + l}_tw(M; ℂ)`. -/
def wedgeComplexLeft {k l : ℕ} :
    SmoothForm I M ℂ k →ₗ[ℝ] TwistedForm I M ℂ l →ₗ[ℝ] TwistedForm I M ℂ (k + l) :=
  TwistedForm.wedgeWithLeft (ContinuousLinearMap.mul ℝ ℂ)

theorem re_im_wedgeComplexLeft {k l : ℕ} (w : SmoothForm I M ℂ k) (η : TwistedForm I M ℂ l) :
    twistedMapCoeff Complex.reCLM (wedgeComplexLeft w η) =
      TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.reCLM w)
          (twistedMapCoeff Complex.reCLM η) -
        TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.imCLM w)
          (twistedMapCoeff Complex.imCLM η) ∧
    twistedMapCoeff Complex.imCLM (wedgeComplexLeft w η) =
      TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.reCLM w)
          (twistedMapCoeff Complex.imCLM η) +
        TwistedForm.wedgeLeft (SmoothForm.mapCoeff Complex.imCLM w)
          (twistedMapCoeff Complex.reCLM η) := by
  have hlift (L : ℂ →L[ℝ] ℝ) :
      SmoothForm.mapCoeff L (TwistedForm.liftUntwisted w) =
        TwistedForm.liftUntwisted (SmoothForm.mapCoeff L w) := by
    apply Subtype.ext; funext p; ext v
    simp [RoughForm.mapCoeff_apply]
  have hwedge_real (L₁ L₂ : ℂ →L[ℝ] ℝ) (p : OrientationCover I M)
      (v : Fin (k + l) → TangentSpace I p) :
      (TwistedForm.wedgeLeft (SmoothForm.mapCoeff L₁ w) (twistedMapCoeff L₂ η)).toCoverForm.1
          p v =
        (k.factorial * l.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (k + l)), (Equiv.Perm.sign σ : ℝ) *
            ((SmoothForm.mapCoeff L₁ (TwistedForm.liftUntwisted w)).1 p
                (fun i ↦ v (σ (Fin.castAdd l i))) *
              (SmoothForm.mapCoeff L₂ η.toCoverForm).1 p (fun j ↦ v (σ (Fin.natAdd k j)))) := by
    rw [TwistedForm.toCoverForm_wedgeLeft, ← hlift L₁, toCoverForm_twistedMapCoeff,
      SmoothForm.wedge_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hre_ofR (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
  have him_ofR (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp
  have him_int (n : ℤ) (z : ℂ) : ((n : ℂ) * z).im = (n : ℝ) * z.im := by simp
  constructor
  · ext1; apply Subtype.ext; funext p; ext v
    rw [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.reCLM_apply, wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      SmoothForm.wedgeWith_apply, Complex.real_smul, hre_ofR, Complex.re_sum,
      TwistedForm.toCoverForm_sub, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, hwedge_real Complex.reCLM Complex.reCLM p v,
      hwedge_real Complex.imCLM Complex.imCLM p v, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, mul_sub]
  · ext1; apply Subtype.ext; funext p; ext v
    rw [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.imCLM_apply, wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      SmoothForm.wedgeWith_apply, Complex.real_smul, him_ofR, Complex.im_sum,
      TwistedForm.toCoverForm_add, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, hwedge_real Complex.reCLM Complex.imCLM p v,
      hwedge_real Complex.imCLM Complex.reCLM p v, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, ContinuousLinearMap.mul_apply', Units.smul_def, zsmul_eq_mul,
      him_int, Complex.mul_im, mul_add]

/-- Real part `Re φ : C^∞⟮I, M; ℝ⟯` of a smooth complex scalar field `φ`. -/
def scalarReFun (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨Complex.re ∘ φ, Complex.reCLM.contDiff.comp_contMDiff φ.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem scalarReFun_apply (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    scalarReFun φ x = (φ x).re := by rfl

/-- Imaginary part `Im φ : C^∞⟮I, M; ℝ⟯` of a smooth complex scalar field `φ`. -/
def scalarImFun (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨Complex.im ∘ φ, Complex.imCLM.contDiff.comp_contMDiff φ.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem scalarImFun_apply (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    scalarImFun φ x = (φ x).im := by rfl

/-- Directional derivative `φ_μ = e_μ(φ)` of a smooth complex scalar field along `C.frame μ`
(`main.tex` line 680). -/
def frameDerivComplex {n : ℕ} (C : SmoothCoframe I M n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (μ : Fin n) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let re_μ := SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.reCLM dφ) (C.frame μ)
  let im_μ := SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.imCLM dφ) (C.frame μ)
  ⟨fun x ↦ (re_μ x : ℂ) + Complex.I * (im_μ x : ℂ),
    (Complex.ofRealCLM.contDiff.comp_contMDiff re_μ.contMDiff).add
      (contMDiff_complex_mul contMDiff_const
        (Complex.ofRealCLM.contDiff.comp_contMDiff im_μ.contMDiff))⟩

@[simp]
theorem frameDerivComplex_re {n : ℕ} (C : SmoothCoframe I M n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (μ : Fin n) (x : M) :
    (frameDerivComplex C φ μ x).re =
      SmoothForm.evalVectorField
        (SmoothForm.mapCoeff Complex.reCLM (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))
        (C.frame μ) x := by simp [frameDerivComplex]

@[simp]
theorem frameDerivComplex_im {n : ℕ} (C : SmoothCoframe I M n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (μ : Fin n) (x : M) :
    (frameDerivComplex C φ μ x).im =
      SmoothForm.evalVectorField
        (SmoothForm.mapCoeff Complex.imCLM (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))
        (C.frame μ) x := by simp [frameDerivComplex]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise complex conjugation of a smooth `ℂ`-valued map on `M`. -/
def complexSmoothConj (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ (starRingEnd ℂ) (f x), Complex.conjCLE.contDiff.comp_contMDiff f.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem complexSmoothConj_apply (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexSmoothConj f x = (starRingEnd ℂ) (f x) := by rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pointwise product of two smooth `ℂ`-valued maps on `M`. -/
def complexSmoothMul (f g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦ f x * g x, contMDiff_complex_mul f.contMDiff g.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem complexSmoothMul_apply (f g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexSmoothMul f g x = f x * g x := by rfl

/-- Smooth complex trace scalar `- ∑_{μ,ν} η^{μν} φ_μ \overline{φ}_ν + cMass |φ|^2` for a complex
scalar field (`main.tex` line 721). -/
def complexScalarTraceDensity {n : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (cMass : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun x ↦
    -(∑ μ : Fin n, ∑ ν : Fin n,
        (ηInv μ ν : ℂ) *
          (frameDerivComplex C φ μ x * (starRingEnd ℂ) (frameDerivComplex C φ ν x))) +
      (cMass : ℂ) * (φ x * (starRingEnd ℂ) (φ x)),
    (ContMDiff.sum fun μ _ ↦ ContMDiff.sum fun ν _ ↦
      contMDiff_complex_mul contMDiff_const
        (contMDiff_complex_mul (frameDerivComplex C φ μ).contMDiff
          (Complex.conjCLE.contDiff.comp_contMDiff
            (frameDerivComplex C φ ν).contMDiff))).neg.add
      (contMDiff_complex_mul contMDiff_const
        (contMDiff_complex_mul φ.contMDiff
          (Complex.conjCLE.contDiff.comp_contMDiff φ.contMDiff)))⟩

@[simp]
theorem complexScalarTraceDensity_apply {n : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (cMass : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexScalarTraceDensity C ηInv cMass φ x =
      -(∑ μ : Fin n, ∑ ν : Fin n,
          (ηInv μ ν : ℂ) *
            (frameDerivComplex C φ μ x * (starRingEnd ℂ) (frameDerivComplex C φ ν x))) +
        (cMass : ℂ) * (φ x * (starRingEnd ℂ) (φ x)) := by rfl

/-- **Complex scalar Lagrangian `n`-form (`main.tex` Eq. (97), line 671).**
`L = (1 / 2) dφ ∧ *\overline{dφ} + (1 / 2) m^2 φ ∧ *\overline{φ}` (`1 + r = n`, in particular
`n = 4, r = 3`). -/
def complexScalarLagrangian {n r : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (vol : TwistedForm I M ℝ n) (h1r : 1 + r = n) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    TwistedForm I M ℂ n :=
  let φ0 := SmoothForm.ofFunction φ
  let dφ := mextDerivₗ I 0 φ0
  (2⁻¹ : ℝ) • TwistedForm.cast h1r
      (wedgeComplexLeft dφ (complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ))) +
    (2⁻¹ * m ^ 2 : ℝ) • TwistedForm.cast (Nat.zero_add n)
      (wedgeComplexLeft φ0
        (complexCoframeHodgeDual C ηInv vol (Nat.zero_add n) (complexFormConj φ0)))

/-- Standard scalar Lagrangian density
`L = (1 / 2) η^{μν} Re(φ_μ \overline{φ}_ν) + (1 / 2) m^2 |φ|^2` (`main.tex` Eq. (99)). -/
def complexScalarDensity {n : ℕ} (C : SmoothCoframe I M n) (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : C^∞⟮I, M; ℝ⟯ :=
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let re_d := fun μ ↦ SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.reCLM dφ) (C.frame μ)
  let im_d := fun μ ↦ SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.imCLM dφ) (C.frame μ)
  (2⁻¹ : ℝ) • (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν • (re_d μ * re_d ν + im_d μ * im_d ν)) +
    (2⁻¹ * m ^ 2 : ℝ) • (scalarReFun φ * scalarReFun φ + scalarImFun φ * scalarImFun φ)

theorem complexScalarDensity_apply {n : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (x : M) :
    ⟨complexScalarDensity C ηInv m φ x, 0⟩ =
      ((2⁻¹ : ℝ) : ℂ) * (∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) *
            (frameDerivComplex C φ μ x * (starRingEnd ℂ) (frameDerivComplex C φ ν x))) +
        ((2⁻¹ * m ^ 2 : ℝ) : ℂ) * (φ x * (starRingEnd ℂ) (φ x)) := by
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let a (μ : Fin n) : ℝ :=
    SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.reCLM dφ) (C.frame μ) x
  let b (μ : Fin n) : ℝ :=
    SmoothForm.evalVectorField (SmoothForm.mapCoeff Complex.imCLM dφ) (C.frame μ) x
  have him_zero : (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (b μ * a ν - a μ * b ν)) = 0 := by
    have hswap : (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (a μ * b ν)) =
        ∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (b μ * a ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hη.apply ν μ]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  apply Complex.ext
  · simp only [complexScalarDensity, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
      ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      Pi.mul_apply, smul_eq_mul, scalarReFun_apply, scalarImFun_apply, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum, Complex.conj_re,
      Complex.conj_im, frameDerivComplex_re, frameDerivComplex_im, mul_neg, sub_neg_eq_add,
      zero_mul, sub_zero]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.im_sum, Complex.conj_re, Complex.conj_im, frameDerivComplex_re, frameDerivComplex_im]
    have hsum_im : (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * (a μ * -b ν + b μ * a ν)) = 0 := by
      convert him_zero using 2 with μ _; refine Finset.sum_congr rfl fun ν _ ↦ by ring
    simp only [zero_mul, add_zero]
    rw [show (∑ x_1 : Fin n, ∑ x_2 : Fin n, ηInv x_1 x_2 * (a x_1 * -b x_2 + b x_1 * a x_2)) =
        0 from hsum_im]
    have hφ_im : (φ x).re * -(φ x).im + (φ x).im * (φ x).re = 0 := by ring
    rw [hφ_im]; ring

private theorem oneForm_eq_sum_coframe {n : ℕ} (C : SmoothCoframe I M n)
    (w : SmoothForm I M ℝ 1) :
    w = ∑ μ : Fin n, SmoothForm.evalVectorField w (C.frame μ) • C.coframe μ := by
  refine C.ext_untwisted_of_frame fun x idx ↦ ?_
  rw [smoothForm_sum_apply, show (fun j : Fin 1 ↦ C.frame (idx j) x) = ![C.frame (idx 0) x] by
      ext i; fin_cases i; rfl, Finset.sum_eq_single (idx 0)]
  · rw [SmoothForm.smul_contMDiffMap_apply, C.coframe_apply_frame, smul_eq_mul,
      SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
    simp
  · intro α _ hne
    rw [SmoothForm.smul_contMDiffMap_apply, C.coframe_apply_frame, smul_eq_mul]
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem oneForm_wedge_hodgeDual_eq {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + r = n) (u v : SmoothForm I M ℝ 1) :
    TwistedForm.cast h1r (TwistedForm.wedgeLeft u (C.coframeHodgeDual ηInv vol h1r v)) =
      (∑ μ : Fin n, ∑ ν : Fin n,
        ηInv μ ν • (SmoothForm.evalVectorField u (C.frame μ) *
          SmoothForm.evalVectorField v (C.frame ν))) • vol := by
  conv_lhs => rw [oneForm_eq_sum_coframe C u, oneForm_eq_sum_coframe C v]
  simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply,
    TwistedForm.wedgeLeft_smul_contMDiffMap_left, TwistedForm.wedgeLeft_smul_contMDiffMap_right,
    TwistedForm.cast_smul_contMDiffMap, C.coframe_wedge_coframeHodgeDual ηInv hη vol h1r,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  ext1; apply Subtype.ext; funext p; ext w
  simp [TwistedForm.toCoverForm_smul_contMDiffMap, TwistedForm.liftSmoothFun_apply, smul_eq_mul,
    mul_left_comm, mul_assoc]

private theorem cast_twistedMapCoeff {a b : ℕ} (hab : a = b) (L : ℂ →L[ℝ] ℝ)
    (ξ : TwistedForm I M ℂ a) :
    twistedMapCoeff L (TwistedForm.cast hab ξ) = TwistedForm.cast hab (twistedMapCoeff L ξ) := by
  ext1
  simp only [toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_cast, SmoothForm.mapCoeff_cast]

private theorem extDeriv_twistedMapCoeff {k : ℕ} (L : ℂ →L[ℝ] ℝ) (ξ : TwistedForm I M ℂ k) :
    twistedMapCoeff L (TwistedForm.extDeriv k ξ) =
      TwistedForm.extDeriv k (twistedMapCoeff L ξ) := by
  ext1
  simp only [toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_extDeriv,
    SmoothForm.mextDerivₗ_mapCoeff]

omit [FiniteDimensional ℝ E] in
private theorem mapCoeff_re_complexFormConj {k : ℕ} (w : SmoothForm I M ℂ k) :
    SmoothForm.mapCoeff Complex.reCLM (complexFormConj w) =
      SmoothForm.mapCoeff Complex.reCLM w := by
  apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]

omit [FiniteDimensional ℝ E] in
private theorem mapCoeff_im_complexFormConj {k : ℕ} (w : SmoothForm I M ℂ k) :
    SmoothForm.mapCoeff Complex.imCLM (complexFormConj w) =
      -SmoothForm.mapCoeff Complex.imCLM w := by
  apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]

omit [FiniteDimensional ℝ E] in
private theorem mapCoeff_re_ofFunction (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    SmoothForm.mapCoeff Complex.reCLM (SmoothForm.ofFunction φ) =
      SmoothForm.ofFunction (scalarReFun φ) := by
  apply Subtype.ext; funext x; ext vec; simp [RoughForm.mapCoeff_apply]

omit [FiniteDimensional ℝ E] in
private theorem mapCoeff_im_ofFunction (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    SmoothForm.mapCoeff Complex.imCLM (SmoothForm.ofFunction φ) =
      SmoothForm.ofFunction (scalarImFun φ) := by
  apply Subtype.ext; funext x; ext vec; simp [RoughForm.mapCoeff_apply]

private theorem coframeHodgeDual_ofFunction {n : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (g : C^∞⟮I, M; ℝ⟯) :
    C.coframeHodgeDual ηInv vol (Nat.zero_add n) (SmoothForm.ofFunction g) = g • vol := by
  have hg : SmoothForm.ofFunction g = g • SmoothForm.ofFunction 1 := by
    apply Subtype.ext; funext x; ext vec
    simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  rw [hg, LinearMap.map_smul, C.coframeHodgeDual_one]

private theorem wedgeLeft_zero_hodgeDual {n : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (f g : C^∞⟮I, M; ℝ⟯) :
    TwistedForm.cast (Nat.zero_add n) (TwistedForm.wedgeLeft (SmoothForm.ofFunction f)
      (C.coframeHodgeDual ηInv vol (Nat.zero_add n) (SmoothForm.ofFunction g))) =
      (f * g) • vol := by
  rw [coframeHodgeDual_ofFunction, wedgeLeft_ofFunction, smul_smul]

private theorem re_complexScalarLagrangian {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (h1r : 1 + r = n) (m : ℝ)
    (ψ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    twistedMapCoeff Complex.reCLM (complexScalarLagrangian C ηInv vol h1r m ψ) =
      (2⁻¹ : ℝ) • TwistedForm.cast h1r
          (TwistedForm.wedgeLeft (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun ψ)))
              (C.coframeHodgeDual ηInv vol h1r
                (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun ψ)))) +
            TwistedForm.wedgeLeft (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun ψ)))
              (C.coframeHodgeDual ηInv vol h1r
                (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun ψ))))) +
        (2⁻¹ * m ^ 2 : ℝ) •
          ((scalarReFun ψ * scalarReFun ψ + scalarImFun ψ * scalarImFun ψ) • vol) := by
  let φ0 := SmoothForm.ofFunction ψ
  let dφ := mextDerivₗ I 0 φ0
  have hd_re : SmoothForm.mapCoeff Complex.reCLM dφ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun ψ)) := by
    rw [← mapCoeff_re_ofFunction ψ]; simp [dφ, φ0]
  have hd_im : SmoothForm.mapCoeff Complex.imCLM dφ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun ψ)) := by
    rw [← mapCoeff_im_ofFunction ψ]; simp [dφ, φ0]
  simp only [complexScalarLagrangian, map_add, LinearMap.map_smul, cast_twistedMapCoeff]
  rw [(re_im_wedgeComplexLeft dφ _).1, (re_im_wedgeComplexLeft φ0 _).1]
  simp only [complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
    twistedMapCoeff_re_complexTwistedOfReIm, twistedMapCoeff_im_complexTwistedOfReIm,
    mapCoeff_re_complexFormConj, mapCoeff_im_complexFormConj, map_neg, sub_neg_eq_add,
    map_add]
  dsimp only [φ0, dφ] at hd_re hd_im ⊢
  rw [hd_re, hd_im, mapCoeff_re_ofFunction, mapCoeff_im_ofFunction,
    wedgeLeft_zero_hodgeDual, wedgeLeft_zero_hodgeDual, add_smul]

/-- **Equivalence between the differential-form Lagrangian Eq. (97) and the standard scalar
density Eq. (99) (`main.tex` lines 671, 689).**
For any symmetric inverse metric `ηInv`, `complexScalarLagrangian` is purely real (`Im = 0`) and
equals `(complexScalarDensity C ηInv m φ • vol)` viewed in `TwistedForm I M ℂ n`. -/
theorem complexScalarLagrangian_eq_scalar_vol {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + r = n) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    complexScalarLagrangian C ηInv vol h1r m φ =
      twistedMapCoeff Complex.ofRealCLM (complexScalarDensity C ηInv m φ • vol) := by
  let φ0 := SmoothForm.ofFunction φ
  let dφ := mextDerivₗ I 0 φ0
  let u := SmoothForm.mapCoeff Complex.reCLM dφ
  let v := SmoothForm.mapCoeff Complex.imCLM dφ
  apply ext_complexTwisted
  · rw [re_complexScalarLagrangian]
    have hdu : mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun φ)) = u := by
      rw [← mapCoeff_re_ofFunction φ]; simp [u, dφ, φ0]
    have hdv : mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun φ)) = v := by
      rw [← mapCoeff_im_ofFunction φ]; simp [v, dφ, φ0]
    rw [hdu, hdv, map_add, oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r u u,
      oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r v v]
    have hofR : twistedMapCoeff Complex.reCLM
          (twistedMapCoeff Complex.ofRealCLM (complexScalarDensity C ηInv m φ • vol)) =
        complexScalarDensity C ηInv m φ • vol := by
      ext1; apply Subtype.ext; funext p; ext vec; simp [RoughForm.mapCoeff_apply]
    rw [hofR]; simp only [complexScalarDensity, ← add_smul, ← smul_assoc]; congr 1; ext x
    simp [u, v, dφ, φ0, smul_eq_mul, Finset.sum_add_distrib]
  · simp only [complexScalarLagrangian, map_add, LinearMap.map_smul, cast_twistedMapCoeff]
    rw [(re_im_wedgeComplexLeft dφ _).2, (re_im_wedgeComplexLeft φ0 _).2]
    simp only [complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
      twistedMapCoeff_re_complexTwistedOfReIm, twistedMapCoeff_im_complexTwistedOfReIm,
      mapCoeff_re_complexFormConj, mapCoeff_im_complexFormConj, map_neg, map_add]
    dsimp only [φ0]
    rw [mapCoeff_re_ofFunction, mapCoeff_im_ofFunction,
      oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r u v,
      oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r v u,
      wedgeLeft_zero_hodgeDual C ηInv vol (scalarReFun φ) (scalarImFun φ),
      wedgeLeft_zero_hodgeDual C ηInv vol (scalarImFun φ) (scalarReFun φ)]
    have hsym1 :
        (∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν • (SmoothForm.evalVectorField u (C.frame μ) *
            SmoothForm.evalVectorField v (C.frame ν))) =
        ∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν • (SmoothForm.evalVectorField v (C.frame μ) *
            SmoothForm.evalVectorField u (C.frame ν)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hη.apply ν μ, mul_comm]
    rw [hsym1, neg_add_cancel, mul_comm (scalarImFun φ) (scalarReFun φ), neg_add_cancel,
      smul_zero, smul_zero, add_zero]
    ext1; apply Subtype.ext; funext p; ext vec; simp [RoughForm.mapCoeff_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **Holonomic coordinate metric identity (`main.tex` Eq. (99), second equality).**
Whenever `φ_{,i} = ∑_μ φ_μ ϑ^μ_i`, `∑_i e_μ^i ϑ^ν_i = δ_μ^ν`, and `g^{ij} = ∑_{μ,ν} η^{μν} e_μ^i
e_ν^j`, `∑_{μ,ν} η^{μν} φ_μ \overline{φ}_ν = ∑_{i,j} g^{ij} φ_{,i} \overline{φ}_{,j}`. -/
theorem complexScalar_holonomic_kinetic_eq {n : ℕ} (ηInv : Matrix (Fin n) (Fin n) ℝ)
    (ϑMat eMat : Fin n → Fin n → ℝ)
    (hdual : ∀ μ ρ : Fin n, (∑ i : Fin n, eMat μ i * ϑMat ρ i) = if μ = ρ then 1 else 0)
    (φFrame : Fin n → ℂ) :
    let φCoord : Fin n → ℂ := fun i ↦ ∑ ρ : Fin n, φFrame ρ * (ϑMat ρ i : ℂ)
    let gInv : Fin n → Fin n → ℝ := fun i j ↦
      ∑ μ : Fin n, ∑ ν : Fin n, ηInv μ ν * eMat μ i * eMat ν j
    (∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) * (φFrame μ * (starRingEnd ℂ) (φFrame ν))) =
      ∑ i : Fin n, ∑ j : Fin n, (gInv i j : ℂ) * (φCoord i * (starRingEnd ℂ) (φCoord j)) := by
  intro φCoord gInv
  have hrec (μ : Fin n) : (∑ i : Fin n, (eMat μ i : ℂ) * φCoord i) = φFrame μ := by
    simp only [φCoord, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (ρ : Fin n) :
        (∑ i : Fin n, (eMat μ i : ℂ) * (φFrame ρ * (ϑMat ρ i : ℂ))) =
          φFrame ρ * ((∑ i : Fin n, eMat μ i * ϑMat ρ i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    simp_rw [hterm, hdual]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ρ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  symm
  calc
    (∑ i : Fin n, ∑ j : Fin n, (gInv i j : ℂ) * (φCoord i * (starRingEnd ℂ) (φCoord j))) =
        ∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) * ((∑ i : Fin n, (eMat μ i : ℂ) * φCoord i) *
          (starRingEnd ℂ) (∑ j : Fin n, (eMat ν j : ℂ) * φCoord j)) := by
      simp only [gInv, Complex.ofReal_sum, Complex.ofReal_mul, map_sum, map_mul,
        Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      trans (∑ i : Fin n, ∑ μ : Fin n, ∑ j : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) *
        (eMat μ i : ℂ) * (eMat ν j : ℂ) * (φCoord i * (starRingEnd ℂ) (φCoord j)))
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      trans (∑ μ : Fin n, ∑ i : Fin n, ∑ ν : Fin n, ∑ j : Fin n, (ηInv μ ν : ℂ) *
        (eMat μ i : ℂ) * (eMat ν j : ℂ) * (φCoord i * (starRingEnd ℂ) (φCoord j)))
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) * (φFrame μ * (starRingEnd ℂ) (φFrame ν)) := by
      simp_rw [hrec]

/-- **Complex scalar field equation (`main.tex` Eq. (100), line 695).**
`d(*d\overline{φ}) = m^2 *\overline{φ}` holds on `TwistedForm I M ℂ n` (`1 + r = n`) **if and only
if** both the real and imaginary components `u = Re φ`, `v = Im φ` satisfy the real scalar wave
equation `d(*du) = m^2 *u`. -/
theorem complexScalar_fieldEquation_iff_re_im {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (h1r : 1 + r = n) (m : ℝ)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    TwistedForm.cast (show r + 1 = n by omega)
        (TwistedForm.extDeriv r
          (complexCoframeHodgeDual C ηInv vol h1r
            (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))))) =
      (m ^ 2 : ℝ) •
        complexCoframeHodgeDual C ηInv vol (Nat.zero_add n)
          (complexFormConj (SmoothForm.ofFunction φ)) ↔
      (TwistedForm.cast (show r + 1 = n by omega)
          (TwistedForm.extDeriv r
            (C.coframeHodgeDual ηInv vol h1r
              (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun φ))))) =
        (m ^ 2 : ℝ) •
          C.coframeHodgeDual ηInv vol (Nat.zero_add n)
            (SmoothForm.ofFunction (scalarReFun φ)) ∧
        TwistedForm.cast (show r + 1 = n by omega)
          (TwistedForm.extDeriv r
            (C.coframeHodgeDual ηInv vol h1r
              (mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun φ))))) =
        (m ^ 2 : ℝ) •
          C.coframeHodgeDual ηInv vol (Nat.zero_add n)
            (SmoothForm.ofFunction (scalarImFun φ))) := by
  have h0_re : SmoothForm.mapCoeff Complex.reCLM (complexFormConj (SmoothForm.ofFunction φ)) =
      SmoothForm.ofFunction (scalarReFun φ) := by
    rw [mapCoeff_re_complexFormConj, mapCoeff_re_ofFunction]
  have h0_im : SmoothForm.mapCoeff Complex.imCLM (complexFormConj (SmoothForm.ofFunction φ)) =
      -SmoothForm.ofFunction (scalarImFun φ) := by
    rw [mapCoeff_im_complexFormConj, mapCoeff_im_ofFunction]
  have hd_re : SmoothForm.mapCoeff Complex.reCLM
        (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))) =
      mextDerivₗ I 0 (SmoothForm.ofFunction (scalarReFun φ)) := by
    rw [← h0_re]; simp only [complexFormConj, SmoothForm.mextDerivₗ_mapCoeff]
  have hd_im : SmoothForm.mapCoeff Complex.imCLM
        (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))) =
      -mextDerivₗ I 0 (SmoothForm.ofFunction (scalarImFun φ)) := by
    rw [← LinearMap.map_neg, ← h0_im]; simp only [complexFormConj, SmoothForm.mextDerivₗ_mapCoeff]
  constructor
  · intro heq
    have hre := congrArg (twistedMapCoeff Complex.reCLM) heq
    have him := congrArg (twistedMapCoeff Complex.imCLM) heq
    simp only [cast_twistedMapCoeff, extDeriv_twistedMapCoeff, LinearMap.map_smul,
      complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
      twistedMapCoeff_re_complexTwistedOfReIm, twistedMapCoeff_im_complexTwistedOfReIm,
      hd_re, hd_im, h0_re, h0_im, map_neg, smul_neg] at hre him
    exact ⟨hre, neg_inj.mp him⟩
  · rintro ⟨hre, him⟩
    apply ext_complexTwisted
    · simp only [cast_twistedMapCoeff, extDeriv_twistedMapCoeff, LinearMap.map_smul,
        complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
        twistedMapCoeff_re_complexTwistedOfReIm, hd_re, h0_re, hre]
    · simp only [cast_twistedMapCoeff, extDeriv_twistedMapCoeff, LinearMap.map_smul,
        complexCoframeHodgeDual, LinearMap.coe_mk, AddHom.coe_mk,
        twistedMapCoeff_im_complexTwistedOfReIm, hd_im, h0_im, map_neg, smul_neg, him]

private theorem integral_cast_eq {k l : ℕ} (hk : k = l) (hl : Module.finrank ℝ E = l)
    (η : TwistedForm I M ℝ k) :
    TwistedForm.integral hl (TwistedForm.cast hk η) =
      TwistedForm.integral (hl.trans hk.symm) η := by
  cases hk; rw [TwistedForm.cast_rfl]

private theorem cast_wedgeLeft_ofFunction {k l : ℕ} (hkl : k = l)
    (f : C^∞⟮I, M; ℝ⟯) (η : TwistedForm I M ℝ k) :
    TwistedForm.cast (show 0 + k = l by omega)
        (TwistedForm.wedgeLeft (SmoothForm.ofFunction f) η) =
      f • TwistedForm.cast hkl η := by
  cases hkl; rw [wedgeLeft_ofFunction, TwistedForm.cast_rfl]

/-- Local action difference `∫_M Re(L(φ + s • δφ) - L(φ))` for the complex scalar field
Lagrangian Eq. (97) (`main.tex` line 671; `Im(L) = 0` by
`complexScalarLagrangian_eq_scalar_vol`). -/
@[expose] def complexScalarActionDiff {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (h1r : 1 + r = n) (m : ℝ)
    (φ δφ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (s : ℝ) : ℝ :=
  let φPert : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x ↦ φ x + (s : ℂ) * δφ x,
      φ.contMDiff.add (contMDiff_complex_mul contMDiff_const δφ.contMDiff)⟩
  TwistedForm.integral C.dim_eq
    (twistedMapCoeff Complex.reCLM
      (complexScalarLagrangian C ηInv vol h1r m φPert -
        complexScalarLagrangian C ηInv vol h1r m φ))

/-- **Variational derivation of the complex Klein–Gordon equation (`main.tex` Eq. (100),
line 695) from Eq. (97) (line 671).**
On a boundaryless Hausdorff `σ`-compact manifold `M` (`1 + r = n`), `d(*d\overline{φ}) =
m^2 *\overline{φ}` holds **if and only if** `complexScalarActionDiff` is stationary at `s = 0`
for every compactly supported smooth complex scalar perturbation `δφ`. -/
theorem complexScalar_eulerLagrange_iff [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + r = n) (m : ℝ) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    TwistedForm.cast (show r + 1 = n by omega)
        (TwistedForm.extDeriv r
          (complexCoframeHodgeDual C ηInv vol h1r
            (complexFormConj (mextDerivₗ I 0 (SmoothForm.ofFunction φ))))) =
      (m ^ 2 : ℝ) •
        complexCoframeHodgeDual C ηInv vol (Nat.zero_add n)
          (complexFormConj (SmoothForm.ofFunction φ)) ↔
      ∀ δφ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯,
        _root_.HasCompactSupport δφ →
        HasDerivAt (complexScalarActionDiff C ηInv vol h1r m φ δφ) 0 0 := by
  let D₁ := C.coframeHodgeDual ηInv vol h1r
  let u := scalarReFun φ
  let v := scalarImFun φ
  let u0 := SmoothForm.ofFunction u
  let v0 := SmoothForm.ofFunction v
  let du := mextDerivₗ I 0 u0
  let dv := mextDerivₗ I 0 v0
  let Rre : TwistedForm I M ℝ n :=
    (m ^ 2 : ℝ) • C.coframeHodgeDual ηInv vol (Nat.zero_add n) u0 -
      TwistedForm.cast (show r + 1 = n by omega) (TwistedForm.extDeriv r (D₁ du))
  let Rim : TwistedForm I M ℝ n :=
    (m ^ 2 : ℝ) • C.coframeHodgeDual ηInv vol (Nat.zero_add n) v0 -
      TwistedForm.cast (show r + 1 = n by omega) (TwistedForm.extDeriv r (D₁ dv))
  have hc_cast {k k' : ℕ} (hk : k = k') {η : TwistedForm I M ℝ k} (hηc : η.HasCompactSupport) :
      (TwistedForm.cast hk η).HasCompactSupport := by cases hk; rwa [TwistedForm.cast_rfl]
  have hderiv (δφ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (hδφ : _root_.HasCompactSupport δφ) :
      HasDerivAt (complexScalarActionDiff C ηInv vol h1r m φ δφ)
        (TwistedForm.integral C.dim_eq (scalarReFun δφ • Rre) +
          TwistedForm.integral C.dim_eq (scalarImFun δφ • Rim)) 0 := by
    let δu := scalarReFun δφ
    let δv := scalarImFun δφ
    let δu0 := SmoothForm.ofFunction δu
    let δv0 := SmoothForm.ofFunction δv
    let dδu := mextDerivₗ I 0 δu0
    let dδv := mextDerivₗ I 0 δv0
    have hcomp_re : _root_.HasCompactSupport δu := hδφ.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx h0 ↦ hx (by change (δφ x).re = 0; simp [h0]))
    have hcomp_im : _root_.HasCompactSupport δv := hδφ.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx h0 ↦ hx (by change (δφ x).im = 0; simp [h0]))
    have hcomp_f (f : C^∞⟮I, M; ℝ⟯) (hf : _root_.HasCompactSupport f) :
        IsCompact (_root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) (SmoothForm.ofFunction f).1) :=
      hf.of_isClosed_subset (isClosed_tsupport _)
        (closure_mono fun x hx h0 ↦
          hx (by ext v; simp only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, h0]; rfl))
    have hcomp_df (f : C^∞⟮I, M; ℝ⟯) (hf : _root_.HasCompactSupport f) :
        IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ)
          (mextDerivₗ I 0 (SmoothForm.ofFunction f)).1) := by
      rw [mextDerivₗ_apply]
      exact (hcomp_f f hf).of_isClosed_subset (isClosed_tsupport _)
        (RoughForm.tsupport_mextDeriv_subset _)
    have hc_du := hcomp_df δu hcomp_re
    have hc_dv := hcomp_df δv hcomp_im
    have hc_smul (f : C^∞⟮I, M; ℝ⟯) (hf : _root_.HasCompactSupport f)
        (η : TwistedForm I M ℝ n) : (f • η).HasCompactSupport := by
      rw [← wedgeLeft_ofFunction]
      exact hc_cast (Nat.zero_add n)
        (TwistedForm.hasCompactSupport_wedgeLeft_of_left (hcomp_f f hf) η)
    have hcomp_mul (f g : C^∞⟮I, M; ℝ⟯) (hf : _root_.HasCompactSupport f) :
        _root_.HasCompactSupport (f * g) := hf.of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun x hx h0 ↦ hx (by change f x * g x = 0; rw [h0, zero_mul]))
    let ξ₁ := TwistedForm.cast h1r (TwistedForm.wedgeLeft dδu (D₁ du)) +
      TwistedForm.cast h1r (TwistedForm.wedgeLeft dδv (D₁ dv)) +
      (m ^ 2 : ℝ) • ((δu * u + δv * v) • vol)
    let ξ₂ := TwistedForm.cast h1r (TwistedForm.wedgeLeft dδu (D₁ dδu)) +
      TwistedForm.cast h1r (TwistedForm.wedgeLeft dδv (D₁ dδv)) +
      (m ^ 2 : ℝ) • ((δu * δu + δv * δv) • vol)
    have hdiff_form (s : ℝ) :
        let φPert : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
          ⟨fun x ↦ φ x + (s : ℂ) * δφ x,
            φ.contMDiff.add (contMDiff_complex_mul contMDiff_const δφ.contMDiff)⟩
        twistedMapCoeff Complex.reCLM
            (complexScalarLagrangian C ηInv vol h1r m φPert -
              complexScalarLagrangian C ηInv vol h1r m φ) =
          s • ξ₁ + (2⁻¹ * s ^ 2 : ℝ) • ξ₂ := by
      intro φPert
      have hre_p : scalarReFun φPert = u + s • δu := by
        ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, scalarReFun_apply]; dsimp only [φPert, u, δu]; simp
      have him_p : scalarImFun φPert = v + s • δv := by
        ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, scalarImFun_apply]; dsimp only [φPert, v, δv]; simp
      have hof_add (a b : C^∞⟮I, M; ℝ⟯) :
          SmoothForm.ofFunction (a + s • b) =
            SmoothForm.ofFunction a + s • SmoothForm.ofFunction b := by
        apply Subtype.ext; funext x; ext vec
        simp only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
          SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply, Pi.smul_apply,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          ContMDiffMap.coe_add, ContMDiffMap.coe_smul, smul_eq_mul]
      have hquad_kin (a b : SmoothForm I M ℝ 1) :
          TwistedForm.cast h1r (TwistedForm.wedgeLeft (a + s • b) (D₁ (a + s • b))) -
            TwistedForm.cast h1r (TwistedForm.wedgeLeft a (D₁ a)) =
          (2 * s) • TwistedForm.cast h1r (TwistedForm.wedgeLeft b (D₁ a)) +
            (s ^ 2) • TwistedForm.cast h1r (TwistedForm.wedgeLeft b (D₁ b)) := by
        have hsa : TwistedForm.cast h1r (TwistedForm.wedgeLeft a (D₁ b)) =
            TwistedForm.cast h1r (TwistedForm.wedgeLeft b (D₁ a)) := by
          dsimp only [D₁]
          rw [oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r a b,
            oneForm_wedge_hodgeDual_eq C ηInv hη vol h1r b a]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [hη.apply ν μ, mul_comm]
        have hD_smul : D₁ (s • b) = s • D₁ b := (D₁.restrictScalars ℝ).map_smul s b
        rw [D₁.map_add, hD_smul]
        simp only [map_add, LinearMap.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearEquiv.map_smul]
        rw [hsa, show (2 * s : ℝ) = s + s by ring, show s ^ 2 = s * s by ring]; module
      have hquad_mass (a b : C^∞⟮I, M; ℝ⟯) :
          ((a + s • b) * (a + s • b) - a * a) • vol =
            (2 * s) • ((b * a) • vol) + (s ^ 2) • ((b * b) • vol) := by
        rw [show (a + s • b) * (a + s • b) - a * a =
            (2 * s : ℝ) • (b * a) + (s ^ 2 : ℝ) • (b * b) by
              ext x; simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_add,
                ContMDiffMap.coe_smul, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul]; ring, add_smul, smul_assoc, smul_assoc]
      have hdm (a b : SmoothForm I M ℝ 0) : mextDerivₗ I 0 (a + s • b) =
          mextDerivₗ I 0 a + s • mextDerivₗ I 0 b := by rw [map_add, LinearMap.map_smul]
      rw [map_sub, re_complexScalarLagrangian, re_complexScalarLagrangian, hre_p, him_p,
        hof_add u δu, hof_add v δv, add_sub_add_comm, ← smul_sub, ← smul_sub,
        hdm u0 δu0, hdm v0 δv0]
      change (2⁻¹ : ℝ) • (TwistedForm.cast h1r
            (TwistedForm.wedgeLeft (du + s • dδu) (D₁ (du + s • dδu)) +
              TwistedForm.wedgeLeft (dv + s • dδv) (D₁ (dv + s • dδv))) -
          TwistedForm.cast h1r
            (TwistedForm.wedgeLeft du (D₁ du) + TwistedForm.wedgeLeft dv (D₁ dv))) +
        (2⁻¹ * m ^ 2 : ℝ) • (((u + s • δu) * (u + s • δu) + (v + s • δv) * (v + s • δv)) • vol -
          (u * u + v * v) • vol) = _
      rw [(TwistedForm.cast h1r).map_add, (TwistedForm.cast h1r).map_add, add_sub_add_comm,
        hquad_kin du dδu, hquad_kin dv dδv, ← sub_smul,
        show (u + s • δu) * (u + s • δu) + (v + s • δv) * (v + s • δv) - (u * u + v * v) =
          ((u + s • δu) * (u + s • δu) - u * u) + ((v + s • δv) * (v + s • δv) - v * v) by ring,
        add_smul, hquad_mass u δu, hquad_mass v δv]
      dsimp only [ξ₁, ξ₂]; simp only [smul_add, smul_smul, add_smul]
      rw [show (2⁻¹ : ℝ) * (2 * s) = s by ring,
        show (2⁻¹ * m ^ 2 : ℝ) * (2 * s) = s * m ^ 2 by ring,
        show (2⁻¹ * m ^ 2 : ℝ) * s ^ 2 = (2⁻¹ * s ^ 2) * m ^ 2 by ring]
      simp only [← smul_assoc]; abel
    have hc_quad (a₁ a₂ b₁ b₂ : SmoothForm I M ℝ 1)
        (ha₁ : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) a₁.1))
        (ha₂ : IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) a₂.1))
        (f₁ f₂ : C^∞⟮I, M; ℝ⟯)
        (hf₁ : _root_.HasCompactSupport f₁) (hf₂ : _root_.HasCompactSupport f₂) :
        (TwistedForm.cast h1r (TwistedForm.wedgeLeft a₁ (D₁ b₁)) +
          TwistedForm.cast h1r (TwistedForm.wedgeLeft a₂ (D₁ b₂)) +
          (m ^ 2 : ℝ) • ((f₁ + f₂) • vol)).HasCompactSupport := by
      rw [add_smul, smul_add]
      exact ((hc_cast h1r (TwistedForm.hasCompactSupport_wedgeLeft_of_left ha₁ _)).add
        (hc_cast h1r (TwistedForm.hasCompactSupport_wedgeLeft_of_left ha₂ _))).add
        (((hc_smul _ hf₁ vol).smul_real _).add ((hc_smul _ hf₂ vol).smul_real _))
    have hc₁ : ξ₁.HasCompactSupport :=
      hc_quad dδu dδv du dv hc_du hc_dv (δu * u) (δv * v)
        (hcomp_mul _ _ hcomp_re) (hcomp_mul _ _ hcomp_im)
    have hc₂ : ξ₂.HasCompactSupport :=
      hc_quad dδu dδv dδu dδv hc_du hc_dv (δu * δu) (δv * δv)
        (hcomp_mul _ _ hcomp_re) (hcomp_mul _ _ hcomp_im)
    have hact_eq : complexScalarActionDiff C ηInv vol h1r m φ δφ = fun s ↦
        s * TwistedForm.integral C.dim_eq ξ₁ +
          (2⁻¹ * s ^ 2) * TwistedForm.integral C.dim_eq ξ₂ := by
      funext s; dsimp only [complexScalarActionDiff]
      rw [hdiff_form s, TwistedForm.integral_add C.dim_eq (hc₁.smul_real s) (hc₂.smul_real _),
        TwistedForm.integral_smul, TwistedForm.integral_smul]
    have hstokes (w : C^∞⟮I, M; ℝ⟯) (hw : _root_.HasCompactSupport w) (g : C^∞⟮I, M; ℝ⟯) :
        TwistedForm.integral C.dim_eq (TwistedForm.cast h1r (TwistedForm.wedgeLeft
            (mextDerivₗ I 0 (SmoothForm.ofFunction w))
            (D₁ (mextDerivₗ I 0 (SmoothForm.ofFunction g))))) =
          -TwistedForm.integral C.dim_eq (w • TwistedForm.cast (show r + 1 = n by omega)
              (TwistedForm.extDeriv r (D₁ (mextDerivₗ I 0 (SmoothForm.ofFunction g))))) := by
      let w0 := SmoothForm.ofFunction w
      let H := D₁ (mextDerivₗ I 0 (SmoothForm.ofFunction g))
      have hm := congrArg (TwistedForm.cast (show r + 1 = n by omega))
        (maxwell_potential_leibniz (show (0 + 1) + r = r + 1 by omega) w0 H)
      rw [TwistedForm.cast_cast] at hm
      simp only [pow_zero, one_smul, map_sub, TwistedForm.cast_cast] at hm
      rw [hm]
      have hcw0 := hcomp_f w hw
      have hcbd :
          (TwistedForm.cast (Nat.zero_add r) (TwistedForm.wedgeLeft w0 H)).HasCompactSupport :=
        hc_cast (Nat.zero_add r) (TwistedForm.hasCompactSupport_wedgeLeft_of_left hcw0 H)
      have hcext : (TwistedForm.cast (show r + 1 = n by omega)
          (TwistedForm.extDeriv r (TwistedForm.cast (Nat.zero_add r)
            (TwistedForm.wedgeLeft w0 H)))).HasCompactSupport := hc_cast _ <| by
        have hc' := hcbd
        rw [TwistedForm.hasCompactSupport_iff] at hc'
        rw [TwistedForm.hasCompactSupport_iff, TwistedForm.toCoverForm_extDeriv, mextDerivₗ_apply]
        exact hc'.of_isClosed_subset (isClosed_tsupport _) (RoughForm.tsupport_mextDeriv_subset _)
      have hcel : (TwistedForm.cast (show 0 + (r + 1) = n by omega)
          (TwistedForm.wedgeLeft w0 (TwistedForm.extDeriv r H))).HasCompactSupport :=
        hc_cast _ (TwistedForm.hasCompactSupport_wedgeLeft_of_left hcw0 _)
      rw [TwistedForm.integral_sub C.dim_eq hcext hcel,
        integral_cast_eq (show r + 1 = n by omega) C.dim_eq _,
        TwistedForm.integral_extDeriv_eq_zero _ hcbd, zero_sub,
        cast_wedgeLeft_ofFunction (show r + 1 = n by omega) w (TwistedForm.extDeriv r H)]
    have hmass_term (w g : C^∞⟮I, M; ℝ⟯) : (w * g) • vol =
        w • C.coframeHodgeDual ηInv vol (Nat.zero_add n) (SmoothForm.ofFunction g) := by
      rw [coframeHodgeDual_ofFunction, smul_smul]
    have hint_ξ₁ : TwistedForm.integral C.dim_eq ξ₁ =
        TwistedForm.integral C.dim_eq (δu • Rre) + TwistedForm.integral C.dim_eq (δv • Rim) := by
      have hc_du_int := hc_cast h1r (TwistedForm.hasCompactSupport_wedgeLeft_of_left hc_du (D₁ du))
      have hc_dv_int := hc_cast h1r (TwistedForm.hasCompactSupport_wedgeLeft_of_left hc_dv (D₁ dv))
      have hc_m_u := (hc_smul _ (hcomp_mul δu u hcomp_re) vol).smul_real (m ^ 2)
      have hc_m_v := (hc_smul _ (hcomp_mul δv v hcomp_im) vol).smul_real (m ^ 2)
      have hR_int (w : C^∞⟮I, M; ℝ⟯) (hw : _root_.HasCompactSupport w)
          (A B : TwistedForm I M ℝ n) :
          TwistedForm.integral C.dim_eq (w • ((m ^ 2 : ℝ) • A - B)) =
            m ^ 2 * TwistedForm.integral C.dim_eq (w • A) -
              TwistedForm.integral C.dim_eq (w • B) := by
        rw [smul_sub, TwistedForm.integral_sub C.dim_eq (hc_smul _ hw _) (hc_smul _ hw _),
          smul_comm, TwistedForm.integral_smul]
      rw [show ξ₁ = (TwistedForm.cast h1r (TwistedForm.wedgeLeft dδu (D₁ du)) +
              (m ^ 2 : ℝ) • ((δu * u) • vol)) +
            (TwistedForm.cast h1r (TwistedForm.wedgeLeft dδv (D₁ dv)) +
              (m ^ 2 : ℝ) • ((δv * v) • vol)) by dsimp only [ξ₁]; rw [add_smul, smul_add]; abel,
        TwistedForm.integral_add C.dim_eq (hc_du_int.add hc_m_u) (hc_dv_int.add hc_m_v),
        TwistedForm.integral_add C.dim_eq hc_du_int hc_m_u,
        TwistedForm.integral_add C.dim_eq hc_dv_int hc_m_v,
        hstokes δu hcomp_re u, hstokes δv hcomp_im v, hmass_term δu u, hmass_term δv v,
        TwistedForm.integral_smul, TwistedForm.integral_smul]
      dsimp only [Rre, Rim, u0, v0, du, dv]
      rw [hR_int δu hcomp_re, hR_int δv hcomp_im]; ring
    rw [hact_eq, hint_ξ₁]
    have hp1 := ((hasDerivAt_id (0 : ℝ)).mul_const (TwistedForm.integral C.dim_eq (δu • Rre) +
      TwistedForm.integral C.dim_eq (δv • Rim))).congr_deriv (one_mul _)
    have hp2 : HasDerivAt (fun s : ℝ ↦ (2⁻¹ * s ^ 2) * TwistedForm.integral C.dim_eq ξ₂) 0 0 := by
      rw [show (fun s : ℝ ↦ (2⁻¹ * s ^ 2) * TwistedForm.integral C.dim_eq ξ₂) =
          fun s : ℝ ↦ (2⁻¹ * TwistedForm.integral C.dim_eq ξ₂) * (s * s) by funext s; ring]
      exact (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul
        (2⁻¹ * TwistedForm.integral C.dim_eq ξ₂)).congr_deriv (by simp)
    exact (hp1.add hp2).congr_deriv (add_zero _)
  rw [complexScalar_fieldEquation_iff_re_im]
  constructor
  · rintro ⟨hre, him⟩ δφ hδφ
    have hRre : Rre = 0 := by dsimp [Rre, D₁, du, u0, u]; rw [hre]; exact sub_self _
    have hRim : Rim = 0 := by dsimp [Rim, D₁, dv, v0, v]; rw [him]; exact sub_self _
    have hd := hderiv δφ hδφ
    rwa [hRre, hRim, smul_zero, smul_zero, TwistedForm.integral_zero, add_zero] at hd
  · intro hstat
    have : NeZero n := ⟨by omega⟩
    let cTest (c : ℂ) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
      ⟨fun x ↦ c * (f x : ℂ), contMDiff_complex_mul contMDiff_const
        (Complex.ofRealCLM.contDiff.comp_contMDiff f.contMDiff)⟩
    have htest (c : ℂ) (f : C^∞⟮I, M; ℝ⟯) (hf : _root_.HasCompactSupport f) :
        _root_.HasCompactSupport (cTest c f) :=
      hf.of_isClosed_subset (isClosed_tsupport _)
        (closure_mono fun x hx h0 ↦ hx (by dsimp [cTest]; simp [h0]))
    have hRre0 : Rre = 0 :=
      TwistedForm.eq_zero_of_forall_integral_smul_eq_zero C.dim_eq Rre fun f hf ↦ by
        have h0 := (hderiv _ (htest 1 f hf)).unique (hstat _ (htest 1 f hf))
        have hre1 : scalarReFun (cTest 1 f) = f := by ext x; rw [scalarReFun_apply]; simp [cTest]
        have him1 : scalarImFun (cTest 1 f) = 0 := by
          ext x; rw [scalarImFun_apply, ContMDiffMap.coe_zero, Pi.zero_apply]; simp [cTest]
        rwa [hre1, him1, zero_smul, TwistedForm.integral_zero, add_zero] at h0
    have hRim0 : Rim = 0 :=
      TwistedForm.eq_zero_of_forall_integral_smul_eq_zero C.dim_eq Rim fun f hf ↦ by
        have h0 := (hderiv _ (htest Complex.I f hf)).unique (hstat _ (htest Complex.I f hf))
        have hreI : scalarReFun (cTest Complex.I f) = 0 := by
          ext x; rw [scalarReFun_apply, ContMDiffMap.coe_zero, Pi.zero_apply]; simp [cTest]
        have himI : scalarImFun (cTest Complex.I f) = f := by
          ext x; rw [scalarImFun_apply]; simp [cTest]
        rwa [hreI, himI, zero_smul, TwistedForm.integral_zero, zero_add] at h0
    exact ⟨(sub_eq_zero.mp hRre0).symm, (sub_eq_zero.mp hRim0).symm⟩

/-- **Kinetic energy-momentum current `{}^{(1)}Σ_α` of a complex scalar field
(`main.tex` Eq. (101), line 701).**
`{}^{(1)}Σ_α = (1 / 2) (dφ ∧ (e_α ⌋ *d\overline{φ}) + (e_α ⌋ dφ) ∧ *d\overline{φ})`. -/
def complexScalarKineticCurrent {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (h1r : 1 + (r + 1) = n)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (α : Fin n) : TwistedForm I M ℂ (r + 1) :=
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let hd_bar := complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ)
  (2⁻¹ : ℝ) •
    (TwistedForm.cast (Nat.add_comm 1 r)
        (wedgeComplexLeft dφ (hd_bar.interior (C.frame α))) +
      TwistedForm.cast (Nat.zero_add (r + 1))
        (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar))

/-- Complex scalar multiplication `f • η` on `TwistedForm I M ℂ k` for smooth `f : M → ℂ`. -/
def smulComplexFunTwisted {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (η : TwistedForm I M ℂ k) :
    TwistedForm I M ℂ k :=
  TwistedForm.cast (Nat.zero_add k) (wedgeComplexLeft (SmoothForm.ofFunction f) η)

@[simp]
theorem toCoverForm_smulComplexFunTwisted_apply {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (η : TwistedForm I M ℂ k) (p : OrientationCover I M) (v : Fin k → TangentSpace I p) :
    (smulComplexFunTwisted f η).toCoverForm.1 p v = f p.proj * η.toCoverForm.1 p v := by
  let f0 := SmoothForm.ofFunction f
  have heq_re : twistedMapCoeff Complex.reCLM (smulComplexFunTwisted f η) =
      scalarReFun f • twistedMapCoeff Complex.reCLM η -
        scalarImFun f • twistedMapCoeff Complex.imCLM η := by
    unfold smulComplexFunTwisted
    rw [cast_twistedMapCoeff, (re_im_wedgeComplexLeft f0 η).1, map_sub,
      mapCoeff_re_ofFunction, mapCoeff_im_ofFunction, wedgeLeft_ofFunction, wedgeLeft_ofFunction]
  have heq_im : twistedMapCoeff Complex.imCLM (smulComplexFunTwisted f η) =
      scalarReFun f • twistedMapCoeff Complex.imCLM η +
        scalarImFun f • twistedMapCoeff Complex.reCLM η := by
    unfold smulComplexFunTwisted
    rw [cast_twistedMapCoeff, (re_im_wedgeComplexLeft f0 η).2, map_add,
      mapCoeff_re_ofFunction, mapCoeff_im_ofFunction, wedgeLeft_ofFunction, wedgeLeft_ofFunction]
  apply Complex.ext
  · have h1 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) heq_re
    simp only [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, TwistedForm.toCoverForm_sub,
      TwistedForm.toCoverForm_smul_contMDiffMap, Submodule.coe_sub,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, scalarReFun_apply,
      scalarImFun_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply, smul_eq_mul] at h1
    rw [h1, Complex.mul_re]
  · have h2 := congrArg (fun ξ : TwistedForm I M ℝ k ↦ ξ.toCoverForm.1 p v) heq_im
    simp only [toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, TwistedForm.toCoverForm_add,
      TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.add_toRoughForm,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, scalarReFun_apply,
      scalarImFun_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul] at h2
    rw [h2, Complex.mul_im]

private theorem interior_cast_wedgeComplexLeft_one {n r : ℕ} (C : SmoothCoframe I M n)
    (dφ : SmoothForm I M ℂ (0 + 1)) (hd_bar : TwistedForm I M ℂ (r + 1)) (α : Fin n) :
    (TwistedForm.cast (Nat.add_comm 1 (r + 1)) (wedgeComplexLeft dφ hd_bar)).interior
        (C.frame α) =
      TwistedForm.cast (Nat.zero_add (r + 1))
          (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar) -
        TwistedForm.cast (Nat.add_comm 1 r)
          (wedgeComplexLeft dφ (hd_bar.interior (C.frame α))) := by
  have hantideriv_raw :
      (wedgeComplexLeft dφ hd_bar).interior (C.frame α) =
        TwistedForm.cast (show 0 + (r + 1) = 0 + 1 + r by omega)
            (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar) -
          wedgeComplexLeft dφ (hd_bar.interior (C.frame α)) := by
    ext1; apply Subtype.ext; funext p; ext v
    rw [TwistedForm.toCoverForm_interior, wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      SmoothForm.coe_interior, SmoothForm.coe_wedgeWith, RoughForm.interior_wedgeWith_apply,
      pow_one, neg_one_smul, ← sub_eq_add_neg, TwistedForm.toCoverForm_sub,
      TwistedForm.toCoverForm_cast, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, SmoothForm.cast_apply, wedgeComplexLeft,
      wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft,
      TwistedForm.toCoverForm_wedgeWithLeft, SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith,
      ← SmoothForm.coe_interior (TwistedForm.liftUntwisted dφ)
        (TwistedForm.liftVectorField (C.frame α)),
      TwistedForm.interior_liftUntwisted,
      ← SmoothForm.coe_interior hd_bar.toCoverForm (TwistedForm.liftVectorField (C.frame α)),
      ← TwistedForm.toCoverForm_interior]
  have hcast_int :
      (TwistedForm.cast (Nat.add_comm 1 (r + 1)) (wedgeComplexLeft dφ hd_bar)).interior
          (C.frame α) =
        TwistedForm.cast (Nat.add_comm 1 r)
          ((wedgeComplexLeft dφ hd_bar).interior (C.frame α)) := by
    ext1; apply Subtype.ext; funext p; ext vec
    simp only [TwistedForm.toCoverForm_interior, TwistedForm.toCoverForm_cast,
      SmoothForm.interior_apply, SmoothForm.cast_apply]
    congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcast_int, hantideriv_raw, map_sub, TwistedForm.cast_cast]

private theorem kinetic_wedge_eq_sum {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + (r + 1) = n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
    TwistedForm.cast h1r
        (wedgeComplexLeft dφ (complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ))) =
      ∑ μ : Fin n, ∑ ν : Fin n,
        ηInv μ ν • smulComplexFunTwisted
          (complexSmoothMul (frameDerivComplex C φ μ)
            (complexSmoothConj (frameDerivComplex C φ ν)))
          (twistedMapCoeff Complex.ofRealCLM vol) := by
  intro dφ
  have hk0 := complexScalarLagrangian_eq_scalar_vol C ηInv hη vol h1r 0 φ
  simp only [complexScalarLagrangian, zero_pow two_ne_zero, mul_zero, zero_smul, add_zero] at hk0
  have hmul2 := congrArg ((2 : ℝ) • ·) hk0
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at hmul2
  change TwistedForm.cast h1r (wedgeComplexLeft dφ _) = _ at hmul2
  rw [hmul2]; ext1; apply Subtype.ext; funext p; ext vec
  have hx := complexScalarDensity_apply C ηInv hη 0 φ p.proj
  simp only [zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at hx
  have hx2 : (⟨2 * complexScalarDensity C ηInv 0 φ p.proj, 0⟩ : ℂ) =
      ∑ μ : Fin n, ∑ ν : Fin n, (ηInv μ ν : ℂ) *
        (complexSmoothMul (frameDerivComplex C φ μ)
          (complexSmoothConj (frameDerivComplex C φ ν))) p.proj := by
    simpa [Complex.ext_iff, mul_assoc] using congrArg ((2 : ℂ) * ·) hx
  simp only [← LinearMap.map_smul, toCoverForm_twistedMapCoeff,
    TwistedForm.toCoverForm_smul_real, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.smul_contMDiffMap_apply,
    TwistedForm.liftSmoothFun_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc]
  have hlhs_val :
      (2 : ℂ) * (complexScalarDensity C ηInv 0 φ p.proj : ℂ) * (vol.toCoverForm.1 p vec : ℂ) =
        (⟨2 * complexScalarDensity C ηInv 0 φ p.proj, 0⟩ : ℂ) *
          (vol.toCoverForm.1 p vec : ℂ) := by congr 1; apply Complex.ext <;> simp
  rw [hlhs_val, hx2, Finset.sum_mul, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_mul, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul,
    toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  ring

/-- **Component formula for `{}^{(1)}Σ_α` (`main.tex` Eq. (102), line 705).**
When `ηInv` is symmetric (`1 + (r + 1) = n`, in particular `n = 4, r = 2`),
`{}^{(1)}Σ_α = (1 / 2) ∑_{μ,ν,β} (φ_μ \overline{φ}_ν) (2 δ^μ_α η^{βν} - δ^β_α η^{μν})`
`• (e_β ⌋ vol)`. -/
theorem complexScalarKineticCurrent_eq_components {n r : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (h1r : 1 + (r + 1) = n) (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (α : Fin n) :
    complexScalarKineticCurrent C ηInv vol h1r φ α =
      (2⁻¹ : ℝ) •
        ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
          ((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
              (if β = α then 1 else 0) * ηInv μ ν) : ℝ) •
            smulComplexFunTwisted
              (complexSmoothMul (frameDerivComplex C φ μ)
                (complexSmoothConj (frameDerivComplex C φ ν)))
              (twistedMapCoeff Complex.ofRealCLM
                ((TwistedForm.cast (show n = (r + 1) + 1 by omega) vol).interior
                  (C.frame β))) := by
  let dφ := mextDerivₗ I 0 (SmoothForm.ofFunction φ)
  let hd_bar := complexCoframeHodgeDual C ηInv vol h1r (complexFormConj dφ)
  let fKin (μ ν : Fin n) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    complexSmoothMul (frameDerivComplex C φ μ) (complexSmoothConj (frameDerivComplex C φ ν))
  let volInt (β : Fin n) :=
    (TwistedForm.cast (show n = (r + 1) + 1 by omega) vol).interior (C.frame β)
  have hrewrite_cur :
      complexScalarKineticCurrent C ηInv vol h1r φ α =
        (2⁻¹ : ℝ) • ((2 : ℝ) • TwistedForm.cast (Nat.zero_add (r + 1))
              (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar) -
            (TwistedForm.cast (Nat.add_comm 1 (r + 1))
              (wedgeComplexLeft dφ hd_bar)).interior (C.frame α)) := by
    unfold complexScalarKineticCurrent
    change (2⁻¹ : ℝ) • (TwistedForm.cast (Nat.add_comm 1 r)
          (wedgeComplexLeft dφ (hd_bar.interior (C.frame α))) +
        TwistedForm.cast (Nat.zero_add (r + 1))
          (wedgeComplexLeft (dφ.interior (C.frame α)) hd_bar)) = _
    congr 1; rw [interior_cast_wedgeComplexLeft_one C dφ hd_bar α, two_smul]; abel
  rw [hrewrite_cur]; congr 1
  have hterm_wedge :
      TwistedForm.cast h1r (wedgeComplexLeft dφ hd_bar) =
        ∑ μ : Fin n, ∑ ν : Fin n,
          ηInv μ ν • smulComplexFunTwisted (fKin μ ν)
            (twistedMapCoeff Complex.ofRealCLM vol) :=
    kinetic_wedge_eq_sum C ηInv hη vol h1r φ
  have hhd_bar : hd_bar =
      ∑ ν : Fin n, ∑ β : Fin n, ηInv ν β • smulComplexFunTwisted
        (complexSmoothConj (frameDerivComplex C φ ν))
        (twistedMapCoeff Complex.ofRealCLM (volInt β)) := by
    have hexp_1 (w : SmoothForm I M ℝ 1) :
        C.coframeHodgeDual ηInv vol h1r w =
          ∑ ν : Fin n, ∑ β : Fin n, ηInv ν β •
            (SmoothForm.evalVectorField w (C.frame ν) • volInt β) := by
      conv_lhs => rw [oneForm_eq_sum_coframe C w]
      rw [map_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [LinearMap.map_smul, C.coframeHodgeDual_coframe ηInv vol h1r ν, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ by rw [smul_comm]
    have hcre : SmoothForm.mapCoeff Complex.reCLM (complexFormConj dφ) =
        SmoothForm.mapCoeff Complex.reCLM dφ := by
      apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
    have hcim : SmoothForm.mapCoeff Complex.imCLM (complexFormConj dφ) =
        -SmoothForm.mapCoeff Complex.imCLM dφ := by
      apply Subtype.ext; funext x; ext vec; simp [complexFormConj, RoughForm.mapCoeff_apply]
    have hI_ap (z : ℝ) : (Complex.I • Complex.ofRealCLM) z = Complex.I * (z : ℂ) := rfl
    ext1; apply Subtype.ext; funext p; ext vec
    change (complexTwistedOfReIm
        (C.coframeHodgeDual ηInv vol h1r (SmoothForm.mapCoeff Complex.reCLM (complexFormConj dφ)))
        (C.coframeHodgeDual ηInv vol h1r
          (SmoothForm.mapCoeff Complex.imCLM (complexFormConj dφ)))).toCoverForm.1 p vec = _
    rw [hcre, hcim, map_neg, hexp_1, hexp_1, complexTwistedOfReIm, map_neg]
    simp only [map_sum, LinearMap.map_smul, TwistedForm.toCoverForm_add,
      TwistedForm.toCoverForm_neg, TwistedForm.toCoverForm_sum, TwistedForm.toCoverForm_smul_real,
      toCoverForm_twistedMapCoeff, TwistedForm.toCoverForm_smul_contMDiffMap,
      SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, smoothForm_sum_apply_any,
      SmoothForm.smul_toRoughForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, hI_ap,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      complexSmoothConj_apply]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, frameDerivComplex_re,
        frameDerivComplex_im] <;> ring
  have hdφ_int : dφ.interior (C.frame α) = SmoothForm.ofFunction (frameDerivComplex C φ α) := by
    apply Subtype.ext; funext x; ext vec
    rcases Subsingleton.elim vec 0 with rfl
    rw [SmoothForm.interior_apply, show Matrix.vecCons (C.frame α x)
        (0 : Fin 0 → TangentSpace I x) = ![C.frame α x] by ext i; fin_cases i; rfl,
      SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    apply Complex.ext <;>
      simp only [frameDerivComplex_re, frameDerivComplex_im, SmoothForm.evalVectorField_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply, Complex.reCLM_apply, Complex.imCLM_apply] <;> rfl
  ext1; apply Subtype.ext; funext p; ext vec; rw [hdφ_int]
  conv_lhs => rw [TwistedForm.toCoverForm_sub, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply]
  have hαα : (if α = α then (1 : ℝ) else 0) = 1 := by simp
  have hp1 :
      ((2 : ℝ) • TwistedForm.cast (Nat.zero_add (r + 1))
          (wedgeComplexLeft (SmoothForm.ofFunction (frameDerivComplex C φ α))
            hd_bar)).toCoverForm.1 p vec =
      ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
        (2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν : ℂ) *
          (fKin μ ν p.proj * ((volInt β).toCoverForm.1 p vec : ℂ)) := by
    change ((2 : ℝ) • smulComplexFunTwisted (frameDerivComplex C φ α) hd_bar).toCoverForm.1
        p vec = _
    rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, toCoverForm_smulComplexFunTwisted_apply, hhd_bar,
      TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, Complex.real_smul,
      Finset.mul_sum, Finset.mul_sum]
    symm; rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, Complex.real_smul,
        toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
        SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, hη.apply β ν,
        hαα, complexSmoothConj_apply]
      dsimp only [fKin]; rw [complexSmoothMul_apply, complexSmoothConj_apply]; push_cast; ring
    · intro μ _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hp2 :
      ((TwistedForm.cast (Nat.add_comm 1 (r + 1))
          (wedgeComplexLeft dφ hd_bar)).interior (C.frame α)).toCoverForm.1 p vec =
      ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
        ((if β = α then (1 : ℝ) else 0) * ηInv μ ν : ℂ) *
          (fKin μ ν p.proj * ((volInt β).toCoverForm.1 p vec : ℂ)) := by
    have hsplit_cast :
        TwistedForm.cast (Nat.add_comm 1 (r + 1)) (wedgeComplexLeft dφ hd_bar) =
          TwistedForm.cast (show n = (r + 1) + 1 by omega)
            (TwistedForm.cast h1r (wedgeComplexLeft dφ hd_bar)) := by rw [TwistedForm.cast_cast]
    rw [hsplit_cast, hterm_wedge, TwistedForm.toCoverForm_interior, SmoothForm.interior_apply,
      TwistedForm.toCoverForm_cast, SmoothForm.cast_apply, TwistedForm.toCoverForm_sum,
      smoothForm_sum_apply_any]
    symm; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · dsimp only [volInt]
      rw [hαα, TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm,
        Pi.smul_apply, ContinuousAlternatingMap.smul_apply, Complex.real_smul,
        toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
        SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
        TwistedForm.toCoverForm_interior, SmoothForm.interior_apply, TwistedForm.toCoverForm_cast,
        SmoothForm.cast_apply]
      push_cast; ring
    · intro β _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hp1, hp2, ← Finset.sum_sub_distrib, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_sub_distrib, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, Complex.real_smul,
    toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
    SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  dsimp only [fKin, volInt]; push_cast; ring

/-- **Mass energy-momentum current under `⋄φ = -m^2 *\overline{φ}` (matching `{}^{(2)}L = +(1 / 2)
m^2 φ *\overline{φ}` in Eq. (97)).**
Gives `{}^{(2)}Σ_α = -(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)`. -/
theorem scalarMassCurrent_canonical {r : ℕ} (C : SmoothCoframe I M (r + 1))
    (ηInv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (vol : TwistedForm I M ℝ (r + 1)) (m : ℝ)
    (u : C^∞⟮I, M; ℝ⟯) (α : Fin (r + 1)) :
    hilbertCurrent C (Nat.zero_add (r + 1)) (SmoothForm.ofFunction u)
        (-(m ^ 2 : ℝ) • C.coframeHodgeDual ηInv vol (Nat.zero_add (r + 1))
          (SmoothForm.ofFunction u)) α =
      (-(2⁻¹ * m ^ 2 : ℝ)) • ((u * u) • vol.interior (C.frame α)) := by
  rw [hilbertCurrent_zero_source, maxwellLagrangianForm_def, coframeHodgeDual_ofFunction,
    LinearMap.map_smul, LinearEquiv.map_smul, wedgeLeft_ofFunction, smul_smul, smul_smul,
    TwistedForm.interior_smul, TwistedForm.interior_smul_contMDiffMap, ← neg_smul]
  congr 1; ring

/-- **Mass energy-momentum current under `⋄φ = +m^2 *\overline{φ}` (`main.tex` line 709).**
Gives `{}^{(2)}Σ_α = +(1 / 2) m^2 |φ|^2 (e_α ⌋ vol)`. -/
theorem scalarMassCurrent_positiveDual {r : ℕ} (C : SmoothCoframe I M (r + 1))
    (ηInv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) (vol : TwistedForm I M ℝ (r + 1)) (m : ℝ)
    (u : C^∞⟮I, M; ℝ⟯) (α : Fin (r + 1)) :
    hilbertCurrent C (Nat.zero_add (r + 1)) (SmoothForm.ofFunction u)
        ((m ^ 2 : ℝ) • C.coframeHodgeDual ηInv vol (Nat.zero_add (r + 1))
          (SmoothForm.ofFunction u)) α =
      (2⁻¹ * m ^ 2 : ℝ) • ((u * u) • vol.interior (C.frame α)) := by
  rw [hilbertCurrent_zero_source, maxwellLagrangianForm_def, coframeHodgeDual_ofFunction,
    LinearMap.map_smul, LinearEquiv.map_smul, wedgeLeft_ofFunction, smul_smul, smul_smul,
    TwistedForm.interior_smul, TwistedForm.interior_smul_contMDiffMap, ← neg_smul]
  congr 1; ring

/-- **`4`-dimensional trace identity for the complex scalar field with Eq. (103) mass
current (`main.tex` line 721):
`∑_α ϑ^α ∧ ({}^{(1)}Σ_α + {}^{(2)}Σ_α) = (-η^{μν} φ_μ \overline{φ}_ν + 2 m^2 |φ|^2) vol`.** -/
theorem complexScalar_trace_positiveDual (C : SmoothCoframe I M 4)
    (ηInv : Matrix (Fin 4) (Fin 4) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ 4) (m : ℝ)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    let cur₂ : Fin 4 → TwistedForm I M ℂ 3 := fun α ↦
      (2⁻¹ * m ^ 2 : ℝ) •
        smulComplexFunTwisted (complexSmoothMul φ (complexSmoothConj φ))
          (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame α)))
    (∑ α : Fin 4,
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft
          (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α + cur₂ α))) =
      smulComplexFunTwisted (complexScalarTraceDensity C ηInv (2 * m ^ 2) φ)
        (twistedMapCoeff Complex.ofRealCLM vol) := by
  intro cur₂
  have hwedge_int (α β : Fin 4) (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
      wedgeComplexLeft (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (smulComplexFunTwisted f
            (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame β)))) =
      (if α = β then (1 : ℝ) else 0) •
        smulComplexFunTwisted f (twistedMapCoeff Complex.ofRealCLM vol) := by
    have hreal :
        TwistedForm.cast (show 1 + 3 = 4 by rfl)
          (TwistedForm.wedgeLeft (C.coframe α) (vol.interior (C.frame β))) =
        (kroneckerFun (I := I) (M := M) α β) • vol := by
      have htop := C.coframe_wedge_interior_top_twisted β α vol
      rw [kroneckerFun_comm] at htop
      simpa [wedgeInteriorTwisted_succ] using htop
    ext1; apply Subtype.ext; funext p; ext vec
    have hr_p := congrArg (fun ξ : TwistedForm I M ℝ 4 ↦ ξ.toCoverForm.1 p vec) hreal
    simp only [TwistedForm.toCoverForm_cast, TwistedForm.toCoverForm_wedgeLeft,
      TwistedForm.toCoverForm_smul_contMDiffMap, SmoothForm.cast_apply, Fin.cast_refl,
      Function.comp_id, SmoothForm.smul_contMDiffMap_apply, TwistedForm.liftSmoothFun_apply,
      kroneckerFun_apply, smul_eq_mul] at hr_p
    have hlift_re :
        TwistedForm.liftUntwisted (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α)) =
          SmoothForm.mapCoeff Complex.ofRealCLM (TwistedForm.liftUntwisted (C.coframe α)) := by
      apply Subtype.ext; funext q; ext u; simp [RoughForm.mapCoeff_apply]
    have hpull_f :
        (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
          (SmoothForm.mapCoeff Complex.ofRealCLM (TwistedForm.liftUntwisted (C.coframe α)))
          (smulComplexFunTwisted f
            (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame β)))).toCoverForm).1 p vec =
        f p.proj *
          (((SmoothForm.wedge (TwistedForm.liftUntwisted (C.coframe α))
            (vol.interior (C.frame β)).toCoverForm).1 p vec : ℝ) : ℂ) := by
      rw [SmoothForm.wedgeWith_apply, SmoothForm.wedge_apply, Complex.real_smul]
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
        ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply, Units.smul_def, zsmul_eq_mul,
        smul_eq_mul, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum,
        Complex.ofReal_intCast]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [wedgeComplexLeft, TwistedForm.toCoverForm_wedgeWithLeft, hlift_re, hpull_f,
      congrArg (fun x : ℝ ↦ (x : ℂ)) hr_p, TwistedForm.toCoverForm_smul_real,
      SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      Complex.real_smul, toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_mul]
    ring
  let fKin (μ ν : Fin 4) : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    complexSmoothMul (frameDerivComplex C φ μ) (complexSmoothConj (frameDerivComplex C φ ν))
  let fSq : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := complexSmoothMul φ (complexSmoothConj φ)
  let volC := twistedMapCoeff Complex.ofRealCLM vol
  have hexp_α (α : Fin 4) :
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α + cur₂ α)) =
      (2⁻¹ : ℝ) • (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
          (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
              (if β = α then 1 else 0) * ηInv μ ν) *
            (if α = β then 1 else 0)) : ℝ) • smulComplexFunTwisted (fKin μ ν) volC) +
      (((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0)) : ℝ) • smulComplexFunTwisted fSq volC := by
    dsimp only [cur₂, fKin, fSq, volC]
    rw [TwistedForm.cast_rfl,
      complexScalarKineticCurrent_eq_components (r := 2) C ηInv hη vol rfl φ α,
      TwistedForm.cast_rfl, map_add, LinearMap.map_smul, LinearMap.map_smul, hwedge_int, smul_smul]
    congr 2; simp_rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun β _ ↦ by rw [LinearMap.map_smul, hwedge_int, smul_smul]
  rw [Finset.sum_congr rfl fun α _ ↦ hexp_α α, Finset.sum_add_distrib, ← Finset.smul_sum]
  ext1; apply Subtype.ext; funext p; ext vec
  rw [TwistedForm.toCoverForm_add, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, TwistedForm.toCoverForm_smul_real,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    Complex.real_smul, TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any,
    TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, toCoverForm_smulComplexFunTwisted_apply,
    toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, complexScalarTraceDensity_apply]
  have hterm_eval (c : ℝ) (g : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
      (c • smulComplexFunTwisted g volC).toCoverForm.1 p vec =
        (c : ℂ) * (g p.proj * (vol.toCoverForm.1 p vec : ℂ)) := by
    rw [TwistedForm.toCoverForm_smul_real, SmoothForm.smul_toRoughForm, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, Complex.real_smul,
      toCoverForm_smulComplexFunTwisted_apply, toCoverForm_twistedMapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply]
  have hkin_eval (α : Fin 4) :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
        (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
            (if β = α then 1 else 0) * ηInv μ ν) * (if α = β then 1 else 0)) : ℝ) •
          smulComplexFunTwisted (fKin μ ν) volC).toCoverForm.1 p vec =
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ β : Fin 4,
        (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv β ν -
            (if β = α then 1 else 0) * ηInv μ ν) * (if α = β then 1 else 0) : ℝ) : ℂ) *
          (fKin μ ν p.proj * (vol.toCoverForm.1 p vec : ℂ)) := by
    simp_rw [TwistedForm.toCoverForm_sum, smoothForm_sum_apply_any, hterm_eval]
  have hmass_eval (α : Fin 4) :=
    hterm_eval (((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0)) : ℝ) fSq
  rw [Finset.sum_congr rfl fun α _ ↦ hkin_eval α, Finset.sum_congr rfl fun α _ ↦ hmass_eval α]
  have hpart1 :
      ((2⁻¹ : ℝ) : ℂ) * (∑ α : Fin 4, ∑ x : Fin 4, ∑ x_1 : Fin 4, ∑ x_2 : Fin 4,
            (((2 * (if x = α then (1 : ℝ) else 0) * ηInv x_2 x_1 -
                (if x_2 = α then 1 else 0) * ηInv x x_1) *
              (if α = x_2 then 1 else 0) : ℝ) : ℂ) *
              (fKin x x_1 p.proj * (vol.toCoverForm.1 p vec : ℂ))) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, (ηInv μ ν : ℂ) * fKin μ ν p.proj) *
          (vol.toCoverForm.1 p vec : ℂ) := by
    trans (((2⁻¹ : ℝ) : ℂ) * ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (((2 * (if μ = α then (1 : ℝ) else 0) * ηInv α ν - ηInv μ ν) : ℝ) : ℂ) *
        (fKin μ ν p.proj * (vol.toCoverForm.1 p vec : ℂ)))
    · congr 1; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    trans (((2⁻¹ : ℝ) : ℂ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
      (-(2 : ℂ) * (ηInv μ ν : ℂ)) * (fKin μ ν p.proj * (vol.toCoverForm.1 p vec : ℂ)))
    · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.sum_mul]; congr 1
      have hsum_α : (∑ α : Fin 4,
          (2 * (if μ = α then (1 : ℝ) else 0) * ηInv α ν - ηInv μ ν)) = -2 * ηInv μ ν := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_eq_single μ]
        · simp only [↓reduceIte]; ring
        · intro α _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact_mod_cast hsum_α
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ ↦ by push_cast; ring
  have hpart2 :
      (∑ α : Fin 4, (((2⁻¹ * m ^ 2) * (if α = α then (1 : ℝ) else 0) : ℝ) : ℂ) *
          (fSq p.proj * (vol.toCoverForm.1 p vec : ℂ))) =
      (2 * m ^ 2 : ℂ) * fSq p.proj * (vol.toCoverForm.1 p vec : ℂ) := by
    simp only [↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  rw [hpart1, hpart2]; dsimp only [fKin, fSq]
  simp only [complexSmoothMul_apply, complexSmoothConj_apply]; push_cast; ring

/-- **`4`-dimensional trace identity for the complex scalar field with canonical mass current
`⋄φ = -m^2 *\overline{φ}` (matching `{}^{(2)}L = +(1 / 2) m^2 φ *\overline{φ}` in Eq. (97)):
`∑_α ϑ^α ∧ ({}^{(1)}Σ_α + {}^{(2)}Σ_α) = (-η^{μν} φ_μ \overline{φ}_ν - 2 m^2 |φ|^2) vol`.** -/
theorem complexScalar_trace_canonical (C : SmoothCoframe I M 4)
    (ηInv : Matrix (Fin 4) (Fin 4) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ 4) (m : ℝ)
    (φ : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    let cur₂ : Fin 4 → TwistedForm I M ℂ 3 := fun α ↦
      (-(2⁻¹ * m ^ 2 : ℝ)) •
        smulComplexFunTwisted (complexSmoothMul φ (complexSmoothConj φ))
          (twistedMapCoeff Complex.ofRealCLM (vol.interior (C.frame α)))
    (∑ α : Fin 4,
      TwistedForm.cast (show 1 + 3 = 4 by rfl)
        (wedgeComplexLeft
          (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
          (complexScalarKineticCurrent C ηInv vol rfl φ α + cur₂ α))) =
      smulComplexFunTwisted (complexScalarTraceDensity C ηInv (-(2 * m ^ 2)) φ)
        (twistedMapCoeff Complex.ofRealCLM vol) := by
  intro cur₂
  have hpos := complexScalar_trace_positiveDual C ηInv hη vol m φ
  have hzero := complexScalar_trace_positiveDual C ηInv hη vol 0 φ
  dsimp only at hpos hzero
  let fSq : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ := complexSmoothMul φ (complexSmoothConj φ)
  let S (c : ℝ) : TwistedForm I M ℂ 4 :=
    ∑ α : Fin 4, TwistedForm.cast (show 1 + 3 = 4 by rfl)
      (wedgeComplexLeft (SmoothForm.mapCoeff Complex.ofRealCLM (C.coframe α))
        (complexScalarKineticCurrent C ηInv vol rfl φ α +
          c • smulComplexFunTwisted fSq (twistedMapCoeff Complex.ofRealCLM
            (vol.interior (C.frame α)))))
  have hlhs : S (-(2⁻¹ * m ^ 2 : ℝ)) = (2 : ℝ) • S (2⁻¹ * (0 : ℝ) ^ 2) - S (2⁻¹ * m ^ 2) := by
    dsimp only [S]; rw [two_smul]
    simp only [zero_pow two_ne_zero, mul_zero, zero_smul, add_zero, neg_smul,
      map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; abel
  change S (-(2⁻¹ * m ^ 2 : ℝ)) = _; ext1; apply Subtype.ext; funext p; ext vec
  have hlhs_p := congrArg (fun ξ : TwistedForm I M ℂ 4 ↦ ξ.toCoverForm.1 p vec) hlhs
  have hp := congrArg (fun ξ : TwistedForm I M ℂ 4 ↦ ξ.toCoverForm.1 p vec) hpos
  have hz := congrArg (fun ξ : TwistedForm I M ℂ 4 ↦ ξ.toCoverForm.1 p vec) hzero
  change (S (2⁻¹ * m ^ 2)).toCoverForm.1 p vec = _ at hp
  change (S (2⁻¹ * (0 : ℝ) ^ 2)).toCoverForm.1 p vec = _ at hz
  rw [hlhs_p, TwistedForm.toCoverForm_sub, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, TwistedForm.toCoverForm_smul_real,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    Complex.real_smul, hz, hp, toCoverForm_smulComplexFunTwisted_apply,
    toCoverForm_smulComplexFunTwisted_apply, toCoverForm_smulComplexFunTwisted_apply,
    toCoverForm_twistedMapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    Complex.ofRealCLM_apply, complexScalarTraceDensity_apply, complexScalarTraceDensity_apply,
    complexScalarTraceDensity_apply]
  push_cast; ring

end ComplexScalarField

end Papers.arxiv_2211_03092
