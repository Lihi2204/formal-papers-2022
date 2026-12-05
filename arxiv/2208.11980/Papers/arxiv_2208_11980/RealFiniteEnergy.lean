module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.RealMultidim

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Energy $L^4(P)$/$L^2(P)$ Linear Random Fields and $L^2(\mathbb{T}^d)$ Spectra

Constructs the canonical $L^4(P)$/$L^2(P)$ realization `realLinearFieldL2` of a real
multidimensional linear random field driven by white Gaussian noise under the finite-energy
(`\ell^2(\mathbb{Z}^d)`) hypothesis `\eqref{eq:l2sys}` (`Remark 4`, lines 595--612 of Lucia
Falconi, Augusto Ferrante, and Mattia Zorzi, *Mean-square consistency of the $f$-truncated
$\mathrm{M}^2$-periodogram*, `arXiv:2208.11980`), together with its second-order stationarity,
four-point Isserlis--Wick moment expansion, almost-sure agreement with `realLinearField` in the
BIBO-stable case, and the canonical $L^2(\mathbb{T}^d)$ spectral density `realSpectrumL2`.

## Main declarations

- `Papers.«arxiv-2208.11980».realLinearFieldL2`,
  `Papers.«arxiv-2208.11980».realLinearFieldL2_def`,
  `Papers.«arxiv-2208.11980».realLinearFieldL2_apply`: canonical $L^4(P)$/$L^2(P)$ limit field
  for `M \in \ell^2(\mathbb{Z}^d)`.
- `Papers.«arxiv-2208.11980».realSpectrumL2`,
  `Papers.«arxiv-2208.11980».realSpectrumL2_def`,
  `Papers.«arxiv-2208.11980».realSpectrumL2_apply`: canonical $L^2(\mathbb{T}^d)$ spectral
  density matrix.
- `Papers.«arxiv-2208.11980».realLinearFieldL2_memLp_four`,
  `Papers.«arxiv-2208.11980».realLinearFieldL2_memLp_two`,
  `Papers.«arxiv-2208.11980».realProcessCov_realLinearFieldL2`: $L^4(P)$ regularity and
  second-order stationarity of `realLinearFieldL2`.
- `Papers.«arxiv-2208.11980».finiteEnergyCounterexampleM`,
  `Papers.«arxiv-2208.11980».isFiniteEnergy_finiteEnergyCounterexampleM`,
  `Papers.«arxiv-2208.11980».realCovLag_sq_finiteEnergyCounterexampleM_ge`,
  `Papers.«arxiv-2208.11980».not_summable_realCovLag_sq_finiteEnergyCounterexampleM`,
  `Papers.«arxiv-2208.11980».not_rhat_square_bound_finiteEnergyCounterexampleM`:
  Remark 4 finite-energy counterexample (`M ∈ ℓ²` with `R_k ∉ ℓ²` and failure of
  `\eqref{eq:rhat_square}`).

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - Section 3 (`\label{sec:multidim}`), Remark 4 (`\eqref{eq:l2sys}`, lines 595--612):
    `realLinearFieldL2`, `realSpectrumL2`, `realLinearFieldL2_memLp_four`,
    `realProcessCov_realLinearFieldL2`.
-/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

/-! ### 1. Finite-Energy $L^4(P)$/$L^2(P)$ Linear Field and Four-Point Wick Expansion -/

@[expose] public section
section L2Defs

/-- Canonical $L^4(P)$/$L^2(P)$ limit realization of a real multidimensional linear random field
`y(t) = ∑_{σ ∈ ℤ^d} M(σ) e(t - σ)` for finite-energy filters `M ∈ ℓ²(ℤ^d)`. -/
noncomputable def realLinearFieldL2 {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (t : Fin d → ℤ) (ω : Ω) : Fin m → ℝ :=
  fun q ↦
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    let := Classical.propDecidable
    if h : ∀ K : ℕ,
        MemLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q) 4 P then
      (limUnder atTop fun K : ℕ ↦
        (h K).toLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q)) ω
    else 0

/-- Definitional unfolding of `realLinearFieldL2`. -/
theorem realLinearFieldL2_def {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (t : Fin d → ℤ) (ω : Ω) :
    realLinearFieldL2 P M e t ω = fun q ↦
      have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
      let := Classical.propDecidable
      if h : ∀ K : ℕ,
          MemLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q) 4 P then
        (limUnder atTop fun K : ℕ ↦
          (h K).toLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q)) ω
      else 0 := rfl

/-- Coordinatewise evaluation of `realLinearFieldL2`. -/
@[simp, grind =]
theorem realLinearFieldL2_apply {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (t : Fin d → ℤ) (ω : Ω) (q : Fin m) :
    realLinearFieldL2 P M e t ω q =
      have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
      let := Classical.propDecidable
      if h : ∀ K : ℕ,
          MemLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q) 4 P then
        (limUnder atTop fun K : ℕ ↦
          (h K).toLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q)) ω
      else 0 := rfl

/-- Canonical $L^2(\mathbb{T}^d)$ spectral density matrix $\Phi_{L^2}(\theta)$ defined as the
$L^2(\mathbb{T}^d)$ limit of the rectangular Fourier partial sums of `realCovLag M k`. -/
noncomputable def realSpectrumL2 {d m p : ℕ} (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (θ : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun q z ↦
    let := Classical.propDecidable
    if h : ∀ n : ℕ,
        MemLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
            (realCovLag M k q z : ℂ)) 2
          ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)) then
      (limUnder atTop fun n : ℕ ↦
        (h n).toLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
            (realCovLag M k q z : ℂ))) θ
    else 0

/-- Definitional unfolding of `realSpectrumL2`. -/
theorem realSpectrumL2_def {d m p : ℕ} (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (θ : Fin d → ℝ) :
    realSpectrumL2 M θ = Matrix.of fun q z ↦
      let := Classical.propDecidable
      if h : ∀ n : ℕ,
          MemLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
            Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
              (realCovLag M k q z : ℂ)) 2
            ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)) then
        (limUnder atTop fun n : ℕ ↦
          (h n).toLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
            Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
              (realCovLag M k q z : ℂ))) θ
      else 0 := rfl

/-- Entrywise evaluation of `realSpectrumL2`. -/
@[simp, grind =]
theorem realSpectrumL2_apply {d m p : ℕ} (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (θ : Fin d → ℝ) (q z : Fin m) :
    realSpectrumL2 M θ q z =
      let := Classical.propDecidable
      if h : ∀ n : ℕ,
          MemLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
            Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
              (realCovLag M k q z : ℂ)) 2
            ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)) then
        (limUnder atTop fun n : ℕ ↦
          (h n).toLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
            Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
              (realCovLag M k q z : ℂ))) θ
      else 0 := rfl

end L2Defs
end

section L2FieldHelpers
variable {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private noncomputable def boxField (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (e : (Fin d → ℤ) → Ω → Fin p → ℝ) (K : ℕ) (t : Fin d → ℤ) (ω : Ω) (q : Fin m) : ℝ :=
  ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω) q

private noncomputable def boxCovLag (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (K : ℕ) (k : Fin d → ℤ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun q z ↦ ∑ σ ∈ lambdaBox d K,
    if σ + k ∈ lambdaBox d K then (M (σ + k) * (M σ)ᵀ) q z else 0

theorem exists_lambdaBox_superset (s : Finset (Fin d → ℤ)) :
    ∃ K₀ : ℕ, s ⊆ lambdaBox d K₀ :=
  ⟨s.sup fun σ ↦ Finset.univ.sup fun j ↦ (σ j).natAbs, fun σ hσ ↦
    mem_lambdaBox_iff_natAbs.mpr fun j ↦
      (Finset.le_sup (f := fun i : Fin d ↦ (σ i).natAbs) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun u : Fin d → ℤ ↦ Finset.univ.sup fun i ↦ (u i).natAbs) hσ)⟩

theorem memLp_mul_two {X Y : Ω → ℝ} (hX : MemLp X 4 P) (hY : MemLp Y 4 P) :
    MemLp (fun ω ↦ X ω * Y ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hX.fun_mul (r := 2) hY

theorem integrable_mul_four {A B C D : Ω → ℝ}
    (hA : MemLp A 4 P) (hB : MemLp B 4 P) (hC : MemLp C 4 P) (hD : MemLp D 4 P) :
    Integrable (fun ω ↦ A ω * B ω * C ω * D ω) P := by
  have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa only [mul_assoc] using
    memLp_one_iff_integrable.mp ((memLp_mul_two hA hB).fun_mul (r := 1) (memLp_mul_two hC hD))

private lemma boxField_memLp_four {e : (Fin d → ℤ) → Ω → Fin p → ℝ}
    (he : IsStdGaussianWhiteNoiseField P e) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (K : ℕ) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ boxField M e K t ω q) 4 P :=
  memLp_finsetSum (lambdaBox d K) fun σ _ ↦
    memLp_finsetSum Finset.univ fun i _ ↦ (he.memLp_four (t - σ) i).const_mul (M σ q i)

private lemma integral_single_three_zero' {ι : Type*} {Z : ι → Ω → ℝ}
    (hZ_ind : iIndepFun Z P) (hZ4 : ∀ u, MemLp (Z u) 4 P)
    (hZ0 : ∀ u, ∫ ω, Z u ω ∂P = 0) {a b c d' : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d') :
    ∫ ω, Z a ω * (Z b ω * Z c ω * Z d' ω) ∂P = 0 := by
  classical
  let S : Finset ι := {a}; let T : Finset ι := {b, c, d'}
  have hm : ∀ u, AEMeasurable (Z u) P := fun u ↦ (hZ4 u).aestronglyMeasurable.aemeasurable
  have hind := (hZ_ind.indepFun_finset₀ S T (by simp [S, T, hab, hac, had]) hm).comp
    (measurable_pi_apply (⟨a, by simp [S]⟩ : S))
    (((measurable_pi_apply (⟨b, by simp [T]⟩ : T)).mul
      (measurable_pi_apply (⟨c, by simp [T]⟩ : T))).mul
      (measurable_pi_apply (⟨d', by simp [T]⟩ : T)))
  have hcomp := hind.integral_fun_mul_eq_mul_integral (hZ4 a).aestronglyMeasurable
    (((hZ4 b).aestronglyMeasurable.mul (hZ4 c).aestronglyMeasurable).mul
      (hZ4 d').aestronglyMeasurable)
  change ∫ ω, Z a ω * (Z b ω * Z c ω * Z d' ω) ∂P =
    (∫ ω, Z a ω ∂P) * ∫ ω, Z b ω * Z c ω * Z d' ω ∂P at hcomp
  rw [hcomp, hZ0 a, zero_mul]

private lemma integral_sq_mul_sq_le_three' {X Y : Ω → ℝ}
    (hX : MemLp X 4 P) (hY : MemLp Y 4 P)
    (hX4 : ∫ ω, X ω ^ 4 ∂P = 3) (hY4 : ∫ ω, Y ω ^ 4 ∂P = 3) :
    ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P ≤ 3 := by
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using memLp_mul_two hX hX) (by simpa using memLp_mul_two hY hY)
  have hnn (Z : Ω → ℝ) (ω : Ω) : ‖Z ω * Z ω‖ = Z ω ^ 2 := by
    rw [← sq, Real.norm_of_nonneg (sq_nonneg _)]
  simp_rw [hnn] at hcs; norm_num at hcs
  have h4 (Z : Ω → ℝ) : (∫ ω, (Z ω ^ 2) ^ 2 ∂P) ^ ((1 : ℝ) / 2) =
      Real.sqrt (∫ ω, Z ω ^ 4 ∂P) := by rw [Real.sqrt_eq_rpow]; congr 2; ext ω; ring
  rw [h4 X, h4 Y, hX4, hY4, ← Real.sqrt_mul (by norm_num)] at hcs
  exact hcs.trans_eq (by
    rw [show (3 : ℝ) * 3 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

private lemma integral_finset_sum_pow_four_le' {ι : Type*} {Z : ι → Ω → ℝ}
    (hZ_ind : iIndepFun Z P) (hZ4 : ∀ u, MemLp (Z u) 4 P)
    (hZ0 : ∀ u, ∫ ω, Z u ω ∂P = 0)
    (hZ4_eq : ∀ u, ∫ ω, (Z u ω) ^ 4 ∂P = 3) (F : Finset ι) (c : ι → ℝ) :
    ∫ ω, (∑ u ∈ F, c u * Z u ω) ^ 4 ∂P ≤ 9 * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
  classical
  have hint4 (u₁ u₂ u₃ u₄ : ι) : Integrable (fun ω ↦ (c u₁ * c u₂ * c u₃ * c u₄) *
      (Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω)) P :=
    (integrable_mul_four (hZ4 u₁) (hZ4 u₂) (hZ4 u₃) (hZ4 u₄)).const_mul _
  have hexp (ω : Ω) : (∑ u ∈ F, c u * Z u ω) ^ 4 =
      ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (c u₁ * c u₂ * c u₃ * c u₄) * (Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq]; simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦
      Finset.sum_congr rfl fun u₃ _ ↦ Finset.sum_congr rfl fun u₄ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦
      integrable_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦ hint4 _ _ _ _]
  simp_rw [integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦
      integrable_finsetSum F fun _ _ ↦ hint4 _ _ _ _,
    integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦ hint4 _ _ _ _,
    integral_finsetSum F fun _ _ ↦ hint4 _ _ _ _, integral_const_mul]
  let B (u₁ u₂ u₃ u₄ : ι) : ℝ :=
    (if u₁ = u₂ ∧ u₃ = u₄ then 3 * (c u₁) ^ 2 * (c u₃) ^ 2 else 0) +
    (if u₁ = u₃ ∧ u₂ = u₄ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) +
    (if u₁ = u₄ ∧ u₂ = u₃ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0)
  have hterm (u₁ u₂ u₃ u₄ : ι) :
      (c u₁ * c u₂ * c u₃ * c u₄) * ∫ ω, Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω ∂P ≤ B u₁ u₂ u₃ u₄ := by
    have hB_nn : 0 ≤ B u₁ u₂ u₃ u₄ := by dsimp [B]; split_ifs <;> positivity
    by_cases h1 : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄
    · rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
        fun ω ↦ Z u₁ ω * (Z u₂ ω * Z u₃ ω * Z u₄ ω) by ext; ring,
        integral_single_three_zero' hZ_ind hZ4 hZ0 h1.1 h1.2.1 h1.2.2, mul_zero]; exact hB_nn
    · by_cases h2' : u₂ ≠ u₁ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄
      · rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
          fun ω ↦ Z u₂ ω * (Z u₁ ω * Z u₃ ω * Z u₄ ω) by ext; ring,
          integral_single_three_zero' hZ_ind hZ4 hZ0 h2'.1 h2'.2.1 h2'.2.2, mul_zero]; exact hB_nn
      · by_cases h3' : u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧ u₃ ≠ u₄
        · rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
            fun ω ↦ Z u₃ ω * (Z u₁ ω * Z u₂ ω * Z u₄ ω) by ext; ring,
            integral_single_three_zero' hZ_ind hZ4 hZ0 h3'.1 h3'.2.1 h3'.2.2, mul_zero]; exact hB_nn
        · by_cases h4' : u₄ ≠ u₁ ∧ u₄ ≠ u₂ ∧ u₄ ≠ u₃
          · rw [show (fun ω ↦ Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω) =
              fun ω ↦ Z u₄ ω * (Z u₁ ω * Z u₂ ω * Z u₃ ω) by ext; ring,
              integral_single_three_zero' hZ_ind hZ4 hZ0 h4'.1 h4'.2.1 h4'.2.2, mul_zero]
            exact hB_nn
          · have hpair : (u₁ = u₂ ∧ u₃ = u₄) ∨ (u₁ = u₃ ∧ u₂ = u₄) ∨ (u₁ = u₄ ∧ u₂ = u₃) := by
              by_cases e12 : u₁ = u₂
              · left; refine ⟨e12, ?_⟩
                by_contra hne; by_cases e13 : u₁ = u₃
                · exact h4' ⟨fun h ↦ hne (h.trans e13).symm,
                    fun h ↦ hne ((h.trans e12.symm).trans e13).symm, Ne.symm hne⟩
                · exact h3' ⟨Ne.symm e13, fun h ↦ e13 (h.trans e12.symm).symm, hne⟩
              · by_cases e13 : u₁ = u₃
                · right; left; refine ⟨e13, ?_⟩
                  by_contra hne; by_cases e14 : u₁ = u₄
                  · exact h2' ⟨Ne.symm e12, fun h ↦ e12 (h.trans e13.symm).symm,
                      fun h ↦ e12 (h.trans e14.symm).symm⟩
                  · exact h4' ⟨Ne.symm e14, Ne.symm hne, fun h ↦ e14 (h.trans e13.symm).symm⟩
                · right; right
                  have e14 : u₁ = u₄ := by by_contra hne; exact h1 ⟨e12, e13, hne⟩
                  refine ⟨e14, ?_⟩
                  by_contra hne
                  exact h2' ⟨Ne.symm e12, hne, fun h ↦ e12 (e14.trans h.symm)⟩
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hb := integral_sq_mul_sq_le_three' (hZ4 u₁) (hZ4 u₃) (hZ4_eq u₁) (hZ4_eq u₃)
              have hi : ∫ ω, Z u₁ ω * Z u₁ ω * Z u₃ ω * Z u₃ ω ∂P =
                  ∫ ω, Z u₁ ω ^ 2 * Z u₃ ω ^ 2 ∂P := by congr 1 with ω; ring
              rw [hi, show c u₁ * c u₁ * c u₃ * c u₃ = (c u₁) ^ 2 * (c u₃) ^ 2 by ring]
              have h1 : (c u₁) ^ 2 * (c u₃) ^ 2 * ∫ ω, Z u₁ ω ^ 2 * Z u₃ ω ^ 2 ∂P ≤
                  3 * (c u₁) ^ 2 * (c u₃) ^ 2 :=
                (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
              have ha : 0 ≤ (if u₁ = u₃ ∧ u₁ = u₃ then 3 * (c u₁) ^ 2 * (c u₁) ^ 2 else 0) := by
                split_ifs <;> positivity
              have hc : 0 ≤ (if u₁ = u₃ ∧ u₃ = u₁ then 3 * (c u₁) ^ 2 * (c u₁) ^ 2 else 0) := by
                split_ifs <;> positivity
              dsimp [B]; simp only [true_and, ↓reduceIte] at *; linarith
            · have hb := integral_sq_mul_sq_le_three' (hZ4 u₁) (hZ4 u₂) (hZ4_eq u₁) (hZ4_eq u₂)
              have hi : ∫ ω, Z u₁ ω * Z u₂ ω * Z u₁ ω * Z u₂ ω ∂P =
                  ∫ ω, Z u₁ ω ^ 2 * Z u₂ ω ^ 2 ∂P := by congr 1 with ω; ring
              rw [hi, show c u₁ * c u₂ * c u₁ * c u₂ = (c u₁) ^ 2 * (c u₂) ^ 2 by ring]
              have h1 : (c u₁) ^ 2 * (c u₂) ^ 2 * ∫ ω, Z u₁ ω ^ 2 * Z u₂ ω ^ 2 ∂P ≤
                  3 * (c u₁) ^ 2 * (c u₂) ^ 2 :=
                (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
              have ha : 0 ≤ (if u₁ = u₂ ∧ u₁ = u₂ then 3 * (c u₁) ^ 2 * (c u₁) ^ 2 else 0) := by
                split_ifs <;> positivity
              have hc : 0 ≤ (if u₁ = u₂ ∧ u₂ = u₁ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) := by
                split_ifs <;> positivity
              dsimp [B]; simp only [true_and, ↓reduceIte] at *; linarith
            · have hb := integral_sq_mul_sq_le_three' (hZ4 u₁) (hZ4 u₂) (hZ4_eq u₁) (hZ4_eq u₂)
              have hi : ∫ ω, Z u₁ ω * Z u₂ ω * Z u₂ ω * Z u₁ ω ∂P =
                  ∫ ω, Z u₁ ω ^ 2 * Z u₂ ω ^ 2 ∂P := by congr 1 with ω; ring
              rw [hi, show c u₁ * c u₂ * c u₂ * c u₁ = (c u₁) ^ 2 * (c u₂) ^ 2 by ring]
              have h1 : (c u₁) ^ 2 * (c u₂) ^ 2 * ∫ ω, Z u₁ ω ^ 2 * Z u₂ ω ^ 2 ∂P ≤
                  3 * (c u₁) ^ 2 * (c u₂) ^ 2 :=
                (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
              have ha : 0 ≤ (if u₁ = u₂ ∧ u₂ = u₁ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) := by
                split_ifs <;> positivity
              have hb' : 0 ≤ (if u₁ = u₂ ∧ u₂ = u₁ then 3 * (c u₁) ^ 2 * (c u₁) ^ 2 else 0) := by
                split_ifs <;> positivity
              dsimp [B]; simp only [true_and, ↓reduceIte] at *; linarith
  have hsum_ite (a : ι) (v : ℝ) : (∑ x ∈ F, if a = x then v else 0) = if a ∈ F then v else 0 := by
    by_cases ha : a ∈ F <;> simp [ha]
  have hs_pair : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
      (if u₁ = u₂ ∧ u₃ = u₄ then 3 * (c u₁) ^ 2 * (c u₃) ^ 2 else 0) =
      3 * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
    have h1 (u₁ u₂ u₃ u₄ : ι) :
        (if u₁ = u₂ ∧ u₃ = u₄ then 3 * (c u₁) ^ 2 * (c u₃) ^ 2 else 0) =
        if u₃ = u₄ then if u₁ = u₂ then 3 * (c u₁) ^ 2 * (c u₃) ^ 2 else 0 else 0 := by
      by_cases c1 : u₁ = u₂ <;> by_cases c2 : u₃ = u₄ <;> simp [c1, c2]
    simp_rw [h1, hsum_ite]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
    have h2 : ∑ u₂ ∈ F, ∑ u₃ ∈ F, (if u₃ ∈ F then if u₁ = u₂ then
        3 * (c u₁) ^ 2 * (c u₃) ^ 2 else 0 else 0) =
        ∑ u₂ ∈ F, if u₁ = u₂ then ∑ u₃ ∈ F, 3 * (c u₁) ^ 2 * (c u₃) ^ 2 else 0 :=
      Finset.sum_congr rfl fun u₂ _ ↦ by by_cases c1 : u₁ = u₂ <;> simp [c1]
    rw [h2, hsum_ite]; simp [hu₁, Finset.mul_sum, mul_assoc]
  calc ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (c u₁ * c u₂ * c u₃ * c u₄) * ∫ ω, Z u₁ ω * Z u₂ ω * Z u₃ ω * Z u₄ ω ∂P
      ≤ ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F, B u₁ u₂ u₃ u₄ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hterm _ _ _ _
    _ = 9 * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
        have hs3 : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
            (if u₁ = u₃ ∧ u₂ = u₄ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
            3 * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
          have h1 (u₁ u₂ u₃ u₄ : ι) :
              (if u₁ = u₃ ∧ u₂ = u₄ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
              if u₂ = u₄ then if u₁ = u₃ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0 else 0 := by
            by_cases c1 : u₁ = u₃ <;> by_cases c2 : u₂ = u₄ <;> simp [c1, c2]
          simp_rw [h1]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
          rw [Finset.sum_comm (s := F) (t := F)]
          simp_rw [hsum_ite]; simp [hu₁, Finset.mul_sum, mul_assoc]
        have hs4 : ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
            (if u₁ = u₄ ∧ u₂ = u₃ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
            3 * (∑ u ∈ F, (c u) ^ 2) ^ 2 := by
          have h1 (u₁ u₂ u₃ u₄ : ι) :
              (if u₁ = u₄ ∧ u₂ = u₃ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0) =
              if u₁ = u₄ then if u₂ = u₃ then 3 * (c u₁) ^ 2 * (c u₂) ^ 2 else 0 else 0 := by
            by_cases c1 : u₁ = u₄ <;> by_cases c2 : u₂ = u₃ <;> simp [c1, c2]
          simp_rw [h1, hsum_ite]; rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
          simp only [hu₁, ↓reduceIte, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_self,
            ← Finset.mul_sum]
          ring
        simp only [B, Finset.sum_add_distrib]; rw [hs_pair, hs3, hs4]; ring

private lemma integral_finset_sum_pow_four_le {e : (Fin d → ℤ) → Ω → Fin p → ℝ}
    (he : IsStdGaussianWhiteNoiseField P e) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (s : Finset (Fin d → ℤ)) (t : Fin d → ℤ) (q : Fin m) :
    ∫ ω, (∑ σ ∈ s, (M σ).mulVec (e (t - σ) ω) q) ^ 4 ∂P ≤ 9 * (∑ σ ∈ s, ‖M σ‖ ^ 2) ^ 2 := by
  have hrew (ω : Ω) : (∑ σ ∈ s, (M σ).mulVec (e (t - σ) ω) q) =
      ∑ u ∈ s ×ˢ (Finset.univ : Finset (Fin p)), M u.1 q u.2 * e (t - u.1) ω u.2 := by
    simp only [Finset.sum_product, Matrix.mulVec, dotProduct]
  simp_rw [hrew]
  have hinj : Function.Injective (fun u : (Fin d → ℤ) × Fin p ↦ (t - u.1, u.2)) :=
    fun u v h ↦ Prod.ext (sub_right_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h4 := integral_finset_sum_pow_four_le' (he.iIndepFun.precomp hinj)
    (fun u ↦ he.memLp_four (t - u.1) u.2) (fun u ↦ he.integral_eq_zero (t - u.1) u.2)
    (fun u ↦ he.integral_pow_four_eq_three (t - u.1) u.2) (s ×ˢ Finset.univ) (fun u ↦ M u.1 q u.2)
  refine h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _) ?_ 2) (by norm_num))
  rw [Finset.sum_product]; refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)

private lemma tendsto_boxCovLag {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hM : IsFiniteEnergy M) (k : Fin d → ℤ) (q z : Fin m) :
    Tendsto (fun K ↦ boxCovLag M K k q z) atTop (𝓝 (realCovLag M k q z)) := by
  let f : (Fin d → ℤ) → ℝ := fun σ ↦ (M (σ + k) * (M σ)ᵀ) q z
  have hf_sum : Summable f := hM.summable_realCovLag_term k q z
  let K₀ : ℕ := Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
  rw [Metric.tendsto_nhds]; intro ε hε
  have hhas : Tendsto (fun s : Finset (Fin d → ℤ) ↦ ∑ σ ∈ s, ‖f σ‖) atTop
      (𝓝 (∑' σ : Fin d → ℤ, ‖f σ‖)) := hf_sum.norm.hasSum
  rw [Metric.tendsto_nhds] at hhas
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas (ε / 2) (half_pos hε))
  obtain ⟨M₀, hs_sub⟩ := exists_lambdaBox_superset s
  filter_upwards [eventually_ge_atTop (M₀ + K₀)] with K hK
  let S : Finset (Fin d → ℤ) := (lambdaBox d K).filter fun σ ↦ σ + k ∈ lambdaBox d K
  have hS_eq : boxCovLag M K k q z = ∑ σ ∈ S, f σ := by
    simp only [boxCovLag, Matrix.of_apply, S, Finset.sum_filter, f]
  have hsplit := hf_sum.sum_add_tsum_compl (s := S)
  have hM_sub : lambdaBox d M₀ ⊆ S := by
    intro σ hσ; rw [mem_lambdaBox_iff_natAbs] at hσ
    simp only [S, Finset.mem_filter, mem_lambdaBox_iff_natAbs]
    refine ⟨fun j ↦ (hσ j).trans (by omega), fun j ↦ ?_⟩
    have hkj : (k j).natAbs ≤ K₀ :=
      Finset.le_sup (f := fun i : Fin d ↦ (k i).natAbs) (Finset.mem_univ j)
    have htri : ((σ + k) j).natAbs ≤ (σ j).natAbs + (k j).natAbs := by
      rw [Pi.add_apply]; exact Int.natAbs_add_le _ _
    have h1 := hσ j; omega
  have hcompl_norm : (∑' σ : ((S : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), ‖f σ‖) ≤
      ∑' σ : ((lambdaBox d M₀ : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), ‖f σ‖ := by
    rw [tsum_subtype ((S : Set (Fin d → ℤ))ᶜ) (fun σ ↦ ‖f σ‖),
      tsum_subtype ((lambdaBox d M₀ : Set (Fin d → ℤ))ᶜ) (fun σ ↦ ‖f σ‖)]
    exact (hf_sum.norm.indicator _).tsum_le_tsum
      (fun σ ↦ Set.indicator_le_indicator_of_subset
        (Set.compl_subset_compl.mpr hM_sub) (fun _ ↦ norm_nonneg _) σ)
      (hf_sum.norm.indicator _)
  have hM_split := hf_sum.norm.sum_add_tsum_compl (s := lambdaBox d M₀)
  have hM_lt := hs (lambdaBox d M₀) hs_sub
  rw [Real.dist_eq] at hM_lt ⊢
  have hM_diff : (∑' σ, ‖f σ‖) - ∑ σ ∈ lambdaBox d M₀, ‖f σ‖ < ε / 2 :=
    (le_abs_self _).trans_lt (abs_sub_comm (∑ σ ∈ lambdaBox d M₀, ‖f σ‖) _ ▸ hM_lt)
  rw [realCovLag_apply, hS_eq]
  have hsub : (∑ σ ∈ S, f σ) - ∑' σ, f σ =
      -(∑' σ : ((S : Set (Fin d → ℤ))ᶜ : Set (Fin d → ℤ)), f σ) := by linarith
  rw [hsub, abs_neg, ← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm (hf_sum.norm.subtype _)).trans hcompl_norm).trans_lt (by linarith)

private lemma sum_quad_box_delta (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (K : ℕ) (l₁ l₂ : Fin d → ℤ) (a₁ b₁ a₂ b₂ : Fin m) :
    let F := lambdaBox d K ×ˢ (Finset.univ : Finset (Fin p))
    (∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
      (M u₁.1 a₁ u₁.2 * M u₂.1 b₁ u₂.2 * M u₃.1 a₂ u₃.2 * M u₄.1 b₂ u₄.2) *
        ((if u₁ = (u₂.1 + l₁, u₂.2) then (1 : ℝ) else 0) *
          (if u₃ = (u₄.1 + l₂, u₄.2) then 1 else 0))) =
      boxCovLag M K l₁ a₁ b₁ * boxCovLag M K l₂ a₂ b₂ := by
  intro F
  have hF_mem (σ : Fin d → ℤ) (i : Fin p) : (σ, i) ∈ F ↔ σ ∈ lambdaBox d K := by simp [F]
  have hbox_cov (l : Fin d → ℤ) (a b : Fin m) :
      (∑ u ∈ F, if u.1 + l ∈ lambdaBox d K then M (u.1 + l) a u.2 * M u.1 b u.2 else 0) =
        boxCovLag M K l a b := by
    simp only [boxCovLag, F, Matrix.of_apply, Finset.sum_product, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hm : σ + l ∈ lambdaBox d K <;> simp [hm]
  rw [Finset.sum_comm (s := F) (t := F), ← hbox_cov l₁ a₁ b₁, ← hbox_cov l₂ a₂ b₂, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  have h1 (u₁ u₃ u₄ : (Fin d → ℤ) × Fin p) :
      (M u₁.1 a₁ u₁.2 * M u₂.1 b₁ u₂.2 * M u₃.1 a₂ u₃.2 * M u₄.1 b₂ u₄.2) *
        ((if u₁ = (u₂.1 + l₁, u₂.2) then (1 : ℝ) else 0) *
          (if u₃ = (u₄.1 + l₂, u₄.2) then 1 else 0)) =
      if u₁ = (u₂.1 + l₁, u₂.2) then if u₃ = (u₄.1 + l₂, u₄.2) then
        (M (u₂.1 + l₁) a₁ u₂.2 * M u₂.1 b₁ u₂.2) * (M (u₄.1 + l₂) a₂ u₄.2 * M u₄.1 b₂ u₄.2)
      else 0 else 0 := by
    by_cases c1 : u₁ = (u₂.1 + l₁, u₂.2) <;> by_cases c2 : u₃ = (u₄.1 + l₂, u₄.2) <;>
      simp [c1, c2]; ring
  have hmem : ((u₂.1 + l₁, u₂.2) ∈ F) ↔ u₂.1 + l₁ ∈ lambdaBox d K := by simp [F]
  have hpull (P : Prop) [Decidable P] (g : (Fin d → ℤ) × Fin p → ℝ) :
      (∑ x ∈ F, if P then g x else 0) = if P then ∑ x ∈ F, g x else 0 := by
    by_cases h : P <;> simp [h]
  simp_rw [h1, hpull]
  rw [← Finset.sum_filter, Finset.filter_eq']
  simp only [hmem]
  by_cases hm2 : u₂.1 + l₁ ∈ lambdaBox d K
  · rw [Finset.sum_comm (s := F) (t := F)]
    simp only [hm2, ↓reduceIte, Finset.sum_singleton]
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) (rfl : F = F) fun y _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_eq']
    simp only [hF_mem]
    by_cases hm3 : y.1 + l₂ ∈ lambdaBox d K
    · simp only [hm3, ↓reduceIte, Finset.sum_singleton]
    · simp only [hm3, ↓reduceIte, Finset.sum_empty, mul_zero]
  · simp only [hm2, ↓reduceIte, Finset.sum_empty, zero_mul]

private lemma integral_quad_boxField [IsProbabilityMeasure P]
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ}
    (he : IsStdGaussianWhiteNoiseField P e) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (K : ℕ) (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) :
    ∫ ω, boxField M e K (t₁ + k) ω q * boxField M e K t₁ ω z *
      boxField M e K (t₂ + k) ω q * boxField M e K t₂ ω z ∂P =
      boxCovLag M K k q z * boxCovLag M K k q z +
      boxCovLag M K (t₂ - t₁) q q * boxCovLag M K (t₂ - t₁) z z +
      boxCovLag M K (t₂ - t₁ - k) z q * boxCovLag M K (t₂ - t₁ + k) q z := by
  classical
  let F := lambdaBox d K ×ˢ (Finset.univ : Finset (Fin p))
  have hbox_F (t : Fin d → ℤ) (r : Fin m) (ω : Ω) :
      boxField M e K t ω r = ∑ u ∈ F, M u.1 r u.2 * e (t - u.1) ω u.2 := by
    simp only [boxField, F, Finset.sum_product, Matrix.mulVec, dotProduct]
  have hint_u (u₁ u₂ u₃ u₄ : (Fin d → ℤ) × Fin p) :
      Integrable (fun ω ↦ (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        (e (t₁ + k - u₁.1) ω u₁.2 * e (t₁ - u₂.1) ω u₂.2 *
          e (t₂ + k - u₃.1) ω u₃.2 * e (t₂ - u₄.1) ω u₄.2)) P :=
    (integrable_mul_four (he.memLp_four _ _) (he.memLp_four _ _)
      (he.memLp_four _ _) (he.memLp_four _ _)).const_mul _
  simp_rw [hbox_F]
  have hexp (ω : Ω) :
      (∑ u ∈ F, M u.1 q u.2 * e (t₁ + k - u.1) ω u.2) *
      (∑ u ∈ F, M u.1 z u.2 * e (t₁ - u.1) ω u.2) *
      (∑ u ∈ F, M u.1 q u.2 * e (t₂ + k - u.1) ω u.2) *
      (∑ u ∈ F, M u.1 z u.2 * e (t₂ - u.1) ω u.2) =
      ∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
          (e (t₁ + k - u₁.1) ω u₁.2 * e (t₁ - u₂.1) ω u₂.2 *
            e (t₂ + k - u₃.1) ω u₃.2 * e (t₂ - u₄.1) ω u₄.2) := by
    rw [mul_assoc, mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₃ _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₄ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦
    integrable_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦ hint_u _ _ _ _]
  simp_rw [integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦
    integrable_finsetSum F fun _ _ ↦ hint_u _ _ _ _,
    integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦ hint_u _ _ _ _,
    integral_finsetSum F fun _ _ ↦ hint_u _ _ _ _,
    integral_const_mul, he.integral_mul_four]
  have hs_idx (s₁ s₂ : Fin d → ℤ) (u₁ u₂ : (Fin d → ℤ) × Fin p) :
      (s₁ - u₁.1 = s₂ - u₂.1 ∧ u₁.2 = u₂.2) ↔ u₁ = (u₂.1 + (s₁ - s₂), u₂.2) := by
    rw [Prod.ext_iff, and_congr_left_iff]; intro _
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc u₁.1 = (s₂ - u₂.1) + u₁.1 + u₂.1 - s₂ := by abel
        _ = (s₁ - u₁.1) + u₁.1 + u₂.1 - s₂ := by rw [← h]
        _ = u₂.1 + (s₁ - s₂) := by abel
    · rw [h]; simp only [sub_eq_add_neg]; abel
  have ha1 : (t₁ + k) - t₁ = k := by abel
  have ha2 : (t₂ + k) - t₂ = k := by abel
  have ha3 : (t₂ + k) - (t₁ + k) = t₂ - t₁ := by abel
  have ha4 : t₂ - (t₁ + k) = t₂ - t₁ - k := by abel
  have ha5 : (t₂ + k) - t₁ = t₂ - t₁ + k := by abel
  have hterm_eq (u₁ u₂ u₃ u₄ : (Fin d → ℤ) × Fin p) :
      (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        (((if t₁ + k - u₁.1 = t₁ - u₂.1 ∧ u₁.2 = u₂.2 then (1 : ℝ) else 0) *
            if t₂ + k - u₃.1 = t₂ - u₄.1 ∧ u₃.2 = u₄.2 then 1 else 0) +
          ((if t₁ + k - u₁.1 = t₂ + k - u₃.1 ∧ u₁.2 = u₃.2 then 1 else 0) *
            if t₁ - u₂.1 = t₂ - u₄.1 ∧ u₂.2 = u₄.2 then 1 else 0) +
          ((if t₁ + k - u₁.1 = t₂ - u₄.1 ∧ u₁.2 = u₄.2 then 1 else 0) *
            if t₁ - u₂.1 = t₂ + k - u₃.1 ∧ u₂.2 = u₃.2 then 1 else 0)) =
      (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        ((if u₁ = (u₂.1 + k, u₂.2) then (1 : ℝ) else 0) *
          (if u₃ = (u₄.1 + k, u₄.2) then 1 else 0)) +
      (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        ((if u₃ = (u₁.1 + (t₂ - t₁), u₁.2) then (1 : ℝ) else 0) *
          (if u₄ = (u₂.1 + (t₂ - t₁), u₂.2) then 1 else 0)) +
      (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        ((if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then (1 : ℝ) else 0) *
          (if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0)) := by
    have h1_iff : (t₁ + k - u₁.1 = t₁ - u₂.1 ∧ u₁.2 = u₂.2) ↔ u₁ = (u₂.1 + k, u₂.2) := by
      simpa only [ha1] using hs_idx (t₁ + k) t₁ u₁ u₂
    have h2_iff : (t₂ + k - u₃.1 = t₂ - u₄.1 ∧ u₃.2 = u₄.2) ↔ u₃ = (u₄.1 + k, u₄.2) := by
      simpa only [ha2] using hs_idx (t₂ + k) t₂ u₃ u₄
    have h3_iff : (t₁ + k - u₁.1 = t₂ + k - u₃.1 ∧ u₁.2 = u₃.2) ↔
        u₃ = (u₁.1 + (t₂ - t₁), u₁.2) := by
      have h0 : (t₁ + k - u₁.1 = t₂ + k - u₃.1 ∧ u₁.2 = u₃.2) ↔
          (t₂ + k - u₃.1 = t₁ + k - u₁.1 ∧ u₃.2 = u₁.2) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩⟩
      simpa only [ha3] using h0.trans (hs_idx (t₂ + k) (t₁ + k) u₃ u₁)
    have h4_iff : (t₁ - u₂.1 = t₂ - u₄.1 ∧ u₂.2 = u₄.2) ↔ u₄ = (u₂.1 + (t₂ - t₁), u₂.2) :=
      ⟨fun ⟨a, b⟩ ↦ (hs_idx t₂ t₁ u₄ u₂).mp ⟨a.symm, b.symm⟩,
       fun h ↦ let ⟨a, b⟩ := (hs_idx t₂ t₁ u₄ u₂).mpr h; ⟨a.symm, b.symm⟩⟩
    have h5_iff : (t₁ + k - u₁.1 = t₂ - u₄.1 ∧ u₁.2 = u₄.2) ↔
        u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) := by
      have h0 : (t₁ + k - u₁.1 = t₂ - u₄.1 ∧ u₁.2 = u₄.2) ↔
          (t₂ - u₄.1 = t₁ + k - u₁.1 ∧ u₄.2 = u₁.2) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩⟩
      simpa only [ha4] using h0.trans (hs_idx t₂ (t₁ + k) u₄ u₁)
    have h6_iff : (t₁ - u₂.1 = t₂ + k - u₃.1 ∧ u₂.2 = u₃.2) ↔
        u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) := by
      have h0 : (t₁ - u₂.1 = t₂ + k - u₃.1 ∧ u₂.2 = u₃.2) ↔
          (t₂ + k - u₃.1 = t₁ - u₂.1 ∧ u₃.2 = u₂.2) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩⟩
      simpa only [ha5] using h0.trans (hs_idx (t₂ + k) t₁ u₃ u₂)
    have e1 : (if t₁ + k - u₁.1 = t₁ - u₂.1 ∧ u₁.2 = u₂.2 then (1 : ℝ) else 0) =
        if u₁ = (u₂.1 + k, u₂.2) then 1 else 0 := by
      by_cases h : t₁ + k - u₁.1 = t₁ - u₂.1 ∧ u₁.2 = u₂.2
      · simp only [h, and_self, ↓reduceIte]; simp only [h1_iff.mp h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; simp only [mt h1_iff.mpr h, ↓reduceIte]
    have e2 : (if t₂ + k - u₃.1 = t₂ - u₄.1 ∧ u₃.2 = u₄.2 then (1 : ℝ) else 0) =
        if u₃ = (u₄.1 + k, u₄.2) then 1 else 0 := by
      by_cases h : t₂ + k - u₃.1 = t₂ - u₄.1 ∧ u₃.2 = u₄.2
      · simp only [h, and_self, ↓reduceIte]; simp only [h2_iff.mp h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; simp only [mt h2_iff.mpr h, ↓reduceIte]
    have e3 : (if t₁ + k - u₁.1 = t₂ + k - u₃.1 ∧ u₁.2 = u₃.2 then (1 : ℝ) else 0) =
        if u₃ = (u₁.1 + (t₂ - t₁), u₁.2) then 1 else 0 := by
      by_cases h : t₁ + k - u₁.1 = t₂ + k - u₃.1 ∧ u₁.2 = u₃.2
      · simp only [h, and_self, ↓reduceIte]; simp only [h3_iff.mp h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; simp only [mt h3_iff.mpr h, ↓reduceIte]
    have e4 : (if t₁ - u₂.1 = t₂ - u₄.1 ∧ u₂.2 = u₄.2 then (1 : ℝ) else 0) =
        if u₄ = (u₂.1 + (t₂ - t₁), u₂.2) then 1 else 0 := by
      by_cases h : t₁ - u₂.1 = t₂ - u₄.1 ∧ u₂.2 = u₄.2
      · simp only [h, and_self, ↓reduceIte]; simp only [h4_iff.mp h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; simp only [mt h4_iff.mpr h, ↓reduceIte]
    have e5 : (if t₁ + k - u₁.1 = t₂ - u₄.1 ∧ u₁.2 = u₄.2 then (1 : ℝ) else 0) =
        if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then 1 else 0 := by
      by_cases h : t₁ + k - u₁.1 = t₂ - u₄.1 ∧ u₁.2 = u₄.2
      · simp only [h, and_self, ↓reduceIte]; simp only [h5_iff.mp h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; simp only [mt h5_iff.mpr h, ↓reduceIte]
    have e6 : (if t₁ - u₂.1 = t₂ + k - u₃.1 ∧ u₂.2 = u₃.2 then (1 : ℝ) else 0) =
        if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0 := by
      by_cases h : t₁ - u₂.1 = t₂ + k - u₃.1 ∧ u₂.2 = u₃.2
      · simp only [h, and_self, ↓reduceIte]; simp only [h6_iff.mp h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; simp only [mt h6_iff.mpr h, ↓reduceIte]
    rw [e1, e2, e3, e4, e5, e6]
    ring
  simp_rw [hterm_eq]; simp only [Finset.sum_add_distrib]
  have ht1 := sum_quad_box_delta M K k k q z q z
  have ht2 : (∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
      (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        ((if u₃ = (u₁.1 + (t₂ - t₁), u₁.2) then (1 : ℝ) else 0) *
          (if u₄ = (u₂.1 + (t₂ - t₁), u₂.2) then 1 else 0))) =
      boxCovLag M K (t₂ - t₁) q q * boxCovLag M K (t₂ - t₁) z z := by
    rw [← sum_quad_box_delta M K (t₂ - t₁) (t₂ - t₁) q q z z]
    have hswap1 : (∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
          ((if u₃ = (u₁.1 + (t₂ - t₁), u₁.2) then (1 : ℝ) else 0) *
            (if u₄ = (u₂.1 + (t₂ - t₁), u₂.2) then 1 else 0))) =
        ∑ u₁ ∈ F, ∑ u₃ ∈ F, ∑ u₂ ∈ F, ∑ u₄ ∈ F,
          (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
            ((if u₃ = (u₁.1 + (t₂ - t₁), u₁.2) then (1 : ℝ) else 0) *
              (if u₄ = (u₂.1 + (t₂ - t₁), u₂.2) then 1 else 0)) :=
      Finset.sum_congr (rfl : F = F) fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr (rfl : F = F) fun u₃ _ ↦
      Finset.sum_congr (rfl : F = F) fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr (rfl : F = F) fun u₄ _ ↦
      Finset.sum_congr (rfl : F = F) fun u₂ _ ↦ by ring
  have ht3 : (∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
      (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
        ((if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then (1 : ℝ) else 0) *
          (if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0))) =
      boxCovLag M K (t₂ - t₁ - k) z q * boxCovLag M K (t₂ - t₁ + k) q z := by
    rw [← sum_quad_box_delta M K (t₂ - t₁ - k) (t₂ - t₁ + k) z q q z]
    have h1 : (∑ u₁ ∈ F, ∑ u₂ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F,
        (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
          ((if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then (1 : ℝ) else 0) *
            (if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0))) =
        ∑ u₁ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F, ∑ u₂ ∈ F,
          (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
            ((if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then (1 : ℝ) else 0) *
              (if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0)) := by
      refine Finset.sum_congr (rfl : F = F) fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr (rfl : F = F) fun _ _ ↦ Finset.sum_comm
    have h2 : (∑ u₁ ∈ F, ∑ u₃ ∈ F, ∑ u₄ ∈ F, ∑ u₂ ∈ F,
        (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
          ((if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then (1 : ℝ) else 0) *
            (if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0))) =
        ∑ u₁ ∈ F, ∑ u₄ ∈ F, ∑ u₃ ∈ F, ∑ u₂ ∈ F,
          (M u₁.1 q u₁.2 * M u₂.1 z u₂.2 * M u₃.1 q u₃.2 * M u₄.1 z u₄.2) *
            ((if u₄ = (u₁.1 + (t₂ - t₁ - k), u₁.2) then (1 : ℝ) else 0) *
              (if u₃ = (u₂.1 + (t₂ - t₁ + k), u₂.2) then 1 else 0)) :=
      Finset.sum_congr (rfl : F = F) fun _ _ ↦ Finset.sum_comm
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr (rfl : F = F) fun u₄ _ ↦
      Finset.sum_congr (rfl : F = F) fun u₁ _ ↦
      Finset.sum_congr (rfl : F = F) fun u₃ _ ↦
      Finset.sum_congr (rfl : F = F) fun u₂ _ ↦ by ring
  dsimp [F] at ht1 ht2 ht3; rw [ht1, ht2, ht3]

end L2FieldHelpers

public section

section L2FieldProperties
variable {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} {e : (Fin d → ℤ) → Ω → Fin p → ℝ}

omit [IsProbabilityMeasure P] in
private noncomputable def realLinearFieldL2Elem
    (he : IsStdGaussianWhiteNoiseField P e) (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ)
    (t : Fin d → ℤ) (q : Fin m) : Lp ℝ 4 P :=
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  limUnder atTop fun K : ℕ ↦
    (boxField_memLp_four he M K t q).toLp (fun ω ↦ boxField M e K t ω q)

omit [IsProbabilityMeasure P] in
private lemma realLinearFieldL2_eq_coeFn (he : IsStdGaussianWhiteNoiseField P e)
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (t : Fin d → ℤ) (q : Fin m) :
    (fun ω ↦ realLinearFieldL2 P M e t ω q) = (realLinearFieldL2Elem he M t q : Ω → ℝ) := by
  ext ω
  have h4 : ∀ K : ℕ,
      MemLp (fun ω' ↦ ∑ σ ∈ lambdaBox d K, (M σ).mulVec (e (t - σ) ω') q) 4 P :=
    fun K ↦ boxField_memLp_four he M K t q
  rw [realLinearFieldL2_apply]; split_ifs
  dsimp only [realLinearFieldL2Elem, boxField]

omit [IsProbabilityMeasure P] in
/-- Every coordinate `ω ↦ realLinearFieldL2 P M e t ω q` belongs to `L⁴(P)`. -/
theorem realLinearFieldL2_memLp_four (he : IsStdGaussianWhiteNoiseField P e)
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ realLinearFieldL2 P M e t ω q) 4 P := by
  rw [realLinearFieldL2_eq_coeFn he M t q]; exact Lp.memLp _

/-- Every coordinate `ω ↦ realLinearFieldL2 P M e t ω q` belongs to `L²(P)`. -/
theorem realLinearFieldL2_memLp_two (he : IsStdGaussianWhiteNoiseField P e)
    (M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ) (t : Fin d → ℤ) (q : Fin m) :
    MemLp (fun ω ↦ realLinearFieldL2 P M e t ω q) 2 P :=
  (realLinearFieldL2_memLp_four he M t q).mono_exponent (by norm_num)

omit [IsProbabilityMeasure P] in
private lemma eLpNorm_four_toReal_eq {X : Ω → ℝ} (hX : MemLp X 4 P) :
    (eLpNorm X 4 P).toReal = (∫ ω, X ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hX.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  have hint4 : Integrable (fun ω ↦ X ω ^ 4) P := by
    simpa only [show ∀ x : ℝ, x ^ 4 = x * x * x * x from fun _ ↦ by ring] using
      integrable_mul_four hX hX hX hX
  have heq := ofReal_integral_eq_lintegral_ofReal hint4 (ae_of_all _ fun _ ↦ by positivity)
  have hlint : ∫⁻ ω, ‖X ω‖ₑ ^ (4 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P := by
    congr 1 with ω
    have habs4 : |X ω| ^ 4 = X ω ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), habs4]
  have hpos : 0 ≤ ∫ ω, X ω ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
  rw [hlint, ← heq, ENNReal.ofReal_rpow_of_nonneg hpos (by norm_num : (0 : ℝ) ≤ 1 / 4),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hpos _)]

omit [IsProbabilityMeasure P] in
private lemma tendsto_boxField_eLpNorm_four (hM : IsFiniteEnergy M)
    (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (q : Fin m) :
    Tendsto (fun K ↦ eLpNorm (fun ω ↦ realLinearFieldL2 P M e t ω q -
      boxField M e K t ω q) 4 P) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let seq : ℕ → Lp ℝ 4 P := fun K ↦
    (boxField_memLp_four he M K t q).toLp (fun ω ↦ boxField M e K t ω q)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hsum : Tendsto (fun s : Finset (Fin d → ℤ) ↦ ∑ σ ∈ s, ‖M σ‖ ^ 2) atTop
        (𝓝 (∑' σ : Fin d → ℤ, ‖M σ‖ ^ 2)) := hM.hasSum
    rw [Metric.tendsto_nhds] at hsum
    let δ : ℝ := (ε / 2) ^ 2 / 9
    have hδ : 0 < δ := by positivity
    obtain ⟨s, hs⟩ := eventually_atTop.mp (hsum (δ / 2) (half_pos hδ))
    obtain ⟨K₀, hs_sub⟩ := exists_lambdaBox_superset s
    refine ⟨K₀, fun L hL K hK ↦ ?_⟩
    wlog hKL : K ≤ L generalizing K L
    · rw [dist_comm]; exact this K hK L hL (le_of_not_ge hKL)
    have hdiff_ae : ((seq L - seq K : Lp ℝ 4 P) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ boxField M e L t ω q - boxField M e K t ω q :=
      (Lp.coeFn_sub (seq L) (seq K)).trans ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))
    have hm : MemLp (fun ω ↦ boxField M e L t ω q - boxField M e K t ω q) 4 P :=
      (boxField_memLp_four he M L t q).sub (boxField_memLp_four he M K t q)
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff_ae, eLpNorm_four_toReal_eq hm]
    have hsub_eq (ω : Ω) : boxField M e L t ω q - boxField M e K t ω q =
        ∑ σ ∈ lambdaBox d L \ lambdaBox d K, (M σ).mulVec (e (t - σ) ω) q :=
      (Finset.sum_sdiff_eq_sub (lambdaBox_mono hKL)).symm
    have hsum_sdiff : ∑ σ ∈ lambdaBox d L \ lambdaBox d K, ‖M σ‖ ^ 2 < δ := by
      rw [Finset.sum_sdiff_eq_sub (lambdaBox_mono hKL)]
      have hle1 : ∑ σ ∈ lambdaBox d L, ‖M σ‖ ^ 2 ≤ ∑' σ, ‖M σ‖ ^ 2 :=
        hM.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have hlt2 := hs (lambdaBox d K) (hs_sub.trans (lambdaBox_mono hK))
      rw [Real.dist_eq] at hlt2
      have hdiff2 : (∑' σ, ‖M σ‖ ^ 2) - ∑ σ ∈ lambdaBox d K, ‖M σ‖ ^ 2 < δ / 2 :=
        (le_abs_self _).trans_lt (abs_sub_comm (∑ σ ∈ lambdaBox d K, ‖M σ‖ ^ 2) _ ▸ hlt2)
      linarith
    have hint_le : ∫ ω, (boxField M e L t ω q - boxField M e K t ω q) ^ 4 ∂P ≤ 9 * δ ^ 2 := by
      simp_rw [hsub_eq]
      refine (integral_finset_sum_pow_four_le he M _ t q).trans ?_
      have hnn : 0 ≤ ∑ σ ∈ lambdaBox d L \ lambdaBox d K, ‖M σ‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have h2 : 9 * δ ^ 2 < ε ^ 4 := by
      dsimp [δ]; have : 9 * ((ε / 2) ^ 2 / 9) ^ 2 = ε ^ 4 / 144 := by ring
      linarith [pow_pos hε 4]
    calc (∫ ω, (boxField M e L t ω q - boxField M e K t ω q) ^ 4 ∂P) ^ ((1 : ℝ) / 4)
        ≤ (9 * δ ^ 2) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hint_le (by norm_num)
      _ < (ε ^ 4) ^ ((1 : ℝ) / 4) := Real.rpow_lt_rpow (by positivity) h2 (by norm_num)
      _ = ε := by rw [← Real.rpow_natCast ε 4, ← Real.rpow_mul hε.le]; norm_num
  have hlim := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hsub_lim : Tendsto (fun K ↦ realLinearFieldL2Elem he M t q - seq K) atTop (𝓝 0) := by
    have h0 : realLinearFieldL2Elem he M t q - realLinearFieldL2Elem he M t q = 0 := sub_self _
    rw [← h0]; exact tendsto_const_nhds.sub hlim
  have hnorm_lim : Tendsto (fun K ↦ ‖realLinearFieldL2Elem he M t q - seq K‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsub_lim.norm
  have heq_norm : (fun K ↦ eLpNorm (fun ω ↦ realLinearFieldL2 P M e t ω q -
      boxField M e K t ω q) 4 P) =
      fun K ↦ ENNReal.ofReal ‖realLinearFieldL2Elem he M t q - seq K‖ := by
    ext K
    have hae : (fun ω ↦ realLinearFieldL2 P M e t ω q - boxField M e K t ω q) =ᵐ[P]
        ((realLinearFieldL2Elem he M t q - seq K : Lp ℝ 4 P) : Ω → ℝ) := by
      have h1 := realLinearFieldL2_eq_coeFn he M t q
      have h2 : (fun ω ↦ realLinearFieldL2 P M e t ω q - boxField M e K t ω q) =
          (fun ω ↦ realLinearFieldL2 P M e t ω q) - fun ω ↦ boxField M e K t ω q := rfl
      rw [h2, h1]; exact ((Lp.coeFn_sub _ _).trans
        (Filter.EventuallyEq.rfl.sub (MemLp.coeFn_toLp _))).symm
    rw [eLpNorm_congr_ae hae, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [heq_norm, ← ENNReal.ofReal_zero]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm_lim

omit [IsProbabilityMeasure P] in
private lemma tendsto_boxField_L4_integral (hM : IsFiniteEnergy M)
    (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (q : Fin m) :
    Tendsto (fun K ↦ ∫ ω, (realLinearFieldL2 P M e t ω q - boxField M e K t ω q) ^ 4 ∂P)
      atTop (𝓝 0) := by
  have h4 := tendsto_boxField_eLpNorm_four hM he t q
  have htoReal : Tendsto (fun K ↦ (ENNReal.toReal (eLpNorm (fun ω ↦ realLinearFieldL2 P M e t ω q -
      boxField M e K t ω q) 4 P)) ^ 4) atTop (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h4).pow 4
  refine htoReal.congr fun K ↦ ?_
  have hm : MemLp (fun ω ↦ realLinearFieldL2 P M e t ω q - boxField M e K t ω q) 4 P :=
    (realLinearFieldL2_memLp_four he M t q).sub (boxField_memLp_four he M K t q)
  rw [eLpNorm_four_toReal_eq hm, ← Real.rpow_natCast _ 4,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

omit [IsProbabilityMeasure P] in
private lemma integral_abs_mul_four_le {A B C D : Ω → ℝ}
    (hA : MemLp A 4 P) (hB : MemLp B 4 P) (hC : MemLp C 4 P) (hD : MemLp D 4 P) :
    |∫ ω, A ω * B ω * C ω * D ω ∂P| ≤
      (∫ ω, A ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, B ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) *
      (∫ ω, C ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, D ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by
  have hcs2 (X Y : Ω → ℝ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
      ∫ ω, |X ω * Y ω| ∂P ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂P) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by
    have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hX) (by simpa using hY)
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs] at hcs
    have hcs2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs 2
    simp only [← Real.sqrt_eq_rpow, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs2
    have hcs3 := Real.le_sqrt_of_sq_le hcs2
    rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs3
    simp_rw [← abs_mul] at hcs3; exact hcs3
  have hsq_mem (X : Ω → ℝ) (hX : MemLp X 4 P) : MemLp (fun ω ↦ X ω ^ 2) 2 P := by
    simpa only [sq] using memLp_mul_two hX hX
  have h4_le (X : Ω → ℝ) :
      Real.sqrt (Real.sqrt (∫ ω, X ω ^ 4 ∂P)) = (∫ ω, X ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have h1 := hcs2 (fun ω ↦ A ω * B ω) (fun ω ↦ C ω * D ω)
    (memLp_mul_two hA hB) (memLp_mul_two hC hD)
  have h2 := hcs2 (fun ω ↦ A ω ^ 2) (fun ω ↦ B ω ^ 2) (hsq_mem A hA) (hsq_mem B hB)
  have h3 := hcs2 (fun ω ↦ C ω ^ 2) (fun ω ↦ D ω ^ 2) (hsq_mem C hC) (hsq_mem D hD)
  simp_rw [show ∀ ω, |(A ω * B ω) * (C ω * D ω)| = |A ω * B ω * C ω * D ω| from
      fun _ ↦ by ring_nf,
    show ∀ ω, |A ω ^ 2 * B ω ^ 2| = (A ω * B ω) ^ 2 from
      fun ω ↦ by rw [abs_of_nonneg (by positivity)]; ring,
    show ∀ ω, |C ω ^ 2 * D ω ^ 2| = (C ω * D ω) ^ 2 from
      fun ω ↦ by rw [abs_of_nonneg (by positivity)]; ring,
    show ∀ ω, (A ω ^ 2) ^ 2 = A ω ^ 4 from fun _ ↦ by ring,
    show ∀ ω, (B ω ^ 2) ^ 2 = B ω ^ 4 from fun _ ↦ by ring,
    show ∀ ω, (C ω ^ 2) ^ 2 = C ω ^ 4 from fun _ ↦ by ring,
    show ∀ ω, (D ω ^ 2) ^ 2 = D ω ^ 4 from fun _ ↦ by ring] at h1 h2 h3
  have h2' := Real.sqrt_le_sqrt h2; have h3' := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_mul (Real.sqrt_nonneg _), h4_le A, h4_le B] at h2'
  rw [Real.sqrt_mul (Real.sqrt_nonneg _), h4_le C, h4_le D] at h3'
  calc |∫ ω, A ω * B ω * C ω * D ω ∂P|
      ≤ ∫ ω, |A ω * B ω * C ω * D ω| ∂P := abs_integral_le_integral_abs
    _ ≤ Real.sqrt (∫ ω, (A ω * B ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (C ω * D ω) ^ 2 ∂P) := h1
    _ ≤ ((∫ ω, A ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, B ω ^ 4 ∂P) ^ ((1 : ℝ) / 4)) *
          ((∫ ω, C ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, D ω ^ 4 ∂P) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul h2' h3' (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

omit [IsProbabilityMeasure P] in
private lemma tendsto_integral_mul_four_of_L4
    {Y1 Y2 Y3 Y4 : Ω → ℝ} {S1 S2 S3 S4 : ℕ → Ω → ℝ}
    (hY1 : MemLp Y1 4 P) (hY2 : MemLp Y2 4 P) (hY3 : MemLp Y3 4 P) (hY4 : MemLp Y4 4 P)
    (hS1 : ∀ K, MemLp (S1 K) 4 P) (hS2 : ∀ K, MemLp (S2 K) 4 P)
    (hS3 : ∀ K, MemLp (S3 K) 4 P) (hS4 : ∀ K, MemLp (S4 K) 4 P)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    (bS1 : ∀ K, (∫ ω, S1 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0)
    (bS2 : ∀ K, (∫ ω, S2 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0)
    (bS3 : ∀ K, (∫ ω, S3 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0)
    (bY2 : (∫ ω, Y2 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0)
    (bY3 : (∫ ω, Y3 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0)
    (bY4 : (∫ ω, Y4 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0)
    (hl1 : Tendsto (fun K ↦ ∫ ω, (Y1 ω - S1 K ω) ^ 4 ∂P) atTop (𝓝 0))
    (hl2 : Tendsto (fun K ↦ ∫ ω, (Y2 ω - S2 K ω) ^ 4 ∂P) atTop (𝓝 0))
    (hl3 : Tendsto (fun K ↦ ∫ ω, (Y3 ω - S3 K ω) ^ 4 ∂P) atTop (𝓝 0))
    (hl4 : Tendsto (fun K ↦ ∫ ω, (Y4 ω - S4 K ω) ^ 4 ∂P) atTop (𝓝 0)) :
    Tendsto (fun K ↦ ∫ ω, S1 K ω * S2 K ω * S3 K ω * S4 K ω ∂P) atTop
      (𝓝 (∫ ω, Y1 ω * Y2 ω * Y3 ω * Y4 ω ∂P)) := by
  have hdiff_le (K : ℕ) :
      |∫ ω, Y1 ω * Y2 ω * Y3 ω * Y4 ω ∂P - ∫ ω, S1 K ω * S2 K ω * S3 K ω * S4 K ω ∂P| ≤
        C0 ^ 3 * ((∫ ω, (Y1 ω - S1 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
          (∫ ω, (Y2 ω - S2 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
          (∫ ω, (Y3 ω - S3 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
          (∫ ω, (Y4 ω - S4 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4)) := by
    have i1 : Integrable (fun ω ↦ (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω) P :=
      integrable_mul_four (hY1.sub (hS1 K)) hY2 hY3 hY4
    have i2 : Integrable (fun ω ↦ S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω) P :=
      integrable_mul_four (hS1 K) (hY2.sub (hS2 K)) hY3 hY4
    have i3 : Integrable (fun ω ↦ S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω) P :=
      integrable_mul_four (hS1 K) (hS2 K) (hY3.sub (hS3 K)) hY4
    have i4 : Integrable (fun ω ↦ S1 K ω * S2 K ω * S3 K ω * (Y4 ω - S4 K ω)) P :=
      integrable_mul_four (hS1 K) (hS2 K) (hS3 K) (hY4.sub (hS4 K))
    have hrew : ∫ ω, Y1 ω * Y2 ω * Y3 ω * Y4 ω ∂P - ∫ ω, S1 K ω * S2 K ω * S3 K ω * S4 K ω ∂P =
        (∫ ω, (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω ∂P) +
        (∫ ω, S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω ∂P) +
        (∫ ω, S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω ∂P) +
        (∫ ω, S1 K ω * S2 K ω * S3 K ω * (Y4 ω - S4 K ω) ∂P) := by
      have h12 : (∫ ω, (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω ∂P) +
          (∫ ω, S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω ∂P) =
          ∫ ω, ((Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω +
            S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω) ∂P := (integral_add i1 i2).symm
      have h123 : (∫ ω, ((Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω +
            S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω) ∂P) +
          (∫ ω, S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω ∂P) =
          ∫ ω, (((Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω +
            S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω) +
            S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω) ∂P := (integral_add (i1.add i2) i3).symm
      have h1234 : (∫ ω, (((Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω +
            S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω) +
            S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω) ∂P) +
          (∫ ω, S1 K ω * S2 K ω * S3 K ω * (Y4 ω - S4 K ω) ∂P) =
          ∫ ω, ((((Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω +
            S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω) +
            S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω) +
            S1 K ω * S2 K ω * S3 K ω * (Y4 ω - S4 K ω)) ∂P :=
        (integral_add ((i1.add i2).add i3) i4).symm
      rw [← integral_sub (integrable_mul_four hY1 hY2 hY3 hY4)
          (integrable_mul_four (hS1 K) (hS2 K) (hS3 K) (hS4 K)), h12, h123, h1234]
      refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      ring
    have t1 := integral_abs_mul_four_le (hY1.sub (hS1 K)) hY2 hY3 hY4
    have t2 := integral_abs_mul_four_le (hS1 K) (hY2.sub (hS2 K)) hY3 hY4
    have t3 := integral_abs_mul_four_le (hS1 K) (hS2 K) (hY3.sub (hS3 K)) hY4
    have t4 := integral_abs_mul_four_le (hS1 K) (hS2 K) (hS3 K) (hY4.sub (hS4 K))
    have bs1 := bS1 K; have bs2 := bS2 K; have bs3 := bS3 K
    have nn1 : 0 ≤ (∫ ω, (Y1 ω - S1 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by positivity
    have nn2 : 0 ≤ (∫ ω, (Y2 ω - S2 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by positivity
    have nn3 : 0 ≤ (∫ ω, (Y3 ω - S3 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by positivity
    have nn4 : 0 ≤ (∫ ω, (Y4 ω - S4 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by positivity
    have c1 : (∫ ω, Y2 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, Y3 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) *
        (∫ ω, Y4 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0 ^ 3 := by
      calc _ ≤ C0 * C0 * C0 := by gcongr
        _ = C0 ^ 3 := by ring
    have c2 : (∫ ω, S1 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, Y3 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) *
        (∫ ω, Y4 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0 ^ 3 := by
      calc _ ≤ C0 * C0 * C0 := by gcongr
        _ = C0 ^ 3 := by ring
    have c3 : (∫ ω, S1 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, S2 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) *
        (∫ ω, Y4 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0 ^ 3 := by
      calc (∫ ω, S1 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, S2 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) *
            (∫ ω, Y4 ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0 * C0 * C0 := by gcongr
        _ = C0 ^ 3 := by ring
    have c4 : (∫ ω, S1 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) * (∫ ω, S2 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) *
        (∫ ω, S3 K ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤ C0 ^ 3 := by
      calc _ ≤ C0 * C0 * C0 := by gcongr
        _ = C0 ^ 3 := by ring
    rw [hrew]
    have ha1 : |(∫ ω, (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω ∂P) +
        (∫ ω, S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω ∂P) +
        (∫ ω, S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω ∂P)| ≤
        |∫ ω, (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω ∂P| +
        |∫ ω, S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω ∂P| +
        |∫ ω, S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω ∂P| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have ha2 : |(∫ ω, (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω ∂P) +
        (∫ ω, S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω ∂P) +
        (∫ ω, S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω ∂P) +
        (∫ ω, S1 K ω * S2 K ω * S3 K ω * (Y4 ω - S4 K ω) ∂P)| ≤
        |∫ ω, (Y1 ω - S1 K ω) * Y2 ω * Y3 ω * Y4 ω ∂P| +
        |∫ ω, S1 K ω * (Y2 ω - S2 K ω) * Y3 ω * Y4 ω ∂P| +
        |∫ ω, S1 K ω * S2 K ω * (Y3 ω - S3 K ω) * Y4 ω ∂P| +
        |∫ ω, S1 K ω * S2 K ω * S3 K ω * (Y4 ω - S4 K ω) ∂P| :=
      (abs_add_le _ _).trans (add_le_add ha1 le_rfl)
    dsimp only [Pi.sub_apply] at t1 t2 t3 t4
    nlinarith [t1, t2, t3, t4]
  have hcont : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) := Real.continuous_rpow_const (by norm_num)
  have h0 : (0 : ℝ) ^ ((1 : ℝ) / 4) = 0 := by simp
  have f1 : Tendsto (fun K ↦ (∫ ω, (Y1 ω - S1 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hl1
  have f2 : Tendsto (fun K ↦ (∫ ω, (Y2 ω - S2 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hl2
  have f3 : Tendsto (fun K ↦ (∫ ω, (Y3 ω - S3 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hl3
  have f4 : Tendsto (fun K ↦ (∫ ω, (Y4 ω - S4 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0] using (hcont.tendsto 0).comp hl4
  have hbound : Tendsto (fun K ↦ C0 ^ 3 * ((∫ ω, (Y1 ω - S1 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
      (∫ ω, (Y2 ω - S2 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
      (∫ ω, (Y3 ω - S3 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
      (∫ ω, (Y4 ω - S4 K ω) ^ 4 ∂P) ^ ((1 : ℝ) / 4))) atTop (𝓝 0) := by
    simpa using (((f1.add f2).add f3).add f4).const_mul (C0 ^ 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using
      (tendsto_const_nhds (x := ∫ ω, Y1 ω * Y2 ω * Y3 ω * Y4 ω ∂P)).sub hbound)
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := ∫ ω, Y1 ω * Y2 ω * Y3 ω * Y4 ω ∂P)).add hbound)
    (Filter.Eventually.of_forall fun K ↦ by have h := abs_sub_le_iff.mp (hdiff_le K); linarith)
    (Filter.Eventually.of_forall fun K ↦ by have h := abs_sub_le_iff.mp (hdiff_le K); linarith)

omit [IsProbabilityMeasure P] in
private lemma boxField_L4_moment_le (hM : IsFiniteEnergy M)
    (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (q : Fin m) (K : ℕ) :
    (∫ ω, (boxField M e K t ω q) ^ 4 ∂P) ^ ((1 : ℝ) / 4) ≤
      (9 * (∑' σ, ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4) :=
  Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    ((integral_finset_sum_pow_four_le he M _ t q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (hM.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) 2) (by norm_num))) (by norm_num)

omit [IsProbabilityMeasure P] in
private lemma tendsto_integral_mul_four_boxField (hM : IsFiniteEnergy M)
    (he : IsStdGaussianWhiteNoiseField P e) (t₁ t₂ t₃ t₄ : Fin d → ℤ) (q₁ q₂ q₃ q₄ : Fin m) :
    Tendsto (fun K ↦ ∫ ω, boxField M e K t₁ ω q₁ * boxField M e K t₂ ω q₂ *
      boxField M e K t₃ ω q₃ * boxField M e K t₄ ω q₄ ∂P) atTop
      (𝓝 (∫ ω, realLinearFieldL2 P M e t₁ ω q₁ * realLinearFieldL2 P M e t₂ ω q₂ *
        realLinearFieldL2 P M e t₃ ω q₃ * realLinearFieldL2 P M e t₄ ω q₄ ∂P)) := by
  let B0 := (9 * (∑' σ, ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4)
  let M1 := (∫ ω, realLinearFieldL2 P M e t₁ ω q₁ ^ 4 ∂P) ^ ((1 : ℝ) / 4)
  let M2 := (∫ ω, realLinearFieldL2 P M e t₂ ω q₂ ^ 4 ∂P) ^ ((1 : ℝ) / 4)
  let M3 := (∫ ω, realLinearFieldL2 P M e t₃ ω q₃ ^ 4 ∂P) ^ ((1 : ℝ) / 4)
  let M4 := (∫ ω, realLinearFieldL2 P M e t₄ ω q₄ ^ 4 ∂P) ^ ((1 : ℝ) / 4)
  let C0 := max B0 (max M1 (max M2 (max M3 M4)))
  have hB0 : B0 ≤ C0 := le_max_left B0 _
  have hM2 : M2 ≤ C0 := (le_max_left M2 _).trans ((le_max_right M1 _).trans (le_max_right B0 _))
  have hM3 : M3 ≤ C0 := (le_max_left M3 _).trans
    ((le_max_right M2 _).trans ((le_max_right M1 _).trans (le_max_right B0 _)))
  have hM4 : M4 ≤ C0 := (le_max_right M3 M4).trans
    ((le_max_right M2 _).trans ((le_max_right M1 _).trans (le_max_right B0 _)))
  exact tendsto_integral_mul_four_of_L4 (C0 := C0)
    (realLinearFieldL2_memLp_four he M t₁ q₁) (realLinearFieldL2_memLp_four he M t₂ q₂)
    (realLinearFieldL2_memLp_four he M t₃ q₃) (realLinearFieldL2_memLp_four he M t₄ q₄)
    (fun K ↦ boxField_memLp_four he M K t₁ q₁) (fun K ↦ boxField_memLp_four he M K t₂ q₂)
    (fun K ↦ boxField_memLp_four he M K t₃ q₃) (fun K ↦ boxField_memLp_four he M K t₄ q₄)
    (by positivity)
    (fun K ↦ (boxField_L4_moment_le hM he t₁ q₁ K).trans hB0)
    (fun K ↦ (boxField_L4_moment_le hM he t₂ q₂ K).trans hB0)
    (fun K ↦ (boxField_L4_moment_le hM he t₃ q₃ K).trans hB0)
    hM2 hM3 hM4
    (tendsto_boxField_L4_integral hM he t₁ q₁) (tendsto_boxField_L4_integral hM he t₂ q₂)
    (tendsto_boxField_L4_integral hM he t₃ q₃) (tendsto_boxField_L4_integral hM he t₄ q₄)

/-- Second-order stationarity of the finite-energy limit field `realLinearFieldL2 P M e`. -/
theorem realProcessCov_realLinearFieldL2 (hM : IsFiniteEnergy M)
    (he : IsStdGaussianWhiteNoiseField P e) (t k : Fin d → ℤ) :
    realProcessCov P (realLinearFieldL2 P M e) t k = realCovLag M k := by
  ext q z; rw [realProcessCov_apply, realCovLag_apply]
  let B0 := (9 * (∑' σ, ‖M σ‖ ^ 2) ^ 2) ^ ((1 : ℝ) / 4)
  let M1 := (∫ ω, realLinearFieldL2 P M e (t + k) ω q ^ 4 ∂P) ^ ((1 : ℝ) / 4)
  let M2 := (∫ ω, realLinearFieldL2 P M e t ω z ^ 4 ∂P) ^ ((1 : ℝ) / 4)
  let C0 := max (max B0 1) (max M1 M2)
  have hB0 : B0 ≤ C0 := (le_max_left B0 1).trans (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ C0 := (le_max_right B0 1).trans (le_max_left _ _)
  have hM2 : M2 ≤ C0 := (le_max_right M1 M2).trans (le_max_right _ _)
  have hlim_prod := tendsto_integral_mul_four_of_L4 (C0 := C0)
    (realLinearFieldL2_memLp_four he M (t + k) q) (realLinearFieldL2_memLp_four he M t z)
    (memLp_const (1 : ℝ)) (memLp_const (1 : ℝ))
    (fun K ↦ boxField_memLp_four he M K (t + k) q) (fun K ↦ boxField_memLp_four he M K t z)
    (fun _ ↦ memLp_const (1 : ℝ)) (fun _ ↦ memLp_const (1 : ℝ))
    (by positivity)
    (fun K ↦ (boxField_L4_moment_le hM he (t + k) q K).trans hB0)
    (fun K ↦ (boxField_L4_moment_le hM he t z K).trans hB0)
    (fun _ ↦ by simpa [probReal_univ] using h1)
    hM2 (by simpa [probReal_univ] using h1) (by simpa [probReal_univ] using h1)
    (tendsto_boxField_L4_integral hM he (t + k) q) (tendsto_boxField_L4_integral hM he t z)
    (by simp) (by simp)
  simp only [mul_one] at hlim_prod
  have hbox (K : ℕ) : ∫ ω, boxField M e K (t + k) ω q * boxField M e K t ω z ∂P =
      boxCovLag M K k q z := by
    classical
    let F := lambdaBox d K ×ˢ (Finset.univ : Finset (Fin p))
    have hbox_F (s : Fin d → ℤ) (r : Fin m) (ω : Ω) :
        boxField M e K s ω r = ∑ u ∈ F, M u.1 r u.2 * e (s - u.1) ω u.2 := by
      simp only [boxField, F, Finset.sum_product, Matrix.mulVec, dotProduct]
    have hint (u₁ u₂ : (Fin d → ℤ) × Fin p) :
        Integrable (fun ω ↦ (M u₁.1 q u₁.2 * M u₂.1 z u₂.2) *
          (e (t + k - u₁.1) ω u₁.2 * e (t - u₂.1) ω u₂.2)) P :=
      ((memLp_mul_two (he.memLp_four _ _) (he.memLp_four _ _)).integrable (by norm_num)).const_mul _
    simp_rw [hbox_F, Finset.sum_mul_sum]
    have hexp (ω : Ω) :
        ∑ u₁ ∈ F, ∑ u₂ ∈ F, (M u₁.1 q u₁.2 * e (t + k - u₁.1) ω u₁.2) *
          (M u₂.1 z u₂.2 * e (t - u₂.1) ω u₂.2) =
        ∑ u₁ ∈ F, ∑ u₂ ∈ F, (M u₁.1 q u₁.2 * M u₂.1 z u₂.2) *
          (e (t + k - u₁.1) ω u₁.2 * e (t - u₂.1) ω u₂.2) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum F fun _ _ ↦ integrable_finsetSum F fun _ _ ↦ hint _ _]
    have hidx (u₁ u₂ : (Fin d → ℤ) × Fin p) :
        (t + k - u₁.1 = t - u₂.1 ∧ u₁.2 = u₂.2) ↔ u₁ = (u₂.1 + k, u₂.2) := by
      rw [Prod.ext_iff, and_congr_left_iff]; intro _
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h1 := congrArg (fun x ↦ x + u₁.1 + u₂.1 - t) h
        simpa [sub_eq_add_neg, add_left_comm, add_comm] using h1.symm
      · rw [h]; simp [sub_eq_add_neg, add_comm]
    have hdouble : (∑ u₁ ∈ F, ∫ ω, ∑ u₂ ∈ F, (M u₁.1 q u₁.2 * M u₂.1 z u₂.2) *
        (e (t + k - u₁.1) ω u₁.2 * e (t - u₂.1) ω u₂.2) ∂P) =
        ∑ u₁ ∈ F, ∑ u₂ ∈ F, if u₁ = (u₂.1 + k, u₂.2) then
          M u₁.1 q u₁.2 * M u₂.1 z u₂.2 else 0 := by
      refine Finset.sum_congr (rfl : F = F) fun u₁ _ ↦ ?_
      rw [integral_finsetSum F fun _ _ ↦ hint _ _]
      refine Finset.sum_congr (rfl : F = F) fun u₂ _ ↦ ?_
      rw [integral_const_mul, he.isRealWhiteNoiseL4.integral_mul_two]
      simp only [hidx, mul_ite, mul_one, mul_zero]
    rw [hdouble, Finset.sum_comm (s := F) (t := F)]
    dsimp only [boxCovLag, F, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Finset.sum_ite_eq' (lambdaBox d K ×ˢ (Finset.univ : Finset (Fin p))),
      Finset.mem_product, Finset.mem_univ, and_true]
    by_cases hm : σ + k ∈ lambdaBox d K
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hbox] at hlim_prod
  exact tendsto_nhds_unique hlim_prod (tendsto_boxCovLag hM k q z)

theorem integral_quad_realLinearFieldL2 (hM : IsFiniteEnergy M)
    (he : IsStdGaussianWhiteNoiseField P e) (t₁ t₂ k : Fin d → ℤ) (q z : Fin m) :
    ∫ ω, realLinearFieldL2 P M e (t₁ + k) ω q * realLinearFieldL2 P M e t₁ ω z *
      realLinearFieldL2 P M e (t₂ + k) ω q * realLinearFieldL2 P M e t₂ ω z ∂P =
      realCovLag M k q z * realCovLag M k q z +
      realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z +
      realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z := by
  have h1 := tendsto_integral_mul_four_boxField hM he (t₁ + k) t₁ (t₂ + k) t₂ q z q z
  simp_rw [integral_quad_boxField he M _ t₁ t₂ k q z] at h1
  have h2 : Tendsto (fun K ↦
      boxCovLag M K k q z * boxCovLag M K k q z +
      boxCovLag M K (t₂ - t₁) q q * boxCovLag M K (t₂ - t₁) z z +
      boxCovLag M K (t₂ - t₁ - k) z q * boxCovLag M K (t₂ - t₁ + k) q z) atTop
      (𝓝 (realCovLag M k q z * realCovLag M k q z +
        realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z +
        realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z)) :=
    (((tendsto_boxCovLag hM k q z).mul (tendsto_boxCovLag hM k q z)).add
      ((tendsto_boxCovLag hM (t₂ - t₁) q q).mul (tendsto_boxCovLag hM (t₂ - t₁) z z))).add
      ((tendsto_boxCovLag hM (t₂ - t₁ - k) z q).mul (tendsto_boxCovLag hM (t₂ - t₁ + k) q z))
  exact tendsto_nhds_unique h1 h2

theorem ae_eq_realLinearField_realLinearFieldL2 (hM : IsBIBOStable M)
    (he : IsStdGaussianWhiteNoiseField P e) (t : Fin d → ℤ) (q : Fin m) :
    (fun ω ↦ realLinearField M e t ω q) =ᵐ[P] (fun ω ↦ realLinearFieldL2 P M e t ω q) := by
  have h4 := tendsto_boxField_eLpNorm_four hM.isFiniteEnergy he t q
  have hmeas : TendstoInMeasure P (fun K ω ↦ boxField M e K t ω q) atTop
      (fun ω ↦ realLinearFieldL2 P M e t ω q) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (4 : ℝ≥0∞) ≠ 0) ?_
    refine h4.congr fun K ↦ ?_
    rw [← eLpNorm_neg]
    congr 1 with ω; simp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hae_sum : ∀ᵐ ω ∂P, Summable fun σ : Fin d → ℤ ↦ (M σ).mulVec (e (t - σ) ω) q := by
    have he1 (s : Fin d → ℤ) (i : Fin p) : ∫⁻ ω, ‖e s ω i‖ₑ ∂P ≤ 1 := by
      have hm1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := P) (f := fun ω ↦ e s ω i)
        (p := 1) (q := 2) (by norm_num)
      have h2 : eLpNorm (fun ω ↦ e s ω i) 2 P ≤ 1 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (he.memLp_four s i).aestronglyMeasurable, ENNReal.toReal_ofNat]
        have heq := ofReal_integral_eq_lintegral_ofReal
          ((he.isRealWhiteNoiseL4.memLp_two s i).integrable_sq) (ae_of_all _ fun _ ↦ sq_nonneg _)
        rw [he.integral_sq_eq_one s i, ENNReal.ofReal_one] at heq
        have hlint : ∫⁻ ω, ‖e s ω i‖ₑ ^ (2 : ℝ) ∂P = 1 := by
          rw [heq]; congr 1 with ω
          simp [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [hlint]; simp
      simpa [eLpNorm_one_eq_lintegral_eNorm (he.memLp_four s i).aestronglyMeasurable] using
        hm1.trans h2
    have hterm_le (σ : Fin d → ℤ) :
        ∫⁻ ω, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P ≤ ENNReal.ofReal ((p : ℝ) * ‖M σ‖) := by
      have hpt (ω : Ω) : ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ≤
          ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ := by
        have htri : ‖(M σ).mulVec (e (t - σ) ω) q‖ ≤ ∑ i : Fin p, ‖M σ q i‖ * ‖e (t - σ) ω i‖ := by
          change ‖∑ i : Fin p, M σ q i * e (t - σ) ω i‖ ≤ _
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_mul_le _ _)
        calc ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ
            = ENNReal.ofReal ‖(M σ).mulVec (e (t - σ) ω) q‖ := by simp [Real.eNorm_eq_ofReal_abs]
          _ ≤ ENNReal.ofReal (∑ i : Fin p, ‖M σ q i‖ * ‖e (t - σ) ω i‖) :=
              ENNReal.ofReal_le_ofReal htri
          _ = ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ENNReal.ofReal_mul (norm_nonneg _)]; simp [Real.eNorm_eq_ofReal_abs]
      have hsum_lint : ∫⁻ ω, ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ ∂P =
          ∑ i : Fin p, ∫⁻ ω, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ ∂P := by
        refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
        simp_rw [Finset.sum_insert hi]
        rw [lintegral_add_left'
          ((he.memLp_four (t - σ) i).aestronglyMeasurable.eNorm.const_mul _), ih]
      calc ∫⁻ ω, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P
          ≤ ∫⁻ ω, ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ‖e (t - σ) ω i‖ₑ ∂P := lintegral_mono hpt
        _ = ∑ i : Fin p, ENNReal.ofReal ‖M σ q i‖ * ∫⁻ ω, ‖e (t - σ) ω i‖ₑ ∂P := by
            rw [hsum_lint]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∑ i : Fin p, ENNReal.ofReal ‖M σ‖ * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul' ?_ (he1 (t - σ) i)
            exact ENNReal.ofReal_le_ofReal (Matrix.norm_apply_le_frobenius_norm (M σ) q i)
        _ = ENNReal.ofReal ((p : ℝ) * ‖M σ‖) := by simp [ENNReal.ofReal_mul (Nat.cast_nonneg p)]
    have hae : ∀ σ : Fin d → ℤ, AEMeasurable (fun ω ↦ ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ) P :=
      fun σ ↦ (memLp_finsetSum Finset.univ fun i _ ↦
        (he.memLp_four (t - σ) i).const_mul (M σ q i)).aestronglyMeasurable.eNorm
    have hlt : ∫⁻ ω, ∑' σ : Fin d → ℤ, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P < ⊤ := by
      rw [lintegral_tsum hae]
      calc ∑' σ : Fin d → ℤ, ∫⁻ ω, ‖(M σ).mulVec (e (t - σ) ω) q‖ₑ ∂P
          ≤ ∑' σ : Fin d → ℤ, ENNReal.ofReal ((p : ℝ) * ‖M σ‖) := tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' σ : Fin d → ℤ, (p : ℝ) * ‖M σ‖) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((isBIBOStable_iff.mp hM).mul_left (p : ℝ))).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hae) hlt.ne] with ω hω
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hω.ne).of_norm
  filter_upwards [hφ_ae, hae_sum] with ω hω1 hω2
  have hbox_lim : Tendsto (fun K ↦ boxField M e K t ω q) atTop (𝓝 (realLinearField M e t ω q)) := by
    have hhas : Tendsto (fun s : Finset (Fin d → ℤ) ↦ ∑ σ ∈ s, (M σ).mulVec (e (t - σ) ω) q)
        atTop (𝓝 (realLinearField M e t ω q)) := hω2.hasSum
    rw [Metric.tendsto_nhds] at hhas ⊢; intro ε hε
    obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas ε hε)
    obtain ⟨K₀, hs_sub⟩ := exists_lambdaBox_superset s
    filter_upwards [eventually_ge_atTop K₀] with K hK
    exact hs (lambdaBox d K) (hs_sub.trans (lambdaBox_mono hK))
  exact tendsto_nhds_unique (hbox_lim.comp hφ_mono.tendsto_atTop) hω1

/-- Counterexample impulse response `M(σ) = (σ + 1)^{-3/5}` for `σ ≥ 0` (`0` for `σ < 0`) in
`d = 1, m = 1, p = 1` demonstrating that `M ∈ ℓ²(ℤ)` (`IsFiniteEnergy M`) does not imply
`R_k ∈ ℓ²(ℤ)` (Remark 4, `consistency.tex`, lines 596--601). -/
noncomputable def finiteEnergyCounterexampleM (σ : Fin 1 → ℤ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ if 0 ≤ σ 0 then ((σ 0 : ℝ) + 1) ^ (-(3 : ℝ) / 5) else 0

/-- `finiteEnergyCounterexampleM` satisfies `IsFiniteEnergy` (`\eqref{eq:l2sys}`). -/
theorem isFiniteEnergy_finiteEnergyCounterexampleM :
    IsFiniteEnergy finiteEnergyCounterexampleM := by
  rw [isFiniteEnergy_iff]
  have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(6 : ℝ) / 5) := by
    have hp := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 6 / 5)
    refine ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hinv : ((n : ℝ) + 1) ^ (-(6 : ℝ) / 5) = (((n : ℝ) + 1) ^ ((6 : ℝ) / 5))⁻¹ := by
      rw [show (-(6 : ℝ) / 5) = -((6 : ℝ) / 5) by norm_num, Real.rpow_neg hn]
    simpa only [Nat.cast_add, Nat.cast_one, inv_eq_one_div] using hinv.symm
  let emb : ℕ → (Fin 1 → ℤ) := fun n _ ↦ (n : ℤ)
  have hemb_inj : Function.Injective emb := fun a b h ↦ Nat.cast_injective (congrFun h 0)
  refine (hemb_inj.summable_iff
    (f := fun σ : Fin 1 → ℤ ↦ ‖finiteEnergyCounterexampleM σ‖ ^ 2) ?_).mp ?_
  · intro σ hσ
    have hneg : σ 0 < 0 := by
      by_contra hge
      push Not at hge
      refine hσ ⟨(σ 0).toNat, ?_⟩
      ext j; rw [Fin.eq_zero j]
      dsimp only [emb]
      rw [Int.toNat_of_nonneg hge]
    dsimp only [finiteEnergyCounterexampleM, Matrix.of_apply]
    rw [ite_eq_right (fun h ↦ False.elim (not_le.mpr hneg h)), Matrix.frobenius_norm_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      norm_zero]
    norm_num
  · refine h1.congr fun n ↦ ?_
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hval : finiteEnergyCounterexampleM (emb n) 0 0 = ((n : ℝ) + 1) ^ (-(3 : ℝ) / 5) := by
      dsimp only [emb, finiteEnergyCounterexampleM, Matrix.of_apply]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.cast_natCast]
    simp only [Function.comp_apply, Matrix.frobenius_norm_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hval, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hn _), ← Real.rpow_natCast]
    rw [← Real.rpow_mul hn, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hn]
    congr 1; norm_num

/-- Pointwise lower bound `2^{-6/5} (m + 1)^{-2/5} ≤ ‖R_{m + 1}‖²` for the positive-lag
autocovariances of `finiteEnergyCounterexampleM`. -/
theorem realCovLag_sq_finiteEnergyCounterexampleM_ge (m : ℕ) :
    ((2 : ℝ) ^ (-(3 : ℝ) / 5)) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5) ≤
      ‖realCovLag finiteEnergyCounterexampleM (fun _ ↦ ((m + 1 : ℕ) : ℤ))‖ ^ 2 := by
  let emb : ℕ → (Fin 1 → ℤ) := fun k _ ↦ ((k + 1 : ℕ) : ℤ)
  change ((2 : ℝ) ^ (-(3 : ℝ) / 5)) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5) ≤
    ‖realCovLag finiteEnergyCounterexampleM (emb m)‖ ^ 2
  have hlag_ge : (2 : ℝ) ^ (-(3 : ℝ) / 5) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 5) ≤
      realCovLag finiteEnergyCounterexampleM (emb m) 0 0 := by
    have hsum_entry : Summable fun σ : Fin 1 → ℤ ↦
        (finiteEnergyCounterexampleM (σ + emb m) * (finiteEnergyCounterexampleM σ)ᵀ) 0 0 :=
      isFiniteEnergy_finiteEnergyCounterexampleM.summable_realCovLag_term (emb m) 0 0
    rw [realCovLag_def, Matrix.of_apply]
    let f_fn : ℕ → (Fin 1 → ℤ) := fun n _ ↦ (n : ℤ)
    let f_emb : ℕ ↪ (Fin 1 → ℤ) := ⟨f_fn, fun a b h ↦ Nat.cast_injective (congrFun h 0)⟩
    let S : Finset (Fin 1 → ℤ) := (Finset.range (m + 1)).map f_emb
    have hle_tsum := hsum_entry.sum_le_tsum S fun σ _ ↦ by
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.transpose_apply, finiteEnergyCounterexampleM, Matrix.of_apply]
      split_ifs <;> positivity
    refine le_trans ?_ hle_tsum
    rw [Finset.sum_map]
    have hterm : ∀ n ∈ Finset.range (m + 1),
        (2 * ((m + 1 : ℕ) : ℝ)) ^ (-(3 : ℝ) / 5) * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) ≤
          (finiteEnergyCounterexampleM (f_emb n + emb m) *
            (finiteEnergyCounterexampleM (f_emb n))ᵀ) 0 0 := by
      intro n hn
      rw [Finset.mem_range] at hn
      change (2 * ((m + 1 : ℕ) : ℝ)) ^ (-(3 : ℝ) / 5) * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) ≤
        (finiteEnergyCounterexampleM (f_fn n + emb m) *
          (finiteEnergyCounterexampleM (f_fn n))ᵀ) 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        finiteEnergyCounterexampleM, Matrix.of_apply, f_fn, emb, Pi.add_apply]
      split_ifs with h1 h2
      · simp only [Int.cast_add, Int.cast_natCast]
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
        have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hn)
        have ha : (2 * ((m + 1 : ℕ) : ℝ)) ^ (-(3 : ℝ) / 5) ≤
            ((n : ℝ) + ((m + 1 : ℕ) : ℝ) + 1) ^ (-(3 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        have hb : ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 5) ≤ ((n : ℝ) + 1) ^ (-(3 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        exact mul_le_mul ha hb
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) _)
          (Real.rpow_nonneg (by positivity) _)
      · exfalso; exact h2 (Nat.cast_nonneg n)
      · exfalso; exact h1 (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · exfalso; exact h1 (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    rw [Real.mul_rpow (by norm_num) hm_pos.le, ← mul_assoc, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ _),
      mul_assoc ((2 : ℝ) ^ _ * ((m + 1 : ℕ) : ℝ)), ← Real.rpow_add hm_pos,
      mul_assoc ((2 : ℝ) ^ _), ← Real.rpow_one_add' hm_pos.le
        (by norm_num : (1 : ℝ) + (-(3 : ℝ) / 5 + -(3 : ℝ) / 5) ≠ 0)]
    norm_num
  have hnorm_ge : (2 : ℝ) ^ (-(3 : ℝ) / 5) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 5) ≤
      ‖realCovLag finiteEnergyCounterexampleM (emb m)‖ := by
    have h00 : |realCovLag finiteEnergyCounterexampleM (emb m) 0 0| ≤
        ‖realCovLag finiteEnergyCounterexampleM (emb m)‖ := by
      simpa [Real.norm_eq_abs] using
        Matrix.norm_apply_le_frobenius_norm (realCovLag finiteEnergyCounterexampleM (emb m)) 0 0
    exact hlag_ge.trans ((le_abs_self _).trans h00)
  refine (pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    hnorm_ge 2).trans_eq' ?_
  rw [mul_pow, ← Real.rpow_natCast (((m + 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- The autocovariance sequence `R_k` of `finiteEnergyCounterexampleM` is not square-summable,
refuting the claim in Remark 4 (`consistency.tex`, line 600) that `M ∈ ℓ²` implies `R_k ∈ ℓ²`. -/
theorem not_summable_realCovLag_sq_finiteEnergyCounterexampleM :
    ¬ Summable fun k : Fin 1 → ℤ ↦ ‖realCovLag finiteEnergyCounterexampleM k‖ ^ 2 := by
  intro hsum
  let emb : ℕ → (Fin 1 → ℤ) := fun m _ ↦ ((m + 1 : ℕ) : ℤ)
  have hemb_inj : Function.Injective emb :=
    fun a b h ↦ Nat.succ.inj (Nat.cast_injective (congrFun h 0))
  have hnat : Summable fun m : ℕ ↦ ‖realCovLag finiteEnergyCounterexampleM (emb m)‖ ^ 2 :=
    hsum.comp_injective hemb_inj
  have hdiv : ¬ Summable fun m : ℕ ↦
      ((2 : ℝ) ^ (-(3 : ℝ) / 5)) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 5) := by
    intro hs
    have hs' := hs.mul_left (((2 : ℝ) ^ (-(3 : ℝ) / 5)) ^ 2)⁻¹
    have hpos : ((2 : ℝ) ^ (-(3 : ℝ) / 5)) ^ 2 ≠ 0 := by positivity
    simp only [inv_mul_cancel_left₀ hpos] at hs'
    have hs0 : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 5))⁻¹ := by
      refine hs'.congr fun m ↦ ?_
      have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [show (-(2 : ℝ) / 5) = -((2 : ℝ) / 5) by norm_num, Real.rpow_neg hm]
    have hs1 : Summable fun m : ℕ ↦ (((m : ℝ) ^ ((2 : ℝ) / 5))⁻¹) :=
      (summable_nat_add_iff 1).mp (hs0.congr fun m ↦ by rw [Nat.cast_add, Nat.cast_one])
    exact mt Real.summable_nat_rpow_inv.mp (by norm_num : ¬ (1 : ℝ) < 2 / 5) hs1
  exact hdiv (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    realCovLag_sq_finiteEnergyCounterexampleM_ge hnat)

/-- Disproof of Remark 4's claim (`consistency.tex`, line 600) that `\eqref{eq:rhat_square}` holds
under finite energy `M ∈ ℓ²` (`\eqref{eq:l2sys}`) alone: for `finiteEnergyCounterexampleM`, at lag
`k = 0` and `N = 2K` we have `𝔼‖Rhat_{N,0}‖² - ‖R_0‖² ≳ N^{-2/5} ≫ 1 / N`. -/
theorem not_rhat_square_bound_finiteEnergyCounterexampleM
    {e' : (Fin 1 → ℤ) → Ω → Fin 1 → ℝ} (he : IsStdGaussianWhiteNoiseField P e') :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (k : Fin 1 → ℤ), 0 < lagCount 1 N k →
      ∫ ω, ‖realUnbiasedSampleCov
        (realLinearFieldL2 P finiteEnergyCounterexampleM e') N k ω‖ ^ 2 ∂P ≤
        ‖realCovLag finiteEnergyCounterexampleM k‖ ^ 2 + C / (lagCount 1 N k : ℝ) := by
  rintro ⟨C, hC⟩
  let M := finiteEnergyCounterexampleM
  have hM : IsFiniteEnergy M := isFiniteEnergy_finiteEnergyCounterexampleM
  let y := realLinearFieldL2 P M e'
  have hy4 := realLinearFieldL2_memLp_four (P := P) he M
  let c₀ : ℝ := ((2 : ℝ) ^ (-(3 : ℝ) / 5)) ^ 2
  have hc₀ : 0 < c₀ := by positivity
  have hnorm1 (A : Matrix (Fin 1) (Fin 1) ℝ) : ‖A‖ ^ 2 = (A 0 0) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp [Real.sq_sqrt (sq_nonneg _)]
  have hK_le (K : ℕ) (hK : 1 ≤ K) : (c₀ / 2) * ((2 * K : ℕ) : ℝ) ^ ((3 : ℝ) / 5) ≤ C := by
    let N : ℕ := 2 * K
    have hNk : lagCount 1 N 0 = N := by simp [lagCount_zero]
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hupper := hC N 0 (by omega); rw [hNk] at hupper
    have hint_quad (t₁ t₂ : Fin 1 → ℤ) :
        Integrable (fun ω ↦ y (t₁ + 0) ω 0 * y t₁ ω 0 * y (t₂ + 0) ω 0 * y t₂ ω 0) P :=
      integrable_mul_four (hy4 (t₁ + 0) 0) (hy4 t₁ 0) (hy4 (t₂ + 0) 0) (hy4 t₂ 0)
    have hpt (ω : Ω) : ‖realUnbiasedSampleCov y N 0 ω‖ ^ 2 =
        ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) * ∑ t₁ ∈ xiSet 1 N 0, ∑ t₂ ∈ xiSet 1 N 0,
          y (t₁ + 0) ω 0 * y t₁ ω 0 * y (t₂ + 0) ω 0 * y t₂ ω 0 := by
      rw [hnorm1]; simp only [realUnbiasedSampleCov_apply, hNk, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexact : ∫ ω, ‖realUnbiasedSampleCov y N 0 ω‖ ^ 2 ∂P =
        ‖realCovLag M 0‖ ^ 2 + ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
          ∑ t₁ ∈ xiSet 1 N 0, ∑ t₂ ∈ xiSet 1 N 0, 2 * ‖realCovLag M (t₂ - t₁)‖ ^ 2 := by
      simp_rw [hpt]
      rw [integral_const_mul, integral_finsetSum (xiSet 1 N 0) fun t₁ _ ↦
        integrable_finsetSum (xiSet 1 N 0) fun t₂ _ ↦ hint_quad t₁ t₂]
      simp_rw [integral_finsetSum (xiSet 1 N 0) fun t₂ _ ↦ hint_quad _ t₂]
      dsimp only [y]; simp_rw [integral_quad_realLinearFieldL2 hM he _ _ 0 0 0]
      have h1d (k : Fin 1 → ℤ) :
          realCovLag M k 0 0 * realCovLag M k 0 0 = ‖realCovLag M k‖ ^ 2 := by rw [hnorm1, sq]
      simp only [sub_zero, add_zero]
      simp_rw [h1d, add_assoc, ← two_mul]
      simp only [Finset.sum_add_distrib]
      have hs0 : (∑ _t₁ ∈ xiSet 1 N 0, ∑ _t₂ ∈ xiSet 1 N 0, ‖realCovLag M 0‖ ^ 2) =
          ((N : ℝ) * (N : ℝ)) * ‖realCovLag M 0‖ ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const, ← lagCount_def, hNk, nsmul_eq_mul, nsmul_eq_mul,
          mul_assoc]
      rw [hs0]; field_simp [hNR_pos.ne']
    let embZ : ℤ ↪ (Fin 1 → ℤ) := ⟨fun z _ ↦ z, fun a b h ↦ congrFun h 0⟩
    have hemb_xi {z : ℤ} (hz1 : 1 ≤ z) (hz2 : z ≤ 2 * (K : ℤ)) : embZ z ∈ xiSet 1 N 0 := by
      rw [mem_xiSet]; intro j; rw [Fin.eq_zero j]
      change (if (0 : ℤ) ≤ 0 then (1 : ℤ) else -0 + 1) ≤ z ∧
        z ≤ (if (0 : ℤ) ≤ 0 then ((2 * K : ℕ) : ℤ) - 0 else ((2 * K : ℕ) : ℤ))
      simp only [le_refl, ↓reduceIte, sub_zero]; omega
    let S₁ : Finset (Fin 1 → ℤ) := (Finset.Icc (1 : ℤ) (K : ℤ)).map embZ
    let S₂ : Finset (Fin 1 → ℤ) := (Finset.Icc ((K : ℤ) + 1) (2 * (K : ℤ))).map embZ
    have hS₁ : S₁ ⊆ xiSet 1 N 0 := fun t ht ↦ by
      rcases Finset.mem_map.mp ht with ⟨a, ha, rfl⟩; rcases Finset.mem_Icc.mp ha
      exact hemb_xi (by omega) (by omega)
    have hS₂ : S₂ ⊆ xiSet 1 N 0 := fun t ht ↦ by
      rcases Finset.mem_map.mp ht with ⟨b, hb, rfl⟩; rcases Finset.mem_Icc.mp hb
      exact hemb_xi (by omega) (by omega)
    have hcard₁ : S₁.card = K := by simp [S₁, Int.card_Icc]
    have hcard₂ : S₂.card = K := by simp [S₂, Int.card_Icc]; omega
    have hsub_sum : 2 * (K : ℝ) ^ 2 * (c₀ * (N : ℝ) ^ (-(2 : ℝ) / 5)) ≤
        ∑ t₁ ∈ xiSet 1 N 0, ∑ t₂ ∈ xiSet 1 N 0, 2 * ‖realCovLag M (t₂ - t₁)‖ ^ 2 := by
      have hterm : ∀ t₁ ∈ S₁, ∀ t₂ ∈ S₂,
          2 * (c₀ * (N : ℝ) ^ (-(2 : ℝ) / 5)) ≤ 2 * ‖realCovLag M (t₂ - t₁)‖ ^ 2 := by
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_map.mp ht₁ with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp ht₂ with ⟨b, hb, rfl⟩
        rcases Finset.mem_Icc.mp ha; rcases Finset.mem_Icc.mp hb
        let m : ℕ := (b - a - 1).toNat
        have hdiff : embZ b - embZ a = fun _ ↦ ((m + 1 : ℕ) : ℤ) := by
          ext j; rw [Fin.eq_zero j]; change b - a = ((m + 1 : ℕ) : ℤ); dsimp [m]; omega
        have hmN : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m + 1 ≤ 2 * K by omega)
        have hpow :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmN (by norm_num : -(2 : ℝ) / 5 ≤ 0)
        rw [hdiff]; exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hpow hc₀.le).trans
            (realCovLag_sq_finiteEnergyCounterexampleM_ge m)) zero_le_two
      have h1 : ∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂, 2 * (c₀ * (N : ℝ) ^ (-(2 : ℝ) / 5)) ≤
          ∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂, 2 * ‖realCovLag M (t₂ - t₁)‖ ^ 2 :=
        Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ hterm t₁ ht₁ t₂ ht₂
      have h2 : ∑ t₁ ∈ S₁, ∑ t₂ ∈ S₂, 2 * ‖realCovLag M (t₂ - t₁)‖ ^ 2 ≤
          ∑ t₁ ∈ xiSet 1 N 0, ∑ t₂ ∈ xiSet 1 N 0, 2 * ‖realCovLag M (t₂ - t₁)‖ ^ 2 :=
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hS₂
          fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum_of_subset_of_nonneg hS₁
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      refine (le_trans ?_ h1).trans h2
      simp only [Finset.sum_const, hcard₁, hcard₂, nsmul_eq_mul]; ring_nf; rfl
    have hlow : (c₀ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 5) ≤ C / (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsub_sum (by positivity : 0 ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹)
      have hK_eq : ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) *
          (2 * (K : ℝ) ^ 2 * (c₀ * (N : ℝ) ^ (-(2 : ℝ) / 5))) =
          (c₀ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 5) := by
        have hNK : (N : ℝ) = 2 * (K : ℝ) := by simp [N]
        rw [hNK]; field_simp [show (K : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
      linarith [hexact, hupper, hmul, hK_eq]
    have hmulN := (le_div_iff₀ hNR_pos).mp hlow
    have hexp : (N : ℝ) ^ (-(2 : ℝ) / 5) * (N : ℝ) = (N : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_add_one hNR_pos.ne']; norm_num
    linarith [show (c₀ / 2) * (N : ℝ) ^ ((3 : ℝ) / 5) =
      (c₀ / 2) * (N : ℝ) ^ (-(2 : ℝ) / 5) * (N : ℝ) by rw [← hexp]; ring, hmulN]
  have hdiv : Tendsto (fun K : ℕ ↦ (c₀ / 2) * ((2 * (K + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 5))
      atTop atTop := Tendsto.const_mul_atTop (half_pos hc₀)
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).nsmul_atTop (by decide))))
  obtain ⟨K, hgt⟩ := (hdiv.eventually_gt_atTop C).exists
  linarith [hK_le (K + 1) (Nat.succ_pos K)]

end L2FieldProperties
end
end Papers.arxiv_2208_11980
