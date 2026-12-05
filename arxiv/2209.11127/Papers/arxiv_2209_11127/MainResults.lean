module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Phaseless
   sampling on square-root lattices", arXiv:2209.11127, https://arxiv.org/abs/2209.11127, DOI:
   https://doi.org/10.1007/s10208-024-09640-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11127.SpectrogramAnalyticity
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

/-!
# Rectangular Square-Root Lattice Phaseless Sampling and Gaussian/Hermite Windows

This module formalizes Section 1.2 (`\label{sec:main_results}`, "Main results") and the main
uniqueness proofs of Section 3 (`\label{sec:3}`) of Philipp Grohs and Lukas Liehr, *Phaseless
sampling on square-root lattices* (`arXiv:2209.11127`), establishing:
1. Uniqueness up to a global unimodular phase factor for signals in $L^2(\mathbb{R}^d)$ from STFT
   magnitudes sampled on rectangular square-root lattices $\Lambda = A(\sqrt{\mathbb{Z}})^{2d}$
   with $A = \mathrm{diag}(\tau_1, \dots, \tau_d, \nu_1, \dots, \nu_d)$ and nonzero window
   $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$ under
   $\tau_j < \sqrt{1 / (2 b_j e)}$ and $\nu_j < \sqrt{a_j / (2 \pi^2 e)}$.
2. Phaseless sampling on $\alpha(\sqrt{\mathbb{Z}})^d \times \beta(\sqrt{\mathbb{Z}})^d$ for
   windows $\varphi(x) = p(x) e^{-\gamma \|x\|_2^2}$ formed by multiplying an isotropic Gaussian
   ($\gamma > 0$) by a nonzero entire function $p : \mathbb{C}^d \to \mathbb{C}$ of exponential
   type, realized directly in $L^2(\mathbb{R}^d)$ without auxiliary weight parameters.
3. Phaseless sampling on isotropic square-root lattices $\alpha(\sqrt{\mathbb{Z}})^{2d}$ for
   arbitrary multivariate Hermite windows $\mathfrak{h}_k$ (both unit-norm and nonzero-rescaled)
   under $0 < \alpha < \sqrt{1 / (2 \pi e)}$.
4. Compiling counterexamples refuting both statement discrepancies in Section 1.2 of the paper,
   together with step-size sharpness and positive non-vacuity witnesses.

## Main declarations

- **Rectangular square-root lattice uniqueness**:
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv`.
- **Exponential-type perturbations of Gaussians**:
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEntire`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEntire_def`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEntire_apply`,
  `Papers.«arxiv-2209.11127».memAnisotropicEntire_expTypeMulGaussianEntire`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEntire_eq_zero_iff`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEntire_ne_zero_iff`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEuclideanLp`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEuclideanLp_def`,
  `Papers.«arxiv-2209.11127».coeFn_expTypeMulGaussianEuclideanLp`,
  `Papers.«arxiv-2209.11127».expTypeMulGaussianEuclideanLp_eq_zero_iff`,
  `Papers.«arxiv-2209.11127».norm_stft_eqOn_expTypeMulGaussian_iff_lpPhaseEquiv`.
- **Multivariate Hermite basis windows** (in `Papers.«arxiv-2209.11127»`):
  `twoPiHermitePiEntire`, `twoPiHermitePiEntire_def`, `twoPiHermitePiEntire_apply`,
  `memAnisotropicEntire_twoPiHermitePiEntire`, `realRestriction_twoPiHermitePiEntire`,
  `twoPiHermitePiEntire_ne_zero`, `twoPiHermiteEuclideanLp`, `twoPiHermiteEuclideanLp_def`,
  `coeFn_twoPiHermiteEuclideanLp`, `norm_twoPiHermiteEuclideanLp`,
  `twoPiHermiteEuclideanLp_ne_zero`,
  `norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_smul_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv`.
- **Errata counterexamples and sharpness witnesses**:
  `Papers.«arxiv-2209.11127».exists_ne_norm_stft_twoPiHermite_eqOn_and_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».exists_memAnisotropicEntire_swapped_not_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».exists_twoPiHermite_zero_step_two_not_lpPhaseEquiv`,
  `Papers.«arxiv-2209.11127».exists_isExponentialType_zero_not_lpPhaseEquiv`.

## Source correspondence

In `main.tex` (Section 1.2, `\label{sec:main_results}`, lines
208–255, and Section 3, `\label{sec:3}`, lines 674–711):
- `\label{thm:main_result}` (lines 208–218, proof lines 676–690):
  `norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv`.
- `\label{cor:polynomial_times_gauss}` (lines 222–236, proof lines 694–708):
  `expTypeMulGaussianEntire`, `memAnisotropicEntire_expTypeMulGaussianEntire`,
  `expTypeMulGaussianEuclideanLp`, `coeFn_expTypeMulGaussianEuclideanLp`,
  `norm_stft_eqOn_expTypeMulGaussian_iff_lpPhaseEquiv`.
- `\label{cor:hermite}` (lines 238–254, proof line 710):
  `twoPiHermitePiEntire`, `memAnisotropicEntire_twoPiHermitePiEntire`,
  `realRestriction_twoPiHermitePiEntire`, `twoPiHermiteEuclideanLp`,
  `norm_twoPiHermiteEuclideanLp`,
  `norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv`,
  `norm_stft_eqOn_smul_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv`.

## Formalization notes

1. **Subscript/superscript swap in `\label{thm:main_result}` (`main.tex` lines 209, 220)**:
   Line 209 states $0 \neq \varphi \in \mathcal{O}^a_b(\mathbb{C}^d)$ (`MemAnisotropicEntire b a φ`)
   alongside $\tau_j < \sqrt{1 / (2 b_j e)}$ and $\nu_j < \sqrt{a_j / (2 \pi^2 e)}$, swapping the
   real-decay subscript and imaginary-growth superscript relative to the space definition
   $\mathcal{O}_a^b(\mathbb{C}^d)$ (line 204), `\label{cor}` (line 572),
   `\label{lma:stft_inclusion}` (line 622), and the proof in lines 676–690. The literal statement
   with $\mathcal{O}^a_b$ is false: `exists_memAnisotropicEntire_swapped_not_lpPhaseEquiv`
   constructs at $d = 1$ positive weights $a_1 = 16 \pi^2 e$, $b_1 = 1 / (16 e)$, the Gaussian
   window $\varphi(z) = e^{-\pi z^2} \in \mathcal{O}_b^a(\mathbb{C})$, step sizes
   $\tau_1 = \nu_1 = 2 < \sqrt{8}$, and signals $f, h \in L^2(\mathbb{R})$ with equal STFT
   magnitudes on $2\sqrt{\mathbb{Z}} \times 2\sqrt{\mathbb{Z}}$ that do not differ by a global
   phase. We repair `\label{thm:main_result}` to $\varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$
   (`MemAnisotropicEntire a b φ`).
2. **Omitted `p ≠ 0` hypothesis in `\label{cor:polynomial_times_gauss}` (`main.tex` line 223)**:
   Line 223 allows an arbitrary entire function $p : \mathbb{C}^d \to \mathbb{C}$ of exponential
   type without excluding $p = 0$. Because $p = 0$ is of exponential type and yields $\varphi = 0$,
   all STFT magnitudes vanish identically; this is refuted in Lean by
   `Papers.«arxiv-2209.11127».exists_isExponentialType_zero_not_lpPhaseEquiv`. We repair
   `\label{cor:polynomial_times_gauss}` by adding `hp_ne : p ≠ 0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2209_11127

/-! ### 1. Rectangular Square-Root Lattice Phaseless Sampling -/

section RectangularUniqueness

/-- **Multidimensional rectangular square-root lattice phaseless sampling**: let
`a, b : Fin d → ℝ` be coordinatewise positive, let
$0 \neq \varphi \in \mathcal{O}_a^b(\mathbb{C}^d)$, and let `τ, ν : Fin d → ℝ` satisfy
$0 < \tau_j < \sqrt{1 / (2 b_j e)}$ and $0 < \nu_j < \sqrt{a_j / (2 \pi^2 e)}$ for every `j`.
Then two signals $f, h \in L^2(\mathbb{R}^d)$ have equal STFT magnitudes on
`phaseRectSquareRootLattice τ ν` if and only if they differ by a global unimodular phase factor. -/
theorem norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv {d : ℕ}
    {a b τ ν : Fin d → ℝ} {φ : (Fin d → ℂ) → ℂ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hφ : MemAnisotropicEntire a b φ) (hφ_ne : φ ≠ 0)
    (hτ : ∀ j, 0 < τ j) (hν : ∀ j, 0 < ν j)
    (hτ_lt : ∀ j, τ j < Real.sqrt (1 / (2 * b j * Real.exp 1)))
    (hν_lt : ∀ j, ν j < Real.sqrt (a j / (2 * Real.pi ^ 2 * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ p ∈ phaseRectSquareRootLattice τ ν,
      ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
          f (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖ =
        ‖Gabor.Euclidean.stft
          (anisotropicEntireToEuclideanLp ha ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
          h (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖) ↔
      Gabor.LpPhaseEquiv f h := by
  refine ⟨fun hlat ↦ ?_, fun hph p _ ↦
    (norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire ha hφ hφ_ne f h).mpr hph _ _⟩
  let c₁ : Fin d → ℝ := fun j ↦ 2 * b j
  let c₂ : Fin d → ℝ := fun j ↦ 2 * Real.pi ^ 2 / a j
  have hc₁ (j : Fin d) : 0 < c₁ j := mul_pos two_pos (hb j)
  have hc₂ (j : Fin d) : 0 < c₂ j := div_pos (by positivity) (ha j)
  have hν_lt' (j : Fin d) : ν j < Real.sqrt (1 / (c₂ j * Real.exp 1)) := by
    have heq : 1 / (c₂ j * Real.exp 1) = a j / (2 * Real.pi ^ 2 * Real.exp 1) := by
      dsimp [c₂]; field_simp [(ha j).ne', Real.pi_ne_zero, (Real.exp_pos 1).ne']
    rw [heq]; exact hν_lt j
  have hspec_eq : spectrogramEntire φ f = spectrogramEntire φ h :=
    eq_of_memQuadraticEntire_phaseDiagVec_of_eqOn_phaseRectSquareRootLattice hc₁ hc₂ hτ hν
      hτ_lt hν_lt' (memQuadraticEntire_spectrogramEntire ha hb hφ f)
      (memQuadraticEntire_spectrogramEntire ha hb hφ h) fun p hp ↦ by
        rw [realRestriction_spectrogramEntire ha hφ f p.1 p.2,
          realRestriction_spectrogramEntire ha hφ h p.1 p.2, hlat p hp]
  refine (norm_stft_eq_iff_lpPhaseEquiv_of_memAnisotropicEntire ha hφ hφ_ne f h).mp fun x ω ↦ ?_
  have hpt := congrFun hspec_eq (realToComplex (phaseSpaceLinearEquiv d (x.ofLp, ω.ofLp)))
  have hr1 : spectrogramEntire φ f (realToComplex (phaseSpaceLinearEquiv d (x.ofLp, ω.ofLp))) =
      realRestriction (spectrogramEntire φ f) (phaseSpaceLinearEquiv d (x.ofLp, ω.ofLp)) := by
    rw [realRestriction_apply, realToComplex_def]
  have hr2 : spectrogramEntire φ h (realToComplex (phaseSpaceLinearEquiv d (x.ofLp, ω.ofLp))) =
      realRestriction (spectrogramEntire φ h) (phaseSpaceLinearEquiv d (x.ofLp, ω.ofLp)) := by
    rw [realRestriction_apply, realToComplex_def]
  rw [hr1, hr2, realRestriction_spectrogramEntire ha hφ f x.ofLp ω.ofLp,
    realRestriction_spectrogramEntire ha hφ h x.ofLp ω.ofLp,
    WithLp.toLp_ofLp, WithLp.toLp_ofLp] at hpt
  have hsq : ‖Gabor.Euclidean.stft _ f x ω‖ ^ 2 = ‖Gabor.Euclidean.stft _ h x ω‖ ^ 2 :=
    Complex.ofReal_injective hpt
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end RectangularUniqueness

/-! ### 2. Exponential-Type Perturbations of Isotropic Gaussians -/

section ExponentialTypeGaussian

/-- Entire window function $\varphi(z) = p(z) \exp\bigl(-\gamma \sum_j z_j^2\bigr)$ formed by
multiplying a function `p : (Fin d → ℂ) → ℂ` by an isotropic Gaussian of width parameter `γ`. -/
def expTypeMulGaussianEntire {d : ℕ} (γ : ℝ) (p : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  p z * anisotropicGaussian (fun _ ↦ γ) z

/-- Definitional formula for `expTypeMulGaussianEntire`. -/
theorem expTypeMulGaussianEntire_def {d : ℕ} (γ : ℝ) (p : (Fin d → ℂ) → ℂ) :
    expTypeMulGaussianEntire γ p = fun z ↦ p z * anisotropicGaussian (fun _ ↦ γ) z := rfl

@[simp, grind =]
theorem expTypeMulGaussianEntire_apply {d : ℕ} (γ : ℝ) (p : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    expTypeMulGaussianEntire γ p z = p z * anisotropicGaussian (fun _ ↦ γ) z := rfl

/-- Perturbation membership: if `p` is an entire function of exponential type on $\mathbb{C}^d$
and `0 < ε`, then `expTypeMulGaussianEntire γ p` belongs to
`MemAnisotropicEntire (fun _ ↦ γ - ε) (fun _ ↦ γ + ε)`. -/
theorem memAnisotropicEntire_expTypeMulGaussianEntire {d : ℕ} {γ ε : ℝ} {p : (Fin d → ℂ) → ℂ}
    (hε : 0 < ε) (hp : Complex.IsExponentialType p) :
    MemAnisotropicEntire (fun _ ↦ γ - ε) (fun _ ↦ γ + ε) (expTypeMulGaussianEntire γ p) := by
  have heq : expTypeMulGaussianEntire γ p = p * anisotropicGaussian (fun _ ↦ γ) := rfl
  rw [heq]
  simpa only [Pi.sub_def, Pi.add_def] using
    (memAnisotropicEntire_anisotropicGaussian (fun _ : Fin d ↦ γ)).mul_of_isExponentialType
      (ε := fun _ ↦ ε) (fun _ ↦ hε) hp

@[simp, grind =]
theorem expTypeMulGaussianEntire_eq_zero_iff {d : ℕ} (γ : ℝ) (p : (Fin d → ℂ) → ℂ) :
    expTypeMulGaussianEntire γ p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ funext fun z ↦ ?_, fun hp ↦ by ext z; simp [hp]⟩
  exact (mul_eq_zero.mp (congrFun h z)).resolve_right (anisotropicGaussian_apply_ne_zero _ z)

/-- Non-vanishing equivalence `expTypeMulGaussianEntire γ p ≠ 0 ↔ p ≠ 0`. -/
@[grind =]
theorem expTypeMulGaussianEntire_ne_zero_iff {d : ℕ} (γ : ℝ) (p : (Fin d → ℂ) → ℂ) :
    expTypeMulGaussianEntire γ p ≠ 0 ↔ p ≠ 0 :=
  not_congr (expTypeMulGaussianEntire_eq_zero_iff γ p)

/-- Canonical $L^2(\mathbb{R}^d)$ window $\varphi(x) = p(x) e^{-\gamma \|x\|_2^2}$ associated to a
positive Gaussian width `0 < γ` and an entire function `p` of exponential type on $\mathbb{C}^d$. -/
def expTypeMulGaussianEuclideanLp {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {p : (Fin d → ℂ) → ℂ}
    (hp : Complex.IsExponentialType p) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  anisotropicEntireToEuclideanLp (fun _ : Fin d ↦ sub_pos.mpr (half_lt_self hγ))
    ⟨expTypeMulGaussianEntire γ p,
      mem_anisotropicEntireSubmodule.mpr
        (memAnisotropicEntire_expTypeMulGaussianEntire (half_pos hγ) hp)⟩

/-- Definitional formula for `expTypeMulGaussianEuclideanLp`. -/
theorem expTypeMulGaussianEuclideanLp_def {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {p : (Fin d → ℂ) → ℂ}
    (hp : Complex.IsExponentialType p) :
    expTypeMulGaussianEuclideanLp hγ hp =
      anisotropicEntireToEuclideanLp (fun _ : Fin d ↦ sub_pos.mpr (half_lt_self hγ))
        ⟨expTypeMulGaussianEntire γ p,
          mem_anisotropicEntireSubmodule.mpr
            (memAnisotropicEntire_expTypeMulGaussianEntire (half_pos hγ) hp)⟩ := rfl

/-- Almost-everywhere evaluation of `expTypeMulGaussianEuclideanLp hγ hp` on
`EuclideanSpace ℝ (Fin d)` as $x \mapsto p(x) \exp\bigl(-\gamma \sum_j x_j^2\bigr)$. -/
theorem coeFn_expTypeMulGaussianEuclideanLp {d : ℕ} {γ : ℝ} (hγ : 0 < γ) {p : (Fin d → ℂ) → ℂ}
    (hp : Complex.IsExponentialType p) :
    ⇑(expTypeMulGaussianEuclideanLp hγ hp) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        p (realToComplex x.ofLp) * Complex.exp (-(γ : ℂ) * ∑ j, (x.ofLp j : ℂ) ^ 2) := by
  rw [expTypeMulGaussianEuclideanLp_def]
  filter_upwards [coeFn_anisotropicEntireToEuclideanLp
    (fun _ : Fin d ↦ sub_pos.mpr (half_lt_self hγ))
    ⟨expTypeMulGaussianEntire γ p, mem_anisotropicEntireSubmodule.mpr
      (memAnisotropicEntire_expTypeMulGaussianEntire (half_pos hγ) hp)⟩] with x hx
  rw [hx, realRestriction_apply, ← realToComplex_def, expTypeMulGaussianEntire_apply,
    anisotropicGaussian_apply, ← Finset.mul_sum]
  simp only [realToComplex_apply, neg_mul]

@[simp, grind =]
theorem expTypeMulGaussianEuclideanLp_eq_zero_iff {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {p : (Fin d → ℂ) → ℂ} (hp : Complex.IsExponentialType p) :
    expTypeMulGaussianEuclideanLp hγ hp = 0 ↔ p = 0 := by
  rw [expTypeMulGaussianEuclideanLp_def, anisotropicEntireToEuclideanLp_eq_zero_iff,
    expTypeMulGaussianEntire_eq_zero_iff]

/-- **Phaseless sampling for exponential-type perturbations of Gaussians**: let `0 < γ`, let
`p : (Fin d → ℂ) → ℂ` be a nonzero entire function of exponential type, and let
$0 < \alpha < \sqrt{1 / (2 \gamma e)}$ and $0 < \beta < \sqrt{\gamma / (2 \pi^2 e)}$. Then two
signals $f, h \in L^2(\mathbb{R}^d)$ have equal STFT magnitudes with window
`expTypeMulGaussianEuclideanLp hγ hp` on `phaseRectSquareRootLattice (fun _ ↦ α) (fun _ ↦ β)` if
and only if they differ by a global unimodular phase factor. -/
theorem norm_stft_eqOn_expTypeMulGaussian_iff_lpPhaseEquiv {d : ℕ} {γ α β : ℝ}
    {p : (Fin d → ℂ) → ℂ} (hγ : 0 < γ)
    (hp : Complex.IsExponentialType p) (hp_ne : p ≠ 0)
    (hα : 0 < α) (hβ : 0 < β)
    (hα_lt : α < Real.sqrt (1 / (2 * γ * Real.exp 1)))
    (hβ_lt : β < Real.sqrt (γ / (2 * Real.pi ^ 2 * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ q ∈ phaseRectSquareRootLattice (fun _ : Fin d ↦ α) (fun _ ↦ β),
      ‖Gabor.Euclidean.stft (expTypeMulGaussianEuclideanLp hγ hp)
          f (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
        ‖Gabor.Euclidean.stft (expTypeMulGaussianEuclideanLp hγ hp)
          h (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hα_sq : 2 * γ * Real.exp 1 * α ^ 2 < 1 := by
    have h1 : α ^ 2 < (Real.sqrt (1 / (2 * γ * Real.exp 1))) ^ 2 :=
      pow_lt_pow_left₀ hα_lt hα.le (by decide)
    rw [Real.sq_sqrt (by positivity)] at h1
    exact (lt_div_iff₀' (by positivity)).mp h1
  have hβ_sq : 2 * Real.pi ^ 2 * Real.exp 1 * β ^ 2 < γ := by
    have h1 : β ^ 2 < (Real.sqrt (γ / (2 * Real.pi ^ 2 * Real.exp 1))) ^ 2 :=
      pow_lt_pow_left₀ hβ_lt hβ.le (by decide)
    rw [Real.sq_sqrt (by positivity)] at h1
    exact (lt_div_iff₀' (by positivity)).mp h1
  let δ₁ : ℝ := (1 / (2 * Real.exp 1 * α ^ 2) - γ) / 2
  let δ₂ : ℝ := (γ - 2 * Real.pi ^ 2 * Real.exp 1 * β ^ 2) / 2
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]
    have : γ < 1 / (2 * Real.exp 1 * α ^ 2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith
  let ε : ℝ := min (γ / 2) (min δ₁ δ₂)
  have hε_pos : 0 < ε := lt_min (half_pos hγ) (lt_min hδ₁ hδ₂)
  have hε_le_half : ε ≤ γ / 2 := min_le_left _ _
  have hε_le_δ₁ : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_δ₂ : ε ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have ha' : 0 < γ - ε := by linarith
  have hb' : 0 < γ + ε := by linarith
  have hmemε := memAnisotropicEntire_expTypeMulGaussianEntire (γ := γ) hε_pos hp
  have hφLp_eq : expTypeMulGaussianEuclideanLp hγ hp =
      anisotropicEntireToEuclideanLp (fun _ : Fin d ↦ ha')
        ⟨expTypeMulGaussianEntire γ p, mem_anisotropicEntireSubmodule.mpr hmemε⟩ :=
    anisotropicEntireToEuclideanLp_congr _ _ rfl
  rw [hφLp_eq]
  refine norm_stft_eqOn_phaseRectSquareRootLattice_iff_lpPhaseEquiv
    (fun _ ↦ ha') (fun _ ↦ hb') hmemε
    ((expTypeMulGaussianEntire_ne_zero_iff γ p).mpr hp_ne)
    (fun _ ↦ hα) (fun _ ↦ hβ) (fun _ ↦ ?_) (fun _ ↦ ?_) f h
  · rw [Real.lt_sqrt hα.le, lt_div_iff₀' (by positivity)]
    have hlt : γ + ε < 1 / (2 * Real.exp 1 * α ^ 2) := by dsimp [δ₁] at hε_le_δ₁; linarith
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1 * α ^ 2)).mp hlt
    linarith
  · rw [Real.lt_sqrt hβ.le, lt_div_iff₀' (by positivity)]
    dsimp [δ₂] at hε_le_δ₂; linarith

end ExponentialTypeGaussian

/-! ### 3. Multivariate Hermite Basis Windows on Isotropic Square-Root Lattices -/

section HermiteWindows

/-- Holomorphic tensor-product lifting of the $2\pi$-normalized multivariate Hermite function
$\mathfrak{h}_k(z) = \prod_{j=1}^d H_{k_j}(2\sqrt{\pi}\, z_j) e^{-\pi z_j^2} / \sqrt{c_{k_j}}$ on
$\mathbb{C}^d$. -/
def twoPiHermitePiEntire {d : ℕ} (k : Fin d → ℕ) (z : Fin d → ℂ) : ℂ :=
  expTypeMulGaussianEntire Real.pi
    (fun w ↦ ∏ j, (((Real.sqrt (TauCeti.twoPiHermiteNormalization (k j)))⁻¹ : ℝ) : ℂ) *
      Polynomial.aeval (w j) (TauCeti.twoPiHermiteDilated (k j))) z

/-- Definitional formula for `twoPiHermitePiEntire`. -/
theorem twoPiHermitePiEntire_def {d : ℕ} (k : Fin d → ℕ) :
    twoPiHermitePiEntire k = expTypeMulGaussianEntire Real.pi
      (fun w ↦ ∏ j, (((Real.sqrt (TauCeti.twoPiHermiteNormalization (k j)))⁻¹ : ℝ) : ℂ) *
        Polynomial.aeval (w j) (TauCeti.twoPiHermiteDilated (k j))) := rfl

@[simp, grind =]
theorem twoPiHermitePiEntire_apply {d : ℕ} (k : Fin d → ℕ) (z : Fin d → ℂ) :
    twoPiHermitePiEntire k z =
      (∏ j, (((Real.sqrt (TauCeti.twoPiHermiteNormalization (k j)))⁻¹ : ℝ) : ℂ) *
        Polynomial.aeval (z j) (TauCeti.twoPiHermiteDilated (k j))) *
      anisotropicGaussian (fun _ ↦ Real.pi) z := rfl

private lemma isExponentialType_twoPiHermitePoly {d : ℕ} (k : Fin d → ℕ) :
    Complex.IsExponentialType (fun w : Fin d → ℂ ↦
      ∏ j, (((Real.sqrt (TauCeti.twoPiHermiteNormalization (k j)))⁻¹ : ℝ) : ℂ) *
        Polynomial.aeval (w j) (TauCeti.twoPiHermiteDilated (k j))) := by
  let factor : Fin d → (Fin d → ℂ) → ℂ := fun j w ↦
    (((Real.sqrt (TauCeti.twoPiHermiteNormalization (k j)))⁻¹ : ℝ) : ℂ) *
      Polynomial.aeval (w j) (TauCeti.twoPiHermiteDilated (k j))
  have hmem : (∏ j : Fin d, factor j) ∈ exponentialTypeSubalgebra d :=
    (exponentialTypeSubalgebra d).prod_mem fun j _ ↦
      (exponentialTypeSubalgebra d).mul_mem
        (mem_exponentialTypeSubalgebra.mpr (isExponentialType_const _))
        (mem_exponentialTypeSubalgebra.mpr
          (isExponentialType_aeval_polynomial (TauCeti.twoPiHermiteDilated (k j))
            (isExponentialType_coord j)))
  have hfun : (fun w : Fin d → ℂ ↦ ∏ j, factor j w) = ∏ j : Fin d, factor j := by
    ext w; simp [Finset.prod_apply]
  rw [hfun]
  exact mem_exponentialTypeSubalgebra.mp hmem

/-- Membership of `twoPiHermitePiEntire k` in
`MemAnisotropicEntire (fun _ ↦ Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)`. -/
theorem memAnisotropicEntire_twoPiHermitePiEntire {d : ℕ} (k : Fin d → ℕ) :
    MemAnisotropicEntire (fun _ ↦ Real.pi / 2) (fun _ ↦ 3 * Real.pi / 2)
      (twoPiHermitePiEntire k) := by
  rw [twoPiHermitePiEntire_def]
  exact (memAnisotropicEntire_expTypeMulGaussianEntire (γ := Real.pi)
    (half_pos Real.pi_pos) (isExponentialType_twoPiHermitePoly k)).mono
    (fun _ ↦ by linarith) (fun _ ↦ by linarith)

/-- On $\mathbb{R}^d$, `realRestriction (twoPiHermitePiEntire k)` coincides pointwise with the
tensor product of `TauCeti.twoPiHermiteFunction (k j)`. -/
theorem realRestriction_twoPiHermitePiEntire {d : ℕ} (k : Fin d → ℕ) (x : Fin d → ℝ) :
    realRestriction (twoPiHermitePiEntire k) x =
      ∏ j, ((TauCeti.twoPiHermiteFunction (k j) (x j) : ℝ) : ℂ) := by
  rw [realRestriction_apply, twoPiHermitePiEntire_apply, anisotropicGaussian_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [TauCeti.twoPiHermiteFunction_eq_eval_mul_exp]
  have haeval : Polynomial.aeval (x j : ℂ) (TauCeti.twoPiHermiteDilated (k j)) =
      (((TauCeti.twoPiHermiteDilated (k j)).eval (x j) : ℝ) : ℂ) :=
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (x j) (TauCeti.twoPiHermiteDilated (k j))
  have hexp : Complex.exp (-(Real.pi : ℂ) * (x j : ℂ) ^ 2) =
      ((Real.exp (-(Real.pi * x j ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [haeval, hexp]; push_cast; ring

private lemma integral_prod_twoPiHermiteFunction_sq {d : ℕ} (k : Fin d → ℕ) :
    (∫ x : Fin d → ℝ, ∏ j, (TauCeti.twoPiHermiteFunction (k j) (x j)) ^ 2) = 1 := by
  let sqHerm : Fin d → ℝ → ℝ := fun j t ↦ (TauCeti.twoPiHermiteFunction (k j) t) ^ 2
  change (∫ x : Fin d → ℝ, ∏ j, sqHerm j (x j)) = 1
  rw [integral_fintype_prod_volume_eq_prod (f := sqHerm)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simpa [sqHerm, sq] using
    TauCeti.integral_twoPiHermiteFunction_mul_twoPiHermiteFunction (k j) (k j)

/-- Every `twoPiHermitePiEntire k` is nonzero on $\mathbb{C}^d$. -/
theorem twoPiHermitePiEntire_ne_zero {d : ℕ} (k : Fin d → ℕ) :
    twoPiHermitePiEntire k ≠ 0 := by
  intro h0
  have hint := integral_prod_twoPiHermiteFunction_sq k
  have hzero_pt (x : Fin d → ℝ) : (∏ j, (TauCeti.twoPiHermiteFunction (k j) (x j)) ^ 2) = 0 := by
    have hc := realRestriction_twoPiHermitePiEntire k x
    rw [h0, realRestriction_zero, Pi.zero_apply, ← Complex.ofReal_prod] at hc
    have hr : (∏ j, TauCeti.twoPiHermiteFunction (k j) (x j)) = 0 :=
      Complex.ofReal_eq_zero.mp hc.symm
    rw [Finset.prod_pow, hr, zero_pow two_ne_zero]
  simp_rw [hzero_pt, integral_zero] at hint
  exact zero_ne_one hint

/-- The $2\pi$-normalized multivariate Hermite function $\mathfrak{h}_k$ realized in
$L^2(\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d), \mathbb{C})$. -/
def twoPiHermiteEuclideanLp {d : ℕ} (k : Fin d → ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  anisotropicEntireToEuclideanLp (fun _ : Fin d ↦ half_pos Real.pi_pos)
    ⟨twoPiHermitePiEntire k,
      mem_anisotropicEntireSubmodule.mpr (memAnisotropicEntire_twoPiHermitePiEntire k)⟩

/-- Definitional formula for `twoPiHermiteEuclideanLp`. -/
theorem twoPiHermiteEuclideanLp_def {d : ℕ} (k : Fin d → ℕ) :
    twoPiHermiteEuclideanLp k =
      anisotropicEntireToEuclideanLp (fun _ : Fin d ↦ half_pos Real.pi_pos)
        ⟨twoPiHermitePiEntire k,
          mem_anisotropicEntireSubmodule.mpr (memAnisotropicEntire_twoPiHermitePiEntire k)⟩ := rfl

/-- Almost-everywhere evaluation of `twoPiHermiteEuclideanLp k` as the product of
`TauCeti.twoPiHermiteFunction (k j) (x.ofLp j)`. -/
theorem coeFn_twoPiHermiteEuclideanLp {d : ℕ} (k : Fin d → ℕ) :
    ⇑(twoPiHermiteEuclideanLp k) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ j, ((TauCeti.twoPiHermiteFunction (k j) (x.ofLp j) : ℝ) : ℂ) := by
  rw [twoPiHermiteEuclideanLp_def]
  filter_upwards [coeFn_anisotropicEntireToEuclideanLp
    (fun _ : Fin d ↦ half_pos Real.pi_pos)
    ⟨twoPiHermitePiEntire k,
      mem_anisotropicEntireSubmodule.mpr (memAnisotropicEntire_twoPiHermitePiEntire k)⟩] with x hx
  rw [hx, realRestriction_twoPiHermitePiEntire]

/-- Unit $L^2(\mathbb{R}^d)$ norm of `twoPiHermiteEuclideanLp k`. -/
@[simp, grind =]
theorem norm_twoPiHermiteEuclideanLp {d : ℕ} (k : Fin d → ℕ) :
    ‖twoPiHermiteEuclideanLp k‖ = 1 := by
  have hsq : ‖twoPiHermiteEuclideanLp k‖ ^ 2 = 1 ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℂ) (twoPiHermiteEuclideanLp k) (twoPiHermiteEuclideanLp k)
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪(twoPiHermiteEuclideanLp k : EuclideanSpace ℝ (Fin d) → ℂ) x,
          (twoPiHermiteEuclideanLp k : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin d) ↦
          (((∏ j, (TauCeti.twoPiHermiteFunction (k j) (x.ofLp j)) ^ 2) : ℝ) : ℂ) := by
      filter_upwards [coeFn_twoPiHermiteEuclideanLp k] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_prod, Complex.norm_real,
        Real.norm_eq_abs]
      have hsq_real : |∏ i, TauCeti.twoPiHermiteFunction (k i) (x.ofLp i)| ^ 2 =
          ∏ j, TauCeti.twoPiHermiteFunction (k j) (x.ofLp j) ^ 2 := by
        rw [sq_abs, Finset.prod_pow]
      rw [← RCLike.ofReal_pow]
      exact congrArg Complex.ofReal hsq_real
    have hint_ofReal : (∫ x : EuclideanSpace ℝ (Fin d),
        (((∏ j, (TauCeti.twoPiHermiteFunction (k j) (x.ofLp j)) ^ 2) : ℝ) : ℂ)) =
        (((∫ x : EuclideanSpace ℝ (Fin d),
          ∏ j, (TauCeti.twoPiHermiteFunction (k j) (x.ofLp j)) ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_congr_ae hae, hint_ofReal] at hinner
    have hmp := (PiLp.volume_preserving_ofLp (ι := Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun y : Fin d → ℝ ↦ ∏ j, (TauCeti.twoPiHermiteFunction (k j) (y j)) ^ 2)
    have hint : (∫ x : EuclideanSpace ℝ (Fin d),
        ∏ j, (TauCeti.twoPiHermiteFunction (k j) (x.ofLp j)) ^ 2) = 1 :=
      hmp.trans (integral_prod_twoPiHermiteFunction_sq k)
    have hcast : ((‖twoPiHermiteEuclideanLp k‖ ^ 2 : ℝ) : ℂ) = ((1 ^ 2 : ℝ) : ℂ) := by
      simpa [hint] using hinner
    exact Complex.ofReal_injective hcast
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every `twoPiHermiteEuclideanLp k` is nonzero in $L^2(\mathbb{R}^d)$. -/
theorem twoPiHermiteEuclideanLp_ne_zero {d : ℕ} (k : Fin d → ℕ) :
    twoPiHermiteEuclideanLp k ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_twoPiHermiteEuclideanLp]; exact one_ne_zero)

/-- **Multivariate Hermite window phaseless sampling on isotropic square-root lattices**: for every
multi-index `k : Fin d → ℕ` and step scale $0 < \alpha < \sqrt{1 / (2 \pi e)}$, two signals
$f, h \in L^2(\mathbb{R}^d)$ have equal STFT magnitudes with window `twoPiHermiteEuclideanLp k` on
`phaseIsoSquareRootLattice d α` if and only if they differ by a global unimodular phase factor. -/
theorem norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv {d : ℕ}
    (k : Fin d → ℕ) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ p ∈ phaseIsoSquareRootLattice d α,
      ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp k) f (WithLp.toLp 2 p.1)
          (WithLp.toLp 2 p.2)‖ =
        ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp k) h (WithLp.toLp 2 p.1)
          (WithLp.toLp 2 p.2)‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hβ_lt : α < Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * Real.exp 1)) := by
    have heq : Real.pi / (2 * Real.pi ^ 2 * Real.exp 1) = 1 / (2 * Real.pi * Real.exp 1) := by
      field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
    rwa [heq]
  have hpoly_ne : (fun w : Fin d → ℂ ↦
      ∏ j, (((Real.sqrt (TauCeti.twoPiHermiteNormalization (k j)))⁻¹ : ℝ) : ℂ) *
        Polynomial.aeval (w j) (TauCeti.twoPiHermiteDilated (k j))) ≠ 0 := by
    rw [← expTypeMulGaussianEntire_ne_zero_iff Real.pi, ← twoPiHermitePiEntire_def]
    exact twoPiHermitePiEntire_ne_zero k
  have hlp_eq : twoPiHermiteEuclideanLp k =
      expTypeMulGaussianEuclideanLp Real.pi_pos (isExponentialType_twoPiHermitePoly k) :=
    anisotropicEntireToEuclideanLp_congr _ _ rfl
  rw [hlp_eq, phaseIsoSquareRootLattice_def]
  exact norm_stft_eqOn_expTypeMulGaussian_iff_lpPhaseEquiv Real.pi_pos
    (isExponentialType_twoPiHermitePoly k) hpoly_ne hα hα hα_lt hβ_lt f h

/-- **Scalar-rescaled Hermite window phaseless sampling on isotropic square-root lattices**: for
every multi-index `k : Fin d → ℕ`, nonzero scalar `c : ℂ`, and step scale
$0 < \alpha < \sqrt{1 / (2 \pi e)}$, STFT magnitudes with window `c • twoPiHermiteEuclideanLp k`
on `phaseIsoSquareRootLattice d α` agree if and only if `Gabor.LpPhaseEquiv f h` holds (covering
both unit-norm and unnormalized Hermite prefactors simultaneously). -/
theorem norm_stft_eqOn_smul_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv {d : ℕ}
    (k : Fin d → ℕ) {c : ℂ} (hc : c ≠ 0) {α : ℝ} (hα : 0 < α)
    (hα_lt : α < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)))
    (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∀ p ∈ phaseIsoSquareRootLattice d α,
      ‖Gabor.Euclidean.stft (c • twoPiHermiteEuclideanLp k) f (WithLp.toLp 2 p.1)
          (WithLp.toLp 2 p.2)‖ =
        ‖Gabor.Euclidean.stft (c • twoPiHermiteEuclideanLp k) h (WithLp.toLp 2 p.1)
          (WithLp.toLp 2 p.2)‖) ↔
      Gabor.LpPhaseEquiv f h := by
  have hscale (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (x ω : EuclideanSpace ℝ (Fin d)) :
      ‖Gabor.Euclidean.stft (c • twoPiHermiteEuclideanLp k) g x ω‖ =
        ‖c‖ * ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp k) g x ω‖ := by
    rw [Gabor.Euclidean.stft_smul_left, norm_mul, norm_star]
  simp_rw [hscale, mul_right_inj' (norm_ne_zero_iff.mpr hc)]
  exact norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv k hα hα_lt f h

end HermiteWindows

/-! ### 4. Errata Counterexamples and Sharpness Witnesses -/

section Witnesses

/-- **Positive non-vacuity witness for isotropic square-root lattice sampling**: for every
dimension `d : ℕ` and multi-index `k : Fin d → ℕ`, there exist an admissible step scale
$0 < \alpha < \sqrt{1 / (2 \pi e)}$ and distinct signals $f \neq h$ in $L^2(\mathbb{R}^d)$ whose
STFT magnitudes with window `twoPiHermiteEuclideanLp k` agree on `phaseIsoSquareRootLattice d α`
and which satisfy `Gabor.LpPhaseEquiv f h`. -/
theorem exists_ne_norm_stft_twoPiHermite_eqOn_and_lpPhaseEquiv (d : ℕ) (k : Fin d → ℕ) :
    ∃ α : ℝ, 0 < α ∧ α < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)) ∧
      ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        f ≠ h ∧
          (∀ p ∈ phaseIsoSquareRootLattice d α,
            ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp k) f (WithLp.toLp 2 p.1)
                (WithLp.toLp 2 p.2)‖ =
              ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp k) h (WithLp.toLp 2 p.1)
                (WithLp.toLp 2 p.2)‖) ∧
          Gabor.LpPhaseEquiv f h := by
  have hbound_pos : 0 < Real.sqrt (1 / (2 * Real.pi * Real.exp 1)) :=
    Real.sqrt_pos.mpr (by positivity)
  obtain ⟨α, hα, hα_lt⟩ := exists_between hbound_pos
  let g := twoPiHermiteEuclideanLp k
  have hph : Gabor.LpPhaseEquiv (Complex.I • g) g := by
    refine Gabor.lpPhaseEquiv_iff.mpr ⟨Real.pi / 2, ?_⟩
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp]
  refine ⟨α, hα, hα_lt, Complex.I • g, g, ?_,
    (norm_stft_eqOn_twoPiHermite_phaseIsoSquareRootLattice_iff_lpPhaseEquiv k hα hα_lt
      (Complex.I • g) g).mpr hph, hph⟩
  intro heq
  rcases smul_eq_zero.mp (show (Complex.I - 1) • g = 0 by
    rw [sub_smul, one_smul, heq, sub_self]) with hI | hzero
  · have him := congrArg Complex.im hI; simp at him
  · exact twoPiHermiteEuclideanLp_ne_zero k hzero

private def complexGaussianOneFun (α : ℂ) (t : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  Complex.exp (-α * (t.ofLp 0 : ℂ) ^ 2)

private lemma measurePreserving_ofLp_zero :
    MeasurePreserving (fun t : EuclideanSpace ℝ (Fin 1) ↦ t.ofLp 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 1))

private lemma memLp_complexGaussianOneFun {α : ℂ} (hα : 0 < α.re) :
    MemLp (complexGaussianOneFun α) 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  let g₁ : ℝ → ℂ := fun s ↦ Complex.exp (-α * (s : ℂ) ^ 2)
  have hg₁_cont : Continuous g₁ := by dsimp [g₁]; fun_prop
  have hg₁_mem : MemLp g₁ 2 (volume : Measure ℝ) := by
    rw [← integrable_norm_rpow_iff hg₁_cont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    refine (integrable_exp_neg_mul_sq (mul_pos two_pos hα)).mono'
      (hg₁_cont.norm.rpow_const fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [ENNReal.toReal_ofNat, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_two]
    dsimp [g₁]
    rw [Complex.norm_exp, ← Real.exp_nat_mul, Nat.cast_two]
    refine le_of_eq (congrArg Real.exp ?_)
    have hsq : (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsq, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  exact hg₁_mem.comp_measurePreserving measurePreserving_ofLp_zero

private def complexGaussianOneLp {α : ℂ} (hα : 0 < α.re) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  (memLp_complexGaussianOneFun hα).toLp (complexGaussianOneFun α)

private lemma stft_pi_complexGaussianOneLp {α : ℂ} (hα : 0 < α.re) (x ω : Fin 1 → ℝ) :
    Gabor.Euclidean.stft
        (complexGaussianOneLp (α := (Real.pi : ℂ)) (by simpa using Real.pi_pos))
        (complexGaussianOneLp hα) (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
      ((Real.pi : ℂ) / (α + Real.pi)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x 0 : ℂ) ^ 2 +
          (Real.pi : ℂ) ^ 2 / (α + Real.pi) * ((x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2) := by
  have hpi_re : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  rw [complexGaussianOneLp, complexGaussianOneLp,
    Gabor.Euclidean.stft_toLp_eq_stftFun (memLp_complexGaussianOneFun hpi_re)
      (memLp_complexGaussianOneFun hα),
    Gabor.Euclidean.stftFun_apply]
  let bq : ℂ := -(α + Real.pi)
  let cq : ℂ := 2 * Real.pi * ((x 0 : ℂ) - Complex.I * (ω 0 : ℂ))
  let dq : ℂ := -(Real.pi : ℂ) * (x 0 : ℂ) ^ 2
  have hbq_re : bq.re < 0 := by
    simp only [bq, Complex.neg_re, Complex.add_re, Complex.ofReal_re]
    linarith [Real.pi_pos]
  have hden : α + (Real.pi : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Real.pi_pos]
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp_e1 : MeasurePreserving e1 volume volume := measurePreserving_ofLp_zero
  have hint_eq : (∫ t : EuclideanSpace ℝ (Fin 1),
      complexGaussianOneFun α t *
        star (complexGaussianOneFun Real.pi (t - WithLp.toLp 2 x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, WithLp.toLp 2 ω⟫_ℝ : ℂ))) =
      ∫ t : EuclideanSpace ℝ (Fin 1),
        Complex.exp (bq * (e1 t : ℂ) ^ 2 + cq * (e1 t : ℂ) + dq) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have he1 : e1 t = t.ofLp 0 := rfl
    have hsub0 : (t - WithLp.toLp 2 x).ofLp 0 = t.ofLp 0 - x 0 := rfl
    have hstar : star (complexGaussianOneFun Real.pi (t - WithLp.toLp 2 x)) =
        Complex.exp (-(Real.pi : ℂ) * ((t.ofLp 0 : ℂ) - (x 0 : ℂ)) ^ 2) := by
      rw [complexGaussianOneFun, hsub0]
      have hreal : -(Real.pi : ℂ) * ((t.ofLp 0 - x 0 : ℝ) : ℂ) ^ 2 =
          ((-Real.pi * (t.ofLp 0 - x 0) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hinner : (⟪t, WithLp.toLp 2 ω⟫_ℝ : ℂ) = (t.ofLp 0 : ℂ) * (ω 0 : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
    dsimp only
    rw [hstar, hinner, complexGaussianOneFun, he1, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [bq, cq, dq]; ring
  rw [hint_eq, hmp_e1.integral_comp e1.measurableEmbedding
    (fun s : ℝ ↦ Complex.exp (bq * (s : ℂ) ^ 2 + cq * (s : ℂ) + dq)),
    integral_cexp_quadratic hbq_re cq dq]
  have hnbq : -bq = α + Real.pi := neg_neg _
  rw [hnbq]
  congr 2
  dsimp [bq, cq, dq]
  field_simp [hden]
  ring

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hz]
  exact Complex.exp_ne_zero _

private lemma exists_step_two_gaussian_counterexample :
    let gPi := complexGaussianOneLp (α := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
    ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ p ∈ phaseRectSquareRootLattice (fun _ : Fin 1 ↦ 2) (fun _ ↦ 2),
        ‖Gabor.Euclidean.stft gPi f (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖ =
          ‖Gabor.Euclidean.stft gPi h (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖) ∧
        ¬ Gabor.LpPhaseEquiv f h := by
  intro gPi
  let α₀ : ℂ := ((3 * Real.pi / 5 : ℝ) : ℂ) - Complex.I * ((4 * Real.pi / 5 : ℝ) : ℂ)
  have hα₀_re : 0 < α₀.re := by
    simp only [α₀, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    positivity
  have hpi_re : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hα₀_add_ne : α₀ + (Real.pi : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [α₀, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.zero_re] at hre
    linarith [Real.pi_pos]
  have h2pi_ne : (Real.pi : ℂ) + Real.pi ≠ 0 := by
    exact_mod_cast (add_pos Real.pi_pos Real.pi_pos).ne'
  have hdiv_α₀ : (Real.pi : ℂ) ^ 2 / (α₀ + Real.pi) =
      (Real.pi : ℂ) / 2 + Complex.I * ((Real.pi : ℂ) / 4) := by
    rw [div_eq_iff hα₀_add_ne]
    dsimp [α₀]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hdiv_pi : (Real.pi : ℂ) ^ 2 / ((Real.pi : ℂ) + Real.pi) = (Real.pi : ℂ) / 2 := by
    rw [div_eq_iff h2pi_ne]; ring
  let c₁ : ℂ := ((Real.pi : ℂ) / (α₀ + Real.pi)) ^ (1 / 2 : ℂ)
  let c₂ : ℂ := ((Real.pi : ℂ) / ((Real.pi : ℂ) + Real.pi)) ^ (1 / 2 : ℂ)
  have hc₁_ne : c₁ ≠ 0 :=
    cpow_half_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hα₀_add_ne)
  have hc₂_ne : c₂ ≠ 0 :=
    cpow_half_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h2pi_ne)
  let κ : ℂ := c₁ / c₂
  let u₀ := κ⁻¹ • complexGaussianOneLp hα₀_re
  let f := gPi + Complex.I • u₀
  let h := gPi - Complex.I • u₀
  let ζ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℂ := fun x ω ↦
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 4) * ((x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2)
  have hstft_u₀ (x ω : Fin 1 → ℝ) :
      Gabor.Euclidean.stft gPi u₀ (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
        Gabor.Euclidean.stft gPi gPi (WithLp.toLp 2 x) (WithLp.toLp 2 ω) * ζ x ω := by
    dsimp [u₀, gPi, ζ]
    rw [Gabor.Euclidean.stft_smul_right, stft_pi_complexGaussianOneLp hα₀_re x ω,
      stft_pi_complexGaussianOneLp hpi_re x ω, hdiv_α₀, hdiv_pi]
    have hκ_cancel : κ⁻¹ * c₁ = c₂ := by dsimp [κ]; field_simp [hc₁_ne, hc₂_ne]
    have hexp_split : Complex.exp (-(Real.pi : ℂ) * (x 0 : ℂ) ^ 2 +
          ((Real.pi : ℂ) / 2 + Complex.I * ((Real.pi : ℂ) / 4)) *
            ((x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2) =
        Complex.exp (-(Real.pi : ℂ) * (x 0 : ℂ) ^ 2 +
          (Real.pi : ℂ) / 2 * ((x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2) *
        Complex.exp (Complex.I * ((Real.pi : ℂ) / 4) *
          ((x 0 : ℂ) - Complex.I * (ω 0 : ℂ)) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_split, ← mul_assoc, ← mul_assoc, hκ_cancel]
  have hstft_f (x ω : Fin 1 → ℝ) :
      Gabor.Euclidean.stft gPi f (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
        Gabor.Euclidean.stft gPi gPi (WithLp.toLp 2 x) (WithLp.toLp 2 ω) *
          (1 + Complex.I * ζ x ω) := by
    dsimp [f]
    rw [Gabor.Euclidean.stft_add_right, Gabor.Euclidean.stft_smul_right, hstft_u₀]; ring
  have hstft_h (x ω : Fin 1 → ℝ) :
      Gabor.Euclidean.stft gPi h (WithLp.toLp 2 x) (WithLp.toLp 2 ω) =
        Gabor.Euclidean.stft gPi gPi (WithLp.toLp 2 x) (WithLp.toLp 2 ω) *
          (1 - Complex.I * ζ x ω) := by
    dsimp [h]
    rw [Gabor.Euclidean.stft_sub_right, Gabor.Euclidean.stft_smul_right, hstft_u₀]; ring
  refine ⟨f, h, fun p hp ↦ ?_, fun hph ↦ ?_⟩
  · rcases mem_phaseRectSquareRootLattice_iff.mp hp with ⟨hx, hω⟩
    obtain ⟨s₁, hs₁, hx0⟩ := hx 0
    obtain ⟨s₂, hs₂, hω0⟩ := hω 0
    obtain ⟨n₁, hn₁⟩ := mem_sqrtInt_iff_sq_eq_nat.mp hs₁
    obtain ⟨n₂, hn₂⟩ := mem_sqrtInt_iff_sq_eq_nat.mp hs₂
    let m : ℤ := (n₁ : ℤ) - (n₂ : ℤ)
    let r : ℝ := Real.exp (2 * Real.pi * s₁ * s₂) * Real.cos ((m : ℝ) * Real.pi)
    have hζ_real : ζ p.1 p.2 = (r : ℂ) := by
      dsimp [ζ, r]
      have hexp_split : Complex.I * ((Real.pi : ℂ) / 4) *
          ((p.1 0 : ℂ) - Complex.I * (p.2 0 : ℂ)) ^ 2 =
          ((2 * Real.pi * s₁ * s₂ : ℝ) : ℂ) + (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        rw [← hx0, ← hω0]
        have hs1c : (s₁ : ℂ) ^ 2 = (n₁ : ℂ) := by exact_mod_cast hn₁
        have hs2c : (s₂ : ℂ) ^ 2 = (n₂ : ℂ) := by exact_mod_cast hn₂
        have hsq_sub : (2 * (s₁ : ℂ) - Complex.I * (2 * (s₂ : ℂ))) ^ 2 =
            4 * ((n₁ : ℂ) - (n₂ : ℂ)) - 8 * Complex.I * (s₁ : ℂ) * (s₂ : ℂ) := by
          calc (2 * (s₁ : ℂ) - Complex.I * (2 * (s₂ : ℂ))) ^ 2
              = 4 * (s₁ : ℂ) ^ 2 + 4 * Complex.I ^ 2 * (s₂ : ℂ) ^ 2 -
                  8 * Complex.I * (s₁ : ℂ) * (s₂ : ℂ) := by ring
            _ = 4 * ((n₁ : ℂ) - (n₂ : ℂ)) - 8 * Complex.I * (s₁ : ℂ) * (s₂ : ℂ) := by
                rw [hs1c, hs2c, Complex.I_sq]; ring
        dsimp [m]; push_cast
        calc Complex.I * ((Real.pi : ℂ) / 4) *
              (2 * (s₁ : ℂ) - Complex.I * (2 * (s₂ : ℂ))) ^ 2
            = Complex.I * ((Real.pi : ℂ) / 4) *
                (4 * ((n₁ : ℂ) - (n₂ : ℂ)) - 8 * Complex.I * (s₁ : ℂ) * (s₂ : ℂ)) := by
              rw [hsq_sub]
          _ = -2 * (Real.pi : ℂ) * Complex.I ^ 2 * (s₁ : ℂ) * (s₂ : ℂ) +
                (((n₁ : ℂ) - (n₂ : ℂ)) * (Real.pi : ℂ)) * Complex.I := by ring
          _ = 2 * (Real.pi : ℂ) * (s₁ : ℂ) * (s₂ : ℂ) +
                (((n₁ : ℂ) - (n₂ : ℂ)) * (Real.pi : ℂ)) * Complex.I := by
              rw [Complex.I_sq]; ring
      rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_int_mul_pi m,
        Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul]
    rw [hstft_f, hstft_h, norm_mul, norm_mul, hζ_real]
    congr 1
    have hconj : star (1 + Complex.I * (r : ℂ)) = 1 - Complex.I * (r : ℂ) := by
      rw [star_add, star_one, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [← hconj, norm_star]
  · let x_bad : Fin 1 → ℝ := fun _ ↦ Real.sqrt 2
    let ω_bad : Fin 1 → ℝ := 0
    have hnorm_eq := Gabor.Euclidean.norm_stft_of_lpPhaseEquiv gPi hph
      (WithLp.toLp 2 x_bad) (WithLp.toLp 2 ω_bad)
    have hζ_bad : ζ x_bad ω_bad = Complex.I := by
      dsimp [ζ]
      have hx2 : (x_bad 0 : ℂ) ^ 2 = 2 := by
        dsimp [x_bad]; exact_mod_cast Real.sq_sqrt zero_le_two
      have hω0 : (ω_bad 0 : ℂ) = 0 := Complex.ofReal_zero
      have harg : Complex.I * ((Real.pi : ℂ) / 4) *
          ((x_bad 0 : ℂ) - Complex.I * (ω_bad 0 : ℂ)) ^ 2 =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        rw [hω0, mul_zero, sub_zero, hx2]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hf0 : Gabor.Euclidean.stft gPi f (WithLp.toLp 2 x_bad) (WithLp.toLp 2 ω_bad) = 0 := by
      rw [hstft_f, hζ_bad, Complex.I_mul_I, add_neg_cancel, mul_zero]
    have hgPi_ne : Gabor.Euclidean.stft gPi gPi (WithLp.toLp 2 x_bad) (WithLp.toLp 2 ω_bad) ≠
        0 := by
      dsimp [gPi]
      rw [stft_pi_complexGaussianOneLp hpi_re x_bad ω_bad]
      exact mul_ne_zero hc₂_ne (Complex.exp_ne_zero _)
    have hh_ne : Gabor.Euclidean.stft gPi h (WithLp.toLp 2 x_bad) (WithLp.toLp 2 ω_bad) ≠ 0 := by
      rw [hstft_h, hζ_bad, Complex.I_mul_I, sub_neg_eq_add, one_add_one_eq_two]
      exact mul_ne_zero hgPi_ne two_ne_zero
    rw [hf0, norm_zero] at hnorm_eq
    exact hh_ne (norm_eq_zero.mp hnorm_eq.symm)

/-- **Counterexample to swapped weights `MemAnisotropicEntire b a φ` (Source Erratum #1)**:
at `d = 1`, there exist positive weights `a, b : Fin 1 → ℝ`, a nonzero window `φ` belonging to
`MemAnisotropicEntire b a φ` ($\mathcal{O}^a_b(\mathbb{C})$), positive step sizes `τ, ν : Fin 1 → ℝ`
satisfying $\tau_j < \sqrt{1 / (2 b_j e)}$ and $\nu_j < \sqrt{a_j / (2 \pi^2 e)}$, and signals
$f, h \in L^2(\mathbb{R}^1)$ whose STFT magnitudes agree on `phaseRectSquareRootLattice τ ν` while
`¬ Gabor.LpPhaseEquiv f h`. -/
theorem exists_memAnisotropicEntire_swapped_not_lpPhaseEquiv :
    ∃ (a b τ ν : Fin 1 → ℝ) (φ : (Fin 1 → ℂ) → ℂ) (hb_pos : ∀ j, 0 < b j)
      (hφ : MemAnisotropicEntire b a φ)
      (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      ((∀ j, 0 < a j) ∧ (∀ j, 0 < b j)) ∧
      φ ≠ 0 ∧
      ((∀ j, 0 < τ j) ∧ (∀ j, 0 < ν j)) ∧
      ((∀ j, τ j < Real.sqrt (1 / (2 * b j * Real.exp 1))) ∧
        (∀ j, ν j < Real.sqrt (a j / (2 * Real.pi ^ 2 * Real.exp 1)))) ∧
      (∀ p ∈ phaseRectSquareRootLattice τ ν,
        ‖Gabor.Euclidean.stft
            (anisotropicEntireToEuclideanLp hb_pos ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
            f (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖ =
          ‖Gabor.Euclidean.stft
            (anisotropicEntireToEuclideanLp hb_pos ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩)
            h (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖) ∧
      ¬ Gabor.LpPhaseEquiv f h := by
  let a : Fin 1 → ℝ := fun _ ↦ 16 * Real.pi ^ 2 * Real.exp 1
  let b : Fin 1 → ℝ := fun _ ↦ 1 / (16 * Real.exp 1)
  let τ : Fin 1 → ℝ := fun _ ↦ 2
  let ν : Fin 1 → ℝ := fun _ ↦ 2
  let φ : (Fin 1 → ℂ) → ℂ := anisotropicGaussian (fun _ ↦ Real.pi)
  have ha_pos : ∀ j, 0 < a j := fun _ ↦ by dsimp [a]; positivity
  have hb_pos : ∀ j, 0 < b j := fun _ ↦ by dsimp [b]; positivity
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hb_le_pi : ∀ j, b j ≤ Real.pi := fun _ ↦ by
    dsimp [b]
    have h1 : 1 / (16 * Real.exp 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [Real.two_le_pi]
  have hpi_le_a : ∀ j, Real.pi ≤ a j := fun _ ↦ by
    dsimp [a]
    nlinarith [Real.two_le_pi, he_gt_one]
  have hφ : MemAnisotropicEntire b a φ :=
    (memAnisotropicEntire_anisotropicGaussian (fun _ : Fin 1 ↦ Real.pi)).mono hb_le_pi hpi_le_a
  obtain ⟨f, h, hlat, hnph⟩ := exists_step_two_gaussian_counterexample
  have hpi_re : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hφLp_eq : anisotropicEntireToEuclideanLp hb_pos
      ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩ =
      complexGaussianOneLp hpi_re := by
    apply Lp.ext
    filter_upwards [coeFn_anisotropicEntireToEuclideanLp hb_pos
      ⟨φ, mem_anisotropicEntireSubmodule.mpr hφ⟩,
      (memLp_complexGaussianOneFun hpi_re).coeFn_toLp] with t ht1 ht2
    rw [ht1, complexGaussianOneLp, ht2]
    dsimp [φ, complexGaussianOneFun]
    rw [realRestriction_anisotropicGaussian, Fin.sum_univ_one, Complex.ofReal_exp]
    congr 1; push_cast; ring
  refine ⟨a, b, τ, ν, φ, hb_pos, hφ, f, h, ⟨ha_pos, hb_pos⟩, anisotropicGaussian_ne_zero _,
    ⟨fun _ ↦ two_pos, fun _ ↦ two_pos⟩, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, ?_, hnph⟩
  · dsimp [τ, b]
    rw [Real.lt_sqrt zero_le_two]
    have heq : 1 / (2 * (1 / (16 * Real.exp 1)) * Real.exp 1) = (8 : ℝ) := by
      field_simp [(Real.exp_pos 1).ne']; ring
    rw [heq]; norm_num
  · dsimp [ν, a]
    rw [Real.lt_sqrt zero_le_two]
    have heq : 16 * Real.pi ^ 2 * Real.exp 1 / (2 * Real.pi ^ 2 * Real.exp 1) = (8 : ℝ) := by
      field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']; ring
    rw [heq]; norm_num
  · rw [hφLp_eq]; exact hlat

/-- **Step-size sharpness witness for Hermite square-root lattice sampling**: at `d = 1` and
step size $\alpha = 2 > \sqrt{1 / (2 \pi e)}$, there exist signals
$f, h \in L^2(\mathbb{R}^1)$ whose STFT magnitudes with window
`twoPiHermiteEuclideanLp (0 : Fin 1 → ℕ)` agree on `phaseIsoSquareRootLattice 1 2` while
`¬ Gabor.LpPhaseEquiv f h`. -/
theorem exists_twoPiHermite_zero_step_two_not_lpPhaseEquiv :
    Real.sqrt (1 / (2 * Real.pi * Real.exp 1)) < 2 ∧
      ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
        (∀ p ∈ phaseIsoSquareRootLattice 1 2,
          ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp (0 : Fin 1 → ℕ))
              f (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖ =
            ‖Gabor.Euclidean.stft (twoPiHermiteEuclideanLp (0 : Fin 1 → ℕ))
              h (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)‖) ∧
          ¬ Gabor.LpPhaseEquiv f h := by
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_lt' two_pos]
    have h1 : 1 < 2 * Real.pi * Real.exp 1 := by
      nlinarith [Real.two_le_pi, Real.one_lt_exp_iff.mpr one_pos]
    have hdiv : 1 / (2 * Real.pi * Real.exp 1) < 1 := div_lt_one (by positivity) |>.mpr h1
    linarith
  · obtain ⟨f, h, hlat, hnph⟩ := exists_step_two_gaussian_counterexample
    have hpi_re : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
    let c₀ : ℂ :=
      ((Real.sqrt (Real.sqrt (2 * Real.pi)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ)
    have h_eq : twoPiHermiteEuclideanLp (0 : Fin 1 → ℕ) =
        c₀ • complexGaussianOneLp hpi_re := by
      apply Lp.ext
      filter_upwards [coeFn_twoPiHermiteEuclideanLp (0 : Fin 1 → ℕ),
        Lp.coeFn_smul c₀ (complexGaussianOneLp hpi_re),
        (memLp_complexGaussianOneFun hpi_re).coeFn_toLp] with t ht1 ht2 ht3
      rw [ht1, Fin.prod_univ_one, Pi.zero_apply, TauCeti.twoPiHermiteFunction_zero,
        ht2, Pi.smul_apply, complexGaussianOneLp, ht3, smul_eq_mul]
      dsimp [c₀, complexGaussianOneFun]
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 1; congr 1; push_cast; ring
    refine ⟨f, h, fun p hp ↦ ?_, hnph⟩
    rw [phaseIsoSquareRootLattice_def] at hp
    rw [h_eq, Gabor.Euclidean.stft_smul_left, Gabor.Euclidean.stft_smul_left,
      norm_mul, norm_mul, hlat p hp]

/-- **Counterexample to omitted `p ≠ 0` hypothesis (Source Erratum #2)**: for every dimension
`d : ℕ` and width parameter `0 < γ`, admissible step scales
$0 < \alpha < \sqrt{1 / (2 \gamma e)}$ and $0 < \beta < \sqrt{\gamma / (2 \pi^2 e)}$ exist, and
for `p = 0` (which satisfies `Complex.IsExponentialType p`), there exist signals
$f, h \in L^2(\mathbb{R}^d)$ whose STFT magnitudes with window
`expTypeMulGaussianEuclideanLp hγ hp` agree on `phaseRectSquareRootLattice (fun _ ↦ α) (fun _ ↦ β)`
for all `α, β : ℝ` while `¬ Gabor.LpPhaseEquiv f h`. -/
theorem exists_isExponentialType_zero_not_lpPhaseEquiv (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (∃ α β : ℝ, 0 < α ∧ α < Real.sqrt (1 / (2 * γ * Real.exp 1)) ∧
      0 < β ∧ β < Real.sqrt (γ / (2 * Real.pi ^ 2 * Real.exp 1))) ∧
    ∃ p : (Fin d → ℂ) → ℂ, ∃ hp : Complex.IsExponentialType p,
      ∃ f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∀ α β : ℝ, ∀ q ∈ phaseRectSquareRootLattice (fun _ : Fin d ↦ α) (fun _ ↦ β),
          ‖Gabor.Euclidean.stft (expTypeMulGaussianEuclideanLp hγ hp)
              f (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖ =
            ‖Gabor.Euclidean.stft (expTypeMulGaussianEuclideanLp hγ hp)
              h (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)‖) ∧
          ¬ Gabor.LpPhaseEquiv f h := by
  obtain ⟨α, hα, hα_lt⟩ := exists_between (Real.sqrt_pos.mpr (by positivity :
    0 < 1 / (2 * γ * Real.exp 1)))
  obtain ⟨β, hβ, hβ_lt⟩ := exists_between (Real.sqrt_pos.mpr (by positivity :
    0 < γ / (2 * Real.pi ^ 2 * Real.exp 1)))
  have hp0 : Complex.IsExponentialType (0 : (Fin d → ℂ) → ℂ) := isExponentialType_const 0
  refine ⟨⟨α, β, hα, hα_lt, hβ, hβ_lt⟩, 0, hp0,
    Gabor.Euclidean.gaussianWindowLp (EuclideanSpace ℝ (Fin d)), 0,
    fun _ _ _ _ ↦ ?_, fun hph ↦ ?_⟩
  · have hlp0 : expTypeMulGaussianEuclideanLp hγ hp0 = 0 :=
      (expTypeMulGaussianEuclideanLp_eq_zero_iff hγ hp0).mpr rfl
    rw [hlp0, Gabor.Euclidean.stft_zero_left, Gabor.Euclidean.stft_zero_left]
  · obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hph
    rw [smul_zero] at hθ
    exact Gabor.Euclidean.gaussianWindowLp_ne_zero hθ

end Witnesses

end Papers.arxiv_2209_11127
