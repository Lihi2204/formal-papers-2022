module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao, Michele Ducceschi, Fabiana
   Zama, "Explicit Exactly Energy-conserving Methods for Hamiltonian Systems", arXiv:2206.12391,
   https://arxiv.org/abs/2206.12391. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import Papers.arxiv_2206_12391.Hamiltonian
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Nonlinear Plate Vibration: The Föppl–von Kármán System

This module formalizes under standard Lean axioms Section 4.3 of Stefan Bilbao, Michele
Ducceschi, and Fabiana Zama, *Explicit Exactly Energy-conserving Methods for Hamiltonian Systems*
(`arXiv:2206.12391v2`):

1. **Continuous Föppl–von Kármán system (eqs. (64)–(67), eq. (77))**:
   * Flexural rigidity `Q = E ξ³ / (12 (1 - ν²))` (`flexuralRigidity`) and strict positivity for
     `0 < E`, `0 < ξ`, `|ν| < 1` (`flexuralRigidity_pos`).
   * Continuous Monge–Ampère / von Kármán bracket
     `ℒ(f, g) = f_{xx} g_{yy} + f_{yy} g_{xx} - 2 f_{xy} g_{xy}` (`vkContinuousBracket`),
     symmetry, bilinearity, two-dimensional Green's identity on `[0, L]²`
     (`integral_laplacian_mul_eq_of_zero_bdry`), and trilinear integration-by-parts symmetry
     `∬_{[0, L]²} w ℒ(f, g) = ∬_{[0, L]²} f ℒ(w, g)` (`integral_mul_vkContinuousBracket_symm`).
   * Continuous plate Hamiltonian `H(t)` (`vkContinuousEnergy`), exact continuous-time energy
     conservation along smooth solutions under simply supported boundary conditions
     (`vkContinuousEnergy_conserved`), and lowest linear mode initial condition
     `q₀(x, y) = α ξ sin(π x / L) sin(π y / L)` (`vkInitialMode`) with boundary vanishing and
     Laplacian eigenfunction identity `Δ q₀ = -2 (π / L)² q₀`.
2. **Semi-discrete 2D difference operators and 6-term centered bracket (eqs. (68)–(71))**:
   * Zero-extended 2D interior grid function `vkExtGrid`, forward/backward difference operators
     `vkDxPlus`, `vkDxMinus`, `vkDyPlus`, `vkDyMinus`, discrete Laplacian `vkDiscreteLaplacian`,
     discrete biharmonic `vkDiscreteBiharmonic`, and the 6-term centered discrete von Kármán
     bracket `vkDiscreteBracket` together with symmetry, bilinearity, and the exact discrete
     trilinear summation-by-parts identity `sum_vkExtGrid_mul_vkDiscreteBracket_symm`.
3. **2D Laplacian/biharmonic matrices, semi-discrete Hamiltonian, and time-stepping
   (eqs. (71)–(76))**:
   * Formalized in `Papers.arxiv_2206_12391`: matrix operators
     `vkLaplacianMatrix = -kroneckerSum L_{m,h} L_{m,h}` and
     `vkBiharmonicMatrix = vkLaplacianMatrix * vkLaplacianMatrix`, stencil agreement on interior
     nodes, symmetry, positive definiteness, mass/potential/splitting matrices (`vkMassMatrix`,
     `vkSemiDiscretePotential`, `vkSplitStiffnessMatrix`, `vkSplitNonlinearPotential`),
     semi-discrete energy conservation (`vkSemiDiscrete_energy_conserved`), Störmer–Verlet step
     (`IsVkStormerVerletStep`), exact discrete energy conservation of the linearly-implicit scheme
     eq. (75) (`vkLinearlyImplicit_energy_conserved`), 2D Rayleigh and spectral bounds
     (`≤ 8 / h²`, `≤ 64 / h⁴`, `λ_max(K) ≤ 64 Q / h²`), and the explicit split-scheme plate
     stability condition `h ≥ 2 √k (Q / (ρ ξ))^{1/4}` (`vk_plate_stability_sufficient`).

## Source correspondence

All declarations below reside in `namespace Papers.arxiv_2206_12391`:

* Section 4.3 (eqs. (64)–(77)): `flexuralRigidity`, `flexuralRigidity_pos`,
  `vkContinuousBracket`, `integral_laplacian_mul_eq_of_zero_bdry`,
  `integral_mul_vkContinuousBracket_symm`, `vkContinuousEnergy`, `vkContinuousEnergy_conserved`,
  `vkInitialMode`, `vkExtGrid`, `vkDxPlus`, `vkDxMinus`, `vkDyPlus`, `vkDyMinus`,
  `vkDiscreteLaplacian`, `vkDiscreteBiharmonic`, `vkDiscreteBracket`, `vkBracketVec`,
  `sum_vkExtGrid_mul_vkDiscreteBracket_symm` (continued in `VonKarmanScheme.lean`).
-/

public section

open scoped InnerProductSpace Matrix Kronecker

namespace Papers.arxiv_2206_12391

/-! ### 1. Continuous Föppl–von Kármán System -/

section ContinuousPlate

/-- Flexural rigidity `Q = E ξ³ / (12 (1 - ν²))` of an isotropic thin plate of Young's modulus `E`,
thickness `ξ`, and Poisson's ratio `ν`. -/
@[nolint defsWithUnderscore]
noncomputable def flexuralRigidity (E ξ ν : ℝ) : ℝ :=
  E * ξ ^ 3 / (12 * (1 - ν ^ 2))

theorem flexuralRigidity_def (E ξ ν : ℝ) :
    flexuralRigidity E ξ ν = E * ξ ^ 3 / (12 * (1 - ν ^ 2)) := by
  rfl

@[simp] theorem flexuralRigidity_zero_left (ξ ν : ℝ) :
    flexuralRigidity 0 ξ ν = 0 := by simp [flexuralRigidity_def]

@[simp] theorem flexuralRigidity_zero_thickness (E ν : ℝ) :
    flexuralRigidity E 0 ν = 0 := by simp [flexuralRigidity_def]

/-- Strict positivity of `flexuralRigidity E ξ ν` for `0 < E`, `0 < ξ`, and `|ν| < 1`. -/
theorem flexuralRigidity_pos {E ξ ν : ℝ} (hE : 0 < E) (hξ : 0 < ξ) (hν : |ν| < 1) :
    0 < flexuralRigidity E ξ ν := by
  rw [flexuralRigidity_def]
  have hν2 : ν ^ 2 < 1 := by
    have h := sq_lt_sq.mpr (by simpa using hν : |ν| < |1|)
    simpa using h
  have hden : 0 < 12 * (1 - ν ^ 2) := by linarith
  exact div_pos (by positivity) hden

/-- Continuous Monge–Ampère / von Kármán bilinear bracket eq. (66) evaluated on second
partial derivatives: `ℒ(f, g) = f_{xx} g_{yy} + f_{yy} g_{xx} - 2 f_{xy} g_{xy}`. -/
@[nolint defsWithUnderscore]
def vkContinuousBracket (fxx fyy fxy gxx gyy gxy : ℝ) : ℝ :=
  fxx * gyy + fyy * gxx - 2 * fxy * gxy

theorem vkContinuousBracket_def (fxx fyy fxy gxx gyy gxy : ℝ) :
    vkContinuousBracket fxx fyy fxy gxx gyy gxy =
      fxx * gyy + fyy * gxx - 2 * fxy * gxy := by
  rfl

@[simp] theorem vkContinuousBracket_zero_left (gxx gyy gxy : ℝ) :
    vkContinuousBracket 0 0 0 gxx gyy gxy = 0 := by
  simp [vkContinuousBracket_def]

@[simp] theorem vkContinuousBracket_zero_right (fxx fyy fxy : ℝ) :
    vkContinuousBracket fxx fyy fxy 0 0 0 = 0 := by
  simp [vkContinuousBracket_def]

/-- Symmetry of `vkContinuousBracket` under swapping `(fxx, fyy, fxy)` and `(gxx, gyy, gxy)`. -/
theorem vkContinuousBracket_symm (fxx fyy fxy gxx gyy gxy : ℝ) :
    vkContinuousBracket fxx fyy fxy gxx gyy gxy =
      vkContinuousBracket gxx gyy gxy fxx fyy fxy := by
  rw [vkContinuousBracket_def, vkContinuousBracket_def]; ring

/-- Left linearity of `vkContinuousBracket`. -/
theorem vkContinuousBracket_linear_left (a b f1xx f1yy f1xy f2xx f2yy f2xy gxx gyy gxy : ℝ) :
    vkContinuousBracket (a * f1xx + b * f2xx) (a * f1yy + b * f2yy) (a * f1xy + b * f2xy)
        gxx gyy gxy =
      a * vkContinuousBracket f1xx f1yy f1xy gxx gyy gxy +
        b * vkContinuousBracket f2xx f2yy f2xy gxx gyy gxy := by
  simp only [vkContinuousBracket_def]; ring

/-- Right linearity of `vkContinuousBracket`. -/
theorem vkContinuousBracket_linear_right (a b fxx fyy fxy g1xx g1yy g1xy g2xx g2yy g2xy : ℝ) :
    vkContinuousBracket fxx fyy fxy
        (a * g1xx + b * g2xx) (a * g1yy + b * g2yy) (a * g1xy + b * g2xy) =
      a * vkContinuousBracket fxx fyy fxy g1xx g1yy g1xy +
        b * vkContinuousBracket fxx fyy fxy g2xx g2yy g2xy := by
  simp only [vkContinuousBracket_def]; ring

private lemma fubini_square {L : ℝ} (hL : 0 ≤ L) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G x y) =
      ∫ y in (0 : ℝ)..L, ∫ x in (0 : ℝ)..L, G x y := by
  simp_rw [intervalIntegral.integral_of_le hL]
  have hint : MeasureTheory.Integrable (Function.uncurry G)
      ((MeasureTheory.volume.restrict (Set.Ioc 0 L)).prod
        (MeasureTheory.volume.restrict (Set.Ioc 0 L))) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma continuousOn_inner_integral {L : ℝ} (hL : 0 ≤ L) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..L, G x y) (Set.Icc 0 L) := by
  have hswap : ContinuousOn (Function.uncurry fun y x ↦ G x y) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    hG.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, hp.1⟩
  exact intervalIntegral.continuousOn_integral_of_continuousOn hswap continuousOn_const
    continuousOn_const (fun _ _ ↦ ⟨le_rfl, hL⟩) (fun _ _ ↦ ⟨hL, le_rfl⟩)

private lemma double_integral_add {L : ℝ} (hL : 0 ≤ L) {G₁ G₂ : ℝ → ℝ → ℝ}
    (hG₁ : ContinuousOn (fun p : ℝ × ℝ ↦ G₁ p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hG₂ : ContinuousOn (fun p : ℝ × ℝ ↦ G₂ p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, (G₁ x y + G₂ x y)) =
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G₁ x y) +
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, G₂ x y := by
  have hu : Set.uIcc 0 L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hi₁ := continuousOn_inner_integral hL hG₁
  have hi₂ := continuousOn_inner_integral hL hG₂
  rw [← intervalIntegral.integral_add (hu ▸ hi₁).intervalIntegrable (hu ▸ hi₂).intervalIntegrable]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [hu] at hx
  have hs₁ : ContinuousOn (fun y ↦ G₁ x y) (Set.Icc 0 L) :=
    hG₁.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  have hs₂ : ContinuousOn (fun y ↦ G₂ x y) (Set.Icc 0 L) :=
    hG₂.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  exact intervalIntegral.integral_add (hu ▸ hs₁).intervalIntegrable (hu ▸ hs₂).intervalIntegrable

private lemma ibp_one_dim_zero_bdry {L : ℝ} (hL : 0 ≤ L) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) (hg : ContinuousOn g (Set.Icc 0 L))
    (hfg' : ContinuousOn g' (Set.Icc 0 L)) (hf' : ContinuousOn f' (Set.Icc 0 L))
    (hdf : ∀ x ∈ Set.Ioo 0 L, HasDerivAt f (f' x) x)
    (hdg : ∀ x ∈ Set.Ioo 0 L, HasDerivAt g (g' x) x)
    (hbdry0 : f 0 * g 0 = 0) (hbdryL : f L * g L = 0) :
    (∫ x in (0 : ℝ)..L, f x * g' x) = -∫ x in (0 : ℝ)..L, f' x * g x := by
  have hu : Set.uIcc 0 L = Set.Icc 0 L := Set.uIcc_of_le hL
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hu ▸ hf) (hu ▸ hg)
    (by simpa only [min_eq_left hL, max_eq_right hL] using hdf)
    (by simpa only [min_eq_left hL, max_eq_right hL] using hdg)
    (hu ▸ hf').intervalIntegrable (hu ▸ hfg').intervalIntegrable
  rw [hbdryL, hbdry0, sub_zero, zero_sub] at h
  exact h

private lemma second_ibp_one_dim_zero_bdry {L : ℝ} (hL : 0 ≤ L) {u ux uxx φ φx φxx : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 L)) (hux : ContinuousOn ux (Set.Icc 0 L))
    (huxx : ContinuousOn uxx (Set.Icc 0 L)) (hφ : ContinuousOn φ (Set.Icc 0 L))
    (hφx : ContinuousOn φx (Set.Icc 0 L)) (hφxx : ContinuousOn φxx (Set.Icc 0 L))
    (hdu : ∀ x ∈ Set.Ioo 0 L, HasDerivAt u (ux x) x)
    (hdux : ∀ x ∈ Set.Ioo 0 L, HasDerivAt ux (uxx x) x)
    (hdφ : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φ (φx x) x)
    (hdφx : ∀ x ∈ Set.Ioo 0 L, HasDerivAt φx (φxx x) x)
    (hu0 : u 0 = 0) (huL : u L = 0) (hφ0 : φ 0 = 0) (hφL : φ L = 0) :
    (∫ x in (0 : ℝ)..L, u x * φxx x) = ∫ x in (0 : ℝ)..L, uxx x * φ x := by
  have h1 := ibp_one_dim_zero_bdry hL hu hφx hφxx hux hdu hdφx
    (by simp [hu0]) (by simp [huL])
  have h2 := ibp_one_dim_zero_bdry hL hφ hux huxx hφx hdφ hdux
    (by simp [hφ0]) (by simp [hφL])
  have hcomm : (∫ x in (0 : ℝ)..L, φx x * ux x) = ∫ x in (0 : ℝ)..L, ux x * φx x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hcomm2 : (∫ x in (0 : ℝ)..L, φ x * uxx x) = ∫ x in (0 : ℝ)..L, uxx x * φ x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  linarith

/-- Continuous two-dimensional Green's identity on `[0, L]²` (`0 < L`): for smooth functions
`u, φ : ℝ → ℝ → ℝ` vanishing on `∂([0, L]²)`,
`∬_{[0, L]²} u Δφ = ∬_{[0, L]²} (Δu) φ`. -/
theorem integral_laplacian_mul_eq_of_zero_bdry {L : ℝ} (hL : 0 < L)
    {u ux uy uxx uyy φ φx φy φxx φyy : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hux : ContinuousOn (Function.uncurry ux) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (huy : ContinuousOn (Function.uncurry uy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (huxx : ContinuousOn (Function.uncurry uxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (huyy : ContinuousOn (Function.uncurry uyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hφx : ContinuousOn (Function.uncurry φx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hφy : ContinuousOn (Function.uncurry φy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hφxx : ContinuousOn (Function.uncurry φxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hφyy : ContinuousOn (Function.uncurry φyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hdu_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ u s y) (ux x y) x)
    (hdux_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ ux s y) (uxx x y) x)
    (hdu_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ u x s) (uy x y) y)
    (hduy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ uy x s) (uyy x y) y)
    (hdφ_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ φ s y) (φx x y) x)
    (hdφx_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ φx s y) (φxx x y) x)
    (hdφ_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ φ x s) (φy x y) y)
    (hdφy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ φy x s) (φyy x y) y)
    (hu_x0 : ∀ y ∈ Set.Icc 0 L, u 0 y = 0) (hu_xL : ∀ y ∈ Set.Icc 0 L, u L y = 0)
    (hu_y0 : ∀ x ∈ Set.Icc 0 L, u x 0 = 0) (hu_yL : ∀ x ∈ Set.Icc 0 L, u x L = 0)
    (hφ_x0 : ∀ y ∈ Set.Icc 0 L, φ 0 y = 0) (hφ_xL : ∀ y ∈ Set.Icc 0 L, φ L y = 0)
    (hφ_y0 : ∀ x ∈ Set.Icc 0 L, φ x 0 = 0) (hφ_yL : ∀ x ∈ Set.Icc 0 L, φ x L = 0) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * (φxx x y + φyy x y)) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, (uxx x y + uyy x y) * φ x y := by
  have hL0 : 0 ≤ L := hL.le
  have h_sl_y : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) (Set.Icc 0 L ×ˢ Set.Icc 0 L) →
      ∀ x ∈ Set.Icc 0 L, ContinuousOn (fun y ↦ F x y) (Set.Icc 0 L) := fun hF x hx ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  have h_sl_x : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry F) (Set.Icc 0 L ×ˢ Set.Icc 0 L) →
      ∀ y ∈ Set.Icc 0 L, ContinuousOn (fun x ↦ F x y) (Set.Icc 0 L) :=
    fun hF _ hy ↦ intervalIntegral.continuousOn_slice_left hF hy
  have hlhs :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * (φxx x y + φyy x y)) =
        (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * φxx x y) +
          ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * φyy x y := by
    simp_rw [mul_add]
    exact double_integral_add hL0 (hu.mul hφxx) (hu.mul hφyy)
  have hrhs :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, (uxx x y + uyy x y) * φ x y) =
        (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, uxx x y * φ x y) +
          ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, uyy x y * φ x y := by
    simp_rw [add_mul]
    exact double_integral_add hL0 (huxx.mul hφ) (huyy.mul hφ)
  have hy_part :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * φyy x y) =
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, uyy x y * φ x y := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL0] at hx
    exact second_ibp_one_dim_zero_bdry hL0 (h_sl_y hu x hx) (h_sl_y huy x hx) (h_sl_y huyy x hx)
      (h_sl_y hφ x hx) (h_sl_y hφy x hx) (h_sl_y hφyy x hx) (hdu_y x hx) (hduy_y x hx)
      (hdφ_y x hx) (hdφy_y x hx) (hu_y0 x hx) (hu_yL x hx) (hφ_y0 x hx) (hφ_yL x hx)
  have hx_part :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, u x y * φxx x y) =
        ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, uxx x y * φ x y := by
    rw [fubini_square hL0 (G := fun x y ↦ u x y * φxx x y) (hu.mul hφxx),
      fubini_square hL0 (G := fun x y ↦ uxx x y * φ x y) (huxx.mul hφ)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hL0] at hy
    exact second_ibp_one_dim_zero_bdry hL0 (h_sl_x hu y hy) (h_sl_x hux y hy) (h_sl_x huxx y hy)
      (h_sl_x hφ y hy) (h_sl_x hφx y hy) (h_sl_x hφxx y hy) (hdu_x y hy) (hdux_x y hy)
      (hdφ_x y hy) (hdφx_x y hy) (hu_x0 y hy) (hu_xL y hy) (hφ_x0 y hy) (hφ_xL y hy)
  rw [hlhs, hrhs, hx_part, hy_part]

/-- Divergence-form integration by parts for the continuous Monge–Ampère / von Kármán bracket on
`[0, L]²` (`0 < L`): for smooth `w, f, g : ℝ → ℝ → ℝ` with `w = 0` on `∂([0, L]²)` and equal
third-order mixed partials of `(f, g)` (`fxxy = fxyx`, `fxyy = fyyx`, `gxxy = gxyx`,
`gxyy = gyyx`),
`∬_{[0, L]²} w ℒ(f, g) = -∬_{[0, L]²} ((w_x f_y - w_y f_x) g_{xy} + (w_y f_x - w_x f_y) g_{xy})`
which equals `∬_{[0, L]²} (-w_x (f_x g_{yy} - f_y g_{xy}) - w_y (f_y g_{xx} - f_x g_{xy}))`. -/
private lemma integral_mul_vkContinuousBracket_div_form {L : ℝ} (hL : 0 < L)
    {w wx wy fx fy fxx fyy fxy gxx gyy gxy gxxy gxyy : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwx : ContinuousOn (Function.uncurry wx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwy : ContinuousOn (Function.uncurry wy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfx : ContinuousOn (Function.uncurry fx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfy : ContinuousOn (Function.uncurry fy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfxx : ContinuousOn (Function.uncurry fxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfyy : ContinuousOn (Function.uncurry fyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfxy : ContinuousOn (Function.uncurry fxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxx : ContinuousOn (Function.uncurry gxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgyy : ContinuousOn (Function.uncurry gyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxy : ContinuousOn (Function.uncurry gxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxxy : ContinuousOn (Function.uncurry gxxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxyy : ContinuousOn (Function.uncurry gxyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hdw_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ w s y) (wx x y) x)
    (hdw_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ w x s) (wy x y) y)
    (hdfx_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fx s y) (fxx x y) x)
    (hdfx_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fx x s) (fxy x y) y)
    (hdfy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fy s y) (fxy x y) x)
    (hdfy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fy x s) (fyy x y) y)
    (hdgyy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gyy s y) (gxyy x y) x)
    (hdgxx_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gxx x s) (gxxy x y) y)
    (hdgxy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gxy s y) (gxxy x y) x)
    (hdgxy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gxy x s) (gxyy x y) y)
    (hw_x0 : ∀ y ∈ Set.Icc 0 L, w 0 y = 0) (hw_xL : ∀ y ∈ Set.Icc 0 L, w L y = 0)
    (hw_y0 : ∀ x ∈ Set.Icc 0 L, w x 0 = 0) (hw_yL : ∀ x ∈ Set.Icc 0 L, w x L = 0) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
      w x y * vkContinuousBracket (fxx x y) (fyy x y) (fxy x y) (gxx x y) (gyy x y) (gxy x y)) =
      -(∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
          (wx x y * (fx x y * gyy x y - fy x y * gxy x y) +
            wy x y * (fy x y * gxx x y - fx x y * gxy x y))) := by
  have hL0 : 0 ≤ L := hL.le
  let P : ℝ → ℝ → ℝ := fun x y ↦ fx x y * gyy x y - fy x y * gxy x y
  let Px : ℝ → ℝ → ℝ := fun x y ↦
    (fxx x y * gyy x y + fx x y * gxyy x y) - (fxy x y * gxy x y + fy x y * gxxy x y)
  let Q : ℝ → ℝ → ℝ := fun x y ↦ fy x y * gxx x y - fx x y * gxy x y
  let Qy : ℝ → ℝ → ℝ := fun x y ↦
    (fyy x y * gxx x y + fy x y * gxxy x y) - (fxy x y * gxy x y + fx x y * gxyy x y)
  have hP_cont : ContinuousOn (fun p : ℝ × ℝ ↦ P p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    (hfx.mul hgyy).sub (hfy.mul hgxy)
  have hPx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Px p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    ((hfxx.mul hgyy).add (hfx.mul hgxyy)).sub ((hfxy.mul hgxy).add (hfy.mul hgxxy))
  have hQ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    (hfy.mul hgxx).sub (hfx.mul hgxy)
  have hQy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Qy p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
    ((hfyy.mul hgxx).add (hfy.mul hgxxy)).sub ((hfxy.mul hgxy).add (hfx.mul hgxyy))
  have hdiv : ∀ x y, vkContinuousBracket (fxx x y) (fyy x y) (fxy x y)
      (gxx x y) (gyy x y) (gxy x y) = Px x y + Qy x y := fun x y ↦ by
    simp only [vkContinuousBracket_def, Px, Qy]; ring
  simp_rw [hdiv, mul_add]
  rw [double_integral_add hL0 (hw.mul hPx_cont) (hw.mul hQy_cont),
    double_integral_add hL0 (hwx.mul hP_cont) (hwy.mul hQ_cont)]
  have hx_ibp :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, w x y * Px x y) =
        -∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, wx x y * P x y := by
    rw [fubini_square hL0 (G := fun x y ↦ w x y * Px x y) (hw.mul hPx_cont),
      fubini_square hL0 (G := fun x y ↦ wx x y * P x y) (hwx.mul hP_cont),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hL0] at hy
    exact ibp_one_dim_zero_bdry hL0
      (intervalIntegral.continuousOn_slice_left hw hy)
      (intervalIntegral.continuousOn_slice_left hP_cont hy)
      (intervalIntegral.continuousOn_slice_left hPx_cont hy)
      (intervalIntegral.continuousOn_slice_left hwx hy)
      (hdw_x y hy)
      (fun x hx ↦ ((hdfx_x y hy x hx).mul (hdgyy_x y hy x hx)).sub
        ((hdfy_x y hy x hx).mul (hdgxy_x y hy x hx)))
      (by simp [hw_x0 y hy]) (by simp [hw_xL y hy])
  have hy_ibp :
      (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, w x y * Qy x y) =
        -∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, wy x y * Q x y := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hL0] at hx
    have hsl : ∀ {F : ℝ → ℝ → ℝ},
        ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 L ×ˢ Set.Icc 0 L) →
        ContinuousOn (fun y ↦ F x y) (Set.Icc 0 L) := fun hF ↦
      hF.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
    exact ibp_one_dim_zero_bdry hL0 (hsl hw) (hsl hQ_cont) (hsl hQy_cont) (hsl hwy)
      (hdw_y x hx)
      (fun y hy ↦ ((hdfy_y x hx y hy).mul (hdgxx_y x hx y hy)).sub
        ((hdfx_y x hx y hy).mul (hdgxy_y x hx y hy)))
      (by simp [hw_y0 x hx]) (by simp [hw_yL x hx])
  linarith

/-- Trilinear integration-by-parts symmetry of the continuous Monge–Ampère / von Kármán bracket on
`[0, L]²` (`0 < L`): for smooth `w, f, g : ℝ → ℝ → ℝ` with `w = 0` and `f = 0` on `∂([0, L]²)`
and equal mixed partial derivatives up to third order,
`∬_{[0, L]²} w ℒ(f, g) = ∬_{[0, L]²} f ℒ(w, g)`. -/
theorem integral_mul_vkContinuousBracket_symm {L : ℝ} (hL : 0 < L)
    {w wx wy wxx wyy wxy f fx fy fxx fyy fxy gxx gyy gxy gxxy gxyy : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwx : ContinuousOn (Function.uncurry wx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwy : ContinuousOn (Function.uncurry wy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwxx : ContinuousOn (Function.uncurry wxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwyy : ContinuousOn (Function.uncurry wyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hwxy : ContinuousOn (Function.uncurry wxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfx : ContinuousOn (Function.uncurry fx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfy : ContinuousOn (Function.uncurry fy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfxx : ContinuousOn (Function.uncurry fxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfyy : ContinuousOn (Function.uncurry fyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hfxy : ContinuousOn (Function.uncurry fxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxx : ContinuousOn (Function.uncurry gxx) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgyy : ContinuousOn (Function.uncurry gyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxy : ContinuousOn (Function.uncurry gxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxxy : ContinuousOn (Function.uncurry gxxy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hgxyy : ContinuousOn (Function.uncurry gxyy) (Set.Icc 0 L ×ˢ Set.Icc 0 L))
    (hdw_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ w s y) (wx x y) x)
    (hdw_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ w x s) (wy x y) y)
    (hdwx_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ wx s y) (wxx x y) x)
    (hdwx_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ wx x s) (wxy x y) y)
    (hdwy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ wy s y) (wxy x y) x)
    (hdwy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ wy x s) (wyy x y) y)
    (hdf_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ f s y) (fx x y) x)
    (hdf_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ f x s) (fy x y) y)
    (hdfx_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fx s y) (fxx x y) x)
    (hdfx_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fx x s) (fxy x y) y)
    (hdfy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fy s y) (fxy x y) x)
    (hdfy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ fy x s) (fyy x y) y)
    (hdgyy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gyy s y) (gxyy x y) x)
    (hdgxx_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gxx x s) (gxxy x y) y)
    (hdgxy_x : ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gxy s y) (gxxy x y) x)
    (hdgxy_y : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L, HasDerivAt (fun s ↦ gxy x s) (gxyy x y) y)
    (hw_x0 : ∀ y ∈ Set.Icc 0 L, w 0 y = 0) (hw_xL : ∀ y ∈ Set.Icc 0 L, w L y = 0)
    (hw_y0 : ∀ x ∈ Set.Icc 0 L, w x 0 = 0) (hw_yL : ∀ x ∈ Set.Icc 0 L, w x L = 0)
    (hf_x0 : ∀ y ∈ Set.Icc 0 L, f 0 y = 0) (hf_xL : ∀ y ∈ Set.Icc 0 L, f L y = 0)
    (hf_y0 : ∀ x ∈ Set.Icc 0 L, f x 0 = 0) (hf_yL : ∀ x ∈ Set.Icc 0 L, f x L = 0) :
    (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
      w x y * vkContinuousBracket (fxx x y) (fyy x y) (fxy x y) (gxx x y) (gyy x y) (gxy x y)) =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
        f x y * vkContinuousBracket (wxx x y) (wyy x y) (wxy x y)
          (gxx x y) (gyy x y) (gxy x y) := by
  have h1 := integral_mul_vkContinuousBracket_div_form hL hw hwx hwy hfx hfy hfxx hfyy hfxy
    hgxx hgyy hgxy hgxxy hgxyy hdw_x hdw_y hdfx_x hdfx_y hdfy_x hdfy_y
    hdgyy_x hdgxx_y hdgxy_x hdgxy_y hw_x0 hw_xL hw_y0 hw_yL
  have h2 := integral_mul_vkContinuousBracket_div_form hL hf hfx hfy hwx hwy hwxx hwyy hwxy
    hgxx hgyy hgxy hgxxy hgxyy hdf_x hdf_y hdwx_x hdwx_y hdwy_x hdwy_y
    hdgyy_x hdgxx_y hdgxy_x hdgxy_y hf_x0 hf_xL hf_y0 hf_yL
  rw [h1, h2]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_congr fun y _ ↦ ?_
  ring

/-- Continuous total energy `H(t)` (eq. (67)) of the dynamic Föppl–von Kármán plate on `[0, L]²`:
`∬_{[0, L]²} ((ρ ξ / 2) (∂_t q)² + (Q / 2) (Δq)² + (1 / (2 E ξ)) (ΔF)²) dx dy`. -/
@[nolint defsWithUnderscore]
noncomputable def vkContinuousEnergy (ρ ξ Q E L : ℝ) (qt lapQ lapF : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
    ((ρ * ξ / 2) * qt x y t ^ 2 + (Q / 2) * lapQ x y t ^ 2 + (1 / (2 * E * ξ)) * lapF x y t ^ 2)

theorem vkContinuousEnergy_def (ρ ξ Q E L : ℝ) (qt lapQ lapF : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    vkContinuousEnergy ρ ξ Q E L qt lapQ lapF t =
      ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
        ((ρ * ξ / 2) * qt x y t ^ 2 + (Q / 2) * lapQ x y t ^ 2 +
          (1 / (2 * E * ξ)) * lapF x y t ^ 2) := by
  rfl

/-- Pointwise non-negativity of `vkContinuousEnergy` for `0 ≤ ρ`, `0 ≤ ξ`, `0 ≤ Q`, `0 ≤ E`, and
`0 ≤ L`. -/
theorem vkContinuousEnergy_nonneg {ρ ξ Q E L : ℝ} (hρ : 0 ≤ ρ) (hξ : 0 ≤ ξ) (hQ : 0 ≤ Q)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (qt lapQ lapF : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ vkContinuousEnergy ρ ξ Q E L qt lapQ lapF t := by
  rw [vkContinuousEnergy_def]
  refine intervalIntegral.integral_nonneg hL fun x _ ↦ ?_
  refine intervalIntegral.integral_nonneg hL fun y _ ↦ ?_
  positivity

/-- Exact continuous-time energy conservation along smooth solutions of the Föppl–von Kármán PDE
system eq. (64) (`ρ ξ q_{tt} = -Q ΔΔq + ℒ(q, F)`, `(2 / (E ξ)) ΔΔF = -ℒ(q, q)`) on
`[0, L]²` (`0 < L`) under simply supported boundary conditions eq. (65) (`q = Δq = 0` and
`F = ΔF = 0` on `∂([0, L]²)`). -/
theorem vkContinuousEnergy_conserved {ρ ξ Q E L : ℝ} (hL : 0 < L)
    {q qt qtt qx qy qxx qyy qxy qxxy qxyy qtx qty qtxx qtyy qtxy
      lapQ lapQx lapQy lapQxx lapQyy
      F Fx Fy Fxx Fyy Fxy
      lapF lapFt lapFtx lapFty lapFtxx lapFtyy : ℝ → ℝ → ℝ → ℝ}
    (hcont : ∀ f ∈ [q, qt, qtt, qx, qy, qxx, qyy, qxy, qxxy, qxyy, qtx, qty, qtxx, qtyy, qtxy,
        lapQ, lapQx, lapQy, lapQxx, lapQyy, F, Fx, Fy, Fxx, Fyy, Fxy,
        lapF, lapFt, lapFtx, lapFty, lapFtxx, lapFtyy],
      Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
    (hqt_t : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ t : ℝ,
      HasDerivAt (fun τ ↦ qt x y τ) (qtt x y t) t)
    (hlapQ_t : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ t : ℝ,
      HasDerivAt (fun τ ↦ lapQ x y τ) (qtxx x y t + qtyy x y t) t)
    (hlapF_t : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ t : ℝ,
      HasDerivAt (fun τ ↦ lapF x y τ) (lapFt x y t) t)
    (hlapF_eq : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ t : ℝ,
      lapF x y t = Fxx x y t + Fyy x y t)
    (hq_x : ∀ t : ℝ, ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L,
      HasDerivAt (fun s ↦ q s y t) (qx x y t) x ∧
        HasDerivAt (fun s ↦ qx s y t) (qxx x y t) x ∧
        HasDerivAt (fun s ↦ qy s y t) (qxy x y t) x ∧
        HasDerivAt (fun s ↦ qyy s y t) (qxyy x y t) x ∧
        HasDerivAt (fun s ↦ qxy s y t) (qxxy x y t) x)
    (hq_y : ∀ t : ℝ, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L,
      HasDerivAt (fun s ↦ q x s t) (qy x y t) y ∧
        HasDerivAt (fun s ↦ qx x s t) (qxy x y t) y ∧
        HasDerivAt (fun s ↦ qy x s t) (qyy x y t) y ∧
        HasDerivAt (fun s ↦ qxx x s t) (qxxy x y t) y ∧
        HasDerivAt (fun s ↦ qxy x s t) (qxyy x y t) y)
    (hqt_x : ∀ t : ℝ, ∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L,
      HasDerivAt (fun s ↦ qt s y t) (qtx x y t) x ∧
        HasDerivAt (fun s ↦ qtx s y t) (qtxx x y t) x ∧
        HasDerivAt (fun s ↦ qty s y t) (qtxy x y t) x)
    (hqt_y : ∀ t : ℝ, ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L,
      HasDerivAt (fun s ↦ qt x s t) (qty x y t) y ∧
        HasDerivAt (fun s ↦ qtx x s t) (qtxy x y t) y ∧
        HasDerivAt (fun s ↦ qty x s t) (qtyy x y t) y)
    (hlapQ_xy : ∀ t : ℝ,
      (∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L,
        HasDerivAt (fun s ↦ lapQ s y t) (lapQx x y t) x ∧
          HasDerivAt (fun s ↦ lapQx s y t) (lapQxx x y t) x) ∧
      (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L,
        HasDerivAt (fun s ↦ lapQ x s t) (lapQy x y t) y ∧
          HasDerivAt (fun s ↦ lapQy x s t) (lapQyy x y t) y))
    (hF_xy : ∀ t : ℝ,
      (∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L,
        HasDerivAt (fun s ↦ F s y t) (Fx x y t) x ∧
          HasDerivAt (fun s ↦ Fx s y t) (Fxx x y t) x ∧
          HasDerivAt (fun s ↦ Fy s y t) (Fxy x y t) x) ∧
      (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L,
        HasDerivAt (fun s ↦ F x s t) (Fy x y t) y ∧
          HasDerivAt (fun s ↦ Fx x s t) (Fxy x y t) y ∧
          HasDerivAt (fun s ↦ Fy x s t) (Fyy x y t) y))
    (hlapFt_xy : ∀ t : ℝ,
      (∀ y ∈ Set.Icc 0 L, ∀ x ∈ Set.Ioo 0 L,
        HasDerivAt (fun s ↦ lapFt s y t) (lapFtx x y t) x ∧
          HasDerivAt (fun s ↦ lapFtx s y t) (lapFtxx x y t) x) ∧
      (∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Ioo 0 L,
        HasDerivAt (fun s ↦ lapFt x s t) (lapFty x y t) y ∧
          HasDerivAt (fun s ↦ lapFty x s t) (lapFtyy x y t) y))
    (hpde_q : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ t : ℝ,
      ρ * ξ * qtt x y t = -Q * (lapQxx x y t + lapQyy x y t) +
        vkContinuousBracket (qxx x y t) (qyy x y t) (qxy x y t)
          (Fxx x y t) (Fyy x y t) (Fxy x y t))
    (hpde_Ft : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ t : ℝ,
      (1 / (E * ξ)) * (lapFtxx x y t + lapFtyy x y t) =
        -vkContinuousBracket (qtxx x y t) (qtyy x y t) (qtxy x y t)
          (qxx x y t) (qyy x y t) (qxy x y t))
    (hbc : ∀ t : ℝ, ∀ f ∈ [q, qt, lapQ, F, lapF, lapFt],
      (∀ y ∈ Set.Icc 0 L, f 0 y t = 0 ∧ f L y t = 0) ∧
        (∀ x ∈ Set.Icc 0 L, f x 0 t = 0 ∧ f x L t = 0))
    (t : ℝ) :
    vkContinuousEnergy ρ ξ Q E L qt lapQ lapF t =
      vkContinuousEnergy ρ ξ Q E L qt lapQ lapF 0 := by
  have hL0 : 0 ≤ L := hL.le
  have hc (f) (hf : f ∈ [q, qt, qtt, qx, qy, qxx, qyy, qxy, qxxy, qxyy, qtx, qty, qtxx, qtyy,
      qtxy, lapQ, lapQx, lapQy, lapQxx, lapQyy, F, Fx, Fy, Fxx, Fyy, Fxy,
      lapF, lapFt, lapFtx, lapFty, lapFtxx, lapFtyy]) :
      Continuous fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2 := hcont f hf
  have hqt_c := hc qt (by simp)
  have hqtt_c := hc qtt (by simp)
  have hlapQ_c := hc lapQ (by simp)
  have hqtxx_c := hc qtxx (by simp)
  have hqtyy_c := hc qtyy (by simp)
  have hlapF_c := hc lapF (by simp)
  have hlapFt_c := hc lapFt (by simp)
  let dens : ℝ → ℝ → ℝ → ℝ := fun x y τ ↦
    (ρ * ξ / 2) * qt x y τ ^ 2 + (Q / 2) * lapQ x y τ ^ 2 + (1 / (2 * E * ξ)) * lapF x y τ ^ 2
  let dens_t : ℝ → ℝ → ℝ → ℝ := fun x y τ ↦
    ρ * ξ * (qt x y τ * qtt x y τ) + Q * (lapQ x y τ * (qtxx x y τ + qtyy x y τ)) +
      (1 / (E * ξ)) * (lapF x y τ * lapFt x y τ)
  have hdens_c : Continuous fun p : ℝ × ℝ × ℝ ↦ dens p.1 p.2.1 p.2.2 :=
    ((continuous_const.mul (hqt_c.pow 2)).add (continuous_const.mul (hlapQ_c.pow 2))).add
      (continuous_const.mul (hlapF_c.pow 2))
  have hdens_t_c : Continuous fun p : ℝ × ℝ × ℝ ↦ dens_t p.1 p.2.1 p.2.2 :=
    ((continuous_const.mul (hqt_c.mul hqtt_c)).add
      (continuous_const.mul (hlapQ_c.mul (hqtxx_c.add hqtyy_c)))).add
      (continuous_const.mul (hlapF_c.mul hlapFt_c))
  let innerI : ℝ → ℝ → ℝ := fun x τ ↦ ∫ y in (0 : ℝ)..L, dens x y τ
  let innerIt : ℝ → ℝ → ℝ := fun x τ ↦ ∫ y in (0 : ℝ)..L, dens_t x y τ
  have hinnerI_cont : Continuous (Function.uncurry innerI) := by
    change Continuous fun xt : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..L, dens xt.1 y xt.2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (xt : ℝ × ℝ) y ↦ dens xt.1 y xt.2)
      (hdens_c.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))) 0 L
  have hinnerIt_cont : Continuous (Function.uncurry innerIt) := by
    change Continuous fun xt : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..L, dens_t xt.1 y xt.2
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (xt : ℝ × ℝ) y ↦ dens_t xt.1 y xt.2)
      (hdens_t_c.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))) 0 L
  have hdens_deriv : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, ∀ τ : ℝ,
      HasDerivAt (fun s ↦ dens x y s) (dens_t x y τ) τ := fun x hx y hy τ ↦ by
    have h1 : HasDerivAt (fun s ↦ (ρ * ξ / 2) * qt x y s ^ 2)
        (ρ * ξ * (qt x y τ * qtt x y τ)) τ :=
      (((hqt_t x hx y hy τ).pow 2).const_mul (ρ * ξ / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ (Q / 2) * lapQ x y s ^ 2)
        (Q * (lapQ x y τ * (qtxx x y τ + qtyy x y τ))) τ :=
      (((hlapQ_t x hx y hy τ).pow 2).const_mul (Q / 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s ↦ (1 / (2 * E * ξ)) * lapF x y s ^ 2)
        ((1 / (E * ξ)) * (lapF x y τ * lapFt x y τ)) τ :=
      (((hlapF_t x hx y hy τ).pow 2).const_mul (1 / (2 * E * ξ))).congr_deriv (by ring)
    exact (h1.add h2).add h3
  have hinner_deriv : ∀ x ∈ Set.Icc 0 L, ∀ τ : ℝ,
      HasDerivAt (fun s ↦ innerI x s) (innerIt x τ) τ := fun x hx τ ↦ by
    have hF_y : Continuous (Function.uncurry fun y s ↦ dens x y s) :=
      hdens_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    have hFt_y : Continuous (Function.uncurry fun y s ↦ dens_t x y s) :=
      hdens_t_c.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := fun y s ↦ dens x y s) (Ft := fun y s ↦ dens_t x y s)
      (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ L) (A := 0) (B := L) (δ := 1) (t₀ := τ)
      (r' := 0) (s' := 0) zero_lt_one hF_y.continuousOn hFt_y.continuousOn
      (fun y hy s _ ↦ hdens_deriv x hx y hy s)
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, hL0⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨hL0, le_rfl⟩)
      (hasDerivAt_const τ (0 : ℝ)) (hasDerivAt_const τ L)
    exact hleib.congr_deriv (by simp [innerIt])
  have hH_deriv : ∀ t₀ : ℝ, HasDerivAt (vkContinuousEnergy ρ ξ Q E L qt lapQ lapF) 0 t₀ := by
    intro t₀
    have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
      (F := innerI) (Ft := innerIt) (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ L)
      (A := 0) (B := L) (δ := 1) (t₀ := t₀) (r' := 0) (s' := 0) zero_lt_one
      hinnerI_cont.continuousOn hinnerIt_cont.continuousOn
      (fun x hx τ _ ↦ hinner_deriv x hx τ)
      (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, hL0⟩)
      (Filter.Eventually.of_forall fun _ ↦ ⟨hL0, le_rfl⟩)
      (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ L)
    have hslice (f) (hf : f ∈ [q, qt, qtt, qx, qy, qxx, qyy, qxy, qxxy, qxyy, qtx, qty, qtxx,
        qtyy, qtxy, lapQ, lapQx, lapQy, lapQxx, lapQyy, F, Fx, Fy, Fxx, Fyy, Fxy,
        lapF, lapFt, lapFtx, lapFty, lapFtxx, lapFtyy]) :
        ContinuousOn (Function.uncurry fun x y ↦ f x y t₀) (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
      ((hc f hf).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn
    have hgreen_Q := integral_laplacian_mul_eq_of_zero_bdry hL
      (u := fun x y ↦ lapQ x y t₀) (ux := fun x y ↦ lapQx x y t₀) (uy := fun x y ↦ lapQy x y t₀)
      (uxx := fun x y ↦ lapQxx x y t₀) (uyy := fun x y ↦ lapQyy x y t₀)
      (φ := fun x y ↦ qt x y t₀) (φx := fun x y ↦ qtx x y t₀) (φy := fun x y ↦ qty x y t₀)
      (φxx := fun x y ↦ qtxx x y t₀) (φyy := fun x y ↦ qtyy x y t₀)
      (hslice lapQ (by simp)) (hslice lapQx (by simp)) (hslice lapQy (by simp))
      (hslice lapQxx (by simp)) (hslice lapQyy (by simp))
      (hslice qt (by simp)) (hslice qtx (by simp)) (hslice qty (by simp))
      (hslice qtxx (by simp)) (hslice qtyy (by simp))
      (fun y hy x hx ↦ ((hlapQ_xy t₀).1 y hy x hx).1)
      (fun y hy x hx ↦ ((hlapQ_xy t₀).1 y hy x hx).2)
      (fun x hx y hy ↦ ((hlapQ_xy t₀).2 x hx y hy).1)
      (fun x hx y hy ↦ ((hlapQ_xy t₀).2 x hx y hy).2)
      (fun y hy x hx ↦ (hqt_x t₀ y hy x hx).1) (fun y hy x hx ↦ (hqt_x t₀ y hy x hx).2.1)
      (fun x hx y hy ↦ (hqt_y t₀ x hx y hy).1) (fun x hx y hy ↦ (hqt_y t₀ x hx y hy).2.2)
      (fun y hy ↦ ((hbc t₀ lapQ (by simp)).1 y hy).1)
      (fun y hy ↦ ((hbc t₀ lapQ (by simp)).1 y hy).2)
      (fun x hx ↦ ((hbc t₀ lapQ (by simp)).2 x hx).1)
      (fun x hx ↦ ((hbc t₀ lapQ (by simp)).2 x hx).2)
      (fun y hy ↦ ((hbc t₀ qt (by simp)).1 y hy).1)
      (fun y hy ↦ ((hbc t₀ qt (by simp)).1 y hy).2)
      (fun x hx ↦ ((hbc t₀ qt (by simp)).2 x hx).1)
      (fun x hx ↦ ((hbc t₀ qt (by simp)).2 x hx).2)
    have hgreen_F1 := integral_laplacian_mul_eq_of_zero_bdry hL
      (u := fun x y ↦ lapFt x y t₀) (ux := fun x y ↦ lapFtx x y t₀)
      (uy := fun x y ↦ lapFty x y t₀) (uxx := fun x y ↦ lapFtxx x y t₀)
      (uyy := fun x y ↦ lapFtyy x y t₀)
      (φ := fun x y ↦ F x y t₀) (φx := fun x y ↦ Fx x y t₀) (φy := fun x y ↦ Fy x y t₀)
      (φxx := fun x y ↦ Fxx x y t₀) (φyy := fun x y ↦ Fyy x y t₀)
      (hslice lapFt (by simp)) (hslice lapFtx (by simp)) (hslice lapFty (by simp))
      (hslice lapFtxx (by simp)) (hslice lapFtyy (by simp))
      (hslice F (by simp)) (hslice Fx (by simp)) (hslice Fy (by simp))
      (hslice Fxx (by simp)) (hslice Fyy (by simp))
      (fun y hy x hx ↦ ((hlapFt_xy t₀).1 y hy x hx).1)
      (fun y hy x hx ↦ ((hlapFt_xy t₀).1 y hy x hx).2)
      (fun x hx y hy ↦ ((hlapFt_xy t₀).2 x hx y hy).1)
      (fun x hx y hy ↦ ((hlapFt_xy t₀).2 x hx y hy).2)
      (fun y hy x hx ↦ ((hF_xy t₀).1 y hy x hx).1)
      (fun y hy x hx ↦ ((hF_xy t₀).1 y hy x hx).2.1)
      (fun x hx y hy ↦ ((hF_xy t₀).2 x hx y hy).1)
      (fun x hx y hy ↦ ((hF_xy t₀).2 x hx y hy).2.2)
      (fun y hy ↦ ((hbc t₀ lapFt (by simp)).1 y hy).1)
      (fun y hy ↦ ((hbc t₀ lapFt (by simp)).1 y hy).2)
      (fun x hx ↦ ((hbc t₀ lapFt (by simp)).2 x hx).1)
      (fun x hx ↦ ((hbc t₀ lapFt (by simp)).2 x hx).2)
      (fun y hy ↦ ((hbc t₀ F (by simp)).1 y hy).1)
      (fun y hy ↦ ((hbc t₀ F (by simp)).1 y hy).2)
      (fun x hx ↦ ((hbc t₀ F (by simp)).2 x hx).1)
      (fun x hx ↦ ((hbc t₀ F (by simp)).2 x hx).2)
    have htrilin := integral_mul_vkContinuousBracket_symm hL
      (w := fun x y ↦ qt x y t₀) (wx := fun x y ↦ qtx x y t₀) (wy := fun x y ↦ qty x y t₀)
      (wxx := fun x y ↦ qtxx x y t₀) (wyy := fun x y ↦ qtyy x y t₀) (wxy := fun x y ↦ qtxy x y t₀)
      (f := fun x y ↦ F x y t₀) (fx := fun x y ↦ Fx x y t₀) (fy := fun x y ↦ Fy x y t₀)
      (fxx := fun x y ↦ Fxx x y t₀) (fyy := fun x y ↦ Fyy x y t₀) (fxy := fun x y ↦ Fxy x y t₀)
      (gxx := fun x y ↦ qxx x y t₀) (gyy := fun x y ↦ qyy x y t₀) (gxy := fun x y ↦ qxy x y t₀)
      (gxxy := fun x y ↦ qxxy x y t₀) (gxyy := fun x y ↦ qxyy x y t₀)
      (hslice qt (by simp)) (hslice qtx (by simp)) (hslice qty (by simp))
      (hslice qtxx (by simp)) (hslice qtyy (by simp)) (hslice qtxy (by simp))
      (hslice F (by simp)) (hslice Fx (by simp)) (hslice Fy (by simp))
      (hslice Fxx (by simp)) (hslice Fyy (by simp)) (hslice Fxy (by simp))
      (hslice qxx (by simp)) (hslice qyy (by simp)) (hslice qxy (by simp))
      (hslice qxxy (by simp)) (hslice qxyy (by simp))
      (fun y hy x hx ↦ (hqt_x t₀ y hy x hx).1) (fun x hx y hy ↦ (hqt_y t₀ x hx y hy).1)
      (fun y hy x hx ↦ (hqt_x t₀ y hy x hx).2.1) (fun x hx y hy ↦ (hqt_y t₀ x hx y hy).2.1)
      (fun y hy x hx ↦ (hqt_x t₀ y hy x hx).2.2) (fun x hx y hy ↦ (hqt_y t₀ x hx y hy).2.2)
      (fun y hy x hx ↦ ((hF_xy t₀).1 y hy x hx).1)
      (fun x hx y hy ↦ ((hF_xy t₀).2 x hx y hy).1)
      (fun y hy x hx ↦ ((hF_xy t₀).1 y hy x hx).2.1)
      (fun x hx y hy ↦ ((hF_xy t₀).2 x hx y hy).2.1)
      (fun y hy x hx ↦ ((hF_xy t₀).1 y hy x hx).2.2)
      (fun x hx y hy ↦ ((hF_xy t₀).2 x hx y hy).2.2)
      (fun y hy x hx ↦ (hq_x t₀ y hy x hx).2.2.2.1)
      (fun x hx y hy ↦ (hq_y t₀ x hx y hy).2.2.2.1)
      (fun y hy x hx ↦ (hq_x t₀ y hy x hx).2.2.2.2)
      (fun x hx y hy ↦ (hq_y t₀ x hx y hy).2.2.2.2)
      (fun y hy ↦ ((hbc t₀ qt (by simp)).1 y hy).1)
      (fun y hy ↦ ((hbc t₀ qt (by simp)).1 y hy).2)
      (fun x hx ↦ ((hbc t₀ qt (by simp)).2 x hx).1)
      (fun x hx ↦ ((hbc t₀ qt (by simp)).2 x hx).2)
      (fun y hy ↦ ((hbc t₀ F (by simp)).1 y hy).1)
      (fun y hy ↦ ((hbc t₀ F (by simp)).1 y hy).2)
      (fun x hx ↦ ((hbc t₀ F (by simp)).2 x hx).1)
      (fun x hx ↦ ((hbc t₀ F (by simp)).2 x hx).2)
    have hsplit1 := double_integral_add hL0
      (G₁ := fun x y ↦ ρ * ξ * (qt x y t₀ * qtt x y t₀) +
        Q * (lapQ x y t₀ * (qtxx x y t₀ + qtyy x y t₀)))
      (G₂ := fun x y ↦ (1 / (E * ξ)) * (lapF x y t₀ * lapFt x y t₀))
      (((continuousOn_const.mul ((hslice qt (by simp)).mul (hslice qtt (by simp)))).add
        (continuousOn_const.mul ((hslice lapQ (by simp)).mul
          ((hslice qtxx (by simp)).add (hslice qtyy (by simp)))))))
      (continuousOn_const.mul ((hslice lapF (by simp)).mul (hslice lapFt (by simp))))
    have hsplit2 := double_integral_add hL0
      (G₁ := fun x y ↦ ρ * ξ * (qt x y t₀ * qtt x y t₀))
      (G₂ := fun x y ↦ Q * (lapQ x y t₀ * (qtxx x y t₀ + qtyy x y t₀)))
      (continuousOn_const.mul ((hslice qt (by simp)).mul (hslice qtt (by simp))))
      (continuousOn_const.mul ((hslice lapQ (by simp)).mul
        ((hslice qtxx (by simp)).add (hslice qtyy (by simp)))))
    have hterm_kin :
        (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, ρ * ξ * (qt x y t₀ * qtt x y t₀)) =
          -(Q * ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
              (lapQxx x y t₀ + lapQyy x y t₀) * qt x y t₀) +
            ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
              qt x y t₀ * vkContinuousBracket (Fxx x y t₀) (Fyy x y t₀) (Fxy x y t₀)
                (qxx x y t₀) (qyy x y t₀) (qxy x y t₀) := by
      have hcA : ContinuousOn (fun p : ℝ × ℝ ↦
          -Q * ((lapQxx p.1 p.2 t₀ + lapQyy p.1 p.2 t₀) * qt p.1 p.2 t₀))
          (Set.Icc 0 L ×ˢ Set.Icc 0 L) :=
        continuousOn_const.mul (((hslice lapQxx (by simp)).add (hslice lapQyy (by simp))).mul
          (hslice qt (by simp)))
      have hcB : ContinuousOn (fun p : ℝ × ℝ ↦
          qt p.1 p.2 t₀ * vkContinuousBracket (Fxx p.1 p.2 t₀) (Fyy p.1 p.2 t₀)
            (Fxy p.1 p.2 t₀) (qxx p.1 p.2 t₀) (qyy p.1 p.2 t₀) (qxy p.1 p.2 t₀))
          (Set.Icc 0 L ×ˢ Set.Icc 0 L) := by
        simp only [vkContinuousBracket_def, mul_assoc]
        exact (hslice qt (by simp)).mul
          ((((hslice Fxx (by simp)).mul (hslice qyy (by simp))).add
            ((hslice Fyy (by simp)).mul (hslice qxx (by simp)))).sub
            (continuousOn_const.mul ((hslice Fxy (by simp)).mul (hslice qxy (by simp)))))
      have heq_in :
          (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L, ρ * ξ * (qt x y t₀ * qtt x y t₀)) =
            ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
              (-Q * ((lapQxx x y t₀ + lapQyy x y t₀) * qt x y t₀) +
                qt x y t₀ * vkContinuousBracket (Fxx x y t₀) (Fyy x y t₀) (Fxy x y t₀)
                  (qxx x y t₀) (qyy x y t₀) (qxy x y t₀)) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hL0] at hx
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hL0] at hy
        have hp := hpde_q x hx y hy t₀
        rw [vkContinuousBracket_symm (qxx x y t₀) (qyy x y t₀) (qxy x y t₀)] at hp
        calc ρ * ξ * (qt x y t₀ * qtt x y t₀) = qt x y t₀ * (ρ * ξ * qtt x y t₀) := by ring
          _ = _ := by rw [hp]; ring
      rw [heq_in, double_integral_add hL0
        (G₁ := fun x y ↦ -Q * ((lapQxx x y t₀ + lapQyy x y t₀) * qt x y t₀))
        (G₂ := fun x y ↦ qt x y t₀ * vkContinuousBracket (Fxx x y t₀) (Fyy x y t₀)
          (Fxy x y t₀) (qxx x y t₀) (qyy x y t₀) (qxy x y t₀)) hcA hcB]
      congr 1
      simp_rw [neg_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    have hterm_Q :
        (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
          Q * (lapQ x y t₀ * (qtxx x y t₀ + qtyy x y t₀))) =
          Q * ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
            (lapQxx x y t₀ + lapQyy x y t₀) * qt x y t₀ := by
      simp_rw [intervalIntegral.integral_const_mul]
      rw [hgreen_Q]
    have hterm_F :
        (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
          (1 / (E * ξ)) * (lapF x y t₀ * lapFt x y t₀)) =
          -∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
            F x y t₀ * vkContinuousBracket (qtxx x y t₀) (qtyy x y t₀) (qtxy x y t₀)
              (qxx x y t₀) (qyy x y t₀) (qxy x y t₀) := by
      have heq1 :
          (∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
            (1 / (E * ξ)) * (lapF x y t₀ * lapFt x y t₀)) =
            (1 / (E * ξ)) * ∫ x in (0 : ℝ)..L, ∫ y in (0 : ℝ)..L,
              lapFt x y t₀ * (Fxx x y t₀ + Fyy x y t₀) := by
        simp_rw [intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hL0] at hx
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hL0] at hy
        rw [hlapF_eq x hx y hy t₀]; ring
      rw [heq1, hgreen_F1]
      simp_rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL0] at hx
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hL0] at hy
      have hp := hpde_Ft x hx y hy t₀
      calc (1 / (E * ξ)) * ((lapFtxx x y t₀ + lapFtyy x y t₀) * F x y t₀)
          = F x y t₀ * ((1 / (E * ξ)) * (lapFtxx x y t₀ + lapFtyy x y t₀)) := by ring
        _ = _ := by rw [hp]; ring
    have hint_zero : (∫ x in (0 : ℝ)..L, innerIt x t₀) = 0 := by
      dsimp only [innerIt, dens_t]
      rw [hsplit1, hsplit2, hterm_kin, hterm_Q, hterm_F, htrilin]
      ring
    refine hleib.congr_deriv ?_
    rw [mul_zero, mul_zero, sub_self, zero_add, hint_zero]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hH_deriv s).differentiableAt)
    (fun s ↦ (hH_deriv s).deriv) t 0

/-- Lowest linear simply supported mode shape eq. (77) on `[0, L]²`:
`q₀(x, y) = α ξ sin(π x / L) sin(π y / L)`. -/
@[nolint defsWithUnderscore]
noncomputable def vkInitialMode (α ξ L x y : ℝ) : ℝ :=
  α * ξ * Real.sin (Real.pi * x / L) * Real.sin (Real.pi * y / L)

theorem vkInitialMode_def (α ξ L x y : ℝ) :
    vkInitialMode α ξ L x y =
      α * ξ * Real.sin (Real.pi * x / L) * Real.sin (Real.pi * y / L) := by
  rfl

@[simp] theorem vkInitialMode_x_zero (α ξ L y : ℝ) :
    vkInitialMode α ξ L 0 y = 0 := by simp [vkInitialMode_def]

@[simp] theorem vkInitialMode_y_zero (α ξ L x : ℝ) :
    vkInitialMode α ξ L x 0 = 0 := by simp [vkInitialMode_def]

@[simp] theorem vkInitialMode_x_right (α ξ : ℝ) {L : ℝ} (hL : L ≠ 0) (y : ℝ) :
    vkInitialMode α ξ L L y = 0 := by
  rw [vkInitialMode_def, mul_div_cancel_right₀ _ hL, Real.sin_pi, mul_zero, zero_mul]

@[simp] theorem vkInitialMode_y_right (α ξ : ℝ) {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    vkInitialMode α ξ L x L = 0 := by
  rw [vkInitialMode_def, mul_div_cancel_right₀ _ hL, Real.sin_pi, mul_zero]

/-- Exact Laplacian eigenfunction identity `Δ q₀ = -2 (π / L)² q₀` for `vkInitialMode`. -/
theorem hasDerivAt_vkInitialMode_laplacian (α ξ L x y : ℝ) :
    let kL : ℝ := Real.pi / L
    HasDerivAt (fun s ↦ vkInitialMode α ξ L s y)
        (α * ξ * kL * Real.cos (Real.pi * x / L) * Real.sin (Real.pi * y / L)) x ∧
      HasDerivAt (fun s ↦ α * ξ * kL * Real.cos (Real.pi * s / L) * Real.sin (Real.pi * y / L))
        (-(kL ^ 2) * vkInitialMode α ξ L x y) x ∧
      HasDerivAt (fun s ↦ vkInitialMode α ξ L x s)
        (α * ξ * kL * Real.sin (Real.pi * x / L) * Real.cos (Real.pi * y / L)) y ∧
      HasDerivAt (fun s ↦ α * ξ * kL * Real.sin (Real.pi * x / L) * Real.cos (Real.pi * s / L))
        (-(kL ^ 2) * vkInitialMode α ξ L x y) y ∧
      (-(kL ^ 2) * vkInitialMode α ξ L x y + -(kL ^ 2) * vkInitialMode α ξ L x y =
        -2 * (Real.pi / L) ^ 2 * vkInitialMode α ξ L x y) := by
  intro kL
  have harg_x : HasDerivAt (fun s : ℝ ↦ Real.pi * s / L) kL x := by
    refine (((hasDerivAt_id x).const_mul Real.pi).div_const L).congr_deriv ?_
    dsimp [kL]; ring
  have harg_y : HasDerivAt (fun s : ℝ ↦ Real.pi * s / L) kL y := by
    refine (((hasDerivAt_id y).const_mul Real.pi).div_const L).congr_deriv ?_
    dsimp [kL]; ring
  refine ⟨?_, ?_, ?_, ?_, by ring⟩
  · simpa only [vkInitialMode_def] using
      (((harg_x.sin).const_mul (α * ξ)).mul_const (Real.sin (Real.pi * y / L))).congr_deriv
        (by ring)
  · exact (((harg_x.cos).const_mul (α * ξ * kL)).mul_const
      (Real.sin (Real.pi * y / L))).congr_deriv (by simp only [vkInitialMode_def]; ring)
  · simpa only [vkInitialMode_def] using
      ((harg_y.sin).const_mul (α * ξ * Real.sin (Real.pi * x / L))).congr_deriv (by ring)
  · exact ((harg_y.cos).const_mul (α * ξ * kL * Real.sin (Real.pi * x / L))).congr_deriv
      (by simp only [vkInitialMode_def]; ring)

end ContinuousPlate

/-! ### 2. Semi-Discrete 2D Operators and 6-Term Centered Bracket -/

section SemiDiscreteBracket

/-- Zero-extended 2D interior grid function on `ℤ × ℤ` representing simply supported Dirichlet
boundary conditions outside `{0, …, m - 1} × {0, …, m - 1}`. -/
@[nolint defsWithUnderscore]
def vkExtGrid (m : ℕ) (u : Fin m × Fin m → ℝ) (p : ℤ × ℤ) : ℝ :=
  if h : 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m then
    u (⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩)
  else 0

theorem vkExtGrid_def (m : ℕ) (u : Fin m × Fin m → ℝ) (p : ℤ × ℤ) :
    vkExtGrid m u p =
      if h : 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m then
        u (⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩)
      else 0 := by
  rfl

@[simp] theorem vkExtGrid_coe (m : ℕ) (u : Fin m × Fin m → ℝ) (p : Fin m × Fin m) :
    vkExtGrid m u (p.1, p.2) = u p := by
  have hp : (0 : ℤ) ≤ p.1.1 ∧ (p.1.1 : ℤ) < m ∧ (0 : ℤ) ≤ p.2.1 ∧ (p.2.1 : ℤ) < m :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt,
      Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩
  rw [vkExtGrid_def, dite_eq_left_of_eq_true (eq_true hp)]
  rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rfl

theorem vkExtGrid_eq_zero_of_not_mem (m : ℕ) (u : Fin m × Fin m → ℝ) {p : ℤ × ℤ}
    (hp : ¬(0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m)) :
    vkExtGrid m u p = 0 := by
  rw [vkExtGrid_def, dite_eq_right_of_eq_false (eq_false hp)]

@[simp] theorem vkExtGrid_zero (m : ℕ) : vkExtGrid m 0 = 0 := by
  funext p; simp [vkExtGrid_def]

theorem vkExtGrid_add (m : ℕ) (u v : Fin m × Fin m → ℝ) :
    vkExtGrid m (u + v) = vkExtGrid m u + vkExtGrid m v := by
  funext p; by_cases hp : 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m <;> simp [vkExtGrid_def, hp]

theorem vkExtGrid_smul (m : ℕ) (c : ℝ) (u : Fin m × Fin m → ℝ) :
    vkExtGrid m (c • u) = c • vkExtGrid m u := by
  funext p
  by_cases hp : 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m <;> simp [vkExtGrid_def, hp, mul_zero]

/-- Forward first-order difference operator `D_{x+}` on `ℤ × ℤ → ℝ` (eq. (68)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDxPlus (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (U (p.1 + 1, p.2) - U p) / h

theorem vkDxPlus_def (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDxPlus h U p = (U (p.1 + 1, p.2) - U p) / h := by rfl

/-- Backward first-order difference operator `D_{x-}` on `ℤ × ℤ → ℝ` (eq. (68)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDxMinus (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (U p - U (p.1 - 1, p.2)) / h

theorem vkDxMinus_def (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDxMinus h U p = (U p - U (p.1 - 1, p.2)) / h := by rfl

/-- Forward first-order difference operator `D_{y+}` on `ℤ × ℤ → ℝ` (eq. (68)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDyPlus (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (U (p.1, p.2 + 1) - U p) / h

theorem vkDyPlus_def (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDyPlus h U p = (U (p.1, p.2 + 1) - U p) / h := by rfl

/-- Backward first-order difference operator `D_{y-}` on `ℤ × ℤ → ℝ` (eq. (68)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDyMinus (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (U p - U (p.1, p.2 - 1)) / h

theorem vkDyMinus_def (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDyMinus h U p = (U p - U (p.1, p.2 - 1)) / h := by rfl

/-- Five-point centered 2D discrete Laplacian `D_Δ = D_{x+} D_{x-} + D_{y+} D_{y-}` (eq. (69)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDiscreteLaplacian (h : ℝ) (U : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  vkDxPlus h (vkDxMinus h U) + vkDyPlus h (vkDyMinus h U)

theorem vkDiscreteLaplacian_def (h : ℝ) (U : ℤ × ℤ → ℝ) :
    vkDiscreteLaplacian h U = vkDxPlus h (vkDxMinus h U) + vkDyPlus h (vkDyMinus h U) := by rfl

@[simp] theorem vkDiscreteLaplacian_apply (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDiscreteLaplacian h U p =
      vkDxPlus h (vkDxMinus h U) p + vkDyPlus h (vkDyMinus h U) p := by rfl

/-- Centered 2D discrete biharmonic operator `D_{ΔΔ} = D_Δ D_Δ` (eq. (69)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDiscreteBiharmonic (h : ℝ) (U : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ :=
  vkDiscreteLaplacian h (vkDiscreteLaplacian h U)

theorem vkDiscreteBiharmonic_def (h : ℝ) (U : ℤ × ℤ → ℝ) :
    vkDiscreteBiharmonic h U = vkDiscreteLaplacian h (vkDiscreteLaplacian h U) := by rfl

/-- Six-term centered discrete Monge–Ampère / von Kármán bracket `ℓ(f, g)` (eq. (71)). -/
@[nolint defsWithUnderscore]
noncomputable def vkDiscreteBracket (h : ℝ) (f g : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  vkDxPlus h (vkDxMinus h f) p * vkDyPlus h (vkDyMinus h g) p +
    vkDyPlus h (vkDyMinus h f) p * vkDxPlus h (vkDxMinus h g) p -
    (1 / 2) * vkDxPlus h (vkDyPlus h f) p * vkDxPlus h (vkDyPlus h g) p -
    (1 / 2) * vkDxPlus h (vkDyMinus h f) p * vkDxPlus h (vkDyMinus h g) p -
    (1 / 2) * vkDxMinus h (vkDyPlus h f) p * vkDxMinus h (vkDyPlus h g) p -
    (1 / 2) * vkDxMinus h (vkDyMinus h f) p * vkDxMinus h (vkDyMinus h g) p

theorem vkDiscreteBracket_def (h : ℝ) (f g : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDiscreteBracket h f g p =
      vkDxPlus h (vkDxMinus h f) p * vkDyPlus h (vkDyMinus h g) p +
        vkDyPlus h (vkDyMinus h f) p * vkDxPlus h (vkDxMinus h g) p -
        (1 / 2) * vkDxPlus h (vkDyPlus h f) p * vkDxPlus h (vkDyPlus h g) p -
        (1 / 2) * vkDxPlus h (vkDyMinus h f) p * vkDxPlus h (vkDyMinus h g) p -
        (1 / 2) * vkDxMinus h (vkDyPlus h f) p * vkDxMinus h (vkDyPlus h g) p -
        (1 / 2) * vkDxMinus h (vkDyMinus h f) p * vkDxMinus h (vkDyMinus h g) p := by
  rfl

/-- Symmetry `ℓ(f, g) = ℓ(g, f)` of the 6-term centered discrete von Kármán bracket. -/
theorem vkDiscreteBracket_symm (h : ℝ) (f g : ℤ × ℤ → ℝ) :
    vkDiscreteBracket h f g = vkDiscreteBracket h g f := by
  funext p; rw [vkDiscreteBracket_def, vkDiscreteBracket_def]; ring

/-- Left linearity of `vkDiscreteBracket h` in `f`. -/
theorem vkDiscreteBracket_linear_left (h a b : ℝ) (f₁ f₂ g : ℤ × ℤ → ℝ) :
    vkDiscreteBracket h (a • f₁ + b • f₂) g =
      a • vkDiscreteBracket h f₁ g + b • vkDiscreteBracket h f₂ g := by
  funext p
  simp only [vkDiscreteBracket_def, vkDxPlus_def, vkDxMinus_def, vkDyPlus_def, vkDyMinus_def,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Right linearity of `vkDiscreteBracket h` in `g`. -/
theorem vkDiscreteBracket_linear_right (h a b : ℝ) (f g₁ g₂ : ℤ × ℤ → ℝ) :
    vkDiscreteBracket h f (a • g₁ + b • g₂) =
      a • vkDiscreteBracket h f g₁ + b • vkDiscreteBracket h f g₂ := by
  rw [vkDiscreteBracket_symm, vkDiscreteBracket_linear_left,
    vkDiscreteBracket_symm h g₁, vkDiscreteBracket_symm h g₂]

@[simp] theorem vkDiscreteBracket_zero_left (h : ℝ) (g : ℤ × ℤ → ℝ) :
    vkDiscreteBracket h 0 g = 0 := by
  have h0 : (0 : ℤ × ℤ → ℝ) = (0 : ℝ) • (0 : ℤ × ℤ → ℝ) + (0 : ℝ) • (0 : ℤ × ℤ → ℝ) := by simp
  conv_lhs => rw [h0]
  rw [vkDiscreteBracket_linear_left]; simp

@[simp] theorem vkDiscreteBracket_zero_right (h : ℝ) (f : ℤ × ℤ → ℝ) :
    vkDiscreteBracket h f 0 = 0 := by
  rw [vkDiscreteBracket_symm, vkDiscreteBracket_zero_left]

private lemma sum_shift_vkExtGrid_2d (m : ℕ) (w f : Fin m × Fin m → ℝ) (G : ℤ × ℤ → ℝ)
    {dx dy : ℤ} (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1) :
    (∑ p ∈ Finset.Icc (-2 : ℤ) (m + 1) ×ˢ Finset.Icc (-2 : ℤ) (m + 1),
      vkExtGrid m w p * vkExtGrid m f (p.1 + dx, p.2 + dy) * G p) =
      ∑ q ∈ Finset.Icc (-2 : ℤ) (m + 1) ×ˢ Finset.Icc (-2 : ℤ) (m + 1),
        vkExtGrid m f q * vkExtGrid m w (q.1 - dx, q.2 - dy) * G (q.1 - dx, q.2 - dy) := by
  let S := Finset.Icc (-2 : ℤ) (m + 1) ×ˢ Finset.Icc (-2 : ℤ) (m + 1)
  let T := Finset.Icc (0 : ℤ) ((m : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((m : ℤ) - 1)
  have hTS : T ⊆ S := by
    intro p hp
    simp only [T, S, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  have hlhs :
      (∑ p ∈ S, vkExtGrid m w p * vkExtGrid m f (p.1 + dx, p.2 + dy) * G p) =
        ∑ p ∈ T, vkExtGrid m w p * vkExtGrid m f (p.1 + dx, p.2 + dy) * G p := by
    refine (Finset.sum_subset hTS fun p _ hpT ↦ ?_).symm
    have hnot : ¬(0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m) := by
      intro hmem; apply hpT
      simp only [T, Finset.mem_product, Finset.mem_Icc]; omega
    rw [vkExtGrid_eq_zero_of_not_mem m w hnot, zero_mul, zero_mul]
  let T_shift := Finset.Icc dx ((m : ℤ) - 1 + dx) ×ˢ Finset.Icc dy ((m : ℤ) - 1 + dy)
  have hshift_S : T_shift ⊆ S := by
    intro q hq
    simp only [T_shift, S, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    omega
  have hbij :
      (∑ p ∈ T, vkExtGrid m w p * vkExtGrid m f (p.1 + dx, p.2 + dy) * G p) =
        ∑ q ∈ T_shift,
          vkExtGrid m f q * vkExtGrid m w (q.1 - dx, q.2 - dy) * G (q.1 - dx, q.2 - dy) := by
    refine Finset.sum_bij (fun p _ ↦ (p.1 + dx, p.2 + dy)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ⟨(q.1 - dx, q.2 - dy), ?_, by ext <;> dsimp <;> omega⟩) (fun p _ ↦ ?_)
    · simp only [T, T_shift, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
    · ext <;> [have := congr_arg Prod.fst h; have := congr_arg Prod.snd h] <;> dsimp at this <;>
        omega
    · simp only [T, T_shift, Finset.mem_product, Finset.mem_Icc] at hq ⊢; omega
    · have hsub : ((p.1 + dx) - dx, (p.2 + dy) - dy) = p := by ext <;> dsimp <;> omega
      rw [hsub]; ring
  have hshift_eq_S :
      (∑ q ∈ T_shift,
          vkExtGrid m f q * vkExtGrid m w (q.1 - dx, q.2 - dy) * G (q.1 - dx, q.2 - dy)) =
        ∑ q ∈ S,
          vkExtGrid m f q * vkExtGrid m w (q.1 - dx, q.2 - dy) * G (q.1 - dx, q.2 - dy) := by
    refine Finset.sum_subset hshift_S fun q _ hq_not ↦ ?_
    have hnot : ¬(0 ≤ q.1 - dx ∧ q.1 - dx < m ∧ 0 ≤ q.2 - dy ∧ q.2 - dy < m) := by
      intro hmem; apply hq_not
      simp only [T_shift, Finset.mem_product, Finset.mem_Icc]; omega
    rw [vkExtGrid_eq_zero_of_not_mem m w hnot, mul_zero, zero_mul]
  rw [hlhs, hbij, hshift_eq_S]

private lemma sum_fin_prod_eq_sum_Icc_vkExtGrid (m : ℕ) (w : Fin m × Fin m → ℝ)
    (H : ℤ × ℤ → ℝ) :
    (∑ p : Fin m × Fin m, w p * H (p.1, p.2)) =
      ∑ p ∈ Finset.Icc (-2 : ℤ) (m + 1) ×ˢ Finset.Icc (-2 : ℤ) (m + 1),
        vkExtGrid m w p * H p := by
  let S := Finset.Icc (-2 : ℤ) (m + 1) ×ˢ Finset.Icc (-2 : ℤ) (m + 1)
  let T := Finset.Icc (0 : ℤ) ((m : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((m : ℤ) - 1)
  have hTS : T ⊆ S := by
    intro p hp
    simp only [T, S, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  have hST : (∑ p ∈ S, vkExtGrid m w p * H p) = ∑ p ∈ T, vkExtGrid m w p * H p := by
    refine (Finset.sum_subset hTS fun p _ hpT ↦ ?_).symm
    have hnot : ¬(0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < m) := by
      intro hmem; apply hpT
      simp only [T, Finset.mem_product, Finset.mem_Icc]; omega
    rw [vkExtGrid_eq_zero_of_not_mem m w hnot, zero_mul]
  rw [hST]
  refine Finset.sum_bij (fun (p : Fin m × Fin m) _ ↦ ((p.1 : ℤ), (p.2 : ℤ)))
    (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · simp only [T, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨Int.natCast_nonneg _, by omega⟩, ⟨Int.natCast_nonneg _, by omega⟩⟩
  · rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    have h1 : (i₁ : ℤ) = (i₂ : ℤ) := congr_arg Prod.fst h
    have h2 : (j₁ : ℤ) = (j₂ : ℤ) := congr_arg Prod.snd h
    ext
    · exact Nat.cast_injective h1
    · exact Nat.cast_injective h2
  · simp only [T, Finset.mem_product, Finset.mem_Icc] at hq
    refine ⟨(⟨q.1.toNat, by omega⟩, ⟨q.2.toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    ext <;> dsimp <;> omega
  · rw [vkExtGrid_coe]

private lemma vkDxPlus_vkDxMinus_apply (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDxPlus h (vkDxMinus h U) p =
      (U (p.1 + 1, p.2) - 2 * U p + U (p.1 + -1, p.2)) / h ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [vkDxPlus_def, vkDxMinus_def]
  simp only [vkDxPlus_def, vkDxMinus_def]
  have h1 : p.1 + 1 - 1 = p.1 := by omega
  have h2 : p.1 - 1 = p.1 + -1 := by omega
  rw [h1, h2]; field_simp [hh]; ring

private lemma vkDyPlus_vkDyMinus_apply (h : ℝ) (U : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    vkDyPlus h (vkDyMinus h U) p =
      (U (p.1, p.2 + 1) - 2 * U p + U (p.1, p.2 + -1)) / h ^ 2 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [vkDyPlus_def, vkDyMinus_def]
  simp only [vkDyPlus_def, vkDyMinus_def]
  have h1 : p.2 + 1 - 1 = p.2 := by omega
  have h2 : p.2 - 1 = p.2 + -1 := by omega
  rw [h1, h2]; field_simp [hh]; ring

/-- **Exact discrete trilinear summation-by-parts symmetry of `vkDiscreteBracket`**:
for all grid sizes `m : ℕ`, spacings `h : ℝ`, and interior grid functions
`w, f, g : Fin m × Fin m → ℝ` extended by zero outside `{0, …, m - 1}²`,
`∑_{p} w_p ℓ(f, g)_p = ∑_{p} f_p ℓ(w, g)_p`. -/
theorem sum_vkExtGrid_mul_vkDiscreteBracket_symm (m : ℕ) (h : ℝ)
    (w f g : Fin m × Fin m → ℝ) :
    (∑ p : Fin m × Fin m, w p * vkDiscreteBracket h (vkExtGrid m f) (vkExtGrid m g) (p.1, p.2)) =
      ∑ p : Fin m × Fin m,
        f p * vkDiscreteBracket h (vkExtGrid m w) (vkExtGrid m g) (p.1, p.2) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [vkDiscreteBracket_def, vkDxPlus_def, vkDxMinus_def, vkDyPlus_def, vkDyMinus_def]
  rw [sum_fin_prod_eq_sum_Icc_vkExtGrid m w, sum_fin_prod_eq_sum_Icc_vkExtGrid m f]
  let S := Finset.Icc (-2 : ℤ) (m + 1) ×ˢ Finset.Icc (-2 : ℤ) (m + 1)
  let F := vkExtGrid m f
  let W := vkExtGrid m w
  let G := vkExtGrid m g
  let dxxG : ℤ × ℤ → ℝ := vkDxPlus h (vkDxMinus h G)
  let dyyG : ℤ × ℤ → ℝ := vkDyPlus h (vkDyMinus h G)
  let dxp_dypG : ℤ × ℤ → ℝ := vkDxPlus h (vkDyPlus h G)
  let dxp_dymG : ℤ × ℤ → ℝ := vkDxPlus h (vkDyMinus h G)
  let dxm_dypG : ℤ × ℤ → ℝ := vkDxMinus h (vkDyPlus h G)
  let dxm_dymG : ℤ × ℤ → ℝ := vkDxMinus h (vkDyMinus h G)
  have hexp_lhs : ∀ p : ℤ × ℤ,
      vkExtGrid m w p * vkDiscreteBracket h (vkExtGrid m f) (vkExtGrid m g) p =
        (1 / h ^ 2) * (
          (vkExtGrid m w p * vkExtGrid m f (p.1 + 1, p.2 + 0) * dyyG p -
            2 * (vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 0) * dyyG p) +
            vkExtGrid m w p * vkExtGrid m f (p.1 + -1, p.2 + 0) * dyyG p) +
          (vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 1) * dxxG p -
            2 * (vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 0) * dxxG p) +
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + -1) * dxxG p) -
          (1 / 2) * (vkExtGrid m w p * vkExtGrid m f (p.1 + 1, p.2 + 1) * dxp_dypG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + 1, p.2 + 0) * dxp_dypG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 1) * dxp_dypG p +
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 0) * dxp_dypG p) -
          (1 / 2) * (vkExtGrid m w p * vkExtGrid m f (p.1 + 1, p.2 + 0) * dxp_dymG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + 1, p.2 + -1) * dxp_dymG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 0) * dxp_dymG p +
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + -1) * dxp_dymG p) -
          (1 / 2) * (vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 1) * dxm_dypG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + -1, p.2 + 1) * dxm_dypG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 0) * dxm_dypG p +
            vkExtGrid m w p * vkExtGrid m f (p.1 + -1, p.2 + 0) * dxm_dypG p) -
          (1 / 2) * (vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + 0) * dxm_dymG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + -1, p.2 + 0) * dxm_dymG p -
            vkExtGrid m w p * vkExtGrid m f (p.1 + 0, p.2 + -1) * dxm_dymG p +
            vkExtGrid m w p * vkExtGrid m f (p.1 + -1, p.2 + -1) * dxm_dymG p)) := fun p ↦ by
    have hp00 : (p.1 + 0, p.2 + 0) = p := by ext <;> simp
    have hp10 : (p.1 + 1, p.2 + 0) = (p.1 + 1, p.2) := by ext <;> simp
    have hpm10 : (p.1 + -1, p.2 + 0) = (p.1 + -1, p.2) := by ext <;> simp
    have hp01 : (p.1 + 0, p.2 + 1) = (p.1, p.2 + 1) := by ext <;> simp
    have hp0m1 : (p.1 + 0, p.2 + -1) = (p.1, p.2 + -1) := by ext <;> simp
    have hx1 : p.1 + 1 - 1 = p.1 := by omega
    have hy1 : p.2 + 1 - 1 = p.2 := by omega
    have hm1x : p.1 - 1 = p.1 + -1 := by omega
    have hm1y : p.2 - 1 = p.2 + -1 := by omega
    rw [vkDiscreteBracket_def]
    dsimp only [dxxG, dyyG, dxp_dypG, dxp_dymG, dxm_dypG, dxm_dymG]
    simp only [vkDxPlus_def, vkDxMinus_def, vkDyPlus_def, vkDyMinus_def, hp00, hp10, hpm10,
      hp01, hp0m1, hx1, hy1, hm1x, hm1y]
    field_simp [hh]; ring
  simp_rw [hexp_lhs, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_shift_vkExtGrid_2d m w f dyyG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dyyG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dyyG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxxG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxxG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxxG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxp_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dypG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩,
    sum_shift_vkExtGrid_2d m w f dxm_dymG ⟨by omega, by omega⟩ ⟨by omega, by omega⟩]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq00 : (q.1 - 0, q.2 - 0) = q := by ext <;> simp
  have hq10 : (q.1 - 1, q.2 - 0) = (q.1 - 1, q.2) := by ext <;> simp
  have hqm10 : (q.1 - -1, q.2 - 0) = (q.1 + 1, q.2) := by ext <;> omega
  have hq01 : (q.1 - 0, q.2 - 1) = (q.1, q.2 - 1) := by ext <;> simp
  have hq0m1 : (q.1 - 0, q.2 - -1) = (q.1, q.2 + 1) := by ext <;> omega
  have hq11 : (q.1 - 1, q.2 - 1) = (q.1 - 1, q.2 - 1) := rfl
  have hq1m1 : (q.1 - 1, q.2 - -1) = (q.1 - 1, q.2 + 1) := by ext <;> omega
  have hqm11 : (q.1 - -1, q.2 - 1) = (q.1 + 1, q.2 - 1) := by ext <;> omega
  have hqm1m1 : (q.1 - -1, q.2 - -1) = (q.1 + 1, q.2 + 1) := by ext <;> omega
  rw [hq00, hq10, hqm10, hq01, hq0m1, hq1m1, hqm11, hqm1m1]
  dsimp only [dxxG, dyyG, dxp_dypG, dxp_dymG, dxm_dypG, dxm_dymG]
  rw [vkDiscreteBracket_def]
  simp only [vkDxPlus_def, vkDxMinus_def, vkDyPlus_def, vkDyMinus_def]
  have ha1 : q.1 - 1 + 1 = q.1 := by omega
  have ha2 : q.1 + 1 - 1 = q.1 := by omega
  have hb1 : q.2 - 1 + 1 = q.2 := by omega
  have hb2 : q.2 + 1 - 1 = q.2 := by omega
  simp only [ha1, ha2, hb1, hb2]
  field_simp [hh]
  ring

/-- Interior vector restriction `ℓ(f, g) : Fin m × Fin m → ℝ` of `vkDiscreteBracket` under
zero boundary extension `vkExtGrid m`. -/
@[nolint defsWithUnderscore]
noncomputable def vkBracketVec (m : ℕ) (h : ℝ) (f g : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ :=
  fun p ↦ vkDiscreteBracket h (vkExtGrid m f) (vkExtGrid m g) (p.1, p.2)

theorem vkBracketVec_def (m : ℕ) (h : ℝ) (f g : Fin m × Fin m → ℝ) :
    vkBracketVec m h f g =
      fun p ↦ vkDiscreteBracket h (vkExtGrid m f) (vkExtGrid m g) (p.1, p.2) := by rfl

@[simp] theorem vkBracketVec_apply (m : ℕ) (h : ℝ) (f g : Fin m × Fin m → ℝ)
    (p : Fin m × Fin m) :
    vkBracketVec m h f g p =
      vkDiscreteBracket h (vkExtGrid m f) (vkExtGrid m g) (p.1, p.2) := by rfl

theorem vkBracketVec_symm (m : ℕ) (h : ℝ) (f g : Fin m × Fin m → ℝ) :
    vkBracketVec m h f g = vkBracketVec m h g f := by
  funext p; simp [vkDiscreteBracket_symm]

theorem vkBracketVec_linear_left (m : ℕ) (h a b : ℝ) (f₁ f₂ g : Fin m × Fin m → ℝ) :
    vkBracketVec m h (a • f₁ + b • f₂) g =
      a • vkBracketVec m h f₁ g + b • vkBracketVec m h f₂ g := by
  funext p
  simp only [vkBracketVec_apply, vkExtGrid_add, vkExtGrid_smul, vkDiscreteBracket_linear_left,
    Pi.add_apply, Pi.smul_apply]

theorem vkBracketVec_linear_right (m : ℕ) (h a b : ℝ) (f g₁ g₂ : Fin m × Fin m → ℝ) :
    vkBracketVec m h f (a • g₁ + b • g₂) =
      a • vkBracketVec m h f g₁ + b • vkBracketVec m h f g₂ := by
  rw [vkBracketVec_symm, vkBracketVec_linear_left, vkBracketVec_symm m h g₁,
    vkBracketVec_symm m h g₂]

/-- Vector dot-product trilinear symmetry `w ⬝ᵥ ℓ(f, g) = f ⬝ᵥ ℓ(w, g)` on `Fin m × Fin m`. -/
theorem dotProduct_vkBracketVec_symm (m : ℕ) (h : ℝ) (w f g : Fin m × Fin m → ℝ) :
    dotProduct w (vkBracketVec m h f g) = dotProduct f (vkBracketVec m h w g) :=
  sum_vkExtGrid_mul_vkDiscreteBracket_symm m h w f g

end SemiDiscreteBracket

end Papers.arxiv_2206_12391
