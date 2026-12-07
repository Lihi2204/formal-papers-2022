module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.Hyperspherical

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Coupled-Channel Radial Schrödinger $S^5$-Galerkin Projection

Formalization under standard Lean axioms of the partial-wave coupled-channel radial Schrödinger
$S^5$-Galerkin projection and its non-algebraic Gaussian pairwise witness from Section 2 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).

## Main declarations

* `integral_star_Y_mul_schrodinger_eq`: exact $S^5$-projection identity computing
  $\int_{S^5} Y_K^*(\hat X) (-\Delta + V - P^2)\Psi(R\hat X)\,d\hat X$ for a finite-mode
  hyperspherical expansion $\Psi$.
* `radialSchrodinger_projection`, `threeBodySchrodinger_eq_coupledChannel`, and
  `threeBodyScatteringWave_eq_coupledChannel`: projecting $(-\Delta + V - P^2)\Psi$ onto $Y_K$
  (and $Y_K^*(\hat X) Y_N(\hat P)$ for the two-index scattering expansion) yields the
  coupled-channel radial system (`Eq. CCE`) with centrifugal barrier $\ell_k(\ell_k + 1)/R^2$
  and potential matrix $V_{K,K'}(R)$.
* `exists_nonzero_threeBodySchrodinger_galerkin_solution`: non-degenerate two-channel witness
  with a strictly nonzero Gaussian pairwise potential.
* `integral_star_Y_mul_potential_hasSum`, `integral_star_Y_mul_potential_tsum`,
  `threeBodySchrodinger_infinite_eq_coupledChannel`,
  `exists_nonzero_threeBodyGaussian_infinite_potential_hasSum`: unconditional infinite-series
  $L^2(S^5)$ Parseval potential coupling and full coupled-channel radial Schrödinger projection
  over `completeHypersphericalHilbertBasis`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 2, lines 144–170):
  - Eqs. (`Psi-pw`, `CCE`, lines 144–163): `integral_star_Y_mul_schrodinger_eq`,
    `radialSchrodinger_projection`, `threeBodySchrodinger_eq_coupledChannel`,
    `threeBodyScatteringWave_eq_coupledChannel`, `integral_star_Y_mul_potential_hasSum`,
    `threeBodySchrodinger_infinite_eq_coupledChannel`.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set
open scoped Real Topology

namespace Papers.arxiv_2206_07374

open scoped Papers.arxiv_2206_07374

/-! ### Coupled-channel radial Schrödinger projection -/

private lemma ofReal_cpow_neg_five_div_two {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (-(5 : ℂ) / 2)) = ((r ^ (-(5 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [show (-(5 : ℂ) / 2) = (((-(5 : ℝ) / 2 : ℝ)) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr]

private lemma cpow_neg_five_div_two_ne_zero {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ (-(5 : ℂ) / 2)) ≠ 0 := by
  rw [ofReal_cpow_neg_five_div_two hr.le]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'

private lemma cpow_mul_neg_five_div_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a * b : ℂ) ^ (-(5 : ℂ) / 2)) = ((a : ℂ) ^ (-(5 : ℂ) / 2)) * ((b : ℂ) ^ (-(5 : ℂ) / 2)) := by
  rw [← Complex.ofReal_mul, ofReal_cpow_neg_five_div_two (mul_nonneg ha hb),
    ofReal_cpow_neg_five_div_two ha, ofReal_cpow_neg_five_div_two hb,
    Real.mul_rpow ha hb, Complex.ofReal_mul]

private lemma laplacian_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ConfigSpace → ℂ)
    (X : ConfigSpace) (hf : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) X) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ S, f i y) X = ∑ i ∈ S, Laplacian.laplacian (f i) X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun laplacian_const X
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; change Laplacian.laplacian (f a + fun y ↦ ∑ i ∈ s, f i y) X = _
    rw [(hf a (Finset.mem_insert_self a s)).laplacian_add
        (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Exact $S^5$-projection identity** for the 6D Schrödinger operator acting on a finite-mode
hyperspherical expansion $\Psi(X) = (PR)^{-5/2} \sum_{K' \in S} \psi_{K'}(R) Y_{K'}(X/R)$:
$$\int_{S^5} Y_K^*(\hat X) (-\Delta + V(R\hat X) - P^2)\Psi(R\hat X)\,d\hat X =
(P R)^{-5/2}\left[-\psi_K''(R) + \left(\frac{\ell_{k(K)}(\ell_{k(K)} + 1)}{R^2} - P^2\right)
\psi_K(R) + \sum_{K' \in S} V_{K, K'}(R)\psi_{K'}(R)\right].$$ -/
theorem integral_star_Y_mul_schrodinger_eq
    (B : HypersphericalHarmonicBasis) (S : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (V : ConfigSpace → ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hψ : ∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R)
    (hV : Integrable (fun u : HyperSphere ↦ V (R • (u : ConfigSpace))) hyperSphereMeasure)
    {K : ℕ} (hK : K ∈ S) :
    (∫ u : HyperSphere, star (B.Y K u) *
        (-Laplacian.laplacian (hypersphericalWave B S ψ P) (R • (u : ConfigSpace)) +
          (V (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
            hypersphericalWave B S ψ P (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
      ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
        (-deriv (deriv (ψ K)) R +
          (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
            (P : ℂ) ^ 2) * ψ K R +
          ∑ K' ∈ S, channelPotential B V K K' R * ψ K' R) := by
  let L : ℕ → ℂ := fun K' ↦ -deriv (deriv (ψ K')) R +
      (((hyperEll (B.deg K') * (hyperEll (B.deg K') + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * ψ K' R
  have hpoint : ∀ u : HyperSphere,
      -Laplacian.laplacian (hypersphericalWave B S ψ P) (R • (u : ConfigSpace)) +
        (V (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
          hypersphericalWave B S ψ P (R • (u : ConfigSpace)) =
      ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
        ∑ K' ∈ S, (L K' + V (R • (u : ConfigSpace)) * ψ K' R) * B.Y K' u := fun u ↦ by
    set X : ConfigSpace := R • (u : ConfigSpace)
    have hX_norm : ‖X‖ = R := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hR.le]
    have hX_ne : X ≠ 0 := norm_pos_iff.mp (hX_norm ▸ hR)
    have hmode : ∀ K' ∈ S, ContDiffAt ℝ 2
          (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ K' ‖y‖ *
            B.Y K' (unitSphereProj y)) X ∧
        Laplacian.laplacian (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ K' ‖y‖ *
            B.Y K' (unitSphereProj y)) X = ((R : ℂ) ^ (-(5 : ℂ) / 2)) * (deriv (deriv (ψ K')) R -
              ((hyperEll (B.deg K') * (hyperEll (B.deg K') + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 * ψ K' R) *
            B.Y K' u := fun K' hK' ↦ by
      obtain ⟨hcd, hlap⟩ := radialMode_laplacian B K' hX_ne (hX_norm ▸ hψ K' hK')
      rw [hX_norm, unitSphereProj_smul hR u] at hlap; exact ⟨hcd, hlap⟩
    have hwave_eq : hypersphericalWave B S ψ P =ᶠ[𝓝 X] ((P : ℂ) ^ (-(5 : ℂ) / 2)) •
        (fun y : ConfigSpace ↦ ∑ K' ∈ S, ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ K' ‖y‖ *
          B.Y K' (unitSphereProj y)) := by
      filter_upwards [isOpen_ne.mem_nhds hX_ne] with y hy
      rw [hypersphericalWave_def, cpow_mul_neg_five_div_two hP.le (norm_nonneg y)]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun K' _ ↦ by ring
    have hlap_wave : Laplacian.laplacian (hypersphericalWave B S ψ P) X =
        ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
          ∑ K' ∈ S, (deriv (deriv (ψ K')) R -
            ((hyperEll (B.deg K') * (hyperEll (B.deg K') + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 * ψ K' R) *
            B.Y K' u := by
      rw [(laplacian_congr_nhds hwave_eq).eq_of_nhds, laplacian_smul ((P : ℂ) ^ (-(5 : ℂ) / 2))
          (ContDiffAt.sum fun K' hK' ↦ (hmode K' hK').1),
        laplacian_finset_sum S _ X (fun K' hK' ↦ (hmode K' hK').1), smul_eq_mul,
        Finset.sum_congr rfl fun K' hK' ↦ (hmode K' hK').2]
      simp_rw [mul_assoc ((R : ℂ) ^ (-(5 : ℂ) / 2)), ← Finset.mul_sum]; ring
    rw [hlap_wave, hypersphericalWave_def, hX_norm, unitSphereProj_smul hR u,
      cpow_mul_neg_five_div_two hP.le hR.le]
    dsimp [L]; simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K' _ ↦ by ring
  have hint_free : ∀ K' : ℕ,
      Integrable (fun u : HyperSphere ↦ star (B.Y K u) * B.Y K' u) hyperSphereMeasure := fun K' ↦ by
    obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
    exact (B.integrable K').bdd_mul (B.continuous K).star.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by simpa [norm_star] using hCK u)
  have hint_pot : ∀ K' : ℕ, Integrable (fun u : HyperSphere ↦
        star (B.Y K u) * V (R • (u : ConfigSpace)) * B.Y K' u) hyperSphereMeasure := fun K' ↦ by
    obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K; obtain ⟨CK', _, hCK'⟩ := B.exists_norm_le K'
    have hV1 := hV.bdd_mul (B.continuous K).star.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by simpa [norm_star] using hCK u)
    exact (hV1.bdd_mul (B.continuous K').aestronglyMeasurable (Eventually.of_forall hCK')).congr
      (Eventually.of_forall fun u ↦ by simp only [Pi.star_apply]; ring)
  have hfun : (fun u : HyperSphere ↦ star (B.Y K u) *
        (-Laplacian.laplacian (hypersphericalWave B S ψ P) (R • (u : ConfigSpace)) +
          (V (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
            hypersphericalWave B S ψ P (R • (u : ConfigSpace)))) =
      fun u : HyperSphere ↦ (((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2))) *
        ∑ K' ∈ S, star (B.Y K u) * ((L K' + V (R • (u : ConfigSpace)) * ψ K' R) * B.Y K' u) := by
    ext u; rw [hpoint u, ← Finset.mul_sum]; ring
  rw [hfun, integral_const_mul, integral_finsetSum S fun K' _ ↦
    ((hint_free K').const_mul (L K') |>.add ((hint_pot K').const_mul (ψ K' R))).congr
      (Eventually.of_forall fun u ↦ by simp only [Pi.add_apply]; ring)]
  have hterm : ∀ K' ∈ S, (∫ u : HyperSphere,
        star (B.Y K u) * ((L K' + V (R • (u : ConfigSpace)) * ψ K' R) * B.Y K' u)
        ∂hyperSphereMeasure) =
      L K' * (if K = K' then 1 else 0) + channelPotential B V K K' R * ψ K' R := fun K' _ ↦ by
    have hsplit : (fun u : HyperSphere ↦
        star (B.Y K u) * ((L K' + V (R • (u : ConfigSpace)) * ψ K' R) * B.Y K' u)) =
        fun u : HyperSphere ↦ L K' * (star (B.Y K u) * B.Y K' u) +
          (star (B.Y K u) * V (R • (u : ConfigSpace)) * B.Y K' u) * ψ K' R := by ext u; ring
    rw [hsplit, integral_add ((hint_free K').const_mul (L K')) ((hint_pot K').mul_const (ψ K' R)),
      integral_const_mul, integral_mul_const, B.orthonormal K K', channelPotential_def]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    show ∑ K' ∈ S, L K' * (if K = K' then (1 : ℂ) else 0) = L K by simp [hK]]

private lemma integral_star_Y_mul_hamiltonian_eq
    (frame : JacobiFrame) (B : HypersphericalHarmonicBasis) (S : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hψ : ∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R) (hV : Integrable (fun u : HyperSphere ↦
      threeBodyPotential frame V (R • (u : ConfigSpace))) hyperSphereMeasure) {K : ℕ} (hK : K ∈ S) :
    (∫ u : HyperSphere, star (B.Y K u) *
        (threeBodyHamiltonian frame V (hypersphericalWave B S ψ P) (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 * hypersphericalWave B S ψ P (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
      ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) * (-deriv (deriv (ψ K)) R +
        (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 - (P : ℂ) ^ 2) *
          ψ K R + ∑ K' ∈ S, channelPotential B (threeBodyPotential frame V) K K' R * ψ K' R) := by
  rw [← integral_star_Y_mul_schrodinger_eq B S ψ (threeBodyPotential frame V) hP hR hψ hV hK]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only; rw [threeBodyHamiltonian_def]; ring)

/-- **Coupled-channel radial Schrödinger projection**: the $S^5$-Galerkin orthogonality condition
$\int_{S^5} Y_K^*(\hat X) (-\Delta + V(R\hat X) - P^2)\Psi(R\hat X)\,d\hat X = 0$ implies the
coupled-channel radial equation for $\psi_K$. -/
theorem radialSchrodinger_projection
    (B : HypersphericalHarmonicBasis) (S : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (V : ConfigSpace → ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hψ : ∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R)
    (hV : Integrable (fun u : HyperSphere ↦ V (R • (u : ConfigSpace))) hyperSphereMeasure)
    {K : ℕ} (hK : K ∈ S)
    (hGal : ∫ u : HyperSphere, star (B.Y K u) *
      (-Laplacian.laplacian (hypersphericalWave B S ψ P) (R • (u : ConfigSpace)) +
        (V (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
          hypersphericalWave B S ψ P (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0) :
    -deriv (deriv (ψ K)) R +
      (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * ψ K R = - ∑ K' ∈ S, channelPotential B V K K' R * ψ K' R := by
  rw [integral_star_Y_mul_schrodinger_eq B S ψ V hP hR hψ hV hK] at hGal
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hGal).resolve_left
    (mul_ne_zero (cpow_neg_five_div_two_ne_zero hP) (cpow_neg_five_div_two_ne_zero hR)))

/-- Coupled-channel radial projection for the three-body Hamiltonian $S^5$-Galerkin equation
$\int_{S^5} Y_K^*(\hat X) (H\Psi - P^2\Psi)(R\hat X)\,d\hat X = 0$. -/
theorem threeBodySchrodinger_eq_coupledChannel
    (frame : JacobiFrame) (B : HypersphericalHarmonicBasis) (S : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hψ : ∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R) (hV : Integrable (fun u : HyperSphere ↦
      threeBodyPotential frame V (R • (u : ConfigSpace))) hyperSphereMeasure) {K : ℕ} (hK : K ∈ S)
    (hGal : ∫ u : HyperSphere, star (B.Y K u) *
      (threeBodyHamiltonian frame V (hypersphericalWave B S ψ P) (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 * hypersphericalWave B S ψ P (R • (u : ConfigSpace)))
      ∂hyperSphereMeasure = 0) :
    -deriv (deriv (ψ K)) R +
      (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * ψ K R =
      - ∑ K' ∈ S, channelPotential B (threeBodyPotential frame V) K K' R * ψ K' R := by
  rw [integral_star_Y_mul_hamiltonian_eq frame B S ψ V hP hR hψ hV hK] at hGal
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hGal).resolve_left
    (mul_ne_zero (cpow_neg_five_div_two_ne_zero hP) (cpow_neg_five_div_two_ne_zero hR)))

/-- Two-index coupled-channel radial projection (`Eq. CCE`) for `hypersphericalScatteringWave`:
projecting $(H - P^2)\Psi(\cdot, P\hat P)$ against $Y_K^*(\hat X) Y_N(\hat P)$ over
$S^5_{\hat X} \times S^5_{\hat P}$ isolates the coupled-channel radial equation for
$\Psi_{K, N}(\cdot, P)$. -/
theorem threeBodyScatteringWave_eq_coupledChannel
    (frame : JacobiFrame) (B : HypersphericalHarmonicBasis) (S_X S_P : Finset ℕ)
    (Ψ : ℕ → ℕ → ℝ → ℝ → ℂ) (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ)
    {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hΨ : ∀ K' ∈ S_X, ∀ N' ∈ S_P, ContDiffAt ℝ 2 (fun r ↦ Ψ K' N' r P) R)
    (hV : Integrable (fun u : HyperSphere ↦
      threeBodyPotential frame V (R • (u : ConfigSpace))) hyperSphereMeasure)
    {K N : ℕ} (hK : K ∈ S_X) (hN : N ∈ S_P)
    (hGal : ∫ v : HyperSphere, B.Y N v *
      (∫ u : HyperSphere, star (B.Y K u) *
        (threeBodyHamiltonian frame V
            (fun X ↦ hypersphericalScatteringWave B S_X S_P Ψ X (P • (v : ConfigSpace)))
            (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 * hypersphericalScatteringWave B S_X S_P Ψ
            (R • (u : ConfigSpace)) (P • (v : ConfigSpace))) ∂hyperSphereMeasure)
      ∂hyperSphereMeasure = 0) :
    -deriv (deriv (fun r ↦ Ψ K N r P)) R +
      (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * Ψ K N R P =
      - ∑ K' ∈ S_X, channelPotential B (threeBodyPotential frame V) K K' R * Ψ K' N R P := by
  let c : ℕ → ℂ := fun N' ↦ ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
    (-deriv (deriv (fun r ↦ Ψ K N' r P)) R +
      (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * Ψ K N' R P +
      ∑ K' ∈ S_X, channelPotential B (threeBodyPotential frame V) K K' R * Ψ K' N' R P)
  have hcol : ∀ v : HyperSphere, (∫ u : HyperSphere, star (B.Y K u) *
        (threeBodyHamiltonian frame V
            (fun X ↦ hypersphericalScatteringWave B S_X S_P Ψ X (P • (v : ConfigSpace)))
            (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 * hypersphericalScatteringWave B S_X S_P Ψ
            (R • (u : ConfigSpace)) (P • (v : ConfigSpace))) ∂hyperSphereMeasure) =
      ∑ N' ∈ S_P, star (B.Y N' v) * c N' := fun v ↦ by
    have hv : ‖P • (v : ConfigSpace)‖ = P := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp v.2, mul_one, Real.norm_of_nonneg hP.le]
    have hfun_pt : ∀ X : ConfigSpace,
        hypersphericalScatteringWave B S_X S_P Ψ X (P • (v : ConfigSpace)) =
        hypersphericalWave B S_X (fun K' r ↦ ∑ N' ∈ S_P, star (B.Y N' v) * Ψ K' N' r P) P X :=
      fun X ↦ by
        rw [hypersphericalScatteringWave_def, hypersphericalWave_def, hv,
          unitSphereProj_smul hP v]
        congr 1; refine Finset.sum_congr rfl fun K' _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun N' _ ↦ by ring
    have hfun : (fun X ↦ hypersphericalScatteringWave B S_X S_P Ψ X (P • (v : ConfigSpace))) =
        hypersphericalWave B S_X (fun K' r ↦ ∑ N' ∈ S_P, star (B.Y N' v) * Ψ K' N' r P) P :=
      funext hfun_pt
    have hd2 : deriv (deriv (fun r ↦ ∑ N' ∈ S_P, star (B.Y N' v) * Ψ K N' r P)) R =
        ∑ N' ∈ S_P, star (B.Y N' v) * deriv (deriv (fun r ↦ Ψ K N' r P)) R := by
      have hd1 : deriv (fun r ↦ ∑ N' ∈ S_P, star (B.Y N' v) * Ψ K N' r P) =ᶠ[𝓝 R]
          fun r ↦ ∑ N' ∈ S_P, star (B.Y N' v) * deriv (fun t ↦ Ψ K N' t P) r := by
        filter_upwards [(Filter.eventually_all_finset S_P).mpr
          fun N' hN' ↦ (hΨ K hK N' hN').eventually (by norm_num)] with r hr
        rw [deriv_fun_sum fun N' hN' ↦ ((hr N' hN').differentiableAt (by norm_num)).const_mul _]
        exact Finset.sum_congr rfl fun N' hN' ↦
          deriv_const_mul _ ((hr N' hN').differentiableAt (by norm_num))
      have hd_diff : ∀ N' ∈ S_P, DifferentiableAt ℝ (fun r ↦ deriv (fun t ↦ Ψ K N' t P) r) R :=
        fun N' hN' ↦ (((hΨ K hK N' hN').fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ fderiv_apply_one_eq_deriv) |>.differentiableAt one_ne_zero
      rw [hd1.deriv_eq, deriv_fun_sum fun N' hN' ↦ (hd_diff N' hN').const_mul _]
      exact Finset.sum_congr rfl fun N' hN' ↦ deriv_const_mul _ (hd_diff N' hN')
    rw [hfun]
    simp_rw [hfun_pt]
    rw [integral_star_Y_mul_hamiltonian_eq frame B S_X _ V hP hR
        (fun K' hK' ↦ ContDiffAt.sum fun N' hN' ↦ contDiffAt_const.mul (hΨ K' hK' N' hN')) hV hK,
      hd2]
    have hsum1 : -(∑ N' ∈ S_P, star (B.Y N' v) * deriv (deriv (fun r ↦ Ψ K N' r P)) R) =
        ∑ N' ∈ S_P, -(star (B.Y N' v) * deriv (deriv (fun r ↦ Ψ K N' r P)) R) := by
      rw [Finset.sum_neg_distrib]
    have hsum2 : (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
          (P : ℂ) ^ 2) * (∑ N' ∈ S_P, star (B.Y N' v) * Ψ K N' R P) =
        ∑ N' ∈ S_P, (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
          (P : ℂ) ^ 2) * (star (B.Y N' v) * Ψ K N' R P) :=
      Finset.mul_sum _ _ _
    have hsum3 : (∑ K' ∈ S_X, channelPotential B (threeBodyPotential frame V) K K' R *
          (∑ N' ∈ S_P, star (B.Y N' v) * Ψ K' N' R P)) =
        ∑ N' ∈ S_P, ∑ K' ∈ S_X, channelPotential B (threeBodyPotential frame V) K K' R *
          (star (B.Y N' v) * Ψ K' N' R P) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hsum1, hsum2, hsum3]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N' _ ↦ ?_
    dsimp only [c]
    have h3 : ((P : ℂ) ^ (-(5 : ℂ) / 2) * (R : ℂ) ^ (-(5 : ℂ) / 2)) *
          ∑ K' ∈ S_X, channelPotential B (threeBodyPotential frame V) K K' R *
            (star (B.Y N' v) * Ψ K' N' R P) =
        star (B.Y N' v) * (((P : ℂ) ^ (-(5 : ℂ) / 2) * (R : ℂ) ^ (-(5 : ℂ) / 2)) *
          ∑ K' ∈ S_X, channelPotential B (threeBodyPotential frame V) K K' R * Ψ K' N' R P) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K' _ ↦ by ring
    linear_combination h3
  simp_rw [hcol] at hGal
  have hGal' : (∫ v : HyperSphere, ∑ N' ∈ S_P, B.Y N v * (star (B.Y N' v) * c N')
      ∂hyperSphereMeasure) = 0 := by simpa only [Finset.mul_sum] using hGal
  rw [integral_finsetSum S_P fun N' _ ↦ by
      obtain ⟨CN', _, hCN'⟩ := B.exists_norm_le N'
      exact (((B.integrable N).bdd_mul (B.continuous N').star.aestronglyMeasurable
        (Eventually.of_forall fun v ↦ by simpa [norm_star] using hCN' v)).mul_const (c N')).congr
        (Eventually.of_forall fun v ↦ by simp only [Pi.star_apply]; ring),
    Finset.sum_congr rfl fun N' _ ↦ by
      have hmul : (fun v : HyperSphere ↦ B.Y N v * (star (B.Y N' v) * c N')) =
          fun v : HyperSphere ↦ (star (B.Y N' v) * B.Y N v) * c N' := by ext v; ring
      rw [hmul, integral_mul_const, B.orthonormal N' N]] at hGal'
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by simpa [hN] using hGal' : c N = 0))
    |>.resolve_left
      (mul_ne_zero (cpow_neg_five_div_two_ne_zero hP) (cpow_neg_five_div_two_ne_zero hR)))

private lemma integrable_threeBodyGaussian (frame : JacobiFrame) (R : ℝ) :
    Integrable (fun u : HyperSphere ↦
      threeBodyPotential frame (fun _ x ↦ ((Real.exp (-(‖x‖ ^ 2)) : ℝ) : ℂ))
        (R • (u : ConfigSpace))) hyperSphereMeasure := by
  have hterm : ∀ γ : Fin 3, Continuous fun u : HyperSphere ↦
      ((Real.exp (-(‖jacobiXβ frame γ (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) : ℂ) := fun γ ↦ by
    have hX : Continuous fun u : HyperSphere ↦ jacobiXβ frame γ (R • (u : ConfigSpace)) := by
      have h1 : Continuous fun u : HyperSphere ↦ frame.rot γ (R • (u : ConfigSpace)) :=
        (frame.rot γ).continuous.comp ((continuous_const_smul R).comp continuous_subtype_val)
      have h2 : Continuous fun u : HyperSphere ↦
          (jacobiSplit (frame.rot γ (R • (u : ConfigSpace)))).fst :=
        ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).comp (jacobiSplit.continuous.comp h1)).fst
      exact h2.congr fun u ↦ by rw [jacobiXβ_def, jacobiX_def]
    exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_norm.comp hX).pow 2).neg)
  have hsum : (fun u : HyperSphere ↦
      threeBodyPotential frame (fun _ x ↦ ((Real.exp (-(‖x‖ ^ 2)) : ℝ) : ℂ))
        (R • (u : ConfigSpace))) =
      fun u : HyperSphere ↦
        ((Real.exp (-(‖jacobiXβ frame 0 (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) : ℂ) +
        ((Real.exp (-(‖jacobiXβ frame 1 (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) : ℂ) +
        ((Real.exp (-(‖jacobiXβ frame 2 (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) : ℂ) := by
    ext u; rw [threeBodyPotential_def, Fin.sum_univ_three, add_assoc]
  exact ((((hterm 0).add (hterm 1)).add (hterm 2)).congr fun u ↦
    (congrFun hsum u).symm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma quadratic_profile_contDiff_deriv2 (a b : ℂ) (R : ℝ) :
    ContDiff ℝ 2 (fun r : ℝ ↦ a + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ))) ∧
    deriv (deriv (fun r : ℝ ↦ a + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ)))) R =
      b := by
  let q : ℝ → ℂ := fun r ↦ a + (1 / 2 : ℂ) * b * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ))
  have hg : ContDiff ℝ 2 (fun r : ℝ ↦ ((r - R : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)
  have hcd : ContDiff ℝ 2 q := contDiff_const.add (contDiff_const.mul (hg.mul hg))
  have hd1 : ∀ t : ℝ, HasDerivAt q (b * ((t - R : ℝ) : ℂ)) t := fun t ↦ by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hdiff : (fun h : ℝ ↦ q (t + h) - q t - h • (b * ((t - R : ℝ) : ℂ))) =
        fun h : ℝ ↦ ((1 / 2 : ℂ) * b) * ((h : ℂ) * (h : ℂ)) := by
      ext h; dsimp [q]; push_cast; ring
    rw [hdiff]
    have ho : (fun h : ℝ ↦ (h : ℂ) * (h : ℂ)) =o[𝓝 (0 : ℝ)] fun h : ℝ ↦ h := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    exact ho.const_mul_left ((1 / 2 : ℂ) * b)
  have hd_eq : deriv q = fun t : ℝ ↦ b * ((t - R : ℝ) : ℂ) := funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ b * ((t - R : ℝ) : ℂ)) b R := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hdiff : (fun h : ℝ ↦ b * ((R + h - R : ℝ) : ℂ) - b * ((R - R : ℝ) : ℂ) - h • b) =
        fun _ : ℝ ↦ (0 : ℂ) := by
      ext h; simp only [Complex.real_smul]; push_cast; ring
    rw [hdiff]
    exact Asymptotics.isLittleO_zero _ _
  exact ⟨hcd, by rw [hd_eq, hd2.deriv]⟩

/-- **Non-vacuity witness** for `threeBodySchrodinger_eq_coupledChannel`: for the strictly nonzero
non-algebraic Gaussian pairwise potential $V_\beta(\bm{x}) = e^{-\|\bm{x}\|^2}$, $S = \{0, 1\}$,
and any $P, R > 0$, there exists a smooth radial profile $\psi$ with $\psi_0(R) = 1 \neq 0$
satisfying the $S^5$-Galerkin orthogonality condition for every $K \in S$. -/
theorem exists_nonzero_threeBodySchrodinger_galerkin_solution {P R : ℝ} (hP : 0 < P) (hR : 0 < R) :
    let V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ := fun _ x ↦ ((Real.exp (-(‖x‖ ^ 2)) : ℝ) : ℂ)
    let S : Finset ℕ := {0, 1}
    (∀ β x, V β x ≠ 0) ∧
    Integrable (fun u : HyperSphere ↦
      threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace))) hyperSphereMeasure ∧
    ∃ ψ : ℕ → ℝ → ℂ, ψ 0 R ≠ 0 ∧ (∀ K' ∈ S, ContDiffAt ℝ 2 (ψ K') R) ∧
      ∀ K ∈ S, ∫ u : HyperSphere, star (canonicalHypersphericalHarmonics.Y K u) *
        (threeBodyHamiltonian canonicalJacobiFrame V
            (hypersphericalWave canonicalHypersphericalHarmonics S ψ P) (R • (u : ConfigSpace)) -
          (P : ℂ) ^ 2 * hypersphericalWave canonicalHypersphericalHarmonics S ψ P
            (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0 := by
  intro V S
  have hV_int : Integrable (fun u : HyperSphere ↦
      threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace))) hyperSphereMeasure :=
    integrable_threeBodyGaussian canonicalJacobiFrame R
  refine ⟨fun _ _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne', hV_int, ?_⟩
  let a : ℕ → ℂ := fun K ↦ if K = 0 then 1 else 0
  let b : ℕ → ℂ := fun K ↦
    (((hyperEll (canonicalHypersphericalHarmonics.deg K) *
        (hyperEll (canonicalHypersphericalHarmonics.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * a K +
      ∑ K' ∈ S, channelPotential canonicalHypersphericalHarmonics
        (threeBodyPotential canonicalJacobiFrame V) K K' R * a K'
  let ψ : ℕ → ℝ → ℂ := fun K r ↦
    a K + (1 / 2 : ℂ) * b K * (((r - R : ℝ) : ℂ) * ((r - R : ℝ) : ℂ))
  have hquad : ∀ K, ContDiff ℝ 2 (ψ K) ∧ deriv (deriv (ψ K)) R = b K :=
    fun K ↦ quadratic_profile_contDiff_deriv2 (a K) (b K) R
  have hψR : ∀ K', ψ K' R = a K' := fun K' ↦ by simp [ψ]
  refine ⟨ψ, by simp [hψR, a], fun K' _ ↦ (hquad K').1.contDiffAt, fun K hK ↦ ?_⟩
  rw [integral_star_Y_mul_hamiltonian_eq canonicalJacobiFrame canonicalHypersphericalHarmonics
      S ψ V hP hR (fun K' _ ↦ (hquad K').1.contDiffAt) hV_int hK,
    (hquad K).2, hψR K, Finset.sum_congr rfl fun K' _ ↦ by rw [hψR K'], add_assoc]
  exact mul_eq_zero_of_right _ (neg_add_cancel (b K))

/-! ### Infinite-series $L^2(S^5)$ coupled-channel expansion (`Eq. CCE`) -/

private lemma cpow_neg_five_div_two_mul_pos {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) ^ (-(5 : ℂ) / 2)) * ((r : ℂ) ^ ((5 : ℂ) / 2)) = 1 := by
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [← Complex.cpow_add _ _ h0]
  norm_num

private lemma memLp_Y_mul_star_potential {V : ConfigSpace → ℂ} {R : ℝ} (K : ℕ)
    (hV : MemLp (fun u : HyperSphere ↦ V (R • (u : ConfigSpace))) 2 hyperSphereMeasure) :
    MemLp (fun u : HyperSphere ↦
      completeHypersphericalHarmonics.Y K u * star (V (R • (u : ConfigSpace)))) 2
      hyperSphereMeasure := by
  obtain ⟨CK, _, hCK⟩ := completeHypersphericalHarmonics.exists_norm_le K
  have hY_top : MemLp (completeHypersphericalHarmonics.Y K) ⊤ hyperSphereMeasure :=
    memLp_top_of_bound (completeHypersphericalHarmonics.continuous K).aestronglyMeasurable CK
      (Eventually.of_forall hCK)
  have hV_star : MemLp (fun u : HyperSphere ↦ star (V (R • (u : ConfigSpace)))) 2
      hyperSphereMeasure := hV.star
  exact hY_top.mul hV_star

/-- **Infinite-series $L^2(S^5)$ potential matrix expansion**: whenever $V(R\hat X) \in L^2(S^5)$
and $\varphi \in L^2(S^5; \mathbb{C})$, the channel coupling integral expands unconditionally as
the convergent infinite Parseval series over all hyperspherical harmonic modes
$\{Y_{K'}\}_{K' \in \mathbb{N}}$:
$$\int_{S^5} Y_K^*(\hat X) V(R\hat X)\varphi(\hat X)\,d\hat X =
\sum_{K'=0}^{\infty} V_{K, K'}(R)\,\langle Y_{K'}, \varphi \rangle_{L^2(S^5)}.$$ -/
theorem integral_star_Y_mul_potential_hasSum
    (V : ConfigSpace → ℂ) {R : ℝ}
    (hV : MemLp (fun u : HyperSphere ↦ V (R • (u : ConfigSpace))) 2 hyperSphereMeasure)
    (φ : Lp ℂ 2 hyperSphereMeasure) (K : ℕ) :
    HasSum
      (fun K' : ℕ ↦
        channelPotential completeHypersphericalHarmonics V K K' R *
          ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ)
      (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
        V (R • (u : ConfigSpace)) * φ u ∂hyperSphereMeasure) := by
  let b := completeHypersphericalHilbertBasis
  let fMem := memLp_Y_mul_star_potential K hV
  let fLp : Lp ℂ 2 hyperSphereMeasure := fMem.toLp _
  have hf_inner : ⟪fLp, φ⟫_ℂ = ∫ u : HyperSphere,
      star (completeHypersphericalHarmonics.Y K u) * V (R • (u : ConfigSpace)) * φ u
        ∂hyperSphereMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fMem.coeFn_toLp] with u hu
    rw [hu, RCLike.inner_apply', ← Complex.star_def, star_mul', star_star]
  have hf_basis : ∀ K' : ℕ, ⟪fLp, b K'⟫_ℂ =
      channelPotential completeHypersphericalHarmonics V K K' R := fun K' ↦ by
    rw [MeasureTheory.L2.inner_def, channelPotential_def]
    refine integral_congr_ae ?_
    let YK' : C(HyperSphere, ℂ) :=
      ⟨completeHypersphericalHarmonics.Y K', completeHypersphericalHarmonics.continuous K'⟩
    filter_upwards [fMem.coeFn_toLp, YK'.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u
      hu1 hu2
    have hbK' : b K' u = YK' u := by
      rw [completeHypersphericalHilbertBasis_apply]; exact hu2
    rw [hu1, RCLike.inner_apply', ← Complex.star_def, star_mul', star_star, hbK']; rfl
  have hsum := b.hasSum_inner_mul_inner fLp φ
  rw [hf_inner] at hsum
  refine hsum.congr_fun fun K' ↦ ?_
  rw [hf_basis K']

/-- Convergent `tsum` form of `integral_star_Y_mul_potential_hasSum`. -/
theorem integral_star_Y_mul_potential_tsum
    (V : ConfigSpace → ℂ) {R : ℝ}
    (hV : MemLp (fun u : HyperSphere ↦ V (R • (u : ConfigSpace))) 2 hyperSphereMeasure)
    (φ : Lp ℂ 2 hyperSphereMeasure) (K : ℕ) :
    Summable (fun K' : ℕ ↦
      channelPotential completeHypersphericalHarmonics V K K' R *
        ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ) ∧
    (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
      V (R • (u : ConfigSpace)) * φ u ∂hyperSphereMeasure) =
      ∑' K' : ℕ, channelPotential completeHypersphericalHarmonics V K K' R *
        ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ :=
  let hs := integral_star_Y_mul_potential_hasSum V hV φ K
  ⟨hs.summable, hs.tsum_eq.symm⟩

/-- **Infinite-series coupled-channel radial Schrödinger projection (`Eq. CCE`)**: for any
three-body wave function $\Psi$ whose $S^5$-slice $(PR)^{5/2} \Psi(R \hat X)$ belongs to
$L^2(S^5; \mathbb{C})$ with hyperspherical coefficients $\psi_{K'}(R)$ and whose $Y_K$-projected
radial kinetic operator is the limit of its finite-mode partial sums, if $V(R \cdot) \in L^2(S^5)$
and $\int_{S^5} Y_K^*(\hat X)(H\Psi - P^2\Psi)(R\hat X)\,d\hat X = 0$, then the full infinite
coupled-channel sum converges and satisfies
$$-\psi_K''(R) + \left(\frac{\ell_{k(K)}(\ell_{k(K)} + 1)}{R^2} - P^2\right)\psi_K(R) =
-\sum_{K'=0}^{\infty} V_{K, K'}(R)\,\psi_{K'}(R).$$ -/
theorem threeBodySchrodinger_infinite_eq_coupledChannel
    (frame : JacobiFrame) (Ψ : ConfigSpace → ℂ) (ψ : ℕ → ℝ → ℂ)
    (V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ) {P R : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hψ : ∀ K' : ℕ, ContDiffAt ℝ 2 (ψ K') R)
    (φ : Lp ℂ 2 hyperSphereMeasure)
    (hφ_coeff : ∀ K' : ℕ, ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ = ψ K' R)
    (hΨ_L2 : (fun u : HyperSphere ↦
      ((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
        Ψ (R • (u : ConfigSpace))) =ᵐ[hyperSphereMeasure] φ)
    (hV : MemLp (fun u : HyperSphere ↦
      threeBodyPotential frame V (R • (u : ConfigSpace))) 2 hyperSphereMeasure)
    (K : ℕ)
    (hLap_int : Integrable (fun u : HyperSphere ↦
      star (completeHypersphericalHarmonics.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace)))) hyperSphereMeasure)
    (hLap_lim : Tendsto (fun N : ℕ ↦
      ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
        (-Laplacian.laplacian
          (hypersphericalWave completeHypersphericalHarmonics (Finset.range N) ψ P)
          (R • (u : ConfigSpace))) ∂hyperSphereMeasure)
      atTop (𝓝 (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure)))
    (hGal : ∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y K u) *
      (threeBodyHamiltonian frame V Ψ (R • (u : ConfigSpace)) -
        (P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure = 0) :
    Summable (fun K' : ℕ ↦
      channelPotential completeHypersphericalHarmonics (threeBodyPotential frame V) K K' R *
        ψ K' R) ∧
    -deriv (deriv (ψ K)) R +
      (((hyperEll (completeHypersphericalHarmonics.deg K) *
          (hyperEll (completeHypersphericalHarmonics.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * ψ K R =
      - ∑' K' : ℕ,
        channelPotential completeHypersphericalHarmonics (threeBodyPotential frame V) K K' R *
          ψ K' R := by
  let B := completeHypersphericalHarmonics
  let b := completeHypersphericalHilbertBasis
  let cPR : ℂ := ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2))
  have hcPR_ne : cPR ≠ 0 :=
    mul_ne_zero (cpow_neg_five_div_two_ne_zero hP) (cpow_neg_five_div_two_ne_zero hR)
  have hΨ_ae : (fun u : HyperSphere ↦ Ψ (R • (u : ConfigSpace))) =ᵐ[hyperSphereMeasure]
      fun u : HyperSphere ↦ cPR * φ u := by
    filter_upwards [hΨ_L2] with u hu
    have hmul := congrArg (fun z : ℂ ↦ cPR * z) hu
    have hc1 : cPR * (((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
        Ψ (R • (u : ConfigSpace))) = Ψ (R • (u : ConfigSpace)) := by
      dsimp only [cPR]
      calc (((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2))) *
            (((P : ℂ) ^ ((5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2)) *
              Ψ (R • (u : ConfigSpace)))
          = (((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((P : ℂ) ^ ((5 : ℂ) / 2))) *
              (((R : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ ((5 : ℂ) / 2))) *
              Ψ (R • (u : ConfigSpace)) := by ring
        _ = 1 * 1 * Ψ (R • (u : ConfigSpace)) := by
            rw [cpow_neg_five_div_two_mul_pos hP, cpow_neg_five_div_two_mul_pos hR]
        _ = Ψ (R • (u : ConfigSpace)) := by ring
    exact hc1.symm.trans hmul
  have hLap_val : (∫ u : HyperSphere, star (B.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
      cPR * (-deriv (deriv (ψ K)) R +
        (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2) * ψ K R) := by
    have hconst : ∀ᶠ N : ℕ in atTop,
        (∫ u : HyperSphere, star (B.Y K u) *
          (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
            (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
        cPR * (-deriv (deriv (ψ K)) R +
          (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2) *
            ψ K R) := by
      filter_upwards [eventually_gt_atTop K] with N hKN
      have hK_mem : K ∈ Finset.range N := Finset.mem_range.mpr hKN
      have hS := integral_star_Y_mul_schrodinger_eq B (Finset.range N) ψ 0 hP hR
        (fun K' _ ↦ hψ K') (integrable_zero _ _ _) hK_mem
      have hV0 : ∀ K' ∈ Finset.range N, channelPotential B (0 : ConfigSpace → ℂ) K K' R = 0 :=
        fun K' _ ↦ by simp [channelPotential_def]
      rw [Finset.sum_congr rfl fun K' hK' ↦ by rw [hV0 K' hK', zero_mul], Finset.sum_const_zero,
        add_zero] at hS
      have hwave_int : Integrable (fun u : HyperSphere ↦
          star (B.Y K u) * hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace)))
          hyperSphereMeasure := by
        have hint0 : ∀ K' : ℕ, Integrable (fun u : HyperSphere ↦
            star (B.Y K u) * B.Y K' u) hyperSphereMeasure := fun K' ↦ by
          obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
          exact (B.integrable K').bdd_mul (B.continuous K).star.aestronglyMeasurable
            (Eventually.of_forall fun u ↦ by simpa [norm_star] using hCK u)
        have hcongr : (fun u : HyperSphere ↦
            star (B.Y K u) * hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace))) =
            fun u : HyperSphere ↦ cPR * ∑ K' ∈ Finset.range N,
              ψ K' R * (star (B.Y K u) * B.Y K' u) := by
          ext u
          have hnorm : ‖R • (u : ConfigSpace)‖ = R := by
            rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hR.le]
          rw [hypersphericalWave_def, hnorm, unitSphereProj_smul hR u,
            cpow_mul_neg_five_div_two hP.le hR.le]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K' _ ↦ ?_
          dsimp only [cPR]; ring
        rw [hcongr]
        exact (integrable_finsetSum _ fun K' _ ↦ (hint0 K').const_mul _).const_mul cPR
      have hwave_proj : (∫ u : HyperSphere, star (B.Y K u) *
            ((-(P : ℂ) ^ 2) * hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace)))
            ∂hyperSphereMeasure) = cPR * (-((P : ℂ) ^ 2) * ψ K R) := by
        have hcongr : (fun u : HyperSphere ↦ star (B.Y K u) *
              ((-(P : ℂ) ^ 2) *
                hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace)))) =
            fun u : HyperSphere ↦ (cPR * (-(P : ℂ) ^ 2)) *
              (star (B.Y K u) * (∑ K' ∈ Finset.range N, ψ K' R * B.Y K' u)) := by
          ext u
          have hnorm : ‖R • (u : ConfigSpace)‖ = R := by
            rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hR.le]
          rw [hypersphericalWave_def, hnorm, unitSphereProj_smul hR u,
            cpow_mul_neg_five_div_two hP.le hR.le]
          dsimp only [cPR]; ring
        have hsum_int : Integrable (fun u : HyperSphere ↦
            star (B.Y K u) * ∑ K' ∈ Finset.range N, ψ K' R * B.Y K' u) hyperSphereMeasure := by
          have hsum_eq : (fun u : HyperSphere ↦
              star (B.Y K u) * ∑ K' ∈ Finset.range N, ψ K' R * B.Y K' u) =
              fun u : HyperSphere ↦
                ∑ K' ∈ Finset.range N, ψ K' R * (star (B.Y K u) * B.Y K' u) := by
            ext u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ ↦ by ring
          rw [hsum_eq]
          refine integrable_finsetSum _ fun K' _ ↦ ?_
          obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
          exact ((B.integrable K').bdd_mul (B.continuous K).star.aestronglyMeasurable
            (Eventually.of_forall fun u ↦ by simpa [norm_star] using hCK u)).const_mul _
        rw [hcongr, integral_const_mul]
        have hsum_eq : (∫ u : HyperSphere,
              star (B.Y K u) * ∑ K' ∈ Finset.range N, ψ K' R * B.Y K' u ∂hyperSphereMeasure) =
            ψ K R := by
          have hfun_eq : (fun u : HyperSphere ↦
              star (B.Y K u) * ∑ K' ∈ Finset.range N, ψ K' R * B.Y K' u) =
              fun u : HyperSphere ↦
                ∑ K' ∈ Finset.range N, ψ K' R * (star (B.Y K u) * B.Y K' u) := by
            ext u; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ ↦ by ring
          rw [hfun_eq, integral_finsetSum _ fun K' _ ↦ by
            obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
            exact ((B.integrable K').bdd_mul (B.continuous K).star.aestronglyMeasurable
              (Eventually.of_forall fun u ↦ by simpa [norm_star] using hCK u)).const_mul _]
          simp_rw [integral_const_mul, B.orthonormal]
          simp [hK_mem]
        rw [hsum_eq]; ring
      have hlap_int_N : Integrable (fun u : HyperSphere ↦ star (B.Y K u) *
          (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
            (R • (u : ConfigSpace)))) hyperSphereMeasure := by
        have hlap_eq_pt : (fun u : HyperSphere ↦ star (B.Y K u) *
              (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
                (R • (u : ConfigSpace)))) =
            fun u : HyperSphere ↦ star (B.Y K u) *
              (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
                (R • (u : ConfigSpace)) +
                ((0 : ConfigSpace → ℂ) (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
                  hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace))) -
              star (B.Y K u) * ((-(P : ℂ) ^ 2) *
                hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace))) := by
          ext u; simp only [Pi.zero_apply]; ring
        have hschr_int : Integrable (fun u : HyperSphere ↦ star (B.Y K u) *
              (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
                (R • (u : ConfigSpace)) +
                ((0 : ConfigSpace → ℂ) (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
                  hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace))))
            hyperSphereMeasure := by
          have hcongr2 : (fun u : HyperSphere ↦ star (B.Y K u) *
                (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
                  (R • (u : ConfigSpace)) +
                  ((0 : ConfigSpace → ℂ) (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
                    hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace)))) =
              fun u : HyperSphere ↦ cPR * ∑ K' ∈ Finset.range N,
                (-deriv (deriv (ψ K')) R +
                  (((hyperEll (B.deg K') * (hyperEll (B.deg K') + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
                    (P : ℂ) ^ 2) * ψ K' R) * (star (B.Y K u) * B.Y K' u) := by
            ext u
            set X : ConfigSpace := R • (u : ConfigSpace)
            have hX_norm : ‖X‖ = R := by
              rw [norm_smul, mem_sphere_zero_iff_norm.mp u.2, mul_one, Real.norm_of_nonneg hR.le]
            have hX_ne : X ≠ 0 := norm_pos_iff.mp (hX_norm ▸ hR)
            have hmode : ∀ K' ∈ Finset.range N, ContDiffAt ℝ 2
                  (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ K' ‖y‖ *
                    B.Y K' (unitSphereProj y)) X ∧
                Laplacian.laplacian (fun y : ConfigSpace ↦ ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) *
                    ψ K' ‖y‖ * B.Y K' (unitSphereProj y)) X =
                  ((R : ℂ) ^ (-(5 : ℂ) / 2)) * (deriv (deriv (ψ K')) R -
                    ((hyperEll (B.deg K') * (hyperEll (B.deg K') + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 *
                      ψ K' R) * B.Y K' u := fun K' _ ↦ by
              obtain ⟨hcd', hlap'⟩ := radialMode_laplacian B K' hX_ne (hX_norm ▸ hψ K')
              rw [hX_norm, unitSphereProj_smul hR u] at hlap'; exact ⟨hcd', hlap'⟩
            have hwave_eq : hypersphericalWave B (Finset.range N) ψ P =ᶠ[𝓝 X]
                ((P : ℂ) ^ (-(5 : ℂ) / 2)) • (fun y : ConfigSpace ↦ ∑ K' ∈ Finset.range N,
                  ((‖y‖ : ℂ) ^ (-(5 : ℂ) / 2)) * ψ K' ‖y‖ * B.Y K' (unitSphereProj y)) := by
              filter_upwards [isOpen_ne.mem_nhds hX_ne] with y hy
              rw [hypersphericalWave_def, cpow_mul_neg_five_div_two hP.le (norm_nonneg y)]
              simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun K' _ ↦ by ring
            have hlap_wave : Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P) X =
                ((P : ℂ) ^ (-(5 : ℂ) / 2)) * ((R : ℂ) ^ (-(5 : ℂ) / 2)) *
                  ∑ K' ∈ Finset.range N, (deriv (deriv (ψ K')) R -
                    ((hyperEll (B.deg K') * (hyperEll (B.deg K') + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 *
                      ψ K' R) * B.Y K' u := by
              rw [(laplacian_congr_nhds hwave_eq).eq_of_nhds,
                laplacian_smul ((P : ℂ) ^ (-(5 : ℂ) / 2))
                  (ContDiffAt.sum fun K' hK' ↦ (hmode K' hK').1),
                laplacian_finset_sum (Finset.range N) _ X (fun K' hK' ↦ (hmode K' hK').1),
                smul_eq_mul, Finset.sum_congr rfl fun K' hK' ↦ (hmode K' hK').2]
              simp_rw [mul_assoc ((R : ℂ) ^ (-(5 : ℂ) / 2)), ← Finset.mul_sum]; ring
            rw [hlap_wave, hypersphericalWave_def, hX_norm, unitSphereProj_smul hR u,
              cpow_mul_neg_five_div_two hP.le hR.le]
            simp only [Pi.zero_apply, zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun K' _ ↦ ?_
            dsimp only [cPR]; ring
          rw [hcongr2]
          refine (integrable_finsetSum _ fun K' _ ↦ ?_).const_mul cPR
          obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
          exact ((B.integrable K').bdd_mul (B.continuous K).star.aestronglyMeasurable
            (Eventually.of_forall fun u ↦ by simpa [norm_star] using hCK u)).const_mul _
        rw [hlap_eq_pt]
        exact hschr_int.sub (hwave_int.const_mul (-(P : ℂ) ^ 2) |>.congr
          (Eventually.of_forall fun u ↦ by ring))
      have hsplit_int : (∫ u : HyperSphere, star (B.Y K u) *
            (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
              (R • (u : ConfigSpace))) ∂hyperSphereMeasure) +
          (∫ u : HyperSphere, star (B.Y K u) *
            ((-(P : ℂ) ^ 2) * hypersphericalWave B (Finset.range N) ψ P
              (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
          ∫ u : HyperSphere, star (B.Y K u) *
            (-Laplacian.laplacian (hypersphericalWave B (Finset.range N) ψ P)
              (R • (u : ConfigSpace)) +
              ((0 : ConfigSpace → ℂ) (R • (u : ConfigSpace)) - (P : ℂ) ^ 2) *
                hypersphericalWave B (Finset.range N) ψ P (R • (u : ConfigSpace)))
            ∂hyperSphereMeasure := by
        rw [← integral_add hlap_int_N (hwave_int.const_mul (-(P : ℂ) ^ 2) |>.congr
          (Eventually.of_forall fun u ↦ by ring))]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        simp only [Pi.zero_apply]; ring
      rw [hwave_proj, hS] at hsplit_int
      linear_combination hsplit_int
    exact tendsto_nhds_unique hLap_lim (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  have hpot_hasSum := integral_star_Y_mul_potential_hasSum (threeBodyPotential frame V) hV φ K
  have hpot_int : Integrable (fun u : HyperSphere ↦
      star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace)) *
        Ψ (R • (u : ConfigSpace))) hyperSphereMeasure := by
    have hV_int1 : Integrable (fun u : HyperSphere ↦
        star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace)) * (cPR * φ u))
        hyperSphereMeasure := by
      obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
      have hYK_top : MemLp (B.Y K) ⊤ hyperSphereMeasure :=
        memLp_top_of_bound (B.continuous K).aestronglyMeasurable CK (Eventually.of_forall hCK)
      have hf : MemLp (fun u : HyperSphere ↦
          (star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace))) * φ u) 1
          hyperSphereMeasure :=
        ((hYK_top.star.mul hV : MemLp _ 2 hyperSphereMeasure).mul (Lp.memLp φ))
      exact ((hf.integrable le_rfl).const_mul cPR).congr
        (Eventually.of_forall fun u ↦ by ring)
    exact hV_int1.congr (hΨ_ae.mono fun u hu ↦ by
      change star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace)) * (cPR * φ u) =
        star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace)) *
          Ψ (R • (u : ConfigSpace))
      rw [show Ψ (R • (u : ConfigSpace)) = cPR * φ u from hu])
  have hpot_val : (∫ u : HyperSphere, star (B.Y K u) *
        threeBodyPotential frame V (R • (u : ConfigSpace)) * Ψ (R • (u : ConfigSpace))
        ∂hyperSphereMeasure) =
      cPR * ∑' K' : ℕ, channelPotential B (threeBodyPotential frame V) K K' R * ψ K' R := by
    have hcongr : (∫ u : HyperSphere, star (B.Y K u) *
          threeBodyPotential frame V (R • (u : ConfigSpace)) * Ψ (R • (u : ConfigSpace))
          ∂hyperSphereMeasure) =
        cPR * ∫ u : HyperSphere, star (B.Y K u) *
          threeBodyPotential frame V (R • (u : ConfigSpace)) * φ u ∂hyperSphereMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hΨ_ae.mono fun u hu ↦ ?_)
      change star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace)) *
          Ψ (R • (u : ConfigSpace)) =
        cPR * (star (B.Y K u) * threeBodyPotential frame V (R • (u : ConfigSpace)) * φ u)
      rw [show Ψ (R • (u : ConfigSpace)) = cPR * φ u from hu]; ring
    rw [hcongr]
    dsimp only [B]
    rw [← hpot_hasSum.tsum_eq]
    congr 1; refine tsum_congr fun K' ↦ ?_; rw [hφ_coeff K']
  have hp2_int : Integrable (fun u : HyperSphere ↦
      star (B.Y K u) * (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace)))) hyperSphereMeasure := by
    obtain ⟨CK, _, hCK⟩ := B.exists_norm_le K
    have hYK_top : MemLp (B.Y K) ⊤ hyperSphereMeasure :=
      memLp_top_of_bound (B.continuous K).aestronglyMeasurable CK (Eventually.of_forall hCK)
    have h1 := ((hYK_top.star.mul (Lp.memLp φ)).integrable one_le_two).const_mul
      (cPR * (-(P : ℂ) ^ 2))
    exact h1.congr (hΨ_ae.mono fun u hu ↦ by
      change cPR * -(P : ℂ) ^ 2 * (star (B.Y K u) * φ u) =
        star (B.Y K u) * (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace)))
      rw [show Ψ (R • (u : ConfigSpace)) = cPR * φ u from hu]; ring)
  have hp2_val : (∫ u : HyperSphere, star (B.Y K u) *
        (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
      cPR * (-((P : ℂ) ^ 2) * ψ K R) := by
    have hcongr : (∫ u : HyperSphere, star (B.Y K u) *
          (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
        cPR * (-(P : ℂ) ^ 2) * ⟪b K, φ⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      let YK : C(HyperSphere, ℂ) := ⟨B.Y K, B.continuous K⟩
      filter_upwards [hΨ_ae, YK.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure] with u hu1 hu2
      have hbK : b K u = YK u := by
        rw [completeHypersphericalHilbertBasis_apply]; exact hu2
      rw [RCLike.inner_apply', ← Complex.star_def, hbK,
        show Ψ (R • (u : ConfigSpace)) = cPR * φ u from hu1]
      change star (B.Y K u) * (-(P : ℂ) ^ 2 * (cPR * φ u)) =
        cPR * -(P : ℂ) ^ 2 * (star (B.Y K u) * φ u)
      ring
    rw [hcongr, hφ_coeff K]; ring
  have h12 : (∫ u : HyperSphere, star (B.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) +
      (∫ u : HyperSphere, star (B.Y K u) *
        (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) =
      ∫ u : HyperSphere, (star (B.Y K u) * (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) +
        star (B.Y K u) * (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace)))) ∂hyperSphereMeasure :=
    (integral_add hLap_int hp2_int).symm
  have h123 : (∫ u : HyperSphere,
        (star (B.Y K u) * (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) +
          star (B.Y K u) * (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace)))) ∂hyperSphereMeasure) +
      (∫ u : HyperSphere, star (B.Y K u) *
        threeBodyPotential frame V (R • (u : ConfigSpace)) * Ψ (R • (u : ConfigSpace))
        ∂hyperSphereMeasure) = 0 := by
    have hadd := integral_add (hLap_int.add hp2_int) hpot_int
    simp only [Pi.add_apply] at hadd
    rw [← hadd]
    refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).trans hGal
    rw [threeBodyHamiltonian_def]; ring
  have hsum_gal : (∫ u : HyperSphere, star (B.Y K u) *
        (-Laplacian.laplacian Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) +
      (∫ u : HyperSphere, star (B.Y K u) *
        (-(P : ℂ) ^ 2 * Ψ (R • (u : ConfigSpace))) ∂hyperSphereMeasure) +
      (∫ u : HyperSphere, star (B.Y K u) *
        threeBodyPotential frame V (R • (u : ConfigSpace)) * Ψ (R • (u : ConfigSpace))
        ∂hyperSphereMeasure) = 0 := by
    rw [h12, h123]
  rw [hLap_val, hp2_val, hpot_val] at hsum_gal
  have hs_summable : Summable (fun K' : ℕ ↦
      channelPotential B (threeBodyPotential frame V) K K' R * ψ K' R) := by
    simpa only [hφ_coeff] using hpot_hasSum.summable
  refine ⟨hs_summable, ?_⟩
  have hzero : cPR * (-deriv (deriv (ψ K)) R +
      (((hyperEll (B.deg K) * (hyperEll (B.deg K) + 1) : ℝ) : ℂ) / (R : ℂ) ^ 2 -
        (P : ℂ) ^ 2) * ψ K R +
      ∑' K' : ℕ, channelPotential B (threeBodyPotential frame V) K K' R * ψ K' R) = 0 := by
    linear_combination hsum_gal
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left hcPR_ne)

/-- **Non-vacuity witness** for the infinite-series $L^2(S^5)$ potential coupling identity
`integral_star_Y_mul_potential_hasSum`: for the nonzero Gaussian three-body potential
$V_\beta(\bm{x}) = e^{-\|\bm{x}\|^2}$ and the nonvanishing smooth state
$\varphi(\hat X) = e^{-\|\bm{x}_0(\hat X)\|^2} \in L^2(S^5)$, the coupling integral expands as the
convergent infinite Parseval series over all modes $K' \in \mathbb{N}$. -/
theorem exists_nonzero_threeBodyGaussian_infinite_potential_hasSum {R : ℝ} (_hR : 0 < R) :
    let V : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ := fun _ x ↦ ((Real.exp (-(‖x‖ ^ 2)) : ℝ) : ℂ)
    let φcont : C(HyperSphere, ℂ) :=
      ⟨fun u ↦ ((Real.exp (-(‖jacobiX (u : ConfigSpace)‖ ^ 2)) : ℝ) : ℂ), by
        have hX : Continuous fun u : HyperSphere ↦ jacobiX (u : ConfigSpace) :=
          (((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3))).comp
            (jacobiSplit.continuous.comp continuous_subtype_val)).fst).congr
            fun u ↦ by rw [jacobiX_def]; rfl
        exact Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp ((continuous_norm.comp hX).pow 2).neg)⟩
    let φ : Lp ℂ 2 hyperSphereMeasure := ContinuousMap.toLp 2 hyperSphereMeasure ℂ φcont
    MemLp (fun u : HyperSphere ↦
      threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace))) 2 hyperSphereMeasure ∧
    φ ≠ 0 ∧
    HasSum
      (fun K' : ℕ ↦
        channelPotential completeHypersphericalHarmonics (threeBodyPotential canonicalJacobiFrame V)
          0 K' R * ⟪completeHypersphericalHilbertBasis K', φ⟫_ℂ)
      (∫ u : HyperSphere, star (completeHypersphericalHarmonics.Y 0 u) *
        threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace)) * φ u
          ∂hyperSphereMeasure) := by
  intro V φcont φ
  have hV_cont : Continuous fun u : HyperSphere ↦
      threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace)) := by
    have hterm : ∀ γ : Fin 3, Continuous fun u : HyperSphere ↦
        ((Real.exp (-(‖jacobiXβ canonicalJacobiFrame γ (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) :
          ℂ) := fun γ ↦ by
      have hX : Continuous fun u : HyperSphere ↦
          jacobiXβ canonicalJacobiFrame γ (R • (u : ConfigSpace)) := by
        have h1 : Continuous fun u : HyperSphere ↦
            canonicalJacobiFrame.rot γ (R • (u : ConfigSpace)) :=
          (canonicalJacobiFrame.rot γ).continuous.comp
            ((continuous_const_smul R).comp continuous_subtype_val)
        have h2 : Continuous fun u : HyperSphere ↦
            (jacobiSplit (canonicalJacobiFrame.rot γ (R • (u : ConfigSpace)))).fst :=
          ((WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin 3))
            (EuclideanSpace ℝ (Fin 3))).comp (jacobiSplit.continuous.comp h1)).fst
        exact h2.congr fun u ↦ by rw [jacobiXβ_def, jacobiX_def]
      exact Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_norm.comp hX).pow 2).neg)
    have hsum : (fun u : HyperSphere ↦
        threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace))) =
        fun u : HyperSphere ↦
          ((Real.exp (-(‖jacobiXβ canonicalJacobiFrame 0 (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) :
            ℂ) +
          ((Real.exp (-(‖jacobiXβ canonicalJacobiFrame 1 (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) :
            ℂ) +
          ((Real.exp (-(‖jacobiXβ canonicalJacobiFrame 2 (R • (u : ConfigSpace))‖ ^ 2)) : ℝ) :
            ℂ) := by
      ext u; rw [threeBodyPotential_def, Fin.sum_univ_three, add_assoc]
    exact (((hterm 0).add (hterm 1)).add (hterm 2)).congr fun u ↦ (congrFun hsum u).symm
  have hV_mem : MemLp (fun u : HyperSphere ↦
      threeBodyPotential canonicalJacobiFrame V (R • (u : ConfigSpace))) 2 hyperSphereMeasure :=
    ContinuousMap.memLp hyperSphereMeasure ℂ (⟨_, hV_cont⟩ : C(HyperSphere, ℂ))
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hφ_eq : ContinuousMap.toLp 2 hyperSphereMeasure ℂ φcont = 0 := h0
    have hpt : (φcont : HyperSphere → ℂ) = 0 := by
      have hae : (φcont : HyperSphere → ℂ) =ᵐ[hyperSphereMeasure] 0 :=
        (φcont.coeFn_toLp (p := 2) (𝕜 := ℂ) hyperSphereMeasure).symm.trans
          (hφ_eq ▸ Lp.coeFn_zero ℂ 2 hyperSphereMeasure)
      exact Continuous.ae_eq_iff_eq hyperSphereMeasure φcont.continuous continuous_zero |>.mp hae
    let u₀ : HyperSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hval := congrFun hpt u₀
    simp [φcont] at hval
  exact ⟨hV_mem, hφ_ne,
    integral_star_Y_mul_potential_hasSum (threeBodyPotential canonicalJacobiFrame V) hV_mem φ 0⟩

end Papers.arxiv_2206_07374
