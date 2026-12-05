module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingwei Meng, Zhen Zhang, Jérôme Darbon,
   George Em Karniadakis, "SympOCnet: Solving Optimal Control Problems with Applications to
   High-Dimensional Multiagent Path Planning Problems", arXiv:2201.05475,
   https://arxiv.org/abs/2201.05475, DOI: https://doi.org/10.1137/22m1472206. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05475.UnconstrainedControl
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Multi-Case Offline-Online Training and Latent Phase-Space Augmentation

Formalization under standard Lean axioms of Section 5.2 (`numerical_uncertain.tex`) of
`arXiv:2201.05475`, covering multi-case offline-online SympOCnet training with uncertain initial
positions and Hamiltonian phase-space dimension augmentation via latent variables:

1. **Offline-online multi-case SympOCnet training**: multi-case summed loss `sympMultiCaseLoss`
   sharing a single symplectic map `φ` across `K` initial/terminal boundary pairs, per-case online
   loss `sympOnlineLoss` with frozen `φ`, nonnegativity and zero-loss characterizations, and exact
   separability showing that simultaneous online minimization of `sympMultiCaseLoss` across `K`
   cases is equivalent to independent per-case global minimization of `sympOnlineLoss`.
2. **Latent phase-space augmentation**: augmented Hamiltonian
   $H(x_1, x_2, p_1, p_2) = H_1(x_1, p_1) + \frac{1}{2}\|p_2\|^2$ on the $\ell^2$ orthogonal
   direct sum `WithLp 2 (E₁ × E₂)`, preservation of $C^k$ smoothness, exact decoupling of the
   Hamiltonian ODE into the original system for `H₁` and latent free-particle equations
   $\dot{x}_2(s) = p_2(s)$, $\dot{p}_2(s) = 0$, affine representation of latent trajectories on
   preconnected intervals containing `0`, and zero-momentum lifting equivalence
   `isHamiltonianODECurveOn_latentZeroLift_iff` without differentiability assumptions on `H₁`.

## Main declarations

- **Offline-online multi-case losses**: `sympMultiCaseLoss`, `sympMultiCaseLoss_nonneg`,
  `sympMultiCaseLoss_eq_zero_iff`, `sympOnlineLoss`, `sympOnlineLoss_nonneg`,
  `sympOnlineLoss_eq_zero_iff`, `sum_sympOnlineLoss_eq_sympMultiCaseLoss`,
  `forall_le_sympMultiCaseLoss_iff`, `isMinOn_univ_sympMultiCaseLoss_iff`,
  `sympMultiCaseLoss_gSympNet_eq_zero_of_integrable`.
- **Latent phase-space augmentation**: `latentAugHamiltonian`, `contDiff_latentAugHamiltonian`,
  `differentiableAt_latentAugHamiltonian_iff`, `latentZeroLift`,
  `latentAugHamiltonian_latentZeroLift`, `hamiltonianVectorField_latentAugHamiltonian`,
  `hamiltonianVectorField_latentAugHamiltonian_latentZeroLift`,
  `isHamiltonianODECurveOn_latentAugHamiltonian_iff`,
  `isHamiltonianODECurveOn_latentAugHamiltonian_iff_hasDerivAt_gradient`,
  `latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian`,
  `latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian_Icc`,
  `isHamiltonianODECurveOn_latentZeroLift_iff`.

## Source correspondence

From `arXiv:2201.05475`, `numerical_uncertain.tex`:
- Offline training with one shared SympNet `φ` and `K` tuples `{(y_{0k}, u_k, q_{0k})}_k`, online
  L-BFGS stage with frozen `φ`, and simultaneous multi-case online loss summation (lines 91–93,
  107): `sympMultiCaseLoss`, `sympOnlineLoss`, `sum_sympOnlineLoss_eq_sympMultiCaseLoss`,
  `forall_le_sympMultiCaseLoss_iff`, `isMinOn_univ_sympMultiCaseLoss_iff`.
- Latent phase-space dimension augmentation
  $H(x_1, x_2, p_1, p_2) = H_{\epsilon, a}(x_1, p_1) + \frac{1}{2}\|p_2\|^2$ (lines 101–105):
  `latentAugHamiltonian`, `contDiff_latentAugHamiltonian`, `latentZeroLift`,
  `isHamiltonianODECurveOn_latentAugHamiltonian_iff`,
  `latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian`,
  `isHamiltonianODECurveOn_latentZeroLift_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05475

open Dynamics NeuralNetwork Set
open scoped InnerProductSpace Topology

/-! ### Offline-Online Multi-Case SympOCnet Training -/

section OfflineOnlineMultiCase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Multi-case SympOCnet loss
$\sum_{k=1}^K \mathcal{L}(\varphi, y_{0k}, q_{0k}, u_k; x_{0k}, x_{Tk})$ sharing one symplectic
map `φ` across `K` initial/terminal endpoint pairs `(x₀ k, xT k)`. -/
noncomputable def sympMultiCaseLoss (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, sympLoss H lam φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts

lemma sympMultiCaseLoss_def (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ) :
    sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts =
      ∑ k : Fin K, sympLoss H lam φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts := by rfl

@[simp, grind =] lemma sympMultiCaseLoss_apply (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E) {N : ℕ} (pts : Fin N → ℝ) :
    sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts =
      ∑ k : Fin K, sympLoss H lam φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts := by rfl

/-- For `0 ≤ lam`, `sympMultiCaseLoss` is nonnegative. -/
theorem sympMultiCaseLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (H : E × E → ℝ)
    (φ : E × E → E × E) {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E)
    {N : ℕ} (pts : Fin N → ℝ) :
    0 ≤ sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts :=
  Finset.sum_nonneg fun k _ ↦
    sympLoss_nonneg hlam H φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts

/-- For `0 ≤ lam`, `sympMultiCaseLoss` vanishes iff every case loss vanishes. -/
theorem sympMultiCaseLoss_eq_zero_iff_sympLoss {lam : ℝ} (hlam : 0 ≤ lam) {H : E × E → ℝ}
    {φ : E × E → E × E} {K : ℕ} {y₀ q₀ u : Fin K → E} {T : ℝ} {x₀ xT : Fin K → E}
    {N : ℕ} {pts : Fin N → ℝ} :
    sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts = 0 ↔
      ∀ k : Fin K, sympLoss H lam φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts = 0 := by
  rw [sympMultiCaseLoss_apply, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sympLoss_nonneg hlam H φ (y₀ k) (q₀ k) (u k) T (x₀ k) (xT k) pts]
  simp

/-- For `0 < lam`, `sympMultiCaseLoss` vanishes iff the Hamiltonian residual loss and both
boundary conditions vanish simultaneously for every case `k : Fin K`. -/
theorem sympMultiCaseLoss_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) {H : E × E → ℝ}
    {φ : E × E → E × E} {K : ℕ} {y₀ q₀ u : Fin K → E} {T : ℝ} {x₀ xT : Fin K → E}
    {N : ℕ} {pts : Fin N → ℝ} :
    sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts = 0 ↔
      ∀ k : Fin K, sympResLoss H φ (y₀ k) (q₀ k) (u k) pts = 0 ∧
        (φ (y₀ k, q₀ k)).1 = x₀ k ∧ (φ (y₀ k + T • u k, q₀ k)).1 = xT k := by
  rw [sympMultiCaseLoss_eq_zero_iff_sympLoss hlam.le]
  exact forall_congr' fun k ↦ sympLoss_eq_zero_iff hlam

/-- Single-case online training objective in `(y₀, q₀, u)` with offline-trained map `φ` frozen and
exact initial/terminal positions `(x₀, xT)` revealed. -/
noncomputable def sympOnlineLoss (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    (x₀ xT : E) (T : ℝ) {N : ℕ} (pts : Fin N → ℝ) (w : E × E × E) : ℝ :=
  sympLoss H lam φ w.1 w.2.1 w.2.2 T x₀ xT pts

lemma sympOnlineLoss_def (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    (x₀ xT : E) (T : ℝ) {N : ℕ} (pts : Fin N → ℝ) :
    sympOnlineLoss H lam φ x₀ xT T pts =
      fun w ↦ sympLoss H lam φ w.1 w.2.1 w.2.2 T x₀ xT pts := by rfl

@[simp, grind =] lemma sympOnlineLoss_apply (H : E × E → ℝ) (lam : ℝ) (φ : E × E → E × E)
    (x₀ xT : E) (T : ℝ) {N : ℕ} (pts : Fin N → ℝ) (w : E × E × E) :
    sympOnlineLoss H lam φ x₀ xT T pts w =
      sympLoss H lam φ w.1 w.2.1 w.2.2 T x₀ xT pts := by rfl

/-- For `0 ≤ lam`, `sympOnlineLoss` is nonnegative. -/
theorem sympOnlineLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (H : E × E → ℝ)
    (φ : E × E → E × E) (x₀ xT : E) (T : ℝ) {N : ℕ} (pts : Fin N → ℝ) (w : E × E × E) :
    0 ≤ sympOnlineLoss H lam φ x₀ xT T pts w :=
  sympLoss_nonneg hlam H φ w.1 w.2.1 w.2.2 T x₀ xT pts

/-- For `0 < lam`, `sympOnlineLoss` vanishes at `w = (y₀, q₀, u)` iff the Hamiltonian residual
loss vanishes and both endpoint conditions `(φ (y₀, q₀)).1 = x₀`,
`(φ (y₀ + T • u, q₀)).1 = xT` hold. -/
theorem sympOnlineLoss_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) {H : E × E → ℝ}
    {φ : E × E → E × E} {x₀ xT : E} {T : ℝ} {N : ℕ} {pts : Fin N → ℝ} {w : E × E × E} :
    sympOnlineLoss H lam φ x₀ xT T pts w = 0 ↔
      sympResLoss H φ w.1 w.2.1 w.2.2 pts = 0 ∧
        (φ (w.1, w.2.1)).1 = x₀ ∧ (φ (w.1 + T • w.2.2, w.2.1)).1 = xT :=
  sympLoss_eq_zero_iff hlam

/-- With fixed `φ`, the multi-case objective `sympMultiCaseLoss` equals the sum of independent
per-case online objectives `sympOnlineLoss`. -/
theorem sum_sympOnlineLoss_eq_sympMultiCaseLoss (H : E × E → ℝ) (lam : ℝ)
    (φ : E × E → E × E) {K : ℕ} (y₀ q₀ u : Fin K → E) (T : ℝ) (x₀ xT : Fin K → E)
    {N : ℕ} (pts : Fin N → ℝ) :
    (∑ k : Fin K, sympOnlineLoss H lam φ (x₀ k) (xT k) T pts (y₀ k, q₀ k, u k)) =
      sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts := by
  rfl

/-- **Exact per-case separability of simultaneous online training**: with shared map `φ` fixed, a
collection of latent tuples `(y₀, q₀, u)` globally minimizes `sympMultiCaseLoss` across all `K`
test cases iff for every case `k`, `(y₀ k, q₀ k, u k)` globally minimizes its own case objective
`sympOnlineLoss H lam φ (x₀ k) (xT k) T pts`. -/
theorem forall_le_sympMultiCaseLoss_iff {H : E × E → ℝ} {lam : ℝ} {φ : E × E → E × E}
    {K : ℕ} {y₀ q₀ u : Fin K → E} {T : ℝ} {x₀ xT : Fin K → E} {N : ℕ} {pts : Fin N → ℝ} :
    (∀ y₀' q₀' u' : Fin K → E,
      sympMultiCaseLoss H lam φ y₀ q₀ u T x₀ xT pts ≤
        sympMultiCaseLoss H lam φ y₀' q₀' u' T x₀ xT pts) ↔
      ∀ k : Fin K, ∀ w : E × E × E,
        sympOnlineLoss H lam φ (x₀ k) (xT k) T pts (y₀ k, q₀ k, u k) ≤
          sympOnlineLoss H lam φ (x₀ k) (xT k) T pts w := by
  constructor
  · intro hmin k w
    let y₀' : Fin K → E := Function.update y₀ k w.1
    let q₀' : Fin K → E := Function.update q₀ k w.2.1
    let u' : Fin K → E := Function.update u k w.2.2
    have hle := hmin y₀' q₀' u'
    rw [← sum_sympOnlineLoss_eq_sympMultiCaseLoss, ← sum_sympOnlineLoss_eq_sympMultiCaseLoss,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hle
    have herase :
        (∑ j ∈ Finset.univ.erase k,
            sympOnlineLoss H lam φ (x₀ j) (xT j) T pts (y₀' j, q₀' j, u' j)) =
          ∑ j ∈ Finset.univ.erase k,
            sympOnlineLoss H lam φ (x₀ j) (xT j) T pts (y₀ j, q₀ j, u j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      simp [y₀', q₀', u', hjk]
    have hk : sympOnlineLoss H lam φ (x₀ k) (xT k) T pts (y₀' k, q₀' k, u' k) =
        sympOnlineLoss H lam φ (x₀ k) (xT k) T pts w := by
      simp [y₀', q₀', u']
    linarith
  · intro hmin y₀' q₀' u'
    rw [← sum_sympOnlineLoss_eq_sympMultiCaseLoss, ← sum_sympOnlineLoss_eq_sympMultiCaseLoss]
    exact Finset.sum_le_sum fun k _ ↦ hmin k (y₀' k, q₀' k, u' k)

/-- `IsMinOn` formulation of simultaneous multi-case online training separability across `K`
cases. -/
theorem isMinOn_univ_sympMultiCaseLoss_iff {H : E × E → ℝ} {lam : ℝ} {φ : E × E → E × E}
    {K : ℕ} {y₀ q₀ u : Fin K → E} {T : ℝ} {x₀ xT : Fin K → E} {N : ℕ} {pts : Fin N → ℝ} :
    IsMinOn (fun p : (Fin K → E) × (Fin K → E) × (Fin K → E) ↦
        sympMultiCaseLoss H lam φ p.1 p.2.1 p.2.2 T x₀ xT pts)
      Set.univ (y₀, q₀, u) ↔
      ∀ k : Fin K, IsMinOn (sympOnlineLoss H lam φ (x₀ k) (xT k) T pts)
        Set.univ (y₀ k, q₀ k, u k) := by
  constructor
  · intro h k w _
    exact forall_le_sympMultiCaseLoss_iff.mp
      (fun y₀' q₀' u' ↦ h (mem_univ (y₀', q₀', u'))) k w
  · rintro h ⟨y₀', q₀', u'⟩ _
    exact forall_le_sympMultiCaseLoss_iff.mpr (fun k w ↦ h k (mem_univ w)) y₀' q₀' u'

end OfflineOnlineMultiCase

section MultiCaseIntegrableGSympNet

/-- Multi-case zero-loss solvability when a single `GSympNet.eval net σ` reduces `H` to a
position-independent Hamiltonian `w ↦ H₀ w.2` and each case tuple `(y₀ k, q₀ k, u k)` matches its
initial/terminal pair `(x₀ k, xT k)` with `u k = gradient H₀ (q₀ k)`. -/
theorem sympMultiCaseLoss_gSympNet_eq_zero_of_integrable {n K : ℕ}
    (net : GSympNet n) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hH : Differentiable ℝ H)
    {H₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hH_comp : H ∘ GSympNet.eval net σ = fun w ↦ H₀ w.2)
    {y₀ q₀ u x₀ xT : Fin K → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k : Fin K, u k = gradient H₀ (q₀ k)) {T : ℝ}
    (hx₀ : ∀ k : Fin K, (GSympNet.eval net σ (y₀ k, q₀ k)).1 = x₀ k)
    (hxT : ∀ k : Fin K, (GSympNet.eval net σ (y₀ k + T • u k, q₀ k)).1 = xT k)
    (lam : ℝ) {N : ℕ} (pts : Fin N → ℝ) :
    sympMultiCaseLoss H lam (GSympNet.eval net σ) y₀ q₀ u T x₀ xT pts = 0 := by
  rw [sympMultiCaseLoss_apply]
  exact Finset.sum_eq_zero fun k _ ↦ sympLoss_gSympNet_eq_zero_of_integrable net hσ hH hH_comp
    (hu k) (hx₀ k) (hxT k) lam pts

end MultiCaseIntegrableGSympNet

/-! ### Latent Phase-Space Augmentation -/

section LatentAugHamiltonianDefs

/-- Augmented Hamiltonian $H((x_1, x_2), (p_1, p_2)) = H_1(x_1, p_1) + \frac{1}{2}\|p_2\|^2$ on
the $\ell^2$ direct-sum phase space `WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)`. -/
noncomputable def latentAugHamiltonian {E₁ E₂ : Type*} [Norm E₂] (H₁ : E₁ × E₁ → ℝ)
    (z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)) : ℝ :=
  H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1) + (1 / 2 : ℝ) * ‖(WithLp.ofLp z.2).2‖ ^ 2

lemma latentAugHamiltonian_def {E₁ E₂ : Type*} [Norm E₂] (H₁ : E₁ × E₁ → ℝ) :
    latentAugHamiltonian (E₂ := E₂) H₁ = fun z ↦
      H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1) +
        (1 / 2 : ℝ) * ‖(WithLp.ofLp z.2).2‖ ^ 2 := by rfl

@[simp, grind =] lemma latentAugHamiltonian_apply {E₁ E₂ : Type*} [Norm E₂]
    (H₁ : E₁ × E₁ → ℝ) (z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)) :
    latentAugHamiltonian H₁ z =
      H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1) +
        (1 / 2 : ℝ) * ‖(WithLp.ofLp z.2).2‖ ^ 2 := by rfl

@[grind =] lemma latentAugHamiltonian_toLp {E₁ E₂ : Type*} [Norm E₂]
    (H₁ : E₁ × E₁ → ℝ) (x₁ p₁ : E₁) (x₂ p₂ : E₂) :
    latentAugHamiltonian H₁ (WithLp.toLp 2 (x₁, x₂), WithLp.toLp 2 (p₁, p₂)) =
      H₁ (x₁, p₁) + (1 / 2 : ℝ) * ‖p₂‖ ^ 2 := by rfl

/-- Zero-momentum phase-space lift $z_1 = (x_1, p_1) \mapsto ((x_1, x_2), (p_1, 0))$ embedding
an original phase-space point with latent position `x₂` and zero latent momentum. -/
def latentZeroLift {E₁ E₂ : Type*} [Zero E₂] (x₂ : E₂) (z₁ : E₁ × E₁) :
    WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) :=
  (WithLp.toLp 2 (z₁.1, x₂), WithLp.toLp 2 (z₁.2, 0))

lemma latentZeroLift_def {E₁ E₂ : Type*} [Zero E₂] (x₂ : E₂) :
    latentZeroLift x₂ =
      fun z₁ : E₁ × E₁ ↦ (WithLp.toLp 2 (z₁.1, x₂), WithLp.toLp 2 (z₁.2, 0)) := by rfl

@[simp, grind =] lemma latentZeroLift_apply {E₁ E₂ : Type*} [Zero E₂] (x₂ : E₂)
    (z₁ : E₁ × E₁) :
    latentZeroLift x₂ z₁ = (WithLp.toLp 2 (z₁.1, x₂), WithLp.toLp 2 (z₁.2, 0)) := by rfl

/-- Evaluating `latentAugHamiltonian H₁` at `latentZeroLift x₂ z₁` recovers `H₁ z₁`. -/
@[grind =] lemma latentAugHamiltonian_latentZeroLift {E₁ E₂ : Type*} [SeminormedAddCommGroup E₂]
    (H₁ : E₁ × E₁ → ℝ) (x₂ : E₂) (z₁ : E₁ × E₁) :
    latentAugHamiltonian H₁ (latentZeroLift x₂ z₁) = H₁ z₁ := by
  simp

end LatentAugHamiltonianDefs

section LatentAugSmoothness

/-- `latentAugHamiltonian H₁` inherits `ContDiff ℝ k` regularity from `H₁` for any smoothness
exponent `k : WithTop ℕ∞`. -/
theorem contDiff_latentAugHamiltonian {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {k : WithTop ℕ∞} {H₁ : E₁ × E₁ → ℝ} (hH₁ : ContDiff ℝ k H₁) :
    ContDiff ℝ k (latentAugHamiltonian (E₂ := E₂) H₁) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hfst1 : ContDiff ℝ k
      (fun z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp z.1).1) :=
    contDiff_fst.comp (e.contDiff.comp contDiff_fst)
  have hfst2 : ContDiff ℝ k
      (fun z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp z.2).1) :=
    contDiff_fst.comp (e.contDiff.comp contDiff_snd)
  have hsnd2 : ContDiff ℝ k
      (fun z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) ↦ (WithLp.ofLp z.2).2) :=
    contDiff_snd.comp (e.contDiff.comp contDiff_snd)
  exact (hH₁.comp (hfst1.prodMk hfst2)).add (contDiff_const.mul (hsnd2.norm_sq (𝕜 := ℝ)))

/-- `latentAugHamiltonian H₁` is differentiable at `z` iff `H₁` is differentiable at the
projected phase-space point `((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)`. -/
theorem differentiableAt_latentAugHamiltonian_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {H₁ : E₁ × E₁ → ℝ} {z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)} :
    DifferentiableAt ℝ (latentAugHamiltonian (E₂ := E₂) H₁) z ↔
      DifferentiableAt ℝ H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1) := by
  let π₁ : (WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)) →L[ℝ] E₁ × E₁ :=
    ((WithLp.fstL 2 ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((WithLp.fstL 2 ℝ E₁ E₂).comp (ContinuousLinearMap.snd ℝ _ _))
  let π₂ : (WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)) →L[ℝ] E₂ :=
    (WithLp.sndL 2 ℝ E₁ E₂).comp (ContinuousLinearMap.snd ℝ _ _)
  have hK₂ : DifferentiableAt ℝ (fun w ↦ (1 / 2 : ℝ) * ‖π₂ w‖ ^ 2) z :=
    (differentiableAt_const (1 / 2 : ℝ)).mul (π₂.differentiableAt.norm_sq (𝕜 := ℝ))
  constructor
  · intro hd
    have hcomp : DifferentiableAt ℝ (fun w ↦ H₁ (π₁ w)) z := by
      convert hd.sub hK₂ using 1
      ext w
      simp [π₁, π₂, WithLp.fstL, WithLp.sndL, WithLp.ofLp_fst, WithLp.ofLp_snd]
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm
    let ι : E₁ × E₁ → WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂) :=
      fun w₁ ↦ (e (w₁.1, (WithLp.ofLp z.1).2), e (w₁.2, (WithLp.ofLp z.2).2))
    have hι : DifferentiableAt ℝ ι ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1) :=
      (e.differentiableAt.comp _ (differentiableAt_fst.prodMk
        (differentiableAt_const _))).prodMk
        (e.differentiableAt.comp _ (differentiableAt_snd.prodMk (differentiableAt_const _)))
    have hιz : ι ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1) = z := by ext <;> rfl
    have heq : (fun w ↦ H₁ (π₁ w)) ∘ ι = H₁ := by
      ext w₁
      simp [ι, e, π₁, WithLp.fstL]
    rw [← heq]
    exact DifferentiableAt.comp _ (hιz.symm ▸ hcomp) hι
  · intro hH₁
    exact (DifferentiableAt.comp z hH₁ π₁.differentiableAt).add hK₂

end LatentAugSmoothness

private lemma hasDerivAt_withLp_prod_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {q : ℝ → WithLp 2 (E₁ × E₂)} {v₁ : E₁} {v₂ : E₂} {s : ℝ} :
    HasDerivAt q (WithLp.toLp 2 (v₁, v₂)) s ↔
      HasDerivAt (fun t ↦ (WithLp.ofLp (q t)).1) v₁ s ∧
        HasDerivAt (fun t ↦ (WithLp.ofLp (q t)).2) v₂ s := by
  constructor
  · intro hq
    exact ⟨(WithLp.fstL 2 ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt s hq,
      (WithLp.sndL 2 ℝ E₁ E₂).hasFDerivAt.comp_hasDerivAt s hq⟩
  · rintro ⟨h1, h2⟩
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.hasFDerivAt.comp_hasDerivAt s
      (h1.prodMk h2)

private lemma hasGradientAt_half_norm_sq {E₂ : Type*}
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (p₂ : E₂) :
    HasGradientAt (fun y : E₂ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) p₂ p₂ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hasStrictFDerivAt_norm_sq p₂).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, smul_eq_mul]
  ring

section LatentAugHamiltonianODE

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Where `H₁` is differentiable at `((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)`, the standard
Hamiltonian vector field of `latentAugHamiltonian H₁` decouples into the Hamiltonian vector field
of `H₁` on `E₁ × E₁` and the free-particle vector field `((WithLp.ofLp z.2).2, 0)` on `E₂ × E₂`. -/
theorem hamiltonianVectorField_latentAugHamiltonian {H₁ : E₁ × E₁ → ℝ}
    {z : WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)}
    (hH₁ : DifferentiableAt ℝ H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)) :
    (TauCeti.stdSymplecticForm (V := WithLp 2 (E₁ × E₂))).hamiltonianVectorField
        (latentAugHamiltonian H₁) z =
      (WithLp.toLp 2 (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁
          ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)).1, (WithLp.ofLp z.2).2),
       WithLp.toLp 2 (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁
          ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)).2, 0)) := by
  let π₁ : (WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)) →L[ℝ] E₁ × E₁ :=
    ((WithLp.fstL 2 ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((WithLp.fstL 2 ℝ E₁ E₂).comp (ContinuousLinearMap.snd ℝ _ _))
  let π₂ : (WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)) →L[ℝ] E₂ :=
    (WithLp.sndL 2 ℝ E₁ E₂).comp (ContinuousLinearMap.snd ℝ _ _)
  have hf1 : HasFDerivAt (fun w ↦ H₁ (π₁ w))
      ((fderiv ℝ H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)).comp π₁) z :=
    hH₁.hasFDerivAt.comp z π₁.hasFDerivAt
  have hf2 : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ‖π₂ w‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (π₂ z)).comp π₂)) z :=
    π₂.hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)
  have hf : HasFDerivAt (latentAugHamiltonian (E₂ := E₂) H₁)
      (((fderiv ℝ H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)).comp π₁) +
        (1 / 2 : ℝ) • (2 • (innerSL ℝ (π₂ z)).comp π₂)) z := hf1.add hf2
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, hf.fderiv]
  intro v
  rw [TauCeti.stdSymplecticForm_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_zero_left, add_zero, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, smul_eq_mul]
  have hω₁ := TauCeti.SymplecticForm.apply_hamiltonianVectorField
    (TauCeti.stdSymplecticForm (V := E₁)) H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)
    ((WithLp.ofLp v.1).1, (WithLp.ofLp v.2).1)
  rw [TauCeti.stdSymplecticForm_apply] at hω₁
  change _ = fderiv ℝ H₁ ((WithLp.ofLp z.1).1, (WithLp.ofLp z.2).1)
      ((WithLp.ofLp v.1).1, (WithLp.ofLp v.2).1) + 1 / 2 * (2 * ⟪(WithLp.ofLp z.2).2,
      (WithLp.ofLp v.2).2⟫_ℝ)
  linarith

/-- At any zero-momentum lift `latentZeroLift x₂ z₁`, the Hamiltonian vector field of
`latentAugHamiltonian H₁` pushes forward the Hamiltonian vector field of `H₁` with zero latent
components, requiring no differentiability assumption on `H₁`. -/
theorem hamiltonianVectorField_latentAugHamiltonian_latentZeroLift
    (H₁ : E₁ × E₁ → ℝ) (x₂ : E₂) (z₁ : E₁ × E₁) :
    (TauCeti.stdSymplecticForm (V := WithLp 2 (E₁ × E₂))).hamiltonianVectorField
        (latentAugHamiltonian H₁) (latentZeroLift x₂ z₁) =
      (WithLp.toLp 2
         (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁ z₁).1, 0),
       WithLp.toLp 2
         (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁ z₁).2, 0)) := by
  by_cases hH₁ : DifferentiableAt ℝ H₁ z₁
  · simpa [latentZeroLift_apply] using
      hamiltonianVectorField_latentAugHamiltonian (z := latentZeroLift x₂ z₁) hH₁
  · have hnot : ¬ DifferentiableAt ℝ (latentAugHamiltonian (E₂ := E₂) H₁)
        (latentZeroLift x₂ z₁) := by
      rw [differentiableAt_latentAugHamiltonian_iff]
      simpa [latentZeroLift_apply] using hH₁
    have hz₀ : (TauCeti.stdSymplecticForm (V := WithLp 2 (E₁ × E₂))).hamiltonianVectorField
        (latentAugHamiltonian H₁) (latentZeroLift x₂ z₁) = 0 :=
      (TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff _ _ _).mpr
        (fderiv_zero_of_not_differentiableAt hnot)
    have h₁₀ : (TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁ z₁ = 0 :=
      (TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff _ _ _).mpr
        (fderiv_zero_of_not_differentiableAt hH₁)
    rw [hz₀, h₁₀]
    rfl

/-- **Exact Hamiltonian ODE decoupling for latent phase-space augmentation**: when `H₁` is
differentiable along the projected curve `(x₁(s), p₁(s))`, a phase-space curve `z` solves the
Hamiltonian ODE for `latentAugHamiltonian H₁` on `I` iff `(x₁, p₁)` solves the Hamiltonian ODE
for `H₁` on `I` and the latent coordinates satisfy the free-particle equations
`x₂'(s) = p₂(s)` and `p₂'(s) = 0` on `I`. -/
theorem isHamiltonianODECurveOn_latentAugHamiltonian_iff {H₁ : E₁ × E₁ → ℝ}
    {z : ℝ → WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)} {I : Set ℝ}
    (hH₁ : ∀ s ∈ I, DifferentiableAt ℝ H₁ ((WithLp.ofLp (z s).1).1, (WithLp.ofLp (z s).2).1)) :
    IsHamiltonianODECurveOn (latentAugHamiltonian H₁) z I ↔
      IsHamiltonianODECurveOn H₁
        (fun t ↦ ((WithLp.ofLp (z t).1).1, (WithLp.ofLp (z t).2).1)) I ∧
      ∀ s ∈ I,
        HasDerivAt (fun t ↦ (WithLp.ofLp (z t).1).2) ((WithLp.ofLp (z s).2).2) s ∧
        HasDerivAt (fun t ↦ (WithLp.ofLp (z t).2).2) 0 s := by
  simp only [isHamiltonianODECurveOn_iff]
  constructor
  · intro hz
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hzs := hz s hs
      rw [hamiltonianVectorField_latentAugHamiltonian (hH₁ s hs)] at hzs
      exact (hasDerivAt_withLp_prod_iff.mp hzs.fst).1.prodMk
        (hasDerivAt_withLp_prod_iff.mp hzs.snd).1
    · have hzs := hz s hs
      rw [hamiltonianVectorField_latentAugHamiltonian (hH₁ s hs)] at hzs
      exact ⟨(hasDerivAt_withLp_prod_iff.mp hzs.fst).2,
        (hasDerivAt_withLp_prod_iff.mp hzs.snd).2⟩
  · rintro ⟨hz1, hlat⟩ s hs
    rw [hamiltonianVectorField_latentAugHamiltonian (hH₁ s hs)]
    have hq : HasDerivAt (fun t ↦ (z t).1)
        (WithLp.toLp 2 (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁
          ((WithLp.ofLp (z s).1).1, (WithLp.ofLp (z s).2).1)).1, (WithLp.ofLp (z s).2).2)) s :=
      hasDerivAt_withLp_prod_iff.mpr ⟨(hz1 s hs).fst, (hlat s hs).1⟩
    have hp : HasDerivAt (fun t ↦ (z t).2)
        (WithLp.toLp 2 (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁
          ((WithLp.ofLp (z s).1).1, (WithLp.ofLp (z s).2).1)).2, 0)) s :=
      hasDerivAt_withLp_prod_iff.mpr ⟨(hz1 s hs).snd, (hlat s hs).2⟩
    exact hq.prodMk hp

/-- Explicit gradient form of `isHamiltonianODECurveOn_latentAugHamiltonian_iff`. -/
theorem isHamiltonianODECurveOn_latentAugHamiltonian_iff_hasDerivAt_gradient
    {H₁ : E₁ × E₁ → ℝ} {z : ℝ → WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)} {I : Set ℝ}
    (hH₁ : ∀ s ∈ I, DifferentiableAt ℝ H₁ ((WithLp.ofLp (z s).1).1, (WithLp.ofLp (z s).2).1)) :
    IsHamiltonianODECurveOn (latentAugHamiltonian H₁) z I ↔
      ∀ s ∈ I,
        HasDerivAt (fun t ↦ (WithLp.ofLp (z t).1).1)
          (gradient (fun p₁ ↦ H₁ ((WithLp.ofLp (z s).1).1, p₁)) (WithLp.ofLp (z s).2).1) s ∧
        HasDerivAt (fun t ↦ (WithLp.ofLp (z t).2).1)
          (-gradient (fun x₁ ↦ H₁ (x₁, (WithLp.ofLp (z s).2).1)) (WithLp.ofLp (z s).1).1) s ∧
        HasDerivAt (fun t ↦ (WithLp.ofLp (z t).1).2) ((WithLp.ofLp (z s).2).2) s ∧
        HasDerivAt (fun t ↦ (WithLp.ofLp (z t).2).2) 0 s := by
  rw [isHamiltonianODECurveOn_latentAugHamiltonian_iff hH₁,
    isHamiltonianODECurveOn_iff_hasDerivAt_gradient hH₁]
  exact ⟨fun ⟨h1, h2⟩ s hs ↦ ⟨(h1 s hs).1, (h1 s hs).2, (h2 s hs).1, (h2 s hs).2⟩,
    fun h ↦ ⟨fun s hs ↦ ⟨(h s hs).1, (h s hs).2.1⟩, fun s hs ↦ (h s hs).2.2⟩⟩

/-- **Affine latent trajectory representation**: on any preconnected time set `I` with `0 ∈ I`
along which `H₁` is differentiable on the projected curve, any solution `z` of the augmented
Hamiltonian ODE satisfies `x₂(s) = x₂(0) + s • p₂(0)` and `p₂(s) = p₂(0)` for all `s ∈ I`. -/
theorem latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian
    {H₁ : E₁ × E₁ → ℝ} {z : ℝ → WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)} {I : Set ℝ}
    (hI : IsPreconnected I) (h0 : (0 : ℝ) ∈ I)
    (hH₁ : ∀ s ∈ I, DifferentiableAt ℝ H₁ ((WithLp.ofLp (z s).1).1, (WithLp.ofLp (z s).2).1))
    (hz : IsHamiltonianODECurveOn (latentAugHamiltonian H₁) z I) {s : ℝ} (hs : s ∈ I) :
    (WithLp.ofLp (z s).1).2 = (WithLp.ofLp (z 0).1).2 + s • (WithLp.ofLp (z 0).2).2 ∧
      (WithLp.ofLp (z s).2).2 = (WithLp.ofLp (z 0).2).2 := by
  have hlat := ((isHamiltonianODECurveOn_latentAugHamiltonian_iff hH₁).mp hz).2
  let w : ℝ → E₂ × E₂ := fun t ↦ ((WithLp.ofLp (z t).1).2, (WithLp.ofLp (z t).2).2)
  have hw : ∀ t ∈ I, HasDerivAt w
      ((TauCeti.stdSymplecticForm (V := E₂)).hamiltonianVectorField
        (Dynamics.integrableHamiltonian fun y : E₂ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (w t)) t := by
    intro r hr
    rw [Dynamics.stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian,
      (hasGradientAt_half_norm_sq (w r).2).gradient]
    exact (hlat r hr).1.prodMk (hlat r hr).2
  have haff := Dynamics.eq_unperturbedOrbit_of_hasDerivAt_integrableHamiltonian hI hw h0 hs
  rw [(hasGradientAt_half_norm_sq (w 0).2).gradient, sub_zero] at haff
  exact Prod.ext_iff.mp haff

/-- Specialization of `latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian` to
`[0, T]` with `0 ≤ T`. -/
theorem latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian_Icc
    {H₁ : E₁ × E₁ → ℝ} {z : ℝ → WithLp 2 (E₁ × E₂) × WithLp 2 (E₁ × E₂)} {T : ℝ} (hT : 0 ≤ T)
    (hH₁ : ∀ s ∈ Icc 0 T,
      DifferentiableAt ℝ H₁ ((WithLp.ofLp (z s).1).1, (WithLp.ofLp (z s).2).1))
    (hz : IsHamiltonianODECurveOn (latentAugHamiltonian H₁) z (Icc 0 T))
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    (WithLp.ofLp (z s).1).2 = (WithLp.ofLp (z 0).1).2 + s • (WithLp.ofLp (z 0).2).2 ∧
      (WithLp.ofLp (z s).2).2 = (WithLp.ofLp (z 0).2).2 :=
  latent_eq_affine_of_isHamiltonianODECurveOn_latentAugHamiltonian isPreconnected_Icc
    (left_mem_Icc.mpr hT) hH₁ hz hs

/-- **Exact zero-momentum lifting equivalence**: for any `H₁ : E₁ × E₁ → ℝ` (with no
differentiability assumptions on `H₁`), any constant latent position `x₂ : E₂`, and any curve
`z₁ : ℝ → E₁ × E₁`, `s ↦ latentZeroLift x₂ (z₁ s)` solves the Hamiltonian ODE for
`latentAugHamiltonian H₁` on `I` iff `z₁` solves the Hamiltonian ODE for `H₁` on `I`. -/
theorem isHamiltonianODECurveOn_latentZeroLift_iff
    (H₁ : E₁ × E₁ → ℝ) (x₂ : E₂) (z₁ : ℝ → E₁ × E₁) (I : Set ℝ) :
    IsHamiltonianODECurveOn (latentAugHamiltonian H₁) (fun s ↦ latentZeroLift x₂ (z₁ s)) I ↔
      IsHamiltonianODECurveOn H₁ z₁ I := by
  simp only [isHamiltonianODECurveOn_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [hamiltonianVectorField_latentAugHamiltonian_latentZeroLift]
  constructor
  · intro hz
    exact (hasDerivAt_withLp_prod_iff.mp hz.fst).1.prodMk
      (hasDerivAt_withLp_prod_iff.mp hz.snd).1
  · intro hz₁
    have hq : HasDerivAt (fun t ↦ WithLp.toLp 2 ((z₁ t).1, x₂))
        (WithLp.toLp 2 (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁
          (z₁ s)).1, 0)) s :=
      hasDerivAt_withLp_prod_iff.mpr ⟨hz₁.fst, hasDerivAt_const s x₂⟩
    have hp : HasDerivAt (fun t ↦ WithLp.toLp 2 ((z₁ t).2, (0 : E₂)))
        (WithLp.toLp 2 (((TauCeti.stdSymplecticForm (V := E₁)).hamiltonianVectorField H₁
          (z₁ s)).2, 0)) s :=
      hasDerivAt_withLp_prod_iff.mpr ⟨hz₁.snd, hasDerivAt_const s (0 : E₂)⟩
    exact hq.prodMk hp

end LatentAugHamiltonianODE

end Papers.arxiv_2201_05475
