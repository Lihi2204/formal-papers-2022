module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.NBody.HarmonicSpring
public import Papers.arxiv_2207_02582.SymmetryPuzzles

/-!
# A Hole in Shape Space, Harmonic Oscillators, and Involutive Symmetries

Formalization of Section 4 ("A hole in shape space and harmonic oscillators", lines 417–478) of
Richard Montgomery, *Dropping Bodies* (`arXiv:2207.02582v1`,
`Try4.tex`):

- **Harmonic oscillator normal-mode exception and eigenvalue sign analysis**: positive definiteness
  and center-of-mass invariance of the Hooke stiffness operator for the planar equal-mass
  unit-spring three-body system (`Papers.arxiv_2207_02582.planar_threeBody_unitSpring_posDef`),
  non-existence of negative-eigenvalue centered modes
  (`Papers.arxiv_2207_02582.not_exists_neg_eigenmode_planar_threeBody_harmonic`),
  failure of the oscillatory ansatz $\cos(\omega t) E_0$ under a negative eigenvalue
  (`Papers.arxiv_2207_02582.deriv_deriv_harmonicModeOrbit_zero_ne_of_neg_smul`,
  `Papers.arxiv_2207_02582.not_isSecondOrderSolOn_harmonicModeOrbit_of_neg_eigenmode`), and
  Montgomery's normal-mode brake exception shuttling between $E_0$ and $-E_0 = R_\pi E_0$ (the same
  point in oriented shape space) by passing through total collision $0$ at
  $t = \pi / (2\omega) = T / 4$ (`Papers.arxiv_2207_02582.harmonic_normal_mode_shape_exception`).
- **First resolution — failure of the shape-space projection to be a submersion at total
  collision**: on the centered planar three-body subspace `Dynamics.centerOfMassSubspace m ℂ`,
  the Hopf/Jacobi shape-space map `Dynamics.planarThreeBodyHopf` has surjective Fréchet
  derivative if and only if the configuration is not at total collision $q = 0$
  (`Papers.arxiv_2207_02582.planarThreeBodyHopf_submersion_iff_ne_totalCollision`), explaining
  why curves passing through the cone apex $0 \in \mathbb{R}^3$ project to smooth curves in
  shape space despite failing to lift smoothly through total collision.
- **Second resolution — rotation-related periodic brake endpoints force total collision at
  $T / 4$**: any $T$-periodic dropped orbit of a $C^1$ rotationally equivariant planar $N$-body
  system whose half-period configuration is a nontrivial rotation $R_\theta(q(0))$ ($\theta \ne 0$)
  passes through total collision $q(T / 4) = 0$
  (`Papers.arxiv_2207_02582.quarter_period_totalCollision_of_rotation_symm`), ruling out
  collision-free periodic gravitational brake orbits with rotation-related endpoints
  (`Papers.arxiv_2207_02582.not_exists_gravitationalDroppedOrbit_rotation_symm`).
- **Involutive symmetries, central inversion, and exclusion of $45^\circ$**: half-period endpoint
  involution and square-fixing
  (`Papers.arxiv_2207_02582.endpoint_involution_of_periodic_half_period_eq`,
  `Papers.arxiv_2207_02582.symm_apply_half_period_eq_of_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.symm_apply_symm_zero_eq_of_isDroppedOrbit`), planar general-position
  affine-isometry rigidity
  (`Papers.arxiv_2207_02582.affineIsometryEquiv_sq_eq_refl_of_fixes_general_position`),
  squaring of $R_\theta \circ \sigma$ for involutive permutations and freeness of $\mathrm{SO}(2)$
  away from total collision (`Papers.arxiv_2207_02582.rotation_comp_perm_sq_apply`,
  `Papers.arxiv_2207_02582.rotation_sq_eq_refl_of_comp_perm_sq_eq_self`), the unconditional
  $180^\circ$ central-inversion theorem for collision-free periodic gravitational brake orbits with
  rotation-transposition endpoints
  (`Papers.arxiv_2207_02582.central_inversion_of_gravitational_periodic_brake_rot_swap`), and
  impossibility of a $45^\circ$ rotation composed with a transposition
  (`Papers.arxiv_2207_02582.two_nsmul_pi_div_four_ne_zero`,
  `Papers.arxiv_2207_02582.rotation_pi_div_four_sq_ne_refl`,
  `Papers.arxiv_2207_02582.not_gravitational_periodic_brake_rot_pi_div_four_swap`).

## Main declarations

- `Papers.arxiv_2207_02582.planar_threeBody_unitSpring_posDef`,
  `Papers.arxiv_2207_02582.not_exists_neg_eigenmode_planar_threeBody_harmonic`,
  `Papers.arxiv_2207_02582.deriv_deriv_harmonicModeOrbit_zero_ne_of_neg_smul`,
  `Papers.arxiv_2207_02582.not_isSecondOrderSolOn_harmonicModeOrbit_of_neg_eigenmode`,
  `Papers.arxiv_2207_02582.harmonic_normal_mode_shape_exception`: Hooke spring positive
  definiteness, sign-slip counterexamples, and normal-mode shape-space exception passing through
  total collision.
- `Papers.arxiv_2207_02582.planarThreeBodyHopf_submersion_iff_ne_totalCollision`: shape-space
  fiber equivalence and exact submersion characterization away from total collision $0$.
- `Papers.arxiv_2207_02582.quarter_period_totalCollision_of_rotation_symm`,
  `Papers.arxiv_2207_02582.quarter_period_all_eq_of_rotation_add_symm`,
  `Papers.arxiv_2207_02582.not_exists_gravitationalDroppedOrbit_rotation_symm`,
  `Papers.arxiv_2207_02582.not_exists_gravitationalDroppedOrbit_rotation_add_symm`:
  quarter-period total collision under nontrivial rotational (and general orientation-preserving)
  endpoint symmetry and non-existence of rotation-related periodic gravitational dropped orbits.
- `Papers.arxiv_2207_02582.endpoint_involution_of_periodic_half_period_eq`,
  `Papers.arxiv_2207_02582.symm_apply_half_period_eq_of_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.symm_apply_symm_zero_eq_of_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.affineIsometryEquiv_sq_eq_refl_of_fixes_general_position`,
  `Papers.arxiv_2207_02582.rotation_comp_perm_sq_apply`,
  `Papers.arxiv_2207_02582.rotation_sq_eq_refl_of_comp_perm_sq_eq_self`,
  `Papers.arxiv_2207_02582.central_inversion_of_gravitational_periodic_brake_rot_add_swap`,
  `Papers.arxiv_2207_02582.central_inversion_of_gravitational_periodic_brake_rot_swap`,
  `Papers.arxiv_2207_02582.two_nsmul_pi_div_four_ne_zero`,
  `Papers.arxiv_2207_02582.rotation_pi_div_four_sq_ne_refl`,
  `Papers.arxiv_2207_02582.not_gravitational_periodic_brake_rot_pi_div_four_swap`,
  `Papers.arxiv_2207_02582.not_gravitational_periodic_brake_rot_pi_div_four_add_swap`: endpoint
  involution, affine triangle rigidity, $(R_\theta \circ \sigma)^2 = R_{2\theta}$, unconditional
  $180^\circ$ central inversion (for both pure rotation and general affine $R_\theta + v$) for
  gravitational brake orbits, and exclusion of $\pi / 4$.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`, Section 4):
- Section 4 (`lines 422–432`, `lines 440–442`): pairwise Hooke spring potential
  $V = \sum k_{ab} r_{ab}^2$, linear ODE $\ddot{q} = -A q$ on $\sum_a m_a q_a = 0$, eigenbasis of
  normal modes $q(t) = \cos(\omega_i t) E_i$ shuttling between $E_i$ and $-E_i = R_\pi E_i$ with
  identical oriented shape and passing through total collision $0$ at $t = \pi / (2\omega_i)$ —
  `Papers.arxiv_2207_02582.planar_threeBody_unitSpring_posDef`,
  `Papers.arxiv_2207_02582.not_exists_neg_eigenmode_planar_threeBody_harmonic`,
  `Papers.arxiv_2207_02582.deriv_deriv_harmonicModeOrbit_zero_ne_of_neg_smul`,
  `Papers.arxiv_2207_02582.not_isSecondOrderSolOn_harmonicModeOrbit_of_neg_eigenmode`,
  `Papers.arxiv_2207_02582.harmonic_normal_mode_shape_exception`.
- Section 4 (`lines 435–442`): restriction of the configuration-to-shape-space projection to the
  center-of-mass subspace failing to be a submersion exclusively at total collision $0$ —
  `Papers.arxiv_2207_02582.planarThreeBodyHopf_submersion_iff_ne_totalCollision`.
- Section 4 (`lines 444–452`): quarter-period rotational fixed point $q(T / 4) = R(q(T / 4))$
  forcing total collision and excluding periodic collision-free gravitational brake orbits with
  orientation-preserving congruent endpoints —
  `Papers.arxiv_2207_02582.quarter_period_totalCollision_of_rotation_symm`,
  `Papers.arxiv_2207_02582.quarter_period_all_eq_of_rotation_add_symm`,
  `Papers.arxiv_2207_02582.not_exists_gravitationalDroppedOrbit_rotation_symm`,
  `Papers.arxiv_2207_02582.not_exists_gravitationalDroppedOrbit_rotation_add_symm`.
- Section 4 (`lines 454–468`): evaluation of $q(t + T / 2) = F(q(t))$ yielding $q(0) = F^2(q(0))$,
  general-position rigidity $F^2 = \mathrm{Id}$, $(R \circ \sigma)^2 = R^2 = \mathrm{Id}$ away from
  total collision, and uniqueness of $180^\circ$ central inversion $R q_a = -q_a$ —
  `Papers.arxiv_2207_02582.endpoint_involution_of_periodic_half_period_eq`,
  `Papers.arxiv_2207_02582.symm_apply_half_period_eq_of_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.symm_apply_symm_zero_eq_of_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.affineIsometryEquiv_sq_eq_refl_of_fixes_general_position`,
  `Papers.arxiv_2207_02582.rotation_comp_perm_sq_apply`,
  `Papers.arxiv_2207_02582.rotation_sq_eq_refl_of_comp_perm_sq_eq_self`,
  `Papers.arxiv_2207_02582.central_inversion_of_gravitational_periodic_brake_rot_add_swap`,
  `Papers.arxiv_2207_02582.central_inversion_of_gravitational_periodic_brake_rot_swap`.
- Section 4 (`lines 470–474`): impossibility of a collision-free periodic gravitational brake orbit
  whose endpoints are related by $R_{\pi/4} \circ \sigma$ —
  `Papers.arxiv_2207_02582.two_nsmul_pi_div_four_ne_zero`,
  `Papers.arxiv_2207_02582.rotation_pi_div_four_sq_ne_refl`,
  `Papers.arxiv_2207_02582.not_gravitational_periodic_brake_rot_pi_div_four_swap`,
  `Papers.arxiv_2207_02582.not_gravitational_periodic_brake_rot_pi_div_four_add_swap`.

## Formalization Notes

In `Try4.tex` (`arXiv:2207.02582v1`), Section 4, line 428 writes the
normal-mode eigenvalue relation as $A E_i = -\omega_i^2 E_i$ with $\omega_i^2 > 0$ immediately
after introducing $\ddot{q} = -A q$ with $A$ positive definite on the center-of-mass subspace
$\sum_a m_a q_a = 0$ (lines 425–427). Because the minus sign is already factored into
$\ddot{q} = -A q$, positive definiteness of $A$ on $\sum_a m_a q_a = 0$ and oscillatory solutions
$q(t) = \cos(\omega_i t) E_i$ correspond to positive eigenvalues $A E_i = \omega_i^2 E_i$
($\omega_i > 0$): no nonzero centered configuration satisfies $A E_0 = -\omega^2 E_0$ on the
intended planar three-body harmonic oscillator
(`Papers.arxiv_2207_02582.not_exists_neg_eigenmode_planar_threeBody_harmonic`), and if an operator
$B$ satisfies $B E_0 = -\omega^2 E_0$ ($\omega > 0$, $E_0 \ne 0$) then $q(t) = \cos(\omega t) E_0$
satisfies $\ddot{q}(0) = -\omega^2 E_0 \ne \omega^2 E_0 = -B q(0)$ rather than $\ddot{q} = -B q$
(`Papers.arxiv_2207_02582.not_isSecondOrderSolOn_harmonicModeOrbit_of_neg_eigenmode`). The
repaired positive eigenvalue relation $A E_i = \omega_i^2 E_i$ yields all downstream statements of
Section 4 verbatim (`Papers.arxiv_2207_02582.harmonic_normal_mode_shape_exception`).
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped EuclideanSpace InnerProductSpace

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Harmonic oscillator normal modes, sign-slip counterexamples, and shape-space exception -/

section HarmonicException

/-- **Planar equal-mass unit-spring three-body stiffness properties**: on
$\mathrm{Fin}\, 3 \to \mathbb{R}^2$ with unit masses $m_a = 1$ and unit spring constants
$k_{ab} = 1$, `Dynamics.pairwiseSpringOp` is the mass-metric gradient operator of
`Dynamics.pairwiseSpringPotential`, maps `Dynamics.centerOfMassSubspace` into itself, is strictly
positive definite with respect to `Dynamics.massInner` on `Dynamics.centerOfMassSubspace`, and
acts on a nontrivial center-of-mass subspace. -/
theorem planar_threeBody_unitSpring_posDef :
    let m : Fin 3 → ℝ := fun _ ↦ 1
    let k : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let S := centerOfMassSubspace m (EuclideanSpace ℝ (Fin 2))
    (∀ q : Fin 3 → EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (pairwiseSpringPotential k) (massInnerSL m (pairwiseSpringOp m k q)) q) ∧
      (∀ q ∈ S, pairwiseSpringOp m k q ∈ S) ∧
      (∀ q ∈ S, q ≠ 0 → 0 < massInner m (pairwiseSpringOp m k q) q) ∧
      ∃ q ∈ S, q ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let q₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, 0]
  refine ⟨fun q ↦ hasFDerivAt_pairwiseSpringPotential (fun _ _ ↦ rfl) (fun _ ↦ one_ne_zero) q,
    fun q _ ↦ pairwiseSpringOp_mem_centerOfMassSubspace (fun _ _ ↦ rfl) (fun _ ↦ one_ne_zero) q,
    fun q hq hne ↦ massInner_pairwiseSpringOp_self_pos (fun _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ zero_lt_one) hq hne,
    q₀, ?_, ?_⟩
  · rw [mem_centerOfMassSubspace_iff, Fin.sum_univ_three]
    simp [q₀]
  · intro h0
    have h00 : (q₀ 0) 0 = 0 := by rw [h0]; rfl
    simp [q₀, e₀] at h00

/-- **Counterexample to negative centered eigenvalues**: on the planar equal-mass unit-spring
three-body harmonic oscillator, there exist no nonzero centered configuration $E_0$ and frequency
$\omega > 0$ satisfying $A E_0 = -\omega^2 E_0$. -/
theorem not_exists_neg_eigenmode_planar_threeBody_harmonic :
    ¬ ∃ (E₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ω : ℝ),
      E₀ ∈ centerOfMassSubspace (fun _ ↦ 1) (EuclideanSpace ℝ (Fin 2)) ∧
        E₀ ≠ 0 ∧ 0 < ω ∧
        pairwiseSpringOp (fun _ ↦ 1) (fun _ _ ↦ 1) E₀ = -(ω ^ 2) • E₀ := by
  rintro ⟨E₀, ω, hmem, hne, _, heq⟩
  exact pairwiseSpringOp_ne_nonpos_smul (fun _ ↦ zero_lt_one) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ zero_lt_one) hmem hne (neg_nonpos.mpr (sq_nonneg ω)) heq

/-- **Negative-eigenvalue obstruction**: if $B E_0 = -\omega^2 E_0$ with $\omega > 0$ and
$E_0 \ne 0$, then the oscillatory ansatz $q(t) = \cos(\omega t) E_0$ fails the second-order
equation $q''(0) = -B q(0)$ at $t = 0$. -/
theorem deriv_deriv_harmonicModeOrbit_zero_ne_of_neg_smul
    {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (Fin N → E) →L[ℝ] (Fin N → E)) {ω : ℝ} (hω : 0 < ω) {E₀ : Fin N → E}
    (hE₀ : E₀ ≠ 0) (hB : B E₀ = -(ω ^ 2) • E₀) :
    deriv (deriv (harmonicModeOrbit ω E₀)) 0 ≠ -B (harmonicModeOrbit ω E₀ 0) := by
  rw [(hasDerivAt_deriv_harmonicModeOrbit_smul ω E₀ 0).deriv, harmonicModeOrbit_zero_time, hB]
  simp only [neg_smul, neg_neg]
  intro heq
  have htwo : (2 * ω ^ 2) • E₀ = 0 := by
    have h1 : (2 * ω ^ 2) • E₀ = (ω ^ 2) • E₀ - -((ω ^ 2) • E₀) := by module
    rw [heq, sub_self] at h1
    exact h1
  have hpos : 0 < 2 * ω ^ 2 := by positivity
  exact hE₀ ((smul_eq_zero.mp htwo).resolve_left hpos.ne')

/-- **Counterexample to the oscillatory ansatz under a negative eigenvalue**: for any continuous
linear operator $B$ on $\mathrm{Fin}\, N \to E$, nonzero configuration $E_0 \ne 0$, and $\omega > 0$
satisfying $B E_0 = -\omega^2 E_0$, the standing wave $q(t) = \cos(\omega t) E_0$ does not solve
$\ddot{q} = -B q$ on $\mathbb{R}$. -/
theorem not_isSecondOrderSolOn_harmonicModeOrbit_of_neg_eigenmode
    {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : (Fin N → E) →L[ℝ] (Fin N → E)} {E₀ : Fin N → E} (hE₀ : E₀ ≠ 0)
    {ω : ℝ} (hω : 0 < ω) (hB : B E₀ = -(ω ^ 2) • E₀) :
    ¬ IsSecondOrderSolOn (-B) (harmonicModeOrbit ω E₀) Set.univ := by
  intro hsol
  have hd0 := (hsol.hasDerivAt_deriv (Set.mem_univ 0)).deriv
  exact deriv_deriv_harmonicModeOrbit_zero_ne_of_neg_smul B hω hE₀ hB hd0

private lemma finrank_centerOfMassSubspace_pos {N : ℕ} (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) :
    0 < Module.finrank ℝ (centerOfMassSubspace m E) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, by omega⟩
  have ha₀₁ : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  let q : Fin N → E := fun a ↦
    if a = a₀ then m a₁ • v else if a = a₁ then -(m a₀ • v) else 0
  have hq_mem : q ∈ centerOfMassSubspace m E := by
    rw [mem_centerOfMassSubspace_iff]
    have hsum : (∑ a : Fin N, m a • q a) =
        m a₀ • q a₀ + m a₁ • q a₁ +
          ∑ a ∈ (Finset.univ.erase a₀).erase a₁, m a • q a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha₀₁.symm, Finset.mem_univ a₁⟩),
        add_assoc]
    have hrest : ∑ a ∈ (Finset.univ.erase a₀).erase a₁, m a • q a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha₁ : a ≠ a₁ := (Finset.mem_erase.mp ha).1
      have ha₀ : a ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      simp [q, ha₀, ha₁]
    rw [hsum, hrest, add_zero]
    simp only [q, ↓reduceIte, ha₀₁.symm, smul_neg, smul_smul]
    rw [mul_comm (m a₀) (m a₁), add_neg_cancel]
  have hq_ne : (⟨q, hq_mem⟩ : centerOfMassSubspace m E) ≠ 0 := by
    intro hzero
    have hqa₀ : q a₀ = 0 := congr_fun (congr_arg Subtype.val hzero) a₀
    simp only [q, ↓reduceIte] at hqa₀
    exact hv ((smul_eq_zero.mp hqa₀).resolve_left (hm a₁).ne')
  have : Nontrivial (centerOfMassSubspace m E) := ⟨⟨⟨q, hq_mem⟩, 0, hq_ne⟩⟩
  exact Module.finrank_pos

/-- **Planar harmonic normal-mode shape-space exception**: on any oriented two-dimensional real
inner-product space $(E, o)$, for $N \ge 2$ strictly positive masses and symmetric off-diagonally
positive spring constants:
1. `Dynamics.centerOfMassSubspace m E` has positive dimension and admits a basis of eigenvectors
   $b_i$ of `Dynamics.pairwiseSpringOp m k` with strictly positive frequencies $\omega_i > 0$
   satisfying $A_{m,k} b_i = \omega_i^2 b_i$; and
2. For every nonzero centered eigenmode $E_0 \in \mathrm{centerOfMassSubspace}\, m\, E$ and
   $\omega > 0$ with $A_{m,k} E_0 = \omega^2 E_0$, the trajectory
   $q(t) = \mathrm{harmonicModeOrbit}\, \omega\, E_0(t)$ with minimal positive period
   $T = 2\pi / \omega$ is a centered dropped orbit of $\ddot{q} = -A_{m,k} q$ whose distinct brake
   endpoints $q(0) = E_0$ and $q(T / 2) = -E_0 = R_\pi(q(0))$ project to the **same** point in
   `Dynamics.ShapeSpace o N` while passing through total collision $q(\pi / (2\omega)) = q(T / 4) =
   0$. -/
theorem harmonic_normal_mode_shape_exception
    {N : ℕ} (hN : 2 ≤ N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2))
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a)
    {k : Fin N → Fin N → ℝ} (hk_symm : ∀ a b, k a b = k b a)
    (hk_pos : ∀ a b, a ≠ b → 0 < k a b) :
    (0 < Module.finrank ℝ (centerOfMassSubspace m E) ∧
      ∃ (b : Module.Basis (Fin (Module.finrank ℝ (centerOfMassSubspace m E))) ℝ
            (centerOfMassSubspace m E))
        (ω : Fin (Module.finrank ℝ (centerOfMassSubspace m E)) → ℝ),
        (∀ i, 0 < ω i) ∧
          ∀ i, pairwiseSpringOp m k (b i : Fin N → E) = (ω i ^ 2) • (b i : Fin N → E)) ∧
      ∀ (E₀ : Fin N → E) (ω : ℝ),
        E₀ ∈ centerOfMassSubspace m E → E₀ ≠ 0 → 0 < ω →
          pairwiseSpringOp m k E₀ = (ω ^ 2) • E₀ →
          let q := harmonicModeOrbit ω E₀
          let T := 2 * Real.pi / ω
          (∀ t, q t ∈ centerOfMassSubspace m E) ∧
            IsDroppedOrbit (-pairwiseSpringOp m k) q ∧
            Function.Periodic q T ∧
            (∀ T' ∈ Set.Ioo 0 T, ¬ Function.Periodic q T') ∧
            q 0 = E₀ ∧
            q (T / 2) = -E₀ ∧
            q 0 ≠ q (T / 2) ∧
            (∀ a, q (T / 2) a = o.rotation Real.pi (q 0 a)) ∧
            toShapeSpace o (q 0) = toShapeSpace o (q (T / 2)) ∧
            q (Real.pi / (2 * ω)) = 0 ∧
            q (T / 4) = 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  refine ⟨⟨finrank_centerOfMassSubspace_pos hN hm,
    exists_eigenbasis_pairwiseSpringOp_centerOfMassSubspace hm hk_symm hk_pos⟩, ?_⟩
  intro E₀ ω hE₀_mem hE₀_ne hω hE₀_eig
  dsimp only
  have hhalf_arg : (2 * Real.pi / ω) / 2 = Real.pi / ω := by ring
  have hquarter_arg : (2 * Real.pi / ω) / 4 = Real.pi / (2 * ω) := by ring
  have hq0 : harmonicModeOrbit ω E₀ 0 = E₀ := harmonicModeOrbit_zero_time ω E₀
  have hq_half : harmonicModeOrbit ω E₀ ((2 * Real.pi / ω) / 2) = -E₀ := by
    rw [hhalf_arg]; exact harmonicModeOrbit_pi_div hω.ne' E₀
  have hne_end : harmonicModeOrbit ω E₀ 0 ≠
      harmonicModeOrbit ω E₀ ((2 * Real.pi / ω) / 2) := by
    rw [hq0, hq_half]
    intro heq
    have htwo : (2 : ℝ) • E₀ = 0 := by
      rw [two_smul]; nth_rw 2 [heq]; exact add_neg_cancel E₀
    exact hE₀_ne ((smul_eq_zero.mp htwo).resolve_left two_ne_zero)
  have hrot_pi : ∀ a, harmonicModeOrbit ω E₀ ((2 * Real.pi / ω) / 2) a =
      o.rotation Real.pi (harmonicModeOrbit ω E₀ 0 a) := fun a ↦ by
    rw [hq_half, hq0, Pi.neg_apply, o.rotation_pi_apply]
  have hshape : toShapeSpace o (harmonicModeOrbit ω E₀ 0) =
      toShapeSpace o (harmonicModeOrbit ω E₀ ((2 * Real.pi / ω) / 2)) := by
    rw [funext hrot_pi, toShapeSpace_rotation]
  have hq_quarter : harmonicModeOrbit ω E₀ (Real.pi / (2 * ω)) = 0 :=
    harmonicModeOrbit_pi_div_two_mul hω.ne' E₀
  refine ⟨fun t ↦ harmonicModeOrbit_mem_centerOfMassSubspace ω hE₀_mem t, ?_,
    periodic_harmonicModeOrbit hω.ne' E₀,
    fun T' hT' ↦ not_periodic_harmonicModeOrbit_of_mem_Ioo hω hE₀_ne hT',
    hq0, hq_half, hne_end, hrot_pi, hshape, hq_quarter, by rw [hquarter_arg, hq_quarter]⟩
  exact isDroppedOrbit_iff.mpr
    ⟨isSecondOrderSolOn_iff.mpr fun t _ ↦
      ⟨(hasDerivAt_harmonicModeOrbit ω E₀ t).differentiableAt,
        hasDerivAt_deriv_harmonicModeOrbit hE₀_eig t⟩,
      isBrakeAt_iff.mpr (deriv_harmonicModeOrbit_zero ω E₀)⟩

end HarmonicException

/-! ### First resolution: submersion failure of the shape-space projection at total collision -/

section SubmersionHole

/-- **Submersion failure of the centered planar three-body shape projection at total collision**:
for strictly positive three-body masses $m : \mathrm{Fin}\, 3 \to \mathbb{R}$, on the
center-of-mass subspace `Dynamics.centerOfMassSubspace m ℂ`:
1. Two centered configurations define the same oriented congruence class in
   `Dynamics.ShapeSpace Complex.orientation 3` if and only if they have the same image under
   `Dynamics.planarThreeBodyHopf m`; and
2. The real Fréchet derivative of the restricted projection
   `x ↦ planarThreeBodyHopf m x.1` at $q \in \mathrm{centerOfMassSubspace}\, m\, \mathbb{C}$ is
   surjective if and only if $q \ne 0$ (failing to be a submersion exclusively at total collision
   $0$). -/
theorem planarThreeBodyHopf_submersion_iff_ne_totalCollision
    {m : Fin 3 → ℝ} (hm : ∀ a : Fin 3, 0 < m a) :
    (∀ q₁ q₂ : centerOfMassSubspace m ℂ,
      toShapeSpace Complex.orientation q₁.1 = toShapeSpace Complex.orientation q₂.1 ↔
        planarThreeBodyHopf m q₁.1 = planarThreeBodyHopf m q₂.1) ∧
      ∀ q : centerOfMassSubspace m ℂ,
        Function.Surjective
            (fderiv ℝ (fun x : centerOfMassSubspace m ℂ ↦ planarThreeBodyHopf m x.1) q) ↔
          q ≠ 0 :=
  ⟨fun q₁ q₂ ↦ (planarThreeBodyHopf_eq_iff_toShapeSpace_eq hm q₁.2 q₂.2).symm,
    surjective_fderiv_planarThreeBodyHopf_centered_iff hm⟩

end SubmersionHole

/-! ### Second resolution: rotation-related brake endpoints force total collision at $T / 4$ -/

section CollisionFreeNeZero

private lemma ne_zero_of_isCollisionFree {N : ℕ} {E : Type*} [Zero E] (hN : 2 ≤ N)
    {x : Fin N → E} (hx : IsCollisionFree x) : x ≠ 0 := by
  intro h0
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, by omega⟩
  have hab : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  exact (isCollisionFree_iff.mp hx) a₀ a₁ hab (by rw [h0]; rfl)

private lemma contDiffAt_one_neg_gravitationalGrad {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : ℝ) (m : Fin N → ℝ) :
    ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      ContDiffAt ℝ 1 (-gravitationalGrad G m) x := fun x hx ↦ by
  rw [show (-gravitationalGrad G m : (Fin N → E) → Fin N → E) = newtonianGrad (G • m) from
    funext (neg_gravitationalGrad_eq G m)]
  exact (contDiffAt_newtonianGrad (G • m) hx).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))

end CollisionFreeNeZero

section QuarterPeriodTotalCollision

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

private noncomputable def planarRotPermCLM (o : Orientation ℝ E (Fin 2)) (θ : Real.Angle)
    (σ : Equiv.Perm (Fin N)) : (Fin N → E) →L[ℝ] (Fin N → E) :=
  ContinuousLinearMap.pi fun a ↦
    (o.rotation θ).toLinearIsometry.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) (σ a))

@[simp]
private lemma planarRotPermCLM_apply (o : Orientation ℝ E (Fin 2)) (θ : Real.Angle)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → E) (a : Fin N) :
    planarRotPermCLM o θ σ x a = o.rotation θ (x (σ a)) := rfl

/-- **Quarter-period total collision under nontrivial rotational brake symmetry**: on an oriented
plane $(E, o)$, if $\Omega \subseteq \mathrm{Fin}\, N \to E$ is open, $F$ is $C^1$ on $\Omega$ and
equivariant under a nontrivial rotation $R_\theta$ ($\theta \ne 0$), and $q$ is a $T$-periodic
dropped orbit of $\ddot{q} = F(q)$ in $\Omega$ satisfying $q(T / 2)_a = R_\theta(q(0)_a)$ for all
$a$, then $q(T / 4) = 0$ (total collision at the origin). -/
theorem quarter_period_totalCollision_of_rotation_symm
    {o : Orientation ℝ E (Fin 2)} {F : (Fin N → E) → Fin N → E} {Ω : Set (Fin N → E)}
    {q : ℝ → Fin N → E} {θ : Real.Angle} {T : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hrot : ∀ x ∈ Ω, (fun a ↦ o.rotation θ (x a)) ∈ Ω ∧
      F (fun a ↦ o.rotation θ (x a)) = fun a ↦ o.rotation θ (F x a))
    (hθ : θ ≠ 0) (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q)
    (hper : Function.Periodic q T) (hend : ∀ a, q (T / 2) a = o.rotation θ (q 0 a)) :
    q (T / 4) = 0 := by
  let L := planarRotPermCLM o θ (1 : Equiv.Perm (Fin N))
  have hL : ∀ x : Fin N → E, L x = fun a ↦ o.rotation θ (x a) := fun _ ↦ rfl
  have hsymm : ∀ x ∈ Ω, L x + 0 ∈ Ω ∧ F (L x + 0) = L (F x) := fun x hx ↦ by
    simpa [hL] using hrot x hx
  have hendL : L (q 0) + 0 = q (T / 2) := by
    rw [add_zero, hL]; exact (funext hend).symm
  have hfix := quarter_period_fixed_of_symm_isDroppedOrbit hΩ hF hmem hq hsymm hper hendL
  rw [add_zero, hL] at hfix
  exact (forall_rotation_eq_self_iff.mp (congr_fun hfix)).resolve_right hθ

/-- **Quarter-period total collision under nontrivial orientation-preserving congruence**: on an
oriented plane $(E, o)$, if $\Omega \subseteq \mathrm{Fin}\, N \to E$ is open, $F$ is $C^1$ on
$\Omega$ and equivariant under $x \mapsto R_\theta(x) + v$ ($\theta \ne 0$), and $q$ is a
$T$-periodic dropped orbit of $\ddot{q} = F(q)$ in $\Omega$ satisfying
$q(T / 2)_a = R_\theta(q(0)_a) + v$ for all $a$, then all bodies collide at a single point at
$t = T / 4$ ($q(T / 4)_a = q(T / 4)_b$ for all $a, b$). -/
theorem quarter_period_all_eq_of_rotation_add_symm
    {o : Orientation ℝ E (Fin 2)} {F : (Fin N → E) → Fin N → E} {Ω : Set (Fin N → E)}
    {q : ℝ → Fin N → E} {θ : Real.Angle} (v : E) {T : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hrot : ∀ x ∈ Ω, (fun a ↦ o.rotation θ (x a) + v) ∈ Ω ∧
      F (fun a ↦ o.rotation θ (x a) + v) = fun a ↦ o.rotation θ (F x a))
    (hθ : θ ≠ 0) (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q)
    (hper : Function.Periodic q T) (hend : ∀ a, q (T / 2) a = o.rotation θ (q 0 a) + v) :
    ∀ a b : Fin N, q (T / 4) a = q (T / 4) b := by
  let L := planarRotPermCLM o θ (1 : Equiv.Perm (Fin N))
  let c : Fin N → E := fun _ ↦ v
  have hL : ∀ x : Fin N → E, L x = fun a ↦ o.rotation θ (x a) := fun _ ↦ rfl
  have hLxc : ∀ x : Fin N → E, L x + c = fun a ↦ o.rotation θ (x a) + v := fun _ ↦ rfl
  have hsymm : ∀ x ∈ Ω, L x + c ∈ Ω ∧ F (L x + c) = L (F x) := fun x hx ↦ by
    rw [hLxc x, hL (F x)]; exact hrot x hx
  have hendL : L (q 0) + c = q (T / 2) := by
    ext a; simp [hL, c, hend a]
  have hfix := quarter_period_fixed_of_symm_isDroppedOrbit hΩ hF hmem hq hsymm hper hendL
  intro a b
  have ha := congr_fun hfix a
  have hb := congr_fun hfix b
  simp only [hL, c, Pi.add_apply] at ha hb
  have hdiff : o.rotation θ (q (T / 4) a - q (T / 4) b) = q (T / 4) a - q (T / 4) b := by
    rw [map_sub]
    calc o.rotation θ (q (T / 4) a) - o.rotation θ (q (T / 4) b)
        = (o.rotation θ (q (T / 4) a) + v) - (o.rotation θ (q (T / 4) b) + v) := by abel
      _ = q (T / 4) a - q (T / 4) b := by rw [ha, hb]
  exact sub_eq_zero.mp
    (((o.rotation_eq_self_iff (q (T / 4) a - q (T / 4) b) θ).mp hdiff).resolve_right hθ)

/-- **Non-existence of periodic collision-free gravitational brake orbits with rotation-related
endpoints**: for $N \ge 2$ bodies on an oriented plane $(E, o)$ and any nontrivial rotation angle
$\theta \ne 0$, no global periodic gravitational dropped orbit satisfies
$q(T / 2)_a = R_\theta(q(0)_a)$ for all $a$. -/
theorem not_exists_gravitationalDroppedOrbit_rotation_symm
    (hN : 2 ≤ N) (o : Orientation ℝ E (Fin 2)) (G : ℝ) (m : Fin N → ℝ)
    {θ : Real.Angle} (hθ : θ ≠ 0) :
    ¬ ∃ (q : ℝ → Fin N → E) (T : ℝ),
      IsGravitationalDroppedOrbit G m q ∧
        Function.Periodic q T ∧
        ∀ a, q (T / 2) a = o.rotation θ (q 0 a) := by
  rintro ⟨q, T, hgrav, hper, hend⟩
  obtain ⟨hcf, hdropped⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hgrav
  have hrot : ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      (fun a ↦ o.rotation θ (x a)) ∈ {y : Fin N → E | IsCollisionFree y} ∧
        (-gravitationalGrad G m) (fun a ↦ o.rotation θ (x a)) =
          fun a ↦ o.rotation θ ((-gravitationalGrad G m) x a) := by
    intro x hx
    refine ⟨(isCollisionFree_comp_linearIsometry_iff (o.rotation θ).toLinearIsometry).mpr hx, ?_⟩
    funext a
    change -gravitationalGrad G m ((o.rotation θ).toLinearIsometry ∘ x) a =
      o.rotation θ (-gravitationalGrad G m x a)
    rw [gravitationalGrad_comp_linearIsometry, Function.comp_apply, map_neg]
    rfl
  have hq4 : q (T / 4) = 0 :=
    quarter_period_totalCollision_of_rotation_symm isOpen_setOf_isCollisionFree
      (contDiffAt_one_neg_gravitationalGrad G m) hrot hθ hcf hdropped hper hend
  exact ne_zero_of_isCollisionFree hN (hcf (T / 4)) hq4

/-- **Non-existence of periodic collision-free gravitational brake orbits with nontrivial
orientation-preserving congruence endpoints**: for $N \ge 2$ bodies on an oriented plane $(E, o)$,
any nontrivial rotation angle $\theta \ne 0$, and any translation $v \in E$, no global periodic
gravitational dropped orbit satisfies $q(T / 2)_a = R_\theta(q(0)_a) + v$ for all $a$. -/
theorem not_exists_gravitationalDroppedOrbit_rotation_add_symm
    (hN : 2 ≤ N) (o : Orientation ℝ E (Fin 2)) (G : ℝ) (m : Fin N → ℝ)
    {θ : Real.Angle} (hθ : θ ≠ 0) (v : E) :
    ¬ ∃ (q : ℝ → Fin N → E) (T : ℝ),
      IsGravitationalDroppedOrbit G m q ∧
        Function.Periodic q T ∧
        ∀ a, q (T / 2) a = o.rotation θ (q 0 a) + v := by
  rintro ⟨q, T, hgrav, hper, hend⟩
  obtain ⟨hcf, hdropped⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hgrav
  have hrot : ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      (fun a ↦ o.rotation θ (x a) + v) ∈ {y : Fin N → E | IsCollisionFree y} ∧
        (-gravitationalGrad G m) (fun a ↦ o.rotation θ (x a) + v) =
          fun a ↦ o.rotation θ ((-gravitationalGrad G m) x a) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change IsCollisionFree (fun a ↦ ((o.rotation θ).toLinearIsometry ∘ x) a + v)
      rw [isCollisionFree_add_const_iff, isCollisionFree_comp_linearIsometry_iff]
      exact hx
    · ext a
      change -gravitationalGrad G m (fun b ↦ ((o.rotation θ).toLinearIsometry ∘ x) b + v) a =
        o.rotation θ (-gravitationalGrad G m x a)
      rw [gravitationalGrad_add_const, gravitationalGrad_comp_linearIsometry,
        Function.comp_apply, map_neg]
      rfl
  have hall := quarter_period_all_eq_of_rotation_add_symm v isOpen_setOf_isCollisionFree
    (contDiffAt_one_neg_gravitationalGrad G m) hrot hθ hcf hdropped hper hend
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, by omega⟩
  have hab : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  exact (isCollisionFree_iff.mp (hcf (T / 4))) a₀ a₁ hab (hall a₀ a₁)

end QuarterPeriodTotalCollision

/-! ### Involutive symmetries, central inversion, and exclusion of $45^\circ$ -/

section InvolutiveSymmetries

/-- **Half-period endpoint involution**: if a $T$-periodic curve $q$ satisfies the spatio-temporal
symmetry $q(t + T / 2) = S(q(t))$ for all $t \in \mathbb{R}$, then $q(T / 2) = S(q(0))$,
$q(0) = S(q(T / 2))$, and $q(0) = S(S(q(0)))$. -/
theorem endpoint_involution_of_periodic_half_period_eq
    {α : Type*} {q : ℝ → α} {T : ℝ} {S : α → α}
    (hper : Function.Periodic q T) (hsymm : ∀ t, q (t + T / 2) = S (q t)) :
    q (T / 2) = S (q 0) ∧ q 0 = S (q (T / 2)) ∧ q 0 = S (S (q 0)) := by
  have h1 : q (T / 2) = S (q 0) := by simpa using hsymm 0
  have h2 : q 0 = S (q (T / 2)) := by
    have hneg := hsymm (-T / 2)
    have hT : q (-T / 2) = q (T / 2) := by
      simpa [show -T / 2 + T = T / 2 by ring] using (hper (-T / 2)).symm
    simpa [show -T / 2 + T / 2 = (0 : ℝ) by ring, hT] using hneg
  exact ⟨h1, h2, h2.trans (congr_arg S h1)⟩

/-- **Inverse endpoint symmetry**: if $x \mapsto L(x) + c$ maps $q(0)$ to $q(T / 2)$ along a
$T$-periodic dropped orbit, then it maps $q(T / 2)$ back to $q(0)$. -/
theorem symm_apply_half_period_eq_of_isDroppedOrbit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {Ω : Set X} {q : ℝ → X} {L : X →L[ℝ] X} {c : X} {T : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q)
    (hsymm : ∀ x ∈ Ω, L x + c ∈ Ω ∧ F (L x + c) = L (F x))
    (hper : Function.Periodic q T) (hend : L (q 0) + c = q (T / 2)) :
    L (q (T / 2)) + c = q 0 := by
  have h := (add_half_period_eq_of_symm_isDroppedOrbit hΩ hF hmem hq hsymm hper hend (T / 2)).symm
  rwa [show T / 2 + T / 2 = 0 + T by ring, hper 0] at h

/-- **Square-fixing of the initial brake configuration**: applying the endpoint symmetry twice fixes
$q(0)$. -/
theorem symm_apply_symm_zero_eq_of_isDroppedOrbit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {Ω : Set X} {q : ℝ → X} {L : X →L[ℝ] X} {c : X} {T : ℝ}
    (hΩ : IsOpen Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ 1 F x)
    (hmem : ∀ t, q t ∈ Ω) (hq : IsDroppedOrbit F q)
    (hsymm : ∀ x ∈ Ω, L x + c ∈ Ω ∧ F (L x + c) = L (F x))
    (hper : Function.Periodic q T) (hend : L (q 0) + c = q (T / 2)) :
    L (L (q 0) + c) + c = q 0 := by
  rw [hend]
  exact symm_apply_half_period_eq_of_isDroppedOrbit hΩ hF hmem hq hsymm hper hend

/-- **General-position triangle rigidity for planar isometries**: on a two-dimensional real normed
space $E$, if $q_0 : \mathrm{Fin}\, 3 \to E$ is affinely independent and an affine isometric
equivalence $\Phi : E \simeq_{\mathrm{ai}} E$ satisfies $\Phi(\Phi(q_0(a))) = q_0(a)$ for every
vertex $a$, then $\Phi^2 = \mathrm{id}_E$. -/
theorem affineIsometryEquiv_sq_eq_refl_of_fixes_general_position
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {q₀ : Fin 3 → E} (hq₀ : AffineIndependent ℝ q₀)
    {Φ : E ≃ᵃⁱ[ℝ] E} (hΦ : ∀ a : Fin 3, Φ (Φ (q₀ a)) = q₀ a) :
    Φ.trans Φ = AffineIsometryEquiv.refl ℝ E := by
  have haf := affineMap_eq_id_of_fixes_triangle hq₀ (Φ := (Φ.trans Φ).toAffineMap) fun a ↦ hΦ a
  ext x
  exact DFunLike.congr_fun haf x

section PlanarRotPermInvolutions

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

/-- **Square of rotation composed with an involutive permutation**: for any permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, N)$ satisfying $\sigma^2 = 1$, applying
$F(q)_a = R_\theta(q_{\sigma(a)})$ twice cancels the permutation and yields pure rotation by
$2\theta$, $(F^2 q)_a = R_{2\theta}(q_a)$. -/
theorem rotation_comp_perm_sq_apply
    (o : Orientation ℝ E (Fin 2)) (θ : Real.Angle) {σ : Equiv.Perm (Fin N)}
    (hσ : σ * σ = 1) (q : Fin N → E) :
    (let F : (Fin N → E) → Fin N → E := fun x a ↦ o.rotation θ (x (σ a))
     F (F q)) = fun a ↦ o.rotation ((2 : ℕ) • θ) (q a) := by
  ext a
  dsimp only
  have hσa : σ (σ a) = a := by
    simpa [Equiv.Perm.mul_apply] using DFunLike.congr_fun hσ a
  rw [hσa, o.rotation_rotation, two_nsmul]

/-- **Rotational freeness and classification of involutive $R_\theta \circ \sigma$ symmetries**:
for $\sigma^2 = 1$ and any configuration $q_0 \ne 0$ away from total collision fixed by the square
of $F(q)_a = R_\theta(q_{\sigma(a)})$, the planar rotation satisfies $R_\theta^2 = \mathrm{id}_E$,
forcing $\theta = 0$ or $\theta = \pi$ (and when $\theta \ne 0$, forcing $\theta = \pi$ and central
inversion $R_\theta x = -x$). -/
theorem rotation_sq_eq_refl_of_comp_perm_sq_eq_self
    {o : Orientation ℝ E (Fin 2)} {θ : Real.Angle} {σ : Equiv.Perm (Fin N)}
    (hσ : σ * σ = 1) {q₀ : Fin N → E} (hq₀ : q₀ ≠ 0)
    (hfix : (let F : (Fin N → E) → Fin N → E := fun x a ↦ o.rotation θ (x (σ a))
             F (F q₀)) = q₀) :
    (o.rotation θ).trans (o.rotation θ) = LinearIsometryEquiv.refl ℝ E ∧
      (θ = 0 ∨ θ = (Real.pi : Real.Angle)) ∧
      (θ ≠ 0 → θ = (Real.pi : Real.Angle) ∧ ∀ x : E, o.rotation θ x = -x) := by
  rw [rotation_comp_perm_sq_apply o θ hσ q₀] at hfix
  have h2θ : (2 : ℕ) • θ = 0 :=
    (forall_rotation_eq_self_iff.mp (congr_fun hfix)).resolve_left hq₀
  have hor : θ = 0 ∨ θ = (Real.pi : Real.Angle) := Real.Angle.two_nsmul_eq_zero_iff.mp h2θ
  have hsq : (o.rotation θ).trans (o.rotation θ) = LinearIsometryEquiv.refl ℝ E :=
    rotation_trans_self_eq_refl_iff.mpr hor
  exact ⟨hsq, hor, angle_eq_pi_of_rotation_sq_eq_refl_of_ne_zero hsq⟩

/-- **Unconditional $180^\circ$ affine central-inversion theorem for collision-free periodic
gravitational brake orbits**: on an oriented plane $(E, o)$, for distinct body indices $i \ne j$ in
$\mathrm{Fin}\, N$ ($N \ge 2$) with $m \circ \sigma_{ij} = m$, and any $T$-periodic collision-free
gravitational dropped orbit $q$ whose half-period configuration satisfies an orientation-preserving
congruence plus transposition $q(T / 2)_a = R_\theta(q(0)_{\sigma_{ij}(a)}) + v$, the rotation
angle is necessarily $\theta = \pi$ and $q(T / 2)_a = -q(0)_{\sigma_{ij}(a)} + v$ for every body
$a$. -/
theorem central_inversion_of_gravitational_periodic_brake_rot_add_swap
    {o : Orientation ℝ E (Fin 2)} {G : ℝ} {m : Fin N → ℝ}
    {i j : Fin N} (hij : i ≠ j) (hm_swap : m ∘ Equiv.swap i j = m)
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q)
    {T : ℝ} (hper : Function.Periodic q T) {θ : Real.Angle} {v : E}
    (hend : ∀ a, q (T / 2) a = o.rotation θ (q 0 ((Equiv.swap i j) a)) + v) :
    θ = (Real.pi : Real.Angle) ∧ ∀ a, q (T / 2) a = -q 0 ((Equiv.swap i j) a) + v := by
  obtain ⟨hcf, hdropped⟩ := isGravitationalDroppedOrbit_iff_isDroppedOrbit.mp hq
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j
  let L := planarRotPermCLM o θ σ
  let c : Fin N → E := fun _ ↦ v
  have hsymm : ∀ x ∈ {y : Fin N → E | IsCollisionFree y},
      L x + c ∈ {y : Fin N → E | IsCollisionFree y} ∧
        (-gravitationalGrad G m) (L x + c) = L ((-gravitationalGrad G m) x) := by
    intro x hx
    have hLxc : L x + c = fun a ↦ ((o.rotation θ).toLinearIsometry ∘ (x ∘ σ)) a + v := rfl
    refine ⟨?_, ?_⟩
    · change IsCollisionFree (fun a ↦ ((o.rotation θ).toLinearIsometry ∘ (x ∘ σ)) a + v)
      rw [isCollisionFree_add_const_iff]
      exact (isCollisionFree_comp_linearIsometry_iff (o.rotation θ).toLinearIsometry).mpr
        ((isCollisionFree_comp_equiv_iff σ).mpr hx)
    · ext a
      rw [hLxc]
      change -gravitationalGrad G m
          (fun b ↦ ((o.rotation θ).toLinearIsometry ∘ (x ∘ σ)) b + v) a =
        o.rotation θ (-gravitationalGrad G m x (σ a))
      rw [gravitationalGrad_add_const, gravitationalGrad_comp_linearIsometry,
        Function.comp_apply, gravitationalGrad_comp_perm hm_swap, Function.comp_apply, map_neg]
      rfl
  have hendL : L (q 0) + c = q (T / 2) := (funext hend).symm
  have hq4_fix : L (q (T / 4)) + c = q (T / 4) :=
    quarter_period_fixed_of_symm_isDroppedOrbit isOpen_setOf_isCollisionFree
      (contDiffAt_one_neg_gravitationalGrad G m) hcf hdropped hsymm hper hendL
  have hsq_zero : L (L (q 0) + c) + c = q 0 :=
    symm_apply_symm_zero_eq_of_isDroppedOrbit isOpen_setOf_isCollisionFree
      (contDiffAt_one_neg_gravitationalGrad G m) hcf hdropped hsymm hper hendL
  have hsq_apply : ∀ a : Fin N,
      o.rotation ((2 : ℕ) • θ) (q 0 a) + (o.rotation θ v + v) = q 0 a := by
    intro a
    have ha := congr_fun hsq_zero a
    simp only [L, σ, c, Pi.add_apply, planarRotPermCLM_apply, Equiv.swap_apply_self, map_add,
      o.rotation_rotation] at ha
    simpa [two_nsmul, add_assoc] using ha
  have hrot_diff : o.rotation ((2 : ℕ) • θ) (q 0 i - q 0 j) = q 0 i - q 0 j := by
    rw [map_sub]
    calc o.rotation ((2 : ℕ) • θ) (q 0 i) - o.rotation ((2 : ℕ) • θ) (q 0 j)
        = (o.rotation ((2 : ℕ) • θ) (q 0 i) + (o.rotation θ v + v)) -
            (o.rotation ((2 : ℕ) • θ) (q 0 j) + (o.rotation θ v + v)) := by abel
      _ = q 0 i - q 0 j := by rw [hsq_apply i, hsq_apply j]
  have h2θ : (2 : ℕ) • θ = 0 :=
    (o.rotation_eq_self_iff_angle_eq_zero ((hcf 0).sub_ne_zero hij) ((2 : ℕ) • θ)).mp hrot_diff
  have hor : θ = 0 ∨ θ = (Real.pi : Real.Angle) := Real.Angle.two_nsmul_eq_zero_iff.mp h2θ
  have hθ_ne : θ ≠ 0 := by
    intro hθ0
    have hsq_i := hsq_apply i
    simp only [hθ0, nsmul_zero, o.rotation_zero, LinearIsometryEquiv.coe_refl, id_eq] at hsq_i
    have h2v : (2 : ℝ) • v = 0 := by
      calc (2 : ℝ) • v = (q 0 i + (v + v)) - q 0 i := by module
        _ = q 0 i - q 0 i := by rw [hsq_i]
        _ = 0 := sub_self _
    have hv0 : v = 0 := (smul_eq_zero.mp h2v).resolve_left two_ne_zero
    have hqi := congr_fun hq4_fix i
    simp only [L, σ, c, Pi.add_apply, planarRotPermCLM_apply, hθ0, o.rotation_zero,
      LinearIsometryEquiv.coe_refl, id_eq, Equiv.swap_apply_left, hv0, add_zero] at hqi
    exact (isCollisionFree_iff.mp (hcf (T / 4))) i j hij hqi.symm
  have hθ_pi : θ = (Real.pi : Real.Angle) := hor.resolve_left hθ_ne
  refine ⟨hθ_pi, fun a ↦ ?_⟩
  rw [hend a, hθ_pi, o.rotation_pi_apply]

/-- **Unconditional $180^\circ$ central-inversion theorem for collision-free periodic gravitational
brake orbits**: on an oriented plane $(E, o)$, for distinct body indices $i \ne j$ in
$\mathrm{Fin}\, N$ ($N \ge 2$) with $m \circ \sigma_{ij} = m$, and any $T$-periodic collision-free
gravitational dropped orbit $q$ whose half-period configuration satisfies
$q(T / 2)_a = R_\theta(q(0)_{\sigma_{ij}(a)})$, the rotation angle is necessarily $\theta = \pi$
and $q(T / 2)_a = -q(0)_{\sigma_{ij}(a)}$ for every body $a$. -/
theorem central_inversion_of_gravitational_periodic_brake_rot_swap
    {o : Orientation ℝ E (Fin 2)} {G : ℝ} {m : Fin N → ℝ}
    {i j : Fin N} (hij : i ≠ j) (hm_swap : m ∘ Equiv.swap i j = m)
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q)
    {T : ℝ} (hper : Function.Periodic q T) {θ : Real.Angle}
    (hend : ∀ a, q (T / 2) a = o.rotation θ (q 0 ((Equiv.swap i j) a))) :
    θ = (Real.pi : Real.Angle) ∧ ∀ a, q (T / 2) a = -q 0 ((Equiv.swap i j) a) := by
  simpa only [add_zero] using
    central_inversion_of_gravitational_periodic_brake_rot_add_swap hij hm_swap hq hper (v := 0)
      (fun a ↦ by simpa only [add_zero] using hend a)

/-- Doubling a $45^\circ$ angle ($\pi / 4$) in `Real.Angle` yields $\pi / 2 \ne 0$, excluding
$45^\circ$ rotations from involutive brake-orbit symmetries. -/
theorem two_nsmul_pi_div_four_ne_zero : (2 : ℕ) • ((Real.pi / 4 : ℝ) : Real.Angle) ≠ 0 := by
  rw [← Real.Angle.coe_nsmul, two_nsmul,
    show (Real.pi / 4 + Real.pi / 4 : ℝ) = Real.pi / 2 by ring]
  exact Real.Angle.pi_div_two_ne_zero

/-- Squaring a $45^\circ$ planar rotation never yields the identity linear isometry. -/
theorem rotation_pi_div_four_sq_ne_refl (o : Orientation ℝ E (Fin 2)) :
    (o.rotation (Real.pi / 4 : ℝ)).trans (o.rotation (Real.pi / 4 : ℝ)) ≠
      LinearIsometryEquiv.refl ℝ E := by
  rw [ne_eq, rotation_trans_self_eq_refl_iff, ← Real.Angle.two_nsmul_eq_zero_iff]
  exact two_nsmul_pi_div_four_ne_zero

/-- **Impossibility of a $45^\circ$ rotation composed with a transposition**: on an oriented plane
$(E, o)$ for distinct bodies $i \ne j$ in $\mathrm{Fin}\, N$ ($N \ge 2$) of equal mass, no global
periodic gravitational dropped orbit satisfies
$q(T / 2)_a = R_{\pi/4}(q(0)_{\sigma_{ij}(a)})$ for all $a$. -/
theorem not_gravitational_periodic_brake_rot_pi_div_four_swap
    (o : Orientation ℝ E (Fin 2)) (G : ℝ) {m : Fin N → ℝ}
    {i j : Fin N} (hij : i ≠ j) (hm_swap : m ∘ Equiv.swap i j = m)
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q)
    {T : ℝ} (hper : Function.Periodic q T) :
    ¬ ∀ a, q (T / 2) a = o.rotation (Real.pi / 4 : ℝ) (q 0 ((Equiv.swap i j) a)) := by
  intro hend
  have hpi := (central_inversion_of_gravitational_periodic_brake_rot_swap hij hm_swap hq hper
    hend).1
  have htwo : (2 : ℕ) • ((Real.pi / 4 : ℝ) : Real.Angle) = 0 := by
    rw [hpi]
    exact Real.Angle.two_nsmul_eq_zero_iff.mpr (Or.inr rfl)
  exact two_nsmul_pi_div_four_ne_zero htwo

/-- **Impossibility of a $45^\circ$ affine rotation composed with a transposition**: on an oriented
plane $(E, o)$ for distinct bodies $i \ne j$ in $\mathrm{Fin}\, N$ ($N \ge 2$) of equal mass and any
translation $v \in E$, no global periodic gravitational dropped orbit satisfies
$q(T / 2)_a = R_{\pi/4}(q(0)_{\sigma_{ij}(a)}) + v$ for all $a$. -/
theorem not_gravitational_periodic_brake_rot_pi_div_four_add_swap
    (o : Orientation ℝ E (Fin 2)) (G : ℝ) {m : Fin N → ℝ}
    {i j : Fin N} (hij : i ≠ j) (hm_swap : m ∘ Equiv.swap i j = m)
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q)
    {T : ℝ} (hper : Function.Periodic q T) (v : E) :
    ¬ ∀ a, q (T / 2) a = o.rotation (Real.pi / 4 : ℝ) (q 0 ((Equiv.swap i j) a)) + v := by
  intro hend
  have hpi := (central_inversion_of_gravitational_periodic_brake_rot_add_swap hij hm_swap hq hper
    hend).1
  have htwo : (2 : ℕ) • ((Real.pi / 4 : ℝ) : Real.Angle) = 0 := by
    rw [hpi]
    exact Real.Angle.two_nsmul_eq_zero_iff.mpr (Or.inr rfl)
  exact two_nsmul_pi_div_four_ne_zero htwo

end PlanarRotPermInvolutions

end InvolutiveSymmetries

end Papers.arxiv_2207_02582
