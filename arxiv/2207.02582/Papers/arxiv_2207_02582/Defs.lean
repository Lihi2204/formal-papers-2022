module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.NBody.BrakeOrbit
public import PaperLib.Dynamics.NBody.Conservation
public import PaperLib.Dynamics.NBody.FreeFall

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Gravitational $N$-Body Potential, Conserved Quantities, and Brake Orbits

Foundational definitions, calculus, symmetry invariances, and differential-equation bridges for
Richard Montgomery, *Dropping Bodies* (`arXiv:2207.02582v1`,
`Try4.tex`):

- **Gravitational potential and mass-metric gradient**: Montgomery's gravitational potential
  $V(q) = -G \sum_{a < b} m_a m_b / \|q_a - q_b\|$
  (`Papers.arxiv_2207_02582.gravitationalPotential`), strict
  negativity away from collisions
  (`Papers.arxiv_2207_02582.gravitationalPotential_neg_of_isCollisionFree`),
  spatial/isometric/permutation invariances, and the mass-metric gradient $\nabla_M V(q)$
  (`Papers.arxiv_2207_02582.gravitationalGrad`) together with its Fréchet derivative
  characterization
  (`Papers.arxiv_2207_02582.hasFDerivAt_gravitationalPotential`), $C^\infty$ smoothness away from
  collisions, and
  absence of critical points (`Papers.arxiv_2207_02582.gravitationalGrad_ne_zero`).
- **Kinetic energy, total mechanical energy, and planar cross-product angular momentum**:
  mass-weighted kinetic energy $K(\dot{q}) = \frac{1}{2}\langle \dot{q}, \dot{q}\rangle_M$
  (`Papers.arxiv_2207_02582.massKineticEnergy`), total mechanical energy $K(\dot{q}) + V(q)$
  (`Papers.arxiv_2207_02582.totalGravitationalEnergy`) with its time-derivative conservation
  identity
  (`Papers.arxiv_2207_02582.hasDerivAt_totalGravitationalEnergy`), and the two-dimensional
  Euclidean wedge product
  $(x, y) \wedge (\dot{x}, \dot{y}) = x \dot{y} - y \dot{x}$
  (`Papers.arxiv_2207_02582.euclideanPlanarCross`) and
  angular momentum $\sum_a m_a q_a \wedge \dot{q}_a$
  (`Papers.arxiv_2207_02582.euclideanAngularMomentum`), bridged
  to `Orientation.areaForm` and `Dynamics.planarAngularMomentum`.
- **Gravitational $N$-body ODE and brake / dropped orbit predicates**: solutions of
  $\ddot{q} = -\nabla_M V(q)$ (`Papers.arxiv_2207_02582.IsGravitationalSolOn`) with exact
  equivalence to
  `Dynamics.IsNewtonianSolutionOn (G • m)`
  (`Papers.arxiv_2207_02582.isGravitationalSolOn_iff_isNewtonianSolutionOn`) and
  `Dynamics.IsSecondOrderSolOn (-gravitationalGrad G m)` on open sets, together with brake
  solutions (`Papers.arxiv_2207_02582.IsGravitationalBrakeOn`), dropped solutions from $t = 0$
  (`Papers.arxiv_2207_02582.IsGravitationalDroppedOn`), and global dropped orbits
  (`Papers.arxiv_2207_02582.IsGravitationalDroppedOrbit`).

## Main declarations

- `Papers.arxiv_2207_02582.gravitationalPotential`,
  `Papers.arxiv_2207_02582.gravitationalPotential_eq_sum`,
  `Papers.arxiv_2207_02582.gravitationalPotential_comp_equiv`,
  `Papers.arxiv_2207_02582.gravitationalPotential_neg_of_isCollisionFree`: gravitational potential
  $V(q) = -G \sum_{a < b} m_a m_b / \|q_a - q_b\|$, pairwise sum expansion, permutation invariance,
  and strict negativity on collision-free configurations.
- `Papers.arxiv_2207_02582.gravitationalGrad`,
  `Papers.arxiv_2207_02582.neg_gravitationalGrad_eq`,
  `Papers.arxiv_2207_02582.hasFDerivAt_gravitationalPotential`,
  `Papers.arxiv_2207_02582.contDiffAt_gravitationalGrad`,
  `Papers.arxiv_2207_02582.gravitationalGrad_ne_zero`: mass-metric gradient $\nabla_M V(q)$,
  mass-scaling identity
  $-\nabla_M V(q) = \nabla_M U_{G m}(q)$, Fréchet gradient theorem, smoothness, and nonvanishing.
- `Papers.arxiv_2207_02582.massKineticEnergy`,
  `Papers.arxiv_2207_02582.massKineticEnergy_nonneg`,
  `Papers.arxiv_2207_02582.massKineticEnergy_pos_iff`,
  `Papers.arxiv_2207_02582.totalGravitationalEnergy`,
  `Papers.arxiv_2207_02582.totalGravitationalEnergy_eq_smul_newtonianEnergy`,
  `Papers.arxiv_2207_02582.hasDerivAt_totalGravitationalEnergy`: kinetic and total mechanical
  energy, positive
  definiteness in velocities, and vanishing time derivative along solutions.
- `Papers.arxiv_2207_02582.euclideanPlanarCross`,
  `Papers.arxiv_2207_02582.areaForm_euclidean_eq_euclideanPlanarCross`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum_eq_planarAngularMomentum`:
  two-dimensional cross product and angular momentum on `EuclideanSpace ℝ (Fin 2)` and their
  identification with `Orientation.areaForm` and `Dynamics.planarAngularMomentum`.
- `Papers.arxiv_2207_02582.IsGravitationalSolOn`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_iff_isNewtonianSolutionOn`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_iff_isSecondOrderSolOn`,
  `Papers.arxiv_2207_02582.IsGravitationalBrakeOn`,
  `Papers.arxiv_2207_02582.IsGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.IsGravitationalDroppedOrbit`,
  `Papers.arxiv_2207_02582.isGravitationalDroppedOrbit_iff_isDroppedOrbit`,
  `Papers.arxiv_2207_02582.not_isGravitationalSolOn_const`,
  `Papers.arxiv_2207_02582.exists_planar_threeBody_isGravitationalDroppedOn`: gravitational
  $N$-body trajectories,
  brake solutions, dropped solutions, and intended-domain positive/negative witnesses.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`):
- Introduction (`lines 128–130`) and Section 2 (`line 273`): brake orbits / free-fall solutions and
  dropped solutions starting from rest at $t = 0$ —
  `Papers.arxiv_2207_02582.IsGravitationalBrakeOn`,
  `Papers.arxiv_2207_02582.IsGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.IsGravitationalDroppedOrbit`.
- Section 2, `\label{N}` (`lines 262–273`): gravitational ODE $\ddot{q} = -\nabla_M V(q)$ with
  respect to the mass inner product $\langle \dot{q}, \dot{q} \rangle = \sum_a m_a |\dot{q}_a|^2$ —
  `Papers.arxiv_2207_02582.gravitationalGrad`,
  `Papers.arxiv_2207_02582.hasFDerivAt_gravitationalPotential`,
  `Papers.arxiv_2207_02582.IsGravitationalSolOn`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_iff_isNewtonianSolutionOn`.
- Section 2, `\label{eq: potential}` (`lines 275–281`, `line 297`): gravitational potential
  $V = -G \sum_{a < b} m_a m_b / r_{ab}$ and its strict negativity away from collisions —
  `Papers.arxiv_2207_02582.gravitationalPotential`,
  `Papers.arxiv_2207_02582.gravitationalPotential_eq_sum`,
  `Papers.arxiv_2207_02582.gravitationalPotential_neg_of_isCollisionFree`.
- Section 2 (`lines 290–299`): kinetic energy
  $K(\dot{q}) = \frac{1}{2}\langle \dot{q}, \dot{q}\rangle$, total mechanical energy
  $K(\dot{q}) + V(q)$, and planar cross-product angular momentum
  $\sum_a m_a q_a \wedge \dot{q}_a$ — `Papers.arxiv_2207_02582.massKineticEnergy`,
  `Papers.arxiv_2207_02582.massKineticEnergy_pos_iff`,
  `Papers.arxiv_2207_02582.totalGravitationalEnergy`,
  `Papers.arxiv_2207_02582.hasDerivAt_totalGravitationalEnergy`,
  `Papers.arxiv_2207_02582.euclideanPlanarCross`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum_eq_planarAngularMomentum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped ContDiff EuclideanSpace InnerProductSpace Topology

/-! ### Gravitational potential and mass-metric gradient -/

section GravitationalPotential

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Montgomery's gravitational potential $V(q) = -G \sum_{a < b} m_a m_b / \|q_a - q_b\|$ for $N$
point masses $m : \mathrm{Fin}\, N \to \mathbb{R}$ at positions $q : \mathrm{Fin}\, N \to E$ with
gravitational constant $G \in \mathbb{R}$. -/
noncomputable def gravitationalPotential (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  -G * newtonianPotential m q

lemma gravitationalPotential_def (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalPotential G m q = -G * newtonianPotential m q := by rfl

/-- Explicit sum representation $V(q) = -G \sum_{a < b} m_a m_b / \|q_a - q_b\|$ of
`Papers.arxiv_2207_02582.gravitationalPotential`. -/
theorem gravitationalPotential_eq_sum (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalPotential G m q =
      -G * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m p.1 * m p.2 / ‖q p.1 - q p.2‖ := by
  rw [gravitationalPotential_def, newtonianPotential_def]

@[simp, grind =]
lemma gravitationalPotential_zero_const (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalPotential 0 m q = 0 := by simp [gravitationalPotential_def]

@[simp, grind =]
lemma gravitationalPotential_zero_mass (G : ℝ) (q : Fin N → E) :
    gravitationalPotential G 0 q = 0 := by simp [gravitationalPotential_def]

lemma gravitationalPotential_one (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalPotential 1 m q = -newtonianPotential m q := by simp [gravitationalPotential_def]

@[simp, grind =]
lemma gravitationalPotential_neg (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalPotential G m (-q) = gravitationalPotential G m q := by
  rw [gravitationalPotential_def, newtonianPotential_neg, ← gravitationalPotential_def]

@[simp]
lemma gravitationalPotential_add_const (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    gravitationalPotential G m (fun a ↦ q a + c) = gravitationalPotential G m q := by
  rw [gravitationalPotential_def, newtonianPotential_add_const, ← gravitationalPotential_def]

private lemma two_mul_sum_filter_lt_eq_sum_ne (f : Fin N → Fin N → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p.1 p.2 =
      ∑ p : Fin N × Fin N, if p.1 ≠ p.2 then f p.1 p.2 else 0 := by
  have hdouble :
      2 * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p.1 p.2 =
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p.1 p.2) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p.2 p.1 := by
    rw [two_mul]
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ hf p.1 p.2
  rw [hdouble, Finset.sum_filter, Finset.sum_filter]
  have hswap : (∑ p : Fin N × Fin N, if p.1 < p.2 then f p.2 p.1 else 0) =
      ∑ p : Fin N × Fin N, if p.2 < p.1 then f p.1 p.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ (fun _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · simp [hlt, lt_asymm hlt, ne_of_lt hlt]
  · simp [heq]
  · simp [hgt, lt_asymm hgt, ne_of_gt hgt]

/-- Invariance of `Papers.arxiv_2207_02582.gravitationalPotential` under simultaneous permutation
of bodies and
masses. -/
@[simp, grind =]
theorem gravitationalPotential_comp_equiv (σ : Fin N ≃ Fin N) (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → E) :
    gravitationalPotential G (m ∘ σ) (q ∘ σ) = gravitationalPotential G m q := by
  rw [gravitationalPotential_eq_sum, gravitationalPotential_eq_sum]
  congr 1
  have h1 := two_mul_sum_filter_lt_eq_sum_ne
    (fun a b ↦ m (σ a) * m (σ b) / ‖q (σ a) - q (σ b)‖)
    (fun a b ↦ by rw [mul_comm (m (σ a)), norm_sub_rev])
  have h2 := two_mul_sum_filter_lt_eq_sum_ne
    (fun a b ↦ m a * m b / ‖q a - q b‖)
    (fun a b ↦ by rw [mul_comm (m a), norm_sub_rev])
  have hequiv :
      (∑ p : Fin N × Fin N,
          if p.1 ≠ p.2 then m (σ p.1) * m (σ p.2) / ‖q (σ p.1) - q (σ p.2)‖ else 0) =
        ∑ p : Fin N × Fin N, if p.1 ≠ p.2 then m p.1 * m p.2 / ‖q p.1 - q p.2‖ else 0 :=
    Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ fun p ↦ by
      simp [σ.injective.ne_iff]
  simp only [Function.comp_apply]
  linarith

/-- Invariance of `Papers.arxiv_2207_02582.gravitationalPotential` under any mass-preserving
permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, N)$. -/
theorem gravitationalPotential_comp_perm {σ : Equiv.Perm (Fin N)} {m : Fin N → ℝ}
    (hσ : m ∘ σ = m) (G : ℝ) (q : Fin N → E) :
    gravitationalPotential G m (q ∘ σ) = gravitationalPotential G m q := by
  nth_rw 1 [← hσ]; exact gravitationalPotential_comp_equiv σ G m q

/-- Nonpositivity of `Papers.arxiv_2207_02582.gravitationalPotential` for $G \ge 0$ and
nonnegative masses. -/
theorem gravitationalPotential_nonpos {G : ℝ} (hG : 0 ≤ G) {m : Fin N → ℝ}
    (hm : ∀ a, 0 ≤ m a) (q : Fin N → E) : gravitationalPotential G m q ≤ 0 := by
  rw [gravitationalPotential_def, neg_mul, neg_nonpos]
  exact mul_nonneg hG (newtonianPotential_nonneg hm q)

/-- **Strict negativity of the gravitational potential**: for $G > 0$ and $N \ge 2$ strictly
positive masses, $V(q) < 0$ at every collision-free configuration $q$. -/
theorem gravitationalPotential_neg_of_isCollisionFree {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : IsCollisionFree q) :
    gravitationalPotential G m q < 0 := by
  rw [gravitationalPotential_def, neg_mul, neg_lt_zero]
  exact mul_pos hG (newtonianPotential_pos hm hN hq)

end GravitationalPotential

section GravitationalPotentialIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup E] [Module ℝ E]

@[simp, grind =]
lemma gravitationalPotential_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → F) :
    gravitationalPotential G m (ι ∘ q) = gravitationalPotential G m q := by
  rw [gravitationalPotential_def, newtonianPotential_comp_linearIsometry,
    ← gravitationalPotential_def]

end GravitationalPotentialIsometry

section GravitationalGrad

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Degree $-1$ homogeneity of `Papers.arxiv_2207_02582.gravitationalPotential` under positive
dilations $r > 0$.
-/
theorem gravitationalPotential_smul {r : ℝ} (hr : 0 < r) (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → E) :
    gravitationalPotential G m (r • q) = r⁻¹ * gravitationalPotential G m q := by
  rw [gravitationalPotential_def, newtonianPotential_smul hr, gravitationalPotential_def]
  ring

/-- Mass-metric gradient $\nabla_M V(q) = -G \nabla_M U_m(q)$ of Montgomery's gravitational
potential $V(q)$ with respect to `Dynamics.massInner m`, so that Newton's equation reads
$\ddot{q} = -\nabla_M V(q)$. -/
noncomputable def gravitationalGrad (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) : Fin N → E :=
  -(G • newtonianGrad m q)

lemma gravitationalGrad_def (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalGrad G m q = -(G • newtonianGrad m q) := by rfl

@[simp, grind =]
lemma gravitationalGrad_apply (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    gravitationalGrad G m q a =
      -(G • ∑ b ∈ Finset.univ.erase a, (m b / ‖q a - q b‖ ^ 3) • (q b - q a)) := by
  rw [gravitationalGrad_def, Pi.neg_apply, Pi.smul_apply, newtonianGrad_apply]

lemma gravitationalGrad_apply_eq_neg_smul (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (a : Fin N) :
    gravitationalGrad G m q a = -(G • newtonianGrad m q a) := by
  rw [gravitationalGrad_def, Pi.neg_apply, Pi.smul_apply]

/-- Negating `Papers.arxiv_2207_02582.gravitationalGrad G m q` yields the Newtonian acceleration
`Dynamics.newtonianGrad (G • m) q` for the scaled mass vector $G \cdot m$. -/
@[simp, grind =]
lemma neg_gravitationalGrad_eq (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    -gravitationalGrad G m q = newtonianGrad (G • m) q := by
  rw [gravitationalGrad_def, neg_neg, newtonianGrad_smul_mass]

@[simp, grind =]
lemma gravitationalGrad_zero_const (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalGrad 0 m q = 0 := by simp [gravitationalGrad_def]

@[simp, grind =]
lemma gravitationalGrad_zero_mass (G : ℝ) (q : Fin N → E) :
    gravitationalGrad G 0 q = 0 := by simp [gravitationalGrad_def]

@[simp, grind =]
lemma gravitationalGrad_neg (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    gravitationalGrad G m (-q) = -gravitationalGrad G m q := by
  rw [gravitationalGrad_def, newtonianGrad_neg, smul_neg, neg_neg, gravitationalGrad_def, neg_neg]

@[simp]
lemma gravitationalGrad_add_const (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) (c : E) :
    gravitationalGrad G m (fun a ↦ q a + c) = gravitationalGrad G m q := by
  rw [gravitationalGrad_def, newtonianGrad_add_const, ← gravitationalGrad_def]

@[simp, grind =]
lemma gravitationalGrad_comp_equiv (σ : Fin N ≃ Fin N) (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → E) :
    gravitationalGrad G (m ∘ σ) (q ∘ σ) = gravitationalGrad G m q ∘ σ := by
  ext a
  rw [gravitationalGrad_apply_eq_neg_smul, Function.comp_apply,
    gravitationalGrad_apply_eq_neg_smul, newtonianGrad_comp_equiv, Function.comp_apply]

lemma gravitationalGrad_comp_perm {σ : Equiv.Perm (Fin N)} {m : Fin N → ℝ} (hσ : m ∘ σ = m)
    (G : ℝ) (q : Fin N → E) :
    gravitationalGrad G m (q ∘ σ) = gravitationalGrad G m q ∘ σ := by
  nth_rw 1 [← hσ]
  exact gravitationalGrad_comp_equiv σ G m q

end GravitationalGrad

section GravitationalGradIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
lemma gravitationalGrad_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (G : ℝ) (m : Fin N → ℝ)
    (q : Fin N → F) :
    gravitationalGrad G m (ι ∘ q) = ι ∘ gravitationalGrad G m q := by
  ext a
  rw [gravitationalGrad_apply_eq_neg_smul, Function.comp_apply,
    gravitationalGrad_apply_eq_neg_smul, newtonianGrad_comp_linearIsometry, Function.comp_apply,
    map_neg, map_smul]

end GravitationalGradIsometry

section GravitationalPotentialCalculus

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mass-metric gradient theorem for `Papers.arxiv_2207_02582.gravitationalPotential`**: at
every collision-free
configuration $q$, the Fréchet derivative of $V = \mathrm{gravitationalPotential}\, G\, m$ is
$\delta q \mapsto \langle \nabla_M V(q), \delta q \rangle_M$. -/
theorem hasFDerivAt_gravitationalPotential (G : ℝ) (m : Fin N → ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) :
    HasFDerivAt (gravitationalPotential G m) (massInnerSL m (gravitationalGrad G m q)) q := by
  refine ((hasFDerivAt_newtonianPotential m hq).const_mul (-G)).congr_of_eventuallyEq
    (.of_forall fun y ↦ (gravitationalPotential_def G m y).symm) |>.congr_fderiv ?_
  ext δq
  rw [smul_apply, smul_eq_mul, massInnerSL_apply, massInnerSL_apply,
    gravitationalGrad_def, massInner_neg_left, massInner_smul_left, neg_mul]

/-- Evaluation of the Fréchet derivative of `Papers.arxiv_2207_02582.gravitationalPotential G m`
at a
collision-free configuration $q$. -/
theorem fderiv_gravitationalPotential_apply (G : ℝ) (m : Fin N → ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) (δq : Fin N → E) :
    fderiv ℝ (gravitationalPotential G m) q δq = massInner m (gravitationalGrad G m q) δq := by
  rw [(hasFDerivAt_gravitationalPotential G m hq).fderiv, massInnerSL_apply]

/-- Chain rule for `Papers.arxiv_2207_02582.gravitationalPotential` along a differentiable curve
at a
collision-free instant. -/
theorem hasDerivAt_gravitationalPotential_comp (G : ℝ) (m : Fin N → ℝ) {q : ℝ → Fin N → E}
    {q' : Fin N → E} {t : ℝ} (hq : IsCollisionFree (q t)) (hd : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ gravitationalPotential G m (q s))
      (massInner m (gravitationalGrad G m (q t)) q') t := by
  simpa [Function.comp_def] using
    (hasFDerivAt_gravitationalPotential G m hq).comp_hasDerivAt t hd

/-- Away from collisions, `Papers.arxiv_2207_02582.gravitationalGrad G m` is $C^\infty$ smooth. -/
theorem contDiffAt_gravitationalGrad (G : ℝ) (m : Fin N → ℝ) {q : Fin N → E}
    (hq : IsCollisionFree q) :
    ContDiffAt ℝ ∞ (gravitationalGrad G m) q := by
  rw [show gravitationalGrad G m = fun y ↦ -(G • newtonianGrad m y) from
    funext fun y ↦ gravitationalGrad_def G m y]
  exact ((contDiffAt_newtonianGrad m hq).const_smul G).neg

/-- **Absence of critical points of the gravitational potential**: for $G \ne 0$ and $N \ge 2$
strictly positive masses, $\nabla_M V(q) \ne 0$ at every collision-free configuration $q$. -/
theorem gravitationalGrad_ne_zero {G : ℝ} (hG : G ≠ 0) (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : IsCollisionFree q) :
    gravitationalGrad G m q ≠ 0 := by
  rw [gravitationalGrad_def, neg_ne_zero, smul_ne_zero_iff]
  exact ⟨hG, newtonianGrad_ne_zero hN hm hq⟩

end GravitationalPotentialCalculus

/-! ### Kinetic energy, total mechanical energy, and 2D Euclidean angular momentum -/

section KineticAndTotalEnergy

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mass-weighted kinetic energy $K(v) = \frac{1}{2} \langle v, v \rangle_M =
\frac{1}{2} \sum_a m_a \|v_a\|^2$ of an $N$-body velocity configuration
$v : \mathrm{Fin}\, N \to E$. -/
noncomputable def massKineticEnergy (m : Fin N → ℝ) (v : Fin N → E) : ℝ :=
  (1 / 2 : ℝ) * massNormSq m v

lemma massKineticEnergy_def (m : Fin N → ℝ) (v : Fin N → E) :
    massKineticEnergy m v = (1 / 2 : ℝ) * massNormSq m v := by rfl

lemma massKineticEnergy_eq_half_massInner (m : Fin N → ℝ) (v : Fin N → E) :
    massKineticEnergy m v = (1 / 2 : ℝ) * massInner m v v := by
  rw [massKineticEnergy_def, massNormSq_def]

lemma massKineticEnergy_eq_sum (m : Fin N → ℝ) (v : Fin N → E) :
    massKineticEnergy m v = (1 / 2 : ℝ) * ∑ a, m a * ‖v a‖ ^ 2 := by
  rw [massKineticEnergy_def, massNormSq_eq_sum]

@[simp, grind =]
lemma massKineticEnergy_zero (m : Fin N → ℝ) : massKineticEnergy m (0 : Fin N → E) = 0 := by
  simp [massKineticEnergy_def]

@[simp, grind =]
lemma massKineticEnergy_zero_mass (v : Fin N → E) :
    massKineticEnergy 0 v = 0 := by simp [massKineticEnergy_def]

@[simp, grind =]
lemma massKineticEnergy_neg (m : Fin N → ℝ) (v : Fin N → E) :
    massKineticEnergy m (-v) = massKineticEnergy m v := by simp [massKineticEnergy_def]

@[simp, grind =]
lemma massKineticEnergy_smul (m : Fin N → ℝ) (c : ℝ) (v : Fin N → E) :
    massKineticEnergy m (c • v) = c ^ 2 * massKineticEnergy m v := by
  rw [massKineticEnergy_def, massNormSq_smul, massKineticEnergy_def]; ring

@[simp, grind =]
lemma massKineticEnergy_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (v : Fin N → E) :
    massKineticEnergy (m ∘ σ) (v ∘ σ) = massKineticEnergy m v := by
  rw [massKineticEnergy_eq_sum, massKineticEnergy_eq_sum]; congr 1
  simpa [Function.comp_apply] using Equiv.sum_comp σ (fun a ↦ m a * ‖v a‖ ^ 2)

/-- Nonnegativity of `Papers.arxiv_2207_02582.massKineticEnergy` for nonnegative masses. -/
theorem massKineticEnergy_nonneg {m : Fin N → ℝ} (hm : ∀ a, 0 ≤ m a) (v : Fin N → E) :
    0 ≤ massKineticEnergy m v :=
  massKineticEnergy_def m v ▸ mul_nonneg (by norm_num) (massNormSq_nonneg hm v)

/-- For strictly positive masses, `Papers.arxiv_2207_02582.massKineticEnergy m v` vanishes iff $v
= 0$. -/
theorem massKineticEnergy_eq_zero_iff {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {v : Fin N → E} :
    massKineticEnergy m v = 0 ↔ v = 0 := by
  rw [massKineticEnergy_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    massNormSq_eq_zero_iff hm]

/-- **Positive definiteness of kinetic energy in velocities**: for strictly positive masses,
$K(v) > 0$ if and only if $v \ne 0$. -/
theorem massKineticEnergy_pos_iff {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {v : Fin N → E} :
    0 < massKineticEnergy m v ↔ v ≠ 0 := by
  rw [massKineticEnergy_def, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 1 / 2),
    massNormSq_pos_iff hm]

/-- Time derivative of `Papers.arxiv_2207_02582.massKineticEnergy` along a differentiable velocity
curve. -/
theorem hasDerivAt_massKineticEnergy (m : Fin N → ℝ) {v : ℝ → Fin N → E} {v' : Fin N → E}
    {t : ℝ} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ massKineticEnergy m (v s)) (massInner m (v t) v') t :=
  ((hasDerivAt_massNormSq m hv).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s ↦ (massKineticEnergy_def m (v s)).symm) |>.congr_deriv (by ring)

/-- Total mechanical energy $E(q, v) = K(v) + V(q) = \frac{1}{2}\langle v, v \rangle_M -
G \sum_{a < b} m_a m_b / \|q_a - q_b\|$ of Montgomery's gravitational $N$-body problem. -/
noncomputable def totalGravitationalEnergy (G : ℝ) (m : Fin N → ℝ) (q v : Fin N → E) : ℝ :=
  massKineticEnergy m v + gravitationalPotential G m q

lemma totalGravitationalEnergy_def (G : ℝ) (m : Fin N → ℝ) (q v : Fin N → E) :
    totalGravitationalEnergy G m q v =
      massKineticEnergy m v + gravitationalPotential G m q := by rfl

@[simp, grind =]
lemma totalGravitationalEnergy_zero_vel (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    totalGravitationalEnergy G m q 0 = gravitationalPotential G m q := by
  simp [totalGravitationalEnergy_def]

@[simp, grind =]
lemma totalGravitationalEnergy_neg_vel (G : ℝ) (m : Fin N → ℝ) (q v : Fin N → E) :
    totalGravitationalEnergy G m q (-v) = totalGravitationalEnergy G m q v := by
  simp [totalGravitationalEnergy_def]

@[simp, grind =]
lemma totalGravitationalEnergy_neg_pos (G : ℝ) (m : Fin N → ℝ) (q v : Fin N → E) :
    totalGravitationalEnergy G m (-q) v = totalGravitationalEnergy G m q v := by
  simp [totalGravitationalEnergy_def]

lemma totalGravitationalEnergy_one (m : Fin N → ℝ) (q v : Fin N → E) :
    totalGravitationalEnergy 1 m q v = newtonianEnergy m q v := by
  rw [totalGravitationalEnergy_def, massKineticEnergy_def, gravitationalPotential_def,
    newtonianEnergy_def]; ring

/-- Exact rescaling relation $E_{G,m}(q, v) = G^{-1} H_{G m}(q, v)$ between
`Papers.arxiv_2207_02582.totalGravitationalEnergy` and `Dynamics.newtonianEnergy` whenever $G \ne
0$. -/
theorem totalGravitationalEnergy_eq_smul_newtonianEnergy {G : ℝ} (hG : G ≠ 0) (m : Fin N → ℝ)
    (q v : Fin N → E) :
    totalGravitationalEnergy G m q v = G⁻¹ * newtonianEnergy (G • m) q v := by
  have hnorm : massNormSq (G • m) v = G * massNormSq m v := by
    rw [massNormSq_eq_sum, massNormSq_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [totalGravitationalEnergy_def, massKineticEnergy_def, gravitationalPotential_def,
    newtonianEnergy_def, hnorm, newtonianPotential_smul_mass]
  field_simp [hG]
  ring

/-- Pointwise vanishing time derivative of `Papers.arxiv_2207_02582.totalGravitationalEnergy`
along any trajectory
satisfying $\dot{q}(t) = v(t)$ and $\dot{v}(t) = -\nabla_M V(q(t))$ at a collision-free instant. -/
theorem hasDerivAt_totalGravitationalEnergy (G : ℝ) (m : Fin N → ℝ) {q v : ℝ → Fin N → E}
    {t : ℝ} (hq : IsCollisionFree (q t)) (hdq : HasDerivAt q (v t) t)
    (hdv : HasDerivAt v (-gravitationalGrad G m (q t)) t) :
    HasDerivAt (fun s ↦ totalGravitationalEnergy G m (q s) (v s)) 0 t := by
  have hkin := hasDerivAt_massKineticEnergy m hdv
  have hpot := hasDerivAt_gravitationalPotential_comp G m hq hdq
  refine (HasDerivAt.add hkin hpot).congr_deriv ?_
  rw [massInner_neg_right, massInner_comm m (v t) (gravitationalGrad G m (q t)), neg_add_cancel]

/-- At rest ($v = 0$), the total gravitational energy is strictly negative for $G > 0$, $N \ge 2$
strictly positive masses, and any collision-free configuration $q$. -/
theorem totalGravitationalEnergy_neg_of_zero_vel {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E} (hq : IsCollisionFree q) :
    totalGravitationalEnergy G m q 0 < 0 := by
  rw [totalGravitationalEnergy_zero_vel]
  exact gravitationalPotential_neg_of_isCollisionFree hG hN hm hq

end KineticAndTotalEnergy

section KineticEnergyIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =]
lemma massKineticEnergy_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (v : Fin N → F) :
    massKineticEnergy m (ι ∘ v) = massKineticEnergy m v := by
  rw [massKineticEnergy_def, massNormSq_comp_linearIsometry, ← massKineticEnergy_def]

@[simp, grind =]
lemma totalGravitationalEnergy_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (G : ℝ) (m : Fin N → ℝ)
    (q v : Fin N → F) :
    totalGravitationalEnergy G m (ι ∘ q) (ι ∘ v) = totalGravitationalEnergy G m q v := by
  rw [totalGravitationalEnergy_def, massKineticEnergy_comp_linearIsometry,
    gravitationalPotential_comp_linearIsometry, ← totalGravitationalEnergy_def]

end KineticEnergyIsometry

section EuclideanPlanarAngularMomentum

/-- Two-dimensional Euclidean cross product (wedge product)
$u \wedge v = u_0 v_1 - u_1 v_0$ for $u, v \in \mathbb{R}^2$. -/
def euclideanPlanarCross (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

lemma euclideanPlanarCross_def (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u v = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp, grind =]
lemma euclideanPlanarCross_zero_left (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross 0 v = 0 := by simp [euclideanPlanarCross_def]

@[simp, grind =]
lemma euclideanPlanarCross_zero_right (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u 0 = 0 := by simp [euclideanPlanarCross_def]

@[simp, grind =]
lemma euclideanPlanarCross_self (u : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u u = 0 := by rw [euclideanPlanarCross_def]; ring

lemma euclideanPlanarCross_anticomm (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u v = -euclideanPlanarCross v u := by
  rw [euclideanPlanarCross_def, euclideanPlanarCross_def]; ring

@[simp, grind =]
lemma euclideanPlanarCross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross (u₁ + u₂) v = euclideanPlanarCross u₁ v + euclideanPlanarCross u₂ v := by
  simp only [euclideanPlanarCross_def, PiLp.add_apply]; ring

@[simp, grind =]
lemma euclideanPlanarCross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u (v₁ + v₂) = euclideanPlanarCross u v₁ + euclideanPlanarCross u v₂ := by
  simp only [euclideanPlanarCross_def, PiLp.add_apply]; ring

@[simp, grind =]
lemma euclideanPlanarCross_smul_left (r : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross (r • u) v = r * euclideanPlanarCross u v := by
  simp only [euclideanPlanarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
lemma euclideanPlanarCross_smul_right (r : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u (r • v) = r * euclideanPlanarCross u v := by
  simp only [euclideanPlanarCross_def, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
lemma euclideanPlanarCross_neg_left (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross (-u) v = -euclideanPlanarCross u v := by
  simpa using euclideanPlanarCross_smul_left (-1 : ℝ) u v

@[simp, grind =]
lemma euclideanPlanarCross_neg_right (u v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u (-v) = -euclideanPlanarCross u v := by
  simpa using euclideanPlanarCross_smul_right (-1 : ℝ) u v

@[simp, grind =]
lemma euclideanPlanarCross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross (u₁ - u₂) v = euclideanPlanarCross u₁ v - euclideanPlanarCross u₂ v := by
  rw [sub_eq_add_neg, euclideanPlanarCross_add_left, euclideanPlanarCross_neg_left, sub_eq_add_neg]

@[simp, grind =]
lemma euclideanPlanarCross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlanarCross u (v₁ - v₂) = euclideanPlanarCross u v₁ - euclideanPlanarCross u v₂ := by
  rw [sub_eq_add_neg, euclideanPlanarCross_add_right, euclideanPlanarCross_neg_right,
    sub_eq_add_neg]

/-- The canonical area form on `EuclideanSpace ℝ (Fin 2)` induced by its standard orthonormal basis
coincides with `Papers.arxiv_2207_02582.euclideanPlanarCross`. -/
theorem areaForm_euclidean_eq_euclideanPlanarCross (u v : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.areaForm u v =
      euclideanPlanarCross u v := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let o := b.toBasis.orientation
  change o.areaForm u v = euclideanPlanarCross u v
  rw [o.areaForm_to_volumeForm, o.volumeForm_robust b rfl, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp only [b, Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    euclideanPlanarCross_def]
  ring

section EuclideanAngularMomentum

variable {N : ℕ}

/-- Total planar angular momentum $J(m, q, v) = \sum_a m_a (q_a \wedge v_a)$ on
`EuclideanSpace ℝ (Fin 2)` defined via Montgomery's two-dimensional cross product. -/
def euclideanAngularMomentum (m : Fin N → ℝ) (q v : Fin N → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ a, m a * euclideanPlanarCross (q a) (v a)

lemma euclideanAngularMomentum_def (m : Fin N → ℝ) (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q v = ∑ a, m a * euclideanPlanarCross (q a) (v a) := by rfl

@[simp, grind =]
lemma euclideanAngularMomentum_zero_left (m : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m 0 v = 0 := by simp [euclideanAngularMomentum_def]

@[simp, grind =]
lemma euclideanAngularMomentum_zero_right (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q 0 = 0 := by simp [euclideanAngularMomentum_def]

@[simp, grind =]
lemma euclideanAngularMomentum_zero_mass (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum 0 q v = 0 := by simp [euclideanAngularMomentum_def]

@[simp, grind =]
lemma euclideanAngularMomentum_self (m : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q q = 0 := by simp [euclideanAngularMomentum_def]

@[simp, grind =]
lemma euclideanAngularMomentum_add_left (m : Fin N → ℝ)
    (q₁ q₂ v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m (q₁ + q₂) v =
      euclideanAngularMomentum m q₁ v + euclideanAngularMomentum m q₂ v := by
  simp only [euclideanAngularMomentum_def, Pi.add_apply, euclideanPlanarCross_add_left, mul_add,
    Finset.sum_add_distrib]

@[simp, grind =]
lemma euclideanAngularMomentum_add_right (m : Fin N → ℝ)
    (q v₁ v₂ : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q (v₁ + v₂) =
      euclideanAngularMomentum m q v₁ + euclideanAngularMomentum m q v₂ := by
  simp only [euclideanAngularMomentum_def, Pi.add_apply, euclideanPlanarCross_add_right, mul_add,
    Finset.sum_add_distrib]

@[simp, grind =]
lemma euclideanAngularMomentum_smul_left (m : Fin N → ℝ) (r : ℝ)
    (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m (r • q) v = r * euclideanAngularMomentum m q v := by
  simp only [euclideanAngularMomentum_def, Pi.smul_apply, euclideanPlanarCross_smul_left,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
lemma euclideanAngularMomentum_smul_right (m : Fin N → ℝ) (r : ℝ)
    (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q (r • v) = r * euclideanAngularMomentum m q v := by
  simp only [euclideanAngularMomentum_def, Pi.smul_apply, euclideanPlanarCross_smul_right,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
lemma euclideanAngularMomentum_neg_left (m : Fin N → ℝ) (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m (-q) v = -euclideanAngularMomentum m q v := by
  simpa using euclideanAngularMomentum_smul_left m (-1 : ℝ) q v

@[simp, grind =]
lemma euclideanAngularMomentum_neg_right (m : Fin N → ℝ) (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q (-v) = -euclideanAngularMomentum m q v := by
  simpa using euclideanAngularMomentum_smul_right m (-1 : ℝ) q v

@[simp, grind =]
lemma euclideanAngularMomentum_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ)
    (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum (m ∘ σ) (q ∘ σ) (v ∘ σ) = euclideanAngularMomentum m q v := by
  simpa [euclideanAngularMomentum_def, Function.comp_apply] using
    Equiv.sum_comp σ (fun a ↦ m a * euclideanPlanarCross (q a) (v a))

/-- Identification of `Papers.arxiv_2207_02582.euclideanAngularMomentum` with coordinate-free
`Dynamics.planarAngularMomentum` for the standard orientation on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanAngularMomentum_eq_planarAngularMomentum (m : Fin N → ℝ)
    (q v : Fin N → EuclideanSpace ℝ (Fin 2)) :
    euclideanAngularMomentum m q v =
      planarAngularMomentum (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation m q v := by
  rw [euclideanAngularMomentum_def, planarAngularMomentum_def]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [areaForm_euclidean_eq_euclideanPlanarCross]

end EuclideanAngularMomentum

end EuclideanPlanarAngularMomentum

/-! ### Gravitational $N$-body ODE and brake / dropped orbit predicates -/

section GravitationalODE

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve of configurations $q : \mathbb{R} \to \mathrm{Fin}\, N \to E$ solves Montgomery's
gravitational $N$-body equation $\ddot{q} = -\nabla_M V(q)$ on $I \subseteq \mathbb{R}$ with
gravitational constant $G$ and masses $m$ if at every $t \in I$ the configuration $q(t)$ is
collision-free and each body trajectory $s \mapsto q(s)_a$ is differentiable at $t$ with second
derivative $(-\nabla_M V(q(t)))_a$. -/
def IsGravitationalSolOn (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, IsCollisionFree (q t) ∧
    ∀ a, DifferentiableAt ℝ (fun s ↦ q s a) t ∧
      HasDerivAt (fun s ↦ deriv (fun u ↦ q u a) s) (-gravitationalGrad G m (q t) a) t

lemma isGravitationalSolOn_def (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) (I : Set ℝ) :
    IsGravitationalSolOn G m q I =
      (∀ t ∈ I, IsCollisionFree (q t) ∧
        ∀ a, DifferentiableAt ℝ (fun s ↦ q s a) t ∧
          HasDerivAt (fun s ↦ deriv (fun u ↦ q u a) s) (-gravitationalGrad G m (q t) a) t) := by
  rfl

@[simp, grind =]
lemma isGravitationalSolOn_iff {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G m q I ↔
      ∀ t ∈ I, IsCollisionFree (q t) ∧
        ∀ a, DifferentiableAt ℝ (fun s ↦ q s a) t ∧
          HasDerivAt (fun s ↦ deriv (fun u ↦ q u a) s) (-gravitationalGrad G m (q t) a) t := by
  rfl

lemma IsGravitationalSolOn.isCollisionFree {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) : IsCollisionFree (q t) := (hq t ht).1

lemma IsGravitationalSolOn.differentiableAt {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) (a : Fin N) :
    DifferentiableAt ℝ (fun s ↦ q s a) t := ((hq t ht).2 a).1

lemma IsGravitationalSolOn.hasDerivAt_deriv {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) (a : Fin N) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ q u a) s) (-gravitationalGrad G m (q t) a) t :=
  ((hq t ht).2 a).2

lemma IsGravitationalSolOn.mono {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I J : Set ℝ}
    (hq : IsGravitationalSolOn G m q I) (hJI : J ⊆ I) : IsGravitationalSolOn G m q J :=
  fun t ht ↦ hq t (hJI ht)

/-- **Mass-rescaling bridge**: `Papers.arxiv_2207_02582.IsGravitationalSolOn G m q I` holds if and
only if $q$
satisfies `Dynamics.IsNewtonianSolutionOn (G • m) q I` for the scaled mass vector $G \cdot m$. -/
@[grind =]
theorem isGravitationalSolOn_iff_isNewtonianSolutionOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G m q I ↔ IsNewtonianSolutionOn (G • m) q I := by
  rw [isGravitationalSolOn_iff, isNewtonianSolutionOn_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦
    and_congr_right fun _ ↦ ?_
  have heq : -gravitationalGrad G m (q t) a = newtonianGrad (G • m) (q t) a :=
    congr_fun (neg_gravitationalGrad_eq G m (q t)) a
  rw [heq]

lemma IsGravitationalSolOn.isNewtonianSolutionOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hq : IsGravitationalSolOn G m q I) :
    IsNewtonianSolutionOn (G • m) q I := isGravitationalSolOn_iff_isNewtonianSolutionOn.mp hq

lemma IsGravitationalSolOn.differentiableAt_pi {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) :
    DifferentiableAt ℝ q t := hq.isNewtonianSolutionOn.differentiableAt_pi ht

lemma IsGravitationalSolOn.hasDerivAt_pi {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt q (fun a ↦ deriv (fun u ↦ q u a) t) t := hq.isNewtonianSolutionOn.hasDerivAt_pi ht

lemma IsGravitationalSolOn.deriv_apply {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) (a : Fin N) :
    deriv q t a = deriv (fun u ↦ q u a) t := hq.isNewtonianSolutionOn.deriv_apply ht a

/-- **Bridge between `Papers.arxiv_2207_02582.IsGravitationalSolOn` and
`Dynamics.IsSecondOrderSolOn`** on any open
set $I \subseteq \mathbb{R}$. -/
theorem isGravitationalSolOn_iff_isSecondOrderSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I) :
    IsGravitationalSolOn G m q I ↔
      (∀ t ∈ I, IsCollisionFree (q t)) ∧ IsSecondOrderSolOn (-gravitationalGrad G m) q I := by
  rw [isGravitationalSolOn_iff_isNewtonianSolutionOn,
    isNewtonianSolutionOn_iff_isSecondOrderSolOn hI,
    show (-gravitationalGrad G m : (Fin N → E) → Fin N → E) = newtonianGrad (G • m) from
      funext fun y ↦ neg_gravitationalGrad_eq G m y]

/-- Global specialization of `Papers.arxiv_2207_02582.isGravitationalSolOn_iff_isSecondOrderSolOn`
on `Set.univ`.
-/
theorem isGravitationalSolOn_univ_iff_isSecondOrderSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} :
    IsGravitationalSolOn G m q Set.univ ↔
      (∀ t, IsCollisionFree (q t)) ∧ IsSecondOrderSolOn (-gravitationalGrad G m) q Set.univ := by
  simpa using isGravitationalSolOn_iff_isSecondOrderSolOn (G := G) (m := m) (q := q) isOpen_univ

/-- Time-translation symmetry of `Papers.arxiv_2207_02582.IsGravitationalSolOn`. -/
theorem isGravitationalSolOn_add_const {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalSolOn G m q I) (t₀ : ℝ) :
    IsGravitationalSolOn G m (fun t ↦ q (t + t₀)) {t | t + t₀ ∈ I} :=
  isGravitationalSolOn_iff_isNewtonianSolutionOn.mpr
    (isNewtonianSolutionOn_add_const hq.isNewtonianSolutionOn t₀)

/-- Time-reversal symmetry of `Papers.arxiv_2207_02582.IsGravitationalSolOn`. -/
theorem isGravitationalSolOn_neg {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalSolOn G m q I) :
    IsGravitationalSolOn G m (fun t ↦ q (-t)) {t | -t ∈ I} :=
  isGravitationalSolOn_iff_isNewtonianSolutionOn.mpr
    (isNewtonianSolutionOn_neg hq.isNewtonianSolutionOn)

/-- Spatial-translation invariance of `Papers.arxiv_2207_02582.IsGravitationalSolOn`. -/
theorem isGravitationalSolOn_add_const_vec_iff {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (v₀ : E) :
    IsGravitationalSolOn G m (fun t a ↦ q t a + v₀) I ↔ IsGravitationalSolOn G m q I := by
  rw [isGravitationalSolOn_iff_isNewtonianSolutionOn,
    isGravitationalSolOn_iff_isNewtonianSolutionOn, isNewtonianSolutionOn_add_const_vec_iff]

/-- Affine-isometry equivalence invariance of `Papers.arxiv_2207_02582.IsGravitationalSolOn`. -/
theorem isGravitationalSolOn_comp_affineIsometryEquiv_iff {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : E ≃ᵃⁱ[ℝ] F)
    {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G m (fun t a ↦ R (q t a)) I ↔ IsGravitationalSolOn G m q I := by
  rw [isGravitationalSolOn_iff_isNewtonianSolutionOn,
    isGravitationalSolOn_iff_isNewtonianSolutionOn,
    isNewtonianSolutionOn_comp_affineIsometryEquiv_iff]

/-- Simultaneous body-and-mass permutation invariance of
`Papers.arxiv_2207_02582.IsGravitationalSolOn`. -/
theorem isGravitationalSolOn_comp_equiv_iff (σ : Fin N ≃ Fin N) {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G (m ∘ σ) (fun t ↦ q t ∘ σ) I ↔ IsGravitationalSolOn G m q I := by
  rw [isGravitationalSolOn_iff_isNewtonianSolutionOn,
    isGravitationalSolOn_iff_isNewtonianSolutionOn,
    show G • (m ∘ σ) = (G • m) ∘ σ from rfl, isNewtonianSolutionOn_comp_equiv_iff]

/-- Mass-preserving permutation invariance of `Papers.arxiv_2207_02582.IsGravitationalSolOn`. -/
theorem isGravitationalSolOn_comp_perm_iff {σ : Equiv.Perm (Fin N)} {G : ℝ} {m : Fin N → ℝ}
    (hσ : m ∘ σ = m) {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalSolOn G m (fun t ↦ q t ∘ σ) I ↔ IsGravitationalSolOn G m q I := by
  nth_rw 1 [← hσ]; exact isGravitationalSolOn_comp_equiv_iff σ

/-- A curve $q : \mathbb{R} \to \mathrm{Fin}\, N \to E$ is a gravitational **brake solution** (or
free-fall solution) on $I \subseteq \mathbb{R}$ if it solves $\ddot{q} = -\nabla_M V(q)$ on $I$
and admits at least one brake instant $t_0 \in I$ at which every body is instantaneously at rest
($\dot{q}_a(t_0) = 0$ for all $a$). -/
def IsGravitationalBrakeOn (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) (I : Set ℝ) : Prop :=
  IsGravitationalSolOn G m q I ∧ ∃ t₀ ∈ I, ∀ a, deriv (fun s ↦ q s a) t₀ = 0

lemma isGravitationalBrakeOn_def (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) (I : Set ℝ) :
    IsGravitationalBrakeOn G m q I =
      (IsGravitationalSolOn G m q I ∧ ∃ t₀ ∈ I, ∀ a, deriv (fun s ↦ q s a) t₀ = 0) := by rfl

@[simp, grind =]
lemma isGravitationalBrakeOn_iff {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalBrakeOn G m q I ↔
      IsGravitationalSolOn G m q I ∧ ∃ t₀ ∈ I, ∀ a, deriv (fun s ↦ q s a) t₀ = 0 := by rfl

lemma IsGravitationalBrakeOn.isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hq : IsGravitationalBrakeOn G m q I) : IsGravitationalSolOn G m q I := hq.1

/-- Equivalence between `Papers.arxiv_2207_02582.IsGravitationalBrakeOn` on `Set.univ` and
collision-free
`Dynamics.IsBrakeOrbit (-gravitationalGrad G m)`. -/
theorem isGravitationalBrakeOn_univ_iff_isBrakeOrbit {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} :
    IsGravitationalBrakeOn G m q Set.univ ↔
      (∀ t, IsCollisionFree (q t)) ∧ IsBrakeOrbit (-gravitationalGrad G m) q := by
  rw [isBrakeOrbit_iff]
  refine ⟨fun ⟨hsol, t₀, _, hb⟩ ↦ ?_, fun ⟨hcf, hsol2, t₀, hb⟩ ↦ ?_⟩
  · have ⟨hcf, hsol2⟩ := isGravitationalSolOn_univ_iff_isSecondOrderSolOn.mp hsol
    exact ⟨hcf, hsol2, t₀, isBrakeAt_iff.mpr
      (funext fun a ↦ (hsol.deriv_apply (Set.mem_univ t₀) a).trans (hb a))⟩
  · have hsol := isGravitationalSolOn_univ_iff_isSecondOrderSolOn.mpr ⟨hcf, hsol2⟩
    refine ⟨hsol, t₀, Set.mem_univ t₀, fun a ↦ ?_⟩
    rw [← hsol.deriv_apply (Set.mem_univ t₀) a, isBrakeAt_iff.mp hb, Pi.zero_apply]

/-- A curve $q : \mathbb{R} \to \mathrm{Fin}\, N \to E$ is a gravitational **dropped solution** on
$I \subseteq \mathbb{R}$ if it solves $\ddot{q} = -\nabla_M V(q)$ on $I$ with $0 \in I$ and all
bodies are released from rest at $t = 0$ ($\dot{q}_a(0) = 0$ for all $a$). -/
def IsGravitationalDroppedOn (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) (I : Set ℝ) : Prop :=
  IsGravitationalSolOn G m q I ∧ 0 ∈ I ∧ ∀ a, deriv (fun s ↦ q s a) 0 = 0

lemma isGravitationalDroppedOn_def (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) (I : Set ℝ) :
    IsGravitationalDroppedOn G m q I =
      (IsGravitationalSolOn G m q I ∧ 0 ∈ I ∧ ∀ a, deriv (fun s ↦ q s a) 0 = 0) := by rfl

@[simp, grind =]
lemma isGravitationalDroppedOn_iff {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ} :
    IsGravitationalDroppedOn G m q I ↔
      IsGravitationalSolOn G m q I ∧ 0 ∈ I ∧ ∀ a, deriv (fun s ↦ q s a) 0 = 0 := by rfl

lemma IsGravitationalDroppedOn.isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hq : IsGravitationalDroppedOn G m q I) : IsGravitationalSolOn G m q I := hq.1

lemma IsGravitationalDroppedOn.zero_mem {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalDroppedOn G m q I) : 0 ∈ I := hq.2.1

lemma IsGravitationalDroppedOn.deriv_zero {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hq : IsGravitationalDroppedOn G m q I) (a : Fin N) : deriv (fun s ↦ q s a) 0 = 0 := hq.2.2 a

lemma IsGravitationalDroppedOn.isBrakeAt_zero {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} (hq : IsGravitationalDroppedOn G m q I) : IsBrakeAt q 0 :=
  isBrakeAt_iff.mpr
    (funext fun a ↦ (hq.isGravitationalSolOn.deriv_apply hq.zero_mem a).trans (hq.deriv_zero a))

/-- Every gravitational dropped solution on $I$ is a gravitational brake solution on $I$ (with
brake instant $t_0 = 0$). -/
theorem IsGravitationalDroppedOn.isGravitationalBrakeOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hq : IsGravitationalDroppedOn G m q I) :
    IsGravitationalBrakeOn G m q I := ⟨hq.1, 0, hq.2.1, hq.2.2⟩

/-- Translating time to any brake instant $t_0 \in I$ turns a gravitational brake solution on $I$
into a gravitational dropped solution on $\{t \mid t + t_0 \in I\}$. -/
theorem isGravitationalDroppedOn_add_const_of_deriv_eq_zero {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} {t₀ : ℝ} (hq : IsGravitationalSolOn G m q I) (ht₀ : t₀ ∈ I)
    (hb : ∀ a, deriv (fun s ↦ q s a) t₀ = 0) :
    IsGravitationalDroppedOn G m (fun t ↦ q (t + t₀)) {t | t + t₀ ∈ I} := by
  refine ⟨isGravitationalSolOn_add_const hq t₀, by simpa using ht₀, fun a ↦ ?_⟩
  rw [show (fun s ↦ (fun t ↦ q (t + t₀)) s a) = fun s ↦ (fun u ↦ q u a) (s + t₀) from rfl,
    deriv_comp_add_const (fun u ↦ q u a) t₀ 0, zero_add]; exact hb a

/-- A global curve $q : \mathbb{R} \to \mathrm{Fin}\, N \to E$ is a **global gravitational dropped
orbit** if it solves $\ddot{q} = -\nabla_M V(q)$ on all of $\mathbb{R}$ with zero initial velocity
at $t = 0$. -/
def IsGravitationalDroppedOrbit (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) : Prop :=
  IsGravitationalDroppedOn G m q Set.univ

lemma isGravitationalDroppedOrbit_def (G : ℝ) (m : Fin N → ℝ) (q : ℝ → Fin N → E) :
    IsGravitationalDroppedOrbit G m q = IsGravitationalDroppedOn G m q Set.univ := by rfl

@[simp, grind =]
lemma isGravitationalDroppedOrbit_iff {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} :
    IsGravitationalDroppedOrbit G m q ↔
      IsGravitationalSolOn G m q Set.univ ∧ ∀ a, deriv (fun s ↦ q s a) 0 = 0 := by
  simp [isGravitationalDroppedOrbit_def]

lemma IsGravitationalDroppedOrbit.isGravitationalDroppedOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q) :
    IsGravitationalDroppedOn G m q Set.univ := hq

lemma IsGravitationalDroppedOrbit.isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q) :
    IsGravitationalSolOn G m q Set.univ := hq.1

lemma IsGravitationalDroppedOrbit.isGravitationalBrakeOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} (hq : IsGravitationalDroppedOrbit G m q) :
    IsGravitationalBrakeOn G m q Set.univ := IsGravitationalDroppedOn.isGravitationalBrakeOn hq

/-- **Bridge between `Papers.arxiv_2207_02582.IsGravitationalDroppedOrbit` and
`Dynamics.IsDroppedOrbit`**: a curve
is a global gravitational dropped orbit if and only if it is everywhere collision-free and satisfies
`Dynamics.IsDroppedOrbit (-gravitationalGrad G m) q`. -/
theorem isGravitationalDroppedOrbit_iff_isDroppedOrbit {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} :
    IsGravitationalDroppedOrbit G m q ↔
      (∀ t, IsCollisionFree (q t)) ∧ IsDroppedOrbit (-gravitationalGrad G m) q := by
  rw [isDroppedOrbit_iff]
  refine ⟨fun hq ↦ ?_, fun ⟨hcf, hsol2, hb0⟩ ↦ ?_⟩
  · have ⟨hcf, hsol2⟩ := isGravitationalSolOn_univ_iff_isSecondOrderSolOn.mp hq.1
    exact ⟨hcf, hsol2, IsGravitationalDroppedOn.isBrakeAt_zero hq⟩
  · have hsol := isGravitationalSolOn_univ_iff_isSecondOrderSolOn.mpr ⟨hcf, hsol2⟩
    refine ⟨hsol, Set.mem_univ 0, fun a ↦ ?_⟩
    rw [← hsol.deriv_apply (Set.mem_univ 0) a, isBrakeAt_iff.mp hb0, Pi.zero_apply]

end GravitationalODE

/-! ### Non-vacuity and non-equilibrium witnesses -/

section Witnesses

/-- **Absence of stationary gravitational solutions**: for $G > 0$, $N \ge 2$ strictly positive
masses, and any nonempty time set $I \subseteq \mathbb{R}$, no constant configuration
$t \mapsto q_0$ solves $\ddot{q} = -\nabla_M V(q)$ on $I$. -/
theorem not_isGravitationalSolOn_const {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ a, 0 < m a) {I : Set ℝ} (hI : I.Nonempty) (q₀ : Fin N → E) :
    ¬ IsGravitationalSolOn G m (fun _ ↦ q₀) I := by
  rw [isGravitationalSolOn_iff_isNewtonianSolutionOn]
  exact not_isNewtonianSolutionOn_const hN (fun a ↦ mul_pos hG (hm a)) hI q₀

/-- **Planar three-body dropped-solution witness**: for any $G > 0$, side length $L > 0$, and
strictly positive planar three-body masses $m : \mathrm{Fin}\, 3 \to \mathbb{R}$, there exist
$T > 0$ and a curve $q : \mathbb{R} \to \mathrm{Fin}\, 3 \to \mathrm{EuclideanSpace}\, \mathbb{R}\,
(\mathrm{Fin}\, 2)$ starting from `Dynamics.equilateralTriangle2D L` at $t = 0$ that satisfies
`Papers.arxiv_2207_02582.IsGravitationalDroppedOn G m q (Set.Ioo (-T) T)`. -/
theorem exists_planar_threeBody_isGravitationalDroppedOn {G L : ℝ} (hG : 0 < G) (hL : 0 < L)
    {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    ∃ (T : ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      0 < T ∧ q 0 = equilateralTriangle2D L ∧
        IsGravitationalDroppedOn G m q (Set.Ioo (-T) T) := by
  have hmG : ∀ a : Fin 3, 0 < (G • m) a := fun a ↦ mul_pos hG (hm a)
  let lam := totalMass (G • m) / L ^ 3
  have hcc : IsCentralConfigWith (G • m) (equilateralTriangle2D L) lam :=
    isCentralConfigWith_of_equilateral (by decide) hmG hL
      fun _ _ hab ↦ norm_sub_equilateralTriangle2D hL hab
  have hlam : 0 < lam := div_pos (totalMass_pos (by decide) hmG) (pow_pos hL 3)
  have hT : 0 < freeFallCollisionTime lam := freeFallCollisionTime_pos hlam
  exact ⟨freeFallCollisionTime lam, freeFallOrbit (G • m) (equilateralTriangle2D L) lam, hT,
    freeFallOrbit_zero hlam, isGravitationalSolOn_iff_isNewtonianSolutionOn.mpr
      (isNewtonianSolutionOn_freeFallOrbit hcc hlam), ⟨by linarith, hT⟩,
      fun a ↦ deriv_freeFallOrbit_zero hlam a⟩

end Witnesses

end Papers.arxiv_2207_02582
