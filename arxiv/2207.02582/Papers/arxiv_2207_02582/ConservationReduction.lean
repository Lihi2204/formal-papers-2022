module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Richard Montgomery, "Dropping Bodies",
arXiv:2207.02582 (v1), https://arxiv.org/abs/2207.02582. Original paper copyright (c) 2022
Richard Montgomery, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2207_02582.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gravitational Conservation Laws, Barycentric Reduction, and Planar Reduction

Formalization of Section 2 ("The problem", `lines 283–307`) of Richard Montgomery, *Dropping
Bodies* (`arXiv:2207.02582v1`, `Try4.tex`):

- **Center-of-mass invariance, barycentric reduction, conservation laws, and dropped-solution
  properties**: invariance of the center-of-mass subspace $\sum_a m_a q_a = 0$
  (`Papers.arxiv_2207_02582.sum_smul_eq_zero_of_isGravitationalSolOn`), reduction of arbitrary
  solutions and dropped solutions via subtraction of the barycenter
  (`Papers.arxiv_2207_02582.isGravitationalSolOn_sub_barycenter_and_centered`,
  `Papers.arxiv_2207_02582.isGravitationalDroppedOn_sub_barycenter_and_centered`,
  `Papers.arxiv_2207_02582.barycenter_congr_of_isGravitationalDroppedOn`), conservation of total
  mechanical energy, linear momentum, and planar angular momentum along connected open intervals
  (`Papers.arxiv_2207_02582.totalGravitationalEnergy_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.linearMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.planarAngularMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum_congr_of_isGravitationalSolOn`), and the
  vanishing of linear and angular momenta together with strict negativity of total mechanical energy
  along every dropped gravitational solution
  (`Papers.arxiv_2207_02582.dropped_gravitational_zero_momenta_and_neg_energy`).
- **Planar reduction of spatial dropped three-body solutions**: every dropped three-body solution
  in three-dimensional Euclidean space $\mathbb{R}^3$ (or any real inner-product space of finite
  dimension at least $2$) remains in a two-dimensional affine plane containing the initial triangle
  $q_0(0), q_1(0), q_2(0)$ and pulls back via a linear isometric embedding
  $\iota : \mathbb{R}^2 \hookrightarrow \mathbb{R}^3$ to a genuine planar dropped three-body
  solution on $\mathbb{R}^2$
  (`Papers.arxiv_2207_02582.dropped_threeBody_remains_coplanar_and_reduces_to_plane`,
  `Papers.arxiv_2207_02582.dropped_threeBody_barycentric_coplanar_reduction`,
  `Papers.arxiv_2207_02582.spatial_dropped_threeBody_remains_coplanar_and_reduces_to_plane`).

## Main declarations

- `Papers.arxiv_2207_02582.sum_smul_eq_zero_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_sub_barycenter_and_centered`,
  `Papers.arxiv_2207_02582.isGravitationalDroppedOn_sub_barycenter_and_centered`,
  `Papers.arxiv_2207_02582.barycenter_congr_of_isGravitationalDroppedOn`,
  `Papers.arxiv_2207_02582.totalGravitationalEnergy_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.linearMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.planarAngularMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.dropped_gravitational_zero_linearMomentum_and_neg_energy`,
  `Papers.arxiv_2207_02582.dropped_gravitational_zero_planarMomenta_and_neg_energy`,
  `Papers.arxiv_2207_02582.dropped_gravitational_zero_momenta_and_neg_energy`.
- `Papers.arxiv_2207_02582.dropped_threeBody_remains_coplanar_and_reduces_to_plane`,
  `Papers.arxiv_2207_02582.dropped_threeBody_barycentric_coplanar_reduction`,
  `Papers.arxiv_2207_02582.spatial_dropped_threeBody_remains_coplanar_and_reduces_to_plane`.

## Source correspondence

From `Try4.tex` (`arXiv:2207.02582v1`):
- Section 2, `\label{N}` and `\label{eq: potential}` (`lines 283–288`): center-of-mass subspace
  invariance $\sum_a m_a q_a = 0$ and reduction to center-of-mass zero —
  `Papers.arxiv_2207_02582.sum_smul_eq_zero_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.isGravitationalSolOn_sub_barycenter_and_centered`,
  `Papers.arxiv_2207_02582.isGravitationalDroppedOn_sub_barycenter_and_centered`,
  `Papers.arxiv_2207_02582.barycenter_congr_of_isGravitationalDroppedOn`.
- Section 2 (`lines 290–299`): conservation of total mechanical energy, linear momentum, and planar
  angular momentum, and the zero-momenta / negative-energy properties of all dropped solutions —
  `Papers.arxiv_2207_02582.totalGravitationalEnergy_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.linearMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.planarAngularMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.euclideanAngularMomentum_congr_of_isGravitationalSolOn`,
  `Papers.arxiv_2207_02582.dropped_gravitational_zero_linearMomentum_and_neg_energy`,
  `Papers.arxiv_2207_02582.dropped_gravitational_zero_planarMomenta_and_neg_energy`,
  `Papers.arxiv_2207_02582.dropped_gravitational_zero_momenta_and_neg_energy`.
- Section 2 (`lines 300–306`): coplanarity of spatial dropped three-body trajectories in
  $\mathbb{R}^3$ and isometric identification with planar three-body dynamics in $\mathbb{R}^2$ —
  `Papers.arxiv_2207_02582.dropped_threeBody_remains_coplanar_and_reduces_to_plane`,
  `Papers.arxiv_2207_02582.dropped_threeBody_barycentric_coplanar_reduction`,
  `Papers.arxiv_2207_02582.spatial_dropped_threeBody_remains_coplanar_and_reduces_to_plane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_02582

open Dynamics

open scoped EuclideanSpace InnerProductSpace Topology

/-! ### Section 2 — Center-of-mass invariance, barycentric reduction, and conservation laws -/

section CenterOfMassAndLinearMomentum

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_smul_neg_gravitationalGrad (G : ℝ) (m : Fin N → ℝ) (q : Fin N → E) :
    ∑ a, m a • (-gravitationalGrad G m q a) = 0 := by
  have hterm : ∀ a, m a • (-gravitationalGrad G m q a) = G • (m a • newtonianGrad m q a) :=
    fun a ↦ by rw [gravitationalGrad_apply_eq_neg_smul, neg_neg, smul_comm]
  simp_rw [hterm, ← Finset.smul_sum, sum_smul_newtonianGrad, smul_zero]

private lemma hasDerivAt_sum_smul_pos_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hq : IsGravitationalSolOn G m q I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ a, m a • q s a) (∑ a, m a • deriv q t a) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    ((hq.differentiableAt ht a).hasDerivAt).const_smul (m a)
  refine hsum.congr_deriv ?_
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hq.deriv_apply ht a]

private lemma hasDerivAt_sum_smul_vel_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I) (hq : IsGravitationalSolOn G m q I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∑ a, m a • deriv q s a) 0 t := by
  have hev : (fun s ↦ ∑ a, m a • deriv q s a) =ᶠ[𝓝 t]
      fun s ↦ ∑ a, (m a • fun u ↦ deriv (fun w ↦ q w a) u) s := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [Pi.smul_apply]; rw [hq.deriv_apply hs a]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
    (hq.hasDerivAt_deriv ht a).const_smul (m a)
  exact (hsum.congr_deriv (sum_smul_neg_gravitationalGrad G m (q t))).congr_of_eventuallyEq hev

/-- **Conservation of total linear momentum** $\sum_a m_a \dot{q}_a$ along any solution of
$\ddot{q} = -\nabla_M V(q)$ on an open preconnected set $I \subseteq \mathbb{R}$ (valid for all
$G \in \mathbb{R}$ and $m : \mathrm{Fin}\, N \to \mathbb{R}$). -/
theorem linearMomentum_congr_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalSolOn G m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    ∑ a, m a • deriv q t a = ∑ a, m a • deriv q s a := by
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ ∑ a, m a • deriv q u a) 0 τ :=
    fun τ hτ ↦ hasDerivAt_sum_smul_vel_of_isGravitationalSolOn hI_open hq hτ
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- Every gravitational dropped solution on an open preconnected set $I \subseteq \mathbb{R}$ has
identically zero total linear momentum on $I$. -/
theorem linearMomentum_eq_zero_of_isGravitationalDroppedOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) {t : ℝ} (ht : t ∈ I) :
    ∑ a, m a • deriv q t a = 0 := by
  rw [linearMomentum_congr_of_isGravitationalSolOn hI_open hI_conn hq.isGravitationalSolOn ht
    hq.zero_mem, isBrakeAt_iff.mp hq.isBrakeAt_zero]
  simp

/-- **Center-of-mass subspace invariance**: if $q$ solves $\ddot{q} = -\nabla_M V(q)$ on an open
preconnected set $I \subseteq \mathbb{R}$ and satisfies $\sum_a m_a q_a(t_0) = 0$ and
$\sum_a m_a \dot{q}_a(t_0) = 0$ at $t_0 \in I$, then $\sum_a m_a q_a(t) = 0$ for all $t \in I$
(valid for all $G \in \mathbb{R}$). -/
theorem sum_smul_eq_zero_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E}
    {I : Set ℝ} {t₀ : ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hq : IsGravitationalSolOn G m q I)
    (hpos : ∑ a, m a • q t₀ a = 0) (hvel : ∑ a, m a • deriv (fun s ↦ q s a) t₀ = 0) :
    ∀ t ∈ I, ∑ a, m a • q t a = 0 := by
  have hvel₀ : ∑ a, m a • deriv q t₀ a = 0 := by
    rw [← hvel]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hq.deriv_apply ht₀ a]
  have hd : ∀ τ ∈ I, HasDerivAt (fun s ↦ ∑ a, m a • q s a) 0 τ := fun τ hτ ↦ by
    have hcongr := linearMomentum_congr_of_isGravitationalSolOn hI_open hI_conn hq hτ ht₀
    rw [hvel₀] at hcongr
    exact (hasDerivAt_sum_smul_pos_of_isGravitationalSolOn hq hτ).congr_deriv hcongr
  intro t ht
  simpa only [hpos] using hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht ht₀

/-- **Stationarity of the barycenter along dropped gravitational solutions**: when $I$ is open and
preconnected and $q$ is a dropped gravitational solution on $I$, the barycenter $c(m, q(t))$ is
constant and equal to $c(m, q(0))$ throughout $I$. -/
theorem barycenter_congr_of_isGravitationalDroppedOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) {t : ℝ} (ht : t ∈ I) :
    barycenter m (q t) = barycenter m (q 0) := by
  have hd : ∀ τ ∈ I, HasDerivAt (fun s ↦ ∑ a, m a • q s a) 0 τ := fun τ hτ ↦
    (hasDerivAt_sum_smul_pos_of_isGravitationalSolOn hq.isGravitationalSolOn hτ).congr_deriv
      (linearMomentum_eq_zero_of_isGravitationalDroppedOn hI_open hI_conn hq hτ)
  have hmom : (∑ a, m a • q t a) = ∑ a, m a • q 0 a :=
    hI_open.is_const_of_deriv_eq_zero hI_conn
      (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hd τ hτ).deriv) ht hq.zero_mem
  rw [barycenter_def, barycenter_def, hmom]

private lemma hasDerivAt_sub_barycenter_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q : ℝ → Fin N → E} {I : Set ℝ} (hq : IsGravitationalSolOn G m q I)
    {s : ℝ} (hs : s ∈ I) (a : Fin N) :
    HasDerivAt (fun u ↦ q u a - barycenter m (q u))
      ((totalMass m)⁻¹ • ∑ j, m j • (deriv (fun u ↦ q u a) s - deriv (fun u ↦ q u j) s)) s := by
  have hrel : ∀ u, q u a - barycenter m (q u) =
      (totalMass m)⁻¹ • ∑ j, m j • (q u a - q u j) := fun u ↦ by
    rw [← totalMass_smul_sub_barycenter hm (q u) a, inv_smul_smul₀ hm]
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (((hq.differentiableAt hs a).hasDerivAt).sub
      ((hq.differentiableAt hs j).hasDerivAt)).const_smul (m j)).const_smul
    (totalMass m)⁻¹).congr_of_eventuallyEq (.of_forall hrel)

/-- **Barycentric reduction of gravitational solutions**: when `totalMass m ≠ 0` and
$I \subseteq \mathbb{R}$ is open, subtracting the instantaneous barycenter
$\tilde{q}_a(t) = q_a(t) - c(m, q(t))$ reduces any solution of $\ddot{q} = -\nabla_M V(q)$ on $I$
to a solution on $I$ lying in the center-of-mass subspace $\sum_a m_a \tilde{q}_a(t) = 0$. -/
theorem isGravitationalSolOn_sub_barycenter_and_centered {G : ℝ} {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q : ℝ → Fin N → E} {I : Set ℝ} (hI : IsOpen I)
    (hq : IsGravitationalSolOn G m q I) :
    let q_tilde : ℝ → Fin N → E := fun t a ↦ q t a - barycenter m (q t)
    IsGravitationalSolOn G m q_tilde I ∧ ∀ t ∈ I, ∑ a, m a • q_tilde t a = 0 := by
  dsimp only
  refine ⟨isGravitationalSolOn_iff.mpr fun t ht ↦ ?_,
    fun t _ ↦ sum_smul_sub_barycenter hm (q t)⟩
  have hcf : IsCollisionFree (fun a ↦ q t a - barycenter m (q t)) := by
    simpa [sub_eq_add_neg] using
      (isCollisionFree_add_const_iff (-barycenter m (q t))).mpr (hq.isCollisionFree ht)
  refine ⟨hcf, fun a ↦
    ⟨(hasDerivAt_sub_barycenter_of_isGravitationalSolOn hm hq ht a).differentiableAt, ?_⟩⟩
  have hev : (fun s ↦ deriv (fun u ↦ q u a - barycenter m (q u)) s) =ᶠ[𝓝 t]
      fun s ↦ (totalMass m)⁻¹ •
        ∑ j, m j • (deriv (fun u ↦ q u a) s - deriv (fun u ↦ q u j) s) := by
    filter_upwards [hI.mem_nhds ht] with s hs
      using (hasDerivAt_sub_barycenter_of_isGravitationalSolOn hm hq hs a).deriv
  have hd2_sum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    ((hq.hasDerivAt_deriv ht a).sub
      (hq.hasDerivAt_deriv ht j)).const_smul (m j)).const_smul (totalMass m)⁻¹
  refine (hd2_sum.congr_deriv ?_).congr_of_eventuallyEq hev
  rw [show -gravitationalGrad G m (fun j ↦ q t j - barycenter m (q t)) a =
    -gravitationalGrad G m (q t) a by simp [sub_eq_add_neg]]
  simp only [smul_sub, Finset.sum_sub_distrib, sum_smul_neg_gravitationalGrad, sub_zero,
    ← Finset.sum_smul, ← totalMass_def, inv_smul_smul₀ hm]

/-- **Barycentric reduction of dropped gravitational solutions**: when `totalMass m ≠ 0` and
$I \subseteq \mathbb{R}$ is open and preconnected, subtracting the barycenter reduces any dropped
gravitational solution $q$ on $I$ to a centered dropped gravitational solution $\tilde{q}$ on $I$,
and $c(m, q(t)) = c(m, q(0))$ is constant on $I$. -/
theorem isGravitationalDroppedOn_sub_barycenter_and_centered {G : ℝ} {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) :
    let q_tilde : ℝ → Fin N → E := fun t a ↦ q t a - barycenter m (q t)
    IsGravitationalDroppedOn G m q_tilde I ∧
      (∀ t ∈ I, ∑ a, m a • q_tilde t a = 0) ∧
      ∀ t ∈ I, barycenter m (q t) = barycenter m (q 0) := by
  dsimp only
  have ⟨hsol, hcent⟩ :=
    isGravitationalSolOn_sub_barycenter_and_centered hm hI_open hq.isGravitationalSolOn
  refine ⟨isGravitationalDroppedOn_iff.mpr ⟨hsol, hq.zero_mem, fun a ↦ ?_⟩, hcent,
    fun t ht ↦ barycenter_congr_of_isGravitationalDroppedOn hI_open hI_conn hq ht⟩
  rw [(hasDerivAt_sub_barycenter_of_isGravitationalSolOn hm hq.isGravitationalSolOn
    hq.zero_mem a).deriv]
  simp [hq.deriv_zero]

end CenterOfMassAndLinearMomentum

section EnergyAndAngularMomentumConservation

section InnerProductEnergy

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Conservation of total gravitational energy** $K(\dot{q}) + V(q)$ along any solution of
$\ddot{q} = -\nabla_M V(q)$ on an open preconnected set $I \subseteq \mathbb{R}$. -/
theorem totalGravitationalEnergy_congr_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalSolOn G m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    totalGravitationalEnergy G m (q t) (deriv q t) =
      totalGravitationalEnergy G m (q s) (deriv q s) := by
  have ⟨hcf, hsol⟩ := (isGravitationalSolOn_iff_isSecondOrderSolOn hI_open).mp hq
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ totalGravitationalEnergy G m (q u) (deriv q u)) 0 τ :=
    fun τ hτ ↦ hasDerivAt_totalGravitationalEnergy G m (hcf τ hτ) (hsol.hasDerivAt hτ)
      (hsol.hasDerivAt_deriv hτ)
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- **Zero linear momentum and strictly negative energy of dropped gravitational solutions** on any
real inner-product space: for $G > 0$, $N \ge 2$ strictly positive masses, and any dropped
gravitational solution on an open preconnected set $I \subseteq \mathbb{R}$, every instant
$t \in I$ has $\sum_a m_a \dot{q}_a(t) = 0$ and $K(\dot{q}(t)) + V(q(t)) < 0$. -/
theorem dropped_gravitational_zero_linearMomentum_and_neg_energy {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) {t : ℝ} (ht : t ∈ I) :
    ∑ a, m a • deriv q t a = 0 ∧ totalGravitationalEnergy G m (q t) (deriv q t) < 0 := by
  refine ⟨linearMomentum_eq_zero_of_isGravitationalDroppedOn hI_open hI_conn hq ht, ?_⟩
  rw [totalGravitationalEnergy_congr_of_isGravitationalSolOn hI_open hI_conn
    hq.isGravitationalSolOn ht hq.zero_mem, isBrakeAt_iff.mp hq.isBrakeAt_zero]
  exact totalGravitationalEnergy_neg_of_zero_vel hG hN hm
    (hq.isGravitationalSolOn.isCollisionFree hq.zero_mem)

end InnerProductEnergy

section OrientedPlanarMomentum

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)]

private lemma hasDerivAt_planarAngularMomentum_gravitational (o : Orientation ℝ E (Fin 2))
    (G : ℝ) (m : Fin N → ℝ) {q v : ℝ → Fin N → E} {t : ℝ}
    (hdq : HasDerivAt q (v t) t) (hdv : HasDerivAt v (-gravitationalGrad G m (q t)) t) :
    HasDerivAt (fun s ↦ planarAngularMomentum o m (q s) (v s)) 0 t := by
  rw [show (fun s ↦ planarAngularMomentum o m (q s) (v s)) =
      fun s ↦ massInner m (o.rightAngleRotation ∘ q s) (v s) from
    funext fun s ↦ planarAngularMomentum_eq_massInner o m (q s) (v s)]
  let J : E →L[ℝ] E := o.rightAngleRotation.toLinearIsometry.toContinuousLinearMap
  have hdJq : HasDerivAt (fun s ↦ o.rightAngleRotation ∘ q s) (o.rightAngleRotation ∘ v t) t :=
    _root_.hasDerivAt_pi.mpr fun a ↦
      J.hasFDerivAt.comp_hasDerivAt t ((_root_.hasDerivAt_pi.mp hdq) a)
  refine (hasDerivAt_massInner m hdJq hdv).congr_deriv ?_
  rw [← planarAngularMomentum_eq_massInner, ← planarAngularMomentum_eq_massInner,
    planarAngularMomentum_self, zero_add, gravitationalGrad_def, neg_neg,
    planarAngularMomentum_smul_right, planarAngularMomentum_newtonianGrad, mul_zero]

/-- **Conservation of planar angular momentum** along any solution of $\ddot{q} = -\nabla_M V(q)$ on
an oriented two-dimensional real inner-product space over an open preconnected set
$I \subseteq \mathbb{R}$. -/
theorem planarAngularMomentum_congr_of_isGravitationalSolOn (o : Orientation ℝ E (Fin 2))
    {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalSolOn G m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    planarAngularMomentum o m (q t) (deriv q t) =
      planarAngularMomentum o m (q s) (deriv q s) := by
  have ⟨_, hsol⟩ := (isGravitationalSolOn_iff_isSecondOrderSolOn hI_open).mp hq
  have hd : ∀ τ ∈ I, HasDerivAt (fun u ↦ planarAngularMomentum o m (q u) (deriv q u)) 0 τ :=
    fun τ hτ ↦ hasDerivAt_planarAngularMomentum_gravitational o G m (hsol.hasDerivAt hτ)
      (hsol.hasDerivAt_deriv hτ)
  exact hI_open.is_const_of_deriv_eq_zero hI_conn
    (fun τ hτ ↦ (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hd τ hτ).deriv) ht hs

/-- **Zero linear momentum, zero planar angular momentum, and strictly negative energy** along any
dropped gravitational solution on an oriented two-dimensional real inner-product space for $G > 0$
and $N \ge 2$ strictly positive masses. -/
theorem dropped_gravitational_zero_planarMomenta_and_neg_energy (o : Orientation ℝ E (Fin 2))
    {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a)
    {q : ℝ → Fin N → E} {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) {t : ℝ} (ht : t ∈ I) :
    ∑ a, m a • deriv q t a = 0 ∧
      planarAngularMomentum o m (q t) (deriv q t) = 0 ∧
      totalGravitationalEnergy G m (q t) (deriv q t) < 0 := by
  have ⟨hlin, henergy⟩ :=
    dropped_gravitational_zero_linearMomentum_and_neg_energy hG hN hm hI_open hI_conn hq ht
  refine ⟨hlin, ?_, henergy⟩
  rw [planarAngularMomentum_congr_of_isGravitationalSolOn o hI_open hI_conn
    hq.isGravitationalSolOn ht hq.zero_mem, isBrakeAt_iff.mp hq.isBrakeAt_zero,
    planarAngularMomentum_zero_right]

end OrientedPlanarMomentum

section EuclideanPlanarMomentum

variable {N : ℕ}

/-- **Conservation of two-dimensional Euclidean cross-product angular momentum**
$\sum_a m_a (q_a \wedge \dot{q}_a)$ along any solution of $\ddot{q} = -\nabla_M V(q)$ in
`EuclideanSpace ℝ (Fin 2)` over an open preconnected set $I \subseteq \mathbb{R}$. -/
theorem euclideanAngularMomentum_congr_of_isGravitationalSolOn {G : ℝ} {m : Fin N → ℝ}
    {q : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalSolOn G m q I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    euclideanAngularMomentum m (q t) (deriv q t) =
      euclideanAngularMomentum m (q s) (deriv q s) := by
  rw [euclideanAngularMomentum_eq_planarAngularMomentum,
    euclideanAngularMomentum_eq_planarAngularMomentum]
  exact planarAngularMomentum_congr_of_isGravitationalSolOn _ hI_open hI_conn hq ht hs

/-- **Dropped-solution properties in $\mathbb{R}^2$**: for $G > 0$, $N \ge 2$ strictly positive
masses, and any dropped gravitational solution $q$ on an open preconnected set
$I \subseteq \mathbb{R}$ in `EuclideanSpace ℝ (Fin 2)`, every instant $t \in I$ satisfies
$\sum_a m_a \dot{q}_a(t) = 0$, $\sum_a m_a (q_a(t) \wedge \dot{q}_a(t)) = 0$, and
$K(\dot{q}(t)) + V(q(t)) < 0$. -/
theorem dropped_gravitational_zero_momenta_and_neg_energy {G : ℝ} (hG : 0 < G) (hN : 2 ≤ N)
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a)
    {q : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) {t : ℝ} (ht : t ∈ I) :
    ∑ a, m a • deriv q t a = 0 ∧
      euclideanAngularMomentum m (q t) (deriv q t) = 0 ∧
      totalGravitationalEnergy G m (q t) (deriv q t) < 0 := by
  rw [euclideanAngularMomentum_eq_planarAngularMomentum]
  exact dropped_gravitational_zero_planarMomenta_and_neg_energy _ hG hN hm hI_open hI_conn hq ht

end EuclideanPlanarMomentum

end EnergyAndAngularMomentumConservation

/-! ### Section 2 — Planar reduction of spatial dropped three-body solutions -/

section PlanarReduction

section SubspaceConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma finrank_span_singleton_le_one (u : E) : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
  by_cases hu : u = 0
  · subst hu
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact zero_le_one
  · rw [finrank_span_singleton hu]

private lemma exists_sup_span_singleton_finrank_succ [FiniteDimensional ℝ E] {S : Submodule ℝ E}
    (hS : Module.finrank ℝ S < Module.finrank ℝ E) :
    ∃ W : Submodule ℝ E, S ≤ W ∧ Module.finrank ℝ W = Module.finrank ℝ S + 1 := by
  have hlt_top : S < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ hS.ne ?_
    rw [htop, finrank_top]
  obtain ⟨v, _, hv_notMem⟩ := IsConcreteLE.exists_of_lt hlt_top
  have hv_ne : v ≠ 0 := fun h0 ↦ hv_notMem (h0 ▸ S.zero_mem)
  have hinf_bot : S ⊓ (ℝ ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxS, hxv⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    by_cases hr : r = 0
    · simp [hr]
    · exact False.elim (hv_notMem (by simpa [inv_smul_smul₀ hr] using S.smul_mem r⁻¹ hxS))
  refine ⟨S ⊔ (ℝ ∙ v), le_sup_left, ?_⟩
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ v)
  rw [hinf_bot, finrank_bot, add_zero, finrank_span_singleton hv_ne] at hadd
  exact hadd

private lemma exists_two_dim_submodule_containing_pair (hdim : 2 ≤ Module.finrank ℝ E)
    (u₁ u₂ : E) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧ Module.finrank ℝ W = 2 ∧ u₁ ∈ W ∧ u₂ ∈ W := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  set W₀ : Submodule ℝ E := (ℝ ∙ u₁) ⊔ (ℝ ∙ u₂)
  set W_inf : Submodule ℝ E := (ℝ ∙ u₁) ⊓ (ℝ ∙ u₂)
  have hu₁ : u₁ ∈ W₀ := Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₁)
  have hu₂ : u₂ ∈ W₀ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₂)
  have hW₀_le : Module.finrank ℝ W₀ ≤ 2 := by
    have hadd : Module.finrank ℝ W₀ + Module.finrank ℝ W_inf =
        Module.finrank ℝ (ℝ ∙ u₁) + Module.finrank ℝ (ℝ ∙ u₂) :=
      Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u₁) (ℝ ∙ u₂)
    have h1 := finrank_span_singleton_le_one u₁
    have h2 := finrank_span_singleton_le_one u₂
    omega
  rcases (by omega : Module.finrank ℝ W₀ = 2 ∨ Module.finrank ℝ W₀ = 1 ∨
      Module.finrank ℝ W₀ = 0) with h2 | h1 | h0
  · exact ⟨W₀, inferInstance, h2, hu₁, hu₂⟩
  · obtain ⟨W, hle, hfin⟩ := exists_sup_span_singleton_finrank_succ (S := W₀) (by omega)
    exact ⟨W, inferInstance, by omega, hle hu₁, hle hu₂⟩
  · obtain ⟨W₁, hle₁, hfin₁⟩ := exists_sup_span_singleton_finrank_succ (S := W₀) (by omega)
    obtain ⟨W₂, hle₂, hfin₂⟩ := exists_sup_span_singleton_finrank_succ (S := W₁) (by omega)
    exact ⟨W₂, inferInstance, by omega, hle₂ (hle₁ hu₁), hle₂ (hle₁ hu₂)⟩

private theorem coplanar_reduction_of_mem_two_dim_submodule {N : ℕ}
    {W : Submodule ℝ E} [FiniteDimensional ℝ W] (hW_dim : Module.finrank ℝ W = 2)
    {p₀ : E} {G : ℝ} {m : Fin N → ℝ} {q : ℝ → Fin N → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) (hpos₀ : ∀ a : Fin N, q 0 a - p₀ ∈ W) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E)
      (q₂D : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)),
      LinearMap.range ι.toLinearMap = W ∧
        IsGravitationalDroppedOn G m q₂D I ∧
        ∀ t ∈ I, ∀ a : Fin N, q t a = p₀ + ι (q₂D t a) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
  let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let π : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    b.repr.toLinearIsometry.toContinuousLinearMap.comp W.orthogonalProjectionOnto
  have hπ_ι : ∀ x : EuclideanSpace ℝ (Fin 2), π (ι x) = x := fun x ↦ by
    have hproj : W.orthogonalProjectionOnto (b.repr.symm x : E) = b.repr.symm x := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
      exact (b.repr.symm x).2
    simp [π, ι, hproj]
  have hι_π : ∀ {y : E}, y ∈ W → ι (π y) = y := fun {y} hy ↦ by
    simp only [ι, π, LinearIsometry.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_comp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype,
      Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.starProjection_eq_self_iff.mpr hy
  have hrange : LinearMap.range ι.toLinearMap = W := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (b.repr.symm x).2
    · intro hy
      exact ⟨π y, hι_π hy⟩
  have hmem : ∀ t ∈ I, ∀ a : Fin N, q t a - p₀ ∈ W :=
    mem_submodule_of_isNewtonianSolutionOn hI_open hI_conn hq.zero_mem
      hq.isGravitationalSolOn.isNewtonianSolutionOn hpos₀
      (fun a ↦ by rw [hq.deriv_zero a]; exact W.zero_mem)
  let q₂D : ℝ → Fin N → EuclideanSpace ℝ (Fin 2) := fun t a ↦ π (q t a - p₀)
  have hrec : ∀ t ∈ I, ∀ a : Fin N, q t a = p₀ + ι (q₂D t a) := fun t ht a ↦ by
    rw [show ι (q₂D t a) = q t a - p₀ from hι_π (hmem t ht a), add_sub_cancel]
  have hderiv1 : ∀ s ∈ I, ∀ a : Fin N,
      HasDerivAt (fun u ↦ q₂D u a) (π (deriv (fun u ↦ q u a) s)) s := fun s hs a ↦
    π.hasFDerivAt.comp_hasDerivAt s
      (((hq.isGravitationalSolOn.differentiableAt hs a).hasDerivAt).sub_const p₀)
  refine ⟨ι, q₂D, hrange, isGravitationalDroppedOn_iff.mpr ⟨?_, hq.zero_mem, fun a ↦ ?_⟩, hrec⟩
  · refine isGravitationalSolOn_iff.mpr fun t ht ↦ ?_
    have hqt_eq : q t = fun b ↦ (ι ∘ q₂D t) b + p₀ :=
      funext fun b ↦ by rw [Function.comp_apply, add_comm, ← hrec t ht b]
    have hcf : IsCollisionFree (q₂D t) := by
      have hcf_q := hq.isGravitationalSolOn.isCollisionFree ht
      rwa [hqt_eq, isCollisionFree_add_const_iff, isCollisionFree_comp_linearIsometry_iff] at hcf_q
    refine ⟨hcf, fun a ↦ ⟨(hderiv1 t ht a).differentiableAt, ?_⟩⟩
    have hev : (fun s ↦ deriv (fun u ↦ q₂D u a) s) =ᶠ[𝓝 t]
        fun s ↦ π (deriv (fun u ↦ q u a) s) := by
      filter_upwards [hI_open.mem_nhds ht] with s hs using (hderiv1 s hs a).deriv
    have hd2 := (π.hasFDerivAt.comp_hasDerivAt t
      (hq.isGravitationalSolOn.hasDerivAt_deriv ht a)).congr_of_eventuallyEq hev
    refine hd2.congr_deriv ?_
    have hgrad : gravitationalGrad G m (q t) a = ι (gravitationalGrad G m (q₂D t) a) := by
      have hfun : gravitationalGrad G m (q t) = ι ∘ gravitationalGrad G m (q₂D t) := by
        rw [hqt_eq, gravitationalGrad_add_const, gravitationalGrad_comp_linearIsometry]
      exact congr_fun hfun a
    rw [hgrad, ← map_neg ι, hπ_ι]
  · rw [(hderiv1 0 hq.zero_mem a).deriv, hq.deriv_zero a, map_zero]

/-- **Planar reduction of dropped three-body solutions in finite-dimensional inner-product
spaces**: in any finite-dimensional real inner-product space $E$ of dimension at least $2$
(`2 ≤ Module.finrank ℝ E`), every dropped three-body solution $q$ on an open preconnected set
$I \subseteq \mathbb{R}$ remains in a two-dimensional affine plane
`AffineSubspace.mk' (q 0 0) (LinearMap.range ι.toLinearMap)` containing the initial triangle
$q_0(0), q_1(0), q_2(0)$, and pulls back via a linear isometric embedding
$\iota : \mathbb{R}^2 \hookrightarrow E$ to a genuine planar dropped three-body solution
$q_{2\mathrm{D}}$ on $I$. -/
theorem dropped_threeBody_remains_coplanar_and_reduces_to_plane
    (hdim : 2 ≤ Module.finrank ℝ E) {G : ℝ} {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → E} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E)
      (q₂D : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      IsGravitationalDroppedOn G m q₂D I ∧
        (∀ t ∈ I, ∀ a : Fin 3, q t a = q 0 0 + ι (q₂D t a)) ∧
        ∀ t ∈ I, ∀ a : Fin 3,
          q t a ∈ AffineSubspace.mk' (q 0 0) (LinearMap.range ι.toLinearMap) := by
  obtain ⟨W, hW_fd, hW_dim, hu₁, hu₂⟩ :=
    exists_two_dim_submodule_containing_pair hdim (q 0 1 - q 0 0) (q 0 2 - q 0 0)
  have hpos₀ : ∀ a : Fin 3, q 0 a - q 0 0 ∈ W := fun a ↦ by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · simp
    · exact hu₁
    · exact hu₂
  obtain ⟨ι, q₂D, _, hq₂D, hrec⟩ :=
    coplanar_reduction_of_mem_two_dim_submodule hW_dim hI_open hI_conn hq hpos₀
  refine ⟨ι, q₂D, hq₂D, hrec, fun t ht a ↦ ?_⟩
  rw [AffineSubspace.mem_mk', vsub_eq_sub, hrec t ht a, add_sub_cancel_left]
  exact LinearMap.mem_range_self ι.toLinearMap (q₂D t a)

/-- **Barycentric planar reduction of dropped three-body solutions**: in any finite-dimensional
real inner-product space $E$ of dimension at least $2$ (`2 ≤ Module.finrank ℝ E`), when
`totalMass m ≠ 0`, every dropped three-body solution $q$ on an open preconnected set
$I \subseteq \mathbb{R}$ remains in a two-dimensional affine plane through its constant barycenter
$c(m, q(0))$ and pulls back via $\iota : \mathbb{R}^2 \hookrightarrow E$ to a centered planar
dropped three-body solution $q_{2\mathrm{D}}$ satisfying $\sum_a m_a q_{2\mathrm{D}}(t)_a = 0$ on
$I$. -/
theorem dropped_threeBody_barycentric_coplanar_reduction
    (hdim : 2 ≤ Module.finrank ℝ E) {G : ℝ} {m : Fin 3 → ℝ} (hm : totalMass m ≠ 0)
    {q : ℝ → Fin 3 → E} {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E)
      (q₂D : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      IsGravitationalDroppedOn G m q₂D I ∧
        (∀ t ∈ I, ∑ a : Fin 3, m a • q₂D t a = 0) ∧
        ∀ t ∈ I, ∀ a : Fin 3, q t a = barycenter m (q 0) + ι (q₂D t a) := by
  obtain ⟨W, hW_fd, hW_dim, hu₁, hu₂⟩ :=
    exists_two_dim_submodule_containing_pair hdim (q 0 1 - q 0 0) (q 0 2 - q 0 0)
  have h0_mem : q 0 0 - barycenter m (q 0) ∈ W := by
    have htot := totalMass_smul_sub_barycenter hm (q 0) 0
    rw [Fin.sum_univ_three, sub_self, smul_zero, zero_add,
      show q 0 0 - q 0 1 = -(q 0 1 - q 0 0) by abel,
      show q 0 0 - q 0 2 = -(q 0 2 - q 0 0) by abel, smul_neg, smul_neg] at htot
    have hmem_smul : totalMass m • (q 0 0 - barycenter m (q 0)) ∈ W := by
      rw [htot]
      exact W.add_mem (W.neg_mem (W.smul_mem (m 1) hu₁)) (W.neg_mem (W.smul_mem (m 2) hu₂))
    simpa [inv_smul_smul₀ hm] using W.smul_mem (totalMass m)⁻¹ hmem_smul
  have hpos₀ : ∀ a : Fin 3, q 0 a - barycenter m (q 0) ∈ W := fun a ↦ by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact h0_mem
    · rw [show q 0 1 - barycenter m (q 0) = (q 0 1 - q 0 0) + (q 0 0 - barycenter m (q 0)) by abel]
      exact W.add_mem hu₁ h0_mem
    · rw [show q 0 2 - barycenter m (q 0) = (q 0 2 - q 0 0) + (q 0 0 - barycenter m (q 0)) by abel]
      exact W.add_mem hu₂ h0_mem
  obtain ⟨ι, q₂D, _, hq₂D, hrec⟩ :=
    coplanar_reduction_of_mem_two_dim_submodule hW_dim hI_open hI_conn hq hpos₀
  refine ⟨ι, q₂D, hq₂D, fun t ht ↦ ?_, hrec⟩
  apply ι.injective
  rw [map_zero, map_sum]
  have hbar_t : barycenter m (q 0) = barycenter m (q t) :=
    (barycenter_congr_of_isGravitationalDroppedOn hI_open hI_conn hq ht).symm
  have hterm : ∀ a : Fin 3, ι (m a • q₂D t a) = m a • (q t a - barycenter m (q t)) := fun a ↦ by
    rw [map_smul, ← hbar_t, show ι (q₂D t a) = q t a - barycenter m (q 0) by
      rw [hrec t ht a]; abel]
  simp_rw [hterm]
  exact sum_smul_sub_barycenter hm (q t)

end SubspaceConstruction

/-- **Spatial dropped three-body coplanarity and planar reduction theorem**: for every dropped
three-body solution $q : \mathbb{R} \to \mathrm{Fin}\, 3 \to \mathrm{EuclideanSpace}\, \mathbb{R}\,
(\mathrm{Fin}\, 3)$ in three-dimensional Euclidean space on an open preconnected interval
$I \subseteq \mathbb{R}$, there exist a linear isometric embedding
$\iota : \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, 2) \to_{\ell i}
\mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, 3)$ and a planar trajectory
$q_{2\mathrm{D}} : \mathbb{R} \to \mathrm{Fin}\, 3 \to \mathrm{EuclideanSpace}\, \mathbb{R}\,
(\mathrm{Fin}\, 2)$ such that $q_{2\mathrm{D}}$ solves the planar dropped three-body problem on $I$
and all three bodies remain in the two-dimensional affine plane
`AffineSubspace.mk' (q 0 0) (LinearMap.range ι.toLinearMap)` containing the initial triangle
$q_0(0), q_1(0), q_2(0)$ for all $t \in I$. -/
theorem spatial_dropped_threeBody_remains_coplanar_and_reduces_to_plane
    {G : ℝ} {m : Fin 3 → ℝ} {q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hq : IsGravitationalDroppedOn G m q I) :
    ∃ (ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (q₂D : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      IsGravitationalDroppedOn G m q₂D I ∧
        (∀ t ∈ I, ∀ a : Fin 3, q t a = q 0 0 + ι (q₂D t a)) ∧
        ∀ t ∈ I, ∀ a : Fin 3,
          q t a ∈ AffineSubspace.mk' (q 0 0) (LinearMap.range ι.toLinearMap) :=
  dropped_threeBody_remains_coplanar_and_reduces_to_plane
    (by rw [finrank_euclideanSpace_fin]; norm_num) hI_open hI_conn hq

end PlanarReduction

end Papers.arxiv_2207_02582
