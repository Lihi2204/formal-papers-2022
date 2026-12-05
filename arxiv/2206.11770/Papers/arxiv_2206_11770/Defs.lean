module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "Asymptotic flocking for
   the Cucker-Smale model with time variable time delays", arXiv:2206.11770,
   https://arxiv.org/abs/2206.11770, DOI: https://doi.org/10.1007/s10440-023-00625-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Delayed Cucker–Smale Flocking Model: Core Definitions and Functional APIs

This module formalizes the dynamical system, asymptotic flocking predicate, and auxiliary Lyapunov
and delay-window functionals for the $N$-particle Cucker–Smale flocking system in $\mathbb{R}^d$
with time-varying delay $\tau(t) \in [0, \bar{\tau}]$, studied in Elisa Continelli, *Asymptotic
flocking for the Cucker-Smale model with time variable time delays* (`arXiv:2206.11770`).

Positions and velocities of $N$ particles in $\mathbb{R}^d$ are modeled on the canonical Euclidean
space `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Influence supremum norm**: `influenceSupNorm`, `influenceSupNorm_def`,
  `bddAbove_range_abs_of_forall_le`, `abs_le_influenceSupNorm`, `le_influenceSupNorm`,
  `influenceSupNorm_nonneg`, `influenceSupNorm_pos`,
  `influenceSupNorm_le_of_forall_abs_le`.
* **Interaction weights**: `cuckerSmaleWeight`, `cuckerSmaleWeight_def`,
  `cuckerSmaleWeight_pos`, `cuckerSmaleWeight_nonneg`, `cuckerSmaleWeight_le`,
  `le_cuckerSmaleWeight_of_le`, `sum_erase_cuckerSmaleWeight_le`.
* **Delayed Cucker–Smale solutions**: `IsDelayedCuckerSmaleSol`,
  `isDelayedCuckerSmaleSol_def`, `isDelayedCuckerSmaleSol_iff`, and projection/calculus
  lemmas (`continuousOn_pos`, `continuousOn_vel`, `eqOn_init_pos`, `eqOn_init_vel`,
  `continuousOn_init_pos`, `continuousOn_init_vel`, `hasDerivAt_pos`, `hasDerivAt_vel`,
  `hasDerivAt_inner_vel`).
* **Spatial and velocity diameters and asymptotic flocking**: `spaceDiameter`,
  `velocityDiameter`, `ExhibitsAsymptoticFlocking`, `exhibitsAsymptoticFlocking_def`,
  `exhibitsAsymptoticFlocking_iff`, `bddAbove_and_sSup_spaceDiameter_le_iff`.
* **Delay-window extrema, stepwise velocity diameters, initial bounds, and damping functionals**:
  `dirVelWindowMin`, `dirVelWindowMax`, `velStepDiameter`, `initVelRadius`,
  `initPosBound`, `dirVelDiff`, `psiRunningMin`, `runningSpaceDiamMax`,
  `psiSub`, `flockingPhi`, together with their monotonicity, continuity, and bound APIs.

## Source correspondence

* `main.tex`, Section 1:
  * `\label{csp}`, `\label{incond}`: `IsDelayedCuckerSmaleSol`.
  * `\label{weight}`: `cuckerSmaleWeight`, `influenceSupNorm`.
  * `\label{unflock}`: `spaceDiameter`, `velocityDiameter`,
    `ExhibitsAsymptoticFlocking`.
* `main.tex`, Section 2:
  * `\label{inpro}`: `dirVelWindowMin`, `dirVelWindowMax`.
  * `\label{notation}`: `velStepDiameter`.
  * `\label{bounvel}`, `\label{dist}`: `initVelRadius`, `initPosBound`.
  * `\label{dvij}`: `dirVelDiff`.
  * `\label{lowerbound}`: `psiRunningMin`, `runningSpaceDiamMax`, `psiSub`,
    `flockingPhi`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2206_11770

/-! ### 1. Influence Supremum Norm -/

section InfluenceSupNorm

/-- Uniform supremum norm $K := \|\psi\|_\infty = \sup_{r \in \mathbb{R}} |\psi(r)|$ of $\psi$. -/
noncomputable def influenceSupNorm (ψ : ℝ → ℝ) : ℝ := sSup (Set.range fun r ↦ |ψ r|)

/-- Definitional expansion of `influenceSupNorm`. -/
theorem influenceSupNorm_def (ψ : ℝ → ℝ) :
    influenceSupNorm ψ = sSup (Set.range fun r ↦ |ψ r|) := rfl

/-- A uniform bound $|\psi(r)| \le M$ implies `BddAbove` for the range of $r \mapsto |\psi(r)|$. -/
theorem bddAbove_range_abs_of_forall_le {ψ : ℝ → ℝ} {M : ℝ} (h : ∀ r, |ψ r| ≤ M) :
    BddAbove (Set.range fun r ↦ |ψ r|) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact h r

/-- Pointwise bound $|\psi(r)| \le \|\psi\|_\infty$ for a bounded influence function $\psi$. -/
theorem abs_le_influenceSupNorm {ψ : ℝ → ℝ} (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (r : ℝ) : |ψ r| ≤ influenceSupNorm ψ :=
  le_csSup hψ_bdd ⟨r, rfl⟩

/-- Pointwise bound $\psi(r) \le \|\psi\|_\infty$ for a bounded influence function $\psi$. -/
theorem le_influenceSupNorm {ψ : ℝ → ℝ} (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|)) (r : ℝ) :
    ψ r ≤ influenceSupNorm ψ :=
  (le_abs_self (ψ r)).trans (abs_le_influenceSupNorm hψ_bdd r)

/-- Nonnegativity $0 \le \|\psi\|_\infty$ for a bounded influence function $\psi$. -/
theorem influenceSupNorm_nonneg {ψ : ℝ → ℝ} (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|)) :
    0 ≤ influenceSupNorm ψ :=
  (abs_nonneg (ψ 0)).trans (abs_le_influenceSupNorm hψ_bdd 0)

/-- Strict positivity $0 < \|\psi\|_\infty$ for a bounded positive influence function $\psi$. -/
theorem influenceSupNorm_pos {ψ : ℝ → ℝ} (hψ_pos : ∀ r, 0 < ψ r)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|)) : 0 < influenceSupNorm ψ :=
  (hψ_pos 0).trans_le (le_influenceSupNorm hψ_bdd 0)

/-- Least-upper-bound property $\|\psi\|_\infty \le M$ when $|\psi(r)| \le M$ everywhere. -/
theorem influenceSupNorm_le_of_forall_abs_le {ψ : ℝ → ℝ} {M : ℝ} (h : ∀ r, |ψ r| ≤ M) :
    influenceSupNorm ψ ≤ M := by
  rw [influenceSupNorm_def]
  refine csSup_le ⟨|ψ 0|, 0, rfl⟩ ?_
  rintro _ ⟨r, rfl⟩
  exact h r

end InfluenceSupNorm

/-! ### 2. Interaction Weights -/

section CuckerSmaleWeight

/-- Delayed Cucker–Smale weight $a_{ij}(t) = (N - 1)^{-1} \psi(\|x_i(t) - x_j(t - \tau(t))\|)$. -/
noncomputable def cuckerSmaleWeight {N d : ℕ} (ψ τ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j (t - τ t)‖

/-- Definitional expansion of `cuckerSmaleWeight`. -/
theorem cuckerSmaleWeight_def {N d : ℕ} (ψ τ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    cuckerSmaleWeight ψ τ x i j t = ((N : ℝ) - 1)⁻¹ * ψ ‖x i t - x j (t - τ t)‖ := rfl

private lemma sub_one_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have hcast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Strict positivity of $a_{ij}(t)$ when $2 \le N$ and $\psi$ is strictly positive. -/
theorem cuckerSmaleWeight_pos {N d : ℕ} {ψ : ℝ → ℝ} (hN : 2 ≤ N) (hψ_pos : ∀ r, 0 < ψ r)
    (τ : ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    0 < cuckerSmaleWeight ψ τ x i j t :=
  mul_pos (inv_pos.mpr (sub_one_pos_of_two_le hN)) (hψ_pos _)

/-- Nonnegativity of $a_{ij}(t)$ when $2 \le N$ and $\psi$ is nonnegative. -/
theorem cuckerSmaleWeight_nonneg {N d : ℕ} {ψ : ℝ → ℝ} (hN : 2 ≤ N) (hψ_nonneg : ∀ r, 0 ≤ ψ r)
    (τ : ℝ → ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    0 ≤ cuckerSmaleWeight ψ τ x i j t :=
  mul_nonneg (inv_nonneg.mpr (sub_one_pos_of_two_le hN).le) (hψ_nonneg _)

/-- Upper bound $a_{ij}(t) \le (N - 1)^{-1} \|\psi\|_\infty$ when $2 \le N$ and $\psi$ is
bounded. -/
theorem cuckerSmaleWeight_le {N d : ℕ} {ψ : ℝ → ℝ} (hN : 2 ≤ N)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|)) (τ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N) (t : ℝ) :
    cuckerSmaleWeight ψ τ x i j t ≤ ((N : ℝ) - 1)⁻¹ * influenceSupNorm ψ :=
  mul_le_mul_of_nonneg_left (le_influenceSupNorm hψ_bdd _)
    (inv_nonneg.mpr (sub_one_pos_of_two_le hN).le)

/-- Lower bound $(N - 1)^{-1} c \le a_{ij}(t)$ from $c \le \psi(\|x_i(t) - x_j(t - \tau(t))\|)$
when $2 \le N$. -/
theorem le_cuckerSmaleWeight_of_le {N d : ℕ} {ψ τ : ℝ → ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {i j : Fin N} {t c : ℝ} (hN : 2 ≤ N)
    (hc : c ≤ ψ ‖x i t - x j (t - τ t)‖) :
    ((N : ℝ) - 1)⁻¹ * c ≤ cuckerSmaleWeight ψ τ x i j t :=
  mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr (sub_one_pos_of_two_le hN).le)

/-- Sum bound $\sum_{j \ne i} a_{ij}(t) \le \|\psi\|_\infty$ when $2 \le N$ and $\psi$ is
bounded. -/
theorem sum_erase_cuckerSmaleWeight_le {N d : ℕ} {ψ : ℝ → ℝ} (hN : 2 ≤ N)
    (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|)) (τ : ℝ → ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i : Fin N) (t : ℝ) :
    ∑ j ∈ Finset.univ.erase i, cuckerSmaleWeight ψ τ x i j t ≤ influenceSupNorm ψ := by
  calc
    ∑ j ∈ Finset.univ.erase i, cuckerSmaleWeight ψ τ x i j t
        ≤ ∑ _j ∈ Finset.univ.erase i, ((N : ℝ) - 1)⁻¹ * influenceSupNorm ψ :=
      Finset.sum_le_sum fun j _ ↦ cuckerSmaleWeight_le hN hψ_bdd τ x i j t
    _ = ((Finset.univ.erase i).card : ℝ) * (((N : ℝ) - 1)⁻¹ * influenceSupNorm ψ) := by simp
    _ = influenceSupNorm ψ := by
      have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcard, ← mul_assoc, mul_inv_cancel₀ (sub_one_pos_of_two_le hN).ne', one_mul]

end CuckerSmaleWeight

/-! ### 3. Delayed Cucker–Smale Solution Predicate -/

section SolutionPredicate

/-- Classical global solution on $[-\bar{\tau}, \infty)$ to the delayed Cucker–Smale system with
influence function $\psi$, delay bound $\bar{\tau}$, delay $\tau$, and initial data $(x_0, v_0)$. -/
def IsDelayedCuckerSmaleSol {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ) (τ : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) ∧
  (∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τBar))) ∧
  (∀ i : Fin N, Set.EqOn (x i) (x₀ i) (Set.Icc (-τBar) 0)) ∧
  (∀ i : Fin N, Set.EqOn (v i) (v₀ i) (Set.Icc (-τBar) 0)) ∧
  (∀ i : Fin N, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
  (∀ i : Fin N, ∀ t > 0,
    HasDerivAt (v i)
      (∑ j ∈ Finset.univ.erase i,
        cuckerSmaleWeight ψ τ x i j t • (v j (t - τ t) - v i t)) t)

/-- Definitional expansion of `IsDelayedCuckerSmaleSol`. -/
theorem isDelayedCuckerSmaleSol_def {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ) (τ : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v =
      ((∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) ∧
      (∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τBar))) ∧
      (∀ i : Fin N, Set.EqOn (x i) (x₀ i) (Set.Icc (-τBar) 0)) ∧
      (∀ i : Fin N, Set.EqOn (v i) (v₀ i) (Set.Icc (-τBar) 0)) ∧
      (∀ i : Fin N, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
      (∀ i : Fin N, ∀ t > 0,
        HasDerivAt (v i)
          (∑ j ∈ Finset.univ.erase i,
            cuckerSmaleWeight ψ τ x i j t • (v j (t - τ t) - v i t)) t)) := rfl

/-- Characterization of `IsDelayedCuckerSmaleSol`. -/
@[simp, grind =]
theorem isDelayedCuckerSmaleSol_iff {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ) (τ : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v ↔
      (∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) ∧
      (∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τBar))) ∧
      (∀ i : Fin N, Set.EqOn (x i) (x₀ i) (Set.Icc (-τBar) 0)) ∧
      (∀ i : Fin N, Set.EqOn (v i) (v₀ i) (Set.Icc (-τBar) 0)) ∧
      (∀ i : Fin N, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
      (∀ i : Fin N, ∀ t > 0,
        HasDerivAt (v i)
          (∑ j ∈ Finset.univ.erase i,
            cuckerSmaleWeight ψ τ x i j t • (v j (t - τ t) - v i t)) t) := Iff.rfl

/-- Continuity of the $i$-th position trajectory on $[-\bar{\tau}, \infty)$. -/
theorem IsDelayedCuckerSmaleSol.continuousOn_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) :
    ContinuousOn (x i) (Set.Ici (-τBar)) := hsol.1 i

/-- Continuity of the $i$-th velocity trajectory on $[-\bar{\tau}, \infty)$. -/
theorem IsDelayedCuckerSmaleSol.continuousOn_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) :
    ContinuousOn (v i) (Set.Ici (-τBar)) := hsol.2.1 i

/-- Agreement of the $i$-th position trajectory with $x_0$ on $[-\bar{\tau}, 0]$. -/
theorem IsDelayedCuckerSmaleSol.eqOn_init_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) :
    Set.EqOn (x i) (x₀ i) (Set.Icc (-τBar) 0) := hsol.2.2.1 i

/-- Agreement of the $i$-th velocity trajectory with $v_0$ on $[-\bar{\tau}, 0]$. -/
theorem IsDelayedCuckerSmaleSol.eqOn_init_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) :
    Set.EqOn (v i) (v₀ i) (Set.Icc (-τBar) 0) := hsol.2.2.2.1 i

/-- Continuity of the $i$-th initial position history $x_0$ on $[-\bar{\tau}, 0]$. -/
theorem IsDelayedCuckerSmaleSol.continuousOn_init_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) :
    ContinuousOn (x₀ i) (Set.Icc (-τBar) 0) :=
  ((hsol.continuousOn_pos i).mono Set.Icc_subset_Ici_self).congr (hsol.eqOn_init_pos i).symm

/-- Continuity of the $i$-th initial velocity history $v_0$ on $[-\bar{\tau}, 0]$. -/
theorem IsDelayedCuckerSmaleSol.continuousOn_init_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) :
    ContinuousOn (v₀ i) (Set.Icc (-τBar) 0) :=
  ((hsol.continuousOn_vel i).mono Set.Icc_subset_Ici_self).congr (hsol.eqOn_init_vel i).symm

/-- Time derivative $\frac{d}{dt} x_i(t) = v_i(t)$ for $t > 0$. -/
theorem IsDelayedCuckerSmaleSol.hasDerivAt_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (x i) (v i t) t := hsol.2.2.2.2.1 i t ht

/-- Time derivative $\frac{d}{dt} v_i(t) = \sum_{j \ne i} a_{ij}(t) (v_j(t - \tau(t)) - v_i(t))$
for $t > 0$. -/
theorem IsDelayedCuckerSmaleSol.hasDerivAt_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (v i)
      (∑ j ∈ Finset.univ.erase i,
        cuckerSmaleWeight ψ τ x i j t • (v j (t - τ t) - v i t)) t := hsol.2.2.2.2.2 i t ht

/-- Time derivative of $s \mapsto \langle v_i(s), w \rangle$ for $t > 0$. -/
theorem IsDelayedCuckerSmaleSol.hasDerivAt_inner_vel {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} {τ : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ inner ℝ (v i s) w)
      (∑ j ∈ Finset.univ.erase i,
        cuckerSmaleWeight ψ τ x i j t * (inner ℝ (v j (t - τ t)) w - inner ℝ (v i t) w)) t := by
  have hd := (hsol.hasDerivAt_vel i ht).inner ℝ (hasDerivAt_const t w)
  simpa only [inner_zero_right, zero_add, sum_inner, real_inner_smul_left, inner_sub_left] using hd

end SolutionPredicate

/-! ### 4. Spatial and Velocity Diameters and Asymptotic Flocking -/

section DiametersAndFlocking

/-- Spatial configuration diameter $d_X(t) := \max_{i, j} \|x_i(t) - x_j(t)\|$ at time $t$. -/
noncomputable def spaceDiameter {N d : ℕ}
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sSup (Set.range fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖)

/-- Velocity configuration diameter $d_V(t) := \max_{i, j} \|v_i(t) - v_j(t)\|$ at time $t$. -/
noncomputable def velocityDiameter {N d : ℕ}
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sSup (Set.range fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖)

/-- Definitional expansion of `spaceDiameter`. -/
theorem spaceDiameter_def {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    spaceDiameter x t = sSup (Set.range fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖) := rfl

/-- Definitional expansion of `velocityDiameter`. -/
theorem velocityDiameter_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    velocityDiameter v t = sSup (Set.range fun p : Fin N × Fin N ↦ ‖v p.1 t - v p.2 t‖) := rfl

/-- Nonnegativity $0 \le d_X(t)$ of the spatial diameter. -/
theorem spaceDiameter_nonneg {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ spaceDiameter x t := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, rfl⟩
  exact norm_nonneg _

/-- Nonnegativity $0 \le d_V(t)$ of the velocity diameter. -/
theorem velocityDiameter_nonneg {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ velocityDiameter v t := spaceDiameter_nonneg v t

/-- Pairwise spatial distance bound $\|x_i(t) - x_j(t)\| \le d_X(t)$. -/
theorem norm_sub_le_spaceDiameter {N d : ℕ} (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) (t : ℝ) : ‖x i t - x j t‖ ≤ spaceDiameter x t :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩

/-- Pairwise velocity difference bound $\|v_i(t) - v_j(t)\| \le d_V(t)$. -/
theorem norm_sub_le_velocityDiameter {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) (t : ℝ) : ‖v i t - v j t‖ ≤ velocityDiameter v t :=
  norm_sub_le_spaceDiameter v i j t

/-- Upper-bound characterization of $d_X(t) \le C$ when $1 \le N$. -/
theorem spaceDiameter_le_iff {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t C : ℝ) :
    spaceDiameter x t ≤ C ↔ ∀ i j : Fin N, ‖x i t - x j t‖ ≤ C := by
  have hne : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  rw [spaceDiameter_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  exact ⟨fun h i j ↦ h _ ⟨(i, j), rfl⟩, by rintro h _ ⟨⟨i, j⟩, rfl⟩; exact h i j⟩

/-- Upper-bound characterization of $d_V(t) \le C$ when $1 \le N$. -/
theorem velocityDiameter_le_iff {N d : ℕ} (hN : 1 ≤ N)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t C : ℝ) :
    velocityDiameter v t ≤ C ↔ ∀ i j : Fin N, ‖v i t - v j t‖ ≤ C :=
  spaceDiameter_le_iff hN v t C

/-- Attainment of $d_X(t)$ by a pair of particles when $1 \le N$. -/
theorem exists_eq_spaceDiameter {N d : ℕ} (hN : 1 ≤ N)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∃ i j : Fin N, ‖x i t - x j t‖ = spaceDiameter x t := by
  have hne : Nonempty (Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩)⟩
  obtain ⟨⟨i, j⟩, heq⟩ :=
    (Set.finite_range (fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖)).isCompact.sSup_mem
      (Set.range_nonempty _)
  exact ⟨i, j, heq⟩

/-- Attainment of $d_V(t)$ by a pair of particles when $1 \le N$. -/
theorem exists_eq_velocityDiameter {N d : ℕ} (hN : 1 ≤ N)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∃ i j : Fin N, ‖v i t - v j t‖ = velocityDiameter v t :=
  exists_eq_spaceDiameter hN v t

/-- Continuity of $t \mapsto d_X(t)$ on any set $s$ where every $x_i$ is continuous. -/
theorem continuousOn_spaceDiameter {N d : ℕ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hx : ∀ i : Fin N, ContinuousOn (x i) s) :
    ContinuousOn (spaceDiameter x) s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : spaceDiameter x = fun _ ↦ 0 := by
      ext t
      rw [spaceDiameter_def, Set.range_eq_empty _, Real.sSup_empty]
    rw [hzero]
    exact continuousOn_const
  · have huniv : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    have heq : spaceDiameter x =
        Finset.univ.sup' huniv (fun p : Fin N × Fin N ↦ fun t ↦ ‖x p.1 t - x p.2 t‖) := by
      ext t
      rw [Finset.sup'_apply]
      refine le_antisymm ((spaceDiameter_le_iff hN x t _).mpr fun i j ↦
        Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x p.1 t - x p.2 t‖) (Finset.mem_univ (i, j)))
        (Finset.sup'_le huniv _ fun p _ ↦ norm_sub_le_spaceDiameter x p.1 p.2 t)
    rw [heq]
    exact ContinuousOn.finset_sup' huniv fun p _ ↦ ((hx p.1).sub (hx p.2)).norm

/-- Continuity of $t \mapsto d_V(t)$ on any set $s$ where every $v_i$ is continuous. -/
theorem continuousOn_velocityDiameter {N d : ℕ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    {s : Set ℝ} (hv : ∀ i : Fin N, ContinuousOn (v i) s) :
    ContinuousOn (velocityDiameter v) s := continuousOn_spaceDiameter hv

/-- Asymptotic flocking predicate: uniform spatial diameter boundedness on $[-\bar{\tau}, \infty)$
by some $d^* > 0$, together with $\lim_{t \to \infty} d_V(t) = 0$. -/
def ExhibitsAsymptoticFlocking {N d : ℕ} (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ dStar > 0, ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar) ∧
    Filter.Tendsto (velocityDiameter v) Filter.atTop (nhds 0)

/-- Definitional expansion of `ExhibitsAsymptoticFlocking`. -/
theorem exhibitsAsymptoticFlocking_def {N d : ℕ} (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ExhibitsAsymptoticFlocking τBar x v =
      ((∃ dStar > 0, ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar) ∧
        Filter.Tendsto (velocityDiameter v) Filter.atTop (nhds 0)) := rfl

/-- Characterization of `ExhibitsAsymptoticFlocking`. -/
@[simp, grind =]
theorem exhibitsAsymptoticFlocking_iff {N d : ℕ} (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ExhibitsAsymptoticFlocking τBar x v ↔
      (∃ dStar > 0, ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar) ∧
        Filter.Tendsto (velocityDiameter v) Filter.atTop (nhds 0) := Iff.rfl

/-- Uniform spatial diameter bound extracted from `ExhibitsAsymptoticFlocking`. -/
theorem ExhibitsAsymptoticFlocking.exists_spaceDiameter_le {N d : ℕ} {τBar : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (h : ExhibitsAsymptoticFlocking τBar x v) :
    ∃ dStar > 0, ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar := h.1

/-- Asymptotic velocity alignment extracted from `ExhibitsAsymptoticFlocking`. -/
theorem ExhibitsAsymptoticFlocking.tendsto_velocityDiameter {N d : ℕ} {τBar : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (h : ExhibitsAsymptoticFlocking τBar x v) :
    Filter.Tendsto (velocityDiameter v) Filter.atTop (nhds 0) := h.2

/-- Equivalence between boundedness and supremum bound of `spaceDiameter x` on
$[-\bar{\tau}, \infty)$ and the pointwise bound $\forall t \ge -\bar{\tau},\, d_X(t) \le d^*$. -/
theorem bddAbove_and_sSup_spaceDiameter_le_iff {N d : ℕ} (τBar : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (dStar : ℝ) :
    (BddAbove (spaceDiameter x '' Set.Ici (-τBar)) ∧
      sSup (spaceDiameter x '' Set.Ici (-τBar)) ≤ dStar) ↔
      ∀ t ≥ -τBar, spaceDiameter x t ≤ dStar := by
  refine ⟨fun ⟨hbdd, hsup⟩ t ht ↦ (le_csSup hbdd ⟨t, ht, rfl⟩).trans hsup, fun h ↦ ?_⟩
  refine ⟨⟨dStar, ?_⟩, csSup_le ⟨spaceDiameter x (-τBar), -τBar, le_rfl, rfl⟩ ?_⟩ <;>
    (rintro _ ⟨t, ht, rfl⟩; exact h t ht)

end DiametersAndFlocking

/-! ### 5. Section 2 Auxiliary Functionals and APIs -/

section WindowExtrema

/-- Minimum directional velocity $\min_{j, s \in [T - \bar{\tau}, T]} \langle v_j(s), w \rangle$. -/
noncomputable def dirVelWindowMin {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  sInf ((fun p : Fin N × ℝ ↦ inner ℝ (v p.1 p.2) w) '' (Set.univ ×ˢ Set.Icc (T - τBar) T))

/-- Maximum directional velocity $\max_{j, s \in [T - \bar{\tau}, T]} \langle v_j(s), w \rangle$. -/
noncomputable def dirVelWindowMax {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (T : ℝ) : ℝ :=
  sSup ((fun p : Fin N × ℝ ↦ inner ℝ (v p.1 p.2) w) '' (Set.univ ×ˢ Set.Icc (T - τBar) T))

/-- Definitional expansion of `dirVelWindowMin`. -/
theorem dirVelWindowMin_def {N d : ℕ} (τBar : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    dirVelWindowMin τBar v w T =
      sInf ((fun p : Fin N × ℝ ↦ inner ℝ (v p.1 p.2) w) ''
        (Set.univ ×ˢ Set.Icc (T - τBar) T)) := rfl

/-- Definitional expansion of `dirVelWindowMax`. -/
theorem dirVelWindowMax_def {N d : ℕ} (τBar : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    dirVelWindowMax τBar v w T =
      sSup ((fun p : Fin N × ℝ ↦ inner ℝ (v p.1 p.2) w) ''
        (Set.univ ×ˢ Set.Icc (T - τBar) T)) := rfl

private lemma isCompact_image_dirVelWindow {N d : ℕ} {τBar T : ℝ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (T - τBar) T))
    (w : EuclideanSpace ℝ (Fin d)) :
    IsCompact ((fun p : Fin N × ℝ ↦ inner ℝ (v p.1 p.2) w) ''
      (Set.univ ×ˢ Set.Icc (T - τBar) T)) := by
  have heq : ((fun p : Fin N × ℝ ↦ inner ℝ (v p.1 p.2) w) ''
      (Set.univ ×ˢ Set.Icc (T - τBar) T)) =
      ⋃ j : Fin N, (fun s : ℝ ↦ inner ℝ (v j s) w) '' Set.Icc (T - τBar) T := by
    ext y
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion, Prod.exists]
  rw [heq]
  exact isCompact_iUnion fun j ↦
    isCompact_Icc.image_of_continuousOn ((hv j).inner continuousOn_const)

/-- Bound $\mathrm{dirVelWindowMin} \le \langle v_i(s), w \rangle$ on $[T - \bar{\tau}, T]$. -/
theorem dirVelWindowMin_le {N d : ℕ} {τBar T s : ℝ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (T - τBar) T)) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (hs : s ∈ Set.Icc (T - τBar) T) :
    dirVelWindowMin τBar v w T ≤ inner ℝ (v i s) w :=
  csInf_le (isCompact_image_dirVelWindow hv w).bddBelow ⟨(i, s), ⟨trivial, hs⟩, rfl⟩

/-- Bound $\langle v_i(s), w \rangle \le \mathrm{dirVelWindowMax}$ on $[T - \bar{\tau}, T]$. -/
theorem le_dirVelWindowMax {N d : ℕ} {τBar T s : ℝ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (T - τBar) T)) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (hs : s ∈ Set.Icc (T - τBar) T) :
    inner ℝ (v i s) w ≤ dirVelWindowMax τBar v w T :=
  le_csSup (isCompact_image_dirVelWindow hv w).bddAbove ⟨(i, s), ⟨trivial, hs⟩, rfl⟩

/-- Greatest lower bound for `dirVelWindowMin` when $1 \le N$ and $0 \le \bar{\tau}$. -/
theorem le_dirVelWindowMin {N d : ℕ} {τBar T c : ℝ} (hN : 1 ≤ N) (hτBar : 0 ≤ τBar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (h : ∀ j : Fin N, ∀ s ∈ Set.Icc (T - τBar) T, c ≤ inner ℝ (v j s) w) :
    c ≤ dirVelWindowMin τBar v w T := by
  refine le_csInf ⟨inner ℝ (v ⟨0, hN⟩ T) w, (⟨0, hN⟩, T), ⟨trivial, by linarith, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨⟨j, s⟩, ⟨_, hs⟩, rfl⟩
  exact h j s hs

/-- Least-upper-bound property for `dirVelWindowMax` when $1 \le N$ and $0 \le \bar{\tau}$. -/
theorem dirVelWindowMax_le {N d : ℕ} {τBar T c : ℝ} (hN : 1 ≤ N) (hτBar : 0 ≤ τBar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (h : ∀ j : Fin N, ∀ s ∈ Set.Icc (T - τBar) T, inner ℝ (v j s) w ≤ c) :
    dirVelWindowMax τBar v w T ≤ c := by
  refine csSup_le ⟨inner ℝ (v ⟨0, hN⟩ T) w, (⟨0, hN⟩, T), ⟨trivial, by linarith, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨⟨j, s⟩, ⟨_, hs⟩, rfl⟩
  exact h j s hs

/-- Attainment of `dirVelWindowMin` on $[T - \bar{\tau}, T]$ when $1 \le N$ and
$0 \le \bar{\tau}$. -/
theorem exists_eq_dirVelWindowMin {N d : ℕ} {τBar T : ℝ} (hN : 1 ≤ N) (hτBar : 0 ≤ τBar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (T - τBar) T))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ j : Fin N, ∃ s ∈ Set.Icc (T - τBar) T, inner ℝ (v j s) w = dirVelWindowMin τBar v w T := by
  obtain ⟨⟨j, s⟩, ⟨_, hs⟩, heq⟩ := (isCompact_image_dirVelWindow hv w).sInf_mem
    ⟨inner ℝ (v ⟨0, hN⟩ T) w, (⟨0, hN⟩, T), ⟨trivial, by linarith, le_rfl⟩, rfl⟩
  exact ⟨j, s, hs, heq⟩

/-- Attainment of `dirVelWindowMax` on $[T - \bar{\tau}, T]$ when $1 \le N$ and
$0 \le \bar{\tau}$. -/
theorem exists_eq_dirVelWindowMax {N d : ℕ} {τBar T : ℝ} (hN : 1 ≤ N) (hτBar : 0 ≤ τBar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (T - τBar) T))
    (w : EuclideanSpace ℝ (Fin d)) :
    ∃ j : Fin N, ∃ s ∈ Set.Icc (T - τBar) T, inner ℝ (v j s) w = dirVelWindowMax τBar v w T := by
  obtain ⟨⟨j, s⟩, ⟨_, hs⟩, heq⟩ := (isCompact_image_dirVelWindow hv w).sSup_mem
    ⟨inner ℝ (v ⟨0, hN⟩ T) w, (⟨0, hN⟩, T), ⟨trivial, by linarith, le_rfl⟩, rfl⟩
  exact ⟨j, s, hs, heq⟩

/-- Duality $\max \langle v_j(s), -w \rangle = -\min \langle v_j(s), w \rangle$ between window
extrema. -/
theorem dirVelWindowMax_neg {N d : ℕ} (τBar : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    dirVelWindowMax τBar v (-w) T = -dirVelWindowMin τBar v w T := by
  rw [dirVelWindowMax_def, dirVelWindowMin_def, Real.sInf_def, neg_neg]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_neg, inner_neg_right]
  exact ⟨fun ⟨p, hp, hy⟩ ↦ ⟨p, hp, by linarith⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p, hp, by linarith⟩⟩

end WindowExtrema

section StepwiseVelocityDiameter

/-- Stepwise velocity diameter
$D_n := \max_{i, j} \max_{s, t \in [n\bar{\tau} - \bar{\tau}, n\bar{\tau}]} \|v_i(s) - v_j(t)\|$. -/
noncomputable def velStepDiameter {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  sSup ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
    (Set.univ ×ˢ (Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar) ×ˢ
      Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar))))

/-- Definitional expansion of `velStepDiameter`. -/
theorem velStepDiameter_def {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    velStepDiameter τBar v n =
      sSup ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
        (Set.univ ×ˢ (Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar) ×ˢ
          Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)))) := rfl

/-- Reduction of $D_0$ to the initial window $[-\bar{\tau}, 0] \times [-\bar{\tau}, 0]$. -/
@[simp]
theorem velStepDiameter_zero {N d : ℕ} (τBar : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    velStepDiameter τBar v 0 =
      sSup ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
        (Set.univ ×ˢ (Set.Icc (-τBar) 0 ×ˢ Set.Icc (-τBar) 0))) := by
  simp [velStepDiameter]

/-- Nonnegativity $0 \le D_n$ of the stepwise velocity diameter. -/
theorem velStepDiameter_nonneg {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : 0 ≤ velStepDiameter τBar v n := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨q, _, rfl⟩
  exact norm_nonneg _

private lemma step_interval_subset_Ici {τBar : ℝ} (hτBar : 0 ≤ τBar) (n : ℕ) :
    Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar) ⊆ Set.Ici (-τBar) := by
  intro s hs
  have hn : 0 ≤ (n : ℝ) * τBar := mul_nonneg (Nat.cast_nonneg n) hτBar
  simp only [Set.mem_Ici]
  linarith [hs.1]

private lemma isCompact_image_velStepDiameter {N d : ℕ} {τBar : ℝ} {n : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar)
    (hv : ∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τBar))) :
    IsCompact ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
      (Set.univ ×ˢ (Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar) ×ˢ
        Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)))) := by
  set I := Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)
  have heq : ((fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
      (Set.univ ×ˢ (I ×ˢ I))) =
      ⋃ p : Fin N × Fin N, (fun st : ℝ × ℝ ↦ ‖v p.1 st.1 - v p.2 st.2‖) '' (I ×ˢ I) := by
    ext y
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion, Prod.exists]
  rw [heq]
  refine isCompact_iUnion fun p ↦ (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
  have hv1 : ContinuousOn (fun st : ℝ × ℝ ↦ v p.1 st.1) (I ×ˢ I) :=
    ((hv p.1).mono (step_interval_subset_Ici hτBar n)).comp continuousOn_fst fun _ h ↦ h.1
  have hv2 : ContinuousOn (fun st : ℝ × ℝ ↦ v p.2 st.2) (I ×ˢ I) :=
    ((hv p.2).mono (step_interval_subset_Ici hτBar n)).comp continuousOn_snd fun _ h ↦ h.2
  exact (hv1.sub hv2).norm

/-- Bound $\|v_i(s) - v_j(t)\| \le D_n$ for $s, t \in [n\bar{\tau} - \bar{\tau}, n\bar{\tau}]$. -/
theorem norm_sub_le_velStepDiameter {N d : ℕ} {τBar s t : ℝ} {n : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar)
    (hv : ∀ k : Fin N, ContinuousOn (v k) (Set.Ici (-τBar))) (i j : Fin N)
    (hs : s ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar))
    (ht : t ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)) :
    ‖v i s - v j t‖ ≤ velStepDiameter τBar v n :=
  le_csSup (isCompact_image_velStepDiameter hτBar hv).bddAbove
    ⟨((i, j), (s, t)), ⟨trivial, hs, ht⟩, rfl⟩

/-- Instantaneous velocity diameter bound $d_V(t) \le D_n$ on
$[n\bar{\tau} - \bar{\tau}, n\bar{\tau}]$. -/
theorem velocityDiameter_le_velStepDiameter {N d : ℕ} {τBar t : ℝ} {n : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar)
    (hv : ∀ k : Fin N, ContinuousOn (v k) (Set.Ici (-τBar)))
    (ht : t ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)) :
    velocityDiameter v t ≤ velStepDiameter τBar v n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [velocityDiameter_def, Set.range_eq_empty _, Real.sSup_empty]
    exact velStepDiameter_nonneg τBar v n
  · exact (velocityDiameter_le_iff hN v t _).mpr fun i j ↦
      norm_sub_le_velStepDiameter hτBar hv i j ht ht

/-- Attainment of $D_n$ on $[n\bar{\tau} - \bar{\tau}, n\bar{\tau}]$ when $1 \le N$ and
$0 \le \bar{\tau}$. -/
theorem exists_eq_velStepDiameter {N d : ℕ} {τBar : ℝ} (hN : 1 ≤ N) (hτBar : 0 ≤ τBar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k : Fin N, ContinuousOn (v k) (Set.Ici (-τBar))) (n : ℕ) :
    ∃ i j : Fin N, ∃ s ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar),
      ∃ t ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar),
        ‖v i s - v j t‖ = velStepDiameter τBar v n := by
  have hmem : (n : ℝ) * τBar ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar) :=
    ⟨by linarith, le_rfl⟩
  obtain ⟨⟨⟨i, j⟩, ⟨s, t⟩⟩, ⟨_, hs, ht⟩, heq⟩ :=
    (isCompact_image_velStepDiameter hτBar hv).sSup_mem
      ⟨‖v ⟨0, hN⟩ ((n : ℝ) * τBar) - v ⟨0, hN⟩ ((n : ℝ) * τBar)‖,
        ((⟨0, hN⟩, ⟨0, hN⟩), ((n : ℝ) * τBar, (n : ℝ) * τBar)), ⟨trivial, hmem, hmem⟩, rfl⟩
  exact ⟨i, j, s, hs, t, ht, heq⟩

/-- Characterization of $D_n \le C$ by pairwise bounds on
$[n\bar{\tau} - \bar{\tau}, n\bar{\tau}]$. -/
theorem velStepDiameter_le_iff {N d : ℕ} {τBar C : ℝ} {n : ℕ} (hN : 1 ≤ N) (hτBar : 0 ≤ τBar)
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ k : Fin N, ContinuousOn (v k) (Set.Ici (-τBar))) :
    velStepDiameter τBar v n ≤ C ↔
      ∀ i j : Fin N, ∀ s ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar),
        ∀ t ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar), ‖v i s - v j t‖ ≤ C := by
  have hmem : (n : ℝ) * τBar ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar) :=
    ⟨by linarith, le_rfl⟩
  rw [velStepDiameter_def, csSup_le_iff (isCompact_image_velStepDiameter hτBar hv).bddAbove
    ⟨‖v ⟨0, hN⟩ ((n : ℝ) * τBar) - v ⟨0, hN⟩ ((n : ℝ) * τBar)‖,
      ((⟨0, hN⟩, ⟨0, hN⟩), ((n : ℝ) * τBar, (n : ℝ) * τBar)), ⟨trivial, hmem, hmem⟩, rfl⟩]
  exact ⟨fun h i j s hs t ht ↦ h _ ⟨((i, j), (s, t)), ⟨trivial, hs, ht⟩, rfl⟩, by
    rintro h _ ⟨⟨⟨i, j⟩, ⟨s, t⟩⟩, ⟨_, hs, ht⟩, rfl⟩; exact h i j s hs t ht⟩

/-- Spread bound $\mathrm{dirVelWindowMax}(n\bar{\tau}) - \mathrm{dirVelWindowMin}(n\bar{\tau})
\le D_n$ along any unit vector $w$. -/
theorem dirVelWindowMax_sub_dirVelWindowMin_le_velStepDiameter {N d : ℕ} {τBar : ℝ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hN : 1 ≤ N) (hτBar : 0 ≤ τBar) (hw : ‖w‖ = 1)
    (hv : ∀ i : Fin N, ContinuousOn (v i) (Set.Ici (-τBar))) (n : ℕ) :
    dirVelWindowMax τBar v w ((n : ℝ) * τBar) - dirVelWindowMin τBar v w ((n : ℝ) * τBar) ≤
      velStepDiameter τBar v n := by
  have hv_Icc : ∀ j : Fin N,
      ContinuousOn (v j) (Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)) :=
    fun j ↦ (hv j).mono (step_interval_subset_Ici hτBar n)
  obtain ⟨i, s, hs, hmax⟩ := exists_eq_dirVelWindowMax hN hτBar hv_Icc w
  obtain ⟨j, t, ht, hmin⟩ := exists_eq_dirVelWindowMin hN hτBar hv_Icc w
  rw [← hmax, ← hmin, ← inner_sub_left]
  calc
    inner ℝ (v i s - v j t) w ≤ ‖v i s - v j t‖ * ‖w‖ := real_inner_le_norm _ _
    _ = ‖v i s - v j t‖ := by rw [hw, mul_one]
    _ ≤ velStepDiameter τBar v n := norm_sub_le_velStepDiameter hτBar hv i j hs ht

end StepwiseVelocityDiameter

section InitialBounds

/-- Initial velocity radius $R_V^0 := \max_{i} \max_{s \in [-\bar{\tau}, 0]} \|v_i(s)\|$. -/
noncomputable def initVelRadius {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : Fin N × ℝ ↦ ‖v p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc (-τBar) 0))

/-- Initial position bound $M_X^0 := \max_{i} \max_{s \in [-\bar{\tau}, 0]} \|x_i(s)\|$. -/
noncomputable def initPosBound {N d : ℕ} (τBar : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : Fin N × ℝ ↦ ‖x p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc (-τBar) 0))

/-- Definitional expansion of `initVelRadius`. -/
theorem initVelRadius_def {N d : ℕ} (τBar : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    initVelRadius τBar v =
      sSup ((fun p : Fin N × ℝ ↦ ‖v p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc (-τBar) 0)) := rfl

/-- Definitional expansion of `initPosBound`. -/
theorem initPosBound_def {N d : ℕ} (τBar : ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    initPosBound τBar x =
      sSup ((fun p : Fin N × ℝ ↦ ‖x p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc (-τBar) 0)) := rfl

/-- Nonnegativity $0 \le R_V^0$ of the initial velocity radius. -/
theorem initVelRadius_nonneg {N d : ℕ} (τBar : ℝ) (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ initVelRadius τBar v := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, _, rfl⟩
  exact norm_nonneg _

/-- Nonnegativity $0 \le M_X^0$ of the initial position bound. -/
theorem initPosBound_nonneg {N d : ℕ} (τBar : ℝ) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ initPosBound τBar x := initVelRadius_nonneg τBar x

private lemma isCompact_image_initNorm {N d : ℕ} {τBar : ℝ}
    {u : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j : Fin N, ContinuousOn (u j) (Set.Icc (-τBar) 0)) :
    IsCompact ((fun p : Fin N × ℝ ↦ ‖u p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc (-τBar) 0)) := by
  have heq : ((fun p : Fin N × ℝ ↦ ‖u p.1 p.2‖) '' (Set.univ ×ˢ Set.Icc (-τBar) 0)) =
      ⋃ j : Fin N, (fun s : ℝ ↦ ‖u j s‖) '' Set.Icc (-τBar) 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion, Prod.exists]
  rw [heq]
  exact isCompact_iUnion fun j ↦ isCompact_Icc.image_of_continuousOn (hu j).norm

/-- Pointwise bound $\|v_i(s)\| \le R_V^0$ on $[-\bar{\tau}, 0]$ under continuity of $v$. -/
theorem norm_le_initVelRadius {N d : ℕ} {τBar s : ℝ} {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j : Fin N, ContinuousOn (v j) (Set.Icc (-τBar) 0)) (i : Fin N)
    (hs : s ∈ Set.Icc (-τBar) 0) : ‖v i s‖ ≤ initVelRadius τBar v :=
  le_csSup (isCompact_image_initNorm hv).bddAbove ⟨(i, s), ⟨trivial, hs⟩, rfl⟩

/-- Pointwise bound $\|x_i(s)\| \le M_X^0$ on $[-\bar{\tau}, 0]$ under continuity of $x$. -/
theorem norm_le_initPosBound {N d : ℕ} {τBar s : ℝ} {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j : Fin N, ContinuousOn (x j) (Set.Icc (-τBar) 0)) (i : Fin N)
    (hs : s ∈ Set.Icc (-τBar) 0) : ‖x i s‖ ≤ initPosBound τBar x :=
  norm_le_initVelRadius hx i hs

/-- Upper bound $R_V^0 \le M$ when $0 \le M$ and $\|v_i(s)\| \le M$ on $[-\bar{\tau}, 0]$. -/
theorem initVelRadius_le_of_forall_le {N d : ℕ} {τBar M : ℝ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hM : 0 ≤ M)
    (h : ∀ i : Fin N, ∀ s ∈ Set.Icc (-τBar) 0, ‖v i s‖ ≤ M) : initVelRadius τBar v ≤ M := by
  refine Real.sSup_le ?_ hM
  rintro _ ⟨⟨i, s⟩, ⟨_, hs⟩, rfl⟩
  exact h i s hs

/-- Upper bound $M_X^0 \le M$ when $0 \le M$ and $\|x_i(s)\| \le M$ on $[-\bar{\tau}, 0]$. -/
theorem initPosBound_le_of_forall_le {N d : ℕ} {τBar M : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hM : 0 ≤ M)
    (h : ∀ i : Fin N, ∀ s ∈ Set.Icc (-τBar) 0, ‖x i s‖ ≤ M) : initPosBound τBar x ≤ M :=
  initVelRadius_le_of_forall_le hM h

/-- Congruence of $R_V^0$ for trajectories agreeing on $[-\bar{\tau}, 0]$. -/
theorem initVelRadius_congr {N d : ℕ} {τBar : ℝ} {v₁ v₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin N, Set.EqOn (v₁ i) (v₂ i) (Set.Icc (-τBar) 0)) :
    initVelRadius τBar v₁ = initVelRadius τBar v₂ := by
  rw [initVelRadius_def, initVelRadius_def]
  refine congrArg sSup (Set.image_congr ?_)
  rintro ⟨i, s⟩ ⟨_, hs⟩
  simp [h i hs]

/-- Congruence of $M_X^0$ for trajectories agreeing on $[-\bar{\tau}, 0]$. -/
theorem initPosBound_congr {N d : ℕ} {τBar : ℝ} {x₁ x₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin N, Set.EqOn (x₁ i) (x₂ i) (Set.Icc (-τBar) 0)) :
    initPosBound τBar x₁ = initPosBound τBar x₂ := initVelRadius_congr h

/-- Initial stepwise velocity diameter bound $D_0 \le 2 R_V^0$. -/
theorem velStepDiameter_zero_le_two_mul_initVelRadius {N d : ℕ} (τBar : ℝ)
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    velStepDiameter τBar v 0 ≤ 2 * initVelRadius τBar v := by
  set I := Set.Icc (-τBar) 0
  set Snorm := (fun p : Fin N × ℝ ↦ ‖v p.1 p.2‖) '' (Set.univ ×ˢ I)
  set Sdiff := (fun q : (Fin N × Fin N) × (ℝ × ℝ) ↦ ‖v q.1.1 q.2.1 - v q.1.2 q.2.2‖) ''
      (Set.univ ×ˢ (I ×ˢ I))
  have h0 : 0 ≤ sSup Snorm := initVelRadius_nonneg τBar v
  change velStepDiameter τBar v 0 ≤ 2 * sSup Snorm
  rw [velStepDiameter_zero]
  change sSup Sdiff ≤ 2 * sSup Snorm
  rcases (Set.univ ×ˢ I : Set (Fin N × ℝ)).eq_empty_or_nonempty with hemp | ⟨⟨j₀, t₀⟩, _, ht₀⟩
  · have hdiff_emp : Sdiff = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨⟨i, _⟩, ⟨s, _⟩⟩, ⟨_, hs, _⟩, rfl⟩
      exact Set.eq_empty_iff_forall_notMem.mp hemp (i, s) ⟨trivial, hs⟩
    rw [hdiff_emp, Real.sSup_empty]
    linarith
  · by_cases hbdd : BddAbove Snorm
    · refine csSup_le ⟨‖v j₀ t₀ - v j₀ t₀‖, ((j₀, j₀), (t₀, t₀)), ⟨trivial, ht₀, ht₀⟩, rfl⟩ ?_
      rintro _ ⟨⟨⟨i, j⟩, ⟨s, t⟩⟩, ⟨_, hs, ht⟩, rfl⟩
      have hi : ‖v i s‖ ≤ sSup Snorm := le_csSup hbdd ⟨(i, s), ⟨trivial, hs⟩, rfl⟩
      have hj : ‖v j t‖ ≤ sSup Snorm := le_csSup hbdd ⟨(j, t), ⟨trivial, ht⟩, rfl⟩
      linarith [norm_sub_le (v i s) (v j t)]
    · have hnot_bdd : ¬ BddAbove Sdiff := by
        rintro ⟨M, hM⟩
        refine hbdd ⟨M + ‖v j₀ t₀‖, ?_⟩
        rintro _ ⟨⟨i, s⟩, ⟨_, hs⟩, rfl⟩
        have hmem := hM ⟨((i, j₀), (s, t₀)), ⟨trivial, hs, ht₀⟩, rfl⟩
        linarith [norm_sub_norm_le (v i s) (v j₀ t₀)]
      rw [Real.sSup_of_not_bddAbove hnot_bdd]
      linarith

end InitialBounds

section DirectionalVelocityDiff

/-- Directional velocity difference $d_V^{(ij)_w}(t) := \langle v_i(t) - v_j(t), w \rangle$. -/
noncomputable def dirVelDiff {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := inner ℝ (v i t - v j t) w

/-- Definitional expansion of `dirVelDiff`. -/
theorem dirVelDiff_def {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) : dirVelDiff v i j w t = inner ℝ (v i t - v j t) w :=
  rfl

/-- Expansion $d_V^{(ij)_w}(t) = \langle v_i(t), w \rangle - \langle v_j(t), w \rangle$. -/
theorem dirVelDiff_eq_sub {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dirVelDiff v i j w t = inner ℝ (v i t) w - inner ℝ (v j t) w :=
  inner_sub_left (v i t) (v j t) w

/-- Bound $d_V^{(ij)_w}(t) \le d_V(t)$ along any unit vector $\|w\| = 1$. -/
theorem dirVelDiff_le_velocityDiameter {N d : ℕ} (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (t : ℝ) :
    dirVelDiff v i j w t ≤ velocityDiameter v t := by
  calc
    inner ℝ (v i t - v j t) w ≤ ‖v i t - v j t‖ * ‖w‖ := real_inner_le_norm _ _
    _ = ‖v i t - v j t‖ := by rw [hw, mul_one]
    _ ≤ velocityDiameter v t := norm_sub_le_velocityDiameter v i j t

/-- Bound $d_V^{(ij)_w}(t) \le D_n$ on $[n\bar{\tau} - \bar{\tau}, n\bar{\tau}]$ along a unit
vector $\|w\| = 1$. -/
theorem dirVelDiff_le_velStepDiameter {N d : ℕ} {τBar t : ℝ} {n : ℕ}
    {v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hτBar : 0 ≤ τBar) (hv : ∀ k : Fin N, ContinuousOn (v k) (Set.Ici (-τBar)))
    (i j : Fin N) (hw : ‖w‖ = 1) (ht : t ∈ Set.Icc ((n : ℝ) * τBar - τBar) ((n : ℝ) * τBar)) :
    dirVelDiff v i j w t ≤ velStepDiameter τBar v n :=
  (dirVelDiff_le_velocityDiameter v i j hw t).trans
    (velocityDiameter_le_velStepDiameter hτBar hv ht)

/-- Time derivative of $t \mapsto d_V^{(ij)_w}(t)$ for $t > 0$ along a solution. -/
theorem IsDelayedCuckerSmaleSol.hasDerivAt_dirVelDiff {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {τ : ℝ → ℝ} {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsDelayedCuckerSmaleSol ψ τBar τ x₀ v₀ x v) (i j : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dirVelDiff v i j w)
      ((∑ l ∈ Finset.univ.erase i,
          cuckerSmaleWeight ψ τ x i l t * (inner ℝ (v l (t - τ t)) w - inner ℝ (v i t) w)) -
       (∑ l ∈ Finset.univ.erase j,
          cuckerSmaleWeight ψ τ x j l t * (inner ℝ (v l (t - τ t)) w - inner ℝ (v j t) w))) t := by
  rw [show dirVelDiff v i j w = fun s ↦ inner ℝ (v i s) w - inner ℝ (v j s) w from
    funext (dirVelDiff_eq_sub v i j w)]
  exact (hsol.hasDerivAt_inner_vel i w ht).sub (hsol.hasDerivAt_inner_vel j w ht)

end DirectionalVelocityDiff

section RunningExtremaAndDamping

private lemma sSup_Icc_sub_le_of_uniform {a M δ ε : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a M))
    (huc : ∀ x ∈ Set.Icc a M, ∀ y ∈ Set.Icc a M, |x - y| < δ → |f x - f y| < ε / 2)
    (hε : 0 < ε) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a M) (ht₂ : t₂ ∈ Set.Icc a M)
    (hle : t₁ ≤ t₂) (hdist : t₂ - t₁ < δ) :
    |sSup (f '' Set.Icc a t₂) - sSup (f '' Set.Icc a t₁)| < ε := by
  have hb₂ : BddAbove (f '' Set.Icc a t₂) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono (Set.Icc_subset_Icc_right ht₂.2))).bddAbove
  have hb₁ : BddAbove (f '' Set.Icc a t₁) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono (Set.Icc_subset_Icc_right ht₁.2))).bddAbove
  have hne₁ : (f '' Set.Icc a t₁).Nonempty := (Set.nonempty_Icc.mpr ht₁.1).image f
  have hne₂ : (f '' Set.Icc a t₂).Nonempty := (Set.nonempty_Icc.mpr ht₂.1).image f
  have hmono : sSup (f '' Set.Icc a t₁) ≤ sSup (f '' Set.Icc a t₂) :=
    csSup_le_csSup hb₂ hne₁ (Set.image_mono (Set.Icc_subset_Icc_right hle))
  have hupper : sSup (f '' Set.Icc a t₂) ≤ sSup (f '' Set.Icc a t₁) + ε / 2 := by
    refine csSup_le hne₂ ?_
    rintro _ ⟨s, ⟨hsa, hst₂⟩, rfl⟩
    rcases le_or_gt s t₁ with hst₁ | hgt
    · linarith [le_csSup hb₁ ⟨s, ⟨hsa, hst₁⟩, rfl⟩]
    · have hclose := huc s ⟨hsa, hst₂.trans ht₂.2⟩ t₁ ht₁
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      linarith [(abs_lt.mp hclose).2, le_csSup hb₁ ⟨t₁, ⟨ht₁.1, le_rfl⟩, rfl⟩]
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
  linarith

private lemma continuousOn_sSup_Icc_Ici {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici a)) :
    ContinuousOn (fun t ↦ sSup (f '' Set.Icc a t)) (Set.Ici a) := by
  intro t₀ ht₀
  set M := t₀ + 1
  have hIcc : ContinuousOn (fun t ↦ sSup (f '' Set.Icc a t)) (Set.Icc a M) := by
    have hfM : ContinuousOn f (Set.Icc a M) := hf.mono Set.Icc_subset_Ici_self
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hfM) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t' ht' hdist ↦ ?_⟩
    simp only [Real.dist_eq] at huc hdist ⊢
    rcases le_total t t' with hle | hle
    · exact sSup_Icc_sub_le_of_uniform hfM huc hε ht ht' hle (by linarith [abs_lt.mp hdist])
    · rw [abs_sub_comm]
      exact sSup_Icc_sub_le_of_uniform hfM huc hε ht' ht hle (by linarith [abs_lt.mp hdist])
  have hmem : Set.Icc a M ∈ 𝓝[Set.Ici a] t₀ :=
    mem_nhdsWithin.mpr ⟨Set.Iio M, isOpen_Iio, by simp [M], fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩
  exact (hIcc t₀ ⟨ht₀, by simp [M]⟩).mono_of_mem_nhdsWithin hmem

/-- Running minimum $\underline{\psi}(R) := \min_{r \in [0, R]} \psi(r)$ on $[0, R]$. -/
noncomputable def psiRunningMin (ψ : ℝ → ℝ) (R : ℝ) : ℝ := sInf (ψ '' Set.Icc 0 R)

/-- Definitional expansion of `psiRunningMin`. -/
theorem psiRunningMin_def (ψ : ℝ → ℝ) (R : ℝ) : psiRunningMin ψ R = sInf (ψ '' Set.Icc 0 R) := rfl

/-- Pointwise bound $\underline{\psi}(R) \le \psi(r)$ on $[0, R]$ when $\psi$ is continuous. -/
theorem psiRunningMin_le {ψ : ℝ → ℝ} {R r : ℝ} (hψ_cont : Continuous ψ) (hr : r ∈ Set.Icc 0 R) :
    psiRunningMin ψ R ≤ ψ r :=
  csInf_le (isCompact_Icc.image hψ_cont).bddBelow ⟨r, hr, rfl⟩

/-- Greatest-lower-bound property $c \le \underline{\psi}(R)$ when $0 \le R$. -/
theorem le_psiRunningMin {ψ : ℝ → ℝ} {R c : ℝ} (hR : 0 ≤ R) (h : ∀ r ∈ Set.Icc 0 R, c ≤ ψ r) :
    c ≤ psiRunningMin ψ R :=
  le_csInf ((Set.nonempty_Icc.mpr hR).image ψ) (Set.forall_mem_image.mpr h)

/-- Strict positivity $0 < \underline{\psi}(R)$ when $0 \le R$ and $\psi$ is continuous and
positive. -/
theorem psiRunningMin_pos {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hψ_cont : Continuous ψ)
    (hψ_pos : ∀ r, 0 < ψ r) : 0 < psiRunningMin ψ R := by
  obtain ⟨r, _, heq⟩ :=
    (isCompact_Icc.image hψ_cont).sInf_mem ((Set.nonempty_Icc.mpr hR).image ψ)
  rw [psiRunningMin_def, ← heq]
  exact hψ_pos r

/-- Upper bound $\underline{\psi}(R) \le \psi(0)$ when $0 \le R$ and $\psi$ is continuous. -/
theorem psiRunningMin_le_apply_zero {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hψ_cont : Continuous ψ) :
    psiRunningMin ψ R ≤ ψ 0 := psiRunningMin_le hψ_cont ⟨le_rfl, hR⟩

/-- When $\psi$ is antitone on $[0, \infty)$ and $0 \le R$, $\underline{\psi}(R) = \psi(R)$. -/
theorem psiRunningMin_eq_of_antitoneOn {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hψ_anti : AntitoneOn ψ (Set.Ici 0)) : psiRunningMin ψ R = ψ R := by
  refine IsLeast.csInf_eq ⟨⟨R, ⟨hR, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨r, ⟨hr0, hrR⟩, rfl⟩
  exact hψ_anti hr0 hR hrR

/-- Antitonicity of $R \mapsto \underline{\psi}(R)$ on $[0, \infty)$ when $\psi$ is continuous. -/
theorem antitoneOn_psiRunningMin {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) :
    AntitoneOn (psiRunningMin ψ) (Set.Ici 0) := fun _ hR₁ _ _ hle ↦
  csInf_le_csInf (isCompact_Icc.image hψ_cont).bddBelow
    ((Set.nonempty_Icc.mpr hR₁).image ψ) (Set.image_mono (Set.Icc_subset_Icc_right hle))

/-- Continuity of $R \mapsto \underline{\psi}(R)$ on $[0, \infty)$ when $\psi$ is continuous. -/
theorem continuousOn_psiRunningMin {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) :
    ContinuousOn (psiRunningMin ψ) (Set.Ici 0) := by
  have heq : psiRunningMin ψ = fun R ↦ -sSup ((fun r ↦ -ψ r) '' Set.Icc 0 R) := by
    ext R
    rw [psiRunningMin_def, Real.sInf_def]
    congr 2
    ext y
    simp only [Set.mem_neg, Set.mem_image]
    exact ⟨fun ⟨r, hr, hy⟩ ↦ ⟨r, hr, by linarith⟩, fun ⟨r, hr, hy⟩ ↦ ⟨r, hr, by linarith⟩⟩
  rw [heq]
  exact (continuousOn_sSup_Icc_Ici hψ_cont.neg.continuousOn).neg

/-- Running spatial diameter maximum $\max_{s \in [-\bar{\tau}, t]} d_X(s)$ up to time $t$. -/
noncomputable def runningSpaceDiamMax {N d : ℕ} (τBar : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  sSup (spaceDiameter x '' Set.Icc (-τBar) t)

/-- Definitional expansion of `runningSpaceDiamMax`. -/
theorem runningSpaceDiamMax_def {N d : ℕ} (τBar : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    runningSpaceDiamMax τBar x t = sSup (spaceDiameter x '' Set.Icc (-τBar) t) := rfl

/-- Nonnegativity $0 \le \max_{s \in [-\bar{\tau}, t]} d_X(s)$. -/
theorem runningSpaceDiamMax_nonneg {N d : ℕ} (τBar : ℝ)
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 ≤ runningSpaceDiamMax τBar x t := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨s, _, rfl⟩
  exact spaceDiameter_nonneg x s

private lemma isCompact_image_spaceDiameter_Icc {N d : ℕ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) (t : ℝ) :
    IsCompact (spaceDiameter x '' Set.Icc (-τBar) t) :=
  isCompact_Icc.image_of_continuousOn ((continuousOn_spaceDiameter hx).mono Set.Icc_subset_Ici_self)

/-- Bound $d_X(s) \le \max_{u \in [-\bar{\tau}, t]} d_X(u)$ for $s \in [-\bar{\tau}, t]$. -/
theorem spaceDiameter_le_runningSpaceDiamMax {N d : ℕ} {τBar s t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) (hs : s ∈ Set.Icc (-τBar) t) :
    spaceDiameter x s ≤ runningSpaceDiamMax τBar x t :=
  le_csSup (isCompact_image_spaceDiameter_Icc hx t).bddAbove ⟨s, hs, rfl⟩

/-- Bound $d_X(t) \le \max_{s \in [-\bar{\tau}, t]} d_X(s)$ for $t \ge -\bar{\tau}$. -/
theorem self_le_runningSpaceDiamMax {N d : ℕ} {τBar t : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) (ht : -τBar ≤ t) :
    spaceDiameter x t ≤ runningSpaceDiamMax τBar x t :=
  spaceDiameter_le_runningSpaceDiamMax hx ⟨ht, le_rfl⟩

/-- Attainment of `runningSpaceDiamMax` on $[-\bar{\tau}, t]$ when $-\bar{\tau} \le t$. -/
theorem exists_eq_runningSpaceDiamMax {N d : ℕ} {τBar t : ℝ} (ht : -τBar ≤ t)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) :
    ∃ s ∈ Set.Icc (-τBar) t, spaceDiameter x s = runningSpaceDiamMax τBar x t :=
  (isCompact_image_spaceDiameter_Icc hx t).sSup_mem
    ((Set.nonempty_Icc.mpr ht).image (spaceDiameter x))

/-- Characterization of $\max_{s \in [-\bar{\tau}, t]} d_X(s) \le C$ for $t \ge -\bar{\tau}$. -/
theorem runningSpaceDiamMax_le_iff {N d : ℕ} {τBar t C : ℝ} (ht : -τBar ≤ t)
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) :
    runningSpaceDiamMax τBar x t ≤ C ↔ ∀ s ∈ Set.Icc (-τBar) t, spaceDiameter x s ≤ C := by
  rw [runningSpaceDiamMax_def, csSup_le_iff (isCompact_image_spaceDiameter_Icc hx t).bddAbove
    ((Set.nonempty_Icc.mpr ht).image _), Set.forall_mem_image]

/-- Monotonicity of $t \mapsto \max_{s \in [-\bar{\tau}, t]} d_X(s)$ on $[-\bar{\tau}, \infty)$. -/
theorem monotoneOn_runningSpaceDiamMax {N d : ℕ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) :
    MonotoneOn (runningSpaceDiamMax τBar x) (Set.Ici (-τBar)) := fun _ ht₁ t₂ _ hle ↦
  csSup_le_csSup (isCompact_image_spaceDiameter_Icc hx t₂).bddAbove
    ((Set.nonempty_Icc.mpr ht₁).image _) (Set.image_mono (Set.Icc_subset_Icc_right hle))

/-- Continuity of $t \mapsto \max_{s \in [-\bar{\tau}, t]} d_X(s)$ on $[-\bar{\tau}, \infty)$. -/
theorem continuousOn_runningSpaceDiamMax {N d : ℕ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar))) :
    ContinuousOn (runningSpaceDiamMax τBar x) (Set.Ici (-τBar)) :=
  continuousOn_sSup_Icc_Ici (continuousOn_spaceDiameter hx)

/-- Auxiliary lower-bound influence value
$\psi_t := \underline{\psi}(2\bar{\tau} R_V^0 + 4 M_X^0 + \max_{s \in [-\bar{\tau}, t]} d_X(s))$. -/
noncomputable def psiSub {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  psiRunningMin ψ
    (2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x + runningSpaceDiamMax τBar x t)

/-- Auxiliary damping rate
$\phi(t) := \min \{ e^{-K\bar{\tau}} \psi_t, e^{-2K\bar{\tau}} / \bar{\tau} \}$. -/
noncomputable def flockingPhi {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  min (Real.exp (-influenceSupNorm ψ * τBar) * psiSub ψ τBar x v t)
    (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar)

/-- Definitional expansion of `psiSub`. -/
theorem psiSub_def {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    psiSub ψ τBar x v t =
      psiRunningMin ψ (2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
        runningSpaceDiamMax τBar x t) := rfl

/-- Definitional expansion of `flockingPhi`. -/
theorem flockingPhi_def {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    flockingPhi ψ τBar x v t =
      min (Real.exp (-influenceSupNorm ψ * τBar) * psiSub ψ τBar x v t)
        (Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar) := rfl

private lemma psiSub_radius_nonneg {N d : ℕ} {τBar : ℝ} (hτBar : 0 ≤ τBar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ 2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
      runningSpaceDiamMax τBar x t := by
  have h1 : 0 ≤ 2 * τBar * initVelRadius τBar v :=
    mul_nonneg (mul_nonneg (by norm_num) hτBar) (initVelRadius_nonneg τBar v)
  have h2 : 0 ≤ 4 * initPosBound τBar x := mul_nonneg (by norm_num) (initPosBound_nonneg τBar x)
  linarith [runningSpaceDiamMax_nonneg τBar x t]

/-- Pointwise bound $\psi_t \le \psi(r)$ on the running spatial radius interval. -/
theorem psiSub_le_apply {N d : ℕ} {ψ : ℝ → ℝ} {τBar t r : ℝ}
    {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hψ_cont : Continuous ψ)
    (hr : r ∈ Set.Icc 0 (2 * τBar * initVelRadius τBar v + 4 * initPosBound τBar x +
      runningSpaceDiamMax τBar x t)) :
    psiSub ψ τBar x v t ≤ ψ r := psiRunningMin_le hψ_cont hr

/-- Strict positivity $0 < \psi_t$ when $0 \le \bar{\tau}$ and $\psi$ is continuous and positive. -/
theorem psiSub_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 ≤ τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 < psiSub ψ τBar x v t :=
  psiRunningMin_pos (psiSub_radius_nonneg hτBar x v t) hψ_cont hψ_pos

/-- Strict positivity $0 < \phi(t)$ when $0 < \bar{\tau}$ and $\psi$ is continuous and positive. -/
theorem flockingPhi_pos {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ} (hτBar : 0 < τBar)
    (hψ_cont : Continuous ψ) (hψ_pos : ∀ r, 0 < ψ r)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : 0 < flockingPhi ψ τBar x v t :=
  lt_min (mul_pos (Real.exp_pos _) (psiSub_pos hτBar.le hψ_cont hψ_pos x v t))
    (div_pos (Real.exp_pos _) hτBar)

/-- Upper bound $\phi(t) \le e^{-2K\bar{\tau}} / \bar{\tau}$. -/
theorem flockingPhi_le_exp_div {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    flockingPhi ψ τBar x v t ≤ Real.exp (-2 * influenceSupNorm ψ * τBar) / τBar := min_le_right _ _

/-- Rescaled bound $e^{K\bar{\tau}} \phi(t) \le \psi_t$. -/
theorem exp_mul_flockingPhi_le_psiSub {N d : ℕ} (ψ : ℝ → ℝ) (τBar : ℝ)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Real.exp (influenceSupNorm ψ * τBar) * flockingPhi ψ τBar x v t ≤ psiSub ψ τBar x v t := by
  calc
    Real.exp (influenceSupNorm ψ * τBar) * flockingPhi ψ τBar x v t
        ≤ Real.exp (influenceSupNorm ψ * τBar) *
            (Real.exp (-influenceSupNorm ψ * τBar) * psiSub ψ τBar x v t) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
    _ = (Real.exp (influenceSupNorm ψ * τBar) * Real.exp (-influenceSupNorm ψ * τBar)) *
          psiSub ψ τBar x v t := by ring
    _ = psiSub ψ τBar x v t := by
      rw [← Real.exp_add, show influenceSupNorm ψ * τBar + -influenceSupNorm ψ * τBar = 0 by ring,
        Real.exp_zero, one_mul]

/-- Rescaled bound $e^{K\bar{\tau}} \phi(t) \le K$ when $0 \le \bar{\tau}$ and $\psi$ is
continuous and bounded. -/
theorem exp_mul_flockingPhi_le_influenceSupNorm {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    (hτBar : 0 ≤ τBar) (hψ_cont : Continuous ψ) (hψ_bdd : BddAbove (Set.range fun r ↦ |ψ r|))
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Real.exp (influenceSupNorm ψ * τBar) * flockingPhi ψ τBar x v t ≤ influenceSupNorm ψ :=
  (exp_mul_flockingPhi_le_psiSub ψ τBar x v t).trans
    ((psiRunningMin_le_apply_zero (psiSub_radius_nonneg hτBar x v t) hψ_cont).trans
      (le_influenceSupNorm hψ_bdd 0))

/-- Antitonicity of $t \mapsto \psi_t$ on $[-\bar{\tau}, \infty)$. -/
theorem antitoneOn_psiSub {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar) (hψ_cont : Continuous ψ)
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    AntitoneOn (psiSub ψ τBar x v) (Set.Ici (-τBar)) := fun t₁ ht₁ t₂ ht₂ hle ↦
  antitoneOn_psiRunningMin hψ_cont (psiSub_radius_nonneg hτBar x v t₁)
    (psiSub_radius_nonneg hτBar x v t₂) <| by
    linarith [monotoneOn_runningSpaceDiamMax hx ht₁ ht₂ hle]

/-- Antitonicity of $t \mapsto \phi(t)$ on $[-\bar{\tau}, \infty)$. -/
theorem antitoneOn_flockingPhi {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar) (hψ_cont : Continuous ψ)
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    AntitoneOn (flockingPhi ψ τBar x v) (Set.Ici (-τBar)) := fun _ ht₁ _ ht₂ hle ↦
  min_le_min_right _ (mul_le_mul_of_nonneg_left
    (antitoneOn_psiSub hτBar hψ_cont hx v ht₁ ht₂ hle) (Real.exp_pos _).le)

/-- Continuity of $t \mapsto \psi_t$ on $[-\bar{\tau}, \infty)$. -/
theorem continuousOn_psiSub {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar) (hψ_cont : Continuous ψ)
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (psiSub ψ τBar x v) (Set.Ici (-τBar)) :=
  (continuousOn_psiRunningMin hψ_cont).comp
    (continuousOn_const.add (continuousOn_runningSpaceDiamMax hx))
    fun t _ ↦ psiSub_radius_nonneg hτBar x v t

/-- Continuity of $t \mapsto \phi(t)$ on $[-\bar{\tau}, \infty)$. -/
theorem continuousOn_flockingPhi {N d : ℕ} {ψ : ℝ → ℝ} {τBar : ℝ}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hτBar : 0 ≤ τBar) (hψ_cont : Continuous ψ)
    (hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici (-τBar)))
    (v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (flockingPhi ψ τBar x v) (Set.Ici (-τBar)) :=
  (continuousOn_const.mul (continuousOn_psiSub hτBar hψ_cont hx v)).inf continuousOn_const

end RunningExtremaAndDamping

end Papers.arxiv_2206_11770
