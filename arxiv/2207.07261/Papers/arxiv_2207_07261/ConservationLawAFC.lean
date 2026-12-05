module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Monolithic Convex Limiting for Systems of Conservation Laws

Formalizes Section 2.1 of `arXiv:2207.07261v1` (`iccfd11-3003.tex`):

1. **Consistent Galerkin and algebraic flux correction (AFC) operators**: `galerkinRhs`, `afcRhs`,
   `rawAntidiffusiveFlux`, skew-symmetry (`rawAntidiffusiveFlux_skew`), and exact recovery of the
   consistent Galerkin system (`afcRhs_rawAntidiffusiveFlux_eq_galerkin`).
2. **Algebraic Lax–Friedrichs (ALF) and flux-corrected bar states**: `alfBarState`, `mclBarState`,
   and the bar-state reformulation `afcRhs_eq_sum_mclBarState`.
3. **Invariant-domain preservation for convex sets**: generic bar-state convex combination
   identity (`forwardEuler_barState_eq_convexComb`) and convex-set preservation under forward Euler
   (`forwardEuler_barState_mem_convex`, `forwardEulerAfc_mem_convex`), explicit Heun SSP2
   (`heunStep_mem_convex`, `heunStepAfc_mem_convex`), and Gottlieb–Shu–Osher SSP RK stages and
   3-stage SSP3 RK (`shuOsherStages_mem_convex`, `shuOsherRK3_mem_convex`,
   `shuOsherRK3Afc_mem_convex`).

## Main declarations

- `Papers.arxiv_2207_07261.galerkinRhs`, `Papers.arxiv_2207_07261.afcRhs`,
  `Papers.arxiv_2207_07261.rawAntidiffusiveFlux`,
  `Papers.arxiv_2207_07261.afcRhs_rawAntidiffusiveFlux_eq_galerkin`,
  `Papers.arxiv_2207_07261.alfBarState`, `Papers.arxiv_2207_07261.mclBarState`,
  `Papers.arxiv_2207_07261.afcRhs_eq_sum_mclBarState`.
- `Papers.arxiv_2207_07261.forwardEuler_barState_eq_convexComb`,
  `Papers.arxiv_2207_07261.forwardEuler_barState_mem_convex`,
  `Papers.arxiv_2207_07261.forwardEulerAfc_mem_convex`,
  `Papers.arxiv_2207_07261.heunStep_mem_convex`,
  `Papers.arxiv_2207_07261.shuOsherStages_mem_convex`,
  `Papers.arxiv_2207_07261.shuOsherRK3_mem_convex`,
  `Papers.arxiv_2207_07261.heunStepAfc_mem_convex`,
  `Papers.arxiv_2207_07261.shuOsherRK3Afc_mem_convex`.

## Source correspondence

- `iccfd11-3003.tex`, Section 2.1.

## Formalization notes

None for the definitions and results in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Galerkin, AFC, and Bar-State Definitions -/

section AlgebraicDefs

variable {ι V : Type*} {d : ℕ} [AddCommGroup V] [Module ℝ V]

/-- Consistent Galerkin spatial right-hand side
$-\sum_{j \in \mathcal{N}_i \setminus \{i\}} (\mathbf{f}_j - \mathbf{f}_i) \cdot \mathbf{c}_{ij}$
at node `i`. -/
def galerkinRhs [DecidableEq ι] (stencil : ι → Finset ι) (f : V → Euc[d] →ₗ[ℝ] V)
    (c : ι → ι → Euc[d]) (u : ι → V) (i : ι) : V :=
  -∑ j ∈ (stencil i).erase i, (f (u j) - f (u i)) (c i j)

@[grind =]
theorem galerkinRhs_apply [DecidableEq ι] (stencil : ι → Finset ι) (f : V → Euc[d] →ₗ[ℝ] V)
    (c : ι → ι → Euc[d]) (u : ι → V) (i : ι) :
    galerkinRhs stencil f c u i =
      -∑ j ∈ (stencil i).erase i, (f (u j) - f (u i)) (c i j) := by
  unfold galerkinRhs; rfl

/-- Semi-discrete algebraic flux correction (AFC) right-hand side
$\sum_{j \in \mathcal{N}_i \setminus \{i\}} [d_{ij}(u_j - u_i) - (\mathbf{f}_j - \mathbf{f}_i)
\cdot \mathbf{c}_{ij} + f_{ij}^*]$ at node `i`. -/
def afcRhs [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d]) (fStar : ι → ι → V)
    (u : ι → V) (i : ι) : V :=
  ∑ j ∈ (stencil i).erase i,
    (d_coeff i j • (u j - u i) - (f (u j) - f (u i)) (c i j) + fStar i j)

@[grind =]
theorem afcRhs_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d]) (fStar : ι → ι → V)
    (u : ι → V) (i : ι) :
    afcRhs stencil d_coeff f c fStar u i =
      ∑ j ∈ (stencil i).erase i,
        (d_coeff i j • (u j - u i) - (f (u j) - f (u i)) (c i j) + fStar i j) := by
  unfold afcRhs; rfl

/-- Raw antidiffusive flux
$f_{ij} = m_{ij}(\dot{u}_i - \dot{u}_j) + d_{ij}(u_i - u_j)$. -/
def rawAntidiffusiveFlux (m : ι → ι → ℝ) (d_coeff : ι → ι → ℝ) (u udot : ι → V)
    (i j : ι) : V :=
  m i j • (udot i - udot j) + d_coeff i j • (u i - u j)

@[grind =]
theorem rawAntidiffusiveFlux_apply (m : ι → ι → ℝ) (d_coeff : ι → ι → ℝ) (u udot : ι → V)
    (i j : ι) :
    rawAntidiffusiveFlux m d_coeff u udot i j =
      m i j • (udot i - udot j) + d_coeff i j • (u i - u j) := by
  unfold rawAntidiffusiveFlux; rfl

/-- Skew-symmetry of `rawAntidiffusiveFlux` when `m` and `d_coeff` are symmetric. -/
theorem rawAntidiffusiveFlux_skew {m d_coeff : ι → ι → ℝ} (hm : ∀ i j, m i j = m j i)
    (hd : ∀ i j, d_coeff i j = d_coeff j i) (u udot : ι → V) (i j : ι) :
    rawAntidiffusiveFlux m d_coeff u udot i j =
      -rawAntidiffusiveFlux m d_coeff u udot j i := by
  simp only [rawAntidiffusiveFlux_apply, hm i j, hd i j]
  module

/-- Setting $f_{ij}^* = f_{ij}$ in the AFC scheme recovers the consistent Galerkin equation
$\sum_{j \in \mathcal{N}_i} m_{ij}\dot{u}_j = \mathrm{galerkinRhs}_i$ when $m_i = \sum_{j \in
\mathcal{N}_i} m_{ij}$. -/
theorem afcRhs_rawAntidiffusiveFlux_eq_galerkin [DecidableEq ι] (stencil : ι → Finset ι)
    (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V)
    (c : ι → ι → Euc[d]) (u udot : ι → V) (i : ι)
    (hi : i ∈ stencil i) (hmLump : mLump i = ∑ j ∈ stencil i, m i j)
    (heq : mLump i • udot i =
      afcRhs stencil d_coeff f c (rawAntidiffusiveFlux m d_coeff u udot) u i) :
    ∑ j ∈ stencil i, m i j • udot j = galerkinRhs stencil f c u i := by
  have hterm : ∀ j ∈ (stencil i).erase i,
      d_coeff i j • (u j - u i) - (f (u j) - f (u i)) (c i j) +
        rawAntidiffusiveFlux m d_coeff u udot i j =
      m i j • (udot i - udot j) - (f (u j) - f (u i)) (c i j) := fun j _ ↦ by
    rw [rawAntidiffusiveFlux_apply]
    module
  rw [afcRhs_apply, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib] at heq
  have hm_split : (∑ j ∈ stencil i, m i j • udot j) =
      m i i • udot i + ∑ j ∈ (stencil i).erase i, m i j • udot j :=
    (Finset.add_sum_erase (stencil i) (fun j ↦ m i j • udot j) hi).symm
  have hmLump_split : mLump i • udot i =
      m i i • udot i + ∑ j ∈ (stencil i).erase i, m i j • udot i := by
    rw [hmLump, Finset.sum_smul, Finset.add_sum_erase (stencil i) (fun j ↦ m i j • udot i) hi]
  have hsum_diff : ∑ j ∈ (stencil i).erase i, m i j • (udot i - udot j) =
      (∑ j ∈ (stencil i).erase i, m i j • udot i) -
        ∑ j ∈ (stencil i).erase i, m i j • udot j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  rw [hsum_diff] at heq
  rw [hm_split, galerkinRhs_apply]
  have hdiff : mLump i • udot i - ∑ j ∈ (stencil i).erase i, m i j • udot i =
      m i i • udot i := by
    rw [hmLump_split, add_sub_cancel_right]
  rw [← hdiff]
  calc
    (mLump i • udot i - ∑ j ∈ (stencil i).erase i, m i j • udot i) +
        ∑ j ∈ (stencil i).erase i, m i j • udot j
      = ((∑ j ∈ (stencil i).erase i, m i j • udot i -
            ∑ j ∈ (stencil i).erase i, m i j • udot j) -
          ∑ j ∈ (stencil i).erase i, (f (u j) - f (u i)) (c i j)) -
          ∑ j ∈ (stencil i).erase i, m i j • udot i +
          ∑ j ∈ (stencil i).erase i, m i j • udot j := by rw [heq]
    _ = -∑ j ∈ (stencil i).erase i, (f (u j) - f (u i)) (c i j) := by abel

/-- Algebraic Lax–Friedrichs (ALF) bar state
$\bar{u}_{ij} = \frac{u_j + u_i}{2} - \frac{(\mathbf{f}_j - \mathbf{f}_i) \cdot \mathbf{c}_{ij}}
{2 d_{ij}}$. -/
def alfBarState (d_coeff : ι → ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d])
    (u : ι → V) (i j : ι) : V :=
  (1 / 2 : ℝ) • (u j + u i) - (1 / (2 * d_coeff i j)) • (f (u j) - f (u i)) (c i j)

@[grind =]
theorem alfBarState_apply (d_coeff : ι → ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d])
    (u : ι → V) (i j : ι) :
    alfBarState d_coeff f c u i j =
      (1 / 2 : ℝ) • (u j + u i) - (1 / (2 * d_coeff i j)) • (f (u j) - f (u i)) (c i j) := by
  unfold alfBarState; rfl

/-- Flux-corrected bar state $\bar{u}_{ij}^* = \bar{u}_{ij} + \frac{f_{ij}^*}{2 d_{ij}}$. -/
def mclBarState (d_coeff : ι → ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d])
    (fStar : ι → ι → V) (u : ι → V) (i j : ι) : V :=
  alfBarState d_coeff f c u i j + (1 / (2 * d_coeff i j)) • fStar i j

@[grind =]
theorem mclBarState_apply (d_coeff : ι → ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d])
    (fStar : ι → ι → V) (u : ι → V) (i j : ι) :
    mclBarState d_coeff f c fStar u i j =
      alfBarState d_coeff f c u i j + (1 / (2 * d_coeff i j)) • fStar i j := by
  unfold mclBarState; rfl

/-- Bar-state reformulation of the AFC right-hand side:
$\mathrm{afcRhs}_i = \sum_{j \in \mathcal{N}_i \setminus \{i\}} 2 d_{ij} (\bar{u}_{ij}^* - u_i)$
whenever $d_{ij} \neq 0$ for all $j \in \mathcal{N}_i \setminus \{i\}$. -/
theorem afcRhs_eq_sum_mclBarState [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d]) (fStar : ι → ι → V) (u : ι → V) (i : ι)
    (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    afcRhs stencil d_coeff f c fStar u i =
      ∑ j ∈ (stencil i).erase i,
        (2 * d_coeff i j) • (mclBarState d_coeff f c fStar u i j - u i) := by
  rw [afcRhs_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd2 : (2 : ℝ) * d_coeff i j ≠ 0 := mul_ne_zero two_ne_zero (hd j hj)
  have hhalf_j : (2 * d_coeff i j) • ((1 / 2 : ℝ) • u j) = d_coeff i j • u j := by
    rw [smul_smul]; congr 1; ring
  have hhalf_i : (2 * d_coeff i j) • ((1 / 2 : ℝ) • u i) = d_coeff i j • u i := by
    rw [smul_smul]; congr 1; ring
  have hinv1 : (2 * d_coeff i j) • ((1 / (2 * d_coeff i j)) • (f (u j) - f (u i)) (c i j)) =
      (f (u j) - f (u i)) (c i j) := by
    rw [smul_smul, mul_one_div_cancel hd2, one_smul]
  have hinv2 : (2 * d_coeff i j) • ((1 / (2 * d_coeff i j)) • fStar i j) = fStar i j := by
    rw [smul_smul, mul_one_div_cancel hd2, one_smul]
  simp only [mclBarState_apply, alfBarState_apply, smul_sub, smul_add,
    hhalf_j, hhalf_i, hinv1, hinv2]
  module

end AlgebraicDefs

/-! ### 2. Convex Invariant-Domain Preservation under Forward Euler and SSP RK -/

section ConvexPreservation

variable {ι V : Type*} {d : ℕ} [AddCommGroup V] [Module ℝ V]

/-- Convex combination identity for a forward-Euler update written in bar-state form
$u_i^{\mathrm{FE}} = u_i + \frac{\Delta t}{m_i} \sum_{j \in s} 2 d_{ij}(\bar{u}_{ij} - u_i)$. -/
theorem forwardEuler_barState_eq_convexComb (s : Finset ι) (d_coeff : ι → ℝ)
    (m_i dt : ℝ) (u_i : V) (ubar : ι → V) :
    u_i + (dt / m_i) • ∑ j ∈ s, (2 * d_coeff j) • (ubar j - u_i) =
      (1 - (dt / m_i) * ∑ j ∈ s, 2 * d_coeff j) • u_i +
        ∑ j ∈ s, (dt / m_i * (2 * d_coeff j)) • ubar j := by
  rw [Finset.smul_sum]
  simp_rw [smul_smul, smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  have hsum : ∑ j ∈ s, dt / m_i * (2 * d_coeff j) = (dt / m_i) * ∑ j ∈ s, 2 * d_coeff j := by
    rw [Finset.mul_sum]
  rw [hsum]
  module

/-- Generic convex-set preservation under a bar-state forward-Euler update
$u_i + \frac{\Delta t}{m_i} \sum_{j \in s} 2 d_{ij} (\bar{u}_{ij} - u_i)$. -/
theorem forwardEuler_barState_mem_convex {s : Finset ι} {d_coeff : ι → ℝ} {m_i dt : ℝ}
    {A : Set V} (hA : Convex ℝ A) {u_i : V} {ubar : ι → V}
    (hdt : 0 ≤ dt) (hm : 0 < m_i) (hd : ∀ j ∈ s, 0 ≤ d_coeff j)
    (hcfl : 0 ≤ 1 - (dt / m_i) * ∑ j ∈ s, 2 * d_coeff j)
    (hu_mem : u_i ∈ A) (hbar_mem : ∀ j ∈ s, ubar j ∈ A) :
    u_i + (dt / m_i) • ∑ j ∈ s, (2 * d_coeff j) • (ubar j - u_i) ∈ A := by
  rw [forwardEuler_barState_eq_convexComb s d_coeff m_i dt u_i ubar]
  set S : ℝ := dt / m_i * ∑ j ∈ s, 2 * d_coeff j
  have hS_nn : 0 ≤ S :=
    mul_nonneg (div_nonneg hdt hm.le) (Finset.sum_nonneg fun j hj ↦ by linarith [hd j hj])
  by_cases hS0 : S = 0
  · have hterm_nn : ∀ j ∈ s, 0 ≤ dt / m_i * (2 * d_coeff j) :=
      fun j hj ↦ mul_nonneg (div_nonneg hdt hm.le) (by linarith [hd j hj])
    have hsum_zero : ∑ j ∈ s, dt / m_i * (2 * d_coeff j) = 0 := by
      rw [← Finset.mul_sum]; exact hS0
    have hterm_zero : ∀ j ∈ s, dt / m_i * (2 * d_coeff j) = 0 :=
      fun j hj ↦ (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero j hj
    have hsum_vec : ∑ j ∈ s, (dt / m_i * (2 * d_coeff j)) • ubar j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hterm_zero j hj, zero_smul]
    rw [hS0, sub_zero, one_smul, hsum_vec, add_zero]
    exact hu_mem
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let w : ι → ℝ := fun j ↦ (dt / m_i * (2 * d_coeff j)) / S
    have hw_nn : ∀ j ∈ s, 0 ≤ w j :=
      fun j hj ↦ div_nonneg (mul_nonneg (div_nonneg hdt hm.le) (by linarith [hd j hj])) hS_pos.le
    have hw_sum : ∑ j ∈ s, w j = 1 := by
      have hS_eq : ∑ j ∈ s, dt / m_i * (2 * d_coeff j) = S := by
        rw [← Finset.mul_sum]
      simp_rw [w, ← Finset.sum_div, hS_eq]
      exact div_self hS_pos.ne'
    have hy_mem : ∑ j ∈ s, w j • ubar j ∈ A := hA.sum_mem hw_nn hw_sum hbar_mem
    have hy_eq : S • ∑ j ∈ s, w j • ubar j =
        ∑ j ∈ s, (dt / m_i * (2 * d_coeff j)) • ubar j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hS_pos.ne']
    rw [← hy_eq]
    exact hA hu_mem hy_mem hcfl hS_nn (by ring)

/-- Forward-Euler invariant-domain preservation for the AFC scheme: if $u_i \in \mathcal{A}$ and
all flux-corrected bar states $\bar{u}_{ij}^* \in \mathcal{A}$ for a convex set $\mathcal{A}$,
then under $1 - \frac{\Delta t}{m_i} \sum_{j \in \mathcal{N}_i \setminus \{i\}} 2 d_{ij} \ge 0$
(with $\Delta t \ge 0$, $m_i > 0$, $d_{ij} > 0$), the forward-Euler step stays in $\mathcal{A}$. -/
theorem forwardEulerAfc_mem_convex [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V) (c : ι → ι → Euc[d])
    (fStar : ι → ι → V) {A : Set V} (hA : Convex ℝ A) {u : ι → V} {dt : ℝ} {i : ι}
    (hdt : 0 ≤ dt) (hm : 0 < mLump i)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hcfl : 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j)
    (hu_mem : u i ∈ A)
    (hbar_mem : ∀ j ∈ (stencil i).erase i, mclBarState d_coeff f c fStar u i j ∈ A) :
    forwardEulerStep (fun w k ↦ (mLump k)⁻¹ • afcRhs stencil d_coeff f c fStar w k) dt u i ∈
      A := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_smul, ← div_eq_mul_inv,
    afcRhs_eq_sum_mclBarState stencil d_coeff f c fStar u i (fun j hj ↦ (hd j hj).ne')]
  exact forwardEuler_barState_mem_convex hA hdt hm (fun j hj ↦ (hd j hj).le) hcfl hu_mem
    hbar_mem

end ConvexPreservation

section SSPTimeIntegration

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Explicit Heun (SSP2 RK) step written as the midpoint convex combination
$\frac{1}{2} u_0 + \frac{1}{2} E_{\Delta t}(E_{\Delta t}(u_0))$ of two forward-Euler steps. -/
theorem heunStep_eq_convexComb (L : W → W) (dt : ℝ) (u₀ : W) :
    heunStep L dt u₀ =
      (1 / 2 : ℝ) • u₀ +
        (1 / 2 : ℝ) • forwardEulerStep L dt (forwardEulerStep L dt u₀) := by
  simp only [heunStep_apply, forwardEulerStep_apply]
  module

/-- **SSP2 (Heun) invariant-domain preservation**: if a convex set $S$ is invariant under the
forward-Euler operator $E_{\Delta t}$, then `heunStep L dt u₀` remains in $S$. -/
theorem heunStep_mem_convex {L : W → W} {S : Set W} (hS : Convex ℝ S) {dt : ℝ}
    (hFE : ∀ u ∈ S, forwardEulerStep L dt u ∈ S) {u₀ : W} (hu₀ : u₀ ∈ S) :
    heunStep L dt u₀ ∈ S := by
  rw [heunStep_eq_convexComb]
  exact hS hu₀ (hFE _ (hFE u₀ hu₀)) (by norm_num) (by norm_num) (by norm_num)

/-- **Gottlieb–Shu–Osher SSP convex-set preservation**: if a convex set $S$ is invariant under
forward-Euler steps $E_\tau$ for all $\tau \in [0, \tau_{\mathrm{FE}}]$, then every stage
$u^{(i)}$ ($0 \le i \le s$) of a Shu–Osher SSP RK recursion with $\alpha_{ik}, \beta_{ik} \ge 0$,
$\sum_{k=0}^{i-1} \alpha_{ik} = 1$, and $\Delta t \beta_{ik} \le \tau_{\mathrm{FE}} \alpha_{ik}$
stays in $S$. -/
theorem shuOsherStages_mem_convex {L : W → W} {α β : ℕ → ℕ → ℝ} {τ_FE Δt : ℝ} {s : ℕ}
    {S : Set W} (hS : Convex ℝ S)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u ∈ S, forwardEulerStep L τ u ∈ S)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k)
    {u₀ : W} (hu₀ : u₀ ∈ S) :
    ∀ i ≤ s, shuOsherStages α β L Δt u₀ i ∈ S := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa [shuOsherStages_zero] using hu₀
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let τ : Fin (m + 1) → ℝ := fun k ↦
        if α (m + 1) k = 0 then 0 else Δt * β (m + 1) k / α (m + 1) k
      have hterm : ∀ k : Fin (m + 1),
          α (m + 1) k • shuOsherStages α β L Δt u₀ k +
              (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) =
            α (m + 1) k • forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k) :=
        fun k ↦ by
          by_cases hα0 : α (m + 1) k = 0
          · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
              (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
              (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
            simp [τ, hα0, hΔβ0]
          · simp only [τ, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
            rw [mul_div_cancel₀ _ hα0]
      let v : Fin (m + 1) → W :=
        fun k ↦ forwardEulerStep L (τ k) (shuOsherStages α β L Δt u₀ k)
      have hstage_eq :
          shuOsherStages α β L Δt u₀ (m + 1) = ∑ k : Fin (m + 1), α (m + 1) k • v k :=
        (shuOsherStages_succ α β L Δt u₀ m).trans (Finset.sum_congr rfl fun k _ ↦ hterm k)
      rw [hstage_eq]
      refine hS.sum_mem (fun k _ ↦ hα_nonneg (m + 1) hm1 hi k)
        (hα_sum (m + 1) hm1 hi) fun k _ ↦ ?_
      have hk_mem : shuOsherStages α β L Δt u₀ k ∈ S :=
        ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi))
      by_cases hα0 : α (m + 1) k = 0
      · have hτ0 : τ k = 0 := by simp [τ, hα0]
        have htau_mem : τ k ∈ Set.Icc 0 τ_FE := by
          have h0_le : 0 ≤ τ_FE := by
            by_contra hneg; push Not at hneg
            have h0 := hα_sum (m + 1) hm1 hi
            have hk_pos_ex : ∃ j : Fin (m + 1), 0 < α (m + 1) j := by
              by_contra hall; push Not at hall
              have : ∑ j : Fin (m + 1), α (m + 1) j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
              linarith
            obtain ⟨j, hj⟩ := hk_pos_ex
            have := mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi j)
            have := hcfl (m + 1) hm1 hi j
            nlinarith
          rw [hτ0]
          exact ⟨le_rfl, h0_le⟩
        exact hFE (τ k) htau_mem _ hk_mem
      · have hα_pos : 0 < α (m + 1) k :=
          lt_of_le_of_ne (hα_nonneg (m + 1) hm1 hi k) (Ne.symm hα0)
        have hτ_mem : τ k ∈ Set.Icc 0 τ_FE := by
          simp only [τ, hα0, ↓reduceIte, Set.mem_Icc]
          exact ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
            (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
        exact hFE (τ k) hτ_mem _ hk_mem

private lemma shuOsherRK3_coeff_props_local (i k : ℕ) :
    0 ≤ shuOsherRK3Alpha i k ∧ 0 ≤ shuOsherRK3Beta i k ∧
      shuOsherRK3Beta i k ≤ shuOsherRK3Alpha i k := by
  match i, k with
  | 1, 0 =>
    have ha : shuOsherRK3Alpha 1 0 = 1 := rfl
    have hb : shuOsherRK3Beta 1 0 = 1 := rfl
    rw [ha, hb]; norm_num
  | 2, 0 =>
    have ha : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
    have hb : shuOsherRK3Beta 2 0 = 0 := rfl
    rw [ha, hb]; norm_num
  | 2, 1 =>
    have ha : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
    have hb : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
    rw [ha, hb]; norm_num
  | 3, 0 =>
    have ha : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
    have hb : shuOsherRK3Beta 3 0 = 0 := rfl
    rw [ha, hb]; norm_num
  | 3, 1 =>
    have ha : shuOsherRK3Alpha 3 1 = 0 := rfl
    have hb : shuOsherRK3Beta 3 1 = 0 := rfl
    rw [ha, hb]; norm_num
  | 3, 2 =>
    have ha : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
    have hb : shuOsherRK3Beta 3 2 = 2 / 3 := rfl
    rw [ha, hb]; norm_num
  | 0, k =>
    have ha : shuOsherRK3Alpha 0 k = 0 := rfl
    have hb : shuOsherRK3Beta 0 k = 0 := rfl
    rw [ha, hb]; norm_num
  | 1, k + 1 =>
    have ha : shuOsherRK3Alpha 1 (k + 1) = 0 := rfl
    have hb : shuOsherRK3Beta 1 (k + 1) = 0 := rfl
    rw [ha, hb]; norm_num
  | 2, k + 2 =>
    have ha : shuOsherRK3Alpha 2 (k + 2) = 0 := rfl
    have hb : shuOsherRK3Beta 2 (k + 2) = 0 := rfl
    rw [ha, hb]; norm_num
  | 3, k + 3 =>
    have ha : shuOsherRK3Alpha 3 (k + 3) = 0 := rfl
    have hb : shuOsherRK3Beta 3 (k + 3) = 0 := rfl
    rw [ha, hb]; norm_num
  | i + 4, k =>
    have ha : shuOsherRK3Alpha (i + 4) k = 0 := rfl
    have hb : shuOsherRK3Beta (i + 4) k = 0 := rfl
    rw [ha, hb]; norm_num

private lemma shuOsherRK3Alpha_sum_local {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (∑ k : Fin i, shuOsherRK3Alpha i k) = 1 := by
  have h10 : shuOsherRK3Alpha 1 0 = 1 := rfl
  have h20 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
  have h21 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
  have h30 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
  have h31 : shuOsherRK3Alpha 3 1 = 0 := rfl
  have h32 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
  interval_cases i
  · simp [h10]
  · simp [Fin.sum_univ_two, h20, h21]; norm_num
  · simp [Fin.sum_univ_three, h30, h31, h32]; norm_num

/-- **SSP3 (Shu–Osher RK3) invariant-domain preservation** for convex sets $S$: both all stages
$0 \le i \le 3$ and the `shuOsherRK3Tableau` stage readout stay in $S$ under $\Delta t \in
[0, \tau_{\mathrm{FE}}]$. -/
theorem shuOsherRK3_mem_convex {L : W → W} {τ_FE Δt : ℝ} {S : Set W} (hS : Convex ℝ S)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u ∈ S, forwardEulerStep L τ u ∈ S)
    (hΔt : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) {u₀ : W} (hu₀ : u₀ ∈ S) :
    (∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i ∈ S) ∧
      shuOsherRK3Tableau.stageOut L Δt u₀
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i) ∈ S := by
  have hall : ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i ∈ S :=
    shuOsherStages_mem_convex hS hFE
      (fun i _ _ k ↦ (shuOsherRK3_coeff_props_local i k).1)
      (fun _ hi1 hi3 ↦ shuOsherRK3Alpha_sum_local hi1 hi3)
      (fun i _ _ k ↦ (shuOsherRK3_coeff_props_local i k).2.1) hΔt
      (fun i _ _ k ↦
        (mul_le_mul_of_nonneg_right hΔt_le (shuOsherRK3_coeff_props_local i k).2.1).trans
          (mul_le_mul_of_nonneg_left (shuOsherRK3_coeff_props_local i k).2.2
            (hΔt.trans hΔt_le))) hu₀
  refine ⟨hall, ?_⟩
  rw [← shuOsherStages_three_eq_stageOut]
  exact hall 3 le_rfl

end SSPTimeIntegration

section SSPAfcCorollaries

variable {ι V : Type*} {d : ℕ} [AddCommGroup V] [Module ℝ V]

/-- Explicit Heun (SSP2) nodewise invariant-domain preservation for the state-dependent AFC
scheme under stagewise positivity, CFL, and bar-state admissibility at `u₀` and `u₁`. -/
theorem heunStepAfc_mem_convex [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : (ι → V) → ι → ι → ℝ) (mLump : ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V)
    (c : ι → ι → Euc[d]) (fStar : (ι → V) → ι → ι → V) {A : Set V} (hA : Convex ℝ A)
    {u₀ : ι → V} {dt : ℝ} (hdt : 0 ≤ dt) (hm : ∀ i, 0 < mLump i) (hu₀ : ∀ i, u₀ i ∈ A)
    (hd₀ : ∀ i, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hcfl₀ : ∀ i, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hbar₀ : ∀ i, ∀ j ∈ (stencil i).erase i,
      mclBarState (d_coeff u₀) f c (fStar u₀) u₀ i j ∈ A)
    (hd₁ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₁ := forwardEulerStep L dt u₀
      ∀ i, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hcfl₁ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₁ := forwardEulerStep L dt u₀
      ∀ i, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (hbar₁ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₁ := forwardEulerStep L dt u₀
      ∀ i, ∀ j ∈ (stencil i).erase i,
        mclBarState (d_coeff u₁) f c (fStar u₁) u₁ i j ∈ A)
    (i : ι) :
    heunStep (fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k) dt u₀ i ∈
      A := by
  let L : (ι → V) → ι → V :=
    fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
  let u₁ : ι → V := forwardEulerStep L dt u₀
  have hu₁ : ∀ k, u₁ k ∈ A := fun k ↦
    forwardEulerAfc_mem_convex stencil (d_coeff u₀) mLump f c (fStar u₀) hA hdt (hm k)
      (hd₀ k) (hcfl₀ k) (hu₀ k) (hbar₀ k)
  have hu₂ : forwardEulerStep L dt u₁ i ∈ A :=
    forwardEulerAfc_mem_convex stencil (d_coeff u₁) mLump f c (fStar u₁) hA hdt (hm i)
      (hd₁ i) (hcfl₁ i) (hu₁ i) (hbar₁ i)
  change heunStep L dt u₀ i ∈ A
  rw [heunStep_eq_convexComb, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  exact hA (hu₀ i) hu₂ (by norm_num) (by norm_num) (by norm_num)

private lemma rk3_stage1_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (L : W → W) (Δt : ℝ)
    (u₀ : W) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 =
      forwardEulerStep L Δt u₀ := by
  rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero]
  have h10a : shuOsherRK3Alpha 1 0 = 1 := rfl
  have h10b : shuOsherRK3Beta 1 0 = 1 := rfl
  rw [h10a, h10b, forwardEulerStep_apply]
  module

private lemma rk3_stage2_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (L : W → W) (Δt : ℝ)
    (u₀ : W) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) := by
  rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    shuOsherStages_zero]
  have h20a : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
  have h20b : shuOsherRK3Beta 2 0 = 0 := rfl
  have h21a : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
  have h21b : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
  rw [h20a, h20b, h21a, h21b, forwardEulerStep_apply]
  module

private lemma rk3_stage3_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (L : W → W) (Δt : ℝ)
    (u₀ : W) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 =
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2) := by
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero]
  have h30a : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
  have h30b : shuOsherRK3Beta 3 0 = 0 := rfl
  have h31a : shuOsherRK3Alpha 3 1 = 0 := rfl
  have h31b : shuOsherRK3Beta 3 1 = 0 := rfl
  have h32a : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
  have h32b : shuOsherRK3Beta 3 2 = 2 / 3 := rfl
  rw [h30a, h30b, h31a, h31b, h32a, h32b, forwardEulerStep_apply]
  module

/-- Shu–Osher SSP3 nodewise invariant-domain preservation for the state-dependent AFC scheme
under stagewise positivity, adaptive CFL, and bar-state admissibility at stages `u₀`, `u₁`,
`u₂`. -/
theorem shuOsherRK3Afc_mem_convex [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : (ι → V) → ι → ι → ℝ) (mLump : ι → ℝ) (f : V → Euc[d] →ₗ[ℝ] V)
    (c : ι → ι → Euc[d]) (fStar : (ι → V) → ι → ι → V) {A : Set V} (hA : Convex ℝ A)
    {u₀ : ι → V} {Δt : ℝ} (hΔt : 0 ≤ Δt) (hm : ∀ i, 0 < mLump i) (hu₀ : ∀ i, u₀ i ∈ A)
    (hd₀ : ∀ i, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hcfl₀ : ∀ i, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hbar₀ : ∀ i, ∀ j ∈ (stencil i).erase i,
      mclBarState (d_coeff u₀) f c (fStar u₀) u₀ i j ∈ A)
    (hd₁ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1
      ∀ i, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hcfl₁ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1
      ∀ i, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (hbar₁ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1
      ∀ i, ∀ j ∈ (stencil i).erase i,
        mclBarState (d_coeff u₁) f c (fStar u₁) u₁ i j ∈ A)
    (hd₂ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2
      ∀ i, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hcfl₂ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2
      ∀ i, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₂ i j)
    (hbar₂ :
      let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2
      ∀ i, ∀ j ∈ (stencil i).erase i,
        mclBarState (d_coeff u₂) f c (fStar u₂) u₂ i j ∈ A) :
    let L := fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
    let stages := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀
    (∀ k ≤ 3, ∀ i, stages k i ∈ A) ∧
      ∀ i, shuOsherRK3Tableau.stageOut L Δt u₀ (fun k : Fin 3 ↦ stages k) i ∈ A := by
  intro L stages
  let u₁ : ι → V := stages 1
  let u₂ : ι → V := stages 2
  have hu₁ : ∀ i, u₁ i ∈ A := fun i ↦ by
    dsimp only [u₁, stages]
    rw [rk3_stage1_eq]
    exact forwardEulerAfc_mem_convex stencil (d_coeff u₀) mLump f c (fStar u₀) hA hΔt (hm i)
      (hd₀ i) (hcfl₀ i) (hu₀ i) (hbar₀ i)
  have hu₁_fe : ∀ i, forwardEulerStep L Δt u₁ i ∈ A := fun i ↦
    forwardEulerAfc_mem_convex stencil (d_coeff u₁) mLump f c (fStar u₁) hA hΔt (hm i)
      (hd₁ i) (hcfl₁ i) (hu₁ i) (hbar₁ i)
  have hu₂ : ∀ i, u₂ i ∈ A := fun i ↦ by
    dsimp only [u₂, stages]
    rw [rk3_stage2_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    exact hA (hu₀ i) (hu₁_fe i) (by norm_num) (by norm_num) (by norm_num)
  have hu₂_fe : ∀ i, forwardEulerStep L Δt u₂ i ∈ A := fun i ↦
    forwardEulerAfc_mem_convex stencil (d_coeff u₂) mLump f c (fStar u₂) hA hΔt (hm i)
      (hd₂ i) (hcfl₂ i) (hu₂ i) (hbar₂ i)
  have hu₃ : ∀ i, stages 3 i ∈ A := fun i ↦ by
    dsimp only [stages]
    rw [rk3_stage3_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    exact hA (hu₀ i) (hu₂_fe i) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun k hk i ↦ ?_, fun i ↦ ?_⟩
  · match k with
    | 0 =>
      dsimp only [stages]
      rw [shuOsherStages_zero]
      exact hu₀ i
    | 1 => exact hu₁ i
    | 2 => exact hu₂ i
    | 3 => exact hu₃ i
    | _ + 4 => omega
  · rw [← shuOsherStages_three_eq_stageOut]
    exact hu₃ i

example :
    let stencil : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let d_coeff : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun w _ _ ↦ 1 + w 0 + w 1
    let mLump : Fin 2 → ℝ := fun _ ↦ 1
    let f : ℝ → Euc[1] →ₗ[ℝ] ℝ := fun _ ↦ 0
    let c : Fin 2 → Fin 2 → Euc[1] := fun _ _ ↦ 0
    let fStar : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun w i j ↦ w i - w j
    let u₀ : Fin 2 → ℝ := ![1, 3]
    let dt : ℝ := 1 / 20
    let L : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun w k ↦ (mLump k)⁻¹ • afcRhs stencil (d_coeff w) f c (fStar w) w k
    let stages := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀
    (∀ i, heunStep L dt u₀ i ∈ Set.Ici (0 : ℝ)) ∧
      ((∀ k ≤ 3, ∀ i, stages k i ∈ Set.Ici (0 : ℝ)) ∧
        ∀ i, shuOsherRK3Tableau.stageOut L dt u₀ (fun k : Fin 3 ↦ stages k) i ∈
          Set.Ici (0 : ℝ)) ∧
      (∀ w i j, fStar w i j = -fStar w j i) ∧
      fStar u₀ 0 1 ≠ 0 ∧
      d_coeff u₀ 0 1 ≠ d_coeff (fun _ ↦ 0) 0 1 := by
  intro stencil d_coeff mLump f c fStar u₀ dt L stages
  have hd_of : ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) →
      ∀ i, ∀ j ∈ (stencil i).erase i, 0 < d_coeff w i j :=
    fun w hw i j _ ↦ by dsimp only [d_coeff]; linarith [hw 0, hw 1]
  have hsum_d : ∀ w : Fin 2 → ℝ, ∀ i,
      ∑ j ∈ (stencil i).erase i, 2 * d_coeff w i j = 2 * (1 + w 0 + w 1) := by
    intro w i
    dsimp only [stencil, d_coeff]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_two]
    ring
  have hcfl_of : ∀ w : Fin 2 → ℝ, w 0 + w 1 = 4 → ∀ i,
      0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff w i j := by
    intro w hwsum i
    rw [hsum_d w i]
    dsimp only [dt, mLump]
    linarith [hwsum]
  have hbar_of : ∀ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) →
      ∀ i, ∀ j ∈ (stencil i).erase i,
        mclBarState (d_coeff w) f c (fStar w) w i j ∈ Set.Ici (0 : ℝ) := by
    intro w hw i j _
    rw [Set.mem_Ici, mclBarState_apply, alfBarState_apply]
    dsimp only [d_coeff, f, c, fStar]
    simp only [LinearMap.zero_apply, smul_eq_mul, mul_zero, sub_zero]
    have h2D_pos : 0 < 2 * (1 + w 0 + w 1) := by linarith [hw 0, hw 1]
    have hnum : 0 ≤ (1 + w 0 + w 1 + 1) * w i + (w 0 + w 1) * w j := by
      nlinarith [hw 0, hw 1, hw i, hw j]
    have hinv :
        1 / (2 * (1 + w 0 + w 1)) * (w i - w j) * (2 * (1 + w 0 + w 1)) = w i - w j := by
      rw [mul_right_comm, one_div_mul_cancel h2D_pos.ne', one_mul]
    have hmul :
        (1 / 2 * (w j + w i) + 1 / (2 * (1 + w 0 + w 1)) * (w i - w j)) *
            (2 * (1 + w 0 + w 1)) =
          (1 + w 0 + w 1 + 1) * w i + (w 0 + w 1) * w j := by
      rw [add_mul, hinv]
      ring
    exact le_of_mul_le_mul_right (by rw [zero_mul, hmul]; exact hnum) h2D_pos
  have hL_sum : ∀ w : Fin 2 → ℝ, L w 0 + L w 1 = 0 := by
    intro w
    dsimp only [L, mLump, stencil, d_coeff, f, c, fStar]
    simp only [afcRhs_apply, LinearMap.zero_apply, sub_zero, smul_eq_mul, inv_one, one_mul]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2)),
      Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 2)),
      Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have hfe_sum : ∀ w : Fin 2 → ℝ, w 0 + w 1 = 4 →
      forwardEulerStep L dt w 0 + forwardEulerStep L dt w 1 = 4 := by
    intro w hw
    simp only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdtL : dt * L w 0 + dt * L w 1 = 0 := by rw [← mul_add, hL_sum w, mul_zero]
    linarith [hw, hdtL]
  have hu₀_mem : ∀ i, u₀ i ∈ Set.Ici (0 : ℝ) := fun i ↦ by
    rw [Set.mem_Ici]
    match i with
    | ⟨0, _⟩ => norm_num [u₀]
    | ⟨1, _⟩ => norm_num [u₀]
  have hu₀_sum : u₀ 0 + u₀ 1 = 4 := by norm_num [u₀]
  have hu₁_mem : ∀ i, forwardEulerStep L dt u₀ i ∈ Set.Ici (0 : ℝ) := fun i ↦
    forwardEulerAfc_mem_convex stencil (d_coeff u₀) mLump f c (fStar u₀)
      (convex_Ici 0) (by norm_num [dt]) (by norm_num [mLump])
      (hd_of u₀ hu₀_mem i) (hcfl_of u₀ hu₀_sum i) (hu₀_mem i) (hbar_of u₀ hu₀_mem i)
  have hu₁_sum : forwardEulerStep L dt u₀ 0 + forwardEulerStep L dt u₀ 1 = 4 :=
    hfe_sum u₀ hu₀_sum
  have hheun : ∀ i, heunStep L dt u₀ i ∈ Set.Ici (0 : ℝ) := fun i ↦
    heunStepAfc_mem_convex stencil d_coeff mLump f c fStar (convex_Ici 0)
      (by norm_num [dt]) (fun _ ↦ by norm_num [mLump]) hu₀_mem
      (hd_of u₀ hu₀_mem) (hcfl_of u₀ hu₀_sum) (hbar_of u₀ hu₀_mem)
      (hd_of _ hu₁_mem) (hcfl_of _ hu₁_sum) (hbar_of _ hu₁_mem) i
  have hst1_mem : ∀ i, stages 1 i ∈ Set.Ici (0 : ℝ) := by
    dsimp only [stages]; rw [rk3_stage1_eq]; exact hu₁_mem
  have hst1_sum : stages 1 0 + stages 1 1 = 4 := by
    dsimp only [stages]; rw [rk3_stage1_eq]; exact hu₁_sum
  have hst1_fe_mem : ∀ i, forwardEulerStep L dt (stages 1) i ∈ Set.Ici (0 : ℝ) := fun i ↦
    forwardEulerAfc_mem_convex stencil (d_coeff (stages 1)) mLump f c (fStar (stages 1))
      (convex_Ici 0) (by norm_num [dt]) (by norm_num [mLump])
      (hd_of _ hst1_mem i) (hcfl_of _ hst1_sum i) (hst1_mem i) (hbar_of _ hst1_mem i)
  have hst2_mem : ∀ i, stages 2 i ∈ Set.Ici (0 : ℝ) := fun i ↦ by
    dsimp only [stages]
    rw [rk3_stage2_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    exact convex_Ici (0 : ℝ) (hu₀_mem i) (hst1_fe_mem i) (by norm_num) (by norm_num)
      (by norm_num)
  have hst2_sum : stages 2 0 + stages 2 1 = 4 := by
    dsimp only [stages]
    rw [rk3_stage2_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hu₀_sum, hfe_sum _ hst1_sum]
  have hrk3 := shuOsherRK3Afc_mem_convex stencil d_coeff mLump f c fStar (convex_Ici 0)
    (by norm_num [dt]) (fun _ ↦ by norm_num [mLump]) hu₀_mem
    (hd_of u₀ hu₀_mem) (hcfl_of u₀ hu₀_sum) (hbar_of u₀ hu₀_mem)
    (hd_of _ hst1_mem) (hcfl_of _ hst1_sum) (hbar_of _ hst1_mem)
    (hd_of _ hst2_mem) (hcfl_of _ hst2_sum) (hbar_of _ hst2_mem)
  refine ⟨hheun, hrk3, fun w i j ↦ ?_, ?_, ?_⟩
  · dsimp only [fStar]; ring
  · dsimp only [fStar, u₀]; norm_num
  · dsimp only [d_coeff, u₀]; norm_num

end SSPAfcCorollaries

end Papers.arxiv_2207_07261

end
