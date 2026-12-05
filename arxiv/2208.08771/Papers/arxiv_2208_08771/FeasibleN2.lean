module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Francisco N. C. Sobral,
   "Polynomial worst-case iteration complexity of quasi-Newton primal-dual interior point
   algorithms for linear programming", arXiv:2208.08771, https://arxiv.org/abs/2208.08771.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08771.Background

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feasible Short-Step Euclidean Neighborhood Complexity (`arXiv:2208.08771`)

Implements Section 3 (`feasible`) and Subsection 3.1 (`n2`) of Gondzio and Sobral (2022) under
standard Lean axioms:

1. **Feasible orthogonality and complementarity reduction**: residual preservation
   (`feasible_step_preserves_residuals`), Newton and quasi-Newton direction orthogonality
   (`IsNewtonStep.dotProduct_eq_zero`, `IsQNStep.dotProduct_eq_zero`,
   `IsNewtonQNPair.ortho_all`), feasible complementarity update
   (`IsNewtonQNPair.compMeasure_feasible`), and average gap difference norm
   (`n2_mu_diff_norm_sq`).
2. **Short-step `𝒩₂` neighborhood preservation**: componentwise and Euclidean neighborhood bounds
   (`n2_comp_diff_eq`, `n2_nbhd_error_le`), Broyden projection bound (`n2_gamma1_le`), combined
   direction identity (`feasible_combined_direction_identity`) and norm bound
   (`n2_combined_comp_norm_le`), and main preservation theorem (`n2_qn_nbhd_preservation`,
   `t:n2conv`).

For Wright parameter admissibility, `O(n)` iteration complexity, and the `Fin 2` non-vacuity
witness, see `Papers.arxiv_2208_08771.FeasibleN2Complexity`.
-/

public section

namespace Papers.arxiv_2208_08771

open Optimization.InteriorPoint
open scoped Matrix

section FeasibleOrthogonality

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem dotProduct_eq_zero_of_ker_range {A : Matrix m n ℝ}
    {u v : n → ℝ} {w : m → ℝ} (hu : A *ᵥ u = 0) (hv : Aᵀ *ᵥ w + v = 0) :
    u ⬝ᵥ v = 0 := by
  rw [eq_neg_of_add_eq_zero_right hv, dotProduct_neg, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hu, zero_dotProduct, neg_zero]

/-- Any step `(dx, dlam, dz)` solving the primal and dual residual equations preserves primal and
dual equality feasibility for every step length `α`. -/
theorem feasible_step_preserves_residuals {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    {lam : m → ℝ} {z dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (hp : A *ᵥ x = b) (hd : Aᵀ *ᵥ lam + z = c)
    (hdx : A *ᵥ dx = primalResidual A b x)
    (hdlam : Aᵀ *ᵥ dlam + dz = dualResidual 0 A c x lam z) (α : ℝ) :
    A *ᵥ (x + α • dx) = b ∧ Aᵀ *ᵥ (lam + α • dlam) + (z + α • dz) = c := by
  have hpr0 : primalResidual A b x = 0 := primalResidual_eq_zero_iff.mpr hp
  have hdr0 : dualResidual 0 A c x lam z = 0 := by
    rw [dualResidual_eq_zero_iff, Matrix.zero_mulVec, sub_zero]
    exact hd
  rw [hpr0] at hdx
  rw [hdr0] at hdlam
  constructor
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hdx, smul_zero, add_zero, hp]
  · calc
      Aᵀ *ᵥ (lam + α • dlam) + (z + α • dz)
          = (Aᵀ *ᵥ lam + z) + α • (Aᵀ *ᵥ dlam + dz) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]; abel
      _ = c := by rw [hd, hdlam, smul_zero, add_zero]

/-- Primal and dual Newton directions are orthogonal (`dx ⬝ᵥ dz = 0`) at any feasible iterate. -/
theorem IsNewtonStep.dotProduct_eq_zero {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    {lam : m → ℝ} {z : n → ℝ} {σ : ℝ} {dx : n → ℝ} {dlam : m → ℝ} {dz : n → ℝ}
    (hN : IsNewtonStep A b c x lam z σ dx dlam dz) (hf : InFeasibleSet A b c x lam z) :
    dx ⬝ᵥ dz = 0 :=
  dotProduct_eq_zero_of_ker_range (hN.primal_eq.trans hf.primalResidual_eq_zero)
    (hN.dual_eq.trans hf.dualResidual_eq_zero)

/-- Primal and dual Broyden quasi-Newton directions are orthogonal (`dxk1 ⬝ᵥ dzk1 = 0`) when the
current iterate is primal–dual feasible (`l:ortho`). -/
theorem IsQNStep.dotProduct_eq_zero [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    (hA : A.HasFullRowRank) (hxk : ∀ j, 0 < xk j) (hzk : ∀ j, 0 < zk j)
    (hx_step : xk1 = xk + αk • dxk) (hlam_step : lamk1 = lamk + αk • dlamk)
    (hz_step : zk1 = zk + αk • dzk)
    (hpk1 : A *ᵥ xk1 = b) (hdk1 : Aᵀ *ᵥ lamk1 + zk1 = c)
    (hqn : IsQNStep A b c (kktJacobian A xk zk)⁻¹ (secantS αk dxk dlamk dzk)
      (secantY A b c xk lamk zk xk1 lamk1 zk1) xk1 lamk1 zk1 σk1 dxk1 dlamk1 dzk1) :
    dxk1 ⬝ᵥ dzk1 = 0 := by
  have hjac := hqn.kktJacobian_prev_mulVec hA hxk hzk hx_step hlam_step hz_step
  have hpr0 : primalResidual A b xk1 = 0 := primalResidual_eq_zero_iff.mpr hpk1
  have hdr0 : dualResidual 0 A c xk1 lamk1 zk1 = 0 := by
    rw [dualResidual_eq_zero_iff, Matrix.zero_mulVec, sub_zero]
    exact hdk1
  exact dotProduct_eq_zero_of_ker_range (hjac.2.1.trans hpr0) (hjac.1.trans hdr0)

private theorem IsNewtonQNPair.inFeasibleSet_one [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hf : InFeasibleSet A b c xk lamk zk) :
    InFeasibleSet A b c xk1 lamk1 zk1 := by
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨_, _, hxk1, hzk1, hN, hx1, hlam1, hz1, _⟩
  have hres := feasible_step_preserves_residuals hf.primal_eq hf.dual_eq hN.primal_eq hN.dual_eq αk
  rw [← hx1, ← hlam1, ← hz1] at hres
  rw [inFeasibleSet_iff]
  exact ⟨hres.1, hres.2, hxk1, hzk1⟩

/-- Orthogonality of all Newton, quasi-Newton, and composite primal–dual directions along a
feasible Newton/quasi-Newton pair (`c:ortho`). -/
theorem IsNewtonQNPair.ortho_all [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hf : InFeasibleSet A b c xk lamk zk) :
    (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) = 0 ∧
      dxk ⬝ᵥ dzk = 0 ∧ dxk ⬝ᵥ dzk1 = 0 ∧ dzk ⬝ᵥ dxk1 = 0 := by
  have hf1 := hp.inFeasibleSet_one hf
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨hxk, hzk, _, _, hN, hx1, hlam1, hz1, hqn, _⟩
  have hjac := hqn.kktJacobian_prev_mulVec hA hxk hzk hx1 hlam1 hz1
  have hpx : A *ᵥ dxk = 0 := hN.primal_eq.trans hf.primalResidual_eq_zero
  have hdz : Aᵀ *ᵥ dlamk + dzk = 0 := hN.dual_eq.trans hf.dualResidual_eq_zero
  have hpx1 : A *ᵥ dxk1 = 0 := hjac.2.1.trans hf1.primalResidual_eq_zero
  have hdz1 : Aᵀ *ᵥ dlamk1 + dzk1 = 0 := hjac.1.trans hf1.dualResidual_eq_zero
  have h00 : dxk ⬝ᵥ dzk = 0 := dotProduct_eq_zero_of_ker_range hpx hdz
  have h01 : dxk ⬝ᵥ dzk1 = 0 := dotProduct_eq_zero_of_ker_range hpx hdz1
  have h10 : dxk1 ⬝ᵥ dzk = 0 := dotProduct_eq_zero_of_ker_range hpx1 hdz
  have h11 : dxk1 ⬝ᵥ dzk1 = 0 := dotProduct_eq_zero_of_ker_range hpx1 hdz1
  have hcomp : (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) = 0 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      h00, h01, h10, h11, smul_zero, add_zero]
  exact ⟨hcomp, h00, h01, dotProduct_comm dzk dxk1 ▸ h10⟩

/-- Exact complementarity measure update identities across a feasible Newton/quasi-Newton pair
(`l:decmu3`, `t:decmu3`). -/
theorem IsNewtonQNPair.compMeasure_feasible [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hf : InFeasibleSet A b c xk lamk zk) :
    compMeasure xk2 zk2 = (1 - αbar * (1 - σk1)) * compMeasure xk1 zk1 ∧
      compMeasure xk1 zk1 = (1 - αk * (1 - σk)) * compMeasure xk zk := by
  have horth := hp.ortho_all hA hf
  have hdot := qnStep_dotProduct_eq hA hp
  dsimp only at hdot
  rw [horth.1, horth.2.1, add_zero, mul_zero, sub_zero] at hdot
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨_, _, _, _, hN, hx1, _, hz1, _⟩
  have hμ1 : compMeasure xk1 zk1 = (1 - αk * (1 - σk)) * compMeasure xk zk := by
    rw [newtonStep_compMeasure_eq hN hx1 hz1, horth.2.1, mul_zero, zero_div, add_zero]
    ring
  have hμ2 : compMeasure xk2 zk2 = (1 - αbar * (1 - σk1)) * compMeasure xk1 zk1 := by
    rw [compMeasure_eq_div, compMeasure_eq_div, hdot]
    ring
  exact ⟨hμ2, hμ1⟩

/-- Squared Euclidean norm of the two-step complementarity gap change `(μ_{k+2} - μ_k) e`
(`l:qnstepbnd:e4`). -/
theorem n2_mu_diff_norm_sq [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hf : InFeasibleSet A b c xk lamk zk) :
    vecNorm (fun _ : n ↦ compMeasure xk2 zk2 - compMeasure xk zk) ^ 2 =
      (1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 *
        compMeasure xk zk ^ 2 * (Fintype.card n : ℝ) := by
  obtain ⟨hμ2, hμ1⟩ := hp.compMeasure_feasible hA hf
  rw [vecNorm_sq, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ2, hμ1]
  ring

end FeasibleOrthogonality

section N2Neighborhood

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem n2_comp_lower {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {θ : ℝ}
    {x : n → ℝ} {lam : m → ℝ} {z : n → ℝ}
    (hn2 : InN2Nbhd A b c θ x lam z) (j : n) :
    (1 - θ) * compMeasure x z ≤ x j * z j := by
  have hsq : (x j * z j - compMeasure x z) ^ 2 ≤
      vecNorm (fun i ↦ x i * z i - compMeasure x z) ^ 2 := by
    rw [vecNorm_sq, dotProduct]
    simp_rw [← sq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k * z k - compMeasure x z))
      (Finset.mem_univ j)
  have habs : |x j * z j - compMeasure x z| ≤
      vecNorm (fun i ↦ x i * z i - compMeasure x z) := by
    simpa only [Real.sqrt_sq_eq_abs] using
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg _))
  linarith [(abs_le.mp (habs.trans hn2.norm_le)).1]

private theorem sum_compMeasure_sub_eq_zero [Nonempty n] (x z : n → ℝ) :
    ∑ j : n, (compMeasure x z - x j * z j) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    compMeasure_eq_div, dotProduct]
  have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

private theorem abs_coord_le_vecNorm (w : n → ℝ) (j : n) : |w j| ≤ vecNorm w := by
  have hsq : w j ^ 2 ≤ vecNorm w ^ 2 := by
    rw [vecNorm_sq, dotProduct]
    simp_rw [← sq]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (w k)) (Finset.mem_univ j)
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (vecNorm_nonneg w))

/-- Componentwise deviation of post-quasi-Newton complementarity products from `μ_{k+2}`
(`n2:e3`). -/
theorem n2_comp_diff_eq [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hf : InFeasibleSet A b c xk lamk zk) (j : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    xk2 j * zk2 j - compMeasure xk2 zk2 =
      (1 - αbar) * (xk1 j * zk1 j - compMeasure xk1 zk1) +
        (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) -
        (1 + αbar * γ₁) * αk ^ 2 * (dxk j * dzk j) := by
  have hsingle := qnStep_single_prod hA hp j
  obtain ⟨hμ2, _⟩ := hp.compMeasure_feasible hA hf
  dsimp only at hsingle ⊢
  rw [hsingle, hμ2]
  ring

/-- Euclidean norm bound on the post-quasi-Newton centrality residual (`n2:n2bnd1`). -/
theorem n2_nbhd_error_le [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {θk σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {θk1 σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hθk0 : 0 < θk) (hθk1 : θk < 1) (hαbar : αbar ≤ 1)
    (hn2k : InN2Nbhd A b c θk xk lamk zk)
    (hn2k1 : InN2Nbhd A b c θk1 xk1 lamk1 zk1) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    vecNorm (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) ≤
      (1 - αbar) * θk1 * compMeasure xk1 zk1 +
        |1 + αbar * γ₁| * αk ^ 2 *
          ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk))) * compMeasure xk zk +
        vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) := by
  intro yk v γ₁
  have hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk := (isNewtonQNPair_iff.mp hp).2.2.2.2.1
  have hdiff : (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) =
      (1 - αbar) • (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1) +
        (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) +
        (-((1 + αbar * γ₁) * αk ^ 2)) • (fun j ↦ dxk j * dzk j) := by
    ext j
    have hcd := n2_comp_diff_eq hA hp hn2k.inFeasibleSet j
    dsimp only [yk, v, γ₁] at hcd ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hcd]
  have htri : vecNorm (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) ≤
      (1 - αbar) * vecNorm (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1) +
        vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) +
        |1 + αbar * γ₁| * αk ^ 2 * vecNorm (fun j ↦ dxk j * dzk j) := by
    rw [hdiff]
    have h1 := vecNorm_add_le
      ((1 - αbar) • (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1) +
        (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)))
      ((-((1 + αbar * γ₁) * αk ^ 2)) • (fun j ↦ dxk j * dzk j))
    have h2 := vecNorm_add_le
      ((1 - αbar) • (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1))
      (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j))
    rw [vecNorm_smul, abs_of_nonneg (sub_nonneg.mpr hαbar)] at h2
    rw [vecNorm_smul, abs_neg, abs_mul, abs_sq] at h1
    linarith
  have hnewt := newton_comp_norm_le_n2 hθk0 hθk1 hn2k hN
  have hb1 : (1 - αbar) * vecNorm (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1) ≤
      (1 - αbar) * θk1 * compMeasure xk1 zk1 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn2k1.norm_le (sub_nonneg.mpr hαbar)
  have hb2 : |1 + αbar * γ₁| * αk ^ 2 * vecNorm (fun j ↦ dxk j * dzk j) ≤
      |1 + αbar * γ₁| * αk ^ 2 *
        ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
          ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk))) * compMeasure xk zk :=
    (mul_le_mul_of_nonneg_left hnewt (by positivity)).trans_eq (by ring)
  linarith

/-- Upper bound on the Broyden projection scalar `|γ₁|` in `𝒩₂` (`l:n2gbnd`). -/
theorem n2_gamma1_le [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {θk σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {θk1 σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hn2k : InN2Nbhd A b c θk xk lamk zk)
    (hn2k1 : InN2Nbhd A b c θk1 xk1 lamk1 zk1)
    (hαk0 : 0 < αk) (hαk1 : αk ≤ 1) (hσk0 : 0 ≤ σk) (hσk1 : σk < 1)
    (_hθk1_0 : 0 ≤ θk1) (_hθk1_1 : θk1 < 1) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    |γ₁| ≤ 2 * (1 - αk * (1 - σk)) *
      Real.sqrt (θk1 ^ 2 + (1 - σk1) ^ 2 * (Fintype.card n : ℝ)) / (αk * (1 - σk)) := by
  intro yk v γ₁
  have hf := hn2k.inFeasibleSet
  have hf1 := hn2k1.inFeasibleSet
  have hμ : 0 < compMeasure xk zk := compMeasure_pos hf.x_pos hf.z_pos
  have hμ1_pos : 0 < compMeasure xk1 zk1 := compMeasure_pos hf1.x_pos hf1.z_pos
  have hμ1_eq := (hp.compMeasure_feasible hA hf).2
  have hv_pack : v = packKKT 0 0 (fun j ↦ σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j) := by
    simp only [v, newtonRhs_def, hf1.dualResidual_eq_zero, hf1.primalResidual_eq_zero]
    rfl
  have hv_sq : vecNorm v ^ 2 =
      vecNorm (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1) ^ 2 +
        (1 - σk1) ^ 2 * compMeasure xk1 zk1 ^ 2 * (Fintype.card n : ℝ) := by
    rw [hv_pack, vecNorm_packKKT_sq, vecNorm_zero, vecNorm_zero, zero_pow two_ne_zero, add_zero,
      zero_add, vecNorm_sq, dotProduct, vecNorm_sq, dotProduct]
    have hzero := sum_compMeasure_sub_eq_zero xk1 zk1
    have hid : ∀ j : n, (σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j) *
        (σk1 * compMeasure xk1 zk1 - xk1 j * zk1 j) =
        (xk1 j * zk1 j - compMeasure xk1 zk1) * (xk1 j * zk1 j - compMeasure xk1 zk1) -
          2 * (1 - σk1) * compMeasure xk1 zk1 * (compMeasure xk1 zk1 - xk1 j * zk1 j) +
          (1 - σk1) ^ 2 * compMeasure xk1 zk1 ^ 2 := fun j ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero,
      mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hv_sq_le : vecNorm v ^ 2 ≤
      (θk1 ^ 2 + (1 - σk1) ^ 2 * (Fintype.card n : ℝ)) * compMeasure xk1 zk1 ^ 2 := by
    have hn2_sq : vecNorm (fun j ↦ xk1 j * zk1 j - compMeasure xk1 zk1) ^ 2 ≤
        (θk1 * compMeasure xk1 zk1) ^ 2 :=
      pow_le_pow_left₀ (vecNorm_nonneg _) hn2k1.norm_le 2
    rw [hv_sq]
    nlinarith
  have hv_le : vecNorm v ≤
      Real.sqrt (θk1 ^ 2 + (1 - σk1) ^ 2 * (Fintype.card n : ℝ)) * compMeasure xk1 zk1 := by
    have h1 := Real.sqrt_le_sqrt hv_sq_le
    rw [Real.sqrt_sq (vecNorm_nonneg v),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hμ1_pos.le] at h1
    exact h1
  have h1σ : 0 < 1 - σk := sub_pos.mpr hσk1
  have hfac_nn : 0 ≤ 1 - αk * (1 - σk) := by nlinarith
  have hy_ge : ((1 - σk) / 2) * αk * compMeasure xk zk ≤ vecNorm yk :=
    secantY_vecNorm_ge A b c xk lamk zk xk1 lamk1 zk1 h1σ.le hαk0.le hμ.le
      (le_of_eq (hμ1_eq.trans (by ring)))
  have hden_pos : 0 < ((1 - σk) / 2) * αk * compMeasure xk zk := by positivity
  have hproj := abs_broydenGamma_one_le yk v
  calc
    |γ₁| ≤ vecNorm v / vecNorm yk := hproj
    _ ≤ vecNorm v / (((1 - σk) / 2) * αk * compMeasure xk zk) :=
      div_le_div_of_nonneg_left (vecNorm_nonneg v) hden_pos hy_ge
    _ ≤ (Real.sqrt (θk1 ^ 2 + (1 - σk1) ^ 2 * (Fintype.card n : ℝ)) *
          ((1 - αk * (1 - σk)) * compMeasure xk zk)) /
          (((1 - σk) / 2) * αk * compMeasure xk zk) := by
      rw [← hμ1_eq]
      exact div_le_div_of_nonneg_right hv_le hden_pos.le
    _ = 2 * (1 - αk * (1 - σk)) *
          Real.sqrt (θk1 ^ 2 + (1 - σk1) ^ 2 * (Fintype.card n : ℝ)) / (αk * (1 - σk)) := by
      have hμne : compMeasure xk zk ≠ 0 := hμ.ne'
      have hαne : αk ≠ 0 := hαk0.ne'
      have hσne : 1 - σk ≠ 0 := h1σ.ne'
      field_simp

/-- Linearization identity for the feasible composite Newton/quasi-Newton direction
(`l:combined`). -/
theorem feasible_combined_direction_identity [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hf : InFeasibleSet A b c xk lamk zk) (j : n) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j) =
      (αbar + αk * (1 - αbar)) * (compMeasure xk zk - xk j * zk j) +
        (compMeasure xk2 zk2 - compMeasure xk zk) -
        (1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j) := by
  have huse := qnStep_useful_result hA hp j
  obtain ⟨hμ2, hμ1⟩ := hp.compMeasure_feasible hA hf
  rw [isNewtonQNPair_iff] at hp
  rcases hp with ⟨_, _, _, _, hN, hx1, _, hz1, _⟩
  have hc := hN.comp_eq j
  have hprod := newtonStep_comp_prod hN hx1 hz1 j
  dsimp only at huse ⊢
  rw [hμ2, hμ1]
  have hsplit : zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j) =
      αk * (zk j * dxk j + xk j * dzk j) + αbar * (zk j * dxk1 j + xk j * dzk1 j) := by ring
  rw [hsplit, hc, huse, hprod, hμ1]
  ring

/-- Quadratic bound on the composite second-order complementarity product
`‖(αk ΔX^k + αbar ΔX^{k+1})(αk ΔZ^k + αbar ΔZ^{k+1}) e‖` in `𝒩₂` (`l:qnstepbnd`). -/
theorem n2_combined_comp_norm_le [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {θk σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hθk0 : 0 < θk) (hθk1 : θk < 1)
    (hαk0 : 0 ≤ αk) (hαbar0 : 0 ≤ αbar) (hαbar1 : αbar ≤ 1)
    (hn2k : InN2Nbhd A b c θk xk lamk zk) :
    let yk := secantY A b c xk lamk zk xk1 lamk1 zk1
    let v := newtonRhs A b c xk1 lamk1 zk1 σk1
    let γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
    vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) ≤
      compMeasure xk zk / ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)) *
        ((1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 * (Fintype.card n : ℝ) +
          ((αbar + αk * (1 - αbar)) * θk +
            |1 + γ₁| * αbar * αk ^ 2 *
              ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
                ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)))) ^ 2) := by
  intro yk v γ₁
  have hf := hn2k.inFeasibleSet
  have hμ : 0 < compMeasure xk zk := compMeasure_pos hf.x_pos hf.z_pos
  have h1θ : 0 < 1 - θk := sub_pos.mpr hθk1
  have horth := hp.ortho_all hA hf
  have hN : IsNewtonStep A b c xk lamk zk σk dxk dlamk dzk := (isNewtonQNPair_iff.mp hp).2.2.2.2.1
  set u : n → ℝ := fun j ↦ Real.sqrt (zk j / xk j) * (αk * dxk j + αbar * dxk1 j)
  set wv : n → ℝ := fun j ↦ Real.sqrt (xk j / zk j) * (αk * dzk j + αbar * dzk1 j)
  have hsqrt_prod : ∀ j, Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j) = 1 := by
    intro j
    rw [← Real.sqrt_mul (div_nonneg (hf.z_pos j).le (hf.x_pos j).le)]
    have hxj := (hf.x_pos j).ne'
    have hzj := (hf.z_pos j).ne'
    rw [show (zk j / xk j) * (xk j / zk j) = 1 by field_simp, Real.sqrt_one]
  have huv_eq : ∀ j, u j * wv j = (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) := by
    intro j
    calc
      u j * wv j = (Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j)) *
          ((αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) := by
        simp only [u, wv]; ring
      _ = (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) := by
        rw [hsqrt_prod j, one_mul]
  have horth_uv : u ⬝ᵥ wv = 0 := by
    have heq : (αk • dxk + αbar • dxk1) ⬝ᵥ (αk • dzk + αbar • dzk1) = u ⬝ᵥ wv := by
      simp only [dotProduct, huv_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← heq, horth.1]
  have h53 := vecNorm_mul_le_of_dotProduct_eq_zero horth_uv
  simp_rw [huv_eq] at h53
  have huv_sq : ∀ j, (u j + wv j) ^ 2 =
      (zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j)) ^ 2 /
        (xk j * zk j) := by
    intro j
    have hxj := hf.x_pos j
    have hzj := hf.z_pos j
    have hxne := hxj.ne'
    have hzne := hzj.ne'
    calc
      (u j + wv j) ^ 2
          = Real.sqrt (zk j / xk j) ^ 2 * (αk * dxk j + αbar * dxk1 j) ^ 2 +
              2 * (Real.sqrt (zk j / xk j) * Real.sqrt (xk j / zk j)) *
                ((αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) +
              Real.sqrt (xk j / zk j) ^ 2 * (αk * dzk j + αbar * dzk1 j) ^ 2 := by
        simp only [u, wv]; ring
      _ = (zk j / xk j) * (αk * dxk j + αbar * dxk1 j) ^ 2 +
            2 * 1 * ((αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) +
            (xk j / zk j) * (αk * dzk j + αbar * dzk1 j) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg hzj.le hxj.le), Real.sq_sqrt (div_nonneg hxj.le hzj.le),
          hsqrt_prod j]
      _ = (zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j)) ^ 2 /
            (xk j * zk j) := by field_simp; ring
  set err : n → ℝ := fun j ↦
    (αbar + αk * (1 - αbar)) * (compMeasure xk zk - xk j * zk j) -
      (1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j)
  set dmu : ℝ := compMeasure xk2 zk2 - compMeasure xk zk
  have herr_sum : ∑ j : n, err j = 0 := by
    have hsum1 : ∑ j : n, (αbar + αk * (1 - αbar)) * (compMeasure xk zk - xk j * zk j) = 0 := by
      rw [← Finset.mul_sum, sum_compMeasure_sub_eq_zero, mul_zero]
    have hsum2 : ∑ j : n, (1 + γ₁) * αbar * αk ^ 2 * (dxk j * dzk j) = 0 := by
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ horth.2.1
    simp only [err, Finset.sum_sub_distrib, hsum1, hsum2, sub_zero]
  have herr_orth : vecNorm (fun j ↦ err j + dmu) ^ 2 =
      vecNorm err ^ 2 + vecNorm (fun _ : n ↦ dmu) ^ 2 := by
    rw [vecNorm_sq, dotProduct, vecNorm_sq, dotProduct, vecNorm_sq, dotProduct]
    have hid : ∀ j : n, (err j + dmu) * (err j + dmu) =
        err j * err j + 2 * dmu * err j + dmu * dmu := fun j ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, herr_sum, mul_zero, add_zero]
  have herr_norm : vecNorm err ≤
      ((αbar + αk * (1 - αbar)) * θk +
        |1 + γ₁| * αbar * αk ^ 2 *
          ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)))) * compMeasure xk zk := by
    have herr_eq : err =
        (αbar + αk * (1 - αbar)) • (-(fun j ↦ xk j * zk j - compMeasure xk zk)) +
          (-((1 + γ₁) * αbar * αk ^ 2)) • (fun j ↦ dxk j * dzk j) := by
      ext j
      simp only [err, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have htri := herr_eq ▸ vecNorm_add_le
      ((αbar + αk * (1 - αbar)) • (-(fun j ↦ xk j * zk j - compMeasure xk zk)))
      ((-((1 + γ₁) * αbar * αk ^ 2)) • (fun j ↦ dxk j * dzk j))
    have hc1 : 0 ≤ αbar + αk * (1 - αbar) :=
      add_nonneg hαbar0 (mul_nonneg hαk0 (sub_nonneg.mpr hαbar1))
    rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg hc1, vecNorm_neg,
      abs_neg, abs_mul, abs_mul, abs_of_nonneg hαbar0, abs_sq] at htri
    have hnewt := newton_comp_norm_le_n2 hθk0 hθk1 hn2k hN
    have hb1 := mul_le_mul_of_nonneg_left hn2k.norm_le hc1
    have hb2 := mul_le_mul_of_nonneg_left hnewt (by positivity : 0 ≤ |1 + γ₁| * αbar * αk ^ 2)
    linarith
  have herr_sq : vecNorm err ^ 2 ≤
      ((αbar + αk * (1 - αbar)) * θk +
        |1 + γ₁| * αbar * αk ^ 2 *
          ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
            ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)))) ^ 2 * compMeasure xk zk ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (vecNorm_nonneg err) herr_norm 2
  have hnorm_uv : vecNorm (u + wv) ^ 2 ≤
      vecNorm (fun j ↦ err j + dmu) ^ 2 / ((1 - θk) * compMeasure xk zk) := by
    rw [vecNorm_sq, dotProduct, vecNorm_sq, dotProduct, Finset.sum_div]
    simp only [Pi.add_apply, ← sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [huv_sq j]
    have hcomb := feasible_combined_direction_identity hA hp hf j
    dsimp only [yk, v, γ₁] at hcomb
    have heqj : zk j * (αk * dxk j + αbar * dxk1 j) + xk j * (αk * dzk j + αbar * dzk1 j) =
        err j + dmu := by
      dsimp only [err, dmu]; linarith [hcomb]
    rw [heqj]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1θ hμ) (n2_comp_lower hn2k j)
  have hdmu_sq := n2_mu_diff_norm_sq hA hp hf
  have hrpow : (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg zero_le_two, one_div]
  have hsum_bd : vecNorm (fun j ↦ err j + dmu) ^ 2 ≤
      ((1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 * (Fintype.card n : ℝ) +
        ((αbar + αk * (1 - αbar)) * θk +
          |1 + γ₁| * αbar * αk ^ 2 *
            ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
              ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)))) ^ 2) * compMeasure xk zk ^ 2 := by
    rw [herr_orth, hdmu_sq]
    linarith
  have hdiv_bd : vecNorm (u + wv) ^ 2 ≤
      compMeasure xk zk / (1 - θk) *
        ((1 - (1 - αbar * (1 - σk1)) * (1 - αk * (1 - σk))) ^ 2 * (Fintype.card n : ℝ) +
          ((αbar + αk * (1 - αbar)) * θk +
            |1 + γ₁| * αbar * αk ^ 2 *
              ((θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
                ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)))) ^ 2) := by
    refine hnorm_uv.trans ((div_le_div_of_nonneg_right hsum_bd (mul_pos h1θ hμ).le).trans_eq ?_)
    have hμne : compMeasure xk zk ≠ 0 := hμ.ne'
    have hθne : 1 - θk ≠ 0 := h1θ.ne'
    field_simp
  refine h53.trans
    ((mul_le_mul_of_nonneg_left hdiv_bd (Real.rpow_nonneg zero_le_two _)).trans_eq ?_)
  rw [hrpow]
  have h232 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hθne : 1 - θk ≠ 0 := h1θ.ne'
  field_simp

private theorem two_rpow_three_halves_sq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two]
  norm_num

private theorem n2_qn_sqrt_le {θ σ N : ℝ} (hθ1 : θ < 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hN : 0 ≤ N)
    (hwr : (θ ^ 2 + N * (1 - σ) ^ 2) / ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ)) ≤ θ * σ) :
    2 * Real.sqrt (θ ^ 2 + (1 - σ) ^ 2 * N) ≤ 4 := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h232 : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have hwr_mul : θ ^ 2 + (1 - σ) ^ 2 * N ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ) * θ * σ := by
    have h1 := (div_le_iff₀ (mul_pos h232 h1θ)).mp hwr
    linarith [mul_comm N ((1 - σ) ^ 2)]
  have hθ_quad : (1 - θ) * θ ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have h232_lt : (2 : ℝ) ^ ((3 : ℝ) / 2) < 4 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 < 4 ^ 2 := by
      rw [two_rpow_three_halves_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hprod_le : 4 * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θ) * θ * σ) ≤ 16 := by
    by_cases hθ0 : 0 ≤ θ
    · have h1 : (1 - θ) * θ * σ ≤ 1 / 4 :=
        (mul_le_mul hθ_quad hσ1.le hσ0 (by norm_num)).trans_eq (mul_one _)
      have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) * ((1 - θ) * θ * σ) ≤ 4 * (1 / 4) :=
        mul_le_mul h232_lt.le h1 (mul_nonneg (mul_nonneg h1θ.le hθ0) hσ0) (by norm_num)
      linarith
    · have hneg : (2 : ℝ) ^ ((3 : ℝ) / 2) * ((1 - θ) * θ * σ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h232.le
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1θ.le
            (le_of_not_ge hθ0)) hσ0)
      linarith
  have hnonneg : 0 ≤ θ ^ 2 + (1 - σ) ^ 2 * N := by positivity
  have hsq : (2 * Real.sqrt (θ ^ 2 + (1 - σ) ^ 2 * N)) ^ 2 ≤ 4 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]
    linarith
  exact le_of_sq_le_sq hsq (by norm_num)

private theorem n2_qn_alpha_prod_le {αk αbar σ : ℝ} (hαk0 : 0 < αk) (hαbar_ge : αk ≤ αbar)
    (hσ1 : σ < 1) :
    (1 + αbar * (4 * (1 - αk * (1 - σ)) / (αk * (1 - σ)))) * αk ^ 2 ≤
      αbar ^ 2 * (1 + 4 / (1 - σ)) := by
  have hαbar0 : 0 ≤ αbar := hαk0.le.trans hαbar_ge
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hαne : αk ≠ 0 := hαk0.ne'
  have hσne : 1 - σ ≠ 0 := h1σ.ne'
  have heq : (1 + αbar * (4 * (1 - αk * (1 - σ)) / (αk * (1 - σ)))) * αk ^ 2 =
      αk ^ 2 + 4 * αbar * αk * (1 - αk * (1 - σ)) / (1 - σ) := by field_simp
  rw [heq]
  have h1 : αk ^ 2 ≤ αbar ^ 2 := pow_le_pow_left₀ hαk0.le hαbar_ge 2
  have h2 : 4 * αbar * αk * (1 - αk * (1 - σ)) ≤ 4 * αbar ^ 2 := by
    have h1f : 1 - αk * (1 - σ) ≤ 1 := by nlinarith
    have h2f : 4 * αbar * αk ≤ 4 * αbar ^ 2 := by nlinarith
    exact (mul_le_of_le_one_right (by positivity) h1f).trans h2f
  have h3 : 4 * αbar * αk * (1 - αk * (1 - σ)) / (1 - σ) ≤ 4 * αbar ^ 2 / (1 - σ) :=
    div_le_div_of_nonneg_right h2 h1σ.le
  linarith [show αbar ^ 2 + 4 * αbar ^ 2 / (1 - σ) = αbar ^ 2 * (1 + 4 / (1 - σ)) by ring]

private theorem n2_qn_outer_sq_le {αk αbar σ N : ℝ} (hαk0 : 0 < αk) (hαbar_ge : αk ≤ αbar)
    (hαbar1 : αbar ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hN : 0 ≤ N) :
    (1 - (1 - αbar * (1 - σ)) * (1 - αk * (1 - σ))) ^ 2 * N ≤
      4 * αbar ^ 2 * (1 - σ) ^ 2 * N := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hαk1 : αk ≤ 1 := hαbar_ge.trans hαbar1
  have hαbar0 : 0 ≤ αbar := hαk0.le.trans hαbar_ge
  have hfac_nn : 0 ≤ 1 - αk * (1 - σ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_left h1σ.le hαk1).trans (by linarith only [hσ0]))
  have hfac_le : 1 - αk * (1 - σ) ≤ 1 := sub_le_self _ (mul_nonneg hαk0.le h1σ.le)
  have hsum_nn : 0 ≤ αk + αbar * (1 - αk * (1 - σ)) :=
    add_nonneg hαk0.le (mul_nonneg hαbar0 hfac_nn)
  have hsum_le : αk + αbar * (1 - αk * (1 - σ)) ≤ 2 * αbar := by
    have h1 := mul_le_of_le_one_right hαbar0 hfac_le
    linarith
  have h0 : 0 ≤ (1 - σ) * (αk + αbar * (1 - αk * (1 - σ))) := mul_nonneg h1σ.le hsum_nn
  have h2 : (1 - σ) * (αk + αbar * (1 - αk * (1 - σ))) ≤ 2 * αbar * (1 - σ) :=
    (mul_le_mul_of_nonneg_left hsum_le h1σ.le).trans_eq (by ring)
  have hid : 1 - (1 - αbar * (1 - σ)) * (1 - αk * (1 - σ)) =
      (1 - σ) * (αk + αbar * (1 - αk * (1 - σ))) := by ring
  have hsq : (1 - (1 - αbar * (1 - σ)) * (1 - αk * (1 - σ))) ^ 2 ≤
      4 * αbar ^ 2 * (1 - σ) ^ 2 := by
    rw [hid]
    exact (pow_le_pow_left₀ h0 h2 2).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right hsq hN

private theorem n2_qn_inner_sq_le {αk αbar θ σ γ₁ wr : ℝ} (hθ0 : 0 < θ) (hαk0 : 0 < αk)
    (hαbar_ge : αk ≤ αbar) (_hαbar1 : αbar ≤ 1) (hσ_pos : 0 < σ) (hσ1 : σ < 1)
    (hαk_le : αk ≤ (1 - σ) / (4 * σ))
    (hγ1 : |γ₁| ≤ 4 * (1 - αk * (1 - σ)) / (αk * (1 - σ)))
    (hwr_nn : 0 ≤ wr) (hwr : wr ≤ θ * σ) :
    ((αbar + αk * (1 - αbar)) * θ + |1 + γ₁| * αbar * αk ^ 2 * wr) ^ 2 ≤
      9 * αbar ^ 2 * θ ^ 2 := by
  have hαbar0 : 0 ≤ αbar := hαk0.le.trans hαbar_ge
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have h1γ : |1 + γ₁| ≤ 4 / (αk * (1 - σ)) := by
    have htri : |1 + γ₁| ≤ 1 + |γ₁| := by simpa only [abs_one] using abs_add_le (1 : ℝ) γ₁
    have heq : 4 * (1 - αk * (1 - σ)) / (αk * (1 - σ)) = 4 / (αk * (1 - σ)) - 4 := by
      have hαne : αk ≠ 0 := hαk0.ne'
      have hσne : 1 - σ ≠ 0 := h1σ.ne'
      field_simp
    linarith
  have hα_s : 4 * αk * σ / (1 - σ) ≤ 1 := by
    have h2 : αk * (4 * σ) ≤ 1 - σ := (le_div_iff₀ (by positivity)).mp hαk_le
    exact (div_le_one h1σ).mpr (by linarith)
  have ht1 : (αbar + αk * (1 - αbar)) * θ ≤ 2 * αbar * θ := by
    have h1 : αk * (1 - αbar) ≤ αbar := by nlinarith
    nlinarith
  have ht2 : |1 + γ₁| * αbar * αk ^ 2 * wr ≤ αbar * θ := by
    have ha : |1 + γ₁| * αbar * αk ^ 2 ≤ (4 / (αk * (1 - σ))) * αbar * αk ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1γ hαbar0) (sq_nonneg αk)
    have hb : (4 / (αk * (1 - σ))) * αbar * αk ^ 2 * (θ * σ) =
        αbar * θ * (4 * αk * σ / (1 - σ)) := by
      have hαne : αk ≠ 0 := hαk0.ne'
      field_simp
    have hc := mul_le_mul ha hwr hwr_nn (by positivity)
    rw [hb] at hc
    exact hc.trans (mul_le_of_le_one_right (mul_nonneg hαbar0 hθ0.le) hα_s)
  have hnn : 0 ≤ (αbar + αk * (1 - αbar)) * θ + |1 + γ₁| * αbar * αk ^ 2 * wr := by positivity
  have hsum : (αbar + αk * (1 - αbar)) * θ + |1 + γ₁| * αbar * αk ^ 2 * wr ≤ 3 * αbar * θ := by
    linarith
  exact (pow_le_pow_left₀ hnn hsum 2).trans_eq (by ring)

/-- Preservation of the `𝒩₂(θ)` neighborhood after a Newton step followed by a Broyden
quasi-Newton step (`t:n2conv`). -/
theorem n2_qn_nbhd_preservation [Nonempty n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {xk : n → ℝ} {lamk : m → ℝ} {zk : n → ℝ} {θk σk αk : ℝ}
    {dxk : n → ℝ} {dlamk : m → ℝ} {dzk : n → ℝ}
    {xk1 : n → ℝ} {lamk1 : m → ℝ} {zk1 : n → ℝ} {θk1 σk1 αbar : ℝ}
    {dxk1 : n → ℝ} {dlamk1 : m → ℝ} {dzk1 : n → ℝ}
    {xk2 : n → ℝ} {lamk2 : m → ℝ} {zk2 : n → ℝ}
    (hA : A.HasFullRowRank)
    (hp : IsNewtonQNPair A b c xk lamk zk σk αk dxk dlamk dzk
      xk1 lamk1 zk1 σk1 αbar dxk1 dlamk1 dzk1 xk2 lamk2 zk2)
    (hθ0 : 0 < θk) (hθ16 : θk < 16 / 25) (hσ0 : 0 ≤ σk) (hσ1 : σk < 1)
    (hθeq : θk1 = θk) (hσeq : σk1 = σk)
    (hwr : (θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)) ≤ θk * σk)
    (hn2k : InN2Nbhd A b c θk xk lamk zk)
    (hn2k1 : InN2Nbhd A b c θk1 xk1 lamk1 zk1)
    (hαk0 : 0 < αk)
    (hαk_le : αk ≤ min ((1 - σk) / (4 * σk)) (σk * (1 - σk) / (10 * (1 - σk) + 4)))
    (hαbar_ge : αk ≤ αbar)
    (hαbar_le : αbar ≤ σk * (1 - σk) / (10 * (1 - σk) + 4)) :
    InN2Nbhd A b c θk xk2 lamk2 zk2 := by
  rw [hθeq] at hn2k1
  rw [hσeq] at hp
  have hθ1 : θk < 1 := by linarith
  have h1θ : 0 < 1 - θk := sub_pos.mpr hθ1
  have h1σ : 0 < 1 - σk := sub_pos.mpr hσ1
  have hσ_pos : 0 < σk := by
    by_contra hle
    have hσeq0 : σk = 0 := le_antisymm (not_lt.mp hle) hσ0
    have hα0 : αk ≤ 0 := by
      simpa [hσeq0] using hαk_le.trans (min_le_right _ _)
    linarith
  have hden_pos : 0 < 10 * (1 - σk) + 4 := by linarith
  have hαbar_le_quarter : αbar ≤ 1 / 4 := by
    have hnum : σk * (1 - σk) ≤ 1 := by nlinarith
    have h4 : (4 : ℝ) ≤ 10 * (1 - σk) + 4 := by linarith
    exact hαbar_le.trans ((div_le_div₀ zero_le_one hnum (by positivity) h4).trans_eq (by norm_num))
  have hαbar0 : 0 ≤ αbar := hαk0.le.trans hαbar_ge
  have hαbar1 : αbar ≤ 1 := by linarith
  have hαk1 : αk ≤ 1 := hαbar_ge.trans hαbar1
  have hf := hn2k.inFeasibleSet
  have hf1 := hn2k1.inFeasibleSet
  have hμ : 0 < compMeasure xk zk := compMeasure_pos hf.x_pos hf.z_pos
  obtain ⟨hμ2, hμ1⟩ := hp.compMeasure_feasible hA hf
  set yk := secantY A b c xk lamk zk xk1 lamk1 zk1
  set v := newtonRhs A b c xk1 lamk1 zk1 σk
  set γ₁ := (yk ⬝ᵥ v) / (yk ⬝ᵥ yk)
  set wr := (θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) /
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk))
  have hγ1_bd : |γ₁| ≤ 4 * (1 - αk * (1 - σk)) / (αk * (1 - σk)) := by
    have hg := n2_gamma1_le hA hp hn2k hn2k1 hαk0 hαk1 hσ0 hσ1 hθ0.le hθ1
    dsimp only at hg
    have hsqrt_le := n2_qn_sqrt_le hθ1 hσ0 hσ1 (Nat.cast_nonneg _) hwr
    have hfac_nn : 0 ≤ 1 - αk * (1 - σk) := by nlinarith
    have hnum_le : 2 * (1 - αk * (1 - σk)) *
        Real.sqrt (θk ^ 2 + (1 - σk) ^ 2 * (Fintype.card n : ℝ)) ≤
        4 * (1 - αk * (1 - σk)) := by
      have h1 := mul_le_mul_of_nonneg_right hsqrt_le hfac_nn
      rwa [mul_right_comm] at h1
    exact hg.trans (div_le_div_of_nonneg_right hnum_le (mul_pos hαk0 h1σ).le)
  have hterm1 : (1 - αbar) * θk * compMeasure xk1 zk1 - θk * compMeasure xk2 zk2 ≤
      -(αbar * σk ^ 2 * θk * compMeasure xk zk) := by
    have hid : (1 - αbar) * θk * compMeasure xk1 zk1 - θk * compMeasure xk2 zk2 =
        -(αbar * σk * θk * (1 - αk * (1 - σk)) * compMeasure xk zk) := by
      rw [hμ2, hμ1]; ring
    have hσ_le : σk ≤ 1 - αk * (1 - σk) := by nlinarith only [hαk1, hσ1]
    rw [hid]
    have hmul : αbar * σk * θk * σk * compMeasure xk zk ≤
        αbar * σk * θk * (1 - αk * (1 - σk)) * compMeasure xk zk := by
      gcongr
    linarith only [hmul]
  have hterm2 : |1 + αbar * γ₁| * αk ^ 2 * wr * compMeasure xk zk ≤
      αbar ^ 2 * (1 + 4 / (1 - σk)) * θk * σk * compMeasure xk zk := by
    have h1γ : |1 + αbar * γ₁| ≤ 1 + αbar * (4 * (1 - αk * (1 - σk)) / (αk * (1 - σk))) := by
      have htri : |1 + αbar * γ₁| ≤ 1 + αbar * |γ₁| := by
        simpa only [abs_one, abs_mul, abs_of_nonneg hαbar0] using abs_add_le (1 : ℝ) (αbar * γ₁)
      exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hγ1_bd hαbar0))
    have hcoeff : |1 + αbar * γ₁| * αk ^ 2 ≤ αbar ^ 2 * (1 + 4 / (1 - σk)) :=
      (mul_le_mul_of_nonneg_right h1γ (sq_nonneg αk)).trans
        (n2_qn_alpha_prod_le hαk0 hαbar_ge hσ1)
    have hwr_nn : 0 ≤ wr := by positivity
    calc
      |1 + αbar * γ₁| * αk ^ 2 * wr * compMeasure xk zk
          ≤ αbar ^ 2 * (1 + 4 / (1 - σk)) * wr * compMeasure xk zk := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hwr_nn) hμ.le
      _ ≤ αbar ^ 2 * (1 + 4 / (1 - σk)) * (θk * σk) * compMeasure xk zk := by
        gcongr
      _ = αbar ^ 2 * (1 + 4 / (1 - σk)) * θk * σk * compMeasure xk zk := by ring
  have hcomp_prod_le :
      vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) ≤
        9 * αbar ^ 2 * θk * σk * compMeasure xk zk := by
    have hcb := n2_combined_comp_norm_le hA hp hθ0 hθ1 hαk0.le hαbar0 hαbar1 hn2k
    dsimp only at hcb
    have hp1 := n2_qn_outer_sq_le hαk0 hαbar_ge hαbar1 hσ0 hσ1 (Nat.cast_nonneg (Fintype.card n))
    have hp1' : (1 - (1 - αbar * (1 - σk)) * (1 - αk * (1 - σk))) ^ 2 * (Fintype.card n : ℝ) ≤
        9 * αbar ^ 2 * ((Fintype.card n : ℝ) * (1 - σk) ^ 2) := by
      have hnn : 0 ≤ αbar ^ 2 * (1 - σk) ^ 2 * (Fintype.card n : ℝ) := by positivity
      linarith only [hp1, hnn]
    have hp2 := n2_qn_inner_sq_le hθ0 hαk0 hαbar_ge hαbar1 hσ_pos hσ1
      (hαk_le.trans (min_le_left _ _)) hγ1_bd (by positivity) hwr
    have hsum_le : (1 - (1 - αbar * (1 - σk)) * (1 - αk * (1 - σk))) ^ 2 * (Fintype.card n : ℝ) +
        ((αbar + αk * (1 - αbar)) * θk + |1 + γ₁| * αbar * αk ^ 2 * wr) ^ 2 ≤
        9 * αbar ^ 2 * (θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2) :=
      (add_le_add hp1' hp2).trans_eq (by ring)
    calc
      vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j))
          ≤ compMeasure xk zk / ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)) *
            ((1 - (1 - αbar * (1 - σk)) * (1 - αk * (1 - σk))) ^ 2 * (Fintype.card n : ℝ) +
              ((αbar + αk * (1 - αbar)) * θk + |1 + γ₁| * αbar * αk ^ 2 * wr) ^ 2) := hcb
      _ ≤ compMeasure xk zk / ((2 : ℝ) ^ ((3 : ℝ) / 2) * (1 - θk)) *
            (9 * αbar ^ 2 * (θk ^ 2 + (Fintype.card n : ℝ) * (1 - σk) ^ 2)) := by
          gcongr
      _ = 9 * αbar ^ 2 * wr * compMeasure xk zk := by dsimp only [wr]; ring
      _ ≤ 9 * αbar ^ 2 * (θk * σk) * compMeasure xk zk := by gcongr
      _ = 9 * αbar ^ 2 * θk * σk * compMeasure xk zk := by ring
  have herr_le : vecNorm (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) ≤
      θk * compMeasure xk2 zk2 := by
    have hn := n2_nbhd_error_le hA hp hθ0 hθ1 hαbar1 hn2k hn2k1
    dsimp only at hn
    have hbr : 10 * αbar + 4 * αbar / (1 - σk) - σk ≤ 0 := by
      have hmul : αbar * (10 * (1 - σk) + 4) ≤ σk * (1 - σk) :=
        (le_div_iff₀ hden_pos).mp hαbar_le
      have hdiv : (10 * αbar * (1 - σk) + 4 * αbar) / (1 - σk) ≤ σk :=
        (div_le_iff₀ h1σ).mpr (by linarith)
      have heq : (10 * αbar * (1 - σk) + 4 * αbar) / (1 - σk) =
          10 * αbar + 4 * αbar / (1 - σk) := by
        have hσne : 1 - σk ≠ 0 := h1σ.ne'
        field_simp
      linarith
    have hquad_le : αbar * (10 * αbar + 4 * αbar / (1 - σk) - σk) * θk * σk *
        compMeasure xk zk ≤ 0 := by
      have hrest : 0 ≤ αbar * (θk * σk * compMeasure xk zk) := by positivity
      calc
        αbar * (10 * αbar + 4 * αbar / (1 - σk) - σk) * θk * σk * compMeasure xk zk
            = (10 * αbar + 4 * αbar / (1 - σk) - σk) *
              (αbar * (θk * σk * compMeasure xk zk)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbr hrest
    have hsub : vecNorm (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) - θk * compMeasure xk2 zk2 ≤
        αbar * (10 * αbar + 4 * αbar / (1 - σk) - σk) * θk * σk * compMeasure xk zk := by
      have heq : -(αbar * σk ^ 2 * θk * compMeasure xk zk) +
          αbar ^ 2 * (1 + 4 / (1 - σk)) * θk * σk * compMeasure xk zk +
          9 * αbar ^ 2 * θk * σk * compMeasure xk zk =
          αbar * (10 * αbar + 4 * αbar / (1 - σk) - σk) * θk * σk * compMeasure xk zk := by ring
      have hn' : vecNorm (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) ≤
          (1 - αbar) * θk * compMeasure xk1 zk1 +
            |1 + αbar * γ₁| * αk ^ 2 * wr * compMeasure xk zk +
            vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j)) := hn
      calc
        vecNorm (fun j ↦ xk2 j * zk2 j - compMeasure xk2 zk2) - θk * compMeasure xk2 zk2
            ≤ ((1 - αbar) * θk * compMeasure xk1 zk1 - θk * compMeasure xk2 zk2) +
              |1 + αbar * γ₁| * αk ^ 2 * wr * compMeasure xk zk +
              vecNorm (fun j ↦ (αk * dxk j + αbar * dxk1 j) *
                (αk * dzk j + αbar * dzk1 j)) := by
            linarith only [hn']
        _ ≤ -(αbar * σk ^ 2 * θk * compMeasure xk zk) +
              αbar ^ 2 * (1 + 4 / (1 - σk)) * θk * σk * compMeasure xk zk +
              9 * αbar ^ 2 * θk * σk * compMeasure xk zk := add_le_add (add_le_add hterm1 hterm2)
                hcomp_prod_le
        _ = αbar * (10 * αbar + 4 * αbar / (1 - σk) - σk) * θk * σk * compMeasure xk zk := heq
    linarith only [hsub, hquad_le]
  have hμ2_pos : 0 < compMeasure xk2 zk2 := by
    have h1 : 0 < 1 - αk * (1 - σk) :=
      sub_pos.mpr ((mul_le_of_le_one_left h1σ.le hαk1).trans_lt (by linarith only [hσ_pos]))
    have h2 : 0 < 1 - αbar * (1 - σk) :=
      sub_pos.mpr ((mul_le_of_le_one_left h1σ.le hαbar1).trans_lt (by linarith only [hσ_pos]))
    rw [hμ2, hμ1]
    positivity
  have hpos2 : ∀ j : n, 0 < xk2 j ∧ 0 < zk2 j := by
    intro j
    have hlow2 : 0 < xk2 j * zk2 j := by
      have hge := (abs_le.mp ((abs_coord_le_vecNorm
        (fun i ↦ xk2 i * zk2 i - compMeasure xk2 zk2) j).trans herr_le)).1
      have hpos_m : 0 < (1 - θk) * compMeasure xk2 zk2 := mul_pos h1θ hμ2_pos
      linarith only [hge, hpos_m]
    by_contra hnot
    have hle_or : xk2 j ≤ 0 ∨ zk2 j ≤ 0 := by
      by_contra hboth
      push Not at hboth
      exact hnot hboth
    have hboth_neg : xk2 j < 0 ∧ zk2 j < 0 := by
      rcases hle_or with hxle | hzle
      · have hxneg : xk2 j < 0 := lt_of_le_of_ne hxle (fun h0 ↦ by simp [h0] at hlow2)
        exact ⟨hxneg, by nlinarith only [hlow2, hxneg]⟩
      · have hzneg : zk2 j < 0 := lt_of_le_of_ne hzle (fun h0 ↦ by simp [h0] at hlow2)
        exact ⟨by nlinarith only [hlow2, hzneg], hzneg⟩
    rcases isNewtonQNPair_iff.mp hp with ⟨_, _, _, _, _, hx1, _, hz1, _, hx2, _, hz2⟩
    have hxsum : xk2 j = xk j + (αk * dxk j + αbar * dxk1 j) := by
      simp only [hx2, hx1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hzsum : zk2 j = zk j + (αk * dzk j + αbar * dzk1 j) := by
      simp only [hz2, hz1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hneg_dx : xk j < -(αk * dxk j + αbar * dxk1 j) := by linarith only [hboth_neg.1, hxsum]
    have hneg_dz : zk j < -(αk * dzk j + αbar * dzk1 j) := by linarith only [hboth_neg.2, hzsum]
    have hprod_lt : xk j * zk j <
        (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) := by
      have h1 := mul_lt_mul'' hneg_dx hneg_dz (hf.x_pos j).le (hf.z_pos j).le
      linarith only [h1]
    have hprod_le : (αk * dxk j + αbar * dxk1 j) * (αk * dzk j + αbar * dzk1 j) ≤
        vecNorm (fun i ↦ (αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i)) :=
      (le_abs_self _).trans
        (abs_coord_le_vecNorm (fun i ↦ (αk * dxk i + αbar * dxk1 i) * (αk * dzk i + αbar * dzk1 i))
          j)
    have h916 : 9 * αbar ^ 2 * θk * σk * compMeasure xk zk ≤
        (9 / 16 : ℝ) * θk * compMeasure xk zk := by
      have hαsq : αbar ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hαbar0 hαbar_le_quarter 2
      have h1 : 9 * αbar ^ 2 * σk ≤ 9 * (1 / 16 : ℝ) * 1 :=
        mul_le_mul (by linarith only [hαsq]) hσ1.le hσ_pos.le (by norm_num)
      calc
        9 * αbar ^ 2 * θk * σk * compMeasure xk zk
            = 9 * αbar ^ 2 * σk * (θk * compMeasure xk zk) := by ring
        _ ≤ 9 * (1 / 16 : ℝ) * 1 * (θk * compMeasure xk zk) :=
            mul_le_mul_of_nonneg_right h1 (mul_pos hθ0 hμ).le
        _ = (9 / 16 : ℝ) * θk * compMeasure xk zk := by ring
    have hlow_k := n2_comp_lower hn2k j
    have hcontr : (1 - θk) * compMeasure xk zk < (9 / 16 : ℝ) * θk * compMeasure xk zk :=
      hlow_k.trans_lt (hprod_lt.trans_le (hprod_le.trans (hcomp_prod_le.trans h916)))
    have hθ_gt : 1 - θk < (9 / 16 : ℝ) * θk := lt_of_mul_lt_mul_right hcontr hμ.le
    linarith only [hθ_gt, hθ16]
  rcases isNewtonQNPair_iff.mp hp with ⟨hxk, hzk, _, _, _, hx1, hlam1, hz1, hqn, hx2, hlam2, hz2⟩
  have hjac := hqn.kktJacobian_prev_mulVec hA hxk hzk hx1 hlam1 hz1
  have hres2 := feasible_step_preserves_residuals hf1.primal_eq hf1.dual_eq
    hjac.2.1 hjac.1 αbar
  rw [← hx2, ← hlam2, ← hz2] at hres2
  rw [inN2Nbhd_iff, inFeasibleSet_iff]
  exact ⟨⟨hres2.1, hres2.2, fun j ↦ (hpos2 j).1, fun j ↦ (hpos2 j).2⟩, herr_le⟩

end N2Neighborhood

end Papers.arxiv_2208_08771
