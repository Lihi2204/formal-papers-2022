/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.PosRpow
public import Papers.arxiv_2201_12345.IntegralMean

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Problem Formulation, Finite-Difference Calculus, and Ball-Beam Operator Witnesses

Core problem definitions, discrete operator identities, Bochner regularity along unbounded
self-adjoint operators, and infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ witnesses for
Rogava, Tsiklauri, and Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`).

## Main declarations

* **Discrete grid and finite-difference operators:** `gridPoint`,
  `gridPoint_def`, `forwardDiff`, `forwardDiff_def`,
  `centralDiff`, `centralDiff_def`, `symAvg`,
  `symAvg_def`, `secondDiff`, `secondDiff_def`,
  `taylorStepOne`, `taylorStepOne_def`,
  `sub_eq_smul_forwardDiff`, `sub_two_eq_smul_centralDiff`,
  `centralDiff_eq_half_add_forwardDiff`, `norm_centralDiff_le`,
  `inner_secondDiff_sub`, `inner_apply_half_add_sub`,
  `inner_apply_centralDiff_sub`.
* **Continuous Cauchy problem and three-layer discrete scheme:**
  `IsBallCauchySolution`, `isBallCauchySolution_def`,
  `IsBallCauchySolution.of_mem_domain_B`,
  `IsBallDiscreteSolution`, `isBallDiscreteSolution_def`,
  `IsBallDiscreteSolution.of_mem_domain_B`.
* **Fractional-power domination remarks and self-adjoint Bochner differentiation:**
  `norm_apply_le_mul_norm_posRpow_half_of_mem_domain`,
  `posRpow_half_domain_le_of_isSelfAdjoint`,
  `norm_apply_le_posRpow_half_of_isSelfAdjoint`,
  `norm_posRpow_half_le_one_div_sqrt_mul_norm`,
  `norm_posRpow_half_le_div_sqrt_mul_posRpow_half`,
  `hasDerivWithinAt_apply_of_isSelfAdjoint`,
  `contDiffOn_two_apply_of_isSelfAdjoint`,
  `contDiffOn_two_apply_and_three_energy_of_isSelfAdjoint`.
* **Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Ball-beam operators:**
  `not_finiteDimensional_lp_two_real`, `natLinShiftDiagDomain`,
  `natLinShiftDiag`, `natLinShiftDiag_eq_posRpow_half`,
  `isSelfAdjoint_natLinShiftDiag`, `hasLowerBound_natLinShiftDiag`,
  `natLinShiftDiag_domain_eq_posRpow_half`,
  `natSqShiftDiag_domain_lt_natLinShiftDiag_domain`,
  `natLinShiftDiag_domain_ne_top`,
  `norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag`.

## Source correspondence

* Section 1 (`E1.1`–`E1.6`, `eq1`, `remark1.1`): `IsBallCauchySolution`,
  `IsBallDiscreteSolution`,
  `norm_apply_le_mul_norm_posRpow_half_of_mem_domain`,
  `posRpow_half_domain_le_of_isSelfAdjoint`,
  `norm_apply_le_posRpow_half_of_isSelfAdjoint`.
* Section 2 (`E2.1`, `remark2.2`, `eq:sqrt_A`, `remark2.3`): `inner_secondDiff_sub`,
  `inner_apply_half_add_sub`, `inner_apply_centralDiff_sub`,
  `norm_centralDiff_le`, `norm_posRpow_half_le_one_div_sqrt_mul_norm`,
  `norm_posRpow_half_le_div_sqrt_mul_posRpow_half`.
* Section 6 (`eq1_1`, `theorem6.1`): `taylorStepOne`,
  `hasDerivWithinAt_apply_of_isSelfAdjoint`,
  `contDiffOn_two_apply_and_three_energy_of_isSelfAdjoint`.
* Section 7 (`remark7.1`, `remark7.2`): `natLinShiftDiag`,
  `natLinShiftDiag_domain_eq_posRpow_half`, `natLinShiftDiag_eq_posRpow_half`.

## Formalization Notes

* Supports Errata 1–5 (`README.md#formalization-notes`): `IsBallCauchySolution` and
  `IsBallDiscreteSolution` track exact domain memberships on genuinely unbounded self-adjoint
  operators (witnessed in infinite dimension by `natLinShiftDiag` and `natSqShiftDiag`), without
  collapsing domains to `⊤` or assuming finite dimensionality.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace LinearPMap NNReal ENNReal

private lemma pmap_congr_arg {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E →ₗ.[ℝ] E}
    {x y : E} (hxy : x = y) (hx : x ∈ f.domain) (hy : y ∈ f.domain) :
    f ⟨x, hx⟩ = f ⟨y, hy⟩ := by subst hxy; rfl

private lemma pmap_congr_fun {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E →ₗ.[ℝ] E}
    (h : f = g) {x : E} (hxf : x ∈ f.domain) (hxg : x ∈ g.domain) :
    f ⟨x, hxf⟩ = g ⟨x, hxg⟩ := by subst h; rfl

/-! ### 1. Discrete Grid and Finite-Difference Operators -/

section DiscreteOperators

/-- Uniform temporal grid node $t_k = k\tau$. -/
def gridPoint (τ : ℝ) (k : ℕ) : ℝ := (k : ℝ) * τ

/-- Explicit unfolding of `gridPoint`. -/
theorem gridPoint_def (τ : ℝ) (k : ℕ) : gridPoint τ k = (k : ℝ) * τ := by rfl

@[simp, grind =]
theorem gridPoint_zero (τ : ℝ) : gridPoint τ 0 = 0 := by simp [gridPoint]
@[simp]
theorem gridPoint_succ (τ : ℝ) (k : ℕ) : gridPoint τ (k + 1) = gridPoint τ k + τ := by
  simp [gridPoint, add_mul]

/-- Backward step relation $t_{k-1} = t_k - \tau$ for $k \ge 1$. -/
theorem gridPoint_pred (τ : ℝ) {k : ℕ} (hk : 1 ≤ k) : gridPoint τ (k - 1) = gridPoint τ k - τ := by
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  rw [gridPoint, gridPoint, hk_sub, sub_mul, one_mul]

section ModuleOps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward difference quotient $(\Delta u_k)/\tau = \tau^{-1}(u_{k+1} - u_k)$. -/
def forwardDiff (τ : ℝ) (u : ℕ → E) (k : ℕ) : E := τ⁻¹ • (u (k + 1) - u k)

/-- Symmetric central difference quotient $\delta u_k = (2\tau)^{-1}(u_{k+1} - u_{k-1})$. -/
def centralDiff (τ : ℝ) (u : ℕ → E) (k : ℕ) : E := (2 * τ)⁻¹ • (u (k + 1) - u (k - 1))

/-- Symmetric two-step average $\hat{u}_k = \frac{1}{2}(u_{k+1} + u_{k-1})$. -/
def symAvg (u : ℕ → E) (k : ℕ) : E := (2 : ℝ)⁻¹ • (u (k + 1) + u (k - 1))

/-- Second-order central difference quotient $(\Delta^2 u_{k-1})/\tau^2 =
\tau^{-2}(u_{k+1} - 2 u_k + u_{k-1})$. -/
def secondDiff (τ : ℝ) (u : ℕ → E) (k : ℕ) : E := (τ ^ 2)⁻¹ • (u (k + 1) - 2 • u k + u (k - 1))

/-- Second-order Taylor starting-step approximation $\varphi_0 + \tau \varphi_1 +
\frac{\tau^2}{2}\varphi_2$. -/
def taylorStepOne (τ : ℝ) (φ₀ φ₁ φ₂ : E) : E := φ₀ + τ • φ₁ + (τ ^ 2 / 2) • φ₂

/-- Explicit unfolding of `forwardDiff`. -/
theorem forwardDiff_def (τ : ℝ) (u : ℕ → E) (k : ℕ) :
    forwardDiff τ u k = τ⁻¹ • (u (k + 1) - u k) := by rfl

/-- Explicit unfolding of `centralDiff`. -/
theorem centralDiff_def (τ : ℝ) (u : ℕ → E) (k : ℕ) :
    centralDiff τ u k = (2 * τ)⁻¹ • (u (k + 1) - u (k - 1)) := by rfl

/-- Explicit unfolding of `symAvg`. -/
theorem symAvg_def (u : ℕ → E) (k : ℕ) : symAvg u k = (2 : ℝ)⁻¹ • (u (k + 1) + u (k - 1)) := by rfl

/-- Explicit unfolding of `secondDiff`. -/
theorem secondDiff_def (τ : ℝ) (u : ℕ → E) (k : ℕ) :
    secondDiff τ u k = (τ ^ 2)⁻¹ • (u (k + 1) - 2 • u k + u (k - 1)) := by rfl

/-- Explicit unfolding of `taylorStepOne`. -/
theorem taylorStepOne_def (τ : ℝ) (φ₀ φ₁ φ₂ : E) :
    taylorStepOne τ φ₀ φ₁ φ₂ = φ₀ + τ • φ₁ + (τ ^ 2 / 2) • φ₂ := by rfl

@[simp] theorem forwardDiff_zero (τ : ℝ) (k : ℕ) : forwardDiff τ (0 : ℕ → E) k = 0 := by
  simp [forwardDiff]
@[simp] theorem forwardDiff_add (τ : ℝ) (u v : ℕ → E) (k : ℕ) :
    forwardDiff τ (u + v) k = forwardDiff τ u k + forwardDiff τ v k := by
  simp only [forwardDiff, Pi.add_apply]; module
@[simp] theorem forwardDiff_sub (τ : ℝ) (u v : ℕ → E) (k : ℕ) :
    forwardDiff τ (u - v) k = forwardDiff τ u k - forwardDiff τ v k := by
  simp only [forwardDiff, Pi.sub_apply]; module
@[simp] theorem forwardDiff_neg (τ : ℝ) (u : ℕ → E) (k : ℕ) :
    forwardDiff τ (-u) k = -forwardDiff τ u k := by simp only [forwardDiff, Pi.neg_apply]; module
@[simp] theorem forwardDiff_smul (τ c : ℝ) (u : ℕ → E) (k : ℕ) :
    forwardDiff τ (c • u) k = c • forwardDiff τ u k := by
  simp only [forwardDiff, Pi.smul_apply]; module

@[simp] theorem centralDiff_zero (τ : ℝ) (k : ℕ) : centralDiff τ (0 : ℕ → E) k = 0 := by
  simp [centralDiff]
@[simp] theorem centralDiff_add (τ : ℝ) (u v : ℕ → E) (k : ℕ) :
    centralDiff τ (u + v) k = centralDiff τ u k + centralDiff τ v k := by
  simp only [centralDiff, Pi.add_apply]; module
@[simp] theorem centralDiff_sub (τ : ℝ) (u v : ℕ → E) (k : ℕ) :
    centralDiff τ (u - v) k = centralDiff τ u k - centralDiff τ v k := by
  simp only [centralDiff, Pi.sub_apply]; module
@[simp] theorem centralDiff_neg (τ : ℝ) (u : ℕ → E) (k : ℕ) :
    centralDiff τ (-u) k = -centralDiff τ u k := by simp only [centralDiff, Pi.neg_apply]; module
@[simp] theorem centralDiff_smul (τ c : ℝ) (u : ℕ → E) (k : ℕ) :
    centralDiff τ (c • u) k = c • centralDiff τ u k := by
  simp only [centralDiff, Pi.smul_apply]; module

@[simp] theorem symAvg_zero (k : ℕ) : symAvg (0 : ℕ → E) k = 0 := by simp [symAvg]
@[simp] theorem symAvg_add (u v : ℕ → E) (k : ℕ) : symAvg (u + v) k = symAvg u k + symAvg v k := by
  simp only [symAvg, Pi.add_apply]; module
@[simp] theorem symAvg_sub (u v : ℕ → E) (k : ℕ) : symAvg (u - v) k = symAvg u k - symAvg v k := by
  simp only [symAvg, Pi.sub_apply]; module
@[simp] theorem symAvg_neg (u : ℕ → E) (k : ℕ) : symAvg (-u) k = -symAvg u k := by
  simp only [symAvg, Pi.neg_apply]; module
@[simp] theorem symAvg_smul (c : ℝ) (u : ℕ → E) (k : ℕ) : symAvg (c • u) k = c • symAvg u k := by
  simp only [symAvg, Pi.smul_apply]; module

@[simp] theorem secondDiff_zero (τ : ℝ) (k : ℕ) : secondDiff τ (0 : ℕ → E) k = 0 := by
  simp [secondDiff]
@[simp] theorem secondDiff_add (τ : ℝ) (u v : ℕ → E) (k : ℕ) :
    secondDiff τ (u + v) k = secondDiff τ u k + secondDiff τ v k := by
  simp only [secondDiff, Pi.add_apply, two_nsmul]; module
@[simp] theorem secondDiff_sub (τ : ℝ) (u v : ℕ → E) (k : ℕ) :
    secondDiff τ (u - v) k = secondDiff τ u k - secondDiff τ v k := by
  simp only [secondDiff, Pi.sub_apply, two_nsmul]; module
@[simp] theorem secondDiff_neg (τ : ℝ) (u : ℕ → E) (k : ℕ) :
    secondDiff τ (-u) k = -secondDiff τ u k := by
  simp only [secondDiff, Pi.neg_apply, two_nsmul]; module
@[simp] theorem secondDiff_smul (τ c : ℝ) (u : ℕ → E) (k : ℕ) :
    secondDiff τ (c • u) k = c • secondDiff τ u k := by
  simp only [secondDiff, Pi.smul_apply, two_nsmul]; module

@[simp] theorem taylorStepOne_zero (φ₀ φ₁ φ₂ : E) : taylorStepOne 0 φ₀ φ₁ φ₂ = φ₀ := by
  simp [taylorStepOne]

/-- Submodule closure of `forwardDiff`. -/
theorem forwardDiff_mem {S : Submodule ℝ E} {τ : ℝ} {u : ℕ → E} {k : ℕ}
    (h1 : u (k + 1) ∈ S) (h0 : u k ∈ S) : forwardDiff τ u k ∈ S :=
  S.smul_mem τ⁻¹ (S.sub_mem h1 h0)

/-- Submodule closure of `centralDiff`. -/
theorem centralDiff_mem {S : Submodule ℝ E} {τ : ℝ} {u : ℕ → E} {k : ℕ}
    (hp : u (k + 1) ∈ S) (hm : u (k - 1) ∈ S) : centralDiff τ u k ∈ S :=
  S.smul_mem (2 * τ)⁻¹ (S.sub_mem hp hm)

/-- Submodule closure of `symAvg`. -/
theorem symAvg_mem {S : Submodule ℝ E} {u : ℕ → E} {k : ℕ}
    (hp : u (k + 1) ∈ S) (hm : u (k - 1) ∈ S) : symAvg u k ∈ S :=
  S.smul_mem (2 : ℝ)⁻¹ (S.add_mem hp hm)

/-- Submodule closure of `secondDiff`. -/
theorem secondDiff_mem {S : Submodule ℝ E} {τ : ℝ} {u : ℕ → E} {k : ℕ}
    (hp : u (k + 1) ∈ S) (h0 : u k ∈ S) (hm : u (k - 1) ∈ S) : secondDiff τ u k ∈ S :=
  S.smul_mem (τ ^ 2)⁻¹ (S.add_mem (S.sub_mem hp (S.nsmul_mem h0 2)) hm)

/-- Submodule closure of `taylorStepOne`. -/
theorem taylorStepOne_mem {S : Submodule ℝ E} {τ : ℝ} {φ₀ φ₁ φ₂ : E}
    (h0 : φ₀ ∈ S) (h1 : φ₁ ∈ S) (h2 : φ₂ ∈ S) : taylorStepOne τ φ₀ φ₁ φ₂ ∈ S :=
  S.add_mem (S.add_mem h0 (S.smul_mem τ h1)) (S.smul_mem (τ ^ 2 / 2) h2)

/-- Step increment reconstruction $u_{k+1} - u_k = \tau \cdot (\Delta u_k / \tau)$. -/
theorem sub_eq_smul_forwardDiff {τ : ℝ} (hτ : τ ≠ 0) (u : ℕ → E) (k : ℕ) :
    u (k + 1) - u k = τ • forwardDiff τ u k := by rw [forwardDiff_def, smul_inv_smul₀ hτ]

/-- Two-step increment reconstruction $u_{k+1} - u_{k-1} = (2\tau) \cdot \delta u_k$. -/
theorem sub_two_eq_smul_centralDiff {τ : ℝ} (hτ : τ ≠ 0) (u : ℕ → E) (k : ℕ) :
    u (k + 1) - u (k - 1) = (2 * τ) • centralDiff τ u k := by
  rw [centralDiff_def, smul_inv_smul₀ (mul_ne_zero two_ne_zero hτ)]

/-- Central difference as the average of adjacent forward differences:
$\delta u_k = \frac{1}{2}(\Delta u_k / \tau + \Delta u_{k-1} / \tau)$ for $\tau \neq 0$ and
$k \ge 1$. -/
theorem centralDiff_eq_half_add_forwardDiff {τ : ℝ} (hτ : τ ≠ 0) (u : ℕ → E) {k : ℕ}
    (hk : 1 ≤ k) :
    centralDiff τ u k = (2 : ℝ)⁻¹ • (forwardDiff τ u k + forwardDiff τ u (k - 1)) := by
  have hsplit : u (k + 1) - u (k - 1) = (u (k + 1) - u k) + (u k - u (k - 1)) := by abel
  have hpred : u k - u (k - 1) = τ • forwardDiff τ u (k - 1) := by
    simpa [Nat.sub_add_cancel hk] using sub_eq_smul_forwardDiff hτ u (k - 1)
  rw [centralDiff_def, hsplit, sub_eq_smul_forwardDiff hτ u k, hpred, ← smul_add, smul_smul,
    mul_inv, mul_assoc, inv_mul_cancel₀ hτ, mul_one]

end ModuleOps

/-- Triangle-inequality bound $\|\delta u_k\| \le \frac{1}{2}(\|\Delta u_k/\tau\| +
\|\Delta u_{k-1}/\tau\|)$. -/
theorem norm_centralDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) (u : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    ‖centralDiff τ u k‖ ≤ (2 : ℝ)⁻¹ * (‖forwardDiff τ u k‖ + ‖forwardDiff τ u (k - 1)‖) := by
  rw [centralDiff_eq_half_add_forwardDiff hτ.ne' u hk, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

section InnerIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete kinetic-energy telescoping identity:
$\langle \Delta^2 u_{k-1}/\tau^2,\, u_{k+1} - u_{k-1}\rangle =
\|\Delta u_k/\tau\|^2 - \|\Delta u_{k-1}/\tau\|^2$ for $\tau \neq 0$ and $k \ge 1$. -/
theorem inner_secondDiff_sub {τ : ℝ} (hτ : τ ≠ 0) (u : ℕ → H) {k : ℕ} (hk : 1 ≤ k) :
    ⟪secondDiff τ u k, u (k + 1) - u (k - 1)⟫_ℝ =
      ‖forwardDiff τ u k‖ ^ 2 - ‖forwardDiff τ u (k - 1)‖ ^ 2 := by
  let dp := forwardDiff τ u k; let dm := forwardDiff τ u (k - 1)
  have h_pos : u (k + 1) - u k = τ • dp := sub_eq_smul_forwardDiff hτ u k
  have h_neg : u k - u (k - 1) = τ • dm := by
    simpa [dm, Nat.sub_add_cancel hk] using sub_eq_smul_forwardDiff hτ u (k - 1)
  have h2 : u (k + 1) - 2 • u k + u (k - 1) = τ • (dp - dm) := by
    rw [smul_sub, ← h_pos, ← h_neg, two_nsmul]; abel
  have h1 : u (k + 1) - u (k - 1) = τ • (dp + dm) := by rw [smul_add, ← h_pos, ← h_neg]; abel
  have hsec : secondDiff τ u k = τ⁻¹ • (dp - dm) := by
    rw [secondDiff_def, h2, smul_smul, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hτ, mul_one]
  rw [hsec, h1, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hτ,
    one_mul, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm dm dp]; ring

/-- Polarization identity for a symmetric unbounded operator $T$:
$\langle T(\frac{u + v}{2}),\, u - v\rangle = \frac{1}{2}(\langle u, Tu\rangle -
\langle v, Tv\rangle)$. -/
theorem inner_apply_half_add_sub {T : H →ₗ.[ℝ] H} (hT : T.IsFormalAdjoint T)
    (u v : T.domain) :
    ⟪T ⟨(2 : ℝ)⁻¹ • ((u : H) + (v : H)),
        T.domain.smul_mem (2 : ℝ)⁻¹ (T.domain.add_mem u.2 v.2)⟩,
      (u : H) - (v : H)⟫_ℝ = (2 : ℝ)⁻¹ * (⟪(u : H), T u⟫_ℝ - ⟪(v : H), T v⟫_ℝ) := by
  have hsub : (⟨(2 : ℝ)⁻¹ • ((u : H) + (v : H)),
      T.domain.smul_mem (2 : ℝ)⁻¹ (T.domain.add_mem u.2 v.2)⟩ : T.domain) =
      (2 : ℝ)⁻¹ • (u + v) := Subtype.ext rfl
  rw [hsub, T.map_smul, T.map_add, real_inner_smul_left, inner_add_left, inner_sub_right,
    inner_sub_right, hT u v, real_inner_comm (T v) (u : H), real_inner_comm (T u) (u : H),
    real_inner_comm (T v) (v : H)]; ring

/-- Damping inner-product identity:
$\langle B(\delta u_k),\, u_{k+1} - u_{k-1}\rangle = 2\tau \|B^{1/2}(\delta u_k)\|^2$. -/
theorem inner_apply_centralDiff_sub [CompleteSpace H] {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {τ : ℝ} (hτ : τ ≠ 0)
    {u : ℕ → H} {k : ℕ} (hp : u (k + 1) ∈ B.domain) (hm : u (k - 1) ∈ B.domain) :
    ⟪B ⟨centralDiff τ u k, centralDiff_mem hp hm⟩, u (k + 1) - u (k - 1)⟫_ℝ =
      2 * τ * ‖B.posRpow (1 / 2) ⟨centralDiff τ u k,
        B.domain_le_posRpow_half hB hmB_pos hmB (centralDiff_mem hp hm)⟩‖ ^ 2 := by
  rw [sub_two_eq_smul_centralDiff hτ u k, real_inner_smul_right, real_inner_comm,
    ← B.norm_sq_posRpow_half hB hmB_pos hmB ⟨centralDiff τ u k, centralDiff_mem hp hm⟩]

end InnerIdentities

end DiscreteOperators

/-! ### 2. Continuous Cauchy Problem and Semi-Discrete Three-Layer Scheme -/

section ProblemDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Classical Krein solution of the abstract J. M. Ball Cauchy problem on $[0, \bar{t}]$,
requiring $u \in C^2([0, \bar{t}], H)$, $u(t), u'(t) \in D(B)$ with $B u, B u'$ continuous,
initial data $(u(0), u'(0)) = (\varphi_0, \varphi_1)$, and pointwise satisfaction of the
nonlinear second-order operator evolution equation on $[0, \bar{t}]$. -/
def IsBallCauchySolution (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ t_bar : ℝ) (φ₀ φ₁ : H) (f u : ℝ → H) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 t_bar) ∧
    ∃ (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
      (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
      (huA : ∀ t ∈ Icc 0 t_bar, u t ∈ A.domain)
      (huAh : ∀ t ∈ Icc 0 t_bar, u t ∈ (A.posRpow (1 / 2)).domain)
      (huC : ∀ t ∈ Icc 0 t_bar, u t ∈ C.domain),
      ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0) (Icc 0 t_bar) ∧
      ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
          B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ else 0) (Icc 0 t_bar) ∧
      (u 0 = φ₀ ∧ derivWithin u (Icc 0 t_bar) 0 = φ₁) ∧
      let ζ : ℝ → ℝ := fun s ↦
        if hs : s ∈ Icc 0 t_bar then ‖A.posRpow (1 / 2) ⟨u s, huAh s hs⟩‖ ^ 2 else 0
      ∀ (t : ℝ) (ht : t ∈ Icc 0 t_bar),
        iteratedDerivWithin 2 u (Icc 0 t_bar) t +
          a₁ • B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ + a₂ • B ⟨u t, huB t ht⟩ +
          ψ₁ (ζ t) • A ⟨u t, huA t ht⟩ + derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) t • A ⟨u t, huA t ht⟩ +
          ψ₃ (‖u t‖ ^ 2) • u t + C ⟨u t, huC t ht⟩ + N (derivWithin u (Icc 0 t_bar) t) +
          M (u t) = f t

/-- Definitional unfolding of `IsBallCauchySolution`. -/
theorem isBallCauchySolution_def (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ t_bar : ℝ) (φ₀ φ₁ : H) (f u : ℝ → H) :
    IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u ↔
      ContDiffOn ℝ 2 u (Icc 0 t_bar) ∧
        ∃ (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
          (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
          (huA : ∀ t ∈ Icc 0 t_bar, u t ∈ A.domain)
          (huAh : ∀ t ∈ Icc 0 t_bar, u t ∈ (A.posRpow (1 / 2)).domain)
          (huC : ∀ t ∈ Icc 0 t_bar, u t ∈ C.domain),
          ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0)
            (Icc 0 t_bar) ∧
          ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
              B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ else 0) (Icc 0 t_bar) ∧
          (u 0 = φ₀ ∧ derivWithin u (Icc 0 t_bar) 0 = φ₁) ∧
          let ζ : ℝ → ℝ := fun s ↦
            if hs : s ∈ Icc 0 t_bar then ‖A.posRpow (1 / 2) ⟨u s, huAh s hs⟩‖ ^ 2 else 0
          ∀ (t : ℝ) (ht : t ∈ Icc 0 t_bar),
            iteratedDerivWithin 2 u (Icc 0 t_bar) t +
              a₁ • B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ + a₂ • B ⟨u t, huB t ht⟩ +
              ψ₁ (ζ t) • A ⟨u t, huA t ht⟩ +
              derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) t • A ⟨u t, huA t ht⟩ +
              ψ₃ (‖u t‖ ^ 2) • u t + C ⟨u t, huC t ht⟩ + N (derivWithin u (Icc 0 t_bar) t) +
              M (u t) = f t := by rfl

namespace IsBallCauchySolution

variable {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
  {a₁ a₂ t_bar : ℝ} {φ₀ φ₁ : H} {f u : ℝ → H}

/-- $C^2([0, \bar{t}], H)$ regularity of a Cauchy solution. -/
theorem contDiffOn (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) :
    ContDiffOn ℝ 2 u (Icc 0 t_bar) := h.1

/-- Membership $u(t) \in D(B)$ on $[0, \bar{t}]$. -/
theorem mem_domain_B (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) : u t ∈ B.domain := by obtain ⟨huB, -⟩ := h.2; exact huB t ht

/-- Membership $u'(t) \in D(B)$ on $[0, \bar{t}]$. -/
theorem derivWithin_mem_domain_B (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) : derivWithin u (Icc 0 t_bar) t ∈ B.domain := by
  obtain ⟨_, hu'B, -⟩ := h.2; exact hu'B t ht

/-- Membership $u(t) \in D(A)$ on $[0, \bar{t}]$. -/
theorem mem_domain_A (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) : u t ∈ A.domain := by
  obtain ⟨_, _, huA, -⟩ := h.2; exact huA t ht

/-- Membership $u(t) \in D(A^{1/2})$ on $[0, \bar{t}]$. -/
theorem mem_posRpow_half_A (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) : u t ∈ (A.posRpow (1 / 2)).domain := by
  obtain ⟨_, _, _, huAh, -⟩ := h.2; exact huAh t ht

/-- Membership $u(t) \in D(C)$ on $[0, \bar{t}]$. -/
theorem mem_domain_C (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    {t : ℝ} (ht : t ∈ Icc 0 t_bar) : u t ∈ C.domain := by
  obtain ⟨_, _, _, _, huC, -⟩ := h.2; exact huC t ht

/-- Continuity of $t \mapsto B u(t)$ on $[0, \bar{t}]$. -/
theorem continuousOn_apply_B (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0) (Icc 0 t_bar) := by
  obtain ⟨_, _, _, _, _, hcB, -⟩ := h.2; exact hcB

/-- Continuity of $t \mapsto B u'(t)$ on $[0, \bar{t}]$. -/
theorem continuousOn_apply_B_derivWithin
    (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain) :
    ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ else 0) (Icc 0 t_bar) := by
  obtain ⟨_, _, _, _, _, _, hcB', -⟩ := h.2; exact hcB'

/-- Initial displacement condition $u(0) = \varphi_0$. -/
theorem init_zero (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) : u 0 = φ₀ :=
  by obtain ⟨_, _, _, _, _, _, _, ⟨h0, _⟩, -⟩ := h.2; exact h0

/-- Initial velocity condition $u'(0) = \varphi_1$. -/
theorem init_deriv (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u) :
    derivWithin u (Icc 0 t_bar) 0 = φ₁ := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, h1⟩, -⟩ := h.2; exact h1

/-- Pointwise satisfaction of the continuous evolution equation at $t \in [0, \bar{t}]$. -/
theorem pde_eq (h : IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u)
    (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
    (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
    (huA : ∀ t ∈ Icc 0 t_bar, u t ∈ A.domain)
    (huAh : ∀ t ∈ Icc 0 t_bar, u t ∈ (A.posRpow (1 / 2)).domain)
    (huC : ∀ t ∈ Icc 0 t_bar, u t ∈ C.domain) {t : ℝ} (ht : t ∈ Icc 0 t_bar) :
    let ζ : ℝ → ℝ := fun s ↦
      if hs : s ∈ Icc 0 t_bar then ‖A.posRpow (1 / 2) ⟨u s, huAh s hs⟩‖ ^ 2 else 0
    iteratedDerivWithin 2 u (Icc 0 t_bar) t +
      a₁ • B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ + a₂ • B ⟨u t, huB t ht⟩ +
      ψ₁ (ζ t) • A ⟨u t, huA t ht⟩ + derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) t • A ⟨u t, huA t ht⟩ +
      ψ₃ (‖u t‖ ^ 2) • u t + C ⟨u t, huC t ht⟩ + N (derivWithin u (Icc 0 t_bar) t) +
      M (u t) = f t := by obtain ⟨_, _, _, _, _, _, _, _, hpde⟩ := h.2; exact hpde t ht

/-- Constructor for `IsBallCauchySolution` from `B.domain` membership under the standard domain
hierarchy `B.domain ≤ A.domain ≤ C.domain` and coercive self-adjointness of `A`. -/
theorem of_mem_domain_B (hdom_BA : B.domain ≤ A.domain) (hdom_AC : A.domain ≤ C.domain)
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hu_cd : ContDiffOn ℝ 2 u (Icc 0 t_bar)) (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
    (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
    (hcB : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0)
      (Icc 0 t_bar))
    (hcB' : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ else 0) (Icc 0 t_bar))
    (h0 : u 0 = φ₀) (h1 : derivWithin u (Icc 0 t_bar) 0 = φ₁)
    (hpde : let ζ : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 t_bar then
        ‖A.posRpow (1 / 2) ⟨u s, A.domain_le_posRpow_half hA hmA_pos hmA (hdom_BA (huB s hs))⟩‖ ^ 2
        else 0
      ∀ (t : ℝ) (ht : t ∈ Icc 0 t_bar),
        iteratedDerivWithin 2 u (Icc 0 t_bar) t +
          a₁ • B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ + a₂ • B ⟨u t, huB t ht⟩ +
          ψ₁ (ζ t) • A ⟨u t, hdom_BA (huB t ht)⟩ +
          derivWithin (ψ₂ ∘ ζ) (Icc 0 t_bar) t • A ⟨u t, hdom_BA (huB t ht)⟩ +
          ψ₃ (‖u t‖ ^ 2) • u t + C ⟨u t, hdom_AC (hdom_BA (huB t ht))⟩ +
          N (derivWithin u (Icc 0 t_bar) t) + M (u t) = f t) :
    IsBallCauchySolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ t_bar φ₀ φ₁ f u :=
  ⟨hu_cd, huB, hu'B, fun t ht ↦ hdom_BA (huB t ht),
    fun t ht ↦ A.domain_le_posRpow_half hA hmA_pos hmA (hdom_BA (huB t ht)),
    fun t ht ↦ hdom_AC (hdom_BA (huB t ht)), hcB, hcB', ⟨h0, h1⟩, hpde⟩

end IsBallCauchySolution

/-- Solution of the three-layer symmetric semi-discrete scheme on steps $k = 1, \ldots, n - 1$,
with integral-mean approximations for $\psi_1(\|A^{1/2} u\|^2)$ and $\psi_3(\|u\|^2)$ and
centered divided difference for $\psi_2(\|A^{1/2} u\|^2)$. -/
def IsBallDiscreteSolution (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (n : ℕ) (u f : ℕ → H) : Prop :=
  ∃ (huB : ∀ k ≤ n, u k ∈ B.domain) (huA : ∀ k ≤ n, u k ∈ A.domain)
    (huAh : ∀ k ≤ n, u k ∈ (A.posRpow (1 / 2)).domain) (huC : ∀ k ≤ n, u k ∈ C.domain),
    ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
      let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, huAh j hj⟩‖ ^ 2
      let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
      let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
      let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
      secondDiff τ u k +
        a₁ • B ⟨centralDiff τ u k,
          centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
        a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
        a₁k • A ⟨symAvg u k, symAvg_mem (huA (k + 1) (by omega)) (huA (k - 1) (by omega))⟩ +
        dk • A ⟨symAvg u k, symAvg_mem (huA (k + 1) (by omega)) (huA (k - 1) (by omega))⟩ +
        a₃k • symAvg u k + C ⟨u k, huC k (by omega)⟩ + N (centralDiff τ u k) + M (u k) = f k

/-- Definitional unfolding of `IsBallDiscreteSolution`. -/
theorem isBallDiscreteSolution_def (A B C : H →ₗ.[ℝ] H) (N : H →L[ℝ] H) (M : H → H)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℝ) (a₁ a₂ τ : ℝ) (n : ℕ) (u f : ℕ → H) :
    IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f ↔
      ∃ (huB : ∀ k ≤ n, u k ∈ B.domain) (huA : ∀ k ≤ n, u k ∈ A.domain)
        (huAh : ∀ k ≤ n, u k ∈ (A.posRpow (1 / 2)).domain) (huC : ∀ k ≤ n, u k ∈ C.domain),
        ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
          let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, huAh j hj⟩‖ ^ 2
          let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
          let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
          let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
          secondDiff τ u k +
            a₁ • B ⟨centralDiff τ u k,
              centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
            a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
            a₁k • A ⟨symAvg u k, symAvg_mem (huA (k + 1) (by omega)) (huA (k - 1) (by omega))⟩ +
            dk • A ⟨symAvg u k, symAvg_mem (huA (k + 1) (by omega)) (huA (k - 1) (by omega))⟩ +
            a₃k • symAvg u k + C ⟨u k, huC k (by omega)⟩ + N (centralDiff τ u k) + M (u k) = f k :=
  by rfl

namespace IsBallDiscreteSolution

variable {A B C : H →ₗ.[ℝ] H} {N : H →L[ℝ] H} {M : H → H} {ψ₁ ψ₂ ψ₃ : ℝ → ℝ}
  {a₁ a₂ τ : ℝ} {n : ℕ} {u f : ℕ → H}

/-- Membership $u_k \in D(B)$ for $k \le n$. -/
theorem mem_domain_B (h : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    {k : ℕ} (hk : k ≤ n) : u k ∈ B.domain := by obtain ⟨huB, -⟩ := h; exact huB k hk

/-- Membership $u_k \in D(A)$ for $k \le n$. -/
theorem mem_domain_A (h : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    {k : ℕ} (hk : k ≤ n) : u k ∈ A.domain := by obtain ⟨_, huA, -⟩ := h; exact huA k hk

/-- Membership $u_k \in D(B^{1/2})$ for $k \le n$ when $B$ is coercive self-adjoint. -/
theorem mem_posRpow_half_B (h : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {k : ℕ} (hk : k ≤ n) : u k ∈ (B.posRpow (1 / 2)).domain :=
  B.domain_le_posRpow_half hB hmB_pos hmB (h.mem_domain_B hk)

/-- Membership $u_k \in D(A^{1/2})$ for $k \le n$. -/
theorem mem_posRpow_half_A (h : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    {k : ℕ} (hk : k ≤ n) : u k ∈ (A.posRpow (1 / 2)).domain := by
  obtain ⟨_, _, huAh, -⟩ := h; exact huAh k hk

/-- Membership $u_k \in D(C)$ for $k \le n$. -/
theorem mem_domain_C (h : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    {k : ℕ} (hk : k ≤ n) : u k ∈ C.domain := by obtain ⟨_, _, _, huC, -⟩ := h; exact huC k hk

/-- Discrete three-layer step equation at step $1 \le k \le n - 1$. -/
theorem step_eq (h : IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f)
    (huB : ∀ j ≤ n, u j ∈ B.domain) (huA : ∀ j ≤ n, u j ∈ A.domain)
    (huAh : ∀ j ≤ n, u j ∈ (A.posRpow (1 / 2)).domain) (huC : ∀ j ≤ n, u j ∈ C.domain)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    let γ : ∀ j ≤ n, ℝ := fun j hj ↦ ‖A.posRpow (1 / 2) ⟨u j, huAh j hj⟩‖ ^ 2
    let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
    let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
    let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
    secondDiff τ u k +
      a₁ • B ⟨centralDiff τ u k,
        centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
      a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
      a₁k • A ⟨symAvg u k, symAvg_mem (huA (k + 1) (by omega)) (huA (k - 1) (by omega))⟩ +
      dk • A ⟨symAvg u k, symAvg_mem (huA (k + 1) (by omega)) (huA (k - 1) (by omega))⟩ +
      a₃k • symAvg u k + C ⟨u k, huC k (by omega)⟩ + N (centralDiff τ u k) + M (u k) = f k := by
  obtain ⟨_, _, _, _, hstep⟩ := h; exact hstep k hk₁ hk₂

/-- Constructor for `IsBallDiscreteSolution` from `B.domain` membership under the standard domain
hierarchy `B.domain ≤ A.domain ≤ C.domain` and coercive self-adjointness of `A`. -/
theorem of_mem_domain_B (hdom_BA : B.domain ≤ A.domain) (hdom_AC : A.domain ≤ C.domain)
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (huB : ∀ k ≤ n, u k ∈ B.domain)
    (hstep : ∀ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1),
      let γ : ∀ j ≤ n, ℝ := fun j hj ↦
        ‖A.posRpow (1 / 2) ⟨u j, A.domain_le_posRpow_half hA hmA_pos hmA (hdom_BA (huB j hj))⟩‖ ^ 2
      let a₁k : ℝ := integralMean ψ₁ (γ (k - 1) (by omega)) (γ (k + 1) (by omega))
      let dk : ℝ := (ψ₂ (γ (k + 1) (by omega)) - ψ₂ (γ (k - 1) (by omega))) / (2 * τ)
      let a₃k : ℝ := integralMean ψ₃ (‖u (k - 1)‖ ^ 2) (‖u (k + 1)‖ ^ 2)
      secondDiff τ u k +
        a₁ • B ⟨centralDiff τ u k,
          centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
        a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
        a₁k • A ⟨symAvg u k,
          symAvg_mem (hdom_BA (huB (k + 1) (by omega))) (hdom_BA (huB (k - 1) (by omega)))⟩ +
        dk • A ⟨symAvg u k,
          symAvg_mem (hdom_BA (huB (k + 1) (by omega))) (hdom_BA (huB (k - 1) (by omega)))⟩ +
        a₃k • symAvg u k + C ⟨u k, hdom_AC (hdom_BA (huB k (by omega)))⟩ +
        N (centralDiff τ u k) + M (u k) = f k) :
    IsBallDiscreteSolution A B C N M ψ₁ ψ₂ ψ₃ a₁ a₂ τ n u f :=
  ⟨huB, fun k hk ↦ hdom_BA (huB k hk),
    fun k hk ↦ A.domain_le_posRpow_half hA hmA_pos hmA (hdom_BA (huB k hk)),
    fun k hk ↦ hdom_AC (hdom_BA (huB k hk)), hstep⟩

end IsBallDiscreteSolution

end ProblemDefinitions

/-! ### 3. Remarks 1.1 & 2.2 and Self-Adjoint Bochner Differentiation on `[0, t_bar]` -/

section RemarksAndBochner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under the quadratic form bound `‖A u‖² ≤ b₀² ⟪u, B u⟫` on `D(B) ⊆ D(A)`,
`‖A u‖ ≤ b₀ ‖B^{1/2} u‖` for all `u ∈ D(B)`. -/
theorem norm_apply_le_mul_norm_posRpow_half_of_mem_domain {A B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ)
    (u : B.domain) :
    ‖A ⟨(u : H), hdom u.2⟩‖ ≤
      b₀ * ‖B.posRpow (1 / 2) ⟨(u : H), B.domain_le_posRpow_half hB hmB_pos hmB u.2⟩‖ := by
  have hsq := hbound u
  rw [← B.norm_sq_posRpow_half hB hmB_pos hmB u, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Domain inclusion `D(B^{1/2}) ⊆ D(A)` for self-adjoint `A` and coercive self-adjoint `B`
satisfying `‖A u‖² ≤ b₀² ⟪u, B u⟫` on `D(B) ⊆ D(A)`. -/
theorem posRpow_half_domain_le_of_isSelfAdjoint {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ) :
    (B.posRpow (1 / 2)).domain ≤ A.domain :=
  B.posRpow_half_domain_le_of_sq_le_inner hB hmB_pos hmB hA.isClosed hdom hbound

/-- Extending the quadratic form bound across the Kato core `D(B)` of `B^{1/2}` yields
`‖A u‖ ≤ b₀ ‖B^{1/2} u‖` for all `u ∈ D(B^{1/2})`. -/
theorem norm_apply_le_posRpow_half_of_isSelfAdjoint {A B : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ)
    (u : (B.posRpow (1 / 2)).domain) :
    ‖A ⟨(u : H),
        posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom hbound u.2⟩‖ ≤
      b₀ * ‖B.posRpow (1 / 2) u‖ :=
  B.norm_apply_le_posRpow_half_of_sq_le_inner hB hmB_pos hmB hA.isClosed hdom hb₀ hbound u

/-- For coercive self-adjoint `A` with lower bound `mA > 0`,
`‖A^{1/2} u‖ ≤ (1 / √mA) ‖A u‖` for every `u ∈ D(A)`. -/
theorem norm_posRpow_half_le_one_div_sqrt_mul_norm {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA) (u : A.domain) :
    ‖A.posRpow (1 / 2) ⟨(u : H), A.domain_le_posRpow_half hA hmA_pos hmA u.2⟩‖ ≤
      (1 / Real.sqrt mA) * ‖A u‖ := by
  have heq1 := A.posRpow_one_eq_self hA hmA_pos hmA
  have hu1 : (u : H) ∈ (A.posRpow 1).domain := by
    rw [A.posRpow_one_domain hA hmA_pos hmA]; exact u.2
  have h1_val : A.posRpow 1 ⟨(u : H), hu1⟩ = A u := pmap_congr_fun heq1 hu1 u.2
  have hstep := A.norm_posRpow_le_of_le hA hmA_pos hmA (q := 1 / 2) (p := 1) (by norm_num)
    ⟨(u : H), hu1⟩
  have hexp : mA ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt mA := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hmA_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  rwa [hexp, h1_val] at hstep

/-- Combined fractional-power bound `‖A^{1/2} u‖ ≤ (b₀ / √mA) ‖B^{1/2} u‖` for every
`u ∈ D(B^{1/2})`. -/
theorem norm_posRpow_half_le_div_sqrt_mul_posRpow_half {A B : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    (hdom : B.domain ≤ A.domain) {b₀ : ℝ} (hb₀ : 0 ≤ b₀)
    (hbound : ∀ u : B.domain, ‖A ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(u : H), B u⟫_ℝ)
    (u : (B.posRpow (1 / 2)).domain) :
    ‖A.posRpow (1 / 2) ⟨(u : H), A.domain_le_posRpow_half hA hmA_pos hmA
        (posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom hbound u.2)⟩‖ ≤
      (b₀ / Real.sqrt mA) * ‖B.posRpow (1 / 2) u‖ := by
  let uA : A.domain :=
    ⟨(u : H), posRpow_half_domain_le_of_isSelfAdjoint hA hB hmB_pos hmB hdom hbound u.2⟩
  exact (norm_posRpow_half_le_one_div_sqrt_mul_norm hA hmA_pos hmA uA).trans
    ((mul_le_mul_of_nonneg_left
      (norm_apply_le_posRpow_half_of_isSelfAdjoint hA hB hmB_pos hmB hdom hb₀ hbound u)
      (by positivity)).trans_eq (by ring))

/-- **Bochner differentiation through a self-adjoint unbounded operator on `[0, t_bar]`:** if
$T$ is self-adjoint, $g \in C^1([0, \bar{t}], H)$ takes values in $D(T)$ with $g'(t) \in D(T)$, and
$t \mapsto T(g'(t))$ is continuous on $[0, \bar{t}]$, then $t \mapsto T(g(t))$ is
$C^1([0, \bar{t}], H)$ with derivative $T(g'(t))$ everywhere on $[0, \bar{t}]$. -/
theorem hasDerivWithinAt_apply_of_isSelfAdjoint {T : H →ₗ.[ℝ] H} (hT : IsSelfAdjoint T)
    {t_bar : ℝ} (ht_bar : 0 < t_bar) {g : ℝ → H} (hg_cd : ContDiffOn ℝ 1 g (Icc 0 t_bar))
    (hg : ∀ t ∈ Icc 0 t_bar, g t ∈ T.domain)
    (hg' : ∀ t ∈ Icc 0 t_bar, derivWithin g (Icc 0 t_bar) t ∈ T.domain)
    (hTg'_cont : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
        T ⟨derivWithin g (Icc 0 t_bar) t, hg' t ht⟩ else 0) (Icc 0 t_bar)) :
    let Tg : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then T ⟨g t, hg t ht⟩ else 0
    let Tg' : ℝ → H := fun t ↦
      if ht : t ∈ Icc 0 t_bar then T ⟨derivWithin g (Icc 0 t_bar) t, hg' t ht⟩ else 0
    ContDiffOn ℝ 1 Tg (Icc 0 t_bar) ∧
      (∀ t ∈ Icc 0 t_bar, HasDerivWithinAt Tg (Tg' t) (Icc 0 t_bar) t) ∧
      EqOn (derivWithin Tg (Icc 0 t_bar)) Tg' (Icc 0 t_bar) := by
  intro Tg Tg'
  have hu : UniqueDiffOn ℝ (Icc 0 t_bar) := uniqueDiffOn_Icc ht_bar
  have h0 : (0 : ℝ) ∈ Icc 0 t_bar := ⟨le_rfl, ht_bar.le⟩
  have hint_eq : ∀ t ∈ Icc 0 t_bar, Tg t = Tg 0 + ∫ s in (0 : ℝ)..t, Tg' s := by
    intro t ht
    have h_int_Tg' : IntervalIntegrable Tg' volume 0 t :=
      (hTg'_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    let v : H := Tg t - Tg 0 - ∫ s in (0 : ℝ)..t, Tg' s
    have hv_orth : ∀ y ∈ (T.domain : Set H), ⟪y, v⟫_ℝ = 0 := by
      intro y hy
      let η : T.domain := ⟨y, hy⟩
      let φ : H →L[ℝ] ℝ := innerSL ℝ y
      let ψ : H →L[ℝ] ℝ := innerSL ℝ (T η)
      have hsym_g : ∀ s (hs : s ∈ Icc 0 t_bar), φ (Tg s) = ψ (g s) := fun s hs ↦ by
        simp only [φ, ψ, Tg, innerSL_apply_apply, hs, ↓reduceDIte]
        rw [real_inner_comm _ y, hT.isFormalAdjoint ⟨g s, hg s hs⟩ η, real_inner_comm]
      have hsym_g' : ∀ s ∈ Icc 0 t, φ (Tg' s) = ψ (derivWithin g (Icc 0 t_bar) s) := fun s hs ↦ by
        have hsI : s ∈ Icc 0 t_bar := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [φ, ψ, Tg', innerSL_apply_apply, hsI, ↓reduceDIte]
        rw [real_inner_comm _ y,
          hT.isFormalAdjoint ⟨derivWithin g (Icc 0 t_bar) s, hg' s hsI⟩ η, real_inner_comm]
      have hftc_ψ : ∫ s in (0 : ℝ)..t, ψ (derivWithin g (Icc 0 t_bar) s) = ψ (g t) - ψ (g 0) := by
        rcases ht.1.eq_or_lt with rfl | _
        · simp
        · have hcont_g' := hg_cd.continuousOn_derivWithin hu le_rfl
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            ((ψ.contDiff.comp_contDiffOn hg_cd).continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
            (fun s hs ↦ ?_)
            ((ψ.continuous.comp_continuousOn (hcont_g'.mono
              (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable_of_Icc ht.1)
          have hs_in : s ∈ Ioo 0 t_bar := ⟨hs.1, hs.2.trans_le ht.2⟩
          have hdg : HasDerivAt g (derivWithin g (Icc 0 t_bar) s) s := by
            simpa [iteratedDerivWithin_one] using
              hg_cd.hasDerivAt_iteratedDerivWithin (k := 0) (by norm_num)
                (Icc_mem_nhds hs_in.1 hs_in.2)
          exact ψ.hasFDerivAt.comp_hasDerivAt s hdg
      have hint_φ : φ (∫ s in (0 : ℝ)..t, Tg' s) =
          ∫ s in (0 : ℝ)..t, ψ (derivWithin g (Icc 0 t_bar) s) := by
        rw [← φ.intervalIntegral_comp_comm h_int_Tg']
        exact intervalIntegral.integral_congr (by rw [uIcc_of_le ht.1]; exact hsym_g')
      have hcalc : φ v = 0 := by
        dsimp only [v]
        rw [_root_.map_sub, _root_.map_sub, hint_φ, hftc_ψ, hsym_g t ht, hsym_g 0 h0, sub_self]
      simpa [φ, innerSL_apply_apply] using hcalc
    have hclosed : _root_.IsClosed {w : H | ⟪w, v⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have huniv : _root_.closure (T.domain : Set H) ⊆ {w : H | ⟪w, v⟫_ℝ = 0} :=
      hclosed.closure_subset_iff.mpr hv_orth
    rw [hT.dense_domain.closure_eq] at huniv
    have hv0 : v = 0 := inner_self_eq_zero.mp (huniv (mem_univ v))
    calc
      Tg t = v + (Tg 0 + ∫ s in (0 : ℝ)..t, Tg' s) := by dsimp [v]; abel
      _ = Tg 0 + ∫ s in (0 : ℝ)..t, Tg' s := by rw [hv0, zero_add]
  have hd : ∀ t ∈ Icc 0 t_bar, HasDerivWithinAt Tg (Tg' t) (Icc 0 t_bar) t := fun t ht ↦ by
    have ht_fact : Fact (t ∈ Icc 0 t_bar) := ⟨ht⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right
      ((hTg'_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (hTg'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hTg'_cont.continuousWithinAt ht)).const_add (Tg 0)).congr
      (fun s hs ↦ hint_eq s hs) (hint_eq t ht)
  have hderiv : EqOn (derivWithin Tg (Icc 0 t_bar)) Tg' (Icc 0 t_bar) := fun t ht ↦
    (hd t ht).derivWithin (hu t ht)
  have hcd : ContDiffOn ℝ 1 Tg (Icc 0 t_bar) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
    exact ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hTg'_cont.congr hderiv)⟩
  exact ⟨hcd, hd, hderiv⟩

/-- Second-order Bochner differentiation through a self-adjoint operator $T$ on $[0, \bar{t}]$:
if $u \in C^2([0, \bar{t}], H)$ satisfies $u(t), u'(t), u''(t) \in D(T)$ and $t \mapsto T u''(t)$
is continuous on $[0, \bar{t}]$, then $t \mapsto T u(t)$ is $C^2([0, \bar{t}], H)$ with first and
second derivatives $T u'(t)$ and $T u''(t)$. -/
theorem contDiffOn_two_apply_of_isSelfAdjoint {T : H →ₗ.[ℝ] H} (hT : IsSelfAdjoint T)
    {t_bar : ℝ} (ht_bar : 0 < t_bar) {u : ℝ → H} (hu : ContDiffOn ℝ 2 u (Icc 0 t_bar))
    (huT : ∀ t ∈ Icc 0 t_bar, u t ∈ T.domain)
    (hu'T : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ T.domain)
    (hu''T : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ T.domain)
    (hTu''_cont : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
        T ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''T t ht⟩ else 0) (Icc 0 t_bar)) :
    let Tu : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then T ⟨u t, huT t ht⟩ else 0
    let Tu' : ℝ → H := fun t ↦
      if ht : t ∈ Icc 0 t_bar then T ⟨derivWithin u (Icc 0 t_bar) t, hu'T t ht⟩ else 0
    let Tu'' : ℝ → H := fun t ↦
      if ht : t ∈ Icc 0 t_bar then T ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''T t ht⟩ else 0
    ContDiffOn ℝ 2 Tu (Icc 0 t_bar) ∧
      EqOn (derivWithin Tu (Icc 0 t_bar)) Tu' (Icc 0 t_bar) ∧
      EqOn (iteratedDerivWithin 2 Tu (Icc 0 t_bar)) Tu'' (Icc 0 t_bar) := by
  intro Tu Tu' Tu''
  have hu_ud : UniqueDiffOn ℝ (Icc 0 t_bar) := uniqueDiffOn_Icc ht_bar
  have hu'_cd : ContDiffOn ℝ 1 (derivWithin u (Icc 0 t_bar)) (Icc 0 t_bar) := by
    simpa [show (2 : ℕ∞ω) = 1 + 1 from rfl] using hu.derivWithin hu_ud (m := 1) le_rfl
  have heq_u'' : ∀ t, derivWithin (derivWithin u (Icc 0 t_bar)) (Icc 0 t_bar) t =
      iteratedDerivWithin 2 u (Icc 0 t_bar) t := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have hu''T_d : ∀ t ∈ Icc 0 t_bar,
      derivWithin (derivWithin u (Icc 0 t_bar)) (Icc 0 t_bar) t ∈ T.domain := fun t ht ↦ by
    rw [heq_u'' t]; exact hu''T t ht
  have hTu''_d_cont : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
      T ⟨derivWithin (derivWithin u (Icc 0 t_bar)) (Icc 0 t_bar) t, hu''T_d t ht⟩ else 0)
      (Icc 0 t_bar) :=
    hTu''_cont.congr (fun t ht ↦ by
      simp only [ht, ↓reduceDIte]
      exact pmap_congr_arg (heq_u'' t) (hu''T_d t ht) (hu''T t ht))
  obtain ⟨hTu'_cd, _, hTu'_deriv⟩ :=
    hasDerivWithinAt_apply_of_isSelfAdjoint hT ht_bar hu'_cd hu'T hu''T_d hTu''_d_cont
  obtain ⟨_, hTu_hd, hTu_deriv⟩ :=
    hasDerivWithinAt_apply_of_isSelfAdjoint hT ht_bar (hu.of_le one_le_two) huT hu'T
      hTu'_cd.continuousOn
  have hTu_cd2 : ContDiffOn ℝ 2 Tu (Icc 0 t_bar) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu_ud]
    exact ⟨fun t ht ↦ (hTu_hd t ht).differentiableWithinAt, by simp, hTu'_cd.congr hTu_deriv⟩
  have hTu_deriv2 : EqOn (iteratedDerivWithin 2 Tu (Icc 0 t_bar)) Tu'' (Icc 0 t_bar) :=
    fun t ht ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr hTu_deriv (hTu_deriv ht), hTu'_deriv ht]
      simp only [Tu'', ht, ↓reduceDIte]
      exact pmap_congr_arg (heq_u'' t) (hu''T_d t ht) (hu''T t ht)
  exact ⟨hTu_cd2, hTu_deriv, hTu_deriv2⟩

/-- Regularity bootstrap for coercive self-adjoint operators: under `u ∈ C^3([0, t_bar], H)` with
`u(t), u'(t), u''(t) ∈ D(B)` and `B u''` continuous on `[0, t_bar]`, both `B u` and `A u` belong to
`C^2([0, t_bar], H)` (with derivatives `B u', B u''` and `A u', A u''`), and the energy functional
$\zeta(t) = \|A^{1/2} u(t)\|^2 = \langle u(t), A u(t)\rangle$ belongs to $C^3([0, \bar{t}])$ with
$\zeta'(t) = 2 \langle u'(t), A u(t)\rangle$. -/
theorem contDiffOn_two_apply_and_three_energy_of_isSelfAdjoint {A B : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {mA : ℝ} (hmA_pos : 0 < mA) (hmA : A.HasLowerBound mA)
    (hB : IsSelfAdjoint B) (hdom : B.domain ≤ A.domain) {b₀ : ℝ}
    (hbound : ∀ v : B.domain, ‖A ⟨(v : H), hdom v.2⟩‖ ^ 2 ≤ b₀ ^ 2 * ⟪(v : H), B v⟫_ℝ)
    {t_bar : ℝ} (ht_bar : 0 < t_bar) {u : ℝ → H} (hu : ContDiffOn ℝ 3 u (Icc 0 t_bar))
    (huB : ∀ t ∈ Icc 0 t_bar, u t ∈ B.domain)
    (hu'B : ∀ t ∈ Icc 0 t_bar, derivWithin u (Icc 0 t_bar) t ∈ B.domain)
    (hu''B : ∀ t ∈ Icc 0 t_bar, iteratedDerivWithin 2 u (Icc 0 t_bar) t ∈ B.domain)
    (hBu''_cont : ContinuousOn (fun t ↦ if ht : t ∈ Icc 0 t_bar then
        B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0) (Icc 0 t_bar)) :
    let Bu : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then B ⟨u t, huB t ht⟩ else 0
    let Bu' : ℝ → H := fun t ↦
      if ht : t ∈ Icc 0 t_bar then B ⟨derivWithin u (Icc 0 t_bar) t, hu'B t ht⟩ else 0
    let Bu'' : ℝ → H := fun t ↦
      if ht : t ∈ Icc 0 t_bar then B ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩ else 0
    let Au : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then A ⟨u t, hdom (huB t ht)⟩ else 0
    let Au' : ℝ → H := fun t ↦
      if ht : t ∈ Icc 0 t_bar then A ⟨derivWithin u (Icc 0 t_bar) t, hdom (hu'B t ht)⟩ else 0
    let Au'' : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 t_bar then
      A ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hdom (hu''B t ht)⟩ else 0
    let ζ : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc 0 t_bar then
      ‖A.posRpow (1 / 2) ⟨u t, A.domain_le_posRpow_half hA hmA_pos hmA (hdom (huB t ht))⟩‖ ^ 2
      else 0
    (ContDiffOn ℝ 2 Bu (Icc 0 t_bar) ∧ EqOn (derivWithin Bu (Icc 0 t_bar)) Bu' (Icc 0 t_bar) ∧
        EqOn (iteratedDerivWithin 2 Bu (Icc 0 t_bar)) Bu'' (Icc 0 t_bar)) ∧
      (ContDiffOn ℝ 2 Au (Icc 0 t_bar) ∧ EqOn (derivWithin Au (Icc 0 t_bar)) Au' (Icc 0 t_bar) ∧
        EqOn (iteratedDerivWithin 2 Au (Icc 0 t_bar)) Au'' (Icc 0 t_bar)) ∧
      ContDiffOn ℝ 3 ζ (Icc 0 t_bar) ∧
        ∀ t ∈ Icc 0 t_bar, derivWithin ζ (Icc 0 t_bar) t =
          2 * ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ := by
  intro Bu Bu' Bu'' Au Au' Au'' ζ
  have hu_ud : UniqueDiffOn ℝ (Icc 0 t_bar) := uniqueDiffOn_Icc ht_bar
  have hu2 : ContDiffOn ℝ 2 u (Icc 0 t_bar) := hu.of_le (by norm_num)
  obtain ⟨hB_cd2, hB_d1, hB_d2⟩ :=
    contDiffOn_two_apply_of_isSelfAdjoint hB ht_bar hu2 huB hu'B hu''B hBu''_cont
  have hu''_cont : ContinuousOn (iteratedDerivWithin 2 u (Icc 0 t_bar)) (Icc 0 t_bar) :=
    hu.continuousOn_iteratedDerivWithin (by norm_num : (2 : ℕ∞ω) ≤ 3) hu_ud
  have hAu''_cont : ContinuousOn Au'' (Icc 0 t_bar) := by
    intro t ht
    rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h1 : Tendsto (fun s ↦ ‖iteratedDerivWithin 2 u (Icc 0 t_bar) s -
        iteratedDerivWithin 2 u (Icc 0 t_bar) t‖) (𝓝[Icc 0 t_bar] t) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hu''_cont t ht))
    have h2 : Tendsto (fun s ↦ ‖Bu'' s - Bu'' t‖) (𝓝[Icc 0 t_bar] t) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr (hBu''_cont t ht))
    have h_upper : Tendsto (fun s ↦ Real.sqrt (b₀ ^ 2 *
        (‖iteratedDerivWithin 2 u (Icc 0 t_bar) s - iteratedDerivWithin 2 u (Icc 0 t_bar) t‖ *
          ‖Bu'' s - Bu'' t‖))) (𝓝[Icc 0 t_bar] t) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (b₀ ^ 2 * (0 * 0))).comp
        ((h1.mul h2).const_mul (b₀ ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper
    filter_upwards [self_mem_nhdsWithin] with s hs
    let w : B.domain := ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) s, hu''B s hs⟩ -
      ⟨iteratedDerivWithin 2 u (Icc 0 t_bar) t, hu''B t ht⟩
    have hAw : Au'' s - Au'' t = A ⟨(w : H), hdom w.2⟩ := by
      simp only [Au'', hs, ht, ↓reduceDIte, ← A.map_sub]; rfl
    have hBw : B w = Bu'' s - Bu'' t := by
      simp only [w, B.map_sub, Bu'', hs, ht, ↓reduceDIte]
    refine Real.le_sqrt_of_sq_le ?_
    rw [hAw]
    exact (hbound w).trans (by
      rw [hBw]; exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg b₀))
  obtain ⟨hA_cd2, hA_d1, hA_d2⟩ := contDiffOn_two_apply_of_isSelfAdjoint hA ht_bar hu2
    (fun t ht ↦ hdom (huB t ht)) (fun t ht ↦ hdom (hu'B t ht)) (fun t ht ↦ hdom (hu''B t ht))
    hAu''_cont
  have hζ_eq : EqOn ζ (fun t ↦ ⟪u t, Au t⟫_ℝ) (Icc 0 t_bar) := fun t ht ↦ by
    simp only [ζ, Au, ht, ↓reduceDIte]
    exact A.norm_sq_posRpow_half hA hmA_pos hmA ⟨u t, hdom (huB t ht)⟩
  have hd_u : ∀ t ∈ Icc 0 t_bar, HasDerivWithinAt u (derivWithin u (Icc 0 t_bar) t) (Icc 0 t_bar)
      t := fun t ht ↦
    ((hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd_Au : ∀ t ∈ Icc 0 t_bar, HasDerivWithinAt Au (Au' t) (Icc 0 t_bar) t := fun t ht ↦ by
    have hd := ((hA_cd2.of_le one_le_two).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    rwa [hA_d1 ht] at hd
  have hd_ζ : ∀ t ∈ Icc 0 t_bar,
      HasDerivWithinAt ζ (2 * ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ) (Icc 0 t_bar) t := by
    intro t ht
    have hd_prod := (hd_u t ht).inner ℝ (hd_Au t ht)
    have hsym : ⟪u t, Au' t⟫_ℝ + ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ =
        2 * ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ := by
      have hadj : ⟪u t, Au' t⟫_ℝ = ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ := by
        simp only [Au, Au', ht, ↓reduceDIte]
        rw [← hA.isFormalAdjoint ⟨u t, hdom (huB t ht)⟩
            ⟨derivWithin u (Icc 0 t_bar) t, hdom (hu'B t ht)⟩, real_inner_comm]
      linarith
    rw [hsym] at hd_prod
    exact hd_prod.congr hζ_eq (hζ_eq ht)
  have hζ_deriv : ∀ t ∈ Icc 0 t_bar, derivWithin ζ (Icc 0 t_bar) t =
      2 * ⟪derivWithin u (Icc 0 t_bar) t, Au t⟫_ℝ := fun t ht ↦ (hd_ζ t ht).derivWithin (hu_ud t ht)
  have hu'_cd2 : ContDiffOn ℝ 2 (derivWithin u (Icc 0 t_bar)) (Icc 0 t_bar) := by
    simpa [show (3 : ℕ∞ω) = 2 + 1 from rfl] using hu.derivWithin hu_ud (m := 2) le_rfl
  have hζ_cd3 : ContDiffOn ℝ 3 ζ (Icc 0 t_bar) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu_ud]
    exact ⟨fun t ht ↦ (hd_ζ t ht).differentiableWithinAt, by simp,
      (contDiffOn_const.mul (hu'_cd2.inner ℝ hA_cd2)).congr hζ_deriv⟩
  exact ⟨⟨hB_cd2, hB_d1, hB_d2⟩, ⟨hA_cd2, hA_d1, hA_d2⟩, hζ_cd3, hζ_deriv⟩

end RemarksAndBochner

/-! ### 4. Infinite-Dimensional `ℓ²(ℕ, ℝ)` Ball-Beam Operators (`natLinShiftDiag`, Remark 7.2) -/

section ConcreteBeamOperators

/-- Real sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ is infinite-dimensional. -/
theorem not_finiteDimensional_lp_two_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hval := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v i) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [lp.single_apply, Ne.symm hji])
      (fun hni ↦ absurd hi hni), lp.single_apply_self, mul_one] at hval
    exact hval
  exact Infinite.not_finite hli.finite

/-- Domain $\{x \in \ell^2(\mathbb{N}, \mathbb{R}) : ((n + 1) x_n)_n \in \ell^2\}$ of
`natLinShiftDiag`. -/
def natLinShiftDiagDomain : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | Memℓp (fun n : ℕ ↦ (n + 1 : ℝ) * x n) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq,
      show (fun n : ℕ ↦ (n + 1 : ℝ) * (0 : lp (fun _ : ℕ ↦ ℝ) 2) n) = 0 by ext n; simp]
    exact (0 : lp (fun _ : ℕ ↦ ℝ) 2).2
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ (n + 1 : ℝ) * (x + y) n) =
      (fun n : ℕ ↦ (n + 1 : ℝ) * x n) + (fun n : ℕ ↦ (n + 1 : ℝ) * y n) by ext n; simp [mul_add]]
    exact hx.add hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ (n + 1 : ℝ) * (c • x) n) =
      c • (fun n : ℕ ↦ (n + 1 : ℝ) * x n) by ext n; simp [mul_left_comm]]
    exact hx.const_smul c

/-- Definitional carrier characterization of `natLinShiftDiagDomain`. -/
theorem natLinShiftDiagDomain_def :
    (natLinShiftDiagDomain : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      {x | Memℓp (fun n : ℕ ↦ (n + 1 : ℝ) * x n) 2} := by rfl

@[simp]
theorem mem_natLinShiftDiagDomain_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ natLinShiftDiagDomain ↔ Memℓp (fun n : ℕ ↦ (n + 1 : ℝ) * x n) 2 := Iff.rfl

/-- Unbounded coercive self-adjoint diagonal operator $(A x)_n = (n + 1) x_n$ on
$\ell^2(\mathbb{N}, \mathbb{R})$ (half-power companion to `natSqShiftDiag`). -/
def natLinShiftDiag : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  domain := natLinShiftDiagDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ (n + 1 : ℝ) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n,
        (mem_natLinShiftDiagDomain_iff x.1).mp x.2⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ }

/-- Definitional unfolding of `natLinShiftDiag`. -/
theorem natLinShiftDiag_def :
    natLinShiftDiag =
      { domain := natLinShiftDiagDomain
        toFun :=
          { toFun := fun x ↦ ⟨fun n : ℕ ↦ (n + 1 : ℝ) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n,
              (mem_natLinShiftDiagDomain_iff x.1).mp x.2⟩
            map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
            map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ } } := by rfl

@[simp] theorem natLinShiftDiag_domain : natLinShiftDiag.domain = natLinShiftDiagDomain := by rfl
@[simp] theorem natLinShiftDiag_apply (x : natLinShiftDiag.domain) (n : ℕ) :
    natLinShiftDiag x n = (n + 1 : ℝ) * (x : lp (fun _ : ℕ ↦ ℝ) 2) n := by rfl

private lemma memℓp_inv_succ_mul (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * x n) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (memℓp_gen_iff h2pos).mpr <|
    ((memℓp_gen_iff h2pos).mp x.2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv]
  have hle1 : ‖(n + 1 : ℝ)‖⁻¹ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle1) 2

private def invSuccDiag : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * x n, memℓp_inv_succ_mul x⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ } 1 fun x ↦ by
    rw [one_mul]
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * x n, memℓp_inv_succ_mul x⟩
    change ‖y‖ ≤ ‖x‖
    refine (Real.rpow_le_rpow_iff (norm_nonneg y) (norm_nonneg x) h2pos).mp ?_
    rw [lp.norm_rpow_eq_tsum h2pos y, lp.norm_rpow_eq_tsum h2pos x]
    refine ((memℓp_gen_iff h2pos).mp y.2).tsum_le_tsum (fun n ↦ ?_) ((memℓp_gen_iff h2pos).mp x.2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    change ‖(n + 1 : ℝ)⁻¹ * x n‖ ^ 2 ≤ ‖x n‖ ^ 2
    rw [norm_mul, Real.norm_eq_abs ((n + 1 : ℝ)⁻¹), abs_of_nonneg (by positivity)]
    have hle1 : (n + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg (x n)) hle1) 2

private lemma invSuccDiag_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    invSuccDiag x n = (n + 1 : ℝ)⁻¹ * x n := rfl

private lemma natSqShiftDiag_posInv_rpow_half :
    natSqShiftDiag.posInv ^ (1 / 2 : ℝ) = invSuccDiag := by
  have hS_sym : invSuccDiag.IsSymmetric := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    simp only [RCLike.inner_apply, conj_trivial]
    change y n * (invSuccDiag x n) = (invSuccDiag y n) * x n
    rw [invSuccDiag_apply, invSuccDiag_apply]; ring
  have hS_nn : 0 ≤ invSuccDiag := ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hS_sym, fun x ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, lp.inner_eq_tsum]
    refine tsum_nonneg fun n ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    change 0 ≤ x n * (invSuccDiag x n)
    rw [invSuccDiag_apply, show x n * ((n + 1 : ℝ)⁻¹ * x n) = (n + 1 : ℝ)⁻¹ * (x n) ^ 2 by ring]
    positivity⟩
  have hsq : invSuccDiag * invSuccDiag = natSqShiftDiag.posInv := by
    ext x n
    let z := (invSuccDiag * invSuccDiag) x
    have hcoeff : ∀ k : ℕ, ((k + 1 : ℝ) ^ 2) * z k = x k := fun k ↦ by
      change ((k + 1 : ℝ) ^ 2) * ((k + 1 : ℝ)⁻¹ * ((k + 1 : ℝ)⁻¹ * x k)) = x k
      have hne : (k + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hz_dom : z ∈ natSqShiftDiag.domain := by
      rw [natSqShiftDiag_domain, mem_natSqShiftDiagDomain_iff, funext hcoeff]; exact x.2
    have hBz : natSqShiftDiag ⟨z, hz_dom⟩ = x := by
      ext k; rw [natSqShiftDiag_apply]; exact hcoeff k
    have hposInv : natSqShiftDiag.posInv x = z := by
      rw [← hBz]
      exact natSqShiftDiag.posInv_apply isSelfAdjoint_natSqShiftDiag zero_lt_one
        hasLowerBound_natSqShiftDiag ⟨z, hz_dom⟩
    exact congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v n) hposInv.symm
  rw [← CFC.sqrt_eq_rpow]; exact CFC.sqrt_unique hsq hS_nn

/-- Half-power operator identity ($A = B^{1/2}$): `natLinShiftDiag` coincides with
`natSqShiftDiag.posRpow (1 / 2)`. -/
theorem natLinShiftDiag_eq_posRpow_half :
    natLinShiftDiag = natSqShiftDiag.posRpow (1 / 2) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hdom : natLinShiftDiag.domain = (natSqShiftDiag.posRpow (1 / 2)).domain := by
    rw [natSqShiftDiag.posRpow_domain_of_pos isSelfAdjoint_natSqShiftDiag zero_lt_one
      hasLowerBound_natSqShiftDiag hhalf, natSqShiftDiag_posInv_rpow_half]
    ext x
    rw [natLinShiftDiag_domain, mem_natLinShiftDiagDomain_iff, LinearMap.mem_range]
    constructor
    · intro hx
      refine ⟨⟨fun n ↦ (n + 1 : ℝ) * x n, hx⟩, ?_⟩
      ext n; exact inv_mul_cancel_left₀ (by positivity) (x n)
    · rintro ⟨y, rfl⟩
      simp only [ContinuousLinearMap.coe_coe]
      have heq : (fun n : ℕ ↦ (n + 1 : ℝ) * (invSuccDiag y n)) = (y : ℕ → ℝ) := by
        ext n; rw [invSuccDiag_apply, mul_inv_cancel_left₀ (by positivity)]
      rw [heq]; exact y.2
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  let y := natLinShiftDiag ⟨x, hx⟩
  have hSy : (natSqShiftDiag.posInv ^ (1 / 2 : ℝ)) y = x := by
    rw [natSqShiftDiag_posInv_rpow_half]; ext n; rw [invSuccDiag_apply]
    exact inv_mul_cancel_left₀ (by positivity) (x n)
  have hsub : (⟨x, hx'⟩ : (natSqShiftDiag.posRpow (1 / 2)).domain) =
      ⟨(natSqShiftDiag.posInv ^ (1 / 2 : ℝ)) y,
        natSqShiftDiag.posInv_rpow_mem_posRpow_domain (1 / 2) y⟩ := Subtype.ext hSy.symm
  rw [hsub, natSqShiftDiag.posRpow_posInv_rpow_apply isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag hhalf y]

/-- `natLinShiftDiag` is self-adjoint on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isSelfAdjoint_natLinShiftDiag : IsSelfAdjoint natLinShiftDiag := by
  rw [natLinShiftDiag_eq_posRpow_half]
  exact natSqShiftDiag.isSelfAdjoint_posRpow isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag (1 / 2)

/-- `natLinShiftDiag` is coercive with lower bound `1`. -/
theorem hasLowerBound_natLinShiftDiag : natLinShiftDiag.HasLowerBound 1 := by
  rw [natLinShiftDiag_eq_posRpow_half]
  simpa using natSqShiftDiag.hasLowerBound_posRpow isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- Domain equality ($D(A) = D(B^{1/2})$): `natLinShiftDiag.domain` equals
`(natSqShiftDiag.posRpow (1 / 2)).domain`. -/
theorem natLinShiftDiag_domain_eq_posRpow_half :
    natLinShiftDiag.domain = (natSqShiftDiag.posRpow (1 / 2)).domain :=
  congrArg LinearPMap.domain natLinShiftDiag_eq_posRpow_half

private lemma memℓp_inv_succ_pow {p : ℕ} (hp : 1 ≤ p) :
    Memℓp (fun n : ℕ ↦ ((n + 1 : ℝ) ^ p)⁻¹) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hgt : 1 < 2 * p := by omega
  refine (memℓp_gen_iff h2pos).mpr <|
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hgt)).congr fun n ↦ ?_)
  push_cast
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n : ℝ) + 1) ^ p)⁻¹), one_div]
  rw [mul_comm 2 p, pow_mul, inv_pow]

/-- Strict domain inclusion $D(B) \subsetneq D(A)$ for the diagonal beam operators. -/
theorem natSqShiftDiag_domain_lt_natLinShiftDiag_domain :
    natSqShiftDiag.domain < natLinShiftDiag.domain := by
  rw [lt_iff_le_and_ne]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [natLinShiftDiag_domain_eq_posRpow_half]
    exact natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
      hasLowerBound_natSqShiftDiag
  · let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ ((n + 1 : ℝ) ^ 2)⁻¹, memℓp_inv_succ_pow (by omega)⟩
    have hv_A : v ∈ natLinShiftDiag.domain := by
      rw [natLinShiftDiag_domain, mem_natLinShiftDiagDomain_iff]
      have heq_v : (fun n : ℕ ↦ (n + 1 : ℝ) * v n) = fun n : ℕ ↦ ((n + 1 : ℝ) ^ 1)⁻¹ := by
        ext n; rw [pow_one]
        change (n + 1 : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹ = (n + 1 : ℝ)⁻¹
        have hne : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [heq_v]; exact memℓp_inv_succ_pow (le_refl 1)
    have hv_B : v ∈ natSqShiftDiag.domain := heq.symm ▸ hv_A
    rw [natSqShiftDiag_domain, mem_natSqShiftDiagDomain_iff,
      memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hv_B
    have hconst : (fun n : ℕ ↦ ‖((n + 1 : ℝ) ^ 2) * v n‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ 1 := by
      ext n
      have h1 : ((n + 1 : ℝ) ^ 2) * v n = 1 := mul_inv_cancel₀ (pow_ne_zero 2 (by positivity))
      simp [h1]
    rw [hconst] at hv_B
    exact absurd hv_B.tendsto_atTop_zero (by simp)

/-- `natLinShiftDiag` is genuinely unbounded ($D(A) \neq H$). -/
theorem natLinShiftDiag_domain_ne_top : natLinShiftDiag.domain ≠ ⊤ := by
  intro htop
  let w : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun n ↦ ((n + 1 : ℝ) ^ 1)⁻¹, memℓp_inv_succ_pow (le_refl 1)⟩
  have hw_A : w ∈ natLinShiftDiag.domain := htop ▸ trivial
  rw [natLinShiftDiag_domain, mem_natLinShiftDiagDomain_iff,
    memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hw_A
  have hconst : (fun n : ℕ ↦ ‖(n + 1 : ℝ) * w n‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ 1 := by
    ext n
    have h1 : (n + 1 : ℝ) * w n = 1 := by
      change (n + 1 : ℝ) * ((n + 1 : ℝ) ^ 1)⁻¹ = 1
      rw [pow_one, mul_inv_cancel₀ (by positivity)]
    simp [h1]
  rw [hconst] at hw_A
  exact absurd hw_A.tendsto_atTop_zero (by simp)

/-- Exact quadratic-form identity with $b_0 = 1$: $\|A u\|^2 = \langle u, B u\rangle$ for all
$u \in D(B)$. -/
theorem norm_sq_natLinShiftDiag_eq_inner_natSqShiftDiag (u : natSqShiftDiag.domain) :
    ‖natLinShiftDiag ⟨(u : lp (fun _ : ℕ ↦ ℝ) 2),
        natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le u.2⟩‖ ^ 2 =
      ⟪(u : lp (fun _ : ℕ ↦ ℝ) 2), natSqShiftDiag u⟫_ℝ := by
  rw [pmap_congr_fun natLinShiftDiag_eq_posRpow_half
    (natSqShiftDiag_domain_lt_natLinShiftDiag_domain.le u.2)
    (natSqShiftDiag.domain_le_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
      hasLowerBound_natSqShiftDiag u.2)]
  exact natSqShiftDiag.norm_sq_posRpow_half isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag u

end ConcreteBeamOperators

end Papers.arxiv_2201_12345

end
