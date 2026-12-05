module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis and Jacek Gondzio,
   "A semismooth Newton-proximal method of multipliers for $\ell_1$-regularized convex quadratic
   programming", arXiv:2201.10211v1 (later arXiv revision with Dionysios S. Kalogerias titled
   "An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms"),
   https://arxiv.org/abs/2201.10211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Papers.arxiv_2201_10211.ProblemDuality

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling

/-!
# Primal-Dual Proximal Method of Multipliers and Convergence Analysis

This module formalizes under standard Lean axioms the primal-dual proximal method of multipliers
(`PD-PMM`) for separable $\ell_1$-regularized convex quadratic programming: rescaled Moreau and
conjugate proximal identities, the closed-form augmented Lagrangian, smooth-plus-nonsmooth
subproblem structure and residual distance formula, the metric operator $R_k$, the preconditioned
KKT resolvent $P_k$, the inexact resolvent error bound, and global, local superlinear, and global
linear convergence.

## Main declarations

- `moreau_identity_rescaled`, `prox_norm_sq_add_conjugate_eq`: rescaled Moreau & conjugate norms.
- `augLagrangianSup`, `augLagrangian`, `augLagrangianSup_eq_augLagrangian`: augmented Lagrangian.
- `pmmSmoothObj`, `pmmSmoothObj_eq`, `pmmSubproblemObj`, `pmmSmoothGrad`,
  `hasGradientAt_pmmSmoothObj`, `isMinOn_pmmSubproblemObj_iff_vi`, `pmmResidual`,
  `pmmSubproblemMap`, `zero_mem_pmmSubproblemMap_iff`, `existsUnique_zero_mem_pmmSubproblemMap`,
  `infDist_zero_pmmSubproblemMap`: subproblem objective, gradient, residual map, and distance.
- `pmmMetricOp`, `isMetricOperator_pmmMetricOp`, `metricNorm_pmmMetricOp_sq`,
  `metricNorm_pmmMetricOp_mono`, `metricInfDist_pmmMetricOp_mono`, `pmmProxOp`,
  `pmmProxOp_eq_self_iff`, `metricNorm_pmmProxOp_sub_le`,
  `erratum_literal_nonexpansive_display_false`, `pmmZUpdate`, `IsPDPMMTrajectory`,
  `exists_isPDPMMTrajectory`, `pmm_step_dist_pmmProxOp_le`,
  `IsPDPMMTrajectory.dist_pmmProxOp_le`: metric operator, proximal operator, and PD-PMM bridge.
- `pdpmm_isBounded_and_tendsto_solution`, `pdpmmContractionRate`, `pdpmmContractionRate_eq`,
  `tendsto_pdpmmContractionRate_nhds`, `tendsto_pdpmmContractionRate_atTop`,
  `pdpmmContractionRate_mono`, `pdpmm_local_superlinear_decay`,
  `pdpmm_local_superlinear_decay_of_radius`, `pdpmm_global_linear_decay_of_rate_lt_one`,
  `exists_pdpmm_intended_domain_witness`: global, local superlinear, and global linear convergence.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v1`):
Section 2 (`(2.1)`–`(2.8)`, Algorithm `PD-PMM`, lines 130–216), Section 2.1 (`(2.12)`–`(2.19)`,
Proposition 1, Theorems 2.2–2.3, and Remark 1, lines 243–350), and Appendix A.2 (lines 765–775).

## Formalization notes

Equation `(2.13)` (Section 2.1, lines 248–249 of `arXiv:2201.10211v1`) omits $P_k$ on the first
argument of the left-hand side (`erratum_literal_nonexpansive_display_false`); repaired in
`metricNorm_pmmProxOp_sub_le`.
-/

@[expose] public section

open Bornology BoxProjection Filter Matrix MonotoneOperator Set Topology VariationalAnalysis
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2201_10211

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SqMat " n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "Mat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ
local notation "boxProj" => extendedEuclideanBoxProj

/-! ### Rescaled Moreau Identity and Conjugate Proximal Norm Identity -/

section MoreauAndConjugateIdentities

variable {n : ℕ}

/-- Rescaled Moreau decomposition for a proper convex lower-semicontinuous potential `p` on
`EuclideanSpace ℝ (Fin n)` and `0 < β`, in scalar-multiplied and step-size forms. -/
theorem moreau_identity_rescaled {p : Euc n → EReal} (hp : IsProperPotential p)
    (hp_conv : Convex ℝ {q : Euc n × ℝ | p q.1 ≤ (q.2 : EReal)})
    (hp_lsc : LowerSemicontinuous p) {β : ℝ} (hβ : 0 < β) (u' : Euc n) :
    proximalOp (fun x ↦ (β : EReal) * p x) 1 u' + β • proximalOp (fun x ↦ (β⁻¹ : EReal) *
        TauCeti.fenchelConjugate (innerₗ (Euc n)) p x) 1 (β⁻¹ • u') = u' ∧
      proximalOp p (Real.toNNReal β) u' + β • proximalOp
        (TauCeti.fenchelConjugate (innerₗ (Euc n)) p) (Real.toNNReal β⁻¹) (β⁻¹ • u') = u' := by
  have hstep : proximalOp p (Real.toNNReal β) u' + β • proximalOp
      (TauCeti.fenchelConjugate (innerₗ (Euc n)) p) (Real.toNNReal β⁻¹) (β⁻¹ • u') = u' := by
    have hdec := (moreau_decomposition_proximalOp hp hp_conv hp_lsc
      (Real.toNNReal_pos.mpr hβ) u').symm
    have hinv : (Real.toNNReal β)⁻¹ = Real.toNNReal β⁻¹ := by
      ext; rw [NNReal.coe_inv, Real.coe_toNNReal β hβ.le,
        Real.coe_toNNReal β⁻¹ (inv_nonneg.mpr hβ.le)]
    rwa [Real.coe_toNNReal β hβ.le, hinv] at hdec
  refine ⟨?_, hstep⟩; simp_rw [← EReal.coe_inv β]
  rw [proximalOp_coe_mul p hβ zero_lt_one u', one_mul,
    proximalOp_coe_mul _ (inv_pos.mpr hβ) zero_lt_one (β⁻¹ • u'), one_mul]; exact hstep

/-- Unit-step proximal-conjugate norm identity for proper convex lower-semicontinuous `p`. -/
theorem prox_norm_sq_add_conjugate_eq {p : Euc n → EReal} (hp : IsProperPotential p)
    (hp_conv : Convex ℝ {q : Euc n × ℝ | p q.1 ≤ (q.2 : EReal)})
    (hp_lsc : LowerSemicontinuous p) (x : Euc n) :
    (((1 / 2 : ℝ) * ‖proximalOp p 1 x‖ ^ 2 : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ (Euc n)) p
          (proximalOp (TauCeti.fenchelConjugate (innerₗ (Euc n)) p) 1 x) =
      (((1 / 2 : ℝ) * (‖x‖ ^ 2 - ‖x - proximalOp p 1 x‖ ^ 2) : ℝ) : EReal) -
        p (proximalOp p 1 x) := by
  set pStar := TauCeti.fenchelConjugate (innerₗ (Euc n)) p
  set u := proximalOp p 1 x; set v := proximalOp pStar 1 x
  have hdec : x = u + v := moreau_decomposition_proximalOp_one hp hp_conv hp_lsc x
  have hxu : x - u = v := by rw [hdec, add_sub_cancel_left]
  have hsub : v ∈ TauCeti.subdifferential (innerₗ (Euc n)) p u := by
    simpa [u, hxu] using smul_sub_proximalOp_mem_subdifferential hp hp_conv hp_lsc zero_lt_one x
  obtain ⟨hps_prop, hps_conv, hps_lsc⟩ := fenchelConjugate_innerₗ_regularity hp hp_conv hp_lsc
  have hu_bot : p u ≠ ⊥ := apply_proximalOp_ne_bot hp 1 x
  have hu_top : p u ≠ ⊤ := apply_proximalOp_ne_top hp hp_conv hp_lsc zero_lt_one x
  have hv_bot : pStar v ≠ ⊥ := apply_proximalOp_ne_bot hps_prop 1 x
  have hv_top : pStar v ≠ ⊤ := apply_proximalOp_ne_top hps_prop hps_conv hps_lsc zero_lt_one x
  have hfy : (p u).toReal + (pStar v).toReal = ⟪u, v⟫_ℝ := by
    simpa only [innerₗ_apply_apply] using
      TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ (Euc n)) hsub
  rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_toReal hv_top hv_bot,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
    show ‖x‖ ^ 2 - ‖x - u‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ by rw [hxu, hdec, norm_add_sq_real]; ring]
  linarith

end MoreauAndConjugateIdentities

/-! ### Proximal Augmented Lagrangian Formulation -/

section AugmentedLagrangian

variable {n m : ℕ}

/-- Supremum definition of the proximal augmented Lagrangian $\mathcal{L}_\beta(x; y, z)$. -/
noncomputable def augLagrangianSup (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (β : ℝ) (x : Euc n) (y : Euc m) (z : Euc n) : EReal :=
  ⨆ u' : Euc m, ⨆ w' : Euc n, (lagrangian c Q D l u A b x u' w' -
    (((1 / (2 * β)) * ‖u' - y‖ ^ 2 + (1 / (2 * β)) * ‖w' - z‖ ^ 2 : ℝ) : EReal))

theorem augLagrangianSup_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (β : ℝ) (x : Euc n) (y : Euc m) (z : Euc n) :
    augLagrangianSup c Q D l u A b β x y z =
      ⨆ u' : Euc m, ⨆ w' : Euc n, (lagrangian c Q D l u A b x u' w' -
        (((1 / (2 * β)) * ‖u' - y‖ ^ 2 + (1 / (2 * β)) * ‖w' - z‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Closed-form real-valued augmented Lagrangian $\mathcal{L}_\beta(x; y, z)$. -/
noncomputable def augLagrangian (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (β : ℝ) (x : Euc n) (y : Euc m) (z : Euc n) : ℝ :=
  quadSmoothObj c Q x + l1Reg D x - ⟪y, A.toEuclideanLin x - b⟫_ℝ +
    (β / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - (1 / (2 * β)) * ‖z‖ ^ 2 +
    (1 / (2 * β)) * ‖z + β • x - β • boxProj l u (β⁻¹ • z + x)‖ ^ 2

theorem augLagrangian_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (β : ℝ) (x : Euc n) (y : Euc m) (z : Euc n) :
    augLagrangian c Q D l u A b β x y z =
      quadSmoothObj c Q x + l1Reg D x - ⟪y, A.toEuclideanLin x - b⟫_ℝ +
        (β / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - (1 / (2 * β)) * ‖z‖ ^ 2 +
        (1 / (2 * β)) * ‖z + β • x - β • boxProj l u (β⁻¹ • z + x)‖ ^ 2 := rfl

private lemma inner_sub_boxProj_nonpos {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (v : Euc n) {k : Euc n} (hk : k ∈ extendedBox l u) :
    ⟪v - boxProj l u v, k - boxProj l u v⟫_ℝ ≤ 0 := by
  have hvi := (isVariationalInequalitySol_extendedEuclideanBoxProj hBox v).2 k hk
  dsimp only at hvi; rw [show v - boxProj l u v = -(boxProj l u v - v) by abel, inner_neg_left]
  linarith

/-- Equivalence between `augLagrangianSup` and `augLagrangian` for `IsExtendedBox l u` and `0 < β`.
-/
theorem augLagrangianSup_eq_augLagrangian (c : Euc n) (Q D : SqMat n) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) {β : ℝ} (hβ : 0 < β)
    (x : Euc n) (y : Euc m) (z : Euc n) :
    augLagrangianSup c Q D l u A b β x y z =
      ((augLagrangian c Q D l u A b β x y z : ℝ) : EReal) := by
  set r := A.toEuclideanLin x - b; set uStar : Euc m := y - β • r
  set v : Euc n := β⁻¹ • z + x; set kStar : Euc n := boxProj l u v
  set wStar : Euc n := z + β • x - β • kStar
  have hkStar_mem : kStar ∈ extendedBox l u := extendedEuclideanBoxProj_mem hBox v
  have hk_top : charIndicator (extendedBox l u) kStar ≠ ⊤ := by simp [hkStar_mem]
  have hu_id (u' : Euc m) : -⟪u', r⟫_ℝ - (1 / (2 * β)) * ‖u' - y‖ ^ 2 =
      -⟪y, r⟫_ℝ + (β / 2) * ‖r‖ ^ 2 - (1 / (2 * β)) * ‖u' - uStar‖ ^ 2 := by
    rw [show u' - uStar = (u' - y) + β • r by dsimp [uStar]; abel,
      norm_add_sq_real (u' - y) (β • r), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hβ.le, mul_pow, inner_sub_left]; field_simp [hβ.ne']; ring
  have hw_id (w' : Euc n) : ⟪w', x⟫_ℝ - ⟪kStar, w'⟫_ℝ - (1 / (2 * β)) * ‖w' - z‖ ^ 2 =
      -(1 / (2 * β)) * ‖z‖ ^ 2 + (1 / (2 * β)) * ‖wStar‖ ^ 2 -
        (1 / (2 * β)) * ‖w' - wStar‖ ^ 2 := by
    have h3 : ⟪w', x - kStar⟫_ℝ = (1 / β) * ⟪w', wStar - z⟫_ℝ := by
      rw [← show β • (x - kStar) = wStar - z by dsimp [wStar]; module, real_inner_smul_right]
      field_simp [hβ.ne']
    have hsq1 : ‖w' - wStar‖ ^ 2 =
        ‖w' - z‖ ^ 2 - 2 * ⟪w' - z, wStar - z⟫_ℝ + ‖wStar - z‖ ^ 2 := by
      rw [show w' - wStar = (w' - z) - (wStar - z) by abel, norm_sub_sq_real]
    have hsq2 : ‖wStar‖ ^ 2 = ‖wStar - z‖ ^ 2 + 2 * ⟪wStar - z, z⟫_ℝ + ‖z‖ ^ 2 := by
      simpa [sub_add_cancel] using norm_add_sq_real (wStar - z) z
    rw [show ⟪w', x⟫_ℝ - ⟪kStar, w'⟫_ℝ = ⟪w', x - kStar⟫_ℝ by
        rw [inner_sub_right, real_inner_comm w' kStar], h3, hsq1, hsq2,
      inner_sub_left w' z (wStar - z), inner_sub_left wStar z z, inner_sub_right z wStar z,
      real_inner_comm z wStar, real_inner_self_eq_norm_sq z]
    field_simp [hβ.ne']; ring
  refine le_antisymm (iSup_le fun u' ↦ iSup_le fun w' ↦ ?_) ?_
  · set u₁ := TauCeti.fenchelConjugate (innerₗ (Euc n)) (charIndicator (extendedBox l u)) w'
    have hu₁_bot : u₁ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hk_top w'
    rcases eq_or_ne u₁ ⊤ with hu₁_top | hu₁_top
    · rw [lagrangian_def]; change ((_ : ℝ) : EReal) - u₁ - ((_ : ℝ) : EReal) ≤ _
      rw [hu₁_top, EReal.sub_top, EReal.bot_sub]; exact bot_le
    · set s := u₁.toReal; have hs_eq : (s : EReal) = u₁ := EReal.coe_toReal hu₁_top hu₁_bot
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ (Euc n))
        (charIndicator (extendedBox l u)) kStar w'
      rw [charIndicator_of_mem hkStar_mem, sub_zero, innerₗ_apply_apply] at h
      have hfy : ⟪kStar, w'⟫_ℝ ≤ s := EReal.coe_le_coe_iff.mp (hs_eq.symm ▸ h)
      rw [lagrangian_def, augLagrangian_def]; change ((_ : ℝ) : EReal) - u₁ - ((_ : ℝ) : EReal) ≤ _
      rw [← hs_eq, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hu_id u', hw_id w', show (0 : ℝ) ≤ (1 / (2 * β)) * ‖u' - uStar‖ ^ 2 by positivity,
        show (0 : ℝ) ≤ (1 / (2 * β)) * ‖w' - wStar‖ ^ 2 by positivity]
  · have hconj_wStar : TauCeti.fenchelConjugate (innerₗ (Euc n))
        (charIndicator (extendedBox l u)) wStar = ((⟪kStar, wStar⟫_ℝ : ℝ) : EReal) := by
      refine le_antisymm (TauCeti.fenchelConjugate_le _ fun k ↦ ?_) ?_
      · by_cases hk : k ∈ extendedBox l u
        · rw [charIndicator_of_mem hk, sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
          have hmul : ⟪wStar, k - kStar⟫_ℝ ≤ 0 := by
            rw [show wStar = β • (v - kStar) by dsimp [wStar, v]; rw [smul_sub, smul_add,
              smul_smul, mul_inv_cancel₀ hβ.ne', one_smul], real_inner_smul_left]
            exact mul_nonpos_of_nonneg_of_nonpos hβ.le (inner_sub_boxProj_nonpos hBox v hk)
          rw [inner_sub_right, real_inner_comm k wStar, real_inner_comm kStar wStar] at hmul
          linarith
        · rw [charIndicator_of_notMem hk, EReal.sub_top]; exact bot_le
      · simpa [charIndicator_of_mem hkStar_mem] using TauCeti.sub_le_fenchelConjugate
          (innerₗ (Euc n)) (charIndicator (extendedBox l u)) kStar wStar
    refine le_trans ?_ (le_iSup_of_le uStar (le_iSup (fun w' ↦ lagrangian c Q D l u A b x uStar w' -
      (((1 / (2 * β)) * ‖uStar - y‖ ^ 2 + (1 / (2 * β)) * ‖w' - z‖ ^ 2 : ℝ) : EReal)) wStar))
    rw [lagrangian_def, hconj_wStar, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      augLagrangian_def]; have hu0 := hu_id uStar; have hw0 := hw_id wStar
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hu0 hw0; linarith

end AugmentedLagrangian

/-! ### Subproblem Objective, Smooth Gradient, Optimality Multifunction, and Distance Formula -/

section SubproblemAndDistance

variable {n m : ℕ}

/-- Smooth component $\phi(x) = \mathcal{L}_\beta(x; y_k, z_k) - g(x) +
\frac{1}{2\rho}\|x - x_k\|^2$ of the PD-PMM primal subproblem. -/
noncomputable def pmmSmoothObj (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) : ℝ :=
  augLagrangian c Q D l u A b β x yk zk - l1Reg D x + (1 / (2 * ρ)) * ‖x - xk‖ ^ 2

theorem pmmSmoothObj_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) :
    pmmSmoothObj c Q D l u A b ρ β xk yk zk x =
      augLagrangian c Q D l u A b β x yk zk - l1Reg D x + (1 / (2 * ρ)) * ‖x - xk‖ ^ 2 := rfl

/-- Explicit cancellation of `l1Reg D x` in `pmmSmoothObj`. -/
theorem pmmSmoothObj_eq (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) :
    pmmSmoothObj c Q D l u A b ρ β xk yk zk x =
      quadSmoothObj c Q x - ⟪yk, A.toEuclideanLin x - b⟫_ℝ +
        (β / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 - (1 / (2 * β)) * ‖zk‖ ^ 2 +
        (1 / (2 * β)) * ‖zk + β • x - β • boxProj l u (β⁻¹ • zk + x)‖ ^ 2 +
        (1 / (2 * ρ)) * ‖x - xk‖ ^ 2 := by
  rw [pmmSmoothObj_def, augLagrangian_def]; ring

/-- Composite proximal augmented Lagrangian subproblem objective $\psi(x) = \phi(x) + g(x)$. -/
noncomputable def pmmSubproblemObj (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) : ℝ :=
  pmmSmoothObj c Q D l u A b ρ β xk yk zk x + l1Reg D x

theorem pmmSubproblemObj_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) :
    pmmSubproblemObj c Q D l u A b ρ β xk yk zk x =
      pmmSmoothObj c Q D l u A b ρ β xk yk zk x + l1Reg D x := rfl

/-- Gradient $\nabla \phi(x)$ of `pmmSmoothObj` at `x`. -/
noncomputable def pmmSmoothGrad (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) : Euc n :=
  c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin yk + β • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) +
    (zk + β • x) - β • boxProj l u (β⁻¹ • zk + x) + ρ⁻¹ • (x - xk)

theorem pmmSmoothGrad_def (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) :
    pmmSmoothGrad c Q l u A b ρ β xk yk zk x =
      c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin yk +
        β • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) +
        (zk + β • x) - β • boxProj l u (β⁻¹ • zk + x) + ρ⁻¹ • (x - xk) := rfl

private lemma boxDistSq_sandwich {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (v w : Euc n) :
    let pv := boxProj l u v; let pw := boxProj l u w
    0 ≤ (1 / 2 : ℝ) * ‖w - pw‖ ^ 2 - (1 / 2 : ℝ) * ‖v - pv‖ ^ 2 - ⟪v - pv, w - v⟫_ℝ ∧
      (1 / 2 : ℝ) * ‖w - pw‖ ^ 2 - (1 / 2 : ℝ) * ‖v - pv‖ ^ 2 - ⟪v - pv, w - v⟫_ℝ ≤
        (1 / 2 : ℝ) * ‖w - v‖ ^ 2 := by
  intro pv pw
  have hvi_v := inner_sub_boxProj_nonpos hBox v (extendedEuclideanBoxProj_mem hBox w)
  have hvi_w := inner_sub_boxProj_nonpos hBox w (extendedEuclideanBoxProj_mem hBox v)
  refine ⟨?_, ?_⟩
  · rw [show w - pw = (v - pv) + ((w - v) - (pw - pv)) by abel,
      norm_add_sq_real (v - pv) ((w - v) - (pw - pv)), inner_sub_right]
    nlinarith [sq_nonneg ‖(w - v) - (pw - pv)‖]
  · have hnear : ‖w - pw‖ ^ 2 ≤ ‖w - pv‖ ^ 2 := by
      rw [show w - pv = (w - pw) - (pv - pw) by abel, norm_sub_sq_real (w - pw) (pv - pw)]
      nlinarith [sq_nonneg ‖pv - pw‖]
    rw [show w - pv = (v - pv) + (w - v) by abel, norm_add_sq_real (v - pv) (w - v)] at hnear
    linarith

private lemma pmmSmoothObj_remainder_bounds (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {ρ β : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk x w : Euc n) :
    let rem := pmmSmoothObj c Q D l u A b ρ β xk yk zk w -
      pmmSmoothObj c Q D l u A b ρ β xk yk zk x -
      ⟪pmmSmoothGrad c Q l u A b ρ β xk yk zk x, w - x⟫_ℝ
    let Qclm := Q.toEuclideanLin.toContinuousLinearMap
    let Aclm := A.toEuclideanLin.toContinuousLinearMap
    (1 / (2 * ρ)) * ‖w - x‖ ^ 2 ≤ rem ∧
      rem ≤ ((1 / 2 : ℝ) * ‖Qclm‖ + (β / 2) * ‖Aclm‖ ^ 2 + 1 / (2 * ρ) + β / 2) * ‖w - x‖ ^ 2 := by
  intro rem Qclm Aclm; set v := β⁻¹ • zk + x; set vn := β⁻¹ • zk + w
  set pv := boxProj l u v; set pvn := boxProj l u vn
  obtain ⟨hbox_nn, hbox_up⟩ := boxDistSq_sandwich hBox v vn
  rw [show vn - v = w - x by dsimp [vn, v]; abel] at hbox_nn hbox_up
  have hscale (u' : Euc n) :
      (1 / (2 * β)) * ‖zk + β • u' - β • boxProj l u (β⁻¹ • zk + u')‖ ^ 2 =
        β * ((1 / 2 : ℝ) * ‖(β⁻¹ • zk + u') - boxProj l u (β⁻¹ • zk + u')‖ ^ 2) := by
    rw [show zk + β • u' - β • boxProj l u (β⁻¹ • zk + u') =
        β • ((β⁻¹ • zk + u') - boxProj l u (β⁻¹ • zk + u')) by
      rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul],
      norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]; field_simp [hβ.ne']
  have hgrad_box : ⟪(zk + β • x) - β • pv, w - x⟫_ℝ = β * ⟪v - pv, w - x⟫_ℝ := by
    rw [show (zk + β • x) - β • pv = β • (v - pv) by
      dsimp [v]; rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul],
      real_inner_smul_left]
  have hlin_y : ⟪yk, A.toEuclideanLin w - b⟫_ℝ - ⟪yk, A.toEuclideanLin x - b⟫_ℝ =
      ⟪Aᵀ.toEuclideanLin yk, w - x⟫_ℝ := by
    rw [← inner_sub_right, show (A.toEuclideanLin w - b) - (A.toEuclideanLin x - b) =
        A.toEuclideanLin (w - x) by rw [map_sub]; abel,
      real_inner_comm (A.toEuclideanLin (w - x)) yk, inner_toEuclideanLin_transpose,
      real_inner_comm (Aᵀ.toEuclideanLin yk) (w - x)]
  have hquad_A : (β / 2) * ‖A.toEuclideanLin w - b‖ ^ 2 - (β / 2) * ‖A.toEuclideanLin x - b‖ ^ 2 -
      ⟪β • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b), w - x⟫_ℝ =
      (β / 2) * ‖A.toEuclideanLin (w - x)‖ ^ 2 := by
    rw [show A.toEuclideanLin w - b = (A.toEuclideanLin x - b) + A.toEuclideanLin (w - x) by
        rw [map_sub]; abel, norm_add_sq_real, real_inner_smul_left,
      show ⟪A.toEuclideanLin x - b, A.toEuclideanLin (w - x)⟫_ℝ =
        ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x - b), w - x⟫_ℝ by
        rw [real_inner_comm (A.toEuclideanLin (w - x)) (A.toEuclideanLin x - b),
          inner_toEuclideanLin_transpose,
          real_inner_comm (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) (w - x)]]; ring
  have hquad_prox : (1 / (2 * ρ)) * ‖w - xk‖ ^ 2 - (1 / (2 * ρ)) * ‖x - xk‖ ^ 2 -
      ⟪ρ⁻¹ • (x - xk), w - x⟫_ℝ = (1 / (2 * ρ)) * ‖w - x‖ ^ 2 := by
    rw [show w - xk = (x - xk) + (w - x) by abel, norm_add_sq_real, real_inner_smul_left]
    field_simp [hρ.ne']; ring
  have hrem_eq : rem = (1 / 2 : ℝ) * ⟪w - x, Q.toEuclideanLin (w - x)⟫_ℝ +
      (β / 2) * ‖A.toEuclideanLin (w - x)‖ ^ 2 + (1 / (2 * ρ)) * ‖w - x‖ ^ 2 +
      β * ((1 / 2 : ℝ) * ‖vn - pvn‖ ^ 2 - (1 / 2 : ℝ) * ‖v - pv‖ ^ 2 - ⟪v - pv, w - x⟫_ℝ) := by
    dsimp only [rem]; rw [pmmSmoothObj_eq, pmmSmoothObj_eq, pmmSmoothGrad_def, hscale x, hscale w]
    have htaylor := quadSmoothObj_taylor hQ c x w
    rw [show c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin yk +
        β • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) + (zk + β • x) - β • pv + ρ⁻¹ • (x - xk) =
        c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin yk +
        β • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) + ((zk + β • x) - β • pv) +
        ρ⁻¹ • (x - xk) by abel,
      inner_add_left, inner_add_left, inner_add_left, inner_sub_left, hgrad_box]; linarith
  have hQ_bd : ⟪w - x, Q.toEuclideanLin (w - x)⟫_ℝ ≤ ‖Qclm‖ * ‖w - x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (Qclm.le_opNorm (w - x)) (norm_nonneg _)).trans_eq (by ring))
  have hA_bd : ‖A.toEuclideanLin (w - x)‖ ^ 2 ≤ ‖Aclm‖ ^ 2 * ‖w - x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Aclm.le_opNorm (w - x)) 2
  have hQ_nn : 0 ≤ (1 / 2 : ℝ) * ⟪w - x, Q.toEuclideanLin (w - x)⟫_ℝ :=
    mul_nonneg (by norm_num) (inner_posSemidef_nonneg hQ (w - x))
  have hA_nn : 0 ≤ (β / 2) * ‖A.toEuclideanLin (w - x)‖ ^ 2 := by positivity
  rw [hrem_eq]
  exact ⟨by linarith [mul_nonneg hβ.le hbox_nn],
    by nlinarith [mul_le_mul_of_nonneg_left hbox_up hβ.le]⟩

/-- Exact Fréchet gradient `HasGradientAt` of `pmmSmoothObj` for `Q.PosSemidef`,
`IsExtendedBox l u`, `0 < β`, and `0 < ρ`. -/
theorem hasGradientAt_pmmSmoothObj (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) {ρ β : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) :
    HasGradientAt (pmmSmoothObj c Q D l u A b ρ β xk yk zk)
      (pmmSmoothGrad c Q l u A b ρ β xk yk zk x) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let L : ℝ := (1 / 2 : ℝ) * ‖Q.toEuclideanLin.toContinuousLinearMap‖ +
    (β / 2) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1 / (2 * ρ) + β / 2
  have hL : 0 < L := by positivity
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hL)] with w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  obtain ⟨hlow, hupp⟩ := pmmSmoothObj_remainder_bounds c hQ D hBox A b hβ hρ xk yk zk x w
  rw [Real.norm_eq_abs, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ (1 / (2 * ρ)) * ‖w - x‖ ^ 2).trans
    hlow)]
  exact hupp.trans ((by ring : L * ‖w - x‖ ^ 2 = (L * ‖w - x‖) * ‖w - x‖).trans_le
    (mul_le_mul_of_nonneg_right ((lt_div_iff₀' hL).mp hw).le (norm_nonneg _)))

private lemma pmmSmoothObj_strong_convex_lower (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {ρ β : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk x w : Euc n) :
    pmmSmoothObj c Q D l u A b ρ β xk yk zk x +
        ⟪pmmSmoothGrad c Q l u A b ρ β xk yk zk x, w - x⟫_ℝ + (1 / (2 * ρ)) * ‖w - x‖ ^ 2 ≤
      pmmSmoothObj c Q D l u A b ρ β xk yk zk w := by
  linarith [(pmmSmoothObj_remainder_bounds c hQ D hBox A b hβ hρ xk yk zk x w).1]

/-- First-order variational-inequality optimality characterization for `pmmSubproblemObj`. -/
theorem isMinOn_pmmSubproblemObj_iff_vi (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {ρ β : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk xStar : Euc n) :
    IsMinOn (pmmSubproblemObj c Q D l u A b ρ β xk yk zk) Set.univ xStar ↔
      ∀ x, 0 ≤ ⟪pmmSmoothGrad c Q l u A b ρ β xk yk zk xStar, x - xStar⟫_ℝ +
        l1Reg D x - l1Reg D xStar := by
  constructor
  · intro hmin x; by_contra! hlt
    set δ : ℝ := -(⟪pmmSmoothGrad c Q l u A b ρ β xk yk zk xStar, x - xStar⟫_ℝ +
      l1Reg D x - l1Reg D xStar)
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let L : ℝ := (1 / 2 : ℝ) * ‖Q.toEuclideanLin.toContinuousLinearMap‖ +
      (β / 2) * ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1 / (2 * ρ) + β / 2
    set t : ℝ := min (1 / 2) (δ / (2 * (L * ‖x - xStar‖ ^ 2 + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set xt : Euc n := (1 - t) • xStar + t • x
    obtain ⟨_, hupp⟩ := pmmSmoothObj_remainder_bounds c hQ D hBox A b hβ hρ xk yk zk xStar xt
    rw [show xt - xStar = t • (x - xStar) by dsimp [xt]; module,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hupp
    have hg_le : l1Reg D xt ≤ (1 - t) * l1Reg D xStar + t * l1Reg D x := by
      simpa only [xt, smul_eq_mul] using (convexOn_l1Reg D).2 (mem_univ xStar) (mem_univ x)
        (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    have hpsi_min := isMinOn_univ_iff.mp hmin xt
    rw [pmmSubproblemObj_def, pmmSubproblemObj_def] at hpsi_min
    have ht_quad : t * (L * ‖x - xStar‖ ^ 2) ≤ δ / 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 2 : ℝ) (δ / (2 * (L * ‖x - xStar‖ ^ 2 + 1))))
        (by positivity : 0 ≤ L * ‖x - xStar‖ ^ 2 + 1)
      linarith [show δ / (2 * (L * ‖x - xStar‖ ^ 2 + 1)) * (L * ‖x - xStar‖ ^ 2 + 1) = δ / 2 by
        field_simp [show L * ‖x - xStar‖ ^ 2 + 1 ≠ 0 by positivity]]
    dsimp [δ, L] at hupp ht_quad ⊢; nlinarith [mul_le_mul_of_nonneg_left ht_quad ht_pos.le]
  · intro hvi; rw [isMinOn_univ_iff]; intro x
    have hsc := pmmSmoothObj_strong_convex_lower c hQ D hBox A b hβ hρ xk yk zk xStar x
    rw [pmmSubproblemObj_def, pmmSubproblemObj_def]
    linarith [hvi x, show (0 : ℝ) ≤ (1 / (2 * ρ)) * ‖x - xStar‖ ^ 2 by positivity]

/-- Primal residual map $r_{\beta_k, \rho_k}(x, y)$ of the PD-PMM subproblem. -/
noncomputable def pmmResidual (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β : ℝ) (xk zk x : Euc n) (y : Euc m) : Euc n :=
  c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin y +
    (zk + β • x) - β • boxProj l u (β⁻¹ • zk + x) + ρ⁻¹ • (x - xk)

theorem pmmResidual_def (c : Euc n) (Q : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β : ℝ) (xk zk x : Euc n) (y : Euc m) :
    pmmResidual c Q l u A ρ β xk zk x y = c + Q.toEuclideanLin x - Aᵀ.toEuclideanLin y +
      (zk + β • x) - β • boxProj l u (β⁻¹ • zk + x) + ρ⁻¹ • (x - xk) := rfl

/-- Primal-dual subproblem optimality multifunction $F_{\beta_k, \rho_k}(x, y)$. -/
def pmmSubproblemMap (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk : Euc n) (p : PrimalDualPair n m) :
    Set (PrimalDualPair n m) :=
  {q | pairX q - pmmResidual c Q l u A ρ β xk zk (pairX p) (pairY p) ∈
        TauCeti.subdifferential (innerₗ (Euc n)) (l1RegEReal D) (pairX p) ∧
      pairY q = A.toEuclideanLin (pairX p) + β⁻¹ • (pairY p - yk) - b}

theorem pmmSubproblemMap_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk : Euc n) (p : PrimalDualPair n m) :
    pmmSubproblemMap c Q D l u A b ρ β xk yk zk p =
      {q | pairX q - pmmResidual c Q l u A ρ β xk zk (pairX p) (pairY p) ∈
            TauCeti.subdifferential (innerₗ (Euc n)) (l1RegEReal D) (pairX p) ∧
          pairY q = A.toEuclideanLin (pairX p) + β⁻¹ • (pairY p - yk) - b} := rfl

@[simp, grind =] theorem mem_pmmSubproblemMap_iff {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {b : Euc m} {ρ β : ℝ}
    {xk : Euc n} {yk : Euc m} {zk : Euc n} {p q : PrimalDualPair n m} :
    q ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk p ↔
      pairX q - pmmResidual c Q l u A ρ β xk zk (pairX p) (pairY p) ∈
        TauCeti.subdifferential (innerₗ (Euc n)) (l1RegEReal D) (pairX p) ∧
      pairY q = A.toEuclideanLin (pairX p) + β⁻¹ • (pairY p - yk) - b := Iff.rfl

/-- Equivalence between $(0, 0) \in F_{\beta_k, \rho_k}(x, y)$ and global optimality of `x` for
`pmmSubproblemObj` paired with $y = y_k - \beta_k(A x - b)$. -/
theorem zero_mem_pmmSubproblemMap_iff (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m) {ρ β : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    (0 : PrimalDualPair n m) ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair x y) ↔
      IsMinOn (pmmSubproblemObj c Q D l u A b ρ β xk yk zk) Set.univ x ∧
        y = yk - β • (A.toEuclideanLin x - b) := by
  rw [mem_pmmSubproblemMap_iff, isMinOn_pmmSubproblemObj_iff_vi c hQ D hBox A b hβ hρ xk yk zk x]
  simp only [pairX_zero, pairY_zero, pairX_mkPair, pairY_mkPair, zero_sub]
  have hy_iff : (0 : Euc m) = A.toEuclideanLin x + β⁻¹ • (y - yk) - b ↔
      y = yk - β • (A.toEuclideanLin x - b) := by
    refine ⟨fun h0 ↦ ?_, fun hy_eq ↦ ?_⟩
    · have h2 := congrArg (β • ·) (show β⁻¹ • (y - yk) = -(A.toEuclideanLin x - b) by
        rw [← zero_add (-(A.toEuclideanLin x - b)), h0]; abel)
      rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, smul_neg] at h2
      rw [← sub_add_cancel y yk, h2]; abel
    · rw [show y - yk = -(β • (A.toEuclideanLin x - b)) by rw [hy_eq]; abel,
        smul_neg, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  rw [hy_iff]; have heq_l1 : l1RegEReal D = fun w ↦ (l1Reg D w : EReal) := rfl
  refine ⟨fun ⟨hsub, hy_eq⟩ ↦ ⟨?_, hy_eq⟩, fun ⟨hvi, hy_eq⟩ ↦ ⟨?_, hy_eq⟩⟩
  · rw [show pmmResidual c Q l u A ρ β xk zk x y = pmmSmoothGrad c Q l u A b ρ β xk yk zk x by
      rw [pmmResidual_def, pmmSmoothGrad_def, hy_eq, map_sub, map_smul]; abel,
      heq_l1, TauCeti.mem_subdifferential_coe_iff] at hsub
    intro w; have hw := hsub w
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hw; linarith
  · rw [show pmmResidual c Q l u A ρ β xk zk x y = pmmSmoothGrad c Q l u A b ρ β xk yk zk x by
      rw [pmmResidual_def, pmmSmoothGrad_def, hy_eq, map_sub, map_smul]; abel,
      heq_l1, TauCeti.mem_subdifferential_coe_iff]
    intro w; have hw := hvi w; rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]; linarith

/-- Unique solvability of $(0, 0) \in F_{\beta_k, \rho_k}(x, y)$ for `Q.PosSemidef`,
`IsExtendedBox l u`, `0 < β`, and `0 < ρ`. -/
theorem existsUnique_zero_mem_pmmSubproblemMap (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {ρ β : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (xk : Euc n) (yk : Euc m) (zk : Euc n) :
    ∃! p : PrimalDualPair n m,
      (0 : PrimalDualPair n m) ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk p := by
  set ψ := pmmSubproblemObj c Q D l u A b ρ β xk yk zk
  set g₀ := pmmSmoothGrad c Q l u A b ρ β xk yk zk xk
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦
    (hasGradientAt_pmmSmoothObj c hQ D hBox A b hβ hρ xk yk zk x).continuousAt.add
      (continuous_l1Reg D).continuousAt
  let R : ℝ := max 1 (2 * ρ * (‖g₀‖ + l1Reg D xk + 1))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  obtain ⟨xStar, _, hxStar_min_ball⟩ := (isCompact_closedBall xk R).exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by linarith)) hψ_cont.continuousOn
  have hxStar_le_xk : ψ xStar ≤ ψ xk := hxStar_min_ball (Metric.mem_closedBall_self (by linarith))
  have hxStar_min : IsMinOn ψ Set.univ xStar := by
    rw [isMinOn_univ_iff]; intro x
    by_cases hx_ball : x ∈ Metric.closedBall xk R
    · exact hxStar_min_ball hx_ball
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_ball
      have hs_gt1 : 1 < ‖x - xk‖ := hR_ge1.trans_lt hx_ball
      have hs_gt2 : 2 * ρ * (‖g₀‖ + l1Reg D xk + 1) < ‖x - xk‖ :=
        (le_max_right _ _).trans_lt hx_ball
      have hsc := pmmSmoothObj_strong_convex_lower c hQ D hBox A b hβ hρ xk yk zk xk x
      have hcs : -‖g₀‖ * ‖x - xk‖ ≤ ⟪g₀, x - xk⟫_ℝ := by
        linarith [neg_abs_le ⟪g₀, x - xk⟫_ℝ, abs_real_inner_le_norm g₀ (x - xk)]
      have hdiv : ‖g₀‖ + l1Reg D xk + 1 < (1 / (2 * ρ)) * ‖x - xk‖ := by
        have hm := mul_lt_mul_of_pos_left hs_gt2 (one_div_pos.mpr (mul_pos two_pos hρ))
        linarith [show 1 / (2 * ρ) * (2 * ρ * (‖g₀‖ + l1Reg D xk + 1)) =
          ‖g₀‖ + l1Reg D xk + 1 by field_simp [hρ.ne']]
      have hprod : l1Reg D xk < ‖x - xk‖ * ((1 / (2 * ρ)) * ‖x - xk‖ - ‖g₀‖) := by
        nlinarith [l1Reg_nonneg D xk]
      dsimp only [ψ] at hxStar_le_xk ⊢
      rw [pmmSubproblemObj_def, pmmSubproblemObj_def] at hxStar_le_xk ⊢
      linarith [l1Reg_nonneg D x]
  set yStar : Euc m := yk - β • (A.toEuclideanLin xStar - b)
  refine ⟨mkPair xStar yStar,
    (zero_mem_pmmSubproblemMap_iff c hQ D hBox A b hβ hρ xk yk zk xStar yStar).mpr
      ⟨hxStar_min, rfl⟩, fun p hp ↦ ?_⟩
  rw [← mkPair_eta p] at hp ⊢
  obtain ⟨hmin_p, hy_p⟩ :=
    (zero_mem_pmmSubproblemMap_iff c hQ D hBox A b hβ hρ xk yk zk (pairX p) (pairY p)).mp hp
  have hvi_star :=
    (isMinOn_pmmSubproblemObj_iff_vi c hQ D hBox A b hβ hρ xk yk zk xStar).mp hxStar_min (pairX p)
  have hsc_star := pmmSmoothObj_strong_convex_lower c hQ D hBox A b hβ hρ xk yk zk xStar (pairX p)
  have hp_le : ψ (pairX p) ≤ ψ xStar := isMinOn_univ_iff.mp hmin_p xStar
  dsimp only [ψ] at hp_le; rw [pmmSubproblemObj_def, pmmSubproblemObj_def] at hp_le
  have hx_eq : pairX p = xStar := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (nonpos_of_mul_nonpos_right
      (by linarith : (1 / (2 * ρ)) * ‖pairX p - xStar‖ ^ 2 ≤ 0) (by positivity)) (sq_nonneg _)
  rw [mkPair_inj]; exact ⟨hx_eq, by rw [hy_p, hx_eq]⟩

/-- **Exact subproblem residual distance formula** for positive semidefinite diagonal `D`. -/
theorem infDist_zero_pmmSubproblemMap (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    Metric.infDist (0 : PrimalDualPair n m)
        (pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair x y)) =
      ‖mkPair (pmmResidual c Q l u A ρ β xk zk x y +
          subdiffL1Proj D x (-pmmResidual c Q l u A ρ β xk zk x y))
        (A.toEuclideanLin x + β⁻¹ • (y - yk) - b)‖ := by
  set rHat := pmmResidual c Q l u A ρ β xk zk x y; set sStar := subdiffL1Proj D x (-rHat)
  set vHat := A.toEuclideanLin x + β⁻¹ • (y - yk) - b; set qStar := mkPair (rHat + sStar) vHat
  have hq_mem : qStar ∈ pmmSubproblemMap c Q D l u A b ρ β xk yk zk (mkPair x y) := by
    rw [mem_pmmSubproblemMap_iff]; refine ⟨?_, by simp [qStar, vHat]⟩
    change rHat + sStar - rHat ∈ _; rw [add_sub_cancel_left]
    exact subdiffL1Proj_mem_subdifferential hD_psd hD_diag x (-rHat)
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hq_mem).trans_eq (dist_zero_left qStar)) ?_
  refine (Metric.le_infDist ⟨qStar, hq_mem⟩).mpr fun q hq ↦ ?_
  rw [dist_zero_left]; obtain ⟨hq1, hq2⟩ := mem_pmmSubproblemMap_iff.mp hq
  simp only [pairX_mkPair, pairY_mkPair] at hq1 hq2
  have hproj := norm_sub_subdiffL1Proj_le hD_psd hD_diag (w := -rHat) hq1
  rw [show ‖-rHat - sStar‖ = ‖rHat + sStar‖ by rw [← norm_neg (-rHat - sStar)]; congr 1; abel,
    show ‖-rHat - (pairX q - rHat)‖ = ‖pairX q‖ by
      rw [← norm_neg (-rHat - (pairX q - rHat))]; congr 1; abel] at hproj
  refine le_of_sq_le_sq ?_ (norm_nonneg q)
  rw [norm_mkPair_sq, norm_sq_primalDualPair, hq2]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hproj 2]

end SubproblemAndDistance

/-! ### Metric Operator $R_k$, Proximal Operator $P_k$, Erratum 3, and PD-PMM Resolvent Bridge -/

section MetricProximalAndPDPMM

variable {n m : ℕ}

/-- Block-diagonal metric operator $R_k = \tau I_n \oplus I_m \oplus I_n$ on
`PrimalDualTriple n m`. -/
noncomputable def pmmMetricOp (n m : ℕ) (τ : ℝ) :
    PrimalDualTriple n m →L[ℝ] PrimalDualTriple n m :=
  prodMetricOp (τ • ContinuousLinearMap.id ℝ (Euc n))
    (ContinuousLinearMap.id ℝ (WithLp 2 (Euc m × Euc n)))

theorem pmmMetricOp_def (n m : ℕ) (τ : ℝ) :
    pmmMetricOp n m τ = prodMetricOp (τ • ContinuousLinearMap.id ℝ (Euc n))
      (ContinuousLinearMap.id ℝ (WithLp 2 (Euc m × Euc n))) := rfl

@[simp, grind =] theorem pmmMetricOp_mkTriple (τ : ℝ) (x : Euc n) (y : Euc m) (z : Euc n) :
    pmmMetricOp n m τ (mkTriple x y z) = mkTriple (τ • x) y z := rfl
@[simp, grind =] theorem tripleX_pmmMetricOp (τ : ℝ) (p : PrimalDualTriple n m) :
    tripleX (pmmMetricOp n m τ p) = τ • tripleX p := rfl
@[simp, grind =] theorem tripleY_pmmMetricOp (τ : ℝ) (p : PrimalDualTriple n m) :
    tripleY (pmmMetricOp n m τ p) = tripleY p := rfl
@[simp, grind =] theorem tripleZ_pmmMetricOp (τ : ℝ) (p : PrimalDualTriple n m) :
    tripleZ (pmmMetricOp n m τ p) = tripleZ p := rfl

private lemma isMetricOperator_pmmMetricOp_symm (τ : ℝ) :
    (pmmMetricOp n m τ).toLinearMap.IsSymmetric := fun p q ↦ by
  change ⟪pmmMetricOp n m τ p, q⟫_ℝ = ⟪p, pmmMetricOp n m τ q⟫_ℝ
  rw [inner_primalDualTriple, inner_primalDualTriple]
  simp only [tripleX_pmmMetricOp, tripleY_pmmMetricOp, tripleZ_pmmMetricOp,
    real_inner_smul_left, real_inner_smul_right]

/-- For `0 < τ`, `pmmMetricOp n m τ` is a symmetric positive-definite metric operator with exact
spectral bounds `(min τ 1, max τ 1)`. -/
theorem isMetricOperator_pmmMetricOp {τ : ℝ} (hτ : 0 < τ) :
    IsMetricOperator (pmmMetricOp n m τ) (min τ 1) (max τ 1) := by
  refine ⟨isMetricOperator_pmmMetricOp_symm τ, lt_min hτ zero_lt_one, fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    rw [norm_sq_primalDualTriple, inner_primalDualTriple] <;>
    simp only [tripleX_pmmMetricOp, tripleY_pmmMetricOp, tripleZ_pmmMetricOp,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  · nlinarith [min_le_left τ 1, min_le_right τ 1, sq_nonneg ‖tripleX p‖,
      sq_nonneg ‖tripleY p‖, sq_nonneg ‖tripleZ p‖]
  · nlinarith [le_max_left τ 1, le_max_right τ 1, sq_nonneg ‖tripleX p‖,
      sq_nonneg ‖tripleY p‖, sq_nonneg ‖tripleZ p‖]

/-- Explicit squared weighted norm formula $\|p\|_{R_\tau}^2 = \tau \|x\|^2 + \|y\|^2 + \|z\|^2$
for `0 ≤ τ`. -/
theorem metricNorm_pmmMetricOp_sq {τ : ℝ} (hτ : 0 ≤ τ) (p : PrimalDualTriple n m) :
    metricNorm (pmmMetricOp n m τ) p ^ 2 =
      τ * ‖tripleX p‖ ^ 2 + ‖tripleY p‖ ^ 2 + ‖tripleZ p‖ ^ 2 := by
  have hip : ⟪p, pmmMetricOp n m τ p⟫_ℝ =
      τ * ‖tripleX p‖ ^ 2 + ‖tripleY p‖ ^ 2 + ‖tripleZ p‖ ^ 2 := by
    rw [inner_primalDualTriple]
    simp only [tripleX_pmmMetricOp, tripleY_pmmMetricOp, tripleZ_pmmMetricOp,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [metricNorm_def, hip, Real.sq_sqrt (by positivity)]

/-- Monotonicity of `metricNorm (pmmMetricOp n m τ)` in `τ` for `τ₁ ≤ τ₂`. -/
theorem metricNorm_pmmMetricOp_mono {τ₁ τ₂ : ℝ} (h₁₂ : τ₁ ≤ τ₂) (p : PrimalDualTriple n m) :
    metricNorm (pmmMetricOp n m τ₁) p ≤ metricNorm (pmmMetricOp n m τ₂) p := by
  rw [metricNorm_def, metricNorm_def]; refine Real.sqrt_le_sqrt ?_
  rw [inner_primalDualTriple, inner_primalDualTriple]
  simp only [tripleX_pmmMetricOp, tripleY_pmmMetricOp, tripleZ_pmmMetricOp,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖tripleX p‖]

/-- Monotonicity of `metricInfDist (pmmMetricOp n m τ)` in `τ` for `τ₁ ≤ τ₂`. -/
theorem metricInfDist_pmmMetricOp_mono {τ₁ τ₂ : ℝ} (h₁₂ : τ₁ ≤ τ₂) (p : PrimalDualTriple n m)
    (S : Set (PrimalDualTriple n m)) :
    metricInfDist (pmmMetricOp n m τ₁) p S ≤ metricInfDist (pmmMetricOp n m τ₂) p S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [metricInfDist_def]
  · exact le_metricInfDist _ hS fun q hq ↦
      (metricInfDist_le_metricNorm _ hq).trans (metricNorm_pmmMetricOp_mono h₁₂ (p - q))

/-- Preconditioned KKT proximal operator $P_k = (R_k + \beta_k T_\ell)^{-1} R_k$. -/
noncomputable def pmmProxOp (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (τ β : ℝ) : PrimalDualTriple n m → PrimalDualTriple n m :=
  precondResolvent (pmmMetricOp n m τ) (kktOperator c Q D l u A b) β

theorem pmmProxOp_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (τ β : ℝ) :
    pmmProxOp c Q D l u A b τ β =
      precondResolvent (pmmMetricOp n m τ) (kktOperator c Q D l u A b) β := rfl

/-- Fixed points of `pmmProxOp` coincide with KKT solutions `zeroSet (kktOperator c Q D l u A b)`.
-/
theorem pmmProxOp_eq_self_iff (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) {p : PrimalDualTriple n m} :
    pmmProxOp c Q D l u A b τ β p = p ↔ p ∈ zeroSet (kktOperator c Q D l u A b) :=
  (isMaximalMonotone_kktOperator c hQ D hBox A b).precondResolvent_eq_self_iff
    (isMetricOperator_pmmMetricOp hτ) hβ

/-- Repaired $R_k$-metric non-expansiveness of `pmmProxOp`:
$\|P_k(p_1) - P_k(p_2)\|_{R_k} \le \|p_1 - p_2\|_{R_k}$. -/
theorem metricNorm_pmmProxOp_sub_le (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (p₁ p₂ : PrimalDualTriple n m) :
    metricNorm (pmmMetricOp n m τ)
        (pmmProxOp c Q D l u A b τ β p₁ - pmmProxOp c Q D l u A b τ β p₂) ≤
      metricNorm (pmmMetricOp n m τ) (p₁ - p₂) := by
  let J := precondResolvent (pmmMetricOp n m τ) (kktOperator c Q D l u A b) β
  have hfirm := (isMaximalMonotone_kktOperator c hQ D hBox A b).precondResolvent_firm_nonexpansive
    (isMetricOperator_pmmMetricOp hτ) hβ p₁ p₂
  rw [pmmProxOp_def]
  nlinarith [sq_nonneg (metricNorm (pmmMetricOp n m τ) ((p₁ - J p₁) - (p₂ - J p₂))),
    metricNorm_nonneg (pmmMetricOp n m τ) (J p₁ - J p₂),
    metricNorm_nonneg (pmmMetricOp n m τ) (p₁ - p₂)]

/-- Genuine feasible 1D QP counterexample (`n = 1`, `m = 1`, `Q = 1`, `A = 1`, `b = 0`, `c = 0`,
`D = 0`, `K = [-2, 2]`, `τ = 1`, `β = 1`) satisfying all standing assumptions: the literally
printed inequality $\|(u_1, v_1, w_1) - P_k(u_2, v_2, w_2)\|_{R_k} \le
\|(u_1, v_1, w_1) - (u_2, v_2, w_2)\|_{R_k}$ (missing $P_k$ on the first argument) is false. -/
theorem erratum_literal_nonexpansive_display_false :
    let c : Euc 1 := 0; let Q : SqMat 1 := 1; let D : SqMat 1 := 0
    let l : Fin 1 → EReal := fun _ ↦ (-2 : ℝ); let u : Fin 1 → EReal := fun _ ↦ (2 : ℝ)
    let A : Mat[1, 1] := 1; let b : Euc 1 := 0; let τ : ℝ := 1; let β : ℝ := 1
    Q.PosSemidef ∧ D.PosSemidef ∧ D.IsDiag ∧ IsExtendedBox l u ∧
      IsPrimalFeasible l u A b ∧ IsDualFeasible c Q D l u A b ∧ 0 < τ ∧ 0 < β ∧
      ¬ (∀ p₁ p₂ : PrimalDualTriple 1 1,
          metricNorm (pmmMetricOp 1 1 τ) (p₁ - pmmProxOp c Q D l u A b τ β p₂) ≤
            metricNorm (pmmMetricOp 1 1 τ) (p₁ - p₂)) := by
  intro c Q D l u A b τ β
  obtain ⟨_, hQ, hD_psd, hD_diag, hBox, hPrimal, hDual, huniq, _, _⟩ :=
    erratum_dualObjective_not_min_and_unbounded_below
  refine ⟨hQ, hD_psd, hD_diag, hBox, hPrimal, hDual, zero_lt_one, zero_lt_one, fun hall ↦ ?_⟩
  let e₀ : Euc 1 := EuclideanSpace.single 0 (1 : ℝ); let p : PrimalDualTriple 1 1 := mkTriple e₀ 0 0
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : Euc 1 ↦ v 0) h0; simp [e₀, EuclideanSpace.single] at h1
  have hp_not_zero : p ∉ zeroSet (kktOperator c Q D l u A b) := by
    rw [huniq, Set.mem_singleton_iff]; exact fun hp0 ↦ he₀_ne (mkTriple_inj.mp hp0).1
  have hp_ne_prox : pmmProxOp c Q D l u A b τ β p ≠ p := fun heq ↦
    hp_not_zero ((pmmProxOp_eq_self_iff c hQ D hBox A b zero_lt_one zero_lt_one).mp heq)
  have hle := hall p p; rw [sub_self, metricNorm_zero] at hle
  exact hp_ne_prox (sub_eq_zero.mp ((metricNorm_eq_zero_iff
    (isMetricOperator_pmmMetricOp zero_lt_one)).mp (le_antisymm hle (metricNorm_nonneg _ _)))).symm

/-- Box-multiplier update $z_{k+1} = (z_k + \beta_k x_{k+1}) - \beta_k \Pi_{\mathcal{K}}
(\beta_k^{-1} z_k + x_{k+1})$ of Algorithm `PD-PMM`. -/
noncomputable def pmmZUpdate (l u : Fin n → EReal) (β : ℝ) (zk xNext : Euc n) : Euc n :=
  (zk + β • xNext) - β • boxProj l u (β⁻¹ • zk + xNext)

theorem pmmZUpdate_def (l u : Fin n → EReal) (β : ℝ) (zk xNext : Euc n) :
    pmmZUpdate l u β zk xNext = (zk + β • xNext) - β • boxProj l u (β⁻¹ • zk + xNext) := rfl

/-- Predicate characterizing an iterate and parameter trajectory generated by Algorithm `PD-PMM`. -/
def IsPDPMMTrajectory (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (β₀ τ_inf : ℝ) (β τ ε : ℕ → ℝ)
    (x : ℕ → Euc n) (y : ℕ → Euc m) (z : ℕ → Euc n) : Prop :=
  0 < β₀ ∧ (∀ k, β₀ ≤ β k) ∧ Monotone β ∧ 0 < τ_inf ∧ (∀ k, τ_inf ≤ τ k) ∧ Antitone τ ∧
    (∀ k, 0 ≤ ε k) ∧
    (∀ k, Metric.infDist (0 : PrimalDualPair n m)
      (pmmSubproblemMap c Q D l u A b (β k / τ k) (β k) (x k) (y k) (z k)
        (mkPair (x (k + 1)) (y (k + 1)))) ≤ ε k) ∧
    (∀ k, z (k + 1) = pmmZUpdate l u (β k) (z k) (x (k + 1)))

theorem isPDPMMTrajectory_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (β₀ τ_inf : ℝ) (β τ ε : ℕ → ℝ)
    (x : ℕ → Euc n) (y : ℕ → Euc m) (z : ℕ → Euc n) :
    IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z =
      (0 < β₀ ∧ (∀ k, β₀ ≤ β k) ∧ Monotone β ∧ 0 < τ_inf ∧ (∀ k, τ_inf ≤ τ k) ∧ Antitone τ ∧
        (∀ k, 0 ≤ ε k) ∧
        (∀ k, Metric.infDist (0 : PrimalDualPair n m)
          (pmmSubproblemMap c Q D l u A b (β k / τ k) (β k) (x k) (y k) (z k)
            (mkPair (x (k + 1)) (y (k + 1)))) ≤ ε k) ∧
        (∀ k, z (k + 1) = pmmZUpdate l u (β k) (z k) (x (k + 1)))) := rfl

@[simp, grind =] theorem isPDPMMTrajectory_iff {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {b : Euc m} {β₀ τ_inf : ℝ}
    {β τ ε : ℕ → ℝ} {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n} :
    IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z ↔
      0 < β₀ ∧ (∀ k, β₀ ≤ β k) ∧ Monotone β ∧ 0 < τ_inf ∧ (∀ k, τ_inf ≤ τ k) ∧ Antitone τ ∧
        (∀ k, 0 ≤ ε k) ∧
        (∀ k, Metric.infDist (0 : PrimalDualPair n m)
          (pmmSubproblemMap c Q D l u A b (β k / τ k) (β k) (x k) (y k) (z k)
            (mkPair (x (k + 1)) (y (k + 1)))) ≤ ε k) ∧
        (∀ k, z (k + 1) = pmmZUpdate l u (β k) (z k) (x (k + 1))) := Iff.rfl

/-- From any initial triple `(x₀, y₀, z₀)` and valid `(β, τ)` and `ε ≥ 0`, an
`IsPDPMMTrajectory` exists (realized by exact subproblem solutions). -/
theorem exists_isPDPMMTrajectory (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    {l u : Fin n → EReal} (hBox : IsExtendedBox l u) (A : Mat[m, n]) (b : Euc m)
    {β₀ τ_inf : ℝ} {β τ ε : ℕ → ℝ} (hβ₀ : 0 < β₀) (hβ_ge : ∀ k, β₀ ≤ β k) (hβ_mono : Monotone β)
    (hτ_inf : 0 < τ_inf) (hτ_ge : ∀ k, τ_inf ≤ τ k) (hτ_anti : Antitone τ) (hε : ∀ k, 0 ≤ ε k)
    (x₀ : Euc n) (y₀ : Euc m) (z₀ : Euc n) :
    ∃ (x : ℕ → Euc n) (y : ℕ → Euc m) (z : ℕ → Euc n),
      x 0 = x₀ ∧ y 0 = y₀ ∧ z 0 = z₀ ∧ IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z := by
  classical
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ hβ₀.trans_le (hβ_ge k)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ hτ_inf.trans_le (hτ_ge k)
  let step : ℕ → PrimalDualTriple n m → PrimalDualTriple n m := fun k p ↦
    let xy := Classical.choose (existsUnique_zero_mem_pmmSubproblemMap c hQ D hBox A b
      (hβ_pos k) (div_pos (hβ_pos k) (hτ_pos k)) (tripleX p) (tripleY p) (tripleZ p)).exists
    mkTriple (pairX xy) (pairY xy) (pmmZUpdate l u (β k) (tripleZ p) (pairX xy))
  let seq : ℕ → PrimalDualTriple n m := fun k ↦ Nat.rec (mkTriple x₀ y₀ z₀) step k
  refine ⟨fun k ↦ tripleX (seq k), fun k ↦ tripleY (seq k), fun k ↦ tripleZ (seq k),
    rfl, rfl, rfl, hβ₀, hβ_ge, hβ_mono, hτ_inf, hτ_ge, hτ_anti, hε, fun k ↦ ?_, fun _ ↦ rfl⟩
  let hex := (existsUnique_zero_mem_pmmSubproblemMap c hQ D hBox A b (hβ_pos k)
    (div_pos (hβ_pos k) (hτ_pos k)) (tripleX (seq k)) (tripleY (seq k)) (tripleZ (seq k))).exists
  have hpair : mkPair (tripleX (seq (k + 1))) (tripleY (seq (k + 1))) = Classical.choose hex :=
    mkPair_eta (Classical.choose hex)
  rw [hpair]
  exact ((Metric.infDist_le_dist_of_mem (Classical.choose_spec hex)).trans_eq
    (dist_self 0)).trans (hε k)

private lemma pmm_step_kkt_inclusion (c : Euc n) (Q : SqMat n) {D : SqMat n}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (b : Euc m) {τ β : ℝ} (hβ : 0 < β) (xk : Euc n) (yk : Euc m)
    (zk xNext : Euc n) (yNext : Euc m) :
    let zNext := pmmZUpdate l u β zk xNext
    let rHat := pmmResidual c Q l u A (β / τ) β xk zk xNext yNext
    let uHat := rHat + subdiffL1Proj D xNext (-rHat)
    let vHat := A.toEuclideanLin xNext + β⁻¹ • (yNext - yk) - b
    mkTriple uHat vHat 0 +
      β⁻¹ • pmmMetricOp n m τ (mkTriple xk yk zk - mkTriple xNext yNext zNext) ∈
      kktOperator c Q D l u A b (mkTriple xNext yNext zNext) := by
  intro zNext rHat uHat vHat; rw [mem_kktOperator_iff_charIndicator]
  simp only [tripleX_add, tripleY_add, tripleZ_add, tripleX_smul, tripleY_smul, tripleZ_smul,
    tripleX_pmmMetricOp, tripleY_pmmMetricOp, tripleZ_pmmMetricOp, tripleX_sub, tripleY_sub,
    tripleZ_sub, tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [show uHat + β⁻¹ • τ • (xk - xNext) -
        (Q.toEuclideanLin xNext + c - Aᵀ.toEuclideanLin yNext + zNext) =
        subdiffL1Proj D xNext (-rHat) by
      dsimp only [uHat, rHat, zNext]
      rw [pmmResidual_def, pmmZUpdate_def, inv_div, div_eq_inv_mul, ← mul_smul,
        show xk - xNext = -(xNext - xk) by abel, smul_neg]; abel]
    exact subdiffL1Proj_mem_subdifferential hD_psd hD_diag xNext (-rHat)
  · dsimp only [vHat]; rw [show yk - yNext = -(yNext - yk) by abel, smul_neg]; abel
  · set v := β⁻¹ • zk + xNext; set kStar := boxProj l u v
    rw [show xNext + β⁻¹ • (zk - zNext) = kStar by
      rw [show zk - zNext = β • (kStar - xNext) by
        dsimp only [zNext, kStar, v]; rw [pmmZUpdate_def, smul_sub]; abel,
        smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel,
      mem_subdifferential_charIndicator_iff]
    refine ⟨extendedEuclideanBoxProj_mem hBox v, fun k hk ↦ ?_⟩
    rw [innerₗ_apply_apply, show zNext = β • (v - kStar) by
      dsimp only [zNext, kStar, v]
      rw [pmmZUpdate_def, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul],
      real_inner_smul_right, real_inner_comm (v - kStar) (k - kStar)]
    exact mul_nonpos_of_nonneg_of_nonpos hβ.le (inner_sub_boxProj_nonpos hBox v hk)

/-- **Single-step `PD-PMM` to preconditioned proximal operator error bound**. -/
theorem pmm_step_dist_pmmProxOp_le (c : Euc n) {Q D : SqMat n} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    (A : Mat[m, n]) (b : Euc m) {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (xk : Euc n) (yk : Euc m)
    (zk xNext : Euc n) (yNext : Euc m) {zNext : Euc n}
    (hzNext : zNext = pmmZUpdate l u β zk xNext) :
    metricNorm (pmmMetricOp n m τ)
        (mkTriple xNext yNext zNext - pmmProxOp c Q D l u A b τ β (mkTriple xk yk zk)) ≤
      (β / min (Real.sqrt τ) 1) * Metric.infDist (0 : PrimalDualPair n m)
        (pmmSubproblemMap c Q D l u A b (β / τ) β xk yk zk (mkPair xNext yNext)) := by
  subst hzNext
  have hbd := (isMaximalMonotone_kktOperator c hQ D hBox A b).metricNorm_sub_precondResolvent_le
    (isMetricOperator_pmmMetricOp (n := n) (m := m) hτ) hβ (z := mkTriple xk yk zk)
    (pmm_step_kkt_inclusion c Q hD_psd hD_diag hBox A b (τ := τ) hβ xk yk zk xNext yNext)
  set rHat := pmmResidual c Q l u A (β / τ) β xk zk xNext yNext
  set uHat := rHat + subdiffL1Proj D xNext (-rHat)
  set vHat := A.toEuclideanLin xNext + β⁻¹ • (yNext - yk) - b
  set pk := mkTriple xk yk zk; set pNext := mkTriple xNext yNext (pmmZUpdate l u β zk xNext)
  have hcancel : pmmMetricOp n m τ (pNext - pk) +
      β • (mkTriple uHat vHat 0 + β⁻¹ • pmmMetricOp n m τ (pk - pNext)) =
      β • mkTriple uHat vHat 0 := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
      show pk - pNext = -(pNext - pk) by abel, map_neg]; abel
  have hnorm_triple : ‖β • mkTriple uHat vHat 0‖ = β * ‖mkPair uHat vHat‖ := by
    rw [norm_smul, Real.norm_of_nonneg hβ.le]; congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_mkTriple_sq, norm_mkPair_sq,
      norm_zero, zero_pow two_ne_zero, add_zero]
  have hsqrt_min : Real.sqrt (min τ 1) = min (Real.sqrt τ) 1 := by
    rcases le_total τ 1 with hle | hge
    · rw [min_eq_left hle, min_eq_left]; simpa using Real.sqrt_le_sqrt hle
    · rw [min_eq_right hge, Real.sqrt_one, min_eq_right]; simpa using Real.sqrt_le_sqrt hge
  rw [pmmProxOp_def]; refine hbd.trans_eq ?_
  rw [hcancel, hnorm_triple, hsqrt_min,
    infDist_zero_pmmSubproblemMap c Q hD_psd hD_diag l u A b (β / τ) β xk yk zk xNext yNext]
  dsimp only [uHat, rHat, vHat]; ring

/-- **Trajectory `PD-PMM` to preconditioned proximal operator error bound** along every iterate
`k` of an `IsPDPMMTrajectory`. -/
theorem IsPDPMMTrajectory.dist_pmmProxOp_le {c : Euc n} {Q D : SqMat n}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) {A : Mat[m, n]} {b : Euc m} {β₀ τ_inf : ℝ}
    {β τ ε : ℕ → ℝ} {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z) (k : ℕ) :
    metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) -
          pmmProxOp c Q D l u A b (τ k) (β k) (mkTriple (x k) (y k) (z k))) ≤
      (β k / min (Real.sqrt (τ k)) 1) * Metric.infDist (0 : PrimalDualPair n m)
        (pmmSubproblemMap c Q D l u A b (β k / τ k) (β k) (x k) (y k) (z k)
          (mkPair (x (k + 1)) (y (k + 1)))) := by
  have ⟨hβ₀, hβ_ge, _, hτ_inf, hτ_ge, _, _, _, hz_eq⟩ := hTraj
  exact pmm_step_dist_pmmProxOp_le c hQ hD_psd hD_diag hBox A b
    (hτ_inf.trans_le (hτ_ge k)) (hβ₀.trans_le (hβ_ge k))
    (x k) (y k) (z k) (x (k + 1)) (y (k + 1)) (hz_eq k)

end MetricProximalAndPDPMM

/-! ### Global, Local Superlinear, and Global Linear Convergence of Algorithm PD-PMM -/

section ConvergenceAnalysis

variable {n m : ℕ}

private lemma pdpmm_step_err_le_of_bound {c : Euc n} {Q D : SqMat n}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) {A : Mat[m, n]} {b : Euc m} {β₀ τ_inf : ℝ}
    {β τ ε : ℕ → ℝ} {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z) {k : ℕ} {B : ℝ}
    (hε_bd : ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * B) :
    metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) -
          pmmProxOp c Q D l u A b (τ k) (β k) (mkTriple (x k) (y k) (z k))) ≤ B := by
  have hstep := hTraj.dist_pmmProxOp_le hQ hD_psd hD_diag hBox k
  have ⟨hβ₀, hβ_ge, _, hτ_inf, hτ_ge, _, _, hsub_le, _⟩ := hTraj
  have hβk : 0 < β k := hβ₀.trans_le (hβ_ge k)
  have hmin_pos : 0 < min (Real.sqrt (τ k)) 1 :=
    lt_min (Real.sqrt_pos.mpr (hτ_inf.trans_le (hτ_ge k))) zero_lt_one
  calc metricNorm (pmmMetricOp n m (τ k))
          (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) -
            pmmProxOp c Q D l u A b (τ k) (β k) (mkTriple (x k) (y k) (z k)))
      ≤ (β k / min (Real.sqrt (τ k)) 1) * ((min (Real.sqrt (τ k)) 1 / β k) * B) :=
        (hstep.trans (mul_le_mul_of_nonneg_left (hsub_le k) (div_nonneg hβk.le hmin_pos.le))).trans
          (mul_le_mul_of_nonneg_left hε_bd (div_nonneg hβk.le hmin_pos.le))
    _ = B := by field_simp [hβk.ne', hmin_pos.ne']

private lemma pdpmm_fejer_and_limit {c : Euc n} {Q D : SqMat n}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) {A : Mat[m, n]} {b : Euc m} {β₀ τ_inf : ℝ}
    {β τ ε δ : ℕ → ℝ} {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z)
    (hε_le : ∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * δ k)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ) {pStar : PrimalDualTriple n m}
    (hpStar : pStar ∈ zeroSet (kktOperator c Q D l u A b)) :
    (∀ k, metricNorm (pmmMetricOp n m (τ k)) (mkTriple (x k) (y k) (z k) - pStar) ≤
        (∑' j, δ j) + metricNorm (pmmMetricOp n m (τ 0)) (mkTriple (x 0) (y 0) (z 0) - pStar)) ∧
      ∃ L : ℝ, Tendsto (fun k ↦ metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x k) (y k) (z k) - pStar)) atTop (𝓝 L) := by
  let pk : ℕ → PrimalDualTriple n m := fun k ↦ mkTriple (x k) (y k) (z k)
  let Rk : ℕ → PrimalDualTriple n m →L[ℝ] PrimalDualTriple n m := fun k ↦ pmmMetricOp n m (τ k)
  let Pk : ℕ → PrimalDualTriple n m := fun k ↦ pmmProxOp c Q D l u A b (τ k) (β k) (pk k)
  have hT := isMaximalMonotone_kktOperator c hQ D hBox A b
  have ⟨hβ₀, hβ_ge, _, hτ_inf, hτ_ge, hτ_anti, _, _, _⟩ := hTraj
  have hfejer (k : ℕ) : metricNorm (Rk (k + 1)) (pk (k + 1) - pStar) ≤
      metricNorm (Rk k) (pk k - pStar) + δ k := by
    have hRk := isMetricOperator_pmmMetricOp (n := n) (m := m) (hτ_inf.trans_le (hτ_ge k))
    have htri : metricNorm (Rk k) (pk (k + 1) - pStar) ≤
        metricNorm (Rk k) (pk (k + 1) - Pk k) + metricNorm (Rk k) (Pk k - pStar) := by
      simpa [sub_add_sub_cancel] using metricNorm_add_le hRk (pk (k + 1) - Pk k) (Pk k - pStar)
    have hfirm : metricNorm (Rk k) (Pk k - pStar) ^ 2 +
        metricNorm (Rk k) (pk k - Pk k) ^ 2 ≤ metricNorm (Rk k) (pk k - pStar) ^ 2 :=
      hT.precondResolvent_firm_nonexpansive_zero hRk (hβ₀.trans_le (hβ_ge k)) hpStar (z := pk k)
    have herr := pdpmm_step_err_le_of_bound hQ hD_psd hD_diag hBox hTraj (hε_le k)
    refine (metricNorm_pmmMetricOp_mono (hτ_anti (Nat.le_succ k)) _).trans ?_
    nlinarith [sq_nonneg (metricNorm (Rk k) (pk k - Pk k)),
      metricNorm_nonneg (Rk k) (Pk k - pStar), metricNorm_nonneg (Rk k) (pk k - pStar)]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hrec : ∀ j, metricNorm (Rk j) (pk j - pStar) ≤
        (∑ i ∈ Finset.range j, δ i) + metricNorm (Rk 0) (pk 0 - pStar) := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ]; linarith [hfejer j]
    linarith [hrec k, hδ_sum.sum_le_tsum (Finset.range k) fun i _ ↦ hδ_nn i]
  · let tail : ℕ → ℝ := fun k ↦ ∑' j, δ (j + k)
    let a : ℕ → ℝ := fun k ↦ metricNorm (Rk k) (pk k - pStar) + tail k
    have htail_step (k : ℕ) : tail k = δ k + tail (k + 1) := by
      simpa [tail, Nat.add_assoc, Nat.add_comm 1] using
        ((summable_nat_add_iff k).mpr hδ_sum).tsum_eq_zero_add
    have ha_anti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
      dsimp only [a]; linarith [hfejer k, htail_step k]
    have ha_bdd : BddBelow (Set.range a) := ⟨0, fun _ ⟨k, hk⟩ ↦
      hk ▸ add_nonneg (metricNorm_nonneg _ _) (tsum_nonneg fun j ↦ hδ_nn (j + k))⟩
    have htail_zero : Tendsto tail atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' j, δ j)).sub hδ_sum.hasSum.tendsto_sum_nat
      rw [sub_self] at hsub; exact hsub.congr fun k ↦ by linarith [hδ_sum.sum_add_tsum_nat_add k]
    refine ⟨⨅ k, a k, ?_⟩
    have hsub := (tendsto_atTop_ciInf ha_anti ha_bdd).sub htail_zero
    rw [sub_zero] at hsub; exact hsub.congr fun k ↦ by dsimp only [a, pk, Rk]; ring

/-- **Global convergence of Algorithm `PD-PMM`**: under primal and dual feasibility and summable
weighted subproblem tolerances $\varepsilon_k \le \frac{\min\{\sqrt{\tau_k}, 1\}}{\beta_k}\delta_k$
($\delta_k \ge 0$, $\sum_k \delta_k < \infty$), the iterate sequence $(x_k, y_k, z_k)$ is bounded
and converges to a KKT triple solving both the primal and dual problems. -/
theorem pdpmm_isBounded_and_tendsto_solution (c : Euc n) {Q D : SqMat n}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal}
    (hBox : IsExtendedBox l u) {A : Mat[m, n]} {b : Euc m}
    (hPrimal : IsPrimalFeasible l u A b) (hDual : IsDualFeasible c Q D l u A b)
    {β₀ τ_inf : ℝ} {β τ ε δ : ℕ → ℝ} {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z)
    (hε_le : ∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * δ k)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ) :
    IsBounded (Set.range fun k ↦ mkTriple (x k) (y k) (z k)) ∧
      ∃ pStar ∈ zeroSet (kktOperator c Q D l u A b),
        Tendsto (fun k ↦ mkTriple (x k) (y k) (z k)) atTop (𝓝 pStar) ∧
          IsMinOn (primalObjective c Q D l u A b) Set.univ (tripleX pStar) ∧
          IsMaxOn (fun q : PrimalDualTriple n m ↦
            dualObjective c Q D l u A b (tripleX q) (tripleY q) (tripleZ q)) Set.univ pStar := by
  let pk : ℕ → PrimalDualTriple n m := fun k ↦ mkTriple (x k) (y k) (z k)
  let Rk : ℕ → PrimalDualTriple n m →L[ℝ] PrimalDualTriple n m := fun k ↦ pmmMetricOp n m (τ k)
  let Pk : ℕ → PrimalDualTriple n m := fun k ↦ pmmProxOp c Q D l u A b (τ k) (β k) (pk k)
  have hT := isMaximalMonotone_kktOperator c hQ D hBox A b
  have ⟨hβ₀, hβ_ge, _, hτ_inf, hτ_ge, hτ_anti, _, _, _⟩ := hTraj
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ hβ₀.trans_le (hβ_ge k)
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ hτ_inf.trans_le (hτ_ge k)
  have hRk : ∀ k, IsMetricOperator (Rk k) (min (τ k) 1) (max (τ k) 1) :=
    fun k ↦ isMetricOperator_pmmMetricOp (hτ_pos k)
  have herr : ∀ k, metricNorm (Rk k) (pk (k + 1) - Pk k) ≤ δ k :=
    fun k ↦ pdpmm_step_err_le_of_bound hQ hD_psd hD_diag hBox hTraj (hε_le k)
  have hc_min_pos : 0 < Real.sqrt (min τ_inf 1) := Real.sqrt_pos.mpr (lt_min hτ_inf zero_lt_one)
  have hnorm_le_Rk (k : ℕ) (v : PrimalDualTriple n m) :
      Real.sqrt (min τ_inf 1) * ‖v‖ ≤ metricNorm (Rk k) v :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_min_right 1 (hτ_ge k)))
      (norm_nonneg v)).trans (sqrt_lower_mul_norm_le_metricNorm (hRk k) v)
  obtain ⟨p₀, hp₀⟩ :=
    nonempty_zeroSet_kktOperator_of_feasible c hQ hD_psd hD_diag hBox hPrimal hDual
  obtain ⟨hbound_p₀, L, hL⟩ :=
    pdpmm_fejer_and_limit hQ hD_psd hD_diag hBox hTraj hε_le hδ_nn hδ_sum hp₀
  have hbdd : IsBounded (Set.range pk) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨((∑' j, δ j) + metricNorm (Rk 0) (pk 0 - p₀)) / Real.sqrt (min τ_inf 1) + ‖p₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 := (le_div_iff₀' hc_min_pos).mpr ((hnorm_le_Rk k (pk k - p₀)).trans (hbound_p₀ k))
    linarith [show ‖pk k‖ ≤ ‖pk k - p₀‖ + ‖p₀‖ by
      simpa [sub_add_cancel] using norm_add_le (pk k - p₀) p₀]
  refine ⟨hbdd, ?_⟩
  have hfirm_p₀ (k : ℕ) : metricNorm (Rk k) (Pk k - p₀) ^ 2 +
      metricNorm (Rk k) (pk k - Pk k) ^ 2 ≤ metricNorm (Rk k) (pk k - p₀) ^ 2 :=
    hT.precondResolvent_firm_nonexpansive_zero (hRk k) (hβ_pos k) hp₀ (z := pk k)
  have hPk_tendsto : Tendsto (fun k ↦ metricNorm (Rk k) (Pk k - p₀)) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (hL.comp (tendsto_add_atTop_nat 1)).sub hδ_sum.tendsto_atTop_zero) hL
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have htri : metricNorm (Rk k) (pk (k + 1) - p₀) ≤
          metricNorm (Rk k) (pk (k + 1) - Pk k) + metricNorm (Rk k) (Pk k - p₀) := by
        simpa [sub_add_sub_cancel] using metricNorm_add_le (hRk k) (pk (k + 1) - Pk k) (Pk k - p₀)
      linarith [metricNorm_pmmMetricOp_mono (hτ_anti (Nat.le_succ k)) (pk (k + 1) - p₀), herr k]
    · nlinarith [hfirm_p₀ k, sq_nonneg (metricNorm (Rk k) (pk k - Pk k)),
        metricNorm_nonneg (Rk k) (Pk k - p₀), metricNorm_nonneg (Rk k) (pk k - p₀)]
  have hdiff_zero : Tendsto (fun k ↦ ‖pk k - Pk k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ metricNorm (Rk k) (pk k - Pk k) ^ 2) atTop (𝓝 0) := squeeze_zero
      (g := fun k ↦ metricNorm (Rk k) (pk k - p₀) ^ 2 - metricNorm (Rk k) (Pk k - p₀) ^ 2)
      (fun _ ↦ sq_nonneg _) (fun k ↦ by linarith [hfirm_p₀ k])
      (by simpa using (hL.pow 2).sub (hPk_tendsto.pow 2))
    have h1 : Tendsto (fun k ↦ metricNorm (Rk k) (pk k - Pk k)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
        (fun k ↦ Real.sqrt_sq (metricNorm_nonneg _ _))
    exact squeeze_zero (g := fun k ↦ metricNorm (Rk k) (pk k - Pk k) / Real.sqrt (min τ_inf 1))
      (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀' hc_min_pos).mpr (hnorm_le_Rk k (pk k - Pk k)))
      (by simpa using h1.div_const (Real.sqrt (min τ_inf 1)))
  obtain ⟨R_ball, hR_ball⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨pStar, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : PrimalDualTriple n m) R_ball).tendsto_subseq fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR_ball (pk k) (mem_range_self k)
  have hPk_sub : Tendsto (fun j ↦ Pk (φ j)) atTop (𝓝 pStar) := by
    have h := hφ_tendsto.sub
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_zero.comp hφ_mono.tendsto_atTop))
    rw [sub_zero] at h
    exact h.congr fun j ↦ by change pk (φ j) - (pk (φ j) - Pk (φ j)) = Pk (φ j); abel
  have hRk_op_le (k : ℕ) (v : PrimalDualTriple n m) : ‖Rk k v‖ ≤ max (τ 0) 1 * ‖v‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (norm_nonneg v))
    rw [norm_sq_primalDualTriple, mul_pow, norm_sq_primalDualTriple]
    simp only [Rk, tripleX_pmmMetricOp, tripleY_pmmMetricOp, tripleZ_pmmMetricOp,
      norm_smul, Real.norm_of_nonneg (hτ_pos k).le, mul_pow]
    have hτk_sq : τ k ^ 2 ≤ max (τ 0) 1 ^ 2 :=
      pow_le_pow_left₀ (hτ_pos k).le ((hτ_anti (Nat.zero_le k)).trans (le_max_left _ _)) 2
    have h1_sq : 1 ≤ max (τ 0) 1 ^ 2 := by
      have h1 : (1 : ℝ) ≤ max (τ 0) 1 := le_max_right _ _; nlinarith
    nlinarith [sq_nonneg ‖tripleX v‖, sq_nonneg ‖tripleY v‖, sq_nonneg ‖tripleZ v‖]
  have hw_zero : Tendsto (fun j ↦ (1 / β (φ j)) • Rk (φ j) (pk (φ j) - Pk (φ j))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
      (g := fun j ↦ (1 / β₀) * (max (τ 0) 1 * ‖pk (φ j) - Pk (φ j)‖)) (fun _ ↦ norm_nonneg _)
      (fun j ↦ ?_) (by simpa using
        (((hdiff_zero.comp hφ_mono.tendsto_atTop).const_mul (max (τ 0) 1)).const_mul (1 / β₀))))
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hβ_pos (φ j)).le)]
    exact mul_le_mul (one_div_le_one_div_of_le hβ₀ (hβ_ge (φ j)))
      (hRk_op_le (φ j) (pk (φ j) - Pk (φ j))) (norm_nonneg _) (one_div_nonneg.mpr hβ₀.le)
  have hpStar_mem : pStar ∈ zeroSet (kktOperator c Q D l u A b) :=
    hT.mem_of_monotone fun q v hv ↦
      ge_of_tendsto ((hPk_sub.sub tendsto_const_nhds).inner (hw_zero.sub tendsto_const_nhds))
        (Eventually.of_forall fun j ↦
          hT.isSetMonotone (hT.precondResolvent_mem (hRk (φ j)) (hβ_pos (φ j)) (pk (φ j))) hv)
  obtain ⟨_, L', hL'⟩ :=
    pdpmm_fejer_and_limit hQ hD_psd hD_diag hBox hTraj hε_le hδ_nn hδ_sum hpStar_mem
  have hL'_sub : Tendsto (fun j ↦ metricNorm (Rk (φ j)) (pk (φ j) - pStar)) atTop (𝓝 0) :=
    squeeze_zero (g := fun j ↦ Real.sqrt (max (τ 0) 1) * ‖pk (φ j) - pStar‖)
      (fun _ ↦ metricNorm_nonneg _ _)
      (fun j ↦ (metricNorm_pmmMetricOp_mono (hτ_anti (Nat.zero_le (φ j))) _).trans
        (metricNorm_le_sqrt_upper_mul_norm (hRk 0) _))
      (by simpa using
        (tendsto_iff_norm_sub_tendsto_zero.mp hφ_tendsto).const_mul (Real.sqrt (max (τ 0) 1)))
  rw [tendsto_nhds_unique (hL'.comp hφ_mono.tendsto_atTop) hL'_sub] at hL'
  have hpk_tendsto : Tendsto pk atTop (𝓝 pStar) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (g := fun k ↦ metricNorm (Rk k) (pk k - pStar) / Real.sqrt (min τ_inf 1))
      (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀' hc_min_pos).mpr (hnorm_le_Rk k (pk k - pStar)))
      (by simpa using hL'.div_const (Real.sqrt (min τ_inf 1)))
  have hpStar_eta : mkTriple (tripleX pStar) (tripleY pStar) (tripleZ pStar) = pStar :=
    mkTriple_eta pStar
  have hopt := (mem_zeroSet_kktOperator_iff_primal_dual_opt hQ c D hBox A b
    (tripleX pStar) (tripleY pStar) (tripleZ pStar)).mp (hpStar_eta.symm ▸ hpStar_mem)
  rw [hpStar_eta] at hopt; exact ⟨pStar, hpStar_mem, hpk_tendsto, hopt.1, hopt.2.1⟩

/-- Per-iteration contraction factor $\mu_k$ of Algorithm `PD-PMM` with
$\gamma_k = \max\{\tau_k, 1\}$. -/
noncomputable def pdpmmContractionRate (κ τ_k β_k δ'_k : ℝ) : ℝ :=
  pPPAContractionRate κ (max τ_k 1) β_k δ'_k

theorem pdpmmContractionRate_def (κ τ_k β_k δ'_k : ℝ) :
    pdpmmContractionRate κ τ_k β_k δ'_k = pPPAContractionRate κ (max τ_k 1) β_k δ'_k := rfl

/-- Explicit algebraic formula for `pdpmmContractionRate`. -/
theorem pdpmmContractionRate_eq (κ τ_k β_k δ'_k : ℝ) :
    pdpmmContractionRate κ τ_k β_k δ'_k = (1 - δ'_k)⁻¹ * (δ'_k + (1 + δ'_k) *
      (κ * max τ_k 1 / Real.sqrt (β_k ^ 2 + κ ^ 2 * max τ_k 1 ^ 2))) := by
  rw [pdpmmContractionRate_def, pPPAContractionRate_def]; ring

/-- Finite-penalty limit of `pdpmmContractionRate` when $\beta_k \to \beta_\infty > 0$,
$\tau_k \to \tau_\infty$, and $\delta'_k \to 0$. -/
theorem tendsto_pdpmmContractionRate_nhds {κ τ_inf β_inf : ℝ} {τ β δ' : ℕ → ℝ}
    (hβ_inf : 0 < β_inf) (hτ : Tendsto τ atTop (𝓝 τ_inf))
    (hβ : Tendsto β atTop (𝓝 β_inf)) (hδ' : Tendsto δ' atTop (𝓝 0)) :
    Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop
        (𝓝 (κ * max τ_inf 1 / Real.sqrt (β_inf ^ 2 + κ ^ 2 * max τ_inf 1 ^ 2))) ∧
      κ * max τ_inf 1 / Real.sqrt (β_inf ^ 2 + κ ^ 2 * max τ_inf 1 ^ 2) < 1 := by
  refine ⟨?_, pPPAContractionRate_limit_lt_one hβ_inf⟩
  have hγ : Tendsto (fun k ↦ max (τ k) 1) atTop (𝓝 (max τ_inf 1)) := hτ.max tendsto_const_nhds
  have hd_pos : 0 < Real.sqrt (β_inf ^ 2 + κ ^ 2 * max τ_inf 1 ^ 2) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hβ_inf) (by positivity))
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ').inv₀ (by norm_num)
  have hrad := (Real.continuous_sqrt.tendsto _).comp
    ((hβ.pow 2).add ((hγ.pow 2).const_mul (κ ^ 2)))
  simpa [pdpmmContractionRate_eq] using h1.mul (hδ'.add
    (((tendsto_const_nhds (x := (1 : ℝ))).add hδ').mul ((hγ.const_mul κ).div hrad hd_pos.ne')))

/-- Infinite-penalty Q-superlinear limit of `pdpmmContractionRate`: when `τ` is antitone,
$\beta_k \to +\infty$, and $\delta'_k \to 0$, $\mu_k \to 0$. -/
theorem tendsto_pdpmmContractionRate_atTop {κ : ℝ} {τ β δ' : ℕ → ℝ}
    (hτ_anti : Antitone τ) (hβ : Tendsto β atTop atTop) (hδ' : Tendsto δ' atTop (𝓝 0)) :
    Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop (𝓝 0) := by
  have hd : Tendsto (fun k ↦ Real.sqrt (β k ^ 2 + κ ^ 2 * max (τ k) 1 ^ 2)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_abs_self (β k)).trans <|
      (Real.sqrt_sq_eq_abs (β k)).symm.trans_le <|
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))) hβ
  have hinv := tendsto_inv_atTop_zero.comp hd
  have hfrac : Tendsto (fun k ↦ κ * max (τ k) 1 /
      Real.sqrt (β k ^ 2 + κ ^ 2 * max (τ k) 1 ^ 2)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
      (g := fun k ↦ (|κ| * max (τ 0) 1) * (Real.sqrt (β k ^ 2 + κ ^ 2 * max (τ k) 1 ^ 2))⁻¹)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hinv.const_mul (|κ| * max (τ 0) 1))
    rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul,
      abs_of_nonneg (zero_le_one.trans (le_max_right (τ k) 1)),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le_max_right 1 (hτ_anti (Nat.zero_le k))) (abs_nonneg κ))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ').inv₀ (by norm_num)
  simpa [pdpmmContractionRate_eq] using
    h1.mul (hδ'.add (((tendsto_const_nhds (x := (1 : ℝ))).add hδ').mul hfrac))

/-- Monotone decrease of `pdpmmContractionRate` for monotone `β`, antitone `τ`, and antitone
`δ'` in `[0, 1)`. -/
theorem pdpmmContractionRate_mono {κ : ℝ} (hκ : 0 ≤ κ)
    {τ β δ' : ℕ → ℝ} (hβ₀ : 0 < β 0) (hβ_mono : Monotone β) (hτ_anti : Antitone τ)
    (hδ'_nn : ∀ k, 0 ≤ δ' k) (hδ'₀_lt : δ' 0 < 1) (hδ'_anti : Antitone δ') (k : ℕ) :
    pdpmmContractionRate κ (τ k) (β k) (δ' k) ≤ pdpmmContractionRate κ (τ 0) (β 0) (δ' 0) := by
  set γk := max (τ k) 1; set γ0 := max (τ 0) 1
  have hγk_pos : 0 < γk := zero_lt_one.trans_le (le_max_right _ _)
  have hγ_le : γk ≤ γ0 := max_le_max_right 1 (hτ_anti (Nat.zero_le k))
  have hβ_le : β 0 ≤ β k := hβ_mono (Nat.zero_le k)
  have hβk_pos : 0 < β k := hβ₀.trans_le hβ_le
  set θk := κ * γk / Real.sqrt (β k ^ 2 + κ ^ 2 * γk ^ 2)
  set θ0 := κ * γ0 / Real.sqrt (β 0 ^ 2 + κ ^ 2 * γ0 ^ 2)
  have hden_k : 0 < β k ^ 2 + κ ^ 2 * γk ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hβk_pos) (by positivity)
  have hden_0 : 0 < β 0 ^ 2 + κ ^ 2 * γ0 ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hβ₀) (by positivity)
  have hθk_nn : 0 ≤ θk := div_nonneg (mul_nonneg hκ hγk_pos.le) (Real.sqrt_nonneg _)
  have hθ0_nn : 0 ≤ θ0 := div_nonneg (mul_nonneg hκ (hγk_pos.le.trans hγ_le)) (Real.sqrt_nonneg _)
  have hθ_sq : θk ^ 2 ≤ θ0 ^ 2 := by
    dsimp only [θk, θ0]
    rw [div_pow, div_pow, Real.sq_sqrt hden_k.le, Real.sq_sqrt hden_0.le,
      div_le_div_iff₀ hden_k hden_0]
    have hprod : γk ^ 2 * β 0 ^ 2 ≤ γ0 ^ 2 * β k ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hγk_pos.le hγ_le 2) (pow_le_pow_left₀ hβ₀.le hβ_le 2)
        (sq_nonneg _) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hprod (sq_nonneg κ),
      show (κ * γk) ^ 2 * (β 0 ^ 2 + κ ^ 2 * γ0 ^ 2) =
        κ ^ 2 * (γk ^ 2 * β 0 ^ 2) + κ ^ 4 * γk ^ 2 * γ0 ^ 2 by ring,
      show (κ * γ0) ^ 2 * (β k ^ 2 + κ ^ 2 * γk ^ 2) =
        κ ^ 2 * (γ0 ^ 2 * β k ^ 2) + κ ^ 4 * γk ^ 2 * γ0 ^ 2 by ring]
  have hθ_le : θk ≤ θ0 := by nlinarith
  have hδ'_le : δ' k ≤ δ' 0 := hδ'_anti (Nat.zero_le k)
  have h1m0 : 0 < 1 - δ' 0 := sub_pos.mpr hδ'₀_lt
  rw [pdpmmContractionRate_eq, pdpmmContractionRate_eq]
  exact mul_le_mul (inv_anti₀ h1m0 (by linarith)) (by nlinarith [hδ'_nn k])
    (by nlinarith [hδ'_nn k]) (inv_nonneg.mpr h1m0.le)

private lemma pdpmm_contraction_step (c : Euc n) {Q D : SqMat n} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    {A : Mat[m, n]} {b : Euc m} (hPrimal : IsPrimalFeasible l u A b)
    (hDual : IsDualFeasible c Q D l u A b) {β₀ τ_inf r κ : ℝ} {β τ ε δ δ' : ℕ → ℝ}
    {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ) (hδ'_nn : ∀ k, 0 ≤ δ' k) (hδ'_lt : ∀ k, δ' k < 1)
    (hε_super : ∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * min (δ k)
      (δ' k * metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) - mkTriple (x k) (y k) (z k))))
    (hκ : 0 < κ) (hsubreg : ∀ q : PrimalDualTriple n m,
      Metric.infDist q (zeroSet (kktOperator c Q D l u A b)) ≤ r →
      (kktOperator c Q D l u A b q).Nonempty →
      Metric.infDist q (zeroSet (kktOperator c Q D l u A b)) ≤
        κ * Metric.infDist 0 (kktOperator c Q D l u A b q))
    (hinit : metricInfDist (pmmMetricOp n m (τ 0)) (mkTriple (x 0) (y 0) (z 0))
      (zeroSet (kktOperator c Q D l u A b)) ≤ r - ∑' k, δ k) (k : ℕ) :
    metricInfDist (pmmMetricOp n m (τ (k + 1))) (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)))
        (zeroSet (kktOperator c Q D l u A b)) ≤
      pdpmmContractionRate κ (τ k) (β k) (δ' k) *
        metricInfDist (pmmMetricOp n m (τ k)) (mkTriple (x k) (y k) (z k))
          (zeroSet (kktOperator c Q D l u A b)) := by
  let Λ := zeroSet (kktOperator c Q D l u A b)
  let pk : ℕ → PrimalDualTriple n m := fun j ↦ mkTriple (x j) (y j) (z j)
  let Rk : ℕ → PrimalDualTriple n m →L[ℝ] PrimalDualTriple n m := fun j ↦ pmmMetricOp n m (τ j)
  let Pk : ℕ → PrimalDualTriple n m := fun j ↦ pmmProxOp c Q D l u A b (τ j) (β j) (pk j)
  have hT := isMaximalMonotone_kktOperator c hQ D hBox A b
  have hΛ : Λ.Nonempty :=
    nonempty_zeroSet_kktOperator_of_feasible c hQ hD_psd hD_diag hBox hPrimal hDual
  have ⟨hβ₀, hβ_ge, _, hτ_inf, hτ_ge, hτ_anti, _, _, _⟩ := hTraj
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ hβ₀.trans_le (hβ_ge j)
  have hRk : ∀ j, IsMetricOperator (Rk j) (min (τ j) 1) (max (τ j) 1) :=
    fun j ↦ isMetricOperator_pmmMetricOp (hτ_inf.trans_le (hτ_ge j))
  have herr_min : ∀ j, metricNorm (Rk j) (pk (j + 1) - Pk j) ≤
      min (δ j) (δ' j * metricNorm (Rk j) (pk (j + 1) - pk j)) :=
    fun j ↦ pdpmm_step_err_le_of_bound hQ hD_psd hD_diag hBox hTraj (hε_super j)
  have herr_δ (j : ℕ) := (herr_min j).trans (min_le_left _ _)
  have herr_δ' (j : ℕ) := (herr_min j).trans (min_le_right _ _)
  have hdist_partial : ∀ j, metricInfDist (Rk j) (pk j) Λ ≤
      (∑ i ∈ Finset.range j, δ i) + metricInfDist (Rk 0) (pk 0) Λ := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hprox_le := hT.metricInfDist_precondResolvent_le (hRk j) hΛ (hβ_pos j) (pk j)
      change metricInfDist (Rk j) (Pk j) Λ ≤ metricInfDist (Rk j) (pk j) Λ at hprox_le
      linarith [metricInfDist_pmmMetricOp_mono (hτ_anti (Nat.le_succ j)) (pk (j + 1)) Λ,
        metricInfDist_triangle (hRk j) hΛ (pk (j + 1)) (Pk j), herr_δ j]
  have hδk_le_r : δ k + metricInfDist (Rk k) (pk k) Λ ≤ r := by
    have hsum_le := hδ_sum.sum_le_tsum (Finset.range (k + 1)) fun i _ ↦ hδ_nn i
    rw [Finset.sum_range_succ] at hsum_le; linarith [hdist_partial k]
  let M := Rk k; let J := precondResolvent M (kktOperator c Q D l u A b) (β k)
  let zRec : ℕ → PrimalDualTriple n m := fun n_idx ↦
    Nat.rec (pk k) (fun idx prev ↦ if idx = 0 then pk (k + 1) else J prev) n_idx
  let εStep : ℕ → ℝ := fun n_idx ↦ if n_idx = 0 then r - metricInfDist M (pk k) Λ else 0
  have hεStep_nn (j : ℕ) : 0 ≤ εStep j := by dsimp only [εStep]; split_ifs <;> linarith [hδ_nn k]
  have hεStep_sum : Summable εStep := summable_of_ne_finset_zero (s := {0}) fun j hj ↦
    ite_eq_right_iff.mpr fun h0 ↦ absurd (Finset.mem_singleton.mpr h0) hj
  have hεStep_tsum : (∑' j, εStep j) = r - metricInfDist M (pk k) Λ := by
    rw [tsum_eq_single 0 (fun j hj ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj)]; simp
  have hzA (j : ℕ) : metricNorm M (zRec (j + 1) - J (zRec j)) ≤ εStep j := by
    cases j with
    | zero => simp only [zRec, εStep, ↓reduceIte]; exact (herr_δ k).trans (by linarith)
    | succ j' =>
      change metricNorm M (J (zRec (j' + 1)) - J (zRec (j' + 1))) ≤ εStep (j' + 1)
      rw [sub_self, metricNorm_zero]; exact hεStep_nn (j' + 1)
  have hzB (j : ℕ) : metricNorm M (zRec (j + 1) - J (zRec j)) ≤
      δ' k * metricNorm M (zRec (j + 1) - zRec j) := by
    cases j with
    | zero => simp only [zRec, ↓reduceIte]; exact herr_δ' k
    | succ j' =>
      change metricNorm M (J (zRec (j' + 1)) - J (zRec (j' + 1))) ≤ _
      rw [sub_self, metricNorm_zero]; exact mul_nonneg (hδ'_nn k) (metricNorm_nonneg M _)
  have hsubreg_elem : ∀ w : PrimalDualTriple n m,
      Metric.infDist w Λ ≤ (∑' j, εStep j) + metricInfDist M (zRec 0) Λ →
      ∀ v ∈ kktOperator c Q D l u A b w, Metric.infDist w Λ ≤ κ * ‖v‖ := fun w hw v hv ↦ by
    have hw_r : Metric.infDist w Λ ≤ r := by
      have hz0 : zRec 0 = pk k := rfl; rwa [hz0, hεStep_tsum, sub_add_cancel] at hw
    exact (hsubreg w hw_r ⟨v, hv⟩).trans (mul_le_mul_of_nonneg_left
      ((Metric.infDist_le_dist_of_mem hv).trans_eq (dist_zero_left v)) hκ.le)
  have hcontr_k := pppa_linear_contraction_of_euc_subregular_ball (hRk k) hT hΛ (σ := fun _ ↦ β k)
    (δ := fun _ ↦ δ' k) (fun _ ↦ hβ_pos k) hκ (le_max_right (τ k) 1) hεStep_nn hεStep_sum hzA
    (fun _ ↦ hδ'_nn k) (fun _ ↦ hδ'_lt k) hzB hsubreg_elem 0
  have hz0 : zRec 0 = pk k := rfl; have hz1 : zRec (0 + 1) = pk (k + 1) := rfl
  rw [hz0, hz1] at hcontr_k
  exact (metricInfDist_pmmMetricOp_mono (hτ_anti (Nat.le_succ k)) (pk (k + 1)) Λ).trans hcontr_k

/-- **Local linear and superlinear error decay of Algorithm `PD-PMM`**: under Euclidean metric
subregularity with modulus `κ > 0` on radius `r`, initial distance
$\mathrm{dist}_{R_0}((x_0, y_0, z_0), T_\ell^{-1}(0)) \le r - \sum_k \delta_k$, and summable
$\delta_k, \delta'_k$, every step contracts by $\mu_k$ and $\mu_k$ converges to
$\mu_\infty < 1$ (for bounded $\beta_k \to \beta_\infty > 0$) or `0` (for $\beta_k \to +\infty$). -/
theorem pdpmm_local_superlinear_decay (c : Euc n) {Q D : SqMat n} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    {A : Mat[m, n]} {b : Euc m} (hPrimal : IsPrimalFeasible l u A b)
    (hDual : IsDualFeasible c Q D l u A b) {β₀ τ_inf r κ : ℝ} {β τ ε δ δ' : ℕ → ℝ}
    {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hδ'_nn : ∀ k, 0 ≤ δ' k) (hδ'_lt : ∀ k, δ' k < 1) (hδ'_sum : Summable δ')
    (hε_super : ∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * min (δ k)
      (δ' k * metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) - mkTriple (x k) (y k) (z k))))
    (hκ : 0 < κ) (hsubreg : ∀ q : PrimalDualTriple n m,
      Metric.infDist q (zeroSet (kktOperator c Q D l u A b)) ≤ r →
      (kktOperator c Q D l u A b q).Nonempty →
      Metric.infDist q (zeroSet (kktOperator c Q D l u A b)) ≤
        κ * Metric.infDist 0 (kktOperator c Q D l u A b q))
    (hinit : metricInfDist (pmmMetricOp n m (τ 0)) (mkTriple (x 0) (y 0) (z 0))
      (zeroSet (kktOperator c Q D l u A b)) ≤ r - ∑' k, δ k) :
    (∀ k, metricInfDist (pmmMetricOp n m (τ (k + 1))) (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)))
        (zeroSet (kktOperator c Q D l u A b)) ≤
      pdpmmContractionRate κ (τ k) (β k) (δ' k) *
        metricInfDist (pmmMetricOp n m (τ k)) (mkTriple (x k) (y k) (z k))
          (zeroSet (kktOperator c Q D l u A b))) ∧
      (∀ τ_lim β_lim, Tendsto τ atTop (𝓝 τ_lim) → 0 < β_lim → Tendsto β atTop (𝓝 β_lim) →
        Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop
          (𝓝 (κ * max τ_lim 1 / Real.sqrt (β_lim ^ 2 + κ ^ 2 * max τ_lim 1 ^ 2)))) ∧
      (Tendsto β atTop atTop →
        Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop (𝓝 0)) := by
  have ⟨_, _, _, _, _, hτ_anti, _, _, _⟩ := hTraj
  exact ⟨pdpmm_contraction_step c hQ hD_psd hD_diag hBox hPrimal hDual hTraj
      hδ_nn hδ_sum hδ'_nn hδ'_lt hε_super hκ hsubreg hinit,
    fun _ _ hτ_lim hβ_pos hβ_lim ↦
      (tendsto_pdpmmContractionRate_nhds hβ_pos hτ_lim hβ_lim hδ'_sum.tendsto_atTop_zero).1,
    fun hβ_inf ↦ tendsto_pdpmmContractionRate_atTop hτ_anti hβ_inf hδ'_sum.tendsto_atTop_zero⟩

/-- Self-contained local superlinear convergence corollary combining polyhedral KKT subregularity
(`exists_infDist_error_bound_kktOperator`) directly whenever $r > \sum_k \delta_k$. -/
theorem pdpmm_local_superlinear_decay_of_radius (c : Euc n) {Q D : SqMat n} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    {A : Mat[m, n]} {b : Euc m} (hPrimal : IsPrimalFeasible l u A b)
    (hDual : IsDualFeasible c Q D l u A b) {β₀ τ_inf r : ℝ} {β τ ε δ δ' : ℕ → ℝ}
    {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hδ'_nn : ∀ k, 0 ≤ δ' k) (hδ'_lt : ∀ k, δ' k < 1) (hδ'_sum : Summable δ')
    (hr : (∑' k, δ k) < r)
    (hε_super : ∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * min (δ k)
      (δ' k * metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) - mkTriple (x k) (y k) (z k))))
    (hinit : metricInfDist (pmmMetricOp n m (τ 0)) (mkTriple (x 0) (y 0) (z 0))
      (zeroSet (kktOperator c Q D l u A b)) ≤ r - ∑' k, δ k) :
    ∃ κ > 0,
      (∀ k, metricInfDist (pmmMetricOp n m (τ (k + 1)))
          (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)))
          (zeroSet (kktOperator c Q D l u A b)) ≤
        pdpmmContractionRate κ (τ k) (β k) (δ' k) *
          metricInfDist (pmmMetricOp n m (τ k)) (mkTriple (x k) (y k) (z k))
            (zeroSet (kktOperator c Q D l u A b))) ∧
      (∀ τ_lim β_lim, Tendsto τ atTop (𝓝 τ_lim) → 0 < β_lim → Tendsto β atTop (𝓝 β_lim) →
        Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop
          (𝓝 (κ * max τ_lim 1 / Real.sqrt (β_lim ^ 2 + κ ^ 2 * max τ_lim 1 ^ 2)))) ∧
      (Tendsto β atTop atTop →
        Tendsto (fun k ↦ pdpmmContractionRate κ (τ k) (β k) (δ' k)) atTop (𝓝 0)) := by
  obtain ⟨κ, hκ, hsubreg⟩ := exists_infDist_error_bound_kktOperator c Q hD_psd hD_diag l u A b
    ((tsum_nonneg hδ_nn).trans_lt hr)
  exact ⟨κ, hκ, pdpmm_local_superlinear_decay c hQ hD_psd hD_diag hBox hPrimal hDual
    hTraj hδ_nn hδ_sum hδ'_nn hδ'_lt hδ'_sum hε_super hκ hsubreg hinit⟩

/-- **Global linear convergence of Algorithm `PD-PMM` when $\mu_0 < 1$**: if `δ'` is antitone in
`[0, 1)` and $\mu_0 = \mathrm{pdpmmContractionRate}(\kappa, \tau_0, \beta_0, \delta'_0) < 1$, then
both $\mathrm{dist}_{R_k}(p_k, T_\ell^{-1}(0))$ and $\mathrm{dist}(p_k, T_\ell^{-1}(0))$ decay
globally at the geometric rate $\mu_0^k$ from `k = 0`. -/
theorem pdpmm_global_linear_decay_of_rate_lt_one (c : Euc n) {Q D : SqMat n} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag) {l u : Fin n → EReal} (hBox : IsExtendedBox l u)
    {A : Mat[m, n]} {b : Euc m} (hPrimal : IsPrimalFeasible l u A b)
    (hDual : IsDualFeasible c Q D l u A b) {β₀ τ_inf r κ : ℝ} {β τ ε δ δ' : ℕ → ℝ}
    {x : ℕ → Euc n} {y : ℕ → Euc m} {z : ℕ → Euc n}
    (hTraj : IsPDPMMTrajectory c Q D l u A b β₀ τ_inf β τ ε x y z)
    (hδ_nn : ∀ k, 0 ≤ δ k) (hδ_sum : Summable δ)
    (hδ'_nn : ∀ k, 0 ≤ δ' k) (hδ'_lt : ∀ k, δ' k < 1) (hδ'_anti : Antitone δ')
    (hε_super : ∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * min (δ k)
      (δ' k * metricNorm (pmmMetricOp n m (τ k))
        (mkTriple (x (k + 1)) (y (k + 1)) (z (k + 1)) - mkTriple (x k) (y k) (z k))))
    (hκ : 0 < κ) (hsubreg : ∀ q : PrimalDualTriple n m,
      Metric.infDist q (zeroSet (kktOperator c Q D l u A b)) ≤ r →
      (kktOperator c Q D l u A b q).Nonempty →
      Metric.infDist q (zeroSet (kktOperator c Q D l u A b)) ≤
        κ * Metric.infDist 0 (kktOperator c Q D l u A b q))
    (hinit : metricInfDist (pmmMetricOp n m (τ 0)) (mkTriple (x 0) (y 0) (z 0))
      (zeroSet (kktOperator c Q D l u A b)) ≤ r - ∑' k, δ k)
    (hμ₀_lt : pdpmmContractionRate κ (τ 0) (β 0) (δ' 0) < 1) (k : ℕ) :
    let μ₀ := pdpmmContractionRate κ (τ 0) (β 0) (δ' 0)
    let Λ := zeroSet (kktOperator c Q D l u A b)
    let d₀ := metricInfDist (pmmMetricOp n m (τ 0)) (mkTriple (x 0) (y 0) (z 0)) Λ
    μ₀ < 1 ∧ metricInfDist (pmmMetricOp n m (τ k)) (mkTriple (x k) (y k) (z k)) Λ ≤ μ₀ ^ k * d₀ ∧
      Metric.infDist (mkTriple (x k) (y k) (z k)) Λ ≤
        (d₀ / Real.sqrt (min τ_inf 1)) * μ₀ ^ k := by
  intro μ₀ Λ d₀
  have ⟨hβ₀, hβ_ge, hβ_mono, hτ_inf, hτ_ge, hτ_anti, _, _, _⟩ := hTraj
  have hΛ : Λ.Nonempty :=
    nonempty_zeroSet_kktOperator_of_feasible c hQ hD_psd hD_diag hBox hPrimal hDual
  have hμ₀_nn : 0 ≤ μ₀ := by
    dsimp only [μ₀]; rw [pdpmmContractionRate_eq]
    have h1m : 0 < 1 - δ' 0 := sub_pos.mpr (hδ'_lt 0)
    have hθ0 : 0 ≤ κ * max (τ 0) 1 / Real.sqrt (β 0 ^ 2 + κ ^ 2 * max (τ 0) 1 ^ 2) :=
      div_nonneg (mul_nonneg hκ.le (zero_le_one.trans (le_max_right _ _))) (Real.sqrt_nonneg _)
    exact mul_nonneg (inv_nonneg.mpr h1m.le)
      (add_nonneg (hδ'_nn 0) (mul_nonneg (by linarith [hδ'_nn 0]) hθ0))
  have hgeom : ∀ j, metricInfDist (pmmMetricOp n m (τ j)) (mkTriple (x j) (y j) (z j)) Λ ≤
      μ₀ ^ j * d₀ := by
    intro j; induction j with
    | zero => simp [d₀]
    | succ j ih =>
      have hstep := pdpmm_contraction_step c hQ hD_psd hD_diag hBox hPrimal hDual
        hTraj hδ_nn hδ_sum hδ'_nn hδ'_lt hε_super hκ hsubreg hinit j
      have hmono := pdpmmContractionRate_mono hκ.le (hβ₀.trans_le (hβ_ge 0)) hβ_mono hτ_anti
        hδ'_nn (hδ'_lt 0) hδ'_anti j
      calc metricInfDist (pmmMetricOp n m (τ (j + 1)))
              (mkTriple (x (j + 1)) (y (j + 1)) (z (j + 1))) Λ
          ≤ μ₀ * metricInfDist (pmmMetricOp n m (τ j)) (mkTriple (x j) (y j) (z j)) Λ :=
            hstep.trans (mul_le_mul_of_nonneg_right hmono (metricInfDist_nonneg _ _ _))
        _ ≤ μ₀ * (μ₀ ^ j * d₀) := mul_le_mul_of_nonneg_left ih hμ₀_nn
        _ = μ₀ ^ (j + 1) * d₀ := by rw [pow_succ']; ring
  refine ⟨hμ₀_lt, hgeom k, ?_⟩
  have hc_pos : 0 < Real.sqrt (min τ_inf 1) := Real.sqrt_pos.mpr (lt_min hτ_inf zero_lt_one)
  have hlow := sqrt_lower_mul_infDist_le_metricInfDist
    (isMetricOperator_pmmMetricOp (n := n) (m := m) (hτ_inf.trans_le (hτ_ge k))) hΛ
    (mkTriple (x k) (y k) (z k))
  have hprod : Real.sqrt (min τ_inf 1) * Metric.infDist (mkTriple (x k) (y k) (z k)) Λ ≤
      μ₀ ^ k * d₀ :=
    ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (min_le_min_right 1 (hτ_ge k)))
      Metric.infDist_nonneg).trans hlow).trans (hgeom k)
  rw [show (d₀ / Real.sqrt (min τ_inf 1)) * μ₀ ^ k = (μ₀ ^ k * d₀) / Real.sqrt (min τ_inf 1) by
    ring]
  exact (le_div_iff₀' hc_pos).mpr hprod

/-- Concrete non-degenerate 2D intended-domain witness (`n = 2`, `m = 1`, positive-definite `Q = 1`,
active $\ell_1$ regularizer `D = 1`, mixed finite/half-infinite box `[-1, 2] × [0, ∞)`, coupled
equality constraint $x_1 + x_2 = 1$, and non-stationary initial iterate `x₀ = 0`) jointly
inhabiting all hypotheses of `IsPDPMMTrajectory` and `pdpmm_isBounded_and_tendsto_solution`. -/
theorem exists_pdpmm_intended_domain_witness :
    let c : Euc 2 := 0; let Q : SqMat 2 := 1; let D : SqMat 2 := 1
    let l : Fin 2 → EReal := ![((-1 : ℝ) : EReal), ((0 : ℝ) : EReal)]
    let u : Fin 2 → EReal := ![((2 : ℝ) : EReal), ⊤]
    let A : Mat[1, 2] := Matrix.of fun _ _ ↦ 1; let b : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
    Q.PosSemidef ∧ D.PosSemidef ∧ D.IsDiag ∧ IsExtendedBox l u ∧
      IsPrimalFeasible l u A b ∧ IsDualFeasible c Q D l u A b ∧
      ∃ (β τ ε δ : ℕ → ℝ) (x : ℕ → Euc 2) (y : ℕ → Euc 1) (z : ℕ → Euc 2),
        mkTriple (x 0) (y 0) (z 0) ∉ zeroSet (kktOperator c Q D l u A b) ∧
          IsPDPMMTrajectory c Q D l u A b 1 1 β τ ε x y z ∧
          (∀ k, ε k ≤ (min (Real.sqrt (τ k)) 1 / β k) * δ k) ∧ (∀ k, 0 ≤ δ k) ∧ Summable δ ∧
          ∃ pStar ∈ zeroSet (kktOperator c Q D l u A b),
            Tendsto (fun k ↦ mkTriple (x k) (y k) (z k)) atTop (𝓝 pStar) := by
  intro c Q D l u A b
  have h1_psd : (1 : SqMat 2).PosSemidef := ⟨Matrix.isHermitian_one, fun v ↦ by
    have hsum : (v.sum fun i vi ↦ v.sum fun j vj ↦
        star vi * (1 : SqMat 2) i j * vj) = v.sum fun i vi ↦ vi * vi := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.sum_eq_single i]; · simp
      · intro j _ hji; simp [hji.symm]
      · intro hv0; simp [hv0]
    rw [hsum]; exact Finsupp.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)⟩
  have hD_diag : D.IsDiag := Matrix.isDiag_one
  have hBox : IsExtendedBox l u := fun i ↦ by
    fin_cases i
    · exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
    · exact ⟨le_top, EReal.coe_ne_top _, top_ne_bot⟩
  let xFeas : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
  have hxFeas_box : xFeas ∈ extendedBox l u := fun i ↦ by
    fin_cases i
    · change ((-1 : ℝ) : EReal) ≤ (xFeas 0 : EReal) ∧ (xFeas 0 : EReal) ≤ ((2 : ℝ) : EReal)
      simp only [xFeas, EuclideanSpace.single]
      exact ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_le_coe_iff.mpr (by norm_num)⟩
    · change ((0 : ℝ) : EReal) ≤ (xFeas 1 : EReal) ∧ (xFeas 1 : EReal) ≤ ⊤
      simp only [xFeas, EuclideanSpace.single]; exact ⟨le_rfl, le_top⟩
  have hPrimal : IsPrimalFeasible l u A b :=
    ⟨xFeas, hxFeas_box, by ext i; fin_cases i; simp [A, b, xFeas, EuclideanSpace.single]⟩
  have hDual : IsDualFeasible c Q D l u A b := by
    refine ⟨0, 0, 0, ?_⟩; rw [bot_lt_dualObjective_iff c Q h1_psd hD_diag hBox A b 0 0 0]
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [c]⟩
    rw [fenchelConjugate_charIndicator, supportFun_zero_right _ ⟨xFeas, hxFeas_box⟩]
    exact EReal.coe_lt_top 0
  let β : ℕ → ℝ := fun k ↦ (k : ℝ) + 1; let τ : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  let z0 : ℕ → ℝ := fun _ ↦ 0
  have hβ_mono : Monotone β := fun _ _ hij ↦ by dsimp [β]; exact_mod_cast Nat.add_le_add_right hij 1
  have hτ_anti : Antitone τ := fun _ _ hij ↦ add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) 1
  have hτ_ge : ∀ k, 1 ≤ τ k := fun k ↦ by
    dsimp [τ]; linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
  obtain ⟨x, y, z, hx0, hy0, hz0, hTraj⟩ := exists_isPDPMMTrajectory c h1_psd D hBox A b
    zero_lt_one (fun k ↦ by dsimp [β]; linarith) hβ_mono zero_lt_one hτ_ge hτ_anti
    (fun _ ↦ le_rfl) 0 0 0
  have hnot_kkt0 : mkTriple (x 0) (y 0) (z 0) ∉ zeroSet (kktOperator c Q D l u A b) := by
    rw [hx0, hy0, hz0, mem_zeroSet_kktOperator_iff]; rintro ⟨_, hAb, _⟩
    have h0 := congrArg (fun v : Euc 1 ↦ v 0) hAb; simp [b, EuclideanSpace.single] at h0
  have hε_zero : ∀ k, z0 k ≤ (min (Real.sqrt (τ k)) 1 / β k) * z0 k := fun _ ↦ by
    dsimp [z0]; rw [mul_zero]
  obtain ⟨_, pStar, hpStar, htend, _, _⟩ := pdpmm_isBounded_and_tendsto_solution
    c h1_psd h1_psd hD_diag hBox hPrimal hDual hTraj hε_zero (fun _ ↦ le_rfl) summable_zero
  exact ⟨h1_psd, h1_psd, hD_diag, hBox, hPrimal, hDual, β, τ, z0, z0, x, y, z, hnot_kkt0,
    hTraj, hε_zero, fun _ ↦ le_rfl, summable_zero, pStar, hpStar, htend⟩

end ConvergenceAnalysis

end Papers.arxiv_2201_10211
