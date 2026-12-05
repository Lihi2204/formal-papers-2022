module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_04532.Models
public import Papers.arxiv_2203_04532.SchemeCore

/-!
# GSAV-EI1, GSAV-EI2, and Stabilized GSAV1 Schemes: Energy Dissipation, MBP, and Bounds

This module formalizes the first- and second-order generalized SAV-exponential integrator schemes
(`gsavEI1Iter`, `gsavEI2Iter`) and the stabilized implicit GSAV1 variant (`gsav1StabIter`),
building on `Papers.arxiv-2203.04532.SchemeCore` (which it re-exports publicly):

1. **First-Order GSAV-EI1 Scheme**: `gsavEI1Step`,
   `gsavEI1Iter`, Duhamel integral representation, modified-energy dissipation,
   auxiliary-variable bound $s^n \le E_h(u_{\mathrm{init}})$, unconditional MBP, and uniform
   $\tau$-independent bounds $G_* \le g(u^n, s^n) \le G^*$.
2. **Stabilized GSAV1 Scheme (Remark 3.3)**: `gsav1StabStep`,
   `gsav1StabIter`, unique solvability, difference-quotient identity,
   modified-energy dissipation, and unconditional MBP.
3. **Second-Order GSAV-EI2 Scheme**: `gsavEI2Pred`,
   `gsavEI2Mid`, `gsavEI2Step`,
   `gsavEI2Iter`, modified-energy dissipation, auxiliary-variable bounds,
   unconditional MBP, and uniform $\tau$-independent bounds $\widehat{G}_* \le g \le G^*$.
4. **Concrete Models, Joint Non-Vacuity Witness, and Erratum Counterexample**:
   `doubleWellPotential`, `doubleWellReaction`,
   `floryHugginsPotential`, `floryHugginsReaction`,
   `exists_counterexample_literal_GSAV1_sign`, and
   `doubleWell_schemes_witness`.

## Main declarations

* `gsavEI1Step`, `gsavEI1Iter`,
  `gsavEI1_energy_dissipation`, `gsavEI1_s_le_discEnergy`,
  `gsavEI1_mbp`, `gsavEI1_g_bounds`.
* `gsav1StabStep`, `gsav1StabIter`,
  `gsav1Stab_energy_dissipation`, `gsav1Stab_mbp`.
* `gsavEI2Pred`, `gsavEI2Mid`,
  `gsavEI2Step`, `gsavEI2Iter`,
  `gsavEI2_energy_dissipation`, `gsavEI2_s_le_discEnergy`,
  `gsavEI2_mbp`, `gsavEI2_g_bounds`.
* `doubleWellPotential`, `doubleWellReaction`,
  `floryHugginsPotential`, `floryHugginsReaction`,
  `exists_counterexample_literal_GSAV1_sign`,
  `doubleWell_schemes_witness`.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * Section 3.1, Eq. (3.5): `gsavEI1Step`,
    `gsavEI1Iter`, `gsavEI1Step_fst_eq_integral`.
  * Theorem 3.1: `gsavEI1_energy_dissipation`.
  * Corollary 3.2: `gsavEI1_s_le_discEnergy`.
  * Theorem 3.3: `gsavEI1_mbp`.
  * Remark 3.3 (, Eq. (3.9) ): `gsav1StabStep`,
    `gsav1StabIter`, `gsav1Stab_energy_dissipation`,
    `gsav1Stab_mbp`.
  * Corollary 3.5: `gsavEI1_g_bounds`,
    `gsavEI1_g_bounds_of_le_floor`.
  * Section 3.2, Eq. (3.34): `gsavEI2Pred`,
    `gsavEI2Mid`, `gsavEI2Step`,
    `gsavEI2Iter`.
  * Theorem 3.8: `gsavEI2_energy_dissipation`.
  * Corollary 3.9: `gsavEI2_s_le_discEnergy`.
  * Theorem 3.10: `gsavEI2_mbp`.
  * Corollary 3.11: `gsavEI2_g_bounds`,
    `gsavEI2_g_bounds_of_le_floor`.
  * Section 4, , : `doubleWellPotential`,
    `doubleWellReaction`, `floryHugginsPotential`,
    `floryHugginsReaction`, `doubleWell_schemes_witness`.

## Formalization Notes

* Remark 3.3, Eq. (3.9): applying the approximation
  $e^{-\tau L_\kappa^n} \approx (I + \tau L_\kappa^n)^{-1}$ to Eq. (3.5a)
  yields $(I + \tau L_\kappa^n) u^{n+1} = u^n + \tau N_\kappa^n(u^n, s^n)$, whose
  difference-quotient form has $-\kappa g(u^n, s^n)(u^{n+1} - u^n)$ on the right-hand side rather
  than the printed sign $+\kappa g(u^n, s^n)(u^{n+1} - u^n)$. The literal printed sign fails
  solvability when $\tau \kappa g(u^n, s^n) = 1$ and violates both the MBP and modified-energy
  dissipation for $\tau \kappa g(u^n, s^n) > 1$ (see `exists_counterexample_literal_GSAV1_sign`),
  whereas the corrected $(I + \tau L_\kappa^n)^{-1}$ formulation preserves unique solvability,
  energy dissipation, and the MBP unconditionally for all $\tau > 0$.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2203_04532

open NumericalAnalysis

/-! ### 1. First-Order GSAV-EI1 Scheme -/

section GSAVEI1

variable {M : ℕ} [NeZero M]

/-- One time step of the first-order GSAV-EI1 scheme from `(u, s)` with step size $\tau$ and
stabilization parameter $\kappa$. -/
noncomputable def gsavEI1Step (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  let u := state.1
  let s := state.2
  let g := gsavFactor h F σ u s
  let L := gsavLinearOp M h ε κ g
  let N := gsavNonlinearOp h F f σ κ u s u s
  let uNext := NormedSpace.exp (-τ • L) *ᵥ u +
    τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)
  let sNext := s - g * discInner h (fun p ↦ f (u p)) (uNext - u)
  (uNext, sNext)

theorem gsavEI1Step_def (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    gsavEI1Step h ε κ τ F f σ state =
      let g := gsavFactor h F σ state.1 state.2
      let L := gsavLinearOp M h ε κ g
      let N := gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2
      let uNext := NormedSpace.exp (-τ • L) *ᵥ state.1 +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N)
      (uNext, state.2 - g * discInner h (fun p ↦ f (state.1 p)) (uNext - state.1)) := rfl

/-- Exact Duhamel integral form of the $u$-update in `gsavEI1Step`. -/
theorem gsavEI1Step_fst_eq_integral (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    (gsavEI1Step h ε κ τ F f σ state).1 =
      NormedSpace.exp (-τ • gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2)) *ᵥ
          state.1 +
        ∫ θ in (0 : ℝ)..τ,
          NormedSpace.exp (-((τ - θ) •
            gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2))) *ᵥ
            gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2 := by
  rw [gsavEI1Step_def]
  dsimp only
  congr 1
  have hdu := (duhamelMonomialIntegral_eq
    (-gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2)) 0 τ
    (gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2)).symm
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add,
    pow_one] at hdu
  rw [show -τ • gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2) =
      τ • (-gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2)) by rw [smul_neg, neg_smul],
    hdu]
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [smul_neg]

/-- Iterated solution sequence `(u^n, s^n)` generated by the first-order GSAV-EI1 scheme starting
from $u^0 = u_{\mathrm{init}}$ and $s^0 = E_{1h}(u_{\mathrm{init}})$. -/
noncomputable def gsavEI1Iter (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℕ → (ZMod M × ZMod M → ℝ) × ℝ
  | 0 => (uInit, bulkEnergy h F uInit)
  | n + 1 => gsavEI1Step h ε κ τ F f σ (gsavEI1Iter h ε κ τ F f σ uInit n)

@[simp]
theorem gsavEI1Iter_zero (h ε κ τ : ℝ) (F f σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) :
    gsavEI1Iter h ε κ τ F f σ uInit 0 = (uInit, bulkEnergy h F uInit) := rfl

@[simp]
theorem gsavEI1Iter_succ (h ε κ τ : ℝ) (F f σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    gsavEI1Iter h ε κ τ F f σ uInit (n + 1) =
      gsavEI1Step h ε κ τ F f σ (gsavEI1Iter h ε κ τ F f σ uInit n) := rfl

/-- One-step modified-energy dissipation for GSAV-EI1 (`h ≠ 0`, `0 < κ`, `0 < τ`, `σ > 0`). -/
theorem gsavEI1Step_energy_dissipation {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    modifiedEnergy h ε (gsavEI1Step h ε κ τ F f σ state).1
        (gsavEI1Step h ε κ τ F f σ state).2 ≤
      modifiedEnergy h ε state.1 state.2 := by
  set u := state.1
  set s := state.2
  set g := gsavFactor h F σ u s
  set L := gsavLinearOp M h ε κ g
  set N := gsavNonlinearOp h F f σ κ u s u s
  set u1 := (gsavEI1Step h ε κ τ F f σ state).1
  set s1 := (gsavEI1Step h ε κ τ F f σ state).2
  have hg : 0 < g := gsavFactor_pos hσ u s
  have hL : L.PosDef := posDef_gsavLinearOp M (mul_pos hκ hg)
  have hu1_eq : u1 = NormedSpace.exp (-τ • L) *ᵥ u +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • L) *ᵥ N) := rfl
  have hs1_sub : s1 - s = -g * discInner h (fun p ↦ f (u p)) (u1 - u) := by
    change s - g * discInner h (fun p ↦ f (u p)) (u1 - u) - s =
      -g * discInner h (fun p ↦ f (u p)) (u1 - u)
    ring
  have hvec : -(ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) - (fun p ↦ g * f (u p)) =
      (L *ᵥ u1 - N) - (κ * g) • (u1 - u) := by
    ext p
    simp only [L, gsavLinearOp_def, N, gsavNonlinearOp_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff : modifiedEnergy h ε u1 s1 - modifiedEnergy h ε u s =
      discInner h (L *ᵥ u1 - N) (u1 - u) - (κ * g) * discL2Norm h (u1 - u) ^ 2 -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by
    rw [modifiedEnergy_sub_eq hh, hs1_sub]
    have hs_inner : -g * discInner h (fun p ↦ f (u p)) (u1 - u) =
        -discInner h (fun p ↦ g * f (u p)) (u1 - u) := by
      have heq : (fun p ↦ g * f (u p)) = g • (fun p ↦ f (u p)) := rfl
      rw [heq, discInner_smul_left]; ring
    have hsplit : -discInner h (ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) (u1 - u) -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 +
        -discInner h (fun p ↦ g * f (u p)) (u1 - u) =
        discInner h (-(ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) - (fun p ↦ g * f (u p))) (u1 - u) -
          (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by
      rw [discInner_sub_left, discInner_neg_left]; ring
    rw [hs_inner, hsplit, hvec, discInner_sub_left, discInner_smul_left, discL2Norm_sq]
  have h1 : discInner h (L *ᵥ u1 - N) (u1 - u) ≤ 0 := discInner_ei_dissip_nonpos hτ hL hu1_eq
  have h2 : 0 ≤ (κ * g) * discL2Norm h (u1 - u) ^ 2 :=
    mul_nonneg (mul_pos hκ hg).le (sq_nonneg _)
  have h3 : 0 ≤ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by positivity
  linarith

/-- Unconditional modified-energy dissipation of GSAV-EI1. -/
theorem gsavEI1_energy_dissipation {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    modifiedEnergy h ε (gsavEI1Iter h ε κ τ F f σ uInit (n + 1)).1
        (gsavEI1Iter h ε κ τ F f σ uInit (n + 1)).2 ≤
      modifiedEnergy h ε (gsavEI1Iter h ε κ τ F f σ uInit n).1
        (gsavEI1Iter h ε κ τ F f σ uInit n).2 :=
  gsavEI1Step_energy_dissipation hh hκ hτ hσ (gsavEI1Iter h ε κ τ F f σ uInit n)

/-- Uniform upper bound $\mathcal{H}_h(u^n, s^n) \le E_h(u_{\mathrm{init}})$ for GSAV-EI1. -/
theorem gsavEI1_modifiedEnergy_le_discEnergy {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    modifiedEnergy h ε (gsavEI1Iter h ε κ τ F f σ uInit n).1
        (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤
      discEnergy h ε F uInit := by
  induction n with
  | zero => rw [gsavEI1Iter_zero, modifiedEnergy_self_bulkEnergy]
  | succ n ih => exact (gsavEI1_energy_dissipation hh hκ hτ hσ uInit n).trans ih

/-- Auxiliary-variable upper bound $s^n \le E_h(u_{\mathrm{init}})$ for GSAV-EI1. -/
theorem gsavEI1_s_le_discEnergy {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤ discEnergy h ε F uInit := by
  have hmod := gsavEI1_modifiedEnergy_le_discEnergy hh hκ hτ hσ (ε := ε) (F := F) (f := f) uInit n
  rw [modifiedEnergy_def] at hmod
  have hnn : 0 ≤ (ε ^ 2 / 2) *
      discVecL2Norm h (discreteGrad M h (gsavEI1Iter h ε κ τ F f σ uInit n).1) ^ 2 := by
    positivity
  linarith

/-- One-step discrete maximum bound principle for GSAV-EI1. -/
theorem gsavEI1Step_mbp {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {state : (ZMod M × ZMod M → ℝ) × ℝ} (hstate : discLinfNorm state.1 ≤ β) :
    discLinfNorm (gsavEI1Step h ε κ τ F f σ state).1 ≤ β := by
  have hN : gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2 =
      fun p ↦ gsavFactor h F σ state.1 state.2 * (f (state.1 p) + κ * state.1 p) := by
    ext p; rw [gsavNonlinearOp_apply]; ring
  change discLinfNorm (NormedSpace.exp (-τ • gsavLinearOp M h ε κ
      (gsavFactor h F σ state.1 state.2)) *ᵥ state.1 +
    τ • (NumericalAnalysis.phiSeries 1 (-τ • gsavLinearOp M h ε κ
      (gsavFactor h F σ state.1 state.2)) *ᵥ
      gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2)) ≤ β
  rw [hN]
  exact ei_step_discLinfNorm_le hβ hτ (gsavFactor_pos hσ state.1 state.2) hf hfβ hfnβ hκ
    hstate hstate

/-- Unconditional discrete maximum bound principle $\|u^n\|_\infty \le \beta$ for GSAV-EI1. -/
theorem gsavEI1_mbp {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β) (n : ℕ) :
    discLinfNorm (gsavEI1Iter h ε κ τ F f σ uInit n).1 ≤ β := by
  induction n with
  | zero => simpa only [gsavEI1Iter_zero] using hu0
  | succ n ih => exact gsavEI1Step_mbp hβ hτ hσ hf hfβ hfnβ hκ ih

/-- $L^2$ step-increment estimate $\|u^{n+1} - u^n\| \le \tau \beta (M h)(M_h + G^* \kappa)$
for GSAV-EI1. -/
theorem gsavEI1_discL2Norm_sub_le {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β) (n : ℕ) :
    discL2Norm h ((gsavEI1Iter h ε κ τ F f σ uInit (n + 1)).1 -
        (gsavEI1Iter h ε κ τ F f σ uInit n).1) ≤
      τ * β * ((M : ℝ) * h) *
        (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ) := by
  set st := gsavEI1Iter h ε κ τ F f σ uInit n
  have hu_bd : discLinfNorm st.1 ≤ β :=
    gsavEI1_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
  have hs_bd : st.2 ≤ discEnergy h ε F uInit :=
    gsavEI1_s_le_discEnergy hh.ne' hκpos hτ hσ.pos uInit n
  have hg_le := gsavFactor_le_gsavGUpper hσ hF hu_bd hs_bd
  have hN : gsavNonlinearOp h F f σ κ st.1 st.2 st.1 st.2 =
      fun p ↦ gsavFactor h F σ st.1 st.2 * (f (st.1 p) + κ * st.1 p) := by
    ext p; rw [gsavNonlinearOp_apply]; ring
  rw [gsavEI1Iter_succ, gsavEI1Step_def, gsavMh_def]
  dsimp only
  rw [hN]
  exact ei_step_discL2Norm_sub_le hh hβ hτ.le (gsavFactor_pos hσ.pos st.1 st.2) hg_le
    hf hfβ hfnβ hκ hu_bd hu_bd

private lemma discL2Norm_f_le {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {f : ℝ → ℝ}
    (hf : Continuous f) {v : ZMod M × ZMod M → ℝ} (hv : discLinfNorm v ≤ β) :
    discL2Norm h (fun p ↦ f (v p)) ≤ c0NormOn β f * ((M : ℝ) * h) := by
  have hF0_nn : 0 ≤ c0NormOn β f := c0NormOn_nonneg hβ.le f
  have hf_inf : discLinfNorm (fun p ↦ f (v p)) ≤ c0NormOn β f := by
    rw [discLinfNorm_le_iff hF0_nn]
    intro p
    exact abs_le_c0NormOn hf.continuousOn (abs_le.mp ((abs_apply_le_discLinfNorm v p).trans hv))
  exact (discL2Norm_le_discLinfNorm_mul hh.le _).trans
    (mul_le_mul_of_nonneg_right hf_inf (by positivity))

private lemma gsav_s_step_prod_le {h F0 G_up du_bd : ℝ} (hh : 0 ≤ h) (hG : 0 ≤ G_up)
    (hF0 : 0 ≤ F0) {g : ℝ} (hg_le : g ≤ G_up) {fv du : ZMod M × ZMod M → ℝ}
    (hfv : discL2Norm h fv ≤ F0 * ((M : ℝ) * h)) (hdu : discL2Norm h du ≤ du_bd) :
    g * |discInner h fv du| ≤ G_up * (F0 * ((M : ℝ) * h) * du_bd) := by
  have hMh_nn : 0 ≤ (M : ℝ) * h := mul_nonneg (Nat.cast_nonneg M) hh
  calc g * |discInner h fv du|
      ≤ G_up * (discL2Norm h fv * discL2Norm h du) :=
        mul_le_mul hg_le (abs_discInner_le h fv du) (abs_nonneg _) hG
    _ ≤ G_up * ((F0 * ((M : ℝ) * h)) * du_bd) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfv hdu (discL2Norm_nonneg h du)
          (mul_nonneg hF0 hMh_nn)) hG
    _ = G_up * (F0 * ((M : ℝ) * h) * du_bd) := by ring

/-- Auxiliary-variable lower bound $S_* \le s^n$ and uniform feedback-factor bounds
$G_* \le g(u^n, s^n) \le G^*$ for GSAV-EI1 on $n \tau \le T$. -/
theorem gsavEI1_s_and_g_bounds {h ε κ τ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {n : ℕ} (hn : (n : ℝ) * τ ≤ T) :
    gsavEI1SLower h ε β κ T F f σ uInit ≤ (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∧
      gsavEI1GLower h ε β κ T F f σ uInit ≤
        gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
          (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∧
      gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
          (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤
        gsavGUpper h ε β F σ uInit := by
  set G_up := gsavGUpper h ε β F σ uInit
  set M_h := gsavMh h ε β κ F σ uInit
  set F0 := c0NormOn β f
  set D := G_up * F0 * β * ((M : ℝ) * h) ^ 2 * (M_h + G_up * κ)
  have hG_pos : 0 < G_up := gsavGUpper_pos h ε β F hσ.pos uInit
  have hMh_pos : 0 < M_h := gsavMh_pos h ε β hκpos F hσ.pos uInit
  have hF0_nn : 0 ≤ F0 := c0NormOn_nonneg hβ.le f
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hstep (k : ℕ) :
      (gsavEI1Iter h ε κ τ F f σ uInit k).2 - D * τ ≤
        (gsavEI1Iter h ε κ τ F f σ uInit (k + 1)).2 := by
    set st := gsavEI1Iter h ε κ τ F f σ uInit k
    have huk : discLinfNorm st.1 ≤ β :=
      gsavEI1_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 k
    have hsk : st.2 ≤ discEnergy h ε F uInit :=
      gsavEI1_s_le_discEnergy hh.ne' hκpos hτ hσ.pos uInit k
    have hg_pos : 0 < gsavFactor h F σ st.1 st.2 := gsavFactor_pos hσ.pos st.1 st.2
    have hg_le : gsavFactor h F σ st.1 st.2 ≤ G_up :=
      gsavFactor_le_gsavGUpper hσ hF huk hsk
    have hdu := gsavEI1_discL2Norm_sub_le (ε := ε) (F := F)
      hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 k
    have hprod := gsav_s_step_prod_le hh.le hG_pos.le hF0_nn hg_le
      (discL2Norm_f_le hh hβ hf.continuous huk) hdu
    have hD_eq : G_up * (F0 * ((M : ℝ) * h) * (τ * β * ((M : ℝ) * h) * (M_h + G_up * κ))) =
        D * τ := by dsimp only [D]; ring
    rw [hD_eq] at hprod
    have hs1 : (gsavEI1Iter h ε κ τ F f σ uInit (k + 1)).2 =
        st.2 - gsavFactor h F σ st.1 st.2 *
          discInner h (fun p ↦ f (st.1 p))
            ((gsavEI1Iter h ε κ τ F f σ uInit (k + 1)).1 - st.1) := by
      rw [gsavEI1Iter_succ, gsavEI1Step_def]
    have hle_abs := le_abs_self (discInner h (fun p ↦ f (st.1 p))
      ((gsavEI1Iter h ε κ τ F f σ uInit (k + 1)).1 - st.1))
    have hmul_le := mul_le_mul_of_nonneg_left hle_abs hg_pos.le
    linarith
  have hrec (k : ℕ) :
      (gsavEI1Iter h ε κ τ F f σ uInit 0).2 - D * ((k : ℝ) * τ) ≤
        (gsavEI1Iter h ε κ τ F f σ uInit k).2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      have hcast : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
      rw [hcast]
      linarith
  have hs0 : -bulkEnergyBound M h β F ≤ (gsavEI1Iter h ε κ τ F f σ uInit 0).2 := by
    rw [gsavEI1Iter_zero]
    exact (abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF hu0)).1
  have hs_low : gsavEI1SLower h ε β κ T F f σ uInit ≤
      (gsavEI1Iter h ε κ τ F f σ uInit n).2 := by
    rw [gsavEI1SLower_def]
    have hDT : D * ((n : ℝ) * τ) ≤ D * T := mul_le_mul_of_nonneg_left hn hD_nn
    have hrec_n := hrec n
    dsimp only [D, F0, G_up, M_h] at hrec_n hDT
    linarith
  have hun : discLinfNorm (gsavEI1Iter h ε κ τ F f σ uInit n).1 ≤ β :=
    gsavEI1_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
  have hsn_up : (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤ discEnergy h ε F uInit :=
    gsavEI1_s_le_discEnergy hh.ne' hκpos hτ hσ.pos uInit n
  refine ⟨hs_low, ?_, gsavFactor_le_gsavGUpper hσ hF hun hsn_up⟩
  rw [gsavEI1GLower_def]
  exact gsavFactor_ge_of_s_ge hσ hF hun hs_low

/-- Uniform $\tau$-independent feedback-factor bounds $G_* \le g(u^n, s^n) \le G^*$ for GSAV-EI1
on $n \tau \le T$. -/
theorem gsavEI1_g_bounds {h ε κ τ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {n : ℕ} (hn : (n : ℝ) * τ ≤ T) :
    gsavEI1GLower h ε β κ T F f σ uInit ≤
        gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
          (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∧
      gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
          (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤
        gsavGUpper h ε β F σ uInit :=
  (gsavEI1_s_and_g_bounds hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 hn).2

/-- Floor-index form of the uniform GSAV-EI1 feedback-factor bounds:
$G_* \le g(u^n, s^n) \le G^*$ for $0 \le n \le \lfloor T / \tau \rfloor$. -/
theorem gsavEI1_g_bounds_of_le_floor {h ε κ τ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {n : ℕ} (hn : n ≤ Nat.floor (T / τ)) :
    gsavEI1GLower h ε β κ T F f σ uInit ≤
        gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
          (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∧
      gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
          (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤
        gsavGUpper h ε β F σ uInit := by
  have hn_real : (n : ℝ) * τ ≤ T :=
    (le_div_iff₀ hτ).mp ((Nat.le_floor_iff (div_nonneg hT.le hτ.le)).mp hn)
  exact gsavEI1_g_bounds hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 hn_real

end GSAVEI1

/-! ### 2. Remark 3.3: Stabilized GSAV1 Scheme -/

section StabilizedGSAV1

variable {M : ℕ} [NeZero M]

/-- One step of the stabilized GSAV1 scheme, defined via
$(I + \tau L_\kappa^n) u^{n+1} = u^n + \tau N_\kappa^n(u^n, s^n)$ coupled with the GSAV-EI1
update for $s^{n+1}$. -/
noncomputable def gsav1StabStep (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  let u := state.1
  let s := state.2
  let g := gsavFactor h F σ u s
  let L := gsavLinearOp M h ε κ g
  let N := gsavNonlinearOp h F f σ κ u s u s
  let uNext := (1 + τ • L)⁻¹ *ᵥ (u + τ • N)
  let sNext := s - g * discInner h (fun p ↦ f (u p)) (uNext - u)
  (uNext, sNext)

theorem gsav1StabStep_def (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    gsav1StabStep h ε κ τ F f σ state =
      let g := gsavFactor h F σ state.1 state.2
      let L := gsavLinearOp M h ε κ g
      let N := gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2
      let uNext := (1 + τ • L)⁻¹ *ᵥ (state.1 + τ • N)
      (uNext, state.2 - g * discInner h (fun p ↦ f (state.1 p)) (uNext - state.1)) := rfl

/-- Iterated solution sequence generated by the stabilized GSAV1 scheme starting from
$u^0 = u_{\mathrm{init}}$ and $s^0 = E_{1h}(u_{\mathrm{init}})$. -/
noncomputable def gsav1StabIter (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℕ → (ZMod M × ZMod M → ℝ) × ℝ
  | 0 => (uInit, bulkEnergy h F uInit)
  | n + 1 => gsav1StabStep h ε κ τ F f σ (gsav1StabIter h ε κ τ F f σ uInit n)

@[simp]
theorem gsav1StabIter_zero (h ε κ τ : ℝ) (F f σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) :
    gsav1StabIter h ε κ τ F f σ uInit 0 = (uInit, bulkEnergy h F uInit) := rfl

@[simp]
theorem gsav1StabIter_succ (h ε κ τ : ℝ) (F f σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    gsav1StabIter h ε κ τ F f σ uInit (n + 1) =
      gsav1StabStep h ε κ τ F f σ (gsav1StabIter h ε κ τ F f σ uInit n) := rfl

/-- For $\tau \ge 0$ and $\kappa c \ge 0$, the stabilized GSAV1 matrix $I + \tau L_\kappa$ is
symmetric positive definite and hence invertible (`IsUnit`). -/
theorem posDef_one_add_smul_gsavLinearOp {h ε κ c τ : ℝ} (hτ : 0 ≤ τ) (hkc : 0 ≤ κ * c) :
    (1 + τ • gsavLinearOp M h ε κ c).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((posSemidef_gsavLinearOp M hkc).smul hτ)

theorem isUnit_one_add_smul_gsavLinearOp {h ε κ c τ : ℝ} (hτ : 0 ≤ τ) (hkc : 0 ≤ κ * c) :
    IsUnit (1 + τ • gsavLinearOp M h ε κ c) :=
  (posDef_one_add_smul_gsavLinearOp hτ hkc).isUnit

/-- Unique solvability of the stabilized GSAV1 linear system:
$(I + \tau L_\kappa) w = u + \tau N_\kappa(u, s)$ if and only if $w = (I + \tau L_\kappa)^{-1}
(u + \tau N_\kappa(u, s))$. -/
theorem gsav1StabStep_unique_sol {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hσ : ∀ x : ℝ, 0 < σ x)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) (w : ZMod M × ZMod M → ℝ) :
    (1 + τ • gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2)) *ᵥ w =
        state.1 + τ • gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2 ↔
      w = (gsav1StabStep h ε κ τ F f σ state).1 := by
  set A := 1 + τ • gsavLinearOp M h ε κ (gsavFactor h F σ state.1 state.2)
  set rhs := state.1 + τ • gsavNonlinearOp h F f σ κ state.1 state.2 state.1 state.2
  have hunit := isUnit_one_add_smul_gsavLinearOp (M := M) (h := h) (ε := ε)
    (κ := κ) (c := gsavFactor h F σ state.1 state.2) hτ
    (mul_nonneg hκ (gsavFactor_pos hσ (h := h) (F := F) state.1 state.2).le)
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  rw [gsav1StabStep_def]
  constructor
  · intro hw
    calc w = (A⁻¹ * A) *ᵥ w := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
      _ = A⁻¹ *ᵥ rhs := by rw [← Matrix.mulVec_mulVec, hw]
  · intro hw
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Difference-quotient identity for the stabilized GSAV1 scheme:
$(u^{n+1} - u^n) / \tau = \varepsilon^2 \Delta_h u^{n+1} + g(u^n, s^n) f(u^n)
- \kappa g(u^n, s^n)(u^{n+1} - u^n)$. -/
theorem gsav1StabStep_diff_quotient {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hτ : 0 < τ) (hκ : 0 ≤ κ) (hσ : ∀ x : ℝ, 0 < σ x)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    let u := state.1
    let s := state.2
    let g := gsavFactor h F σ u s
    let u1 := (gsav1StabStep h ε κ τ F f σ state).1
    τ⁻¹ • (u1 - u) =
      ε ^ 2 • (discreteLaplacian M h *ᵥ u1) + (fun p ↦ g * f (u p)) - (κ * g) • (u1 - u) := by
  intro u s g u1
  have heq := (gsav1StabStep_unique_sol (h := h) (ε := ε) (F := F) (f := f)
    hτ.le hκ hσ state u1).mpr rfl
  ext p
  have hp := congrFun heq p
  simp only [gsavLinearOp_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    gsavNonlinearOp_apply] at hp
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hτ0 : τ ≠ 0 := hτ.ne'
  field_simp [hτ0]
  linarith

/-- Unconditional modified-energy dissipation for the stabilized GSAV1 step. -/
theorem gsav1StabStep_energy_dissipation {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    modifiedEnergy h ε (gsav1StabStep h ε κ τ F f σ state).1
        (gsav1StabStep h ε κ τ F f σ state).2 ≤
      modifiedEnergy h ε state.1 state.2 := by
  set u := state.1
  set s := state.2
  set g := gsavFactor h F σ u s
  set L := gsavLinearOp M h ε κ g
  set N := gsavNonlinearOp h F f σ κ u s u s
  set u1 := (gsav1StabStep h ε κ τ F f σ state).1
  set s1 := (gsav1StabStep h ε κ τ F f σ state).2
  have hg : 0 < g := gsavFactor_pos hσ u s
  have heq := (gsav1StabStep_unique_sol (h := h) (ε := ε) (F := F) (f := f)
    hτ.le hκ.le hσ state u1).mpr rfl
  have hLN : L *ᵥ u1 - N = -τ⁻¹ • (u1 - u) := by
    ext p
    have hp := congrFun heq p
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hp
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hτ.ne']
    linarith
  have hs1_sub : s1 - s = -g * discInner h (fun p ↦ f (u p)) (u1 - u) := by
    change s - g * discInner h (fun p ↦ f (u p)) (u1 - u) - s =
      -g * discInner h (fun p ↦ f (u p)) (u1 - u)
    ring
  have hvec : -(ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) - (fun p ↦ g * f (u p)) =
      (L *ᵥ u1 - N) - (κ * g) • (u1 - u) := by
    ext p
    simp only [L, gsavLinearOp_def, N, gsavNonlinearOp_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiff : modifiedEnergy h ε u1 s1 - modifiedEnergy h ε u s =
      discInner h (L *ᵥ u1 - N) (u1 - u) - (κ * g) * discL2Norm h (u1 - u) ^ 2 -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by
    rw [modifiedEnergy_sub_eq hh, hs1_sub]
    have hs_inner : -g * discInner h (fun p ↦ f (u p)) (u1 - u) =
        -discInner h (fun p ↦ g * f (u p)) (u1 - u) := by
      have heqg : (fun p ↦ g * f (u p)) = g • (fun p ↦ f (u p)) := rfl
      rw [heqg, discInner_smul_left]; ring
    have hsplit : -discInner h (ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) (u1 - u) -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 +
        -discInner h (fun p ↦ g * f (u p)) (u1 - u) =
        discInner h (-(ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) - (fun p ↦ g * f (u p))) (u1 - u) -
          (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by
      rw [discInner_sub_left, discInner_neg_left]; ring
    rw [hs_inner, hsplit, hvec, discInner_sub_left, discInner_smul_left, discL2Norm_sq]
  have h1 : discInner h (L *ᵥ u1 - N) (u1 - u) ≤ 0 := by
    rw [hLN, discInner_smul_left, ← discL2Norm_sq h (u1 - u)]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hτ.le)) (sq_nonneg _)
  have h2 : 0 ≤ (κ * g) * discL2Norm h (u1 - u) ^ 2 :=
    mul_nonneg (mul_pos hκ hg).le (sq_nonneg _)
  have h3 : 0 ≤ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by positivity
  linarith

/-- Unconditional modified-energy dissipation of the stabilized GSAV1 scheme. -/
theorem gsav1Stab_energy_dissipation {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    modifiedEnergy h ε (gsav1StabIter h ε κ τ F f σ uInit (n + 1)).1
        (gsav1StabIter h ε κ τ F f σ uInit (n + 1)).2 ≤
      modifiedEnergy h ε (gsav1StabIter h ε κ τ F f σ uInit n).1
        (gsav1StabIter h ε κ τ F f σ uInit n).2 :=
  gsav1StabStep_energy_dissipation hh hκ hτ hσ (gsav1StabIter h ε κ τ F f σ uInit n)

/-- Maximum-principle $L^\infty$ resolvent estimate for $(I + \tau L_\kappa) w = v$:
$(1 + \tau \kappa c) \|w\|_\infty \le \|v\|_\infty$ for $\tau \ge 0$ and any $c \in \mathbb{R}$.
-/
theorem one_add_mul_discLinfNorm_le_of_mulVec {h ε κ c τ : ℝ}
    (hτ : 0 ≤ τ) (w : ZMod M × ZMod M → ℝ) :
    (1 + τ * (κ * c)) * discLinfNorm w ≤
      discLinfNorm ((1 + τ • gsavLinearOp M h ε κ c) *ᵥ w) := by
  obtain ⟨⟨i₀, j₀⟩, _, hp_max⟩ :=
    Finset.univ.exists_max_image (fun p : ZMod M × ZMod M ↦ |w p|) Finset.univ_nonempty
  have hnorm_w : discLinfNorm w = |w (i₀, j₀)| := by
    rw [discLinfNorm_eq_sup']
    exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ hp_max q (Finset.mem_univ q))
      (Finset.le_sup' (fun p ↦ |w p|) (Finset.mem_univ (i₀, j₀)))
  rw [hnorm_w]
  set v := (1 + τ • gsavLinearOp M h ε κ c) *ᵥ w
  have hv_apply (p : ZMod M × ZMod M) :
      v p = (1 + τ * (κ * c)) * w p - τ * ε ^ 2 * (discreteLaplacian M h *ᵥ w) p := by
    simp only [v, gsavLinearOp_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlap_bound (z : ZMod M × ZMod M → ℝ) (hz : ∀ q, z q ≤ z (i₀, j₀)) :
      (discreteLaplacian M h *ᵥ z) (i₀, j₀) ≤ 0 := by
    rw [discreteLaplacian_mulVec]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg h)
    linarith [hz (i₀ + 1, j₀), hz (i₀ - 1, j₀), hz (i₀, j₀ + 1), hz (i₀, j₀ - 1)]
  rcases le_total 0 (w (i₀, j₀)) with hw0 | hw0
  · have hz : ∀ q, w q ≤ w (i₀, j₀) := fun q ↦
      (le_abs_self _).trans ((hp_max q (Finset.mem_univ q)).trans_eq (abs_of_nonneg hw0))
    have hlap := hlap_bound w hz
    have hmul : τ * ε ^ 2 * (discreteLaplacian M h *ᵥ w) (i₀, j₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ (sq_nonneg ε)) hlap
    have hle : (1 + τ * (κ * c)) * |w (i₀, j₀)| ≤ v (i₀, j₀) := by
      rw [abs_of_nonneg hw0, hv_apply]; linarith
    exact hle.trans ((le_abs_self _).trans (abs_apply_le_discLinfNorm v (i₀, j₀)))
  · have hz : ∀ q, (-w) q ≤ (-w) (i₀, j₀) := fun q ↦ by
      simp only [Pi.neg_apply]
      calc -w q ≤ |w q| := neg_le_abs _
        _ ≤ |w (i₀, j₀)| := hp_max q (Finset.mem_univ q)
        _ = -w (i₀, j₀) := abs_of_nonpos hw0
    have hlap_neg := hlap_bound (-w) hz
    have hlap : 0 ≤ (discreteLaplacian M h *ᵥ w) (i₀, j₀) := by
      rw [Matrix.mulVec_neg, Pi.neg_apply] at hlap_neg; linarith
    have hmul : 0 ≤ τ * ε ^ 2 * (discreteLaplacian M h *ᵥ w) (i₀, j₀) :=
      mul_nonneg (mul_nonneg hτ (sq_nonneg ε)) hlap
    have hle : (1 + τ * (κ * c)) * |w (i₀, j₀)| ≤ -v (i₀, j₀) := by
      rw [abs_of_nonpos hw0, hv_apply]; linarith
    exact hle.trans ((neg_le_abs _).trans (abs_apply_le_discLinfNorm v (i₀, j₀)))

/-- One-step discrete maximum bound principle for the stabilized GSAV1 scheme. -/
theorem gsav1StabStep_mbp {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {state : (ZMod M × ZMod M → ℝ) × ℝ} (hstate : discLinfNorm state.1 ≤ β) :
    discLinfNorm (gsav1StabStep h ε κ τ F f σ state).1 ≤ β := by
  set u := state.1
  set s := state.2
  set g := gsavFactor h F σ u s
  set u1 := (gsav1StabStep h ε κ τ F f σ state).1
  have hκ_nn : 0 ≤ κ := (c0NormOn_nonneg hβ.le (deriv f)).trans hκ
  have hg_pos : 0 < g := gsavFactor_pos hσ u s
  have heq := (gsav1StabStep_unique_sol (h := h) (ε := ε) (F := F) (f := f)
    hτ hκ_nn hσ state u1).mpr rfl
  have h1 := one_add_mul_discLinfNorm_le_of_mulVec (h := h) (ε := ε) (κ := κ) (c := g) hτ u1
  rw [heq] at h1
  have hN := discLinfNorm_gsavNonlinearOp_self_le (h := h) (F := F) hβ hσ hf hfβ hfnβ hκ hstate s
  have hrhs : discLinfNorm (u + τ • gsavNonlinearOp h F f σ κ u s u s) ≤
      (1 + τ * (κ * g)) * β := by
    calc discLinfNorm (u + τ • gsavNonlinearOp h F f σ κ u s u s)
        ≤ discLinfNorm u + discLinfNorm (τ • gsavNonlinearOp h F f σ κ u s u s) :=
          discLinfNorm_add_le _ _
      _ = discLinfNorm u + τ * discLinfNorm (gsavNonlinearOp h F f σ κ u s u s) := by
          rw [discLinfNorm_smul, abs_of_nonneg hτ]
      _ ≤ β + τ * (κ * β * g) := add_le_add hstate (mul_le_mul_of_nonneg_left hN hτ)
      _ = (1 + τ * (κ * g)) * β := by ring
  have hpos : 0 < 1 + τ * (κ * g) := by positivity
  exact le_of_mul_le_mul_left (h1.trans hrhs) hpos

/-- Unconditional discrete maximum bound principle $\|u^n\|_\infty \le \beta$ for the stabilized
GSAV1 scheme. -/
theorem gsav1Stab_mbp {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β) (n : ℕ) :
    discLinfNorm (gsav1StabIter h ε κ τ F f σ uInit n).1 ≤ β := by
  induction n with
  | zero => simpa only [gsav1StabIter_zero] using hu0
  | succ n ih => exact gsav1StabStep_mbp hβ hτ hσ hf hfβ hfnβ hκ ih

end StabilizedGSAV1

/-! ### 3. Second-Order GSAV-EI2 Scheme -/

section GSAVEI2

variable {M : ℕ} [NeZero M]

/-- Prediction stage $(\widetilde{u}^{n+1}, \widetilde{s}^{n+1})$ of the GSAV-EI2 scheme, given
by one GSAV-EI1 step from `(u, s)`. -/
noncomputable def gsavEI2Pred (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  gsavEI1Step h ε κ τ F f σ state

theorem gsavEI2Pred_def (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    gsavEI2Pred h ε κ τ F f σ state = gsavEI1Step h ε κ τ F f σ state := rfl

/-- Midpoint stage $(\widetilde{u}^{n+1/2}, \widetilde{s}^{n+1/2}) =
(\frac{1}{2}(u^n + \widetilde{u}^{n+1}), \frac{1}{2}(s^n + \widetilde{s}^{n+1}))$ of GSAV-EI2. -/
noncomputable def gsavEI2Mid (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  let pred := gsavEI2Pred h ε κ τ F f σ state
  ((1 / 2 : ℝ) • (state.1 + pred.1), (state.2 + pred.2) / 2)

theorem gsavEI2Mid_def (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    gsavEI2Mid h ε κ τ F f σ state =
      let pred := gsavEI2Pred h ε κ τ F f σ state
      ((1 / 2 : ℝ) • (state.1 + pred.1), (state.2 + pred.2) / 2) := rfl

/-- One time step of the second-order GSAV-EI2 scheme from `(u, s)`. -/
noncomputable def gsavEI2Step (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) : (ZMod M × ZMod M → ℝ) × ℝ :=
  let pred := gsavEI2Pred h ε κ τ F f σ state
  let mid := gsavEI2Mid h ε κ τ F f σ state
  let gMid := gsavFactor h F σ mid.1 mid.2
  let LMid := gsavLinearOp M h ε κ gMid
  let NMid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
  let uNext := NormedSpace.exp (-τ • LMid) *ᵥ state.1 +
    τ • (NumericalAnalysis.phiSeries 1 (-τ • LMid) *ᵥ NMid)
  let sNext := state.2 - gMid * discInner h (fun p ↦ f (mid.1 p)) (uNext - state.1) +
    (κ / 2) * gMid * discInner h (uNext - pred.1) (uNext - state.1)
  (uNext, sNext)

theorem gsavEI2Step_def (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    gsavEI2Step h ε κ τ F f σ state =
      let pred := gsavEI2Pred h ε κ τ F f σ state
      let mid := gsavEI2Mid h ε κ τ F f σ state
      let gMid := gsavFactor h F σ mid.1 mid.2
      let LMid := gsavLinearOp M h ε κ gMid
      let NMid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
      let uNext := NormedSpace.exp (-τ • LMid) *ᵥ state.1 +
        τ • (NumericalAnalysis.phiSeries 1 (-τ • LMid) *ᵥ NMid)
      let sNext := state.2 - gMid * discInner h (fun p ↦ f (mid.1 p)) (uNext - state.1) +
        (κ / 2) * gMid * discInner h (uNext - pred.1) (uNext - state.1)
      (uNext, sNext) := rfl

/-- Exact Duhamel integral form of the $u$-update in `gsavEI2Step`. -/
theorem gsavEI2Step_fst_eq_integral (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    let mid := gsavEI2Mid h ε κ τ F f σ state
    let gMid := gsavFactor h F σ mid.1 mid.2
    let LMid := gsavLinearOp M h ε κ gMid
    let NMid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
    (gsavEI2Step h ε κ τ F f σ state).1 =
      NormedSpace.exp (-τ • LMid) *ᵥ state.1 +
        ∫ θ in (0 : ℝ)..τ, NormedSpace.exp (-((τ - θ) • LMid)) *ᵥ NMid := by
  rw [gsavEI2Step_def]
  dsimp only
  congr 1
  set mid := gsavEI2Mid h ε κ τ F f σ state
  set LMid := gsavLinearOp M h ε κ (gsavFactor h F σ mid.1 mid.2)
  set NMid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
  have hdu := (duhamelMonomialIntegral_eq (-LMid) 0 τ NMid).symm
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add,
    pow_one] at hdu
  rw [show -τ • LMid = τ • (-LMid) by rw [smul_neg, neg_smul], hdu]
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [smul_neg]

/-- Iterated solution sequence `(u^n, s^n)` generated by the second-order GSAV-EI2 scheme starting
from $u^0 = u_{\mathrm{init}}$ and $s^0 = E_{1h}(u_{\mathrm{init}})$. -/
noncomputable def gsavEI2Iter (h ε κ τ : ℝ) (F f σ : ℝ → ℝ)
    (uInit : ZMod M × ZMod M → ℝ) : ℕ → (ZMod M × ZMod M → ℝ) × ℝ
  | 0 => (uInit, bulkEnergy h F uInit)
  | n + 1 => gsavEI2Step h ε κ τ F f σ (gsavEI2Iter h ε κ τ F f σ uInit n)

@[simp]
theorem gsavEI2Iter_zero (h ε κ τ : ℝ) (F f σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) :
    gsavEI2Iter h ε κ τ F f σ uInit 0 = (uInit, bulkEnergy h F uInit) := rfl

@[simp]
theorem gsavEI2Iter_succ (h ε κ τ : ℝ) (F f σ : ℝ → ℝ) (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    gsavEI2Iter h ε κ τ F f σ uInit (n + 1) =
      gsavEI2Step h ε κ τ F f σ (gsavEI2Iter h ε κ τ F f σ uInit n) := rfl

/-- One-step modified-energy dissipation for GSAV-EI2. -/
theorem gsavEI2Step_energy_dissipation {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (state : (ZMod M × ZMod M → ℝ) × ℝ) :
    modifiedEnergy h ε (gsavEI2Step h ε κ τ F f σ state).1
        (gsavEI2Step h ε κ τ F f σ state).2 ≤
      modifiedEnergy h ε state.1 state.2 := by
  set u := state.1
  set s := state.2
  set pred := gsavEI2Pred h ε κ τ F f σ state
  set mid := gsavEI2Mid h ε κ τ F f σ state
  set gMid := gsavFactor h F σ mid.1 mid.2
  set LMid := gsavLinearOp M h ε κ gMid
  set NMid := gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2
  set u1 := (gsavEI2Step h ε κ τ F f σ state).1
  set s1 := (gsavEI2Step h ε κ τ F f σ state).2
  have hg : 0 < gMid := gsavFactor_pos hσ mid.1 mid.2
  have hLMid : LMid.PosDef := posDef_gsavLinearOp M (mul_pos hκ hg)
  have hu1_eq : u1 = NormedSpace.exp (-τ • LMid) *ᵥ u +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • LMid) *ᵥ NMid) := rfl
  have hs1_sub : s1 - s = -gMid * discInner h (fun p ↦ f (mid.1 p)) (u1 - u) +
      (κ / 2) * gMid * discInner h (u1 - pred.1) (u1 - u) := by
    change s - gMid * discInner h (fun p ↦ f (mid.1 p)) (u1 - u) +
        (κ / 2) * gMid * discInner h (u1 - pred.1) (u1 - u) - s =
      -gMid * discInner h (fun p ↦ f (mid.1 p)) (u1 - u) +
        (κ / 2) * gMid * discInner h (u1 - pred.1) (u1 - u)
    ring
  have hvec : -(ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) - (fun p ↦ gMid * f (mid.1 p)) +
      ((κ / 2) * gMid) • (u1 - pred.1) = (LMid *ᵥ u1 - NMid) - ((κ / 2) * gMid) • (u1 - u) := by
    ext p
    have hmid_p : mid.1 p = (1 / 2 : ℝ) * (u p + pred.1 p) := by
      rw [show mid = gsavEI2Mid h ε κ τ F f σ state from rfl, gsavEI2Mid_def]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, pred]
    simp only [LMid, gsavLinearOp_def, NMid, gsavNonlinearOp_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, hmid_p]
    ring
  have hdiff : modifiedEnergy h ε u1 s1 - modifiedEnergy h ε u s =
      discInner h (LMid *ᵥ u1 - NMid) (u1 - u) - ((κ / 2) * gMid) * discL2Norm h (u1 - u) ^ 2 -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by
    rw [modifiedEnergy_sub_eq hh, hs1_sub]
    have hs_inner : -gMid * discInner h (fun p ↦ f (mid.1 p)) (u1 - u) +
        (κ / 2) * gMid * discInner h (u1 - pred.1) (u1 - u) =
        discInner h (-(fun p ↦ gMid * f (mid.1 p)) + ((κ / 2) * gMid) • (u1 - pred.1))
          (u1 - u) := by
      have heq : (fun p ↦ gMid * f (mid.1 p)) = gMid • (fun p ↦ f (mid.1 p)) := rfl
      rw [discInner_add_left, discInner_neg_left, discInner_smul_left, heq, discInner_smul_left]
      ring
    have hsplit : -discInner h (ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) (u1 - u) -
        (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 +
        discInner h (-(fun p ↦ gMid * f (mid.1 p)) + ((κ / 2) * gMid) • (u1 - pred.1))
          (u1 - u) =
        discInner h (-(ε ^ 2 • (discreteLaplacian M h *ᵥ u1)) - (fun p ↦ gMid * f (mid.1 p)) +
          ((κ / 2) * gMid) • (u1 - pred.1)) (u1 - u) -
          (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by
      rw [discInner_add_left, discInner_add_left, discInner_sub_left, discInner_neg_left,
        discInner_neg_left]; ring
    rw [hs_inner, hsplit, hvec, discInner_sub_left, discInner_smul_left, discL2Norm_sq]
  have h1 : discInner h (LMid *ᵥ u1 - NMid) (u1 - u) ≤ 0 :=
    discInner_ei_dissip_nonpos hτ hLMid hu1_eq
  have h2 : 0 ≤ ((κ / 2) * gMid) * discL2Norm h (u1 - u) ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hκ.le zero_le_two) hg.le) (sq_nonneg _)
  have h3 : 0 ≤ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u1 - u)) ^ 2 := by positivity
  linarith

/-- Unconditional modified-energy dissipation of GSAV-EI2. -/
theorem gsavEI2_energy_dissipation {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    modifiedEnergy h ε (gsavEI2Iter h ε κ τ F f σ uInit (n + 1)).1
        (gsavEI2Iter h ε κ τ F f σ uInit (n + 1)).2 ≤
      modifiedEnergy h ε (gsavEI2Iter h ε κ τ F f σ uInit n).1
        (gsavEI2Iter h ε κ τ F f σ uInit n).2 :=
  gsavEI2Step_energy_dissipation hh hκ hτ hσ (gsavEI2Iter h ε κ τ F f σ uInit n)

/-- Uniform upper bound $\mathcal{H}_h(u^n, s^n) \le E_h(u_{\mathrm{init}})$ for GSAV-EI2. -/
theorem gsavEI2_modifiedEnergy_le_discEnergy {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    modifiedEnergy h ε (gsavEI2Iter h ε κ τ F f σ uInit n).1
        (gsavEI2Iter h ε κ τ F f σ uInit n).2 ≤
      discEnergy h ε F uInit := by
  induction n with
  | zero => rw [gsavEI2Iter_zero, modifiedEnergy_self_bulkEnergy]
  | succ n ih => exact (gsavEI2_energy_dissipation hh hκ hτ hσ uInit n).trans ih

/-- Auxiliary-variable upper bounds $s^n \le E_h(u_{\mathrm{init}})$ and
$\widetilde{s}^{n+1} \le E_h(u_{\mathrm{init}})$ for GSAV-EI2. -/
theorem gsavEI2_s_le_discEnergy {h ε κ τ : ℝ} {F f σ : ℝ → ℝ}
    (hh : h ≠ 0) (hκ : 0 < κ) (hτ : 0 < τ) (hσ : ∀ x : ℝ, 0 < σ x)
    (uInit : ZMod M × ZMod M → ℝ) (n : ℕ) :
    (gsavEI2Iter h ε κ τ F f σ uInit n).2 ≤ discEnergy h ε F uInit ∧
      (gsavEI2Pred h ε κ τ F f σ (gsavEI2Iter h ε κ τ F f σ uInit n)).2 ≤
        discEnergy h ε F uInit := by
  have hmod_n := gsavEI2_modifiedEnergy_le_discEnergy hh hκ hτ hσ (ε := ε) (F := F) (f := f) uInit n
  have hmod_p := (gsavEI1Step_energy_dissipation hh hκ hτ hσ (F := F) (f := f)
    (gsavEI2Iter h ε κ τ F f σ uInit n)).trans hmod_n
  refine ⟨?_, ?_⟩
  · rw [modifiedEnergy_def] at hmod_n
    have hnn : 0 ≤ (ε ^ 2 / 2) *
        discVecL2Norm h (discreteGrad M h (gsavEI2Iter h ε κ τ F f σ uInit n).1) ^ 2 := by
      positivity
    linarith
  · rw [gsavEI2Pred_def]
    rw [modifiedEnergy_def] at hmod_p
    have hnn : 0 ≤ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h
        (gsavEI1Step h ε κ τ F f σ (gsavEI2Iter h ε κ τ F f σ uInit n)).1) ^ 2 := by
      positivity
    linarith

/-- One-step discrete maximum bound principle for GSAV-EI2 (for `u^{n+1}`, prediction, and
midpoint). -/
theorem gsavEI2Step_mbp {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {state : (ZMod M × ZMod M → ℝ) × ℝ} (hstate : discLinfNorm state.1 ≤ β) :
    discLinfNorm (gsavEI2Step h ε κ τ F f σ state).1 ≤ β ∧
      discLinfNorm (gsavEI2Pred h ε κ τ F f σ state).1 ≤ β ∧
      discLinfNorm (gsavEI2Mid h ε κ τ F f σ state).1 ≤ β := by
  have hpred : discLinfNorm (gsavEI2Pred h ε κ τ F f σ state).1 ≤ β := by
    rw [gsavEI2Pred_def]
    exact gsavEI1Step_mbp hβ hτ hσ hf hfβ hfnβ hκ hstate
  have hmid : discLinfNorm (gsavEI2Mid h ε κ τ F f σ state).1 ≤ β := by
    rw [gsavEI2Mid_def, discLinfNorm_smul, abs_of_nonneg (by positivity)]
    have hadd := (discLinfNorm_add_le state.1 _).trans (add_le_add hstate hpred)
    linarith
  refine ⟨?_, hpred, hmid⟩
  set mid := gsavEI2Mid h ε κ τ F f σ state
  have hN : gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2 =
      fun p ↦ gsavFactor h F σ mid.1 mid.2 * (f (mid.1 p) + κ * mid.1 p) := by
    ext p; rw [gsavNonlinearOp_apply]; ring
  change discLinfNorm (NormedSpace.exp (-τ • gsavLinearOp M h ε κ
      (gsavFactor h F σ mid.1 mid.2)) *ᵥ state.1 +
    τ • (NumericalAnalysis.phiSeries 1 (-τ • gsavLinearOp M h ε κ
      (gsavFactor h F σ mid.1 mid.2)) *ᵥ
      gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2)) ≤ β
  rw [hN]
  exact ei_step_discLinfNorm_le hβ hτ (gsavFactor_pos hσ mid.1 mid.2)
    hf hfβ hfnβ hκ hstate hmid

/-- Unconditional discrete maximum bound principle $\|u^n\|_\infty \le \beta$ for GSAV-EI2. -/
theorem gsavEI2_mbp {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hσ : ∀ x : ℝ, 0 < σ x) (hf : ContDiff ℝ 1 f)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β) (n : ℕ) :
    discLinfNorm (gsavEI2Iter h ε κ τ F f σ uInit n).1 ≤ β := by
  induction n with
  | zero => simpa only [gsavEI2Iter_zero] using hu0
  | succ n ih => exact (gsavEI2Step_mbp hβ hτ hσ hf hfβ hfnβ hκ ih).1

/-- $L^2$ step-increment estimates for GSAV-EI2:
$\|u^{n+1} - u^n\| \le \tau \beta (M h)(M_h + G^* \kappa)$,
$\|\widetilde{u}^{n+1} - u^n\| \le \tau \beta (M h)(M_h + G^* \kappa)$, and
$\|u^{n+1} - \widetilde{u}^{n+1}\| \le 2\tau \beta (M h)(M_h + G^* \kappa)$. -/
theorem gsavEI2_discL2Norm_sub_le {h ε κ τ β : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β) (n : ℕ) :
    let st := gsavEI2Iter h ε κ τ F f σ uInit n
    let pred := gsavEI2Pred h ε κ τ F f σ st
    let u1 := (gsavEI2Iter h ε κ τ F f σ uInit (n + 1)).1
    let inc := τ * β * ((M : ℝ) * h) *
      (gsavMh h ε β κ F σ uInit + gsavGUpper h ε β F σ uInit * κ)
    discL2Norm h (u1 - st.1) ≤ inc ∧
      discL2Norm h (pred.1 - st.1) ≤ inc ∧
      discL2Norm h (u1 - pred.1) ≤ 2 * inc := by
  intro st pred u1 inc
  have hu_bd : discLinfNorm st.1 ≤ β :=
    gsavEI2_mbp (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
  have ⟨hs_bd, _⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
    (F := F) (f := f) uInit n
  have ⟨_, _, hmid_inf⟩ := gsavEI2Step_mbp (h := h) (ε := ε) (F := F)
    hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu_bd
  have hmid_s : (gsavEI2Mid h ε κ τ F f σ st).2 ≤ discEnergy h ε F uInit := by
    have ⟨h1, h2⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
      (F := F) (f := f) uInit n
    rw [gsavEI2Mid_def]; dsimp only; linarith
  have hg_le : gsavFactor h F σ st.1 st.2 ≤ gsavGUpper h ε β F σ uInit :=
    gsavFactor_le_gsavGUpper hσ hF hu_bd hs_bd
  have hgMid_le : gsavFactor h F σ (gsavEI2Mid h ε κ τ F f σ st).1
      (gsavEI2Mid h ε κ τ F f σ st).2 ≤ gsavGUpper h ε β F σ uInit :=
    gsavFactor_le_gsavGUpper hσ hF hmid_inf hmid_s
  have hdu1 : discL2Norm h (u1 - st.1) ≤ inc := by
    set mid := gsavEI2Mid h ε κ τ F f σ st
    have hN : gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2 =
        fun p ↦ gsavFactor h F σ mid.1 mid.2 * (f (mid.1 p) + κ * mid.1 p) := by
      ext p; rw [gsavNonlinearOp_apply]; ring
    dsimp only [u1, inc]
    rw [gsavEI2Iter_succ, gsavEI2Step_def, gsavMh_def]
    dsimp only
    change discL2Norm h ((NormedSpace.exp (-τ • gsavLinearOp M h ε κ
        (gsavFactor h F σ mid.1 mid.2)) *ᵥ st.1 +
      τ • (NumericalAnalysis.phiSeries 1 (-τ • gsavLinearOp M h ε κ
        (gsavFactor h F σ mid.1 mid.2)) *ᵥ
        gsavNonlinearOp h F f σ κ mid.1 mid.2 mid.1 mid.2)) - st.1) ≤ _
    rw [hN]
    exact ei_step_discL2Norm_sub_le hh hβ hτ.le
      (gsavFactor_pos hσ.pos _ _) hgMid_le hf hfβ hfnβ hκ hu_bd hmid_inf
  have hdu_pred : discL2Norm h (pred.1 - st.1) ≤ inc := by
    have hN : gsavNonlinearOp h F f σ κ st.1 st.2 st.1 st.2 =
        fun p ↦ gsavFactor h F σ st.1 st.2 * (f (st.1 p) + κ * st.1 p) := by
      ext p; rw [gsavNonlinearOp_apply]; ring
    dsimp only [pred, inc]
    rw [gsavEI2Pred_def, gsavEI1Step_def, gsavMh_def]
    dsimp only
    rw [hN]
    exact ei_step_discL2Norm_sub_le hh hβ hτ.le
      (gsavFactor_pos hσ.pos st.1 st.2) hg_le hf hfβ hfnβ hκ hu_bd hu_bd
  have hdiff_up : discL2Norm h (u1 - pred.1) ≤ 2 * inc := by
    have heq : u1 - pred.1 = (u1 - st.1) - (pred.1 - st.1) := by abel
    rw [heq]
    exact (discL2Norm_sub_le h _ _).trans (by linarith)
  exact ⟨hdu1, hdu_pred, hdiff_up⟩

/-- Auxiliary-variable lower bounds $\widehat{S}_* \le s^n$, $\widetilde{s}^{n+1}$,
$\widetilde{s}^{n+1/2}$ and uniform feedback-factor bounds $\widehat{G}_* \le g(u^n, s^n),
g(\widetilde{u}^{n+1/2}, \widetilde{s}^{n+1/2}) \le G^*$ for GSAV-EI2. -/
theorem gsavEI2_s_and_g_bounds {h ε κ τ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) * τ ≤ T) :
    let st := gsavEI2Iter h ε κ τ F f σ uInit n
    let pred := gsavEI2Pred h ε κ τ F f σ st
    let mid := gsavEI2Mid h ε κ τ F f σ st
    gsavEI2SLower h ε β κ T F f σ uInit ≤ st.2 ∧
      gsavEI2SLower h ε β κ T F f σ uInit ≤ pred.2 ∧
      gsavEI2SLower h ε β κ T F f σ uInit ≤ mid.2 ∧
      (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ st.1 st.2 ∧
        gsavFactor h F σ st.1 st.2 ≤ gsavGUpper h ε β F σ uInit) ∧
      (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ mid.1 mid.2 ∧
        gsavFactor h F σ mid.1 mid.2 ≤ gsavGUpper h ε β F σ uInit) := by
  intro st pred mid
  set G_up := gsavGUpper h ε β F σ uInit
  set M_h := gsavMh h ε β κ F σ uInit
  set F0 := c0NormOn β f
  set D1 := G_up * F0 * β * ((M : ℝ) * h) ^ 2 * (M_h + G_up * κ)
  set D2 := G_up * κ * β ^ 2 * ((M : ℝ) * h) ^ 2 * (M_h + G_up * κ) ^ 2
  have hG_pos : 0 < G_up := gsavGUpper_pos h ε β F hσ.pos uInit
  have hMh_pos : 0 < M_h := gsavMh_pos h ε β hκpos F hσ.pos uInit
  have hF0_nn : 0 ≤ F0 := c0NormOn_nonneg hβ.le f
  have hD1_nn : 0 ≤ D1 := by dsimp only [D1]; positivity
  have hD2_nn : 0 ≤ D2 := by dsimp only [D2]; positivity
  have hτ_le_T : τ ≤ T := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc τ = 1 * τ := (one_mul τ).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) * τ := mul_le_mul_of_nonneg_right h1 hτ.le
      _ ≤ T := hn
  have hT_nn : 0 ≤ T := hτ.le.trans hτ_le_T
  have hstep_s (k : ℕ) :
      (gsavEI2Iter h ε κ τ F f σ uInit k).2 - (D1 + D2 * T) * τ ≤
        (gsavEI2Iter h ε κ τ F f σ uInit (k + 1)).2 := by
    set stk := gsavEI2Iter h ε κ τ F f σ uInit k
    set predk := gsavEI2Pred h ε κ τ F f σ stk
    set midk := gsavEI2Mid h ε κ τ F f σ stk
    set u1k := (gsavEI2Iter h ε κ τ F f σ uInit (k + 1)).1
    have huk := gsavEI2_mbp (h := h) (ε := ε) (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 k
    have ⟨hsk_up, _⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
      (F := F) (f := f) uInit k
    have ⟨_, _, hmidk_bd⟩ := gsavEI2Step_mbp (h := h) (ε := ε) (F := F)
      hβ hτ.le hσ.pos hf hfβ hfnβ hκ huk
    have hmidk_s : midk.2 ≤ discEnergy h ε F uInit := by
      have ⟨h1, h2⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
        (F := F) (f := f) uInit k
      rw [show midk = gsavEI2Mid h ε κ τ F f σ stk from rfl, gsavEI2Mid_def]
      dsimp only; linarith
    have hgMid_pos : 0 < gsavFactor h F σ midk.1 midk.2 := gsavFactor_pos hσ.pos midk.1 midk.2
    have hgMid_le : gsavFactor h F σ midk.1 midk.2 ≤ G_up :=
      gsavFactor_le_gsavGUpper hσ hF hmidk_bd hmidk_s
    have ⟨hdu1, _, hdiff_up⟩ :=
      gsavEI2_discL2Norm_sub_le (ε := ε) hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 k
    have ht1 := gsav_s_step_prod_le hh.le hG_pos.le hF0_nn hgMid_le
      (discL2Norm_f_le hh hβ hf.continuous hmidk_bd) hdu1
    have hD1_eq : G_up * (F0 * ((M : ℝ) * h) * (τ * β * ((M : ℝ) * h) * (M_h + G_up * κ))) =
        D1 * τ := by dsimp only [D1, G_up, M_h]; ring
    rw [hD1_eq] at ht1
    have ht2 : (κ / 2) * gsavFactor h F σ midk.1 midk.2 *
        |discInner h (u1k - predk.1) (u1k - stk.1)| ≤ D2 * T * τ := by
      have hcs := abs_discInner_le h (u1k - predk.1) (u1k - stk.1)
      have hdiff_T : discL2Norm h (u1k - predk.1) ≤
          2 * T * β * ((M : ℝ) * h) * (M_h + G_up * κ) := by
        refine hdiff_up.trans ?_
        have hfac_nn : 0 ≤ β * ((M : ℝ) * h) * (M_h + G_up * κ) := by positivity
        calc 2 * (τ * β * ((M : ℝ) * h) * (M_h + G_up * κ))
            = 2 * τ * (β * ((M : ℝ) * h) * (M_h + G_up * κ)) := by ring
          _ ≤ 2 * T * (β * ((M : ℝ) * h) * (M_h + G_up * κ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hfac_nn
          _ = 2 * T * β * ((M : ℝ) * h) * (M_h + G_up * κ) := by ring
      calc (κ / 2) * gsavFactor h F σ midk.1 midk.2 *
            |discInner h (u1k - predk.1) (u1k - stk.1)|
          ≤ (κ / 2) * G_up * (discL2Norm h (u1k - predk.1) * discL2Norm h (u1k - stk.1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hgMid_le (by positivity)) hcs
              (abs_nonneg _) (by positivity)
        _ ≤ (κ / 2) * G_up * ((2 * T * β * ((M : ℝ) * h) * (M_h + G_up * κ)) *
              (τ * β * ((M : ℝ) * h) * (M_h + G_up * κ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hdiff_T hdu1 (discL2Norm_nonneg h _)
              (by positivity)) (by positivity)
        _ = D2 * T * τ := by dsimp only [D2, G_up, M_h]; ring
    have hs1 : (gsavEI2Iter h ε κ τ F f σ uInit (k + 1)).2 =
        stk.2 - gsavFactor h F σ midk.1 midk.2 *
          discInner h (fun p ↦ f (midk.1 p)) (u1k - stk.1) +
        (κ / 2) * gsavFactor h F σ midk.1 midk.2 * discInner h (u1k - predk.1) (u1k - stk.1) := rfl
    have h1 := mul_le_mul_of_nonneg_left
      (le_abs_self (discInner h (fun p ↦ f (midk.1 p)) (u1k - stk.1))) hgMid_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (neg_le_abs (discInner h (u1k - predk.1) (u1k - stk.1)))
      (mul_nonneg (div_nonneg hκpos.le zero_le_two) hgMid_pos.le)
    rw [hs1]
    linarith [ht1, ht2]
  have hrec (k : ℕ) :
      (gsavEI2Iter h ε κ τ F f σ uInit 0).2 - (D1 + D2 * T) * ((k : ℝ) * τ) ≤
        (gsavEI2Iter h ε κ τ F f σ uInit k).2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep_s k
      have hcast : ((k + 1 : ℕ) : ℝ) * τ = (k : ℝ) * τ + τ := by push_cast; ring
      rw [hcast]
      linarith
  have hs0 : -bulkEnergyBound M h β F ≤ (gsavEI2Iter h ε κ τ F f σ uInit 0).2 := by
    rw [gsavEI2Iter_zero]
    exact (abs_le.mp (abs_bulkEnergy_le_bulkEnergyBound h hF hu0)).1
  have hn_le_T : (n : ℝ) * τ ≤ T := by
    have hcast : (n : ℝ) * τ ≤ ((n + 1 : ℕ) : ℝ) * τ := by
      push_cast; nlinarith [hτ.le]
    exact hcast.trans hn
  have hsn_ge : -bulkEnergyBound M h β F - D1 * T - D2 * T ^ 2 ≤ st.2 := by
    have hmul : (D1 + D2 * T) * ((n : ℝ) * τ) ≤ (D1 + D2 * T) * T :=
      mul_le_mul_of_nonneg_left hn_le_T (add_nonneg hD1_nn (mul_nonneg hD2_nn hT_nn))
    have hrec_n := hrec n
    linarith [show (D1 + D2 * T) * T = D1 * T + D2 * T ^ 2 by ring]
  have hpred_ge : st.2 - D1 * T ≤ pred.2 := by
    have hun := gsavEI2_mbp (h := h) (ε := ε) (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
    have ⟨hsn_up, _⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
      (F := F) (f := f) uInit n
    have hg_pos : 0 < gsavFactor h F σ st.1 st.2 := gsavFactor_pos hσ.pos st.1 st.2
    have hg_le : gsavFactor h F σ st.1 st.2 ≤ G_up :=
      gsavFactor_le_gsavGUpper hσ hF hun hsn_up
    have ⟨_, hdu_pred, _⟩ :=
      gsavEI2_discL2Norm_sub_le (ε := ε) hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 n
    have hprod : gsavFactor h F σ st.1 st.2 *
        |discInner h (fun p ↦ f (st.1 p)) (pred.1 - st.1)| ≤ D1 * T := by
      have h1 := gsav_s_step_prod_le hh.le hG_pos.le hF0_nn hg_le
        (discL2Norm_f_le hh hβ hf.continuous hun) hdu_pred
      have hD1_eq : G_up * (F0 * ((M : ℝ) * h) * (τ * β * ((M : ℝ) * h) * (M_h + G_up * κ))) =
          D1 * τ := by dsimp only [D1, G_up, M_h]; ring
      rw [hD1_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hτ_le_T hD1_nn)
    have hp_eq : pred.2 = st.2 - gsavFactor h F σ st.1 st.2 *
        discInner h (fun p ↦ f (st.1 p)) (pred.1 - st.1) := by
      rw [show pred = gsavEI2Pred h ε κ τ F f σ st from rfl, gsavEI2Pred_def, gsavEI1Step_def]
    have hmul_le := mul_le_mul_of_nonneg_left
      (le_abs_self (discInner h (fun p ↦ f (st.1 p)) (pred.1 - st.1))) hg_pos.le
    linarith
  have hS_def : gsavEI2SLower h ε β κ T F f σ uInit =
      -bulkEnergyBound M h β F - 2 * D1 * T - D2 * T ^ 2 := by
    rw [gsavEI2SLower_def]; dsimp only [D1, D2, G_up, M_h, F0]; ring
  have hsn_low : gsavEI2SLower h ε β κ T F f σ uInit ≤ st.2 := by
    rw [hS_def]; linarith [mul_nonneg hD1_nn hT_nn]
  have hpred_low : gsavEI2SLower h ε β κ T F f σ uInit ≤ pred.2 := by
    rw [hS_def]; linarith
  have hmid_low : gsavEI2SLower h ε β κ T F f σ uInit ≤ mid.2 := by
    rw [show mid = gsavEI2Mid h ε κ τ F f σ st from rfl, gsavEI2Mid_def]; dsimp only; linarith
  have hun := gsavEI2_mbp (h := h) (ε := ε) (F := F) hβ hτ.le hσ.pos hf hfβ hfnβ hκ hu0 n
  have ⟨hsn_up, _⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
    (F := F) (f := f) uInit n
  have ⟨_, _, hmid_bd⟩ := gsavEI2Step_mbp (h := h) (ε := ε) (F := F)
    hβ hτ.le hσ.pos hf hfβ hfnβ hκ hun
  have hmid_s : mid.2 ≤ discEnergy h ε F uInit := by
    rw [show mid = gsavEI2Mid h ε κ τ F f σ st from rfl, gsavEI2Mid_def]
    have ⟨h1, h2⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
      (F := F) (f := f) uInit n
    dsimp only; linarith
  refine ⟨hsn_low, hpred_low, hmid_low,
    ⟨?_, gsavFactor_le_gsavGUpper hσ hF hun hsn_up⟩,
    ⟨?_, gsavFactor_le_gsavGUpper hσ hF hmid_bd hmid_s⟩⟩
  · rw [gsavEI2GLower_def]; exact gsavFactor_ge_of_s_ge hσ hF hun hsn_low
  · rw [gsavEI2GLower_def]; exact gsavFactor_ge_of_s_ge hσ hF hmid_bd hmid_low

/-- Uniform $\tau$-independent feedback-factor bounds
$\widehat{G}_* \le g(u^n, s^n) \le G^*$ and
$\widehat{G}_* \le g(\widetilde{u}^{n+1/2}, \widetilde{s}^{n+1/2}) \le G^*$ for GSAV-EI2
when $(n + 1)\tau \le T$. -/
theorem gsavEI2_g_bounds {h ε κ τ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {n : ℕ} (hn : ((n + 1 : ℕ) : ℝ) * τ ≤ T) :
    let st := gsavEI2Iter h ε κ τ F f σ uInit n
    let mid := gsavEI2Mid h ε κ τ F f σ st
    (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ st.1 st.2 ∧
        gsavFactor h F σ st.1 st.2 ≤ gsavGUpper h ε β F σ uInit) ∧
      (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ mid.1 mid.2 ∧
        gsavFactor h F σ mid.1 mid.2 ≤ gsavGUpper h ε β F σ uInit) :=
  (gsavEI2_s_and_g_bounds hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 hn).2.2.2

/-- Floor-index form of the uniform GSAV-EI2 feedback-factor bounds for
$n + 1 \le \lfloor T / \tau \rfloor$. -/
theorem gsavEI2_g_bounds_of_le_floor {h ε κ τ β T : ℝ} {F f σ : ℝ → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hκpos : 0 < κ) (hτ : 0 < τ) (hT : 0 < T) (hσ : IsGSAVSigma σ)
    (hf : ContDiff ℝ 1 f) (hF : Continuous F)
    (hfβ : f β ≤ 0) (hfnβ : 0 ≤ f (-β)) (hκ : c0NormOn β (deriv f) ≤ κ)
    {uInit : ZMod M × ZMod M → ℝ} (hu0 : discLinfNorm uInit ≤ β)
    {n : ℕ} (hn : n + 1 ≤ Nat.floor (T / τ)) :
    let st := gsavEI2Iter h ε κ τ F f σ uInit n
    let mid := gsavEI2Mid h ε κ τ F f σ st
    (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ st.1 st.2 ∧
        gsavFactor h F σ st.1 st.2 ≤ gsavGUpper h ε β F σ uInit) ∧
      (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ mid.1 mid.2 ∧
        gsavFactor h F σ mid.1 mid.2 ≤ gsavGUpper h ε β F σ uInit) := by
  have hn_real : ((n + 1 : ℕ) : ℝ) * τ ≤ T :=
    (le_div_iff₀ hτ).mp ((Nat.le_floor_iff (div_nonneg hT.le hτ.le)).mp hn)
  exact gsavEI2_g_bounds hh hβ hκpos hτ hσ hf hF hfβ hfnβ hκ hu0 hn_real

end GSAVEI2

/-! ### 4. Joint Non-Vacuity Witness and Erratum Counterexample -/

section ConcreteModelsAndWitnesses

/-- Counterexample demonstrating the sign erratum in the stabilized GSAV1 scheme (see
`README.md#formalization-notes`):
with the literal printed sign $+\kappa g(u^n, s^n)(u^{n+1} - u^n)$, $\sigma \equiv 1$,
$f(x) = x - x^3$, $\kappa = 2$, $\beta = 1$, $M = 2$, $h = 1/2$, $\varepsilon = 1/100$, and
$u^0 \equiv 1/2$,
1. at $\tau = 1/2$ ($\tau \kappa g = 1$), no grid function $u^1$ satisfies the printed equation;
2. at $\tau = 11/20$ ($\tau \kappa g > 1$), $u^1 \equiv -25/16$ solves the printed equation yet
   violates both the MBP ($\|u^1\|_\infty = 25/16 > 1$) and modified-energy dissipation. -/
theorem exists_counterexample_literal_GSAV1_sign :
    let h : ℝ := 1 / 2
    let ε : ℝ := 1 / 100
    let κ : ℝ := 2
    let F := doubleWellPotential
    let f := doubleWellReaction
    let σ : ℝ → ℝ := fun _ ↦ 1
    let u0 : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 1 / 2
    let s0 : ℝ := bulkEnergy h F u0
    let g0 : ℝ := gsavFactor h F σ u0 s0
    discLinfNorm u0 ≤ 1 ∧
      (¬ ∃ u1 : ZMod 2 × ZMod 2 → ℝ,
        ((1 / 2 : ℝ)⁻¹ • (u1 - u0) =
          ε ^ 2 • (discreteLaplacian 2 h *ᵥ u1) + (fun p ↦ g0 * f (u0 p)) +
            (κ * g0) • (u1 - u0))) ∧
      ∃ u1 : ZMod 2 × ZMod 2 → ℝ,
        let s1 := s0 - g0 * discInner h (fun p ↦ f (u0 p)) (u1 - u0)
        ((11 / 20 : ℝ)⁻¹ • (u1 - u0) =
          ε ^ 2 • (discreteLaplacian 2 h *ᵥ u1) + (fun p ↦ g0 * f (u0 p)) +
            (κ * g0) • (u1 - u0)) ∧
        1 < discLinfNorm u1 ∧ modifiedEnergy h ε u0 s0 < modifiedEnergy h ε u1 s1 := by
  intro h ε κ F f σ u0 s0 g0
  have hg0 : g0 = 1 := gsavFactor_const_one h F u0 s0
  have hu0_inf : discLinfNorm u0 ≤ 1 := by
    rw [show u0 = fun _ ↦ (1 / 2 : ℝ) from rfl, discLinfNorm_const]
    norm_num
  have hno_sol : ¬ ∃ u1 : ZMod 2 × ZMod 2 → ℝ,
      ((1 / 2 : ℝ)⁻¹ • (u1 - u0) =
        ε ^ 2 • (discreteLaplacian 2 h *ᵥ u1) + (fun p ↦ g0 * f (u0 p)) +
          (κ * g0) • (u1 - u0)) := by
    rintro ⟨u1, hu1⟩
    have hsum := congrArg (fun v : ZMod 2 × ZMod 2 → ℝ ↦ ∑ p : ZMod 2 × ZMod 2, v p) hu1
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_discreteLaplacian_mulVec, mul_zero, zero_add] at hsum
    have hcongr : ∑ p : ZMod 2 × ZMod 2, f (u0 p) = 4 * (3 / 8 : ℝ) := by
      have hf0 : ∀ p : ZMod 2 × ZMod 2, f (u0 p) = 3 / 8 := fun p ↦ by
        dsimp only [f, u0]; rw [doubleWellReaction_def]; norm_num
      simp_rw [hf0]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
      norm_num
    rw [hcongr, hg0] at hsum
    dsimp only [κ] at hsum
    linarith
  refine ⟨hu0_inf, hno_sol, fun _ ↦ -(25 / 16 : ℝ), ?_, ?_, ?_⟩
  · ext p
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      discreteLaplacian_mulVec_const, Pi.zero_apply, mul_zero, zero_add, hg0]
    dsimp only [f, u0, κ]; rw [doubleWellReaction_def]
    norm_num
  · rw [discLinfNorm_const]; norm_num
  · have hu1_grad : discreteGrad 2 h (fun _ ↦ -(25 / 16 : ℝ)) = 0 := discreteGrad_const 2 h _
    have hu0_grad : discreteGrad 2 h u0 = 0 := discreteGrad_const 2 h _
    rw [modifiedEnergy_def, modifiedEnergy_def, hu1_grad, hu0_grad, discVecL2Norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add, zero_add, hg0, one_mul, discInner_def]
    have hsum : ∑ p : ZMod 2 × ZMod 2,
        f (u0 p) * ((fun _ : ZMod 2 × ZMod 2 ↦ -(25 / 16 : ℝ)) - u0) p =
        4 * ((3 / 8 : ℝ) * (-(25 / 16 : ℝ) - 1 / 2)) := by
      have hf0 : ∀ p : ZMod 2 × ZMod 2,
          f (u0 p) * ((fun _ : ZMod 2 × ZMod 2 ↦ -(25 / 16 : ℝ)) - u0) p =
          (3 / 8 : ℝ) * (-(25 / 16 : ℝ) - 1 / 2) := fun p ↦ by
        simp only [Pi.sub_apply]
        dsimp only [f, u0]; rw [doubleWellReaction_def]; norm_num
      simp_rw [hf0]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
      norm_num
    rw [hsum]
    dsimp only [h]
    linarith

/-- Intended-domain joint non-vacuity witness on a nonconstant grid state over `ZMod 4 × ZMod 4`
for the double-well Allen--Cahn model ($h = 1/4$, $\varepsilon = 1/100$, $\kappa = 2$, $\beta = 1$,
$\sigma(x) = e^{a x}$ with $a > 0$), instantiating all GSAV-EI1, stabilized GSAV1, and GSAV-EI2
dissipation, MBP, and feedback-factor bound theorems simultaneously. -/
theorem doubleWell_schemes_witness {a τ T : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hT : 0 < T) :
    let h : ℝ := 1 / 4
    let ε : ℝ := 1 / 100
    let κ : ℝ := 2
    let β : ℝ := 1
    let F := doubleWellPotential
    let f := doubleWellReaction
    let σ : ℝ → ℝ := fun x ↦ Real.exp (a * x)
    let uInit : ZMod 4 × ZMod 4 → ℝ := fun p ↦ if p.1 = 0 then 1 / 2 else -(1 / 2)
    uInit (0, 0) ≠ uInit (1, 0) ∧
      IsGSAVSigma σ ∧
      (gsavLinearOp 4 h ε κ (gsavFactor h F σ uInit (bulkEnergy h F uInit))).PosDef ∧
      (∀ n : ℕ,
        modifiedEnergy h ε (gsavEI1Iter h ε κ τ F f σ uInit (n + 1)).1
            (gsavEI1Iter h ε κ τ F f σ uInit (n + 1)).2 ≤
          modifiedEnergy h ε (gsavEI1Iter h ε κ τ F f σ uInit n).1
            (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∧
        (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤ discEnergy h ε F uInit ∧
        discLinfNorm (gsavEI1Iter h ε κ τ F f σ uInit n).1 ≤ β) ∧
      (∀ n : ℕ, (n : ℝ) * τ ≤ T →
        gsavEI1GLower h ε β κ T F f σ uInit ≤
            gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
              (gsavEI1Iter h ε κ τ F f σ uInit n).2 ∧
          gsavFactor h F σ (gsavEI1Iter h ε κ τ F f σ uInit n).1
              (gsavEI1Iter h ε κ τ F f σ uInit n).2 ≤
            gsavGUpper h ε β F σ uInit) ∧
      (∀ n : ℕ,
        modifiedEnergy h ε (gsav1StabIter h ε κ τ F f σ uInit (n + 1)).1
            (gsav1StabIter h ε κ τ F f σ uInit (n + 1)).2 ≤
          modifiedEnergy h ε (gsav1StabIter h ε κ τ F f σ uInit n).1
            (gsav1StabIter h ε κ τ F f σ uInit n).2 ∧
        discLinfNorm (gsav1StabIter h ε κ τ F f σ uInit n).1 ≤ β) ∧
      (∀ n : ℕ,
        modifiedEnergy h ε (gsavEI2Iter h ε κ τ F f σ uInit (n + 1)).1
            (gsavEI2Iter h ε κ τ F f σ uInit (n + 1)).2 ≤
          modifiedEnergy h ε (gsavEI2Iter h ε κ τ F f σ uInit n).1
            (gsavEI2Iter h ε κ τ F f σ uInit n).2 ∧
        (gsavEI2Iter h ε κ τ F f σ uInit n).2 ≤ discEnergy h ε F uInit ∧
        (gsavEI2Pred h ε κ τ F f σ (gsavEI2Iter h ε κ τ F f σ uInit n)).2 ≤
          discEnergy h ε F uInit ∧
        discLinfNorm (gsavEI2Iter h ε κ τ F f σ uInit n).1 ≤ β) ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * τ ≤ T →
        let st := gsavEI2Iter h ε κ τ F f σ uInit n
        let mid := gsavEI2Mid h ε κ τ F f σ st
        (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ st.1 st.2 ∧
            gsavFactor h F σ st.1 st.2 ≤ gsavGUpper h ε β F σ uInit) ∧
          (gsavEI2GLower h ε β κ T F f σ uInit ≤ gsavFactor h F σ mid.1 mid.2 ∧
            gsavFactor h F σ mid.1 mid.2 ≤ gsavGUpper h ε β F σ uInit)) ∧
      0 < gsavEI1GLower h ε β κ T F f σ uInit ∧
      0 < gsavEI2GLower h ε β κ T F f σ uInit ∧
      0 < gsavGUpper h ε β F σ uInit ∧
      0 < T := by
  intro h ε κ β F f σ uInit
  have hne : uInit (0, 0) ≠ uInit (1, 0) := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp only [uInit, ite_true, h10, ite_false]
    norm_num
  have hσ : IsGSAVSigma σ := isGSAVSigma_exp_mul ha.le
  have hh : (0 : ℝ) < h := by norm_num
  have hβ : (0 : ℝ) < β := by norm_num
  have hκpos : (0 : ℝ) < κ := by norm_num
  have hκ_le : c0NormOn β (deriv f) ≤ κ := c0NormOn_deriv_doubleWellReaction_le
  have hu0 : discLinfNorm uInit ≤ β := by
    rw [discLinfNorm_le_iff hβ.le]
    intro p
    dsimp only [uInit]
    split_ifs <;> norm_num [β]
  have hL_pd : (gsavLinearOp 4 h ε κ (gsavFactor h F σ uInit (bulkEnergy h F uInit))).PosDef :=
    posDef_gsavLinearOp 4 (mul_pos hκpos (gsavFactor_pos hσ.pos _ _))
  refine ⟨hne, hσ, hL_pd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hT⟩
  · intro n
    exact ⟨gsavEI1_energy_dissipation hh.ne' hκpos hτ hσ.pos uInit n,
      gsavEI1_s_le_discEnergy hh.ne' hκpos hτ hσ.pos uInit n,
      gsavEI1_mbp hβ hτ.le hσ.pos contDiff_doubleWellReaction
        doubleWellReaction_one_le doubleWellReaction_neg_one_nonneg hκ_le hu0 n⟩
  · intro n hn
    exact gsavEI1_g_bounds hh hβ hκpos hτ hσ contDiff_doubleWellReaction
      continuous_doubleWellPotential doubleWellReaction_one_le
      doubleWellReaction_neg_one_nonneg hκ_le hu0 hn
  · intro n
    exact ⟨gsav1Stab_energy_dissipation hh.ne' hκpos hτ hσ.pos uInit n,
      gsav1Stab_mbp hβ hτ.le hσ.pos contDiff_doubleWellReaction
        doubleWellReaction_one_le doubleWellReaction_neg_one_nonneg hκ_le hu0 n⟩
  · intro n
    have ⟨hs1, hs2⟩ := gsavEI2_s_le_discEnergy (h := h) (ε := ε) hh.ne' hκpos hτ hσ.pos
      (F := F) (f := f) uInit n
    exact ⟨gsavEI2_energy_dissipation hh.ne' hκpos hτ hσ.pos uInit n, hs1, hs2,
      gsavEI2_mbp hβ hτ.le hσ.pos contDiff_doubleWellReaction
        doubleWellReaction_one_le doubleWellReaction_neg_one_nonneg hκ_le hu0 n⟩
  · intro n hn
    exact gsavEI2_g_bounds hh hβ hκpos hτ hσ contDiff_doubleWellReaction
      continuous_doubleWellPotential doubleWellReaction_one_le
      doubleWellReaction_neg_one_nonneg hκ_le hu0 hn
  · exact gsavEI1GLower_pos h ε β κ T F f hσ.pos uInit
  · exact gsavEI2GLower_pos h ε β κ T F f hσ.pos uInit
  · exact gsavGUpper_pos h ε β F hσ.pos uInit

end ConcreteModelsAndWitnesses

end Papers.arxiv_2203_04532
