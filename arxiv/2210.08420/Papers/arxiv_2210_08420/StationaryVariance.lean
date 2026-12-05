module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2210_08420.SpectralEvolution

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationary Limit and Exact Quantum Total Variance

This module formalizes the stationary state characterization and exact quantum total variance
formula in Sections 2.3 and 4 (`\label{eq:TE}` and `\label{eq:tv}`) of Ishikawa, Kubota, and
Segawa (`arXiv:2210.08420v1`):
1. The stationary internal arc state `\psi_\infty = \mathbf{1}_A` (`stationaryState`) and
   stationary relative probability measure `\mu_\infty(u) = \kappa` (`stationaryMeasure`).
2. Fixed-point characterization `E_{PON} \psi_\infty + \rho = \psi_\infty` and uniqueness among
   reversal-symmetric states on connected `\kappa`-regular graphs.
3. Convergence `\lim_{t \to \infty} \psi_t(a) = \psi_\infty(a)` and
   `\lim_{t \to \infty} \mu_t(u) = \mu_\infty(u)`.
4. Exact closed-form quantum total variance:
   `\|\mu_t - \mu_\infty\|_{QTV} = \left(\frac{\kappa - 1}{\kappa + 1}\right)^t
   \left(2 - \left(\frac{\kappa - 1}{\kappa + 1}\right)^t\right) \kappa |V|`,
   together with its strict two-sided bounds (`line 404`) for `\kappa \ge 2` and `t \ge 1`.

## Main declarations

- `Papers.arxiv_2210_08420.stationaryState`,
  `Papers.arxiv_2210_08420.stationaryMeasure`: stationary arc state `\psi_\infty = \mathbf{1}_A`
  and stationary vertex measure `\mu_\infty`.
- `Papers.arxiv_2210_08420.eponOp_stationaryState_add_constInflow`,
  `Papers.arxiv_2210_08420.eq_stationaryState_of_eponOp_add_constInflow_of_symm`: fixed-point
  property and uniqueness of `\psi_\infty`.
- `Papers.arxiv_2210_08420.tendsto_internalState`,
  `Papers.arxiv_2210_08420.tendsto_relMeasure_internalState`: asymptotic convergence to the
  stationary state.
- `Papers.arxiv_2210_08420.quantumTotalVar_internalState`: exact formula `\label{eq:tv}` for
  `\|\mu_t - \mu_\infty\|_{QTV}`.
- `Papers.arxiv_2210_08420.lt_quantumTotalVar_internalState`,
  `Papers.arxiv_2210_08420.quantumTotalVar_internalState_lt`: strict two-sided bounds on
  `\|\mu_t - \mu_\infty\|_{QTV}` for `\kappa \ge 2` and `t \ge 1`.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

section StationaryAndTotalVar

/-- Stationary internal arc state `\psi_\infty = \mathbf{1}_A`. -/
def stationaryState (A : Type*) : A → ℂ :=
  fun _ ↦ 1

@[simp]
theorem stationaryState_apply (A : Type*) (a : A) : stationaryState A a = 1 :=
  rfl

/-- Stationary relative probability measure `\mu_\infty(u) = \sum_{t(a)=u} |\psi_\infty(a)|^2`. -/
noncomputable def stationaryMeasure (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] : Γ.V → ℝ :=
  relMeasure Γ (stationaryState Γ.E)

theorem stationaryMeasure_def (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] :
    stationaryMeasure Γ = relMeasure Γ (stationaryState Γ.E) :=
  rfl

/-- On a `\kappa`-regular graph, `\mu_\infty(u) = \kappa` for every `u \in Γ.V`. -/
theorem stationaryMeasure_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    {κ : ℕ} (hreg : IsRegular Γ κ) (u : Γ.V) :
    stationaryMeasure Γ u = (κ : ℝ) := by
  have hst : stationaryState Γ.E = fun _ : Γ.E ↦ (1 : ℂ) := rfl
  rw [stationaryMeasure_def, hst]
  simpa using relMeasure_const Γ κ hreg (1 : ℂ) u

/-- Fixed-point property: `E_{PON} \psi_\infty + \rho = \psi_\infty`. -/
theorem eponOp_stationaryState_add_constInflow (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) :
    eponOp Γ (stationaryState Γ.E) + constInflow κ = stationaryState Γ.E := by
  have hne : (κ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero κ
  ext a
  rw [Pi.add_apply, eponOp_apply_of_isRegular Γ κ hreg, constInflow_apply, stationaryState_apply]
  simp only [stationaryState_apply, Finset.sum_const, ← degree_def, hreg (Γ.src a), nsmul_eq_mul,
    mul_one]
  field_simp
  ring

/-- On a connected `\kappa`-regular graph, `\psi_\infty = \mathbf{1}_A` is the unique
reversal-symmetric fixed point of `E_{PON} \psi + \rho = \psi`. -/
theorem eq_stationaryState_of_eponOp_add_constInflow_of_symm (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected)
    {ψ : Γ.E → ℂ} (hfp : eponOp Γ ψ + constInflow κ = ψ)
    (hsymm : ∀ a : Γ.E, ψ (Γ.rev a) = ψ a) :
    ψ = stationaryState Γ.E := by
  have hne : (κ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero κ
  let g : Γ.V → ℂ := fun u ↦ ((κ : ℂ) + 1)⁻¹ * (∑ b ∈ inArcs Γ u, ψ b) + ((κ : ℂ) + 1)⁻¹
  have hψ_orig : ∀ a : Γ.E, ψ a = g (Γ.src a) := by
    intro a
    have ha := congrFun hfp a
    rw [Pi.add_apply, eponOp_apply_of_isRegular Γ κ hreg, constInflow_apply, hsymm a] at ha
    dsimp only [g]
    linear_combination -((1 : ℂ) / 2) * ha
  have harc : ∀ a : Γ.E, g (Γ.tgt a) = g (Γ.src a) := by
    intro a
    calc g (Γ.tgt a)
        = g (Γ.src (Γ.rev a)) := by rw [Γ.src_rev]
      _ = ψ (Γ.rev a) := (hψ_orig (Γ.rev a)).symm
      _ = ψ a := hsymm a
      _ = g (Γ.src a) := hψ_orig a
  have hg_const : ∀ u v : Γ.V, g u = g v := eq_const_of_forall_arc_eq hconn harc
  ext a
  have hψ_const : ∀ b : Γ.E, ψ b = ψ a := fun b ↦ by
    rw [hψ_orig b, hψ_orig a, hg_const (Γ.src b) (Γ.src a)]
  have hg_self : g (Γ.src a) = ψ a := (hψ_orig a).symm
  dsimp only [g] at hg_self
  simp_rw [hψ_const] at hg_self
  simp only [Finset.sum_const, ← degree_def, hreg (Γ.src a), nsmul_eq_mul] at hg_self
  have hmul := congrArg (fun z : ℂ ↦ ((κ : ℂ) + 1) * z) hg_self
  have hlin : ((κ : ℂ) + 1) * (((κ : ℂ) + 1)⁻¹ * ((κ : ℂ) * ψ a) + ((κ : ℂ) + 1)⁻¹) =
      (κ : ℂ) * ψ a + 1 := by
    field_simp
  rw [hlin] at hmul
  rw [stationaryState_apply]
  linear_combination -hmul

/-- Convergence of the internal Grover walk state to the stationary state:
`\lim_{t \to \infty} \psi_t(a) = \psi_\infty(a) = 1` for every `a \in Γ.E`. -/
theorem tendsto_internalState (Γ : TauCeti.SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (a : Γ.E) :
    Filter.Tendsto (fun t ↦ internalState Γ t a) Filter.atTop (nhds (stationaryState Γ.E a)) := by
  simp_rw [internalState_eq Γ hreg, stationaryState_apply]
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · have hA : IsEmpty Γ.E := ⟨fun a₀ ↦ by
      have hdeg := hreg (Γ.tgt a₀)
      rw [degree_def, Finset.card_eq_zero] at hdeg
      have hmem : a₀ ∈ inArcs Γ (Γ.tgt a₀) := (mem_inArcs Γ).mpr rfl
      rw [hdeg] at hmem
      exact Finset.notMem_empty a₀ hmem⟩
    exact hA.elim a
  · have hnorm : ‖((κ : ℂ) - 1) / ((κ : ℂ) + 1)‖ < 1 := by
      have hpos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
      have hnonneg : (0 : ℝ) ≤ (κ : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ
        linarith
      have hcast : (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) =
          ((((κ : ℝ) - 1) / ((κ : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnonneg hpos.le),
        div_lt_one hpos]
      linarith
    have hpow : Filter.Tendsto (fun t : ℕ ↦ (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) ^ t)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
    simpa using tendsto_const_nhds.sub hpow

/-- Relative probability measure at time step `t`:
`\mu_t(u) = \kappa \left(1 - \left(\frac{\kappa - 1}{\kappa + 1}\right)^t\right)^2`. -/
theorem relMeasure_internalState (Γ : TauCeti.SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (t : ℕ) (u : Γ.V) :
    relMeasure Γ (internalState Γ t) u =
      (κ : ℝ) * (1 - (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t) ^ 2 := by
  have hcast : ∀ a : Γ.E, internalState Γ t a =
      ((1 - (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t : ℝ) : ℂ) := by
    intro a
    rw [internalState_eq Γ hreg t a]
    push_cast
    rfl
  simp_rw [relMeasure_def, hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_const,
    ← degree_def, hreg u, nsmul_eq_mul]

/-- Convergence of the relative probability measure `\mu_t(u) \to \mu_\infty(u)` as
`t \to \infty`. -/
theorem tendsto_relMeasure_internalState (Γ : TauCeti.SerreGraph)
    [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (u : Γ.V) :
    Filter.Tendsto (fun t ↦ relMeasure Γ (internalState Γ t) u)
      Filter.atTop (nhds (stationaryMeasure Γ u)) := by
  simp_rw [relMeasure_internalState Γ hreg, stationaryMeasure_eq Γ hreg]
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · simp
  · have hr0 : (0 : ℝ) ≤ ((κ : ℝ) - 1) / ((κ : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ
      positivity
    have hr1 : ((κ : ℝ) - 1) / ((κ : ℝ) + 1) < 1 := by
      have hpos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
      rw [div_lt_one hpos]
      linarith
    have hpow : Filter.Tendsto (fun t : ℕ ↦ (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have hlim : Filter.Tendsto
        (fun t : ℕ ↦ (κ : ℝ) * (1 - (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t) ^ 2)
        Filter.atTop (nhds ((κ : ℝ) * (1 - (0 : ℝ)) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub hpow).pow 2)
    simpa using hlim

/-- Equation: exact quantum total variance at step `t`,
`\|\mu_t - \mu_\infty\|_{QTV} = \left(\frac{\kappa - 1}{\kappa + 1}\right)^t
\left(2 - \left(\frac{\kappa - 1}{\kappa + 1}\right)^t\right) \kappa |V|`. -/
theorem quantumTotalVar_internalState (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (t : ℕ) :
    quantumTotalVar (relMeasure Γ (internalState Γ t)) (stationaryMeasure Γ) =
      (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t *
        (2 - (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t) * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · have hzero : relMeasure Γ (internalState Γ t) = stationaryMeasure Γ := by
      ext u
      rw [relMeasure_internalState Γ hreg t u, stationaryMeasure_eq Γ hreg u]
      simp
    rw [hzero, quantumTotalVar_self]
    simp
  · let r : ℝ := ((κ : ℝ) - 1) / ((κ : ℝ) + 1)
    have hr0 : 0 ≤ r := by
      have h1 : (1 : ℝ) ≤ (κ : ℝ) := Nat.one_le_cast.mpr hκ
      dsimp only [r]
      positivity
    have hr1 : r ≤ 1 := by
      have hpos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
      dsimp only [r]
      rw [div_le_one hpos]
      linarith
    have hrt0 : 0 ≤ r ^ t := pow_nonneg hr0 t
    have hrt1 : r ^ t ≤ 1 := pow_le_one₀ hr0 hr1
    have hle : ∀ u : Γ.V, relMeasure Γ (internalState Γ t) u ≤ stationaryMeasure Γ u := by
      intro u
      rw [relMeasure_internalState Γ hreg t u, stationaryMeasure_eq Γ hreg u]
      have hsq : (1 - r ^ t) ^ 2 ≤ 1 := by nlinarith
      have hκ_nonneg : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
      calc (κ : ℝ) * (1 - r ^ t) ^ 2 ≤ (κ : ℝ) * 1 := mul_le_mul_of_nonneg_left hsq hκ_nonneg
        _ = (κ : ℝ) := mul_one _
    rw [quantumTotalVar_eq_of_le hle]
    have hdiff : ∀ u : Γ.V, stationaryMeasure Γ u - relMeasure Γ (internalState Γ t) u =
        r ^ t * (2 - r ^ t) * (κ : ℝ) := by
      intro u
      rw [stationaryMeasure_eq Γ hreg u, relMeasure_internalState Γ hreg t u]
      dsimp only [r]
      ring
    simp_rw [hdiff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- Strict lower bound in line 404:
`\left(\frac{\kappa - 1}{\kappa + 1}\right)^t \kappa |V| < d_t` for `\kappa \ge 2` and `t \ge 1`. -/
theorem lt_quantumTotalVar_internalState (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected) (hκ : 2 ≤ κ) {t : ℕ} (ht : 1 ≤ t) :
    (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ) <
      quantumTotalVar (relMeasure Γ (internalState Γ t)) (stationaryMeasure Γ) := by
  rw [quantumTotalVar_internalState Γ hreg t]
  let r : ℝ := ((κ : ℝ) - 1) / ((κ : ℝ) + 1)
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by linarith)]
    linarith
  have hrt_lt : r ^ t < 1 := pow_lt_one₀ hr_pos.le hr_lt_one (by omega)
  have hrt_pos : 0 < r ^ t := pow_pos hr_pos t
  have hV_pos : (0 : ℝ) < (Fintype.card Γ.V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_connected hconn)
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by linarith
  have hpref_pos : 0 < r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by positivity
  calc r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ)
      = 1 * (r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) := (one_mul _).symm
    _ < (2 - r ^ t) * (r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) hpref_pos
    _ = r ^ t * (2 - r ^ t) * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by ring

/-- Strict upper bound in line 404:
`d_t < \left(\frac{\kappa - 1}{\kappa + 1}\right)^t 2 \kappa |V|` for `\kappa \ge 2` and
`t \ge 1`. -/
theorem quantumTotalVar_internalState_lt (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) (hconn : Γ.Connected) (hκ : 2 ≤ κ) {t : ℕ} (ht : 1 ≤ t) :
    quantumTotalVar (relMeasure Γ (internalState Γ t)) (stationaryMeasure Γ) <
      (((κ : ℝ) - 1) / ((κ : ℝ) + 1)) ^ t * 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by
  rw [quantumTotalVar_internalState Γ hreg t]
  let r : ℝ := ((κ : ℝ) - 1) / ((κ : ℝ) + 1)
  have h2 : (2 : ℝ) ≤ (κ : ℝ) := Nat.ofNat_le_cast.mpr hκ
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt_one : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by linarith)]
    linarith
  have hrt_pos : 0 < r ^ t := pow_pos hr_pos t
  have hrt_le : r ^ t ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_lt_one.le ht
  have hV_pos : (0 : ℝ) < (Fintype.card Γ.V : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_connected hconn)
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by linarith
  have hpref_pos : 0 < r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by positivity
  calc r ^ t * (2 - r ^ t) * (κ : ℝ) * (Fintype.card Γ.V : ℝ)
      = (2 - r ^ t) * (r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) := by ring
    _ < 2 * (r ^ t * (κ : ℝ) * (Fintype.card Γ.V : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) hpref_pos
    _ = r ^ t * 2 * (κ : ℝ) * (Fintype.card Γ.V : ℝ) := by ring

end StationaryAndTotalVar

end Papers.arxiv_2210_08420
