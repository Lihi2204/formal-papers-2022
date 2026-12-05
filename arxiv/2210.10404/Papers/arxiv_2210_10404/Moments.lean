module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir, Thomas Kriecherbauer, Lars Grüne, and Michael Margaliot, "On the gain of entrainment in
the n-dimensional ribosome flow model", arXiv:2210.10404, https://arxiv.org/abs/2210.10404
(J. R. Soc. Interface 20 (2023), DOI: 10.1098/rsif.2022.0763). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2210_10404.Entrainment

/-!
# Shifted Variables, Moments, Lower Bounds, and 1D No-GOE in the RFM

This module introduces the shifted coordinates $z_j(t) = \gamma_j(t) - e_j$ around
`Papers.«arxiv-2210.10404».rfmEquilibrium (Papers.«arxiv-2210.10404».rfmRateAverage T u)` and
develops the moment identities and quadratic
dissipation bounds used to analyze Gain of Entrainment (GOE) in the $n$-dimensional RFM:

1. **Shifted state variables**: `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol` ($z(t) = \gamma(t)
   - e$) and its
   extended sequence `Papers.«arxiv-2210.10404».rfmExtShiftedSol` ($z_0 \equiv 0$, $z_j \equiv 0$
   for $j > n$), with the
   shifted ODE `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol_hasDerivAt` and period average
   `Papers.«arxiv-2210.10404».periodAverage_rfmShiftedPeriodicSol`.
2. **Second- and third-order moments**: `Papers.«arxiv-2210.10404».rfmMoment2` ($\eta_{i,j} =
   \overline{u_i z_j}$) and
   `Papers.«arxiv-2210.10404».rfmMoment3` ($\eta_{i,j,k} = \overline{u_i z_j z_k}$), boundary
   vanishing, symmetry,
   proportionality from `[0, T)`, and constant-rate factoring.
3. **Compartmental conservation and production rate**: $\eta_{0,1} = -\eta_{n,n}$
   (`Papers.«arxiv-2210.10404».rfmMoment2_zero_one_eq_neg_last`), $R_P = -\eta_{0,1} + R_C$
   (`Papers.«arxiv-2210.10404».rfmPeriodicProductionRate_eq_sub_rfmMoment2`), no-GOE equivalence
   $\eta_{0,1} \ge 0$, and
   `Papers.«arxiv-2210.10404».exists_mem_Ico_u_zero_shifted_eq_neg_u_last_shifted`.
4. **Third-order moment reduction**: `Papers.«arxiv-2210.10404».rfmMoment3_eq` expressing
   $\eta_{i,i,i+1}$ via
   $\eta_{0,1}$, $\eta_{i,i}$, and $\eta_{i,i+1}$.
5. **Quadratic dissipation bounds**: `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_sub_eq_quad`,
   `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge`,
   `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_eq_iff`, strictness, and boundary bounds
   `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge_first`,
   `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge_last`.
6. **1D RFM no-GOE**: `Papers.«arxiv-2210.10404».rfm_dim1_not_hasGainOfEntrainment` and the equality
   characterization
   `Papers.«arxiv-2210.10404».rfm_dim1_periodicProductionRate_eq_iff`.

## Main declarations

- `Papers.«arxiv-2210.10404».rfmRateAverage_pos`, `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmExtShiftedSol`,
  `Papers.«arxiv-2210.10404».rfmExtShiftedSol_add_rfmExtState_eq`,
  `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol_hasDerivAt`,
  `Papers.«arxiv-2210.10404».periodAverage_rfmShiftedPeriodicSol`.
- `Papers.«arxiv-2210.10404».rfmMoment2`, `Papers.«arxiv-2210.10404».rfmMoment3`,
  `Papers.«arxiv-2210.10404».rfmMoment3_comm`,
  `Papers.«arxiv-2210.10404».rfmRate_eq_mul_of_eqOn_Ico`,
  `Papers.«arxiv-2210.10404».rfmMoment2_eq_mul_of_eqOn_Ico`,
  `Papers.«arxiv-2210.10404».rfmRate_eq_const_of_eqOn_Ico`,
  `Papers.«arxiv-2210.10404».rfmMoment2_const_of_eqOn_Ico`.
- `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_eq_neg_last`,
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate_eq_sub_rfmMoment2`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_iff_rfmMoment2_nonneg`,
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate_lt_iff_rfmMoment2_pos`,
  `Papers.«arxiv-2210.10404».exists_mem_Ico_u_zero_shifted_eq_neg_u_last_shifted`.
- `Papers.«arxiv-2210.10404».rfmMoment3_eq`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_sub_eq_quad`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_eq_iff`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_gt_of_exists_ne_zero`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge_first`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge_last`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_of_rfmMoment2_one_two_nonneg`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_of_rfmMoment2_penult_nonpos`.
- `Papers.«arxiv-2210.10404».rfm_dim1_not_hasGainOfEntrainment`,
  `Papers.«arxiv-2210.10404».rfm_dim1_periodicProductionRate_eq_iff`.

## Source correspondence

Source: `arXiv:2210.10404`, Section 3 (Main Results):
- `\label{eq:RFM_nd_shift}` (lines 666–696): `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmExtShiftedSol`,
  `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol_hasDerivAt`,
  `Papers.«arxiv-2210.10404».periodAverage_rfmShiftedPeriodicSol`,
  `Papers.«arxiv-2210.10404».rfmMoment2`, `Papers.«arxiv-2210.10404».rfmMoment3`.
- Proposition 2 (`\label{prop:suffu}`, `\eqref{eq:u0z1_unzn}`, `\eqref{eq:pott}`):
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_eq_neg_last`,
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate_eq_sub_rfmMoment2`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg`,
  `Papers.«arxiv-2210.10404».rfmPeriodicProductionRate_lt_of_rfmMoment2_pos`.
- Remark 1 (lines 715–721):
  `Papers.«arxiv-2210.10404».exists_mem_Ico_u_zero_shifted_eq_neg_u_last_shifted`.
- Proposition 3 (`\eqref{eq:etas}`): `Papers.«arxiv-2210.10404».rfmMoment3_eq`.
- Proposition 4 (`\label{prop:eta01ound}`, `\eqref{eq:eta01_ub_moments}`, `\eqref{eq:tightzi}`,
  `\eqref{eq:firine2}`, `\eqref{eq:secine2}`):
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_sub_eq_quad`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_eq_iff`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge_first`,
  `Papers.«arxiv-2210.10404».rfmMoment2_zero_one_ge_last`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_of_rfmMoment2_one_two_nonneg`,
  `Papers.«arxiv-2210.10404».not_hasRFMGainOfEntrainment_of_rfmMoment2_penult_nonpos`.
- Corollary 5 (`\eqref{eq:1d_strict_loe_cond}`):
  `Papers.«arxiv-2210.10404».rfm_dim1_not_hasGainOfEntrainment`,
  `Papers.«arxiv-2210.10404».rfm_dim1_periodicProductionRate_eq_iff`.
-/

@[expose] public section

open Filter Function MeasureTheory Set

namespace Papers.arxiv_2210_10404

open ODE Dynamics

/-! ## Shifted Periodic State and Extended Shifted Coordinates -/

section ShiftedVariables

private lemma hasDerivAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : HasDerivAt x v t) (k : Fin n) :
    HasDerivAt (fun s ↦ x s k) (v k) t := by
  change HasDerivAt (EuclideanSpace.proj k ∘ x) (EuclideanSpace.proj k v) t
  exact (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t hx

/-- For continuous, strictly positive, `T`-periodic transition rates (`0 < T`), every period average
`Papers.«arxiv-2210.10404».rfmRateAverage T u i` is strictly positive. -/
theorem rfmRateAverage_pos {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (i : Fin (n + 1)) :
    0 < rfmRateAverage T u i := periodAverage_pos_of_pos hT (hu_cont i) (hu_pos i)

/-- The shifted periodic RFM state $z(t) = \gamma(t) - e$ around
`Papers.«arxiv-2210.10404».rfmEquilibrium`. -/
noncomputable def rfmShiftedPeriodicSol {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  rfmPeriodicSol T u t - rfmEquilibrium (rfmRateAverage T u)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol`. -/
theorem rfmShiftedPeriodicSol_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    rfmShiftedPeriodicSol T u t = rfmPeriodicSol T u t - rfmEquilibrium (rfmRateAverage T u) := rfl

/-- Coordinatewise evaluation formula for `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol`. -/
@[simp, grind =]
theorem rfmShiftedPeriodicSol_apply {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) (k : Fin n) :
    rfmShiftedPeriodicSol T u t k =
      rfmPeriodicSol T u t k - rfmEquilibrium (rfmRateAverage T u) k := rfl

/-- Extended shifted coordinates on `ℕ`, with $z_0 = 0$, $z_{m+1} = z(m)$ for $m < n$, and $z_j = 0$
for $j > n$. -/
noncomputable def rfmExtShiftedSol {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => if h : m < n then rfmShiftedPeriodicSol T u t ⟨m, h⟩ else 0

/-- Defining formula for `Papers.«arxiv-2210.10404».rfmExtShiftedSol`. -/
theorem rfmExtShiftedSol_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (j : ℕ) :
    rfmExtShiftedSol T u t j = match j with
      | 0 => 0
      | m + 1 => if h : m < n then rfmShiftedPeriodicSol T u t ⟨m, h⟩ else 0 := by
  cases j <;> rfl

/-- The `0`-th extended shifted coordinate vanishes. -/
@[simp, grind =]
theorem rfmExtShiftedSol_zero {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    rfmExtShiftedSol T u t 0 = 0 := rfl

/-- Defining formula for `Papers.«arxiv-2210.10404».rfmExtShiftedSol` at a successor index. -/
theorem rfmExtShiftedSol_succ {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (m : ℕ) :
    rfmExtShiftedSol T u t (m + 1) =
      if h : m < n then rfmShiftedPeriodicSol T u t ⟨m, h⟩ else 0 := rfl

/-- For `m < n`, the `(m + 1)`-th extended shifted coordinate equals `z ⟨m, h⟩`. -/
@[simp, grind =]
theorem rfmExtShiftedSol_succ_of_lt {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) {m : ℕ} (h : m < n) :
    rfmExtShiftedSol T u t (m + 1) = rfmShiftedPeriodicSol T u t ⟨m, h⟩ := dite_eq_left h

/-- For `k : Fin n`, the `(k.val + 1)`-th extended shifted coordinate equals `z k`. -/
@[grind =]
theorem rfmExtShiftedSol_succ_fin {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (k : Fin n) : rfmExtShiftedSol T u t (k.val + 1) = rfmShiftedPeriodicSol T u t k :=
  dite_eq_left k.isLt

/-- For `n < j`, the `j`-th extended shifted coordinate vanishes. -/
@[simp, grind =]
theorem rfmExtShiftedSol_of_gt {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    {j : ℕ} (h : n < j) : rfmExtShiftedSol T u t j = 0 := by
  cases j with
  | zero => exact absurd h (Nat.not_lt_zero n)
  | succ m => exact dite_eq_right (by omega)

/-- The `(n + 1)`-th extended shifted coordinate vanishes. -/
@[grind =]
theorem rfmExtShiftedSol_succ_last {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ) :
    rfmExtShiftedSol T u t (n + 1) = 0 := rfmExtShiftedSol_of_gt T u t (Nat.lt_succ_self n)

/-- When `n ≠ 0`, the `n`-th extended shifted coordinate equals the last shifted site coordinate. -/
theorem rfmExtShiftedSol_last_of_neZero {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) :
    rfmExtShiftedSol T u t n =
      rfmShiftedPeriodicSol T u t ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
  have hpos : 0 < n := NeZero.pos n
  exact (congrArg (rfmExtShiftedSol T u t) (Nat.sub_add_cancel hpos).symm).trans
    (rfmExtShiftedSol_succ_of_lt T u t (Nat.sub_lt hpos one_pos))

/-- Adding extended equilibrium coordinates to `Papers.«arxiv-2210.10404».rfmExtShiftedSol` recovers
`Papers.«arxiv-2210.10404».rfmExtState`. -/
theorem rfmExtShiftedSol_add_rfmExtState_eq {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ) (j : ℕ) :
    rfmExtShiftedSol T u t j + rfmExtState (rfmEquilibrium (rfmRateAverage T u)) j =
      rfmExtState (rfmPeriodicSol T u t) j := by
  cases j with
  | zero => rw [rfmExtShiftedSol_zero, rfmExtState_zero, rfmExtState_zero, zero_add]
  | succ m =>
    by_cases h : m < n
    · rw [rfmExtShiftedSol_succ_of_lt T u t h, rfmExtState_succ_of_lt _ h,
        rfmExtState_succ_of_lt _ h, rfmShiftedPeriodicSol_apply]
      ring
    · have hgt : n < m + 1 := by omega
      rw [rfmExtShiftedSol_of_gt T u t hgt, rfmExtState_of_gt _ hgt,
        rfmExtState_of_gt _ hgt, zero_add]

/-- Every extended shifted coordinate equals the extended solution coordinate minus equilibrium. -/
theorem rfmExtShiftedSol_eq_sub {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (t : ℝ)
    (j : ℕ) :
    rfmExtShiftedSol T u t j =
      rfmExtState (rfmPeriodicSol T u t) j -
        rfmExtState (rfmEquilibrium (rfmRateAverage T u)) j :=
  eq_sub_of_add_eq (rfmExtShiftedSol_add_rfmExtState_eq T u t j)

/-- The shifted periodic RFM solution `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol T u` is
`T`-periodic. -/
theorem rfmShiftedPeriodicSol_periodic {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) : Periodic (rfmShiftedPeriodicSol T u) T := fun t ↦ by
  rw [rfmShiftedPeriodicSol_def, rfmShiftedPeriodicSol_def,
    rfmPeriodicSol_periodic hT hu_pos hu_cont hu_per t]

/-- The shifted periodic RFM solution `Papers.«arxiv-2210.10404».rfmShiftedPeriodicSol T u` is
continuous on `ℝ`. -/
theorem rfmShiftedPeriodicSol_continuous {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) : Continuous (rfmShiftedPeriodicSol T u) := by
  have heq : rfmShiftedPeriodicSol T u =
      fun t ↦ rfmPeriodicSol T u t - rfmEquilibrium (rfmRateAverage T u) :=
    funext fun t ↦ rfmShiftedPeriodicSol_def T u t
  rw [heq]
  exact (rfmPeriodicSol_continuous hT hu_pos hu_cont hu_per).sub continuous_const

/-- Each extended shifted coordinate `t ↦ Papers.«arxiv-2210.10404».rfmExtShiftedSol T u t j` is
`T`-periodic. -/
theorem rfmExtShiftedSol_periodic {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (j : ℕ) :
    Periodic (fun t ↦ rfmExtShiftedSol T u t j) T := fun t ↦ by
  cases j with
  | zero => simp only [rfmExtShiftedSol_zero]
  | succ m =>
    by_cases h : m < n
    · simp only [rfmExtShiftedSol_succ_of_lt _ _ _ h]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨m, h⟩)
        (rfmShiftedPeriodicSol_periodic hT hu_pos hu_cont hu_per t)
    · simp only [rfmExtShiftedSol_of_gt _ _ _ (by omega : n < m + 1)]

/-- Each extended shifted coordinate `t ↦ Papers.«arxiv-2210.10404».rfmExtShiftedSol T u t j` is
continuous on `ℝ`. -/
theorem rfmExtShiftedSol_continuous {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (j : ℕ) :
    Continuous (fun t ↦ rfmExtShiftedSol T u t j) := by
  cases j with
  | zero => simp only [rfmExtShiftedSol_zero]; exact continuous_const
  | succ m =>
    by_cases h : m < n
    · simp only [rfmExtShiftedSol_succ_of_lt _ _ _ h]
      exact (EuclideanSpace.proj (⟨m, h⟩ : Fin n)).continuous.comp
        (rfmShiftedPeriodicSol_continuous hT hu_pos hu_cont hu_per)
    · simp only [rfmExtShiftedSol_of_gt _ _ _ (by omega : n < m + 1)]; exact continuous_const

private lemma continuous_rfmExtState_sol {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (j : ℕ) :
    Continuous (fun t ↦ rfmExtState (rfmPeriodicSol T u t) j) := by
  have heq : (fun t ↦ rfmExtState (rfmPeriodicSol T u t) j) = fun t ↦
      rfmExtShiftedSol T u t j + rfmExtState (rfmEquilibrium (rfmRateAverage T u)) j :=
    funext fun t ↦ (rfmExtShiftedSol_add_rfmExtState_eq T u t j).symm
  rw [heq]
  exact (rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per j).add continuous_const

/-- **Shifted RFM differential equation** along the periodic solution
`Papers.«arxiv-2210.10404».rfmPeriodicSol T u`: $\dot{z}_{k+1} = u_k(z_k + e_k)(1 - z_{k+1} -
e_{k+1}) - u_{k+1}(z_{k+1} + e_{k+1})(1 - z_{k+2} - e_{k+2})$. -/
theorem rfmShiftedPeriodicSol_hasDerivAt {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s ↦ rfmShiftedPeriodicSol T u s k)
      (u k.castSucc t *
          (rfmExtShiftedSol T u t k.val +
            rfmExtState (rfmEquilibrium (rfmRateAverage T u)) k.val) *
          (1 - rfmExtShiftedSol T u t (k.val + 1) -
            rfmExtState (rfmEquilibrium (rfmRateAverage T u)) (k.val + 1)) -
        u k.succ t *
          (rfmExtShiftedSol T u t (k.val + 1) +
            rfmExtState (rfmEquilibrium (rfmRateAverage T u)) (k.val + 1)) *
          (1 - rfmExtShiftedSol T u t (k.val + 2) -
            rfmExtState (rfmEquilibrium (rfmRateAverage T u)) (k.val + 2))) t := by
  have hsub := (hasDerivAt_coord (rfmPeriodicSol_hasDerivAt hT hu_pos hu_cont hu_per t) k).sub_const
    (rfmEquilibrium (rfmRateAverage T u) k)
  refine hsub.congr_deriv ?_
  rw [rfmField_apply, rfmFlowTerm_def, rfmFlowTerm_def, Fin.val_castSucc, Fin.val_succ,
    ← rfmExtShiftedSol_add_rfmExtState_eq T u t k.val,
    ← rfmExtShiftedSol_add_rfmExtState_eq T u t (k.val + 1),
    ← rfmExtShiftedSol_add_rfmExtState_eq T u t (k.val + 1 + 1)]
  ring

/-- The period average of the `k`-th shifted coordinate equals $\bar{\gamma}_k - e_k$. -/
theorem periodAverage_rfmShiftedPeriodicSol {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) :
    Dynamics.periodAverage T (fun t ↦ rfmShiftedPeriodicSol T u t k) =
      Dynamics.periodAverage T (fun t ↦ rfmPeriodicSol T u t k) -
        rfmEquilibrium (rfmRateAverage T u) k := by
  have hf_cont : Continuous (fun t ↦ rfmPeriodicSol T u t k) :=
    (EuclideanSpace.proj k).continuous.comp (rfmPeriodicSol_continuous hT hu_pos hu_cont hu_per)
  have heq : (fun t ↦ rfmShiftedPeriodicSol T u t k) =
      fun t ↦ rfmPeriodicSol T u t k - rfmEquilibrium (rfmRateAverage T u) k :=
    funext fun t ↦ rfmShiftedPeriodicSol_apply T u t k
  rw [heq, Dynamics.periodAverage_sub (hf_cont.intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable 0 T), Dynamics.periodAverage_const hT.ne']

end ShiftedVariables

/-! ## Second- and Third-Order Moments -/

section Moments

/-- The second-order moment $\eta_{i,j} = T^{-1} \int_0^T u_i(t) z_j(t)\,dt$. -/
noncomputable def rfmMoment2 {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (j : ℕ) : ℝ :=
  Dynamics.periodAverage T (fun t ↦ u i t * rfmExtShiftedSol T u t j)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmMoment2`. -/
theorem rfmMoment2_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (j : ℕ) :
    rfmMoment2 T u i j = Dynamics.periodAverage T (fun t ↦ u i t * rfmExtShiftedSol T u t j) := rfl

/-- The second-order moment $\eta_{i,0}$ vanishes identically. -/
@[simp, grind =]
theorem rfmMoment2_zero_right {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) : rfmMoment2 T u i 0 = 0 := by
  simp only [rfmMoment2_def, rfmExtShiftedSol_zero, mul_zero, Dynamics.periodAverage_zero]

/-- For `n < j`, the second-order moment $\eta_{i,j}$ vanishes identically. -/
@[simp, grind =]
theorem rfmMoment2_of_gt {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) {j : ℕ} (hj : n < j) : rfmMoment2 T u i j = 0 := by
  simp only [rfmMoment2_def, rfmExtShiftedSol_of_gt T u _ hj, mul_zero, Dynamics.periodAverage_zero]

/-- The second-order moment $\eta_{i,n+1}$ vanishes identically. -/
@[grind =]
theorem rfmMoment2_succ_last {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) : rfmMoment2 T u i (n + 1) = 0 :=
  rfmMoment2_of_gt T u i (Nat.lt_succ_self n)

/-- The third-order moment $\eta_{i,j,k} = T^{-1} \int_0^T u_i(t) z_j(t) z_k(t)\,dt$. -/
noncomputable def rfmMoment3 {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (j k : ℕ) : ℝ :=
  Dynamics.periodAverage T (fun t ↦ u i t * rfmExtShiftedSol T u t j * rfmExtShiftedSol T u t k)

/-- Defining equality for `Papers.«arxiv-2210.10404».rfmMoment3`. -/
theorem rfmMoment3_def {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (j k : ℕ) :
    rfmMoment3 T u i j k =
      Dynamics.periodAverage T
        (fun t ↦ u i t * rfmExtShiftedSol T u t j * rfmExtShiftedSol T u t k) := rfl

/-- The third-order moment $\eta_{i,0,k}$ vanishes identically. -/
@[simp, grind =]
theorem rfmMoment3_zero_mid {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (k : ℕ) : rfmMoment3 T u i 0 k = 0 := by
  simp only [rfmMoment3_def, rfmExtShiftedSol_zero, mul_zero, zero_mul, Dynamics.periodAverage_zero]

/-- The third-order moment $\eta_{i,j,0}$ vanishes identically. -/
@[simp, grind =]
theorem rfmMoment3_zero_right {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (j : ℕ) : rfmMoment3 T u i j 0 = 0 := by
  simp only [rfmMoment3_def, rfmExtShiftedSol_zero, mul_zero, Dynamics.periodAverage_zero]

/-- For `n < j`, the third-order moment $\eta_{i,j,k}$ vanishes identically. -/
@[simp, grind =]
theorem rfmMoment3_of_gt_mid {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) {j : ℕ} (hj : n < j) (k : ℕ) : rfmMoment3 T u i j k = 0 := by
  simp only [rfmMoment3_def, rfmExtShiftedSol_of_gt T u _ hj, mul_zero, zero_mul,
    Dynamics.periodAverage_zero]

/-- For `n < k`, the third-order moment $\eta_{i,j,k}$ vanishes identically. -/
@[simp, grind =]
theorem rfmMoment3_of_gt_right {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (j : ℕ) {k : ℕ} (hk : n < k) : rfmMoment3 T u i j k = 0 := by
  simp only [rfmMoment3_def, rfmExtShiftedSol_of_gt T u _ hk, mul_zero, Dynamics.periodAverage_zero]

/-- The third-order moment $\eta_{i,n+1,k}$ vanishes identically. -/
@[grind =]
theorem rfmMoment3_succ_last_mid {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (k : ℕ) : rfmMoment3 T u i (n + 1) k = 0 :=
  rfmMoment3_of_gt_mid T u i (Nat.lt_succ_self n) k

/-- The third-order moment $\eta_{i,j,n+1}$ vanishes identically. -/
@[grind =]
theorem rfmMoment3_succ_last_right {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (j : ℕ) : rfmMoment3 T u i j (n + 1) = 0 :=
  rfmMoment3_of_gt_right T u i j (Nat.lt_succ_self n)

/-- Symmetry of `Papers.«arxiv-2210.10404».rfmMoment3` in its two shifted-coordinate indices:
$\eta_{i,j,k} = \eta_{i,k,j}$. -/
theorem rfmMoment3_comm {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) (i : Fin (n + 1))
    (j k : ℕ) : rfmMoment3 T u i j k = rfmMoment3 T u i k j := by
  simp only [rfmMoment3_def, mul_right_comm]

private lemma periodic_reduce_mem_Ico {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ s ∈ Ico (0 : ℝ) T, ∃ k : ℤ, t = s + (k : ℝ) * T := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨t - (k : ℝ) * T, ⟨?_, ?_⟩, k, by ring⟩
  · linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  · linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]

/-- Proportionality of two `T`-periodic transition rates (`0 < T`) on `[0, T)` extends to all `t :
ℝ`. -/
theorem rfmRate_eq_mul_of_eqOn_Ico {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T α : ℝ} (hT : 0 < T)
    (hu_per : ∀ i, Periodic (u i) T) {i₁ i₂ : Fin (n + 1)}
    (hprop : ∀ t ∈ Ico 0 T, u i₁ t = α * u i₂ t) (t : ℝ) : u i₁ t = α * u i₂ t := by
  obtain ⟨s, hs, k, rfl⟩ := periodic_reduce_mem_Ico hT t
  rw [(hu_per i₁).int_mul k s, (hu_per i₂).int_mul k s]; exact hprop s hs

/-- Proportionality of two `T`-periodic transition rates (`0 < T`) on `[0, T)` implies
proportionality of their period averages. -/
theorem rfmRateAverage_eq_mul_of_eqOn_Ico {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T α : ℝ}
    (hT : 0 < T) (hu_per : ∀ i, Periodic (u i) T) {i₁ i₂ : Fin (n + 1)}
    (hprop : ∀ t ∈ Ico 0 T, u i₁ t = α * u i₂ t) :
    rfmRateAverage T u i₁ = α * rfmRateAverage T u i₂ := by
  have hfun : u i₁ = fun t ↦ α * u i₂ t :=
    funext fun t ↦ rfmRate_eq_mul_of_eqOn_Ico hT hu_per hprop t
  rw [rfmRateAverage_def, rfmRateAverage_def, hfun, Dynamics.periodAverage_smul]

/-- Global proportionality of transition rates implies proportionality of second-order moments. -/
theorem rfmMoment2_eq_mul {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T α : ℝ}
    {i₁ i₂ : Fin (n + 1)} (hprop : ∀ t, u i₁ t = α * u i₂ t) (j : ℕ) :
    rfmMoment2 T u i₁ j = α * rfmMoment2 T u i₂ j := by
  have hfun : (fun t ↦ u i₁ t * rfmExtShiftedSol T u t j) =
      fun t ↦ α * (u i₂ t * rfmExtShiftedSol T u t j) := funext fun t ↦ by rw [hprop t, mul_assoc]
  rw [rfmMoment2_def, rfmMoment2_def, hfun, Dynamics.periodAverage_smul]

/-- Proportionality of two `T`-periodic transition rates on `[0, T)` (`0 < T`) implies $\eta_{i_1,
j} = \alpha \eta_{i_2, j}$. -/
theorem rfmMoment2_eq_mul_of_eqOn_Ico {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T α : ℝ}
    (hT : 0 < T) (hu_per : ∀ i, Periodic (u i) T) {i₁ i₂ : Fin (n + 1)}
    (hprop : ∀ t ∈ Ico 0 T, u i₁ t = α * u i₂ t) (j : ℕ) :
    rfmMoment2 T u i₁ j = α * rfmMoment2 T u i₂ j :=
  rfmMoment2_eq_mul (rfmRate_eq_mul_of_eqOn_Ico hT hu_per hprop) j

/-- A `T`-periodic transition rate (`0 < T`) constant on `[0, T)` is globally constant. -/
theorem rfmRate_eq_const_of_eqOn_Ico {n : ℕ} {u : Fin (n + 1) → ℝ → ℝ} {T c : ℝ} (hT : 0 < T)
    (hu_per : ∀ i, Periodic (u i) T) {i : Fin (n + 1)} (hconst : ∀ t ∈ Ico 0 T, u i t = c)
    (t : ℝ) : u i t = c := by
  obtain ⟨s, hs, k, rfl⟩ := periodic_reduce_mem_Ico hT t
  rw [(hu_per i).int_mul k s]; exact hconst s hs

/-- Factoring a globally constant transition rate out of a second-order moment. -/
theorem rfmMoment2_const {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T c : ℝ}
    {i : Fin (n + 1)} (hconst : ∀ t, u i t = c) (j : ℕ) :
    rfmMoment2 T u i j = c * Dynamics.periodAverage T (fun t ↦ rfmExtShiftedSol T u t j) := by
  have hfun : (fun t ↦ u i t * rfmExtShiftedSol T u t j) =
      fun t ↦ c * rfmExtShiftedSol T u t j := funext fun t ↦ by rw [hconst t]
  rw [rfmMoment2_def, hfun, Dynamics.periodAverage_smul]

/-- Factoring a `T`-periodic rate constant on `[0, T)` (`0 < T`) out of a second-order moment. -/
theorem rfmMoment2_const_of_eqOn_Ico {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (hu_per : ∀ i, Periodic (u i) T) {i : Fin (n + 1)}
    (hconst : ∀ t ∈ Ico 0 T, u i t = c) (j : ℕ) :
    rfmMoment2 T u i j = c * Dynamics.periodAverage T (fun t ↦ rfmExtShiftedSol T u t j) :=
  rfmMoment2_const (rfmRate_eq_const_of_eqOn_Ico hT hu_per hconst) j

end Moments

/-! ## Moment Conservation, Third-Order Reduction, and Lower Bounds -/

section MomentIdentitiesAndBounds

private lemma periodAverage_eq_zero_of_hasDerivAt_periodic {T : ℝ} {f f' : ℝ → ℝ}
    (hf_per : Periodic f T) (hf'_cont : Continuous f') (hf_deriv : ∀ t, HasDerivAt f (f' t) t) :
    Dynamics.periodAverage T f' = 0 := by
  rw [Dynamics.periodAverage_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf_deriv t)
      (hf'_cont.intervalIntegrable 0 T)]
  have hper : f T = f 0 := by simpa only [zero_add] using hf_per 0
  rw [hper, sub_self, mul_zero]

private lemma periodAverage_rfmShifted_flowTerm {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (i : Fin (n + 1)) :
    Dynamics.periodAverage T (fun t ↦
      u i t * (rfmExtShiftedSol T u t i.val +
          rfmExtState (rfmEquilibrium (rfmRateAverage T u)) i.val) *
        (1 - rfmExtShiftedSol T u t (i.val + 1) -
          rfmExtState (rfmEquilibrium (rfmRateAverage T u)) (i.val + 1))) =
      rfmFlowTerm (rfmRateAverage T u) (rfmEquilibrium (rfmRateAverage T u)) i -
        (rfmMoment3 T u i i.val (i.val + 1) -
          rfmMoment2 T u i i.val *
            (1 - rfmExtState (rfmEquilibrium (rfmRateAverage T u)) (i.val + 1)) +
          rfmMoment2 T u i (i.val + 1) *
            rfmExtState (rfmEquilibrium (rfmRateAverage T u)) i.val) := by
  let e := rfmEquilibrium (rfmRateAverage T u)
  let z := fun t j ↦ rfmExtShiftedSol T u t j
  have hz_cont := rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per
  let c0 := rfmExtState e i.val * (1 - rfmExtState e (i.val + 1))
  let c1 := 1 - rfmExtState e (i.val + 1)
  let c2 := rfmExtState e i.val
  have hfun : (fun t ↦ u i t * (z t i.val + rfmExtState e i.val) *
        (1 - z t (i.val + 1) - rfmExtState e (i.val + 1))) =
      fun t ↦ c0 * u i t - ((u i t * z t i.val * z t (i.val + 1) - c1 * (u i t * z t i.val)) +
        c2 * (u i t * z t (i.val + 1))) := funext fun t ↦ by dsimp only [c0, c1, c2]; ring
  have hc0 : Continuous (fun t ↦ c0 * u i t) := continuous_const.mul (hu_cont i)
  have hc1 : Continuous (fun t ↦ u i t * z t i.val * z t (i.val + 1)) :=
    ((hu_cont i).mul (hz_cont i.val)).mul (hz_cont (i.val + 1))
  have hc2 : Continuous (fun t ↦ c1 * (u i t * z t i.val)) :=
    continuous_const.mul ((hu_cont i).mul (hz_cont i.val))
  have hc3 : Continuous (fun t ↦ c2 * (u i t * z t (i.val + 1))) :=
    continuous_const.mul ((hu_cont i).mul (hz_cont (i.val + 1)))
  have hc12 : Continuous (fun t ↦ u i t * z t i.val * z t (i.val + 1) - c1 * (u i t * z t i.val)) :=
    hc1.sub hc2
  have hc123 : Continuous (fun t ↦ (u i t * z t i.val * z t (i.val + 1) -
      c1 * (u i t * z t i.val)) + c2 * (u i t * z t (i.val + 1))) := hc12.add hc3
  rw [hfun, Dynamics.periodAverage_sub (hc0.intervalIntegrable 0 T) (hc123.intervalIntegrable 0 T),
    Dynamics.periodAverage_add (hc12.intervalIntegrable 0 T) (hc3.intervalIntegrable 0 T),
    Dynamics.periodAverage_sub (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
    Dynamics.periodAverage_smul, Dynamics.periodAverage_smul, Dynamics.periodAverage_smul,
    ← rfmRateAverage_def, ← rfmMoment3_def, ← rfmMoment2_def, ← rfmMoment2_def, rfmFlowTerm_def]
  dsimp only [c0, c1, c2]; ring

private lemma rfmMoment_combo_step {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) :
    let e := rfmEquilibrium (rfmRateAverage T u)
    rfmMoment3 T u k.succ k.succ.val (k.succ.val + 1) -
        rfmMoment2 T u k.succ k.succ.val * (1 - rfmExtState e (k.succ.val + 1)) +
        rfmMoment2 T u k.succ (k.succ.val + 1) * rfmExtState e k.succ.val =
      rfmMoment3 T u k.castSucc k.castSucc.val (k.castSucc.val + 1) -
        rfmMoment2 T u k.castSucc k.castSucc.val * (1 - rfmExtState e (k.castSucc.val + 1)) +
        rfmMoment2 T u k.castSucc (k.castSucc.val + 1) * rfmExtState e k.castSucc.val := by
  intro e
  let z := fun t j ↦ rfmExtShiftedSol T u t j
  have hz_cont := rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per
  have hf_per : Periodic (fun t ↦ rfmShiftedPeriodicSol T u t k) T := fun t ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k)
      (rfmShiftedPeriodicSol_periodic hT hu_pos hu_cont hu_per t)
  let f1 : ℝ → ℝ := fun t ↦ u k.castSucc t * (z t k.val + rfmExtState e k.val) *
    (1 - z t (k.val + 1) - rfmExtState e (k.val + 1))
  let f2 : ℝ → ℝ := fun t ↦ u k.succ t * (z t (k.val + 1) + rfmExtState e (k.val + 1)) *
    (1 - z t (k.val + 2) - rfmExtState e (k.val + 2))
  have hf1_cont : Continuous f1 :=
    ((hu_cont k.castSucc).mul ((hz_cont k.val).add continuous_const)).mul
      ((continuous_const.sub (hz_cont (k.val + 1))).sub continuous_const)
  have hf2_cont : Continuous f2 :=
    ((hu_cont k.succ).mul ((hz_cont (k.val + 1)).add continuous_const)).mul
      ((continuous_const.sub (hz_cont (k.val + 2))).sub continuous_const)
  have havg0 : Dynamics.periodAverage T (fun t ↦ f1 t - f2 t) = 0 :=
    periodAverage_eq_zero_of_hasDerivAt_periodic hf_per (hf1_cont.sub hf2_cont)
      (rfmShiftedPeriodicSol_hasDerivAt hT hu_pos hu_cont hu_per k)
  rw [Dynamics.periodAverage_sub (hf1_cont.intervalIntegrable 0 T)
    (hf2_cont.intervalIntegrable 0 T)] at havg0
  have h1 := periodAverage_rfmShifted_flowTerm hT hu_pos hu_cont hu_per k.castSucc
  have h2 := periodAverage_rfmShifted_flowTerm hT hu_pos hu_cont hu_per k.succ
  have heq_flow :=
    rfmEquilibrium_flowTerm_eq (rfmRateAverage_pos hT hu_pos hu_cont) k.castSucc k.succ
  change Dynamics.periodAverage T f1 = _ at h1
  change Dynamics.periodAverage T f2 = _ at h2
  rw [Fin.val_castSucc] at h1; rw [Fin.val_succ] at h2; rw [Fin.val_castSucc, Fin.val_succ]
  linarith

private lemma rfmMoment_combo_eq {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (i : Fin (n + 1)) :
    let e := rfmEquilibrium (rfmRateAverage T u)
    rfmMoment3 T u i i.val (i.val + 1) -
        rfmMoment2 T u i i.val * (1 - rfmExtState e (i.val + 1)) +
        rfmMoment2 T u i (i.val + 1) * rfmExtState e i.val = rfmMoment2 T u 0 1 := by
  intro e
  have hind : ∀ (m : ℕ) (hm : m < n + 1),
      rfmMoment3 T u ⟨m, hm⟩ m (m + 1) -
          rfmMoment2 T u ⟨m, hm⟩ m * (1 - rfmExtState e (m + 1)) +
          rfmMoment2 T u ⟨m, hm⟩ (m + 1) * rfmExtState e m = rfmMoment2 T u 0 1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, rfmMoment3_zero_mid, rfmMoment2_zero_right, rfmExtState_zero]; ring
    | succ m ih =>
      intro hm
      have hstep := rfmMoment_combo_step hT hu_pos hu_cont hu_per ⟨m, by omega⟩
      dsimp only at hstep
      exact hstep.trans (ih (by omega))
  exact hind i.val i.isLt

/-- **Compartmental moment conservation**: $\eta_{0,1} = -\eta_{n,n}$. -/
theorem rfmMoment2_zero_one_eq_neg_last {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    rfmMoment2 T u 0 1 = -rfmMoment2 T u (Fin.last n) n := by
  have h := rfmMoment_combo_eq hT hu_pos hu_cont hu_per (Fin.last n)
  dsimp only at h
  rw [Fin.val_last, rfmMoment3_succ_last_right, rfmMoment2_succ_last, rfmExtState_succ_last] at h
  linarith

/-- **Periodic production rate via the exit moment**: $R_P = \eta_{n,n} + R_C$. -/
theorem rfmPeriodicProductionRate_eq_add_rfmMoment2_last {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T) :
    rfmPeriodicProductionRate T u =
      rfmMoment2 T u (Fin.last n) n + rfmConstantProductionRate (rfmRateAverage T u) := by
  let e := rfmEquilibrium (rfmRateAverage T u)
  let kL : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  have hfun : (fun t ↦ u (Fin.last n) t * rfmPeriodicSol T u t kL) =
      fun t ↦ u (Fin.last n) t * rfmExtShiftedSol T u t n + e kL * u (Fin.last n) t :=
    funext fun t ↦ by rw [rfmExtShiftedSol_last_of_neZero, rfmShiftedPeriodicSol_apply]; ring
  have hc1 : Continuous (fun t ↦ u (Fin.last n) t * rfmExtShiftedSol T u t n) :=
    (hu_cont (Fin.last n)).mul (rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per n)
  have hc2 : Continuous (fun t ↦ e kL * u (Fin.last n) t) :=
    continuous_const.mul (hu_cont (Fin.last n))
  rw [rfmPeriodicProductionRate_def, hfun,
    Dynamics.periodAverage_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
    Dynamics.periodAverage_smul, ← rfmMoment2_def, ← rfmRateAverage_def,
    rfmConstantProductionRate_def]
  ring

/-- **Periodic production rate via the initiation moment**: $R_P = -\eta_{0,1} + R_C$. -/
theorem rfmPeriodicProductionRate_eq_sub_rfmMoment2 {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    rfmPeriodicProductionRate T u =
      -rfmMoment2 T u 0 1 + rfmConstantProductionRate (rfmRateAverage T u) := by
  rw [rfmPeriodicProductionRate_eq_add_rfmMoment2_last hT hu_pos hu_cont hu_per,
    rfmMoment2_zero_one_eq_neg_last hT hu_pos hu_cont hu_per, neg_neg]

/-- If $\eta_{0,1} \ge 0$, then the RFM admits no Gain of Entrainment ($R_P \le R_C$). -/
theorem not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (h01 : 0 ≤ rfmMoment2 T u 0 1) : ¬ HasRFMGainOfEntrainment T u := by
  rw [not_hasRFMGainOfEntrainment_iff,
    rfmPeriodicProductionRate_eq_sub_rfmMoment2 hT hu_pos hu_cont hu_per]
  linarith

/-- Equivalence characterizing absence of Gain of Entrainment via $\eta_{0,1} \ge 0$. -/
theorem not_hasRFMGainOfEntrainment_iff_rfmMoment2_nonneg {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T) :
    0 ≤ rfmMoment2 T u 0 1 ↔ ¬ HasRFMGainOfEntrainment T u := by
  rw [not_hasRFMGainOfEntrainment_iff,
    rfmPeriodicProductionRate_eq_sub_rfmMoment2 hT hu_pos hu_cont hu_per]
  constructor <;> intro h <;> linarith

/-- If $\eta_{0,1} > 0$, then $R_P < R_C$. -/
theorem rfmPeriodicProductionRate_lt_of_rfmMoment2_pos {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (h01 : 0 < rfmMoment2 T u 0 1) :
    rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) := by
  rw [rfmPeriodicProductionRate_eq_sub_rfmMoment2 hT hu_pos hu_cont hu_per]; linarith

/-- Equivalence characterizing $R_P < R_C$ via $\eta_{0,1} > 0$. -/
theorem rfmPeriodicProductionRate_lt_iff_rfmMoment2_pos {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T) :
    0 < rfmMoment2 T u 0 1 ↔
      rfmPeriodicProductionRate T u < rfmConstantProductionRate (rfmRateAverage T u) := by
  rw [rfmPeriodicProductionRate_eq_sub_rfmMoment2 hT hu_pos hu_cont hu_per]
  constructor <;> intro h <;> linarith

/-- There exists $\tau \in [0, T)$ where $u_0(\tau) z_1(\tau) = - u_n(\tau) z_n(\tau)$. -/
theorem exists_mem_Ico_u_zero_shifted_eq_neg_u_last_shifted {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T) :
    ∃ τ ∈ Ico 0 T,
      u 0 τ * rfmExtShiftedSol T u τ 1 = -(u (Fin.last n) τ * rfmExtShiftedSol T u τ n) := by
  let g : ℝ → ℝ := fun t ↦
    u 0 t * rfmExtShiftedSol T u t 1 + u (Fin.last n) t * rfmExtShiftedSol T u t n
  have hg1_cont : Continuous (fun t ↦ u 0 t * rfmExtShiftedSol T u t 1) :=
    (hu_cont 0).mul (rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per 1)
  have hg2_cont : Continuous (fun t ↦ u (Fin.last n) t * rfmExtShiftedSol T u t n) :=
    (hu_cont (Fin.last n)).mul (rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per n)
  have hg_cont : Continuous g := hg1_cont.add hg2_cont
  have hg_per : Periodic g T := fun t ↦ by
    have hper1 := rfmExtShiftedSol_periodic hT hu_pos hu_cont hu_per 1 t
    have hpern := rfmExtShiftedSol_periodic hT hu_pos hu_cont hu_per n t
    dsimp only at hper1 hpern; dsimp only [g]
    rw [hu_per 0 t, hu_per (Fin.last n) t, hper1, hpern]
  have hg_avg : Dynamics.periodAverage T g = 0 := by
    change Dynamics.periodAverage T (fun t ↦
      u 0 t * rfmExtShiftedSol T u t 1 + u (Fin.last n) t * rfmExtShiftedSol T u t n) = 0
    rw [Dynamics.periodAverage_add (hg1_cont.intervalIntegrable 0 T)
      (hg2_cont.intervalIntegrable 0 T), ← rfmMoment2_def, ← rfmMoment2_def,
      rfmMoment2_zero_one_eq_neg_last hT hu_pos hu_cont hu_per, neg_add_cancel]
  by_contra hno
  have hno' : ∀ t ∈ Ico 0 T, g t ≠ 0 := fun t ht heq ↦ hno ⟨t, ht, eq_neg_of_add_eq_zero_left heq⟩
  have hne_Icc : ∀ t ∈ Icc 0 T, g t ≠ 0 := fun t ht ↦ by
    rcases ht.2.eq_or_lt with hEq | hlt
    · have h0 : g T = g 0 := by simpa only [zero_add] using hg_per 0
      rw [hEq, h0]; exact hno' 0 ⟨le_rfl, hT⟩
    · exact hno' t ⟨ht.1, hlt⟩
  have hsign : ∀ (s : ℝ → ℝ), Continuous s → Periodic s T → Dynamics.periodAverage T s = 0 →
      (∀ t ∈ Icc 0 T, s t ≠ 0) → 0 < s 0 → False := fun s hs_c hs_p hs_a hs_ne hs0 ↦ by
    have hs_pos_Ico : ∀ t ∈ Ico 0 T, 0 < s t := fun t ht ↦ by
      by_contra hle; push Not at hle
      obtain ⟨c, hc_mem, hsc⟩ := intermediate_value_Icc' ht.1 hs_c.continuousOn ⟨hle, hs0.le⟩
      exact hs_ne c ⟨hc_mem.1, hc_mem.2.trans ht.2.le⟩ hsc
    have hs_pos : ∀ t, 0 < s t := fun t ↦ by
      obtain ⟨r, hr, m, rfl⟩ := periodic_reduce_mem_Ico hT t
      rw [hs_p.int_mul m r]; exact hs_pos_Ico r hr
    linarith [periodAverage_pos_of_pos hT hs_c hs_pos]
  rcases lt_or_gt_of_ne (hno' 0 ⟨le_rfl, hT⟩) with hg0_lt | hg0_gt
  · have hneg_avg : Dynamics.periodAverage T (fun t ↦ -g t) = -Dynamics.periodAverage T g := by
      simpa only [neg_one_mul] using Dynamics.periodAverage_smul T (-1) g
    exact hsign (fun t ↦ -g t) hg_cont.neg (fun t ↦ congrArg Neg.neg (hg_per t)) (by linarith)
      (fun t ht ↦ neg_ne_zero.mpr (hne_Icc t ht)) (neg_pos.mpr hg0_lt)
  · exact hsign g hg_cont hg_per hg_avg hne_Icc hg0_gt

/-- **Third-order moment reduction formula**: for every $i \in \{0, \dots, n\}$, $\eta_{i,i,i+1} =
\eta_{0,1} + \eta_{i,i}(1 - e_{i+1}) - \eta_{i,i+1} e_i$. -/
theorem rfmMoment3_eq {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (i : Fin (n + 1)) :
    rfmMoment3 T u i i.val (i.val + 1) =
      rfmMoment2 T u 0 1 +
        rfmMoment2 T u i i.val *
          (1 - rfmExtState (rfmEquilibrium (rfmRateAverage T u)) (i.val + 1)) -
        rfmMoment2 T u i (i.val + 1) *
          rfmExtState (rfmEquilibrium (rfmRateAverage T u)) i.val := by
  have h := rfmMoment_combo_eq hT hu_pos hu_cont hu_per i; dsimp only at h; linarith

/-- **Quadratic dissipation identity** at site `k : Fin n` expressing the gap between $\eta_{0,1}$
and $\eta_{k+1,k+2} e_{k+1}^2 - \eta_{k,k}(1 - e_{k+1})^2$ as a weighted square average of
$z_{k+1}^2$. -/
theorem rfmMoment2_zero_one_sub_eq_quad {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) :
    rfmMoment2 T u 0 1 -
        (rfmMoment2 T u k.succ (k.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 -
          rfmMoment2 T u k.castSucc k.val * (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2) =
      Dynamics.periodAverage T (fun t ↦
        (u k.castSucc t * rfmExtState (rfmPeriodicSol T u t) k.val +
          u k.succ t * (1 - rfmExtState (rfmPeriodicSol T u t) (k.val + 2))) *
          (rfmShiftedPeriodicSol T u t k) ^ 2) := by
  let e := rfmEquilibrium (rfmRateAverage T u)
  let z := fun t j ↦ rfmExtShiftedSol T u t j
  have hz_cont := rfmExtShiftedSol_continuous hT hu_pos hu_cont hu_per
  have hx_cont := continuous_rfmExtState_sol hT hu_pos hu_cont hu_per
  have hzk_cont : Continuous (fun t ↦ rfmShiftedPeriodicSol T u t k) :=
    (EuclideanSpace.proj k).continuous.comp
      (rfmShiftedPeriodicSol_continuous hT hu_pos hu_cont hu_per)
  have hzk_per : Periodic (fun t ↦ (rfmShiftedPeriodicSol T u t k) ^ 2) T := fun t ↦ by
    have hper := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k)
      (rfmShiftedPeriodicSol_periodic hT hu_pos hu_cont hu_per t)
    dsimp only; rw [hper]
  let zdot : ℝ → ℝ := fun t ↦
    u k.castSucc t * (z t k.val + rfmExtState e k.val) *
        (1 - z t (k.val + 1) - rfmExtState e (k.val + 1)) -
      u k.succ t * (z t (k.val + 1) + rfmExtState e (k.val + 1)) *
        (1 - z t (k.val + 2) - rfmExtState e (k.val + 2))
  have hzdot_cont : Continuous zdot :=
    (((hu_cont k.castSucc).mul ((hz_cont k.val).add continuous_const)).mul
        ((continuous_const.sub (hz_cont (k.val + 1))).sub continuous_const)).sub
      (((hu_cont k.succ).mul ((hz_cont (k.val + 1)).add continuous_const)).mul
        ((continuous_const.sub (hz_cont (k.val + 2))).sub continuous_const))
  have hsq_deriv : ∀ t, HasDerivAt (fun s ↦ (rfmShiftedPeriodicSol T u s k) ^ 2)
      (2 * (rfmShiftedPeriodicSol T u t k * zdot t)) t := fun t ↦ by
    have h1 := (hasDerivAt_pow 2 (rfmShiftedPeriodicSol T u t k)).comp t
      (rfmShiftedPeriodicSol_hasDerivAt hT hu_pos hu_cont hu_per k t)
    exact h1.congr_deriv (by dsimp only [zdot, z]; ring)
  have hz_zdot_cont : Continuous (fun t ↦ rfmShiftedPeriodicSol T u t k * zdot t) :=
    hzk_cont.mul hzdot_cont
  have h2_cont : Continuous (fun t ↦ 2 * (rfmShiftedPeriodicSol T u t k * zdot t)) :=
    continuous_const.mul hz_zdot_cont
  have hzdot_avg :
      Dynamics.periodAverage T (fun t ↦ rfmShiftedPeriodicSol T u t k * zdot t) = 0 := by
    have h2 := periodAverage_eq_zero_of_hasDerivAt_periodic hzk_per h2_cont hsq_deriv
    rw [Dynamics.periodAverage_smul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  let q : ℝ → ℝ := fun t ↦
    (u k.castSucc t * rfmExtState (rfmPeriodicSol T u t) k.val +
      u k.succ t * (1 - rfmExtState (rfmPeriodicSol T u t) (k.val + 2))) *
      (rfmShiftedPeriodicSol T u t k) ^ 2
  have hq_cont : Continuous q :=
    (((hu_cont k.castSucc).mul (hx_cont k.val)).add
      ((hu_cont k.succ).mul (continuous_const.sub (hx_cont (k.val + 2))))).mul (hzk_cont.pow 2)
  let c1 := 1 - rfmExtState e (k.val + 1)
  let c2 := c1 * rfmExtState e k.val
  let c3 := rfmExtState e (k.val + 1)
  let c4 := c3 * (1 - rfmExtState e (k.val + 2))
  have hpoint : (fun t ↦ q t + rfmShiftedPeriodicSol T u t k * zdot t) =
      fun t ↦ c1 * (u k.castSucc t * z t k.val * z t (k.val + 1)) +
        c2 * (u k.castSucc t * z t (k.val + 1)) +
        c3 * (u k.succ t * z t (k.val + 1) * z t (k.val + 2)) -
        c4 * (u k.succ t * z t (k.val + 1)) := funext fun t ↦ by
    dsimp only [q, zdot, c1, c2, c3, c4]
    rw [← rfmExtShiftedSol_succ_fin T u t k, ← rfmExtShiftedSol_add_rfmExtState_eq T u t k.val,
      ← rfmExtShiftedSol_add_rfmExtState_eq T u t (k.val + 2)]
    ring
  have hcA : Continuous (fun t ↦ c1 * (u k.castSucc t * z t k.val * z t (k.val + 1))) :=
    continuous_const.mul (((hu_cont k.castSucc).mul (hz_cont k.val)).mul (hz_cont (k.val + 1)))
  have hcB : Continuous (fun t ↦ c2 * (u k.castSucc t * z t (k.val + 1))) :=
    continuous_const.mul ((hu_cont k.castSucc).mul (hz_cont (k.val + 1)))
  have hcC : Continuous (fun t ↦ c3 * (u k.succ t * z t (k.val + 1) * z t (k.val + 2))) :=
    continuous_const.mul (((hu_cont k.succ).mul (hz_cont (k.val + 1))).mul (hz_cont (k.val + 2)))
  have hcD : Continuous (fun t ↦ c4 * (u k.succ t * z t (k.val + 1))) :=
    continuous_const.mul ((hu_cont k.succ).mul (hz_cont (k.val + 1)))
  have hcAB : Continuous (fun t ↦ c1 * (u k.castSucc t * z t k.val * z t (k.val + 1)) +
      c2 * (u k.castSucc t * z t (k.val + 1))) := hcA.add hcB
  have hcABC : Continuous (fun t ↦ c1 * (u k.castSucc t * z t k.val * z t (k.val + 1)) +
      c2 * (u k.castSucc t * z t (k.val + 1)) +
      c3 * (u k.succ t * z t (k.val + 1) * z t (k.val + 2))) := hcAB.add hcC
  have hadd := Dynamics.periodAverage_add (hq_cont.intervalIntegrable 0 T)
    (hz_zdot_cont.intervalIntegrable 0 T)
  rw [hzdot_avg, add_zero] at hadd
  have havg_eq : Dynamics.periodAverage T q =
      c1 * rfmMoment3 T u k.castSucc k.val (k.val + 1) +
        c2 * rfmMoment2 T u k.castSucc (k.val + 1) +
        c3 * rfmMoment3 T u k.succ (k.val + 1) (k.val + 2) -
        c4 * rfmMoment2 T u k.succ (k.val + 1) := by
    rw [← hadd, hpoint,
      Dynamics.periodAverage_sub (hcABC.intervalIntegrable 0 T) (hcD.intervalIntegrable 0 T),
      Dynamics.periodAverage_add (hcAB.intervalIntegrable 0 T) (hcC.intervalIntegrable 0 T),
      Dynamics.periodAverage_add (hcA.intervalIntegrable 0 T) (hcB.intervalIntegrable 0 T),
      Dynamics.periodAverage_smul, Dynamics.periodAverage_smul,
      Dynamics.periodAverage_smul, Dynamics.periodAverage_smul,
      ← rfmMoment3_def, ← rfmMoment2_def, ← rfmMoment3_def, ← rfmMoment2_def]
  have hm_prev := rfmMoment3_eq hT hu_pos hu_cont hu_per k.castSucc
  have hm_next := rfmMoment3_eq hT hu_pos hu_cont hu_per k.succ
  rw [Fin.val_castSucc] at hm_prev; rw [Fin.val_succ] at hm_next
  rw [havg_eq, hm_prev, hm_next]; dsimp only [c1, c2, c3, c4]; rw [rfmExtState_succ_fin e k]; ring

private lemma eq_zero_of_periodic_nonneg_periodAverage_zero {T : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (hg_per : Periodic g T)
    (havg : Dynamics.periodAverage T g = 0) : ∀ t, g t = 0 := by
  intro t₀
  by_contra hne
  have hpos₀ : 0 < g t₀ := lt_of_le_of_ne (hg_nn t₀) (Ne.symm hne)
  let h : ℝ → ℝ := fun s ↦ g (s + t₀)
  have hh_cont : Continuous h := hg_cont.comp (continuous_id.add continuous_const)
  have hh0 : 0 < h 0 := by simpa only [h, zero_add] using hpos₀
  have hh_avg : Dynamics.periodAverage T h = 0 := (hg_per.periodAverage_add_right t₀).trans havg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt (h 0 / 2) (half_pos hh0)
  let b : ℝ := min (δ / 2) T
  have hb_pos : 0 < b := lt_min (half_pos hδ_pos) hT
  have hb_lt : b < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hlow : ∀ s ∈ Icc 0 b, h 0 / 2 ≤ h s := fun s hs ↦ by
    have hdiff := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 hb_lt)
    rw [Real.dist_eq, abs_lt] at hdiff; linarith
  have hc_int : IntervalIntegrable (fun _ ↦ h 0 / 2) volume 0 b :=
    continuous_const.intervalIntegrable 0 b
  have hint1 : b * (h 0 / 2) ≤ ∫ s in (0 : ℝ)..b, h s := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on hb_pos.le hc_int (hh_cont.intervalIntegrable 0 b) hlow
  have hint2 : 0 ≤ ∫ s in b..T, h s :=
    intervalIntegral.integral_nonneg (min_le_right _ _) fun s _ ↦ hg_nn (s + t₀)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..T, h s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable 0 b) (hh_cont.intervalIntegrable b T)]
    linarith [mul_pos hb_pos (half_pos hh0)]
  have havg_pos : 0 < Dynamics.periodAverage T h := by
    rw [Dynamics.periodAverage_def]; exact mul_pos (inv_pos.mpr hT) hint_pos
  linarith

private lemma rfmQuadWeight_pos {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (k : Fin n) (t : ℝ) :
    0 < u k.castSucc t * rfmExtState (rfmPeriodicSol T u t) k.val +
      u k.succ t * (1 - rfmExtState (rfmPeriodicSol T u t) (k.val + 2)) := by
  have hopen := rfmPeriodicSol_mem_openCube_of_periodic hT hu_pos hu_cont hu_per t
  exact add_pos
    (mul_pos (hu_pos k.castSucc t) (rfmExtState_pos_of_mem_openCube hopen (Nat.le_of_lt k.isLt)))
    (mul_pos (hu_pos k.succ t) (sub_pos.mpr (rfmExtState_lt_one_of_mem_openCube hopen (by omega))))

/-- **Quadratic dissipation lower bound on $\eta_{0,1}$**: for every site `k : Fin n`,
$\eta_{k+1,k+2} e_{k+1}^2 - \eta_{k,k}(1 - e_{k+1})^2 \le \eta_{0,1}$. -/
theorem rfmMoment2_zero_one_ge {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) :
    rfmMoment2 T u k.succ (k.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 -
        rfmMoment2 T u k.castSucc k.val * (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2 ≤
      rfmMoment2 T u 0 1 := by
  have hquad := rfmMoment2_zero_one_sub_eq_quad hT hu_pos hu_cont hu_per k
  have hnn : 0 ≤ Dynamics.periodAverage T (fun t ↦
      (u k.castSucc t * rfmExtState (rfmPeriodicSol T u t) k.val +
        u k.succ t * (1 - rfmExtState (rfmPeriodicSol T u t) (k.val + 2))) *
        (rfmShiftedPeriodicSol T u t k) ^ 2) :=
    Dynamics.periodAverage_nonneg hT.le fun t _ ↦
      mul_nonneg (rfmQuadWeight_pos hT hu_pos hu_cont hu_per k t).le (sq_nonneg _)
  linarith

/-- **Equality characterization for the quadratic dissipation lower bound**: equality holds at site
`k : Fin n` iff $z_{k+1}(t) \equiv 0$. -/
theorem rfmMoment2_zero_one_eq_iff {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) :
    rfmMoment2 T u 0 1 =
        rfmMoment2 T u k.succ (k.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 -
          rfmMoment2 T u k.castSucc k.val *
            (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2 ↔
      ∀ t, rfmShiftedPeriodicSol T u t k = 0 := by
  have hquad := rfmMoment2_zero_one_sub_eq_quad hT hu_pos hu_cont hu_per k
  let q : ℝ → ℝ := fun t ↦
    (u k.castSucc t * rfmExtState (rfmPeriodicSol T u t) k.val +
      u k.succ t * (1 - rfmExtState (rfmPeriodicSol T u t) (k.val + 2))) *
      (rfmShiftedPeriodicSol T u t k) ^ 2
  change rfmMoment2 T u 0 1 - _ = Dynamics.periodAverage T q at hquad
  constructor
  · intro heq
    have hx_cont := continuous_rfmExtState_sol hT hu_pos hu_cont hu_per
    have hzk_cont : Continuous (fun t ↦ rfmShiftedPeriodicSol T u t k) :=
      (EuclideanSpace.proj k).continuous.comp
        (rfmShiftedPeriodicSol_continuous hT hu_pos hu_cont hu_per)
    have hq_cont : Continuous q :=
      (((hu_cont k.castSucc).mul (hx_cont k.val)).add
        ((hu_cont k.succ).mul (continuous_const.sub (hx_cont (k.val + 2))))).mul (hzk_cont.pow 2)
    have hq_nn : ∀ t, 0 ≤ q t := fun t ↦
      mul_nonneg (rfmQuadWeight_pos hT hu_pos hu_cont hu_per k t).le (sq_nonneg _)
    have hq_per : Periodic q T := fun t ↦ by
      have hsol_per := rfmPeriodicSol_periodic hT hu_pos hu_cont hu_per t
      have hzk_per := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k)
        (rfmShiftedPeriodicSol_periodic hT hu_pos hu_cont hu_per t)
      dsimp only [q]; simp only [hu_per k.castSucc t, hu_per k.succ t, hsol_per, hzk_per]
    have hzero :=
      eq_zero_of_periodic_nonneg_periodAverage_zero hT hq_cont hq_nn hq_per (by linarith)
    intro t
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero t)).resolve_left
      (rfmQuadWeight_pos hT hu_pos hu_cont hu_per k t).ne')
  · intro hz
    have hfun : q = fun _ ↦ 0 := funext fun t ↦ by
      dsimp only [q]; rw [hz t, zero_pow two_ne_zero, mul_zero]
    rw [hfun, Dynamics.periodAverage_zero] at hquad; linarith

/-- Equality characterization in terms of `Papers.«arxiv-2210.10404».rfmPeriodicSol T u t k`
equaling equilibrium. -/
theorem rfmMoment2_zero_one_eq_iff_eq_equilibrium {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) (k : Fin n) :
    rfmMoment2 T u 0 1 =
        rfmMoment2 T u k.succ (k.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 -
          rfmMoment2 T u k.castSucc k.val *
            (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2 ↔
      ∀ t, rfmPeriodicSol T u t k = rfmEquilibrium (rfmRateAverage T u) k := by
  rw [rfmMoment2_zero_one_eq_iff hT hu_pos hu_cont hu_per k]
  refine forall_congr' fun t ↦ ?_; rw [rfmShiftedPeriodicSol_apply, sub_eq_zero]

/-- Strict quadratic dissipation inequality at `k : Fin n` when $z_{k+1}$ is not identically zero.
-/
theorem rfmMoment2_zero_one_gt_of_exists_ne_zero {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ}
    {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) {k : Fin n}
    (hne : ∃ t, rfmShiftedPeriodicSol T u t k ≠ 0) :
    rfmMoment2 T u k.succ (k.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k) ^ 2 -
        rfmMoment2 T u k.castSucc k.val * (1 - rfmEquilibrium (rfmRateAverage T u) k) ^ 2 <
      rfmMoment2 T u 0 1 := by
  refine lt_of_le_of_ne (rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per k) fun heq ↦ ?_
  obtain ⟨t, ht⟩ := hne
  exact ht ((rfmMoment2_zero_one_eq_iff hT hu_pos hu_cont hu_per k).mp heq.symm t)

private lemma rfmMoment2_bound_first_eq {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    let k0 : Fin n := ⟨0, NeZero.pos n⟩
    rfmMoment2 T u k0.succ (k0.val + 2) * (rfmEquilibrium (rfmRateAverage T u) k0) ^ 2 -
        rfmMoment2 T u k0.castSucc k0.val * (1 - rfmEquilibrium (rfmRateAverage T u) k0) ^ 2 =
      rfmMoment2 T u 1 2 * (rfmEquilibrium (rfmRateAverage T u) ⟨0, NeZero.pos n⟩) ^ 2 := by
  intro k0
  have hs : k0.succ = (1 : Fin (n + 1)) := by
    ext; simp only [Fin.val_succ, k0]
    exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n))).symm
  have hc : k0.castSucc = 0 := rfl
  have hk0 : k0.val = 0 := rfl
  rw [hs, hc, hk0, rfmMoment2_zero_right, zero_mul, sub_zero]

private lemma rfmMoment2_bound_last_eq {n : ℕ} [NeZero n] (T : ℝ) (u : Fin (n + 1) → ℝ → ℝ) :
    let kL : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
    rfmMoment2 T u kL.succ (kL.val + 2) * (rfmEquilibrium (rfmRateAverage T u) kL) ^ 2 -
        rfmMoment2 T u kL.castSucc kL.val * (1 - rfmEquilibrium (rfmRateAverage T u) kL) ^ 2 =
      -(rfmMoment2 T u ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ (n - 1) *
        (1 - rfmEquilibrium (rfmRateAverage T u)
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) ^ 2) := by
  intro kL
  rw [rfmMoment2_of_gt T u kL.succ (by dsimp only [kL]; omega), zero_mul, zero_sub]; rfl

/-- Left-boundary lower bound on $\eta_{0,1}$: $\eta_{1,2} e_1^2 \le \eta_{0,1}$. -/
theorem rfmMoment2_zero_one_ge_first {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    rfmMoment2 T u 1 2 * (rfmEquilibrium (rfmRateAverage T u) ⟨0, NeZero.pos n⟩) ^ 2 ≤
      rfmMoment2 T u 0 1 := by
  rw [← rfmMoment2_bound_first_eq]
  exact rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per ⟨0, NeZero.pos n⟩

/-- Strict left-boundary lower bound on $\eta_{0,1}$ whenever $z_1$ is not identically zero. -/
theorem rfmMoment2_zero_one_gt_first_of_exists_ne_zero {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hne : ∃ t, rfmShiftedPeriodicSol T u t ⟨0, NeZero.pos n⟩ ≠ 0) :
    rfmMoment2 T u 1 2 * (rfmEquilibrium (rfmRateAverage T u) ⟨0, NeZero.pos n⟩) ^ 2 <
      rfmMoment2 T u 0 1 := by
  rw [← rfmMoment2_bound_first_eq]
  exact rfmMoment2_zero_one_gt_of_exists_ne_zero hT hu_pos hu_cont hu_per hne

/-- Right-boundary lower bound: $-\eta_{n-1,n-1}(1 - e_n)^2 \le \eta_{0,1}$. -/
theorem rfmMoment2_zero_one_ge_last {n : ℕ} [NeZero n] {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    -(rfmMoment2 T u ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ (n - 1) *
        (1 - rfmEquilibrium (rfmRateAverage T u)
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) ^ 2) ≤
      rfmMoment2 T u 0 1 := by
  rw [← rfmMoment2_bound_last_eq]
  exact rfmMoment2_zero_one_ge hT hu_pos hu_cont hu_per ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩

/-- Strict right-boundary lower bound on $\eta_{0,1}$ whenever $z_n$ is not identically zero. -/
theorem rfmMoment2_zero_one_gt_last_of_exists_ne_zero {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hne : ∃ t, rfmShiftedPeriodicSol T u t ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ≠ 0) :
    -(rfmMoment2 T u ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ (n - 1) *
        (1 - rfmEquilibrium (rfmRateAverage T u)
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) ^ 2) <
      rfmMoment2 T u 0 1 := by
  rw [← rfmMoment2_bound_last_eq]
  exact rfmMoment2_zero_one_gt_of_exists_ne_zero hT hu_pos hu_cont hu_per hne

/-- If $\eta_{1,2} \ge 0$, then the RFM admits no Gain of Entrainment. -/
theorem not_hasRFMGainOfEntrainment_of_rfmMoment2_one_two_nonneg {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (h12 : 0 ≤ rfmMoment2 T u 1 2) : ¬ HasRFMGainOfEntrainment T u := by
  have h01 : 0 ≤ rfmMoment2 T u 0 1 := le_trans (mul_nonneg h12 (sq_nonneg _))
    (rfmMoment2_zero_one_ge_first hT hu_pos hu_cont hu_per)
  exact not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg hT hu_pos hu_cont hu_per h01

/-- If $\eta_{n-1,n-1} \le 0$, then the RFM admits no Gain of Entrainment. -/
theorem not_hasRFMGainOfEntrainment_of_rfmMoment2_penult_nonpos {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hu_pos : ∀ i t, 0 < u i t)
    (hu_cont : ∀ i, Continuous (u i)) (hu_per : ∀ i, Periodic (u i) T)
    (hlast : rfmMoment2 T u ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩
      (n - 1) ≤ 0) : ¬ HasRFMGainOfEntrainment T u := by
  have hge := rfmMoment2_zero_one_ge_last hT hu_pos hu_cont hu_per
  have hnn : 0 ≤ -(rfmMoment2 T u
      ⟨n - 1, Nat.lt_succ_of_lt (Nat.sub_lt (NeZero.pos n) one_pos)⟩ (n - 1) *
      (1 - rfmEquilibrium (rfmRateAverage T u)
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩) ^ 2) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hlast (sq_nonneg _))
  exact not_hasRFMGainOfEntrainment_of_rfmMoment2_nonneg hT hu_pos hu_cont hu_per (hnn.trans hge)

end MomentIdentitiesAndBounds

/-! ## 1D RFM: No Gain of Entrainment and Equality Characterization -/

section Dim1

/-- In the $1$-dimensional RFM (`n = 1`), there is never Gain of Entrainment. -/
theorem rfm_dim1_not_hasGainOfEntrainment {u : Fin 2 → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) : ¬ HasRFMGainOfEntrainment T u := by
  have h12 : rfmMoment2 T u 1 2 = 0 := rfmMoment2_of_gt T u 1 (by decide : 1 < 2)
  exact not_hasRFMGainOfEntrainment_of_rfmMoment2_one_two_nonneg hT hu_pos hu_cont hu_per h12.ge

/-- In the $1$-dimensional RFM (`n = 1`), $R_P \le R_C$. -/
theorem rfm_dim1_periodicProductionRate_le {u : Fin 2 → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    rfmPeriodicProductionRate T u ≤ rfmConstantProductionRate (rfmRateAverage T u) :=
  not_hasRFMGainOfEntrainment_iff.mp (rfm_dim1_not_hasGainOfEntrainment hT hu_pos hu_cont hu_per)

/-- Global proportionality characterization of $R_P = R_C$ in the $1$-dimensional RFM: $R_P = R_C$
iff $u_1(t) = (\bar{u}_1 / \bar{u}_0) u_0(t)$ for all `t : ℝ`. -/
theorem rfm_dim1_periodicProductionRate_eq_iff_forall {u : Fin 2 → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    rfmPeriodicProductionRate T u = rfmConstantProductionRate (rfmRateAverage T u) ↔
      ∀ t : ℝ, u 1 t = (rfmRateAverage T u 1 / rfmRateAverage T u 0) * u 0 t := by
  have huBar_pos : ∀ i : Fin 2, 0 < rfmRateAverage T u i := rfmRateAverage_pos hT hu_pos hu_cont
  have hu0_pos : 0 < rfmRateAverage T u 0 := huBar_pos 0
  have hu1_pos : 0 < rfmRateAverage T u 1 := huBar_pos 1
  have hsum_pos : 0 < rfmRateAverage T u 0 + rfmRateAverage T u 1 := add_pos hu0_pos hu1_pos
  constructor
  · intro hRp
    have h01 : rfmMoment2 T u 0 1 = 0 := by
      rw [rfmPeriodicProductionRate_eq_sub_rfmMoment2 hT hu_pos hu_cont hu_per] at hRp; linarith
    have heq_bnd : rfmMoment2 T u 0 1 =
        rfmMoment2 T u (0 : Fin 1).succ ((0 : Fin 1).val + 2) *
            (rfmEquilibrium (rfmRateAverage T u) 0) ^ 2 -
          rfmMoment2 T u (0 : Fin 1).castSucc (0 : Fin 1).val *
            (1 - rfmEquilibrium (rfmRateAverage T u) 0) ^ 2 := by
      have hs : (0 : Fin 1).succ = (1 : Fin 2) := rfl
      have hc : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [hs, hc, Fin.val_zero, zero_add, rfmMoment2_of_gt T u 1 (by decide : 1 < 2),
        rfmMoment2_zero_right, zero_mul, zero_mul, sub_zero, h01]
    have hsol_const : ∀ t, rfmPeriodicSol T u t 0 = rfmEquilibrium (rfmRateAverage T u) 0 :=
      (rfmMoment2_zero_one_eq_iff_eq_equilibrium hT hu_pos hu_cont hu_per 0).mp heq_bnd
    intro t
    have hconst_deriv : HasDerivAt (fun s ↦ rfmPeriodicSol T u s 0) 0 t :=
      (hasDerivAt_const t (rfmEquilibrium (rfmRateAverage T u) 0)).congr_of_eventuallyEq
        (Eventually.of_forall hsol_const)
    have hsol_deriv : HasDerivAt (fun s ↦ rfmPeriodicSol T u s 0)
        (rfmField u t (rfmPeriodicSol T u t) 0) t :=
      hasDerivAt_coord (rfmPeriodicSol_hasDerivAt hT hu_pos hu_cont hu_per t) 0
    have hzero : u 0 t * (1 - rfmEquilibrium (rfmRateAverage T u) 0) -
        u 1 t * rfmEquilibrium (rfmRateAverage T u) 0 = 0 := by
      have hd := hsol_deriv.unique hconst_deriv
      rw [rfmField_dim1, hsol_const t] at hd; exact hd
    rw [rfmEquilibrium_dim1 huBar_pos] at hzero
    have hdiff_ne : rfmRateAverage T u 0 ≠ 0 := hu0_pos.ne'
    have hsum_ne : rfmRateAverage T u 0 + rfmRateAverage T u 1 ≠ 0 := hsum_pos.ne'
    field_simp at hzero ⊢; linarith
  · intro hprop
    have hm11 : rfmMoment2 T u 1 1 =
        (rfmRateAverage T u 1 / rfmRateAverage T u 0) * rfmMoment2 T u 0 1 :=
      rfmMoment2_eq_mul hprop 1
    have hcon := rfmMoment2_zero_one_eq_neg_last hT hu_pos hu_cont hu_per
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast, hm11] at hcon
    have h01 : rfmMoment2 T u 0 1 = 0 :=
      (mul_eq_zero.mp (by linarith :
        (1 + rfmRateAverage T u 1 / rfmRateAverage T u 0) * rfmMoment2 T u 0 1 = 0)).resolve_left
        (add_pos one_pos (div_pos hu1_pos hu0_pos)).ne'
    rw [rfmPeriodicProductionRate_eq_sub_rfmMoment2 hT hu_pos hu_cont hu_per, h01, neg_zero,
      zero_add]

/-- Characterization of $R_P = R_C$ in the $1$-dimensional RFM (`n = 1`): $R_P = R_C$ iff $u_1(t) =
(\bar{u}_1 / \bar{u}_0) u_0(t)$ for all `t ∈ [0, T)`. -/
theorem rfm_dim1_periodicProductionRate_eq_iff {u : Fin 2 → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hu_pos : ∀ i t, 0 < u i t) (hu_cont : ∀ i, Continuous (u i))
    (hu_per : ∀ i, Periodic (u i) T) :
    rfmPeriodicProductionRate T u = rfmConstantProductionRate (rfmRateAverage T u) ↔
      ∀ t ∈ Ico 0 T, u 1 t = (rfmRateAverage T u 1 / rfmRateAverage T u 0) * u 0 t := by
  rw [rfm_dim1_periodicProductionRate_eq_iff_forall hT hu_pos hu_cont hu_per]
  exact ⟨fun h t _ ↦ h t, fun h t ↦ rfmRate_eq_mul_of_eqOn_Ico hT hu_per h t⟩

end Dim1

end Papers.arxiv_2210_10404
