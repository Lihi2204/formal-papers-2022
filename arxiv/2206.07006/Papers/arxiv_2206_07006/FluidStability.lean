module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2206_07006.FluidModel

/-!
# Stochastic Ring Network: Traffic Equations, Residual Work, and Fluid Model Stability

Formalization of Section 5.3 (`\label{Lemma: rho < 1 iff pi_i0 > p_i}`,
`\label{Def: residual work}`, `\eqref{Eqn: R_i}`, `\label{Lemma: circularity bound R_i}`,
`\eqref{Eqn: change in R_i}`, `\eqref{Eqn: R_i decreases}`,
`\eqref{Eqn: residual work time 0}`, `\label{Thm: stability fluid limit model}`) and the
supercritical linear-growth fluid remark of Section 7 (`Stability1_9_sec7.tex:38-40`) of
*Stability of a Stochastic Ring Network* (`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager,
Michel Mandjes, Sem Borst), proved under standard Lean axioms.

## Main declarations

* `routingMatrix_pow_zero_zero`, `routingMatrix_pow_zero_succ`,
  `hasSum_routingMatrix_pow_zero_succ`: explicit `m`-step routing probabilities from external
  arrival classes `(j, 0)` and convergence of the infinite step sum to `b_{ij}`.
* `fundamentalMatrixRight`, `fundamentalMatrix`, `isUnit_one_sub_routingMatrix_transpose`,
  `inv_one_sub_routingMatrix_transpose`, `hasSum_transpose_routingMatrix_pow`: closed-form inverse
  and entrywise Neumann series of `I - Pᵀ`.
* `trafficRate`, `stationLoad`, `stationLoad_eq_add_sum`,
  `stationLoad_eq_p_add_one_sub_marginal`, `stationLoad_lt_one_iff`: traffic equation solution
  `λ = (I - Pᵀ)⁻¹ p`, station load `ρ = C λ`, and equivalence `ρ_i < 1 ↔ p_i < π_{i0}`.
* `residualWork`, `residualWork_eq_of_succ_zero`, `IsFluidModelSolution.residualWork_eq`,
  `circularity_bound_residualWork`: residual station work `R̄(t) = C (I - Pᵀ)⁻¹ Q̄(t)`, its
  representation `Q̄_{i0}(t) + ∑_j b_{ij} Q̄_{j0}(t)`, and the ring circularity inequality
  `Q̄_{i0}(t) = 0 → R̄_i(t) ≤ R̄_{i-1}(t)`.
* `IsFluidModelSolution.residualWork_evolution`,
  `IsFluidModelSolution.residualWork_sub_eq_of_pos`,
  `IsFluidModelSolution.residualWork_sub_eq_of_pos_Ioc`: cumulative idle-time evolution of `R̄_i(t)`
  and linear work-conserving decay on intervals where `Q̄_{i0} > 0`.
* `le_residualWork_of_FluidModelSolution`, `linear_growth_classL1Norm_of_one_lt_stationLoad`:
  supercritical linear growth of `R̄_i(t)` and `‖Q̄(t)‖` when `1 < ρ_i`.
* `maxStationLoad`, `maxExpectedVisits`, `fluidDrainHorizon`,
  `IsFluidModelSolution.exists_residualWork_zero_ge`, `stability_fluid_limit_model_explicit`,
  `stability_fluid_limit_model`: finite-horizon draining of all fluid model solutions under
  `∀ i, ρ_i < 1`.

## Source correspondence

In `arXiv:2206.07006`:
* `Stability1_9_sec5.tex` (lines 279–334, `\label{Lemma: rho < 1 iff pi_i0 > p_i}`):
  `fundamentalMatrix`, `inv_one_sub_routingMatrix_transpose`,
  `hasSum_transpose_routingMatrix_pow`, `trafficRate`, `stationLoad`,
  `stationLoad_eq_p_add_one_sub_marginal`, `stationLoad_lt_one_iff`.
* `Stability1_9_sec5.tex` (lines 338–399, `\label{Def: residual work}`, `\eqref{Eqn: R_i}`,
  `\label{Lemma: circularity bound R_i}`): `residualWork`, `IsFluidModelSolution.residualWork_eq`,
  `circularity_bound_residualWork`.
* `Stability1_9_sec5.tex` (lines 406–503, `\eqref{Eqn: change in R_i}`,
  `\eqref{Eqn: R_i decreases}`, `\eqref{Eqn: residual work time 0}`,
  `\label{Thm: stability fluid limit model}`): `IsFluidModelSolution.residualWork_evolution`,
  `IsFluidModelSolution.residualWork_sub_eq_of_pos`,
  `IsFluidModelSolution.residualWork_sub_eq_of_pos_Ioc`,
  `IsFluidModelSolution.exists_residualWork_zero_ge`, `stability_fluid_limit_model_explicit`,
  `stability_fluid_limit_model`.
* `Stability1_9_sec7.tex` (lines 38–40): `le_residualWork_of_FluidModelSolution`,
  `linear_growth_classL1Norm_of_one_lt_stationLoad`.
-/

public section

namespace Papers.arxiv_2206_07006

open Filter Function MeasureTheory Set
open scoped ENNReal BigOperators Topology Matrix Fin.NatCast

/-! ### 1. Powers of `P`, Neumann Series, `(I - Pᵀ)⁻¹`, and Traffic Equations -/

section TrafficAndFundamentalMatrix

private lemma hasSum_of_hasSum_succ_nonneg {f : ℕ → ℝ} {S : ℝ} (hf_nn : ∀ m, 0 ≤ f m)
    (hf : HasSum (fun m : ℕ ↦ f (m + 1)) S) : HasSum f (f 0 + S) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf_nn]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hadd := hf.tendsto_sum_nat.add_const (f 0)
  rw [add_comm S (f 0)] at hadd
  exact hadd.congr fun N ↦ by rw [Finset.sum_range_succ', add_comm]

private lemma eq_sub_zero_of_hasSum_succ {f : ℕ → ℝ} {S T : ℝ}
    (hf : HasSum f S) (hf1 : HasSum (fun m : ℕ ↦ f (m + 1)) T) : T = S - f 0 := by
  have h1 := (tendsto_add_atTop_iff_nat 1).mpr hf.tendsto_sum_nat
  have h2 := (hf1.tendsto_sum_nat.add_const (f 0)).congr fun N ↦ (Finset.sum_range_succ' f N).symm
  linarith [tendsto_nhds_unique h2 h1]

private lemma matrix_transpose_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (m : ℕ) : Aᵀ ^ m = (A ^ m)ᵀ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← Matrix.transpose_mul, ← pow_succ']

variable {L : ℕ} [NeZero L]

private noncomputable def cellSurv (net : RingNetwork L) (k j : Fin L) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, (1 - net.q (k + (r : Fin L)) j)

private lemma cellSurv_zero (net : RingNetwork L) (k j : Fin L) : cellSurv net k j 0 = 1 := by
  simp [cellSurv]

private lemma cellSurv_succ (net : RingNetwork L) (k j : Fin L) (m : ℕ) :
    cellSurv net k j (m + 1) = cellSurv net k j m * (1 - net.q (k + (m : Fin L)) j) := by
  rw [cellSurv, Finset.prod_range_succ, cellSurv]

private lemma cellSurv_succ' (net : RingNetwork L) (k j : Fin L) (m : ℕ) :
    cellSurv net k j (m + 1) = (1 - net.q k j) * cellSurv net (k + 1) j m := by
  dsimp only [cellSurv]
  rw [Finset.prod_range_succ', mul_comm]
  simp only [Nat.cast_zero, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one]; congr 2; abel

private lemma cellSurv_nonneg (net : RingNetwork L) (k j : Fin L) (m : ℕ) :
    0 ≤ cellSurv net k j m :=
  Finset.prod_nonneg fun _ _ ↦ net.one_sub_q_nonneg _ j

private lemma cellSurv_add_one_eq_sojournSurv (net : RingNetwork L) (j : Fin L) (m : ℕ) :
    cellSurv net (j + 1) j m = sojournSurv net j m := by
  induction m with
  | zero => rw [cellSurv_zero, sojournSurv_zero]
  | succ m ih => rw [cellSurv_succ, sojournSurv_succ, ih]

private lemma cellSurv_add_len (net : RingNetwork L) (k j : Fin L) (m : ℕ) :
    cellSurv net k j (m + L) = cellSurv net k j m * ∏ l : Fin L, (1 - net.q l j) := by
  dsimp only [cellSurv]
  rw [Finset.prod_range_add]; congr 1
  have hshift : ∏ r ∈ Finset.range L, (1 - net.q (k + ((m + r : ℕ) : Fin L)) j) =
      ∏ r : Fin L, (1 - net.q (k + (m : Fin L) + r) j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun r : ℕ ↦ 1 - net.q (k + ((m + r : ℕ) : Fin L)) j) L]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_add, Fin.cast_val_eq_self]; congr 2; abel
  rw [hshift]
  exact Fintype.prod_equiv (Equiv.addLeft (k + (m : Fin L)))
    (fun r ↦ 1 - net.q (k + (m : Fin L) + r) j) (fun l ↦ 1 - net.q l j) fun _ ↦ rfl

private lemma cellSurv_add_mul_len (net : RingNetwork L) (k j : Fin L) (d n : ℕ) :
    cellSurv net k j (d + n * L) = cellSurv net k j d * (∏ l : Fin L, (1 - net.q l j)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_mul, one_mul, ← add_assoc, cellSurv_add_len, ih, pow_succ, mul_assoc]

private lemma routingMatrix_mul_zero_apply (net : RingNetwork L)
    (M : Matrix (NetworkClass L) (NetworkClass L) ℝ) (j : Fin L) (c : NetworkClass L) :
    (routingMatrix net * M) (j, 0) c = M (j + 1, j.succ) c := by
  rw [Matrix.mul_apply]; simp [routingMatrix_zero_apply]

private lemma routingMatrix_mul_succ_apply (net : RingNetwork L)
    (M : Matrix (NetworkClass L) (NetworkClass L) ℝ) (k j : Fin L) (c : NetworkClass L) :
    (routingMatrix net * M) (k, j.succ) c = (1 - net.q k j) * M (k + 1, j.succ) c := by
  rw [Matrix.mul_apply]; simp [routingMatrix_succ_apply]

private lemma routingMatrix_pow_nonneg (net : RingNetwork L) (m : ℕ) (c₁ c₂ : NetworkClass L) :
    0 ≤ (routingMatrix net ^ m) c₁ c₂ := by
  induction m generalizing c₁ c₂ with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (ih c₁ d) (routingMatrix_nonneg net d c₂)

private lemma routingMatrix_pow_succ_zero (net : RingNetwork L) (m : ℕ) (k j i : Fin L) :
    (routingMatrix net ^ m) (k, j.succ) (i, 0) = 0 := by
  induction m generalizing k with
  | zero => rw [pow_zero, Matrix.one_apply]; simp [Fin.succ_ne_zero]
  | succ m ih => rw [pow_succ', routingMatrix_mul_succ_apply, ih (k + 1), mul_zero]

private lemma routingMatrix_pow_succ_succ (net : RingNetwork L) (m : ℕ) (k j i l : Fin L) :
    (routingMatrix net ^ m) (k, j.succ) (i, l.succ) =
      if j = l ∧ k + (m : Fin L) = i then cellSurv net k j m else 0 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, Matrix.one_apply, cellSurv_zero]
    simp only [Prod.mk.injEq, Fin.succ_inj, Nat.cast_zero, add_zero]
    by_cases hjl : j = l <;> by_cases hki : k = i <;> simp [hjl, hki]
  | succ m ih =>
    rw [pow_succ', routingMatrix_mul_succ_apply, ih (k + 1)]
    have hstep : k + 1 + (m : Fin L) = k + ((m + 1 : ℕ) : Fin L) := by
      rw [Nat.cast_add, Nat.cast_one]; abel
    rw [hstep, mul_ite, mul_zero, ← cellSurv_succ']

/-- For `m ≥ 1`, the `m`-step routing matrix `(routingMatrix net ^ m)` assigns zero weight from any
external arrival class `(j, 0)` to any external arrival class `(i, 0)`. -/
theorem routingMatrix_pow_zero_zero (net : RingNetwork L) {m : ℕ} (hm : 1 ≤ m) (j i : Fin L) :
    (routingMatrix net ^ m) (j, 0) (i, 0) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ', routingMatrix_mul_zero_apply, routingMatrix_pow_succ_zero]

/-- Explicit `m`-step routing probability from external arrival class `(j, 0)` to on-ring class
`(i, l.succ)` for `m ≥ 1`: equals `sojournSurv net j (m - 1)` when `j = l` and `j + m = i` in
`Fin L`, and `0` otherwise. -/
theorem routingMatrix_pow_zero_succ (net : RingNetwork L) {m : ℕ} (hm : 1 ≤ m) (j i l : Fin L) :
    (routingMatrix net ^ m) (j, 0) (i, l.succ) =
      if j = l ∧ j + (m : Fin L) = i then sojournSurv net j (m - 1) else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ', routingMatrix_mul_zero_apply, routingMatrix_pow_succ_succ,
    cellSurv_add_one_eq_sojournSurv, Nat.add_sub_cancel]
  have hstep : j + 1 + (n : Fin L) = j + ((n + 1 : ℕ) : Fin L) := by
    rw [Nat.cast_add, Nat.cast_one]; abel
  rw [hstep]

private lemma hasSum_cellSurv (net : RingNetwork L) (k i j : Fin L) :
    HasSum (fun m : ℕ ↦ if k + (m : Fin L) = i then cellSurv net k j m else 0)
      (cellSurv net k j (i - k : Fin L).val / (1 - ∏ l : Fin L, (1 - net.q l j))) := by
  let d : ℕ := (i - k : Fin L).val
  let r : ℝ := ∏ l : Fin L, (1 - net.q l j)
  let g : ℕ → ℝ := fun m ↦ if k + (m : Fin L) = i then cellSurv net k j m else 0
  have hg_nn (m : ℕ) : 0 ≤ g m := by
    dsimp only [g]; split_ifs; exacts [cellSurv_nonneg net k j m, le_rfl]
  rw [hasSum_iff_tendsto_nat_of_nonneg hg_nn]
  have hblock (n : ℕ) :
      ∑ m ∈ Finset.range (n * L), g m = ∑ q ∈ Finset.range n, cellSurv net k j d * r ^ q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]; congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ g (n * L + m)) L]
      have hcast (m : Fin L) : ((n * L + m.val : ℕ) : Fin L) = m := by
        apply Fin.ext
        rw [Fin.val_natCast, add_comm (n * L), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.isLt]
      have hterm (m : Fin L) :
          g (n * L + m.val) = if m = i - k then cellSurv net k j (n * L + m.val) else 0 := by
        dsimp only [g]; rw [hcast m]
        have heq : (k + m = i) ↔ m = i - k := ⟨eq_sub_of_add_eq', add_eq_of_eq_sub'⟩
        by_cases hm : m = i - k <;> simp [heq, hm]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_univ _) hc,
        show n * L + (i - k : Fin L).val = d + n * L from add_comm (n * L) d, cellSurv_add_mul_len]
  let S : ℕ → ℝ := fun N ↦ ∑ m ∈ Finset.range N, g m
  have hS_mono : Monotone S := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun m _ _ ↦ hg_nn m
  have hgeom : Tendsto (fun n : ℕ ↦ S (n * L)) atTop (𝓝 (cellSurv net k j d / (1 - r))) := by
    have hg_sum := ((hasSum_geometric_of_lt_one (net.prod_one_sub_q_nonneg j)
      (net.prod_one_sub_q_lt_one j)).mul_left (cellSurv net k j d)).tendsto_sum_nat
    rw [div_eq_mul_inv]; exact hg_sum.congr fun n ↦ (hblock n).symm
  have hdiv : Tendsto (fun N : ℕ ↦ N / L) atTop atTop := Nat.tendsto_div_const_atTop NeZero.out
  have hsucc : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ n) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hgeom.comp hdiv)
    (hgeom.comp (hsucc.comp hdiv)) (fun N ↦ hS_mono (Nat.div_mul_le_self N L)) fun N ↦ hS_mono ?_
  dsimp only [Function.comp_apply]
  have hmod : N % L < L := Nat.mod_lt N (NeZero.pos L)
  have hdm := Nat.div_add_mod N L
  have hmul : (N / L + 1) * L = L * (N / L) + L := by ring
  omega

/-- Summing `(routingMatrix net ^ (m + 1)) (j, 0) (i, l.succ)` over `m : ℕ` yields the expected
visit count `b net i j` when `j = l` and `0` otherwise. -/
theorem hasSum_routingMatrix_pow_zero_succ (net : RingNetwork L) (j i l : Fin L) :
    HasSum (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) (j, 0) (i, l.succ))
      (if j = l then b net i j else 0) := by
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte]
    have hfun : (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) (j, 0) (i, j.succ)) =
        fun m : ℕ ↦ if (j + 1) + (m : Fin L) = i then cellSurv net (j + 1) j m else 0 := by
      ext m; rw [pow_succ', routingMatrix_mul_zero_apply, routingMatrix_pow_succ_succ]; simp
    rw [hfun, b_def, ← cellSurv_add_one_eq_sojournSurv]
    exact hasSum_cellSurv net (j + 1) i j
  · simp only [hjl, ↓reduceIte]
    have hfun : (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) (j, 0) (i, l.succ)) = fun _ ↦ 0 := by
      ext m; rw [routingMatrix_pow_zero_succ net (Nat.succ_pos m)]; simp [hjl]
    rw [hfun]; exact hasSum_zero

/-- Closed-form right fundamental matrix `(I - P)⁻¹` on `NetworkClass L`. -/
noncomputable def fundamentalMatrixRight (net : RingNetwork L) :
    Matrix (NetworkClass L) (NetworkClass L) ℝ :=
  Matrix.of fun c₁ c₂ ↦ Fin.cases
    (Fin.cases (if c₁.1 = c₂.1 then 1 else 0)
      (fun l ↦ if c₁.1 = l then b net c₂.1 c₁.1 else 0) c₂.2)
    (fun j ↦ Fin.cases 0 (fun l ↦ if j = l then
      (∏ r ∈ Finset.range (c₂.1 - c₁.1 : Fin L).val, (1 - net.q (c₁.1 + (r : Fin L)) j)) /
        (1 - ∏ r : Fin L, (1 - net.q r j)) else 0) c₂.2) c₁.2

/-- Unfolding identity for `fundamentalMatrixRight`. -/
theorem fundamentalMatrixRight_def (net : RingNetwork L) (c₁ c₂ : NetworkClass L) :
    fundamentalMatrixRight net c₁ c₂ = Fin.cases
      (Fin.cases (if c₁.1 = c₂.1 then 1 else 0)
        (fun l ↦ if c₁.1 = l then b net c₂.1 c₁.1 else 0) c₂.2)
      (fun j ↦ Fin.cases 0 (fun l ↦ if j = l then
        (∏ r ∈ Finset.range (c₂.1 - c₁.1 : Fin L).val, (1 - net.q (c₁.1 + (r : Fin L)) j)) /
          (1 - ∏ r : Fin L, (1 - net.q r j)) else 0) c₂.2) c₁.2 := by rfl

/-- Closed-form fundamental matrix `(I - Pᵀ)⁻¹ = ((I - P)⁻¹)ᵀ` on `NetworkClass L`. -/
noncomputable def fundamentalMatrix (net : RingNetwork L) :
    Matrix (NetworkClass L) (NetworkClass L) ℝ := (fundamentalMatrixRight net)ᵀ

/-- Unfolding identity for `fundamentalMatrix`. -/
theorem fundamentalMatrix_def (net : RingNetwork L) :
    fundamentalMatrix net = (fundamentalMatrixRight net)ᵀ := by rfl

/-- External-to-external block entry of `fundamentalMatrix`. -/
@[simp, grind =]
theorem fundamentalMatrix_zero_zero (net : RingNetwork L) (i j : Fin L) :
    fundamentalMatrix net (i, 0) (j, 0) = if j = i then 1 else 0 := by rfl

/-- External-to-ring block entry of `fundamentalMatrix` equals `b_{ij}` when types match. -/
@[simp, grind =]
theorem fundamentalMatrix_succ_zero (net : RingNetwork L) (i l j : Fin L) :
    fundamentalMatrix net (i, l.succ) (j, 0) = if j = l then b net i j else 0 := by rfl

/-- Ring-to-external block entry of `fundamentalMatrix` vanishes. -/
@[simp, grind =]
theorem fundamentalMatrix_zero_succ (net : RingNetwork L) (i k j : Fin L) :
    fundamentalMatrix net (i, 0) (k, j.succ) = 0 := by rfl

/-- Ring-to-ring block entry of `fundamentalMatrix`. -/
@[simp, grind =]
theorem fundamentalMatrix_succ_succ (net : RingNetwork L) (i l k j : Fin L) :
    fundamentalMatrix net (i, l.succ) (k, j.succ) = if j = l then
      (∏ r ∈ Finset.range (i - k : Fin L).val, (1 - net.q (k + (r : Fin L)) j)) /
        (1 - ∏ r : Fin L, (1 - net.q r j)) else 0 := by rfl

/-- Every entry of `fundamentalMatrix net` is nonnegative. -/
theorem fundamentalMatrix_nonneg (net : RingNetwork L) (c₁ c₂ : NetworkClass L) :
    0 ≤ fundamentalMatrix net c₁ c₂ := by
  rcases c₁ with ⟨i, col₁⟩; rcases c₂ with ⟨k, col₂⟩
  induction col₁ using Fin.cases with
  | zero =>
    induction col₂ using Fin.cases with
    | zero => rw [fundamentalMatrix_zero_zero]; split_ifs <;> norm_num
    | succ _ => rw [fundamentalMatrix_zero_succ]
  | succ l =>
    induction col₂ using Fin.cases with
    | zero => rw [fundamentalMatrix_succ_zero]; split_ifs; exacts [b_nonneg net i k, le_rfl]
    | succ j =>
      rw [fundamentalMatrix_succ_succ]; split_ifs
      exacts [div_nonneg (cellSurv_nonneg net k j _) (net.one_sub_prod_pos j).le, le_rfl]

private lemma hasSum_routingMatrix_pow (net : RingNetwork L) (c₁ c₂ : NetworkClass L) :
    HasSum (fun m : ℕ ↦ (routingMatrix net ^ m) c₁ c₂) (fundamentalMatrixRight net c₁ c₂) := by
  rcases c₁ with ⟨k, col₁⟩; rcases c₂ with ⟨i, col₂⟩
  induction col₁ using Fin.cases with
  | zero =>
    induction col₂ using Fin.cases with
    | zero =>
      have hsucc : HasSum (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) (k, 0) (i, 0)) 0 := by
        have h0 : (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) (k, 0) (i, 0)) = fun _ ↦ 0 :=
          funext fun m ↦ routingMatrix_pow_zero_zero net (Nat.succ_pos m) k i
        exact h0 ▸ hasSum_zero
      have hfull := hasSum_of_hasSum_succ_nonneg
        (fun m ↦ routingMatrix_pow_nonneg net m (k, 0) (i, 0)) hsucc
      simpa [pow_zero, Matrix.one_apply, fundamentalMatrixRight_def] using hfull
    | succ l =>
      have hfull := hasSum_of_hasSum_succ_nonneg
        (fun m ↦ routingMatrix_pow_nonneg net m (k, 0) (i, l.succ))
        (hasSum_routingMatrix_pow_zero_succ net k i l)
      have h0 : (routingMatrix net ^ 0) (k, 0) (i, l.succ) = 0 := by
        rw [pow_zero, Matrix.one_apply]; simp [(Fin.succ_ne_zero l).symm]
      rw [h0, zero_add] at hfull
      simpa [fundamentalMatrixRight_def] using hfull
  | succ j =>
    induction col₂ using Fin.cases with
    | zero =>
      have h0 : (fun m : ℕ ↦ (routingMatrix net ^ m) (k, j.succ) (i, 0)) = fun _ ↦ 0 :=
        funext fun m ↦ routingMatrix_pow_succ_zero net m k j i
      simp [h0, fundamentalMatrixRight_def]
    | succ l =>
      by_cases hjl : j = l
      · subst hjl
        have hfun : (fun m : ℕ ↦ (routingMatrix net ^ m) (k, j.succ) (i, j.succ)) =
            fun m : ℕ ↦ if k + (m : Fin L) = i then cellSurv net k j m else 0 := by
          ext m; rw [routingMatrix_pow_succ_succ]; simp
        rw [hfun]; simpa [fundamentalMatrixRight_def, cellSurv] using hasSum_cellSurv net k i j
      · have hfun : (fun m : ℕ ↦ (routingMatrix net ^ m) (k, j.succ) (i, l.succ)) =
            fun _ ↦ 0 := by
          ext m; rw [routingMatrix_pow_succ_succ]; simp [hjl]
        simp [hfun, fundamentalMatrixRight_def, hjl]

private lemma one_sub_routingMatrix_mul_fundamentalMatrixRight (net : RingNetwork L) :
    (1 - routingMatrix net) * fundamentalMatrixRight net = 1 := by
  ext c₁ c₂
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  have hmul : HasSum (fun m : ℕ ↦ ∑ d : NetworkClass L,
      routingMatrix net c₁ d * (routingMatrix net ^ m) d c₂)
      ((routingMatrix net * fundamentalMatrixRight net) c₁ c₂) := by
    rw [Matrix.mul_apply]
    exact hasSum_sum fun d _ ↦
      (hasSum_routingMatrix_pow net d c₂).mul_left (routingMatrix net c₁ d)
  have hmul' : HasSum (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) c₁ c₂)
      ((routingMatrix net * fundamentalMatrixRight net) c₁ c₂) :=
    hmul.congr_fun fun m ↦ by rw [← Matrix.mul_apply, ← pow_succ']
  have heq := eq_sub_zero_of_hasSum_succ (hasSum_routingMatrix_pow net c₁ c₂) hmul'
  rw [pow_zero] at heq; linarith

private lemma fundamentalMatrixRight_mul_one_sub_routingMatrix (net : RingNetwork L) :
    fundamentalMatrixRight net * (1 - routingMatrix net) = 1 := by
  ext c₁ c₂
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
  have hmul : HasSum (fun m : ℕ ↦ ∑ d : NetworkClass L,
      (routingMatrix net ^ m) c₁ d * routingMatrix net d c₂)
      ((fundamentalMatrixRight net * routingMatrix net) c₁ c₂) := by
    rw [Matrix.mul_apply]
    exact hasSum_sum fun d _ ↦
      (hasSum_routingMatrix_pow net c₁ d).mul_right (routingMatrix net d c₂)
  have hmul' : HasSum (fun m : ℕ ↦ (routingMatrix net ^ (m + 1)) c₁ c₂)
      ((fundamentalMatrixRight net * routingMatrix net) c₁ c₂) :=
    hmul.congr_fun fun m ↦ by rw [← Matrix.mul_apply, ← pow_succ]
  have heq := eq_sub_zero_of_hasSum_succ (hasSum_routingMatrix_pow net c₁ c₂) hmul'
  rw [pow_zero] at heq; linarith

/-- Right-inverse identity `(I - Pᵀ) * fundamentalMatrix net = I`. -/
theorem one_sub_routingMatrix_transpose_mul_fundamentalMatrix (net : RingNetwork L) :
    (1 - (routingMatrix net)ᵀ) * fundamentalMatrix net = 1 := by
  rw [fundamentalMatrix_def, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    ← Matrix.transpose_mul, fundamentalMatrixRight_mul_one_sub_routingMatrix,
    Matrix.transpose_one]

/-- Left-inverse identity `fundamentalMatrix net * (I - Pᵀ) = I`. -/
theorem fundamentalMatrix_mul_one_sub_routingMatrix_transpose (net : RingNetwork L) :
    fundamentalMatrix net * (1 - (routingMatrix net)ᵀ) = 1 := by
  rw [fundamentalMatrix_def, ← Matrix.transpose_one, ← Matrix.transpose_sub,
    ← Matrix.transpose_mul, one_sub_routingMatrix_mul_fundamentalMatrixRight,
    Matrix.transpose_one]

/-- The matrix `I - Pᵀ` is invertible (`IsUnit`) for every `RingNetwork L`. -/
theorem isUnit_one_sub_routingMatrix_transpose (net : RingNetwork L) :
    IsUnit (1 - (routingMatrix net)ᵀ) :=
  ⟨⟨1 - (routingMatrix net)ᵀ, fundamentalMatrix net,
    one_sub_routingMatrix_transpose_mul_fundamentalMatrix net,
    fundamentalMatrix_mul_one_sub_routingMatrix_transpose net⟩, rfl⟩

/-- Explicit nonsingular inverse `(I - Pᵀ)⁻¹ = fundamentalMatrix net`. -/
theorem inv_one_sub_routingMatrix_transpose (net : RingNetwork L) :
    (1 - (routingMatrix net)ᵀ)⁻¹ = fundamentalMatrix net :=
  Matrix.inv_eq_right_inv (one_sub_routingMatrix_transpose_mul_fundamentalMatrix net)

/-- Entrywise Neumann series `∑_{m=0}^∞ ((Pᵀ)^m)_{c₁, c₂} = ((I - Pᵀ)⁻¹)_{c₁, c₂}`. -/
theorem hasSum_transpose_routingMatrix_pow (net : RingNetwork L) (c₁ c₂ : NetworkClass L) :
    HasSum (fun m : ℕ ↦ ((routingMatrix net)ᵀ ^ m) c₁ c₂)
      (((1 - (routingMatrix net)ᵀ)⁻¹) c₁ c₂) := by
  rw [inv_one_sub_routingMatrix_transpose, fundamentalMatrix_def, Matrix.transpose_apply]
  exact (hasSum_routingMatrix_pow net c₂ c₁).congr_fun fun m ↦ by
    rw [matrix_transpose_pow, Matrix.transpose_apply]

private lemma fundamentalMatrix_mulVec_of_succ_zero (net : RingNetwork L)
    {v : NetworkClass L → ℝ} (hv : ∀ k j : Fin L, v (k, j.succ) = 0) :
    (∀ i : Fin L, (fundamentalMatrix net *ᵥ v) (i, 0) = v (i, 0)) ∧
      (∀ i l : Fin L, (fundamentalMatrix net *ᵥ v) (i, l.succ) = b net i l * v (l, 0)) := by
  have hcol (c : NetworkClass L) :
      (fundamentalMatrix net *ᵥ v) c =
        ∑ j : Fin L, fundamentalMatrix net c (j, 0) * v (j, 0) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_succ]; simp [hv j]
  exact ⟨fun i ↦ by rw [hcol (i, 0)]; simp [fundamentalMatrix_zero_zero],
    fun i l ↦ by rw [hcol (i, l.succ)]; simp [fundamentalMatrix_succ_zero]⟩

/-- Effective class arrival rate vector `λ := (I - Pᵀ)⁻¹ p` solving `(I - Pᵀ) λ = p`. -/
noncomputable def trafficRate (net : RingNetwork L) : NetworkClass L → ℝ :=
  (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ fluidArrivalVec net

/-- Unfolding identity for `trafficRate`. -/
theorem trafficRate_def (net : RingNetwork L) :
    trafficRate net = (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ fluidArrivalVec net := by rfl

/-- `trafficRate net` solves the traffic equations `(I - Pᵀ) λ = p`. -/
theorem one_sub_routingMatrix_transpose_mulVec_trafficRate (net : RingNetwork L) :
    (1 - (routingMatrix net)ᵀ) *ᵥ trafficRate net = fluidArrivalVec net := by
  rw [trafficRate_def, Matrix.mulVec_mulVec, inv_one_sub_routingMatrix_transpose,
    one_sub_routingMatrix_transpose_mul_fundamentalMatrix, Matrix.one_mulVec]

/-- Effective arrival rate at external queue `(i, 0)` equals `net.p i`. -/
@[simp, grind =]
theorem trafficRate_zero (net : RingNetwork L) (i : Fin L) : trafficRate net (i, 0) = net.p i := by
  rw [trafficRate_def, inv_one_sub_routingMatrix_transpose,
    (fundamentalMatrix_mulVec_of_succ_zero net (fluidArrivalVec_succ net)).1 i,
    fluidArrivalVec_zero]

/-- Effective arrival rate at ring cell class `(i, j.succ)` equals `b net i j * net.p j`. -/
@[simp, grind =]
theorem trafficRate_succ (net : RingNetwork L) (i j : Fin L) :
    trafficRate net (i, j.succ) = b net i j * net.p j := by
  rw [trafficRate_def, inv_one_sub_routingMatrix_transpose,
    (fundamentalMatrix_mulVec_of_succ_zero net (fluidArrivalVec_succ net)).2 i j,
    fluidArrivalVec_zero]

/-- Every component of `trafficRate net` is nonnegative. -/
theorem trafficRate_nonneg (net : RingNetwork L) (c : NetworkClass L) : 0 ≤ trafficRate net c := by
  rcases c with ⟨i, col⟩
  induction col using Fin.cases with
  | zero => rw [trafficRate_zero]; exact net.p_nonneg i
  | succ j => rw [trafficRate_succ]; exact mul_nonneg (b_nonneg net i j) (net.p_nonneg j)

/-- Effective arrival rate (traffic intensity / load) `ρ := C λ` across stations `Fin L`. -/
noncomputable def stationLoad (net : RingNetwork L) : Fin L → ℝ :=
  incidenceMatrix L *ᵥ trafficRate net

/-- Unfolding identity for `stationLoad`. -/
theorem stationLoad_def (net : RingNetwork L) :
    stationLoad net = incidenceMatrix L *ᵥ trafficRate net := by rfl

/-- Station load at station `i` sums `trafficRate net (i, j)` over all `j : Fin (L + 1)`. -/
theorem stationLoad_apply (net : RingNetwork L) (i : Fin L) :
    stationLoad net i = ∑ j : Fin (L + 1), trafficRate net (i, j) := by
  rw [stationLoad_def, incidenceMatrix_mulVec_apply]

/-- Explicit decomposition `ρ_i = p_i + ∑_j b_{ij} p_j` of the load at station `i`. -/
theorem stationLoad_eq_add_sum (net : RingNetwork L) (i : Fin L) :
    stationLoad net i = net.p i + ∑ j : Fin L, b net i j * net.p j := by
  rw [stationLoad_apply, Fin.sum_univ_succ, trafficRate_zero]; simp [trafficRate_succ]

/-- Every station load `stationLoad net i` is nonnegative. -/
theorem stationLoad_nonneg (net : RingNetwork L) (i : Fin L) : 0 ≤ stationLoad net i := by
  rw [stationLoad_apply]; exact Finset.sum_nonneg fun j _ ↦ trafficRate_nonneg net (i, j)

/-- Identity `ρ_i = p_i + 1 - π_{i0}` relating the multiclass station load `stationLoad net i` to
the offered-load empty-cell probability `marginalStationaryProb net i 0`. -/
theorem stationLoad_eq_p_add_one_sub_marginal (net : RingNetwork L) (i : Fin L) :
    stationLoad net i = net.p i + 1 - marginalStationaryProb net i 0 := by
  rw [stationLoad_eq_add_sum, marginalStationaryProb_zero]; ring

/-- Equivalence of the multiclass subcritical load condition `ρ_i < 1` and the roundabout
stability condition `p_i < π_{i0}` at station `i`. -/
theorem stationLoad_lt_one_iff (net : RingNetwork L) (i : Fin L) :
    stationLoad net i < 1 ↔ net.p i < marginalStationaryProb net i 0 := by
  rw [stationLoad_eq_p_add_one_sub_marginal]; constructor <;> intro h <;> linarith

end TrafficAndFundamentalMatrix

/-! ### 2. Residual Work `R̄(t)` and the Ring Circularity Bound -/

section ResidualWork

variable {L : ℕ} [NeZero L]

/-- Residual work vector `R̄(t) := C (I - Pᵀ)⁻¹ Q̄(t)` across stations `Fin L` at time `t`. -/
noncomputable def residualWork (net : RingNetwork L) (Qbar : ℝ → NetworkClass L → ℝ) (t : ℝ) :
    Fin L → ℝ :=
  incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ Qbar t)

/-- Unfolding identity for `residualWork`. -/
theorem residualWork_def (net : RingNetwork L) (Qbar : ℝ → NetworkClass L → ℝ) (t : ℝ) :
    residualWork net Qbar t =
      incidenceMatrix L *ᵥ ((1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ Qbar t) := by rfl

/-- Whenever all on-ring class components `Q̄_{k, j.succ}(t)` vanish, the residual work at station
`i` equals `Q̄_{i0}(t) + ∑_j b_{ij} Q̄_{j0}(t)`. -/
theorem residualWork_eq_of_succ_zero (net : RingNetwork L) (Qbar : ℝ → NetworkClass L → ℝ)
    (t : ℝ) (hsucc : ∀ k j : Fin L, Qbar t (k, j.succ) = 0) (i : Fin L) :
    residualWork net Qbar t i = Qbar t (i, 0) + ∑ j : Fin L, b net i j * Qbar t (j, 0) := by
  rw [residualWork_def, inv_one_sub_routingMatrix_transpose, incidenceMatrix_mulVec_apply,
    Fin.sum_univ_succ]
  have hmul := fundamentalMatrix_mulVec_of_succ_zero net hsucc
  rw [hmul.1 i]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hmul.2 i j

/-- For any fluid model solution `(Q̄, T̄)` and `t ≥ 0`, the residual work at station `i` satisfies
`R̄_i(t) = Q̄_{i0}(t) + ∑_j b_{ij} Q̄_{j0}(t)`. -/
theorem IsFluidModelSolution.residualWork_eq {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin L) :
    residualWork net Qbar t i = Qbar t (i, 0) + ∑ j : Fin L, b net i j * Qbar t (j, 0) :=
  residualWork_eq_of_succ_zero net Qbar t (hsol.Qbar_succ_eq_zero t ht) i

/-- Residual work is nonnegative whenever `Q̄(t)` has nonnegative entries. -/
theorem residualWork_nonneg (net : RingNetwork L) {Qbar : ℝ → NetworkClass L → ℝ} {t : ℝ}
    (hnn : ∀ c, 0 ≤ Qbar t c) (i : Fin L) : 0 ≤ residualWork net Qbar t i := by
  rw [residualWork_def, inv_one_sub_routingMatrix_transpose, incidenceMatrix_mulVec_apply]
  refine Finset.sum_nonneg fun col _ ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (fundamentalMatrix_nonneg net (i, col) d) (hnn d)

/-- One-step ring routing monotonicity for powers of `routingMatrix net`: for `m ≥ 1`,
`(P^{m+1})_{j0, i j.succ} ≤ (P^m)_{j0, (i-1) j.succ}`. -/
theorem routingMatrix_pow_succ_le_pred (net : RingNetwork L) {m : ℕ} (hm : 1 ≤ m) (j i : Fin L) :
    (routingMatrix net ^ (m + 1)) (j, 0) (i, j.succ) ≤
      (routingMatrix net ^ m) (j, 0) (i - 1, j.succ) := by
  rw [routingMatrix_pow_zero_succ net (Nat.succ_pos m), routingMatrix_pow_zero_succ net hm,
    Nat.succ_sub_one]
  have heq : (j + ((m + 1 : ℕ) : Fin L) = i) ↔ j + (m : Fin L) = i - 1 := by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ add_eq_of_eq_sub h⟩
  simp only [true_and, heq]; split_ifs
  exacts [sojournSurv_antitone net j (Nat.sub_le m 1), le_rfl]

/-- **Circularity bound on residual work**: for any fluid model solution `(Q̄, T̄)`, `t ≥ 0`, and
station `i : Fin L`, if `Q̄_{i0}(t) = 0`, then `R̄_i(t) ≤ R̄_{i-1}(t)` (where `i - 1` wraps modulo
`L` so `0 - 1 = L - 1`). -/
theorem circularity_bound_residualWork {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin L) (hQi : Qbar t (i, 0) = 0) :
    residualWork net Qbar t i ≤ residualWork net Qbar t (i - 1) := by
  let k : Fin L := i - 1
  have hk1 : k + 1 = i := sub_add_cancel i 1
  have hRk := hsol.residualWork_eq ht k
  have hRi := hsol.residualWork_eq ht i
  rw [hQi, zero_add] at hRi
  have hdiff : residualWork net Qbar t k - residualWork net Qbar t i =
      ∑ j : Fin L, net.q k j * b net k j * Qbar t (j, 0) := by
    rw [hRk, hRi]
    have hexpand : ∑ j : Fin L, b net i j * Qbar t (j, 0) =
        Qbar t (k, 0) + ∑ j : Fin L, (1 - net.q k j) * b net k j * Qbar t (j, 0) := by
      have hterm (j : Fin L) : b net i j * Qbar t (j, 0) =
          (if k = j then Qbar t (j, 0) else 0) +
            (1 - net.q k j) * b net k j * Qbar t (j, 0) := by
        rw [← hk1, b_ring_equation net k j]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_univ k) hc]
    rw [hexpand]
    have hsub : ∑ j : Fin L, b net k j * Qbar t (j, 0) -
        ∑ j : Fin L, (1 - net.q k j) * b net k j * Qbar t (j, 0) =
        ∑ j : Fin L, net.q k j * b net k j * Qbar t (j, 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hnn : 0 ≤ ∑ j : Fin L, net.q k j * b net k j * Qbar t (j, 0) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (net.q_nonneg k j) (b_nonneg net k j)) (hsol.Qbar_nonneg t ht (j, 0))
  linarith

end ResidualWork

/-! ### 3. Evolution of `R̄_i(t)`, Supercritical Growth, and Fluid Model Stability -/

section FluidStabilityProof

variable {L : ℕ} [NeZero L]

/-- **Residual work evolution identity**: for any fluid model solution `(Q̄, T̄)` and `t ≥ 0`,
`R̄_i(t) = R̄_i(0) - (1 - ρ_i) t + Ī_i(t)`. -/
theorem IsFluidModelSolution.residualWork_evolution {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin L) :
    residualWork net Qbar t i =
      residualWork net Qbar 0 i - (1 - stationLoad net i) * t + fluidIdleTime Tbar t i := by
  have hF : (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ Qbar t =
      (1 - (routingMatrix net)ᵀ)⁻¹ *ᵥ Qbar 0 + t • trafficRate net - Tbar t := by
    rw [hsol.queue_eq t ht, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      trafficRate_def, Matrix.mulVec_mulVec, inv_one_sub_routingMatrix_transpose,
      fundamentalMatrix_mul_one_sub_routingMatrix_transpose, Matrix.one_mulVec]
  have hC := congrFun (congrArg (incidenceMatrix L *ᵥ ·) hF) i
  rw [← residualWork_def, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    ← residualWork_def, ← stationLoad_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hC
  linarith [fluidIdleTime_def Tbar t i]

/-- For any fluid model solution `(Q̄, T̄)`, `t ≥ 0`, and station `i`, nonnegativity of cumulative
idle time yields the lower bound `R̄_i(0) + (ρ_i - 1) t ≤ R̄_i(t)`. -/
theorem le_residualWork_of_FluidModelSolution {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin L) :
    residualWork net Qbar 0 i + (stationLoad net i - 1) * t ≤ residualWork net Qbar t i := by
  linarith [hsol.residualWork_evolution ht i, hsol.fluidIdleTime_nonneg ht i]

/-- Maximum station load `ρ̄ := max_{i ∈ Fin L} ρ_i` of `net`. -/
noncomputable def maxStationLoad (net : RingNetwork L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (stationLoad net)

/-- Unfolding identity for `maxStationLoad`. -/
theorem maxStationLoad_def (net : RingNetwork L) :
    maxStationLoad net = Finset.univ.sup' Finset.univ_nonempty (stationLoad net) := by rfl

/-- Every station load is bounded above by `maxStationLoad net`. -/
theorem stationLoad_le_maxStationLoad (net : RingNetwork L) (i : Fin L) :
    stationLoad net i ≤ maxStationLoad net :=
  Finset.le_sup' (stationLoad net) (Finset.mem_univ i)

/-- `maxStationLoad net < 1` iff every station load is strictly less than `1`. -/
@[simp, grind =]
theorem maxStationLoad_lt_one_iff (net : RingNetwork L) :
    maxStationLoad net < 1 ↔ ∀ i : Fin L, stationLoad net i < 1 := by
  rw [maxStationLoad_def, Finset.sup'_lt_iff]; simp

/-- Maximum expected cell visit count `B := max_{i, j ∈ Fin L} b_{ij}` of `net`. -/
noncomputable def maxExpectedVisits (net : RingNetwork L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin L × Fin L ↦ b net p.1 p.2)

/-- Unfolding identity for `maxExpectedVisits`. -/
theorem maxExpectedVisits_def (net : RingNetwork L) :
    maxExpectedVisits net =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin L × Fin L ↦ b net p.1 p.2) := by rfl

/-- Every expected visit count `b net i j` is bounded above by `maxExpectedVisits net`. -/
theorem b_le_maxExpectedVisits (net : RingNetwork L) (i j : Fin L) :
    b net i j ≤ maxExpectedVisits net :=
  Finset.le_sup' (fun p : Fin L × Fin L ↦ b net p.1 p.2) (Finset.mem_univ (i, j))

/-- `maxExpectedVisits net` is nonnegative. -/
theorem maxExpectedVisits_nonneg (net : RingNetwork L) : 0 ≤ maxExpectedVisits net :=
  (b_nonneg net 0 0).trans (b_le_maxExpectedVisits net 0 0)

/-- Explicit draining horizon `δ := (1 + B) / (1 - ρ̄)` for the fluid model. -/
noncomputable def fluidDrainHorizon (net : RingNetwork L) : ℝ :=
  (1 + maxExpectedVisits net) / (1 - maxStationLoad net)

/-- Unfolding identity for `fluidDrainHorizon`. -/
theorem fluidDrainHorizon_def (net : RingNetwork L) :
    fluidDrainHorizon net = (1 + maxExpectedVisits net) / (1 - maxStationLoad net) := by rfl

/-- For any fluid model solution `(Q̄, T̄)` and `t ≥ 0`, `‖Q̄(t)‖ = ∑_{j : Fin L} Q̄_{j0}(t)`. -/
theorem IsFluidModelSolution.classL1Norm_eq_sum_zero {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {t : ℝ} (ht : 0 ≤ t) :
    classL1Norm (Qbar t) = ∑ j : Fin L, Qbar t (j, 0) := by
  rw [classL1Norm_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_succ, abs_of_nonneg (hsol.Qbar_nonneg t ht (j, 0))]
  have h0 : ∑ l : Fin L, |Qbar t (j, l.succ)| = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hsol.Qbar_succ_eq_zero t ht j l]
  rw [h0, add_zero]

/-- Upper bound `R̄_i(t) ≤ (1 + B) ‖Q̄(t)‖` on residual work in terms of total fluid mass. -/
theorem IsFluidModelSolution.residualWork_le_one_add_maxExpectedVisits_mul_norm
    {net : RingNetwork L} {Qbar Tbar : ℝ → NetworkClass L → ℝ}
    (hsol : IsFluidModelSolution net Qbar Tbar) {t : ℝ} (ht : 0 ≤ t) (i : Fin L) :
    residualWork net Qbar t i ≤ (1 + maxExpectedVisits net) * classL1Norm (Qbar t) := by
  rw [hsol.residualWork_eq ht i, hsol.classL1Norm_eq_sum_zero ht]
  have hqi : Qbar t (i, 0) ≤ ∑ j : Fin L, Qbar t (j, 0) :=
    Finset.single_le_sum (fun j _ ↦ hsol.Qbar_nonneg t ht (j, 0)) (Finset.mem_univ i)
  have hsum : ∑ j : Fin L, b net i j * Qbar t (j, 0) ≤
      maxExpectedVisits net * ∑ j : Fin L, Qbar t (j, 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (b_le_maxExpectedVisits net i j) (hsol.Qbar_nonneg t ht (j, 0))
  linarith

/-- **Supercritical linear growth of total fluid mass**: if `1 < ρ_i` at some station `i`, then
there exists a positive rate `c > 0` depending only on `net` and `i` such that every fluid model
solution `(Q̄, T̄)` satisfies `c * t ≤ ‖Q̄(t)‖` for all `t ≥ 0`. -/
theorem linear_growth_classL1Norm_of_one_lt_stationLoad {net : RingNetwork L} {i : Fin L}
    (hi : 1 < stationLoad net i) :
    ∃ c > 0, ∀ Qbar Tbar : ℝ → NetworkClass L → ℝ,
      IsFluidModelSolution net Qbar Tbar → ∀ t ≥ 0, c * t ≤ classL1Norm (Qbar t) := by
  let denom : ℝ := 1 + maxExpectedVisits net
  have hdenom_pos : 0 < denom := by linarith [maxExpectedVisits_nonneg net]
  refine ⟨(stationLoad net i - 1) / denom, div_pos (sub_pos.mpr hi) hdenom_pos,
    fun Qbar Tbar hsol t ht ↦ ?_⟩
  have hR0 : 0 ≤ residualWork net Qbar 0 i :=
    residualWork_nonneg net (hsol.Qbar_nonneg 0 le_rfl) i
  have hlow := le_residualWork_of_FluidModelSolution hsol ht i
  have hup := hsol.residualWork_le_one_add_maxExpectedVisits_mul_norm ht i
  rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
  dsimp [denom]; linarith

private lemma continuousOn_Ici_of_one_lipschitz {g : ℝ → ℝ}
    (hg : ∀ s ≥ 0, ∀ t ≥ 0, |g t - g s| ≤ |t - s|) :
    ContinuousOn g (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact (hg x hx y hy).trans_lt hxy

/-- **Work-conserving linear decay of residual work** on `(s, t)`: if `0 ≤ s ≤ t` and
`Q̄_{i0}(y) > 0` for all `y ∈ (s, t)`, then `Ī_i(s) = Ī_i(t)` and
`R̄_i(s) - R̄_i(t) = (1 - ρ_i) (t - s)`. -/
theorem IsFluidModelSolution.residualWork_sub_eq_of_pos {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin L)
    (hpos : ∀ y ∈ Ioo s t, 0 < Qbar y (i, 0)) :
    residualWork net Qbar s i - residualWork net Qbar t i =
      (1 - stationLoad net i) * (t - s) := by
  have ht : 0 ≤ t := hs.trans hst
  let μ := (stieltjesOfMonotoneContinuous (fun u ↦ fluidIdleTime Tbar (max 0 u) i)
    (hsol.monotone_fluidIdleTime_max i) (hsol.continuous_fluidIdleTime_max i)).measure
  have hQcont : ContinuousOn (fun y ↦ Qbar y (i, 0)) (Icc 0 t) :=
    (continuousOn_Ici_of_one_lipschitz fun u hu v hv ↦
      hsol.Qbar_lipschitz u hu v hv (i, 0)).mono Icc_subset_Ici_self
  have hInt0 : IntegrableOn (fun y ↦ Qbar y (i, 0)) (Ioc 0 t) μ :=
    (hQcont.integrableOn_Icc (μ := μ)).mono_set Ioc_subset_Icc_self
  have hle0 : ∫ y in Ioc s t, Qbar y (i, 0) ∂μ ≤ 0 := by
    rw [← hsol.setIntegral_Ioc_eq_zero t i]
    exact setIntegral_mono_set hInt0
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ hsol.Qbar_nonneg y hy.1.le (i, 0))
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc hs le_rfl hx)
  have heq0 : ∫ y in Ioc s t, Qbar y (i, 0) ∂μ = 0 :=
    le_antisymm hle0 (setIntegral_stieltjesOfMonotoneContinuous_Ioc_nonneg
      (hsol.monotone_fluidIdleTime_max i) (hsol.continuous_fluidIdleTime_max i)
      fun y hy ↦ (hpos y hy).le)
  have hIs_It := (setIntegral_stieltjesOfMonotoneContinuous_Ioc_eq_zero_iff
    (hsol.monotone_fluidIdleTime_max i) (hsol.continuous_fluidIdleTime_max i) hst
    (hInt0.mono_set (Ioc_subset_Ioc hs le_rfl)) hpos).mp heq0
  rw [max_eq_right hs, max_eq_right ht] at hIs_It
  rw [hsol.residualWork_evolution hs i, hsol.residualWork_evolution ht i, hIs_It]; ring

/-- **Work-conserving linear decay of residual work** on `(s, t]`: if `0 ≤ s ≤ t` and
`Q̄_{i0}(y) > 0` for all `y ∈ (s, t]`, then `R̄_i(s) - R̄_i(t) = (1 - ρ_i) (t - s)`. -/
theorem IsFluidModelSolution.residualWork_sub_eq_of_pos_Ioc {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i : Fin L)
    (hpos : ∀ y ∈ Ioc s t, 0 < Qbar y (i, 0)) :
    residualWork net Qbar s i - residualWork net Qbar t i =
      (1 - stationLoad net i) * (t - s) :=
  hsol.residualWork_sub_eq_of_pos hs hst i fun y hy ↦ hpos y (Ioo_subset_Ioc_self hy)

private lemma exists_zero_or_origin_before {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {t_hi : ℝ} (ht_pos : 0 < t_hi) (i : Fin L) (hpos : 0 < Qbar t_hi (i, 0)) :
    ∃ t_lo : ℝ, 0 ≤ t_lo ∧ t_lo < t_hi ∧ (t_lo = 0 ∨ Qbar t_lo (i, 0) = 0) ∧
      ∀ y ∈ Ioc t_lo t_hi, 0 < Qbar y (i, 0) := by
  let S : Set ℝ := {s ∈ Icc 0 t_hi | s = 0 ∨ Qbar s (i, 0) = 0}
  have hcont : ContinuousOn (fun s ↦ Qbar s (i, 0)) (Icc 0 t_hi) :=
    (continuousOn_Ici_of_one_lipschitz fun u hu v hv ↦
      hsol.Qbar_lipschitz u hu v hv (i, 0)).mono Icc_subset_Ici_self
  have hS_eq : S = {0} ∪ (Icc 0 t_hi ∩ (fun s ↦ Qbar s (i, 0)) ⁻¹' {0}) := by
    ext s; simp only [S, mem_ofPred_eq, mem_union, mem_singleton_iff, mem_inter_iff, mem_Icc,
      mem_preimage]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.imp_right fun h ↦ ⟨h1, h⟩,
      fun h ↦ h.elim (fun h0 ↦ ⟨h0.symm ▸ ⟨le_rfl, ht_pos.le⟩, Or.inl h0⟩)
        fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
  have hS_closed : IsClosed S := hS_eq ▸ isClosed_singleton.union
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hS_bdd : BddAbove S := ⟨t_hi, fun _ hs ↦ hs.1.2⟩
  have hm := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht_pos.le⟩, Or.inl rfl⟩ hS_bdd
  refine ⟨sSup S, hm.1.1, lt_of_le_of_ne hm.1.2 fun heq ↦ ?_, hm.2, fun y hy ↦ ?_⟩
  · rcases hm.2 with h0 | hq
    · exact ht_pos.ne' (heq.symm.trans h0)
    · rw [heq] at hq; exact hpos.ne' hq
  · have hy_not : y ∉ S := fun h ↦ hy.1.not_ge (le_csSup hS_bdd h)
    have hy_icc : y ∈ Icc 0 t_hi := ⟨hm.1.1.trans hy.1.le, hy.2⟩
    exact lt_of_le_of_ne (hsol.Qbar_nonneg y hy_icc.1 (i, 0))
      (Ne.symm fun hq ↦ hy_not ⟨hy_icc, Or.inr hq⟩)

private lemma exists_queue_ge_tau {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    {eps t : ℝ} (ht : 0 ≤ t) (i : Fin L) (hR : eps ≤ residualWork net Qbar t i) :
    ∃ j : Fin L, eps / (1 + (L : ℝ) * maxExpectedVisits net) ≤ Qbar t (j, 0) := by
  let B := maxExpectedVisits net
  have hB_nn : 0 ≤ B := maxExpectedVisits_nonneg net
  let tau : ℝ := eps / (1 + (L : ℝ) * B)
  by_contra hnone; push Not at hnone
  have hsum_le : ∑ j : Fin L, b net i j * Qbar t (j, 0) ≤ (L : ℝ) * B * tau :=
    calc ∑ j : Fin L, b net i j * Qbar t (j, 0)
        ≤ ∑ _j : Fin L, B * tau := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (b_le_maxExpectedVisits net i j) (hnone j).le
            (hsol.Qbar_nonneg t ht (j, 0)) hB_nn
      _ = (L : ℝ) * B * tau := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have heps_eq : tau + (L : ℝ) * B * tau = eps := by
    have hpos : (0 : ℝ) < 1 + (L : ℝ) * B := by positivity
    dsimp [tau]; field_simp [hpos.ne']
  have hR_lt : residualWork net Qbar t i < eps := by
    rw [hsol.residualWork_eq ht i]; linarith [hnone i]
  linarith

private lemma ring_drain_induction {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    (hrho_lt : maxStationLoad net < 1) {eps tau : ℝ} (htau_pos : 0 < tau)
    (hstep_tau : ∀ t i, 0 ≤ t → eps ≤ residualWork net Qbar t i → ∃ j, tau ≤ Qbar t (j, 0))
    (t₀ : ℝ) :
    ∀ N : ℕ, ∀ t' : ℝ, ∀ i' : Fin L,
      0 ≤ t' → t' ≤ t₀ → t' ≤ (N : ℝ) * tau → (t' = 0 ∨ Qbar t' (i', 0) = 0) →
      eps + (1 - maxStationLoad net) * (t₀ - t') ≤ residualWork net Qbar t' i' →
      ∃ i_fin : Fin L, eps + (1 - maxStationLoad net) * t₀ ≤ residualWork net Qbar 0 i_fin := by
  classical
  intro N
  induction N with
  | zero =>
    intro t' i' ht' _ ht'0 _ hR
    have heq0 : t' = 0 := by simp only [Nat.cast_zero, zero_mul] at ht'0; linarith
    subst heq0; exact ⟨i', by simpa using hR⟩
  | succ N ih =>
    intro t' i' ht' ht'0 ht'N hq0 hR
    by_cases hleN : t' ≤ (N : ℝ) * tau
    · exact ih t' i' ht' ht'0 hleN hq0 hR
    · have ht'_pos : 0 < t' := lt_of_le_of_lt (by positivity) (not_le.mp hleN)
      obtain ⟨j, hj_tau⟩ := hstep_tau t' i' ht' (by
        have hnn : 0 ≤ (1 - maxStationLoad net) * (t₀ - t') :=
          mul_nonneg (sub_nonneg.mpr hrho_lt.le) (sub_nonneg.mpr ht'0)
        linarith)
      have hj_pos (s : ℝ) (hs_lo : (N : ℝ) * tau < s) (hs_hi : s ≤ t') : 0 < Qbar s (j, 0) := by
        have hlip := hsol.Qbar_lipschitz t' ht' s
          ((by positivity : (0 : ℝ) ≤ (N : ℝ) * tau).trans hs_lo.le) (j, 0)
        have hsub : t' - s < tau := by
          have : t' ≤ (N : ℝ) * tau + tau := by simpa [Nat.cast_succ, add_mul, one_mul] using ht'N
          linarith
        have habs : |Qbar s (j, 0) - Qbar t' (j, 0)| < tau := hlip.trans_lt (by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_hi)]; exact hsub)
        linarith [(abs_lt.mp habs).1]
      have inner : ∀ d : ℕ, ∀ t_cur : ℝ, ∀ i_cur : Fin L,
          (N : ℝ) * tau < t_cur → t_cur ≤ t' → (i_cur - j : Fin L).val = d →
          Qbar t_cur (i_cur, 0) = 0 →
          eps + (1 - maxStationLoad net) * (t₀ - t_cur) ≤ residualWork net Qbar t_cur i_cur →
          ∃ i_fin : Fin L,
            eps + (1 - maxStationLoad net) * t₀ ≤ residualWork net Qbar 0 i_fin := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih_d =>
          intro t_cur i_cur htc_lo htc_hi hd_eq hqi_cur hR_cur
          have htc_pos : 0 < t_cur := lt_of_le_of_lt (by positivity) htc_lo
          have hj_tc : 0 < Qbar t_cur (j, 0) := hj_pos t_cur htc_lo htc_hi
          have hex_pos : ∃ m : ℕ, 0 < Qbar t_cur (i_cur - (m : Fin L), 0) :=
            ⟨(i_cur - j).val, by simpa [Fin.cast_val_eq_self] using hj_tc⟩
          let m := Nat.find hex_pos
          have hm_pos : 0 < m := by
            by_contra h0; have hm0 : m = 0 := by omega
            have hspec := Nat.find_spec hex_pos
            change 0 < Qbar t_cur (i_cur - (m : Fin L), 0) at hspec
            rw [hm0, Nat.cast_zero, sub_zero, hqi_cur] at hspec; exact lt_irrefl 0 hspec
          have hm_le : m ≤ d := hd_eq ▸ Nat.find_min' hex_pos (m := (i_cur - j).val)
            (by simpa [Fin.cast_val_eq_self] using hj_tc)
          let i_next : Fin L := i_cur - (m : Fin L)
          have hR_next : residualWork net Qbar t_cur i_cur ≤
              residualWork net Qbar t_cur i_next := by
            have hind (r : ℕ) (hr : r ≤ m) :
                residualWork net Qbar t_cur i_cur ≤
                  residualWork net Qbar t_cur (i_cur - (r : Fin L)) := by
              induction r with
              | zero => simp
              | succ r ih_r =>
                have hq0_r : Qbar t_cur (i_cur - (r : Fin L), 0) = 0 := le_antisymm
                  (not_lt.mp (Nat.find_min hex_pos (Nat.lt_of_succ_le hr)))
                  (hsol.Qbar_nonneg t_cur htc_pos.le _)
                have hsub1 : (i_cur - (r : Fin L)) - 1 = i_cur - ((r + 1 : ℕ) : Fin L) := by
                  rw [Nat.cast_add, Nat.cast_one]; abel
                exact (ih_r (Nat.le_of_succ_le hr)).trans
                  (hsub1 ▸ circularity_bound_residualWork hsol htc_pos.le
                    (i_cur - (r : Fin L)) hq0_r)
            exact hind m le_rfl
          obtain ⟨t_next, htn0, htn_lt, htn_mem, hpos_Ioc⟩ :=
            exists_zero_or_origin_before hsol htc_pos i_next (Nat.find_spec hex_pos)
          have hdecay := hsol.residualWork_sub_eq_of_pos_Ioc htn0 htn_lt.le i_next hpos_Ioc
          have hR_next' : eps + (1 - maxStationLoad net) * (t₀ - t_next) ≤
              residualWork net Qbar t_next i_next := by
            have h1 : (1 - maxStationLoad net) * (t_cur - t_next) ≤
                (1 - stationLoad net i_next) * (t_cur - t_next) :=
              mul_le_mul_of_nonneg_right
                (sub_le_sub_left (stationLoad_le_maxStationLoad net i_next) 1)
                (sub_nonneg.mpr htn_lt.le)
            linarith [hR_cur, hR_next, hdecay]
          by_cases htn_leN : t_next ≤ (N : ℝ) * tau
          · exact ih t_next i_next htn0 (htn_lt.le.trans (htc_hi.trans ht'0))
              htn_leN htn_mem hR_next'
          · have htn_pos : 0 < t_next := lt_of_le_of_lt (by positivity) (not_le.mp htn_leN)
            have hd_next : (i_next - j : Fin L).val < d := by
              have hltL : d < L := hd_eq ▸ Fin.isLt _
              have hval : (i_next - j : Fin L).val = d - m := by
                have hsub : i_next - j = (i_cur - j) - (m : Fin L) := by dsimp [i_next]; abel
                rw [hsub, Fin.val_sub, hd_eq, Fin.val_natCast,
                  Nat.mod_eq_of_lt (hm_le.trans_lt hltL),
                  show L - m + d = L + (d - m) by omega, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (by omega)]
              rw [hval]; omega
            exact ih_d (i_next - j).val hd_next t_next i_next (not_le.mp htn_leN)
              (htn_lt.le.trans htc_hi) rfl (htn_mem.resolve_left htn_pos.ne') hR_next'
      exact inner (i' - j).val t' i' (not_le.mp hleN) le_rfl rfl
        (hq0.resolve_left ht'_pos.ne') hR

/-- **Initial residual work lower bound**: if `∀ i, ρ_i < 1` and a fluid model solution `(Q̄, T̄)`
has `Q̄_{i₀, 0}(t₀) > 0` at `t₀ > 0`, then `Q̄_{i₀, 0}(t₀) + (1 - ρ̄) t₀ ≤ R̄_i(0)` for some `i`. -/
theorem IsFluidModelSolution.exists_residualWork_zero_ge {net : RingNetwork L}
    {Qbar Tbar : ℝ → NetworkClass L → ℝ} (hsol : IsFluidModelSolution net Qbar Tbar)
    (hrho : ∀ i : Fin L, stationLoad net i < 1) {t₀ : ℝ} (ht₀ : 0 < t₀) (i₀ : Fin L)
    (hpos : 0 < Qbar t₀ (i₀, 0)) :
    ∃ i : Fin L, Qbar t₀ (i₀, 0) + (1 - maxStationLoad net) * t₀ ≤ residualWork net Qbar 0 i := by
  have hrho_lt : maxStationLoad net < 1 := (maxStationLoad_lt_one_iff net).mpr hrho
  let eps : ℝ := Qbar t₀ (i₀, 0)
  let tau : ℝ := eps / (1 + (L : ℝ) * maxExpectedVisits net)
  have hB_nn : 0 ≤ maxExpectedVisits net := maxExpectedVisits_nonneg net
  have htau_pos : 0 < tau := div_pos hpos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (t₀ / tau)
  have ht₀N : t₀ ≤ (N : ℝ) * tau := ((div_lt_iff₀ htau_pos).mp hN).le
  obtain ⟨t₁, ht₁0, ht₁_lt, ht₁_mem, hpos_Ioc⟩ := exists_zero_or_origin_before hsol ht₀ i₀ hpos
  have hdecay := hsol.residualWork_sub_eq_of_pos_Ioc ht₁0 ht₁_lt.le i₀ hpos_Ioc
  have hR_t₀ : eps ≤ residualWork net Qbar t₀ i₀ := by
    rw [hsol.residualWork_eq ht₀.le i₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (b_nonneg net i₀ j) (hsol.Qbar_nonneg t₀ ht₀.le (j, 0)))
  have hR₁ : eps + (1 - maxStationLoad net) * (t₀ - t₁) ≤ residualWork net Qbar t₁ i₀ := by
    have h1 := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (stationLoad_le_maxStationLoad net i₀) 1) (sub_nonneg.mpr ht₁_lt.le)
    linarith
  exact ring_drain_induction hsol hrho_lt htau_pos
    (fun t i ht hR ↦ exists_queue_ge_tau hsol ht i hR)
    t₀ N t₁ i₀ ht₁0 ht₁_lt.le (ht₁_lt.le.trans ht₀N) ht₁_mem hR₁

/-- **Explicit-horizon fluid model stability**: if `∀ i : Fin L, stationLoad net i < 1`, then
`fluidDrainHorizon net = (1 + max_{i,j} b_{ij}) / (1 - max_i ρ_i) > 0` and every fluid model
solution `(Q̄, T̄)` with `‖Q̄(0)‖ = 1` satisfies `Q̄(t) = 0` for all `t ≥ fluidDrainHorizon net`. -/
theorem stability_fluid_limit_model_explicit {net : RingNetwork L}
    (hrho : ∀ i : Fin L, stationLoad net i < 1) :
    0 < fluidDrainHorizon net ∧
      ∀ Qbar Tbar : ℝ → NetworkClass L → ℝ, IsFluidModelSolution net Qbar Tbar →
        classL1Norm (Qbar 0) = 1 → ∀ t ≥ fluidDrainHorizon net, Qbar t = 0 := by
  have hrho_lt : maxStationLoad net < 1 := (maxStationLoad_lt_one_iff net).mpr hrho
  have hB_nn : 0 ≤ maxExpectedVisits net := maxExpectedVisits_nonneg net
  have hδ_pos : 0 < fluidDrainHorizon net := by
    rw [fluidDrainHorizon_def]; exact div_pos (by linarith) (sub_pos.mpr hrho_lt)
  refine ⟨hδ_pos, fun Qbar Tbar hsol hinit t₀ ht₀ ↦ ?_⟩
  have ht₀_pos : 0 < t₀ := hδ_pos.trans_le ht₀
  funext c; rcases c with ⟨i₀, col⟩
  induction col using Fin.cases with
  | zero =>
    by_contra hne
    have hpos := lt_of_le_of_ne (hsol.Qbar_nonneg t₀ ht₀_pos.le (i₀, 0)) (Ne.symm hne)
    obtain ⟨i_fin, hi_fin⟩ := hsol.exists_residualWork_zero_ge hrho ht₀_pos i₀ hpos
    have hR0_le : residualWork net Qbar 0 i_fin ≤ 1 + maxExpectedVisits net := by
      simpa only [hinit, mul_one] using
        hsol.residualWork_le_one_add_maxExpectedVisits_mul_norm (t := 0) le_rfl i_fin
    have hmul_ge : 1 + maxExpectedVisits net ≤ (1 - maxStationLoad net) * t₀ :=
      calc 1 + maxExpectedVisits net = (1 - maxStationLoad net) * fluidDrainHorizon net := by
            rw [fluidDrainHorizon_def]; field_simp [(sub_pos.mpr hrho_lt).ne']
        _ ≤ (1 - maxStationLoad net) * t₀ :=
            mul_le_mul_of_nonneg_left ht₀ (sub_nonneg.mpr hrho_lt.le)
    linarith
  | succ j => exact hsol.Qbar_succ_eq_zero t₀ ht₀_pos.le i₀ j

/-- **Stability of the fluid model**: if `ρ_i < 1` (`stationLoad net i < 1`) for every station
`i : Fin L`, then the fluid model of `net` is stable (`IsFluidStable net`). -/
theorem stability_fluid_limit_model {net : RingNetwork L}
    (hrho : ∀ i : Fin L, stationLoad net i < 1) : IsFluidStable net := by
  obtain ⟨hδ, hdrain⟩ := stability_fluid_limit_model_explicit hrho
  exact isFluidStable_iff net |>.mpr ⟨fluidDrainHorizon net, hδ, hdrain⟩

end FluidStabilityProof

end Papers.arxiv_2206_07006
