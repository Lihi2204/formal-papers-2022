module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Salomón Rebollo-Perdomo,
   "Discrete and continuous dynamics of real $3$-dimensional nilpotent polynomial vector
   fields", arXiv:2209.06986v1, https://arxiv.org/abs/2209.06986v1, DOI:
   https://doi.org/10.1007/s00013-024-02085-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06986.Discrete

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence of a 5-Cycle for Linear `P₁` (Remark 3.2)

This file formalizes Remark 3.2 of Castañeda and Rebollo-Perdomo (`arXiv:2209.06986`): when
`deg P₁ = 1` and `deg A₁ = 2` (so `a₁₂ ≠ 0` and `d₂ = 1`), the twice-conjugated discrete system
`S.Hdisc` and the original discrete system `S.F` each admit a real `5`-cycle (a point of minimal
period `5`).

We prove the existence of a non-constant real `5`-cycle of the normalized recurrence
`u (i + 2) = (u i - u (i + 1)) ^ 2` (`i : Fin 5`) via a rigorous Banach contraction argument on a
closed `ℓ∞` ball of radius `1 / 200` around a rational approximate cycle, and then lift the cycle
to `S.Hdisc` and `S.F` via affine rescaling and the polynomial automorphism `Ψ ∘ Ψ₂`.

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2209_06986

open Polynomial Filter Topology Set

public section

noncomputable section

private theorem eval_of_natDegree_eq_one {P : Polynomial ℝ} (h : P.natDegree = 1) (s : ℝ) :
    P.eval s = P.leadingCoeff * s + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, h, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Polynomial.leadingCoeff, h]
  ring

private theorem minimalPeriod_conj {α β : Type*} {f : α → α} {g : β → β}
    (e : α → β) (eInv : β → α) (hl : ∀ x, eInv (e x) = x)
    (hconj : ∀ x, g (e x) = e (f x)) (x : α) :
    Function.minimalPeriod g (e x) = Function.minimalPeriod f x := by
  have hiter : ∀ n, g^[n] (e x) = e (f^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]
  have hper : ∀ n, Function.IsPeriodicPt g n (e x) ↔ Function.IsPeriodicPt f n x := by
    intro n
    change g^[n] (e x) = e x ↔ f^[n] x = x
    rw [hiter n]
    exact ⟨fun h => by simpa [hl] using congrArg eInv h, fun h => congrArg e h⟩
  classical
  simp only [Function.minimalPeriod]
  have heq : (e x ∈ Function.periodicPts g) ↔ (x ∈ Function.periodicPts f) := by
    simp [Function.mem_periodicPts, hper]
  by_cases hx : x ∈ Function.periodicPts f
  · have hgx : e x ∈ Function.periodicPts g := heq.mpr hx
    simp only [hx, hgx, ↓reduceDIte]
    congr 1
    ext n
    simp [hper]
  · have hgx : e x ∉ Function.periodicPts g := fun h => hx (heq.mp h)
    simp [hx, hgx]

/-! ### Contraction proof of a normalized real 5-cycle -/

/-- The residual map `G(u)_i = u_{i+2} - (u_i - u_{i+1})²` on `ℝ⁵` (`Fin 5 → ℝ`). -/
private def fiveCycleMap (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => u (i + 2) - (u i - u (i + 1)) ^ 2

/-- Rational approximate `5`-cycle in `ℝ⁵`. -/
private def u₀ : Fin 5 → ℝ :=
  ![407 / 200, 457 / 1000, 249 / 100, 4137 / 1000, 271 / 100]

/-- Rational approximate inverse of the Jacobian of `fiveCycleMap` at `u₀`. -/
private def approxInvJ : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![11 / 20, -37 / 50, -27 / 25, 99 / 100, 129 / 100],
    ![59 / 100, -43 / 100, -7 / 10, 33 / 50, 22 / 25],
    ![87 / 100, -1, -119 / 100, 103 / 100, 129 / 100],
    ![117 / 100, -33 / 25, -99 / 50, 147 / 100, 33 / 20],
    ![49 / 50, -53 / 50, -8 / 5, 37 / 25, 6 / 5]]

/-- Exact Jacobian of `fiveCycleMap` at `u₀`. -/
private def jacU₀ : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    (if j = i + 2 then (1 : ℝ) else 0) -
      2 * (u₀ i - u₀ (i + 1)) *
        ((if j = i then (1 : ℝ) else 0) - (if j = i + 1 then (1 : ℝ) else 0))

/-- Quasi-Newton map `T(u) = u - approxInvJ * fiveCycleMap(u)`. -/
private def newtonMap (u : Fin 5 → ℝ) : Fin 5 → ℝ :=
  u - approxInvJ.mulVec (fiveCycleMap u)

/-- Quadratic remainder in `fiveCycleMap u - fiveCycleMap v = jacU₀ * (u - v) - rem u v`. -/
private def quadRem (u v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i =>
    ((u i - u₀ i) + (v i - u₀ i) - (u (i + 1) - u₀ (i + 1)) - (v (i + 1) - u₀ (i + 1))) *
      ((u i - v i) - (u (i + 1) - v (i + 1)))

private theorem norm_mulVec_le {M : Matrix (Fin 5) (Fin 5) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i : Fin 5, ∑ j : Fin 5, |M i j| ≤ C) (w : Fin 5 → ℝ) :
    ‖M.mulVec w‖ ≤ C * ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg w))]
  intro i
  calc ‖M.mulVec w i‖ = |∑ j : Fin 5, M i j * w j| := by
        simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 5, |M i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 5, |M i j| * |w j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin 5, |M i j| * ‖w‖ := by
        gcongr with j
        exact norm_le_pi_norm w j
    _ = (∑ j : Fin 5, |M i j|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖w‖ := by
        gcongr
        exact hM i

private theorem jacU₀_mulVec (w : Fin 5 → ℝ) (i : Fin 5) :
    jacU₀.mulVec w i = w (i + 2) - 2 * (u₀ i - u₀ (i + 1)) * (w i - w (i + 1)) := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, jacU₀] <;> ring

private theorem fiveCycleMap_sub (u v : Fin 5 → ℝ) :
    fiveCycleMap u - fiveCycleMap v = jacU₀.mulVec (u - v) - quadRem u v := by
  ext i
  change fiveCycleMap u i - fiveCycleMap v i = jacU₀.mulVec (u - v) i - quadRem u v i
  rw [jacU₀_mulVec]
  simp only [fiveCycleMap, quadRem, Pi.sub_apply]
  ring

private theorem newtonMap_sub (u v : Fin 5 → ℝ) :
    newtonMap u - newtonMap v =
      (1 - approxInvJ * jacU₀).mulVec (u - v) + approxInvJ.mulVec (quadRem u v) := by
  simp only [newtonMap]
  have h1 : (u - approxInvJ.mulVec (fiveCycleMap u)) - (v - approxInvJ.mulVec (fiveCycleMap v)) =
      (u - v) - approxInvJ.mulVec (fiveCycleMap u - fiveCycleMap v) := by
    rw [Matrix.mulVec_sub]
    abel
  rw [h1, fiveCycleMap_sub, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  abel

private theorem norm_approxInvJ_mulVec (w : Fin 5 → ℝ) :
    ‖approxInvJ.mulVec w‖ ≤ 8 * ‖w‖ := by
  refine norm_mulVec_le (by norm_num) (fun i => ?_) w
  fin_cases i <;> simp [approxInvJ, Fin.sum_univ_five] <;> norm_num

private theorem norm_one_sub_AJ_mulVec (w : Fin 5 → ℝ) :
    ‖(1 - approxInvJ * jacU₀).mulVec w‖ ≤ (11 / 100 : ℝ) * ‖w‖ := by
  refine norm_mulVec_le (by norm_num) (fun i => ?_) w
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> simp [approxInvJ, jacU₀, u₀] <;> norm_num

private theorem norm_one_sub_JA_mulVec (w : Fin 5 → ℝ) :
    ‖(1 - jacU₀ * approxInvJ).mulVec w‖ ≤ (1 / 10 : ℝ) * ‖w‖ := by
  refine norm_mulVec_le (by norm_num) (fun i => ?_) w
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> simp [approxInvJ, jacU₀, u₀] <;> norm_num

private theorem approxInvJ_mulVec_eq_zero {v : Fin 5 → ℝ} (hv : approxInvJ.mulVec v = 0) :
    v = 0 := by
  have hdecomp : v = (1 - jacU₀ * approxInvJ).mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      sub_zero]
  have hle : ‖v‖ ≤ (1 / 10 : ℝ) * ‖v‖ := by
    simpa only [← hdecomp] using norm_one_sub_JA_mulVec v
  have h0 : ‖v‖ ≤ 0 := by linarith
  exact norm_le_zero_iff.mp h0

private theorem norm_quadRem_le {u v : Fin 5 → ℝ}
    (hu : u ∈ Metric.closedBall u₀ (1 / 200)) (hv : v ∈ Metric.closedBall u₀ (1 / 200)) :
    ‖quadRem u v‖ ≤ (1 / 25 : ℝ) * ‖u - v‖ := by
  have hu' : ‖u - u₀‖ ≤ 1 / 200 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have hv' : ‖v - u₀‖ ≤ 1 / 200 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
  intro i
  have h1 : |u i - u₀ i| ≤ 1 / 200 := (norm_le_pi_norm (u - u₀) i).trans hu'
  have h2 : |v i - u₀ i| ≤ 1 / 200 := (norm_le_pi_norm (v - u₀) i).trans hv'
  have h3 : |u (i + 1) - u₀ (i + 1)| ≤ 1 / 200 := (norm_le_pi_norm (u - u₀) (i + 1)).trans hu'
  have h4 : |v (i + 1) - u₀ (i + 1)| ≤ 1 / 200 := (norm_le_pi_norm (v - u₀) (i + 1)).trans hv'
  have h5 : |u i - v i| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) i
  have h6 : |u (i + 1) - v (i + 1)| ≤ ‖u - v‖ := norm_le_pi_norm (u - v) (i + 1)
  have hfac1 :
      |(u i - u₀ i) + (v i - u₀ i) - (u (i + 1) - u₀ (i + 1)) - (v (i + 1) - u₀ (i + 1))| ≤
        1 / 50 := by
    have ha := abs_sub ((u i - u₀ i) + (v i - u₀ i) - (u (i + 1) - u₀ (i + 1)))
      (v (i + 1) - u₀ (i + 1))
    have hb := abs_sub ((u i - u₀ i) + (v i - u₀ i)) (u (i + 1) - u₀ (i + 1))
    have hc := abs_add_le (u i - u₀ i) (v i - u₀ i)
    linarith
  have hfac2 : |(u i - v i) - (u (i + 1) - v (i + 1))| ≤ 2 * ‖u - v‖ := by
    have hd := abs_sub (u i - v i) (u (i + 1) - v (i + 1))
    linarith
  change |quadRem u v i| ≤ (1 / 25 : ℝ) * ‖u - v‖
  simp only [quadRem, abs_mul]
  calc
    |(u i - u₀ i) + (v i - u₀ i) - (u (i + 1) - u₀ (i + 1)) - (v (i + 1) - u₀ (i + 1))| *
        |(u i - v i) - (u (i + 1) - v (i + 1))|
      ≤ (1 / 50 : ℝ) * (2 * ‖u - v‖) := by gcongr
    _ = (1 / 25 : ℝ) * ‖u - v‖ := by ring

private theorem norm_newtonMap_sub_le {u v : Fin 5 → ℝ}
    (hu : u ∈ Metric.closedBall u₀ (1 / 200)) (hv : v ∈ Metric.closedBall u₀ (1 / 200)) :
    ‖newtonMap u - newtonMap v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
  rw [newtonMap_sub]
  have h1 := norm_one_sub_AJ_mulVec (u - v)
  have h2 := (norm_approxInvJ_mulVec (quadRem u v)).trans
    (mul_le_mul_of_nonneg_left (norm_quadRem_le hu hv) (by norm_num))
  have htri := norm_add_le ((1 - approxInvJ * jacU₀).mulVec (u - v))
    (approxInvJ.mulVec (quadRem u v))
  have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
  linarith

private theorem norm_newtonMap_u₀_sub_u₀ :
    ‖newtonMap u₀ - u₀‖ ≤ (1 / 1000 : ℝ) := by
  have hsub : newtonMap u₀ - u₀ = -approxInvJ.mulVec (fiveCycleMap u₀) := by
    simp [newtonMap]
  rw [hsub, norm_neg, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, approxInvJ, fiveCycleMap, u₀,
      Real.norm_eq_abs] <;> norm_num

private theorem newtonMap_mapsTo :
    MapsTo newtonMap (Metric.closedBall u₀ (1 / 200)) (Metric.closedBall u₀ (1 / 200)) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hu₀ : u₀ ∈ Metric.closedBall u₀ (1 / 200) := Metric.mem_closedBall_self (by norm_num)
  have h1 : ‖newtonMap u - newtonMap u₀‖ ≤ (1 / 2 : ℝ) * ‖u - u₀‖ :=
    norm_newtonMap_sub_le hu hu₀
  have h2 : ‖u - u₀‖ ≤ 1 / 200 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  have h3 := norm_newtonMap_u₀_sub_u₀
  have htri : ‖newtonMap u - u₀‖ ≤ ‖newtonMap u - newtonMap u₀‖ + ‖newtonMap u₀ - u₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (newtonMap u - newtonMap u₀) (newtonMap u₀ - u₀)
  linarith

/-- There exists a non-constant real `5`-cycle `u : Fin 5 → ℝ` of the normalized recurrence
`u (i + 2) = (u i - u (i + 1)) ^ 2`. -/
theorem exists_normalized_five_cycle :
    ∃ u : Fin 5 → ℝ, (∀ i : Fin 5, u (i + 2) = (u i - u (i + 1)) ^ 2) ∧ u 0 ≠ u 1 := by
  set s : Set (Fin 5 → ℝ) := Metric.closedBall u₀ (1 / 200)
  have hsc : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hsf : MapsTo newtonMap s s := newtonMap_mapsTo
  have hK : ((1 / 2 : NNReal) : NNReal) < 1 := by norm_num
  have hlip : LipschitzWith (1 / 2 : NNReal) (hsf.restrict newtonMap s s) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change dist (newtonMap u.1) (newtonMap v.1) ≤ ((1 / 2 : NNReal) : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    simpa using norm_newtonMap_sub_le u.2 v.2
  have hcon : ContractingWith (1 / 2 : NNReal) (hsf.restrict newtonMap s s) := ⟨hK, hlip⟩
  have hu₀ : u₀ ∈ s := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨u, hus, hfix, _, _⟩ := hcon.exists_fixedPoint' hsc hsf hu₀ (edist_ne_top _ _)
  have hAzero : approxInvJ.mulVec (fiveCycleMap u) = 0 := by
    have hfix' : u - approxInvJ.mulVec (fiveCycleMap u) = u := hfix
    exact sub_eq_self.mp hfix'
  have hGzero : fiveCycleMap u = 0 := approxInvJ_mulVec_eq_zero hAzero
  refine ⟨u, fun i => ?_, ?_⟩
  · have hi : fiveCycleMap u i = 0 := congrFun hGzero i
    exact sub_eq_zero.mp hi
  · have hu' : ‖u - u₀‖ ≤ 1 / 200 := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hus
    have h0 : |u 0 - u₀ 0| ≤ 1 / 200 := (norm_le_pi_norm (u - u₀) 0).trans hu'
    have h1 : |u 1 - u₀ 1| ≤ 1 / 200 := (norm_le_pi_norm (u - u₀) 1).trans hu'
    have h0' : u 0 - u₀ 0 ≥ -(1 / 200 : ℝ) := (abs_le.mp h0).1
    have h1' : u 1 - u₀ 1 ≤ (1 / 200 : ℝ) := (abs_le.mp h1).2
    have hu0_val : u₀ 0 = 407 / 200 := rfl
    have hu1_val : u₀ 1 = 457 / 1000 := rfl
    intro heq
    linarith

/-! ### Lifting to `Hdisc` and `F` (Remark 3.2) -/

/-- When `deg P₁ = 1` and `deg A₁ = 2`, both the conjugated discrete system `S.Hdisc` and the
original discrete system `S.F` admit a real `5`-cycle. -/
theorem remark_3_2_five_cycle (S : NilpotentVectorField)
    (hP₁ : S.P₁.natDegree = 1) (hA₁ : S.A₁.natDegree = 2) :
    (∃ q₀ : Fin 3 → ℝ, Function.minimalPeriod S.Hdisc q₀ = 5) ∧
    (∃ p₀ : Fin 3 → ℝ, Function.minimalPeriod S.F p₀ = 5) := by
  have ha : S.a₁₂ ≠ 0 := S.natDegree_A₁_eq_two_iff.mp hA₁
  have hp1 : S.p₁ ≠ 0 := S.p₁_ne_zero
  set c : ℝ := S.a₁₂ * S.p₁ ^ 2
  have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hp1)
  have hP1eval : ∀ s : ℝ, S.P₁.eval s = S.p₁ * s + S.P₁.coeff 0 := fun s => by
    simpa [S.p₁_eq] using eval_of_natDegree_eq_one hP₁ s
  obtain ⟨u, hrec, hne⟩ := exists_normalized_five_cycle
  let z : Fin 5 → ℝ := fun i => S.nu + u i / c
  let q : Fin 5 → Fin 3 → ℝ := fun i => ![S.p₁ * (z (i + 4) - z i), z i, z (i + 1)]
  have hstep : ∀ i : Fin 5, S.Hdisc (q i) = q (i + 1) := by
    intro i
    ext k
    fin_cases k
    · change S.Hdisc (q i) 0 = q (i + 1) 0
      simp only [NilpotentVectorField.Hdisc_apply_zero, q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hi : i + 1 + 4 = i := by
        calc i + 1 + 4 = i + (1 + 4) := add_assoc i 1 4
          _ = i + 0 := rfl
          _ = i := add_zero i
      rw [hi, hP1eval, hP1eval]
      ring
    · change S.Hdisc (q i) 1 = q (i + 1) 1
      simp only [NilpotentVectorField.Hdisc_apply_one, q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · change S.Hdisc (q i) 2 = q (i + 1) 2
      simp only [NilpotentVectorField.Hdisc_apply_two, q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hi2 : i + 1 + 1 = i + 2 := add_assoc i 1 1
      rw [hi2, hP1eval, hP1eval]
      dsimp only [z]
      have hsq : S.a₁₂ * (S.p₁ * (S.nu + u i / c) + S.P₁.coeff 0 -
          (S.p₁ * (S.nu + u (i + 1) / c) + S.P₁.coeff 0)) ^ 2 + S.nu =
          S.nu + (u i - u (i + 1)) ^ 2 / c := by
        dsimp only [c]
        field_simp [ha, hp1]
        ring
      rw [hsq, ← hrec i]
  have hper5 : Function.IsPeriodicPt S.Hdisc 5 (q 0) := by
    change S.Hdisc (S.Hdisc (S.Hdisc (S.Hdisc (S.Hdisc (q 0))))) = q 0
    rw [hstep 0]
    change S.Hdisc (S.Hdisc (S.Hdisc (S.Hdisc (q 1)))) = q 0
    rw [hstep 1]
    change S.Hdisc (S.Hdisc (S.Hdisc (q 2))) = q 0
    rw [hstep 2]
    change S.Hdisc (S.Hdisc (q 3)) = q 0
    rw [hstep 3]
    change S.Hdisc (q 4) = q 0
    rw [hstep 4]
    rfl
  have hnotfix : S.Hdisc (q 0) ≠ q 0 := by
    intro hfix
    have h1 : S.Hdisc (q 0) 1 = q 0 1 := congrFun hfix 1
    have hz : z 1 = z 0 := by
      simpa only [NilpotentVectorField.Hdisc_apply_one, q, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_add] using h1
    dsimp only [z] at hz
    have hdiv : u 1 / c = u 0 / c := by linarith
    exact hne ((div_left_inj₀ hc).mp hdiv).symm
  have hminH : Function.minimalPeriod S.Hdisc (q 0) = 5 := by
    have hdvd : Function.minimalPeriod S.Hdisc (q 0) ∣ 5 := hper5.minimalPeriod_dvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
    · exfalso
      exact hnotfix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
    · exact h5
  refine ⟨⟨q 0, hminH⟩, ⟨S.Psi (S.Psi₂ (q 0)), ?_⟩⟩
  have hminF : Function.minimalPeriod S.F (S.Psi (S.Psi₂ (q 0))) =
      Function.minimalPeriod S.Hdisc (q 0) :=
    minimalPeriod_conj
      (fun x => S.Psi (S.Psi₂ x))
      (fun p => S.Psi₂Inv (S.PsiInv p))
      (fun x => by simp)
      (fun x => S.iterate_F_Psi_Psi₂ ha 1 x)
      (q 0)
  rw [hminF, hminH]

end

end

end Papers.arxiv_2209_06986
