module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, James D. Baeder,
   "Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion
   Equations", arXiv:2210.14075 (v1), https://arxiv.org/abs/2210.14075. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14075.LDirk3OneD

/-!
# Periodic Upwind Rusanov Resolvent and DIRK3/IE3 Stage Helpers

Internal `Fin N` circulant backward-Euler resolvent `beNInv` for the periodic upwind Rusanov
discretization `periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))`, exact stage
constructions for `dirk3Tableau` and `ieThreeTableau`, rational/integer lower and upper bounds via
`natConv`, and stage-3 coefficient bounds used by
`Papers.arxiv_2210_14075.globalTimeLimited_restart_and_order_reduction_witness`.
-/

public section

namespace Papers.arxiv_2210_14075

open NumericalAnalysis NumericalAnalysis.FiniteVolume

private lemma pNextH {N : ℕ} [NeZero N] (j k : Fin N) (h : (j.1 + 1) % N = k.1 := by decide) :
    periodicNext j = k := Fin.ext ((periodicNext_val j).trans h)

private lemma periodicPrev_eq_sub_one {N : ℕ} [NeZero N] (j : Fin N) : periodicPrev j = j - 1 := by
  ext; rw [periodicPrev_val, Fin.val_sub]
  rcases eq_or_ne N 1 with rfl | hN
  · simp [Fin.eq_zero j]
  · have h1 : 1 < N := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne N, hN⟩
    have hone : ((1 : Fin N) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt h1]
    rw [hone]; congr 1; omega

/-- Exact circulant backward-Euler resolvent `(I - c L)⁻¹ y` for the periodic unit-speed upwind
Rusanov operator `L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))`. -/
noncomputable def beNInv {N : ℕ} (c : ℝ) (y : Fin N → ℝ) (j : Fin N) : ℝ :=
  (∑ k : Fin N, (1 + c) ^ (N - 1 - k.1) * c ^ k.1 * y (j - k)) / ((1 + c) ^ N - c ^ N)

private lemma beNInv_denom_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    0 < (1 + c) ^ N - c ^ N :=
  sub_pos.mpr (pow_lt_pow_left₀ (by linarith) hc (NeZero.ne N))

private lemma beNInv_denom_eq_sum {N : ℕ} (c : ℝ) :
    (1 + c) ^ N - c ^ N = ∑ k : Fin N, (1 + c) ^ (N - 1 - k.1) * c ^ k.1 := by
  let S : ℕ → ℝ := fun k ↦ (1 + c) ^ (N - k) * c ^ k
  have htel : ∑ k ∈ Finset.range N, (S k - S (k + 1)) = S 0 - S N :=
    Finset.sum_range_sub' S N
  have hstep : ∀ k ∈ Finset.range N,
      S k - S (k + 1) = (1 + c) ^ (N - 1 - k) * c ^ k := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hpow1 : N - k = N - 1 - k + 1 := by omega
    have hpow2 : N - (k + 1) = N - 1 - k := by omega
    dsimp only [S]
    rw [hpow1, hpow2, pow_succ, pow_succ]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 + c) ^ (N - 1 - k) * c ^ k),
    ← Finset.sum_congr rfl hstep, htel]
  simp [S]

private lemma beNInv_add {N : ℕ} (c : ℝ) (y₁ y₂ : Fin N → ℝ) :
    beNInv c (y₁ + y₂) = beNInv c y₁ + beNInv c y₂ := by
  ext j; simp only [beNInv, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

private lemma beNInv_smul {N : ℕ} (c a : ℝ) (y : Fin N → ℝ) :
    beNInv c (a • y) = a • beNInv c y := by
  ext j
  simp only [beNInv, Pi.smul_apply, smul_eq_mul]
  have hfac : (∑ k : Fin N, (1 + c) ^ (N - 1 - k.1) * c ^ k.1 * (a * y (j - k))) =
      a * ∑ k : Fin N, (1 + c) ^ (N - 1 - k.1) * c ^ k.1 * y (j - k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfac, mul_div_assoc']

private lemma beNInv_spec {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 ≤ c) (y : Fin N → ℝ) :
    let L := periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
    beNInv c y = y + c • L (beNInv c y) := by
  intro L
  have hD : (1 + c) ^ N - c ^ N ≠ 0 := (beNInv_denom_pos hc).ne'
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L, periodicConservativeRhs_rusanov_id_one]
  apply eq_of_sub_eq_zero
  rw [show beNInv c y j - (y j + c * (beNInv c y (periodicPrev j) - beNInv c y j)) =
      ((1 + c) * beNInv c y j - c * beNInv c y (periodicPrev j)) - y j by ring, sub_eq_zero]
  rw [beNInv, beNInv, mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let mkF : ℕ → Fin N := fun k ↦ ⟨k % N, Nat.mod_lt k (NeZero.pos N)⟩
  have hcast : ∀ x : Fin N, mkF x.1 = x := fun x ↦ Fin.ext (Nat.mod_eq_of_lt x.2)
  have hcongr :
      (∑ x : Fin N,
        ((1 + c) * ((1 + c) ^ (N - 1 - x.1) * c ^ x.1 * y (j - x)) -
          c * ((1 + c) ^ (N - 1 - x.1) * c ^ x.1 * y (periodicPrev j - x)))) =
      ∑ x : Fin N,
        ((1 + c) * ((1 + c) ^ (N - 1 - x.1) * c ^ x.1 * y (j - mkF x.1)) -
          c * ((1 + c) ^ (N - 1 - x.1) * c ^ x.1 * y (periodicPrev j - mkF x.1))) :=
    Finset.sum_congr rfl fun x _ ↦ by simp only [hcast]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦
    (1 + c) * ((1 + c) ^ (N - 1 - k) * c ^ k * y (j - mkF k)) -
      c * ((1 + c) ^ (N - 1 - k) * c ^ k * y (periodicPrev j - mkF k)))]
  let S : ℕ → ℝ := fun k ↦ (1 + c) ^ (N - k) * c ^ k * y (j - mkF k)
  have hmkF_succ : ∀ k : ℕ, (1 : Fin N) + mkF k = mkF (k + 1) := fun k ↦ by
    ext; simp [mkF, Fin.val_add, Nat.add_mod, Nat.add_comm]
  have hterm : ∀ k ∈ Finset.range N,
      (1 + c) * ((1 + c) ^ (N - 1 - k) * c ^ k * y (j - mkF k)) -
        c * ((1 + c) ^ (N - 1 - k) * c ^ k * y (periodicPrev j - mkF k)) =
      S k - S (k + 1) := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hpow1 : N - k = N - 1 - k + 1 := by omega
    have hpow2 : N - (k + 1) = N - 1 - k := by omega
    have hidx : periodicPrev j - mkF k = j - mkF (k + 1) := by
      rw [periodicPrev_eq_sub_one, sub_sub, hmkF_succ]
    dsimp only [S]
    rw [hpow1, hpow2, hidx, pow_succ, pow_succ]
    ring
  have htel : ∑ k ∈ Finset.range N, (S k - S (k + 1)) = S 0 - S N :=
    Finset.sum_range_sub' S N
  have hmk0 : mkF 0 = 0 := Fin.ext (by simp [mkF])
  have hmkN : mkF N = 0 := Fin.ext (by simp [mkF])
  rw [Finset.sum_congr rfl hterm, htel]
  simp only [S, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one, hmk0, hmkN, sub_zero]
  ring

/-- Nonnegativity preservation of the circulant backward-Euler resolvent `beNInv`. -/
lemma beNInv_nonneg {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 ≤ c) {y : Fin N → ℝ}
    (hy : ∀ j, 0 ≤ y j) (j : Fin N) : 0 ≤ beNInv c y j :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hc _)) (hy _))
    (beNInv_denom_pos hc).le

/-- Half-period complement symmetry `v (j + 10) = 1 - v j` preserved by `beNInv` on `Fin 20`. -/
lemma beNInv_anti20 {c : ℝ} (hc : 0 ≤ c) {y : Fin 20 → ℝ}
    (hy : ∀ j : Fin 20, y (j + 10) = 1 - y j) (j : Fin 20) :
    beNInv c y (j + 10) = 1 - beNInv c y j := by
  have hD : (1 + c) ^ 20 - c ^ 20 ≠ 0 := (beNInv_denom_pos hc).ne'
  have hsum_w : (∑ k : Fin 20, (1 + c) ^ (20 - 1 - k.1) * c ^ k.1) = (1 + c) ^ 20 - c ^ 20 :=
    (beNInv_denom_eq_sum c).symm
  simp only [beNInv]
  have hnum : (∑ k : Fin 20, (1 + c) ^ (20 - 1 - k.1) * c ^ k.1 * y (j + 10 - k)) =
      ((1 + c) ^ 20 - c ^ 20) -
        ∑ k : Fin 20, (1 + c) ^ (20 - 1 - k.1) * c ^ k.1 * y (j - k) := by
    have hidx : ∀ k : Fin 20, j + 10 - k = (j - k) + 10 := fun k ↦ add_sub_right_comm j 10 k
    simp_rw [hidx, hy, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_w]
  rw [hnum, sub_div, div_self hD]

/-- Exact 3-stage `dirk3Tableau` solution and `stageOut` on `Fin N` via `beNInv`. -/
lemma dirk3_finN_stage_solution {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (u : Fin N → ℝ) :
    dirk3Tableau.IsStageSolution
      (periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))) dt u
      ![beNInv (dirk3Nu * dt) u,
        beNInv (dirk3Nu * dt)
          (u + ((dirk3Tau2 - dirk3Nu) * dt) •
            periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
              (beNInv (dirk3Nu * dt) u)),
        beNInv (dirk3Nu * dt)
          (u + (dirk3Beta1 * dt) •
              periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                (beNInv (dirk3Nu * dt) u) +
            (dirk3Beta2 * dt) •
              periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                (beNInv (dirk3Nu * dt)
                  (u + ((dirk3Tau2 - dirk3Nu) * dt) •
                    periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                      (beNInv (dirk3Nu * dt) u))))] ∧
      dirk3Tableau.stageOut
        (periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))) dt u
        ![beNInv (dirk3Nu * dt) u,
          beNInv (dirk3Nu * dt)
            (u + ((dirk3Tau2 - dirk3Nu) * dt) •
              periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                (beNInv (dirk3Nu * dt) u)),
          beNInv (dirk3Nu * dt)
            (u + (dirk3Beta1 * dt) •
                periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                  (beNInv (dirk3Nu * dt) u) +
              (dirk3Beta2 * dt) •
                periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                  (beNInv (dirk3Nu * dt)
                    (u + ((dirk3Tau2 - dirk3Nu) * dt) •
                      periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                        (beNInv (dirk3Nu * dt) u))))] =
      beNInv (dirk3Nu * dt)
        (u + (dirk3Beta1 * dt) •
            periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
              (beNInv (dirk3Nu * dt) u) +
          (dirk3Beta2 * dt) •
            periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
              (beNInv (dirk3Nu * dt)
                (u + ((dirk3Tau2 - dirk3Nu) * dt) •
                  periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                    (beNInv (dirk3Nu * dt) u)))) := by
  let L := periodicConservativeRhs (N := N) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
  let c := dirk3Nu * dt
  let U0 := beNInv c u
  let rhs1 := u + ((dirk3Tau2 - dirk3Nu) * dt) • L U0
  let U1 := beNInv c rhs1
  let rhs2 := u + (dirk3Beta1 * dt) • L U0 + (dirk3Beta2 * dt) • L U1
  let U2 := beNInv c rhs2
  let U : Fin 3 → Fin N → ℝ := ![U0, U1, U2]
  change dirk3Tableau.IsStageSolution L dt u U ∧ dirk3Tableau.stageOut L dt u U = U2
  have hc_pos : 0 ≤ c := (mul_pos dirk3Nu_pos hdt).le
  have hU0_eq : U0 = u + c • L U0 := beNInv_spec hc_pos u
  have hU1_eq : U1 = rhs1 + c • L U1 := beNInv_spec hc_pos rhs1
  have hU2_eq : U2 = rhs2 + c • L U2 := beNInv_spec hc_pos rhs2
  have hstage : dirk3Tableau.IsStageSolution L dt u U := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i; rw [Fin.sum_univ_three]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        dirk3Tableau_matrix_zero_zero, dirk3Tableau_matrix_zero_one,
        dirk3Tableau_matrix_zero_two, dirk3Tableau_matrix_one_zero,
        dirk3Tableau_matrix_one_one, dirk3Tableau_matrix_one_two,
        dirk3Tableau_matrix_two_zero, dirk3Tableau_matrix_two_one,
        dirk3Tableau_matrix_two_two, zero_smul, add_zero, U, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · rw [smul_smul, mul_comm dt dirk3Nu]; exact hU0_eq.symm
    · rw [← dirk3Tau2_sub_dirk3Nu_eq, smul_add, smul_smul, smul_smul, mul_comm dt, mul_comm dt,
        ← add_assoc]
      exact hU1_eq.symm
    · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_comm dt dirk3Beta1,
        mul_comm dt dirk3Beta2, mul_comm dt dirk3Nu, ← add_assoc, ← add_assoc]
      exact hU2_eq.symm
  exact ⟨hstage, (dirk3Tableau_stage_equations hstage).2.2.2⟩

/-- Exact 3-stage `ieThreeTableau` solution and `stageOut` on `Fin N` via `beNInv`. -/
lemma ieThree_finN_stage_solution {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (u : Fin N → ℝ) :
    ieThreeTableau.IsStageSolution
      (periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))) dt u
      ![beNInv (dirk3Nu * dt) u,
        beNInv (((1 - dirk3Nu) / 2) * dt) (beNInv (dirk3Nu * dt) u),
        beNInv (((1 - dirk3Nu) / 2) * dt)
          (beNInv (((1 - dirk3Nu) / 2) * dt) (beNInv (dirk3Nu * dt) u))] ∧
      ieThreeTableau.stageOut
        (periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))) dt u
        ![beNInv (dirk3Nu * dt) u,
          beNInv (((1 - dirk3Nu) / 2) * dt) (beNInv (dirk3Nu * dt) u),
          beNInv (((1 - dirk3Nu) / 2) * dt)
            (beNInv (((1 - dirk3Nu) / 2) * dt) (beNInv (dirk3Nu * dt) u))] =
      beNInv (((1 - dirk3Nu) / 2) * dt)
        (beNInv (((1 - dirk3Nu) / 2) * dt) (beNInv (dirk3Nu * dt) u)) := by
  let L := periodicConservativeRhs (N := N) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
  let V0 := beNInv (dirk3Nu * dt) u
  let V1 := beNInv (((1 - dirk3Nu) / 2) * dt) V0
  let V2 := beNInv (((1 - dirk3Nu) / 2) * dt) V1
  let V : Fin 3 → Fin N → ℝ := ![V0, V1, V2]
  change ieThreeTableau.IsStageSolution L dt u V ∧ ieThreeTableau.stageOut L dt u V = V2
  have h0 : V0 = u + (dirk3Nu * dt) • L V0 :=
    beNInv_spec (mul_pos dirk3Nu_pos hdt).le u
  have h1 : V1 = V0 + (((1 - dirk3Nu) / 2) * dt) • L V1 :=
    beNInv_spec (mul_pos (by linarith [dirk3Nu_mem_Icc.2]) hdt).le V0
  have h2 : V2 = V1 + (((1 - dirk3Nu) / 2) * dt) • L V2 :=
    beNInv_spec (mul_pos (by linarith [dirk3Nu_mem_Icc.2]) hdt).le V1
  have hstep : IsPeriodicLDirk3Step 1 dt (twoPointPeriodicFlux (rusanovFlux id 1))
      (fun _ ↦ 0) (fun _ ↦ 0) u V0 V1 V2 := by
    rw [isPeriodicLDirk3Step_iff]
    have ht0 : periodicFaceLimiter (fun _ : Fin N ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext j; simp
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      simp only [div_one, ht0, ldirk3A21_zero, ldirk3A22_zero, ldirk3A31_zero,
        ldirk3A32_zero, ldirk3A33_zero]
    · have hj0 := congrFun h0 j
      simp only [L, periodicConservativeRhs_apply, div_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hj0
      linarith
    · have hj0 := congrFun h0 j; have hj1 := congrFun h1 j
      simp only [L, periodicConservativeRhs_apply, div_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hj0 hj1
      linarith
    · have hj0 := congrFun h0 j; have hj1 := congrFun h1 j; have hj2 := congrFun h2 j
      simp only [L, periodicConservativeRhs_apply, div_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hj0 hj1 hj2
      linarith
  obtain ⟨hs, ho⟩ :=
    (isPeriodicLDirk3Step_zero_iff_ieThree 1 dt
      (twoPointPeriodicFlux (rusanovFlux id 1)) u V0 V1 V2).mp hstep
  exact ⟨hs, ho.symm⟩

/-- Expresses stage 3 of `dirk3Tableau` as a linear combination of 1-, 2-, and 3-fold `beNInv`
iterates `B1`, `B2`, `B3` for the linear periodic upwind Rusanov operator. -/
lemma dirk3_finN_stage3_linear_comb {N : ℕ} [NeZero N] {dt : ℝ} (hdt : 0 < dt)
    (u : Fin N → ℝ) :
    beNInv (dirk3Nu * dt)
      (u + (dirk3Beta1 * dt) •
          periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
            (beNInv (dirk3Nu * dt) u) +
        (dirk3Beta2 * dt) •
          periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
            (beNInv (dirk3Nu * dt)
              (u + ((dirk3Tau2 - dirk3Nu) * dt) •
                periodicConservativeRhs 1 (twoPointPeriodicFlux (rusanovFlux id 1))
                  (beNInv (dirk3Nu * dt) u)))) =
      (1 - dirk3Beta1 / dirk3Nu +
          (dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu - 1)) •
          beNInv (dirk3Nu * dt) u +
        (dirk3Beta1 / dirk3Nu +
          (dirk3Beta2 / dirk3Nu) * (1 - 2 * ((dirk3Tau2 - dirk3Nu) / dirk3Nu))) •
          beNInv (dirk3Nu * dt) (beNInv (dirk3Nu * dt) u) +
        ((dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu)) •
          beNInv (dirk3Nu * dt) (beNInv (dirk3Nu * dt) (beNInv (dirk3Nu * dt) u)) := by
  let L := periodicConservativeRhs (N := N) 1 (twoPointPeriodicFlux (rusanovFlux id 1))
  let c := dirk3Nu * dt
  let B1 := beNInv c u
  let B2 := beNInv c B1
  let B3 := beNInv c B2
  let g₁ := (dirk3Tau2 - dirk3Nu) / dirk3Nu
  let c₁ := 1 - dirk3Beta1 / dirk3Nu + (dirk3Beta2 / dirk3Nu) * (g₁ - 1)
  let c₂ := dirk3Beta1 / dirk3Nu + (dirk3Beta2 / dirk3Nu) * (1 - 2 * g₁)
  let c₃ := (dirk3Beta2 / dirk3Nu) * g₁
  let U0 := beNInv c u
  let rhs1 := u + ((dirk3Tau2 - dirk3Nu) * dt) • L U0
  let U1 := beNInv c rhs1
  let rhs2 := u + (dirk3Beta1 * dt) • L U0 + (dirk3Beta2 * dt) • L U1
  let U2 := beNInv c rhs2
  change U2 = c₁ • B1 + c₂ • B2 + c₃ • B3
  have hnu_ne : dirk3Nu ≠ 0 := dirk3Nu_pos.ne'
  have hc_pos : 0 ≤ c := (mul_pos dirk3Nu_pos hdt).le
  have hB1 : c • L B1 = B1 - u := eq_sub_of_add_eq' (beNInv_spec hc_pos u).symm
  have hB2 : c • L B2 = B2 - B1 := eq_sub_of_add_eq' (beNInv_spec hc_pos B1).symm
  have hL_add : ∀ x y : Fin N → ℝ, L (x + y) = L x + L y := fun x y ↦ by
    ext j; simp only [L, periodicConservativeRhs_rusanov_id_one, Pi.add_apply]; ring
  have hL_smul : ∀ (a : ℝ) (x : Fin N → ℝ), L (a • x) = a • L x := fun a x ↦ by
    ext j; simp only [L, periodicConservativeRhs_rusanov_id_one, Pi.smul_apply, smul_eq_mul]; ring
  have hdt_L : ∀ x : Fin N → ℝ, dt • L x = (1 / dirk3Nu) • (c • L x) := fun x ↦ by
    rw [smul_smul]; congr 1; dsimp [c]; field_simp [hnu_ne]
  have hdt_B1 : dt • L B1 = (1 / dirk3Nu) • (B1 - u) := by rw [hdt_L B1, hB1]
  have hdt_B2 : dt • L B2 = (1 / dirk3Nu) • (B2 - B1) := by rw [hdt_L B2, hB2]
  have hrhs1 : rhs1 = (1 - g₁) • u + g₁ • B1 := by
    dsimp [rhs1, U0]
    rw [mul_comm (dirk3Tau2 - dirk3Nu) dt, ← smul_smul, smul_comm dt (dirk3Tau2 - dirk3Nu),
      hdt_B1, smul_smul]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [g₁]; ring
  have hU1 : U1 = (1 - g₁) • B1 + g₁ • B2 := by
    dsimp [U1]; rw [hrhs1, beNInv_add, beNInv_smul, beNInv_smul]
  have hdt_U1 : dt • L U1 = ((1 - g₁) / dirk3Nu) • (B1 - u) + (g₁ / dirk3Nu) • (B2 - B1) := by
    rw [hU1, hL_add, hL_smul, hL_smul, smul_add, smul_comm dt (1 - g₁), smul_comm dt g₁,
      hdt_B1, hdt_B2, smul_smul, smul_smul]
    simp only [mul_one_div]
  have hrhs2 : rhs2 = c₁ • u + c₂ • B1 + c₃ • B2 := by
    dsimp [rhs2, U0]
    rw [mul_comm dirk3Beta1 dt, ← smul_smul, smul_comm dt dirk3Beta1, hdt_B1,
      mul_comm dirk3Beta2 dt, ← smul_smul, smul_comm dt dirk3Beta2, hdt_U1,
      smul_smul, smul_add, smul_smul, smul_smul]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [c₁, c₂, c₃, g₁]; ring
  dsimp [U2]
  rw [hrhs2, beNInv_add, beNInv_add, beNInv_smul, beNInv_smul, beNInv_smul]

/-- Fast `List.foldl`-based circulant integer convolution for kernel `decide` verification. -/
@[expose]
def natConv (N a b : ℕ) (y : Fin N → ℕ) (j : Fin N) : ℕ :=
  (List.finRange N).foldl (fun acc k ↦ acc + a ^ (N - 1 - k.1) * b ^ k.1 * y (j - k)) 0

private lemma natConv_eq_sum (N a b : ℕ) (y : Fin N → ℕ) (j : Fin N) :
    natConv N a b y j = ∑ k : Fin N, a ^ (N - 1 - k.1) * b ^ k.1 * y (j - k) := by
  let f : Fin N → ℕ := fun k ↦ a ^ (N - 1 - k.1) * b ^ k.1 * y (j - k)
  change (List.finRange N).foldl (fun acc k ↦ acc + f k) 0 = ∑ k : Fin N, f k
  have hfold : ∀ (l : List (Fin N)) (acc : ℕ),
      l.foldl (fun s k ↦ s + f k) acc = acc + l.foldr (fun k s ↦ f k + s) 0 := fun l ↦ by
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.foldr_cons, ih]; omega
  rw [hfold, zero_add]
  have hsum : (∑ k : Fin N, f k) = ((List.finRange N).map f).sum := by rw [← Fin.sum_univ_def]
  rw [hsum]; clear hfold hsum
  induction List.finRange N with
  | nil => simp
  | cons x xs ih => simp [List.foldr_cons, List.sum_cons, ih]

/-- Certified integer lower bound for `beNInv c y` when `c ∈ [1.743, 1.744]`. -/
lemma beNInv_lower_of_nat {N : ℕ} [NeZero N] {c : ℝ}
    (hc_lo : (1743 : ℝ) / 1000 ≤ c) (hc_hi : c ≤ 1744 / 1000)
    {y : Fin N → ℝ} {y_lo out_lo : Fin N → ℕ}
    (hy : ∀ j : Fin N, (y_lo j : ℝ) / 1000 ≤ y j)
    (hcheck : ∀ j : Fin N, out_lo j * (2744 ^ N - 1744 ^ N) ≤
      1000 * natConv N 2743 1743 y_lo j) :
    ∀ j : Fin N, (out_lo j : ℝ) / 1000 ≤ beNInv c y j := by
  intro j
  have hcheck' := hcheck j
  rw [natConv_eq_sum] at hcheck'
  have hc_nn : 0 ≤ c := by linarith
  have hD_pos : 0 < (1 + c) ^ N - c ^ N := beNInv_denom_pos hc_nn
  have hD_le : (1 + c) ^ N - c ^ N ≤ (2744 / 1000 : ℝ) ^ N - (1744 / 1000 : ℝ) ^ N := by
    rw [beNInv_denom_eq_sum]
    have h2744 : (2744 / 1000 : ℝ) = 1 + 1744 / 1000 := by norm_num
    rw [h2744, beNInv_denom_eq_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (pow_le_pow_left₀ hc_nn hc_hi _) (by positivity) (by positivity)
  have hnum_le :
      (∑ k : Fin N, (2743 / 1000 : ℝ) ^ (N - 1 - k.1) * (1743 / 1000 : ℝ) ^ k.1 *
        ((y_lo (j - k) : ℝ) / 1000)) ≤
      ∑ k : Fin N, (1 + c) ^ (N - 1 - k.1) * c ^ k.1 * y (j - k) := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        (pow_le_pow_left₀ (by norm_num) hc_lo _) (by positivity) (by positivity))
      (hy (j - k)) (by positivity) (by positivity)
  have hnat : ((out_lo j : ℝ) / 1000) * ((2744 / 1000 : ℝ) ^ N - (1744 / 1000 : ℝ) ^ N) ≤
      ∑ k : Fin N, (2743 / 1000 : ℝ) ^ (N - 1 - k.1) * (1743 / 1000 : ℝ) ^ k.1 *
        ((y_lo (j - k) : ℝ) / 1000) := by
    have hnat_r : (out_lo j : ℝ) * ((2744 : ℝ) ^ N - (1744 : ℝ) ^ N) ≤
        (1000 : ℝ) * ∑ k : Fin N, (2743 : ℝ) ^ (N - 1 - k.1) * (1743 : ℝ) ^ k.1 *
          (y_lo (j - k) : ℝ) := by
      have h1744_le : 1744 ^ N ≤ 2744 ^ N := Nat.pow_le_pow_left (by norm_num) N
      have hcast := Nat.cast_le (α := ℝ).mpr hcheck'
      push_cast [h1744_le] at hcast; exact hcast
    have hpow_split : ∀ k : Fin N,
        (2743 / 1000 : ℝ) ^ (N - 1 - k.1) * (1743 / 1000 : ℝ) ^ k.1 *
          ((y_lo (j - k) : ℝ) / 1000) =
        ((2743 : ℝ) ^ (N - 1 - k.1) * (1743 : ℝ) ^ k.1 * (y_lo (j - k) : ℝ)) /
          (1000 : ℝ) ^ N := fun k ↦ by
      have hk_le : k.1 ≤ N - 1 := Nat.le_pred_of_lt k.2
      rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, ← pow_add,
        show N - 1 - k.1 + k.1 = N - 1 by omega, ← pow_succ,
        show N - 1 + 1 = N by have := NeZero.pos N; omega]
    simp_rw [hpow_split, ← Finset.sum_div]
    rw [div_pow, div_pow, ← sub_div, div_mul_div_comm]
    rw [← mul_div_mul_left (∑ k : Fin N, (2743 : ℝ) ^ (N - 1 - k.1) * (1743 : ℝ) ^ k.1 *
      (y_lo (j - k) : ℝ)) ((1000 : ℝ) ^ N) (by norm_num : (1000 : ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right hnat_r (by positivity)
  rw [beNInv, le_div_iff₀ hD_pos]
  exact le_trans (mul_le_mul_of_nonneg_left hD_le (by positivity)) (hnat.trans hnum_le)

/-- Certified integer upper bound for `beNInv c y` when `c ∈ [1.743, 1.744]` and `0 ≤ y`. -/
lemma beNInv_upper_of_nat {N : ℕ} [NeZero N] {c : ℝ}
    (hc_lo : (1743 : ℝ) / 1000 ≤ c) (hc_hi : c ≤ 1744 / 1000)
    {y : Fin N → ℝ} {y_hi out_hi : Fin N → ℕ}
    (hy_nn : ∀ j : Fin N, 0 ≤ y j) (hy : ∀ j : Fin N, y j ≤ (y_hi j : ℝ) / 1000)
    (hcheck : ∀ j : Fin N,
      1000 * natConv N 2744 1744 y_hi j ≤ out_hi j * (2743 ^ N - 1743 ^ N)) :
    ∀ j : Fin N, beNInv c y j ≤ (out_hi j : ℝ) / 1000 := by
  intro j
  have hcheck' := hcheck j
  rw [natConv_eq_sum] at hcheck'
  have hc_nn : 0 ≤ c := by linarith
  have hD_pos : 0 < (1 + c) ^ N - c ^ N := beNInv_denom_pos hc_nn
  have hD_ge : (2743 / 1000 : ℝ) ^ N - (1743 / 1000 : ℝ) ^ N ≤ (1 + c) ^ N - c ^ N := by
    rw [beNInv_denom_eq_sum]
    have h2743 : (2743 / 1000 : ℝ) = 1 + 1743 / 1000 := by norm_num
    rw [h2743, beNInv_denom_eq_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      (pow_le_pow_left₀ (by norm_num) hc_lo _) (by positivity) (by positivity)
  have hnum_le :
      (∑ k : Fin N, (1 + c) ^ (N - 1 - k.1) * c ^ k.1 * y (j - k)) ≤
      ∑ k : Fin N, (2744 / 1000 : ℝ) ^ (N - 1 - k.1) * (1744 / 1000 : ℝ) ^ k.1 *
        ((y_hi (j - k) : ℝ) / 1000) := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
        (pow_le_pow_left₀ hc_nn hc_hi _) (by positivity) (by positivity))
      (hy (j - k)) (hy_nn (j - k)) (by positivity)
  have hnat :
      (∑ k : Fin N, (2744 / 1000 : ℝ) ^ (N - 1 - k.1) * (1744 / 1000 : ℝ) ^ k.1 *
        ((y_hi (j - k) : ℝ) / 1000)) ≤
      ((out_hi j : ℝ) / 1000) * ((2743 / 1000 : ℝ) ^ N - (1743 / 1000 : ℝ) ^ N) := by
    have hnat_r :
        (1000 : ℝ) * ∑ k : Fin N, (2744 : ℝ) ^ (N - 1 - k.1) * (1744 : ℝ) ^ k.1 *
          (y_hi (j - k) : ℝ) ≤
        (out_hi j : ℝ) * ((2743 : ℝ) ^ N - (1743 : ℝ) ^ N) := by
      have h1743_le : 1743 ^ N ≤ 2743 ^ N := Nat.pow_le_pow_left (by norm_num) N
      have hcast := Nat.cast_le (α := ℝ).mpr hcheck'
      push_cast [h1743_le] at hcast; exact hcast
    have hpow_split : ∀ k : Fin N,
        (2744 / 1000 : ℝ) ^ (N - 1 - k.1) * (1744 / 1000 : ℝ) ^ k.1 *
          ((y_hi (j - k) : ℝ) / 1000) =
        ((2744 : ℝ) ^ (N - 1 - k.1) * (1744 : ℝ) ^ k.1 * (y_hi (j - k) : ℝ)) /
          (1000 : ℝ) ^ N := fun k ↦ by
      have hk_le : k.1 ≤ N - 1 := Nat.le_pred_of_lt k.2
      rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm, ← pow_add,
        show N - 1 - k.1 + k.1 = N - 1 by omega, ← pow_succ,
        show N - 1 + 1 = N by have := NeZero.pos N; omega]
    simp_rw [hpow_split, ← Finset.sum_div]
    rw [div_pow, div_pow, ← sub_div, div_mul_div_comm]
    rw [← mul_div_mul_left (∑ k : Fin N, (2744 : ℝ) ^ (N - 1 - k.1) * (1744 : ℝ) ^ k.1 *
      (y_hi (j - k) : ℝ)) ((1000 : ℝ) ^ N) (by norm_num : (1000 : ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right hnat_r (by positivity)
  rw [beNInv, div_le_iff₀ hD_pos]
  exact hnum_le.trans (hnat.trans (mul_le_mul_of_nonneg_left hD_ge (by positivity)))

/-- Tight numerical bounds on the `beNInv`-iterate coefficients `(c₁, c₂, c₃)` of stage 3. -/
lemma dirk3_stage3_coeffs_bounds :
    (1 - dirk3Beta1 / dirk3Nu +
        (dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu - 1)) ∈
        Set.Icc (-1.26 : ℝ) (-1.25) ∧
      (dirk3Beta1 / dirk3Nu +
        (dirk3Beta2 / dirk3Nu) * (1 - 2 * ((dirk3Tau2 - dirk3Nu) / dirk3Nu))) ∈
        Set.Icc (3.20 : ℝ) 3.21 ∧
      ((dirk3Beta2 / dirk3Nu) * ((dirk3Tau2 - dirk3Nu) / dirk3Nu)) ∈
        Set.Icc (-0.96 : ℝ) (-0.95) := by
  let g₁ := (dirk3Tau2 - dirk3Nu) / dirk3Nu
  let c₁ := 1 - dirk3Beta1 / dirk3Nu + (dirk3Beta2 / dirk3Nu) * (g₁ - 1)
  let c₂ := dirk3Beta1 / dirk3Nu + (dirk3Beta2 / dirk3Nu) * (1 - 2 * g₁)
  let c₃ := (dirk3Beta2 / dirk3Nu) * g₁
  change c₁ ∈ Set.Icc (-1.26 : ℝ) (-1.25) ∧
    c₂ ∈ Set.Icc (3.20 : ℝ) 3.21 ∧ c₃ ∈ Set.Icc (-0.96 : ℝ) (-0.95)
  have hnu_lo : (0.4358665 : ℝ) < dirk3Nu := lt_trans (by norm_num) dirk3Nu_gt
  have hnu_hi : dirk3Nu < (0.4358666 : ℝ) := lt_trans dirk3Nu_lt (by norm_num)
  have hnu_pos : 0 < dirk3Nu := dirk3Nu_pos
  have hc1_eq : c₁ * dirk3Nu ^ 2 =
      dirk3Nu ^ 2 - (dirk3Beta1 * dirk3Nu) + dirk3Beta2 * (dirk3Tau2 - 2 * dirk3Nu) := by
    dsimp [c₁, g₁]; field_simp [hnu_pos.ne']; ring
  have hc2_eq : c₂ * dirk3Nu ^ 2 =
      dirk3Beta1 * dirk3Nu + dirk3Beta2 * (3 * dirk3Nu - 2 * dirk3Tau2) := by
    dsimp [c₂, g₁]; field_simp [hnu_pos.ne']; ring
  have hc3_eq : c₃ * dirk3Nu ^ 2 = dirk3Beta2 * (dirk3Tau2 - dirk3Nu) := by
    dsimp [c₃, g₁]; field_simp [hnu_pos.ne']
  have hpoly := dirk3Nu_paper_cubic
  have hc1_poly : c₁ * dirk3Nu ^ 2 = 3 * dirk3Nu ^ 2 - 3 * dirk3Nu + 1 / 2 := by
    rw [hc1_eq, dirk3Beta1_def, dirk3Beta2_def, dirk3Tau2_def]
    linear_combination -(3 / 4 : ℝ) * hpoly
  have hc2_poly : c₂ * dirk3Nu ^ 2 = -3 * dirk3Nu ^ 2 + 5 * dirk3Nu - 1 := by
    rw [hc2_eq, dirk3Beta1_def, dirk3Beta2_def, dirk3Tau2_def]
    linear_combination (3 / 2 : ℝ) * hpoly
  have hc3_poly : c₃ * dirk3Nu ^ 2 = dirk3Nu ^ 2 - 2 * dirk3Nu + 1 / 2 := by
    rw [hc3_eq, dirk3Beta2_def, dirk3Tau2_def]
    linear_combination -(3 / 4 : ℝ) * hpoly
  have hnu2_lo : (0.4358665 : ℝ) ^ 2 < dirk3Nu ^ 2 := by nlinarith
  have hnu2_hi : dirk3Nu ^ 2 < (0.4358666 : ℝ) ^ 2 := by nlinarith
  have hnu2_pos : 0 < dirk3Nu ^ 2 := pow_pos hnu_pos 2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← mul_le_mul_iff_left₀ hnu2_pos, hc1_poly]; nlinarith
  · rw [← mul_le_mul_iff_left₀ hnu2_pos, hc1_poly]; nlinarith
  · rw [← mul_le_mul_iff_left₀ hnu2_pos, hc2_poly]; nlinarith
  · rw [← mul_le_mul_iff_left₀ hnu2_pos, hc2_poly]; nlinarith
  · rw [← mul_le_mul_iff_left₀ hnu2_pos, hc3_poly]; nlinarith
  · rw [← mul_le_mul_iff_left₀ hnu2_pos, hc3_poly]; nlinarith

/-- Lower bound `2 * (v 10 - v 0) ≤ periodicTotalVariation v` on `Fin 20`. -/
lemma periodicTotalVariation_ge_two_sub_fin20 (v : Fin 20 → ℝ) :
    2 * (v 10 - v 0) ≤ periodicTotalVariation v := by
  let S1 : Finset (Fin 20) := Finset.univ.filter fun j : Fin 20 ↦ j.1 < 10
  let S2 : Finset (Fin 20) := Finset.univ.filter fun j : Fin 20 ↦ 10 ≤ j.1
  have hu : S1 ∪ S2 = Finset.univ := by
    ext j
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hd : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hS1 : S1 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  have hS2 : S2 = {10, 11, 12, 13, 14, 15, 16, 17, 18, 19} := by decide
  have h1 : v 10 - v 0 ≤ ∑ j ∈ S1, |v (periodicNext j) - v j| := by
    have htel : v 10 - v 0 = ∑ j ∈ S1, (v (periodicNext j) - v j) := by
      rw [hS1]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, pNextH (0 : Fin 20) 1,
        pNextH (1 : Fin 20) 2, pNextH (2 : Fin 20) 3, pNextH (3 : Fin 20) 4,
        pNextH (4 : Fin 20) 5, pNextH (5 : Fin 20) 6, pNextH (6 : Fin 20) 7,
        pNextH (7 : Fin 20) 8, pNextH (8 : Fin 20) 9, pNextH (9 : Fin 20) 10]
      ring
    rw [htel]
    exact Finset.sum_le_sum fun j _ ↦ le_abs_self _
  have h2 : v 10 - v 0 ≤ ∑ j ∈ S2, |v (periodicNext j) - v j| := by
    have htel : v 10 - v 0 = ∑ j ∈ S2, -(v (periodicNext j) - v j) := by
      rw [hS2]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
        or_self, not_false_eq_true, Finset.sum_singleton, pNextH (10 : Fin 20) 11,
        pNextH (11 : Fin 20) 12, pNextH (12 : Fin 20) 13, pNextH (13 : Fin 20) 14,
        pNextH (14 : Fin 20) 15, pNextH (15 : Fin 20) 16, pNextH (16 : Fin 20) 17,
        pNextH (17 : Fin 20) 18, pNextH (18 : Fin 20) 19, pNextH (19 : Fin 20) 0]
      ring
    rw [htel]
    exact Finset.sum_le_sum fun j _ ↦ neg_le_abs _
  rw [periodicTotalVariation_def, ← hu, Finset.sum_union hd]
  linarith

end Papers.arxiv_2210_14075
