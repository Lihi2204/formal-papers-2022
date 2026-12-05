module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPerimEval
public import Papers.arxiv_2206_02396.Diameter

/-!
# Largest-Perimeter `k`-gon FPTAS (Theorem 3)

This module assembles and verifies the deterministic pure algebraic Real-RAM (`Stmt false`)
`(1 - ε)`-approximation algorithm (`fptasPerimStmt`) for **Theorem 3** (`thm:kgon`,
`main.tex:698-704`) of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`):
for every 1.5D terrain `T` of `n` vertices, `2 ≤ k`, and `0 < ε ≤ 1`, `fptasPerimStmt` computes a
valid convex `≤ k`-gon `ws` inside `T` with `(1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws`
in deterministic `O(k^10 ε^{-2k} n log² n)` time and `O(n²)` space.

## Main definitions

* `Papers.arxiv_2206_02396.fptasPerimStmt`: pure Real-RAM (`Stmt false`) FPTAS for Theorem 3.
* `Papers.arxiv_2206_02396.perimCombConst`: fixed uniform combinatorial constant `(17²) ^ (17²)`.

## Main results

* `Papers.arxiv_2206_02396.exec_fptasPerimStmt`: full Hoare correctness, exact `(1 - ε)`
  perimeter approximation guarantee, `O(k^10 ε^{-2k} n (clog 2 n + 1)²)` time bound, and `O(n²)`
  space bound of `fptasPerimStmt`.
* `Papers.arxiv_2206_02396.theorem_fptas_largest_perimeter_kgon`: **Theorem 3** (`thm:kgon`,
  `main.tex:698-704`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Exact `k = 2` Reduction and Time-Bound Helpers -/

private theorem maxKGonPerimeter_two_le_two_mul_diameter (T : Terrain) :
    maxKGonPerimeter T 2 ≤ 2 * terrainDiameter T := by
  refine csSup_le ⟨0, [], ⟨Nat.zero_le _, Or.inl (by simp), by simp⟩,
    by simp⟩ ?_
  rintro P ⟨vs, hvs, rfl⟩
  have hlen : vs.length ≤ 2 := hvs.1
  rcases Nat.lt_or_eq_of_le hlen with hlt | heq
  · have h0 : polyPerimeter vs = 0 := polyPerimeter_of_length_lt_two hlt
    rw [h0]
    have hnn : 0 ≤ terrainDiameter T :=
      (dist_nonneg).trans (dist_le_terrainDiameter
        (by intro r hr; rw [segment_same] at hr; rw [Set.mem_singleton_iff.mp hr]
            exact ⟨le_refl _, T.leftX_lt_rightX.le, le_refl _, T.upperEnv_nonneg (le_refl _)
              T.leftX_lt_rightX.le⟩ : T.Visible T.leftBase T.leftBase))
    linarith
  · rcases List.length_eq_two.mp heq with ⟨a, b, rfl⟩
    rw [polyPerimeter_two]
    have hvis : T.Visible a b := by
      have hset : ({p | p ∈ ([a, b] : List Point)} : Set Point) = {a, b} := by
        ext p; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hsub := hvs.2.2
      rw [hset, convexHull_pair] at hsub
      exact hsub
    have hd := dist_le_terrainDiameter hvis
    linarith

/-- Fixed combinatorial constant `A^A` with `A = 17^2` for uniform perimeter-grid counting. -/
@[irreducible] def perimCombConst : ℕ := (17 ^ 2) ^ (17 ^ 2)

private theorem one_le_perimCombConst : 1 ≤ perimCombConst := by
  unfold perimCombConst
  exact Nat.one_le_pow _ _ (by decide)

private theorem perim_sum_choose_bound {m k : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let k_eff := min k (m + 3)
    let M := Nat.ceil (16 / ε)
    let totalGrid := M * M
    ((∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (perimCombConst : ℝ) * ε ^ (-(2 * (k : ℤ))) := by
  intro k_eff M totalGrid
  have hk_eff_le : k_eff ≤ k := Nat.min_le_left _ _
  have hM_le : (M : ℝ) ≤ 17 / ε := by
    have h1 : (M : ℝ) < 16 / ε + 1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num) hε.le)
    have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
    have h3 : 16 / ε + 1 / ε = 17 / ε := by ring
    linarith
  have hG_le : (totalGrid : ℝ) ≤ ((17 ^ 2 : ℕ) : ℝ) * ε ^ (-2 : ℤ) := by
    have h1 : (totalGrid : ℝ) = (M : ℝ) ^ 2 := by dsimp only [totalGrid]; push_cast; ring
    rw [h1]
    have h2 : (M : ℝ) ^ 2 ≤ (17 / ε) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
    have h3 : (17 / ε) ^ 2 = ((17 ^ 2 : ℕ) : ℝ) * ε ^ (-2 : ℤ) := by
      rw [div_pow, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_eq_mul_inv]
      push_cast; ring
    exact h2.trans_eq h3
  have h1 := sum_choose_le_uniform (N := totalGrid) (k := k_eff) (A := 17 ^ 2) hε hε1 hG_le
  have hk_cast : ((k_eff + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k_eff + 1 ≤ k + 1)
  have hpow_le : ε ^ (-(2 * (k_eff : ℤ))) ≤ ε ^ (-(2 * (k : ℤ))) := by
    rw [zpow_neg, zpow_neg]
    refine inv_anti₀ (zpow_pos hε _) ?_
    exact_mod_cast pow_le_pow_of_le_one hε.le hε1 (by omega : 2 * k_eff ≤ 2 * k)
  have hK_nn : (0 : ℝ) ≤ (perimCombConst : ℝ) := Nat.cast_nonneg _
  have h1' : ((∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r : ℕ) : ℝ) ≤
      ((k_eff + 1 : ℕ) : ℝ) * (perimCombConst : ℝ) * ε ^ (-(2 * (k_eff : ℤ))) := by
    unfold perimCombConst; exact h1
  calc ((∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r : ℕ) : ℝ)
      ≤ ((k_eff + 1 : ℕ) : ℝ) * (perimCombConst : ℝ) * ε ^ (-(2 * (k_eff : ℤ))) := h1'
    _ ≤ ((k + 1 : ℕ) : ℝ) * (perimCombConst : ℝ) * ε ^ (-(2 * (k_eff : ℤ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_cast hK_nn)
          (zpow_nonneg hε.le _)
    _ ≤ ((k + 1 : ℕ) : ℝ) * (perimCombConst : ℝ) * ε ^ (-(2 * (k : ℤ))) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)

private theorem fptasPerim_time_bound_aux {m k vc steps S_choose K : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hvc_lo : m + 1 ≤ vc) (hvc3 : 3 ≤ vc)
    (hK : 1 ≤ K) :
    let N := m + 1
    let L := Nat.clog 2 N
    let k_eff := min k (m + 3)
    let B_body := N * ((510 * (L + 1) ^ 2 + 330) * (k_eff + 1) ^ 2 + 720 * k_eff + 520) + 150
    let B_step := B_body + 45 * k_eff + 55
    let B_rloop := S_choose * B_step + 15 * k_eff + 25
    (S_choose : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (K : ℝ) * ε ^ (-(2 * (k : ℤ))) →
    steps ≤ (k_eff + 1) * (10 + B_rloop) + 250 * (L + 1) * N + 30 * N + 200 →
    (steps : ℝ) ≤ ((50000 * K : ℕ) : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
      (vc : ℝ) * ((Nat.clog 2 vc + 1 : ℕ) : ℝ) ^ 2 := by
  intro N L k_eff B_body B_step B_rloop hS_le htot_nat
  have hk_eff_le : k_eff ≤ k := Nat.min_le_left _ _
  set Lvc : ℕ := Nat.clog 2 vc
  have hL_le : L + 1 ≤ Lvc + 1 := Nat.add_le_add_right (Nat.clog_mono_right 2 hvc_lo) 1
  have hL_r : ((L + 1 : ℕ) : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hL_le
  have hL_ge1 : (1 : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Lvc
  have hN_r : (N : ℝ) ≤ (vc : ℝ) := Nat.cast_le.mpr hvc_lo
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hvc_ge1 : (1 : ℝ) ≤ (vc : ℝ) := by exact_mod_cast (by omega : 1 ≤ vc)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
  have hk_eff_r : ((k_eff + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : ((k_eff + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have heps_ge1 : (1 : ℝ) ≤ ε ^ (-(2 * (k : ℤ))) := by
    rw [zpow_neg]
    refine (one_le_inv₀ (zpow_pos hε _)).mpr ?_
    exact_mod_cast pow_le_one₀ hε.le hε1 (n := 2 * k)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hLsq_ge1 : (1 : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hL_ge1
  have hksq_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
  have hKE : (1 : ℝ) ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) :=
    one_le_mul_of_one_le_of_one_le hK_ge1 heps_ge1
  have hKEL : (1 : ℝ) ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hKE hLsq_ge1
  have hk3_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk_ge1
  have hk10_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 10 := one_le_pow₀ hk_ge1
  have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk_ge1 (by decide : 1 ≤ 3)
  have hk4_le_k10 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 10 := pow_le_pow_right₀ hk_ge1 (by decide : 4 ≤ 10)
  have hBstep_le : (B_step : ℝ) ≤
    2500 * (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 := by
    have h1 : (B_step : ℝ) = (N : ℝ) * ((510 * ((L + 1 : ℕ) : ℝ) ^ 2 + 330) *
        ((k_eff + 1 : ℕ) : ℝ) ^ 2 + 720 * (k_eff : ℝ) + 520) + 150 + 45 * (k_eff : ℝ) + 55 := by
      dsimp only [B_step, B_body]; push_cast; ring
    rw [h1]
    have hLsq : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hL_r 2
    have hksq : ((k_eff + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_eff_r 2
    have hke_le : (k_eff : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      have hke : (k_eff : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_eff_le
      have hk_sq : (2 * (k : ℝ)) ≤ (2 * (k : ℝ)) ^ 2 := by
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * (k : ℝ))
          (by decide : 1 ≤ 2)
      linarith
    have hA : 510 * ((L + 1 : ℕ) : ℝ) ^ 2 + 330 ≤ 840 * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      linarith [hLsq, hLsq_ge1]
    have hAB := mul_le_mul hA hksq (sq_nonneg _) (by positivity)
    have h1_le_prod : (1 : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hLsq_ge1 hksq_ge1
    have hke_prod : (k_eff : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hLsq_ge1 (sq_nonneg (2 * (k : ℝ)))
      linarith
    have hinner : (510 * ((L + 1 : ℕ) : ℝ) ^ 2 + 330) * ((k_eff + 1 : ℕ) : ℝ) ^ 2 +
        720 * (k_eff : ℝ) + 520 ≤ 2100 * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2 := by
      linarith
    have hNmul := mul_le_mul hN_r hinner (by positivity) (by positivity)
    have hvc_prod : (1 : ℝ) ≤ (vc : ℝ) * (((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) :=
      one_le_mul_of_one_le_of_one_le hvc_ge1 h1_le_prod
    have hke_vc : (k_eff : ℝ) ≤ (vc : ℝ) * (((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hvc_ge1 (by positivity : (0 : ℝ) ≤
        ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2)
      linarith
    linarith
  set V : ℝ := (K : ℝ) * (k : ℝ) ^ 3 * ε ^ (-(2 * (k : ℤ))) * (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2
  have hV_ge_k : (k : ℝ) ≤ V := by
    have h1 := one_le_mul_of_one_le_of_one_le hKEL hvc_ge1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    have heq : (k : ℝ) ^ 3 * (((K : ℝ) * ε ^ (-(2 * (k : ℤ))) * ((Lvc + 1 : ℕ) : ℝ) ^ 2) *
        (vc : ℝ)) = V := by dsimp only [V]; ring
    linarith
  have hV_ge1 : (1 : ℝ) ≤ V := by linarith [hV_ge_k, hk_ge2]
  have hBrloop_le : (B_rloop : ℝ) ≤ 20100 * V := by
    have h1 : (B_rloop : ℝ) = (S_choose : ℝ) * (B_step : ℝ) + 15 * (k_eff : ℝ) + 25 := by
      dsimp only [B_rloop]; push_cast; ring
    rw [h1]
    have hSB : (S_choose : ℝ) * (B_step : ℝ) ≤
        ((2 * (k : ℝ)) * (K : ℝ) * ε ^ (-(2 * (k : ℤ)))) *
          (2500 * (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) :=
      mul_le_mul (hS_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk1_le (Nat.cast_nonneg _)) (zpow_nonneg hε.le _)))
        hBstep_le (Nat.cast_nonneg _) (by positivity)
    have hprod : ((2 * (k : ℝ)) * (K : ℝ) * ε ^ (-(2 * (k : ℤ)))) *
          (2500 * (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 * (2 * (k : ℝ)) ^ 2) = 20000 * V := by
      dsimp only [V]; ring
    have hke_k : (k_eff : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_eff_le
    linarith [hSB, hprod, hke_k, hV_ge_k, hV_ge1]
  set U : ℝ := (K : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
    (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2
  have hkV_le_U : (k : ℝ) * V ≤ U := by
    have heq : (k : ℝ) * V = (k : ℝ) ^ 4 * ((K : ℝ) * ε ^ (-(2 * (k : ℤ))) * (vc : ℝ) *
        ((Lvc + 1 : ℕ) : ℝ) ^ 2) := by dsimp only [V]; ring
    have hfac : 0 ≤ (K : ℝ) * ε ^ (-(2 * (k : ℤ))) * (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      positivity
    have h1 := mul_le_mul_of_nonneg_right hk4_le_k10 hfac
    dsimp only [U] at *; linarith
  have hU_ge_nL2 : (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 ≤ U := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) := by
      have := one_le_mul_of_one_le_of_one_le hKE hk10_ge1; linarith
    have hfac : 0 ≤ (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right h1 hfac
    dsimp only [U]; linarith
  have hU_ge1 : (1 : ℝ) ≤ U := by
    have := one_le_mul_of_one_le_of_one_le hvc_ge1 hLsq_ge1; linarith [hU_ge_nL2]
  have htot_r : (steps : ℝ) ≤ ((k_eff + 1 : ℕ) : ℝ) * (10 + (B_rloop : ℝ)) +
      250 * ((L + 1 : ℕ) : ℝ) * (N : ℝ) + 30 * (N : ℝ) + 200 := by
    exact_mod_cast htot_nat
  have hterm1 : ((k_eff + 1 : ℕ) : ℝ) * (10 + (B_rloop : ℝ)) ≤ 40220 * U := by
    have h10 : 10 + (B_rloop : ℝ) ≤ 20110 * V := by linarith [hBrloop_le, hV_ge1]
    have hmul := mul_le_mul hk_eff_r h10 (by positivity) (by positivity)
    linarith [hmul, hkV_le_U]
  have hlin1 : 250 * ((L + 1 : ℕ) : ℝ) * (N : ℝ) ≤ 250 * U := by
    have hLsq : ((L + 1 : ℕ) : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
      have hpow : ((Lvc + 1 : ℕ) : ℝ) ≤ ((Lvc + 1 : ℕ) : ℝ) ^ 2 := by
        simpa only [pow_one] using pow_le_pow_right₀ hL_ge1 (by decide : 1 ≤ 2)
      linarith
    have h1 := mul_le_mul hLsq hN_r (Nat.cast_nonneg _) (by positivity)
    linarith [h1, hU_ge_nL2]
  have hlin2 : 30 * (N : ℝ) ≤ 30 * U := by
    have h1 := mul_le_mul hN_r hLsq_ge1 (by norm_num) (Nat.cast_nonneg _)
    linarith [h1, hU_ge_nL2]
  have hcast : ((50000 * K : ℕ) : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
      (vc : ℝ) * ((Lvc + 1 : ℕ) : ℝ) ^ 2 = 50000 * U := by
    dsimp only [U]; push_cast; ring
  rw [hcast]; linarith [htot_r, hterm1, hlin1, hlin2, hU_ge1]

private theorem perim_time_sum_pos {t_mx t_init t_st t_k t_rl A B N : ℕ}
    (h1 : t_mx ≤ 1 + 1 + (N - 1) * (7 + 3 + 15) + (3 + 3))
    (h2 : t_init ≤ 28) (h3 : t_st ≤ A + 60) (h4 : t_k ≤ 12)
    (h5 : t_rl ≤ 1 + 1 + B + (3 + 3)) :
    1 + 3 + (2 + (3 + (t_mx + (3 + (5 + (2 + (t_init +
      (1 + 3 + (t_st + (t_k + (5 + (4 + (5 + (5 + t_rl)))))))))))))) ≤
      B + A + 30 * N + 200 := by
  omega

private theorem perim_time_sum_flat {t_mx t_init A B N : ℕ}
    (h1 : t_mx ≤ 1 + 1 + (N - 1) * (7 + 3 + 15) + (3 + 3))
    (h2 : t_init ≤ 28) :
    1 + 3 + (2 + (3 + (t_mx + (3 + (5 + (2 + (t_init + (1 + 3 + 0)))))))) ≤
      B + A + 30 * N + 200 := by
  omega

/-! ## Section 2: Full Perimeter FPTAS Program (`fptasPerimStmt`) and Theorem 3 -/

/-- Full deterministic pure algebraic Real-RAM (`Stmt false`) `(1 - ε)`-approximation algorithm for
the largest-perimeter convex `≤ k`-gon in a 1.5D terrain (**Theorem 3**, `thm:kgon`).
For `k = 2`, runs the exact `O(n)` diameter algorithm `diameterProg` (Theorem 2).
For `3 ≤ k`, initializes with the better of `baseSeg T` and the tallest vertical segment, and when
`0 < terrainHeight T` builds the static lower-hull segment tree and sweeps all `2 ≤ r ≤ min k (m+3)`
grid-cell subsets via `combOdometerLoop perimEvalBodyStmt`. -/
@[expose] def fptasPerimStmt : Stmt false :=
  .ite (.neq (.reg 1) (.const 2))
    (seqList [
      .setN 1 (.const 0),
      .setR 0 (.const 0),
      diameterProg,
      .storeR 14 (.const 0) (.reg 1),
      .storeR 15 (.const 0) (.reg 2),
      .storeR 14 (.const 1) (.reg 3),
      .storeR 15 (.const 1) (.reg 4),
      .setN 31 (.const 2),
      .setR 31 (.mul (.const 2) (.reg 0))
    ])
    (seqList [
      .setN 7 (.const 0),
      .setR 3 (.load 1 (.const 0)),
      Stmt.forRange 11 (.const 1) (.add (.reg 0) (.const 1)) (
        Stmt.ifThen (.rlt (.reg 3) (.load 1 (.reg 11))) (seqList [
          .setR 3 (.load 1 (.reg 11)),
          .setN 7 (.reg 11)
        ])
      ),
      .setR 1 (.load 0 (.const 0)),
      .setR 2 (.sub (.load 0 (.reg 0)) (.reg 1)),
      .setN 31 (.const 2),
      .ite (.rle (.reg 3) (.reg 2))
        (seqList [
          .storeR 14 (.const 0) (.reg 1),
          .storeR 15 (.const 0) (.const 0),
          .storeR 14 (.const 1) (.load 0 (.reg 0)),
          .storeR 15 (.const 1) (.const 0),
          .setR 31 (.mul (.const 2) (.reg 2))
        ])
        (seqList [
          .storeR 14 (.const 0) (.load 0 (.reg 7)),
          .storeR 15 (.const 0) (.const 0),
          .storeR 14 (.const 1) (.load 0 (.reg 7)),
          .storeR 15 (.const 1) (.reg 3),
          .setR 31 (.mul (.const 2) (.reg 3))
        ]),
      Stmt.ifThen (.rlt (.const 0) (.reg 3)) (seqList [
        buildSegTreeStmt,
        .ite (.nle (.reg 1) (.add (.reg 0) (.const 3)))
          (.setN 3 (.reg 1))
          (.setN 3 (.add (.reg 0) (.const 3))),
        .setN 4 (.ceil (.div (.const 16) (.reg 0))),
        .setN 6 (.mul (.reg 4) (.reg 4)),
        .setR 4 (.div (.reg 2) (.ofNat (.reg 4))),
        .setR 5 (.div (.reg 3) (.ofNat (.reg 4))),
        Stmt.forRange 8 (.const 2) (.add (.reg 3) (.const 1))
          (combOdometerLoop perimEvalBodyStmt)
      ])
    ])

/-- Full Hoare correctness, `(1 - ε)` approximation, time, and space verification of
`fptasPerimStmt`. -/
theorem exec_fptasPerimStmt (T : Terrain) {k : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ σ' steps, Exec fptasPerimStmt (RealRAMState.ofTerrainParam T k ε) σ' steps ∧
      let ws : List Point := List.ofFn fun i : Fin (σ'.regN 31) ↦
        mkPt (σ'.arrR 14 i.val) (σ'.arrR 15 i.val)
      IsConvexPolygonInTerrain T k ws ∧
      (1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws ∧
      σ'.regR 31 = polyPerimeter ws ∧
      (steps : ℝ) ≤ ((50000 * perimCombConst : ℕ) : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
        (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 ∧
      σ'.liveSpace ≤ 60 * T.vertexCount ^ 2 := by
  set σ₀ := RealRAMState.ofTerrainParam T k ε
  have hvc := T.vertexCount_bounds
  have hvc3 := T.three_le_vertexCount
  have hcb_k2 : costB (.neq (.reg 1) (.const 2)) = 3 := rfl
  by_cases hk2 : k = 2
  · -- Exact `O(n)` branch via `diameterProg` (Theorem 2)!
    subst hk2
    have hct : evalB (.neq (.reg 1) (.const 2)) σ₀ = true := by
      simp [evalN, σ₀]
    let sa := σ₀.writeRegN 1 0
    let sb := sa.writeRegR 0 0
    have hea : Exec (b := false) (.setN 1 (.const 0)) σ₀ sa 2 := .setN _ _ _
    have heb : Exec (b := false) (.setR 0 (.const 0)) sa sb 2 := .setR _ _ _
    have hsb_eq : sb = RealRAMState.ofTerrain T := RealRAMState.ofTerrainParam_reset_eq T 2 ε
    obtain ⟨sd, t_d, he_d, hdiam, _, hR0_d, _, _, ht_d, hsp_d⟩ := exec_diameterProg T
    rw [← hsb_eq] at he_d
    set p := mkPt (sd.regR 1) (sd.regR 2)
    set q := mkPt (sd.regR 3) (sd.regR 4)
    let s1 := sd.writeArrR 14 0 (sd.regR 1)
    let s2 := s1.writeArrR 15 0 (sd.regR 2)
    let s3 := s2.writeArrR 14 1 (sd.regR 3)
    let s4 := s3.writeArrR 15 1 (sd.regR 4)
    let s5 := s4.writeRegN 31 2
    let s6 := s5.writeRegR 31 (2 * sd.regR 0)
    have h1 : Exec (b := false) (.storeR 14 (.const 0) (.reg 1)) sd s1 3 := .storeR _ _ _ _
    have h2 : Exec (b := false) (.storeR 15 (.const 0) (.reg 2)) s1 s2 3 := .storeR _ _ _ _
    have h3 : Exec (b := false) (.storeR 14 (.const 1) (.reg 3)) s2 s3 3 := .storeR _ _ _ _
    have h4 : Exec (b := false) (.storeR 15 (.const 1) (.reg 4)) s3 s4 3 := .storeR _ _ _ _
    have h5 : Exec (b := false) (.setN 31 (.const 2)) s4 s5 2 := .setN _ _ _
    have h6 : Exec (b := false) (.setR 31 (.mul (.const 2) (.reg 0))) s5 s6 4 := .setR _ _ _
    have hws_eq :
        List.ofFn (fun i : Fin (s6.regN 31) ↦ mkPt (s6.arrR 14 i.val) (s6.arrR 15 i.val)) =
          [p, q] := by
      apply List.ext_getElem (by simp [s6, s5])
      intro j hj1 _
      have hj2 : j = 0 ∨ j = 1 := by simp [s6, s5] at hj1; omega
      rcases hj2 with rfl | rfl <;> simp [s6, s5, s4, s3, s2, s1, p, q]
    have hws_poly : IsConvexPolygonInTerrain T 2 [p, q] := by
      refine ⟨by simp, Or.inl (by simp), ?_⟩
      have hset : ({r | r ∈ ([p, q] : List Point)} : Set Point) = {p, q} := by
        ext r; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hset, convexHull_pair]; exact hdiam.1
    have hper : polyPerimeter [p, q] = 2 * terrainDiameter T := by
      rw [polyPerimeter_two, hdiam.2]
    have happrox : (1 - ε) * maxKGonPerimeter T 2 ≤ polyPerimeter [p, q] := by
      have hle := maxKGonPerimeter_two_le_two_mul_diameter T
      have hpos := maxKGonPerimeter_pos T (le_refl 2)
      rw [hper]; nlinarith
    have hspace : s6.liveSpace ≤ 60 * T.vertexCount ^ 2 := by
      have hsp_inc : s6.liveSpace ≤ sd.liveSpace + 6 := by
        have hstep := RealRAMState.liveSpace_writeArrR_le
        have ha1 : s1.liveSpace ≤ sd.liveSpace + 1 := hstep sd 14 0 (sd.regR 1)
        have ha2 : s2.liveSpace ≤ s1.liveSpace + 1 := hstep s1 15 0 (sd.regR 2)
        have ha3 : s3.liveSpace ≤ s2.liveSpace + 2 := hstep s2 14 1 (sd.regR 3)
        have ha4 : s4.liveSpace ≤ s3.liveSpace + 2 := hstep s3 15 1 (sd.regR 4)
        change s4.liveSpace ≤ sd.liveSpace + 6
        omega
      have hsq : T.vertexCount ≤ T.vertexCount ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      have h9 : 9 ≤ T.vertexCount ^ 2 := by rw [sq]; exact Nat.mul_le_mul hvc3 hvc3
      omega
    have htime : ((1 + costB (.neq (.reg 1) (.const 2)) +
        (2 + (2 + (t_d + (3 + (3 + (3 + (3 + (2 + 4)))))))) : ℕ) : ℝ) ≤
        ((50000 * perimCombConst : ℕ) : ℝ) * (2 : ℝ) ^ 10 * ε ^ (-(2 * (2 : ℤ))) *
          (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : 1 + costB (.neq (.reg 1) (.const 2)) +
          (2 + (2 + (t_d + (3 + (3 + (3 + (3 + (2 + 4)))))))) ≤ 1700 * T.vertexCount := by
        rw [hcb_k2]; omega
      have hreal : ((1 + costB (.neq (.reg 1) (.const 2)) +
          (2 + (2 + (t_d + (3 + (3 + (3 + (3 + (2 + 4)))))))) : ℕ) : ℝ) ≤
          1700 * (T.vertexCount : ℝ) := by exact_mod_cast hnat
      have hK_ge1 : (1 : ℝ) ≤ (perimCombConst : ℝ) := Nat.one_le_cast.mpr one_le_perimCombConst
      have heps_ge1 : (1 : ℝ) ≤ ε ^ (-(2 * (2 : ℤ))) := by
        rw [zpow_neg]
        refine (one_le_inv₀ (zpow_pos hε _)).mpr ?_
        exact_mod_cast pow_le_one₀ hε.le hε1 (n := 4)
      have hLsq : (1 : ℝ) ≤ ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_pos (Nat.clog 2 T.vertexCount))
      have hfac1 : (1 : ℝ) ≤ (perimCombConst : ℝ) * ε ^ (-(2 * (2 : ℤ))) :=
        one_le_mul_of_one_le_of_one_le hK_ge1 heps_ge1
      have hfac2 : (1 : ℝ) ≤ ((perimCombConst : ℝ) * ε ^ (-(2 * (2 : ℤ)))) *
          ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hfac1 hLsq
      have hmul := mul_le_mul_of_nonneg_left hfac2 (by positivity : (0 : ℝ) ≤ (T.vertexCount : ℝ))
      have hcast : ((50000 * perimCombConst : ℕ) : ℝ) * (2 : ℝ) ^ 10 * ε ^ (-(2 * (2 : ℤ))) *
          (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 =
          50000 * 1024 * ((T.vertexCount : ℝ) * (((perimCombConst : ℝ) * ε ^ (-(2 * (2 : ℤ)))) *
            ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2)) := by push_cast; ring
      rw [hcast]; linarith
    refine ⟨s6, _, by
        unfold fptasPerimStmt; simp only [seqList_cons_cons, seqList_singleton]
        exact .iteTrue hct (.seq hea (.seq heb (.seq he_d (.seq h1 (.seq h2 (.seq h3
          (.seq h4 (.seq h5 h6)))))))),
      by rw [hws_eq]; exact hws_poly,
      by rw [hws_eq]; exact happrox,
      by rw [hws_eq, hper]; simp [s6, hR0_d],
      htime, hspace⟩
  · -- General `3 ≤ k` FPTAS branch!
    have hk3 : 3 ≤ k := by omega
    have hcf : evalB (.neq (.reg 1) (.const 2)) σ₀ = false := by
      simp [evalN, σ₀, hk2]
    set N := T.m + 1
    set L := Nat.clog 2 N
    set k_eff := min k (T.m + 3)
    set M := Nat.ceil (16 / ε)
    set totalGrid := M * M
    have hT0 : TerrainLoaded T σ₀ :=
      ⟨by simp [σ₀],
        fun i ↦ by
          have hi : i.val ≤ T.m := Nat.lt_succ_iff.mp i.isLt
          simp [σ₀, hi],
        fun i ↦ by
          have hi : i.val ≤ T.m := Nat.lt_succ_iff.mp i.isLt
          simp [σ₀, hi]⟩
    have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos (by norm_num) hε)
    have hk_eff_ge3 : 3 ≤ k_eff := le_min hk3 (by omega)
    have hk_eff_le : k_eff ≤ k := Nat.min_le_left _ _
    have hk_eff_le_m3 : k_eff ≤ T.m + 3 := Nat.min_le_right _ _
    -- Phase 1: Scan `arrR 1[0..T.m]` to find `terrainHeight T` and its argmax `iMax`.
    let p1a := σ₀.writeRegN 7 0
    let p1b := p1a.writeRegR 3 (T.ys ⟨0, by omega⟩)
    have hep1a : Exec (b := false) (.setN 7 (.const 0)) σ₀ p1a 2 := .setN _ _ _
    have hep1b : Exec (b := false) (.setR 3 (.load 1 (.const 0))) p1a p1b 3 := by
      have h := Exec.setR (b := false) 3 (.load 1 (.const 0)) p1a
      have hv : evalR (.load 1 (.const 0)) p1a = T.ys ⟨0, by omega⟩ := by
        simp [evalR, evalN, p1a, hT0.2.2 ⟨0, by omega⟩]
      rwa [hv] at h
    let MaxInv : ℕ → RealRAMState → Prop := fun j σ ↦
      1 ≤ j ∧ j ≤ N ∧
      σ.regN 7 < j ∧
      (∀ hi : σ.regN 7 < N, σ.regR 3 = T.ys ⟨σ.regN 7, hi⟩) ∧
      (∀ i : Fin N, i.val < j → T.ys i ≤ σ.regR 3) ∧
      σ.arrR = σ₀.arrR ∧ σ.highR = σ₀.highR ∧ σ.arrN = σ₀.arrN ∧ σ.highN = σ₀.highN ∧
      (∀ r : Fin 32, r ≠ 3 → σ.regR r = σ₀.regR r) ∧
      (∀ r : Fin 32, r ≠ 7 → r ≠ 11 → σ.regN r = σ₀.regN r)
    have hp1_init : MaxInv 1 (p1b.writeRegN 11 1) :=
      ⟨le_refl 1, by omega, by simp [p1b, p1a],
        fun hi ↦ by simp [p1b, p1a],
        fun i hi ↦ by
          have hi0 : i = ⟨0, by dsimp [N]; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi0]; simp [p1b],
        rfl, rfl, rfl, rfl, fun r h3 ↦ by simp [p1b, p1a, h3],
        fun r h7 h11 ↦ by simp [p1b, p1a, h7, h11]⟩
    have hmax_loop := exec_forRange (b := false) (r := 11) (lo := .const 1)
      (hi := .add (.reg 0) (.const 1))
      (body := Stmt.ifThen (.rlt (.reg 3) (.load 1 (.reg 11))) (seqList [
        .setR 3 (.load 1 (.reg 11)),
        .setN 7 (.reg 11)
      ])) MaxInv 15 p1b (by simp [evalN, p1b, p1a, hT0.1]) (by simp [evalN]) hp1_init
      (fun j σ hj_lo hj_lt h11 _ hMI ↦ by
        rcases hMI with ⟨hj1, _, h7lt, h7y, hmax_p, hAR, hHR, hAN, hHN, hRR, hRN⟩
        have hj_N : j < N := by
          have : evalN (.add (.reg 0) (.const 1)) p1b = N := by
            simp [evalN, p1b, p1a, hT0.1, N]
          omega
        let jF : Fin N := ⟨j, hj_N⟩
        have hcb : costB (.rlt (.reg 3) (.load 1 (.reg 11))) = 4 := rfl
        have h0σ : σ.regN 0 = T.m := by rw [hRN 0 (by decide) (by decide), hT0.1]
        have h0p : p1b.regN 0 = T.m := by simp [p1b, p1a, hT0.1]
        by_cases hlt : σ.regR 3 < T.ys jF
        · have hct' : evalB (.rlt (.reg 3) (.load 1 (.reg 11))) σ = true := by
            simp [evalR, evalN, h11, hAR, hT0.2.2 jF, jF, hlt]
          let τ1 := σ.writeRegR 3 (T.ys jF)
          let τ2 := τ1.writeRegN 7 j
          have ha : Exec (b := false) (.setR 3 (.load 1 (.reg 11))) σ τ1 3 := by
            have h := Exec.setR (b := false) 3 (.load 1 (.reg 11)) σ
            have hv : evalR (.load 1 (.reg 11)) σ = T.ys jF := by
              simp [evalR, evalN, h11, hAR, hT0.2.2 jF, jF]
            rwa [hv] at h
          have hb : Exec (b := false) (.setN 7 (.reg 11)) τ1 τ2 2 := by
            have h := Exec.setN (b := false) 7 (.reg 11) τ1
            have hv : evalN (.reg 11) τ1 = j := h11
            rwa [hv] at h
          refine ⟨τ2, _, .iteTrue hct' (.seq ha hb), by rw [hcb]; omega,
            by simp [τ2, τ1, h11], by simp [evalN, τ2, τ1, h0σ, h0p],
            by simp [evalN, τ2, τ1, h0σ, h0p],
            ⟨by omega, by omega, by simp [τ2], fun _ ↦ by simp [τ2, τ1, jF],
              fun i hi ↦ ?_, hAR, hHR, hAN, hHN,
              fun r h3 ↦ by simp [τ2, τ1, h3, hRR r h3],
              fun r h7 h11' ↦ by simp [τ2, τ1, h7, h11', hRN r h7 h11']⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | heq
          · exact (hmax_p i h1).trans (by simpa [τ2, τ1] using hlt.le)
          · have : i = jF := Fin.ext heq; subst this; simp [τ2, τ1]
        · have hcf' : evalB (.rlt (.reg 3) (.load 1 (.reg 11))) σ = false := by
            simp [evalR, evalN, h11, hAR, hT0.2.2 jF, jF, hlt]
          refine ⟨σ, _, .iteFalse hcf' (.skip _), by rw [hcb]; omega,
            h11, by simp [evalN, h0σ, h0p], by simp [evalN, h0σ, h0p],
            ⟨by omega, by omega, by simp; omega, fun hi ↦ h7y (by omega),
              fun i hi ↦ ?_, hAR, hHR, hAN, hHN, hRR,
              fun r h7 h11' ↦ by simp [h11', hRN r h7 h11']⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | heq
          · exact hmax_p i h1
          · have : i = jF := Fin.ext heq; subst this; exact le_of_not_gt hlt)
    obtain ⟨p1c, t_mx, he_mx, hM1, _, ht_mx⟩ := hmax_loop
    rcases hM1 with ⟨_, _, h7lt1, h7y1, hmax1, hAR1, hHR1, hAN1, hHN1, hRR1, hRN1⟩
    have hev_hi : evalN (.add (.reg 0) (.const 1)) p1b = N := by
      simp [evalN, p1b, p1a, hT0.1, N]
    simp only [hev_hi] at h7lt1 hmax1 ht_mx
    let iMax : Fin N := ⟨p1c.regN 7, h7lt1⟩
    have hHT_eq : p1c.regR 3 = terrainHeight T := by
      refine le_antisymm ?_ ?_
      · rw [h7y1 h7lt1]; exact ys_le_terrainHeight T iMax
      · exact Finset.sup'_le _ _ fun i _ ↦ hmax1 i i.isLt
    have hiMax_y : T.ys iMax = terrainHeight T := by rw [← hHT_eq]; exact (h7y1 h7lt1).symm
    -- Phase 2: Initialize `regR 1 := T.leftX`, `regR 2 := W_T`, and best polygon to better of
    -- `baseSeg T` and `tallSeg iMax`.
    set W_T := T.rightX - T.leftX
    set H_T := terrainHeight T
    let p2a := p1c.writeRegR 1 T.leftX
    let p2b := p2a.writeRegR 2 W_T
    let p2c := p2b.writeRegN 31 2
    have h0_1c : p1c.regN 0 = T.m := by rw [hRN1 0 (by decide) (by decide), hT0.1]
    have hep2a : Exec (b := false) (.setR 1 (.load 0 (.const 0))) p1c p2a 3 := by
      have h := Exec.setR (b := false) 1 (.load 0 (.const 0)) p1c
      have hv : evalR (.load 0 (.const 0)) p1c = T.leftX := by
        simp [evalR, evalN, hAR1, hT0.2.1 ⟨0, by omega⟩, Terrain.leftX_eq_xs_zero]
      rwa [hv] at h
    have hep2b : Exec (b := false) (.setR 2 (.sub (.load 0 (.reg 0)) (.reg 1))) p2a p2b 5 := by
      have h := Exec.setR (b := false) 2 (.sub (.load 0 (.reg 0)) (.reg 1)) p2a
      have hv : evalR (.sub (.load 0 (.reg 0)) (.reg 1)) p2a = W_T := by
        have hlast := hT0.2.1 (Fin.last T.m)
        simp only [Fin.val_last] at hlast
        simp [evalR, evalN, p2a, h0_1c, hAR1, hlast, Terrain.rightX_eq_xs_last, W_T]
      rwa [hv] at h
    have hep2c : Exec (b := false) (.setN 31 (.const 2)) p2b p2c 2 := .setN _ _ _
    have hPhase2 : ∃ p2 t_init, Exec (b := false)
        (.ite (.rle (.reg 3) (.reg 2))
          (seqList [
            .storeR 14 (.const 0) (.reg 1),
            .storeR 15 (.const 0) (.const 0),
            .storeR 14 (.const 1) (.load 0 (.reg 0)),
            .storeR 15 (.const 1) (.const 0),
            .setR 31 (.mul (.const 2) (.reg 2))
          ])
          (seqList [
            .storeR 14 (.const 0) (.load 0 (.reg 7)),
            .storeR 15 (.const 0) (.const 0),
            .storeR 14 (.const 1) (.load 0 (.reg 7)),
            .storeR 15 (.const 1) (.reg 3),
            .setR 31 (.mul (.const 2) (.reg 3))
          ])) p2c p2 t_init ∧
        BestPerimInv T k_eff p2 ∧
        2 * W_T ≤ p2.regR 31 ∧ 2 * H_T ≤ p2.regR 31 ∧
        TerrainLoaded T p2 ∧ p2.regN 1 = k ∧ p2.regR 0 = ε ∧
        p2.regR 1 = T.leftX ∧ p2.regR 2 = W_T ∧ p2.regR 3 = H_T ∧
        p2.arrN = σ₀.arrN ∧ p2.highN = σ₀.highN ∧
        (∀ id : Fin 16, id ≠ 14 → id ≠ 15 → p2.arrR id = σ₀.arrR id ∧ p2.highR id = σ₀.highR id) ∧
        p2.highR 14 ≤ max (σ₀.highR 14) 2 ∧ p2.highR 15 ≤ max (σ₀.highR 15) 2 ∧
        t_init ≤ 28 := by
      have hcb_le : costB (.rle (.reg 3) (.reg 2)) = 3 := rfl
      have h1_c : p2c.regN 1 = k := by
        simp [p2c, p2b, p2a, hRN1 1 (by decide) (by decide), σ₀]
      have hR0_c : p2c.regR 0 = ε := by
        simp [p2c, p2b, p2a, hRR1 0 (by decide), σ₀]
      have hR1_c : p2c.regR 1 = T.leftX := by simp [p2c, p2b, p2a]
      have hR2_c : p2c.regR 2 = W_T := by simp [p2c, p2b]
      have hR3_c : p2c.regR 3 = H_T := by simp [p2c, p2b, p2a, hHT_eq, H_T]
      by_cases hle : H_T ≤ W_T
      · have hct' : evalB (.rle (.reg 3) (.reg 2)) p2c = true := by
          simp [evalR, hR3_c, hR2_c, hle]
        let q1 := p2c.writeArrR 14 0 T.leftX
        let q2 := q1.writeArrR 15 0 0
        let q3 := q2.writeArrR 14 1 T.rightX
        let q4 := q3.writeArrR 15 1 0
        let q5 := q4.writeRegR 31 (2 * W_T)
        have ha1 : Exec (b := false) (.storeR 14 (.const 0) (.reg 1)) p2c q1 3 := by
          have h := Exec.storeR (b := false) 14 (.const 0) (.reg 1) p2c
          have hv : evalR (.reg 1) p2c = T.leftX := hR1_c
          rwa [hv] at h
        have ha2 : Exec (b := false) (.storeR 15 (.const 0) (.const 0)) q1 q2 3 := .storeR _ _ _ _
        have ha3 : Exec (b := false) (.storeR 14 (.const 1) (.load 0 (.reg 0))) q2 q3 4 := by
          have h := Exec.storeR (b := false) 14 (.const 1) (.load 0 (.reg 0)) q2
          have hv : evalR (.load 0 (.reg 0)) q2 = T.rightX := by
            have hlast := hT0.2.1 (Fin.last T.m)
            simp only [Fin.val_last] at hlast
            simp [evalR, evalN, q2, q1, p2c, p2b, p2a, h0_1c, hAR1, hlast,
              Terrain.rightX_eq_xs_last]
          rwa [hv] at h
        have ha4 : Exec (b := false) (.storeR 15 (.const 1) (.const 0)) q3 q4 3 := .storeR _ _ _ _
        have ha5 : Exec (b := false) (.setR 31 (.mul (.const 2) (.reg 2))) q4 q5 4 := by
          have h := Exec.setR (b := false) 31 (.mul (.const 2) (.reg 2)) q4
          have hv : evalR (.mul (.const 2) (.reg 2)) q4 = 2 * W_T := by
            simp [evalR, q4, q3, q2, q1, hR2_c]
          rwa [hv] at h
        have hws : List.ofFn (fun i : Fin (q5.regN 31) ↦
              mkPt (q5.arrR 14 i.val) (q5.arrR 15 i.val)) = baseSeg T := by
          apply List.ext_getElem (by simp [q5, q4, q3, q2, q1, p2c, baseSeg_eq_pair])
          intro j hj1 _
          have hj2 : j = 0 ∨ j = 1 := by simp [q5, q4, q3, q2, q1, p2c] at hj1; omega
          rcases hj2 with rfl | rfl <;> simp [q5, q4, q3, q2, q1, baseSeg_eq_pair]
        refine ⟨q5, _, .iteTrue hct' (.seq ha1 (.seq ha2 (.seq ha3 (.seq ha4 ha5)))),
          ⟨by rw [hws]; exact baseSeg_valid T (by omega),
            by rw [hws, polyPerimeter_baseSeg]; simp [q5, W_T]⟩,
          by simp [q5], by simp [q5]; linarith,
          ⟨by simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, h0_1c],
            fun i ↦ by simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, hAR1, hT0.2.1 i],
            fun i ↦ by simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, hAR1, hT0.2.2 i]⟩,
          by simp [q5, q4, q3, q2, q1, h1_c], by simp [q5, q4, q3, q2, q1, hR0_c],
          by simp [q5, q4, q3, q2, q1, hR1_c], by simp [q5, q4, q3, q2, q1, hR2_c],
          by simp [q5, q4, q3, q2, q1, hR3_c],
          hAN1, hHN1,
          fun id h14 h15 ↦ by
            simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, h14, h15, hAR1, hHR1],
          by simp only [q5, q4, q3, q2, q1, p2c, p2b, p2a, RealRAMState.writeRegR_highR,
            RealRAMState.writeRegN_highR,
            RealRAMState.writeArrR_highR_ne _ (by decide : (14 : Fin 16) ≠ 15),
            RealRAMState.writeArrR_highR_self, hHR1]; omega,
          by simp only [q5, q4, q3, q2, q1, p2c, p2b, p2a, RealRAMState.writeRegR_highR,
            RealRAMState.writeRegN_highR,
            RealRAMState.writeArrR_highR_ne _ (by decide : (15 : Fin 16) ≠ 14),
            RealRAMState.writeArrR_highR_self, hHR1]; omega,
          by rw [hcb_le]; omega⟩
      · have hcf' : evalB (.rle (.reg 3) (.reg 2)) p2c = false := by
          simp [evalR, hR3_c, hR2_c, hle]
        let q1 := p2c.writeArrR 14 0 (T.xs iMax)
        let q2 := q1.writeArrR 15 0 0
        let q3 := q2.writeArrR 14 1 (T.xs iMax)
        let q4 := q3.writeArrR 15 1 H_T
        let q5 := q4.writeRegR 31 (2 * H_T)
        have ha1 : Exec (b := false) (.storeR 14 (.const 0) (.load 0 (.reg 7))) p2c q1 4 := by
          have h := Exec.storeR (b := false) 14 (.const 0) (.load 0 (.reg 7)) p2c
          have hv : evalR (.load 0 (.reg 7)) p2c = T.xs iMax := by
            simp [evalR, evalN, p2c, p2b, p2a, hAR1, hT0.2.1 iMax, iMax]
          rwa [hv] at h
        have ha2 : Exec (b := false) (.storeR 15 (.const 0) (.const 0)) q1 q2 3 := .storeR _ _ _ _
        have ha3 : Exec (b := false) (.storeR 14 (.const 1) (.load 0 (.reg 7))) q2 q3 4 := by
          have h := Exec.storeR (b := false) 14 (.const 1) (.load 0 (.reg 7)) q2
          have hv : evalR (.load 0 (.reg 7)) q2 = T.xs iMax := by
            simp [evalR, evalN, q2, q1, p2c, p2b, p2a, hAR1, hT0.2.1 iMax, iMax]
          rwa [hv] at h
        have ha4 : Exec (b := false) (.storeR 15 (.const 1) (.reg 3)) q3 q4 3 := by
          have h := Exec.storeR (b := false) 15 (.const 1) (.reg 3) q3
          have hv : evalR (.reg 3) q3 = H_T := by simp [evalR, q3, q2, q1, hR3_c]
          rwa [hv] at h
        have ha5 : Exec (b := false) (.setR 31 (.mul (.const 2) (.reg 3))) q4 q5 4 := by
          have h := Exec.setR (b := false) 31 (.mul (.const 2) (.reg 3)) q4
          have hv : evalR (.mul (.const 2) (.reg 3)) q4 = 2 * H_T := by
            simp [evalR, q4, q3, q2, q1, hR3_c]
          rwa [hv] at h
        have hws : List.ofFn (fun i : Fin (q5.regN 31) ↦
              mkPt (q5.arrR 14 i.val) (q5.arrR 15 i.val)) =
            [mkPt (T.xs iMax) 0, mkPt (T.xs iMax) (T.ys iMax)] := by
          apply List.ext_getElem (by simp [q5, q4, q3, q2, q1, p2c])
          intro j hj1 _
          have hj2 : j = 0 ∨ j = 1 := by simp [q5, q4, q3, q2, q1, p2c] at hj1; omega
          rcases hj2 with rfl | rfl <;> simp [q5, q4, q3, q2, q1, hiMax_y, H_T]
        refine ⟨q5, _, .iteFalse hcf' (.seq ha1 (.seq ha2 (.seq ha3 (.seq ha4 ha5)))),
          ⟨by rw [hws]; exact tallSeg_valid T iMax (by omega),
            by rw [hws, polyPerimeter_tallSeg, hiMax_y]; simp [q5, H_T]⟩,
          by simp [q5]; linarith, by simp [q5],
          ⟨by simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, h0_1c],
            fun i ↦ by simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, hAR1, hT0.2.1 i],
            fun i ↦ by simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, hAR1, hT0.2.2 i]⟩,
          by simp [q5, q4, q3, q2, q1, h1_c], by simp [q5, q4, q3, q2, q1, hR0_c],
          by simp [q5, q4, q3, q2, q1, hR1_c], by simp [q5, q4, q3, q2, q1, hR2_c],
          by simp [q5, q4, q3, q2, q1, hR3_c],
          hAN1, hHN1,
          fun id h14 h15 ↦ by
            simp [q5, q4, q3, q2, q1, p2c, p2b, p2a, h14, h15, hAR1, hHR1],
          by simp only [q5, q4, q3, q2, q1, p2c, p2b, p2a, RealRAMState.writeRegR_highR,
            RealRAMState.writeRegN_highR,
            RealRAMState.writeArrR_highR_ne _ (by decide : (14 : Fin 16) ≠ 15),
            RealRAMState.writeArrR_highR_self, hHR1]; omega,
          by simp only [q5, q4, q3, q2, q1, p2c, p2b, p2a, RealRAMState.writeRegR_highR,
            RealRAMState.writeRegN_highR,
            RealRAMState.writeArrR_highR_ne _ (by decide : (15 : Fin 16) ≠ 14),
            RealRAMState.writeArrR_highR_self, hHR1]; omega,
          by rw [hcb_le]; omega⟩
    obtain ⟨p2, t_init, he_init, hBest2, hW2, hH2, hT2, h1_2, hR0_2, hR1_2, hR2_2, hR3_2,
      hAN2, hHN2, hAR2, hH14_2, hH15_2, ht_init⟩ := hPhase2
    -- Common time/space quantities:
    let S_choose : ℕ := ∑ r ∈ Finset.range (k_eff + 1), totalGrid.choose r
    let B_body : ℕ := N * ((510 * (L + 1) ^ 2 + 330) * (k_eff + 1) ^ 2 + 720 * k_eff + 520) + 150
    let B_step : ℕ := B_body + 45 * k_eff + 55
    let B_rloop : ℕ := S_choose * B_step + 15 * k_eff + 25
    have hL_le_N : L ≤ N := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := N)).le
    have hLN_le_sq : (L + 1) * N ≤ 2 * T.vertexCount ^ 2 := by
      have h1 := Nat.mul_le_mul_right N (show L + 1 ≤ N + 1 by omega)
      have h2 := Nat.mul_le_mul (show N + 1 ≤ 2 * T.vertexCount by omega) hvc.1
      have h3 : (2 * T.vertexCount) * T.vertexCount = 2 * T.vertexCount ^ 2 := by ring
      omega
    have h3vc : 3 * T.vertexCount ≤ T.vertexCount ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ hvc3
    have h9 : 9 ≤ T.vertexCount ^ 2 := by rw [sq]; exact Nat.mul_le_mul hvc3 hvc3
    have hc1 : costN (.const 1) = 1 := rfl
    have hc_hi1 : costN (.add (.reg 0) (.const 1)) = 3 := rfl
    have hev_lo1 : evalN (.const 1) p1b = 1 := rfl
    simp only [hc1, hc_hi1, hev_lo1] at ht_mx
    have hcb_ht : costB (.rlt (.const 0) (.reg 3)) = 3 := rfl
    -- Phase 3: Branch on `0 < H_T` (`0 < terrainHeight T`).
    by_cases hHT_pos : 0 < H_T
    · have hct_ht : evalB (.rlt (.const 0) (.reg 3)) p2 = true := by
        simp [evalR, hR3_2, hHT_pos]
      obtain ⟨s1, t_st, he_st, hST1, hAN1', hH4_1, hH5_1, hAR1', hHR1', hRR1', hRN_lo1, hRN_hi1,
        ht_st⟩ := exec_buildSegTreeStmt T p2 hT2
      have hBest_s1 : BestPerimInv T k_eff s1 := by
        simpa [bestPerimInv_iff, hRN_hi1 31 (by decide), hRR1', hAR1'] using hBest2
      have h1_s1 : s1.regN 1 = k := by rw [hRN_lo1 1 (by decide) (by decide) (by decide), h1_2]
      let s2 := s1.writeRegN 3 k_eff
      have he_k : ∃ t_k, Exec (b := false)
          (.ite (.nle (.reg 1) (.add (.reg 0) (.const 3)))
            (.setN 3 (.reg 1)) (.setN 3 (.add (.reg 0) (.const 3)))) s1 s2 t_k ∧ t_k ≤ 12 := by
        have hc : costB (.nle (.reg 1) (.add (.reg 0) (.const 3))) = 5 := rfl
        by_cases hle : k ≤ T.m + 3
        · have hctk : evalB (.nle (.reg 1) (.add (.reg 0) (.const 3))) s1 = true := by
            simp [evalN, h1_s1, hST1.1.1, hle]
          have h := Exec.setN (b := false) 3 (.reg 1) s1
          have hv : evalN (.reg 1) s1 = k_eff := by
            dsimp only [k_eff]; rw [evalN, h1_s1, Nat.min_eq_left hle]
          rw [hv] at h
          have hcn : costN (.reg 1) = 1 := rfl
          exact ⟨_, .iteTrue hctk h, by rw [hc, hcn]; omega⟩
        · have hcfk : evalB (.nle (.reg 1) (.add (.reg 0) (.const 3))) s1 = false := by
            simp [evalN, h1_s1, hST1.1.1, hle]
          have h := Exec.setN (b := false) 3 (.add (.reg 0) (.const 3)) s1
          have hv : evalN (.add (.reg 0) (.const 3)) s1 = k_eff := by
            dsimp only [k_eff]; simp [evalN, hST1.1.1, Nat.min_eq_right (by omega : T.m + 3 ≤ k)]
          rw [hv] at h
          have hcn : costN (.add (.reg 0) (.const 3)) = 3 := rfl
          exact ⟨_, .iteFalse hcfk h, by rw [hc, hcn]; omega⟩
      obtain ⟨t_k, he_keff, ht_k⟩ := he_k
      let s3 := s2.writeRegN 4 M
      let s4 := s3.writeRegN 6 totalGrid
      let s5 := s4.writeRegR 4 (W_T / (M : ℝ))
      let s6 := s5.writeRegR 5 (H_T / (M : ℝ))
      have he_M : Exec (b := false) (.setN 4 (.ceil (.div (.const 16) (.reg 0)))) s2 s3 5 := by
        have h := Exec.setN (b := false) 4 (.ceil (.div (.const 16) (.reg 0))) s2
        have hv : evalN (.ceil (.div (.const 16) (.reg 0))) s2 = M := by
          simp [evalN, evalR, s2, hRR1', hR0_2, M]
        rwa [hv] at h
      have he_G : Exec (b := false) (.setN 6 (.mul (.reg 4) (.reg 4))) s3 s4 4 := by
        have h := Exec.setN (b := false) 6 (.mul (.reg 4) (.reg 4)) s3
        have hv : evalN (.mul (.reg 4) (.reg 4)) s3 = totalGrid := by simp [evalN, s3, totalGrid]
        rwa [hv] at h
      have he_dx : Exec (b := false) (.setR 4 (.div (.reg 2) (.ofNat (.reg 4)))) s4 s5 5 := by
        have h := Exec.setR (b := false) 4 (.div (.reg 2) (.ofNat (.reg 4))) s4
        have hv : evalR (.div (.reg 2) (.ofNat (.reg 4))) s4 = W_T / (M : ℝ) := by
          simp [evalR, evalN, s4, s3, s2, hRR1', hR2_2]
        rwa [hv] at h
      have he_dy : Exec (b := false) (.setR 5 (.div (.reg 3) (.ofNat (.reg 4)))) s5 s6 5 := by
        have h := Exec.setR (b := false) 5 (.div (.reg 3) (.ofNat (.reg 4))) s5
        have hv : evalR (.div (.reg 3) (.ofNat (.reg 4))) s5 = H_T / (M : ℝ) := by
          simp [evalR, evalN, s5, s4, s3, s2, hRR1', hR3_2]
        rwa [hv] at h
      have hST6 : SegTreeInv T s6 :=
        ⟨⟨by simp [s6, s5, s4, s3, s2, hST1.1.1], hST1.1.2.1, hST1.1.2.2⟩,
          by simp [s6, s5, s4, s3, s2, hST1.2.1],
          by simp [s6, s5, s4, s3, s2, hST1.2.2.1], hST1.2.2.2⟩
      have hBest6 : BestPerimInv T k_eff s6 := by
        simpa [bestPerimInv_iff, s6, s5, s4, s3, s2] using hBest_s1
      have hR31_6 : s6.regR 31 = p2.regR 31 := by simp [s6, s5, s4, s3, s2, hRR1']
      let RInv : ℕ → RealRAMState → Prop := fun r τ ↦
        SegTreeInv T τ ∧ BestPerimInv T k_eff τ ∧
        p2.regR 31 ≤ τ.regR 31 ∧
        τ.regN 3 = k_eff ∧ τ.regN 4 = M ∧ τ.regN 6 = totalGrid ∧
        τ.regR 1 = T.leftX ∧ τ.regR 4 = W_T / (M : ℝ) ∧ τ.regR 5 = H_T / (M : ℝ) ∧
        (∀ id : Fin 16, id ≠ 3 → id ≠ 6 → id ≠ 7 → id ≠ 8 → id ≠ 9 →
          τ.arrN id = s6.arrN id ∧ τ.highN id = s6.highN id) ∧
        τ.highN 3 ≤ max (s6.highN 3) k_eff ∧
        τ.highN 6 ≤ max (s6.highN 6) k_eff ∧
        τ.highN 7 ≤ max (s6.highN 7) k_eff ∧
        τ.highN 8 ≤ max (s6.highN 8) k_eff ∧
        τ.highN 9 ≤ max (s6.highN 9) T.m ∧
        (∀ id : Fin 16, τ.highR id ≤ max (s6.highR id) (max k_eff T.m)) ∧
        ∀ idxs : List ℕ, idxs.Pairwise (· < ·) → 2 ≤ idxs.length → idxs.length < r →
          (∀ idx ∈ idxs, idx < totalGrid) →
          ∀ (e : Fin T.m) (lo hi : ℝ),
            let cols := groupCellsByCol M idxs
            let t := peakColIdx cols
            peakFeasibleInterval T M cols t e = some (lo, hi) → lo ≤ hi →
            let pts := buildPerimPoints T M cols t lo
            (∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) →
            polyPerimeter (andrewHull (lexSortDedup pts)) ≤ τ.regR 31
      have h6_init : RInv 2 (s6.writeRegN 8 2) :=
        ⟨⟨⟨by simp [hST6.1.1], hST6.1.2.1, hST6.1.2.2⟩, by simp [hST6.2.1],
            by simp [hST6.2.2.1], hST6.2.2.2⟩,
          by simpa [bestPerimInv_iff] using hBest6, by simp [hR31_6],
          by simp [s6, s5, s4, s3, s2], by simp [s6, s5, s4, s3], by simp [s6, s5, s4],
          by simp [s6, s5, s4, s3, s2, hRR1', hR1_2], by simp [s6, s5], by simp [s6],
          fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩,
          le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _,
          fun _ ↦ le_max_left _ _,
          fun _ _ h2 hlt ↦ by omega⟩
      have h3_s6 : s6.regN 3 = k_eff := by simp [s6, s5, s4, s3, s2]
      have hRloop := exec_forRange (b := false) (r := 8) (lo := .const 2)
        (hi := .add (.reg 3) (.const 1)) (body := combOdometerLoop perimEvalBodyStmt)
        RInv B_rloop s6 (by simp [evalN, h3_s6]; omega) (by simp [evalN]) h6_init
        (fun r τ hr_lo hr_hi h8 _ hRI ↦ by
          rcases hRI with ⟨hSTτ, hBestτ, hmonoτ, h3τ, h4τ, h6τ, hR1τ, hR4τ, hR5τ, hANτ,
            hH3τ, hH6τ, hH7τ, hH8τ, hH9τ, hHRτ, hDoneτ⟩
          have hr_ge2 : 2 ≤ r := by simpa [evalN] using hr_lo
          have hr_le_k : r ≤ k_eff := by simp [evalN, h3_s6] at hr_hi; omega
          let OdoInv : RealRAMState → Prop := fun ρ ↦
            SegTreeInv T ρ ∧ BestPerimInv T k_eff ρ ∧
            τ.regR 31 ≤ ρ.regR 31 ∧
            ρ.regN 3 = k_eff ∧ ρ.regN 4 = M ∧ ρ.regN 6 = totalGrid ∧ ρ.regN 8 = r ∧
            ρ.regR 1 = T.leftX ∧ ρ.regR 4 = W_T / (M : ℝ) ∧ ρ.regR 5 = H_T / (M : ℝ) ∧
            (∀ id : Fin 16, id ≠ 3 → id ≠ 6 → id ≠ 7 → id ≠ 8 → id ≠ 9 →
              ρ.arrN id = s6.arrN id ∧ ρ.highN id = s6.highN id) ∧
            ρ.highN 3 ≤ max (s6.highN 3) k_eff ∧
            ρ.highN 6 ≤ max (s6.highN 6) k_eff ∧
            ρ.highN 7 ≤ max (s6.highN 7) k_eff ∧
            ρ.highN 8 ≤ max (s6.highN 8) k_eff ∧
            ρ.highN 9 ≤ max (s6.highN 9) T.m ∧
            (∀ id : Fin 16, ρ.highR id ≤ max (s6.highR id) (max k_eff T.m))
          let DoneC : List ℕ → RealRAMState → Prop := fun idxs ρ ↦
            ∀ (e : Fin T.m) (lo hi : ℝ),
              let cols := groupCellsByCol M idxs
              let t := peakColIdx cols
              peakFeasibleInterval T M cols t e = some (lo, hi) → lo ≤ hi →
              let pts := buildPerimPoints T M cols t lo
              (∀ p ∈ pts, ∀ q ∈ pts, T.Visible p q) →
              polyPerimeter (andrewHull (lexSortDedup pts)) ≤ ρ.regR 31
          have hodo := exec_combOdometerLoop (body := perimEvalBodyStmt) (N := totalGrid) (r := r)
            (B := B_body) OdoInv DoneC τ h6τ h8
            (fun ρ hANρ hH3ρ hARρ hHRρ hRRρ hRNρ ↦
              ⟨⟨⟨by rw [hRNρ 0 (by decide) (by decide)]; exact hSTτ.1.1,
                  fun j ↦ by rw [hARρ]; exact hSTτ.1.2.1 j,
                  fun j ↦ by rw [hARρ]; exact hSTτ.1.2.2 j⟩,
                by rw [hRNρ 2 (by decide) (by decide)]; exact hSTτ.2.1,
                by rw [hRNρ 5 (by decide) (by decide)]; exact hSTτ.2.2.1,
                fun lev hlev bk hbk ↦ by
                  have h0 := hSTτ.2.2.2 lev hlev bk hbk
                  simpa [blockHullInv_iff, hARρ, (hANρ 4 (by decide)).1,
                    (hANρ 5 (by decide)).1] using h0⟩,
                by simpa [bestPerimInv_iff, hRNρ 31 (by decide) (by decide), hRRρ,
                  hARρ] using hBestτ,
                by rw [hRRρ],
                by rw [hRNρ 3 (by decide) (by decide), h3τ],
                by rw [hRNρ 4 (by decide) (by decide), h4τ],
                by rw [hRNρ 6 (by decide) (by decide), h6τ],
                by rw [hRNρ 8 (by decide) (by decide), h8],
                by rw [hRRρ, hR1τ], by rw [hRRρ, hR4τ], by rw [hRRρ, hR5τ],
                fun id h3 h6 h7 h8' h9 ↦ by
                  rw [(hANρ id h3).1, (hANρ id h3).2]; exact hANτ id h3 h6 h7 h8' h9,
                hH3ρ.trans (max_le hH3τ (le_max_of_le_right hr_le_k)),
                by rw [(hANρ 6 (by decide)).2]; exact hH6τ,
                by rw [(hANρ 7 (by decide)).2]; exact hH7τ,
                by rw [(hANρ 8 (by decide)).2]; exact hH8τ,
                by rw [(hANρ 9 (by decide)).2]; exact hH9τ,
                fun id ↦ by rw [hHRρ]; exact hHRτ id⟩)
            (fun ρ₁ ρ₂ hO hANρ hH3ρ hARρ hHRρ hRRρ hRNρ ↦
              ⟨⟨⟨⟨by rw [hRNρ 0 (by decide) (by decide) (by decide) (by decide)]; exact hO.1.1.1,
                    fun j ↦ by rw [hARρ]; exact hO.1.1.2.1 j,
                    fun j ↦ by rw [hARρ]; exact hO.1.1.2.2 j⟩,
                  by rw [hRNρ 2 (by decide) (by decide) (by decide) (by decide)]; exact hO.1.2.1,
                  by rw [hRNρ 5 (by decide) (by decide) (by decide) (by decide)]; exact hO.1.2.2.1,
                  fun lev hlev bk hbk ↦ by
                    have h0 := hO.1.2.2.2 lev hlev bk hbk
                    simpa [blockHullInv_iff, hARρ, (hANρ 4 (by decide)).1,
                      (hANρ 5 (by decide)).1] using h0⟩,
                by simpa [bestPerimInv_iff, hRNρ 31 (by decide) (by decide) (by decide) (by decide),
                    hRRρ, hARρ] using hO.2.1,
                by rw [hRRρ]; exact hO.2.2.1,
                by rw [hRNρ 3 (by decide) (by decide) (by decide) (by decide)]; exact hO.2.2.2.1,
                by rw [hRNρ 4 (by decide) (by decide) (by decide) (by decide)]; exact hO.2.2.2.2.1,
                by rw [hRNρ 6 (by decide) (by decide) (by decide) (by decide)]
                   exact hO.2.2.2.2.2.1,
                by rw [hRNρ 8 (by decide) (by decide) (by decide) (by decide)]
                   exact hO.2.2.2.2.2.2.1,
                by rw [hRRρ]; exact hO.2.2.2.2.2.2.2.1,
                by rw [hRRρ]; exact hO.2.2.2.2.2.2.2.2.1,
                by rw [hRRρ]; exact hO.2.2.2.2.2.2.2.2.2.1,
                fun id h3 h6 h7 h8' h9 ↦ by
                  rw [(hANρ id h3).1, (hANρ id h3).2]
                  exact hO.2.2.2.2.2.2.2.2.2.2.1 id h3 h6 h7 h8' h9,
                hH3ρ.trans (max_le hO.2.2.2.2.2.2.2.2.2.2.2.1 (le_max_of_le_right hr_le_k)),
                by rw [(hANρ 6 (by decide)).2]; exact hO.2.2.2.2.2.2.2.2.2.2.2.2.1,
                by rw [(hANρ 7 (by decide)).2]; exact hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                by rw [(hANρ 8 (by decide)).2]; exact hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                by rw [(hANρ 9 (by decide)).2]; exact hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                fun id ↦ by rw [hHRρ]; exact hO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id⟩,
              fun d hd e lo hi hpi hle hvis ↦ by
                rw [hRRρ]; exact hd e lo hi hpi hle hvis⟩)
            (fun ρ hO h6ρ h8ρ h9ρ hval ↦ by
              rcases hO with ⟨hSTρ, hBestρ, hmρ, h3ρ, h4ρ, _, _, hR1ρ, hR4ρ, hR5ρ, hANρ,
                hH3ρ, hH6ρ, hH7ρ, hH8ρ, hH9ρ, hHRρ⟩
              obtain ⟨ρ₁, dt, he_b, hBest₁, hmono_b, hdone_b, hAN_b, hH6_b, hH7_b, hH8_b, hH9_b,
                hAR_b, hH2_b, hH3_b, hH4_b, hH5_b, hH6r_b, hH7r_b, hH8r_b, hH9r_b, hH14_b, hH15_b,
                hRR_b, hRN_b, hdt_b⟩ :=
                exec_perimEvalBodyStmt T ρ hSTρ hBestρ h4ρ h8ρ (by omega) hr_le_k
                  hR1ρ hR4ρ hR5ρ hval.2.1
              have hdt_le : dt ≤ B_body := by
                have hsq : (r + 1) ^ 2 ≤ (k_eff + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                have hm1 := Nat.mul_le_mul_left (510 * (L + 1) ^ 2 + 330) hsq
                have hm2 := Nat.mul_le_mul_left N (show (510 * (L + 1) ^ 2 + 330) * (r + 1) ^ 2 +
                    720 * r + 520 ≤ (510 * (L + 1) ^ 2 + 330) * (k_eff + 1) ^ 2 +
                    720 * k_eff + 520 by omega)
                exact hdt_b.trans (Nat.add_le_add_right hm2 150)
              have hHR_all₁ : ∀ id : Fin 16, ρ₁.highR id ≤ max (s6.highR id) (max k_eff T.m) := by
                intro id
                have hr_m : r ≤ max k_eff T.m := hr_le_k.trans (le_max_left _ _)
                have hm_m : T.m ≤ max k_eff T.m := le_max_right _ _
                by_cases h2 : id = 2
                · subst h2; exact hH2_b.trans (max_le (hHRρ 2) (le_max_of_le_right hr_m))
                · by_cases h3 : id = 3
                  · subst h3; exact hH3_b.trans (max_le (hHRρ 3) (le_max_of_le_right hr_m))
                  · by_cases h4 : id = 4
                    · subst h4; exact hH4_b.trans (max_le (hHRρ 4) (le_max_of_le_right hr_m))
                    · by_cases h5 : id = 5
                      · subst h5; exact hH5_b.trans (max_le (hHRρ 5) (le_max_of_le_right hr_m))
                      · by_cases h6 : id = 6
                        · subst h6; exact hH6r_b.trans (max_le (hHRρ 6) (le_max_of_le_right hr_m))
                        · by_cases h7 : id = 7
                          · subst h7; exact hH7r_b.trans (max_le (hHRρ 7) (le_max_of_le_right hr_m))
                          · by_cases h8' : id = 8
                            · subst h8'
                              exact hH8r_b.trans (max_le (hHRρ 8) (le_max_of_le_right hm_m))
                            · by_cases h9' : id = 9
                              · subst h9'
                                exact hH9r_b.trans (max_le (hHRρ 9) (le_max_of_le_right hm_m))
                              · by_cases h14 : id = 14
                                · subst h14
                                  exact hH14_b.trans (max_le (hHRρ 14) (le_max_of_le_right hr_m))
                                · by_cases h15 : id = 15
                                  · subst h15
                                    exact hH15_b.trans (max_le (hHRρ 15) (le_max_of_le_right hr_m))
                                  · rw [(hAR_b id h2 h3 h4 h5 h6 h7 h8' h9' h14 h15).2]
                                    exact hHRρ id
              refine ⟨ρ₁, dt, he_b, hdt_le,
                ⟨⟨⟨by rw [hRN_b 0 (by decide) (by decide)]; exact hSTρ.1.1,
                    fun j ↦ by
                      rw [(hAR_b 0 (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide)).1]
                      exact hSTρ.1.2.1 j,
                    fun j ↦ by
                      rw [(hAR_b 1 (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide)).1]
                      exact hSTρ.1.2.2 j⟩,
                  by rw [hRN_b 2 (by decide) (by decide)]; exact hSTρ.2.1,
                  by rw [hRN_b 5 (by decide) (by decide)]; exact hSTρ.2.2.1,
                  fun lev hlev bk hbk ↦ by
                    have h0 := hSTρ.2.2.2 lev hlev bk hbk
                    have ha0 := (hAR_b 0 (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
                    have ha1 := (hAR_b 1 (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
                    have ha4 := (hAN_b 4 (by decide) (by decide) (by decide) (by decide)).1
                    have ha5 := (hAN_b 5 (by decide) (by decide) (by decide) (by decide)).1
                    simpa [blockHullInv_iff, ha0, ha1, ha4, ha5] using h0⟩,
                hBest₁, hmρ.trans hmono_b,
                by rw [hRN_b 3 (by decide) (by decide), h3ρ],
                by rw [hRN_b 4 (by decide) (by decide), h4ρ],
                by rw [hRN_b 6 (by decide) (by decide), h6ρ],
                by rw [hRN_b 8 (by decide) (by decide), h8ρ],
                by rw [hRR_b 1 (by decide), hR1ρ],
                by rw [hRR_b 4 (by decide), hR4ρ],
                by rw [hRR_b 5 (by decide), hR5ρ],
                fun id h3 h6 h7 h8' h9 ↦ by
                  rw [(hAN_b id h6 h7 h8' h9).1, (hAN_b id h6 h7 h8' h9).2]
                  exact hANρ id h3 h6 h7 h8' h9,
                by rw [(hAN_b 3 (by decide) (by decide) (by decide) (by decide)).2]; exact hH3ρ,
                hH6_b.trans (max_le hH6ρ (le_max_of_le_right hr_le_k)),
                hH7_b.trans (max_le hH7ρ (le_max_of_le_right hr_le_k)),
                hH8_b.trans (max_le hH8ρ (le_max_of_le_right hr_le_k)),
                hH9_b.trans (max_le hH9ρ (le_max_right _ _)),
                hHR_all₁⟩,
                hdone_b,
                fun d hd e lo hi hpi hle hvis ↦ (hd e lo hi hpi hle hvis).trans hmono_b,
                by rw [hRN_b 6 (by decide) (by decide), h6ρ],
                by rw [hRN_b 8 (by decide) (by decide), h8ρ],
                by rw [hRN_b 9 (by decide) (by decide), h9ρ],
                fun j _ ↦ by rw [(hAN_b 3 (by decide) (by decide) (by decide) (by decide)).1]⟩)
          obtain ⟨τ', t_od, he_od, hOI', hDone_od, ht_od⟩ := hodo
          rcases hOI' with ⟨hST', hBest', hmono', h3', h4', h6', h8', hR1', hR4', hR5', hAN',
            hH3', hH6', hH7', hH8', hH9', hHR'⟩
          have ht_le : t_od ≤ B_rloop := by
            have hch : totalGrid.choose r ≤ S_choose :=
              Finset.single_le_sum (f := fun j ↦ totalGrid.choose j)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            have hB_le : B_body + 45 * r + 55 ≤ B_step := by dsimp only [B_step]; omega
            have hm := Nat.mul_le_mul hch hB_le
            exact ht_od.trans (Nat.add_le_add_right
              (Nat.add_le_add hm (Nat.mul_le_mul_left 15 hr_le_k)) 25)
          refine ⟨τ', t_od, he_od, ht_le, h8',
            by simp [evalN, h3', h3_s6], by simp [evalN, h3', h3_s6],
            ⟨⟨⟨by simp [hST'.1.1], hST'.1.2.1, hST'.1.2.2⟩, by simp [hST'.2.1],
                by simp [hST'.2.2.1], hST'.2.2.2⟩,
              hBest', hmonoτ.trans hmono', by simp [h3'], by simp [h4'], by simp [h6'],
              hR1', hR4', hR5', hAN', hH3', hH6', hH7', hH8', hH9', hHR',
              fun idxs hpw h2 hlt hbd e lo hi hpi hle hvis ↦ by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
                · exact (hDoneτ idxs hpw h2 hlt' hbd e lo hi hpi hle hvis).trans hmono'
                · exact hDone_od idxs ⟨heq, hpw, hbd⟩ e lo hi hpi hle hvis⟩⟩)
      obtain ⟨s7, t_rl, he_rl, hR7, _, ht_rl⟩ := hRloop
      rcases hR7 with ⟨_, hBest7, hmono7, _, _, _, _, _, _, hAN7, hH3_7, hH6_7, hH7_7, hH8_7,
        hH9_7, hHR7, hDone7⟩
      have hc2 : costN (.const 2) = 1 := rfl
      have hc_hi2 : costN (.add (.reg 3) (.const 1)) = 3 := rfl
      have hev2 : evalN (.const 2) s6 = 2 := rfl
      have hev_k : evalN (.add (.reg 3) (.const 1)) s6 = k_eff + 1 := by simp [evalN, h3_s6]
      simp only [hev_k, hc2, hc_hi2, hev2] at hDone7 ht_rl
      -- 1. Approximation guarantee `(1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws`:
      set ws : List Point :=
        List.ofFn fun i : Fin (s7.regN 31) ↦ mkPt (s7.arrR 14 i.val) (s7.arrR 15 i.val)
      have hws_poly : IsConvexPolygonInTerrain T k ws := ⟨hBest7.1.1.trans hk_eff_le, hBest7.1.2⟩
      have hws_per : s7.regR 31 = polyPerimeter ws := hBest7.2
      have happrox : (1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws := by
        rcases exists_perim_cell_witness (T := T) hk3 hε hε1 with hW | hH | ⟨_, idxs, e, lo, hi,
            hpw, h2, hle_k, hbd, hpi, hlo_hi, hall⟩
        · linarith [hW, hW2, hmono7, hws_per]
        · linarith [hH, hH2, hmono7, hws_per]
        · obtain ⟨hvis, _, hge⟩ := hall lo ⟨le_refl lo, hlo_hi⟩
          have hdone := hDone7 idxs hpw h2 (by omega) hbd e lo hi hpi hlo_hi hvis
          linarith [hge, hdone, hws_per]
      -- 2. Space bound `s7.liveSpace ≤ 60 * T.vertexCount ^ 2`:
      have hHR_s6 : ∀ id : Fin 16, s6.highR id ≤ T.vertexCount := by
        intro id
        change s1.highR id ≤ T.vertexCount
        rw [hHR1']
        by_cases h14 : id = 14
        · subst h14
          have h0 : σ₀.highR 14 = 0 := by
            simp [σ₀]
          rw [h0, Nat.zero_max] at hH14_2; omega
        · by_cases h15 : id = 15
          · subst h15
            have h0 : σ₀.highR 15 = 0 := by
              simp [σ₀]
            rw [h0, Nat.zero_max] at hH15_2; omega
          · rw [(hAR2 id h14 h15).2]
            simp only [σ₀, RealRAMState.ofTerrainParam_highR, RealRAMState.ofTerrain_highR]
            split_ifs <;> omega
      have hHR_u : ∀ id : Fin 16, s7.highR id ≤ T.vertexCount ^ 2 := by
        intro id; have h1 := hHR7 id; have h2 := hHR_s6 id; omega
      have hHN_s6_zero : ∀ id : Fin 16, id ≠ 4 → id ≠ 5 → s6.highN id = 0 := by
        intro id h4 h5
        change s1.highN id = 0
        rw [(hAN1' id h4 h5).2, hHN2]
        simp [σ₀]
      have hHN_u : ∀ id : Fin 16, s7.highN id ≤ 2 * T.vertexCount ^ 2 := by
        intro id
        by_cases h3 : id = 3
        · subst h3; rw [hHN_s6_zero 3 (by decide) (by decide), Nat.zero_max] at hH3_7; omega
        · by_cases h6 : id = 6
          · subst h6; rw [hHN_s6_zero 6 (by decide) (by decide), Nat.zero_max] at hH6_7; omega
          · by_cases h7 : id = 7
            · subst h7; rw [hHN_s6_zero 7 (by decide) (by decide), Nat.zero_max] at hH7_7; omega
            · by_cases h8 : id = 8
              · subst h8; rw [hHN_s6_zero 8 (by decide) (by decide), Nat.zero_max] at hH8_7; omega
              · by_cases h9 : id = 9
                · subst h9; rw [hHN_s6_zero 9 (by decide) (by decide), Nat.zero_max] at hH9_7; omega
                · rw [(hAN7 id h3 h6 h7 h8 h9).2]
                  by_cases h4 : id = 4
                  · subst h4
                    have hp2_4 : p2.highN 4 = 0 := by
                      rw [hHN2]; simp [σ₀]
                    rw [hp2_4, Nat.zero_max] at hH4_1
                    exact hH4_1.trans hLN_le_sq
                  · by_cases h5 : id = 5
                    · subst h5
                      have hp2_5 : p2.highN 5 = 0 := by
                        rw [hHN2]; simp [σ₀]
                      rw [hp2_5, Nat.zero_max] at hH5_1
                      exact hH5_1.trans hLN_le_sq
                    · rw [hHN_s6_zero id h4 h5]; omega
      have hspace : s7.liveSpace ≤ 60 * T.vertexCount ^ 2 := by
        have hsp := RealRAMState.liveSpace_le_of_uniform_high s7
          (MR := T.vertexCount ^ 2) (MN := 2 * T.vertexCount ^ 2) hHR_u hHN_u
        omega
      -- 3. Time bound `O(k^10 ε^{-2k} n (clog 2 n + 1)^2)`:
      have htime : ((1 + costB (.neq (.reg 1) (.const 2)) +
          (2 + (3 + (t_mx + (3 + (5 + (2 + (t_init +
            (1 + costB (.rlt (.const 0) (.reg 3)) +
              (t_st + (t_k + (5 + (4 + (5 + (5 + t_rl)))))))))))))) : ℕ) : ℝ) ≤
          ((50000 * perimCombConst : ℕ) : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
            (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 := by
        have hsub_le : k_eff + 1 - 2 ≤ k_eff + 1 := Nat.sub_le _ _
        have hmul_r := Nat.mul_le_mul_right (10 + B_rloop) hsub_le
        have h73 : 7 + 3 + B_rloop = 10 + B_rloop := by omega
        rw [h73] at ht_rl
        have hrl_le : t_rl ≤ 1 + 1 + (k_eff + 1) * (10 + B_rloop) + (3 + 3) :=
          ht_rl.trans (Nat.add_le_add_right (Nat.add_le_add_left hmul_r (1 + 1)) (3 + 3))
        have htot_nat : 1 + costB (.neq (.reg 1) (.const 2)) +
            (2 + (3 + (t_mx + (3 + (5 + (2 + (t_init +
              (1 + costB (.rlt (.const 0) (.reg 3)) +
                (t_st + (t_k + (5 + (4 + (5 + (5 + t_rl)))))))))))))) ≤
            (k_eff + 1) * (10 + B_rloop) + 250 * (L + 1) * N + 30 * N + 200 := by
          rw [hcb_k2, hcb_ht]
          exact perim_time_sum_pos ht_mx ht_init ht_st ht_k hrl_le
        exact fptasPerim_time_bound_aux (S_choose := S_choose) (K := perimCombConst)
          hk hε hε1 hvc.1 hvc3 one_le_perimCombConst (perim_sum_choose_bound hε hε1) htot_nat
      exact ⟨s7, _, by
          unfold fptasPerimStmt; simp only [seqList_cons_cons, seqList_singleton]
          exact .iteFalse hcf (.seq hep1a (.seq hep1b (.seq he_mx (.seq hep2a (.seq hep2b
            (.seq hep2c (.seq he_init (.iteTrue hct_ht (.seq he_st (.seq he_keff
              (.seq he_M (.seq he_G (.seq he_dx (.seq he_dy he_rl)))))))))))))),
        hws_poly, happrox, hws_per, htime, hspace⟩
    · -- Degenerate flat terrain `terrainHeight T = 0`: Phase 2 already achieves `maxKGonPerimeter`!
      have hcf_ht : evalB (.rlt (.const 0) (.reg 3)) p2 = false := by
        simp [evalR, hR3_2, hHT_pos]
      set ws : List Point :=
        List.ofFn fun i : Fin (p2.regN 31) ↦ mkPt (p2.arrR 14 i.val) (p2.arrR 15 i.val)
      have hws_poly : IsConvexPolygonInTerrain T k ws := ⟨hBest2.1.1.trans hk_eff_le, hBest2.1.2⟩
      have hws_per : p2.regR 31 = polyPerimeter ws := hBest2.2
      have happrox : (1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws := by
        rcases exists_perim_cell_witness (T := T) hk3 hε hε1 with hW | hH | ⟨hpos, _⟩
        · linarith [hW, hW2, hws_per]
        · linarith [hH, hH2, hws_per]
        · exact (hHT_pos hpos).elim
      have hHR_u : ∀ id : Fin 16, p2.highR id ≤ T.vertexCount ^ 2 := by
        intro id
        by_cases h14 : id = 14
        · subst h14
          have h0 : σ₀.highR 14 = 0 := by
            simp [σ₀]
          rw [h0, Nat.zero_max] at hH14_2; omega
        · by_cases h15 : id = 15
          · subst h15
            have h0 : σ₀.highR 15 = 0 := by
              simp [σ₀]
            rw [h0, Nat.zero_max] at hH15_2; omega
          · rw [(hAR2 id h14 h15).2]
            simp only [σ₀, RealRAMState.ofTerrainParam_highR, RealRAMState.ofTerrain_highR]
            split_ifs <;> omega
      have hHN_u : ∀ id : Fin 16, p2.highN id ≤ 2 * T.vertexCount ^ 2 := by
        intro id; rw [hHN2]; simp [σ₀]
      have hspace : p2.liveSpace ≤ 60 * T.vertexCount ^ 2 := by
        have hsp := RealRAMState.liveSpace_le_of_uniform_high p2
          (MR := T.vertexCount ^ 2) (MN := 2 * T.vertexCount ^ 2) hHR_u hHN_u
        omega
      have htime : ((1 + costB (.neq (.reg 1) (.const 2)) +
          (2 + (3 + (t_mx + (3 + (5 + (2 + (t_init +
            (1 + costB (.rlt (.const 0) (.reg 3)) + 0)))))))) : ℕ) : ℝ) ≤
          ((50000 * perimCombConst : ℕ) : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
            (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 := by
        have htot_nat : 1 + costB (.neq (.reg 1) (.const 2)) +
            (2 + (3 + (t_mx + (3 + (5 + (2 + (t_init +
              (1 + costB (.rlt (.const 0) (.reg 3)) + 0)))))))) ≤
            (k_eff + 1) * (10 + B_rloop) + 250 * (L + 1) * N + 30 * N + 200 := by
          rw [hcb_k2, hcb_ht]
          exact perim_time_sum_flat ht_mx ht_init
        exact fptasPerim_time_bound_aux (S_choose := S_choose) (K := perimCombConst)
          hk hε hε1 hvc.1 hvc3 one_le_perimCombConst (perim_sum_choose_bound hε hε1) htot_nat
      exact ⟨p2, _, by
          unfold fptasPerimStmt; simp only [seqList_cons_cons, seqList_singleton]
          exact .iteFalse hcf (.seq hep1a (.seq hep1b (.seq he_mx (.seq hep2a (.seq hep2b
            (.seq hep2c (.seq he_init (.iteFalse hcf_ht (.skip _))))))))),
        hws_poly, happrox, hws_per, htime, hspace⟩

/-- **Theorem 3 (`thm:kgon`, `main.tex:698-704`)**: one can compute a `(1 - ε)`-approximation of
the largest-perimeter convex `≤ k`-gon in a 1.5D terrain `T` of `n` vertices in deterministic
`O(k^10 ε^{-2k} n log² n)` time and `O(n²)` space on the pure algebraic Real-RAM
(`fptasPerimStmt : Stmt false`). -/
theorem theorem_fptas_largest_perimeter_kgon :
    ∃ (prog : Stmt false) (C₁ C₂ : ℕ), ∀ (T : Terrain) (k : ℕ) (ε : ℝ),
      2 ≤ k → 0 < ε → ε ≤ 1 →
      ∃ σ' steps, Exec prog (RealRAMState.ofTerrainParam T k ε) σ' steps ∧
        let ws : List Point := List.ofFn fun i : Fin (σ'.regN 31) ↦
          mkPt (σ'.arrR 14 i.val) (σ'.arrR 15 i.val)
        IsConvexPolygonInTerrain T k ws ∧
        (1 - ε) * maxKGonPerimeter T k ≤ polyPerimeter ws ∧
        σ'.regR 31 = polyPerimeter ws ∧
        (steps : ℝ) ≤ (C₁ : ℝ) * (k : ℝ) ^ 10 * ε ^ (-(2 * (k : ℤ))) *
          (T.vertexCount : ℝ) * ((Nat.clog 2 T.vertexCount + 1 : ℕ) : ℝ) ^ 2 ∧
        σ'.liveSpace ≤ C₂ * T.vertexCount ^ 2 :=
  ⟨fptasPerimStmt, 50000 * perimCombConst, 60, fun T _ _ hk hε hε1 ↦
    exec_fptasPerimStmt T hk hε hε1⟩

end Papers.arxiv_2206_02396
