module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.CoupledBounds
public import Papers.arxiv_2203_14515.CoupledLimit
public import Papers.arxiv_2203_14515.CoupledUniqueness
public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.GWassCompactness
public import Papers.arxiv_2203_14515.LatticeApprox

import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Section 3 Existence of Coupled ODE-MDE Lipschitz Semigroups (Theorem 3.4)

Formalizes repaired Theorem 3.4 (`theorem_3_4_repaired`) from Xiaoqian Gong and Benedetto Piccoli,
*A measure model for the spread of viral infections with mutations* (`arXiv:2203.14515`).

## Main declarations

- `Papers.arxiv_2203_14515.theorem_3_4_repaired`:
  Existence of a coupled ODE-MDE Lipschitz semigroup (`IsLipschitzSemigroupWith`) obtained as a
  uniform limit along a single subsequence of Euler-LAS approximations.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section

noncomputable section

private theorem floor_mul_timeStep_mem_loc {N : ℕ} (hN : 1 ≤ N) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ T ∧
    t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ∈ Icc 0 (timeStep N) ∧
    (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N +
      (t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N) = t := by
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N ≤ t := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg ht.1 hNr.le)
  have h2 : t < ((Nat.floor (t * (N : ℝ)) : ℝ) + 1) * timeStep N := by
    rw [timeStep_def, mul_one_div, lt_div_iff₀ hNr]; exact Nat.lt_floor_add_one (t * (N : ℝ))
  exact ⟨h1.trans ht.2, ⟨by linarith, by linarith⟩, by ring⟩


/-! ### 3. Countable Dense Family and Repaired Theorem 3.4 -/

private theorem exists_countable_dense_states (m n : ℕ) :
    ∃ D : ℕ → Euc m × Measure (Euc n),
      (∀ j, IsCompactFiniteMeasure (D j).2) ∧
      ∀ (x : Euc m) (μ : Measure (Euc n)), IsCompactFiniteMeasure μ →
        ∀ R > (0 : ℝ), μ.support ⊆ Metric.ball 0 R →
        ∀ δ > (0 : ℝ), ∃ j : ℕ,
          ‖(D j).1‖ ≤ ‖x‖ + 1 ∧
          (D j).2.support ⊆ Metric.ball 0 R ∧
          (D j).2.real univ ≤ μ.real univ ∧
          stateDist (x, μ) (D j) < δ := by
  let Idx := (Fin m → ℚ) × (Σ k : ℕ, (Fin k → {q : ℚ // 0 ≤ q}) × (Fin k → Fin n → ℚ))
  have : Nonempty Idx := ⟨(0, ⟨0, Fin.elim0, Fin.elim0⟩)⟩
  let toState : Idx → Euc m × Measure (Euc n) := fun p ↦
    (WithLp.toLp 2 fun r ↦ (p.1 r : ℝ),
      ∑ i : Fin p.2.1, ENNReal.ofReal ((p.2.2.1 i : ℚ) : ℝ) •
        Measure.dirac (WithLp.toLp 2 fun r ↦ (p.2.2.2 i r : ℝ)))
  obtain ⟨enum, henum⟩ := exists_surjective_nat Idx
  refine ⟨fun j ↦ toState (enum j), fun j ↦ ?_, fun x μ hμ R hR hsupp δ hδ ↦ ?_⟩
  · exact (isRationalDiscreteMeasure_iff.mpr
      ⟨(enum j).2.1, fun i ↦ ((enum j).2.2.1 i : ℚ), (enum j).2.2.2,
        fun i ↦ ((enum j).2.2.1 i).2, rfl⟩).isCompactFiniteMeasure
  · obtain ⟨ν, hν_rat, hν_supp, hν_mass, hν_dist⟩ :=
      exists_isRationalDiscreteMeasure_close hμ hR hsupp (half_pos hδ)
    obtain ⟨k, w, y, hw, rfl⟩ := isRationalDiscreteMeasure_iff.mp hν_rat
    set η : ℝ := min 1 (δ / 2)
    have hη : 0 < η := lt_min zero_lt_one (half_pos hδ)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    choose qx hqx using fun r : Fin m ↦ show ∃ q : ℚ, |(q : ℝ) - x r| < η / ((m : ℝ) + 1) by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (sub_lt_self (x r) (div_pos hη hm1))
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨j, hj⟩ := henum (qx, ⟨k, fun i ↦ ⟨w i, hw i⟩, y⟩)
    have hDj : toState (enum j) = (WithLp.toLp 2 fun r ↦ (qx r : ℝ),
        ∑ i : Fin k, ENNReal.ofReal (w i : ℝ) •
          Measure.dirac (WithLp.toLp 2 fun r ↦ (y i r : ℝ))) := by rw [hj]
    have hx_dist : ‖x - (toState (enum j)).1‖ < η := by
      rw [hDj, EuclideanSpace.norm_eq]
      refine (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) <|
        (Finset.sum_le_sum (g := fun _ ↦ (η / ((m : ℝ) + 1)) ^ 2) fun r _ ↦ by
          simp only [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
          exact sq_le_sq' (by linarith [(hqx r).le, abs_nonneg ((qx r : ℝ) - x r)]) (hqx r).le
        ).trans_lt (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
          have hsq : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          calc (m : ℝ) * (η ^ 2 / ((m : ℝ) + 1) ^ 2)
              = (m : ℝ) / ((m : ℝ) + 1) ^ 2 * η ^ 2 := by ring
            _ < 1 * η ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hsq)
                (sq_pos_of_pos hη)
            _ = η ^ 2 := one_mul _)).trans_eq (Real.sqrt_sq hη.le)
    have hnorm_j : ‖(toState (enum j)).1‖ ≤ ‖x‖ + 1 := by
      have htri : ‖(toState (enum j)).1‖ ≤ ‖x - (toState (enum j)).1‖ + ‖x‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le ((toState (enum j)).1 - x) x
      linarith [hx_dist.le.trans (min_le_left 1 (δ / 2))]
    refine ⟨j, hnorm_j, ?_, ?_, ?_⟩
    · dsimp only; rw [hDj]; exact hν_supp
    · dsimp only; rw [hDj]; exact hν_mass
    · dsimp only; rw [stateDist_def, hDj]
      have hx_d : ‖x - (WithLp.toLp 2 fun r ↦ (qx r : ℝ))‖ < δ / 2 := by
        have := hx_dist.trans_le (min_le_right 1 (δ / 2)); rwa [hDj] at this
      linarith

/-- Repaired Theorem 3.4 (`th:ODE-MDE`): under the repaired assumptions (`ODEMDEAssumptions`),
there exist a coupled ODE-MDE Lipschitz semigroup `S` (`IsLipschitzSemigroupWith`) on `[0, T]` and
a single strictly increasing subsequence `φ` along which `eulerLASCurve (φ k)` converges uniformly
in `stateDist` on `[0, T]` to `S · x μ` for every initial datum `(x, μ)` with
`IsCompactFiniteMeasure μ`. -/
theorem theorem_3_4_repaired {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    (hA : ODEMDEAssumptions g V s) {Rbar T : ℝ} (hRbar_pos : 0 < Rbar)
    (hRbar : ∀ μ x, IsCompactFiniteMeasure μ →
      IsCompactFiniteMeasure (s μ x) ∧ (s μ x).support ⊆ Metric.ball 0 Rbar ∧
        (s μ x).real univ ≤ Rbar)
    (hT : 0 < T) :
    ∃ (S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      IsLipschitzSemigroupWith g V s T Rbar S ∧
      ∀ x : Euc m, ∀ μ : Measure (Euc n), IsCompactFiniteMeasure μ →
        ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
          stateDist (eulerLASCurve (φ k) g V s x μ t) (S t x μ) < ε := by
  -- Step 1: Extract a single diagonal subsequence `φ` converging uniformly on a dense sequence `D`
  obtain ⟨D, hD_cf, hD_dense⟩ := exists_countable_dense_states m n
  have hD_params : ∀ j : ℕ, ∃ R_tot M_all L_t : ℝ, ∃ N_j : ℕ,
      0 ≤ M_all ∧ 0 ≤ L_t ∧
      (∀ k ≥ N_j, ∀ t ∈ Icc 0 T,
        IsCompactFiniteMeasure (eulerLASCurve k g V s (D j).1 (D j).2 t).2 ∧
        ‖(eulerLASCurve k g V s (D j).1 (D j).2 t).1‖ ≤ M_all ∧
        (eulerLASCurve k g V s (D j).1 (D j).2 t).2.support ⊆ Metric.closedBall 0 R_tot ∧
        (eulerLASCurve k g V s (D j).1 (D j).2 t).2.real univ ≤ M_all) ∧
      (∀ k ≥ N_j, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        stateDist (eulerLASCurve k g V s (D j).1 (D j).2 t₁)
          (eulerLASCurve k g V s (D j).1 (D j).2 t₂) ≤ L_t * |t₁ - t₂|) := fun j ↦ by
    obtain ⟨Rj, hRj_pos, hRj_supp⟩ := (hD_cf j).exists_support_subset_ball
    set Mj : ℝ := max ‖(D j).1‖ ((D j).2.real univ) + 1
    have hMj_pos : 0 < Mj := by positivity
    have hx_le : ‖(D j).1‖ ≤ Mj := by
      dsimp only [Mj]; linarith [le_max_left ‖(D j).1‖ ((D j).2.real univ)]
    have hm_le : (D j).2.real univ ≤ Mj := by
      dsimp only [Mj]; linarith [le_max_right ‖(D j).1‖ ((D j).2.real univ)]
    obtain ⟨_, _, R_tot, _, M_tot, hMtot_pos, X_tot, hXtot_pos, N₁, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hRj_pos hMj_pos
    obtain ⟨L_t, hLt_pos, N₂, _, hlip⟩ := eulerLASCurve_lipschitz_time hA hT hRj_pos hMj_pos
    refine ⟨R_tot, max X_tot M_tot, L_t, max N₁ N₂, by positivity, hLt_pos.le, fun k hk t ht ↦ ?_,
      fun k hk t₁ ht₁ t₂ ht₂ ↦
        hlip k ((le_max_right N₁ N₂).trans hk) (D j).1 (D j).2 (hD_cf j) hx_le hRj_supp hm_le
          t₁ ht₁ t₂ ht₂⟩
    have h := hbd k ((le_max_left N₁ N₂).trans hk) (D j).1 (D j).2 (hD_cf j) hx_le hRj_supp
      hm_le t ht
    exact ⟨h.1, h.2.2.2.2.2.1.trans (le_max_left _ _),
      h.2.2.2.2.1.trans Metric.ball_subset_closedBall,
      (h.2.1.trans h.2.2.1).trans (le_max_right _ _)⟩
  choose Rj Mj Lj Nj hMj_nn hLj_nn hDj_bd hDj_lip using hD_params
  obtain ⟨φ, vD, hφ, hvD_bd, _, hvD_unif⟩ := exists_diag_subseq_tendsto_uniformly_stateDist
    (u := fun j k t ↦ eulerLASCurve k g V s (D j).1 (D j).2 t) hT.le hMj_nn hLj_nn hDj_bd hDj_lip
  -- Step 2: Uniform Cauchyness for EVERY compactly supported initial datum `(x, μ)`
  have hcauchy : ∀ x : Euc m, ∀ μ : Measure (Euc n), IsCompactFiniteMeasure μ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k₁ ≥ K, ∀ k₂ ≥ K, ∀ t ∈ Icc 0 T,
        stateDist (eulerLASCurve (φ k₁) g V s x μ t) (eulerLASCurve (φ k₂) g V s x μ t) < ε := by
    intro x μ hμ ε hε
    obtain ⟨R, hR_pos, hμ_supp⟩ := hμ.exists_support_subset_ball
    set M : ℝ := max ‖x‖ (μ.real univ) + 1
    have hM_pos : 0 < M := by positivity
    have hx_le : ‖x‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖x‖ (μ.real univ)]
    have hm_le : μ.real univ ≤ M := by dsimp only [M]; linarith [le_max_right ‖x‖ (μ.real univ)]
    obtain ⟨C_lip, hClip_pos, C_err, hCerr_pos, N_st, _, hstab⟩ :=
      eulerLASCurve_stability hA hT hR_pos (by positivity : 0 < M + 1)
    obtain ⟨_, _, _, _, _, _, _, _, N_bd, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR_pos (by positivity : 0 < M + 1)
    set δ : ℝ := ε / (6 * Real.exp (C_lip * T))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨j, hDj_x, hDj_supp, hDj_mass, hDj_dist⟩ := hD_dense x μ hμ R hR_pos hμ_supp δ hδ_pos
    obtain ⟨K₁, hK₁⟩ := hvD_unif j (ε / 6) (by positivity)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C_err / (ε / 6))
    set K := max (max K₁ K₂) (max N_st N_bd)
    refine ⟨K, fun k₁ hk₁ k₂ hk₂ t ht ↦ ?_⟩
    have hN1_st : N_st ≤ φ k₁ :=
      ((le_max_left N_st N_bd).trans (le_max_right _ _)).trans (hk₁.trans (hφ.id_le k₁))
    have hN2_st : N_st ≤ φ k₂ :=
      ((le_max_left N_st N_bd).trans (le_max_right _ _)).trans (hk₂.trans (hφ.id_le k₂))
    have hN1_bd : N_bd ≤ φ k₁ :=
      ((le_max_right N_st N_bd).trans (le_max_right _ _)).trans (hk₁.trans (hφ.id_le k₁))
    have hN2_bd : N_bd ≤ φ k₂ :=
      ((le_max_right N_st N_bd).trans (le_max_right _ _)).trans (hk₂.trans (hφ.id_le k₂))
    have hx_le1 : ‖x‖ ≤ M + 1 := by linarith
    have hDj_x1 : ‖(D j).1‖ ≤ M + 1 := by linarith
    have hm_le1 : μ.real univ ≤ M + 1 := by linarith
    have hDj_m1 : (D j).2.real univ ≤ M + 1 := by linarith
    have := (hbd (φ k₁) hN1_bd x μ hμ hx_le1 hμ_supp hm_le1 t ht).1.isFiniteMeasure
    have := (hbd (φ k₂) hN2_bd x μ hμ hx_le1 hμ_supp hm_le1 t ht).1.isFiniteMeasure
    have := (hbd (φ k₁) hN1_bd (D j).1 (D j).2 (hD_cf j)
      hDj_x1 hDj_supp hDj_m1 t ht).1.isFiniteMeasure
    have := (hbd (φ k₂) hN2_bd (D j).1 (D j).2 (hD_cf j)
      hDj_x1 hDj_supp hDj_m1 t ht).1.isFiniteMeasure
    have := (hvD_bd j t ht).1.isFiniteMeasure
    have hs1 := hstab (φ k₁) hN1_st x (D j).1 μ (D j).2 hμ (hD_cf j) hx_le1 hDj_x1 hμ_supp
      hDj_supp hm_le1 hDj_m1 t ht
    have hs2 := hstab (φ k₂) hN2_st (D j).1 x (D j).2 μ (hD_cf j) hμ hDj_x1 hx_le1 hDj_supp
      hμ_supp hDj_m1 hm_le1 t ht
    rw [stateDist_comm (D j) (x, μ)] at hs2
    have hexp_le : Real.exp (C_lip * t) ≤ Real.exp (C_lip * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hClip_pos.le)
    have he1 : Real.exp (C_lip * t) * stateDist (x, μ) (D j) < ε / 6 := by
      have h1 := mul_le_mul_of_nonneg_right hexp_le (stateDist_nonneg (x, μ) (D j))
      have h2 := mul_lt_mul_of_pos_left hDj_dist (Real.exp_pos (C_lip * T))
      have h3 : Real.exp (C_lip * T) * δ = ε / 6 := by
        dsimp only [δ]; field_simp [(Real.exp_pos (C_lip * T)).ne']
      linarith
    have hc_err : ∀ k ≥ K, C_err / (φ k : ℝ) < ε / 6 := fun k hk ↦ by
      have hgt : C_err / (ε / 6) < (φ k : ℝ) :=
        hK₂.trans_le (Nat.cast_le.mpr
          ((((le_max_right K₁ K₂).trans (le_max_left _ _)).trans hk).trans (hφ.id_le k)))
      have hpos : (0 : ℝ) < (φ k : ℝ) := by
        have := div_pos hCerr_pos (by positivity : (0 : ℝ) < ε / 6); linarith
      exact (div_lt_iff₀ hpos).mpr
        (by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 6)).mp hgt])
    have hd1 := hK₁ k₁ (((le_max_left K₁ K₂).trans (le_max_left _ _)).trans hk₁) t ht
    have hd2 := hK₁ k₂ (((le_max_left K₁ K₂).trans (le_max_left _ _)).trans hk₂) t ht
    have htri1 := stateDist_triangle (eulerLASCurve (φ k₁) g V s x μ t)
      (eulerLASCurve (φ k₁) g V s (D j).1 (D j).2 t) (eulerLASCurve (φ k₂) g V s x μ t)
    have htri2 := stateDist_triangle (eulerLASCurve (φ k₁) g V s (D j).1 (D j).2 t)
      (eulerLASCurve (φ k₂) g V s (D j).1 (D j).2 t) (eulerLASCurve (φ k₂) g V s x μ t)
    have htri3 := stateDist_triangle (eulerLASCurve (φ k₁) g V s (D j).1 (D j).2 t)
      (vD j t) (eulerLASCurve (φ k₂) g V s (D j).1 (D j).2 t)
    rw [stateDist_comm (vD j t)] at htri3
    linarith [hc_err k₁ hk₁, hc_err k₂ hk₂]
  -- Step 3: Define the limit semigroup `S` via completeness of `ℝ^m` and `W^g`
  have hex_lim : ∀ t ∈ Icc 0 T, ∀ x : Euc m, ∀ μ : Measure (Euc n), IsCompactFiniteMeasure μ →
      ∃ p : Euc m × Measure (Euc n), IsCompactFiniteMeasure p.2 ∧
        Tendsto (fun k ↦ stateDist (eulerLASCurve (φ k) g V s x μ t) p) atTop (𝓝 0) := by
    intro t ht x μ hμ
    obtain ⟨R, hR_pos, hμ_supp⟩ := hμ.exists_support_subset_ball
    set M : ℝ := max ‖x‖ (μ.real univ) + 1
    have hM_pos : 0 < M := by positivity
    have hx_le : ‖x‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖x‖ (μ.real univ)]
    have hm_le : μ.real univ ≤ M := by dsimp only [M]; linarith [le_max_right ‖x‖ (μ.real univ)]
    obtain ⟨_, _, R_tot, _, M_tot, hMtot_pos, _, _, N_bd, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR_pos hM_pos
    have hc_x : CauchySeq (fun k ↦ (eulerLASCurve (φ (k + N_bd)) g V s x μ t).1) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨K, hK⟩ := hcauchy x μ hμ ε hε
        refine ⟨K, fun i hi j hj ↦ ?_⟩
        have h := hK (i + N_bd) (hi.trans (Nat.le_add_right i N_bd))
          (j + N_bd) (hj.trans (Nat.le_add_right j N_bd)) t ht
        rw [stateDist_def] at h; rw [dist_eq_norm]
        linarith [gWassDist_nonneg (eulerLASCurve (φ (i + N_bd)) g V s x μ t).2
          (eulerLASCurve (φ (j + N_bd)) g V s x μ t).2]
    obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hc_x
    obtain ⟨μ_lim, hμ_cf, _, _, hμ_lim⟩ := exists_limit_of_cauchy_gWassDist hMtot_pos.le
      (μs := fun k ↦ (eulerLASCurve (φ (k + N_bd)) g V s x μ t).2)
      (fun k ↦ by
        have h := hbd (φ (k + N_bd)) ((Nat.le_add_left N_bd k).trans (hφ.id_le _))
          x μ hμ hx_le hμ_supp hm_le t ht
        exact ⟨h.1, h.2.2.2.2.1.trans Metric.ball_subset_closedBall, h.2.1.trans h.2.2.1⟩)
      fun ε hε ↦ by
        obtain ⟨K, hK⟩ := hcauchy x μ hμ ε hε
        refine ⟨K, fun i hi j hj ↦ ?_⟩
        have h := hK (i + N_bd) (hi.trans (Nat.le_add_right i N_bd))
          (j + N_bd) (hj.trans (Nat.le_add_right j N_bd)) t ht
        rw [stateDist_def] at h
        linarith [norm_nonneg ((eulerLASCurve (φ (i + N_bd)) g V s x μ t).1 -
          (eulerLASCurve (φ (j + N_bd)) g V s x μ t).1)]
    have hshift : Tendsto (fun k ↦ stateDist (eulerLASCurve (φ (k + N_bd)) g V s x μ t)
        (x_lim, μ_lim)) atTop (𝓝 0) := by
      have hx' : Tendsto (fun k ↦ ‖(eulerLASCurve (φ (k + N_bd)) g V s x μ t).1 - x_lim‖)
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (continuous_norm.tendsto (x_lim - x_lim)).comp (hx_lim.sub tendsto_const_nhds)
      simpa [stateDist_def] using hx'.add hμ_lim
    exact ⟨(x_lim, μ_lim), hμ_cf, (tendsto_add_atTop_iff_nat N_bd).mp hshift⟩
  classical
  let S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n) := fun t x μ ↦
    if h : t ∈ Icc 0 T ∧ IsCompactFiniteMeasure μ then
      Classical.choose (hex_lim t h.1 x μ h.2)
    else (x, μ)
  have hS_spec : ∀ t ∈ Icc 0 T, ∀ x : Euc m, ∀ μ : Measure (Euc n), IsCompactFiniteMeasure μ →
      IsCompactFiniteMeasure (S t x μ).2 ∧
      Tendsto (fun k ↦ stateDist (eulerLASCurve (φ k) g V s x μ t) (S t x μ)) atTop (𝓝 0) :=
    fun t ht x μ hμ ↦ by
      have hEq : S t x μ = Classical.choose (hex_lim t ht x μ hμ) := by
        dsimp only [S]; split_ifs with h
        · rfl
        · exact absurd ⟨ht, hμ⟩ h
      rw [hEq]; exact Classical.choose_spec (hex_lim t ht x μ hμ)
  -- Uniform convergence to `S` on `[0, T]`
  have hS_unif : ∀ x : Euc m, ∀ μ : Measure (Euc n), IsCompactFiniteMeasure μ →
      ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc 0 T,
        stateDist (eulerLASCurve (φ k) g V s x μ t) (S t x μ) < ε := by
    intro x μ hμ ε hε
    obtain ⟨R, hR_pos, hμ_supp⟩ := hμ.exists_support_subset_ball
    set M : ℝ := max ‖x‖ (μ.real univ) + 1
    have hM_pos : 0 < M := by positivity
    have hx_le : ‖x‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖x‖ (μ.real univ)]
    have hm_le : μ.real univ ≤ M := by dsimp only [M]; linarith [le_max_right ‖x‖ (μ.real univ)]
    obtain ⟨_, _, _, _, _, _, _, _, N_bd, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR_pos hM_pos
    obtain ⟨K, hK⟩ := hcauchy x μ hμ (ε / 2) (half_pos hε)
    refine ⟨max K N_bd, fun k hk t ht ↦ ?_⟩
    have := (hbd (φ k) (((le_max_right K N_bd).trans hk).trans (hφ.id_le k))
      x μ hμ hx_le hμ_supp hm_le t ht).1.isFiniteMeasure
    have := (hS_spec t ht x μ hμ).1.isFiniteMeasure
    have hle : stateDist (eulerLASCurve (φ k) g V s x μ t) (S t x μ) ≤ ε / 2 :=
      le_of_forall_pos_le_add fun η hη ↦ by
        obtain ⟨K', hK'⟩ := Metric.tendsto_atTop.mp (hS_spec t ht x μ hμ).2 η hη
        set k' := max (max K N_bd) K'
        have := (hbd (φ k') (((le_max_right K N_bd).trans (le_max_left _ _)).trans (hφ.id_le k'))
          x μ hμ hx_le hμ_supp hm_le t ht).1.isFiniteMeasure
        have h1 := hK k ((le_max_left K N_bd).trans hk) k'
          ((le_max_left K N_bd).trans (le_max_left _ _)) t ht
        have h2 : stateDist (eulerLASCurve (φ k') g V s x μ t) (S t x μ) < η := by
          simpa [Real.dist_eq, abs_of_nonneg (stateDist_nonneg _ _)] using
            hK' k' (le_max_right _ _)
        linarith [stateDist_triangle (eulerLASCurve (φ k) g V s x μ t)
          (eulerLASCurve (φ k') g V s x μ t) (S t x μ)]
    linarith
  -- Step 4: Verify all 4 axioms of `IsLipschitzSemigroupWith g V s T Rbar S`
  have hS_sol : ∀ x μ, IsCompactFiniteMeasure μ →
      IsODEMDESolution g V s T x μ (fun t ↦ (S t x μ).1) (fun t ↦ (S t x μ).2) :=
    fun x μ hμ ↦ lemma_3_7_limit_isODEMDESolution hA hT hμ hφ
      (fun t ht ↦ (hS_spec t ht x μ hμ).1) (hS_unif x μ hμ)
  have hS_zero : ∀ x μ, IsCompactFiniteMeasure μ → S 0 x μ = (x, μ) := fun x μ hμ ↦ by
    have hsol := isODEMDESolution_iff.mp (hS_sol x μ hμ)
    have hx0 := hsol.2.1 0 ⟨le_rfl, hT.le⟩
    simp only [intervalIntegral.integral_same, add_zero] at hx0
    exact Prod.ext hx0 hsol.2.2.1
  -- Semigroup property `S t₁ (S t₂ x μ).1 (S t₂ x μ).2 = S (t₁ + t₂) x μ`
  have hS_semi : ∀ x μ, IsCompactFiniteMeasure μ → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ + t₂ ≤ T →
      S t₁ (S t₂ x μ).1 (S t₂ x μ).2 = S (t₁ + t₂) x μ := by
    intro x μ hμ t₁ ht₁ t₂ ht₂ ht12
    have ht12_mem : t₁ + t₂ ∈ Icc 0 T := ⟨add_nonneg ht₁.1 ht₂.1, ht12⟩
    set p₂ := S t₂ x μ
    have hp₂_cf : IsCompactFiniteMeasure p₂.2 := (hS_spec t₂ ht₂ x μ hμ).1
    have := (hS_spec t₁ ht₁ p₂.1 p₂.2 hp₂_cf).1.isFiniteMeasure
    have := (hS_spec (t₁ + t₂) ht12_mem x μ hμ).1.isFiniteMeasure
    refine (stateDist_eq_zero_iff (S t₁ p₂.1 p₂.2) (S (t₁ + t₂) x μ)).mp
      (le_antisymm ?_ (stateDist_nonneg _ _))
    -- Bounding parameters covering `(x, μ)`, `p₂`, and all `eulerLASCurve N x μ t`
    obtain ⟨R₀, hR₀_pos, hμ_supp0⟩ := hμ.exists_support_subset_ball
    set M₀ : ℝ := max ‖x‖ (μ.real univ) + 1
    have hM₀_pos : 0 < M₀ := by positivity
    have hx_le0 : ‖x‖ ≤ M₀ := by dsimp only [M₀]; linarith [le_max_left ‖x‖ (μ.real univ)]
    have hm_le0 : μ.real univ ≤ M₀ := by dsimp only [M₀]; linarith [le_max_right ‖x‖ (μ.real univ)]
    obtain ⟨C_V0, _, R_tot0, hRtot0_pos, M_tot0, _, X_tot0, _, N_bd0, hNbd0_1, hRtot0_N, hCV0_N,
      hbd0⟩ := lemma_3_6_eulerLAS_bounds hA hRbar_pos hRbar hT hR₀_pos hM₀_pos
    set R₁ : ℝ := max R₀ R_tot0 + 1
    set M₁ : ℝ := max M₀ (max X_tot0 M_tot0) + 1
    have hR₁_pos : 0 < R₁ := by positivity
    have hM₁_pos : 0 < M₁ := by positivity
    obtain ⟨C_lip, hClip_pos, C_err, hCerr_pos, N_st, _, hstab⟩ :=
      eulerLASCurve_stability hA hT hR₁_pos hM₁_pos
    obtain ⟨L_t, hLt_pos, N_lip, _, hlip⟩ := eulerLASCurve_lipschitz_time hA hT hR₁_pos hM₁_pos
    obtain ⟨_, _, _, _, _, _, _, _, N_bd1, _, _, _, hbd1⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR₁_pos hM₁_pos
    -- Bounds on `p₂` passed to the limit
    have hp₂_x : ‖p₂.1‖ ≤ M₁ := by
      have hle : ‖p₂.1‖ ≤ X_tot0 := le_of_forall_pos_le_add fun η hη ↦ by
        obtain ⟨K, hK⟩ := hS_unif x μ hμ η hη; set k := max K N_bd0
        have hN := (le_max_right K N_bd0).trans (hφ.id_le k)
        obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc (hNbd0_1.trans hN) ht₂
        set ℓ := Nat.floor (t₂ * (φ k : ℝ))
        set τ := t₂ - (ℓ : ℝ) * timeStep (φ k)
        have hb := hbd0 (φ k) hN x μ hμ hx_le0 hμ_supp0 hm_le0 ℓ hℓ τ hτ
        have hd : ‖(eulerLASInterp (φ k) g V s x μ ℓ τ).1 - p₂.1‖ +
            gWassDist (eulerLASInterp (φ k) g V s x μ ℓ τ).2 p₂.2 < η := by
          simpa [stateDist_def, eulerLASCurve_def, ℓ, τ] using
            hK k (le_max_left K N_bd0) t₂ ht₂
        have htri : ‖p₂.1‖ ≤ ‖(eulerLASInterp (φ k) g V s x μ ℓ τ).1 - p₂.1‖ +
            ‖(eulerLASInterp (φ k) g V s x μ ℓ τ).1‖ := by
          have := norm_add_le (p₂.1 - (eulerLASInterp (φ k) g V s x μ ℓ τ).1)
            (eulerLASInterp (φ k) g V s x μ ℓ τ).1
          rw [sub_add_cancel, norm_sub_rev] at this; exact this
        linarith [hb.2.2.2.2.2.2.2.2.1,
          gWassDist_nonneg (eulerLASInterp (φ k) g V s x μ ℓ τ).2 p₂.2]
      dsimp only [M₁]; linarith [le_max_right M₀ (max X_tot0 M_tot0), le_max_left X_tot0 M_tot0]
    have hp₂_mass : p₂.2.real univ ≤ M₁ := by
      have := hp₂_cf.isFiniteMeasure
      have hle : p₂.2.real univ ≤ M_tot0 := le_of_forall_pos_le_add fun η hη ↦ by
        obtain ⟨K, hK⟩ := hS_unif x μ hμ η hη; set k := max K N_bd0
        have hN := (le_max_right K N_bd0).trans (hφ.id_le k)
        obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc (hNbd0_1.trans hN) ht₂
        set ℓ := Nat.floor (t₂ * (φ k : ℝ))
        set τ := t₂ - (ℓ : ℝ) * timeStep (φ k)
        have hb := hbd0 (φ k) hN x μ hμ hx_le0 hμ_supp0 hm_le0 ℓ hℓ τ hτ
        have := hb.2.1.isFiniteMeasure
        have hd : ‖(eulerLASInterp (φ k) g V s x μ ℓ τ).1 - p₂.1‖ +
            gWassDist (eulerLASInterp (φ k) g V s x μ ℓ τ).2 p₂.2 < η := by
          simpa [stateDist_def, eulerLASCurve_def, ℓ, τ] using
            hK k (le_max_left K N_bd0) t₂ ht₂
        have habs := abs_measureReal_sub_le_gWassDist (eulerLASInterp (φ k) g V s x μ ℓ τ).2 p₂.2
        linarith [hb.2.2.2.1.trans hb.2.2.2.2.1, neg_le_of_abs_le habs,
          norm_nonneg ((eulerLASInterp (φ k) g V s x μ ℓ τ).1 - p₂.1)]
      dsimp only [M₁]; linarith [le_max_right M₀ (max X_tot0 M_tot0), le_max_right X_tot0 M_tot0]
    have hp₂_supp : p₂.2.support ⊆ Metric.ball 0 R₁ := by
      have := hp₂_cf.isFiniteMeasure
      have : ∀ k, IsFiniteMeasure (eulerLASCurve (φ (k + N_bd0)) g V s x μ t₂).2 := fun k ↦ by
        have hN := (Nat.le_add_left N_bd0 k).trans (hφ.id_le _)
        obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc (hNbd0_1.trans hN) ht₂
        rw [eulerLASCurve_def]
        exact (hbd0 (φ (k + N_bd0)) hN x μ hμ hx_le0 hμ_supp0 hm_le0 _ hℓ _ hτ).2.1.isFiniteMeasure
      have hWg : Tendsto (fun k ↦ gWassDist (eulerLASCurve (φ (k + N_bd0)) g V s x μ t₂).2 p₂.2)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ gWassDist_nonneg _ _)
          (fun k ↦ by
            have hn := norm_nonneg ((eulerLASCurve (φ (k + N_bd0)) g V s x μ t₂).1 - p₂.1)
            dsimp only [Function.comp_apply]; rw [stateDist_def]; linarith)
          ((hS_spec t₂ ht₂ x μ hμ).2.comp (tendsto_add_atTop_nat N_bd0))
      have hcb := (support_subset_closedBall_of_tendsto_gWassDist (R := R_tot0) (fun k ↦ by
        have hN := (Nat.le_add_left N_bd0 k).trans (hφ.id_le _)
        obtain ⟨hℓ, hτ, _⟩ := floor_mul_timeStep_mem_loc (hNbd0_1.trans hN) ht₂
        rw [eulerLASCurve_def]
        exact (hbd0 (φ (k + N_bd0)) hN x μ hμ hx_le0 hμ_supp0 hm_le0 _ hℓ _ hτ).2.2.2.2.2.2.1.trans
          Metric.ball_subset_closedBall) hWg).1
      exact hcb.trans (Metric.closedBall_subset_ball (by
        dsimp only [R₁]; linarith [le_max_right R₀ R_tot0]))
    -- Show `stateDist (S t₁ p₂.1 p₂.2) (S (t₁ + t₂) x μ) ≤ ε` for every `ε > 0`
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set η : ℝ := ε / (2 * (2 + Real.exp (C_lip * T)))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨K₁, hK₁⟩ := hS_unif p₂.1 p₂.2 hp₂_cf η hη_pos
    obtain ⟨K₂, hK₂⟩ := hS_unif x μ hμ η hη_pos
    set C_N : ℝ := (3 + Real.exp (C_lip * T)) * L_t + C_err + 1
    have hCN_pos : 0 < C_N := by positivity
    obtain ⟨K₃, hK₃⟩ := exists_nat_gt (C_N / (ε / 2))
    set k := max (max (max K₁ K₂) K₃) (max (max N_bd0 N_st) (max N_lip N_bd1))
    set N := φ k
    have hN_bd0 : N_bd0 ≤ N :=
      (((le_max_left N_bd0 N_st).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
        (hφ.id_le k)
    have hN_st : N_st ≤ N :=
      (((le_max_right N_bd0 N_st).trans (le_max_left _ _)).trans (le_max_right _ _)).trans
        (hφ.id_le k)
    have hN_lip : N_lip ≤ N :=
      (((le_max_left N_lip N_bd1).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (hφ.id_le k)
    have hN_bd1 : N_bd1 ≤ N :=
      (((le_max_right N_lip N_bd1).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (hφ.id_le k)
    have hN1 : 1 ≤ N := hNbd0_1.trans hN_bd0
    have hNr : (0 : ℝ) < (N : ℝ) := by positivity
    have hΔ_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
    set ℓ₁ := Nat.floor (t₁ * (N : ℝ))
    set ℓ₂ := Nat.floor (t₂ * (N : ℝ))
    set t₁' := (ℓ₁ : ℝ) * timeStep N
    set t₂' := (ℓ₂ : ℝ) * timeStep N
    obtain ⟨_, hτ₁, _⟩ := floor_mul_timeStep_mem_loc hN1 ht₁
    obtain ⟨_, hτ₂, _⟩ := floor_mul_timeStep_mem_loc hN1 ht₂
    have ht₁'_mem : t₁' ∈ Icc 0 T := ⟨by positivity, by linarith [hτ₁.1, ht₁.2]⟩
    have ht₂'_mem : t₂' ∈ Icc 0 T := ⟨by positivity, by linarith [hτ₂.1, ht₂.2]⟩
    have ht12'_mem : t₁' + t₂' ∈ Icc 0 T :=
      ⟨add_nonneg ht₁'_mem.1 ht₂'_mem.1, by linarith [hτ₁.1, hτ₂.1, ht12]⟩
    -- Exact discrete shift identity on grid times
    have hstep_at : ∀ j : ℕ, (j : ℝ) * timeStep N ≤ T →
        eulerLASCurve N g V s x μ ((j : ℝ) * timeStep N) = eulerLASStep N g V s x μ j := by
      intro j hj
      have hmul : ((j : ℝ) * timeStep N) * (N : ℝ) = (j : ℝ) := by
        rw [timeStep_def]; field_simp [hNr.ne']
      rw [eulerLASCurve_def, hmul, Nat.floor_natCast, sub_self]
      have h0 := hbd0 N hN_bd0 x μ hμ hx_le0 hμ_supp0 hm_le0 j hj 0 ⟨le_rfl, hΔ_pos.le⟩
      exact eulerLASInterp_zero_eq hN1 hA.isPVF x μ j h0.1 h0.2.2.1 fun q hq ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [h0.2.2.2.2.2.2.2.1 q hq, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)]
    set qN := eulerLASStep N g V s x μ ℓ₂
    have hcur_t₂' : eulerLASCurve N g V s x μ t₂' = qN := hstep_at ℓ₂ ht₂'_mem.2
    have hbd_qN := hbd0 N hN_bd0 x μ hμ hx_le0 hμ_supp0 hm_le0 ℓ₂ ht₂'_mem.2 0 ⟨le_rfl, hΔ_pos.le⟩
    have hvel_qN : ∀ r ∈ (V qN.2).support, r.2 ∈ Metric.ball 0 (N : ℝ) := fun r hr ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hbd_qN.2.2.2.2.2.2.2.1 r hr, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)]
    have hz_qN := eulerLASInterp_zero_eq hN1 hA.isPVF x μ ℓ₂ hbd_qN.1 hbd_qN.2.2.1 hvel_qN
    have hqN_ball : qN.2.support ⊆ Metric.ball 0 R_tot0 := by
      have := hbd_qN.2.2.2.2.2.2.1; rwa [hz_qN] at this
    have hqN_x : ‖qN.1‖ ≤ M₁ := by
      have := hbd_qN.2.2.2.2.2.2.2.2.1; rw [hz_qN] at this
      dsimp only [M₁]; linarith [le_max_right M₀ (max X_tot0 M_tot0), le_max_left X_tot0 M_tot0]
    have hqN_mass : qN.2.real univ ≤ M₁ := by
      have := hbd_qN.2.2.2.1.trans hbd_qN.2.2.2.2.1; rw [hz_qN] at this
      dsimp only [M₁]; linarith [le_max_right M₀ (max X_tot0 M_tot0), le_max_right X_tot0 M_tot0]
    have hqN_supp : qN.2.support ⊆ Metric.ball 0 R₁ :=
      hqN_ball.trans (Metric.ball_subset_ball
        (by dsimp only [R₁]; linarith [le_max_right R₀ R_tot0]))
    have hqN_idem : spaceApprox N qN.2 = qN.2 :=
      spaceApprox_eulerLASStep_eq hN1 x μ ℓ₂
        (hqN_ball.trans ((Metric.ball_subset_ball (hRtot0_N.trans (Nat.cast_le.mpr hN_bd0))).trans
          Metric.ball_subset_closedBall))
    have hshift_step : eulerLASStep N g V s qN.1 qN.2 ℓ₁ = eulerLASStep N g V s x μ (ℓ₂ + ℓ₁) :=
      eulerLASStep_add N g V s x μ ℓ₂ ℓ₁ hqN_idem
    have hbd_12 := hbd0 N hN_bd0 x μ hμ hx_le0 hμ_supp0 hm_le0 (ℓ₂ + ℓ₁) (by
      push_cast; linarith [ht12'_mem.2]) 0 ⟨le_rfl, hΔ_pos.le⟩
    have hsemi_exact : eulerLASCurve N g V s qN.1 qN.2 t₁' =
        eulerLASCurve N g V s x μ (t₁' + t₂') := by
      have hmul1 : t₁' * (N : ℝ) = (ℓ₁ : ℝ) := by
        dsimp only [t₁']; rw [timeStep_def]; field_simp [hNr.ne']
      have hlhs : eulerLASCurve N g V s qN.1 qN.2 t₁' = eulerLASStep N g V s qN.1 qN.2 ℓ₁ := by
        rw [eulerLASCurve_def, hmul1, Nat.floor_natCast, sub_self]
        refine eulerLASInterp_zero_eq hN1 hA.isPVF qN.1 qN.2 ℓ₁
          (hshift_step ▸ hbd_12.1) (hshift_step ▸ hbd_12.2.2.1) fun r hr ↦ ?_
        rw [hshift_step] at hr
        rw [Metric.mem_ball, dist_zero_right]
        linarith [hbd_12.2.2.2.2.2.2.2.1 r hr, hCV0_N.trans (Nat.cast_le.mpr hN_bd0)]
      have hsum_eq : t₁' + t₂' = ((ℓ₂ + ℓ₁ : ℕ) : ℝ) * timeStep N := by
        dsimp only [t₁', t₂']; push_cast; ring
      rw [hlhs, hshift_step, hsum_eq, hstep_at (ℓ₂ + ℓ₁) (by push_cast; linarith [ht12'_mem.2])]
    -- Combine the 5-step triangle inequality
    have hx_le1 : ‖x‖ ≤ M₁ := by dsimp only [M₁]; linarith [le_max_left M₀ (max X_tot0 M_tot0)]
    have hm_le1 : μ.real univ ≤ M₁ := by
      dsimp only [M₁]; linarith [le_max_left M₀ (max X_tot0 M_tot0)]
    have hμ_supp1 : μ.support ⊆ Metric.ball 0 R₁ :=
      hμ_supp0.trans (Metric.ball_subset_ball
        (by dsimp only [R₁]; linarith [le_max_left R₀ R_tot0]))
    have := (hbd1 N hN_bd1 p₂.1 p₂.2 hp₂_cf hp₂_x hp₂_supp hp₂_mass t₁ ht₁).1.isFiniteMeasure
    have := (hbd1 N hN_bd1 p₂.1 p₂.2 hp₂_cf hp₂_x hp₂_supp hp₂_mass t₁' ht₁'_mem).1.isFiniteMeasure
    have := (hbd1 N hN_bd1 qN.1 qN.2 hbd_qN.1
      hqN_x hqN_supp hqN_mass t₁' ht₁'_mem).1.isFiniteMeasure
    have := (hbd1 N hN_bd1 x μ hμ hx_le1 hμ_supp1 hm_le1 (t₁ + t₂) ht12_mem).1.isFiniteMeasure
    have := (hbd1 N hN_bd1 x μ hμ hx_le1 hμ_supp1 hm_le1 (t₁' + t₂') ht12'_mem).1.isFiniteMeasure
    have := (hbd1 N hN_bd1 x μ hμ hx_le1 hμ_supp1 hm_le1 t₂ ht₂).1.isFiniteMeasure
    have := hbd_qN.1.isFiniteMeasure; have := hp₂_cf.isFiniteMeasure
    have hd1 : stateDist (S t₁ p₂.1 p₂.2) (eulerLASCurve N g V s p₂.1 p₂.2 t₁) < η := by
      rw [stateDist_comm]
      exact hK₁ k (((le_max_left K₁ K₂).trans (le_max_left _ _)).trans (le_max_left _ _)) t₁ ht₁
    have hd2 : stateDist (eulerLASCurve N g V s p₂.1 p₂.2 t₁)
        (eulerLASCurve N g V s p₂.1 p₂.2 t₁') ≤ L_t / (N : ℝ) := by
      have h := hlip N hN_lip p₂.1 p₂.2 hp₂_cf hp₂_x hp₂_supp hp₂_mass t₁ ht₁ t₁' ht₁'_mem
      have habs : |t₁ - t₁'| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg hτ₁.1, ← timeStep_def]; exact hτ₁.2
      exact h.trans ((mul_le_mul_of_nonneg_left habs hLt_pos.le).trans_eq (by ring))
    have hp2_qN : stateDist p₂ qN ≤ η + L_t / (N : ℝ) := by
      have htri := stateDist_triangle p₂ (eulerLASCurve N g V s x μ t₂) qN
      rw [stateDist_comm p₂ (eulerLASCurve N g V s x μ t₂)] at htri
      have ha : stateDist (eulerLASCurve N g V s x μ t₂) p₂ < η :=
        hK₂ k (((le_max_right K₁ K₂).trans (le_max_left _ _)).trans (le_max_left _ _)) t₂ ht₂
      have hb := hlip N hN_lip x μ hμ hx_le1 hμ_supp1 hm_le1 t₂ ht₂ t₂' ht₂'_mem
      have habs : |t₂ - t₂'| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg hτ₂.1, ← timeStep_def]; exact hτ₂.2
      have hb' : stateDist (eulerLASCurve N g V s x μ t₂) qN ≤ L_t / (N : ℝ) := by
        rw [← hcur_t₂']
        exact hb.trans ((mul_le_mul_of_nonneg_left habs hLt_pos.le).trans_eq (by ring))
      linarith
    have hd3 : stateDist (eulerLASCurve N g V s p₂.1 p₂.2 t₁')
        (eulerLASCurve N g V s x μ (t₁' + t₂')) ≤
        Real.exp (C_lip * T) * (η + L_t / (N : ℝ)) + C_err / (N : ℝ) := by
      rw [← hsemi_exact]
      have h := hstab N hN_st p₂.1 qN.1 p₂.2 qN.2 hp₂_cf hbd_qN.1 hp₂_x hqN_x hp₂_supp hqN_supp
        hp₂_mass hqN_mass t₁' ht₁'_mem
      have hexp : Real.exp (C_lip * t₁') ≤ Real.exp (C_lip * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₁'_mem.2 hClip_pos.le)
      have hmul := mul_le_mul hexp hp2_qN (stateDist_nonneg p₂ qN) (Real.exp_pos _).le
      linarith
    have hd4 : stateDist (eulerLASCurve N g V s x μ (t₁' + t₂'))
        (eulerLASCurve N g V s x μ (t₁ + t₂)) ≤ 2 * L_t / (N : ℝ) := by
      have h := hlip N hN_lip x μ hμ hx_le1 hμ_supp1 hm_le1 (t₁' + t₂') ht12'_mem (t₁ + t₂) ht12_mem
      have habs : |(t₁' + t₂') - (t₁ + t₂)| ≤ 2 / (N : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ₁.1, hτ₂.1])]
        have h1 : t₁ - t₁' ≤ 1 / (N : ℝ) := by rw [← timeStep_def]; exact hτ₁.2
        have h2 : t₂ - t₂' ≤ 1 / (N : ℝ) := by rw [← timeStep_def]; exact hτ₂.2
        linarith [show 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
      exact h.trans ((mul_le_mul_of_nonneg_left habs hLt_pos.le).trans_eq (by ring))
    have hd5 : stateDist (eulerLASCurve N g V s x μ (t₁ + t₂)) (S (t₁ + t₂) x μ) < η :=
      hK₂ k (((le_max_right K₁ K₂).trans (le_max_left _ _)).trans (le_max_left _ _))
        (t₁ + t₂) ht12_mem
    have htri1 := stateDist_triangle (S t₁ p₂.1 p₂.2) (eulerLASCurve N g V s p₂.1 p₂.2 t₁)
      (S (t₁ + t₂) x μ)
    have htri2 := stateDist_triangle (eulerLASCurve N g V s p₂.1 p₂.2 t₁)
      (eulerLASCurve N g V s p₂.1 p₂.2 t₁') (S (t₁ + t₂) x μ)
    have htri3 := stateDist_triangle (eulerLASCurve N g V s p₂.1 p₂.2 t₁')
      (eulerLASCurve N g V s x μ (t₁' + t₂')) (S (t₁ + t₂) x μ)
    have htri4 := stateDist_triangle (eulerLASCurve N g V s x μ (t₁' + t₂'))
      (eulerLASCurve N g V s x μ (t₁ + t₂)) (S (t₁ + t₂) x μ)
    have hN_gt : C_N / (ε / 2) < (N : ℝ) :=
      hK₃.trans_le (Nat.cast_le.mpr (((le_max_right _ K₃).trans (le_max_left _ _)).trans
        (hφ.id_le k)))
    have hCN_lt : C_N / (N : ℝ) < ε / 2 :=
      (div_lt_iff₀ hNr).mpr (by linarith [(div_lt_iff₀ (half_pos hε)).mp hN_gt])
    have hη_eq : (2 + Real.exp (C_lip * T)) * η = ε / 2 := by
      dsimp only [η]; field_simp [show 2 + Real.exp (C_lip * T) ≠ 0 by positivity]
    have hN_part : L_t / (N : ℝ) + (Real.exp (C_lip * T) * (L_t / (N : ℝ)) + C_err / (N : ℝ)) +
        2 * L_t / (N : ℝ) ≤ C_N / (N : ℝ) := by
      rw [show L_t / (N : ℝ) + (Real.exp (C_lip * T) * (L_t / (N : ℝ)) + C_err / (N : ℝ)) +
          2 * L_t / (N : ℝ) = ((3 + Real.exp (C_lip * T)) * L_t + C_err) / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by dsimp only [C_N]; linarith) hNr.le
    linarith [show η + L_t / (N : ℝ) + (Real.exp (C_lip * T) * (η + L_t / (N : ℝ)) +
        C_err / (N : ℝ)) + 2 * L_t / (N : ℝ) + η =
        (2 + Real.exp (C_lip * T)) * η +
        (L_t / (N : ℝ) + (Real.exp (C_lip * T) * (L_t / (N : ℝ)) + C_err / (N : ℝ)) +
          2 * L_t / (N : ℝ)) by ring]
  -- Quantitative bounds (item 4 of `IsLipschitzSemigroupWith`)
  have hS_bds : ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
        IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
        ‖x‖ ≤ M → ‖y‖ ≤ M →
        μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
        μ.real univ + ν.real univ ≤ M →
        ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          ‖(S t₁ x μ).1‖ ≤ C ∧
          (S t₁ x μ).2.support ⊆ Metric.ball 0 (Real.exp (C * t₁) * (R + M + Rbar + 1)) ∧
          ‖(S t₁ x μ).1 - (S t₁ y ν).1‖ + gWassDist (S t₁ x μ).2 (S t₁ y ν).2 ≤
            Real.exp (C * t₁) * (‖x - y‖ + gWassDist μ ν) ∧
          ‖(S t₁ x μ).1 - (S t₂ x μ).1‖ + gWassDist (S t₁ x μ).2 (S t₂ x μ).2 ≤
            C * |t₁ - t₂| := by
    intro R hR M hM
    obtain ⟨C_V, hCV_pos, _, _, _, _, X_tot, hXtot_pos, N₁, _, _, _, hbd⟩ :=
      eulerLASCurve_uniform_bounds hA hRbar_pos hRbar hT hR hM
    obtain ⟨L_t, hLt_pos, N₂, _, hlip⟩ := eulerLASCurve_lipschitz_time hA hT hR hM
    obtain ⟨C_lip, hClip_pos, C_err, hCerr_pos, N₃, _, hstab⟩ :=
      eulerLASCurve_stability hA hT hR hM
    set C : ℝ := max (max X_tot C_V) (max C_lip L_t) + 1
    have hC_pos : 0 < C := by positivity
    have hX_C : X_tot ≤ C := by
      dsimp only [C]; linarith [le_max_left (max X_tot C_V) (max C_lip L_t), le_max_left X_tot C_V]
    have hCV_C : C_V ≤ C := by
      dsimp only [C]; linarith [le_max_left (max X_tot C_V) (max C_lip L_t), le_max_right X_tot C_V]
    have hClip_C : C_lip ≤ C := by
      dsimp only [C]
      linarith [le_max_right (max X_tot C_V) (max C_lip L_t), le_max_left C_lip L_t]
    have hLt_C : L_t ≤ C := by
      dsimp only [C]
      linarith [le_max_right (max X_tot C_V) (max C_lip L_t), le_max_right C_lip L_t]
    refine ⟨C, hC_pos, fun x y μ ν hμ hν hx hy hμ_supp hν_supp hmass t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hμ_m : μ.real univ ≤ M := by
      have : 0 ≤ ν.real univ := ENNReal.toReal_nonneg; linarith
    have hν_m : ν.real univ ≤ M := by
      have : 0 ≤ μ.real univ := ENNReal.toReal_nonneg; linarith
    have := (hS_spec t₁ ht₁ x μ hμ).1.isFiniteMeasure
    have := (hS_spec t₂ ht₂ x μ hμ).1.isFiniteMeasure
    have := (hS_spec t₁ ht₁ y ν hν).1.isFiniteMeasure
    -- (1) ODE norm bound `‖(S t₁ x μ).1‖ ≤ C`
    have hb1 : ‖(S t₁ x μ).1‖ ≤ C := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨K, hK⟩ := hS_unif x μ hμ η hη; set k := max K N₁
      have hN := (le_max_right K N₁).trans (hφ.id_le k)
      have hb := hbd (φ k) hN x μ hμ hx hμ_supp hμ_m t₁ ht₁
      have hd := hK k (le_max_left K N₁) t₁ ht₁; rw [stateDist_def] at hd
      have htri : ‖(S t₁ x μ).1‖ ≤ ‖(eulerLASCurve (φ k) g V s x μ t₁).1 - (S t₁ x μ).1‖ +
          ‖(eulerLASCurve (φ k) g V s x μ t₁).1‖ := by
        have := norm_add_le ((S t₁ x μ).1 - (eulerLASCurve (φ k) g V s x μ t₁).1)
          (eulerLASCurve (φ k) g V s x μ t₁).1
        rw [sub_add_cancel, norm_sub_rev] at this; exact this
      linarith [hb.2.2.2.2.2.1, gWassDist_nonneg (eulerLASCurve (φ k) g V s x μ t₁).2 (S t₁ x μ).2]
    -- (2) Exponential support bound `(S t₁ x μ).2.support ⊆ B(0, e^{C t₁}(R + M + Rbar + 1))`
    have hb2 : (S t₁ x μ).2.support ⊆ Metric.ball 0 (Real.exp (C * t₁) * (R + M + Rbar + 1)) := by
      set r_tgt := Real.exp (C * t₁) * (R + M + Rbar + 1)
      set r_0 := Real.exp (C_V * t₁) * (R + Rbar + 1) - 1
      have hr0_lt : r_0 < r_tgt := by
        have h1 : Real.exp (C_V * t₁) ≤ Real.exp (C * t₁) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCV_C ht₁.1)
        have h2 := mul_le_mul h1 (show R + Rbar + 1 ≤ R + M + Rbar + 1 by linarith)
          (by positivity) (Real.exp_pos _).le
        dsimp only [r_0, r_tgt]; linarith
      set r_mid := (r_0 + r_tgt) / 2
      have hrad_tend : Tendsto (fun k ↦ Real.exp ((C_V + Real.sqrt n / (φ k : ℝ)) * t₁) *
          (R + Real.sqrt n / ((φ k : ℝ) ^ 2) + Rbar + 1) - 1) atTop (𝓝 r_0) := by
        have hinv : Tendsto (fun k ↦ (1 : ℝ) / (φ k : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
        have h1 : Tendsto (fun k ↦ Real.sqrt n / (φ k : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt n)).mul hinv
        have h2 : Tendsto (fun k ↦ Real.sqrt n / ((φ k : ℝ) ^ 2)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv, sq, mul_assoc] using
            ((tendsto_const_nhds (x := Real.sqrt n)).mul hinv).mul hinv
        have h3 := (Real.continuous_exp.tendsto (C_V * t₁)).comp
          (by simpa using ((tendsto_const_nhds.add h1).mul tendsto_const_nhds))
        have h4 : Tendsto (fun k ↦ R + Real.sqrt n / ((φ k : ℝ) ^ 2) + Rbar + 1) atTop
            (𝓝 (R + Rbar + 1)) := by
          simpa using (((tendsto_const_nhds.add h2).add tendsto_const_nhds).add tendsto_const_nhds)
        simpa [r_0] using (h3.mul h4).sub tendsto_const_nhds
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hrad_tend.eventually (Iio_mem_nhds
        (show r_0 < r_mid by dsimp only [r_mid]; linarith)))
      set K_sh := max K₀ N₁
      have : ∀ k, IsFiniteMeasure (eulerLASCurve (φ (k + K_sh)) g V s x μ t₁).2 := fun k ↦
        (hbd (φ (k + K_sh)) (((le_max_right K₀ N₁).trans (Nat.le_add_left K_sh k)).trans
          (hφ.id_le _)) x μ hμ hx hμ_supp hμ_m t₁ ht₁).1.isFiniteMeasure
      have hWg : Tendsto (fun k ↦ gWassDist (eulerLASCurve (φ (k + K_sh)) g V s x μ t₁).2
          (S t₁ x μ).2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ gWassDist_nonneg _ _)
          (fun k ↦ by
            dsimp only [Function.comp_apply]; rw [stateDist_def]
            linarith [norm_nonneg
              ((eulerLASCurve (φ (k + K_sh)) g V s x μ t₁).1 - (S t₁ x μ).1)])
          ((hS_spec t₁ ht₁ x μ hμ).2.comp (tendsto_add_atTop_nat K_sh))
      have hcb := (support_subset_closedBall_of_tendsto_gWassDist (R := r_mid) (fun k ↦ by
        have hkN : N₁ ≤ φ (k + K_sh) :=
          ((le_max_right K₀ N₁).trans (Nat.le_add_left K_sh k)).trans (hφ.id_le _)
        have hrad := (hK₀ (k + K_sh) ((le_max_left K₀ N₁).trans (Nat.le_add_left K_sh k))).le
        exact ((hbd (φ (k + K_sh)) hkN x μ hμ hx hμ_supp hμ_m t₁ ht₁).2.2.2.1.trans
          (Metric.ball_subset_ball hrad)).trans Metric.ball_subset_closedBall) hWg).1
      exact hcb.trans (Metric.closedBall_subset_ball (by dsimp only [r_mid]; linarith))
    -- (3) Spatial Lipschitz stability
    have hb3 : ‖(S t₁ x μ).1 - (S t₁ y ν).1‖ + gWassDist (S t₁ x μ).2 (S t₁ y ν).2 ≤
        Real.exp (C * t₁) * (‖x - y‖ + gWassDist μ ν) := by
      rw [← stateDist_def, ← stateDist_def (x, μ) (y, ν)]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨K₁, hK₁⟩ := hS_unif x μ hμ (η / 3) (by positivity)
      obtain ⟨K₂, hK₂⟩ := hS_unif y ν hν (η / 3) (by positivity)
      obtain ⟨K₃, hK₃⟩ := exists_nat_gt (C_err / (η / 3))
      set k := max (max K₁ K₂) (max K₃ (max N₁ N₃))
      have hN1 : N₁ ≤ φ k :=
        ((le_max_left N₁ N₃).trans (le_max_right K₃ _)).trans
          ((le_max_right _ _).trans (hφ.id_le k))
      have hN3 : N₃ ≤ φ k :=
        ((le_max_right N₁ N₃).trans (le_max_right K₃ _)).trans
          ((le_max_right _ _).trans (hφ.id_le k))
      have := (hbd (φ k) hN1 x μ hμ hx hμ_supp hμ_m t₁ ht₁).1.isFiniteMeasure
      have := (hbd (φ k) hN1 y ν hν hy hν_supp hν_m t₁ ht₁).1.isFiniteMeasure
      have h1 := hK₁ k ((le_max_left K₁ K₂).trans (le_max_left _ _)) t₁ ht₁
      have h2 := hK₂ k ((le_max_right K₁ K₂).trans (le_max_left _ _)) t₁ ht₁
      have hst := hstab (φ k) hN3 x y μ ν hμ hν hx hy hμ_supp hν_supp hμ_m hν_m t₁ ht₁
      have hgt : C_err / (η / 3) < (φ k : ℝ) :=
        hK₃.trans_le (Nat.cast_le.mpr (((le_max_left K₃ _).trans (le_max_right _ _)).trans
          (hφ.id_le k)))
      have hpos : (0 : ℝ) < (φ k : ℝ) := by
        have := div_pos hCerr_pos (by positivity : (0 : ℝ) < η / 3); linarith
      have herr : C_err / (φ k : ℝ) < η / 3 :=
        (div_lt_iff₀ hpos).mpr
          (by linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < η / 3)).mp hgt])
      have hexp : Real.exp (C_lip * t₁) ≤ Real.exp (C * t₁) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hClip_C ht₁.1)
      have htri1 := stateDist_triangle (S t₁ x μ) (eulerLASCurve (φ k) g V s x μ t₁) (S t₁ y ν)
      rw [stateDist_comm (S t₁ x μ) (eulerLASCurve (φ k) g V s x μ t₁)] at htri1
      have htri2 := stateDist_triangle (eulerLASCurve (φ k) g V s x μ t₁)
        (eulerLASCurve (φ k) g V s y ν t₁) (S t₁ y ν)
      linarith [mul_le_mul_of_nonneg_right hexp (stateDist_nonneg (x, μ) (y, ν))]
    -- (4) Time Lipschitz continuity
    have hb4 : ‖(S t₁ x μ).1 - (S t₂ x μ).1‖ + gWassDist (S t₁ x μ).2 (S t₂ x μ).2 ≤
        C * |t₁ - t₂| := by
      rw [← stateDist_def]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨K, hK⟩ := hS_unif x μ hμ (η / 2) (half_pos hη)
      set k := max K (max N₁ N₂)
      have hN1 : N₁ ≤ φ k :=
        ((le_max_left N₁ N₂).trans (le_max_right K _)).trans (hφ.id_le k)
      have hN2 : N₂ ≤ φ k :=
        ((le_max_right N₁ N₂).trans (le_max_right K _)).trans (hφ.id_le k)
      have := (hbd (φ k) hN1 x μ hμ hx hμ_supp hμ_m t₁ ht₁).1.isFiniteMeasure
      have := (hbd (φ k) hN1 x μ hμ hx hμ_supp hμ_m t₂ ht₂).1.isFiniteMeasure
      have h1 := hK k (le_max_left K _) t₁ ht₁
      have h2 := hK k (le_max_left K _) t₂ ht₂
      have hl := hlip (φ k) hN2 x μ hμ hx hμ_supp hμ_m t₁ ht₁ t₂ ht₂
      have htri1 := stateDist_triangle (S t₁ x μ) (eulerLASCurve (φ k) g V s x μ t₁) (S t₂ x μ)
      rw [stateDist_comm (S t₁ x μ) (eulerLASCurve (φ k) g V s x μ t₁)] at htri1
      have htri2 := stateDist_triangle (eulerLASCurve (φ k) g V s x μ t₁)
        (eulerLASCurve (φ k) g V s x μ t₂) (S t₂ x μ)
      linarith [mul_le_mul_of_nonneg_right hLt_C (abs_nonneg (t₁ - t₂))]
    exact ⟨hb1, hb2, hb3, hb4⟩
  exact ⟨S, φ, hφ, isLipschitzSemigroupWith_iff.mpr ⟨hS_zero, hS_semi, hS_sol, hS_bds⟩, hS_unif⟩

end

end

end Papers.arxiv_2203_14515
