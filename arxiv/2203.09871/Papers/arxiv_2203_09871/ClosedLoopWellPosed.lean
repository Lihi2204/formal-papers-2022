module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.AdmissiblePerturbation
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.ProjIcc

/-!
# Global Volterra Fixed-Point Solver and Closed-Loop Well-Posedness

Operator-theoretic Volterra fixed-point machinery and closed-loop semigroup construction for
Section 3 of Paunonen and Humaloja (2022), *On Robust Regulation of PDEs: from Abstract Methods to
PDE Controllers* (`arXiv:2203.09871v1`):
- `exists_volterraFixedPoint`: global unique continuous fixed point on $[0, \infty)$ for causal
  $L^2$-Volterra operators on $C([0, T], Z)$ via iterated Banach contractions, together with
  linear growth bounds on compact horizons.
- Finite-horizon multi-step input-to-state and causal input-output $L^2$ bounds
  (`AdmissibleControlOperator.inputMap_bound_nat`, `unforced_obs_l2_nat_of_unit`,
  `AdmissibleControlOperator.traj_obs_l2_causal_nat`).
- `canonicalClosedLoop`: unconditional construction of `ClosedLoopRegulationSystem plant ctrl` for
  any `PlantWithDisturbance` and any `AbstractController` (`[Pau16a, Thm. 3]`, `\eqref{eq:CLsys}`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2203_09871

/-! ### 1. Global Volterra Fixed-Point Solver -/

section VolterraSolver

private theorem exists_pow_div_factorial_lt_quarter (A : ℝ) (hA : 0 ≤ A) :
    ∃ m : ℕ, 1 ≤ m ∧ A ^ m / (Nat.factorial m : ℝ) < 1 / 4 := by
  let N0 : ℕ := ⌊2 * A⌋₊ + 1
  have hN0_pos : 0 < N0 := Nat.succ_pos _
  have hA_div : A / (N0 : ℝ) ≤ 1 / 2 := by
    have hlt : 2 * A < (N0 : ℝ) := by
      dsimp [N0]; exact_mod_cast Nat.lt_floor_add_one (2 * A)
    rw [div_le_iff₀ (by exact_mod_cast hN0_pos)]
    linarith
  let C0 : ℝ := A ^ N0 / (Nat.factorial N0 : ℝ)
  have hC0_nn : 0 ≤ C0 := div_nonneg (pow_nonneg hA N0) (Nat.cast_nonneg _)
  have hstep : ∀ k : ℕ,
      A ^ (N0 + k) / (Nat.factorial (N0 + k) : ℝ) ≤ C0 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [C0]
    | succ k ih =>
      rw [Nat.add_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hden : (N0 : ℝ) ≤ ((N0 + k).succ : ℝ) := by exact_mod_cast Nat.le_add_right N0 (k + 1)
      have hquot : A / ((N0 + k).succ : ℝ) ≤ 1 / 2 :=
        (div_le_div_of_nonneg_left hA (by exact_mod_cast hN0_pos) hden).trans hA_div
      have hsplit_div : A ^ (N0 + k) * A /
            (((N0 + k + 1 : ℕ) : ℝ) * (Nat.factorial (N0 + k) : ℝ)) =
          (A ^ (N0 + k) / (Nat.factorial (N0 + k) : ℝ)) * (A / ((N0 + k).succ : ℝ)) := by
        change A ^ (N0 + k) * A / (((N0 + k).succ : ℝ) * (Nat.factorial (N0 + k) : ℝ)) = _
        ring
      calc A ^ (N0 + k) * A / (((N0 + k + 1 : ℕ) : ℝ) * (Nat.factorial (N0 + k) : ℝ))
          = (A ^ (N0 + k) / (Nat.factorial (N0 + k) : ℝ)) * (A / ((N0 + k).succ : ℝ)) :=
            hsplit_div
        _ ≤ (C0 * (1 / 2 : ℝ) ^ k) * (1 / 2) :=
            mul_le_mul ih hquot (div_nonneg hA (Nat.cast_nonneg _)) (by positivity)
        _ = C0 * (1 / 2 : ℝ) ^ (k + 1) := by ring
  let k : ℕ := ⌊4 * C0⌋₊ + 1
  refine ⟨N0 + k, by omega, ?_⟩
  have hk_gt : 4 * C0 < (k : ℝ) := by
    dsimp [k]; exact_mod_cast Nat.lt_floor_add_one (4 * C0)
  have hpow2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ n ihn =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        push_cast; rw [pow_succ]; linarith
  have hhalf : C0 * (1 / 2 : ℝ) ^ k < 1 / 4 := by
    rw [one_div_pow, ← div_eq_mul_one_div]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_lt_iff₀ h2pos]
    calc C0
        < (k : ℝ) / 4 := by linarith
      _ ≤ (2 : ℝ) ^ k / 4 := by linarith
      _ = 1 / 4 * (2 : ℝ) ^ k := by ring
  exact (hstep k).trans_lt hhalf

/-- **Global Volterra fixed-point theorem on $[0, \infty)$**, including uniform linear growth
control of the solution on $[0, N + 1]$ by the forcing supremum. -/
theorem exists_volterraFixedPoint {Z : Type*}
    [NormedAddCommGroup Z] [CompleteSpace Z]
    (Ψ : ℝ → (ℝ → Z) → Z)
    (hΨ_zero : ∀ z : ℝ → Z, Ψ 0 z = 0)
    (hΨ_congr : ∀ {t : ℝ} {z1 z2 : ℝ → Z}, 0 ≤ t →
      ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
      EqOn z1 z2 (Icc 0 t) → Ψ t z1 = Ψ t z2)
    (hΨ_sub : ∀ {t : ℝ} {z1 z2 : ℝ → Z}, 0 ≤ t →
      ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
      Ψ t (fun s ↦ z1 s - z2 s) = Ψ t z1 - Ψ t z2)
    (hΨ_cont : ∀ {z : ℝ → Z}, ContinuousOn z (Ici 0) → ContinuousOn (fun t ↦ Ψ t z) (Ici 0))
    (hΨ_bound : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ {t : ℝ} {z : ℝ → Z},
      0 ≤ t → t ≤ (N : ℝ) → ContinuousOn z (Ici 0) →
      ‖Ψ t z‖ ^ 2 ≤ C_N ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2) :
    (∀ N : ℕ, ∃ K_N : ℝ, 0 ≤ K_N ∧ ∀ {g0 z : ℝ → Z},
      ContinuousOn g0 (Ici 0) → ContinuousOn z (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → z t = g0 t + Ψ t z) →
      ∀ {M0 : ℝ}, 0 ≤ M0 → (∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), ‖g0 t‖ ≤ M0) →
      ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), ‖z t‖ ≤ K_N * M0) ∧
    ∀ {g0 : ℝ → Z}, ContinuousOn g0 (Ici 0) →
      ∃ z : ℝ → Z, ContinuousOn z (Ici 0) ∧ (∀ t : ℝ, t ≤ 0 → z t = g0 0) ∧
        (∀ t : ℝ, 0 ≤ t → z t = g0 t + Ψ t z) ∧
        ∀ z' : ℝ → Z, ContinuousOn z' (Ici 0) →
          (∀ t : ℝ, 0 ≤ t → z' t = g0 t + Ψ t z') → EqOn z' z (Ici 0) := by
  -- Shared compact-interval operator and iterate contraction lemma on `Icc 0 (N + 1)`:
  have hinterval_core : ∀ (N : ℕ), ∃ (K_N : ℝ), 0 ≤ K_N ∧
      (∀ {g0 z : ℝ → Z}, ContinuousOn g0 (Ici 0) → ContinuousOn z (Ici 0) →
        (∀ t : ℝ, 0 ≤ t → z t = g0 t + Ψ t z) →
        ∀ {M0 : ℝ}, 0 ≤ M0 → (∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), ‖g0 t‖ ≤ M0) →
        ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), ‖z t‖ ≤ K_N * M0) ∧
      (∀ {g0 : ℝ → Z}, ContinuousOn g0 (Ici 0) →
        ∃ fN : C(Icc (0 : ℝ) ((N : ℝ) + 1), Z),
          (∀ t : Icc (0 : ℝ) ((N : ℝ) + 1),
            fN t = g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend (by positivity) fN)) ∧
          ∀ f' : C(Icc (0 : ℝ) ((N : ℝ) + 1), Z),
            (∀ t : Icc (0 : ℝ) ((N : ℝ) + 1),
              f' t = g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend (by positivity) f')) → f' = fN) := by
    intro N
    let T : ℝ := (N : ℝ) + 1
    have hT_nn : (0 : ℝ) ≤ T := by positivity
    obtain ⟨CN, hCN_nn, hboundN⟩ := hΨ_bound (N + 1)
    obtain ⟨m, _, hm_lt⟩ := exists_pow_div_factorial_lt_quarter (CN ^ 2 * T) (by positivity)
    let L1 : ℝ := CN * Real.sqrt T
    have hL1_nn : 0 ≤ L1 := mul_nonneg hCN_nn (Real.sqrt_nonneg T)
    let K_N : ℝ := 2 * ∑ k ∈ Finset.range m, L1 ^ k
    -- Helper constructing `F` and its `m`-th iterate contraction for a given `g0`:
    have hF_props : ∀ {g0 : ℝ → Z} (hg0 : ContinuousOn g0 (Ici 0)),
        let F : C(Icc (0 : ℝ) T, Z) → C(Icc (0 : ℝ) T, Z) := fun f ↦
          { toFun := fun t ↦ g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend hT_nn f)
            continuous_toFun :=
              ((hg0.add (hΨ_cont f.continuous.Icc_extend'.continuousOn)).mono
                Icc_subset_Ici_self).domRestrict }
        (∀ (k : ℕ) (f1 f2 : C(Icc (0 : ℝ) T, Z)) (t : Icc (0 : ℝ) T),
          ‖(F^[k] f1) t - (F^[k] f2) t‖ ^ 2 ≤
            ((CN ^ 2 * (t : ℝ)) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2) ∧
        ContractingWith (1 / 2 : ℝ≥0) (F^[m]) := by
      intro g0 hg0 F
      have hiter : ∀ (k : ℕ) (f1 f2 : C(Icc (0 : ℝ) T, Z)) (t : Icc (0 : ℝ) T),
          ‖(F^[k] f1) t - (F^[k] f2) t‖ ^ 2 ≤
            ((CN ^ 2 * (t : ℝ)) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2 := by
        intro k
        induction k with
        | zero =>
          intro f1 f2 t
          simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
            div_one, one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (f1 - f2) t) 2
        | succ k ih =>
          intro f1 f2 t
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          let u1 := F^[k] f1
          let u2 := F^[k] f2
          have hdiff_F : (F u1) t - (F u2) t =
              Ψ (t : ℝ) (fun s ↦ Set.IccExtend hT_nn u1 s - Set.IccExtend hT_nn u2 s) := by
            change (g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend hT_nn u1)) -
                (g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend hT_nn u2)) = _
            rw [hΨ_sub t.2.1 u1.continuous.Icc_extend'.continuousOn
              u2.continuous.Icc_extend'.continuousOn]
            abel
          rw [hdiff_F]
          have ht_le_nat : (t : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact t.2.2
          have hb := hboundN t.2.1 ht_le_nat
            (z := fun s ↦ Set.IccExtend hT_nn u1 s - Set.IccExtend hT_nn u2 s)
            ((u1.continuous.Icc_extend' (h := hT_nn)).sub
              (u2.continuous.Icc_extend' (h := hT_nn))).continuousOn
          have hint_poly : IntegrableOn
              (fun s : ℝ ↦ ((CN ^ 2 * s) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2)
              (Ioc 0 (t : ℝ)) volume :=
            (((continuous_const.mul continuous_id).pow k |>.div_const _ |>.mul
              continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Ioc_subset_Icc_self
          have hint_lhs : IntegrableOn
              (fun s ↦ ‖Set.IccExtend hT_nn u1 s - Set.IccExtend hT_nn u2 s‖ ^ 2)
              (Ioc 0 (t : ℝ)) volume :=
            ((((u1.continuous.Icc_extend'.sub u2.continuous.Icc_extend').norm.pow 2).continuousOn
              ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
          have hint_le : (∫ s in Ioc 0 (t : ℝ),
                ‖Set.IccExtend hT_nn u1 s - Set.IccExtend hT_nn u2 s‖ ^ 2) ≤
              ∫ s in Ioc 0 (t : ℝ),
                ((CN ^ 2 * s) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2 := by
            refine integral_mono_ae hint_lhs hint_poly ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
            rw [Set.IccExtend_of_mem hT_nn u1 hs_mem, Set.IccExtend_of_mem hT_nn u2 hs_mem]
            exact ih f1 f2 ⟨s, hs_mem⟩
          have hprim : (∫ s in Ioc 0 (t : ℝ),
                ((CN ^ 2 * s) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2) =
              (((CN ^ 2) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2) *
                ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
            have heq : (fun s : ℝ ↦ ((CN ^ 2 * s) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2) =
                fun s : ℝ ↦ (((CN ^ 2) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2) * s ^ k :=
              funext fun s ↦ by rw [mul_pow]; ring
            rw [heq, integral_const_mul, ← intervalIntegral.integral_of_le t.2.1, integral_pow,
              zero_pow (Nat.succ_ne_zero k), sub_zero]
            push_cast
            rfl
          calc ‖Ψ (t : ℝ) (fun s ↦ Set.IccExtend hT_nn u1 s - Set.IccExtend hT_nn u2 s)‖ ^ 2
              ≤ CN ^ 2 * ∫ s in Ioc 0 (t : ℝ),
                  ‖Set.IccExtend hT_nn u1 s - Set.IccExtend hT_nn u2 s‖ ^ 2 := hb
            _ ≤ CN ^ 2 * ∫ s in Ioc 0 (t : ℝ),
                  ((CN ^ 2 * s) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hint_le (sq_nonneg CN)
            _ = CN ^ 2 * ((((CN ^ 2) ^ k / (Nat.factorial k : ℝ)) * ‖f1 - f2‖ ^ 2) *
                  ((t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) := by rw [hprim]
            _ = ((CN ^ 2 * (t : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) * ‖f1 - f2‖ ^ 2 := by
                rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
                ring
      have hlip : LipschitzWith (1 / 2 : ℝ≥0) (F^[m]) := by
        refine LipschitzWith.of_dist_le_mul fun f1 f2 ↦ ?_
        rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
        have ht_pow : (CN ^ 2 * (t : ℝ)) ^ m ≤ (CN ^ 2 * T) ^ m :=
          pow_le_pow_left₀ (mul_nonneg (sq_nonneg CN) t.2.1)
            (mul_le_mul_of_nonneg_left t.2.2 (sq_nonneg CN)) m
        have h1 := hiter m f1 f2 t
        have h2 : ((CN ^ 2 * (t : ℝ)) ^ m / (Nat.factorial m : ℝ)) * ‖f1 - f2‖ ^ 2 ≤
            (1 / 4 : ℝ) * ‖f1 - f2‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (div_le_div_of_nonneg_right ht_pow (Nat.cast_nonneg _)).trans hm_lt.le
        have h12 : ‖(F^[m] f1 - F^[m] f2) t‖ ^ 2 ≤ (1 / 2 * ‖f1 - f2‖) ^ 2 := by
          rw [ContinuousMap.sub_apply]
          exact h1.trans (by linarith [h2])
        nlinarith [norm_nonneg ((F^[m] f1 - F^[m] f2) t), norm_nonneg (f1 - f2)]
      exact ⟨hiter, ⟨by norm_num, hlip⟩⟩
    refine ⟨K_N, by positivity, ?_, ?_⟩
    · intro g0 z hg0 hz hzeq M0 hM0 hg0_le
      obtain ⟨hiter, hcontr⟩ := hF_props hg0
      let F : C(Icc (0 : ℝ) T, Z) → C(Icc (0 : ℝ) T, Z) := fun f ↦
        { toFun := fun t ↦ g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend hT_nn f)
          continuous_toFun :=
            ((hg0.add (hΨ_cont f.continuous.Icc_extend'.continuousOn)).mono
              Icc_subset_Ici_self).domRestrict }
      let fz : C(Icc (0 : ℝ) T, Z) :=
        ⟨(Icc 0 T).domRestrict z, (hz.mono Icc_subset_Ici_self).domRestrict⟩
      have hfz_fix : F fz = fz := by
        ext s
        change g0 (s : ℝ) + Ψ (s : ℝ) (Set.IccExtend hT_nn fz) = z (s : ℝ)
        rw [hzeq (s : ℝ) s.2.1]
        congr 1
        refine hΨ_congr s.2.1 fz.continuous.Icc_extend'.continuousOn hz fun r hr ↦ ?_
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans s.2.2⟩
        exact Set.IccExtend_of_mem hT_nn fz hrT
      have hF_step : ∀ f : C(Icc (0 : ℝ) T, Z), ‖F f‖ ≤ M0 + L1 * ‖f‖ := by
        intro f
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
        change ‖g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend hT_nn f)‖ ≤ _
        have ht_le_nat : (t : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact t.2.2
        have hb := hboundN t.2.1 ht_le_nat
          (z := Set.IccExtend hT_nn f) (f.continuous.Icc_extend' (h := hT_nn)).continuousOn
        have hint_f : (∫ s in Ioc 0 (t : ℝ), ‖Set.IccExtend hT_nn f s‖ ^ 2) ≤ T * ‖f‖ ^ 2 := by
          have h1 : (∫ s in Ioc 0 (t : ℝ), ‖Set.IccExtend hT_nn f s‖ ^ 2) ≤
              ∫ _ in Ioc 0 (t : ℝ), ‖f‖ ^ 2 := by
            refine integral_mono_ae
              (((f.continuous.Icc_extend'.norm.pow 2).continuousOn.integrableOn_compact
                isCompact_Icc).mono_set Ioc_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
            rw [Set.IccExtend_of_mem hT_nn f hs_mem]
            exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f ⟨s, hs_mem⟩) 2
          have hconst : (∫ _ in Ioc 0 (t : ℝ), ‖f‖ ^ 2) = (t : ℝ) * ‖f‖ ^ 2 := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal t.2.1, smul_eq_mul]
          rw [hconst] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right t.2.2 (sq_nonneg ‖f‖))
        have hpsi_le : ‖Ψ (t : ℝ) (Set.IccExtend hT_nn f)‖ ≤ L1 * ‖f‖ := by
          have hL1_sq : (L1 * ‖f‖) ^ 2 = CN ^ 2 * (T * ‖f‖ ^ 2) := by
            dsimp [L1]; rw [mul_pow, mul_pow, Real.sq_sqrt hT_nn]; ring
          have hsq : ‖Ψ (t : ℝ) (Set.IccExtend hT_nn f)‖ ^ 2 ≤ (L1 * ‖f‖) ^ 2 := by
            rw [hL1_sq]
            exact hb.trans (mul_le_mul_of_nonneg_left hint_f (sq_nonneg CN))
          nlinarith [norm_nonneg (Ψ (t : ℝ) (Set.IccExtend hT_nn f)),
            mul_nonneg hL1_nn (norm_nonneg f)]
        exact (norm_add_le _ _).trans (add_le_add (hg0_le (t : ℝ) t.2) hpsi_le)
      have hF0_iter : ∀ k : ℕ, ‖F^[k] 0‖ ≤ (∑ j ∈ Finset.range k, L1 ^ j) * M0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', Finset.sum_range_succ]
          have hgeom : 1 + L1 * ∑ j ∈ Finset.range k, L1 ^ j =
              (∑ j ∈ Finset.range k, L1 ^ j) + L1 ^ k := by
            clear ih
            induction k with
            | zero => simp
            | succ n ihn =>
              rw [Finset.sum_range_succ, mul_add, ← add_assoc, ihn, pow_succ']
          calc ‖F (F^[k] 0)‖
              ≤ M0 + L1 * ‖F^[k] 0‖ := hF_step _
            _ ≤ M0 + L1 * ((∑ j ∈ Finset.range k, L1 ^ j) * M0) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hL1_nn)
            _ = (∑ j ∈ Finset.range k, L1 ^ j + L1 ^ k) * M0 := by
                linear_combination M0 * hgeom
      have hcontr_half : ‖F^[m] fz - F^[m] 0‖ ≤ (1 / 2 : ℝ) * ‖fz‖ := by
        have h := hcontr.2.dist_le_mul fz 0
        simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, sub_zero]
          using h
      have hfz_fix_m : F^[m] fz = fz := Function.IsFixedPt.iterate hfz_fix m
      have hfz_norm : ‖fz‖ ≤ K_N * M0 := by
        have htri : ‖fz‖ ≤ ‖F^[m] fz - F^[m] 0‖ + ‖F^[m] 0‖ := by
          simpa only [hfz_fix_m, sub_add_cancel] using norm_add_le (F^[m] fz - F^[m] 0) (F^[m] 0)
        have h0 := hF0_iter m
        dsimp only [K_N]
        linarith
      intro t ht
      exact (ContinuousMap.norm_coe_le_norm fz ⟨t, ht⟩).trans hfz_norm
    · intro g0 hg0
      obtain ⟨_, hcontr⟩ := hF_props hg0
      let F : C(Icc (0 : ℝ) T, Z) → C(Icc (0 : ℝ) T, Z) := fun f ↦
        { toFun := fun t ↦ g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend hT_nn f)
          continuous_toFun :=
            ((hg0.add (hΨ_cont f.continuous.Icc_extend'.continuousOn)).mono
              Icc_subset_Ici_self).domRestrict }
      let f0 : C(Icc (0 : ℝ) T, Z) := ContinuousMap.const _ (g0 0)
      obtain ⟨f_star, hf_fixed, _, _⟩ := hcontr.exists_fixedPoint f0 (edist_ne_top _ _)
      have huniq_iter : ∀ g : C(Icc (0 : ℝ) T, Z), Function.IsFixedPt (F^[m]) g → g = f_star :=
        fun g hg ↦ (hcontr.eq_or_edist_eq_top_of_fixedPoints hg hf_fixed).resolve_right
          (edist_ne_top _ _)
      have hF_fixed : F f_star = f_star := by
        refine huniq_iter (F f_star) ?_
        exact (Function.iterate_succ_apply F m f_star).symm.trans
          ((Function.iterate_succ_apply' F m f_star).trans (congrArg F hf_fixed.eq))
      refine ⟨f_star, fun t ↦ congrArg (fun h : C(Icc (0 : ℝ) T, Z) ↦ h t) hF_fixed.symm,
        fun f' hf' ↦ ?_⟩
      have hf'_F : F f' = f' := ContinuousMap.ext fun t ↦ (hf' t).symm
      exact huniq_iter f' (Function.IsFixedPt.iterate hf'_F m)
  refine ⟨fun N ↦ ⟨(hinterval_core N).choose, (hinterval_core N).choose_spec.1,
    (hinterval_core N).choose_spec.2.1⟩, fun {g0} hg0 ↦ ?_⟩
  have hlocal : ∀ N : ℕ, ∃ fN : C(Icc (0 : ℝ) ((N : ℝ) + 1), Z),
      (∀ t : Icc (0 : ℝ) ((N : ℝ) + 1),
        fN t = g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend (by positivity) fN)) ∧
      ∀ f' : C(Icc (0 : ℝ) ((N : ℝ) + 1), Z),
        (∀ t : Icc (0 : ℝ) ((N : ℝ) + 1),
          f' t = g0 (t : ℝ) + Ψ (t : ℝ) (Set.IccExtend (by positivity) f')) → f' = fN :=
    fun N ↦ (hinterval_core N).choose_spec.2.2 hg0
  choose f_loc hf_eq hf_uniq using hlocal
  have hcompat : ∀ {N1 N2 : ℕ}, N1 ≤ N2 → ∀ {t : ℝ} (ht1 : t ∈ Icc (0 : ℝ) ((N1 : ℝ) + 1))
      (ht2 : t ∈ Icc (0 : ℝ) ((N2 : ℝ) + 1)), f_loc N2 ⟨t, ht2⟩ = f_loc N1 ⟨t, ht1⟩ := by
    intro N1 N2 hle
    have hT_le : (N1 : ℝ) + 1 ≤ (N2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    let incl : C(Icc (0 : ℝ) ((N1 : ℝ) + 1), Icc (0 : ℝ) ((N2 : ℝ) + 1)) :=
      ⟨fun s ↦ ⟨(s : ℝ), s.2.1, s.2.2.trans hT_le⟩,
        Continuous.subtype_mk continuous_subtype_val _⟩
    let rest : C(Icc (0 : ℝ) ((N1 : ℝ) + 1), Z) := (f_loc N2).comp incl
    have hrest_eq : rest = f_loc N1 := by
      refine hf_uniq N1 rest fun s ↦ ?_
      have hs2 : (s : ℝ) ∈ Icc (0 : ℝ) ((N2 : ℝ) + 1) := ⟨s.2.1, s.2.2.trans hT_le⟩
      have h2 := hf_eq N2 ⟨(s : ℝ), hs2⟩
      refine h2.trans ?_
      congr 1
      refine hΨ_congr s.2.1 (f_loc N2).continuous.Icc_extend'.continuousOn
        rest.continuous.Icc_extend'.continuousOn fun r hr ↦ ?_
      have hr1 : r ∈ Icc (0 : ℝ) ((N1 : ℝ) + 1) := ⟨hr.1, hr.2.trans s.2.2⟩
      have hr2 : r ∈ Icc (0 : ℝ) ((N2 : ℝ) + 1) := ⟨hr.1, hr1.2.trans hT_le⟩
      rw [Set.IccExtend_of_mem (by positivity) (f_loc N2) hr2,
        Set.IccExtend_of_mem (by positivity) rest hr1]
      rfl
    intro t ht1 ht2
    exact congrArg (fun h : C(Icc (0 : ℝ) ((N1 : ℝ) + 1), Z) ↦ h ⟨t, ht1⟩) hrest_eq
  let z : ℝ → Z := fun t ↦
    if ht : 0 ≤ t then f_loc ⌊t⌋₊ ⟨t, ht, (Nat.lt_floor_add_one t).le⟩ else g0 0
  have hz_on_N : ∀ (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1)),
      z t = f_loc N ⟨t, ht⟩ := by
    intro N t ht
    have hz_def : z t = f_loc ⌊t⌋₊ ⟨t, ht.1, (Nat.lt_floor_add_one t).le⟩ := by
      dsimp only [z]
      split_ifs with h
      · rfl
      · exact absurd ht.1 h
    rw [hz_def]
    by_cases hle : ⌊t⌋₊ ≤ N
    · exact (hcompat hle ⟨ht.1, (Nat.lt_floor_add_one t).le⟩ ht).symm
    · exact hcompat (Nat.le_of_lt (not_le.mp hle)) ht ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
  have hz_nonpos : ∀ t : ℝ, t ≤ 0 → z t = g0 0 := by
    intro t ht
    rcases ht.eq_or_lt with rfl | hneg
    · have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (((0 : ℕ) : ℝ) + 1) := ⟨le_rfl, by norm_num⟩
      rw [hz_on_N 0 h0_mem, hf_eq 0 ⟨0, h0_mem⟩, hΨ_zero, add_zero]
    · dsimp only [z]
      split_ifs with h
      · linarith
      · rfl
  have hz_cont : ContinuousOn z (Ici 0) := by
    intro t0 ht0
    let N : ℕ := ⌊t0⌋₊ + 1
    have ht0_lt : t0 < (N : ℝ) + 1 := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one t0]
    have hcont_fN : ContinuousWithinAt (fun t : ℝ ↦
        Set.IccExtend (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (f_loc N) t) (Ici 0) t0 :=
      (f_loc N).continuous.Icc_extend'.continuousWithinAt
    refine hcont_fN.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds ht0_lt)] with t ht_nn ht_lt
      have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht_nn, ht_lt.le⟩
      rw [hz_on_N N ht_mem, Set.IccExtend_of_mem (by positivity) (f_loc N) ht_mem]
    · have ht0_mem : t0 ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht0, ht0_lt.le⟩
      rw [hz_on_N N ht0_mem, Set.IccExtend_of_mem (by positivity) (f_loc N) ht0_mem]
  have hz_eq : ∀ t : ℝ, 0 ≤ t → z t = g0 t + Ψ t z := by
    intro t ht
    let N : ℕ := ⌊t⌋₊
    have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    rw [hz_on_N N ht_mem, hf_eq N ⟨t, ht_mem⟩]
    congr 1
    refine hΨ_congr ht (f_loc N).continuous.Icc_extend'.continuousOn hz_cont fun r hr ↦ ?_
    have hr_mem : r ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨hr.1, hr.2.trans ht_mem.2⟩
    rw [Set.IccExtend_of_mem (by positivity) (f_loc N) hr_mem, hz_on_N N hr_mem]
  refine ⟨z, hz_cont, hz_nonpos, hz_eq, fun z' hz'_cont hz'_eq t ht ↦ ?_⟩
  let N : ℕ := ⌊t⌋₊
  have ht_mem : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
  let f' : C(Icc (0 : ℝ) ((N : ℝ) + 1), Z) :=
    ⟨(Icc (0 : ℝ) ((N : ℝ) + 1)).domRestrict z', (hz'_cont.mono Icc_subset_Ici_self).domRestrict⟩
  have hf'_eq : f' = f_loc N := by
    refine hf_uniq N f' fun s ↦ ?_
    refine (hz'_eq (s : ℝ) s.2.1).trans ?_
    congr 1
    refine hΨ_congr s.2.1 hz'_cont f'.continuous.Icc_extend'.continuousOn fun r hr ↦ ?_
    have hr_mem : r ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨hr.1, hr.2.trans s.2.2⟩
    exact (Set.IccExtend_of_mem (by positivity) f' hr_mem).symm
  calc z' t = f' ⟨t, ht_mem⟩ := rfl
    _ = f_loc N ⟨t, ht_mem⟩ := congrArg (fun h ↦ h ⟨t, ht_mem⟩) hf'_eq
    _ = z t := (hz_on_N N ht_mem).symm

end VolterraSolver

/-! ### 2. Canonical Closed-Loop System (`[Pau16a, Thm. 3]`) -/

section CanonicalClosedLoop

variable {X U U_d Y Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup U_d] [InnerProductSpace ℂ U_d] [CompleteSpace U_d]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- Canonical closed-loop Volterra feedback operator
$\Psi\ t\ z = \int_{Ioc\ 0\ t} \mathcal{T}_1(t - s) \mathcal{G}_2 (C_\Lambda \Phi_s(K z) + D K
z(s))\,ds$ (`[Pau16a, Thm. 3]`). -/
theorem exists_closedLoop_controller_map
    (plant : PlantWithDisturbance X U U_d Y) (ctrl : AbstractController Z U Y) :
    ∃ Ψ : ℝ → (ℝ → Z) → Z,
      (∀ z : ℝ → Z, Ψ 0 z = 0) ∧
      (∀ {t : ℝ} {z1 z2 : ℝ → Z}, 0 ≤ t →
        ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
        EqOn z1 z2 (Icc 0 t) → Ψ t z1 = Ψ t z2) ∧
      (∀ {t : ℝ} {z1 z2 : ℝ → Z}, 0 ≤ t →
        ContinuousOn z1 (Ici 0) → ContinuousOn z2 (Ici 0) →
        Ψ t (fun s ↦ z1 s - z2 s) = Ψ t z1 - Ψ t z2) ∧
      (∀ {z : ℝ → Z}, ContinuousOn z (Ici 0) → ContinuousOn (fun t ↦ Ψ t z) (Ici 0)) ∧
      (∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ {t : ℝ} {z : ℝ → Z},
        0 ≤ t → t ≤ (N : ℝ) → ContinuousOn z (Ici 0) →
        ‖Ψ t z‖ ^ 2 ≤ C_N ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2) ∧
      (∀ {z : ℝ → Z} {yu : ℝ → Y}, ContinuousOn z (Ici 0) → MemL2Loc yu →
        (∀ᵐ s ∂(volume.restrict (Ioi 0)),
          ∃ hx : plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z r)) ∈
            plant.obsLambda.domain,
          yu s = plant.obsLambda ⟨plant.controlChannel.inputMap s
            (fun r ↦ ctrl.outputOp (z r)), hx⟩ +
            plant.controlChannel.feedthrough (ctrl.outputOp (z s))) →
        ∀ {t : ℝ}, 0 ≤ t →
          Ψ t z = duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (yu s)) t) := by
  obtain ⟨_, _, hio⟩ := plant.controlChannel.traj_obs_l2
  have hex_yu : ∀ z : ℝ → Z, ∃ yu : ℝ → Y,
      MemL2Loc (fun s ↦ ctrl.outputOp (z s)) →
        MemL2Loc yu ∧
          ∀ᵐ s ∂(volume.restrict (Ioi 0)),
            ∃ hx : plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z r)) ∈
              plant.obsLambda.domain,
            yu s = plant.obsLambda ⟨plant.controlChannel.inputMap s
              (fun r ↦ ctrl.outputOp (z r)), hx⟩ +
              plant.controlChannel.feedthrough (ctrl.outputOp (z s)) := by
    intro z
    by_cases hz : MemL2Loc (fun s ↦ ctrl.outputOp (z s))
    · obtain ⟨yu, hyu_l2, hyu_ae, _⟩ := hio hz
      exact ⟨yu, fun _ ↦ ⟨hyu_l2, hyu_ae⟩⟩
    · exact ⟨0, fun hc ↦ absurd hc hz⟩
  choose yu_of hyu_spec using hex_yu
  let Ψ : ℝ → (ℝ → Z) → Z := fun t z ↦
    duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (yu_of z s)) t
  have hΨ_spec : ∀ {z : ℝ → Z} {yu : ℝ → Y}, ContinuousOn z (Ici 0) → MemL2Loc yu →
      (∀ᵐ s ∂(volume.restrict (Ioi 0)),
        ∃ hx : plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z r)) ∈
          plant.obsLambda.domain,
        yu s = plant.obsLambda ⟨plant.controlChannel.inputMap s
          (fun r ↦ ctrl.outputOp (z r)), hx⟩ +
          plant.controlChannel.feedthrough (ctrl.outputOp (z s))) →
      ∀ {t : ℝ}, 0 ≤ t →
        Ψ t z = duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (yu s)) t := by
    intro z yu hz _ hyu_ae t _
    have hKz : MemL2Loc (fun s ↦ ctrl.outputOp (z s)) :=
      (MemL2Loc.of_continuousOn hz).comp_clm ctrl.outputOp
    obtain ⟨_, hyu_of_ae⟩ := hyu_spec z hKz
    refine duhamelIntegral_congr ctrl.semigroup ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyu_of_ae,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyu_ae] with s ⟨hx1, h1⟩ ⟨hx2, h2⟩
    have hsub : (⟨plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z r)), hx1⟩ :
        plant.obsLambda.domain) = ⟨_, hx2⟩ := Subtype.ext rfl
    rw [h1, h2, hsub]
  refine ⟨Ψ, fun _ ↦ duhamelIntegral_zero_time ctrl.semigroup _, ?_, ?_, ?_, ?_, hΨ_spec⟩
  · intro t z1 z2 _ hz1 hz2 heq_Icc
    have hKz1 : MemL2Loc (fun s ↦ ctrl.outputOp (z1 s)) :=
      (MemL2Loc.of_continuousOn hz1).comp_clm ctrl.outputOp
    have hKz2 : MemL2Loc (fun s ↦ ctrl.outputOp (z2 s)) :=
      (MemL2Loc.of_continuousOn hz2).comp_clm ctrl.outputOp
    obtain ⟨_, hae1⟩ := hyu_spec z1 hKz1
    obtain ⟨_, hae2⟩ := hyu_spec z2 hKz2
    refine duhamelIntegral_congr ctrl.semigroup ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae1,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae2,
      ae_restrict_mem measurableSet_Ioc] with s ⟨hx1, h1⟩ ⟨hx2, h2⟩ hsI
    have hinp : plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z1 r)) =
        plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z2 r)) := by
      refine plant.controlChannel.inputMap_congr hsI.1.le ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [heq_Icc ⟨hr.1.le, hr.2.trans hsI.2⟩]
    have hsub : (⟨plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z1 r)), hx1⟩ :
        plant.obsLambda.domain) = ⟨_, hx2⟩ := Subtype.ext hinp
    rw [h1, h2, hsub, heq_Icc ⟨hsI.1.le, hsI.2⟩]
  · intro t z1 z2 _ hz1 hz2
    have hKz1 : MemL2Loc (fun s ↦ ctrl.outputOp (z1 s)) :=
      (MemL2Loc.of_continuousOn hz1).comp_clm ctrl.outputOp
    have hKz2 : MemL2Loc (fun s ↦ ctrl.outputOp (z2 s)) :=
      (MemL2Loc.of_continuousOn hz2).comp_clm ctrl.outputOp
    have hKz12 : MemL2Loc (fun s ↦ ctrl.outputOp (z1 s - z2 s)) :=
      (MemL2Loc.of_continuousOn (hz1.sub hz2)).comp_clm ctrl.outputOp
    obtain ⟨hyu1_l2, hae1⟩ := hyu_spec z1 hKz1
    obtain ⟨hyu2_l2, hae2⟩ := hyu_spec z2 hKz2
    obtain ⟨_, hae12⟩ := hyu_spec (fun s ↦ z1 s - z2 s) hKz12
    have hcongr : Ψ t (fun s ↦ z1 s - z2 s) =
        duhamelIntegral ctrl.semigroup
          (fun s ↦ ctrl.inputOp (yu_of z1 s) - ctrl.inputOp (yu_of z2 s)) t := by
      refine duhamelIntegral_congr ctrl.semigroup ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae1,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae2,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae12]
        with s ⟨hx1, h1⟩ ⟨hx2, h2⟩ ⟨hx12, h12⟩
      have hinp : plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z1 r - z2 r)) =
          plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z1 r)) -
            plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z2 r)) := by
        have heq_u : (fun r ↦ ctrl.outputOp (z1 r - z2 r)) =
            fun r ↦ ctrl.outputOp (z1 r) - ctrl.outputOp (z2 r) :=
          funext fun r ↦ map_sub _ _ _
        rw [heq_u]
        exact plant.controlChannel.inputMap_sub s hKz1 hKz2
      have hsub : (⟨plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (z1 r - z2 r)), hx12⟩ :
          plant.obsLambda.domain) = ⟨_, hx1⟩ - ⟨_, hx2⟩ := Subtype.ext hinp
      rw [h12, h1, h2, hsub, plant.obsLambda.map_sub,
        ctrl.outputOp.map_sub, plant.controlChannel.feedthrough.map_sub, ← ctrl.inputOp.map_sub]
      congr 1
      abel
    rw [hcongr]
    exact duhamelIntegral_sub ctrl.semigroup ctrl.isComplexLinear t
      (hyu1_l2.comp_clm ctrl.inputOp) (hyu2_l2.comp_clm ctrl.inputOp)
  · intro z hz
    have hKz : MemL2Loc (fun s ↦ ctrl.outputOp (z s)) :=
      (MemL2Loc.of_continuousOn hz).comp_clm ctrl.outputOp
    obtain ⟨hyu_l2, _⟩ := hyu_spec z hKz
    exact duhamelIntegral_continuousOn ctrl.semigroup (hyu_l2.comp_clm ctrl.inputOp)
  · intro N
    obtain ⟨C_du, _, hdu_b⟩ := duhamelIntegral_bound_of_le ctrl.semigroup (Nat.cast_nonneg N)
    obtain ⟨C_ioN, _, hio_b⟩ :=
      plant.controlChannel.traj_obs_l2_causal_nat plant.unforced_obs_l2 N
    refine ⟨C_du * ‖ctrl.inputOp‖ * C_ioN * ‖ctrl.outputOp‖, by positivity,
      fun {t z} ht htN hz ↦ ?_⟩
    have hKz : MemL2Loc (fun s ↦ ctrl.outputOp (z s)) :=
      (MemL2Loc.of_continuousOn hz).comp_clm ctrl.outputOp
    obtain ⟨hyu_l2, hae⟩ := hyu_spec z hKz
    have hb1 := hdu_b ht htN (hyu_l2.comp_clm ctrl.inputOp)
    have hb2 : (∫ s in Ioc 0 t, ‖ctrl.inputOp (yu_of z s)‖ ^ 2) ≤
        ‖ctrl.inputOp‖ ^ 2 * ∫ s in Ioc 0 t, ‖yu_of z s‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae ((hyu_l2.comp_clm ctrl.inputOp).integrableOn_norm_sq ht)
        ((hyu_l2.integrableOn_norm_sq ht).const_mul (‖ctrl.inputOp‖ ^ 2)) ?_
      filter_upwards with s
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (ctrl.inputOp.le_opNorm (yu_of z s)) 2
    have hb3 := hio_b ht htN hKz hyu_l2 hae
    have hb4 : (∫ s in Ioc 0 t, ‖ctrl.outputOp (z s)‖ ^ 2) ≤
        ‖ctrl.outputOp‖ ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hKz.integrableOn_norm_sq ht)
        (((MemL2Loc.of_continuousOn hz).integrableOn_norm_sq ht).const_mul (‖ctrl.outputOp‖ ^ 2)) ?_
      filter_upwards with s
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (ctrl.outputOp.le_opNorm (z s)) 2
    calc ‖Ψ t z‖ ^ 2
        ≤ C_du ^ 2 * ∫ s in Ioc 0 t, ‖ctrl.inputOp (yu_of z s)‖ ^ 2 := hb1
      _ ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 * ∫ s in Ioc 0 t, ‖yu_of z s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (sq_nonneg C_du)
      _ ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 *
            (C_ioN ^ 2 * ∫ s in Ioc 0 t, ‖ctrl.outputOp (z s)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hb3 (sq_nonneg ‖ctrl.inputOp‖)) (sq_nonneg C_du)
      _ ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 *
            (C_ioN ^ 2 * (‖ctrl.outputOp‖ ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb4 (sq_nonneg C_ioN))
              (sq_nonneg ‖ctrl.inputOp‖)) (sq_nonneg C_du)
      _ = (C_du * ‖ctrl.inputOp‖ * C_ioN * ‖ctrl.outputOp‖) ^ 2 * ∫ s in Ioc 0 t, ‖z s‖ ^ 2 := by
          ring

/-- Global existence, uniqueness, and unforced $C_0$-semigroup construction for the closed-loop
system formed by any `PlantWithDisturbance` and any `AbstractController` (`[Pau16a, Thm. 3]`,
`\eqref{eq:CLsys}`). -/
def canonicalClosedLoop (plant : PlantWithDisturbance X U U_d Y)
    (ctrl : AbstractController Z U Y) :
    ClosedLoopRegulationSystem plant ctrl := by
  have hmap := exists_closedLoop_controller_map plant ctrl
  let Ψ := hmap.choose
  have ⟨hΨ_zero, hΨ_congr, hΨ_sub, hΨ_cont, hΨ_bound, hΨ_spec⟩ := hmap.choose_spec
  have ⟨hapriori, hsolve⟩ :=
    exists_volterraFixedPoint Ψ hΨ_zero hΨ_congr hΨ_sub hΨ_cont hΨ_bound
  have hcl_unique : ∀ {x0 : X} {z0 : Z} {w_dist : ℝ → U_d} {y_ref : ℝ → Y}
      {x1 x2 : ℝ → X} {z1 z2 : ℝ → Z} {y1 y2 : ℝ → Y},
      plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z1 t)) w_dist x1 y1 →
      ctrl.IsControllerTrajectory z0 (fun t ↦ y1 t - y_ref t) z1 →
      plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z2 t)) w_dist x2 y2 →
      ctrl.IsControllerTrajectory z0 (fun t ↦ y2 t - y_ref t) z2 →
      EqOn x1 x2 (Ici 0) ∧ EqOn z1 z2 (Ici 0) ∧ (y1 =ᵐ[volume.restrict (Ioi 0)] y2) := by
    intro x0 z0 w_dist y_ref x1 x2 z1 z2 y1 y2 hp1 hc1 hp2 hc2
    have hy_ref : MemL2Loc y_ref := by
      have h : (fun t ↦ y1 t - (y1 t - y_ref t)) = y_ref := funext fun t ↦ sub_sub_cancel _ _
      exact h ▸ hp1.2.2.2.2.2.1.sub hc1.1
    obtain ⟨_, _, hunf⟩ := plant.unforced_obs_l2
    obtain ⟨y0, hy0_l2, hy0_ae, _⟩ := hunf x0
    obtain ⟨_, _, hdist_io⟩ := plant.distChannel.traj_obs_l2
    obtain ⟨yd, hyd_l2, hyd_ae, _⟩ := hdist_io hp1.2.1
    let g0 : ℝ → Z := fun t ↦
      ctrl.semigroup.realOperator t z0 +
        duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (y0 s + yd s - y_ref s)) t
    have hg0_cont : ContinuousOn g0 (Ici 0) :=
      (ctrl.semigroup.realOperator_continuousOn_Ici z0).add
        (duhamelIntegral_continuousOn ctrl.semigroup
          (((hy0_l2.add hyd_l2).sub hy_ref).comp_clm ctrl.inputOp))
    have hz_volterra : ∀ {xi : ℝ → X} {zi : ℝ → Z} {yi : ℝ → Y},
        plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (zi t)) w_dist xi yi →
        ctrl.IsControllerTrajectory z0 (fun t ↦ yi t - y_ref t) zi →
        ∀ t : ℝ, 0 ≤ t → zi t = g0 t + Ψ t zi := by
      intro xi zi yi hpi hci t ht
      have hzi_mild := ctrl.eq_mildState_of_isControllerTrajectory hci ht
      obtain ⟨_, _, hctrl_io⟩ := plant.controlChannel.traj_obs_l2
      obtain ⟨yu, hyu_l2, hyu_ae, _⟩ := hctrl_io hpi.1
      have hyi_ae : yi =ᵐ[volume.restrict (Ioi 0)] fun s ↦ y0 s + yu s + yd s := by
        have hcan_x := plant.isPlantTrajectory_eq_plantState hpi
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hpi.2.2.2.2.2.2, hy0_ae, hyu_ae,
          hyd_ae] with s hs ⟨hxi, hyis⟩ ⟨hx0, hy0s⟩ ⟨hxu, hyus⟩ ⟨hxd, hyds⟩
        rw [plant.controlChannel_feedthrough_eq] at hyus
        rw [plant.distChannel_feedthrough_eq] at hyds
        have hxs := hcan_x hs.le
        have hsub : (⟨xi s, hxi⟩ : plant.obsLambda.domain) =
            ⟨plant.semigroup.realOperator s x0, hx0⟩ +
              ⟨plant.controlChannel.inputMap s (fun r ↦ ctrl.outputOp (zi r)), hxu⟩ +
              ⟨plant.distChannel.inputMap s w_dist, hxd⟩ := Subtype.ext hxs
        rw [hyis, hy0s, hyus, hyds, hsub, plant.obsLambda.map_add, plant.obsLambda.map_add]
        abel
      have hdu_eq : duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (yi s - y_ref s)) t =
          duhamelIntegral ctrl.semigroup
            (fun s ↦ ctrl.inputOp (y0 s + yd s - y_ref s) + ctrl.inputOp (yu s)) t := by
        refine duhamelIntegral_congr ctrl.semigroup ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyi_ae] with s hs
        rw [hs, ← map_add]
        congr 1
        abel
      rw [hzi_mild, ctrl.mildState_eq_duhamel, hdu_eq,
        duhamelIntegral_add ctrl.semigroup t
          (((hy0_l2.add hyd_l2).sub hy_ref).comp_clm ctrl.inputOp)
          (hyu_l2.comp_clm ctrl.inputOp),
        ← hΨ_spec hci.2.1 hyu_l2 hyu_ae ht]
      dsimp [g0]
      abel
    obtain ⟨z_star, _, _, _, hz_uniq⟩ := hsolve hg0_cont
    have hz1_eq := hz_uniq z1 hc1.2.1 (hz_volterra hp1 hc1)
    have hz2_eq := hz_uniq z2 hc2.2.1 (hz_volterra hp2 hc2)
    have hz12 : EqOn z1 z2 (Ici 0) := fun t ht ↦ (hz1_eq ht).trans (hz2_eq ht).symm
    have hu12 : EqOn (fun t ↦ ctrl.outputOp (z1 t)) (fun t ↦ ctrl.outputOp (z2 t)) (Ici 0) :=
      fun t ht ↦ congrArg ctrl.outputOp (hz12 ht)
    have hx12 : EqOn x1 x2 (Ici 0) := by
      intro t ht
      rw [plant.isPlantTrajectory_eq_plantState hp1 ht,
        plant.isPlantTrajectory_eq_plantState hp2 ht]
      dsimp only [PlantWithDisturbance.plantState_def]
      congr 2
      refine plant.controlChannel.inputMap_congr ht ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hu12 hs.1.le
    exact ⟨hx12, hz12, plant.isPlantTrajectory_output_ae_eq hp1 hp2 hu12⟩
  have hcl_exist : ∀ (x0 : X) (z0 : Z) {w_dist : ℝ → U_d} {y_ref : ℝ → Y},
      MemL2Loc w_dist → MemL2Loc y_ref →
      ∃ (x : ℝ → X) (z : ℝ → Z) (y : ℝ → Y),
        plant.IsPlantTrajectory x0 (fun t ↦ ctrl.outputOp (z t)) w_dist x y ∧
          ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z ∧
          MemL2Loc (fun t ↦ y t - y_ref t) := by
    intro x0 z0 w_dist y_ref hw hy_ref
    obtain ⟨_, _, hunf⟩ := plant.unforced_obs_l2
    obtain ⟨y0, hy0_l2, hy0_ae, _⟩ := hunf x0
    obtain ⟨_, _, hdist_io⟩ := plant.distChannel.traj_obs_l2
    obtain ⟨yd, hyd_l2, hyd_ae, _⟩ := hdist_io hw
    let g0 : ℝ → Z := fun t ↦
      ctrl.semigroup.realOperator t z0 +
        duhamelIntegral ctrl.semigroup (fun s ↦ ctrl.inputOp (y0 s + yd s - y_ref s)) t
    have hg0_cont : ContinuousOn g0 (Ici 0) :=
      (ctrl.semigroup.realOperator_continuousOn_Ici z0).add
        (duhamelIntegral_continuousOn ctrl.semigroup
          (((hy0_l2.add hyd_l2).sub hy_ref).comp_clm ctrl.inputOp))
    obtain ⟨z, hz_cont, _, hz_eq, _⟩ := hsolve hg0_cont
    have hKz : MemL2Loc (fun t ↦ ctrl.outputOp (z t)) :=
      (MemL2Loc.of_continuousOn hz_cont).comp_clm ctrl.outputOp
    obtain ⟨y, hp_traj⟩ := plant.exists_isPlantTrajectory x0 hKz hw
    obtain ⟨_, _, hctrl_io⟩ := plant.controlChannel.traj_obs_l2
    obtain ⟨yu, hyu_l2, hyu_ae, _⟩ := hctrl_io hKz
    have hy_ae : y =ᵐ[volume.restrict (Ioi 0)] fun s ↦ y0 s + yu s + yd s := by
      filter_upwards [hp_traj.2.2.2.2.2.2, hy0_ae, hyu_ae, hyd_ae] with s ⟨hxs, hys⟩
        ⟨hx0, hy0s⟩ ⟨hxu, hyus⟩ ⟨hxd, hyds⟩
      rw [plant.controlChannel_feedthrough_eq] at hyus
      rw [plant.distChannel_feedthrough_eq] at hyds
      have hsub : (⟨plant.plantState x0 (fun t ↦ ctrl.outputOp (z t)) w_dist s, hxs⟩ :
          plant.obsLambda.domain) =
          ⟨plant.semigroup.realOperator s x0, hx0⟩ +
            ⟨plant.controlChannel.inputMap s (fun t ↦ ctrl.outputOp (z t)), hxu⟩ +
            ⟨plant.distChannel.inputMap s w_dist, hxd⟩ := Subtype.ext rfl
      rw [hys, hy0s, hyus, hyds, hsub, plant.obsLambda.map_add, plant.obsLambda.map_add]
      abel
    have hz_eq_mild : EqOn z (ctrl.mildState z0 (fun t ↦ y t - y_ref t)) (Ici 0) := by
      intro t ht
      rw [hz_eq t ht, ctrl.mildState_eq_duhamel]
      dsimp only [Ψ, g0]
      rw [hΨ_spec hz_cont hyu_l2 hyu_ae ht, add_assoc]
      congr 1
      rw [← duhamelIntegral_add ctrl.semigroup t
        (((hy0_l2.add hyd_l2).sub hy_ref).comp_clm ctrl.inputOp)
        (hyu_l2.comp_clm ctrl.inputOp)]
      refine duhamelIntegral_congr ctrl.semigroup ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy_ae] with s hs
      rw [hs, ← map_add]
      congr 1
      abel
    have he_l2 : MemL2Loc (fun t ↦ y t - y_ref t) := hp_traj.2.2.2.2.2.1.sub hy_ref
    have hc_mild := ctrl.isControllerTrajectory_mildState z0 he_l2
    have hc_traj : ctrl.IsControllerTrajectory z0 (fun t ↦ y t - y_ref t) z := by
      refine ⟨he_l2, hz_cont, ?_, fun t psi ht ↦ ?_⟩
      · rw [hz_eq_mild self_mem_Ici, hc_mild.2.2.1]
      · rw [hz_eq_mild ht]
        refine (hc_mild.2.2.2 t psi ht).trans ?_
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [hz_eq_mild hs.1.le]
    exact ⟨plant.plantState x0 (fun t ↦ ctrl.outputOp (z t)) w_dist, z, y,
      hp_traj, hc_traj, he_l2⟩
  choose x_unf z_unf y_unf hp_unf hc_unf _ using
    fun (p : X × Z) ↦ hcl_exist p.1 p.2 (w_dist := 0) (y_ref := 0) MemL2Loc.zero MemL2Loc.zero
  have hunf_add : ∀ (p q : X × Z) {t : ℝ}, 0 ≤ t →
      (x_unf (p + q) t, z_unf (p + q) t) =
        (x_unf p t + x_unf q t, z_unf p t + z_unf q t) := by
    intro p q t ht
    have hp_sum : plant.IsPlantTrajectory (p.1 + q.1)
        (fun s ↦ ctrl.outputOp (z_unf p s + z_unf q s)) 0
        (fun s ↦ x_unf p s + x_unf q s) (fun s ↦ y_unf p s + y_unf q s) := by
      have h1 := hp_unf p
      have h2 := hp_unf q
      refine ⟨(h1.1.add h2.1).congr_ae (Eventually.of_forall fun _ ↦ (map_add _ _ _).symm),
        MemL2Loc.zero, h1.2.2.1.add h2.2.2.1, by simp [h1.2.2.2.1, h2.2.2.2.1],
        fun s phi hs ↦ ?_, h1.2.2.2.2.2.1.add h2.2.2.2.2.2.1, ?_⟩
      · have hw1 := h1.2.2.2.2.1 s phi hs
        have hw2 := h2.2.2.2.2.1 s phi hs
        let g_adj : X := plant.generator.adjoint phi
        have hintx1 : IntegrableOn (x_unf p) (Ioc 0 s) volume :=
          ((h1.2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        have hintx2 : IntegrableOn (x_unf q) (Ioc 0 s) volume :=
          ((h2.2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
        have hintu1 := integrable_inner_left (h1.1.integrableOn hs) (plant.controlAdj phi)
        have hintu2 := integrable_inner_left (h2.1.integrableOn hs) (plant.controlAdj phi)
        simp only [Pi.zero_apply, inner_zero_left, add_zero] at hw1 hw2 ⊢
        change ⟪x_unf p s - p.1, (phi : X)⟫_ℂ =
          ∫ r in Ioc 0 s, (⟪x_unf p r, g_adj⟫_ℂ +
            ⟪ctrl.outputOp (z_unf p r), plant.controlAdj phi⟫_ℂ) at hw1
        change ⟪x_unf q s - q.1, (phi : X)⟫_ℂ =
          ∫ r in Ioc 0 s, (⟪x_unf q r, g_adj⟫_ℂ +
            ⟪ctrl.outputOp (z_unf q r), plant.controlAdj phi⟫_ℂ) at hw2
        rw [integral_add (integrable_inner_left hintx1 g_adj) hintu1] at hw1
        rw [integral_add (integrable_inner_left hintx2 g_adj) hintu2] at hw2
        have hlhs : (x_unf p s + x_unf q s) - (p.1 + q.1) =
            (x_unf p s - p.1) + (x_unf q s - q.1) := by abel
        have hrhs : (∫ r in Ioc 0 s,
              (⟪x_unf p r + x_unf q r, g_adj⟫_ℂ +
                ⟪ctrl.outputOp (z_unf p r + z_unf q r), plant.controlAdj phi⟫_ℂ)) =
            (∫ r in Ioc 0 s, ⟪x_unf p r, g_adj⟫_ℂ) +
              (∫ r in Ioc 0 s, ⟪ctrl.outputOp (z_unf p r), plant.controlAdj phi⟫_ℂ) +
              ((∫ r in Ioc 0 s, ⟪x_unf q r, g_adj⟫_ℂ) +
                (∫ r in Ioc 0 s, ⟪ctrl.outputOp (z_unf q r), plant.controlAdj phi⟫_ℂ)) := by
          have hx1_i := integrable_inner_left hintx1 g_adj
          have hx2_i := integrable_inner_left hintx2 g_adj
          have h12 : IntegrableOn (fun r ↦ ⟪x_unf p r, g_adj⟫_ℂ +
              ⟪ctrl.outputOp (z_unf p r), plant.controlAdj phi⟫_ℂ) (Ioc 0 s) volume :=
            hx1_i.add hintu1
          have h123 : IntegrableOn (fun r ↦ (⟪x_unf p r, g_adj⟫_ℂ +
              ⟪ctrl.outputOp (z_unf p r), plant.controlAdj phi⟫_ℂ) + ⟪x_unf q r, g_adj⟫_ℂ)
              (Ioc 0 s) volume := h12.add hx2_i
          have heq : (∫ r in Ioc 0 s,
                (⟪x_unf p r + x_unf q r, g_adj⟫_ℂ +
                  ⟪ctrl.outputOp (z_unf p r + z_unf q r), plant.controlAdj phi⟫_ℂ)) =
              ∫ r in Ioc 0 s,
                (((⟪x_unf p r, g_adj⟫_ℂ +
                  ⟪ctrl.outputOp (z_unf p r), plant.controlAdj phi⟫_ℂ) +
                  ⟪x_unf q r, g_adj⟫_ℂ) +
                  ⟪ctrl.outputOp (z_unf q r), plant.controlAdj phi⟫_ℂ) :=
            setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
              rw [map_add, inner_add_left, inner_add_left]; ring
          rw [heq, integral_add h123 hintu2, integral_add h12 hx2_i, integral_add hx1_i hintu1]
          ring
        rw [hlhs, inner_add_left, hrhs, hw1, hw2]
      · filter_upwards [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2] with s ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
        have hdom := plant.obsLambda.domain.add_mem hx1 hx2
        refine ⟨hdom, ?_⟩
        have hsub : (⟨x_unf p s + x_unf q s, hdom⟩ : plant.obsLambda.domain) =
            ⟨x_unf p s, hx1⟩ + ⟨x_unf q s, hx2⟩ := Subtype.ext rfl
        simp only [Pi.zero_apply, map_zero, add_zero] at hy1 hy2 ⊢
        rw [hy1, hy2, hsub, plant.obsLambda.map_add, map_add, map_add]
        abel
    have hc_sum : ctrl.IsControllerTrajectory (p.2 + q.2)
        (fun s ↦ (y_unf p s + y_unf q s) - (0 : ℝ → Y) s)
        (fun s ↦ z_unf p s + z_unf q s) := by
      have h1 := hc_unf p
      have h2 := hc_unf q
      refine ⟨(h1.1.add h2.1).congr_ae (Eventually.of_forall fun _ ↦ by simp),
        h1.2.1.add h2.2.1, by simp [h1.2.2.1, h2.2.2.1], fun s psi hs ↦ ?_⟩
      have hw1 := h1.2.2.2 s psi hs
      have hw2 := h2.2.2.2 s psi hs
      let g_adj : Z := ctrl.generator.adjoint psi
      have hintz1 : IntegrableOn (z_unf p) (Ioc 0 s) volume :=
        ((h1.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hintz2 : IntegrableOn (z_unf q) (Ioc 0 s) volume :=
        ((h2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      have hinte1 := integrable_inner_left ((h1.1.comp_clm ctrl.inputOp).integrableOn hs) (psi : Z)
      have hinte2 := integrable_inner_left ((h2.1.comp_clm ctrl.inputOp).integrableOn hs) (psi : Z)
      change ⟪z_unf p s - p.2, (psi : Z)⟫_ℂ =
        ∫ r in Ioc 0 s, (⟪z_unf p r, g_adj⟫_ℂ +
          ⟪ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) at hw1
      change ⟪z_unf q s - q.2, (psi : Z)⟫_ℂ =
        ∫ r in Ioc 0 s, (⟪z_unf q r, g_adj⟫_ℂ +
          ⟪ctrl.inputOp (y_unf q r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) at hw2
      rw [integral_add (integrable_inner_left hintz1 g_adj) hinte1] at hw1
      rw [integral_add (integrable_inner_left hintz2 g_adj) hinte2] at hw2
      have hlhs : (z_unf p s + z_unf q s) - (p.2 + q.2) =
          (z_unf p s - p.2) + (z_unf q s - q.2) := by abel
      have hrhs : (∫ r in Ioc 0 s,
            (⟪z_unf p r + z_unf q r, g_adj⟫_ℂ +
              ⟪ctrl.inputOp ((y_unf p r + y_unf q r) - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ)) =
          (∫ r in Ioc 0 s, ⟪z_unf p r, g_adj⟫_ℂ) +
            (∫ r in Ioc 0 s, ⟪ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) +
            ((∫ r in Ioc 0 s, ⟪z_unf q r, g_adj⟫_ℂ) +
              (∫ r in Ioc 0 s, ⟪ctrl.inputOp (y_unf q r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ)) := by
        have hz1_i := integrable_inner_left hintz1 g_adj
        have hz2_i := integrable_inner_left hintz2 g_adj
        have h12 : IntegrableOn (fun r ↦ ⟪z_unf p r, g_adj⟫_ℂ +
            ⟪ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) (Ioc 0 s) volume :=
          hz1_i.add hinte1
        have h123 : IntegrableOn (fun r ↦ (⟪z_unf p r, g_adj⟫_ℂ +
            ⟪ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) + ⟪z_unf q r, g_adj⟫_ℂ)
            (Ioc 0 s) volume := h12.add hz2_i
        have heq : (∫ r in Ioc 0 s,
              (⟪z_unf p r + z_unf q r, g_adj⟫_ℂ +
                ⟪ctrl.inputOp ((y_unf p r + y_unf q r) - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ)) =
            ∫ r in Ioc 0 s,
              (((⟪z_unf p r, g_adj⟫_ℂ +
                ⟪ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) +
                ⟪z_unf q r, g_adj⟫_ℂ) +
                ⟪ctrl.inputOp (y_unf q r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) :=
          setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
            simp only [Pi.zero_apply, sub_zero, map_add, inner_add_left]; ring
        rw [heq, integral_add h123 hinte2, integral_add h12 hz2_i, integral_add hz1_i hinte1]
        ring
      rw [hlhs, inner_add_left, hrhs, hw1, hw2]
    obtain ⟨hx_eq, hz_eq, _⟩ := hcl_unique (hp_unf (p + q)) (hc_unf (p + q)) hp_sum hc_sum
    exact Prod.ext (hx_eq ht) (hz_eq ht)
  have hunf_smul : ∀ (c : ℂ) (p : X × Z) {t : ℝ}, 0 ≤ t →
      (x_unf (c • p) t, z_unf (c • p) t) =
        (c • x_unf p t, c • z_unf p t) := by
    intro c p t ht
    have h1 := hp_unf p
    have h2 := hc_unf p
    have hp_sm : plant.IsPlantTrajectory (c • p.1)
        (fun s ↦ ctrl.outputOp (c • z_unf p s)) 0
        (fun s ↦ c • x_unf p s) (fun s ↦ c • y_unf p s) := by
      refine ⟨(h1.1.const_smul c).congr_ae (Eventually.of_forall fun _ ↦ (map_smul _ _ _).symm),
        MemL2Loc.zero, h1.2.2.1.const_smul c, by simp [h1.2.2.2.1], fun s phi hs ↦ ?_,
        h1.2.2.2.2.2.1.const_smul c, ?_⟩
      · have hw1 := h1.2.2.2.2.1 s phi hs
        simp only [Pi.zero_apply, inner_zero_left, add_zero] at hw1 ⊢
        have hlhs : c • x_unf p s - c • p.1 = c • (x_unf p s - p.1) := (smul_sub _ _ _).symm
        have heq : (fun r ↦ ⟪c • x_unf p r, plant.generator.adjoint phi⟫_ℂ +
              ⟪ctrl.outputOp (c • z_unf p r), plant.controlAdj phi⟫_ℂ) =
            fun r ↦ starRingEnd ℂ c *
              (⟪x_unf p r, plant.generator.adjoint phi⟫_ℂ +
                ⟪ctrl.outputOp (z_unf p r), plant.controlAdj phi⟫_ℂ) :=
          funext fun r ↦ by rw [map_smul, inner_smul_left, inner_smul_left, mul_add]
        rw [hlhs, inner_smul_left, hw1, heq, integral_const_mul]
      · filter_upwards [h1.2.2.2.2.2.2] with s ⟨hx1, hy1⟩
        have hdom := plant.obsLambda.domain.smul_mem c hx1
        refine ⟨hdom, ?_⟩
        have hsub : (⟨c • x_unf p s, hdom⟩ : plant.obsLambda.domain) =
            c • ⟨x_unf p s, hx1⟩ := Subtype.ext rfl
        simp only [Pi.zero_apply, map_zero, add_zero] at hy1 ⊢
        rw [hy1, hsub, plant.obsLambda.map_smul, map_smul, map_smul, smul_add]
    have hc_sm : ctrl.IsControllerTrajectory (c • p.2)
        (fun s ↦ c • y_unf p s - (0 : ℝ → Y) s) (fun s ↦ c • z_unf p s) := by
      refine ⟨(h2.1.const_smul c).congr_ae (Eventually.of_forall fun _ ↦ by simp),
        h2.2.1.const_smul c, by simp [h2.2.2.1], fun s psi hs ↦ ?_⟩
      have hw2 := h2.2.2.2 s psi hs
      have hlhs : c • z_unf p s - c • p.2 = c • (z_unf p s - p.2) := (smul_sub _ _ _).symm
      have heq : (fun r ↦ ⟪c • z_unf p r, ctrl.generator.adjoint psi⟫_ℂ +
            ⟪ctrl.inputOp (c • y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) =
          fun r ↦ starRingEnd ℂ c *
            (⟪z_unf p r, ctrl.generator.adjoint psi⟫_ℂ +
              ⟪ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r), (psi : Z)⟫_ℂ) :=
        funext fun r ↦ by
          simp only [Pi.zero_apply, sub_zero, map_smul, inner_smul_left, mul_add]
      rw [hlhs, inner_smul_left, hw2, heq, integral_const_mul]
    obtain ⟨hx_eq, hz_eq, _⟩ := hcl_unique (hp_unf (c • p)) (hc_unf (c • p)) hp_sm hc_sm
    exact Prod.ext (hx_eq ht) (hz_eq ht)
  have hunf_semi : ∀ (s t : ℝ≥0) (p : X × Z),
      (x_unf p ((s + t : ℝ≥0) : ℝ), z_unf p ((s + t : ℝ≥0) : ℝ)) =
        (x_unf (x_unf p (t : ℝ), z_unf p (t : ℝ)) (s : ℝ),
          z_unf (x_unf p (t : ℝ), z_unf p (t : ℝ)) (s : ℝ)) := by
    intro s t p
    let pt : X × Z := (x_unf p (t : ℝ), z_unf p (t : ℝ))
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have hp_sh : plant.IsPlantTrajectory pt.1
        (fun r ↦ ctrl.outputOp (z_unf p (r + (t : ℝ)))) 0
        (fun r ↦ x_unf p (r + (t : ℝ))) (fun r ↦ y_unf p (r + (t : ℝ))) := by
      have h1 := hp_unf p
      refine ⟨h1.1.shift ht_nn, MemL2Loc.zero,
        h1.2.2.1.comp ((continuous_id.add continuous_const).continuousOn)
          (fun r (hr : 0 ≤ r) ↦ by change 0 ≤ r + (t : ℝ); linarith),
        by simp [pt], fun r phi hr ↦ ?_, h1.2.2.2.2.2.1.shift ht_nn, ?_⟩
      · have hw_rt := h1.2.2.2.2.1 (r + (t : ℝ)) phi (add_nonneg hr ht_nn)
        have hw_t := h1.2.2.2.2.1 (t : ℝ) phi ht_nn
        simp only [Pi.zero_apply, inner_zero_left, add_zero] at hw_rt hw_t ⊢
        let integrand : ℝ → ℂ := fun u ↦
          ⟪x_unf p u, plant.generator.adjoint phi⟫_ℂ +
            ⟪ctrl.outputOp (z_unf p u), plant.controlAdj phi⟫_ℂ
        have hint_all : IntegrableOn integrand (Ioc 0 (r + (t : ℝ))) volume :=
          (integrable_inner_left
            (((h1.2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
              Ioc_subset_Icc_self) _).add
            (integrable_inner_left (h1.1.integrableOn (add_nonneg hr ht_nn)) _)
        have hi1 : IntervalIntegrable integrand volume 0 (t : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn]
          exact hint_all.mono_set (Ioc_subset_Ioc_right (by linarith))
        have hi2 : IntervalIntegrable integrand volume (t : ℝ) (r + (t : ℝ)) := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          exact hint_all.mono_set (Ioc_subset_Ioc ht_nn le_rfl)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        rw [intervalIntegral.integral_of_le ht_nn,
          intervalIntegral.integral_of_le (add_nonneg hr ht_nn)] at hsplit
        have hsh := intervalIntegral.integral_comp_add_right integrand (t : ℝ) (a := 0) (b := r)
        rw [zero_add] at hsh
        rw [← hsh, intervalIntegral.integral_of_le hr] at hsplit
        have hlhs : x_unf p (r + (t : ℝ)) - pt.1 =
            (x_unf p (r + (t : ℝ)) - p.1) - (x_unf p (t : ℝ) - p.1) := by dsimp [pt]; abel
        rw [hlhs, inner_sub_left, hw_rt, hw_t]
        dsimp only [integrand] at hsplit
        linear_combination -hsplit
      · have hy_sh := ae_restrict_Ioi_shift ht_nn h1.2.2.2.2.2.2
        filter_upwards [hy_sh] with r ⟨hxr, hyr⟩
        exact ⟨hxr, by simpa using hyr⟩
    have hc_sh : ctrl.IsControllerTrajectory pt.2
        (fun r ↦ y_unf p (r + (t : ℝ)) - (0 : ℝ → Y) r)
        (fun r ↦ z_unf p (r + (t : ℝ))) := by
      have h2 := hc_unf p
      refine ⟨(h2.1.shift ht_nn).congr_ae (Eventually.of_forall fun _ ↦ by simp),
        h2.2.1.comp ((continuous_id.add continuous_const).continuousOn)
          (fun r (hr : 0 ≤ r) ↦ by change 0 ≤ r + (t : ℝ); linarith),
        by simp [pt], fun r psi hr ↦ ?_⟩
      have hw_rt := h2.2.2.2 (r + (t : ℝ)) psi (add_nonneg hr ht_nn)
      have hw_t := h2.2.2.2 (t : ℝ) psi ht_nn
      let integrand : ℝ → ℂ := fun u ↦
        ⟪z_unf p u, ctrl.generator.adjoint psi⟫_ℂ +
          ⟪ctrl.inputOp (y_unf p u - (0 : ℝ → Y) u), (psi : Z)⟫_ℂ
      have hint_all : IntegrableOn integrand (Ioc 0 (r + (t : ℝ))) volume :=
        (integrable_inner_left
          (((h2.2.1.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self) _).add
          (integrable_inner_left
            ((h2.1.comp_clm ctrl.inputOp).integrableOn (add_nonneg hr ht_nn)) _)
      have hi1 : IntervalIntegrable integrand volume 0 (t : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn]
        exact hint_all.mono_set (Ioc_subset_Ioc_right (by linarith))
      have hi2 : IntervalIntegrable integrand volume (t : ℝ) (r + (t : ℝ)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        exact hint_all.mono_set (Ioc_subset_Ioc ht_nn le_rfl)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [intervalIntegral.integral_of_le ht_nn,
        intervalIntegral.integral_of_le (add_nonneg hr ht_nn)] at hsplit
      have hsh := intervalIntegral.integral_comp_add_right integrand (t : ℝ) (a := 0) (b := r)
      rw [zero_add] at hsh
      rw [← hsh, intervalIntegral.integral_of_le hr] at hsplit
      have hlhs : z_unf p (r + (t : ℝ)) - pt.2 =
          (z_unf p (r + (t : ℝ)) - p.2) - (z_unf p (t : ℝ) - p.2) := by dsimp [pt]; abel
      rw [hlhs, inner_sub_left, hw_rt, hw_t]
      dsimp only [integrand] at hsplit
      have hcongr : (∫ u in Ioc 0 r,
            (⟪z_unf p (u + (t : ℝ)), ctrl.generator.adjoint psi⟫_ℂ +
              ⟪ctrl.inputOp (y_unf p (u + (t : ℝ)) - (0 : ℝ → Y) u), (psi : Z)⟫_ℂ)) =
          ∫ u in Ioc 0 r,
            (⟪z_unf p (u + (t : ℝ)), ctrl.generator.adjoint psi⟫_ℂ +
              ⟪ctrl.inputOp (y_unf p (u + (t : ℝ)) - (0 : ℝ → Y) (u + (t : ℝ))), (psi : Z)⟫_ℂ) :=
        rfl
      rw [hcongr]
      linear_combination -hsplit
    obtain ⟨hx_eq, hz_eq, _⟩ := hcl_unique hp_sh hc_sh (hp_unf pt) (hc_unf pt)
    have hcoe : ((s + t : ℝ≥0) : ℝ) = (s : ℝ) + (t : ℝ) := NNReal.coe_add s t
    rw [hcoe]
    exact Prod.ext (hx_eq s.coe_nonneg) (hz_eq s.coe_nonneg)
  have hunf_bound : ∀ t : ℝ≥0, ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ p : X × Z,
      ‖(x_unf p (t : ℝ), z_unf p (t : ℝ))‖ ≤ Ct * ‖p‖ := by
    intro t
    let N : ℕ := ⌊(t : ℝ)⌋₊ + 1
    let T : ℝ := (N : ℝ) + 1
    obtain ⟨K_N, hKN_nn, hapN⟩ := hapriori N
    obtain ⟨ωc, Mc, hbc⟩ := ctrl.semigroup.existsGrowthBound
    obtain ⟨ωp, Mp, hbp⟩ := plant.semigroup.existsGrowthBound
    obtain ⟨C_du, hCdu_nn, hdu_T⟩ :=
      duhamelIntegral_bound_of_le ctrl.semigroup (by positivity : (0 : ℝ) ≤ T)
    obtain ⟨C_obsN, hCobs_nn, hunf_N⟩ :=
      unforced_obs_l2_nat_of_unit plant.semigroup plant.obsLambda plant.unforced_obs_l2 (N + 1)
    obtain ⟨B_inN, hBin_nn, hin_N⟩ := plant.controlChannel.inputMap_bound_nat (N + 1)
    have hMc_nn : 0 ≤ Mc := zero_le_one.trans hbc.one_le
    have hMp_nn : 0 ≤ Mp := zero_le_one.trans hbp.one_le
    let Bc : ℝ := Mc * Real.exp (max ωc 0 * T)
    let Bp : ℝ := Mp * Real.exp (max ωp 0 * T)
    let Mg : ℝ := Bc + C_du * ‖ctrl.inputOp‖ * C_obsN
    let Cz : ℝ := K_N * Mg
    let Cx : ℝ := Bp + B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz
    refine ⟨max Cx Cz, by positivity, fun p ↦ ?_⟩
    obtain ⟨_, _, hunf1⟩ := plant.unforced_obs_l2
    obtain ⟨y0, hy0_l2, hy0_ae, _⟩ := hunf1 p.1
    let g0 : ℝ → Z := fun s ↦
      ctrl.semigroup.realOperator s p.2 +
        duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (y0 r)) s
    have hg0_cont : ContinuousOn g0 (Ici 0) :=
      (ctrl.semigroup.realOperator_continuousOn_Ici p.2).add
        (duhamelIntegral_continuousOn ctrl.semigroup (hy0_l2.comp_clm ctrl.inputOp))
    have hTN_eq : ((N + 1 : ℕ) : ℝ) = T := by push_cast; rfl
    have hg0_le : ∀ s ∈ Icc (0 : ℝ) T, ‖g0 s‖ ≤ Mg * ‖p‖ := by
      intro s hs
      have horb : ‖ctrl.semigroup.realOperator s p.2‖ ≤ Bc * ‖p‖ := by
        calc ‖ctrl.semigroup.realOperator s p.2‖
            ≤ ‖ctrl.semigroup.realOperator s‖ * ‖p.2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Bc * ‖p.2‖ :=
              mul_le_mul_of_nonneg_right (hbc.norm_le_mul_exp_max_zero_mul_of_le hs.1 hs.2)
                (norm_nonneg _)
          _ ≤ Bc * ‖p‖ :=
              mul_le_mul_of_nonneg_left (norm_snd_le p)
                (mul_nonneg (zero_le_one.trans hbc.one_le) (Real.exp_nonneg _))
      have hdu_le : ‖duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (y0 r)) s‖ ≤
          (C_du * ‖ctrl.inputOp‖ * C_obsN) * ‖p‖ := by
        have hb1 := hdu_T hs.1 hs.2 (hy0_l2.comp_clm ctrl.inputOp)
        have hb2 : (∫ r in Ioc 0 s, ‖ctrl.inputOp (y0 r)‖ ^ 2) ≤
            ‖ctrl.inputOp‖ ^ 2 * ∫ r in Ioc 0 T, ‖y0 r‖ ^ 2 := by
          have hm1 : (∫ r in Ioc 0 s, ‖ctrl.inputOp (y0 r)‖ ^ 2) ≤
              ∫ r in Ioc 0 s, ‖ctrl.inputOp‖ ^ 2 * ‖y0 r‖ ^ 2 := by
            refine integral_mono_ae ((hy0_l2.comp_clm ctrl.inputOp).integrableOn_norm_sq hs.1)
              ((hy0_l2.integrableOn_norm_sq hs.1).const_mul _) ?_
            filter_upwards with r
            simpa only [mul_pow] using
              pow_le_pow_left₀ (norm_nonneg _) (ctrl.inputOp.le_opNorm (y0 r)) 2
          rw [integral_const_mul] at hm1
          refine hm1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          exact setIntegral_mono_set (hy0_l2.integrableOn_norm_sq (by positivity))
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hr ↦ ⟨hr.1, hr.2.trans hs.2⟩)
        have hb3 : (∫ r in Ioc 0 T, ‖y0 r‖ ^ 2) ≤ C_obsN ^ 2 * ‖p‖ ^ 2 := by
          rw [← hTN_eq]
          exact (hunf_N p.1 hy0_l2 hy0_ae).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2) (sq_nonneg C_obsN))
        have hsq : ‖duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (y0 r)) s‖ ^ 2 ≤
            ((C_du * ‖ctrl.inputOp‖ * C_obsN) * ‖p‖) ^ 2 := by
          calc ‖duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (y0 r)) s‖ ^ 2
              ≤ C_du ^ 2 * (‖ctrl.inputOp‖ ^ 2 * (C_obsN ^ 2 * ‖p‖ ^ 2)) :=
                hb1.trans (mul_le_mul_of_nonneg_left
                  (hb2.trans (mul_le_mul_of_nonneg_left hb3 (sq_nonneg _))) (sq_nonneg C_du))
            _ = ((C_du * ‖ctrl.inputOp‖ * C_obsN) * ‖p‖) ^ 2 := by ring
        have hA_nn : 0 ≤ (C_du * ‖ctrl.inputOp‖ * C_obsN) * ‖p‖ := by positivity
        nlinarith [norm_nonneg (duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (y0 r)) s),
          hA_nn]
      calc ‖g0 s‖
          ≤ ‖ctrl.semigroup.realOperator s p.2‖ +
              ‖duhamelIntegral ctrl.semigroup (fun r ↦ ctrl.inputOp (y0 r)) s‖ :=
            norm_add_le _ _
        _ ≤ Bc * ‖p‖ + (C_du * ‖ctrl.inputOp‖ * C_obsN) * ‖p‖ := add_le_add horb hdu_le
        _ = Mg * ‖p‖ := by dsimp [Mg]; ring
    have hz_vol : ∀ s : ℝ, 0 ≤ s → z_unf p s = g0 s + Ψ s (z_unf p) := by
      intro s hs
      have hzm := ctrl.eq_mildState_of_isControllerTrajectory (hc_unf p) hs
      obtain ⟨_, _, hctrl_io⟩ := plant.controlChannel.traj_obs_l2
      obtain ⟨yu, hyu_l2, hyu_ae, _⟩ := hctrl_io (hp_unf p).1
      have hy_ae : y_unf p =ᵐ[volume.restrict (Ioi 0)] fun r ↦ y0 r + yu r := by
        have hcan_x := plant.isPlantTrajectory_eq_plantState (hp_unf p)
        filter_upwards [ae_restrict_mem measurableSet_Ioi, (hp_unf p).2.2.2.2.2.2, hy0_ae,
          hyu_ae] with r hr ⟨hxr, hyr⟩ ⟨hx0, hy0r⟩ ⟨hxu, hyur⟩
        rw [plant.controlChannel_feedthrough_eq] at hyur
        have hxs := hcan_x hr.le
        have hd0 : plant.distChannel.inputMap r 0 = 0 := plant.distChannel.inputMap_zero_fun r
        have hsub : (⟨x_unf p r, hxr⟩ : plant.obsLambda.domain) =
            ⟨plant.semigroup.realOperator r p.1, hx0⟩ +
              ⟨plant.controlChannel.inputMap r (fun u ↦ ctrl.outputOp (z_unf p u)), hxu⟩ := by
          apply Subtype.ext
          change x_unf p r = _
          rw [hxs]
          simp [PlantWithDisturbance.plantState_def, hd0]
        simp only [Pi.zero_apply, map_zero, add_zero] at hyr
        rw [hyr, hy0r, hyur, hsub, plant.obsLambda.map_add]
        abel
      have hdu_eq : duhamelIntegral ctrl.semigroup
            (fun r ↦ ctrl.inputOp (y_unf p r - (0 : ℝ → Y) r)) s =
          duhamelIntegral ctrl.semigroup
            (fun r ↦ ctrl.inputOp (y0 r) + ctrl.inputOp (yu r)) s := by
        refine duhamelIntegral_congr ctrl.semigroup ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy_ae] with r hr
        simp only [Pi.zero_apply, sub_zero, hr, map_add]
      rw [hzm, ctrl.mildState_eq_duhamel, hdu_eq,
        duhamelIntegral_add ctrl.semigroup s
          (hy0_l2.comp_clm ctrl.inputOp) (hyu_l2.comp_clm ctrl.inputOp),
        ← hΨ_spec (hc_unf p).2.1 hyu_l2 hyu_ae hs]
      dsimp [g0]; abel
    have hz_bound_T : ∀ s ∈ Icc (0 : ℝ) T, ‖z_unf p s‖ ≤ Cz * ‖p‖ := by
      intro s hs
      have h := hapN hg0_cont (hc_unf p).2.1 hz_vol
        (mul_nonneg (by dsimp [Mg, Bc]; positivity) (norm_nonneg p)) hg0_le s hs
      simpa only [Cz, mul_assoc] using h
    have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := by
      refine ⟨t.coe_nonneg, ?_⟩
      dsimp [T, N]; push_cast; linarith [Nat.lt_floor_add_one (t : ℝ)]
    have hzt_le : ‖z_unf p (t : ℝ)‖ ≤ Cz * ‖p‖ := hz_bound_T (t : ℝ) ht_mem
    have hxt_le : ‖x_unf p (t : ℝ)‖ ≤ Cx * ‖p‖ := by
      rw [plant.isPlantTrajectory_eq_plantState (hp_unf p) t.coe_nonneg]
      dsimp only [PlantWithDisturbance.plantState_def]
      have hd0 : plant.distChannel.inputMap (t : ℝ) 0 = 0 :=
        plant.distChannel.inputMap_zero_fun (t : ℝ)
      rw [hd0, add_zero]
      have horb_x : ‖plant.semigroup.realOperator (t : ℝ) p.1‖ ≤ Bp * ‖p‖ := by
        calc ‖plant.semigroup.realOperator (t : ℝ) p.1‖
            ≤ ‖plant.semigroup.realOperator (t : ℝ)‖ * ‖p.1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ Bp * ‖p.1‖ :=
              mul_le_mul_of_nonneg_right
                (hbp.norm_le_mul_exp_max_zero_mul_of_le ht_mem.1 ht_mem.2) (norm_nonneg _)
          _ ≤ Bp * ‖p‖ :=
              mul_le_mul_of_nonneg_left (norm_fst_le p)
                (mul_nonneg (zero_le_one.trans hbp.one_le) (Real.exp_nonneg _))
      have hinp_x : ‖plant.controlChannel.inputMap (t : ℝ) (fun s ↦ ctrl.outputOp (z_unf p s))‖ ≤
          (B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz) * ‖p‖ := by
        have ht_le_nat : (t : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact ht_mem.2
        have hb1 := hin_N ht_mem.1 ht_le_nat (hp_unf p).1
        have hb2 : (∫ s in Ioc 0 (t : ℝ), ‖ctrl.outputOp (z_unf p s)‖ ^ 2) ≤
            (‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖p‖) ^ 2 := by
          have hm : (∫ s in Ioc 0 (t : ℝ), ‖ctrl.outputOp (z_unf p s)‖ ^ 2) ≤
              ∫ _ in Ioc 0 (t : ℝ), (‖ctrl.outputOp‖ * Cz * ‖p‖) ^ 2 := by
            refine integral_mono_ae ((hp_unf p).1.integrableOn_norm_sq t.coe_nonneg)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht_mem.2⟩
            have hop : ‖ctrl.outputOp (z_unf p s)‖ ≤ ‖ctrl.outputOp‖ * Cz * ‖p‖ := by
              calc ‖ctrl.outputOp (z_unf p s)‖
                  ≤ ‖ctrl.outputOp‖ * ‖z_unf p s‖ := ctrl.outputOp.le_opNorm _
                _ ≤ ‖ctrl.outputOp‖ * (Cz * ‖p‖) :=
                    mul_le_mul_of_nonneg_left (hz_bound_T s hs_mem) (norm_nonneg _)
                _ = ‖ctrl.outputOp‖ * Cz * ‖p‖ := by ring
            exact pow_le_pow_left₀ (norm_nonneg _) hop 2
          have hconst : (∫ _ in Ioc 0 (t : ℝ), (‖ctrl.outputOp‖ * Cz * ‖p‖) ^ 2) =
              (t : ℝ) * (‖ctrl.outputOp‖ * Cz * ‖p‖) ^ 2 := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul]
          rw [hconst] at hm
          have hT_sq : (‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖p‖) ^ 2 =
              T * (‖ctrl.outputOp‖ * Cz * ‖p‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ T)]; ring
          rw [hT_sq]
          exact hm.trans (mul_le_mul_of_nonneg_right ht_mem.2 (sq_nonneg _))
        have hsq : ‖plant.controlChannel.inputMap (t : ℝ)
              (fun s ↦ ctrl.outputOp (z_unf p s))‖ ^ 2 ≤
            ((B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz) * ‖p‖) ^ 2 := by
          calc ‖plant.controlChannel.inputMap (t : ℝ)
                (fun s ↦ ctrl.outputOp (z_unf p s))‖ ^ 2
              ≤ B_inN ^ 2 * (‖ctrl.outputOp‖ * Real.sqrt T * Cz * ‖p‖) ^ 2 :=
                hb1.trans (mul_le_mul_of_nonneg_left hb2 (sq_nonneg B_inN))
            _ = ((B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz) * ‖p‖) ^ 2 := by ring
        have hcoef_nn : 0 ≤ B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz := by
          dsimp [Cz, Mg, Bc]; positivity
        nlinarith [norm_nonneg (plant.controlChannel.inputMap (t : ℝ)
          (fun s ↦ ctrl.outputOp (z_unf p s))), mul_nonneg hcoef_nn (norm_nonneg p)]
      calc ‖plant.semigroup.realOperator (t : ℝ) p.1 +
            plant.controlChannel.inputMap (t : ℝ) (fun s ↦ ctrl.outputOp (z_unf p s))‖
          ≤ Bp * ‖p‖ + (B_inN * ‖ctrl.outputOp‖ * Real.sqrt T * Cz) * ‖p‖ :=
            (norm_add_le _ _).trans (add_le_add horb_x hinp_x)
        _ = Cx * ‖p‖ := by dsimp [Cx]; ring
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hxt_le.trans (mul_le_mul_of_nonneg_right (le_max_left Cx Cz) (norm_nonneg p)),
      hzt_le.trans (mul_le_mul_of_nonneg_right (le_max_right Cx Cz) (norm_nonneg p))⟩
  let Te_op : ℝ≥0 → (X × Z) →L[ℂ] (X × Z) := fun t ↦
    LinearMap.mkContinuous
      { toFun := fun p ↦ (x_unf p (t : ℝ), z_unf p (t : ℝ))
        map_add' := fun p q ↦ hunf_add p q t.coe_nonneg
        map_smul' := fun c p ↦ hunf_smul c p t.coe_nonneg }
      (hunf_bound t).choose
      (fun p ↦ (hunf_bound t).choose_spec.2 p)
  let Te_semi : TauCeti.Semigroups.StronglyContinuousSemigroup (X × Z) :=
    { toFun := fun t ↦ (Te_op t).restrictScalars ℝ
      map_zero' :=
        ContinuousLinearMap.ext fun p ↦ Prod.ext (hp_unf p).2.2.2.1 (hc_unf p).2.2.1
      map_add' := fun s t ↦ ContinuousLinearMap.ext fun p ↦ hunf_semi s t p
      continuousAt_zero' := fun p ↦ by
        have hx0 : ContinuousWithinAt (x_unf p) (Ici 0) 0 := (hp_unf p).2.2.1 0 self_mem_Ici
        have hz0 : ContinuousWithinAt (z_unf p) (Ici 0) 0 := (hc_unf p).2.1 0 self_mem_Ici
        rw [ContinuousAt]
        have h1 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (nhds 0) (nhdsWithin 0 (Ici 0)) :=
          tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousAt,
            Eventually.of_forall fun t ↦ t.coe_nonneg⟩
        exact (hx0.tendsto.comp h1).prodMk_nhds (hz0.tendsto.comp h1) }
  refine
    { semigroup := Te_semi
      isComplexLinear := Te_semi.isComplexLinear_iff.mpr fun t z p ↦ hunf_smul z p t.coe_nonneg
      closedLoop_wellPosed := fun x0 z0 w_dist y_ref hw hy_ref ↦ by
        obtain ⟨x, z, y, hp, hc, he⟩ := hcl_exist x0 z0 hw hy_ref
        refine ⟨x, z, y, hp, hc, he, fun hw0 hy0 t ht ↦ ?_⟩
        subst hw0; subst hy0
        obtain ⟨hx_eq, hz_eq, _⟩ := hcl_unique hp hc (hp_unf (x0, z0)) (hc_unf (x0, z0))
        have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
        rw [Te_semi.realOperator_def t]
        change (x t, z t) = (x_unf (x0, z0) (t.toNNReal : ℝ), z_unf (x0, z0) (t.toNNReal : ℝ))
        rw [hcoe, hx_eq ht, hz_eq ht]
      closedLoop_unique := hcl_unique }

end CanonicalClosedLoop

end Papers.arxiv_2203_09871
