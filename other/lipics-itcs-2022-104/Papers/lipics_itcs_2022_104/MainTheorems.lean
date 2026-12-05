module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, Raghu Meka, Ian Mertz,
   Toniann Pitassi, Jiapeng Zhang, "Lifting with Sunflowers", lipics-itcs-2022-104, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.104. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_104.Defs
public import Papers.lipics_itcs_2022_104.SunflowersAndCNF

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2022_104.ProtocolBasics
import Papers.lipics_itcs_2022_104.RectanglePartition
import Papers.lipics_itcs_2022_104.Simulation

/-!
# Main Lifting Theorems for "Lifting with Sunflowers"

This module derives the main deterministic and real-communication query-to-communication lifting
theorems from Lovett–Meka–Mertz–Pitassi–Zhang, *Lifting with Sunflowers* (ITCS 2022), under
standard Lean axioms:

## Main definitions

* `Papers.«lipics-itcs-2022-104».dictatorSearch`: non-trivial dictator search problem on
  `Fin n → Bool` used for unconditional joint-hypothesis non-vacuity witnesses.

## Main results

* `Papers.«lipics-itcs-2022-104».real_lifting_lower_bound_general`,
  `Papers.«lipics-itcs-2022-104».real_lifting_lower_bound_nice`,
  `Papers.«lipics-itcs-2022-104».comm_lifting_lower_bound_general`,
  `Papers.«lipics-itcs-2022-104».comm_lifting_lower_bound_nice`: core real-communication and
  deterministic-communication lifting lower bounds deduced from Algorithm 2.
* `Papers.«lipics-itcs-2022-104».theorem18_scaling_lifting`: **Theorem 18** (scaling lifting
  theorem with trade-off parameter `δ`).
* `Papers.«lipics-itcs-2022-104».theorem9_basic_lifting_eps`,
  `Papers.«lipics-itcs-2022-104».theorem9_basic_lifting`,
  `Papers.«lipics-itcs-2022-104».theorem9_basic_lifting_both_bounds`: **Theorem 9** (basic lifting
  for `m ≥ n^{1 + ε}` and `m ≥ n^{1.1}`, with matching upper and lower bounds).
* `Papers.«lipics-itcs-2022-104».theorem10_min_gadget_lifting`: **Theorem 10** (minimum gadget
  size `m ≥ c₁ n log₂ n` lifting).
* `Papers.«lipics-itcs-2022-104».theorem19_graduated_large_d`: **Theorem 19** (graduated lifting
  for large `d`).
* `Papers.«lipics-itcs-2022-104».theorem20_graduated_small_d`: **Theorem 20** (graduated lifting
  for small `d` and nice search problems).
* `Papers.«lipics-itcs-2022-104».theorem22_real_lifting`,
  `Papers.«lipics-itcs-2022-104».theorem22_real_lifting_large_d`,
  `Papers.«lipics-itcs-2022-104».theorem22_real_lifting_nice`,
  `Papers.«lipics-itcs-2022-104».theorem22_real_lifting_both_bounds`: **Theorem 22** (real
  communication lifting theorems and matching upper bounds).
* `Papers.«lipics-itcs-2022-104».joint_witness_basic_and_scaling`,
  `Papers.«lipics-itcs-2022-104».joint_witness_nice_search`: unconditional non-degenerate
  joint-hypothesis witnesses showing all headline theorems are jointly satisfiable.
-/

public section

namespace Papers.lipics_itcs_2022_104

open Finset

/-! ### Elementary Analytic and Protocol Helpers -/

private theorem one_le_logb_two_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one one_lt_two).symm]
  exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hm)

private theorem logb_nat_le_self {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnPow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
        Real.logb_le_logb_of_le one_lt_two hn0 hnPow
    _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

private theorem logb_two_le_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.logb 2 x ≤ x ^ α / (α * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [Real.logb, div_le_div_iff₀ hlog2 (mul_pos hα hlog2)]
  nlinarith

private theorem mul_logb_le_rpow {A α x : ℝ} (hA : 0 < A) (hα : 0 < α) (hx : 0 < x)
    (hge : (A / ((α / 2) * Real.log 2)) ^ (2 / α) ≤ x) :
    A * Real.logb 2 x ≤ x ^ α := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα2 : 0 < α / 2 := half_pos hα
  set B : ℝ := A / ((α / 2) * Real.log 2)
  have hB : 0 < B := div_pos hA (mul_pos hα2 hlog2)
  have hBle : B ≤ x ^ (α / 2) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB.le _) hge hα2.le
    rw [← Real.rpow_mul hB.le, show (2 / α) * (α / 2) = 1 by field_simp, Real.rpow_one] at hpow
    exact hpow
  have hlog := logb_two_le_rpow_div hα2 hx
  have hmul : A * (x ^ (α / 2) / ((α / 2) * Real.log 2)) = B * x ^ (α / 2) := by
    dsimp only [B]; ring
  calc A * Real.logb 2 x
      ≤ A * (x ^ (α / 2) / ((α / 2) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left hlog hA.le
    _ = B * x ^ (α / 2) := hmul
    _ ≤ x ^ (α / 2) * x ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hBle (Real.rpow_nonneg hx.le _)
    _ = x ^ (α / 2 + α / 2) := (Real.rpow_add hx _ _).symm
    _ = x ^ α := by ring_nf

private theorem mul_logb_le_sqrt {A x : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hge : (A / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ) ≤ x) :
    A * Real.logb 2 x ≤ x ^ (1 / 2 : ℝ) := by
  refine mul_logb_le_rpow hA (by norm_num : (0 : ℝ) < 1 / 2) hx ?_
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, show 2 / (1 / 2 : ℝ) = 4 by norm_num]
  exact hge

private theorem le_mul_logb_of_two_rpow_le {c δ x : ℝ} (hδ : 0 < δ)
    (hge : (2 : ℝ) ^ (c / δ) ≤ x) :
    c ≤ δ * Real.logb 2 x := by
  have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hge
  rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
  have h1 := (div_le_iff₀ hδ).mp hlog
  linarith

private theorem exists_graduated_threshold {c₁ A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ (δ : ℝ) (M₀ : ℕ), 0 < δ ∧ δ ≤ 1 ∧ 8 ≤ M₀ ∧
      ∀ {m : ℕ} {D : ℝ}, M₀ ≤ m → 0 ≤ D → D ^ (1 + ε) ≤ (m : ℝ) →
        c₁ ≤ δ * Real.logb 2 (m : ℝ) ∧ A * D * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) := by
  set α : ℝ := ε / (2 * (1 + ε))
  have hα : 0 < α := by positivity
  set δ : ℝ := min α (1 / 2)
  have hδ0 : 0 < δ := lt_min hα (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδα : δ ≤ α := min_le_left _ _
  set M₀ : ℕ := max 8 (max (Nat.ceil ((2 : ℝ) ^ (c₁ / δ)))
    (Nat.ceil ((A / ((α / 2) * Real.log 2)) ^ (2 / α))))
  refine ⟨δ, M₀, hδ0, hδ1, le_max_left _ _, ?_⟩
  intro m D hm hD0 hDpow
  have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le (by omega)
  have hm_c1 : (2 : ℝ) ^ (c₁ / δ) ≤ (m : ℝ) := by
    have hnat : Nat.ceil ((2 : ℝ) ^ (c₁ / δ)) ≤ m :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hm)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hm_A : (A / ((α / 2) * Real.log 2)) ^ (2 / α) ≤ (m : ℝ) := by
    have hnat : Nat.ceil ((A / ((α / 2) * Real.log 2)) ^ (2 / α)) ≤ m :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hm)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hD_le : D ≤ (m : ℝ) ^ (1 / (1 + ε)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hD0 _) hDpow
      (by positivity : (0 : ℝ) ≤ 1 / (1 + ε))
    rw [← Real.rpow_mul hD0,
      show (1 + ε) * (1 / (1 + ε)) = 1 by field_simp, Real.rpow_one] at h
    exact h
  have hAlog : A * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ α := mul_logb_le_rpow hA hα hm0 hm_A
  have hexp : 1 / (1 + ε) + α ≤ 1 - δ := by
    have hEq : 1 / (1 + ε) + α = 1 - α := by dsimp only [α]; field_simp; ring
    linarith
  refine ⟨le_mul_logb_of_two_rpow_le hδ0 hm_c1, ?_⟩
  calc A * D * Real.logb 2 (m : ℝ)
      = D * (A * Real.logb 2 (m : ℝ)) := by ring
    _ ≤ (m : ℝ) ^ (1 / (1 + ε)) * (m : ℝ) ^ α :=
        mul_le_mul hD_le hAlog (mul_nonneg hA.le (by linarith)) (Real.rpow_nonneg hm0.le _)
    _ = (m : ℝ) ^ (1 / (1 + ε) + α) := (Real.rpow_add hm0 _ _).symm
    _ ≤ (m : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hm1 hexp

private theorem exists_protocol_liftSearch {n m : ℕ} {O : Type*}
    {f : (Fin n → Bool) → O → Prop} (hf : IsTotalSearch f) :
    ∃ p : Cslib.Communication.Protocol (Fin n → Fin m) (Fin n → Fin m → Bool) O,
      p.Solves (liftSearch (m := m) f) Set.univ Set.univ := by
  obtain ⟨t, ht, _⟩ := exists_solvesDT_le_n hf
  refine ⟨Cslib.Communication.Lifting.ofDecisionTree (m := m) t, fun x _ y _ => ?_⟩
  change f (indGadget x y) ((Cslib.Communication.Lifting.ofDecisionTree (m := m) t).run x y)
  rw [Cslib.Communication.Lifting.run_ofDecisionTree]
  exact ht _

private theorem exists_realProtocol_liftSearch {n m : ℕ} {O : Type*}
    {f : (Fin n → Bool) → O → Prop} (hf : IsTotalSearch f) :
    ∃ p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O,
      p.Solves (liftSearch (m := m) f) Set.univ Set.univ := by
  obtain ⟨p, hp⟩ := exists_protocol_liftSearch (m := m) hf
  exact ⟨toRealProtocol p, RealProtocol.Solves.of_toRealProtocol hp⟩

private theorem PccNat_liftSearch_le_three_mul_logb {n m : ℕ} {O : Type*}
    {f : (Fin n → Bool) → O → Prop} (hf : IsTotalSearch f) (hm : 2 ≤ m) :
    (PccNat (liftSearch (m := m) f) : ℝ) ≤ 3 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by
  have h1 := PccNat_liftSearch_le_logb (m := m) hf hm
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm
  nlinarith

private theorem PrccNat_liftSearch_le_three_mul_logb {n m : ℕ} {O : Type*}
    {f : (Fin n → Bool) → O → Prop} (hf : IsTotalSearch f) (hm : 2 ≤ m) :
    (PrccNat (liftSearch (m := m) f) : ℝ) ≤ 3 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by
  have hle : (PrccNat (liftSearch (m := m) f) : ℝ) ≤ (PccNat (liftSearch (m := m) f) : ℝ) := by
    exact_mod_cast PrccNat_le_PccNat (exists_protocol_liftSearch (m := m) hf)
  exact hle.trans (PccNat_liftSearch_le_three_mul_logb hf hm)

/-! ### Section 1: Core Real and Deterministic Communication Lifting Lower Bounds -/

private theorem real_lifting_lower_bound_of_sim {n m : ℕ} {O : Type*} {δ : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ)) (hf : IsTotalSearch f)
    (hSim : ∀ {p : RealProtocol (Fin n → Fin m) (Fin n → Fin m → Bool) O},
      1 ≤ Pdt f →
      (p.depth : ℝ) ≤ (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) →
      p.Solves (liftSearch (m := m) f) Set.univ Set.univ →
      ∃ t_dt : Cslib.DecisionTree (Fin n) O,
        SolvesDT t_dt f ∧ (t_dt.depth : ℝ) ≤ 2 * (p.depth : ℝ) / (δ * Real.logb 2 (m : ℝ))) :
    (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
      (PrccNat (liftSearch (m := m) f) : ℝ) := by
  by_cases hPdt0 : Pdt f = 0
  · simp [hPdt0]
  · have hPdt1 : 1 ≤ Pdt f := Nat.pos_of_ne_zero hPdt0
    by_contra hLt
    push Not at hLt
    obtain ⟨p, hp, hpd⟩ := exists_realProtocol_PrccNat (exists_realProtocol_liftSearch (m := m) hf)
    obtain ⟨t_dt, hSol, hDep⟩ := hSim hPdt1 (by rw [hpd]; exact hLt.le) hp
    have hPdtLe : (Pdt f : ℝ) ≤ (t_dt.depth : ℝ) := by exact_mod_cast Pdt_le_depth hSol
    have hmul : (Pdt f : ℝ) * (δ * Real.logb 2 (m : ℝ)) ≤ 2 * (p.depth : ℝ) :=
      (le_div_iff₀ (by linarith)).mp (hPdtLe.trans hDep)
    have hPdtPos : (0 : ℝ) < (Pdt f : ℝ) := by exact_mod_cast hPdt1
    rw [hpd] at hmul
    nlinarith

/-- General real-communication lifting lower bound obtained by combining Algorithm 2
(`master_simulation_general`) with an optimal real protocol for `liftSearch f`. -/
theorem real_lifting_lower_bound_general {n m : ℕ} {O : Type*} {δ : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hf : IsTotalSearch f)
    (hParam : K_sun_logb * 4 *
      (Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ)) :
    (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
      (PrccNat (liftSearch (m := m) f) : ℝ) := by
  refine real_lifting_lower_bound_of_sim hδm hf fun hPdt1 hdepth hp => ?_
  have hParam' : K_sun_logb * 4 *
      (Real.logb 2 ((max n 1 : ℕ) : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ) := by rwa [Nat.max_eq_left (by omega : 1 ≤ n)]
  exact master_simulation_general hm hδ0 hδ1 hδm (by exact_mod_cast hPdt1) hdepth hParam' hp

/-- Nice-search-problem real-communication lifting lower bound obtained from
`master_simulation_nice`. -/
theorem real_lifting_lower_bound_nice {n m : ℕ} {O : Type*} {C δ : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    (hC : 0 ≤ C) (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hf : IsTotalSearch f) (hNice : IsNice C f)
    (hPdt_le_m : (Pdt f : ℝ) ≤ (m : ℝ))
    (hParam1 : K_sun_logb * 4 *
      (Real.logb 2 ((max (Pdt f) 1 : ℕ) : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ))
    (hParam2 : K_sun_logb * (C + 2) * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ)) :
    (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
      (PrccNat (liftSearch (m := m) f) : ℝ) := by
  refine real_lifting_lower_bound_of_sim hδm hf fun hPdt1 hdepth hp => ?_
  have hParam1' : K_sun_logb * 4 *
      (Real.logb 2 ((max (Nat.floor (Pdt f : ℝ)) 1 : ℕ) : ℝ) +
        2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) := by
    simpa [Nat.floor_natCast] using hParam1
  exact master_simulation_nice hm hδ0 hδ1 hδm hNice hC hPdt1 le_rfl hPdt_le_m hdepth hParam1'
    hParam2 hp

/-- General deterministic-communication lifting lower bound derived from
`real_lifting_lower_bound_general` via `PrccNat_le_PccNat`. -/
theorem comm_lifting_lower_bound_general {n m : ℕ} {O : Type*} {δ : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hf : IsTotalSearch f)
    (hParam : K_sun_logb * 4 *
      (Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ)) :
    (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
      (PccNat (liftSearch (m := m) f) : ℝ) := by
  have hle : (PrccNat (liftSearch (m := m) f) : ℝ) ≤ (PccNat (liftSearch (m := m) f) : ℝ) := by
    exact_mod_cast PrccNat_le_PccNat (exists_protocol_liftSearch (m := m) hf)
  exact (real_lifting_lower_bound_general hn hm hδ0 hδ1 hδm hf hParam).trans hle

/-- Nice-search-problem deterministic-communication lifting lower bound derived from
`real_lifting_lower_bound_nice` via `PrccNat_le_PccNat`. -/
theorem comm_lifting_lower_bound_nice {n m : ℕ} {O : Type*} {C δ : ℝ}
    {f : (Fin n → Bool) → O → Prop}
    (hC : 0 ≤ C) (hm : 2 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδm : 3 ≤ δ * Real.logb 2 (m : ℝ))
    (hf : IsTotalSearch f) (hNice : IsNice C f)
    (hPdt_le_m : (Pdt f : ℝ) ≤ (m : ℝ))
    (hParam1 : K_sun_logb * 4 *
      (Real.logb 2 ((max (Pdt f) 1 : ℕ) : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤
      (m : ℝ) ^ (1 - δ))
    (hParam2 : K_sun_logb * (C + 2) * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ)) :
    (1 / 4 : ℝ) * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
      (PccNat (liftSearch (m := m) f) : ℝ) := by
  have hle : (PrccNat (liftSearch (m := m) f) : ℝ) ≤ (PccNat (liftSearch (m := m) f) : ℝ) := by
    exact_mod_cast PrccNat_le_PccNat (exists_protocol_liftSearch (m := m) hf)
  exact (real_lifting_lower_bound_nice hC hm hδ0 hδ1 hδm hf hNice hPdt_le_m hParam1 hParam2).trans
    hle

/-! ### Section 2: Main Theorems of "Lifting with Sunflowers" -/

/-- **Theorem 18** (Scaling Lifting Theorem): there exist universal constants `c₁, c₂, C > 0`
such that for `n ≥ 2`, `m ≥ 8`, `δ ∈ [c₁ / log₂ m, 1]` with `C n log₂ m ≤ m^{1 - δ}`, and every
total search problem `f`, `P^{cc}(f ∘ IND_m^n) ≥ c₂ δ (log₂ m) P^{dt}(f)`. -/
theorem theorem18_scaling_lifting :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ {n m : ℕ} {δ : ℝ}, 2 ≤ n → 8 ≤ m → 0 < δ → δ ≤ 1 →
        c₁ / Real.logb 2 (m : ℝ) ≤ δ →
        C * (n : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) →
        ∀ {O : Type*} (f : (Fin n → Bool) → O → Prop),
          IsTotalSearch f →
          c₂ * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
            (PccNat (liftSearch (m := m) f) : ℝ) := by
  refine ⟨3, 1 / 4, 12 * K_sun_logb, by norm_num, by norm_num, by positivity [K_sun_logb_pos], ?_⟩
  intro n m δ hn hm hδ0 hδ1 hδ_lb hCbound O f hf
  have hm2 : 2 ≤ m := by omega
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm2
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by linarith
  have hδm : 3 ≤ δ * Real.logb 2 (m : ℝ) := by
    have h1 := (div_le_iff₀ hlogm_pos).mp hδ_lb
    linarith
  have hlogn : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := logb_nat_le_self (by omega)
  have hPdt : (Pdt f : ℝ) ≤ (n : ℝ) := by exact_mod_cast Pdt_le_n hf
  have hK : 0 < K_sun_logb := K_sun_logb_pos
  have hParam : K_sun_logb * 4 *
      (Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) := by
    have hsum : Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
        3 * (n : ℝ) * Real.logb 2 (m : ℝ) := by
      nlinarith
    nlinarith
  exact comm_lifting_lower_bound_general hn hm2 hδ0 hδ1 hδm hf hParam

/-- **Theorem 9** (general `1 + ε` exponent form): for every `ε > 0`, there exist `c > 0` and
`N₀ ≥ 2` such that for all `n ≥ N₀`, `m ≥ n^{1 + ε}`, and total search problems `f`,
`P^{cc}(f ∘ IND_m^n) ≥ c · P^{dt}(f) · log₂ m`. -/
theorem theorem9_basic_lifting_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n m : ℕ}, N₀ ≤ n → (n : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
        ∀ {O : Type*} (f : (Fin n → Bool) → O → Prop),
          IsTotalSearch f →
          c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
            (PccNat (liftSearch (m := m) f) : ℝ) := by
  obtain ⟨c₁, c₂, C, _, hc₂, hC, hThm18⟩ := theorem18_scaling_lifting
  obtain ⟨δ, M₀, hδ0, hδ1, hM₀8, hGrad⟩ := exists_graduated_threshold (c₁ := c₁) hC hε
  refine ⟨c₂ * δ, mul_pos hc₂ hδ0, M₀, by omega, ?_⟩
  intro n m hn hnm O f hf
  have hn2 : 2 ≤ n := by omega
  have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ (m : ℝ) := hnm
  have hmM₀ : M₀ ≤ m := by
    have hM₀R : (M₀ : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast hn) hn_le_m
    exact_mod_cast hM₀R
  have hm8 : 8 ≤ m := le_trans hM₀8 hmM₀
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by
    linarith [one_le_logb_two_of_two_le (by omega : 2 ≤ m)]
  obtain ⟨hδm, hCbound⟩ := hGrad hmM₀ (Nat.cast_nonneg n) hnm
  have hδ_lb : c₁ / Real.logb 2 (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hlogm_pos]; linarith
  have hres := hThm18 hn2 hm8 hδ0 hδ1 hδ_lb hCbound f hf
  linarith

/-- **Theorem 9** (Basic Lifting Theorem for `m ≥ n^{1.1}`): there exist `c > 0` and `N₀ ≥ 2` such
that for all `n ≥ N₀`, `m ≥ n^{11/10}`, and total search problems `f`,
`P^{cc}(f ∘ IND_m^n) ≥ c · P^{dt}(f) · log₂ m`. -/
theorem theorem9_basic_lifting :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n m : ℕ}, N₀ ≤ n → (n : ℝ) ^ (11 / 10 : ℝ) ≤ (m : ℝ) →
        ∀ {O : Type*} (f : (Fin n → Bool) → O → Prop),
          IsTotalSearch f →
          c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
            (PccNat (liftSearch (m := m) f) : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀, h⟩ := theorem9_basic_lifting_eps (ε := 1 / 10) (by norm_num)
  refine ⟨c, hc, N₀, hN₀, fun {n m} hn hnm {O} f hf => h hn ?_ f hf⟩
  rwa [show (1 : ℝ) + 1 / 10 = 11 / 10 by norm_num]

/-- **Theorem 9** (Two-Sided Bounds): for `m ≥ n^{11/10}`, `P^{cc}(f ∘ IND_m^n)` is bounded both
below by `c · P^{dt}(f) · log₂ m` and above by `P^{dt}(f) · (⌈log₂ m⌉ + 1) ≤ 3 P^{dt}(f) log₂ m`. -/
theorem theorem9_basic_lifting_both_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n m : ℕ}, N₀ ≤ n → (n : ℝ) ^ (11 / 10 : ℝ) ≤ (m : ℝ) →
        ∀ {O : Type*} (f : (Fin n → Bool) → O → Prop),
          IsTotalSearch f →
          c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
            (PccNat (liftSearch (m := m) f) : ℝ) ∧
          PccNat (liftSearch (m := m) f) ≤ Pdt f * (Nat.clog 2 m + 1) ∧
          (PccNat (liftSearch (m := m) f) : ℝ) ≤
            3 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀, hlb⟩ := theorem9_basic_lifting
  refine ⟨c, hc, N₀, hN₀, fun {n m} hn hnm {O} f hf => ?_⟩
  have hn2 : 2 ≤ n := le_trans hN₀ hn
  have hm2 : 2 ≤ m := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle : (2 : ℝ) ≤ (m : ℝ) := by
      calc (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (11 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ ≤ (m : ℝ) := hnm
    exact_mod_cast hle
  exact ⟨hlb hn hnm f hf, PccNat_liftSearch_le hf,
    PccNat_liftSearch_le_three_mul_logb hf hm2⟩

/-- **Theorem 10** (Minimum Gadget Size Lifting): there exist constants `c₁, c₂ > 0` and `N₀ ≥ 2`
such that for all `n ≥ N₀`, `m ≥ c₁ n log₂ n`, and every total search problem `f`,
`P^{cc}(f ∘ IND_m^n) ≥ c₂ · P^{dt}(f)`. -/
theorem theorem10_min_gadget_lifting :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n m : ℕ}, N₀ ≤ n → c₁ * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (m : ℝ) →
        ∀ {O : Type*} (f : (Fin n → Bool) → O → Prop),
          IsTotalSearch f →
          c₂ * (Pdt f : ℝ) ≤ (PccNat (liftSearch (m := m) f) : ℝ) := by
  obtain ⟨a₁, a₂, C, ha₁, ha₂, hC, hThm18⟩ := theorem18_scaling_lifting
  set B : ℝ := C * (2 : ℝ) ^ a₁
  have hB : 0 < B := mul_pos hC (Real.rpow_pos_of_pos zero_lt_two a₁)
  set c₁ : ℝ := max 1 (2 * B)
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₁_ge1 : 1 ≤ c₁ := le_max_left _ _
  have hc₁_ge2B : 2 * B ≤ c₁ := le_max_right _ _
  set N₀ : ℕ := max 8 (max (Nat.ceil ((2 : ℝ) ^ a₁))
    (Nat.ceil ((B / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ))))
  refine ⟨c₁, a₂ * a₁, hc₁_pos, mul_pos ha₂ ha₁, N₀, by omega, ?_⟩
  intro n m hn hnm O f hf
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hlogn : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := one_le_logb_two_of_two_le hn2
  have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
    have h1 : (n : ℝ) ≤ c₁ * (n : ℝ) := by nlinarith
    have h2 : c₁ * (n : ℝ) ≤ c₁ * (n : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
    linarith
  have hm8 : 8 ≤ m := by
    have h8 : (8 : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast hn8) hn_le_m
    exact_mod_cast h8
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by
    linarith [one_le_logb_two_of_two_le (by omega : 2 ≤ m)]
  set δ : ℝ := a₁ / Real.logb 2 (m : ℝ)
  have hδ0 : 0 < δ := div_pos ha₁ hlogm_pos
  have hm_pow : (2 : ℝ) ^ a₁ ≤ (m : ℝ) := by
    have hnat : Nat.ceil ((2 : ℝ) ^ a₁) ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    exact (Nat.le_ceil _).trans ((by exact_mod_cast hnat : _ ≤ (n : ℝ)).trans hn_le_m)
  have hδ1 : δ ≤ 1 := by
    rw [div_le_one hlogm_pos]
    have h := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two a₁) hm_pow
    rwa [Real.logb_rpow zero_lt_two (by norm_num)] at h
  have hm_delta : (m : ℝ) ^ δ = (2 : ℝ) ^ a₁ := by
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
      (Real.rpow_logb zero_lt_two (by norm_num) hm0).symm
    conv_lhs => rw [hm_eq]
    rw [← Real.rpow_mul zero_le_two]
    dsimp only [δ]
    rw [mul_div_cancel₀ a₁ hlogm_pos.ne']
  have hm_one_sub : (m : ℝ) ^ (1 - δ) = (m : ℝ) / (2 : ℝ) ^ a₁ := by
    rw [Real.rpow_sub hm0, Real.rpow_one, hm_delta]
  have hBbound : B * (n : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) := by
    by_cases hmn : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ)
    · have hlog_le : Real.logb 2 (m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
        have h := Real.logb_le_logb_of_le one_lt_two hm0 hmn
        rwa [Real.logb_pow, Nat.cast_ofNat] at h
      have hBn : 0 ≤ B * (n : ℝ) := by positivity
      calc B * (n : ℝ) * Real.logb 2 (m : ℝ)
          ≤ B * (n : ℝ) * (2 * Real.logb 2 (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le hBn
        _ = (2 * B) * (n : ℝ) * Real.logb 2 (n : ℝ) := by ring
        _ ≤ c₁ * (n : ℝ) * Real.logb 2 (n : ℝ) := by
            have hnn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
            nlinarith
        _ ≤ (m : ℝ) := hnm
    · push Not at hmn
      have hn_lt : (n : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hmn.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n),
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have hm_B : (B / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ) ≤ (m : ℝ) := by
        have hnat : Nat.ceil ((B / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ)) ≤ n :=
          (le_max_right _ _).trans ((le_max_right _ _).trans hn)
        exact (Nat.le_ceil _).trans ((by exact_mod_cast hnat : _ ≤ (n : ℝ)).trans hn_le_m)
      have hBlog : B * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
        mul_logb_le_sqrt hB hm0 hm_B
      calc B * (n : ℝ) * Real.logb 2 (m : ℝ)
          = (n : ℝ) * (B * Real.logb 2 (m : ℝ)) := by ring
        _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hn_lt hBlog (mul_nonneg hB.le hlogm_pos.le) (Real.rpow_nonneg hm0.le _)
        _ = (m : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hm0 _ _).symm
        _ = (m : ℝ) := by norm_num
  have hCbound : C * (n : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) := by
    rw [hm_one_sub, le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two a₁)]
    have hEq : C * (n : ℝ) * Real.logb 2 (m : ℝ) * (2 : ℝ) ^ a₁ =
        B * (n : ℝ) * Real.logb 2 (m : ℝ) := by dsimp only [B]; ring
    rwa [hEq]
  have hres := hThm18 hn2 hm8 hδ0 hδ1 le_rfl hCbound f hf
  have hcancel : a₂ * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) = a₂ * a₁ * (Pdt f : ℝ) := by
    dsimp only [δ]
    field_simp [hlogm_pos.ne']
  rwa [hcancel] at hres

/-- **Theorem 22** (Graduated Large-`d` Real Communication Lifting): for every `ε > 0`, there exist
`c > 0` and `M₀ ≥ 2` such that for all `n ≥ 2`, `m ≥ M₀`, and total search problems `f` with
`m ≥ (max (P^{dt}(f)) (log₂ n))^{1 + ε}`, `P^{rcc}(f ∘ IND_m^n) ≥ c · P^{dt}(f) · log₂ m`. -/
theorem theorem22_real_lifting_large_d {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {n m : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop),
        IsTotalSearch f → 2 ≤ n → M₀ ≤ m →
        (max (Pdt f : ℝ) (Real.logb 2 (n : ℝ))) ^ (1 + ε) ≤ (m : ℝ) →
        c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
          (PrccNat (liftSearch (m := m) f) : ℝ) := by
  have hA : 0 < 12 * K_sun_logb := by positivity [K_sun_logb_pos]
  obtain ⟨δ, M₀, hδ0, hδ1, hM₀8, hGrad⟩ := exists_graduated_threshold (c₁ := 3) hA hε
  refine ⟨(1 / 4 : ℝ) * δ, by positivity, M₀, by omega, ?_⟩
  intro n m O f hf hn hm hDpow
  have hm2 : 2 ≤ m := by omega
  have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm2
  set D : ℝ := max (Pdt f : ℝ) (Real.logb 2 (n : ℝ))
  have hD0 : 0 ≤ D := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  obtain ⟨hδm, hMain⟩ := hGrad hm hD0 hDpow
  have hPdt_le : (Pdt f : ℝ) ≤ D := le_max_left _ _
  have hlogn_le : Real.logb 2 (n : ℝ) ≤ D := le_max_right _ _
  have hParam : K_sun_logb * 4 *
      (Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) := by
    have hsum : Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
        3 * D * Real.logb 2 (m : ℝ) := by nlinarith
    nlinarith
  have hres := real_lifting_lower_bound_general hn hm2 hδ0 hδ1 hδm hf hParam
  linarith

/-- **Theorem 19** (Graduated Lifting for Large `d`): for every `ε > 0`, there exist `c > 0` and
`M₀ ≥ 2` such that for all `n ≥ 2`, `m ≥ M₀`, and total search problems `f` with
`m ≥ (max (P^{dt}(f)) (log₂ n))^{1 + ε}`, `P^{cc}(f ∘ IND_m^n) ≥ c · P^{dt}(f) · log₂ m`. -/
theorem theorem19_graduated_large_d {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {n m : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop),
        IsTotalSearch f → 2 ≤ n → M₀ ≤ m →
        (max (Pdt f : ℝ) (Real.logb 2 (n : ℝ))) ^ (1 + ε) ≤ (m : ℝ) →
        c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
          (PccNat (liftSearch (m := m) f) : ℝ) := by
  obtain ⟨c, hc, M₀, hM₀, h⟩ := theorem22_real_lifting_large_d hε
  refine ⟨c, hc, M₀, hM₀, fun {n m O} f hf hn hm hpow => ?_⟩
  have hle : (PrccNat (liftSearch (m := m) f) : ℝ) ≤ (PccNat (liftSearch (m := m) f) : ℝ) := by
    exact_mod_cast PrccNat_le_PccNat (exists_protocol_liftSearch (m := m) hf)
  exact (h f hf hn hm hpow).trans hle

/-- **Theorem 22** (Graduated Small-`d` Real Communication Lifting for Nice Search Problems): for
every `C ≥ 0` and `ε > 0`, there exist `c > 0` and `M₀ ≥ 2` such that for all `m ≥ M₀` and every
total `C`-nice search problem `f` with `m ≥ (P^{dt}(f))^{1 + ε}`,
`P^{rcc}(f ∘ IND_m^n) ≥ c · P^{dt}(f) · log₂ m`. -/
theorem theorem22_real_lifting_nice {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {n m : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop),
        IsTotalSearch f → IsNice C f → M₀ ≤ m →
        (Pdt f : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
        c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
          (PrccNat (liftSearch (m := m) f) : ℝ) := by
  set A : ℝ := K_sun_logb * max 12 (C + 2)
  have hA : 0 < A := mul_pos K_sun_logb_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  obtain ⟨δ, M₀, hδ0, hδ1, hM₀8, hGrad⟩ := exists_graduated_threshold (c₁ := 3) hA hε
  refine ⟨(1 / 4 : ℝ) * δ, by positivity, M₀, by omega, ?_⟩
  intro n m O f hf hNice hm hPdtPow
  by_cases hPdt0 : Pdt f = 0
  · simp [hPdt0]
  · have hPdt1 : 1 ≤ Pdt f := Nat.pos_of_ne_zero hPdt0
    have hm2 : 2 ≤ m := by omega
    have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm2
    obtain ⟨hδm, hMain⟩ := hGrad hm (Nat.cast_nonneg _) hPdtPow
    have hPdt1R : (1 : ℝ) ≤ (Pdt f : ℝ) := by exact_mod_cast hPdt1
    have hPdt_le_m : (Pdt f : ℝ) ≤ (m : ℝ) := by
      calc (Pdt f : ℝ) = (Pdt f : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Pdt f : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hPdt1R (by linarith)
        _ ≤ (m : ℝ) := hPdtPow
    have hK : 0 < K_sun_logb := K_sun_logb_pos
    have hdl : 0 ≤ (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by positivity
    have hParam1 : K_sun_logb * 4 *
        (Real.logb 2 ((max (Pdt f) 1 : ℕ) : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤
        (m : ℝ) ^ (1 - δ) := by
      rw [Nat.max_eq_left hPdt1]
      have hlogd : Real.logb 2 (Pdt f : ℝ) ≤ (Pdt f : ℝ) := logb_nat_le_self hPdt1
      have hsum : Real.logb 2 (Pdt f : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
          3 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by nlinarith
      have h12 : 12 * K_sun_logb ≤ A := by
        have h := le_max_left (12 : ℝ) (C + 2)
        dsimp only [A]; nlinarith
      nlinarith
    have hParam2 : K_sun_logb * (C + 2) * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
        (m : ℝ) ^ (1 - δ) := by
      have hC2 : K_sun_logb * (C + 2) ≤ A := by
        have h := le_max_right (12 : ℝ) (C + 2)
        dsimp only [A]; nlinarith
      nlinarith
    have hres := real_lifting_lower_bound_nice hC hm2 hδ0 hδ1 hδm hf hNice hPdt_le_m hParam1 hParam2
    linarith

/-- **Theorem 20** (Graduated Lifting for Small `d` and Nice Search Problems): for every `C ≥ 0`
and `ε > 0`, there exist `c > 0` and `M₀ ≥ 2` such that for all `m ≥ M₀` and every total
`C`-nice search problem `f` with `m ≥ (P^{dt}(f))^{1 + ε}`,
`P^{cc}(f ∘ IND_m^n) ≥ c · P^{dt}(f) · log₂ m`. -/
theorem theorem20_graduated_small_d {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {n m : ℕ} {O : Type*} (f : (Fin n → Bool) → O → Prop),
        IsTotalSearch f → IsNice C f → M₀ ≤ m →
        (Pdt f : ℝ) ^ (1 + ε) ≤ (m : ℝ) →
        c * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
          (PccNat (liftSearch (m := m) f) : ℝ) := by
  obtain ⟨c, hc, M₀, hM₀, h⟩ := theorem22_real_lifting_nice hC hε
  refine ⟨c, hc, M₀, hM₀, fun {n m O} f hf hNice hm hpow => ?_⟩
  have hle : (PrccNat (liftSearch (m := m) f) : ℝ) ≤ (PccNat (liftSearch (m := m) f) : ℝ) := by
    exact_mod_cast PrccNat_le_PccNat (exists_protocol_liftSearch (m := m) hf)
  exact (h f hf hNice hm hpow).trans hle

/-- **Theorem 22** (Unified Real Communication Lifting Theorem): for any niceness parameter
`C_nice ≥ 0`, there exist constants `c₁, c₂, C > 0` such that whenever `n ≥ 2`, `m ≥ 8`,
`δ ∈ [c₁ / log₂ m, 1]`, `C · P^{dt}(f) · log₂ m ≤ m^{1 - δ}`, and either `f` is `C_nice`-nice or
`C · log₂ n ≤ m^{1 - δ}`, we have `P^{rcc}(f ∘ IND_m^n) ≥ c₂ δ (log₂ m) P^{dt}(f)`. -/
theorem theorem22_real_lifting {C_nice : ℝ} (hC_nice : 0 ≤ C_nice) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ {n m : ℕ} {δ : ℝ} {O : Type*} (f : (Fin n → Bool) → O → Prop),
        2 ≤ n → 8 ≤ m → 0 < δ → δ ≤ 1 →
        c₁ / Real.logb 2 (m : ℝ) ≤ δ →
        IsTotalSearch f →
        C * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) →
        (IsNice C_nice f ∨ C * Real.logb 2 (n : ℝ) ≤ (m : ℝ) ^ (1 - δ)) →
        c₂ * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
          (PrccNat (liftSearch (m := m) f) : ℝ) := by
  set C : ℝ := max 1 (K_sun_logb * max 12 (C_nice + 2))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨3, 1 / 4, C, by norm_num, by norm_num, hCpos, ?_⟩
  intro n m δ O f hn hm hδ0 hδ1 hδ_lb hf hPdtBound hCase
  by_cases hPdt0 : Pdt f = 0
  · simp [hPdt0]
  · have hPdt1 : 1 ≤ Pdt f := Nat.pos_of_ne_zero hPdt0
    have hm2 : 2 ≤ m := by omega
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hlogm : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two_of_two_le hm2
    have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by linarith
    have hδm : 3 ≤ δ * Real.logb 2 (m : ℝ) := by
      have h := (div_le_iff₀ hlogm_pos).mp hδ_lb
      linarith
    have hK : 0 < K_sun_logb := K_sun_logb_pos
    have h12K : 12 * K_sun_logb ≤ C := by
      have h1 : 12 * K_sun_logb ≤ K_sun_logb * max 12 (C_nice + 2) := by
        have h := le_max_left (12 : ℝ) (C_nice + 2)
        nlinarith
      exact h1.trans (le_max_right _ _)
    have hCniceK : K_sun_logb * (C_nice + 2) ≤ C := by
      have h1 : K_sun_logb * (C_nice + 2) ≤ K_sun_logb * max 12 (C_nice + 2) := by
        have h := le_max_right (12 : ℝ) (C_nice + 2)
        nlinarith
      exact h1.trans (le_max_right _ _)
    have hdl : 0 ≤ (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by positivity
    rcases hCase with hNice | hLognBound
    · have hPdt_le_m : (Pdt f : ℝ) ≤ (m : ℝ) := by
        have hm_rpow : (m : ℝ) ^ (1 - δ) ≤ (m : ℝ) := by
          calc (m : ℝ) ^ (1 - δ) ≤ (m : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
            _ = (m : ℝ) := Real.rpow_one _
        have h1 : (Pdt f : ℝ) ≤ C * (Pdt f : ℝ) := by nlinarith
        have h2 : C * (Pdt f : ℝ) ≤ C * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by nlinarith
        linarith
      have hParam1 : K_sun_logb * 4 *
          (Real.logb 2 ((max (Pdt f) 1 : ℕ) : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤
          (m : ℝ) ^ (1 - δ) := by
        rw [Nat.max_eq_left hPdt1]
        have hlogd : Real.logb 2 (Pdt f : ℝ) ≤ (Pdt f : ℝ) := logb_nat_le_self hPdt1
        have hsum : Real.logb 2 (Pdt f : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
            3 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by nlinarith
        nlinarith
      have hParam2 : K_sun_logb * (C_nice + 2) * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤
          (m : ℝ) ^ (1 - δ) := by nlinarith
      exact real_lifting_lower_bound_nice hC_nice hm2 hδ0 hδ1 hδm hf hNice hPdt_le_m hParam1 hParam2
    · have hParam : K_sun_logb * 4 *
          (Real.logb 2 (n : ℝ) + 2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤
          (m : ℝ) ^ (1 - δ) := by
        have hlogn0 : 0 ≤ Real.logb 2 (n : ℝ) := by
          linarith [one_le_logb_two_of_two_le hn]
        nlinarith
      exact real_lifting_lower_bound_general hn hm2 hδ0 hδ1 hδm hf hParam

/-- **Theorem 22** (Two-Sided Real Communication Bounds): combines `theorem22_real_lifting` with
the matching simulation upper bounds `P^{rcc}(f ∘ IND_m^n) ≤ P^{dt}(f) · (⌈log₂ m⌉ + 1)` and
`P^{rcc}(f ∘ IND_m^n) ≤ 3 · P^{dt}(f) · log₂ m`. -/
theorem theorem22_real_lifting_both_bounds {C_nice : ℝ} (hC_nice : 0 ≤ C_nice) :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      ∀ {n m : ℕ} {δ : ℝ} {O : Type*} (f : (Fin n → Bool) → O → Prop),
        2 ≤ n → 8 ≤ m → 0 < δ → δ ≤ 1 →
        c₁ / Real.logb 2 (m : ℝ) ≤ δ →
        IsTotalSearch f →
        C * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) →
        (IsNice C_nice f ∨ C * Real.logb 2 (n : ℝ) ≤ (m : ℝ) ^ (1 - δ)) →
        c₂ * δ * Real.logb 2 (m : ℝ) * (Pdt f : ℝ) ≤
          (PrccNat (liftSearch (m := m) f) : ℝ) ∧
        PrccNat (liftSearch (m := m) f) ≤ Pdt f * (Nat.clog 2 m + 1) ∧
        (PrccNat (liftSearch (m := m) f) : ℝ) ≤
          3 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) := by
  obtain ⟨c₁, c₂, C, hc₁, hc₂, hC, hlb⟩ := theorem22_real_lifting hC_nice
  refine ⟨c₁, c₂, C, hc₁, hc₂, hC, fun {n m δ O} f hn hm hδ0 hδ1 hδ_lb hf hPdt hCase => ?_⟩
  exact ⟨hlb f hn hm hδ0 hδ1 hδ_lb hf hPdt hCase, PrccNat_liftSearch_le hf,
    PrccNat_liftSearch_le_three_mul_logb hf (by omega)⟩

/-! ### Section 3: Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- The non-trivial dictator search problem on `Fin n → Bool` (for `n ≥ 1`), returning the Boolean
value of coordinate `0`. -/
@[expose] def dictatorSearch {n : ℕ} (hn : 1 ≤ n) : (Fin n → Bool) → Bool → Prop :=
  fun z b => b = z ⟨0, by omega⟩

/-- The dictator search problem is total. -/
theorem isTotalSearch_dictatorSearch {n : ℕ} (hn : 1 ≤ n) :
    IsTotalSearch (dictatorSearch hn) :=
  fun z => ⟨z ⟨0, by omega⟩, rfl⟩

/-- The dictator search problem has deterministic decision-tree complexity `1`. -/
theorem Pdt_dictatorSearch {n : ℕ} (hn : 1 ≤ n) :
    Pdt (dictatorSearch hn) = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hle : Pdt (dictatorSearch hn) ≤ 1 := by
    let t : Cslib.DecisionTree (Fin n) Bool := .node i₀ (.leaf false) (.leaf true)
    have hsol : SolvesDT t (dictatorSearch hn) := by
      intro z
      change t.eval z = z i₀
      simp only [t, Cslib.DecisionTree.eval_node, Cslib.DecisionTree.eval_leaf]
      cases z i₀ <;> rfl
    have hdep : t.depth = 1 := rfl
    exact hdep ▸ Pdt_le_depth hsol
  have hge : 1 ≤ Pdt (dictatorSearch hn) := by
    by_contra hlt
    have h0 : Pdt (dictatorSearch hn) = 0 := by omega
    obtain ⟨t₀, ht₀, _⟩ := exists_solvesDT_le_n (isTotalSearch_dictatorSearch hn)
    obtain ⟨t, ht, htd⟩ := exists_solvesDT_Pdt ⟨t₀, ht₀⟩
    rw [h0] at htd
    cases t with
    | leaf o =>
      have hf : o = false := ht (fun _ => false)
      have htr : o = true := ht (fun _ => true)
      exact Bool.noConfusion (hf.symm.trans htr)
    | node _ _ _ =>
      simp only [Cslib.DecisionTree.depth_node] at htd
      omega
  omega

/-- The dictator search problem is `0`-nice (and therefore `C`-nice for every `C ≥ 0`). -/
theorem isNice_dictatorSearch {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    IsNice C (dictatorSearch hn) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  intro o ρ ⟨z, hzAgrees, hzSol⟩ ρ' hExt hCert hMin
  have hρ_not_neg : ρ i₀ ≠ some (!o) := by
    intro hneg
    have h1 : z i₀ = !o := hzAgrees i₀ (!o) hneg
    have h2 : o = z i₀ := hzSol
    rw [← h2] at h1
    cases o <;> exact Bool.noConfusion h1
  have hρ_not_pos : ρ i₀ ≠ some o := by
    intro hpos
    have hρ'pos : ρ' i₀ = some o := hExt i₀ o hpos
    let w : Fin n → Bool := fun i => (ρ' i).getD false
    have hwAgrees : Cslib.QueryComplexity.Agrees ρ' w := fun i b hb => by simp [w, hb]
    have hwSol : dictatorSearch hn w o := by
      change o = w i₀
      simp [w, hρ'pos]
    exact hCert w hwAgrees hwSol
  have hρ_none : ρ i₀ = none := by
    cases h : ρ i₀ with
    | none => rfl
    | some b =>
      cases o <;> cases b
      · exact absurd h hρ_not_pos
      · exact absurd h hρ_not_neg
      · exact absurd h hρ_not_neg
      · exact absurd h hρ_not_pos
  let ρ'' : Restriction n := extendRestriction ρ {i₀} (fun _ => !o)
  have hdisj : Disjoint (fixCoords ρ) {i₀} := by
    rw [Finset.disjoint_singleton_right]
    intro hi
    rw [Cslib.QueryComplexity.mem_support, hρ_none] at hi
    exact Bool.noConfusion hi
  have hExt'' : RestrictionExtends ρ ρ'' := restrictionExtends_extendRestriction hdisj _
  have hCert'' : CertifiesNotOutput (dictatorSearch hn) o ρ'' := by
    intro w hwAgrees hwSol
    have hρ''i₀ : ρ'' i₀ = some (!o) := by
      change (if i₀ ∈ ({i₀} : Finset (Fin n)) then some (!o) else ρ i₀) = some (!o)
      simp only [mem_singleton, ↓reduceIte]
    have hwi : w i₀ = !o := hwAgrees i₀ (!o) hρ''i₀
    have h2 : o = w i₀ := hwSol
    rw [← h2] at hwi
    cases o <;> exact Bool.noConfusion hwi
  have hsub : fixCoords ρ'' ∩ freeCoords ρ ⊆ {i₀} := by
    intro i hi
    rw [mem_inter, fixCoords_extendRestriction, mem_union] at hi
    rcases hi.1 with hfix | hsing
    · exact absurd hfix (mem_compl.mp hi.2)
    · exact hsing
  have hcard'' : #(fixCoords ρ'' ∩ freeCoords ρ) ≤ 1 :=
    (card_le_card hsub).trans (by simp)
  have hcard' : (#(fixCoords ρ' ∩ freeCoords ρ) : ℝ) ≤ 1 := by
    exact_mod_cast (hMin ρ'' hExt'' hCert'').trans hcard''
  have hlog_nonneg : 0 ≤ Real.logb 2 (max (Pdt (dictatorSearch hn) : ℝ) 2) :=
    Real.logb_nonneg one_lt_two (le_trans (by norm_num) (le_max_right _ _))
  have hexp_nonneg :
      0 ≤ C * (Pdt (dictatorSearch hn) : ℝ) *
        Real.logb 2 (max (Pdt (dictatorSearch hn) : ℝ) 2) :=
    mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hlog_nonneg
  calc (#(fixCoords ρ' ∩ freeCoords ρ) : ℝ) ≤ 1 := hcard'
    _ = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
    _ ≤ (2 : ℝ) ^ (C * (Pdt (dictatorSearch hn) : ℝ) *
          Real.logb 2 (max (Pdt (dictatorSearch hn) : ℝ) 2)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_nonneg

private theorem exists_sqrt_log_m {A : ℝ} (hA : 0 < A) (c₁ : ℝ) (M_req : ℕ) :
    ∃ m : ℕ, 8 ≤ m ∧ M_req ≤ m ∧
      3 ≤ (1 / 2 : ℝ) * Real.logb 2 (m : ℝ) ∧
      c₁ / Real.logb 2 (m : ℝ) ≤ (1 / 2 : ℝ) ∧
      A * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - (1 / 2 : ℝ)) := by
  let m : ℕ :=
    max (max 8 M_req)
      (max (Nat.ceil ((2 : ℝ) ^ (2 * max 3 c₁)))
           (Nat.ceil ((A / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ))))
  have hm8 : 8 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := by
    linarith [one_le_logb_two_of_two_le (by omega : 2 ≤ m)]
  have hm_2pow : (2 : ℝ) ^ (2 * max 3 c₁) ≤ (m : ℝ) := by
    have hnat : Nat.ceil ((2 : ℝ) ^ (2 * max 3 c₁)) ≤ m :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hm_A : (A / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ) ≤ (m : ℝ) := by
    have hnat : Nat.ceil ((A / ((1 / 4 : ℝ) * Real.log 2)) ^ (4 : ℝ)) ≤ m :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  refine ⟨m, hm8, (le_max_right _ _).trans (le_max_left _ _), ?_, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ (3 / (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (2 * max 3 c₁) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_max_left (3 : ℝ) c₁])
    exact le_mul_logb_of_two_rpow_le (by norm_num) (h1.trans hm_2pow)
  · have h1 : (2 : ℝ) ^ (c₁ / (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (2 * max 3 c₁) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_max_right (3 : ℝ) c₁])
    rw [div_le_iff₀ hlogm_pos]
    linarith [le_mul_logb_of_two_rpow_le (by norm_num : (0 : ℝ) < 1 / 2) (h1.trans hm_2pow)]
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact mul_logb_le_sqrt hA hm0 hm_A

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 9, 10, 18, 19 and
`real_lifting_lower_bound_general`: for every `c₁ : ℝ`, `C > 0`, `ε > 0`, and thresholds
`(N₀, M₀)`, there exist `n ≥ max 2 N₀`, `m ≥ max 8 M₀`, `δ ∈ (0, 1]`, and a genuine non-trivial
total search problem `f` (`dictatorSearch`, with `P^{dt}(f) = 1`) satisfying all hypotheses
simultaneously. -/
theorem joint_witness_basic_and_scaling {c₁ C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (N₀ M₀ : ℕ) :
    ∃ (n m : ℕ) (δ : ℝ) (f : (Fin n → Bool) → Bool → Prop),
      2 ≤ n ∧ N₀ ≤ n ∧ 8 ≤ m ∧ M₀ ≤ m ∧
      0 < δ ∧ δ ≤ 1 ∧
      3 ≤ δ * Real.logb 2 (m : ℝ) ∧
      c₁ / Real.logb 2 (m : ℝ) ≤ δ ∧
      IsTotalSearch f ∧ 1 ≤ Pdt f ∧
      (n : ℝ) ^ (11 / 10 : ℝ) ≤ (m : ℝ) ∧
      (n : ℝ) ^ (1 + ε) ≤ (m : ℝ) ∧
      c₁ * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (m : ℝ) ∧
      C * (n : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) ∧
      (max (Pdt f : ℝ) (Real.logb 2 (n : ℝ))) ^ (1 + ε) ≤ (m : ℝ) ∧
      K_sun_logb * 4 * (Real.logb 2 (n : ℝ) +
        2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) := by
  let n : ℕ := max 2 N₀
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  let A : ℝ := max C (12 * K_sun_logb) * (n : ℝ)
  have hA : 0 < A := mul_pos (lt_of_lt_of_le hC (le_max_left _ _)) (by exact_mod_cast hn1)
  let M_req : ℕ :=
    max M₀ (max (max (Nat.ceil ((n : ℝ) ^ (11 / 10 : ℝ))) (Nat.ceil ((n : ℝ) ^ (1 + ε))))
      (Nat.ceil (c₁ * (n : ℝ) * Real.logb 2 (n : ℝ))))
  obtain ⟨m, hm8, hmReq, h3m, hc1m, hAlog⟩ := exists_sqrt_log_m hA c₁ M_req
  have hm_n1ε : (n : ℝ) ^ (1 + ε) ≤ (m : ℝ) := by
    have hnat : Nat.ceil ((n : ℝ) ^ (1 + ε)) ≤ m :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hmReq))
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  refine ⟨n, m, 1 / 2, dictatorSearch hn1, hn2, le_max_right _ _, hm8,
    (le_max_left _ _).trans hmReq, by norm_num, by norm_num, h3m, hc1m,
    isTotalSearch_dictatorSearch hn1, by rw [Pdt_dictatorSearch hn1], ?_, hm_n1ε, ?_, ?_, ?_, ?_⟩
  · have hnat : Nat.ceil ((n : ℝ) ^ (11 / 10 : ℝ)) ≤ m :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hmReq))
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  · have hnat : Nat.ceil (c₁ * (n : ℝ) * Real.logb 2 (n : ℝ)) ≤ m :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hmReq)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  · have hCA : C * (n : ℝ) ≤ A :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)
    nlinarith
  · rw [Pdt_dictatorSearch hn1, Nat.cast_one]
    have hmax_le : max (1 : ℝ) (Real.logb 2 (n : ℝ)) ≤ (n : ℝ) :=
      max_le (by exact_mod_cast hn1) (logb_nat_le_self hn1)
    have hpow : (max (1 : ℝ) (Real.logb 2 (n : ℝ))) ^ (1 + ε) ≤ (n : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hmax_le (by linarith)
    exact hpow.trans hm_n1ε
  · rw [Pdt_dictatorSearch hn1, Nat.cast_one]
    have h12A : 12 * K_sun_logb * (n : ℝ) ≤ A :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n)
    have hlogn : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := logb_nat_le_self hn1
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsum : Real.logb 2 (n : ℝ) + 2 * 1 * Real.logb 2 (m : ℝ) ≤
        3 * (n : ℝ) * Real.logb 2 (m : ℝ) := by nlinarith
    have hK : 0 < K_sun_logb := K_sun_logb_pos
    nlinarith

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 20, 22 and
`real_lifting_lower_bound_nice`: for every `C_nice ≥ 0`, `C > 0`, `c₁, ε : ℝ`, and `M₀ : ℕ`, there
exist `n ≥ 2`, `m ≥ max 8 M₀`, `δ ∈ (0, 1]`, and a genuine `C_nice`-nice total search problem `f`
(`dictatorSearch`, with `P^{dt}(f) = 1`) satisfying all hypotheses simultaneously. -/
theorem joint_witness_nice_search {C_nice c₁ C ε : ℝ} (hC_nice : 0 ≤ C_nice) (hC : 0 < C)
    (M₀ : ℕ) :
    ∃ (n m : ℕ) (δ : ℝ) (f : (Fin n → Bool) → Bool → Prop),
      2 ≤ n ∧ 8 ≤ m ∧ M₀ ≤ m ∧
      0 < δ ∧ δ ≤ 1 ∧
      3 ≤ δ * Real.logb 2 (m : ℝ) ∧
      c₁ / Real.logb 2 (m : ℝ) ≤ δ ∧
      IsTotalSearch f ∧ IsNice C_nice f ∧ 1 ≤ Pdt f ∧
      (Pdt f : ℝ) ≤ (m : ℝ) ∧
      (Pdt f : ℝ) ^ (1 + ε) ≤ (m : ℝ) ∧
      C * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) ∧
      C * Real.logb 2 (n : ℝ) ≤ (m : ℝ) ^ (1 - δ) ∧
      K_sun_logb * 4 * (Real.logb 2 ((max (Pdt f) 1 : ℕ) : ℝ) +
        2 * (Pdt f : ℝ) * Real.logb 2 (m : ℝ)) ≤ (m : ℝ) ^ (1 - δ) ∧
      K_sun_logb * (C_nice + 2) * (Pdt f : ℝ) * Real.logb 2 (m : ℝ) ≤ (m : ℝ) ^ (1 - δ) := by
  have hn1 : 1 ≤ 2 := by omega
  let A : ℝ := max C (K_sun_logb * max 12 (C_nice + 2))
  have hA : 0 < A := lt_of_lt_of_le hC (le_max_left _ _)
  obtain ⟨m, hm8, hmM₀, h3m, hc1m, hAlog⟩ := exists_sqrt_log_m hA c₁ M₀
  have hCA : C ≤ A := le_max_left _ _
  have hK : 0 < K_sun_logb := K_sun_logb_pos
  refine ⟨2, m, 1 / 2, dictatorSearch hn1, le_rfl, hm8, hmM₀, by norm_num, by norm_num, h3m, hc1m,
    isTotalSearch_dictatorSearch hn1, isNice_dictatorSearch hn1 hC_nice,
    by rw [Pdt_dictatorSearch hn1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Pdt_dictatorSearch hn1, Nat.cast_one]; exact_mod_cast (by omega : 1 ≤ m)
  · rw [Pdt_dictatorSearch hn1, Nat.cast_one, Real.one_rpow]; exact_mod_cast (by omega : 1 ≤ m)
  · rw [Pdt_dictatorSearch hn1, Nat.cast_one, mul_one]; nlinarith
  · rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]; nlinarith
  · rw [Pdt_dictatorSearch hn1]
    simp only [max_self, Nat.cast_one, Real.logb_one, zero_add, mul_one]
    have h8A : 8 * K_sun_logb ≤ A := by
      have h1 : 12 * K_sun_logb ≤ K_sun_logb * max 12 (C_nice + 2) := by
        have := le_max_left (12 : ℝ) (C_nice + 2); nlinarith
      linarith [h1.trans (le_max_right C _)]
    nlinarith
  · rw [Pdt_dictatorSearch hn1, Nat.cast_one, mul_one]
    have hC2A : K_sun_logb * (C_nice + 2) ≤ A := by
      have h1 : K_sun_logb * (C_nice + 2) ≤ K_sun_logb * max 12 (C_nice + 2) := by
        have := le_max_right (12 : ℝ) (C_nice + 2); nlinarith
      exact h1.trans (le_max_right _ _)
    nlinarith

end Papers.lipics_itcs_2022_104
