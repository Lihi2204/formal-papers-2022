module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_38.ArithmeticToACC0Rad
public import Papers.lipics_itcs_2022_38.Mod42Circuit
public import Papers.lipics_itcs_2022_38.CoinProblem
public import Papers.lipics_itcs_2022_38.RestrictExt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Smaller AC⁰[m] Circuits for Symmetric Functions (Theorems 4 and 19)

This module proves the main `AC⁰[m]` circuit upper bounds for arbitrary symmetric Boolean functions
from Sections 1 and 4 of *Smaller ACC0 Circuits for Symmetric Functions*:

* `IsGoodModulus`: a squarefree modulus `m = ∏_{p ∈ Q} p` (`Q` nonempty set of primes) such that
  every prime factor `q ∣ (p - 1)` for `p ∈ Q` also divides `m` (equivalently `p * rad(p - 1) ∣ m`
  for every `p ∈ Q`, e.g., every primorial or `m = 6, 42`).
* **Theorem 19** (`theorem19_ac0_42_symmetric`): for every depth `d ≥ 8` with `d % 6 = 2`, every
  symmetric Boolean function on `n ≥ 1` variables has an `AC⁰[42]` circuit of `extGateCost`-depth
  `≤ d` and size `exp(O_d(n ^ (6 / (13 * (d - 2))) * log (n + 2)))`.
* **Theorem 4** (`theorem4_ac0_good_modulus_symmetric_orRoot` and
  `theorem4_ac0_good_modulus_symmetric`): for every good modulus `m` with `r = #Q` prime factors
  and every depth `d ≥ 4` with `d % 3 = 1`, every symmetric Boolean function on `n ≥ 1` variables
  has an `OR`-rooted `AC⁰[m]` circuit of `extGateCost`-depth `≤ d` and size
  `exp(O_{m, d}(n ^ (3 / ((r + 3) * (d - 1) - 3)) * log (n + 2)))`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Good Moduli -/

/-- A modulus `m` is *good* (with prime-factor set `Q`) if `m` is a nonempty product of distinct
primes `p ∈ Q` such that for every `p ∈ Q` and every prime `q ∣ (p - 1)`, we also have `q ∣ m`. -/
@[expose] def IsGoodModulus (m : ℕ) (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧ (∀ p ∈ Q, p.Prime) ∧ m = ∏ p ∈ Q, p ∧
    ∀ p ∈ Q, ∀ q, q.Prime → q ∣ (p - 1) → q ∣ m

/-- Every good modulus is positive. -/
theorem isGoodModulus_pos {m : ℕ} {Q : Finset ℕ} (h : IsGoodModulus m Q) : 0 < m := by
  rcases h with ⟨_, hQ, rfl, _⟩
  exact Finset.prod_pos fun p hp => (hQ p hp).pos

/-- If a finite family of naturals are pairwise coprime and each divides `n`, then their product
divides `n`. -/
private theorem prod_dvd_of_natCoprime {α : Type*} (s : Finset α) (f : α → ℕ)
    {n : ℕ} (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) : (∏ a ∈ s, f a) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_prod : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    refine hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) ?_
    exact ih (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
      (fun x hx => hdvd x (mem_insert_of_mem hx))

/-- Every prime `p ∈ Q` of a good modulus `m` satisfies `p * natRad (p - 1) ∣ m`. -/
theorem isGoodModulus_prime_mul_rad_dvd {m : ℕ} {Q : Finset ℕ} (h : IsGoodModulus m Q)
    {p : ℕ} (hpQ : p ∈ Q) : p * natRad (p - 1) ∣ m := by
  rcases h with ⟨_, hQ, hm, hcl⟩
  have hp : p.Prime := hQ p hpQ
  have hcop : Nat.Coprime p (natRad (p - 1)) := coprime_prime_natRad_pred hp
  refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
  · rw [hm]; exact Finset.dvd_prod_of_mem _ hpQ
  · rw [natRad_eq]
    refine prod_dvd_of_natCoprime _ id ?_ fun q hq => ?_
    · intro a ha b hb hab
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).2 hab
    · exact hcl p hpQ q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

/-- Every primorial `∏_{p ≤ K, p prime} p` (`K ≥ 2`) is a good modulus. -/
theorem isGoodModulus_primorial {K : ℕ} (hK : 2 ≤ K) :
    IsGoodModulus (∏ p ∈ (Finset.Icc 2 K).filter Nat.Prime, p)
      ((Finset.Icc 2 K).filter Nat.Prime) := by
  refine ⟨⟨2, mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hK⟩, Nat.prime_two⟩⟩,
    fun p hp => (mem_filter.1 hp).2, rfl, fun p hp q hq hqdvd => ?_⟩
  have hp_le : p ≤ K := (mem_Icc.1 (mem_filter.1 hp).1).2
  have hp2 : 2 ≤ p := (mem_filter.1 hp).2.two_le
  have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqdvd
  have hq_mem : q ∈ (Finset.Icc 2 K).filter Nat.Prime :=
    mem_filter.2 ⟨mem_Icc.2 ⟨hq.two_le, by omega⟩, hq⟩
  exact Finset.dvd_prod_of_mem _ hq_mem

/-- `m = 42 = 2 * 3 * 7` is a good modulus. -/
theorem isGoodModulus_42 : IsGoodModulus 42 ({2, 3, 7} : Finset ℕ) := by
  refine ⟨⟨2, by decide⟩, ?_, by decide, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp q hq hqdvd
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · have := Nat.le_of_dvd (by decide : 0 < 2 - 1) hqdvd
      have := hq.two_le; omega
    · have hle := Nat.le_of_dvd (by decide : 0 < 3 - 1) hqdvd
      have hge := hq.two_le
      have : q = 2 := by omega
      subst this; decide
    · have hle := Nat.le_of_dvd (by decide : 0 < 7 - 1) hqdvd
      have hge := hq.two_le
      interval_cases q <;> first | decide | (exfalso; revert hq hqdvd; decide)

/-! ### Shared Analytic and Modular Helpers -/

/-- `log (n + 2) ≥ 1` for all `n ≥ 1`. -/
private theorem log_add_two_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
  have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
  have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he

/-- Padding vector of length `k` with exactly `pad1 ≤ k` leading `true` bits. -/
private def padOnesVec (k pad1 : ℕ) : BitString k :=
  fun t => decide (t.val < pad1)

private theorem weight_padOnesVec {k pad1 : ℕ} (h : pad1 ≤ k) :
    BitString.weight (padOnesVec k pad1) = pad1 := by
  rw [BitString.weight_eq_sum_toNat]
  calc ∑ t : Fin k, (decide (t.val < pad1)).toNat
      = ∑ t ∈ Finset.univ.filter (fun t : Fin k => t.val < pad1), (1 : ℕ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t.val < pad1 <;> simp [ht]
    _ = #(Finset.univ.filter (fun t : Fin k => t.val < pad1)) := by simp
    _ = pad1 := by
        have hbij : #(Finset.univ.filter (fun t : Fin k => t.val < pad1)) =
            #(Finset.univ : Finset (Fin pad1)) := by
          refine Finset.card_bij (fun t ht => ⟨t.val, (mem_filter.1 ht).2⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ hab => Fin.ext (Fin.mk.inj hab))
            (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.isLt h⟩,
              mem_filter.2 ⟨mem_univ _, b.isLt⟩, rfl⟩)
        simpa using hbij

/-- Modular separation: if `0 < M`, `pad1 = (M - i % M) % M`, and `¬ (M ∣ |i - j|)`, then
`M ∣ (i + pad1)` and `¬ (M ∣ (j + pad1))`. -/
private theorem pad_mod_sep {M i j : ℕ} (hM : 0 < M)
    (hndvd : ¬ (M ∣ Int.natAbs ((i : ℤ) - (j : ℤ)))) :
    let pad1 := (M - i % M) % M
    pad1 < M ∧ M ∣ (i + pad1) ∧ ¬ (M ∣ (j + pad1)) := by
  intro pad1
  have hlt : pad1 < M := Nat.mod_lt _ hM
  have hi_dvd : M ∣ (i + pad1) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    dsimp only [pad1]
    rw [Nat.mod_mod]
    by_cases h0 : i % M = 0
    · simp [h0]
    · have hmod_lt : i % M < M := Nat.mod_lt _ hM
      have hsum : i % M + (M - i % M) = M := by omega
      rw [Nat.mod_eq_of_lt (by omega : M - i % M < M), hsum, Nat.mod_self]
  have hj_ndvd : ¬ (M ∣ (j + pad1)) := by
    intro hjdvd
    apply hndvd
    rcases le_or_gt i j with hij | hji
    · have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = j - i := by omega
      rw [habs]
      have hsub : (j + pad1) - (i + pad1) = j - i := by omega
      rw [← hsub]
      exact Nat.dvd_sub hjdvd hi_dvd
    · have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) = i - j := by omega
      rw [habs]
      have hsub : (i + pad1) - (j + pad1) = i - j := by omega
      rw [← hsub]
      exact Nat.dvd_sub hi_dvd hjdvd
  exact ⟨hlt, hi_dvd, hj_ndvd⟩

/-- For `Ω = Unit`, `acceptProb Unit (fun _ => false) = 0` and
`acceptProb Unit (fun _ => true) = 1`. -/
private theorem acceptProb_unit_false : acceptProb Unit (fun _ => false) = 0 := by
  have hle : acceptProb Unit (fun _ => false) ≤ 0 := by
    have h := acceptProb_exists_le_sum (Ω := Unit) (ι := Fin 0) (fun i _ => i.elim0)
    have hfn : (fun _ : Unit => decide (∃ i : Fin 0, (i.elim0 : Bool) = true)) =
        (fun _ => false) := by
      funext _; simp
    simpa [hfn] using h
  exact le_antisymm hle (acceptProb_nonneg _)

private theorem acceptProb_unit_true : acceptProb Unit (fun _ => true) = 1 := by
  have h := one_sub_acceptProb (Ω := Unit) (fun _ => true)
  simp only [Bool.not_true, acceptProb_unit_false] at h
  linarith

/-- Helper: `12 * (n + 2)^3 ≤ exp(7 * log (n + 2))` for `n ≥ 1`. -/
private theorem twelve_mul_cube_le_exp_seven_log {n : ℕ} (hn : 1 ≤ n) :
    (12 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 3) ≤ Real.exp (7 * Real.log ((n + 2 : ℕ) : ℝ)) := by
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hn2_ge3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
  have h12 : (12 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 4 := by
    calc (12 : ℝ) ≤ 3 ^ 4 := by norm_num
      _ ≤ ((n + 2 : ℕ) : ℝ) ^ 4 := by gcongr
  calc (12 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 3)
      ≤ ((n + 2 : ℕ) : ℝ) ^ 4 * ((n + 2 : ℕ) : ℝ) ^ 3 := by gcongr
    _ = ((n + 2 : ℕ) : ℝ) ^ (7 : ℕ) := by ring
    _ = ((n + 2 : ℕ) : ℝ) ^ (7 : ℝ) := (Real.rpow_natCast _ 7).symm
    _ = Real.exp (7 * Real.log ((n + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hn2_pos, mul_comm]

/-! ### Theorem 19: Depth-`d` `AC⁰[42]` Circuits for Symmetric Functions -/

/-- **Theorem 19**: For every depth `d ≥ 8` with `d % 6 = 2`, there is a constant `C > 0`
(depending only on `d`) such that for all `n ≥ 1` and every symmetric Boolean function
`f : BitString n → Bool`, there is an `AC⁰[42]` circuit of `extGateCost`-depth `≤ d` and size
`≤ exp(C * n ^ (6 / (13 * (d - 2))) * log (n + 2))` computing `f`. -/
theorem theorem19_ac0_42_symmetric {d : ℕ} (hd8 : 8 ≤ d) (hmod : d % 6 = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ Ckt : Circuit Unbounded.extSignature n 1,
        (Ckt.size : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ ((6 : ℝ) / (13 * ((d - 2 : ℕ) : ℝ))) *
            Real.log ((n + 2 : ℕ) : ℝ)) ∧
        Ckt.depthWith extGateCost ≤ d ∧
        Ckt.Computes (Unbounded.extInterpretation (modGate 42)) (fun x _ => f x) := by
  let d' : ℕ := d - 2
  have hd'6 : 6 ≤ d' := by omega
  have hd'dvd : 6 ∣ d' := by omega
  obtain ⟨C22, hC22_pos, hT22⟩ := theorem22_ac0_42_mod_m hd'6 hd'dvd
  obtain ⟨C14, hC14_pos, hL14⟩ := lemma14_randomized_coin_problem (d := d - 1) (by omega)
  let Csep : ℝ := max (50000 * C22 + 2) (2 * C14)
  have hCsep_pos : 0 < Csep := by positivity
  refine ⟨Csep + 7, by positivity, fun n hn f hf => ?_⟩
  let E : ℝ := (6 : ℝ) / (13 * ((d - 2 : ℕ) : ℝ))
  have hE_pos : 0 < E := by
    have : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 2 by omega)
    positivity
  have hE_le1 : E ≤ 1 := by
    dsimp only [E]
    have hd2_ge6 : (6 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ d - 2 by omega)
    rw [div_le_one (by positivity)]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := log_add_two_ge_one hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow hn_ge1 hE_pos.le
  let F : ℝ := (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)
  have hF_ge1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
  let S : ℕ := Nat.ceil (Real.exp (Csep * F))
  have hS_ge : Real.exp (Csep * F) ≤ (S : ℝ) := Nat.le_ceil _
  have hS_le : (S : ℝ) ≤ 2 * Real.exp (Csep * F) := by
    have h1 : (1 : ℝ) ≤ Real.exp (Csep * F) := Real.one_le_exp (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (Csep * F)).le]
  -- Apply Theorem 22 at `N = n + 4999 * n` and `α = 7 / 13`.
  let N : ℕ := n + 4999 * n
  have hN_eq : N = 5000 * n := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let α : ℝ := 7 / 13
  have hα_pos : 0 < α := by norm_num
  have hα_le1 : α ≤ 1 := by norm_num
  obtain ⟨gB, base, andLine, hand, hsz22, hdep22, hcomp22⟩ :=
    hT22 α hα_pos hα_le1 N hN1
  let s := Nat.ceil (3 * α * Real.logb 2 (N : ℝ) / 7)
  let t := Nat.ceil (2 * α * Real.logb 3 (N : ℝ) / 7)
  let u := Nat.ceil (2 * α * Real.logb 7 (N : ℝ) / 7)
  let M : ℕ := 2 ^ s * 3 ^ t * 7 ^ u
  have hM_pos : 0 < M := by positivity
  -- Bounds on `M`: `n ^ (7/13) < N ^ (7/13) ≤ M ≤ 42 * N ^ (7/13) ≤ 4999 * n`.
  have hpow_lb : ∀ (q : ℕ) (hq : 1 < q) (c : ℝ), 0 ≤ c →
      (N : ℝ) ^ c ≤ ((q : ℝ) ^ (Nat.ceil (c * Real.logb (q : ℝ) (N : ℝ)) : ℕ)) := by
    intro q hq c hc
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    rw [← Real.rpow_natCast]
    calc (N : ℝ) ^ c
        = ((q : ℝ) ^ Real.logb (q : ℝ) (N : ℝ)) ^ c := by rw [Real.rpow_logb hq0 hq1.ne' hN_pos]
      _ = (q : ℝ) ^ (c * Real.logb (q : ℝ) (N : ℝ)) := by
          rw [← Real.rpow_mul hq0.le, mul_comm]
      _ ≤ (q : ℝ) ^ ((Nat.ceil (c * Real.logb (q : ℝ) (N : ℝ)) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (Nat.le_ceil _)
  have hpow_ub : ∀ (q : ℕ) (hq : 1 < q) (c : ℝ), 0 ≤ c →
      ((q : ℝ) ^ (Nat.ceil (c * Real.logb (q : ℝ) (N : ℝ)) : ℕ)) ≤ (q : ℝ) * (N : ℝ) ^ c := by
    intro q hq c hc
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    have hlog_nn : 0 ≤ c * Real.logb (q : ℝ) (N : ℝ) :=
      mul_nonneg hc (Real.logb_nonneg hq1 (by exact_mod_cast hN1))
    rw [← Real.rpow_natCast]
    calc (q : ℝ) ^ ((Nat.ceil (c * Real.logb (q : ℝ) (N : ℝ)) : ℕ) : ℝ)
        ≤ (q : ℝ) ^ (c * Real.logb (q : ℝ) (N : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le (Nat.ceil_lt_add_one hlog_nn).le
      _ = (q : ℝ) ^ (c * Real.logb (q : ℝ) (N : ℝ)) * (q : ℝ) := by
          rw [Real.rpow_add hq0, Real.rpow_one]
      _ = (q : ℝ) * ((q : ℝ) ^ Real.logb (q : ℝ) (N : ℝ)) ^ c := by
          rw [mul_comm, ← Real.rpow_mul hq0.le, mul_comm c]
      _ = (q : ℝ) * (N : ℝ) ^ c := by rw [Real.rpow_logb hq0 hq1.ne' hN_pos]
  have hs_eq : 3 * α / 7 * Real.logb 2 (N : ℝ) = 3 * α * Real.logb 2 (N : ℝ) / 7 := by ring
  have ht_eq : 2 * α / 7 * Real.logb 3 (N : ℝ) = 2 * α * Real.logb 3 (N : ℝ) / 7 := by ring
  have hu_eq : 2 * α / 7 * Real.logb 7 (N : ℝ) = 2 * α * Real.logb 7 (N : ℝ) / 7 := by ring
  have hM_ge : (n : ℝ) ^ α ≤ (M : ℝ) := by
    have h2 := hpow_lb 2 (by omega) (3 * α / 7) (by positivity)
    have h3 := hpow_lb 3 (by omega) (2 * α / 7) (by positivity)
    have h7 := hpow_lb 7 (by omega) (2 * α / 7) (by positivity)
    simp only [Nat.cast_ofNat] at h2 h3 h7
    rw [hs_eq] at h2; rw [ht_eq] at h3; rw [hu_eq] at h7
    have hmul : (N : ℝ) ^ α ≤ (M : ℝ) := by
      have hexp : 3 * α / 7 + 2 * α / 7 + 2 * α / 7 = α := by ring
      calc (N : ℝ) ^ α
          = (N : ℝ) ^ (3 * α / 7) * (N : ℝ) ^ (2 * α / 7) * (N : ℝ) ^ (2 * α / 7) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, hexp]
        _ ≤ (2 : ℝ) ^ s * (3 : ℝ) ^ t * (7 : ℝ) ^ u := by
            have h2' : (N : ℝ) ^ (3 * α / 7) ≤ (2 : ℝ) ^ s := h2
            have h3' : (N : ℝ) ^ (2 * α / 7) ≤ (3 : ℝ) ^ t := h3
            have h7' : (N : ℝ) ^ (2 * α / 7) ≤ (7 : ℝ) ^ u := h7
            gcongr
        _ = (M : ℝ) := by dsimp only [M]; push_cast; rfl
    exact (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast (show n ≤ N by omega)) hα_pos.le).trans
      hmul
  have hM_le : M ≤ 4999 * n := by
    have h2 := hpow_ub 2 (by omega) (3 * α / 7) (by positivity)
    have h3 := hpow_ub 3 (by omega) (2 * α / 7) (by positivity)
    have h7 := hpow_ub 7 (by omega) (2 * α / 7) (by positivity)
    simp only [Nat.cast_ofNat] at h2 h3 h7
    rw [hs_eq] at h2; rw [ht_eq] at h3; rw [hu_eq] at h7
    have hM_r : (M : ℝ) ≤ 42 * (N : ℝ) ^ α := by
      have hexp : 3 * α / 7 + 2 * α / 7 + 2 * α / 7 = α := by ring
      calc (M : ℝ) = (2 : ℝ) ^ s * (3 : ℝ) ^ t * (7 : ℝ) ^ u := by
            dsimp only [M]; push_cast; rfl
        _ ≤ (2 * (N : ℝ) ^ (3 * α / 7)) * (3 * (N : ℝ) ^ (2 * α / 7)) *
              (7 * (N : ℝ) ^ (2 * α / 7)) := by
            have h2' : (2 : ℝ) ^ s ≤ 2 * (N : ℝ) ^ (3 * α / 7) := h2
            have h3' : (3 : ℝ) ^ t ≤ 3 * (N : ℝ) ^ (2 * α / 7) := h3
            have h7' : (7 : ℝ) ^ u ≤ 7 * (N : ℝ) ^ (2 * α / 7) := h7
            gcongr
        _ = 42 * ((N : ℝ) ^ (3 * α / 7) * (N : ℝ) ^ (2 * α / 7) * (N : ℝ) ^ (2 * α / 7)) := by
            ring
        _ = 42 * (N : ℝ) ^ α := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, hexp]
    have hpow13 : ((M : ℝ)) ^ (13 : ℕ) ≤ ((4999 * n : ℕ) : ℝ) ^ (13 : ℕ) := by
      have hN13 : ((N : ℝ) ^ α) ^ (13 : ℕ) = (N : ℝ) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
          show α * ((13 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num [α], Real.rpow_natCast]
      have hconst : (42 : ℝ) ^ (13 : ℕ) * (5000 : ℝ) ^ (7 : ℕ) ≤ (4999 : ℝ) ^ (13 : ℕ) := by
        norm_num
      have hnpow : (n : ℝ) ^ (7 : ℕ) ≤ (n : ℝ) ^ (13 : ℕ) :=
        pow_le_pow_right₀ hn_ge1 (by omega)
      calc (M : ℝ) ^ (13 : ℕ)
          ≤ (42 * (N : ℝ) ^ α) ^ (13 : ℕ) := by gcongr
        _ = 42 ^ (13 : ℕ) * ((N : ℝ) ^ α) ^ (13 : ℕ) := mul_pow _ _ _
        _ = 42 ^ (13 : ℕ) * (N : ℝ) ^ (7 : ℕ) := by rw [hN13]
        _ = 42 ^ (13 : ℕ) * (5000 * (n : ℝ)) ^ (7 : ℕ) := by
            rw [hN_eq]; push_cast; rfl
        _ = (42 ^ (13 : ℕ) * 5000 ^ (7 : ℕ)) * (n : ℝ) ^ (7 : ℕ) := by rw [mul_pow]; ring
        _ ≤ 4999 ^ (13 : ℕ) * (n : ℝ) ^ (13 : ℕ) := by gcongr
        _ = ((4999 * n : ℕ) : ℝ) ^ (13 : ℕ) := by push_cast; rw [mul_pow]
    have hM_le_r : (M : ℝ) ≤ ((4999 * n : ℕ) : ℝ) := by
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 13 ≠ 0)
      linarith
    exact_mod_cast hM_le_r
  -- Bound `gB + 2 ≤ S`.
  have hgB_le_S : gB + 2 ≤ S := by
    have hexp_eq : 6 * α / (7 * (d' : ℝ)) = E := by
      dsimp only [α, d', E]
      have : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d - 2 ≠ 0 by omega)
      field_simp
    have hNE : (N : ℝ) ^ E ≤ 5000 * (n : ℝ) ^ E := by
      have hNcast : (N : ℝ) = 5000 * (n : ℝ) := by rw [hN_eq]; push_cast; rfl
      rw [hNcast, Real.mul_rpow (by norm_num) hn_pos.le]
      have h5000 : (5000 : ℝ) ^ E ≤ 5000 := by
        calc (5000 : ℝ) ^ E ≤ (5000 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_le1
          _ = 5000 := Real.rpow_one _
      gcongr
    have hlogN : Real.log ((N + 2 : ℕ) : ℝ) ≤ 10 * Real.log ((n + 2 : ℕ) : ℝ) := by
      have hle : ((N + 2 : ℕ) : ℝ) ≤ 5000 * ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show N + 2 ≤ 5000 * (n + 2) by omega)
      have hlog5000 : Real.log 5000 ≤ 9 := by
        have hlt : (5000 : ℝ) ≤ Real.exp 9 := by
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (5000 : ℝ) ≤ (2.7 : ℝ) ^ (9 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (9 : ℕ) := by gcongr
            _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 5000 ≤ Real.log (Real.exp 9) := Real.log_le_log (by norm_num) hlt
          _ = 9 := Real.log_exp 9
      calc Real.log ((N + 2 : ℕ) : ℝ)
          ≤ Real.log (5000 * ((n + 2 : ℕ) : ℝ)) := Real.log_le_log (by positivity) hle
        _ = Real.log 5000 + Real.log ((n + 2 : ℕ) : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
        _ ≤ 9 * Real.log ((n + 2 : ℕ) : ℝ) + Real.log ((n + 2 : ℕ) : ℝ) := by linarith
        _ = 10 * Real.log ((n + 2 : ℕ) : ℝ) := by ring
    have hprod_le : C22 * (N : ℝ) ^ (6 * α / (7 * (d' : ℝ))) * Real.log ((N + 2 : ℕ) : ℝ) ≤
        50000 * C22 * F := by
      rw [hexp_eq]
      dsimp only [F]
      calc C22 * (N : ℝ) ^ E * Real.log ((N + 2 : ℕ) : ℝ)
          ≤ C22 * (5000 * (n : ℝ) ^ E) * (10 * Real.log ((n + 2 : ℕ) : ℝ)) := by gcongr
        _ = 50000 * C22 * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by ring
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (2 * F) := by
      have : (2 : ℝ) ≤ 2 * F := by linarith
      linarith [Real.add_one_le_exp (2 * F)]
    have hle_S : ((gB + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by
      calc ((gB + 2 : ℕ) : ℝ)
          ≤ 2 * ((gB + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ Real.exp (2 * F) * Real.exp (50000 * C22 * F) := by
            refine mul_le_mul h2_le_exp (hsz22.trans (Real.exp_le_exp.2 hprod_le))
              (by positivity) (by positivity)
        _ = Real.exp ((50000 * C22 + 2) * F) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (Csep * F) := Real.exp_le_exp.2 (by
            have : 50000 * C22 + 2 ≤ Csep := le_max_left _ _
            gcongr)
        _ ≤ (S : ℝ) := hS_ge
    exact_mod_cast hle_S
  -- Assemble using `exists_combined_symmetric_circuit`.
  obtain ⟨Ckt, hCsz, hCdep, hCcomp⟩ :=
    exists_combined_symmetric_circuit (d := d) (m := 42) (S :=
      S) hn (by omega) f hf (fun i j hij => by
      let Δ : ℕ := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
      have hΔ1 : 1 ≤ Δ := by dsimp only [Δ]; have := Fin.val_ne_of_ne hij; omega
      by_cases hclose : (Δ : ℝ) < (n : ℝ) ^ α
      · -- Close weights: deterministic modular separator via `restrictExtCircuit_andRoot`.
        have hΔ_lt_M : Δ < M := by
          have : (Δ : ℝ) < (M : ℝ) := lt_of_lt_of_le hclose hM_ge
          exact_mod_cast this
        have hndvd : ¬ (M ∣ Δ) := fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega
        obtain ⟨hpad_lt, hi_dvd, hj_ndvd⟩ := pad_mod_sep hM_pos hndvd
        let pad1 := (M - i.val % M) % M
        let c : BitString (4999 * n) := padOnesVec (4999 * n) pad1
        have hwc : BitString.weight c = pad1 := weight_padOnesVec (le_trans hpad_lt.le hM_le)
        have hdep_wire : (Program.gate base andLine).wireDepthsWith extGateCost
            (.gate (Fin.last gB)) ≤ d - 1 := by
          have h0 := (Circuit.depthWith_le_iff _ _).1 hdep22 0
          exact h0.trans (by omega)
        obtain ⟨gB', base', andLine', hand', hsz', hdep', hev'⟩ :=
          restrictExtCircuit_andRoot (m := 42) hn (by omega : 1 ≤ d - 1) c base andLine hand
            hdep_wire
        refine ⟨Unit, inferInstance, ⟨()⟩, fun _ => gB', fun _ => base', fun _ => andLine',
          fun _ => hand', fun _ => hsz'.trans hgB_le_S, fun _ => hdep', fun x hx => ?_,
          fun x hx => ?_⟩
        · have hev_x : (Program.gate base' andLine').trace
              (Unbounded.extInterpretation (modGate 42)) x (.gate (Fin.last gB')) = true := by
            rw [hev' x]
            have hcomp_x := congrFun (hcomp22 (padBitString x c)) 0
            change _ = true
            rw [show (Program.gate base andLine).trace (Unbounded.extInterpretation (modGate 42))
                (padBitString x c) (.gate (Fin.last gB)) =
                decide (BitString.weight (padBitString x c) % M = 0) from hcomp_x]
            rw [weight_padBitString, hx, hwc, decide_eq_true_iff, ← Nat.dvd_iff_mod_eq_zero]
            exact hi_dvd
          simp only [hev_x, acceptProb_unit_true, sub_self]
          positivity
        · have hev_x : (Program.gate base' andLine').trace
              (Unbounded.extInterpretation (modGate 42)) x (.gate (Fin.last gB')) = false := by
            rw [hev' x]
            have hcomp_x := congrFun (hcomp22 (padBitString x c)) 0
            change _ = false
            rw [show (Program.gate base andLine).trace (Unbounded.extInterpretation (modGate 42))
                (padBitString x c) (.gate (Fin.last gB)) =
                decide (BitString.weight (padBitString x c) % M = 0) from hcomp_x]
            rw [weight_padBitString, hx, hwc, decide_eq_false_iff_not, ← Nat.dvd_iff_mod_eq_zero]
            exact hj_ndvd
          simp only [hev_x, acceptProb_unit_false]
          exact (Real.exp_pos _).le
      · -- Far weights: randomized coin problem (Lemma 14) at depth `d - 1`.
        push Not at hclose
        obtain ⟨Ω, hFint, hNe, gBase, baseP, andLineP, handP, hszP, hdepP, hacc_i, hacc_j⟩ :=
          hL14 hn (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt) (Fin.val_ne_of_ne hij)
        refine ⟨Ω, hFint, hNe, gBase, baseP, andLineP, handP, fun ω => ?_, hdepP,
          fun x hx => hacc_i (modGate 42) x hx, fun x hx => hacc_j (modGate 42) x hx⟩
        have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
        have hndiv : (n : ℝ) / (Δ : ℝ) ≤ (n : ℝ) ^ (1 - α) := by
          rw [div_le_iff₀ hΔ_pos]
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ = (n : ℝ) ^ ((1 - α) + α) := by ring_nf
            _ = (n : ℝ) ^ (1 - α) * (n : ℝ) ^ α := Real.rpow_add hn_pos _ _
            _ ≤ (n : ℝ) ^ (1 - α) * (Δ : ℝ) := by gcongr
        have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < d - 2 by omega)
        have hd2_ge1 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ d - 2 by omega)
        have hexp_inv : (1 : ℝ) / ((d - 1 - 1 : ℕ) : ℝ) = 1 / ((d - 2 : ℕ) : ℝ) := by
          rw [show d - 1 - 1 = d - 2 by omega]
        have hinv_le1 : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hd2_pos]; exact hd2_ge1
        have hterm1 : ((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^
            (1 / ((d - 1 - 1 : ℕ) : ℝ)) ≤ F := by
          rw [hexp_inv, Real.mul_rpow (by positivity) (by positivity)]
          have ha : ((n : ℝ) / (Δ : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ E := by
            calc ((n : ℝ) / (Δ : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ))
                ≤ ((n : ℝ) ^ (1 - α)) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) hndiv (by positivity)
              _ = (n : ℝ) ^ ((1 - α) * (1 / ((d - 2 : ℕ) : ℝ))) :=
                  (Real.rpow_mul hn_pos.le _ _).symm
              _ = (n : ℝ) ^ E := by
                  congr 1; dsimp only [α, E]; field_simp; ring
          have hb : (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)) ≤
              Real.log ((n + 2 : ℕ) : ℝ) := by
            calc (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ))
                ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hlog_ge1 hinv_le1
              _ = Real.log ((n + 2 : ℕ) : ℝ) := Real.rpow_one _
          dsimp only [F]
          exact mul_le_mul ha hb (by positivity) (by positivity)
        have hterm2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ F :=
          le_mul_of_one_le_left (by positivity) hrpow_ge1
        have hsz_r : ((gBase ω + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by
          calc ((gBase ω + 1 : ℕ) : ℝ)
              ≤ Real.exp (C14 * (((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^
                  (1 / ((d - 1 - 1 : ℕ) : ℝ)) + Real.log ((n + 2 : ℕ) : ℝ))) := hszP ω
            _ ≤ Real.exp (2 * C14 * F) := Real.exp_le_exp.2 (by nlinarith)
            _ ≤ Real.exp (Csep * F) := Real.exp_le_exp.2 (by
                have : 2 * C14 ≤ Csep := le_max_right _ _
                gcongr)
            _ ≤ (S : ℝ) := hS_ge
        exact_mod_cast hsz_r)
  refine ⟨Ckt, ?_, hCdep, hCcomp⟩
  -- Final size bound: `2 * n * (n + 1)^2 * S + 2 * n * (n + 1) + 1 ≤ exp((Csep + 7) * F)`.
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (S : ℝ) := (Real.one_le_exp (by positivity)).trans hS_ge
    exact_mod_cast this
  have hpoly : Ckt.size ≤ 6 * (n + 2) ^ 3 * S := by
    have h1 : 2 * n * (n + 1) ^ 2 ≤ 2 * (n + 2) ^ 3 := by nlinarith
    have h2 : 2 * n * (n + 1) + 1 ≤ 4 * (n + 2) ^ 3 * S := by nlinarith
    have h3 : 2 * n * (n + 1) ^ 2 * S ≤ 2 * (n + 2) ^ 3 * S := Nat.mul_le_mul_right S h1
    calc Ckt.size ≤ 2 * n * (n + 1) ^ 2 * S + (2 * n * (n + 1) + 1) := hCsz
      _ ≤ 2 * (n + 2) ^ 3 * S + 4 * (n + 2) ^ 3 * S := Nat.add_le_add h3 h2
      _ = 6 * (n + 2) ^ 3 * S := by ring
  have h7log : Real.exp (7 * Real.log ((n + 2 : ℕ) : ℝ)) ≤ Real.exp (7 * F) :=
    Real.exp_le_exp.2 (by
      have : Real.log ((n + 2 : ℕ) : ℝ) ≤ F := le_mul_of_one_le_left (by positivity) hrpow_ge1
      linarith)
  calc (Ckt.size : ℝ)
      ≤ ((6 * (n + 2) ^ 3 * S : ℕ) : ℝ) := by exact_mod_cast hpoly
    _ = 6 * ((n + 2 : ℕ) : ℝ) ^ 3 * (S : ℝ) := by push_cast; ring
    _ ≤ 6 * ((n + 2 : ℕ) : ℝ) ^ 3 * (2 * Real.exp (Csep * F)) := by gcongr
    _ = (12 * ((n + 2 : ℕ) : ℝ) ^ 3) * Real.exp (Csep * F) := by ring
    _ ≤ Real.exp (7 * F) * Real.exp (Csep * F) :=
        mul_le_mul ((twelve_mul_cube_le_exp_seven_log hn).trans h7log) le_rfl
          (by positivity) (by positivity)
    _ = Real.exp ((Csep + 7) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [F]; ring

/-! ### Theorem 4: Depth-`d` `AC⁰[m]` Circuits for Symmetric Functions (Good Moduli) -/

/-- Size bound helper for the close-weight branch of Theorem 4. -/
private theorem theorem4_close_size_bound {m h n p b S gB' carSz cblSz K21_p K21_max : ℕ}
    {E α C13_p C13_max Csep : ℝ}
    (hm : 1 ≤ m) (hh : 1 ≤ h) (hn : 1 ≤ n) (hp : p.Prime) (hp_le_m : p ≤ m)
    (hE_pos : 0 < E) (hα_div_h : α / (h : ℝ) = E)
    (hC13_p_pos : 0 < C13_p) (hC13_p : C13_p ≤ C13_max)
    (hK21_p : K21_p ≤ K21_max)
    (hpb_le_nα : ((p ^ b : ℕ) : ℝ) ≤ (n : ℝ) ^ α)
    (hCar_sz : (carSz : ℝ) ≤
      ((n + m * n + 2 : ℕ) : ℝ) ^ (C13_p * ((max (p ^ b) 1 : ℕ) : ℝ) ^ (1 / (h : ℝ))))
    (hCbl_sz : cblSz ≤ K21_p * ((carSz + h + 1) * p) ^ (p - 1))
    (hgB'_sz : gB' + 1 ≤ cblSz + 3)
    (hCclose_le : Real.log ((K21_max + 4 : ℕ) : ℝ) +
      (m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
        C13_max * (Real.log ((m + 1 : ℕ) : ℝ) + 1)) + 2 ≤ Csep)
    (hS_ge : Real.exp (Csep * ((n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ))) ≤ (S : ℝ)) :
    gB' + 1 ≤ S := by
  let N : ℕ := n + m * n
  let logM1 : ℝ := Real.log ((m + 1 : ℕ) : ℝ) + 1
  let F : ℝ := (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := log_add_two_ge_one hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow hn_ge1 hE_pos.le
  have hF_ge1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
  have hlogM1_pos : 0 < logM1 := by
    have : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    dsimp only [logM1]; linarith
  have hC13_pos : 0 < C13_max := lt_of_lt_of_le hC13_p_pos hC13_p
  have hpb_ge1 : 1 ≤ p ^ b := Nat.pow_pos hp.pos
  have hpb_pow_le : ((max (p ^ b) 1 : ℕ) : ℝ) ^ (1 / (h : ℝ)) ≤ (n : ℝ) ^ E := by
    rw [max_eq_left hpb_ge1]
    calc ((p ^ b : ℕ) : ℝ) ^ (1 / (h : ℝ))
        ≤ ((n : ℝ) ^ α) ^ (1 / (h : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpb_le_nα (by positivity)
      _ = (n : ℝ) ^ (α * (1 / (h : ℝ))) := (Real.rpow_mul hn_pos.le _ _).symm
      _ = (n : ℝ) ^ E := by rw [← div_eq_mul_one_div, hα_div_h]
  have hlogN : Real.log ((N + 2 : ℕ) : ℝ) ≤ logM1 * Real.log ((n + 2 : ℕ) : ℝ) := by
    have hle : ((N + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n + m * n + 2 ≤ (m + 1) * (n + 2) by nlinarith)
    calc Real.log ((N + 2 : ℕ) : ℝ)
        ≤ Real.log (((m + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log ((m + 1 : ℕ) : ℝ) + Real.log ((n + 2 : ℕ) : ℝ) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log ((m + 1 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) +
            Real.log ((n + 2 : ℕ) : ℝ) := by
          have hlogm1_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
          nlinarith
      _ = logM1 * Real.log ((n + 2 : ℕ) : ℝ) := by dsimp only [logM1]; ring
  have hCar_exp : (carSz : ℝ) ≤ Real.exp (C13_max * logM1 * F) := by
    have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    calc (carSz : ℝ)
        ≤ ((N + 2 : ℕ) : ℝ) ^ (C13_p * ((max (p ^ b) 1 : ℕ) : ℝ) ^ (1 / (h : ℝ))) := hCar_sz
      _ = Real.exp (C13_p * ((max (p ^ b) 1 : ℕ) : ℝ) ^ (1 / (h : ℝ)) *
            Real.log ((N + 2 : ℕ) : ℝ)) := by
          rw [Real.rpow_def_of_pos hN2_pos, mul_comm]
      _ ≤ Real.exp (C13_max * (n : ℝ) ^ E * (logM1 * Real.log ((n + 2 : ℕ) : ℝ))) := by
          refine Real.exp_le_exp.2 ?_
          have hlogN_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ N + 2 by omega))
          have h1 : C13_p * ((max (p ^ b) 1 : ℕ) : ℝ) ^ (1 / (h : ℝ)) ≤
              C13_max * (n : ℝ) ^ E := by gcongr
          exact mul_le_mul h1 hlogN hlogN_nn (by positivity)
      _ = Real.exp (C13_max * logM1 * F) := by congr 1; dsimp only [F]; ring
  have hbase_le : (((carSz + h + 1) * p : ℕ) : ℝ) ≤
      Real.exp ((Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) + C13_max * logM1) * F) := by
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (C13_max * logM1 * F) :=
      Real.one_le_exp (by positivity)
    have hadd_le : ((carSz + h + 1 : ℕ) : ℝ) ≤
        ((h + 2 : ℕ) : ℝ) * Real.exp (C13_max * logM1 * F) := by
      push_cast
      have : (h : ℝ) + 1 ≤ ((h : ℝ) + 1) * Real.exp (C13_max * logM1 * F) :=
        le_mul_of_one_le_right (by positivity) h1_le_exp
      linarith
    have hpm_r : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp_le_m
    have hh2_exp : ((h + 2 : ℕ) : ℝ) ≤ Real.exp (Real.log ((h + 2 : ℕ) : ℝ) * F) := by
      have hlogh : 0 ≤ Real.log ((h + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ h + 2 by omega))
      calc ((h + 2 : ℕ) : ℝ) = Real.exp (Real.log ((h + 2 : ℕ) : ℝ)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log ((h + 2 : ℕ) : ℝ) * F) :=
            Real.exp_le_exp.2 (le_mul_of_one_le_right hlogh hF_ge1)
    have hm_exp : (m : ℝ) ≤ Real.exp (Real.log (m : ℝ) * F) := by
      have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
      calc (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log (m : ℝ) * F) :=
            Real.exp_le_exp.2 (le_mul_of_one_le_right hlogm hF_ge1)
    calc (((carSz + h + 1) * p : ℕ) : ℝ)
        = ((carSz + h + 1 : ℕ) : ℝ) * (p : ℝ) := by push_cast; ring
      _ ≤ (((h + 2 : ℕ) : ℝ) * Real.exp (C13_max * logM1 * F)) * (m : ℝ) := by gcongr
      _ = ((h + 2 : ℕ) : ℝ) * (m : ℝ) * Real.exp (C13_max * logM1 * F) := by ring
      _ ≤ Real.exp (Real.log ((h + 2 : ℕ) : ℝ) * F) * Real.exp (Real.log (m : ℝ) * F) *
            Real.exp (C13_max * logM1 * F) := by gcongr
      _ = Real.exp ((Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) + C13_max * logM1) * F) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpow_le : ((((carSz + h + 1) * p : ℕ) : ℝ)) ^ (p - 1) ≤
      Real.exp ((m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
        C13_max * logM1) * F) := by
    have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show p - 1 ≤ m by omega)
    have hinner_nn : 0 ≤ (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
        C13_max * logM1) * F := by
      have h1 : 0 ≤ Real.log ((h + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ h + 2 by omega))
      have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
      positivity
    calc ((((carSz + h + 1) * p : ℕ) : ℝ)) ^ (p - 1)
        ≤ (Real.exp ((Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
            C13_max * logM1) * F)) ^ (p - 1) := by gcongr
      _ = Real.exp (((p - 1 : ℕ) : ℝ) * ((Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
            C13_max * logM1) * F)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((m : ℝ) * ((Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
            C13_max * logM1) * F)) := Real.exp_le_exp.2 (by gcongr)
      _ = Real.exp ((m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
            C13_max * logM1) * F) := by congr 1; ring
  have hK_le : ((K21_max + 4 : ℕ) : ℝ) ≤ Real.exp (Real.log ((K21_max + 4 : ℕ) : ℝ) * F) := by
    have hlogK : 0 ≤ Real.log ((K21_max + 4 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ K21_max + 4 by omega))
    calc ((K21_max + 4 : ℕ) : ℝ) = Real.exp (Real.log ((K21_max + 4 : ℕ) : ℝ)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log ((K21_max + 4 : ℕ) : ℝ) * F) :=
          Real.exp_le_exp.2 (le_mul_of_one_le_right hlogK hF_ge1)
  have hgB'_nat : gB' + 1 ≤ (K21_max + 4) * ((carSz + h + 1) * p) ^ (p - 1) := by
    have hpow1 : 1 ≤ ((carSz + h + 1) * p) ^ (p - 1) :=
      Nat.pow_pos (Nat.mul_pos (by omega) hp.pos)
    have h1 : cblSz ≤ K21_max * ((carSz + h + 1) * p) ^ (p - 1) :=
      hCbl_sz.trans (Nat.mul_le_mul_right _ hK21_p)
    calc gB' + 1 ≤ cblSz + 3 := hgB'_sz
      _ ≤ K21_max * ((carSz + h + 1) * p) ^ (p - 1) +
            4 * ((carSz + h + 1) * p) ^ (p - 1) := by
          have : 3 ≤ 4 * ((carSz + h + 1) * p) ^ (p - 1) := by omega
          omega
      _ = (K21_max + 4) * ((carSz + h + 1) * p) ^ (p - 1) := by ring
  have hle_S : ((gB' + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by
    calc ((gB' + 1 : ℕ) : ℝ)
        ≤ (((K21_max + 4) * ((carSz + h + 1) * p) ^ (p - 1) : ℕ) : ℝ) := by
          exact_mod_cast hgB'_nat
      _ = ((K21_max + 4 : ℕ) : ℝ) * ((((carSz + h + 1) * p : ℕ) : ℝ)) ^ (p - 1) := by
          push_cast; ring
      _ ≤ Real.exp (Real.log ((K21_max + 4 : ℕ) : ℝ) * F) *
            Real.exp ((m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
              C13_max * logM1) * F) := by gcongr
      _ = Real.exp ((Real.log ((K21_max + 4 : ℕ) : ℝ) +
            (m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
              C13_max * logM1)) * F) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Csep * F) := Real.exp_le_exp.2 (by
          have hle : Real.log ((K21_max + 4 : ℕ) : ℝ) +
              (m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) +
                C13_max * logM1) ≤ Csep := by dsimp only [logM1] at *; linarith
          exact mul_le_mul_of_nonneg_right hle (by positivity))
      _ ≤ (S : ℝ) := hS_ge
  exact_mod_cast hle_S

/-- **Theorem 4 (`OR`-rooted form)**: For every good modulus `m` with prime-factor set `Q`
(`r = #Q ≥ 1`) and every depth `d ≥ 4` with `d % 3 = 1`, there is a constant `C > 0` (depending
only on `m, Q, d`) such that for all `n ≥ 1` and every symmetric Boolean function
`f : BitString n → Bool`, there is an `OR`-rooted `AC⁰[m]` circuit of `extGateCost`-depth `≤ d`
and size `≤ exp(C * n ^ (3 / ((r + 3) * (d - 1) - 3)) * log (n + 2))` computing `f`. -/
theorem theorem4_ac0_good_modulus_symmetric_orRoot {m : ℕ} {Q : Finset ℕ}
    (hgood : IsGoodModulus m Q) {d : ℕ} (hd4 : 4 ≤ d) (hmod : d % 3 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ (gMid : ℕ) (Pmid : Program Unbounded.extSignature n gMid)
        (topOrLine : Line Unbounded.extSignature n gMid),
        (∃ ar, topOrLine.op = .ac (.or ar)) ∧
        ((gMid + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ ((3 : ℝ) / (((#Q + 3) * (d - 1) - 3 : ℕ) : ℝ)) *
            Real.log ((n + 2 : ℕ) : ℝ)) ∧
        (Program.gate Pmid topOrLine).wireDepthsWith extGateCost (.gate (Fin.last gMid)) ≤ d ∧
        ∀ x : BitString n,
          (Program.gate Pmid topOrLine).trace (Unbounded.extInterpretation (modGate m)) x
            (.gate (Fin.last gMid)) = f x := by
  let r : ℕ := #Q
  have hr1 : 1 ≤ r := Finset.Nonempty.card_pos hgood.1
  have hm_pos : 0 < m := isGoodModulus_pos hgood
  have hm_ge2 : 2 ≤ m := by
    obtain ⟨p0, hp0⟩ := hgood.1
    have hp0_dvd : p0 ∣ m := by rw [hgood.2.2.1]; exact Finset.dvd_prod_of_mem _ hp0
    exact (hgood.2.1 p0 hp0).two_le.trans (Nat.le_of_dvd hm_pos hp0_dvd)
  let h : ℕ := (d - 1) / 3
  have hh1 : 1 ≤ h := by omega
  have h3h : 3 * h = d - 1 := by omega
  have hdenom_pos : 0 < (r + 3) * (d - 1) - 3 := by
    have : 4 * 3 ≤ (r + 3) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  -- Collect per-prime constants from Lemma 13 and Lemma 21 over the finite set `Q`.
  have hL13_all : ∀ p ∈ Q, ∃ C13 : ℝ, 0 < C13 ∧ ∀ (N i : ℕ),
      ∃ Ckt : AltArithCircuit p N h,
        (Ckt.size : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ (C13 * ((max i 1 : ℕ) : ℝ) ^ (1 / (h : ℝ))) ∧
        ∀ x : Fin N → ZMod p,
          Ckt.eval x = MvPolynomial.eval x (MvPolynomial.esymm (Fin N) (ZMod p) i) :=
    fun p hp => lemma13_esymm_arithmetic_circuit p (hgood.2.1 p hp) h hh1
  have hL21_all : ∀ p ∈ Q, ∃ K21 : ℕ, 0 < K21 ∧
      ∀ {N h' M : ℕ} (_hN : 1 ≤ N) (_hh' : 1 ≤ h') (_hM : 0 < M)
        (_hdvd : p * natRad (p - 1) ∣ M) (C : AltArithCircuit p N h'),
        ∃ (C' : Circuit Unbounded.extSignature N 1),
          C'.size ≤ K21 * ((C.size + h' + 1) * p) ^ (p - 1) ∧
          C'.depthWith extGateCost ≤ 3 * h' - 1 ∧
          C'.Computes (Unbounded.extInterpretation (modGate M))
            (fun x _ => decide (C.evalBool x ≠ 0)) :=
    fun p hp => lemma21_arithmetic_to_ac0mod_rad_scaled (hgood.2.1 p hp)
  classical
  obtain ⟨C13_max, hC13_pos, hC13_ge⟩ :
      ∃ C13_max : ℝ, 0 < C13_max ∧
        ∀ p (hp : p ∈ Q), Classical.choose (hL13_all p hp) ≤ C13_max := by
    refine ⟨1 + ∑ p ∈ Q, if hp : p ∈ Q then Classical.choose (hL13_all p hp) else 0, ?_, ?_⟩
    · have hsum_nn : 0 ≤ ∑ p ∈ Q, if hp : p ∈ Q then Classical.choose (hL13_all p hp) else 0 :=
        Finset.sum_nonneg fun q hq => by
          simp only [hq, ↓reduceDIte]
          exact (Classical.choose_spec (hL13_all q hq)).1.le
      linarith
    · intro p hp
      have hnonneg : ∀ q ∈ Q, 0 ≤ (if hq : q ∈ Q then Classical.choose (hL13_all q hq) else 0) := by
        intro q hq
        simp only [hq, ↓reduceDIte]
        exact (Classical.choose_spec (hL13_all q hq)).1.le
      have hmem : (if hp' : p ∈ Q then Classical.choose (hL13_all p hp') else 0) ≤
          ∑ q ∈ Q, if hq : q ∈ Q then Classical.choose (hL13_all q hq) else 0 :=
        Finset.single_le_sum hnonneg hp
      simp only [hp, ↓reduceDIte] at hmem
      linarith
  obtain ⟨K21_max, hK21_ge⟩ :
      ∃ K21_max : ℕ, ∀ p (hp : p ∈ Q), Classical.choose (hL21_all p hp) ≤ K21_max := by
    refine ⟨1 + ∑ p ∈ Q, if hp : p ∈ Q then Classical.choose (hL21_all p hp) else 0, fun p hp => ?_⟩
    have hmem : (if hp' : p ∈ Q then Classical.choose (hL21_all p hp') else 0) ≤
        ∑ q ∈ Q, if hq : q ∈ Q then Classical.choose (hL21_all q hq) else 0 :=
      Finset.single_le_sum
        (f := fun q => if hq : q ∈ Q then Classical.choose (hL21_all q hq) else 0)
        (fun _ _ => Nat.zero_le _) hp
    simp only [hp, ↓reduceDIte] at hmem
    omega
  obtain ⟨C14, hC14_pos, hL14⟩ := lemma14_randomized_coin_problem (d := d - 1) (by omega)
  let logM1 : ℝ := Real.log ((m + 1 : ℕ) : ℝ) + 1
  have hlogM1_pos : 0 < logM1 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    have := Real.log_nonneg this
    dsimp only [logM1]; linarith
  let Cclose : ℝ :=
    Real.log ((K21_max + 4 : ℕ) : ℝ) +
      (m : ℝ) * (Real.log ((h + 2 : ℕ) : ℝ) + Real.log (m : ℝ) + C13_max * logM1) + 2
  have hCclose_pos : 0 < Cclose := by
    have h1 : 0 ≤ Real.log ((K21_max + 4 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ K21_max + 4 by omega))
    have h2 : 0 ≤ Real.log ((h + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ h + 2 by omega))
    have h3 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    dsimp only [Cclose]; positivity
  let Csep : ℝ := max Cclose (2 * C14)
  have hCsep_pos : 0 < Csep := by positivity
  refine ⟨Csep + 7, by positivity, fun n hn f hf => ?_⟩
  let E : ℝ := (3 : ℝ) / (((r + 3) * (d - 1) - 3 : ℕ) : ℝ)
  let α : ℝ := ((d - 1 : ℕ) : ℝ) / (((r + 3) * (d - 1) - 3 : ℕ) : ℝ)
  have hdenom_r : (((r + 3) * (d - 1) - 3 : ℕ) : ℝ) =
      (r : ℝ) * ((d - 1 : ℕ) : ℝ) + 3 * ((d - 2 : ℕ) : ℝ) := by
    have hnat : (r + 3) * (d - 1) - 3 = r * (d - 1) + 3 * (d - 2) := by
      rw [Nat.add_mul, Nat.add_sub_assoc (by omega : 3 ≤ 3 * (d - 1))]
      congr 1; omega
    rw [hnat]; push_cast; ring
  have hdenom_pos_r : (0 : ℝ) < (((r + 3) * (d - 1) - 3 : ℕ) : ℝ) := by
    exact_mod_cast hdenom_pos
  have hE_pos : 0 < E := div_pos (by norm_num) hdenom_pos_r
  have hα_pos : 0 < α := div_pos (by exact_mod_cast (show 0 < d - 1 by omega)) hdenom_pos_r
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hdenom_pos_r]
    exact_mod_cast (show d - 1 ≤ (r + 3) * (d - 1) - 3 by
      have : 4 * (d - 1) ≤ (r + 3) * (d - 1) := Nat.mul_le_mul_right _ (by omega)
      omega)
  have hα_div_h : α / (h : ℝ) = E := by
    dsimp only [α, E]
    have hh_r : (3 : ℝ) * (h : ℝ) = ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h3h
    have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
    rw [div_div, ← hh_r]
    field_simp
  have h1_sub_αr : (1 - α * (r : ℝ)) / ((d - 2 : ℕ) : ℝ) = E := by
    dsimp only [α, E]
    have hd2_ne : ((d - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show d - 2 ≠ 0 by omega)
    have hdn_ne : (((r + 3) * (d - 1) - 3 : ℕ) : ℝ) ≠ 0 := hdenom_pos_r.ne'
    field_simp
    linarith [hdenom_r]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := log_add_two_ge_one hn
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow hn_ge1 hE_pos.le
  let F : ℝ := (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)
  have hF_ge1 : 1 ≤ F := one_le_mul_of_one_le_of_one_le hrpow_ge1 hlog_ge1
  let S : ℕ := Nat.ceil (Real.exp (Csep * F))
  have hS_ge : Real.exp (Csep * F) ≤ (S : ℝ) := Nat.le_ceil _
  have hS_le : (S : ℝ) ≤ 2 * Real.exp (Csep * F) := by
    have h1 : (1 : ℝ) ≤ Real.exp (Csep * F) := Real.one_le_exp (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (Csep * F)).le]
  -- For each `p ∈ Q`, choose exponent `sp p := ⌈α * log_p n⌉`.
  let sp (p : ℕ) : ℕ := Nat.ceil (α * Real.logb (p : ℝ) (n : ℝ))
  let M : ℕ := ∏ p ∈ Q, p ^ sp p
  have hM_ge : (n : ℝ) ^ (α * (r : ℝ)) ≤ (M : ℝ) := by
    have hle_each : ∀ p ∈ Q, (n : ℝ) ^ α ≤ (p : ℝ) ^ sp p := by
      intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hgood.2.1 p hp).one_lt
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      rw [← Real.rpow_natCast]
      calc (n : ℝ) ^ α
          = ((p : ℝ) ^ Real.logb (p : ℝ) (n : ℝ)) ^ α := by
            rw [Real.rpow_logb hp0 hp1.ne' hn_pos]
        _ = (p : ℝ) ^ (α * Real.logb (p : ℝ) (n : ℝ)) := by
            rw [← Real.rpow_mul hp0.le, mul_comm]
        _ ≤ (p : ℝ) ^ ((sp p : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1.le (Nat.le_ceil _)
    have hprod_ge : ∀ T : Finset ℕ, (∀ p ∈ T, (n : ℝ) ^ α ≤ (p : ℝ) ^ sp p) →
        ∏ _p ∈ T, (n : ℝ) ^ α ≤ ∏ p ∈ T, ((p : ℝ) ^ sp p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hT
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hT a (mem_insert_self a T))
          (ih fun p hp => hT p (mem_insert_of_mem hp))
          (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hn_pos.le α)
          (by positivity)
    calc (n : ℝ) ^ (α * (r : ℝ))
        = ((n : ℝ) ^ α) ^ (r : ℝ) := Real.rpow_mul hn_pos.le α (r : ℝ)
      _ = ((n : ℝ) ^ α) ^ r := Real.rpow_natCast _ r
      _ = ∏ _p ∈ Q, (n : ℝ) ^ α := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ Q, ((p : ℝ) ^ sp p) := hprod_ge Q hle_each
      _ = (M : ℝ) := by dsimp only [M]; push_cast; rfl
  -- Assemble using `exists_combined_symmetric_circuit_orRoot`.
  obtain ⟨gMid, Pmid, topOrLine, hor, hsz_comb, hdep_comb, hev_comb⟩ :=
    exists_combined_symmetric_circuit_orRoot (d := d) (m := m) (S := S) hn (by omega) f hf
      (fun i j hij => by
        let Δ : ℕ := Int.natAbs ((i.val : ℤ) - (j.val : ℤ))
        have hΔ1 : 1 ≤ Δ := by dsimp only [Δ]; have := Fin.val_ne_of_ne hij; omega
        by_cases hclose : (Δ : ℝ) < (n : ℝ) ^ (α * (r : ℝ))
        · -- Close weights: find `p ∈ Q` with `¬ (p ^ sp p ∣ Δ)`.
          have hΔ_lt_M : Δ < M := by
            have : (Δ : ℝ) < (M : ℝ) := lt_of_lt_of_le hclose hM_ge
            exact_mod_cast this
          have hM_ndvd : ¬ (M ∣ Δ) := fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega
          have hex_p : ∃ p ∈ Q, ¬ (p ^ sp p ∣ Δ) := by
            by_contra hall
            push Not at hall
            apply hM_ndvd
            dsimp only [M]
            refine prod_dvd_of_natCoprime Q (fun p => p ^ sp p) ?_ hall
            intro a ha b hb hab
            exact ((Nat.coprime_primes (hgood.2.1 a ha) (hgood.2.1 b hb)).2 hab).pow _ _
          obtain ⟨p, hpQ, hp_ndvd⟩ := hex_p
          have hp : p.Prime := hgood.2.1 p hpQ
          have hp_le_m : p ≤ m := by
            have hdvd : p ∣ m := by rw [hgood.2.2.1]; exact Finset.dvd_prod_of_mem _ hpQ
            exact Nat.le_of_dvd hm_pos hdvd
          have hp1_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
          have hp0_r : (0 : ℝ) < (p : ℝ) := by linarith
          have hp_pow_le : p ^ sp p ≤ m * n := by
            have hlog_nn : 0 ≤ α * Real.logb (p : ℝ) (n : ℝ) :=
              mul_nonneg hα_pos.le (Real.logb_nonneg hp1_r hn_ge1)
            have hr_le : ((p ^ sp p : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast]
              calc (p : ℝ) ^ ((sp p : ℕ) : ℝ)
                  ≤ (p : ℝ) ^ (α * Real.logb (p : ℝ) (n : ℝ) + 1) :=
                    Real.rpow_le_rpow_of_exponent_le hp1_r.le (Nat.ceil_lt_add_one hlog_nn).le
                _ = (p : ℝ) ^ (α * Real.logb (p : ℝ) (n : ℝ)) * (p : ℝ) := by
                    rw [Real.rpow_add hp0_r, Real.rpow_one]
                _ = (p : ℝ) * ((p : ℝ) ^ Real.logb (p : ℝ) (n : ℝ)) ^ α := by
                    rw [mul_comm, ← Real.rpow_mul hp0_r.le, mul_comm α]
                _ = (p : ℝ) * (n : ℝ) ^ α := by rw [Real.rpow_logb hp0_r hp1_r.ne' hn_pos]
                _ ≤ (m : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
                    have hpm : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hp_le_m
                    have hnα : (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_le1
                    gcongr
                _ = ((m * n : ℕ) : ℝ) := by rw [Real.rpow_one]; push_cast; rfl
            exact_mod_cast hr_le
          obtain ⟨hpad_lt, hi_dvd, hj_ndvd⟩ := pad_mod_sep (Nat.pow_pos hp.pos) hp_ndvd
          let pad1 := (p ^ sp p - i.val % p ^ sp p) % p ^ sp p
          let c : BitString (m * n) := padOnesVec (m * n) pad1
          have hwc : BitString.weight c = pad1 := weight_padOnesVec (le_trans hpad_lt.le hp_pow_le)
          -- Extract a base-`p` digit `b < sp p` distinguishing `i + pad1` from `j + pad1`.
          have hi_digs := (prime_pow_dvd_iff_digits_zero hp (sp p) (i.val + pad1)).1 hi_dvd
          have hex_b : ∃ b < sp p, ((j.val + pad1) / p ^ b) % p ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hj_ndvd ((prime_pow_dvd_iff_digits_zero hp (sp p) (j.val + pad1)).2 hall)
          obtain ⟨b, hb_lt, hb_j⟩ := hex_b
          have hb_i : ((i.val + pad1) / p ^ b) % p = 0 := hi_digs b hb_lt
          -- Note `p ^ b ≤ n ^ α` since `b < sp p = ⌈α * log_p n⌉`!
          have hpb_le_nα : ((p ^ b : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
            have hb_real : (b : ℝ) < α * Real.logb (p : ℝ) (n : ℝ) := Nat.lt_ceil.1 hb_lt
            rw [Nat.cast_pow, ← Real.rpow_natCast]
            calc (p : ℝ) ^ (b : ℝ)
                ≤ (p : ℝ) ^ (α * Real.logb (p : ℝ) (n : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hp1_r.le hb_real.le
              _ = ((p : ℝ) ^ Real.logb (p : ℝ) (n : ℝ)) ^ α := by
                  rw [← Real.rpow_mul hp0_r.le, mul_comm]
              _ = (n : ℝ) ^ α := by rw [Real.rpow_logb hp0_r hp1_r.ne' hn_pos]
          -- Build arithmetic circuit for `e_{p^b}` on `N = n + m * n` inputs via Lemma 13.
          let N : ℕ := n + m * n
          obtain ⟨C_ar, hCar_sz, hCar_ev⟩ :=
            (Classical.choose_spec (hL13_all p hpQ)).2 N (p ^ b)
          -- Translate to `AC⁰[m]` via Lemma 21 (`depth ≤ 3 * h - 1 = d - 2`).
          obtain ⟨C_bl, hCbl_sz, hCbl_dep, hCbl_comp⟩ :=
            (Classical.choose_spec (hL21_all p hpQ)).2 (by omega : 1 ≤ N) hh1 hm_pos
              (isGoodModulus_prime_mul_rad_dvd hgood hpQ) C_ar
          -- Negate output with depth-0 `NOT` gate so weight `i` evaluates to `true`.
          let notLine : Line Unbounded.extSignature N C_bl.size :=
            ⟨.ac .not, fun _ => C_bl.outputs 0⟩
          let C_neg : Circuit Unbounded.extSignature N 1 :=
            { size := C_bl.size + 1, program := Program.gate C_bl.program notLine,
              outputs := fun _ => Wire.gate (Fin.last _) }
          have hCneg_dep : C_neg.depthWith extGateCost ≤ d - 2 := by
            rw [Circuit.depthWith_le_iff]
            intro _
            simp only [C_neg, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
            refine (line_depthWith_le _ _ (3 * h - 1) fun _ => ?_).trans
              (by simp [notLine]; omega)
            exact (C_bl.wireDepthsWith_outputs_le_depthWith extGateCost 0).trans hCbl_dep
          -- Restrict last `m * n` inputs to `c` and wrap in `AND` gate (`depth ≤ d - 1`).
          obtain ⟨gB', base', andLine', hand', hsz', hdep', hev'⟩ :=
            restrictExtCircuit_wrapAnd (m := m) hn c C_neg hCneg_dep
          -- Bound `gB' + 1 ≤ S`.
          have hgB'_le_S : gB' + 1 ≤ S :=
            theorem4_close_size_bound (by omega) hh1 hn hp hp_le_m hE_pos hα_div_h
              (Classical.choose_spec (hL13_all p hpQ)).1 (hC13_ge p hpQ) (hK21_ge p hpQ)
              hpb_le_nα hCar_sz hCbl_sz (by simpa [C_neg, Circuit.size] using hsz')
              (le_max_left Cclose (2 * C14)) hS_ge
          -- Evaluation formula for the restricted circuit.
          have heval_eq : ∀ x : BitString n,
              (Program.gate base' andLine').trace (Unbounded.extInterpretation (modGate m)) x
                (.gate (Fin.last gB')) =
              decide (((BitString.weight x + pad1) / p ^ b) % p = 0) := by
            intro x
            rw [hev' x]
            simp only [C_neg, circuit_eval_apply, Program.trace_gateWire,
              Program.gateFunction, Program.eval_gate_last, Line.eval, notLine,
              Unbounded.extInterpretation_ac, Unbounded.interpretation_not]
            have hcomp_x := congrFun (hCbl_comp (padBitString x c)) 0
            change (!(C_bl.eval (Unbounded.extInterpretation (modGate m)) (padBitString x c) 0)) = _
            rw [hcomp_x, ← decide_not]
            simp only [not_ne_iff]
            have hCar_x : C_ar.evalBool (padBitString x c) =
                (((BitString.weight x + pad1) / p ^ b) % p : ZMod p) := by
              rw [AltArithCircuit.evalBool_eq, hCar_ev, lemma12_esymm_prime_pow hp,
                weight_padBitString, hwc]
            rw [hCar_x]
            have : Fact p.Prime := ⟨hp⟩
            have hmod_lt : ((BitString.weight x + pad1) / p ^ b) % p < p := Nat.mod_lt _ hp.pos
            rw [decide_eq_decide, ZMod.natCast_eq_zero_iff]
            exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd hmod_lt, fun h0 => h0 ▸ dvd_zero p⟩
          refine ⟨Unit, inferInstance, ⟨()⟩, fun _ => gB', fun _ => base', fun _ => andLine',
            fun _ => hand', fun _ => hgB'_le_S, fun _ => hdep'.trans (by omega),
            fun x hx => ?_, fun x hx => ?_⟩
          · have htr : (Program.gate base' andLine').trace
                (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last gB')) = true := by
              rw [heval_eq x, hx, decide_eq_true_iff]; exact hb_i
            simp only [htr, acceptProb_unit_true, sub_self]; positivity
          · have htr : (Program.gate base' andLine').trace
                (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last gB')) = false := by
              rw [heval_eq x, hx, decide_eq_false_iff_not]; exact hb_j
            simp only [htr, acceptProb_unit_false]; exact (Real.exp_pos _).le
        · -- Far weights: randomized coin problem (Lemma 14) at depth `d - 1`.
          push Not at hclose
          obtain ⟨Ω, hFint, hNe, gBase, baseP, andLineP, handP, hszP, hdepP, hacc_i, hacc_j⟩ :=
            hL14 hn (Nat.lt_succ_iff.1 i.isLt) (Nat.lt_succ_iff.1 j.isLt) (Fin.val_ne_of_ne hij)
          refine ⟨Ω, hFint, hNe, gBase, baseP, andLineP, handP, fun ω => ?_, hdepP,
            fun x hx => hacc_i (modGate m) x hx, fun x hx => hacc_j (modGate m) x hx⟩
          have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (show 0 < Δ by omega)
          have hndiv : (n : ℝ) / (Δ : ℝ) ≤ (n : ℝ) ^ (1 - α * (r : ℝ)) := by
            rw [div_le_iff₀ hΔ_pos]
            calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ = (n : ℝ) ^ ((1 - α * (r : ℝ)) + α * (r : ℝ)) := by ring_nf
              _ = (n : ℝ) ^ (1 - α * (r : ℝ)) * (n : ℝ) ^ (α * (r : ℝ)) :=
                  Real.rpow_add hn_pos _ _
              _ ≤ (n : ℝ) ^ (1 - α * (r : ℝ)) * (Δ : ℝ) := by gcongr
          have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < d - 2 by omega)
          have hd2_ge1 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ d - 2 by omega)
          have hexp_inv : (1 : ℝ) / ((d - 1 - 1 : ℕ) : ℝ) = 1 / ((d - 2 : ℕ) : ℝ) := by
            rw [show d - 1 - 1 = d - 2 by omega]
          have hinv_le1 : (1 : ℝ) / ((d - 2 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one hd2_pos]; exact hd2_ge1
          have hterm1 : ((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^
              (1 / ((d - 1 - 1 : ℕ) : ℝ)) ≤ F := by
            rw [hexp_inv, Real.mul_rpow (by positivity) (by positivity)]
            have ha : ((n : ℝ) / (Δ : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ E := by
              calc ((n : ℝ) / (Δ : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ))
                  ≤ ((n : ℝ) ^ (1 - α * (r : ℝ))) ^ (1 / ((d - 2 : ℕ) : ℝ)) :=
                    Real.rpow_le_rpow (by positivity) hndiv (by positivity)
                _ = (n : ℝ) ^ ((1 - α * (r : ℝ)) * (1 / ((d - 2 : ℕ) : ℝ))) :=
                    (Real.rpow_mul hn_pos.le _ _).symm
                _ = (n : ℝ) ^ E := by rw [← div_eq_mul_one_div, h1_sub_αr]
            have hb : (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ)) ≤
                Real.log ((n + 2 : ℕ) : ℝ) := by
              calc (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 / ((d - 2 : ℕ) : ℝ))
                  ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hlog_ge1 hinv_le1
                _ = Real.log ((n + 2 : ℕ) : ℝ) := Real.rpow_one _
            dsimp only [F]
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have hterm2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ F :=
            le_mul_of_one_le_left (by positivity) hrpow_ge1
          have hsz_r : ((gBase ω + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by
            calc ((gBase ω + 1 : ℕ) : ℝ)
                ≤ Real.exp (C14 * (((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^
                    (1 / ((d - 1 - 1 : ℕ) : ℝ)) + Real.log ((n + 2 : ℕ) : ℝ))) := hszP ω
              _ ≤ Real.exp (2 * C14 * F) := Real.exp_le_exp.2 (by nlinarith)
              _ ≤ Real.exp (Csep * F) := Real.exp_le_exp.2 (by
                  have : 2 * C14 ≤ Csep := le_max_right _ _
                  gcongr)
              _ ≤ (S : ℝ) := hS_ge
          exact_mod_cast hsz_r)
  refine ⟨gMid, Pmid, topOrLine, hor, ?_, hdep_comb, hev_comb⟩
  -- Final size bound.
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ (S : ℝ) := (Real.one_le_exp (by positivity)).trans hS_ge
    exact_mod_cast this
  have hpoly : gMid + 1 ≤ 6 * (n + 2) ^ 3 * S := by
    have h1 : 2 * n * (n + 1) ^ 2 ≤ 2 * (n + 2) ^ 3 := by nlinarith
    have h2 : 2 * n * (n + 1) + 1 ≤ 4 * (n + 2) ^ 3 * S := by nlinarith
    have h3 : 2 * n * (n + 1) ^ 2 * S ≤ 2 * (n + 2) ^ 3 * S := Nat.mul_le_mul_right S h1
    calc gMid + 1 ≤ 2 * n * (n + 1) ^ 2 * S + (2 * n * (n + 1) + 1) := hsz_comb
      _ ≤ 2 * (n + 2) ^ 3 * S + 4 * (n + 2) ^ 3 * S := Nat.add_le_add h3 h2
      _ = 6 * (n + 2) ^ 3 * S := by ring
  have h7log : Real.exp (7 * Real.log ((n + 2 : ℕ) : ℝ)) ≤ Real.exp (7 * F) :=
    Real.exp_le_exp.2 (by
      have : Real.log ((n + 2 : ℕ) : ℝ) ≤ F := le_mul_of_one_le_left (by positivity) hrpow_ge1
      linarith)
  calc ((gMid + 1 : ℕ) : ℝ)
      ≤ ((6 * (n + 2) ^ 3 * S : ℕ) : ℝ) := by exact_mod_cast hpoly
    _ = 6 * ((n + 2 : ℕ) : ℝ) ^ 3 * (S : ℝ) := by push_cast; ring
    _ ≤ 6 * ((n + 2 : ℕ) : ℝ) ^ 3 * (2 * Real.exp (Csep * F)) := by gcongr
    _ = (12 * ((n + 2 : ℕ) : ℝ) ^ 3) * Real.exp (Csep * F) := by ring
    _ ≤ Real.exp (7 * F) * Real.exp (Csep * F) :=
        mul_le_mul ((twelve_mul_cube_le_exp_seven_log hn).trans h7log) le_rfl
          (by positivity) (by positivity)
    _ = Real.exp ((Csep + 7) * (n : ℝ) ^ E * Real.log ((n + 2 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [F]; ring

/-- **Theorem 4**: For every good modulus `m` with prime-factor set `Q` (`r = #Q ≥ 1`) and every
depth `d ≥ 4` with `d % 3 = 1`, there is a constant `C > 0` (depending only on `m, Q, d`) such
that for all `n ≥ 1` and every symmetric Boolean function `f : BitString n → Bool`, there is an
`AC⁰[m]` circuit of `extGateCost`-depth `≤ d` and size
`≤ exp(C * n ^ (3 / ((r + 3) * (d - 1) - 3)) * log (n + 2))` computing `f`. -/
theorem theorem4_ac0_good_modulus_symmetric {m : ℕ} {Q : Finset ℕ}
    (hgood : IsGoodModulus m Q) {d : ℕ} (hd4 : 4 ≤ d) (hmod : d % 3 = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ Ckt : Circuit Unbounded.extSignature n 1,
        (Ckt.size : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ ((3 : ℝ) / (((#Q + 3) * (d - 1) - 3 : ℕ) : ℝ)) *
            Real.log ((n + 2 : ℕ) : ℝ)) ∧
        Ckt.depthWith extGateCost ≤ d ∧
        Ckt.Computes (Unbounded.extInterpretation (modGate m)) (fun x _ => f x) := by
  obtain ⟨C, hC, hmain⟩ := theorem4_ac0_good_modulus_symmetric_orRoot hgood hd4 hmod
  refine ⟨C, hC, fun n hn f hf => ?_⟩
  obtain ⟨gMid, Pmid, topOrLine, _, hsz, hdep, hev⟩ := hmain n hn f hf
  let Ckt : Circuit Unbounded.extSignature n 1 :=
    { size := gMid + 1, program := Program.gate Pmid topOrLine,
      outputs := fun _ => Wire.gate (Fin.last gMid) }
  refine ⟨Ckt, hsz,
    by rw [Circuit.depthWith_le_iff]; intro _; exact hdep,
    fun x => by funext _; exact hev x⟩

end Papers.lipics_itcs_2022_38
