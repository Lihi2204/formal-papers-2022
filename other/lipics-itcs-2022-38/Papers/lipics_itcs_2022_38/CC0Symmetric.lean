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

public import Papers.lipics_itcs_2022_38.CC0Depth3
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Depth-3 and Depth-`d` `CC⁰` Tradeoffs for Symmetric Functions (Theorems 1 & 2)

This module proves the main `CC⁰` theorems from Section 3 of
*Smaller ACC0 Circuits for Symmetric Functions*:

* **Theorem 1** (`theorem1_depth3_cc0_small_exp`, `theorem1_all_pos_eps`,
  `theorem1_boundary_counterexample`): for every `0 < ε ≤ 1 / 3`, there is a squarefree modulus
  `m ≤ (1 / ε) ^ (2 / ε)` (a product of distinct primes `p₁, ..., p_r`) such that every symmetric
  Boolean function on `n ≥ 1` bits is computed by a depth-3 `MOD_{p₁} ∘ MOD_{m/p₁} ∘ MOD_{p₁}`
  circuit (and a uniform `MOD_m` circuit of the same depth and size) of size `exp(O(n ^ ε))`.
  Also includes `theorem1_boundary_counterexample` witnessing `(1 / ε) ^ (2 / ε) < 30` at
  `ε = 1 / 2` and `< 6` at `ε = 1`.
* **Theorem 2** (`theorem2_depth_d_cc0_symmetric`): for every depth `d ≥ 3` and every product `m`
  of `r ≥ 2` distinct primes, every symmetric Boolean function on `n ≥ 1` bits is computed by a
  depth-`d` `MOD_m` circuit of size `exp(O(n ^ (1 / (r + d - 3)) * log (n + 2)))`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Theorem 1: Prime-Set Product Bound and Depth-3 Subexponential `CC⁰` Circuits -/

private def first31Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private lemma first31Primes_spec :
    first31Primes.length = 31 ∧
    first31Primes.Nodup ∧
    (∀ p ∈ first31Primes, p.Prime) ∧
    (∀ i : Fin 31, 3 ≤ i.val →
      ∀ j : Fin 31, j.val ≤ i.val →
        first31Primes.getD j.val 0 ≤ i.val ^ 2) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro p hp
  simp only [first31Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma two_mul_le_two_pow : ∀ b : ℕ, 2 ≤ b → 2 * b ≤ 2 ^ b
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | b + 3, _ => by
    have ih := two_mul_le_two_pow (b + 2) (by omega)
    have h2 : 2 ≤ 2 ^ (b + 2) := by
      calc 2 ≤ 2 * (b + 2) := by omega
        _ ≤ 2 ^ (b + 2) := ih
    rw [pow_succ']
    omega

private lemma five_mul_succ_le_two_pow : ∀ m : ℕ, 5 ≤ m → 5 * (m + 1) + 1 ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | m + 6, _ => by
    have ih := five_mul_succ_le_two_pow (m + 5) (by omega)
    rw [pow_succ']
    omega

private lemma pred_sq_le_two_pow : ∀ k : ℕ, 5 ≤ k → (k - 1) ^ 2 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | k + 6, _ => by
    have ih := pred_sq_le_two_pow (k + 5) (by omega)
    have hlin : 2 * (k + 4) + 1 ≤ (k + 4) ^ 2 := by nlinarith
    have hsq : (k + 5) ^ 2 = (k + 4) ^ 2 + (2 * (k + 4) + 1) := by ring
    have hpow : 2 ^ (k + 6) = 2 ^ (k + 5) + 2 ^ (k + 5) := by rw [pow_succ']; ring
    have h1 : k + 6 - 1 = k + 5 := by omega
    have h2 : k + 5 - 1 = k + 4 := by omega
    rw [h1]; rw [h2] at ih
    omega

/-- For every `k ≥ 4`, there exists a set `Q` of `k` distinct primes whose product is at most
`(k - 1) ^ (2 * (k - 1))`. -/
theorem exists_prime_set_prod_le {k : ℕ} (hk : 4 ≤ k) :
    ∃ Q : Finset ℕ, #Q = k ∧ (∀ q ∈ Q, q.Prime) ∧ ∏ q ∈ Q, q ≤ (k - 1) ^ (2 * (k - 1)) := by
  by_cases hk31 : k ≤ 31
  · obtain ⟨hlen, hnodup, hprime, hle_sq⟩ := first31Primes_spec
    let L := first31Primes.take k
    have hLlen : L.length = k := by simp [L, hlen, hk31]
    have hLnodup : L.Nodup := hnodup.take
    refine ⟨L.toFinset, ?_, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup hLnodup, hLlen]
    · intro q hq
      exact hprime q (List.mem_of_mem_take (List.mem_toFinset.1 hq))
    · rw [List.prod_toFinset _ hLnodup, List.map_id']
      have htake_eq : L = 2 :: 3 :: (first31Primes.take k).drop 2 := by
        have hdrop : L = L.take 2 ++ L.drop 2 := (List.take_append_drop 2 L).symm
        have ht2 : L.take 2 = [2, 3] := by
          have : k ≥ 2 := by omega
          simp [L, List.take_take, Nat.min_eq_left this, first31Primes]
        rw [hdrop, ht2]; rfl
      rw [htake_eq, List.prod_cons, List.prod_cons]
      set R := (first31Primes.take k).drop 2
      have hRlen : R.length = k - 2 := by simp [R, hlen, hk31]
      have hRle : ∀ x ∈ R, x ≤ (k - 1) ^ 2 := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨idx, hidx, rfl⟩ := hx
        have hlt : 2 + idx < first31Primes.length := by omega
        have hget : R[idx] = first31Primes.getD (2 + idx) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          simp [R, List.getElem_drop, List.getElem_take]
        rw [hget]
        exact hle_sq ⟨k - 1, by omega⟩ (show 3 ≤ k - 1 by omega)
          ⟨2 + idx, by omega⟩ (show 2 + idx ≤ k - 1 by omega)
      have hRprod : R.prod ≤ ((k - 1) ^ 2) ^ (k - 2) := by
        have hgen : ∀ (xs : List ℕ), (∀ x ∈ xs, x ≤ (k - 1) ^ 2) →
            xs.prod ≤ ((k - 1) ^ 2) ^ xs.length := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons a as ih =>
            intro hall
            rw [List.prod_cons, List.length_cons, pow_succ']
            exact Nat.mul_le_mul (hall a (by simp)) (ih fun y hy => hall y (by simp [hy]))
        simpa [hRlen] using hgen R hRle
      have h6 : 2 * 3 ≤ (k - 1) ^ 2 := by
        have : 3 ≤ k - 1 := by omega
        nlinarith
      calc 2 * (3 * R.prod) = (2 * 3) * R.prod := by ring
        _ ≤ (k - 1) ^ 2 * ((k - 1) ^ 2) ^ (k - 2) := Nat.mul_le_mul h6 hRprod
        _ = ((k - 1) ^ 2) ^ (k - 1) := by
          rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
        _ = (k - 1) ^ (2 * (k - 1)) := by rw [← pow_mul]
  · -- `k ≥ 32`: use Chebyshev's lower bound on `π(N)` with `N = 2 * k * (log₂ k + 1)`.
    have hk32 : 32 ≤ k := by omega
    set m := Nat.log 2 k
    have hm5 : 5 ≤ m := by
      have : Nat.log 2 32 ≤ Nat.log 2 k := Nat.log_mono_right hk32
      have h32 : Nat.log 2 32 = 5 := by decide
      omega
    set b := m + 1
    set N := 2 * k * b
    have hN7 : 7 ≤ N := by
      have hb6 : 6 ≤ b := by omega
      calc 7 ≤ 2 * 32 * 6 := by decide
        _ ≤ 2 * k * b := by gcongr
    have hN_lt : N < 2 ^ (2 * b) := by
      have hk_lt : k < 2 ^ b := Nat.lt_pow_succ_log_self (by omega) k
      have h2b : 2 * b ≤ 2 ^ b := two_mul_le_two_pow b (by omega)
      calc N = k * (2 * b) := by ring
        _ < 2 ^ b * (2 * b) := Nat.mul_lt_mul_of_pos_right hk_lt (by omega)
        _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ h2b
        _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
    -- Chebyshev: `N * log 2 ≤ ψ(N) ≤ π(N) * log N`, while `log N < 2 * b * log 2`.
    have hk_lt_pi : k < Nat.primeCounting N := by
      have hpsi_ge : (N : ℝ) * Real.log 2 ≤ Chebyshev.psi N :=
        Chebyshev.psi_ge_of_seven_le hN7
      have hpsi_le : Chebyshev.psi N ≤ (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) :=
        Chebyshev.psi_le_primeCounting_mul_log N
      have hlogN_lt : Real.log (N : ℝ) < (2 * b : ℝ) * Real.log 2 := by
        have h1 : (N : ℝ) < (2 : ℝ) ^ (2 * b) := by exact_mod_cast hN_lt
        have h2 := Real.log_lt_log (by exact_mod_cast (show 0 < N by omega)) h1
        simpa [Real.log_pow] using h2
      have hlogN_pos : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hk_mul : (k : ℝ) * Real.log (N : ℝ) < (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) := by
        have hN_eq : (k : ℝ) * (2 * b : ℝ) = (N : ℝ) := by
          have : k * (2 * b) = N := by ring
          exact_mod_cast this
        calc (k : ℝ) * Real.log (N : ℝ)
            < (k : ℝ) * ((2 * b : ℝ) * Real.log 2) :=
              mul_lt_mul_of_pos_left hlogN_lt (by positivity)
          _ = (N : ℝ) * Real.log 2 := by rw [← mul_assoc, hN_eq]
          _ ≤ (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) := hpsi_ge.trans hpsi_le
      have hk_real : (k : ℝ) < (Nat.primeCounting N : ℝ) :=
        lt_of_mul_lt_mul_right hk_mul hlogN_pos.le
      exact_mod_cast hk_real
    -- Extract a `k`-element subset of primes `≤ N`.
    let Pset := (Finset.range (N + 1)).filter Nat.Prime
    have hPcard : #Pset = Nat.primeCounting N := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (hPcard ▸ hk_lt_pi.le)
    refine ⟨Q, hQcard, fun q hq => (mem_filter.1 (hQsub hq)).2, ?_⟩
    have hprod_le_Nk : ∏ q ∈ Q, q ≤ N ^ k := by
      calc ∏ q ∈ Q, q ≤ ∏ _q ∈ Q, N := by
            gcongr with q hq
            exact Nat.le_of_lt_succ (Finset.mem_range.1 (mem_filter.1 (hQsub hq)).1)
        _ = N ^ #Q := Finset.prod_const N
        _ = N ^ k := by rw [hQcard]
    -- Show `N ^ k ≤ (k - 1) ^ (2 * (k - 1))`.
    have h5b : 5 * b ≤ k - 1 := by
      have h1 := five_mul_succ_le_two_pow m hm5
      have h2 : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
      omega
    have h4kb : 4 * k * b ≤ (k - 1) ^ 2 := by
      have h4k : 4 * k ≤ 5 * (k - 1) := by omega
      calc 4 * k * b ≤ 5 * (k - 1) * b := Nat.mul_le_mul_right b h4k
        _ = (k - 1) * (5 * b) := by ring
        _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_left (k - 1) h5b
        _ = (k - 1) ^ 2 := (sq (k - 1)).symm
    have h2N : 2 * N ≤ (k - 1) ^ 2 := by
      have : 2 * N = 4 * k * b := by ring
      omega
    have hNk_le : N ^ k ≤ (k - 1) ^ (2 * (k - 1)) := by
      have hpow : 2 ^ k * N ^ k ≤ 2 ^ k * (k - 1) ^ (2 * (k - 1)) := by
        calc 2 ^ k * N ^ k = (2 * N) ^ k := (mul_pow 2 N k).symm
          _ ≤ ((k - 1) ^ 2) ^ k := Nat.pow_le_pow_left h2N k
          _ = (k - 1) ^ 2 * ((k - 1) ^ 2) ^ (k - 1) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          _ = (k - 1) ^ 2 * (k - 1) ^ (2 * (k - 1)) := by rw [← pow_mul]
          _ ≤ 2 ^ k * (k - 1) ^ (2 * (k - 1)) :=
            Nat.mul_le_mul_right _ (pred_sq_le_two_pow k (by omega))
      exact Nat.le_of_mul_le_mul_left hpow (pow_pos (by omega : 0 < 2) k)
    exact hprod_le_Nk.trans hNk_le

private lemma log_add_two_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 2 : ℕ) : ℝ) ≤ ((3 : ℝ) ^ δ / δ) * (n : ℝ) ^ δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h3n : ((n + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    have : n + 2 ≤ 3 * n := by omega
    exact_mod_cast this
  have hlog_pow : δ * Real.log ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)) δ)
    rw [Real.log_rpow (by positivity)] at h1
    linarith
  have hpow_le : ((n + 2 : ℕ) : ℝ) ^ δ ≤ (3 : ℝ) ^ δ * (n : ℝ) ^ δ := by
    calc ((n + 2 : ℕ) : ℝ) ^ δ ≤ (3 * (n : ℝ)) ^ δ :=
          Real.rpow_le_rpow (by positivity) h3n hδ.le
      _ = (3 : ℝ) ^ δ * (n : ℝ) ^ δ := Real.mul_rpow (by norm_num) hn_pos.le
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
  exact hlog_pow.trans hpow_le

private lemma lift_threeLayerMod {n gBot gMid p₁ Qprod : ℕ}
    (hp₁ : 0 < p₁) (hQ : 0 < Qprod) (prog : Program modSignature n (gBot + gMid + 1))
    (h3 : IsThreeLayerMod p₁ Qprod p₁ prog)
    {f : BitString n → Bool}
    (hcomp : Circuit.Computes ⟨prog, fun _ : Fin 1 => .gate (Fin.last _)⟩ modInterpretation
      (fun x (_ : Fin 1) => f x)) :
    let m := p₁ * Qprod
    UsesModulus (liftModProgram m prog) m ∧
    (liftModProgram m prog).depth ≤ 3 ∧
    Circuit.Computes ⟨liftModProgram m prog, fun _ : Fin 1 => .gate (Fin.last _)⟩
      modInterpretation (fun x (_ : Fin 1) => f x) := by
  intro m
  have hm_pos : 0 < m := Nat.mul_pos hp₁ hQ
  have hdvd : UsesModulusDvd prog m := by
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [h3.2.1]; exact ⟨hp₁, dvd_mul_right p₁ _⟩
    · have hsp := h3.2.2 j'
      split_ifs at hsp
      · rw [hsp.1]; exact ⟨hp₁, dvd_mul_right p₁ _⟩
      · rw [hsp.1]; exact ⟨hQ, dvd_mul_left _ p₁⟩
  refine ⟨usesModulus_liftModProgram m prog, ?_, ?_⟩
  · have hwd := wireDepths_liftModProgram hm_pos prog hdvd
    rw [Program.depth_le_iff]
    intro j
    have hj := hwd (.gate j)
    rw [Program.wireDepths_gateWire, Program.wireDepths_gateWire] at hj
    rw [hj]
    exact (Program.depths_le_depth prog j).trans h3.1
  · intro x; funext i; fin_cases i
    have htr := trace_liftModProgram_mod hm_pos prog hdvd x (.gate (Fin.last _))
    have hc := congrFun (hcomp x) 0
    simpa [circuit_eval_apply] using htr.trans hc

/-- **Theorem 1 (for `0 < ε ≤ 1 / 3`)**: For every `ε ∈ (0, 1 / 3]`, there is a squarefree modulus
`m ≤ (1 / ε) ^ (2 / ε)` (a product of distinct primes `p₁` and `Q`) and a constant `C > 0` such
that every symmetric Boolean function on `n ≥ 1` bits is computed by a depth-3
`MOD_{p₁} ∘ MOD_{m/p₁} ∘ MOD_{p₁}` circuit — and hence by a uniform depth-3 `MOD_m` circuit — of
size at most `exp(C * n ^ ε)`. -/
theorem theorem1_depth3_cc0_small_exp {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε ≤ 1 / 3) :
    ∃ (p₁ : ℕ) (Q : Finset ℕ),
      p₁.Prime ∧ Q.Nonempty ∧ (∀ q ∈ Q, q.Prime) ∧ p₁ ∉ Q ∧
      let m := p₁ * ∏ q ∈ Q, q
      (m : ℝ) ≤ (1 / ε) ^ (2 / ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
        BooleanFunction.IsSymmetric f →
        ∃ (gBot gMid : ℕ) (prog : Program modSignature n (gBot + gMid + 1)),
          ((gBot + gMid + 1 : ℕ) : ℝ) ≤ Real.exp (C * (n : ℝ) ^ ε) ∧
          IsThreeLayerMod p₁ (∏ q ∈ Q, q) p₁ prog ∧
          Circuit.Computes ⟨prog, fun _ : Fin 1 => .gate (Fin.last _)⟩ modInterpretation
            (fun x (_ : Fin 1) => f x) ∧
          UsesModulus (liftModProgram m prog) m ∧
          (liftModProgram m prog).depth ≤ 3 ∧
          Circuit.Computes ⟨liftModProgram m prog, fun _ : Fin 1 => .gate (Fin.last _)⟩
            modInterpretation (fun x (_ : Fin 1) => f x) := by
  classical
  have hinv_ge3 : (3 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  set k := Nat.floor (1 / ε) + 1
  have hk4 : 4 ≤ k := by
    have : 3 ≤ Nat.floor (1 / ε) := Nat.le_floor hinv_ge3
    omega
  obtain ⟨Qall, hQcard, hQprime, hQprod⟩ := exists_prime_set_prod_le hk4
  have hQall_ne : Qall.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p₁, hp₁_mem⟩ := hQall_ne
  let Q := Qall.erase p₁
  have hp₁ : p₁.Prime := hQprime p₁ hp₁_mem
  have hQcard' : #Q = k - 1 := by
    simp only [Q, Finset.card_erase_of_mem hp₁_mem, hQcard]
  have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => hQprime q (Finset.mem_of_mem_erase hq)
  have hp₁Q : p₁ ∉ Q := Finset.notMem_erase p₁ Qall
  set m := p₁ * ∏ q ∈ Q, q
  have hm_eq : m = ∏ q ∈ Qall, q := Finset.mul_prod_erase Qall id hp₁_mem
  have hm_le : (m : ℝ) ≤ (1 / ε) ^ (2 / ε) := by
    have h1 : (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ (2 * (k - 1)) := by
      rw [hm_eq]; exact_mod_cast hQprod
    have hkm1_le : ((k - 1 : ℕ) : ℝ) ≤ 1 / ε := by
      have : k - 1 = Nat.floor (1 / ε) := by omega
      rw [this]; exact Nat.floor_le (by positivity)
    have hkm1_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hexp_le : ((2 * (k - 1) : ℕ) : ℝ) ≤ 2 / ε := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      have hdiv : 2 * (1 / ε) = 2 / ε := by ring
      linarith
    calc (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ (2 * (k - 1)) := h1
      _ = ((k - 1 : ℕ) : ℝ) ^ (((2 * (k - 1) : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 / ε) ^ (((2 * (k - 1) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hkm1_le (by positivity)
      _ ≤ (1 / ε) ^ (2 / ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
  obtain ⟨C3, hC3, h3main⟩ := exists_depth3_mod_exp_bound hp₁ Q hQne hQ hp₁Q
  have hr_eq : #Q + 1 = k := by omega
  have h1r_lt : 1 / (k : ℝ) < ε := by
    have hk_gt : 1 / ε < (k : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / ε)
      simpa [k, Nat.cast_add, Nat.cast_one] using hfl
    rw [div_lt_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hk_gt hε0
    rwa [div_mul_cancel₀ _ hε0.ne', mul_comm] at hmul
  set δ := ε - 1 / (k : ℝ)
  have hδ : 0 < δ := sub_pos.2 h1r_lt
  set C := C3 * ((3 : ℝ) ^ δ / δ)
  have hC : 0 < C := by positivity
  refine ⟨p₁, Q, hp₁, hQne, hQ, hp₁Q, hm_le, C, hC, fun n hn f hf => ?_⟩
  obtain ⟨gBot, gMid, base, topLine, hsz, h3, hsum⟩ := h3main n hn f hf
  rw [hr_eq] at hsz
  let prog := Program.gate base topLine
  have hsz_eps : ((gBot + gMid + 1 : ℕ) : ℝ) ≤ Real.exp (C * (n : ℝ) ^ ε) := by
    refine hsz.trans (Real.exp_le_exp.2 ?_)
    have hlog := log_add_two_le_rpow hδ hn
    have hrpow_add : (n : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) ^ δ = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add (by exact_mod_cast hn)]
      congr 1; simp only [δ]; ring
    calc C3 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)
        ≤ C3 * (n : ℝ) ^ (1 / (k : ℝ)) * (((3 : ℝ) ^ δ / δ) * (n : ℝ) ^ δ) := by gcongr
      _ = C * ((n : ℝ) ^ (1 / (k : ℝ)) * (n : ℝ) ^ δ) := by simp only [C]; ring
      _ = C * (n : ℝ) ^ ε := by rw [hrpow_add]
  have hcomp : Circuit.Computes ⟨prog, fun _ : Fin 1 => .gate (Fin.last _)⟩ modInterpretation
      (fun x (_ : Fin 1) => f x) := by
    intro x; funext i; fin_cases i
    have hmodp : topLine.op.modulus = p₁ := by simpa [prog, Line.mapWires] using h3.2.1
    simp only [circuit_eval_apply, prog, Program.trace_gateWire,
      Program.gateFunction, Program.eval_gate_last, Line.eval, modInterpretation_apply, hmodp]
    change decide ((BitString.weight (fun a => base.trace modInterpretation x (topLine.wires a)) +
      topLine.op.constOnes) % p₁ ≠ 0) = f x
    rw [hsum x]
    cases f x <;> decide
  have hQprod_pos : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q hq => (hQ q hq).pos
  obtain ⟨huses, hdep, hlift_comp⟩ := lift_threeLayerMod hp₁.pos hQprod_pos prog h3 hcomp
  exact ⟨gBot, gMid, prog, hsz_eps, h3, hcomp, huses, hdep, hlift_comp⟩

/-- **Theorem 1 (all `ε > 0`, with `max 30` floor)**: For every `ε > 0`, there is a squarefree
modulus `m` with `(m : ℝ) ≤ max 30 ((1 / ε) ^ (2 / ε))` such that every symmetric Boolean function
on `n ≥ 1` bits has a depth-3 `MOD_{p₁} ∘ MOD_{m/p₁} ∘ MOD_{p₁}` (and `MOD_m`) circuit of size
`exp(O(n ^ ε))`. -/
theorem theorem1_all_pos_eps {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (p₁ : ℕ) (Q : Finset ℕ),
      p₁.Prime ∧ Q.Nonempty ∧ (∀ q ∈ Q, q.Prime) ∧ p₁ ∉ Q ∧
      let m := p₁ * ∏ q ∈ Q, q
      (m : ℝ) ≤ max 30 ((1 / ε) ^ (2 / ε)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
        BooleanFunction.IsSymmetric f →
        ∃ (gBot gMid : ℕ) (prog : Program modSignature n (gBot + gMid + 1)),
          ((gBot + gMid + 1 : ℕ) : ℝ) ≤ Real.exp (C * (n : ℝ) ^ ε) ∧
          IsThreeLayerMod p₁ (∏ q ∈ Q, q) p₁ prog ∧
          Circuit.Computes ⟨prog, fun _ : Fin 1 => .gate (Fin.last _)⟩ modInterpretation
            (fun x (_ : Fin 1) => f x) ∧
          UsesModulus (liftModProgram m prog) m ∧
          (liftModProgram m prog).depth ≤ 3 ∧
          Circuit.Computes ⟨liftModProgram m prog, fun _ : Fin 1 => .gate (Fin.last _)⟩
            modInterpretation (fun x (_ : Fin 1) => f x) := by
  by_cases hε3 : ε ≤ 1 / 3
  · obtain ⟨p₁, Q, hp₁, hQne, hQ, hp₁Q, hm_le, C, hC, hmain⟩ :=
      theorem1_depth3_cc0_small_exp hε0 hε3
    exact ⟨p₁, Q, hp₁, hQne, hQ, hp₁Q, hm_le.trans (le_max_right _ _), C, hC, hmain⟩
  · -- `ε > 1 / 3`: `m = 30 = 5 * (2 * 3)` from Theorem 15 already achieves
    -- `exp(O(n^{1/3} log n)) ≤ exp(O(n^ε))`.
    have hgt : (1 / 3 : ℝ) < ε := by linarith
    obtain ⟨C15, hC15, h15⟩ := theorem15_depth3_cc0_symmetric
    set δ := ε - 1 / 3
    have hδ : 0 < δ := sub_pos.2 hgt
    set C := C15 * ((3 : ℝ) ^ δ / δ)
    refine ⟨5, {2, 3}, Nat.prime_five, ⟨2, by simp⟩, ?_, by decide, ?_, C, by positivity,
      fun n hn f hf => ?_⟩
    · intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    · have h30 : 5 * ∏ q ∈ ({2, 3} : Finset ℕ), q = 30 := by decide
      rw [h30]; exact le_max_left 30 _
    · obtain ⟨gB, gM, base, topLine, hsz, h3, _, hcomp⟩ := h15 n hn f hf
      have hm6 : ∏ q ∈ ({2, 3} : Finset ℕ), q = 6 := by decide
      rw [← hm6] at h3
      have hsz_eps : ((gB + gM + 1 : ℕ) : ℝ) ≤ Real.exp (C * (n : ℝ) ^ ε) := by
        refine hsz.trans (Real.exp_le_exp.2 ?_)
        have hlog := log_add_two_le_rpow hδ hn
        have hrpow_add : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ δ = (n : ℝ) ^ ε := by
          rw [← Real.rpow_add (by exact_mod_cast hn)]
          congr 1; simp only [δ]; ring
        calc C15 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)
            ≤ C15 * (n : ℝ) ^ (1 / 3 : ℝ) * (((3 : ℝ) ^ δ / δ) * (n : ℝ) ^ δ) := by gcongr
          _ = C * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ δ) := by simp only [C]; ring
          _ = C * (n : ℝ) ^ ε := by rw [hrpow_add]
      have hQprod_pos : 0 < ∏ q ∈ ({2, 3} : Finset ℕ), q := by rw [hm6]; norm_num
      obtain ⟨huses, hdep, hlift_comp⟩ :=
        lift_threeLayerMod Nat.prime_five.pos hQprod_pos (Program.gate base topLine) h3 hcomp
      exact ⟨gB, gM, Program.gate base topLine, hsz_eps, h3, hcomp, huses, hdep, hlift_comp⟩

/-- Compiling boundary witness for Theorem 1's modulus bound `m ≤ (1 / ε) ^ (2 / ε)`:
at `ε = 1 / 2`, `(1 / ε) ^ (2 / ε) = 16 < 30 = 2 * 3 * 5` (so no product of `3` distinct primes
satisfies `m ≤ 16`), and at `ε = 1`, `(1 / ε) ^ (2 / ε) = 1 < 6` (so no composite modulus
satisfies `m ≤ 1`). -/
theorem theorem1_boundary_counterexample :
    ((1 / (1 / 2 : ℝ)) ^ (2 / (1 / 2 : ℝ)) = 16 ∧ (16 : ℝ) < (2 * 3 * 5 : ℕ)) ∧
    ((1 / (1 : ℝ)) ^ (2 / (1 : ℝ)) = 1 ∧ (1 : ℝ) < (2 * 3 : ℕ)) := by
  constructor
  · constructor
    · norm_num
    · norm_num
  · constructor
    · norm_num
    · norm_num

/-! ### Theorem 2: Depth-`d` `CC⁰` Size-Depth Tradeoff -/

private lemma theorem2_inductive {m p q : ℕ} (Qm : Finset ℕ)
    (hQm : ∀ r ∈ Qm, r.Prime) (hm_eq : m = ∏ r ∈ Qm, r)
    (hp_mem : p ∈ Qm) (hq_mem : q ∈ Qm) (hpq : p ≠ q) :
    ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ (g : ℕ) (base : Program modSignature n g) (topLine : Line modSignature n g),
        ((g + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)) ∧
        base.depth + 1 ≤ s + 3 ∧
        UsesModulusDvd (Program.gate base topLine) m ∧
        topLine.op.modulus = (if s % 2 = 0 then p else q) ∧
        (∀ x : BitString n,
          (BitString.weight (fun i => base.trace modInterpretation x (topLine.wires i)) +
            topLine.op.constOnes) % topLine.op.modulus = (f x).toNat) := by
  classical
  have hp : p.Prime := hQm p hp_mem
  have hq : q.Prime := hQm q hq_mem
  have hr2 : 2 ≤ #Qm := by
    have hsub : ({p, q} : Finset ℕ) ⊆ Qm := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : #({p, q} : Finset ℕ) = 2 := Finset.card_pair hpq
    exact h2 ▸ Finset.card_le_card hsub
  have hp_dvd : p ∣ m := hm_eq ▸ Finset.dvd_prod_of_mem id hp_mem
  have hq_dvd : q ∣ m := hm_eq ▸ Finset.dvd_prod_of_mem id hq_mem
  intro s
  induction s with
  | zero =>
    let Q := Qm.erase p
    have hQne : Q.Nonempty := ⟨q, Finset.mem_erase.2 ⟨hpq.symm, hq_mem⟩⟩
    have hQ : ∀ r ∈ Q, r.Prime := fun r hr => hQm r (Finset.mem_of_mem_erase hr)
    have hpQ : p ∉ Q := Finset.notMem_erase p Qm
    have hQcard : #Q + 1 = #Qm := by
      simp only [Q, Finset.card_erase_of_mem hp_mem]; omega
    obtain ⟨C3, hC3, h3main⟩ := exists_depth3_mod_exp_bound hp Q hQne hQ hpQ
    refine ⟨C3, hC3, fun n hn f hf => ?_⟩
    obtain ⟨gB, gM, base, topLine, hsz, h3, hsum⟩ := h3main n hn f hf
    rw [hQcard] at hsz
    have hbase_dep : base.depth ≤ 2 := by
      rw [Program.depth_le_iff]
      intro j
      have hsp := h3.2.2 j
      split_ifs at hsp
      · have h1 := hsp.2.1; simp only [Program.depths_gate_castSucc] at h1; omega
      · have h2 := hsp.2.1; simp only [Program.depths_gate_castSucc] at h2; exact h2
    have hmod_top : topLine.op.modulus = p := by simpa [Line.mapWires] using h3.2.1
    have hdvd : UsesModulusDvd (Program.gate base topLine) m := by
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [h3.2.1]; exact ⟨hp.pos, hp_dvd⟩
      · have hsp := h3.2.2 j'
        split_ifs at hsp
        · rw [hsp.1]; exact ⟨hp.pos, hp_dvd⟩
        · rw [hsp.1]
          refine ⟨Finset.prod_pos fun r hr => (hQ r hr).pos, ?_⟩
          have hm' : m = p * ∏ r ∈ Q, r := by
            rw [hm_eq]; exact (Finset.mul_prod_erase Qm id hp_mem).symm
          exact hm' ▸ dvd_mul_left _ p
    refine ⟨gB + gM, base, topLine, by simpa using hsz, by omega, hdvd, by simpa using hmod_top,
      fun x => by rw [hmod_top]; exact hsum x⟩
  | succ s ih =>
    obtain ⟨C_prev, hC_prev, hprev⟩ := ih
    set b := if s % 2 = 0 then p else q
    set a := if (s + 1) % 2 = 0 then p else q
    have ha_prime : a.Prime := by dsimp [a]; split_ifs <;> assumption
    have hb_prime : b.Prime := by dsimp [b]; split_ifs <;> assumption
    have hab_ne : a ≠ b := by
      dsimp [a, b]
      by_cases hs : s % 2 = 0
      · have hs1 : ¬ (s + 1) % 2 = 0 := by omega
        simp only [hs, hs1, ↓reduceIte]; exact hpq.symm
      · have hs1 : (s + 1) % 2 = 0 := by omega
        simp only [hs, hs1, ↓reduceIte]; exact hpq
    have hcop : Nat.Coprime a b := (Nat.coprime_primes ha_prime hb_prime).2 hab_ne
    have ha_dvd : a ∣ m := by dsimp [a]; split_ifs <;> assumption
    have hb_dvd : b ∣ m := by dsimp [b]; split_ifs <;> assumption
    set K : ℕ := #Qm + (s + 1)
    have hK_ge3 : 3 ≤ K := by omega
    set C_new : ℝ := 3 * C_prev + Real.log (b : ℝ) + 12
    refine ⟨C_new, by positivity, fun n hn f hf => ?_⟩
    have hα0 : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    have hα1 : (1 : ℝ) / (K : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < K by omega)
    set t := max 1 (Nat.floor ((n : ℝ) ^ (1 / (K : ℝ))))
    have ht : 1 ≤ t := le_max_left 1 _
    set v := (n + t - 1) / t
    have ⟨ht_le, hv_le⟩ := block_size_bound_rpow hn hα0 hα1
    have hv_le_n : v ≤ n := by
      have : n + t - 1 ≤ n * t := by
        have h1 : n + t - 1 ≤ n + (t - 1) := by omega
        have h2 : n + (t - 1) ≤ n + n * (t - 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hn) n
        have h3 : n + n * (t - 1) = n * t := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have hnt : n ≤ n * t := Nat.le_mul_of_pos_right n ht
          omega
        omega
      exact Nat.div_le_of_le_mul (by rwa [mul_comm])
    -- Companion function `g : ℕ → Bool` such that `f x = g (weight x)`.
    let gFun : ℕ → Bool := fun w =>
      if hw : w ≤ n then f (fun i => decide (i.val < w)) else false
    have hfg : ∀ x : BitString n, f x = gFun (BitString.weight x) := by
      intro x
      have hle : BitString.weight x ≤ n := by
        simpa only [Fintype.card_fin] using BitString.weight_le x
      simp only [gFun, hle, ↓reduceDIte]
      apply hf
      have hwt : BitString.weight (fun i : Fin n => decide (i.val < BitString.weight x)) =
          BitString.weight x := by
        rw [BitString.weight_eq_sum_toNat]
        have hcard : #(univ.filter (fun i : Fin n => i.val < BitString.weight x)) =
            BitString.weight x := by
          have himg : (univ.filter (fun i : Fin n => i.val < BitString.weight x)).image Fin.val =
              Finset.range (BitString.weight x) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hle⟩, hm, rfl⟩
          calc #(univ.filter (fun i : Fin n => i.val < BitString.weight x))
              = #((univ.filter (fun i : Fin n => i.val < BitString.weight x)).image Fin.val) :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ = #(Finset.range (BitString.weight x)) := by rw [himg]
            _ = BitString.weight x := Finset.card_range _
        calc ∑ i : Fin n, (decide (i.val < BitString.weight x)).toNat
            = ∑ i : Fin n, if i.val < BitString.weight x then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases h : i.val < BitString.weight x <;> simp [h]
          _ = #(univ.filter (fun i : Fin n => i.val < BitString.weight x)) := by
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          _ = BitString.weight x := hcard
      exact hwt.symm
    -- Obtain a depth-`(s + 3)` linearized circuit for each `(j, Tj)` via IH.
    have hsub : ∀ (j : Fin t) (Tj : Fin (v + 1)),
        ∃ (gj : ℕ) (subBase : Program modSignature n gj) (subTop : Line modSignature n gj),
          ((gj + 1 : ℕ) : ℝ) ≤
            Real.exp (C_prev * ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) *
              Real.log ((n + 2 : ℕ) : ℝ)) ∧
          subBase.depth ≤ s + 2 ∧
          UsesModulusDvd subBase m ∧
          subTop.op.modulus = b ∧
          (∀ x : BitString n,
            (BitString.weight (fun i => subBase.trace modInterpretation x (subTop.wires i)) +
              subTop.op.constOnes) % b =
              (emaj (blockSize n t j) Tj.val
                (fun i : Fin (blockSize n t j) =>
                  x ⟨j.val * v + i.val, blockIdx_lt j i⟩)).toNat) := by
      intro j Tj
      by_cases hbj : 1 ≤ blockSize n t j
      · obtain ⟨gj, sb, st, hsz_j, hdep_j, hdvd_j, hmod_j, hsum_j⟩ :=
          hprev (blockSize n t j) hbj (emaj (blockSize n t j) Tj.val)
            (isSymmetric_emaj (blockSize n t j) Tj.val)
        let emb : Fin (blockSize n t j) → Fin n := fun i => ⟨j.val * v + i.val, blockIdx_lt j i⟩
        refine ⟨gj, rewireModProgram emb sb, st.mapWires (mapInputWire emb), ?_, ?_, ?_, ?_, ?_⟩
        · refine hsz_j.trans (Real.exp_le_exp.2 ?_)
          have hbj_le_mv : blockSize n t j ≤ max 1 v := (blockSize_le j).trans (le_max_right 1 v)
          have hbj_le_n : blockSize n t j ≤ n := (blockSize_le j).trans hv_le_n
          have hbj_le_mv_r : ((blockSize n t j : ℕ) : ℝ) ≤ ((max 1 v : ℕ) : ℝ) :=
            Nat.cast_le.2 hbj_le_mv
          have hbj_n2_r : ((blockSize n t j + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) :=
            Nat.cast_le.2 (by omega)
          have hbj_pos_r : (0 : ℝ) < ((blockSize n t j + 2 : ℕ) : ℝ) :=
            Nat.cast_pos.2 (by omega)
          have hbj_ge1_r : (1 : ℝ) ≤ ((blockSize n t j + 2 : ℕ) : ℝ) :=
            (Nat.cast_one (R := ℝ)) ▸ Nat.cast_le.2 (show 1 ≤ blockSize n t j + 2 by omega)
          have hexp_nn : (0 : ℝ) ≤ 1 / ((#Qm + s : ℕ) : ℝ) :=
            div_nonneg zero_le_one (Nat.cast_nonneg _)
          have hr1 : ((blockSize n t j : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) ≤
              ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hbj_le_mv_r hexp_nn
          have hl1 : Real.log ((blockSize n t j + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
            Real.log_le_log hbj_pos_r hbj_n2_r
          have hl0 : 0 ≤ Real.log ((blockSize n t j + 2 : ℕ) : ℝ) := Real.log_nonneg hbj_ge1_r
          have hmv_nn : (0 : ℝ) ≤ ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) :=
            Real.rpow_nonneg (Nat.cast_nonneg _) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hr1 hC_prev.le) hl1 hl0
            (mul_nonneg hC_prev.le hmv_nn)
        · rw [rewireModProgram_depth]; omega
        · exact rewireModProgram_usesModulusDvd emb sb fun g' => by
            have h := hdvd_j g'.castSucc
            rw [Program.lines_gate_castSucc] at h
            exact h
        · simpa [Line.mapWires] using hmod_j
        · intro x
          have hwt : BitString.weight (fun i =>
                (rewireModProgram emb sb).trace modInterpretation x
                  ((st.mapWires (mapInputWire emb)).wires i)) =
              BitString.weight (fun i =>
                sb.trace modInterpretation (x ∘ emb) (st.wires i)) := by
            congr 1; funext i
            simp only [Line.mapWires]
            exact rewireModProgram_trace emb sb x (st.wires i)
          rw [hwt]
          simpa [Line.mapWires, hmod_j, emb, Function.comp_def] using hsum_j (x ∘ emb)
      · -- Empty block (`blockSize n t j = 0`): weight is always `0`.
        have hbj0 : blockSize n t j = 0 := by omega
        refine ⟨0, Program.empty, ⟨⟨b, 0, if Tj.val = 0 then 1 else 0⟩, fun i => i.elim0⟩, ?_,
          by simp [Program.depth_empty], fun g' => g'.elim0, rfl, fun x => ?_⟩
        · rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, Real.one_le_exp_iff]
          have hlog_nn : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))
          exact mul_nonneg (mul_nonneg hC_prev.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hlog_nn
        · have hwt0 : BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = 0 := by
            have := BitString.weight_le (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩)
            rw [Fintype.card_fin] at this
            omega
          rw [emaj_eq, hwt0]
          simp only [BitString.weight_eq_sum_toNat, Finset.univ_eq_empty, Finset.sum_empty,
            zero_add]
          by_cases hT0 : Tj.val = 0
          · simp only [hT0, ↓reduceIte, decide_true, Bool.toNat_true]
            exact Nat.mod_eq_of_lt hb_prime.one_lt
          · have hne : ¬ (0 = Tj.val) := fun h => hT0 h.symm
            simp [hT0, hne]
    choose gj subBase subTop hsub_sz hsub_dep hsub_dvd hsub_mod hsub_sum using hsub
    -- Concatenate all `t * (v + 1)` sub-bases into a single program `concatBase` of depth `≤ s +
    -- 2`.
    let pairCount := t * (v + 1)
    let ePair : Fin pairCount ≃ Fin t × Fin (v + 1) := finProdFinEquiv.symm
    let gSub := ∑ idx : Fin pairCount, gj (ePair idx).1 (ePair idx).2
    obtain ⟨concatBase, embPair, htrPair, hdepPair, hdvdPair⟩ :=
      exists_concatModPrograms (fun idx : Fin pairCount => gj (ePair idx).1 (ePair idx).2)
        (fun idx => subBase (ePair idx).1 (ePair idx).2)
    have hconcat_dep : concatBase.depth ≤ s + 2 :=
      hdepPair (s + 2) fun idx => hsub_dep (ePair idx).1 (ePair idx).2
    have hconcat_dvd : UsesModulusDvd concatBase m :=
      hdvdPair m fun idx => hsub_dvd (ePair idx).1 (ePair idx).2
    -- Middle `MOD_b` layer via `proposition10_linearization_not_dvd` with `target = fun _ => true`.
    obtain ⟨w0_top, w_top, hw_top⟩ :=
      proposition10_linearization_not_dvd ha_prime.two_le hb_prime.two_le hcop t (fun _ => true)
    let validTuples : Finset (Fin t → Fin (v + 1)) :=
      univ.filter fun Tvec => gFun (∑ j, (Tvec j).val) = true
    let midKey := {Tvec : Fin t → Fin (v + 1) // Tvec ∈ validTuples} × (Fin t → Fin b)
    let gMid := Fintype.card midKey
    have hgMid_le : gMid ≤ ((v + 1) * b) ^ t := by
      unfold gMid midKey
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        mul_pow]
      refine Nat.mul_le_mul_right (b ^ t) ?_
      calc #validTuples ≤ #(univ : Finset (Fin t → Fin (v + 1))) := Finset.card_le_univ _
        _ = (v + 1) ^ t := by simp
    let eMid : Fin gMid ≃ midKey := (Fintype.equivFinOfCardEq rfl).symm
    let midLine (idx : Fin gMid) : Line modSignature n gSub :=
      let Tvec := (eMid idx).1
      let c := (eMid idx).2
      weightedModLine b (∑ j : Fin t, (c j).val * (subTop j (Tvec.1 j)).op.constOnes)
        (fun p : Σ j : Fin t, Fin (subTop j (Tvec.1 j)).op.arity => (c p.1).val)
        (fun p => embPair (ePair.symm (p.1, Tvec.1 p.1))
          (by rw [Equiv.apply_symm_apply]; exact (subTop p.1 (Tvec.1 p.1)).wires p.2))
    let fullBase : Program modSignature n (gSub + gMid) :=
      addModLayer concatBase midLine gMid le_rfl
    let topLine : Line modSignature n (gSub + gMid) :=
      weightedModLine a (#validTuples * w0_top.val)
        (fun mIdx : Fin gMid => (w_top (eMid mIdx).2).val)
        (fun mIdx => Wire.gate (Fin.natAdd gSub mIdx))
    refine ⟨gSub + gMid, fullBase, topLine, ?_, ?_, ?_, by simp [topLine], ?_⟩
    · -- Size bound: `gSub + gMid + 1 ≤ exp(C_new * n ^ (1 / K) * log (n + 2))`.
      have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
        have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by
          have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
          have he1 := Real.exp_one_lt_d9
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by linarith
      have hnK_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (K : ℝ)) := Real.one_le_rpow hn_ge1 hα0.le
      let F : ℝ := (n : ℝ) ^ (1 / (K : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)
      have hF_ge1 : (1 : ℝ) ≤ F := one_le_mul_of_one_le_of_one_le hnK_ge1 hlog_ge1
      have hqms_pos : (0 : ℝ) < ((#Qm + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < #Qm + s by omega)
      have hinv_nn : (0 : ℝ) ≤ 1 / ((#Qm + s : ℕ) : ℝ) := div_nonneg zero_le_one hqms_pos.le
      have hmv_rpow : ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) ≤
          3 * (n : ℝ) ^ (1 / (K : ℝ)) := by
        have hmv_le : ((max 1 v : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - 1 / (K : ℝ)) := by
          have hr1 : (1 : ℝ) ≤ 3 * (n : ℝ) ^ (1 - 1 / (K : ℝ)) := by
            have h1 := Real.one_le_rpow hn_ge1 (show (0 : ℝ) ≤ 1 - 1 / (K : ℝ) by linarith)
            linarith
          rcases le_total 1 v with h | h
          · rw [max_eq_right h]; exact hv_le
          · rw [max_eq_left h]; exact_mod_cast hr1
        have hexp_eq : (1 - 1 / (K : ℝ)) * (1 / ((#Qm + s : ℕ) : ℝ)) = 1 / (K : ℝ) := by
          have hK_eq : (K : ℝ) = ((#Qm + s : ℕ) : ℝ) + 1 := by
            exact_mod_cast (rfl : K = #Qm + s + 1)
          have h0 : ((#Qm + s : ℕ) : ℝ) ≠ 0 := hqms_pos.ne'
          have hK0 : (K : ℝ) ≠ 0 := by linarith
          have hsub : 1 - 1 / (K : ℝ) = ((#Qm + s : ℕ) : ℝ) / (K : ℝ) := by
            rw [sub_eq_iff_eq_add, ← add_div, ← hK_eq, div_self hK0]
          rw [hsub, mul_one_div, div_div, mul_comm (K : ℝ), ← div_div, div_self h0]
        have hqms_ge1 : (1 : ℝ) ≤ ((#Qm + s : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ #Qm + s by omega)
        calc ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ))
            ≤ (3 * (n : ℝ) ^ (1 - 1 / (K : ℝ))) ^ (1 / ((#Qm + s : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hmv_le hinv_nn
          _ = (3 : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) *
                ((n : ℝ) ^ (1 - 1 / (K : ℝ))) ^ (1 / ((#Qm + s : ℕ) : ℝ)) :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_nn _)
          _ ≤ 3 * (n : ℝ) ^ ((1 - 1 / (K : ℝ)) * (1 / ((#Qm + s : ℕ) : ℝ))) := by
              rw [← Real.rpow_mul hn_nn]
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_nn _)
              calc (3 : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num)
                      (div_le_one_of_le₀ hqms_ge1 hqms_pos.le)
                _ = 3 := Real.rpow_one 3
          _ = 3 * (n : ℝ) ^ (1 / (K : ℝ)) := by rw [hexp_eq]
      have hpair_le : (pairCount : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
        have ht_le_n2 : (t : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          calc (t : ℝ) ≤ (n : ℝ) ^ (1 / (K : ℝ)) := ht_le
            _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hα1.le
            _ = (n : ℝ) := Real.rpow_one _
            _ ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 2 by omega)
        have hv1_le : ((v + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_le_add hv_le_n (by decide : 1 ≤ 2))
        have : (pairCount : ℝ) = (t : ℝ) * ((v + 1 : ℕ) : ℝ) := by
          simp only [pairCount, Nat.cast_mul]
        rw [this, sq]
        exact mul_le_mul ht_le_n2 hv1_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hgSub_exp : (gSub : ℝ) ≤ Real.exp ((3 * C_prev + 2) * F) := by
        have h1 : (gSub : ℝ) ≤ ∑ idx : Fin pairCount,
            Real.exp (C_prev * ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) *
              Real.log ((n + 2 : ℕ) : ℝ)) := by
          have hcast : (gSub : ℝ) =
            ∑ idx : Fin pairCount, (gj (ePair idx).1 (ePair idx).2 : ℝ) := by
            simp [gSub]
          rw [hcast]
          refine Finset.sum_le_sum fun idx _ => ?_
          have hle := hsub_sz (ePair idx).1 (ePair idx).2
          have : (gj (ePair idx).1 (ePair idx).2 : ℝ) ≤
            ((gj (ePair idx).1 (ePair idx).2 + 1 : ℕ) : ℝ) := by
            push_cast; linarith
          exact this.trans hle
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hpair_exp : (pairCount : ℝ) ≤ Real.exp (2 * F) := by
          have h2 : ((n + 2 : ℕ) : ℝ) ^ 2 = Real.exp (2 * Real.log ((n + 2 : ℕ) : ℝ)) := by
            have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
            rw [mul_comm, Real.exp_mul, Real.exp_log hn2_pos, Real.rpow_two]
          refine hpair_le.trans (h2.le.trans (Real.exp_le_exp.2 ?_))
          have hlog_nn : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by linarith
          have : Real.log ((n + 2 : ℕ) : ℝ) ≤ F := by
            calc Real.log ((n + 2 : ℕ) : ℝ) = 1 * Real.log ((n + 2 : ℕ) : ℝ) := (one_mul _).symm
              _ ≤ (n : ℝ) ^ (1 / (K : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hnK_ge1 hlog_nn
          linarith
        have hinner_exp : Real.exp (C_prev * ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) *
            Real.log ((n + 2 : ℕ) : ℝ)) ≤ Real.exp (3 * C_prev * F) := by
          refine Real.exp_le_exp.2 ?_
          have hlog_nn : 0 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by linarith
          have hmul1 : C_prev * ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) ≤
              C_prev * (3 * (n : ℝ) ^ (1 / (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hmv_rpow hC_prev.le
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 hlog_nn
          calc C_prev * ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) *
                Real.log ((n + 2 : ℕ) : ℝ)
              ≤ C_prev * (3 * (n : ℝ) ^ (1 / (K : ℝ))) * Real.log ((n + 2 : ℕ) : ℝ) := hmul2
            _ = 3 * C_prev * F := by dsimp only [F]; ring
        calc (gSub : ℝ)
            ≤ (pairCount : ℝ) * Real.exp (C_prev * ((max 1 v : ℕ) : ℝ) ^ (1 / ((#Qm + s : ℕ) : ℝ)) *
                Real.log ((n + 2 : ℕ) : ℝ)) := h1
          _ ≤ Real.exp (2 * F) * Real.exp (3 * C_prev * F) :=
              mul_le_mul hpair_exp hinner_exp (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp ((3 * C_prev + 2) * F) := by rw [← Real.exp_add]; congr 1; ring
      have hb_log_nn : 0 ≤ Real.log (b : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hb_prime.one_lt.le)
      have hgMid_exp : (gMid : ℝ) ≤ Real.exp ((Real.log (b : ℝ) + 1) * F) := by
        have h1 : (gMid : ℝ) ≤ (((v + 1 : ℕ) : ℝ) * (b : ℝ)) ^ t := by exact_mod_cast hgMid_le
        have hv1_pos : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos v)
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb_prime.pos
        have h2 : (((v + 1 : ℕ) : ℝ) * (b : ℝ)) ^ t =
            Real.exp ((t : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (b : ℝ))) := by
          rw [← Real.log_mul hv1_pos.ne' hb_pos.ne',
            mul_comm (t : ℝ), Real.exp_mul, Real.exp_log (mul_pos hv1_pos hb_pos),
            Real.rpow_natCast]
        refine h1.trans (h2.le.trans (Real.exp_le_exp.2 ?_))
        have hlog_v1 : Real.log ((v + 1 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
          Real.log_le_log hv1_pos (by exact_mod_cast (Nat.add_le_add hv_le_n (by decide : 1 ≤ 2)))
        have hlog_v1_nn : 0 ≤ Real.log ((v + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.succ_pos v)
        have hsum_log : Real.log ((v + 1 : ℕ) : ℝ) + Real.log (b : ℝ) ≤
            (Real.log (b : ℝ) + 1) * Real.log ((n + 2 : ℕ) : ℝ) := by
          have hbl : Real.log (b : ℝ) ≤ Real.log (b : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) :=
            le_mul_of_one_le_right hb_log_nn hlog_ge1
          linarith
        calc (t : ℝ) * (Real.log ((v + 1 : ℕ) : ℝ) + Real.log (b : ℝ))
            ≤ (n : ℝ) ^ (1 / (K : ℝ)) * ((Real.log (b : ℝ) + 1) * Real.log ((n + 2 : ℕ) : ℝ)) :=
              mul_le_mul ht_le hsum_log (add_nonneg hlog_v1_nn hb_log_nn) (by linarith)
          _ = (Real.log (b : ℝ) + 1) * F := by dsimp only [F]; ring
      let E0 : ℝ := (3 * C_prev + Real.log (b : ℝ) + 2) * F
      have hSub_E0 : (gSub : ℝ) ≤ Real.exp E0 := by
        refine hgSub_exp.trans (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hMid_E0 : (gMid : ℝ) ≤ Real.exp E0 := by
        refine hgMid_exp.trans (Real.exp_le_exp.2 ?_)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h1_E0 : (1 : ℝ) ≤ Real.exp E0 :=
        Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
      have h3_le : (3 : ℝ) ≤ Real.exp (10 * F) := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          have hm := mul_le_mul h1 h1 (by norm_num) (Real.exp_pos 1).le
          rw [← Real.exp_add] at hm
          norm_num at hm
          exact hm
        have h2_10 : (2 : ℝ) ≤ 10 * F := by linarith
        exact (by norm_num : (3 : ℝ) ≤ 4).trans (h2.trans (Real.exp_le_exp.2 h2_10))
      calc ((gSub + gMid + 1 : ℕ) : ℝ)
          = (gSub : ℝ) + (gMid : ℝ) + 1 := by push_cast; ring
        _ ≤ Real.exp E0 + Real.exp E0 + Real.exp E0 := by linarith
        _ = 3 * Real.exp E0 := by ring
        _ ≤ Real.exp (10 * F) * Real.exp E0 :=
            mul_le_mul_of_nonneg_right h3_le (Real.exp_pos E0).le
        _ = Real.exp (C_new * (n : ℝ) ^ (1 / (K : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [C_new, E0, F]; ring
    · -- Depth: `fullBase.depth + 1 ≤ (s + 1) + 3`.
      have hfb_dep : fullBase.depth ≤ s + 3 :=
        (addModLayer_depth_le concatBase midLine gMid le_rfl).trans
          (Nat.add_le_add_right hconcat_dep 1)
      omega
    · -- `UsesModulusDvd (Program.gate fullBase topLine) m`.
      have hfb_dvd : UsesModulusDvd fullBase m :=
        addModLayer_usesModulusDvd concatBase midLine gMid le_rfl hconcat_dvd
          (fun _ => ⟨hb_prime.pos, hb_dvd⟩)
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Program.lines_gate_last, topLine]
        exact ⟨ha_prime.pos, ha_dvd⟩
      · rw [Program.lines_gate_castSucc]
        exact hfb_dvd j'
    · -- Output linear sum modulo `a` equals `(f x).toNat`.
      intro x
      have hmod_a : topLine.op.modulus = a := rfl
      rw [hmod_a]
      simp only [topLine]
      -- Evaluate each middle `MOD_b` gate.
      have hmid_eval : ∀ (Tvec : {Tvec : Fin t → Fin (v + 1) // Tvec ∈ validTuples})
          (c : Fin t → Fin b),
          fullBase.trace modInterpretation x (.gate (Fin.natAdd gSub (eMid.symm (Tvec, c)))) =
            decide ((∑ j : Fin t, (c j).val *
              (BitString.weight (fun i =>
                  (subBase j (Tvec.1 j)).trace modInterpretation x
                    ((subTop j (Tvec.1 j)).wires i)) +
                (subTop j (Tvec.1 j)).op.constOnes)) % b ≠ 0) := by
        intro Tvec c
        rw [addModLayer_trace_new]
        have hmid_eq : midLine (eMid.symm (Tvec, c)) =
            weightedModLine b (∑ j : Fin t, (c j).val * (subTop j (Tvec.1 j)).op.constOnes)
              (fun p : Σ j : Fin t, Fin (subTop j (Tvec.1 j)).op.arity => (c p.1).val)
              (fun p : Σ j : Fin t, Fin (subTop j (Tvec.1 j)).op.arity =>
                embPair (ePair.symm (p.1, Tvec.1 p.1))
                  (by rw [Equiv.apply_symm_apply]; exact (subTop p.1 (Tvec.1 p.1)).wires p.2)) := by
          dsimp only [midLine]
          generalize h : eMid (eMid.symm (Tvec, c)) = tc
          have htc : tc = (Tvec, c) := h ▸ Equiv.apply_symm_apply eMid (Tvec, c)
          subst htc
          rfl
        rw [hmid_eq]
        simp only [Line.eval, modInterpretation_apply]
        have hwt_mid :
            BitString.weight (Wire.elim x (concatBase.eval modInterpretation x) ∘
              (weightedModLine b
                (∑ j : Fin t, (c j).val * (subTop j (Tvec.1 j)).op.constOnes)
                (fun p : Σ j : Fin t, Fin (subTop j (Tvec.1 j)).op.arity => (c p.1).val)
                (fun p : Σ j : Fin t, Fin (subTop j (Tvec.1 j)).op.arity =>
                  embPair (ePair.symm (p.1, Tvec.1 p.1))
                    (by rw [Equiv.apply_symm_apply];
                        exact (subTop p.1 (Tvec.1 p.1)).wires p.2))).wires) =
              ∑ p : Σ j : Fin t, Fin (subTop j (Tvec.1 j)).op.arity, (c p.1).val *
                (concatBase.trace modInterpretation x
                  (embPair (ePair.symm (p.1, Tvec.1 p.1))
                    (by rw [Equiv.apply_symm_apply];
                        exact (subTop p.1 (Tvec.1 p.1)).wires p.2))).toNat :=
          weightedModLine_weight b _ _ _ concatBase x
        rw [hwt_mid, Fintype.sum_sigma]
        congr 1; congr 1; congr 1
        rw [weightedModLine_op]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_add, BitString.weight_eq_sum_toNat, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have htr := htrPair x (ePair.symm (j, Tvec.1 j))
          (by rw [Equiv.apply_symm_apply]; exact (subTop j (Tvec.1 j)).wires i)
        rw [htr]
        congr 1
        have hcast : ∀ (jt : Fin t × Fin (v + 1)) (h : jt = (j, Tvec.1 j))
            (heq : Wire n (gj jt.1 jt.2) = Wire n (gj j (Tvec.1 j))),
            (subBase jt.1 jt.2).trace modInterpretation x
              (heq.mpr ((subTop j (Tvec.1 j)).wires i)) =
            (subBase j (Tvec.1 j)).trace modInterpretation x ((subTop j (Tvec.1 j)).wires i) := by
          rintro _ rfl _; rfl
        exact hcast _ (Equiv.apply_symm_apply ePair (j, Tvec.1 j)) _
      have hsum_group : (∑ mIdx : Fin gMid, (w_top (eMid mIdx).2).val *
            (fullBase.trace modInterpretation x (.gate (Fin.natAdd gSub mIdx))).toNat) +
            #validTuples * w0_top.val =
          ∑ Tvec ∈ validTuples, (w0_top.val + ∑ c : Fin t → Fin b, (w_top c).val *
            (if (∑ j : Fin t, (c j).val *
              (BitString.weight (fun i =>
                  (subBase j (Tvec j)).trace modInterpretation x ((subTop j (Tvec j)).wires i)) +
                (subTop j (Tvec j)).op.constOnes)) % b ≠ 0
            then 1 else 0)) := by
        rw [← Equiv.sum_comp eMid.symm]
        simp only [midKey, Fintype.sum_prod_type, Equiv.apply_symm_apply]
        rw [Finset.sum_coe_sort_eq_attach]
        have hconst : #validTuples * w0_top.val = ∑ _Tvec ∈ validTuples.attach, w0_top.val := by
          simp [Finset.sum_const, smul_eq_mul]
        rw [hconst, add_comm, ← Finset.sum_add_distrib]
        rw [← Finset.sum_attach (s := validTuples)]
        refine Finset.sum_congr rfl fun Tvec _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hmid_eval Tvec c]
        by_cases h : (∑ j : Fin t, (c j).val *
            (BitString.weight (fun i =>
                (subBase j (Tvec.1 j)).trace modInterpretation x ((subTop j (Tvec.1 j)).wires i)) +
              (subTop j (Tvec.1 j)).op.constOnes)) % b ≠ 0 <;>
          simp [h]
      have hwt_top :
          BitString.weight (fun i => fullBase.trace modInterpretation x
            ((weightedModLine a (#validTuples * w0_top.val)
              (fun mIdx : Fin gMid => (w_top (eMid mIdx).2).val)
              (fun mIdx : Fin gMid => Wire.gate (Fin.natAdd gSub mIdx))).wires i)) =
            ∑ mIdx : Fin gMid, (w_top (eMid mIdx).2).val *
              (fullBase.trace modInterpretation x (.gate (Fin.natAdd gSub mIdx))).toNat :=
        weightedModLine_weight a _ _ _ fullBase x
      have hconst_top :
          (weightedModLine a (#validTuples * w0_top.val)
            (fun mIdx : Fin gMid => (w_top (eMid mIdx).2).val)
            (fun mIdx : Fin gMid =>
              (Wire.gate (Fin.natAdd gSub mIdx) : Wire n (gSub + gMid)))).op.constOnes =
            #validTuples * w0_top.val := rfl
      rw [hwt_top, hconst_top, hsum_group, Finset.sum_nat_mod]
      have hterm_mod : ∀ Tvec ∈ validTuples,
          (w0_top.val + ∑ c : Fin t → Fin b, (w_top c).val *
            (if (∑ j : Fin t, (c j).val *
              (BitString.weight (fun i =>
                  (subBase j (Tvec j)).trace modInterpretation x ((subTop j (Tvec j)).wires i)) +
                (subTop j (Tvec j)).op.constOnes)) % b ≠ 0
            then 1 else 0)) % a =
          if ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val then 1 else 0 := by
        intro Tvec _
        rw [hw_top]
        have hiff : (∀ j : Fin t,
              decide ((BitString.weight (fun i =>
                  (subBase j (Tvec j)).trace modInterpretation x ((subTop j (Tvec j)).wires i)) +
                (subTop j (Tvec j)).op.constOnes) % b ≠ 0) = true) ↔
            (∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val) := by
          refine forall_congr' fun j => ?_
          rw [hsub_sum j (Tvec j) x]
          simp only [emaj_eq]
          by_cases h : BitString.weight (fun i : Fin (blockSize n t j) =>
              x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val <;> simp [h]
        by_cases h : ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
            x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val
        · have h' := hiff.2 h; simp only [h', h]
        · have h' : ¬ ∀ j : Fin t,
              decide ((BitString.weight (fun i =>
                  (subBase j (Tvec j)).trace modInterpretation x ((subTop j (Tvec j)).wires i)) +
                (subTop j (Tvec j)).op.constOnes) % b ≠ 0) = true := fun ha => h (hiff.1 ha)
          simp only [h', h, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm_mod]
      let Tx : Fin t → Fin (v + 1) := fun j =>
        ⟨BitString.weight (fun i : Fin (blockSize n t j) =>
            x ⟨j.val * v + i.val, blockIdx_lt j i⟩),
          Nat.lt_succ_of_le ((BitString.weight_le _).trans (by
            rw [Fintype.card_fin]; exact blockSize_le j))⟩
      have hTx_sum : ∑ j : Fin t, (Tx j).val = BitString.weight x := sum_blockWeight hn ht x
      have hmatch : ∀ Tvec : Fin t → Fin (v + 1),
          (∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
            x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val) ↔ Tvec = Tx := by
        intro Tvec
        constructor
        · intro h; funext j; exact Fin.ext (h j).symm
        · intro h j; rw [h]
      have hsum_ind : (∑ Tvec ∈ validTuples,
            if ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
                x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val then 1 else 0) =
          (f x).toNat := by
        have hconv : ∀ Tvec ∈ validTuples,
            (if ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
                x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val then 1 else 0) =
            (if Tvec = Tx then 1 else 0) := fun Tvec _ => by
          by_cases h : Tvec = Tx
          · have h' := (hmatch Tvec).2 h; simp [h', h]
          · have h' : ¬ ∀ j : Fin t, BitString.weight (fun i : Fin (blockSize n t j) =>
                x ⟨j.val * v + i.val, blockIdx_lt j i⟩) = (Tvec j).val :=
              fun ha => h ((hmatch Tvec).1 ha)
            simp only [h', h, ↓reduceIte]
        rw [Finset.sum_congr rfl hconv, Finset.sum_ite_eq']
        by_cases hfx : f x = true
        · have hTx_mem : Tx ∈ validTuples := by
            rw [mem_filter]
            exact ⟨mem_univ _, by rw [hTx_sum, ← hfg x, hfx]⟩
          simp [hTx_mem, hfx]
        · have hTx_nmem : Tx ∉ validTuples := by
            rw [mem_filter]
            intro ⟨_, hg⟩
            rw [hTx_sum, ← hfg x] at hg
            exact hfx hg
          have hfalse : f x = false := Bool.eq_false_iff.2 hfx
          simp [hTx_nmem, hfalse]
      rw [hsum_ind]
      have hlt : (f x).toNat < a := lt_of_le_of_lt (by cases f x <;> decide) ha_prime.one_lt
      exact Nat.mod_eq_of_lt hlt

/-- **Theorem 2**: Let `d ≥ 3` be an integer and let `m` be a product of `r ≥ 2` distinct primes.
Then every symmetric Boolean function on `n ≥ 1` bits can be computed by a depth-`d` `MOD_m`
circuit of size `exp(O(n ^ (1 / (r + d - 3)) * log (n + 2)))`. -/
theorem theorem2_depth_d_cc0_symmetric {d m : ℕ} (hd : 3 ≤ d)
    (Qm : Finset ℕ) (hQm : ∀ r ∈ Qm, r.Prime) (hr2 : 2 ≤ #Qm) (hm_eq : m = ∏ r ∈ Qm, r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_hn : 1 ≤ n) (f : BitString n → Bool),
      BooleanFunction.IsSymmetric f →
      ∃ (g : ℕ) (prog : Program modSignature n (g + 1)),
        ((g + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (n : ℝ) ^ (1 / ((#Qm + d - 3 : ℕ) : ℝ)) * Real.log ((n + 2 : ℕ) : ℝ)) ∧
        prog.depth ≤ d ∧
        UsesModulus prog m ∧
        Circuit.Computes ⟨prog, fun _ : Fin 1 => .gate (Fin.last g)⟩ modInterpretation
          (fun x (_ : Fin 1) => f x) := by
  have hm_pos : 0 < m := hm_eq ▸ Finset.prod_pos fun r hr => (hQm r hr).pos
  obtain ⟨p, hp_mem, q, hq_mem, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < #Qm)
  obtain ⟨C, hC, hmain⟩ := theorem2_inductive Qm hQm hm_eq hp_mem hq_mem hpq (d - 3)
  have hexp_eq : #Qm + (d - 3) = #Qm + d - 3 := by omega
  refine ⟨C, hC, fun n hn f hf => ?_⟩
  obtain ⟨g, base, topLine, hsz, hdep, hdvd, hmod, hsum⟩ := hmain n hn f hf
  rw [hexp_eq] at hsz
  let rawProg := Program.gate base topLine
  have hraw_dep : rawProg.depth ≤ d := by
    rw [Program.depth_gate, max_le_iff]
    refine ⟨by omega, ?_⟩
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hd_eq]
    refine (Line.depth_le_add_one_iff _ _).2 fun a => ?_
    have := Program.wireDepths_le_depth base (topLine.wires a)
    omega
  have hraw_comp : Circuit.Computes ⟨rawProg, fun _ : Fin 1 => .gate (Fin.last g)⟩
      modInterpretation (fun x (_ : Fin 1) => f x) := by
    intro x; funext i; fin_cases i
    simp only [circuit_eval_apply, rawProg, Program.trace_gateWire,
      Program.gateFunction, Program.eval_gate_last, Line.eval, modInterpretation_apply]
    change decide ((BitString.weight (fun a => base.trace modInterpretation x (topLine.wires a)) +
      topLine.op.constOnes) % topLine.op.modulus ≠ 0) = f x
    rw [hsum x]
    cases f x <;> decide
  let lifted := liftModProgram m rawProg
  have hlift_dep : lifted.depth ≤ d := by
    have hwd := wireDepths_liftModProgram hm_pos rawProg hdvd
    rw [Program.depth_le_iff]
    intro j
    have hj := hwd (.gate j)
    rw [Program.wireDepths_gateWire, Program.wireDepths_gateWire] at hj
    rw [hj]
    exact (Program.depths_le_depth rawProg j).trans hraw_dep
  have hlift_comp : Circuit.Computes ⟨lifted, fun _ : Fin 1 => .gate (Fin.last g)⟩
      modInterpretation (fun x (_ : Fin 1) => f x) := by
    intro x; funext i; fin_cases i
    have htr := trace_liftModProgram_mod hm_pos rawProg hdvd x (.gate (Fin.last g))
    have hc := congrFun (hraw_comp x) 0
    simpa [circuit_eval_apply] using htr.trans hc
  exact ⟨g, lifted, hsz, hlift_dep, usesModulus_liftModProgram m rawProg, hlift_comp⟩

end Papers.lipics_itcs_2022_38
