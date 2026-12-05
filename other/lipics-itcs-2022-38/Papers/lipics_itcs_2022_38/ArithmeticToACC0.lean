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

public import Papers.lipics_itcs_2022_38.ArithmeticCircuits
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Translating Arithmetic Circuits to AC⁰[m] (Lemmas 20, 21 and Theorem 22)

This module proves the arithmetic-to-Boolean circuit translations from Section 4 of
*Smaller ACC0 Circuits for Symmetric Functions*:

* **Lemma 20** (`lemma20_arithmetic_to_ac0mod`): translating a depth-`2 * h` alternating
  arithmetic circuit over `ZMod p` of size `s` into an `AC⁰[p * (p - 1)]` circuit of
  `extGateCost`-depth `≤ 3 * h` and size `O(s * p)`.
* **Lemma 21** (`lemma21_arithmetic_to_ac0mod_rad`): replacing `MOD_{p-1}` by
  `AND ∘ MOD_{rad(p-1)}` via Lucas' theorem (Theorem 11), CRT, and Proposition 10 to obtain an
  `AC⁰[p * rad(p - 1)]` circuit of `extGateCost`-depth `≤ 3 * h` and size `O_p((s * p)^{p - 1})`.
* **Theorem 22** (`theorem22_ac0_42_mod_m`): for `6 ∣ d`, `α ∈ (0, 1]`, and
  `m = 2^s * 3^t * 7^u` with `s = ⌈3α log₂ n / 7⌉`, `t = ⌈2α log₃ n / 7⌉`, `u = ⌈2α log₇ n / 7⌉`,
  an `AND`-rooted `AC⁰[42]` circuit of `extGateCost`-depth `≤ d + 1` and size
  `exp(O_d(n^{6α/(7d)} * log (n + 2)))` testing divisibility by `m`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Helper Number-Theoretic Lemmas (Discrete Log, Radical, Divisibility by Prime Powers) -/

/-- Radical of a natural number: the product of its distinct prime factors. -/
@[expose] def natRad (k : ℕ) : ℕ :=
  ∏ q ∈ k.primeFactors, q

theorem natRad_eq (k : ℕ) : natRad k = ∏ q ∈ k.primeFactors, q := rfl

/-- For `k ≥ 1`, `natRad k` is positive and divides `k`. -/
theorem natRad_pos (k : ℕ) : 0 < natRad k :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

/-- Every prime factor of `k` divides `natRad k`. -/
theorem dvd_natRad_of_mem_primeFactors {k q : ℕ} (hq : q ∈ k.primeFactors) : q ∣ natRad k :=
  Finset.dvd_prod_of_mem _ hq

/-- If `p` is prime, then `p` is coprime to `natRad (p - 1)`. -/
theorem coprime_prime_natRad_pred {p : ℕ} (hp : p.Prime) : Nat.Coprime p (natRad (p - 1)) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ p - 1 := Nat.dvd_of_mem_primeFactors hq
  have hqlt : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hqdvd)
    (by have := hp.two_le; omega)
  exact (hp.coprime_iff_not_dvd.2 fun hd => absurd (Nat.le_of_dvd hqp.pos hd) (not_le_of_gt hqlt))

/-- Discrete logarithm in `(ZMod p)ˣ` for an odd prime `p`: there exists `dlog : Fin p → ℕ` with
`dlog 0 = 0`, `dlog r < p - 1` for all `r`, and for every nonzero `u, v : Fin p`,
multiplication corresponds to addition of `dlog` modulo `p - 1`. -/
theorem exists_dlog_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ (gen : (ZMod p)ˣ) (dlog : Fin p → ℕ),
      dlog ⟨0, hp.pos⟩ = 0 ∧
      (∀ r : Fin p, dlog r < p - 1) ∧
      (∀ r : Fin p, r.val ≠ 0 → ((gen : ZMod p) ^ dlog r) = (r.val : ZMod p)) ∧
      (∀ (k : ℕ) (r : Fin p), r.val ≠ 0 →
        (((gen : ZMod p) ^ k = (r.val : ZMod p)) ↔ k % (p - 1) = dlog r)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf gen = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hmem : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, k < p - 1 ∧ gen ^ k = u := by
    intro u
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hgen u)
    let k : ℕ := (z % ((p - 1 : ℕ) : ℤ)).toNat
    have hk_lt : k < p - 1 := by
      have hpos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
      have hlt : z % ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos z hpos
      have hnn : 0 ≤ z % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg z hpos.ne'
      omega
    have hz_mod : (k : ℤ) = z % ((p - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    refine ⟨k, hk_lt, ?_⟩
    rw [← zpow_natCast, hz_mod, ← hord, zpow_mod_orderOf, hz]
  have hval_ne : ∀ r : Fin p, r.val ≠ 0 → (r.val : ZMod p) ≠ 0 := fun r hr h0 => by
    have hd : p ∣ r.val := (ZMod.natCast_eq_zero_iff r.val p).1 h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd) (not_le_of_gt r.isLt)
  let dlog : Fin p → ℕ := fun r =>
    if hr : r.val = 0 then 0
    else Classical.choose (hmem (Units.mk0 (r.val : ZMod p) (hval_ne r hr)))
  refine ⟨gen, dlog, by simp [dlog], ?_, ?_, ?_⟩
  · intro r
    dsimp only [dlog]
    split_ifs with hr
    · omega
    · exact (Classical.choose_spec (hmem (Units.mk0 (r.val : ZMod p) (hval_ne r hr)))).1
  · intro r hr
    dsimp only [dlog]
    simp only [hr, ↓reduceDIte]
    have hspec := (Classical.choose_spec (hmem (Units.mk0 (r.val : ZMod p) (hval_ne r hr)))).2
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hspec
    simpa using this
  · intro k r hr
    have hpow_r : ((gen : ZMod p) ^ dlog r) = (r.val : ZMod p) := by
      dsimp only [dlog]; simp only [hr, ↓reduceDIte]
      have hspec := (Classical.choose_spec (hmem (Units.mk0 (r.val : ZMod p) (hval_ne r hr)))).2
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hspec
    have hdlt : dlog r < p - 1 := by
      dsimp only [dlog]; simp only [hr, ↓reduceDIte]
      exact (Classical.choose_spec (hmem (Units.mk0 (r.val : ZMod p) (hval_ne r hr)))).1
    rw [← hpow_r]
    have hiff : ((gen : ZMod p) ^ k = (gen : ZMod p) ^ dlog r) ↔ gen ^ k = gen ^ dlog r := by
      constructor
      · intro h; ext; simpa using h
      · intro h; simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
    rw [hiff, pow_eq_pow_iff_modEq, hord, Nat.ModEq, Nat.mod_eq_of_lt hdlt]

/-- Base-`q` divisibility characterization: for a prime `q`, `q ^ e ∣ N` iff
`(N / q ^ j) % q = 0` for all `j < e`. -/
theorem prime_pow_dvd_iff_digits_zero {q : ℕ} (hq : q.Prime) (e N : ℕ) :
    q ^ e ∣ N ↔ ∀ j : ℕ, j < e → (N / q ^ j) % q = 0 := by
  induction e generalizing N with
  | zero => simp
  | succ e ih =>
    constructor
    · intro hd j hj
      have hqN : q ∣ N := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero e)) hd
      cases j with
      | zero => simpa using Nat.mod_eq_zero_of_dvd hqN
      | succ j' =>
        have hd' : q ^ e ∣ N / q := by
          obtain ⟨m, rfl⟩ := hd
          have hm : q ^ (e + 1) * m / q = q ^ e * m := by
            rw [pow_succ', mul_assoc, Nat.mul_div_right _ hq.pos]
          rw [hm]; exact dvd_mul_right _ _
        have hdiv : N / q ^ (j' + 1) = (N / q) / q ^ j' := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact (ih (N / q)).1 hd' j' (by omega)
    · intro h
      have h0 : N % q = 0 := by simpa using h 0 (Nat.succ_pos e)
      have hqN : q ∣ N := Nat.dvd_of_mod_eq_zero h0
      have hd' : q ^ e ∣ N / q := (ih (N / q)).2 fun j' hj' => by
        have hdiv : (N / q) / q ^ j' = N / q ^ (j' + 1) := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]
        exact h (j' + 1) (by omega)
      obtain ⟨m, hm⟩ := hd'
      refine ⟨m, ?_⟩
      have hN : N = q * (N / q) := (Nat.mul_div_cancel' hqN).symm
      rw [hN, hm, pow_succ', mul_assoc]

/-- Lucas + CRT divisibility criterion for `M ≥ 1`: `M ∣ BitString.weight y` iff for every prime
`q ∈ M.primeFactors` and every `j < M.factorization q`, the `q ^ j`-th elementary symmetric sum
of `y` is `0` modulo `q`. -/
theorem dvd_weight_iff_esymm_mod {M f : ℕ} (hM : 0 < M) (y : BitString f) :
    M ∣ BitString.weight y ↔
      ∀ q ∈ M.primeFactors, ∀ j : ℕ, j < M.factorization q →
        (∑ S ∈ (Finset.univ : Finset (Fin f)).powersetCard (q ^ j),
          ∏ u ∈ S, (y u).toNat) % q = 0 := by
  have hcrt : M ∣ BitString.weight y ↔
      ∀ q ∈ M.primeFactors, q ^ M.factorization q ∣ BitString.weight y := by
    constructor
    · intro h q hq
      exact dvd_trans (Nat.ordProj_dvd M q) h
    · intro h
      have hprod : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M := by
        rw [← Nat.support_factorization M]
        exact Nat.prod_factorization_pow_eq_self hM.ne'
      rw [← hprod]
      have hprod_dvd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
          (∀ q ∈ s, q ^ M.factorization q ∣ BitString.weight y) →
          (∏ q ∈ s, q ^ M.factorization q) ∣ BitString.weight y := by
        intro s
        induction s using Finset.induction with
        | empty => intros; simp
        | @insert q s hqs ih =>
          intro hpr hd
          rw [Finset.prod_insert hqs]
          have hcop : Nat.Coprime (q ^ M.factorization q) (∏ r ∈ s, r ^ M.factorization r) :=
            Nat.Coprime.prod_right fun r hr =>
              ((Nat.coprime_primes (hpr q (Finset.mem_insert_self q s))
                (hpr r (Finset.mem_insert_of_mem hr))).2
                (fun heq => hqs (heq ▸ hr))).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (hd q (Finset.mem_insert_self q s))
            (ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))
              (fun r hr => hd r (Finset.mem_insert_of_mem hr)))
      exact hprod_dvd M.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq) h
  rw [hcrt]
  refine forall₂_congr fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [prime_pow_dvd_iff_digits_zero hqp]
  refine forall₂_congr fun j _ => ?_
  have hluc := theorem11_lucas_prime_pow hqp (BitString.weight y) j
  have hcard : (∑ S ∈ (Finset.univ : Finset (Fin f)).powersetCard (q ^ j),
      ∏ u ∈ S, (y u).toNat) = (BitString.weight y).choose (q ^ j) := by
    have hterm : ∀ S : Finset (Fin f),
        (∏ u ∈ S, (y u).toNat) = if S ⊆ Finset.univ.filter (fun u => y u = true) then 1 else 0 := by
      intro S
      by_cases hsub : S ⊆ Finset.univ.filter (fun u => y u = true)
      · rw [ite_eq_left_iff.2 fun ha => absurd hsub ha]
        refine Finset.prod_eq_one fun u hu => ?_
        have := (Finset.mem_filter.1 (hsub hu)).2
        simp [this]
      · rw [ite_eq_right_iff.2 fun ha => absurd ha hsub]
        rw [Finset.not_subset] at hsub
        obtain ⟨u, huS, huF⟩ := hsub
        have hfalse : y u = false := by
          cases hy : y u
          · rfl
          · exfalso; exact huF (Finset.mem_filter.2 ⟨Finset.mem_univ u, hy⟩)
        exact Finset.prod_eq_zero huS (by simp [hfalse])
    rw [Finset.sum_congr rfl fun S _ => hterm S, ← Finset.card_filter]
    have hfilt_eq :
        ((Finset.univ : Finset (Fin f)).powersetCard (q ^ j)).filter
          (fun S => S ⊆ Finset.univ.filter (fun u => y u = true)) =
        (Finset.univ.filter (fun u => y u = true)).powersetCard (q ^ j) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto
    rw [hfilt_eq, Finset.card_powersetCard]
    rfl
  rw [hcard, hluc]

/-! ### Direct `ZMod 2` Translation into `AC⁰[2 * mult]` -/

/-- Direct translation of an alternating arithmetic circuit over `ZMod 2` of depth `2 * h` into an
`AC⁰[2 * mult]` circuit (`0 < mult`) of `extGateCost`-depth `≤ 2 * h` and size `≤ 2 * C.size + 3`.
-/
theorem arith_to_ac0mod_two {n h mult : ℕ} (hn : 1 ≤ n) (_hh : 1 ≤ h) (hmult : 0 < mult)
    (C : AltArithCircuit 2 n h) :
    ∃ (C' : Circuit Unbounded.extSignature n 1),
      C'.size ≤ 2 * C.size + 3 ∧
      C'.depthWith extGateCost ≤ 2 * h ∧
      C'.Computes (Unbounded.extInterpretation (modGate (2 * mult)))
        (fun x _ => decide (C.evalBool x ≠ 0)) := by
  let interp := Unbounded.extInterpretation (modGate (2 * mult))
  have buildLayer : ∀ {k out : ℕ} (L : AltArithLayer 2 n k out),
      ∃ (g : ℕ) (P : Program Unbounded.extSignature n g) (notG : Fin g)
        (outW : Fin out → Wire n g),
        g ≤ 2 * L.size + 2 ∧
        (∀ x : BitString n, P.trace interp x (.gate notG) = !(x ⟨0, hn⟩)) ∧
        P.wireDepthsWith extGateCost (.gate notG) = 0 ∧
        (∀ j : Fin out, P.wireDepthsWith extGateCost (outW j) ≤ 2 * k) ∧
        (∀ (x : BitString n) (j : Fin out),
          P.trace interp x (outW j) = decide (L.eval (fun i => ((x i).toNat : ZMod 2)) j ≠ 0)) := by
    intro k out L
    induction L with
    | inputs =>
      refine ⟨1, extConstNot n hn, ⟨0, by omega⟩, fun i => Wire.input i,
        by simp, fun x => extConstNot_trace _ n hn x,
        extConstNot_wireDepth n hn, fun _ => by simp, fun x i => ?_⟩
      simp only [Program.trace_input, AltArithLayer.eval_inputs]
      have hb : ∀ b : Bool, b = decide ((b.toNat : ZMod 2) ≠ 0) := by decide
      exact hb (x i)
    | @step k prev base mCount aCount mulGates addGates ih =>
      obtain ⟨g0, P0, notG0, prevW, hg0, hnot0, hnotD0, hdep0, hev0⟩ := ih
      -- Add 1 constant-`false` wire (`x_0 ∧ ¬ x_0`) + `mCount` `AND` gates for `mulGates`.
      let mulLs (j : Fin mCount) : Line Unbounded.extSignature n g0 :=
        if (mulGates j).const = 0 then
          ⟨.ac (.and 2), fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0⟩
        else
          ⟨.ac (.and (mulGates j).arity), fun a => prevW ((mulGates j).wires a)⟩
      let P1 : Program Unbounded.extSignature n (g0 + mCount) :=
        addExtLayer P0 mulLs mCount le_rfl
      let notG1 : Fin (g0 + mCount) := Fin.castAdd mCount notG0
      have hnot1 : ∀ x : BitString n, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩) := fun x => by
        have hw : (Wire.gate notG1 : Wire n (g0 + mCount)) = (Wire.gate notG0).castAdd mCount := rfl
        rw [hw, addExtLayer_trace_base, hnot0]
      have hnotD1 : P1.wireDepthsWith extGateCost (.gate notG1) = 0 := by
        have hw : (Wire.gate notG1 : Wire n (g0 + mCount)) = (Wire.gate notG0).castAdd mCount := rfl
        rw [hw, addExtLayer_wireDepthsWith_base, hnotD0]
      have hmul_ev : ∀ (x : BitString n) (j : Fin mCount),
          P1.trace interp x (.gate (Fin.natAdd g0 j)) =
            decide ((mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod 2)) ≠ 0) := by
        intro x j
        rw [addExtLayer_trace_new]
        simp only [Fin.eta, mulLs]
        by_cases hc0 : (mulGates j).const = 0
        · simp only [hc0, ↓reduceIte, ArithMulGate.eval_eq, zero_mul, ne_eq, not_true_eq_false,
            decide_false]
          change decide (∀ a : Fin 2, P0.trace interp x
              (if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0) = true) = false
          rw [decide_eq_false_iff_not]
          intro hall
          have h0 := hall ⟨0, by omega⟩
          have h1 := hall ⟨1, by omega⟩
          simp only [↓reduceIte, one_ne_zero, Program.trace_input, hnot0] at h0 h1
          rw [h0] at h1; cases h1
        · simp only [hc0, ↓reduceIte]
          change decide (∀ a : Fin (mulGates j).arity,
              P0.trace interp x (prevW ((mulGates j).wires a)) = true) = _
          have hc1 : (mulGates j).const = 1 := by
            have hlt : (mulGates j).const.val < 2 := ZMod.val_lt _
            have hne0 : (mulGates j).const.val ≠ 0 := fun h0 => hc0 (by
              rw [← ZMod.natCast_zmod_val (mulGates j).const, h0]; rfl)
            have hv1 : (mulGates j).const.val = 1 := by omega
            rw [← ZMod.natCast_zmod_val (mulGates j).const, hv1]; rfl
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          simp only [ArithMulGate.eval_eq, hc1, one_mul]
          constructor
          · intro hall hprod0
            obtain ⟨a, _, ha0⟩ := Finset.prod_eq_zero_iff.1 hprod0
            have ha := hall a
            rw [hev0, decide_eq_true_iff] at ha
            exact ha ha0
          · intro hne a
            rw [hev0, decide_eq_true_iff]
            intro ha0
            exact hne (Finset.prod_eq_zero (Finset.mem_univ a) ha0)
      have hmul_dep : ∀ j : Fin mCount,
          P1.wireDepthsWith extGateCost (.gate (Fin.natAdd g0 j)) ≤ 2 * k + 1 := fun j => by
        rw [addExtLayer_wireDepthsWith_new]
        simp only [Fin.eta, mulLs]
        split_ifs
        · refine (line_depthWith_le _ _ (2 * k) fun a => ?_).trans (by simp)
          dsimp only
          split_ifs
          · simp
          · simp [hnotD0]
        · refine (line_depthWith_le _ _ (2 * k) fun a => hdep0 _).trans (by simp)
      -- Add `aCount` `MOD_2` gates (simulated by `MOD_{2 * mult}`) for `addGates`.
      let addLs (a : Fin aCount) : Line Unbounded.extSignature n (g0 + mCount) :=
        weightedExtModLine hn notG1 mult (addGates a).const.val
          (fun t : Fin (addGates a).arity => ((addGates a).coeffs t).val)
          (fun t => Wire.gate (Fin.natAdd g0 ((addGates a).wires t)))
      let P2 : Program Unbounded.extSignature n (g0 + mCount + aCount) :=
        addExtLayer P1 addLs aCount le_rfl
      let notG2 : Fin (g0 + mCount + aCount) := Fin.castAdd aCount notG1
      refine ⟨g0 + mCount + aCount, P2, notG2, fun a => Wire.gate (Fin.natAdd (g0 + mCount) a),
        by simp only [AltArithLayer.size_step]; omega, ?_, ?_, ?_, ?_⟩
      · intro x
        have hw : (Wire.gate notG2 : Wire n (g0 + mCount + aCount)) =
            (Wire.gate notG1).castAdd aCount := rfl
        rw [hw, addExtLayer_trace_base, hnot1]
      · have hw : (Wire.gate notG2 : Wire n (g0 + mCount + aCount)) =
            (Wire.gate notG1).castAdd aCount := rfl
        rw [hw, addExtLayer_wireDepthsWith_base, hnotD1]
      · intro a
        rw [addExtLayer_wireDepthsWith_new]
        refine (weightedExtModLine_depthWith_le hn notG1 mult _ _ _ _ (2 * k + 1)
          (by simp) hnotD1 fun t => hmul_dep _).trans (by omega)
      · intro x a
        rw [addExtLayer_trace_new]
        simp only [Fin.eta, addLs]
        rw [weightedExtModLine_eval hmult hn notG1 _ _ P1 x (hnot1 x)]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
        simp only [AltArithLayer.eval_step, ArithAddGate.eval_eq]
        have hcast :
            (((addGates a).const.val + ∑ t : Fin (addGates a).arity,
              ((addGates a).coeffs t).val *
                (P1.trace interp x (.gate (Fin.natAdd g0 ((addGates a).wires t)))).toNat : ℕ) :
              ZMod 2) =
            (addGates a).const + ∑ t : Fin (addGates a).arity,
              (addGates a).coeffs t *
                (mulGates ((addGates a).wires t)).eval (base.eval fun i => ((x i).toNat : ZMod 2))
                  := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [ZMod.natCast_zmod_val, hmul_ev]
          congr 1
          have h01 : ∀ v : ZMod 2, ((decide (v ≠ 0)).toNat : ZMod 2) = v := by decide
          exact h01 _
        rw [← hcast]
        constructor
        · intro hne h0
          exact hne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).1 h0))
        · intro hne h0
          exact hne ((ZMod.natCast_eq_zero_iff _ 2).2 (Nat.dvd_of_mod_eq_zero h0))
  obtain ⟨g, P, _, outW, hg, _, _, hdep, hev⟩ := buildLayer C.layers
  let C' : Circuit Unbounded.extSignature n 1 :=
    { size := g, program := P, outputs := fun _ => outW C.output }
  refine ⟨C', by simp only [C', AltArithCircuit.size_eq]; omega,
    ?_, fun x => ?_⟩
  · rw [Circuit.depthWith_le_iff]
    intro _
    exact hdep C.output
  · funext _
    exact hev x C.output

/-! ### Lemma 20: Translating Depth-`2h` Arithmetic Circuits over `ZMod p` to `AC⁰[p(p-1)]` -/

/-- Scaled version of **Lemma 20**: for any prime `p`, `h ≥ 1`, `1 ≤ n`, and positive multiplier
`mult`, every alternating arithmetic circuit `C : AltArithCircuit p n h` translates to an
`AC⁰[p * (p - 1) * mult]` circuit of `extGateCost`-depth `≤ 3 * h` (in fact `≤ 3 * h - 1`) and
size `≤ 6 * p * (C.size + h + 1)` computing `decide (C.evalBool x ≠ 0)`. -/
theorem lemma20_arithmetic_to_ac0mod_scaled {p n h mult : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hh : 1 ≤ h) (hmult : 0 < mult) (C : AltArithCircuit p n h) :
    ∃ (C' : Circuit Unbounded.extSignature n 1),
      C'.size ≤ 6 * p * (C.size + h + 1) ∧
      C'.depthWith extGateCost ≤ 3 * h - 1 ∧
      C'.Computes (Unbounded.extInterpretation (modGate (p * (p - 1) * mult)))
        (fun x _ => decide (C.evalBool x ≠ 0)) := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨C', hsz, hdep, hcomp⟩ := arith_to_ac0mod_two hn hh hmult C
    refine ⟨C', hsz.trans (by omega), hdep.trans (by omega), ?_⟩
    simpa only [Nat.reduceSub, mul_one] using hcomp
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨gen, dlog, hdlog0, hdlog_lt, hdlog_pow, hdlog_iff⟩ := exists_dlog_zmod hp hp3
    let M : ℕ := p * (p - 1) * mult
    let interp := Unbounded.extInterpretation (modGate M)
    have hM_p : M = p * ((p - 1) * mult) := by dsimp only [M]; ring
    have hM_pm1 : M = (p - 1) * (p * mult) := by dsimp only [M]; ring
    have hpm1_pos : 0 < (p - 1) * mult := Nat.mul_pos (by omega) hmult
    have hpmult_pos : 0 < p * mult := Nat.mul_pos hp.pos hmult
    -- Inductive invariant for `k ≥ 1`: unary indicator wires `indW a r` for every output gate `a`
    -- of `L : AltArithLayer p n k out`, with `depthWith extGateCost ≤ 3 * k - 1`.
    have buildLayer : ∀ {k out : ℕ} (L : AltArithLayer p n k out), 1 ≤ k →
        ∃ (g : ℕ) (P : Program Unbounded.extSignature n g) (notG : Fin g)
          (indW : Fin out → Fin p → Wire n g),
          g ≤ 6 * p * (L.size + k) + 1 ∧
          (∀ x : BitString n, P.trace interp x (.gate notG) = !(x ⟨0, hn⟩)) ∧
          P.wireDepthsWith extGateCost (.gate notG) = 0 ∧
          (∀ a r, P.wireDepthsWith extGateCost (indW a r) ≤ 3 * k - 1) ∧
          (∀ (x : BitString n) (a : Fin out),
            P.trace interp x (indW a ⟨0, hp.pos⟩) =
              decide (L.eval (fun i => ((x i).toNat : ZMod p)) a ≠ 0) ∧
            ∀ r : Fin p, r.val ≠ 0 →
              P.trace interp x (indW a r) =
                decide (L.eval (fun i => ((x i).toNat : ZMod p)) a = (r.val : ZMod p))) := by
      intro k out L hk
      induction L with
      | inputs => omega
      | @step k' prev base mCount aCount mulGates addGates ih =>
        -- Helper: given a program `P1` with indicator wires `mulInd : Fin mCount → Fin p → Wire n
        -- g1`
        -- of depth `≤ Dmul` for `mulGates`, append the `addGates` layer (`MOD_p` + `NOT`) to reach
        -- depth `≤ Dmul + 1` with `2 * p * aCount` new gates.
        have appendAddLayer : ∀ {g1 Dmul : ℕ} (P1 : Program Unbounded.extSignature n g1)
            (notG1 : Fin g1) (mulInd : Fin mCount → Fin p → Wire n g1),
            (∀ x : BitString n, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩)) →
            P1.wireDepthsWith extGateCost (.gate notG1) = 0 →
            (∀ j r, P1.wireDepthsWith extGateCost (mulInd j r) ≤ Dmul) →
            (∀ (x : BitString n) (j : Fin mCount) (r : Fin p), r.val ≠ 0 →
              P1.trace interp x (mulInd j r) =
                decide ((mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) =
                  (r.val : ZMod p))) →
            ∃ (g2 : ℕ) (P2 : Program Unbounded.extSignature n g2) (notG2 : Fin g2)
              (addInd : Fin aCount → Fin p → Wire n g2),
              g2 = g1 + aCount * p + aCount * p ∧
              (∀ x : BitString n, P2.trace interp x (.gate notG2) = !(x ⟨0, hn⟩)) ∧
              P2.wireDepthsWith extGateCost (.gate notG2) = 0 ∧
              (∀ a r, P2.wireDepthsWith extGateCost (addInd a r) ≤ Dmul + 1) ∧
              (∀ (x : BitString n) (a : Fin aCount),
                P2.trace interp x (addInd a ⟨0, hp.pos⟩) =
                  decide ((addGates a).eval (fun j =>
                    (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))) ≠ 0) ∧
                ∀ r : Fin p, r.val ≠ 0 →
                  P2.trace interp x (addInd a r) =
                    decide ((addGates a).eval (fun j =>
                      (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))) =
                        (r.val : ZMod p))) := by
          intro g1 Dmul P1 notG1 mulInd hnot1 hnotD1 hmulD hmulEv
          let eAP : Fin (aCount * p) ≃ Fin aCount × Fin p := finProdFinEquiv.symm
          let modLs (idx : Fin (aCount * p)) : Line Unbounded.extSignature n g1 :=
            let (a, r) := eAP idx
            weightedExtModLine hn notG1 ((p - 1) * mult)
              (((addGates a).const.val + (p - r.val) % p) % p)
              (fun pair : Fin (addGates a).arity × Fin p =>
                if pair.2.val = 0 then 0 else ((addGates a).coeffs pair.1).val * pair.2.val)
              (fun pair => mulInd ((addGates a).wires pair.1) pair.2)
          let P1a := addExtLayer P1 modLs (aCount * p) le_rfl
          let notG1a : Fin (g1 + aCount * p) := Fin.castAdd (aCount * p) notG1
          let notLs (idx : Fin (aCount * p)) : Line Unbounded.extSignature n (g1 + aCount * p) :=
            ⟨.ac .not, fun _ => Wire.gate (Fin.natAdd g1 idx)⟩
          let P2 := addExtLayer P1a notLs (aCount * p) le_rfl
          let notG2 : Fin (g1 + aCount * p + aCount * p) := Fin.castAdd (aCount * p) notG1a
          let addInd (a : Fin aCount) (r : Fin p) : Wire n (g1 + aCount * p + aCount * p) :=
            if r.val = 0 then
              Wire.gate (Fin.castAdd (aCount * p) (Fin.natAdd g1 (eAP.symm (a, r))))
            else
              Wire.gate (Fin.natAdd (g1 + aCount * p) (eAP.symm (a, r)))
          refine ⟨g1 + aCount * p + aCount * p, P2, notG2, addInd, rfl, ?_, ?_, ?_, ?_⟩
          · intro x
            have h1 : (Wire.gate notG2 : Wire n _) = (Wire.gate notG1a).castAdd _ := rfl
            have h2 : (Wire.gate notG1a : Wire n _) = (Wire.gate notG1).castAdd _ := rfl
            rw [h1, addExtLayer_trace_base, h2, addExtLayer_trace_base, hnot1]
          · have h1 : (Wire.gate notG2 : Wire n _) = (Wire.gate notG1a).castAdd _ := rfl
            have h2 : (Wire.gate notG1a : Wire n _) = (Wire.gate notG1).castAdd _ := rfl
            rw [h1, addExtLayer_wireDepthsWith_base, h2, addExtLayer_wireDepthsWith_base, hnotD1]
          · intro a r
            have hmodD : P1a.wireDepthsWith extGateCost (.gate (Fin.natAdd g1 (eAP.symm (a, r)))) ≤
                Dmul + 1 := by
              rw [addExtLayer_wireDepthsWith_new]
              simp only [Fin.eta, modLs, Equiv.apply_symm_apply]
              exact weightedExtModLine_depthWith_le hn notG1 _ _ _ _ _ Dmul (by simp) hnotD1
                (fun pair => hmulD _ _)
            dsimp only [addInd]
            split_ifs
            · have hcast : (Wire.gate (Fin.castAdd (aCount * p)
                  (Fin.natAdd g1 (eAP.symm (a, r)))) : Wire n _) =
                  (Wire.gate (Fin.natAdd g1 (eAP.symm (a, r)))).castAdd _ := rfl
              rw [hcast, addExtLayer_wireDepthsWith_base]
              exact hmodD
            · rw [addExtLayer_wireDepthsWith_new]
              simp only [Fin.eta, notLs]
              exact (line_depthWith_le _ _ (Dmul + 1) fun _ => hmodD).trans
                (by simp)
          · intro x a
            -- Evaluate the `MOD_p` gate for `(a, r)` via unary reconstruction of each `mulGates`.
            have hmod_ev : ∀ r : Fin p,
                P1a.trace interp x (.gate (Fin.natAdd g1 (eAP.symm (a, r)))) =
                  decide ((addGates a).eval (fun j =>
                    (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))) ≠
                      (r.val : ZMod p)) := by
              intro r
              rw [addExtLayer_trace_new]
              dsimp only [Fin.eta, modLs]
              have hmod_at : ∀ p0 : Fin aCount × Fin p, p0 = (a, r) →
                  (match p0 with
                  | (a', r') =>
                    weightedExtModLine hn notG1 ((p - 1) * mult)
                      (((addGates a').const.val + (p - r'.val) % p) % p)
                      (fun pair : Fin (addGates a').arity × Fin p =>
                        if pair.2.val =
                          0 then 0 else ((addGates a').coeffs pair.1).val * pair.2.val)
                      (fun pair => mulInd ((addGates a').wires pair.1) pair.2)).eval interp x
                    (P1.eval interp x) =
                  (weightedExtModLine hn notG1 ((p - 1) * mult)
                    (((addGates a).const.val + (p - r.val) % p) % p)
                    (fun pair : Fin (addGates a).arity × Fin p =>
                      if pair.2.val = 0 then 0 else ((addGates a).coeffs pair.1).val * pair.2.val)
                    (fun pair => mulInd ((addGates a).wires pair.1) pair.2)).eval interp x
                    (P1.eval interp x) := by rintro _ rfl; rfl
              rw [hmod_at _ (Equiv.apply_symm_apply eAP (a, r))]
              have hinterp : Unbounded.extInterpretation (modGate (p * ((p - 1) * mult))) =
                  interp := by simp [interp, hM_p]
              have hnot1' :
                  P1.trace (Unbounded.extInterpretation (modGate (p * ((p - 1) * mult)))) x
                    (.gate notG1) = !(x ⟨0, hn⟩) := by
                rw [hinterp]; exact hnot1 x
              have hev := weightedExtModLine_eval (q := p) (mult := (p - 1) * mult)
                (c := ((addGates a).const.val + (p - r.val) % p) % p) hpm1_pos hn notG1
                (fun pair : Fin (addGates a).arity × Fin p =>
                  if pair.2.val = 0 then 0 else ((addGates a).coeffs pair.1).val * pair.2.val)
                (fun pair => mulInd ((addGates a).wires pair.1) pair.2) P1 x hnot1'
              rw [hinterp] at hev
              rw [hev]
              rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
              -- Cast the natural sum into `ZMod p`.
              have hval_recon : ∀ j : Fin mCount,
                  (∑ r' : Fin p,
                    (if r'.val = 0 then 0 else r'.val * (P1.trace interp x (mulInd j r')).toNat) :
                      ZMod p) =
                    (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) := by
                intro j
                set v := (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))
                have hv_lt : v.val < p := ZMod.val_lt v
                have hterm : ∀ r' : Fin p,
                    ((if r'.val = 0 then 0 else
                        r'.val * (P1.trace interp x (mulInd j r')).toNat : ℕ) :
                      ZMod p) = if r'.val = v.val then (r'.val : ZMod p) else 0 := by
                  intro r'
                  by_cases hr0 : r'.val = 0
                  · simp only [hr0, ↓reduceIte, Nat.cast_zero]
                    split_ifs <;> simp
                  · simp only [hr0, ↓reduceIte, hmulEv x j r' hr0]
                    have heq_iff : (v = (r'.val : ZMod p)) ↔ r'.val = v.val := by
                      constructor
                      · intro hv
                        have := congrArg ZMod.val hv
                        rw [ZMod.val_natCast, Nat.mod_eq_of_lt r'.isLt] at this
                        exact this.symm
                      · intro hv
                        rw [hv, ZMod.natCast_zmod_val]
                    by_cases hrv : r'.val = v.val
                    · simp only [hrv, ↓reduceIte, Nat.cast_mul]
                      change (v.val : ZMod p) *
                        ((decide (v = (v.val : ZMod p))).toNat : ZMod p) = (v.val : ZMod p)
                      rw [ZMod.natCast_zmod_val v]
                      simp
                    · have hv' : v ≠ (r'.val : ZMod p) := fun h => hrv (heq_iff.1 h)
                      simp only [hrv, ↓reduceIte, Nat.cast_mul]
                      change (r'.val : ZMod p) *
                        ((decide (v = (r'.val : ZMod p))).toNat : ZMod p) = 0
                      rw [decide_eq_false hv']
                      simp
                have hcast_sum :
                    (∑ r' : Fin p,
                      ((if r'.val = 0 then 0 else
                        r'.val * (P1.trace interp x (mulInd j r')).toNat : ℕ) : ZMod p)) =
                    ∑ r' : Fin p, if r' = ⟨v.val, hv_lt⟩ then (r'.val : ZMod p) else 0 := by
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  rw [hterm r']
                  by_cases h : r' = ⟨v.val, hv_lt⟩
                  · subst h; simp
                  · have hne : r'.val ≠ v.val := fun heq => h (Fin.ext heq)
                    simp [h, hne]
                simpa [Finset.sum_ite_eq', Finset.mem_univ, ZMod.natCast_zmod_val] using hcast_sum
              have hsum_zmod :
                  ((((((addGates a).const.val + (p - r.val) % p) % p) +
                    ∑ pair : Fin (addGates a).arity × Fin p,
                      (if pair.2.val =
                        0 then 0 else ((addGates a).coeffs pair.1).val * pair.2.val) *
                        (P1.trace interp x (mulInd ((addGates a).wires pair.1) pair.2)).toNat : ℕ) :
                    ZMod p)) =
                  (addGates a).eval (fun j =>
                    (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))) -
                    (r.val : ZMod p) := by
                have hmod_cast : (((((addGates a).const.val + (p - r.val) % p) % p : ℕ) : ZMod p)) =
                    (addGates a).const - (r.val : ZMod p) := by
                  rw [ZMod.natCast_mod]
                  push_cast
                  rw [ZMod.natCast_zmod_val, ZMod.natCast_mod]
                  have hsub : ((p - r.val : ℕ) : ZMod p) = - (r.val : ZMod p) := by
                    have hle : r.val ≤ p := le_of_lt r.isLt
                    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
                  rw [hsub]; ring
                rw [Nat.cast_add, hmod_cast, Fintype.sum_prod_type]
                simp only [ArithAddGate.eval_eq]
                have hinner :
                    (∑ t : Fin (addGates a).arity, ∑ r' : Fin p,
                      (((if r'.val = 0 then 0 else ((addGates a).coeffs t).val * r'.val) *
                        (P1.trace interp x (mulInd ((addGates a).wires t) r')).toNat : ℕ)
                          : ZMod p)) =
                    ∑ t : Fin (addGates a).arity,
                      (addGates a).coeffs t *
                        (mulGates ((addGates a).wires t)).eval
                          (base.eval fun i => ((x i).toNat : ZMod p)) := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [← hval_recon ((addGates a).wires t), Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r' _ => ?_
                  split_ifs
                  · simp
                  · push_cast; rw [ZMod.natCast_zmod_val]; ring
                rw [Nat.cast_sum]
                have hinner' :
                    (∑ t : Fin (addGates a).arity,
                      ((∑ r' : Fin p,
                        (if r'.val = 0 then 0 else ((addGates a).coeffs t).val * r'.val) *
                          (P1.trace interp x (mulInd ((addGates a).wires t) r')).toNat : ℕ)
                            : ZMod p)) =
                    ∑ t : Fin (addGates a).arity,
                      (addGates a).coeffs t *
                        (mulGates ((addGates a).wires t)).eval
                          (base.eval fun i => ((x i).toNat : ZMod p)) := by
                  simpa [Nat.cast_sum] using hinner
                rw [hinner']; ring
              constructor
              · intro hne heq
                have h0 : (((((addGates a).const.val + (p - r.val) % p) % p) +
                    ∑ pair : Fin (addGates a).arity × Fin p,
                      (if pair.2.val =
                        0 then 0 else ((addGates a).coeffs pair.1).val * pair.2.val) *
                        (P1.trace interp x (mulInd ((addGates a).wires pair.1) pair.2)).toNat : ℕ) :
                    ZMod p) = 0 := by rw [hsum_zmod, heq, sub_self]
                exact hne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).1 h0))
              · intro hne h0
                have hz : (((((addGates a).const.val + (p - r.val) % p) % p) +
                    ∑ pair : Fin (addGates a).arity × Fin p,
                      (if pair.2.val =
                        0 then 0 else ((addGates a).coeffs pair.1).val * pair.2.val) *
                        (P1.trace interp x (mulInd ((addGates a).wires pair.1) pair.2)).toNat : ℕ) :
                    ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 (Nat.dvd_of_mod_eq_zero h0)
                rw [hsum_zmod, sub_eq_zero] at hz
                exact hne hz
            refine ⟨?_, fun r hr => ?_⟩
            · dsimp only [addInd]
              simp only [↓reduceIte]
              have hcast : (Wire.gate (Fin.castAdd (aCount * p)
                  (Fin.natAdd g1 (eAP.symm (a, ⟨0, hp.pos⟩)))) : Wire n _) =
                  (Wire.gate (Fin.natAdd g1 (eAP.symm (a, ⟨0, hp.pos⟩)))).castAdd _ := rfl
              rw [hcast, addExtLayer_trace_base]
              simpa using hmod_ev ⟨0, hp.pos⟩
            · dsimp only [addInd]
              simp only [hr, ↓reduceIte]
              rw [addExtLayer_trace_new]
              simp only [Fin.eta, notLs, Line.eval, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_not, Function.comp_apply]
              have htr : Wire.elim x (P1a.eval interp x)
                  (.gate (Fin.natAdd g1 (eAP.symm (a, r)))) =
                  P1a.trace interp x (.gate (Fin.natAdd g1 (eAP.symm (a, r)))) := rfl
              rw [htr, hmod_ev r]
              simp
        -- Split on `k' = 0` (bottom layer on Boolean inputs) vs `k' ≥ 1` (inductive step).
        cases k' with
        | zero =>
          -- `k = 1`: `base = inputs` (Boolean inputs `x_i ∈ {0, 1}`).
          cases base with
          | inputs =>
            let P0 := extConstNot n hn
            let notG0 : Fin 1 := ⟨0, by omega⟩
            -- Build 1 constant-`false` gate + `mCount` `AND` gates of depth `1`.
            let mulLs (idx : Fin (mCount + 1)) : Line Unbounded.extSignature n 1 :=
              if h : idx.val < mCount then
                ⟨.ac (.and (mulGates ⟨idx.val, h⟩).arity),
                  fun a => Wire.input ((mulGates ⟨idx.val, h⟩).wires a)⟩
              else
                ⟨.ac (.and 2), fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0⟩
            let P1 := addExtLayer P0 mulLs (mCount + 1) le_rfl
            let notG1 : Fin (1 + (mCount + 1)) := Fin.castAdd (mCount + 1) notG0
            let falseW : Wire n (1 + (mCount + 1)) :=
              Wire.gate (Fin.natAdd 1 ⟨mCount, by omega⟩)
            let mulInd (j : Fin mCount) (r : Fin p) : Wire n (1 + (mCount + 1)) :=
              if (mulGates j).const.val = r.val then
                Wire.gate (Fin.natAdd 1 ⟨j.val, by omega⟩)
              else
                falseW
            have hnot1 : ∀ x : BitString n, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩) := by
              intro x
              have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
              rw [hw, addExtLayer_trace_base]; exact extConstNot_trace _ n hn x
            have hnotD1 : P1.wireDepthsWith extGateCost (.gate notG1) = 0 := by
              have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
              rw [hw, addExtLayer_wireDepthsWith_base]; exact extConstNot_wireDepth n hn
            have hfalse_ev : ∀ x : BitString n, P1.trace interp x falseW = false := fun x => by
              dsimp only [falseW]
              rw [addExtLayer_trace_new]
              dsimp only [mulLs]
              rw [dite_eq_right (fun h => absurd h (lt_irrefl mCount))]
              simp only [Line.eval, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Function.comp_apply]
              rw [decide_eq_false_iff_not]
              intro hall
              have h0 := hall ⟨0, by omega⟩
              have h1 := hall ⟨1, by omega⟩
              simp only [↓reduceIte, one_ne_zero] at h0 h1
              have h0' : x ⟨0, hn⟩ = true := h0
              have h1' : P0.trace interp x (.gate notG0) = true := h1
              rw [extConstNot_trace _ n hn x, h0'] at h1'
              cases h1'
            have hmulD : ∀ j r, P1.wireDepthsWith extGateCost (mulInd j r) ≤ 1 := fun j r => by
              dsimp only [mulInd, falseW]
              split_ifs
              · rw [addExtLayer_wireDepthsWith_new]
                simp only [mulLs, j.isLt, ↓reduceDIte]
                exact (line_depthWith_le _ _ 0 fun _ => by simp).trans (by simp)
              · rw [addExtLayer_wireDepthsWith_new]
                simp only [mulLs, lt_irrefl, ↓reduceDIte]
                refine (line_depthWith_le _ _ 0 fun a => ?_).trans (by simp)
                dsimp only
                split_ifs
                · simp
                · exact le_of_eq (extConstNot_wireDepth n hn)
            have hmulEv : ∀ (x : BitString n) (j : Fin mCount) (r : Fin p), r.val ≠ 0 →
                P1.trace interp x (mulInd j r) =
                  decide ((mulGates j).eval (fun i => ((x i).toNat : ZMod p)) =
                    (r.val : ZMod p)) := by
              intro x j r hr
              have hprod_bool :
                  (∏ a : Fin (mulGates j).arity, ((x ((mulGates j).wires a)).toNat : ZMod p)) =
                    if ∀ a, x ((mulGates j).wires a) = true then 1 else 0 := by
                by_cases hall : ∀ a, x ((mulGates j).wires a) = true
                · rw [ite_eq_left_iff.2 fun ha => absurd hall ha]
                  exact Finset.prod_eq_one fun a _ => by simp [hall a]
                · rw [ite_eq_right_iff.2 fun ha => absurd ha hall]
                  push Not at hall
                  obtain ⟨a, ha⟩ := hall
                  have hf : x ((mulGates j).wires a) = false := Bool.eq_false_iff.2 ha
                  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hf])
              have hval_ne0 : (r.val : ZMod p) ≠ 0 := fun h0 => by
                have hd := (ZMod.natCast_eq_zero_iff r.val p).1 h0
                exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd) (not_le_of_gt r.isLt)
              simp only [ArithMulGate.eval_eq, hprod_bool]
              dsimp only [mulInd]
              by_cases hcr : (mulGates j).const.val = r.val
              · simp only [hcr, ↓reduceIte]
                rw [addExtLayer_trace_new]
                simp only [mulLs, j.isLt, ↓reduceDIte]
                change decide (∀ a : Fin (mulGates j).arity,
                    x ((mulGates j).wires a) = true) = _
                have hc_eq : (mulGates j).const = (r.val : ZMod p) := by
                  rw [← hcr, ZMod.natCast_zmod_val]
                by_cases hall : ∀ a, x ((mulGates j).wires a) = true
                · simp [hall, hc_eq]
                · simp [hall, hval_ne0.symm]
              · simp only [hcr, ↓reduceIte, hfalse_ev]
                symm; rw [decide_eq_false_iff_not]
                split_ifs
                · rw [mul_one]; intro hc_eq
                  have := congrArg ZMod.val hc_eq
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] at this
                  exact hcr this
                · rw [mul_zero]; exact hval_ne0.symm
            obtain ⟨g2, P2, notG2, addInd, hg2, hnot2, hnotD2, haddD, haddEv⟩ :=
              appendAddLayer P1 notG1 mulInd hnot1 hnotD1 hmulD hmulEv
            refine ⟨g2, P2, notG2, addInd, ?_, hnot2, hnotD2,
              fun a r => (haddD a r).trans (by omega), haddEv⟩
            simp only [AltArithLayer.size_step, AltArithLayer.size_inputs, zero_add] at *
            have hp1 : 3 ≤ p := hp3
            nlinarith
        | succ k0 =>
          -- `k = k0 + 2 ≥ 2`: use inductive hypothesis on `base : AltArithLayer p n (k0 + 1) prev`.
          obtain ⟨g0, P0, notG0, prevInd, hg0, hnot0, hnotD0, hprevD, hprevEv⟩ := ih (by omega)
          let Dprev := 3 * (k0 + 1) - 1
          -- Step 1: `mCount * p` `MOD_{p-1}` gates for discrete log sums + `mCount * p` `NOT`
          -- gates.
          let eMP : Fin (mCount * p) ≃ Fin mCount × Fin p := finProdFinEquiv.symm
          let dlogLs (idx : Fin (mCount * p)) : Line Unbounded.extSignature n g0 :=
            let (j, r) := eMP idx
            let cShift := (dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ +
              (p - 1 - dlog r)) % (p - 1)
            weightedExtModLine hn notG0 (p * mult) cShift
              (fun pair : Fin (mulGates j).arity × Fin p =>
                if pair.2.val = 0 then 0 else dlog pair.2)
              (fun pair => prevInd ((mulGates j).wires pair.1) pair.2)
          let P0a := addExtLayer P0 dlogLs (mCount * p) le_rfl
          let notG0a : Fin (g0 + mCount * p) := Fin.castAdd (mCount * p) notG0
          let dlogNotLs (idx : Fin (mCount * p)) :
              Line Unbounded.extSignature n (g0 + mCount * p) :=
            ⟨.ac .not, fun _ => Wire.gate (Fin.natAdd g0 idx)⟩
          let P0b := addExtLayer P0a dlogNotLs (mCount * p) le_rfl
          let notG0b : Fin (g0 + mCount * p + mCount * p) := Fin.castAdd (mCount * p) notG0a
          -- Step 2: `mCount * p` `AND` gates for `b_r(mul j)` (`r ≠ 0`).
          let andLs (idx : Fin (mCount * p)) :
              Line Unbounded.extSignature n (g0 + mCount * p + mCount * p) :=
            let (j, r) := eMP idx
            if (mulGates j).const = 0 then
              ⟨.ac (.and 2), fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0b⟩
            else
              ⟨.ac (.and ((mulGates j).arity + 1)), fun a =>
                if h : a.val < (mulGates j).arity then
                  ((prevInd ((mulGates j).wires ⟨a.val, h⟩) ⟨0,
                    hp.pos⟩).castAdd (mCount * p)).castAdd
                    (mCount * p)
                else
                  Wire.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j, r)))⟩
          let P1 := addExtLayer P0b andLs (mCount * p) le_rfl
          let notG1 : Fin (g0 + mCount * p + mCount * p + mCount * p) :=
            Fin.castAdd (mCount * p) notG0b
          let mulInd (j : Fin mCount) (r : Fin p) :
              Wire n (g0 + mCount * p + mCount * p + mCount * p) :=
            Wire.gate (Fin.natAdd (g0 + mCount * p + mCount * p) (eMP.symm (j, r)))
          have hnot0a : ∀ x, P0a.trace interp x (.gate notG0a) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG0a : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0]
          have hnot0b : ∀ x, P0b.trace interp x (.gate notG0b) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG0b : Wire n _) = (Wire.gate notG0a).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0a]
          have hnot1 : ∀ x, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0b).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0b]
          have hnotD0a : P0a.wireDepthsWith extGateCost (.gate notG0a) = 0 := by
            have hw : (Wire.gate notG0a : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0]
          have hnotD0b : P0b.wireDepthsWith extGateCost (.gate notG0b) = 0 := by
            have hw : (Wire.gate notG0b : Wire n _) = (Wire.gate notG0a).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0a]
          have hnotD1 : P1.wireDepthsWith extGateCost (.gate notG1) = 0 := by
            have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0b).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0b]
          have hdlogD : ∀ idx : Fin (mCount * p),
              P0b.wireDepthsWith extGateCost (.gate (Fin.natAdd (g0 + mCount * p) idx)) ≤
                Dprev + 1 := fun idx => by
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, dlogNotLs]
            refine (line_depthWith_le _ _ (Dprev + 1) fun _ => ?_).trans (by simp)
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, dlogLs]
            exact weightedExtModLine_depthWith_le hn notG0 _ _ _ _ _ Dprev (by simp) hnotD0
              (fun pair => hprevD _ _)
          have hmulD : ∀ j r, P1.wireDepthsWith extGateCost (mulInd j r) ≤ Dprev + 2 :=
            fun j r => by
            dsimp only [mulInd]
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, andLs, Equiv.apply_symm_apply]
            split_ifs
            · refine (line_depthWith_le _ _ (Dprev + 1) fun a => ?_).trans (by simp)
              dsimp only
              split_ifs
              · simp
              · simp [hnotD0b]
            · refine (line_depthWith_le _ _ (Dprev + 1) fun a => ?_).trans (by simp)
              dsimp only
              split_ifs with ha
              · rw [addExtLayer_wireDepthsWith_base, addExtLayer_wireDepthsWith_base]
                exact (hprevD _ _).trans (by omega)
              · exact hdlogD _
          -- Verify `P1` computes the indicator bits `b_r(mul j)` for `r ≠ 0`.
          have hmulEv : ∀ (x : BitString n) (j : Fin mCount) (r : Fin p), r.val ≠ 0 →
              P1.trace interp x (mulInd j r) =
                decide ((mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) =
                  (r.val : ZMod p)) := by
            intro x j r hr
            have hr_ne0 : (r.val : ZMod p) ≠ 0 := fun h0 => by
              have hd := (ZMod.natCast_eq_zero_iff r.val p).1 h0
              exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd) (not_le_of_gt r.isLt)
            dsimp only [mulInd]
            rw [addExtLayer_trace_new]
            dsimp only [Fin.eta, andLs]
            have hand_at : ∀ p0 : Fin mCount × Fin p, p0 = (j, r) →
                ((match p0 with
                | (j', r') =>
                  if (mulGates j').const = 0 then
                    Line.mk (.ac (.and 2))
                      (fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0b)
                  else
                    Line.mk (.ac (.and ((mulGates j').arity + 1))) (fun a =>
                      if h : a.val < (mulGates j').arity then
                        ((prevInd ((mulGates j').wires ⟨a.val, h⟩) ⟨0, hp.pos⟩).castAdd
                          (mCount * p)).castAdd (mCount * p)
                      else
                        Wire.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j', r')))) :
                  Line Unbounded.extSignature n (g0 + mCount * p + mCount * p))).eval interp x
                  (P0b.eval interp x) =
                ((if (mulGates j).const = 0 then
                  Line.mk (.ac (.and 2))
                    (fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0b)
                else
                  Line.mk (.ac (.and ((mulGates j).arity + 1))) (fun a =>
                    if h : a.val < (mulGates j).arity then
                      ((prevInd ((mulGates j).wires ⟨a.val, h⟩) ⟨0, hp.pos⟩).castAdd
                        (mCount * p)).castAdd (mCount * p)
                    else
                      Wire.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j, r)))) :
                  Line Unbounded.extSignature n (g0 + mCount * p + mCount * p))).eval interp x
                  (P0b.eval interp x) := by rintro _ rfl; rfl
            rw [hand_at _ (Equiv.apply_symm_apply eMP (j, r))]
            by_cases hc0 : (mulGates j).const = 0
            · simp only [hc0, ↓reduceIte, ArithMulGate.eval_eq, zero_mul]
              simp only [Line.eval, interp, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Function.comp_apply]
              have hfalse : decide (∀ a : Fin 2, P0b.trace interp x
                  (if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0b) = true) = false := by
                rw [decide_eq_false_iff_not]
                intro hall
                have h0 := hall ⟨0, by omega⟩
                have h1 := hall ⟨1, by omega⟩
                simp only [↓reduceIte, one_ne_zero, Program.trace_input, hnot0b] at h0 h1
                rw [h0] at h1; cases h1
              change decide (∀ a : Fin 2, P0b.trace interp x
                  (if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0b) = true) = _
              rw [hfalse, eq_comm, decide_eq_false_iff_not]
              exact hr_ne0.symm
            · simp only [hc0, ↓reduceIte]
              simp only [Line.eval, interp, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Function.comp_apply]
              change decide (∀ a : Fin ((mulGates j).arity + 1),
                  P0b.trace interp x
                    (if h : a.val < (mulGates j).arity then
                      ((prevInd ((mulGates j).wires ⟨a.val, h⟩) ⟨0, hp.pos⟩).castAdd
                        (mCount * p)).castAdd (mCount * p)
                    else Wire.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j, r)))) = true) = _
              rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
              set prevVal := base.eval (fun i => ((x i).toNat : ZMod p))
              -- Split the `AND` over `a < arity` (all inputs nonzero) and `a = arity` (dlog
              -- matches).
              have hand_iff :
                  (∀ a : Fin ((mulGates j).arity + 1),
                    P0b.trace interp x
                      (if h : a.val < (mulGates j).arity then
                        ((prevInd ((mulGates j).wires ⟨a.val, h⟩) ⟨0, hp.pos⟩).castAdd
                          (mCount * p)).castAdd (mCount * p)
                      else Wire.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j, r)))) = true) ↔
                  ((∀ t : Fin (mulGates j).arity, prevVal ((mulGates j).wires t) ≠ 0) ∧
                    P0b.trace interp x
                      (.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j, r)))) = true) := by
                constructor
                · intro hall
                  refine ⟨fun t => ?_, ?_⟩
                  · have ht := hall ⟨t.val, by omega⟩
                    simp only [t.isLt, ↓reduceDIte] at ht
                    rw [addExtLayer_trace_base, addExtLayer_trace_base,
                      (hprevEv x ((mulGates j).wires t)).1, decide_eq_true_iff] at ht
                    exact ht
                  · have hlast := hall ⟨(mulGates j).arity, by omega⟩
                    simp only [lt_irrefl, ↓reduceDIte] at hlast
                    exact hlast
                · rintro ⟨hnz, hdl⟩ a
                  by_cases ha : a.val < (mulGates j).arity
                  · simp only [ha, ↓reduceDIte]
                    rw [addExtLayer_trace_base, addExtLayer_trace_base,
                      (hprevEv x ((mulGates j).wires ⟨a.val, ha⟩)).1, decide_eq_true_iff]
                    exact hnz ⟨a.val, ha⟩
                  · simp only [ha, ↓reduceDIte]
                    exact hdl
              rw [hand_iff]
              -- When every input is nonzero, compute the `dlog` gate output!
              have hdlog_when_nz :
                  (∀ t : Fin (mulGates j).arity, prevVal ((mulGates j).wires t) ≠ 0) →
                  (P0b.trace interp x (.gate (Fin.natAdd (g0 + mCount * p) (eMP.symm (j, r)))) =
                    true ↔ (mulGates j).eval prevVal = (r.val : ZMod p)) := by
                intro hnz
                rw [addExtLayer_trace_new]
                simp only [Fin.eta, dlogNotLs, Line.eval, Unbounded.extInterpretation_ac,
                  Unbounded.interpretation_not, Bool.not_eq_true']
                change P0a.trace interp x (.gate (Fin.natAdd g0 (eMP.symm (j, r)))) = false ↔ _
                rw [addExtLayer_trace_new]
                dsimp only [Fin.eta, dlogLs]
                have hdlog_at : ∀ p0 : Fin mCount × Fin p, p0 = (j, r) →
                    (let (j', r') := p0
                     let cShift := (dlog ⟨(mulGates j').const.val, ZMod.val_lt _⟩ +
                       (p - 1 - dlog r')) % (p - 1)
                     weightedExtModLine hn notG0 (p * mult) cShift
                       (fun pair : Fin (mulGates j').arity × Fin p =>
                         if pair.2.val = 0 then 0 else dlog pair.2)
                       (fun pair => prevInd ((mulGates j').wires pair.1) pair.2)).eval interp x
                      (P0.eval interp x) =
                    (weightedExtModLine hn notG0 (p * mult)
                      ((dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ +
                        (p - 1 - dlog r)) % (p - 1))
                      (fun pair : Fin (mulGates j).arity × Fin p =>
                        if pair.2.val = 0 then 0 else dlog pair.2)
                      (fun pair => prevInd ((mulGates j).wires pair.1) pair.2)).eval interp x
                      (P0.eval interp x) := by rintro _ rfl; rfl
                rw [hdlog_at _ (Equiv.apply_symm_apply eMP (j, r))]
                have hinterp : Unbounded.extInterpretation (modGate ((p - 1) * (p * mult))) =
                    interp := by simp [interp, hM_pm1]
                have hnot0' :
                    P0.trace (Unbounded.extInterpretation (modGate ((p - 1) * (p * mult)))) x
                      (.gate notG0) = !(x ⟨0, hn⟩) := by
                  rw [hinterp]; exact hnot0 x
                have hev := weightedExtModLine_eval (q := p - 1) (mult := p * mult)
                  (c := (dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ +
                    (p - 1 - dlog r)) % (p - 1)) hpmult_pos hn notG0
                  (fun pair : Fin (mulGates j).arity × Fin p =>
                    if pair.2.val = 0 then 0 else dlog pair.2)
                  (fun pair => prevInd ((mulGates j).wires pair.1) pair.2) P0 x hnot0'
                rw [hinterp] at hev
                rw [hev, decide_eq_false_iff_not, not_not]
                -- Evaluate the inner sum: for each `t`, `∑ r' ≠ 0, dlog r' * b_{r'}(w_t) =
                -- dlog(prevVal w_t)`.
                have hinner_dlog :
                    (∑ pair : Fin (mulGates j).arity × Fin p,
                      (if pair.2.val = 0 then 0 else dlog pair.2) *
                        (P0.trace interp x (prevInd ((mulGates j).wires pair.1) pair.2)).toNat) =
                    ∑ t : Fin (mulGates j).arity,
                      dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩ := by
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  set v := prevVal ((mulGates j).wires t)
                  have hv0 : v ≠ 0 := hnz t
                  have hv_val0 : v.val ≠ 0 := fun h0 => hv0 (by
                    rw [← ZMod.natCast_zmod_val v, h0, Nat.cast_zero])
                  have hterm : ∀ r' : Fin p,
                      (if r'.val = 0 then 0 else dlog r') *
                        (P0.trace interp x (prevInd ((mulGates j).wires t) r')).toNat =
                      if r' = ⟨v.val, ZMod.val_lt v⟩ then dlog r' else 0 := by
                    intro r'
                    by_cases hr0 : r'.val = 0
                    · have hne : r' ≠ ⟨v.val, ZMod.val_lt v⟩ := fun h =>
                        hv_val0 (by rw [← hr0, h])
                      simp [hr0, hne]
                    · rw [(hprevEv x ((mulGates j).wires t)).2 r' hr0]
                      have heq_iff : (v = (r'.val : ZMod p)) ↔ r' = ⟨v.val, ZMod.val_lt v⟩ := by
                        constructor
                        · intro h; ext
                          have := congrArg ZMod.val h
                          rw [ZMod.val_natCast, Nat.mod_eq_of_lt r'.isLt] at this
                          exact this.symm
                        · intro h; rw [h]; exact (ZMod.natCast_zmod_val v).symm
                      by_cases hrv : r' = ⟨v.val, ZMod.val_lt v⟩
                      · simp only [hr0, ↓reduceIte]
                        rw [hrv]
                        simp only [↓reduceIte]
                        change dlog ⟨v.val, ZMod.val_lt v⟩ *
                          (decide (v = (v.val : ZMod p))).toNat = dlog ⟨v.val, ZMod.val_lt v⟩
                        rw [ZMod.natCast_zmod_val v]
                        simp
                      · have hne : v ≠ (r'.val : ZMod p) := fun h => hrv (heq_iff.1 h)
                        simp only [hr0, hrv, ↓reduceIte]
                        change dlog r' * (decide (v = (r'.val : ZMod p))).toNat = 0
                        rw [decide_eq_false hne]
                        simp
                  rw [Finset.sum_congr rfl fun r' _ => hterm r']
                  simp
                rw [hinner_dlog]
                -- Combine via discrete log exponentiation!
                set K := dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ +
                  ∑ t : Fin (mulGates j).arity,
                    dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩
                have hgen_K : ((gen : ZMod p) ^ K) = (mulGates j).eval prevVal := by
                  simp only [K, pow_add, ArithMulGate.eval_eq]
                  rw [← Finset.prod_pow_eq_pow_sum]
                  have hc_val0 : (mulGates j).const.val ≠ 0 := fun h0 => hc0 (by
                    rw [← ZMod.natCast_zmod_val (mulGates j).const, h0, Nat.cast_zero])
                  rw [hdlog_pow ⟨(mulGates j).const.val, ZMod.val_lt _⟩ hc_val0,
                    ZMod.natCast_zmod_val]
                  congr 1
                  refine Finset.prod_congr rfl fun t _ => ?_
                  have hv0 : (prevVal ((mulGates j).wires t)).val ≠ 0 := fun h0 =>
                    hnz t (by
                      rw [← ZMod.natCast_zmod_val (prevVal ((mulGates j).wires t)), h0,
                        Nat.cast_zero])
                  rw [hdlog_pow _ hv0, ZMod.natCast_zmod_val]
                rw [← hgen_K, hdlog_iff K r hr]
                have hdl_lt : dlog r < p - 1 := hdlog_lt r
                have hmod_eq :
                    (((dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ + (p - 1 - dlog r)) % (p - 1) +
                      ∑ t : Fin (mulGates j).arity,
                        dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩) % (p - 1)) =
                    (K + (p - 1 - dlog r)) % (p - 1) := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  congr 1; dsimp only [K]; omega
                rw [hmod_eq]
                constructor
                · intro h0
                  have h1 : (K % (p - 1) + (p - 1 - dlog r)) % (p - 1) = 0 := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h0
                  have hKlt : K % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
                  have hdvd := Nat.dvd_of_mod_eq_zero h1
                  obtain ⟨q, hq⟩ := hdvd
                  have hq1 : q = 1 := by
                    have hpos : 0 < K % (p - 1) + (p - 1 - dlog r) := by omega
                    have hlt2 : K % (p - 1) + (p - 1 - dlog r) < 2 * (p - 1) := by omega
                    nlinarith
                  rw [hq1, mul_one] at hq
                  omega
                · intro hK
                  have h1 : (K + (p - 1 - dlog r)) % (p - 1) =
                      (dlog r + (p - 1 - dlog r)) % (p - 1) := by
                    calc (K + (p - 1 - dlog r)) % (p - 1)
                        = (K % (p - 1) + (p - 1 - dlog r) % (p - 1)) % (p - 1) := Nat.add_mod _ _ _
                      _ = (dlog r % (p - 1) + (p - 1 - dlog r) % (p - 1)) % (p - 1) := by
                          rw [hK, Nat.mod_eq_of_lt hdl_lt]
                      _ = (dlog r + (p - 1 - dlog r)) % (p - 1) := (Nat.add_mod _ _ _).symm
                  rw [h1, Nat.add_sub_of_le (le_of_lt hdl_lt), Nat.mod_self]
              constructor
              · rintro ⟨hnz, hdl⟩
                exact (hdlog_when_nz hnz).1 hdl
              · intro heval
                have hnz : ∀ t : Fin (mulGates j).arity, prevVal ((mulGates j).wires t) ≠ 0 := by
                  intro t ht0
                  have hmul0 : (mulGates j).eval prevVal = 0 := by
                    rw [ArithMulGate.eval_eq,
                      Finset.prod_eq_zero (f := fun a => prevVal ((mulGates j).wires a))
                        (Finset.mem_univ t) ht0,
                      mul_zero]
                  rw [hmul0] at heval
                  exact hr_ne0 heval.symm
                exact ⟨hnz, (hdlog_when_nz hnz).2 heval⟩
          -- Append the `addGates` layer on top of `P1`!
          obtain ⟨g2, P2, notG2, addInd, hg2, hnot2, hnotD2, haddD, haddEv⟩ :=
            appendAddLayer P1 notG1 mulInd hnot1 hnotD1 hmulD hmulEv
          refine ⟨g2, P2, notG2, addInd, ?_, hnot2, hnotD2,
            fun a r => (haddD a r).trans (by dsimp only [Dprev]; omega), haddEv⟩
          simp only [AltArithLayer.size_step]
          nlinarith
    obtain ⟨g, P, _, indW, hg, _, _, hdep, hev⟩ := buildLayer C.layers hh
    refine ⟨{ size := g, program := P, outputs := fun _ => indW C.output ⟨0, hp.pos⟩ },
      by simp only [AltArithCircuit.size_eq]; nlinarith,
      by rw [Circuit.depthWith_le_iff]; intro _; exact hdep C.output ⟨0, hp.pos⟩,
      fun x => by funext _; exact (hev x C.output).1⟩

/-- **Lemma 20**: Let `p` be prime and let `C` be an alternating arithmetic circuit over `ZMod p`
of depth `2 * h` (`+` at output) and size `s` on `n ≥ 1` inputs such that `C(x) ∈ {0, 1}` on all
Boolean inputs `x`. Then `C` is equivalent to an `AC⁰[p * (p - 1)]` circuit of `extGateCost`-depth
at most `3 * h` and size `O(s * p)` (explicitly `≤ 6 * p * (s + h + 1)`). -/
theorem lemma20_arithmetic_to_ac0mod {p n h : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hh : 1 ≤ h)
    (C : AltArithCircuit p n h)
    (hbool : ∀ x : BitString n, C.evalBool x = 0 ∨ C.evalBool x = 1) :
    ∃ (C' : Circuit Unbounded.extSignature n 1),
      C'.size ≤ 6 * p * (C.size + h + 1) ∧
      C'.depthWith extGateCost ≤ 3 * h ∧
      C'.Computes (Unbounded.extInterpretation (modGate (p * (p - 1))))
        (fun x _ => decide (C.evalBool x = 1)) := by
  obtain ⟨C', hsz, hdep, hcomp⟩ := lemma20_arithmetic_to_ac0mod_scaled hp hn hh Nat.one_pos C
  refine ⟨C', hsz, hdep.trans (by omega), fun x => ?_⟩
  have h1 := hcomp x
  simp only [mul_one] at h1
  funext i
  have hi := congrFun h1 i
  rw [hi]
  rcases hbool x with h0 | h1'
  · have : Fact p.Prime := ⟨hp⟩
    simp [h0]
  · have : Fact p.Prime := ⟨hp⟩
    simp [h1']

end Papers.lipics_itcs_2022_38
