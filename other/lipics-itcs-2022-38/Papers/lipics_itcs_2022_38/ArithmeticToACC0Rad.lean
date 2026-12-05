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

public import Papers.lipics_itcs_2022_38.ArithmeticToACC0
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Radical-Modulus Arithmetic-to-AC⁰[m] Translation (Lemma 21)

This module proves **Lemma 21** (`lemma21_arithmetic_to_ac0mod_rad_scaled`,
`lemma21_arithmetic_to_ac0mod_rad`): reducing the modulus of the arithmetic-to-Boolean translation
from `p * (p - 1)` to `p * rad(p - 1)` via Lucas theorem (Theorem 11), CRT, and Proposition 10,
preserving `extGateCost`-depth `≤ 3 * h` with size `O_p(((s + h + 1) * p) ^ (p - 1))`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Lemma 21: Reducing Modulus to `p * rad(p - 1)` via Lucas + CRT + Proposition 10 -/

/-- **Lemma 21** (scaled to any multiple `M` of `p * natRad (p - 1)`): for every prime `p` and
every `h ≥ 1`, there is a constant `C_p > 0` (depending only on `p`) such that every alternating
arithmetic circuit `C : AltArithCircuit p n h` (`1 ≤ n`) with `C(x) ∈ {0, 1}` on Boolean inputs
is equivalent to an `AC⁰[M]` circuit of `extGateCost`-depth `≤ 3 * h - 1` (`≤ 3 * h`) and size
`≤ C_p * ((C.size + h + 1) * p) ^ (p - 1)`. -/
theorem lemma21_arithmetic_to_ac0mod_rad_scaled {p : ℕ} (hp : p.Prime) :
    ∃ K : ℕ, 0 < K ∧
      ∀ {n h M : ℕ} (_hn : 1 ≤ n) (_hh : 1 ≤ h) (_hM : 0 < M) (_hdvd : p * natRad (p - 1) ∣ M)
        (C : AltArithCircuit p n h),
        ∃ (C' : Circuit Unbounded.extSignature n 1),
          C'.size ≤ K * ((C.size + h + 1) * p) ^ (p - 1) ∧
          C'.depthWith extGateCost ≤ 3 * h - 1 ∧
          C'.Computes (Unbounded.extInterpretation (modGate M))
            (fun x _ => decide (C.evalBool x ≠ 0)) := by
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨6, by omega, fun {n h M} hn hh hM hdvd C => ?_⟩
    have hrad : natRad 1 = 1 := by simp [natRad_eq]
    rw [hrad, mul_one] at hdvd
    obtain ⟨mult, rfl⟩ := hdvd
    have hmult : 0 < mult := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hM
    obtain ⟨C', hsz, hdep, hcomp⟩ := arith_to_ac0mod_two hn hh hmult C
    refine ⟨C', hsz.trans ?_, hdep.trans (by omega), hcomp⟩
    simp only [Nat.reduceSub, pow_one]; omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨gen, dlog, hdlog0, hdlog_lt, hdlog_pow, hdlog_iff⟩ := exists_dlog_zmod hp hp3
    -- Set `K := 20 * p ^ (3 * p)` (depends only on `p`!).
    refine ⟨20 * p ^ (3 * p), by positivity, fun {n h M} hn hh hM hdvd C => ?_⟩
    let rad := natRad (p - 1)
    have hrad_pos : 0 < rad := natRad_pos (p - 1)
    obtain ⟨multM, hM_eq⟩ := hdvd
    have hmultM_pos : 0 < multM := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hM_eq; omega
    let interp := Unbounded.extInterpretation (modGate M)
    have hM_p : M = p * (rad * multM) := by rw [hM_eq]; ring
    have hradM_pos : 0 < rad * multM := Nat.mul_pos hrad_pos hmultM_pos
    -- Index set of `(q, e)` pairs with `q ∈ (p - 1).primeFactors` and `e < (p - 1).factorization
    -- q`.
    let qePairs : Finset (ℕ × ℕ) :=
      (p - 1).primeFactors.biUnion fun q =>
        (Finset.range ((p - 1).factorization q)).image fun e => (q, e)
    have hqe_spec : ∀ pair ∈ qePairs,
        pair.1 ∈ (p - 1).primeFactors ∧ pair.2 < (p - 1).factorization pair.1 := by
      intro ⟨q, e⟩ hmem
      simp only [qePairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
        at hmem
      rcases hmem with ⟨q', hq', e', he', rfl, rfl⟩
      exact ⟨hq', he'⟩
    have hqe_pow_le : ∀ pair ∈ qePairs, pair.1 ^ pair.2 ≤ (p - 1) / 2 := by
      intro ⟨q, e⟩ hmem
      obtain ⟨hq, he⟩ := hqe_spec (q, e) hmem
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hdvd_pow : q ^ (e + 1) ∣ p - 1 :=
        dvd_trans (Nat.pow_dvd_pow q he) (Nat.ordProj_dvd (p - 1) q)
      have hle : q ^ (e + 1) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd_pow
      rw [pow_succ] at hle
      have hq2 : 2 ≤ q := hqp.two_le
      have hmul : q ^ e * 2 ≤ p - 1 := (Nat.mul_le_mul_left _ hq2).trans hle
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 hmul
    have hqe_card_le : #qePairs ≤ p * p := by
      have h1 : ∀ q ∈ (p - 1).primeFactors, ((p - 1).factorization q) ≤ p := fun q hq => by
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hd : q ^ ((p - 1).factorization q) ≤ p - 1 :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p - 1) q)
        have h2 : (p - 1).factorization q < 2 ^ ((p - 1).factorization q) := Nat.lt_two_pow_self
        have h3 : 2 ^ ((p - 1).factorization q) ≤ q ^ ((p - 1).factorization q) :=
          Nat.pow_le_pow_left hqp.two_le _
        omega
      calc #qePairs
          ≤ ∑ q ∈ (p - 1).primeFactors, #((Finset.range ((p - 1).factorization q)).image
              fun e => (q, e)) := Finset.card_biUnion_le
        _ ≤ ∑ q ∈ (p - 1).primeFactors, (p - 1).factorization q :=
            Finset.sum_le_sum fun q _ => (Finset.card_image_le).trans (by simp)
        _ ≤ ∑ _q ∈ (p - 1).primeFactors, p := Finset.sum_le_sum fun q hq => h1 q hq
        _ = #(p - 1).primeFactors * p := by simp
        _ ≤ p * p := Nat.mul_le_mul_right p (by
            have hsub : (p - 1).primeFactors ⊆ Finset.range p := fun q hq => by
              have hd := Nat.dvd_of_mem_primeFactors hq
              have hle := Nat.le_of_dvd (by omega) hd
              exact Finset.mem_range.2 (by omega)
            exact (Finset.card_le_card hsub).trans (by simp))
    -- Inductive invariant for `k ≥ 1`:
    -- At add-layer `k`, we have a program `P` of size `g`, a `notG` wire at depth `0`,
    -- `addW a : Wire n g` computing `decide (L.eval x a ≠ 0)` at depth `≤ 3 * k - 1`,
    -- AND a linear representation over a preceding wire list `prevW : Fin wCount → Wire n g`
    -- (with `wCount ≤ L.size * p + 1` and ALL `prevW` at depth `≤ 3 * k - 2`!) such that
    -- `(c_a + ∑ u, coeff a u * (P.trace x (prevW u)).toNat : ZMod p) = L.eval x a`!
    let stepBound (sz : ℕ) : ℕ :=
      6 * p ^ (2 * p) * (sz + 1) ^ ((p - 1) / 2)
    have buildLayer : ∀ {k out : ℕ} (L : AltArithLayer p n k out), 1 ≤ k →
        ∃ (g : ℕ) (P : Program Unbounded.extSignature n g) (notG : Fin g)
          (addNz : Fin out → Wire n g)
          (wCount : ℕ) (prevW : Fin wCount → Wire n g)
          (cAdd : Fin out → ℕ) (coefAdd : Fin out → Fin wCount → ℕ),
          g ≤ (L.size + k) * stepBound L.size + 2 * p * L.size + 1 ∧
          out ≤ L.size ∧
          (∀ x : BitString n, P.trace interp x (.gate notG) = !(x ⟨0, hn⟩)) ∧
          P.wireDepthsWith extGateCost (.gate notG) = 0 ∧
          (∀ a, P.wireDepthsWith extGateCost (addNz a) ≤ 3 * k - 1) ∧
          (∀ x a, P.trace interp x (addNz a) =
            decide (L.eval (fun i => ((x i).toNat : ZMod p)) a ≠ 0)) ∧
          (∀ u, P.wireDepthsWith extGateCost (prevW u) ≤ 3 * k - 2) ∧
          (∀ (x : BitString n) (a : Fin out),
            ((cAdd a + ∑ u : Fin wCount, coefAdd a u * (P.trace interp x (prevW u)).toNat : ℕ) :
              ZMod p) = L.eval (fun i => ((x i).toNat : ZMod p)) a) := by
      intro k out L hk
      induction L with
      | inputs => omega
      | @step k' prev base mCount aCount mulGates addGates ih =>
        -- Helper: given `P1` with indicator wires `mulInd : Fin mCount → Fin p → Wire n g1` of
        -- depth `≤ Dmul`, append `aCount` `MOD_p` gates for `addNz` (depth `≤ Dmul + 1`) and
        -- expose `mulInd` as the `prevW` linear basis (of depth `≤ Dmul`).
        have finishAddLayer : ∀ {g1 Dmul : ℕ} (P1 : Program Unbounded.extSignature n g1)
            (notG1 : Fin g1) (mulInd : Fin mCount → Fin p → Wire n g1),
            (∀ x : BitString n, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩)) →
            P1.wireDepthsWith extGateCost (.gate notG1) = 0 →
            (∀ j r, P1.wireDepthsWith extGateCost (mulInd j r) ≤ Dmul) →
            (∀ (x : BitString n) (j : Fin mCount) (r : Fin p), r.val ≠ 0 →
              P1.trace interp x (mulInd j r) =
                decide ((mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) =
                  (r.val : ZMod p))) →
            ∃ (g2 : ℕ) (P2 : Program Unbounded.extSignature n g2) (notG2 : Fin g2)
              (addNz : Fin aCount → Wire n g2)
              (wCount : ℕ) (prevW : Fin wCount → Wire n g2)
              (cAdd : Fin aCount → ℕ) (coefAdd : Fin aCount → Fin wCount → ℕ),
              g2 = g1 + aCount ∧
              (∀ x : BitString n, P2.trace interp x (.gate notG2) = !(x ⟨0, hn⟩)) ∧
              P2.wireDepthsWith extGateCost (.gate notG2) = 0 ∧
              (∀ a, P2.wireDepthsWith extGateCost (addNz a) ≤ Dmul + 1) ∧
              (∀ x a, P2.trace interp x (addNz a) =
                decide ((addGates a).eval (fun j =>
                  (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))) ≠ 0)) ∧
              (∀ u, P2.wireDepthsWith extGateCost (prevW u) ≤ Dmul) ∧
              (∀ (x : BitString n) (a : Fin aCount),
                ((cAdd a + ∑ u : Fin wCount,
                  coefAdd a u * (P2.trace interp x (prevW u)).toNat : ℕ) :
                  ZMod p) = (addGates a).eval (fun j =>
                    (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)))) := by
          intro g1 Dmul P1 notG1 mulInd hnot1 hnotD1 hmulD hmulEv
          let wCount := mCount * p
          let eW : Fin wCount ≃ Fin mCount × Fin p := finProdFinEquiv.symm
          let cAdd (a : Fin aCount) : ℕ := (addGates a).const.val
          let coefAdd (a : Fin aCount) (u : Fin wCount) : ℕ :=
            let (j, r) := eW u
            if r.val = 0 then 0
            else (∑ t ∈ (Finset.univ.filter fun t : Fin (addGates a).arity =>
              (addGates a).wires t = j), ((addGates a).coeffs t).val * r.val) % p
          let addLs (a : Fin aCount) : Line Unbounded.extSignature n g1 :=
            weightedExtModLine hn notG1 (rad * multM) (cAdd a) (coefAdd a)
              (fun u => mulInd (eW u).1 (eW u).2)
          let P2 := addExtLayer P1 addLs aCount le_rfl
          let notG2 : Fin (g1 + aCount) := Fin.castAdd aCount notG1
          let prevW (u : Fin wCount) : Wire n (g1 + aCount) :=
            (mulInd (eW u).1 (eW u).2).castAdd aCount
          -- Verify linear reconstruction on `P1`.
          have hlin1 : ∀ (x : BitString n) (a : Fin aCount),
              ((cAdd a + ∑ u : Fin wCount, coefAdd a u *
                (P1.trace interp x (mulInd (eW u).1 (eW u).2)).toNat : ℕ) : ZMod p) =
              (addGates a).eval (fun j =>
                (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))) := by
            intro x a
            -- Reconstruct each `mulGates j` from its unary indicator wires.
            have hval_recon : ∀ j : Fin mCount,
                (∑ r' : Fin p,
                  ((if r'.val = 0 then 0 else
                    r'.val * (P1.trace interp x (mulInd j r')).toNat : ℕ) : ZMod p)) =
                (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) := by
              intro j
              set v := (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p))
              have hv_lt : v.val < p := ZMod.val_lt v
              have hterm : ∀ r' : Fin p,
                  ((if r'.val = 0 then 0 else
                    r'.val * (P1.trace interp x (mulInd j r')).toNat : ℕ) : ZMod p) =
                  if r' = ⟨v.val, hv_lt⟩ then (r'.val : ZMod p) else 0 := by
                intro r'
                by_cases hr0 : r'.val = 0
                · simp only [hr0, ↓reduceIte, Nat.cast_zero]
                  split_ifs <;> rfl
                · rw [hmulEv x j r' hr0]
                  have heq_iff : (v = (r'.val : ZMod p)) ↔ r' = ⟨v.val, hv_lt⟩ := by
                    constructor
                    · intro h; ext
                      have := congrArg ZMod.val h
                      rw [ZMod.val_natCast, Nat.mod_eq_of_lt r'.isLt] at this
                      exact this.symm
                    · intro h; rw [h]; exact (ZMod.natCast_zmod_val v).symm
                  by_cases hrv : r' = ⟨v.val, hv_lt⟩
                  · simp only [hr0, ↓reduceIte]
                    rw [hrv]
                    simp only [↓reduceIte]
                    change ((v.val * (decide (v = (v.val : ZMod p))).toNat : ℕ) : ZMod p) =
                      (v.val : ZMod p)
                    rw [ZMod.natCast_zmod_val v]
                    simp
                  · have hne : v ≠ (r'.val : ZMod p) := fun h => hrv (heq_iff.1 h)
                    simp only [hr0, hrv, ↓reduceIte]
                    change ((r'.val * (decide (v = (r'.val : ZMod p))).toNat : ℕ) : ZMod p) = 0
                    rw [decide_eq_false hne]
                    simp
              rw [Finset.sum_congr rfl fun r' _ => hterm r']
              simp
            rw [Nat.cast_add, Nat.cast_sum]
            rw [ArithAddGate.eval_eq]; dsimp only [cAdd]
            rw [ZMod.natCast_zmod_val]
            congr 1
            -- Reindex `u : Fin (mCount * p)` as `(j, r)` via `eW`.
            have hsum_eW :
                (∑ u : Fin wCount,
                  ((coefAdd a u * (P1.trace interp x (mulInd (eW u).1 (eW u).2)).toNat : ℕ) :
                    ZMod p)) =
                ∑ pair : Fin mCount × Fin p,
                  (((if pair.2.val = 0 then 0
                    else (∑ t ∈ Finset.univ.filter (fun t => (addGates a).wires t = pair.1),
                      ((addGates a).coeffs t).val * pair.2.val) % p) *
                    (P1.trace interp x (mulInd pair.1 pair.2)).toNat : ℕ) : ZMod p) := by
              refine Fintype.sum_equiv eW _ _ fun u => ?_
              simp [coefAdd]
            rw [hsum_eW, Fintype.sum_prod_type]
            have hswap :
                (∑ j : Fin mCount, ∑ r : Fin p,
                  (((if r.val = 0 then 0
                    else (∑ t ∈ Finset.univ.filter (fun t => (addGates a).wires t = j),
                      ((addGates a).coeffs t).val * r.val) % p) *
                    (P1.trace interp x (mulInd j r)).toNat : ℕ) : ZMod p)) =
                ∑ j : Fin mCount,
                  (∑ t ∈ Finset.univ.filter (fun t => (addGates a).wires t = j),
                    (addGates a).coeffs t) *
                  (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← hval_recon j, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr0 : r.val = 0
              · simp [hr0]
              · simp only [hr0, ↓reduceIte, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_sum]
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [ZMod.natCast_zmod_val]; ring
            rw [hswap]
            -- Fiberwise sum over `j = (addGates a).wires t`.
            calc (∑ j : Fin mCount,
                  (∑ t ∈ Finset.univ.filter (fun t => (addGates a).wires t = j),
                    (addGates a).coeffs t) *
                  (mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)))
                = ∑ j : Fin mCount, ∑ t ∈ Finset.univ.filter (fun t => (addGates a).wires t = j),
                    (addGates a).coeffs t *
                      (mulGates ((addGates a).wires t)).eval
                        (base.eval fun i => ((x i).toNat : ZMod p)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun t ht => ?_
                  rw [(Finset.mem_filter.1 ht).2]
              _ = ∑ t : Fin (addGates a).arity,
                    (addGates a).coeffs t *
                      (mulGates ((addGates a).wires t)).eval
                        (base.eval fun i => ((x i).toNat : ZMod p)) :=
                  Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
          refine ⟨g1 + aCount, P2, notG2, fun a => Wire.gate (Fin.natAdd g1 a),
            wCount, prevW, cAdd, coefAdd, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x
            have hw : (Wire.gate notG2 : Wire n _) = (Wire.gate notG1).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot1]
          · have hw : (Wire.gate notG2 : Wire n _) = (Wire.gate notG1).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD1]
          · intro a
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, addLs]
            exact weightedExtModLine_depthWith_le hn notG1 _ _ _ _ _ Dmul (by simp) hnotD1
              (fun u => hmulD _ _)
          · intro x a
            rw [addExtLayer_trace_new]
            simp only [Fin.eta, addLs]
            have hev := weightedExtModLine_eval (q := p) (mult := rad * multM) (c := cAdd a)
              hradM_pos hn notG1 (coefAdd a) (fun u => mulInd (eW u).1 (eW u).2) P1 x
            have hinterp : Unbounded.extInterpretation (modGate (p * (rad * multM))) = interp := by
              simp [interp, hM_p]
            rw [hinterp] at hev
            rw [hev (hnot1 x), Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← hlin1 x a]
            constructor
            · intro hne h0; exact hne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).1 h0))
            · intro hne h0; exact hne ((ZMod.natCast_eq_zero_iff _ p).2 (Nat.dvd_of_mod_eq_zero h0))
          · intro u
            dsimp only [prevW]
            rw [addExtLayer_wireDepthsWith_base]
            exact hmulD _ _
          · intro x a
            have htr : ∀ u : Fin wCount, P2.trace interp x (prevW u) =
                P1.trace interp x (mulInd (eW u).1 (eW u).2) := fun u =>
              addExtLayer_trace_base _ P1 addLs aCount le_rfl x _
            simp only [htr]
            exact hlin1 x a
        -- Split on `k' = 0` vs `k' ≥ 1`.
        cases k' with
        | zero =>
          cases base with
          | inputs =>
            let P0 := extConstNot n hn
            let notG0 : Fin 1 := ⟨0, by omega⟩
            let mulLs (idx : Fin (mCount + 1)) : Line Unbounded.extSignature n 1 :=
              if h : idx.val < mCount then
                ⟨.ac (.and (mulGates ⟨idx.val, h⟩).arity),
                  fun a => Wire.input ((mulGates ⟨idx.val, h⟩).wires a)⟩
              else
                ⟨.ac (.and 2), fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0⟩
            let P1 := addExtLayer P0 mulLs (mCount + 1) le_rfl
            let notG1 : Fin (1 + (mCount + 1)) := Fin.castAdd (mCount + 1) notG0
            let falseW : Wire n (1 + (mCount + 1)) := Wire.gate (Fin.natAdd 1 ⟨mCount, by omega⟩)
            let mulInd (j : Fin mCount) (r : Fin p) : Wire n (1 + (mCount + 1)) :=
              if (mulGates j).const.val = r.val then
                Wire.gate (Fin.natAdd 1 ⟨j.val, by omega⟩)
              else falseW
            have hnot1 : ∀ x, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩) := fun x => by
              have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
              rw [hw, addExtLayer_trace_base]; exact extConstNot_trace _ n hn x
            have hnotD1 : P1.wireDepthsWith extGateCost (.gate notG1) = 0 := by
              have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
              rw [hw, addExtLayer_wireDepthsWith_base]; exact extConstNot_wireDepth n hn
            have hfalse_ev : ∀ x, P1.trace interp x falseW = false := fun x => by
              rw [addExtLayer_trace_new]
              simp only [mulLs, lt_irrefl, ↓reduceDIte]
              simp only [Line.eval, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Function.comp_apply, decide_eq_false_iff_not]
              intro hall
              have h0 := hall ⟨0, by omega⟩
              have h1 := hall ⟨1, by omega⟩
              simp only [↓reduceIte, one_ne_zero] at h0 h1
              change x ⟨0, hn⟩ = true at h0
              have hnot : P0.trace interp x (.gate notG0) = !(x ⟨0, hn⟩) :=
                extConstNot_trace _ n hn x
              change P0.trace interp x (.gate notG0) = true at h1
              rw [hnot, h0] at h1; cases h1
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
                simp only [Line.eval, Unbounded.extInterpretation_ac,
                  Unbounded.interpretation_and, Function.comp_apply, Fin.eta]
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
            obtain ⟨g2, P2, notG2, addNz, wCount, prevW, cAdd, coefAdd, hg2, hnot2, hnotD2,
              haddD, haddEv, hprevD, hlin⟩ :=
              finishAddLayer P1 notG1 mulInd hnot1 hnotD1 hmulD hmulEv
            refine ⟨g2, P2, notG2, addNz, wCount, prevW, cAdd, coefAdd, ?_,
              by simp, hnot2, hnotD2,
              fun a => (haddD a).trans (by omega), haddEv,
              fun u => (hprevD u).trans (by omega), hlin⟩
            have hsb_ge1 : 1 ≤ stepBound (AltArithLayer.step AltArithLayer.inputs mCount aCount
                mulGates addGates).size := by
              dsimp only [stepBound]
              have h1 : 1 ≤ p ^ (2 * p) := Nat.one_le_pow _ _ hp.pos
              have h2 : 1 ≤ ((AltArithLayer.step AltArithLayer.inputs mCount aCount
                  mulGates addGates).size + 1) ^ ((p - 1) / 2) := Nat.one_le_pow _ _ (by omega)
              calc 1 = 1 * 1 * 1 := rfl
                _ ≤ 6 * p ^ (2 * p) * _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h2
            simp only [hg2, AltArithLayer.size_step, AltArithLayer.size_inputs,
              zero_add] at hsb_ge1 ⊢
            have hm1 : mCount + aCount + 1 ≤ (mCount + aCount + 1) * stepBound (mCount + aCount) :=
              Nat.le_mul_of_pos_right _ hsb_ge1
            omega
        | succ k0 =>
          -- `k = k0 + 2 ≥ 2`: use Proposition 10 + Lucas + CRT to simulate every `MOD_{p-1}` gate
          -- using `MOD_p` gates at depth `≤ 3*(k0+1) - 1`, `MOD_q` gates (`q ∣ rad`) at depth
          -- `≤ 3*(k0+1)`, and `AND` gates at depth `≤ 3*(k0+1) + 1`!
          obtain ⟨g0, P0, notG0, prevNz, wCount, prevW, cPrev, coefPrev, hg0, hprev_le,
            hnot0, hnotD0, hprevNzD, hprevNzEv, hprevWD, hprevLin⟩ := ih (by omega)
          let Dbase := 3 * (k0 + 1) - 2 -- depth of `prevW` (`≥ 1`)
          -- For each mul gate `j` and each `r : Fin p` (`r ≠ 0`), build the binary vector `Y(j, r)`
          -- whose weight modulo `p - 1` is `0` iff `∑ dlog(inputs) + dlog(const) ≡ dlog r (mod
          -- p-1)`.
          -- Crucial multiplicity reduction mod `p - 1`: each previous gate `a : Fin prev` has
          -- multiplicity `cnt j a = #{t | (mulGates j).wires t = a} % (p - 1) < p - 1`, so `|Y|`
          -- is bounded by `prev * (p - 1)^2 + (p - 1) ≤ (base.size + 1) * p^2`!
          let cnt (j : Fin mCount) (a : Fin prev) : ℕ :=
            #(Finset.univ.filter fun t : Fin (mulGates j).arity => (mulGates j).wires t = a) %
              (p - 1)
          let cShift (j : Fin mCount) (r : Fin p) : ℕ :=
            (dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ + (p - 1 - dlog r)) % (p - 1)
          let yWeight (j : Fin mCount) (a : Fin prev) (r' : Fin p) : ℕ :=
            if r'.val = 0 then 0 else (cnt j a * dlog r') % (p - 1)
          -- Index type for the binary vector `y` of `(j, r)`:
          -- either `(a, r', copy)` (with `copy < yWeight j a r'`) representing `[prevVal a = r']`,
          -- or `Sum.inr copy` (with `copy < cShift j r`) representing constant `1` (`0 % p = 0`).
          let yIdx (j : Fin mCount) (r : Fin p) : Type :=
            (Σ a : Fin prev, Σ r' : Fin p, Fin (yWeight j a r')) ⊕ Fin (cShift j r)
          have hyCard_le : ∀ j r, Fintype.card (yIdx j r) ≤ (base.size + 1) * p ^ 2 := by
            intro j r
            simp only [yIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
            have h1 : ∀ a : Fin prev, (∑ r' : Fin p, yWeight j a r') ≤ p * (p - 1) := fun a => by
              calc (∑ r' : Fin p, yWeight j a r')
                  ≤ ∑ _r' : Fin p, (p - 1) := Finset.sum_le_sum fun r' _ => by
                      dsimp only [yWeight]; split_ifs
                      · omega
                      · exact le_of_lt (Nat.mod_lt _ (by omega))
                _ = p * (p - 1) := by simp
            have h2 : (∑ a : Fin prev, ∑ r' : Fin p, yWeight j a r') ≤ prev * (p * (p - 1)) := by
              calc (∑ a : Fin prev, ∑ r' : Fin p, yWeight j a r')
                  ≤ ∑ _a : Fin prev, p * (p - 1) := Finset.sum_le_sum fun a _ => h1 a
                _ = prev * (p * (p - 1)) := by simp
            have h3 : cShift j r < p - 1 := Nat.mod_lt _ (by omega)
            have h4 : prev * (p * (p - 1)) ≤ base.size * p ^ 2 := by
              calc prev * (p * (p - 1)) ≤ base.size * (p * p) := by gcongr; omega
                _ = base.size * p ^ 2 := by ring
            have h5 : p - 1 ≤ p ^ 2 := by
              rw [sq]; have : p ≤ p * p := Nat.le_mul_self p; omega
            calc (∑ a : Fin prev, ∑ r' : Fin p, yWeight j a r') + cShift j r
                ≤ base.size * p ^ 2 + p ^ 2 := by omega
              _ = (base.size + 1) * p ^ 2 := by ring
          let yN (j : Fin mCount) (r : Fin p) : ℕ := Fintype.card (yIdx j r)
          let eY (j : Fin mCount) (r : Fin p) : Fin (yN j r) ≃ yIdx j r :=
            (Fintype.equivFinOfCardEq rfl).symm
          -- Linear form modulo `p` for each entry `u : Fin (yN j r)`: `y_u = 1 ↔ L_u(prevW) % p =
          -- 0`.
          let yConst (j : Fin mCount) (r : Fin p) (u : Fin (yN j r)) : ℕ :=
            match eY j r u with
            | Sum.inl ⟨a, r', _⟩ => (cPrev a + (p - r'.val) % p) % p
            | Sum.inr _ => 0
          let yCoef (j : Fin mCount) (r : Fin p) (u : Fin (yN j r)) (w : Fin wCount) : ℕ :=
            match eY j r u with
            | Sum.inl ⟨a, _, _⟩ => coefPrev a w
            | Sum.inr _ => 0
          -- For every `(q, e) ∈ qePairs`, pick Proposition 10 coefficients for `AND` of `q ^ e`
          -- `MOD_p` gates modulo `q` (using `Nat.Coprime q p`!).
          have hprop10 : ∀ pair : { z : ℕ × ℕ // z ∈ qePairs },
              ∃ (u0 : Fin pair.1.1) (u : (Fin (pair.1.1 ^ pair.1.2) → Fin p) → Fin pair.1.1),
                ∀ z : Fin (pair.1.1 ^ pair.1.2) → ℕ,
                  (u0.val + ∑ vec : Fin (pair.1.1 ^ pair.1.2) → Fin p,
                    (u vec).val * if (∑ i, (vec i).val * z i) % p ≠ 0 then 1 else 0) % pair.1.1 =
                    if ∀ i, z i % p = 0 then 1 else 0 := by
            intro ⟨⟨q, e⟩, hmem⟩
            obtain ⟨hq, _⟩ := hqe_spec (q, e) hmem
            have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
            have hqlt : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega)
              (Nat.dvd_of_mem_primeFactors hq)) (by omega)
            have hcop : Nat.Coprime q p :=
              (hp.coprime_iff_not_dvd.2 fun hd => absurd (Nat.le_of_dvd hqp.pos hd)
                (not_le_of_gt hqlt)).symm
            obtain ⟨u0, u, hu⟩ :=
              proposition10_linearization_not_dvd hqp.two_le hp.two_le hcop (q ^ e) (fun _ => false)
            refine ⟨u0, u, fun z => ?_⟩
            rw [hu z]
            congr 1
            exact propext ⟨fun h i => by simpa using h i, fun h i => by simp [h i]⟩
          let u0P10 (pair : { z : ℕ × ℕ // z ∈ qePairs }) : Fin pair.1.1 :=
            Classical.choose (hprop10 pair)
          let uP10 (pair : { z : ℕ × ℕ // z ∈ qePairs }) :
              (Fin (pair.1.1 ^ pair.1.2) → Fin p) → Fin pair.1.1 :=
            Classical.choose (Classical.choose_spec (hprop10 pair))
          have huP10_spec (pair : { z : ℕ × ℕ // z ∈ qePairs }) :=
            Classical.choose_spec (Classical.choose_spec (hprop10 pair))
          -- Build the flat index type for all new `MOD_p` gates at depth `≤ Dbase + 1 =
          -- 3*(k0+1)-1`:
          -- `(j, r, pair, S, vec)` where `S ⊆ Fin (yN j r)` has `|S| = q ^ e` and
          -- `vec : Fin (q ^ e) → Fin p`.
          let modPKey : Type :=
            Σ j : Fin mCount, Σ r : Fin p, Σ pair : { z : ℕ × ℕ // z ∈ qePairs },
              Σ _S : { S : Finset (Fin (yN j r)) //
                S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard
                (pair.1.1 ^ pair.1.2) },
                (Fin (pair.1.1 ^ pair.1.2) → Fin p)
          let gModP := Fintype.card modPKey
          let eModP : Fin gModP ≃ modPKey := (Fintype.equivFinOfCardEq rfl).symm
          let eSet {N d : ℕ}
            (S : { S : Finset (Fin N) // S ∈ (Finset.univ : Finset (Fin N)).powersetCard d }) :
              Fin d ≃ { u : Fin N // u ∈ S.1 } :=
            (Fintype.equivFinOfCardEq (by
              rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.1 S.2).2)).symm
          let modPLs (idx : Fin gModP) : Line Unbounded.extSignature n g0 :=
            let ⟨j, r, pair, S, vec⟩ := eModP idx
            weightedExtModLine hn notG0 (rad * multM)
              ((∑ i : Fin (pair.1.1 ^ pair.1.2), (vec i).val * yConst j r (eSet S i).1) % p)
              (fun w : Fin wCount =>
                (∑ i : Fin (pair.1.1 ^ pair.1.2), (vec i).val * yCoef j r (eSet S i).1 w) % p)
              prevW
          let P0a := addExtLayer P0 modPLs gModP le_rfl
          let notG0a : Fin (g0 + gModP) := Fin.castAdd gModP notG0
          -- Layer 2: for each `(j, r, pair)`, one `MOD_q` gate (simulated by `MOD_M` since `q ∣
          -- rad`,
          -- `rad * p * multM = M`) summing Proposition 10 outputs over all `S` of size `q ^ e`,
          -- followed by a `NOT` gate (cost `0`) to test `= 0 mod q`.
          let modQKey : Type := Fin mCount × Fin p × { z : ℕ × ℕ // z ∈ qePairs }
          let gModQ := Fintype.card modQKey
          let eModQ : Fin gModQ ≃ modQKey := (Fintype.equivFinOfCardEq rfl).symm
          let modQLs (idx : Fin gModQ) : Line Unbounded.extSignature n (g0 + gModP) :=
            let (j, r, pair) := eModQ idx
            let q := pair.1.1
            let multQ := p * (rad / q) * multM
            let Sset := { S : Finset (Fin (yN j r)) //
              S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard (q ^ pair.1.2) }
            weightedExtModLine hn notG0a multQ
              ((Fintype.card Sset * (u0P10 pair).val) % q)
              (fun pSV : Sset × (Fin (q ^ pair.1.2) → Fin p) => (uP10 pair pSV.2).val)
              (fun pSV => Wire.gate (Fin.natAdd g0 (eModP.symm ⟨j, r, pair, pSV.1, pSV.2⟩)))
          let P0b := addExtLayer P0a modQLs gModQ le_rfl
          let notG0b : Fin (g0 + gModP + gModQ) := Fin.castAdd gModQ notG0a
          let notQLs (idx : Fin gModQ) : Line Unbounded.extSignature n (g0 + gModP + gModQ) :=
            ⟨.ac .not, fun _ => Wire.gate (Fin.natAdd (g0 + gModP) idx)⟩
          let P0c := addExtLayer P0b notQLs gModQ le_rfl
          let notG0c : Fin (g0 + gModP + gModQ + gModQ) := Fin.castAdd gModQ notG0b
          -- Layer 3: for each `(j, r)`, one `AND` gate combining all `prevNz (wires t)` and all
          -- `notQ (j, r, pair)` (depth `≤ Dbase + 3 = 3*(k0+1) + 1`).
          let eMP : Fin (mCount * p) ≃ Fin mCount × Fin p := finProdFinEquiv.symm
          let eQE : Fin #qePairs ≃ { z : ℕ × ℕ // z ∈ qePairs } :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe qePairs)).symm
          let andLine (j : Fin mCount) (r : Fin p) :
              Line Unbounded.extSignature n (g0 + gModP + gModQ + gModQ) :=
            if (mulGates j).const = 0 then
              ⟨.ac (.and 2), fun a => if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0c⟩
            else
              ⟨.ac (.and ((mulGates j).arity + #qePairs)), fun a =>
                if h : a.val < (mulGates j).arity then
                  (((prevNz ((mulGates j).wires ⟨a.val, h⟩)).castAdd gModP).castAdd gModQ).castAdd
                    gModQ
                else
                  Wire.gate (Fin.natAdd (g0 + gModP + gModQ)
                    (eModQ.symm (j, r, eQE ⟨a.val - (mulGates j).arity, by
                      have ha : a.val < (mulGates j).arity + #qePairs := a.isLt; omega⟩)))⟩
          let andLs (idx : Fin (mCount * p)) :
              Line Unbounded.extSignature n (g0 + gModP + gModQ + gModQ) :=
            andLine (eMP idx).1 (eMP idx).2
          let P1 := addExtLayer P0c andLs (mCount * p) le_rfl
          let notG1 : Fin (g0 + gModP + gModQ + gModQ + mCount * p) :=
            Fin.castAdd (mCount * p) notG0c
          let mulInd (j : Fin mCount) (r : Fin p) :
              Wire n (g0 + gModP + gModQ + gModQ + mCount * p) :=
            Wire.gate (Fin.natAdd (g0 + gModP + gModQ + gModQ) (eMP.symm (j, r)))
          -- Trace & depth preservation for `notG`.
          have hnot0a : ∀ x, P0a.trace interp x (.gate notG0a) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG0a : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0]
          have hnot0b : ∀ x, P0b.trace interp x (.gate notG0b) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG0b : Wire n _) = (Wire.gate notG0a).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0a]
          have hnot0c : ∀ x, P0c.trace interp x (.gate notG0c) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG0c : Wire n _) = (Wire.gate notG0b).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0b]
          have hnot1 : ∀ x, P1.trace interp x (.gate notG1) = !(x ⟨0, hn⟩) := fun x => by
            have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0c).castAdd _ := rfl
            rw [hw, addExtLayer_trace_base, hnot0c]
          have hnotD0a : P0a.wireDepthsWith extGateCost (.gate notG0a) = 0 := by
            have hw : (Wire.gate notG0a : Wire n _) = (Wire.gate notG0).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0]
          have hnotD0b : P0b.wireDepthsWith extGateCost (.gate notG0b) = 0 := by
            have hw : (Wire.gate notG0b : Wire n _) = (Wire.gate notG0a).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0a]
          have hnotD0c : P0c.wireDepthsWith extGateCost (.gate notG0c) = 0 := by
            have hw : (Wire.gate notG0c : Wire n _) = (Wire.gate notG0b).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0b]
          have hnotD1 : P1.wireDepthsWith extGateCost (.gate notG1) = 0 := by
            have hw : (Wire.gate notG1 : Wire n _) = (Wire.gate notG0c).castAdd _ := rfl
            rw [hw, addExtLayer_wireDepthsWith_base, hnotD0c]
          -- Depth bounds on `P0a`, `P0b`, `P0c`, `P1`.
          have hmodPD : ∀ idx : Fin gModP,
              P0a.wireDepthsWith extGateCost (.gate (Fin.natAdd g0 idx)) ≤ Dbase + 1 :=
                fun idx => by
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, modPLs]
            exact weightedExtModLine_depthWith_le hn notG0 _ _ _ _ _ Dbase (by simp) hnotD0 hprevWD
          have hmodQD : ∀ idx : Fin gModQ,
              P0b.wireDepthsWith extGateCost (.gate (Fin.natAdd (g0 + gModP) idx)) ≤ Dbase + 2 :=
            fun idx => by
              rw [addExtLayer_wireDepthsWith_new]
              simp only [Fin.eta, modQLs]
              exact weightedExtModLine_depthWith_le hn notG0a _ _ _ _ _ (Dbase + 1) (by simp)
                hnotD0a (fun _ => hmodPD _)
          have hnotQD : ∀ idx : Fin gModQ,
              P0c.wireDepthsWith extGateCost (.gate (Fin.natAdd (g0 + gModP + gModQ) idx)) ≤
                Dbase + 2 := fun idx => by
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, notQLs]
            exact (line_depthWith_le _ _ (Dbase + 2) fun _ => hmodQD _).trans
              (by simp)
          have hmulD : ∀ j r, P1.wireDepthsWith extGateCost (mulInd j r) ≤ Dbase + 3 :=
            fun j r => by
            dsimp only [mulInd]
            rw [addExtLayer_wireDepthsWith_new]
            simp only [Fin.eta, andLs, Equiv.apply_symm_apply]
            dsimp only [andLine]
            split_ifs
            · refine (line_depthWith_le _ _ (Dbase + 2) fun a => ?_).trans (by simp)
              dsimp only
              split_ifs
              · simp
              · simp [hnotD0c]
            · refine (line_depthWith_le _ _ (Dbase + 2) fun a => ?_).trans (by simp)
              dsimp only
              split_ifs with ha
              · rw [addExtLayer_wireDepthsWith_base, addExtLayer_wireDepthsWith_base,
                  addExtLayer_wireDepthsWith_base]
                exact (hprevNzD _).trans (by dsimp only [Dbase]; omega)
              · exact hnotQD _
          -- Correctness of `P1` for every `(j, r)` with `r ≠ 0`.
          have hmulEv : ∀ (x : BitString n) (j : Fin mCount) (r : Fin p), r.val ≠ 0 →
              P1.trace interp x (mulInd j r) =
                decide ((mulGates j).eval (base.eval fun i => ((x i).toNat : ZMod p)) =
                  (r.val : ZMod p)) := by
            intro x j r hr
            have hr_ne0 : (r.val : ZMod p) ≠ 0 := fun h0 => by
              have hd := (ZMod.natCast_eq_zero_iff r.val p).1 h0
              exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd) (not_le_of_gt r.isLt)
            set prevVal := base.eval (fun i => ((x i).toNat : ZMod p))
            -- Define the exact natural linear value `Lval u` and bit `yBit u` for `u : Fin (yN j
            -- r)`.
            let Lval (u : Fin (yN j r)) : ℕ :=
              yConst j r u + ∑ w : Fin wCount, yCoef j r u w * (P0.trace interp x (prevW w)).toNat
            let yBit : BitString (yN j r) := fun u => decide (Lval u % p = 0)
            -- Verify `Lval u % p = 0` checks `[prevVal a = r']` (or `true` for constant-1 copies).
            have hyBit_spec : ∀ u : Fin (yN j r),
                yBit u = match eY j r u with
                  | Sum.inl ⟨a, r', _⟩ => decide (prevVal a = (r'.val : ZMod p))
                  | Sum.inr _ => true := by
              intro u
              have hcase : ∀ z : yIdx j r, eY j r u = z →
                  yBit u = match z with
                    | Sum.inl ⟨a, r', _⟩ => decide (prevVal a = (r'.val : ZMod p))
                    | Sum.inr _ => true := by
                intro z hz
                dsimp only [yBit, Lval, yConst, yCoef]
                simp only [hz]
                cases z with
                | inr c => simp
                | inl p1 =>
                  rcases p1 with ⟨a, r', _⟩
                  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
                  have hcast :
                      (((cPrev a + (p - r'.val) % p) % p +
                        ∑ w : Fin wCount,
                          coefPrev a w * (P0.trace interp x (prevW w)).toNat : ℕ) :
                        ZMod p) = prevVal a - (r'.val : ZMod p) := by
                    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod]
                    have hsub : ((p - r'.val : ℕ) : ZMod p) = - (r'.val : ZMod p) := by
                      rw [Nat.cast_sub (le_of_lt r'.isLt), ZMod.natCast_self, zero_sub]
                    rw [hsub]
                    have hlin := hprevLin x a
                    rw [Nat.cast_add] at hlin
                    linear_combination hlin
                  constructor
                  · intro h0
                    have hz0 := (ZMod.natCast_eq_zero_iff _ p).2 (Nat.dvd_of_mod_eq_zero h0)
                    rw [hcast, sub_eq_zero] at hz0; exact hz0
                  · intro heq
                    have hz0 : (((cPrev a + (p - r'.val) % p) % p +
                        ∑ w : Fin wCount,
                          coefPrev a w * (P0.trace interp x (prevW w)).toNat : ℕ) :
                        ZMod p) = 0 := by rw [hcast, heq, sub_self]
                    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).1 hz0)
              exact hcase (eY j r u) rfl
            -- Verify `P0a` evaluates each Prop-10 `MOD_p` gate correctly.
            have hmodP_ev : ∀ (pair : { z : ℕ × ℕ // z ∈ qePairs })
                (S : { S : Finset (Fin (yN j r)) //
                  S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard (pair.1.1 ^ pair.1.2) })
                (vec : Fin (pair.1.1 ^ pair.1.2) → Fin p),
                P0a.trace interp x (.gate (Fin.natAdd g0 (eModP.symm ⟨j, r, pair, S, vec⟩))) =
                  decide ((∑ i : Fin (pair.1.1 ^ pair.1.2), (vec i).val * Lval (eSet S i).1) %
                    p ≠ 0) := by
              intro pair S vec
              rw [addExtLayer_trace_new]
              simp only [Fin.eta, modPLs, Equiv.apply_symm_apply]
              have hev := weightedExtModLine_eval (q := p) (mult := rad * multM)
                (c := (∑ i : Fin (pair.1.1 ^ pair.1.2),
                  (vec i).val * yConst j r (eSet S i).1) % p)
                hradM_pos hn notG0
                (fun w : Fin wCount =>
                  (∑ i : Fin (pair.1.1 ^ pair.1.2), (vec i).val * yCoef j r (eSet S i).1 w) % p)
                prevW P0 x
              have hinterp : Unbounded.extInterpretation (modGate (p * (rad * multM))) =
                interp := by
                simp [interp, hM_p]
              rw [hinterp] at hev
              rw [hev (hnot0 x)]
              congr 1; congr 1
              -- Show both sides are congruent modulo `p`.
              have hmod :
                  ((∑ i : Fin (pair.1.1 ^ pair.1.2), (vec i).val * yConst j r (eSet S i).1) % p +
                    ∑ w : Fin wCount,
                      ((∑ i : Fin (pair.1.1 ^ pair.1.2),
                        (vec i).val * yCoef j r (eSet S i).1 w) % p) *
                        (P0.trace interp x (prevW w)).toNat) % p =
                  (∑ i : Fin (pair.1.1 ^ pair.1.2), (vec i).val * Lval (eSet S i).1) % p := by
                have hterm_mod : ∀ w : Fin wCount,
                    (((∑ i : Fin (pair.1.1 ^ pair.1.2),
                      (vec i).val * yCoef j r (eSet S i).1 w) % p) *
                        (P0.trace interp x (prevW w)).toNat) % p =
                    ((∑ i : Fin (pair.1.1 ^ pair.1.2),
                      (vec i).val * yCoef j r (eSet S i).1 w) *
                        (P0.trace interp x (prevW w)).toNat) % p := fun w => by
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                have hsum_mod :
                    (∑ w : Fin wCount,
                      ((∑ i : Fin (pair.1.1 ^ pair.1.2),
                        (vec i).val * yCoef j r (eSet S i).1 w) % p) *
                        (P0.trace interp x (prevW w)).toNat) % p =
                    (∑ w : Fin wCount,
                      (∑ i : Fin (pair.1.1 ^ pair.1.2),
                        (vec i).val * yCoef j r (eSet S i).1 w) *
                        (P0.trace interp x (prevW w)).toNat) % p := by
                  rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun w _ => hterm_mod w,
                    ← Finset.sum_nat_mod]
                rw [Nat.add_mod, Nat.mod_mod, hsum_mod, ← Nat.add_mod]
                congr 1
                simp only [Lval, Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum,
                  Finset.sum_mul]
                congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
              rw [hmod]
            -- Verify `P0c` evaluates each `notQ (j, r, pair)` gate as `e_{q^e}(yBit) % q = 0`.
            have hnotQ_ev : ∀ pair : { z : ℕ × ℕ // z ∈ qePairs },
                P0c.trace interp x (.gate (Fin.natAdd (g0 + gModP + gModQ)
                  (eModQ.symm (j, r, pair)))) =
                  decide ((∑ S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard
                    (pair.1.1 ^ pair.1.2), ∏ u ∈ S, (yBit u).toNat) % pair.1.1 = 0) := by
              intro pair
              rw [addExtLayer_trace_new]
              simp only [Fin.eta, notQLs, Line.eval, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_not, Function.comp_apply]
              change (!(P0b.trace interp x
                (.gate (Fin.natAdd (g0 + gModP) (eModQ.symm (j, r, pair)))))) = _
              rw [addExtLayer_trace_new]
              simp only [Fin.eta, modQLs, Equiv.apply_symm_apply]
              obtain ⟨hq, _⟩ := hqe_spec pair.1 pair.2
              have hqp : pair.1.1.Prime := Nat.prime_of_mem_primeFactors hq
              have hqdvd : pair.1.1 ∣ rad := dvd_natRad_of_mem_primeFactors hq
              let multQ := p * (rad / pair.1.1) * multM
              have hmultQ_pos : 0 < multQ := by
                have hdiv_pos : 0 < rad / pair.1.1 :=
                  Nat.div_pos (Nat.le_of_dvd hrad_pos hqdvd) hqp.pos
                exact Nat.mul_pos (Nat.mul_pos hp.pos hdiv_pos) hmultM_pos
              have hMq : M = pair.1.1 * multQ := by
                dsimp only [multQ]
                rw [hM_eq]
                have hmul := Nat.mul_div_cancel' hqdvd
                calc p * rad * multM = p * (pair.1.1 * (rad / pair.1.1)) * multM := by rw [hmul]
                  _ = pair.1.1 * (p * (rad / pair.1.1) * multM) := by ring
              let Sset := { S : Finset (Fin (yN j r)) //
                S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard (pair.1.1 ^ pair.1.2) }
              have hev := weightedExtModLine_eval (q := pair.1.1) (mult := multQ)
                (c := (Fintype.card Sset * (u0P10 pair).val) % pair.1.1) hmultQ_pos hn notG0a
                (fun pSV : Sset × (Fin (pair.1.1 ^ pair.1.2) → Fin p) => (uP10 pair pSV.2).val)
                (fun pSV => Wire.gate (Fin.natAdd g0 (eModP.symm ⟨j, r, pair, pSV.1, pSV.2⟩)))
                P0a x
              have hinterp : Unbounded.extInterpretation (modGate (pair.1.1 * multQ)) = interp := by
                simp [interp, hMq]
              rw [hinterp] at hev
              rw [hev (hnot0a x)]
              rw [← decide_not]
              simp only [not_not]
              congr 1; congr 1
              -- Regroup sum by `S ∈ Sset` and apply `huP10_spec pair`!
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have hgroup :
                  (Fintype.card Sset * (u0P10 pair).val +
                    ∑ pSV : Sset × (Fin (pair.1.1 ^ pair.1.2) → Fin p),
                      (uP10 pair pSV.2).val *
                        (P0a.trace interp x (.gate (Fin.natAdd g0
                          (eModP.symm ⟨j, r, pair, pSV.1, pSV.2⟩)))).toNat) =
                  ∑ S : Sset,
                    ((u0P10 pair).val +
                      ∑ vec : Fin (pair.1.1 ^ pair.1.2) → Fin p,
                        (uP10 pair vec).val *
                          if (∑ i, (vec i).val * Lval (eSet S i).1) % p ≠ 0 then 1 else 0) := by
                rw [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, smul_eq_mul]
                congr 1
                refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun vec _ => ?_
                rw [hmodP_ev pair S vec]
                split_ifs with h <;> simp [h]
              rw [hgroup, Finset.sum_nat_mod]
              have hterm : ∀ S : Sset,
                  ((u0P10 pair).val +
                    ∑ vec : Fin (pair.1.1 ^ pair.1.2) → Fin p,
                      (uP10 pair vec).val *
                        if (∑ i, (vec i).val * Lval (eSet S i).1) % p ≠ 0 then 1 else 0) %
                    pair.1.1 = ∏ u ∈ S.1, (yBit u).toNat := fun S => by
                rw [huP10_spec pair (fun i => Lval (eSet S i).1)]
                by_cases hall : ∀ i : Fin (pair.1.1 ^ pair.1.2), Lval (eSet S i).1 % p = 0
                · rw [ite_eq_left_iff.2 fun ha => absurd hall ha]
                  symm
                  refine Finset.prod_eq_one fun u hu => ?_
                  have hi := hall ((eSet S).symm ⟨u, hu⟩)
                  have heq : (eSet S ((eSet S).symm ⟨u, hu⟩)).1 = u := by
                    rw [Equiv.apply_symm_apply]
                  rw [heq] at hi
                  simp [yBit, hi]
                · rw [ite_eq_right_iff.2 fun ha => absurd ha hall]
                  push Not at hall
                  obtain ⟨i, hi⟩ := hall
                  symm
                  refine Finset.prod_eq_zero (eSet S i).2 ?_
                  simp [yBit, hi]
              rw [Finset.sum_congr rfl fun S _ => hterm S]
              congr 1
              exact Finset.sum_coe_sort _ (fun S => ∏ u ∈ S, (yBit u).toNat)
            -- Now evaluate the `AND` gate `mulInd j r`!
            dsimp only [mulInd]
            rw [addExtLayer_trace_new]
            simp only [Fin.eta, andLs, Equiv.apply_symm_apply]
            dsimp only [andLine]
            by_cases hc0 : (mulGates j).const = 0
            · simp only [hc0, ↓reduceIte, ArithMulGate.eval_eq, zero_mul]
              simp only [Line.eval, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Function.comp_apply]
              have hfalse : decide (∀ a : Fin 2, P0c.trace interp x
                  (if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0c) = true) = false := by
                rw [decide_eq_false_iff_not]
                intro hall
                have h0 := hall ⟨0, by omega⟩
                have h1 := hall ⟨1, by omega⟩
                simp only [↓reduceIte, one_ne_zero, Program.trace_input, hnot0c] at h0 h1
                rw [h0] at h1; cases h1
              change decide (∀ a : Fin 2, P0c.trace interp x
                (if a.val = 0 then Wire.input ⟨0, hn⟩ else Wire.gate notG0c) = true) = _
              rw [hfalse, eq_comm, decide_eq_false_iff_not]
              exact hr_ne0.symm
            · simp only [hc0, ↓reduceIte]
              simp only [Line.eval, Unbounded.extInterpretation_ac,
                Unbounded.interpretation_and, Function.comp_apply]
              change decide (∀ a : Fin ((mulGates j).arity + #qePairs),
                P0c.trace interp x
                  (if h : a.val < (mulGates j).arity then
                    (((prevNz ((mulGates j).wires ⟨a.val, h⟩)).castAdd gModP).castAdd
                      gModQ).castAdd gModQ
                  else Wire.gate (Fin.natAdd (g0 + gModP + gModQ)
                    (eModQ.symm (j, r, eQE ⟨a.val - (mulGates j).arity, by
                      have ha : a.val < (mulGates j).arity + #qePairs := a.isLt; omega⟩)))) =
                  true) = _
              rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
              have hand_iff :
                  (∀ a : Fin ((mulGates j).arity + #qePairs),
                    P0c.trace interp x
                      (if h : a.val < (mulGates j).arity then
                        (((prevNz ((mulGates j).wires ⟨a.val, h⟩)).castAdd gModP).castAdd
                          gModQ).castAdd gModQ
                      else Wire.gate (Fin.natAdd (g0 + gModP + gModQ)
                        (eModQ.symm (j, r, eQE ⟨a.val - (mulGates j).arity, by
                          have ha : a.val < (mulGates j).arity + #qePairs := a.isLt; omega⟩)))) =
                      true) ↔
                  ((∀ t : Fin (mulGates j).arity, prevVal ((mulGates j).wires t) ≠ 0) ∧
                    (p - 1) ∣ BitString.weight yBit) := by
                rw [dvd_weight_iff_esymm_mod (by omega : 0 < p - 1) yBit]
                constructor
                · intro hall
                  refine ⟨fun t => ?_, fun q hq e he => ?_⟩
                  · have ht := hall ⟨t.val, by omega⟩
                    simp only [t.isLt, ↓reduceDIte] at ht
                    dsimp only [P0c, P0b, P0a] at ht
                    rw [addExtLayer_trace_base, addExtLayer_trace_base,
                      addExtLayer_trace_base] at ht
                    rw [hprevNzEv, decide_eq_true_iff] at ht
                    exact ht
                  · have hmem : (q, e) ∈ qePairs := by
                      simp only [qePairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
                        Prod.mk.injEq]
                      exact ⟨q, hq, e, he, rfl, rfl⟩
                    let idxQE := eQE.symm ⟨(q, e), hmem⟩
                    have ha := hall ⟨(mulGates j).arity + idxQE.val, by omega⟩
                    have hnotlt : ¬ ((mulGates j).arity + idxQE.val < (mulGates j).arity) := by
                      omega
                    simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left] at ha
                    have heq_qe : eQE ⟨idxQE.val, by omega⟩ = ⟨(q, e), hmem⟩ := by
                      change eQE idxQE = _
                      exact eQE.apply_symm_apply ⟨(q, e), hmem⟩
                    rw [heq_qe, hnotQ_ev, decide_eq_true_iff] at ha
                    exact ha
                · rintro ⟨hnz, hluc⟩ a
                  by_cases ha : a.val < (mulGates j).arity
                  · simp only [ha, ↓reduceDIte]
                    dsimp only [P0c, P0b, P0a]
                    rw [addExtLayer_trace_base, addExtLayer_trace_base, addExtLayer_trace_base]
                    rw [hprevNzEv, decide_eq_true_iff]
                    exact hnz ⟨a.val, ha⟩
                  · simp only [ha, ↓reduceDIte]
                    rw [hnotQ_ev, decide_eq_true_iff]
                    obtain ⟨hq, he⟩ := hqe_spec (eQE ⟨a.val - (mulGates j).arity, by
                      have ha' : a.val < (mulGates j).arity + #qePairs := a.isLt; omega⟩).1
                      (eQE ⟨a.val - (mulGates j).arity, by
                        have ha' : a.val < (mulGates j).arity + #qePairs := a.isLt; omega⟩).2
                    exact hluc _ hq _ he
              rw [hand_iff]
              -- When all inputs are nonzero, `BitString.weight yBit ≡ cShift + ∑ dlog(inputs) mod
              -- (p-1)`.
              have hwt_when_nz :
                  (∀ t : Fin (mulGates j).arity, prevVal ((mulGates j).wires t) ≠ 0) →
                  ((p - 1) ∣ BitString.weight yBit ↔
                    (mulGates j).eval prevVal = (r.val : ZMod p)) := by
                intro hnz
                have hwt_eq : BitString.weight yBit =
                    cShift j r + ∑ a : Fin prev, ∑ r' : Fin p,
                      yWeight j a r' * (decide (prevVal a = (r'.val : ZMod p))).toNat := by
                  rw [BitString.weight_eq_sum_toNat]
                  have he : (∑ u : Fin (yN j r), (yBit u).toNat) =
                      ∑ v : yIdx j r,
                        (match v with
                        | Sum.inl ⟨a, r', _⟩ => decide (prevVal a = (r'.val : ZMod p))
                        | Sum.inr _ => true).toNat := by
                    refine Fintype.sum_equiv (eY j r) _ _ fun u => ?_
                    rw [hyBit_spec u]
                  rw [he, Fintype.sum_sum_type, add_comm]
                  congr 1
                  · simp
                  · rw [Fintype.sum_sigma]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Fintype.sum_sigma]
                    refine Finset.sum_congr rfl fun r' _ => by simp
                have hwt_mod : BitString.weight yBit % (p - 1) =
                    ((dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ +
                      ∑ t : Fin (mulGates j).arity,
                        dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩) +
                      (p - 1 - dlog r)) % (p - 1) := by
                  rw [hwt_eq]
                  -- Group `∑ t, dlog (prevVal (wires t))` fiberwise over `a : Fin prev`.
                  have hfib :
                      (∑ t : Fin (mulGates j).arity,
                        dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩) =
                      ∑ a : Fin prev,
                        #(Finset.univ.filter fun t : Fin (mulGates j).arity =>
                          (mulGates j).wires t = a) *
                          dlog ⟨(prevVal a).val, ZMod.val_lt _⟩ := by
                    rw [← Finset.sum_fiberwise_of_maps_to (g := (mulGates j).wires)
                      (fun _ _ => Finset.mem_univ _)]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    have hconst : ∀ t ∈ Finset.univ.filter (fun t => (mulGates j).wires t = a),
                        dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩ =
                          dlog ⟨(prevVal a).val, ZMod.val_lt _⟩ := fun t ht => by
                      rw [(Finset.mem_filter.1 ht).2]
                    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
                  -- For each `a : Fin prev` occurring in `mulGates j`, `∑ r', yWeight j a r' *
                  -- [prevVal a = r'] ≡ cnt j a * dlog(prevVal a) mod (p-1)`.
                  have hterm_a : ∀ a : Fin prev,
                      (∑ r' : Fin p, yWeight j a r' *
                        (decide (prevVal a = (r'.val : ZMod p))).toNat) % (p - 1) =
                      (#(Finset.univ.filter fun t : Fin (mulGates j).arity =>
                        (mulGates j).wires t = a) *
                        dlog ⟨(prevVal a).val, ZMod.val_lt _⟩) % (p - 1) := by
                    intro a
                    by_cases hocc : ∃ t : Fin (mulGates j).arity, (mulGates j).wires t = a
                    · obtain ⟨t0, ht0⟩ := hocc
                      have hva0 : prevVal a ≠ 0 := by rw [← ht0]; exact hnz t0
                      have hva_val0 : (prevVal a).val ≠ 0 := fun h0 => hva0 (by
                        rw [← ZMod.natCast_zmod_val (prevVal a), h0]; exact Nat.cast_zero)
                      have hsum_single :
                          (∑ r' : Fin p, yWeight j a r' *
                            (decide (prevVal a = (r'.val : ZMod p))).toNat) =
                          yWeight j a ⟨(prevVal a).val, ZMod.val_lt _⟩ := by
                        have hconv : ∀ r' : Fin p,
                            yWeight j a r' * (decide (prevVal a = (r'.val : ZMod p))).toNat =
                            if r' = ⟨(prevVal a).val,
                              ZMod.val_lt _⟩ then yWeight j a r' else 0 := by
                          intro r'
                          have heq_iff : (prevVal a = (r'.val : ZMod p)) ↔
                              r' = ⟨(prevVal a).val, ZMod.val_lt _⟩ := by
                            constructor
                            · intro h; ext
                              have := congrArg ZMod.val h
                              rw [ZMod.val_natCast, Nat.mod_eq_of_lt r'.isLt] at this
                              exact this.symm
                            · intro h; rw [h]; exact (ZMod.natCast_zmod_val _).symm
                          by_cases hrv : r' = ⟨(prevVal a).val, ZMod.val_lt _⟩
                          · rw [hrv]
                            simp only [↓reduceIte, ZMod.natCast_zmod_val, decide_true,
                              Bool.toNat_true, mul_one]
                          · have hne : prevVal a ≠ (r'.val : ZMod p) := fun h => hrv (heq_iff.1 h)
                            simp only [hrv, ↓reduceIte, decide_eq_false hne, Bool.toNat_false,
                              mul_zero]
                        simp [Finset.sum_congr rfl fun r' _ => hconv r']
                      rw [hsum_single]
                      simp only [yWeight, hva_val0, ↓reduceIte, Nat.mod_mod, cnt]
                      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                    · have hemp : Finset.univ.filter (fun t : Fin (mulGates j).arity =>
                          (mulGates j).wires t = a) = ∅ := by
                        rw [Finset.filter_eq_empty_iff]
                        intro t _; exact fun ht => hocc ⟨t, ht⟩
                      have hcnt0 : cnt j a = 0 := by simp [cnt, hemp]
                      have hyw0 : ∀ r', yWeight j a r' = 0 := fun r' => by
                        simp [yWeight, hcnt0]
                      simp [hemp, hyw0]
                  rw [hfib, Nat.add_mod, Finset.sum_nat_mod,
                    Finset.sum_congr rfl fun a _ => hterm_a a, ← Finset.sum_nat_mod]
                  dsimp only [cShift]
                  rw [Nat.mod_mod, ← Nat.add_mod]
                  congr 1; omega
                rw [Nat.dvd_iff_mod_eq_zero, hwt_mod]
                set K := dlog ⟨(mulGates j).const.val, ZMod.val_lt _⟩ +
                  ∑ t : Fin (mulGates j).arity,
                    dlog ⟨(prevVal ((mulGates j).wires t)).val, ZMod.val_lt _⟩
                have hgen_K : ((gen : ZMod p) ^ K) = (mulGates j).eval prevVal := by
                  simp only [K, pow_add, ArithMulGate.eval_eq]
                  rw [← Finset.prod_pow_eq_pow_sum]
                  have hc_val0 : (mulGates j).const.val ≠ 0 := fun h0 => hc0 (by
                    rw [← ZMod.natCast_zmod_val (mulGates j).const, h0]; exact Nat.cast_zero)
                  rw [hdlog_pow ⟨(mulGates j).const.val, ZMod.val_lt _⟩ hc_val0,
                    ZMod.natCast_zmod_val]
                  congr 1
                  refine Finset.prod_congr rfl fun t _ => ?_
                  have hv0 : (prevVal ((mulGates j).wires t)).val ≠ 0 := fun h0 =>
                    hnz t (by
                      rw [← ZMod.natCast_zmod_val (prevVal ((mulGates j).wires t)), h0]
                      exact Nat.cast_zero)
                  rw [hdlog_pow _ hv0, ZMod.natCast_zmod_val]
                rw [← hgen_K, hdlog_iff K r hr]
                have hdl_lt : dlog r < p - 1 := hdlog_lt r
                constructor
                · intro h0
                  have h1 : (K % (p - 1) + (p - 1 - dlog r)) % (p - 1) = 0 := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h0
                  have hKlt : K % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
                  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h1
                  have hq1 : q = 1 := by
                    have hpos : 0 < K % (p - 1) + (p - 1 - dlog r) := by omega
                    have hlt2 : K % (p - 1) + (p - 1 - dlog r) < 2 * (p - 1) := by omega
                    rcases q with _ | _ | q'
                    · simp at hq; omega
                    · rfl
                    · have hge : 2 * (p - 1) ≤ (p - 1) * (q' + 1 + 1) := by
                        calc 2 * (p - 1) = (p - 1) * 2 := mul_comm _ _
                          _ ≤ (p - 1) * (q' + 1 + 1) := Nat.mul_le_mul_left (p - 1) (by omega)
                      omega
                  subst hq1
                  simp only [mul_one] at hq
                  omega
                · intro hK
                  calc (K + (p - 1 - dlog r)) % (p - 1)
                      = (K % (p - 1) + (p - 1 - dlog r) % (p - 1)) % (p - 1) := Nat.add_mod _ _ _
                    _ = (dlog r % (p - 1) + (p - 1 - dlog r) % (p - 1)) % (p - 1) := by
                        rw [hK, Nat.mod_eq_of_lt hdl_lt]
                    _ = (dlog r + (p - 1 - dlog r)) % (p - 1) := (Nat.add_mod _ _ _).symm
                    _ = (p - 1) % (p - 1) := by rw [Nat.add_sub_of_le (le_of_lt hdl_lt)]
                    _ = 0 := Nat.mod_self _
              constructor
              · rintro ⟨hnz, hd⟩
                exact (hwt_when_nz hnz).1 hd
              · intro heval
                have hnz : ∀ t : Fin (mulGates j).arity, prevVal ((mulGates j).wires t) ≠ 0 := by
                  intro t ht0
                  have hmul0 : (mulGates j).eval prevVal = 0 := by
                    simp only [ArithMulGate.eval_eq]
                    rw [Finset.prod_eq_zero (Finset.mem_univ t) ht0, mul_zero]
                  rw [hmul0] at heval
                  exact hr_ne0 heval.symm
                exact ⟨hnz, (hwt_when_nz hnz).2 heval⟩
          -- Append the `addGates` layer on top of `P1`!
          obtain ⟨g2, P2, notG2, addNz, wCount2, prevW2, cAdd2, coefAdd2, hg2, hnot2, hnotD2,
            haddD, haddEv, hprevD2, hlin2⟩ :=
            finishAddLayer P1 notG1 mulInd hnot1 hnotD1 hmulD hmulEv
          -- Bound `gModP` and `gModQ` in terms of `mCount * stepBound L.size`.
          set szNew := base.size + mCount + aCount
          have hgModP_le : gModP ≤ mCount * (p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2)) := by
            have hterm : ∀ (j : Fin mCount) (r : Fin p) (pair : { z : ℕ × ℕ // z ∈ qePairs }),
                Fintype.card (Σ _S : { S : Finset (Fin (yN j r)) //
                    S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard (pair.1.1 ^ pair.1.2) },
                  (Fin (pair.1.1 ^ pair.1.2) → Fin p)) ≤
                  p ^ (2 * p - 3) * (szNew + 1) ^ ((p - 1) / 2) := by
              intro j r pair
              simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Finset.sum_const,
                Finset.card_univ, smul_eq_mul, Fintype.card_coe, Finset.card_powersetCard]
              have hd_le : pair.1.1 ^ pair.1.2 ≤ (p - 1) / 2 := hqe_pow_le pair.1 pair.2
              have hy_le : yN j r ≤ (szNew + 1) * p ^ 2 :=
                (hyCard_le j r).trans (Nat.mul_le_mul_right _ (by omega))
              have hch : (yN j r).choose (pair.1.1 ^ pair.1.2) ≤
                  ((szNew + 1) * p ^ 2) ^ ((p - 1) / 2) := by
                have hch_pow : (yN j r).choose (pair.1.1 ^ pair.1.2) ≤
                    (yN j r) ^ (pair.1.1 ^ pair.1.2) :=
                  (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans (by
                    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                    exact Nat.descFactorial_le_pow _ _)
                calc (yN j r).choose (pair.1.1 ^ pair.1.2)
                    ≤ (yN j r) ^ (pair.1.1 ^ pair.1.2) := hch_pow
                  _ ≤ ((szNew + 1) * p ^ 2) ^ (pair.1.1 ^ pair.1.2) :=
                      Nat.pow_le_pow_left hy_le _
                  _ ≤ ((szNew + 1) * p ^ 2) ^ ((p - 1) / 2) :=
                      Nat.pow_le_pow_right (by positivity) hd_le
              have hp_pow : p ^ (pair.1.1 ^ pair.1.2) ≤ p ^ ((p - 1) / 2) :=
                Nat.pow_le_pow_right hp.pos hd_le
              have hprod_le :
                  ((szNew + 1) * p ^ 2) ^ ((p - 1) / 2) * p ^ ((p - 1) / 2) ≤
                    p ^ (2 * p - 3) * (szNew + 1) ^ ((p - 1) / 2) := by
                rw [mul_pow, ← pow_mul, mul_comm ((szNew + 1) ^ _), mul_assoc,
                  mul_comm ((szNew + 1) ^ _), ← mul_assoc, ← pow_add]
                refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos ?_)
                omega
              exact (Nat.mul_le_mul hch hp_pow).trans hprod_le
            have hcard_eq : gModP = ∑ j : Fin mCount, ∑ r : Fin p,
                ∑ pair : { z : ℕ × ℕ // z ∈ qePairs },
                  Fintype.card (Σ _S : { S : Finset (Fin (yN j r)) //
                      S ∈ (Finset.univ : Finset (Fin (yN j r))).powersetCard
                        (pair.1.1 ^ pair.1.2) },
                    (Fin (pair.1.1 ^ pair.1.2) → Fin p)) := by
              simp only [gModP, modPKey, Fintype.card_sigma]
            rw [hcard_eq]
            calc (∑ j : Fin mCount, ∑ r : Fin p, ∑ pair : { z : ℕ × ℕ // z ∈ qePairs }, _)
                ≤ ∑ _j : Fin mCount, ∑ _r : Fin p, ∑ _pair : { z : ℕ × ℕ // z ∈ qePairs },
                    p ^ (2 * p - 3) * (szNew + 1) ^ ((p - 1) / 2) :=
                  Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
                    Finset.sum_le_sum fun pair _ => hterm j r pair
              _ = mCount * (p * #qePairs * (p ^ (2 * p - 3) * (szNew + 1) ^ ((p - 1) / 2))) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    Fintype.card_coe, smul_eq_mul, mul_assoc]
              _ ≤ mCount * (p * (p * p) * (p ^ (2 * p - 3) * (szNew + 1) ^ ((p - 1) / 2))) := by
                  gcongr
              _ = mCount * (p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2)) := by
                  congr 1
                  have he : 1 + 1 + 1 + (2 * p - 3) = 2 * p := by omega
                  calc p * (p * p) * (p ^ (2 * p - 3) * (szNew + 1) ^ ((p - 1) / 2))
                      = p ^ (1 + 1 + 1 + (2 * p - 3)) * (szNew + 1) ^ ((p - 1) / 2) := by ring
                    _ = p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2) := by rw [he]
          have hgModQ_le : gModQ ≤ mCount * (p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2)) := by
            have hq_eq : gModQ = mCount * (p * #qePairs) := by
              simp only [gModQ, modQKey, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
            rw [hq_eq]
            refine Nat.mul_le_mul_left mCount ?_
            calc p * #qePairs ≤ p * (p * p) := Nat.mul_le_mul_left p hqe_card_le
              _ = p ^ 3 := by ring
              _ ≤ p ^ (2 * p) := Nat.pow_le_pow_right hp.pos (by omega)
              _ ≤ p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2) :=
                  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          refine ⟨g2, P2, notG2, addNz, wCount2, prevW2, cAdd2, coefAdd2, ?_,
            by simp only [AltArithLayer.size_step]; omega, hnot2, hnotD2,
            fun a => (haddD a).trans (by dsimp only [Dbase]; omega), haddEv,
            fun u => (hprevD2 u).trans (by dsimp only [Dbase]; omega), hlin2⟩
          -- Final size arithmetic for the inductive step!
          simp only [hg2, AltArithLayer.size_step]
          have hsb_mono : stepBound base.size ≤ stepBound szNew := by
            dsimp only [stepBound]
            gcongr; omega
          have hstep_ge : p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2) ≤ stepBound szNew / 6 := by
            dsimp only [stepBound]
            rw [mul_assoc, Nat.mul_div_right _ (by omega : 0 < 6)]
          have hmp_le : mCount * p ≤ mCount * (p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2)) := by
            refine Nat.mul_le_mul_left mCount ?_
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (2 * p) := Nat.pow_le_pow_right hp.pos (by omega)
              _ ≤ p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2) :=
                  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          have hadd_total : gModP + gModQ + gModQ + mCount * p ≤ mCount * stepBound szNew := by
            calc gModP + gModQ + gModQ + mCount * p
                ≤ 4 * (mCount * (p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2))) := by omega
              _ ≤ 6 * (mCount * (p ^ (2 * p) * (szNew + 1) ^ ((p - 1) / 2))) := by omega
              _ = mCount * stepBound szNew := by dsimp only [stepBound]; ring
          have hg0' : g0 ≤ (base.size + (k0 + 1)) * stepBound szNew + 2 * p * base.size + 1 :=
            hg0.trans (by gcongr)
          have hsz_eq : base.size + mCount + aCount = szNew := rfl
          have hstep_pos : 0 ≤ stepBound szNew := Nat.zero_le _
          have ha_le : aCount ≤ 2 * p * aCount := Nat.le_mul_of_pos_left aCount (by omega)
          calc g0 + gModP + gModQ + gModQ + mCount * p + aCount
              = g0 + (gModP + gModQ + gModQ + mCount * p) + aCount := by ring
            _ ≤ ((base.size + (k0 + 1)) * stepBound szNew + 2 * p * base.size + 1) +
                mCount * stepBound szNew + 2 * p * aCount := by omega
            _ ≤ (szNew + (k0 + 1 + 1)) * stepBound szNew + 2 * p * szNew + 1 := by
                have h1 : (base.size + (k0 + 1)) * stepBound szNew + mCount * stepBound szNew ≤
                    (szNew + (k0 + 1 + 1)) * stepBound szNew := by
                  rw [← Nat.add_mul]
                  exact Nat.mul_le_mul_right _ (by omega)
                have h2 : 2 * p * base.size + 2 * p * aCount ≤ 2 * p * szNew := by
                  rw [← Nat.mul_add]
                  exact Nat.mul_le_mul_left _ (by omega)
                omega
    obtain ⟨g, P, _, addNz, _, _, _, _, hg, _, _, _, hdep, hev, _, _⟩ := buildLayer C.layers hh
    refine ⟨{ size := g, program := P, outputs := fun _ => addNz C.output }, ?_,
      by rw [Circuit.depthWith_le_iff]; intro _; exact hdep C.output,
      fun x => by funext _; exact hev x C.output⟩
    -- Final bound: `g ≤ 20 * p ^ (3 * p) * ((C.size + h + 1) * p) ^ (p - 1)`.
    simp only [AltArithCircuit.size_eq]
    set S := C.layers.size + h + 1
    have hS_pos : 1 ≤ S := by omega
    have hexp_le : (p - 1) / 2 + 1 ≤ p - 1 := by omega
    have hS_pow : S * S ^ ((p - 1) / 2) ≤ S ^ (p - 1) := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right hS_pos hexp_le
    have h1 : (C.layers.size + h) * stepBound C.layers.size ≤
        6 * p ^ (2 * p) * S ^ (p - 1) := by
      dsimp only [stepBound]
      have hA : (C.layers.size + h) * (6 * p ^ (2 * p) * (C.layers.size + 1) ^ ((p - 1) / 2)) ≤
          6 * p ^ (2 * p) * (S * S ^ ((p - 1) / 2)) := by
        calc (C.layers.size + h) * (6 * p ^ (2 * p) * (C.layers.size + 1) ^ ((p - 1) / 2))
            = 6 * p ^ (2 * p) * ((C.layers.size + h) * (C.layers.size + 1) ^ ((p - 1) / 2)) := by
              ring
          _ ≤ 6 * p ^ (2 * p) * (S * S ^ ((p - 1) / 2)) := by gcongr <;> omega
      exact hA.trans (Nat.mul_le_mul_left _ hS_pow)
    have h2 : 2 * p * C.layers.size + 1 ≤ 3 * p ^ (2 * p) * S ^ (p - 1) := by
      have hp_le : p ≤ p ^ (2 * p) := Nat.le_self_pow (by omega) p
      have hS_le : C.layers.size + 1 ≤ S ^ (p - 1) :=
        (show C.layers.size + 1 ≤ S by omega).trans (Nat.le_self_pow (by omega) S)
      have h2a : 2 * p * C.layers.size + 1 ≤ 3 * p * (C.layers.size + 1) := by
        have : 2 * p * C.layers.size ≤ 3 * p * C.layers.size :=
          Nat.mul_le_mul_right _ (by omega)
        calc 2 * p * C.layers.size + 1 ≤ 3 * p * C.layers.size + 3 * p := by omega
          _ = 3 * p * (C.layers.size + 1) := by ring
      calc 2 * p * C.layers.size + 1
          ≤ 3 * p * (C.layers.size + 1) := h2a
        _ ≤ 3 * p ^ (2 * p) * S ^ (p - 1) := by gcongr
    have hSp : S ^ (p - 1) ≤ (S * p) ^ (p - 1) :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right S hp.pos) (p - 1)
    have hp_mono : p ^ (2 * p) ≤ p ^ (3 * p) := Nat.pow_le_pow_right hp.pos (by omega)
    calc g ≤ (C.layers.size + h) * stepBound C.layers.size + (2 * p * C.layers.size + 1) := by omega
      _ ≤ 6 * p ^ (2 * p) * S ^ (p - 1) + 3 * p ^ (2 * p) * S ^ (p - 1) := Nat.add_le_add h1 h2
      _ = 9 * p ^ (2 * p) * S ^ (p - 1) := by ring
      _ ≤ 20 * p ^ (3 * p) * (S * p) ^ (p - 1) := by gcongr; norm_num

/-- **Lemma 21**: Let `p` be prime and `m = natRad (p - 1)` be the product of the distinct prime
factors of `p - 1`. Every depth-`2 * h` alternating arithmetic circuit `C` over `ZMod p` of size
`s` on `n ≥ 1` inputs with `C(x) ∈ {0, 1}` on Boolean inputs is equivalent to an `AC⁰[p * m]`
circuit of `extGateCost`-depth `≤ 3 * h` and size `O_p(((s + h + 1) * p) ^ (p - 1))`. -/
theorem lemma21_arithmetic_to_ac0mod_rad {p : ℕ} (hp : p.Prime) :
    ∃ K : ℕ, 0 < K ∧
      ∀ {n h : ℕ} (_hn : 1 ≤ n) (_hh : 1 ≤ h) (C : AltArithCircuit p n h),
        (∀ x : BitString n, C.evalBool x = 0 ∨ C.evalBool x = 1) →
        ∃ (C' : Circuit Unbounded.extSignature n 1),
          C'.size ≤ K * ((C.size + h + 1) * p) ^ (p - 1) ∧
          C'.depthWith extGateCost ≤ 3 * h ∧
          C'.Computes (Unbounded.extInterpretation (modGate (p * natRad (p - 1))))
            (fun x _ => decide (C.evalBool x = 1)) := by
  obtain ⟨K, hK, hmain⟩ := lemma21_arithmetic_to_ac0mod_rad_scaled hp
  refine ⟨K, hK, fun {n h} hn hh C hbool => ?_⟩
  obtain ⟨C', hsz, hdep, hcomp⟩ :=
    hmain hn hh (Nat.mul_pos hp.pos (natRad_pos (p - 1))) dvd_rfl C
  refine ⟨C', hsz, hdep.trans (by omega), fun x => ?_⟩
  funext i
  have hi := congrFun (hcomp x) i
  rw [hi]
  have : Fact p.Prime := ⟨hp⟩
  rcases hbool x with h | h <;> simp [h]

end Papers.lipics_itcs_2022_38
