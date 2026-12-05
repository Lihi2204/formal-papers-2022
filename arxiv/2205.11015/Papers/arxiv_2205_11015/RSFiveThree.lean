module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J.
   Mohan, Serdar Boztas, Tran Thi Luong, Son Hoang Dau, "Practical Considerations in Repairing
   Reed-Solomon Codes", arXiv:2205.11015 (v1), https://arxiv.org/abs/2205.11015. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11015.EvaluationPoints

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Concrete `RS(5, 3)` Evaluation-Point Bandwidth Separation over $\mathbb{F}_{16}$

This module formalizes the concrete $\mathrm{RS}(5, 3)$ evaluation-point examples and lifting
construction from Section 4.3 of `arXiv:2205.11015v1`, showing how
the choice of evaluation points in $\mathbb{F}_{16}$ determines the optimal node-wise repair
bandwidth profile and lifting to $\mathbb{F}_{256}$:

* `alphaBadF16 = [0, 1, z16^14, z16^8, z16^12]` (translated $5$th roots of unity) has optimal
  bandwidth profile `(10, 10, 10, 10, 10)` (`isOptimalBandwidthProfile_alphaBadF16`, proving that
  every $\mathbb{F}_2$-linear trace repair scheme at every coordinate requires at least `10` bits
  and `10` bits is achievable at every coordinate via the 5-element affine stabilizer).
* `alphaGoodF16 = [0, 1, z16, z16^4, z16^3]` achieves the feasible bandwidth profile
  `[9, 8, 9, 9, 9]` with maximum bandwidth `9 < 10` (`isFeasibleBandwidthProfile_alphaGoodF16`,
  `rs_five_three_profile_separation`).
* Lifting `polyGoodF16` along the $\mathbb{F}_{16}$-basis `[1, z256]` of $\mathbb{F}_{256}$
  yields an $\mathbb{F}_2$-linear trace repair scheme `polyGoodF256` for $\mathrm{RS}(5, 3)$ over
  `alphaGoodF256` with repair bandwidth `18` bits versus `24` bits for naive repair
  (`polyRepairBandwidth_polyGoodF256`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `alphaBadF16`, `alphaBadF16_def`, `injective_alphaBadF16`,
  `ten_le_polyRepairBandwidth_alphaBadF16`, `isOptimalBandwidthProfile_alphaBadF16`: translated
  $5$th-roots-of-unity evaluation points over $\mathbb{F}_{16}$, universal `10`-bit lower bound,
  and full optimal bandwidth profile `(10, 10, 10, 10, 10)`.
* `alphaGoodF16`, `alphaGoodF16_def`, `injective_alphaGoodF16`, `polyGoodF16`, `polyGoodF16_def`,
  `isPolyTraceRepairScheme_polyGoodF16`, `polyRepairBandwidth_polyGoodF16`,
  `isFeasibleBandwidthProfile_alphaGoodF16`: good evaluation points over $\mathbb{F}_{16}$,
  explicit `9`-bit scheme at coordinate `0`, and full feasible profile `[9, 8, 9, 9, 9]`.
* `rs_five_three_evalPoints_bandwidth_separation`, `rs_five_three_profile_separation`:
  coordinate-wise and full-profile bandwidth separations between `alphaGoodF16` and `alphaBadF16`.
* `finrank_f16_f256`, `linearIndependent_one_z256`, `basisF16F256`, `alphaGoodF256`,
  `polyGoodF256`, `polyRepairBandwidth_polyGoodF256`: relative degree $[\mathbb{F}_{256} :
  \mathbb{F}_{16}] = 2$, basis `[1, z256]`, and lifted `18`-bit vs `24`-bit repair scheme over
  $\mathbb{F}_{256}$.

## Source correspondence

* `V2-ISIT-RS-PracticalConsiderations.tex` (`arXiv:2205.11015v1`,
  Section 4.3 ):
  * Shifted $5$th roots of unity $[0, 1, \mathbf{z}_{16}^{14}, \mathbf{z}_{16}^8,
    \mathbf{z}_{16}^{12}]$ and optimal bandwidth profile $(10, 10, 10, 10, 10)$: `alphaBadF16`,
    `ten_le_polyRepairBandwidth_alphaBadF16`, `isOptimalBandwidthProfile_alphaBadF16`.
  * Evaluation points $[0, 1, \mathbf{z}_{16}, \mathbf{z}_{16}^4, \mathbf{z}_{16}^3]$, linear
    check polynomials at coordinate `0`, and feasible bandwidth profile $(9, 8, 9, 9, 9)$:
    `alphaGoodF16`, `polyGoodF16`, `isPolyTraceRepairScheme_polyGoodF16`,
    `polyRepairBandwidth_polyGoodF16`, `isFeasibleBandwidthProfile_alphaGoodF16`,
    `rs_five_three_evalPoints_bandwidth_separation`, `rs_five_three_profile_separation`.
  * Lifting from $\mathbb{F}_{16}$ to $\mathbb{F}_{256}$ via basis $\{1, \mathbf{z}\}$ (`18` bits
    vs `24` bits): `finrank_f16_f256`, `linearIndependent_one_z256`, `basisF16F256`,
    `alphaGoodF256`, `polyGoodF256`, `polyRepairBandwidth_polyGoodF256`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11015

open Polynomial

/-! ### 1. Nibble Arithmetic and Linear Check Polynomial Helpers over $\mathbb{F}_{16}$ -/

section RSFiveThreeSeparation

private def xorNibble (a b : Fin 16) : Fin 16 :=
  ⟨(a.1 ^^^ b.1) % 16, Nat.mod_lt _ (by decide)⟩

private lemma nibbleToF16_xorNibble (a b : Fin 16) :
    nibbleToF16 (xorNibble a b) = nibbleToF16 a + nibbleToF16 b :=
  nibbleToF16_xor a b

private def mulNibble (a b : Fin 16) : Fin 16 :=
  xorNibble
    (xorNibble (if a.1.testBit 0 then b else 0) (if a.1.testBit 1 then mulByZ16 b else 0))
    (xorNibble (if a.1.testBit 2 then mulByZ16^[2] b else 0)
      (if a.1.testBit 3 then mulByZ16^[3] b else 0))

private lemma nibbleToF16_mulByZ16_iter (k : ℕ) (b : Fin 16) :
    nibbleToF16 (mulByZ16^[k] b) = z16 ^ k * nibbleToF16 b := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', nibbleToF16_mulByZ16, ih, pow_succ', mul_assoc]

private lemma nibbleToF16_mulNibble (a b : Fin 16) :
    nibbleToF16 (mulNibble a b) = nibbleToF16 a * nibbleToF16 b := by
  rw [mulNibble, nibbleToF16_xorNibble, nibbleToF16_xorNibble, nibbleToF16_xorNibble]
  have hterm : ∀ t : ℕ,
      nibbleToF16 (if a.1.testBit t then mulByZ16^[t] b else 0) =
        (if a.1.testBit t then z16 ^ t else 0) * nibbleToF16 b := by
    intro t
    split_ifs
    · exact nibbleToF16_mulByZ16_iter t b
    · rw [nibbleToF16_zero, zero_mul]
  change nibbleToF16 (if a.1.testBit 0 then mulByZ16^[0] b else 0) +
      nibbleToF16 (if a.1.testBit 1 then mulByZ16^[1] b else 0) +
      (nibbleToF16 (if a.1.testBit 2 then mulByZ16^[2] b else 0) +
        nibbleToF16 (if a.1.testBit 3 then mulByZ16^[3] b else 0)) = _
  rw [hterm 0, hterm 1, hterm 2, hterm 3, nibbleToF16_apply, nibbleToF16Fun_def,
    Fin.sum_univ_four]
  conv_rhs => rw [nibbleToF16_apply, nibbleToF16Fun_def, Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  ring

private def subsetXor (v : Fin 4 → Fin 16) (m : Fin 16) : Fin 16 :=
  xorNibble
    (xorNibble (if m.1.testBit 0 then v 0 else 0) (if m.1.testBit 1 then v 1 else 0))
    (xorNibble (if m.1.testBit 2 then v 2 else 0) (if m.1.testBit 3 then v 3 else 0))

private lemma nibbleToF16_subsetXor (v : Fin 4 → Fin 16) (m : Fin 16) :
    nibbleToF16 (subsetXor v m) =
      ∑ t : Fin 4, (if m.1.testBit t.1 then (1 : ZMod 2) else 0) • nibbleToF16 (v t) := by
  rw [subsetXor, nibbleToF16_xorNibble, nibbleToF16_xorNibble, nibbleToF16_xorNibble,
    Fin.sum_univ_four]
  have hterm : ∀ t : Fin 4,
      nibbleToF16 (if m.1.testBit t.1 then v t else 0) =
        (if m.1.testBit t.1 then (1 : ZMod 2) else 0) • nibbleToF16 (v t) := by
    intro t
    split_ifs
    · rw [one_smul]
    · rw [zero_smul, nibbleToF16_zero]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h0 := hterm 0
  have h1 := hterm 1
  have h2 := hterm 2
  have h3' := hterm 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3] at h0 h1 h2 h3'
  rw [h0, h1, h2, h3']
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  abel

private def maskToVec (m : Fin 16) : Fin 4 → ZMod 2 :=
  fun t ↦ if m.1.testBit t.1 then 1 else 0

private def vecToMask (c : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨∑ t : Fin 4, (c t).val * 2 ^ t.1, by
    rw [Fin.sum_univ_four]
    have h0 := (c 0).val_lt
    have h1 := (c 1).val_lt
    have h2 := (c 2).val_lt
    have h3 := (c 3).val_lt
    norm_num
    omega⟩

private lemma maskToVec_vecToMask (c : Fin 4 → ZMod 2) : maskToVec (vecToMask c) = c := by
  have h : ∀ (c0 c1 c2 c3 : ZMod 2) (t : Fin 4),
      maskToVec (vecToMask ![c0, c1, c2, c3]) t = (![c0, c1, c2, c3] : Fin 4 → ZMod 2) t := by
    decide
  have hc : c = ![c 0, c 1, c 2, c 3] := by
    ext i
    fin_cases i <;> rfl
  ext t
  rw [hc]
  exact h (c 0) (c 1) (c 2) (c 3) t

private lemma vecToMask_maskToVec (m : Fin 16) : vecToMask (maskToVec m) = m := by
  fin_cases m <;> decide

private def zeroCount (v : Fin 4 → Fin 16) : ℕ :=
  (List.finRange 16).countP (fun m ↦ decide (subsetXor v m = 0))

private def rankFromZeroCount (z : ℕ) : ℕ :=
  if z ≤ 1 then 4 else if z ≤ 2 then 3 else if z ≤ 4 then 2 else if z ≤ 8 then 1 else 0

private lemma two_pow_finrank_mul_zeroCount (v : Fin 4 → Fin 16) :
    2 ^ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ nibbleToF16 (v t))) *
      zeroCount v = 16 := by
  let S : Submodule (ZMod 2) F16 :=
    Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ nibbleToF16 (v t))
  let Φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] S :=
    { toFun := fun c ↦ ⟨∑ t : Fin 4, c t • nibbleToF16 (v t),
        Submodule.sum_mem S fun t _ ↦ Submodule.smul_mem S (c t) (Submodule.subset_span ⟨t, rfl⟩)⟩
      map_add' := fun c₁ c₂ ↦ Subtype.ext (by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Submodule.coe_add])
      map_smul' := fun r c ↦ Subtype.ext (by
        simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply,
          SetLike.val_smul]) }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, rfl⟩
  have hcard_prod :
      Nat.card (Fin 4 → ZMod 2) = Nat.card S * Nat.card (LinearMap.ker Φ) := by
    have hlag :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (LinearMap.ker Φ).toAddSubgroup
    have hquot :
        Nat.card ((Fin 4 → ZMod 2) ⧸ (LinearMap.ker Φ).toAddSubgroup) = Nat.card S :=
      Nat.card_congr
        (QuotientAddGroup.quotientKerEquivOfSurjective Φ.toAddMonoidHom hΦ_surj).toEquiv
    change Nat.card (Fin 4 → ZMod 2) =
      Nat.card ((Fin 4 → ZMod 2) ⧸ (LinearMap.ker Φ).toAddSubgroup) *
        Nat.card (LinearMap.ker Φ).toAddSubgroup at hlag
    rw [hlag, hquot]
    rfl
  have hker_equiv : LinearMap.ker Φ ≃ { m : Fin 16 // subsetXor v m = 0 } :=
    { toFun := fun c ↦ ⟨vecToMask c.1, by
        apply nibbleToF16.injective
        rw [nibbleToF16_zero, nibbleToF16_subsetXor]
        have hc0 : ∑ t : Fin 4, c.1 t • nibbleToF16 (v t) = 0 := congrArg Subtype.val c.2
        have hm : ∀ t : Fin 4,
            (if (vecToMask c.1).1.testBit t.1 then (1 : ZMod 2) else 0) = c.1 t :=
          fun t ↦ congrFun (maskToVec_vecToMask c.1) t
        simp_rw [hm]
        exact hc0⟩
      invFun := fun m ↦ ⟨maskToVec m.1, Subtype.ext (by
        change ∑ t : Fin 4, maskToVec m.1 t • nibbleToF16 (v t) = 0
        dsimp only [maskToVec]
        rw [← nibbleToF16_subsetXor, m.2, nibbleToF16_zero])⟩
      left_inv := fun c ↦ Subtype.ext (maskToVec_vecToMask c.1)
      right_inv := fun m ↦ Subtype.ext (vecToMask_maskToVec m.1) }
  have hcard_ker : Nat.card (LinearMap.ker Φ) = zeroCount v := by
    rw [Nat.card_congr hker_equiv, Nat.card_eq_fintype_card, Fintype.card_subtype, zeroCount,
      List.countP_eq_length_filter]
    have hset : (Finset.univ.filter fun m : Fin 16 ↦ subsetXor v m = 0) =
        ((List.finRange 16).filter fun m : Fin 16 ↦ decide (subsetXor v m = 0)).toFinset := by
      ext m
      simp
    rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _)]
  have hcard_dom : Nat.card (Fin 4 → ZMod 2) = 16 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hcard_S : Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [hcard_dom, hcard_S, hcard_ker] at hcard_prod
  exact hcard_prod.symm

private lemma finrank_span_nibble_eq (v : Fin 4 → Fin 16) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ nibbleToF16 (v t))) =
      rankFromZeroCount (zeroCount v) := by
  let S := Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ nibbleToF16 (v t))
  have hprod := two_pow_finrank_mul_zeroCount v
  have hle : Module.finrank (ZMod 2) S ≤ 4 := by
    simpa only [finrank_f16] using Submodule.finrank_le S
  change 2 ^ Module.finrank (ZMod 2) S * zeroCount v = 16 at hprod
  interval_cases hr : Module.finrank (ZMod 2) S <;>
    simp only [rankFromZeroCount] at hprod ⊢ <;>
    split_ifs at hprod ⊢ <;>
    omega

private local instance instCharPF16Eval : CharP F16 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F16).injective 2

private def z16PowNibble : Fin 4 → Fin 16 := ![1, 2, 4, 8]

private lemma nibbleToF16_z16PowNibble (t : Fin 4) :
    nibbleToF16 (z16PowNibble t) = z16 ^ t.1 := by
  fin_cases t <;>
    · rw [nibbleToF16_apply, nibbleToF16Fun_def, Fin.sum_univ_four]
      simp only [z16PowNibble, Nat.testBit_eq_decide_div_mod_eq]
      norm_num

private def evalVec (d : Fin 4 → Fin 16) (αj : Fin 16) : Fin 4 → Fin 16 :=
  fun t ↦ xorNibble (z16PowNibble t) (mulNibble (d t) αj)

private def zeroCountInv (d : Fin 4 → Fin 16) (invαj : Fin 16) : ℕ :=
  (List.finRange 16).countP (fun m ↦ decide (subsetXor d m = mulNibble m invαj))

private lemma subsetXor_evalVec_eq_zero_iff (d : Fin 4 → Fin 16) (αj invαj m : Fin 16)
    (hinv : mulNibble αj invαj = 1) :
    subsetXor (evalVec d αj) m = 0 ↔ subsetXor d m = mulNibble m invαj := by
  have hz : subsetXor z16PowNibble m = m := by
    fin_cases m <;> decide
  constructor
  · intro h
    have hf := congrArg nibbleToF16 h
    rw [nibbleToF16_zero, nibbleToF16_subsetXor] at hf
    have hsub : nibbleToF16 (subsetXor z16PowNibble m) +
        nibbleToF16 (subsetXor d m) * nibbleToF16 αj = 0 := by
      rw [nibbleToF16_subsetXor, nibbleToF16_subsetXor, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hf
      dsimp only [evalVec]
      by_cases hm : m.1.testBit t.1
      · simp only [hm, ↓reduceIte, one_smul, nibbleToF16_xorNibble, nibbleToF16_mulNibble]
      · simp [hm]
    rw [hz] at hsub
    have hmul_eq : nibbleToF16 (subsetXor d m) * nibbleToF16 αj = nibbleToF16 m :=
      (CharTwo.add_eq_zero.mp hsub).symm
    apply nibbleToF16.injective
    rw [nibbleToF16_mulNibble, ← hmul_eq, mul_assoc, ← nibbleToF16_mulNibble, hinv,
      nibbleToF16_one, mul_one]
  · intro h
    apply nibbleToF16.injective
    rw [nibbleToF16_zero, nibbleToF16_subsetXor]
    have hm_eq : nibbleToF16 (subsetXor d m) * nibbleToF16 αj = nibbleToF16 m := by
      rw [h, nibbleToF16_mulNibble, mul_assoc, mul_comm (nibbleToF16 invαj),
        ← nibbleToF16_mulNibble, hinv, nibbleToF16_one, mul_one]
    have hsum : nibbleToF16 (subsetXor z16PowNibble m) +
        nibbleToF16 (subsetXor d m) * nibbleToF16 αj = 0 := by
      rw [hz, hm_eq]
      exact CharTwo.add_self_eq_zero _
    rw [nibbleToF16_subsetXor, nibbleToF16_subsetXor, Finset.sum_mul,
      ← Finset.sum_add_distrib] at hsum
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hsum
    dsimp only [evalVec]
    by_cases hm : m.1.testBit t.1
    · simp only [hm, ↓reduceIte, one_smul, nibbleToF16_xorNibble, nibbleToF16_mulNibble]
    · simp [hm]

private lemma subsetXor_zero (d : Fin 4 → Fin 16) : subsetXor d 0 = 0 := by
  simp [subsetXor, xorNibble]

private lemma subsetXor_xorNibble (d : Fin 4 → Fin 16) (a b : Fin 16) :
    subsetXor d (xorNibble a b) = xorNibble (subsetXor d a) (subsetXor d b) := by
  apply nibbleToF16.injective
  rw [nibbleToF16_xorNibble, nibbleToF16_subsetXor, nibbleToF16_subsetXor, nibbleToF16_subsetXor,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hval : (xorNibble a b).1 = (a.1 ^^^ b.1) % 2 ^ 4 := rfl
  have hbit : (xorNibble a b).1.testBit t.1 = (a.1.testBit t.1 != b.1.testBit t.1) := by
    rw [hval, Nat.testBit_mod_two_pow, Nat.testBit_xor]
    simp [t.2]
  rw [hbit]
  cases a.1.testBit t.1 <;> cases b.1.testBit t.1 <;>
    simp only [Bool.false_bne, Bool.true_bne, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, zero_smul, one_smul, add_zero, zero_add]
  exact (CharTwo.add_self_eq_zero _).symm

private lemma mulNibble_zero_left (b : Fin 16) : mulNibble 0 b = 0 := by
  fin_cases b <;> decide

private lemma mulNibble_zero_right (a : Fin 16) : mulNibble a 0 = 0 := by
  fin_cases a <;> decide

private lemma mulNibble_xorNibble_left (a b c : Fin 16) :
    mulNibble (xorNibble a b) c = xorNibble (mulNibble a c) (mulNibble b c) := by
  apply nibbleToF16.injective
  rw [nibbleToF16_mulNibble, nibbleToF16_xorNibble, nibbleToF16_xorNibble,
    nibbleToF16_mulNibble, nibbleToF16_mulNibble, add_mul]

private lemma xorNibble_eq_zero_iff (a b : Fin 16) : xorNibble a b = 0 ↔ a = b := by
  revert a b
  decide

private lemma xorNibble_comm (a b : Fin 16) : xorNibble a b = xorNibble b a := by
  revert a b
  decide

private lemma xorNibble_self (a : Fin 16) : xorNibble a a = 0 := by
  fin_cases a <;> decide

private lemma xorNibble_zero (a : Fin 16) : xorNibble a 0 = a := by
  fin_cases a <;> decide

private noncomputable def linearSchemeFromNibble (x0 : Fin 16) (d : Fin 4 → Fin 16) :
    Fin 4 → F16[X] :=
  fun t ↦ C (nibbleToF16 (z16PowNibble t)) + C (nibbleToF16 (d t)) * (X - C (nibbleToF16 x0))

private lemma eval_linearSchemeFromNibble (x0 y : Fin 16) (d : Fin 4 → Fin 16) (t : Fin 4) :
    (linearSchemeFromNibble x0 d t).eval (nibbleToF16 y) =
      nibbleToF16 (evalVec d (xorNibble y x0) t) := by
  dsimp only [linearSchemeFromNibble, evalVec]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  rw [nibbleToF16_xorNibble, nibbleToF16_mulNibble, nibbleToF16_xorNibble]
  have hsub : nibbleToF16 y - nibbleToF16 x0 = nibbleToF16 y + nibbleToF16 x0 := by
    rw [sub_eq_add_neg, CharTwo.neg_eq]
  rw [hsub]

private lemma isPolyTraceRepairScheme_linearSchemeFromNibble
    (α : Fin 5 → F16) (αNib : Fin 5 → Fin 16) (hα : ∀ j, α j = nibbleToF16 (αNib j))
    (jStar : Fin 5) (d : Fin 4 → Fin 16) :
    InformationTheory.IsPolyTraceRepairScheme (ZMod 2) α 3 jStar
      (linearSchemeFromNibble (αNib jStar) d) := by
  have hev0 :
      (fun t : Fin 4 ↦ (linearSchemeFromNibble (αNib jStar) d t).eval (α jStar)) =
        (fun t : Fin 4 ↦ nibbleToF16 (z16PowNibble t)) := by
    ext t
    rw [hα jStar, eval_linearSchemeFromNibble, xorNibble_self]
    dsimp only [evalVec]
    rw [mulNibble_zero_right, xorNibble_zero]
  have hrank0 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun t : Fin 4 ↦ (linearSchemeFromNibble (αNib jStar) d t).eval (α jStar))) =
      4 := by
    rw [hev0, finrank_span_nibble_eq]
    decide
  have hli : LinearIndependent (ZMod 2)
      (fun t : Fin 4 ↦ (linearSchemeFromNibble (αNib jStar) d t).eval (α jStar)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, hrank0]
  refine ⟨fun t ↦ Polynomial.mem_degreeLT.mpr ?_, hli, ?_⟩
  · rw [Fintype.card_fin]
    dsimp only [linearSchemeFromNibble]
    change (C (nibbleToF16 (z16PowNibble t)) +
      C (nibbleToF16 (d t)) * (X - C (nibbleToF16 (αNib jStar)))).degree < (2 : WithBot ℕ)
    compute_degree!
  · exact Submodule.eq_top_of_finrank_eq (hrank0.trans finrank_f16.symm)

private lemma polyRepairBandwidth_linearSchemeFromNibble
    (α : Fin 5 → F16) (αNib : Fin 5 → Fin 16) (hα : ∀ j, α j = nibbleToF16 (αNib j))
    (jStar : Fin 5) (d : Fin 4 → Fin 16) :
    InformationTheory.polyRepairBandwidth (ZMod 2) α jStar
        (linearSchemeFromNibble (αNib jStar) d) =
      ∑ j ∈ Finset.univ.erase jStar,
        rankFromZeroCount (zeroCount (evalVec d (xorNibble (αNib j) (αNib jStar)))) := by
  rw [InformationTheory.polyRepairBandwidth_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun t : Fin 4 ↦ (linearSchemeFromNibble (αNib jStar) d t).eval (α j)) =
      (fun t : Fin 4 ↦ nibbleToF16 (evalVec d (xorNibble (αNib j) (αNib jStar)) t)) := by
    ext t
    rw [hα j, eval_linearSchemeFromNibble]
  rw [hfun, finrank_span_nibble_eq]

private lemma exists_scheme_of_linearSchemeFromNibble
    (α : Fin 5 → F16) (αNib : Fin 5 → Fin 16) (hα : ∀ j, α j = nibbleToF16 (αNib j))
    (jStar : Fin 5) (d : Fin 4 → Fin 16) :
    ∃ g : Fin (Module.finrank (ZMod 2) F16) → F16[X],
      InformationTheory.IsPolyTraceRepairScheme (ZMod 2) α 3 jStar g ∧
        InformationTheory.polyRepairBandwidth (ZMod 2) α jStar g =
          ∑ j ∈ Finset.univ.erase jStar,
            rankFromZeroCount (zeroCount (evalVec d (xorNibble (αNib j) (αNib jStar)))) := by
  let e4 : Fin (Module.finrank (ZMod 2) F16) ≃ Fin 4 := finCongr finrank_f16
  let g4 := linearSchemeFromNibble (αNib jStar) d
  let g : Fin (Module.finrank (ZMod 2) F16) → F16[X] := g4 ∘ e4
  have hg4 := isPolyTraceRepairScheme_linearSchemeFromNibble α αNib hα jStar d
  have hrange : ∀ j : Fin 5,
      (Set.range fun i ↦ (g i).eval (α j)) = (Set.range fun i ↦ (g4 i).eval (α j)) :=
    fun j ↦ e4.surjective.range_comp (fun i ↦ (g4 i).eval (α j))
  refine ⟨g, ⟨fun i ↦ hg4.1 (e4 i), (linearIndependent_equiv e4).mpr hg4.2.1, ?_⟩, ?_⟩
  · rw [hrange jStar]; exact hg4.2.2
  · rw [InformationTheory.polyRepairBandwidth_def]
    have hsum : ∑ j ∈ Finset.univ.erase jStar,
          Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (Set.range fun i ↦ (g i).eval (α j))) =
        ∑ j ∈ Finset.univ.erase jStar,
          Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (Set.range fun i ↦ (g4 i).eval (α j))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hrange j]
    rw [hsum, ← InformationTheory.polyRepairBandwidth_def]
    exact polyRepairBandwidth_linearSchemeFromNibble α αNib hα jStar d

/-! ### 2. `10`-Bit Lower Bound and Optimal Profile `(10, 10, 10, 10, 10)` for `alphaBadF16` -/

private def eigSet (d : Fin 4 → Fin 16) (inv : Fin 16) : Finset (Fin 16) :=
  (Finset.univ.erase 0).filter fun m ↦ subsetXor d m = mulNibble m inv

private lemma mem_eigSet {d : Fin 4 → Fin 16} {inv m : Fin 16} :
    m ∈ eigSet d inv ↔ m ≠ 0 ∧ subsetXor d m = mulNibble m inv := by
  simp [eigSet]

private lemma zeroCountInv_eq_card_eigSet (d : Fin 4 → Fin 16) (inv : Fin 16) :
    zeroCountInv d inv = (eigSet d inv).card + 1 := by
  have hcard : zeroCountInv d inv =
      ((Finset.univ : Finset (Fin 16)).filter fun m ↦ subsetXor d m = mulNibble m inv).card := by
    rw [zeroCountInv, List.countP_eq_length_filter]
    have hset : ((Finset.univ : Finset (Fin 16)).filter fun m ↦
        subsetXor d m = mulNibble m inv) =
        ((List.finRange 16).filter fun m : Fin 16 ↦
          decide (subsetXor d m = mulNibble m inv)).toFinset := by
      ext m
      simp
    rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _)]
  rw [hcard]
  have huniv : (Finset.univ : Finset (Fin 16)) = insert 0 (Finset.univ.erase 0) :=
    (Finset.insert_erase (Finset.mem_univ (0 : Fin 16))).symm
  have h0 : subsetXor d 0 = mulNibble 0 inv := by
    rw [subsetXor_zero, mulNibble_zero_left]
  rw [huniv, Finset.filter_insert, ite_eq_left h0,
    Finset.card_insert_of_notMem
      (fun h ↦ Finset.notMem_erase 0 Finset.univ (Finset.mem_of_mem_filter 0 h))]
  rfl

private lemma disjoint_eigSet (d : Fin 4 → Fin 16) {inv₁ inv₂ : Fin 16} (hne : inv₁ ≠ inv₂) :
    Disjoint (eigSet d inv₁) (eigSet d inv₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  obtain ⟨hm0, heq₁⟩ := mem_eigSet.mp hm₁
  obtain ⟨_, heq₂⟩ := mem_eigSet.mp hm₂
  have hmul : mulNibble m inv₁ = mulNibble m inv₂ := heq₁.symm.trans heq₂
  have hf := congrArg nibbleToF16 hmul
  rw [nibbleToF16_mulNibble, nibbleToF16_mulNibble] at hf
  have hm_ne : nibbleToF16 m ≠ 0 := fun h0 ↦
    hm0 (nibbleToF16.injective (h0.trans nibbleToF16_zero.symm))
  exact hne (nibbleToF16.injective (mul_left_cancel₀ hm_ne hf))

private lemma card_eigSet_mem (d : Fin 4 → Fin 16) (αj invαj : Fin 16)
    (hinv : mulNibble αj invαj = 1) :
    (eigSet d invαj).card ∈ ({0, 1, 3, 7, 15} : Finset ℕ) := by
  have hzc : zeroCount (evalVec d αj) = (eigSet d invαj).card + 1 := by
    rw [← zeroCountInv_eq_card_eigSet]
    simp only [zeroCount, zeroCountInv]
    congr 1
    ext m
    simp [subsetXor_evalVec_eq_zero_iff d αj invαj m hinv]
  have hprod := two_pow_finrank_mul_zeroCount (evalVec d αj)
  let S := Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ nibbleToF16 (evalVec d αj t))
  have hr_le : Module.finrank (ZMod 2) S ≤ 4 := by
    simpa only [finrank_f16] using Submodule.finrank_le S
  change 2 ^ Module.finrank (ZMod 2) S * zeroCount (evalVec d αj) = 16 at hprod
  rw [hzc] at hprod
  generalize hr : Module.finrank (ZMod 2) S = r at hprod hr_le
  interval_cases r <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

private lemma xorNibble_mem_eigSet {d : Fin 4 → Fin 16} {lam x y : Fin 16}
    (hx : x ∈ eigSet d lam) (hy : y ∈ eigSet d lam) (hxy : x ≠ y) :
    xorNibble x y ∈ eigSet d lam := by
  obtain ⟨_, hx_eq⟩ := mem_eigSet.mp hx
  obtain ⟨_, hy_eq⟩ := mem_eigSet.mp hy
  refine mem_eigSet.mpr ⟨fun h0 ↦ hxy ((xorNibble_eq_zero_iff x y).mp h0), ?_⟩
  rw [subsetXor_xorNibble, hx_eq, hy_eq, mulNibble_xorNibble_left]

private lemma xorNibble_mem_insert_zero_eigSet {d : Fin 4 → Fin 16} {lam x y : Fin 16}
    (hx : x ∈ insert 0 (eigSet d lam)) (hy : y ∈ insert 0 (eigSet d lam)) :
    xorNibble x y ∈ insert 0 (eigSet d lam) := by
  simp only [Finset.mem_insert] at hx hy ⊢
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · left; decide
  · right; rwa [xorNibble_comm, xorNibble_zero]
  · right; rwa [xorNibble_zero]
  · by_cases hxy : x = y
    · left; subst hxy; exact xorNibble_self x
    · right; exact xorNibble_mem_eigSet hx hy hxy

private lemma xorNibble_eigSet_pair_injective (d : Fin 4 → Fin 16) {lam1 lam2 : Fin 16}
    (hne : lam1 ≠ lam2) :
    Function.Injective
      (fun p : ↥(insert (0 : Fin 16) (eigSet d lam1)) × ↥(insert (0 : Fin 16) (eigSet d lam2)) ↦
        xorNibble p.1.1 p.2.1) := by
  have hdisj : Disjoint (eigSet d lam1) (eigSet d lam2) := disjoint_eigSet d hne
  rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
  dsimp only at h
  have huu : xorNibble u₁ u₂ = xorNibble v₁ v₂ := by
    apply nibbleToF16.injective
    have hf := congrArg nibbleToF16 h
    simp only [nibbleToF16_xorNibble] at hf
    have hadd : (nibbleToF16 u₁ + nibbleToF16 u₂) +
        (nibbleToF16 v₁ + nibbleToF16 v₂) = 0 := by
      calc (nibbleToF16 u₁ + nibbleToF16 u₂) + (nibbleToF16 v₁ + nibbleToF16 v₂)
          = (nibbleToF16 u₁ + nibbleToF16 v₁) + (nibbleToF16 u₂ + nibbleToF16 v₂) := by ring
        _ = (nibbleToF16 u₂ + nibbleToF16 v₂) + (nibbleToF16 u₂ + nibbleToF16 v₂) := by rw [hf]
        _ = 0 := CharTwo.add_self_eq_zero _
    rw [nibbleToF16_xorNibble, nibbleToF16_xorNibble]
    exact CharTwo.add_eq_zero.mp hadd
  have hmemA := xorNibble_mem_insert_zero_eigSet hu₁ hu₂
  have hmemB : xorNibble u₁ u₂ ∈ insert (0 : Fin 16) (eigSet d lam2) :=
    huu ▸ xorNibble_mem_insert_zero_eigSet hv₁ hv₂
  have h0 : xorNibble u₁ u₂ = 0 := by
    simp only [Finset.mem_insert] at hmemA hmemB
    rcases hmemA with h0 | h1
    · exact h0
    · rcases hmemB with h0 | h2
      · exact h0
      · exact False.elim (Finset.disjoint_left.mp hdisj h1 h2)
  have hv0 : xorNibble v₁ v₂ = 0 := huu.symm.trans h0
  exact Prod.ext (Subtype.ext ((xorNibble_eq_zero_iff u₁ u₂).mp h0))
    (Subtype.ext ((xorNibble_eq_zero_iff v₁ v₂).mp hv0))

private lemma card_eigSet_pair_mul_le (d : Fin 4 → Fin 16) {lam1 lam2 : Fin 16}
    (hne : lam1 ≠ lam2) :
    ((eigSet d lam1).card + 1) * ((eigSet d lam2).card + 1) ≤ 16 := by
  have h0_1 : (0 : Fin 16) ∉ eigSet d lam1 := fun h ↦ (mem_eigSet.mp h).1 rfl
  have h0_2 : (0 : Fin 16) ∉ eigSet d lam2 := fun h ↦ (mem_eigSet.mp h).1 rfl
  have hle := Fintype.card_le_of_injective _ (xorNibble_eigSet_pair_injective d hne)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_insert_of_notMem h0_1, Finset.card_insert_of_notMem h0_2,
    Fintype.card_fin] at hle
  exact hle

private lemma rank_sum_ge_ten_or_three_three_three_one :
    ∀ c1 ∈ ({0, 1, 3, 7, 15} : Finset ℕ),
    ∀ c2 ∈ ({0, 1, 3, 7, 15} : Finset ℕ),
    ∀ c3 ∈ ({0, 1, 3, 7, 15} : Finset ℕ),
    ∀ c4 ∈ ({0, 1, 3, 7, 15} : Finset ℕ),
      (c1 + 1) * (c2 + 1) ≤ 16 →
      (c1 + 1) * (c3 + 1) ≤ 16 →
      (c1 + 1) * (c4 + 1) ≤ 16 →
      (c2 + 1) * (c3 + 1) ≤ 16 →
      (c2 + 1) * (c4 + 1) ≤ 16 →
      (c3 + 1) * (c4 + 1) ≤ 16 →
        10 ≤ rankFromZeroCount (c1 + 1) + rankFromZeroCount (c2 + 1) +
             rankFromZeroCount (c3 + 1) + rankFromZeroCount (c4 + 1) ∨
          (c1 = 3 ∧ c2 = 3 ∧ c3 = 3 ∧ 1 ≤ c4) ∨
          (c1 = 3 ∧ c2 = 3 ∧ c4 = 3 ∧ 1 ≤ c3) ∨
          (c1 = 3 ∧ c3 = 3 ∧ c4 = 3 ∧ 1 ≤ c2) ∨
          (c2 = 3 ∧ c3 = 3 ∧ c4 = 3 ∧ 1 ≤ c1) := by
  decide

private lemma not_eigSet_three_three_three_one (d : Fin 4 → Fin 16)
    (lam1 lam2 lam3 lam4 mu mu' : Fin 16)
    (hne12 : lam1 ≠ lam2) (hne23 : lam2 ≠ lam3) (hne24 : lam2 ≠ lam4)
    (hmu_ne : mu ≠ 0) (hmu_one : xorNibble 1 mu ≠ 0)
    (hmu : mulNibble (xorNibble lam2 lam3) mu = xorNibble lam1 lam3)
    (hmu' : mulNibble (xorNibble lam2 lam4) mu' = xorNibble lam1 lam4)
    (hmu'_add : xorNibble mu' mu = 1) :
    ¬ ((eigSet d lam1).card = 3 ∧ (eigSet d lam2).card = 3 ∧
       (eigSet d lam3).card = 3 ∧ 1 ≤ (eigSet d lam4).card) := by
  rintro ⟨hc1, hc2, hc3, hc4⟩
  let s1 := eigSet d lam1
  let s2 := eigSet d lam2
  let s3 := eigSet d lam3
  let s4 := eigSet d lam4
  have hdisj12 : Disjoint s1 s2 := disjoint_eigSet d hne12
  have h0_s1 : (0 : Fin 16) ∉ s1 := fun h ↦ (mem_eigSet.mp h).1 rfl
  have h0_s2 : (0 : Fin 16) ∉ s2 := fun h ↦ (mem_eigSet.mp h).1 rfl
  have hsurj : ∀ w : Fin 16, ∃ u ∈ insert 0 s1, ∃ v ∈ insert 0 s2, xorNibble u v = w := by
    intro w
    let A := insert (0 : Fin 16) s1
    let B := insert (0 : Fin 16) s2
    let f : A × B → Fin 16 := fun p ↦ xorNibble p.1.1 p.2.1
    have hcard_prod : Fintype.card (A × B) = Fintype.card (Fin 16) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        Finset.card_insert_of_notMem h0_s1, Finset.card_insert_of_notMem h0_s2, hc1, hc2,
        Fintype.card_fin]
    obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hw⟩ :=
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨xorNibble_eigSet_pair_injective d hne12, hcard_prod⟩).2 w
    exact ⟨u, hu, v, hv, hw⟩
  have hdecomp : ∀ (lam nu w : Fin 16), lam2 ≠ lam →
      mulNibble (xorNibble lam2 lam) nu = xorNibble lam1 lam →
      w ∈ eigSet d lam →
      ∃ u ∈ s1, mulNibble u nu ∈ insert 0 s2 ∧ w = xorNibble u (mulNibble u nu) := by
    intro lam nu w hne2 hnu hw
    obtain ⟨u, huA, v, hvB, rfl⟩ := hsurj w
    have hdu : subsetXor d u = mulNibble u lam1 := by
      rcases Finset.mem_insert.mp huA with rfl | hu
      · rw [subsetXor_zero, mulNibble_zero_left]
      · exact (mem_eigSet.mp hu).2
    have hdv : subsetXor d v = mulNibble v lam2 := by
      rcases Finset.mem_insert.mp hvB with rfl | hv
      · rw [subsetXor_zero, mulNibble_zero_left]
      · exact (mem_eigSet.mp hv).2
    have hdw := (mem_eigSet.mp hw).2
    rw [subsetXor_xorNibble, hdu, hdv, mulNibble_xorNibble_left] at hdw
    have hf := congrArg nibbleToF16 hdw
    simp only [nibbleToF16_xorNibble, nibbleToF16_mulNibble] at hf
    have hnu_f := congrArg nibbleToF16 hnu
    simp only [nibbleToF16_mulNibble, nibbleToF16_xorNibble] at hnu_f
    have hbal : nibbleToF16 u * (nibbleToF16 lam1 + nibbleToF16 lam) =
        nibbleToF16 v * (nibbleToF16 lam2 + nibbleToF16 lam) := by
      have h0 : nibbleToF16 u * (nibbleToF16 lam1 + nibbleToF16 lam) +
          nibbleToF16 v * (nibbleToF16 lam2 + nibbleToF16 lam) = 0 := by
        calc nibbleToF16 u * (nibbleToF16 lam1 + nibbleToF16 lam) +
              nibbleToF16 v * (nibbleToF16 lam2 + nibbleToF16 lam)
            = (nibbleToF16 u * nibbleToF16 lam1 + nibbleToF16 v * nibbleToF16 lam2) +
              (nibbleToF16 u * nibbleToF16 lam + nibbleToF16 v * nibbleToF16 lam) := by ring
          _ = (nibbleToF16 u * nibbleToF16 lam + nibbleToF16 v * nibbleToF16 lam) +
              (nibbleToF16 u * nibbleToF16 lam + nibbleToF16 v * nibbleToF16 lam) := by
                rw [hf]
          _ = 0 := CharTwo.add_self_eq_zero _
      exact CharTwo.add_eq_zero.mp h0
    rw [← hnu_f, mul_comm (nibbleToF16 lam2 + nibbleToF16 lam)] at hbal
    have hne_f : nibbleToF16 lam2 + nibbleToF16 lam ≠ 0 := by
      intro h0
      exact hne2 (nibbleToF16.injective (CharTwo.add_eq_zero.mp h0))
    have hv_eq : v = mulNibble u nu := by
      apply nibbleToF16.injective
      rw [nibbleToF16_mulNibble]
      apply mul_right_cancel₀ hne_f
      calc nibbleToF16 v * (nibbleToF16 lam2 + nibbleToF16 lam)
          = nibbleToF16 u * (nibbleToF16 nu * (nibbleToF16 lam2 + nibbleToF16 lam)) := hbal.symm
        _ = (nibbleToF16 u * nibbleToF16 nu) * (nibbleToF16 lam2 + nibbleToF16 lam) := by ring
    have hu_ne : u ≠ 0 := by
      rintro rfl
      rw [mulNibble_zero_left] at hv_eq
      subst hv_eq
      rw [xorNibble_comm, xorNibble_zero] at hw
      exact (mem_eigSet.mp hw).1 rfl
    have hu_s1 : u ∈ s1 := (Finset.mem_insert.mp huA).resolve_left hu_ne
    exact ⟨u, hu_s1, hv_eq ▸ hvB, by rw [hv_eq]⟩
  let φ : Fin 16 → Fin 16 := fun u ↦ xorNibble u (mulNibble u mu)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hf := congrArg nibbleToF16 hab
    simp only [φ, nibbleToF16_xorNibble, nibbleToF16_mulNibble] at hf
    have hfac : nibbleToF16 a * (1 + nibbleToF16 mu) = nibbleToF16 b * (1 + nibbleToF16 mu) := by
      calc nibbleToF16 a * (1 + nibbleToF16 mu)
          = nibbleToF16 a + nibbleToF16 a * nibbleToF16 mu := by ring
        _ = nibbleToF16 b + nibbleToF16 b * nibbleToF16 mu := hf
        _ = nibbleToF16 b * (1 + nibbleToF16 mu) := by ring
    have h1mu : (1 : F16) + nibbleToF16 mu ≠ 0 := by
      have h1 : (1 : F16) + nibbleToF16 mu = nibbleToF16 (xorNibble 1 mu) := by
        rw [nibbleToF16_xorNibble, nibbleToF16_one]
      rw [h1]
      exact fun h0 ↦ hmu_one (nibbleToF16.injective (h0.trans nibbleToF16_zero.symm))
    exact nibbleToF16.injective (mul_right_cancel₀ h1mu hfac)
  have hs3_sub : s3 ⊆ s1.image φ := by
    intro w hw
    obtain ⟨u, hu, _, rfl⟩ := hdecomp lam3 mu w hne23 hmu hw
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have hs3_eq : s3 = s1.image φ := Finset.eq_of_subset_of_card_le hs3_sub
    (by rw [Finset.card_image_of_injective _ hφ_inj, hc1, hc3])
  have hmu_s2 : ∀ u ∈ s1, mulNibble u mu ∈ s2 := by
    intro u hu
    have hw : φ u ∈ s3 := hs3_eq ▸ Finset.mem_image_of_mem φ hu
    obtain ⟨u', hu', hmem, hweq⟩ := hdecomp lam3 mu (φ u) hne23 hmu hw
    have hu_eq : u = u' := hφ_inj hweq
    subst hu_eq
    have hu0 : u ≠ 0 := (mem_eigSet.mp hu).1
    have hmul0 : mulNibble u mu ≠ 0 := by
      intro h0
      have hf := congrArg nibbleToF16 h0
      rw [nibbleToF16_mulNibble, nibbleToF16_zero, mul_eq_zero] at hf
      rcases hf with h1 | h2
      · exact hu0 (nibbleToF16.injective (h1.trans nibbleToF16_zero.symm))
      · exact hmu_ne (nibbleToF16.injective (h2.trans nibbleToF16_zero.symm))
    exact (Finset.mem_insert.mp hmem).resolve_left hmul0
  have hs4_ne : s4.Nonempty := Finset.card_pos.mp hc4
  obtain ⟨w4, hw4⟩ := hs4_ne
  obtain ⟨u, hu, hmem4, _⟩ := hdecomp lam4 mu' w4 hne24 hmu' hw4
  have hu0 : u ≠ 0 := (mem_eigSet.mp hu).1
  have hmu'_ne : mu' ≠ 0 := by
    intro h0
    rw [h0, xorNibble_comm, xorNibble_zero] at hmu'_add
    exact hmu_one (hmu'_add ▸ xorNibble_self 1)
  have hmul'0 : mulNibble u mu' ≠ 0 := by
    intro h0
    have hf := congrArg nibbleToF16 h0
    rw [nibbleToF16_mulNibble, nibbleToF16_zero, mul_eq_zero] at hf
    rcases hf with h1 | h2
    · exact hu0 (nibbleToF16.injective (h1.trans nibbleToF16_zero.symm))
    · exact hmu'_ne (nibbleToF16.injective (h2.trans nibbleToF16_zero.symm))
  have hm1 : mulNibble u mu' ∈ s2 := (Finset.mem_insert.mp hmem4).resolve_left hmul'0
  have hm2 : mulNibble u mu ∈ s2 := hmu_s2 u hu
  have hne_mm : mulNibble u mu' ≠ mulNibble u mu := by
    intro heq
    have h0 : xorNibble (mulNibble u mu') (mulNibble u mu) = 0 :=
      (xorNibble_eq_zero_iff _ _).mpr heq
    have h1 : xorNibble (mulNibble u mu') (mulNibble u mu) = u := by
      apply nibbleToF16.injective
      rw [nibbleToF16_xorNibble, nibbleToF16_mulNibble, nibbleToF16_mulNibble, ← mul_add,
        ← nibbleToF16_xorNibble, hmu'_add, nibbleToF16_one, mul_one]
    exact hu0 (h1.symm.trans h0)
  have hu_in_s2 : u ∈ s2 := by
    have hxor := xorNibble_mem_eigSet hm1 hm2 hne_mm
    have h1 : xorNibble (mulNibble u mu') (mulNibble u mu) = u := by
      apply nibbleToF16.injective
      rw [nibbleToF16_xorNibble, nibbleToF16_mulNibble, nibbleToF16_mulNibble, ← mul_add,
        ← nibbleToF16_xorNibble, hmu'_add, nibbleToF16_one, mul_one]
    rwa [h1] at hxor
  exact Finset.disjoint_left.mp hdisj12 hu hu_in_s2

private lemma bad_evalVec_sum_ge_ten :
    ∀ (d0 d1 d2 d3 : Fin 16),
      let d : Fin 4 → Fin 16 := ![d0, d1, d2, d3]
      10 ≤ rankFromZeroCount (zeroCount (evalVec d 1)) +
           rankFromZeroCount (zeroCount (evalVec d 9)) +
           rankFromZeroCount (zeroCount (evalVec d 5)) +
           rankFromZeroCount (zeroCount (evalVec d 15)) := by
  have hinv1 : mulNibble 1 1 = 1 := by decide
  have hinv9 : mulNibble 9 2 = 1 := by decide
  have hinv5 : mulNibble 5 11 = 1 := by decide
  have hinv15 : mulNibble 15 8 = 1 := by decide
  have hzc : ∀ (d : Fin 4 → Fin 16) (αj invαj : Fin 16),
      mulNibble αj invαj = 1 → zeroCount (evalVec d αj) = (eigSet d invαj).card + 1 := by
    intro d αj invαj hinv
    rw [← zeroCountInv_eq_card_eigSet]
    simp only [zeroCount, zeroCountInv]
    congr 1
    ext m
    simp [subsetXor_evalVec_eq_zero_iff d αj invαj m hinv]
  intro d0 d1 d2 d3
  dsimp only
  set d : Fin 4 → Fin 16 := ![d0, d1, d2, d3]
  rw [hzc d 1 1 hinv1, hzc d 9 2 hinv9, hzc d 5 11 hinv5, hzc d 15 8 hinv15]
  rcases rank_sum_ge_ten_or_three_three_three_one
      (eigSet d 1).card (card_eigSet_mem d 1 1 hinv1)
      (eigSet d 2).card (card_eigSet_mem d 9 2 hinv9)
      (eigSet d 11).card (card_eigSet_mem d 5 11 hinv5)
      (eigSet d 8).card (card_eigSet_mem d 15 8 hinv15)
      (card_eigSet_pair_mul_le d (by decide))
      (card_eigSet_pair_mul_le d (by decide))
      (card_eigSet_pair_mul_le d (by decide))
      (card_eigSet_pair_mul_le d (by decide))
      (card_eigSet_pair_mul_le d (by decide))
      (card_eigSet_pair_mul_le d (by decide)) with hge | h123 | h124 | h134 | h234
  · exact hge
  · exact False.elim (not_eigSet_three_three_three_one d 1 2 11 8 7 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h123)
  · exact False.elim (not_eigSet_three_three_three_one d 1 2 8 11 6 7
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h124)
  · exact False.elim (not_eigSet_three_three_three_one d 1 11 8 2 7 6
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h134)
  · exact False.elim (not_eigSet_three_three_three_one d 2 11 8 1 6 7
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h234)

private lemma eval_sum_smul_zmod2 {ι : Type*} (s : Finset ι) (c : ι → ZMod 2)
    (p : ι → F16[X]) (x : F16) :
    (∑ i ∈ s, c i • p i).eval x = ∑ i ∈ s, c i • (p i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, eval_smul, ih]

/-- The evaluation-point tuple
`[0, 1, z16 ^ 14, z16 ^ 8, z16 ^ 12]` for $\mathrm{RS}(5, 3)$ over $\mathbb{F}_{16}$
(obtained by translating the 5th roots of unity $\{1, \omega, \omega^2, \omega^3, \omega^4\}$,
$\omega = \mathbf{z}_{16}^3$, by `1`). -/
@[expose] noncomputable def alphaBadF16 : Fin 5 → F16 :=
  ![0, 1, z16 ^ 14, z16 ^ 8, z16 ^ 12]

/-- Definitional equation for `alphaBadF16`. -/
theorem alphaBadF16_def :
    alphaBadF16 = ![0, 1, z16 ^ 14, z16 ^ 8, z16 ^ 12] := rfl

private lemma alphaBadF16_nibble :
    alphaBadF16 0 = nibbleToF16 0 ∧
      alphaBadF16 1 = nibbleToF16 1 ∧
      alphaBadF16 2 = nibbleToF16 9 ∧
      alphaBadF16 3 = nibbleToF16 5 ∧
      alphaBadF16 4 = nibbleToF16 15 := by
  refine ⟨nibbleToF16_zero.symm, nibbleToF16_one.symm, ?_, ?_, ?_⟩
  · change z16 ^ 14 = nibbleToF16 9; rw [z16_pow_eq]; rfl
  · change z16 ^ 8 = nibbleToF16 5; rw [z16_pow_eq]; rfl
  · change z16 ^ 12 = nibbleToF16 15; rw [z16_pow_eq]; rfl

private def badNibble : Fin 5 → Fin 16 := ![0, 1, 9, 5, 15]

private lemma alphaBadF16_eq_nibble (i : Fin 5) :
    alphaBadF16 i = nibbleToF16 (badNibble i) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := alphaBadF16_nibble
  fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4]

/-- The five evaluation points in `alphaBadF16` are pairwise distinct. -/
theorem injective_alphaBadF16 : Function.Injective alphaBadF16 := by
  intro i j hij
  rw [alphaBadF16_eq_nibble, alphaBadF16_eq_nibble] at hij
  have hinj := nibbleToF16.injective hij
  clear hij
  revert i j hinj
  decide

/-- **Lower bound for `alphaBadF16`**: every $\mathbb{F}_2$-linear polynomial trace repair scheme
`g : Fin ℓ → F16[X]` repairing node `0` of $\mathrm{RS}(5, 3)$ with evaluation points
`alphaBadF16` has total repair bandwidth at least `10` bits. -/
theorem ten_le_polyRepairBandwidth_alphaBadF16 {ℓ : ℕ} (g : Fin ℓ → F16[X])
    (hg : InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaBadF16 3 0 g) :
    10 ≤ InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g := by
  let b : Module.Basis (Fin ℓ) (ZMod 2) F16 := Module.Basis.mk hg.2.1 hg.2.2.ge
  have hb_apply : ∀ i : Fin ℓ, b i = (g i).eval 0 := by
    intro i
    rw [Module.Basis.mk_apply]
    rfl
  let g' : Fin 4 → F16[X] := fun t ↦ ∑ i : Fin ℓ, b.repr (z16 ^ t.1) i • g i
  have hg'_degLT : ∀ t : Fin 4, g' t ∈ Polynomial.degreeLT F16 2 := by
    intro t
    change g' t ∈ (Polynomial.degreeLT F16 2).restrictScalars (ZMod 2)
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hgi : g i ∈ Polynomial.degreeLT F16 2 := by
      simpa only [Fintype.card_fin] using hg.1 i
    exact hgi
  have hg'_eval_zero : ∀ t : Fin 4, (g' t).eval 0 = z16 ^ t.1 := by
    intro t
    dsimp only [g']
    rw [eval_sum_smul_zmod2]
    simp only [← hb_apply]
    exact b.sum_repr (z16 ^ t.1)
  have hspan_eq : ∀ x : F16,
      Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ (g' t).eval x) =
        Submodule.span (ZMod 2) (Set.range fun i : Fin ℓ ↦ (g i).eval x) := by
    intro x
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨t, rfl⟩
      dsimp only [g']
      rw [eval_sum_smul_zmod2]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      let m : Fin 16 := nibbleToF16.symm (b i)
      let c : Fin 4 → ZMod 2 := maskToVec m
      have hbi : b i = ∑ t : Fin 4, c t • z16 ^ t.1 := by
        have hm : nibbleToF16 m = b i := nibbleToF16.apply_symm_apply (b i)
        rw [← hm, nibbleToF16_apply, nibbleToF16Fun_def]
        dsimp only [c, maskToVec]
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [ite_smul, one_smul, zero_smul]
      have hgi : g i = ∑ t : Fin 4, c t • g' t := by
        calc g i
            = ∑ i' : Fin ℓ, (if i = i' then (1 : ZMod 2) else 0) • g i' := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro i' _ hne
                simp [hne.symm]
              · intro hmem
                exact False.elim (hmem (Finset.mem_univ i))
          _ = ∑ i' : Fin ℓ, (b.repr (∑ t : Fin 4, c t • z16 ^ t.1) i') • g i' := by
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [← hbi, b.repr_self_apply]
          _ = ∑ i' : Fin ℓ, ∑ t : Fin 4, (c t * b.repr (z16 ^ t.1) i') • g i' := by
              have hrepr_sum : ∀ (i' : Fin ℓ) (s : Finset (Fin 4)),
                  (b.repr (∑ t ∈ s, c t • z16 ^ t.1)) i' =
                    ∑ t ∈ s, c t * (b.repr (z16 ^ t.1)) i' := by
                intro i' s
                classical
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Finsupp.add_apply,
                    map_smul, Finsupp.smul_apply, smul_eq_mul, ih]
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [hrepr_sum i' Finset.univ, Finset.sum_smul]
          _ = ∑ t : Fin 4, ∑ i' : Fin ℓ, (c t * b.repr (z16 ^ t.1) i') • g i' := Finset.sum_comm
          _ = ∑ t : Fin 4, c t • g' t := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              dsimp only [g']
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [smul_smul]
      have hev_i : (g i).eval x = ∑ t : Fin 4, c t • (g' t).eval x := by
        rw [hgi, eval_sum_smul_zmod2]
      change (g i).eval x ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ (g' t).eval x)
      rw [hev_i]
      exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hbw_eq : InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g =
      InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g' := by
    rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hspan_eq (alphaBadF16 j)]
  let d : Fin 4 → Fin 16 := fun t ↦ nibbleToF16.symm ((g' t).coeff 1)
  have hg'_form : ∀ t : Fin 4, g' t = C (nibbleToF16 (d t)) * X + C (z16 ^ t.1) := by
    intro t
    have hnat : (g' t).natDegree ≤ 1 := by
      by_cases h0 : g' t = 0
      · simp [h0]
      · have hlt := Polynomial.mem_degreeLT.mp (hg'_degLT t)
        rw [degree_eq_natDegree h0, Nat.cast_lt] at hlt
        omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hnat
    have hc0 : (g' t).coeff 0 = z16 ^ t.1 := by
      have h0 := hg'_eval_zero t
      rwa [← coeff_zero_eq_eval_zero] at h0
    have hc1 : (g' t).coeff 1 = nibbleToF16 (d t) :=
      (nibbleToF16.apply_symm_apply ((g' t).coeff 1)).symm
    rw [hlin, hc0, hc1]
  have heval_nibble : ∀ (j : Fin 5) (αj : Fin 16), alphaBadF16 j = nibbleToF16 αj →
      ∀ t : Fin 4, (g' t).eval (alphaBadF16 j) = nibbleToF16 (evalVec d αj t) := by
    intro j αj hαj t
    rw [hg'_form t, eval_add, eval_mul, eval_C, eval_X, eval_C, hαj,
      ← nibbleToF16_z16PowNibble t, ← nibbleToF16_mulNibble, add_comm, ← nibbleToF16_xorNibble]
    rfl
  obtain ⟨_, hα1, hα2, hα3, hα4⟩ := alphaBadF16_nibble
  have hrank_at : ∀ (j : Fin 5) (αj : Fin 16), alphaBadF16 j = nibbleToF16 αj →
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun t : Fin 4 ↦ (g' t).eval (alphaBadF16 j))) =
        rankFromZeroCount (zeroCount (evalVec d αj)) := by
    intro j αj hαj
    have hfun : (fun t : Fin 4 ↦ (g' t).eval (alphaBadF16 j)) =
        (fun t : Fin 4 ↦ nibbleToF16 (evalVec d αj t)) :=
      funext (heval_nibble j αj hαj)
    rw [hfun]
    exact finrank_span_nibble_eq (evalVec d αj)
  have hsum_bw : InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g' =
      rankFromZeroCount (zeroCount (evalVec d 1)) +
        rankFromZeroCount (zeroCount (evalVec d 9)) +
        rankFromZeroCount (zeroCount (evalVec d 5)) +
        rankFromZeroCount (zeroCount (evalVec d 15)) := by
    rw [InformationTheory.polyRepairBandwidth_def]
    have herase : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
    rw [herase]
    simp only [Finset.mem_insert, Finset.mem_singleton, or_self, not_false_eq_true,
      Finset.sum_insert, Fin.isValue, Fin.reduceEq, Finset.sum_singleton]
    rw [hrank_at 1 1 hα1, hrank_at 2 9 hα2, hrank_at 3 5 hα3, hrank_at 4 15 hα4]
    ring
  rw [hbw_eq, hsum_bw]
  have hd_eq : d = ![d 0, d 1, d 2, d 3] := by
    ext t
    fin_cases t <;> rfl
  rw [hd_eq]
  exact bad_evalVec_sum_ge_ten (d 0) (d 1) (d 2) (d 3)

private lemma exists_badAffineStabilizer (jStar : Fin 5) :
    ∃ (β γ : Fin 16) (σ : Fin 5 ≃ Fin 5),
      β ≠ 0 ∧ σ 0 = jStar ∧
        ∀ i : Fin 5, xorNibble (mulNibble β (badNibble i)) γ = badNibble (σ i) := by
  fin_cases jStar
  · refine ⟨1, 0, Equiv.refl (Fin 5), by decide, rfl, ?_⟩
    decide
  · refine ⟨8, 1, Equiv.addRight 1, by decide, rfl, ?_⟩
    decide
  · refine ⟨12, 9, Equiv.addRight 2, by decide, rfl, ?_⟩
    decide
  · refine ⟨10, 5, Equiv.addRight 3, by decide, rfl, ?_⟩
    decide
  · refine ⟨15, 15, Equiv.addRight 4, by decide, rfl, ?_⟩
    decide

private lemma affineEvalPoints_bad_eq_comp {β γ : Fin 16} {σ : Fin 5 ≃ Fin 5}
    (hstab : ∀ i : Fin 5, xorNibble (mulNibble β (badNibble i)) γ = badNibble (σ i)) :
    affineEvalPoints (nibbleToF16 β) (nibbleToF16 γ) alphaBadF16 = alphaBadF16 ∘ σ := by
  ext i
  rw [affineEvalPoints_apply, Function.comp_apply, alphaBadF16_eq_nibble i,
    alphaBadF16_eq_nibble (σ i), ← nibbleToF16_mulNibble, ← nibbleToF16_xorNibble, hstab i]

private lemma affineEvalPoints_inv_f16 {b : F16} (hb : b ≠ 0) (c : F16) (α : Fin 5 → F16) :
    affineEvalPoints b⁻¹ (-b⁻¹ * c) (affineEvalPoints b c α) = α := by
  ext i
  simp only [affineEvalPoints_apply]
  calc b⁻¹ * (b * α i + c) + -b⁻¹ * c
      = (b⁻¹ * b) * α i := by ring
    _ = 1 * α i := by rw [inv_mul_cancel₀ hb]
    _ = α i := one_mul _

/-- **Optimal bandwidth profile `(10, 10, 10, 10, 10)` for `alphaBadF16`**: every node `jStar`
of $\mathrm{RS}(5, 3)$ over `alphaBadF16` admits an $\mathbb{F}_2$-linear trace repair scheme with
repair bandwidth `10` bits, and no $\mathbb{F}_2$-linear trace repair scheme at any node has
bandwidth strictly below `10` bits. -/
theorem isOptimalBandwidthProfile_alphaBadF16 :
    IsOptimalBandwidthProfile (ZMod 2) alphaBadF16 3 (fun _ ↦ 10) := by
  obtain ⟨g0, hg0, hbw0_sum⟩ := exists_scheme_of_linearSchemeFromNibble
    alphaBadF16 badNibble alphaBadF16_eq_nibble 0 ![0, 0, 10, 7]
  have hbw0 : InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g0 = 10 :=
    hbw0_sum.trans (by decide)
  refine ⟨fun jStar ↦ ?_, fun jStar _ g hg ↦ ?_⟩
  · obtain ⟨β, γ, σ, hβ, hσ0, hstab⟩ := exists_badAffineStabilizer jStar
    have hb : nibbleToF16 β ≠ 0 := fun h0 ↦
      hβ (nibbleToF16.injective (h0.trans nibbleToF16_zero.symm))
    have haff_eq := affineEvalPoints_bad_eq_comp hstab
    let g : Fin (Module.finrank (ZMod 2) F16) → F16[X] :=
      fun i ↦ affinePrecompPoly (nibbleToF16 β) (nibbleToF16 γ) (g0 i)
    have hg_aff : InformationTheory.IsPolyTraceRepairScheme (ZMod 2)
        (affineEvalPoints (nibbleToF16 β) (nibbleToF16 γ) alphaBadF16) 3 0 g :=
      (isPolyTraceRepairScheme_affine hb (nibbleToF16 γ) alphaBadF16 3 0 g0).mp hg0
    rw [haff_eq] at hg_aff
    have hg_jStar : InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaBadF16 3 jStar g := by
      have hg_s0 : InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaBadF16 3 (σ 0) g :=
        hg_aff
      rwa [hσ0] at hg_s0
    refine ⟨g, hg_jStar, ?_⟩
    calc InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 jStar g
        = InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 (σ 0) g := by rw [hσ0]
      _ = InformationTheory.polyRepairBandwidth (ZMod 2) (alphaBadF16 ∘ σ) 0 g :=
        (polyRepairBandwidth_comp_equiv alphaBadF16 σ 0 g).symm
      _ = InformationTheory.polyRepairBandwidth (ZMod 2)
            (affineEvalPoints (nibbleToF16 β) (nibbleToF16 γ) alphaBadF16) 0 g := by
        rw [haff_eq]
      _ = InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g0 :=
        polyRepairBandwidth_affine hb (nibbleToF16 γ) alphaBadF16 0 g0
      _ = 10 := hbw0
  · obtain ⟨β, γ, σ, hβ, hσ0, hstab⟩ := exists_badAffineStabilizer jStar
    have hb : nibbleToF16 β ≠ 0 := fun h0 ↦
      hβ (nibbleToF16.injective (h0.trans nibbleToF16_zero.symm))
    have haff_eq := affineEvalPoints_bad_eq_comp hstab
    have hg_aff : InformationTheory.IsPolyTraceRepairScheme (ZMod 2)
        (affineEvalPoints (nibbleToF16 β) (nibbleToF16 γ) alphaBadF16) 3 0 g := by
      rw [haff_eq]
      change InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaBadF16 3 (σ 0) g
      rwa [hσ0]
    let b := nibbleToF16 β
    let c := nibbleToF16 γ
    let g' := fun i ↦ affinePrecompPoly b⁻¹ (-b⁻¹ * c) (g i)
    have hg'_aff := (isPolyTraceRepairScheme_affine (inv_ne_zero hb) (-b⁻¹ * c)
      (affineEvalPoints b c alphaBadF16) 3 0 g).mp hg_aff
    rw [affineEvalPoints_inv_f16 hb c alphaBadF16] at hg'_aff
    have hge10 := ten_le_polyRepairBandwidth_alphaBadF16 g' hg'_aff
    have hbw_eq : InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g' =
        InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 jStar g := by
      have h1 := polyRepairBandwidth_affine (F := ZMod 2) (inv_ne_zero hb) (-b⁻¹ * c)
        (affineEvalPoints b c alphaBadF16) 0 g
      rw [affineEvalPoints_inv_f16 hb c alphaBadF16] at h1
      have h2 : InformationTheory.polyRepairBandwidth (ZMod 2) (affineEvalPoints b c alphaBadF16) 0
          g = InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 jStar g := by
        rw [haff_eq, polyRepairBandwidth_comp_equiv, hσ0]
      exact h1.trans h2
    rwa [hbw_eq] at hge10

/-! ### 3. `9`-Bit Repair and Feasible Profile `[9, 8, 9, 9, 9]` for `alphaGoodF16` -/

/-- Alternative evaluation-point tuple `[0, 1, z16, z16 ^ 4, z16 ^ 3]` for $\mathrm{RS}(5, 3)$
over $\mathbb{F}_{16}$ achieving `9`-bit repair bandwidth. -/
@[expose] noncomputable def alphaGoodF16 : Fin 5 → F16 :=
  ![0, 1, z16, z16 ^ 4, z16 ^ 3]

/-- Definitional equation for `alphaGoodF16`. -/
theorem alphaGoodF16_def :
    alphaGoodF16 = ![0, 1, z16, z16 ^ 4, z16 ^ 3] := rfl

private lemma alphaGoodF16_nibble :
    alphaGoodF16 0 = nibbleToF16 0 ∧
      alphaGoodF16 1 = nibbleToF16 1 ∧
      alphaGoodF16 2 = nibbleToF16 2 ∧
      alphaGoodF16 3 = nibbleToF16 3 ∧
      alphaGoodF16 4 = nibbleToF16 8 := by
  refine ⟨nibbleToF16_zero.symm, nibbleToF16_one.symm, ?_, ?_, ?_⟩
  · exact ((nibbleToF16_z16PowNibble 1).trans (pow_one z16)).symm
  · change z16 ^ 4 = nibbleToF16 3; rw [z16_pow_eq]; rfl
  · exact (nibbleToF16_z16PowNibble 3).symm

private def goodNibble : Fin 5 → Fin 16 := ![0, 1, 2, 3, 8]

private lemma alphaGoodF16_eq_nibble (i : Fin 5) :
    alphaGoodF16 i = nibbleToF16 (goodNibble i) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := alphaGoodF16_nibble
  fin_cases i <;> [exact h0; exact h1; exact h2; exact h3; exact h4]

/-- The five evaluation points in `alphaGoodF16` are pairwise distinct. -/
theorem injective_alphaGoodF16 : Function.Injective alphaGoodF16 := by
  intro i j hij
  rw [alphaGoodF16_eq_nibble, alphaGoodF16_eq_nibble] at hij
  have hinj := nibbleToF16.injective hij
  clear hij
  revert i j hinj
  decide

/-- Explicit check polynomials `[1 + X, z16 + z16 * X, z16^2 + z16 * X, z16^3 + z16^2 * X]`
repairing coordinate `0` of $\mathrm{RS}(5, 3)$ over `alphaGoodF16` with bandwidth `9` bits. -/
@[expose] noncomputable def polyGoodF16 : Fin 4 → F16[X] :=
  ![C 1 + X, C z16 + C z16 * X, C (z16 ^ 2) + C z16 * X, C (z16 ^ 3) + C (z16 ^ 2) * X]

/-- Definitional equation for `polyGoodF16`. -/
theorem polyGoodF16_def :
    polyGoodF16 =
      ![C 1 + X, C z16 + C z16 * X, C (z16 ^ 2) + C z16 * X, C (z16 ^ 3) + C (z16 ^ 2) * X] := rfl

private lemma polyGoodF16_eq_linearScheme :
    polyGoodF16 = linearSchemeFromNibble (goodNibble 0) ![1, 2, 2, 4] := by
  ext t : 1
  dsimp only [goodNibble, linearSchemeFromNibble, z16PowNibble, Matrix.cons_val_zero]
  rw [nibbleToF16_zero, C_0, sub_zero]
  have hz1 : nibbleToF16 2 = z16 := (nibbleToF16_z16PowNibble 1).trans (pow_one z16)
  have hz2 : nibbleToF16 4 = z16 ^ 2 := nibbleToF16_z16PowNibble 2
  have hz3 : nibbleToF16 8 = z16 ^ 3 := nibbleToF16_z16PowNibble 3
  fin_cases t
  · change C 1 + X = C (nibbleToF16 1) + C (nibbleToF16 1) * X
    rw [nibbleToF16_one, C_1, one_mul]
  · change C z16 + C z16 * X = C (nibbleToF16 2) + C (nibbleToF16 2) * X
    rw [hz1]
  · change C (z16 ^ 2) + C z16 * X = C (nibbleToF16 4) + C (nibbleToF16 2) * X
    rw [hz2, hz1]
  · change C (z16 ^ 3) + C (z16 ^ 2) * X = C (nibbleToF16 8) + C (nibbleToF16 4) * X
    rw [hz3, hz2]

/-- `polyGoodF16` is a valid $\mathbb{F}_2$-linear polynomial trace repair scheme for coordinate
`0` of $\mathrm{RS}(5, 3)$ over `alphaGoodF16`. -/
theorem isPolyTraceRepairScheme_polyGoodF16 :
    InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaGoodF16 3 0 polyGoodF16 := by
  rw [polyGoodF16_eq_linearScheme]
  exact isPolyTraceRepairScheme_linearSchemeFromNibble
    alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 0 ![1, 2, 2, 4]

/-- The repair bandwidth of `polyGoodF16` at coordinate `0` of $\mathrm{RS}(5, 3)$ over
`alphaGoodF16` is `9` bits. -/
theorem polyRepairBandwidth_polyGoodF16 :
    InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF16 0 polyGoodF16 = 9 := by
  rw [polyGoodF16_eq_linearScheme,
    polyRepairBandwidth_linearSchemeFromNibble
      alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 0 ![1, 2, 2, 4]]
  decide

/-- **Feasible bandwidth profile `![9, 8, 9, 9, 9]` for `alphaGoodF16`**: every node `jStar` of
$\mathrm{RS}(5, 3)$ over `alphaGoodF16` admits an $\mathbb{F}_2$-linear trace repair scheme with
repair bandwidth `![9, 8, 9, 9, 9] jStar`, so `maxBandwidth ![9, 8, 9, 9, 9] = 9`. -/
theorem isFeasibleBandwidthProfile_alphaGoodF16 :
    IsFeasibleBandwidthProfile (ZMod 2) alphaGoodF16 3 ![9, 8, 9, 9, 9] ∧
      maxBandwidth (![9, 8, 9, 9, 9] : Fin 5 → ℕ) = 9 := by
  refine ⟨fun jStar ↦ ?_, ?_⟩
  · fin_cases jStar
    · obtain ⟨g, hg, hbw⟩ := exists_scheme_of_linearSchemeFromNibble
        alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 0 ![0, 1, 6, 9]
      exact ⟨g, hg, hbw.trans (by decide)⟩
    · obtain ⟨g, hg, hbw⟩ := exists_scheme_of_linearSchemeFromNibble
        alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 1 ![1, 4, 2, 9]
      exact ⟨g, hg, hbw.trans (by decide)⟩
    · obtain ⟨g, hg, hbw⟩ := exists_scheme_of_linearSchemeFromNibble
        alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 2 ![0, 1, 3, 12]
      exact ⟨g, hg, hbw.trans (by decide)⟩
    · obtain ⟨g, hg, hbw⟩ := exists_scheme_of_linearSchemeFromNibble
        alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 3 ![0, 15, 5, 9]
      exact ⟨g, hg, hbw.trans (by decide)⟩
    · obtain ⟨g, hg, hbw⟩ := exists_scheme_of_linearSchemeFromNibble
        alphaGoodF16 goodNibble alphaGoodF16_eq_nibble 4 ![1, 11, 7, 15]
      exact ⟨g, hg, hbw.trans (by decide)⟩
  · rw [maxBandwidth_def]
    decide

/-- **Evaluation-point bandwidth separation for $\mathrm{RS}(5, 3)$ over $\mathbb{F}_{16}$**:
`alphaGoodF16` admits a `9`-bit trace repair scheme (`polyGoodF16`), whereas every linear
polynomial trace repair scheme for `alphaBadF16` requires at least `10` bits. -/
theorem rs_five_three_evalPoints_bandwidth_separation :
    Function.Injective alphaGoodF16 ∧
      Function.Injective alphaBadF16 ∧
      InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaGoodF16 3 0 polyGoodF16 ∧
      InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF16 0 polyGoodF16 = 9 ∧
      ∀ g : Fin 4 → F16[X],
        InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaBadF16 3 0 g →
          10 ≤ InformationTheory.polyRepairBandwidth (ZMod 2) alphaBadF16 0 g :=
  ⟨injective_alphaGoodF16, injective_alphaBadF16, isPolyTraceRepairScheme_polyGoodF16,
    polyRepairBandwidth_polyGoodF16, ten_le_polyRepairBandwidth_alphaBadF16⟩

/-- **Full-profile evaluation-point bandwidth separation for $\mathrm{RS}(5, 3)$ over
$\mathbb{F}_{16}$**: `alphaBadF16` has optimal bandwidth profile `(10, 10, 10, 10, 10)`, whereas
`alphaGoodF16` achieves the feasible bandwidth profile `[9, 8, 9, 9, 9]` with maximum bandwidth
`9 < 10`. -/
theorem rs_five_three_profile_separation :
    IsOptimalBandwidthProfile (ZMod 2) alphaBadF16 3 (fun _ ↦ 10) ∧
      IsFeasibleBandwidthProfile (ZMod 2) alphaGoodF16 3 ![9, 8, 9, 9, 9] ∧
      maxBandwidth (![9, 8, 9, 9, 9] : Fin 5 → ℕ) < maxBandwidth (fun _ : Fin 5 ↦ 10) := by
  refine ⟨isOptimalBandwidthProfile_alphaBadF16, isFeasibleBandwidthProfile_alphaGoodF16.1, ?_⟩
  rw [isFeasibleBandwidthProfile_alphaGoodF16.2, maxBandwidth_const]
  decide

end RSFiveThreeSeparation

/-! ### 4. Lifting to `RS(5, 3)` over $\mathbb{F}_{256}$ (`18` Bits vs `24` Bits) -/

section LiftingToF256

private instance instIsScalarTowerZMod2F16F256 : IsScalarTower (ZMod 2) F16 F256 :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

private instance instModuleFiniteF16F256 : Module.Finite F16 F256 :=
  Module.Finite.of_restrictScalars_finite (ZMod 2) F16 F256

/-- Relative extension degree $[\mathbb{F}_{256} : \mathbb{F}_{16}] = 2$. -/
theorem finrank_f16_f256 : Module.finrank F16 F256 = 2 := by
  have hmul := Module.finrank_mul_finrank (ZMod 2) F16 F256
  rw [finrank_f16, finrank_f256] at hmul
  omega

/-- The elements `1` and `z256` are linearly independent over $\mathbb{F}_{16}$ in
$\mathbb{F}_{256}$. -/
theorem linearIndependent_one_z256 : LinearIndependent F16 (![1, z256] : Fin 2 → F256) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra hne
    have hmul_ne : algebraMap F16 F256 (c 1) ≠ 0 :=
      (map_ne_zero_iff (algebraMap F16 F256) (RingHom.injective _)).mpr hne
    have hz_eq : z256 = algebraMap F16 F256 (- (c 0 * (c 1)⁻¹)) := by
      rw [map_neg, map_mul, map_inv₀]
      apply mul_left_cancel₀ hmul_ne
      calc algebraMap F16 F256 (c 1) * z256
          = - algebraMap F16 F256 (c 0) := eq_neg_of_add_eq_zero_right hc
        _ = algebraMap F16 F256 (c 1) *
              (- (algebraMap F16 F256 (c 0) * (algebraMap F16 F256 (c 1))⁻¹)) := by
            rw [mul_neg, mul_left_comm, mul_inv_cancel₀ hmul_ne, mul_one]
    have hpow15 : z256 ^ 15 = algebraMap F16 F256 ((- (c 0 * (c 1)⁻¹)) ^ 15) := by
      rw [hz_eq, map_pow]
    have ha_pow : (- (c 0 * (c 1)⁻¹)) ^ 15 = 0 ∨ (- (c 0 * (c 1)⁻¹)) ^ 15 = 1 := by
      let a : F16 := - (c 0 * (c 1)⁻¹)
      change a ^ 15 = 0 ∨ a ^ 15 = 1
      by_cases ha0 : a = 0
      · left
        rw [ha0, zero_pow (by decide)]
      · right
        have hfin : Finite F16 := Finite.of_equiv _ nibbleToF16
        let : Fintype F16 := Fintype.ofFinite F16
        have hcard : Fintype.card F16 = 16 := by
          rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
            Nat.card_zmod, finrank_f16]
          decide
        have hpow := FiniteField.pow_card_sub_one_eq_one a ha0
        rwa [hcard] at hpow
    rcases ha_pow with h0 | h1
    · rw [h0, map_zero] at hpow15
      have h255 := z256_pow_255
      have h255' : (z256 ^ 15) ^ 17 = 1 := by
        rw [← pow_mul]
        exact h255
      rw [hpow15, zero_pow (by decide)] at h255'
      exact zero_ne_one h255'
    · rw [h1, map_one] at hpow15
      have hdvd : orderOf z256 ∣ 15 := orderOf_dvd_of_pow_eq_one hpow15
      rw [orderOf_z256] at hdvd
      revert hdvd
      decide
  have hc0 : c 0 = 0 := by
    rw [hc1, map_zero, zero_mul, add_zero] at hc
    exact (RingHom.injective (algebraMap F16 F256)) (hc.trans (map_zero _).symm)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- The $\mathbb{F}_{16}$-basis `![1, z256]` of $\mathbb{F}_{256}$. -/
noncomputable def basisF16F256 : Module.Basis (Fin 2) F16 F256 :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_one_z256
    (by rw [Fintype.card_fin, finrank_f16_f256])

/-- Embedded evaluation points `embedF16F256 ∘ alphaGoodF16` in $\mathbb{F}_{256}$. -/
noncomputable def alphaGoodF256 : Fin 5 → F256 :=
  embedF16F256 ∘ alphaGoodF16

/-- Lifted $\mathbb{F}_2$-linear trace repair scheme `Fin 8 → F256[X]` for $\mathrm{RS}(5, 3)$
over `alphaGoodF256`, obtained by lifting `polyGoodF16` along `basisF16F256`. -/
noncomputable def polyGoodF256 : Fin 8 → F256[X] :=
  let β : Module.Basis (Fin (Module.finrank F16 F256)) F16 F256 :=
    basisF16F256.reindex (finCongr finrank_f16_f256.symm)
  let g : Fin (Module.finrank (ZMod 2) F16) → F16[X] :=
    polyGoodF16 ∘ finCongr finrank_f16
  liftFamily β g ∘ finCongr (by rw [finrank_f16, finrank_f16_f256])

/-- **Lifted repair bandwidth over $\mathbb{F}_{256}$**: `polyGoodF256` is an
$\mathbb{F}_2$-linear polynomial trace repair scheme for $\mathrm{RS}(5, 3)$ over `alphaGoodF256`
with repair bandwidth `18` bits (compared to `24` bits for naive repair). -/
theorem polyRepairBandwidth_polyGoodF256 :
    Function.Injective alphaGoodF256 ∧
      InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaGoodF256 3 0 polyGoodF256 ∧
      InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF256 0 polyGoodF256 = 18 ∧
      InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF256 0
        (InformationTheory.naivePolyRepair alphaGoodF256 0 {1, 2, 3}
          (Module.finBasisOfFinrankEq (ZMod 2) F256 finrank_f256)) = 24 := by
  have hinj : Function.Injective alphaGoodF256 :=
    (RingHom.injective embedF16F256).comp injective_alphaGoodF16
  let e2 : Fin 2 ≃ Fin (Module.finrank F16 F256) := finCongr finrank_f16_f256.symm
  let e4 : Fin (Module.finrank (ZMod 2) F16) ≃ Fin 4 := finCongr finrank_f16
  let e8 : Fin 8 ≃ Fin (Module.finrank (ZMod 2) F16 * Module.finrank F16 F256) :=
    finCongr (by rw [finrank_f16, finrank_f16_f256])
  let β : Module.Basis (Fin (Module.finrank F16 F256)) F16 F256 := basisF16F256.reindex e2
  let g : Fin (Module.finrank (ZMod 2) F16) → F16[X] := polyGoodF16 ∘ e4
  have hg : InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaGoodF16 3 0 g := by
    have hbase := isPolyTraceRepairScheme_polyGoodF16
    have hrange : (Set.range fun i ↦ (g i).eval (alphaGoodF16 0)) =
        (Set.range fun i ↦ (polyGoodF16 i).eval (alphaGoodF16 0)) :=
      e4.surjective.range_comp (fun i ↦ (polyGoodF16 i).eval (alphaGoodF16 0))
    refine ⟨fun i ↦ hbase.1 (e4 i), (linearIndependent_equiv e4).mpr hbase.2.1, ?_⟩
    rw [hrange]
    exact hbase.2.2
  have hbw_g : InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF16 0 g = 9 := by
    rw [InformationTheory.polyRepairBandwidth_def]
    have hsum : ∀ j ∈ Finset.univ.erase (0 : Fin 5),
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i ↦ (g i).eval (alphaGoodF16 j))) =
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i ↦ (polyGoodF16 i).eval (alphaGoodF16 j))) := by
      intro j _
      change Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2)
          (Set.range ((fun i ↦ (polyGoodF16 i).eval (alphaGoodF16 j)) ∘ e4))) =
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i ↦ (polyGoodF16 i).eval (alphaGoodF16 j)))
      rw [e4.surjective.range_comp (fun i ↦ (polyGoodF16 i).eval (alphaGoodF16 j))]
    rw [Finset.sum_congr rfl hsum]
    exact polyRepairBandwidth_polyGoodF16
  obtain ⟨hlift_scheme, hlift_bw⟩ :=
    lifting_polyTraceRepairScheme β alphaGoodF16 3 0 g hg
  have hrange8 : ∀ j : Fin 5,
      (Set.range fun p : Fin 8 ↦ (polyGoodF256 p).eval (alphaGoodF256 j)) =
      (Set.range fun p ↦ (liftFamily β g p).eval (alphaGoodF256 j)) := fun j ↦
    e8.surjective.range_comp (fun p ↦ (liftFamily β g p).eval (alphaGoodF256 j))
  have hscheme256 :
      InformationTheory.IsPolyTraceRepairScheme (ZMod 2) alphaGoodF256 3 0 polyGoodF256 := by
    refine ⟨fun p ↦ hlift_scheme.1 (e8 p),
      (linearIndependent_equiv e8).mpr hlift_scheme.2.1, ?_⟩
    rw [hrange8 0]
    exact hlift_scheme.2.2
  have hbw256 :
      InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF256 0 polyGoodF256 = 18 := by
    rw [InformationTheory.polyRepairBandwidth_def]
    have hsum : ∀ j ∈ Finset.univ.erase (0 : Fin 5),
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun p : Fin 8 ↦
            (polyGoodF256 p).eval (alphaGoodF256 j))) =
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun p ↦
            (liftFamily β g p).eval (alphaGoodF256 j))) := by
      intro j _
      rw [hrange8 j]
    rw [Finset.sum_congr rfl hsum, ← InformationTheory.polyRepairBandwidth_def]
    change InformationTheory.polyRepairBandwidth (ZMod 2) (algebraMap F16 F256 ∘ alphaGoodF16) 0
      (liftFamily β g) = 18
    rw [hlift_bw, finrank_f16_f256, hbw_g]
  have hnaive :
      InformationTheory.polyRepairBandwidth (ZMod 2) alphaGoodF256 0
        (InformationTheory.naivePolyRepair alphaGoodF256 0 {1, 2, 3}
          (Module.finBasisOfFinrankEq (ZMod 2) F256 finrank_f256)) = 24 := by
    rw [InformationTheory.polyRepairBandwidth_naivePolyRepair (k := 3) hinj
      (by decide) (by decide)]
  exact ⟨hinj, hscheme256, hbw256, hnaive⟩

end LiftingToF256

end Papers.arxiv_2205_11015
