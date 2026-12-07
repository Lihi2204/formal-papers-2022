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

public import Papers.lipics_itcs_2022_38.ModCircuits
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Collapse
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.lipics_itcs_2022_38.ExtProgramOps
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Mobius
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Restrict
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.Data.Polynomial.ModulusAmplifier
import CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized `ACC⁰` to `SYM ∘ AND` Collapse, Hypothesis 7, and Theorem 8

This module formalizes:

1. **Linearized modular-layer collapse** (Chen–Papakonstantinou): replacing the multiplicative
   fan-in blowup `F ↦ F²` in Beigel–Tarui's `SymAnd.collapseStep` with linear fan-in growth
   `F ↦ O(B · p · D · F)` via finite-field linearization of conjunctions of `MOD_p` gates,
   yielding a `SYM ∘ AND` circuit of size `2 ^ (C · (m + 1) · (log₂(n + s) + 2)) ^ (O(r · d))`
   for every depth-`d`, size-`s` `ACC⁰[m]` circuit where `m` has `r` distinct prime factors.
2. **Hypothesis 7** (`SymAndHypothesis`): the `SYM ∘ AND` Hypothesis for bounded-depth linear-size,
   linear-fan-in `TC⁰` circuits.
3. **Theorem 8** (`theorem8_near_optimality`): conditional near-optimality of `exp(n ^ (α / (r d)))`
   size bounds for depth-`d` `ACC⁰[m]` circuits computing `MAJORITY`, assuming `SymAndHypothesis`.
-/

public section

namespace Papers.lipics_itcs_2022_38

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean BitString Polynomial

/-! ### Part 1: Linearized Collapse of `ModPolyLayer` Towers -/

section LinearizedCollapse

variable {T : Type*} [DecidableEq T]

/-- Finite-field linearization identity over `ℤ` for a prime `p` and a finite set `U`:
if `U` is nonempty and `#U ≤ F`, then
`(p - 1) * p ^ F * 1[∀ t ∈ U, p ∣ z t] =`
`(p - 1) * p ^ F - p ^ (F + 1 - #U) * ∑ c : U → Fin p, 1[p ∤ ∑ t, c t * z t]`. -/
private lemma prime_linearization_indicator {p F : ℕ} (hp : p.Prime)
    {U : Finset T} (hU_ne : U.Nonempty) (hUF : #U ≤ F) (z : T → ℤ) :
    ((p - 1) * p ^ F : ℤ) * (if ∀ t ∈ U, (p : ℤ) ∣ z t then 1 else 0) =
      ((p - 1) * p ^ F : ℤ) -
        (p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin p,
            if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  split_ifs with hall
  · rw [mul_one]
    have hzero : ∑ c : U → Fin p,
        (if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have hdvd : (p : ℤ) ∣ ∑ t : U, ((c t).val : ℤ) * z t.1 :=
        Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (hall t.1 t.2) _
      have hmod : (∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd hdvd
      simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [hzero, mul_zero, sub_zero]
  · rw [mul_zero]
    push Not at hall
    obtain ⟨t₀, ht₀U, ht₀ndvd⟩ := hall
    let t₀' : U := ⟨t₀, ht₀U⟩
    have hcount : (∑ c : U → Fin p,
        if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) =
        ((p - 1 : ℕ) : ℤ) * (p ^ (#U - 1) : ℤ) := by
      have hz0 : (z t₀ : ZMod p) ≠ 0 := by
        rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      let rest := {t : U // t ≠ t₀'} → Fin p
      let proj : (U → Fin p) → rest := fun c t => c t.1
      rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ => mem_univ _)]
      have hfib : ∀ c' : rest,
          ∑ c ∈ univ with proj c = c',
            (if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) =
          ((p - 1 : ℕ) : ℤ) := by
        intro c'
        let S₀ : ZMod p := ∑ t : {t : U // t ≠ t₀'}, ((c' t).val : ZMod p) * (z t.1.1 : ZMod p)
        have hbij : ∑ c ∈ univ with proj c = c',
            (if ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) then (1 : ℤ) else 0) =
            ∑ x : ZMod p, if x * (z t₀ : ZMod p) + S₀ ≠ 0 then (1 : ℤ) else 0 := by
          refine Finset.sum_bij (fun c _ => ((c t₀').val : ZMod p)) (fun _ _ => mem_univ _)
            (fun c₁ hc₁ c₂ hc₂ h0 => ?_)
            (fun x _ => ⟨fun t => if h : t = t₀' then ⟨x.val, ZMod.val_lt x⟩ else c' ⟨t, h⟩,
              ?_, by simp⟩)
            (fun c hc => ?_)
          · funext t
            by_cases ht : t = t₀'
            · subst ht
              ext
              have := congrArg ZMod.val h0
              rwa [ZMod.val_natCast_of_lt (c₁ t₀').isLt,
                ZMod.val_natCast_of_lt (c₂ t₀').isLt] at this
            · exact (congrFun (mem_filter.1 hc₁).2 ⟨t, ht⟩).trans
                (congrFun (mem_filter.1 hc₂).2 ⟨t, ht⟩).symm
          · simp only [mem_filter, mem_univ, true_and]
            funext t; simp [proj, t.2]
          · have hproj : proj c = c' := (mem_filter.1 hc).2
            have hiff : ((∑ t : U, ((c t).val : ℤ) * z t.1) % (p : ℤ) ≠ 0) ↔
                ((c t₀').val : ZMod p) * (z t₀ : ZMod p) + S₀ ≠ 0 := by
              rw [ne_eq, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              refine not_congr (iff_of_eq (congrArg (· = 0) ?_))
              rw [Int.cast_sum, ← Finset.add_sum_erase univ _ (mem_univ t₀')]
              simp only [Int.cast_mul, Int.cast_natCast, t₀']
              congr 1
              rw [Finset.sum_subtype (p := fun t => t ≠ t₀') (univ.erase t₀') (fun t => by simp)]
              refine Finset.sum_congr rfl fun t _ => ?_
              have : c t.1 = c' t := congrFun hproj t
              rw [this]
            simp only [hiff]
        rw [hbij]
        let f : ZMod p ≃ ZMod p :=
          { toFun := fun x => x * (z t₀ : ZMod p) + S₀
            invFun := fun y => (y - S₀) * (z t₀ : ZMod p)⁻¹
            left_inv := fun x => by simp [mul_assoc, mul_inv_cancel₀ hz0]
            right_inv := fun y => by simp [mul_assoc, inv_mul_cancel₀ hz0] }
        change ∑ x : ZMod p, (if f x ≠ 0 then (1 : ℤ) else 0) = _
        rw [Equiv.sum_comp f (fun y : ZMod p => if y ≠ 0 then (1 : ℤ) else 0)]
        rw [Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _),
          Finset.card_univ, ZMod.card]
      have hcard_rest : Fintype.card rest = p ^ (#U - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_subtype_eq]
      simp only [hfib, Finset.sum_const, Finset.card_univ, hcard_rest, nsmul_eq_mul, Nat.cast_pow]
      ring
    rw [hcount]
    have hUpos : 1 ≤ #U := Finset.card_pos.2 hU_ne
    have hexp : (F + 1 - #U) + (#U - 1) = F := by omega
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp.one_lt.le
    rw [hp_sub]
    calc (0 : ℤ) = ((p : ℤ) - 1) * (p : ℤ) ^ F - ((p : ℤ) - 1) * (p : ℤ) ^ F := by ring
      _ = ((p : ℤ) - 1) * (p : ℤ) ^ F -
            (p : ℤ) ^ (F + 1 - #U) * (((p : ℤ) - 1) * (p : ℤ) ^ (#U - 1)) := by
          rw [← mul_left_comm, ← pow_add, hexp]

/-- Linearized modulus-amplified count of `C` after a single prime `ModPolyLayer L`!
Unlike `SymAnd.amplifiedCount`, this applies `parityAmplifier k` ONLY to single linear combinations
of slot polynomials (never multiplying `F` amplified gates together), so its polynomial degree is
at most `(2 * k - 1) * ((L.p - 1) * D)` with NO factor of `F`! -/
@[expose] noncomputable def linearizedAmplifiedCount (C : SymAnd T) (L : ModPolyLayer T)
    (F k : ℕ) (v : T → Bool) : ℤ :=
  (C.gates.map fun S =>
    ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) *
      if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
      else ((L.p - 1) * L.p ^ F : ℤ) -
        (L.p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin L.p,
            (1 - (parityAmplifier k).eval
              ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1)))).sum

/-- **Key degree bound**: `linearizedAmplifiedCount C L F k` has degree at most
`(2 * k - 1) * ((L.p - 1) * D)` — INDEPENDENT of `F`! -/
theorem linearizedAmplifiedCount_mem_lowDegree (C : SymAnd T) (L : ModPolyLayer T) {D : ℕ}
    (hq : ∀ t, L.q t ∈ lowDegree ℤ T D) (F k : ℕ) :
    linearizedAmplifiedCount C L F k ∈ lowDegree ℤ T ((2 * k - 1) * ((L.p - 1) * D)) := by
  unfold linearizedAmplifiedCount
  refine Multiset.induction_on C.gates (Submodule.zero_mem _) fun S G ih => ?_
  simp only [Multiset.map_cons, Multiset.sum_cons]
  refine Submodule.add_mem _ ?_ ih
  have hsum : (fun v => ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) *
      if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
      else ((L.p - 1) * L.p ^ F : ℤ) -
        (L.p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin L.p,
            (1 - (parityAmplifier k).eval
              ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1)))) =
      ∑ U ∈ S.powerset, fun v => ((-1 : ℤ) ^ #U) *
      if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
      else ((L.p - 1) * L.p ^ F : ℤ) -
        (L.p ^ (F + 1 - #U) : ℤ) *
          ∑ c : U → Fin L.p,
            (1 - (parityAmplifier k).eval
              ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1))) := by
    funext v; simp
  rw [hsum]
  refine Submodule.sum_mem _ fun U _ => ?_
  refine Submodule.smul_mem _ ((-1 : ℤ) ^ #U) ?_
  by_cases hU : U = ∅
  · simp only [hU, ↓reduceIte]
    exact const_mem_lowDegree (R := ℤ) _ _
  · simp only [hU, ↓reduceIte]
    refine Submodule.sub_mem _ (const_mem_lowDegree (R := ℤ) _ _) ?_
    refine Submodule.smul_mem _ (L.p ^ (F + 1 - #U) : ℤ) ?_
    have hsum_c : (fun v => ∑ c : U → Fin L.p,
        (1 - (parityAmplifier k).eval
          ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1)))) =
        ∑ c : U → Fin L.p, fun v =>
          (1 - (parityAmplifier k).eval
            ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ^ (L.p - 1))) := by
      funext v; simp
    rw [hsum_c]
    refine Submodule.sum_mem _ fun c _ => ?_
    refine one_sub_mem_lowDegree (polynomial_eval_mem_lowDegree ?_ (natDegree_parityAmplifier_le k))
    have hlin : (fun v => ∑ t : U, ((c t).val : ℤ) * L.q t.1 v) ∈ lowDegree ℤ T D := by
      have hlin_eq : (fun v => ∑ t : U, ((c t).val : ℤ) * L.q t.1 v) =
          ∑ t : U, fun v => ((c t).val : ℤ) * L.q t.1 v := by funext v; simp
      rw [hlin_eq]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hq t.1)
    exact pow_mem_lowDegree hlin (L.p - 1)

/-- **Correctness modulo `p ^ k`**: `linearizedAmplifiedCount C L F k v` is congruent modulo `p ^ k`
to `(p - 1) * p ^ F * C.count (L.step v)` whenever `C.fanIn ≤ F` and `L.p` is prime. -/
theorem linearizedAmplifiedCount_modEq (C : SymAnd T) (L : ModPolyLayer T) (hp : L.p.Prime)
    {F : ℕ} (hF : C.fanIn ≤ F) (k : ℕ) (v : T → Bool) :
    linearizedAmplifiedCount C L F k v ≡
      (((L.p - 1) * L.p ^ F * C.count (L.step v) : ℕ) : ℤ) [ZMOD ((L.p ^ k : ℕ) : ℤ)] := by
  rw [Nat.cast_mul, C.natCast_count_eq_sum (R := ℤ), ← ZMod.intCast_eq_intCast_iff]
  simp only [linearizedAmplifiedCount, Int.cast_multiset_sum, Multiset.map_map, Function.comp_def,
    Int.cast_mul]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun S hS => ?_)
  have hSF : #S ≤ F := (C.card_le_fanIn hS).trans hF
  have hincl : (((L.p - 1) * L.p ^ F : ℕ) : ℤ) * monomial ℤ S (L.step v) =
      ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) *
        if U = ∅ then ((L.p - 1) * L.p ^ F : ℤ)
        else ((L.p - 1) * L.p ^ F : ℤ) -
          (L.p ^ (F + 1 - #U) : ℤ) *
            ∑ c : U → Fin L.p,
              if ((∑ t : U, ((c t).val : ℤ) * L.q t.1 v) % (L.p : ℤ) ≠ 0) then (1 : ℤ) else 0 := by
    have hmon : monomial ℤ S (L.step v) =
        ∑ U ∈ S.powerset, ((-1 : ℤ) ^ #U) * (if ∀ t ∈ U, (L.p : ℤ) ∣ L.q t v then 1 else 0) := by
      have hprod : monomial ℤ S (L.step v) =
          ∏ t ∈ S, (1 - (if (L.p : ℤ) ∣ L.q t v then (1 : ℤ) else 0)) := by
        rw [BitString.monomial]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [ModPolyLayer.step, bitVal, Int.dvd_iff_emod_eq_zero]
        by_cases h : L.q t v % (L.p : ℤ) = 0 <;> simp [h]
      rw [hprod, Finset.prod_sub]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hprodU : ∏ t ∈ U, (if (L.p : ℤ) ∣ L.q t v then (1 : ℤ) else 0) =
          if ∀ t ∈ U, (L.p : ℤ) ∣ L.q t v then 1 else 0 := by
        split_ifs with h
        · exact Finset.prod_eq_one fun t ht => by simp [h t ht]
        · push Not at h; obtain ⟨t, ht, hnt⟩ := h
          exact Finset.prod_eq_zero ht (by simp [hnt])
      rw [Finset.prod_const_one, mul_one, hprodU]
    rw [hmon, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUF : #U ≤ F := (Finset.card_le_card (mem_powerset.1 hU)).trans hSF
    have hp_cast : (((L.p - 1) * L.p ^ F : ℕ) : ℤ) = ((L.p - 1) * L.p ^ F : ℤ) := by
      push_cast [Nat.cast_sub hp.one_lt.le]; rfl
    rw [hp_cast, mul_left_comm]
    congr 1
    by_cases hUe : U = ∅
    · subst hUe; simp
    · simp only [hUe, ↓reduceIte]
      exact prime_linearization_indicator hp (Finset.nonempty_iff_ne_empty.2 hUe) hUF
        (fun t => L.q t v)
  rw [← Int.cast_mul, hincl, Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [Int.cast_mul]
  congr 1
  by_cases hUe : U = ∅
  · simp [hUe]
  · simp only [hUe, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    have hmod := Polynomial.one_sub_parityAmplifier_eval_pow_modEq hp k
      (∑ t : U, ((c t).val : ℤ) * L.q t.1 v)
    rw [← Nat.cast_pow] at hmod
    rw [← Int.cast_sub]
    exact (ZMod.intCast_eq_intCast_iff _ _ (L.p ^ k)).2 hmod

/-- **One linearized collapse step**: collapses a single prime `ModPolyLayer L` into a `SymAnd`
circuit with NO multiplicative blowup by `C.fanIn` in the degree! -/
@[expose] noncomputable def linearizedCollapseStep [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (F k D : ℕ) : SymAnd T :=
  SymAnd.ofLowDegree ((2 * k - 1) * ((L.p - 1) * D)) (L.p ^ k)
    (linearizedAmplifiedCount C L F k) (fun z => C.out (z / ((L.p - 1) * L.p ^ F)))

theorem eval_linearizedCollapseStep [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (hp : L.p.Prime) {F D k : ℕ} (hF : C.fanIn ≤ F)
    (hq : ∀ t, L.q t ∈ lowDegree ℤ T D) (hk : (L.p - 1) * L.p ^ F * C.size < L.p ^ k)
    (v : T → Bool) :
    (linearizedCollapseStep C L F k D).eval v = C.eval (L.step v) := by
  rw [linearizedCollapseStep,
    SymAnd.eval_ofLowDegree (linearizedAmplifiedCount_mem_lowDegree C L hq F k) (pow_pos hp.pos k)]
  have h1 : linearizedAmplifiedCount C L F k v % ((L.p ^ k : ℕ) : ℤ) =
      (((L.p - 1) * L.p ^ F * C.count (L.step v) : ℕ) : ℤ) % ((L.p ^ k : ℕ) : ℤ) :=
    linearizedAmplifiedCount_modEq C L hp hF k v
  have hlt : (L.p - 1) * L.p ^ F * C.count (L.step v) < L.p ^ k :=
    (Nat.mul_le_mul_left _ (C.count_le_size _)).trans_lt hk
  rw [h1, ← Int.natCast_mod, Nat.mod_eq_of_lt hlt, Int.toNat_natCast]
  have hpos : 0 < (L.p - 1) * L.p ^ F :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos F)
  rw [Nat.mul_div_cancel_left _ hpos]
  rfl

theorem fanIn_linearizedCollapseStep_le [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (F k D : ℕ) :
    (linearizedCollapseStep C L F k D).fanIn ≤ (2 * k - 1) * ((L.p - 1) * D) :=
  SymAnd.fanIn_ofLowDegree_le _ _ _ _

theorem size_linearizedCollapseStep_le [Fintype T] (C : SymAnd T)
    (L : ModPolyLayer T) (hp : 0 < L.p) (F k D : ℕ) :
    (linearizedCollapseStep C L F k D).size ≤
      L.p ^ k * (Fintype.card T + 1) ^ ((2 * k - 1) * ((L.p - 1) * D)) :=
  SymAnd.size_ofLowDegree_le _ (pow_pos hp k) _ _

end LinearizedCollapse

section LinearizedCollapseRun

variable {T : Type*}

/-- **Linearized collapse of a tower of modular layers**: each layer multiplies the parameter
`M = log₂(size) + fanIn + 2` by at most `12 * B * P * D`, yielding a SINGLE-EXPONENTIAL
fan-in `(12 * B * P * D) ^ Ls.length * M₀` instead of double-exponential growth. -/
theorem exists_linearized_collapseRun [Fintype T] (C : SymAnd T) (Ls : List (ModPolyLayer T))
    {B P D M₀ : ℕ} (hB : 1 ≤ B) (hP : 2 ≤ P) (hD : 1 ≤ D)
    (hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ P ∧ ∀ t, L.q t ∈ lowDegree ℤ T D)
    (hT : Fintype.card T + 1 ≤ 2 ^ B) (hPB : P ≤ 2 ^ B)
    (hF : C.fanIn ≤ M₀) (hS : C.size ≤ 2 ^ M₀) (hM₀ : 1 ≤ M₀) :
    ∃ C' : SymAnd T,
      (∀ v, C'.eval v = C.eval (ModPolyLayer.run Ls v)) ∧
      C'.fanIn ≤ (12 * B * P * D) ^ Ls.length * M₀ ∧
      C'.size ≤ 2 ^ ((12 * B * P * D) ^ Ls.length * M₀) := by
  classical
  induction Ls generalizing C M₀ with
  | nil =>
    exact ⟨C, fun _ => rfl, by simpa using hF, by simpa using hS⟩
  | cons L Ls ih =>
    obtain ⟨hp, hpP, hq⟩ := hLs L List.mem_cons_self
    set k := 2 * M₀ + 2
    have hk : (L.p - 1) * L.p ^ M₀ * C.size < L.p ^ k := by
      have hp_sub : L.p - 1 < L.p := Nat.sub_lt hp.pos Nat.one_pos
      calc (L.p - 1) * L.p ^ M₀ * C.size
          < L.p * L.p ^ M₀ * (C.size + 1) := by
            have h1 : (L.p - 1) * L.p ^ M₀ < L.p * L.p ^ M₀ :=
              Nat.mul_lt_mul_of_pos_right hp_sub (pow_pos hp.pos M₀)
            calc (L.p - 1) * L.p ^ M₀ * C.size
                ≤ (L.p - 1) * L.p ^ M₀ * (C.size + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
              _ < L.p * L.p ^ M₀ * (C.size + 1) :=
                  Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos _)
        _ ≤ L.p * L.p ^ M₀ * (2 ^ M₀ + 1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hS 1)
        _ ≤ L.p * L.p ^ M₀ * (2 ^ (M₀ + 1)) := by
            have : 2 ^ M₀ + 1 ≤ 2 ^ (M₀ + 1) := by
              rw [pow_succ]; have := Nat.one_le_two_pow (n := M₀); omega
            exact Nat.mul_le_mul_left _ this
        _ ≤ L.p * L.p ^ M₀ * (L.p ^ (M₀ + 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le _)
        _ = L.p ^ k := by rw [← pow_succ', ← pow_add]; congr 1; omega
    set C₁ := linearizedCollapseStep C L M₀ k D
    set M₁ := 12 * B * P * D * M₀
    have hM₁_pos : 1 ≤ M₁ := by
      have h12B : 1 ≤ 12 * B := by omega
      have hPD : 1 ≤ P * D := Nat.mul_pos (by omega) hD
      have h1 : 1 ≤ (12 * B) * (P * D) := Nat.mul_pos h12B hPD
      have h2 : (12 * B) * (P * D) * M₀ = M₁ := by ring
      rw [← h2]; exact Nat.mul_pos h1 hM₀
    have hdeg_le : (2 * k - 1) * ((L.p - 1) * D) ≤ 8 * P * D * M₀ := by
      have hk1 : 2 * k - 1 ≤ 8 * M₀ := by omega
      calc (2 * k - 1) * ((L.p - 1) * D)
          ≤ (8 * M₀) * (P * D) := Nat.mul_le_mul hk1 (Nat.mul_le_mul_right D (by omega))
        _ = 8 * P * D * M₀ := by ring
    have hF₁ : C₁.fanIn ≤ M₁ := by
      refine (fanIn_linearizedCollapseStep_le C L M₀ k D).trans (hdeg_le.trans ?_)
      have h8 : 8 ≤ 12 * B := by omega
      have h1 : 8 * (P * D * M₀) ≤ (12 * B) * (P * D * M₀) := Nat.mul_le_mul_right _ h8
      calc 8 * P * D * M₀ = 8 * (P * D * M₀) := by ring
        _ ≤ (12 * B) * (P * D * M₀) := h1
        _ = M₁ := by ring
    have hS₁ : C₁.size ≤ 2 ^ M₁ := by
      refine (size_linearizedCollapseStep_le C L hp.pos M₀ k D).trans ?_
      have hp2B : L.p ≤ 2 ^ B := hpP.trans hPB
      have h1 : L.p ^ k * (Fintype.card T + 1) ^ ((2 * k - 1) * ((L.p - 1) * D)) ≤
          (2 ^ B) ^ k * (2 ^ B) ^ (8 * P * D * M₀) := by
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hp2B k)
          ((Nat.pow_le_pow_left hT _).trans (Nat.pow_le_pow_right (Nat.one_le_two_pow) hdeg_le))
      refine h1.trans ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have hk_le : k ≤ 4 * M₀ := by omega
      have hBk : B * k ≤ 4 * B * M₀ := by
        calc B * k ≤ B * (4 * M₀) := Nat.mul_le_mul_left B hk_le
          _ = 4 * B * M₀ := by ring
      have hPD : 1 ≤ P * D := Nat.mul_pos (by omega) hD
      have h2 : 4 * B * M₀ ≤ 4 * B * P * D * M₀ := by
        calc 4 * B * M₀ = (4 * B * M₀) * 1 := (mul_one _).symm
          _ ≤ (4 * B * M₀) * (P * D) := Nat.mul_le_mul_left _ hPD
          _ = 4 * B * P * D * M₀ := by ring
      have h3 : B * (8 * P * D * M₀) = 8 * B * P * D * M₀ := by ring
      have h4 : 4 * B * P * D * M₀ + 8 * B * P * D * M₀ = M₁ := by ring
      omega
    obtain ⟨C', hC'eval, hC'F, hC'S⟩ := ih C₁ (fun L' hL' => hLs L' (List.mem_cons_of_mem L hL'))
      hF₁ hS₁ hM₁_pos
    have hpow : (12 * B * P * D) ^ Ls.length * M₁ =
        (12 * B * P * D) ^ (L :: Ls).length * M₀ := by
      rw [List.length_cons, pow_succ]
      simp only [M₁]; ring
    refine ⟨C', fun v => ?_, hC'F.trans_eq hpow, hC'S.trans_eq (by rw [hpow])⟩
    rw [hC'eval, ModPolyLayer.run_cons, eval_linearizedCollapseStep C L hp hF hq hk]

/-! ### Part 2: Chen–Papakonstantinou `ACC⁰[m]`-to-`SYM ∘ AND` Reduction -/

/-- Prime-factor-only version of `ACC0ToSymAnd.macroS`: uses ONLY the `r = m.primeFactors.card`
prime factors of `m` (plus one `MOD_2` combine layer), giving `r + 1` layers per circuit depth
instead of `m + 2`. -/
@[expose] noncomputable def macroSFactors {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) : List (ACC0ToSymAnd.SLayer (ACC0ToSymAnd.Seed ℓ) (ACC0ToSymAnd.Slot n g m)) :=
  ⟨2, fun r => ACC0ToSymAnd.combineQ P r⟩ ::
    m.primeFactors.toList.map fun p₀ => ⟨p₀, fun _ => ACC0ToSymAnd.digitQ P p₀⟩

/-- `d` rounds of `macroSFactors`. -/
@[expose] noncomputable def towerSFactors {n g : ℕ} (P : Program Unbounded.extSignature n g)
    (m ℓ : ℕ) : ℕ → List (ACC0ToSymAnd.SLayer (ACC0ToSymAnd.Seed ℓ) (ACC0ToSymAnd.Slot n g m))
  | 0 => []
  | d + 1 => macroSFactors P m ℓ ++ towerSFactors P m ℓ d

private lemma length_towerSFactors {n g : ℕ} (P : Program Unbounded.extSignature n g) (m ℓ d : ℕ) :
    (towerSFactors P m ℓ d).length = d * (m.primeFactors.card + 1) := by
  induction d with
  | zero => simp [towerSFactors]
  | succ d ih =>
    simp only [towerSFactors, List.length_append, macroSFactors, List.length_cons, List.length_map,
      Finset.length_toList, ih]
    ring

private lemma decide_bitVal_emod_aux {p : ℕ} (hp : 1 < p) (b : Bool) :
    decide (bitVal ℤ b % (p : ℤ) ≠ 0) = b := by
  cases b <;> simp only [bitVal]
  · simp
  · simp [Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hp : (1 : ℤ) < p)]

private lemma run_digitQ_eq_iff {n g m : ℕ} (P : Program Unbounded.extSignature n g)
    (ps : List ℕ) (hps : ∀ p ∈ ps, 1 < p) (u : ACC0ToSymAnd.Slot n g m → Bool) :
    (∀ w, ModPolyLayer.run (ps.map fun p₀ =>
        (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u
        (.inl w) = u (.inl w)) ∧
    (∀ k pi,
      ModPolyLayer.run (ps.map fun p₀ =>
          (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u
          (.inr (k, pi)) =
        if (pi.1 : ℕ) ∈ ps ∧ pi ∈ ACC0ToSymAnd.rel m then
          decide (ACC0ToSymAnd.digitPoly (P.lines k) ((pi.1 : ℕ) ^ (pi.2 : ℕ)) u %
            ((pi.1 : ℕ) : ℤ) ≠ 0)
        else u (.inr (k, pi))) := by
  induction ps with
  | nil => simp
  | cons p₀ ps ih =>
    obtain ⟨ihw, iha⟩ := ih fun p hp => hps p (List.mem_cons_of_mem p₀ hp)
    have hp₀ : 1 < p₀ := hps p₀ List.mem_cons_self
    refine ⟨fun w => ?_, fun k pi => ?_⟩
    · simp only [List.map_cons, ModPolyLayer.run_cons, ModPolyLayer.step, ACC0ToSymAnd.digitQ,
        decide_bitVal_emod_aux hp₀, ihw]
    · simp only [List.map_cons, ModPolyLayer.run_cons, ModPolyLayer.step, ACC0ToSymAnd.digitQ,
        List.mem_cons]
      by_cases hpi : (pi.1 : ℕ) = p₀ ∧ pi ∈ ACC0ToSymAnd.rel m
      · rcases hpi with ⟨hp1, hrel⟩
        simp only [hp1, hrel, and_self, ↓reduceIte, true_or]
        have heq : ACC0ToSymAnd.digitPoly (P.lines k) (p₀ ^ (pi.2 : ℕ))
            (ModPolyLayer.run (ps.map fun p =>
              (⟨p, ACC0ToSymAnd.digitQ P p⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u) =
            ACC0ToSymAnd.digitPoly (P.lines k) (p₀ ^ (pi.2 : ℕ)) u := by
          simp only [ACC0ToSymAnd.digitPoly, BitString.monomial, ihw]
        rw [heq]
      · simp only [hpi, ↓reduceIte, decide_bitVal_emod_aux hp₀, iha]
        by_cases hrel : pi ∈ ACC0ToSymAnd.rel m
        · have hne : (pi.1 : ℕ) ≠ p₀ := fun h => hpi ⟨h, hrel⟩
          simp [hne, hrel]
        · simp [hrel]

private lemma run_macroSFactors_eq_macroS {n g ℓ : ℕ} (P : Program Unbounded.extSignature n g)
    {m : ℕ} (hm : 0 < m) (r : ACC0ToSymAnd.Seed ℓ) (u : ACC0ToSymAnd.Slot n g m → Bool) :
    ModPolyLayer.run ((macroSFactors P m ℓ).map fun L => L.atSeed r) u =
      ModPolyLayer.run ((ACC0ToSymAnd.macroS P m ℓ).map fun L => L.atSeed r) u := by
  have hps1 : ∀ p ∈ m.primeFactors.toList, 1 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_toList.1 hp)).one_lt
  have hps2 : ∀ p ∈ ACC0ToSymAnd.primes m, 1 < p := fun p hp =>
    (ACC0ToSymAnd.mem_primes.1 hp).2.one_lt
  have h1 := run_digitQ_eq_iff P m.primeFactors.toList hps1 u
  have h2 := run_digitQ_eq_iff P (ACC0ToSymAnd.primes m) hps2 u
  have hdig_eq :
      ModPolyLayer.run (m.primeFactors.toList.map fun p₀ =>
        (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u =
      ModPolyLayer.run ((ACC0ToSymAnd.primes m).map fun p₀ =>
        (⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ : ModPolyLayer (ACC0ToSymAnd.Slot n g m))) u := by
    funext s
    cases s with
    | inl w => rw [h1.1 w, h2.1 w]
    | inr kp =>
      rcases kp with ⟨k, pi⟩
      rw [h1.2 k pi, h2.2 k pi]
      by_cases hrel : pi ∈ ACC0ToSymAnd.rel m
      · have hp_pr : (pi.1 : ℕ).Prime := (ACC0ToSymAnd.mem_rel.1 hrel).1
        have hp_dvd : (pi.1 : ℕ) ∣ m :=
          (dvd_pow_self _ (Nat.succ_ne_zero _)).trans (ACC0ToSymAnd.mem_rel.1 hrel).2
        have hmem1 : (pi.1 : ℕ) ∈ m.primeFactors.toList :=
          Finset.mem_toList.2 (Nat.mem_primeFactors.2 ⟨hp_pr, hp_dvd, hm.ne'⟩)
        have hmem2 : (pi.1 : ℕ) ∈ ACC0ToSymAnd.primes m :=
          ACC0ToSymAnd.mem_primes.2 ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm hp_dvd), hp_pr⟩
        simp [hrel, hmem1, hmem2]
      · simp [hrel]
  have hmap1 : (macroSFactors P m ℓ).map (fun L => L.atSeed r) =
      ⟨2, ACC0ToSymAnd.combineQ P r⟩ ::
        m.primeFactors.toList.map fun p₀ => ⟨p₀, ACC0ToSymAnd.digitQ P p₀⟩ := by
    simp [macroSFactors, ACC0ToSymAnd.SLayer.atSeed, List.map_map, Function.comp_def]
  rw [hmap1, ACC0ToSymAnd.map_atSeed_macroS, ModPolyLayer.run_cons, ModPolyLayer.run_cons, hdig_eq]

private lemma run_towerSFactors_eq_towerS {n g ℓ : ℕ} (P : Program Unbounded.extSignature n g)
    {m : ℕ} (hm : 0 < m) (r : ACC0ToSymAnd.Seed ℓ) (d : ℕ) (u : ACC0ToSymAnd.Slot n g m → Bool) :
    ModPolyLayer.run ((towerSFactors P m ℓ d).map fun L => L.atSeed r) u =
      ModPolyLayer.run ((ACC0ToSymAnd.towerS P m ℓ d).map fun L => L.atSeed r) u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [towerSFactors, ACC0ToSymAnd.towerS, List.map_append, ModPolyLayer.run_append, ih]
    exact run_macroSFactors_eq_macroS P hm r _

private lemma mem_macroSFactors_of_mem_towerSFactors {n g ℓ : ℕ}
    (P : Program Unbounded.extSignature n g) {m d : ℕ}
    {L : ACC0ToSymAnd.SLayer (ACC0ToSymAnd.Seed ℓ) (ACC0ToSymAnd.Slot n g m)}
    (hL : L ∈ towerSFactors P m ℓ d) : L ∈ macroSFactors P m ℓ := by
  induction d with
  | zero => simp [towerSFactors] at hL
  | succ d ih =>
    simp only [towerSFactors, List.mem_append] at hL
    exact hL.elim id ih

/-- **Chen–Papakonstantinou `ACC⁰[m]`-to-`SYM ∘ AND` Theorem**: Every depth-`d`, size-`s`
`ACC⁰[m]` circuit (`m ≥ 2`, with `r = m.primeFactors.card` distinct prime factors) on `n` inputs
is equivalent to a `SYM ∘ AND` circuit of size at most
`2 ^ ((12 * B * m * D) ^ (d * (r + 1)) * (2 * ℓ + 2))` where `ℓ = log₂(n + s) + 1`,
`B = 3 * ℓ + 2 * (m + 1) + 4`, `D = 2 * ℓ + 2 + (m + 1) ^ 2`.
In particular, the exponent of `log₂(n + s)` is linear in `r * d`. -/
theorem exists_symAnd_linearized_of_acc0 {n : ℕ} (C : Circuit Unbounded.extSignature n 1)
    {m : ℕ} (hm : 2 ≤ m) :
    let ℓ := Nat.log 2 (n + C.size) + 1
    let B := 3 * ℓ + 2 * (m + 1) + 4
    let D := 2 * ℓ + 2 + (m + 1) ^ 2
    ∃ C' : SymAnd (Fin n),
      C'.eval = (fun x => C.eval (Unbounded.extInterpretation (modGate m)) x 0) ∧
      C'.fanIn ≤ (12 * B * m * D) ^ (C.depth * (m.primeFactors.card + 1)) * (2 * ℓ + 2) ∧
      C'.size ≤ 2 ^ ((12 * B * m * D) ^ (C.depth * (m.primeFactors.card + 1)) * (2 * ℓ + 2)) := by
  set ℓ := Nat.log 2 (n + C.size) + 1
  set B := 3 * ℓ + 2 * (m + 1) + 4
  set D := 2 * ℓ + 2 + (m + 1) ^ 2
  have hm_pos : 0 < m := by omega
  have hN : n + C.size < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two _
  let Ls := (towerSFactors C.program m ℓ C.depth).map ACC0ToSymAnd.SLayer.lift
  have hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ m ∧
      ∀ t, L.q t ∈ lowDegree ℤ (ACC0ToSymAnd.Seed ℓ × ACC0ToSymAnd.Slot n C.size m) D := by
    intro L hL
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.1 hL
    have hL₀' := mem_macroSFactors_of_mem_towerSFactors C.program hL₀
    simp only [macroSFactors, List.mem_cons, List.mem_map] at hL₀'
    rcases hL₀' with rfl | ⟨p₀, hp₀, rfl⟩
    · refine ⟨Nat.prime_two, hm, ACC0ToSymAnd.SLayer.lift_mem_lowDegree _ fun r s =>
        ACC0ToSymAnd.combineQ_mem_lowDegree C.program r s⟩
    · have hp : p₀.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_toList.1 hp₀)
      have hp_le : p₀ ≤ m :=
        Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_toList.1 hp₀))
      have hmD : m ≤ D := by
        have : m ≤ (m + 1) ^ 2 := by nlinarith
        omega
      exact ⟨hp, hp_le, ACC0ToSymAnd.SLayer.lift_mem_lowDegree _ fun _ s =>
        lowDegree_mono hmD (ACC0ToSymAnd.digitQ_mem_lowDegree C.program hm_pos p₀ s)⟩
  have hT : Fintype.card (ACC0ToSymAnd.Seed ℓ × ACC0ToSymAnd.Slot n C.size m) + 1 ≤ 2 ^ B := by
    have hslot : Fintype.card (ACC0ToSymAnd.Slot n C.size m) =
        n + C.size + C.size * (m + 1) ^ 2 := by
      simp [ACC0ToSymAnd.Slot, Fintype.card_sum, Wire.card, Fintype.card_prod, Fintype.card_fin, sq]
    have hm_pow : (m + 1) ^ 2 + 1 ≤ 2 ^ (2 * (m + 1)) := by
      have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      have h2 : (m + 1) ^ 2 + 1 ≤ (2 ^ (m + 1)) ^ 2 := by nlinarith
      simpa [← pow_mul, Nat.mul_comm] using h2
    have hslot_lt : n + C.size + C.size * (m + 1) ^ 2 < 2 ^ ℓ * 2 ^ (2 * (m + 1)) := by
      have hle : n + C.size + C.size * (m + 1) ^ 2 ≤ (n + C.size) * ((m + 1) ^ 2 + 1) := by
        nlinarith
      calc n + C.size + C.size * (m + 1) ^ 2
          ≤ (n + C.size) * ((m + 1) ^ 2 + 1) := hle
        _ < 2 ^ ℓ * ((m + 1) ^ 2 + 1) := Nat.mul_lt_mul_of_pos_right hN (by positivity)
        _ ≤ 2 ^ ℓ * 2 ^ (2 * (m + 1)) := Nat.mul_le_mul_left _ hm_pow
    rw [Fintype.card_prod, hslot, Cslib.BinaryField.card (by omega)]
    have hlt : 2 ^ (2 * ℓ + 2) * (n + C.size + C.size * (m + 1) ^ 2) <
        2 ^ (2 * ℓ + 2) * (2 ^ ℓ * 2 ^ (2 * (m + 1))) :=
      Nat.mul_lt_mul_of_pos_left hslot_lt (Nat.two_pow_pos _)
    have heq : 2 ^ (2 * ℓ + 2) * (2 ^ ℓ * 2 ^ (2 * (m + 1))) = 2 ^ (3 * ℓ + 2 * (m + 1) + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [heq] at hlt
    have hleB : 2 ^ (3 * ℓ + 2 * (m + 1) + 2) ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmB : m ≤ 2 ^ B := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  let topC := ACC0ToSymAnd.top ℓ (Sum.inl (C.outputs 0) : ACC0ToSymAnd.Slot n C.size m)
  have hF0 : topC.fanIn ≤ 2 * ℓ + 2 := (ACC0ToSymAnd.fanIn_top_le _).trans (by omega)
  have hS0 : topC.size ≤ 2 ^ (2 * ℓ + 2) := by
    rw [ACC0ToSymAnd.size_top, Cslib.BinaryField.card (by omega)]
  obtain ⟨C₁, hC₁eval, hC₁F, hC₁S⟩ :=
    exists_linearized_collapseRun topC Ls (by omega) hm (by omega) hLs hT hmB hF0 hS0 (by omega)
  have hlen : Ls.length = C.depth * (m.primeFactors.card + 1) := by
    simp [Ls, length_towerSFactors]
  rw [hlen] at hC₁F hC₁S
  refine ⟨C₁.restrict ACC0ToSymAnd.slotInput, funext fun x => ?_,
    (SymAnd.fanIn_restrict_le _ _).trans hC₁F, (SymAnd.size_restrict_le _ _).trans hC₁S⟩
  rw [SymAnd.eval_restrict, hC₁eval, ACC0ToSymAnd.eval_top]
  refine ACC0ToSymAnd.decide_majority (fun r => ACC0ToSymAnd.Good C.program m x r) _ _
    (fun r hr => ?_) ?_
  · simp only [Ls, ACC0ToSymAnd.SLayer.run_lift, ACC0ToSymAnd.slotInput_elim,
      run_towerSFactors_eq_towerS C.program hm_pos r C.depth]
    exact ACC0ToSymAnd.wiresOK_run_towerS C.program hm_pos x hr C.depth _
      (C.outputDepths_le_depth 0)
  · linarith only [ACC0ToSymAnd.card_not_good_le (ℓ := ℓ) C.program m x,
      ACC0ToSymAnd.four_mul_lt_card_seed (ℓ := ℓ) (g := C.size) hN]

end LinearizedCollapseRun

/-! ### Part 3: Hypothesis 7 (`SYM ∘ AND` Hypothesis) and Theorem 8 (Near-Optimality) -/

/-- **Hypothesis 7 (`SYM ∘ AND` Hypothesis)**: There exist constants `c > 1`, `k > 1`, and
polylogarithmic overhead parameters `b, C_tc` such that for every constant `C_sym > 0`, for all
sufficiently large `n`, there is a Boolean function `f : BitString n → Bool` computable by a `TC⁰`
circuit (over `Unbounded.extInterpretation majority`) of `extGateCost`-depth at most `c`, size at
most `C_tc * n * (log₂ n + 1) ^ b`, and maximum gate fan-in at most
`C_tc * n * (log₂ n + 1) ^ b`, such that no `SYM ∘ AND` circuit of size at most
`exp(C_sym * n ^ (1 / k))` computes `f`. -/
@[expose] def SymAndHypothesis : Prop :=
  ∃ (c : ℕ) (k : ℝ) (b C_tc : ℕ), 1 < c ∧ 1 < k ∧ 1 ≤ C_tc ∧
    ∀ C_sym : ℝ, 0 < C_sym → ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ f : BitString n → Bool,
        (∃ T : Circuit Unbounded.extSignature n 1,
          T.Computes (Unbounded.extInterpretation majority) (single f) ∧
          T.depthWith extGateCost ≤ c ∧
          T.size ≤ C_tc * n * (Nat.log 2 n + 1) ^ b ∧
          T.FanInAtMost (C_tc * n * (Nat.log 2 n + 1) ^ b)) ∧
        ∀ S : SymAnd (Fin n), S.eval = f → Real.exp (C_sym * (n : ℝ) ^ k⁻¹) < (S.size : ℝ)

/-- Pad a `majority` gate of fan-in `a ≤ M` to a `majority` gate of fan-in `M` using
`k₁ = (M + 1)/2 - (a + 1)/2` constant-`true` wires and `M - a - k₁` constant-`false` wires. -/
private lemma majority_eq_padded_majority {a M : ℕ} (haM : a ≤ M) (x : Fin a → Bool) :
    let k₁ := (M + 1) / 2 - (a + 1) / 2
    majority a x = majority M (fun i : Fin M =>
      if h : i.val < a then x ⟨i.val, h⟩
      else decide (i.val < a + k₁)) := by
  intro k₁
  have hk₁_le : k₁ ≤ M - a := by omega
  have hwt : BitString.weight (fun i : Fin M =>
      if h : i.val < a then x ⟨i.val, h⟩ else decide (i.val < a + k₁)) =
      BitString.weight x + k₁ := by
    rw [BitString.weight_eq_sum_toNat, BitString.weight_eq_sum_toNat]
    let S₁ : Finset (Fin M) := univ.filter fun i => i.val < a
    let S₂ : Finset (Fin M) := univ.filter fun i => ¬ i.val < a
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
    have hunion : S₁ ∪ S₂ = univ := by
      ext i; simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun i hi => (⟨i.val, (mem_filter.1 hi).2⟩ : Fin a))
        (fun _ _ => mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt haM⟩, mem_filter.2 ⟨mem_univ _, j.isLt⟩, rfl⟩)
        (fun i hi => by simp [(mem_filter.1 hi).2])
    · let S₃ : Finset (Fin M) := univ.filter fun i => a ≤ i.val ∧ i.val < a + k₁
      have hsub : S₃ ⊆ S₂ := fun i hi =>
        mem_filter.2 ⟨mem_univ _, not_lt.2 (mem_filter.1 hi).2.1⟩
      have hsum2 : ∑ i ∈ S₂, (if h : i.val < a then x ⟨i.val, h⟩
          else decide (i.val < a + k₁)).toNat = #S₃ := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have h1 : ¬ i.val < a := not_lt.2 (mem_filter.1 hi).2.1
          have h2 : i.val < a + k₁ := (mem_filter.1 hi).2.2
          simp [h1, h2]
        · intro i hi hnot
          have h1 : ¬ i.val < a := (mem_filter.1 hi).2
          have h2 : ¬ i.val < a + k₁ := fun h => hnot (mem_filter.2 ⟨mem_univ _, not_lt.1 h1, h⟩)
          simp [h1, h2]
      rw [hsum2]
      have hbij : #S₃ = Fintype.card (Fin k₁) := by
        refine Finset.card_bij (fun i hi => ⟨i.val - a, by
            have h := (mem_filter.1 hi).2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h => by
            have h1 := (mem_filter.1 hi₁).2.1
            have h2 := (mem_filter.1 hi₂).2.1
            have hv : i₁.val - a = i₂.val - a := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j _ => by
            have hj := j.isLt
            refine ⟨⟨a + j.val, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
            · dsimp only; omega
            · dsimp only; omega
            · ext; simp)
      simpa using hbij
  rw [Bool.eq_iff_iff, majority_eq_true_iff, majority_eq_true_iff, hwt]
  omega

/-- Cast a wire from `Wire n g` to `Wire n (g + h)`. -/
private def wireCastAdd {n g : ℕ} (h : ℕ) : Wire n g → Wire n (g + h)
  | .input i => .input i
  | .gate j => .gate (Fin.castAdd h j)

/-- Embed a wire of a subprogram `R` (on `M` inputs, `h` gates) into `Wire n (g + h)` where the
inputs of `R` are connected to `args : Fin M → Wire n g`. -/
private def embedWire {n g M : ℕ} (args : Fin M → Wire n g) : {h : ℕ} → Wire M h → Wire n (g + h)
  | h, .input i => wireCastAdd h (args i)
  | _, .gate j => .gate (Fin.natAdd g j)

private lemma wireCastAdd_succ {n g h : ℕ} (w : Wire n g) :
    wireCastAdd (h + 1) w = (wireCastAdd h w).castSucc := by
  cases w with
  | input i => rfl
  | gate j => simp only [wireCastAdd, Wire.castSucc]; rfl

private lemma embedWire_castSucc {n g M h : ℕ} (args : Fin M → Wire n g) (w : Wire M h) :
    embedWire args w.castSucc = (embedWire args w).castSucc := by
  cases w with
  | input i => exact wireCastAdd_succ (args i)
  | gate j => simp only [Wire.castSucc, embedWire]; rfl

/-- Append a subprogram `R` (on `M` inputs) onto `Q` (on `n` inputs, `g` gates), connecting `R`'s
inputs to `args : Fin M → Wire n g`. -/
private def embedProgram {σ : Signature} {n g M : ℕ} (Q : Program σ n g)
    (args : Fin M → Wire n g) : {h : ℕ} → Program σ M h → Program σ n (g + h)
  | _, .empty => Q
  | _, .gate R l => Program.gate (embedProgram Q args R) (l.mapWires (embedWire args))

private lemma trace_embedProgram_old {σ : Signature} {n g M h : ℕ} {α : Type*}
    (I : Interpretation σ α) (Q : Program σ n g) (args : Fin M → Wire n g)
    (R : Program σ M h) (x : Fin n → α) (w : Wire n g) :
    (embedProgram Q args R).trace I x (wireCastAdd h w) = Q.trace I x w := by
  induction R with
  | empty => cases w <;> rfl
  | gate R l ih =>
    rw [wireCastAdd_succ, embedProgram, Program.trace_gate_castSucc, ih]

private lemma trace_embedProgram_new {σ : Signature} {n g M h : ℕ} {α : Type*}
    (I : Interpretation σ α) (Q : Program σ n g) (args : Fin M → Wire n g)
    (R : Program σ M h) (x : Fin n → α) (w : Wire M h) :
    (embedProgram Q args R).trace I x (embedWire args w) =
      R.trace I (fun i => Q.trace I x (args i)) w := by
  induction R with
  | empty =>
    cases w with
    | input i => exact trace_embedProgram_old I Q args .empty x (args i)
    | gate j => exact j.elim0
  | gate R l ih =>
    cases w with
    | input i => exact trace_embedProgram_old I Q args (.gate R l) x (args i)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change (Program.gate (embedProgram Q args R) (l.mapWires (embedWire args))).trace I x
          (.gate (Fin.last _)) = (Program.gate R l).trace I _ (.gate (Fin.last _))
        simp only [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last,
          Line.eval, Line.mapWires]
        congr 1; funext a; exact ih (l.wires a)
      · have hcast : embedWire args (.gate j'.castSucc) = (embedWire args (.gate j')).castSucc :=
          embedWire_castSucc args (.gate j')
        change (Program.gate (embedProgram Q args R) (l.mapWires (embedWire args))).trace I x
          (embedWire args (.gate j'.castSucc)) = (Program.gate R l).trace I _ (.gate j'.castSucc)
        rw [hcast, Program.trace_gate_castSucc, ih (.gate j')]
        exact (Program.trace_gate_castSucc R l I _ (.gate j')).symm

private lemma wireDepths_embedProgram_old {σ : Signature} {n g M h : ℕ}
    (Q : Program σ n g) (args : Fin M → Wire n g) (R : Program σ M h) (w : Wire n g) :
    (embedProgram Q args R).wireDepths (wireCastAdd h w) = Q.wireDepths w := by
  induction R with
  | empty => cases w <;> rfl
  | gate R l ih =>
    rw [wireCastAdd_succ, embedProgram, Program.wireDepths_gate_castSucc, ih]

private lemma wireDepths_embedProgram_new {σ : Signature} {n g M h D : ℕ}
    (Q : Program σ n g) (args : Fin M → Wire n g) (R : Program σ M h)
    (hD : ∀ i, Q.wireDepths (args i) ≤ D) (w : Wire M h) :
    (embedProgram Q args R).wireDepths (embedWire args w) ≤ D + R.wireDepths w := by
  induction R with
  | empty =>
    cases w with
    | input i =>
      rw [embedWire, wireDepths_embedProgram_old]
      simpa using hD i
    | gate j => exact j.elim0
  | gate R l ih =>
    cases w with
    | input i =>
      rw [embedWire, wireDepths_embedProgram_old]
      simpa using hD i
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change (Program.gate (embedProgram Q args R) (l.mapWires (embedWire args))).wireDepths
          (.gate (Fin.last _)) ≤ D + (Program.gate R l).wireDepths (.gate (Fin.last _))
        simp only [Program.wireDepths_gateWire, Program.depths_gate_last]
        set d := l.depth R.wireDepths - 1
        have hd : l.depth R.wireDepths = d + 1 :=
          (Nat.sub_add_cancel (Line.depth_pos l R.wireDepths)).symm
        rw [hd, ← Nat.add_assoc, Line.depth_le_add_one_iff]
        intro a
        simp only [Line.mapWires]
        exact (ih (l.wires a)).trans
          (Nat.add_le_add_left ((Line.depth_le_add_one_iff l R.wireDepths).1 (le_of_eq hd) a) D)
      · have hcast : embedWire args (.gate j'.castSucc) = (embedWire args (.gate j')).castSucc :=
          embedWire_castSucc args (.gate j')
        change (Program.gate (embedProgram Q args R) (l.mapWires (embedWire args))).wireDepths
          (embedWire args (.gate j'.castSucc)) ≤
            D + (Program.gate R l).wireDepths (.gate j'.castSucc)
        rw [hcast, Program.wireDepths_gate_castSucc]
        simpa [Program.wireDepths_gate_castSucc] using ih (.gate j')

private lemma program_fanInAtMost_mono {σ : Signature} {n g r₁ r₂ : ℕ}
    {P : Program σ n g} (h : P.FanInAtMost r₁) (hle : r₁ ≤ r₂) : P.FanInAtMost r₂ := by
  induction P with
  | empty => trivial
  | gate P l ih => exact ⟨ih h.1, h.2.trans hle⟩

/-- Substitute a circuit `C_maj` computing `majority M` into every `.gate a` (`a ≤ M`) of a `TC⁰`
circuit `T`, preserving semantics with depth `≤ T.depth * (C_maj.depth + 1)` and size
`≤ 2 + T.size * (C_maj.size + 1)`. -/
private lemma substitute_majority_in_tc0 {n M : ℕ}
    (T : Circuit Unbounded.extSignature n 1) (hfan : T.FanInAtMost M)
    {m : ℕ} (C_maj : Circuit Unbounded.extSignature M 1)
    (hCmaj : C_maj.Computes (Unbounded.extInterpretation (modGate m)) (single (majority M))) :
    ∃ D : Circuit Unbounded.extSignature n 1,
      D.eval (Unbounded.extInterpretation (modGate m)) =
        T.eval (Unbounded.extInterpretation majority) ∧
      D.depth ≤ T.depth * (C_maj.depth + 1) ∧
      D.size ≤ 2 + T.size * (C_maj.size + 1) := by
  let Imod := Unbounded.extInterpretation (modGate m)
  let Imaj := Unbounded.extInterpretation majority
  have hsim : ∀ {g : ℕ} (P : Program Unbounded.extSignature n g), P.FanInAtMost M →
      ∃ (g' : ℕ) (Q : Program Unbounded.extSignature n g') (mapW : Wire n g → Wire n g')
        (wT wF : Wire n g'),
        g' ≤ 2 + g * (C_maj.size + 1) ∧
        Q.wireDepths wT ≤ 1 ∧ Q.wireDepths wF ≤ 1 ∧
        (∀ x, Q.trace Imod x wT = true) ∧ (∀ x, Q.trace Imod x wF = false) ∧
        (∀ w : Wire n g, Q.wireDepths (mapW w) ≤ P.wireDepths w * (C_maj.depth + 1)) ∧
        (∀ x w, Q.trace Imod x (mapW w) = P.trace Imaj x w) := by
    intro g P
    induction P with
    | empty =>
      intro _
      let constProg : Program Unbounded.extSignature n 2 :=
        Program.gate (Program.gate .empty ⟨.ac (.and 0), Fin.elim0⟩) ⟨.ac (.or 0), Fin.elim0⟩
      refine ⟨2, constProg, fun w => match w with | .input i => .input i | .gate j => j.elim0,
        .gate ⟨0, by omega⟩, .gate ⟨1, by omega⟩, by omega, ?_, ?_, fun _ => rfl, fun _ => rfl,
        ?_, ?_⟩
      · have : constProg.wireDepths (.gate ⟨0, by omega⟩) =
            ({ op := Unbounded.ExtOp.ac (.and 0), wires := Fin.elim0 } :
              Line Unbounded.extSignature n 0).depth Program.empty.wireDepths := rfl
        rw [this]
        exact (Line.depth_le_add_one_iff _ _).2 fun a => a.elim0
      · have : constProg.wireDepths (.gate ⟨1, by omega⟩) =
            ({ op := Unbounded.ExtOp.ac (.or 0), wires := Fin.elim0 } :
              Line Unbounded.extSignature n 1).depth
              (Program.gate (Program.empty : Program Unbounded.extSignature n 0)
                ⟨Unbounded.ExtOp.ac (.and 0), Fin.elim0⟩).wireDepths := rfl
        rw [this]
        exact (Line.depth_le_add_one_iff _ _).2 fun a => a.elim0
      · rintro (i | j)
        · simp
        · exact j.elim0
      · intro x w; cases w with | input i => rfl | gate j => exact j.elim0
    | gate P l ih =>
      intro hPfan
      have hPfan' : P.FanInAtMost M := hPfan.1
      have hlfan : Unbounded.extSignature.Arity l.op ≤ M := hPfan.2
      obtain ⟨g', Q, mapW, wT, wF, hg', hwTd, hwFd, hwTe, hwFe, hdep, htr⟩ := ih hPfan'
      set d_in := l.depth P.wireDepths - 1
      have hd_in : l.depth P.wireDepths = d_in + 1 :=
        (Nat.sub_add_cancel (Line.depth_pos l P.wireDepths)).symm
      have harg_dep : ∀ a, P.wireDepths (l.wires a) ≤ d_in :=
        (Line.depth_le_add_one_iff l P.wireDepths).1 (le_of_eq hd_in)
      cases l with
      | mk op0 wires0 =>
        cases op0 with
        | ac op =>
          let l' : Line Unbounded.extSignature n g' := ⟨.ac op, fun a => mapW (wires0 a)⟩
          let Q' := Program.gate Q l'
          let mapW' : Wire n (_ + 1) → Wire n (g' + 1) := fun w =>
            match w with
            | .input i => (mapW (.input i)).castSucc
            | .gate j =>
              Fin.lastCases (.gate (Fin.last g')) (fun j' => (mapW (.gate j')).castSucc) j
          refine ⟨g' + 1, Q', mapW', wT.castSucc, wF.castSucc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have : g' + 1 ≤ 2 + _ * (C_maj.size + 1) + 1 := Nat.add_le_add_right hg' 1
            nlinarith
          · simpa [Q'] using hwTd
          · simpa [Q'] using hwFd
          · intro x; simpa [Q'] using hwTe x
          · intro x; simpa [Q'] using hwFe x
          · intro w
            cases w with
            | input i => simpa [Q', mapW'] using hdep (.input i)
            | gate j =>
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [mapW', Fin.lastCases_last, Q', Program.wireDepths_gateWire,
                  Program.depths_gate_last, hd_in]
                have h1 : l'.depth Q.wireDepths ≤ d_in * (C_maj.depth + 1) + 1 := by
                  rw [Line.depth_le_add_one_iff]
                  intro a
                  exact (hdep (wires0 a)).trans (Nat.mul_le_mul_right _ (harg_dep a))
                have h2 : d_in * (C_maj.depth + 1) + 1 ≤ (d_in + 1) * (C_maj.depth + 1) := by
                  nlinarith
                exact h1.trans h2
              · simp only [mapW', Fin.lastCases_castSucc, Q', Program.wireDepths_gate_castSucc,
                  Program.wireDepths_gateWire, Program.depths_gate_castSucc]
                exact hdep (.gate j')
          · intro x w
            cases w with
            | input i => simpa [Q', mapW'] using htr x (.input i)
            | gate j =>
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [mapW', Fin.lastCases_last, Q', Program.trace_gateWire,
                  Program.gateFunction, Program.eval_gate_last, Line.eval, l', Imod, Imaj,
                  Unbounded.extInterpretation]
                congr 1; funext a; exact htr x (wires0 a)
              · simp only [mapW', Fin.lastCases_castSucc, Q', Program.trace_gate_castSucc]
                exact (htr x (.gate j')).trans
                  (Program.trace_gate_castSucc P ⟨.ac op, wires0⟩ Imaj x (.gate j')).symm
        | gate a =>
          have haM : a ≤ M := by simpa [Unbounded.extSignature] using hlfan
          let k₁ := (M + 1) / 2 - (a + 1) / 2
          let args : Fin M → Wire n g' := fun i =>
            if h : i.val < a then mapW (wires0 ⟨i.val, h⟩)
            else if i.val < a + k₁ then wT else wF
          let Q' := embedProgram Q args C_maj.program
          let outW : Wire n (g' + C_maj.size) := embedWire args (C_maj.outputs 0)
          let mapW' : Wire n (_ + 1) → Wire n (g' + C_maj.size) := fun w =>
            match w with
            | .input i => wireCastAdd C_maj.size (mapW (.input i))
            | .gate j =>
              Fin.lastCases outW (fun j' => wireCastAdd C_maj.size (mapW (.gate j'))) j
          have hargs_dep : ∀ i, Q.wireDepths (args i) ≤ d_in * (C_maj.depth + 1) + 1 := by
            intro i
            simp only [args]
            split_ifs with h1 h2
            · exact ((hdep _).trans (Nat.mul_le_mul_right _ (harg_dep _))).trans (Nat.le_succ _)
            · exact hwTd.trans (Nat.le_add_left 1 _)
            · exact hwFd.trans (Nat.le_add_left 1 _)
          refine ⟨g' + C_maj.size, Q', mapW', wireCastAdd C_maj.size wT, wireCastAdd C_maj.size wF,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · nlinarith
          · rwa [wireDepths_embedProgram_old]
          · rwa [wireDepths_embedProgram_old]
          · intro x; rw [trace_embedProgram_old]; exact hwTe x
          · intro x; rw [trace_embedProgram_old]; exact hwFe x
          · intro w
            cases w with
            | input i =>
              simp only [mapW', Q', wireDepths_embedProgram_old]
              exact hdep (.input i)
            | gate j =>
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [mapW', Fin.lastCases_last, Q', outW, Program.wireDepths_gateWire,
                  Program.depths_gate_last, hd_in]
                have h1 := wireDepths_embedProgram_new Q args C_maj.program hargs_dep
                  (C_maj.outputs 0)
                have h2 : C_maj.program.wireDepths (C_maj.outputs 0) ≤ C_maj.depth :=
                  C_maj.outputDepths_le_depth 0
                have h3 : d_in * (C_maj.depth + 1) + 1 + C_maj.depth =
                    (d_in + 1) * (C_maj.depth + 1) := by ring
                omega
              · simp only [mapW', Fin.lastCases_castSucc, Q', wireDepths_embedProgram_old,
                  Program.wireDepths_gateWire, Program.depths_gate_castSucc]
                exact hdep (.gate j')
          · intro x w
            cases w with
            | input i =>
              simp only [mapW', Q', trace_embedProgram_old]
              exact htr x (.input i)
            | gate j =>
              refine Fin.lastCases ?_ (fun j' => ?_) j
              · simp only [mapW', Fin.lastCases_last, Q', outW, trace_embedProgram_new]
                have hcm := congrFun (hCmaj (fun i => Q.trace Imod x (args i))) 0
                have hcm' : C_maj.program.trace Imod (fun i => Q.trace Imod x (args i))
                    (C_maj.outputs 0) = majority M (fun i => Q.trace Imod x (args i)) := by
                  rw [single_apply] at hcm; exact hcm
                rw [hcm']
                simp only [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last,
                  Line.eval, Imaj, Unbounded.extInterpretation]
                change majority M (fun i => Q.trace Imod x (args i)) =
                  majority a (fun j => P.trace Imaj x (wires0 j))
                rw [majority_eq_padded_majority haM (fun j => P.trace Imaj x (wires0 j))]
                congr 1; funext i
                simp only [args, k₁]
                split_ifs with h1 h2
                · exact htr x (wires0 ⟨i.val, h1⟩)
                · simp [hwTe x, h2]
                · simp [hwFe x, h2]
              · simp only [mapW', Fin.lastCases_castSucc, Q', trace_embedProgram_old]
                exact (htr x (.gate j')).trans
                  (Program.trace_gate_castSucc P ⟨.gate a, wires0⟩ Imaj x (.gate j')).symm
  obtain ⟨g', Q, mapW, _, _, hg', _, _, _, _, hdep, htr⟩ := hsim T.program hfan
  refine ⟨⟨Q, fun i => mapW (T.outputs i)⟩, ?_, ?_, hg'⟩
  · funext x i
    exact htr x (T.outputs i)
  · rw [Circuit.depth_le_iff]
    intro i
    exact (hdep (T.outputs i)).trans (Nat.mul_le_mul_right _ (T.outputDepths_le_depth i))

/-- Elementary real bound: for any `δ > 0` and `x > 0`, `Real.log x ≤ x ^ δ / δ`. -/
private lemma real_log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- For any `C > 0` and `ε > 0`, there exists `N` such that `C ≤ (n : ℝ) ^ ε` for all `n ≥ N`. -/
private lemma exists_le_rpow_nat (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, C ≤ (n : ℝ) ^ ε := by
  by_cases hC : C ≤ 0
  · refine ⟨1, fun n hn => hC.trans (Real.rpow_nonneg (by positivity) _)⟩
  · push Not at hC
    refine ⟨Nat.ceil (C ^ ε⁻¹) + 1, fun n hn => ?_⟩
    have h1 : C ^ ε⁻¹ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ n))
    have h2 : (C ^ ε⁻¹) ^ ε ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h1 hε.le
    rwa [← Real.rpow_mul hC.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h2

/-- Elementary bound: `C_tc * (n + 1) * (Nat.log 2 (n + 1) + 1) ^ b ≤ K_M * n ^ (3 / 2)` for some
constant `K_M ≥ 1` and all `n ≥ 1`. -/
private lemma tc0_polylog_succ_bound (C_tc b : ℕ) (hCtc : 1 ≤ C_tc) :
    ∃ K_M : ℝ, 1 ≤ K_M ∧
      ∀ n : ℕ, 1 ≤ n →
        ((C_tc * (n + 1) * (Nat.log 2 (n + 1) + 1) ^ b : ℕ) : ℝ) ≤ K_M * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set δ_b : ℝ := 1 / (2 * ((b + 1 : ℕ) : ℝ))
  have hδb_pos : 0 < δ_b := by positivity
  set K_log : ℝ := 1 / (δ_b * Real.log 2) + 1
  have hKlog_pos : 0 < K_log := by positivity
  have hlog_nat_le : ∀ n : ℕ, 1 ≤ n → (Nat.log 2 n + 1 : ℝ) ≤ K_log * (n : ℝ) ^ δ_b := by
    intro n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).2 hlog1
    have hlog3 : Real.log (n : ℝ) / Real.log 2 ≤ (n : ℝ) ^ δ_b / (δ_b * Real.log 2) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right (real_log_le_rpow_div (by positivity) hδb_pos) hlog2_pos.le
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ δ_b := Real.one_le_rpow hnR hδb_pos.le
    calc (Nat.log 2 n + 1 : ℝ)
        ≤ (n : ℝ) ^ δ_b / (δ_b * Real.log 2) + (n : ℝ) ^ δ_b := by linarith
      _ = K_log * (n : ℝ) ^ δ_b := by simp only [K_log]; ring
  set K_M : ℝ := 2 * (C_tc : ℝ) * K_log ^ b * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hKM_ge1 : (1 : ℝ) ≤ K_M := by
    have hlog_ge1 : (1 : ℝ) ≤ K_log := by
      simp only [K_log]; linarith [show (0 : ℝ) < 1 / (δ_b * Real.log 2) by positivity]
    have hpow_ge1 : (1 : ℝ) ≤ K_log ^ b := one_le_pow₀ hlog_ge1
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hC_ge1 : (1 : ℝ) ≤ (C_tc : ℝ) := by exact_mod_cast hCtc
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ 2 * (C_tc : ℝ) * K_log ^ b * (2 : ℝ) ^ (3 / 2 : ℝ) := by gcongr; norm_num
      _ = K_M := rfl
  refine ⟨K_M, hKM_ge1, fun n hn => ?_⟩
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog_n1 : (Nat.log 2 (n + 1) + 1 : ℝ) ≤ K_log * (n + 1 : ℝ) ^ δ_b := by
    simpa [Nat.cast_add, Nat.cast_one] using hlog_nat_le (n + 1) (by omega)
  have hlog_b : ((Nat.log 2 (n + 1) + 1 : ℝ)) ^ b ≤
      K_log ^ b * ((n + 1 : ℝ)) ^ ((b : ℝ) * δ_b) := by
    calc ((Nat.log 2 (n + 1) + 1 : ℝ)) ^ b
        ≤ (K_log * ((n + 1 : ℝ)) ^ δ_b) ^ b := pow_le_pow_left₀ (by positivity) hlog_n1 b
      _ = K_log ^ b * (((n + 1 : ℝ)) ^ δ_b) ^ b := mul_pow _ _ _
      _ = K_log ^ b * ((n + 1 : ℝ)) ^ ((b : ℝ) * δ_b) := by
          rw [← Real.rpow_natCast (((n + 1 : ℝ)) ^ δ_b) b, ← Real.rpow_mul hn1_pos.le,
            mul_comm δ_b]
  have hbδ : (b : ℝ) * δ_b ≤ 1 / 2 := by
    simp only [δ_b]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ b
    linarith
  have hn1_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hrpow_le : ((n + 1 : ℝ)) ^ ((b : ℝ) * δ_b) ≤ ((n + 1 : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1_ge1 hbδ
  have hcomb : (n + 1 : ℝ) * ((n + 1 : ℝ)) ^ (1 / 2 : ℝ) = ((n + 1 : ℝ)) ^ (3 / 2 : ℝ) := by
    calc (n + 1 : ℝ) * ((n + 1 : ℝ)) ^ (1 / 2 : ℝ)
        = ((n + 1 : ℝ)) ^ (1 : ℝ) * ((n + 1 : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = ((n + 1 : ℝ)) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hn1_pos _ _).symm
      _ = ((n + 1 : ℝ)) ^ (3 / 2 : ℝ) := by norm_num
  have hn2 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow2 : ((n + 1 : ℝ)) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
  calc ((C_tc * (n + 1) * (Nat.log 2 (n + 1) + 1) ^ b : ℕ) : ℝ)
      = (C_tc : ℝ) * (n + 1 : ℝ) * ((Nat.log 2 (n + 1) + 1 : ℝ)) ^ b := by push_cast; rfl
    _ ≤ (C_tc : ℝ) * (n + 1 : ℝ) * (K_log ^ b * ((n + 1 : ℝ)) ^ (1 / 2 : ℝ)) := by
        gcongr; exact hlog_b.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
    _ = (C_tc : ℝ) * K_log ^ b * ((n + 1 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [← hcomb]; ring
    _ ≤ (C_tc : ℝ) * K_log ^ b * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by gcongr
    _ ≤ K_M * (n : ℝ) ^ (3 / 2 : ℝ) := by
        have hcoef : (C_tc : ℝ) * K_log ^ b * (2 : ℝ) ^ (3 / 2 : ℝ) ≤ K_M := by
          simp only [K_M]
          have hpos' : (0 : ℝ) < (C_tc : ℝ) * K_log ^ b * (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
          linarith
        have hmul_eq :
            (C_tc : ℝ) * K_log ^ b * ((2 : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) =
            ((C_tc : ℝ) * K_log ^ b * (2 : ℝ) ^ (3 / 2 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) := by ring
        rw [hmul_eq]
        exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)

/-- **Theorem 8 (Near-Optimality Modulo `SYM ∘ AND` Hypothesis)**: Assuming `SymAndHypothesis`,
there exists a fixed `α > 0` such that for every modulus `m ≥ 2` (with `r = m.primeFactors.card`
distinct prime factors) and every depth `d ≥ 1`, for sufficiently large `n`, every
`extGateCost`-depth-`d` `ACC⁰[m]` circuit computing `majority n` has size at least
`exp(n ^ (α / (r * d)))`. -/
theorem theorem8_near_optimality (hH : SymAndHypothesis) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m d : ℕ), 2 ≤ m → 1 ≤ d →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (majority n)) →
        C.depthWith extGateCost ≤ d →
        Real.exp ((n : ℝ) ^ (α / ((m.primeFactors.card * d : ℕ) : ℝ))) ≤ (C.size : ℝ) := by
  obtain ⟨c, k, b, C_tc, hc1, hk1, hCtc, hHspec⟩ := hH
  have hk_pos : 0 < k := by linarith
  set α : ℝ := 1 / (100 * (c : ℝ) * k)
  have hα_pos : 0 < α := by positivity
  refine ⟨α, hα_pos, fun m d hm hd => ?_⟩
  set r := m.primeFactors.card
  have hr_pos : 1 ≤ r := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact Finset.card_pos.2 ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpdvd, by omega⟩⟩
  set E : ℕ := 12 * c * d * (r + 1)
  have hE_le : 2 * E + 1 ≤ 49 * c * r * d := by
    have h2 : r + 1 ≤ 2 * r := by omega
    have h3 : E ≤ 12 * c * d * (2 * r) := Nat.mul_le_mul_left (12 * c * d) h2
    have h4 : 12 * c * d * (2 * r) = 24 * c * r * d := by ring
    have h5 : 1 ≤ c * r * d := by
      have : 1 ≤ c * r := Nat.mul_pos (by omega) hr_pos
      exact Nat.mul_pos this hd
    linarith
  obtain ⟨N_H, hNH⟩ := hHspec 1 zero_lt_one
  let g_tc : ℕ → ℕ := fun n => C_tc * n * (Nat.log 2 n + 1) ^ b
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K_M, hKM_ge1, hgtc_succ_le⟩ := tc0_polylog_succ_bound C_tc b hCtc
  have hKM_pos : 0 < K_M := lt_of_lt_of_le zero_lt_one hKM_ge1
  -- Exponent comparison: `(49 * c * r * d) * (α / (r * d)) * (3 / 2) = 147 / (200 * k) < 1 / k`!
  set q : ℝ := (49 * c * r * d : ℕ) * (α / ((r * d : ℕ) : ℝ)) * (3 / 2 : ℝ)
  have hq_eq : q = 147 / (200 * k) := by
    have hrd_ne : ((r * d : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hr_pos hd).ne'
    have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have hcast : ((49 * c * r * d : ℕ) : ℝ) = 49 * (c : ℝ) * ((r * d : ℕ) : ℝ) := by
      push_cast; ring
    simp only [q, α, hcast]
    field_simp
    norm_num
  have hq_lt : q < k⁻¹ := by
    rw [hq_eq, inv_eq_one_div]
    rw [div_lt_div_iff₀ (by positivity) hk_pos]
    linarith
  have hgap : 0 < k⁻¹ - q := by linarith
  -- Choose `N₁` large enough so all asymptotic bounds hold for `n ≥ N₁`.
  set expRd : ℝ := α / ((r * d : ℕ) : ℝ)
  have hexpRd_pos : 0 < expRd := by
    have : (0 : ℝ) < ((r * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hr_pos hd
    exact div_pos hα_pos this
  set K_base : ℝ := 12 * (9 + 2 * (m + 1) : ℝ) * (m : ℝ) * (4 + ((m + 1) ^ 2 : ℕ) : ℝ)
  have hKbase_pos : 0 < K_base := by positivity
  set K_ell : ℝ := 6 / Real.log 2
  have hKell_pos : 0 < K_ell := by positivity
  set K_all : ℝ :=
    Real.log 2 * (K_base ^ E * 4 * (K_ell * K_M ^ expRd) ^ (2 * E + 1)) + 1
  have hKall_pos : 0 < K_all := by positivity
  obtain ⟨N_gap, hNgap⟩ := exists_le_rpow_nat K_all hgap
  obtain ⟨N_logM, hNlogM⟩ := exists_le_rpow_nat (12 * K_M ^ (1 / 2 : ℝ) / (expRd / 2))
    (by positivity : 0 < expRd / 2)
  obtain ⟨N_M1, hNM1⟩ := exists_le_rpow_nat (10 : ℝ) hexpRd_pos
  set N_n : ℕ := max (max N_H N_gap) (max (max N_logM N_M1) 4)
  -- Take `N₀ = g_tc N_n + 2`: any `M ≥ N₀` has a maximal `n ≥ N_n` with `g_tc n ≤ M`!
  refine ⟨g_tc N_n + 2, fun M hM C hC hCdep => ?_⟩
  by_contra hlt
  push Not at hlt
  -- Find the largest `n` such that `g_tc n ≤ M`. Since `g_tc n ≥ n`, `n ≤ M`.
  have hS_ne : ((Finset.range (M + 1)).filter fun n => g_tc n ≤ M).Nonempty := by
    refine ⟨N_n, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, by omega⟩⟩
    have hle : N_n ≤ g_tc N_n := by
      have h1 : 1 ≤ C_tc * (Nat.log 2 N_n + 1) ^ b :=
        Nat.mul_pos hCtc (Nat.pow_pos (Nat.succ_pos _))
      calc N_n = N_n * 1 := (mul_one N_n).symm
        _ ≤ N_n * (C_tc * (Nat.log 2 N_n + 1) ^ b) := Nat.mul_le_mul_left N_n h1
        _ = g_tc N_n := by simp only [g_tc]; ring
    omega
  set n := ((Finset.range (M + 1)).filter fun n => g_tc n ≤ M).max' hS_ne
  have hn_mem := Finset.max'_mem _ hS_ne
  have hgtc_le_M : g_tc n ≤ M := (Finset.mem_filter.1 hn_mem).2
  have hn_ge_Nn : N_n ≤ n := by
    apply Finset.le_max'
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, by omega⟩
    have hle : N_n ≤ g_tc N_n := by
      have h1 : 1 ≤ C_tc * (Nat.log 2 N_n + 1) ^ b :=
        Nat.mul_pos hCtc (Nat.pow_pos (Nat.succ_pos _))
      calc N_n = N_n * 1 := (mul_one N_n).symm
        _ ≤ N_n * (C_tc * (Nat.log 2 N_n + 1) ^ b) := Nat.mul_le_mul_left N_n h1
        _ = g_tc N_n := by simp only [g_tc]; ring
    omega
  have hM_lt_succ : M < g_tc (n + 1) := by
    by_contra hge
    push Not at hge
    have hn1_le : n + 1 ≤ M := by
      have h1 : 1 ≤ C_tc * (Nat.log 2 (n + 1) + 1) ^ b :=
        Nat.mul_pos hCtc (Nat.pow_pos (Nat.succ_pos _))
      have : n + 1 ≤ g_tc (n + 1) := by
        calc n + 1 = (n + 1) * 1 := (mul_one _).symm
          _ ≤ (n + 1) * (C_tc * (Nat.log 2 (n + 1) + 1) ^ b) := Nat.mul_le_mul_left _ h1
          _ = g_tc (n + 1) := by simp only [g_tc]; ring
      omega
    have hmem' : n + 1 ∈ (Finset.range (M + 1)).filter fun j => g_tc j ≤ M :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge⟩
    have := Finset.le_max' _ _ hmem'
    omega
  have hn_ge4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge_Nn
  have hn_geNH : N_H ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge_Nn
  have hn_geGap : N_gap ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_Nn
  have hn_geLogM : N_logM ≤ n :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hn_ge_Nn
  have hn_geM1 : N_M1 ≤ n :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hn_ge_Nn
  have hn_le_M : n ≤ M := by
    have h1 : 1 ≤ C_tc * (Nat.log 2 n + 1) ^ b :=
      Nat.mul_pos hCtc (Nat.pow_pos (Nat.succ_pos _))
    have : n ≤ g_tc n := by
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * (C_tc * (Nat.log 2 n + 1) ^ b) := Nat.mul_le_mul_left n h1
        _ = g_tc n := by simp only [g_tc]; ring
    omega
  -- Get hard function `f` and its `TC⁰` circuit `T` from `SymAndHypothesis`, then collapse NOTs.
  obtain ⟨f, ⟨T, hTf, hTdep, hTsize, hTfan⟩, hflb⟩ := hNH n hn_geNH
  obtain ⟨T_norm, hTnorm_eval, hTnorm_dep, hTnorm_size, hTnorm_fan⟩ := collapseNotCircuit T
  have hTnorm_f : T_norm.Computes (Unbounded.extInterpretation majority) (single f) :=
    fun x => (congrFun (hTnorm_eval majority) x).trans (hTf x)
  have hTnorm_fanM : T_norm.FanInAtMost M :=
    hTnorm_fan M (by omega) (program_fanInAtMost_mono hTfan hgtc_le_M)
  obtain ⟨C_norm, hCnorm_eval, hCnorm_dep, hCnorm_size, _⟩ := collapseNotCircuit C
  have hCnorm_maj :
      C_norm.Computes (Unbounded.extInterpretation (modGate m)) (single (majority M)) :=
    fun x => (congrFun (hCnorm_eval (modGate m)) x).trans (hC x)
  obtain ⟨D, hDeval, hDdep, hDsize⟩ :=
    substitute_majority_in_tc0 T_norm hTnorm_fanM C_norm hCnorm_maj
  have hDdep_le : D.depth ≤ 12 * c * d := by
    have h1 : T_norm.depth ≤ 3 * c := by linarith [Nat.mul_le_mul_left 2 hTdep]
    have h2 : C_norm.depth + 1 ≤ 4 * d := by linarith [Nat.mul_le_mul_left 2 hCdep]
    calc D.depth ≤ T_norm.depth * (C_norm.depth + 1) := hDdep
      _ ≤ (3 * c) * (4 * d) := Nat.mul_le_mul h1 h2
      _ = 12 * c * d := by ring
  -- Collapse `D` to a `SymAnd (Fin n)` circuit `C'`.
  obtain ⟨C', hC'eval, _, hC'size⟩ := exists_symAnd_linearized_of_acc0 D hm
  have hC'f : C'.eval = f := by
    rw [hC'eval, hDeval]; funext x
    have := congrFun (hTnorm_f x) 0
    simpa [single_apply] using this
  have hlb := hflb C' hC'f
  -- Upper bound `ℓ = Nat.log 2 (n + D.size) + 1 ≤ K_ell * M ^ expRd`.
  set ℓ := Nat.log 2 (n + D.size) + 1
  set B := 3 * ℓ + 2 * (m + 1) + 4
  set Ddeg := 2 * ℓ + 2 + (m + 1) ^ 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 ≤ M)
  have hM_rpow_ge10 : (10 : ℝ) ≤ (M : ℝ) ^ expRd := by
    calc (10 : ℝ) ≤ (n : ℝ) ^ expRd := hNM1 n hn_geM1
      _ ≤ (M : ℝ) ^ expRd :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_le_M) hexpRd_pos.le
  have hDsize_real :
      ((n + D.size : ℕ) : ℝ) ≤ 13 * (M : ℝ) ^ 2 * Real.exp ((M : ℝ) ^ expRd) := by
    have hTnorm_M : T_norm.size ≤ 3 * M := by
      have : T.size ≤ M := hTsize.trans hgtc_le_M; omega
    have h1 : n + D.size ≤ M + 2 + 3 * M * (M + 2 * C.size + 1) := by
      have hmul := Nat.mul_le_mul hTnorm_M (Nat.add_le_add_right hCnorm_size 1); omega
    have h1R : ((n + D.size : ℕ) : ℝ) ≤
        (M : ℝ) + 2 + 3 * (M : ℝ) * ((M : ℝ) + 2 * (C.size : ℝ) + 1) := by exact_mod_cast h1
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((M : ℝ) ^ expRd) :=
      Real.one_le_exp (Real.rpow_nonneg hM_pos.le _)
    have hC_le : (C.size : ℝ) ≤ Real.exp ((M : ℝ) ^ expRd) := hlt.le
    have hM_inner :
        (M : ℝ) + 2 * (C.size : ℝ) + 1 ≤ 4 * (M : ℝ) * Real.exp ((M : ℝ) ^ expRd) := by
      have hM1e : (M : ℝ) + 1 ≤ 2 * (M : ℝ) * Real.exp ((M : ℝ) ^ expRd) :=
        (show (M : ℝ) + 1 ≤ 2 * (M : ℝ) by linarith only [hM_ge4]).trans
          ((mul_one _).symm.le.trans
            (mul_le_mul_of_nonneg_left hexp_ge1 (by linarith only [hM_pos])))
      have hCe : 2 * (C.size : ℝ) ≤ 2 * (M : ℝ) * Real.exp ((M : ℝ) ^ expRd) :=
        (show 2 * (C.size : ℝ) ≤ 2 * 1 * Real.exp ((M : ℝ) ^ expRd) by
          linarith only [hC_le]).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hM_ge4]) (by linarith only [hexp_ge1]))
      linarith only [hM1e, hCe]
    have hM3 : 3 * (M : ℝ) * ((M : ℝ) + 2 * (C.size : ℝ) + 1) ≤
        12 * (M : ℝ) ^ 2 * Real.exp ((M : ℝ) ^ expRd) :=
      (mul_le_mul_of_nonneg_left hM_inner (by linarith only [hM_pos])).trans_eq (by ring)
    have hM2_le : (M : ℝ) + 2 ≤ (M : ℝ) ^ 2 * Real.exp ((M : ℝ) ^ expRd) := by
      have hsq : 4 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge4]
      exact (show (M : ℝ) + 2 ≤ (M : ℝ) ^ 2 by linarith only [hM_ge4, hsq]).trans
        ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hexp_ge1 (sq_nonneg _)))
    linarith only [h1R, hM3, hM2_le]
  have hlog_nD : Real.log ((n + D.size : ℕ) : ℝ) ≤ 5 * (M : ℝ) ^ expRd := by
    have hpos : (0 : ℝ) < ((n + D.size : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + D.size)
    have h1 : Real.log ((n + D.size : ℕ) : ℝ) ≤
        Real.log (13 * (M : ℝ) ^ 2 * Real.exp ((M : ℝ) ^ expRd)) :=
      Real.log_le_log hpos hDsize_real
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h13M_log : Real.log (13 * (M : ℝ) ^ 2) ≤ 4 * (M : ℝ) ^ expRd := by
      have h13M_le : 13 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ (4 : ℕ) := by
        have h16 : (13 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge4]
        calc 13 * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h16 (by positivity)
          _ = (M : ℝ) ^ (4 : ℕ) := by ring
      have hlog13M : Real.log (13 * (M : ℝ) ^ 2) ≤ 4 * Real.log (M : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
        exact Real.log_le_log (by positivity) h13M_le
      have hlogM_le2 : Real.log (M : ℝ) ≤ (M : ℝ) ^ (expRd / 2) / (expRd / 2) :=
        real_log_le_rpow_div hM_pos (by positivity)
      have hhalf : (M : ℝ) ^ (expRd / 2) * (M : ℝ) ^ (expRd / 2) = (M : ℝ) ^ expRd := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      have hbig : 1 / (expRd / 2) ≤ (M : ℝ) ^ (expRd / 2) := by
        have h1' : 12 * K_M ^ (1 / 2 : ℝ) / (expRd / 2) ≤ (n : ℝ) ^ (expRd / 2) :=
          hNlogM n hn_geLogM
        have hKM_half_ge1 : (1 : ℝ) ≤ K_M ^ (1 / 2 : ℝ) := Real.one_le_rpow hKM_ge1 (by norm_num)
        have hnum : (1 : ℝ) ≤ 12 * K_M ^ (1 / 2 : ℝ) := by linarith
        have hdiv : 1 / (expRd / 2) ≤ 12 * K_M ^ (1 / 2 : ℝ) / (expRd / 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        exact hdiv.trans (h1'.trans (Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hn_le_M) (by positivity)))
      have hlogM_rpow : Real.log (M : ℝ) ≤ (M : ℝ) ^ expRd := by
        calc Real.log (M : ℝ)
            ≤ (M : ℝ) ^ (expRd / 2) * (1 / (expRd / 2)) := by
              rw [mul_one_div]; exact hlogM_le2
          _ ≤ (M : ℝ) ^ (expRd / 2) * (M : ℝ) ^ (expRd / 2) :=
              mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hM_pos.le _)
          _ = (M : ℝ) ^ expRd := hhalf
      linarith
    linarith
  have hell_le : (ℓ : ℝ) ≤ K_ell * (M : ℝ) ^ expRd := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (n + D.size)) ≤ ((n + D.size : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + D.size ≠ 0)
    have hlog1 : (Nat.log 2 (n + D.size) : ℝ) * Real.log 2 ≤ Real.log ((n + D.size : ℕ) : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2 : (Nat.log 2 (n + D.size) : ℝ) ≤ 5 * (M : ℝ) ^ expRd / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).2 (hlog1.trans hlog_nD)
    have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ expRd / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hlog2_lt1 : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
        linarith
      linarith
    have hell_eq : (ℓ : ℝ) = (Nat.log 2 (n + D.size) : ℝ) + 1 := by
      simp only [ℓ]; push_cast; rfl
    rw [hell_eq]
    calc (Nat.log 2 (n + D.size) : ℝ) + 1
        ≤ 5 * (M : ℝ) ^ expRd / Real.log 2 + (M : ℝ) ^ expRd / Real.log 2 := by linarith
      _ = K_ell * (M : ℝ) ^ expRd := by simp only [K_ell]; ring
  -- Now bound `log₂(C'.size) = (12 * B * m * Ddeg) ^ (D.depth * (r + 1)) * (2 * ℓ + 2)`.
  have hell_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hB_le : (B : ℝ) ≤ (9 + 2 * (m + 1) : ℝ) * (ℓ : ℝ) := by
    have hBeq : (B : ℝ) = 3 * (ℓ : ℝ) + (2 * ((m : ℝ) + 1) + 4) := by
      simp only [B]; push_cast; ring
    have hmul : (2 * ((m : ℝ) + 1) + 4) * 1 ≤ (2 * ((m : ℝ) + 1) + 4) * (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_left hell_ge1 (by positivity)
    linarith only [hBeq, hmul, hell_ge1]
  have hDdeg_le : (Ddeg : ℝ) ≤ (4 + ((m + 1) ^ 2 : ℕ) : ℝ) * (ℓ : ℝ) := by
    have hDeq : (Ddeg : ℝ) = 2 * (ℓ : ℝ) + (2 + (((m + 1) ^ 2 : ℕ) : ℝ)) := by
      simp only [Ddeg]; push_cast; ring
    have hmul : (2 + (((m + 1) ^ 2 : ℕ) : ℝ)) * 1 ≤ (2 + (((m + 1) ^ 2 : ℕ) : ℝ)) * (ℓ : ℝ) :=
      mul_le_mul_of_nonneg_left hell_ge1 (by positivity)
    linarith only [hDeq, hmul, hell_ge1]
  have hfac_le : ((12 * B * m * Ddeg : ℕ) : ℝ) ≤ K_base * (ℓ : ℝ) ^ 2 := by
    have hcast : ((12 * B * m * Ddeg : ℕ) : ℝ) = 12 * (B : ℝ) * (m : ℝ) * (Ddeg : ℝ) := by
      push_cast; ring
    rw [hcast]
    have h1 : 12 * (B : ℝ) * (m : ℝ) * (Ddeg : ℝ) ≤
        12 * ((9 + 2 * (m + 1) : ℝ) * (ℓ : ℝ)) * (m : ℝ) *
          ((4 + ((m + 1) ^ 2 : ℕ) : ℝ) * (ℓ : ℝ)) := by gcongr
    calc 12 * (B : ℝ) * (m : ℝ) * (Ddeg : ℝ)
        ≤ 12 * ((9 + 2 * (m + 1) : ℝ) * (ℓ : ℝ)) * (m : ℝ) *
            ((4 + ((m + 1) ^ 2 : ℕ) : ℝ) * (ℓ : ℝ)) := h1
      _ = K_base * (ℓ : ℝ) ^ 2 := by simp only [K_base]; ring
  have hdep_mul : D.depth * (r + 1) ≤ E := Nat.mul_le_mul_right (r + 1) hDdep_le
  have hbase_ge1 : (1 : ℝ) ≤ K_base * (ℓ : ℝ) ^ 2 := by
    have hK1 : (1 : ℝ) ≤ K_base := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hA : (1 : ℝ) ≤ 9 + 2 * ((m : ℝ) + 1) := by linarith
      have hB' : (1 : ℝ) ≤ 4 + (((m + 1) ^ 2 : ℕ) : ℝ) := by
        linarith [show (0 : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) by positivity]
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ 12 * (9 + 2 * ((m : ℝ) + 1)) * (m : ℝ) * (4 + (((m + 1) ^ 2 : ℕ) : ℝ)) := by
          gcongr; norm_num
        _ = K_base := rfl
    have hℓ2 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 := one_le_pow₀ hell_ge1
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ K_base * (ℓ : ℝ) ^ 2 := mul_le_mul hK1 hℓ2 zero_le_one (by positivity)
  have hexp_bound : (((12 * B * m * Ddeg) ^ (D.depth * (r + 1)) * (2 * ℓ + 2) : ℕ) : ℝ) ≤
      K_base ^ E * 4 * (ℓ : ℝ) ^ (2 * E + 1) := by
    have hcast : (((12 * B * m * Ddeg) ^ (D.depth * (r + 1)) * (2 * ℓ + 2) : ℕ) : ℝ) =
        ((12 * B * m * Ddeg : ℕ) : ℝ) ^ (D.depth * (r + 1)) * (2 * (ℓ : ℝ) + 2) := by
      push_cast; rfl
    rw [hcast]
    have hpow1 : ((12 * B * m * Ddeg : ℕ) : ℝ) ^ (D.depth * (r + 1)) ≤
        (K_base * (ℓ : ℝ) ^ 2) ^ E :=
      (pow_le_pow_left₀ (by positivity) hfac_le _).trans
        (pow_le_pow_right₀ hbase_ge1 hdep_mul)
    have hpow2 : (K_base * (ℓ : ℝ) ^ 2) ^ E = K_base ^ E * (ℓ : ℝ) ^ (2 * E) := by
      rw [mul_pow, ← pow_mul]
    have hlin : 2 * (ℓ : ℝ) + 2 ≤ 4 * (ℓ : ℝ) := by linarith
    calc ((12 * B * m * Ddeg : ℕ) : ℝ) ^ (D.depth * (r + 1)) * (2 * (ℓ : ℝ) + 2)
        ≤ (K_base ^ E * (ℓ : ℝ) ^ (2 * E)) * (4 * (ℓ : ℝ)) := by
          rw [← hpow2]; exact mul_le_mul hpow1 hlin (by positivity) (by positivity)
      _ = K_base ^ E * 4 * (ℓ : ℝ) ^ (2 * E + 1) := by rw [pow_succ]; ring
  -- Bound `(M : ℝ) ^ expRd ≤ K_M ^ expRd * (n : ℝ) ^ ((3 / 2) * expRd)`.
  have hM_le_n : (M : ℝ) ≤ K_M * (n : ℝ) ^ (3 / 2 : ℝ) :=
    (by exact_mod_cast hM_lt_succ.le : (M : ℝ) ≤ (g_tc (n + 1) : ℝ)).trans
      (hgtc_succ_le n (by omega))
  have hMrpow_le : (M : ℝ) ^ expRd ≤ K_M ^ expRd * (n : ℝ) ^ ((3 / 2 : ℝ) * expRd) := by
    calc (M : ℝ) ^ expRd
        ≤ (K_M * (n : ℝ) ^ (3 / 2 : ℝ)) ^ expRd :=
          Real.rpow_le_rpow hM_pos.le hM_le_n hexpRd_pos.le
      _ = K_M ^ expRd * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ expRd :=
          Real.mul_rpow hKM_pos.le (Real.rpow_nonneg (by positivity) _)
      _ = K_M ^ expRd * (n : ℝ) ^ ((3 / 2 : ℝ) * expRd) := by
          rw [← Real.rpow_mul (by positivity)]
  have hell_n : (ℓ : ℝ) ≤ (K_ell * K_M ^ expRd) * (n : ℝ) ^ ((3 / 2 : ℝ) * expRd) := by
    calc (ℓ : ℝ) ≤ K_ell * (M : ℝ) ^ expRd := hell_le
      _ ≤ K_ell * (K_M ^ expRd * (n : ℝ) ^ ((3 / 2 : ℝ) * expRd)) := by gcongr
      _ = (K_ell * K_M ^ expRd) * (n : ℝ) ^ ((3 / 2 : ℝ) * expRd) := by ring
  have hell_pow_n : (ℓ : ℝ) ^ (2 * E + 1) ≤
      (K_ell * K_M ^ expRd) ^ (2 * E + 1) * (n : ℝ) ^ q := by
    calc (ℓ : ℝ) ^ (2 * E + 1)
        ≤ ((K_ell * K_M ^ expRd) * (n : ℝ) ^ ((3 / 2 : ℝ) * expRd)) ^ (2 * E + 1) :=
          pow_le_pow_left₀ (by positivity) hell_n _
      _ = (K_ell * K_M ^ expRd) ^ (2 * E + 1) *
            ((n : ℝ) ^ ((3 / 2 : ℝ) * expRd)) ^ (2 * E + 1) := mul_pow _ _ _
      _ = (K_ell * K_M ^ expRd) ^ (2 * E + 1) *
            (n : ℝ) ^ (((2 * E + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) * expRd)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _) (2 * E + 1), ← Real.rpow_mul (by positivity),
            mul_comm ((3 / 2 : ℝ) * expRd)]
      _ ≤ (K_ell * K_M ^ expRd) ^ (2 * E + 1) * (n : ℝ) ^ q := by
          gcongr
          · exact_mod_cast (by omega : 1 ≤ n)
          · have h1 : ((2 * E + 1 : ℕ) : ℝ) ≤ ((49 * c * r * d : ℕ) : ℝ) := by
              exact_mod_cast hE_le
            have hq' : q = ((49 * c * r * d : ℕ) : ℝ) * ((3 / 2 : ℝ) * expRd) := by
              simp only [q, expRd]; ring
            rw [hq']
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
  -- Final contradiction: `(C'.size : ℝ) ≤ exp(K_all * n ^ q) ≤ exp(n ^ k⁻¹) < (C'.size : ℝ)`!
  have hC'size_exp : (C'.size : ℝ) ≤ Real.exp (K_all * (n : ℝ) ^ q) := by
    set S_exp := (12 * B * m * Ddeg) ^ (D.depth * (r + 1)) * (2 * ℓ + 2)
    have h1 : (C'.size : ℝ) ≤ (2 : ℝ) ^ S_exp := by exact_mod_cast hC'size
    have h2 : (2 : ℝ) ^ S_exp = Real.exp ((S_exp : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    refine h1.trans (h2.le.trans (Real.exp_le_exp.2 ?_))
    have h3 : (S_exp : ℝ) ≤
        K_base ^ E * 4 * ((K_ell * K_M ^ expRd) ^ (2 * E + 1) * (n : ℝ) ^ q) :=
      hexp_bound.trans (mul_le_mul_of_nonneg_left hell_pow_n (by positivity))
    have h4 : (S_exp : ℝ) * Real.log 2 ≤
        Real.log 2 * (K_base ^ E * 4 * (K_ell * K_M ^ expRd) ^ (2 * E + 1)) * (n : ℝ) ^ q := by
      calc (S_exp : ℝ) * Real.log 2
          = Real.log 2 * (S_exp : ℝ) := mul_comm _ _
        _ ≤ Real.log 2 * (K_base ^ E * 4 * ((K_ell * K_M ^ expRd) ^ (2 * E + 1) * (n : ℝ) ^ q)) :=
            mul_le_mul_of_nonneg_left h3 hlog2_pos.le
        _ = Real.log 2 * (K_base ^ E * 4 * (K_ell * K_M ^ expRd) ^ (2 * E + 1)) * (n : ℝ) ^ q := by
            ring
    have h5 : (0 : ℝ) ≤ (n : ℝ) ^ q := Real.rpow_nonneg (by positivity) q
    have h6 : Real.log 2 * (K_base ^ E * 4 * (K_ell * K_M ^ expRd) ^ (2 * E + 1)) ≤ K_all := by
      simp only [K_all]; linarith
    exact h4.trans (mul_le_mul_of_nonneg_right h6 h5)
  have hKall_n : K_all * (n : ℝ) ^ q ≤ 1 * (n : ℝ) ^ k⁻¹ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : K_all ≤ (n : ℝ) ^ (k⁻¹ - q) := hNgap n hn_geGap
    calc K_all * (n : ℝ) ^ q
        ≤ (n : ℝ) ^ (k⁻¹ - q) * (n : ℝ) ^ q :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le q)
      _ = (n : ℝ) ^ (k⁻¹ - q + q) := (Real.rpow_add hn_pos _ _).symm
      _ = 1 * (n : ℝ) ^ k⁻¹ := by ring_nf
  exact not_lt_of_ge (hC'size_exp.trans (Real.exp_le_exp.2 hKall_n)) hlb

end Papers.lipics_itcs_2022_38
