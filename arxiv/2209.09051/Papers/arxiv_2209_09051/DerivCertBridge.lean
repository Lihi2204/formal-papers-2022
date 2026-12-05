module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.CodeExamples

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extended Coordinate Bitmask Bridge and Derivative Rank Certificates

Kernel-verified bitmask bridge for extended cyclic coordinates (`extCoordEquiv`,
`vecOfExtMask`), `GF(2^m)` translation tables (`buildAddConstTab`, `checkAddConstTab`),
directional derivative masks (`derivMask`), extended cyclic shift generators
(`shiftCodewordMask`), and rank/kernel certificate theorems
(`finrank_minimalDerivativeDescendant_of_cert`) for `arXiv:2209.09051v1` (*"Derivative
Descendants of Cyclic Codes and Derivative Decoding"*, Bin Zhang and Qin Huang), strictly
inside `namespace Papers.«arxiv-2209.09051»`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Extended coordinate bitmask bridge and fast derivative rank certificates -/

section DerivCertBridge

/-- Equivalence sending `none ↦ 0` (`∞`) and `some i ↦ i + 1` in `Fin (n + 1)`. -/
def extCoordEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => 0
    | some i => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
  invFun j := if h : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
  left_inv
    | none => rfl
    | some i => by simp
  right_inv j := by
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k => simp

theorem extCoordEquiv_def (n : ℕ) :
    extCoordEquiv n =
      { toFun := fun x ↦ match x with
          | none => 0 | some i => ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
        invFun := fun j ↦ if h : j.1 = 0 then none else some ⟨j.1 - 1, by omega⟩
        left_inv := fun x ↦ by cases x <;> simp
        right_inv := fun ⟨k, hk⟩ ↦ by cases k <;> simp } := (rfl)

@[simp] theorem extCoordEquiv_none (n : ℕ) : extCoordEquiv n none = 0 := (rfl)
@[simp] theorem extCoordEquiv_some (n : ℕ) (i : Fin n) :
    (extCoordEquiv n (some i)).1 = i.1 + 1 := (rfl)

/-- Binary vector `Option (Fin n) → ZMod 2` encoded by bitmask `x` via `extCoordEquiv n`. -/
def vecOfExtMask (n x : ℕ) : Option (Fin n) → ZMod 2 :=
  fun p ↦ vecOfNat (n + 1) x (extCoordEquiv n p)

theorem vecOfExtMask_def (n x : ℕ) :
    vecOfExtMask n x = fun p ↦ vecOfNat (n + 1) x (extCoordEquiv n p) := (rfl)

@[simp] theorem vecOfExtMask_none (n x : ℕ) :
    vecOfExtMask n x none = if x.testBit 0 then 1 else 0 := by
  simp [vecOfExtMask]

@[simp] theorem vecOfExtMask_some (n x : ℕ) (i : Fin n) :
    vecOfExtMask n x (some i) = if x.testBit (i.1 + 1) then 1 else 0 := by
  simp [vecOfExtMask]

theorem funCongrLeft_symm_vecOfExtMask (n x : ℕ) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (extCoordEquiv n).symm (vecOfExtMask n x) =
      vecOfNat (n + 1) x := by
  ext j; simp [vecOfExtMask]

/-- Bitmask representation of a list of bit positions `xs`. -/
@[expose] def maskOfExps (xs : List ℕ) : ℕ :=
  xs.foldl (fun a e ↦ a ||| (1 <<< e)) 0

private lemma testBit_foldl_or (xs : List ℕ) (acc t : ℕ) :
    (xs.foldl (fun a e ↦ a ||| (1 <<< e)) acc).testBit t =
      (acc.testBit t || decide (t ∈ xs)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hxt : x = t
    · subst hxt; simp
    · have hfl : (decide (x ≤ t) && (1 : ℕ).testBit (t - x)) = false := by
        by_cases hle : x ≤ t
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - x ≠ 0)
          simp [hle, hd, Nat.testBit_succ]
        · simp [hle]
      simp [hfl, List.mem_cons, Ne.symm hxt]

theorem testBit_maskOfExps (xs : List ℕ) (t : ℕ) :
    (maskOfExps xs).testBit t = decide (t ∈ xs) := by
  simpa [maskOfExps] using testBit_foldl_or xs 0 t

private lemma maskOfExps_lt_two_pow :
    ∀ {xs : List ℕ} {d : ℕ}, (∀ e ∈ xs, e < d) → maskOfExps xs < 2 ^ d := by
  have hgen : ∀ (xs : List ℕ) (d acc : ℕ), acc < 2 ^ d → (∀ e ∈ xs, e < d) →
      xs.foldl (fun a e ↦ a ||| (1 <<< e)) acc < 2 ^ d := fun xs d ↦ by
    induction xs with
    | nil => intro acc h _; exact h
    | cons x xs ih =>
      intro acc hacc hlt
      rw [List.foldl_cons]
      refine ih _ (Nat.or_lt_two_pow hacc ?_) fun e he ↦ hlt e (List.mem_cons_of_mem _ he)
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (hlt x List.mem_cons_self)
  intro xs d hlt; exact hgen xs d 0 (Nat.two_pow_pos d) hlt

private noncomputable def polyOfMask (m u : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range m,
    Polynomial.C (if u.testBit i then (1 : ZMod 2) else 0) * (Polynomial.X : (ZMod 2)[X]) ^ i

private lemma polyOfMask_zero (m : ℕ) : polyOfMask m 0 = 0 := by
  simp [polyOfMask]

private lemma polyOfMask_one {m : ℕ} (hm : 1 ≤ m) : polyOfMask m 1 = 1 := by
  rw [polyOfMask, ← Nat.sub_add_cancel hm, add_comm, Finset.sum_range_add]
  have h0 : (1 : ℕ).testBit 0 = true := by decide
  have hrest : ∀ i ∈ Finset.range (m - 1), (1 : ℕ).testBit (1 + i) = false := fun i _ ↦ by
    rw [add_comm]; simp [Nat.testBit_succ]
  rw [Finset.sum_range_one, h0]; simp only [↓reduceIte, map_one, pow_zero, mul_one]
  rw [Finset.sum_eq_zero fun i hi ↦ by simp [hrest i hi], add_zero]

private lemma polyOfMask_xor (m u v : ℕ) :
    polyOfMask m (u ^^^ v) = polyOfMask m u + polyOfMask m v := by
  simp only [polyOfMask, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul, ← map_add, Nat.testBit_xor]
  cases u.testBit i <;> cases v.testBit i <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

private lemma polyOfMask_maskOfExps {m : ℕ} {xs : List ℕ} (hs : sortedDesc xs = true)
    (hlt : ∀ e ∈ xs, e < m) :
    polyOfMask m (maskOfExps xs) = polyOfExps xs := by
  rw [polyOfMask, polyOfExps_eq_sum_toFinset (nodup_of_sortedDesc hs)]
  simp only [apply_ite Polynomial.C, map_one, map_zero, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  have hset : (Finset.range m).filter (fun i ↦ (maskOfExps xs).testBit i = true) = xs.toFinset := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, testBit_maskOfExps, decide_eq_true_eq,
      List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt i h, h⟩⟩
  rw [hset]

/-- Multiplication by `X` of a field-element bitmask `u < 2 ^ m` modulo `pMask = mask(X^m + pTail)`.
-/
@[expose] def mulXMask (m pMask u : ℕ) : ℕ :=
  let s := u <<< 1
  if (s &&& (1 <<< m)) != 0 then s ^^^ pMask else s

private lemma polyOfMask_shiftLeft_one (m u : ℕ) :
    polyOfMask (m + 1) (u <<< 1) = Polynomial.X * polyOfMask m u := by
  rw [polyOfMask, polyOfMask, Finset.mul_sum, Finset.sum_range_succ']
  have h0 : ((u <<< 1).testBit 0) = false := by
    rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
  rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbit : (u <<< 1).testBit (i + 1) = u.testBit i := by
    rw [Nat.testBit_shiftLeft]; simp
  rw [hbit]; simp [pow_succ']

private lemma mulXMask_spec {m : ℕ} {pTail : List ℕ} (hp : sortedDesc (m :: pTail) = true)
    {u : ℕ} (hu : u < 2 ^ m) :
    let pMask := maskOfExps (m :: pTail)
    let P := polyOfExps (m :: pTail)
    mulXMask m pMask u < 2 ^ m ∧
      AdjoinRoot.mk P (polyOfMask m (mulXMask m pMask u)) =
        AdjoinRoot.root P * AdjoinRoot.mk P (polyOfMask m u) := by
  set pMask := maskOfExps (m :: pTail)
  set P := polyOfExps (m :: pTail)
  have hpm_lt : pMask < 2 ^ (m + 1) := maskOfExps_lt_two_pow fun e he ↦
    (List.mem_cons.mp he).elim (fun h ↦ by omega)
      fun he' ↦ by have := (sortedDesc_cons_iff.mp hp).1 e he'; omega
  have hP_eq : polyOfMask (m + 1) pMask = P :=
    polyOfMask_maskOfExps hp fun e he ↦ (List.mem_cons.mp he).elim (fun h ↦ by omega)
      fun he' ↦ by have := (sortedDesc_cons_iff.mp hp).1 e he'; omega
  have hs_lt : u <<< 1 < 2 ^ (m + 1) := by
    rw [Nat.shiftLeft_eq, pow_succ]; omega
  have h_test : ∀ {x : ℕ}, x < 2 ^ (m + 1) → x.testBit m = false →
      x < 2 ^ m ∧ polyOfMask m x = polyOfMask (m + 1) x := by
    intro x hx hbit
    have hx' : x < 2 ^ m := by
      rw [Nat.lt_two_pow_iff_bitSupport_subset_range]; intro t ht
      have ht1 := Finset.mem_range.mp (Nat.lt_two_pow_iff_bitSupport_subset_range.mp hx ht)
      have htb := Nat.mem_bitSupport_iff.mp ht
      have hne : t ≠ m := fun heq ↦ by rw [heq, hbit] at htb; simp at htb
      exact Finset.mem_range.mpr (by omega)
    refine ⟨hx', ?_⟩
    rw [polyOfMask, polyOfMask, Finset.sum_range_succ, hbit]
    simp
  have hbit_m : (u <<< 1).testBit m = false ↔ ((u <<< 1) &&& (1 <<< m)) = 0 := by
    constructor
    · intro hb
      refine Nat.eq_of_testBit_eq fun t ↦ ?_
      rw [Nat.testBit_and, Nat.zero_testBit,
        show (1 <<< m).testBit t = decide (t = m) by
          rw [Nat.testBit_shiftLeft]
          by_cases htm : t = m
          · subst htm; simp
          · by_cases hle : m ≤ t
            · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - m ≠ 0)
              simp [hle, hd, Nat.testBit_succ, htm]
            · simp [hle, htm]]
      by_cases htm : t = m
      · subst htm; rw [hb]; simp
      · simp [htm]
    · intro h0
      have htb := congrArg (fun z : ℕ ↦ z.testBit m) h0
      rw [Nat.testBit_and, Nat.testBit_shiftLeft (x := 1), Nat.zero_testBit] at htb
      simpa using htb
  dsimp only [mulXMask]; split_ifs with hif
  · simp only [bne_iff_ne, ne_eq] at hif
    have h1 : (u <<< 1).testBit m = true := by
      cases hb : (u <<< 1).testBit m
      · exact absurd (hbit_m.mp hb) hif
      · rfl
    have hp_bit : pMask.testBit m = true := by
      rw [testBit_maskOfExps]; simp
    have hxor_lt : (u <<< 1) ^^^ pMask < 2 ^ (m + 1) := Nat.xor_lt_two_pow hs_lt hpm_lt
    have hxor_bit : ((u <<< 1) ^^^ pMask).testBit m = false := by
      rw [Nat.testBit_xor, h1, hp_bit]; rfl
    obtain ⟨hlt_res, heq_res⟩ := h_test hxor_lt hxor_bit
    refine ⟨hlt_res, ?_⟩
    rw [heq_res, polyOfMask_xor, polyOfMask_shiftLeft_one, hP_eq,
      map_add, AdjoinRoot.mk_self, add_zero, map_mul, AdjoinRoot.mk_X]
  · simp only [bne_iff_ne, ne_eq, not_not] at hif
    obtain ⟨hlt_res, heq_res⟩ := h_test hs_lt (hbit_m.mpr hif)
    refine ⟨hlt_res, ?_⟩
    rw [heq_res, polyOfMask_shiftLeft_one, map_mul, AdjoinRoot.mk_X]

/-- Power-table builder `[mask(1), mask(α), ..., mask(α^(k-1))]` via repeated `mulXMask`. -/
@[expose] def buildPowTabAux (m pMask cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => cur :: buildPowTabAux m pMask (mulXMask m pMask cur) k

/-- Precomputed bitmasks `[mask(α^0), ..., mask(α^(2^m - 2))]` in `GF(2^m)`. -/
@[expose] def buildPowTab (m pMask : ℕ) : List ℕ :=
  buildPowTabAux m pMask 1 (2 ^ m - 1)

private lemma buildPowTabAux_spec {m : ℕ} (hm : 1 ≤ m) {pTail : List ℕ}
    (hp : sortedDesc (m :: pTail) = true) :
    ∀ (k cur d : ℕ), cur < 2 ^ m → AdjoinRoot.mk (polyOfExps (m :: pTail))
        (polyOfMask m cur) = AdjoinRoot.root (polyOfExps (m :: pTail)) ^ d →
      (buildPowTabAux m (maskOfExps (m :: pTail)) cur k).length = k ∧
        ∀ i (hi : i < (buildPowTabAux m (maskOfExps (m :: pTail)) cur k).length),
          (buildPowTabAux m (maskOfExps (m :: pTail)) cur k)[i] < 2 ^ m ∧
            AdjoinRoot.mk (polyOfExps (m :: pTail))
                (polyOfMask m (buildPowTabAux m (maskOfExps (m :: pTail)) cur k)[i]) =
              AdjoinRoot.root (polyOfExps (m :: pTail)) ^ (d + i)
  | 0, cur, d, _, _ => ⟨rfl, fun i hi ↦ by simp [buildPowTabAux] at hi⟩
  | k + 1, cur, d, hcur_lt, hcur_mk => by
    obtain ⟨hnext_lt, hnext_mk⟩ := mulXMask_spec hp hcur_lt
    have hrec := buildPowTabAux_spec hm hp k (mulXMask m (maskOfExps (m :: pTail)) cur) (d + 1)
      hnext_lt (by rw [hnext_mk, hcur_mk, pow_succ'])
    refine ⟨by simp [buildPowTabAux, hrec.1], fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa [buildPowTabAux] using ⟨hcur_lt, hcur_mk⟩
    | succ i =>
      have hi' : i < (buildPowTabAux m (maskOfExps (m :: pTail))
          (mulXMask m (maskOfExps (m :: pTail)) cur) k).length := by
        simpa [buildPowTabAux] using hi
      have hres := hrec.2 i hi'
      rw [show d + 1 + i = d + (i + 1) by omega] at hres
      simpa [buildPowTabAux] using hres

/-- Checks a lookup table `tab` of length `2^m` representing `z ↦ z + β` on `Option (Fin n)`. -/
@[expose] def checkAddConstTab (m pMask betaMask : ℕ) (tab : List ℕ) : Bool :=
  let pt := buildPowTab m pMask
  let ptArr := pt.toArray
  let n := 2 ^ m - 1
  (tab.length == n + 1) && (tab.all (· < n + 1)) &&
  match tab with
  | [] => false
  | t0 :: rest =>
    (if betaMask == 0 then t0 == 0 else 0 < t0 && t0 ≤ n && ptArr[t0 - 1]! == betaMask) &&
    ((List.zip pt rest).all fun (v, j) ↦
      if j == 0 then v == betaMask else 0 < j && j ≤ n && (v ^^^ betaMask == ptArr[j - 1]!))

/-- Computes the lookup table `z ↦ z + β` on `Option (Fin (2^m - 1))` using `buildPowTab`. -/
@[expose] def buildAddConstTab (m pMask betaMask : ℕ) : List ℕ :=
  let pt := buildPowTab m pMask
  let n := 2 ^ m - 1
  let invArr := (List.range n).foldl (fun (arr : Array ℕ) i ↦ arr.set! pt[i]! (i + 1))
    (Array.replicate (2 ^ m) 0)
  invArr[betaMask]! :: pt.map fun v ↦ invArr[v ^^^ betaMask]!

private lemma checkAddConstTab_spec {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m) {pTail : List ℕ}
    (hp : sortedDesc (m :: pTail) = true)
    [Fact (Irreducible (polyOfExps (m :: pTail)))]
    [Fintype (AdjoinRoot (polyOfExps (m :: pTail)))]
    (hcard : Fintype.card (AdjoinRoot (polyOfExps (m :: pTail))) = (2 ^ m - 1) + 1)
    (hα : IsPrimitiveRoot (AdjoinRoot.root (polyOfExps (m :: pTail))) (2 ^ m - 1))
    (betaMask : ℕ) (tab : List ℕ)
    (htab : checkAddConstTab m (maskOfExps (m :: pTail)) betaMask tab = true) :
    let P := polyOfExps (m :: pTail)
    let β := AdjoinRoot.mk P (polyOfMask m betaMask)
    tab.length = (2 ^ m - 1) + 1 ∧
      ∀ x : Option (Fin (2 ^ m - 1)),
        (extCoordEquiv (2 ^ m - 1) ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β))).1 =
          tab[(extCoordEquiv (2 ^ m - 1) x).1]! := by
  dsimp only
  let pt := buildPowTab m (maskOfExps (m :: pTail))
  have h1_mk : AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m 1) =
      (AdjoinRoot.root (polyOfExps (m :: pTail))) ^ 0 := by
    rw [polyOfMask_one hm, map_one, pow_zero]
  have hpt := buildPowTabAux_spec hm hp (2 ^ m - 1) 1 0 (Nat.one_lt_two_pow (by omega)) h1_mk
  change pt.length = 2 ^ m - 1 ∧ ∀ i (hi : i < pt.length),
    pt[i] < 2 ^ m ∧ AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m pt[i]) =
      AdjoinRoot.root (polyOfExps (m :: pTail)) ^ (0 + i) at hpt
  simp only [checkAddConstTab, Bool.and_eq_true, beq_iff_eq] at htab
  rcases htab with ⟨⟨hlen, _⟩, hbody⟩
  rcases tab with _ | ⟨t0, rest⟩
  · simp at hlen
  · simp only [Bool.and_eq_true] at hbody
    rcases hbody with ⟨ht0, hzip⟩
    have hrest_len : rest.length = 2 ^ m - 1 := by simp at hlen; omega
    refine ⟨hlen, fun x ↦ ?_⟩
    rcases x with _ | i
    · simp only [extCoordEquiv_none, Fin.coe_ofNat_eq_mod, Nat.zero_mod, coordEquiv_none,
        zero_add, List.getElem!_cons_zero]
      by_cases hbm0 : betaMask = 0
      · simp only [hbm0, ↓reduceIte, beq_iff_eq] at ht0
        have hβ0 : AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m betaMask) = 0 := by
          simp [hbm0, polyOfMask_zero]
        rw [hβ0, coordEquiv_symm_zero, extCoordEquiv_none, ht0]; rfl
      · simp only [hbm0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht0
        obtain ⟨⟨ht0_pos, ht0_le⟩, ht0_eq⟩ := ht0
        have hidx_lt : t0 - 1 < pt.length := by rw [hpt.1]; omega
        have hpt_get : pt.toArray[t0 - 1]! = pt[t0 - 1] := by
          simp [List.toArray, hidx_lt]
        rw [hpt_get] at ht0_eq
        have hβ_eq : AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m betaMask) =
            (AdjoinRoot.root (polyOfExps (m :: pTail))) ^ (t0 - 1) := by
          have := (hpt.2 (t0 - 1) hidx_lt).2
          rw [zero_add, ht0_eq] at this; exact this
        rw [hβ_eq, coordEquiv_symm_pow hcard hα ⟨t0 - 1, by omega⟩, extCoordEquiv_some]
        dsimp only; omega
    · simp only [extCoordEquiv_some, coordEquiv_some]
      have hi_pt : i.1 < pt.length := by rw [hpt.1]; exact i.2
      have hi_rest : i.1 < rest.length := by rw [hrest_len]; exact i.2
      have htab_get : (t0 :: rest)[i.1 + 1]! = rest[i.1] := by
        simp [hi_rest]
      rw [htab_get]
      have hzip_len : i.1 < (List.zip pt rest).length := by simp [hi_pt, hi_rest]
      have hok := (List.all_eq_true.mp hzip) (List.zip pt rest)[i.1] (List.getElem_mem hzip_len)
      rw [List.getElem_zip] at hok
      dsimp only at hok
      have hvi_eq : AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m pt[i.1]) =
          (AdjoinRoot.root (polyOfExps (m :: pTail))) ^ i.1 := by
        simpa using (hpt.2 i.1 hi_pt).2
      by_cases hj0 : rest[i.1] = 0
      · simp only [hj0, ↓reduceIte, beq_iff_eq] at hok
        have hsum0 : (AdjoinRoot.root (polyOfExps (m :: pTail))) ^ (i : ℕ) +
            AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m betaMask) = 0 := by
          rw [← hvi_eq, hok, ← two_smul (ZMod 2),
            show (2 : ZMod 2) = 0 by decide, zero_smul]
        rw [hsum0, coordEquiv_symm_zero, extCoordEquiv_none, hj0]; rfl
      · simp only [hj0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨hj_pos, hj_le⟩, hxor⟩ := hok
        have hj_lt : rest[i.1] - 1 < pt.length := by rw [hpt.1]; omega
        have hpt_get : pt.toArray[rest[i.1] - 1]! = pt[rest[i.1] - 1] := by
          simp [List.toArray, hj_lt]
        rw [hpt_get] at hxor
        have hsum_eq : (AdjoinRoot.root (polyOfExps (m :: pTail))) ^ (i : ℕ) +
            AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m betaMask) =
            (AdjoinRoot.root (polyOfExps (m :: pTail))) ^ (rest[i.1] - 1) := by
          rw [← hvi_eq, ← map_add, ← polyOfMask_xor, hxor]
          simpa using (hpt.2 (rest[i.1] - 1) hj_lt).2
        rw [hsum_eq, coordEquiv_symm_pow hcard hα ⟨rest[i.1] - 1, by omega⟩, extCoordEquiv_some]
        dsimp only; omega

/-- Tail-recursive helper computing directional derivative bitmask from translation table `tab`. -/
@[expose] def derivMaskAux (w pos acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | j :: js =>
    derivMaskAux w (pos + 1) (if w.testBit j != w.testBit pos then acc ||| (1 <<< pos) else acc) js

/-- Directional derivative bitmask computed from a verified translation table `tab`. -/
@[expose] def derivMask (w : ℕ) (tab : List ℕ) : ℕ :=
  derivMaskAux w 0 0 tab

private lemma testBit_derivMaskAux (w : ℕ) :
    ∀ (tab : List ℕ) (pos acc t : ℕ),
      (t < pos → (derivMaskAux w pos acc tab).testBit t = acc.testBit t) ∧
      (pos ≤ t → t < pos + tab.length →
        (derivMaskAux w pos acc tab).testBit t =
          (acc.testBit t || (w.testBit tab[t - pos]! != w.testBit t)))
  | [], pos, acc, t => ⟨fun _ ↦ rfl, fun h1 h2 ↦ by simp at h2; omega⟩
  | j :: js, pos, acc, t => by
    let acc' := if w.testBit j != w.testBit pos then acc ||| (1 <<< pos) else acc
    have hrec := testBit_derivMaskAux w js (pos + 1) acc' t
    refine ⟨fun hlt ↦ ?_, fun hle1 hle2 ↦ ?_⟩
    · rw [derivMaskAux, hrec.1 (by omega)]
      dsimp [acc']; split_ifs
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have : decide (pos ≤ t) = false := decide_eq_false (by omega)
        simp [this]
      · rfl
    · rw [derivMaskAux]
      by_cases htp : t = pos
      · subst htp
        rw [hrec.1 (Nat.lt_succ_self t)]
        simp only [Nat.sub_self, List.getElem!_cons_zero]
        dsimp [acc']; split_ifs with hdiff
        · simp [hdiff, Nat.testBit_or, Nat.testBit_shiftLeft]
        · simp [hdiff]
      · rw [hrec.2 (by omega) (by simp at hle2 ⊢; omega)]
        have hsub : t - pos = (t - (pos + 1)) + 1 := by omega
        have hget : (j :: js)[t - pos]! = js[t - (pos + 1)]! := by rw [hsub]; rfl
        rw [hget]
        dsimp [acc']; split_ifs
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t - pos ≠ 0)
          simp [hd, Nat.testBit_succ]
        · rfl

theorem vecOfExtMask_derivMask {K : Type*} [Field K] [Fintype K]
    {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n)
    (β : K) (tab : List ℕ) (hlen : tab.length = n + 1)
    (htab : ∀ x : Option (Fin n),
      (extCoordEquiv n ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β))).1 =
        tab[(extCoordEquiv n x).1]!)
    (w : ℕ) :
    vecOfExtMask n (derivMask w tab) =
      directionalDeriv hcard hα β (vecOfExtMask n w) := by
  ext x; rw [directionalDeriv_apply]
  have hx_lt : (extCoordEquiv n x).1 < 0 + tab.length := by
    rw [hlen, zero_add]; exact (extCoordEquiv n x).2
  have hbit := (testBit_derivMaskAux w tab 0 0 (extCoordEquiv n x).1).2 (Nat.zero_le _) hx_lt
  rw [Nat.sub_zero, ← htab x, Nat.zero_testBit, Bool.false_or] at hbit
  change vecOfNat (n + 1) (derivMask w tab) (extCoordEquiv n x) =
    vecOfNat (n + 1) w (extCoordEquiv n ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β))) -
      vecOfNat (n + 1) w (extCoordEquiv n x)
  rw [vecOfNat_apply, vecOfNat_apply, vecOfNat_apply, derivMask, hbit]
  cases w.testBit (extCoordEquiv n ((coordEquiv hcard hα).symm (coordEquiv hcard hα x + β))).1 <;>
    cases w.testBit (extCoordEquiv n x).1 <;> decide

/-- Bitmask of extended cyclic shift `i` of generator `g`: parity bit `0` plus `g <<< (1 + i)`. -/
@[expose] def shiftCodewordMask (gMask i : ℕ) : ℕ :=
  1 ||| (gMask <<< (1 + i))

private lemma shiftP_def' (s : ℕ) (xs : List ℕ) : shiftP s xs = xs.map (· + s) := (rfl)

theorem vecOfExtMask_shiftCodewordMask_mem {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {gHead : ℕ} {gTail : List ℕ}
    (hg_s : sortedDesc (gHead :: gTail) = true) (hodd : (gHead :: gTail).length % 2 = 1)
    (hdvd : polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ n - 1)
    {k : ℕ} (hk : gHead + k ≤ n) (i : Fin k) :
    vecOfExtMask n (shiftCodewordMask (maskOfExps (gHead :: gTail)) i.1) ∈
      extendedCode α (exponentSet n α (polyOfExps (gHead :: gTail))) := by
  set g := polyOfExps (gHead :: gTail)
  set gMask := maskOfExps (gHead :: gTail)
  have hsh_lt : ∀ e ∈ shiftP i.1 (gHead :: gTail), e < n := fun e he ↦ by
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have hle : t ≤ gHead := (List.mem_cons.mp ht).elim le_of_eq fun ht' ↦
      ((sortedDesc_cons_iff.mp hg_s).1 t ht').le
    omega
  have hf_deg : (polyOfExps (shiftP i.1 (gHead :: gTail))).degree < (n : WithBot ℕ) := by
    rw [polyOfExps_eq_sum_toFinset (nodup_of_sortedDesc (sortedDesc_shiftP i.1 hg_s))]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      fun e he ↦ ?_)
    rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (hsh_lt e (List.mem_toFinset.mp he))
  have hf_dvd : g ∣ polyOfExps (shiftP i.1 (gHead :: gTail)) := by
    rw [polyOfExps_shiftP]; exact dvd_mul_right g _
  have hcw : TauCeti.polyToCodeword n (polyOfExps (shiftP i.1 (gHead :: gTail))) ∈
      TauCeti.cyclicCodeOfGenPoly n g :=
    TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hf_deg hf_dvd
  rw [extendedCode_def, ← InformationTheory.Coding.cyclicCodeOfGenPoly_eq_cyclicCodeOfExponentSet
    (F := ZMod 2) hα hdvd]
  have hsum_cw : ∑ j : Fin n,
      TauCeti.polyToCodeword n (polyOfExps (shiftP i.1 (gHead :: gTail))) j = 1 := by
    rw [polyOfExps_eq_sum_toFinset (nodup_of_sortedDesc (sortedDesc_shiftP i.1 hg_s))]
    have hcoeff : ∀ j : Fin n,
        (∑ e ∈ (shiftP i.1 (gHead :: gTail)).toFinset, (Polynomial.X : (ZMod 2)[X]) ^ e).coeff j.1 =
          if j.1 ∈ (shiftP i.1 (gHead :: gTail)).toFinset then 1 else 0 := fun j ↦ by
      change (Polynomial.lcoeff (ZMod 2) j.1) _ = _
      rw [map_sum]; simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      split_ifs with hj
      · rw [Finset.sum_eq_single j.1
          (fun b _ hne ↦ by split_ifs with h <;> simp_all)
          fun hn ↦ absurd hj hn]
        simp
      · rw [Finset.sum_eq_zero]; intro b hb
        split_ifs with hbj
        · exact absurd (hbj ▸ hb) hj
        · rfl
    simp_rw [TauCeti.polyToCodeword_apply, hcoeff, Finset.sum_boole]
    have hcard_f : #((Finset.univ : Finset (Fin n)).filter fun x ↦
        x.1 ∈ (shiftP i.1 (gHead :: gTail)).toFinset) =
        (gHead :: gTail).length := by
      have hbij : #((Finset.univ : Finset (Fin n)).filter fun x ↦
          x.1 ∈ (shiftP i.1 (gHead :: gTail)).toFinset) =
          #(shiftP i.1 (gHead :: gTail)).toFinset := by
        refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun e he ↦
          ⟨⟨e, hsh_lt e (List.mem_toFinset.mp he)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
            rfl⟩
      rw [hbij, List.toFinset_card_of_nodup (nodup_of_sortedDesc (sortedDesc_shiftP i.1 hg_s)),
        shiftP_def', List.length_map]
    rw [hcard_f, ← Nat.div_add_mod (gHead :: gTail).length 2, hodd, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 by decide]
    simp
  have hvec : vecOfExtMask n (shiftCodewordMask gMask i.1) =
      TauCeti.parityExtend
        (TauCeti.polyToCodeword n (polyOfExps (shiftP i.1 (gHead :: gTail)))) := by
    ext x; rcases x with _ | j
    · rw [vecOfExtMask_none, TauCeti.parityExtend_none, hsum_cw]
      simp [shiftCodewordMask]
    · rw [vecOfExtMask_some, TauCeti.parityExtend_some, TauCeti.polyToCodeword_apply,
        polyOfExps_eq_sum_toFinset (nodup_of_sortedDesc (sortedDesc_shiftP i.1 hg_s))]
      have hj_coeff :
          (∑ e ∈ (shiftP i.1 (gHead :: gTail)).toFinset,
              (Polynomial.X : (ZMod 2)[X]) ^ e).coeff j.1 =
            if j.1 ∈ shiftP i.1 (gHead :: gTail) then 1 else 0 := by
        change (Polynomial.lcoeff (ZMod 2) j.1) _ = _; rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
        split_ifs with hj
        · rw [Finset.sum_eq_single j.1
            (fun b _ hne ↦ by split_ifs with h <;> simp_all)
            fun hn ↦ absurd (List.mem_toFinset.mpr hj) hn]
          simp
        · rw [Finset.sum_eq_zero]; intro b hb
          split_ifs with hbj
          · exact absurd (List.mem_toFinset.mp (hbj ▸ hb)) hj
          · rfl
      rw [hj_coeff]
      have hbit : (shiftCodewordMask gMask i.1).testBit (j.1 + 1) =
          decide (j.1 ∈ shiftP i.1 (gHead :: gTail)) := by
        rw [shiftCodewordMask, Nat.testBit_or, show (1 : ℕ).testBit (j.1 + 1) = false by
            simp [Nat.testBit_succ], Bool.false_or, Nat.testBit_shiftLeft]
        by_cases hle : 1 + i.1 ≤ j.1 + 1
        · rw [decide_eq_true hle, Bool.true_and, testBit_maskOfExps, decide_eq_decide]
          rw [show j.1 + 1 - (1 + i.1) = j.1 - i.1 by omega, shiftP_def', List.mem_map]; constructor
          · intro h; exact ⟨j.1 - i.1, h, by omega⟩
          · rintro ⟨t, ht, htj⟩; rwa [show j.1 - i.1 = t by omega]
        · rw [decide_eq_false hle, Bool.false_and]; symm
          rw [decide_eq_false_iff_not, shiftP_def', List.mem_map]
          rintro ⟨t, _, htj⟩; omega
      rw [hbit]; by_cases hj : j.1 ∈ shiftP i.1 (gHead :: gTail) <;> simp [hj]
  rw [hvec, TauCeti.parityExtension_def]; exact Submodule.mem_map_of_mem hcw

private lemma linearIndependent_shiftCodewordMasks {n gMask k : ℕ}
    (hg0 : gMask.testBit 0 = true) (hkn : k ≤ n) :
    LinearIndependent (ZMod 2) (fun i : Fin k ↦ vecOfExtMask n (shiftCodewordMask gMask i.1)) := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hstrong : ∀ t : ℕ, (ht : t < k) → a ⟨t, ht⟩ = 0 := by
    intro t; induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      have hev := congrFun ha (some ⟨t, lt_of_lt_of_le ht hkn⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        vecOfExtMask_some] at hev
      have hdiag : ∀ j : Fin k, (if (shiftCodewordMask gMask j.1).testBit (t + 1) then (1 : ZMod 2)
          else 0) = if j.1 = t then 1 else if j.1 < t then
            (if (shiftCodewordMask gMask j.1).testBit (t + 1) then 1 else 0) else 0 := fun j ↦ by
        by_cases hjt : j.1 = t
        · have hsub0 : t + 1 - (1 + t) = 0 := by omega
          simp only [hjt, ↓reduceIte, shiftCodewordMask, Nat.testBit_or,
            show (1 : ℕ).testBit (t + 1) = false by simp [Nat.testBit_succ],
            Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega : 1 + t ≤ t + 1),
            Bool.true_and, hsub0, hg0]
        · by_cases hjlt : j.1 < t
          · simp [hjt, hjlt]
          · simp only [hjt, ↓reduceIte, hjlt, shiftCodewordMask, Nat.testBit_or,
              show (1 : ℕ).testBit (t + 1) = false by simp [Nat.testBit_succ], Bool.false_or,
              Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ 1 + j.1 ≤ t + 1),
              Bool.false_and, Bool.false_eq_true]
      rw [Finset.sum_eq_single (⟨t, ht⟩ : Fin k)] at hev
      · have hsub0 : t + 1 - (1 + t) = 0 := by omega
        rw [shiftCodewordMask, Nat.testBit_or,
          show (1 : ℕ).testBit (t + 1) = false by simp [Nat.testBit_succ],
          Bool.false_or, Nat.testBit_shiftLeft,
          decide_eq_true (by omega : 1 + t ≤ t + 1), Bool.true_and,
          hsub0, hg0] at hev
        simpa using hev
      · intro j _ hne
        have hjne : j.1 ≠ t := fun h ↦ hne (Fin.ext h)
        by_cases hjlt : j.1 < t
        · rw [ih j.1 hjlt (lt_trans hjlt ht), zero_mul]
        · rw [hdiag j]; simp [hjne, hjlt]
      · intro hn; exact absurd (Finset.mem_univ (⟨t, ht⟩ : Fin k)) hn
  exact hstrong i.1 i.2

theorem extendedCode_eq_span_shiftCodewordMasks {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {gHead : ℕ} {gTail : List ℕ}
    (hg_s : sortedDesc (gHead :: gTail) = true) (hodd : (gHead :: gTail).length % 2 = 1)
    (h0 : 0 ∈ gHead :: gTail) (hdvd : polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ n - 1)
    {k : ℕ} (hk : gHead + k = n) :
    extendedCode α (exponentSet n α (polyOfExps (gHead :: gTail))) =
      Submodule.span (ZMod 2) (Set.range fun i : Fin k ↦
        vecOfExtMask n (shiftCodewordMask (maskOfExps (gHead :: gTail)) i.1)) := by
  let S := exponentSet n α (polyOfExps (gHead :: gTail))
  let v : Fin k → Option (Fin n) → ZMod 2 :=
    fun i ↦ vecOfExtMask n (shiftCodewordMask (maskOfExps (gHead :: gTail)) i.1)
  have hle : Submodule.span (ZMod 2) (Set.range v) ≤ extendedCode α S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
      vecOfExtMask_shiftCodewordMask_mem hα hg_s hodd hdvd hk.le i)
  have hli : LinearIndependent (ZMod 2) v :=
    linearIndependent_shiftCodewordMasks (by rw [testBit_maskOfExps]; simpa using h0) (by omega)
  have hS_closed : ∀ s ∈ S, (2 : ZMod n) * s ∈ S := fun s hs ↦ by
    have hsub := exponentSet_subset_of_mem_cyclotomicCoset (F := ZMod 2) hα
      (polyOfExps (gHead :: gTail)) hs
    rw [ZMod.card] at hsub
    exact hsub (ZMod.natCast_mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n 2 s))
  have hdim : Module.finrank (ZMod 2) (extendedCode α S) ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) := by
    rw [finrank_extendedCode hα hS_closed, finrank_span_eq_card hli, Fintype.card_fin,
      card_exponentSet_eq_finrank_cyclicCodeOfGenPoly hα hdvd,
      TauCeti.finrank_cyclicCodeOfGenPoly hdvd,
      (natDegree_polyOfExps (sortedDesc_cons_iff.mp hg_s).1).1]; omega
  exact (Submodule.eq_of_le_of_finrank_le hle hdim).symm

/-- Bitwise XOR fold over a list of row masks indexed by the low bits of `mask`. -/
@[expose] def xorFoldList : ℕ → List ℕ → ℕ
  | _, [] => 0
  | mask, r :: rs => if mask == 0 then 0 else
    (if mask &&& 1 == 1 then r else 0) ^^^ xorFoldList (mask >>> 1) rs

private lemma vecOfNat_xorFoldList (N mask : ℕ) :
    ∀ rs : List ℕ, vecOfNat N (xorFoldList mask rs) =
      ∑ i : Fin rs.length, (if mask.testBit i.1 then (1 : ZMod 2) else 0) • vecOfNat N rs[i]
  | [] => by simp [xorFoldList, vecOfNat_zero]
  | r :: rs => by
    rw [xorFoldList]
    by_cases hm0 : mask = 0
    · subst hm0; simp [vecOfNat_zero]
    · have hne : (mask == 0) = false := beq_false_of_ne hm0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, vecOfNat_xor]
      have hrhs : (∑ i : Fin (r :: rs).length,
          (if mask.testBit i.1 then (1 : ZMod 2) else 0) • vecOfNat N (r :: rs)[i]) =
          (if mask.testBit 0 then (1 : ZMod 2) else 0) • vecOfNat N r +
          ∑ i : Fin rs.length,
            (if mask.testBit (i.1 + 1) then (1 : ZMod 2) else 0) • vecOfNat N rs[i] := by
        rw [← Equiv.sum_comp (Fin.castOrderIso List.length_cons).toEquiv.symm, Fin.sum_univ_succ]
        rfl
      have h0 : vecOfNat N (if (mask &&& 1 == 1) = true then r else 0) =
          (if mask.testBit 0 then (1 : ZMod 2) else 0) • vecOfNat N r := by
        have hbit : (mask &&& 1 == 1) = mask.testBit 0 := by
          rw [Nat.testBit_zero]; by_cases hmod : mask % 2 = 1 <;> simp [Nat.and_one_is_mod, hmod]
        rw [apply_ite (vecOfNat N), hbit]
        split_ifs <;> simp [vecOfNat_zero]
      have ih := vecOfNat_xorFoldList N (mask >>> 1) rs
      simp only [Nat.testBit_shiftRight] at ih
      have ih' : vecOfNat N (xorFoldList (mask >>> 1) rs) =
          ∑ i : Fin rs.length, (if mask.testBit (i.1 + 1) then (1 : ZMod 2) else 0) •
            vecOfNat N rs[i] := by
        simpa [Nat.add_comm 1] using ih
      rw [hrhs, h0, ih']

private lemma linearIndependent_comb_of_list_cert {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {N k r : ℕ} (f : M →ₗ[ZMod 2] (Fin N → ZMod 2)) (b : Fin k → M)
    (rowsList : List ℕ) (hlen : rowsList.length = k)
    (himg : ∀ i : Fin k, f (b i) = vecOfNat N rowsList[i.1]!) (masks pivs : Fin r → ℕ)
    (hpiv_lt : ∀ j, pivs j < N) (hpiv_inj : Function.Injective pivs)
    (hcert : (let pm := maskOfFin pivs
      (List.finRange r).all (fun j ↦ (xorFoldList (masks j) rowsList &&& pm) == (1 <<< pivs j))) =
      true) :
    LinearIndependent (ZMod 2) (fun j : Fin r ↦
      ∑ i : Fin k, (if (masks j).testBit i.1 then (1 : ZMod 2) else 0) • b i) := by
  let e : Fin k ≃ Fin rowsList.length := Fin.castOrderIso hlen.symm |>.toEquiv
  have himg' : ∀ i : Fin k, f (b i) = vecOfNat N rowsList[e i] := fun i ↦ by
    have := himg i; rwa [List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)] at this
  have hcomb : ∀ j : Fin r, f (∑ i : Fin k,
      (if (masks j).testBit i.1 then (1 : ZMod 2) else 0) • b i) =
      vecOfNat N (xorFoldList (masks j) rowsList) := fun j ↦ by
    rw [map_sum]; simp_rw [map_smul, himg']
    rw [vecOfNat_xorFoldList, ← Equiv.sum_comp e]; rfl
  exact linearIndependent_of_natMask_cert f _ (fun j ↦ xorFoldList (masks j) rowsList) hcomb
    pivs hpiv_lt hpiv_inj hcert

theorem finrank_minimalDerivativeDescendant_of_cert {P : (ZMod 2)[X]} {m : ℕ}
    [NeZero (2 ^ m - 1)] (hm : 1 ≤ m) {pTail : List ℕ}
    (hP : P = polyOfExps (m :: pTail)) (hp : sortedDesc (m :: pTail) = true)
    [hirr : Fact (Irreducible P)] [hft : Fintype (AdjoinRoot P)]
    (hcard : Fintype.card (AdjoinRoot P) = (2 ^ m - 1) + 1)
    (hα : IsPrimitiveRoot (AdjoinRoot.root P) (2 ^ m - 1))
    {gHead : ℕ} {gTail : List ℕ} (hg_s : sortedDesc (gHead :: gTail) = true)
    (hodd : (gHead :: gTail).length % 2 = 1) (h0 : 0 ∈ gHead :: gTail)
    (hdvd : polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ (2 ^ m - 1) - 1)
    {k r : ℕ} (hk : gHead + k = 2 ^ m - 1)
    (addOneTab dRowsList : List ℕ)
    (htab : checkAddConstTab m (maskOfExps (m :: pTail)) 1 addOneTab = true)
    (hdRows : dRowsList = (List.range k).map fun i ↦
      derivMask (shiftCodewordMask (maskOfExps (gHead :: gTail)) i) addOneTab)
    (rangeMasks rangePivs : Fin r → ℕ)
    (hrpiv_lt : ∀ j, rangePivs j < 2 ^ m) (hrpiv_inj : Function.Injective rangePivs)
    (hrcert : (let pm := maskOfFin rangePivs
      (List.finRange r).all
        (fun j ↦ (xorFoldList (rangeMasks j) dRowsList &&& pm) == (1 <<< rangePivs j))) = true)
    (kerMasks kerPivs : Fin (k - r) → ℕ)
    (hkpiv_lt : ∀ t, kerPivs t < k) (hkpiv_inj : Function.Injective kerPivs)
    (hkcert : (let pm := maskOfFin kerPivs
      (List.finRange (k - r)).all (fun t ↦
        ((kerMasks t &&& pm) == (1 <<< kerPivs t)) &&
          (xorFoldList (kerMasks t) dRowsList == 0))) = true) :
    Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα
      (extendedCode (AdjoinRoot.root P)
        (exponentSet (2 ^ m - 1) (AdjoinRoot.root P) (polyOfExps (gHead :: gTail)))) 1) = r := by
  revert hirr hft hcard hα; rw [hP]; intro _ _ hcard hα
  have h1_mk : AdjoinRoot.mk (polyOfExps (m :: pTail)) (polyOfMask m 1) = 1 := by
    rw [polyOfMask_one hm, map_one]
  have htab_spec := checkAddConstTab_spec hm hp hcard hα 1 addOneTab htab
  dsimp only at htab_spec; rw [h1_mk] at htab_spec
  let α := AdjoinRoot.root (polyOfExps (m :: pTail))
  let C := extendedCode α (exponentSet (2 ^ m - 1) α (polyOfExps (gHead :: gTail)))
  have hspan := extendedCode_eq_span_shiftCodewordMasks hα hg_s hodd h0 hdvd hk
  let v : Fin k → Option (Fin (2 ^ m - 1)) → ZMod 2 :=
    fun i ↦ vecOfExtMask (2 ^ m - 1) (shiftCodewordMask (maskOfExps (gHead :: gTail)) i.1)
  have hv_mem : ∀ i : Fin k, v i ∈ C := fun i ↦
    vecOfExtMask_shiftCodewordMask_mem hα hg_s hodd hdvd hk.le i
  have hv_li : LinearIndependent (ZMod 2) v :=
    linearIndependent_shiftCodewordMasks (by rw [testBit_maskOfExps]; simpa using h0) (by omega)
  have hC_dim : Module.finrank (ZMod 2) C = k := by
    dsimp only [C, α]
    rw [congrArg (fun S : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1))) ↦
        Module.finrank (ZMod 2) S) hspan, finrank_span_eq_card hv_li, Fintype.card_fin]
  let φ : C →ₗ[ZMod 2] (Option (Fin (2 ^ m - 1)) → ZMod 2) :=
    (directionalDeriv hcard hα 1).domRestrict C
  have hrange_eq : LinearMap.range φ = minimalDerivativeDescendant hcard hα C 1 := by
    ext w; simp [φ, minimalDerivativeDescendant_def, Submodule.mem_map]
  have hdRows_len : dRowsList.length = k := by simp [hdRows]
  have hdRows_get : ∀ i : Fin k, directionalDeriv hcard hα 1 (v i) =
      vecOfExtMask (2 ^ m - 1) dRowsList[i.1]! := fun i ↦ by
    have hgi : dRowsList[i.1]! =
        derivMask (shiftCodewordMask (maskOfExps (gHead :: gTail)) i.1) addOneTab := by
      rw [hdRows, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range i.2]; rfl
    rw [hgi, vecOfExtMask_derivMask hcard hα 1 addOneTab htab_spec.1 htab_spec.2]
  have hm_sub : 2 ^ m = (2 ^ m - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_two_pow (n := m))).symm
  let eExt := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (extCoordEquiv (2 ^ m - 1)).symm).trans
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hm_sub.symm).symm)
  have heExt_vec : ∀ x : ℕ, eExt (vecOfExtMask (2 ^ m - 1) x) = vecOfNat (2 ^ m) x := fun x ↦ by
    ext j; simp [eExt, vecOfExtMask, vecOfNat_apply]
  have hf_img : ∀ i : Fin k, eExt.toLinearMap (directionalDeriv hcard hα 1 (v i)) =
      vecOfNat (2 ^ m) dRowsList[i.1]! := fun i ↦ by
    rw [hdRows_get i]; exact heExt_vec _
  have hli_range := linearIndependent_comb_of_list_cert eExt.toLinearMap
    (fun i : Fin k ↦ directionalDeriv hcard hα 1 (v i)) dRowsList hdRows_len hf_img
    rangeMasks rangePivs hrpiv_lt hrpiv_inj hrcert
  have hle_range : r ≤ Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C 1) := by
    let w : Fin r → Option (Fin (2 ^ m - 1)) → ZMod 2 := fun j ↦
      ∑ i : Fin k, (if (rangeMasks j).testBit i.1 then (1 : ZMod 2) else 0) •
        directionalDeriv hcard hα 1 (v i)
    have hw_sub : Submodule.span (ZMod 2) (Set.range w) ≤
        minimalDerivativeDescendant hcard hα C 1 := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_)
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        ((mem_minimalDerivativeDescendant_iff hcard hα).mpr ⟨v i, hv_mem i, rfl⟩)
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) :=
          (finrank_span_eq_card hli_range).symm
      _ ≤ Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C 1) :=
          Submodule.finrank_mono hw_sub
  let bv : Fin k → C := fun i ↦ ⟨v i, hv_mem i⟩
  have hbv_li : LinearIndependent (ZMod 2) bv := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    exact Fintype.linearIndependent_iff.mp hv_li a
      (by simpa [bv] using congrArg Subtype.val ha) i
  have hli_ker := linearIndependent_ker_comb_of_cert bv hbv_li kerMasks kerPivs hkpiv_lt
    hkpiv_inj (by
      simp only [List.all_eq_true, Bool.and_eq_true] at hkcert ⊢
      exact fun t ht ↦ (hkcert t ht).1)
  let eIdx : Fin k ≃ Fin dRowsList.length := Fin.castOrderIso hdRows_len.symm |>.toEquiv
  have hle_ker : k - r ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    let u : Fin (k - r) → C := fun t ↦
      ∑ i : Fin k, (if (kerMasks t).testBit i.1 then (1 : ZMod 2) else 0) • bv i
    have hu_sub : Submodule.span (ZMod 2) (Set.range u) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun t ↦ ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hok := (List.all_eq_true.mp hkcert) t (List.mem_finRange t)
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have hu_val : ((u t : C) : Option (Fin (2 ^ m - 1)) → ZMod 2) =
          ∑ i : Fin k, (if (kerMasks t).testBit i.1 then (1 : ZMod 2) else 0) • v i := by
        ext p; simp only [u, bv, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; split_ifs <;> rfl
      change directionalDeriv hcard hα 1 ((u t : C) : Option (Fin (2 ^ m - 1)) → ZMod 2) = 0
      rw [hu_val, map_sum]; simp_rw [map_smul]
      apply eExt.injective; rw [map_sum, map_zero]
      simp_rw [map_smul, hdRows_get]
      have himg' : ∀ i : Fin k, eExt (vecOfExtMask (2 ^ m - 1) dRowsList[i.1]!) =
          vecOfNat (2 ^ m) dRowsList[eIdx i] := fun i ↦ by
        rw [heExt_vec]; congr 1
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      simp_rw [himg']
      have hsum_eq : (∑ i : Fin k, (if (kerMasks t).testBit i.1 then (1 : ZMod 2) else 0) •
            vecOfNat (2 ^ m) dRowsList[eIdx i]) =
          ∑ j : Fin dRowsList.length, (if (kerMasks t).testBit j.1 then (1 : ZMod 2) else 0) •
            vecOfNat (2 ^ m) dRowsList[j] :=
        Equiv.sum_comp eIdx (fun j : Fin dRowsList.length ↦
          (if (kerMasks t).testBit j.1 then (1 : ZMod 2) else 0) • vecOfNat (2 ^ m) dRowsList[j])
      rw [hsum_eq, ← vecOfNat_xorFoldList (2 ^ m) (kerMasks t) dRowsList, hok.2, vecOfNat_zero]
    calc k - r = Fintype.card (Fin (k - r)) := (Fintype.card_fin (k - r)).symm
      _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range u)) :=
          (finrank_span_eq_card hli_ker).symm
      _ ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := Submodule.finrank_mono hu_sub
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_eq, hC_dim] at hrk
  have hr_le_k : r ≤ k := le_trans hle_range (by rw [← hrk]; exact Nat.le_add_right _ _)
  have hupper : Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C 1) ≤ r := by
    have hsum := Nat.add_le_add_left hle_ker
      (Module.finrank (ZMod 2) (minimalDerivativeDescendant hcard hα C 1))
    rw [hrk] at hsum; omega
  exact le_antisymm hupper hle_range

theorem directionalDeriv_exps_vecOfExtMask_eq {P : (ZMod 2)[X]} {m : ℕ} [NeZero (2 ^ m - 1)]
    (hm : 1 ≤ m) {pTail : List ℕ} (hP : P = polyOfExps (m :: pTail))
    (hp : sortedDesc (m :: pTail) = true) [hirr : Fact (Irreducible P)]
    [hft : Fintype (AdjoinRoot P)] (hcard : Fintype.card (AdjoinRoot P) = (2 ^ m - 1) + 1)
    (hα : IsPrimitiveRoot (AdjoinRoot.root P) (2 ^ m - 1))
    (betaExps : List ℕ) (hbs : sortedDesc betaExps = true) (hblt : ∀ e ∈ betaExps, e < m)
    (tab : List ℕ)
    (htab : checkAddConstTab m (maskOfExps (m :: pTail)) (maskOfExps betaExps) tab = true)
    (w : ℕ) :
    directionalDeriv hcard hα (AdjoinRoot.mk P (polyOfExps betaExps))
        (vecOfExtMask (2 ^ m - 1) w) =
      vecOfExtMask (2 ^ m - 1) (derivMask w tab) := by
  revert hirr hft hcard hα; rw [hP]; intro _ _ hcard hα
  have htab_spec := checkAddConstTab_spec hm hp hcard hα (maskOfExps betaExps) tab htab
  dsimp only at htab_spec
  rw [polyOfMask_maskOfExps hbs hblt] at htab_spec
  exact (vecOfExtMask_derivMask hcard hα (AdjoinRoot.mk (polyOfExps (m :: pTail))
    (polyOfExps betaExps)) tab htab_spec.1 htab_spec.2 w).symm

theorem hammingNorm_vecOfExtMask (n x : ℕ) :
    hammingNorm (vecOfExtMask n x) = (List.range (n + 1)).countP (fun i ↦ x.testBit i) := by
  classical
  rw [TauCeti.hammingNorm_eq_ncard_support, Set.ncard_eq_toFinset_card']
  have hbij : #(Function.support (vecOfExtMask n x)).toFinset =
      #((Finset.range (n + 1)).filter fun i ↦ x.testBit i) := by
    refine Finset.card_bij (fun p _ ↦ (extCoordEquiv n p).1) (fun p hp ↦ ?_)
      (fun a _ b _ h ↦ (extCoordEquiv n).injective (Fin.ext h)) fun i hi ↦ ?_
    · rw [Set.mem_toFinset, Function.mem_support, vecOfExtMask_def] at hp
      dsimp only at hp; rw [vecOfNat_apply] at hp
      have htb : x.testBit (extCoordEquiv n p).1 = true := by
        cases hb : x.testBit (extCoordEquiv n p).1
        · simp [hb] at hp
        · rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (extCoordEquiv n p).2, htb⟩
    · have hi_lt : i < n + 1 := (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp
      have hi_tb : x.testBit i = true := (Finset.mem_filter.mp hi).2
      refine ⟨(extCoordEquiv n).symm ⟨i, hi_lt⟩, ?_, ?_⟩
      · rw [Set.mem_toFinset, Function.mem_support, vecOfExtMask_def]
        dsimp only; rw [vecOfNat_apply]
        simp [hi_tb]
      · simp
  rw [hbij, List.countP_eq_length_filter]
  have hnd : ((List.range (n + 1)).filter fun i ↦ x.testBit i).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]

end DerivCertBridge

end Papers.arxiv_2209_09051
