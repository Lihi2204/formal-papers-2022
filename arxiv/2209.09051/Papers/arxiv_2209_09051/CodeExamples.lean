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

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2209_09051.CyclicDescendants
public import Papers.arxiv_2209_09051.Defs
public import Papers.arxiv_2209_09051.MinimalDescendants

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Concrete Code Examples, Primitive Binary Fields, and Certificate Helpers

Concrete finite-field splitting constructions (`GF(16)`, `GF(64)`, `GF(128)`, `GF(256)`) and
kernel-verified sparse binary polynomial, cyclotomic-coset, BCH zero-set, and linear-independence
certificate helpers for `arXiv:2209.09051v1` (*"Derivative Descendants of Cyclic Codes and
Derivative Decoding"*, Bin Zhang and Qin Huang), strictly inside
`namespace Papers.«arxiv-2209.09051»`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Sparse `GF(2)[X]` polynomial arithmetic, irreducibility, and `AdjoinRoot` helpers -/

section Poly2

/-- Sparse polynomial `∑ e ∈ es, X ^ e` over `ZMod 2` specified by a list of exponents. -/
noncomputable def polyOfExps (es : List ℕ) : (ZMod 2)[X] :=
  (es.map fun e ↦ (Polynomial.X : (ZMod 2)[X]) ^ e).sum

theorem polyOfExps_def (es : List ℕ) :
    polyOfExps es = (es.map fun e ↦ (Polynomial.X : (ZMod 2)[X]) ^ e).sum := (rfl)

theorem polyOfExps_nil : polyOfExps [] = 0 := by simp [polyOfExps]
theorem polyOfExps_one : polyOfExps [0] = 1 := by simp [polyOfExps]
theorem polyOfExps_X : polyOfExps [1] = Polynomial.X := by simp [polyOfExps]
theorem polyOfExps_cons (e : ℕ) (es : List ℕ) :
    polyOfExps (e :: es) = Polynomial.X ^ e + polyOfExps es := by simp [polyOfExps]

private lemma poly2_add_self (f : (ZMod 2)[X]) : f + f = 0 := by
  ext j; simp only [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact (by decide : ∀ z : ZMod 2, z + z = 0) _

private lemma degree_polyOfExps_lt {d : ℕ} :
    ∀ {es : List ℕ}, (∀ e ∈ es, e < d) → (polyOfExps es).degree < (d : WithBot ℕ)
  | [], _ => by rw [polyOfExps_nil, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
  | e :: es, hes => by
    rw [polyOfExps_cons]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr (hes e List.mem_cons_self))
      (degree_polyOfExps_lt fun x hx ↦ hes x (List.mem_cons_of_mem _ hx)))

theorem natDegree_polyOfExps {e : ℕ} {es : List ℕ} (hes : ∀ t ∈ es, t < e) :
    (polyOfExps (e :: es)).natDegree = e ∧ polyOfExps (e :: es) ≠ 0 := by
  have hlt : (polyOfExps es).degree < (Polynomial.X ^ e : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact degree_polyOfExps_lt hes
  have hdeg : (polyOfExps (e :: es)).degree = (e : WithBot ℕ) := by
    rw [polyOfExps_cons, Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  exact ⟨Polynomial.natDegree_eq_of_degree_eq_some hdeg, fun h0 ↦ by simp [h0] at hdeg⟩

private lemma monic_of_ne_zero_zmod_two {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (Polynomial.leadingCoeff_ne_zero.mpr hp)

/-- Strictly descending sort check for sparse exponent lists. -/
@[expose] def sortedDesc : List ℕ → Bool
  | [] => true | [_] => true | x :: y :: xs => y < x && sortedDesc (y :: xs)

theorem sortedDesc_cons_iff {x : ℕ} {xs : List ℕ} :
    sortedDesc (x :: xs) = true ↔ (∀ y ∈ xs, y < x) ∧ sortedDesc xs = true := by
  induction xs generalizing x with
  | nil => simp [sortedDesc]
  | cons y ys ih =>
    rw [sortedDesc, Bool.and_eq_true, decide_eq_true_eq, ih]
    exact ⟨fun ⟨hyx, hm, hs⟩ ↦ ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hyx)
      fun hzs ↦ (hm z hzs).trans hyx, hm, hs⟩, fun ⟨ha, hm, hs⟩ ↦ ⟨ha y List.mem_cons_self, hm, hs⟩⟩

theorem nodup_of_sortedDesc : ∀ {xs : List ℕ}, sortedDesc xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hxs => let ⟨ha, ht⟩ := sortedDesc_cons_iff (xs := xs).mp hxs
    List.nodup_cons.mpr ⟨fun hx ↦ (ha x hx).ne rfl, nodup_of_sortedDesc ht⟩

theorem polyOfExps_eq_sum_toFinset {es : List ℕ} (hnd : es.Nodup) :
    polyOfExps es = ∑ e ∈ es.toFinset, (Polynomial.X : (ZMod 2)[X]) ^ e := by
  induction es with
  | nil => simp [polyOfExps_nil]
  | cons e es ih =>
    obtain ⟨he, hnd'⟩ := List.nodup_cons.mp hnd
    rw [polyOfExps_cons, ih hnd', List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr he)]

/-- Fuel-bounded symmetric difference of two descending sparse exponent lists (`ZMod 2` sum). -/
@[expose] def addPAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys | _, [], ys => ys | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if y < x then x :: addPAux fuel xs (y :: ys)
    else if x < y then y :: addPAux fuel (x :: xs) ys else addPAux fuel xs ys

/-- Sum of two sparse descending `(ZMod 2)[X]` exponent lists. -/
@[expose] def addP (xs ys : List ℕ) : List ℕ := addPAux (xs.length + ys.length) xs ys

private lemma addPAux_spec : ∀ (fuel : ℕ) (xs ys : List ℕ), xs.length + ys.length ≤ fuel →
    polyOfExps (addPAux fuel xs ys) = polyOfExps xs + polyOfExps ys ∧
    (∀ z ∈ addPAux fuel xs ys, z ∈ xs ∨ z ∈ ys) ∧
    (sortedDesc xs = true → sortedDesc ys = true → sortedDesc (addPAux fuel xs ys) = true)
  | 0, xs, ys, hlen => by
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx hy; exact ⟨by simp [addPAux, polyOfExps_nil], by simp [addPAux], fun _ _ ↦ rfl⟩
  | fuel + 1, [], ys, _ => ⟨by simp [addPAux, polyOfExps_nil],
      fun _ h ↦ Or.inr (by simpa [addPAux] using h), fun _ h ↦ by simpa [addPAux] using h⟩
  | fuel + 1, x :: xs, [], _ => ⟨by simp [addPAux, polyOfExps_nil],
      fun _ h ↦ Or.inl (by simpa [addPAux] using h), fun h _ ↦ by simpa [addPAux] using h⟩
  | fuel + 1, x :: xs, y :: ys, hlen => by
    rw [addPAux]; split_ifs with hyx hxy
    · obtain ⟨hp, hm, hs⟩ := addPAux_spec fuel xs (y :: ys) (by simp at hlen ⊢; omega)
      refine ⟨by rw [polyOfExps_cons, hp, polyOfExps_cons, polyOfExps_cons]; ring,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ Or.inl (h ▸ List.mem_cons_self)) fun h ↦
          (hm z h).elim (fun h1 ↦ Or.inl (List.mem_cons_of_mem _ h1)) Or.inr,
        fun hxs hys ↦ ?_⟩
      obtain ⟨hx_m, hx_s⟩ := sortedDesc_cons_iff.mp hxs
      obtain ⟨hy_m, _⟩ := sortedDesc_cons_iff.mp hys
      exact sortedDesc_cons_iff.mpr ⟨fun z hz ↦ (hm z hz).elim (hx_m z)
        fun h2 ↦ (List.mem_cons.mp h2).elim (· ▸ hyx) fun h2' ↦ (hy_m z h2').trans hyx,
        hs hx_s hys⟩
    · obtain ⟨hp, hm, hs⟩ := addPAux_spec fuel (x :: xs) ys (by simp at hlen ⊢; omega)
      refine ⟨by rw [polyOfExps_cons, hp, polyOfExps_cons, polyOfExps_cons]; ring,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ Or.inr (h ▸ List.mem_cons_self)) fun h ↦
          (hm z h).elim Or.inl fun h2 ↦ Or.inr (List.mem_cons_of_mem _ h2),
        fun hxs hys ↦ ?_⟩
      obtain ⟨hx_m, _⟩ := sortedDesc_cons_iff.mp hxs
      obtain ⟨hy_m, hy_s⟩ := sortedDesc_cons_iff.mp hys
      exact sortedDesc_cons_iff.mpr ⟨fun z hz ↦ (hm z hz).elim (fun h1 ↦
        (List.mem_cons.mp h1).elim (· ▸ hxy) fun h1' ↦ (hx_m z h1').trans hxy) (hy_m z),
        hs hxs hy_s⟩
    · have hxy_eq : x = y := by omega
      subst hxy_eq; obtain ⟨hp, hm, hs⟩ := addPAux_spec fuel xs ys (by simp at hlen ⊢; omega)
      exact ⟨by rw [hp, polyOfExps_cons, polyOfExps_cons, show Polynomial.X ^ x + polyOfExps xs +
          (Polynomial.X ^ x + polyOfExps ys) = (Polynomial.X ^ x + Polynomial.X ^ x) +
            (polyOfExps xs + polyOfExps ys) by ring, poly2_add_self, zero_add],
        fun z hz ↦ (hm z hz).elim (fun h1 ↦ Or.inl (List.mem_cons_of_mem _ h1))
          fun h2 ↦ Or.inr (List.mem_cons_of_mem _ h2),
        fun hxs hys ↦ hs (sortedDesc_cons_iff.mp hxs).2 (sortedDesc_cons_iff.mp hys).2⟩

theorem polyOfExps_addP (xs ys : List ℕ) :
    polyOfExps (addP xs ys) = polyOfExps xs + polyOfExps ys := (addPAux_spec _ xs ys le_rfl).1
theorem mem_addP {xs ys : List ℕ} {z : ℕ} : z ∈ addP xs ys → z ∈ xs ∨ z ∈ ys :=
  (addPAux_spec _ xs ys le_rfl).2.1 z
theorem sortedDesc_addP {xs ys : List ℕ} (h1 : sortedDesc xs = true)
    (h2 : sortedDesc ys = true) : sortedDesc (addP xs ys) = true :=
  (addPAux_spec _ xs ys le_rfl).2.2 h1 h2

/-- Shift all exponents in a sparse list up by `s` (multiplication by `X ^ s`). -/
@[expose] def shiftP (s : ℕ) (xs : List ℕ) : List ℕ := xs.map (· + s)
theorem polyOfExps_shiftP (s : ℕ) :
    ∀ xs : List ℕ, polyOfExps (shiftP s xs) = polyOfExps xs * Polynomial.X ^ s
  | [] => by simp [shiftP, polyOfExps_nil]
  | x :: xs => by
    rw [shiftP, List.map_cons, polyOfExps_cons, ← shiftP, polyOfExps_shiftP s xs,
      polyOfExps_cons, pow_add, add_mul]
theorem sortedDesc_shiftP (s : ℕ) :
    ∀ {xs : List ℕ}, sortedDesc xs = true → sortedDesc (shiftP s xs) = true
  | [], _ => rfl
  | _ :: _, hxs => by
    obtain ⟨hm, hs⟩ := sortedDesc_cons_iff.mp hxs; rw [shiftP, List.map_cons]
    exact sortedDesc_cons_iff.mpr ⟨fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; have := hm z hz; omega, sortedDesc_shiftP s hs⟩

/-- Product of two sparse `(ZMod 2)[X]` exponent lists. -/
@[expose] def mulP (xs ys : List ℕ) : List ℕ :=
  xs.foldl (fun acc e ↦ addP acc (shiftP e ys)) []
private lemma mulP_spec (xs ys : List ℕ) (hys : sortedDesc ys = true)
    {bx by_ : ℕ} (hbx : ∀ e ∈ xs, e < bx) (hby : ∀ e ∈ ys, e < by_) :
    polyOfExps (mulP xs ys) = polyOfExps xs * polyOfExps ys ∧
      sortedDesc (mulP xs ys) = true ∧ ∀ e ∈ mulP xs ys, e < bx + by_ := by
  have hgen : ∀ (xs' acc : List ℕ), sortedDesc acc = true → (∀ e ∈ acc, e < bx + by_) →
      (∀ e ∈ xs', e < bx) → polyOfExps (xs'.foldl (fun a e ↦ addP a (shiftP e ys)) acc) =
        polyOfExps acc + polyOfExps xs' * polyOfExps ys ∧
      sortedDesc (xs'.foldl (fun a e ↦ addP a (shiftP e ys)) acc) = true ∧
      (∀ e ∈ xs'.foldl (fun a e ↦ addP a (shiftP e ys)) acc, e < bx + by_) := fun xs' ↦ by
    induction xs' with
    | nil => intro acc h1 h2 _; exact ⟨by simp [polyOfExps_nil], h1, h2⟩
    | cons x xs' ih =>
      intro acc hacc_s hacc_lt hx_lt
      have hx : x < bx := hx_lt x List.mem_cons_self
      have hsh_lt : ∀ e ∈ shiftP x ys, e < bx + by_ := fun e he ↦ by
        rcases List.mem_map.mp he with ⟨y, hy, rfl⟩; have := hby y hy; omega
      obtain ⟨hp, hs, hlt⟩ := ih (addP acc (shiftP x ys))
        (sortedDesc_addP hacc_s (sortedDesc_shiftP x hys))
        (fun e he ↦ (mem_addP he).elim (hacc_lt e) (hsh_lt e))
        (fun e he ↦ hx_lt e (List.mem_cons_of_mem _ he))
      exact ⟨by rw [List.foldl_cons, hp, polyOfExps_addP, polyOfExps_shiftP, polyOfExps_cons]; ring,
        hs, hlt⟩
  simpa [mulP, polyOfExps_nil] using hgen xs [] rfl (by simp) hbx

/-- Frobenius square `xs(X ^ 2)` of a sparse `(ZMod 2)[X]` exponent list. -/
@[expose] def sqP (xs : List ℕ) : List ℕ := xs.map (2 * ·)
private lemma polyOfExps_sqP : ∀ xs : List ℕ, polyOfExps (sqP xs) = (polyOfExps xs) ^ 2
  | [] => by simp [sqP, polyOfExps_nil]
  | x :: xs => by
    rw [sqP, List.map_cons, polyOfExps_cons, ← sqP, polyOfExps_sqP xs, polyOfExps_cons]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (Polynomial.C (R := ZMod 2)) (by decide : (2 : ZMod 2) = 0)
    simp [add_sq, h2, ← pow_mul, mul_comm x 2]
private lemma sortedDesc_sqP : ∀ {xs : List ℕ}, sortedDesc xs = true → sortedDesc (sqP xs) = true
  | [], _ => rfl
  | _ :: _, hxs => by
    obtain ⟨hm, hs⟩ := sortedDesc_cons_iff.mp hxs; rw [sqP, List.map_cons]
    exact sortedDesc_cons_iff.mpr ⟨fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; have := hm z hz; omega, sortedDesc_sqP hs⟩

/-- Fuel-bounded remainder reduction modulo `X ^ pHead + pTail` in `(ZMod 2)[X]`. -/
@[expose] def modPStep (pHead : ℕ) (pTail : List ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => [] | 0, xs => xs
  | fuel + 1, x :: ts =>
    if x < pHead then x :: ts else modPStep pHead pTail fuel (addP ts (shiftP (x - pHead) pTail))

theorem modPStep_spec {pHead : ℕ} {pTail : List ℕ} (hp : sortedDesc (pHead :: pTail) = true) :
    ∀ {fuel : ℕ} {xs : List ℕ}, sortedDesc xs = true → (∀ e ∈ xs, e < pHead + fuel) →
      (∀ e ∈ modPStep pHead pTail fuel xs, e < pHead) ∧
      sortedDesc (modPStep pHead pTail fuel xs) = true ∧
      ∃ q : (ZMod 2)[X],
        polyOfExps xs = polyOfExps (pHead :: pTail) * q +
          polyOfExps (modPStep pHead pTail fuel xs)
  | _, [], _, _ => ⟨by simp [modPStep], by simp [modPStep]; rfl, 0, by simp [modPStep]⟩
  | 0, x :: ts, hxs, hlt => ⟨fun e he ↦ by simpa [modPStep] using hlt e he,
      by simpa [modPStep] using hxs, 0, by simp [modPStep]⟩
  | fuel + 1, x :: ts, hxs, hlt => by
    rw [modPStep]; split_ifs with hx_lt
    · obtain ⟨hm, _⟩ := sortedDesc_cons_iff.mp hxs
      exact ⟨fun e he ↦ (List.mem_cons.mp he).elim (· ▸ hx_lt) fun he' ↦ (hm e he').trans hx_lt,
        hxs, 0, by simp⟩
    · obtain ⟨hts_m, hts_s⟩ := sortedDesc_cons_iff.mp hxs
      obtain ⟨hp_m, hp_s⟩ := sortedDesc_cons_iff.mp hp
      set xs' := addP ts (shiftP (x - pHead) pTail)
      have hx_le : x < pHead + (fuel + 1) := hlt x List.mem_cons_self
      have hxs'_lt : ∀ e ∈ xs', e < pHead + fuel := fun e he ↦ (mem_addP he).elim
        (fun h1 ↦ by have := hts_m e h1; omega)
        (fun h2 ↦ by rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩; have := hp_m y hy; omega)
      obtain ⟨hres_lt, hres_s, q, hq⟩ :=
        modPStep_spec hp (sortedDesc_addP hts_s (sortedDesc_shiftP _ hp_s)) hxs'_lt
      refine ⟨hres_lt, hres_s, Polynomial.X ^ (x - pHead) + q, ?_⟩
      have hsub : polyOfExps (x :: ts) =
          polyOfExps xs' + polyOfExps (pHead :: pTail) * Polynomial.X ^ (x - pHead) := by
        rw [polyOfExps_addP, polyOfExps_shiftP, polyOfExps_cons, polyOfExps_cons, add_mul,
          ← pow_add, show pHead + (x - pHead) = x by omega]
        rw [show polyOfExps ts + polyOfExps pTail * Polynomial.X ^ (x - pHead) +
            (Polynomial.X ^ x + polyOfExps pTail * Polynomial.X ^ (x - pHead)) =
          (Polynomial.X ^ x + polyOfExps ts) + (polyOfExps pTail * Polynomial.X ^ (x - pHead) +
            polyOfExps pTail * Polynomial.X ^ (x - pHead)) by ring, poly2_add_self, add_zero]
      rw [hsub, hq]; ring

private lemma polyOfExps_eq_nil_of_dvd {pHead : ℕ} {pTail : List ℕ}
    (hp : sortedDesc (pHead :: pTail) = true) {xs : List ℕ} (hxs : sortedDesc xs = true)
    (hlt : ∀ e ∈ xs, e < pHead) (hdvd : polyOfExps (pHead :: pTail) ∣ polyOfExps xs) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons r rs =>
    exfalso; have := (natDegree_polyOfExps (sortedDesc_cons_iff.mp hp).1).1
    have hr := natDegree_polyOfExps (sortedDesc_cons_iff.mp hxs).1
    have hle := Polynomial.natDegree_le_of_dvd hdvd hr.2; have := hlt r List.mem_cons_self; omega

theorem modPStep_eq_nil_iff {pHead : ℕ} {pTail : List ℕ}
    (hp : sortedDesc (pHead :: pTail) = true) {fuel : ℕ} {xs : List ℕ}
    (hxs : sortedDesc xs = true) (hlt : ∀ e ∈ xs, e < pHead + fuel) :
    modPStep pHead pTail fuel xs = [] ↔ polyOfExps (pHead :: pTail) ∣ polyOfExps xs := by
  obtain ⟨hres_lt, hres_s, q, hq⟩ := modPStep_spec hp hxs hlt
  refine ⟨fun hnil ↦ ⟨q, by rw [hnil, polyOfExps_nil, add_zero] at hq; exact hq⟩,
    fun ⟨d, hd⟩ ↦ polyOfExps_eq_nil_of_dvd hp hres_s hres_lt ⟨d - q, ?_⟩⟩
  have hsub := congrArg (· - polyOfExps (pHead :: pTail) * q) hq
  simp only [add_sub_cancel_left] at hsub; rw [← hsub, hd]; ring

/-- Sparse modular product modulo `X ^ pHead + pTail` in `(ZMod 2)[X]`. -/
@[expose] def mulModP (pHead : ℕ) (pTail xs ys : List ℕ) : List ℕ :=
  modPStep pHead pTail pHead (mulP xs ys)
/-- Sparse modular square modulo `X ^ pHead + pTail` in `(ZMod 2)[X]`. -/
@[expose] def sqModP (pHead : ℕ) (pTail xs : List ℕ) : List ℕ :=
  modPStep pHead pTail pHead (sqP xs)

theorem mulModP_spec {pHead : ℕ} {pTail : List ℕ} (hp : sortedDesc (pHead :: pTail) = true)
    {xs ys : List ℕ} (hys : sortedDesc ys = true)
    (hbx : ∀ e ∈ xs, e < pHead) (hby : ∀ e ∈ ys, e < pHead) :
    (∀ e ∈ mulModP pHead pTail xs ys, e < pHead) ∧ sortedDesc (mulModP pHead pTail xs ys) = true ∧
      AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps (mulModP pHead pTail xs ys)) =
        AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps xs) *
          AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps ys) := by
  obtain ⟨hmul, hm_s, hm_lt⟩ := mulP_spec xs ys hys hbx hby
  obtain ⟨hr_lt, hr_s, q, hq⟩ := modPStep_spec hp hm_s (fun e he ↦ by have := hm_lt e he; omega)
  exact ⟨hr_lt, hr_s, by
    rw [mulModP, ← map_mul, ← hmul, AdjoinRoot.mk_eq_mk]; exact ⟨-q, by rw [hq]; ring⟩⟩

theorem sqModP_spec {pHead : ℕ} {pTail : List ℕ} (hp : sortedDesc (pHead :: pTail) = true)
    {xs : List ℕ} (hxs : sortedDesc xs = true) (hbx : ∀ e ∈ xs, e < pHead) :
    (∀ e ∈ sqModP pHead pTail xs, e < pHead) ∧ sortedDesc (sqModP pHead pTail xs) = true ∧
      AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps (sqModP pHead pTail xs)) =
        (AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps xs)) ^ 2 := by
  have hsq_lt : ∀ e ∈ sqP xs, e < pHead + pHead := fun e he ↦ by
    rcases List.mem_map.mp he with ⟨y, hy, rfl⟩; have := hbx y hy; omega
  obtain ⟨hr_lt, hr_s, q, hq⟩ := modPStep_spec hp (sortedDesc_sqP hxs) hsq_lt
  exact ⟨hr_lt, hr_s, by
    rw [sqModP, ← map_pow, ← polyOfExps_sqP, AdjoinRoot.mk_eq_mk]; exact ⟨-q, by rw [hq]; ring⟩⟩

/-- Verifies a precomputed repeated-squaring chain `[cur, cur^2, cur^4, ...]` modulo `p`. -/
@[expose] def isSqChain (pHead : ℕ) (pTail : List ℕ) (cur : List ℕ) : List (List ℕ) → Bool
  | [] => true | s :: ss => (s == cur) && isSqChain pHead pTail (sqModP pHead pTail s) ss
/-- Binary-exponentiation helper multiplying selected elements of a squaring chain. -/
@[expose] def powFromSqPAux (pHead : ℕ) (pTail : List ℕ) (d : ℕ) :
    List (List ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | s :: ss, acc =>
    powFromSqPAux pHead pTail (d / 2) ss (if d % 2 = 1 then mulModP pHead pTail acc s else acc)
/-- Sparse representation of `cur ^ d` modulo `X ^ pHead + pTail` using squaring chain `sq`. -/
@[expose] def powFromSqP (pHead : ℕ) (pTail : List ℕ) (sq : List (List ℕ)) (d : ℕ) : List ℕ :=
  powFromSqPAux pHead pTail d sq [0]

theorem isSqChain_spec {pHead : ℕ} {pTail : List ℕ}
    (hp : sortedDesc (pHead :: pTail) = true) :
    ∀ (sq : List (List ℕ)) (cur : List ℕ), (∀ e ∈ cur, e < pHead) → sortedDesc cur = true →
      isSqChain pHead pTail cur sq = true → ∀ (d : ℕ) (acc : List ℕ), d < 2 ^ sq.length →
        (∀ e ∈ acc, e < pHead) → sortedDesc acc = true →
        (∀ e ∈ powFromSqPAux pHead pTail d sq acc, e < pHead) ∧
          sortedDesc (powFromSqPAux pHead pTail d sq acc) = true ∧
          AdjoinRoot.mk (polyOfExps (pHead :: pTail))
              (polyOfExps (powFromSqPAux pHead pTail d sq acc)) =
            AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps acc) *
              (AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps cur)) ^ d
  | [], _, _, _, _, d, acc, hd, ha_lt, ha_s => by
    have hd0 : d = 0 := by simpa using hd
    subst hd0; exact ⟨ha_lt, ha_s, by simp [powFromSqPAux]⟩
  | s :: ss, cur, hc_lt, hc_s, hch, d, acc, hd, ha_lt, ha_s => by
    rw [isSqChain, Bool.and_eq_true, beq_iff_eq] at hch; rcases hch with ⟨rfl, hss⟩
    obtain ⟨hsq_lt, hsq_s, hsq_mk⟩ := sqModP_spec hp hc_s hc_lt
    have hd2 : d / 2 < 2 ^ ss.length := by rw [List.length_cons, pow_succ] at hd; omega
    let acc' := if d % 2 = 1 then mulModP pHead pTail acc s else acc
    have hacc' : (∀ e ∈ acc', e < pHead) ∧ sortedDesc acc' = true ∧
        AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps acc') =
          AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps acc) *
            (AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps s)) ^ (d % 2) := by
      by_cases hodd : d % 2 = 1
      · obtain ⟨hm_lt, hm_s, hm_mk⟩ := mulModP_spec hp hc_s ha_lt hc_lt
        exact ⟨fun e he ↦ by
            dsimp [acc'] at he; simp only [hodd, ↓reduceIte] at he; exact hm_lt e he,
          by dsimp [acc']; simp only [hodd, ↓reduceIte]; exact hm_s,
          by dsimp [acc']; simp only [hodd, ↓reduceIte, pow_one]; exact hm_mk⟩
      · have hev : d % 2 = 0 := by omega
        exact ⟨fun e he ↦ by
            dsimp [acc'] at he; simp only [hodd, ↓reduceIte] at he; exact ha_lt e he,
          by dsimp [acc']; simp only [hodd, ↓reduceIte]; exact ha_s,
          by dsimp [acc']; rw [ite_eq_right hodd, hev, pow_zero, mul_one]⟩
    obtain ⟨hres_lt, hres_s, hres_mk⟩ :=
      isSqChain_spec hp ss (sqModP pHead pTail s) hsq_lt hsq_s hss (d / 2) acc' hd2 hacc'.1
        hacc'.2.1
    refine ⟨hres_lt, hres_s, ?_⟩
    rw [powFromSqPAux]
    rw [hres_mk, hacc'.2.2, hsq_mk, mul_assoc, ← pow_mul, ← pow_add,
      show d % 2 + 2 * (d / 2) = d by omega]

/-- Horner evaluation of sparse polynomial `es` at sparse element `x` modulo `X ^ pHead + pTail`.
-/
@[expose] def evalModPAux (pHead : ℕ) (pTail x es : List ℕ) (off : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => addP (if off ∈ es then [0] else [])
      (mulModP pHead pTail (evalModPAux pHead pTail x es (off + 1) k) x)

private lemma evalModPAux_spec {pHead : ℕ} {pTail x : List ℕ} (es : List ℕ)
    (hp : sortedDesc (pHead :: pTail) = true) (hm : 1 ≤ pHead)
    (hx_lt : ∀ e ∈ x, e < pHead) (hx_s : sortedDesc x = true) :
    ∀ (k off : ℕ), (∀ e ∈ evalModPAux pHead pTail x es off k, e < pHead) ∧
        sortedDesc (evalModPAux pHead pTail x es off k) = true ∧
        AdjoinRoot.mk (polyOfExps (pHead :: pTail))
            (polyOfExps (evalModPAux pHead pTail x es off k)) =
          ∑ i ∈ (Finset.range k).filter (fun i ↦ off + i ∈ es),
            (AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps x)) ^ i
  | 0, _ => ⟨by simp [evalModPAux], by simp [evalModPAux]; rfl,
      by simp [evalModPAux, polyOfExps_nil]⟩
  | k + 1, off => by
    obtain ⟨hrec_lt, _, hrec_mk⟩ := evalModPAux_spec es hp hm hx_lt hx_s k (off + 1)
    obtain ⟨hmul_lt, hmul_s, hmul_mk⟩ := mulModP_spec hp hx_s hrec_lt hx_lt
    let cur := if off ∈ es then [0] else []
    have hcur_lt : ∀ e ∈ cur, e < pHead := fun e he ↦ by
      dsimp [cur] at he; split_ifs at he <;> simp at he; omega
    have hcur_s : sortedDesc cur = true := by dsimp [cur]; split_ifs <;> rfl
    refine ⟨fun e he ↦ (mem_addP he).elim (hcur_lt e) (hmul_lt e),
      sortedDesc_addP hcur_s hmul_s, ?_⟩
    rw [evalModPAux, polyOfExps_addP, map_add, hmul_mk, hrec_mk]
    have hcur_mk : AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps cur) =
        if off ∈ es then 1 else 0 := by
      dsimp [cur]; split_ifs <;> simp [polyOfExps_one, polyOfExps_nil]
    rw [hcur_mk, Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ', Finset.sum_mul,
      add_comm]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show off + (i + 1) = off + 1 + i by omega]; split_ifs <;> simp [pow_succ]

theorem aeval_polyOfExps_eq_zero_of_evalModPAux {pHead : ℕ} {pTail x es : List ℕ}
    (hp : sortedDesc (pHead :: pTail) = true) (hm : 1 ≤ pHead)
    (hx_lt : ∀ e ∈ x, e < pHead) (hx_s : sortedDesc x = true)
    {d : ℕ} (hes_nd : es.Nodup) (hes_lt : ∀ e ∈ es, e < d)
    (heval : evalModPAux pHead pTail x es 0 d = []) :
    Polynomial.aeval (AdjoinRoot.mk (polyOfExps (pHead :: pTail)) (polyOfExps x))
      (polyOfExps es) = 0 := by
  have hmk := (evalModPAux_spec es hp hm hx_lt hx_s d 0).2.2
  rw [heval, polyOfExps_nil, map_zero] at hmk
  rw [polyOfExps_eq_sum_toFinset hes_nd, map_sum, hmk]
  refine Finset.sum_bij (fun i _ ↦ i)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hes_lt e (List.mem_toFinset.mp he)),
      by simpa using List.mem_toFinset.mp he⟩) (fun _ _ _ _ h ↦ h)
    (fun i hi ↦ ⟨i, List.mem_toFinset.mpr (by simpa using (Finset.mem_filter.mp hi).2), rfl⟩)
    fun i _ ↦ by simp

private def expsOfMask (d k : ℕ) : List ℕ :=
  ((List.range d).reverse).filter fun i ↦ (k / 2 ^ i) % 2 == 1

private lemma expsOfMask_spec (d k : ℕ) :
    sortedDesc (expsOfMask d k) = true ∧ (∀ e ∈ expsOfMask d k, e < d) ∧
      polyOfExps (expsOfMask d k) =
        ∑ i ∈ (Finset.range d).filter (fun i ↦ k.testBit i), (Polynomial.X : (ZMod 2)[X]) ^ i := by
  have hrev : ∀ n : ℕ, sortedDesc ((List.range n).reverse) = true ∧
      ∀ e ∈ (List.range n).reverse, e < n := fun n ↦ by
    induction n with
    | zero => simp [sortedDesc]
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact ⟨sortedDesc_cons_iff.mpr ⟨fun y hy ↦ ih.2 y hy, ih.1⟩, fun e he ↦
        (List.mem_cons.mp he).elim (· ▸ Nat.lt_succ_self n) fun he' ↦ (ih.2 e he').trans
          (Nat.lt_succ_self n)⟩
  have hfilt : ∀ {xs : List ℕ} (P : ℕ → Bool),
      sortedDesc xs = true → sortedDesc (xs.filter P) = true := fun {xs} P ↦ by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hxs; obtain ⟨hm, hs⟩ := sortedDesc_cons_iff.mp hxs
      rw [List.filter_cons]; split_ifs
      · exact sortedDesc_cons_iff.mpr ⟨fun y hy ↦ hm y (List.mem_filter.mp hy).1, ih hs⟩
      · exact ih hs
  have hs := hfilt (fun i ↦ (k / 2 ^ i) % 2 == 1) (hrev d).1
  refine ⟨hs, fun e he ↦ (hrev d).2 e (List.mem_filter.mp he).1, ?_⟩
  rw [expsOfMask, polyOfExps_eq_sum_toFinset (nodup_of_sortedDesc hs)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_reverse, List.mem_range,
    beq_iff_eq, Finset.mem_filter, Finset.mem_range, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]

private lemma mem_expsOfMask_iff {d k i : ℕ} (hi : i < d) :
    i ∈ expsOfMask d k ↔ k.testBit i = true := by
  simp [expsOfMask, List.mem_filter, List.mem_reverse, List.mem_range, hi,
    Nat.testBit_eq_decide_div_mod_eq]

private lemma irreducible_polyOfExps {P : (ZMod 2)[X]} {pHead : ℕ} {pTail : List ℕ}
    (hP : P = polyOfExps (pHead :: pTail)) (hp : sortedDesc (pHead :: pTail) = true)
    (hm : 1 ≤ pHead)
    (hcert : (List.range (2 ^ (pHead / 2 + 1))).all (fun k ↦
      k < 2 || match expsOfMask (pHead / 2 + 1) k with
        | [] => false | dh :: dt => modPStep dh dt (pHead + 1) (pHead :: pTail) != []) = true) :
    Irreducible P := by
  subst hP; have hp_deg := natDegree_polyOfExps (sortedDesc_cons_iff.mp hp).1
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hp_deg.2 (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h ↦ hp_deg.2 (by simp [hab, h])
  have hsum : a.natDegree + b.natDegree = pHead := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg.1]
  by_cases ha_u : IsUnit a; · exact Or.inl ha_u
  by_cases hb_u : IsUnit b; · exact Or.inr hb_u
  exfalso
  have pos_deg : ∀ {f : (ZMod 2)[X]}, f ≠ 0 → ¬ IsUnit f → 1 ≤ f.natDegree := fun {f} hf0 hfu ↦ by
    by_contra hlt; have hfc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
    exact hfu (by rw [hfc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦
      hf0 (by rw [hfc, hc, map_zero])))
  obtain ⟨d, hd_dvd, hd_pos, hd_le⟩ :
      ∃ d : (ZMod 2)[X], d ∣ polyOfExps (pHead :: pTail) ∧ 1 ≤ d.natDegree ∧
        d.natDegree ≤ pHead / 2 :=
    (le_total a.natDegree b.natDegree).elim
      (fun h ↦ ⟨a, ⟨b, hab⟩, pos_deg ha0 ha_u, by omega⟩)
      (fun h ↦ ⟨b, ⟨a, by rw [hab, mul_comm]⟩, pos_deg hb0 hb_u, by omega⟩)
  let m0 := pHead / 2 + 1; let k : ℕ := ∑ i ∈ (Finset.range m0).filter fun i ↦ d.coeff i = 1, 2 ^ i
  have hk_lt : k < 2 ^ m0 := (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_lt
    (Nat.sum_two_pow_lt_two_pow fun _ hi ↦ Finset.mem_range.mp hi)
  have hd_eq : d = polyOfExps (expsOfMask m0 k) := by
    rw [(expsOfMask_spec m0 k).2.2]; ext i; change d.coeff i = (Polynomial.lcoeff (ZMod 2) i) _
    rw [map_sum]
    have hk_supp : k.bitSupport = (Finset.range m0).filter fun j ↦ d.coeff j = 1 := by
      dsimp [k]; rw [Nat.bitSupport_sum_two_pow]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ← Nat.mem_bitSupport_iff,
      hk_supp, Finset.mem_filter, Finset.mem_range]
    by_cases hi : i < m0
    · rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (d.coeff i) with hc | hc
      · rw [hc, Finset.sum_eq_zero]; intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        exact ite_eq_right_iff.mpr fun hji ↦ by
          rw [← hji, hc] at hj; exact absurd hj.2.2 (by decide)
      · rw [hc, Finset.sum_eq_single i
          (fun j _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
          fun hn ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ⟨hi, hc⟩⟩) hn]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
      intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj.1) hi
  have hnot0 : expsOfMask m0 k ≠ [] := fun h0 ↦ by
    rw [h0, polyOfExps_nil] at hd_eq; simp [hd_eq] at hd_pos
  have hk_ge2 : 2 ≤ k := by
    by_contra hk2; rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
    · exact hnot0 (by simp [expsOfMask, hk0])
    · have hf : (Finset.range m0).filter (fun j ↦ (1 : ℕ).testBit j) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun ⟨_, hj⟩ ↦ by cases j with | zero => rfl | succ t =>
          simp [Nat.testBit_succ] at hj, fun h ↦ h ▸ ⟨by omega, by simp⟩⟩
      have h1 : d = 1 := by
        rw [hd_eq, hk1, (expsOfMask_spec m0 1).2.2, hf, Finset.sum_singleton, pow_zero]
      simp [h1] at hd_pos
  have hok := ((List.all_eq_true.mp hcert) k (List.mem_range.mpr hk_lt))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  have hok' := hok.resolve_left (by omega)
  cases hex : expsOfMask m0 k with
  | nil => exact hnot0 hex
  | cons dh dt =>
    rw [hex] at hok' hd_eq; simp only [bne_iff_ne, ne_eq] at hok'
    have hps := hex ▸ (expsOfMask_spec m0 k).1
    have hlt_p : ∀ e ∈ pHead :: pTail, e < dh + (pHead + 1) := fun e he ↦
      (List.mem_cons.mp he).elim (fun h ↦ by omega)
        fun he' ↦ by have := (sortedDesc_cons_iff.mp hp).1 e he'; omega
    exact hok' ((modPStep_eq_nil_iff hps hp hlt_p).mpr (hd_eq ▸ hd_dvd))

private lemma finite_adjoinRoot_of_exps {P : (ZMod 2)[X]} {pHead : ℕ} {pTail : List ℕ}
    (hP : P = polyOfExps (pHead :: pTail)) (hes : ∀ t ∈ pTail, t < pHead) :
    Finite (AdjoinRoot P) := by
  subst hP
  have _ : Module.Finite (ZMod 2) (AdjoinRoot (polyOfExps (pHead :: pTail))) :=
    (monic_of_ne_zero_zmod_two (natDegree_polyOfExps hes).2).finite_adjoinRoot
  exact Module.finite_of_finite (ZMod 2)

private lemma natCard_adjoinRoot_of_exps {P : (ZMod 2)[X]} {pHead : ℕ} {pTail : List ℕ}
    (hP : P = polyOfExps (pHead :: pTail)) (hes : ∀ t ∈ pTail, t < pHead) :
    Nat.card (AdjoinRoot P) = 2 ^ pHead := by
  subst hP; obtain ⟨hdeg, hp0⟩ := natDegree_polyOfExps hes
  let b := AdjoinRoot.powerBasisAux' (monic_of_ne_zero_zmod_two hp0)
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, hdeg, Nat.card_fin]

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {ps : List ℕ}, q ∣ ps.prod → ∃ r ∈ ps, q ∣ r
  | [], h => absurd h (Nat.Prime.not_dvd_one hq)
  | r :: rs, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hqr | hqrs
    · exact ⟨r, List.mem_cons_self, hqr⟩
    · obtain ⟨r', hr', hqr'⟩ := prime_dvd_list_prod hq hqrs
      exact ⟨r', List.mem_cons_of_mem r hr', hqr'⟩

private lemma addP_singleton_zero_eq_nil_iff :
    ∀ {xs : List ℕ}, sortedDesc xs = true → (addP xs [0] = [] ↔ xs = [0])
  | [], _ => by simp [addP, addPAux]
  | [x], _ => by
    simp only [addP, addPAux, List.length_singleton, Nat.reduceAdd, List.cons.injEq, and_true]
    by_cases hx : 0 < x
    · simp [hx]; omega
    · have hx0 : x = 0 := by omega
      subst hx0; simp
  | x :: y :: _, hxs => by
    have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le y)
      ((sortedDesc_cons_iff.mp hxs).1 y List.mem_cons_self)
    simp [addP, addPAux, hx]

private lemma isPrimitiveRoot_adjoinRoot_of_poly2_cert {P : (ZMod 2)[X]} {m : ℕ} {pTail : List ℕ}
    (hP : P = polyOfExps (m :: pTail)) (hp : sortedDesc (m :: pTail) = true) (hm : 2 ≤ m)
    (sq : List (List ℕ)) (hsq_len : sq.length = m) (hsq : isSqChain m pTail [1] sq = true)
    (ps : List ℕ) (hps : ∀ r ∈ ps, r.Prime) (hprod : ps.prod = 2 ^ m - 1)
    (hcert : powFromSqP m pTail sq (2 ^ m - 1) = [0] ∧
      ps.all (fun q ↦ powFromSqP m pTail sq ((2 ^ m - 1) / q) != [0]) = true) :
    IsPrimitiveRoot (AdjoinRoot.root P) (2 ^ m - 1) := by
  subst hP; set P₀ := polyOfExps (m :: pTail); set α := AdjoinRoot.root P₀; set n := 2 ^ m - 1
  have hα_mk : α = AdjoinRoot.mk P₀ (polyOfExps [1]) := by rw [polyOfExps_X, AdjoinRoot.mk_X]
  have hn_lt : n < 2 ^ sq.length := by
    rw [hsq_len]; exact Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos
  have hpow_eq : ∀ {d : ℕ}, d < 2 ^ sq.length →
      (α ^ d = 1 ↔ powFromSqP m pTail sq d = [0]) := fun {d} hd ↦ by
    obtain ⟨hr_lt, hr_s, hr_mk⟩ := isSqChain_spec hp sq [1] (fun e he ↦ by simp at he; omega)
      rfl hsq d [0] hd (fun e he ↦ by simp at he; omega) rfl
    rw [← powFromSqP] at hr_lt hr_s hr_mk
    rw [polyOfExps_one, map_one, one_mul, ← hα_mk] at hr_mk
    rw [← hr_mk, show (1 : AdjoinRoot P₀) = AdjoinRoot.mk P₀ (polyOfExps [0]) by
      rw [polyOfExps_one, map_one]]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hsub := sub_eq_zero.mpr h
    rw [← map_sub, CharTwo.sub_eq_add, ← polyOfExps_addP, AdjoinRoot.mk_eq_zero] at hsub
    exact (addP_singleton_zero_eq_nil_iff hr_s).mp (polyOfExps_eq_nil_of_dvd hp
      (sortedDesc_addP hr_s rfl) (fun e he ↦ (mem_addP he).elim (hr_lt e) fun h2 ↦ by
        simp at h2; omega) hsub)
  have hord := orderOf_eq_of_pow_and_pow_div_prime ((hpow_eq hn_lt).mpr hcert.1) fun q hqp hqd ↦ by
    rw [ne_eq, hpow_eq (lt_of_le_of_lt (Nat.div_le_self _ _) hn_lt)]
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hqp (hprod.symm ▸ hqd)
    have hok := (List.all_eq_true.mp hcert.2) r hr; simp only [bne_iff_ne, ne_eq] at hok
    rcases (Nat.dvd_prime (hps r hr)).mp hqr with rfl | rfl
    · exact absurd hqp (by decide)
    · exact hok
  exact ⟨(hpow_eq hn_lt).mpr hcert.1, fun l hl ↦ hord ▸ orderOf_dvd_of_pow_eq_one hl⟩

end Poly2

/-! ### 2. Coset partitions, exponent-set / BCH certs, and linear-independence certs -/

section CosetAndRankHelpers

private lemma coprime_two_two_pow_sub_one' (m : ℕ) (hm : 1 ≤ m) : Nat.Coprime 2 (2 ^ m - 1) := by
  obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : m ≠ 0)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [hk] at hpos ⊢
  exact Nat.coprime_two_left.mpr ⟨k - 1, by omega⟩

private lemma cyclotomicCoset_two_eq_image_range (m : ℕ) (hm : 1 ≤ m) (r : ZMod (2 ^ m - 1)) :
    ZMod.cyclotomicCoset (2 ^ m - 1) 2 r =
      (Finset.range m).image fun k ↦ r * (2 : ZMod (2 ^ m - 1)) ^ k := by
  have : NeZero (2 ^ m - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))).ne'⟩
  have h2m : ((2 : ℕ) : ZMod (2 ^ m - 1)) ^ m = 1 := by
    simpa [Nat.cast_pow] using show ((2 ^ m : ℕ) : ZMod (2 ^ m - 1)) = 1 by
      rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)), Nat.cast_add, ZMod.natCast_self,
        zero_add, Nat.cast_one]
  ext x; rw [ZMod.mem_cyclotomicCoset, Finset.mem_image]; constructor
  · rintro ⟨k, rfl⟩; refine ⟨k % m, Finset.mem_range.mpr (Nat.mod_lt k (by omega)), ?_⟩
    rw [show k = m * (k / m) + k % m from (Nat.div_add_mod k m).symm, pow_add, pow_mul, h2m,
      one_pow, one_mul]; simp [Nat.cast_ofNat]
  · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩

/-- Predicate testing whether `r` is the minimal representative of its 2-cyclotomic coset mod `n`.
-/
@[expose] def isCosetRepNat (n m r : ℕ) : Bool := (List.range m).all fun k ↦ r ≤ (r * 2 ^ k) % n
/-- Cardinality of the 2-cyclotomic coset of `r` modulo `n` over `m` doublings. -/
@[expose] def cosetSizeNat (n m r : ℕ) : ℕ :=
  ((List.range m).map fun k ↦ (r * 2 ^ k) % n).dedup.length
/-- Finite set of `ZMod n` elements embedded from a `List ℕ`. -/
def listSet (n : ℕ) (L : List ℕ) : Finset (ZMod n) :=
  (L.map (Nat.cast : ℕ → ZMod n)).toFinset
theorem listSet_def (n : ℕ) (L : List ℕ) :
    listSet n L = (L.map (Nat.cast : ℕ → ZMod n)).toFinset := (rfl)
/-- Duplicate-free boolean check for natural number lists. -/
@[expose] def noDupBool : List ℕ → Bool
  | [] => true | x :: xs => xs.all (· != x) && noDupBool xs

private lemma nodup_of_noDupBool : ∀ {L : List ℕ}, noDupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [noDupBool, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ by
      have := (List.all_eq_true.mp h.1) x hx; simp at this, nodup_of_noDupBool h.2⟩

private lemma zmod_two_pow_val (n k : ℕ) : ((2 : ZMod n) ^ k).val = (2 ^ k) % n := by
  rw [show (2 : ZMod n) ^ k = ((2 ^ k : ℕ) : ZMod n) by push_cast; rfl, ZMod.val_natCast]

private lemma cosetRep_eq_self_of_isCosetRepNat {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    {r : ZMod (2 ^ m - 1)} (hr : isCosetRepNat (2 ^ m - 1) m r.val = true) :
    cosetRep (2 ^ m - 1) 2 r = r := by
  have hmem := cosetRep_mem (2 ^ m - 1) 2 r
  rw [cyclotomicCoset_two_eq_image_range m hm, Finset.mem_image] at hmem
  rcases hmem with ⟨k, hk, hkeq⟩
  have hle1 := val_cosetRep_le 2 (ZMod.self_mem_cyclotomicCoset (2 ^ m - 1) 2 r)
  have hval : (cosetRep (2 ^ m - 1) 2 r).val = (r.val * 2 ^ k) % (2 ^ m - 1) := by
    rw [← hkeq, ZMod.val_mul, zmod_two_pow_val, Nat.mul_mod_mod]
  have hle2 : r.val ≤ (r.val * 2 ^ k) % (2 ^ m - 1) := by
    simpa using (List.all_eq_true.mp hr) k (List.mem_range.mpr (Finset.mem_range.mp hk))
  exact ZMod.val_injective _ (le_antisymm hle1 (hval ▸ hle2))

private lemma card_cyclotomicCoset_eq_cosetSizeNat {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    (r : ZMod (2 ^ m - 1)) :
    #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 r) = cosetSizeNat (2 ^ m - 1) m r.val := by
  let l := (List.range m).map fun k ↦ (r.val * 2 ^ k) % (2 ^ m - 1)
  have himg : (ZMod.cyclotomicCoset (2 ^ m - 1) 2 r).image ZMod.val = l.toFinset := by
    ext x; rw [cyclotomicCoset_two_eq_image_range m hm, Finset.mem_image]
    simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map,
      List.mem_range, l]; constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by rw [ZMod.val_mul, zmod_two_pow_val, Nat.mul_mod_mod]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨r * (2 : ZMod (2 ^ m - 1)) ^ k, ⟨k, hk, rfl⟩,
        by rw [ZMod.val_mul, zmod_two_pow_val, Nat.mul_mod_mod]⟩
  rw [← Finset.card_image_of_injective _ (ZMod.val_injective _), himg, cosetSizeNat,
    ← List.toFinset_dedup (l := l)]
  exact List.toFinset_card_of_nodup (List.nodup_dedup l)

private lemma cosetReps_cosetClosure_eq_of_isCosetRepNat {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    (R : Finset (ZMod (2 ^ m - 1))) (hR : ∀ r ∈ R, isCosetRepNat (2 ^ m - 1) m r.val = true) :
    cosetReps (2 ^ m - 1) 2 R = R := by
  ext r; rw [mem_cosetReps_iff]; constructor
  · rintro ⟨s, hs, rfl⟩; rwa [cosetRep_eq_self_of_isCosetRepNat hm (hR s hs)]
  · intro hr; exact ⟨r, hr, cosetRep_eq_self_of_isCosetRepNat hm (hR r hr)⟩

private lemma card_cosetClosure_eq_sum_cosetSizeNat {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    (R : Finset (ZMod (2 ^ m - 1))) (hR : ∀ r ∈ R, isCosetRepNat (2 ^ m - 1) m r.val = true) :
    #(cosetClosure (2 ^ m - 1) 2 R) = ∑ r ∈ R, cosetSizeNat (2 ^ m - 1) m r.val := by
  rw [card_cosetClosure_eq_sum (coprime_two_two_pow_sub_one' m hm) R,
    cosetReps_cosetClosure_eq_of_isCosetRepNat hm R hR]
  exact Finset.sum_congr rfl fun r _ ↦ card_cyclotomicCoset_eq_cosetSizeNat hm r

theorem mem_listSet_natCast {n : ℕ} {L : List ℕ}
    (hlt : L.all (· < n) = true) {x : ℕ} (hx : x < n) :
    ((x : ℕ) : ZMod n) ∈ listSet n L ↔ x ∈ L := by
  simp only [listSet, List.mem_toFinset, List.mem_map]; constructor
  · rintro ⟨y, hy, hyx⟩
    have hyn : y < n := by simpa using (List.all_eq_true.mp hlt) y hy
    have hval := congrArg ZMod.val hyx
    rw [ZMod.val_natCast_of_lt hyn, ZMod.val_natCast_of_lt hx] at hval; exact hval ▸ hy
  · intro hxL; exact ⟨x, hxL, rfl⟩

private lemma listSet_all_prop {n : ℕ} (L : List ℕ) (hlt : L.all (· < n) = true)
    (P : ℕ → Bool) (hP : L.all P = true) : ∀ r ∈ listSet n L, P r.val = true := by
  intro r hr; simp only [listSet, List.mem_toFinset, List.mem_map] at hr
  rcases hr with ⟨x, hx, rfl⟩
  rw [ZMod.val_natCast_of_lt (by simpa using (List.all_eq_true.mp hlt) x hx)]
  exact (List.all_eq_true.mp hP) x hx

private lemma list_sum_map_eq_sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (L : List α) (hnd : L.Nodup) (f : α → β) : (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    simp [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha), ih hnd']

private lemma sum_cosetSizeNat_listSet {n m : ℕ} (L : List ℕ) (hnd : L.Nodup)
    (hlt : L.all (· < n) = true) :
    ∑ r ∈ listSet n L, cosetSizeNat n m r.val = (L.map (cosetSizeNat n m)).sum := by
  have hinj : ∀ a ∈ L, ∀ b ∈ L, ((a : ℕ) : ZMod n) = (b : ZMod n) → a = b := fun a ha b hb h ↦ by
    have ha_lt : a < n := by simpa using (List.all_eq_true.mp hlt) a ha
    have hb_lt : b < n := by simpa using (List.all_eq_true.mp hlt) b hb
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  rw [listSet, ← list_sum_map_eq_sum_toFinset _ (List.Nodup.map_on hinj hnd), List.map_map]
  congr 1; refine List.map_congr_left fun x hx ↦ ?_
  simp [ZMod.val_natCast_of_lt (by simpa using (List.all_eq_true.mp hlt) x hx)]

/-- Checks that `L_in` and `L_out` form a complete partition of cyclotomic cosets mod `2^m - 1`.
-/
@[expose] def isCosetPart (m : ℕ) (L_in L_out : List ℕ) : Bool :=
  let n := 2 ^ m - 1
  L_in.all (· < n) && L_out.all (· < n) && noDupBool L_in && noDupBool L_out &&
    L_in.all (fun a ↦ L_out.all (· != a)) && L_in.all (isCosetRepNat n m) &&
    L_out.all (isCosetRepNat n m) &&
    ((L_in.map (cosetSizeNat n m)).sum + (L_out.map (cosetSizeNat n m)).sum == n)

theorem cosetPart_spec {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m) {L_in L_out : List ℕ}
    (hp : isCosetPart m L_in L_out = true) :
    L_in.all (· < 2 ^ m - 1) = true ∧ L_out.all (· < 2 ^ m - 1) = true ∧
    L_in.Nodup ∧ L_out.Nodup ∧
    Disjoint (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in))
      (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_out)) ∧
    cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in) ∪
      cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_out) = Finset.univ ∧
    #(cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in)) =
      (L_in.map (cosetSizeNat (2 ^ m - 1) m)).sum ∧
    cosetReps (2 ^ m - 1) 2 (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in)) =
      listSet (2 ^ m - 1) L_in := by
  simp only [isCosetPart, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hnd1⟩, hnd2⟩, hdisj⟩, hrep1⟩, hrep2⟩, hsum⟩ := hp
  have hnd1' := nodup_of_noDupBool hnd1; have hnd2' := nodup_of_noDupBool hnd2
  have hcop := coprime_two_two_pow_sub_one' m hm
  let R₁ := listSet (2 ^ m - 1) L_in; let R₂ := listSet (2 ^ m - 1) L_out
  have hR₁ := listSet_all_prop L_in h1 _ hrep1; have hR₂ := listSet_all_prop L_out h2 _ hrep2
  have hdisjR : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [R₁, R₂, listSet, List.mem_toFinset, List.mem_map] at hr1 hr2
    rcases hr1 with ⟨a, ha, rfl⟩; rcases hr2 with ⟨b, hb, hba⟩
    have hval := congrArg ZMod.val hba
    rw [ZMod.val_natCast_of_lt (by simpa using (List.all_eq_true.mp h2) b hb),
      ZMod.val_natCast_of_lt (by simpa using (List.all_eq_true.mp h1) a ha)] at hval
    have hne := (List.all_eq_true.mp ((List.all_eq_true.mp hdisj) a ha)) b hb
    simp only [bne_iff_ne, ne_eq] at hne; exact hne hval
  have hdisj_cl : Disjoint (cosetClosure (2 ^ m - 1) 2 R₁) (cosetClosure (2 ^ m - 1) 2 R₂) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases mem_cosetClosure_iff.mp hx₁ with ⟨r₁, hr₁, hxr₁⟩
    rcases mem_cosetClosure_iff.mp hx₂ with ⟨r₂, hr₂, hxr₂⟩
    have h1' := cosetRep_eq_of_mem hcop hxr₁; have h2' := cosetRep_eq_of_mem hcop hxr₂
    rw [cosetRep_eq_self_of_isCosetRepNat hm (hR₁ r₁ hr₁)] at h1'
    rw [cosetRep_eq_self_of_isCosetRepNat hm (hR₂ r₂ hr₂)] at h2'
    exact Finset.disjoint_left.mp hdisjR hr₁ ((h1'.symm.trans h2') ▸ hr₂)
  have hcard1 : #(cosetClosure (2 ^ m - 1) 2 R₁) = (L_in.map (cosetSizeNat (2 ^ m - 1) m)).sum := by
    rw [card_cosetClosure_eq_sum_cosetSizeNat hm R₁ hR₁, sum_cosetSizeNat_listSet L_in hnd1' h1]
  have huniv : cosetClosure (2 ^ m - 1) 2 R₁ ∪ cosetClosure (2 ^ m - 1) 2 R₂ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisj_cl, hcard1,
      card_cosetClosure_eq_sum_cosetSizeNat hm R₂ hR₂, sum_cosetSizeNat_listSet L_out hnd2' h2,
      hsum, ZMod.card]
  have hreps : cosetReps (2 ^ m - 1) 2 (cosetClosure (2 ^ m - 1) 2 R₁) = R₁ := by
    rw [cosetReps_cosetClosure hcop, cosetReps_cosetClosure_eq_of_isCosetRepNat hm R₁ hR₁]
  exact ⟨h1, h2, hnd1', hnd2', hdisj_cl, huniv, hcard1, hreps⟩

theorem exponentSet_list_of_poly2_cert {P : (ZMod 2)[X]} {m : ℕ} [NeZero (2 ^ m - 1)]
    {pTail : List ℕ} (hP : P = polyOfExps (m :: pTail)) (hp : sortedDesc (m :: pTail) = true)
    (hm : 2 ≤ m) [hirr : Fact (Irreducible P)]
    (hα : IsPrimitiveRoot (AdjoinRoot.root P) (2 ^ m - 1))
    (sq : List (List ℕ)) (hsq_len : sq.length = m) (hsq : isSqChain m pTail [1] sq = true)
    {gHead : ℕ} {gTail : List ℕ} (hg : sortedDesc (gHead :: gTail) = true)
    (hdvd_Xn : modPStep gHead gTail (2 ^ m) [2 ^ m - 1, 0] = []) (L_in L_out : List ℕ)
    (hpart : isCosetPart m L_in L_out = true)
    (hcard_in : (L_in.map (cosetSizeNat (2 ^ m - 1) m)).sum = 2 ^ m - 1 - gHead)
    (certs : List (ℕ × List ℕ)) (hcerts_map : certs.map Prod.fst = L_out)
    (hcerts : certs.all (fun c ↦
      let xr := powFromSqP m pTail sq (if c.1 = 0 then 0 else (2 ^ m - 1) - c.1)
      match c.2 with
      | [] => false
      | mh :: mt => sortedDesc c.2 && (c.2.all (· ≤ m)) &&
          (modPStep mh mt (gHead + 1) (gHead :: gTail) == []) &&
          (evalModPAux m pTail xr c.2 0 (m + 1) == [])) = true) :
    polyOfExps (gHead :: gTail) ∣ Polynomial.X ^ (2 ^ m - 1) - 1 ∧
      exponentSet (2 ^ m - 1) (AdjoinRoot.root P) (polyOfExps (gHead :: gTail)) =
        cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in) := by
  revert hirr hα; rw [hP]; intro _ hα
  let P₀ := polyOfExps (m :: pTail); let α := AdjoinRoot.root P₀
  let g := polyOfExps (gHead :: gTail)
  have hα_mk : α = AdjoinRoot.mk P₀ (polyOfExps [1]) := by rw [polyOfExps_X, AdjoinRoot.mk_X]
  have hXn_eq : (Polynomial.X ^ (2 ^ m - 1) - 1 : (ZMod 2)[X]) = polyOfExps [2 ^ m - 1, 0] := by
    rw [polyOfExps_cons, polyOfExps_one, CharTwo.sub_eq_add]
  have hXn_s : sortedDesc [2 ^ m - 1, 0] = true := sortedDesc_cons_iff.mpr ⟨fun y hy ↦ by
    rcases List.mem_singleton.mp hy with rfl
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)), rfl⟩
  have hXn_lt : ∀ e ∈ [2 ^ m - 1, 0], e < gHead + 2 ^ m := fun e he ↦
    (List.mem_cons.mp he).elim
      (· ▸ Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos) (Nat.le_add_left _ _))
      fun he' ↦ by
        rcases List.mem_singleton.mp he' with rfl; exact Nat.add_pos_right _ (Nat.two_pow_pos m)
  have hdvd : g ∣ Polynomial.X ^ (2 ^ m - 1) - 1 := by
    rw [hXn_eq]; exact (modPStep_eq_nil_iff hg hXn_s hXn_lt).mp hdvd_Xn
  refine ⟨hdvd, ?_⟩
  have hcop := coprime_two_two_pow_sub_one' m (by omega)
  obtain ⟨_, h2, _, _, _, huniv, hcard_cl, _⟩ := cosetPart_spec (by omega) hpart
  have hroot_out : ∀ r ∈ listSet (2 ^ m - 1) L_out, Polynomial.aeval ((α ^ r.val)⁻¹) g = 0 := by
    intro r hr; simp only [listSet, List.mem_toFinset, List.mem_map] at hr
    rcases hr with ⟨y, hy, rfl⟩
    have hyn : y < 2 ^ m - 1 := by simpa using (List.all_eq_true.mp h2) y hy
    rw [← hcerts_map, List.mem_map] at hy
    rcases hy with ⟨⟨ry, mr⟩, hmem_c, hfst⟩; dsimp at hfst; subst hfst
    have hok := (List.all_eq_true.mp hcerts) (ry, mr) hmem_c; dsimp only at hok
    rcases mr with _ | ⟨mh, mt⟩
    · simp at hok
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨hm_s, hm_le⟩, hdvd_m⟩, hev_m⟩ := hok
      have hm_lt' : ∀ e ∈ mh :: mt, e < m + 1 := fun e he ↦
        Nat.lt_succ_of_le (by simpa using (List.all_eq_true.mp hm_le) e he)
      have hg_lt' : ∀ e ∈ gHead :: gTail, e < mh + (gHead + 1) := fun e he ↦
        (List.mem_cons.mp he).elim (fun h ↦ by omega)
          fun he' ↦ by have := (sortedDesc_cons_iff.mp hg).1 e he'; omega
      have hmr_dvd : polyOfExps (mh :: mt) ∣ g := (modPStep_eq_nil_iff hm_s hg hg_lt').mp hdvd_m
      let d_inv := if ry = 0 then 0 else (2 ^ m - 1) - ry
      have hd_lt : d_inv < 2 ^ sq.length := by
        rw [hsq_len]; dsimp [d_inv]; split_ifs
        · exact Nat.two_pow_pos m
        · have : ry < 2 ^ m := lt_of_lt_of_le hyn (Nat.sub_le (2 ^ m) 1); omega
      obtain ⟨hpw_lt, hpw_s, hpw_mk⟩ := isSqChain_spec hp sq [1] (fun e he ↦ by
        simp at he; omega) rfl hsq d_inv [0] hd_lt (fun e he ↦ by simp at he; omega) rfl
      rw [← powFromSqP] at hpw_lt hpw_s hpw_mk
      rw [polyOfExps_one, map_one, one_mul, ← hα_mk] at hpw_mk
      have hpow_inv : α ^ d_inv = (α ^ (ry : ZMod (2 ^ m - 1)).val)⁻¹ := by
        rw [ZMod.val_natCast_of_lt hyn]; refine (inv_eq_of_mul_eq_one_right ?_).symm
        dsimp [d_inv]; split_ifs with h0
        · subst h0; simp
        · rw [← pow_add, show ry + (2 ^ m - 1 - ry) = 2 ^ m - 1 by omega, hα.pow_eq_one]
      have hev0 := aeval_polyOfExps_eq_zero_of_evalModPAux hp (by omega) hpw_lt hpw_s
        (nodup_of_sortedDesc hm_s) hm_lt' hev_m
      rw [hpw_mk, hpow_inv] at hev0
      rcases hmr_dvd with ⟨q, hq⟩; rw [hq, map_mul, hev0, zero_mul]
  have hsub : exponentSet (2 ^ m - 1) α g ⊆ cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in) :=
    fun x hx ↦ by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with h1' | h2'
    · exact h1'
    · exfalso; rcases mem_cosetClosure_iff.mp h2' with ⟨r, hr, hxr⟩
      have hcl := exponentSet_subset_of_mem_cyclotomicCoset (F := ZMod 2) hα g hx
      rw [ZMod.card] at hcl; rw [ZMod.mem_cyclotomicCoset_comm hcop] at hxr
      exact (mem_exponentSet_iff.mp (hcl hxr)) (hroot_out r hr)
  have hcard_exp : #(exponentSet (2 ^ m - 1) α g) = 2 ^ m - 1 - gHead := by
    rw [card_exponentSet_eq_finrank_cyclicCodeOfGenPoly hα hdvd,
      TauCeti.finrank_cyclicCodeOfGenPoly hdvd,
      (natDegree_polyOfExps (sortedDesc_cons_iff.mp hg).1).1]
  rw [hcard_in] at hcard_cl
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_exp, hcard_cl])

/-- List of set bit positions `< m` of `s` (`s.bitSupport` as a list). -/
@[expose] def bitsOfNat (m s : ℕ) : List ℕ := (List.range m).filter fun t ↦ s.testBit t

private lemma toFinset_bitsOfNat {m s : ℕ} (hs : s < 2 ^ m) :
    (bitsOfNat m s).toFinset = s.bitSupport := by
  ext t; simp only [bitsOfNat, List.mem_toFinset, List.mem_filter, List.mem_range,
    Nat.mem_bitSupport_iff]
  exact ⟨fun h ↦ h.2, fun ht ↦ ⟨Finset.mem_range.mp
    (Nat.lt_two_pow_iff_bitSupport_subset_range.mp hs (Nat.mem_bitSupport_iff.mpr ht)), ht⟩⟩

/-- Boolean check that `check` holds on every subset sum `acc + ∑_{b ∈ V} 2^b` of `bs`. -/
@[expose] def allSubmasksAux (check : ℕ → Bool) (acc : ℕ) : List ℕ → Bool
  | [] => check acc
  | b :: bs => allSubmasksAux check acc bs && allSubmasksAux check (acc + 2 ^ b) bs

private lemma allSubmasksAux_iff (check : ℕ → Bool) (acc : ℕ) :
    ∀ (bs : List ℕ), bs.Nodup →
      (allSubmasksAux check acc bs = true ↔ ∀ V ⊆ bs.toFinset, check (acc + ∑ t ∈ V, 2 ^ t) = true)
  | [], _ => by simp [allSubmasksAux]
  | b :: bs, hnd => by
    obtain ⟨hb_not, hnd'⟩ := List.nodup_cons.mp hnd
    rw [allSubmasksAux, Bool.and_eq_true, allSubmasksAux_iff check acc bs hnd',
      allSubmasksAux_iff check (acc + 2 ^ b) bs hnd']
    constructor
    · rintro ⟨h1, h2⟩ V hV; by_cases hbV : b ∈ V
      · have hV' : V.erase b ⊆ bs.toFinset := fun t ht ↦ by
          have := hV (Finset.erase_subset _ _ ht)
          rw [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left (Finset.ne_of_mem_erase ht)
        rw [show acc + ∑ t ∈ V, 2 ^ t = (acc + 2 ^ b) + ∑ t ∈ V.erase b, 2 ^ t by
          rw [← Finset.add_sum_erase V (fun t ↦ 2 ^ t) hbV]; ring]; exact h2 _ hV'
      · exact h1 V fun t ht ↦ by
          have := hV ht; rw [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left fun heq ↦ hbV (heq ▸ ht)
    · intro hall; refine ⟨fun V hV ↦ hall V (hV.trans (by simp)), fun V hV ↦ ?_⟩
      have hbV : b ∉ V := fun hmem ↦ hb_not (List.mem_toFinset.mp (hV hmem))
      have hV' : insert b V ⊆ (b :: bs).toFinset := by
        rw [List.toFinset_cons]; exact Finset.insert_subset_insert b hV
      exact (show (acc + 2 ^ b) + ∑ t ∈ V, 2 ^ t = acc + ∑ t ∈ insert b V, 2 ^ t by
        rw [Finset.sum_insert hbV]; ring) ▸ hall _ hV'

private lemma properCoveredSet_subset_of_allSubmasksAux {m : ℕ} (s : ℕ)
    (hs : s < 2 ^ m) (check : ℕ → Bool)
    (hcheck : allSubmasksAux (fun k ↦ (k == s) || check k) 0 (bitsOfNat m s) = true)
    {S : Finset (ZMod (2 ^ m - 1))}
    (hS : ∀ k < s, check k = true → ((k : ℕ) : ZMod (2 ^ m - 1)) ∈ S) :
    properCoveredSet m s ⊆ S := by
  intro x hx; rcases mem_properCoveredSet_iff.mp hx with ⟨V, hV, rfl⟩
  have hlt : ∑ t ∈ V, 2 ^ t < s := sum_two_pow_lt_of_ssubset hV
  have hres := (allSubmasksAux_iff _ 0 (bitsOfNat m s) (List.Nodup.filter _ List.nodup_range)).mp
    hcheck V (toFinset_bitsOfNat hs ▸ hV.subset)
  simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at hres
  exact hS _ hlt (hres.resolve_left hlt.ne)

private lemma natCast_mem_properCoveredSet_of_submask {m a b : ℕ}
    (hsub : (a &&& b == a) && (a != b) = true) :
    ((a : ℕ) : ZMod (2 ^ m - 1)) ∈ properCoveredSet m b := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hsub
  refine mem_properCoveredSet_iff.mpr ⟨a.bitSupport, Finset.ssubset_iff_subset_ne.mpr
    ⟨fun t ht ↦ ?_, fun heq ↦ (bne_iff_ne.mp hsub.2) (Nat.bitSupport_inj.mp heq)⟩,
    by rw [Nat.sum_two_pow_bitSupport]⟩
  rw [Nat.mem_bitSupport_iff] at ht ⊢
  have htb : (a &&& b).testBit t = true := hsub.1.symm ▸ ht
  rw [Nat.testBit_and, Bool.and_eq_true] at htb; exact htb.2

/-- Membership of `k mod n` in the 2-cyclotomic coset closure of `L`. -/
@[expose] def inCosetList (n m : ℕ) (L : List ℕ) (k : ℕ) : Bool :=
  L.any fun r ↦ (List.range m).any fun j ↦ (r * 2 ^ j) % n == k

private lemma mem_cosetClosure_listSet_of_inCosetList {n m : ℕ} [NeZero n] (L : List ℕ) (k : ℕ)
    (hin : inCosetList n m L k = true) :
    ((k : ℕ) : ZMod n) ∈ cosetClosure n 2 (listSet n L) := by
  simp only [inCosetList, List.any_eq_true, List.mem_range, beq_iff_eq] at hin
  rcases hin with ⟨r, hr, j, _, hj⟩
  exact mem_cosetClosure_iff.mpr ⟨(r : ZMod n),
    by simp only [listSet, List.mem_toFinset, List.mem_map]; exact ⟨r, hr, rfl⟩,
    ZMod.mem_cyclotomicCoset.mpr ⟨j, by rw [← hj]; push_cast; simp⟩⟩

theorem cyclicDescendant_list_of_cert {m : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    (L_in L_dd : List ℕ) (h1 : L_in.all (· < 2 ^ m - 1) = true)
    (h2 : L_dd.all (· < 2 ^ m - 1) = true)
    (hnd2 : L_dd.Nodup) (hrep1 : L_in.all (isCosetRepNat (2 ^ m - 1) m) = true)
    (hrep2 : L_dd.all (isCosetRepNat (2 ^ m - 1) m) = true)
    (hsub_ok : L_in.all (fun s ↦ allSubmasksAux
      (fun k ↦ (k == s) || inCosetList (2 ^ m - 1) m L_dd k) 0 (bitsOfNat m s)) = true)
    (ddWits : List (ℕ × ℕ × ℕ)) (hw_map : ddWits.map Prod.fst = L_dd)
    (hw_ok : ddWits.all (fun w ↦ (w.2.1 ∈ L_in) && (w.2.2 &&& w.2.1 == w.2.2) &&
      (w.2.2 != w.2.1) && (List.range m).any fun j ↦ (w.2.2 * 2 ^ j) % (2 ^ m - 1) == w.1) =
      true) :
    cyclicDescendantExponentSet m (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in)) =
      cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_dd) ∧
    cosetReps (2 ^ m - 1) 2 (cyclicDescendantExponentSet m
      (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in))) = listSet (2 ^ m - 1) L_dd ∧
    #(cyclicDescendantExponentSet m (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in))) =
      (L_dd.map (cosetSizeNat (2 ^ m - 1) m)).sum := by
  have hcop := coprime_two_two_pow_sub_one' m hm
  let R₁ := listSet (2 ^ m - 1) L_in; let R₂ := listSet (2 ^ m - 1) L_dd
  have hR₁ := listSet_all_prop L_in h1 _ hrep1; have hR₂ := listSet_all_prop L_dd h2 _ hrep2
  have hcr₁ : cosetReps (2 ^ m - 1) 2 (cosetClosure (2 ^ m - 1) 2 R₁) = R₁ := by
    rw [cosetReps_cosetClosure hcop, cosetReps_cosetClosure_eq_of_isCosetRepNat hm R₁ hR₁]
  have hsub : cyclicDescendantExponentSet m (cosetClosure (2 ^ m - 1) 2 R₁) ⊆
      cosetClosure (2 ^ m - 1) 2 R₂ := by
    intro x hx; rcases mem_cyclicDescendantExponentSet_iff.mp hx with ⟨s, hs, hxs⟩
    rw [hcr₁] at hs
    have hs_in : s.val ∈ L_in := by
      simp only [R₁, listSet, List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨y, hy, rfl⟩
      rwa [ZMod.val_natCast_of_lt (by simpa using (List.all_eq_true.mp h1) y hy)]
    have hs_lt : s.val < 2 ^ m := lt_of_lt_of_le s.val_lt (Nat.sub_le _ _)
    have hpc : properCoveredSet m s.val ⊆ cosetClosure (2 ^ m - 1) 2 R₂ :=
      properCoveredSet_subset_of_allSubmasksAux s.val hs_lt _
        ((List.all_eq_true.mp hsub_ok) s.val hs_in)
        (fun k _ hk ↦ mem_cosetClosure_listSet_of_inCosetList L_dd k hk)
    exact cosetClosure_idem _ 2 R₂ ▸ cosetClosure_mono _ 2 hpc hxs
  have hsup : cosetClosure (2 ^ m - 1) 2 R₂ ⊆
      cyclicDescendantExponentSet m (cosetClosure (2 ^ m - 1) 2 R₁) := by
    have hrep_sub : R₂ ⊆ cyclicDescendantExponentSet m (cosetClosure (2 ^ m - 1) 2 R₁) := by
      intro r hr; simp only [R₂, listSet, List.mem_toFinset, List.mem_map] at hr
      rcases hr with ⟨y, hy, rfl⟩
      rw [← hw_map, List.mem_map] at hy; rcases hy with ⟨⟨ry, s, a⟩, hw_mem, hfst⟩
      dsimp at hfst; subst hfst
      have hok := (List.all_eq_true.mp hw_ok) (ry, s, a) hw_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        beq_iff_eq] at hok
      obtain ⟨⟨⟨hs_in, hsub_a⟩, hne_a⟩, j, _, hj⟩ := hok
      have hs_R₁ : ((s : ℕ) : ZMod (2 ^ m - 1)) ∈ R₁ := by
        simp only [R₁, listSet, List.mem_toFinset, List.mem_map]; exact ⟨s, hs_in, rfl⟩
      have hs_val : (((s : ℕ) : ZMod (2 ^ m - 1))).val = s :=
        ZMod.val_natCast_of_lt (by simpa using (List.all_eq_true.mp h1) s hs_in)
      have ha_pc : ((a : ℕ) : ZMod (2 ^ m - 1)) ∈
          properCoveredSet m (((s : ℕ) : ZMod (2 ^ m - 1))).val := by
        rw [hs_val]; exact natCast_mem_properCoveredSet_of_submask
          (by simp [hsub_a, hne_a])
      exact mem_cyclicDescendantExponentSet_iff.mpr ⟨_, by rw [hcr₁]; exact hs_R₁,
        mem_cosetClosure_iff.mpr ⟨_, ha_pc,
          ZMod.mem_cyclotomicCoset.mpr ⟨j, by rw [← hj]; push_cast; simp⟩⟩⟩
    exact cosetClosure_eq_self (fun _ ↦ natCast_two_mul_mem_cyclicDescendantExponentSet (m := m)) ▸
      cosetClosure_mono _ 2 hrep_sub
  have heq := le_antisymm hsub hsup
  refine ⟨heq, by rw [heq, cosetReps_cosetClosure hcop, cosetReps_cosetClosure_eq_of_isCosetRepNat
    hm R₂ hR₂], by rw [heq, card_cosetClosure_eq_sum_cosetSizeNat hm R₂ hR₂,
    sum_cosetSizeNat_listSet L_dd hnd2 h2]⟩

theorem exponentDeg_listSet_of_cert {m d : ℕ} (hm : 1 ≤ m)
    (L : List ℕ) (hlt : L.all (· < 2 ^ m - 1) = true)
    (hle : L.all (fun s ↦ (bitsOfNat m s).length ≤ d) = true)
    (heq : L.any (fun s ↦ (bitsOfNat m s).length == d) = true) :
    exponentDeg m (cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L)) = d := by
  rw [exponentDeg_cosetClosure hm, exponentDeg_def]
  have hcard_eq : ∀ s ∈ L, (((s : ℕ) : ZMod (2 ^ m - 1))).val.bitSupport.card =
      (bitsOfNat m s).length := fun s hs ↦ by
    have hsn : s < 2 ^ m - 1 := by simpa using (List.all_eq_true.mp hlt) s hs
    have hsm : s < 2 ^ m := lt_of_lt_of_le hsn (Nat.sub_le _ _)
    rw [ZMod.val_natCast_of_lt hsn, ← toFinset_bitsOfNat hsm]
    change #(bitsOfNat m s).toFinset = (bitsOfNat m s).length
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  refine le_antisymm (Finset.sup_le fun x hx ↦ ?_) ?_
  · simp only [listSet, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨s, hs, rfl⟩; rw [hcard_eq s hs]
    exact by simpa using (List.all_eq_true.mp hle) s hs
  · simp only [List.any_eq_true, beq_iff_eq] at heq; rcases heq with ⟨s, hs, hlen⟩
    rw [← hlen, ← hcard_eq s hs]
    exact Finset.le_sup (f := fun x : ZMod (2 ^ m - 1) ↦ x.val.bitSupport.card)
      (by simp only [listSet, List.mem_toFinset, List.mem_map]; exact ⟨s, hs, rfl⟩)

/-- Narrow-sense BCH zero set `cosetClosure n 2 {1 .. dBCH - 2}` modulo `n`. -/
def bchZeroSet (n dBCH : ℕ) : Finset (ZMod n) :=
  cosetClosure n 2 ((Finset.Icc 1 (dBCH - 2)).image Nat.cast)
theorem bchZeroSet_def (n dBCH : ℕ) :
    bchZeroSet n dBCH = cosetClosure n 2 ((Finset.Icc 1 (dBCH - 2)).image Nat.cast) := (rfl)

/-- Canonical narrow-sense BCH exponent set `{ j : ZMod n | -j ∉ bchZeroSet n dBCH }`. -/
def bchExponentSet (n dBCH : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun j : ZMod n ↦ -j ∉ bchZeroSet n dBCH
theorem bchExponentSet_def (n dBCH : ℕ) [NeZero n] :
    bchExponentSet n dBCH = Finset.univ.filter fun j : ZMod n ↦ -j ∉ bchZeroSet n dBCH := (rfl)
@[simp] theorem mem_bchExponentSet_iff {n dBCH : ℕ} [NeZero n] {j : ZMod n} :
    j ∈ bchExponentSet n dBCH ↔ -j ∉ bchZeroSet n dBCH := by simp [bchExponentSet]

theorem bchExponentSet_list_of_cert {m dBCH : ℕ} [NeZero (2 ^ m - 1)]
    (hm : 1 ≤ m) (hd_lt : dBCH - 2 < 2 ^ m - 1) (L_in L_out : List ℕ)
    (hpart : isCosetPart m L_in L_out = true)
    (hin_ok : L_in.all (fun r ↦ (List.range m).all fun k ↦
      let v := (((if r = 0 then 0 else 2 ^ m - 1 - r) * 2 ^ k) % (2 ^ m - 1))
      decide (¬ (1 ≤ v ∧ v ≤ dBCH - 2))) = true)
    (hout_ok : L_out.all (fun r ↦ (List.range m).any fun k ↦
      let v := (((if r = 0 then 0 else 2 ^ m - 1 - r) * 2 ^ k) % (2 ^ m - 1))
      decide (1 ≤ v ∧ v ≤ dBCH - 2)) = true) :
    bchExponentSet (2 ^ m - 1) dBCH = cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in) := by
  have hcop := coprime_two_two_pow_sub_one' m hm
  obtain ⟨h1, h2, _, _, _, huniv, _, _⟩ := cosetPart_spec hm hpart
  have hneg_val : ∀ {r : ℕ}, r < 2 ^ m - 1 →
      (-(r : ZMod (2 ^ m - 1))).val = if r = 0 then 0 else 2 ^ m - 1 - r := fun {r} hr ↦ by
    split_ifs with h0
    · subst h0; simp
    · have hne : (r : ZMod (2 ^ m - 1)) ≠ 0 := fun h ↦
        h0 (by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hr, ZMod.val_zero] at hv)
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ZMod.val_natCast_of_lt hr]
  have hneg_iff : ∀ r : ZMod (2 ^ m - 1), -r ∈ bchZeroSet (2 ^ m - 1) dBCH ↔
      ∃ k < m, ((((-r).val * 2 ^ k) % (2 ^ m - 1)) ∈ Finset.Icc 1 (dBCH - 2)) := fun r ↦ by
    rw [bchZeroSet_def, mem_cosetClosure_iff]; constructor
    · rintro ⟨_, hz, hrz⟩; rcases Finset.mem_image.mp hz with ⟨z, hzI, rfl⟩
      rw [ZMod.mem_cyclotomicCoset_comm hcop, cyclotomicCoset_two_eq_image_range m hm (-r),
        Finset.mem_image] at hrz
      rcases hrz with ⟨k, hk, hkr⟩; have hv := congrArg ZMod.val hkr
      rw [ZMod.val_mul, zmod_two_pow_val, Nat.mul_mod_mod, ZMod.val_natCast_of_lt
        (lt_of_le_of_lt (Finset.mem_Icc.mp hzI).2 hd_lt)] at hv
      exact ⟨k, Finset.mem_range.mp hk, hv ▸ hzI⟩
    · rintro ⟨k, _, hv⟩
      refine ⟨((((-r).val * 2 ^ k) % (2 ^ m - 1) : ℕ) : ZMod (2 ^ m - 1)),
        Finset.mem_image.mpr ⟨_, hv, rfl⟩, ?_⟩
      rw [ZMod.mem_cyclotomicCoset_comm hcop]
      exact ZMod.mem_cyclotomicCoset.mpr ⟨k, by push_cast; simp⟩
  have hpow_mem_iff : ∀ (t : ℕ) (y : ZMod (2 ^ m - 1)),
      y * ((2 : ℕ) : ZMod (2 ^ m - 1)) ^ t ∈ bchExponentSet (2 ^ m - 1) dBCH ↔
        y ∈ bchExponentSet (2 ^ m - 1) dBCH := fun t ↦ by
    have h2' : ∀ z : ZMod (2 ^ m - 1),
        ((2 : ℕ) : ZMod (2 ^ m - 1)) * z ∈ bchExponentSet (2 ^ m - 1) dBCH ↔
          z ∈ bchExponentSet (2 ^ m - 1) dBCH := fun z ↦ by
      simp only [mem_bchExponentSet_iff, bchZeroSet_def, mem_cosetClosure_iff, not_iff_not]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hinv := ZMod.inv_mul_mem_cyclotomicCoset hcop h
        rwa [Nat.cast_ofNat, mul_neg, ← mul_assoc,
          ZMod.inv_mul_of_unit 2 ((ZMod.isUnit_iff_coprime 2 (2 ^ m - 1)).mpr hcop),
          one_mul] at hinv
      · simpa [← neg_mul_eq_mul_neg, mul_comm z] using ZMod.mul_pow_mem_cyclotomicCoset h 1
    induction t with
    | zero => intro y; simp
    | succ t ih => intro y; rw [pow_succ', ← mul_assoc, mul_comm y, ih, h2']
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with h1' | h2'
    · exact h1'
    · exfalso; rcases mem_cosetClosure_iff.mp h2' with ⟨r, hr, hxr⟩
      rcases ZMod.mem_cyclotomicCoset.mp hxr with ⟨k, rfl⟩
      have hr_exp := (hpow_mem_iff k r).mp hx; rw [mem_bchExponentSet_iff, hneg_iff] at hr_exp
      simp only [listSet, List.mem_toFinset, List.mem_map] at hr; rcases hr with ⟨y, hy, rfl⟩
      have hyn : y < 2 ^ m - 1 := by simpa using (List.all_eq_true.mp h2) y hy
      have hok := (List.all_eq_true.mp hout_ok) y hy
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at hok
      rcases hok with ⟨j, hj, hv⟩
      exact hr_exp ⟨j, hj, by rw [hneg_val hyn]; exact Finset.mem_Icc.mpr hv⟩
  · rcases mem_cosetClosure_iff.mp hx with ⟨r, hr, hxr⟩
    rcases ZMod.mem_cyclotomicCoset.mp hxr with ⟨k, rfl⟩
    refine (hpow_mem_iff k r).mpr ?_; rw [mem_bchExponentSet_iff, hneg_iff]; rintro ⟨j, hj, hv⟩
    simp only [listSet, List.mem_toFinset, List.mem_map] at hr; rcases hr with ⟨y, hy, rfl⟩
    have hyn : y < 2 ^ m - 1 := by simpa using (List.all_eq_true.mp h1) y hy
    have hok := (List.all_eq_true.mp hin_ok) y hy
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
    exact (hok j hj) (by rw [← hneg_val hyn]; exact Finset.mem_Icc.mp hv)

theorem consec_zeros_list_of_cert {m δ : ℕ} [NeZero (2 ^ m - 1)] (hm : 1 ≤ m)
    (hd_lt : δ - 1 ≤ 2 ^ m - 1) (L_in L_out : List ℕ) (hpart : isCosetPart m L_in L_out = true)
    (hwit : (List.range (δ - 1)).all (fun j ↦ let v := (2 ^ m - 1) - 1 - j
      L_out.any fun r ↦ (List.range m).any fun k ↦ (r * 2 ^ k) % (2 ^ m - 1) == v) = true) :
    ∀ j ∈ Finset.range (δ - 1),
      -((1 + j : ℕ) : ZMod (2 ^ m - 1)) ∉
        cosetClosure (2 ^ m - 1) 2 (listSet (2 ^ m - 1) L_in) := by
  have hdisj := (cosetPart_spec hm hpart).2.2.2.2.1
  intro j hj; have hj_lt : j < δ - 1 := Finset.mem_range.mp hj
  have hok := (List.all_eq_true.mp hwit) j (List.mem_range.mpr hj_lt)
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hok
  rcases hok with ⟨r, hr, k, _, hmod⟩
  have hneg : -((1 + j : ℕ) : ZMod (2 ^ m - 1)) = (((2 ^ m - 1 - 1 - j : ℕ) : ZMod _)) :=
    neg_eq_of_add_eq_zero_right <| by
      rw [← Nat.cast_add, show 1 + j + (2 ^ m - 1 - 1 - j) = 2 ^ m - 1 by omega, ZMod.natCast_self]
  exact Finset.disjoint_right.mp hdisj (mem_cosetClosure_iff.mpr ⟨r,
    by simp only [listSet, List.mem_toFinset, List.mem_map]; exact ⟨r, hr, rfl⟩,
    ZMod.mem_cyclotomicCoset.mpr ⟨k, by rw [hneg, ← hmod]; push_cast; simp⟩⟩)

/-- Binary vector `Fin N → ZMod 2` encoded by the low `N` bits of a natural number `x`. -/
def vecOfNat (N x : ℕ) : Fin N → ZMod 2 := fun i ↦ if x.testBit i.1 then 1 else 0
theorem vecOfNat_def (N x : ℕ) :
    vecOfNat N x = fun i ↦ if x.testBit i.1 then 1 else 0 := (rfl)
@[simp] theorem vecOfNat_apply (N x : ℕ) (i : Fin N) :
    vecOfNat N x i = if x.testBit i.1 then 1 else 0 := (rfl)
theorem vecOfNat_zero (N : ℕ) : vecOfNat N 0 = 0 := by ext i; simp [vecOfNat]
theorem vecOfNat_xor (N a b : ℕ) : vecOfNat N (a ^^^ b) = vecOfNat N a + vecOfNat N b := by
  ext i; simp only [vecOfNat, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i.1 <;> cases b.testBit i.1 <;> decide

/-- Bitwise XOR linear combination of integer row masks selected by `mask`. -/
@[expose] def xorFold {k : ℕ} (rows : Fin k → ℕ) (mask : ℕ) : ℕ :=
  Fin.foldl k (fun acc i ↦ if mask.testBit i.1 then acc ^^^ rows i else acc) 0

theorem vecOfNat_xorFold {k N : ℕ} (rows : Fin k → ℕ) (mask : ℕ) :
    vecOfNat N (xorFold rows mask) =
      ∑ i : Fin k, (if mask.testBit i.1 then (1 : ZMod 2) else 0) • vecOfNat N (rows i) := by
  have hP : ∀ (n : ℕ) (hn : n ≤ k), vecOfNat N (Fin.foldl n
      (fun acc i ↦ if mask.testBit i.1 then acc ^^^ rows (Fin.castLE hn i) else acc) 0) =
      ∑ i : Fin n, (if mask.testBit i.1 then (1 : ZMod 2) else 0) •
        vecOfNat N (rows (Fin.castLE hn i)) := fun n ↦ by
    induction n with
    | zero => intro _; simp [Fin.foldl_zero, vecOfNat_zero]
    | succ n ih =>
      intro hn; rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc]; have hprev := ih (by omega)
      simp only [Fin.last]
      change vecOfNat N (if mask.testBit n then Fin.foldl n (fun acc i ↦ if mask.testBit i.1
        then acc ^^^ rows (Fin.castLE (by omega) i) else acc) 0 ^^^ rows ⟨n, hn⟩ else
        Fin.foldl n (fun acc i ↦ if mask.testBit i.1 then acc ^^^ rows (Fin.castLE (by omega) i)
        else acc) 0) = _
      split_ifs <;> [rw [vecOfNat_xor, hprev, one_smul]; rw [hprev, zero_smul, add_zero]] <;> rfl
  simpa [xorFold] using hP k le_rfl

/-- Bitmask with bit `pivs j` set for every `j : Fin r`. -/
@[expose] def maskOfFin {r : ℕ} (pivs : Fin r → ℕ) : ℕ :=
  Fin.foldl r (fun acc j ↦ acc ||| (1 <<< pivs j)) 0

private lemma testBit_maskOfFin {r : ℕ} (pivs : Fin r → ℕ) (j : Fin r) :
    (maskOfFin pivs).testBit (pivs j) = true := by
  have hP : ∀ (n : ℕ) (hn : n ≤ r) (j : Fin r), j.1 < n → (Fin.foldl n
      (fun acc i ↦ acc ||| (1 <<< pivs (Fin.castLE hn i))) 0).testBit (pivs j) = true := by
    intro n; induction n with
    | zero => intro _ j hj; omega
    | succ n ih =>
      intro hn j hj; rw [Fin.foldl_succ_last, Nat.testBit_or, Bool.or_eq_true]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
      · exact Or.inl (ih (by omega) j hj_lt)
      · right; simp [Fin.last, (Fin.ext hj_eq.symm : (⟨n, hn⟩ : Fin r) = j), Nat.testBit_shiftLeft]
  exact hP r le_rfl j j.2

private lemma testBit_eq_decide_of_cert {r : ℕ} (pivs : Fin r → ℕ)
    (hpiv_inj : Function.Injective pivs) {x : ℕ} {j j' : Fin r}
    (hcert : x &&& maskOfFin pivs = 1 <<< pivs j) :
    x.testBit (pivs j') = decide (j = j') := by
  have h2 := congrArg (fun y : ℕ ↦ y.testBit (pivs j')) hcert
  rw [Nat.testBit_and, testBit_maskOfFin pivs j', Bool.and_true, Nat.testBit_shiftLeft] at h2
  rw [h2]; by_cases hjj' : j = j'
  · subst hjj'; simp
  · have hne : pivs j ≠ pivs j' := hpiv_inj.ne hjj'
    by_cases hle : pivs j ≤ pivs j'
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pivs j' - pivs j ≠ 0)
      simp [hle, ht, hjj', Nat.testBit_succ]
    · simp [hle, hjj']

theorem linearIndependent_of_natMask_cert {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {N r : ℕ} (f : M →ₗ[ZMod 2] (Fin N → ZMod 2)) (v : Fin r → M) (rows : Fin r → ℕ)
    (himg : ∀ j, f (v j) = vecOfNat N (rows j)) (pivs : Fin r → ℕ)
    (hpiv_lt : ∀ j, pivs j < N) (hpiv_inj : Function.Injective pivs)
    (hcert : (let pm := maskOfFin pivs
      (List.finRange r).all (fun j ↦ (rows j &&& pm) == (1 <<< pivs j))) = true) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]; intro a ha j'
  have h0 := congrArg f ha; rw [map_sum, map_zero] at h0
  have hev := congrFun h0 ⟨pivs j', hpiv_lt j'⟩
  simp only [Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul, Pi.zero_apply] at hev
  have hkr : ∀ j : Fin r, f (v j) ⟨pivs j', hpiv_lt j'⟩ = if j = j' then 1 else 0 := fun j ↦ by
    have hok := (List.all_eq_true.mp hcert) j (List.mem_finRange j); simp only [beq_iff_eq] at hok
    rw [himg j, vecOfNat, testBit_eq_decide_of_cert pivs hpiv_inj hok]
    by_cases hjj' : j = j' <;> simp [hjj']
  simp_rw [hkr] at hev; simpa using hev

theorem linearIndependent_comb_of_natMask_cert {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {N k r : ℕ} (f : M →ₗ[ZMod 2] (Fin N → ZMod 2)) (b : Fin k → M)
    (rows : Fin k → ℕ) (himg : ∀ i, f (b i) = vecOfNat N (rows i)) (masks : Fin r → ℕ)
    (pivs : Fin r → ℕ) (hpiv_lt : ∀ j, pivs j < N) (hpiv_inj : Function.Injective pivs)
    (hcert : (let pm := maskOfFin pivs
      (List.finRange r).all (fun j ↦ (xorFold rows (masks j) &&& pm) == (1 <<< pivs j))) = true) :
    LinearIndependent (ZMod 2) (fun j : Fin r ↦
      ∑ i : Fin k, (if (masks j).testBit i.1 then (1 : ZMod 2) else 0) • b i) :=
  linearIndependent_of_natMask_cert f _ (fun j ↦ xorFold rows (masks j))
    (fun j ↦ by simp only [map_sum, map_smul, himg, ← vecOfNat_xorFold])
    pivs hpiv_lt hpiv_inj hcert

theorem linearIndependent_ker_comb_of_cert {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {k r : ℕ} (b : Fin k → M) (hb : LinearIndependent (ZMod 2) b) (masks : Fin r → ℕ)
    (pivs : Fin r → ℕ) (hpiv_lt : ∀ t, pivs t < k) (hpiv_inj : Function.Injective pivs)
    (hcert : (let pm := maskOfFin pivs
      (List.finRange r).all (fun t ↦ (masks t &&& pm) == (1 <<< pivs t))) = true) :
    LinearIndependent (ZMod 2)
      (fun t : Fin r ↦ ∑ i : Fin k, (if (masks t).testBit i.1 then (1 : ZMod 2) else 0) • b i) := by
  rw [Fintype.linearIndependent_iff]; intro a ha t'
  have hsum : ∑ i : Fin k,
      (∑ t : Fin r, a t * (if (masks t).testBit i.1 then (1 : ZMod 2) else 0)) • b i = 0 := by
    conv_rhs => rw [← ha]
    simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
  have hcoeff := Fintype.linearIndependent_iff.mp hb _ hsum ⟨pivs t', hpiv_lt t'⟩
  have hkr : ∀ t : Fin r, (if (masks t).testBit (pivs t') then (1 : ZMod 2) else 0) =
      if t = t' then 1 else 0 := fun t ↦ by
    have hok := (List.all_eq_true.mp hcert) t (List.mem_finRange t); simp only [beq_iff_eq] at hok
    rw [testBit_eq_decide_of_cert pivs hpiv_inj hok]
    by_cases htt' : t = t' <;> simp [htt']
  simp_rw [hkr] at hcoeff; simpa using hcoeff

end CosetAndRankHelpers

/-! ### 3. Concrete primitive binary fields `GF(16)`, `GF(64)`, `GF(128)`, `GF(256)` -/

section PrimitiveFields

/-- Primitive polynomial `X^4 + X + 1` over `GF(2)` for `GF(16)`. -/
noncomputable def primPoly4 : (ZMod 2)[X] := X ^ 4 + X + 1
theorem primPoly4_def : primPoly4 = X ^ 4 + X + 1 := (rfl)
theorem primPoly4_eq : primPoly4 = polyOfExps [4, 1, 0] := by
  simp [primPoly4_def, polyOfExps, add_assoc]
/-- Splitting field `GF(16) = GF(2)[X] / (X^4 + X + 1)`. -/
abbrev GF16 := AdjoinRoot primPoly4
/-- Distinguished primitive root `α16 = X mod (X^4 + X + 1)` in `GF(16)`. -/
noncomputable def α16 : GF16 := AdjoinRoot.root primPoly4
theorem α16_def : α16 = AdjoinRoot.root primPoly4 := (rfl)
instance instFactIrreduciblePrimPoly4 : Fact (Irreducible primPoly4) :=
  ⟨irreducible_polyOfExps primPoly4_eq rfl (by omega) (by decide)⟩
theorem finite_gf16 : Finite GF16 := finite_adjoinRoot_of_exps primPoly4_eq (by decide)
noncomputable instance instFintypeGF16 : Fintype GF16 :=
  let _ := finite_gf16; Fintype.ofFinite GF16
theorem card_gf16 : Fintype.card GF16 = 16 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_adjoinRoot_of_exps primPoly4_eq (by decide)
/-- Squaring chain `[X, X^2, X^4, X^8]` modulo `X^4 + X + 1`. -/
@[expose] def sq16 : List (List ℕ) := [[1], [2], [1, 0], [2, 0]]
theorem isPrimitiveRoot_α16 : IsPrimitiveRoot α16 15 := by
  rw [α16_def]
  exact isPrimitiveRoot_adjoinRoot_of_poly2_cert primPoly4_eq rfl (by omega) sq16 rfl (by decide)
    [3, 5] (by decide) (by decide) (by decide)

/-- Primitive polynomial `X^6 + X + 1` over `GF(2)` for `GF(64)`. -/
noncomputable def primPoly6 : (ZMod 2)[X] := X ^ 6 + X + 1
theorem primPoly6_def : primPoly6 = X ^ 6 + X + 1 := (rfl)
theorem primPoly6_eq : primPoly6 = polyOfExps [6, 1, 0] := by
  simp [primPoly6_def, polyOfExps, add_assoc]
/-- Splitting field `GF(64) = GF(2)[X] / (X^6 + X + 1)`. -/
abbrev GF64 := AdjoinRoot primPoly6
/-- Distinguished primitive root `α64 = X mod (X^6 + X + 1)` in `GF(64)`. -/
noncomputable def α64 : GF64 := AdjoinRoot.root primPoly6
theorem α64_def : α64 = AdjoinRoot.root primPoly6 := (rfl)
instance instFactIrreduciblePrimPoly6 : Fact (Irreducible primPoly6) :=
  ⟨irreducible_polyOfExps primPoly6_eq rfl (by omega) (by decide)⟩
theorem finite_gf64 : Finite GF64 := finite_adjoinRoot_of_exps primPoly6_eq (by decide)
noncomputable instance instFintypeGF64 : Fintype GF64 :=
  let _ := finite_gf64; Fintype.ofFinite GF64
theorem card_gf64 : Fintype.card GF64 = 64 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_adjoinRoot_of_exps primPoly6_eq (by decide)
/-- Squaring chain `[X, X^2, ..., X^32]` modulo `X^6 + X + 1`. -/
@[expose] def sq64 : List (List ℕ) := [[1], [2], [4], [3, 2], [4, 1, 0], [3, 0]]
theorem isPrimitiveRoot_α64 : IsPrimitiveRoot α64 63 := by
  rw [α64_def]
  exact isPrimitiveRoot_adjoinRoot_of_poly2_cert primPoly6_eq rfl (by omega) sq64 rfl (by decide)
    [3, 3, 7] (by decide) (by decide) (by decide)

/-- Primitive polynomial `X^7 + X + 1` over `GF(2)` for `GF(128)`. -/
noncomputable def primPoly7 : (ZMod 2)[X] := X ^ 7 + X + 1
theorem primPoly7_def : primPoly7 = X ^ 7 + X + 1 := (rfl)
theorem primPoly7_eq : primPoly7 = polyOfExps [7, 1, 0] := by
  simp [primPoly7_def, polyOfExps, add_assoc]
/-- Splitting field `GF(128) = GF(2)[X] / (X^7 + X + 1)`. -/
abbrev GF128 := AdjoinRoot primPoly7
/-- Distinguished primitive root `α128 = X mod (X^7 + X + 1)` in `GF(128)`. -/
noncomputable def α128 : GF128 := AdjoinRoot.root primPoly7
theorem α128_def : α128 = AdjoinRoot.root primPoly7 := (rfl)
instance instFactIrreduciblePrimPoly7 : Fact (Irreducible primPoly7) :=
  ⟨irreducible_polyOfExps primPoly7_eq rfl (by omega) (by decide)⟩
theorem finite_gf128 : Finite GF128 := finite_adjoinRoot_of_exps primPoly7_eq (by decide)
noncomputable instance instFintypeGF128 : Fintype GF128 :=
  let _ := finite_gf128; Fintype.ofFinite GF128
theorem card_gf128 : Fintype.card GF128 = 128 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_adjoinRoot_of_exps primPoly7_eq (by decide)
/-- Squaring chain `[X, X^2, ..., X^64]` modulo `X^7 + X + 1`. -/
@[expose] def sq128 : List (List ℕ) := [[1], [2], [4], [2, 1], [4, 2], [4, 2, 1], [4, 1]]
theorem isPrimitiveRoot_α128 : IsPrimitiveRoot α128 127 := by
  rw [α128_def]
  exact isPrimitiveRoot_adjoinRoot_of_poly2_cert primPoly7_eq rfl (by omega) sq128 rfl (by decide)
    [127] (by decide) (by decide) (by decide)

/-- Primitive polynomial `X^8 + X^4 + X^3 + X^2 + 1` over `GF(2)` for `GF(256)`. -/
noncomputable def primPoly8 : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1
theorem primPoly8_def : primPoly8 = X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := (rfl)
theorem primPoly8_eq : primPoly8 = polyOfExps [8, 4, 3, 2, 0] := by
  simp [primPoly8_def, polyOfExps, add_assoc]
/-- Splitting field `GF(256) = GF(2)[X] / (X^8 + X^4 + X^3 + X^2 + 1)`. -/
abbrev GF256 := AdjoinRoot primPoly8
/-- Distinguished primitive root `α256 = X mod primPoly8` in `GF(256)`. -/
noncomputable def α256 : GF256 := AdjoinRoot.root primPoly8
theorem α256_def : α256 = AdjoinRoot.root primPoly8 := (rfl)
instance instFactIrreduciblePrimPoly8 : Fact (Irreducible primPoly8) :=
  ⟨irreducible_polyOfExps primPoly8_eq rfl (by omega) (by decide)⟩
theorem finite_gf256 : Finite GF256 := finite_adjoinRoot_of_exps primPoly8_eq (by decide)
noncomputable instance instFintypeGF256 : Fintype GF256 :=
  let _ := finite_gf256; Fintype.ofFinite GF256
theorem card_gf256 : Fintype.card GF256 = 256 := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_adjoinRoot_of_exps primPoly8_eq (by decide)
/-- Squaring chain `[X, X^2, ..., X^128]` modulo `X^8 + X^4 + X^3 + X^2 + 1`. -/
@[expose] def sq256 : List (List ℕ) :=
  [[1], [2], [4], [4, 3, 2, 0], [6, 3, 2], [7, 4, 3, 2, 0], [6, 4, 3, 2, 1, 0], [7, 2, 0]]
theorem isPrimitiveRoot_α256 : IsPrimitiveRoot α256 255 := by
  rw [α256_def]
  exact isPrimitiveRoot_adjoinRoot_of_poly2_cert primPoly8_eq rfl (by omega) sq256 rfl (by decide)
    [3, 5, 17] (by decide) (by decide) (by decide)

end PrimitiveFields

end Papers.arxiv_2209_09051
