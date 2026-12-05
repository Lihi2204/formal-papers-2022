module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Papers.arxiv_2211_01076.CarlitzFactorials

import Mathlib.Data.Nat.Prime.Basic

/-!
# Computable Rabin Irreducibility Certificates and Polynomial Enumeration

Computable `List ℕ` polynomial arithmetic modulo `p : ℕ` and kernel-reducible Rabin
irreducibility and factor certificates bridged to `(ZMod p)[X]` under standard Lean axioms,
supporting fast `decide`-based verification and exact `Finset.filter` enumeration over
`monicIrreduciblesFinset (ZMod p) d` for `arXiv:2211.01076v1`.

## Main declarations

* `natRabinCertValid`, `natFactorCertValid`, `toNatPoly`
* `irreducible_of_natRabinCertValid`, `not_irreducible_of_natFactorCertValid`
* `forall_mem_filter_monicIrreduciblesFinset_of_certs`,
  `card_filter_monicIrreduciblesFinset_of_certs`
* `rabinCertificates_nonvacuity`

## Source correspondence

* `main.tex` (`arXiv:2211.01076v1`), Subsection 7.4 Examples (0)–(2)
  (computational prime-enumeration support for lines 437–449).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Computable `List ℕ` Polynomial Arithmetic and Certificate Verifiers -/

/-- Reduce entries of a `List ℕ` modulo `p` and strip trailing zeros. -/
def natPolyTrim (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l =>
    let r := a % p
    match natPolyTrim p l with
    | [] => if r == 0 then [] else [r]
    | t => r :: t

/-- Horner evaluation of a `List ℕ` polynomial at `x` modulo `p`. -/
def natPolyEval (p : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, x => (a + x * natPolyEval p l x) % p

/-- Coefficientwise addition of `List ℕ` polynomials modulo `p`. -/
def natPolyAdd (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ((x + y) % p) :: natPolyAdd p xs ys

/-- Coefficientwise subtraction of `List ℕ` polynomials modulo `p`. -/
def natPolySub (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys.map (fun y ↦ (p - y % p) % p)
  | xs, [] => xs
  | x :: xs, y :: ys => ((x + (p - y % p)) % p) :: natPolySub p xs ys

/-- Scalar multiplication of a `List ℕ` polynomial by `c` modulo `p`. -/
def natPolyScale (p c : ℕ) : List ℕ → List ℕ := List.map (fun x ↦ (c * x) % p)

/-- Convolution multiplication of `List ℕ` polynomials modulo `p`. -/
def natPolyMul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => natPolyAdd p (natPolyScale p x ys) (0 :: natPolyMul p xs ys)

/-- Single Horner division step reducing `a :: r` modulo monic `g` of degree `m`. -/
def natStepMod (p m : ℕ) (g : List ℕ) (a : ℕ) (r : List ℕ) : List ℕ :=
  let ar := (a % p) :: r
  if ar.length ≤ m then ar
  else (natPolySub p ar (natPolyScale p (ar.getLastD 0) g)).take m

/-- Remainder of `xs` modulo monic `g` of length `m + 1` over `ZMod p`. -/
def natPolyMod (p : ℕ) (g xs : List ℕ) : List ℕ := xs.foldr (natStepMod p (g.length - 1) g) []

/-- Modular exponentiation `base ^ e mod g` over `ZMod p`. -/
def natPolyPowMod (p : ℕ) (g base : List ℕ) : ℕ → List ℕ
  | 0 => natPolyMod p g [1]
  | e + 1 => natPolyMod p g (natPolyMul p base (natPolyPowMod p g base e))

/-- Iterated Frobenius power `x ↦ x ^ p mod g` applied `k` times. -/
def natPolyFrobPow (p : ℕ) (g : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, x => x
  | k + 1, x => natPolyFrobPow p g k (natPolyPowMod p g x p)

/-- Check Bézout identity `u * f + v * (X ^ (p ^ k) - X) ≡ 1 (mod p)` for `(k, u, v)`. -/
def natCheckBezout (p : ℕ) (f : List ℕ) (entry : ℕ × List ℕ × List ℕ) : Bool :=
  let (k, u, v) := entry
  let xk := natPolyFrobPow p f k [0, 1]
  natPolyTrim p (natPolyAdd p (natPolyMul p u f) (natPolyMul p v (natPolySub p xk [0, 1]))) == [1]

/-- Rabin irreducibility certificate verifier for canonical degree-`d` monic `List ℕ` over
`ZMod p`. -/
def natRabinCertValid (p d : ℕ) (f : List ℕ) (bez : List (ℕ × List ℕ × List ℕ)) : Bool :=
  decide (2 ≤ d) && decide (f.length = d + 1) && f.all (fun x ↦ decide (x < p)) &&
  (f.getLast? == some 1) && (natPolyTrim p (natPolyFrobPow p f d [0, 1]) == [0, 1]) &&
  ((List.range (d + 1)).filter (fun ℓ ↦ ℓ.Prime && decide (d % ℓ = 0))).all
    (fun ℓ ↦ bez.any (fun entry ↦ entry.1 == d / ℓ && natCheckBezout p f entry))

/-- Explicit monic proper-divisor certificate verifier for degree-`d` polynomials over `ZMod p`. -/
def natFactorCertValid (p d : ℕ) (f g : List ℕ) : Bool :=
  decide (1 ≤ g.length - 1) && decide (g.length - 1 < d) && (g.getLast? == some 1) &&
  (natPolyTrim p (natPolyMod p g f) == [])

/-! ### 2. Bridge to `(ZMod p)[X]` and Algebraic Correctness -/

/-- Interpret a `List ℕ` of coefficients (constant term first) in `(ZMod p)[X]`. -/
noncomputable def toNatPoly (p : ℕ) : List ℕ → (ZMod p)[X]
  | [] => 0
  | a :: l => C (a : ZMod p) + X * toNatPoly p l

@[simp] theorem toNatPoly_nil (p : ℕ) : toNatPoly p [] = 0 := rfl

@[simp] theorem toNatPoly_cons (p a : ℕ) (l : List ℕ) :
    toNatPoly p (a :: l) = C (a : ZMod p) + X * toNatPoly p l := rfl

/-- Extract the canonical `List ℕ` of length `d + 1` of reduced coefficients of `f : (ZMod p)[X]`.
-/
noncomputable def polyToNatList {p : ℕ} (d : ℕ) (f : (ZMod p)[X]) : List ℕ :=
  (List.range (d + 1)).map fun i ↦ (f.coeff i).val

private lemma toNatPoly_coeff {p : ℕ} :
    ∀ (l : List ℕ) (i : ℕ), (toNatPoly p l).coeff i = ((l.getD i 0 : ℕ) : ZMod p)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: l, i + 1 => by simp [toNatPoly_coeff l i]

private lemma polyToNatList_toNatPoly_aux {p : ℕ} [NeZero p] :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → (∀ x ∈ l, x < p) →
      (List.range n).map (fun i ↦ ((toNatPoly p l).coeff i).val) = l
  | 0, [], _, _ => rfl
  | n + 1, a :: l, hlen, hlt => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, toNatPoly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero,
      add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a (by simp)), coeff_C_succ, coeff_X_mul,
      zero_add]
    exact congrArg (a :: ·)
      (polyToNatList_toNatPoly_aux n l (by simpa using hlen) (fun x hx ↦ hlt x (by simp [hx])))

/-- Round-trip identity `polyToNatList d (toNatPoly p l) = l` for canonical `List ℕ` of length
`d + 1` with entries `< p`. -/
theorem polyToNatList_toNatPoly {p d : ℕ} [NeZero p] {l : List ℕ}
    (hlen : l.length = d + 1) (hlt : ∀ x ∈ l, x < p) : polyToNatList d (toNatPoly p l) = l :=
  polyToNatList_toNatPoly_aux (d + 1) l hlen hlt

private lemma toNatPoly_range_map_coeff {p : ℕ} [NeZero p] :
    ∀ (n : ℕ) (f : (ZMod p)[X]),
      toNatPoly p ((List.range n).map fun i ↦ (f.coeff i).val) =
        ∑ i ∈ Finset.range n, C (f.coeff i) * X ^ i
  | 0, _ => by simp
  | n + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, toNatPoly_cons,
      ZMod.natCast_zmod_val, Finset.sum_range_succ', pow_zero, mul_one, add_comm (C (f.coeff 0))]
    have hdiv : ((fun i ↦ (f.coeff i).val) ∘ Nat.succ) = fun x ↦ (f.divX.coeff x).val := by
      ext x; simp [coeff_divX]
    rw [hdiv, toNatPoly_range_map_coeff n f.divX, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coeff_divX, pow_succ']; ring

/-- Reconstruction identity `toNatPoly p (polyToNatList d f) = f` whenever `f.natDegree = d`. -/
theorem toNatPoly_polyToNatList {p : ℕ} [NeZero p] {d : ℕ} {f : (ZMod p)[X]}
    (hdeg : f.natDegree = d) : toNatPoly p (polyToNatList d f) = f := by
  rw [polyToNatList, toNatPoly_range_map_coeff, ← hdeg, ← f.as_sum_range_C_mul_X_pow]

/-- Injectivity of `toNatPoly p` on equal-length `List ℕ` with entries bounded by `p`. -/
theorem toNatPoly_inj_of_length_eq {p : ℕ} [NeZero p] (l₁ l₂ : List ℕ)
    (hlen : l₁.length = l₂.length) (hlt₁ : ∀ x ∈ l₁, x < p) (hlt₂ : ∀ x ∈ l₂, x < p)
    (hpoly : toNatPoly p l₁ = toNatPoly p l₂) : l₁ = l₂ := by
  cases l₁ with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons _ t =>
    rw [← polyToNatList_toNatPoly (p := p) (d := t.length) rfl hlt₁, hpoly,
      polyToNatList_toNatPoly (p := p) (d := t.length) hlen.symm hlt₂]

/-- Evaluation compatibility between `natPolyEval p` and `Polynomial.eval` over `ZMod p`. -/
theorem natPolyEval_eq_eval {p : ℕ} (l : List ℕ) (x : ℕ) :
    (natPolyEval p l x : ZMod p) = (toNatPoly p l).eval (x : ZMod p) := by
  induction l with
  | nil => simp [natPolyEval]
  | cons a l ih =>
    simp only [natPolyEval, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih, toNatPoly_cons,
      eval_add, eval_C, eval_mul, eval_X]

private lemma toNatPoly_natPolyTrim {p : ℕ} :
    ∀ l : List ℕ, toNatPoly p (natPolyTrim p l) = toNatPoly p l
  | [] => rfl
  | a :: l => by
    have ih := toNatPoly_natPolyTrim (p := p) l
    dsimp only [natPolyTrim]
    cases h : natPolyTrim p l with
    | nil =>
      rw [h, toNatPoly_nil] at ih
      split_ifs with hr
      · rw [toNatPoly_nil, toNatPoly_cons, ← ih, mul_zero, add_zero, ← ZMod.natCast_mod a p,
          beq_iff_eq.mp hr, Nat.cast_zero, map_zero]
      · simp [← ih, ZMod.natCast_mod]
    | cons _ _ => rw [h] at ih; simp [← ih, ZMod.natCast_mod]

private lemma toNatPoly_eq_zero_of_natPolyTrim {p : ℕ} {l : List ℕ}
    (h : natPolyTrim p l = []) : toNatPoly p l = 0 := by
  rw [← toNatPoly_natPolyTrim, h, toNatPoly_nil]
private lemma toNatPoly_eq_one_of_natPolyTrim {p : ℕ} {l : List ℕ}
    (h : natPolyTrim p l = [1]) : toNatPoly p l = 1 := by rw [← toNatPoly_natPolyTrim, h]; simp
private lemma toNatPoly_eq_X_of_natPolyTrim {p : ℕ} {l : List ℕ}
    (h : natPolyTrim p l = [0, 1]) : toNatPoly p l = X := by rw [← toNatPoly_natPolyTrim, h]; simp

private lemma toNatPoly_natPolyAdd {p : ℕ} :
    ∀ xs ys : List ℕ, toNatPoly p (natPolyAdd p xs ys) = toNatPoly p xs + toNatPoly p ys
  | [], _ => by simp [natPolyAdd]
  | _ :: _, [] => by simp [natPolyAdd]
  | _ :: xs, _ :: ys => by simp [natPolyAdd, ZMod.natCast_mod, toNatPoly_natPolyAdd xs ys]; ring

private lemma length_natPolySub {p : ℕ} :
    ∀ xs ys : List ℕ, (natPolySub p xs ys).length = max xs.length ys.length
  | [], _ => by simp [natPolySub]
  | _ :: _, [] => by simp [natPolySub]
  | _ :: xs, _ :: ys => by simp [natPolySub, length_natPolySub xs ys, Nat.succ_max_succ]

private lemma getD_natPolySub_lt {p : ℕ} (hp : 0 < p) :
    ∀ (xs ys : List ℕ) (i : ℕ), xs.length = ys.length → i < xs.length →
      (natPolySub p xs ys).getD i 0 < p
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, 0, _, _ => Nat.mod_lt _ hp
  | _ :: xs, _ :: ys, i + 1, hlen, hi =>
    getD_natPolySub_lt hp xs ys i (by simpa using hlen) (by simpa using hi)

private lemma natCast_sub_mod {p : ℕ} [NeZero p] (x y : ℕ) :
    (((x + (p - y % p)) % p : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  have hle : y % p ≤ p := (Nat.mod_lt y (NeZero.pos p)).le
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod]; ring

private lemma toNatPoly_natPolySub {p : ℕ} [NeZero p] :
    ∀ xs ys : List ℕ, toNatPoly p (natPolySub p xs ys) = toNatPoly p xs - toNatPoly p ys
  | [], [] => by simp [natPolySub]
  | [], y :: ys => by
    have h0 : (((p - y % p) % p : ℕ) : ZMod p) = -(y : ZMod p) := by
      simpa using natCast_sub_mod (p := p) 0 y
    have ih := toNatPoly_natPolySub (p := p) [] ys
    simp only [natPolySub, List.map_cons, toNatPoly_nil, zero_sub] at ih ⊢
    rw [toNatPoly_cons, h0, ih, map_neg, toNatPoly_cons]; ring
  | _ :: _, [] => by simp [natPolySub]
  | _ :: xs, _ :: ys => by
    simp only [natPolySub, toNatPoly_cons, natCast_sub_mod, map_sub, toNatPoly_natPolySub xs ys]
    ring

private lemma toNatPoly_natPolyScale {p : ℕ} (c : ℕ) :
    ∀ xs : List ℕ, toNatPoly p (natPolyScale p c xs) = C (c : ZMod p) * toNatPoly p xs
  | [] => by simp [natPolyScale]
  | _ :: xs => by
    rw [natPolyScale, List.map_cons, toNatPoly_cons, ZMod.natCast_mod, Nat.cast_mul, map_mul,
      ← natPolyScale, toNatPoly_natPolyScale c xs, toNatPoly_cons]; ring

private lemma toNatPoly_natPolyMul {p : ℕ} :
    ∀ xs ys : List ℕ, toNatPoly p (natPolyMul p xs ys) = toNatPoly p xs * toNatPoly p ys
  | [], _ => by simp [natPolyMul]
  | _ :: xs, ys => by
    simp [natPolyMul, toNatPoly_natPolyAdd, toNatPoly_natPolyScale, toNatPoly_natPolyMul xs ys]
    ring

private lemma getLastD_eq_getD {α : Type*} (d : α) :
    ∀ l : List α, 0 < l.length → l.getLastD d = l.getD (l.length - 1) d
  | [], h => by simp at h
  | [_], _ => by simp
  | _ :: b :: t, _ => by simpa using getLastD_eq_getD d (b :: t) (by simp)
private lemma getD_pred_of_getLast?_eq_some {α : Type*} (d : α) :
    ∀ (l : List α) (a : α), l.getLast? = some a → l.getD (l.length - 1) d = a
  | [], _, h => by simp at h
  | [_], _, h => by simp only [List.getLast?_singleton, Option.some.injEq] at h; simp [h]
  | _ :: y :: t, a, h => by simpa using getD_pred_of_getLast?_eq_some d (y :: t) a h
private lemma toNatPoly_take_succ_of_getD_eq_zero {p : ℕ} :
    ∀ (l : List ℕ) (m : ℕ), l.length = m + 1 → l.getD m 0 = 0 →
      toNatPoly p (l.take m) = toNatPoly p l
  | [], _, hlen, _ => by simp at hlen
  | [a], 0, _, h0 => by
    have ha : a = 0 := by simpa using h0
    rw [ha, List.take_zero, toNatPoly_nil, toNatPoly_cons, toNatPoly_nil, mul_zero, add_zero,
      Nat.cast_zero, map_zero]
  | [_], _ + 1, hlen, _ => by simp at hlen
  | _ :: _ :: _, 0, hlen, _ => by simp at hlen
  | _ :: b :: t, m + 1, hlen, h0 => by
    rw [List.take_succ_cons, toNatPoly_cons,
      toNatPoly_take_succ_of_getD_eq_zero (b :: t) m (by simpa using hlen) (by simpa using h0)]
    rfl

private lemma natStepMod_spec {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) (a : ℕ)
    {r : List ℕ} (hr_len : r.length ≤ m) :
    (natStepMod p m g a r).length ≤ m ∧ ∃ c : ZMod p,
      toNatPoly p (natStepMod p m g a r) =
        C (a : ZMod p) + X * toNatPoly p r - C c * toNatPoly p g := by
  dsimp only [natStepMod]; split_ifs with h
  · exact ⟨h, 0, by simp [ZMod.natCast_mod]⟩
  · set ar := (a % p) :: r
    have har_len : ar.length = m + 1 := by simp only [ar, List.length_cons] at h ⊢; omega
    set c := ar.getLastD 0
    set diff := natPolySub p ar (natPolyScale p c g)
    have hdiff_len : diff.length = m + 1 := by
      rw [length_natPolySub, har_len, natPolyScale, List.length_map, hg_len, max_self]
    refine ⟨by simp, (c : ZMod p), ?_⟩
    have hdiff_poly :
        toNatPoly p diff = C (a : ZMod p) + X * toNatPoly p r - C (c : ZMod p) * toNatPoly p g := by
      simp [diff, toNatPoly_natPolySub, toNatPoly_natPolyScale, ar, ZMod.natCast_mod]
    have hdiff_cast : ((diff.getD m 0 : ℕ) : ZMod p) = 0 := by
      rw [← toNatPoly_coeff, hdiff_poly, coeff_sub, coeff_add, coeff_C_of_ne_zero (by omega),
        zero_add]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hk, coeff_X_mul, toNatPoly_coeff, coeff_C_mul, toNatPoly_coeff]
      have hc_eq : c = r.getD k 0 := by
        dsimp only [c]; rw [getLastD_eq_getD 0 ar (by omega), har_len, hk, Nat.add_sub_cancel]; rfl
      have hg_m : g.getD (k + 1) 0 = 1 := by
        have h' := getD_pred_of_getLast?_eq_some 0 g 1 hg_last
        rwa [hg_len, hk, Nat.add_sub_cancel] at h'
      rw [hc_eq, hg_m, Nat.cast_one, mul_one, sub_self]
    have hdiff_lt : diff.getD m 0 < p :=
      getD_natPolySub_lt (NeZero.pos p) ar (natPolyScale p c g) m
        (by rw [har_len, natPolyScale, List.length_map, hg_len]) (by omega)
    rw [toNatPoly_take_succ_of_getD_eq_zero diff m hdiff_len
      (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp hdiff_cast) hdiff_lt),
        hdiff_poly]

private lemma natPolyMod_spec {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) :
    ∀ xs : List ℕ, (natPolyMod p g xs).length ≤ m ∧
      ∃ q : (ZMod p)[X], toNatPoly p xs = q * toNatPoly p g + toNatPoly p (natPolyMod p g xs)
  | [] => ⟨Nat.zero_le m, 0, by simp [natPolyMod]⟩
  | a :: xs => by
    obtain ⟨hr_len, q, hq⟩ := natPolyMod_spec (p := p) hm hg_len hg_last xs
    obtain ⟨hstep_len, c, hc⟩ := natStepMod_spec (p := p) hm hg_len hg_last a hr_len
    have hm_eq : g.length - 1 = m := by omega
    refine ⟨by simpa [natPolyMod, hm_eq] using hstep_len, X * q + C c, ?_⟩
    change toNatPoly p (a :: xs) = (X * q + C c) * toNatPoly p g +
      toNatPoly p (natStepMod p (g.length - 1) g a (natPolyMod p g xs))
    rw [hm_eq, hc, toNatPoly_cons, hq]; ring

private lemma natPolyPowMod_spec {p m : ℕ} [NeZero p] (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) (base : List ℕ) :
    ∀ e : ℕ, ∃ q : (ZMod p)[X],
      (toNatPoly p base) ^ e = q * toNatPoly p g + toNatPoly p (natPolyPowMod p g base e)
  | 0 => let ⟨_, q, hq⟩ := natPolyMod_spec (p := p) hm hg_len hg_last [1]
    ⟨q, by simpa [natPolyPowMod] using hq⟩
  | e + 1 => by
    obtain ⟨q₁, hq₁⟩ := natPolyPowMod_spec (p := p) hm hg_len hg_last base e
    obtain ⟨_, q₂, hq₂⟩ := natPolyMod_spec (p := p) hm hg_len hg_last
      (natPolyMul p base (natPolyPowMod p g base e))
    rw [toNatPoly_natPolyMul] at hq₂
    refine ⟨toNatPoly p base * q₁ + q₂, ?_⟩
    change (toNatPoly p base) ^ (e + 1) = (toNatPoly p base * q₁ + q₂) * toNatPoly p g +
      toNatPoly p (natPolyMod p g (natPolyMul p base (natPolyPowMod p g base e)))
    rw [pow_succ', hq₁, mul_add, hq₂]; ring

private lemma natPolyFrobPow_spec (p : ℕ) [NeZero p] {m : ℕ} (hm : 1 ≤ m) {g : List ℕ}
    (hg_len : g.length = m + 1) (hg_last : g.getLast? = some 1) :
    ∀ (k : ℕ) (x : List ℕ), ∃ q : (ZMod p)[X],
      (toNatPoly p x) ^ (p ^ k) = q * toNatPoly p g + toNatPoly p (natPolyFrobPow p g k x)
  | 0, _ => ⟨0, by simp [natPolyFrobPow]⟩
  | k + 1, x => by
    obtain ⟨q₁, hq₁⟩ := natPolyPowMod_spec (p := p) hm hg_len hg_last x p
    obtain ⟨q₂, hq₂⟩ := natPolyFrobPow_spec p hm hg_len hg_last k (natPolyPowMod p g x p)
    have hdvd1 : toNatPoly p g ∣ (toNatPoly p x) ^ p - toNatPoly p (natPolyPowMod p g x p) :=
      ⟨q₁, by linear_combination hq₁⟩
    obtain ⟨q₃, hq₃⟩ : toNatPoly p g ∣ (toNatPoly p x) ^ (p ^ (k + 1)) -
        (toNatPoly p (natPolyPowMod p g x p)) ^ (p ^ k) := by
      rw [pow_succ', pow_mul]
      exact hdvd1.trans
        (sub_dvd_pow_sub_pow ((toNatPoly p x) ^ p) (toNatPoly p (natPolyPowMod p g x p)) (p ^ k))
    refine ⟨q₃ + q₂, ?_⟩
    change (toNatPoly p x) ^ (p ^ (k + 1)) =
      (q₃ + q₂) * toNatPoly p g + toNatPoly p (natPolyFrobPow p g k (natPolyPowMod p g x p))
    linear_combination hq₃ + hq₂

/-! ### 3. Soundness of Rabin and Factor Certificates -/

private lemma monic_and_natDegree_of_getLast {p : ℕ} [Fact p.Prime] :
    ∀ l : List ℕ, l ≠ [] → l.getLast? = some 1 →
      (toNatPoly p l).Monic ∧ (toNatPoly p l).natDegree = l.length - 1
  | [], h, _ => absurd rfl h
  | [_], _, h => by simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; simp
  | a :: b :: t, _, h => by
    obtain ⟨hm, hd⟩ := monic_and_natDegree_of_getLast (p := p) (b :: t) (List.cons_ne_nil b t) h
    have hne : toNatPoly p (b :: t) ≠ 0 := hm.ne_zero
    have hdeg_lt : (C (a : ZMod p)).degree < (X * toNatPoly p (b :: t)).degree := by
      rw [mul_comm (X : (ZMod p)[X]), degree_mul_X, degree_eq_natDegree hne, hd]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos _))
    refine ⟨(monic_X.mul hm).add_of_right hdeg_lt, ?_⟩
    rw [toNatPoly_cons, add_comm, natDegree_add_eq_left_of_natDegree_lt ?_,
      mul_comm (X : (ZMod p)[X]), natDegree_mul_X hne, hd]
    · rfl
    · rw [natDegree_C, mul_comm (X : (ZMod p)[X]), natDegree_mul_X hne, hd]; exact Nat.succ_pos _

private lemma length_and_lt_of_natRabinCertValid {p d : ℕ} {f : List ℕ}
    {bez : List (ℕ × List ℕ × List ℕ)} (hcert : natRabinCertValid p d f bez = true) :
    f.length = d + 1 ∧ ∀ x ∈ f, x < p := by
  simp only [natRabinCertValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  exact ⟨hcert.1.1.1.1.2, hcert.1.1.1.2⟩

/-- Soundness of `natRabinCertValid`: a valid Rabin certificate for `(p, d, f)` certifies that
`toNatPoly p f` is monic, of natural degree `d`, and irreducible over `ZMod p`. -/
theorem irreducible_of_natRabinCertValid {p d : ℕ} [Fact p.Prime] {f : List ℕ}
    {bez : List (ℕ × List ℕ × List ℕ)} (hcert : natRabinCertValid p d f bez = true) :
    (toNatPoly p f).Monic ∧ (toNatPoly p f).natDegree = d ∧ Irreducible (toNatPoly p f) := by
  simp only [natRabinCertValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_filter, List.mem_range, List.any_eq_true, Prod.exists] at hcert
  obtain ⟨⟨⟨⟨⟨hd, hf_len⟩, _⟩, hf_last⟩, hfrob_d⟩, hbez⟩ := hcert
  obtain ⟨hf_mon, hf_deg⟩ :=
    monic_and_natDegree_of_getLast (p := p) f (by intro h; simp [h] at hf_len) hf_last
  rw [hf_len, Nat.add_sub_cancel] at hf_deg
  refine ⟨hf_mon, hf_deg, ⟨fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega,
    fun a b hab ↦ ?_⟩⟩
  by_contra hnot; rw [not_or] at hnot; obtain ⟨ha_nu, hb_nu⟩ := hnot
  have ha0 : a ≠ 0 := fun h0 ↦ hf_mon.ne_zero (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hf_mon.ne_zero (by rw [hab, h0, mul_zero])
  have ha_pos : 0 < a.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    ha_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, h0]; rfl))
  have hb_pos : 0 < b.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hb_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, h0]; rfl))
  have hdeg_sum : a.natDegree + b.natDegree = d := by rw [← natDegree_mul ha0 hb0, ← hab, hf_deg]
  obtain ⟨g, hg_irr, hg_a⟩ := exists_irreducible_of_natDegree_pos ha_pos
  have hg_f : g ∣ toNatPoly p f := hab ▸ dvd_mul_of_dvd_left hg_a b
  have hX : toNatPoly p [0, 1] = X := by simp
  have hdvd_d : toNatPoly p f ∣ bracketPoly (ZMod p) d := by
    obtain ⟨q₀, hq₀⟩ := natPolyFrobPow_spec p (by omega : 1 ≤ d) hf_len hf_last d [0, 1]
    rw [toNatPoly_eq_X_of_natPolyTrim hfrob_d, hX] at hq₀
    exact ⟨q₀, by rw [bracketPoly_def, Nat.card_zmod]; linear_combination hq₀⟩
  have hg_dvd_d : g.natDegree ∣ d :=
    (dvd_bracketPoly_iff_natDegree_dvd hg_irr d).mp (hg_f.trans hdvd_d)
  have hg_lt : g.natDegree < d := lt_of_le_of_lt (natDegree_le_of_dvd hg_a ha0) (by omega)
  set q := d / g.natDegree
  have hq_mul : g.natDegree * q = d := Nat.mul_div_cancel' hg_dvd_d
  have hq_ne1 : q ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hq_mul; omega
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_d) hg_irr.natDegree_pos
  set ℓ := q.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd_q : ℓ ∣ q := Nat.minFac_dvd q
  have hℓ_dvd_d : ℓ ∣ d := hℓ_dvd_q.trans (Nat.div_dvd_of_dvd hg_dvd_d)
  obtain ⟨k, u, v, _, hk_eq, hchk⟩ := hbez ℓ ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hℓ_dvd_d),
    hℓ_prime, Nat.dvd_iff_mod_eq_zero.mp hℓ_dvd_d⟩
  have hg_dvd_k : g.natDegree ∣ k := by
    obtain ⟨m, hm⟩ := hℓ_dvd_q
    have hd_eq : ℓ * (g.natDegree * m) = d := by rw [← hq_mul, hm]; ring
    rw [hk_eq, ← hd_eq, Nat.mul_div_cancel_left _ hℓ_prime.pos]; exact dvd_mul_right g.natDegree m
  have hg_brk : g ∣ bracketPoly (ZMod p) k :=
    (dvd_bracketPoly_iff_natDegree_dvd hg_irr k).mpr hg_dvd_k
  obtain ⟨q₁, hq₁⟩ := natPolyFrobPow_spec p (by omega : 1 ≤ d) hf_len hf_last k [0, 1]
  have hbez_eq : toNatPoly p u * toNatPoly p f +
      toNatPoly p v * (toNatPoly p (natPolyFrobPow p f k [0, 1]) - X) = 1 := by
    simp only [natCheckBezout, beq_iff_eq] at hchk
    have h1 := toNatPoly_eq_one_of_natPolyTrim hchk
    rwa [toNatPoly_natPolyAdd, toNatPoly_natPolyMul, toNatPoly_natPolyMul,
      toNatPoly_natPolySub, hX] at h1
  rw [hX] at hq₁
  have hcop : IsCoprime (toNatPoly p f) (bracketPoly (ZMod p) k) :=
    ⟨toNatPoly p u + toNatPoly p v * (-q₁), toNatPoly p v,
      by rw [bracketPoly_def, Nat.card_zmod]; linear_combination hbez_eq + toNatPoly p v * hq₁⟩
  exact hg_irr.not_isUnit (hcop.isUnit_of_dvd' hg_f hg_brk)

/-- Soundness of `natFactorCertValid`: a valid proper monic divisor `g` certifies reducibility of
`toNatPoly p f`. -/
theorem not_irreducible_of_natFactorCertValid {p d : ℕ} [Fact p.Prime] {f g : List ℕ}
    (hdeg : (toNatPoly p f).natDegree = d) (hcert : natFactorCertValid p d f g = true) :
    ¬ Irreducible (toNatPoly p f) := by
  simp only [natFactorCertValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
  obtain ⟨⟨⟨hg_len, hg_lt⟩, hg_last⟩, hmod⟩ := hcert
  obtain ⟨hg_mon, hg_deg⟩ :=
    monic_and_natDegree_of_getLast (p := p) g (by intro h; simp [h] at hg_len) hg_last
  obtain ⟨_, q, hq⟩ :=
    natPolyMod_spec (p := p) hg_len (by omega : g.length = (g.length - 1) + 1) hg_last f
  rw [toNatPoly_eq_zero_of_natPolyTrim hmod, add_zero] at hq
  intro hirr
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hq; simp [hq] at hdeg; omega
  have hsum : d = q.natDegree + (g.length - 1) := by
    rw [← hdeg, hq, natDegree_mul hq0 hg_mon.ne_zero, hg_deg]
  rcases hirr.isUnit_or_isUnit hq with hu | hu <;>
    · have h0 := natDegree_eq_zero_of_isUnit hu; omega

/-! ### 4. Exact `Finset.filter` Enumeration and Non-Vacuity -/

private lemma eval_ne_zero_of_irreducible {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hirr : Irreducible f) (hdeg : 1 < f.natDegree) (x : ZMod p) : f.eval x ≠ 0 := fun hx ↦ by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  · rw [hq, natDegree_mul (X_sub_C_ne_zero x) hu.ne_zero, natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit hu, add_zero] at hdeg
    exact lt_irrefl 1 hdeg

/-- Every monic irreducible degree-`d` polynomial satisfying `P` (with `1 < d`) appears in any
covering list `irrCerts` once roots and `redCerts` factors are ruled out. -/
theorem forall_mem_filter_monicIrreduciblesFinset_of_certs
    (p d : ℕ) [Fact p.Prime] (hd : 1 < d) (P : (ZMod p)[X] → Prop) [DecidablePred P]
    (irrCerts : List (List ℕ × List (ℕ × List ℕ × List ℕ))) (redCerts : List (List ℕ × List ℕ))
    (hred_ok : redCerts.all (fun e ↦ natFactorCertValid p d e.1 e.2) = true)
    (hcover : ∀ ℘ : (ZMod p)[X], ℘.Monic → ℘.natDegree = d → P ℘ →
      (∃ x : Fin p, natPolyEval p (polyToNatList d ℘) x.val = 0) ∨
      redCerts.any (fun e ↦ e.1 == polyToNatList d ℘) = true ∨
      irrCerts.any (fun e ↦ e.1 == polyToNatList d ℘) = true) :
    ∀ ℘ ∈ (monicIrreduciblesFinset (ZMod p) d).filter P, ∃ e ∈ irrCerts, ℘ = toNatPoly p e.1 := by
  intro ℘ h℘
  rw [Finset.mem_filter, mem_monicIrreduciblesFinset] at h℘
  obtain ⟨⟨hmon, hirr, hdeg⟩, hP⟩ := h℘
  rcases hcover ℘ hmon hdeg hP with ⟨x, hx⟩ | hred | hirr_any
  · have heval : (toNatPoly p (polyToNatList d ℘)).eval (x.val : ZMod p) = 0 := by
      rw [← natPolyEval_eq_eval, hx, Nat.cast_zero]
    rw [toNatPoly_polyToNatList hdeg] at heval
    exact absurd heval (eval_ne_zero_of_irreducible hirr (hdeg ▸ hd) (x.val : ZMod p))
  · simp only [List.any_eq_true, beq_iff_eq] at hred
    obtain ⟨e, he_mem, he_eq⟩ := hred
    have hpoly : toNatPoly p e.1 = ℘ := by rw [he_eq, toNatPoly_polyToNatList hdeg]
    exact absurd (hpoly ▸ hirr) (not_irreducible_of_natFactorCertValid (hpoly ▸ hdeg)
      ((List.all_eq_true.mp hred_ok) e he_mem))
  · simp only [List.any_eq_true, beq_iff_eq] at hirr_any
    obtain ⟨e, he_mem, he_eq⟩ := hirr_any
    exact ⟨e, he_mem, by rw [he_eq, toNatPoly_polyToNatList hdeg]⟩

/-- Exact cardinality and membership bridge identifying the filtered finset
`(monicIrreduciblesFinset (ZMod p) d).filter P` with the duplicate-free certificate list
`irrCerts`. -/
theorem card_filter_monicIrreduciblesFinset_of_certs
    (p d : ℕ) [Fact p.Prime] (hd : 1 < d) (P : (ZMod p)[X] → Prop) [DecidablePred P]
    (PList : List ℕ → Bool) (irrCerts : List (List ℕ × List (ℕ × List ℕ × List ℕ)))
    (redCerts : List (List ℕ × List ℕ))
    (hP_iff : ∀ ℘ : (ZMod p)[X], ℘.Monic → Irreducible ℘ → ℘.natDegree = d →
      (P ℘ ↔ PList (polyToNatList d ℘) = true))
    (hirr_ok : irrCerts.all (fun e ↦ natRabinCertValid p d e.1 e.2 && PList e.1) = true)
    (hnodup : (irrCerts.map Prod.fst).Nodup)
    (hred_ok : redCerts.all (fun e ↦ natFactorCertValid p d e.1 e.2) = true)
    (hcover : ∀ ℘ : (ZMod p)[X], ℘.Monic → ℘.natDegree = d → P ℘ →
      (∃ x : Fin p, natPolyEval p (polyToNatList d ℘) x.val = 0) ∨
      redCerts.any (fun e ↦ e.1 == polyToNatList d ℘) = true ∨
      irrCerts.any (fun e ↦ e.1 == polyToNatList d ℘) = true) :
    ((monicIrreduciblesFinset (ZMod p) d).filter P).card = irrCerts.length ∧
      ∀ ℘ ∈ (monicIrreduciblesFinset (ZMod p) d).filter P, ∃ e ∈ irrCerts, ℘ = toNatPoly p e.1 := by
  have hmem_all := forall_mem_filter_monicIrreduciblesFinset_of_certs
    p d hd P irrCerts redCerts hred_ok hcover
  have hfin : (monicIrreduciblesFinset (ZMod p) d).filter P =
      (irrCerts.map (fun e ↦ toNatPoly p e.1)).toFinset := by
    ext ℘; constructor
    · intro h℘; obtain ⟨e, he_mem, rfl⟩ := hmem_all ℘ h℘
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he_mem, rfl⟩)
    · intro h℘; obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h℘)
      obtain ⟨hcert, hPList⟩ := (Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hirr_ok) e he_mem)
      obtain ⟨hmon, hdeg, hirr⟩ := irreducible_of_natRabinCertValid hcert
      obtain ⟨hlen, hlt⟩ := length_and_lt_of_natRabinCertValid hcert
      have hP : P (toNatPoly p e.1) := (hP_iff (toNatPoly p e.1) hmon hirr hdeg).mpr
        (by rw [polyToNatList_toNatPoly hlen hlt]; exact hPList)
      exact Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hmon, hirr, hdeg⟩, hP⟩
  have hnodup_poly : (irrCerts.map (fun e ↦ toNatPoly p e.1)).Nodup := by
    rw [show irrCerts.map (fun e ↦ toNatPoly p e.1) = (irrCerts.map Prod.fst).map (toNatPoly p) by
      simp [Function.comp_def]]
    refine hnodup.map_on fun l₁ hl₁ l₂ hl₂ hpoly ↦ ?_
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hl₁
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hl₂
    obtain ⟨hlen₁, hlt₁⟩ := length_and_lt_of_natRabinCertValid
      ((Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hirr_ok) e₁ he₁)).1
    obtain ⟨hlen₂, hlt₂⟩ := length_and_lt_of_natRabinCertValid
      ((Bool.and_eq_true _ _).mp ((List.all_eq_true.mp hirr_ok) e₂ he₂)).1
    exact toNatPoly_inj_of_length_eq e₁.1 e₂.1 (hlen₁.trans hlen₂.symm) hlt₁ hlt₂ hpoly
  refine ⟨?_, hmem_all⟩
  rw [hfin, List.toFinset_card_of_nodup hnodup_poly, List.length_map]

/-- Non-vacuity benchmark verifying `X ^ 2 + 1` as a degree-`2` monic irreducible over `ZMod 3`
and `X ^ 2` as reducible via computable Rabin and factor certificates. -/
theorem rabinCertificates_nonvacuity :
    natRabinCertValid 3 2 [1, 0, 1] [(1, [1], [0, 2])] = true ∧
      Irreducible (toNatPoly 3 [1, 0, 1]) ∧
      natFactorCertValid 3 2 [0, 0, 1] [0, 1] = true ∧
      ¬ Irreducible (toNatPoly 3 [0, 0, 1]) := by
  have hcert : natRabinCertValid 3 2 [1, 0, 1] [(1, [1], [0, 2])] = true := by decide
  have hfcert : natFactorCertValid 3 2 [0, 0, 1] [0, 1] = true := by decide
  have hdeg : (toNatPoly 3 [0, 0, 1]).natDegree = 2 :=
    (monic_and_natDegree_of_getLast (p := 3) [0, 0, 1] (by decide) rfl).2
  exact ⟨hcert, (irreducible_of_natRabinCertValid hcert).2.2, hfcert,
    not_irreducible_of_natFactorCertValid hdeg hfcert⟩

end Papers.arxiv_2211_01076

end
