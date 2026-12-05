module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.KroneckerBounds
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Weighted 5-Tuple Dissection Evaluator and Kronecker Certificate Checker

This module constructs a homogeneous 5-tuple evaluator (`WTup5`) for 5-dissections modulo
$T^5 - X (1 + 2 u T + 4 v T^2 + \dots)$ together with univariate and bivariate expression trees
(`UniExpr`, `BivExpr`) and a kernel-decidable Kronecker certificate checker (`kroneckerCheck`).
By `BivExpr.eval_eq_of_kroneckerCheck`, checking `kroneckerCheck e1 e2 = true` via bounded-depth
GMP integer arithmetic suffices to establish `e1.eval u v = e2.eval u v` over every commutative
ring `R`.

## Main declarations

* `WTup5`: homogeneous 5-tuple representation of polynomials modulo the 5-dissection relation.
* `UniExpr`, `BivExpr`: expression trees for univariate and bivariate integer polynomials built
  from `Poly1`, `Poly2`, `evalHomRing`, and `dissectPoly2`.
* `kroneckerCheck`, `BivExpr.eval_eq_of_kroneckerCheck`: verified Kronecker-point equality test
  lifting integer evaluation at $(B^D, B)$ to every commutative ring `R`.

## Source correspondence

Supports Section 2 (`\eqref{Mod-eq-CH}`, `\eqref{ini-val-alpha-1}`–`\eqref{ini-val-beta-5}`, and
`\eqref{BB-gf-1}`–`\eqref{BB-gf-2}`) of Dazhao Tang, *A conjecture of Baruah and Begum on the
smallest parts function of restricted overpartitions*, `arXiv:2201.01642v1`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

section KroneckerIdentityPrinciple

/-! ### Weighted 5-Tuple Evaluator (`WTup5`) for `dissectPoly2` -/

/-- Weighted 5-tuple over `ℤ` representing a polynomial $F(T) \in \mathbb{Z}[T]$ of degree
$\le 5 w + 4$ via $\sum_{q=0}^w F_{5q+r} n_X^q d_X^{w-q}$ ($0 \le r < 5$). -/
structure WTup5 where
  /-- Weight parameter bounding degree by `5 * w + 4`. -/
  w : ℕ
  /-- Residue-`0` weighted projection entry. -/
  a0 : ℤ
  /-- Residue-`1` weighted projection entry. -/
  a1 : ℤ
  /-- Residue-`2` weighted projection entry. -/
  a2 : ℤ
  /-- Residue-`3` weighted projection entry. -/
  a3 : ℤ
  /-- Residue-`4` weighted projection entry. -/
  a4 : ℤ

/-- Read entry `r ∈ {0, 1, 2, 3, 4}` of `t : WTup5`. -/
def WTup5.get (t : WTup5) : ℕ → ℤ
  | 0 => t.a0
  | 1 => t.a1
  | 2 => t.a2
  | 3 => t.a3
  | 4 => t.a4
  | _ => 0

/-- Weight-$W$ projection entry $\sum_{q=0}^W F_{5q+r} n_X^q d_X^{W-q}$. -/
def tup5ProjEntry (dX nX : ℤ) (F : Polynomial ℤ) (W r : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (W + 1), F.coeff (5 * q + r) * nX ^ q * dX ^ (W - q)

/-- Representation invariant linking `t : WTup5` to `F : Polynomial ℤ`. -/
def WTup5.Rel (dX nX : ℤ) (t : WTup5) (F : Polynomial ℤ) : Prop :=
  (∀ d : ℕ, 5 * t.w + 4 < d → F.coeff d = 0) ∧
  ∀ r : ℕ, r < 5 → t.get r = tup5ProjEntry dX nX F t.w r

/-- Constant polynomial `c` as a weight-`0` `WTup5`. -/
def WTup5.const (c : ℤ) : WTup5 :=
  ⟨0, c, 0, 0, 0, 0⟩

/-- Indeterminate `T` as a weight-`0` `WTup5`. -/
def WTup5.varT : WTup5 :=
  ⟨0, 0, 1, 0, 0, 0⟩

/-- Lift `t : WTup5` to weight `w'` (`t.w ≤ w'`) by scaling by `dX ^ (w' - t.w)`. -/
def WTup5.liftTo (dX : ℤ) (t : WTup5) (w' : ℕ) : WTup5 :=
  let s := intPow dX (w' - t.w)
  ⟨w', s * t.a0, s * t.a1, s * t.a2, s * t.a3, s * t.a4⟩

/-- Addition of weighted 5-tuples. -/
def WTup5.add (dX : ℤ) (t1 t2 : WTup5) : WTup5 :=
  let w := max t1.w t2.w
  let u1 := t1.liftTo dX w
  let u2 := t2.liftTo dX w
  ⟨w, u1.a0 + u2.a0, u1.a1 + u2.a1, u1.a2 + u2.a2, u1.a3 + u2.a3, u1.a4 + u2.a4⟩

/-- Homogeneous multiplication of weighted 5-tuples (`w = t1.w + t2.w + 1`). -/
def WTup5.mul (dX nX : ℤ) (t1 t2 : WTup5) : WTup5 :=
  ⟨t1.w + t2.w + 1,
   dX * (t1.a0 * t2.a0) +
     nX * (t1.a1 * t2.a4 + t1.a2 * t2.a3 + t1.a3 * t2.a2 + t1.a4 * t2.a1),
   dX * (t1.a0 * t2.a1 + t1.a1 * t2.a0) +
     nX * (t1.a2 * t2.a4 + t1.a3 * t2.a3 + t1.a4 * t2.a2),
   dX * (t1.a0 * t2.a2 + t1.a1 * t2.a1 + t1.a2 * t2.a0) +
     nX * (t1.a3 * t2.a4 + t1.a4 * t2.a3),
   dX * (t1.a0 * t2.a3 + t1.a1 * t2.a2 + t1.a2 * t2.a1 + t1.a3 * t2.a0) +
     nX * (t1.a4 * t2.a4),
   dX * (t1.a0 * t2.a4 + t1.a1 * t2.a3 + t1.a2 * t2.a2 + t1.a3 * t2.a1 + t1.a4 * t2.a0)⟩

/-- Unary power fallback on `WTup5`. -/
def WTup5.powUnary (dX nX : ℤ) (t : WTup5) : ℕ → WTup5
  | 0 => .const 1
  | n + 1 => mul dX nX t (powUnary dX nX t n)

/-- Binary squaring on `WTup5` with structural fuel `fuel`. -/
def WTup5.powAux (fuel : ℕ) (dX nX : ℤ) (t : WTup5) (n : ℕ) : WTup5 :=
  match fuel with
  | 0 => powUnary dX nX t n
  | fuel + 1 =>
    if n == 0 then .const 1
    else if n == 1 then t
    else
      let h := powAux fuel dX nX t (n / 2)
      let sq := mul dX nX h h
      if n % 2 == 0 then sq else mul dX nX t sq
termination_by structural fuel

/-- Power on `WTup5`. -/
def WTup5.pow (dX nX : ℤ) (t : WTup5) (n : ℕ) : WTup5 :=
  powAux 8 dX nX t n

/-- Horner evaluation of a short `Poly1` at `z : WTup5`. -/
def WTup5.evalPoly1 (dX nX : ℤ) (P : Poly1) (z : WTup5) : WTup5 :=
  match P with
  | [] => .const 0
  | a :: as => add dX (.const a) (mul dX nX z (evalPoly1 dX nX as z))

private lemma wtup5_rel_const (dX nX c : ℤ) :
    WTup5.Rel dX nX (.const c) (Polynomial.C c) := by
  refine ⟨fun d hd ↦ Polynomial.coeff_C_of_ne_zero (by omega), fun r hr ↦ ?_⟩
  dsimp only [tup5ProjEntry, WTup5.const]
  rw [Finset.range_one, Finset.sum_singleton, Polynomial.coeff_C]
  interval_cases r <;> simp [WTup5.get]

private lemma wtup5_rel_varT (dX nX : ℤ) :
    WTup5.Rel dX nX .varT Polynomial.X := by
  refine ⟨fun d hd ↦ by rw [Polynomial.coeff_X, ite_eq_right (by omega)], fun r hr ↦ ?_⟩
  dsimp only [tup5ProjEntry, WTup5.varT]
  rw [Finset.range_one, Finset.sum_singleton, Polynomial.coeff_X]
  interval_cases r <;> simp [WTup5.get]

private lemma tup5ProjEntry_lift {dX nX : ℤ} {F : Polynomial ℤ} {w w' : ℕ}
    (hw : w ≤ w') (hdeg : ∀ d : ℕ, 5 * w + 4 < d → F.coeff d = 0) (r : ℕ) :
    tup5ProjEntry dX nX F w' r = dX ^ (w' - w) * tup5ProjEntry dX nX F w r := by
  dsimp only [tup5ProjEntry]
  rw [Finset.mul_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega : w + 1 ≤ w' + 1)) ?_).symm.trans ?_
  · intro q hq1 hq2
    rw [Finset.mem_range] at hq1 hq2
    rw [hdeg (5 * q + r) (by omega), zero_mul, zero_mul]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have hpow : dX ^ (w' - w) * dX ^ (w - q) = dX ^ (w' - q) := by
      rw [← pow_add]; congr 1; omega
    calc F.coeff (5 * q + r) * nX ^ q * dX ^ (w' - q)
        = F.coeff (5 * q + r) * nX ^ q * (dX ^ (w' - w) * dX ^ (w - q)) := by rw [hpow]
      _ = dX ^ (w' - w) * (F.coeff (5 * q + r) * nX ^ q * dX ^ (w - q)) := by ring

private lemma wtup5_rel_liftTo {dX nX : ℤ} {t : WTup5} {F : Polynomial ℤ}
    (ht : WTup5.Rel dX nX t F) {w' : ℕ} (hw : t.w ≤ w') :
    WTup5.Rel dX nX (t.liftTo dX w') F := by
  refine ⟨fun d hd ↦ ht.1 d (by dsimp [WTup5.liftTo] at hd; omega), fun r hr ↦ ?_⟩
  dsimp only [WTup5.liftTo]
  rw [tup5ProjEntry_lift hw ht.1 r, ← ht.2 r hr, intPow_eq_pow]
  interval_cases r <;> rfl

private lemma wtup5_rel_add {dX nX : ℤ} {t1 t2 : WTup5} {F1 F2 : Polynomial ℤ}
    (h1 : WTup5.Rel dX nX t1 F1) (h2 : WTup5.Rel dX nX t2 F2) :
    WTup5.Rel dX nX (WTup5.add dX t1 t2) (F1 + F2) := by
  have hu1 := wtup5_rel_liftTo h1 (Nat.le_max_left t1.w t2.w)
  have hu2 := wtup5_rel_liftTo h2 (Nat.le_max_right t1.w t2.w)
  refine ⟨fun d hd ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only [WTup5.add] at hd
    rw [Polynomial.coeff_add, h1.1 d (by omega), h2.1 d (by omega), add_zero]
  · have hget : (WTup5.add dX t1 t2).get r =
        (t1.liftTo dX (max t1.w t2.w)).get r + (t2.liftTo dX (max t1.w t2.w)).get r := by
      interval_cases r <;> rfl
    rw [hget, hu1.2 r hr, hu2.2 r hr]
    dsimp only [tup5ProjEntry, WTup5.add, WTup5.liftTo]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Polynomial.coeff_add]; ring

private lemma sum_div_mod_five {M : Type*} [AddCommMonoid M] (W : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.range (5 * W + 5), g i =
      ∑ r ∈ Finset.range 5, ∑ q ∈ Finset.range (W + 1), g (5 * q + r) := by
  induction W with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
  | succ W ih =>
    have hsplit : 5 * (W + 1) + 5 = (5 * W + 5) + 5 := by omega
    rw [hsplit, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ _ (W + 1)]
    rw [Finset.sum_add_distrib]
    congr 1

private lemma poly_mul_proj_sum (dX nX : ℤ) (F1 F2 : Polynomial ℤ) (w1 w2 r : ℕ)
    (hr : r < 5)
    (hdeg1 : ∀ d : ℕ, 5 * w1 + 4 < d → F1.coeff d = 0)
    (hdeg2 : ∀ d : ℕ, 5 * w2 + 4 < d → F2.coeff d = 0) :
    tup5ProjEntry dX nX (F1 * F2) (w1 + w2 + 1) r =
      ∑ r1 ∈ Finset.range 5, ∑ r2 ∈ Finset.range 5,
        if r1 + r2 = r then
          dX * (tup5ProjEntry dX nX F1 w1 r1 * tup5ProjEntry dX nX F2 w2 r2)
        else if r1 + r2 = r + 5 then
          nX * (tup5ProjEntry dX nX F1 w1 r1 * tup5ProjEntry dX nX F2 w2 r2)
        else 0 := by
  have hcoeff : ∀ q ∈ Finset.range (w1 + w2 + 2),
      (F1 * F2).coeff (5 * q + r) =
        ∑ i ∈ Finset.range (5 * w1 + 5), ∑ j ∈ Finset.range (5 * w2 + 5),
          if i + j = 5 * q + r then F1.coeff i * F2.coeff j else 0 := by
    intro q _
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (f := fun i j ↦ F1.coeff i * F2.coeff j) (5 * q + r)]
    trans ∑ i ∈ Finset.range (5 * w1 + 5),
        (if i ≤ 5 * q + r then F1.coeff i * F2.coeff (5 * q + r - i) else 0)
    · have hlhs : ∑ i ∈ Finset.range (5 * q + r + 1), F1.coeff i * F2.coeff (5 * q + r - i) =
          ∑ i ∈ Finset.range (5 * q + r + 1),
            (if i ≤ 5 * q + r then F1.coeff i * F2.coeff (5 * q + r - i) else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [ite_eq_left (by omega)]
      rw [hlhs]
      by_cases hle : 5 * q + r + 1 ≤ 5 * w1 + 5
      · refine Finset.sum_subset (Finset.range_mono hle) fun i _ hi2 ↦ ?_
        rw [Finset.mem_range] at hi2
        rw [ite_eq_right (by omega)]
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
        rw [Finset.mem_range] at hi1 hi2
        rw [ite_eq_left (by omega), hdeg1 i (by omega), zero_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hle
      · by_cases hj_lt : 5 * q + r - i < 5 * w2 + 5
        · rw [Finset.sum_eq_single (5 * q + r - i)]
          · rw [ite_eq_left (by omega)]
          · intro j _ hne; rw [ite_eq_right (by omega)]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hj_lt))
        · rw [hdeg2 (5 * q + r - i) (by omega), mul_zero]
          symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [ite_eq_right (by omega)]
      · symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [ite_eq_right (by omega)]
  dsimp only [tup5ProjEntry]
  calc ∑ q ∈ Finset.range (w1 + w2 + 1 + 1),
        (F1 * F2).coeff (5 * q + r) * nX ^ q * dX ^ (w1 + w2 + 1 - q)
      = ∑ q ∈ Finset.range (w1 + w2 + 2),
          (∑ i ∈ Finset.range (5 * w1 + 5), ∑ j ∈ Finset.range (5 * w2 + 5),
            if i + j = 5 * q + r then F1.coeff i * F2.coeff j else 0) *
          nX ^ q * dX ^ (w1 + w2 + 1 - q) :=
        Finset.sum_congr rfl fun q hq ↦ by rw [hcoeff q hq]
    _ = ∑ q ∈ Finset.range (w1 + w2 + 2),
          ∑ r1 ∈ Finset.range 5, ∑ q1 ∈ Finset.range (w1 + 1),
            ∑ r2 ∈ Finset.range 5, ∑ q2 ∈ Finset.range (w2 + 1),
              (if (5 * q1 + r1) + (5 * q2 + r2) = 5 * q + r then
                F1.coeff (5 * q1 + r1) * F2.coeff (5 * q2 + r2) else 0) *
              nX ^ q * dX ^ (w1 + w2 + 1 - q) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [sum_div_mod_five w1]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r1 _ ↦ ?_
        refine Finset.sum_congr rfl fun q1 _ ↦ ?_
        rw [sum_div_mod_five w2]
    _ = ∑ r1 ∈ Finset.range 5, ∑ r2 ∈ Finset.range 5,
          ∑ q1 ∈ Finset.range (w1 + 1), ∑ q2 ∈ Finset.range (w2 + 1),
            ∑ q ∈ Finset.range (w1 + w2 + 2),
              (if (5 * q1 + r1) + (5 * q2 + r2) = 5 * q + r then
                F1.coeff (5 * q1 + r1) * F2.coeff (5 * q2 + r2) else 0) *
              nX ^ q * dX ^ (w1 + w2 + 1 - q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r1 _ ↦ ?_
        have h1 : ∀ q ∈ Finset.range (w1 + w2 + 2),
            ∑ q1 ∈ Finset.range (w1 + 1), ∑ r2 ∈ Finset.range 5,
              ∑ q2 ∈ Finset.range (w2 + 1),
                (if (5 * q1 + r1) + (5 * q2 + r2) = 5 * q + r then
                  F1.coeff (5 * q1 + r1) * F2.coeff (5 * q2 + r2) else 0) *
                nX ^ q * dX ^ (w1 + w2 + 1 - q) =
            ∑ r2 ∈ Finset.range 5, ∑ q1 ∈ Finset.range (w1 + 1),
              ∑ q2 ∈ Finset.range (w2 + 1),
                (if (5 * q1 + r1) + (5 * q2 + r2) = 5 * q + r then
                  F1.coeff (5 * q1 + r1) * F2.coeff (5 * q2 + r2) else 0) *
                nX ^ q * dX ^ (w1 + w2 + 1 - q) := fun _ _ ↦ Finset.sum_comm
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r2 _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q1 _ ↦ Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun r1 hr1 ↦ ?_
        refine Finset.sum_congr rfl fun r2 hr2 ↦ ?_
        rw [Finset.mem_range] at hr1 hr2
        split_ifs with hsum1 hsum2
        · rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q1 hq1 ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q2 hq2 ↦ ?_
          rw [Finset.mem_range] at hq1 hq2
          rw [Finset.sum_eq_single (q1 + q2)]
          · rw [ite_eq_left (by omega)]
            have hd : w1 + w2 + 1 - (q1 + q2) = 1 + (w1 - q1) + (w2 - q2) := by omega
            rw [pow_add nX q1 q2, hd, pow_add dX, pow_add dX, pow_one]
            ring
          · intro q _ hne; rw [ite_eq_right (by omega), zero_mul, zero_mul]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q1 hq1 ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q2 hq2 ↦ ?_
          rw [Finset.mem_range] at hq1 hq2
          rw [Finset.sum_eq_single (q1 + q2 + 1)]
          · rw [ite_eq_left (by omega)]
            have hd : w1 + w2 + 1 - (q1 + q2 + 1) = (w1 - q1) + (w2 - q2) := by omega
            rw [pow_add nX (q1 + q2) 1, pow_add nX q1 q2, pow_one, hd, pow_add dX]
            ring
          · intro q _ hne; rw [ite_eq_right (by omega), zero_mul, zero_mul]
          · intro hmem
            exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
        · refine Finset.sum_eq_zero fun q1 _ ↦ Finset.sum_eq_zero fun q2 _ ↦
            Finset.sum_eq_zero fun q _ ↦ ?_
          rw [ite_eq_right (by omega), zero_mul, zero_mul]

private lemma wtup5_rel_mul {dX nX : ℤ} {t1 t2 : WTup5} {F1 F2 : Polynomial ℤ}
    (h1 : WTup5.Rel dX nX t1 F1) (h2 : WTup5.Rel dX nX t2 F2) :
    WTup5.Rel dX nX (WTup5.mul dX nX t1 t2) (F1 * F2) := by
  refine ⟨fun d hd ↦ ?_, fun r hr ↦ ?_⟩
  · dsimp only [WTup5.mul] at hd
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases (by omega : 5 * t1.w + 4 < x.1 ∨ 5 * t2.w + 4 < x.2) with hx1 | hx2
    · rw [h1.1 x.1 hx1, zero_mul]
    · rw [h2.1 x.2 hx2, mul_zero]
  · change (WTup5.mul dX nX t1 t2).get r = tup5ProjEntry dX nX (F1 * F2) (t1.w + t2.w + 1) r
    rw [poly_mul_proj_sum dX nX F1 F2 t1.w t2.w r hr h1.1 h2.1]
    have h1_0 := h1.2 0 (by decide)
    have h1_1 := h1.2 1 (by decide)
    have h1_2 := h1.2 2 (by decide)
    have h1_3 := h1.2 3 (by decide)
    have h1_4 := h1.2 4 (by decide)
    have h2_0 := h2.2 0 (by decide)
    have h2_1 := h2.2 1 (by decide)
    have h2_2 := h2.2 2 (by decide)
    have h2_3 := h2.2 3 (by decide)
    have h2_4 := h2.2 4 (by decide)
    simp only [WTup5.get] at h1_0 h1_1 h1_2 h1_3 h1_4 h2_0 h2_1 h2_2 h2_3 h2_4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [← h1_0, ← h1_1, ← h1_2, ← h1_3, ← h1_4, ← h2_0, ← h2_1, ← h2_2, ← h2_3, ← h2_4]
    interval_cases r <;>
      · dsimp only [WTup5.mul, WTup5.get]
        simp only [↓reduceIte, Nat.reduceAdd, Nat.reduceEqDiff, add_zero, zero_add]
        ring

private lemma wtup5_rel_powUnary {dX nX : ℤ} {t : WTup5} {F : Polynomial ℤ}
    (ht : WTup5.Rel dX nX t F) (n : ℕ) :
    WTup5.Rel dX nX (WTup5.powUnary dX nX t n) (F ^ n) := by
  induction n with
  | zero => simpa [WTup5.powUnary] using wtup5_rel_const dX nX 1
  | succ n ih =>
    rw [WTup5.powUnary, pow_succ']
    exact wtup5_rel_mul ht ih

private lemma wtup5_rel_pow {dX nX : ℤ} {t : WTup5} {F : Polynomial ℤ}
    (ht : WTup5.Rel dX nX t F) (n : ℕ) :
    WTup5.Rel dX nX (WTup5.pow dX nX t n) (F ^ n) := by
  suffices ∀ fuel m : ℕ, WTup5.Rel dX nX (WTup5.powAux fuel dX nX t m) (F ^ m) from this 8 n
  intro fuel
  induction fuel with
  | zero => exact wtup5_rel_powUnary ht
  | succ fuel ih =>
    intro m
    dsimp only [WTup5.powAux]
    by_cases hm0 : (m == 0) = true
    · rw [ite_eq_left hm0, beq_iff_eq.mp hm0, pow_zero]
      simpa using wtup5_rel_const dX nX 1
    · rw [ite_eq_right hm0]
      by_cases hm1 : (m == 1) = true
      · rw [ite_eq_left hm1, beq_iff_eq.mp hm1, pow_one]; exact ht
      · rw [ite_eq_right hm1]
        have hsq := wtup5_rel_mul (ih (m / 2)) (ih (m / 2))
        rw [← pow_add] at hsq
        by_cases hmod : (m % 2 == 0) = true
        · rw [ite_eq_left hmod]
          have hm_eq : m / 2 + m / 2 = m := by
            have := beq_iff_eq.mp hmod; omega
          rwa [hm_eq] at hsq
        · rw [ite_eq_right hmod]
          have hmul := wtup5_rel_mul ht hsq
          have hm_eq : m / 2 + m / 2 + 1 = m := by
            have hne : m % 2 ≠ 0 := fun h ↦ hmod (beq_iff_eq.mpr h)
            omega
          rwa [← pow_succ', hm_eq] at hmul

/-- Evaluate `P : Poly1` at `z : Polynomial ℤ` inside `Polynomial ℤ`. -/
noncomputable def Poly1.evalPolyZ (P : Poly1) (z : Polynomial ℤ) : Polynomial ℤ :=
  match P with
  | [] => 0
  | a :: as => Polynomial.C a + z * evalPolyZ as z

private lemma evalPolyZ_add (P Q : Poly1) (z : Polynomial ℤ) :
    Poly1.evalPolyZ (Poly1.add P Q) z = Poly1.evalPolyZ P z + Poly1.evalPolyZ Q z := by
  induction P generalizing Q with
  | nil => cases Q <;> simp [Poly1.evalPolyZ]
  | cons a as ih =>
    cases Q with
    | nil => simp [Poly1.evalPolyZ]
    | cons b bs => simp [Poly1.evalPolyZ, ih, map_add]; ring

private lemma evalPolyZ_mul (P Q : Poly1) (z : Polynomial ℤ) :
    Poly1.evalPolyZ (Poly1.mul P Q) z = Poly1.evalPolyZ P z * Poly1.evalPolyZ Q z := by
  have hmap : ∀ (a : ℤ) (R : Poly1),
      Poly1.evalPolyZ (R.map (a * ·)) z = Polynomial.C a * Poly1.evalPolyZ R z := by
    intro a R
    induction R with
    | nil => simp [Poly1.evalPolyZ]
    | cons b bs ih => simp [Poly1.evalPolyZ, ih, map_mul]; ring
  induction P with
  | nil => simp [Poly1.evalPolyZ]
  | cons a as ih =>
    simp only [Poly1.mul_cons, evalPolyZ_add, hmap, Poly1.evalPolyZ, map_zero, zero_add, ih]
    ring

private lemma evalPolyZ_pow (P : Poly1) (n : ℕ) (z : Polynomial ℤ) :
    Poly1.evalPolyZ (Poly1.pow P n) z = Poly1.evalPolyZ P z ^ n := by
  induction n with
  | zero => simp [Poly1.evalPolyZ]
  | succ n ih => simp [evalPolyZ_mul, ih, pow_succ']

private lemma evalPolyZ_eq_sum (P : Poly1) (z : Polynomial ℤ) :
    Poly1.evalPolyZ P z = ∑ i ∈ Finset.range P.length, Polynomial.C (P.getD i 0) * z ^ i := by
  induction P with
  | nil => simp [Poly1.evalPolyZ]
  | cons a as ih =>
    rw [Poly1.evalPolyZ, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ',
      add_left_inj]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma wtup5_rel_evalPoly1 {dX nX : ℤ} (P : Poly1) {z : WTup5} {Z : Polynomial ℤ}
    (hz : WTup5.Rel dX nX z Z) :
    WTup5.Rel dX nX (WTup5.evalPoly1 dX nX P z) (Poly1.evalPolyZ P Z) := by
  induction P with
  | nil => simpa [WTup5.evalPoly1, Poly1.evalPolyZ] using wtup5_rel_const dX nX 0
  | cons a as ih =>
    rw [WTup5.evalPoly1, Poly1.evalPolyZ]
    exact wtup5_rel_add (wtup5_rel_const dX nX a) (wtup5_rel_mul hz ih)

/-! ### Univariate & Bivariate Expression Trees (`UniExpr`, `BivExpr`) -/

/-- Expression tree for univariate polynomials built from short `Poly1` literals. -/
inductive UniExpr where
  | lit : Poly1 → UniExpr
  | mul : UniExpr → UniExpr → UniExpr
  | pow : UniExpr → ℕ → UniExpr

/-- Materialize `e : UniExpr` as `Poly1` (used only in proofs, never evaluated in `decide`). -/
def UniExpr.toPoly1 : UniExpr → Poly1
  | .lit P => P
  | .mul e1 e2 => Poly1.mul e1.toPoly1 e2.toPoly1
  | .pow e n => Poly1.pow e.toPoly1 n

@[simp] theorem UniExpr.toPoly1_lit (P : Poly1) : (UniExpr.lit P).toPoly1 = P := rfl

@[simp] theorem UniExpr.toPoly1_mul (e1 e2 : UniExpr) :
    (UniExpr.mul e1 e2).toPoly1 = Poly1.mul e1.toPoly1 e2.toPoly1 := rfl

@[simp] theorem UniExpr.toPoly1_pow (e : UniExpr) (n : ℕ) :
    (UniExpr.pow e n).toPoly1 = Poly1.pow e.toPoly1 n := rfl

/-- Exact `List.length` of `e.toPoly1` computed in $O(1)$ integer arithmetic. -/
def UniExpr.exactLen : UniExpr → ℕ
  | .lit P => P.length
  | .mul e1 e2 =>
    let l1 := e1.exactLen
    if l1 == 0 then 0 else l1 + max e2.exactLen 1 - 1
  | .pow _ 0 => 1
  | .pow e (n + 1) =>
    let l := e.exactLen
    if l == 0 then 0 else l + n * (max l 1 - 1)

/-- Upper bound on `poly1Norm1 e.toPoly1` computed in $O(1)$ integer arithmetic. -/
def UniExpr.norm1Bound : UniExpr → ℕ
  | .lit P => poly1Norm1 P
  | .mul e1 e2 => e1.norm1Bound * e2.norm1Bound
  | .pow e n => e.norm1Bound ^ n

/-- Evaluate `e : UniExpr` at `z : WTup5` in $O(\log D)$ `WTup5` operations. -/
def UniExpr.evalWTup5 (dX nX : ℤ) (e : UniExpr) (z : WTup5) : WTup5 :=
  match e with
  | .lit P => WTup5.evalPoly1 dX nX P z
  | .mul e1 e2 => WTup5.mul dX nX (e1.evalWTup5 dX nX z) (e2.evalWTup5 dX nX z)
  | .pow e n => WTup5.pow dX nX (e.evalWTup5 dX nX z) n

private lemma poly1_add_length_eq_right (p q : Poly1) (hle : p.length ≤ q.length) :
    (Poly1.add p q).length = q.length := by
  induction p generalizing q with
  | nil => cases q <;> simp
  | cons a as ih =>
    cases q with
    | nil => simp at hle
    | cons b bs =>
      simp only [List.length_cons] at hle
      simp [ih bs (by omega)]

private lemma poly1_add_length_eq_left (p q : Poly1) (hle : q.length ≤ p.length) :
    (Poly1.add p q).length = p.length := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hle
  | cons a as ih =>
    cases q with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons] at hle
      simp [ih bs (by omega)]

private lemma poly1_mul_length_eq (p q : Poly1) :
    (Poly1.mul p q).length = if p.length == 0 then 0 else p.length + max q.length 1 - 1 := by
  induction p with
  | nil => simp
  | cons a as ih =>
    simp only [Poly1.mul_cons, List.length_cons, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    have hmap : (q.map (a * ·)).length = q.length := List.length_map _
    cases as with
    | nil =>
      cases q with
      | nil => simp
      | cons b bs =>
        simp only [Poly1.mul_nil]
        rw [poly1_add_length_eq_left _ [0] (by simp), hmap]
        simp
    | cons a2 as2 =>
      simp only [List.length_cons, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte] at ih
      have hle : (q.map (a * ·)).length ≤ (0 :: Poly1.mul (a2 :: as2) q).length := by
        rw [hmap, List.length_cons, ih]; simp; omega
      rw [poly1_add_length_eq_right _ _ hle, List.length_cons, ih]
      simp; omega

private lemma uniExpr_exactLen_eq (e : UniExpr) : e.toPoly1.length = e.exactLen := by
  induction e with
  | lit P => rfl
  | mul e1 e2 ih1 ih2 =>
    dsimp only [UniExpr.toPoly1, UniExpr.exactLen]
    rw [poly1_mul_length_eq, ih1, ih2]
  | pow e n ih =>
    induction n with
    | zero => rfl
    | succ n ihn =>
      change (Poly1.mul e.toPoly1 (Poly1.pow e.toPoly1 n)).length = _
      rw [poly1_mul_length_eq, ih, show Poly1.pow e.toPoly1 n = (e.pow n).toPoly1 from rfl, ihn]
      by_cases hl : (e.exactLen == 0) = true
      · simp [UniExpr.exactLen, hl]
      · have hl_pos : 1 ≤ e.exactLen := by
          have := beq_eq_false_iff_ne.mp (Bool.not_eq_true _ ▸ hl); omega
        cases n with
        | zero =>
          simp only [UniExpr.exactLen, hl, Bool.false_eq_true, ↓reduceIte]
          omega
        | succ k =>
          simp only [UniExpr.exactLen, hl, Bool.false_eq_true, ↓reduceIte]
          have hk_pos : 1 ≤ e.exactLen + k * (max e.exactLen 1 - 1) := by omega
          rw [max_eq_left hk_pos, max_eq_left hl_pos]
          calc e.exactLen + (e.exactLen + k * (e.exactLen - 1)) - 1
              = e.exactLen + ((e.exactLen - 1) + k * (e.exactLen - 1)) := by omega
            _ = e.exactLen + (k + 1) * (e.exactLen - 1) := by ring

private lemma uniExpr_norm1_le (e : UniExpr) : poly1Norm1 e.toPoly1 ≤ e.norm1Bound := by
  induction e with
  | lit P => exact le_rfl
  | mul e1 e2 ih1 ih2 =>
    exact le_trans (poly1_mul_bounds _ _).2 (Nat.mul_le_mul ih1 ih2)
  | pow e n ih =>
    exact le_trans (poly1_pow_bounds _ n).2 (Nat.pow_le_pow_left ih n)

private lemma uniExpr_wtup5_rel {dX nX : ℤ} (e : UniExpr) {z : WTup5} {Z : Polynomial ℤ}
    (hz : WTup5.Rel dX nX z Z) :
    WTup5.Rel dX nX (e.evalWTup5 dX nX z) (Poly1.evalPolyZ e.toPoly1 Z) := by
  induction e with
  | lit P => exact wtup5_rel_evalPoly1 P hz
  | mul e1 e2 ih1 ih2 =>
    dsimp only [UniExpr.evalWTup5, UniExpr.toPoly1]
    rw [evalPolyZ_mul]
    exact wtup5_rel_mul ih1 ih2
  | pow e n ih =>
    dsimp only [UniExpr.evalWTup5, UniExpr.toPoly1]
    rw [evalPolyZ_pow]
    exact wtup5_rel_pow ih n

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℤ) (d : ℕ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma dissectPoly2_eval_int_eq_proj (m r : ℕ) (P Q : Poly1) (u v : ℤ) :
    let dX := Poly2.eval pDX u v
    let nX := Poly2.eval pNX u v
    let F : Polynomial ℤ :=
      Polynomial.X ^ m * Poly1.evalPolyZ P (Polynomial.C u * Polynomial.X) *
        Poly1.evalPolyZ Q (Polynomial.C v * Polynomial.X ^ 2)
    (∀ d : ℕ, 5 * dissectMaxR m P Q + 4 < d → F.coeff d = 0) ∧
    Poly2.eval (dissectPoly2 m r P Q) u v =
      tup5ProjEntry dX nX F (dissectMaxR m P Q) r := by
  intro dX nX F
  have hF_sum : F =
      ∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
        Polynomial.C (P.getD i 0 * Q.getD j 0 * u ^ i * v ^ j) *
          Polynomial.X ^ (m + i + 2 * j) := by
    dsimp only [F]
    rw [evalPolyZ_eq_sum P, evalPolyZ_eq_sum Q, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow, ← pow_mul, map_pow, map_mul, pow_add]
    ring
  have hF_coeff : ∀ d : ℕ, F.coeff d =
      ∑ i ∈ Finset.range P.length, ∑ j ∈ Finset.range Q.length,
        if m + i + 2 * j = d then P.getD i 0 * Q.getD j 0 * u ^ i * v ^ j else 0 := by
    intro d
    rw [hF_sum, poly_coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [poly_coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  refine ⟨fun d hd ↦ ?_, ?_⟩
  · rw [hF_coeff d]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    rw [dissectMaxR_def] at hd
    rw [ite_eq_right (by omega)]
  · rw [dissectPoly2_def]
    dsimp only [tup5ProjEntry]
    rw [Poly2.eval_foldl_range, Poly2.eval_nil, zero_add]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Poly2.eval_mul, Poly2.eval_mul, Poly2.eval_pow, Poly2.eval_pow, eval_dissectSlice2,
      hF_coeff (5 * q + r)]
    simp only [Int.cast_id]
    ring

/-- Expression tree for bivariate integer polynomials built from `Poly2`, `dissectPoly2`, and
homogeneous univariate evaluations (`evalHom`). -/
inductive BivExpr where
  | const : ℤ → BivExpr
  | varU : BivExpr
  | varV : BivExpr
  | poly2 : Poly2 → BivExpr
  | add : BivExpr → BivExpr → BivExpr
  | sub : BivExpr → BivExpr → BivExpr
  | mul : BivExpr → BivExpr → BivExpr
  | pow : BivExpr → ℕ → BivExpr
  | evalHom : Poly1 → BivExpr → BivExpr → BivExpr
  | dissect : ℕ → ℕ → UniExpr → UniExpr → BivExpr

/-- Evaluate a homogeneous univariate list `P` at `(num, den)` over `R`. -/
def evalHomRing {R : Type*} [CommRing R] : Poly1 → R → R → R
  | [], _, _ => 0
  | a :: as, num, den => (a : R) * den ^ as.length + num * evalHomRing as num den

@[simp] theorem evalHomRing_nil {R : Type*} [CommRing R] (num den : R) :
    evalHomRing [] num den = 0 := rfl

@[simp] theorem evalHomRing_cons {R : Type*} [CommRing R] (a : ℤ) (as : Poly1) (num den : R) :
    evalHomRing (a :: as) num den = (a : R) * den ^ as.length + num * evalHomRing as num den := rfl

/-- Relating `evalHomRing P num den` to `den ^ P.length * P.eval x` when `den * x = num`. -/
theorem evalHomRing_eq_pow_mul_eval {R : Type*} [CommRing R] :
    ∀ {P : Poly1}, P ≠ [] → ∀ {num den x : R}, den * x = num →
      den * evalHomRing P num den = den ^ P.length * P.eval x
  | [], hne, _, _, _, _ => absurd rfl hne
  | [a], _, _, den, _, _ => by
    simp only [evalHomRing_cons, evalHomRing_nil, List.length_nil, pow_zero, mul_one, mul_zero,
      add_zero, List.length_cons, Poly1.eval_cons, Poly1.eval_nil]
    ring
  | a :: b :: bs, _, num, den, x, hx => by
    have ih := evalHomRing_eq_pow_mul_eval (List.cons_ne_nil b bs) hx
    simp only [List.length_cons, Poly1.eval_cons] at ih
    simp only [evalHomRing_cons, List.length_cons, Poly1.eval_cons]
    calc den * ((a : R) * den ^ (bs.length + 1) + num * evalHomRing (b :: bs) num den)
        = (a : R) * den ^ (bs.length + 2) + num * (den * evalHomRing (b :: bs) num den) := by
          rw [pow_succ' den (bs.length + 1)]; ring
      _ = (a : R) * den ^ (bs.length + 2) +
            (den * x) * (den ^ (bs.length + 1) * ((b : R) + x * Poly1.eval bs x)) := by
          rw [ih, ← hx]
      _ = den ^ (bs.length + 2) * ((a : R) + x * ((b : R) + x * Poly1.eval bs x)) := by
          rw [pow_succ' den (bs.length + 1)]; ring

/-- Evaluate `e : BivExpr` at `(u, v) : R × R` in any commutative ring `R`. -/
def BivExpr.eval {R : Type*} [CommRing R] (e : BivExpr) (u v : R) : R :=
  match e with
  | .const c => (c : R)
  | .varU => u
  | .varV => v
  | .poly2 P => Poly2.eval P u v
  | .add e1 e2 => e1.eval u v + e2.eval u v
  | .sub e1 e2 => e1.eval u v - e2.eval u v
  | .mul e1 e2 => e1.eval u v * e2.eval u v
  | .pow e1 n => e1.eval u v ^ n
  | .evalHom P eNum eDen => evalHomRing P (eNum.eval u v) (eDen.eval u v)
  | .dissect m r eP eQ => Poly2.eval (dissectPoly2 m r eP.toPoly1 eQ.toPoly1) u v
termination_by structural e

@[simp] theorem BivExpr.eval_const {R : Type*} [CommRing R] (c : ℤ) (u v : R) :
    (BivExpr.const c).eval u v = (c : R) := rfl

@[simp] theorem BivExpr.eval_varU {R : Type*} [CommRing R] (u v : R) :
    BivExpr.varU.eval u v = u := rfl

@[simp] theorem BivExpr.eval_varV {R : Type*} [CommRing R] (u v : R) :
    BivExpr.varV.eval u v = v := rfl

@[simp] theorem BivExpr.eval_poly2 {R : Type*} [CommRing R] (P : Poly2) (u v : R) :
    (BivExpr.poly2 P).eval u v = Poly2.eval P u v := rfl

@[simp] theorem BivExpr.eval_add {R : Type*} [CommRing R] (e1 e2 : BivExpr) (u v : R) :
    (BivExpr.add e1 e2).eval u v = e1.eval u v + e2.eval u v := rfl

@[simp] theorem BivExpr.eval_sub {R : Type*} [CommRing R] (e1 e2 : BivExpr) (u v : R) :
    (BivExpr.sub e1 e2).eval u v = e1.eval u v - e2.eval u v := rfl

@[simp] theorem BivExpr.eval_mul {R : Type*} [CommRing R] (e1 e2 : BivExpr) (u v : R) :
    (BivExpr.mul e1 e2).eval u v = e1.eval u v * e2.eval u v := rfl

@[simp] theorem BivExpr.eval_pow {R : Type*} [CommRing R] (e1 : BivExpr) (n : ℕ) (u v : R) :
    (BivExpr.pow e1 n).eval u v = e1.eval u v ^ n := rfl

@[simp] theorem BivExpr.eval_evalHom {R : Type*} [CommRing R] (P : Poly1) (eNum eDen : BivExpr)
    (u v : R) :
    (BivExpr.evalHom P eNum eDen).eval u v = evalHomRing P (eNum.eval u v) (eDen.eval u v) := rfl

@[simp] theorem BivExpr.eval_dissect {R : Type*} [CommRing R] (m r : ℕ) (eP eQ : UniExpr)
    (u v : R) :
    (BivExpr.dissect m r eP eQ).eval u v =
      Poly2.eval (dissectPoly2 m r eP.toPoly1 eQ.toPoly1) u v := rfl

/-- Materialize `evalHom` as a `Poly2` (used only in proofs). -/
def poly2EvalHom : Poly1 → Poly2 → Poly2 → Poly2
  | [], _, _ => []
  | a :: as, num, den =>
    Poly2.add (Poly2.smul a (Poly2.pow den as.length))
      (Poly2.mul num (poly2EvalHom as num den))

/-- Materialize `e : BivExpr` as a `Poly2` (used only in proofs, never evaluated in `decide`). -/
def BivExpr.toPoly2 : BivExpr → Poly2
  | .const c => [[c]]
  | .varU => [[], [1]]
  | .varV => [[0, 1]]
  | .poly2 P => P
  | .add e1 e2 => Poly2.add e1.toPoly2 e2.toPoly2
  | .sub e1 e2 => Poly2.sub e1.toPoly2 e2.toPoly2
  | .mul e1 e2 => Poly2.mul e1.toPoly2 e2.toPoly2
  | .pow e1 n => Poly2.pow e1.toPoly2 n
  | .evalHom P eNum eDen => poly2EvalHom P eNum.toPoly2 eDen.toPoly2
  | .dissect m r eP eQ => dissectPoly2 m r eP.toPoly1 eQ.toPoly1

/-- Upper bound on `poly2VLen` of `poly2EvalHom`. -/
def evalHomVLen : Poly1 → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: as, vNum, vDen => max (as.length * vDen + 1) (vNum + evalHomVLen as vNum vDen)

/-- Upper bound on `poly2Norm1` of `poly2EvalHom`. -/
def evalHomNorm1 : Poly1 → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: as, nNum, nDen => a.natAbs * nDen ^ as.length + nNum * evalHomNorm1 as nNum nDen

/-- Low-depth upper bound on `poly2VLen e.toPoly2`. -/
def BivExpr.vLenBound : BivExpr → ℕ
  | .const _ => 1
  | .varU => 1
  | .varV => 2
  | .poly2 P => poly2VLen P
  | .add e1 e2 => max e1.vLenBound e2.vLenBound
  | .sub e1 e2 => max e1.vLenBound e2.vLenBound
  | .mul e1 e2 => e1.vLenBound + e2.vLenBound
  | .pow e1 n => n * e1.vLenBound + 1
  | .evalHom P eNum eDen => evalHomVLen P eNum.vLenBound eDen.vLenBound
  | .dissect m _ eP eQ =>
    let lP := eP.exactLen
    let lQ := eQ.exactLen
    let maxR := (m + lP + 2 * lQ) / 5
    lQ + 4 * maxR + 2

/-- Low-depth upper bound on `poly2Norm1 e.toPoly2`. -/
def BivExpr.norm1Bound : BivExpr → ℕ
  | .const c => c.natAbs
  | .varU => 1
  | .varV => 1
  | .poly2 P => poly2Norm1 P
  | .add e1 e2 => e1.norm1Bound + e2.norm1Bound
  | .sub e1 e2 => e1.norm1Bound + e2.norm1Bound
  | .mul e1 e2 => e1.norm1Bound * e2.norm1Bound
  | .pow e1 n => e1.norm1Bound ^ n
  | .evalHom P eNum eDen => evalHomNorm1 P eNum.norm1Bound eDen.norm1Bound
  | .dissect m _ eP eQ =>
    let lP := eP.exactLen
    let lQ := eQ.exactLen
    let maxR := (m + lP + 2 * lQ) / 5
    (maxR + 1) * (lP * (lQ * (eP.norm1Bound * eQ.norm1Bound)) * 2 ^ maxR)

/-- Homogeneous integer evaluation `(val, k)` of `evalHom P` satisfying
`val = dX ^ k * evalHomRing P num den`. -/
def fastEvalHomList (dX : ℤ) : Poly1 → (ℤ × ℕ) → (ℤ × ℕ) → ℤ × ℕ
  | [], _, _ => (0, 0)
  | a :: as, (vNum, kNum), (vDen, kDen) =>
    let (vRest, kRest) := fastEvalHomList dX as (vNum, kNum) (vDen, kDen)
    let vL := a * intPow vDen as.length
    let kL := as.length * kDen
    let vR := vNum * vRest
    let kR := kNum + kRest
    let k := max kL kR
    (intPow dX (k - kL) * vL + intPow dX (k - kR) * vR, k)

/-- Fast homogeneous integer evaluator returning `(val, k)` with `val = dX ^ k * e.eval u v`. -/
def BivExpr.fastEvalHom (e : BivExpr) (u v dX nX : ℤ) : ℤ × ℕ :=
  match e with
  | .const c => (c, 0)
  | .varU => (u, 0)
  | .varV => (v, 0)
  | .poly2 P => (Poly2.eval P u v, 0)
  | .add e1 e2 =>
    let (v1, k1) := e1.fastEvalHom u v dX nX
    let (v2, k2) := e2.fastEvalHom u v dX nX
    let k := max k1 k2
    (intPow dX (k - k1) * v1 + intPow dX (k - k2) * v2, k)
  | .sub e1 e2 =>
    let (v1, k1) := e1.fastEvalHom u v dX nX
    let (v2, k2) := e2.fastEvalHom u v dX nX
    let k := max k1 k2
    (intPow dX (k - k1) * v1 - intPow dX (k - k2) * v2, k)
  | .mul e1 e2 =>
    let (v1, k1) := e1.fastEvalHom u v dX nX
    let (v2, k2) := e2.fastEvalHom u v dX nX
    (v1 * v2, k1 + k2)
  | .pow e1 n =>
    let (v1, k1) := e1.fastEvalHom u v dX nX
    (intPow v1 n, n * k1)
  | .evalHom P eNum eDen =>
    fastEvalHomList dX P (eNum.fastEvalHom u v dX nX) (eDen.fastEvalHom u v dX nX)
  | .dissect m r eP eQ =>
    let tTm := WTup5.pow dX nX .varT m
    let zU := WTup5.mul dX nX (.const u) .varT
    let tT2 := WTup5.mul dX nX .varT .varT
    let zV := WTup5.mul dX nX (.const v) tT2
    let tP := eP.evalWTup5 dX nX zU
    let tQ := eQ.evalWTup5 dX nX zV
    let tProd := WTup5.mul dX nX (WTup5.mul dX nX tTm tP) tQ
    let maxR := (m + eP.exactLen + 2 * eQ.exactLen) / 5
    let wFinal := max tProd.w maxR
    let tLifted := tProd.liftTo dX wFinal
    (tLifted.get r, wFinal - maxR)
termination_by structural e

/-- Check whether `e : BivExpr` contains only valid `dissect` residues `r < 5`. -/
def BivExpr.validDissect : BivExpr → Bool
  | .const _ | .varU | .varV | .poly2 _ => true
  | .add e1 e2 | .sub e1 e2 | .mul e1 e2 | .evalHom _ e1 e2 =>
    e1.validDissect && e2.validDissect
  | .pow e1 _ => e1.validDissect
  | .dissect _ r _ _ => r < 5

/-- Kernel-decidable Kronecker certificate checking `e1.eval u v = e2.eval u v` across all
commutative rings `R`. -/
def kroneckerCheck (e1 e2 : BivExpr) : Bool :=
  e1.validDissect && e2.validDissect &&
    let diff := BivExpr.sub e1 e2
    let D := diff.vLenBound
    let B : ℤ := (diff.norm1Bound : ℤ) + 1
    let u0 := intPow B D
    let v0 := B
    let dX := Poly2.eval pDX u0 v0
    let nX := Poly2.eval pNX u0 v0
    (diff.fastEvalHom u0 v0 dX nX).1 == 0

private lemma poly2EvalHom_eval {R : Type*} [CommRing R] (P : Poly1) (num den : Poly2)
    (u v : R) :
    (poly2EvalHom P num den).eval u v = evalHomRing P (num.eval u v) (den.eval u v) := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    simp only [poly2EvalHom, evalHomRing, Poly2.eval_add, Poly2.eval_smul, Poly2.eval_pow,
      Poly2.eval_mul, ih]

private lemma bivExpr_toPoly2_eval {R : Type*} [CommRing R] (e : BivExpr) (u v : R) :
    e.toPoly2.eval u v = e.eval u v := by
  induction e with
  | const c => simp [BivExpr.toPoly2, BivExpr.eval]
  | varU => simp [BivExpr.toPoly2, BivExpr.eval]
  | varV => simp [BivExpr.toPoly2, BivExpr.eval]
  | poly2 P => rfl
  | add e1 e2 ih1 ih2 => simp [BivExpr.toPoly2, BivExpr.eval, ih1, ih2]
  | sub e1 e2 ih1 ih2 => simp [BivExpr.toPoly2, BivExpr.eval, ih1, ih2]
  | mul e1 e2 ih1 ih2 => simp [BivExpr.toPoly2, BivExpr.eval, ih1, ih2]
  | pow e1 n ih1 => simp [BivExpr.toPoly2, BivExpr.eval, ih1]
  | evalHom P eNum eDen ihN ihD =>
    simp [BivExpr.toPoly2, BivExpr.eval, poly2EvalHom_eval, ihN, ihD]
  | dissect m r eP eQ => rfl

private lemma poly2EvalHom_bounds (P : Poly1) (num den : Poly2) (vN vD nN nD : ℕ)
    (hvN : poly2VLen num ≤ vN) (hvD : poly2VLen den ≤ vD)
    (hnN : poly2Norm1 num ≤ nN) (hnD : poly2Norm1 den ≤ nD) :
    poly2VLen (poly2EvalHom P num den) ≤ evalHomVLen P vN vD ∧
    poly2Norm1 (poly2EvalHom P num den) ≤ evalHomNorm1 P nN nD := by
  induction P with
  | nil => simp [poly2EvalHom, evalHomVLen, evalHomNorm1]
  | cons a as ih =>
    simp only [poly2EvalHom, evalHomVLen, evalHomNorm1]
    obtain ⟨hl_pow, hn_pow⟩ := poly2_pow_bounds den as.length
    obtain ⟨hl_sm, hn_sm⟩ := poly2_smul_bounds a (Poly2.pow den as.length)
    obtain ⟨hl_m, hn_m⟩ := poly2_mul_bounds num (poly2EvalHom as num den)
    obtain ⟨hl_a, hn_a⟩ := poly2_add_bounds (Poly2.smul a (Poly2.pow den as.length))
      (Poly2.mul num (poly2EvalHom as num den))
    have hpow_v : as.length * poly2VLen den + 1 ≤ as.length * vD + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hvD) 1
    have hpow_n : a.natAbs * poly2Norm1 (Poly2.pow den as.length) ≤ a.natAbs * nD ^ as.length :=
      Nat.mul_le_mul_left _ (le_trans hn_pow (Nat.pow_le_pow_left hnD _))
    have hm_n : poly2Norm1 num * poly2Norm1 (poly2EvalHom as num den) ≤
        nN * evalHomNorm1 as nN nD :=
      Nat.mul_le_mul hnN ih.2
    exact ⟨by omega, by omega⟩

private lemma bivExpr_bounds (e : BivExpr) :
    poly2VLen e.toPoly2 ≤ e.vLenBound ∧ poly2Norm1 e.toPoly2 ≤ e.norm1Bound := by
  induction e with
  | const c => simp [BivExpr.toPoly2, BivExpr.vLenBound, BivExpr.norm1Bound]
  | varU => decide
  | varV => decide
  | poly2 P => exact ⟨le_rfl, le_rfl⟩
  | add e1 e2 ih1 ih2 =>
    dsimp only [BivExpr.toPoly2, BivExpr.vLenBound, BivExpr.norm1Bound]
    obtain ⟨hl, hn⟩ := poly2_add_bounds e1.toPoly2 e2.toPoly2
    exact ⟨by omega, by omega⟩
  | sub e1 e2 ih1 ih2 =>
    dsimp only [BivExpr.toPoly2, BivExpr.vLenBound, BivExpr.norm1Bound]
    obtain ⟨hl, hn⟩ := poly2_sub_bounds e1.toPoly2 e2.toPoly2
    exact ⟨by omega, by omega⟩
  | mul e1 e2 ih1 ih2 =>
    dsimp only [BivExpr.toPoly2, BivExpr.vLenBound, BivExpr.norm1Bound]
    obtain ⟨hl, hn⟩ := poly2_mul_bounds e1.toPoly2 e2.toPoly2
    exact ⟨by omega, le_trans hn (Nat.mul_le_mul ih1.2 ih2.2)⟩
  | pow e1 n ih1 =>
    dsimp only [BivExpr.toPoly2, BivExpr.vLenBound, BivExpr.norm1Bound]
    obtain ⟨hl, hn⟩ := poly2_pow_bounds e1.toPoly2 n
    exact ⟨le_trans hl (Nat.add_le_add_right (Nat.mul_le_mul_left n ih1.1) 1),
      le_trans hn (Nat.pow_le_pow_left ih1.2 n)⟩
  | evalHom P eNum eDen ihN ihD =>
    exact poly2EvalHom_bounds P eNum.toPoly2 eDen.toPoly2 _ _ _ _ ihN.1 ihD.1 ihN.2 ihD.2
  | dissect m r eP eQ =>
    dsimp only [BivExpr.toPoly2, BivExpr.vLenBound, BivExpr.norm1Bound]
    obtain ⟨hl, hn⟩ := dissectPoly2_bounds m r eP.toPoly1 eQ.toPoly1
    rw [dissectMaxR_def, uniExpr_exactLen_eq eP, uniExpr_exactLen_eq eQ] at hl hn
    refine ⟨hl, le_trans hn ?_⟩
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    exact Nat.mul_le_mul (uniExpr_norm1_le eP) (uniExpr_norm1_le eQ)

private lemma fastEvalHomList_spec (dX : ℤ) (P : Poly1) (pNum pDen : ℤ × ℕ) (num den : ℤ)
    (hNum : pNum.1 = dX ^ pNum.2 * num) (hDen : pDen.1 = dX ^ pDen.2 * den) :
    let res := fastEvalHomList dX P pNum pDen
    res.1 = dX ^ res.2 * evalHomRing P num den := by
  induction P with
  | nil => simp [fastEvalHomList, evalHomRing]
  | cons a as ih =>
    rcases pNum with ⟨vNum, kNum⟩
    rcases pDen with ⟨vDen, kDen⟩
    dsimp only [fastEvalHomList, evalHomRing] at hNum hDen ih ⊢
    set rest := fastEvalHomList dX as (vNum, kNum) (vDen, kDen)
    have hRest : rest.1 = dX ^ rest.2 * evalHomRing as num den := ih
    simp only [intPow_eq_pow]
    rw [hNum, hDen, hRest]
    set kL := as.length * kDen
    set kR := kNum + rest.2
    set k := max kL kR
    have hpowD : (dX ^ kDen * den) ^ as.length = dX ^ kL * den ^ as.length := by
      rw [mul_pow, ← pow_mul, mul_comm kDen]
    have hL : dX ^ (k - kL) * dX ^ kL = dX ^ k := by
      rw [← pow_add]; congr 1; omega
    have hR : dX ^ (k - kR) * (dX ^ kNum * dX ^ rest.2) = dX ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc dX ^ (k - kL) * (a * (dX ^ kDen * den) ^ as.length) +
          dX ^ (k - kR) * (dX ^ kNum * num * (dX ^ rest.2 * evalHomRing as num den))
        = (dX ^ (k - kL) * dX ^ kL) * (a * den ^ as.length) +
            (dX ^ (k - kR) * (dX ^ kNum * dX ^ rest.2)) * (num * evalHomRing as num den) := by
          rw [hpowD]; ring
      _ = dX ^ k * (a * den ^ as.length + num * evalHomRing as num den) := by
          rw [hL, hR]; ring

private lemma bivExpr_fastEvalHom_spec (e : BivExpr) (he : e.validDissect = true) (u v : ℤ) :
    let dX := Poly2.eval pDX u v
    let nX := Poly2.eval pNX u v
    let res := e.fastEvalHom u v dX nX
    res.1 = dX ^ res.2 * e.eval u v := by
  intro dX nX
  induction e with
  | const c => simp [BivExpr.fastEvalHom]
  | varU => simp [BivExpr.fastEvalHom]
  | varV => simp [BivExpr.fastEvalHom]
  | poly2 P => simp [BivExpr.fastEvalHom]
  | add e1 e2 ih1 ih2 =>
    simp only [BivExpr.validDissect, Bool.and_eq_true] at he
    have h1 := ih1 he.1
    have h2 := ih2 he.2
    dsimp only [BivExpr.fastEvalHom, BivExpr.eval] at h1 h2 ⊢
    set r1 := e1.fastEvalHom u v dX nX
    set r2 := e2.fastEvalHom u v dX nX
    simp only [intPow_eq_pow]
    rw [h1, h2]
    have hL : dX ^ (max r1.2 r2.2 - r1.2) * dX ^ r1.2 = dX ^ max r1.2 r2.2 := by
      rw [← pow_add]; congr 1; omega
    have hR : dX ^ (max r1.2 r2.2 - r2.2) * dX ^ r2.2 = dX ^ max r1.2 r2.2 := by
      rw [← pow_add]; congr 1; omega
    calc dX ^ (max r1.2 r2.2 - r1.2) * (dX ^ r1.2 * e1.eval u v) +
          dX ^ (max r1.2 r2.2 - r2.2) * (dX ^ r2.2 * e2.eval u v)
        = (dX ^ (max r1.2 r2.2 - r1.2) * dX ^ r1.2) * e1.eval u v +
            (dX ^ (max r1.2 r2.2 - r2.2) * dX ^ r2.2) * e2.eval u v := by ring
      _ = dX ^ max r1.2 r2.2 * (e1.eval u v + e2.eval u v) := by rw [hL, hR]; ring
  | sub e1 e2 ih1 ih2 =>
    simp only [BivExpr.validDissect, Bool.and_eq_true] at he
    have h1 := ih1 he.1
    have h2 := ih2 he.2
    dsimp only [BivExpr.fastEvalHom, BivExpr.eval] at h1 h2 ⊢
    set r1 := e1.fastEvalHom u v dX nX
    set r2 := e2.fastEvalHom u v dX nX
    simp only [intPow_eq_pow]
    rw [h1, h2]
    have hL : dX ^ (max r1.2 r2.2 - r1.2) * dX ^ r1.2 = dX ^ max r1.2 r2.2 := by
      rw [← pow_add]; congr 1; omega
    have hR : dX ^ (max r1.2 r2.2 - r2.2) * dX ^ r2.2 = dX ^ max r1.2 r2.2 := by
      rw [← pow_add]; congr 1; omega
    calc dX ^ (max r1.2 r2.2 - r1.2) * (dX ^ r1.2 * e1.eval u v) -
          dX ^ (max r1.2 r2.2 - r2.2) * (dX ^ r2.2 * e2.eval u v)
        = (dX ^ (max r1.2 r2.2 - r1.2) * dX ^ r1.2) * e1.eval u v -
            (dX ^ (max r1.2 r2.2 - r2.2) * dX ^ r2.2) * e2.eval u v := by ring
      _ = dX ^ max r1.2 r2.2 * (e1.eval u v - e2.eval u v) := by rw [hL, hR]; ring
  | mul e1 e2 ih1 ih2 =>
    simp only [BivExpr.validDissect, Bool.and_eq_true] at he
    have h1 := ih1 he.1
    have h2 := ih2 he.2
    dsimp only [BivExpr.fastEvalHom, BivExpr.eval] at h1 h2 ⊢
    rw [h1, h2, pow_add]; ring
  | pow e1 n ih1 =>
    simp only [BivExpr.validDissect] at he
    have h1 := ih1 he
    dsimp only [BivExpr.fastEvalHom, BivExpr.eval] at h1 ⊢
    rw [intPow_eq_pow, h1, mul_pow, ← pow_mul]
    ring
  | evalHom P eNum eDen ihN ihD =>
    simp only [BivExpr.validDissect, Bool.and_eq_true] at he
    exact fastEvalHomList_spec dX P _ _ _ _ (ihN he.1) (ihD he.2)
  | dissect m r eP eQ =>
    simp only [BivExpr.validDissect, decide_eq_true_eq] at he
    dsimp only [BivExpr.fastEvalHom, BivExpr.eval]
    have hTm := wtup5_rel_pow (wtup5_rel_varT dX nX) m
    have hzU := wtup5_rel_mul (wtup5_rel_const dX nX u) (wtup5_rel_varT dX nX)
    have htT2 : WTup5.Rel dX nX (WTup5.mul dX nX .varT .varT) (Polynomial.X ^ 2) := by
      simpa [sq] using wtup5_rel_mul (wtup5_rel_varT dX nX) (wtup5_rel_varT dX nX)
    have hzV := wtup5_rel_mul (wtup5_rel_const dX nX v) htT2
    have htP := uniExpr_wtup5_rel eP hzU
    have htQ := uniExpr_wtup5_rel eQ hzV
    have htProd := wtup5_rel_mul (wtup5_rel_mul hTm htP) htQ
    set maxR := (m + eP.exactLen + 2 * eQ.exactLen) / 5
    have hmaxR_eq : maxR = dissectMaxR m eP.toPoly1 eQ.toPoly1 := by
      dsimp only [maxR]
      rw [dissectMaxR_def, uniExpr_exactLen_eq, uniExpr_exactLen_eq]
    set tProd := WTup5.mul dX nX
      (WTup5.mul dX nX (WTup5.pow dX nX .varT m)
        (eP.evalWTup5 dX nX (WTup5.mul dX nX (.const u) .varT)))
      (eQ.evalWTup5 dX nX (WTup5.mul dX nX (.const v) (WTup5.mul dX nX .varT .varT)))
    set wFinal := max tProd.w maxR
    have htLift := wtup5_rel_liftTo htProd (Nat.le_max_left tProd.w maxR)
    obtain ⟨hdeg_min, hev_proj⟩ := dissectPoly2_eval_int_eq_proj m r eP.toPoly1 eQ.toPoly1 u v
    have hget := htLift.2 r he
    change (tProd.liftTo dX wFinal).get r = tup5ProjEntry dX nX _ wFinal r at hget
    rw [hget, hev_proj, ← hmaxR_eq]
    exact tup5ProjEntry_lift (Nat.le_max_right tProd.w maxR) (hmaxR_eq ▸ hdeg_min) r

/-- **Master Kronecker Certificate Theorem**: if `kroneckerCheck e1 e2 = true`, then
`e1.eval u v = e2.eval u v` for all `u, v : R` in every commutative ring `R`. -/
theorem BivExpr.eval_eq_of_kroneckerCheck {e1 e2 : BivExpr}
    (h : kroneckerCheck e1 e2 = true) {R : Type*} [CommRing R] (u v : R) :
    e1.eval u v = e2.eval u v := by
  dsimp only [kroneckerCheck] at h
  simp only [Bool.and_assoc, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hv1, hv2, hf0⟩ := h
  set diff := BivExpr.sub e1 e2
  have hv_diff : diff.validDissect = true := by
    simp [diff, BivExpr.validDissect, hv1, hv2]
  set D := diff.vLenBound
  set B : ℤ := (diff.norm1Bound : ℤ) + 1
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hu0_pos : 0 < B ^ D := pow_pos hB_pos D
  have hdX_pos : 0 < Poly2.eval pDX (B ^ D) B := by
    rw [eval_pDX]
    have hvp : 0 < B + (B ^ D) ^ 2 := by positivity
    positivity
  have hspec := bivExpr_fastEvalHom_spec diff hv_diff (B ^ D) B
  dsimp only at hspec
  rw [intPow_eq_pow] at hf0
  rw [hf0] at hspec
  have hpow_ne : Poly2.eval pDX (B ^ D) B ^
      (diff.fastEvalHom (B ^ D) B (Poly2.eval pDX (B ^ D) B)
        (Poly2.eval pNX (B ^ D) B)).2 ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hdX_pos)
  have hev0 : diff.eval (B ^ D) B = 0 :=
    (mul_eq_zero.mp hspec.symm).resolve_left hpow_ne
  obtain ⟨hvlen, hnorm⟩ := bivExpr_bounds diff
  have hpoly_ev0 : Poly2.eval diff.toPoly2 (B ^ D) B = 0 := by
    rw [bivExpr_toPoly2_eval]; exact hev0
  have hcoeff_lt : ∀ p ∈ diff.toPoly2, ∀ a ∈ p, |a| < B := by
    intro p hp a ha
    have hle := (mem_poly2_bounds hp).2 a ha
    have hle2 : a.natAbs ≤ diff.norm1Bound := le_trans hle hnorm
    dsimp only [B]
    have : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
    omega
  have hzero := Poly2.eval_eq_zero_of_kronecker diff.toPoly2 hB_pos hvlen hcoeff_lt hpoly_ev0 u v
  rw [bivExpr_toPoly2_eval] at hzero
  exact sub_eq_zero.mp hzero

end KroneckerIdentityPrinciple

end Papers.arxiv_2201_01642
