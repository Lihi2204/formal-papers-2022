module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Robu, "A Generalisation of Euler
   Totient Function", arXiv:2211.10644v1, https://arxiv.org/abs/2211.10644v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10644.Defs
public import PaperLib.NumberTheory.EulerProduct.MertensProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic

/-!
# Product Formula and Three-Way Bounds for the Generalized Euler Totient Function

This module establishes the multiplicative structure and Euler-product formula for the
generalized totient function $\varphi_P(n)$, together with the three-way factorization
$\varphi_P(n) / n = \Pi_1 \Pi_2 \Pi_3$ and lower bounds on each factor for
Vlad Robu's *A Generalisation of Euler's Totient Function* (`arXiv:2211.10644`).

## Main declarations

- `Papers.«arxiv-2211.10644».polyZeroCount_mul_of_coprime`: multiplicativity of $f_P(n)$.
- `Papers.«arxiv-2211.10644».phiPoly_mul_of_coprime`: multiplicativity of $\varphi_P(n)$.
- `Papers.«arxiv-2211.10644».phiPoly_prime_pow`: prime-power formula
  $\varphi_P(p^a) = p^{a-1}(p - f_P(p))$.
- `Papers.«arxiv-2211.10644».phiPoly_product_formula`: Euler-product formula
  $\varphi_P(n) = n \prod_{p \mid n} (1 - f_P(p) / p)$.
- `Papers.«arxiv-2211.10644».smallPrimeProd`, `Papers.«arxiv-2211.10644».midPrimeProd`,
  `Papers.«arxiv-2211.10644».largePrimeProd`: the three factors $\Pi_1, \Pi_2, \Pi_3$.
- `Papers.«arxiv-2211.10644».phiPoly_div_eq_prod_three_parts`:
  $\varphi_P(n) / n = \Pi_1 \Pi_2 \Pi_3$ for $n > e^{\deg P + 1}$.
- `Papers.«arxiv-2211.10644».smallPrimeProd_lower_bound`:
  $\prod_{p \le d} 1 / p \le \Pi_1$ when $\gcd(n, \delta) = 1$.
- `Papers.«arxiv-2211.10644».card_large_primeFactors_le`,
  `Papers.«arxiv-2211.10644».largePrimeProd_lower_bound`:
  $(1 - d / \log n)^{\log n / \log \log n} \le \Pi_3$.
- `Papers.«arxiv-2211.10644».midPrimeProd_ge_pi2Prime`,
  `Papers.«arxiv-2211.10644».midPrimeProd_ge_pi2Prime_filter`,
  `Papers.«arxiv-2211.10644».midPrimeProd_ge_mertensGenProd`:
  lower bounds on $\Pi_2$ via root-count strata $P_k$ and `EulerProduct.mertensGenProd`.

## Source correspondence

`main.tex` (`arXiv:2211.10644`):
- Section 2 (`main.tex:283-291`): unnumbered Lemma (`phiPoly_product_formula` and its
  multiplicativity and prime-power ingredients).
- Section 2 (`main.tex:313-326`): three-way splitting $\Pi_1, \Pi_2, \Pi_3$ and bounds
  (`phiPoly_div_eq_prod_three_parts`, `smallPrimeProd_lower_bound`,
  `largePrimeProd_lower_bound`, `midPrimeProd_ge_pi2Prime`).
- Section 3 (`main.tex:348`): direct $f_P(p) \le d$ comparison
  (`midPrimeProd_ge_mertensGenProd`).
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2211_10644

/-! ### Multiplicativity and Product Formula for $\varphi_P(n)$ -/

section ProductFormula

private lemma chineseRemainder_eval_map (P : ℤ[X]) {m n : ℕ} (hcop : Nat.Coprime m n)
    (x : ZMod (m * n)) :
    ZMod.chineseRemainder hcop ((P.map (Int.castRingHom (ZMod (m * n)))).eval x) =
      ((P.map (Int.castRingHom (ZMod m))).eval (ZMod.chineseRemainder hcop x).1,
       (P.map (Int.castRingHom (ZMod n))).eval (ZMod.chineseRemainder hcop x).2) := by
  let e := ZMod.chineseRemainder hcop
  let φ₁ : ZMod (m * n) →+* ZMod m := (RingHom.fst (ZMod m) (ZMod n)).comp e.toRingHom
  let φ₂ : ZMod (m * n) →+* ZMod n := (RingHom.snd (ZMod m) (ZMod n)).comp e.toRingHom
  have h₁ : φ₁.comp (Int.castRingHom (ZMod (m * n))) = Int.castRingHom (ZMod m) :=
    Subsingleton.elim _ _
  have h₂ : φ₂.comp (Int.castRingHom (ZMod (m * n))) = Int.castRingHom (ZMod n) :=
    Subsingleton.elim _ _
  apply Prod.ext
  · change φ₁ ((P.map (Int.castRingHom (ZMod (m * n)))).eval x) =
      (P.map (Int.castRingHom (ZMod m))).eval (φ₁ x)
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, h₁]
  · change φ₂ ((P.map (Int.castRingHom (ZMod (m * n)))).eval x) =
      (P.map (Int.castRingHom (ZMod n))).eval (φ₂ x)
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, h₂]

private lemma isUnit_intCast_zmod_iff (a : ℤ) {n : ℕ} [NeZero n] :
    IsUnit (a : ZMod n) ↔ Int.gcd a n = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨u, hu⟩
    let b : ℤ := ((u⁻¹ : (ZMod n)ˣ) : ZMod n).val
    have hmul : ((a * b - 1 : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [← hu]
      have hb : ((b : ℤ) : ZMod n) = (u⁻¹ : (ZMod n)ˣ) := by simp [b]
      rw [hb]
      simp
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hmul
    exact ⟨b, -c, by linarith⟩
  · rintro ⟨x, y, hxy⟩
    have hcast : ((x * a + y * (n : ℤ) : ℤ) : ZMod n) = (1 : ZMod n) := by
      rw [hxy]; simp
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, add_zero] at hcast
    exact isUnit_iff_exists_inv'.mpr ⟨(x : ZMod n), hcast⟩

private lemma phiPoly_eq_card_zmod_isUnit (P : ℤ[X]) {n : ℕ} [NeZero n] :
    phiPoly P n =
      (Finset.univ.filter fun x : ZMod n ↦
        IsUnit ((P.map (Int.castRingHom (ZMod n))).eval x)).card := by
  rw [phiPoly_def]
  refine Finset.card_bij (fun k _ ↦ (k : ZMod n)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_map]
    have hcast : (k : ZMod n) = Int.castRingHom (ZMod n) (k : ℤ) := by simp
    rw [hcast, Polynomial.eval₂_at_apply, eq_intCast]
    exact (isUnit_intCast_zmod_iff _).mpr hk.2
  · intro k₁ hk₁ k₂ hk₂ hEq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have hval := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt hk₁.1, ZMod.val_natCast_of_lt hk₂.1] at hval
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_map] at hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, (isUnit_intCast_zmod_iff _).mp ?_⟩
    have hcast : Int.castRingHom (ZMod n) (x.val : ℤ) = x := by simp
    have heq : ((P.eval (x.val : ℤ) : ℤ) : ZMod n) =
        Int.castRingHom (ZMod n) (P.eval (x.val : ℤ)) := rfl
    rw [heq, ← Polynomial.eval₂_at_apply, hcast]
    exact hx

/-- Multiplicativity of the residue-zero counting function $f_P$: for coprime $m, n$,
$f_P(mn) = f_P(m) f_P(n)$. -/
theorem polyZeroCount_mul_of_coprime (P : ℤ[X]) {m n : ℕ} (hcop : Nat.Coprime m n) :
    polyZeroCount P (m * n) = polyZeroCount P m * polyZeroCount P n := by
  by_cases hm : m = 0
  · subst hm; simp [polyZeroCount_def]
  by_cases hn : n = 0
  · subst hn; simp [polyZeroCount_def]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [polyZeroCount_eq_card_zmod_roots, polyZeroCount_eq_card_zmod_roots,
    polyZeroCount_eq_card_zmod_roots, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have he := chineseRemainder_eval_map P hcop x
    rw [hx, map_zero] at he
    have h1 : (P.map (Int.castRingHom (ZMod m))).eval (e x).1 = 0 :=
      (congrArg Prod.fst he).symm
    have h2 : (P.map (Int.castRingHom (ZMod n))).eval (e x).2 = 0 :=
      (congrArg Prod.snd he).symm
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2⟩
  · intro x₁ _ x₂ _ hEq
    exact e.injective hEq
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply e.injective
    rw [map_zero, chineseRemainder_eval_map]
    ext
    · simpa [e] using hy.1
    · simpa [e] using hy.2

/-- Multiplicativity of the generalized Euler totient function $\varphi_P$: for coprime $m, n$,
$\varphi_P(mn) = \varphi_P(m) \varphi_P(n)$. -/
theorem phiPoly_mul_of_coprime (P : ℤ[X]) {m n : ℕ} (hcop : Nat.Coprime m n) :
    phiPoly P (m * n) = phiPoly P m * phiPoly P n := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [phiPoly_eq_card_zmod_isUnit, phiPoly_eq_card_zmod_isUnit,
    phiPoly_eq_card_zmod_isUnit, ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hu : IsUnit (e ((P.map (Int.castRingHom (ZMod (m * n)))).eval x)) := hx.map e
    rw [chineseRemainder_eval_map, Prod.isUnit_iff] at hu
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu
  · intro x₁ _ x₂ _ hEq
    exact e.injective hEq
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hu : IsUnit (e ((P.map (Int.castRingHom (ZMod (m * n)))).eval (e.symm y))) := by
      rw [chineseRemainder_eval_map, Prod.isUnit_iff]
      simpa [e] using hy
    simpa [e] using hu.map e.symm

private lemma dvd_eval_mod_iff (P : ℤ[X]) (p k : ℕ) :
    (p : ℤ) ∣ P.eval (k : ℤ) ↔ (p : ℤ) ∣ P.eval ((k % p : ℕ) : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcong : Int.castRingHom (ZMod p) (k : ℤ) =
      Int.castRingHom (ZMod p) ((k % p : ℕ) : ℤ) := by
    simp only [eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff]
    exact_mod_cast (Nat.mod_modEq k p).symm
  have hev : ((P.eval (k : ℤ) : ℤ) : ZMod p) =
      ((P.eval ((k % p : ℕ) : ℤ) : ℤ) : ZMod p) := by
    change Int.castRingHom (ZMod p) (P.eval (k : ℤ)) =
      Int.castRingHom (ZMod p) (P.eval ((k % p : ℕ) : ℤ))
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval₂_at_apply, hcong]
  rw [hev]

/-- Prime-power formula for the generalized totient function: for a prime $p$ and $a \ge 1$,
$\varphi_P(p^a) = p^{a - 1} (p - f_P(p))$. -/
theorem phiPoly_prime_pow (P : ℤ[X]) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    phiPoly P (p ^ a) = p ^ (a - 1) * (p - polyZeroCount P p) := by
  have hpa : p ^ a = p * p ^ (a - 1) := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha]
  have hgcd_iff : ∀ k : ℕ, Int.gcd (P.eval (k : ℤ)) (p ^ a) = 1 ↔
      ¬ (p : ℤ) ∣ P.eval ((k % p : ℕ) : ℤ) := fun k ↦ by
    have hcop_iff : Int.gcd (P.eval (k : ℤ)) (p ^ a) = 1 ↔
        Nat.Coprime (P.eval (k : ℤ)).natAbs (p ^ a) := Iff.rfl
    rw [hcop_iff, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      hp.coprime_iff_not_dvd, ← Int.ofNat_dvd_left, dvd_eval_mod_iff]
  have hcard_compl :
      ((Finset.range p).filter fun r : ℕ ↦ ¬ (p : ℤ) ∣ P.eval (r : ℤ)).card =
        p - polyZeroCount P p := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := Finset.range p) (fun r : ℕ ↦ (p : ℤ) ∣ P.eval (r : ℤ))
    rw [Finset.card_range] at hadd
    rw [polyZeroCount_def]
    omega
  rw [phiPoly_def, ← hcard_compl, ← Finset.card_range (p ^ (a - 1)), ← Finset.card_product]
  refine Finset.card_bij (fun k _ ↦ (k / p, k % p)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith [hpa]), Nat.mod_lt k hp.pos,
      (hgcd_iff k).mp hk.2⟩
  · intro k₁ _ k₂ _ hEq
    have hq : k₁ / p = k₂ / p := congrArg Prod.fst hEq
    have hr : k₁ % p = k₂ % p := congrArg Prod.snd hEq
    rw [← Nat.div_add_mod k₁ p, ← Nat.div_add_mod k₂ p, hq, hr]
  · rintro ⟨q, r⟩ hqr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr
    refine ⟨p * q + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hlt : p * q + r < p ^ a := by
        calc p * q + r < p * q + p := by omega
          _ = p * (q + 1) := by ring
          _ ≤ p * p ^ (a - 1) := Nat.mul_le_mul_left p hqr.1
          _ = p ^ a := hpa.symm
      refine ⟨hlt, (hgcd_iff _).mpr ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqr.2.1]
      exact hqr.2.2
    · ext
      · simp [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hqr.2.1]
      · simp [Nat.mod_eq_of_lt hqr.2.1]

/-- Euler-product formula for the generalized totient function: for every positive integer $n$,
$\varphi_P(n) = n \prod_{p \mid n} (1 - f_P(p) / p)$. -/
theorem phiPoly_product_formula (P : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    (phiPoly P n : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (polyZeroCount P p : ℝ) / (p : ℝ)) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p a hp ha =>
    have ha1 : 1 ≤ a := ha
    rw [phiPoly_prime_pow P hp ha1, Nat.primeFactors_pow p (by omega), hp.primeFactors,
      Finset.prod_singleton]
    push_cast [Nat.cast_sub (polyZeroCount_le P p)]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpow : (p : ℝ) ^ a = (p : ℝ) ^ (a - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel ha1]
    rw [hpow]
    field_simp
  | coprime a b ha hb hcop iha ihb =>
    rw [phiPoly_mul_of_coprime P hcop, Nat.primeFactors_mul (by omega) (by omega),
      Finset.prod_union hcop.disjoint_primeFactors]
    push_cast
    rw [iha (by omega), ihb (by omega)]
    ring

end ProductFormula

/-! ### Three-Way Splitting $\Pi_1, \Pi_2, \Pi_3$ and Factor Lower Bounds -/

section ThreeWaySplitting

/-- The small-prime factor $\Pi_1(P, n) = \prod_{p \mid n,\, p \le \deg P} (1 - f_P(p) / p)$. -/
noncomputable def smallPrimeProd (P : ℤ[X]) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≤ P.natDegree),
    (1 - (polyZeroCount P p : ℝ) / (p : ℝ))

/-- Definitional unfolding of `smallPrimeProd`. -/
lemma smallPrimeProd_def (P : ℤ[X]) (n : ℕ) :
    smallPrimeProd P n =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ p ≤ P.natDegree),
        (1 - (polyZeroCount P p : ℝ) / (p : ℝ)) := rfl

/-- The medium-prime factor
$\Pi_2(P, n) = \prod_{p \mid n,\, \deg P < p < \log n} (1 - f_P(p) / p)$. -/
noncomputable def midPrimeProd (P : ℤ[X]) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ P.natDegree < p ∧ (p : ℝ) < Real.log (n : ℝ)),
    (1 - (polyZeroCount P p : ℝ) / (p : ℝ))

/-- Definitional unfolding of `midPrimeProd`. -/
lemma midPrimeProd_def (P : ℤ[X]) (n : ℕ) :
    midPrimeProd P n =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ P.natDegree < p ∧ (p : ℝ) < Real.log (n : ℝ)),
        (1 - (polyZeroCount P p : ℝ) / (p : ℝ)) := rfl

/-- The large-prime factor $\Pi_3(P, n) = \prod_{p \mid n,\, p \ge \log n} (1 - f_P(p) / p)$. -/
noncomputable def largePrimeProd (P : ℤ[X]) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)),
    (1 - (polyZeroCount P p : ℝ) / (p : ℝ))

/-- Definitional unfolding of `largePrimeProd`. -/
lemma largePrimeProd_def (P : ℤ[X]) (n : ℕ) :
    largePrimeProd P n =
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)),
        (1 - (polyZeroCount P p : ℝ) / (p : ℝ)) := rfl

/-- Three-way factorization $\varphi_P(n) / n = \Pi_1 \Pi_2 \Pi_3$ whenever
$n > e^{\deg P + 1}$. -/
theorem phiPoly_div_eq_prod_three_parts (P : ℤ[X]) {n : ℕ}
    (hn : Real.exp ((P.natDegree : ℝ) + 1) < (n : ℝ)) :
    (phiPoly P n : ℝ) / (n : ℝ) =
      smallPrimeProd P n * midPrimeProd P n * largePrimeProd P n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans hn
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hlog : (P.natDegree : ℝ) + 1 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hn
    rwa [Real.log_exp] at this
  rw [phiPoly_product_formula P hn1, mul_div_cancel_left₀ _ (ne_of_gt hn_pos),
    smallPrimeProd_def, midPrimeProd_def, largePrimeProd_def]
  set S₁ := n.primeFactors.filter (fun p : ℕ ↦ p ≤ P.natDegree)
  set S₂ := n.primeFactors.filter (fun p : ℕ ↦ P.natDegree < p ∧ (p : ℝ) < Real.log (n : ℝ))
  set S₃ := n.primeFactors.filter (fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ))
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter] at hp1 hp2
    omega
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at hp12 hp3
    rcases hp12 with ⟨_, hle⟩ | ⟨_, _, hlt⟩
    · have hle' : (p : ℝ) ≤ (P.natDegree : ℝ) := Nat.cast_le.mpr hle
      linarith
    · linarith
  have hunion : S₁ ∪ S₂ ∪ S₃ = n.primeFactors := by
    ext p
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h1 : p ≤ P.natDegree
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : (p : ℝ) < Real.log (n : ℝ)
        · exact Or.inl (Or.inr ⟨hp, Nat.lt_of_not_ge h1, h2⟩)
        · exact Or.inr ⟨hp, not_lt.mp h2⟩
  rw [← hunion, Finset.prod_union hdisj123, Finset.prod_union hdisj12]

/-- Lower bound on the small-prime factor $\Pi_1$: when $\gcd(n, \delta) = 1$,
$\prod_{p \le \deg P} (1 / p) \le \Pi_1(P, n)$. -/
theorem smallPrimeProd_lower_bound {P : ℤ[X]} {n : ℕ}
    (hcop : Nat.Coprime n (fixedDivisor P)) :
    (∏ p ∈ Nat.primesLE P.natDegree, (1 / (p : ℝ))) ≤ smallPrimeProd P n := by
  rw [smallPrimeProd_def]
  set S₁ := n.primeFactors.filter (fun p : ℕ ↦ p ≤ P.natDegree)
  have hsub : S₁ ⊆ Nat.primesLE P.natDegree := by
    intro p hp
    simp only [S₁, Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.2, hp.1.1⟩
  have h1 : (∏ p ∈ Nat.primesLE P.natDegree, (1 / (p : ℝ))) ≤
      ∏ p ∈ S₁, (1 / (p : ℝ)) := by
    refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_
    · intro p hp
      have hp' := (Nat.mem_primesLE.mp hp).2
      positivity
    · intro p hp _
      have hp' := (Nat.mem_primesLE.mp hp).2
      have hge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
      exact div_le_one_of_le₀ hge1 (by positivity)
  have h2 : (∏ p ∈ S₁, (1 / (p : ℝ))) ≤
      ∏ p ∈ S₁, (1 - (polyZeroCount P p : ℝ) / (p : ℝ)) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp
      have hp' : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
      positivity
    · intro p hp
      have hpf := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      have hfp : polyZeroCount P p ≤ p - 1 :=
        polyZeroCount_le_pred_of_coprime_fixedDivisor hcop hpf.1 hpf.2.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpf.1.pos
      have hfp_real : (polyZeroCount P p : ℝ) ≤ (p : ℝ) - 1 := by
        have h1' : polyZeroCount P p + 1 ≤ p := by have := hpf.1.one_lt; omega
        have h2' : (polyZeroCount P p : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1'
        linarith
      have hdiv : (polyZeroCount P p : ℝ) / (p : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) :=
        div_le_div_of_nonneg_right hfp_real hp_pos.le
      have hid : 1 - ((p : ℝ) - 1) / (p : ℝ) = 1 / (p : ℝ) := by
        field_simp
        ring
      linarith
  exact h1.trans h2

/-- The number of distinct prime factors of $n$ that are at least $\log n$ is bounded above by
$\log n / \log \log n$ whenever $n > e$. -/
theorem card_large_primeFactors_le {n : ℕ} (hn : Real.exp 1 < (n : ℝ)) :
    ((n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)).card : ℝ) ≤
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos 1).trans hn
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp hn_pos
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) hn
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  set S₃ := n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)
  have hdvd : (∏ p ∈ S₃, p) ∣ n := by
    have hsub : S₃ ⊆ n.primeFactors := Finset.filter_subset _ _
    have h1 : (∏ p ∈ S₃, p) ∣ (∏ p ∈ n.primeFactors, p) := by
      rw [← Finset.prod_sdiff hsub]
      exact dvd_mul_left _ _
    exact h1.trans (Nat.prod_primeFactors_dvd n)
  have hprod_le : (∏ p ∈ S₃, (p : ℝ)) ≤ (n : ℝ) := by
    have hnat : (∏ p ∈ S₃, p) ≤ n := Nat.le_of_dvd hn_nat_pos hdvd
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hnat
  have hpow_le : (Real.log (n : ℝ)) ^ S₃.card ≤ (n : ℝ) := by
    calc (Real.log (n : ℝ)) ^ S₃.card
        = ∏ _p ∈ S₃, Real.log (n : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S₃, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hlog_pos.le) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      _ ≤ (n : ℝ) := hprod_le
  have hlog_pow : Real.log ((Real.log (n : ℝ)) ^ S₃.card) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (pow_pos hlog_pos S₃.card) hpow_le
  rw [Real.log_pow] at hlog_pow
  exact (le_div_iff₀ hloglog_pos).mpr hlog_pow

/-- Lower bound on the large-prime factor $\Pi_3$: for a nonconstant irreducible polynomial
$P \in \mathbb{Z}[X]$ and $n > e^{\deg P + 1}$,
$(1 - \deg P / \log n)^{\log n / \log \log n} \le \Pi_3(P, n)$. -/
theorem largePrimeProd_lower_bound {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    {n : ℕ} (hn : Real.exp ((P.natDegree : ℝ) + 1) < (n : ℝ)) :
    (1 - (P.natDegree : ℝ) / Real.log (n : ℝ)) ^
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ largePrimeProd P n := by
  have hexp1 : Real.exp 1 < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (P.natDegree : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]
    exact (Real.exp_le_exp.mpr h1).trans_lt hn
  have hlog : (P.natDegree : ℝ) + 1 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hn
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]
  have hbase_pos : 0 < 1 - (P.natDegree : ℝ) / Real.log (n : ℝ) := by
    have hlt : (P.natDegree : ℝ) / Real.log (n : ℝ) < 1 :=
      (div_lt_one hlog_pos).mpr (by linarith)
    linarith
  have hbase_le1 : 1 - (P.natDegree : ℝ) / Real.log (n : ℝ) ≤ 1 := by
    have hnn : 0 ≤ (P.natDegree : ℝ) / Real.log (n : ℝ) := by positivity
    linarith
  set S₃ := n.primeFactors.filter fun p : ℕ ↦ Real.log (n : ℝ) ≤ (p : ℝ)
  have hcard : (S₃.card : ℝ) ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    card_large_primeFactors_le hexp1
  have hrpow :
      (1 - (P.natDegree : ℝ) / Real.log (n : ℝ)) ^
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
      (1 - (P.natDegree : ℝ) / Real.log (n : ℝ)) ^ S₃.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hcard
  have hprod :
      (1 - (P.natDegree : ℝ) / Real.log (n : ℝ)) ^ S₃.card ≤ largePrimeProd P n := by
    rw [largePrimeProd_def, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun p hp ↦ ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem.1).1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hfp_le : polyZeroCount P p ≤ P.natDegree :=
      (polyZeroCount_le_polyRootCountMod P
        (map_zmod_ne_zero_of_irreducible hP hdeg p)).trans
        (polyRootCountMod_le_natDegree P)
    have hdiv1 : (polyZeroCount P p : ℝ) / (p : ℝ) ≤ (P.natDegree : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hfp_le) (Nat.cast_nonneg p)
    have hdiv2 : (P.natDegree : ℝ) / (p : ℝ) ≤ (P.natDegree : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg P.natDegree) hlog_pos hp_mem.2
    linarith
  exact hrpow.trans hprod

private lemma prod_mid_rootCount_le_midPrimeProd {P : ℤ[X]} (hP : Irreducible P)
    (hdeg : 0 < P.natDegree) (n : ℕ) :
    (∏ p ∈ (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter (fun p : ℕ ↦ P.natDegree < p),
        (1 - (polyRootCountMod P p : ℝ) / (p : ℝ))) ≤ midPrimeProd P n := by
  rw [midPrimeProd_def]
  set T₂ := (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter (fun p : ℕ ↦ P.natDegree < p)
  set S₂ := n.primeFactors.filter (fun p : ℕ ↦ P.natDegree < p ∧ (p : ℝ) < Real.log (n : ℝ))
  have hsub : S₂ ⊆ T₂ := by
    intro p hp
    simp only [S₂, T₂, Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE] at hp ⊢
    exact ⟨⟨Nat.le_floor hp.2.2.le, hp.1.1⟩, hp.2.1⟩
  have h1 :
      (∏ p ∈ T₂, (1 - (polyRootCountMod P p : ℝ) / (p : ℝ))) ≤
        ∏ p ∈ S₂, (1 - (polyRootCountMod P p : ℝ) / (p : ℝ)) := by
    refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_
    · intro p hp
      simp only [T₂, Finset.mem_filter, Nat.mem_primesLE] at hp
      have : Fact p.Prime := ⟨hp.1.2⟩
      have hg_le : polyRootCountMod P p ≤ p :=
        (polyRootCountMod_le_natDegree P).trans hp.2.le
      have hdiv : (polyRootCountMod P p : ℝ) / (p : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hp.1.2.pos)).mpr (Nat.cast_le.mpr hg_le)
      linarith
    · intro p _ _
      have hnn : 0 ≤ (polyRootCountMod P p : ℝ) / (p : ℝ) := by positivity
      linarith
  have h2 :
      (∏ p ∈ S₂, (1 - (polyRootCountMod P p : ℝ) / (p : ℝ))) ≤
        ∏ p ∈ S₂, (1 - (polyZeroCount P p : ℝ) / (p : ℝ)) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp
      simp only [S₂, Finset.mem_filter, Nat.mem_primeFactors] at hp
      have : Fact p.Prime := ⟨hp.1.1⟩
      have hg_le : polyRootCountMod P p ≤ p :=
        (polyRootCountMod_le_natDegree P).trans hp.2.1.le
      have hdiv : (polyRootCountMod P p : ℝ) / (p : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hp.1.1.pos)).mpr (Nat.cast_le.mpr hg_le)
      linarith
    · intro p hp
      simp only [S₂, Finset.mem_filter, Nat.mem_primeFactors] at hp
      have : Fact p.Prime := ⟨hp.1.1⟩
      have hle := polyZeroCount_le_polyRootCountMod P
        (map_zmod_ne_zero_of_irreducible hP hdeg p)
      have hdiv : (polyZeroCount P p : ℝ) / (p : ℝ) ≤
          (polyRootCountMod P p : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg p)
      linarith
  exact h1.trans h2

/-- Lower bound on the medium-prime factor $\Pi_2$ by the stratified product $\Pi_2'$ over
root-count classes $P_k$ ($1 \le k \le \deg P$). -/
theorem midPrimeProd_ge_pi2Prime {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 P.natDegree,
      ∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊,
        (primeSetWithRootCount P k).mulIndicator
          (fun p : ℕ ↦ 1 - (k : ℝ) / (p : ℝ)) p) ≤ midPrimeProd P n := by
  have heq :
      (∏ k ∈ Finset.Icc 1 P.natDegree,
        ∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊,
          (primeSetWithRootCount P k).mulIndicator
            (fun p : ℕ ↦ 1 - (k : ℝ) / (p : ℝ)) p) =
        ∏ p ∈ (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter (fun p : ℕ ↦ P.natDegree < p),
          (1 - (polyRootCountMod P p : ℝ) / (p : ℝ)) := by
    rw [Finset.prod_comm, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hp_prime⟩
    by_cases hdp : P.natDegree < p
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdp h)]
      by_cases hg0 : polyRootCountMod P p = 0
      · rw [hg0, Nat.cast_zero, zero_div, sub_zero]
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hnot : p ∉ primeSetWithRootCount P k := fun hmem ↦ by
          have hkg := (mem_primeSetWithRootCount_iff.mp hmem).2.2
          omega
        exact Set.mulIndicator_of_notMem hnot _
      · have hg_mem : polyRootCountMod P p ∈ Finset.Icc 1 P.natDegree :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hg0, polyRootCountMod_le_natDegree P⟩
        rw [Finset.prod_eq_single (polyRootCountMod P p)]
        · have hmem : p ∈ primeSetWithRootCount P (polyRootCountMod P p) :=
            mem_primeSetWithRootCount_iff.mpr ⟨hp_prime, hdp, rfl⟩
          exact Set.mulIndicator_of_mem hmem _
        · intro k _ hkne
          have hnot : p ∉ primeSetWithRootCount P k := fun hmem ↦
            hkne (mem_primeSetWithRootCount_iff.mp hmem).2.2.symm
          exact Set.mulIndicator_of_notMem hnot _
        · intro hnot
          exact absurd hg_mem hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdp)]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hnot : p ∉ primeSetWithRootCount P k := fun hmem ↦
        hdp (mem_primeSetWithRootCount_iff.mp hmem).2.1
      exact Set.mulIndicator_of_notMem hnot _
  rw [heq]
  exact prod_mid_rootCount_le_midPrimeProd hP hdeg n

/-- Filtered-finset form of `midPrimeProd_ge_pi2Prime` when membership in
`primeSetWithRootCount P k` is decidable. -/
theorem midPrimeProd_ge_pi2Prime_filter {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (n : ℕ) [∀ k, DecidablePred (· ∈ primeSetWithRootCount P k)] :
    (∏ k ∈ Finset.Icc 1 P.natDegree,
      ∏ p ∈ (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter
          (fun p : ℕ ↦ P.natDegree < p ∧ p ∈ primeSetWithRootCount P k),
        (1 - (k : ℝ) / (p : ℝ))) ≤ midPrimeProd P n := by
  have heq :
      (∏ k ∈ Finset.Icc 1 P.natDegree,
        ∏ p ∈ (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter
            (fun p : ℕ ↦ P.natDegree < p ∧ p ∈ primeSetWithRootCount P k),
          (1 - (k : ℝ) / (p : ℝ))) =
        ∏ k ∈ Finset.Icc 1 P.natDegree,
          ∏ p ∈ Nat.primesLE ⌊Real.log (n : ℝ)⌋₊,
            (primeSetWithRootCount P k).mulIndicator
              (fun p : ℕ ↦ 1 - (k : ℝ) / (p : ℝ)) p := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hmem : p ∈ primeSetWithRootCount P k
    · have hdp : P.natDegree < p := (mem_primeSetWithRootCount_iff.mp hmem).2.1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hdp, hmem⟩ h), Set.mulIndicator_of_mem hmem]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hmem), Set.mulIndicator_of_notMem hmem]
  rw [heq]
  exact midPrimeProd_ge_pi2Prime hP hdeg n

/-- Direct lower bound on $\Pi_2$ via the generalized Mertens product
`EulerProduct.mertensGenProd (P.natDegree : ℝ) (Real.log n)`, using the uniform bound
$f_P(p) \le \deg P$. -/
theorem midPrimeProd_ge_mertensGenProd {P : ℤ[X]} (hP : Irreducible P) (hdeg : 0 < P.natDegree)
    (n : ℕ) :
    EulerProduct.mertensGenProd (P.natDegree : ℝ) (Real.log (n : ℝ)) ≤ midPrimeProd P n := by
  rw [EulerProduct.mertensGenProd_apply]
  have hset :
      (Finset.Icc 1 ⌊Real.log (n : ℝ)⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (P.natDegree : ℝ) < (p : ℝ)) =
        (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter (fun p : ℕ ↦ P.natDegree < p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, Nat.cast_lt]
    constructor
    · rintro ⟨⟨_, hle⟩, hp, hdp⟩
      exact ⟨⟨hle, hp⟩, hdp⟩
    · rintro ⟨⟨hle, hp⟩, hdp⟩
      exact ⟨⟨hp.one_lt.le, hle⟩, hp, hdp⟩
  rw [hset]
  have h1 :
      (∏ p ∈ (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter (fun p : ℕ ↦ P.natDegree < p),
          (1 - (P.natDegree : ℝ) / (p : ℝ))) ≤
        ∏ p ∈ (Nat.primesLE ⌊Real.log (n : ℝ)⌋₊).filter (fun p : ℕ ↦ P.natDegree < p),
          (1 - (polyRootCountMod P p : ℝ) / (p : ℝ)) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
      have hdiv : (P.natDegree : ℝ) / (p : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr hp.1.2.pos)).mpr (Nat.cast_le.mpr hp.2.le)
      linarith
    · intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
      have : Fact p.Prime := ⟨hp.1.2⟩
      have hle := polyRootCountMod_le_natDegree P (p := p)
      have hdiv : (polyRootCountMod P p : ℝ) / (p : ℝ) ≤ (P.natDegree : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg p)
      linarith
  exact h1.trans (prod_mid_rootCount_le_midPrimeProd hP hdeg n)

end ThreeWaySplitting

end Papers.arxiv_2211_10644
