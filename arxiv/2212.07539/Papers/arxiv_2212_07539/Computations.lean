module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "On the Irreducibility of
   the Krawtchouck Polynomials", arXiv:2212.07539, https://arxiv.org/abs/2212.07539. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.JordanCriterion
public import PaperLib.FieldTheory.GaloisGroups.NonMonicReduction
public import Papers.arxiv_2212_07539.NewtonPolygon
public import Papers.arxiv_2212_07539.Parity

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.IrreducibleRing
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Galois Groups and Computations for Binary Krawtchouk Polynomials

This module formalizes Section 4 (lines 561–615) of John Cullinan's paper on binary Krawtchouk
polynomials: Jordan's Newton polygon criterion, the explicit degree-10 underlying polynomial
`K_{10}^{(0, 20)}(x)` with its exact discriminant factorization, prime count, irreducibility,
full symmetric Galois group `S_{10}`, and the `2`-adic Newton polygon of `K_{20}^{(20)}(x)`, all
proved under standard Lean axioms.

## Main declarations

* `cullinanNewtonSlopes_eq_map_neg_padicRatValuation`, `prime_dvd_newtonIndex_iff_cullinan`:
  equivalence between the reflected slopes `cullinanNewtonSlopes p f` and the prime divisors of
  the Newton index `f.newtonIndex`.
* `jordans_criterion`, `jordans_criterion_surjective_galActionHom`,
  `jordansCriterionGalMulEquiv`: Jordan's Newton polygon criterion and its discriminant
  consequence for `S_n`.
* `underlyingKrawtchoukInt10`, `underlyingKrawtchoukInt10_def`,
  `scale_mul_underlyingKrawtchouk_10_eq`, `isPrimitive_underlyingKrawtchoukInt10`: the cleared-
  denominator primitive integral form of `K_{10}^{(0, 20)}(x)`.
* `discr_underlyingKrawtchoukInt10`, `not_isSquare_discr_underlyingKrawtchoukInt10`,
  `not_isSquare_discr_underlyingKrawtchouk_10`: exact discriminant factorization and non-square
  discriminant of `K_{10}^{(0, 20)}(x)`.
* `card_primes_Ioo_7_2857`: the `410` primes in the interval `7 < p < 2857`.
* `irreducible_underlyingKrawtchoukInt10`, `irreducible_underlyingKrawtchouk_10`,
  `factorDegrees_underlyingKrawtchoukInt10_47`,
  `alternatingGroup_le_range_galActionHom_underlyingKrawtchouk_10`,
  `surjective_galActionHom_underlyingKrawtchouk_10`, `galMulEquivUnderlyingKrawtchouk10`:
  irreducibility and full symmetric Galois group `Gal_ℚ(K_{10}^{(0, 20)}) ≃* S_{10}`.
* `isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_20`,
  `cullinanNewtonSlopes_binaryKrawtchouk_20`: the `2`-adic Newton polygon of `K_{20}^{(20)}(x)`.

## Source correspondence

Formalizes Section 4 (lines 561–615) of John Cullinan, *"On the Irreducibility of the Krawtchouck
Polynomials"* (`arXiv:2212.07539v1`, `main.tex`):
* Theorem `4.0.1` (lines 563–569): `prime_dvd_newtonIndex_iff_cullinan`, `jordans_criterion`,
  `jordans_criterion_surjective_galActionHom`, `jordansCriterionGalMulEquiv`.
* Example `4.0.2` (lines 601–608): `underlyingKrawtchoukInt10`,
  `scale_mul_underlyingKrawtchouk_10_eq`, `discr_underlyingKrawtchoukInt10`,
  `card_primes_Ioo_7_2857`, `irreducible_underlyingKrawtchouk_10`,
  `surjective_galActionHom_underlyingKrawtchouk_10`, `galMulEquivUnderlyingKrawtchouk10`.
* Lines 610–614 (`K_{20}^{(20)}(x)` `2`-adic Newton polygon):
  `isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_20`,
  `cullinanNewtonSlopes_binaryKrawtchouk_20`.
-/

public section

namespace Papers.arxiv_2212_07539

open Finset Polynomial TauCeti

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ
attribute [local instance] TauCeti.moduleNNRat

/-! ### Part 1: Reflected Newton Slopes, Newton Index, and Jordan's Criterion -/

private theorem padicAddValuation_eq_padicRatValuation (p : ℕ) [Fact p.Prime] :
    padicAddValuation p = Polynomial.padicRatValuation p := by
  ext q; rw [padicAddValuation_apply, Polynomial.padicRatValuation_ratCast]

/-- The reflected Newton slopes `cullinanNewtonSlopes p f` are the negations of the standard
`p`-adic Newton slopes `f.newtonSlopes (Polynomial.padicRatValuation p)`. -/
theorem cullinanNewtonSlopes_eq_map_neg_padicRatValuation (p : ℕ) [Fact p.Prime] (f : ℚ[X]) :
    cullinanNewtonSlopes p f =
      (f.newtonSlopes (Polynomial.padicRatValuation p)).map Neg.neg := by
  rw [cullinanNewtonSlopes_eq_map_neg, padicAddValuation_eq_padicRatValuation]

/-- A prime `ℓ` divides the Newton index `f.newtonIndex` if and only if some prime `p` yields a
reflected `p`-adic Newton slope `q : ℚ` in `cullinanNewtonSlopes p f` with `ℓ ∣ q.den`. -/
theorem prime_dvd_newtonIndex_iff_cullinan {f : ℚ[X]} {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ℓ ∣ f.newtonIndex ↔
      ∃ (p : ℕ) (_ : Fact p.Prime) (q : ℚ),
        (q : ℝ) ∈ cullinanNewtonSlopes p f ∧ ℓ ∣ q.den := by
  rw [Polynomial.prime_dvd_newtonIndex_iff hℓ]
  constructor
  · rintro ⟨p, hp, q, hq, hdvd⟩
    refine ⟨p, hp, -q, ?_, by simpa [Rat.neg_den] using hdvd⟩
    rw [cullinanNewtonSlopes_eq_map_neg_padicRatValuation]
    exact Multiset.mem_map.mpr ⟨(q : ℝ), hq, by simp⟩
  · rintro ⟨p, hp, q, hq, hdvd⟩
    rw [cullinanNewtonSlopes_eq_map_neg_padicRatValuation] at hq
    obtain ⟨s, hs, hsq⟩ := Multiset.mem_map.mp hq
    refine ⟨p, hp, -q, ?_, by simpa [Rat.neg_den] using hdvd⟩
    exact (show s = ((-q : ℚ) : ℝ) by push_cast; linarith) ▸ hs

/-- **Jordan's Criterion.** If `f ∈ ℚ[X]` is irreducible of degree `n ≥ 8` and its Newton index
`f.newtonIndex` has a prime divisor `ℓ` in the Jordan range `n / 2 < ℓ < n - 2`, then the Galois
group of `f` over `ℚ` contains the alternating group on the complex roots of `f`. -/
theorem jordans_criterion {f : ℚ[X]} (hirr : Irreducible f) (hdeg : 8 ≤ f.natDegree)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ f.newtonIndex)
    (hlo : (f.natDegree : ℚ) / 2 < (ℓ : ℚ)) (hhi : ℓ < f.natDegree - 2) :
    alternatingGroup (f.rootSet ℂ) ≤ (Polynomial.Gal.galActionHom f ℂ).range := by
  have hlt : f.natDegree < 2 * ℓ := by exact_mod_cast (show (f.natDegree : ℚ) < 2 * ℓ by linarith)
  exact Polynomial.Gal.alternatingGroup_le_range_galActionHom_of_prime_dvd_newtonIndex
    hirr hℓ hlt (by omega) hdvd

/-- **Discriminant corollary of Jordan's Criterion.** Under the hypotheses of `jordans_criterion`,
if `f.discr` is not a square in `ℚ`, then `Gal(f/ℚ)` acts as the full symmetric group on the
complex roots of `f`. -/
theorem jordans_criterion_surjective_galActionHom {f : ℚ[X]} (hirr : Irreducible f)
    (hdeg : 8 ≤ f.natDegree) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ f.newtonIndex)
    (hlo : (f.natDegree : ℚ) / 2 < (ℓ : ℚ)) (hhi : ℓ < f.natDegree - 2)
    (hnsq : ¬ IsSquare f.discr) :
    Function.Surjective (Polynomial.Gal.galActionHom f ℂ) := by
  have hlt : f.natDegree < 2 * ℓ := by exact_mod_cast (show (f.natDegree : ℚ) < 2 * ℓ by linarith)
  exact Polynomial.Gal.surjective_galActionHom_of_prime_dvd_newtonIndex_of_not_isSquare_discr
    hirr hℓ hlt (by omega) hdvd hnsq

/-- **Group isomorphism form of Jordan's Criterion for `S_n`.** Under the hypotheses of
`jordans_criterion_surjective_galActionHom`, `f.Gal ≃* Equiv.Perm (f.rootSet ℂ)`. -/
noncomputable def jordansCriterionGalMulEquiv {f : ℚ[X]} (hirr : Irreducible f)
    (hdeg : 8 ≤ f.natDegree) {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ f.newtonIndex)
    (hlo : (f.natDegree : ℚ) / 2 < (ℓ : ℚ)) (hhi : ℓ < f.natDegree - 2)
    (hnsq : ¬ IsSquare f.discr) :
    f.Gal ≃* Equiv.Perm (f.rootSet ℂ) :=
  MulEquiv.ofBijective (Polynomial.Gal.galActionHom f ℂ)
    ⟨Polynomial.Gal.galActionHom_injective f ℂ,
      jordans_criterion_surjective_galActionHom hirr hdeg hℓ hdvd hlo hhi hnsq⟩

/-! ### Part 2: Computable List-Polynomial Arithmetic for Kernel Certificates -/

private noncomputable def listToPoly {R : Type*} [CommRing R] : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * listToPoly cs

private def lAdd {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: lAdd as bs

private def lSub {R : Type*} [Neg R] [Sub R] : List R → List R → List R
  | [], b => b.map (-·)
  | a, [] => a
  | a :: as, b :: bs => (a - b) :: lSub as bs

private def lScale {R : Type*} [Mul R] (s : R) : List R → List R
  | [] => []
  | a :: as => (s * a) :: lScale s as

private def lMul {R : Type*} [CommRing R] : List R → List R → List R
  | [], _ => []
  | a :: as, b => lAdd (lScale a b) (0 :: lMul as b)

private def lTrim {R : Type*} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | c :: cs => match lTrim cs with | [] => if c = 0 then [] else [c] | cs' => c :: cs'

private theorem listToPoly_lAdd {R : Type*} [CommRing R] :
    ∀ a b : List R, listToPoly (lAdd a b) = listToPoly a + listToPoly b
  | [], b => by simp [lAdd, listToPoly]
  | a :: as, [] => by simp [lAdd, listToPoly]
  | a :: as, b :: bs => by simp only [lAdd, listToPoly, listToPoly_lAdd as bs, map_add]; ring

private theorem listToPoly_map_neg {R : Type*} [CommRing R] :
    ∀ b : List R, listToPoly (b.map (-·)) = -listToPoly b
  | [] => by simp [listToPoly]
  | b :: bs => by simp only [List.map_cons, listToPoly, listToPoly_map_neg bs, map_neg]; ring

private theorem listToPoly_lSub {R : Type*} [CommRing R] :
    ∀ a b : List R, listToPoly (lSub a b) = listToPoly a - listToPoly b
  | [], b => by simp [lSub, listToPoly, listToPoly_map_neg]
  | a :: as, [] => by simp [lSub, listToPoly]
  | a :: as, b :: bs => by simp only [lSub, listToPoly, listToPoly_lSub as bs, map_sub]; ring

private theorem listToPoly_lScale {R : Type*} [CommRing R] (s : R) :
    ∀ a : List R, listToPoly (lScale s a) = C s * listToPoly a
  | [] => by simp [lScale, listToPoly]
  | a :: as => by simp only [lScale, listToPoly, listToPoly_lScale s as, map_mul]; ring

private theorem listToPoly_lMul {R : Type*} [CommRing R] :
    ∀ a b : List R, listToPoly (lMul a b) = listToPoly a * listToPoly b
  | [], b => by simp [lMul, listToPoly]
  | a :: as, b => by
      simp only [lMul, listToPoly_lAdd, listToPoly_lScale, listToPoly, listToPoly_lMul as b,
        map_zero, zero_add]
      ring

private theorem listToPoly_lTrim {R : Type*} [CommRing R] [DecidableEq R] :
    ∀ a : List R, listToPoly (lTrim a) = listToPoly a
  | [] => rfl
  | c :: cs => by
      have ih := listToPoly_lTrim cs
      dsimp only [lTrim]
      cases h : lTrim cs with
      | nil =>
        rw [h, listToPoly] at ih
        split_ifs with hc
        · rw [hc, listToPoly, listToPoly, ← ih, map_zero, mul_zero, add_zero]
        · rw [listToPoly, listToPoly, listToPoly, ← ih]
      | cons d ds => rw [h] at ih; exact congrArg (C c + X * ·) ih

private theorem lTrim_eq_self_of_getLastD_ne_zero {R : Type*} [Zero R] [DecidableEq R] :
    ∀ (l : List R), l ≠ [] → l.getLastD 0 ≠ 0 → lTrim l = l
  | [], h, _ => absurd rfl h
  | [c], _, hl => by
      have hc : c ≠ 0 := hl
      change (match lTrim ([] : List R) with | [] => if c = 0 then [] else [c] | cs' => c :: cs') =
        [c]
      simp [lTrim, hc]
  | c :: d :: ds, _, hl => by
      have ih := lTrim_eq_self_of_getLastD_ne_zero (d :: ds) (List.cons_ne_nil _ _)
        (by simpa using hl)
      rw [show lTrim (c :: d :: ds) = match lTrim (d :: ds) with
        | [] => if c = 0 then [] else [c] | cs' => c :: cs' from rfl, ih]

private theorem coeff_listToPoly_of_ge {R : Type*} [CommRing R] :
    ∀ (a : List R) (k : ℕ), a.length ≤ k → (listToPoly a).coeff k = 0
  | [], _, _ => by simp [listToPoly]
  | _ :: _, 0, hk => by simp at hk
  | _ :: cs, k + 1, hk => by
      rw [listToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      exact coeff_listToPoly_of_ge cs k (Nat.le_of_succ_le_succ hk)

private theorem natDegree_listToPoly_le {R : Type*} [CommRing R] (a : List R) :
    (listToPoly a).natDegree ≤ a.length - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_listToPoly_of_ge a k ?_
  cases a with | nil => simp | cons _ _ => simp at hk ⊢; omega

private theorem listToPoly_getLastD_eq_coeff {R : Type*} [CommRing R] :
    ∀ (a : List R), a ≠ [] → (listToPoly a).coeff (a.length - 1) = a.getLastD 0
  | [], h => absurd rfl h
  | [c], _ => by simp [listToPoly]
  | c :: d :: ds, _ => by
      have ih := listToPoly_getLastD_eq_coeff (d :: ds) (List.cons_ne_nil _ _)
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [listToPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]; simpa using ih

private theorem listToPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ a : List R, (listToPoly a).map φ = listToPoly (a.map φ)
  | [] => by simp [listToPoly]
  | c :: cs => by
      simp only [List.map_cons, listToPoly, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_X, listToPoly_map φ cs]

private theorem listToPoly_replicate_append {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (b : List R), listToPoly (List.replicate k 0 ++ b) = X ^ k * listToPoly b
  | 0, b => by simp
  | k + 1, b => by
      simp only [List.replicate_succ, List.cons_append, listToPoly, map_zero, zero_add,
        listToPoly_replicate_append k b, pow_succ']; ring

/-! #### Computable pseudo-remainder resultant over `ℤ` -/

private def lGcdInt : List ℤ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (lGcdInt xs)

private theorem lGcdInt_dvd_mem : ∀ (a : List ℤ) {x : ℤ}, x ∈ a → ((lGcdInt a : ℤ) ∣ x)
  | [], _, hx => by cases hx
  | _ :: ys, _, hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      · exact (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans
          (lGcdInt_dvd_mem ys hmem)

private theorem lScale_div_lGcdInt (g : ℤ) :
    ∀ (a : List ℤ), (∀ x ∈ a, g ∣ x) → lScale g (a.map (· / g)) = a
  | [], _ => rfl
  | x :: xs, hdvd => by
      simp only [List.map_cons, lScale, List.cons.injEq]
      exact ⟨Int.mul_ediv_cancel' (hdvd x (List.mem_cons_self ..)),
        lScale_div_lGcdInt g xs fun y hy ↦ hdvd y (List.mem_cons_of_mem _ hy)⟩

private def prsResAux : ℕ → List ℤ → List ℤ → ℤ × ℤ
  | 0, _, _ => (0, 0)
  | fuel + 1, a, b =>
    let a := lTrim a
    let b := lTrim b
    if a.length = 0 then (0, 1)
    else if b.length = 0 then (0, 1)
    else
      let m := a.length - 1
      let n := b.length - 1
      if n = 0 then (b.getLastD 0 ^ m, 1)
      else if m < n then
        let (num, den) := prsResAux fuel b a
        ((-1 : ℤ) ^ (m * n) * num, den)
      else
        let lcA := a.getLastD 0
        let lcB := b.getLastD 0
        let a1 := lTrim (lSub (lScale lcB a) (lScale lcA (List.replicate (m - n) 0 ++ b)))
        if a1.length = 0 then (0, 1)
        else
          let g : ℤ := (lGcdInt a1 : ℤ)
          let a2 := a1.map (· / g)
          let d := a2.length - 1
          if d < m then
            let (num, den) := prsResAux fuel a2 b
            let num' := (-1 : ℤ) ^ (n * (m - d)) * lcB ^ (m - d) * g ^ n * num
            let den' := den * lcB ^ n
            let c : ℤ := (Int.gcd num' den' : ℤ)
            if c = 0 then (num', den') else (num' / c, den' / c)
          else (0, 0)

private theorem lTrim_getLastD_ne_zero : ∀ (l : List ℤ), lTrim l ≠ [] → (lTrim l).getLastD 0 ≠ 0
  | [], h => absurd rfl h
  | c :: cs, h => by
      dsimp only [lTrim] at h ⊢
      cases hcs : lTrim cs with
      | nil =>
        simp only [hcs] at h ⊢
        split_ifs at h ⊢ with hc
        · exact absurd rfl h
        · simpa using hc
      | cons e es =>
        have := lTrim_getLastD_ne_zero cs (by rw [hcs]; exact List.cons_ne_nil _ _)
        simpa [hcs] using this

private theorem lScale_getLastD (g : ℤ) :
    ∀ (l : List ℤ), l ≠ [] → (lScale g l).getLastD 0 = g * l.getLastD 0
  | [], h => absurd rfl h
  | [_], _ => by simp [lScale]
  | _ :: y :: ys, _ => by
      have := lScale_getLastD g (y :: ys) (List.cons_ne_nil _ _)
      simpa [lScale] using this

private theorem prsResAux_spec :
    ∀ (fuel : ℕ) (a b : List ℤ),
      a ≠ [] → b ≠ [] → a.getLastD 0 ≠ 0 → b.getLastD 0 ≠ 0 →
      let res := prsResAux fuel a b
      res.2 ≠ 0 →
        res.2 * (listToPoly a).resultant (listToPoly b) (a.length - 1) (b.length - 1) = res.1
  | 0, _, _, _, _, _, _, hden => absurd rfl hden
  | fuel + 1, a, b, ha_ne, hb_ne, hla, hlb, hden => by
      have ha_trim : lTrim a = a := lTrim_eq_self_of_getLastD_ne_zero a ha_ne hla
      have hb_trim : lTrim b = b := lTrim_eq_self_of_getLastD_ne_zero b hb_ne hlb
      dsimp only [prsResAux] at hden ⊢; rw [ha_trim, hb_trim] at hden ⊢
      have ha_len : a.length ≠ 0 := by rwa [ne_eq, List.length_eq_zero_iff]
      have hb_len : b.length ≠ 0 := by rwa [ne_eq, List.length_eq_zero_iff]
      simp only [ha_len, hb_len, ↓reduceIte] at hden ⊢
      set m := a.length - 1; set n := b.length - 1
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte]
        have hb0 : (listToPoly b).coeff 0 = b.getLastD 0 := by
          have := listToPoly_getLastD_eq_coeff b hb_ne; rwa [show b.length - 1 = 0 from hn] at this
        rw [one_mul, Polynomial.resultant_zero_right_deg, hb0]
      · simp only [hn, ↓reduceIte] at hden ⊢
        by_cases hlt : m < n
        · simp only [hlt, ↓reduceIte] at hden ⊢
          rw [Polynomial.resultant_comm, mul_left_comm,
            prsResAux_spec fuel b a hb_ne ha_ne hlb hla hden]
        · simp only [hlt, ↓reduceIte] at hden ⊢
          set lcA := a.getLastD 0; set lcB := b.getLastD 0
          set a1 := lTrim (lSub (lScale lcB a) (lScale lcA (List.replicate (m - n) 0 ++ b)))
          have ha1_eq : C lcB * listToPoly a =
              listToPoly a1 + listToPoly b * (C lcA * X ^ (m - n)) := by
            dsimp only [a1]
            rw [listToPoly_lTrim, listToPoly_lSub, listToPoly_lScale, listToPoly_lScale,
              listToPoly_replicate_append]; ring
          have hstep : lcB ^ n * (listToPoly a).resultant (listToPoly b) m n =
              (listToPoly a1).resultant (listToPoly b) m n := by
            rw [← Polynomial.resultant_C_mul_left, ha1_eq]
            exact Polynomial.resultant_add_mul_left (listToPoly a1) (listToPoly b)
              (C lcA * X ^ (m - n)) m n
              (by have := natDegree_C_mul_X_pow_le lcA (m - n); omega)
              (natDegree_listToPoly_le b)
          by_cases ha1 : a1.length = 0
          · simp only [ha1, ↓reduceIte]
            rw [List.eq_nil_of_length_eq_zero ha1, listToPoly, Polynomial.resultant_zero_left,
              zero_pow hn, zero_mul] at hstep
            rw [one_mul]; exact (mul_eq_zero.mp hstep).resolve_left (pow_ne_zero n hlb)
          · simp only [ha1, ↓reduceIte] at hden ⊢
            set g : ℤ := (lGcdInt a1 : ℤ); set a2 := a1.map (· / g); set d := a2.length - 1
            by_cases hd : d < m
            · simp only [hd, ↓reduceIte] at hden ⊢
              have ha1_ne : a1 ≠ [] := by rwa [ne_eq, ← List.length_eq_zero_iff]
              have ha2_ne : a2 ≠ [] := by simp [a2, ha1_ne]
              have ha1_scale : lScale g a2 = a1 :=
                lScale_div_lGcdInt g a1 fun x hx ↦ lGcdInt_dvd_mem a1 hx
              have ha2_last_ne : a2.getLastD 0 ≠ 0 := fun h0 ↦ by
                have hgl := lScale_getLastD g a2 ha2_ne
                rw [ha1_scale, h0, mul_zero] at hgl
                exact lTrim_getLastD_ne_zero _ ha1_ne hgl
              have hres_add : (listToPoly a1).resultant (listToPoly b) m n =
                  (-1) ^ (n * (m - d)) * lcB ^ (m - d) * g ^ n *
                    (listToPoly a2).resultant (listToPoly b) d n := by
                have ha1_deg : (listToPoly a1).natDegree ≤ d := by
                  simpa [d, a2, List.length_map] using natDegree_listToPoly_le a1
                conv_lhs => rw [show m = d + (m - d) by omega]
                rw [Polynomial.resultant_add_left_deg (listToPoly a1) (listToPoly b) d n (m - d)
                  ha1_deg, listToPoly_getLastD_eq_coeff b hb_ne, ← ha1_scale, listToPoly_lScale,
                  Polynomial.resultant_C_mul_left]; ring
              set rsub := prsResAux fuel a2 b
              set num' := (-1 : ℤ) ^ (n * (m - d)) * lcB ^ (m - d) * g ^ n * rsub.1
              set den' := rsub.2 * lcB ^ n; set c : ℤ := (Int.gcd num' den' : ℤ)
              have hden'_ne : den' ≠ 0 := by
                by_cases hc0 : c = 0
                · simp only [hc0, ↓reduceIte] at hden; exact hden
                · simp only [hc0, ↓reduceIte] at hden
                  intro h0; rw [h0, Int.zero_ediv] at hden; exact hden rfl
              have ih := prsResAux_spec fuel a2 b ha2_ne hb_ne ha2_last_ne hlb
                (fun h0 ↦ hden'_ne (by simp [den', rsub, h0]))
              have hmain : den' * (listToPoly a).resultant (listToPoly b) m n = num' := by
                calc den' * (listToPoly a).resultant (listToPoly b) m n
                    = rsub.2 * (lcB ^ n * (listToPoly a).resultant (listToPoly b) m n) := by
                        dsimp [den']; ring
                  _ = (-1) ^ (n * (m - d)) * lcB ^ (m - d) * g ^ n *
                        (rsub.2 * (listToPoly a2).resultant (listToPoly b) d n) := by
                        rw [hstep, hres_add]; ring
                  _ = num' := by rw [ih]
              split_ifs with hc0
              · exact hmain
              · apply mul_left_cancel₀ hc0
                calc c * ((den' / c) * (listToPoly a).resultant (listToPoly b) m n)
                    = (c * (den' / c)) * (listToPoly a).resultant (listToPoly b) m n := by ring
                  _ = num' := by rw [Int.mul_ediv_cancel' (Int.gcd_dvd_right num' den'), hmain]
                  _ = c * (num' / c) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left num' den')).symm
            · simp only [hd, ↓reduceIte] at hden; exact absurd rfl hden

/-! #### Fast `List ℕ` modular polynomial Frobenius & Bezout certificates -/

private def nTrim (a : List ℕ) : List ℕ := lTrim a

private def nAdd (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (· % p)
  | a, [] => a.map (· % p)
  | a :: as, b :: bs => ((a + b) % p) :: nAdd p as bs

private def nSub (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map fun x ↦ (p - x % p) % p
  | a, [] => a.map (· % p)
  | a :: as, b :: bs => ((a + p - b % p) % p) :: nSub p as bs

private def nScale (p s : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => ((s * a) % p) :: nScale p s as

private def nMul (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, b => nAdd p (nScale p a b) (0 :: nMul p as b)

private def nModStep (p : ℕ) (a m : List ℕ) : List ℕ :=
  if m.length ≤ a.length then
    nTrim (nSub p a (nScale p (a.getLastD 0) (List.replicate (a.length - m.length) 0 ++ m)))
  else a

private def nModAux (p : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, _ => a
  | n + 1, a, m => if a.length < m.length then a else nModAux p n (nModStep p a m) m

private def nMod (p : ℕ) (a m : List ℕ) : List ℕ := nModAux p (a.length + 1) (nTrim a) m

private def nPowModAux (p : ℕ) (m : List ℕ) : ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then nMod p (nMul p acc b) m else acc
      nPowModAux p m fuel acc' (nMod p (nMul p b b) m) (e / 2)

private def nFrobStep (p : ℕ) (m h : List ℕ) : List ℕ := nPowModAux p m 6 [1] h p

private noncomputable def natListToPoly (p : ℕ) (a : List ℕ) : (ZMod p)[X] :=
  listToPoly (a.map (Nat.cast : ℕ → ZMod p))

private theorem natListToPoly_map_mod (p : ℕ) :
    ∀ a : List ℕ, natListToPoly p (a.map (· % p)) = natListToPoly p a
  | [] => rfl
  | c :: cs => by
      simp only [natListToPoly, List.map_cons, listToPoly, ZMod.natCast_mod]
      exact congrArg (C (c : ZMod p) + X * ·) (natListToPoly_map_mod p cs)

private theorem natListToPoly_nAdd (p : ℕ) :
    ∀ a b : List ℕ, natListToPoly p (nAdd p a b) = natListToPoly p a + natListToPoly p b
  | [], b => by
      rw [nAdd, natListToPoly_map_mod]
      simp [natListToPoly, listToPoly]
  | a :: as, [] => by
      change natListToPoly p ((a :: as).map (· % p)) = _
      rw [natListToPoly_map_mod]
      simp [natListToPoly, listToPoly]
  | a :: as, b :: bs => by
      have ih := natListToPoly_nAdd p as bs
      simp only [nAdd, natListToPoly, List.map_cons, listToPoly, ZMod.natCast_mod, Nat.cast_add,
        map_add] at ih ⊢
      rw [ih]; ring

private theorem natListToPoly_nSub_nil {p : ℕ} (hp : p ≠ 0) :
    ∀ b : List ℕ, natListToPoly p (b.map fun x ↦ (p - x % p) % p) = -natListToPoly p b
  | [] => by simp [natListToPoly, listToPoly]
  | b :: bs => by
      have ih := natListToPoly_nSub_nil hp bs
      simp only [natListToPoly, List.map_cons, listToPoly, ZMod.natCast_mod] at ih ⊢
      have hcast : (((p - b % p : ℕ) : ZMod p)) = -(b : ZMod p) := by
        rw [Nat.cast_sub (Nat.mod_lt b (Nat.pos_of_ne_zero hp)).le, ZMod.natCast_self,
          ZMod.natCast_mod, zero_sub]
      rw [hcast, ih, map_neg]; ring

private theorem natListToPoly_nSub {p : ℕ} (hp : p ≠ 0) :
    ∀ a b : List ℕ, natListToPoly p (nSub p a b) = natListToPoly p a - natListToPoly p b
  | [], b => by
      rw [nSub, natListToPoly_nSub_nil hp]
      simp [natListToPoly, listToPoly]
  | a :: as, [] => by
      change natListToPoly p ((a :: as).map (· % p)) = _
      rw [natListToPoly_map_mod]
      simp [natListToPoly, listToPoly]
  | a :: as, b :: bs => by
      have ih := natListToPoly_nSub hp as bs
      simp only [nSub, natListToPoly, List.map_cons, listToPoly, ZMod.natCast_mod] at ih ⊢
      have hcast : (((a + p - b % p : ℕ) : ZMod p)) = (a : ZMod p) - (b : ZMod p) := by
        rw [Nat.cast_sub (by have := (Nat.mod_lt b (Nat.pos_of_ne_zero hp)).le; omega),
          Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
      rw [hcast, ih, map_sub]; ring

private theorem natListToPoly_nScale (p s : ℕ) :
    ∀ a : List ℕ, natListToPoly p (nScale p s a) = C (s : ZMod p) * natListToPoly p a
  | [] => by simp [nScale, natListToPoly, listToPoly]
  | a :: as => by
      have ih := natListToPoly_nScale p s as
      simp only [nScale, natListToPoly, List.map_cons, listToPoly, ZMod.natCast_mod, Nat.cast_mul,
        map_mul] at ih ⊢
      rw [ih]; ring

private theorem natListToPoly_nMul (p : ℕ) :
    ∀ a b : List ℕ, natListToPoly p (nMul p a b) = natListToPoly p a * natListToPoly p b
  | [], b => by simp [nMul, natListToPoly, listToPoly]
  | a :: as, b => by
      have ih := natListToPoly_nMul p as b
      simp only [nMul, natListToPoly_nAdd, natListToPoly_nScale]
      have h0 : natListToPoly p (0 :: nMul p as b) = X * natListToPoly p (nMul p as b) := by
        simp [natListToPoly, listToPoly]
      have ha : natListToPoly p (a :: as) = C (a : ZMod p) + X * natListToPoly p as := rfl
      rw [h0, ha, ih]; ring

private theorem natListToPoly_nTrim (p : ℕ) :
    ∀ a : List ℕ, natListToPoly p (nTrim a) = natListToPoly p a
  | [] => rfl
  | c :: cs => by
      have ih := natListToPoly_nTrim p cs
      dsimp only [nTrim, lTrim] at ih ⊢
      cases h : lTrim cs with
      | nil =>
        rw [h] at ih
        split_ifs with hc
        · subst hc
          simp only [natListToPoly, List.map_nil, List.map_cons, listToPoly, Nat.cast_zero,
            map_zero] at ih ⊢
          rw [← ih, mul_zero, add_zero]
        · simp only [natListToPoly, List.map_nil, List.map_cons, listToPoly] at ih ⊢
          rw [← ih]
      | cons d ds =>
        rw [h] at ih
        simp only [natListToPoly, List.map_cons, listToPoly] at ih ⊢
        rw [ih]

private theorem natListToPoly_replicate_append (p : ℕ) :
    ∀ (k : ℕ) (b : List ℕ),
      natListToPoly p (List.replicate k 0 ++ b) = X ^ k * natListToPoly p b
  | 0, b => by simp
  | k + 1, b => by
      have hstep : natListToPoly p (List.replicate (k + 1) 0 ++ b) =
          X * natListToPoly p (List.replicate k 0 ++ b) := by
        simp [List.replicate_succ, natListToPoly, listToPoly]
      rw [hstep, natListToPoly_replicate_append p k b, pow_succ']; ring

private theorem natListToPoly_nMod_dvd {p : ℕ} (hp : p ≠ 0) (a m : List ℕ) :
    natListToPoly p m ∣ natListToPoly p a - natListToPoly p (nMod p a m) := by
  have hstep : ∀ x : List ℕ,
      natListToPoly p m ∣ natListToPoly p x - natListToPoly p (nModStep p x m) := by
    intro x; dsimp only [nModStep]; split_ifs
    · refine ⟨C (x.getLastD 0 : ZMod p) * X ^ (x.length - m.length), ?_⟩
      rw [natListToPoly_nTrim, natListToPoly_nSub hp, natListToPoly_nScale,
        natListToPoly_replicate_append]; ring
    · simp
  have haux : ∀ (n : ℕ) (x : List ℕ),
      natListToPoly p m ∣ natListToPoly p x - natListToPoly p (nModAux p n x m) := by
    intro n; induction n with
    | zero => intro x; simp [nModAux]
    | succ n ih =>
      intro x; dsimp only [nModAux]; split_ifs
      · simp
      · have hsum := dvd_add (hstep x) (ih (nModStep p x m)); rwa [sub_add_sub_cancel] at hsum
  simpa [nMod, natListToPoly_nTrim] using haux (a.length + 1) (nTrim a)

private theorem natListToPoly_nPowModAux_dvd {p : ℕ} (hp : p ≠ 0) (m : List ℕ) :
    ∀ (fuel : ℕ) (acc b : List ℕ) (e : ℕ), e < 2 ^ fuel →
      natListToPoly p m ∣
        natListToPoly p acc * (natListToPoly p b) ^ e -
          natListToPoly p (nPowModAux p m fuel acc b e)
  | 0, acc, b, e, he => by
      have he0 : e = 0 := by omega
      subst he0; simp [nPowModAux]
  | fuel + 1, acc, b, e, he => by
      dsimp only [nPowModAux]
      by_cases he0 : e = 0
      · subst he0; simp
      · simp only [he0, ↓reduceIte]
        set acc' := if e % 2 = 1 then nMod p (nMul p acc b) m else acc
        set b' := nMod p (nMul p b b) m
        have ih := natListToPoly_nPowModAux_dvd hp m fuel acc' b' (e / 2)
          (by rw [pow_succ] at he; omega)
        have hbmod : natListToPoly p m ∣
            natListToPoly p b * natListToPoly p b - natListToPoly p b' := by
          simpa [b', natListToPoly_nMul] using natListToPoly_nMod_dvd hp (nMul p b b) m
        have hbpow : natListToPoly p m ∣
            (natListToPoly p b * natListToPoly p b) ^ (e / 2) - (natListToPoly p b') ^ (e / 2) :=
          hbmod.trans (sub_dvd_pow_sub_pow _ _ (e / 2))
        have hacc : natListToPoly p m ∣
            natListToPoly p acc * (natListToPoly p b) ^ (e % 2) - natListToPoly p acc' := by
          rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
          · simp [acc', h0]
          · simp only [acc', h1, ↓reduceIte, pow_one]
            simpa [natListToPoly_nMul] using natListToPoly_nMod_dvd hp (nMul p acc b) m
        have hsplit : (natListToPoly p b) ^ e =
            (natListToPoly p b) ^ (e % 2) * (natListToPoly p b * natListToPoly p b) ^ (e / 2) := by
          rw [← sq, ← pow_mul, ← pow_add, show e % 2 + 2 * (e / 2) = e by omega]
        have hcomb : natListToPoly p m ∣
            natListToPoly p acc * (natListToPoly p b) ^ e -
              natListToPoly p acc' * (natListToPoly p b') ^ (e / 2) := by
          rw [hsplit]
          have hsum := dvd_add
            (dvd_mul_of_dvd_left hacc ((natListToPoly p b * natListToPoly p b) ^ (e / 2)))
            (dvd_mul_of_dvd_right hbpow (natListToPoly p acc'))
          convert hsum using 1; ring
        have htot := dvd_add hcomb ih; rwa [sub_add_sub_cancel] at htot

private theorem nfrob_step_trans {p : ℕ} [hp_prime : Fact p.Prime] (hp : p < 2 ^ 6)
    (m h h' : List ℕ) {d : ℕ}
    (hd : natListToPoly p m ∣ X ^ (p ^ d) - natListToPoly p h)
    (hstep : nFrobStep p m h = h') :
    natListToPoly p m ∣ X ^ (p ^ (d + 1)) - natListToPoly p h' := by
  have hpow : natListToPoly p m ∣ (X ^ (p ^ d)) ^ p - (natListToPoly p h) ^ p :=
    hd.trans (sub_dvd_pow_sub_pow _ _ p)
  have hs := natListToPoly_nPowModAux_dvd hp_prime.out.ne_zero m 6 [1] h p hp
  change natListToPoly p m ∣ natListToPoly p [1] * (natListToPoly p h) ^ p -
    natListToPoly p (nFrobStep p m h) at hs
  have h1 : natListToPoly p [1] = 1 := by simp [natListToPoly, listToPoly]
  rw [hstep, h1, one_mul] at hs
  have hsum := dvd_add hpow hs
  rw [← pow_mul, ← pow_succ] at hsum; rwa [sub_add_sub_cancel] at hsum

private theorem irreducible_of_nfrob_bezout {p : ℕ} [hp_prime : Fact p.Prime]
    (m : List ℕ) (hm_deg : 2 ≤ (natListToPoly p m).natDegree)
    (hcop : ∀ d : ℕ, 1 ≤ d → 2 * d ≤ (natListToPoly p m).natDegree →
      ∃ (r u v : List ℕ),
        (natListToPoly p m ∣ X ^ (p ^ d) - natListToPoly p r) ∧
        nTrim (nAdd p (nMul p u m) (nMul p v (nSub p r [0, 1]))) = [1]) :
    Irreducible (natListToPoly p m) := by
  set f := natListToPoly p m
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hm_deg
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff]; refine ⟨hf_nu, fun a b hab ↦ ?_⟩
  by_contra hboth; push Not at hboth; obtain ⟨ha_nu, hb_nu⟩ := hboth
  have ha_ne : a ≠ 0 := fun h0 ↦ hf_ne (by simp [hab, h0])
  have hb_ne : b ≠ 0 := fun h0 ↦ hf_ne (by simp [hab, h0])
  have hsum_deg : f.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha_ne hb_ne]
  have hex : ∃ g : (ZMod p)[X], Irreducible g ∧ g ∣ f ∧ 2 * g.natDegree ≤ f.natDegree := by
    by_cases hle : a.natDegree ≤ b.natDegree
    · obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor ha_nu ha_ne
      exact ⟨g, hg_irr, hg_dvd.trans ⟨b, hab⟩,
        by have := Polynomial.natDegree_le_of_dvd hg_dvd ha_ne; omega⟩
    · obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hb_nu hb_ne
      exact ⟨g, hg_irr, hg_dvd.trans ⟨a, by rw [mul_comm]; exact hab⟩,
        by have := Polynomial.natDegree_le_of_dvd hg_dvd hb_ne; omega⟩
  obtain ⟨g, hg_irr, hg_dvd_f, hg_deg_le⟩ := hex
  set d := g.natDegree
  obtain ⟨r, u, v, hr_dvd, huv⟩ := hcop d hg_irr.natDegree_pos hg_deg_le
  have hbez : natListToPoly p u * f + natListToPoly p v * (natListToPoly p r - X) = 1 := by
    have h1 := congrArg (natListToPoly p) huv
    rw [natListToPoly_nTrim, natListToPoly_nAdd, natListToPoly_nMul, natListToPoly_nMul,
      natListToPoly_nSub hp_prime.out.ne_zero] at h1
    simpa [f, natListToPoly, listToPoly] using h1
  have hg_dvd_xpow : g ∣ X ^ (p ^ d) - X := by
    have hdvd := (hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp dvd_rfl
    rwa [Nat.card_zmod p] at hdvd
  have hg_dvd_rem : g ∣ natListToPoly p r - X := by
    have hsub := dvd_sub hg_dvd_xpow (hg_dvd_f.trans hr_dvd); convert hsub using 1; ring
  have hg_dvd_one : g ∣ 1 := by
    rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_f _) (dvd_mul_of_dvd_right hg_dvd_rem _)
  exact hg_irr.not_isUnit (isUnit_of_dvd_one hg_dvd_one)

/-! ### Part 3: Example 4.0.2 (`K_{10}^{(0, 20)}(x)`, Discriminant, and `Gal ≃ S_{10}`) -/

private def k10Coeffs : List ℤ :=
  [9280784638125, -35608323686400, 21238944804864, -4658872206080, 494579811904,
   -28863254160, 985068604, -20051840, 238374, -1520, 4]

private def dk10Coeffs : List ℤ :=
  [-35608323686400, 42477889609728, -13976616618240, 1978319247616, -144316270800,
   5910411624, -140362880, 1906992, -13680, 40]

/-- The cleared-denominator primitive integral polynomial associated to `K_{10}^{(0, 20)}(x)`,
obtained by scaling `underlyingKrawtchouk 10 0 (20 : ℚ)` by `20! / 2^18 = 9280784638125`. -/
noncomputable def underlyingKrawtchoukInt10 : ℤ[X] := listToPoly k10Coeffs

/-- Definitional expansion of `underlyingKrawtchoukInt10`. -/
theorem underlyingKrawtchoukInt10_def :
    underlyingKrawtchoukInt10 =
      C 4 * X ^ 10 + C (-1520) * X ^ 9 + C 238374 * X ^ 8 + C (-20051840) * X ^ 7 +
      C 985068604 * X ^ 6 + C (-28863254160) * X ^ 5 + C 494579811904 * X ^ 4 +
      C (-4658872206080) * X ^ 3 + C 21238944804864 * X ^ 2 + C (-35608323686400) * X +
      C 9280784638125 := by
  dsimp only [underlyingKrawtchoukInt10, k10Coeffs, listToPoly]; ring

private theorem natDegree_underlyingKrawtchoukInt10 :
    underlyingKrawtchoukInt10.natDegree = 10 := by
  rw [underlyingKrawtchoukInt10_def]; compute_degree!

private theorem leadingCoeff_underlyingKrawtchoukInt10 :
    underlyingKrawtchoukInt10.leadingCoeff = 4 := by
  rw [leadingCoeff, natDegree_underlyingKrawtchoukInt10, underlyingKrawtchoukInt10_def]
  compute_degree!

private theorem derivative_underlyingKrawtchoukInt10 :
    underlyingKrawtchoukInt10.derivative = listToPoly dk10Coeffs := by
  rw [underlyingKrawtchoukInt10_def]; dsimp only [dk10Coeffs, listToPoly]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    zero_mul, zero_add, mul_one]
  simp only [map_neg, Nat.cast_ofNat, C_ofNat]; ring

private theorem k10_eval_check :
    ∀ k ∈ List.range 11,
      ((List.range 11).map fun j ↦ k10Coeffs.getD j 0 * ((k : ℤ) ^ 2) ^ j).sum =
        9280784638125 * (-1 : ℤ) ^ k := by decide

private theorem eval_underlyingKrawtchouk_10_sq {k : ℕ} (hk : k ≤ 10) :
    (underlyingKrawtchouk 10 0 (20 : ℚ)).eval ((k : ℚ) ^ 2) = (-1 : ℚ) ^ k := by
  have hcomp := congrArg (Polynomial.eval (k : ℚ)) (underlyingKrawtchouk_zero_comp_sq 10 (20 : ℚ))
  simp only [eval_comp, eval_pow, eval_X, eval_add, eval_C] at hcomp
  have hshift : (k : ℚ) + (20 : ℚ) * algebraMap ℚ ℚ (2 : ℚ)⁻¹ = ((10 + k : ℕ) : ℚ) := by
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; push_cast; ring
  rw [hcomp, hshift, show (2 * 10 : ℕ) = 20 from rfl, eval_binaryKrawtchouk,
    krawtchoukEval_two_eq_jacobiEval]
  have hterm : ∀ j ∈ Finset.range 21,
      (-1 : ℚ) ^ j * Ring.choose ((20 : ℚ) - ((10 + k : ℕ) : ℚ)) (20 - j) *
        Ring.choose ((10 + k : ℕ) : ℚ) j =
      if j = 10 + k then (-1 : ℚ) ^ k else 0 := by
    intro j hj
    have hj20 : j ≤ 20 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : (20 : ℚ) - ((10 + k : ℕ) : ℚ) = ((10 - k : ℕ) : ℚ) := by
      have hq : ((10 + k : ℕ) : ℚ) + ((10 - k : ℕ) : ℚ) = 20 := by
        exact_mod_cast (by omega : (10 + k : ℕ) + (10 - k : ℕ) = 20)
      linarith
    rw [hsub, Ring.choose_natCast, Ring.choose_natCast]
    split_ifs with hjk
    · subst hjk
      rw [show 20 - (10 + k) = 10 - k by omega, Nat.choose_self, Nat.choose_self, Nat.cast_one,
        mul_one, mul_one, pow_add, show (-1 : ℚ) ^ 10 = 1 by norm_num, one_mul]
    · rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [Nat.choose_eq_zero_of_lt (by omega : 10 - k < 20 - j), Nat.cast_zero, mul_zero,
          zero_mul]
      · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim]

private theorem eval_listToPoly_int (a : List ℤ) (x : ℚ) :
    ((listToPoly a).map (Int.castRingHom ℚ)).eval x =
      ∑ j ∈ Finset.range a.length, (a.getD j 0 : ℚ) * x ^ j := by
  induction a with
  | nil => simp [listToPoly]
  | cons c cs ih =>
    rw [listToPoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      eval_add, eval_C, eval_mul, eval_X, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, eq_intCast]
    rw [add_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ']; ring

/-- Scaling `K_{10}^{(0, 20)}(x)` by `20! / 2^18 = 9280784638125` yields the integral polynomial
`underlyingKrawtchoukInt10`. -/
theorem scale_mul_underlyingKrawtchouk_10_eq :
    C ((Nat.factorial 20 / 2 ^ 18 : ℕ) : ℚ) * underlyingKrawtchouk 10 0 (20 : ℚ) =
      underlyingKrawtchoukInt10.map (Int.castRingHom ℚ) := by
  have hfac : (Nat.factorial 20 / 2 ^ 18 : ℕ) = 9280784638125 := by decide
  rw [hfac]
  set P := C ((9280784638125 : ℕ) : ℚ) * underlyingKrawtchouk 10 0 (20 : ℚ)
  set Q := underlyingKrawtchoukInt10.map (Int.castRingHom ℚ)
  suffices hdiff : P - Q = 0 from sub_eq_zero.mp hdiff
  by_contra hne
  have hdegP : P.natDegree ≤ 10 :=
    natDegree_mul_le.trans (by simp [natDegree_underlyingKrawtchouk])
  have hdegQ : Q.natDegree ≤ 10 := by
    rw [show Q.natDegree = underlyingKrawtchoukInt10.natDegree from
      natDegree_map_eq_of_injective Int.cast_injective _, natDegree_underlyingKrawtchoukInt10]
  have hdeg_diff : (P - Q).natDegree ≤ 10 := (natDegree_sub_le P Q).trans (max_le hdegP hdegQ)
  let S : Finset ℚ := (Finset.range 11).image (fun k : ℕ ↦ ((k : ℚ) ^ 2))
  have hsub : S ⊆ (P - Q).roots.toFinset := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    have hk10 : k ≤ 10 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub,
      show P.eval ((k : ℚ) ^ 2) = (9280784638125 : ℚ) * (-1 : ℚ) ^ k by
        dsimp [P]; rw [eval_mul, eval_C, eval_underlyingKrawtchouk_10_sq hk10]]
    have hQev : Q.eval ((k : ℚ) ^ 2) = (9280784638125 : ℚ) * (-1 : ℚ) ^ k := by
      dsimp only [Q, underlyingKrawtchoukInt10]; rw [eval_listToPoly_int]
      have hsum_eq : ∀ r : ℕ, ∑ j ∈ Finset.range r, (k10Coeffs.getD j 0 : ℚ) * ((k : ℚ) ^ 2) ^ j =
          ((((List.range r).map fun j ↦ k10Coeffs.getD j 0 * ((k : ℤ) ^ 2) ^ j).sum : ℤ) : ℚ) := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]; push_cast; ring
      rw [show k10Coeffs.length = 11 from rfl, hsum_eq 11,
        k10_eval_check k (List.mem_range.mpr (Finset.mem_range.mp hk))]; push_cast; ring
    rw [hQev, sub_self]
  have hinj : Set.InjOn (fun k : ℕ ↦ ((k : ℚ) ^ 2)) (Finset.range 11 : Set ℕ) := by
    intro a _ b _ hab
    have hq : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 := hab
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with heq | hneg
    · exact Nat.cast_injective heq
    · exact Nat.cast_injective (R := ℚ)
        (by linarith [Nat.cast_nonneg (α := ℚ) a, Nat.cast_nonneg (α := ℚ) b])
  have hcardS : S.card = 11 := (Finset.card_image_of_injOn hinj).trans (Finset.card_range 11)
  have hle1 := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  have hle2 := card_roots' (P - Q)
  omega

/-- The integral polynomial `underlyingKrawtchoukInt10` is primitive in `ℤ[X]`. -/
theorem isPrimitive_underlyingKrawtchoukInt10 : underlyingKrawtchoukInt10.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r ⟨q, hq⟩
  have hc0 : r ∣ (9280784638125 : ℤ) := by
    have := congrArg (·.coeff 0) hq; rw [coeff_C_mul, underlyingKrawtchoukInt10_def] at this
    exact ⟨q.coeff 0, by simpa [coeff_X_pow] using this⟩
  have hc10 : r ∣ (4 : ℤ) := by
    have := congrArg (·.coeff 10) hq; rw [coeff_C_mul] at this
    have h10 : underlyingKrawtchoukInt10.coeff 10 = 4 := by
      rw [← natDegree_underlyingKrawtchoukInt10]; exact leadingCoeff_underlyingKrawtchoukInt10
    rw [h10] at this; exact ⟨q.coeff 10, this⟩
  have hcop : IsCoprime (9280784638125 : ℤ) 4 := ⟨1, -2320196159531, by norm_num⟩
  obtain ⟨a, b, hab⟩ := hcop
  exact isUnit_of_dvd_one (hab ▸ dvd_add (dvd_mul_of_dvd_right hc0 a) (dvd_mul_of_dvd_right hc10 b))

private theorem prsRes_k10_val :
    prsResAux 35 k10Coeffs dk10Coeffs =
      (-(4 * (2 ^ 28 * 3 ^ 50 * 5 ^ 33 * 7 ^ 8 * 2857 * 3371 *
        3080247982713573950046529683277689810503273830007221192065657784224004955821)), 1) := by
  decide

/-- **Exact discriminant factorization of `K_{10}^{(0, 20)}(x)`.** The cleared-denominator
primitive integral polynomial `underlyingKrawtchoukInt10` has exact discriminant
`2^28 * 3^50 * 5^33 * 7^8 * 2857 * 3371 * P_76`, where `P_76` is the 76-digit factor
`3080247982713573950046529683277689810503273830007221192065657784224004955821`. -/
theorem discr_underlyingKrawtchoukInt10 :
    underlyingKrawtchoukInt10.discr =
      2 ^ 28 * 3 ^ 50 * 5 ^ 33 * 7 ^ 8 * 2857 * 3371 *
        3080247982713573950046529683277689810503273830007221192065657784224004955821 := by
  have hprs := prsResAux_spec 35 k10Coeffs dk10Coeffs (by decide) (by decide) (by decide)
    (by decide) (by rw [prsRes_k10_val]; decide)
  rw [prsRes_k10_val] at hprs; dsimp only at hprs; rw [one_mul] at hprs
  have hres_deriv := Polynomial.resultant_deriv (f := underlyingKrawtchoukInt10) (by
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
      have := natDegree_underlyingKrawtchoukInt10; simp [h0] at this),
      natDegree_underlyingKrawtchoukInt10]; decide)
  rw [natDegree_underlyingKrawtchoukInt10, leadingCoeff_underlyingKrawtchoukInt10,
    derivative_underlyingKrawtchoukInt10] at hres_deriv
  change (listToPoly k10Coeffs).resultant (listToPoly dk10Coeffs) 10 9 = _ at hres_deriv
  rw [show k10Coeffs.length - 1 = 10 from rfl, show dk10Coeffs.length - 1 = 9 from rfl] at hprs
  rw [hprs] at hres_deriv; norm_num at hres_deriv; linarith

/-- The discriminant of `underlyingKrawtchoukInt10` is not a square in `ℤ` (since `v_5(discr) = 33`
is odd). -/
theorem not_isSquare_discr_underlyingKrawtchoukInt10 :
    ¬ IsSquare underlyingKrawtchoukInt10.discr := by
  rintro ⟨d, hd⟩
  rw [discr_underlyingKrawtchoukInt10] at hd
  have h5_ne : (2 ^ 28 * 3 ^ 50 * 5 ^ 33 * 7 ^ 8 * 2857 * 3371 *
      3080247982713573950046529683277689810503273830007221192065657784224004955821 : ℤ) ≠ 0 := by
    norm_num
  have hd_ne : d ≠ 0 := fun h0 ↦ h5_ne (by rw [hd, h0, mul_zero])
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hval := congrArg (padicValInt 5) hd
  have hval_rhs : padicValInt 5 (d * d) = 2 * padicValInt 5 d := by
    rw [padicValInt.mul hd_ne hd_ne, two_mul]
  have hval_lhs : padicValInt 5
      (2 ^ 28 * 3 ^ 50 * 5 ^ 33 * 7 ^ 8 * 2857 * 3371 *
        3080247982713573950046529683277689810503273830007221192065657784224004955821 : ℤ) = 33 := by
    set m : ℤ := 2 ^ 28 * 3 ^ 50 * 7 ^ 8 * 2857 * 3371 *
      3080247982713573950046529683277689810503273830007221192065657784224004955821
    have hrew : (2 ^ 28 * 3 ^ 50 * 5 ^ 33 * 7 ^ 8 * 2857 * 3371 *
        3080247982713573950046529683277689810503273830007221192065657784224004955821 : ℤ) =
        ((5 ^ 33 : ℕ) : ℤ) * m := by
      dsimp only [m]; ring
    rw [hrew, padicValInt.mul (by norm_num) (by dsimp only [m]; norm_num),
      padicValInt.of_nat, Nat.multiplicity_prime_pow]
    have hm_ndvd : ¬ (5 : ℤ) ∣ m := by dsimp only [m]; decide
    have hm_val : padicValInt 5 m = 0 := by
      rw [padicValInt, Nat.multiplicity_eq_zero_iff]
      exact Or.inr (Or.inr fun h ↦ hm_ndvd (Int.natCast_dvd.mpr h))
    rw [hm_val, add_zero]
  omega

/-- The discriminant of `K_{10}^{(0, 20)}(x)` is not a square in `ℚ`. -/
theorem not_isSquare_discr_underlyingKrawtchouk_10 :
    ¬ IsSquare (underlyingKrawtchouk 10 0 (20 : ℚ)).discr := by
  have hsc := congrArg Polynomial.discr scale_mul_underlyingKrawtchouk_10_eq
  have hfac : ((Nat.factorial 20 / 2 ^ 18 : ℕ) : ℚ) ≠ 0 := by decide
  rw [TauCeti.discr_C_mul _ hfac, natDegree_underlyingKrawtchouk] at hsc
  intro ⟨r, hr⟩
  apply not_isSquare_discr_underlyingKrawtchoukInt10
  rw [← Polynomial.isSquare_discr_map_rat_iff, ← hsc]
  exact ⟨((Nat.factorial 20 / 2 ^ 18 : ℕ) : ℚ) ^ 9 * r, by rw [hr]; ring⟩

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def isPrimeSmall (n : ℕ) : Bool :=
  smallPrimes.all fun p ↦ p == n || n % p != 0

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide

private theorem prime_lt_54_mem : ∀ p < 54, Nat.Prime p → p ∈ smallPrimes := by decide

private theorem isPrimeSmall_iff {n : ℕ} (hlo : 2 ≤ n) (hhi : n < 2857) :
    isPrimeSmall n = true ↔ Nat.Prime n := by
  simp only [isPrimeSmall, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    by_contra hnp
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac < 54 := by nlinarith
    have hmf_mem : n.minFac ∈ smallPrimes := prime_lt_54_mem n.minFac hmf_lt hmf_prime
    rcases h n.minFac hmf_mem with heq | hndvd
    · exact hnp (heq ▸ hmf_prime)
    · exact hndvd (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro hp p hpm
    by_cases hpeq : p = n
    · exact Or.inl hpeq
    · right; intro hmod
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_iff_mod_eq_zero.mpr hmod) with rfl | rfl
      · exact absurd (smallPrimes_prime 1 hpm) Nat.not_prime_one
      · exact hpeq rfl

private def countSmallPrimesTree : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, a, 1 => if isPrimeSmall a then 1 else 0
  | 0, _, _ => 0
  | d + 1, a, k =>
    let half := k / 2
    countSmallPrimesTree d a half + countSmallPrimesTree d (a + half) (k - half)

private theorem countSmallPrimesTree_eq :
    ∀ (d a k : ℕ), k ≤ 2 ^ d →
      countSmallPrimesTree d a k =
        ((Finset.Ico a (a + k)).filter fun n ↦ isPrimeSmall n = true).card
  | _, a, 0, _ => by simp [countSmallPrimesTree]
  | _, a, 1, _ => by
      have hico : Finset.Ico a (a + 1) = {a} := by ext x; simp
      rw [countSmallPrimesTree, hico, Finset.filter_singleton]
      split_ifs <;> simp
  | 0, _, k + 2, hk => by exfalso; norm_num at hk
  | d + 1, a, k + 2, hk => by
      change countSmallPrimesTree d a ((k + 2) / 2) +
          countSmallPrimesTree d (a + (k + 2) / 2) (k + 2 - (k + 2) / 2) = _
      have hhalf1 : (k + 2) / 2 ≤ 2 ^ d := by rw [pow_succ] at hk; omega
      have hhalf2 : k + 2 - (k + 2) / 2 ≤ 2 ^ d := by rw [pow_succ] at hk; omega
      rw [countSmallPrimesTree_eq d a _ hhalf1,
        countSmallPrimesTree_eq d (a + (k + 2) / 2) _ hhalf2]
      have hdisj : Disjoint
          ((Finset.Ico a (a + (k + 2) / 2)).filter fun n ↦ isPrimeSmall n = true)
          ((Finset.Ico (a + (k + 2) / 2) (a + (k + 2) / 2 + (k + 2 - (k + 2) / 2))).filter
            fun n ↦ isPrimeSmall n = true) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hlt : x < a + (k + 2) / 2
        · exact Or.inl ⟨⟨h1, hlt⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩

private theorem countSmallPrimes_8_2849 : countSmallPrimesTree 13 8 2849 = 410 := by decide

/-- There are exactly `410` primes `p` in the open interval `7 < p < 2857`. -/
theorem card_primes_Ioo_7_2857 :
    ((Finset.Ioo 7 2857).filter Nat.Prime).card = 410 := by
  have hioo : (Finset.Ioo 7 2857).filter Nat.Prime =
      (Finset.Ico 8 (8 + 2849)).filter fun n ↦ isPrimeSmall n = true := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, (isPrimeSmall_iff (by omega) h2).mpr hp⟩
    · rintro ⟨⟨h1, h2⟩, hs⟩
      exact ⟨⟨by omega, by omega⟩, (isPrimeSmall_iff (by omega) (by omega)).mp hs⟩
  rw [hioo, ← countSmallPrimesTree_eq 13 8 2849 (by decide)]
  exact countSmallPrimes_8_2849

/-! #### Modular reductions at `q = 37` and `p = 47` and Galois group `S_{10}` -/

private theorem prime_37 : Nat.Prime 37 := by decide
private theorem prime_47 : Nat.Prime 47 := by decide
private theorem isUnit_four_37 : IsUnit (4 : ZMod 37) := by decide
private theorem isUnit_four_47 : IsUnit (4 : ZMod 47) := by decide
private theorem four_ne_zero_47 : (4 : ZMod 47) ≠ 0 := by decide

private def f37MonN : List ℕ := [15, 5, 24, 26, 31, 16, 35, 22, 5, 27, 1]
private def f37H1N : List ℕ := [6, 11, 15, 9, 21, 12, 31, 36, 12, 21]
private def f37H2N : List ℕ := [32, 32, 16, 3, 8, 34, 10, 35, 3, 25]
private def f37H3N : List ℕ := [22, 30, 14, 8, 15, 35, 3, 31, 13, 13]
private def f37H4N : List ℕ := [13, 30, 3, 35, 25, 12, 30, 35, 10, 11]
private def f37H5N : List ℕ := [27, 8, 0, 29, 2, 15, 30, 23, 7, 11]

private def g3Mod47N : List ℕ := [19, 3, 41, 1]
private def g7Mod47N : List ℕ := [37, 28, 25, 16, 27, 30, 2, 1]
private def g7H1N : List ℕ := [39, 5, 7, 15, 9, 15, 1]
private def g7H2N : List ℕ := [28, 41, 22, 23, 28, 20]
private def g7H3N : List ℕ := [45, 44, 6, 35, 42, 0, 14]

private theorem f37_step1 : nFrobStep 37 f37MonN [0, 1] = f37H1N := by decide
private theorem f37_step2 : nFrobStep 37 f37MonN f37H1N = f37H2N := by decide
private theorem f37_step3 : nFrobStep 37 f37MonN f37H2N = f37H3N := by decide
private theorem f37_step4 : nFrobStep 37 f37MonN f37H3N = f37H4N := by decide
private theorem f37_step5 : nFrobStep 37 f37MonN f37H4N = f37H5N := by decide

private theorem f37_bez1 :
    nTrim (nAdd 37 (nMul 37 [35, 8, 0, 9, 17, 25, 23, 20, 21] f37MonN)
      (nMul 37 [36, 8, 9, 7, 31, 14, 9, 15, 29, 36] (nSub 37 f37H1N [0, 1]))) = [1] := by decide
private theorem f37_bez2 :
    nTrim (nAdd 37 (nMul 37 [24, 23, 29, 23, 10, 0, 18, 31, 1] f37MonN)
      (nMul 37 [20, 32, 14, 9, 13, 26, 36, 20, 1, 34] (nSub 37 f37H2N [0, 1]))) = [1] := by decide
private theorem f37_bez3 :
    nTrim (nAdd 37 (nMul 37 [34, 34, 15, 24, 34, 9, 3, 31, 36] f37MonN)
      (nMul 37 [29, 20, 33, 1, 16, 25, 18, 8, 11, 20] (nSub 37 f37H3N [0, 1]))) = [1] := by decide
private theorem f37_bez4 :
    nTrim (nAdd 37 (nMul 37 [35, 22, 4, 25, 9, 18, 16, 31, 33] f37MonN)
      (nMul 37 [28, 4, 35, 12, 36, 8, 10, 32, 3, 34] (nSub 37 f37H4N [0, 1]))) = [1] := by decide
private theorem f37_bez5 :
    nTrim (nAdd 37 (nMul 37 [26, 23, 20, 24, 22, 5, 21, 34, 23] f37MonN)
      (nMul 37 [13, 27, 34, 12, 23, 18, 25, 35, 6, 8] (nSub 37 f37H5N [0, 1]))) = [1] := by decide

private theorem g7_step1 : nFrobStep 47 g7Mod47N [0, 1] = g7H1N := by decide
private theorem g7_step2 : nFrobStep 47 g7Mod47N g7H1N = g7H2N := by decide
private theorem g7_step3 : nFrobStep 47 g7Mod47N g7H2N = g7H3N := by decide

private theorem g7_bez1 :
    nTrim (nAdd 47 (nMul 47 [39, 35, 32, 37, 22, 43] g7Mod47N)
      (nMul 47 [4, 36, 32, 32, 32, 20, 4] (nSub 47 g7H1N [0, 1]))) = [1] := by decide
private theorem g7_bez2 :
    nTrim (nAdd 47 (nMul 47 [40, 13, 25, 40, 38] g7Mod47N)
      (nMul 47 [16, 19, 38, 42, 2, 26, 31] (nSub 47 g7H2N [0, 1]))) = [1] := by decide
private theorem g7_bez3 :
    nTrim (nAdd 47 (nMul 47 [33, 22, 12, 36, 30, 2] g7Mod47N)
      (nMul 47 [46, 25, 20, 4, 43, 11, 20] (nSub 47 g7H3N [0, 1]))) = [1] := by decide

private theorem g3_no_root_47 :
    ∀ x : ZMod 47, x ^ 3 + 41 * x ^ 2 + 3 * x + 19 ≠ 0 := by decide

private theorem k10_mod37_list :
    k10Coeffs.map (Int.castRingHom (ZMod 37)) =
      (nScale 37 4 f37MonN).map (Nat.cast : ℕ → ZMod 37) := by decide

private theorem k10_mod47_list :
    k10Coeffs.map (Int.castRingHom (ZMod 47)) =
      (nScale 47 4 (nMul 47 g3Mod47N g7Mod47N)).map (Nat.cast : ℕ → ZMod 47) := by decide

private theorem getLastD_map_natCast (p : ℕ) :
    ∀ a : List ℕ, (a.map (Nat.cast : ℕ → ZMod p)).getLastD 0 = ((a.getLastD 0 : ℕ) : ZMod p)
  | [] => by simp
  | [_] => rfl
  | _ :: y :: ys => getLastD_map_natCast p (y :: ys)

private theorem natDegree_natListToPoly_eq {p : ℕ} (a : List ℕ) (ha : a ≠ [])
    (hlast : ((a.getLastD 0 : ℕ) : ZMod p) ≠ 0) :
    (natListToPoly p a).natDegree = a.length - 1 := by
  have hmap_ne : a.map (Nat.cast : ℕ → ZMod p) ≠ [] := by simp [ha]
  have hle : (natListToPoly p a).natDegree ≤ a.length - 1 := by
    have h := natDegree_listToPoly_le (a.map (Nat.cast : ℕ → ZMod p))
    simpa [natListToPoly] using h
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have hgl := listToPoly_getLastD_eq_coeff (a.map (Nat.cast : ℕ → ZMod p)) hmap_ne
  rw [List.length_map, getLastD_map_natCast] at hgl
  rw [natListToPoly, hgl]
  exact hlast

private theorem irreducible_k10_mod37 :
    Irreducible (underlyingKrawtchoukInt10.map (Int.castRingHom (ZMod 37))) := by
  have : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have hmap : underlyingKrawtchoukInt10.map (Int.castRingHom (ZMod 37)) =
      C (4 : ZMod 37) * natListToPoly 37 f37MonN := by
    dsimp only [underlyingKrawtchoukInt10]
    rw [listToPoly_map, k10_mod37_list]
    exact natListToPoly_nScale 37 4 f37MonN
  rw [hmap]
  refine (irreducible_isUnit_mul (isUnit_C.mpr isUnit_four_37)).mpr ?_
  have hdeg : (natListToPoly 37 f37MonN).natDegree = 10 :=
    natDegree_natListToPoly_eq f37MonN (by decide) (by decide)
  have hd0 : natListToPoly 37 f37MonN ∣ X ^ (37 ^ 0) - natListToPoly 37 [0, 1] := by
    simp [natListToPoly, listToPoly]
  have hd1 := nfrob_step_trans (by decide) f37MonN [0, 1] f37H1N hd0 f37_step1
  have hd2 := nfrob_step_trans (by decide) f37MonN f37H1N f37H2N hd1 f37_step2
  have hd3 := nfrob_step_trans (by decide) f37MonN f37H2N f37H3N hd2 f37_step3
  have hd4 := nfrob_step_trans (by decide) f37MonN f37H3N f37H4N hd3 f37_step4
  have hd5 := nfrob_step_trans (by decide) f37MonN f37H4N f37H5N hd4 f37_step5
  refine irreducible_of_nfrob_bezout f37MonN (by omega) fun d hd1' hd2' ↦ ?_
  have hd_le : d ≤ 5 := by omega
  interval_cases d
  · exact ⟨f37H1N, _, _, hd1, f37_bez1⟩
  · exact ⟨f37H2N, _, _, hd2, f37_bez2⟩
  · exact ⟨f37H3N, _, _, hd3, f37_bez3⟩
  · exact ⟨f37H4N, _, _, hd4, f37_bez4⟩
  · exact ⟨f37H5N, _, _, hd5, f37_bez5⟩

/-- The cleared-denominator integral polynomial `underlyingKrawtchoukInt10` is irreducible over
`ℤ` (proved via irreducible reduction modulo `37`). -/
theorem irreducible_underlyingKrawtchoukInt10 : Irreducible underlyingKrawtchoukInt10 := by
  have : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have hirrQ : Irreducible (underlyingKrawtchoukInt10.map (Int.castRingHom ℚ)) :=
    Polynomial.irreducible_map_rat_of_irreducible_map_zmod
      (by rw [natDegree_underlyingKrawtchoukInt10]; decide) 37
      (by rw [leadingCoeff_underlyingKrawtchoukInt10]; decide) irreducible_k10_mod37
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    isPrimitive_underlyingKrawtchoukInt10).mpr hirrQ

/-- The underlying degree-10 Krawtchouk polynomial `K_{10}^{(0, 20)}(x)` is irreducible over
`ℚ`. -/
theorem irreducible_underlyingKrawtchouk_10 :
    Irreducible (underlyingKrawtchouk 10 0 (20 : ℚ)) := by
  have hunit : IsUnit (C ((Nat.factorial 20 / 2 ^ 18 : ℕ) : ℚ)) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit (by decide))
  rw [← irreducible_isUnit_mul hunit, scale_mul_underlyingKrawtchouk_10_eq]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    isPrimitive_underlyingKrawtchoukInt10).mp irreducible_underlyingKrawtchoukInt10

/-- Modulo the good prime `47` (in the interval `7 < 47 < 2857`), `underlyingKrawtchoukInt10`
factors into an irreducible cubic and an irreducible septic, giving factor degrees `{3, 7}`. -/
theorem factorDegrees_underlyingKrawtchoukInt10_47 (hp47 : Fact (Nat.Prime 47)) :
    underlyingKrawtchoukInt10.factorDegrees 47 = {3, 7} := by
  have hmap : underlyingKrawtchoukInt10.map (Int.castRingHom (ZMod 47)) =
      ({C (4 : ZMod 47) * natListToPoly 47 g3Mod47N,
        natListToPoly 47 g7Mod47N} : Multiset (ZMod 47)[X]).prod := by
    rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    dsimp only [underlyingKrawtchoukInt10]
    rw [listToPoly_map, k10_mod47_list]
    change natListToPoly 47 (nScale 47 4 (nMul 47 g3Mod47N g7Mod47N)) = _
    rw [natListToPoly_nScale, natListToPoly_nMul, mul_assoc]; rfl
  have hg3_deg : (natListToPoly 47 g3Mod47N).natDegree = 3 :=
    natDegree_natListToPoly_eq g3Mod47N (by decide) (by decide)
  have hg7_deg : (natListToPoly 47 g7Mod47N).natDegree = 7 :=
    natDegree_natListToPoly_eq g7Mod47N (by decide) (by decide)
  have hg3_irr : Irreducible (natListToPoly 47 g3Mod47N) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hg3_deg]; decide)
      fun x hx ↦ g3_no_root_47 x ?_
    have hev : (natListToPoly 47 g3Mod47N).eval x = x ^ 3 + 41 * x ^ 2 + 3 * x + 19 := by
      simp only [natListToPoly, g3Mod47N, List.map_cons, List.map_nil, listToPoly, eval_add,
        eval_mul, eval_C, eval_X, eval_zero, Nat.cast_ofNat, Nat.cast_one]
      ring
    rw [IsRoot.def, hev] at hx
    exact hx
  have hg7_irr : Irreducible (natListToPoly 47 g7Mod47N) := by
    have hd0 : natListToPoly 47 g7Mod47N ∣ X ^ (47 ^ 0) - natListToPoly 47 [0, 1] := by
      simp [natListToPoly, listToPoly]
    have hd1 := nfrob_step_trans (by decide) g7Mod47N [0, 1] g7H1N hd0 g7_step1
    have hd2 := nfrob_step_trans (by decide) g7Mod47N g7H1N g7H2N hd1 g7_step2
    have hd3 := nfrob_step_trans (by decide) g7Mod47N g7H2N g7H3N hd2 g7_step3
    refine irreducible_of_nfrob_bezout g7Mod47N (by omega) fun d hd1' hd2' ↦ ?_
    have hd_le : d ≤ 3 := by omega
    interval_cases d
    · exact ⟨g7H1N, _, _, hd1, g7_bez1⟩
    · exact ⟨g7H2N, _, _, hd2, g7_bez2⟩
    · exact ⟨g7H3N, _, _, hd3, g7_bez3⟩
  have h4g3_irr : Irreducible (C (4 : ZMod 47) * natListToPoly 47 g3Mod47N) :=
    (irreducible_isUnit_mul (isUnit_C.mpr isUnit_four_47)).mpr hg3_irr
  have h4g3_deg : (C (4 : ZMod 47) * natListToPoly 47 g3Mod47N).natDegree = 3 := by
    rw [natDegree_C_mul four_ne_zero_47, hg3_deg]
  rw [factorDegrees_eq_map_natDegree_of_map_eq_prod _ hmap]
  · simp [h4g3_deg, hg7_deg]
  · rintro r hr
    rcases Multiset.mem_cons.mp hr with rfl | hr
    · exact h4g3_irr
    · rw [Multiset.mem_singleton.mp hr]; exact hg7_irr

private theorem rootSet_C_mul_eq {E : Type*} [Field E] [Algebra ℚ E]
    {c : ℚ} (hc : c ≠ 0) (f : ℚ[X]) : f.rootSet E = (C c * f).rootSet E := by
  ext z; by_cases hf : f = 0
  · subst hf; simp
  · have hcf : C c * f ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hf
    have hce : algebraMap ℚ E c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ E).injective).mpr hc
    simp only [Polynomial.mem_rootSet_of_ne hf, Polynomial.mem_rootSet_of_ne hcf, map_mul,
      aeval_C, mul_eq_zero, hce, false_or]

private def rootSetCMulEquiv {E : Type*} [Field E] [Algebra ℚ E]
    {c : ℚ} (hc : c ≠ 0) (f : ℚ[X]) : f.rootSet E ≃ (C c * f).rootSet E :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [rootSet_C_mul_eq hc f]

private theorem surjective_galActionHom_of_C_mul {c : ℚ} (hc : c ≠ 0) {f : ℚ[X]}
    (hsurj : Function.Surjective (Polynomial.Gal.galActionHom (C c * f) ℂ)) :
    Function.Surjective (Polynomial.Gal.galActionHom f ℂ) := by
  classical
  let K := AlgebraicClosure ℚ
  have : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : Fact (((C c * f).map (algebraMap ℚ K)).Splits) := ⟨IsAlgClosed.splits _⟩
  let eK : f.rootSet K ≃ (C c * f).rootSet K := rootSetCMulEquiv (E := K) hc f
  have hcompK : (Polynomial.Gal.galActionHom (C c * f) K).comp
      (Polynomial.Gal.restrict (C c * f) K) =
      eK.permCongrHom.toMonoidHom.comp
        ((Polynomial.Gal.galActionHom f K).comp (Polynomial.Gal.restrict f K)) := by
    refine MonoidHom.ext fun φ ↦ Equiv.ext fun y ↦ Subtype.ext ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      Polynomial.Gal.galActionHom_restrict, Equiv.permCongr_apply]
    change (φ (y : K) : K) =
      ((Polynomial.Gal.galActionHom f K (Polynomial.Gal.restrict f K φ) (eK.symm y)) : K)
    rw [Polynomial.Gal.galActionHom_restrict]; rfl
  have hrangeK : (Polynomial.Gal.galActionHom (C c * f) K).range =
      (Polynomial.Gal.galActionHom f K).range.map eK.permCongrHom.toMonoidHom := by
    have h1 : (Polynomial.Gal.galActionHom (C c * f) K).range =
        ((Polynomial.Gal.galActionHom (C c * f) K).comp
          (Polynomial.Gal.restrict (C c * f) K)).range := by
      rw [MonoidHom.range_comp,
        MonoidHom.range_eq_top.mpr (Polynomial.Gal.restrict_surjective (C c * f) K),
        ← MonoidHom.range_eq_map]
    rw [h1, hcompK, MonoidHom.range_comp, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (Polynomial.Gal.restrict_surjective f K),
      ← MonoidHom.range_eq_map]
  have hsurj_iff : ∀ (g : ℚ[X]) [Fact ((g.map (algebraMap ℚ K)).Splits)],
      Function.Surjective (Polynomial.Gal.galActionHom g ℂ) ↔
        Function.Surjective (Polynomial.Gal.galActionHom g K) := fun g _ ↦ by
    have heq : ⇑(Polynomial.Gal.galActionHom g ℂ) =
        ⇑(Polynomial.Gal.rootsEquivRoots g K ℂ).permCongrHom ∘
          ⇑(Polynomial.Gal.galActionHom g K) := by
      funext x
      simpa [Equiv.permCongrHom_coe] using Polynomial.Gal.galActionHom_eq_permCongr g K ℂ x
    rw [heq]
    exact ⟨fun h σ ↦ by
      obtain ⟨x, hx⟩ := h ((Polynomial.Gal.rootsEquivRoots g K ℂ).permCongrHom σ)
      exact ⟨x, (Polynomial.Gal.rootsEquivRoots g K ℂ).permCongrHom.injective hx⟩,
      fun h ↦ (Polynomial.Gal.rootsEquivRoots g K ℂ).permCongrHom.surjective.comp h⟩
  have hKcf : Function.Surjective (Polynomial.Gal.galActionHom (C c * f) K) :=
    (hsurj_iff (C c * f)).mp hsurj
  rw [MonoidHom.range_eq_top.mpr hKcf] at hrangeK
  refine (hsurj_iff f).mpr ?_
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro σ _
  have hmem : eK.permCongrHom σ ∈
      (Polynomial.Gal.galActionHom f K).range.map eK.permCongrHom.toMonoidHom := by
    rw [← hrangeK]; trivial
  obtain ⟨τ, hτ, hτe⟩ := Subgroup.mem_map.mp hmem
  exact (eK.permCongrHom.injective hτe) ▸ hτ

/-- The Galois group of `K_{10}^{(0, 20)}(x)` over `ℚ` acts as the full symmetric group `S_{10}`
on its complex roots. -/
theorem surjective_galActionHom_underlyingKrawtchouk_10 :
    Function.Surjective
      (Polynomial.Gal.galActionHom (underlyingKrawtchouk 10 0 (20 : ℚ)) ℂ) := by
  have : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have h47 : Fact (Nat.Prime 47) := ⟨prime_47⟩
  have h47_nlc : ¬ ((47 : ℕ) : ℤ) ∣ underlyingKrawtchoukInt10.leadingCoeff := by
    rw [leadingCoeff_underlyingKrawtchoukInt10]; decide
  have h47_ndiscr : ¬ ((47 : ℕ) : ℤ) ∣ underlyingKrawtchoukInt10.discr := by
    rw [discr_underlyingKrawtchoukInt10]; decide
  have hsurj_int :=
    (Polynomial.Gal.surjective_galActionHom_of_not_dvd_discr_of_prime_dvd_lcm_of_irreducible_map
      irreducible_underlyingKrawtchoukInt10
      (by rw [natDegree_underlyingKrawtchoukInt10]; exact ⟨5, rfl⟩)
      37 (by rw [leadingCoeff_underlyingKrawtchoukInt10]; decide) irreducible_k10_mod37
      47 h47_nlc h47_ndiscr 7 (by decide)
      (by rw [natDegree_underlyingKrawtchoukInt10]; decide)
      (by rw [natDegree_underlyingKrawtchoukInt10])
      (by rw [factorDegrees_underlyingKrawtchoukInt10_47 h47]; decide)).1
  rw [← scale_mul_underlyingKrawtchouk_10_eq] at hsurj_int
  exact surjective_galActionHom_of_C_mul (by decide) hsurj_int

/-- In particular, the Galois group of `K_{10}^{(0, 20)}(x)` over `ℚ` contains the alternating group
`A_{10}`. -/
theorem alternatingGroup_le_range_galActionHom_underlyingKrawtchouk_10 :
    alternatingGroup ((underlyingKrawtchouk 10 0 (20 : ℚ)).rootSet ℂ) ≤
      (Polynomial.Gal.galActionHom (underlyingKrawtchouk 10 0 (20 : ℚ)) ℂ).range := by
  rw [MonoidHom.range_eq_top.mpr surjective_galActionHom_underlyingKrawtchouk_10]
  exact le_top

/-- **Example 4.0.2.** The Galois group of `K_{10}^{(0, 20)}(x)` over `ℚ` is isomorphic to `S_{10}`
(as the full symmetric group on its 10 complex roots). -/
noncomputable def galMulEquivUnderlyingKrawtchouk10 :
    (underlyingKrawtchouk 10 0 (20 : ℚ)).Gal ≃*
      Equiv.Perm ((underlyingKrawtchouk 10 0 (20 : ℚ)).rootSet ℂ) :=
  MulEquiv.ofBijective
    (Polynomial.Gal.galActionHom (underlyingKrawtchouk 10 0 (20 : ℚ)) ℂ)
    ⟨Polynomial.Gal.galActionHom_injective _ ℂ, surjective_galActionHom_underlyingKrawtchouk_10⟩

/-! ### Part 4: `2`-Adic Newton Polygon of `K_{20}^{(20)}(x)` -/

/-- The binary Krawtchouk polynomial `K_{20}^{(20)}(x)` has a degree-based `2`-adic Newton polygon
(since `20 = 2^2 + 2^4` and `20 < 20 + 2^2`). -/
theorem isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_20 :
    IsDegreeBasedTwoAdicNewtonPolygon (binaryKrawtchouk 20 (20 : ℚ)) := by
  refine isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk (by decide) 20 le_rfl ?_
  have hv : padicValNat 2 20 = 2 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [hv]; norm_num

/-- The `2`-adic Newton slopes of `K_{20}^{(20)}(x)` are `-1/4` (multiplicity `4`) and `-1/16`
(multiplicity `16`), contributing only powers of `2` to the Newton index. -/
theorem cullinanNewtonSlopes_binaryKrawtchouk_20 :
    cullinanNewtonSlopes 2 (binaryKrawtchouk 20 (20 : ℚ)) =
      Multiset.replicate 4 (-(4 : ℝ)⁻¹) + Multiset.replicate 16 (-(16 : ℝ)⁻¹) := by
  have h := (isDegreeBasedTwoAdicNewtonPolygon_def _).mp
    isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_20
  rw [h.2, natDegree_binaryKrawtchouk]
  have hbe : binaryExponents 20 = {2, 4} := by
    ext e
    simp only [mem_binaryExponents_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hlt : e < 20
    · revert e; decide
    · have hfalse : Nat.testBit 20 e = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 20 < 2 ^ 20)
          (Nat.pow_le_pow_right (by decide) (not_lt.mp hlt)))
      simp [hfalse]; omega
  rw [hbe, Finset.sum_pair (by decide)]
  norm_num

end Papers.arxiv_2212_07539
