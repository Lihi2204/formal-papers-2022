module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanmin Guo, Ruihu Li, Yang Liu, Hao Song,
   "Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS
   codes", arXiv:2202.11457 (v1), https://arxiv.org/abs/2202.11457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_11457.Defs
public import Papers.arxiv_2202_11457.EuclideanDual
public import Papers.arxiv_2202_11457.PlusGTRSDual
public import Papers.arxiv_2202_11457.FiniteFieldLemmas

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot

/-!
# Explicit Examples, Table 1, Case-1 Counterexamples, and Non-Vacuity Witnesses

Formalizes Section 4 (Example 1 and Table 1) of Guo, Li, Liu, and Song, *"Duality of generalized
twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS codes"* (`arXiv:2202.11457v1`),
together with explicit counterexamples to the un-repaired leading-coefficient and NMDS claims and
non-vacuity joint-hypothesis witnesses for Theorems 1, 2, and 4, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_11457

open Polynomial TauCeti PaperLib.InformationTheory.Coding
open scoped Matrix

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Computable quadratic-extension normal form over `ZMod p` -/

section ComputableQuad

/-- Addition in the quadratic basis `1, ω` over `ZMod p`. -/
private def quadAdd {p : ℕ} (x y : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (x.1 + y.1, x.2 + y.2)

/-- Multiplication in `ZMod p[ω] / (ω^2 - c₁ ω - c₀)`. -/
private def quadMul {p : ℕ} (c₀ c₁ : ZMod p) (x y : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (x.1 * y.1 + c₀ * (x.2 * y.2), x.1 * y.2 + x.2 * y.1 + c₁ * (x.2 * y.2))

/-- Exponentiation in `ZMod p[ω] / (ω^2 - c₁ ω - c₀)`. -/
private def quadPow {p : ℕ} (c₀ c₁ : ZMod p) (x : ZMod p × ZMod p) : ℕ → ZMod p × ZMod p
  | 0 => (1, 0)
  | m + 1 => quadMul c₀ c₁ (quadPow c₀ c₁ x m) x

/-- Frobenius `p`-th power map `(a + b ω)^p = a + b ω^p` in `ZMod p × ZMod p`. -/
private def quadFrob {p : ℕ} (c₀ c₁ : ZMod p) (frob x : ZMod p × ZMod p) : ZMod p × ZMod p :=
  quadAdd (x.1, 0) (quadMul c₀ c₁ (x.2, 0) frob)

private def quadGEntry {p n : ℕ} (c₀ c₁ : ZMod p) (α₀ v₀ : Fin n → ZMod p × ZMod p)
    (k : ℕ) (η₀ : ZMod p × ZMod p) (r : Fin k) (i : Fin n) : ZMod p × ZMod p :=
  let base := quadPow c₀ c₁ (α₀ i) (r : ℕ)
  quadMul c₀ c₁ (v₀ i)
    (if k - 1 = (r : ℕ) then quadAdd base (quadMul c₀ c₁ η₀ (quadPow c₀ c₁ (α₀ i) k)) else base)

private def quadSum6 {p : ℕ} (f : Fin 6 → ZMod p × ZMod p) : ZMod p × ZMod p :=
  quadAdd (quadAdd (quadAdd (quadAdd (quadAdd (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

private def quadSum4 {p : ℕ} (f : Fin 4 → ZMod p × ZMod p) : ZMod p × ZMod p :=
  quadAdd (quadAdd (quadAdd (f 0) (f 1)) (f 2)) (f 3)

private def quadSum2 {p : ℕ} (f : Fin 2 → ZMod p × ZMod p) : ZMod p × ZMod p :=
  quadAdd (f 0) (f 1)

end ComputableQuad

/-! ### Quadratic-extension field bridge and `𝔽_{49}` setup -/

section QuadBridge

private lemma quad_poly_natDegree {p : ℕ} [Fact (Nat.Prime p)] (c₀ c₁ : ZMod p) :
    (X ^ 2 - C c₁ * X - C c₀ : (ZMod p)[X]).natDegree = 2 := by
  have h1 : (C c₁ * X : (ZMod p)[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  have hsub : (-(C c₁ * X + C c₀) : (ZMod p)[X]).natDegree < 2 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt (h1.trans_lt (by decide)) ((Polynomial.natDegree_C c₀).le.trans_lt (by decide)))
  have hP : (X ^ 2 - C c₁ * X - C c₀ : (ZMod p)[X]) = X ^ 2 + -(C c₁ * X + C c₀) := by ring
  rw [hP, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hsub),
    Polynomial.natDegree_X_pow]

private lemma irreducible_quad_poly {p : ℕ} [Fact (Nat.Prime p)] (c₀ c₁ : ZMod p)
    (hno : ∀ z : ZMod p, z ^ 2 ≠ c₀ + c₁ * z) :
    Irreducible (X ^ 2 - C c₁ * X - C c₀ : (ZMod p)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    ((quad_poly_natDegree c₀ c₁).symm ▸ (by decide : 2 ∈ Finset.Icc 1 3)) fun z hz ↦ ?_
  rw [Polynomial.IsRoot.def] at hz
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hz
  exact hno z (by linear_combination hz)

private lemma exists_root_quad_galoisField {p : ℕ} [Fact (Nat.Prime p)] (c₀ c₁ : ZMod p)
    (hirr : Irreducible (X ^ 2 - C c₁ * X - C c₀ : (ZMod p)[X])) :
    ∃ ω : GaloisField p 2,
      ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
        algebraMap (ZMod p) (GaloisField p 2) c₁ * ω := by
  set P : (ZMod p)[X] := X ^ 2 - C c₁ * X - C c₀
  have _ : Fact (Irreducible P) := ⟨hirr⟩
  let K := AdjoinRoot P
  let pb : PowerBasis (ZMod p) K := AdjoinRoot.powerBasis hirr.ne_zero
  have _ : Module.Finite (ZMod p) K := pb.finite
  have _ : Finite K := Module.finite_of_finite (ZMod p)
  have hcard : Nat.card K = p ^ 2 := by
    rw [← FiniteField.pow_finrank_eq_natCard p K, pb.finrank]
    exact congrArg (p ^ ·) (quad_poly_natDegree c₀ c₁)
  let e : K ≃ₐ[ZMod p] GaloisField p 2 := GaloisField.algEquivGaloisField p 2 hcard
  let r : K := AdjoinRoot.root P
  have hr : r ^ 2 = AdjoinRoot.of P c₀ + AdjoinRoot.of P c₁ * r := by
    have hev := AdjoinRoot.eval₂_root P
    simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hev
    exact sub_eq_zero.mp (by linear_combination hev)
  have hc₀ : e (AdjoinRoot.of P c₀) = algebraMap (ZMod p) (GaloisField p 2) c₀ := e.commutes c₀
  have hc₁ : e (AdjoinRoot.of P c₁) = algebraMap (ZMod p) (GaloisField p 2) c₁ := e.commutes c₁
  refine ⟨e r, ?_⟩
  rw [← map_pow, hr, map_add, map_mul, hc₀, hc₁]

/-- Evaluation of a coordinate pair `(a, b) : ZMod p × ZMod p` at `ω : GaloisField p 2`. -/
private noncomputable def quadEval (p : ℕ) [Fact (Nat.Prime p)] (ω : GaloisField p 2)
    (x : ZMod p × ZMod p) : GaloisField p 2 :=
  algebraMap (ZMod p) (GaloisField p 2) x.1 + algebraMap (ZMod p) (GaloisField p 2) x.2 * ω

private lemma quadEval_zero (p : ℕ) [Fact (Nat.Prime p)] (ω : GaloisField p 2) :
    quadEval p ω (0, 0) = 0 := by simp [quadEval]
private lemma quadEval_one (p : ℕ) [Fact (Nat.Prime p)] (ω : GaloisField p 2) :
    quadEval p ω (1, 0) = 1 := by simp [quadEval]
private lemma quadEval_neg_one (p : ℕ) [Fact (Nat.Prime p)] (ω : GaloisField p 2) :
    quadEval p ω (-1, 0) = -1 := by simp [quadEval]
private lemma quadEval_ofNat (p : ℕ) [Fact (Nat.Prime p)] (ω : GaloisField p 2)
    (n : ℕ) [n.AtLeastTwo] : quadEval p ω ((OfNat.ofNat n : ZMod p), 0) = OfNat.ofNat n := by
  simp only [quadEval, map_zero, zero_mul, add_zero]
  exact map_ofNat (algebraMap (ZMod p) (GaloisField p 2)) n

/-- Additivity of quadratic normal-form evaluation. -/
private lemma quadEval_add (p : ℕ) [Fact (Nat.Prime p)] (ω : GaloisField p 2)
    (x y : ZMod p × ZMod p) :
    quadEval p ω (quadAdd x y) = quadEval p ω x + quadEval p ω y := by
  simp only [quadEval, quadAdd, map_add]; ring

/-- Multiplicativity of quadratic normal-form evaluation modulo `ω^2 = c₀ + c₁ ω`. -/
private lemma quadEval_mul {p : ℕ} [Fact (Nat.Prime p)] {c₀ c₁ : ZMod p}
    {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    (x y : ZMod p × ZMod p) :
    quadEval p ω (quadMul c₀ c₁ x y) = quadEval p ω x * quadEval p ω y := by
  simp only [quadEval, quadMul, map_add, map_mul]
  linear_combination
    -algebraMap (ZMod p) (GaloisField p 2) x.2 * algebraMap (ZMod p) (GaloisField p 2) y.2 * hω

/-- Compatibility of `quadPow` with powers in `GaloisField p 2`. -/
private lemma quadEval_pow {p : ℕ} [Fact (Nat.Prime p)] {c₀ c₁ : ZMod p}
    {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    (x : ZMod p × ZMod p) (m : ℕ) :
    quadEval p ω (quadPow c₀ c₁ x m) = (quadEval p ω x) ^ m := by
  induction m with
  | zero => simp [quadPow, quadEval]
  | succ m ih => rw [quadPow, quadEval_mul hω, ih, pow_succ]

private lemma quadEval_sum6 {p : ℕ} [Fact (Nat.Prime p)] (ω : GaloisField p 2)
    (f : Fin 6 → ZMod p × ZMod p) :
    quadEval p ω (quadSum6 f) = ∑ i : Fin 6, quadEval p ω (f i) := by
  simp only [quadSum6, quadEval_add, Fin.sum_univ_six]

private lemma quadEval_sum4 {p : ℕ} [Fact (Nat.Prime p)] (ω : GaloisField p 2)
    (f : Fin 4 → ZMod p × ZMod p) :
    quadEval p ω (quadSum4 f) = ∑ i : Fin 4, quadEval p ω (f i) := by
  simp only [quadSum4, quadEval_add, Fin.sum_univ_four]

private lemma quadEval_sum2 {p : ℕ} [Fact (Nat.Prime p)] (ω : GaloisField p 2)
    (f : Fin 2 → ZMod p × ZMod p) :
    quadEval p ω (quadSum2 f) = ∑ i : Fin 2, quadEval p ω (f i) := by
  simp only [quadSum2, quadEval_add, Fin.sum_univ_two]

private lemma quadEval_list_prod {p ι : ℕ} [Fact (Nat.Prime p)] {c₀ c₁ : ZMod p}
    {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    (f : Fin ι → ZMod p × ZMod p) (l : List (Fin ι)) :
    quadEval p ω (l.foldr (fun j acc ↦ quadMul c₀ c₁ (f j) acc) (1, 0)) =
      (l.map (fun j ↦ quadEval p ω (f j))).prod := by
  induction l with
  | nil => simp [quadEval]
  | cons a l ih => simp [quadEval_mul hω, ih]

/-- Compatibility of `quadFrob` with the `p`-th power Frobenius map in `GaloisField p 2`. -/
private lemma quadEval_pow_prime {p : ℕ} [Fact (Nat.Prime p)] {c₀ c₁ : ZMod p}
    {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    {frob : ZMod p × ZMod p} (hfrob : ω ^ p = quadEval p ω frob) (x : ZMod p × ZMod p) :
    (quadEval p ω x) ^ p = quadEval p ω (quadFrob c₀ c₁ frob x) := by
  have hadd := add_pow_char (algebraMap (ZMod p) (GaloisField p 2) x.1)
    (algebraMap (ZMod p) (GaloisField p 2) x.2 * ω)
  have hx1 : (algebraMap (ZMod p) (GaloisField p 2) x.1) ^ p =
      algebraMap (ZMod p) (GaloisField p 2) x.1 := by rw [← map_pow, ZMod.pow_card]
  have hx2 : (algebraMap (ZMod p) (GaloisField p 2) x.2) ^ p =
      algebraMap (ZMod p) (GaloisField p 2) x.2 := by rw [← map_pow, ZMod.pow_card]
  rw [quadEval, hadd, mul_pow, hx1, hx2, hfrob, quadFrob, quadEval_add, quadEval_mul hω]
  simp [quadEval]

/-- Injectivity of `quadEval p ω` when `X^2 - c₁ X - c₀` has no root in `ZMod p`. -/
private lemma quadEval_injective {p : ℕ} [Fact (Nat.Prime p)] (c₀ c₁ : ZMod p)
    (hno : ∀ z : ZMod p, z ^ 2 ≠ c₀ + c₁ * z) {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω) :
    Function.Injective (quadEval p ω) := by
  have hinj : Function.Injective (algebraMap (ZMod p) (GaloisField p 2)) := RingHom.injective _
  intro x y hxy
  rw [quadEval, quadEval] at hxy
  have hlin : algebraMap (ZMod p) (GaloisField p 2) (x.1 - y.1) +
      algebraMap (ZMod p) (GaloisField p 2) (x.2 - y.2) * ω = 0 := by
    simp only [map_sub]; linear_combination hxy
  have hdb : x.2 - y.2 = 0 := by
    by_contra hdb0
    have hdbF : algebraMap (ZMod p) (GaloisField p 2) (x.2 - y.2) ≠ 0 :=
      fun h ↦ hdb0 (hinj (h.trans (map_zero _).symm))
    let z : ZMod p := -(x.1 - y.1) * (x.2 - y.2)⁻¹
    have hmul : algebraMap (ZMod p) (GaloisField p 2) (x.2 - y.2) * ω =
        algebraMap (ZMod p) (GaloisField p 2) (-(x.1 - y.1)) := by
      rw [map_neg]; linear_combination hlin
    have hωz : ω = algebraMap (ZMod p) (GaloisField p 2) z := by
      simp only [z, map_mul, map_neg, map_inv₀]
      rw [← map_neg, ← hmul, mul_comm (algebraMap _ _ (x.2 - y.2)), mul_assoc,
        mul_inv_cancel₀ hdbF, mul_one]
    exact hno z (hinj (by simp only [map_pow, map_add, map_mul, ← hωz]; exact hω))
  have hda : x.1 - y.1 = 0 := by
    rw [hdb, map_zero, zero_mul, add_zero] at hlin
    exact hinj (hlin.trans (map_zero _).symm)
  exact Prod.ext (sub_eq_zero.mp hda) (sub_eq_zero.mp hdb)

private lemma quadEval_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (c₀ c₁ : ZMod p)
    (hno : ∀ z : ZMod p, z ^ 2 ≠ c₀ + c₁ * z) {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    {x : ZMod p × ZMod p} (hx : x ≠ (0, 0)) : quadEval p ω x ≠ 0 :=
  fun h0 ↦ hx (quadEval_injective c₀ c₁ hno hω (h0.trans (quadEval_zero p ω).symm))

private lemma ofNat_pow_prime_galoisField (p : ℕ) [Fact (Nat.Prime p)]
    (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : GaloisField p 2) ^ p = OfNat.ofNat n := by
  rw [← map_ofNat (algebraMap (ZMod p) (GaloisField p 2)) n, ← map_pow, ZMod.pow_card,
    map_ofNat]

private lemma quad_root_omega_one_one {p : ℕ} [Fact (Nat.Prime p)]
    (hno : ∀ z : ZMod p, z ^ 2 ≠ 1 + 1 * z) :
    ∃ ω : GaloisField p 2,
      ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) 1 +
        algebraMap (ZMod p) (GaloisField p 2) 1 * ω ∧ ω ^ 2 = ω + 1 ∧ ω ≠ 0 := by
  obtain ⟨ω, hsq⟩ := exists_root_quad_galoisField (p := p) 1 1 (irreducible_quad_poly 1 1 hno)
  refine ⟨ω, hsq, by simpa [add_comm] using hsq, ?_⟩
  rw [show ω = quadEval p ω (0, 1) by simp [quadEval]]
  exact quadEval_ne_zero 1 1 hno hsq (by simp [Prod.ext_iff])

/-- Irreducibility of `X^2 + 6*X + 3` over `𝔽_7`. -/
theorem irreducible_f49_poly : Irreducible (X ^ 2 + 6 * X + 3 : (ZMod 7)[X]) := by
  have heq : (X ^ 2 + 6 * X + 3 : (ZMod 7)[X]) = X ^ 2 - C 1 * X - C 4 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_mul, ← C_neg, ← C_neg,
      show (-1 : ZMod 7) = 6 by decide, show (-4 : ZMod 7) = 3 by decide]
    simp only [map_ofNat, add_assoc]
  exact heq ▸ irreducible_quad_poly (p := 7) 4 1 (by decide)

private lemma f49_primitive_of_sq {ω : GaloisField 7 2} (hω' : ω ^ 2 = ω + 4) (hω0 : ω ≠ 0) :
    orderOf (Units.mk0 ω hω0) = 48 ∧
      ∀ x : (GaloisField 7 2)ˣ, x ∈ Subgroup.zpowers (Units.mk0 ω hω0) := by
  have hω : ω ^ 2 = algebraMap (ZMod 7) (GaloisField 7 2) 4 +
      algebraMap (ZMod 7) (GaloisField 7 2) 1 * ω := by
    rw [map_ofNat _ 4, map_one, one_mul, add_comm]; exact hω'
  let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
  have hω8 : ω ^ 8 = 3 := by
    nth_rw 1 [show ω = quadEval 7 ω (0, 1) by simp [quadEval]]
    rw [← quadEval_pow hω, show quadPow (p := 7) 4 1 (0, 1) 8 = (3, 0) by decide,
      quadEval_ofNat]
  have hpow48 : u ^ 48 = 1 := by
    ext; simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [show (48 : ℕ) = 8 * 6 by rfl, pow_mul, hω8,
      ← map_ofNat (algebraMap (ZMod 7) (GaloisField 7 2)) 3, ← map_pow,
      show (3 : ZMod 7) ^ 6 = 1 by decide, map_one]
  have hord : orderOf u = 48 := by
    by_contra hne
    have hdiv : ∀ d ∈ Nat.divisors 48, d ≠ 48 → d ∣ 24 ∨ d ∣ 16 := by decide
    have hpow : ∀ m : ℕ, quadPow (p := 7) 4 1 (3, 0) m ≠ (1, 0) → ω ^ (8 * m) ≠ 1 := by
      intro m hm heq
      rw [pow_mul, hω8, ← quadEval_ofNat 7 ω 3, ← quadEval_pow hω, ← quadEval_one 7 ω] at heq
      exact hm (quadEval_injective (p := 7) 4 1 (by decide) hω heq)
    rcases hdiv (orderOf u)
        (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hpow48, by decide⟩) hne with hd | hd
    · exact hpow 3 (by decide)
        (by simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hd))
    · exact hpow 2 (by decide)
        (by simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hd))
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_units, GaloisField.card 7 2 (by decide)]; decide
  exact ⟨hord, fun x ↦ htop ▸ Subgroup.mem_top x⟩

private lemma f9_primitive_of_sq {ω : GaloisField 3 2} (hω' : ω ^ 2 = ω + 1) (hω0 : ω ≠ 0) :
    ∀ x : (GaloisField 3 2)ˣ, x ∈ Subgroup.zpowers (Units.mk0 ω hω0) := by
  have hsq : ω ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) 1 +
      algebraMap (ZMod 3) (GaloisField 3 2) 1 * ω := by
    rw [map_one, one_mul, add_comm]; exact hω'
  let u : (GaloisField 3 2)ˣ := Units.mk0 ω hω0
  have hω4 : ω ^ 4 = 2 := by
    nth_rw 1 [show ω = quadEval 3 ω (0, 1) by simp [quadEval]]
    rw [← quadEval_pow hsq, show quadPow (p := 3) 1 1 (0, 1) 4 = (2, 0) by decide,
      quadEval_ofNat]
  have hpow8 : u ^ 8 = 1 := by
    ext; simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hω4,
      ← map_ofNat (algebraMap (ZMod 3) (GaloisField 3 2)) 2, ← map_pow,
      show (2 : ZMod 3) ^ 2 = 1 by decide, map_one]
  have hord : orderOf u = 8 := by
    by_contra hne
    have hdiv : ∀ d ∈ Nat.divisors 8, d ≠ 8 → d ∣ 4 := by decide
    have hdvd := hdiv (orderOf u)
      (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hpow8, by decide⟩) hne
    have h4 : ω ^ 4 = 1 := by
      simpa [u] using congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    rw [hω4, ← quadEval_ofNat 3 ω 2, ← quadEval_one 3 ω] at h4
    exact absurd (quadEval_injective (p := 3) 1 1 (by decide) hsq h4) (by decide)
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, Nat.card_units, GaloisField.card 3 2 (by decide)]; decide
  exact fun x ↦ htop ▸ Subgroup.mem_top x

/-- Existence of a primitive element `ω : GaloisField 7 2` satisfying `ω^2 = ω + 4` and
generating `(GaloisField 7 2)ˣ` of order `48`. -/
theorem exists_primitive_f49 :
    ∃ (ω : GaloisField 7 2) (hω0 : ω ≠ 0),
      ω ^ 2 = ω + 4 ∧
      orderOf (Units.mk0 ω hω0) = 48 ∧
      ∀ x : (GaloisField 7 2)ˣ, x ∈ Subgroup.zpowers (Units.mk0 ω hω0) := by
  obtain ⟨ω, hω⟩ := exists_root_quad_galoisField (p := 7) 4 1
    (irreducible_quad_poly (p := 7) 4 1 (by decide))
  have hω' : ω ^ 2 = ω + 4 := by
    rw [map_ofNat _ 4, map_one, one_mul, add_comm] at hω; exact hω
  have hω0 : ω ≠ 0 := by
    rw [show ω = quadEval 7 ω (0, 1) by simp [quadEval]]
    exact quadEval_ne_zero (p := 7) 4 1 (by decide) hω (by decide)
  obtain ⟨hord, hprim⟩ := f49_primitive_of_sq hω' hω0
  exact ⟨ω, hω0, hω', hord, hprim⟩

private lemma isHermitianSelfDual_gtrsPlusCode_of_quad {p n k : ℕ} [Fact (Nat.Prime p)]
    (hq : Nat.card (GaloisField p 2) = p ^ 2) (c₀ c₁ : ZMod p)
    (hno : ∀ z : ZMod p, z ^ 2 ≠ c₀ + c₁ * z) {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    {frob : ZMod p × ZMod p} (hfrob : ω ^ p = quadEval p ω frob)
    (hk1 : 1 ≤ k) (hkn : k < n) (hn : n = 2 * k)
    (α₀ v₀ : Fin n → ZMod p × ZMod p) (hdist : Function.Injective α₀)
    (hv0 : ∀ i : Fin n, v₀ i ≠ (0, 0)) (η₀ : ZMod p × ZMod p) (hη0 : η₀ ≠ (0, 0))
    (hsd : ∀ r s : Fin k,
      (∑ i : Fin n, quadEval p ω
        (quadMul c₀ c₁ (quadFrob c₀ c₁ frob (quadGEntry c₀ c₁ α₀ v₀ k η₀ r i))
          (quadGEntry c₀ c₁ α₀ v₀ k η₀ s i))) = 0) :
    let α : Fin n → GaloisField p 2 := fun i ↦ quadEval p ω (α₀ i)
    let v : Fin n → (GaloisField p 2)ˣ := fun i ↦
      Units.mk0 (quadEval p ω (v₀ i)) (quadEval_ne_zero c₀ c₁ hno hω (hv0 i))
    let η : (GaloisField p 2)ˣ :=
      Units.mk0 (quadEval p ω η₀) (quadEval_ne_zero c₀ c₁ hno hω hη0)
    Submodule.IsHermitianSelfDual p hq (gtrsPlusCode α v k η) := by
  classical
  intro α v η
  have hα : Function.Injective α := (quadEval_injective c₀ c₁ hno hω).comp hdist
  have hdim : Module.finrank (GaloisField p 2) (gtrsPlusCode α v k η) = k :=
    finrank_gtrsPlusCode hα v hk1 (by simpa using hkn) η
  rw [Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq hq]
  refine ⟨?_, by rw [hdim, Fintype.card_fin]; omega⟩
  rw [gtrsPlusCode_def, ← generatedBy_tgrsGeneratorMatrix,
    Submodule.isHermitianSelfOrthogonal_iff hq]
  let G := tgrsGeneratorMatrix α v k (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ k - 1)
    (fun _ : Fin 1 ↦ η)
  have hgram : ∀ r s : Fin k, CodingTheory.hermitianInner p (G.row r) (G.row s) = 0 := by
    intro r s
    have hgEntry : ∀ (r' : Fin k) (i : Fin n),
        G r' i = quadEval p ω (quadGEntry c₀ c₁ α₀ v₀ k η₀ r' i) := by
      intro r' i; dsimp [G]; rw [tgrsGeneratorMatrix_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Nat.sub_add_cancel hk1, v, α, η, Units.val_mk0, quadGEntry]
      split_ifs <;> simp [quadEval_mul hω, quadEval_add, quadEval_pow hω]
    rw [CodingTheory.hermitianInner_def]
    have hsum : (∑ i : Fin n, G.row r i ^ p * G.row s i) =
        ∑ i : Fin n, quadEval p ω
          (quadMul c₀ c₁ (quadFrob c₀ c₁ frob (quadGEntry c₀ c₁ α₀ v₀ k η₀ r i))
            (quadGEntry c₀ c₁ α₀ v₀ k η₀ s i)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.row_apply, hgEntry, quadEval_mul hω, quadEval_pow_prime hω hfrob]
    rw [hsum, hsd r s]
  have hsumL : ∀ (s : Finset (Fin k)) (f : Fin k → Fin n → GaloisField p 2) y,
      CodingTheory.hermitianInner p (∑ r ∈ s, f r) y =
        ∑ r ∈ s, CodingTheory.hermitianInner p (f r) y := fun s f y ↦ by
    induction s using Finset.induction_on with
    | empty => simp [CodingTheory.hermitianInner_zero_left hq]
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs, CodingTheory.hermitianInner_add_left hq, ih, Finset.sum_insert hrs]
  have hsumR : ∀ x (s : Finset (Fin k)) (g : Fin k → Fin n → GaloisField p 2),
      CodingTheory.hermitianInner p x (∑ r ∈ s, g r) =
        ∑ r ∈ s, CodingTheory.hermitianInner p x (g r) := fun x s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp [CodingTheory.hermitianInner_zero_right]
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs, CodingTheory.hermitianInner_add_right, ih, Finset.sum_insert hrs]
  have hrow : ∀ a : Fin k → GaloisField p 2, a ᵥ* G = ∑ r : Fin k, a r • G.row r := fun a ↦ by
    ext i; simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, smul_eq_mul]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
  rw [hrow, hrow, hsumL]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [CodingTheory.hermitianInner_smul_left, hsumR]
  have hz : (∑ s : Fin k, CodingTheory.hermitianInner p (G.row r) (b s • G.row s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by rw [CodingTheory.hermitianInner_smul_right, hgram r s, mul_zero]
  rw [hz, mul_zero]

end QuadBridge

/-! ### Example 1 / Table 1 over `GaloisField 7 2` -/

section Table1

private def f49Pow (x : ZMod 7 × ZMod 7) (m : ℕ) : ZMod 7 × ZMod 7 :=
  quadPow (p := 7) 4 1 x m
private def row1Alpha0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
private def row1V0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![f49Pow (0, 1) 4, (1, 0), f49Pow (0, 1) 11, (3, 0), f49Pow (0, 1) 9, (0, 1)]
private def row1Etas0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![f49Pow (0, 1) 4, f49Pow (0, 1) 12, f49Pow (0, 1) 20,
    f49Pow (0, 1) 28, f49Pow (0, 1) 36, f49Pow (0, 1) 44]
private def row2Alpha0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(0, 1), f49Pow (0, 1) 2, f49Pow (0, 1) 5,
    f49Pow (0, 1) 11, f49Pow (0, 1) 31, f49Pow (0, 1) 36]
private def row2V0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![f49Pow (0, 1) 2, f49Pow (0, 1) 5, f49Pow (0, 1) 6,
    f49Pow (0, 1) 10, (0, 1), f49Pow (0, 1) 3]
private def row2Etas0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![f49Pow (0, 1) 17, f49Pow (0, 1) 23, f49Pow (0, 1) 27,
    f49Pow (0, 1) 38, (5, 0), f49Pow (0, 1) 45]
private def row4Alpha0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![f49Pow (0, 1) 4, f49Pow (0, 1) 28, f49Pow (0, 1) 20,
    f49Pow (0, 1) 44, f49Pow (0, 1) 12, f49Pow (0, 1) 36]
private def row4V0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(0, 1), f49Pow (0, 1) 10, f49Pow (0, 1) 3, (1, 0), f49Pow (0, 1) 2, f49Pow (0, 1) 11]
private def row4Etas0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
private def row5Alpha0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(0, 1), f49Pow (0, 1) 25, (0, 0), f49Pow (0, 1) 17, f49Pow (0, 1) 41, f49Pow (0, 1) 9]
private def row5V0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![f49Pow (0, 1) 2, (1, 0), f49Pow (0, 1) 5, f49Pow (0, 1) 3, f49Pow (0, 1) 4, (0, 1)]
private def row5Etas0 : Fin 6 → ZMod 7 × ZMod 7 :=
  ![(3, 0), f49Pow (0, 1) 14, f49Pow (0, 1) 17,
    f49Pow (0, 1) 18, f49Pow (0, 1) 29, f49Pow (0, 1) 36]

private lemma f49_sq_norm {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4) :
    ω ^ 2 = algebraMap (ZMod 7) (GaloisField 7 2) 4 +
      algebraMap (ZMod 7) (GaloisField 7 2) 1 * ω := by
  rw [map_ofNat _ 4, map_one, one_mul, add_comm]; exact hω

private lemma f49_frob_norm {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4) :
    ω ^ 7 = quadEval 7 ω (1, 6) := by
  nth_rw 1 [show ω = quadEval 7 ω (0, 1) by simp [quadEval]]
  rw [← quadEval_pow (f49_sq_norm hω),
    show quadPow (p := 7) 4 1 (0, 1) 7 = (1, 6) by decide]

private lemma f49_ne_zero_of_sq {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4) : ω ≠ 0 := by
  rw [show ω = quadEval 7 ω (0, 1) by simp [quadEval]]
  exact quadEval_ne_zero (p := 7) 4 1 (by decide) (f49_sq_norm hω) (by decide)

private lemma f49_ofNat_ne_zero {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (n : ℕ) [n.AtLeastTwo] (hn : ((OfNat.ofNat n : ZMod 7), (0 : ZMod 7)) ≠ (0, 0)) :
    (OfNat.ofNat n : GaloisField 7 2) ≠ 0 := by
  rw [← quadEval_ofNat 7 ω n]
  exact quadEval_ne_zero (p := 7) 4 1 (by decide) (f49_sq_norm hω) hn

private lemma f49_pow_eq_quadEval {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4) (m : ℕ) :
    ω ^ m = quadEval 7 ω (f49Pow (0, 1) m) := by
  have h1 : ω = quadEval 7 ω (0, 1) := by simp [quadEval]
  rw [f49Pow, quadEval_pow (f49_sq_norm hω), ← h1]

private lemma f49_table_sd {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2)
    (α₀ v₀ : Fin 6 → ZMod 7 × ZMod 7) (η₀ : ZMod 7 × ZMod 7)
    (hdist : ∀ i j : Fin 6, α₀ i = α₀ j → i = j)
    (hv0 : ∀ i : Fin 6, v₀ i ≠ (0, 0)) (hη0 : η₀ ≠ (0, 0))
    (hsd : ∀ r s, quadSum6 (fun i ↦ quadMul (p := 7) 4 1
      (quadFrob (p := 7) 4 1 (1, 6) (quadGEntry (p := 7) 4 1 α₀ v₀ 3 η₀ r i))
      (quadGEntry (p := 7) 4 1 α₀ v₀ 3 η₀ s i)) = (0, 0)) :
    let hsq := f49_sq_norm hω
    let α' : Fin 6 → GaloisField 7 2 := fun i ↦ quadEval 7 ω (α₀ i)
    let v' : Fin 6 → (GaloisField 7 2)ˣ := fun i ↦
      Units.mk0 (quadEval 7 ω (v₀ i)) (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (hv0 i))
    let η' : (GaloisField 7 2)ˣ :=
      Units.mk0 (quadEval 7 ω η₀) (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq hη0)
    Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α' v' 3 η') := by
  refine isHermitianSelfDual_gtrsPlusCode_of_quad (p := 7) (n := 6) (k := 3) hq 4 1
    (by decide) (f49_sq_norm hω) (f49_frob_norm hω) (by decide) (by decide) rfl α₀ v₀
    hdist hv0 η₀ hη0 fun r s ↦ ?_
  rw [← quadEval_sum6, hsd r s, quadEval_zero]

private lemma f49_table_mds_mem {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)]
    (α₀ v₀ etas₀ : Fin 6 → ZMod 7 × ZMod 7)
    (hdist : ∀ i j : Fin 6, α₀ i = α₀ j → i = j)
    (hv0 : ∀ i : Fin 6, v₀ i ≠ (0, 0)) (hetas0 : ∀ j : Fin 6, etas₀ j ≠ (0, 0))
    (hsd : ∀ j r s, quadSum6 (fun i ↦ quadMul (p := 7) 4 1
      (quadFrob (p := 7) 4 1 (1, 6) (quadGEntry (p := 7) 4 1 α₀ v₀ 3 (etas₀ j) r i))
      (quadGEntry (p := 7) 4 1 α₀ v₀ 3 (etas₀ j) s i)) = (0, 0))
    (hmds : ∀ (j a b c : Fin 6), a ≠ b → a ≠ c → b ≠ c →
      quadMul (p := 7) 4 1 (etas₀ j) (quadAdd (α₀ a) (quadAdd (α₀ b) (α₀ c))) ≠ (-1, 0))
    (α : Fin 6 → GaloisField 7 2) (v : Fin 6 → (GaloisField 7 2)ˣ)
    (hα_eq : α = fun i ↦ quadEval 7 ω (α₀ i))
    (hv_eq : ∀ i : Fin 6, (v i : GaloisField 7 2) = quadEval 7 ω (v₀ i))
    (η₀ η₁ η₂ η₃ η₄ η₅ η : (GaloisField 7 2)ˣ)
    (hη : η ∈ ({η₀, η₁, η₂, η₃, η₄, η₅} : Finset (GaloisField 7 2)ˣ))
    (hηs : ∀ j : Fin 6, (![η₀, η₁, η₂, η₃, η₄, η₅] j : GaloisField 7 2) = quadEval 7 ω (etas₀ j)) :
    Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧
      IsMDS (gtrsPlusCode α v 3 η) ∧
      Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
      (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 4 := by
  have hex : ∃ j : Fin 6, (η : GaloisField 7 2) = quadEval 7 ω (etas₀ j) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hη
    rcases hη with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, hηs 0⟩
    · exact ⟨1, hηs 1⟩
    · exact ⟨2, hηs 2⟩
    · exact ⟨3, hηs 3⟩
    · exact ⟨4, hηs 4⟩
    · exact ⟨5, hηs 5⟩
  obtain ⟨j, hj⟩ := hex
  have hsq := f49_sq_norm hω
  let α' : Fin 6 → GaloisField 7 2 := fun i ↦ quadEval 7 ω (α₀ i)
  let v' : Fin 6 → (GaloisField 7 2)ˣ := fun i ↦
    Units.mk0 (quadEval 7 ω (v₀ i)) (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (hv0 i))
  let η' : (GaloisField 7 2)ˣ :=
    Units.mk0 (quadEval 7 ω (etas₀ j)) (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (hetas0 j))
  rw [hα_eq, (funext fun i ↦ Units.ext (hv_eq i) : v = v'), (Units.ext hj : η = η')]
  have hα : Function.Injective α' := (quadEval_injective (p := 7) 4 1 (by decide) hsq).comp hdist
  have hSD := f49_table_sd hω hq α₀ v₀ (etas₀ j) hdist hv0 (hetas0 j) (hsd j)
  have hM : IsMDS (gtrsPlusCode α' v' 3 η') := by
    rw [isMDS_gtrsPlusCode_iff hα v' (k := 3) (by decide) (by decide)]
    intro s hs heq
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
    apply hmds j a b c hab hac hbc
    apply quadEval_injective (p := 7) 4 1 (by decide) hsq
    rw [quadEval_mul hsq, quadEval_add, quadEval_add, quadEval_neg_one]
    simpa [α', η', Finset.sum_insert, hab, hac, hbc, add_assoc] using heq
  have hdim := finrank_gtrsPlusCode hα v' (k := 3) (by decide) (by decide) η'
  exact ⟨hSD, hM, hdim, by rw [hM.hammingMinDist_eq, hdim, Fintype.card_fin]⟩

private lemma f49_table_nmds_mem {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)]
    (α₀ v₀ : Fin 6 → ZMod 7 × ZMod 7) (η₀ : ZMod 7 × ZMod 7)
    (hdist : ∀ i j : Fin 6, α₀ i = α₀ j → i = j)
    (hv0 : ∀ i : Fin 6, v₀ i ≠ (0, 0)) (hη0 : η₀ ≠ (0, 0))
    (hsd : ∀ r s, quadSum6 (fun i ↦ quadMul (p := 7) 4 1
      (quadFrob (p := 7) 4 1 (1, 6) (quadGEntry (p := 7) 4 1 α₀ v₀ 3 η₀ r i))
      (quadGEntry (p := 7) 4 1 α₀ v₀ 3 η₀ s i)) = (0, 0))
    (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwit : quadMul (p := 7) 4 1 η₀ (quadAdd (α₀ a) (quadAdd (α₀ b) (α₀ c))) = (-1, 0))
    (α : Fin 6 → GaloisField 7 2) (v : Fin 6 → (GaloisField 7 2)ˣ)
    (hα_eq : α = fun i ↦ quadEval 7 ω (α₀ i))
    (hv_eq : ∀ i : Fin 6, (v i : GaloisField 7 2) = quadEval 7 ω (v₀ i))
    (η : (GaloisField 7 2)ˣ) (hη : (η : GaloisField 7 2) = quadEval 7 ω η₀) :
    Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧
      IsNMDS (gtrsPlusCode α v 3 η) ∧
      Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
      (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 3 := by
  have hsq := f49_sq_norm hω
  let α' : Fin 6 → GaloisField 7 2 := fun i ↦ quadEval 7 ω (α₀ i)
  let v' : Fin 6 → (GaloisField 7 2)ˣ := fun i ↦
    Units.mk0 (quadEval 7 ω (v₀ i)) (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (hv0 i))
  let η' : (GaloisField 7 2)ˣ :=
    Units.mk0 (quadEval 7 ω η₀) (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq hη0)
  rw [hα_eq, (funext fun i ↦ Units.ext (hv_eq i) : v = v'), (Units.ext hη : η = η')]
  have hα : Function.Injective α' := (quadEval_injective (p := 7) 4 1 (by decide) hsq).comp hdist
  have hSD := f49_table_sd hω hq α₀ v₀ η₀ hdist hv0 hη0 hsd
  have hN : IsNMDS (gtrsPlusCode α' v' 3 η') := by
    rw [isNMDS_gtrsPlusCode_iff hα v' (k := 3) (by decide) (by decide)]
    refine ⟨{a, b, c}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    · have hev := congrArg (quadEval 7 ω) hwit
      rw [quadEval_mul hsq, quadEval_add, quadEval_add, quadEval_neg_one] at hev
      simpa [α', η', Finset.sum_insert, hab, hac, hbc, add_assoc] using hev
  have hdim := finrank_gtrsPlusCode hα v' (k := 3) (by decide) (by decide) η'
  exact ⟨hSD, hN, hdim, by rw [hN.hammingMinDist_eq, hdim, Fintype.card_fin]⟩

/-- Example 1, Table 1, Row 1 (Class I, `a = 0`, `[6, 3, 4]` Hermitian self-dual MDS codes over
`GaloisField 7 2` for all 6 listed values of `η`). -/
theorem example1_table1_row1 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0) (h3 : (3 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let u3 : (GaloisField 7 2)ˣ := Units.mk0 3 h3
      let α : Fin 6 → GaloisField 7 2 := ![1, 2, 3, 4, 5, 6]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 4, 1, u ^ 11, u3, u ^ 9, u]
      ∀ η ∈ ({u ^ 4, u ^ 12, u ^ 20, u ^ 28, u ^ 36, u ^ 44} : Finset (GaloisField 7 2)ˣ),
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧ IsMDS (gtrsPlusCode α v 3 η) ∧
          Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
          (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 4 := by
  refine ⟨f49_ne_zero_of_sq hω, f49_ofNat_ne_zero hω 3 (by decide), ?_⟩
  intro u u3 α v η hη
  exact f49_table_mds_mem hω hq row1Alpha0 row1V0 row1Etas0 (by decide) (by decide) (by decide)
    (by decide) (by decide) α v
    (by ext i; fin_cases i <;> simp [α, row1Alpha0, quadEval, map_ofNat])
    (fun i ↦ by fin_cases i <;> simp [v, u, u3, row1V0, f49_pow_eq_quadEval hω, quadEval,
      map_ofNat])
    _ _ _ _ _ _ η hη (fun j ↦ by fin_cases j <;> simp [u, row1Etas0, f49_pow_eq_quadEval hω])

/-- Example 1, Table 1, Row 2 (Class I, `a ≠ 0`, `[6, 3, 4]` Hermitian self-dual MDS codes over
`GaloisField 7 2` for all 6 listed values of `η`). -/
theorem example1_table1_row2 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0) (h5 : (5 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let u5 : (GaloisField 7 2)ˣ := Units.mk0 5 h5
      let α : Fin 6 → GaloisField 7 2 := ![ω, ω ^ 2, ω ^ 5, ω ^ 11, ω ^ 31, ω ^ 36]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 2, u ^ 5, u ^ 6, u ^ 10, u, u ^ 3]
      ∀ η ∈ ({u ^ 17, u ^ 23, u ^ 27, u ^ 38, u5, u ^ 45} : Finset (GaloisField 7 2)ˣ),
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧ IsMDS (gtrsPlusCode α v 3 η) ∧
          Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
          (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 4 := by
  refine ⟨f49_ne_zero_of_sq hω, f49_ofNat_ne_zero hω 5 (by decide), ?_⟩
  intro u u5 α v η hη
  exact f49_table_mds_mem hω hq row2Alpha0 row2V0 row2Etas0 (by decide) (by decide) (by decide)
    (by decide) (by decide) α v
    (by ext i; fin_cases i <;> simp [α, row2Alpha0, f49_pow_eq_quadEval hω, quadEval])
    (fun i ↦ by fin_cases i <;> simp [v, u, row2V0, f49_pow_eq_quadEval hω, quadEval])
    _ _ _ _ _ _ η hη
    (fun j ↦ by fin_cases j <;> simp [u, u5, row2Etas0, f49_pow_eq_quadEval hω, quadEval,
      map_ofNat])

/-- Example 1, Table 1, Row 3 (Class I, `a ≠ 0`, `[6, 3, 3]` Hermitian self-dual NMDS code over
`GaloisField 7 2` for `η = ω^26`). -/
theorem example1_table1_row3 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let α : Fin 6 → GaloisField 7 2 := ![ω, ω ^ 2, ω ^ 5, ω ^ 11, ω ^ 31, ω ^ 36]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 2, u ^ 5, u ^ 6, u ^ 10, u, u ^ 3]
      let η : (GaloisField 7 2)ˣ := u ^ 26
      Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧ IsNMDS (gtrsPlusCode α v 3 η) ∧
        Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
        (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 3 := by
  refine ⟨f49_ne_zero_of_sq hω, ?_⟩
  intro u α v η
  exact f49_table_nmds_mem hω hq row2Alpha0 row2V0 (f49Pow (0, 1) 26)
    (by decide) (by decide) (by decide) (by decide) 0 2 3 (by decide) (by decide) (by decide)
    (by decide) α v
    (by ext i; fin_cases i <;> simp [α, row2Alpha0, f49_pow_eq_quadEval hω, quadEval])
    (fun i ↦ by fin_cases i <;> simp [v, u, row2V0, f49_pow_eq_quadEval hω, quadEval])
    η (by simp [η, u, f49_pow_eq_quadEval hω])

/-- Example 1, Table 1, Row 4 (Class II, `a = 0`, `[6, 3, 4]` Hermitian self-dual MDS codes over
`GaloisField 7 2` for all 6 listed values of `η ∈ {1, 2, 3, 4, 5, 6}`). -/
theorem example1_table1_row4 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0) (h2 : (2 : GaloisField 7 2) ≠ 0) (h3 : (3 : GaloisField 7 2) ≠ 0)
      (h4 : (4 : GaloisField 7 2) ≠ 0) (h5 : (5 : GaloisField 7 2) ≠ 0)
      (h6 : (6 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let α : Fin 6 → GaloisField 7 2 := ![ω ^ 4, ω ^ 28, ω ^ 20, ω ^ 44, ω ^ 12, ω ^ 36]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u, u ^ 10, u ^ 3, 1, u ^ 2, u ^ 11]
      ∀ η ∈ ({1, Units.mk0 2 h2, Units.mk0 3 h3, Units.mk0 4 h4, Units.mk0 5 h5,
        Units.mk0 6 h6} : Finset (GaloisField 7 2)ˣ),
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧ IsMDS (gtrsPlusCode α v 3 η) ∧
          Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
          (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 4 := by
  refine ⟨f49_ne_zero_of_sq hω, f49_ofNat_ne_zero hω 2 (by decide),
    f49_ofNat_ne_zero hω 3 (by decide), f49_ofNat_ne_zero hω 4 (by decide),
    f49_ofNat_ne_zero hω 5 (by decide), f49_ofNat_ne_zero hω 6 (by decide), ?_⟩
  intro u α v η hη
  exact f49_table_mds_mem hω hq row4Alpha0 row4V0 row4Etas0 (by decide) (by decide) (by decide)
    (by decide) (by decide) α v
    (by ext i; fin_cases i <;> simp [α, row4Alpha0, f49_pow_eq_quadEval hω])
    (fun i ↦ by fin_cases i <;> simp [v, u, row4V0, f49_pow_eq_quadEval hω, quadEval])
    _ _ _ _ _ _ η hη (fun j ↦ by fin_cases j <;> simp [row4Etas0, quadEval, map_ofNat])

/-- Example 1, Table 1, Row 5 (Class II, `a ≠ 0`, `[6, 3, 4]` Hermitian self-dual MDS codes over
`GaloisField 7 2` for all 6 listed values of `η`). -/
theorem example1_table1_row5 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0) (h3 : (3 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let u3 : (GaloisField 7 2)ˣ := Units.mk0 3 h3
      let α : Fin 6 → GaloisField 7 2 := ![ω, ω ^ 25, 0, ω ^ 17, ω ^ 41, ω ^ 9]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 2, 1, u ^ 5, u ^ 3, u ^ 4, u]
      ∀ η ∈ ({u3, u ^ 14, u ^ 17, u ^ 18, u ^ 29, u ^ 36} : Finset (GaloisField 7 2)ˣ),
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧ IsMDS (gtrsPlusCode α v 3 η) ∧
          Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
          (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 4 := by
  refine ⟨f49_ne_zero_of_sq hω, f49_ofNat_ne_zero hω 3 (by decide), ?_⟩
  intro u u3 α v η hη
  exact f49_table_mds_mem hω hq row5Alpha0 row5V0 row5Etas0 (by decide) (by decide) (by decide)
    (by decide) (by decide) α v
    (by ext i; fin_cases i <;> simp [α, row5Alpha0, f49_pow_eq_quadEval hω, quadEval])
    (fun i ↦ by fin_cases i <;> simp [v, u, row5V0, f49_pow_eq_quadEval hω, quadEval])
    _ _ _ _ _ _ η hη
    (fun j ↦ by fin_cases j <;> simp [u, u3, row5Etas0, f49_pow_eq_quadEval hω, quadEval,
      map_ofNat])

/-- Example 1, Table 1, Row 6 (Class II, `a ≠ 0`, `[6, 3, 3]` Hermitian self-dual NMDS code over
`GaloisField 7 2` for `η = ω^31`). -/
theorem example1_table1_row6 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let α : Fin 6 → GaloisField 7 2 := ![ω, ω ^ 25, 0, ω ^ 17, ω ^ 41, ω ^ 9]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 2, 1, u ^ 5, u ^ 3, u ^ 4, u]
      let η : (GaloisField 7 2)ˣ := u ^ 31
      Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧ IsNMDS (gtrsPlusCode α v 3 η) ∧
        Module.finrank (GaloisField 7 2) (gtrsPlusCode α v 3 η) = 3 ∧
        (gtrsPlusCode α v 3 η : Set (Fin 6 → GaloisField 7 2)).hammingMinDist = 3 := by
  refine ⟨f49_ne_zero_of_sq hω, ?_⟩
  intro u α v η
  exact f49_table_nmds_mem hω hq row5Alpha0 row5V0 (f49Pow (0, 1) 31)
    (by decide) (by decide) (by decide) (by decide) 0 1 4 (by decide) (by decide) (by decide)
    (by decide) α v
    (by ext i; fin_cases i <;> simp [α, row5Alpha0, f49_pow_eq_quadEval hω, quadEval])
    (fun i ↦ by fin_cases i <;> simp [v, u, row5V0, f49_pow_eq_quadEval hω, quadEval])
    η (by simp [η, u, f49_pow_eq_quadEval hω])

end Table1

/-! ### Verified Case-1 counterexamples and proof-step witnesses -/

section Counterexamples

private lemma eq_of_twisted_eval_eq_on_succ {F : Type*} [Field F] {m : ℕ}
    {α : Fin (m + 1) → F} (hα : Function.Injective α)
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∈ Polynomial.degreeLT F m)
    (hg₂ : g₂ ∈ Polynomial.degreeLT F m) (c₁ c₂ : F)
    (heval : ∀ i : Fin (m + 1),
      (g₁ + C c₁ * X ^ m).eval (α i) = (g₂ + C c₂ * X ^ m).eval (α i)) :
    g₁ = g₂ ∧ c₁ = c₂ := by
  classical
  let P₁ : F[X] := g₁ + C c₁ * X ^ m
  let P₂ : F[X] := g₂ + C c₂ * X ^ m
  have hdeg : ∀ g ∈ Polynomial.degreeLT F m, ∀ c : F, (g + C c * X ^ m).natDegree ≤ m :=
    fun g hg c ↦ (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.mp hg).le)
      (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hP0 : P₁ - P₂ = 0 := by
    by_contra hne
    have himg : Finset.image α Finset.univ ⊆ (P₁ - P₂).roots.toFinset := by
      intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [P₁, P₂, Polynomial.eval_sub, heval i, sub_self]
    have hle : m + 1 ≤ (P₁ - P₂).natDegree := by
      calc m + 1 = (Finset.image α Finset.univ).card := by
            rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin]
        _ ≤ (P₁ - P₂).roots.toFinset.card := Finset.card_le_card himg
        _ ≤ Multiset.card (P₁ - P₂).roots := Multiset.toFinset_card_le _
        _ ≤ (P₁ - P₂).natDegree := Polynomial.card_roots' (P₁ - P₂)
    have hsub :=
      (Polynomial.natDegree_sub_le P₁ P₂).trans (max_le (hdeg g₁ hg₁ c₁) (hdeg g₂ hg₂ c₂))
    omega
  have hP12 : P₁ = P₂ := sub_eq_zero.mp hP0
  have hc : c₁ = c₂ := by
    have hcoeff := congrArg (fun p : F[X] ↦ p.coeff m) hP12
    simpa [P₁, P₂, Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hg₁),
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hg₂)] using hcoeff
  exact ⟨add_right_cancel (by simpa [P₁, P₂, hc] using hP12 : g₁ + C c₁ * X ^ m =
    g₂ + C c₁ * X ^ m),
    hc⟩

/-- Case-1 counterexample to the literal `g_{n-k-1} ≠ 0` restriction in Corollary 3
(`Duality_of_generalized_twisted_Reed-Solomon_codes.tex:250, 647, 672, 712-746`) over
`GaloisField 3 2` (`q = 3, n = 4, k = 1`). -/
theorem counterexample_corollary3_nonzero_leading :
    ∃ (ω : GaloisField 3 2) (hω0 : ω ≠ 0),
      ω ^ 2 = ω + 1 ∧
      (∀ x : (GaloisField 3 2)ˣ, x ∈ Subgroup.zpowers (Units.mk0 ω hω0)) ∧
      Nat.card (GaloisField 3 2) = 3 ^ 2 ∧
      Nat.Coprime 4 3 ∧
      (1 ≤ 1 ∧ 1 < 4 ∧ 4 ≤ 3 ^ 2) ∧
      let α : Fin 4 → GaloisField 3 2 := ![0, 1, 2, ω]
      let η : (GaloisField 3 2)ˣ := 1
      ∃ (hα : Function.Injective α),
        1 + (∑ i : Fin 4, α i) * (η : GaloisField 3 2) ≠ 0 ∧
        (η : GaloisField 3 2) ≠ -(∑ i : Fin 4, α i)⁻¹ ∧
        (0 ∈ (gtrsPlusCode α 1 1 η).euclideanDual ∧
          ¬ ∃ g ∈ Polynomial.degreeLT (GaloisField 3 2) 3, g.coeff 2 ≠ 0 ∧
            ∀ i : Fin 4, (grsNodalUnit hα i : GaloisField 3 2) *
              (g + C ((-(η : GaloisField 3 2) /
                (1 + (∑ j : Fin 4, α j) * (η : GaloisField 3 2))) *
                g.coeff 2) * X ^ 3).eval (α i) = 0) ∧
        (let u : Fin 4 → GaloisField 3 2 := fun i ↦ (grsNodalUnit hα i : GaloisField 3 2);
          u ≠ 0 ∧ u ∈ (gtrsPlusCode α 1 1 η).euclideanDual ∧
          ¬ ∃ g ∈ Polynomial.degreeLT (GaloisField 3 2) 3, g.coeff 2 ≠ 0 ∧
            ∀ i : Fin 4, (grsNodalUnit hα i : GaloisField 3 2) *
              (g + C ((-(η : GaloisField 3 2) /
                (1 + (∑ j : Fin 4, α j) * (η : GaloisField 3 2))) *
                g.coeff 2) * X ^ 3).eval (α i) = u i) := by
  obtain ⟨ω, hsq, hω', hω0⟩ := quad_root_omega_one_one (p := 3) (by decide)
  have hprim := f9_primitive_of_sq hω' hω0
  have hcard : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  refine ⟨ω, hω0, hω', hprim, hcard, by decide, by decide, ?_⟩
  intro α η
  let α₀ : Fin 4 → ZMod 3 × ZMod 3 := ![(0, 0), (1, 0), (2, 0), (0, 1)]
  have hα_eq : α = fun i ↦ quadEval 3 ω (α₀ i) := by
    ext i; fin_cases i <;> simp [α, α₀, quadEval, map_ofNat]
  have hα : Function.Injective α :=
    hα_eq ▸ (quadEval_injective (p := 3) 1 1 (by decide) hsq).comp (by decide)
  have hne : 1 + (∑ i : Fin 4, α i) * (η : GaloisField 3 2) ≠ 0 := by
    have hsum : ∑ i : Fin 4, α i = ω := by
      rw [hα_eq, ← quadEval_sum4, show quadSum4 α₀ = (0, 1) by decide]; simp [quadEval]
    rw [hsum, Units.val_one, mul_one]
    rw [show (1 : GaloisField 3 2) + ω = quadEval 3 ω (1, 1) by simp [quadEval]]
    exact quadEval_ne_zero (p := 3) 1 1 (by decide) hsq (by decide)
  have hne_inv : (η : GaloisField 3 2) ≠ -(∑ i : Fin 4, α i)⁻¹ :=
    (ne_neg_sum_inv_iff α η).mpr hne
  refine ⟨hα, hne, hne_inv, ⟨Submodule.zero_mem _, ?_⟩, ?_⟩
  · rintro ⟨g, hg, hg2, hgeval⟩
    obtain ⟨rfl, _⟩ := eq_of_twisted_eval_eq_on_succ hα hg (Submodule.zero_mem _) _ 0 fun i ↦ by
      simpa using (Units.mul_right_eq_zero (grsNodalUnit hα i)).mp (hgeval i)
    exact hg2 rfl
  · intro u
    have hc2 : (1 : (GaloisField 3 2)[X]).coeff 2 = 0 := by simp [Polynomial.coeff_one]
    have hu_mem : u ∈ (gtrsPlusCode α 1 1 η).euclideanDual := by
      rw [mem_euclideanDual_gtrsPlusCode_one hα (by decide) (by decide) η hne]
      exact ⟨1, Polynomial.mem_degreeLT.mpr (Polynomial.degree_one.trans_lt (by decide)),
        fun i ↦ by simp [u, Fintype.card_fin, hc2]⟩
    refine ⟨fun h ↦ (grsNodalUnit hα 0).ne_zero (congrFun h 0), hu_mem, ?_⟩
    rintro ⟨g, hg, hg2, hgeval⟩
    obtain ⟨rfl, _⟩ := eq_of_twisted_eval_eq_on_succ hα hg
      (Polynomial.mem_degreeLT.mpr (Polynomial.degree_one.trans_lt (by decide))) _ 0 fun i ↦
      mul_left_cancel₀ (grsNodalUnit hα i).ne_zero (by simpa [u] using hgeval i)
    exact hg2 hc2

/-- Case-1 counterexample to the literal `g_{k-1} ≠ 0` condition in Theorem 4
(`Duality_of_generalized_twisted_Reed-Solomon_codes.tex:250, 647, 752-768`). -/
theorem counterexample_theorem4_nonzero_leading {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) :
    ∃ (hω0 : ω ≠ 0) (h3 : (3 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let u3 : (GaloisField 7 2)ˣ := Units.mk0 3 h3
      let α : Fin 6 → GaloisField 7 2 := ![1, 2, 3, 4, 5, 6]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 4, 1, u ^ 11, u3, u ^ 9, u]
      let η : (GaloisField 7 2)ˣ := u ^ 4
      Nat.Coprime 6 7 ∧
      (1 ≤ 3 ∧ 3 < 6 ∧ 6 = 2 * 3 ∧ 6 ≤ 7 ^ 2) ∧
      (∀ x : (GaloisField 7 2)ˣ, x ∈ Subgroup.zpowers u) ∧
      ∃ (hα : Function.Injective α),
        1 + (∑ i : Fin 6, α i) * (η : GaloisField 7 2) ≠ 0 ∧
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧
        (¬ ∃ g ∈ Polynomial.degreeLT (GaloisField 7 2) 3, g.coeff 2 ≠ 0 ∧
          ∀ i : Fin 6, (v i : GaloisField 7 2) ^ 8 *
            (((0 : (GaloisField 7 2)[X]) + C ((η : GaloisField 7 2) *
              (0 : (GaloisField 7 2)[X]).coeff 2) * X ^ 3).eval (α i)) ^ 7 =
            (grsNodalUnit hα i : GaloisField 7 2) *
              (g + C ((-(η : GaloisField 7 2) /
                (1 + (∑ j : Fin 6, α j) * (η : GaloisField 7 2))) *
                g.coeff 2) * X ^ 3).eval (α i)) ∧
        (¬ ∃ g ∈ Polynomial.degreeLT (GaloisField 7 2) 3, g.coeff 2 ≠ 0 ∧
          ∀ i : Fin 6, (v i : GaloisField 7 2) ^ 8 *
            (((1 : (GaloisField 7 2)[X]) + C ((η : GaloisField 7 2) *
              (1 : (GaloisField 7 2)[X]).coeff 2) * X ^ 3).eval (α i)) ^ 7 =
            (grsNodalUnit hα i : GaloisField 7 2) *
              (g + C ((-(η : GaloisField 7 2) /
                (1 + (∑ j : Fin 6, α j) * (η : GaloisField 7 2))) *
                g.coeff 2) * X ^ 3).eval (α i)) := by
  classical
  obtain ⟨hω0, h3, hrow1⟩ := example1_table1_row1 hω hq
  refine ⟨hω0, h3, ?_⟩
  intro u u3 α v η
  have hprim : ∀ x : (GaloisField 7 2)ˣ, x ∈ Subgroup.zpowers u :=
    (f49_primitive_of_sq hω hω0).2
  have hsq := f49_sq_norm hω
  have hα_eq : α = fun i ↦ quadEval 7 ω (row1Alpha0 i) := by
    ext i; fin_cases i <;> simp [α, row1Alpha0, quadEval, map_ofNat]
  have hα : Function.Injective α :=
    hα_eq ▸ (quadEval_injective (p := 7) 4 1 (by decide) hsq).comp (by decide)
  have hne : 1 + (∑ i : Fin 6, α i) * (η : GaloisField 7 2) ≠ 0 := by
    have hsum : ∑ i : Fin 6, α i = 0 := by
      rw [hα_eq, ← quadEval_sum6, show quadSum6 row1Alpha0 = (0, 0) by decide, quadEval_zero]
    simp [hsum]
  have hSD : Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) :=
    (hrow1 η (Finset.mem_insert_self _ _)).1
  let α4 : Fin 4 → GaloisField 7 2 := fun i ↦ α ⟨i, by omega⟩
  have hα4 : Function.Injective α4 := fun i j hij ↦ Fin.ext (by simpa [Fin.ext_iff] using hα hij)
  refine ⟨by decide, by decide, hprim, hα, hne, hSD, ?_, ?_⟩
  · rintro ⟨g, hg, hg2, hgeval⟩
    obtain ⟨rfl, _⟩ := eq_of_twisted_eval_eq_on_succ hα4 hg (Submodule.zero_mem _) _ 0 fun i ↦ by
      have hi := hgeval ⟨i, by omega⟩
      simp only [Polynomial.coeff_zero, mul_zero, map_zero, zero_mul, add_zero,
        Polynomial.eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hi
      simpa [α4] using (Units.mul_right_eq_zero (grsNodalUnit hα ⟨i, by omega⟩)).mp hi.symm
    exact hg2 rfl
  · rintro ⟨g, hg, hg2, hgeval⟩
    have hv_eq : ∀ i : Fin 6, (v i : GaloisField 7 2) = quadEval 7 ω (row1V0 i) := fun i ↦ by
      fin_cases i <;> simp [v, u, u3, row1V0, f49_pow_eq_quadEval hω, quadEval, map_ofNat]
    have hnodal : ∀ i : Fin 6,
        (v i : GaloisField 7 2) ^ 8 = (grsNodalUnit hα i : GaloisField 7 2) * 3 := by
      intro i
      rw [coe_grsNodalUnit, Finset.prod_inv_distrib]
      have hprod_ne : (∏ j ∈ Finset.univ.erase i, (α i - α j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hj).symm)
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hprod_ne, mul_comm _ ((v i : GaloisField 7 2) ^ 8),
        eq_comm]
      have hprod_eval : (∏ j ∈ Finset.univ.erase i, (α i - α j)) =
          quadEval 7 ω (((List.finRange 6).erase i).foldr (fun j acc ↦ quadMul 4 1
            ((row1Alpha0 i).1 - (row1Alpha0 j).1, (row1Alpha0 i).2 - (row1Alpha0 j).2) acc)
            (1, 0)) := by
        rw [quadEval_list_prod hsq, ← List.prod_toFinset (fun j ↦ quadEval 7 ω
          ((row1Alpha0 i).1 - (row1Alpha0 j).1, (row1Alpha0 i).2 - (row1Alpha0 j).2))
          ((List.nodup_finRange 6).erase i)]
        refine Finset.prod_congr (by ext j; simp [(List.nodup_finRange 6).mem_erase_iff])
          fun j _ ↦ by rw [hα_eq]; simp only [quadEval, map_sub]; ring
      rw [hv_eq i, ← quadEval_pow hsq, hprod_eval, ← quadEval_mul hsq, ← quadEval_ofNat 7 ω 3]
      congr 1; fin_cases i <;> decide
    obtain ⟨rfl, _⟩ := eq_of_twisted_eval_eq_on_succ hα4 hg
      (Polynomial.mem_degreeLT.mpr (Polynomial.degree_C_le.trans_lt (by decide))) _ 0 fun i ↦ by
        have hi := hgeval ⟨i, by omega⟩
        simp only [Polynomial.coeff_one, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero,
          map_zero, zero_mul, add_zero, Polynomial.eval_one, one_pow, mul_one,
          hnodal ⟨i, by omega⟩] at hi
        simpa [α4] using mul_left_cancel₀ (grsNodalUnit hα ⟨i, by omega⟩).ne_zero hi.symm
    simp at hg2

/-- Case-1 counterexample to Corollary 8 (`Duality_of_generalized_twisted_Reed-Solomon_codes.tex`:
lines 250, 647, 906–945, 1200–1203) over `GaloisField 7 2` (`q = 7, k = 2, n = 4`), verifying all
standing and Theorem 5 hypotheses. -/
theorem counterexample_corollary8_nmds {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) [DecidableEq (GaloisField 7 2)] :
    ∃ (hω0 : ω ≠ 0) (h5 : (5 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let α : Fin 4 → GaloisField 7 2 := ![0, 1, 2, 5]
      let v : Fin 4 → (GaloisField 7 2)ˣ := ![u ^ 2, u ^ 2, 1, u ^ 2]
      let η : (GaloisField 7 2)ˣ := Units.mk0 5 h5
      let a : GaloisField 7 2 := ∑ i : Fin 4, α i
      Nat.Coprime 4 7 ∧
      (1 ≤ 2 ∧ 2 * 2 ≤ 7) ∧
      (∀ x : (GaloisField 7 2)ˣ, x ∈ Subgroup.zpowers u) ∧
      (0 : GaloisField 7 2) ^ 7 = 0 ∧
      ∃ (hα : Function.Injective α),
        (∀ i : Fin 4, α i ∈ affineCoset 7 0 ω) ∧
        a = 1 ∧ a ≠ 0 ∧
        ¬ (a = 0 ∧ ∃ s : ℕ, 7 = 2 ^ s) ∧
        (∀ i : Fin 4, (v i : GaloisField 7 2) ^ 8 = (grsNodalUnit hα i : GaloisField 7 2)) ∧
        1 + a * (η : GaloisField 7 2) ≠ 0 ∧
        a * (η : GaloisField 7 2) ^ 7 + (η : GaloisField 7 2) ^ 6 + 1 = 0 ∧
        a * (η : GaloisField 7 2) + 2 = 0 ∧
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 2 η) ∧
        IsMDS (gtrsPlusCode α v 2 η) ∧
        ¬ IsNMDS (gtrsPlusCode α v 2 η) := by
  have hsq := f49_sq_norm hω
  have hω0 := f49_ne_zero_of_sq hω
  refine ⟨hω0, f49_ofNat_ne_zero hω 5 (by decide), ?_⟩
  intro u α v η a
  have hprim : ∀ x : (GaloisField 7 2)ˣ, x ∈ Subgroup.zpowers u :=
    (f49_primitive_of_sq hω hω0).2
  let α₀ : Fin 4 → ZMod 7 × ZMod 7 := ![(0, 0), (1, 0), (2, 0), (5, 0)]
  let v₀ : Fin 4 → ZMod 7 × ZMod 7 := ![f49Pow (0, 1) 2, f49Pow (0, 1) 2, (1, 0), f49Pow (0, 1) 2]
  let η₀ : ZMod 7 × ZMod 7 := (5, 0)
  have hv₀ : ∀ i : Fin 4, v₀ i ≠ (0, 0) := by decide
  have hα_eq : α = fun i ↦ quadEval 7 ω (α₀ i) := by
    ext i; fin_cases i <;> simp [α, α₀, quadEval, map_ofNat]
  have hα : Function.Injective α :=
    hα_eq ▸ (quadEval_injective (p := 7) 4 1 (by decide) hsq).comp (by decide)
  have hv_val : ∀ i : Fin 4, (v i : GaloisField 7 2) = quadEval 7 ω (v₀ i) := fun i ↦ by
    fin_cases i <;> simp [v, u, v₀, f49_pow_eq_quadEval hω, quadEval]
  have hv_eq : v = fun i ↦ Units.mk0 (quadEval 7 ω (v₀ i))
      (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (hv₀ i)) :=
    funext fun i ↦ Units.ext (hv_val i)
  have hη_eq : η = Units.mk0 (quadEval 7 ω η₀)
      (quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (by decide)) :=
    Units.ext (by simp [η, η₀, quadEval, map_ofNat])
  have hcoset : ∀ i : Fin 4, α i ∈ affineCoset 7 0 ω := fun i ↦ by
    rw [mem_affineCoset]; refine ⟨α i, ?_, by ring⟩
    fin_cases i
    · simp [α]
    · simp [α]
    · simpa [α] using ofNat_pow_prime_galoisField 7 2
    · simpa [α] using ofNat_pow_prime_galoisField 7 5
  have ha1 : a = 1 := by
    change ∑ i : Fin 4, α i = 1
    rw [hα_eq, ← quadEval_sum4, show quadSum4 α₀ = (1, 0) by decide, quadEval_one]
  have ha0 : a ≠ 0 := ha1 ▸ one_ne_zero
  have hnodal : ∀ i : Fin 4,
      (v i : GaloisField 7 2) ^ 8 = (grsNodalUnit hα i : GaloisField 7 2) := by
    intro i
    rw [coe_grsNodalUnit, Finset.prod_inv_distrib]
    refine eq_inv_of_mul_eq_one_left ?_
    have hprod_eval : (∏ j ∈ Finset.univ.erase i, (α i - α j)) =
        quadEval 7 ω (((List.finRange 4).erase i).foldr (fun j acc ↦ quadMul 4 1
          ((α₀ i).1 - (α₀ j).1, (α₀ i).2 - (α₀ j).2) acc) (1, 0)) := by
      rw [quadEval_list_prod hsq, ← List.prod_toFinset (fun j ↦ quadEval 7 ω
        ((α₀ i).1 - (α₀ j).1, (α₀ i).2 - (α₀ j).2)) ((List.nodup_finRange 4).erase i)]
      refine Finset.prod_congr (by ext j; simp [(List.nodup_finRange 4).mem_erase_iff])
        fun j _ ↦ by rw [hα_eq]; simp only [quadEval, map_sub]; ring
    rw [hv_val i, ← quadEval_pow hsq, hprod_eval, ← quadEval_mul hsq, ← quadEval_one 7 ω]
    congr 1; fin_cases i <;> decide
  have hne : 1 + a * (η : GaloisField 7 2) ≠ 0 := by
    rw [ha1, one_mul]; change 1 + (5 : GaloisField 7 2) ≠ 0
    rw [← quadEval_one 7 ω, ← quadEval_ofNat 7 ω 5, ← quadEval_add]
    exact quadEval_ne_zero (p := 7) 4 1 (by decide) hsq (by decide)
  have hpoly : a * (η : GaloisField 7 2) ^ 7 + (η : GaloisField 7 2) ^ 6 + 1 = 0 := by
    rw [ha1, one_mul]; change (5 : GaloisField 7 2) ^ 7 + (5 : GaloisField 7 2) ^ 6 + 1 = 0
    rw [← quadEval_ofNat 7 ω 5, ← quadEval_pow hsq, ← quadEval_pow hsq, ← quadEval_one 7 ω,
      ← quadEval_add, ← quadEval_add,
      show quadAdd (quadAdd (quadPow (p := 7) 4 1 (5, 0) 7) (quadPow (p := 7) 4 1 (5, 0) 6))
        (1, 0) = (0, 0) by decide, quadEval_zero]
  have hanmds : a * (η : GaloisField 7 2) + 2 = 0 := by
    rw [ha1, one_mul]; change (5 : GaloisField 7 2) + 2 = 0
    rw [← quadEval_ofNat 7 ω 5, ← quadEval_ofNat 7 ω 2, ← quadEval_add,
      show quadAdd (p := 7) (5, 0) (2, 0) = (0, 0) by decide, quadEval_zero]
  have hSD : Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 2 η) := by
    rw [hα_eq, hv_eq, hη_eq]
    refine isHermitianSelfDual_gtrsPlusCode_of_quad (p := 7) (n := 4) (k := 2) hq 4 1
      (by decide) hsq (f49_frob_norm hω) (by decide) (by decide) rfl α₀ v₀ (by decide)
      hv₀ η₀ (by decide) fun r s ↦ ?_
    have hgram : ∀ r' s' : Fin 2, quadSum4 (fun i ↦ quadMul (p := 7) 4 1
        (quadFrob (p := 7) 4 1 (1, 6) (quadGEntry (p := 7) 4 1 α₀ v₀ 2 η₀ r' i))
        (quadGEntry (p := 7) 4 1 α₀ v₀ 2 η₀ s' i)) = (0, 0) := by decide
    rw [← quadEval_sum4, hgram r s, quadEval_zero]
  have hM : IsMDS (gtrsPlusCode α v 2 η) := by
    rw [hα_eq, hv_eq, hη_eq]
    have hα' : Function.Injective (fun i ↦ quadEval 7 ω (α₀ i)) :=
      (quadEval_injective (p := 7) 4 1 (by decide) hsq).comp (by decide)
    rw [isMDS_gtrsPlusCode_iff hα' _ (k := 2) (by decide) (by decide)]
    intro s hs heq
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
    have hpairs : ∀ i' j' : Fin 4, i' ≠ j' →
        quadMul (p := 7) 4 1 η₀ (quadAdd (α₀ i') (α₀ j')) ≠ (-1, 0) := by decide
    apply hpairs i j hij
    apply quadEval_injective (p := 7) 4 1 (by decide) hsq
    rw [quadEval_mul hsq, quadEval_add, quadEval_neg_one]
    simpa [Finset.sum_pair hij] using heq
  exact ⟨by decide, by decide, hprim, zero_pow (by decide), hα, hcoset, ha1, ha0,
    fun h ↦ ha0 h.1, hnodal, hne, hpoly, hanmds, hSD, hM, fun hN ↦ hN.not_isMDS hM⟩

private lemma quad2_sd_and_mds {p : ℕ} [Fact (Nat.Prime p)]
    (hq : Nat.card (GaloisField p 2) = p ^ 2) [DecidableEq (GaloisField p 2)]
    (c₀ c₁ : ZMod p) (hno : ∀ z : ZMod p, z ^ 2 ≠ c₀ + c₁ * z) {ω : GaloisField p 2}
    (hω : ω ^ 2 = algebraMap (ZMod p) (GaloisField p 2) c₀ +
      algebraMap (ZMod p) (GaloisField p 2) c₁ * ω)
    {frob : ZMod p × ZMod p} (hfrob : ω ^ p = quadEval p ω frob)
    (α₀ v₀ : Fin 2 → ZMod p × ZMod p) (hdist : ∀ i j : Fin 2, α₀ i = α₀ j → i = j)
    (hv0 : ∀ i : Fin 2, v₀ i ≠ (0, 0)) (η₀ : ZMod p × ZMod p) (hη0 : η₀ ≠ (0, 0))
    (hgram : ∀ r s : Fin 1, quadSum2 (fun i ↦ quadMul c₀ c₁
      (quadFrob c₀ c₁ frob (quadGEntry c₀ c₁ α₀ v₀ 1 η₀ r i))
      (quadGEntry c₀ c₁ α₀ v₀ 1 η₀ s i)) = (0, 0))
    (hmds : ∀ i : Fin 2, quadMul c₀ c₁ η₀ (α₀ i) ≠ (-1, 0))
    (α : Fin 2 → GaloisField p 2) (v : Fin 2 → (GaloisField p 2)ˣ) (η : (GaloisField p 2)ˣ)
    (hα_eq : α = fun i ↦ quadEval p ω (α₀ i))
    (hv_eq : ∀ i : Fin 2, (v i : GaloisField p 2) = quadEval p ω (v₀ i))
    (hη_eq : (η : GaloisField p 2) = quadEval p ω η₀) :
    Submodule.IsHermitianSelfDual p hq (gtrsPlusCode α v 1 η) ∧
      IsMDS (gtrsPlusCode α v 1 η) := by
  have hv' : v = fun i ↦ Units.mk0 (quadEval p ω (v₀ i))
      (quadEval_ne_zero c₀ c₁ hno hω (hv0 i)) := funext fun i ↦ Units.ext (hv_eq i)
  have hη' : η = Units.mk0 (quadEval p ω η₀)
      (quadEval_ne_zero c₀ c₁ hno hω hη0) := Units.ext hη_eq
  subst hα_eq hv' hη'
  refine ⟨?_, ?_⟩
  · refine isHermitianSelfDual_gtrsPlusCode_of_quad (p := p) (n := 2) (k := 1) hq c₀ c₁
      hno hω hfrob le_rfl (by decide) rfl α₀ v₀ hdist hv0 η₀ hη0 fun r s ↦ ?_
    rw [← quadEval_sum2, hgram r s, quadEval_zero]
  · have hα : Function.Injective (fun i ↦ quadEval p ω (α₀ i)) :=
      (quadEval_injective c₀ c₁ hno hω).comp hdist
    rw [isMDS_gtrsPlusCode_iff hα _ (k := 1) le_rfl (by decide)]
    intro s hs heq
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    apply hmds i
    apply quadEval_injective c₀ c₁ hno hω
    rw [quadEval_mul hω, quadEval_neg_one]
    simpa using heq

/-- Concrete `GaloisField 3 2` (`q = 3, n = 2, k = 1`) witness showing that `A = 0 ∧ a ≠ 0`
arises in the proof of Theorem 5 (and `B_num = 0 ∧ a ≠ 0` in Theorem 6). -/
theorem witness_theorem5_proof_A_eq_zero_q_three
    (hq : Nat.card (GaloisField 3 2) = 3 ^ 2) [DecidableEq (GaloisField 3 2)] :
    ∃ (ω : GaloisField 3 2) (_ : ω ≠ 0),
      ω ^ 2 = ω + 1 ∧
      (let ξ : GaloisField 3 2 := 1
       let α : Fin 2 → GaloisField 3 2 := ![ω + 2, ω]
       let a : GaloisField 3 2 := ∑ i : Fin 2, α i
       let A : GaloisField 3 2 := 1 * (ξ ^ 4 - 2 * ω) * 1 + a
       ω ^ 3 + ω = ξ ^ 4 ∧
         (∀ i : Fin 2, α i ∈ affineCoset 3 1 ω) ∧
         A = 0 ∧ a ≠ 0 ∧
         ∃ (v : Fin 2 → (GaloisField 3 2)ˣ) (η : (GaloisField 3 2)ˣ),
           Submodule.IsHermitianSelfDual 3 hq (gtrsPlusCode α v 1 η) ∧
             IsMDS (gtrsPlusCode α v 1 η)) ∧
      (let α₂ : Fin 2 → GaloisField 3 2 := ![1, 1 + ω]
       let a₂ : GaloisField 3 2 := ∑ i : Fin 2, α₂ i
       let B_num : GaloisField 3 2 := 1 * (1 - ω ^ 2) * 1 + a₂ * ω ^ 2
       (∀ i : Fin 2, α₂ i ∈ scaledAffineCoset 3 1 ω) ∧
         B_num = 0 ∧ a₂ ≠ 0 ∧
         ∃ (v₂ : Fin 2 → (GaloisField 3 2)ˣ) (η₂ : (GaloisField 3 2)ˣ),
           Submodule.IsHermitianSelfDual 3 hq (gtrsPlusCode α₂ v₂ 1 η₂) ∧
             IsMDS (gtrsPlusCode α₂ v₂ 1 η₂)) := by
  obtain ⟨ω, hsq, hω', hω0⟩ := quad_root_omega_one_one (p := 3) (by decide)
  have hfrob : ω ^ 3 = quadEval 3 ω (1, 2) := by
    nth_rw 1 [show ω = quadEval 3 ω (0, 1) by simp [quadEval]]
    rw [← quadEval_pow hsq, show quadPow (p := 3) 1 1 (0, 1) 3 = (1, 2) by decide]
  have hchar : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
  have h2 : algebraMap (ZMod 3) (GaloisField 3 2) 2 = 2 := map_ofNat _ 2
  let u := Units.mk0 ω hω0
  refine ⟨ω, hω0, hω', ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hfrob]; nth_rw 2 [show ω = quadEval 3 ω (0, 1) by simp [quadEval]]
    rw [← quadEval_add, show quadAdd (p := 3) (1, 2) (0, 1) = (1, 0) by decide,
      quadEval_one, one_pow]
  · intro i; rw [mem_affineCoset]; fin_cases i
    · exact ⟨2, ofNat_pow_prime_galoisField 3 2, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hchar
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (ω + 2) + ω = quadEval 3 ω (2, 2) by simp only [quadEval, h2]; ring]
    exact quadEval_ne_zero (p := 3) 1 1 (by decide) hsq (by decide)
  · refine ⟨![u, 1], Units.mk0 (quadEval 3 ω (1, 1))
      (quadEval_ne_zero (p := 3) 1 1 (by decide) hsq (by decide)), ?_⟩
    exact quad2_sd_and_mds hq 1 1 (by decide) hsq hfrob ![(2, 1), (0, 1)] ![(0, 1), (1, 0)]
      (by decide) (fun j ↦ by fin_cases j <;> decide) (1, 1) (by decide) (by decide) (by decide)
      ![ω + 2, ω] ![u, 1] _ (by ext i; fin_cases i <;> simp [quadEval, h2, add_comm])
      (fun i ↦ by fin_cases i <;> simp [u, quadEval]) (by simp)
  · intro i; rw [mem_scaledAffineCoset]; fin_cases i
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (ω + 2) * hω' + (ω + 1) * hchar
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : GaloisField 3 2) + (1 + ω) = quadEval 3 ω (2, 1) by
      simp only [quadEval, h2, map_one, one_mul]; ring]
    exact quadEval_ne_zero (p := 3) 1 1 (by decide) hsq (by decide)
  · refine ⟨![u, 1], u, ?_⟩
    exact quad2_sd_and_mds hq 1 1 (by decide) hsq hfrob ![(1, 0), (1, 1)] ![(0, 1), (1, 0)]
      (by decide) (fun j ↦ by fin_cases j <;> decide) (0, 1) (by decide) (by decide) (by decide)
      ![1, 1 + ω] ![u, 1] u (by ext i; fin_cases i <;> simp [quadEval])
      (fun i ↦ by fin_cases i <;> simp [u, quadEval]) (by simp [u, quadEval])

/-- Concrete `GaloisField 2 2` (`q = 2, n = 2, k = 1`) witness showing that `A = 0 ∧ a ≠ 0`
and `1 + a * η = 0` arise in Theorem 5 (and `B_num = 0 ∧ a ≠ 0 ∧ 1 + a * η = 0` in Theorem 6). -/
theorem witness_theorem5_proof_A_eq_zero_q_two
    (hq : Nat.card (GaloisField 2 2) = 2 ^ 2) [DecidableEq (GaloisField 2 2)] :
    ∃ (ω : GaloisField 2 2) (hω0 : ω ≠ 0),
      ω ^ 2 = ω + 1 ∧
      (let ξ : GaloisField 2 2 := 1
       let α : Fin 2 → GaloisField 2 2 := ![ω, ω + 1]
       let a : GaloisField 2 2 := ∑ i : Fin 2, α i
       let A : GaloisField 2 2 := 1 * (ξ ^ 3 - 2 * ω) * 1 + a
       let η : (GaloisField 2 2)ˣ := 1
       ω ^ 2 + ω = ξ ^ 3 ∧
         (∀ i : Fin 2, α i ∈ affineCoset 2 1 ω) ∧
         A = 0 ∧ a ≠ 0 ∧
         A * (η : GaloisField 2 2) ^ 2 + (η : GaloisField 2 2) ^ 1 + 1 = 0 ∧
         1 + a * (η : GaloisField 2 2) = 0 ∧
         ∃ v : Fin 2 → (GaloisField 2 2)ˣ,
           Submodule.IsHermitianSelfDual 2 hq (gtrsPlusCode α v 1 η) ∧
             IsMDS (gtrsPlusCode α v 1 η)) ∧
      (let α₂ : Fin 2 → GaloisField 2 2 := ![1, 1 + ω]
       let a₂ : GaloisField 2 2 := ∑ i : Fin 2, α₂ i
       let B_num : GaloisField 2 2 := 1 * (1 - ω ^ 1) * 1 + a₂ * ω ^ 1
       let η₂ : (GaloisField 2 2)ˣ := (Units.mk0 ω hω0) ^ 2
       (∀ i : Fin 2, α₂ i ∈ scaledAffineCoset 2 1 ω) ∧
         B_num = 0 ∧ a₂ ≠ 0 ∧
         B_num * (η₂ : GaloisField 2 2) ^ 2 + ω ^ 1 * (η₂ : GaloisField 2 2) ^ 1 + 1 = 0 ∧
         1 + a₂ * (η₂ : GaloisField 2 2) = 0 ∧
         ∃ v₂ : Fin 2 → (GaloisField 2 2)ˣ,
           Submodule.IsHermitianSelfDual 2 hq (gtrsPlusCode α₂ v₂ 1 η₂) ∧
             IsMDS (gtrsPlusCode α₂ v₂ 1 η₂)) := by
  obtain ⟨ω, hsq, hω', hω0⟩ := quad_root_omega_one_one (p := 2) (by decide)
  have hfrob : ω ^ 2 = quadEval 2 ω (1, 1) := by rw [hω']; simp [quadEval, add_comm]
  have hchar : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have hB : (1 : GaloisField 2 2) * (1 - ω ^ 1) * 1 + (1 + (1 + ω)) * ω ^ 1 = 0 := by
    linear_combination hω' + (ω + 1) * hchar
  refine ⟨ω, hω0, hω', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · linear_combination hω' + ω * hchar
  · intro i; rw [mem_affineCoset]; fin_cases i
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hchar
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ω + (ω + 1) = (1 : GaloisField 2 2) by linear_combination ω * hchar]
    exact one_ne_zero
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one]
    linear_combination 2 * hchar
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one]
    linear_combination (ω + 1) * hchar
  · refine ⟨1, ?_⟩
    exact quad2_sd_and_mds hq 1 1 (by decide) hsq hfrob ![(0, 1), (1, 1)] ![(1, 0), (1, 0)]
      (by decide) (fun j ↦ by fin_cases j <;> decide) (1, 0) (by decide) (by decide) (by decide)
      ![ω, ω + 1] 1 1 (by ext i; fin_cases i <;> simp [quadEval, add_comm])
      (fun i ↦ by fin_cases i <;> simp [quadEval]) (by simp [quadEval])
  · intro i; rw [mem_scaledAffineCoset]; fin_cases i
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hB
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : GaloisField 2 2) + (1 + ω) = ω by linear_combination hchar]; exact hω0
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [hB, zero_mul, zero_add]; linear_combination (ω + 1) * hω' + (ω + 1) * hchar
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_pow_eq_pow_val, Units.val_mk0]
    linear_combination (ω + 3) * hω' + (2 * ω + 2) * hchar
  · refine ⟨1, ?_⟩
    exact quad2_sd_and_mds hq 1 1 (by decide) hsq hfrob ![(1, 0), (1, 1)] ![(1, 0), (1, 0)]
      (by decide) (fun j ↦ by fin_cases j <;> decide) (1, 1) (by decide) (by decide) (by decide)
      ![1, 1 + ω] 1 ((Units.mk0 ω hω0) ^ 2) (by ext i; fin_cases i <;> simp [quadEval])
      (fun i ↦ by fin_cases i <;> simp [quadEval]) (by simp [quadEval, hω', add_comm])

end Counterexamples

/-! ### Non-vacuity joint-hypothesis witnesses for Theorems 1, 2, and 4 -/

section NonVacuityWitnesses

private lemma range_fin4_eq_units_zmod5 :
    Set.range (![1, 2, 3, 4] : Fin 4 → ZMod 5) =
      Units.val '' ((⊤ : Subgroup (ZMod 5)ˣ) : Set (ZMod 5)ˣ) := by
  ext x; simp only [Set.mem_range, Subgroup.coe_top, Set.image_univ]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> exact ⟨Units.mk0 _ (by decide), rfl⟩
  · rintro ⟨y, rfl⟩; fin_cases y <;> decide

/-- Non-degenerate joint-hypothesis witness for Theorem 1
(`isGeneratorMatrix_euclideanDual_of_subgroup`) over `ZMod 5` with `n = 4, k = 2`. -/
theorem witness_theorem1_subgroup :
    let u2 : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
    let α : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
    let v : Fin 4 → (ZMod 5)ˣ := ![1, u2, 1, u2]
    let L : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      gtrsHookTwistMatrix 2 2 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ u2)
    let C : LinearCode (ZMod 5) (Fin 4) := gtrsPlusCode α v 2 u2
    ∃ (hk : 2 ≤ 4) (_ : 0 < 4) (_ : Function.Injective α)
      (_ : Set.range α = Units.val '' ((⊤ : Subgroup (ZMod 5)ˣ) : Set (ZMod 5)ˣ)),
      L ≠ 0 ∧
      LinearCode.IsGeneratorMatrix C.euclideanDual (euclideanDualGeneratorMatrix hk L α v) ∧
      LinearIndependent (ZMod 5) (euclideanDualGeneratorMatrix hk L α v).row := by
  intro u2 α v L C
  have hk : 2 ≤ 4 := by decide
  have hα : Function.Injective α := by decide
  have hL : L ≠ 0 := fun h ↦ by
    have h10 : (2 : ZMod 5) = 0 := by
      simpa [L, u2, gtrsHookTwistMatrix_apply] using congrFun (congrFun h 1) 0
    revert h10; decide
  have hG : C.IsGeneratorMatrix
      ((Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) L).submatrix id
          (finSumFinEquiv.trans (finCongr (by omega) : Fin (2 + (4 - 2)) ≃ Fin 4)).symm *
        grsVandermonde α v 4) := by
    rw [← tgrsGeneratorMatrix_eq_fromCols_one_gtrsHookTwistMatrix α v (by decide) hk
      (fun _ ↦ le_rfl) (fun _ ↦ by decide) (fun _ : Fin 1 ↦ u2),
      LinearCode.isGeneratorMatrix_def, generatedBy_tgrsGeneratorMatrix]
    change tgrsCode α v 2 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ u2) = gtrsPlusCode α v 2 u2
    rw [gtrsPlusCode_def]
  obtain ⟨hgen, hli⟩ := isGeneratorMatrix_euclideanDual_of_subgroup
    hk (by decide) hα ⊤ range_fin4_eq_units_zmod5 v L C hG
  exact ⟨hk, by decide, hα, range_fin4_eq_units_zmod5, hL, hgen, hli⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 2
(`isMonomialEquivalent_euclideanDual_gtrsCode_of_subgroup`) over `ZMod 5` with `n = 4, k = 2`. -/
theorem witness_theorem2_subgroup :
    let u2 : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
    let u3 : (ZMod 5)ˣ := Units.mk0 (3 : ZMod 5) (by decide)
    let u4 : (ZMod 5)ˣ := Units.mk0 (4 : ZMod 5) (by decide)
    let α : Fin 4 → ZMod 5 := ![1, 2, 3, 4]
    let v : Fin 4 → (ZMod 5)ˣ := ![1, u2, u3, u4]
    let t : Fin 1 → ℕ := fun _ ↦ 1
    let h : Fin 1 → ℕ := fun _ ↦ 1
    let η : Fin 1 → (ZMod 5)ˣ := fun _ ↦ u2
    ∃ (_ : 0 < 4) (_ : 2 ≤ 4) (_ : Function.Injective α)
      (_ : Set.range α = Units.val '' ((⊤ : Subgroup (ZMod 5)ˣ) : Set (ZMod 5)ˣ)),
      IsMonomialEquivalent (tgrsCode α v 2 t h η).euclideanDual
        (tgrsCode α (fun i ↦ (v i)⁻¹) (4 - 2) (fun j ↦ 2 - h j)
          (fun j ↦ 4 - 2 - t j) (fun j ↦ -(η j))) := by
  intro u2 u3 u4 α v t h η
  have hα : Function.Injective α := by decide
  exact ⟨by decide, by decide, hα, range_fin4_eq_units_zmod5,
    isMonomialEquivalent_euclideanDual_gtrsCode_of_subgroup
      (by decide) (by decide) hα ⊤ range_fin4_eq_units_zmod5 v
      (fun _ ↦ le_rfl) (fun _ ↦ by decide) (fun _ ↦ by decide) η⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 4 (`isHermitianSelfDual_gtrsPlusCode_iff`)
using Table 1 Row 1 (`GaloisField 7 2`, `n = 6, k = 3`, `η = ω^4`). -/
theorem witness_theorem4_table1_row1 {ω : GaloisField 7 2} (hω : ω ^ 2 = ω + 4)
    (hq : Nat.card (GaloisField 7 2) = 7 ^ 2) :
    ∃ (hω0 : ω ≠ 0) (h3 : (3 : GaloisField 7 2) ≠ 0),
      let u : (GaloisField 7 2)ˣ := Units.mk0 ω hω0
      let u3 : (GaloisField 7 2)ˣ := Units.mk0 3 h3
      let α : Fin 6 → GaloisField 7 2 := ![1, 2, 3, 4, 5, 6]
      let v : Fin 6 → (GaloisField 7 2)ˣ := ![u ^ 4, 1, u ^ 11, u3, u ^ 9, u]
      let η : (GaloisField 7 2)ˣ := u ^ 4
      ∃ (_ : 1 ≤ 3) (_ : Fintype.card (Fin 6) = 2 * 3) (hα : Function.Injective α),
        1 + (∑ i : Fin 6, α i) * (η : GaloisField 7 2) ≠ 0 ∧
        Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) ∧
        (∀ f ∈ Polynomial.degreeLT (GaloisField 7 2) 3,
          ∃ g ∈ Polynomial.degreeLT (GaloisField 7 2) 3,
            let η' : GaloisField 7 2 :=
              -(η : GaloisField 7 2) / (1 + (∑ i : Fin 6, α i) * (η : GaloisField 7 2))
            ∀ i : Fin 6, (v i : GaloisField 7 2) ^ (7 + 1) *
                ((f + C ((η : GaloisField 7 2) * f.coeff (3 - 1)) * X ^ 3).eval (α i)) ^ 7 =
              (grsNodalUnit hα i : GaloisField 7 2) *
                (g + C (η' * g.coeff (3 - 1)) * X ^ 3).eval (α i)) := by
  classical
  obtain ⟨hω0, h3, hrow1⟩ := example1_table1_row1 hω hq
  refine ⟨hω0, h3, ?_⟩
  intro u u3 α v η
  have hsq := f49_sq_norm hω
  have hα_eq : α = fun i ↦ quadEval 7 ω (row1Alpha0 i) := by
    ext i; fin_cases i <;> simp [α, row1Alpha0, quadEval, map_ofNat]
  have hα : Function.Injective α :=
    hα_eq ▸ (quadEval_injective (p := 7) 4 1 (by decide) hsq).comp (by decide)
  have hne : 1 + (∑ i : Fin 6, α i) * (η : GaloisField 7 2) ≠ 0 := by
    have hsum : ∑ i : Fin 6, α i = 0 := by
      rw [hα_eq, ← quadEval_sum6, show quadSum6 row1Alpha0 = (0, 0) by decide, quadEval_zero]
    simp [hsum]
  have hSD : Submodule.IsHermitianSelfDual 7 hq (gtrsPlusCode α v 3 η) :=
    (hrow1 η (Finset.mem_insert_self _ _)).1
  exact ⟨by decide, rfl, hα, hne, hSD,
    (isHermitianSelfDual_gtrsPlusCode_iff hq (by decide) rfl hα v η hne).mp hSD⟩

end NonVacuityWitnesses

end Papers.arxiv_2202_11457
