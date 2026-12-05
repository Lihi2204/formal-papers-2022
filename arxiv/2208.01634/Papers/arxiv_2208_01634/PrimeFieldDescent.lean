module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_01634.CriteriaAndTwists
import Papers.arxiv_2208_01634.Defs
import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Descent of Reduced CM Elliptic Curves to the Prime Field `𝔽_p`

Proves that if `E_k` is an elliptic curve in short Weierstrass form over a field `k` of
characteristic `p ≥ 5` admitting a degree-`p` endomorphism `φ_k` with `φ_k² - t φ_k + p = 0`
(`t² < 4p`), then there exists a short Weierstrass elliptic curve `E'` over `ZMod p` whose
Frobenius trace equals `t` (so `|E'(𝔽_p)| = p + 1 - t`).

The proof extracts a purely inseparable degree-`p` endomorphism `g ∈ {φ_k, t - φ_k}`, factors
`g = χ ∘ F_p` to show `j(E_k)^p = j(E_k) ∈ 𝔽_p`, builds a short Weierstrass model `E₀ / 𝔽_p`
with `j(E₀) = j(E_k)`, compares `g` over `k̄` with the base-changed Frobenius `π₀` up to an
automorphism `A = ⟨u, 0, 0, 0⟩`, and selects the appropriate quadratic, quartic, or sextic
twist of `E₀` over `𝔽_p` (handling the supersingular cases `p ≡ 3 (mod 4)` for `j = 1728` and
`p ≡ 2 (mod 3)` for `j = 0` directly via explicit point counts).

This forms Step 6 of the unconditional proof of Theorem 2 (Atkin–Morain / Deuring).
-/

public section

namespace Papers.arxiv_2208_01634

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve

private lemma genericX_eq_of {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) :
    W.genericX = algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.of W.polynomial X) :=
  W.genericX_def

private lemma genericY_eq_root {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) :
    W.genericY = algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.root W.polynomial) :=
  W.genericY_def

private lemma variableChange_diag_mul_eq_one {F : Type*} [CommRing F] {u v : Fˣ} (h : u * v = 1) :
    (⟨u, 0, 0, 0⟩ : VariableChange F) * ⟨v, 0, 0, 0⟩ = 1 := by
  ext
  · simp [VariableChange.mul_def, h]; rfl
  · simp [VariableChange.mul_def]; rfl
  · simp [VariableChange.mul_def]; rfl
  · simp [VariableChange.mul_def]; rfl

private lemma variableChange_diag_smul_baseChange_short {F Ω : Type*} [CommRing F] [CommRing Ω]
    [Algebra F Ω] {E₁ E₂ : WeierstrassCurve F} (h1 : E₁.IsShortNF) (h2 : E₂.IsShortNF)
    (w : Ωˣ)
    (ha4 : ((w⁻¹ : Ωˣ) : Ω) ^ 4 * algebraMap F Ω E₁.a₄ = algebraMap F Ω E₂.a₄)
    (ha6 : ((w⁻¹ : Ωˣ) : Ω) ^ 6 * algebraMap F Ω E₁.a₆ = algebraMap F Ω E₂.a₆) :
    (⟨w, 0, 0, 0⟩ : VariableChange Ω) • (E₁⁄Ω).toAffine = (E₂⁄Ω).toAffine := by
  apply congrArg WeierstrassCurve.toAffine
  have h1a : (E₁⁄Ω).a₁ = 0 := by change algebraMap F Ω E₁.a₁ = 0; rw [h1.a₁, map_zero]
  have h1b : (E₁⁄Ω).a₂ = 0 := by change algebraMap F Ω E₁.a₂ = 0; rw [h1.a₂, map_zero]
  have h1c : (E₁⁄Ω).a₃ = 0 := by change algebraMap F Ω E₁.a₃ = 0; rw [h1.a₃, map_zero]
  have h2a : (E₂⁄Ω).a₁ = 0 := by change algebraMap F Ω E₂.a₁ = 0; rw [h2.a₁, map_zero]
  have h2b : (E₂⁄Ω).a₂ = 0 := by change algebraMap F Ω E₂.a₂ = 0; rw [h2.a₂, map_zero]
  have h2c : (E₂⁄Ω).a₃ = 0 := by change algebraMap F Ω E₂.a₃ = 0; rw [h2.a₃, map_zero]
  ext
  · rw [WeierstrassCurve.variableChange_a₁, h1a, h2a]; simp
  · rw [WeierstrassCurve.variableChange_a₂, h1a, h1b, h2b]; simp
  · rw [WeierstrassCurve.variableChange_a₃, h1a, h1c, h2c]; simp
  · rw [WeierstrassCurve.variableChange_a₄, h1a, h1b, h1c]; simpa using ha4
  · rw [WeierstrassCurve.variableChange_a₆, h1a, h1b, h1c]; simpa using ha6

private lemma isShortNF_shortWeierstrass {R : Type*} [CommRing R] (a b : R) :
    (shortWeierstrass a b).IsShortNF := instIsShortNF_shortWeierstrass a b

private lemma isShortNF_curveOfJInvariant {F : Type*} [Field F] (j₀ : F) :
    (curveOfJInvariant j₀).IsShortNF := instIsShortNF_curveOfJInvariant j₀

private lemma card_sq_eq_add_neg_eq_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hp4 : p % 4 = 3)
    (a : ZMod p) :
    Fintype.card { y : ZMod p // y ^ 2 = a } + Fintype.card { y : ZMod p // y ^ 2 = -a } = 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega) hd
  have hneg1 : ¬ IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).not.mpr (by omega)
  have hcard_sq : ∀ {c : ZMod p}, c ≠ 0 → IsSquare c →
      Fintype.card { y : ZMod p // y ^ 2 = c } = 2 := by
    intro c hc ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 => hc (by rw [hr, h0, mul_zero])
    have hneq : r ≠ -r := fun h => hr0 (by
      have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2r).resolve_left h2)
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = c) = ({r, -r} : Finset (ZMod p)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hy
        have hdiff : (y - r) * (y + r) = 0 := by linear_combination hy + hr
        rcases mul_eq_zero.mp hdiff with h1 | h2'
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h2'
      · rintro (rfl | rfl)
        · exact (sq y).trans hr.symm
        · rw [neg_sq, sq, ← hr]
    rw [Fintype.card_subtype, hset, Finset.card_pair hneq]
  have hcard_nsq : ∀ {c : ZMod p}, ¬ IsSquare c →
      Fintype.card { y : ZMod p // y ^ 2 = c } = 0 := by
    intro c hc
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨y, hy⟩ => hc ⟨y, by rw [← hy, sq]⟩⟩
  by_cases ha : a = 0
  · subst ha
    have h0 : Fintype.card { y : ZMod p // y ^ 2 = (0 : ZMod p) } = 1 := by
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = (0 : ZMod p)) = {0} := by
        ext y; simp
      rw [Fintype.card_subtype, hset, Finset.card_singleton]
    rw [neg_zero, h0]
  · by_cases hsq : IsSquare a
    · have hnsq : ¬ IsSquare (-a) := by
        intro ⟨s, hs⟩
        obtain ⟨r, hr⟩ := hsq
        have hr0 : r ≠ 0 := fun h0 => ha (by rw [hr, h0, mul_zero])
        apply hneg1
        refine ⟨s / r, ?_⟩
        field_simp [hr0]
        linear_combination hs + hr
      rw [hcard_sq ha hsq, hcard_nsq hnsq]
    · have hsq_neg : IsSquare (-a) := by
        have ha_int : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha
        have hleg_a : legendreSym p (a.val : ℤ) = -1 := by
          rcases legendreSym.eq_one_or_neg_one p ha_int with h1 | h2'
          · exfalso
            have hsq_int := (legendreSym.eq_one_iff p ha_int).mp h1
            exact hsq (by simpa using hsq_int)
          · exact h2'
        have hleg_neg1 : legendreSym p (-1 : ℤ) = -1 := by
          rw [legendreSym.at_neg_one (by omega)]
          exact ZMod.χ₄_nat_three_mod_four (by omega)
        have hleg_mul : legendreSym p ((-1 : ℤ) * (a.val : ℤ)) = 1 := by
          rw [legendreSym.mul, hleg_neg1, hleg_a]; norm_num
        have hne_neg : (((-1 : ℤ) * (a.val : ℤ) : ℤ) : ZMod p) ≠ 0 := by
          push_cast; simpa using neg_ne_zero.mpr ha
        have hsq' := (legendreSym.eq_one_iff p hne_neg).mp hleg_mul
        simpa using hsq'
      rw [hcard_nsq hsq, hcard_sq (neg_ne_zero.mpr ha) hsq_neg]

private lemma frobeniusTrace_shortWeierstrass_one_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp4 : p % 4 = 3) :
    (shortWeierstrass (1 : ZMod p) 0).frobeniusTrace = 0 := by
  classical
  let E := shortWeierstrass (1 : ZMod p) 0
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have _ : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    rw [shortWeierstrass_Δ]; norm_num
    intro h0
    have h64 : (2 : ZMod p) ^ 6 = 0 := by linear_combination h0
    exact pow_ne_zero 6 h2 h64)⟩
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def, Nat.card_zmod]
  have heq_card : Nat.card { q : ZMod p × ZMod p // E.toAffine.Equation q.1 q.2 } = p := by
    rw [Nat.card_eq_fintype_card]
    let e : { q : ZMod p × ZMod p // E.toAffine.Equation q.1 q.2 } ≃
        Σ x : ZMod p, { y : ZMod p // y ^ 2 = x ^ 3 + x } :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, by
          rw [shortWeierstrass_equation_iff] at h; simpa using h⟩⟩
        invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨⟨x, y⟩, by
          rw [shortWeierstrass_equation_iff]; simpa using h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hdouble :
        2 * ∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x } = 2 * p := by
      have hneg : ∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = -(x ^ 3 + x) } =
          ∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x } := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x => ?_
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by
          simp only [Equiv.neg_apply]; constructor <;> intro hy <;> linear_combination hy)
      calc 2 * ∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x }
          = (∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x }) +
            (∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x }) := two_mul _
        _ = (∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x }) +
            (∑ x : ZMod p, Fintype.card { y : ZMod p // y ^ 2 = -(x ^ 3 + x) }) := by rw [← hneg]
        _ = ∑ x : ZMod p, (Fintype.card { y : ZMod p // y ^ 2 = x ^ 3 + x } +
            Fintype.card { y : ZMod p // y ^ 2 = -(x ^ 3 + x) }) := (Finset.sum_add_distrib).symm
        _ = ∑ _x : ZMod p, 2 :=
            Finset.sum_congr rfl fun x _ => card_sq_eq_add_neg_eq_two hp5 hp4 (x ^ 3 + x)
        _ = 2 * p := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
    omega
  rw [heq_card]; omega

private lemma frobeniusTrace_shortWeierstrass_zero_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) :
    (shortWeierstrass (0 : ZMod p) 1).frobeniusTrace = 0 := by
  classical
  let E := shortWeierstrass (0 : ZMod p) 1
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have h3 : (3 : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0))
  have _ : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    rw [shortWeierstrass_Δ]; norm_num
    intro h0
    have h432 : (2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3 = 0 := by linear_combination h0
    exact mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3) h432)⟩
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def, Nat.card_zmod]
  let e : ℕ := (2 * p - 1) / 3
  have h3e : 3 * e = 2 * (p - 1) + 1 := by omega
  have hpow : ∀ x : ZMod p, (x ^ 3) ^ e = x := by
    intro x
    rw [← pow_mul, h3e]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [pow_succ, mul_comm 2 (p - 1), pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  have hpow' : ∀ x : ZMod p, (x ^ e) ^ 3 = x := fun x => by
    rw [← pow_mul, mul_comm, pow_mul, hpow]
  have heq_card : Nat.card { q : ZMod p × ZMod p // E.toAffine.Equation q.1 q.2 } = p := by
    rw [Nat.card_eq_fintype_card]
    let eqv : { q : ZMod p × ZMod p // E.toAffine.Equation q.1 q.2 } ≃ ZMod p :=
      { toFun := fun q => q.1.2
        invFun := fun y => ⟨((y ^ 2 - 1) ^ e, y), by
          rw [shortWeierstrass_equation_iff]; simp only [zero_mul, add_zero, hpow']; ring⟩
        left_inv := fun ⟨⟨x, y⟩, h⟩ => by
          apply Subtype.ext; apply Prod.ext
          · rw [shortWeierstrass_equation_iff] at h
            have h1 : y ^ 2 - 1 = x ^ 3 := by linear_combination h
            dsimp only; rw [h1, hpow]
          · rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eqv, ZMod.card]
  rw [heq_card]; omega

private lemma exists_mem_zmod_of_pow_eq {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [Algebra (ZMod p) k] {x : k} (hx : x ^ p = x) :
    ∃ a : ZMod p, algebraMap (ZMod p) k a = x := by
  classical
  let P : Polynomial k := X ^ p - X
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hP_deg : P.natDegree = p := by
    have hlt : (X : Polynomial k).natDegree < (X ^ p : Polynomial k).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  let S : Finset k := Finset.univ.image (algebraMap (ZMod p) k)
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) k).injective, Finset.card_univ,
      ZMod.card]
  have hS_sub : S.val ⊆ P.roots := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hy)
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hS_le : S.val ≤ P.roots := (Multiset.le_iff_subset S.nodup).mpr hS_sub
  have hcard_le : P.roots.card ≤ S.val.card := by
    rw [← Finset.card_def, hS_card, ← hP_deg]
    exact Polynomial.card_roots' P
  have hS_eq : S.val = P.roots := Multiset.eq_of_le_of_card_le hS_le hcard_le
  have hx_mem : x ∈ S := by
    rw [Finset.mem_def, hS_eq, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_mem
  exact ⟨a, ha⟩

private lemma exists_zmod_pow_eq_root_of_unity {p m : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (ZMod p) Ω] (hm0 : 0 < m) (hm_dvd : m ∣ p - 1) {u : Ωˣ} (hu : (u : Ω) ^ m = 1) :
    ∃ d : (ZMod p)ˣ, algebraMap (ZMod p) Ω ((d ^ ((p - 1) / m))⁻¹ : (ZMod p)ˣ) = (u : Ω) := by
  classical
  let P : Polynomial Ω := X ^ m - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have := congrArg (fun q : Polynomial Ω => q.coeff m) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      Nat.ne_of_gt hm0, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  have hP_deg : P.natDegree = m := by
    have hlt : (1 : Polynomial Ω).natDegree < (X ^ m : Polynomial Ω).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hm0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let k := (p - 1) / m
  have hmk : m * k = p - 1 := Nat.mul_div_cancel' hm_dvd
  let f : Fin m → Ω := fun i => algebraMap (ZMod p) Ω ((g ^ (i.1 * k))⁻¹ : (ZMod p)ˣ)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1 : (g ^ (i.1 * k))⁻¹ = (g ^ (j.1 * k))⁻¹ :=
      Units.ext ((algebraMap (ZMod p) Ω).injective hij)
    have h2 : g ^ (i.1 * k) = g ^ (j.1 * k) := inv_injective h1
    have hmod : i.1 * k ≡ j.1 * k [MOD orderOf g] := pow_eq_pow_iff_modEq.mp h2
    rw [hord, ← hmk] at hmod
    have hdvd : m * k ∣ Int.natAbs ((i.1 : ℤ) * k - j.1 * k) := by
      exact (Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)))
    have hk_pos : 0 < k := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [hk0, mul_zero] at hmk
      omega
    have hdvd_m : m ∣ Int.natAbs ((i.1 : ℤ) - j.1) := by
      have hfact : Int.natAbs ((i.1 : ℤ) * k - j.1 * k) = Int.natAbs ((i.1 : ℤ) - j.1) * k := by
        rw [show (i.1 : ℤ) * k - j.1 * k = ((i.1 : ℤ) - j.1) * k by ring, Int.natAbs_mul,
          Int.natAbs_natCast]
      rw [hfact] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_right hk_pos hdvd
    have hlt : Int.natAbs ((i.1 : ℤ) - j.1) < m := by omega
    have hzero : Int.natAbs ((i.1 : ℤ) - j.1) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_m hlt
    exact Fin.ext (by omega)
  let S : Finset Ω := Finset.univ.image f
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S.val ⊆ P.roots := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hy)
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have hpow1 : (((g ^ (i.1 * k))⁻¹ : (ZMod p)ˣ) ^ m : (ZMod p)ˣ) = 1 := by
      rw [inv_pow, ← pow_mul, show i.1 * k * m = (m * k) * i.1 by ring, hmk, ← hord, pow_mul,
        pow_orderOf_eq_one, one_pow, inv_one]
    have hpow2 : (f i) ^ m = 1 := by
      dsimp only [f]
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one, map_one]
    rw [hpow2, sub_self]
  have hS_eq : S.val = P.roots :=
    Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
      (by rw [← Finset.card_def, hS_card, ← hP_deg]; exact Polynomial.card_roots' P)
  have hu_mem : (u : Ω) ∈ S := by
    rw [Finset.mem_def, hS_eq, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hu,
      sub_self]
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu_mem
  refine ⟨g ^ i.1, ?_⟩
  rw [← pow_mul]
  exact hi

private lemma frobenius_comp_variableChange_diag {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (ZMod p) Ω]
    {E₀ E₁ : WeierstrassCurve (ZMod p)} [E₀.IsElliptic] [E₁.IsElliptic]
    (u : Ωˣ) (hC : (⟨u, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₁⁄Ω).toAffine)
    (hCf : (⟨u ^ p, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₁⁄Ω).toAffine) :
    (TauCeti.Isogeny.baseChangeFrobenius Ω E₁.toAffine).comp
        (TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hC) =
      (TauCeti.Isogeny.variableChangeIsogeny ⟨u ^ p, 0, 0, 0⟩ hCf).comp
        (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine) := by
  have _ : (E₀⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E₀.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E₀.isUnit_Δ.map _⟩
  have _ : (E₁⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E₁.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E₁.isUnit_Δ.map _⟩
  have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hinv_u : ∀ v : Ωˣ, (⟨v, 0, 0, 0⟩ : VariableChange Ω)⁻¹ = ⟨v⁻¹, 0, 0, 0⟩ := fun v =>
    (eq_inv_of_mul_eq_one_left (variableChange_diag_mul_eq_one (inv_mul_cancel v))).symm
  have hvc_X : ∀ (v : Ωˣ)
      (hv : (⟨v, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₁⁄Ω).toAffine),
      (TauCeti.Isogeny.variableChangeIsogeny ⟨v, 0, 0, 0⟩ hv).fieldPullback
        (E₁⁄Ω).toAffine.genericX =
        algebraMap Ω (E₀⁄Ω).toAffine.FunctionField (v⁻¹ : Ωˣ) ^ 2 * (E₀⁄Ω).toAffine.genericX := by
    intro v hv
    rw [genericX_eq_of, TauCeti.Isogeny.fieldPullback_algebraMap,
      TauCeti.Isogeny.variableChangeIsogeny_pullback, TauCeti.Isogeny.variableChangePullback_apply,
      CoordinateRing.variableChangeEquiv_symm_of_X, hinv_u]
    simp only [map_mul, map_pow, map_zero, add_zero,
      ← IsScalarTower.algebraMap_apply Ω (E₀⁄Ω).toAffine.CoordinateRing
        (E₀⁄Ω).toAffine.FunctionField, ← genericX_eq_of]
  have hvc_Y : ∀ (v : Ωˣ)
      (hv : (⟨v, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₁⁄Ω).toAffine),
      (TauCeti.Isogeny.variableChangeIsogeny ⟨v, 0, 0, 0⟩ hv).fieldPullback
        (E₁⁄Ω).toAffine.genericY =
        algebraMap Ω (E₀⁄Ω).toAffine.FunctionField (v⁻¹ : Ωˣ) ^ 3 * (E₀⁄Ω).toAffine.genericY := by
    intro v hv
    rw [genericY_eq_root, TauCeti.Isogeny.fieldPullback_algebraMap,
      TauCeti.Isogeny.variableChangeIsogeny_pullback, TauCeti.Isogeny.variableChangePullback_apply,
      CoordinateRing.variableChangeEquiv_symm_root, hinv_u]
    simp only [map_mul, map_pow, map_zero, mul_zero, zero_mul, add_zero,
      ← IsScalarTower.algebraMap_apply Ω (E₀⁄Ω).toAffine.CoordinateRing
        (E₀⁄Ω).toAffine.FunctionField, ← genericY_eq_root]
  refine TauCeti.Isogeny.eq_of_pullback_coords rfl _ _ ?_ ?_
  · rw [← TauCeti.Isogeny.fieldPullback_algebraMap, ← TauCeti.Isogeny.fieldPullback_algebraMap,
      ← genericX_eq_of, TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.comp_fieldPullback,
      AlgHom.comp_apply, AlgHom.comp_apply,
      TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericX, hcard, map_pow, hvc_X u hC,
      mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, ← map_pow, ← Units.val_pow_eq_pow_val, inv_pow,
      hvc_X (u ^ p) hCf, map_mul, map_pow, AlgHom.commutes,
      TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericX, hcard]
  · rw [← TauCeti.Isogeny.fieldPullback_algebraMap, ← TauCeti.Isogeny.fieldPullback_algebraMap,
      ← genericY_eq_root, TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.comp_fieldPullback,
      AlgHom.comp_apply, AlgHom.comp_apply,
      TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericY, hcard, map_pow, hvc_Y u hC,
      mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, ← map_pow, ← Units.val_pow_eq_pow_val, inv_pow,
      hvc_Y (u ^ p) hCf, map_mul, map_pow, AlgHom.commutes,
      TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericY, hcard]

private lemma frobeniusTrace_eq_of_quad_baseChange {p : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (ZMod p) Ω]
    (E : WeierstrassCurve (ZMod p)) [E.IsElliptic] {t : ℤ}
    (hquad :
      (TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.baseChangeFrobenius Ω E.toAffine)) ^ 2 -
        t • TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.baseChangeFrobenius Ω E.toAffine) +
        (p : ℤ) • 1 = 0) :
    E.frobeniusTrace = t := by
  have _ : (E⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E.isUnit_Δ.map _⟩
  let π := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny E.toAffine)
  have hchar : π ^ 2 - E.frobeniusTrace • π + (p : ℤ) • 1 = 0 := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny E.toAffine
    rw [Nat.card_zmod, ← TauCeti.Isogeny.Hom.mul_def, ← sq, ← TauCeti.Isogeny.Hom.one_def,
      ← natCast_zsmul] at h
    change π ^ 2 = E.frobeniusTrace • π - (p : ℤ) • 1 at h
    rw [h]; abel
  let π_Ω : TauCeti.Isogeny.Hom (E⁄Ω).toAffine (E⁄Ω).toAffine :=
    TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.baseChangeFrobenius Ω E.toAffine)
  have hπ_map : π.map (algebraMap (ZMod p) Ω) = π_Ω := by
    dsimp only [π, π_Ω]
    rw [TauCeti.Isogeny.baseChangeFrobenius_def, TauCeti.Isogeny.Hom.ofIsogeny_map]; rfl
  have hchar_Ω : π_Ω ^ 2 - E.frobeniusTrace • π_Ω + (p : ℤ) • 1 = 0 := by
    have h := congrArg (TauCeti.Isogeny.Hom.mapRingHom (W₁ := E.toAffine) (algebraMap (ZMod p) Ω))
      hchar
    simp only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
      TauCeti.Isogeny.Hom.mapRingHom_apply] at h
    rw [hπ_map] at h
    exact h
  have hdiff : (E.frobeniusTrace - t) • π_Ω = 0 := by
    have h2 : (E.frobeniusTrace - t) • π_Ω =
        (π_Ω ^ 2 - t • π_Ω + (p : ℤ) • 1) - (π_Ω ^ 2 - E.frobeniusTrace • π_Ω + (p : ℤ) • 1) := by
      rw [sub_smul]; abel
    rw [h2, hquad, hchar_Ω, sub_self]
  have hmul_dual :
      ((E.frobeniusTrace - t) * (p : ℤ)) •
        (1 : TauCeti.Isogeny.Hom (E⁄Ω).toAffine (E⁄Ω).toAffine) = 0 := by
    have h1 := congrArg (fun f : TauCeti.Isogeny.Hom (E⁄Ω).toAffine _ => f.comp π_Ω.dual) hdiff
    rw [TauCeti.Isogeny.Hom.zero_comp, TauCeti.Isogeny.Hom.zsmul_comp,
      TauCeti.Isogeny.Hom.comp_dual_self] at h1
    have hdeg : π_Ω.degree = p :=
      (congrArg TauCeti.Isogeny.Hom.degree hπ_map).symm.trans <|
        (TauCeti.Isogeny.Hom.degree_map π (algebraMap (ZMod p) Ω)).trans (by
          dsimp only [π]
          rw [TauCeti.Isogeny.Hom.degree_ofIsogeny, TauCeti.Isogeny.degree_frobeniusIsogeny,
            Nat.card_zmod])
    rw [hdeg, ← TauCeti.Isogeny.Hom.one_def, ← natCast_zsmul, smul_smul] at h1
    exact h1
  have hzero : (E.frobeniusTrace - t) * (p : ℤ) = 0 := by
    apply TauCeti.Isogeny.Hom.zsmul_id_injective (W₁ := (E⁄Ω).toAffine)
    dsimp only
    rw [← TauCeti.Isogeny.Hom.one_def, hmul_dual, zero_smul]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hp0)

private lemma twist_frobeniusTrace_eq {p m : ℕ} [Fact p.Prime] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra (ZMod p) Ω]
    {E₀ E_d : WeierstrassCurve (ZMod p)} [E₀.IsElliptic] [E_d.IsElliptic]
    {u : Ωˣ} {d : (ZMod p)ˣ} {t : ℤ}
    (hm0 : 0 < m) (hm_dvd : m ∣ p - 1)
    (hu_eq : algebraMap (ZMod p) Ω ((d ^ ((p - 1) / m))⁻¹ : (ZMod p)ˣ) = (u : Ω))
    (hB_cond : ∀ w : Ωˣ, (w : Ω) ^ m = algebraMap (ZMod p) Ω (d : ZMod p) →
      (⟨w, 0, 0, 0⟩ : VariableChange Ω) • (E_d⁄Ω).toAffine = (E₀⁄Ω).toAffine)
    (hA : (⟨u, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₀⁄Ω).toAffine)
    (hψ_quad :
      let ψ := TauCeti.Isogeny.Hom.ofIsogeny
        ((TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hA).comp
          (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine))
      ψ ^ 2 - t • ψ + (p : ℤ) • 1 = 0) :
    E_d.frobeniusTrace = t := by
  have _ : (E₀⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E₀.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E₀.isUnit_Δ.map _⟩
  have _ : (E_d⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E_d.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E_d.isUnit_Δ.map _⟩
  let Q : Polynomial Ω := X ^ m - C (algebraMap (ZMod p) Ω (d : ZMod p))
  have hQ_deg : Q.degree ≠ 0 := by
    have hlt : (C (algebraMap (ZMod p) Ω (d : ZMod p))).degree < (X ^ m : Polynomial Ω).degree :=
      Polynomial.degree_C_le.trans_lt (by rw [Polynomial.degree_X_pow]; exact_mod_cast hm0)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    exact_mod_cast Nat.ne_of_gt hm0
  obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_root Q hQ_deg
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hw0
  have hw0_ne : w0 ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.ne_of_gt hm0)] at hw0
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) Ω).injective).mpr d.ne_zero hw0.symm
  let w : Ωˣ := Units.mk0 w0 hw0_ne
  have hB : (⟨w, 0, 0, 0⟩ : VariableChange Ω) • (E_d⁄Ω).toAffine = (E₀⁄Ω).toAffine := hB_cond w hw0
  have hBinv : (⟨w⁻¹, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E_d⁄Ω).toAffine := by
    rw [← hB, ← mul_smul, variableChange_diag_mul_eq_one (inv_mul_cancel w), one_smul]
  have hwp : (w * (w⁻¹) ^ p : Ωˣ) = u := by
    apply Units.ext
    have hmk : m * ((p - 1) / m) = p - 1 := Nat.mul_div_cancel' hm_dvd
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    have hpow : (w : Ω) ^ (p - 1) = algebraMap (ZMod p) Ω ((d ^ ((p - 1) / m)) : (ZMod p)ˣ) := by
      conv_lhs => rw [← hmk]
      rw [pow_mul, show (w : Ω) ^ m = algebraMap (ZMod p) Ω (d : ZMod p) from hw0,
        ← map_pow, Units.val_pow_eq_pow_val]
    have h1 : ((w * (w⁻¹) ^ p : Ωˣ) : Ω) = ((w : Ω) ^ (p - 1))⁻¹ := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      rw [pow_succ, mul_inv, mul_comm ((w : Ω) ^ (p - 1))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ w.ne_zero, one_mul]
    rw [h1, hpow, ← map_inv₀, ← Units.val_inv_eq_inv_val]
    exact hu_eq
  have hBinv_frob :
      (⟨(w⁻¹) ^ p, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E_d⁄Ω).toAffine := by
    have hmul : (⟨w, 0, 0, 0⟩ : VariableChange Ω) * ⟨(w⁻¹) ^ p, 0, 0, 0⟩ = ⟨u, 0, 0, 0⟩ := by
      ext
      · change ((w * (w⁻¹) ^ p : Ωˣ) : Ω) = (u : Ω); rw [hwp]
      · simp [VariableChange.mul_def]
      · simp [VariableChange.mul_def]
      · simp [VariableChange.mul_def]
    have h1 : (⟨w, 0, 0, 0⟩ : VariableChange Ω) •
        ((⟨(w⁻¹) ^ p, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine) =
        (⟨w, 0, 0, 0⟩ : VariableChange Ω) • (E_d⁄Ω).toAffine := by
      rw [← mul_smul, hmul, hA, hB]
    have h2 := congrArg ((⟨w⁻¹, 0, 0, 0⟩ : VariableChange Ω) • ·) h1
    rw [← mul_smul, ← mul_smul, ← mul_smul,
      variableChange_diag_mul_eq_one (inv_mul_cancel w), one_mul, one_smul] at h2
    exact h2
  have hconj_iso :
      (TauCeti.Isogeny.variableChangeIsogeny ⟨w, 0, 0, 0⟩ hB).comp
        ((TauCeti.Isogeny.baseChangeFrobenius Ω E_d.toAffine).comp
          (TauCeti.Isogeny.variableChangeIsogeny ⟨w⁻¹, 0, 0, 0⟩ hBinv)) =
      (TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hA).comp
        (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine) := by
    rw [frobenius_comp_variableChange_diag w⁻¹ hBinv hBinv_frob, ← TauCeti.Isogeny.comp_assoc,
      TauCeti.Isogeny.variableChangeIsogeny_comp]
    congr 1
    exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr (by
      ext
      · change ((w * (w⁻¹) ^ p : Ωˣ) : Ω) = (u : Ω); rw [hwp]
      · simp [VariableChange.mul_def]
      · simp [VariableChange.mul_def]
      · simp [VariableChange.mul_def])
  let α := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny ⟨w, 0, 0, 0⟩ hB)
  let β := TauCeti.Isogeny.Hom.ofIsogeny
    (TauCeti.Isogeny.variableChangeIsogeny ⟨w⁻¹, 0, 0, 0⟩ hBinv)
  have hβα : β.comp α = 1 := by
    dsimp only [α, β]
    rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.variableChangeIsogeny_comp,
      show TauCeti.Isogeny.variableChangeIsogeny
          ((⟨w⁻¹, 0, 0, 0⟩ : VariableChange Ω) * ⟨w, 0, 0, 0⟩) (by rw [mul_smul, hB, hBinv]) =
        TauCeti.Isogeny.id (E_d⁄Ω).toAffine by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ _)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr
          (variableChange_diag_mul_eq_one (inv_mul_cancel w)),
      ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
  have hαβ : α.comp β = 1 := by
    dsimp only [α, β]
    rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.variableChangeIsogeny_comp,
      show TauCeti.Isogeny.variableChangeIsogeny
          ((⟨w, 0, 0, 0⟩ : VariableChange Ω) * ⟨w⁻¹, 0, 0, 0⟩) (by rw [mul_smul, hBinv, hB]) =
        TauCeti.Isogeny.id (E₀⁄Ω).toAffine by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ _)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr
          (variableChange_diag_mul_eq_one (mul_inv_cancel w)),
      ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
  let π_d := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.baseChangeFrobenius Ω E_d.toAffine)
  let ψ := TauCeti.Isogeny.Hom.ofIsogeny
    ((TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hA).comp
      (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine))
  have hψ_eq : ψ = (α.comp π_d).comp β := by
    dsimp only [ψ, α, β, π_d]
    rw [← hconj_iso, ← TauCeti.Isogeny.comp_assoc,
      TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
  have hπ_d_eq : π_d = (β.comp ψ).comp α := by
    rw [hψ_eq, ← TauCeti.Isogeny.Hom.comp_assoc β, ← TauCeti.Isogeny.Hom.comp_assoc β α, hβα,
      TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.id_comp, TauCeti.Isogeny.Hom.comp_assoc,
      hβα, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id]
  have hπ_d_quad : π_d ^ 2 - t • π_d + (p : ℤ) • 1 = 0 := by
    have hsq : π_d ^ 2 = (β.comp (ψ ^ 2)).comp α := by
      rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def, hπ_d_eq]
      simp only [TauCeti.Isogeny.Hom.comp_assoc]
      rw [← TauCeti.Isogeny.Hom.comp_assoc α β, hαβ, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.id_comp]
    have hconj : (β.comp (ψ ^ 2 - t • ψ + (p : ℤ) • 1)).comp α =
        π_d ^ 2 - t • π_d + (p : ℤ) • 1 := by
      simp only [TauCeti.Isogeny.Hom.comp_add, TauCeti.Isogeny.Hom.comp_sub,
        TauCeti.Isogeny.Hom.add_comp, TauCeti.Isogeny.Hom.sub_comp,
        TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.zsmul_comp,
        ← hsq, ← hπ_d_eq, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id, hβα]
    rw [← hconj, hψ_quad, TauCeti.Isogeny.Hom.comp_zero, TauCeti.Isogeny.Hom.zero_comp]
  exact frobeniusTrace_eq_of_quad_baseChange E_d hπ_d_quad

private lemma supersingular_trace_zero_of_u_pow_succ_eq_one {p : ℕ} [Fact p.Prime] {Ω : Type*}
    [Field Ω] [Algebra (ZMod p) Ω]
    (E₀ : WeierstrassCurve (ZMod p)) [E₀.IsElliptic] {t : ℤ}
    (htr0 : E₀.frobeniusTrace = 0)
    (u : Ωˣ) (hup : u * u ^ p = 1)
    (hA : (⟨u, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₀⁄Ω).toAffine)
    (hψ_quad :
      let ψ := TauCeti.Isogeny.Hom.ofIsogeny
        ((TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hA).comp
          (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine))
      ψ ^ 2 - t • ψ + (p : ℤ) • 1 = 0) :
    E₀.frobeniusTrace = t := by
  have _ : (E₀⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E₀.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E₀.isUnit_Δ.map _⟩
  have hAf : (⟨u ^ p, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₀⁄Ω).toAffine := by
    have h1 := congrArg ((⟨u ^ p, 0, 0, 0⟩ : VariableChange Ω) • ·) hA
    rw [← mul_smul, variableChange_diag_mul_eq_one (by rw [mul_comm]; exact hup), one_smul] at h1
    exact h1.symm
  let π₀ := TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine
  let α := TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hA
  let ψ_iso := α.comp π₀
  have hψ_sq_iso : ψ_iso.comp ψ_iso = π₀.comp π₀ := by
    dsimp only [ψ_iso, α, π₀]
    rw [TauCeti.Isogeny.comp_assoc, ← TauCeti.Isogeny.comp_assoc π₀,
      frobenius_comp_variableChange_diag u hA hAf, ← TauCeti.Isogeny.comp_assoc,
      ← TauCeti.Isogeny.comp_assoc, TauCeti.Isogeny.variableChangeIsogeny_comp,
      show TauCeti.Isogeny.variableChangeIsogeny
          ((⟨u, 0, 0, 0⟩ : VariableChange Ω) * ⟨u ^ p, 0, 0, 0⟩) (by rw [mul_smul, hAf, hA]) =
        TauCeti.Isogeny.id (E₀⁄Ω).toAffine by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ _)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr
          (variableChange_diag_mul_eq_one hup),
      TauCeti.Isogeny.id_comp]
  let π_hom := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.frobeniusIsogeny E₀.toAffine)
  have hπ_sq : (TauCeti.Isogeny.Hom.ofIsogeny π₀) ^ 2 + (p : ℤ) • 1 = 0 := by
    have h := TauCeti.Isogeny.ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny E₀.toAffine
    rw [htr0, zero_smul, zero_sub, Nat.card_zmod, ← TauCeti.Isogeny.Hom.mul_def, ← sq,
      ← TauCeti.Isogeny.Hom.one_def, ← natCast_zsmul] at h
    have h0 : π_hom ^ 2 + (p : ℤ) • 1 = 0 := by
      change π_hom ^ 2 = -((p : ℤ) • 1) at h
      rw [h]; abel
    have hm := congrArg
      (TauCeti.Isogeny.Hom.mapRingHom (W₁ := E₀.toAffine) (algebraMap (ZMod p) Ω)) h0
    simp only [map_add, map_pow, map_zsmul, map_one, map_zero,
      TauCeti.Isogeny.Hom.mapRingHom_apply] at hm
    have hmap : π_hom.map (algebraMap (ZMod p) Ω) = TauCeti.Isogeny.Hom.ofIsogeny π₀ := by
      dsimp only [π_hom, π₀]
      rw [TauCeti.Isogeny.baseChangeFrobenius_def, TauCeti.Isogeny.Hom.ofIsogeny_map]; rfl
    rwa [hmap] at hm
  let ψ := TauCeti.Isogeny.Hom.ofIsogeny ψ_iso
  have hψ_sq : ψ ^ 2 + (p : ℤ) • 1 = 0 := by
    have h1 : ψ ^ 2 = (TauCeti.Isogeny.Hom.ofIsogeny π₀) ^ 2 := by
      dsimp only [ψ]
      rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def,
        TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        hψ_sq_iso]
    rw [h1]; exact hπ_sq
  have htψ : t • ψ = 0 := by
    have h2 : t • ψ = (ψ ^ 2 + (p : ℤ) • 1) - (ψ ^ 2 - t • ψ + (p : ℤ) • 1) := by abel
    rw [h2, hψ_sq, hψ_quad, sub_self]
  have hmul :
      (t * (p : ℤ)) • (1 : TauCeti.Isogeny.Hom (E₀⁄Ω).toAffine (E₀⁄Ω).toAffine) = 0 := by
    have h1 := congrArg (fun f : TauCeti.Isogeny.Hom (E₀⁄Ω).toAffine _ => f.comp ψ.dual) htψ
    rw [TauCeti.Isogeny.Hom.zero_comp, TauCeti.Isogeny.Hom.zsmul_comp,
      TauCeti.Isogeny.Hom.comp_dual_self] at h1
    have hdeg : ψ.degree = p := by
      have hπ_deg : π₀.degree = p := by
        have hmap : π_hom.map (algebraMap (ZMod p) Ω) = TauCeti.Isogeny.Hom.ofIsogeny π₀ := by
          dsimp only [π_hom, π₀]
          rw [TauCeti.Isogeny.baseChangeFrobenius_def, TauCeti.Isogeny.Hom.ofIsogeny_map]; rfl
        exact (TauCeti.Isogeny.Hom.degree_ofIsogeny π₀).symm.trans <|
          (congrArg TauCeti.Isogeny.Hom.degree hmap).symm.trans <|
            (TauCeti.Isogeny.Hom.degree_map π_hom (algebraMap (ZMod p) Ω)).trans (by
              dsimp only [π_hom]
              rw [TauCeti.Isogeny.Hom.degree_ofIsogeny, TauCeti.Isogeny.degree_frobeniusIsogeny,
                Nat.card_zmod])
      dsimp only [ψ, ψ_iso, α]
      rw [TauCeti.Isogeny.Hom.degree_ofIsogeny, TauCeti.Isogeny.degree_comp,
        TauCeti.Isogeny.degree_variableChangeIsogeny, one_mul, hπ_deg]
    rw [hdeg, ← TauCeti.Isogeny.Hom.one_def, ← natCast_zsmul, smul_smul] at h1
    exact h1
  have ht0 : t = 0 := by
    have h0 : t * (p : ℤ) = 0 := by
      apply TauCeti.Isogeny.Hom.zsmul_id_injective (W₁ := (E₀⁄Ω).toAffine)
      dsimp only
      rw [← TauCeti.Isogeny.Hom.one_def, hmul, zero_smul]
    exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [htr0, ht0]

private lemma exists_twist_frobeniusTrace_eq
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra (ZMod p) Ω]
    {t : ℤ} {j₀ : ZMod p}
    (E₀ : WeierstrassCurve (ZMod p)) [E₀.IsElliptic] (hE₀_short : E₀.IsShortNF)
    (hE₀_j : E₀.j = j₀)
    (hE₀_cases :
      (j₀ = 0 ∧ E₀ = shortWeierstrass 0 1) ∨
      (j₀ = 1728 ∧ E₀ = shortWeierstrass 1 0) ∨
      (j₀ ≠ 0 ∧ j₀ ≠ 1728))
    (A : VariableChange Ω) (hA : A • (E₀⁄Ω).toAffine = (E₀⁄Ω).toAffine)
    (hψ_quad :
      let ψ := TauCeti.Isogeny.Hom.ofIsogeny
        ((TauCeti.Isogeny.variableChangeIsogeny A hA).comp
          (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine))
      ψ ^ 2 - t • ψ + (p : ℤ) • 1 = 0) :
    ∃ (E' : WeierstrassCurve (ZMod p)) (_ : E'.IsElliptic),
      E'.IsShortNF ∧ E'.frobeniusTrace = t := by
  have hp : p.Prime := Fact.out
  have _ : (E₀⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E₀.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E₀.isUnit_Δ.map _⟩
  have h2p : (2 : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have h3p : (3 : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0))
  have h2Ω : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod p) Ω) 2]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) Ω).injective).mpr h2p
  have h3Ω : (3 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap (ZMod p) Ω) 3]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) Ω).injective).mpr h3p
  have hE₀Ω_short : (E₀⁄Ω).IsShortNF :=
    ⟨by change algebraMap (ZMod p) Ω E₀.a₁ = 0; rw [hE₀_short.a₁, map_zero],
     by change algebraMap (ZMod p) Ω E₀.a₂ = 0; rw [hE₀_short.a₂, map_zero],
     by change algebraMap (ZMod p) Ω E₀.a₃ = 0; rw [hE₀_short.a₃, map_zero]⟩
  have hA_w : A • (E₀⁄Ω) = E₀⁄Ω :=
    WeierstrassCurve.ext (congrArg WeierstrassCurve.a₁ hA) (congrArg WeierstrassCurve.a₂ hA)
      (congrArg WeierstrassCurve.a₃ hA) (congrArg WeierstrassCurve.a₄ hA)
      (congrArg WeierstrassCurve.a₆ hA)
  have _ : (E₀⁄Ω).IsShortNF := hE₀Ω_short
  have _ : (A • (E₀⁄Ω)).IsShortNF := by rwa [hA_w]
  have hA_mk : A = ⟨A.u, 0, 0, 0⟩ :=
    A.eq_mk_u_of_isShortNF (E₀⁄Ω) (.of_ne_zero h2Ω) (.of_ne_zero h3Ω)
  let u := A.u
  have hAu : (⟨u, 0, 0, 0⟩ : VariableChange Ω) • (E₀⁄Ω).toAffine = (E₀⁄Ω).toAffine := by
    rwa [← hA_mk]
  have hψ_quad_u :
      let ψ := TauCeti.Isogeny.Hom.ofIsogeny
        ((TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hAu).comp
          (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine))
      ψ ^ 2 - t • ψ + (p : ℤ) • 1 = 0 := by
    have h1 : TauCeti.Isogeny.variableChangeIsogeny A hA =
        TauCeti.Isogeny.variableChangeIsogeny ⟨u, 0, 0, 0⟩ hAu :=
      (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr hA_mk
    simpa only [h1] using hψ_quad
  have h2_dvd : 2 ∣ p - 1 := by
    have hodd : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
    omega
  rcases hE₀_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hj0, hj1728⟩
  · -- Case `j₀ = 0`, `E₀ = shortWeierstrass 0 1`, `u ^ 6 = 1`.
    have hu6 : (u : Ω) ^ 6 = 1 := by
      have ha6 := WeierstrassCurve.variableChange_a₆_of_isShortNF
        (W := (shortWeierstrass (0 : ZMod p) 1)⁄Ω) (C := A) (.of_ne_zero h2Ω) (.of_ne_zero h3Ω)
      rw [hA_w] at ha6
      have h1 : ((shortWeierstrass (0 : ZMod p) 1)⁄Ω).a₆ = 1 := by
        change algebraMap (ZMod p) Ω 1 = 1; exact map_one _
      rw [h1, mul_one, Units.val_inv_eq_inv_val, inv_pow] at ha6
      have hinv := congrArg (· * (u : Ω) ^ 6) ha6
      rw [one_mul, inv_mul_cancel₀ (pow_ne_zero 6 u.ne_zero)] at hinv
      exact hinv
    have hp3_cases : p % 3 = 1 ∨ p % 3 = 2 := by
      have hne0 : p % 3 ≠ 0 := fun h0 => by
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
        omega
      omega
    rcases hp3_cases with hp3 | hp3
    · have h6_dvd : 6 ∣ p - 1 := by omega
      obtain ⟨d, hd⟩ := exists_zmod_pow_eq_root_of_unity (m := 6) (by norm_num) h6_dvd hu6
      let E_d := shortWeierstrass (0 : ZMod p) (d : ZMod p)
      have hΔ_d : E_d.Δ ≠ 0 := by
        rw [shortWeierstrass_Δ]
        intro h
        have h1 : (2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3 * (d : ZMod p) ^ 2 = 0 := by
          linear_combination -h
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2p) (pow_ne_zero 3 h3p))
          (pow_ne_zero 2 d.ne_zero) h1
      have _ : E_d.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ_d⟩
      refine ⟨E_d, inferInstance, isShortNF_shortWeierstrass (0 : ZMod p) (d : ZMod p),
        twist_frobeniusTrace_eq (m := 6) (by norm_num) h6_dvd hd ?_ hAu hψ_quad_u⟩
      intro w hw
      refine variableChange_diag_smul_baseChange_short (isShortNF_shortWeierstrass _ _)
        (isShortNF_shortWeierstrass _ _) w ?_ ?_
      · change ((w⁻¹ : Ωˣ) : Ω) ^ 4 * algebraMap (ZMod p) Ω 0 = algebraMap (ZMod p) Ω 0
        rw [map_zero, mul_zero]
      · change ((w⁻¹ : Ωˣ) : Ω) ^ 6 * algebraMap (ZMod p) Ω (d : ZMod p) = algebraMap (ZMod p) Ω 1
        rw [map_one, Units.val_inv_eq_inv_val, inv_pow, ← hw,
          inv_mul_cancel₀ (pow_ne_zero 6 w.ne_zero)]
    · by_cases hu2 : (u : Ω) ^ 2 = 1
      · obtain ⟨d, hd⟩ := exists_zmod_pow_eq_root_of_unity (m := 2) (by norm_num) h2_dvd hu2
        let E_d := shortWeierstrass (0 : ZMod p) ((d : ZMod p) ^ 3)
        have hΔ_d : E_d.Δ ≠ 0 := by
          rw [shortWeierstrass_Δ]
          intro h
          have h1 : (2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3 * (d : ZMod p) ^ 6 = 0 := by
            linear_combination -h
          exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2p) (pow_ne_zero 3 h3p))
            (pow_ne_zero 6 d.ne_zero) h1
        have _ : E_d.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ_d⟩
        refine ⟨E_d, inferInstance, isShortNF_shortWeierstrass (0 : ZMod p) ((d : ZMod p) ^ 3),
          twist_frobeniusTrace_eq (m := 2) (by norm_num) h2_dvd hd ?_ hAu hψ_quad_u⟩
        intro w hw
        refine variableChange_diag_smul_baseChange_short (isShortNF_shortWeierstrass _ _)
          (isShortNF_shortWeierstrass _ _) w ?_ ?_
        · change ((w⁻¹ : Ωˣ) : Ω) ^ 4 * algebraMap (ZMod p) Ω 0 = algebraMap (ZMod p) Ω 0
          rw [map_zero, mul_zero]
        · change ((w⁻¹ : Ωˣ) : Ω) ^ 6 * algebraMap (ZMod p) Ω ((d : ZMod p) ^ 3) =
            algebraMap (ZMod p) Ω 1
          rw [map_one, map_pow, ← hw, ← pow_mul, Units.val_inv_eq_inv_val, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 6 w.ne_zero)]
      · have h6_dvd : 6 ∣ p + 1 := by
          have hodd : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
          omega
        have hup : u * u ^ p = 1 := by
          apply Units.ext
          rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, ← pow_succ']
          obtain ⟨q, hq⟩ := h6_dvd
          rw [hq, pow_mul, hu6, one_pow]
        exact ⟨shortWeierstrass 0 1, inferInstance, hE₀_short,
          supersingular_trace_zero_of_u_pow_succ_eq_one (shortWeierstrass 0 1)
            (frobeniusTrace_shortWeierstrass_zero_one hp5 hp3) u hup hAu hψ_quad_u⟩
  · -- Case `j₀ = 1728`, `E₀ = shortWeierstrass 1 0`, `u ^ 4 = 1`.
    have hu4 : (u : Ω) ^ 4 = 1 := by
      have ha4 := WeierstrassCurve.variableChange_a₄_of_isShortNF
        (W := (shortWeierstrass (1 : ZMod p) 0)⁄Ω) (C := A) (.of_ne_zero h2Ω)
      rw [hA_w] at ha4
      have h1 : ((shortWeierstrass (1 : ZMod p) 0)⁄Ω).a₄ = 1 := by
        change algebraMap (ZMod p) Ω 1 = 1; exact map_one _
      rw [h1, mul_one, Units.val_inv_eq_inv_val, inv_pow] at ha4
      have hinv := congrArg (· * (u : Ω) ^ 4) ha4
      rw [one_mul, inv_mul_cancel₀ (pow_ne_zero 4 u.ne_zero)] at hinv
      exact hinv
    have hp4_cases : p % 4 = 1 ∨ p % 4 = 3 := by
      have hodd : p % 2 = 1 := hp.odd_of_ne_two (by omega) |> Nat.odd_iff.mp
      omega
    rcases hp4_cases with hp4 | hp4
    · have h4_dvd : 4 ∣ p - 1 := by omega
      obtain ⟨d, hd⟩ := exists_zmod_pow_eq_root_of_unity (m := 4) (by norm_num) h4_dvd hu4
      let E_d := shortWeierstrass (d : ZMod p) 0
      have hΔ_d : E_d.Δ ≠ 0 := by
        rw [shortWeierstrass_Δ]
        intro h
        have h1 : (2 : ZMod p) ^ 6 * (d : ZMod p) ^ 3 = 0 := by linear_combination -h
        exact mul_ne_zero (pow_ne_zero 6 h2p) (pow_ne_zero 3 d.ne_zero) h1
      have _ : E_d.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ_d⟩
      refine ⟨E_d, inferInstance, isShortNF_shortWeierstrass (d : ZMod p) (0 : ZMod p),
        twist_frobeniusTrace_eq (m := 4) (by norm_num) h4_dvd hd ?_ hAu hψ_quad_u⟩
      intro w hw
      refine variableChange_diag_smul_baseChange_short (isShortNF_shortWeierstrass _ _)
        (isShortNF_shortWeierstrass _ _) w ?_ ?_
      · change ((w⁻¹ : Ωˣ) : Ω) ^ 4 * algebraMap (ZMod p) Ω (d : ZMod p) = algebraMap (ZMod p) Ω 1
        rw [map_one, Units.val_inv_eq_inv_val, inv_pow, ← hw,
          inv_mul_cancel₀ (pow_ne_zero 4 w.ne_zero)]
      · change ((w⁻¹ : Ωˣ) : Ω) ^ 6 * algebraMap (ZMod p) Ω 0 = algebraMap (ZMod p) Ω 0
        rw [map_zero, mul_zero]
    · by_cases hu2 : (u : Ω) ^ 2 = 1
      · obtain ⟨d, hd⟩ := exists_zmod_pow_eq_root_of_unity (m := 2) (by norm_num) h2_dvd hu2
        let E_d := shortWeierstrass ((d : ZMod p) ^ 2) 0
        have hΔ_d : E_d.Δ ≠ 0 := by
          rw [shortWeierstrass_Δ]
          intro h
          have h1 : (2 : ZMod p) ^ 6 * (d : ZMod p) ^ 6 = 0 := by linear_combination -h
          exact mul_ne_zero (pow_ne_zero 6 h2p) (pow_ne_zero 6 d.ne_zero) h1
        have _ : E_d.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ_d⟩
        refine ⟨E_d, inferInstance, isShortNF_shortWeierstrass ((d : ZMod p) ^ 2) (0 : ZMod p),
          twist_frobeniusTrace_eq (m := 2) (by norm_num) h2_dvd hd ?_ hAu hψ_quad_u⟩
        intro w hw
        refine variableChange_diag_smul_baseChange_short (isShortNF_shortWeierstrass _ _)
          (isShortNF_shortWeierstrass _ _) w ?_ ?_
        · change ((w⁻¹ : Ωˣ) : Ω) ^ 4 * algebraMap (ZMod p) Ω ((d : ZMod p) ^ 2) =
            algebraMap (ZMod p) Ω 1
          rw [map_one, map_pow, ← hw, ← pow_mul, Units.val_inv_eq_inv_val, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 4 w.ne_zero)]
        · change ((w⁻¹ : Ωˣ) : Ω) ^ 6 * algebraMap (ZMod p) Ω 0 = algebraMap (ZMod p) Ω 0
          rw [map_zero, mul_zero]
      · have h4_dvd : 4 ∣ p + 1 := by omega
        have hup : u * u ^ p = 1 := by
          apply Units.ext
          rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, ← pow_succ']
          obtain ⟨q, hq⟩ := h4_dvd
          rw [hq, pow_mul, hu4, one_pow]
        exact ⟨shortWeierstrass 1 0, inferInstance, hE₀_short,
          supersingular_trace_zero_of_u_pow_succ_eq_one (shortWeierstrass 1 0)
            (frobeniusTrace_shortWeierstrass_one_zero hp5 hp4) u hup hAu hψ_quad_u⟩
  · -- General case `j₀ ≠ 0, 1728`: `A ∈ {1, -1}` so `u ^ 2 = 1`.
    have hj₀' : (E₀⁄Ω).j ≠ 0 := by
      change (E₀.map (algebraMap (ZMod p) Ω)).j ≠ 0
      rw [WeierstrassCurve.map_j, hE₀_j]
      exact (map_ne_zero_iff _ (algebraMap (ZMod p) Ω).injective).mpr hj0
    have hj₁₇₂₈' : (E₀⁄Ω).j ≠ 1728 := by
      change (E₀.map (algebraMap (ZMod p) Ω)).j ≠ 1728
      rw [WeierstrassCurve.map_j, hE₀_j, ← map_ofNat (algebraMap (ZMod p) Ω) 1728]
      exact fun h => hj1728 ((algebraMap (ZMod p) Ω).injective h)
    have hu2 : (u : Ω) ^ 2 = 1 := by
      rcases WeierstrassCurve.eq_one_or_eq_negVariableChange_of_smul_eq (E := E₀⁄Ω)
          hj₀' hj₁₇₂₈' hA_w with h1 | hneg
      · have : (u : Ω) = 1 := by
          change (A.u : Ω) = 1; rw [h1]; rfl
        rw [this, one_pow]
      · have : (u : Ω) = -1 := by
          change (A.u : Ω) = -1
          rw [hneg, WeierstrassCurve.negVariableChange_u]; rfl
        rw [this]; norm_num
    obtain ⟨d, hd⟩ := exists_zmod_pow_eq_root_of_unity (m := 2) (by norm_num) h2_dvd hu2
    let E_d := shortWeierstrass (E₀.a₄ * (d : ZMod p) ^ 2) (E₀.a₆ * (d : ZMod p) ^ 3)
    have hE₀_eq : E₀ = shortWeierstrass E₀.a₄ E₀.a₆ := by
      ext
      · exact hE₀_short.a₁
      · exact hE₀_short.a₂
      · exact hE₀_short.a₃
      · rfl
      · rfl
    have hΔ_d : E_d.Δ ≠ 0 := by
      have hΔ_rel : E_d.Δ = (d : ZMod p) ^ 6 * E₀.Δ := by
        rw [show E_d.Δ = -16 * (4 * (E₀.a₄ * (d : ZMod p) ^ 2) ^ 3 +
          27 * (E₀.a₆ * (d : ZMod p) ^ 3) ^ 2) from shortWeierstrass_Δ _ _]
        rw [show E₀.Δ = -16 * (4 * E₀.a₄ ^ 3 + 27 * E₀.a₆ ^ 2) by
          conv_lhs => rw [hE₀_eq]
          exact shortWeierstrass_Δ _ _]
        ring
      rw [hΔ_rel]
      exact mul_ne_zero (pow_ne_zero 6 d.ne_zero) E₀.isUnit_Δ.ne_zero
    have _ : E_d.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ_d⟩
    refine ⟨E_d, inferInstance, isShortNF_shortWeierstrass _ _,
      twist_frobeniusTrace_eq (m := 2) (by norm_num) h2_dvd hd ?_ hAu hψ_quad_u⟩
    intro w hw
    refine variableChange_diag_smul_baseChange_short (isShortNF_shortWeierstrass _ _) hE₀_short w
      ?_ ?_
    · change ((w⁻¹ : Ωˣ) : Ω) ^ 4 * algebraMap (ZMod p) Ω (E₀.a₄ * (d : ZMod p) ^ 2) =
        algebraMap (ZMod p) Ω E₀.a₄
      rw [map_mul, map_pow, ← hw, ← pow_mul, Units.val_inv_eq_inv_val, inv_pow,
        mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 4 w.ne_zero), mul_one]
    · change ((w⁻¹ : Ωˣ) : Ω) ^ 6 * algebraMap (ZMod p) Ω (E₀.a₆ * (d : ZMod p) ^ 3) =
        algebraMap (ZMod p) Ω E₀.a₆
      rw [map_mul, map_pow, ← hw, ← pow_mul, Units.val_inv_eq_inv_val, inv_pow,
        mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 6 w.ne_zero), mul_one]

/-- **Prime-field descent of a reduced CM elliptic curve**: given a prime `p ≥ 5`, a field `k`
of characteristic `p`, an integer `t`, and an elliptic curve `E_k / k` admitting a degree-`p`
endomorphism `φ_k` with `φ_k² - t φ_k + p = 0`, there exists an elliptic curve `E'` over `ZMod p`
in short normal form with Frobenius trace `E'.frobeniusTrace = t`. -/
theorem exists_primeField_curve_of_cm_end
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] {t : ℤ}
    (E_k : WeierstrassCurve k) [E_k.IsElliptic]
    (φ_k : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine)
    (hdeg : φ_k.degree = p) (hquad : φ_k ^ 2 - t • φ_k + (p : ℤ) • 1 = 0) :
    ∃ (E' : WeierstrassCurve (ZMod p)) (_ : E'.IsElliptic),
      E'.IsShortNF ∧ E'.frobeniusTrace = t := by
  have hp : p.Prime := Fact.out
  have _ : ExpChar k p := ExpChar.prime hp
  have h2p : (2 : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have h3p : (3 : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
    ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0))
  -- Step 1: Extract a purely inseparable degree-`p` endomorphism `g ∈ {φ_k, t - φ_k}`.
  let φ₂ : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine := t • 1 - φ_k
  have hprod : φ_k * φ₂ = (p : ℤ) • 1 := by
    dsimp only [φ₂]
    have h1 : φ_k * (t • 1 - φ_k) = -(φ_k ^ 2 - t • φ_k) := by
      rw [mul_sub, mul_smul_comm, mul_one, sq]; abel
    rw [h1]; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← hquad]; abel)
  have hφ₂_deg : φ₂.degree = p := by
    have h1 := congrArg TauCeti.Isogeny.Hom.degree hprod
    rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.degree_comp, hdeg,
      TauCeti.Isogeny.Hom.degree_zsmul, TauCeti.Isogeny.Hom.one_def,
      TauCeti.Isogeny.Hom.degree_id, mul_one, Int.natAbs_natCast, sq] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hφ₁_ne : φ_k ≠ 0 := by
    intro h0; rw [h0, TauCeti.Isogeny.Hom.degree_zero] at hdeg; exact hp.ne_zero hdeg.symm
  have hφ₂_ne : φ₂ ≠ 0 := by
    intro h0; rw [h0, TauCeti.Isogeny.Hom.degree_zero] at hφ₂_deg; exact hp.ne_zero hφ₂_deg.symm
  let g₁ := TauCeti.Isogeny.Hom.toIsogeny hφ₁_ne
  let g₂ := TauCeti.Isogeny.Hom.toIsogeny hφ₂_ne
  have hg_comp : g₁.comp g₂ = TauCeti.Isogeny.mulByIntIsogenyOfNeZero E_k.toAffine
      (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) := by
    apply TauCeti.Isogeny.Hom.ofIsogeny_injective
    rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny,
      TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny, ← TauCeti.Isogeny.Hom.mul_def, hprod,
      TauCeti.Isogeny.Hom.one_def, ← TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny]
  have hdvd_comp : p ∣ g₁.inseparableDegree * g₂.inseparableDegree := by
    rw [← TauCeti.Isogeny.inseparableDegree_comp, hg_comp]
    exact TauCeti.Isogeny.dvd_inseparableDegree_mulByIntIsogeny (W := E_k.toAffine) p _ (by
      exact_mod_cast CharP.cast_eq_zero k p)
  obtain ⟨g, hg_deg, hg_insep, hg_quad⟩ :
      ∃ g : TauCeti.Isogeny E_k.toAffine E_k.toAffine,
        g.degree = p ∧ g.inseparableDegree = p ∧
        (TauCeti.Isogeny.Hom.ofIsogeny g) ^ 2 - t • TauCeti.Isogeny.Hom.ofIsogeny g + (p : ℤ) • 1 =
          0 := by
    have hdeg_g₁ : g₁.degree = p := by
      rw [← TauCeti.Isogeny.Hom.degree_ofIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]
      exact hdeg
    have hdeg_g₂ : g₂.degree = p := by
      rw [← TauCeti.Isogeny.Hom.degree_ofIsogeny, TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]
      exact hφ₂_deg
    rcases hp.dvd_mul.mp hdvd_comp with h1 | h2
    · refine ⟨g₁, hdeg_g₁, ?_, by rwa [TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]⟩
      have hmul := g₁.separableDegree_mul_inseparableDegree
      rw [hdeg_g₁] at hmul
      exact Nat.dvd_antisymm (Dvd.intro_left g₁.separableDegree hmul) h1
    · refine ⟨g₂, hdeg_g₂, ?_, ?_⟩
      · have hmul := g₂.separableDegree_mul_inseparableDegree
        rw [hdeg_g₂] at hmul
        exact Nat.dvd_antisymm (Dvd.intro_left g₂.separableDegree hmul) h2
      · rw [TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny]
        dsimp only [φ₂]
        have h1 : (t • (1 : TauCeti.Isogeny.Hom E_k.toAffine E_k.toAffine) - φ_k) ^ 2 -
            t • (t • 1 - φ_k) + (p : ℤ) • 1 = φ_k ^ 2 - t • φ_k + (p : ℤ) • 1 := by
          rw [sq, sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
            mul_smul_comm, one_mul, mul_one, one_mul, ← sq, smul_sub, ← mul_zsmul]
          abel
        rw [h1]; exact hquad
  -- Step 2: Factor `g = χ ∘ F_p` to prove `E_k.j ^ p = E_k.j`, hence `E_k.j ∈ ZMod p`.
  obtain ⟨χ, hχ_eq, _⟩ := TauCeti.Isogeny.existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq
    (p := p) (r := 1) (φ := g) (by rw [pow_one]; exact hg_insep)
  have hχ_deg : χ.degree = 1 := by
    have h1 := congrArg TauCeti.Isogeny.degree hχ_eq
    rw [TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_iterateRelativeFrobeniusIsogeny,
      pow_one, hg_deg] at h1
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using h1)
  obtain ⟨C_fr, hC_fr, _⟩ :=
    TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχ_deg
  have hj_frob : E_k.j ^ p = E_k.j := by
    have hC_w : C_fr • E_k.map (iterateFrobenius k p 1) = E_k :=
      WeierstrassCurve.ext (congrArg WeierstrassCurve.a₁ hC_fr)
        (congrArg WeierstrassCurve.a₂ hC_fr) (congrArg WeierstrassCurve.a₃ hC_fr)
        (congrArg WeierstrassCurve.a₄ hC_fr) (congrArg WeierstrassCurve.a₆ hC_fr)
    have _ : (E_k.map (iterateFrobenius k p 1)).IsElliptic :=
      ⟨by rw [map_Δ]; exact E_k.isUnit_Δ.map _⟩
    have hj : (C_fr • E_k.map (iterateFrobenius k p 1)).j = E_k.j := by simp only [hC_w]
    rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j, iterateFrobenius_one,
      frobenius_def] at hj
    exact hj
  let _ : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  obtain ⟨j₀, hj₀⟩ := exists_mem_zmod_of_pow_eq hj_frob
  -- Step 3: Build a short-NF elliptic curve `E₀ / ZMod p` with `E₀.j = j₀`.
  obtain ⟨E₀, hE₀_ell, hE₀_short, hE₀_j, hE₀_cases⟩ :
      ∃ (E₀ : WeierstrassCurve (ZMod p)) (_ : E₀.IsElliptic),
        E₀.IsShortNF ∧ E₀.j = j₀ ∧
        ((j₀ = 0 ∧ E₀ = shortWeierstrass 0 1) ∨
         (j₀ = 1728 ∧ E₀ = shortWeierstrass 1 0) ∨
         (j₀ ≠ 0 ∧ j₀ ≠ 1728)) := by
    by_cases h0 : j₀ = 0
    · have hΔ : (shortWeierstrass (0 : ZMod p) 1).Δ ≠ 0 := by
        rw [shortWeierstrass_Δ]; norm_num
        intro h
        exact mul_ne_zero (pow_ne_zero 4 h2p) (pow_ne_zero 3 h3p) (by linear_combination h)
      have _ : (shortWeierstrass (0 : ZMod p) 1).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
      refine ⟨shortWeierstrass 0 1, inferInstance, isShortNF_shortWeierstrass 0 1, ?_,
        Or.inl ⟨h0, rfl⟩⟩
      rw [h0, WeierstrassCurve.j, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      simp
    · by_cases h1728 : j₀ = 1728
      · have hΔ : (shortWeierstrass (1 : ZMod p) 0).Δ ≠ 0 := by
          rw [shortWeierstrass_Δ]; norm_num
          intro h; exact pow_ne_zero 6 h2p (by linear_combination h)
        have _ : (shortWeierstrass (1 : ZMod p) 0).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
        refine ⟨shortWeierstrass 1 0, inferInstance, isShortNF_shortWeierstrass 1 0, ?_,
          Or.inr (Or.inl ⟨h1728, rfl⟩)⟩
        rw [h1728, WeierstrassCurve.j_of_isShortNF]
        change (6912 * (1 : ZMod p) ^ 3) / (4 * 1 ^ 3 + 27 * 0 ^ 2) = 1728
        have h4 : (4 : ZMod p) ≠ 0 := by
          have : (4 : ZMod p) = 2 ^ 2 := by norm_num
          rw [this]; exact pow_ne_zero 2 h2p
        field_simp [h4]; ring
      · obtain ⟨hΔ, hj⟩ := isElliptic_and_j_curveOfJInvariant h2p h3p h0 h1728
        exact ⟨curveOfJInvariant j₀, hΔ, isShortNF_curveOfJInvariant j₀, hj,
          Or.inr (Or.inr ⟨h0, h1728⟩)⟩
  -- Step 4: Move to `Ω := AlgebraicClosure k`, conjugate `g` to `ψ` on `E₀⁄Ω`, and factor
  -- `ψ = variableChangeIsogeny A ∘ baseChangeFrobenius Ω E₀.toAffine`.
  let Ω := AlgebraicClosure k
  have _ : CharP Ω p := RingHom.charP_iff_charP (algebraMap k Ω) p |>.mp inferInstance
  have _ : ExpChar Ω p := ExpChar.prime hp
  have _ : (E₀⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E₀.map (algebraMap (ZMod p) Ω)).Δ; rw [map_Δ]; exact E₀.isUnit_Δ.map _⟩
  have _ : (E_k⁄Ω).IsElliptic :=
    ⟨by change IsUnit (E_k.map (algebraMap k Ω)).Δ; rw [map_Δ]; exact E_k.isUnit_Δ.map _⟩
  have hj_Ω : (E_k⁄Ω).j = (E₀⁄Ω).j := by
    change (E_k.map (algebraMap k Ω)).j = (E₀.map (algebraMap (ZMod p) Ω)).j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, hE₀_j,
      IsScalarTower.algebraMap_apply (ZMod p) k Ω, hj₀]
  obtain ⟨D, hD_w⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (E_k⁄Ω) (E₀⁄Ω) hj_Ω
  have hD : D • (E_k⁄Ω).toAffine = (E₀⁄Ω).toAffine := congrArg WeierstrassCurve.toAffine hD_w
  have hDinv : D⁻¹ • (E₀⁄Ω).toAffine = (E_k⁄Ω).toAffine := by rw [← hD, inv_smul_smul]
  let g_Ω : TauCeti.Isogeny (E_k⁄Ω).toAffine (E_k⁄Ω).toAffine := g.map (algebraMap k Ω)
  let ψ_iso : TauCeti.Isogeny (E₀⁄Ω).toAffine (E₀⁄Ω).toAffine :=
    (TauCeti.Isogeny.variableChangeIsogeny D hD).comp
      (g_Ω.comp (TauCeti.Isogeny.variableChangeIsogeny D⁻¹ hDinv))
  have hψ_deg : ψ_iso.degree = p := by
    have hcomp1 := TauCeti.Isogeny.degree_comp (TauCeti.Isogeny.variableChangeIsogeny D hD)
      (g_Ω.comp (TauCeti.Isogeny.variableChangeIsogeny D⁻¹ hDinv))
    have hcomp2 := TauCeti.Isogeny.degree_comp g_Ω
      (TauCeti.Isogeny.variableChangeIsogeny D⁻¹ hDinv)
    rw [show ψ_iso.degree = _ from hcomp1, hcomp2,
      TauCeti.Isogeny.degree_variableChangeIsogeny, TauCeti.Isogeny.degree_variableChangeIsogeny,
      one_mul, mul_one]
    have h1 := TauCeti.Isogeny.Hom.degree_map (TauCeti.Isogeny.Hom.ofIsogeny g) (algebraMap k Ω)
    rw [TauCeti.Isogeny.Hom.ofIsogeny_map, TauCeti.Isogeny.Hom.degree_ofIsogeny,
      TauCeti.Isogeny.Hom.degree_ofIsogeny] at h1
    exact h1.trans hg_deg
  have hψ_insep : p ∣ ψ_iso.inseparableDegree := by
    have hcomp1 := TauCeti.Isogeny.inseparableDegree_comp
      (TauCeti.Isogeny.variableChangeIsogeny D hD)
      (g_Ω.comp (TauCeti.Isogeny.variableChangeIsogeny D⁻¹ hDinv))
    have hcomp2 := TauCeti.Isogeny.inseparableDegree_comp g_Ω
      (TauCeti.Isogeny.variableChangeIsogeny D⁻¹ hDinv)
    rw [show ψ_iso.inseparableDegree = _ from hcomp1, hcomp2]
    apply dvd_mul_of_dvd_right; apply dvd_mul_of_dvd_left
    have hfr_insep : ((TauCeti.Isogeny.relativeFrobeniusIsogeny p E_k.toAffine).map
        (algebraMap k Ω)).inseparableDegree = p := by
      have hmul := ((TauCeti.Isogeny.relativeFrobeniusIsogeny p E_k.toAffine).map
        (algebraMap k Ω)).separableDegree_mul_inseparableDegree
      rw [TauCeti.Isogeny.separableDegree_relativeFrobeniusIsogeny_map,
        TauCeti.Isogeny.degree_relativeFrobeniusIsogeny_map, one_mul] at hmul
      exact hmul
    have hmap_comp : g.map (algebraMap k Ω) =
        (χ.map (algebraMap k Ω)).comp
          ((TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny p E_k.toAffine 1).map
            (algebraMap k Ω)) := by
      rw [← hχ_eq, TauCeti.Isogeny.comp_map]
    change p ∣ (g.map (algebraMap k Ω)).inseparableDegree
    rw [hmap_comp, TauCeti.Isogeny.inseparableDegree_comp]
    apply dvd_mul_of_dvd_right
    have heq1 : ((TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny p E_k.toAffine 1).map
        (algebraMap k Ω)).inseparableDegree =
        ((TauCeti.Isogeny.relativeFrobeniusIsogeny p E_k.toAffine).map
          (algebraMap k Ω)).inseparableDegree := by
      have hcast : ∀ {W' W'' : WeierstrassCurve.Affine k} (he : W' = W'')
          (φ : TauCeti.Isogeny E_k.toAffine W'),
          ((he ▸ φ : TauCeti.Isogeny E_k.toAffine W'').map
            (algebraMap k Ω)).inseparableDegree =
          (φ.map (algebraMap k Ω)).inseparableDegree := by
        rintro W' _ rfl φ; rfl
      rw [TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny_one (p := p) (W := E_k.toAffine)]
      exact hcast (congrArg E_k.toAffine.map (iterateFrobenius_one (R := k) p).symm)
        (TauCeti.Isogeny.relativeFrobeniusIsogeny p E_k.toAffine)
    rw [heq1, hfr_insep]
  obtain ⟨α', hα'_eq, _⟩ :=
    (TauCeti.Isogeny.existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff
      (p := p) (n := 1) (φ := ψ_iso)).mpr (by rw [pow_one]; exact hψ_insep)
  have hα'_deg : α'.degree = 1 := by
    have h1 := congrArg TauCeti.Isogeny.degree hα'_eq
    rw [TauCeti.Isogeny.degree_comp, TauCeti.Isogeny.degree_iterateRelativeFrobeniusIsogeny,
      pow_one, hψ_deg] at h1
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by simpa using h1)
  obtain ⟨A, hA', hA'_eq⟩ :=
    TauCeti.Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one α' hα'_deg
  have hE₀_frob_eq : (E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1) = (E₀⁄Ω).toAffine := by
    have hf : ∀ c : ZMod p,
        iterateFrobenius Ω p 1 (algebraMap (ZMod p) Ω c) = algebraMap (ZMod p) Ω c := by
      intro c
      rw [iterateFrobenius_one, frobenius_def, ← map_pow, ZMod.pow_card]
    change ((E₀⁄Ω).map (iterateFrobenius Ω p 1)).toAffine = (E₀⁄Ω).toAffine
    apply congrArg WeierstrassCurve.toAffine
    ext
    · exact hf E₀.a₁
    · exact hf E₀.a₂
    · exact hf E₀.a₃
    · exact hf E₀.a₄
    · exact hf E₀.a₆
  have hA : A • (E₀⁄Ω).toAffine = (E₀⁄Ω).toAffine := by rwa [hE₀_frob_eq] at hA'
  have hψ_fact : ψ_iso = (TauCeti.Isogeny.variableChangeIsogeny A hA).comp
      (TauCeti.Isogeny.baseChangeFrobenius Ω E₀.toAffine) := by
    rw [← hα'_eq, ← hA'_eq]
    have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
    refine TauCeti.Isogeny.eq_of_pullback_coords rfl _ _ ?_ ?_
    · rw [← TauCeti.Isogeny.fieldPullback_algebraMap, ← TauCeti.Isogeny.fieldPullback_algebraMap,
        ← genericX_eq_of, TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.comp_fieldPullback,
        AlgHom.comp_apply, AlgHom.comp_apply]
      have h1 : (TauCeti.Isogeny.variableChangeIsogeny A hA').fieldPullback
            (E₀⁄Ω).toAffine.genericX =
          algebraMap Ω _ (A⁻¹.u : Ω) ^ 2 * ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).genericX +
          algebraMap Ω _ A⁻¹.r := by
        rw [genericX_eq_of, TauCeti.Isogeny.fieldPullback_algebraMap,
          TauCeti.Isogeny.variableChangeIsogeny_pullback,
          TauCeti.Isogeny.variableChangePullback_apply,
          CoordinateRing.variableChangeEquiv_symm_of_X]
        simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply Ω
          ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).CoordinateRing
          ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).FunctionField, ← genericX_eq_of]
      have h2 : (TauCeti.Isogeny.variableChangeIsogeny A hA).fieldPullback
            (E₀⁄Ω).toAffine.genericX =
          algebraMap Ω _ (A⁻¹.u : Ω) ^ 2 * (E₀⁄Ω).toAffine.genericX + algebraMap Ω _ A⁻¹.r := by
        rw [genericX_eq_of, TauCeti.Isogeny.fieldPullback_algebraMap,
          TauCeti.Isogeny.variableChangeIsogeny_pullback,
          TauCeti.Isogeny.variableChangePullback_apply,
          CoordinateRing.variableChangeEquiv_symm_of_X]
        simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply Ω
          (E₀⁄Ω).toAffine.CoordinateRing (E₀⁄Ω).toAffine.FunctionField, ← genericX_eq_of]
      rw [h1, h2, map_add, map_mul, map_pow, map_add, map_mul, map_pow,
        AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
        TauCeti.Isogeny.fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, pow_one,
        TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericX, hcard]
    · rw [← TauCeti.Isogeny.fieldPullback_algebraMap, ← TauCeti.Isogeny.fieldPullback_algebraMap,
        ← genericY_eq_root, TauCeti.Isogeny.comp_fieldPullback, TauCeti.Isogeny.comp_fieldPullback,
        AlgHom.comp_apply, AlgHom.comp_apply]
      have h1 : (TauCeti.Isogeny.variableChangeIsogeny A hA').fieldPullback
            (E₀⁄Ω).toAffine.genericY =
          algebraMap Ω _ (A⁻¹.u : Ω) ^ 3 * ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).genericY +
          algebraMap Ω _ (A⁻¹.u : Ω) ^ 2 * algebraMap Ω _ A⁻¹.s *
            ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).genericX +
          algebraMap Ω _ A⁻¹.t := by
        rw [genericY_eq_root, TauCeti.Isogeny.fieldPullback_algebraMap,
          TauCeti.Isogeny.variableChangeIsogeny_pullback,
          TauCeti.Isogeny.variableChangePullback_apply,
          CoordinateRing.variableChangeEquiv_symm_root]
        simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply Ω
          ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).CoordinateRing
          ((E₀⁄Ω).toAffine.map (iterateFrobenius Ω p 1)).FunctionField, ← genericX_eq_of,
          ← genericY_eq_root]
      have h2 : (TauCeti.Isogeny.variableChangeIsogeny A hA).fieldPullback
            (E₀⁄Ω).toAffine.genericY =
          algebraMap Ω _ (A⁻¹.u : Ω) ^ 3 * (E₀⁄Ω).toAffine.genericY +
          algebraMap Ω _ (A⁻¹.u : Ω) ^ 2 * algebraMap Ω _ A⁻¹.s * (E₀⁄Ω).toAffine.genericX +
          algebraMap Ω _ A⁻¹.t := by
        rw [genericY_eq_root, TauCeti.Isogeny.fieldPullback_algebraMap,
          TauCeti.Isogeny.variableChangeIsogeny_pullback,
          TauCeti.Isogeny.variableChangePullback_apply,
          CoordinateRing.variableChangeEquiv_symm_root]
        simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply Ω
          (E₀⁄Ω).toAffine.CoordinateRing (E₀⁄Ω).toAffine.FunctionField, ← genericX_eq_of,
          ← genericY_eq_root]
      simp only [h1, h2, map_add, map_mul, map_pow, AlgHom.commutes,
        TauCeti.Isogeny.fieldPullback_iterateRelativeFrobeniusIsogeny_genericX,
        TauCeti.Isogeny.fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, pow_one,
        TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericX,
        TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericY, hcard]
  -- Transfer `g`'s quadratic equation to `ψ = ofIsogeny ψ_iso`.
  have hψ_quad :
      (TauCeti.Isogeny.Hom.ofIsogeny ψ_iso) ^ 2 - t • TauCeti.Isogeny.Hom.ofIsogeny ψ_iso +
        (p : ℤ) • 1 = 0 := by
    have hg_Ω_quad : (TauCeti.Isogeny.Hom.ofIsogeny g_Ω) ^ 2 -
        t • TauCeti.Isogeny.Hom.ofIsogeny g_Ω + (p : ℤ) • 1 = 0 := by
      have hm := congrArg
        (TauCeti.Isogeny.Hom.mapRingHom (W₁ := E_k.toAffine) (algebraMap k Ω)) hg_quad
      simp only [map_add, map_sub, map_pow, map_zsmul, map_one, map_zero,
        TauCeti.Isogeny.Hom.mapRingHom_apply, TauCeti.Isogeny.Hom.ofIsogeny_map] at hm
      exact hm
    let δ₁ := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny D hD)
    let δ₂ := TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny D⁻¹ hDinv)
    have hδ₂₁ : δ₂.comp δ₁ = 1 := by
      dsimp only [δ₁, δ₂]
      rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        TauCeti.Isogeny.variableChangeIsogeny_inv_comp, ← TauCeti.Isogeny.Hom.id_def,
        ← TauCeti.Isogeny.Hom.one_def]
    have hδ₁₂ : δ₁.comp δ₂ = 1 := by
      dsimp only [δ₁, δ₂]
      rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.variableChangeIsogeny_comp,
        show TauCeti.Isogeny.variableChangeIsogeny (D * D⁻¹) (by rw [mul_smul, hDinv, hD]) =
          TauCeti.Isogeny.id (E₀⁄Ω).toAffine by
          rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ _)]
          exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr (mul_inv_cancel D),
        ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
    let φ_g := TauCeti.Isogeny.Hom.ofIsogeny g_Ω
    let ψ_h := TauCeti.Isogeny.Hom.ofIsogeny ψ_iso
    have hψ_h : ψ_h = (δ₁.comp φ_g).comp δ₂ := by
      dsimp only [ψ_h, ψ_iso, δ₁, δ₂, φ_g]
      rw [← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny, TauCeti.Isogeny.Hom.comp_assoc]
    have hsq : ψ_h ^ 2 = (δ₁.comp (φ_g ^ 2)).comp δ₂ := by
      rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def, hψ_h]
      simp only [TauCeti.Isogeny.Hom.comp_assoc]
      rw [← TauCeti.Isogeny.Hom.comp_assoc δ₂ δ₁, hδ₂₁, TauCeti.Isogeny.Hom.one_def,
        TauCeti.Isogeny.Hom.id_comp]
    have hconj : (δ₁.comp (φ_g ^ 2 - t • φ_g + (p : ℤ) • 1)).comp δ₂ =
        ψ_h ^ 2 - t • ψ_h + (p : ℤ) • 1 := by
      simp only [TauCeti.Isogeny.Hom.comp_add, TauCeti.Isogeny.Hom.comp_sub,
        TauCeti.Isogeny.Hom.add_comp, TauCeti.Isogeny.Hom.sub_comp,
        TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.zsmul_comp,
        ← hsq, ← hψ_h, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id, hδ₁₂]
    rw [← hconj, hg_Ω_quad, TauCeti.Isogeny.Hom.comp_zero, TauCeti.Isogeny.Hom.zero_comp]
  exact exists_twist_frobeniusTrace_eq hp5 E₀ hE₀_short hE₀_j hE₀_cases A hA
    (by simpa only [← hψ_fact] using hψ_quad)

end Papers.arxiv_2208_01634
