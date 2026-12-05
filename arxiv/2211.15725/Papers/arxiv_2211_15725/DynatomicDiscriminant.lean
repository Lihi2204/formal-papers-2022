module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Buff, Sarah Koch, "Totally real
   points in the Mandelbrot Set", arXiv:2211.15725, https://arxiv.org/abs/2211.15725v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.QuadraticArithmetic
public import Papers.arxiv_2211_15725.Defs

import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Dynatomic Discriminants and Valentin Huguin's Remark

This module formalizes Valentin Huguin's Remark (`totallyreal.tex:269-280`) from Xavier Buff and
Sarah Koch, *"Totally real points in the Mandelbrot set"* (`arXiv:2211.15725v1`), strictly inside
`namespace Papers.arxiv_2211_15725` under standard Lean axioms.

Specifically, we establish:

1. **Bousch's dynatomic discriminant polynomial $P_n \in \mathbb{Z}[b]$**: recall of the identity
   $\mathrm{discriminant}(f_c^{\circ n}(z) - z, z) = P_n(4 c)$, monicity of $\pm P_n$, the
   closed forms $P_1(b) = -b + 1$ and $P_2(b) = (b - 1)(b + 3)^3$, and the evaluation
   $P_n(0) = \mathrm{discriminant}(z^{2^n} - z, z) \equiv 1 \pmod{2}$.
2. **Closed-form period-$3$ and period-$4$ discriminants**: exact integer polynomial factorizations
   $P_3(b) = (b - 1)(b + 7)^3(b^2 + b + 7)^4$ and
   $P_4(b) = (b - 1)(b + 3)^3(b + 5)^6(b^3 + 9 b^2 + 27 b + 135)^4(b^2 - 2 b + 5)^5$.
3. **Alternate witness of totally real parabolic parameters**: vanishing of $P_n(4 c)$ for
   $(n, c) \in \{(1, 1/4), (2, -3/4), (4, -5/4), (3, -7/4)\}$ yields an alternate proof that
   these four parameters are parabolic.
4. **Huguin's mod-$2$ non-parabolicity proof at $c = -3 / 2$**: $P_n(-6) \equiv 1 \pmod{2}$ implies
   $P_n(-6) \ne 0$, hence $f_{-3/2}^{\circ n}(z) - z$ is separable for every $n \ge 1$, so
   $c = -3 / 2$ is not a parabolic parameter.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_15725

open Polynomial

/-! ### 1. Bousch's Dynatomic Discriminant Polynomial $P_n$ -/

/-- For every $n \ge 1$ and $c \in \mathbb{C}$, the discriminant of
$f_c^{\circ n}(z) - z$ equals $P_n(4 c)$, where $P_n = \mathrm{quadraticDynatomicDiscr}\ n$ has
integer coefficients. -/
theorem discr_polyIterate_quadraticPoly_sub_X {n : ℕ} (hn : 1 ≤ n) (c : ℂ) :
    ((Complex.quadraticPoly c).polyIterate n - X).discr =
      Polynomial.aeval (4 * c) (quadraticDynatomicDiscr n) :=
  Polynomial.discr_polyIterate_quadraticPoly_sub_X hn c

/-- For every $n \ge 1$, either $P_n$ or $-P_n$ is monic in $\mathbb{Z}[X]$. -/
theorem monic_or_neg_monic_quadraticDynatomicDiscr {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).Monic ∨ (-quadraticDynatomicDiscr n).Monic :=
  Polynomial.monic_or_neg_monic_quadraticDynatomicDiscr hn

/-- Closed-form period-$1$ dynatomic discriminant polynomial: $P_1(X) = -X + 1$. -/
theorem quadraticDynatomicDiscr_one :
    quadraticDynatomicDiscr 1 = -X + 1 :=
  Polynomial.quadraticDynatomicDiscr_one

/-- Closed-form period-$2$ dynatomic discriminant polynomial: $P_2(X) = (X - 1)(X + 3)^3$. -/
theorem quadraticDynatomicDiscr_two :
    quadraticDynatomicDiscr 2 = (X - 1) * (X + 3) ^ 3 :=
  Polynomial.quadraticDynatomicDiscr_two

/-- Evaluation of $P_n$ at $0$: $P_n(0) = \mathrm{discriminant}(X^{2^n} - X)$ for every
$n \ge 1$. -/
theorem eval_zero_quadraticDynatomicDiscr_eq_discr {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).eval 0 = (X ^ (2 ^ n) - X : ℤ[X]).discr :=
  Polynomial.eval_zero_quadraticDynatomicDiscr_eq_discr hn

/-- Mod-$2$ congruence at $0$: $P_n(0) \equiv 1 \pmod{2}$ for every $n \ge 1$. -/
theorem eval_zero_quadraticDynatomicDiscr_modEq_two {n : ℕ} (hn : 1 ≤ n) :
    Int.ModEq 2 ((quadraticDynatomicDiscr n).eval 0) 1 :=
  Polynomial.eval_zero_quadraticDynatomicDiscr_modEq_two hn

/-! ### 2. Huguin's Mod-$2$ Congruence at $-6$ -/

/-- **Huguin's mod-$2$ congruence**: for every $n \ge 1$, `Polynomial.quadraticDynatomicDiscr n`
evaluated at $-6$ satisfies `(quadraticDynatomicDiscr n).eval (-6) ≡ 1 [ZMOD 2]`. -/
theorem eval_neg_six_quadraticDynatomicDiscr_modEq_two {n : ℕ} (hn : 1 ≤ n) :
    Int.ModEq 2 ((quadraticDynatomicDiscr n).eval (-6)) 1 := by
  have hdvd : (-6 - 0 : ℤ) ∣ (quadraticDynatomicDiscr n).eval (-6) -
      (quadraticDynatomicDiscr n).eval 0 :=
    sub_dvd_eval_sub (-6) 0 (quadraticDynatomicDiscr n)
  obtain ⟨k, hk⟩ := hdvd
  have hmod0 : (quadraticDynatomicDiscr n).eval 0 % 2 = 1 % 2 :=
    Polynomial.eval_zero_quadraticDynatomicDiscr_modEq_two hn
  change (quadraticDynatomicDiscr n).eval (-6) % 2 = 1 % 2
  omega

/-- For every $n \ge 1$, `Polynomial.quadraticDynatomicDiscr n` does not vanish at $-6$. -/
theorem eval_neg_six_quadraticDynatomicDiscr_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (quadraticDynatomicDiscr n).eval (-6) ≠ 0 := fun h0 ↦ by
  have hmod : (quadraticDynatomicDiscr n).eval (-6) % 2 = 1 % 2 :=
    eval_neg_six_quadraticDynatomicDiscr_modEq_two hn
  rw [h0] at hmod; omega

/-! ### 3. Closed-Form Discriminants $P_3$ and $P_4$ -/

private lemma discr_two_pow_mul_comp_half {N : ℕ} {F : ℂ[X]} (hF_mon : F.Monic)
    (hF_deg : F.natDegree = N) :
    (C ((2 : ℂ) ^ N) * F.comp (C (1 / 2 : ℂ) * X)).discr =
      (2 : ℂ) ^ (N * (N - 1)) * F.discr := by
  have hF_map_deg : (F.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin N) := by
    simp [hF_deg]
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hF_map_deg).mpr
    (by simpa using IsAlgClosed.splits F)
  have hF_fac : F = ∏ i : Fin N, (X - C (r i)) := by
    have h := hr.eq_C_mul_prod_X_sub_C hF_map_deg.le
    simpa [hF_mon.leadingCoeff] using h
  have hG_fac : C ((2 : ℂ) ^ N) * F.comp (C (1 / 2 : ℂ) * X) =
      ∏ i : Fin N, (X - C (2 * r i)) := by
    apply Polynomial.funext; intro u
    rw [eval_mul, eval_C, eval_comp, hF_fac, eval_prod, eval_prod,
      show (2 : ℂ) ^ N = ∏ _i : Fin N, (2 : ℂ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [eval_sub, eval_X, eval_mul, eval_C]; ring
  rw [hG_fac, hF_fac, discr_prod_X_sub_C, discr_prod_X_sub_C]
  have hterm : ∀ i : Fin N, ∏ j ∈ Finset.Ioi i, (2 * r i - 2 * r j) ^ 2 =
      (4 : ℂ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := fun i ↦ by
    have h4 : ∀ j ∈ Finset.Ioi i, (2 * r i - 2 * r j) ^ 2 = (4 : ℂ) * (r i - r j) ^ 2 :=
      fun _ _ ↦ by ring
    rw [Finset.prod_congr rfl h4, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hcard : ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) / 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ N - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) N, Finset.sum_range_id]
  have hexp : 2 * (N * (N - 1) / 2) = N * (N - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
  rw [hcard, show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul, hexp]

private lemma monic_deg_two_complex (p q : ℂ) :
    (X ^ 2 + C p * X + C q : ℂ[X]).Monic ∧ (X ^ 2 + C p * X + C q : ℂ[X]).natDegree = 2 := by
  refine ⟨?_, by compute_degree!⟩
  rw [add_assoc]; refine monic_X_pow_add ?_; compute_degree!

private lemma monic_deg_three_complex (a₂ a₁ a₀ : ℂ) :
    (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℂ[X]).Monic ∧
      (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℂ[X]).natDegree = 3 := by
  refine ⟨?_, by compute_degree!⟩
  rw [add_assoc, add_assoc]; refine monic_X_pow_add ?_; compute_degree!

private lemma monic_deg_four_complex (a₃ a₂ a₁ a₀ : ℂ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℂ[X]).Monic ∧
      (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ : ℂ[X]).natDegree = 4 := by
  refine ⟨?_, by compute_degree!⟩
  rw [add_assoc, add_assoc, add_assoc]; refine monic_X_pow_add ?_; compute_degree!

private lemma monic_resultant_mul_right {R : Type*} [CommRing R]
    {f g₁ g₂ : R[X]} (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) :
    f.resultant (g₁ * g₂) = f.resultant g₁ * f.resultant g₂ := by
  rw [hg₁.natDegree_mul hg₂, Polynomial.resultant_mul_right _ _ _ _ le_rfl]

private lemma monic_resultant_mul_left {R : Type*} [CommRing R]
    {f₁ f₂ g : R[X]} (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) :
    (f₁ * f₂).resultant g = f₁.resultant g * f₂.resultant g := by
  rw [hf₁.natDegree_mul hf₂, Polynomial.resultant_mul_left_of_natDegree_le le_rfl le_rfl le_rfl]

private lemma discr_X_sq_add_C_mul_X_add_C (p q : ℂ) :
    (X ^ 2 + C p * X + C q : ℂ[X]).discr = p ^ 2 - 4 * q := by
  obtain ⟨hmon, hdeg⟩ := monic_deg_two_complex p q
  have hdeg2 : (X ^ 2 + C p * X + C q : ℂ[X]).degree = 2 := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]; rfl
  rw [discr_eq_discrim_of_degree_eq_two hdeg2]
  have hc2 : (X ^ 2 + C p * X + C q : ℂ[X]).coeff 2 = 1 := by simp
  have hc1 : (X ^ 2 + C p * X + C q : ℂ[X]).coeff 1 = p := by simp
  have hc0 : (X ^ 2 + C p * X + C q : ℂ[X]).coeff 0 = q := by simp
  rw [hc2, hc1, hc0, discrim]; ring

private lemma resultant_X_sq_add_of_eval_eq (p q α β : ℂ) {g : ℂ[X]}
    (heval : ∀ x : ℂ, x ^ 2 + p * x + q = 0 → g.eval x = α * x + β) :
    (X ^ 2 + C p * X + C q).resultant g = q * α ^ 2 - p * α * β + β ^ 2 := by
  set f : ℂ[X] := X ^ 2 + C p * X + C q
  obtain ⟨hf_mon, hf_deg⟩ := monic_deg_two_complex p q
  have hf_map_deg : (f.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin 2) := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, Fintype.card_fin]; exact hf_deg
  obtain ⟨r, hr⟩ := (exists_isRootEnumeration_iff_splits hf_map_deg).mpr
    (by simpa using IsAlgClosed.splits f)
  have hf_fac : f = (X - C (r 0)) * (X - C (r 1)) := by
    have h := hr.eq_C_mul_prod_X_sub_C hf_map_deg.le
    rw [Algebra.algebraMap_self, Polynomial.map_id,
      show f.leadingCoeff = 1 from hf_mon.leadingCoeff, C_1, one_mul, Fin.prod_univ_two] at h
    exact h
  have hev0 := congrArg (eval 0) hf_fac
  have hev1 := congrArg (eval 1) hf_fac
  simp only [f, eval_add, eval_pow, eval_mul, eval_sub, eval_X, eval_C] at hev0 hev1
  have hprod : r 0 * r 1 = q := by linear_combination -hev0
  have hsum : r 0 + r 1 = -p := by linear_combination -(hev0 - hev1)
  have hr0 : r 0 ^ 2 + p * r 0 + q = 0 := by
    have h := congrArg (eval (r 0)) hf_fac; simpa [f] using h
  have hr1 : r 1 ^ 2 + p * r 1 + q = 0 := by
    have h := congrArg (eval (r 1)) hf_fac; simpa [f] using h
  rw [hf_fac, monic_resultant_mul_left (monic_X_sub_C (r 0)) (monic_X_sub_C (r 1))]
  have hl0 : (X - C (r 0)).resultant g = g.eval (r 0) := by
    rw [natDegree_X_sub_C, resultant_X_sub_C_left g g.natDegree (r 0) le_rfl]
  have hl1 : (X - C (r 1)).resultant g = g.eval (r 1) := by
    rw [natDegree_X_sub_C, resultant_X_sub_C_left g g.natDegree (r 1) le_rfl]
  rw [hl0, hl1, heval (r 0) hr0, heval (r 1) hr1]
  linear_combination (α ^ 2) * hprod + (α * β) * hsum

private lemma monic_and_natDegree_polyIterate_quadraticPoly_sub_X (b : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ((Complex.quadraticPoly (b / 4)).polyIterate n - X).Monic ∧
      ((Complex.quadraticPoly (b / 4)).polyIterate n - X).natDegree = 2 ^ n := by
  have hiter : ((Complex.quadraticPoly (b / 4)).polyIterate n).Monic :=
    (Complex.monic_quadraticPoly (b / 4)).polyIterate (by simp) n
  have hlt : (X : ℂ[X]).natDegree < ((Complex.quadraticPoly (b / 4)).polyIterate n).natDegree := by
    rw [natDegree_polyIterate, Complex.natDegree_quadraticPoly, natDegree_X]
    exact lt_of_lt_of_le one_lt_two (Nat.pow_le_pow_right two_pos hn)
  refine ⟨hiter.sub_of_left (degree_lt_degree hlt), ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_polyIterate,
    Complex.natDegree_quadraticPoly]

/-- **Closed-form period-$3$ dynatomic discriminant polynomial**:
`Polynomial.quadraticDynatomicDiscr 3` equals $(X - 1)(X + 7)^3 (X^2 + X + 7)^4$. -/
theorem quadraticDynatomicDiscr_three :
    quadraticDynatomicDiscr 3 = (X - 1) * (X + 7) ^ 3 * (X ^ 2 + X + 7) ^ 4 := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.funext; intro b
  have haeval_lhs : ((quadraticDynatomicDiscr 3).map (Int.castRingHom ℂ)).eval b =
      ((Complex.quadraticPoly (b / 4)).polyIterate 3 - X).discr := by
    have h := Polynomial.discr_polyIterate_quadraticPoly_sub_X (by decide : 1 ≤ 3) (b / 4)
    rw [show 4 * (b / 4) = b by ring] at h
    rw [h, show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, eval_map_algebraMap]
  have haeval_rhs : (((X - 1) * (X + 7) ^ 3 * (X ^ 2 + X + 7) ^ 4 : ℤ[X]).map
      (Int.castRingHom ℂ)).eval b = (b - 1) * (b + 7) ^ 3 * (b ^ 2 + b + 7) ^ 4 := by simp
  rw [haeval_lhs, haeval_rhs]
  set F : ℂ[X] := (Complex.quadraticPoly (b / 4)).polyIterate 3 - X
  obtain ⟨hF_mon, hF_deg⟩ :=
    monic_and_natDegree_polyIterate_quadraticPoly_sub_X b (by decide : 1 ≤ 3)
  have hF_deg8 : F.natDegree = 8 := by simpa using hF_deg
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(b + 7)) (by decide : 0 < 2)
  let G₁ : ℂ[X] := X ^ 2 + C (-2) * X + C b
  let P₁ : ℂ[X] := X ^ 2 + C 2 * X + C b
  let Cpos : ℂ[X] := X ^ 3 + C (1 + t) * X ^ 2 + C (b - 2 + 2 * t) * X + C (-b - 8 + b * t)
  let Cneg : ℂ[X] := X ^ 3 + C (1 - t) * X ^ 2 + C (b - 2 - 2 * t) * X + C (-b - 8 - b * t)
  obtain ⟨hG₁_mon, _⟩ := monic_deg_two_complex (-2) b
  obtain ⟨_, hP₁_deg⟩ := monic_deg_two_complex 2 b
  obtain ⟨hCp_mon, hCp_deg⟩ :=
    monic_deg_three_complex (1 + t) (b - 2 + 2 * t) (-b - 8 + b * t)
  obtain ⟨hCn_mon, hCn_deg⟩ :=
    monic_deg_three_complex (1 - t) (b - 2 - 2 * t) (-b - 8 - b * t)
  have hG₃_eq : C ((2 : ℂ) ^ 8) * F.comp (C (1 / 2 : ℂ) * X) = G₁ * (Cpos * Cneg) := by
    apply Polynomial.funext; intro u
    simp only [F, G₁, Cpos, Cneg, eval_mul, eval_add, eval_sub, eval_pow, eval_comp, eval_C, eval_X,
      eval_polyIterate, Complex.eval_quadraticPoly, Function.iterate_succ_apply',
      Function.iterate_zero_apply, Complex.quadraticMap_def]
    linear_combination (u ^ 2 - 2 * u + b) * (u ^ 2 + 2 * u + b) ^ 2 * ht
  have hd_G₁ : G₁.discr = 4 * (1 - b) := by
    dsimp [G₁]; rw [discr_X_sq_add_C_mul_X_add_C]; ring
  have hd_cubic : ∀ s : ℂ, s ^ 2 = -(b + 7) →
      (X ^ 3 + C (1 + s) * X ^ 2 + C (b - 2 + 2 * s) * X + C (-b - 8 + b * s) : ℂ[X]).discr =
        64 * ((b ^ 2 - b - 7) + 2 * b * s) := fun s hs ↦ by
    let cb : Cubic ℂ := ⟨1, 1 + s, b - 2 + 2 * s, -b - 8 + b * s⟩
    have hto : cb.toPoly =
        X ^ 3 + C (1 + s) * X ^ 2 + C (b - 2 + 2 * s) * X + C (-b - 8 + b * s) := by
      simp only [Cubic.toPoly, cb, C_1, one_mul]
    rw [← hto, Cubic.toPoly_discr (by simp [cb])]
    simp only [Cubic.discr, cb]
    linear_combination
      ((-4 * b ^ 2 - 56 * b - 132) + 32 * b * s + (4 - 4 * b) * s ^ 2) * hs
  have hd_Cp : Cpos.discr = 64 * ((b ^ 2 - b - 7) + 2 * b * t) := hd_cubic t ht
  have hd_Cn : Cneg.discr = 64 * ((b ^ 2 - b - 7) + 2 * b * (-t)) := by
    simpa [Cneg, sub_eq_add_neg, neg_mul, mul_neg] using hd_cubic (-t) (by rw [neg_sq, ht])
  have hres_P₁_Cp : P₁.resultant Cpos = 64 := by
    refine (resultant_X_sq_add_of_eval_eq 2 b 0 (-8) fun x hx ↦ ?_).trans (by ring)
    simp only [Cpos, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (x + t - 1) * hx
  have hres_Cp_Cn : Cpos.resultant Cneg = -512 * t ^ 3 := by
    have hCn_eq : Cneg = C (-2 * t) * P₁ + Cpos * 1 := by
      dsimp [Cpos, Cneg, P₁]; simp only [C_add, C_sub, C_mul, C_neg, C_ofNat]; ring
    have hCp_d : Cpos.natDegree = 3 := hCp_deg
    have hCn_d : Cneg.natDegree = 3 := hCn_deg
    have hP₁_d : P₁.natDegree = 2 := hP₁_deg
    rw [hCp_d, hCn_d, hCn_eq,
      resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_one, zero_add]) hCp_d.le,
      resultant_C_mul_right, show (3 : ℕ) = P₁.natDegree + 1 by rw [hP₁_d],
      resultant_add_right_deg _ _ _ _ 1 le_rfl, hP₁_d, show Cpos.coeff (2 + 1) = 1 by
        rw [show 2 + 1 = 3 from rfl, ← hCp_d, hCp_mon.coeff_natDegree], one_pow, one_mul,
      resultant_comm,
      show P₁.resultant Cpos 2 (2 + 1) = P₁.resultant Cpos by rw [hP₁_d, hCp_d], hres_P₁_Cp]
    ring
  have hres_G₁_H₃ : G₁.resultant (Cpos * Cneg) = 4096 * (b ^ 2 + b + 7) := by
    refine (resultant_X_sq_add_of_eval_eq (-2) b 192 (64 * (1 - b)) fun x hx ↦ ?_).trans (by ring)
    simp only [Cpos, Cneg, eval_mul, eval_add, eval_pow, eval_C, eval_X]
    linear_combination
      (x ^ 4 + 4 * x ^ 3 + (2 * b + 12) * x ^ 2 + (4 * b + 32) * x + (b ^ 2 + 8 * b + 80)) * hx -
        (x ^ 2 + 2 * x + b) ^ 2 * ht
  have hdiscr_G₃ : (G₁ * (Cpos * Cneg)).discr =
      (2 : ℂ) ^ 56 * ((b - 1) * (b + 7) ^ 3 * (b ^ 2 + b + 7) ^ 4) := by
    rw [hG₁_mon.discr_mul (hCp_mon.mul hCn_mon), hCp_mon.discr_mul hCn_mon,
      hd_G₁, hd_Cp, hd_Cn, hres_Cp_Cn, hres_G₁_H₃]
    have ht6 : t ^ 6 = -(b + 7) ^ 3 := by
      calc t ^ 6 = (t ^ 2) ^ 3 := by ring
        _ = -(b + 7) ^ 3 := by rw [ht]; ring
    have hprod_d : ((b ^ 2 - b - 7) + 2 * b * t) * ((b ^ 2 - b - 7) + 2 * b * (-t)) =
        (b ^ 2 + b + 7) ^ 2 := by linear_combination -4 * b ^ 2 * ht
    calc 4 * (1 - b) * (64 * (b ^ 2 - b - 7 + 2 * b * t) *
            (64 * (b ^ 2 - b - 7 + 2 * b * -t)) * (-512 * t ^ 3) ^ 2) *
          (4096 * (b ^ 2 + b + 7)) ^ 2
        = -((2 : ℂ) ^ 56) * (b - 1) *
            (((b ^ 2 - b - 7) + 2 * b * t) * ((b ^ 2 - b - 7) + 2 * b * (-t))) *
            t ^ 6 * (b ^ 2 + b + 7) ^ 2 := by ring
      _ = (2 : ℂ) ^ 56 * ((b - 1) * (b + 7) ^ 3 * (b ^ 2 + b + 7) ^ 4) := by
          rw [hprod_d, ht6]; ring
  have hscale := discr_two_pow_mul_comp_half hF_mon hF_deg8
  rw [show 8 * (8 - 1) = 56 from rfl, hG₃_eq, hdiscr_G₃] at hscale
  exact mul_left_cancel₀ (pow_ne_zero 56 two_ne_zero) hscale.symm

private lemma prod_quadratic_of_sum_eq_zero {R : Type*} [CommRing R]
    {t₁ t₂ t₃ e₂ e₃ : R} (h₁ : t₁ + t₂ + t₃ = 0)
    (h₂ : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ = e₂) (h₃ : t₁ * t₂ * t₃ = e₃) (c₀ c₁ c₂ : R) :
    (c₀ + c₁ * t₁ + c₂ * t₁ ^ 2) * (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) *
        (c₀ + c₁ * t₃ + c₂ * t₃ ^ 2) =
      c₀ ^ 3 - 2 * e₂ * c₀ ^ 2 * c₂ + e₂ * c₀ * c₁ ^ 2 - 3 * e₃ * c₀ * c₁ * c₂ +
        e₂ ^ 2 * c₀ * c₂ ^ 2 + e₃ * c₁ ^ 3 + e₂ * e₃ * c₁ * c₂ ^ 2 + e₃ ^ 2 * c₂ ^ 3 := by
  subst h₂ h₃
  have ht₃ : t₃ = -(t₁ + t₂) := by linear_combination h₁
  subst ht₃; ring

private noncomputable def bouschQuarticFactor (b t : ℂ) : ℂ[X] :=
  X ^ 4 + C (-2 * t) * X ^ 3 + C (2 * t ^ 2 - 2 * t + 2 * b) * X ^ 2 +
    C (4 * t ^ 2 + (4 - 2 * b) * t + 8) * X + C (2 * b * t ^ 2 + 2 * b * t + b ^ 2 + 4 * b + 16)

private lemma monic_and_natDegree_bouschQuarticFactor (b t : ℂ) :
    (bouschQuarticFactor b t).Monic ∧ (bouschQuarticFactor b t).natDegree = 4 :=
  monic_deg_four_complex (-2 * t) (2 * t ^ 2 - 2 * t + 2 * b) (4 * t ^ 2 + (4 - 2 * b) * t + 8)
    (2 * b * t ^ 2 + 2 * b * t + b ^ 2 + 4 * b + 16)

private lemma discr_bouschQuarticFactor {b t : ℂ} (ht : t ^ 3 + (b + 3) * t + 4 = 0) :
    (bouschQuarticFactor b t).discr =
      4096 * ((b ^ 4 + 8 * b ^ 3 + 34 * b ^ 2 + 80 * b + 85) +
        (-4 * b ^ 2 - 12 * b - 20) * t + (b ^ 3 + 5 * b ^ 2 + 18 * b + 20) * t ^ 2) := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_bouschQuarticFactor b t
  have hc0 : (bouschQuarticFactor b t).coeff 0 =
      2 * b * t ^ 2 + 2 * b * t + b ^ 2 + 4 * b + 16 := by
    simp only [bouschQuarticFactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc1 : (bouschQuarticFactor b t).coeff 1 = 4 * t ^ 2 + (4 - 2 * b) * t + 8 := by
    simp only [bouschQuarticFactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc2 : (bouschQuarticFactor b t).coeff 2 = 2 * t ^ 2 - 2 * t + 2 * b := by
    simp only [bouschQuarticFactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc3 : (bouschQuarticFactor b t).coeff 3 = -2 * t := by
    simp only [bouschQuarticFactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hmon.discr_of_natDegree_eq_four hdeg, hc0, hc1, hc2, hc3]
  linear_combination 256 * (576 - 88 * t - 124 * t ^ 2 - 57 * t ^ 3 - 60 * t ^ 4 - 30 * t ^ 5 -
    8 * t ^ 6 - t ^ 7 + 736 * b + 664 * b * t + 400 * b * t ^ 2 + 187 * b * t ^ 3 +
    92 * b * t ^ 4 + 36 * b * t ^ 5 + 8 * b * t ^ 6 + b * t ^ 7 + 192 * b ^ 2 +
    184 * b ^ 2 * t + 132 * b ^ 2 * t ^ 2 + 61 * b ^ 2 * t ^ 3 + 16 * b ^ 2 * t ^ 4 +
    2 * b ^ 2 * t ^ 5 + 32 * b ^ 3 + 24 * b ^ 3 * t + 8 * b ^ 3 * t ^ 2 + b ^ 3 * t ^ 3) * ht

private lemma resultant_bouschQuarticFactor_pair (b t₁ t₂ t₃ : ℂ)
    (h₁ : t₁ + t₂ + t₃ = 0) (h₂ : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ = b + 3)
    (h₃ : t₁ * t₂ * t₃ = -4) :
    (bouschQuarticFactor b t₁).resultant (bouschQuarticFactor b t₂) =
      -4096 * (t₁ - t₂) ^ 4 * t₁ ^ 2 * t₂ ^ 2 := by
  let P₁ : ℂ[X] := X ^ 2 + C 2 * X + C b
  obtain ⟨hP₁_mon, hP₁_deg⟩ := monic_deg_two_complex 2 b
  obtain ⟨hQ₁_mon, hQ₁_deg⟩ := monic_and_natDegree_bouschQuarticFactor b t₁
  obtain ⟨_, hQ₂_deg⟩ := monic_and_natDegree_bouschQuarticFactor b t₂
  have hres_P₁ : P₁.resultant (bouschQuarticFactor b t₁) = 256 := by
    refine (resultant_X_sq_add_of_eval_eq 2 b 0 16 fun x hx ↦ ?_).trans (by ring)
    simp only [bouschQuarticFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (x ^ 2 - (2 * t₁ + 2) * x + (2 * t₁ ^ 2 + 2 * t₁ + b + 4)) * hx
  have heval_lin : (bouschQuarticFactor b t₁).eval (1 - t₃) = -t₁ ^ 2 * t₂ ^ 2 := by
    simp only [bouschQuarticFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have ht₃ : t₃ = -(t₁ + t₂) := by linear_combination h₁
    have hb : b = t₁ * t₂ + t₂ * t₃ + t₃ * t₁ - 3 := by linear_combination -h₂
    have h₃' : t₁ * t₂ * -(t₁ + t₂) = -4 := ht₃ ▸ h₃
    rw [hb, ht₃]
    linear_combination 4 * h₃'
  let C_aux : ℂ[X] := (X - C (1 - t₃)) * P₁
  have hC_deg : C_aux.natDegree = 3 := by
    dsimp [C_aux]; rw [(monic_X_sub_C _).natDegree_mul hP₁_mon, natDegree_X_sub_C, hP₁_deg]
  have hQ₂_eq : bouschQuarticFactor b t₂ =
      C (-2 * (t₂ - t₁)) * C_aux + bouschQuarticFactor b t₁ * 1 := by
    apply Polynomial.funext; intro u
    simp only [bouschQuarticFactor, C_aux, P₁, eval_add, eval_sub, eval_mul, eval_pow, eval_C,
      eval_X, eval_one]
    linear_combination 2 * (t₂ - t₁) * (u ^ 2 + 2 * u + b) * h₁
  have hres_C : C_aux.resultant (bouschQuarticFactor b t₁) = -256 * t₁ ^ 2 * t₂ ^ 2 := by
    have hl : (X - C (1 - t₃)).resultant (bouschQuarticFactor b t₁) = -t₁ ^ 2 * t₂ ^ 2 := by
      rw [natDegree_X_sub_C,
        resultant_X_sub_C_left (bouschQuarticFactor b t₁) (bouschQuarticFactor b t₁).natDegree
          (1 - t₃) le_rfl,
        heval_lin]
    dsimp [C_aux]
    rw [monic_resultant_mul_left (monic_X_sub_C _) hP₁_mon, hl, hres_P₁]; ring
  rw [hQ₁_deg, hQ₂_deg, hQ₂_eq,
    resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_one, zero_add]) hQ₁_deg.le,
    resultant_C_mul_right, show (4 : ℕ) = C_aux.natDegree + 1 by rw [hC_deg],
    resultant_add_right_deg _ _ _ _ 1 le_rfl, hC_deg,
    show (bouschQuarticFactor b t₁).coeff (3 + 1) = 1 by
      rw [show 3 + 1 = 4 from rfl, ← hQ₁_deg, hQ₁_mon.coeff_natDegree],
    one_pow, one_mul, resultant_comm,
    show C_aux.resultant (bouschQuarticFactor b t₁) 3 (3 + 1) =
      C_aux.resultant (bouschQuarticFactor b t₁) by rw [hC_deg, hQ₁_deg],
    hres_C]
  ring

private lemma bouschIterFour_eq_prod (b t₁ t₂ t₃ : ℂ)
    (h₁ : t₁ + t₂ + t₃ = 0) (h₂ : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ = b + 3)
    (h₃ : t₁ * t₂ * t₃ = -4) :
    C ((2 : ℂ) ^ 16) *
        ((Complex.quadraticPoly (b / 4)).polyIterate 4 - X).comp (C (1 / 2 : ℂ) * X) =
      ((X ^ 2 + C (-2) * X + C b) * (X ^ 2 + C 2 * X + C (b + 4))) *
        (bouschQuarticFactor b t₁ * (bouschQuarticFactor b t₂ * bouschQuarticFactor b t₃)) := by
  apply Polynomial.funext; intro u
  simp only [bouschQuarticFactor, eval_mul, eval_add, eval_sub, eval_pow, eval_comp, eval_C,
    eval_X, eval_polyIterate, Complex.eval_quadraticPoly, Function.iterate_succ_apply',
    Function.iterate_zero_apply, Complex.quadraticMap_def]
  have hfac_u := prod_quadratic_of_sum_eq_zero h₁ h₂ h₃
    (u ^ 4 + 2 * b * u ^ 2 + 8 * u + (b ^ 2 + 4 * b + 16))
    (-2 * u ^ 3 - 2 * u ^ 2 + (4 - 2 * b) * u + 2 * b)
    (2 * u ^ 2 + 4 * u + 2 * b)
  linear_combination -(u ^ 2 - 2 * u + b) * (u ^ 2 + 2 * u + b + 4) * hfac_u

private lemma discr_polyIterate_four_of_roots (b t₁ t₂ t₃ : ℂ)
    (h₁ : t₁ + t₂ + t₃ = 0) (h₂ : t₁ * t₂ + t₂ * t₃ + t₃ * t₁ = b + 3)
    (h₃ : t₁ * t₂ * t₃ = -4)
    (h_cubic : ∀ t : ℂ, (t = t₁ ∨ t = t₂ ∨ t = t₃) → t ^ 3 + (b + 3) * t + 4 = 0)
    (hT_discr : ((t₁ - t₂) * (t₂ - t₃) * (t₁ - t₃)) ^ 2 =
      -4 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135)) :
    ((Complex.quadraticPoly (b / 4)).polyIterate 4 - X).discr =
      (b - 1) * (b + 3) ^ 3 * (b + 5) ^ 6 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 *
        (b ^ 2 - 2 * b + 5) ^ 5 := by
  set F : ℂ[X] := (Complex.quadraticPoly (b / 4)).polyIterate 4 - X
  obtain ⟨hF_mon, hF_deg⟩ :=
    monic_and_natDegree_polyIterate_quadraticPoly_sub_X b (by decide : 1 ≤ 4)
  have hF_deg16 : F.natDegree = 16 := by simpa using hF_deg
  let G₁ : ℂ[X] := X ^ 2 + C (-2) * X + C b
  let G₂p : ℂ[X] := X ^ 2 + C 2 * X + C (b + 4)
  let Q₁ : ℂ[X] := bouschQuarticFactor b t₁
  let Q₂ : ℂ[X] := bouschQuarticFactor b t₂
  let Q₃ : ℂ[X] := bouschQuarticFactor b t₃
  obtain ⟨hG₁_mon, _⟩ := monic_deg_two_complex (-2) b
  obtain ⟨hG₂p_mon, _⟩ := monic_deg_two_complex 2 (b + 4)
  obtain ⟨hQ₁_mon, _⟩ := monic_and_natDegree_bouschQuarticFactor b t₁
  obtain ⟨hQ₂_mon, _⟩ := monic_and_natDegree_bouschQuarticFactor b t₂
  obtain ⟨hQ₃_mon, _⟩ := monic_and_natDegree_bouschQuarticFactor b t₃
  have hG₄_eq : C ((2 : ℂ) ^ 16) * F.comp (C (1 / 2 : ℂ) * X) =
      (G₁ * G₂p) * (Q₁ * (Q₂ * Q₃)) := bouschIterFour_eq_prod b t₁ t₂ t₃ h₁ h₂ h₃
  have hd_G₁ : G₁.discr = 4 * (1 - b) := by
    dsimp [G₁]; rw [discr_X_sq_add_C_mul_X_add_C]; ring
  have hd_G₂p : G₂p.discr = -4 * (b + 3) := by
    dsimp [G₂p]; rw [discr_X_sq_add_C_mul_X_add_C]; ring
  have hres_G₁_G₂p : G₁.resultant G₂p = 16 * (b + 3) := by
    refine (resultant_X_sq_add_of_eval_eq (-2) b 4 4 fun x hx ↦ ?_).trans (by ring)
    simp only [G₂p, eval_add, eval_mul, eval_pow, eval_C, eval_X]; linear_combination hx
  have hd_G₂_tot : (G₁ * G₂p).discr = (2 : ℂ) ^ 12 * ((b - 1) * (b + 3) ^ 3) := by
    rw [hG₁_mon.discr_mul hG₂p_mon, hd_G₁, hd_G₂p, hres_G₁_G₂p]; ring
  have hres_G₁_Qt : ∀ t : ℂ, t ^ 3 + (b + 3) * t + 4 = 0 →
      G₁.resultant (bouschQuarticFactor b t) = 256 * ((b + 3) + (-1) * t + 1 * t ^ 2) :=
    fun t ht ↦ by
      refine (resultant_X_sq_add_of_eval_eq (-2) b (8 * (t ^ 2 - t + 2)) (8 * (b * t + 2))
        fun x hx ↦ ?_).trans ?_
      · simp only [bouschQuarticFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination (x ^ 2 + (2 - 2 * t) * x + (2 * t ^ 2 - 6 * t + b + 4)) * hx
      · linear_combination 64 * b * t * ht
  have hres_G₂p_Qt : ∀ t : ℂ, t ^ 3 + (b + 3) * t + 4 = 0 →
      G₂p.resultant (bouschQuarticFactor b t) = 256 * ((b - 1) + (-1) * t + 1 * t ^ 2) :=
    fun t ht ↦ by
      refine (resultant_X_sq_add_of_eval_eq 2 (b + 4) (8 * (t + 2)) (-8 * (t ^ 2 + t - 2))
        fun x hx ↦ ?_).trans ?_
      · simp only [bouschQuarticFactor, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination (x ^ 2 - (2 * t + 2) * x + (2 * t ^ 2 + 2 * t + b)) * hx
      · linear_combination 64 * (t + 4) * ht
  have hres_G₁_H₄ : G₁.resultant (Q₁ * (Q₂ * Q₃)) = (2 : ℂ) ^ 24 * (b ^ 2 - 2 * b + 5) := by
    rw [monic_resultant_mul_right hQ₁_mon (hQ₂_mon.mul hQ₃_mon),
      monic_resultant_mul_right hQ₂_mon hQ₃_mon,
      hres_G₁_Qt t₁ (h_cubic t₁ (Or.inl rfl)),
      hres_G₁_Qt t₂ (h_cubic t₂ (Or.inr (Or.inl rfl))),
      hres_G₁_Qt t₃ (h_cubic t₃ (Or.inr (Or.inr rfl)))]
    have hp := prod_quadratic_of_sum_eq_zero h₁ h₂ h₃ (b + 3) (-1) 1
    linear_combination (256 : ℂ) ^ 3 * hp
  have hres_G₂p_H₄ : G₂p.resultant (Q₁ * (Q₂ * Q₃)) = (2 : ℂ) ^ 24 * (b + 5) ^ 2 := by
    rw [monic_resultant_mul_right hQ₁_mon (hQ₂_mon.mul hQ₃_mon),
      monic_resultant_mul_right hQ₂_mon hQ₃_mon,
      hres_G₂p_Qt t₁ (h_cubic t₁ (Or.inl rfl)),
      hres_G₂p_Qt t₂ (h_cubic t₂ (Or.inr (Or.inl rfl))),
      hres_G₂p_Qt t₃ (h_cubic t₃ (Or.inr (Or.inr rfl)))]
    have hp := prod_quadratic_of_sum_eq_zero h₁ h₂ h₃ (b - 1) (-1) 1
    linear_combination (256 : ℂ) ^ 3 * hp
  have hres_G₂_H₄ : (G₁ * G₂p).resultant (Q₁ * (Q₂ * Q₃)) =
      (2 : ℂ) ^ 48 * ((b + 5) ^ 2 * (b ^ 2 - 2 * b + 5)) := by
    rw [monic_resultant_mul_left hG₁_mon hG₂p_mon, hres_G₁_H₄, hres_G₂p_H₄]; ring
  have hd_Q_prod : Q₁.discr * Q₂.discr * Q₃.discr =
      (2 : ℂ) ^ 36 * ((b + 5) ^ 2 * (b ^ 2 - 2 * b + 5) ^ 3) := by
    rw [discr_bouschQuarticFactor (h_cubic t₁ (Or.inl rfl)),
      discr_bouschQuarticFactor (h_cubic t₂ (Or.inr (Or.inl rfl))),
      discr_bouschQuarticFactor (h_cubic t₃ (Or.inr (Or.inr rfl)))]
    have hp := prod_quadratic_of_sum_eq_zero h₁ h₂ h₃
      (b ^ 4 + 8 * b ^ 3 + 34 * b ^ 2 + 80 * b + 85)
      (-4 * b ^ 2 - 12 * b - 20)
      (b ^ 3 + 5 * b ^ 2 + 18 * b + 20)
    linear_combination (4096 : ℂ) ^ 3 * hp
  have hres_Q_pairs : (Q₁.resultant (Q₂ * Q₃) * Q₂.resultant Q₃) ^ 2 =
      (2 : ℂ) ^ 96 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 := by
    have hr_split : Q₁.resultant (Q₂ * Q₃) = Q₁.resultant Q₂ * Q₁.resultant Q₃ :=
      monic_resultant_mul_right hQ₂_mon hQ₃_mon
    have hr12 : Q₁.resultant Q₂ = -4096 * (t₁ - t₂) ^ 4 * t₁ ^ 2 * t₂ ^ 2 :=
      resultant_bouschQuarticFactor_pair b t₁ t₂ t₃ h₁ h₂ h₃
    have hr23 : Q₂.resultant Q₃ = -4096 * (t₂ - t₃) ^ 4 * t₂ ^ 2 * t₃ ^ 2 :=
      resultant_bouschQuarticFactor_pair b t₂ t₃ t₁ (by linear_combination h₁)
        (by linear_combination h₂) (by linear_combination h₃)
    have hr13 : Q₁.resultant Q₃ = -4096 * (t₁ - t₃) ^ 4 * t₁ ^ 2 * t₃ ^ 2 :=
      resultant_bouschQuarticFactor_pair b t₁ t₃ t₂ (by linear_combination h₁)
        (by linear_combination h₂) (by linear_combination h₃)
    rw [hr_split, hr12, hr23, hr13]
    calc (-4096 * (t₁ - t₂) ^ 4 * t₁ ^ 2 * t₂ ^ 2 *
            (-4096 * (t₁ - t₃) ^ 4 * t₁ ^ 2 * t₃ ^ 2) *
            (-4096 * (t₂ - t₃) ^ 4 * t₂ ^ 2 * t₃ ^ 2)) ^ 2
        = (2 : ℂ) ^ 72 * (((t₁ - t₂) * (t₂ - t₃) * (t₁ - t₃)) ^ 2) ^ 4 *
            (t₁ * t₂ * t₃) ^ 8 := by ring
      _ = (2 : ℂ) ^ 96 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 := by
          rw [hT_discr, h₃]; ring
  have hd_H₄ : (Q₁ * (Q₂ * Q₃)).discr =
      (2 : ℂ) ^ 132 * ((b + 5) ^ 2 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 *
        (b ^ 2 - 2 * b + 5) ^ 3) := by
    calc (Q₁ * (Q₂ * Q₃)).discr
        = (Q₁.discr * Q₂.discr * Q₃.discr) *
            (Q₁.resultant (Q₂ * Q₃) * Q₂.resultant Q₃) ^ 2 := by
            rw [hQ₁_mon.discr_mul (hQ₂_mon.mul hQ₃_mon), hQ₂_mon.discr_mul hQ₃_mon]; ring
      _ = (2 : ℂ) ^ 132 * ((b + 5) ^ 2 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 *
            (b ^ 2 - 2 * b + 5) ^ 3) := by rw [hd_Q_prod, hres_Q_pairs]; ring
  have hdiscr_G₄ : ((G₁ * G₂p) * (Q₁ * (Q₂ * Q₃))).discr =
      (2 : ℂ) ^ 240 * ((b - 1) * (b + 3) ^ 3 * (b + 5) ^ 6 *
        (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 * (b ^ 2 - 2 * b + 5) ^ 5) := by
    rw [(hG₁_mon.mul hG₂p_mon).discr_mul (hQ₁_mon.mul (hQ₂_mon.mul hQ₃_mon)),
      hd_G₂_tot, hd_H₄, hres_G₂_H₄]
    ring
  have hscale := discr_two_pow_mul_comp_half hF_mon hF_deg16
  rw [show 16 * (16 - 1) = 240 from rfl, hG₄_eq, hdiscr_G₄] at hscale
  exact mul_left_cancel₀ (pow_ne_zero 240 two_ne_zero) hscale.symm

/-- **Closed-form period-$4$ dynatomic discriminant polynomial**:
`Polynomial.quadraticDynatomicDiscr 4` equals
$(X - 1)(X + 3)^3 (X + 5)^6 (X^3 + 9 X^2 + 27 X + 135)^4 (X^2 - 2 X + 5)^5$. -/
theorem quadraticDynatomicDiscr_four :
    quadraticDynatomicDiscr 4 =
      (X - 1) * (X + 3) ^ 3 * (X + 5) ^ 6 * (X ^ 3 + 9 * X ^ 2 + 27 * X + 135) ^ 4 *
        (X ^ 2 - 2 * X + 5) ^ 5 := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.funext; intro b
  have haeval_lhs : ((quadraticDynatomicDiscr 4).map (Int.castRingHom ℂ)).eval b =
      ((Complex.quadraticPoly (b / 4)).polyIterate 4 - X).discr := by
    have h := Polynomial.discr_polyIterate_quadraticPoly_sub_X (by decide : 1 ≤ 4) (b / 4)
    rw [show 4 * (b / 4) = b by ring] at h
    rw [h, show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl, eval_map_algebraMap]
  have haeval_rhs : (((X - 1) * (X + 3) ^ 3 * (X + 5) ^ 6 *
      (X ^ 3 + 9 * X ^ 2 + 27 * X + 135) ^ 4 * (X ^ 2 - 2 * X + 5) ^ 5 : ℤ[X]).map
      (Int.castRingHom ℂ)).eval b =
      (b - 1) * (b + 3) ^ 3 * (b + 5) ^ 6 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) ^ 4 *
        (b ^ 2 - 2 * b + 5) ^ 5 := by simp
  rw [haeval_lhs, haeval_rhs]
  let T : ℂ[X] := X ^ 3 + C 0 * X ^ 2 + C (b + 3) * X + C 4
  obtain ⟨hT_mon, hT_deg⟩ := monic_deg_three_complex 0 (b + 3) 4
  have hT_map_deg : (T.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin 3) := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, Fintype.card_fin]; exact hT_deg
  obtain ⟨τ, hτ⟩ := (exists_isRootEnumeration_iff_splits hT_map_deg).mpr
    (by simpa using IsAlgClosed.splits T)
  have hT_fac : T = (X - C (τ 0)) * (X - C (τ 1)) * (X - C (τ 2)) := by
    have h := hτ.eq_C_mul_prod_X_sub_C hT_map_deg.le
    rw [Algebra.algebraMap_self, Polynomial.map_id,
      show T.leadingCoeff = 1 from hT_mon.leadingCoeff, C_1, one_mul, Fin.prod_univ_three] at h
    exact h
  have hev0 := congrArg (eval 0) hT_fac
  have hev1 := congrArg (eval 1) hT_fac
  have hevm1 := congrArg (eval (-1)) hT_fac
  simp only [T, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, C_0, zero_mul, add_zero]
    at hev0 hev1 hevm1
  have h₃ : τ 0 * τ 1 * τ 2 = -4 := by linear_combination hev0
  have h₁ : τ 0 + τ 1 + τ 2 = 0 := by linear_combination (hev1 + hevm1 - 2 * hev0) / 2
  have h₂ : τ 0 * τ 1 + τ 1 * τ 2 + τ 2 * τ 0 = b + 3 := by linear_combination -(hev1 - hevm1) / 2
  have h_cubic : ∀ t : ℂ, (t = τ 0 ∨ t = τ 1 ∨ t = τ 2) → t ^ 3 + (b + 3) * t + 4 = 0 := by
    rintro t (rfl | rfl | rfl)
    · have h := congrArg (eval (τ 0)) hT_fac; simpa [T] using h
    · have h := congrArg (eval (τ 1)) hT_fac; simpa [T] using h
    · have h := congrArg (eval (τ 2)) hT_fac; simpa [T] using h
  have hT_discr : ((τ 0 - τ 1) * (τ 1 - τ 2) * (τ 0 - τ 2)) ^ 2 =
      -4 * (b ^ 3 + 9 * b ^ 2 + 27 * b + 135) := by
    have h1 := discr_prod_X_sub_C_eq_sq τ
    have hprod_eq : (∏ i : Fin 3, (X - C (τ i))) = T := by rw [hT_fac, Fin.prod_univ_three]
    have hdiff_eq : (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (τ i - τ j)) =
        (τ 0 - τ 1) * (τ 0 - τ 2) * (τ 1 - τ 2) := by
      rw [Fin.prod_univ_three]
      have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
      have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
      have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
      rw [hI0, hI1, hI2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
      ring
    let cbT : Cubic ℂ := ⟨1, 0, b + 3, 4⟩
    have hcbT : cbT.toPoly = T := by simp only [Cubic.toPoly, cbT, T, C_1, one_mul]
    rw [hprod_eq, hdiff_eq, ← hcbT, Cubic.toPoly_discr (by simp [cbT])] at h1
    simp only [Cubic.discr, cbT] at h1
    linear_combination -h1
  exact discr_polyIterate_four_of_roots b (τ 0) (τ 1) (τ 2) h₁ h₂ h₃ h_cubic hT_discr

/-! ### 4. Consequences of Huguin's Remark -/

/-- **Huguin's separability theorem for $c = -3 / 2$**: for every $n \ge 1$, all roots of
$Q_{-3/2}^{[n]}(X) - X \in \mathbb{C}[X]$ are simple, confirming directly from
`(Polynomial.quadraticDynatomicDiscr n).eval (-6) ≡ 1 [ZMOD 2]` that $q_{-3/2}$ has no parabolic
cycle. -/
theorem separable_polyIterate_quadraticPoly_neg_three_halves {n : ℕ} (hn : 1 ≤ n) :
    ((Complex.quadraticPoly (-3 / 2)).polyIterate n - X).Separable := by
  have hmon : ((Complex.quadraticPoly (-3 / 2)).polyIterate n - X).Monic := by
    have hiter : ((Complex.quadraticPoly (-3 / 2)).polyIterate n).Monic :=
      (Complex.monic_quadraticPoly (-3 / 2)).polyIterate (by simp) n
    refine hiter.sub_of_left ?_
    rw [degree_X, degree_eq_natDegree hiter.ne_zero, natDegree_polyIterate,
      Complex.natDegree_quadraticPoly]
    exact_mod_cast (lt_of_lt_of_le one_lt_two (Nat.pow_le_pow_right two_pos hn))
  rw [← hmon.discr_ne_zero_iff, Polynomial.discr_polyIterate_quadraticPoly_sub_X hn (-3 / 2),
    show (4 : ℂ) * (-3 / 2) = algebraMap ℤ ℂ (-6) by simp; norm_num,
    Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id]
  exact Int.cast_ne_zero.mpr (eval_neg_six_quadraticDynatomicDiscr_ne_zero hn)

/-- **Huguin's non-parabolicity proof at $c = -3 / 2$**: since every iterate polynomial
$f_{-3/2}^{\circ n}(z) - z$ ($n \ge 1$) has only simple roots, $c = -3 / 2$ is not a parabolic
quadratic parameter. -/
theorem not_isParabolicQuadratic_neg_three_halves_of_separable :
    ¬ IsParabolicQuadratic (-3 / 2) := by
  intro h
  obtain ⟨n, hn, hns⟩ := Complex.isParabolicQuadratic_iff_exists_not_separable.mp h
  exact hns (separable_polyIterate_quadraticPoly_neg_three_halves hn)

/-- Any parameter $c \in \mathbb{C}$ whose scaled value $4 c = b \in \mathbb{Z}$ is a root of
`Polynomial.quadraticDynatomicDiscr n` ($n \ge 1$) is a parabolic quadratic parameter. -/
theorem isParabolicQuadratic_of_eval_quadraticDynatomicDiscr_eq_zero {c : ℂ} {n : ℕ} (hn : 1 ≤ n)
    {b : ℤ} (hb : 4 * c = b) (heval : (quadraticDynatomicDiscr n).eval b = 0) :
    IsParabolicQuadratic c := by
  refine Complex.isParabolicQuadratic_iff_exists_discr_eq_zero.mpr ⟨n, hn, ?_⟩
  rw [Polynomial.discr_polyIterate_quadraticPoly_sub_X hn c, hb,
    show (b : ℂ) = algebraMap ℤ ℂ b by simp, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, heval, map_zero]

/-- Explicit vanishing of Bousch's dynatomic discriminant polynomials
`Polynomial.quadraticDynatomicDiscr` ($n \in \{1, 2, 4, 3\}$) at $4 c \in \{1, -3, -5, -7\}$,
witnessing that $1 / 4$, $-3 / 4$, $-5 / 4$, and $-7 / 4$ are parabolic quadratic parameters. -/
theorem eval_quadraticDynatomicDiscr_totallyReal_witnesses :
    (quadraticDynatomicDiscr 1).eval 1 = 0 ∧
      (quadraticDynatomicDiscr 2).eval (-3) = 0 ∧
      (quadraticDynatomicDiscr 4).eval (-5) = 0 ∧
      (quadraticDynatomicDiscr 3).eval (-7) = 0 := by
  rw [quadraticDynatomicDiscr_one, quadraticDynatomicDiscr_two,
    quadraticDynatomicDiscr_four, quadraticDynatomicDiscr_three]
  simp

/-- Alternate proof via `Polynomial.quadraticDynatomicDiscr` (`totallyreal.tex:275`): the four
totally real parameters $1 / 4$, $-3 / 4$, $-5 / 4$, and $-7 / 4$ are parabolic quadratic
parameters. -/
theorem isParabolicQuadratic_totallyReal_of_dynatomicDiscr :
    IsParabolicQuadratic (1 / 4) ∧
      IsParabolicQuadratic (-3 / 4) ∧
      IsParabolicQuadratic (-5 / 4) ∧
      IsParabolicQuadratic (-7 / 4) := by
  obtain ⟨h1, h2, h4, h3⟩ := eval_quadraticDynatomicDiscr_totallyReal_witnesses
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isParabolicQuadratic_of_eval_quadraticDynatomicDiscr_eq_zero (by decide)
      (by norm_num) h1
  · exact isParabolicQuadratic_of_eval_quadraticDynatomicDiscr_eq_zero (by decide)
      (by norm_num) h2
  · exact isParabolicQuadratic_of_eval_quadraticDynatomicDiscr_eq_zero (by decide)
      (by norm_num) h4
  · exact isParabolicQuadratic_of_eval_quadraticDynatomicDiscr_eq_zero (by decide)
      (by norm_num) h3

end Papers.arxiv_2211_15725

end
