module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajan Hammonds, Seoyoung Kim, Steven J.
   Miller, Arjun Nigam, Kyle Onghai, Dishant Saikia, Lalit M. Sharma, "$k$-Diophantine
   $m$-tuples in Finite Fields", arXiv:2201.06232v1, https://arxiv.org/abs/2201.06232. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.GaussSum.JacobiSum
import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Linear and Quadratic Legendre Character Sums and Gauss's Mordell Curve Point-Count Formula

This module formalizes under standard Lean axioms the character-sum and elliptic-curve
preliminaries for counting $k$-Diophantine $m$-tuples over prime finite fields $\mathbb{F}_p$:

1. **Linear and quadratic Legendre / quadratic-character sums**: both over arbitrary finite fields
   of odd characteristic (`quadraticChar F`) and in integer-range form (`legendreSym p` over
   `Finset.range p`).
2. **Eisenstein norm decomposition $p = a^2 + 3 b^2$ for primes $p \equiv 1 \pmod{3}$**: existence
   and uniqueness of integers $a, b \in \mathbb{Z}$ with $a \equiv 2 \pmod{3}$, $b > 0$, and
   $p = a^2 + 3 b^2$.
3. **Canonical Mordell curve carrier and Gauss's point-count theorem**: defining
   $E_D : Y^2 = X^3 + D$ on Mathlib's `WeierstrassCurve`, proving ellipticity and nonsingularity
   in characteristics different from $2$ and $3$ when $D \neq 0$, establishing the quadratic
   character-sum formula for `Nat.card (mordellCurve F D).toAffine.Point`, proving Gauss's four-way
   explicit point-count theorem for $p \equiv 1 \pmod{3}$ (via the complex Jacobi sum
   $J(\chi_3, \chi_2)$) together with the supersingular formula $\#E(\mathbb{F}_p) = p + 1$ for
   $p \equiv 2 \pmod{3}$, and deriving the punctured cubic character-sum corollaries at $D = 1$.

## Main declarations

* `Papers.arxiv_2201_06232.sum_quadraticChar_linear`,
  `Papers.arxiv_2201_06232.sum_legendreSym_linear`: vanishing of linear quadratic-character and
  Legendre-symbol sums.
* `Papers.arxiv_2201_06232.sum_quadraticChar_quadratic`,
  `Papers.arxiv_2201_06232.sum_legendreSym_quadratic`: discriminant evaluation of quadratic
  character and Legendre-symbol sums.
* `Papers.arxiv_2201_06232.eq_of_sq_add_three_mul_sq`,
  `Papers.arxiv_2201_06232.exists_sq_add_three_mul_sq`,
  `Papers.arxiv_2201_06232.existsUnique_sq_add_three_mul_sq`: uniqueness and existence of the
  normalized Eisenstein decomposition $p = a^2 + 3 b^2$ ($a \equiv 2 \pmod{3}$, $b > 0$) for primes
  $p \equiv 1 \pmod{3}$.
* `Papers.arxiv_2201_06232.mordellCurve`, `Papers.arxiv_2201_06232.mordellCurve_isElliptic`,
  `Papers.arxiv_2201_06232.mordellCurve_nonsingular_iff`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points_eq_sum_quadraticChar`: canonical Mordell
  curve carrier on `WeierstrassCurve` and affine point-count identity.
* `Papers.arxiv_2201_06232.IsCubicResidue`, `Papers.arxiv_2201_06232.IsSexticResidue`,
  `Papers.arxiv_2201_06232.isSexticResidue_iff_isSquare_and_isCubicResidue`: cubic and sextic
  residue predicates and their intersection characterization.
* `Papers.arxiv_2201_06232.card_mordellCurve_points_of_mod_three_eq_two`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points_of_isSexticResidue`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points_of_isCubicResidue_of_not_isSquare`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points_of_isSquare_of_not_isCubicResidue`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points_of_not_isSquare_of_not_isCubicResidue`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points_of_mod_three_eq_one`,
  `Papers.arxiv_2201_06232.card_mordellCurve_points`: Gauss's point-count theorem for
  $E(\mathbb{F}_p) : y^2 = x^3 + D$.
* `Papers.arxiv_2201_06232.sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_one`,
  `Papers.arxiv_2201_06232.sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_two`:
  punctured cubic character sums $\sum_{c \neq 0} \chi(c^3 + 1)$ over $\mathbb{F}_p$.

## Source correspondence

Compiled source `Diophantine_m_tuples_in_finite_fields10.tex.tex` (`arXiv:2201.06232v1`):
* Section 2.1, Lemma 2.1 & Appendix A, Lemma A.1:
  `sum_legendreSym_linear`, `sum_quadraticChar_linear`.
* Section 2.1, Lemma 2.2 & Appendix A, Lemma A.2:
  `sum_legendreSym_quadratic`, `sum_quadraticChar_quadratic`.
* Section 2.2, Theorem 2.3:
  `mordellCurve`, `IsCubicResidue`, `IsSexticResidue`, `exists_sq_add_three_mul_sq`,
  `eq_of_sq_add_three_mul_sq`, `card_mordellCurve_points_of_mod_three_eq_one`,
  `card_mordellCurve_points_of_mod_three_eq_two`, `card_mordellCurve_points`.
* Section 3.2, proof of Theorem 1.4 (, lines 582–590):
  `sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_one`,
  `sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_two`.

## Formalization Notes

None (the standing assumption throughout the paper that $p$ is an odd prime and $y^2 = x^3 + D$ is
nonsingular, i.e., $p \neq 2$, $p \neq 3$, and $D \neq 0$, is stated explicitly in theorem binders).
-/

public section

namespace Papers.arxiv_2201_06232

/-! ### 1. Linear and quadratic Legendre and quadratic-character sums -/

section CharacterSums

/-- Over a finite field $F$ of characteristic different from $2$, the sum of the quadratic
character along any nonconstant affine-linear polynomial $a x + b$ ($a \neq 0$) vanishes. -/
theorem sum_quadraticChar_linear {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ x : F, quadraticChar F (a * x + b) = 0 := by
  let e : F ≃ F := (Equiv.mulLeft₀ a ha).trans (Equiv.addRight b)
  change ∑ x : F, quadraticChar F (e x) = 0
  rw [Equiv.sum_comp e, quadraticChar_sum_zero hF]

private lemma sum_range_legendreSym_eq_sum_zmod {p : ℕ} [hp : Fact p.Prime] (f : ℤ → ℤ)
    (g : ZMod p → ZMod p) (hfg : ∀ x : ℤ, (f x : ZMod p) = g (x : ZMod p)) :
    ∑ x ∈ Finset.range p, legendreSym p (f (x : ℤ)) =
      ∑ z : ZMod p, quadraticChar (ZMod p) (g z) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
    (fun k _ ↦ ?_)
  · rw [Finset.mem_range] at hk₁ hk₂
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hv
  · rw [legendreSym, hfg (k : ℤ), Int.cast_natCast]

/-- For an odd prime $p$ and integers $a, b$ with $p \nmid a$, the complete linear Legendre-symbol
sum $\sum_{x = 0}^{p - 1} \left(\frac{a x + b}{p}\right)$ equals $0$. -/
theorem sum_legendreSym_linear {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (b : ℤ) :
    ∑ x ∈ Finset.range p, legendreSym p (a * (x : ℤ) + b) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [sum_range_legendreSym_eq_sum_zmod (fun x ↦ a * x + b)
    (fun z ↦ (a : ZMod p) * z + (b : ZMod p)) (fun x ↦ by push_cast; rfl)]
  exact sum_quadraticChar_linear hchar ha0 (b : ZMod p)

/-- Over a finite field $F$ of characteristic different from $2$, for $a \in F^\times$ and
$b, c \in F$, the quadratic character sum $\sum_{x \in F} \chi_F(a x^2 + b x + c)$ equals
$(|F| - 1) \chi_F(a)$ when $b^2 - 4 a c = 0$ and $-\chi_F(a)$ when $b^2 - 4 a c \neq 0$. -/
theorem sum_quadraticChar_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (b c : F) :
    ∑ x : F, quadraticChar F (a * x ^ 2 + b * x + c) =
      if b ^ 2 - 4 * a * c = 0 then ((Fintype.card F : ℤ) - 1) * quadraticChar F a
      else -quadraticChar F a := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  set Δ : F := b ^ 2 - 4 * a * c
  have hterm (x : F) :
      quadraticChar F (a * x ^ 2 + b * x + c) =
        quadraticChar F a * quadraticChar F ((2 * a * x + b) ^ 2 - Δ) := by
    have hsq : quadraticChar F ((2 * a) ^ 2) = 1 := quadraticChar_sq_one' h2a
    have hid : (2 * a) ^ 2 * (a * x ^ 2 + b * x + c) = a * ((2 * a * x + b) ^ 2 - Δ) := by
      dsimp [Δ]; ring
    calc quadraticChar F (a * x ^ 2 + b * x + c)
        = quadraticChar F ((2 * a) ^ 2) * quadraticChar F (a * x ^ 2 + b * x + c) := by
            rw [hsq, one_mul]
      _ = quadraticChar F ((2 * a) ^ 2 * (a * x ^ 2 + b * x + c)) := (map_mul _ _ _).symm
      _ = quadraticChar F (a * ((2 * a * x + b) ^ 2 - Δ)) := by rw [hid]
      _ = quadraticChar F a * quadraticChar F ((2 * a * x + b) ^ 2 - Δ) := map_mul _ _ _
  simp_rw [hterm, ← Finset.mul_sum]
  let e : F ≃ F := (Equiv.mulLeft₀ (2 * a) h2a).trans (Equiv.addRight b)
  have hbij : ∑ x : F, quadraticChar F ((2 * a * x + b) ^ 2 - Δ) =
      ∑ y : F, quadraticChar F (y ^ 2 - Δ) :=
    Equiv.sum_comp e (fun y ↦ quadraticChar F (y ^ 2 - Δ))
  rw [hbij]
  have hsq_sum :=
    TauCeti.sum_comp_mul_sq hF (one_ne_zero (α := F)) (fun u ↦ quadraticChar F (u - Δ))
  simp only [one_mul, zsmul_eq_mul, Int.cast_id] at hsq_sum
  have hexp : ∑ u : F, (1 + quadraticChar F u) * quadraticChar F (u - Δ) =
      (∑ u : F, quadraticChar F (1 * u + -Δ)) +
        ∑ u : F, quadraticChar F (u * (1 * u + -Δ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show u - Δ = 1 * u + -Δ by ring, add_mul, one_mul, ← map_mul]
  rw [hsq_sum, hexp, sum_quadraticChar_linear hF one_ne_zero (-Δ), zero_add,
    FiniteField.sum_quadraticChar_mul_linear hF 1 (-Δ), map_one]
  simp only [neg_eq_zero]
  split_ifs <;> ring

/-- For an odd prime $p$ and integers $a, b, c$ with $p \nmid a$, the complete quadratic
Legendre-symbol sum $\sum_{x = 0}^{p - 1} \left(\frac{a x^2 + b x + c}{p}\right)$ equals
$(p - 1) \left(\frac{a}{p}\right)$ if $p \mid b^2 - 4 a c$ and $-\left(\frac{a}{p}\right)$
otherwise. -/
theorem sum_legendreSym_quadratic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a)) (b c : ℤ) :
    ∑ x ∈ Finset.range p, legendreSym p (a * (x : ℤ) ^ 2 + b * (x : ℤ) + c) =
      if (p : ℤ) ∣ b ^ 2 - 4 * a * c then ((p : ℤ) - 1) * legendreSym p a
      else -legendreSym p a := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have ha0 : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [sum_range_legendreSym_eq_sum_zmod (fun x ↦ a * x ^ 2 + b * x + c)
    (fun z ↦ (a : ZMod p) * z ^ 2 + (b : ZMod p) * z + (c : ZMod p))
    (fun x ↦ by push_cast; rfl)]
  rw [sum_quadraticChar_quadratic hchar ha0 (b : ZMod p) (c : ZMod p), ZMod.card p]
  have hdvd : (b : ZMod p) ^ 2 - 4 * (a : ZMod p) * (c : ZMod p) = 0 ↔
      (p : ℤ) ∣ b ^ 2 - 4 * a * c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  simp only [hdvd, legendreSym]

end CharacterSums

/-! ### 2. Uniqueness of the Eisenstein decomposition $p = a^2 + 3 b^2$ -/

section EisensteinUniqueness

/-- Uniqueness of the normalized Eisenstein norm decomposition $p = a^2 + 3 b^2$: for a prime $p$,
at most one pair $(a, b) \in \mathbb{Z}^2$ satisfies $a \equiv 2 \pmod{3}$, $b > 0$, and
$p = a^2 + 3 b^2$. -/
theorem eq_of_sq_add_three_mul_sq {p : ℕ} (hp : p.Prime) {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ % 3 = 2) (ha₂ : a₂ % 3 = 2) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h₁ : (p : ℤ) = a₁ ^ 2 + 3 * b₁ ^ 2) (h₂ : (p : ℤ) = a₂ ^ 2 + 3 * b₂ ^ 2) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdiff : (a₁ * b₂ - a₂ * b₁) * (a₁ * b₂ + a₂ * b₁) = (p : ℤ) * (b₂ ^ 2 - b₁ ^ 2) := by
    linear_combination -b₂ ^ 2 * h₁ + b₁ ^ 2 * h₂
  have hdvd : (p : ℤ) ∣ (a₁ * b₂ - a₂ * b₁) * (a₁ * b₂ + a₂ * b₁) := ⟨b₂ ^ 2 - b₁ ^ 2, hdiff⟩
  have hzero : (a₁ * b₂ - a₂ * b₁) * (a₁ * b₂ + a₂ * b₁) = 0 := by
    rcases hp_int.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hbrah : (a₁ * a₂ + 3 * b₁ * b₂) ^ 2 + 3 * ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 := by
        calc (a₁ * a₂ + 3 * b₁ * b₂) ^ 2 + 3 * ((p : ℤ) * k) ^ 2
            = (a₁ * a₂ + 3 * b₁ * b₂) ^ 2 + 3 * (a₁ * b₂ - a₂ * b₁) ^ 2 := by rw [← hk]
          _ = (a₁ ^ 2 + 3 * b₁ ^ 2) * (a₂ ^ 2 + 3 * b₂ ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [← h₁, ← h₂, sq]
      have hk0 : k = 0 := by
        by_contra hkne
        have hk2 : 1 ≤ k ^ 2 := by
          have : 0 < k ^ 2 := sq_pos_of_ne_zero hkne
          omega
        nlinarith [sq_nonneg (a₁ * a₂ + 3 * b₁ * b₂)]
      rw [hk, hk0, mul_zero, zero_mul]
    · have hbrah : (a₁ * a₂ - 3 * b₁ * b₂) ^ 2 + 3 * ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 := by
        calc (a₁ * a₂ - 3 * b₁ * b₂) ^ 2 + 3 * ((p : ℤ) * k) ^ 2
            = (a₁ * a₂ - 3 * b₁ * b₂) ^ 2 + 3 * (a₁ * b₂ + a₂ * b₁) ^ 2 := by rw [← hk]
          _ = (a₁ ^ 2 + 3 * b₁ ^ 2) * (a₂ ^ 2 + 3 * b₂ ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [← h₁, ← h₂, sq]
      have hk0 : k = 0 := by
        by_contra hkne
        have hk2 : 1 ≤ k ^ 2 := by
          have : 0 < k ^ 2 := sq_pos_of_ne_zero hkne
          omega
        nlinarith [sq_nonneg (a₁ * a₂ - 3 * b₁ * b₂)]
      rw [hk, hk0, mul_zero, mul_zero]
  have hb_sq : b₁ ^ 2 = b₂ ^ 2 := by
    rw [hzero] at hdiff
    nlinarith
  have hb_eq : b₁ = b₂ := by nlinarith
  have ha_sq : a₁ ^ 2 = a₂ ^ 2 := by
    subst hb_eq
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with rfl | rfl
  · exact ⟨rfl, hb_eq⟩
  · omega

end EisensteinUniqueness

/-! ### 3. Canonical Mordell curve carrier and cubic/sextic residues -/

section MordellCurveCarrier

/-- The Mordell Weierstrass curve $Y^2 = X^3 + D$ over a commutative ring $R$, with Weierstrass
coefficients $(a_1, a_2, a_3, a_4, a_6) = (0, 0, 0, 0, D)$. -/
def mordellCurve (R : Type*) [CommRing R] (D : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, 0, D⟩

/-- Defining Weierstrass tuple of `mordellCurve`. -/
theorem mordellCurve_def (R : Type*) [CommRing R] (D : R) :
    mordellCurve R D = ⟨0, 0, 0, 0, D⟩ := by
  rfl

/-- The $a_1$ coefficient of `mordellCurve R D` is $0$. -/
@[simp, grind =]
theorem mordellCurve_a₁ (R : Type*) [CommRing R] (D : R) : (mordellCurve R D).a₁ = 0 := by rfl

/-- The $a_2$ coefficient of `mordellCurve R D` is $0$. -/
@[simp, grind =]
theorem mordellCurve_a₂ (R : Type*) [CommRing R] (D : R) : (mordellCurve R D).a₂ = 0 := by rfl

/-- The $a_3$ coefficient of `mordellCurve R D` is $0$. -/
@[simp, grind =]
theorem mordellCurve_a₃ (R : Type*) [CommRing R] (D : R) : (mordellCurve R D).a₃ = 0 := by rfl

/-- The $a_4$ coefficient of `mordellCurve R D` is $0$. -/
@[simp, grind =]
theorem mordellCurve_a₄ (R : Type*) [CommRing R] (D : R) : (mordellCurve R D).a₄ = 0 := by rfl

/-- The $a_6$ coefficient of `mordellCurve R D` is $D$. -/
@[simp, grind =]
theorem mordellCurve_a₆ (R : Type*) [CommRing R] (D : R) : (mordellCurve R D).a₆ = D := by rfl

/-- The discriminant of `mordellCurve R D` equals $-432 D^2$. -/
@[simp, grind =]
theorem mordellCurve_Δ (R : Type*) [CommRing R] (D : R) :
    (mordellCurve R D).Δ = -432 * D ^ 2 := by
  simp only [mordellCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma three_ne_zero_of_ringChar_ne_three {F : Type*} [Field F] (hF3 : ringChar F ≠ 3) :
    (3 : F) ≠ 0 := by
  intro h0
  have hdvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp (by norm_cast)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · have h10 : ((1 : ℕ) : F) = 0 := (ringChar.spec F 1).mpr (h1 ▸ dvd_rfl)
    rw [Nat.cast_one] at h10
    exact one_ne_zero h10
  · exact hF3 h3

/-- Over a field $F$ with $\mathrm{char}(F) \notin \{2, 3\}$, `mordellCurve F D` is an elliptic
curve whenever $D \neq 0$. -/
theorem mordellCurve_isElliptic {F : Type*} [Field F] (hF2 : ringChar F ≠ 2)
    (hF3 : ringChar F ≠ 3) {D : F} (hD : D ≠ 0) :
    (mordellCurve F D).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [mordellCurve_Δ, show (-432 : F) * D ^ 2 = -(2 ^ 4 * 3 ^ 3 * D ^ 2) by ring, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (Ring.two_ne_zero hF2))
    (pow_ne_zero 3 (three_ne_zero_of_ringChar_ne_three hF3))) (pow_ne_zero 2 hD)

/-- An affine pair $(x, y) \in R^2$ satisfies the Weierstrass equation of `mordellCurve R D` if
and only if $y^2 = x^3 + D$. -/
@[simp, grind =]
theorem mordellCurve_equation_iff {R : Type*} [CommRing R] (D x y : R) :
    (mordellCurve R D).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + D := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [mordellCurve]

/-- Over a field $F$ with $\mathrm{char}(F) \notin \{2, 3\}$ and $D \neq 0$, an affine pair
$(x, y) \in F^2$ is a nonsingular point on `mordellCurve F D` if and only if $y^2 = x^3 + D$. -/
theorem mordellCurve_nonsingular_iff {F : Type*} [Field F] (hF2 : ringChar F ≠ 2)
    (hF3 : ringChar F ≠ 3) {D : F} (hD : D ≠ 0) (x y : F) :
    (mordellCurve F D).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + D := by
  have _ : (mordellCurve F D).IsElliptic := mordellCurve_isElliptic hF2 hF3 hD
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, mordellCurve_equation_iff]

/-- Over a finite field $F$ with $\mathrm{char}(F) \notin \{2, 3\}$ and $D \neq 0$, the number of
rational points (including the point at infinity) on `mordellCurve F D` equals
$|F| + 1 + \sum_{x \in F} \chi_F(x^3 + D)$. -/
theorem card_mordellCurve_points_eq_sum_quadraticChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF2 : ringChar F ≠ 2) (hF3 : ringChar F ≠ 3) {D : F} (hD : D ≠ 0) :
    (Nat.card (mordellCurve F D).toAffine.Point : ℤ) =
      (Fintype.card F : ℤ) + 1 + ∑ x : F, quadraticChar F (x ^ 3 + D) := by
  have _ : (mordellCurve F D).IsElliptic := mordellCurve_isElliptic hF2 hF3 hD
  let S := {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 + D}
  let e : (mordellCurve F D).toAffine.Point ≃ Option S :=
    (mordellCurve F D).toAffine.pointEquiv.trans
      (Equiv.subtypeEquivProp (by ext ⟨x, y⟩; exact mordellCurve_equation_iff D x y)).optionCongr
  have hcard_pt : Nat.card (mordellCurve F D).toAffine.Point = Fintype.card S + 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]
  have hcard_S : (Fintype.card S : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (x ^ 3 + D) := by
    have hprod : Fintype.card S =
        ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + D)).card := by
      rw [Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    rw [hprod, Nat.cast_sum]
    have hfib (x : F) :
        ((Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + D)).card : ℤ) =
          1 + quadraticChar F (x ^ 3 + D) := by
      have hset : Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + D) =
          {y : F | y ^ 2 = x ^ 3 + D}.toFinset := by
        ext y; simp
      rw [hset, quadraticChar_card_sqrts hF2 (x ^ 3 + D), add_comm]
    simp_rw [hfib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [hcard_pt, Nat.cast_add, Nat.cast_one, hcard_S]
  ring

/-- An element $D$ of a monoid $R$ is a cubic residue if $y^3 = D$ for some $y \in R$. -/
def IsCubicResidue {R : Type*} [Monoid R] (D : R) : Prop :=
  ∃ y : R, y ^ 3 = D

/-- Defining unfolding of `IsCubicResidue`. -/
theorem isCubicResidue_def {R : Type*} [Monoid R] (D : R) :
    IsCubicResidue D = (∃ y : R, y ^ 3 = D) := by
  rfl

/-- Equivalence characterization of `IsCubicResidue`. -/
@[simp, grind =]
theorem isCubicResidue_iff {R : Type*} [Monoid R] (D : R) :
    IsCubicResidue D ↔ ∃ y : R, y ^ 3 = D := by
  rfl

/-- An element $D$ of a monoid $R$ is a sextic residue if $y^6 = D$ for some $y \in R$. -/
def IsSexticResidue {R : Type*} [Monoid R] (D : R) : Prop :=
  ∃ y : R, y ^ 6 = D

/-- Defining unfolding of `IsSexticResidue`. -/
theorem isSexticResidue_def {R : Type*} [Monoid R] (D : R) :
    IsSexticResidue D = (∃ y : R, y ^ 6 = D) := by
  rfl

/-- Equivalence characterization of `IsSexticResidue`. -/
@[simp, grind =]
theorem isSexticResidue_iff {R : Type*} [Monoid R] (D : R) :
    IsSexticResidue D ↔ ∃ y : R, y ^ 6 = D := by
  rfl

/-- In any commutative group with zero (in particular, any field), an element $D$ is a sextic
residue if and only if $D$ is simultaneously a square and a cubic residue. -/
theorem isSexticResidue_iff_isSquare_and_isCubicResidue {G : Type*} [CommGroupWithZero G]
    (D : G) :
    IsSexticResidue D ↔ IsSquare D ∧ IsCubicResidue D := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y ^ 3, by rw [← pow_add, hy]⟩, ⟨y ^ 2, by rw [← pow_mul, hy]⟩⟩, ?_⟩
  rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
  by_cases hu : u = 0
  · subst hu
    exact ⟨0, by simp⟩
  · have hu2 : (u * u) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hu hu)
    refine ⟨v ^ 2 / u, ?_⟩
    calc (v ^ 2 / u) ^ 6
        = (v ^ 3) ^ 4 / (u * u) ^ 3 := by
            rw [div_pow, ← pow_mul, ← pow_mul, ← sq u, ← pow_mul]
      _ = (u * u) ^ 3 * (u * u) / (u * u) ^ 3 := by
            rw [hv, pow_succ]
      _ = u * u := mul_div_cancel_left₀ (u * u) hu2

end MordellCurveCarrier

/-! ### 4. Supersingular case $p \equiv 2 \pmod{3}$ -/

section ModThreeEqTwo

private lemma pow_two_mul_sub_one {p : ℕ} [hp : Fact p.Prime] (x : ZMod p) :
    x ^ (2 * p - 1) = x := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hx : x = 0
  · subst hx; exact zero_pow (by omega)
  · rw [show 2 * p - 1 = (p - 1) + p by omega, pow_add, ZMod.pow_card_sub_one_eq_one hx,
      ZMod.pow_card, one_mul]

private def cubeEquivOfModThreeEqTwo {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 2) :
    ZMod p ≃ ZMod p where
  toFun x := x ^ 3
  invFun x := x ^ ((2 * p - 1) / 3)
  left_inv x := by
    have hp2 : 2 ≤ p := hp.out.two_le
    dsimp only
    rw [← pow_mul, show 3 * ((2 * p - 1) / 3) = 2 * p - 1 by omega, pow_two_mul_sub_one]
  right_inv x := by
    have hp2 : 2 ≤ p := hp.out.two_le
    dsimp only
    rw [← pow_mul, show ((2 * p - 1) / 3) * 3 = 2 * p - 1 by omega, pow_two_mul_sub_one]

/-- Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p \equiv 2 \pmod{3}$ and any
$D \in \mathbb{Z}/p\mathbb{Z}$, the cubic character sum $\sum_{x} \chi(x^3 + D)$ vanishes. -/
theorem sum_quadraticChar_cube_add_of_mod_three_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) (D : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = 0 := by
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  let e := cubeEquivOfModThreeEqTwo hp3
  have hbij : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (1 * u + D) := by
    simp_rw [one_mul]
    exact Equiv.sum_comp e (fun u ↦ quadraticChar (ZMod p) (u + D))
  rw [hbij, sum_quadraticChar_linear hchar2 one_ne_zero D]

/-- Gauss's supersingular point-count formula: for an odd prime $p \equiv 2 \pmod{3}$ and any
nonzero $D \in \mathbb{Z}/p\mathbb{Z}$, the Mordell elliptic curve $y^2 = x^3 + D$ over
$\mathbb{Z}/p\mathbb{Z}$ has exactly $p + 1$ points. -/
theorem card_mordellCurve_points_of_mod_three_eq_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp3 : p % 3 = 2) {D : ZMod p} (hD : D ≠ 0) :
    Nat.card (mordellCurve (ZMod p) D).toAffine.Point = p + 1 := by
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hchar3 : ringChar (ZMod p) ≠ 3 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hcast := card_mordellCurve_points_eq_sum_quadraticChar hchar2 hchar3 hD
  rw [ZMod.card p, sum_quadraticChar_cube_add_of_mod_three_eq_two hp2 hp3 D, add_zero] at hcast
  exact_mod_cast hcast

/-- Punctured cubic character-sum corollary for $p \equiv 2 \pmod{3}$ ($p \neq 2$):
$\sum_{c \neq 0} \chi(c^3 + 1) = -1$. -/
theorem sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    ∑ c ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (c ^ 3 + 1) = -1 := by
  have htot := sum_quadraticChar_cube_add_of_mod_three_eq_two hp2 hp3 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at htot
  simp only [zero_pow three_ne_zero, zero_add, MulChar.map_one] at htot
  omega

end ModThreeEqTwo

/-! ### 5. Jacobi sum evaluation and Gauss's theorem for $p \equiv 1 \pmod{3}$ -/

section ModThreeEqOne

private def quadCharComplex (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

@[simp]
private lemma quadCharComplex_apply {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadCharComplex p x = (quadraticChar (ZMod p) x : ℂ) :=
  rfl

private lemma seven_le_of_prime_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    7 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;>
    first
    | omega
    | exact absurd hp (by decide)

private noncomputable def omega3 : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

private lemma sqrt_three_cpow_two : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

private lemma I_mul_sqrt_three_sq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
  rw [mul_pow, Complex.I_sq, sqrt_three_cpow_two]
  ring

private lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by
  dsimp [omega3]
  rw [div_pow, add_sq]
  linear_combination (1 / 4 : ℂ) * I_mul_sqrt_three_sq

private lemma omega3_cube : omega3 ^ 3 = 1 := by
  calc omega3 ^ 3 = omega3 * omega3 ^ 2 := by ring
    _ = omega3 * (-1 - omega3) := by rw [omega3_sq]
    _ = -omega3 - omega3 ^ 2 := by ring
    _ = -omega3 - (-1 - omega3) := by rw [omega3_sq]
    _ = 1 := by ring

private lemma omega3_re : omega3.re = -1 / 2 := by
  simp [omega3, add_div]

private lemma isPrimitiveRoot_omega3 : IsPrimitiveRoot omega3 3 := by
  refine IsPrimitiveRoot.mk_of_lt omega3 (by decide) omega3_cube fun l hl0 hl3 hl ↦ ?_
  interval_cases l
  · rw [pow_one] at hl
    have hre := congrArg Complex.re hl
    rw [omega3_re, Complex.one_re] at hre
    linarith
  · rw [omega3_sq] at hl
    have hre := congrArg Complex.re hl
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, omega3_re] at hre
    linarith

private lemma star_omega3 : star omega3 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  dsimp [omega3]
  simp only [map_div₀, map_add, map_neg, map_one, map_mul, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma star_int_add_mul_I_sqrt_three (a₀ b₀ : ℤ) :
    star ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3)) =
      (a₀ : ℂ) - (b₀ : ℂ) * (Complex.I * Real.sqrt 3) := by
  rw [RCLike.star_def]
  simp only [map_add, map_mul, map_intCast, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma exists_primCubeRoot_zmod {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ ζ : ZMod p, ζ ≠ 0 ∧ ζ ≠ 1 ∧ ζ ^ 3 = 1 ∧ 1 + ζ + ζ ^ 2 = 0 := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one hp.out hp3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  let d : ℕ := (p - 1) / 3
  have hd_pos : 0 < d := by omega
  have hd_lt : d < orderOf g := by rw [hord_g]; omega
  let ζu : (ZMod p)ˣ := g ^ d
  have hζu_ne_one : ζu ≠ 1 := pow_ne_one_of_lt_orderOf hd_pos.ne' hd_lt
  have hζu_cube : ζu ^ 3 = 1 := by
    change (g ^ d) ^ 3 = 1
    rw [← pow_mul, show d * 3 = p - 1 by omega, ← hord_g, pow_orderOf_eq_one]
  have hcube : (ζu : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζu_cube, Units.val_one]
  refine ⟨(ζu : ZMod p), ζu.ne_zero, fun h1 ↦ hζu_ne_one (Units.ext h1), hcube, ?_⟩
  have hne1 : (ζu : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hζu_ne_one (Units.ext h))
  have hmul : ((ζu : ZMod p) - 1) * (1 + (ζu : ZMod p) + (ζu : ZMod p) ^ 2) = 0 := by
    linear_combination hcube
  exact (mul_eq_zero.mp hmul).resolve_left hne1

private lemma card_cube_roots_zmod_of_isCubicResidue {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {u : ZMod p} (hu : u ≠ 0) (hcub : IsCubicResidue u) :
    (Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u)).card = 3 := by
  obtain ⟨y, rfl⟩ := hcub
  have hy : y ≠ 0 := fun h0 ↦ hu (by simp [h0])
  obtain ⟨ζ, _, hζ1, hζ_cube, hζ_sum⟩ := exists_primCubeRoot_zmod hp3
  have hζ_sub : ζ ^ 3 - 1 = 0 := sub_eq_zero.mpr hζ_cube
  have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = y ^ 3) = {y, ζ * y, ζ ^ 2 * y} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hfac : (x - y) * (x - ζ * y) * (x - ζ ^ 2 * y) = x ^ 3 - y ^ 3 := by
      linear_combination (y ^ 2 * x - y * x ^ 2) * hζ_sum + (y ^ 2 * x - y ^ 3) * hζ_sub
    rw [← sub_eq_zero, ← hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
      or_assoc]
  have hne12 : y ≠ ζ * y := fun h ↦ hζ1 (mul_right_cancel₀ hy (by linear_combination -h))
  have hne13 : y ≠ ζ ^ 2 * y := by
    intro h
    have hsq : ζ ^ 2 = 1 := mul_right_cancel₀ hy (by linear_combination -h)
    apply hζ1
    calc ζ = ζ * 1 := (mul_one ζ).symm
      _ = ζ * ζ ^ 2 := by rw [hsq]
      _ = ζ ^ 3 := by ring
      _ = 1 := hζ_cube
  have hne23 : ζ * y ≠ ζ ^ 2 * y := by
    intro h
    have hζy : ζ * y ≠ 0 := mul_ne_zero (fun h0 ↦ by simp [h0] at hζ_cube) hy
    exact hζ1 (mul_right_cancel₀ hζy (by linear_combination -h))
  rw [hset, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]

private lemma sum_quadraticChar_cube_add_one_mod_three {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 1)) % 3 = 1 := by
  have hfib : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 1) =
      ∑ u : ZMod p, ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u)).card : ℤ) *
        quadraticChar (ZMod p) (u + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p ↦ x ^ 3)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hzero_set : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 0) = {0} := by
    ext x
    simp [pow_eq_zero_iff]
  rw [hzero_set, Finset.card_singleton, Nat.cast_one, zero_add, MulChar.map_one, mul_one]
  have hdvd : (3 : ℤ) ∣ ∑ u ∈ Finset.univ.erase (0 : ZMod p),
      ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u)).card : ℤ) *
        quadraticChar (ZMod p) (u + 1) := by
    refine Finset.dvd_sum fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    by_cases hcub : IsCubicResidue u
    · rw [card_cube_roots_zmod_of_isCubicResidue hp3 hu0 hcub]
      exact ⟨quadraticChar (ZMod p) (u + 1), by ring⟩
    · have hempty : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hx ↦ hcub ⟨x, hx⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact dvd_zero 3
  rcases hdvd with ⟨k, hk⟩
  rw [hk]
  omega

private lemma isCubicResidue_iff_apply_eq_one {p : ℕ} [Fact p.Prime] {χ₃ : MulChar (ZMod p) ℂ}
    (hord : orderOf χ₃ = 3) {u : ZMod p} (hu : u ≠ 0) :
    IsCubicResidue u ↔ χ₃ u = 1 := by
  have hχ₃_ne_one : χ₃ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hχ₃_cube : χ₃ ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hy0 : y ≠ 0 := fun h0 ↦ hu (by simp [← hy, h0])
    calc χ₃ u = χ₃ (y ^ 3) := by rw [hy]
      _ = (χ₃ ^ 3) y := by rw [MulChar.pow_apply' χ₃ three_ne_zero, map_pow]
      _ = 1 := by rw [hχ₃_cube, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy0)]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hg_ne_one : χ₃ (g : ZMod p) ≠ 1 := by
      intro hg1
      apply hχ₃_ne_one
      rw [MulChar.eq_iff hg, MulChar.one_apply_coe]
      exact hg1
    have hg_cube : χ₃ (g : ZMod p) ^ 3 = 1 := by
      rw [← MulChar.pow_apply' χ₃ three_ne_zero, hχ₃_cube, MulChar.one_apply_coe]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 u hu))
    let q : ℤ := k / 3
    let r : ℕ := (k % 3).toNat
    have hr_lt : r < 3 := by omega
    have hdecomp : g ^ k = (g ^ q) ^ (3 : ℕ) * g ^ r := by
      have hk_eq : k = q * 3 + (r : ℤ) := by omega
      conv_lhs => rw [hk_eq, zpow_add, zpow_mul, zpow_natCast]
      norm_cast
    have hu_eq : u = ((g ^ q : (ZMod p)ˣ) : ZMod p) ^ 3 * (g : ZMod p) ^ r := by
      have hv := congrArg Units.val (hk.symm.trans hdecomp)
      simpa only [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val] using hv
    have hχ_gq : χ₃ ((g ^ q : (ZMod p)ˣ) : ZMod p) ^ 3 = 1 := by
      rw [← MulChar.pow_apply' χ₃ three_ne_zero, hχ₃_cube, MulChar.one_apply_coe]
    have hχ_u : χ₃ u = χ₃ (g : ZMod p) ^ r := by
      rw [hu_eq, map_mul, map_pow, map_pow, hχ_gq, one_mul]
    rw [hχ_u] at h1
    interval_cases r
    · exact ⟨((g ^ q : (ZMod p)ˣ) : ZMod p), by simpa [pow_zero, mul_one] using hu_eq.symm⟩
    · exact (hg_ne_one (by simpa using h1)).elim
    · exfalso
      apply hg_ne_one
      calc χ₃ (g : ZMod p) = χ₃ (g : ZMod p) * 1 := (mul_one _).symm
        _ = χ₃ (g : ZMod p) * χ₃ (g : ZMod p) ^ 2 := by rw [h1]
        _ = χ₃ (g : ZMod p) ^ 3 := by ring
        _ = 1 := hg_cube

private lemma card_cube_roots_eq_one_add_mulChar {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {χ₃ : MulChar (ZMod p) ℂ} (hord : orderOf χ₃ = 3) (u : ZMod p) :
    (((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u)).card : ℕ) : ℂ) =
      1 + χ₃ u + (χ₃ ^ 2) u := by
  have hχ₃_cube : χ₃ ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  by_cases hu : u = 0
  · subst hu
    have hzero : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 0) = {0} := by
      ext x
      simp [pow_eq_zero_iff]
    rw [hzero, Finset.card_singleton, Nat.cast_one, χ₃.map_zero,
      MulChar.pow_apply' χ₃ two_ne_zero, χ₃.map_zero, zero_pow two_ne_zero, add_zero, add_zero]
  · by_cases hcub : IsCubicResidue u
    · have h1 : χ₃ u = 1 := (isCubicResidue_iff_apply_eq_one hord hu).mp hcub
      rw [card_cube_roots_zmod_of_isCubicResidue hp3 hu hcub, MulChar.pow_apply' χ₃ two_ne_zero,
        h1, one_pow]
      norm_num
    · have hempty : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun hx ↦ hcub ⟨x, hx⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero, MulChar.pow_apply' χ₃ two_ne_zero]
      have hne1 : χ₃ u ≠ 1 := mt (isCubicResidue_iff_apply_eq_one hord hu).mpr hcub
      obtain ⟨k, hk_lt, hk_eq⟩ :=
        MulChar.exists_apply_eq_pow hχ₃_cube isPrimitiveRoot_omega3 hu
      rw [hk_eq] at hne1 ⊢
      interval_cases k
      · exact (hne1 (pow_zero _)).elim
      · rw [pow_one, omega3_sq]
        ring
      · calc (0 : ℂ) = 1 + (-1 - omega3) + omega3 * 1 := by ring
          _ = 1 + omega3 ^ 2 + omega3 * omega3 ^ 3 := by rw [omega3_sq, omega3_cube]
          _ = 1 + omega3 ^ 2 + (omega3 ^ 2) ^ 2 := by ring

private lemma sum_quadraticChar_cube_add_eq_jacobiSum {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) {χ₃ : MulChar (ZMod p) ℂ} (hord : orderOf χ₃ = 3) {D : ZMod p}
    (hD : D ≠ 0) :
    ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) : ℤ) : ℂ) =
      quadCharComplex p D *
        (χ₃ D * jacobiSum χ₃ (quadCharComplex p) +
          star (χ₃ D * jacobiSum χ₃ (quadCharComplex p))) := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one hp.out hp3
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hχ₃_cube : χ₃ ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hχ₃_neg_one : χ₃ (-1) = 1 := by
    have h2 : χ₃ (-1) ^ 2 = 1 := by
      rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
    have h3 : χ₃ (-1) ^ 3 = 1 := by
      rw [← MulChar.pow_apply' χ₃ three_ne_zero, hχ₃_cube,
        MulChar.one_apply isUnit_one.neg]
    calc χ₃ (-1) = χ₃ (-1) * 1 := (mul_one _).symm
      _ = χ₃ (-1) * χ₃ (-1) ^ 2 := by rw [h2]
      _ = χ₃ (-1) ^ 3 := by ring
      _ = 1 := h3
  have hfib : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) : ℤ) : ℂ) =
      ∑ u : ZMod p, (1 + χ₃ u + (χ₃ ^ 2) u) * quadCharComplex p (u + D) := by
    have h1 : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) =
        ∑ u : ZMod p, ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = u)).card : ℤ) *
          quadraticChar (ZMod p) (u + D) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p ↦ x ^ 3)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [h1, Int.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast, card_cube_roots_eq_one_add_mulChar hp3 hord u,
      quadCharComplex_apply]
  have hexp : ∑ u : ZMod p, (1 + χ₃ u + (χ₃ ^ 2) u) * quadCharComplex p (u + D) =
      (∑ u : ZMod p, quadCharComplex p (u + D)) +
        (∑ u : ZMod p, χ₃ u * quadCharComplex p (u + D)) +
        ∑ u : ZMod p, (χ₃ ^ 2) u * quadCharComplex p (u + D) := by
    simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have hsum1 : ∑ u : ZMod p, quadCharComplex p (u + D) = 0 := by
    have hlin := sum_quadraticChar_linear hchar2 (one_ne_zero (α := ZMod p)) D
    simp_rw [one_mul] at hlin
    simp_rw [quadCharComplex_apply, ← Int.cast_sum, hlin, Int.cast_zero]
  have hsum2 : ∑ u : ZMod p, χ₃ u * quadCharComplex p (u + D) =
      quadCharComplex p D * (χ₃ D * jacobiSum χ₃ (quadCharComplex p)) := by
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (-D) (neg_ne_zero.mpr hD)
    rw [← Equiv.sum_comp e, jacobiSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [e, Equiv.mulLeft₀_apply]
    have hv1 : -D * v = D * (-1) * v := by ring
    have hv2 : -D * v + D = D * (1 - v) := by ring
    rw [hv2, hv1, map_mul, map_mul, hχ₃_neg_one, mul_one, map_mul]
    ring
  have hstar_χ₃ (u : ZMod p) : (χ₃ ^ 2) u = star (χ₃ u) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv', MulChar.pow_apply' χ₃ two_ne_zero]
    by_cases hu : u = 0
    · subst hu
      rw [χ₃.map_zero, inv_zero, zero_pow two_ne_zero]
    · have h3 : χ₃ u ^ 3 = 1 := by
        rw [← MulChar.pow_apply' χ₃ three_ne_zero, hχ₃_cube,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr hu)]
      have hne0 : χ₃ u ≠ 0 := fun h0 ↦ by simp [h0] at h3
      apply mul_left_cancel₀ hne0
      rw [mul_inv_cancel₀ hne0, ← pow_succ', h3]
  have hstar_χ₂ (w : ZMod p) : star (quadCharComplex p w) = quadCharComplex p w := by
    rw [quadCharComplex_apply, star_intCast]
  have hsum3 : ∑ u : ZMod p, (χ₃ ^ 2) u * quadCharComplex p (u + D) =
      star (quadCharComplex p D * (χ₃ D * jacobiSum χ₃ (quadCharComplex p))) := by
    rw [← hsum2, star_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [star_mul', ← hstar_χ₃ u, hstar_χ₂ (u + D)]
  rw [hfib, hexp, hsum1, zero_add, hsum2, hsum3, star_mul', hstar_χ₂ D, mul_add]

private lemma exists_jacobiSum_eisenstein {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {χ₃ : MulChar (ZMod p) ℂ} (hord : orderOf χ₃ = 3) :
    ∃ a₀ b₀ : ℤ,
      jacobiSum χ₃ (quadCharComplex p) = (a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3) ∧
      (p : ℤ) = a₀ ^ 2 + 3 * b₀ ^ 2 ∧
      a₀ % 3 = 2 ∧
      b₀ ≠ 0 := by
  let χ₂ := quadCharComplex p
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one hp.out hp3
  have hchar2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hχ₃_ne_one : χ₃ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hχ₃_cube : χ₃ ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hχ₂_ne_one : χ₂ ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hchar2
    intro h1
    have hv := DFunLike.congr_fun h1 (u : ZMod p)
    rw [quadCharComplex_apply, hu, MulChar.one_apply_coe] at hv
    norm_num at hv
  have hχ₂_sq : χ₂ ^ 2 = 1 := by
    ext x
    rw [sq, MulChar.mul_apply, MulChar.one_apply_coe, quadCharComplex_apply]
    have hsq1 : quadraticChar (ZMod p) (x : ZMod p) ^ 2 = 1 := quadraticChar_sq_one x.ne_zero
    have hcast : ((quadraticChar (ZMod p) (x : ZMod p) ^ 2 : ℤ) : ℂ) = 1 := by
      exact_mod_cast hsq1
    simpa [sq] using hcast
  have hχ₃₂_ne_one : χ₃ * χ₂ ≠ 1 := by
    intro hmul
    have hsq : (χ₃ * χ₂) ^ 2 = 1 := by rw [hmul, one_pow]
    rw [mul_pow, hχ₂_sq, mul_one] at hsq
    apply hχ₃_ne_one
    calc χ₃ = χ₃ * 1 := (mul_one _).symm
      _ = χ₃ * χ₃ ^ 2 := by rw [hsq]
      _ = χ₃ ^ 3 := (pow_succ' χ₃ 2).symm
      _ = 1 := hχ₃_cube
  let S : Finset (ZMod p) := Finset.univ \ {0, 1}
  have huniv : (Finset.univ : Finset (ZMod p)) = insert 0 (insert 1 S) := by
    ext x
    simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
      true_and, true_iff]
    tauto
  have hsum_S : ∑ x ∈ S, χ₃ x = -1 := by
    have htot : ∑ x : ZMod p, χ₃ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ₃_ne_one
    have h0_notMem : (0 : ZMod p) ∉ insert (1 : ZMod p) S := by
      simp [S, zero_ne_one]
    have h1_notMem : (1 : ZMod p) ∉ S := by simp [S]
    rw [huniv, Finset.sum_insert h0_notMem, Finset.sum_insert h1_notMem, χ₃.map_zero, χ₃.map_one,
      zero_add] at htot
    linear_combination htot
  let t : ZMod p → ℤ := fun x ↦ (quadraticChar (ZMod p) (1 - x) - 1) / 2
  have hJ_add_one : jacobiSum χ₃ χ₂ + 1 = 2 * ∑ x ∈ S, (t x : ℂ) * χ₃ x := by
    have h1 : jacobiSum χ₃ χ₂ + 1 = ∑ x ∈ S, χ₃ x * χ₂ (1 - x) - ∑ x ∈ S, χ₃ x := by
      rw [jacobiSum_eq_sum_sdiff χ₃ χ₂]
      change ∑ x ∈ S, χ₃ x * χ₂ (1 - x) + 1 = _
      linear_combination hsum_S
    rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x ≠ 1 := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hx.2.2
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    have ht_eq : quadraticChar (ZMod p) (1 - x) - 1 = 2 * t x := by
      dsimp [t]
      rcases quadraticChar_dichotomy h1x with h | h <;> omega
    have hcast : χ₂ (1 - x) - 1 = 2 * (t x : ℂ) := by
      rw [quadCharComplex_apply]
      exact_mod_cast ht_eq
    calc χ₃ x * χ₂ (1 - x) - χ₃ x = χ₃ x * (χ₂ (1 - x) - 1) := by ring
      _ = χ₃ x * (2 * (t x : ℂ)) := by rw [hcast]
      _ = 2 * ((t x : ℂ) * χ₃ x) := by ring
  have hex_sum : ∀ T : Finset (ZMod p), T ⊆ S →
      ∃ c₁ b₀ : ℤ, ∑ x ∈ T, (t x : ℂ) * χ₃ x = (c₁ : ℂ) + (b₀ : ℂ) * omega3 := by
    intro T
    refine Finset.induction_on T (fun _ ↦ ⟨0, 0, by simp⟩) fun x s hxs ih hsub ↦ ?_
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x s)
    have hsS : s ⊆ S := fun y hy ↦ hsub (Finset.mem_insert_of_mem hy)
    obtain ⟨c₂, b₂, hs_eq⟩ := ih hsS
    have hx0 : x ≠ 0 := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
      exact hxS.2.1
    obtain ⟨k, hk_lt, hk_eq⟩ :=
      MulChar.exists_apply_eq_pow hχ₃_cube isPrimitiveRoot_omega3 hx0
    obtain ⟨u₁, v₁, hx_eq⟩ : ∃ u₁ v₁ : ℤ, (t x : ℂ) * χ₃ x = (u₁ : ℂ) + (v₁ : ℂ) * omega3 := by
      rw [hk_eq]
      interval_cases k
      · exact ⟨t x, 0, by simp⟩
      · exact ⟨0, t x, by simp⟩
      · refine ⟨-t x, -t x, ?_⟩
        rw [omega3_sq]
        push_cast
        ring
    refine ⟨u₁ + c₂, v₁ + b₂, ?_⟩
    rw [Finset.sum_insert hxs, hx_eq, hs_eq]
    push_cast
    ring
  obtain ⟨c₁, b₀, hS_eq⟩ := hex_sum S (Finset.Subset.refl S)
  let a₀ : ℤ := 2 * c₁ - 1 - b₀
  have hJ_eq : jacobiSum χ₃ χ₂ = (a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3) := by
    have h2omega : 2 * omega3 = -1 + Complex.I * Real.sqrt 3 := by
      dsimp [omega3]
      ring
    calc jacobiSum χ₃ χ₂
        = 2 * ((c₁ : ℂ) + (b₀ : ℂ) * omega3) - 1 := by linear_combination hJ_add_one + 2 * hS_eq
      _ = 2 * (c₁ : ℂ) + (b₀ : ℂ) * (2 * omega3) - 1 := by ring
      _ = 2 * (c₁ : ℂ) + (b₀ : ℂ) * (-1 + Complex.I * Real.sqrt 3) - 1 := by rw [h2omega]
      _ = (a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3) := by
          dsimp [a₀]
          push_cast
          ring
  have hp_eq : (p : ℤ) = a₀ ^ 2 + 3 * b₀ ^ 2 := by
    have hnorm := MulChar.jacobiSum_mul_star hχ₃_ne_one hχ₂_ne_one hχ₃₂_ne_one
    rw [ZMod.card p, hJ_eq, star_int_add_mul_I_sqrt_three] at hnorm
    have hprod : ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3)) *
        ((a₀ : ℂ) - (b₀ : ℂ) * (Complex.I * Real.sqrt 3)) =
        ((a₀ ^ 2 + 3 * b₀ ^ 2 : ℤ) : ℂ) := by
      push_cast
      linear_combination -(b₀ : ℂ) ^ 2 * I_mul_sqrt_three_sq
    rw [hprod] at hnorm
    exact Int.cast_injective hnorm.symm
  have ha₀_mod : a₀ % 3 = 2 := by
    have hD1 := sum_quadraticChar_cube_add_eq_jacobiSum hp3 hord (one_ne_zero (α := ZMod p))
    change _ = χ₂ 1 * (χ₃ 1 * jacobiSum χ₃ χ₂ + star (χ₃ 1 * jacobiSum χ₃ χ₂)) at hD1
    rw [map_one, map_one, one_mul, one_mul, hJ_eq, star_int_add_mul_I_sqrt_three] at hD1
    have hsum_2a : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 1) = 2 * a₀ := by
      apply Int.cast_injective (α := ℂ)
      rw [hD1]
      push_cast
      ring
    have hmod := sum_quadraticChar_cube_add_one_mod_three hp3
    rw [hsum_2a] at hmod
    omega
  have hb₀_ne : b₀ ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow two_ne_zero, mul_zero, add_zero] at hp_eq
    have hp7z : (7 : ℤ) ≤ p := by exact_mod_cast hp7
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hdvd : (p : ℤ) ∣ a₀ * a₀ := ⟨1, by linear_combination -hp_eq⟩
    rcases hp_int.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    · rw [hk] at hp_eq
      have hk0 : k = 0 := by
        by_contra hkne
        have hk2 : 1 ≤ k ^ 2 := by
          have : 0 < k ^ 2 := sq_pos_of_ne_zero hkne
          omega
        have hp2k : (p : ℤ) = (p : ℤ) ^ 2 * k ^ 2 := by linear_combination hp_eq
        nlinarith
      rw [hk0, mul_zero, zero_pow two_ne_zero] at hp_eq
      omega
  exact ⟨a₀, b₀, hJ_eq, hp_eq, ha₀_mod, hb₀_ne⟩

/-- Existence of the normalized Eisenstein norm decomposition $p = a^2 + 3 b^2$: for every prime
$p \equiv 1 \pmod{3}$, there exist integers $a, b \in \mathbb{Z}$ such that
$a \equiv 2 \pmod{3}$, $b > 0$, and $p = a^2 + 3 b^2$. -/
theorem exists_sq_add_three_mul_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, a % 3 = 2 ∧ 0 < b ∧ (p : ℤ) = a ^ 2 + 3 * b ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card p]
    omega
  obtain ⟨χ₃, hord⟩ := MulChar.exists_mulChar_orderOf (ZMod p) h3dvd isPrimitiveRoot_omega3
  obtain ⟨a₀, b₀, _, hp_eq, ha₀_mod, hb₀_ne⟩ := exists_jacobiSum_eisenstein hp3 hord
  refine ⟨a₀, |b₀|, ha₀_mod, abs_pos.mpr hb₀_ne, ?_⟩
  rw [sq_abs, hp_eq]

/-- Unique existence (`∃!`) of the normalized Eisenstein norm decomposition $p = a^2 + 3 b^2$
($a \equiv 2 \pmod{3}$, $b > 0$) for every prime $p \equiv 1 \pmod{3}$. -/
theorem existsUnique_sq_add_three_mul_sq {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃! ab : ℤ × ℤ, ab.1 % 3 = 2 ∧ 0 < ab.2 ∧ (p : ℤ) = ab.1 ^ 2 + 3 * ab.2 ^ 2 := by
  obtain ⟨a, b, ha, hb, hpab⟩ := exists_sq_add_three_mul_sq hp hp3
  refine ⟨⟨a, b⟩, ⟨ha, hb, hpab⟩, fun ⟨a', b'⟩ ⟨ha', hb', hpab'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_of_sq_add_three_mul_sq hp ha' ha hb' hb hpab' hpab
  rfl

private lemma sum_quadraticChar_cube_add_branches {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b) (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2)
    {D : ZMod p} (hD : D ≠ 0) :
    (IsSexticResidue D →
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = 2 * a) ∧
    (IsCubicResidue D ∧ ¬ IsSquare D →
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = -2 * a) ∧
    (IsSquare D ∧ ¬ IsCubicResidue D →
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = -a + 3 * b ∨
        ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = -a - 3 * b) ∧
    (¬ IsSquare D ∧ ¬ IsCubicResidue D →
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = a + 3 * b ∨
        ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) = a - 3 * b) := by
  have h3dvd : 3 ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card p]
    omega
  obtain ⟨χ₃, hord⟩ := MulChar.exists_mulChar_orderOf (ZMod p) h3dvd isPrimitiveRoot_omega3
  have hχ₃_cube : χ₃ ^ 3 = 1 := by rw [← hord, pow_orderOf_eq_one]
  obtain ⟨a₀, b₀, hJ_eq, hp_eq, ha₀_mod, hb₀_ne⟩ := exists_jacobiSum_eisenstein hp3 hord
  obtain ⟨ha_eq, hb_eq⟩ := eq_of_sq_add_three_mul_sq hp.out ha₀_mod ha (abs_pos.mpr hb₀_ne) hb
    (by rw [sq_abs]; exact hp_eq) hpab
  subst ha_eq
  have hsum_eq := sum_quadraticChar_cube_add_eq_jacobiSum hp3 hord hD
  rw [hJ_eq, quadCharComplex_apply] at hsum_eq
  have hstar_val (z : ℂ) :
      star (z * ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3))) =
        star z * ((a₀ : ℂ) - (b₀ : ℂ) * (Complex.I * Real.sqrt 3)) := by
    rw [star_mul', star_int_add_mul_I_sqrt_three]
  have hcub_eval (hcub : IsCubicResidue D) :
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) =
        quadraticChar (ZMod p) D * (2 * a₀) := by
    have h1 : χ₃ D = 1 := (isCubicResidue_iff_apply_eq_one hord hD).mp hcub
    apply Int.cast_injective (α := ℂ)
    rw [hsum_eq, h1, hstar_val 1, star_one, one_mul, one_mul]
    push_cast
    ring
  have hncub_eval (hncub : ¬ IsCubicResidue D) :
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) =
        quadraticChar (ZMod p) D * (-a₀ + 3 * b) ∨
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) =
        quadraticChar (ZMod p) D * (-a₀ - 3 * b) := by
    have hne1 : χ₃ D ≠ 1 := mt (isCubicResidue_iff_apply_eq_one hord hD).mpr hncub
    obtain ⟨k, hk_lt, hk_eq⟩ :=
      MulChar.exists_apply_eq_pow hχ₃_cube isPrimitiveRoot_omega3 hD
    have hb_sign : b₀ = b ∨ b₀ = -b := by
      rcases le_or_gt 0 b₀ with hnonneg | hneg
      · left; rw [← hb_eq, abs_of_nonneg hnonneg]
      · right; rw [← hb_eq, abs_of_neg hneg]; ring
    have htrace : χ₃ D * ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3)) +
          star (χ₃ D * ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3))) =
        ((-a₀ - 3 * b₀ : ℤ) : ℂ) ∨
        χ₃ D * ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3)) +
          star (χ₃ D * ((a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * Real.sqrt 3))) =
        ((-a₀ + 3 * b₀ : ℤ) : ℂ) := by
      rw [hstar_val (χ₃ D), hk_eq]
      interval_cases k
      · exact (hne1 (by simpa [pow_zero] using hk_eq)).elim
      · left
        rw [pow_one, star_omega3]
        dsimp [omega3]
        push_cast
        linear_combination (b₀ : ℂ) * I_mul_sqrt_three_sq
      · right
        have homega2 : omega3 ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
          rw [omega3_sq]; dsimp [omega3]; ring
        have hstar2 : star (omega3 ^ 2) = (-1 + Complex.I * Real.sqrt 3) / 2 := by
          rw [omega3_sq, star_sub, star_neg, star_one, star_omega3]
          ring
        rw [hstar2, homega2]
        push_cast
        linear_combination -(b₀ : ℂ) * I_mul_sqrt_three_sq
    rcases htrace with ht | ht <;> rcases hb_sign with rfl | rfl <;>
      solve
      | (right; apply Int.cast_injective (α := ℂ); rw [hsum_eq, ht]; push_cast; ring)
      | (left; apply Int.cast_injective (α := ℂ); rw [hsum_eq, ht]; push_cast; ring)
  refine ⟨fun hsex ↦ ?_, fun ⟨hcub, hnsq⟩ ↦ ?_, fun ⟨hsq, hncub⟩ ↦ ?_, fun ⟨hnsq, hncub⟩ ↦ ?_⟩
  · obtain ⟨hsq, hcub⟩ := (isSexticResidue_iff_isSquare_and_isCubicResidue D).mp hsex
    rw [hcub_eval hcub, (quadraticChar_one_iff_isSquare hD).mpr hsq, one_mul]
  · rw [hcub_eval hcub, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
    ring
  · rcases hncub_eval hncub with h | h
    · left; rw [h, (quadraticChar_one_iff_isSquare hD).mpr hsq, one_mul]
    · right; rw [h, (quadraticChar_one_iff_isSquare hD).mpr hsq, one_mul]
  · rcases hncub_eval hncub with h | h
    · right; rw [h, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; ring
    · left; rw [h, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; ring

private lemma card_mordellCurve_zmod_eq_add_sum {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {D : ZMod p} (hD : D ≠ 0) :
    (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) =
      (p : ℤ) + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + D) := by
  have hp7 : 7 ≤ p := seven_le_of_prime_of_mod_three_eq_one hp.out hp3
  have hchar2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hchar3 : ringChar (ZMod p) ≠ 3 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [card_mordellCurve_points_eq_sum_quadraticChar hchar2 hchar3 hD, ZMod.card p]

/-- Gauss's Mordell curve theorem, sextic-residue branch: for a prime $p \equiv 1 \pmod{3}$ with
$p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, $b > 0$, if $D \neq 0$ is a sextic residue in
$\mathbb{Z}/p\mathbb{Z}$, then $\#E(\mathbb{F}_p) = p + 1 + 2 a$. -/
theorem card_mordellCurve_points_of_isSexticResidue {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b) (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2)
    {D : ZMod p} (hD : D ≠ 0) (hsex : IsSexticResidue D) :
    (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + 2 * a := by
  rw [card_mordellCurve_zmod_eq_add_sum hp3 hD,
    (sum_quadraticChar_cube_add_branches hp3 ha hb hpab hD).1 hsex]

/-- Gauss's Mordell curve theorem, cubic non-quadratic branch: for a prime $p \equiv 1 \pmod{3}$
with $p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, $b > 0$, if $D \neq 0$ is a cubic residue but not a
square in $\mathbb{Z}/p\mathbb{Z}$, then $\#E(\mathbb{F}_p) = p + 1 - 2 a$. -/
theorem card_mordellCurve_points_of_isCubicResidue_of_not_isSquare {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) {D : ZMod p} (hD : D ≠ 0) (hcub : IsCubicResidue D)
    (hnsq : ¬ IsSquare D) :
    (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - 2 * a := by
  rw [card_mordellCurve_zmod_eq_add_sum hp3 hD,
    (sum_quadraticChar_cube_add_branches hp3 ha hb hpab hD).2.1 ⟨hcub, hnsq⟩]
  ring

/-- Gauss's Mordell curve theorem, quadratic non-cubic branch: for a prime $p \equiv 1 \pmod{3}$
with $p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, $b > 0$, if $D \neq 0$ is a square but not a cubic
residue in $\mathbb{Z}/p\mathbb{Z}$, then $\#E(\mathbb{F}_p) = p + 1 - a \pm 3 b$. -/
theorem card_mordellCurve_points_of_isSquare_of_not_isCubicResidue {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) {D : ZMod p} (hD : D ≠ 0) (hsq : IsSquare D)
    (hncub : ¬ IsCubicResidue D) :
    (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - a + 3 * b ∨
      (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - a - 3 * b := by
  rw [card_mordellCurve_zmod_eq_add_sum hp3 hD]
  rcases (sum_quadraticChar_cube_add_branches hp3 ha hb hpab hD).2.2.1 ⟨hsq, hncub⟩ with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

/-- Gauss's Mordell curve theorem, neither-quadratic-nor-cubic branch: for a prime
$p \equiv 1 \pmod{3}$ with $p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, $b > 0$, if $D \neq 0$ is
neither a square nor a cubic residue in $\mathbb{Z}/p\mathbb{Z}$, then
$\#E(\mathbb{F}_p) = p + 1 + a \pm 3 b$. -/
theorem card_mordellCurve_points_of_not_isSquare_of_not_isCubicResidue {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) {D : ZMod p} (hD : D ≠ 0) (hnsq : ¬ IsSquare D)
    (hncub : ¬ IsCubicResidue D) :
    (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + a + 3 * b ∨
      (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + a - 3 * b := by
  rw [card_mordellCurve_zmod_eq_add_sum hp3 hD]
  rcases (sum_quadraticChar_cube_add_branches hp3 ha hb hpab hD).2.2.2 ⟨hnsq, hncub⟩ with h | h
  · left; rw [h]; ring
  · right; rw [h]; ring

/-- All four residue branches of Gauss's theorem for the Mordell elliptic curve $y^2 = x^3 + D$
over $\mathbb{Z}/p\mathbb{Z}$ when $p \equiv 1 \pmod{3}$ and $p = a^2 + 3 b^2$ with
$a \equiv 2 \pmod{3}$ and $b > 0$. -/
theorem card_mordellCurve_points_of_mod_three_eq_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b) (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2)
    {D : ZMod p} (hD : D ≠ 0) :
    (IsSexticResidue D →
      (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + 2 * a) ∧
    (IsCubicResidue D ∧ ¬ IsSquare D →
      (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - 2 * a) ∧
    (IsSquare D ∧ ¬ IsCubicResidue D →
      (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - a + 3 * b ∨
        (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - a - 3 * b) ∧
    (¬ IsSquare D ∧ ¬ IsCubicResidue D →
      (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + a + 3 * b ∨
        (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + a - 3 * b) :=
  ⟨card_mordellCurve_points_of_isSexticResidue hp3 ha hb hpab hD,
    fun ⟨hcub, hnsq⟩ ↦
      card_mordellCurve_points_of_isCubicResidue_of_not_isSquare hp3 ha hb hpab hD hcub hnsq,
    fun ⟨hsq, hncub⟩ ↦
      card_mordellCurve_points_of_isSquare_of_not_isCubicResidue hp3 ha hb hpab hD hsq hncub,
    fun ⟨hnsq, hncub⟩ ↦
      card_mordellCurve_points_of_not_isSquare_of_not_isCubicResidue hp3 ha hb hpab hD hnsq hncub⟩

/-- Unified statement of Gauss's point-count theorem for the Mordell elliptic curve
$E(\mathbb{F}_p) : y^2 = x^3 + D$ ($p \notin \{2, 3\}$, $D \neq 0$), establishing the exhaustive
dichotomy between the split Eisenstein regime $p \equiv 1 \pmod{3}$ ($p = a^2 + 3 b^2$,
$a \equiv 2 \pmod{3}$, $b > 0$) and the supersingular regime $p \equiv 2 \pmod{3}$
($\#E(\mathbb{F}_p) = p + 1$). -/
theorem card_mordellCurve_points {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    {D : ZMod p} (hD : D ≠ 0) :
    (p % 3 = 1 ∧
      ∃ a b : ℤ, a % 3 = 2 ∧ 0 < b ∧ (p : ℤ) = a ^ 2 + 3 * b ^ 2 ∧
        (IsSexticResidue D →
          (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + 2 * a) ∧
        (IsCubicResidue D ∧ ¬ IsSquare D →
          (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - 2 * a) ∧
        (IsSquare D ∧ ¬ IsCubicResidue D →
          (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 - a + 3 * b ∨
            (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) =
              (p : ℤ) + 1 - a - 3 * b) ∧
        (¬ IsSquare D ∧ ¬ IsCubicResidue D →
          (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) = (p : ℤ) + 1 + a + 3 * b ∨
            (Nat.card (mordellCurve (ZMod p) D).toAffine.Point : ℤ) =
              (p : ℤ) + 1 + a - 3 * b)) ∨
    (p % 3 = 2 ∧ Nat.card (mordellCurve (ZMod p) D).toAffine.Point = p + 1) := by
  have hmod0 : p % 3 ≠ 0 := by
    intro hm0
    rcases (Nat.dvd_prime hp.out).mp (Nat.dvd_of_mod_eq_zero hm0) with h1 | h3
    · exact absurd h1 (by decide)
    · exact hp3 h3.symm
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hm1 | hm2
  · left
    obtain ⟨a, b, ha, hb, hpab⟩ := exists_sq_add_three_mul_sq hp.out hm1
    exact ⟨hm1, a, b, ha, hb, hpab, card_mordellCurve_points_of_mod_three_eq_one hm1 ha hb hpab hD⟩
  · exact Or.inr ⟨hm2, card_mordellCurve_points_of_mod_three_eq_two hp2 hm2 hD⟩

/-- Complete cubic character sum $\sum_{c \in \mathbb{Z}/p\mathbb{Z}} \chi(c^3 + 1) = 2 a$ for a
prime $p \equiv 1 \pmod{3}$ with $p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, $b > 0$. -/
theorem sum_quadraticChar_cube_add_one_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    ∑ c : ZMod p, quadraticChar (ZMod p) (c ^ 3 + 1) = 2 * a :=
  (sum_quadraticChar_cube_add_branches hp3 ha hb hpab (one_ne_zero (α := ZMod p))).1
    ⟨1, one_pow 6⟩

/-- Punctured cubic character-sum corollary for a prime $p \equiv 1 \pmod{3}$ with
$p = a^2 + 3 b^2$, $a \equiv 2 \pmod{3}$, and $b > 0$:
$\sum_{c \neq 0} \chi(c^3 + 1) = 2 a - 1$. -/
theorem sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_one {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {a b : ℤ} (ha : a % 3 = 2) (hb : 0 < b)
    (hpab : (p : ℤ) = a ^ 2 + 3 * b ^ 2) :
    ∑ c ∈ Finset.univ.erase (0 : ZMod p), quadraticChar (ZMod p) (c ^ 3 + 1) = 2 * a - 1 := by
  have htot := sum_quadraticChar_cube_add_one_of_mod_three_eq_one hp3 ha hb hpab
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at htot
  simp only [zero_pow three_ne_zero, zero_add, MulChar.map_one] at htot
  omega

end ModThreeEqOne

/-! ### 6. Concrete verification witnesses at $p = 5$ and $p = 7$ -/

section VerificationExamples

/-- Concrete supersingular verification at $p = 5$ ($5 \equiv 2 \pmod{3}$): for $D = 1$,
$\#E(\mathbb{F}_5) = 6$ and $\sum_{c \neq 0} \chi(c^3 + 1) = -1$. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    Nat.card (mordellCurve (ZMod 5) 1).toAffine.Point = 6 ∧
      ∑ c ∈ Finset.univ.erase (0 : ZMod 5), quadraticChar (ZMod 5) (c ^ 3 + 1) = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨card_mordellCurve_points_of_mod_three_eq_two (by decide) (by decide) one_ne_zero,
    sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_two (by decide) (by decide)⟩

/-- Concrete split-prime verification at $p = 7$ ($7 = 2^2 + 3 \cdot 1^2$, $a = 2$, $b = 1$),
testing all four cosets $D \in \{1, 6, 2, 3\}$ of sextic/cubic/quadratic residues together with
the punctured cubic character sum $\sum_{c \neq 0} \chi(c^3 + 1) = 3$. -/
example :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    (Nat.card (mordellCurve (ZMod 7) 1).toAffine.Point : ℤ) = 12 ∧
      (Nat.card (mordellCurve (ZMod 7) 6).toAffine.Point : ℤ) = 4 ∧
      ((Nat.card (mordellCurve (ZMod 7) 2).toAffine.Point : ℤ) = 9 ∨
        (Nat.card (mordellCurve (ZMod 7) 2).toAffine.Point : ℤ) = 3) ∧
      ((Nat.card (mordellCurve (ZMod 7) 3).toAffine.Point : ℤ) = 13 ∨
        (Nat.card (mordellCurve (ZMod 7) 3).toAffine.Point : ℤ) = 7) ∧
      ∑ c ∈ Finset.univ.erase (0 : ZMod 7), quadraticChar (ZMod 7) (c ^ 3 + 1) = 3 := by
  have hp3 : (7 : ℕ) % 3 = 1 := by decide
  have ha : (2 : ℤ) % 3 = 2 := by decide
  have hb : (0 : ℤ) < 1 := by decide
  have hpab : ((7 : ℕ) : ℤ) = (2 : ℤ) ^ 2 + 3 * (1 : ℤ) ^ 2 := by decide
  have hsex1 : IsSexticResidue (1 : ZMod 7) := ⟨1, by decide⟩
  have hcub6 : IsCubicResidue (6 : ZMod 7) := ⟨6, by decide⟩
  have hnsq6 : ¬ IsSquare (6 : ZMod 7) := by decide
  have hsq2 : IsSquare (2 : ZMod 7) := ⟨3, by decide⟩
  have hncub2 : ¬ IsCubicResidue (2 : ZMod 7) := by
    rw [isCubicResidue_iff]
    decide
  have hnsq3 : ¬ IsSquare (3 : ZMod 7) := by decide
  have hncub3 : ¬ IsCubicResidue (3 : ZMod 7) := by
    rw [isCubicResidue_iff]
    decide
  have h1ne : (1 : ZMod 7) ≠ 0 := by decide
  have h6ne : (6 : ZMod 7) ≠ 0 := by decide
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have h3ne : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using card_mordellCurve_points_of_isSexticResidue hp3 ha hb hpab h1ne hsex1
  · simpa using
      card_mordellCurve_points_of_isCubicResidue_of_not_isSquare hp3 ha hb hpab h6ne hcub6 hnsq6
  · simpa using
      card_mordellCurve_points_of_isSquare_of_not_isCubicResidue hp3 ha hb hpab h2ne hsq2 hncub2
  · simpa using card_mordellCurve_points_of_not_isSquare_of_not_isCubicResidue hp3 ha hb hpab h3ne
      hnsq3 hncub3
  · simpa using sum_erase_zero_quadraticChar_cube_add_one_of_mod_three_eq_one hp3 ha hb hpab

end VerificationExamples

end Papers.arxiv_2201_06232
