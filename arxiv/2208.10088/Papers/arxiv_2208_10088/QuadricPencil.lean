module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10088.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scaling Invariance, Universal Quadric-Pencil Identity, and Seed Certificates

This module proves scaling invariance of infinitely many primitive integer solutions under
$n \mapsto n^3$ and $n \mapsto n c^4$, establishes the universal quadric-pencil identity for
$z^4 + w^4 - (a^2 + b^2)(x^4 + y^4)$, derives elliptic-curve Nagell–Lutz infinitude criteria
from rational seeds (Section 6, line 349), and certifies infinitude for $n = 2$ (Section 1,
line 16; Table 4, line 370) and $n = 8 = 2^3$ (Section 7, line 422; Table 4, line 371).

## Main declarations

- `Papers.arxiv_2208_10088.HasInfinitelyManySolutions.cube`,
  `Papers.arxiv_2208_10088.HasInfinitelyManySolutions.mul_pow_four`:
  preservation of infinitely many primitive solutions under $n \mapsto n^3$ and $n \mapsto n c^4$.
- `Papers.arxiv_2208_10088.quadric_pencil_identity`:
  universal quadric-pencil factorization for $z^4 + w^4 - (a^2 + b^2)(x^4 + y^4)$.
- `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_of_rat_seed_infinite_weierstrass`,
  `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_of_seed_two`,
  `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_of_seed_three`:
  elliptic-curve and Nagell–Lutz infinitude criteria from a rational seed.
- `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_two`,
  `Papers.arxiv_2208_10088.hasInfinitelyManySolutions_eight`:
  infinitude of primitive integer solutions for $n = 2$ and $n = 8$.

## Source correspondence

* Section 1 (`main.tex`, line 16) and Table 4 (lines 370–371):
  infinitude for $n = 2$ (`hasInfinitelyManySolutions_two`) and $n = 8$
  (`hasInfinitelyManySolutions_eight`).
* Section 6 (`main.tex`, line 349):
  elliptic-curve seed infinitude criteria used across Table 4.
* Section 7 (`main.tex`, lines 422–425):
  scaling preservation under $n \mapsto n^3$ (`HasInfinitelyManySolutions.cube`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-! ### Scaling invariance under $n \mapsto n^3$ and $n \mapsto n c^4$ -/

private lemma nat_cross_swap {x y x₀ y₀ : ℕ} (h : x * y₀ = x₀ * y) : y * x₀ = y₀ * x :=
  (mul_comm y x₀).trans (h.symm.trans (mul_comm x y₀))

private lemma natAbs_eq_of_primitive_cross {a b c d a₀ b₀ c₀ d₀ : ℕ}
    (hprim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1)
    (hprim₀ : Nat.gcd (Nat.gcd a₀ b₀) (Nat.gcd c₀ d₀) = 1)
    (hab : a * b₀ = a₀ * b) (hac : a * c₀ = a₀ * c) (had : a * d₀ = a₀ * d)
    (hbc : b * c₀ = b₀ * c) (hbd : b * d₀ = b₀ * d) (hcd : c * d₀ = c₀ * d) :
    a = a₀ ∧ b = b₀ ∧ c = c₀ ∧ d = d₀ := by
  have hdvd : ∀ x y z w x₀ y₀ z₀ w₀ : ℕ,
      Nat.gcd (Nat.gcd x y) (Nat.gcd z w) = 1 →
      x * y₀ = x₀ * y → x * z₀ = x₀ * z → x * w₀ = x₀ * w → x ∣ x₀ := by
    intro x y z w x₀ y₀ z₀ w₀ hp hxy hxz hxw
    have h1 : x ∣ x₀ * x := ⟨x₀, mul_comm x₀ x⟩
    have h2 : x ∣ x₀ * y := hxy ▸ ⟨y₀, rfl⟩
    have h3 : x ∣ x₀ * z := hxz ▸ ⟨z₀, rfl⟩
    have h4 : x ∣ x₀ * w := hxw ▸ ⟨w₀, rfl⟩
    have hg := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) (Nat.dvd_gcd h3 h4)
    rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, hp, mul_one] at hg
  have ha : a = a₀ := Nat.dvd_antisymm
    (hdvd a b c d a₀ b₀ c₀ d₀ hprim hab hac had)
    (hdvd a₀ b₀ c₀ d₀ a b c d hprim₀ hab.symm hac.symm had.symm)
  have hb : b = b₀ := Nat.dvd_antisymm
    (hdvd b a c d b₀ a₀ c₀ d₀ (by rwa [Nat.gcd_comm b a]) (nat_cross_swap hab) hbc hbd)
    (hdvd b₀ a₀ c₀ d₀ b a c d (by rwa [Nat.gcd_comm b₀ a₀])
      (nat_cross_swap hab.symm) hbc.symm hbd.symm)
  have hc : c = c₀ := Nat.dvd_antisymm
    (hdvd c d a b c₀ d₀ a₀ b₀ (by rwa [Nat.gcd_comm (Nat.gcd c d)])
      hcd (nat_cross_swap hac) (nat_cross_swap hbc))
    (hdvd c₀ d₀ a₀ b₀ c d a b (by rwa [Nat.gcd_comm (Nat.gcd c₀ d₀)])
      hcd.symm (nat_cross_swap hac.symm) (nat_cross_swap hbc.symm))
  have hd : d = d₀ := Nat.dvd_antisymm
    (hdvd d c a b d₀ c₀ a₀ b₀
      (by rwa [Nat.gcd_comm (Nat.gcd d c), Nat.gcd_comm d c])
      (nat_cross_swap hcd) (nat_cross_swap had) (nat_cross_swap hbd))
    (hdvd d₀ c₀ a₀ b₀ d c a b
      (by rwa [Nat.gcd_comm (Nat.gcd d₀ c₀), Nat.gcd_comm d₀ c₀])
      (nat_cross_swap hcd.symm) (nat_cross_swap had.symm) (nat_cross_swap hbd.symm))
  exact ⟨ha, hb, hc, hd⟩

private lemma primitive_pair_ne_zero {m : ℤ} (hm : m ≠ 0) {q : ℤ × ℤ × ℤ × ℤ}
    (hq : IsPrimitiveFourthPowerSol m q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (q.1 ≠ 0 ∨ q.2.1 ≠ 0) ∧ (q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0) := by
  rw [isPrimitiveFourthPowerSol_iff] at hq
  have h12 : q.1 ≠ 0 ∨ q.2.1 ≠ 0 := by
    by_contra h12
    rw [not_or, not_ne_iff, not_ne_iff] at h12
    obtain ⟨hq1, hq2⟩ := h12
    have heq := hq.1
    rw [isFourthPowerSumEq_iff, hq1, hq2] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at heq
    have h34 : 0 ≤ q.2.2.1 ^ 4 := by positivity
    have h44 : 0 ≤ q.2.2.2 ^ 4 := by positivity
    rcases hq.2.1 with h | h | h | h
    · exact h hq1
    · exact h hq2
    · exact h ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
    · exact h ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
  have h34 : q.2.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0 := by
    by_contra h34
    rw [not_or, not_ne_iff, not_ne_iff] at h34
    obtain ⟨hq3, hq4⟩ := h34
    have heq := hq.1
    rw [isFourthPowerSumEq_iff, hq3, hq4] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq
    have hxy0 : q.1 ^ 4 + q.2.1 ^ 4 = 0 := (mul_eq_zero.mp heq).resolve_left hm
    have h14 : 0 ≤ q.1 ^ 4 := by positivity
    have h24 : 0 ≤ q.2.1 ^ 4 := by positivity
    rcases h12 with h | h
    · exact h ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
    · exact h ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
  exact ⟨h12, h34⟩

private lemma cross_of_common_ratio {a b c d x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (h1 : x * b = y * a) (h2 : x * d = y * c) : a * d = c * b := by
  rcases hxy with hx | hy
  · apply mul_left_cancel₀ hx
    calc
      x * (a * d) = a * (x * d) := by ring1
      _ = a * (y * c) := by rw [h2]
      _ = c * (y * a) := by ring1
      _ = c * (x * b) := by rw [h1]
      _ = x * (c * b) := by ring1
  · apply mul_left_cancel₀ hy
    calc
      y * (a * d) = (y * a) * d := by ring1
      _ = (x * b) * d := by rw [h1]
      _ = (x * d) * b := by ring1
      _ = (y * c) * b := by rw [h2]
      _ = y * (c * b) := by ring1

private lemma finite_of_primitive_cross_fiber {n : ℤ} (hn : n ≠ 0) (p₀ : ℤ × ℤ × ℤ × ℤ)
    (hp₀ : IsPrimitiveFourthPowerSol n p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2) :
    {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      p.1 * p₀.2.1 = p₀.1 * p.2.1 ∧ p.2.2.1 * p₀.2.2.2 = p₀.2.2.1 * p.2.2.2}.Finite := by
  let S16 : Set (ℤ × ℤ × ℤ × ℤ) :=
    {p | (p.1 = p₀.1 ∨ p.1 = -p₀.1) ∧ (p.2.1 = p₀.2.1 ∨ p.2.1 = -p₀.2.1) ∧
      (p.2.2.1 = p₀.2.2.1 ∨ p.2.2.1 = -p₀.2.2.1) ∧
      (p.2.2.2 = p₀.2.2.2 ∨ p.2.2.2 = -p₀.2.2.2)}
  have hS16_fin : S16.Finite := by
    let L16 : List (ℤ × ℤ × ℤ × ℤ) :=
      [p₀.1, -p₀.1].flatMap fun a ↦
      [p₀.2.1, -p₀.2.1].flatMap fun b ↦
      [p₀.2.2.1, -p₀.2.2.1].flatMap fun c ↦
      [p₀.2.2.2, -p₀.2.2.2].map fun d ↦ (a, b, c, d)
    have hlist : S16 ⊆ ↑L16.toFinset := by
      rintro ⟨a, b, c, d⟩ ⟨ha, hb, hc, hd⟩
      dsimp only [L16]
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map]
      exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    exact (Finset.finite_toSet _).subset hlist
  refine hS16_fin.subset ?_
  rintro p ⟨hp, hxy_cross, hzw_cross⟩
  rw [isPrimitiveFourthPowerSol_iff] at hp hp₀
  have heq := hp.1
  have heq₀ := hp₀.1
  rw [isFourthPowerSumEq_iff] at heq heq₀
  have hxy_ne : p.1 ^ 4 + p.2.1 ^ 4 ≠ 0 := by
    intro h0
    have heq' := heq
    rw [h0, mul_zero] at heq'
    have hx4 : 0 ≤ p.1 ^ 4 := by positivity
    have hy4 : 0 ≤ p.2.1 ^ 4 := by positivity
    have hz4 : 0 ≤ p.2.2.1 ^ 4 := by positivity
    have hw4 : 0 ≤ p.2.2.2 ^ 4 := by positivity
    rcases hp.2.1 with h1 | h2 | h3 | h4
    · exact h1 ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
    · exact h2 ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
    · exact h3 ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
    · exact h4 ((pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp (by linarith))
  have hcross4 : ∀ u u' u₀ u₀' v v' v₀ v₀' : ℤ,
      n * (u ^ 4 + u' ^ 4) = v ^ 4 + v' ^ 4 →
      n * (u₀ ^ 4 + u₀' ^ 4) = v₀ ^ 4 + v₀' ^ 4 →
      u * u₀' = u₀ * u' →
      v * v₀' = v₀ * v' →
      u ^ 4 + u' ^ 4 ≠ 0 →
      u.natAbs * v₀.natAbs = u₀.natAbs * v.natAbs := by
    intro u u' u₀ u₀' v v' v₀ v₀' he he₀ hu hv hne_u
    have htot : n * ((u ^ 4 + u' ^ 4) * ((u * v₀) ^ 4 - (u₀ * v) ^ 4)) =
        (n * (u ^ 4 + u' ^ 4) - (v ^ 4 + v' ^ 4)) * (u * v₀) ^ 4 -
        u ^ 4 * v ^ 4 * (n * (u₀ ^ 4 + u₀' ^ 4) - (v₀ ^ 4 + v₀' ^ 4)) -
        u ^ 4 * ((v * v₀') ^ 4 - (v₀ * v') ^ 4) +
        n * v ^ 4 * ((u * u₀') ^ 4 - (u₀ * u') ^ 4) := by ring1
    simp only [he, he₀, hu, hv, sub_self, mul_zero, zero_mul, add_zero] at htot
    have hdiff : (u * v₀) ^ 4 - (u₀ * v) ^ 4 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp htot).resolve_left hn)).resolve_left hne_u
    have hpow4 : (u * v₀) ^ 4 = (u₀ * v) ^ 4 := sub_eq_zero.mp hdiff
    have habs4 : (u * v₀).natAbs ^ 4 = (u₀ * v).natAbs ^ 4 := by
      have h := congrArg Int.natAbs hpow4
      simpa [Int.natAbs_pow] using h
    have habs := Nat.pow_left_injective (by norm_num : 4 ≠ 0) habs4
    simpa [Int.natAbs_mul] using habs
  have hab : p.1.natAbs * p₀.2.1.natAbs = p₀.1.natAbs * p.2.1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hxy_cross
  have hcd : p.2.2.1.natAbs * p₀.2.2.2.natAbs = p₀.2.2.1.natAbs * p.2.2.2.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hzw_cross
  have hac : p.1.natAbs * p₀.2.2.1.natAbs = p₀.1.natAbs * p.2.2.1.natAbs :=
    hcross4 p.1 p.2.1 p₀.1 p₀.2.1 p.2.2.1 p.2.2.2 p₀.2.2.1 p₀.2.2.2
      heq heq₀ hxy_cross hzw_cross hxy_ne
  have had : p.1.natAbs * p₀.2.2.2.natAbs = p₀.1.natAbs * p.2.2.2.natAbs :=
    hcross4 p.1 p.2.1 p₀.1 p₀.2.1 p.2.2.2 p.2.2.1 p₀.2.2.2 p₀.2.2.1
      (by linear_combination heq) (by linear_combination heq₀)
      hxy_cross (by linear_combination -hzw_cross) hxy_ne
  have hbc : p.2.1.natAbs * p₀.2.2.1.natAbs = p₀.2.1.natAbs * p.2.2.1.natAbs :=
    hcross4 p.2.1 p.1 p₀.2.1 p₀.1 p.2.2.1 p.2.2.2 p₀.2.2.1 p₀.2.2.2
      (by linear_combination heq) (by linear_combination heq₀)
      (by linear_combination -hxy_cross) hzw_cross
      (by intro h0; apply hxy_ne; linear_combination h0)
  have hbd : p.2.1.natAbs * p₀.2.2.2.natAbs = p₀.2.1.natAbs * p.2.2.2.natAbs :=
    hcross4 p.2.1 p.1 p₀.2.1 p₀.1 p.2.2.2 p.2.2.1 p₀.2.2.2 p₀.2.2.1
      (by linear_combination heq) (by linear_combination heq₀)
      (by linear_combination -hxy_cross) (by linear_combination -hzw_cross)
      (by intro h0; apply hxy_ne; linear_combination h0)
  obtain ⟨ha, hb, hc, hd⟩ := natAbs_eq_of_primitive_cross
    hp.2.2 hp₀.2.2 hab hac had hbc hbd hcd
  exact ⟨Int.natAbs_eq_natAbs_iff.mp ha, Int.natAbs_eq_natAbs_iff.mp hb,
    Int.natAbs_eq_natAbs_iff.mp hc, Int.natAbs_eq_natAbs_iff.mp hd⟩

/-- If $n \neq 0$ and $n(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive integer solutions,
then $n^3(x^4 + y^4) = z^4 + w^4$ also has infinitely many primitive integer solutions. -/
theorem HasInfinitelyManySolutions.cube {n : ℤ} (hn : n ≠ 0)
    (h : HasInfinitelyManySolutions n) : HasInfinitelyManySolutions (n ^ 3) := by
  rw [hasInfinitelyManySolutions_def] at h ⊢
  let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦
    clearRationalQuad ((p.2.2.1 : ℚ), (p.2.2.2 : ℚ), (n * p.1 : ℚ), (n * p.2.1 : ℚ))
  have hstep : ∀ p : ℤ × ℤ × ℤ × ℤ,
      IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2 →
      IsPrimitiveFourthPowerSol (n ^ 3) (f p).1 (f p).2.1 (f p).2.2.1 (f p).2.2.2 ∧
        (f p).1 * p.2.2.2 = (f p).2.1 * p.2.2.1 ∧
        (f p).2.2.1 * p.2.1 = (f p).2.2.2 * p.1 := by
    intro p hp
    rw [isPrimitiveFourthPowerSol_iff] at hp
    have hsc : IsRationalFourthPowerSumEq ((n ^ 3 : ℤ) : ℚ)
        (p.2.2.1 : ℚ) (p.2.2.2 : ℚ) (n * p.1 : ℚ) (n * p.2.1 : ℚ) := by
      have heq := isFourthPowerSumEq_cube_scaling hp.1
      rw [isFourthPowerSumEq_iff] at heq
      rw [isRationalFourthPowerSumEq_iff]
      exact_mod_cast heq
    have hne : (p.2.2.1 : ℚ) ≠ 0 ∨ (p.2.2.2 : ℚ) ≠ 0 ∨
        (n * p.1 : ℚ) ≠ 0 ∨ (n * p.2.1 : ℚ) ≠ 0 := by
      have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
      rcases hp.2.1 with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inr (Or.inl (mul_ne_zero hnq (Int.cast_ne_zero.mpr h1))))
      · exact Or.inr (Or.inr (Or.inr (mul_ne_zero hnq (Int.cast_ne_zero.mpr h2))))
      · exact Or.inl (Int.cast_ne_zero.mpr h3)
      · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr h4))
    obtain ⟨hprim, hcr1, hcr2⟩ := clearRationalQuad_spec
      (q := ((p.2.2.1 : ℚ), (p.2.2.2 : ℚ), (n * p.1 : ℚ), (n * p.2.1 : ℚ))) hsc hne
    have h1Z : (f p).1 * p.2.2.2 = (f p).2.1 * p.2.2.1 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      exact hcr1
    have h2Z : n * ((f p).2.2.1 * p.2.1) = n * ((f p).2.2.2 * p.1) := by
      have h2' : (f p).2.2.1 * (n * p.2.1) = (f p).2.2.2 * (n * p.1) := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        exact hcr2
      linear_combination h2'
    exact ⟨hprim, h1Z, mul_left_cancel₀ hn h2Z⟩
  have hmaps : Set.MapsTo f
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2}
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol (n ^ 3) p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    fun p hp ↦ (hstep p hp).1
  intro himg_fin
  apply h
  refine Set.Finite.of_finite_fibers f (himg_fin.subset hmaps.image_subset) ?_
  rintro q _
  by_cases hemp :
      ({p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2} ∩
        f ⁻¹' {q}).Nonempty
  · obtain ⟨p₀, hp₀, hfq₀⟩ := hemp
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hfq₀
    obtain ⟨hqprim, hcr0_zw, hcr0_xy⟩ := hstep p₀ hp₀
    rw [hfq₀] at hqprim hcr0_zw hcr0_xy
    obtain ⟨hq12, hq34⟩ := primitive_pair_ne_zero (pow_ne_zero 3 hn) hqprim
    refine (finite_of_primitive_cross_fiber hn p₀ hp₀).subset ?_
    rintro p ⟨hp, hfp⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hfp
    obtain ⟨_, hcr_zw, hcr_xy⟩ := hstep p hp
    rw [hfp] at hcr_zw hcr_xy
    exact ⟨hp, cross_of_common_ratio hq34 hcr_xy hcr0_xy,
      cross_of_common_ratio hq12 hcr_zw hcr0_zw⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp]
    exact Set.finite_empty

/-- If $n \neq 0$, $c \neq 0$, and $n(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive
integer solutions, then $(n c^4)(x^4 + y^4) = z^4 + w^4$ also has infinitely many primitive integer
solutions. -/
theorem HasInfinitelyManySolutions.mul_pow_four {n c : ℤ} (hn : n ≠ 0) (hc : c ≠ 0)
    (h : HasInfinitelyManySolutions n) : HasInfinitelyManySolutions (n * c ^ 4) := by
  rw [hasInfinitelyManySolutions_def] at h ⊢
  let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦
    clearRationalQuad ((p.1 : ℚ), (p.2.1 : ℚ), (c * p.2.2.1 : ℚ), (c * p.2.2.2 : ℚ))
  have hstep : ∀ p : ℤ × ℤ × ℤ × ℤ,
      IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2 →
      IsPrimitiveFourthPowerSol (n * c ^ 4) (f p).1 (f p).2.1 (f p).2.2.1 (f p).2.2.2 ∧
        (f p).1 * p.2.1 = (f p).2.1 * p.1 ∧
        (f p).2.2.1 * p.2.2.2 = (f p).2.2.2 * p.2.2.1 := by
    intro p hp
    rw [isPrimitiveFourthPowerSol_iff] at hp
    have hsc : IsRationalFourthPowerSumEq ((n * c ^ 4 : ℤ) : ℚ)
        (p.1 : ℚ) (p.2.1 : ℚ) (c * p.2.2.1 : ℚ) (c * p.2.2.2 : ℚ) := by
      have heq := hp.1
      rw [isFourthPowerSumEq_iff] at heq
      rw [isRationalFourthPowerSumEq_iff]
      have heq' : (n * c ^ 4) * (p.1 ^ 4 + p.2.1 ^ 4) =
          (c * p.2.2.1) ^ 4 + (c * p.2.2.2) ^ 4 := by
        calc
          (n * c ^ 4) * (p.1 ^ 4 + p.2.1 ^ 4)
            = c ^ 4 * (n * (p.1 ^ 4 + p.2.1 ^ 4)) := by ring1
          _ = c ^ 4 * (p.2.2.1 ^ 4 + p.2.2.2 ^ 4) := by rw [heq]
          _ = (c * p.2.2.1) ^ 4 + (c * p.2.2.2) ^ 4 := by ring1
      exact_mod_cast heq'
    have hne : (p.1 : ℚ) ≠ 0 ∨ (p.2.1 : ℚ) ≠ 0 ∨
        (c * p.2.2.1 : ℚ) ≠ 0 ∨ (c * p.2.2.2 : ℚ) ≠ 0 := by
      have hcq : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      rcases hp.2.1 with h1 | h2 | h3 | h4
      · exact Or.inl (Int.cast_ne_zero.mpr h1)
      · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr h2))
      · exact Or.inr (Or.inr (Or.inl (mul_ne_zero hcq (Int.cast_ne_zero.mpr h3))))
      · exact Or.inr (Or.inr (Or.inr (mul_ne_zero hcq (Int.cast_ne_zero.mpr h4))))
    obtain ⟨hprim, hcr1, hcr2⟩ := clearRationalQuad_spec
      (q := ((p.1 : ℚ), (p.2.1 : ℚ), (c * p.2.2.1 : ℚ), (c * p.2.2.2 : ℚ))) hsc hne
    have h1Z : (f p).1 * p.2.1 = (f p).2.1 * p.1 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      exact hcr1
    have h2Z : c * ((f p).2.2.1 * p.2.2.2) = c * ((f p).2.2.2 * p.2.2.1) := by
      have h2' : (f p).2.2.1 * (c * p.2.2.2) = (f p).2.2.2 * (c * p.2.2.1) := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        exact hcr2
      linear_combination h2'
    exact ⟨hprim, h1Z, mul_left_cancel₀ hc h2Z⟩
  have hmaps : Set.MapsTo f
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2}
      {p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol (n * c ^ 4) p.1 p.2.1 p.2.2.1 p.2.2.2} :=
    fun p hp ↦ (hstep p hp).1
  intro himg_fin
  apply h
  refine Set.Finite.of_finite_fibers f (himg_fin.subset hmaps.image_subset) ?_
  rintro q _
  by_cases hemp :
      ({p : ℤ × ℤ × ℤ × ℤ | IsPrimitiveFourthPowerSol n p.1 p.2.1 p.2.2.1 p.2.2.2} ∩
        f ⁻¹' {q}).Nonempty
  · obtain ⟨p₀, hp₀, hfq₀⟩ := hemp
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hfq₀
    obtain ⟨hqprim, hcr0_xy, hcr0_zw⟩ := hstep p₀ hp₀
    rw [hfq₀] at hqprim hcr0_xy hcr0_zw
    obtain ⟨hq12, hq34⟩ := primitive_pair_ne_zero (mul_ne_zero hn (pow_ne_zero 4 hc)) hqprim
    refine (finite_of_primitive_cross_fiber hn p₀ hp₀).subset ?_
    rintro p ⟨hp, hfp⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hfp
    obtain ⟨_, hcr_xy, hcr_zw⟩ := hstep p hp
    rw [hfp] at hcr_xy hcr_zw
    exact ⟨hp, cross_of_common_ratio hq12 hcr_xy hcr0_xy,
      cross_of_common_ratio hq34 hcr_zw hcr0_zw⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp]
    exact Set.finite_empty

/-! ### Universal quadric-pencil identity and elliptic-curve seed criteria -/

/-- Universal quadric-pencil identity for $z^4 + w^4 - (a^2 + b^2)(x^4 + y^4)$ over any
commutative ring. -/
theorem quadric_pencil_identity {R : Type*} [CommRing R] (a b x y z w : R) :
    (z ^ 2 - w ^ 2 - (a + b) * x ^ 2 - (a - b) * y ^ 2) *
        (z ^ 2 + w ^ 2 + (a + b) * x ^ 2 + (a - b) * y ^ 2) +
      2 * (a * x ^ 2 + w ^ 2 - b * y ^ 2) * (b * x ^ 2 + w ^ 2 + a * y ^ 2) =
      z ^ 4 + w ^ 4 - (a ^ 2 + b ^ 2) * (x ^ 4 + y ^ 4) := by
  ring1

private lemma finite_quadratic_roots {c₂ c₁ c₀ : ℚ} (h : c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ c₀ ≠ 0) :
    {u : ℚ | c₂ * u ^ 2 + c₁ * u + c₀ = 0}.Finite := by
  classical
  let P : Polynomial ℚ :=
    Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hP : P ≠ 0 := by
    intro h0
    rcases h with hc2 | hc1 | hc0
    · apply hc2
      have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_zero] at h
      norm_num at h
      exact h
    · apply hc1
      have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_zero] at h
      norm_num at h
      exact h
    · apply hc0
      have h := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_zero] at h
      norm_num at h
      exact h
  refine P.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  exact hu

private lemma finite_sq_eq (c : ℚ) : {v : ℚ | v ^ 2 = c}.Finite := by
  by_cases hex : ∃ v₀ : ℚ, v₀ ^ 2 = c
  · obtain ⟨v₀, hv₀⟩ := hex
    refine (({v₀, -v₀} : Set ℚ).toFinite).subset fun v hv ↦ ?_
    have hsq : v ^ 2 = v₀ ^ 2 := hv.trans hv₀.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> simp
  · refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
    exact hex ⟨v, hv⟩

/-- General elliptic-curve infinitude criterion for $(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$:
given any rational seed $(x_0, y_0, z_0, w_0)$ with nonvanishing coordinates and nondegenerate
pencil parameters, if the associated Washington Weierstrass curve over $\mathbb{Q}$ is elliptic
and has infinitely many rational points, then $(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$ has
infinitely many primitive integer solutions. -/
theorem hasInfinitelyManySolutions_of_rat_seed_infinite_weierstrass
    (a b : ℤ) (x₀ y₀ z₀ w₀ : ℚ)
    (hseed : IsRationalFourthPowerSumEq ((a ^ 2 + b ^ 2 : ℤ) : ℚ) x₀ y₀ z₀ w₀)
    (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) (hz₀ : z₀ ≠ 0) (hw₀ : w₀ ≠ 0)
    (hP₂ : z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2 ≠ 0)
    (hα : let t := -((b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2) /
          (z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2)
        (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2 ≠ 0)
    (hβ : let t := -((b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2) /
          (z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2)
        (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2 ≠ 0)
    (hW : let P₂ := z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2
        let Q₂ := (b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2
        let t := -Q₂ / P₂
        let α := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
        let β := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
        let cA := 2 * (a : ℚ) * t + ((a : ℚ) + b)
        let cB := -2 * (b : ℚ) * t + ((a : ℚ) - b)
        let cC := 2 * t + 1
        let qa := α ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2)
        let qb := 4 * α * x₀ * y₀ * (β * cA - α * cB)
        let qc := 2 * (2 * β ^ 2 * cA * y₀ ^ 2 - α * β * cA * x₀ ^ 2 +
          2 * α ^ 2 * cB * x₀ ^ 2 - α * β * cB * y₀ ^ 2 + α * β * cC * w₀ ^ 2)
        let qd := 4 * β * x₀ * y₀ * (α * cB - β * cA)
        let W := quarticWeierstrass qa qb qc qd (β * z₀)
        W.IsElliptic ∧ Infinite W.toAffine.Point) :
    HasInfinitelyManySolutions (a ^ 2 + b ^ 2) := by
  set aq : ℚ := (a : ℚ) with haq_def
  set bq : ℚ := (b : ℚ) with hbq_def
  set P₂ : ℚ := z₀ ^ 2 + w₀ ^ 2 + (aq + bq) * x₀ ^ 2 + (aq - bq) * y₀ ^ 2 with hP₂_def
  set Q₂ : ℚ := bq * x₀ ^ 2 + w₀ ^ 2 + aq * y₀ ^ 2 with hQ₂_def
  set t : ℚ := -Q₂ / P₂ with ht_def
  set α : ℚ := bq + 2 * (aq + bq) * t + 2 * aq * t ^ 2 with hα_def
  set β : ℚ := aq + 2 * (aq - bq) * t - 2 * bq * t ^ 2 with hβ_def
  set γ : ℚ := 1 + 2 * t + 2 * t ^ 2 with hγ_def
  set cA : ℚ := 2 * aq * t + (aq + bq) with hcA_def
  set cB : ℚ := -2 * bq * t + (aq - bq) with hcB_def
  set cC : ℚ := 2 * t + 1 with hcC_def
  set qa : ℚ := α ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2) with hqa_def
  set qb : ℚ := 4 * α * x₀ * y₀ * (β * cA - α * cB) with hqb_def
  set qc : ℚ := 2 * (2 * β ^ 2 * cA * y₀ ^ 2 - α * β * cA * x₀ ^ 2 +
    2 * α ^ 2 * cB * x₀ ^ 2 - α * β * cB * y₀ ^ 2 + α * β * cC * w₀ ^ 2) with hqc_def
  set qd : ℚ := 4 * β * x₀ * y₀ * (α * cB - β * cA) with hqd_def
  set q_base : ℚ := β * z₀ with hqbase_def
  obtain ⟨hW_ell, hW_inf⟩ := hW
  change (quarticWeierstrass qa qb qc qd q_base).IsElliptic at hW_ell
  change Infinite (quarticWeierstrass qa qb qc qd q_base).toAffine.Point at hW_inf
  change P₂ ≠ 0 at hP₂
  change α ≠ 0 at hα
  change β ≠ 0 at hβ
  clear_value aq bq P₂ Q₂ t α β γ cA cB cC qa qb qc qd q_base
  have ht_rel : P₂ * t + Q₂ = 0 := by
    have hmul : P₂ * t = -Q₂ := by rw [ht_def]; exact mul_div_cancel₀ (-Q₂) hP₂
    linear_combination hmul
  have hpencil₀ : (z₀ ^ 2 - w₀ ^ 2 - (aq + bq) * x₀ ^ 2 - (aq - bq) * y₀ ^ 2) * P₂ +
      2 * (aq * x₀ ^ 2 + w₀ ^ 2 - bq * y₀ ^ 2) * Q₂ = 0 := by
    rw [isRationalFourthPowerSumEq_iff] at hseed
    push_cast at hseed
    have hseed' : (aq ^ 2 + bq ^ 2) * (x₀ ^ 4 + y₀ ^ 4) = z₀ ^ 4 + w₀ ^ 4 := by
      rwa [haq_def, hbq_def]
    have hid := quadric_pencil_identity aq bq x₀ y₀ z₀ w₀
    rw [hP₂_def, hQ₂_def]
    linear_combination hid - hseed'
  have hz₀_sq : z₀ ^ 2 = cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2 := by
    by_cases ht0 : t = 0
    · have hQ₂0 : Q₂ = 0 := by
        have h := ht_rel; rw [ht0] at h; linear_combination h
      have hp0 := hpencil₀
      rw [hQ₂0, mul_zero, add_zero] at hp0
      have hdiff0 : z₀ ^ 2 - w₀ ^ 2 - (aq + bq) * x₀ ^ 2 - (aq - bq) * y₀ ^ 2 = 0 :=
        (mul_eq_zero.mp hp0).resolve_right hP₂
      rw [hcA_def, hcB_def, hcC_def, ht0]
      linear_combination hdiff0
    · have hQ₂_ne : Q₂ ≠ 0 := by
        intro hQ0; apply ht0
        have h : P₂ * t = 0 := by linear_combination ht_rel - hQ0
        exact (mul_eq_zero.mp h).resolve_left hP₂
      have hmul_t : Q₂ * (-(z₀ ^ 2 - w₀ ^ 2 - (aq + bq) * x₀ ^ 2 - (aq - bq) * y₀ ^ 2) +
          2 * t * (aq * x₀ ^ 2 + w₀ ^ 2 - bq * y₀ ^ 2)) = 0 := by
        linear_combination t * hpencil₀ -
          (z₀ ^ 2 - w₀ ^ 2 - (aq + bq) * x₀ ^ 2 - (aq - bq) * y₀ ^ 2) * ht_rel
      have hlin := (mul_eq_zero.mp hmul_t).resolve_left hQ₂_ne
      rw [hcA_def, hcB_def, hcC_def]
      linear_combination -hlin
  have hconic₀ : α * x₀ ^ 2 + β * y₀ ^ 2 + γ * w₀ ^ 2 = 0 := by
    have hsub := ht_rel
    rw [hP₂_def, hQ₂_def] at hsub
    rw [hα_def, hβ_def, hγ_def]
    rw [hcA_def, hcB_def, hcC_def] at hz₀_sq
    linear_combination hsub - t * hz₀_sq
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have h1 : 0 ≤ (1 + t) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ t ^ 2 := sq_nonneg _
    rw [hγ_def] at h0
    nlinarith
  let X : ℚ → ℚ := fun u ↦ -α * x₀ * u ^ 2 - 2 * β * y₀ * u + β * x₀
  let Y : ℚ → ℚ := fun u ↦ α * y₀ * u ^ 2 - 2 * α * x₀ * u - β * y₀
  let Wc : ℚ → ℚ := fun u ↦ w₀ * (α * u ^ 2 + β)
  have hconic_u : ∀ u : ℚ, α * (X u) ^ 2 + β * (Y u) ^ 2 + γ * (Wc u) ^ 2 = 0 := by
    intro u
    dsimp only [X, Y, Wc]
    linear_combination (α * u ^ 2 + β) ^ 2 * hconic₀
  have hquart_poly : ∀ u : ℚ,
      cA * (X u) ^ 2 + cB * (Y u) ^ 2 + cC * (Wc u) ^ 2 =
        qa * u ^ 4 + qb * u ^ 3 + qc * u ^ 2 + qd * u + q_base ^ 2 := by
    intro u
    have hqe : q_base ^ 2 = β ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2) := by
      rw [hqbase_def, mul_pow, hz₀_sq]
    rw [hqe, hqa_def, hqb_def, hqc_def, hqd_def]
    dsimp only [X, Y, Wc]
    ring1
  have hsol_u : ∀ u v : ℚ, QuarticEquation qa qb qc qd (q_base ^ 2) u v →
      IsRationalFourthPowerSumEq ((a ^ 2 + b ^ 2 : ℤ) : ℚ) (X u) (Y u) v (Wc u) := by
    intro u v hq_uv
    rw [quarticEquation_iff, ← hquart_poly u] at hq_uv
    rw [isRationalFourthPowerSumEq_iff]
    push_cast
    rw [← haq_def, ← hbq_def]
    have hc_u := hconic_u u
    have hid := quadric_pencil_identity aq bq (X u) (Y u) v (Wc u)
    have hlin1 : (v ^ 2 + (Wc u) ^ 2 + (aq + bq) * (X u) ^ 2 + (aq - bq) * (Y u) ^ 2) * t +
        (bq * (X u) ^ 2 + (Wc u) ^ 2 + aq * (Y u) ^ 2) = 0 := by
      rw [hα_def, hβ_def, hγ_def] at hc_u
      rw [hcA_def, hcB_def, hcC_def] at hq_uv
      linear_combination hc_u + t * hq_uv
    have hlin2 : v ^ 2 - (Wc u) ^ 2 - (aq + bq) * (X u) ^ 2 - (aq - bq) * (Y u) ^ 2 =
        2 * t * (aq * (X u) ^ 2 + (Wc u) ^ 2 - bq * (Y u) ^ 2) := by
      rw [hcA_def, hcB_def, hcC_def] at hq_uv
      linear_combination hq_uv
    have hzero : v ^ 4 + (Wc u) ^ 4 - (aq ^ 2 + bq ^ 2) * ((X u) ^ 4 + (Y u) ^ 4) = 0 := by
      linear_combination -hid +
        (v ^ 2 + (Wc u) ^ 2 + (aq + bq) * (X u) ^ 2 + (aq - bq) * (Y u) ^ 2) * hlin2 +
        2 * (aq * (X u) ^ 2 + (Wc u) ^ 2 - bq * (Y u) ^ 2) * hlin1
    linear_combination -hzero
  have : (quarticWeierstrass qa qb qc qd q_base).IsElliptic := hW_ell
  have hq_base_ne : q_base ≠ 0 := by rw [hqbase_def]; exact mul_ne_zero hβ hz₀
  have hQ_inf : {p : ℚ × ℚ | QuarticEquation qa qb qc qd (q_base ^ 2) p.1 p.2}.Infinite :=
    (WeierstrassCurve.infinite_quarticEquation_iff_infinite_point
      two_ne_zero hq_base_ne).mpr hW_inf
  have hY0_fin : {p : ℚ × ℚ | QuarticEquation qa qb qc qd (q_base ^ 2) p.1 p.2 ∧
      Y p.1 = 0}.Finite := by
    have hU_fin : {u : ℚ | Y u = 0}.Finite := by
      have hlead : α * y₀ ≠ 0 := mul_ne_zero hα hy₀
      simpa [Y, sub_eq_add_neg, neg_mul] using
        finite_quadratic_roots (c₂ := α * y₀) (c₁ := -(2 * α * x₀)) (c₀ := -(β * y₀))
          (Or.inl hlead)
    refine (hU_fin.biUnion fun u _ ↦
      (finite_sq_eq (qa * u ^ 4 + qb * u ^ 3 + qc * u ^ 2 + qd * u + q_base ^ 2)).image
        (fun v ↦ (u, v))).subset ?_
    rintro ⟨u, v⟩ ⟨heq, hyu⟩
    rw [quarticEquation_iff] at heq
    exact Set.mem_iUnion₂.mpr ⟨u, hyu, v, heq, rfl⟩
  let Q_good : Set (ℚ × ℚ) :=
    {p : ℚ × ℚ | QuarticEquation qa qb qc qd (q_base ^ 2) p.1 p.2 ∧ Y p.1 ≠ 0}
  have hQ_good_inf : Q_good.Infinite := by
    intro hfin
    apply hQ_inf
    refine (hfin.union hY0_fin).subset fun p hp ↦ ?_
    by_cases hy : Y p.1 = 0
    · exact Or.inr ⟨hp, hy⟩
    · exact Or.inl ⟨hp, hy⟩
  let φ : ℚ × ℚ → ℚ × ℚ × ℚ × ℚ := fun p ↦ (X p.1, Y p.1, p.2, Wc p.1)
  have hS_inf : (φ '' Q_good).Infinite := by
    intro hfin
    apply hQ_good_inf
    refine Set.Finite.of_finite_fibers φ (hfin.subset (Set.image_mono (fun _ h ↦ h))) ?_
    rintro s ⟨p₀, hp₀, rfl⟩
    have hU_fin : {u : ℚ | X u = X p₀.1}.Finite := by
      have hlead : -α * x₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hα) hx₀
      have hrew : ∀ u : ℚ, X u = X p₀.1 ↔
          (-α * x₀) * u ^ 2 + (-2 * β * y₀) * u + (β * x₀ - X p₀.1) = 0 := by
        intro u; dsimp only [X]; constructor <;> intro h <;> linear_combination h
      simpa only [hrew] using finite_quadratic_roots
        (c₂ := -α * x₀) (c₁ := -2 * β * y₀) (c₀ := β * x₀ - X p₀.1) (Or.inl hlead)
    refine ((hU_fin.image (fun u ↦ (u, p₀.2)))).subset ?_
    rintro ⟨u, v⟩ ⟨_, hφ⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hφ
    have hx_eq : X u = X p₀.1 := congrArg Prod.fst hφ
    have hv_eq : v = p₀.2 := congrArg (fun q ↦ q.2.2.1) hφ
    exact ⟨u, hx_eq, Prod.ext rfl hv_eq.symm⟩
  refine hasInfinitelyManySolutions_of_infinite_rat_x_div_y hS_inf ?_ ?_
  · rintro _ ⟨p, ⟨heq, hy⟩, rfl⟩
    exact ⟨hsol_u p.1 p.2 heq, hy⟩
  · intro r
    have hU_fin : {u : ℚ | X u - r * Y u = 0}.Finite := by
      have hrew : ∀ u : ℚ, X u - r * Y u = 0 ↔
          (-α * (x₀ + r * y₀)) * u ^ 2 + (-2 * (β * y₀ - r * α * x₀)) * u +
            (β * (x₀ + r * y₀)) = 0 := by
        intro u; dsimp only [X, Y]; constructor <;> intro h <;> linear_combination h
      have hne0 : (-α * (x₀ + r * y₀)) ≠ 0 ∨ (-2 * (β * y₀ - r * α * x₀)) ≠ 0 ∨
          (β * (x₀ + r * y₀)) ≠ 0 := by
        by_cases hxr : x₀ + r * y₀ = 0
        · right; left
          intro hlin
          have hmul : y₀ * (-2 * (β * y₀ - r * α * x₀)) =
              2 * γ * w₀ ^ 2 - 2 * (α * x₀ ^ 2 + β * y₀ ^ 2 + γ * w₀ ^ 2) +
                2 * α * x₀ * (x₀ + r * y₀) := by ring1
          rw [hlin, mul_zero, hconic₀, hxr] at hmul
          have hpos : 2 * γ * w₀ ^ 2 = 0 := by linear_combination -hmul
          exact mul_ne_zero (mul_ne_zero two_ne_zero hγ_ne) (pow_ne_zero 2 hw₀) hpos
        · left
          exact mul_ne_zero (neg_ne_zero.mpr hα) hxr
      simpa only [hrew] using finite_quadratic_roots hne0
    refine ((hU_fin.biUnion fun u _ ↦
      (finite_sq_eq (qa * u ^ 4 + qb * u ^ 3 + qc * u ^ 2 + qd * u + q_base ^ 2)).image
        (fun v ↦ φ (u, v)))).subset ?_
    rintro _ ⟨⟨p, ⟨heq, hy⟩, rfl⟩, hrat⟩
    change X p.1 / Y p.1 = r at hrat
    have hsub0 : X p.1 - r * Y p.1 = 0 := by
      rw [div_eq_iff hy] at hrat
      linear_combination hrat
    rw [quarticEquation_iff] at heq
    exact Set.mem_iUnion₂.mpr ⟨p.1, hsub0, p.2, heq, rfl⟩

private lemma two_nsmul_some {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x₁ y₁ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (x₂ y₂ ℓ : K)
    (hden : y₁ ≠ W.toAffine.negY x₁ y₁)
    (hℓ : ℓ * (y₁ - W.toAffine.negY x₁ y₁) =
      3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
    (hx₂ : x₂ = ℓ ^ 2 + W.toAffine.a₁ * ℓ - W.toAffine.a₂ - x₁ - x₁)
    (hy₂ : y₂ = -(ℓ + W.toAffine.a₁) * x₂ - (y₁ - ℓ * x₁) - W.toAffine.a₃) :
    ∃ h₂ : W.toAffine.Nonsingular x₂ y₂,
      2 • (Affine.Point.some x₁ y₁ h₁) = Affine.Point.some x₂ y₂ h₂ := by
  have hsl : W.toAffine.slope x₁ x₁ y₁ y₁ = ℓ := by
    rw [W.toAffine.slope_of_Y_ne rfl hden, div_eq_iff (sub_ne_zero.mpr hden)]
    exact hℓ.symm
  have haddX : W.toAffine.addX x₁ x₁ (W.toAffine.slope x₁ x₁ y₁ y₁) = x₂ := by
    rw [hsl, Affine.addX, hx₂]
  have haddY : W.toAffine.addY x₁ x₁ y₁ (W.toAffine.slope x₁ x₁ y₁ y₁) = y₂ := by
    dsimp only [Affine.addY, Affine.negAddY, Affine.negY]
    rw [haddX, hsl, hy₂]
    ring1
  have hns₂ : W.toAffine.Nonsingular x₂ y₂ := by
    have hns := Affine.nonsingular_add h₁ h₁ (fun hxy ↦ hden hxy.2)
    rwa [haddX, haddY] at hns
  refine ⟨hns₂, ?_⟩
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hden, Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

private lemma three_nsmul_some {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {x₁ y₁ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (x₂ y₂ ℓ₂ x₃ y₃ ℓ₃ : K)
    (hden : y₁ ≠ W.toAffine.negY x₁ y₁)
    (hℓ₂ : ℓ₂ * (y₁ - W.toAffine.negY x₁ y₁) =
      3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁)
    (hx₂ : x₂ = ℓ₂ ^ 2 + W.toAffine.a₁ * ℓ₂ - W.toAffine.a₂ - x₁ - x₁)
    (hy₂ : y₂ = -(ℓ₂ + W.toAffine.a₁) * x₂ - (y₁ - ℓ₂ * x₁) - W.toAffine.a₃)
    (hxne : x₂ ≠ x₁)
    (hℓ₃ : ℓ₃ * (x₂ - x₁) = y₂ - y₁)
    (hx₃ : x₃ = ℓ₃ ^ 2 + W.toAffine.a₁ * ℓ₃ - W.toAffine.a₂ - x₂ - x₁)
    (hy₃ : y₃ = -(ℓ₃ + W.toAffine.a₁) * x₃ - (y₂ - ℓ₃ * x₂) - W.toAffine.a₃) :
    ∃ h₃ : W.toAffine.Nonsingular x₃ y₃,
      3 • (Affine.Point.some x₁ y₁ h₁) = Affine.Point.some x₃ y₃ h₃ := by
  obtain ⟨h₂, h2P⟩ := two_nsmul_some W h₁ x₂ y₂ ℓ₂ hden hℓ₂ hx₂ hy₂
  have hsl : W.toAffine.slope x₂ x₁ y₂ y₁ = ℓ₃ := by
    rw [W.toAffine.slope_of_X_ne hxne, div_eq_iff (sub_ne_zero.mpr hxne)]
    exact hℓ₃.symm
  have haddX : W.toAffine.addX x₂ x₁ (W.toAffine.slope x₂ x₁ y₂ y₁) = x₃ := by
    rw [hsl, Affine.addX, hx₃]
  have haddY : W.toAffine.addY x₂ x₁ y₂ (W.toAffine.slope x₂ x₁ y₂ y₁) = y₃ := by
    dsimp only [Affine.addY, Affine.negAddY, Affine.negY]
    rw [haddX, hsl, hy₃]
    ring1
  have hns₃ : W.toAffine.Nonsingular x₃ y₃ := by
    have hns := Affine.nonsingular_add h₂ h₁ (fun hxy ↦ hxne hxy.1)
    rwa [haddX, haddY] at hns
  refine ⟨hns₃, ?_⟩
  have h3 : (3 : ℕ) • (Affine.Point.some x₁ y₁ h₁) =
      2 • (Affine.Point.some x₁ y₁ h₁) + Affine.Point.some x₁ y₁ h₁ := by
    rw [succ_nsmul]
  rw [h3, h2P, Affine.Point.add_of_X_ne hxne, Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

private lemma not_isInteger_rat_div {num : ℤ} {den : ℕ}
    (hden : 1 < den) (hcop : Nat.gcd num.natAbs den = 1) :
    ¬ IsLocalization.IsInteger ℤ ((num : ℚ) / (den : ℚ)) := by
  rintro ⟨z, hz⟩
  have hden_ne : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmulQ : (z : ℚ) * (den : ℚ) = (num : ℚ) := by
    have hz' : (z : ℚ) = (num : ℚ) / (den : ℚ) := by simpa using hz
    rw [hz', div_mul_cancel₀ _ hden_ne]
  have hmulZ : z * (den : ℤ) = num := by exact_mod_cast hmulQ
  have habs : z.natAbs * den = num.natAbs := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  have hdvd : den ∣ 1 := by
    rw [← hcop]
    exact Nat.dvd_gcd ⟨z.natAbs, by linarith⟩ (dvd_refl den)
  exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hdvd) hden

/-- Computational Nagell–Lutz certificate criterion via $2P$: if the rational point
$P = (-a_2, a_1 a_2 - a_3)$ on the Washington elliptic curve for $(a, b, x_0, y_0, z_0, w_0)$
doubles to $(x_2, y_2)$ with $4 d^2 x_2 = \mathrm{num}/\mathrm{den} \notin \mathbb{Z}$, then
$(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive integer solutions. -/
theorem hasInfinitelyManySolutions_of_seed_two
    (a b : ℤ) (x₀ y₀ z₀ w₀ : ℚ) (d : ℕ)
    (a₁₀ a₂₀ a₃₀ a₄₀ : ℤ) (ℓ₂ x₂ y₂ : ℚ) (num : ℤ) (den : ℕ)
    (hseed : IsRationalFourthPowerSumEq ((a ^ 2 + b ^ 2 : ℤ) : ℚ) x₀ y₀ z₀ w₀)
    (hside :
      let P₂ := z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2
      let Q₂ := (b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2
      let t := -Q₂ / P₂
      let α := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
      let β := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
      let cA := 2 * (a : ℚ) * t + ((a : ℚ) + b)
      let cB := -2 * (b : ℚ) * t + ((a : ℚ) - b)
      let cC := 2 * t + 1
      let qa := α ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2)
      let qb := 4 * α * x₀ * y₀ * (β * cA - α * cB)
      let qc := 2 * (2 * β ^ 2 * cA * y₀ ^ 2 - α * β * cA * x₀ ^ 2 +
        2 * α ^ 2 * cB * x₀ ^ 2 - α * β * cB * y₀ ^ 2 + α * β * cC * w₀ ^ 2)
      let qd := 4 * β * x₀ * y₀ * (α * cB - β * cA)
      let W := quarticWeierstrass qa qb qc qd (β * z₀)
      let x₁ := -W.a₂
      let y₁ := W.a₁ * W.a₂ - W.a₃
      x₀ ≠ 0 ∧ y₀ ≠ 0 ∧ z₀ ≠ 0 ∧ w₀ ≠ 0 ∧
        P₂ ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < d ∧ W.Δ ≠ 0 ∧
        (a₁₀ : ℚ) = (d : ℚ) * W.a₁ ∧
        (a₂₀ : ℚ) = (d : ℚ) ^ 2 * W.a₂ ∧
        (a₃₀ : ℚ) = (d : ℚ) ^ 3 * W.a₃ ∧
        (a₄₀ : ℚ) = (d : ℚ) ^ 4 * W.a₄ ∧
        y₁ ≠ W.toAffine.negY x₁ y₁ ∧
        ℓ₂ * (y₁ - W.toAffine.negY x₁ y₁) =
          3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁ ∧
        x₂ = ℓ₂ ^ 2 + W.toAffine.a₁ * ℓ₂ - W.toAffine.a₂ - x₁ - x₁ ∧
        y₂ = -(ℓ₂ + W.toAffine.a₁) * x₂ - (y₁ - ℓ₂ * x₁) - W.toAffine.a₃ ∧
        1 < den ∧ Nat.gcd num.natAbs den = 1 ∧
        4 * ((d : ℚ) ^ 2 * x₂) = (num : ℚ) / (den : ℚ)) :
    HasInfinitelyManySolutions (a ^ 2 + b ^ 2) := by
  classical
  dsimp only at hside
  obtain ⟨hx₀, hy₀, hz₀, hw₀, hP₂, hα, hβ, hd_pos, hΔ, ha1, ha2, ha3, ha4,
    hden, hℓ₂, hx₂, hy₂, hden_gt, hcop, hval⟩ := hside
  set P₂ := z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2
  set Q₂ := (b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2
  set t := -Q₂ / P₂
  set α := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
  set β := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
  set cA := 2 * (a : ℚ) * t + ((a : ℚ) + b)
  set cB := -2 * (b : ℚ) * t + ((a : ℚ) - b)
  set cC := 2 * t + 1
  set qa := α ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2)
  set qb := 4 * α * x₀ * y₀ * (β * cA - α * cB)
  set qc := 2 * (2 * β ^ 2 * cA * y₀ ^ 2 - α * β * cA * x₀ ^ 2 +
    2 * α ^ 2 * cB * x₀ ^ 2 - α * β * cB * y₀ ^ 2 + α * β * cC * w₀ ^ 2)
  set qd := 4 * β * x₀ * y₀ * (α * cB - β * cA)
  set W := quarticWeierstrass qa qb qc qd (β * z₀)
  have hW_ell : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hns₁ : W.toAffine.Nonsingular (-W.a₂) (W.a₁ * W.a₂ - W.a₃) :=
    (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      (WeierstrassCurve.equation_quarticWeierstrass_neg_a₂ qa qb qc qd (β * z₀))
  obtain ⟨hns₂, h2P⟩ := two_nsmul_some W hns₁ x₂ y₂ ℓ₂ hden hℓ₂ hx₂ hy₂
  let W₀ : WeierstrassCurve ℤ := ⟨a₁₀, a₂₀, a₃₀, a₄₀, a₂₀ * a₄₀⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  let v : ℚˣ := Units.mk0 (d : ℚ) hd_ne
  have hmodel : VariableChange.mk v 0 0 0 • (W₀.baseChange ℚ) = W := by
    have ha6 : ((a₂₀ * a₄₀ : ℤ) : ℚ) = (d : ℚ) ^ 6 * W.a₆ := by
      have hWa6 : W.a₆ = W.a₂ * W.a₄ := rfl
      rw [hWa6, Int.cast_mul, ha2, ha4]
      ring1
    clear_value P₂ Q₂ t α β cA cB cC qa qb qc qd W
    ext <;>
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
    · have h1 : (v : ℚ)⁻¹ * ((W₀.baseChange ℚ).a₁ + 2 * 0) = (d : ℚ)⁻¹ * (a₁₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0, mul_zero, add_zero]; rfl
      rw [h1, ha1]; field_simp
    · have h2 : (v : ℚ)⁻¹ ^ 2 * ((W₀.baseChange ℚ).a₂ - 0 * (W₀.baseChange ℚ).a₁ +
          3 * 0 - 0 ^ 2) = ((d : ℚ)⁻¹) ^ 2 * (a₂₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h2, ha2]; field_simp
    · have h3 : (v : ℚ)⁻¹ ^ 3 * ((W₀.baseChange ℚ).a₃ + 0 * (W₀.baseChange ℚ).a₁ + 2 * 0) =
          ((d : ℚ)⁻¹) ^ 3 * (a₃₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h3, ha3]; field_simp
    · have h4 : (v : ℚ)⁻¹ ^ 4 * ((W₀.baseChange ℚ).a₄ - 0 * (W₀.baseChange ℚ).a₃ +
          2 * 0 * (W₀.baseChange ℚ).a₂ - (0 + 0 * 0) * (W₀.baseChange ℚ).a₁ +
          3 * 0 ^ 2 - 2 * 0 * 0) = ((d : ℚ)⁻¹) ^ 4 * (a₄₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h4, ha4]; field_simp
    · have h6 : (v : ℚ)⁻¹ ^ 6 * ((W₀.baseChange ℚ).a₆ + 0 * (W₀.baseChange ℚ).a₄ +
          0 ^ 2 * (W₀.baseChange ℚ).a₂ + 0 ^ 3 - 0 * (W₀.baseChange ℚ).a₃ -
          0 ^ 2 - 0 * 0 * (W₀.baseChange ℚ).a₁) =
          ((d : ℚ)⁻¹) ^ 6 * ((a₂₀ * a₄₀ : ℤ) : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h6, ha6]; field_simp
  have hx4 : ¬ IsLocalization.IsInteger ℤ (4 * ((v : ℚ) ^ 2 * x₂)) := by
    change ¬ IsLocalization.IsInteger ℤ (4 * ((d : ℚ) ^ 2 * x₂))
    rw [hval]
    exact not_isInteger_rat_div hden_gt hcop
  have hW_inf : Infinite W.toAffine.Point :=
    (infinite_point_of_scaled_nsmul_x_not_isInteger W W₀ v hmodel
      (Affine.Point.some (-W.a₂) (W.a₁ * W.a₂ - W.a₃) hns₁) 2 hns₂ h2P hx4).2
  exact hasInfinitelyManySolutions_of_rat_seed_infinite_weierstrass a b x₀ y₀ z₀ w₀
    hseed hx₀ hy₀ hz₀ hw₀ hP₂ hα hβ ⟨hW_ell, hW_inf⟩

/-- Computational Nagell–Lutz certificate criterion via $3P$: if $P = (-a_2, a_1 a_2 - a_3)$ on
the Washington elliptic curve triples to $(x_3, y_3)$ with
$4 d^2 x_3 = \mathrm{num}/\mathrm{den} \notin \mathbb{Z}$, then $(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$
has infinitely many primitive integer solutions. -/
theorem hasInfinitelyManySolutions_of_seed_three
    (a b : ℤ) (x₀ y₀ z₀ w₀ : ℚ) (d : ℕ)
    (a₁₀ a₂₀ a₃₀ a₄₀ : ℤ) (ℓ₂ x₂ y₂ ℓ₃ x₃ y₃ : ℚ) (num : ℤ) (den : ℕ)
    (hseed : IsRationalFourthPowerSumEq ((a ^ 2 + b ^ 2 : ℤ) : ℚ) x₀ y₀ z₀ w₀)
    (hside :
      let P₂ := z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2
      let Q₂ := (b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2
      let t := -Q₂ / P₂
      let α := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
      let β := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
      let cA := 2 * (a : ℚ) * t + ((a : ℚ) + b)
      let cB := -2 * (b : ℚ) * t + ((a : ℚ) - b)
      let cC := 2 * t + 1
      let qa := α ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2)
      let qb := 4 * α * x₀ * y₀ * (β * cA - α * cB)
      let qc := 2 * (2 * β ^ 2 * cA * y₀ ^ 2 - α * β * cA * x₀ ^ 2 +
        2 * α ^ 2 * cB * x₀ ^ 2 - α * β * cB * y₀ ^ 2 + α * β * cC * w₀ ^ 2)
      let qd := 4 * β * x₀ * y₀ * (α * cB - β * cA)
      let W := quarticWeierstrass qa qb qc qd (β * z₀)
      let x₁ := -W.a₂
      let y₁ := W.a₁ * W.a₂ - W.a₃
      x₀ ≠ 0 ∧ y₀ ≠ 0 ∧ z₀ ≠ 0 ∧ w₀ ≠ 0 ∧
        P₂ ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧ 0 < d ∧ W.Δ ≠ 0 ∧
        (a₁₀ : ℚ) = (d : ℚ) * W.a₁ ∧
        (a₂₀ : ℚ) = (d : ℚ) ^ 2 * W.a₂ ∧
        (a₃₀ : ℚ) = (d : ℚ) ^ 3 * W.a₃ ∧
        (a₄₀ : ℚ) = (d : ℚ) ^ 4 * W.a₄ ∧
        y₁ ≠ W.toAffine.negY x₁ y₁ ∧
        ℓ₂ * (y₁ - W.toAffine.negY x₁ y₁) =
          3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ - W.toAffine.a₁ * y₁ ∧
        x₂ = ℓ₂ ^ 2 + W.toAffine.a₁ * ℓ₂ - W.toAffine.a₂ - x₁ - x₁ ∧
        y₂ = -(ℓ₂ + W.toAffine.a₁) * x₂ - (y₁ - ℓ₂ * x₁) - W.toAffine.a₃ ∧
        x₂ ≠ x₁ ∧
        ℓ₃ * (x₂ - x₁) = y₂ - y₁ ∧
        x₃ = ℓ₃ ^ 2 + W.toAffine.a₁ * ℓ₃ - W.toAffine.a₂ - x₂ - x₁ ∧
        y₃ = -(ℓ₃ + W.toAffine.a₁) * x₃ - (y₂ - ℓ₃ * x₂) - W.toAffine.a₃ ∧
        1 < den ∧ Nat.gcd num.natAbs den = 1 ∧
        4 * ((d : ℚ) ^ 2 * x₃) = (num : ℚ) / (den : ℚ)) :
    HasInfinitelyManySolutions (a ^ 2 + b ^ 2) := by
  classical
  dsimp only at hside
  obtain ⟨hx₀, hy₀, hz₀, hw₀, hP₂, hα, hβ, hd_pos, hΔ, ha1, ha2, ha3, ha4,
    hden, hℓ₂, hx₂, hy₂, hxne, hℓ₃, hx₃, hy₃, hden_gt, hcop, hval⟩ := hside
  set P₂ := z₀ ^ 2 + w₀ ^ 2 + ((a : ℚ) + b) * x₀ ^ 2 + ((a : ℚ) - b) * y₀ ^ 2
  set Q₂ := (b : ℚ) * x₀ ^ 2 + w₀ ^ 2 + (a : ℚ) * y₀ ^ 2
  set t := -Q₂ / P₂
  set α := (b : ℚ) + 2 * ((a : ℚ) + b) * t + 2 * (a : ℚ) * t ^ 2
  set β := (a : ℚ) + 2 * ((a : ℚ) - b) * t - 2 * (b : ℚ) * t ^ 2
  set cA := 2 * (a : ℚ) * t + ((a : ℚ) + b)
  set cB := -2 * (b : ℚ) * t + ((a : ℚ) - b)
  set cC := 2 * t + 1
  set qa := α ^ 2 * (cA * x₀ ^ 2 + cB * y₀ ^ 2 + cC * w₀ ^ 2)
  set qb := 4 * α * x₀ * y₀ * (β * cA - α * cB)
  set qc := 2 * (2 * β ^ 2 * cA * y₀ ^ 2 - α * β * cA * x₀ ^ 2 +
    2 * α ^ 2 * cB * x₀ ^ 2 - α * β * cB * y₀ ^ 2 + α * β * cC * w₀ ^ 2)
  set qd := 4 * β * x₀ * y₀ * (α * cB - β * cA)
  set W := quarticWeierstrass qa qb qc qd (β * z₀)
  have hW_ell : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hns₁ : W.toAffine.Nonsingular (-W.a₂) (W.a₁ * W.a₂ - W.a₃) :=
    (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      (WeierstrassCurve.equation_quarticWeierstrass_neg_a₂ qa qb qc qd (β * z₀))
  obtain ⟨hns₃, h3P⟩ := three_nsmul_some W hns₁ x₂ y₂ ℓ₂ x₃ y₃ ℓ₃
    hden hℓ₂ hx₂ hy₂ hxne hℓ₃ hx₃ hy₃
  let W₀ : WeierstrassCurve ℤ := ⟨a₁₀, a₂₀, a₃₀, a₄₀, a₂₀ * a₄₀⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  let v : ℚˣ := Units.mk0 (d : ℚ) hd_ne
  have hmodel : VariableChange.mk v 0 0 0 • (W₀.baseChange ℚ) = W := by
    have ha6 : ((a₂₀ * a₄₀ : ℤ) : ℚ) = (d : ℚ) ^ 6 * W.a₆ := by
      have hWa6 : W.a₆ = W.a₂ * W.a₄ := rfl
      rw [hWa6, Int.cast_mul, ha2, ha4]
      ring1
    clear_value P₂ Q₂ t α β cA cB cC qa qb qc qd W
    ext <;>
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
    · have h1 : (v : ℚ)⁻¹ * ((W₀.baseChange ℚ).a₁ + 2 * 0) = (d : ℚ)⁻¹ * (a₁₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0, mul_zero, add_zero]; rfl
      rw [h1, ha1]; field_simp
    · have h2 : (v : ℚ)⁻¹ ^ 2 * ((W₀.baseChange ℚ).a₂ - 0 * (W₀.baseChange ℚ).a₁ +
          3 * 0 - 0 ^ 2) = ((d : ℚ)⁻¹) ^ 2 * (a₂₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h2, ha2]; field_simp
    · have h3 : (v : ℚ)⁻¹ ^ 3 * ((W₀.baseChange ℚ).a₃ + 0 * (W₀.baseChange ℚ).a₁ + 2 * 0) =
          ((d : ℚ)⁻¹) ^ 3 * (a₃₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h3, ha3]; field_simp
    · have h4 : (v : ℚ)⁻¹ ^ 4 * ((W₀.baseChange ℚ).a₄ - 0 * (W₀.baseChange ℚ).a₃ +
          2 * 0 * (W₀.baseChange ℚ).a₂ - (0 + 0 * 0) * (W₀.baseChange ℚ).a₁ +
          3 * 0 ^ 2 - 2 * 0 * 0) = ((d : ℚ)⁻¹) ^ 4 * (a₄₀ : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h4, ha4]; field_simp
    · have h6 : (v : ℚ)⁻¹ ^ 6 * ((W₀.baseChange ℚ).a₆ + 0 * (W₀.baseChange ℚ).a₄ +
          0 ^ 2 * (W₀.baseChange ℚ).a₂ + 0 ^ 3 - 0 * (W₀.baseChange ℚ).a₃ -
          0 ^ 2 - 0 * 0 * (W₀.baseChange ℚ).a₁) =
          ((d : ℚ)⁻¹) ^ 6 * ((a₂₀ * a₄₀ : ℤ) : ℚ) := by
        dsimp only [v, W₀]; simp only [Units.val_mk0]; ring_nf; rfl
      rw [h6, ha6]; field_simp
  have hx4 : ¬ IsLocalization.IsInteger ℤ (4 * ((v : ℚ) ^ 2 * x₃)) := by
    change ¬ IsLocalization.IsInteger ℤ (4 * ((d : ℚ) ^ 2 * x₃))
    rw [hval]
    exact not_isInteger_rat_div hden_gt hcop
  have hW_inf : Infinite W.toAffine.Point :=
    (infinite_point_of_scaled_nsmul_x_not_isInteger W W₀ v hmodel
      (Affine.Point.some (-W.a₂) (W.a₁ * W.a₂ - W.a₃) hns₁) 3 hns₃ h3P hx4).2
  exact hasInfinitelyManySolutions_of_rat_seed_infinite_weierstrass a b x₀ y₀ z₀ w₀
    hseed hx₀ hy₀ hz₀ hw₀ hP₂ hα hβ ⟨hW_ell, hW_inf⟩

/-- Infinitude of primitive integer solutions for $2(x^4 + y^4) = z^4 + w^4$ from the
seed $(7, 20, 21, 19)$. -/
theorem hasInfinitelyManySolutions_two : HasInfinitelyManySolutions 2 := by
  have h2 : (2 : ℤ) = 1 ^ 2 + 1 ^ 2 := by norm_num
  rw [h2]
  refine hasInfinitelyManySolutions_of_seed_two 1 1 7 20 21 19 150 (-6560) (-28217626)
    79099312320 (-145391071383684) (253991 / 3000) (19900758481 / 9000000)
    (-352561942991357 / 9000000000) 19900758481 100 ?_ ?_
  · rw [isRationalFourthPowerSumEq_iff]; norm_num
  · dsimp only
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.quarticWeierstrass_a₁,
      WeierstrassCurve.quarticWeierstrass_a₂, WeierstrassCurve.quarticWeierstrass_a₃,
      WeierstrassCurve.quarticWeierstrass_a₄, WeierstrassCurve.quarticWeierstrass_a₆,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine]
    norm_num

/-- Infinitude of primitive integer solutions for $8(x^4 + y^4) = z^4 + w^4$, deduced from
$n = 2$ via $8 = 2^3$ and `HasInfinitelyManySolutions.cube`. -/
theorem hasInfinitelyManySolutions_eight : HasInfinitelyManySolutions 8 := by
  have h8 : (8 : ℤ) = 2 ^ 3 := by norm_num
  rw [h8]
  exact HasInfinitelyManySolutions.cube (by norm_num : (2 : ℤ) ≠ 0) hasInfinitelyManySolutions_two

end Papers.arxiv_2208_10088
