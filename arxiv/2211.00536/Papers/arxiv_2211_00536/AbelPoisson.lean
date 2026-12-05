module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Durmić, Alex Han, Pamela E. Harris,
   Rodrigo Ribeiro, Mei Yin, "Probabilistic Parking Functions", arXiv:2211.00536
   (arXiv:2211.00536v1), arXiv math.CO, https://arxiv.org/abs/2211.00536v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.InfinitePi

/-!
# Abel's Binomial Identities, Poisson Median Asymptotics, and Total Variation Duality

Formalizes Abel's extension of the binomial theorem, the continuity-corrected Edgeworth median
asymptotic for i.i.d. `Poisson(1)` sums and shifted factorial sums, and the variational formula
for `probTvDist` on finite spaces.

## Main declarations

* `Papers.arxiv_2211_00536.abelSum`, `Papers.arxiv_2211_00536.abelSum_symm`,
  `Papers.arxiv_2211_00536.abelSum_rec`, `Papers.arxiv_2211_00536.abelSum_expand`,
  `Papers.arxiv_2211_00536.abelSum_neg_one_zero`,
  `Papers.arxiv_2211_00536.abelSum_neg_one_neg_one`,
  `Papers.arxiv_2211_00536.abelSum_zero_zero`,
  `Papers.arxiv_2211_00536.abelSum_neg_one_one`:
  Abel's binomial sum `A_n(x, y; p, q)`, symmetry, recurrences, and closed-form instances.
* `Papers.arxiv_2211_00536.exp_neg_mul_sum_pow_div_factorial_asymptotic`,
  `Papers.arxiv_2211_00536.poissonMeasure_Iic_self_asymptotic`,
  `Papers.arxiv_2211_00536.iid_poisson_sum_le_asymptotic`,
  `Papers.arxiv_2211_00536.exists_iid_poisson_one_witness`,
  `Papers.arxiv_2211_00536.factorial_div_pow_mul_sum_tendsto`:
  Edgeworth median asymptotics for `poissonMeasure` and i.i.d. `Poisson(1)` sums and the shifted
  factorial-sum asymptotic limit.
* `Papers.arxiv_2211_00536.half_sum_sub_le_probTvDist`,
  `Papers.arxiv_2211_00536.probTvDist_eq_half_sSup_sum_sub`:
  bounded-function variational characterization of `probTvDist`.

## Source correspondence

* `ms.tex` (`arXiv:2211.00536v1`):
  `\label{Abel}`, `\eqref{b}`–`\eqref{4}`, `\eqref{test}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2211_00536

open MeasureTheory ProbabilityTheory Asymptotics Filter
open scoped NNReal Topology

public section

/-! ### Abel's extension of the binomial theorem -/

/-- Abel's binomial sum
`A_n(x, y; p, q) = ∑_{s = 0}^n C(n, s) (x + s)^(s + p) (y + n - s)^(n - s + q)`. -/
noncomputable def abelSum (n : ℕ) (x y : ℝ) (p q : ℤ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (x + (s : ℝ)) ^ ((s : ℤ) + p) *
    (y + (n : ℝ) - (s : ℝ)) ^ ((n : ℤ) - (s : ℤ) + q)

/-- Definitional unfolding of `abelSum`. -/
theorem abelSum_def (n : ℕ) (x y : ℝ) (p q : ℤ) :
    abelSum n x y p q = ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) *
      (x + (s : ℝ)) ^ ((s : ℤ) + p) * (y + (n : ℝ) - (s : ℝ)) ^ ((n : ℤ) - (s : ℤ) + q) := by
  rfl

/-- Reflection symmetry `A_n(x, y; p, q) = A_n(y, x; q, p)` under index reversal. -/
theorem abelSum_symm (n : ℕ) (x y : ℝ) (p q : ℤ) : abelSum n x y p q = abelSum n y x q p := by
  rw [abelSum_def, abelSum_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [show n + 1 - 1 - s = n - s by omega, Nat.choose_symm hle, Nat.cast_sub hle, Nat.cast_sub hle,
    show x + ((n : ℝ) - (s : ℝ)) = x + (n : ℝ) - (s : ℝ) by ring,
    show y + (n : ℝ) - ((n : ℝ) - (s : ℝ)) = y + (s : ℝ) by ring,
    show (n : ℤ) - ((n : ℤ) - (s : ℤ)) + q = (s : ℤ) + q by ring]; ring

/-- Pascal-type recurrence
`A_n(x, y; p, q) = A_{n - 1}(x, y + 1; p, q + 1) + A_{n - 1}(x + 1, y; p + 1, q)` for `1 ≤ n`. -/
theorem abelSum_rec {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) (p q : ℤ) :
    abelSum n x y p q =
      abelSum (n - 1) x (y + 1) p (q + 1) + abelSum (n - 1) (x + 1) y (p + 1) q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, abelSum_def]; rw [Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  conv_lhs =>
    arg 1; arg 2
    rw [Finset.sum_range_succ, Nat.choose_succ_self]; simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [show ∀ a b c : ℝ, a + b + c = b + c + a from fun _ _ _ ↦ by ring]; congr 1
  · rw [Finset.sum_range_succ']; congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [Nat.cast_add, Nat.cast_one]
      rw [show (y + (↑m + 1) - (↑t + 1) : ℝ) = y + 1 + ↑m - (↑t + 1) by ring,
        show (↑m + 1 - (↑t + 1) + q : ℤ) = ↑m - (↑t + 1) + (q + 1) by ring]
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero, sub_zero,
        zero_add]
      rw [show (y + (↑m + 1) : ℝ) = y + 1 + ↑m by ring,
        show (↑m + 1 + q : ℤ) = ↑m + (q + 1) by ring]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [Nat.cast_one]
    rw [show (x + (↑t + 1) : ℝ) = x + 1 + ↑t by ring, show (↑t + 1 + p : ℤ) = ↑t + (p + 1) by ring,
      show (y + (↑m + 1) - (↑t + 1) : ℝ) = y + ↑m - ↑t by ring,
      show (↑m + 1 - (↑t + 1) + q : ℤ) = ↑m - ↑t + q by ring]

private lemma sum_triangle_shift (n : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n - s + 1), G s (s + t)) =
      ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (k + 1), G s k := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [Finset.sum_range_succ, ← ih]
    rw [Finset.sum_range_succ, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
      add_zero, Finset.sum_congr rfl fun s hs ↦ by
        have := Finset.mem_range.mp hs
        rw [show n + 1 - s = n - s + 1 by omega, Finset.sum_range_succ,
          show s + (n - s + 1) = n + 1 by omega], Finset.sum_add_distrib, add_assoc]
    conv_lhs => arg 2; rw [← Finset.sum_range_succ]

/-- Factorial expansion
`A_n(x, y; p, q) = ∑_{s = 0}^n C(n, s) s! (x + s) A_{n - s}(x + s, y; p - 1, q)` when
`x + s ≠ 0` for all `0 ≤ s ≤ n`. -/
theorem abelSum_expand (n : ℕ) {x : ℝ} (y : ℝ) (p q : ℤ) (hx : ∀ s ≤ n, x + (s : ℝ) ≠ 0) :
    abelSum n x y p q = ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * (s.factorial : ℝ) *
      (x + (s : ℝ)) * abelSum (n - s) (x + (s : ℝ)) y (p - 1) q := by
  simp_rw [abelSum_def, Finset.mul_sum]
  let G : ℕ → ℕ → ℝ := fun s k ↦ (n.choose s : ℝ) * (s.factorial : ℝ) * (x + (s : ℝ)) *
    (((n - s).choose (k - s) : ℝ) * (x + (k : ℝ)) ^ ((k : ℤ) - (s : ℤ) + (p - 1)) *
      (y + (n : ℝ) - (k : ℝ)) ^ ((n : ℤ) - (k : ℤ) + q))
  have hrhs : ∀ s ∈ Finset.range (n + 1), ∀ t ∈ Finset.range (n - s + 1),
      (n.choose s : ℝ) * (s.factorial : ℝ) * (x + (s : ℝ)) * (((n - s).choose t : ℝ) *
        (x + (s : ℝ) + (t : ℝ)) ^ ((t : ℤ) + (p - 1)) *
        (y + ((n - s : ℕ) : ℝ) - (t : ℝ)) ^ (((n - s : ℕ) : ℤ) - (t : ℤ) + q)) =
      G s (s + t) := fun s hs t _ ↦ by
    have hle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); dsimp only [G]
    rw [Nat.add_sub_cancel_left, Nat.cast_sub hle, Nat.cast_sub hle,
      show x + (s : ℝ) + (t : ℝ) = x + ((s + t : ℕ) : ℝ) by push_cast; ring,
      show (t : ℤ) + (p - 1) = ((s + t : ℕ) : ℤ) - (s : ℤ) + (p - 1) by push_cast; ring,
      show y + ((n : ℝ) - (s : ℝ)) - (t : ℝ) = y + (n : ℝ) - ((s + t : ℕ) : ℝ) by push_cast; ring,
      show (n : ℤ) - (s : ℤ) - (t : ℤ) + q = (n : ℤ) - ((s + t : ℕ) : ℤ) + q by push_cast; ring]
  rw [Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl (hrhs s hs), sum_triangle_shift]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hxk : x + (k : ℝ) ≠ 0 := hx k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  let f : ℕ → ℝ := fun s ↦ (k.descFactorial s : ℝ) * (x + (k : ℝ)) ^ (k + 1 - s)
  have htel : (∑ s ∈ Finset.range (k + 1), (k.descFactorial s : ℝ) * (x + (s : ℝ)) *
      (x + (k : ℝ)) ^ (k - s)) = (x + (k : ℝ)) ^ (k + 1) := by
    rw [Finset.sum_congr rfl fun s hs ↦ (by
      have hle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); dsimp only [f]
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle,
        show k + 1 - s = k - s + 1 by omega, show k + 1 - (s + 1) = k - s by omega, pow_succ]
      ring : (k.descFactorial s : ℝ) * (x + (s : ℝ)) * (x + (k : ℝ)) ^ (k - s) = f s - f (s + 1)),
      Finset.sum_range_sub']; simp [f]
  have hterm : ∀ s ∈ Finset.range (k + 1), G s k = ((n.choose k : ℝ) * (x + (k : ℝ)) ^ (p - 1) *
      (y + (n : ℝ) - (k : ℝ)) ^ ((n : ℤ) - (k : ℤ) + q)) *
      ((k.descFactorial s : ℝ) * (x + (s : ℝ)) * (x + (k : ℝ)) ^ (k - s)) := fun s hs ↦ by
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hcomb : (n.choose s : ℝ) * (s.factorial : ℝ) * ((n - s).choose (k - s) : ℝ) =
        (n.choose k : ℝ) * (k.descFactorial s : ℝ) := by exact_mod_cast (by
      rw [mul_right_comm, ← Nat.choose_mul hsk, Nat.descFactorial_eq_factorial_mul_choose]; ring)
    have hzpow : (x + (k : ℝ)) ^ ((k : ℤ) - (s : ℤ) + (p - 1)) =
        (x + (k : ℝ)) ^ (k - s) * (x + (k : ℝ)) ^ (p - 1) := by
      rw [show (k : ℤ) - (s : ℤ) = ((k - s : ℕ) : ℤ) by omega, zpow_add₀ hxk, zpow_natCast]
    dsimp only [G]; rw [hzpow]
    linear_combination ((x + (s : ℝ)) * (x + (k : ℝ)) ^ (k - s) * (x + (k : ℝ)) ^ (p - 1) *
      (y + (n : ℝ) - (k : ℝ)) ^ ((n : ℤ) - (k : ℤ) + q)) * hcomb
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htel]
  have hpow : (x + (k : ℝ)) ^ (p - 1) * (x + (k : ℝ)) ^ (k + 1) = (x + (k : ℝ)) ^ ((k : ℤ) + p) :=
    by rw [← zpow_natCast (x + (k : ℝ)) (k + 1), ← zpow_add₀ hxk]; congr 1; push_cast; ring
  linear_combination -((n.choose k : ℝ) * (y + (n : ℝ) - (k : ℝ)) ^ ((n : ℤ) - (k : ℤ) + q)) * hpow

private lemma poly_eq_of_pos {f g : ℝ → ℝ} (P Q : Polynomial ℝ) (hP : ∀ z, P.eval z = f z)
    (hQ : ∀ z, Q.eval z = g z) (h : ∀ z : ℝ, 0 < z → f z = g z) (x : ℝ) : f x = g x := by
  rw [← hP x, ← hQ x]; suffices hPQ : P - Q = 0 by
    simpa [Polynomial.eval_sub, sub_eq_zero] using congr_arg (Polynomial.eval x) hPQ
  by_contra hne
  let S : Finset ℝ := (Finset.range ((P - Q).natDegree + 1)).image fun k : ℕ ↦ (k : ℝ) + 1
  have hsub : S ⊆ (P - Q).roots.toFinset := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
      sub_eq_zero, hP, hQ]; exact h ((k : ℝ) + 1) (by positivity)
  have hcard : S.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ hab ↦ by exact_mod_cast add_right_cancel hab),
      Finset.card_range]
  have := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q))); omega

private lemma abelSum_zero_zero_of_pos (n : ℕ) {z : ℝ} (hz : 0 < z) (y : ℝ)
    (h : ∀ k ≤ n, ∀ u : ℝ, 0 < u → abelSum k u y (-1) 0 = u⁻¹ * (u + y + (k : ℝ)) ^ k) :
    abelSum n z y 0 0 = ∑ s ∈ Finset.range (n + 1),
      (n.choose s : ℝ) * (z + y + (n : ℝ)) ^ s * ((n - s).factorial : ℝ) := by
  rw [abelSum_expand n y 0 0 (fun s _ ↦ by positivity), ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hzs : 0 < z + ((n - s : ℕ) : ℝ) := by positivity
  rw [show n + 1 - 1 - s = n - s by omega, show (0 : ℤ) - 1 = -1 by ring, Nat.sub_sub_self hle,
    h s hle _ hzs, Nat.choose_symm hle, Nat.cast_sub hle,
    show z + ((n : ℝ) - (s : ℝ)) + y + (s : ℝ) = z + y + (n : ℝ) by ring]
  field_simp [(by rw [← Nat.cast_sub hle]; exact hzs.ne' : z + ((n : ℝ) - (s : ℝ)) ≠ 0)]

/-- Closed-form Abel identity `A_n(x, y; -1, 0) = x⁻¹ (x + y + n)^n` for `x ≠ 0`. -/
theorem abelSum_neg_one_zero (n : ℕ) {x : ℝ} (y : ℝ) (hx : x ≠ 0) :
    abelSum n x y (-1) 0 = x⁻¹ * (x + y + (n : ℝ)) ^ n := by
  have hpos : ∀ k : ℕ, ∀ u : ℝ, 0 < u → ∀ w : ℝ,
      abelSum k u w (-1) 0 = u⁻¹ * (u + w + (k : ℝ)) ^ k := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · intro u _ w; simp [abelSum_def]
      · intro u hu w
        have hstep : abelSum m u (w + 1) (-1) 1 = (u + w + ((m + 1 : ℕ) : ℝ)) *
            abelSum m u (w + 1) (-1) 0 - abelSum m u (w + 1) 0 0 := by
          rw [abelSum_def, abelSum_def, abelSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hle : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hz1 : (u + (s : ℝ)) ^ (s : ℤ) = (u + (s : ℝ)) * (u + (s : ℝ)) ^ ((s : ℤ) + -1) := by
            rw [← zpow_one_add₀ (by positivity : u + (s : ℝ) ≠ 0)]; congr 1; ring
          have hzw : (w + 1 + (m : ℝ) - (s : ℝ)) ^ ((m : ℤ) - (s : ℤ) + 1) = (w + 1 + (m : ℝ) -
              (s : ℝ)) * (w + 1 + (m : ℝ) - (s : ℝ)) ^ ((m : ℤ) - (s : ℤ)) := by
            rw [show (m : ℤ) - (s : ℤ) + 1 = ((m - s + 1 : ℕ) : ℤ) by omega,
              show (m : ℤ) - (s : ℤ) = ((m - s : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast,
              pow_succ']
          simp only [add_zero]; rw [hz1, hzw]; push_cast; ring
        have hzz : abelSum m u (w + 1) 0 0 = abelSum m (u + 1) w 0 0 := by
          rw [abelSum_zero_zero_of_pos m hu (w + 1) fun r _ v hv ↦ ih r (by omega) v hv (w + 1),
            abelSum_zero_zero_of_pos m (by positivity : 0 < u + 1) w
              fun r _ v hv ↦ ih r (by omega) v hv w]
          exact Finset.sum_congr rfl fun s _ ↦ by
            rw [show u + (w + 1) + (m : ℝ) = u + 1 + w + (m : ℝ) by ring]
        rw [abelSum_rec (Nat.le_add_left 1 m) u w (-1) 0, Nat.add_sub_cancel, zero_add,
          neg_add_cancel, hstep, hzz, sub_add_cancel, ih m (Nat.lt_succ_self m) u hu (w + 1),
          show u + (w + 1) + (m : ℝ) = u + w + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          pow_succ']; ring
  rcases n with _ | m
  · simp [abelSum_def]
  · let P : Polynomial ℝ := Polynomial.C ((y + ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) +
      ∑ s ∈ Finset.range (m + 1), Polynomial.C ((m + 1).choose (s + 1) : ℝ) * Polynomial.X *
        (Polynomial.X + Polynomial.C ((s + 1 : ℕ) : ℝ)) ^ s *
        Polynomial.C ((y + ((m + 1 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ (m - s))
    let Q : Polynomial ℝ := (Polynomial.X + Polynomial.C (y + ((m + 1 : ℕ) : ℝ))) ^ (m + 1)
    have hevP : ∀ {z : ℝ}, z ≠ 0 → P.eval z = z * abelSum (m + 1) z y (-1) 0 := fun {z} hz ↦ by
      rw [abelSum_def, Finset.sum_range_succ', mul_add, ← Polynomial.coe_evalRingHom]
      simp only [P, map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [add_comm ((y + ((m + 1 : ℕ) : ℝ)) ^ (m + 1))]; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have := Finset.mem_range.mp hs
        rw [show ((s + 1 : ℕ) : ℤ) + -1 = (s : ℤ) by push_cast; ring,
          show ((m + 1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) + 0 = ((m - s : ℕ) : ℤ) by omega,
          zpow_natCast, zpow_natCast]; push_cast; ring
      · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
          sub_zero, zero_add, zpow_natCast]
        rw [zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have hevQ : ∀ z : ℝ, Q.eval z = (z + y + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := fun z ↦ by
      rw [← Polynomial.coe_evalRingHom]; simp [Q, add_assoc]
    refine (eq_inv_mul_iff_mul_eq₀ hx).mpr ?_; rw [← hevP hx]
    exact poly_eq_of_pos P Q (fun _ ↦ rfl) hevQ (fun z hz ↦ by
      rw [hevP hz.ne', hpos _ z hz y, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]) x

/-- Closed-form Abel identity `A_n(x, y; -1, -1) = (x⁻¹ + y⁻¹) (x + y + n)^(n - 1)` when `x ≠ 0`,
`y ≠ 0`, and either `1 ≤ n` or `x + y + n ≠ 0`. -/
theorem abelSum_neg_one_neg_one (n : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : 1 ≤ n ∨ x + y + (n : ℝ) ≠ 0) :
    abelSum n x y (-1) (-1) = (x⁻¹ + y⁻¹) * (x + y + (n : ℝ)) ^ ((n : ℤ) - 1) := by
  rcases n with _ | m
  · rcases hxy with hn | hsum
    · omega
    · simp only [abelSum_def, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
        Nat.cast_one, one_mul, Nat.cast_zero, add_zero, sub_zero, zpow_neg_one]
      rw [zero_sub, zpow_neg_one]; field_simp [hx, hy, (by simpa using hsum : x + y ≠ 0)]; ring
  · rw [abelSum_rec (Nat.succ_le_succ (Nat.zero_le m)) x y (-1) (-1), Nat.succ_sub_one,
      neg_add_cancel, abelSum_neg_one_zero m (y + 1) hx, abelSum_symm m (x + 1) y 0 (-1),
      abelSum_neg_one_zero m (x + 1) hy, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
      zpow_natCast, show x + (y + 1) + (m : ℝ) = x + y + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
      show y + (x + 1) + (m : ℝ) = x + y + ((m + 1 : ℕ) : ℝ) by push_cast; ring]; ring

/-- Semi-closed Abel identity `A_n(x, y; 0, 0) = ∑_{s = 0}^n C(n, s) (x + y + n)^s (n - s)!`. -/
theorem abelSum_zero_zero (n : ℕ) (x y : ℝ) :
    abelSum n x y 0 0 = ∑ s ∈ Finset.range (n + 1),
      (n.choose s : ℝ) * (x + y + (n : ℝ)) ^ s * ((n - s).factorial : ℝ) :=
  poly_eq_of_pos (f := fun z ↦ abelSum n z y 0 0)
    (g := fun z ↦ ∑ s ∈ Finset.range (n + 1),
      (n.choose s : ℝ) * (z + y + (n : ℝ)) ^ s * ((n - s).factorial : ℝ))
    (∑ s ∈ Finset.range (n + 1), Polynomial.C (n.choose s : ℝ) *
      (Polynomial.X + Polynomial.C (s : ℝ)) ^ s * Polynomial.C ((y + (n : ℝ) - (s : ℝ)) ^ (n - s)))
    (∑ s ∈ Finset.range (n + 1), Polynomial.C (n.choose s : ℝ) *
      (Polynomial.X + Polynomial.C (y + (n : ℝ))) ^ s * Polynomial.C ((n - s).factorial : ℝ))
    (fun z ↦ by
      rw [abelSum_def, ← Polynomial.coe_evalRingHom]
      simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun s hs ↦ ?_; have := Finset.mem_range.mp hs
      rw [add_zero, add_zero, show (n : ℤ) - (s : ℤ) = ((n - s : ℕ) : ℤ) by omega,
        zpow_natCast, zpow_natCast])
    (fun z ↦ by rw [← Polynomial.coe_evalRingHom]; simp [map_sum, add_assoc])
    (fun z hz ↦ abelSum_zero_zero_of_pos n hz y fun k _ _ hu ↦ abelSum_neg_one_zero k y hu.ne') x

/-- Semi-closed Abel identity
`A_n(x, y; -1, 1) = x⁻¹ ∑_{s = 0}^n C(n, s) (x + y + n)^s (y + n - s) (n - s)!` for `x ≠ 0`. -/
theorem abelSum_neg_one_one (n : ℕ) {x : ℝ} (y : ℝ) (hx : x ≠ 0) :
    abelSum n x y (-1) 1 = x⁻¹ * ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) *
      (x + y + (n : ℝ)) ^ s * (y + (n : ℝ) - (s : ℝ)) * ((n - s).factorial : ℝ) :=
  poly_eq_of_pos (f := fun z ↦ abelSum n x z (-1) 1)
    (g := fun z ↦ x⁻¹ * ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) *
      (x + z + (n : ℝ)) ^ s * (z + (n : ℝ) - (s : ℝ)) * ((n - s).factorial : ℝ))
    (∑ s ∈ Finset.range (n + 1), Polynomial.C ((n.choose s : ℝ) * (x + (s : ℝ)) ^ ((s : ℤ) + -1)) *
      (Polynomial.X + Polynomial.C ((n : ℝ) - (s : ℝ))) ^ (n - s + 1))
    (Polynomial.C x⁻¹ * ∑ s ∈ Finset.range (n + 1), Polynomial.C (n.choose s : ℝ) *
      (Polynomial.X + Polynomial.C (x + (n : ℝ))) ^ s *
      (Polynomial.X + Polynomial.C ((n : ℝ) - (s : ℝ))) * Polynomial.C ((n - s).factorial : ℝ))
    (fun z ↦ by
      rw [abelSum_def, ← Polynomial.coe_evalRingHom]
      simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun s hs ↦ ?_; have := Finset.mem_range.mp hs
      rw [show (n : ℤ) - (s : ℤ) + 1 = ((n - s + 1 : ℕ) : ℤ) by omega, zpow_natCast,
        show z + ((n : ℝ) - (s : ℝ)) = z + (n : ℝ) - (s : ℝ) by ring])
    (fun z ↦ by
      rw [← Polynomial.coe_evalRingHom]
      simp only [map_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact congr_arg _ (Finset.sum_congr rfl fun s _ ↦ by
        rw [show z + (x + (n : ℝ)) = x + z + (n : ℝ) by ring,
          show z + ((n : ℝ) - (s : ℝ)) = z + (n : ℝ) - (s : ℝ) by ring]))
    (fun z hz ↦ by
      rw [abelSum_symm n x z (-1) 1, abelSum_expand n x 1 (-1) (fun s _ ↦ by positivity),
        Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [show n + 1 - 1 - s = n - s by omega, sub_self, Nat.sub_sub_self hle,
        abelSum_symm s (z + ((n - s : ℕ) : ℝ)) x 0 (-1),
        abelSum_neg_one_zero s (z + ((n - s : ℕ) : ℝ)) hx, Nat.choose_symm hle, Nat.cast_sub hle,
        show x + (z + ((n : ℝ) - (s : ℝ))) + (s : ℝ) = x + z + (n : ℝ) by ring]; ring) y

/-! ### Continuity-corrected Poisson median asymptotic -/

private noncomputable def poissonCdfSum (n : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * ∑ s ∈ Finset.range (n + 1), x ^ s / (s.factorial : ℝ)

private noncomputable def stirlingRatio (n : ℕ) : ℝ :=
  (n : ℝ) ^ n * Real.exp (-(n : ℝ)) * Real.sqrt (n : ℝ) / (n.factorial : ℝ)

private lemma tendsto_const_div_sqrt (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b x : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t) (hnonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ f' t) :
    f 0 ≤ f x :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hnonneg t (interior_subset ht))
    ⟨le_rfl, hx0.trans hxb⟩ ⟨hx0, hxb⟩ hx0

private lemma one_sub_poissonCdfSum_eq {n : ℕ} (hn : 1 ≤ n) :
    1 - poissonCdfSum n (n : ℝ) = stirlingRatio n * ∫ y in (0 : ℝ)..Real.sqrt (n : ℝ),
      ((1 - y / Real.sqrt (n : ℝ)) * Real.exp (y / Real.sqrt (n : ℝ))) ^ n := by
  let s : ℝ := Real.sqrt (n : ℝ); let H : ℝ → ℝ := fun y ↦ poissonCdfSum n ((n : ℝ) - s * y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hs_sq : s * s = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hdF : ∀ x : ℝ, HasDerivAt (poissonCdfSum n)
      (-(Real.exp (-x) * (x ^ n / (n.factorial : ℝ)))) x := fun x ↦ by
    have hsum : HasDerivAt (fun z : ℝ ↦ ∑ s ∈ Finset.range (n + 1), z ^ s / (s.factorial : ℝ))
        (∑ t ∈ Finset.range n, x ^ t / (t.factorial : ℝ)) x := by
      rw [show (fun z : ℝ ↦ ∑ s ∈ Finset.range (n + 1), z ^ s / (s.factorial : ℝ)) =
          fun z : ℝ ↦ (∑ t ∈ Finset.range n, z ^ (t + 1) / ((t + 1).factorial : ℝ)) + 1 by
        ext z; rw [Finset.sum_range_succ']; simp]
      refine (HasDerivAt.fun_sum fun t _ ↦ ?_).add_const 1
      refine (((hasDerivAt_id' x).pow (t + 1)).div_const ((t + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)]
    exact ((by simpa using ((hasDerivAt_id' x).neg).exp :
      HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-x)) x).mul hsum).congr_deriv
      (by rw [Finset.sum_range_succ]; ring)
  have hd : ∀ y : ℝ, HasDerivAt H (stirlingRatio n * ((1 - y / s) * Real.exp (y / s)) ^ n) y :=
    fun y ↦ by
      refine ((hdF ((n : ℝ) - s * y)).comp y
        (by simpa using ((hasDerivAt_id' y).const_mul s).const_sub (n : ℝ))).congr_deriv ?_
      have hns : (n : ℝ) - s * y = (n : ℝ) * (1 - y / s) := by
        rw [mul_sub, mul_one, ← hs_sq]; field_simp [hs_pos.ne']
      have hexp : Real.exp (-((n : ℝ) - s * y)) = Real.exp (-(n : ℝ)) * Real.exp (y / s) ^ n := by
        rw [show -((n : ℝ) - s * y) = -(n : ℝ) + (n : ℝ) * (y / s) by
            rw [← hs_sq]; field_simp [hs_pos.ne']; ring, Real.exp_add, Real.exp_nat_mul]
      dsimp only [stirlingRatio, s] at *; rw [hexp, hns, mul_pow, mul_pow]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun y _ ↦ hd y) (Continuous.intervalIntegrable (by fun_prop) 0 s)
  rw [show H s = 1 by dsimp only [H, poissonCdfSum]; rw [hs_sq, sub_self, neg_zero, Real.exp_zero,
      one_mul, Finset.sum_range_succ', Finset.sum_eq_zero (fun _ _ ↦ by simp)]; simp,
    show H 0 = poissonCdfSum n (n : ℝ) by simp [H], intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

private lemma phi_and_log_bounds :
    (∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → 0 ≤ (1 - v) * Real.exp (v + v ^ 2 / 2) ∧
      (1 - v) * Real.exp (v + v ^ 2 / 2) ≤ 1 ∧ 1 - (1 - v) * Real.exp (v + v ^ 2 / 2) ≤ 3 * v ^ 3) ∧
    (∀ {v : ℝ}, 0 ≤ v → v ≤ 1 / 2 → -(v ^ 3 / 3 + v ^ 4 / 2) ≤ Real.log (1 - v) + v + v ^ 2 / 2 ∧
      Real.log (1 - v) + v + v ^ 2 / 2 ≤ -v ^ 3 / 3) := by
  refine ⟨fun {v} hv0 hv1 ↦ ?_, fun {v} hv0 hv ↦ ?_⟩
  · let φ : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (t + t ^ 2 / 2)
    have hdφ : ∀ t : ℝ, HasDerivAt φ (-t ^ 2 * Real.exp (t + t ^ 2 / 2)) t := fun t ↦
      ((by simpa using (hasDerivAt_id' t).const_sub 1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) t).mul
        (by convert (hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2) using 1
            ring : HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2) (1 + t) t).exp).congr_deriv (by ring)
    have hle1 := le_of_hasDerivAt_nonneg (f := fun t ↦ -φ t) hv0 hv1
      (fun t _ ↦ (hdφ t).neg) (fun t _ ↦ by rw [neg_mul_eq_neg_mul, neg_neg]; positivity)
    have hexp32 : Real.exp (3 / 2) ≤ 9 := by
      have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
      have hexp12 : Real.exp (1 / 2) ≤ 2 := by
        nlinarith [Real.add_one_le_exp (-1 / 2), Real.exp_pos (1 / 2 : ℝ)]
      rw [show Real.exp (3 / 2) = Real.exp (1 / 2) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_nonneg (1 / 2 : ℝ), sq_nonneg (Real.exp (1 / 2) - 2)]
    have hle3 := le_of_hasDerivAt_nonneg (f := fun t ↦ 3 * t ^ 3 + φ t - 1)
      (f' := fun t ↦ t ^ 2 * (9 - Real.exp (t + t ^ 2 / 2))) hv0 hv1
      (fun t _ ↦ ((((hasDerivAt_id' t).pow 3).const_mul 3).add (hdφ t) |>.sub_const 1).congr_deriv
        (by ring)) (fun t ht ↦ mul_nonneg (sq_nonneg t) (by
        linarith [Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2] : t + t ^ 2 / 2 ≤ 3 / 2)]))
    dsimp only [φ] at hle1 hle3; norm_num at hle1 hle3
    exact ⟨mul_nonneg (by linarith) (Real.exp_nonneg _), by linarith, by linarith⟩
  · let L : ℝ → ℝ := fun t ↦ Real.log (1 - t) + (t + t ^ 2 / 2 + t ^ 3 / 3)
    have hdL : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt L (-t ^ 3 / (1 - t)) t := fun t ht ↦ by
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 - z)) (-1 / (1 - t)) t :=
        (((hasDerivAt_id' t).const_sub 1).log hpos.ne').congr_deriv (by ring)
      have hpoly : HasDerivAt (fun z : ℝ ↦ z + z ^ 2 / 2 + z ^ 3 / 3) (1 + t + t ^ 2) t :=
        (((hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2)).add
          (((hasDerivAt_id' t).pow 3).div_const 3)).congr_deriv (by ring)
      exact (hlog.add hpoly).congr_deriv (by field_simp [hpos.ne']; ring)
    have h1 := le_of_hasDerivAt_nonneg (f := fun t ↦ -L t) hv0 hv (fun t ht ↦ (hdL t ht).neg)
      (fun t ht ↦ by
        rw [neg_div, neg_neg]; exact div_nonneg (pow_nonneg ht.1 3) (by linarith [ht.2]))
    have h2 := le_of_hasDerivAt_nonneg (f := fun t ↦ L t + t ^ 4 / 2)
      (f' := fun t ↦ t ^ 3 * (1 - 2 * t) / (1 - t)) hv0 hv
      (fun t ht ↦ by
        have hpos : 0 < 1 - t := by linarith [ht.2]
        have h4 : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 2) (2 * t ^ 3) t :=
          (((hasDerivAt_id' t).pow 4).div_const 2).congr_deriv (by ring)
        exact ((hdL t ht).add h4).congr_deriv (by field_simp [hpos.ne']; ring))
      (fun t ht ↦ div_nonneg (mul_nonneg (pow_nonneg ht.1 3) (by linarith [ht.2]))
        (by linarith [ht.2]))
    dsimp only [L] at h1 h2; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩

private lemma sqrt_two_pi_eq : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show 2 * Real.pi = 4 * (Real.pi / 2) by ring, Real.sqrt_mul (by norm_num), h4]

private lemma gaussian_cubic_integrable_and_val :
    IntegrableOn (fun y : ℝ ↦ (y + 3 * y ^ 3) * Real.exp (-y ^ 2 / 2)) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), -(y ^ 3 / 3) * Real.exp (-y ^ 2 / 2) = -2 / 3 := by
  have hexp_lim : Tendsto (fun y : ℝ ↦ (3 * y ^ 2 + 7) * Real.exp (-y ^ 2 / 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul 80)
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Ici_mem_atTop (2 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith [Set.mem_Ici.mp hy]
    have h2 : (y ^ 2 / 4) ^ 2 ≤ Real.exp (y ^ 2 / 2) := by
      rw [show Real.exp (y ^ 2 / 2) = Real.exp (y ^ 2 / 4) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (y ^ 2 / 4)]) 2
    have h3 : Real.exp (-y ^ 2 / 2) ≤ 16 / y ^ 4 := by
      have : Real.exp (-y ^ 2 / 2) * Real.exp (y ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos (-y ^ 2 / 2)]
    calc (3 * y ^ 2 + 7) * Real.exp (-y ^ 2 / 2) ≤ (5 * y ^ 2) * (16 / y ^ 4) :=
          mul_le_mul (by nlinarith [Set.mem_Ici.mp hy]) h3 (Real.exp_nonneg _) (by positivity)
      _ = 80 * (y ^ 2)⁻¹ := by field_simp [hy_pos.ne']; ring
  have hexp_d : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      (-y * Real.exp (-y ^ 2 / 2)) y := fun y ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-y) y := by
      convert (((hasDerivAt_id' y).pow 2).fun_neg.div_const 2) using 1; ring
    simpa [mul_comm] using harg.exp
  have hdom : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun t : ℝ ↦ -((3 * t ^ 2 + 7) * Real.exp (-t ^ 2 / 2)))
      ((y + 3 * y ^ 3) * Real.exp (-y ^ 2 / 2)) y := fun y _ ↦
    (((((hasDerivAt_id' y).pow 2).const_mul 3 |>.add_const 7).mul (hexp_d y)).neg).congr_deriv
      (by dsimp only [Pi.pow_apply, id_eq]; ring)
  have hd3 : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -((t ^ 2 + 2) * Real.exp (-t ^ 2 / 2)))
      (y ^ 3 * Real.exp (-y ^ 2 / 2)) y := fun y _ ↦
    (((by simpa using ((hasDerivAt_id' y).pow 2).add_const 2 :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2) (2 * y) y).mul (hexp_d y)).neg).congr_deriv (by ring)
  have ht3 : Tendsto (fun y : ℝ ↦ -((y ^ 2 + 2) * Real.exp (-y ^ 2 / 2))) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun y ↦ by nlinarith [sq_nonneg y, Real.exp_nonneg (-y ^ 2 / 2)])).neg
  have hval3 : ∫ y in Set.Ioi (0 : ℝ), y ^ 3 * Real.exp (-y ^ 2 / 2) = 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd3
      (fun y hy ↦ by positivity [Set.mem_Ioi.mp hy]) ht3
    norm_num at h; exact h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hdom (fun y hy ↦ by positivity [Set.mem_Ioi.mp hy])
    (by simpa using hexp_lim.neg), ?_⟩
  rw [show (fun y : ℝ ↦ -(y ^ 3 / 3) * Real.exp (-y ^ 2 / 2)) =
      fun y : ℝ ↦ (-1 / 3 : ℝ) * (y ^ 3 * Real.exp (-y ^ 2 / 2)) by ext y; ring,
    MeasureTheory.integral_const_mul, hval3]; ring

private lemma poisson_pointwise_limit {y : ℝ} (hy0 : 0 < y) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ((Set.Ioc 0 (Real.sqrt (n : ℝ))).indicator
      (fun z ↦ ((1 - z / Real.sqrt (n : ℝ)) * Real.exp (z / Real.sqrt (n : ℝ))) ^ n) y -
      Real.exp (-y ^ 2 / 2))) atTop (𝓝 (-(y ^ 3 / 3) * Real.exp (-y ^ 2 / 2))) := by
  have hev_y : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) ∧ y / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
    filter_upwards [Ici_mem_atTop (Nat.ceil ((2 * y) ^ 2) + 1)] with n hn
    have hnR : (2 * y) ^ 2 < (n : ℝ) := by
      have : (Nat.ceil ((2 * y) ^ 2) : ℝ) < (n : ℝ) := by exact_mod_cast (Set.mem_Ici.mp hn)
      linarith [Nat.le_ceil ((2 * y) ^ 2)]
    have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (2 * y)])
    have h2y : 2 * y ≤ Real.sqrt (n : ℝ) :=
      (Real.le_sqrt (by positivity) (by nlinarith [sq_nonneg (2 * y)])).mpr hnR.le
    exact ⟨hs_pos, by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith⟩
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * (Real.log (1 - y / Real.sqrt (n : ℝ)) +
    y / Real.sqrt (n : ℝ) + (y / Real.sqrt (n : ℝ)) ^ 2 / 2)
  have hsu : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * u n) atTop (𝓝 (-(y ^ 3 / 3))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa using (tendsto_const_nhds (x := -(y ^ 3 / 3))).sub
          (tendsto_const_div_sqrt (y ^ 4 / 2))) tendsto_const_nhds ?_ ?_
    · filter_upwards [hev_y] with n ⟨hs_pos, hv⟩; dsimp only [u]; set s := Real.sqrt (n : ℝ)
      have hb := mul_le_mul_of_nonneg_left (phi_and_log_bounds.2 (by positivity) hv).1
        (mul_nonneg hs_pos.le (Nat.cast_nonneg n))
      have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsimp : s * (n : ℝ) * (-((y / s) ^ 3 / 3 + (y / s) ^ 4 / 2)) =
          -(y ^ 3 / 3) - (y ^ 4 / 2) / s := by rw [← hsq]; field_simp [hs_pos.ne']; ring
      linarith
    · filter_upwards [hev_y] with n ⟨hs_pos, hv⟩; dsimp only [u]; set s := Real.sqrt (n : ℝ)
      have hb := mul_le_mul_of_nonneg_left (phi_and_log_bounds.2 (by positivity) hv).2
        (mul_nonneg hs_pos.le (Nat.cast_nonneg n))
      have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsimp : s * (n : ℝ) * (-(y / s) ^ 3 / 3) = -(y ^ 3 / 3) := by
        rw [← hsq]; field_simp [hs_pos.ne']
      linarith
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (Real.exp (u n) - 1))
      atTop (𝓝 (-(y ^ 3 / 3))) := by
    have hexp_le : ∀ {w : ℝ}, w ≤ 0 → Real.exp w - 1 ≤ w + w ^ 2 / 2 := fun {w} hw ↦ by
      have hd : ∀ t : ℝ, HasDerivAt (fun z ↦ z ^ 2 / 2 - z - (Real.exp (-z) - 1))
          (t - 1 + Real.exp (-t)) t := fun t ↦
        (((((hasDerivAt_id' t).pow 2).div_const 2).sub (hasDerivAt_id' t)).sub
          (by simpa using (((hasDerivAt_id' t).neg).exp).sub_const 1)).congr_deriv (by ring)
      have h0 := le_of_hasDerivAt_nonneg (neg_nonneg.mpr hw) le_rfl (fun t _ ↦ hd t)
        (fun t _ ↦ by linarith [Real.add_one_le_exp (-t)])
      norm_num at h0; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsu
      (by simpa using hsu.add ((hsu.pow 2).mul (tendsto_const_div_sqrt (1 / 2)))) ?_ ?_
    · filter_upwards [hev_y] with n ⟨hs_pos, _⟩
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u n)]) hs_pos.le
    · filter_upwards [hev_y] with n ⟨hs_pos, hv⟩
      have hu_le : u n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
        ((phi_and_log_bounds.2 (by positivity) hv).2.trans
          (by nlinarith [pow_nonneg (by positivity : 0 ≤ y / Real.sqrt (n : ℝ)) 3]))
      set s := Real.sqrt (n : ℝ); have hle := mul_le_mul_of_nonneg_left (hexp_le hu_le) hs_pos.le
      have hrew : s * (u n + u n ^ 2 / 2) = s * u n + (s * u n) ^ 2 * ((1 / 2 : ℝ) / s) := by
        field_simp [hs_pos.ne']
      linarith
  refine (hexp_lim.mul_const (Real.exp (-y ^ 2 / 2))).congr' ?_
  filter_upwards [hev_y] with n ⟨hs_pos, hv⟩; dsimp only [u]; set s := Real.sqrt (n : ℝ)
  have hys : y ≤ s := by
    have := (div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 2)).mp hv; linarith
  have hv_lt : 0 < 1 - y / s := by linarith
  rw [Set.indicator_of_mem (⟨hy0, hys⟩ : y ∈ Set.Ioc 0 s)]
  have hexp_u : Real.exp ((n : ℝ) * (Real.log (1 - y / s) + y / s + (y / s) ^ 2 / 2)) *
      Real.exp (-y ^ 2 / 2) = ((1 - y / s) * Real.exp (y / s)) ^ n := by
    have hny : (n : ℝ) * ((y / s) ^ 2 / 2) - y ^ 2 / 2 = 0 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp [hs_pos.ne']; ring
    rw [← Real.exp_add, show (n : ℝ) * (Real.log (1 - y / s) + y / s + (y / s) ^ 2 / 2) +
        -y ^ 2 / 2 = (n : ℝ) * (Real.log (1 - y / s) + y / s) +
          ((n : ℝ) * ((y / s) ^ 2 / 2) - y ^ 2 / 2) by ring,
      hny, add_zero, Real.exp_nat_mul, Real.exp_add, Real.exp_log hv_lt, mul_pow]
  linear_combination s * hexp_u

private lemma scaled_poisson_integral_asymptotic :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * ((∫ y in (0 : ℝ)..Real.sqrt (n : ℝ),
      ((1 - y / Real.sqrt (n : ℝ)) * Real.exp (y / Real.sqrt (n : ℝ))) ^ n) -
      Real.sqrt (Real.pi / 2))) atTop (𝓝 (-2 / 3)) := by
  let F : ℕ → ℝ → ℝ := fun n y ↦ Real.sqrt (n : ℝ) * ((Set.Ioc 0 (Real.sqrt (n : ℝ))).indicator
    (fun z ↦ ((1 - z / Real.sqrt (n : ℝ)) * Real.exp (z / Real.sqrt (n : ℝ))) ^ n) y -
    Real.exp (-y ^ 2 / 2))
  have hgauss : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) = Real.sqrt (Real.pi / 2) := by
    have h := integral_gaussian_Ioi (1 / 2 : ℝ)
    rwa [show (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = fun y ↦ Real.exp (-y ^ 2 / 2) by
        ext y; ring_nf, show Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 = Real.sqrt (Real.pi / 2) by
        rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, sqrt_two_pi_eq]; ring] at h
  have hint_gauss : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun y _ ↦ by ring_nf) measurableSet_Ioi
  have hcubic := gaussian_cubic_integrable_and_val
  have hdct : Tendsto (fun n : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), F n y) atTop
      (𝓝 (∫ y in Set.Ioi (0 : ℝ), -(y ^ 3 / 3) * Real.exp (-y ^ 2 / 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (y + 3 * y ^ 3) * Real.exp (-y ^ 2 / 2)) ?_ ?_ hcubic.1 ?_
    · refine Eventually.of_forall fun n ↦ AEStronglyMeasurable.const_mul ?_ _
      exact (((by fun_prop : Continuous fun z : ℝ ↦ ((1 - z / Real.sqrt (n : ℝ)) *
        Real.exp (z / Real.sqrt (n : ℝ))) ^ n).aestronglyMeasurable.indicator
        measurableSet_Ioc).sub (by fun_prop : Continuous fun y : ℝ ↦
        Real.exp (-y ^ 2 / 2)).aestronglyMeasurable)
    · filter_upwards [Ici_mem_atTop 1] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := Set.mem_Ioi.mp hy; dsimp only [F]; set s := Real.sqrt (n : ℝ)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Set.mem_Ici.mp hn)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
      have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      by_cases hys : y ≤ s
      · rw [Set.indicator_of_mem (⟨hy0, hys⟩ : y ∈ Set.Ioc 0 s)]
        have hphi := phi_and_log_bounds.1 (by positivity : 0 ≤ y / s) ((div_le_one hs_pos).mpr hys)
        have hexp_eq : Real.exp (y / s + (y / s) ^ 2 / 2) ^ n * Real.exp (-y ^ 2 / 2) =
            Real.exp (y / s) ^ n := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1
          have : (n : ℝ) * (y / s) ^ 2 = y ^ 2 := by rw [← hs_sq]; field_simp [hs_pos.ne']
          linarith
        have hpow_le : ∀ m : ℕ, 1 - ((1 - y / s) * Real.exp (y / s + (y / s) ^ 2 / 2)) ^ m ≤
            (m : ℝ) * (1 - (1 - y / s) * Real.exp (y / s + (y / s) ^ 2 / 2)) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m _ =>
            rw [pow_succ]; push_cast
            nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := m) hphi.1 hphi.2.1))
              (sub_nonneg.mpr hphi.2.1)]
        rw [show ((1 - y / s) * Real.exp (y / s)) ^ n - Real.exp (-y ^ 2 / 2) =
            (((1 - y / s) * Real.exp (y / s + (y / s) ^ 2 / 2)) ^ n - 1) * Real.exp (-y ^ 2 / 2) by
            rw [mul_pow, ← hexp_eq, mul_pow]; ring, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hs_pos.le, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
          abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hphi.1 hphi.2.1)), neg_sub]
        have h1 := (hpow_le n).trans (mul_le_mul_of_nonneg_left hphi.2.2 (Nat.cast_nonneg n))
        have h2 : s * ((n : ℝ) * (3 * (y / s) ^ 3)) = 3 * y ^ 3 := by
          rw [← hs_sq]; field_simp [hs_pos.ne']
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hs_pos.le)
          (Real.exp_nonneg (-y ^ 2 / 2))
        rw [h2] at h3; nlinarith [Real.exp_nonneg (-y ^ 2 / 2)]
      · rw [Set.indicator_of_notMem (fun (h : y ∈ Set.Ioc 0 s) ↦ hys h.2), zero_sub,
          Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs_pos.le,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right (by nlinarith [lt_of_not_ge hys, pow_pos hy0 3])
          (Real.exp_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact poisson_pointwise_limit (Set.mem_Ioi.mp hy)
  rw [hcubic.2] at hdct; refine hdct.congr' ?_; filter_upwards [Ici_mem_atTop 1] with n _
  have hg_int : IntegrableOn ((Set.Ioc 0 (Real.sqrt (n : ℝ))).indicator fun z ↦
      ((1 - z / Real.sqrt (n : ℝ)) * Real.exp (z / Real.sqrt (n : ℝ))) ^ n) (Set.Ioi 0) := by
    rw [integrableOn_indicator_iff (μ := volume)
        (measurableSet_Ioc : MeasurableSet (Set.Ioc 0 (Real.sqrt (n : ℝ)))).nullMeasurableSet,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact ((by fun_prop : Continuous fun z : ℝ ↦ ((1 - z / Real.sqrt (n : ℝ)) *
      Real.exp (z / Real.sqrt (n : ℝ))) ^ n).continuousOn.integrableOn_Icc
        (μ := volume)).mono_set Set.Ioc_subset_Icc_self
  dsimp only [F]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hg_int hint_gauss, hgauss,
    MeasureTheory.setIntegral_indicator (μ := volume) measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]

private lemma stirlingRatio_tendsto :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (stirlingRatio n - (Real.sqrt (2 * Real.pi))⁻¹))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_div_sqrt (1 / 12)).neg) tendsto_const_nhds ?_ ?_
  · filter_upwards [Ici_mem_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Set.mem_Ici.mp hn)
    have hup_fac := Real.factorial_lt_stirling_robbins (Set.mem_Ici.mp hn)
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg,
      Real.sqrt_mul (by positivity)] at hup_fac
    set s := Real.sqrt (n : ℝ); set c := Real.sqrt (2 * Real.pi)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos; have hc_pos : 0 < c := by positivity
    have hB_gt : c⁻¹ * Real.exp (-(1 / (12 * (n : ℝ)))) ≤ stirlingRatio n := by
      rw [stirlingRatio, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), Real.exp_neg,
        ← mul_inv, inv_mul_le_iff₀ (mul_pos hc_pos (Real.exp_pos _))]; linarith
    have hc_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀
      ((Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith [Real.two_le_pi]))
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-(1 / (12 * (n : ℝ))))] :
        1 - 1 / (12 * (n : ℝ)) ≤ Real.exp (-(1 / (12 * (n : ℝ))))) (inv_nonneg.mpr hc_pos.le)
    have h2 := mul_nonneg (sub_nonneg.mpr hc_le) (by positivity : (0 : ℝ) ≤ 1 / (12 * (n : ℝ)))
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : -(1 / (12 * (n : ℝ))) ≤ stirlingRatio n - c⁻¹) hs_pos.le
    have hsq : s * (-(1 / (12 * (n : ℝ)))) = -((1 / 12 : ℝ) / s) := by
      have : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le; rw [← this]; field_simp [hs_pos.ne']
    linarith
  · filter_upwards [Ici_mem_atTop 1] with n hn
    have hlow_fac := Real.stirling_robbins_lt_factorial (Set.mem_Ici.mp hn)
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg,
      Real.sqrt_mul (by positivity)] at hlow_fac
    have hle : stirlingRatio n ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [stirlingRatio, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        le_inv_mul_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity :
        (0 : ℝ) ≤ 1 / (12 * (n : ℝ) + 1))) (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) *
          Real.sqrt (n : ℝ) * ((n : ℝ) ^ n * Real.exp (-(n : ℝ))))
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr hle)

/-- Continuity-corrected Edgeworth expansion of the normalized partial exponential sum:
`e^(-n) ∑_{s = 0}^n n^s / s! = 1 / 2 + 2 / (3 √(2 π n)) + o(1 / √n)` as `n → ∞`. -/
theorem exp_neg_mul_sum_pow_div_factorial_asymptotic :
    (fun n : ℕ ↦ Real.exp (-(n : ℝ)) *
        (∑ s ∈ Finset.range (n + 1), (n : ℝ) ^ s / (s.factorial : ℝ)) -
      (1 / 2 + 2 / (3 * Real.sqrt (2 * Real.pi * (n : ℝ)))))
      =o[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ) := by
  let J : ℕ → ℝ := fun n ↦ ∫ y in (0 : ℝ)..Real.sqrt (n : ℝ),
    ((1 - y / Real.sqrt (n : ℝ)) * Real.exp (y / Real.sqrt (n : ℝ))) ^ n
  have hJ_diff := scaled_poisson_integral_asymptotic
  have hJ_lim : Tendsto J atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
    have h1 := (tendsto_const_nhds (x := Real.sqrt (Real.pi / 2))).add
      (hJ_diff.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [add_zero] at h1; refine h1.congr' ?_; filter_upwards [Ici_mem_atTop 1] with n hn
    have hs : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (Set.mem_Ici.mp hn))).ne'
    dsimp only [Function.comp_def, J]; field_simp [hs]; ring
  have hmain : Tendsto (fun n : ℕ ↦
      -(Real.sqrt (n : ℝ) * (stirlingRatio n - (Real.sqrt (2 * Real.pi))⁻¹)) * J n -
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (n : ℝ) * (J n - Real.sqrt (Real.pi / 2))) -
        2 / (3 * Real.sqrt (2 * Real.pi))) atTop (𝓝 0) := by
    convert ((stirlingRatio_tendsto.neg.mul hJ_lim).sub
      (hJ_diff.const_mul (Real.sqrt (2 * Real.pi))⁻¹)).sub
      (tendsto_const_nhds (x := 2 / (3 * Real.sqrt (2 * Real.pi)))) using 2; ring
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hmain.congr' ?_; filter_upwards [Ici_mem_atTop 1] with n hn
    have hs_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (Set.mem_Ici.mp hn))).ne'
    have hcdf := one_sub_poissonCdfSum_eq (Set.mem_Ici.mp hn)
    have hhalf : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / 2) = 1 / 2 := by
      rw [sqrt_two_pi_eq]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2)).ne']
    dsimp only [poissonCdfSum, J] at hcdf ⊢
    rw [show Real.exp (-(n : ℝ)) * ∑ s ∈ Finset.range (n + 1), (n : ℝ) ^ s / (s.factorial : ℝ) =
        1 - stirlingRatio n * J n by dsimp only [J]; linarith,
      Real.sqrt_mul (by positivity) (n : ℝ),
      show (1 - stirlingRatio n * J n -
          (1 / 2 + 2 / (3 * (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ))))) /
          (1 / Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) * (1 / 2 - stirlingRatio n * J n) -
          2 / (3 * Real.sqrt (2 * Real.pi)) by
        field_simp [hs_ne, (by positivity : Real.sqrt (2 * Real.pi) ≠ 0)]; ring]
    linear_combination Real.sqrt (n : ℝ) * hhalf
  · filter_upwards [Ici_mem_atTop 1] with n hn hzero
    exact absurd hzero
      (one_div_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (Set.mem_Ici.mp hn)))).ne'

private lemma poissonMeasure_real_Iic (r : ℝ≥0) (m : ℕ) :
    (poissonMeasure r).real (Set.Iic m) =
      Real.exp (-(r : ℝ)) * ∑ s ∈ Finset.range (m + 1), (r : ℝ) ^ s / (s.factorial : ℝ) := by
  have hrange : ∀ k : ℕ, (poissonMeasure r).real (Finset.range k : Set ℕ) =
      ∑ s ∈ Finset.range k, (poissonMeasure r).real {s} := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (Finset.range (k + 1) : Set ℕ) = {k} ∪ (Finset.range k : Set ℕ) by
          ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_range]
          omega, Finset.sum_range_succ, add_comm,
        measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) MeasurableSet.of_discrete, ih]
  rw [show (Set.Iic m : Set ℕ) = (Finset.range (m + 1) : Set ℕ) by ext k; simp, hrange,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [poissonMeasure_real_singleton, mul_div_assoc]

/-- Continuity-corrected Edgeworth median asymptotic for `poissonMeasure n`:
`(poissonMeasure n).real (Set.Iic n) = 1 / 2 + 2 / (3 √(2 π n)) + o(1 / √n)` as `n → ∞`. -/
theorem poissonMeasure_Iic_self_asymptotic :
    (fun n : ℕ ↦ (poissonMeasure (n : ℝ≥0)).real (Set.Iic n) -
      (1 / 2 + 2 / (3 * Real.sqrt (2 * Real.pi * (n : ℝ)))))
      =o[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ) := by
  simpa [poissonMeasure_real_Iic] using exp_neg_mul_sum_pow_div_factorial_asymptotic

/-- Continuity-corrected Edgeworth median asymptotic for sums of independent unit-rate Poisson
random variables: `P(X_0 + ⋯ + X_{n - 1} ≤ n) = 1 / 2 + 2 / (3 √(2 π n)) + o(1 / √n)`. -/
theorem iid_poisson_sum_le_asymptotic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (fun n : ℕ ↦ P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ n} -
      (1 / 2 + 2 / (3 * Real.sqrt (2 * Real.pi * (n : ℝ)))))
      =o[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ) := by
  have hsum : ∀ n : ℕ, HasLaw (∑ i ∈ Finset.range n, X i) (poissonMeasure (n : ℝ≥0)) P := fun n ↦ by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, Nat.cast_zero]; refine ⟨aemeasurable_const, ?_⟩
      change P.map (fun _ ↦ (0 : ℕ)) = poissonMeasure 0
      rw [Measure.map_const, measure_univ, one_smul]; refine Measure.ext_of_singleton fun k ↦ ?_
      rw [Measure.dirac_apply' 0 MeasurableSet.of_discrete, poissonMeasure_singleton]
      rcases k with _ | k <;> simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      exact (hindep.indepFun_sum_range_succ₀ (fun i ↦ (hlaw i).aemeasurable)
        n).hasLaw_add_poissonMeasure ih (hlaw n)
  have heq : ∀ n : ℕ, P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ n} =
      (poissonMeasure (n : ℝ≥0)).real (Set.Iic n) := fun n ↦ by
    simpa [Finset.sum_apply, Set.Iic] using
      (hsum n).measureReal_eq (p := (· ≤ n)) MeasurableSet.of_discrete
  simpa [heq] using poissonMeasure_Iic_self_asymptotic

/-- Concrete probability space realization of an i.i.d. sequence of `Poisson(1)` random variables
via `Measure.infinitePi`. -/
theorem exists_iid_poisson_one_witness :
    ∃ (P : Measure (ℕ → ℕ)) (_ : IsProbabilityMeasure P) (X : ℕ → (ℕ → ℕ) → ℕ),
      iIndepFun X P ∧ ∀ i : ℕ, HasLaw (X i) (poissonMeasure 1) P :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure 1), inferInstance, Function.eval,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ poissonMeasure 1) (X := fun _ m ↦ m)
      (fun _ ↦ measurable_id),
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure 1) i).hasLaw⟩

private lemma sqrt_shift_sub_div_tendsto :
    Tendsto (fun k : ℕ ↦ Real.sqrt ((k + 3 : ℕ) : ℝ) - Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ Real.sqrt ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_div_sqrt 1).comp (tendsto_add_atTop_nat 2))
      (Eventually.of_forall fun k ↦ sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith)))
      (Eventually.of_forall fun k ↦ ?_),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_div_sqrt 2).comp (tendsto_add_atTop_nat 2))
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)⟩
  · dsimp only [Function.comp_def]; rw [le_div_iff₀ (by positivity)]
    have hge : 0 ≤ Real.sqrt ((k + 3 : ℕ) : ℝ) - Real.sqrt ((k + 2 : ℕ) : ℝ) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith))
    have hsq : (Real.sqrt ((k + 3 : ℕ) : ℝ) - Real.sqrt ((k + 2 : ℕ) : ℝ)) *
        (Real.sqrt ((k + 3 : ℕ) : ℝ) + Real.sqrt ((k + 2 : ℕ) : ℝ)) = 1 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (k + 3)), Real.sq_sqrt (Nat.cast_nonneg (k + 2)),
        show ((k + 3 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) = 1 by push_cast; ring]
    nlinarith [mul_nonneg hge (Real.sqrt_nonneg ((k + 3 : ℕ) : ℝ))]
  · dsimp only [Function.comp_def]; set s := Real.sqrt ((k + 2 : ℕ) : ℝ)
    have hle : Real.sqrt ((k + 3 : ℕ) : ℝ) ≤ 2 * s := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by push_cast; linarith)
    calc Real.sqrt ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 2 * s / ((k + 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ = 2 / s := by
          have hsq : ((k + 2 : ℕ) : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg (k + 2))).symm
          rw [hsq]; field_simp [(by positivity : 0 < s).ne']

/-- Shifted factorial-sum asymptotic limit:
`((n - 1)! / (2 (n + 1)^(n - 1))) ∑_{s = 0}^{n - 2} (n + 1)^s / s! - (√(2 π) / 4 * √n - 7 / 6)`
tends to `0` as `n → ∞`. -/
theorem factorial_div_pow_mul_sum_tendsto :
    Tendsto (fun n : ℕ ↦ (((n - 1).factorial : ℝ) / (2 * ((n : ℝ) + 1) ^ (n - 1))) *
        (∑ s ∈ Finset.range (n - 1), ((n : ℝ) + 1) ^ s / (s.factorial : ℝ)) -
      (Real.sqrt (2 * Real.pi) / 4 * Real.sqrt (n : ℝ) - 7 / 6)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 2]
  set c := Real.sqrt (2 * Real.pi); have hc_pos : 0 < c := by positivity
  let E : ℕ → ℝ := fun m ↦ Real.sqrt (m : ℝ) *
    (poissonCdfSum m (m : ℝ) - (1 / 2 + 2 / (3 * Real.sqrt (2 * Real.pi * (m : ℝ)))))
  have hE : Tendsto (fun k : ℕ ↦ E (k + 3)) atTop (𝓝 0) := by
    have h0 := (Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [Ici_mem_atTop 1] with m hm hz
      exact absurd hz (one_div_pos.mpr (Real.sqrt_pos.mpr
        (by exact_mod_cast (Set.mem_Ici.mp hm)))).ne')).mp
      exp_neg_mul_sum_pow_div_factorial_asymptotic
    refine (h0.comp (tendsto_add_atTop_nat 3)).congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def, E, poissonCdfSum]
    field_simp [(by positivity : Real.sqrt (((k + 3 : ℕ) : ℝ)) ≠ 0)]
  have hB_diff := stirlingRatio_tendsto.comp (tendsto_add_atTop_nat 3)
  have hB : Tendsto (fun k : ℕ ↦ stirlingRatio (k + 3)) atTop (𝓝 c⁻¹) := by
    have h1 := (tendsto_const_nhds (x := c⁻¹)).add ((stirlingRatio_tendsto.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).comp
      (tendsto_add_atTop_nat 3))
    rw [add_zero] at h1; refine h1.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_def]
    field_simp [(by positivity : Real.sqrt ((k + 3 : ℕ) : ℝ) ≠ 0)]; ring
  have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun k : ℕ ↦ (Real.sqrt ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) -
      c * (Real.sqrt ((k + 3 : ℕ) : ℝ) * (stirlingRatio (k + 3) - c⁻¹))) /
        (4 * stirlingRatio (k + 3)) +
      c / 4 * (Real.sqrt ((k + 3 : ℕ) : ℝ) - Real.sqrt ((k + 2 : ℕ) : ℝ)) +
      ((1 + 1 / ((k + 2 : ℕ) : ℝ)) * (2 / (3 * c) + E (k + 3))) / (2 * stirlingRatio (k + 3)) -
      (3 / 2 + 1 / ((k + 2 : ℕ) : ℝ)) + 7 / 6) atTop (𝓝 0) := by
    have ht1 := (sqrt_shift_sub_div_tendsto.2.sub (hB_diff.const_mul c)).div (hB.const_mul 4)
      (by positivity)
    have ht3 := (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
      ((tendsto_const_nhds (x := 2 / (3 * c))).add hE)).div (hB.const_mul 2) (by positivity)
    have ht0 := (((ht1.add (sqrt_shift_sub_div_tendsto.1.const_mul (c / 4))).add ht3).sub
      ((tendsto_const_nhds (x := (3 / 2 : ℝ))).add hinv)).add
      (tendsto_const_nhds (x := (7 / 6 : ℝ)))
    rwa [show (0 - c * 0) / (4 * c⁻¹) + c / 4 * 0 + (1 + 0) * (2 / (3 * c) + 0) / (2 * c⁻¹) -
      (3 / 2 + 0) + 7 / 6 = 0 by field_simp [hc_pos.ne']; ring] at ht0
  refine hlim.congr' (Eventually.of_forall fun k ↦ ?_); dsimp only
  rw [show k + 2 - 1 = k + 1 from rfl]
  set a := ((k + 2 : ℕ) : ℝ); set b := ((k + 3 : ℕ) : ℝ)
  have hbm : a + 1 = b := by push_cast [a, b]; ring
  have ha_ne : a ≠ 0 := by positivity
  have hb_ne : b ≠ 0 := by positivity
  have hf_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((k + 2).factorial : ℝ) = a * ((k + 1).factorial : ℝ) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul]
  have hf3 : ((k + 3).factorial : ℝ) = b * a * ((k + 1).factorial : ℝ) := by
    rw [show k + 3 = (k + 2) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul, hf2, mul_assoc]
  have hp3 : b ^ (k + 3) = b ^ 2 * b ^ (k + 1) := by
    rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
  have hp_ne : b ^ (k + 1) ≠ 0 := pow_ne_zero _ hb_ne
  set S := ∑ s ∈ Finset.range (k + 1), b ^ s / (s.factorial : ℝ)
  have hsum : S = Real.exp b * poissonCdfSum (k + 3) b -
      (3 + 2 / a) * b ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    have hexp_cdf : Real.exp b * poissonCdfSum (k + 3) b = S +
        b ^ (k + 1) / ((k + 1).factorial : ℝ) + (b * b ^ (k + 1)) / (a * ((k + 1).factorial : ℝ)) +
        (b ^ 2 * b ^ (k + 1)) / (b * a * ((k + 1).factorial : ℝ)) := by
      dsimp only [poissonCdfSum]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul, Finset.sum_range_succ _ (k + 3), Finset.sum_range_succ _ (k + 2),
        Finset.sum_range_succ _ (k + 1), hf2, hf3,
        show b ^ (k + 2) = b * b ^ (k + 1) by
          rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ'], hp3]
    rw [hexp_cdf]; field_simp [hf_ne, ha_ne, hb_ne]; rw [← hbm]; ring
  have hlead : (((k + 1).factorial : ℝ) / (2 * b ^ (k + 1))) * Real.exp b =
      (1 + 1 / a) * Real.sqrt b / (2 * stirlingRatio (k + 3)) := by
    change (((k + 1).factorial : ℝ) / (2 * b ^ (k + 1))) * Real.exp b = (1 + 1 / a) *
      Real.sqrt b / (2 * (b ^ (k + 3) * Real.exp (-b) * Real.sqrt b / ((k + 3).factorial : ℝ)))
    rw [hf3, hp3]
    field_simp [hf_ne, hp_ne, (Real.exp_pos (-b)).ne', (by positivity : Real.sqrt b ≠ 0),
      ha_ne, hb_ne]
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hbm]
  have hcdf : poissonCdfSum (k + 3) b = 1 / 2 + (2 / (3 * c) + E (k + 3)) / Real.sqrt b := by
    change poissonCdfSum (k + 3) b = 1 / 2 + (2 / (3 * c) + Real.sqrt b *
      (poissonCdfSum (k + 3) b - (1 / 2 + 2 / (3 * Real.sqrt (2 * Real.pi * b))))) / Real.sqrt b
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    field_simp [(by positivity : Real.sqrt b ≠ 0), hc_pos.ne']; ring
  set B := stirlingRatio (k + 3); set sb := Real.sqrt b; set sa := Real.sqrt a
  have hB_ne : B ≠ 0 := div_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hsb_ne : sb ≠ 0 := by positivity
  have hrhs : (((k + 1).factorial : ℝ) / (2 * b ^ (k + 1))) * S - (c / 4 * sa - 7 / 6) =
      (1 + 1 / a) * sb / (2 * B) * (1 / 2 + (2 / (3 * c) + E (k + 3)) / sb) -
        (3 / 2 + 1 / a) - (c / 4 * sa - 7 / 6) := by
    rw [hsum, mul_sub, show (((k + 1).factorial : ℝ) / (2 * b ^ (k + 1))) *
        ((3 + 2 / a) * b ^ (k + 1) / ((k + 1).factorial : ℝ)) = 3 / 2 + 1 / a by
      field_simp [hf_ne, hp_ne, ha_ne], ← mul_assoc, hlead, hcdf]
  rw [hbm, hrhs]; field_simp [hB_ne, ha_ne, hsb_ne, hc_pos.ne']; ring

/-! ### Variational characterization of total variation distance -/

/-- For any function `f : α → ℝ` bounded in magnitude by `1`, half the difference of expectations
of `f` under finite measures `P` and `Q` is at most `probTvDist P Q`. -/
theorem half_sum_sub_le_probTvDist {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : α → ℝ} (hf : ∀ j : α, |f j| ≤ 1) :
    (1 / 2 : ℝ) * (∑ j : α, f j * P.real {j} - ∑ j : α, f j * Q.real {j}) ≤ probTvDist P Q := by
  rw [InformationTheory.probTvDist_eq_half_sum_abs, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  calc f j * P.real {j} - f j * Q.real {j} = f j * (P.real {j} - Q.real {j}) := by ring
    _ ≤ |f j * (P.real {j} - Q.real {j})| := le_abs_self _
    _ = |f j| * |P.real {j} - Q.real {j}| := abs_mul _ _
    _ ≤ 1 * |P.real {j} - Q.real {j}| := mul_le_mul_of_nonneg_right (hf j) (abs_nonneg _)
    _ = |P.real {j} - Q.real {j}| := one_mul _

/-- Variational formula for total variation distance on a finite measurable space:
`probTvDist P Q = (1 / 2) * sup_{|f| ≤ 1} (∑_j f(j) P{j} - ∑_j f(j) Q{j})`. -/
theorem probTvDist_eq_half_sSup_sum_sub {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    probTvDist P Q = (1 / 2 : ℝ) * sSup {r : ℝ | ∃ f : α → ℝ, (∀ j, |f j| ≤ 1) ∧
      r = ∑ j : α, f j * P.real {j} - ∑ j : α, f j * Q.real {j}} := by
  let S : Set ℝ := {r : ℝ | ∃ f : α → ℝ, (∀ j, |f j| ≤ 1) ∧
    r = ∑ j : α, f j * P.real {j} - ∑ j : α, f j * Q.real {j}}
  let L : ℝ := ∑ j : α, |P.real {j} - Q.real {j}|
  have hmem : L ∈ S := by
    refine ⟨fun j ↦ if 0 ≤ P.real {j} - Q.real {j} then 1 else -1,
      fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hbdd : ∀ r ∈ S, r ≤ L := by
    rintro r ⟨f, hf, rfl⟩
    have hle := half_sum_sub_le_probTvDist P Q hf
    rw [InformationTheory.probTvDist_eq_half_sum_abs] at hle; dsimp only [L]; linarith
  change probTvDist P Q = (1 / 2 : ℝ) * sSup S
  rw [le_antisymm (csSup_le ⟨L, hmem⟩ hbdd) (le_csSup ⟨L, hbdd⟩ hmem),
    InformationTheory.probTvDist_eq_half_sum_abs]

end

end Papers.arxiv_2211_00536
