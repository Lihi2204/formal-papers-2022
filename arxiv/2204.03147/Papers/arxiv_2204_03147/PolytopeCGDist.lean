module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.InversesModPrime

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sections 2.2.2–2.2.3: Distances in $\mathscr{G}$ and Between $\mathscr{C}$ and $\mathscr{G}$

This module formalizes the distance estimates for the modular-inverse polytope $\mathscr{G}$
(`eqDistanceG`, Section 2.2.2) and between $\mathscr{C}$ and $\mathscr{G}$ (`PropositionCG`,
`eqDistanceCG`, Section 2.2.3) of *Visibility phenomena in hypercubes* (`arXiv:2204.03147`), all
proved under standard Lean axioms from `lemmaCor2003` and `lehmer_interval_count`:

1. **Distances in $\mathscr{G}$ (`eqDistanceG`, Theorem 3 part 3)**: for prime $p = d + 1$
   ($d \ge 2$) and distinct vertices $\mathfrak{g}_k, \mathfrak{g}_l \in \mathscr{G}$,
   $\mathfrak{d}(\mathfrak{g}_k, \mathfrak{g}_l)^2 = p^3 / 6 + O(p^{5/2} \log^2 p)$
   (`eucDist_sq_pointG`), $\mathfrak{d}_d(\mathfrak{g}_k, \mathfrak{g}_l) = 1 / \sqrt{6} +
   O(\log^2 p / \sqrt{p})$ (`polytopeNormDist_pointG`), and the limit set of normalized distances
   between distinct points of $\mathscr{G}$ along `primeDimFilter` is $\{1 / \sqrt{6}\}$
   (`isLimitSet_dist_polytopeG`).
2. **Distances between $\mathscr{C}$ and $\mathscr{G}$ (`PropositionCG`, Theorem 3 part 4)**:
   via circular rotation invariance (`eucDist_pointG_pointC_eq_zero`), the $\Sigma_h' + \Sigma_h''$
   decomposition (`eqSigma12`), the reflection identity $\Sigma_h'' = \Sigma_{p - h}' + O(p^2)$
   (`eqSigma21`), the $L \times L$ grid estimate (`eqSigma113`–`eqSigma114`) using
   `lehmer_interval_count`, and balancing $L = \max(1, \lfloor p^{1/6} (\log p)^{-2/3} \rfloor_+)$,
   we prove $\mathfrak{d}(\mathfrak{g}_l, \mathfrak{c}_k)^2 = p^3 / 6 + O(p^{17/6} \log^{2/3} p)$
   (`eucDist_sq_pointC_pointG`), $\mathfrak{d}_d(\mathfrak{g}_l, \mathfrak{c}_k) = 1 / \sqrt{6} +
   O(p^{-1/6} \log^{2/3} p)$ (`propositionCG`), and convergence of the normalized cross-distance
   set to $\{1 / \sqrt{6}\}$ along `primeDimFilter` (`isLimitSet_dist_polytopeCG`).

## Main declarations

- `eucDist_sq_pointG`, `polytopeNormDist_pointG`, `isLimitSet_dist_polytopeG`: distances in
  $\mathscr{G}$ (`eqDistanceG`, Theorem 3 part 3).
- `eucDist_pointG_pointC_eq_zero`, `eucDist_sq_pointC_pointG`, `propositionCG`,
  `isLimitSet_dist_polytopeCG`: distances between $\mathscr{C}$ and $\mathscr{G}$
  (`PropositionCG` / `eqDistanceCG`, Theorem 3 part 4).

## Source correspondence

- `main.tex` (`arXiv:2204.03147`):
  - Section 2.2.2 (`eqDistanceG`): `eucDist_sq_pointG`, `polytopeNormDist_pointG`,
    `isLimitSet_dist_polytopeG`.
  - Section 2.2.3 (`eqSigma12`, `eqSigma113`, `eqSigma114`, `eqSigma21`, `eqFinalDistanceCG`,
    `PropositionCG`, `eqDistanceCG`): `eucDist_pointG_pointC_eq_zero`,
    `eucDist_sq_pointC_pointG`, `propositionCG`, `isLimitSet_dist_polytopeCG`.
-/

public section

namespace Papers.arxiv_2204_03147

/-! ### Elementary logarithm helpers and squared-to-normalized distance conversion -/

private theorem half_le_log_of_prime' {p : ℕ} (hp : p.Prime) : (1 / 2 : ℝ) ≤ Real.log p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact hl2.le.trans (Real.log_le_log (by positivity) h2)

private theorem rpow_five_halves' {x : ℝ} (hx : 0 < x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_two,
    ← Real.sqrt_eq_rpow]

private theorem log_le_eight_rpow_eighth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 8 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

private theorem abs_polytopeNormDist_sub_inv_sqrt_six_le {d : ℕ} (hd : 2 ≤ d)
    {v w : Fin (d + 1) → ℤ} {E : ℝ}
    (hE : |eucDist v w ^ 2 - ((d + 1 : ℕ) : ℝ) ^ 3 / 6| ≤ E) :
    |polytopeNormDist d v w - 1 / Real.sqrt 6| ≤
      3 * (4 * E / ((d + 1 : ℕ) : ℝ) ^ 3 + 2 / ((d + 1 : ℕ) : ℝ)) := by
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.succ_pos d)
  have hp_eq : p = (d : ℝ) + 1 := by simp [p]
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd3_ge : (8 / 27 : ℝ) * p ^ 3 ≤ (d : ℝ) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2 / 3 : ℝ) * p)
      (by linarith : (2 / 3 : ℝ) * p ≤ (d : ℝ)) 3
    linarith [show ((2 / 3 : ℝ) * p) ^ 3 = (8 / 27 : ℝ) * p ^ 3 by ring]
  have hB_nn : 0 ≤ polytopeNormDist d v w := polytopeNormDist_nonneg d v w
  have hB_sq : polytopeNormDist d v w ^ 2 = eucDist v w ^ 2 / (d : ℝ) ^ 3 := by
    rw [polytopeNormDist_def, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
  have hsq6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq6_le3 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq_diff : |polytopeNormDist d v w ^ 2 - 1 / 6| ≤ 4 * E / p ^ 3 + 2 / p := by
    rw [hB_sq, show eucDist v w ^ 2 / (d : ℝ) ^ 3 - 1 / 6 =
        (eucDist v w ^ 2 - p ^ 3 / 6) / (d : ℝ) ^ 3 +
          (p ^ 3 - (d : ℝ) ^ 3) / (6 * (d : ℝ) ^ 3) by field_simp [hd_pos.ne']; ring]
    have h1 : |(eucDist v w ^ 2 - p ^ 3 / 6) / (d : ℝ) ^ 3| ≤ 4 * E / p ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hd_pos 3)]
      have hE_nn : 0 ≤ E := (abs_nonneg _).trans hE
      calc |eucDist v w ^ 2 - p ^ 3 / 6| / (d : ℝ) ^ 3
          ≤ E / (d : ℝ) ^ 3 := div_le_div_of_nonneg_right hE (by positivity)
        _ ≤ E / ((8 / 27 : ℝ) * p ^ 3) := div_le_div_of_nonneg_left hE_nn (by positivity) hd3_ge
        _ ≤ 4 * E / p ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [pow_pos hp_pos 3]
    have h2 : |(p ^ 3 - (d : ℝ) ^ 3) / (6 * (d : ℝ) ^ 3)| ≤ 2 / p := by
      have hnum_nn : 0 ≤ p ^ 3 - (d : ℝ) ^ 3 := by rw [hp_eq]; nlinarith [sq_nonneg (d : ℝ)]
      rw [abs_of_nonneg (div_nonneg hnum_nn (by positivity)),
        div_le_div_iff₀ (by positivity) hp_pos, hp_eq]
      nlinarith [sq_nonneg (d : ℝ)]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hfac : polytopeNormDist d v w ^ 2 - 1 / 6 =
      (polytopeNormDist d v w - 1 / Real.sqrt 6) * (polytopeNormDist d v w + 1 / Real.sqrt 6) := by
    have h6 : (1 / Real.sqrt 6) ^ 2 = (1 / 6 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith [show (polytopeNormDist d v w - 1 / Real.sqrt 6) *
        (polytopeNormDist d v w + 1 / Real.sqrt 6) =
      polytopeNormDist d v w ^ 2 - (1 / Real.sqrt 6) ^ 2 by ring]
  have hden_pos : 0 < polytopeNormDist d v w + 1 / Real.sqrt 6 := by positivity
  have hlin : |polytopeNormDist d v w - 1 / Real.sqrt 6| ≤
      Real.sqrt 6 * |polytopeNormDist d v w ^ 2 - 1 / 6| := by
    rw [hfac, abs_mul, abs_of_pos hden_pos]
    have hmul : 1 ≤ Real.sqrt 6 * (polytopeNormDist d v w + 1 / Real.sqrt 6) := by
      calc (1 : ℝ) = Real.sqrt 6 * (1 / Real.sqrt 6) := by field_simp [hsq6_pos.ne']
        _ ≤ Real.sqrt 6 * (polytopeNormDist d v w + 1 / Real.sqrt 6) :=
            mul_le_mul_of_nonneg_left (by linarith) hsq6_pos.le
    calc |polytopeNormDist d v w - 1 / Real.sqrt 6|
        = |polytopeNormDist d v w - 1 / Real.sqrt 6| * 1 := (mul_one _).symm
      _ ≤ |polytopeNormDist d v w - 1 / Real.sqrt 6| *
            (Real.sqrt 6 * (polytopeNormDist d v w + 1 / Real.sqrt 6)) :=
          mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = Real.sqrt 6 * (|polytopeNormDist d v w - 1 / Real.sqrt 6| *
            (polytopeNormDist d v w + 1 / Real.sqrt 6)) := by ring
  calc |polytopeNormDist d v w - 1 / Real.sqrt 6|
      ≤ Real.sqrt 6 * |polytopeNormDist d v w ^ 2 - 1 / 6| := hlin
    _ ≤ 3 * |polytopeNormDist d v w ^ 2 - 1 / 6| :=
        mul_le_mul_of_nonneg_right hsq6_le3 (abs_nonneg _)
    _ ≤ 3 * (4 * E / p ^ 3 + 2 / p) := mul_le_mul_of_nonneg_left hsq_diff (by norm_num)

/-! ### Part 2 (continued): Distances in $\mathscr{G}$ (`eqDistanceG`, Theorem 3 part 3) -/

/-- Squared Euclidean distance between any two distinct vertices of $\mathscr{G}$ for prime
$p = d + 1$ ($d \ge 2$):
$\mathfrak{d}(\mathfrak{g}_k, \mathfrak{g}_l)^2 = p^3 / 6 + O(p^{5/2} \log^2 p)$. -/
theorem eucDist_sq_pointG :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      ∀ {k l : Fin (d + 1)}, k ≠ l →
      |eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 -
        ((d + 1 : ℕ) : ℝ) ^ 3 / 6| ≤
        C * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hCor⟩ := lemmaCor2003
  refine ⟨C₀ + 8, by positivity, ?_⟩
  intro d hd hp k l hkl
  have : Fact (d + 1).Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp.pos
  set hZ : ZMod (d + 1) := (l.val : ZMod (d + 1)) - (k.val : ZMod (d + 1))
  have hhZ : hZ ≠ 0 := fun h0 ↦ by
    have hval := congrArg ZMod.val (sub_eq_zero.mp h0)
    rw [ZMod.val_natCast_of_lt l.isLt, ZMod.val_natCast_of_lt k.isLt] at hval
    exact hkl (Fin.ext hval.symm)
  set h : ℕ := hZ.val
  have hh1 : 1 ≤ h := by by_contra! h0; exact hhZ ((ZMod.val_eq_zero hZ).mp (by omega))
  have hhp : h ≤ d + 1 - 1 := by have := ZMod.val_lt hZ; omega
  have hh_cast : (h : ZMod (d + 1)) = hZ := ZMod.natCast_zmod_val hZ
  have hfull : eucDist (pointG (d + 1) k) (pointG (d + 1) l) ^ 2 =
      ∑ x : ZMod (d + 1), ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2 := by
    rw [eucDist_sq]
    refine Finset.sum_nbij (fun j : Fin (d + 1) ↦ ((k.val + j.val : ℕ) : ZMod (d + 1)))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      have hj : (j₁.val : ZMod (d + 1)) = (j₂.val : ZMod (d + 1)) := by
        push_cast at heq; exact add_left_cancel heq
      have hval := congrArg ZMod.val hj
      rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hval
      exact Fin.ext hval
    · intro x _
      set jv := (x - (k.val : ZMod (d + 1))).val
      refine ⟨⟨jv, ZMod.val_lt _⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      dsimp only; simp only [Nat.cast_add, jv, ZMod.natCast_zmod_val, add_sub_cancel]
    · intro j _
      simp only [pointG_def, modInvRep_def, Int.cast_natCast]
      rw [show ((l.val + j.val : ℕ) : ZMod (d + 1)) =
          ((k.val + j.val : ℕ) : ZMod (d + 1)) + (h : ZMod (d + 1)) by
        rw [hh_cast]; simp only [hZ, Nat.cast_add]; ring]
  set S := (Finset.univ : Finset (ZMod (d + 1))).filter
    (fun x ↦ x ≠ 0 ∧ x ≠ -(h : ZMod (d + 1)))
  have h0_ne : (0 : ZMod (d + 1)) ≠ -(h : ZMod (d + 1)) := fun heq ↦
    hhZ (by rw [← hh_cast]; exact neg_eq_zero.mp heq.symm)
  have hsplit : ∑ x : ZMod (d + 1),
        ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2 =
      ((((((h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2 + ((((-(h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2) +
      ∑ x ∈ S, ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2 := by
    have hS_eq : S =
        ((Finset.univ : Finset (ZMod (d + 1))).erase 0).erase (-(h : ZMod (d + 1))) := by
      ext x; simp [S, and_comm]
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (ZMod (d + 1)))
      (fun x : ZMod (d + 1) ↦ ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2)
      (Finset.mem_univ (0 : ZMod (d + 1)))
    have h2 := Finset.add_sum_erase ((Finset.univ : Finset (ZMod (d + 1))).erase 0)
      (fun x : ZMod (d + 1) ↦ ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2)
      (Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩)
    rw [← hS_eq] at h2
    simp only [zero_add, ZMod.inv_zero, ZMod.val_zero, Nat.cast_zero, sub_zero,
      neg_add_cancel, zero_sub, neg_sq] at h1 h2
    linarith
  have hpoles : (((((h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2 +
      ((((-(h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2 ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (((((h : ZMod (d + 1)))⁻¹).val : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (ZMod.val_lt _).le
    have h2 : ((((-(h : ZMod (d + 1)))⁻¹).val : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (ZMod.val_lt _).le
    nlinarith [Nat.cast_nonneg (α := ℝ) (((h : ZMod (d + 1))⁻¹).val),
      Nat.cast_nonneg (α := ℝ) (((-(h : ZMod (d + 1)))⁻¹).val)]
  have hp2_le : ((d + 1 : ℕ) : ℝ) ^ 2 ≤
      4 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [rpow_five_halves' hp_pos]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_le)
    have hlog := half_le_log_of_prime' hp
    have h1 : (1 : ℝ) ≤ 4 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log ((d + 1 : ℕ) : ℝ))]
    nlinarith [sq_nonneg ((d + 1 : ℕ) : ℝ)]
  have hcor := hCor (p := d + 1) hh1 hhp
  rw [hfull, hsplit]
  have hrearr :
      ((((((h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2 + ((((-(h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2) +
        (∑ x ∈ S, ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2) -
        ((d + 1 : ℕ) : ℝ) ^ 3 / 6 =
      ((((((h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2 + ((((-(h : ZMod (d + 1)))⁻¹).val : ℝ)) ^ 2) +
        ((∑ x ∈ S, ((((x + (h : ZMod (d + 1)))⁻¹).val : ℝ) - ((x⁻¹).val : ℝ)) ^ 2) -
          ((d + 1 : ℕ) : ℝ) ^ 3 / 6) := by ring
  rw [hrearr]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 2 +
          C₀ * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact add_le_add hpoles hcor
    _ ≤ (C₀ + 8) * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 := by
        linarith

/-- **Normalized distance between distinct points of $\mathscr{G}$** (`eqDistanceG`, Section 2.2.2):
for prime $p = d + 1$ ($d \ge 2$) and $k \ne l$,
$\mathfrak{d}_d(\mathfrak{g}_k, \mathfrak{g}_l) = 1 / \sqrt{6} + O(\log^2 p / \sqrt{p})$. -/
theorem polytopeNormDist_pointG :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      ∀ {k l : Fin (d + 1)}, k ≠ l →
      |polytopeNormDist d (pointG (d + 1) k) (pointG (d + 1) l) - 1 / Real.sqrt 6| ≤
        C * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 / Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀, hsq⟩ := eucDist_sq_pointG
  refine ⟨12 * C₀ + 24, by positivity, ?_⟩
  intro d hd hp k l hkl
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hp.one_le)
  have h4 : (1 : ℝ) ≤ 4 * (Real.log p) ^ 2 := by nlinarith [half_le_log_of_prime' hp]
  have h1 : |polytopeNormDist d (pointG (d + 1) k) (pointG (d + 1) l) - 1 / Real.sqrt 6| ≤
      3 * (4 * (C₀ * p ^ (5 / 2 : ℝ) * (Real.log p) ^ 2) / p ^ 3 + 2 / p) :=
    abs_polytopeNormDist_sub_inv_sqrt_six_le hd (hsq hd hp hkl)
  have hsimp : p ^ (5 / 2 : ℝ) / p ^ 3 = 1 / Real.sqrt p := by
    rw [rpow_five_halves' hp_pos]
    have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    field_simp [hp_pos.ne', hsqrt_pos.ne']
    nlinarith
  have hterm1 : 4 * (C₀ * p ^ (5 / 2 : ℝ) * (Real.log p) ^ 2) / p ^ 3 =
      4 * C₀ * (Real.log p) ^ 2 / Real.sqrt p := by
    calc 4 * (C₀ * p ^ (5 / 2 : ℝ) * (Real.log p) ^ 2) / p ^ 3
        = 4 * C₀ * (Real.log p) ^ 2 * (p ^ (5 / 2 : ℝ) / p ^ 3) := by ring
      _ = 4 * C₀ * (Real.log p) ^ 2 / Real.sqrt p := by rw [hsimp]; ring
  have hterm2 : 2 / p ≤ 8 * (Real.log p) ^ 2 / Real.sqrt p := by
    have hsqp : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
    rw [div_le_div_iff₀ hp_pos hsqrt_pos]
    calc 2 * Real.sqrt p ≤ 2 * (4 * (Real.log p) ^ 2) * Real.sqrt p := by nlinarith
      _ ≤ 2 * (4 * (Real.log p) ^ 2) * (Real.sqrt p * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = 8 * (Real.log p) ^ 2 * p := by rw [hsqp]; ring
  calc |polytopeNormDist d (pointG (d + 1) k) (pointG (d + 1) l) - 1 / Real.sqrt 6|
      ≤ 3 * (4 * C₀ * (Real.log p) ^ 2 / Real.sqrt p +
          8 * (Real.log p) ^ 2 / Real.sqrt p) := by rw [hterm1] at h1; linarith
    _ = (12 * C₀ + 24) * (Real.log p) ^ 2 / Real.sqrt p := by ring

/-- **Theorem 3, part 3**: as $p = d + 1 \to \infty$ through primes, the limit set of normalized
distances between distinct points of $\mathscr{G}$ is the singleton $\{1 / \sqrt{6}\}$. -/
theorem isLimitSet_dist_polytopeG :
    IsLimitSet primeDimFilter
      (fun d ↦ {r : ℝ | ∃ g₁ ∈ polytopeG (d + 1), ∃ g₂ ∈ polytopeG (d + 1),
        g₁ ≠ g₂ ∧ r = polytopeNormDist d g₁ g₂})
      {1 / Real.sqrt 6} := by
  rw [isLimitSet_singleton_iff]
  obtain ⟨C, hC, hdist⟩ := polytopeNormDist_pointG
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · rw [eventually_primeDimFilter]
    obtain ⟨D, hD⟩ := exists_nat_gt ((64 * C / ε) ^ 4)
    refine ⟨D, fun d hdD hd2 hp r hr ↦ ?_⟩
    rcases hr with ⟨g₁, hg₁, g₂, hg₂, hne, rfl⟩
    rw [polytopeG_def, Finset.mem_image] at hg₁ hg₂
    obtain ⟨k, _, rfl⟩ := hg₁; obtain ⟨l, _, rfl⟩ := hg₂
    have hkl : k ≠ l := fun h ↦ hne (h ▸ rfl)
    set p : ℝ := ((d + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hlog_nn : 0 ≤ Real.log p := (half_le_log_of_prime' hp).trans' (by norm_num)
    have hlog_sq : (Real.log p) ^ 2 ≤ 64 * p ^ (1 / 4 : ℝ) := by
      have hsq := pow_le_pow_left₀ hlog_nn (log_le_eight_rpow_eighth hp_pos) 2
      have hrp : (p ^ (1 / 8 : ℝ)) ^ 2 = p ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (p ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hp_pos.le]; norm_num
      linarith [show (8 * p ^ (1 / 8 : ℝ)) ^ 2 = 64 * (p ^ (1 / 8 : ℝ)) ^ 2 by ring]
    have hquot : (Real.log p) ^ 2 / Real.sqrt p ≤ 64 / p ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hrp_pos : (0 : ℝ) < p ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hhalf : p ^ (1 / 4 : ℝ) * p ^ (1 / 4 : ℝ) = p ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) hrp_pos]
      calc (Real.log p) ^ 2 * p ^ (1 / 4 : ℝ)
          ≤ (64 * p ^ (1 / 4 : ℝ)) * p ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_sq hrp_pos.le
        _ = 64 * p ^ (1 / 2 : ℝ) := by rw [mul_assoc, hhalf]
    have hp_gt : (64 * C / ε) ^ 4 < p := hD.trans (Nat.cast_lt.mpr (by omega : D < d + 1))
    have hrp_gt : 64 * C / ε < p ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num : (0 : ℝ) < 1 / 4)
      have hlhs : ((64 * C / ε) ^ 4) ^ (1 / 4 : ℝ) = 64 * C / ε := by
        rw [← Real.rpow_natCast (64 * C / ε) 4, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hlhs] at h1
    have herr_lt : C * (64 / p ^ (1 / 4 : ℝ)) < ε := by
      rw [show C * (64 / p ^ (1 / 4 : ℝ)) = (64 * C) / p ^ (1 / 4 : ℝ) by ring,
        div_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
      linarith [(div_lt_iff₀ hε).mp hrp_gt]
    calc |polytopeNormDist d (pointG (d + 1) k) (pointG (d + 1) l) - 1 / Real.sqrt 6|
        ≤ C * ((Real.log p) ^ 2 / Real.sqrt p) := by
          have := hdist hd2 hp hkl; linarith [show C * (Real.log p) ^ 2 / Real.sqrt p =
            C * ((Real.log p) ^ 2 / Real.sqrt p) by ring]
      _ ≤ C * (64 / p ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hquot hC.le
      _ < ε := herr_lt
  · rw [eventually_primeDimFilter]
    refine ⟨2, fun d _ hd2 hp ↦ ?_⟩
    have : Fact (d + 1).Prime := ⟨hp⟩
    refine ⟨polytopeNormDist d (pointG (d + 1) ⟨0, by omega⟩) (pointG (d + 1) ⟨1, by omega⟩),
      pointG (d + 1) ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      pointG (d + 1) ⟨1, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, rfl⟩
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp only [pointG_def, modInvRep_def, Nat.add_zero, Nat.cast_zero, ZMod.inv_zero,
      ZMod.val_zero, Nat.cast_one, ZMod.inv_one] at h0
    have h1val : (1 : ZMod (d + 1)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (a := 1) (n := d + 1) (by omega)
    rw [h1val] at h0
    norm_num at h0

/-! ### Part 3: Circular rotation invariance and $\Sigma_h' + \Sigma_h''$ decomposition -/

/-- Circular rotation invariance of Euclidean distance between vertices of $\mathscr{G}$ and
$\mathscr{C}$: rotating both rows by $-l \pmod{d + 1}$ reduces
$\mathfrak{d}(\mathfrak{g}_l, \mathfrak{c}_k)$ to
$\mathfrak{d}(\mathfrak{g}_0, \mathfrak{c}_{(k + d + 1 - l) \bmod (d + 1)})$. -/
theorem eucDist_pointG_pointC_eq_zero (d : ℕ) (k l : Fin (d + 1)) :
    eucDist (pointG (d + 1) l) (pointC d k) =
      eucDist (pointG (d + 1) ⟨0, Nat.succ_pos d⟩)
        (pointC d ⟨(k.val + (d + 1) - l.val) % (d + 1),
          Nat.mod_lt _ (Nat.succ_pos d)⟩) := by
  have hp_pos : 0 < d + 1 := Nat.succ_pos d
  have : NeZero (d + 1) := ⟨hp_pos.ne'⟩
  have hsq : eucDist (pointG (d + 1) l) (pointC d k) ^ 2 =
      eucDist (pointG (d + 1) ⟨0, hp_pos⟩)
        (pointC d ⟨(k.val + (d + 1) - l.val) % (d + 1), Nat.mod_lt _ hp_pos⟩) ^ 2 := by
    rw [eucDist_sq, eucDist_sq]
    refine Finset.sum_nbij
      (fun j : Fin (d + 1) ↦ ⟨(l.val + j.val) % (d + 1), Nat.mod_lt _ hp_pos⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      have h1 : ((l.val + j₁.val : ℕ) : ZMod (d + 1)) = ((l.val + j₂.val : ℕ) : ZMod (d + 1)) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact congrArg Fin.val heq
      push_cast at h1
      have hval := congrArg ZMod.val (add_left_cancel h1)
      rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hval
      exact Fin.ext hval
    · intro n _
      refine ⟨⟨(n.val + (d + 1) - l.val) % (d + 1), Nat.mod_lt _ hp_pos⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      apply Fin.ext; dsimp only
      have hl := l.isLt; have hn := n.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show l.val + (n.val + (d + 1) - l.val) = n.val + (d + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hn]
    · intro j _
      simp only [pointC_def, pointG_def, Nat.zero_add]
      have hC : (k.val + j.val) % (d + 1) =
          ((k.val + (d + 1) - l.val) % (d + 1) + (l.val + j.val) % (d + 1)) % (d + 1) := by
        have hl := l.isLt
        rw [← Nat.add_mod, show (k.val + (d + 1) - l.val) + (l.val + j.val) =
          (k.val + j.val) + (d + 1) by omega, Nat.add_mod_right]
      have hG : modInvRep (d + 1) (l.val + j.val) =
          modInvRep (d + 1) ((l.val + j.val) % (d + 1)) := by
        simp only [modInvRep_def]; congr 2
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod]
      rw [hC, hG]
  have h1 := eucDist_nonneg (pointG (d + 1) l) (pointC d k)
  have h2 := eucDist_nonneg (pointG (d + 1) ⟨0, hp_pos⟩)
    (pointC d ⟨(k.val + (d + 1) - l.val) % (d + 1), Nat.mod_lt _ hp_pos⟩)
  nlinarith

private noncomputable def sigma1 (p h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 0 (p - h), ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2

private noncomputable def sigma2 (p h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico (p - h) p, ((n : ℝ) + (h : ℝ) - (p : ℝ) - (modInvRep p n : ℝ)) ^ 2

private theorem eucDist_sq_zero_eq_sigma1_add_sigma2 (d : ℕ) (h : Fin (d + 1)) :
    eucDist (pointG (d + 1) ⟨0, Nat.succ_pos d⟩) (pointC d h) ^ 2 =
      sigma1 (d + 1) h.val + sigma2 (d + 1) h.val := by
  rw [eucDist_sq]
  have hbij : ∑ j : Fin (d + 1),
        ((pointC d h j : ℝ) - (pointG (d + 1) ⟨0, Nat.succ_pos d⟩ j : ℝ)) ^ 2 =
      ∑ n ∈ Finset.Ico 0 (d + 1),
        ((((h.val + n) % (d + 1) : ℕ) : ℝ) - (modInvRep (d + 1) n : ℝ)) ^ 2 := by
    refine Finset.sum_nbij (fun j : Fin (d + 1) ↦ j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩
    · intro j₁ _ j₂ _ heq; exact Fin.ext heq
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_Ico] at hn
      exact ⟨⟨n, hn.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro j _; simp only [pointC_def, pointG_def, Nat.zero_add, Int.cast_natCast]
  rw [hbij, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (d + 1 - h.val)) (Nat.sub_le (d + 1) h.val)]
  congr 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [Nat.mod_eq_of_lt (by have := h.isLt; omega), Nat.cast_add, add_comm (h.val : ℝ) (n : ℝ)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    have hge : d + 1 ≤ h.val + n := by have := h.isLt; omega
    have hmod : (h.val + n) % (d + 1) = h.val + n - (d + 1) := by
      conv_lhs => rw [show h.val + n = (h.val + n - (d + 1)) + (d + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
    rw [hmod, Nat.cast_sub hge, Nat.cast_add]; ring_nf

private theorem abs_sigma2_sub_sigma1_le {p h : ℕ} (hp : p.Prime) (hh : h < p) :
    |sigma2 p h - sigma1 p (p - h)| ≤ (p : ℝ) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hh0 : h = 0
  · subst hh0; simp [sigma2, sigma1]
  · have hsig2 : sigma2 p h =
        ∑ m ∈ Finset.Icc 1 h,
          ((m : ℝ) + ((p - h : ℕ) : ℝ) - (modInvRep p m : ℝ)) ^ 2 := by
      rw [sigma2]
      refine Finset.sum_nbij (fun n ↦ p - n) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Ico] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq; rw [Finset.mem_coe, Finset.mem_Ico] at hn₁ hn₂; omega
      · intro m hm
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨p - m, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_ne : (n : ZMod p) ≠ 0 := fun h0 ↦ by
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0); omega
        have hneg_cast : ((p - n : ℕ) : ZMod p) = -(n : ZMod p) := by
          rw [Nat.cast_sub (le_of_lt hn.2), ZMod.natCast_self, zero_sub]
        have hinv_neg : ((p - n : ℕ) : ZMod p)⁻¹ = -((n : ZMod p)⁻¹) := by
          rw [hneg_cast]; exact inv_neg
        have hinv_rel : modInvRep p (p - n) = p - modInvRep p n := by
          rw [modInvRep_def, modInvRep_def, hinv_neg, ZMod.neg_val]
          simp [inv_ne_zero hn_ne]
        have hinvR : (modInvRep p (p - n) : ℝ) = (p : ℝ) - (modInvRep p n : ℝ) := by
          rw [hinv_rel, Nat.cast_sub (modInvRep_lt (p := p) n).le]
        rw [Nat.cast_sub (le_of_lt hn.2), Nat.cast_sub (le_of_lt hh), hinvR]; ring
    rw [hsig2, sigma1, show p - (p - h) = h by omega]
    set f : ℕ → ℝ := fun m ↦ ((m : ℝ) + ((p - h : ℕ) : ℝ) - (modInvRep p m : ℝ)) ^ 2
    rw [show Finset.Icc 1 h = insert h (Finset.Ico 1 h) by ext m; simp; omega,
      show Finset.Ico 0 h = insert 0 (Finset.Ico 1 h) by ext m; simp; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hdiff : (f h + ∑ x ∈ Finset.Ico 1 h, f x) - (f 0 + ∑ x ∈ Finset.Ico 1 h, f x) =
        f h - f 0 := by ring
    rw [hdiff]
    have hfh_nn : 0 ≤ f h := sq_nonneg _
    have hf0_nn : 0 ≤ f 0 := sq_nonneg _
    have hfh_le : f h ≤ (p : ℝ) ^ 2 := by
      dsimp only [f]; rw [Nat.cast_sub (le_of_lt hh)]
      have h1 : (h : ℝ) + ((p : ℝ) - (h : ℝ)) - (modInvRep p h : ℝ) =
          (p : ℝ) - (modInvRep p h : ℝ) := by ring
      rw [h1]
      have hlt : (modInvRep p h : ℝ) ≤ p := by exact_mod_cast (modInvRep_lt (p := p) h).le
      nlinarith [Nat.cast_nonneg (α := ℝ) (modInvRep p h)]
    have hf0_le : f 0 ≤ (p : ℝ) ^ 2 := by
      dsimp only [f]; rw [modInvRep_zero, Nat.cast_zero, zero_add, sub_zero]
      have hle : ((p - h : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p h
      nlinarith [Nat.cast_nonneg (α := ℝ) (p - h)]
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### Grid decomposition of $\Sigma_h'$ (`eqSigma113`–`eqSigma114`) -/

private theorem sum_Ico_partition {α : Type*} [AddCommMonoid α] (a : ℕ → ℕ)
    (ha : Monotone a) (g : ℕ → α) (L : ℕ) :
    ∑ n ∈ Finset.Ico (a 0) (a L), g n =
      ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ico (a j) (a (j + 1)), g n := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ico_consecutive _ (ha (Nat.zero_le L)) (ha (Nat.le_succ L))]

private theorem sum_range_id_real (L : ℕ) :
    ∑ j ∈ Finset.range L, (j : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_range_sq_real' (L : ℕ) :
    ∑ j ∈ Finset.range L, (j : ℝ) ^ 2 =
      (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sigma1_grid_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ {p h L : ℕ}, p.Prime → h ≤ p → 1 ≤ L → L ≤ p →
      |sigma1 p h -
        ((p - h : ℕ) : ℝ) * ((p : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * (p : ℝ)) / 6| ≤
        13 * (p : ℝ) ^ 3 / L + C * (L : ℝ) ^ 2 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
  obtain ⟨C₀, hC₀, hInt⟩ := lehmer_interval_count
  refine ⟨C₀ + 12, by positivity, ?_⟩
  intro p h L hp hh hL1 hLp
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL_le_p : (L : ℝ) ≤ p := by exact_mod_cast hLp
  have hL_ge1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have h1_le_4log2 : (1 : ℝ) ≤ 4 * (Real.log p) ^ 2 := by nlinarith [half_le_log_of_prime' hp]
  by_cases hhp : h = p
  · subst hhp
    simp only [sigma1, Nat.sub_self, Finset.Ico_self, Finset.sum_empty, Nat.cast_zero, zero_mul,
      zero_div, sub_self, abs_zero]
    positivity
  · have hh_lt : h < p := lt_of_le_of_ne hh hhp
    set u : ℝ := ((p - h : ℕ) : ℝ) / L
    set v : ℝ := (p : ℝ) / L
    have hu_nn : 0 ≤ u := by positivity
    have hv_ge1 : 1 ≤ v := (one_le_div hL_pos).mpr hL_le_p
    have hu_le_v : u ≤ v := div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le p h) hL_pos.le
    have hLu : (L : ℝ) * u = ((p - h : ℕ) : ℝ) := by dsimp only [u]; field_simp [hL_pos.ne']
    have hLv : (L : ℝ) * v = (p : ℝ) := by dsimp only [v]; field_simp [hL_pos.ne']
    let a : ℕ → ℕ := fun j ↦ ⌊(j : ℝ) * u⌋₊
    let b : ℕ → ℕ := fun k ↦ ⌊(k : ℝ) * v⌋₊
    have ha_mono : Monotone a := fun j₁ j₂ hj ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hu_nn)
    have hb_mono : Monotone b := fun k₁ k₂ hk ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
    have ha0 : a 0 = 0 := by simp [a]
    have haL : a L = p - h := by simp [a, hLu]
    have hb0 : b 0 = 0 := by simp [b]
    have hbL : b L = p := by simp [b, hLv]
    set S1' : ℝ := ∑ n ∈ Finset.Ico 1 (p - h), ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2
    have hsig_split : sigma1 p h = (h : ℝ) ^ 2 + S1' := by
      rw [sigma1, show Finset.Ico 0 (p - h) = insert 0 (Finset.Ico 1 (p - h)) by
        ext n; simp; omega, Finset.sum_insert (by simp)]
      simp [S1']
    let cell (j k : ℕ) : Finset ℕ :=
      (Finset.Ico (a j) (a (j + 1))).filter
        fun n ↦ 1 ≤ n ∧ modInvRep p n ∈ Finset.Ico (b k) (b (k + 1))
    have hpart_b : ∀ (n : ℕ), ∑ k ∈ Finset.range L,
        (if modInvRep p n ∈ Finset.Ico (b k) (b (k + 1)) then (1 : ℕ) else 0) = 1 := by
      intro n
      have h1 : ∀ k : ℕ, (if modInvRep p n ∈ Finset.Ico (b k) (b (k + 1)) then (1 : ℕ) else 0) =
          ∑ m ∈ Finset.Ico (b k) (b (k + 1)), if m = modInvRep p n then 1 else 0 := fun k ↦ by simp
      simp_rw [h1, ← sum_Ico_partition b hb_mono]
      rw [hb0, hbL, Finset.sum_ite_eq']
      simp [modInvRep_lt (p := p) n]
    have hS1'_grid : S1' = ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
        ∑ n ∈ cell j k, ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 := by
      have hrewrite : S1' = ∑ n ∈ Finset.Ico (a 0) (a L),
          if 1 ≤ n then ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 else 0 := by
        rw [ha0, haL, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext n; simp; omega) fun _ _ ↦ rfl
      rw [hrewrite, sum_Ico_partition a ha_mono]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∀ n ∈ Finset.Ico (a j) (a (j + 1)),
          (if 1 ≤ n then ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 else 0) =
            ∑ k ∈ Finset.range L,
              if 1 ≤ n ∧ modInvRep p n ∈ Finset.Ico (b k) (b (k + 1)) then
                ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 else 0 := by
        intro n _
        by_cases hn1 : 1 ≤ n
        · simp only [hn1, true_and, ↓reduceIte]
          have h1R : ∑ k ∈ Finset.range L,
              (if modInvRep p n ∈ Finset.Ico (b k) (b (k + 1)) then (1 : ℝ) else 0) = 1 := by
            have := congrArg (Nat.cast (R := ℝ)) (hpart_b n)
            simpa [Nat.cast_sum, apply_ite (Nat.cast (R := ℝ))] using this
          calc ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2
              = ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 *
                  ∑ k ∈ Finset.range L,
                    (if modInvRep p n ∈ Finset.Ico (b k) (b (k + 1)) then (1 : ℝ) else 0) := by
                  rw [h1R, mul_one]
            _ = _ := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
        · simp [hn1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_filter]
    have hcell_sum_le : ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, ((cell j k).card : ℝ) ≤ p := by
      have hcard_eq : ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, (cell j k).card =
          (Finset.Ico 1 (p - h)).card := by
        have h1 : (Finset.Ico 1 (p - h)).card =
            ∑ n ∈ Finset.Ico (a 0) (a L), if 1 ≤ n then 1 else 0 := by
          rw [ha0, haL, ← Finset.sum_filter,
            show (Finset.Ico 0 (p - h)).filter (1 ≤ ·) = Finset.Ico 1 (p - h) by ext n; simp; omega,
            Finset.sum_const, smul_eq_mul, mul_one]
        rw [h1, sum_Ico_partition a ha_mono]
        symm
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2 : ∑ k ∈ Finset.range L, (cell j k).card =
            ∑ n ∈ Finset.Ico (a j) (a (j + 1)), ∑ k ∈ Finset.range L,
              if 1 ≤ n ∧ modInvRep p n ∈ Finset.Ico (b k) (b (k + 1)) then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [cell, Finset.card_filter]
        rw [h2]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hn1 : 1 ≤ n
        · simpa [hn1] using (hpart_b n).symm
        · simp [hn1]
      have hnat : ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, (cell j k).card ≤ p := by
        rw [hcard_eq, Nat.card_Ico]; omega
      exact_mod_cast hnat
    set S_disc : ℝ := ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
        ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 * ((cell j k).card : ℝ)
    have hstep1 : |S1' - S_disc| ≤ 8 * (p : ℝ) ^ 3 / L := by
      rw [hS1'_grid, ← Finset.sum_sub_distrib]
      calc |_| ≤ ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
              |∑ n ∈ cell j k, (((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 -
                ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
              ((cell j k).card : ℝ) * (8 * (p : ℝ) ^ 2 / L) := by
            refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_range] at hj hk
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hcell_pt : ∀ n ∈ cell j k,
                |((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 -
                  ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2| ≤ 8 * (p : ℝ) ^ 2 / L := by
              intro n hn
              rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico] at hn
              have hn_lo : (j : ℝ) * u - 1 < (n : ℝ) := by
                have h2 : (a j : ℝ) ≤ n := by exact_mod_cast hn.1.1
                linarith [Nat.lt_floor_add_one ((j : ℝ) * u)]
              have hn_hi : (n : ℝ) < ((j : ℝ) + 1) * u := by
                have h1 : (n : ℝ) < (a (j + 1) : ℝ) := by exact_mod_cast hn.1.2
                have h2 : (a (j + 1) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * u := Nat.floor_le (by positivity)
                push_cast at h2; linarith
              have hm_lo : (k : ℝ) * v - 1 < (modInvRep p n : ℝ) := by
                have h2 : (b k : ℝ) ≤ modInvRep p n := by exact_mod_cast hn.2.2.1
                linarith [Nat.lt_floor_add_one ((k : ℝ) * v)]
              have hm_hi : (modInvRep p n : ℝ) < ((k : ℝ) + 1) * v := by
                have h1 : (modInvRep p n : ℝ) < (b (k + 1) : ℝ) := by exact_mod_cast hn.2.2.2
                have h2 : (b (k + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * v := Nat.floor_le (by positivity)
                push_cast at h2; linarith
              have hdiff_lin : |((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) -
                  ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v)| ≤ 4 * v := by
                rw [abs_le]; constructor <;> linarith
              have hn_lt_ph : (n : ℝ) ≤ ((p - h : ℕ) : ℝ) := by
                have h1 := lt_of_lt_of_le hn.1.2 (ha_mono (by omega : j + 1 ≤ L))
                rw [haL] at h1; exact_mod_cast h1.le
              have hm_le_p : (modInvRep p n : ℝ) ≤ p := by
                exact_mod_cast (modInvRep_lt (p := p) n).le
              have hju_le : (j : ℝ) * u ≤ ((p - h : ℕ) : ℝ) := by
                have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj.le
                nlinarith
              have hkv_le : (k : ℝ) * v ≤ p := by
                have hkL : (k : ℝ) ≤ L := by exact_mod_cast hk.le
                nlinarith
              have hph_eq : ((p - h : ℕ) : ℝ) + (h : ℝ) = (p : ℝ) := by
                rw [Nat.cast_sub hh]; ring
              have hsum_lin : |((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) +
                  ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v)| ≤ 2 * p := by
                rw [abs_le]
                constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) h,
                  Nat.cast_nonneg (α := ℝ) (modInvRep p n),
                  mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hu_nn,
                  mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (by positivity : 0 ≤ v)]
              have hfac : ((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) ^ 2 -
                  ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 =
                  (((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) -
                    ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v)) *
                  (((n : ℝ) + (h : ℝ) - (modInvRep p n : ℝ)) +
                    ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v)) := by ring
              rw [hfac, abs_mul]
              calc |_| * |_| ≤ (4 * v) * (2 * p) :=
                    mul_le_mul hdiff_lin hsum_lin (abs_nonneg _) (by positivity)
                _ = 8 * (p : ℝ) ^ 2 / L := by dsimp only [v]; ring
            calc ∑ n ∈ cell j k, |_| ≤ ∑ _n ∈ cell j k, (8 * (p : ℝ) ^ 2 / L) :=
                  Finset.sum_le_sum hcell_pt
              _ = ((cell j k).card : ℝ) * (8 * (p : ℝ) ^ 2 / L) := by simp
        _ = (∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, ((cell j k).card : ℝ)) *
              (8 * (p : ℝ) ^ 2 / L) := by simp_rw [← Finset.sum_mul]
        _ ≤ (p : ℝ) * (8 * (p : ℝ) ^ 2 / L) :=
            mul_le_mul_of_nonneg_right hcell_sum_le (by positivity)
        _ = 8 * (p : ℝ) ^ 3 / L := by ring
    set S_quad : ℝ := (u * v / p) * ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
        ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2
    have hstep2 : |S_disc - S_quad| ≤
        (C₀ + 12) * (L : ℝ) ^ 2 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
      have hcell_count : ∀ j < L, ∀ k < L,
          |((cell j k).card : ℝ) - u * v / p| ≤ C₀ * Real.sqrt p * (Real.log p) ^ 2 + 3 / L := by
        intro j hj k hk
        have hbij : (cell j k).card =
            ((Finset.Ico (a j) (a (j + 1)) ×ˢ Finset.Ico (b k) (b (k + 1))).filter
              fun ab ↦ (ab.1 : ZMod p) * (ab.2 : ZMod p) = 1).card := by
          refine Finset.card_nbij (fun n ↦ (n, modInvRep p n)) ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_coe, Finset.mem_filter] at hn
            have hn_lt : n < p := by
              have h1 := lt_of_lt_of_le (Finset.mem_Ico.mp hn.1).2 (ha_mono (by omega : j + 1 ≤ L))
              rw [haL] at h1; omega
            have hn0 : (n : ZMod p) ≠ 0 := fun h0 ↦ by
              have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0); omega
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨hn.1, hn.2.2⟩, ?_⟩
            dsimp only; simp only [modInvRep_def, ZMod.natCast_zmod_val, mul_inv_cancel₀ hn0]
          · intro n₁ _ n₂ _ heq; exact congrArg Prod.fst heq
          · intro ab hab
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
            have ha0 : ab.1 ≠ 0 := fun h0 ↦ by
              have := hab.2; rw [h0, Nat.cast_zero, zero_mul] at this; exact zero_ne_one this
            have hb_lt : ab.2 < p := by
              have h1 := lt_of_lt_of_le (Finset.mem_Ico.mp hab.1.2).2
                (hb_mono (by omega : k + 1 ≤ L))
              rwa [hbL] at h1
            have hb_eq : ab.2 = modInvRep p ab.1 := by
              rw [modInvRep_def, inv_eq_of_mul_eq_one_right hab.2, ZMod.val_natCast_of_lt hb_lt]
            exact ⟨ab.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨hab.1.1, by omega, hb_eq ▸ hab.1.2⟩), Prod.ext rfl hb_eq.symm⟩
        have ha_le : a j ≤ a (j + 1) := ha_mono (Nat.le_succ j)
        have ha_p : a (j + 1) ≤ p := (ha_mono (by omega : j + 1 ≤ L)).trans (by rw [haL]; omega)
        have hb_le : b k ≤ b (k + 1) := hb_mono (Nat.le_succ k)
        have hb_p : b (k + 1) ≤ p := (hb_mono (by omega : k + 1 ≤ L)).trans (by rw [hbL])
        have hleh := hInt hp ha_le ha_p hb_le hb_p
        rw [← hbij] at hleh
        have hA_close : |((a (j + 1) - a j : ℕ) : ℝ) - u| ≤ 1 := by
          rw [Nat.cast_sub ha_le]
          have h1 : (a j : ℝ) ≤ (j : ℝ) * u := Nat.floor_le (by positivity)
          have h2 : (j : ℝ) * u - 1 < (a j : ℝ) := by linarith [Nat.lt_floor_add_one ((j : ℝ) * u)]
          have hcast : ((j + 1 : ℕ) : ℝ) * u = ((j : ℝ) + 1) * u := by push_cast; ring
          have h3 : (a (j + 1) : ℝ) ≤ ((j : ℝ) + 1) * u :=
            (Nat.floor_le (a := ((j + 1 : ℕ) : ℝ) * u) (by positivity)).trans_eq hcast
          have h4 : ((j : ℝ) + 1) * u - 1 < (a (j + 1) : ℝ) := by
            have h := Nat.lt_floor_add_one (((j + 1 : ℕ) : ℝ) * u)
            dsimp only [a]; linarith
          rw [abs_le]; constructor <;> linarith
        have hB_close : |((b (k + 1) - b k : ℕ) : ℝ) - v| ≤ 1 := by
          rw [Nat.cast_sub hb_le]
          have h1 : (b k : ℝ) ≤ (k : ℝ) * v := Nat.floor_le (by positivity)
          have h2 : (k : ℝ) * v - 1 < (b k : ℝ) := by linarith [Nat.lt_floor_add_one ((k : ℝ) * v)]
          have hcast : ((k + 1 : ℕ) : ℝ) * v = ((k : ℝ) + 1) * v := by push_cast; ring
          have h3 : (b (k + 1) : ℝ) ≤ ((k : ℝ) + 1) * v :=
            (Nat.floor_le (a := ((k + 1 : ℕ) : ℝ) * v) (by positivity)).trans_eq hcast
          have h4 : ((k : ℝ) + 1) * v - 1 < (b (k + 1) : ℝ) := by
            have h := Nat.lt_floor_add_one (((k + 1 : ℕ) : ℝ) * v)
            dsimp only [b]; linarith
          rw [abs_le]; constructor <;> linarith
        have hAB_close : |((a (j + 1) - a j : ℕ) : ℝ) * ((b (k + 1) - b k : ℕ) : ℝ) / p -
            u * v / p| ≤ 3 / L := by
          rw [← sub_div, abs_div, abs_of_pos hp_pos, div_le_iff₀ hp_pos]
          have hA_ub : ((a (j + 1) - a j : ℕ) : ℝ) ≤ 2 * v := by linarith [(abs_le.mp hA_close).2]
          rw [show ((a (j + 1) - a j : ℕ) : ℝ) * ((b (k + 1) - b k : ℕ) : ℝ) - u * v =
              ((a (j + 1) - a j : ℕ) : ℝ) * (((b (k + 1) - b k : ℕ) : ℝ) - v) +
              v * (((a (j + 1) - a j : ℕ) : ℝ) - u) by ring]
          calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
            _ = ((a (j + 1) - a j : ℕ) : ℝ) * |((b (k + 1) - b k : ℕ) : ℝ) - v| +
                v * |((a (j + 1) - a j : ℕ) : ℝ) - u| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                  abs_of_nonneg (show 0 ≤ v by positivity)]
            _ ≤ (2 * v) * 1 + v * 1 := by
                have h1 := mul_le_mul hA_ub hB_close (abs_nonneg _) (by positivity)
                have h2 := mul_le_mul_of_nonneg_left hA_close (by positivity : 0 ≤ v)
                linarith
            _ = 3 / (L : ℝ) * p := by dsimp only [v]; ring
        have htri := abs_add_le
          (((cell j k).card : ℝ) - ((a (j + 1) - a j : ℕ) : ℝ) * ((b (k + 1) - b k : ℕ) : ℝ) / p)
          (((a (j + 1) - a j : ℕ) : ℝ) * ((b (k + 1) - b k : ℕ) : ℝ) / p - u * v / p)
        rw [sub_add_sub_cancel] at htri
        exact htri.trans (add_le_add hleh hAB_close)
      have hdiff_eq : S_disc - S_quad =
          ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
            ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 * (((cell j k).card : ℝ) - u * v / p) := by
        dsimp only [S_disc, S_quad]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdiff_eq]
      have hterm_le : ∀ j ∈ Finset.range L, ∀ k ∈ Finset.range L,
          |((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 * (((cell j k).card : ℝ) - u * v / p)| ≤
            (p : ℝ) ^ 2 * (C₀ * Real.sqrt p * (Real.log p) ^ 2 + 3 / L) := by
        intro j hj k hk
        rw [Finset.mem_range] at hj hk
        have hju_le : (j : ℝ) * u ≤ ((p - h : ℕ) : ℝ) := by
          have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj.le
          exact (mul_le_mul_of_nonneg_right hjL hu_nn).trans_eq hLu
        have hkv_le : (k : ℝ) * v ≤ p := by
          have hkL : (k : ℝ) ≤ L := by exact_mod_cast hk.le
          exact (mul_le_mul_of_nonneg_right hkL (by positivity)).trans_eq hLv
        have hph_eq : ((p - h : ℕ) : ℝ) + (h : ℝ) = (p : ℝ) := by rw [Nat.cast_sub hh]; ring
        have hsq_le : ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 ≤ (p : ℝ) ^ 2 := by
          have h1 : -(p : ℝ) ≤ (j : ℝ) * u + (h : ℝ) - (k : ℝ) * v := by
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hu_nn, Nat.cast_nonneg (α := ℝ) h]
          have h2 : (j : ℝ) * u + (h : ℝ) - (k : ℝ) * v ≤ p := by
            linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (by positivity : 0 ≤ v)]
          exact sq_le_sq.mpr (by rw [abs_of_pos hp_pos, abs_le]; exact ⟨h1, h2⟩)
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hsq_le (hcell_count j hj k hk) (abs_nonneg _) (sq_nonneg _)
      have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt p := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hp.one_le)
      have h3L : 3 / (L : ℝ) ≤ 12 * Real.sqrt p * (Real.log p) ^ 2 := by
        have hdiv : 3 / (L : ℝ) ≤ 3 := div_le_self (by norm_num) hL_ge1
        have h4log : 1 ≤ 4 * Real.sqrt p * (Real.log p) ^ 2 := by
          calc (1 : ℝ) ≤ 4 * (Real.log p) ^ 2 := h1_le_4log2
            _ = 4 * 1 * (Real.log p) ^ 2 := by ring
            _ ≤ 4 * Real.sqrt p * (Real.log p) ^ 2 := by gcongr
        linarith
      calc |∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, _|
          ≤ ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, |_| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _j ∈ Finset.range L, ∑ _k ∈ Finset.range L,
              (p : ℝ) ^ 2 * (C₀ * Real.sqrt p * (Real.log p) ^ 2 + 3 / L) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hterm_le j hj k hk
        _ = (L : ℝ) ^ 2 * (p : ℝ) ^ 2 * (C₀ * Real.sqrt p * (Real.log p) ^ 2 + 3 / L) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((C₀ + 12) * Real.sqrt p * (Real.log p) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (C₀ + 12) * (L : ℝ) ^ 2 * ((p : ℝ) ^ 2 * Real.sqrt p) * (Real.log p) ^ 2 := by ring
        _ = (C₀ + 12) * (L : ℝ) ^ 2 * (p : ℝ) ^ (5 / 2 : ℝ) * (Real.log p) ^ 2 := by
            rw [rpow_five_halves' hp_pos]
    have hstep3 : |S_quad -
        ((p - h : ℕ) : ℝ) * ((p : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * (p : ℝ)) / 6| ≤
        (p : ℝ) ^ 3 / L := by
      have hdouble : ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L,
            ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 =
          (L : ℝ) * u ^ 2 * (∑ j ∈ Finset.range L, (j : ℝ) ^ 2) +
          (L : ℝ) * v ^ 2 * (∑ k ∈ Finset.range L, (k : ℝ) ^ 2) +
          (L : ℝ) ^ 2 * (h : ℝ) ^ 2 +
          2 * (L : ℝ) * (h : ℝ) * (u - v) * (∑ j ∈ Finset.range L, (j : ℝ)) -
          2 * u * v * (∑ j ∈ Finset.range L, (j : ℝ)) ^ 2 := by
        have hexp : ∀ j k : ℕ, ((j : ℝ) * u + (h : ℝ) - (k : ℝ) * v) ^ 2 =
            (u ^ 2 * (j : ℝ) ^ 2 + (h : ℝ) ^ 2 + (2 * (h : ℝ) * u) * (j : ℝ)) +
            (v ^ 2 * (k : ℝ) ^ 2 - (2 * (h : ℝ) * v) * (k : ℝ)) -
            (2 * u * v * (j : ℝ)) * (k : ℝ) := fun j k ↦ by ring
        simp_rw [hexp]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hSquad_exact : S_quad -
          ((p - h : ℕ) : ℝ) * ((p : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * (p : ℝ)) / 6 =
          ((p - h : ℕ) : ℝ) * (h : ℝ) ^ 2 / (2 * L) +
          ((p - h : ℕ) : ℝ) * (-(p : ℝ) ^ 2 + (p : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) /
            (6 * (L : ℝ) ^ 2) := by
        dsimp only [S_quad]
        rw [hdouble, sum_range_id_real, sum_range_sq_real']
        dsimp only [u, v]
        rw [Nat.cast_sub hh]
        field_simp [hp_pos.ne', hL_pos.ne']
        ring
      rw [hSquad_exact]
      have hph_le : ((p - h : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p h
      have hh_le : (h : ℝ) ≤ p := by exact_mod_cast hh
      have hph_nn : 0 ≤ ((p - h : ℕ) : ℝ) := Nat.cast_nonneg _
      have hh_nn : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
      have ht1 : |((p - h : ℕ) : ℝ) * (h : ℝ) ^ 2 / (2 * L)| ≤ (p : ℝ) ^ 3 / (2 * L) := by
        rw [abs_of_nonneg (by positivity)]
        have hnum : ((p - h : ℕ) : ℝ) * (h : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by
          calc ((p - h : ℕ) : ℝ) * (h : ℝ) ^ 2 ≤ (p : ℝ) * (p : ℝ) ^ 2 := by gcongr
            _ = (p : ℝ) ^ 3 := by ring
        exact div_le_div_of_nonneg_right hnum (by positivity)
      have ht2 : |((p - h : ℕ) : ℝ) * (-(p : ℝ) ^ 2 + (p : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) /
          (6 * (L : ℝ) ^ 2)| ≤ (p : ℝ) ^ 3 / (2 * L) := by
        rw [abs_div, abs_mul, abs_of_nonneg hph_nn,
          abs_of_pos (by positivity : 0 < 6 * (L : ℝ) ^ 2)]
        have hquad : |-(p : ℝ) ^ 2 + (p : ℝ) * (h : ℝ) + (h : ℝ) ^ 2| ≤ (p : ℝ) ^ 2 := by
          have hph_sq : (p : ℝ) * (h : ℝ) ≤ (p : ℝ) ^ 2 := by
            calc (p : ℝ) * (h : ℝ) ≤ (p : ℝ) * (p : ℝ) := by gcongr
              _ = (p : ℝ) ^ 2 := (sq _).symm
          have hh_sq : (h : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by gcongr
          rw [abs_le]
          constructor
          · linarith [mul_nonneg hp_pos.le hh_nn, sq_nonneg (h : ℝ)]
          · linarith
        have h2L_le : 2 * (L : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
          calc 2 * (L : ℝ) ≤ 6 * (L : ℝ) := by linarith
            _ = 6 * (L : ℝ) * 1 := (mul_one _).symm
            _ ≤ 6 * (L : ℝ) * (L : ℝ) := by gcongr
            _ = 6 * (L : ℝ) ^ 2 := by ring
        calc ((p - h : ℕ) : ℝ) * |_| / (6 * (L : ℝ) ^ 2)
            ≤ (p : ℝ) * (p : ℝ) ^ 2 / (6 * (L : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul hph_le hquad (abs_nonneg _) hp_pos.le)
                (by positivity)
          _ = (p : ℝ) ^ 3 / (6 * (L : ℝ) ^ 2) := by ring
          _ ≤ (p : ℝ) ^ 3 / (2 * L) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h2L_le
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ ≤ (p : ℝ) ^ 3 / (2 * L) + (p : ℝ) ^ 3 / (2 * L) := add_le_add ht1 ht2
        _ = (p : ℝ) ^ 3 / L := by ring
    have hh2_le : (h : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 / L := by
      have hh_le : (h : ℝ) ≤ p := by exact_mod_cast hh
      rw [le_div_iff₀ hL_pos]
      calc (h : ℝ) ^ 2 * (L : ℝ) ≤ (p : ℝ) ^ 2 * (p : ℝ) := by gcongr
        _ = (p : ℝ) ^ 3 := by ring
    have htotal : sigma1 p h -
        ((p - h : ℕ) : ℝ) * ((p : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * (p : ℝ)) / 6 =
        (h : ℝ) ^ 2 + (S1' - S_disc) + (S_disc - S_quad) +
        (S_quad - ((p - h : ℕ) : ℝ) * ((p : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * (p : ℝ)) / 6) := by
      rw [hsig_split]; ring
    rw [htotal]
    have htri1 := abs_add_le ((h : ℝ) ^ 2 + (S1' - S_disc) + (S_disc - S_quad))
      (S_quad - ((p - h : ℕ) : ℝ) * ((p : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * (p : ℝ)) / 6)
    have htri2 := abs_add_le ((h : ℝ) ^ 2 + (S1' - S_disc)) (S_disc - S_quad)
    have htri3 := abs_add_le ((h : ℝ) ^ 2) (S1' - S_disc)
    rw [abs_of_nonneg (sq_nonneg (h : ℝ))] at htri3
    have hp3L_nn : 0 ≤ (p : ℝ) ^ 3 / L := by positivity
    have h13 : 13 * (p : ℝ) ^ 3 / L -
        ((p : ℝ) ^ 3 / L + 8 * (p : ℝ) ^ 3 / L + (p : ℝ) ^ 3 / L) =
        3 * ((p : ℝ) ^ 3 / L) := by ring
    linarith

/-! ### Optimal balancing and `PropositionCG` (`eqDistanceCG`, Theorem 3 part 4) -/

/-- **Squared Euclidean cross-distance estimate** (`eqFinalDistanceCG`, Section 2.2.3): for every
$d \ge 2$ with $p = d + 1$ prime and all $k, l \in \mathrm{Fin}(d + 1)$,
$\mathfrak{d}(\mathfrak{g}_l, \mathfrak{c}_k)^2 = p^3 / 6 + O(p^{17/6} \log^{2/3} p)$. -/
theorem eucDist_sq_pointC_pointG :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      ∀ k l : Fin (d + 1),
      |eucDist (pointG (d + 1) l) (pointC d k) ^ 2 - ((d + 1 : ℕ) : ℝ) ^ 3 / 6| ≤
        C * ((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₁, hC₁, hgrid⟩ := sigma1_grid_approx
  refine ⟨54 + 32 * C₁, by positivity, ?_⟩
  intro d hd hp k l
  have hp_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hp.two_le
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((d + 1 : ℕ) : ℝ) := half_le_log_of_prime' hp
  have hlog_pos : 0 < Real.log ((d + 1 : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge
  set x : ℝ := ((d + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (-2 / 3 : ℝ)
  have hx_pos : 0 < x := by positivity
  set L : ℕ := max 1 ⌊x⌋₊
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hx6 : x ^ 6 = ((d + 1 : ℕ) : ℝ) / (Real.log ((d + 1 : ℕ) : ℝ)) ^ 4 := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast (((d + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) 6,
      ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((Real.log ((d + 1 : ℕ) : ℝ)) ^ (-2 / 3 : ℝ)) 6,
      ← Real.rpow_mul hlog_pos.le]
    norm_num
    rw [div_eq_mul_inv]
  have hx_le_p : x ≤ ((d + 1 : ℕ) : ℝ) := by
    have hlog4 : (1 / 16 : ℝ) ≤ (Real.log ((d + 1 : ℕ) : ℝ)) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog_ge 4
      linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    have hx6_le : x ^ 6 ≤ ((d + 1 : ℕ) : ℝ) ^ 6 := by
      rw [hx6, div_le_iff₀ (pow_pos hlog_pos 4)]
      have hp5 : (32 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 5 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 5
        linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
      calc ((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * 2 := by linarith
        _ = ((d + 1 : ℕ) : ℝ) * 32 * (1 / 16) := by ring
        _ ≤ ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ^ 5 * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp5 hp_pos.le) hlog4 (by norm_num) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) ^ 6 * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 4 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hp_pos.le hx6_le
  have hLp : L ≤ d + 1 := max_le hp.one_le (Nat.floor_le_of_le hx_le_p)
  have hx_ge_quarter : (1 / 4 : ℝ) ≤ x := by
    have hq_pos : 0 < ((d + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hlog_ub : Real.log ((d + 1 : ℕ) : ℝ) ≤ 4 * ((d + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hq_pos
      rw [Real.log_rpow hp_pos] at h1; linarith
    have hlog4_ub : (Real.log ((d + 1 : ℕ) : ℝ)) ^ 4 ≤ 256 * ((d + 1 : ℕ) : ℝ) := by
      have h4 := pow_le_pow_left₀ hlog_pos.le hlog_ub 4
      have hrp4 : (((d + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = ((d + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast (((d + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hp_pos.le]
        norm_num
      linarith [show (4 * ((d + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 =
        256 * (((d + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 by ring]
    have hq6_le : (1 / 4 : ℝ) ^ 6 ≤ x ^ 6 := by
      rw [hx6, le_div_iff₀ (pow_pos hlog_pos 4)]
      norm_num
      push_cast at hlog4_ub
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hx_pos.le hq6_le
  have hL_ge : x / 2 ≤ L := by
    by_cases hx2 : x < 2
    · linarith [show (1 : ℝ) ≤ L by exact_mod_cast hL1]
    · push Not at hx2
      have hfl : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have hle : (⌊x⌋₊ : ℝ) ≤ L := by exact_mod_cast le_max_right 1 ⌊x⌋₊
      linarith
  have hL_le : (L : ℝ) ≤ 4 * x := by
    rcases max_choice 1 ⌊x⌋₊ with heq | heq
    · rw [show L = 1 from heq]; norm_num; linarith
    · rw [show L = ⌊x⌋₊ from heq]; exact (Nat.floor_le hx_pos.le).trans (by linarith)
  rw [eucDist_pointG_pointC_eq_zero d k l]
  set h_fin : Fin (d + 1) := ⟨(k.val + (d + 1) - l.val) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
  set h : ℕ := h_fin.val
  have hh_lt : h < d + 1 := h_fin.isLt
  rw [eucDist_sq_zero_eq_sigma1_add_sigma2 d h_fin]
  have hg1 := hgrid hp hh_lt.le hL1 hLp
  have hg2 := hgrid hp (Nat.sub_le (d + 1) h) hL1 hLp
  have href := abs_sigma2_sub_sigma1_le hp hh_lt
  have halg :
      ((d + 1 - h : ℕ) : ℝ) *
        (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6 +
      ((d + 1 - (d + 1 - h) : ℕ) : ℝ) *
        (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * ((d + 1 - h : ℕ) : ℝ) ^ 2 -
          ((d + 1 - h : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6 =
      ((d + 1 : ℕ) : ℝ) ^ 3 / 6 := by
    rw [show d + 1 - (d + 1 - h) = h by omega, Nat.cast_sub hh_lt.le]; ring
  have hsplit : sigma1 (d + 1) h + sigma2 (d + 1) h - ((d + 1 : ℕ) : ℝ) ^ 3 / 6 =
      (sigma1 (d + 1) h - ((d + 1 - h : ℕ) : ℝ) *
        (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6) +
      (sigma2 (d + 1) h - sigma1 (d + 1) (d + 1 - h)) +
      (sigma1 (d + 1) (d + 1 - h) - ((d + 1 - (d + 1 - h) : ℕ) : ℝ) *
        (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * ((d + 1 - h : ℕ) : ℝ) ^ 2 -
          ((d + 1 - h : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6) := by linarith
  have hp2_le : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 3 / L := by
    rw [le_div_iff₀ hL_pos]
    have hLpR : (L : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hLp
    nlinarith [sq_nonneg ((d + 1 : ℕ) : ℝ)]
  have hcomb : |sigma1 (d + 1) h + sigma2 (d + 1) h - ((d + 1 : ℕ) : ℝ) ^ 3 / 6| ≤
      27 * (((d + 1 : ℕ) : ℝ) ^ 3 / L) +
        2 * C₁ * ((L : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) *
          (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [hsplit]
    have htri1 := abs_add_le
      ((sigma1 (d + 1) h - ((d + 1 - h : ℕ) : ℝ) *
          (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6) +
        (sigma2 (d + 1) h - sigma1 (d + 1) (d + 1 - h)))
      (sigma1 (d + 1) (d + 1 - h) - ((d + 1 - (d + 1 - h) : ℕ) : ℝ) *
        (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * ((d + 1 - h : ℕ) : ℝ) ^ 2 -
          ((d + 1 - h : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6)
    have htri2 := abs_add_le
      (sigma1 (d + 1) h - ((d + 1 - h : ℕ) : ℝ) *
        (((d + 1 : ℕ) : ℝ) ^ 2 + 2 * (h : ℝ) ^ 2 - (h : ℝ) * ((d + 1 : ℕ) : ℝ)) / 6)
      (sigma2 (d + 1) h - sigma1 (d + 1) (d + 1 - h))
    have hdiv_eq : 13 * ((d + 1 : ℕ) : ℝ) ^ 3 / (L : ℝ) =
        13 * (((d + 1 : ℕ) : ℝ) ^ 3 / (L : ℝ)) := by ring
    have hmul_eq : C₁ * (L : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) *
        (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 =
        C₁ * ((L : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) *
          (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2) := by ring
    linarith
  have hp3_div_x : ((d + 1 : ℕ) : ℝ) ^ 3 / x =
      ((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
    dsimp only [x]
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hlog_pos.le,
      ← Real.rpow_natCast ((d + 1 : ℕ) : ℝ) 3, ← Real.rpow_neg hp_pos.le,
      ← Real.rpow_add hp_pos]
    norm_num
  have hx2_mul : x ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 =
      ((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
    dsimp only [x]
    rw [mul_pow, ← Real.rpow_natCast (((d + 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) 2,
      ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((Real.log ((d + 1 : ℕ) : ℝ)) ^ (-2 / 3 : ℝ)) 2,
      ← Real.rpow_mul hlog_pos.le, ← Real.rpow_natCast (Real.log ((d + 1 : ℕ) : ℝ)) 2]
    have hp_comb : ((d + 1 : ℕ) : ℝ) ^ ((1 / 6 : ℝ) * 2) * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) =
        ((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
    have hl_comb : (Real.log ((d + 1 : ℕ) : ℝ)) ^ ((-2 / 3 : ℝ) * 2) *
        (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 : ℝ) =
        (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hlog_pos]; norm_num
    calc _ = (((d + 1 : ℕ) : ℝ) ^ ((1 / 6 : ℝ) * 2) * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ)) *
          ((Real.log ((d + 1 : ℕ) : ℝ)) ^ ((-2 / 3 : ℝ) * 2) *
            (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 : ℝ)) := by norm_num; ring
      _ = ((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
          rw [hp_comb, hl_comb]
  have hterm1 : ((d + 1 : ℕ) : ℝ) ^ 3 / L ≤
      2 * (((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) := by
    calc ((d + 1 : ℕ) : ℝ) ^ 3 / L
        ≤ ((d + 1 : ℕ) : ℝ) ^ 3 / (x / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hL_ge
      _ = 2 * (((d + 1 : ℕ) : ℝ) ^ 3 / x) := by ring
      _ = _ := by rw [hp3_div_x]
  have hterm2 : (L : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 ≤
      16 * (((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)) := by
    have hLsq : (L : ℝ) ^ 2 ≤ 16 * x ^ 2 := by nlinarith
    calc (L : ℝ) ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2
        ≤ (16 * x ^ 2) * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2 := by
          gcongr
      _ = 16 * (x ^ 2 * ((d + 1 : ℕ) : ℝ) ^ (5 / 2 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ 2) := by
          ring
      _ = _ := by rw [hx2_mul]
  calc |sigma1 (d + 1) h + sigma2 (d + 1) h - ((d + 1 : ℕ) : ℝ) ^ 3 / 6|
      ≤ 27 * (2 * (((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ))) +
          2 * C₁ * (16 * (((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) *
            (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hterm1 (by norm_num : (0 : ℝ) ≤ 27)
        have := mul_le_mul_of_nonneg_left hterm2 (by positivity : (0 : ℝ) ≤ 2 * C₁)
        linarith
    _ = (54 + 32 * C₁) * ((d + 1 : ℕ) : ℝ) ^ (17 / 6 : ℝ) *
          (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by ring

/-- **Proposition `PropositionCG`** (`eqDistanceCG`, Section 2.2.3): for every $d \ge 2$ with
$p = d + 1$ prime and all vertices $\mathfrak{c}_k \in \mathscr{C}$,
$\mathfrak{g}_l \in \mathscr{G}$,
$\mathfrak{d}_d(\mathfrak{g}_l, \mathfrak{c}_k) = 1 / \sqrt{6} + O(p^{-1/6} \log^{2/3} p)$. -/
theorem propositionCG :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 2 ≤ d → (d + 1).Prime →
      ∀ k l : Fin (d + 1),
      |polytopeNormDist d (pointG (d + 1) l) (pointC d k) - 1 / Real.sqrt 6| ≤
        C * ((d + 1 : ℕ) : ℝ) ^ (-1 / 6 : ℝ) * (Real.log ((d + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  obtain ⟨C₀, hC₀, hsq⟩ := eucDist_sq_pointC_pointG
  refine ⟨12 * C₀ + 12, by positivity, ?_⟩
  intro d hd hp k l
  set p : ℝ := ((d + 1 : ℕ) : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp.one_le
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log p := half_le_log_of_prime' hp
  have hlog_pos : 0 < Real.log p := lt_of_lt_of_le (by norm_num) hlog_ge
  have h1 := abs_polytopeNormDist_sub_inv_sqrt_six_le hd (hsq hd hp k l)
  have hp_div : p ^ (17 / 6 : ℝ) / p ^ 3 = p ^ (-1 / 6 : ℝ) := by
    rw [← Real.rpow_natCast p 3, ← Real.rpow_sub hp_pos]; norm_num
  have hterm1 : 4 * (C₀ * p ^ (17 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) / p ^ 3 =
      4 * C₀ * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    calc _ = 4 * C₀ * (p ^ (17 / 6 : ℝ) / p ^ 3) * (Real.log p) ^ (2 / 3 : ℝ) := by ring
      _ = _ := by rw [hp_div]
  have hlog23 : (1 / 2 : ℝ) ≤ (Real.log p) ^ (2 / 3 : ℝ) := by
    have hpow : (1 / 2 : ℝ) ^ (3 : ℕ) ≤ ((Real.log p) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((Real.log p) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hlog_pos.le]
      norm_num; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
  have hp_inv_le : 1 / p ≤ p ^ (-1 / 6 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one p]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
  have hterm2 : 2 / p ≤ 4 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by
    calc 2 / p = 2 * (1 / p) := by ring
      _ ≤ 2 * p ^ (-1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hp_inv_le (by norm_num)
      _ = 4 * p ^ (-1 / 6 : ℝ) * (1 / 2) := by ring
      _ ≤ 4 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog23 (by positivity)
  calc |polytopeNormDist d (pointG (d + 1) l) (pointC d k) - 1 / Real.sqrt 6|
      ≤ 3 * (4 * C₀ * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) +
          4 * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) := by rw [hterm1] at h1; linarith
    _ = (12 * C₀ + 12) * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) := by ring

/-- **Proposition `PropositionCG` / Theorem 3, part 4**: as $p = d + 1 \to \infty$ through primes,
the limit set of normalized distances between points of $\mathscr{C}$ and points of $\mathscr{G}$
is the singleton $\{1 / \sqrt{6}\}$. -/
theorem isLimitSet_dist_polytopeCG :
    IsLimitSet primeDimFilter
      (fun d ↦ {r : ℝ | ∃ c ∈ polytopeC d, ∃ g ∈ polytopeG (d + 1),
        r = polytopeNormDist d c g})
      {1 / Real.sqrt 6} := by
  rw [isLimitSet_singleton_iff]
  obtain ⟨C, hC, hprop⟩ := propositionCG
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · rw [eventually_primeDimFilter]
    obtain ⟨D, hD⟩ := exists_nat_gt ((4 * C / ε) ^ 12)
    refine ⟨D, fun d hdD hd2 hp r hr ↦ ?_⟩
    rcases hr with ⟨c, hc, g, hg, rfl⟩
    rw [polytopeC_def, Finset.mem_image] at hc
    rw [polytopeG_def, Finset.mem_image] at hg
    obtain ⟨k, _, rfl⟩ := hc; obtain ⟨l, _, rfl⟩ := hg
    rw [polytopeNormDist_comm]
    set p : ℝ := ((d + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hlog_pos : 0 < Real.log p := lt_of_lt_of_le (by norm_num) (half_le_log_of_prime' hp)
    have hlog23_ub : (Real.log p) ^ (2 / 3 : ℝ) ≤ 4 * p ^ (1 / 12 : ℝ) := by
      have h1 := Real.rpow_le_rpow hlog_pos.le (log_le_eight_rpow_eighth hp_pos)
        (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp_pos.le] at h1
      have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
        have h3 : ((8 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (4 : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast ((8 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (pow_left_inj₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
      rw [h8, show (1 / 8 : ℝ) * (2 / 3 : ℝ) = (1 / 12 : ℝ) by norm_num] at h1
      exact h1
    have hprod_le : p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) ≤ 4 / p ^ (1 / 12 : ℝ) := by
      calc p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)
          ≤ p ^ (-1 / 6 : ℝ) * (4 * p ^ (1 / 12 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog23_ub (by positivity)
        _ = 4 * (p ^ (-1 / 6 : ℝ) * p ^ (1 / 12 : ℝ)) := by ring
        _ = 4 * p ^ (-1 / 12 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
        _ = 4 / p ^ (1 / 12 : ℝ) := by
            rw [show (-1 / 12 : ℝ) = -(1 / 12 : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
              div_eq_mul_inv (4 : ℝ)]
    have hp_gt : (4 * C / ε) ^ 12 < p := hD.trans (Nat.cast_lt.mpr (by omega : D < d + 1))
    have hrp_gt : 4 * C / ε < p ^ (1 / 12 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hp_gt (by norm_num : (0 : ℝ) < 1 / 12)
      have hlhs : ((4 * C / ε) ^ 12) ^ (1 / 12 : ℝ) = 4 * C / ε := by
        rw [← Real.rpow_natCast (4 * C / ε) 12, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [hlhs] at h1
    have herr_lt : C * (4 / p ^ (1 / 12 : ℝ)) < ε := by
      rw [show C * (4 / p ^ (1 / 12 : ℝ)) = (4 * C) / p ^ (1 / 12 : ℝ) by ring,
        div_lt_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
      linarith [(div_lt_iff₀ hε).mp hrp_gt]
    calc |polytopeNormDist d (pointG (d + 1) l) (pointC d k) - 1 / Real.sqrt 6|
        ≤ C * (p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) := by
          have := hprop hd2 hp k l
          linarith [show C * p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ) =
            C * (p ^ (-1 / 6 : ℝ) * (Real.log p) ^ (2 / 3 : ℝ)) by ring]
      _ ≤ C * (4 / p ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hprod_le hC.le
      _ < ε := herr_lt
  · rw [eventually_primeDimFilter]
    refine ⟨2, fun d _ _ _ ↦ ?_⟩
    exact ⟨polytopeNormDist d (pointC d ⟨0, Nat.succ_pos d⟩)
        (pointG (d + 1) ⟨0, Nat.succ_pos d⟩),
      pointC d ⟨0, Nat.succ_pos d⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      pointG (d + 1) ⟨0, Nat.succ_pos d⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩

end Papers.arxiv_2204_03147

end
