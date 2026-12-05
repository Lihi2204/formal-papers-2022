module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the Generalized Reciprocal Equation in Non-Archimedean Fields

This module formalizes the core non-Archimedean generalized Hyers–Ulam stability theorem
(Section 4, `Theorem \ref{theo2}`) of Idir Sadani, *"Stability of a new generalized reciprocal type
functional equation"* (`arXiv:2206.03561`), together with its forward-iteration counterpart,
uniqueness among nowhere-vanishing solutions, and reusable ultrametric iteration helpers.

## Main declarations

- `Papers.arxiv_2206_03561.diffOpNonarch_two_self`:
  diagonal evaluation $\Lambda_f(x, x) = f(3x) - 3^{-2} f(x)$ for $l = 2$.
- `Papers.arxiv_2206_03561.nonarch_stability_general_two`,
  `Papers.arxiv_2206_03561.nonarch_stability_general`:
  backward-iteration non-Archimedean generalized Hyers–Ulam stability (`Theorem \ref{theo2}`) for
  $l = 2$ and general $l \ge 1$ on the genuine well-defined domain of $\Lambda(x, y)$,
  establishing the explicit limit formula $g(x) = \lim_{m \to \infty} 3^{-lm} f(3^{-m} x)$,
  `IsReciprocalEqNonarch`, scaling compatibility, both the sharp exponent-$k$ supremum bound and
  the exponent-$(k+1)$ bound, and uniqueness among scaling-compatible reciprocal solutions.
- `Papers.arxiv_2206_03561.nonarch_stability_unique_of_ne_zero`,
  `Papers.arxiv_2206_03561.nonarch_stability_unique_of_ne_zero_two`:
  uniqueness among everywhere-nonzero reciprocal solutions for general $l \ge 1$ and $l = 2$.
- `Papers.arxiv_2206_03561.nonarch_stability_forward_two`,
  `Papers.arxiv_2206_03561.nonarch_stability_forward`:
  forward-iteration counterparts $g(x) = \lim_{m \to \infty} 3^{lm} f(3^m x)$ for $l = 2$ and
  general $l \ge 1$.
- `Papers.arxiv_2206_03561.iSup_le_shift_one`,
  `Papers.arxiv_2206_03561.eq_of_iter_geom_bound`,
  `Papers.arxiv_2206_03561.norm_three_pow_step`,
  `Papers.arxiv_2206_03561.norm_inv_three_mul_rpow`,
  `Papers.arxiv_2206_03561.norm_three_mul_rpow`:
  reusable ultrametric supremum, geometric uniqueness, and scaling helpers.

Repaired `Corollaries 5–9` are formalized in `Papers.arxiv_2206_03561.NonarchCorollaries`, and
concrete non-vacuity witnesses and counterexamples in $\mathbb{Q}_2$ and $\mathbb{Q}_3$ are
formalized in `Papers.arxiv_2206_03561.NonarchExamples`.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`), Section 4:
  - `Theorem \ref{theo2}` (lines 288–298): `nonarch_stability_general_two`,
    `nonarch_stability_general`, `nonarch_stability_unique_of_ne_zero`,
    `nonarch_stability_unique_of_ne_zero_two`, `nonarch_stability_forward_two`,
    `nonarch_stability_forward`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md` for full details on Section 4
discrepancies.
-/

public section

namespace Papers.arxiv_2206_03561

/-! ### Ultrametric Iteration, Scaling, and Diagonal Helpers -/

private lemma eq_pow_mul_iter {A B : Type*} [Field A] [Field B] (u : Aˣ) {c : B} (hc : c ≠ 0)
    (h : Aˣ → B) (hh : ∀ z : Aˣ, h (u * z) = c⁻¹ * h z) (n : ℕ) (z : Aˣ) :
    h z = c ^ n * h (u ^ n * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hu : u ^ (n + 1) * z = u * (u ^ n * z) := by rw [pow_succ', mul_assoc]
    rw [hu, hh (u ^ n * z), pow_succ, mul_assoc (c ^ n) c _, mul_inv_cancel_left₀ hc]
    exact ih z

private lemma norm_pow_mul_sub_le_max {B : Type*} [NormedField B] [IsUltrametricDist B]
    (c : B) (n : ℕ) {a b₁ b₂ : B} {M : ℝ} (h₁ : ‖a - b₁‖ ≤ M) (h₂ : ‖a - b₂‖ ≤ M) :
    ‖c‖ ^ n * ‖b₁ - b₂‖ ≤ ‖c‖ ^ n * M := by
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg c) n)
  have hsplit : b₁ - b₂ = -(a - b₁) + (a - b₂) := by ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  rw [norm_neg]
  exact max_le h₁ h₂

private lemma two_mul_self_add_ne_zero {A : Type*} [Field A] (h3A : (3 : A) ≠ 0) (x : Aˣ) :
    2 * (x : A) + (x : A) ≠ 0 := by
  have : 2 * (x : A) + (x : A) = 3 * (x : A) := by ring
  rw [this]
  exact mul_ne_zero h3A x.ne_zero

private lemma two_mul_self_sub_ne_zero {A : Type*} [Field A] (x : Aˣ) :
    2 * (x : A) - (x : A) ≠ 0 := by
  have : 2 * (x : A) - (x : A) = (x : A) := by ring
  rw [this]
  exact x.ne_zero

/-- Abstract ultrametric iteration limit and uniqueness lemma shared across backward and forward
stability theorems. -/
private theorem ultrametric_iter_limit {A B : Type*} [Field A] [NormedField B]
    [IsUltrametricDist B] [CompleteSpace B]
    (u : Aˣ) {c : B} (hc : c ≠ 0) (f : Aˣ → B) (H : ℕ → Aˣ → ℝ)
    (hH_nonneg : ∀ (k : ℕ) (x : Aˣ), 0 ≤ H k x)
    (hH_lim : ∀ x : Aˣ, Filter.Tendsto (fun k : ℕ ↦ H k x) Filter.atTop (nhds 0))
    (hH_scale : ∀ (n k : ℕ) (x : Aˣ), ‖c‖ ^ n * H k (u ^ n * x) = H (n + k) x)
    (hstep : ∀ (m : ℕ) (x : Aˣ),
      ‖c ^ m * f (u ^ m * x) - c ^ (m + 1) * f (u ^ (m + 1) * x)‖ ≤ H m x) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto (fun m : ℕ ↦ c ^ m * f (u ^ m * x)) Filter.atTop (nhds (g x))) ∧
      (∀ x : Aˣ, g (u * x) = c⁻¹ * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤ ⨆ k : ℕ, H k x) ∧
      (∀ g' : Aˣ → B,
        (∀ x : Aˣ, g' (u * x) = c⁻¹ * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤ ⨆ k : ℕ, H k x) →
        g' = g) := by
  let s : ℕ → Aˣ → B := fun m x ↦ c ^ m * f (u ^ m * x)
  have hbdd_shift : ∀ (m : ℕ) (x : Aˣ), BddAbove (Set.range fun k : ℕ ↦ H (m + k) x) := by
    intro m x
    simpa only [Function.comp_def, add_comm] using
      ((hH_lim x).comp (Filter.tendsto_add_atTop_nat m)).bddAbove_range
  have hdiff_le : ∀ (m d : ℕ) (x : Aˣ), ‖s m x - s (m + d) x‖ ≤ ⨆ k : ℕ, H (m + k) x := by
    intro m d x
    induction d with
    | zero =>
      rw [add_zero, sub_self, norm_zero]
      exact (hH_nonneg (m + 0) x).trans (le_ciSup (hbdd_shift m x) 0)
    | succ d ih =>
      have hsplit : s m x - s (m + (d + 1)) x =
          (s m x - s (m + d) x) + (s (m + d) x - s (m + d + 1) x) := by
        rw [← add_assoc]
        ring
      rw [hsplit]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
      exact (hstep (m + d) x).trans (le_ciSup (hbdd_shift m x) d)
  have hcauchy : ∀ x : Aˣ, CauchySeq (fun m : ℕ ↦ s m x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hH_lim x) (ε / 2) (half_pos hε)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    wlog hpq : p ≤ q generalizing p q
    · rw [dist_comm]
      exact this q hq p hp (le_of_not_ge hpq)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    rw [dist_eq_norm]
    refine (hdiff_le p d x).trans_lt ?_
    have hsup : (⨆ k : ℕ, H (p + k) x) ≤ ε / 2 := by
      refine ciSup_le fun k ↦ ?_
      have hk := hN (p + k) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hH_nonneg (p + k) x)] at hk
      exact hk.le
    linarith
  let g : Aˣ → B := fun x ↦ Classical.choose (cauchySeq_tendsto_of_complete (hcauchy x))
  have hg_lim : ∀ x : Aˣ, Filter.Tendsto (fun m : ℕ ↦ s m x) Filter.atTop (nhds (g x)) :=
    fun x ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy x))
  have hg_scale : ∀ x : Aˣ, g (u * x) = c⁻¹ * g x := by
    intro x
    have h1 : Filter.Tendsto (fun m : ℕ ↦ s (m + 1) x) Filter.atTop (nhds (g x)) :=
      (hg_lim x).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun m : ℕ ↦ c * s m (u * x)) Filter.atTop (nhds (c * g (u * x))) :=
      tendsto_const_nhds.mul (hg_lim (u * x))
    have heq : (fun m : ℕ ↦ s (m + 1) x) = fun m : ℕ ↦ c * s m (u * x) := by
      ext m
      simp only [s, pow_succ', mul_assoc, mul_left_comm u (u ^ m) x]
    rw [heq] at h1
    have hgc : c * g (u * x) = g x := tendsto_nhds_unique h2 h1
    rw [← hgc, inv_mul_cancel_left₀ hc]
  have hg_bound : ∀ x : Aˣ, ‖f x - g x‖ ≤ ⨆ k : ℕ, H k x := by
    intro x
    have hle : ∀ d : ℕ, ‖f x - s d x‖ ≤ ⨆ k : ℕ, H k x := by
      intro d
      have hs0 : s 0 x = f x := by simp [s]
      simpa only [hs0, zero_add] using hdiff_le 0 d x
    have htend : Filter.Tendsto (fun d : ℕ ↦ ‖f x - s d x‖) Filter.atTop (nhds ‖f x - g x‖) :=
      (tendsto_const_nhds.sub (hg_lim x)).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle)
  refine ⟨g, hg_lim, hg_scale, hg_bound, fun g' hg'_scale hg'_bound ↦ ?_⟩
  ext x
  have hdiff_n : ∀ n : ℕ, ‖g' x - g x‖ ≤ ‖c‖ ^ n * ⨆ k : ℕ, H k (u ^ n * x) := by
    intro n
    rw [eq_pow_mul_iter u hc g' hg'_scale n x, eq_pow_mul_iter u hc g hg_scale n x,
      ← mul_sub, norm_mul, norm_pow]
    exact norm_pow_mul_sub_le_max c n (hg'_bound (u ^ n * x)) (hg_bound (u ^ n * x))
  have hnorm_zero : ‖g' x - g x‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hH_lim x) ε hε
    refine (hdiff_n N).trans ?_
    have hcn_pos : 0 < ‖c‖ ^ N := pow_pos (norm_pos_iff.mpr hc) N
    rw [← le_div_iff₀' hcn_pos]
    refine ciSup_le fun k ↦ ?_
    rw [le_div_iff₀' hcn_pos, hH_scale N k x]
    have hk := hN (N + k) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hH_nonneg (N + k) x)] at hk
    exact hk.le
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-- Diagonal evaluation `Λ_f(x, x) = f(3x) - 3^(-2) * f(x)` for `l = 2` and `root = id`,
requiring no nonvanishing assumption on `f x`. -/
theorem diffOpNonarch_two_self {A B : Type*} [Field A] [Field B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0) (f : Aˣ → B) (x : Aˣ) :
    diffOpNonarch 2 id f x x =
      f (Units.mk0 (3 : A) h3A * x) - (1 / (3 : B) ^ 2) * f x := by
  have hp := two_mul_self_add_ne_zero h3A x
  have hm := two_mul_self_sub_ne_zero x
  have hnzp : Units.mk0 (2 * (x : A) + (x : A)) hp = Units.mk0 (3 : A) h3A * x := by
    ext; simp; ring
  have hnzm : Units.mk0 (2 * (x : A) - (x : A)) hm = x := by ext; simp; ring
  rw [diffOpNonarch_eq_of_ne 2 id f hp hm, hnzp, hnzm]
  have heven : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [heven, Finset.sum_pair (by decide), show 2 - 0 = 2 from rfl, Nat.sub_self]
  simp only [nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 0),
    nonarchRatPow_of_dvd id _ (by decide : 2 ∣ 2), Nat.zero_div,
    Nat.div_self (by norm_num : 0 < 2), pow_zero, pow_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  by_cases hfx : f x = 0
  · rw [hfx]; simp
  · have h4 : (4 * f x - f x) ^ 2 = (3 : B) ^ 2 * (f x) ^ 2 := by ring
    rw [h4]; field_simp; ring

/-- Scaling covariance of `diffOpNonarch`: for any `w : Aˣ` and `d : B` compatible with
`nonarchRatPow root`, scaling `f` by `d ^ l` and shifting the argument by `w` scales
`Λ_f(w * x, w * y)` by `d ^ l`. -/
private theorem diffOpNonarch_scale {A B : Type*} [Field A] [Field B]
    {l : ℕ} (hl : 0 < l) (root : B → B) (w : Aˣ) (d : B) (f : Aˣ → B)
    (hpow : ∀ (z : Aˣ) (p : ℕ), Even p ∨ Odd l →
      nonarchRatPow root (d ^ l * f z) p l = d ^ p * nonarchRatPow root (f z) p l)
    (x y : Aˣ) :
    diffOpNonarch l root (fun z ↦ d ^ l * f (w * z)) x y =
      d ^ l * diffOpNonarch l root f (w * x) (w * y) := by
  classical
  rw [diffOpNonarch_def, diffOpNonarch_def]
  have harg_eq : ∀ (σ : A),
      (if h : 2 * ((w * x : Aˣ) : A) + σ * ((w * y : Aˣ) : A) = 0 then (0 : B)
        else f (Units.mk0 (2 * ((w * x : Aˣ) : A) + σ * ((w * y : Aˣ) : A)) h)) =
      (if h : 2 * (x : A) + σ * (y : A) = 0 then 0
        else f (w * Units.mk0 (2 * (x : A) + σ * (y : A)) h)) := by
    intro σ
    have hiff : 2 * ((w * x : Aˣ) : A) + σ * ((w * y : Aˣ) : A) = 0 ↔
        2 * (x : A) + σ * (y : A) = 0 := by
      have heq : 2 * ((w * x : Aˣ) : A) + σ * ((w * y : Aˣ) : A) =
          (w : A) * (2 * (x : A) + σ * (y : A)) := by simp only [Units.val_mul]; ring
      rw [heq, mul_eq_zero, or_iff_right w.ne_zero]
    by_cases h2 : 2 * (x : A) + σ * (y : A) = 0
    · rw [dite_eq_left (hiff.mpr h2), dite_eq_left h2]
    · have h1 : 2 * ((w * x : Aˣ) : A) + σ * ((w * y : Aˣ) : A) ≠ 0 := fun h ↦ h2 (hiff.mp h)
      have hu : Units.mk0 (2 * ((w * x : Aˣ) : A) + σ * ((w * y : Aˣ) : A)) h1 =
          w * Units.mk0 (2 * (x : A) + σ * (y : A)) h2 := by
        ext; simp only [Units.val_mk0, Units.val_mul]; ring
      rw [dite_eq_right h1, dite_eq_right h2, hu]
  have hp_eq := harg_eq 1
  have hm_eq := harg_eq (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp_eq hm_eq
  rw [hp_eq, hm_eq]
  have hsum_scaled : (∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : B) ^ (l - k) * (Nat.choose l k : B) *
        nonarchRatPow root (d ^ l * f (w * x)) k l *
        nonarchRatPow root (d ^ l * f (w * y)) (l - k) l) =
      d ^ l * (∑ k ∈ (Finset.range (l + 1)).filter Even,
        (2 : B) ^ (l - k) * (Nat.choose l k : B) *
          nonarchRatPow root (f (w * x)) k l *
          nonarchRatPow root (f (w * y)) (l - k) l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hlk : Even (l - k) ∨ Odd l := by
      by_cases hl_even : Even l
      · exact Or.inl ((Nat.even_sub (Nat.lt_succ_iff.mp hk.1)).mpr (iff_of_true hl_even hk.2))
      · exact Or.inr (Nat.not_even_iff_odd.mp hl_even)
    rw [hpow (w * x) k (Or.inl hk.2), hpow (w * y) (l - k) hlk]
    have hkl : k + (l - k) = l := by omega
    calc
      (2 : B) ^ (l - k) * (Nat.choose l k : B) *
          (d ^ k * nonarchRatPow root (f (w * x)) k l) *
          (d ^ (l - k) * nonarchRatPow root (f (w * y)) (l - k) l)
          = (d ^ k * d ^ (l - k)) * ((2 : B) ^ (l - k) * (Nat.choose l k : B) *
              nonarchRatPow root (f (w * x)) k l *
              nonarchRatPow root (f (w * y)) (l - k) l) := by ring
      _ = d ^ l * ((2 : B) ^ (l - k) * (Nat.choose l k : B) *
            nonarchRatPow root (f (w * x)) k l *
            nonarchRatPow root (f (w * y)) (l - k) l) := by rw [← pow_add, hkl]
  have hden_scaled :
      (4 * nonarchRatPow root (d ^ l * f (w * y)) 2 l -
        nonarchRatPow root (d ^ l * f (w * x)) 2 l) ^ l =
        (d ^ l * d ^ l) *
          (4 * nonarchRatPow root (f (w * y)) 2 l -
            nonarchRatPow root (f (w * x)) 2 l) ^ l := by
    rw [hpow (w * y) 2 (Or.inl even_two), hpow (w * x) 2 (Or.inl even_two)]
    have hsub : 4 * (d ^ 2 * nonarchRatPow root (f (w * y)) 2 l) -
        d ^ 2 * nonarchRatPow root (f (w * x)) 2 l =
        d ^ 2 * (4 * nonarchRatPow root (f (w * y)) 2 l -
          nonarchRatPow root (f (w * x)) 2 l) := by ring
    rw [hsub, mul_pow, ← pow_mul, mul_comm 2 l, pow_mul, sq]
  rw [hsum_scaled, hden_scaled]
  have hmul_dite : ∀ (P : Prop) [Decidable P] (t : ¬ P → B),
      d ^ l * (if h : P then (0 : B) else t h) = if h : P then 0 else d ^ l * t h := by
    intro P _ t; split_ifs <;> ring
  rw [mul_sub, mul_add, hmul_dite, hmul_dite]
  congr 1
  by_cases hd : d = 0
  · subst hd; simp [zero_pow hl.ne']
  · have hdl : d ^ l ≠ 0 := pow_ne_zero l hd; field_simp

/-- Passage to the limit in `IsReciprocalEqNonarch`: if `s m z → g z` pointwise,
`nonarchRatPow root (s m z) p l → nonarchRatPow root (g z) p l`, and `Λ_{s_m}(x, y) → 0` on
well-defined pairs `(x, y)` for `g`, then `g` satisfies `IsReciprocalEqNonarch l root g`. -/
private theorem diffOpNonarch_tendsto {A B : Type*} [Field A] [NormedField B]
    (l : ℕ) (root : B → B) (s : ℕ → Aˣ → B) (g : Aˣ → B)
    (hs_lim : ∀ z : Aˣ, Filter.Tendsto (fun m : ℕ ↦ s m z) Filter.atTop (nhds (g z)))
    (hpow_lim : ∀ (z : Aˣ) (p : ℕ),
      Filter.Tendsto (fun m : ℕ ↦ nonarchRatPow root (s m z) p l)
        Filter.atTop (nhds (nonarchRatPow root (g z) p l)))
    (hdiff_lim : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (g y) 2 l - nonarchRatPow root (g x) 2 l ≠ 0 →
      Filter.Tendsto (fun m : ℕ ↦ diffOpNonarch l root (s m) x y) Filter.atTop (nhds 0)) :
    IsReciprocalEqNonarch l root g := by
  rw [isReciprocalEqNonarch_def]
  intro x y hplus hminus hden
  have hsum_lim : Filter.Tendsto (fun m : ℕ ↦ ∑ k ∈ (Finset.range (l + 1)).filter Even,
      (2 : B) ^ (l - k) * (Nat.choose l k : B) *
        nonarchRatPow root (s m x) k l * nonarchRatPow root (s m y) (l - k) l) Filter.atTop
      (nhds (∑ k ∈ (Finset.range (l + 1)).filter Even, (2 : B) ^ (l - k) * (Nat.choose l k : B) *
        nonarchRatPow root (g x) k l * nonarchRatPow root (g y) (l - k) l)) := by
    classical
    induction ((Finset.range (l + 1)).filter Even) using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      exact ((tendsto_const_nhds.mul (hpow_lim x k)).mul (hpow_lim y (l - k))).add ih
  have hnum_lim := (((tendsto_const_nhds (x := (2 : B))).mul (hs_lim x)).mul (hs_lim y)).mul
    hsum_lim
  have hden_lim := (((tendsto_const_nhds (x := (4 : B))).mul (hpow_lim y 2)).sub
    (hpow_lim x 2)).pow l
  have hlim : Filter.Tendsto (fun m : ℕ ↦ diffOpNonarch l root (s m) x y) Filter.atTop
      (nhds (diffOpNonarch l root g x y)) := by
    simp only [diffOpNonarch_eq_of_ne l root _ hplus hminus]
    exact ((hs_lim _).add (hs_lim _)).sub (hnum_lim.div hden_lim (pow_ne_zero l hden))
  exact tendsto_nhds_unique hlim (hdiff_lim x y hplus hminus hden)

/-- Iterated scaling of `root` by `d ^ l` from a single-step scaling identity. -/
private theorem root_mul_pow_l {B : Type*} [Field B] {l : ℕ} (root : B → B) {d : B}
    (hstep : ∀ u : B, root (d ^ l * u) = d * root u) (m : ℕ) (u : B) :
    root ((d ^ m) ^ l * u) = d ^ m * root u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (d ^ (m + 1)) ^ l * u = d ^ l * ((d ^ m) ^ l * u) := by
      rw [pow_succ', mul_pow, mul_assoc]
    rw [hsplit, hstep, ih, pow_succ', mul_assoc]

/-- Inverse-step scaling `root ((1 / 3) ^ l * u) = (1 / 3) * root u` derived from forward
scaling by `3 ^ l`. -/
private theorem root_mul_inv_three_l {B : Type*} [Field B] (h3B : (3 : B) ≠ 0) {l : ℕ}
    (root : B → B) (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (u : B) :
    root ((1 / (3 : B)) ^ l * u) = (1 / (3 : B)) * root u := by
  have h := hroot_scale ((1 / (3 : B)) ^ l * u)
  have hcancel : (3 : B) ^ l * ((1 / (3 : B)) ^ l * u) = u := by
    rw [← mul_assoc, ← mul_pow, mul_one_div_cancel h3B, one_pow, one_mul]
  rw [hcancel] at h
  calc
    root ((1 / (3 : B)) ^ l * u)
        = (1 / (3 : B)) * ((3 : B) * root ((1 / (3 : B)) ^ l * u)) := by
          rw [← mul_assoc, one_div_mul_cancel h3B, one_mul]
    _ = (1 / (3 : B)) * root u := by rw [← h]

/-! ### Reusable Ultrametric Supremum, Scaling, and Uniqueness Helpers -/

/-- Lifts the sharp exponent-`k` supremum bound to the shifted exponent-`(k + 1)` supremum bound
using `‖(1 : B) / (3 : B) ^ l‖ ≥ 1` in any ultrametric normed field `B`. -/
theorem iSup_le_shift_one {B : Type*} [NormedField B] [IsUltrametricDist B]
    (h3B : (3 : B) ≠ 0) (l : ℕ) (φ : ℕ → ℝ) (hφ_nonneg : ∀ k : ℕ, 0 ≤ φ k)
    (hφ_lim : Filter.Tendsto (fun k : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ k * φ k)
      Filter.atTop (nhds 0)) :
    (⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k * φ k) ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) * φ k := by
  set r : ℝ := ‖(1 : B) / (3 : B) ^ l‖
  have h3_le : ‖(3 : B)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one B 3
  have h3_pos : 0 < ‖(3 : B)‖ := norm_pos_iff.mpr h3B
  have hr_ge : 1 ≤ r := by
    have hinv : 1 ≤ ‖(3 : B)‖⁻¹ := (one_le_inv₀ h3_pos).mpr h3_le
    simpa only [r, one_div, norm_inv, norm_pow, inv_pow] using one_le_pow₀ hinv
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ r ^ (k + 1) * φ k) := by
    have hmul : Filter.Tendsto (fun k : ℕ ↦ r * (r ^ k * φ k)) Filter.atTop (nhds (r * 0)) :=
      tendsto_const_nhds.mul hφ_lim
    rw [mul_zero] at hmul
    have heq : (fun k : ℕ ↦ r * (r ^ k * φ k)) = fun k : ℕ ↦ r ^ (k + 1) * φ k := by
      ext k
      rw [pow_succ']
      ring
    rw [heq] at hmul
    exact hmul.bddAbove_range
  refine ciSup_mono hbdd fun k ↦ ?_
  have hnonneg : 0 ≤ r ^ k * φ k :=
    mul_nonneg (pow_nonneg (norm_nonneg _) k) (hφ_nonneg k)
  calc
    r ^ k * φ k = 1 * (r ^ k * φ k) := (one_mul _).symm
    _ ≤ r * (r ^ k * φ k) := mul_le_mul_of_nonneg_right hr_ge hnonneg
    _ = r ^ (k + 1) * φ k := by rw [pow_succ']; ring

/-- Uniqueness helper bounding `‖g' x - g x‖` by a decaying geometric sequence
`Bnd x * q ^ n → 0` under scaling compatibility in an ultrametric normed field. -/
theorem eq_of_iter_geom_bound {A B : Type*} [Field A] [NormedField B]
    [IsUltrametricDist B] (u : Aˣ) {c : B} (hc : c ≠ 0) (f g g' : Aˣ → B)
    (hg_scale : ∀ x : Aˣ, g (u * x) = c⁻¹ * g x)
    (hg'_scale : ∀ x : Aˣ, g' (u * x) = c⁻¹ * g' x)
    (Bnd : Aˣ → ℝ)
    (hg_bound : ∀ x : Aˣ, ‖f x - g x‖ ≤ Bnd x)
    (hg'_bound : ∀ x : Aˣ, ‖f x - g' x‖ ≤ Bnd x)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hBnd_scale : ∀ (n : ℕ) (x : Aˣ), ‖c‖ ^ n * Bnd (u ^ n * x) = Bnd x * q ^ n) :
    g' = g := by
  ext x
  have hdiff_n : ∀ n : ℕ, ‖g' x - g x‖ ≤ Bnd x * q ^ n := by
    intro n
    rw [eq_pow_mul_iter u hc g' hg'_scale n x, eq_pow_mul_iter u hc g hg_scale n x,
      ← mul_sub, norm_mul, norm_pow, ← hBnd_scale n x]
    exact norm_pow_mul_sub_le_max c n (hg'_bound (u ^ n * x)) (hg_bound (u ^ n * x))
  have htend : Filter.Tendsto (fun n : ℕ ↦ Bnd x * q ^ n) Filter.atTop (nhds (Bnd x * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  rw [mul_zero] at htend
  have hle0 : ‖g' x - g x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hdiff_n)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

/-- Factors `‖(3 : B) ^ (l * (m + 1))‖` as `‖(3 : B) ^ l‖ * ‖(3 : B) ^ l‖ ^ m`. -/
theorem norm_three_pow_step (B : Type*) [NormedField B] (l m : ℕ) :
    ‖(3 : B) ^ (l * (m + 1))‖ = ‖(3 : B) ^ l‖ * ‖(3 : B) ^ l‖ ^ m := by
  rw [norm_pow, pow_mul, ← norm_pow, pow_succ']

/-- Scaling identity for real powers of norms under multiplication by `(3⁻¹) ^ m`. -/
theorem norm_inv_three_mul_rpow {A : Type*} [NormedField A] (h3A : (3 : A) ≠ 0)
    (m : ℕ) (a : ℝ) (x : Aˣ) :
    ‖(((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x : Aˣ) : A)‖ ^ a =
      (‖(3 : A)‖ ^ a)⁻¹ ^ m * ‖(x : A)‖ ^ a := by
  have hu : 0 < ‖(3 : A)‖ := norm_pos_iff.mpr h3A
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    norm_mul, norm_pow, norm_inv]
  rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hu.le) m) (norm_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul (inv_nonneg.mpr hu.le), mul_comm (m : ℝ) a,
    Real.rpow_mul (inv_nonneg.mpr hu.le), Real.rpow_natCast, Real.inv_rpow hu.le]

/-- Scaling identity for real powers of norms under multiplication by `3 ^ m`. -/
theorem norm_three_mul_rpow {A : Type*} [NormedField A] (h3A : (3 : A) ≠ 0)
    (m : ℕ) (a : ℝ) (x : Aˣ) :
    ‖((Units.mk0 (3 : A) h3A ^ m * x : Aˣ) : A)‖ ^ a =
      (‖(3 : A)‖ ^ a) ^ m * ‖(x : A)‖ ^ a := by
  have hu : 0 < ‖(3 : A)‖ := norm_pos_iff.mpr h3A
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, norm_mul, norm_pow]
  rw [Real.mul_rpow (pow_nonneg hu.le m) (norm_nonneg _), ← Real.rpow_natCast,
    ← Real.rpow_mul hu.le, mul_comm (m : ℝ) a, Real.rpow_mul hu.le, Real.rpow_natCast]

/-- Helper for uniqueness when `g'` satisfies the weaker shifted exponent-`(k + 1)` bound. -/
private theorem unique_of_shift_one {A B : Type*} [Field A] [NormedField B]
    [IsUltrametricDist B] (u : Aˣ) (h3B : (3 : B) ≠ 0) (l : ℕ) (f g g' : Aˣ → B)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m * G (u ^ (m + 1) * x) (u ^ (m + 1) * y))
      Filter.atTop (nhds 0))
    (hg_scale : ∀ x : Aˣ, g (u⁻¹ * x) = (1 / (3 : B) ^ l) * g x)
    (hg'_scale : ∀ x : Aˣ, g' (u⁻¹ * x) = (1 / (3 : B) ^ l) * g' x)
    (hg_bound : ∀ x : Aˣ, ‖f x - g x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) * G (u ^ (k + 1) * x) (u ^ (k + 1) * x))
    (hg'_bound : ∀ x : Aˣ, ‖f x - g' x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) * G (u ^ (k + 1) * x) (u ^ (k + 1) * x)) :
    g' = g := by
  set c : B := 1 / (3 : B) ^ l
  have hc : c ≠ 0 := one_div_ne_zero (pow_ne_zero l h3B)
  have hscale_u : ∀ (h : Aˣ → B),
      (∀ x : Aˣ, h (u⁻¹ * x) = c * h x) → ∀ x : Aˣ, h (u * x) = c⁻¹ * h x := by
    intro h hh x
    have h1 := hh (u * x)
    rw [← mul_assoc, inv_mul_cancel, one_mul] at h1
    rw [h1, inv_mul_cancel_left₀ hc]
  ext x
  have hdiff_n : ∀ n : ℕ, ‖g' x - g x‖ ≤ ‖c‖ ^ n *
      ⨆ k : ℕ, ‖c‖ ^ (k + 1) * G (u ^ (k + 1) * (u ^ n * x)) (u ^ (k + 1) * (u ^ n * x)) := by
    intro n
    rw [eq_pow_mul_iter u hc g' (hscale_u g' hg'_scale) n x,
      eq_pow_mul_iter u hc g (hscale_u g hg_scale) n x, ← mul_sub, norm_mul, norm_pow]
    exact norm_pow_mul_sub_le_max c n (hg'_bound (u ^ n * x)) (hg_bound (u ^ n * x))
  have hnorm_zero : ‖g' x - g x‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hG_lim x x) (ε / ‖c‖) (div_pos hε hc_pos)
    refine (hdiff_n N).trans ?_
    have hcn_pos : 0 < ‖c‖ ^ N := pow_pos hc_pos N
    rw [← le_div_iff₀' hcn_pos]
    refine ciSup_le fun k ↦ ?_
    rw [le_div_iff₀' hcn_pos]
    have hexp : ‖c‖ ^ N * (‖c‖ ^ (k + 1) *
        G (u ^ (k + 1) * (u ^ N * x)) (u ^ (k + 1) * (u ^ N * x))) =
        ‖c‖ * (‖c‖ ^ (N + k) * G (u ^ (N + k + 1) * x) (u ^ (N + k + 1) * x)) := by
      have hu : u ^ (k + 1) * (u ^ N * x) = u ^ (N + k + 1) * x := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      rw [hu]
      have hp : ‖c‖ ^ N * ‖c‖ ^ (k + 1) = ‖c‖ * ‖c‖ ^ (N + k) := by
        rw [← pow_add, ← pow_succ', add_assoc]
      rw [← mul_assoc, hp, mul_assoc]
    rw [hexp]
    have hk := hN (N + k) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg c) (N + k))
      (hG_nonneg _ _))] at hk
    exact (mul_le_mul_of_nonneg_left hk.le hc_pos.le).trans (by rw [mul_div_cancel₀ _ hc_pos.ne'])
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

/-! ### Backward and Forward Non-Archimedean Stability Theorems -/

/-- Unified ultrametric iteration core for both backward (`d = 1 / 3, u = 3⁻¹`) and forward
(`d = 3, u = 3`) stability theorems on the well-defined domain of `diffOpNonarch`. -/
private theorem nonarch_stability_iter_core {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (u : Aˣ) (d : B) (hd : d ≠ 0) {l : ℕ} (hl : 0 < l) (root : B → B)
    (f : Aˣ → B) (G : Aˣ → Aˣ → ℝ)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖d ^ l‖ ^ m * G (u ^ m * x) (u ^ m * y)) Filter.atTop (nhds 0))
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ G x y)
    (H : ℕ → Aˣ → ℝ)
    (hH_nonneg : ∀ (k : ℕ) (x : Aˣ), 0 ≤ H k x)
    (hH_lim : ∀ x : Aˣ, Filter.Tendsto (fun k : ℕ ↦ H k x) Filter.atTop (nhds 0))
    (hH_scale : ∀ (n k : ℕ) (x : Aˣ), ‖d ^ l‖ ^ n * H k (u ^ n * x) = H (n + k) x)
    (hstep : ∀ (m : ℕ) (x : Aˣ),
      ‖(d ^ l) ^ m * f (u ^ m * x) - (d ^ l) ^ (m + 1) * f (u ^ (m + 1) * x)‖ ≤ H m x)
    (hpow_sc : ∀ (m : ℕ) (z : Aˣ) (p : ℕ), Even p ∨ Odd l →
      nonarchRatPow root ((d ^ m) ^ l * f z) p l = (d ^ m) ^ p * nonarchRatPow root (f z) p l)
    (hpow_cont : ∀ (g : Aˣ → B),
      (∀ z : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ (d ^ l) ^ m * f (u ^ m * z)) Filter.atTop (nhds (g z))) →
      ∀ (z : Aˣ) (p : ℕ),
        Filter.Tendsto
          (fun m : ℕ ↦ nonarchRatPow root ((d ^ l) ^ m * f (u ^ m * z)) p l)
          Filter.atTop (nhds (nonarchRatPow root (g z) p l))) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto (fun m : ℕ ↦ (d ^ l) ^ m * f (u ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch l root g ∧
      (∀ x : Aˣ, g (u * x) = (d ^ l)⁻¹ * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤ ⨆ k : ℕ, H k x) ∧
      (∀ g' : Aˣ → B,
        (∀ x : Aˣ, g' (u * x) = (d ^ l)⁻¹ * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤ ⨆ k : ℕ, H k x) →
        g' = g) := by
  set c : B := d ^ l
  have hc : c ≠ 0 := pow_ne_zero l hd
  obtain ⟨g, hg_lim, hg_scale, hg_bound, hg_unique⟩ :=
    ultrametric_iter_limit u hc f H hH_nonneg hH_lim hH_scale hstep
  have hg_recip : IsReciprocalEqNonarch l root g := by
    let s : ℕ → Aˣ → B := fun m x ↦ c ^ m * f (u ^ m * x)
    have hdiff0 : ∀ x y : Aˣ,
        2 * (x : A) + (y : A) ≠ 0 →
        2 * (x : A) - (y : A) ≠ 0 →
        4 * nonarchRatPow root (g y) 2 l - nonarchRatPow root (g x) 2 l ≠ 0 →
        Filter.Tendsto (fun m : ℕ ↦ diffOpNonarch l root (s m) x y) Filter.atTop (nhds 0) := by
      intro x y hplus hminus hden_g
      have hden_tend : Filter.Tendsto
          (fun m : ℕ ↦ 4 * nonarchRatPow root (s m y) 2 l - nonarchRatPow root (s m x) 2 l)
          Filter.atTop
          (nhds (4 * nonarchRatPow root (g y) 2 l - nonarchRatPow root (g x) 2 l)) :=
        (tendsto_const_nhds.mul (hpow_cont g hg_lim y 2)).sub (hpow_cont g hg_lim x 2)
      have hden_s_ev : ∀ᶠ m in Filter.atTop,
          4 * nonarchRatPow root (s m y) 2 l - nonarchRatPow root (s m x) 2 l ≠ 0 :=
        hden_tend.eventually (isOpen_ne.mem_nhds hden_g)
      have hle_ev : ∀ᶠ m in Filter.atTop,
          ‖diffOpNonarch l root (s m) x y‖ ≤ ‖c‖ ^ m * G (u ^ m * x) (u ^ m * y) := by
        filter_upwards [hden_s_ev] with m hden_sm
        have hcm : c ^ m = (d ^ m) ^ l := by
          simp only [c, ← pow_mul, mul_comm l m]
        have hs_eq : s m = fun z ↦ (d ^ m) ^ l * f (u ^ m * z) := by
          ext z
          simp only [s, hcm]
        have hden_fac :
            4 * nonarchRatPow root (s m y) 2 l - nonarchRatPow root (s m x) 2 l =
              (d ^ m) ^ 2 *
                (4 * nonarchRatPow root (f (u ^ m * y)) 2 l -
                  nonarchRatPow root (f (u ^ m * x)) 2 l) := by
          simp only [s, hcm, hpow_sc m (u ^ m * y) 2 (Or.inl even_two),
            hpow_sc m (u ^ m * x) 2 (Or.inl even_two)]
          ring
        rw [hden_fac] at hden_sm
        have hden_fm :
            4 * nonarchRatPow root (f (u ^ m * y)) 2 l -
              nonarchRatPow root (f (u ^ m * x)) 2 l ≠ 0 :=
          right_ne_zero_of_mul hden_sm
        have hp_m : 2 * ((u ^ m * x : Aˣ) : A) + ((u ^ m * y : Aˣ) : A) ≠ 0 := by
          have heq : 2 * ((u ^ m * x : Aˣ) : A) + ((u ^ m * y : Aˣ) : A) =
              ((u ^ m : Aˣ) : A) * (2 * (x : A) + (y : A)) := by
            simp only [Units.val_mul]
            ring
          rw [heq]
          exact mul_ne_zero (u ^ m).ne_zero hplus
        have hm_m : 2 * ((u ^ m * x : Aˣ) : A) - ((u ^ m * y : Aˣ) : A) ≠ 0 := by
          have heq : 2 * ((u ^ m * x : Aˣ) : A) - ((u ^ m * y : Aˣ) : A) =
              ((u ^ m : Aˣ) : A) * (2 * (x : A) - (y : A)) := by
            simp only [Units.val_mul]
            ring
          rw [heq]
          exact mul_ne_zero (u ^ m).ne_zero hminus
        have heq_m : diffOpNonarch l root (s m) x y =
            c ^ m * diffOpNonarch l root f (u ^ m * x) (u ^ m * y) := by
          rw [hs_eq, diffOpNonarch_scale hl root (u ^ m) (d ^ m) f (hpow_sc m), ← hcm]
        rw [heq_m, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (hf (u ^ m * x) (u ^ m * y) hp_m hm_m hden_fm)
          (pow_nonneg (norm_nonneg c) m)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hle_ev (hG_lim x y)
    exact diffOpNonarch_tendsto l root s g hg_lim (hpow_cont g hg_lim) hdiff0
  exact ⟨g, hg_lim, hg_recip, hg_scale, hg_bound, hg_unique⟩

private lemma diag_den_ne_zero_two {A B : Type*} [Field A] [Field B] (h3B : (3 : B) ≠ 0)
    {f : Aˣ → B} (hf_ne : ∀ z : Aˣ, f z ≠ 0) (z : Aˣ) :
    4 * nonarchRatPow id (f z) 2 2 - nonarchRatPow id (f z) 2 2 ≠ 0 := by
  rw [nonarchRatPow_two_two]
  have h3 : 4 * f z - f z = 3 * f z := by ring
  rw [h3]
  exact mul_ne_zero h3B (hf_ne z)

private lemma diag_den_ne_zero_of_root {A B : Type*} [Field A] [Field B] (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B) {f : Aˣ → B} (hf_ne : ∀ z : Aˣ, f z ≠ 0)
    (hroot_f : ∀ z : Aˣ, (root (f z)) ^ l = f z) (z : Aˣ) :
    4 * nonarchRatPow root (f z) 2 l - nonarchRatPow root (f z) 2 l ≠ 0 := by
  rw [nonarchRatPow_eq_root_pow root (hroot_f z) 2]
  have h3 : 4 * (root (f z)) ^ 2 - (root (f z)) ^ 2 = 3 * (root (f z)) ^ 2 := by ring
  rw [h3]
  have hr : root (f z) ≠ 0 := fun h0 ↦ hf_ne z (by rw [← hroot_f z, h0, zero_pow hl.ne'])
  exact mul_ne_zero h3B (pow_ne_zero 2 hr)

private lemma nonarchRatPow_two_scale {B : Type*} [Field B] (d b : B) (p : ℕ)
    (hpl : Even p ∨ Odd 2) :
    nonarchRatPow id (d ^ 2 * b) p 2 = d ^ p * nonarchRatPow id b p 2 := by
  rcases hpl with ⟨q, rfl⟩ | hodd
  · simp only [nonarchRatPow_of_dvd id _ (by exact ⟨q, by omega⟩ : 2 ∣ q + q)]
    have hdiv : (q + q) / 2 = q := by omega
    rw [hdiv, mul_pow, ← pow_mul, two_mul]
  · exact False.elim ((Nat.not_even_iff_odd.mpr hodd) even_two)

private lemma nonarchRatPow_root_scale {B : Type*} [Field B] {l : ℕ} (hl : 0 < l)
    (root : B → B) {d : B} (hstep : ∀ u : B, root (d ^ l * u) = d * root u)
    (m : ℕ) (b : B) (p : ℕ) :
    nonarchRatPow root ((d ^ m) ^ l * b) p l = (d ^ m) ^ p * nonarchRatPow root b p l := by
  simp only [nonarchRatPow_def]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left q hl, mul_pow, ← pow_mul, ← pow_mul, mul_comm l q]
  · rw [root_mul_pow_l root hstep m b, mul_pow]

private lemma nonarchRatPow_id_tendsto {B : Type*} [NormedField B] {s : ℕ → B} {v : B}
    (hs : Filter.Tendsto s Filter.atTop (nhds v)) (p l : ℕ) :
    Filter.Tendsto (fun m ↦ nonarchRatPow id (s m) p l)
      Filter.atTop (nhds (nonarchRatPow id v p l)) := by
  simp only [nonarchRatPow_def]
  split_ifs
  · exact hs.pow _
  · exact hs.pow p

private lemma nonarchRatPow_root_tendsto {B : Type*} [NormedField B] (root : B → B) {s : ℕ → B}
    {v : B} (hs : Filter.Tendsto s Filter.atTop (nhds v)) (hcont : ContinuousAt root v)
    (p l : ℕ) :
    Filter.Tendsto (fun m ↦ nonarchRatPow root (s m) p l)
      Filter.atTop (nhds (nonarchRatPow root v p l)) := by
  simp only [nonarchRatPow_def]
  split_ifs
  · exact hs.pow _
  · exact (hcont.tendsto.comp hs).pow p

/-- Shared backward-iteration stability core. -/
private theorem nonarch_stability_backward_core {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0))
    (f : Aˣ → B)
    (hden_diag : ∀ z : Aˣ,
      4 * nonarchRatPow root (f z) 2 l - nonarchRatPow root (f z) 2 l ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ G x y)
    (hdiag_f : ∀ z : Aˣ,
      diffOpNonarch l root f z z = f (Units.mk0 (3 : A) h3A * z) - (1 / (3 : B) ^ l) * f z)
    (hpow_sc : ∀ (m : ℕ) (z : Aˣ) (p : ℕ), Even p ∨ Odd l →
      nonarchRatPow root (((1 / (3 : B)) ^ m) ^ l * f z) p l =
        ((1 / (3 : B)) ^ m) ^ p * nonarchRatPow root (f z) p l)
    (hpow_cont : ∀ (g : Aˣ → B),
      (∀ z : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ (1 / (3 : B) ^ l) ^ m * f ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * z))
        Filter.atTop (nhds (g z))) →
      ∀ (z : Aˣ) (p : ℕ),
        Filter.Tendsto
          (fun m : ℕ ↦ nonarchRatPow root
            ((1 / (3 : B) ^ l) ^ m * f ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * z)) p l)
          Filter.atTop (nhds (nonarchRatPow root (g z) p l))) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ (1 / (3 : B) ^ l) ^ m * f ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch l root g ∧
      (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
      (∀ g' : Aˣ → B,
        IsReciprocalEqNonarch l root g' →
        (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤
          ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
            G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
              ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) →
        g' = g) := by
  set u3 : Aˣ := Units.mk0 (3 : A) h3A
  set u : Aˣ := u3⁻¹
  set d : B := 1 / (3 : B)
  have hd : d ≠ 0 := one_div_ne_zero h3B
  have hdl : d ^ l = 1 / (3 : B) ^ l := by simp only [d, one_div, inv_pow]
  let H : ℕ → Aˣ → ℝ := fun k x ↦ ‖d ^ l‖ ^ k * G (u ^ (k + 1) * x) (u ^ (k + 1) * x)
  have hH_nonneg : ∀ (k : ℕ) (x : Aˣ), 0 ≤ H k x := fun k x ↦
    mul_nonneg (pow_nonneg (norm_nonneg _) k) (hG_nonneg _ _)
  have hH_scale : ∀ (n k : ℕ) (x : Aˣ), ‖d ^ l‖ ^ n * H k (u ^ n * x) = H (n + k) x := by
    intro n k x
    simp only [H]
    have hu : u ^ (k + 1) * (u ^ n * x) = u ^ (n + k + 1) * x := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [hu, ← mul_assoc, ← pow_add]
  have hstep : ∀ (m : ℕ) (x : Aˣ),
      ‖(d ^ l) ^ m * f (u ^ m * x) - (d ^ l) ^ (m + 1) * f (u ^ (m + 1) * x)‖ ≤ H m x := by
    intro m x
    set z : Aˣ := u ^ (m + 1) * x
    have hdiag := hdiag_f z
    have huz : u3 * z = u ^ m * x := by
      simp only [z, u, pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
    rw [huz] at hdiag
    have hmul : (d ^ l) ^ m * f (u ^ m * x) - (d ^ l) ^ (m + 1) * f (u ^ (m + 1) * x) =
        (d ^ l) ^ m * diffOpNonarch l root f z z := by
      rw [hdiag, hdl, pow_succ, mul_assoc, mul_sub]
    rw [hmul, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (hf z z (two_mul_self_add_ne_zero h3A z) (two_mul_self_sub_ne_zero z) (hden_diag z))
      (pow_nonneg (norm_nonneg _) m)
  have hG_lim' : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖d ^ l‖ ^ m * G (u ^ m * x) (u ^ m * y)) Filter.atTop (nhds 0) := by
    intro x y
    have h1 := (tendsto_const_nhds (x := ‖d ^ l‖)).mul (by simpa only [← hdl] using hG_lim x y)
    rw [mul_zero] at h1
    have heq1 : (fun m : ℕ ↦ ‖d ^ l‖ * (‖d ^ l‖ ^ m * G (u ^ (m + 1) * x) (u ^ (m + 1) * y))) =
        fun m : ℕ ↦ ‖d ^ l‖ ^ (m + 1) * G (u ^ (m + 1) * x) (u ^ (m + 1) * y) := by
      ext m; rw [← mul_assoc, ← pow_succ']
    rw [heq1] at h1
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp h1
  obtain ⟨g, hg_lim, hg_recip, hg_scale_u, hg_bound, _⟩ :=
    nonarch_stability_iter_core u d hd hl root f G hG_lim' hf H hH_nonneg
      (fun x ↦ by simpa only [H, hdl] using hG_lim x x) hH_scale hstep hpow_sc
      (fun g' hg' ↦ by
        simpa only [hdl] using hpow_cont g' (fun z ↦ by simpa only [← hdl] using hg' z))
  have hc : (1 / (3 : B) ^ l) ≠ 0 := one_div_ne_zero (pow_ne_zero l h3B)
  have hg_scale : ∀ x : Aˣ, g (u3 * x) = (1 / (3 : B) ^ l) * g x := by
    intro x
    have h1 := hg_scale_u (u3 * x)
    rw [← mul_assoc, show u * u3 = 1 from inv_mul_cancel u3, one_mul, hdl] at h1
    rw [h1, mul_inv_cancel_left₀ hc]
  have hg_lim' : ∀ x : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ (1 / (3 : B) ^ l) ^ m * f (u ^ m * x)) Filter.atTop (nhds (g x)) := by
    simpa only [hdl] using hg_lim
  have hg_bound' : ∀ x : Aˣ, ‖f x - g x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k * G (u ^ (k + 1) * x) (u ^ (k + 1) * x) := by
    simpa only [H, hdl] using hg_bound
  have hg_bound_shift : ∀ x : Aˣ, ‖f x - g x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
        G (u ^ (k + 1) * x) (u ^ (k + 1) * x) :=
    fun x ↦ (hg_bound' x).trans (iSup_le_shift_one h3B l (fun k ↦ G (u ^ (k + 1) * x) _)
      (fun k ↦ hG_nonneg _ _) (hG_lim x x))
  refine ⟨g, hg_lim', hg_recip, hg_scale, hg_bound', hg_bound_shift, ?_⟩
  intro g' _ hg'_scale hg'_bound_shift
  exact unique_of_shift_one u h3B l f g g' G hG_nonneg hG_lim hg_scale hg'_scale
    hg_bound_shift hg'_bound_shift

/-- Non-Archimedean generalized Hyers–Ulam stability for `l = 2` (`root = id`), requiring no
root-extraction hypotheses. Proves the explicit backward limit formula, `IsReciprocalEqNonarch`,
scaling compatibility, both the sharp exponent-`k` bound and the shifted exponent-`(k + 1)`
bound, and uniqueness among scaling-compatible reciprocal solutions. -/
theorem nonarch_stability_general_two {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (G : Aˣ → Aˣ → ℝ)
    (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ 2‖ ^ m *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0))
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ (1 / (3 : B) ^ 2) ^ m * f ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch 2 id g ∧
      (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ 2‖ ^ k *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ 2‖ ^ (k + 1) *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
      (∀ g' : Aˣ → B,
        IsReciprocalEqNonarch 2 id g' →
        (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤
          ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ 2‖ ^ (k + 1) *
            G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
              ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) →
        g' = g) :=
  nonarch_stability_backward_core h3A h3B (by norm_num) id G hG_nonneg hG_lim f
    (diag_den_ne_zero_two h3B hf_ne) hf (diffOpNonarch_two_self h3A h3B f)
    (fun m z p hpl ↦ nonarchRatPow_two_scale ((1 / (3 : B)) ^ m) (f z) p hpl)
    (fun _ hg_lim z p ↦ nonarchRatPow_id_tendsto (hg_lim z) p 2)

/-- General `l ≥ 1` non-Archimedean generalized Hyers–Ulam stability via backward iteration.
Proves the explicit limit formula, `IsReciprocalEqNonarch`, scaling compatibility, both the sharp
exponent-`k` bound and the shifted exponent-`(k + 1)` bound, and uniqueness among
scaling-compatible reciprocal solutions. -/
theorem nonarch_stability_general {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (G : Aˣ → Aˣ → ℝ)
    (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0))
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : ∀ u : B,
      (∃ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ (1 / (3 : B) ^ l) ^ m * f ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x))
        Filter.atTop (nhds u)) →
      ContinuousAt root u)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ G x y) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ (1 / (3 : B) ^ l) ^ m * f ((Units.mk0 (3 : A) h3A)⁻¹ ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch l root g ∧
      (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ k *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
          G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
            ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) ∧
      (∀ g' : Aˣ → B,
        IsReciprocalEqNonarch l root g' →
        (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤
          ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
            G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
              ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) →
        g' = g) :=
  nonarch_stability_backward_core h3A h3B hl root G hG_nonneg hG_lim f
    (diag_den_ne_zero_of_root h3B hl root hf_ne hroot_f) hf
    (fun z ↦ diffOpNonarch_self h3A h3B hl root f (hf_ne z) (hroot_f z))
    (fun m z p _ ↦ nonarchRatPow_root_scale hl root
      (root_mul_inv_three_l h3B root hroot_scale) m (f z) p)
    (fun g hg_lim z p ↦
      nonarchRatPow_root_tendsto root (hg_lim z) (hroot_cont (g z) ⟨z, hg_lim z⟩) p l)

/-- Uniqueness for general `l ≥ 1` among everywhere-nonzero solutions of
`IsReciprocalEqNonarch l root` compatible with `root`: any two nowhere-vanishing solutions
within the shifted backward supremum bound automatically satisfy
`g (3 * x) = (1 / 3 ^ l) * g x` and therefore coincide. -/
theorem nonarch_stability_unique_of_ne_zero {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ l‖ ^ m *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0))
    (f g₁ g₂ : Aˣ → B)
    (hg₁ : IsReciprocalEqNonarch l root g₁) (hg₁_ne : ∀ x : Aˣ, g₁ x ≠ 0)
    (hg₁_root : ∀ x : Aˣ, (root (g₁ x)) ^ l = g₁ x)
    (hg₁_bound : ∀ x : Aˣ, ‖f x - g₁ x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x))
    (hg₂ : IsReciprocalEqNonarch l root g₂) (hg₂_ne : ∀ x : Aˣ, g₂ x ≠ 0)
    (hg₂_root : ∀ x : Aˣ, (root (g₂ x)) ^ l = g₂ x)
    (hg₂_bound : ∀ x : Aˣ, ‖f x - g₂ x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ l‖ ^ (k + 1) *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) :
    g₁ = g₂ := by
  have hscale : ∀ (h : Aˣ → B), IsReciprocalEqNonarch l root h → (∀ x : Aˣ, h x ≠ 0) →
      (∀ x : Aˣ, (root (h x)) ^ l = h x) →
      ∀ x : Aˣ, h (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * h x := by
    intro h hh hh_ne hh_root x
    have hzero := hh x x (two_mul_self_add_ne_zero h3A x) (two_mul_self_sub_ne_zero x)
      (diag_den_ne_zero_of_root h3B hl root hh_ne hh_root x)
    rw [diffOpNonarch_self h3A h3B hl root h (hh_ne x) (hh_root x), sub_eq_zero] at hzero
    exact hzero
  exact unique_of_shift_one (Units.mk0 (3 : A) h3A)⁻¹ h3B l f g₂ g₁ G hG_nonneg hG_lim
    (hscale g₂ hg₂ hg₂_ne hg₂_root) (hscale g₁ hg₁ hg₁_ne hg₁_root) hg₂_bound hg₁_bound

/-- Uniqueness for `l = 2` (`root = id`, no root hypotheses) among everywhere-nonzero solutions
of `IsReciprocalEqNonarch 2 id`: any two nowhere-vanishing solutions within the shifted backward
supremum bound automatically satisfy `g (3 * x) = (1 / 3 ^ 2) * g x` and therefore coincide. -/
theorem nonarch_stability_unique_of_ne_zero_two {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(1 : B) / (3 : B) ^ 2‖ ^ m *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (m + 1) * y))
      Filter.atTop (nhds 0))
    (f g₁ g₂ : Aˣ → B)
    (hg₁ : IsReciprocalEqNonarch 2 id g₁) (hg₁_ne : ∀ x : Aˣ, g₁ x ≠ 0)
    (hg₁_bound : ∀ x : Aˣ, ‖f x - g₁ x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ 2‖ ^ (k + 1) *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x))
    (hg₂ : IsReciprocalEqNonarch 2 id g₂) (hg₂_ne : ∀ x : Aˣ, g₂ x ≠ 0)
    (hg₂_bound : ∀ x : Aˣ, ‖f x - g₂ x‖ ≤
      ⨆ k : ℕ, ‖(1 : B) / (3 : B) ^ 2‖ ^ (k + 1) *
        G ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)
          ((Units.mk0 (3 : A) h3A)⁻¹ ^ (k + 1) * x)) :
    g₁ = g₂ := by
  have hscale : ∀ (h : Aˣ → B), IsReciprocalEqNonarch 2 id h → (∀ x : Aˣ, h x ≠ 0) →
      ∀ x : Aˣ, h (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * h x := by
    intro h hh hh_ne x
    have hzero := hh x x (two_mul_self_add_ne_zero h3A x) (two_mul_self_sub_ne_zero x)
      (diag_den_ne_zero_two h3B hh_ne x)
    rw [diffOpNonarch_two_self h3A h3B h x, sub_eq_zero] at hzero
    exact hzero
  exact unique_of_shift_one (Units.mk0 (3 : A) h3A)⁻¹ h3B 2 f g₂ g₁ G hG_nonneg hG_lim
    (hscale g₂ hg₂ hg₂_ne) (hscale g₁ hg₁ hg₁_ne) hg₂_bound hg₁_bound

/-- Shared forward-iteration stability core. -/
private theorem nonarch_stability_forward_core {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (G : Aˣ → Aˣ → ℝ) (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(3 : B) ^ (l * (m + 1))‖ *
        G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y))
      Filter.atTop (nhds 0))
    (f : Aˣ → B)
    (hden_diag : ∀ z : Aˣ,
      4 * nonarchRatPow root (f z) 2 l - nonarchRatPow root (f z) 2 l ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ G x y)
    (hdiag_f : ∀ z : Aˣ,
      diffOpNonarch l root f z z = f (Units.mk0 (3 : A) h3A * z) - (1 / (3 : B) ^ l) * f z)
    (hpow_sc : ∀ (m : ℕ) (z : Aˣ) (p : ℕ), Even p ∨ Odd l →
      nonarchRatPow root (((3 : B) ^ m) ^ l * f z) p l =
        ((3 : B) ^ m) ^ p * nonarchRatPow root (f z) p l)
    (hpow_cont : ∀ (g : Aˣ → B),
      (∀ z : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ((3 : B) ^ l) ^ m * f (Units.mk0 (3 : A) h3A ^ m * z))
        Filter.atTop (nhds (g z))) →
      ∀ (z : Aˣ) (p : ℕ),
        Filter.Tendsto
          (fun m : ℕ ↦ nonarchRatPow root
            (((3 : B) ^ l) ^ m * f (Units.mk0 (3 : A) h3A ^ m * z)) p l)
          Filter.atTop (nhds (nonarchRatPow root (g z) p l))) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ((3 : B) ^ l) ^ m * f (Units.mk0 (3 : A) h3A ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch l root g ∧
      (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
          G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) ∧
      (∀ g' : Aˣ → B,
        IsReciprocalEqNonarch l root g' →
        (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤
          ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
            G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) →
        g' = g) := by
  set u3 : Aˣ := Units.mk0 (3 : A) h3A
  let H : ℕ → Aˣ → ℝ := fun k x ↦ ‖(3 : B) ^ (l * (k + 1))‖ * G (u3 ^ k * x) (u3 ^ k * x)
  have hH_nonneg : ∀ (k : ℕ) (x : Aˣ), 0 ≤ H k x := fun k x ↦
    mul_nonneg (norm_nonneg _) (hG_nonneg _ _)
  have hH_scale : ∀ (n k : ℕ) (x : Aˣ), ‖(3 : B) ^ l‖ ^ n * H k (u3 ^ n * x) = H (n + k) x := by
    intro n k x
    simp only [H, ← norm_pow, ← pow_mul]
    have hu : u3 ^ k * (u3 ^ n * x) = u3 ^ (n + k) * x := by
      rw [← mul_assoc, ← pow_add, add_comm k n]
    have hexp : l * n + l * (k + 1) = l * (n + k + 1) := by ring
    rw [hu, ← mul_assoc, ← norm_mul, ← pow_add, hexp]
  have hstep : ∀ (m : ℕ) (x : Aˣ),
      ‖((3 : B) ^ l) ^ m * f (u3 ^ m * x) - ((3 : B) ^ l) ^ (m + 1) * f (u3 ^ (m + 1) * x)‖ ≤
        H m x := by
    intro m x
    set z : Aˣ := u3 ^ m * x
    have hdiag := hdiag_f z
    have huz : u3 * z = u3 ^ (m + 1) * x := by simp only [z, pow_succ', mul_assoc]
    rw [huz] at hdiag
    have hmul : ((3 : B) ^ l) ^ m * f (u3 ^ m * x) -
        ((3 : B) ^ l) ^ (m + 1) * f (u3 ^ (m + 1) * x) =
        -(3 : B) ^ (l * (m + 1)) * diffOpNonarch l root f z z := by
      rw [hdiag]
      simp only [z, ← pow_mul]
      have hexp : l * (m + 1) = l * m + l := by ring
      have h3l : (3 : B) ^ l ≠ 0 := pow_ne_zero l h3B
      rw [hexp, pow_add]
      field_simp
      ring
    rw [hmul, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left
      (hf z z (two_mul_self_add_ne_zero h3A z) (two_mul_self_sub_ne_zero z) (hden_diag z))
      (norm_nonneg _)
  have hG_lim' : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(3 : B) ^ l‖ ^ m * G (u3 ^ m * x) (u3 ^ m * y)) Filter.atTop (nhds 0) := by
    intro x y
    have hc_pos : 0 < ‖(3 : B) ^ l‖ := norm_pos_iff.mpr (pow_ne_zero l h3B)
    have h1 := (tendsto_const_nhds (x := ‖(3 : B) ^ l‖⁻¹)).mul (hG_lim x y)
    rw [mul_zero] at h1
    have heq1 : (fun m : ℕ ↦ ‖(3 : B) ^ l‖⁻¹ *
          (‖(3 : B) ^ (l * (m + 1))‖ * G (u3 ^ m * x) (u3 ^ m * y))) =
        fun m : ℕ ↦ ‖(3 : B) ^ l‖ ^ m * G (u3 ^ m * x) (u3 ^ m * y) := by
      ext m
      rw [norm_three_pow_step B l m, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [heq1] at h1
    exact h1
  obtain ⟨g, hg_lim, hg_recip, hg_scale_u, hg_bound, hg_unique⟩ :=
    nonarch_stability_iter_core u3 (3 : B) h3B hl root f G hG_lim' hf H hH_nonneg
      (fun x ↦ hG_lim x x) hH_scale hstep hpow_sc hpow_cont
  refine ⟨g, hg_lim, hg_recip, fun x ↦ by rw [hg_scale_u x, one_div], hg_bound, ?_⟩
  intro g' _ hg'_scale hg'_bound
  exact hg_unique g' (fun x ↦ by rw [hg'_scale x, one_div]) hg'_bound

/-- Forward-iteration non-Archimedean stability for `l = 2` (`root = id`): when
`lim_{m→∞} ‖3 ^ (2 * (m + 1))‖ * G(3^m x, 3^m y) = 0`, `g(x) = lim_{m→∞} 3^(2m) f(3^m x)`
is the unique scaling-compatible reciprocal solution with
`‖f x - g x‖ ≤ ⨆ k : ℕ, ‖(3 : B) ^ (2 * (k + 1))‖ * G (u3 ^ k * x) (u3 ^ k * x)`. -/
theorem nonarch_stability_forward_two {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    (G : Aˣ → Aˣ → ℝ)
    (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(3 : B) ^ (2 * (m + 1))‖ *
        G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y))
      Filter.atTop (nhds 0))
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow id (f y) 2 2 - nonarchRatPow id (f x) 2 2 ≠ 0 →
      ‖diffOpNonarch 2 id f x y‖ ≤ G x y) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ((3 : B) ^ 2) ^ m * f (Units.mk0 (3 : A) h3A ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch 2 id g ∧
      (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(3 : B) ^ (2 * (k + 1))‖ *
          G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) ∧
      (∀ g' : Aˣ → B,
        IsReciprocalEqNonarch 2 id g' →
        (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ 2) * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤
          ⨆ k : ℕ, ‖(3 : B) ^ (2 * (k + 1))‖ *
            G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) →
        g' = g) :=
  nonarch_stability_forward_core h3A h3B (by norm_num) id G hG_nonneg hG_lim f
    (diag_den_ne_zero_two h3B hf_ne) hf (diffOpNonarch_two_self h3A h3B f)
    (fun m z p hpl ↦ nonarchRatPow_two_scale ((3 : B) ^ m) (f z) p hpl)
    (fun _ hg_lim z p ↦ nonarchRatPow_id_tendsto (hg_lim z) p 2)

/-- General `l ≥ 1` forward-iteration non-Archimedean stability: when
`lim_{m→∞} ‖3 ^ (l * (m + 1))‖ * G(3^m x, 3^m y) = 0`, `g(x) = lim_{m→∞} 3^(lm) f(3^m x)`
is the unique scaling-compatible reciprocal solution with
`‖f x - g x‖ ≤ ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ * G (u3 ^ k * x) (u3 ^ k * x)`. -/
theorem nonarch_stability_forward {A B : Type*}
    [Field A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (h3A : (3 : A) ≠ 0) (h3B : (3 : B) ≠ 0)
    {l : ℕ} (hl : 0 < l) (root : B → B)
    (G : Aˣ → Aˣ → ℝ)
    (hG_nonneg : ∀ x y : Aˣ, 0 ≤ G x y)
    (hG_lim : ∀ x y : Aˣ, Filter.Tendsto
      (fun m : ℕ ↦ ‖(3 : B) ^ (l * (m + 1))‖ *
        G (Units.mk0 (3 : A) h3A ^ m * x) (Units.mk0 (3 : A) h3A ^ m * y))
      Filter.atTop (nhds 0))
    (f : Aˣ → B)
    (hf_ne : ∀ x : Aˣ, f x ≠ 0)
    (hroot_f : ∀ x : Aˣ, (root (f x)) ^ l = f x)
    (hroot_cont : ∀ u : B,
      (∃ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ((3 : B) ^ l) ^ m * f (Units.mk0 (3 : A) h3A ^ m * x))
        Filter.atTop (nhds u)) →
      ContinuousAt root u)
    (hroot_scale : ∀ u : B, root ((3 : B) ^ l * u) = (3 : B) * root u)
    (hf : ∀ x y : Aˣ,
      2 * (x : A) + (y : A) ≠ 0 →
      2 * (x : A) - (y : A) ≠ 0 →
      4 * nonarchRatPow root (f y) 2 l - nonarchRatPow root (f x) 2 l ≠ 0 →
      ‖diffOpNonarch l root f x y‖ ≤ G x y) :
    ∃ g : Aˣ → B,
      (∀ x : Aˣ, Filter.Tendsto
        (fun m : ℕ ↦ ((3 : B) ^ l) ^ m * f (Units.mk0 (3 : A) h3A ^ m * x))
        Filter.atTop (nhds (g x))) ∧
      IsReciprocalEqNonarch l root g ∧
      (∀ x : Aˣ, g (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g x) ∧
      (∀ x : Aˣ, ‖f x - g x‖ ≤
        ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
          G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) ∧
      (∀ g' : Aˣ → B,
        IsReciprocalEqNonarch l root g' →
        (∀ x : Aˣ, g' (Units.mk0 (3 : A) h3A * x) = (1 / (3 : B) ^ l) * g' x) →
        (∀ x : Aˣ, ‖f x - g' x‖ ≤
          ⨆ k : ℕ, ‖(3 : B) ^ (l * (k + 1))‖ *
            G (Units.mk0 (3 : A) h3A ^ k * x) (Units.mk0 (3 : A) h3A ^ k * x)) →
        g' = g) :=
  nonarch_stability_forward_core h3A h3B hl root G hG_nonneg hG_lim f
    (diag_den_ne_zero_of_root h3B hl root hf_ne hroot_f) hf
    (fun z ↦ diffOpNonarch_self h3A h3B hl root f (hf_ne z) (hroot_f z))
    (fun m z p _ ↦ nonarchRatPow_root_scale hl root hroot_scale m (f z) p)
    (fun g hg_lim z p ↦
      nonarchRatPow_root_tendsto root (hg_lim z) (hroot_cont (g z) ⟨z, hg_lim z⟩) p l)

end Papers.arxiv_2206_03561
