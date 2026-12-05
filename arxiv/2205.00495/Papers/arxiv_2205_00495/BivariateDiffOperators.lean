module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.GeneralizedCharPoly
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Bivariate Differential Operators in $(\partial_x \partial_y, \partial_x \partial_z)$

This module formalizes the bivariate differential operator calculus on $\mathbb{R}[x, y, z]$ used
in Section 4.1 of Adam W. Marcus, *Finite Free Point
Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Bivariate differential operators (`dxdy`, `dxdz`, `bivarSeriesDiffApply`,
   `bivarPolyDiffApply`, `mvPolyToBivarPoly`, `expBivarSeries`)**: formal actions
   $S(\partial_x \partial_y, \partial_x \partial_z)$ and
   $F(\partial_x \partial_y, \partial_x \partial_z)$ on $\mathbb{R}[x, y, z]$, multiplicativity,
   closed-form action on $x^k y^{n_1} z^{n_2}$, a right-inverse constructor `mvPolyToBivarPoly`,
   and the formal exponential
   $e^{\theta_1 \partial_x \partial_y + \theta_2 \partial_x \partial_z}$ with its semigroup law.

## Main declarations

- `Papers.arxiv_2205_00495.dxdy`, `Papers.arxiv_2205_00495.dxdz`,
  `Papers.arxiv_2205_00495.bivarSeriesDiffApply`,
  `Papers.arxiv_2205_00495.bivarPolyDiffApply`,
  `Papers.arxiv_2205_00495.mvPolyToBivarPoly`, `Papers.arxiv_2205_00495.expBivarSeries`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- `\label{sec:cp}`, `\label{thm:lg}`: `dxdy`, `dxdz`, `bivarSeriesDiffApply`,
  `bivarPolyDiffApply`, `mvPolyToBivarPoly`, `expBivarSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### 1. Bivariate Differential Operators in $(\partial_x \partial_y, \partial_x \partial_z)$ -/

section BivarDiffOperators

/-- The linear differential operator $\partial_x \partial_y$ on $\mathbb{R}[x, y, z]$. -/
noncomputable def dxdy : Module.End ℝ (MvPolynomial (Fin 3) ℝ) :=
  (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap

/-- Definitional unfolding of `dxdy`. -/
theorem dxdy_def :
    dxdy = (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 1).toLinearMap := rfl

@[simp, grind =]
theorem dxdy_apply (p : MvPolynomial (Fin 3) ℝ) :
    dxdy p = MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 p) := rfl

/-- The linear differential operator $\partial_x \partial_z$ on $\mathbb{R}[x, y, z]$. -/
noncomputable def dxdz : Module.End ℝ (MvPolynomial (Fin 3) ℝ) :=
  (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 2).toLinearMap

/-- Definitional unfolding of `dxdz`. -/
theorem dxdz_def :
    dxdz = (MvPolynomial.pderiv 0).toLinearMap.comp (MvPolynomial.pderiv 2).toLinearMap := rfl

@[simp, grind =]
theorem dxdz_apply (p : MvPolynomial (Fin 3) ℝ) :
    dxdz p = MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 p) := rfl

/-- `dxdy` and `dxdz` commute as linear endomorphisms of $\mathbb{R}[x, y, z]$. -/
theorem dxdy_comm_dxdz : dxdy.comp dxdz = dxdz.comp dxdy := by
  refine LinearMap.ext fun p ↦ ?_
  dsimp only [LinearMap.comp_apply, dxdy_apply, dxdz_apply]
  rw [MvPolynomial.pderiv_comm 1 0, MvPolynomial.pderiv_comm 1 2]
  conv_lhs => rw [MvPolynomial.pderiv_comm 0 2]

/-- Commutativity of `dxdy` and `dxdz` in `Module.End` multiplication form. -/
theorem commute_dxdy_dxdz : Commute dxdy dxdz := dxdy_comm_dxdz

theorem dxdy_monomial_fin3Exp (a b c : ℕ) (r : ℝ) :
    dxdy (MvPolynomial.monomial (fin3Exp a b c) r) =
      MvPolynomial.monomial (fin3Exp (a - 1) (b - 1) c) (r * (a : ℝ) * (b : ℝ)) := by
  rw [dxdy_apply, MvPolynomial.pderiv_monomial, fin3Exp_apply_one]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hsub1 : fin3Exp a b c - Finsupp.single 1 1 = fin3Exp a (b - 1) c := by
      ext v; fin_cases v <;> simp [fin3Exp_def]
    rw [hsub1, MvPolynomial.pderiv_monomial, fin3Exp_apply_zero]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hsub0 : fin3Exp a (b - 1) c - Finsupp.single 0 1 = fin3Exp (a - 1) (b - 1) c := by
        ext v; fin_cases v <;> simp [fin3Exp_def]
      rw [hsub0]; exact congrArg _ (by ring)

theorem dxdz_monomial_fin3Exp (a b c : ℕ) (r : ℝ) :
    dxdz (MvPolynomial.monomial (fin3Exp a b c) r) =
      MvPolynomial.monomial (fin3Exp (a - 1) b (c - 1)) (r * (a : ℝ) * (c : ℝ)) := by
  rw [dxdz_apply, MvPolynomial.pderiv_monomial, fin3Exp_apply_two]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hsub2 : fin3Exp a b c - Finsupp.single 2 1 = fin3Exp a b (c - 1) := by
      ext v; fin_cases v <;> simp [fin3Exp_def]
    rw [hsub2, MvPolynomial.pderiv_monomial, fin3Exp_apply_zero]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have hsub0 : fin3Exp a b (c - 1) - Finsupp.single 0 1 = fin3Exp (a - 1) b (c - 1) := by
        ext v; fin_cases v <;> simp [fin3Exp_def]
      rw [hsub0]; exact congrArg _ (by ring)

private theorem descFactorial_add_fin (a r s : ℕ) :
    a.descFactorial (r + s) = a.descFactorial r * (a - r).descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [← add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
      ring

/-- Iterated action of `dxdy ^ r` on `MvPolynomial.monomial (fin3Exp a b c) coeff`. -/
theorem dxdy_pow_monomial (r a b c : ℕ) (coeff : ℝ) :
    ((dxdy ^ r) (MvPolynomial.monomial (fin3Exp a b c) coeff)) =
      MvPolynomial.monomial (fin3Exp (a - r) (b - r) c)
        (coeff * (a.descFactorial r : ℝ) * (b.descFactorial r : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, dxdy_monomial_fin3Exp]
      refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v) (by rw [Nat.sub_sub, Nat.sub_sub]) ?_
      push_cast [Nat.descFactorial_succ]; ring

/-- Iterated action of `dxdz ^ s` on `MvPolynomial.monomial (fin3Exp a b c) coeff`. -/
theorem dxdz_pow_monomial (s a b c : ℕ) (coeff : ℝ) :
    ((dxdz ^ s) (MvPolynomial.monomial (fin3Exp a b c) coeff)) =
      MvPolynomial.monomial (fin3Exp (a - s) b (c - s))
        (coeff * (a.descFactorial s : ℝ) * (c.descFactorial s : ℝ)) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, dxdz_monomial_fin3Exp]
      refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v) (by rw [Nat.sub_sub, Nat.sub_sub]) ?_
      push_cast [Nat.descFactorial_succ]; ring

/-- Joint iterated action `(dxdy ^ r) ((dxdz ^ s) (monomial (fin3Exp a b c) coeff))`. -/
theorem dxdy_pow_dxdz_pow_monomial (r s a b c : ℕ) (coeff : ℝ) :
    ((dxdy ^ r) ((dxdz ^ s) (MvPolynomial.monomial (fin3Exp a b c) coeff))) =
      MvPolynomial.monomial (fin3Exp (a - (r + s)) (b - r) (c - s))
        (coeff * (a.descFactorial (r + s) : ℝ) *
          (b.descFactorial r : ℝ) * (c.descFactorial s : ℝ)) := by
  rw [dxdz_pow_monomial, dxdy_pow_monomial]
  refine congrArg₂ (fun e v ↦ MvPolynomial.monomial e v) (by rw [Nat.sub_sub, add_comm s r]) ?_
  rw [add_comm r s, descFactorial_add_fin a s r, Nat.cast_mul]; ring

/-- Applying `dxdy` reduces `degreeOf 0` by at least `1` (or yields `0`). -/
theorem degreeOf_zero_dxdy_le (p : MvPolynomial (Fin 3) ℝ) :
    (dxdy p).degreeOf 0 ≤ p.degreeOf 0 - 1 := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]; intro m hm; rw [MvPolynomial.mem_support_iff] at hm
  have hsum : dxdy p = ∑ n ∈ p.support, dxdy (MvPolynomial.monomial n (p.coeff n)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hsum, MvPolynomial.coeff_sum] at hm
  obtain ⟨n, hn, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [eq_fin3Exp n, dxdy_monomial_fin3Exp, MvPolynomial.coeff_monomial] at hmn
  split_ifs at hmn with heq
  · subst heq; simp only [fin3Exp_apply_zero]
    exact Nat.sub_le_sub_right (MvPolynomial.monomial_le_degreeOf 0 hn) 1
  · exact absurd rfl hmn

private theorem degreeOf_smul_le_var (i : Fin 3) (c : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    (c • p).degreeOf i ≤ p.degreeOf i := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.degreeOf_C_mul_le p i c

/-- `dxdy ^ r ∘ dxdz ^ s` annihilates `p` whenever `p.degreeOf 0 < r + s`, `p.degreeOf 1 < r`, or
`p.degreeOf 2 < s`. -/
theorem dxdy_pow_dxdz_pow_eq_zero_of_lt {r s : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (h : p.degreeOf 0 < r + s ∨ p.degreeOf 1 < r ∨ p.degreeOf 2 < s) :
    ((dxdy ^ r) ((dxdz ^ s) p)) = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have h0 : m 0 ≤ p.degreeOf 0 := MvPolynomial.monomial_le_degreeOf 0 hm
  have h1 : m 1 ≤ p.degreeOf 1 := MvPolynomial.monomial_le_degreeOf 1 hm
  have h2 : m 2 ≤ p.degreeOf 2 := MvPolynomial.monomial_le_degreeOf 2 hm
  rw [eq_fin3Exp m, dxdy_pow_dxdz_pow_monomial]
  rcases h with hlt0 | hlt1 | hlt2
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt h0 hlt0), Nat.cast_zero,
      mul_zero, zero_mul, zero_mul, MvPolynomial.monomial_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt h1 hlt1), Nat.cast_zero,
      mul_zero, zero_mul, MvPolynomial.monomial_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt h2 hlt2), Nat.cast_zero,
      mul_zero, MvPolynomial.monomial_zero]

/-- Two-variable exponent `(r, s) : Fin 2 →₀ ℕ`. -/
noncomputable def fin2Exp (r s : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 r + Finsupp.single 1 s

theorem fin2Exp_def (r s : ℕ) :
    fin2Exp r s = Finsupp.single 0 r + Finsupp.single 1 s := rfl

@[simp, grind =] theorem fin2Exp_apply_zero (r s : ℕ) : fin2Exp r s 0 = r := by simp [fin2Exp]
@[simp, grind =] theorem fin2Exp_apply_one (r s : ℕ) : fin2Exp r s 1 = s := by simp [fin2Exp]

theorem eq_fin2Exp (e : Fin 2 →₀ ℕ) : e = fin2Exp (e 0) (e 1) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem fin2Exp_inj {r s r' s' : ℕ} :
    fin2Exp r s = fin2Exp r' s' ↔ r = r' ∧ s = s' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ by subst h0; subst h1; rfl⟩
  · simpa using DFunLike.congr_fun h 0
  · simpa using DFunLike.congr_fun h 1

theorem fin2Exp_add (r₁ s₁ r₂ s₂ : ℕ) :
    fin2Exp r₁ s₁ + fin2Exp r₂ s₂ = fin2Exp (r₁ + r₂) (s₁ + s₂) := by
  ext i; fin_cases i <;> simp

private theorem sum_range_dxdy_dxdz_subset (S : MvPowerSeries (Fin 2) ℝ)
    {p : MvPolynomial (Fin 3) ℝ} {N₁ N₂ : ℕ} (h1 : p.degreeOf 1 ≤ N₁) (h2 : p.degreeOf 2 ≤ N₂) :
    (∑ r ∈ Finset.range (p.degreeOf 1 + 1), ∑ s ∈ Finset.range (p.degreeOf 2 + 1),
      MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p))) =
      ∑ r ∈ Finset.range (N₁ + 1), ∑ s ∈ Finset.range (N₂ + 1),
        MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p)) := by
  have hsub2 : ∀ r, (∑ s ∈ Finset.range (p.degreeOf 2 + 1),
      MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p))) =
      ∑ s ∈ Finset.range (N₂ + 1),
        MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p)) := fun r ↦
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h2)) fun s _ hs ↦ by
      simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hs
      rw [dxdy_pow_dxdz_pow_eq_zero_of_lt (Or.inr (Or.inr hs)), smul_zero]
  simp_rw [hsub2]
  exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h1)) fun r _ hr ↦
    Finset.sum_eq_zero fun s _ ↦ by
      simp only [Finset.mem_range, not_lt, Nat.succ_le_iff] at hr
      rw [dxdy_pow_dxdz_pow_eq_zero_of_lt (Or.inr (Or.inl hr)), smul_zero]

/-- Action of a formal bivariate power series $S(\partial_x \partial_y, \partial_x \partial_z)$
on $p \in \mathbb{R}[x, y, z]$, defined by the finite sum over $r \le \deg_y(p), s \le \deg_z(p)$.
-/
noncomputable def bivarSeriesDiffApply (S : MvPowerSeries (Fin 2) ℝ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun p := ∑ r ∈ Finset.range (p.degreeOf 1 + 1), ∑ s ∈ Finset.range (p.degreeOf 2 + 1),
    MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p))
  map_add' p q := by
    let N₁ := max ((p + q).degreeOf 1) (max (p.degreeOf 1) (q.degreeOf 1))
    let N₂ := max ((p + q).degreeOf 2) (max (p.degreeOf 2) (q.degreeOf 2))
    rw [sum_range_dxdy_dxdz_subset S (N₁ := N₁) (N₂ := N₂) (le_max_left _ _) (le_max_left _ _),
      sum_range_dxdy_dxdz_subset S (N₁ := N₁) (N₂ := N₂)
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_left _ _).trans (le_max_right _ _)),
      sum_range_dxdy_dxdz_subset S (N₁ := N₁) (N₂ := N₂)
        ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))]
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    rw [sum_range_dxdy_dxdz_subset S (degreeOf_smul_le_var 1 c p) (degreeOf_smul_le_var 2 c p)]
    simp_rw [map_smul, smul_comm _ c, ← Finset.smul_sum]; rfl

theorem bivarSeriesDiffApply_def (S : MvPowerSeries (Fin 2) ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply S p =
      ∑ r ∈ Finset.range (p.degreeOf 1 + 1), ∑ s ∈ Finset.range (p.degreeOf 2 + 1),
        MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p)) := rfl

/-- Any upper bounds `N₁ ≥ p.degreeOf 1` and `N₂ ≥ p.degreeOf 2` can be used as summation limits
in `bivarSeriesDiffApply S p`. -/
theorem bivarSeriesDiffApply_eq_sum_of_le (S : MvPowerSeries (Fin 2) ℝ)
    {p : MvPolynomial (Fin 3) ℝ} {N₁ N₂ : ℕ} (h1 : p.degreeOf 1 ≤ N₁) (h2 : p.degreeOf 2 ≤ N₂) :
    bivarSeriesDiffApply S p =
      ∑ r ∈ Finset.range (N₁ + 1), ∑ s ∈ Finset.range (N₂ + 1),
        MvPowerSeries.coeff (fin2Exp r s) S • ((dxdy ^ r) ((dxdz ^ s) p)) :=
  sum_range_dxdy_dxdz_subset S h1 h2

/-- Linearity of `bivarSeriesDiffApply` in the power series argument `S`. -/
theorem bivarSeriesDiffApply_add_series (S₁ S₂ : MvPowerSeries (Fin 2) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply (S₁ + S₂) p =
      bivarSeriesDiffApply S₁ p + bivarSeriesDiffApply S₂ p := by
  simp_rw [bivarSeriesDiffApply_def, map_add, add_smul, Finset.sum_add_distrib]

theorem bivarSeriesDiffApply_smul_series (c : ℝ) (S : MvPowerSeries (Fin 2) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply (c • S) p = c • bivarSeriesDiffApply S p := by
  simp_rw [bivarSeriesDiffApply_def, LinearMap.map_smul, smul_assoc, ← Finset.smul_sum]

@[simp]
theorem bivarSeriesDiffApply_zero_series (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply 0 p = 0 := by
  simp [bivarSeriesDiffApply_def]

@[simp]
theorem bivarSeriesDiffApply_one (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply 1 p = p := by
  rw [bivarSeriesDiffApply_def]
  have h01 : ∀ r ∈ Finset.range (p.degreeOf 1 + 1),
      (∑ s ∈ Finset.range (p.degreeOf 2 + 1),
        MvPowerSeries.coeff (fin2Exp r s) (1 : MvPowerSeries (Fin 2) ℝ) •
          ((dxdy ^ r) ((dxdz ^ s) p))) = if r = 0 then p else 0 := by
    intro r _
    by_cases hr : r = 0
    · subst hr; rw [ite_eq_left rfl, Finset.sum_eq_single 0]
      · simp [fin2Exp]
      · intro s _ hs; classical
        have hne : fin2Exp 0 s ≠ 0 := fun h ↦ hs (by simpa [fin2Exp] using DFunLike.congr_fun h 1)
        rw [MvPowerSeries.coeff_one, ite_eq_right hne, zero_smul]
      · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) habs
    · rw [ite_eq_right hr]; refine Finset.sum_eq_zero fun s _ ↦ ?_; classical
      have hne : fin2Exp r s ≠ 0 := fun h ↦ hr (by simpa [fin2Exp] using DFunLike.congr_fun h 0)
      rw [MvPowerSeries.coeff_one, ite_eq_right hne, zero_smul]
  rw [Finset.sum_congr rfl h01, Finset.sum_ite_eq']
  simp

private theorem degreeOf_dxdy_dxdz_pow_le {p : MvPolynomial (Fin 3) ℝ} (i : Fin 3) (r s : ℕ) :
    ((dxdy ^ r) ((dxdz ^ s) p)).degreeOf i ≤ p.degreeOf i := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]; intro n hn; rw [MvPolynomial.mem_support_iff] at hn
  have hsum : ((dxdy ^ r) ((dxdz ^ s) p)) =
      ∑ m ∈ p.support, ((dxdy ^ r) ((dxdz ^ s) (MvPolynomial.monomial m (p.coeff m)))) := by
    conv_lhs => rw [p.as_sum, map_sum, map_sum]
  rw [hsum, MvPolynomial.coeff_sum] at hn
  obtain ⟨m, hm, hmn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [eq_fin3Exp m, dxdy_pow_dxdz_pow_monomial, MvPolynomial.coeff_monomial] at hmn
  split_ifs at hmn with heq
  · subst heq
    have hm_le := MvPolynomial.monomial_le_degreeOf i hm
    fin_cases i
    · dsimp at hm_le ⊢; rw [fin3Exp_apply_zero]; omega
    · dsimp at hm_le ⊢; rw [fin3Exp_apply_one]; omega
    · dsimp at hm_le ⊢; rw [fin3Exp_apply_two]; omega
  · exact absurd rfl hmn

private theorem sum_range_antidiag_mul_vanish {α : Type*} [AddCommMonoid α] (N : ℕ)
    (f : ℕ → ℕ → α) (hf : ∀ r₁ r₂, N < r₁ + r₂ → f r₁ r₂ = 0) :
    (∑ r ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (r + 1), f a (r - a)) =
      ∑ r₁ ∈ Finset.range (N + 1), ∑ r₂ ∈ Finset.range (N + 1), f r₁ r₂ := by
  have h1 : (∑ r ∈ Finset.range (N + 1), ∑ a ∈ Finset.range (r + 1), f a (r - a)) =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N),
        f p.1 p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ ↦ (x.2, x.1 - x.2)) (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_sigma.mp hx
      have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.1)
      have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
        dsimp <;> omega
    · rintro ⟨r, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hra : a + (r - a) = r := by omega
      simp [hra]
    · rintro ⟨a, b⟩ _; simp
    · intro x _; rfl
  rw [h1, Finset.sum_filter]
  have h2 : ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      (if p.1 + p.2 ≤ N then f p.1 p.2 else 0) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), f p.1 p.2 :=
    Finset.sum_congr rfl fun p _ ↦ by
      split_ifs with hle
      · rfl
      · exact (hf p.1 p.2 (not_le.mp hle)).symm
  rw [h2, Finset.sum_product]

private theorem sum_antidiagonal_fin2Exp {α : Type*} [AddCommMonoid α] (r s : ℕ)
    (h : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → α) :
    (∑ x ∈ Finset.antidiagonal (fin2Exp r s), h x.1 x.2) =
      ∑ x ∈ Finset.antidiagonal r, ∑ y ∈ Finset.antidiagonal s,
        h (fin2Exp x.1 y.1) (fin2Exp x.2 y.2) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun uv _ ↦ ((uv.1 0, uv.2 0), (uv.1 1, uv.2 1)))
    (fun p _ ↦ (fin2Exp p.1.1 p.2.1, fin2Exp p.1.2 p.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro uv huv; rw [Finset.mem_antidiagonal] at huv
    refine Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr ?_,
      Finset.mem_antidiagonal.mpr ?_⟩
    · simpa using congrFun (congrArg DFunLike.coe huv) 0
    · simpa using congrFun (congrArg DFunLike.coe huv) 1
  · intro p hp; rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hp
    rw [Finset.mem_antidiagonal, fin2Exp_add, hp.1, hp.2]
  · intro uv _; exact Prod.ext (eq_fin2Exp uv.1).symm (eq_fin2Exp uv.2).symm
  · intro p _; simp
  · intro uv _; dsimp only; rw [← eq_fin2Exp uv.1, ← eq_fin2Exp uv.2]

private theorem coeff_mul_fin2Exp (S₁ S₂ : MvPowerSeries (Fin 2) ℝ) (r s : ℕ) :
    MvPowerSeries.coeff (fin2Exp r s) (S₁ * S₂) =
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (s + 1),
        MvPowerSeries.coeff (fin2Exp a b) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) (s - b)) S₂ := by
  classical
  rw [MvPowerSeries.coeff_mul, sum_antidiagonal_fin2Exp r s
      (fun u v ↦ MvPowerSeries.coeff u S₁ * MvPowerSeries.coeff v S₂),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Multiplicativity of `bivarSeriesDiffApply` under formal power series multiplication. -/
theorem bivarSeriesDiffApply_mul (S₁ S₂ : MvPowerSeries (Fin 2) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply (S₁ * S₂) p =
      bivarSeriesDiffApply S₁ (bivarSeriesDiffApply S₂ p) := by
  classical
  let N₁ := p.degreeOf 1
  let N₂ := p.degreeOf 2
  have hdeg1 : (bivarSeriesDiffApply S₂ p).degreeOf 1 ≤ N₁ := by
    rw [bivarSeriesDiffApply_def]
    refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    refine (MvPolynomial.degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun s _ ↦ ?_)
    exact (degreeOf_smul_le_var 1 _ _).trans (degreeOf_dxdy_dxdz_pow_le 1 r s)
  have hdeg2 : (bivarSeriesDiffApply S₂ p).degreeOf 2 ≤ N₂ := by
    rw [bivarSeriesDiffApply_def]
    refine (MvPolynomial.degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    refine (MvPolynomial.degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun s _ ↦ ?_)
    exact (degreeOf_smul_le_var 2 _ _).trans (degreeOf_dxdy_dxdz_pow_le 2 r s)
  rw [bivarSeriesDiffApply_eq_sum_of_le (S₁ * S₂) (le_refl N₁) (le_refl N₂),
    bivarSeriesDiffApply_eq_sum_of_le S₁ hdeg1 hdeg2,
    bivarSeriesDiffApply_def]
  simp_rw [map_sum, LinearMap.map_smul, Finset.smul_sum, smul_smul]
  have hcomm : ∀ (r₁ s₁ r₂ s₂ : ℕ),
      ((dxdy ^ r₁) ((dxdz ^ s₁) ((dxdy ^ r₂) ((dxdz ^ s₂) p)))) =
        (dxdy ^ (r₁ + r₂)) ((dxdz ^ (s₁ + s₂)) p) := fun r₁ s₁ r₂ s₂ ↦ by
    have hc : dxdz ^ s₁ * dxdy ^ r₂ = dxdy ^ r₂ * dxdz ^ s₁ :=
      (commute_dxdy_dxdz.symm.pow_left s₁).pow_right r₂
    calc ((dxdy ^ r₁) ((dxdz ^ s₁) ((dxdy ^ r₂) ((dxdz ^ s₂) p))))
        = ((dxdy ^ r₁ * (dxdz ^ s₁ * dxdy ^ r₂) * dxdz ^ s₂) p) := rfl
      _ = ((dxdy ^ r₁ * (dxdy ^ r₂ * dxdz ^ s₁) * dxdz ^ s₂) p) := by rw [hc]
      _ = (((dxdy ^ r₁ * dxdy ^ r₂) * (dxdz ^ s₁ * dxdz ^ s₂)) p) := by simp only [mul_assoc]
      _ = ((dxdy ^ (r₁ + r₂)) ((dxdz ^ (s₁ + s₂)) p)) := by rw [← pow_add, ← pow_add]; rfl
  simp_rw [hcomm, coeff_mul_fin2Exp, Finset.sum_smul]
  have hinner_s : ∀ (r a : ℕ),
      (∑ s ∈ Finset.range (N₂ + 1), ∑ b ∈ Finset.range (s + 1),
        (MvPowerSeries.coeff (fin2Exp a b) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) (s - b)) S₂) •
            ((dxdy ^ r) ((dxdz ^ s) p))) =
      ∑ s₁ ∈ Finset.range (N₂ + 1), ∑ s₂ ∈ Finset.range (N₂ + 1),
        (MvPowerSeries.coeff (fin2Exp a s₁) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) s₂) S₂) •
            ((dxdy ^ r) ((dxdz ^ (s₁ + s₂)) p)) := fun r a ↦ by
    have hvan : ∀ s₁ s₂, N₂ < s₁ + s₂ →
        (MvPowerSeries.coeff (fin2Exp a s₁) S₁ * MvPowerSeries.coeff (fin2Exp (r - a) s₂) S₂) •
          ((dxdy ^ r) ((dxdz ^ (s₁ + s₂)) p)) = 0 := fun s₁ s₂ hs ↦ by
      rw [dxdy_pow_dxdz_pow_eq_zero_of_lt (Or.inr (Or.inr hs)), smul_zero]
    rw [← sum_range_antidiag_mul_vanish N₂ _ hvan]
    refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hbs : b ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [Nat.add_sub_cancel' hbs]
  have hswap : ∀ r : ℕ,
      (∑ s ∈ Finset.range (N₂ + 1), ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (s + 1),
        (MvPowerSeries.coeff (fin2Exp a b) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) (s - b)) S₂) •
            ((dxdy ^ r) ((dxdz ^ s) p))) =
      ∑ a ∈ Finset.range (r + 1), ∑ s₁ ∈ Finset.range (N₂ + 1), ∑ s₂ ∈ Finset.range (N₂ + 1),
        (MvPowerSeries.coeff (fin2Exp a s₁) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) s₂) S₂) •
            ((dxdy ^ r) ((dxdz ^ (s₁ + s₂)) p)) := fun r ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ hinner_s r a
  simp_rw [hswap]
  let G : ℕ → ℕ → MvPolynomial (Fin 3) ℝ := fun r₁ r₂ ↦
    ∑ s₁ ∈ Finset.range (N₂ + 1), ∑ s₂ ∈ Finset.range (N₂ + 1),
      (MvPowerSeries.coeff (fin2Exp r₁ s₁) S₁ *
        MvPowerSeries.coeff (fin2Exp r₂ s₂) S₂) •
          ((dxdy ^ (r₁ + r₂)) ((dxdz ^ (s₁ + s₂)) p))
  have hvan_r : ∀ r₁ r₂, N₁ < r₁ + r₂ → G r₁ r₂ = 0 := fun r₁ r₂ hr ↦
    Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun s₂ _ ↦ by
      rw [dxdy_pow_dxdz_pow_eq_zero_of_lt (Or.inr (Or.inl hr)), smul_zero]
  have hmain : (∑ r ∈ Finset.range (N₁ + 1), ∑ a ∈ Finset.range (r + 1),
      ∑ s₁ ∈ Finset.range (N₂ + 1), ∑ s₂ ∈ Finset.range (N₂ + 1),
        (MvPowerSeries.coeff (fin2Exp a s₁) S₁ *
          MvPowerSeries.coeff (fin2Exp (r - a) s₂) S₂) •
            ((dxdy ^ r) ((dxdz ^ (s₁ + s₂)) p))) =
      ∑ r₁ ∈ Finset.range (N₁ + 1), ∑ r₂ ∈ Finset.range (N₁ + 1), G r₁ r₂ := by
    rw [← sum_range_antidiag_mul_vanish N₁ G hvan_r]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    dsimp only [G]
    rw [Nat.add_sub_cancel' har]
  rw [hmain]
  dsimp only [G]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_comm]

/-- Action of a bivariate polynomial $F \in \mathbb{R}[u, v]$ on $p \in \mathbb{R}[x, y, z]$ via
$F(\partial_x \partial_y, \partial_x \partial_z)\{p\}$. -/
noncomputable def bivarPolyDiffApply (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ :=
  bivarSeriesDiffApply (F : MvPowerSeries (Fin 2) ℝ)

theorem bivarPolyDiffApply_def (F : MvPolynomial (Fin 2) ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    bivarPolyDiffApply F p = bivarSeriesDiffApply (F : MvPowerSeries (Fin 2) ℝ) p := rfl

theorem bivarPolyDiffApply_eq_sum_of_le (F : MvPolynomial (Fin 2) ℝ)
    {p : MvPolynomial (Fin 3) ℝ} {N₁ N₂ : ℕ} (h1 : p.degreeOf 1 ≤ N₁) (h2 : p.degreeOf 2 ≤ N₂) :
    bivarPolyDiffApply F p =
      ∑ r ∈ Finset.range (N₁ + 1), ∑ s ∈ Finset.range (N₂ + 1),
        F.coeff (fin2Exp r s) • ((dxdy ^ r) ((dxdz ^ s) p)) := by
  rw [bivarPolyDiffApply_def, bivarSeriesDiffApply_eq_sum_of_le _ h1 h2]
  simp [MvPolynomial.coeff_coe]

theorem bivarPolyDiffApply_add_poly (F G : MvPolynomial (Fin 2) ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    bivarPolyDiffApply (F + G) p = bivarPolyDiffApply F p + bivarPolyDiffApply G p := by
  rw [bivarPolyDiffApply_def, MvPolynomial.coe_add, bivarSeriesDiffApply_add_series]; rfl

theorem bivarPolyDiffApply_smul_poly (c : ℝ) (F : MvPolynomial (Fin 2) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) :
    bivarPolyDiffApply (c • F) p = c • bivarPolyDiffApply F p := by
  rw [bivarPolyDiffApply_def, MvPolynomial.coe_smul, bivarSeriesDiffApply_smul_series]; rfl

@[simp]
theorem bivarPolyDiffApply_zero_poly (p : MvPolynomial (Fin 3) ℝ) :
    bivarPolyDiffApply 0 p = 0 := by
  rw [bivarPolyDiffApply_def, MvPolynomial.coe_zero, bivarSeriesDiffApply_zero_series]

@[simp]
theorem bivarPolyDiffApply_one (p : MvPolynomial (Fin 3) ℝ) :
    bivarPolyDiffApply 1 p = p := by
  rw [bivarPolyDiffApply_def, MvPolynomial.coe_one, bivarSeriesDiffApply_one]

theorem bivarPolyDiffApply_mul (F G : MvPolynomial (Fin 2) ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    bivarPolyDiffApply (F * G) p = bivarPolyDiffApply F (bivarPolyDiffApply G p) := by
  rw [bivarPolyDiffApply_def, MvPolynomial.coe_mul, bivarSeriesDiffApply_mul]; rfl

/-- Explicit action of `bivarSeriesDiffApply S` on `monomialXYZ k n₁ n₂`. -/
theorem bivarSeriesDiffApply_monomialXYZ (S : MvPowerSeries (Fin 2) ℝ) (k n₁ n₂ : ℕ) :
    bivarSeriesDiffApply S (monomialXYZ k n₁ n₂) =
      ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s))
            (MvPowerSeries.coeff (fin2Exp r s) S *
              (k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) *
                (n₂.descFactorial s : ℝ))
        else 0 := by
  rw [bivarSeriesDiffApply_eq_sum_of_le S (degreeOf_one_monomialXYZ k n₁ n₂).le
    (degreeOf_two_monomialXYZ k n₁ n₂).le, monomialXYZ_eq_monomial]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [dxdy_pow_dxdz_pow_monomial, MvPolynomial.smul_monomial, smul_eq_mul, one_mul]
  split_ifs with hrs
  · exact congrArg _ (by ring)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hrs), Nat.cast_zero, zero_mul, zero_mul,
      mul_zero, MvPolynomial.monomial_zero]

/-- Explicit action of `bivarPolyDiffApply F` on `monomialXYZ k n₁ n₂`. -/
theorem bivarPolyDiffApply_monomialXYZ (F : MvPolynomial (Fin 2) ℝ) (k n₁ n₂ : ℕ) :
    bivarPolyDiffApply F (monomialXYZ k n₁ n₂) =
      ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s))
            (F.coeff (fin2Exp r s) *
              (k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) *
                (n₂.descFactorial s : ℝ))
        else 0 := by
  rw [bivarPolyDiffApply_def, bivarSeriesDiffApply_monomialXYZ]
  simp [MvPolynomial.coeff_coe]

/-- Coefficient of `bivarPolyDiffApply F (monomialXYZ k n₁ n₂)` at
`fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)`. -/
theorem coeff_bivarPolyDiffApply_monomialXYZ (F : MvPolynomial (Fin 2) ℝ)
    {k n₁ n₂ r s : ℕ} (hr : r ≤ n₁) (hs : s ≤ n₂) (hrs : r + s ≤ k) :
    (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).coeff
        (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) =
      F.coeff (fin2Exp r s) * (k.descFactorial (r + s) : ℝ) *
        (n₁.descFactorial r : ℝ) * (n₂.descFactorial s : ℝ) := by
  classical
  rw [bivarPolyDiffApply_monomialXYZ, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
  · rw [ite_eq_left hrs, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro s' hs' hss'; split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro h2
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
      have := (fin3Exp_inj.mp h2).2.2; exact hss' (by omega)
    · simp
  · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) abs
  · intro r' hr' hrr'; refine Finset.sum_eq_zero fun s' _ ↦ ?_; split_ifs with h1
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]; intro h2
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      have := (fin3Exp_inj.mp h2).2.1; exact hrr' (by omega)
    · simp
  · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) abs

/-- Product coefficient formula for bivariate polynomials at `fin2Exp r s`. -/
theorem coeff_mul_fin2Exp_mvPoly (F G : MvPolynomial (Fin 2) ℝ) (r s : ℕ) :
    (F * G).coeff (fin2Exp r s) =
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (s + 1),
        F.coeff (fin2Exp a b) * G.coeff (fin2Exp (r - a) (s - b)) := by
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_mul, coeff_mul_fin2Exp]
  simp only [MvPolynomial.coeff_coe]

/-- Every nonzero monomial in `bivarPolyDiffApply F (monomialXYZ k n₁ n₂)` has exponent
`fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)` with `r ≤ n₁`, `s ≤ n₂`, and `r + s ≤ k`. -/
theorem mem_support_bivarPolyDiffApply_monomialXYZ {F : MvPolynomial (Fin 2) ℝ}
    {k n₁ n₂ : ℕ} {m : Fin 3 →₀ ℕ}
    (hm : m ∈ (bivarPolyDiffApply F (monomialXYZ k n₁ n₂)).support) :
    ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      m = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s) := by
  classical
  rw [MvPolynomial.mem_support_iff, bivarPolyDiffApply_monomialXYZ, MvPolynomial.coeff_sum] at hm
  obtain ⟨r, hr, hrm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_sum] at hrm
  obtain ⟨s, hs, hsm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrm
  split_ifs at hsm with hrs
  · rw [MvPolynomial.coeff_monomial] at hsm
    split_ifs at hsm with heq
    · exact ⟨r, s, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr),
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), hrs, heq.symm⟩
    · exact absurd rfl hsm
  · simp at hsm

/-- Right-inverse constructor: given `q : MvPolynomial (Fin 3) ℝ`, constructs a bivariate polynomial
`F : MvPolynomial (Fin 2) ℝ` whose `(r, s)` coefficient for `r ≤ n₁`, `s ≤ n₂`, `r + s ≤ k` is
`q.coeff (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) / (k.descFactorial (r + s) * n₁.descFactorial r
* n₂.descFactorial s)`. -/
noncomputable def mvPolyToBivarPoly (k n₁ n₂ : ℕ) (q : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
    if r + s ≤ k then
      MvPolynomial.monomial (fin2Exp r s)
        (q.coeff (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) /
          ((k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) *
            (n₂.descFactorial s : ℝ)))
    else 0

theorem mvPolyToBivarPoly_def (k n₁ n₂ : ℕ) (q : MvPolynomial (Fin 3) ℝ) :
    mvPolyToBivarPoly k n₁ n₂ q =
      ∑ r ∈ Finset.range (n₁ + 1), ∑ s ∈ Finset.range (n₂ + 1),
        if r + s ≤ k then
          MvPolynomial.monomial (fin2Exp r s)
            (q.coeff (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) /
              ((k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) *
                (n₂.descFactorial s : ℝ)))
        else 0 := rfl

theorem coeff_mvPolyToBivarPoly (k n₁ n₂ r s : ℕ) (q : MvPolynomial (Fin 3) ℝ) :
    (mvPolyToBivarPoly k n₁ n₂ q).coeff (fin2Exp r s) =
      if r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k then
        q.coeff (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) /
          ((k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) *
            (n₂.descFactorial s : ℝ))
      else 0 := by
  classical
  rw [mvPolyToBivarPoly_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  split_ifs with h
  · rcases h with ⟨hr, hs, hrs⟩
    rw [Finset.sum_eq_single r, Finset.sum_eq_single s]
    · rw [ite_eq_left hrs, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro s' _ hs'; split_ifs
      · rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h2 ↦ hs' (fin2Exp_inj.mp h2).2)]
      · rfl
    · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) abs
    · intro r' _ hr'; refine Finset.sum_eq_zero fun s' _ ↦ ?_; split_ifs
      · rw [MvPolynomial.coeff_monomial, ite_eq_right (fun h2 ↦ hr' (fin2Exp_inj.mp h2).1)]
      · rfl
    · intro abs; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) abs
  · refine Finset.sum_eq_zero fun r' hr' ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hr'le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
    have hs'le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs')
    split_ifs with hrs'
    · rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h2; obtain ⟨rfl, rfl⟩ := fin2Exp_inj.mp h2; exact h ⟨hr'le, hs'le, hrs'⟩
    · rfl

/-- Right-inverse property of `mvPolyToBivarPoly`: for any `q` whose support consists of
exponents `fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)` with `r ≤ n₁`, `s ≤ n₂`, `r + s ≤ k`, we have
`bivarPolyDiffApply (mvPolyToBivarPoly k n₁ n₂ q) (monomialXYZ k n₁ n₂) = q`. -/
theorem bivarPolyDiffApply_mvPolyToBivarPoly {k n₁ n₂ : ℕ} {q : MvPolynomial (Fin 3) ℝ}
    (hq : ∀ m ∈ q.support, ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      m = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)) :
    bivarPolyDiffApply (mvPolyToBivarPoly k n₁ n₂ q) (monomialXYZ k n₁ n₂) = q := by
  classical
  ext m
  by_cases hm : m ∈ q.support
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hq m hm
    rw [coeff_bivarPolyDiffApply_monomialXYZ _ hr hs hrs,
      coeff_mvPolyToBivarPoly, ite_eq_left ⟨hr, hs, hrs⟩]
    have hdk : (k.descFactorial (r + s) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hrs).ne'
    have hd1 : (n₁.descFactorial r : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr).ne'
    have hd2 : (n₂.descFactorial s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hs).ne'
    field_simp [hdk, hd1, hd2]
  · have hq0 : q.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hq0, bivarPolyDiffApply_monomialXYZ, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    split_ifs with hrs
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; rw [coeff_mvPolyToBivarPoly, ite_eq_left ⟨hrle, hsle, hrs⟩, hq0, zero_div,
          zero_mul, zero_mul, zero_mul]
      · rfl
    · simp

/-- Existence of a bivariate polynomial witness `F` representing `transGenCharPoly A B` via
`bivarPolyDiffApply F (monomialXYZ k n₁ n₂)`. -/
theorem transGenCharPoly_eq_bivarPolyDiffApply_mvPolyToBivarPoly {n₁ n₂ k : ℕ}
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ) :
    bivarPolyDiffApply (mvPolyToBivarPoly k n₁ n₂ (transGenCharPoly A B)) (monomialXYZ k n₁ n₂) =
      transGenCharPoly A B :=
  bivarPolyDiffApply_mvPolyToBivarPoly fun _ hm ↦ mem_support_transGenCharPoly hm

/-- Existence of a bivariate polynomial witness `F` representing `expectMvPoly μ (fun ω ↦
transGenCharPoly (A ω) (B ω))`. -/
theorem expect_transGenCharPoly_eq_bivarPolyDiffApply {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Matrix (Fin n₁) (Fin k) ℝ) (B : Ω → Matrix (Fin n₂) (Fin k) ℝ) :
    bivarPolyDiffApply (mvPolyToBivarPoly k n₁ n₂
        (expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω) (B ω)))) (monomialXYZ k n₁ n₂) =
      expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω) (B ω)) := by
  refine bivarPolyDiffApply_mvPolyToBivarPoly fun m hm ↦ ?_
  classical
  rw [MvPolynomial.mem_support_iff] at hm
  rw [coeff_expectMvPoly_of_support_subset μ (S := suppBound k n₁ n₂)
    (fun ω n hn ↦ MvPolynomial.notMem_support_iff.mp
      (fun hmem ↦ hn (support_transGenCharPoly_subset (A ω) (B ω) hmem))) m] at hm
  by_contra hnot
  have hzero : ∀ ω, (transGenCharPoly (A ω) (B ω)).coeff m = 0 := fun ω ↦ by
    by_contra hnz
    exact hnot (mem_support_transGenCharPoly (MvPolynomial.mem_support_iff.mpr hnz))
  exact hm (by simp [show (fun ω ↦ (transGenCharPoly (A ω) (B ω)).coeff m) = 0 from funext hzero])

/-- The formal exponential bivariate power series $e^{\theta_1 u + \theta_2 v}$ with
`(r, s)` coefficient $\frac{\theta_1^r}{r!} \frac{\theta_2^s}{s!}$. -/
noncomputable def expBivarSeries (θ₁ θ₂ : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  fun e ↦ (θ₁ ^ (e 0) / ((e 0).factorial : ℝ)) * (θ₂ ^ (e 1) / ((e 1).factorial : ℝ))

theorem coeff_expBivarSeries (θ₁ θ₂ : ℝ) (r s : ℕ) :
    MvPowerSeries.coeff (fin2Exp r s) (expBivarSeries θ₁ θ₂) =
      (θ₁ ^ r / (r.factorial : ℝ)) * (θ₂ ^ s / (s.factorial : ℝ)) := by
  change expBivarSeries θ₁ θ₂ (fin2Exp r s) = _
  simp [expBivarSeries]

@[simp]
theorem expBivarSeries_zero_zero : expBivarSeries 0 0 = 1 := by
  ext e; classical
  rw [MvPowerSeries.coeff_one]; change expBivarSeries 0 0 e = _
  by_cases he : e = 0
  · subst he; simp [expBivarSeries]
  · rw [ite_eq_right he]; simp only [expBivarSeries]
    have h01 : e 0 ≠ 0 ∨ e 1 ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact he (by ext i; fin_cases i <;> simp [hnot])
    rcases h01 with h0 | h1
    · simp [zero_pow h0]
    · simp [zero_pow h1]

/-- Semigroup law for `expBivarSeries`:
$e^{\theta_1 u + \theta_2 v} \cdot e^{\eta_1 u + \eta_2 v} =
e^{(\theta_1 + \eta_1) u + (\theta_2 + \eta_2) v}$. -/
theorem expBivarSeries_add (θ₁ θ₂ η₁ η₂ : ℝ) :
    expBivarSeries θ₁ θ₂ * expBivarSeries η₁ η₂ = expBivarSeries (θ₁ + η₁) (θ₂ + η₂) := by
  classical
  ext e
  rw [eq_fin2Exp e, MvPowerSeries.coeff_mul, coeff_expBivarSeries,
    sum_antidiagonal_fin2Exp (e 0) (e 1)
      (fun u v ↦ MvPowerSeries.coeff u (expBivarSeries θ₁ θ₂) *
        MvPowerSeries.coeff v (expBivarSeries η₁ η₂))]
  simp_rw [coeff_expBivarSeries]
  have hfactor : ∀ (n : ℕ) (a b : ℝ),
      (∑ x ∈ Finset.antidiagonal n,
        (a ^ x.1 / (x.1.factorial : ℝ)) * (b ^ x.2 / (x.2.factorial : ℝ))) =
        (a + b) ^ n / (n.factorial : ℝ) := fun n a b ↦ by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hfac1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((n - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch_ne : (n.choose i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hin).ne'
    rw [← hchoose]; field_simp [hfac1, hfac2, hch_ne]
  calc (∑ x ∈ Finset.antidiagonal (e 0), ∑ y ∈ Finset.antidiagonal (e 1),
      (θ₁ ^ x.1 / (x.1.factorial : ℝ)) * (θ₂ ^ y.1 / (y.1.factorial : ℝ)) *
        ((η₁ ^ x.2 / (x.2.factorial : ℝ)) * (η₂ ^ y.2 / (y.2.factorial : ℝ))))
      = (∑ x ∈ Finset.antidiagonal (e 0),
          (θ₁ ^ x.1 / (x.1.factorial : ℝ)) * (η₁ ^ x.2 / (x.2.factorial : ℝ))) *
        (∑ y ∈ Finset.antidiagonal (e 1),
          (θ₂ ^ y.1 / (y.1.factorial : ℝ)) * (η₂ ^ y.2 / (y.2.factorial : ℝ))) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_; ring
    _ = ((θ₁ + η₁) ^ (e 0) / ((e 0).factorial : ℝ)) *
          ((θ₂ + η₂) ^ (e 1) / ((e 1).factorial : ℝ)) := by
        rw [hfactor (e 0) θ₁ η₁, hfactor (e 1) θ₂ η₂]

/-- Explicit finite expansion of `bivarSeriesDiffApply (expBivarSeries θ₁ θ₂) p`. -/
theorem bivarSeriesDiffApply_expBivarSeries (θ₁ θ₂ : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    bivarSeriesDiffApply (expBivarSeries θ₁ θ₂) p =
      ∑ r ∈ Finset.range (p.degreeOf 1 + 1), ∑ s ∈ Finset.range (p.degreeOf 2 + 1),
        ((θ₁ ^ r / (r.factorial : ℝ)) * (θ₂ ^ s / (s.factorial : ℝ))) •
          ((dxdy ^ r) ((dxdz ^ s) p)) := by
  rw [bivarSeriesDiffApply_def]
  simp_rw [coeff_expBivarSeries]

end BivarDiffOperators

end Papers.arxiv_2205_00495
