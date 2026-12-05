/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06119.ReactionNetworks

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Benchmark Oscillatory Mass-Action Networks from Section 2

Rank-two and rank-three benchmark oscillatory mass-action chemical reaction networks (Lotka,
Ivanova, and nine-reaction cyclically symmetric May--Leonard) for Murad Banaji, Balázs Boros,
and Josef Hofbauer, *The smallest bimolecular mass-action system with a vertical Andronov--Hopf
bifurcation* (`arXiv:2210.06119`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_06119.lotkaNetwork`, `Papers.arxiv_2210_06119.lotkaField`,
  `Papers.arxiv_2210_06119.lotkaIntegral`,
  `Papers.arxiv_2210_06119.hasDerivAt_lotkaIntegral_eq_zero`,
  `Papers.arxiv_2210_06119.lotkaIntegral_eq_const_Icc`.
- `Papers.arxiv_2210_06119.ivanovaNetwork`, `Papers.arxiv_2210_06119.ivanovaField`,
  `Papers.arxiv_2210_06119.ivanovaSimplex`, `Papers.arxiv_2210_06119.ivanovaIntegral`,
  `Papers.arxiv_2210_06119.hasDerivAt_ivanovaIntegral_eq_zero`,
  `Papers.arxiv_2210_06119.ivanovaIntegral_eq_const_Icc`.
- `Papers.arxiv_2210_06119.mayLeonardNetwork`, `Papers.arxiv_2210_06119.mayLeonardField`,
  `Papers.arxiv_2210_06119.mayLeonardSimplex`, `Papers.arxiv_2210_06119.mayLeonardIntegral`,
  `Papers.arxiv_2210_06119.mayLeonardDiagonal`,
  `Papers.arxiv_2210_06119.prod_coords_eq_const_on_mayLeonardSimplex_Icc`,
  `Papers.arxiv_2210_06119.mayLeonardDiagonal_invariant_Icc`.

## Source correspondence

- `sections/2_context.tex` (`lines 3–19`, the nine-reaction May--Leonard system),
  `tikz/lotka_ivanova.tex`, and `tikz/may_leonard.tex`.
-/

@[expose] public section

open Filter MeasureTheory Matrix ODE ODE.MassActionNetwork Set
open scoped intervalIntegral Topology

open ODE

namespace Papers.arxiv_2210_06119

/-! ## 4. Benchmark Oscillatory Networks from Section 2 -/

private theorem eq_const_Icc_of_hasDerivAt_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hdw : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s := fun s hs ↦ by
    rw [interior_Icc] at hs; exact (hg_deriv s hs).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hdw
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hdw
    (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

private theorem eq_mul_exp_integral_of_hasDerivAt_mul {a b : ℝ} {u g : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (u t * g t) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    u t = u t₀ * Real.exp (∫ s in t₀..t, g s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab
  let G : ℝ → ℝ := fun s ↦ ∫ τ in a..s, g τ
  have hG_cont : ContinuousOn G (Icc a b) := by
    simpa only [G, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hG_deriv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt G (g s) s := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hg_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)
    · exact (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    · exact hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  let F : ℝ → ℝ := fun s ↦ u s * Real.exp (-G s)
  have hF_const := eq_const_Icc_of_hasDerivAt_zero
    (hu_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg))
    (fun s hs ↦ ((hu_deriv s hs).mul (hG_deriv s hs).neg.exp).congr_deriv (by ring))
  have hF_eq : F t = F t₀ := (hF_const t ht).trans (hF_const t₀ ht₀).symm
  have hint_at : IntervalIntegrable g volume a t :=
    hg_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hint_at₀ : IntervalIntegrable g volume a t₀ :=
    hg_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2)
  have hG_sub : G t - G t₀ = ∫ s in t₀..t, g s :=
    intervalIntegral.integral_interval_sub_left hint_at hint_at₀
  have hmul := congrArg (· * Real.exp (G t)) hF_eq
  dsimp only [F] at hmul
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add, neg_add_eq_sub, hG_sub] at hmul
  exact hmul

private theorem hasDerivWithinAt_rpow_of_mul {u : ℝ → ℝ} {s : Set ℝ} {t g : ℝ} (p : ℝ)
    (hu_pos : 0 < u t) (hu : HasDerivWithinAt u (u t * g) s t) :
    HasDerivWithinAt (fun τ ↦ u τ ^ p) (p * u t ^ p * g) s t := by
  refine (hu.rpow_const (Or.inl hu_pos.ne')).congr_deriv ?_
  have hpow : u t * u t ^ (p - 1) = u t ^ p := by
    calc u t * u t ^ (p - 1)
      _ = u t ^ (1 : ℝ) * u t ^ (p - 1) := by rw [Real.rpow_one]
      _ = u t ^ (1 + (p - 1)) := (Real.rpow_add hu_pos 1 (p - 1)).symm
      _ = u t ^ p := by ring_nf
  calc u t * g * p * u t ^ (p - 1)
    _ = p * (u t * u t ^ (p - 1)) * g := by ring
    _ = p * u t ^ p * g := by rw [hpow]

/-! ### 4.1 The Lotka Reaction Network -/

/-- The two-species, six-complex, three-reaction Lotka network
`X →[κ 0] 2X`, `X + Y →[κ 1] 2Y`, `Y →[κ 2] 0` with complexes
`(0: X, 1: 2X, 2: X+Y, 3: 2Y, 4: Y, 5: 0)`. -/
def lotkaNetwork (κ : Fin 3 → ℝ) : ODE.MassActionNetwork (Fin 2) (Fin 6) (Fin 3) ℝ where
  complexMatrix := Matrix.of ![![1, 2, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0]]
  sourceComplex := ![0, 2, 4]
  targetComplex := ![1, 3, 5]
  rate := κ

theorem lotkaNetwork_def (κ : Fin 3 → ℝ) :
    lotkaNetwork κ =
      ⟨Matrix.of ![![1, 2, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0]], ![0, 2, 4], ![1, 3, 5], κ⟩ := rfl
@[simp, grind =] theorem lotkaNetwork_complexMatrix (κ : Fin 3 → ℝ) :
    (lotkaNetwork κ).complexMatrix = Matrix.of ![![1, 2, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0]] := rfl
@[simp, grind =] theorem lotkaNetwork_sourceComplex (κ : Fin 3 → ℝ) :
    (lotkaNetwork κ).sourceComplex = ![0, 2, 4] := rfl
@[simp, grind =] theorem lotkaNetwork_targetComplex (κ : Fin 3 → ℝ) :
    (lotkaNetwork κ).targetComplex = ![1, 3, 5] := rfl
@[simp, grind =] theorem lotkaNetwork_rate (κ : Fin 3 → ℝ) : (lotkaNetwork κ).rate = κ := rfl

/-- Mass-action drift vector field `(x(κ_1 - κ_2 y), y(κ_2 x - κ_3))` of `lotkaNetwork κ`. -/
def lotkaField (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (κ 0 - κ 1 * x 1), x 1 * (κ 1 * x 0 - κ 2)]

theorem lotkaField_def (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    lotkaField κ x = ![x 0 * (κ 0 - κ 1 * x 1), x 1 * (κ 1 * x 0 - κ 2)] := rfl
@[simp, grind =] theorem lotkaField_apply_zero (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    lotkaField κ x 0 = x 0 * (κ 0 - κ 1 * x 1) := rfl
@[simp, grind =] theorem lotkaField_apply_one (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    lotkaField κ x 1 = x 1 * (κ 1 * x 0 - κ 2) := rfl

/-- All six complexes of `lotkaNetwork κ` are distinct. -/
theorem hasDistinctComplexes_lotkaNetwork (κ : Fin 3 → ℝ) :
    (lotkaNetwork κ).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; simp only [lotkaNetwork_complexMatrix]; decide

/-- `lotkaNetwork κ` is loopless. -/
theorem isLoopless_lotkaNetwork (κ : Fin 3 → ℝ) : (lotkaNetwork κ).IsLoopless := by
  rw [isLoopless_def]; simp only [lotkaNetwork_sourceComplex, lotkaNetwork_targetComplex]; decide

/-- `lotkaNetwork κ` is bimolecular. -/
theorem isBimolecular_lotkaNetwork (κ : Fin 3 → ℝ) : IsBimolecular (lotkaNetwork κ) := by
  rw [isBimolecular_iff]; simp only [lotkaNetwork_complexMatrix]; decide

/-- `lotkaNetwork κ` has stoichiometric rank `2` over `ℝ`. -/
theorem stoichiometricRank_lotkaNetwork (κ : Fin 3 → ℝ) :
    (lotkaNetwork κ).stoichiometricRank ℝ = 2 := by
  let M := lotkaNetwork κ
  have htop : M.stoichiometricSubspace ℝ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have h0 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 0
    have h2 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 2
    have hv : v =
        v 0 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 0) +
        (-v 1) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 2) := by
      ext i; fin_cases i
      · simp [M]; norm_num
      · simp [M]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h2)
  rw [stoichiometricRank_def, htop, finrank_top, Module.finrank_fin_fun]

/-- The mass-action drift of `lotkaNetwork κ` equals `lotkaField κ`. -/
theorem massActionDrift_lotkaNetwork (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    (lotkaNetwork κ).massActionDrift x = lotkaField κ x := by
  ext i; fin_cases i <;>
    simp [massActionDrift_apply, massActionFlux_def, complexMonomial_def,
      Fin.sum_univ_three, Fin.prod_univ_two] <;> ring

/-- Exact characterization of the unique positive equilibrium `(κ_3 / κ_2, κ_1 / κ_2)` of the
Lotka system when `∀ i, 0 < κ i`. -/
theorem pos_and_lotkaField_eq_zero_iff {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) {x : Fin 2 → ℝ} :
    ((∀ i, 0 < x i) ∧ lotkaField κ x = 0) ↔ x = ![κ 2 / κ 1, κ 0 / κ 1] := by
  have hκ0 := hκ 0; have hκ1 := hκ 1; have hκ2 := hκ 2
  constructor
  · rintro ⟨hpos, heq⟩
    have hy : κ 0 - κ 1 * x 1 = 0 :=
      (mul_eq_zero.mp (congrFun heq 0)).resolve_left (hpos 0).ne'
    have hx : κ 1 * x 0 - κ 2 = 0 :=
      (mul_eq_zero.mp (congrFun heq 1)).resolve_left (hpos 1).ne'
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact eq_div_of_mul_eq hκ1.ne' (by linarith)
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact eq_div_of_mul_eq hκ1.ne' (by linarith)
  · rintro rfl
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact div_pos hκ2 hκ1
      · exact div_pos hκ0 hκ1
    · ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hκ1.ne']

/-- Uniqueness of the positive equilibrium of `lotkaField κ` when `∀ i, 0 < κ i`. -/
theorem existsUnique_pos_lotkaField_eq_zero {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i) :
    ∃! x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ lotkaField κ x = 0 :=
  ⟨![κ 2 / κ 1, κ 0 / κ 1], (pos_and_lotkaField_eq_zero_iff hκ).mpr rfl,
    fun _ hx ↦ (pos_and_lotkaField_eq_zero_iff hκ).mp hx⟩

/-- Classical conserved first integral `x^{κ_3} y^{κ_1} e^{-κ_2 (x + y)}` of the Lotka system. -/
noncomputable def lotkaIntegral (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ (κ 2) * x 1 ^ (κ 0) * Real.exp (-κ 1 * (x 0 + x 1))

theorem lotkaIntegral_def (κ : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    lotkaIntegral κ x = x 0 ^ (κ 2) * x 1 ^ (κ 0) * Real.exp (-κ 1 * (x 0 + x 1)) := rfl

/-- `lotkaIntegral κ` has zero derivative within `s` along positive solutions of `lotkaField κ`. -/
theorem hasDerivWithinAt_lotkaIntegral_eq_zero {κ : Fin 3 → ℝ} {x : ℝ → Fin 2 → ℝ}
    {s : Set ℝ} {t : ℝ} (hx0 : 0 < x t 0) (hx1 : 0 < x t 1)
    (hx : HasDerivWithinAt x (lotkaField κ (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ lotkaIntegral κ (x τ)) 0 s t := by
  have hc := hasDerivWithinAt_pi.mp hx
  have hd0 := hasDerivWithinAt_rpow_of_mul (κ 2) hx0 (hc 0)
  have hd1 := hasDerivWithinAt_rpow_of_mul (κ 0) hx1 (hc 1)
  have hde := (((hc 0).fun_add (hc 1)).const_mul (-κ 1)).exp
  exact ((hd0.fun_mul hd1).fun_mul hde).congr_deriv (by
    simp only [lotkaField_apply_zero, lotkaField_apply_one]; ring)

/-- `lotkaIntegral κ` has zero derivative along positive solutions of `lotkaField κ`. -/
theorem hasDerivAt_lotkaIntegral_eq_zero {κ : Fin 3 → ℝ} {x : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx0 : 0 < x t 0) (hx1 : 0 < x t 1) (hx : HasDerivAt x (lotkaField κ (x t)) t) :
    HasDerivAt (fun τ ↦ lotkaIntegral κ (x τ)) 0 t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_lotkaIntegral_eq_zero hx0 hx1
    (hasDerivWithinAt_univ.mpr hx))

/-- Constancy of `lotkaIntegral κ` on `[a, b]` along positive solutions of `lotkaField κ`. -/
theorem lotkaIntegral_eq_const_Icc {κ : Fin 3 → ℝ} {a b : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (lotkaField κ (x t)) t)
    (hx_pos : ∀ t ∈ Icc a b, ∀ i, 0 < x t i) :
    ∀ t ∈ Icc a b, lotkaIntegral κ (x t) = lotkaIntegral κ (x a) := by
  have hc (i : Fin 2) : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hg_cont : ContinuousOn (fun s ↦ lotkaIntegral κ (x s)) (Icc a b) :=
    (((hc 0).rpow_const fun s hs ↦ Or.inl (hx_pos s hs 0).ne').mul
      ((hc 1).rpow_const fun s hs ↦ Or.inl (hx_pos s hs 1).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ((hc 0).add (hc 1))))
  exact eq_const_Icc_of_hasDerivAt_zero hg_cont fun s hs ↦
    hasDerivAt_lotkaIntegral_eq_zero (hx_pos s (Ioo_subset_Icc_self hs) 0)
      (hx_pos s (Ioo_subset_Icc_self hs) 1) (hx_deriv s hs)

/-! ### 4.2 The Ivanova Reaction Network -/

/-- The three-species, six-complex, three-reaction Ivanova network
`Z + X →[κ 0] 2X`, `X + Y →[κ 1] 2Y`, `Y + Z →[κ 2] 2Z` with complexes
`(0: Z+X, 1: 2X, 2: X+Y, 3: 2Y, 4: Y+Z, 5: 2Z)`. -/
def ivanovaNetwork (κ : Fin 3 → ℝ) : ODE.MassActionNetwork (Fin 3) (Fin 6) (Fin 3) ℝ where
  complexMatrix := Matrix.of ![![1, 2, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0], ![1, 0, 0, 0, 1, 2]]
  sourceComplex := ![0, 2, 4]
  targetComplex := ![1, 3, 5]
  rate := κ

theorem ivanovaNetwork_def (κ : Fin 3 → ℝ) :
    ivanovaNetwork κ =
      ⟨Matrix.of ![![1, 2, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0], ![1, 0, 0, 0, 1, 2]],
       ![0, 2, 4], ![1, 3, 5], κ⟩ := rfl
@[simp, grind =] theorem ivanovaNetwork_complexMatrix (κ : Fin 3 → ℝ) :
    (ivanovaNetwork κ).complexMatrix =
      Matrix.of ![![1, 2, 1, 0, 0, 0], ![0, 0, 1, 2, 1, 0], ![1, 0, 0, 0, 1, 2]] := rfl
@[simp, grind =] theorem ivanovaNetwork_sourceComplex (κ : Fin 3 → ℝ) :
    (ivanovaNetwork κ).sourceComplex = ![0, 2, 4] := rfl
@[simp, grind =] theorem ivanovaNetwork_targetComplex (κ : Fin 3 → ℝ) :
    (ivanovaNetwork κ).targetComplex = ![1, 3, 5] := rfl
@[simp, grind =] theorem ivanovaNetwork_rate (κ : Fin 3 → ℝ) : (ivanovaNetwork κ).rate = κ := rfl

/-- Mass-action drift vector field
`(x(κ_1 z - κ_2 y), y(κ_2 x - κ_3 z), z(κ_3 y - κ_1 x))` of `ivanovaNetwork κ`. -/
def ivanovaField (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (κ 0 * x 2 - κ 1 * x 1),
    x 1 * (κ 1 * x 0 - κ 2 * x 2),
    x 2 * (κ 2 * x 1 - κ 0 * x 0)]

theorem ivanovaField_def (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ivanovaField κ x =
      ![x 0 * (κ 0 * x 2 - κ 1 * x 1),
        x 1 * (κ 1 * x 0 - κ 2 * x 2),
        x 2 * (κ 2 * x 1 - κ 0 * x 0)] := rfl
@[simp, grind =] theorem ivanovaField_apply_zero (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ivanovaField κ x 0 = x 0 * (κ 0 * x 2 - κ 1 * x 1) := rfl
@[simp, grind =] theorem ivanovaField_apply_one (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ivanovaField κ x 1 = x 1 * (κ 1 * x 0 - κ 2 * x 2) := rfl
@[simp, grind =] theorem ivanovaField_apply_two (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ivanovaField κ x 2 = x 2 * (κ 2 * x 1 - κ 0 * x 0) := rfl

/-- All six complexes of `ivanovaNetwork κ` are distinct. -/
theorem hasDistinctComplexes_ivanovaNetwork (κ : Fin 3 → ℝ) :
    (ivanovaNetwork κ).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; simp only [ivanovaNetwork_complexMatrix]; decide

/-- `ivanovaNetwork κ` is loopless. -/
theorem isLoopless_ivanovaNetwork (κ : Fin 3 → ℝ) : (ivanovaNetwork κ).IsLoopless := by
  rw [isLoopless_def]; simp only [ivanovaNetwork_sourceComplex, ivanovaNetwork_targetComplex]
  decide

/-- `ivanovaNetwork κ` is bimolecular. -/
theorem isBimolecular_ivanovaNetwork (κ : Fin 3 → ℝ) : IsBimolecular (ivanovaNetwork κ) := by
  rw [isBimolecular_iff]; simp only [ivanovaNetwork_complexMatrix]; decide

/-- Total concentration `(1, 1, 1)` is a stoichiometric first integral of `ivanovaNetwork κ`. -/
theorem isStoichiometricFirstIntegral_ones_ivanovaNetwork (κ : Fin 3 → ℝ) :
    (ivanovaNetwork κ).IsStoichiometricFirstIntegral (![1, 1, 1] : Fin 3 → ℝ) := by
  rw [isStoichiometricFirstIntegral_def]
  intro j; fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- `ivanovaNetwork κ` has stoichiometric rank `2` over `ℝ`. -/
theorem stoichiometricRank_ivanovaNetwork (κ : Fin 3 → ℝ) :
    (ivanovaNetwork κ).stoichiometricRank ℝ = 2 := by
  let M := ivanovaNetwork κ
  let e : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u ↦ ![u 0, u 1, -(u 0 + u 1)]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp; ring }
  have he_inj : Function.Injective e := fun u v huv ↦ by
    ext i; fin_cases i; exacts [congrFun huv 0, congrFun huv 1]
  have hsub : M.stoichiometricSubspace ℝ = LinearMap.range e := by
    refine le_antisymm ?_ ?_
    · rw [stoichiometricSubspace_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; fin_cases j
      · refine ⟨![1, 0], ?_⟩; ext i; fin_cases i
        · simp [M, e]; norm_num
        · simp [M, e]
        · simp [M, e]
      · refine ⟨![-1, 1], ?_⟩; ext i; fin_cases i
        · simp [M, e]
        · simp [M, e]; norm_num
        · simp [M, e]
      · refine ⟨![0, -1], ?_⟩; ext i; fin_cases i
        · simp [M, e]
        · simp [M, e]
        · simp [M, e]; norm_num
    · rintro _ ⟨u, rfl⟩
      have h0 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 0
      have h1 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 1
      have heu : e u =
          (u 0 + u 1) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 0) +
          u 1 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 1) := by
        ext i; fin_cases i <;> simp [M, e] <;> ring
      rw [heu]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  rw [stoichiometricRank_def, hsub, LinearMap.finrank_range_of_inj he_inj, Module.finrank_fin_fun]

/-- The mass-action drift of `ivanovaNetwork κ` equals `ivanovaField κ`. -/
theorem massActionDrift_ivanovaNetwork (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    (ivanovaNetwork κ).massActionDrift x = ivanovaField κ x := by
  ext i; fin_cases i <;>
    simp [massActionDrift_apply, massActionFlux_def, complexMonomial_def,
      Fin.sum_univ_three, Fin.prod_univ_three] <;> ring

/-- The positive stoichiometric simplex `Δ_c = {x ∈ posOrthant3 | x 0 + x 1 + x 2 = c}` of the
Ivanova system. -/
def ivanovaSimplex (c : ℝ) : Set (Fin 3 → ℝ) := {x ∈ posOrthant3 | x 0 + x 1 + x 2 = c}

theorem ivanovaSimplex_def (c : ℝ) :
    ivanovaSimplex c = {x ∈ posOrthant3 | x 0 + x 1 + x 2 = c} := rfl

@[simp, grind =] theorem mem_ivanovaSimplex_iff {c : ℝ} {x : Fin 3 → ℝ} :
    x ∈ ivanovaSimplex c ↔ x ∈ posOrthant3 ∧ x 0 + x 1 + x 2 = c := Iff.rfl

private theorem pos_coord_of_hasDerivAt_mul {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b)) {i : Fin 3} {g : (Fin 3 → ℝ) → ℝ}
    (hg : Continuous g)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt (fun τ ↦ x τ i) (x s i * g (x s)) s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) (h0 : 0 < x t₀ i) : 0 < x t i := by
  have hc : ContinuousOn (fun τ ↦ x τ i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hgt : x t i = x t₀ i * Real.exp (∫ s in t₀..t, g (x s)) :=
    eq_mul_exp_integral_of_hasDerivAt_mul hc (hg.comp_continuousOn hx_cont) hd ht₀ ht
  rw [hgt]
  exact mul_pos h0 (Real.exp_pos _)

/-- Forward and backward invariance of `ivanovaSimplex c` along `[a, b]`-solutions of
`ivanovaField κ`. -/
theorem ivanovaSimplex_invariant_iff_Icc {κ : Fin 3 → ℝ} {c a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (ivanovaField κ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    x t₀ ∈ ivanovaSimplex c ↔ ∀ t ∈ Icc a b, x t ∈ ivanovaSimplex c := by
  refine ⟨fun ⟨hpos, hsum⟩ t ht ↦ ?_, fun h ↦ h t₀ ht₀⟩
  have hpos_t : x t ∈ posOrthant3 := fun i ↦ by
    fin_cases i
    · exact pos_coord_of_hasDerivAt_mul hx_cont (i := 0)
        (g := fun y ↦ κ 0 * y 2 - κ 1 * y 1) (by fun_prop)
        (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 0) ht₀ ht (hpos 0)
    · exact pos_coord_of_hasDerivAt_mul hx_cont (i := 1)
        (g := fun y ↦ κ 1 * y 0 - κ 2 * y 2) (by fun_prop)
        (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 1) ht₀ ht (hpos 1)
    · exact pos_coord_of_hasDerivAt_mul hx_cont (i := 2)
        (g := fun y ↦ κ 2 * y 1 - κ 0 * y 0) (by fun_prop)
        (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 2) ht₀ ht (hpos 2)
  have hcons := (ivanovaNetwork κ).dotProduct_eq_const_of_isStoichiometricFirstIntegral
    (isStoichiometricFirstIntegral_ones_ivanovaNetwork κ) hx_cont fun s hs ↦ by
      rw [massActionDrift_ivanovaNetwork]; exact hx_deriv s hs
  have hdot (y : Fin 3 → ℝ) : (![1, 1, 1] : Fin 3 → ℝ) ⬝ᵥ y = y 0 + y 1 + y 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  have h1 : x t 0 + x t 1 + x t 2 = x a 0 + x a 1 + x a 2 := by simpa [hdot] using hcons t ht
  have h2 : x t₀ 0 + x t₀ 1 + x t₀ 2 = x a 0 + x a 1 + x a 2 := by simpa [hdot] using hcons t₀ ht₀
  exact ⟨hpos_t, h1.trans (h2.symm.trans hsum)⟩

/-- Forward invariance of `ivanovaSimplex c` from initial time `a` on `[a, b]`. -/
theorem ivanovaSimplex_invariant_Icc {κ : Fin 3 → ℝ} {c a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (ivanovaField κ (x t)) t)
    (hxa : x a ∈ ivanovaSimplex c) : ∀ t ∈ Icc a b, x t ∈ ivanovaSimplex c := fun t ht ↦
  (ivanovaSimplex_invariant_iff_Icc hx_cont hx_deriv ⟨le_rfl, ht.1.trans ht.2⟩).mp hxa t ht

/-- Explicit unique equilibrium of `ivanovaField κ` on `ivanovaSimplex c`. -/
noncomputable def ivanovaEquilibrium (κ : Fin 3 → ℝ) (c : ℝ) : Fin 3 → ℝ :=
  ![(c * κ 2) / (κ 0 + κ 1 + κ 2),
    (c * κ 0) / (κ 0 + κ 1 + κ 2),
    (c * κ 1) / (κ 0 + κ 1 + κ 2)]

theorem ivanovaEquilibrium_def (κ : Fin 3 → ℝ) (c : ℝ) :
    ivanovaEquilibrium κ c =
      ![(c * κ 2) / (κ 0 + κ 1 + κ 2),
        (c * κ 0) / (κ 0 + κ 1 + κ 2),
        (c * κ 1) / (κ 0 + κ 1 + κ 2)] := rfl
@[simp, grind =] theorem ivanovaEquilibrium_apply_zero (κ : Fin 3 → ℝ) (c : ℝ) :
    ivanovaEquilibrium κ c 0 = (c * κ 2) / (κ 0 + κ 1 + κ 2) := rfl
@[simp, grind =] theorem ivanovaEquilibrium_apply_one (κ : Fin 3 → ℝ) (c : ℝ) :
    ivanovaEquilibrium κ c 1 = (c * κ 0) / (κ 0 + κ 1 + κ 2) := rfl
@[simp, grind =] theorem ivanovaEquilibrium_apply_two (κ : Fin 3 → ℝ) (c : ℝ) :
    ivanovaEquilibrium κ c 2 = (c * κ 1) / (κ 0 + κ 1 + κ 2) := rfl

/-- Exact characterization of the unique equilibrium of `ivanovaField κ` in `ivanovaSimplex c`
for `0 < c` and `∀ i, 0 < κ i`. -/
theorem mem_ivanovaSimplex_and_ivanovaField_eq_zero_iff {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i)
    {c : ℝ} (hc : 0 < c) {x : Fin 3 → ℝ} :
    (x ∈ ivanovaSimplex c ∧ ivanovaField κ x = 0) ↔ x = ivanovaEquilibrium κ c := by
  have hκ0 := hκ 0; have hκ1 := hκ 1; have hκ2 := hκ 2
  have hS : 0 < κ 0 + κ 1 + κ 2 := by linarith
  constructor
  · rintro ⟨⟨hpos, hsum⟩, heq⟩
    have e0 : κ 0 * x 2 - κ 1 * x 1 = 0 :=
      (mul_eq_zero.mp (congrFun heq 0)).resolve_left (hpos 0).ne'
    have e1 : κ 1 * x 0 - κ 2 * x 2 = 0 :=
      (mul_eq_zero.mp (congrFun heq 1)).resolve_left (hpos 1).ne'
    have e2 : κ 2 * x 1 - κ 0 * x 0 = 0 :=
      (mul_eq_zero.mp (congrFun heq 2)).resolve_left (hpos 2).ne'
    ext i; fin_cases i
    · simp only [Fin.zero_eta, ivanovaEquilibrium_apply_zero]
      exact eq_div_of_mul_eq hS.ne' (by nlinarith)
    · simp only [Fin.mk_one, ivanovaEquilibrium_apply_one]
      exact eq_div_of_mul_eq hS.ne' (by nlinarith)
    · simp only [Fin.reduceFinMk, ivanovaEquilibrium_apply_two]
      exact eq_div_of_mul_eq hS.ne' (by nlinarith)
  · rintro rfl
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i
      · exact div_pos (mul_pos hc hκ2) hS
      · exact div_pos (mul_pos hc hκ0) hS
      · exact div_pos (mul_pos hc hκ1) hS
    · simp only [ivanovaEquilibrium_apply_zero, ivanovaEquilibrium_apply_one,
        ivanovaEquilibrium_apply_two]; field_simp [hS.ne']; ring
    · ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
          ivanovaField_apply_zero, ivanovaField_apply_one, ivanovaField_apply_two,
          ivanovaEquilibrium_apply_zero, ivanovaEquilibrium_apply_one,
          ivanovaEquilibrium_apply_two] <;>
        field_simp [hS.ne'] <;> ring

/-- Uniqueness of the equilibrium of `ivanovaField κ` inside `ivanovaSimplex c` when `0 < c` and
`∀ i, 0 < κ i`. -/
theorem existsUnique_ivanovaSimplex_ivanovaField_eq_zero {κ : Fin 3 → ℝ} (hκ : ∀ i, 0 < κ i)
    {c : ℝ} (hc : 0 < c) :
    ∃! x : Fin 3 → ℝ, x ∈ ivanovaSimplex c ∧ ivanovaField κ x = 0 :=
  ⟨ivanovaEquilibrium κ c,
    (mem_ivanovaSimplex_and_ivanovaField_eq_zero_iff hκ hc).mpr rfl,
    fun _ hx ↦ (mem_ivanovaSimplex_and_ivanovaField_eq_zero_iff hκ hc).mp hx⟩

/-- Classical conserved monomial `x^{κ_3} y^{κ_1} z^{κ_2}` of the Ivanova system. -/
noncomputable def ivanovaIntegral (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ (κ 2) * x 1 ^ (κ 0) * x 2 ^ (κ 1)

theorem ivanovaIntegral_def (κ : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ivanovaIntegral κ x = x 0 ^ (κ 2) * x 1 ^ (κ 0) * x 2 ^ (κ 1) := rfl

/-- `ivanovaIntegral κ` has zero derivative within `s` along positive solutions of
`ivanovaField κ`. -/
theorem hasDerivWithinAt_ivanovaIntegral_eq_zero {κ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ} (hx_pos : x t ∈ posOrthant3)
    (hx : HasDerivWithinAt x (ivanovaField κ (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ ivanovaIntegral κ (x τ)) 0 s t := by
  have hc := hasDerivWithinAt_pi.mp hx
  have hd0 := hasDerivWithinAt_rpow_of_mul (κ 2) (hx_pos 0)
    ((hc 0).congr_deriv (by simp only [ivanovaField_apply_zero]; rfl))
  have hd1 := hasDerivWithinAt_rpow_of_mul (κ 0) (hx_pos 1)
    ((hc 1).congr_deriv (by simp only [ivanovaField_apply_one]; rfl))
  have hd2 := hasDerivWithinAt_rpow_of_mul (κ 1) (hx_pos 2)
    ((hc 2).congr_deriv (by simp only [ivanovaField_apply_two]; rfl))
  exact ((hd0.fun_mul hd1).fun_mul hd2).congr_deriv (by ring)

/-- `ivanovaIntegral κ` has zero derivative along positive solutions of `ivanovaField κ`. -/
theorem hasDerivAt_ivanovaIntegral_eq_zero {κ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx_pos : x t ∈ posOrthant3) (hx : HasDerivAt x (ivanovaField κ (x t)) t) :
    HasDerivAt (fun τ ↦ ivanovaIntegral κ (x τ)) 0 t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_ivanovaIntegral_eq_zero hx_pos
    (hasDerivWithinAt_univ.mpr hx))

/-- Constancy of `ivanovaIntegral κ` on `[a, b]` along positive solutions of `ivanovaField κ`. -/
theorem ivanovaIntegral_eq_const_Icc {κ : Fin 3 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (ivanovaField κ (x t)) t)
    (hx_pos : ∀ t ∈ Icc a b, x t ∈ posOrthant3) :
    ∀ t ∈ Icc a b, ivanovaIntegral κ (x t) = ivanovaIntegral κ (x a) := by
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hg_cont : ContinuousOn (fun s ↦ ivanovaIntegral κ (x s)) (Icc a b) :=
    (((hc 0).rpow_const fun s hs ↦ Or.inl (hx_pos s hs 0).ne').mul
      ((hc 1).rpow_const fun s hs ↦ Or.inl (hx_pos s hs 1).ne')).mul
      ((hc 2).rpow_const fun s hs ↦ Or.inl (hx_pos s hs 2).ne')
  exact eq_const_Icc_of_hasDerivAt_zero hg_cont fun s hs ↦
    hasDerivAt_ivanovaIntegral_eq_zero (hx_pos s (Ioo_subset_Icc_self hs)) (hx_deriv s hs)

/-! ### 4.3 The May--Leonard Nine-Reaction Network -/

/-- The cyclically symmetric three-species, nine-complex, nine-reaction bimolecular May--Leonard
network with complexes `(0: Z+X, 1: X, 2: 2X, 3: X+Y, 4: Y, 5: 2Y, 6: Y+Z, 7: Z, 8: 2Z)`. -/
def mayLeonardNetwork (α β γ : ℝ) : ODE.MassActionNetwork (Fin 3) (Fin 9) (Fin 9) ℝ where
  complexMatrix := Matrix.of ![![1, 1, 2, 1, 0, 0, 0, 0, 0],
                               ![0, 0, 0, 1, 1, 2, 1, 0, 0],
                               ![1, 0, 0, 0, 0, 0, 1, 1, 2]]
  sourceComplex := ![0, 1, 2, 3, 4, 5, 6, 7, 8]
  targetComplex := ![1, 2, 1, 4, 5, 4, 7, 8, 7]
  rate := ![α, γ, β, α, γ, β, α, γ, β]

theorem mayLeonardNetwork_def (α β γ : ℝ) :
    mayLeonardNetwork α β γ =
      ⟨Matrix.of ![![1, 1, 2, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 2, 1, 0, 0],
                   ![1, 0, 0, 0, 0, 0, 1, 1, 2]],
       ![0, 1, 2, 3, 4, 5, 6, 7, 8], ![1, 2, 1, 4, 5, 4, 7, 8, 7],
       ![α, γ, β, α, γ, β, α, γ, β]⟩ := rfl
@[simp, grind =] theorem mayLeonardNetwork_complexMatrix (α β γ : ℝ) :
    (mayLeonardNetwork α β γ).complexMatrix =
      Matrix.of ![![1, 1, 2, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 2, 1, 0, 0],
                  ![1, 0, 0, 0, 0, 0, 1, 1, 2]] := rfl
@[simp, grind =] theorem mayLeonardNetwork_sourceComplex (α β γ : ℝ) :
    (mayLeonardNetwork α β γ).sourceComplex = ![0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
@[simp, grind =] theorem mayLeonardNetwork_targetComplex (α β γ : ℝ) :
    (mayLeonardNetwork α β γ).targetComplex = ![1, 2, 1, 4, 5, 4, 7, 8, 7] := rfl
@[simp, grind =] theorem mayLeonardNetwork_rate (α β γ : ℝ) :
    (mayLeonardNetwork α β γ).rate = ![α, γ, β, α, γ, β, α, γ, β] := rfl

/-- Mass-action drift vector field `(x(γ - β x - α y), y(γ - β y - α z), z(γ - β z - α x))` of
`mayLeonardNetwork α β γ`. -/
def mayLeonardField (α β γ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (γ - β * x 0 - α * x 1),
    x 1 * (γ - β * x 1 - α * x 2),
    x 2 * (γ - β * x 2 - α * x 0)]

theorem mayLeonardField_def (α β γ : ℝ) (x : Fin 3 → ℝ) :
    mayLeonardField α β γ x =
      ![x 0 * (γ - β * x 0 - α * x 1),
        x 1 * (γ - β * x 1 - α * x 2),
        x 2 * (γ - β * x 2 - α * x 0)] := rfl
@[simp, grind =] theorem mayLeonardField_apply_zero (α β γ : ℝ) (x : Fin 3 → ℝ) :
    mayLeonardField α β γ x 0 = x 0 * (γ - β * x 0 - α * x 1) := rfl
@[simp, grind =] theorem mayLeonardField_apply_one (α β γ : ℝ) (x : Fin 3 → ℝ) :
    mayLeonardField α β γ x 1 = x 1 * (γ - β * x 1 - α * x 2) := rfl
@[simp, grind =] theorem mayLeonardField_apply_two (α β γ : ℝ) (x : Fin 3 → ℝ) :
    mayLeonardField α β γ x 2 = x 2 * (γ - β * x 2 - α * x 0) := rfl

/-- All nine complexes of `mayLeonardNetwork α β γ` are distinct. -/
theorem hasDistinctComplexes_mayLeonardNetwork (α β γ : ℝ) :
    (mayLeonardNetwork α β γ).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; simp only [mayLeonardNetwork_complexMatrix]; decide

/-- `mayLeonardNetwork α β γ` is loopless. -/
theorem isLoopless_mayLeonardNetwork (α β γ : ℝ) : (mayLeonardNetwork α β γ).IsLoopless := by
  rw [isLoopless_def]
  simp only [mayLeonardNetwork_sourceComplex, mayLeonardNetwork_targetComplex]; decide

/-- `mayLeonardNetwork α β γ` is bimolecular. -/
theorem isBimolecular_mayLeonardNetwork (α β γ : ℝ) :
    IsBimolecular (mayLeonardNetwork α β γ) := by
  rw [isBimolecular_iff]; simp only [mayLeonardNetwork_complexMatrix]; decide

/-- `mayLeonardNetwork α β γ` has stoichiometric rank `3` over `ℝ`. -/
theorem stoichiometricRank_mayLeonardNetwork (α β γ : ℝ) :
    (mayLeonardNetwork α β γ).stoichiometricRank ℝ = 3 := by
  let M := mayLeonardNetwork α β γ
  have htop : M.stoichiometricSubspace ℝ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have h1 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 1
    have h4 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 4
    have h7 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 7
    have hv : v =
        v 0 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 1) +
        v 1 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 4) +
        v 2 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 7) := by
      ext i; fin_cases i <;> simp [M] <;> ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h4))
      (Submodule.smul_mem _ _ h7)
  rw [stoichiometricRank_def, htop, finrank_top, Module.finrank_fin_fun]

/-- The mass-action drift of `mayLeonardNetwork α β γ` equals `mayLeonardField α β γ`. -/
theorem massActionDrift_mayLeonardNetwork (α β γ : ℝ) (x : Fin 3 → ℝ) :
    (mayLeonardNetwork α β γ).massActionDrift x = mayLeonardField α β γ x := by
  ext i; fin_cases i <;>
    simp [massActionDrift_apply, massActionFlux_def, complexMonomial_def,
      Fin.sum_univ_succ, Fin.prod_univ_three] <;> ring

/-- Exact characterization of the unique positive equilibrium `(γ / (α + β)) • ![1, 1, 1]` of
`mayLeonardField α β γ` when `0 < α`, `0 < β`, and `0 < γ`. -/
theorem mem_posOrthant3_and_mayLeonardField_eq_zero_iff {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) {x : Fin 3 → ℝ} :
    (x ∈ posOrthant3 ∧ mayLeonardField α β γ x = 0) ↔ x = (γ / (α + β)) • ![1, 1, 1] := by
  have hαβ : 0 < α + β := by linarith
  have hdet : 0 < α ^ 3 + β ^ 3 := by positivity
  constructor
  · rintro ⟨hpos, heq⟩
    have e0 : γ - β * x 0 - α * x 1 = 0 :=
      (mul_eq_zero.mp (congrFun heq 0)).resolve_left (hpos 0).ne'
    have e1 : γ - β * x 1 - α * x 2 = 0 :=
      (mul_eq_zero.mp (congrFun heq 1)).resolve_left (hpos 1).ne'
    have e2 : γ - β * x 2 - α * x 0 = 0 :=
      (mul_eq_zero.mp (congrFun heq 2)).resolve_left (hpos 2).ne'
    let c := γ / (α + β)
    have hc_eq : (α + β) * c = γ := mul_div_cancel₀ γ hαβ.ne'
    have d0 : β * (x 0 - c) + α * (x 1 - c) = 0 := by linarith
    have d1 : β * (x 1 - c) + α * (x 2 - c) = 0 := by linarith
    have d2 : β * (x 2 - c) + α * (x 0 - c) = 0 := by linarith
    have h0 : (α ^ 3 + β ^ 3) * (x 0 - c) = 0 := by
      linear_combination α ^ 2 * d2 - α * β * d1 + β ^ 2 * d0
    have h1 : (α ^ 3 + β ^ 3) * (x 1 - c) = 0 := by
      linear_combination α ^ 2 * d0 - α * β * d2 + β ^ 2 * d1
    have h2 : (α ^ 3 + β ^ 3) * (x 2 - c) = 0 := by
      linear_combination α ^ 2 * d1 - α * β * d0 + β ^ 2 * d2
    have hx0_eq : x 0 = c := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet.ne')
    have hx1_eq : x 1 = c := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet.ne')
    have hx2_eq : x 2 = c := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdet.ne')
    ext i; fin_cases i <;> simp [c, hx0_eq, hx1_eq, hx2_eq]
  · rintro rfl
    have hc0 : ((γ / (α + β)) • (![1, 1, 1] : Fin 3 → ℝ)) 0 = γ / (α + β) := by simp
    have hc1 : ((γ / (α + β)) • (![1, 1, 1] : Fin 3 → ℝ)) 1 = γ / (α + β) := by simp
    have hc2 : ((γ / (α + β)) • (![1, 1, 1] : Fin 3 → ℝ)) 2 = γ / (α + β) := by simp
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [div_pos hγ hαβ]
    · ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
          mayLeonardField_apply_zero, mayLeonardField_apply_one, mayLeonardField_apply_two,
          hc0, hc1, hc2] <;>
        field_simp [hαβ.ne'] <;> ring

/-- Uniqueness of the positive equilibrium of `mayLeonardField α β γ` when `0 < α`, `0 < β`, and
`0 < γ`. -/
theorem existsUnique_posOrthant3_mayLeonardField_eq_zero {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃! x : Fin 3 → ℝ, x ∈ posOrthant3 ∧ mayLeonardField α β γ x = 0 :=
  ⟨(γ / (α + β)) • ![1, 1, 1],
    (mem_posOrthant3_and_mayLeonardField_eq_zero_iff hα hβ hγ).mpr rfl,
    fun _ hx ↦ (mem_posOrthant3_and_mayLeonardField_eq_zero_iff hα hβ hγ).mp hx⟩

/-- Forward and backward invariance of `posOrthant3` along `[a, b]`-solutions of
`mayLeonardField α β γ`. -/
theorem posOrthant3_invariant_iff_mayLeonardField_Icc {α β γ a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField α β γ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    x t₀ ∈ posOrthant3 ↔ ∀ t ∈ Icc a b, x t ∈ posOrthant3 := by
  refine ⟨fun hpos t ht i ↦ ?_, fun h ↦ h t₀ ht₀⟩
  fin_cases i
  · exact pos_coord_of_hasDerivAt_mul hx_cont (i := 0)
      (g := fun y ↦ γ - β * y 0 - α * y 1) (by fun_prop)
      (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 0) ht₀ ht (hpos 0)
  · exact pos_coord_of_hasDerivAt_mul hx_cont (i := 1)
      (g := fun y ↦ γ - β * y 1 - α * y 2) (by fun_prop)
      (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 1) ht₀ ht (hpos 1)
  · exact pos_coord_of_hasDerivAt_mul hx_cont (i := 2)
      (g := fun y ↦ γ - β * y 2 - α * y 0) (by fun_prop)
      (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 2) ht₀ ht (hpos 2)

/-- The critical invariant simplex `Δ = {x ∈ posOrthant3 | x 0 + x 1 + x 2 = γ / β}` of the
May--Leonard system at `α = 2 * β`. -/
noncomputable def mayLeonardSimplex (β γ : ℝ) : Set (Fin 3 → ℝ) :=
  {x ∈ posOrthant3 | x 0 + x 1 + x 2 = γ / β}

theorem mayLeonardSimplex_def (β γ : ℝ) :
    mayLeonardSimplex β γ = {x ∈ posOrthant3 | x 0 + x 1 + x 2 = γ / β} := rfl

@[simp, grind =] theorem mem_mayLeonardSimplex_iff {β γ : ℝ} {x : Fin 3 → ℝ} :
    x ∈ mayLeonardSimplex β γ ↔ x ∈ posOrthant3 ∧ x 0 + x 1 + x 2 = γ / β := Iff.rfl

/-- At `α = 2 * β` with `β ≠ 0`, `mayLeonardSimplex β γ` is forward and backward invariant along
`[a, b]`-solutions of `mayLeonardField (2 * β) β γ`. -/
theorem mayLeonardSimplex_invariant_iff_Icc {β γ a b : ℝ} (hβ : β ≠ 0) {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField (2 * β) β γ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    x t₀ ∈ mayLeonardSimplex β γ ↔ ∀ t ∈ Icc a b, x t ∈ mayLeonardSimplex β γ := by
  refine ⟨fun ⟨hpos, hsum⟩ t ht ↦ ?_, fun h ↦ h t₀ ht₀⟩
  have hpos_t := (posOrthant3_invariant_iff_mayLeonardField_Icc hx_cont hx_deriv ht₀).mp hpos t ht
  have hc (k : Fin 3) : ContinuousOn (fun s ↦ x s k) (Icc a b) :=
    (continuous_apply k).comp_continuousOn hx_cont
  let u : ℝ → ℝ := fun s ↦ x s 0 + x s 1 + x s 2 - γ / β
  let g : ℝ → ℝ := fun s ↦ -β * (x s 0 + x s 1 + x s 2)
  have hu_cont : ContinuousOn u (Icc a b) :=
    (((hc 0).add (hc 1)).add (hc 2)).sub continuousOn_const
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_const.mul (((hc 0).add (hc 1)).add (hc 2))
  have hu_deriv : ∀ s ∈ Ioo a b, HasDerivAt u (u s * g s) s := fun s hs ↦ by
    have hd := hasDerivAt_pi.mp (hx_deriv s hs)
    refine ((((hd 0).add (hd 1)).add (hd 2)).sub_const (γ / β)).congr_deriv ?_
    simp only [u, g, mayLeonardField_apply_zero, mayLeonardField_apply_one,
      mayLeonardField_apply_two]; field_simp [hβ]; ring
  have hut : u t = 0 := by
    have hu_eq := eq_mul_exp_integral_of_hasDerivAt_mul hu_cont hg_cont hu_deriv ht₀ ht
    have hu0 : u t₀ = 0 := sub_eq_zero.mpr hsum
    rw [hu_eq, hu0, zero_mul]
  exact ⟨hpos_t, sub_eq_zero.mp hut⟩

/-- Forward invariance of `mayLeonardSimplex β γ` from initial time `a` on `[a, b]` at
`α = 2 * β`. -/
theorem mayLeonardSimplex_invariant_Icc {β γ a b : ℝ} (hβ : β ≠ 0) {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField (2 * β) β γ (x t)) t)
    (hxa : x a ∈ mayLeonardSimplex β γ) :
    ∀ t ∈ Icc a b, x t ∈ mayLeonardSimplex β γ := fun t ht ↦
  (mayLeonardSimplex_invariant_iff_Icc hβ hx_cont hx_deriv ⟨le_rfl, ht.1.trans ht.2⟩).mp hxa t ht

/-- Homogeneous rational first integral `(x 0 * x 1 * x 2) / (x 0 + x 1 + x 2) ^ 3` of the
May--Leonard system at `α = 2 * β`. -/
noncomputable def mayLeonardIntegral (x : Fin 3 → ℝ) : ℝ :=
  (x 0 * x 1 * x 2) / (x 0 + x 1 + x 2) ^ 3

theorem mayLeonardIntegral_def (x : Fin 3 → ℝ) :
    mayLeonardIntegral x = (x 0 * x 1 * x 2) / (x 0 + x 1 + x 2) ^ 3 := rfl

/-- At `α = 2 * β`, `mayLeonardIntegral` has zero derivative within `s` along trajectories in
`posOrthant3`. -/
theorem hasDerivWithinAt_mayLeonardIntegral_eq_zero {β γ : ℝ} {x : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ} (hx_pos : x t ∈ posOrthant3)
    (hx : HasDerivWithinAt x (mayLeonardField (2 * β) β γ (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ mayLeonardIntegral (x τ)) 0 s t := by
  have hc := hasDerivWithinAt_pi.mp hx
  have hsum_pos : 0 < x t 0 + x t 1 + x t 2 := by linarith [hx_pos 0, hx_pos 1, hx_pos 2]
  have hP := ((hc 0).fun_mul (hc 1)).fun_mul (hc 2)
  have hS3 := (((hc 0).fun_add (hc 1)).fun_add (hc 2)).fun_pow 3
  refine (hP.fun_div hS3 (pow_ne_zero 3 hsum_pos.ne')).congr_deriv ?_
  rw [div_eq_zero_iff]; left
  simp only [mayLeonardField_apply_zero, mayLeonardField_apply_one, mayLeonardField_apply_two,
    Nat.cast_ofNat]; ring

/-- At `α = 2 * β`, `mayLeonardIntegral` has zero derivative along trajectories in
`posOrthant3`. -/
theorem hasDerivAt_mayLeonardIntegral_eq_zero {β γ : ℝ} {x : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx_pos : x t ∈ posOrthant3)
    (hx : HasDerivAt x (mayLeonardField (2 * β) β γ (x t)) t) :
    HasDerivAt (fun τ ↦ mayLeonardIntegral (x τ)) 0 t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_mayLeonardIntegral_eq_zero hx_pos
    (hasDerivWithinAt_univ.mpr hx))

/-- At `α = 2 * β`, `mayLeonardIntegral` is constant on `[a, b]` along every trajectory in
`posOrthant3`. -/
theorem mayLeonardIntegral_eq_const_Icc {β γ a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField (2 * β) β γ (x t)) t)
    (hxa : x a ∈ posOrthant3) :
    ∀ t ∈ Icc a b, mayLeonardIntegral (x t) = mayLeonardIntegral (x a) := by
  intro t ht
  have hx_pos : ∀ s ∈ Icc a b, x s ∈ posOrthant3 :=
    (posOrthant3_invariant_iff_mayLeonardField_Icc hx_cont hx_deriv
      ⟨le_rfl, ht.1.trans ht.2⟩).mp hxa
  have hc (k : Fin 3) : ContinuousOn (fun s ↦ x s k) (Icc a b) :=
    (continuous_apply k).comp_continuousOn hx_cont
  have hg_cont : ContinuousOn (fun s ↦ mayLeonardIntegral (x s)) (Icc a b) :=
    (((hc 0).mul (hc 1)).mul (hc 2)).div ((((hc 0).add (hc 1)).add (hc 2)).pow 3) fun s hs ↦ by
      have hp := hx_pos s hs; exact pow_ne_zero 3 (by linarith [hp 0, hp 1, hp 2])
  exact eq_const_Icc_of_hasDerivAt_zero hg_cont
    (fun s hs ↦ hasDerivAt_mayLeonardIntegral_eq_zero (hx_pos s (Ioo_subset_Icc_self hs))
      (hx_deriv s hs)) t ht

/-- On the invariant simplex `mayLeonardSimplex β γ` (`β ≠ 0`), the product `x 0 * x 1 * x 2` is
constant along trajectories of `mayLeonardField (2 * β) β γ`. -/
theorem prod_coords_eq_const_on_mayLeonardSimplex_Icc {β γ a b : ℝ} (hβ : β ≠ 0)
    {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField (2 * β) β γ (x t)) t)
    (hxa : x a ∈ mayLeonardSimplex β γ) :
    ∀ t ∈ Icc a b, x t 0 * x t 1 * x t 2 = x a 0 * x a 1 * x a 2 := by
  intro t ht
  have hxt := mayLeonardSimplex_invariant_Icc hβ hx_cont hx_deriv hxa t ht
  have hcons := mayLeonardIntegral_eq_const_Icc hx_cont hx_deriv hxa.1 t ht
  have hsum_pos : 0 < x a 0 + x a 1 + x a 2 := by linarith [hxa.1 0, hxa.1 1, hxa.1 2]
  have hc_ne : (γ / β) ^ 3 ≠ 0 := by rw [← hxa.2]; exact pow_ne_zero 3 hsum_pos.ne'
  simp only [mayLeonardIntegral, hxt.2, hxa.2] at hcons
  exact (div_left_inj₀ hc_ne).mp hcons

/-- The positive diagonal `{x ∈ posOrthant3 | x 0 = x 1 ∧ x 1 = x 2}` (stable manifold of the
positive equilibrium at `α = 2 * β`). -/
def mayLeonardDiagonal : Set (Fin 3 → ℝ) := {x ∈ posOrthant3 | x 0 = x 1 ∧ x 1 = x 2}

theorem mayLeonardDiagonal_def :
    mayLeonardDiagonal = {x ∈ posOrthant3 | x 0 = x 1 ∧ x 1 = x 2} := rfl

@[simp, grind =] theorem mem_mayLeonardDiagonal_iff {x : Fin 3 → ℝ} :
    x ∈ mayLeonardDiagonal ↔ x ∈ posOrthant3 ∧ x 0 = x 1 ∧ x 1 = x 2 := Iff.rfl

private theorem abs_quad_term_le {a b u v E : ℝ} (hu : u ^ 2 ≤ E) (huv : |u * v| ≤ E) :
    |u * (a * u + b * v)| ≤ (|a| + |b|) * E := by
  calc |u * (a * u + b * v)|
    _ = |a * u ^ 2 + b * (u * v)| := by ring_nf
    _ ≤ |a * u ^ 2| + |b * (u * v)| := abs_add_le _ _
    _ = |a| * u ^ 2 + |b| * |u * v| := by rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_mul]
    _ ≤ |a| * E + |b| * E :=
        add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
          (mul_le_mul_of_nonneg_left huv (abs_nonneg _))
    _ = (|a| + |b|) * E := by ring

private theorem diagonal_energy_eq_zero_Icc {α β γ a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField α β γ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (h01 : x t₀ 0 = x t₀ 1) (h12 : x t₀ 1 = x t₀ 2) :
    ∀ t ∈ Icc a b, (x t 0 - x t 1) ^ 2 + (x t 1 - x t 2) ^ 2 + (x t 2 - x t 0) ^ 2 = 0 := by
  have hc (k : Fin 3) : ContinuousOn (fun s ↦ x s k) (Icc a b) :=
    (continuous_apply k).comp_continuousOn hx_cont
  let E : ℝ → ℝ := fun s ↦ (x s 0 - x s 1) ^ 2 + (x s 1 - x s 2) ^ 2 + (x s 2 - x s 0) ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := by dsimp only [E]; fun_prop
  have hE_t₀ : E t₀ = 0 := by simp [E, h01, h12]
  have hE_nn (s : ℝ) : 0 ≤ E s := by positivity
  let B : ℝ → ℝ := fun s ↦
    |γ - β * (x s 0 + x s 1)| + |γ - β * (x s 1 + x s 2)| + |γ - β * (x s 2 + x s 0)| +
      |α * x s 0| + |α * x s 1| + |α * x s 2|
  have hB_cont : ContinuousOn B (Icc a b) := by dsimp only [B]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
  let K : ℝ := 2 * max M 0
  let E' : ℝ → ℝ := fun s ↦
    2 * ((x s 0 - x s 1) * ((γ - β * (x s 0 + x s 1)) * (x s 0 - x s 1) +
            α * x s 1 * (x s 2 - x s 0)) +
         (x s 1 - x s 2) * ((γ - β * (x s 1 + x s 2)) * (x s 1 - x s 2) +
            α * x s 2 * (x s 0 - x s 1)) +
         (x s 2 - x s 0) * ((γ - β * (x s 2 + x s 0)) * (x s 2 - x s 0) +
            α * x s 0 * (x s 1 - x s 2)))
  have hE_deriv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt E (E' s) s := by
    have hd := hasDerivAt_pi.mp (hx_deriv s hs)
    refine ((((hd 0).fun_sub (hd 1)).fun_pow 2 |>.fun_add
      (((hd 1).fun_sub (hd 2)).fun_pow 2)).fun_add
      (((hd 2).fun_sub (hd 0)).fun_pow 2)).congr_deriv ?_
    simp only [E', mayLeonardField_apply_zero, mayLeonardField_apply_one,
      mayLeonardField_apply_two, Nat.cast_ofNat]; ring
  have hE'_abs (s : ℝ) (hs : s ∈ Icc a b) : |E' s| ≤ K * E s := by
    let u₀ := x s 0 - x s 1; let u₁ := x s 1 - x s 2; let u₂ := x s 2 - x s 0
    have hBs : B s ≤ max M 0 := by
      have hnorm := hM s hs; rw [Real.norm_eq_abs] at hnorm
      exact (le_abs_self _).trans (hnorm.trans (le_max_left M 0))
    have hEs : E s = u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 := rfl
    have h1 := abs_quad_term_le (a := γ - β * (x s 0 + x s 1)) (b := α * x s 1)
      (u := u₀) (v := u₂) (E := E s) (by nlinarith [sq_nonneg u₁, sq_nonneg u₂])
      (by nlinarith [sq_nonneg (|u₀| - |u₂|), sq_nonneg u₁, abs_mul u₀ u₂, sq_abs u₀, sq_abs u₂])
    have h2 := abs_quad_term_le (a := γ - β * (x s 1 + x s 2)) (b := α * x s 2)
      (u := u₁) (v := u₀) (E := E s) (by nlinarith [sq_nonneg u₀, sq_nonneg u₂])
      (by nlinarith [sq_nonneg (|u₁| - |u₀|), sq_nonneg u₂, abs_mul u₁ u₀, sq_abs u₁, sq_abs u₀])
    have h3 := abs_quad_term_le (a := γ - β * (x s 2 + x s 0)) (b := α * x s 0)
      (u := u₂) (v := u₁) (E := E s) (by nlinarith [sq_nonneg u₀, sq_nonneg u₁])
      (by nlinarith [sq_nonneg (|u₂| - |u₁|), sq_nonneg u₀, abs_mul u₂ u₁, sq_abs u₂, sq_abs u₁])
    have hsum_abs : |E' s| ≤ 2 * B s * E s := by
      let t1 := u₀ * ((γ - β * (x s 0 + x s 1)) * u₀ + α * x s 1 * u₂)
      let t2 := u₁ * ((γ - β * (x s 1 + x s 2)) * u₁ + α * x s 2 * u₀)
      let t3 := u₂ * ((γ - β * (x s 2 + x s 0)) * u₂ + α * x s 0 * u₁)
      have hE'eq : E' s = 2 * (t1 + t2 + t3) := rfl
      rw [hE'eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have htri : |t1 + t2 + t3| ≤ |t1| + |t2| + |t3| :=
        (abs_add_le (t1 + t2) t3).trans (add_le_add (abs_add_le t1 t2) le_rfl)
      have htot := add_le_add (add_le_add h1 h2) h3
      have hBeq : (|γ - β * (x s 0 + x s 1)| + |α * x s 1|) +
          (|γ - β * (x s 1 + x s 2)| + |α * x s 2|) +
          (|γ - β * (x s 2 + x s 0)| + |α * x s 0|) = B s := by dsimp only [B]; ring
      linarith [htri.trans htot]
    exact hsum_abs.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (hE_nn s))
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
    have hsub_o : Ioo t₀ b ⊆ Ioo a b := Ioo_subset_Ioo_left ht₀.1
    exact TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := K) (hE_cont.mono hsub)
      (fun s hs ↦ (hE_deriv s (hsub_o hs)).differentiableAt) hE_t₀ (fun s _ ↦ hE_nn s)
      (fun s hs ↦ by
        rw [(hE_deriv s (hsub_o hs)).deriv]
        exact (le_abs_self _).trans (hE'_abs s (Ioo_subset_Icc_self (hsub_o hs)))) ⟨hle, ht.2⟩
  · let Er : ℝ → ℝ := fun s ↦ E (-s)
    have hEr_cont : ContinuousOn Er (Icc (-t₀) (-a)) :=
      hE_cont.comp continuousOn_neg fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
    have hEr_deriv (s : ℝ) (hs : s ∈ Ioo (-t₀) (-a)) : HasDerivAt Er (-E' (-s)) s := by
      have hns : -s ∈ Ioo a b := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      have hc' : HasDerivAt (E ∘ Neg.neg) (E' (-s) * -1) s :=
        HasDerivAt.comp s (hE_deriv (-s) hns) (hasDerivAt_neg s)
      exact hc'.congr_deriv (by ring)
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := K) hEr_cont
      (fun s hs ↦ (hEr_deriv s hs).differentiableAt) (by simpa [Er] using hE_t₀)
      (fun s _ ↦ hE_nn (-s))
      (fun s hs ↦ by
        rw [(hEr_deriv s hs).deriv]
        exact (neg_le_abs _).trans (hE'_abs (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩))
      (x := -t) ⟨by linarith, by linarith [ht.1]⟩
    simpa [Er] using hzero

/-- Forward and backward invariance of the positive diagonal `mayLeonardDiagonal` along `[a, b]`
solutions of `mayLeonardField α β γ`. -/
theorem mayLeonardDiagonal_invariant_iff_Icc {α β γ a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField α β γ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    x t₀ ∈ mayLeonardDiagonal ↔ ∀ t ∈ Icc a b, x t ∈ mayLeonardDiagonal := by
  refine ⟨fun ⟨hpos, h01, h12⟩ t ht ↦ ?_, fun h ↦ h t₀ ht₀⟩
  have hpos_t := (posOrthant3_invariant_iff_mayLeonardField_Icc hx_cont hx_deriv ht₀).mp hpos t ht
  have hE0 := diagonal_energy_eq_zero_Icc hx_cont hx_deriv ht₀ h01 h12 t ht
  have hs0 : (x t 0 - x t 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x t 0 - x t 1), sq_nonneg (x t 1 - x t 2), sq_nonneg (x t 2 - x t 0)]
  have hs1 : (x t 1 - x t 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x t 0 - x t 1), sq_nonneg (x t 1 - x t 2), sq_nonneg (x t 2 - x t 0)]
  exact ⟨hpos_t, sub_eq_zero.mp (sq_eq_zero_iff.mp hs0), sub_eq_zero.mp (sq_eq_zero_iff.mp hs1)⟩

/-- Forward invariance of `mayLeonardDiagonal` from initial time `a` on `[a, b]` along solutions of
`mayLeonardField α β γ` (including the critical parameter `α = 2 * β`). -/
theorem mayLeonardDiagonal_invariant_Icc {α β γ a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (mayLeonardField α β γ (x t)) t)
    (hxa : x a ∈ mayLeonardDiagonal) : ∀ t ∈ Icc a b, x t ∈ mayLeonardDiagonal := fun t ht ↦
  (mayLeonardDiagonal_invariant_iff_Icc hx_cont hx_deriv ⟨le_rfl, ht.1.trans ht.2⟩).mp hxa t ht

end Papers.arxiv_2210_06119
