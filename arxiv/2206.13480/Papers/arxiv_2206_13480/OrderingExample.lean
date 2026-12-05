module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Río, Matthew England, "New
   heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by
   complexity analysis", arXiv:2206.13480, https://arxiv.org/abs/2206.13480, DOI:
   https://doi.org/10.1007/978-3-031-14788-3_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13480.ComplexityBound

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Variable Ordering Dependence on `x^2 - y` (Figure 1, `arXiv:2206.13480`)

This module formalizes the motivating example in Section 1.2 and Figure 1
(`fig:importanceordering`, `main.tex:71-79`) of del Río and England (`arXiv:2206.13480`):

For the parabola `p(x, y) = x^2 - y ∈ ℝ[x, y]`:

* Under variable ordering `y ≻ x` (`Equiv.swap 0 1`), there exists a sign-invariant CAD of `ℝ^2`
  with **3 cells** (the region `y < x^2`, the parabola `y = x^2`, and the region `y > x^2`),
  which is minimal among all sign-invariant CADs for `x^2 - y`.
* Under variable ordering `x ≻ y` (`Equiv.refl (Fin 2)`), there exists a sign-invariant CAD of
  `ℝ^2` with **9 cells** (1 cell over `y < 0`, 3 cells over `y = 0`, and 5 cells over `y > 0`),
  and **every** sign-invariant CAD under `x ≻ y` has at least **9 cells**.
* Hence variable ordering `x ≻ y` requires at least three times as many cells as `y ≻ x`
  (`9 = 3 * 3`, `main.tex:71, 78`).

## Main results

* `Papers.arxiv_2206_13480.parabolaPoly`: `X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℝ`.
* `Papers.arxiv_2206_13480.exists_isCAD_parabola_y_gt_x`: 3-cell sign-invariant CAD under
  `y ≻ x`.
* `Papers.arxiv_2206_13480.three_le_ncard_parabola`: every sign-invariant CAD for `x^2 - y`
  under any variable ordering has at least 3 cells.
* `Papers.arxiv_2206_13480.exists_isCAD_parabola_x_gt_y`: 9-cell sign-invariant CAD under
  `x ≻ y`.
* `Papers.arxiv_2206_13480.nine_le_ncard_parabola_x_gt_y`: every sign-invariant CAD for
  `x^2 - y` under `x ≻ y` has at least 9 cells.
-/

public section

open MvPolynomial Set

namespace Papers.arxiv_2206_13480

/-- The parabola polynomial `x^2 - y` in `ℝ[x, y]` (with `X 0 = x` and `X 1 = y`) from
Figure 1 (`fig:importanceordering`, `main.tex:71-79`). -/
noncomputable def parabolaPoly : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 - X 1

private lemma eval_parabolaPoly (v : Fin 2 → ℝ) :
    MvPolynomial.eval v parabolaPoly = (v 0) ^ 2 - v 1 := by
  simp [parabolaPoly]

private lemma cylinder_apply_one {C : Set (Fin 1 → ℝ)} (x : C) (t : ℝ) :
    TauCeti.cylinder C (x, t) 1 = x.1 0 :=
  TauCeti.cylinder_apply_succ (x, t) 0

private lemma tail_zero_eq_one (v : Fin 2 → ℝ) : Fin.tail v 0 = v 1 := rfl

/-- **Figure 1 (left, `main.tex:78`)**: under variable ordering `y ≻ x` (`Equiv.swap 0 1`),
there exists a sign-invariant CAD of `ℝ^2` for `x^2 - y` having exactly 3 cells. -/
theorem exists_isCAD_parabola_y_gt_x :
    ∃ 𝒞, IsCADForOrdering (Equiv.swap (0 : Fin 2) 1) 𝒞 ∧
      (∀ E ∈ 𝒞, TauCeti.SignInvariant (fun v ↦ MvPolynomial.eval v parabolaPoly) E) ∧
      𝒞.ncard = 3 := by
  let π : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  let 𝒟₁ : Set (Set (Fin 1 → ℝ)) := {univ}
  have h𝒟₁ : TauCeti.IsCAD 1 𝒟₁ := TauCeti.isCAD_singleton_univ 1
  let θ : ∀ C : Set (Fin 1 → ℝ), Fin 1 → C → ℝ := fun _ _ x ↦ (x.1 0) ^ 2
  have hθ : ∀ C ∈ 𝒟₁, TauCeti.IsSemialgebraicStack C (θ C) := by
    intro C hC
    rw [Set.mem_singleton_iff.mp hC]
    have hfun : (fun (_ : Fin 1) (x : (univ : Set (Fin 1 → ℝ))) ↦
        MvPolynomial.eval x.1 ((X 0 : MvPolynomial (Fin 1) ℝ) ^ 2)) = θ univ := by
      funext _ x
      simp [θ]
    rw [← hfun]
    exact TauCeti.isSemialgebraicStack_eval TauCeti.isSemialgebraic_univ
      (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2)
      (fun _ _ a b h ↦ absurd (Subsingleton.elim a b) h.ne)
  let 𝒟 : Set (Set (Fin 2 → ℝ)) := ⋃ C ∈ 𝒟₁, TauCeti.stackCells C (θ C)
  have h𝒟 : TauCeti.IsCAD 2 𝒟 := TauCeti.IsCAD.succ (fun _ ↦ 1) θ h𝒟₁ hθ
  have h𝒟card : 𝒟.ncard = 3 := by
    rw [ncard_biUnion_stackCells_eq_sum h𝒟₁ (fun _ ↦ 1) θ hθ]
    have hfin : h𝒟₁.finite.toFinset = {univ} := by
      ext C
      simp [𝒟₁]
    rw [hfin]
    norm_num
  have hsign𝒟 : ∀ E ∈ 𝒟,
      TauCeti.SignInvariant (fun v ↦ MvPolynomial.eval v (MvPolynomial.rename π.symm parabolaPoly))
        E := by
    intro E hE
    obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.mp hE
    have hCeq : C = univ := Set.mem_singleton_iff.mp hC
    subst hCeq
    have heval : ∀ v : Fin 2 → ℝ,
        MvPolynomial.eval v (MvPolynomial.rename π.symm parabolaPoly) = (v 1) ^ 2 - v 0 := by
      intro v
      rw [MvPolynomial.eval_rename, eval_parabolaPoly]
      simp [π]
    rcases TauCeti.mem_stackCells.mp hEC with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [TauCeti.signInvariant_def]
      rintro _ ⟨⟨⟨x₁, _⟩, t₁⟩, h₁, rfl⟩ _ ⟨⟨⟨x₂, _⟩, t₂⟩, h₂, rfl⟩
      rw [TauCeti.mem_sectionSet] at h₁ h₂
      dsimp only [θ] at h₁ h₂
      simp only [heval, TauCeti.cylinder_apply_zero, cylinder_apply_one, ← h₁, ← h₂, sub_self]
    · have hj : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj with rfl | rfl
      · rw [TauCeti.signInvariant_def]
        rintro _ ⟨⟨⟨x₁, _⟩, t₁⟩, h₁, rfl⟩ _ ⟨⟨⟨x₂, _⟩, t₂⟩, h₂, rfl⟩
        rw [TauCeti.mem_sectorSet] at h₁ h₂
        have hlt₁ : 0 < (x₁ 0) ^ 2 - t₁ := sub_pos.mpr (h₁.2 0 le_rfl)
        have hlt₂ : 0 < (x₂ 0) ^ 2 - t₂ := sub_pos.mpr (h₂.2 0 le_rfl)
        simp only [heval, TauCeti.cylinder_apply_zero, cylinder_apply_one]
        rw [sign_pos hlt₁, sign_pos hlt₂]
      · rw [TauCeti.signInvariant_def]
        rintro _ ⟨⟨⟨x₁, _⟩, t₁⟩, h₁, rfl⟩ _ ⟨⟨⟨x₂, _⟩, t₂⟩, h₂, rfl⟩
        rw [TauCeti.mem_sectorSet] at h₁ h₂
        have hlt₁ : (x₁ 0) ^ 2 - t₁ < 0 := sub_neg.mpr (h₁.1 0 (by decide))
        have hlt₂ : (x₂ 0) ^ 2 - t₂ < 0 := sub_neg.mpr (h₂.1 0 (by decide))
        simp only [heval, TauCeti.cylinder_apply_zero, cylinder_apply_one]
        rw [sign_neg hlt₁, sign_neg hlt₂]
  obtain ⟨hCAD, hncard⟩ := isCADForOrdering_pullback (π := π) h𝒟
  refine ⟨(fun E' ↦ (fun x : Fin 2 → ℝ ↦ x ∘ π.symm) '' E') '' 𝒟, hCAD, ?_, by rw [hncard, h𝒟card]⟩
  rintro _ ⟨E', hE', rfl⟩
  exact signInvariant_pullback (hsign𝒟 E' hE')

/-- Every sign-invariant CAD of `ℝ^2` for `x^2 - y` (under any variable ordering) has at least
3 cells, because `x^2 - y` attains strictly positive, zero, and strictly negative values. -/
theorem three_le_ncard_parabola {π : Equiv.Perm (Fin 2)} {𝒞 : Set (Set (Fin 2 → ℝ))}
    (h𝒞 : IsCADForOrdering π 𝒞)
    (hsign : ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun v ↦ MvPolynomial.eval v parabolaPoly) E) :
    3 ≤ 𝒞.ncard := by
  classical
  let 𝒟 : Set (Set (Fin 2 → ℝ)) := (fun E ↦ (fun x : Fin 2 → ℝ ↦ x ∘ π) '' E) '' 𝒞
  have h𝒟 : TauCeti.IsCAD 2 𝒟 := (isCADForOrdering_iff π 𝒞).mp h𝒞
  have hcov : ∀ v : Fin 2 → ℝ, ∃ E ∈ 𝒞, v ∈ E := by
    intro v
    obtain ⟨_, ⟨⟨E, hE, rfl⟩, w, hw, hvw⟩, -⟩ := h𝒟.isPartition.2 (v ∘ π)
    have heq : w = v := by
      funext i
      have h := congrFun hvw (π.symm i)
      simpa using h
    exact ⟨E, hE, heq ▸ hw⟩
  obtain ⟨E₀, hE₀, hv₀⟩ := hcov ![0, 0]
  obtain ⟨E₁, hE₁, hv₁⟩ := hcov ![1, 0]
  obtain ⟨E₂, hE₂, hv₂⟩ := hcov ![0, 1]
  have h01 : E₀ ≠ E₁ := by
    intro heq
    have hs := TauCeti.signInvariant_def.mp (hsign E₀ hE₀) ![0, 0] hv₀ ![1, 0] (heq ▸ hv₁)
    simp only [eval_parabolaPoly, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    norm_num at hs
  have h02 : E₀ ≠ E₂ := by
    intro heq
    have hs := TauCeti.signInvariant_def.mp (hsign E₀ hE₀) ![0, 0] hv₀ ![0, 1] (heq ▸ hv₂)
    simp only [eval_parabolaPoly, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    norm_num at hs
  have h12 : E₁ ≠ E₂ := by
    intro heq
    have hs := TauCeti.signInvariant_def.mp (hsign E₁ hE₁) ![1, 0] hv₁ ![0, 1] (heq ▸ hv₂)
    simp only [eval_parabolaPoly, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    norm_num at hs
  have hsub : ({E₀, E₁, E₂} : Finset (Set (Fin 2 → ℝ))) ⊆ h𝒞.finite.toFinset := by
    intro E hE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    rw [Set.Finite.mem_toFinset]
    rcases hE with rfl | rfl | rfl <;> assumption
  have hcard3 : ({E₀, E₁, E₂} : Finset (Set (Fin 2 → ℝ))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  have hfin : h𝒞.finite.toFinset.card = 𝒞.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  calc
    3 = ({E₀, E₁, E₂} : Finset (Set (Fin 2 → ℝ))).card := hcard3.symm
    _ ≤ h𝒞.finite.toFinset.card := Finset.card_le_card hsub
    _ = 𝒞.ncard := hfin

private lemma isSemialgebraicStack_parabola_pos :
    let Cpos : Set (Fin 1 → ℝ) := {y | 0 < y 0}
    let θpos : Fin 2 → Cpos → ℝ :=
      fun i y ↦ if i = 0 then -Real.sqrt (y.1 0) else Real.sqrt (y.1 0)
    TauCeti.IsSemialgebraicStack Cpos θpos := by
  intro Cpos θpos
  have hcont0 : Continuous (θpos 0) :=
    (Real.continuous_sqrt.comp ((continuous_apply 0).comp continuous_subtype_val)).neg
  have hcont1 : Continuous (θpos 1) :=
    Real.continuous_sqrt.comp ((continuous_apply 0).comp continuous_subtype_val)
  have hcont : ∀ i : Fin 2, Continuous (θpos i) := fun i ↦ by
    fin_cases i
    · exact hcont0
    · exact hcont1
  have hmono : ∀ y : Cpos, StrictMono fun i : Fin 2 ↦ θpos i y := by
    intro y i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · have hpos : 0 < Real.sqrt (y.1 0) := Real.sqrt_pos.mpr y.2
      change -Real.sqrt (y.1 0) < Real.sqrt (y.1 0)
      linarith
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  have hYpos : TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | 0 < v 1} := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      TauCeti.isSemialgebraic_eval_lt (0 : MvPolynomial (Fin 2) ℝ) (X 1)
  have hXneg : TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | v 0 < 0} := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      TauCeti.isSemialgebraic_eval_lt (X 0 : MvPolynomial (Fin 2) ℝ) 0
  have hXpos : TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | 0 < v 0} := by
    simpa only [map_zero, MvPolynomial.eval_X] using
      TauCeti.isSemialgebraic_eval_lt (0 : MvPolynomial (Fin 2) ℝ) (X 0)
  have hEqCurve : TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | (v 0) ^ 2 = v 1} := by
    have hset : {x : Fin 2 → ℝ | MvPolynomial.eval x ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2) =
        MvPolynomial.eval x (X 1)} = {v : Fin 2 → ℝ | (v 0) ^ 2 = v 1} := by
      ext v; simp
    exact hset ▸ TauCeti.isSemialgebraic_eval_eq ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2) (X 1)
  have hLtCurve : TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | (v 0) ^ 2 < v 1} := by
    have hset : {x : Fin 2 → ℝ | MvPolynomial.eval x ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2) <
        MvPolynomial.eval x (X 1)} = {v : Fin 2 → ℝ | (v 0) ^ 2 < v 1} := by
      ext v; simp
    exact hset ▸ TauCeti.isSemialgebraic_eval_lt ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2) (X 1)
  have hGtCurve : TauCeti.IsSemialgebraic {v : Fin 2 → ℝ | v 1 < (v 0) ^ 2} := by
    have hset : {x : Fin 2 → ℝ | MvPolynomial.eval x (X 1 : MvPolynomial (Fin 2) ℝ) <
        MvPolynomial.eval x ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2)} =
        {v : Fin 2 → ℝ | v 1 < (v 0) ^ 2} := by
      ext v; simp
    exact hset ▸ TauCeti.isSemialgebraic_eval_lt (X 1 : MvPolynomial (Fin 2) ℝ) (X 0 ^ 2)
  refine ⟨hcont, hmono, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · -- Section 0: `y > 0 ∧ x < 0 ∧ x^2 = y`.
      have hset : TauCeti.cylinder Cpos '' TauCeti.sectionSet θpos 0 =
          {v : Fin 2 → ℝ | 0 < v 1} ∩ ({v : Fin 2 → ℝ | v 0 < 0} ∩
            {v : Fin 2 → ℝ | (v 0) ^ 2 = v 1}) := by
        ext v
        simp only [TauCeti.mem_image_cylinder, TauCeti.mem_sectionSet, Cpos, θpos,
          tail_zero_eq_one, ite_true, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hEq⟩
          have hspos : 0 < Real.sqrt (v 1) := Real.sqrt_pos.mpr hy
          refine ⟨hy, by linarith, ?_⟩
          rw [← hEq, neg_sq, Real.sq_sqrt hy.le]
        · rintro ⟨hy, hxneg, hsq⟩
          refine ⟨hy, ?_⟩
          have hs : Real.sqrt (v 1) = -v 0 := by
            rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hxneg]
          linarith
      exact hset ▸ hYpos.inter (hXneg.inter hEqCurve)
    · -- Section 1: `y > 0 ∧ 0 < x ∧ x^2 = y`.
      have hset : TauCeti.cylinder Cpos '' TauCeti.sectionSet θpos 1 =
          {v : Fin 2 → ℝ | 0 < v 1} ∩ ({v : Fin 2 → ℝ | 0 < v 0} ∩
            {v : Fin 2 → ℝ | (v 0) ^ 2 = v 1}) := by
        ext v
        simp only [TauCeti.mem_image_cylinder, TauCeti.mem_sectionSet, Cpos, θpos,
          tail_zero_eq_one, one_ne_zero, ite_false, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hEq⟩
          have hspos : 0 < Real.sqrt (v 1) := Real.sqrt_pos.mpr hy
          refine ⟨hy, by linarith, ?_⟩
          rw [← hEq, Real.sq_sqrt hy.le]
        · rintro ⟨hy, hxpos, hsq⟩
          refine ⟨hy, ?_⟩
          rw [← hsq, Real.sqrt_sq hxpos.le]
      exact hset ▸ hYpos.inter (hXpos.inter hEqCurve)
  · fin_cases j
    · -- Sector 0: `y > 0 ∧ x < 0 ∧ y < x^2`.
      have hset : TauCeti.cylinder Cpos '' TauCeti.sectorSet θpos 0 =
          {v : Fin 2 → ℝ | 0 < v 1} ∩ ({v : Fin 2 → ℝ | v 0 < 0} ∩
            {v : Fin 2 → ℝ | v 1 < (v 0) ^ 2}) := by
        ext v
        simp only [TauCeti.mem_image_cylinder, TauCeti.mem_sectorSet, Cpos, θpos,
          tail_zero_eq_one, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hy, -, hlt⟩
          have h0 : v 0 < -Real.sqrt (v 1) := by
            have := hlt 0 (by decide)
            simpa only [ite_true] using this
          have hspos : 0 < Real.sqrt (v 1) := Real.sqrt_pos.mpr hy
          refine ⟨hy, by linarith, ?_⟩
          have hsq : Real.sqrt (v 1) ^ 2 < (-v 0) ^ 2 := by nlinarith
          rw [Real.sq_sqrt hy.le, neg_sq] at hsq
          exact hsq
        · rintro ⟨hy, hxneg, hsq⟩
          have hspos : 0 < Real.sqrt (v 1) := Real.sqrt_pos.mpr hy
          have h0 : v 0 < -Real.sqrt (v 1) := by
            have : Real.sqrt (v 1) < -v 0 := by
              rw [Real.sqrt_lt' (by linarith)]
              simpa [neg_sq] using hsq
            linarith
          refine ⟨hy, fun i hi ↦ absurd hi (Fin.not_lt_zero _), fun i _ ↦ ?_⟩
          fin_cases i
          · change v 0 < -Real.sqrt (v 1); linarith
          · change v 0 < Real.sqrt (v 1); linarith
      exact hset ▸ hYpos.inter (hXneg.inter hGtCurve)
    · -- Sector 1: `y > 0 ∧ x^2 < y`.
      have hset : TauCeti.cylinder Cpos '' TauCeti.sectorSet θpos 1 =
          {v : Fin 2 → ℝ | 0 < v 1} ∩ {v : Fin 2 → ℝ | (v 0) ^ 2 < v 1} := by
        ext v
        simp only [TauCeti.mem_image_cylinder, TauCeti.mem_sectorSet, Cpos, θpos,
          tail_zero_eq_one, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hgt, hlt⟩
          have h0 : -Real.sqrt (v 1) < v 0 := by
            have := hgt 0 (by decide)
            simpa only [ite_true] using this
          have h1 : v 0 < Real.sqrt (v 1) := by
            have := hlt 1 (by decide)
            simpa only [one_ne_zero, ite_false] using this
          refine ⟨hy, ?_⟩
          have hsq : (v 0) ^ 2 < Real.sqrt (v 1) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt hy.le] at hsq
        · rintro ⟨hy, hsq⟩
          have habs : |v 0| < Real.sqrt (v 1) := by
            rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
            exact hsq
          have hb := abs_lt.mp habs
          refine ⟨hy, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · fin_cases i
            · change -Real.sqrt (v 1) < v 0; linarith [hb.1]
            · exact absurd hi (by decide)
          · fin_cases i
            · exact absurd hi (by decide)
            · change v 0 < Real.sqrt (v 1); linarith [hb.2]
      exact hset ▸ hYpos.inter hLtCurve
    · -- Sector 2: `y > 0 ∧ 0 < x ∧ y < x^2`.
      have hset : TauCeti.cylinder Cpos '' TauCeti.sectorSet θpos 2 =
          {v : Fin 2 → ℝ | 0 < v 1} ∩ ({v : Fin 2 → ℝ | 0 < v 0} ∩
            {v : Fin 2 → ℝ | v 1 < (v 0) ^ 2}) := by
        ext v
        simp only [TauCeti.mem_image_cylinder, TauCeti.mem_sectorSet, Cpos, θpos,
          tail_zero_eq_one, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hgt, -⟩
          have h1 : Real.sqrt (v 1) < v 0 := by
            have := hgt 1 (by decide)
            simpa only [one_ne_zero, ite_false] using this
          have hspos : 0 < Real.sqrt (v 1) := Real.sqrt_pos.mpr hy
          refine ⟨hy, by linarith, ?_⟩
          have hsq : Real.sqrt (v 1) ^ 2 < (v 0) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt hy.le] at hsq
        · rintro ⟨hy, hxpos, hsq⟩
          have hspos : 0 < Real.sqrt (v 1) := Real.sqrt_pos.mpr hy
          have h1 : Real.sqrt (v 1) < v 0 := (Real.sqrt_lt' hxpos).mpr hsq
          refine ⟨hy, fun i _ ↦ ?_, fun i hi ↦ absurd hi (not_le_of_gt (Fin.castSucc_lt_last i))⟩
          fin_cases i
          · change -Real.sqrt (v 1) < v 0; linarith
          · change Real.sqrt (v 1) < v 0; linarith
      exact hset ▸ hYpos.inter (hXpos.inter hGtCurve)

/-- **Figure 1 (right, `main.tex:78`)**: under variable ordering `x ≻ y` (`Equiv.refl (Fin 2)`),
there exists a sign-invariant CAD of `ℝ^2` for `x^2 - y` having exactly 9 cells (1 over `y < 0`,
3 over `y = 0`, and 5 over `y > 0`). -/
theorem exists_isCAD_parabola_x_gt_y :
    ∃ 𝒞, IsCADForOrdering (Equiv.refl (Fin 2)) 𝒞 ∧
      (∀ E ∈ 𝒞, TauCeti.SignInvariant (fun v ↦ MvPolynomial.eval v parabolaPoly) E) ∧
      𝒞.ncard = 9 := by
  classical
  let c₀ : Fin 1 → ℝ := fun _ ↦ 0
  have hc₀ : StrictMono c₀ := fun a b h ↦ absurd (Subsingleton.elim a b) h.ne
  let 𝒟₁ : Set (Set (Fin 1 → ℝ)) :=
    TauCeti.stackCells (univ : Set (Fin 0 → ℝ)) fun i _ ↦ c₀ i
  have h𝒟₁ : TauCeti.IsCAD 1 𝒟₁ := TauCeti.isCAD_stackCells_const hc₀
  let Cneg : Set (Fin 1 → ℝ) := {y | y 0 < 0}
  let Czero : Set (Fin 1 → ℝ) := {y | y 0 = 0}
  let Cpos : Set (Fin 1 → ℝ) := {y | 0 < y 0}
  have hCneg_eq : TauCeti.cylinder (univ : Set (Fin 0 → ℝ)) ''
      TauCeti.sectorSet (fun (i : Fin 1) (_ : (univ : Set (Fin 0 → ℝ))) ↦ c₀ i) 0 = Cneg := by
    ext y
    rw [TauCeti.mem_image_cylinder]
    simp [TauCeti.mem_sectorSet, Cneg, c₀]
  have hCzero_eq : TauCeti.cylinder (univ : Set (Fin 0 → ℝ)) ''
      TauCeti.sectionSet (fun (i : Fin 1) (_ : (univ : Set (Fin 0 → ℝ))) ↦ c₀ i) 0 = Czero := by
    ext y
    rw [TauCeti.mem_image_cylinder]
    simp [TauCeti.mem_sectionSet, Czero, c₀, eq_comm]
  have hCpos_eq : TauCeti.cylinder (univ : Set (Fin 0 → ℝ)) ''
      TauCeti.sectorSet (fun (i : Fin 1) (_ : (univ : Set (Fin 0 → ℝ))) ↦ c₀ i) 1 = Cpos := by
    ext y
    rw [TauCeti.mem_image_cylinder]
    simp [TauCeti.mem_sectorSet, Cpos, c₀]
  have hCneg : Cneg ∈ 𝒟₁ := hCneg_eq ▸ TauCeti.image_cylinder_sectorSet_mem_stackCells 0
  have hCzero : Czero ∈ 𝒟₁ := hCzero_eq ▸ TauCeti.image_cylinder_sectionSet_mem_stackCells 0
  have hCpos : Cpos ∈ 𝒟₁ := hCpos_eq ▸ TauCeti.image_cylinder_sectorSet_mem_stackCells 1
  have h𝒟₁_eq : 𝒟₁ = {Cneg, Czero, Cpos} := by
    ext C
    constructor
    · intro hC
      rcases TauCeti.mem_stackCells.mp hC with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · fin_cases i
        exact Or.inr (Or.inl hCzero_eq)
      · fin_cases j
        · exact Or.inl hCneg_eq
        · exact Or.inr (Or.inr hCpos_eq)
    · rintro (rfl | rfl | rfl)
      exacts [hCneg, hCzero, hCpos]
  have hstack (C : Set (Fin 1 → ℝ)) :
      ∃ k, ∃ θ : Fin k → C → ℝ, C ∈ 𝒟₁ →
        TauCeti.IsSemialgebraicStack C θ ∧
        (C = Cneg → k = 0) ∧ (C = Czero → k = 1) ∧ (C = Cpos → k = 2) ∧
        ∀ E ∈ TauCeti.stackCells C θ,
          TauCeti.SignInvariant (fun v ↦ MvPolynomial.eval v parabolaPoly) E := by
    by_cases h1 : C = Cneg
    · subst h1
      refine ⟨0, Fin.elim0, fun hC ↦ ⟨?_, fun _ ↦ rfl, ?_, ?_, fun E hE ↦ ?_⟩⟩
      · convert TauCeti.isSemialgebraicStack_eval (h𝒟₁.isSemialgebraic hC)
            (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) ℝ) (fun _ _ i ↦ i.elim0)
      · intro hEq
        have : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Czero := hEq ▸ (show (-1 : ℝ) < 0 by norm_num)
        simp [Czero] at this
      · intro hEq
        have : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Cpos := hEq ▸ (show (-1 : ℝ) < 0 by norm_num)
        simp [Cpos] at this
        linarith
      · rw [TauCeti.signInvariant_def]
        intro v₁ hv₁ v₂ hv₂
        have hy₁ : v₁ 1 < 0 := by
          have := TauCeti.image_tail_of_mem_stackCells (fun _ i ↦ i.elim0) hE
          have hmem : Fin.tail v₁ ∈ Cneg := this ▸ Set.mem_image_of_mem _ hv₁
          exact hmem
        have hy₂ : v₂ 1 < 0 := by
          have := TauCeti.image_tail_of_mem_stackCells (fun _ i ↦ i.elim0) hE
          have hmem : Fin.tail v₂ ∈ Cneg := this ▸ Set.mem_image_of_mem _ hv₂
          exact hmem
        have hp₁ : 0 < (v₁ 0) ^ 2 - v₁ 1 := by nlinarith
        have hp₂ : 0 < (v₂ 0) ^ 2 - v₂ 1 := by nlinarith
        rw [eval_parabolaPoly, eval_parabolaPoly, sign_pos hp₁, sign_pos hp₂]
    · by_cases h2 : C = Czero
      · subst h2
        refine ⟨1, fun _ _ ↦ 0, fun hC ↦ ⟨?_, fun h ↦ (h1 h).elim, fun _ ↦ rfl, ?_, fun E hE ↦ ?_⟩⟩
        · simpa using TauCeti.isSemialgebraicStack_eval (h𝒟₁.isSemialgebraic hC)
            (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) ℝ))
            (fun _ _ a b h ↦ absurd (Subsingleton.elim a b) h.ne)
        · intro hEq
          have : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Cpos := hEq ▸ (show (0 : ℝ) = 0 from rfl)
          simp [Cpos] at this
        · rcases TauCeti.mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · rw [TauCeti.signInvariant_def]
            rintro _ ⟨⟨⟨y₁, hy₁⟩, t₁⟩, h₁', rfl⟩ _ ⟨⟨⟨y₂, hy₂⟩, t₂⟩, h₂', rfl⟩
            rw [TauCeti.mem_sectionSet] at h₁' h₂'
            dsimp only at h₁' h₂'
            have hy₁' : y₁ 0 = 0 := hy₁
            have hy₂' : y₂ 0 = 0 := hy₂
            simp only [eval_parabolaPoly, TauCeti.cylinder_apply_zero, cylinder_apply_one,
              ← h₁', ← h₂', hy₁', hy₂']
          · rw [TauCeti.signInvariant_def]
            rintro _ ⟨⟨⟨y₁, hy₁⟩, t₁⟩, h₁', rfl⟩ _ ⟨⟨⟨y₂, hy₂⟩, t₂⟩, h₂', rfl⟩
            rw [TauCeti.mem_sectorSet] at h₁' h₂'
            have hy₁' : y₁ 0 = 0 := hy₁
            have hy₂' : y₂ 0 = 0 := hy₂
            have hne₁ : t₁ ≠ 0 := by
              fin_cases j
              · exact ne_of_lt (h₁'.2 0 le_rfl)
              · exact ne_of_gt (h₁'.1 0 (by decide))
            have hne₂ : t₂ ≠ 0 := by
              fin_cases j
              · exact ne_of_lt (h₂'.2 0 le_rfl)
              · exact ne_of_gt (h₂'.1 0 (by decide))
            simp only [eval_parabolaPoly, TauCeti.cylinder_apply_zero, cylinder_apply_one,
              hy₁', hy₂', sub_zero]
            rw [sign_pos (sq_pos_of_ne_zero hne₁), sign_pos (sq_pos_of_ne_zero hne₂)]
      · by_cases h3 : C = Cpos
        · subst h3
          let θpos : Fin 2 → Cpos → ℝ :=
            fun i y ↦ if i = 0 then -Real.sqrt (y.1 0) else Real.sqrt (y.1 0)
          refine ⟨2, θpos, fun _ ↦
            ⟨isSemialgebraicStack_parabola_pos, fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim,
              fun _ ↦ rfl, fun E hE ↦ ?_⟩⟩
          rcases TauCeti.mem_stackCells.mp hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · rw [TauCeti.signInvariant_def]
            rintro _ ⟨⟨⟨y₁, hy₁⟩, t₁⟩, h₁', rfl⟩ _ ⟨⟨⟨y₂, hy₂⟩, t₂⟩, h₂', rfl⟩
            rw [TauCeti.mem_sectionSet] at h₁' h₂'
            dsimp only at h₁' h₂'
            have hy₁' : 0 < y₁ 0 := hy₁
            have hy₂' : 0 < y₂ 0 := hy₂
            simp only [eval_parabolaPoly, TauCeti.cylinder_apply_zero, cylinder_apply_one,
              ← h₁', ← h₂']
            fin_cases i
            · simp [θpos, Real.sq_sqrt hy₁'.le, Real.sq_sqrt hy₂'.le]
            · simp [θpos, Real.sq_sqrt hy₁'.le, Real.sq_sqrt hy₂'.le]
          · fin_cases j
            · rw [TauCeti.signInvariant_def]
              rintro _ ⟨⟨⟨y₁, hy₁⟩, t₁⟩, h₁', rfl⟩ _ ⟨⟨⟨y₂, hy₂⟩, t₂⟩, h₂', rfl⟩
              rw [TauCeti.mem_sectorSet] at h₁' h₂'
              have hy₁' : 0 < y₁ 0 := hy₁
              have hy₂' : 0 < y₂ 0 := hy₂
              have hx₁ : t₁ < -Real.sqrt (y₁ 0) := by simpa [θpos] using h₁'.2 0 (by decide)
              have hx₂ : t₂ < -Real.sqrt (y₂ 0) := by simpa [θpos] using h₂'.2 0 (by decide)
              have hs₁ : 0 < Real.sqrt (y₁ 0) := Real.sqrt_pos.mpr hy₁'
              have hs₂ : 0 < Real.sqrt (y₂ 0) := Real.sqrt_pos.mpr hy₂'
              have hp₁ : 0 < t₁ ^ 2 - y₁ 0 := by
                have := Real.sq_sqrt hy₁'.le
                nlinarith
              have hp₂ : 0 < t₂ ^ 2 - y₂ 0 := by
                have := Real.sq_sqrt hy₂'.le
                nlinarith
              simp only [eval_parabolaPoly, TauCeti.cylinder_apply_zero, cylinder_apply_one]
              rw [sign_pos hp₁, sign_pos hp₂]
            · rw [TauCeti.signInvariant_def]
              rintro _ ⟨⟨⟨y₁, hy₁⟩, t₁⟩, h₁', rfl⟩ _ ⟨⟨⟨y₂, hy₂⟩, t₂⟩, h₂', rfl⟩
              rw [TauCeti.mem_sectorSet] at h₁' h₂'
              have hy₁' : 0 < y₁ 0 := hy₁
              have hy₂' : 0 < y₂ 0 := hy₂
              have hl₁ : -Real.sqrt (y₁ 0) < t₁ := by simpa [θpos] using h₁'.1 0 (by decide)
              have hr₁ : t₁ < Real.sqrt (y₁ 0) := by simpa [θpos] using h₁'.2 1 (by decide)
              have hl₂ : -Real.sqrt (y₂ 0) < t₂ := by simpa [θpos] using h₂'.1 0 (by decide)
              have hr₂ : t₂ < Real.sqrt (y₂ 0) := by simpa [θpos] using h₂'.2 1 (by decide)
              have hn₁ : t₁ ^ 2 - y₁ 0 < 0 := by
                have := Real.sq_sqrt hy₁'.le
                nlinarith
              have hn₂ : t₂ ^ 2 - y₂ 0 < 0 := by
                have := Real.sq_sqrt hy₂'.le
                nlinarith
              simp only [eval_parabolaPoly, TauCeti.cylinder_apply_zero, cylinder_apply_one]
              rw [sign_neg hn₁, sign_neg hn₂]
            · rw [TauCeti.signInvariant_def]
              rintro _ ⟨⟨⟨y₁, hy₁⟩, t₁⟩, h₁', rfl⟩ _ ⟨⟨⟨y₂, hy₂⟩, t₂⟩, h₂', rfl⟩
              rw [TauCeti.mem_sectorSet] at h₁' h₂'
              have hy₁' : 0 < y₁ 0 := hy₁
              have hy₂' : 0 < y₂ 0 := hy₂
              have hx₁ : Real.sqrt (y₁ 0) < t₁ := by simpa [θpos] using h₁'.1 1 (by decide)
              have hx₂ : Real.sqrt (y₂ 0) < t₂ := by simpa [θpos] using h₂'.1 1 (by decide)
              have hs₁ : 0 < Real.sqrt (y₁ 0) := Real.sqrt_pos.mpr hy₁'
              have hs₂ : 0 < Real.sqrt (y₂ 0) := Real.sqrt_pos.mpr hy₂'
              have hp₁ : 0 < t₁ ^ 2 - y₁ 0 := by
                have := Real.sq_sqrt hy₁'.le
                nlinarith
              have hp₂ : 0 < t₂ ^ 2 - y₂ 0 := by
                have := Real.sq_sqrt hy₂'.le
                nlinarith
              simp only [eval_parabolaPoly, TauCeti.cylinder_apply_zero, cylinder_apply_one]
              rw [sign_pos hp₁, sign_pos hp₂]
        · exact ⟨0, Fin.elim0, fun hC ↦ by
            rw [h𝒟₁_eq] at hC
            rcases hC with rfl | rfl | rfl
            exacts [(h1 rfl).elim, (h2 rfl).elim, (h3 rfl).elim]⟩
  choose k θ hθ using hstack
  let 𝒞 := ⋃ C ∈ 𝒟₁, TauCeti.stackCells C (θ C)
  have h𝒞 : TauCeti.IsCAD 2 𝒞 := TauCeti.IsCAD.succ k θ h𝒟₁ (fun C hC ↦ (hθ C hC).1)
  refine ⟨𝒞, (isCADForOrdering_refl_iff 𝒞).mpr h𝒞, ?_, ?_⟩
  · intro E hE
    obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.mp hE
    exact (hθ C hC).2.2.2.2 E hEC
  · rw [ncard_biUnion_stackCells_eq_sum h𝒟₁ k θ (fun C hC ↦ (hθ C hC).1)]
    have hfin : h𝒟₁.finite.toFinset = {Cneg, Czero, Cpos} := by
      ext C
      simp [h𝒟₁_eq]
    have hne1 : Cneg ≠ Czero := by
      intro h
      have : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Czero := h ▸ (show (-1 : ℝ) < 0 by norm_num)
      simp [Czero] at this
    have hne2 : Cneg ≠ Cpos := by
      intro h
      have : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Cpos := h ▸ (show (-1 : ℝ) < 0 by norm_num)
      simp [Cpos] at this
      linarith
    have hne3 : Czero ≠ Cpos := by
      intro h
      have : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Cpos := h ▸ (show (0 : ℝ) = 0 from rfl)
      simp [Cpos] at this
    rw [hfin, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    have hkneg : k Cneg = 0 := (hθ Cneg hCneg).2.1 rfl
    have hkzero : k Czero = 1 := (hθ Czero hCzero).2.2.1 rfl
    have hkpos : k Cpos = 2 := (hθ Cpos hCpos).2.2.2.1 rfl
    rw [hkneg, hkzero, hkpos]
    norm_num

/-- **Optimality of 9 cells under `x ≻ y` (`fig:importanceordering`, `main.tex:71-79`)**:
every sign-invariant CAD of `ℝ^2` for `x^2 - y` under variable ordering `x ≻ y` has at least 9
cells (three times the 3-cell CAD under `y ≻ x`). -/
theorem nine_le_ncard_parabola_x_gt_y {𝒞 : Set (Set (Fin 2 → ℝ))}
    (h𝒞 : IsCADForOrdering (Equiv.refl (Fin 2)) 𝒞)
    (hsign : ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun v ↦ MvPolynomial.eval v parabolaPoly) E) :
    9 ≤ 𝒞.ncard := by
  classical
  have hCAD : TauCeti.IsCAD 2 𝒞 := (isCADForOrdering_refl_iff 𝒞).mp h𝒞
  cases hCAD with
  | @succ _ 𝒟 k θ h𝒟 hθ =>
    have hcov𝒟 : ∀ y : Fin 1 → ℝ, ∃ C ∈ 𝒟, y ∈ C := fun y ↦ by
      obtain ⟨C, ⟨hC, hin⟩, -⟩ := h𝒟.isPartition.2 y
      exact ⟨C, hC, hin⟩
    obtain ⟨Cneg, hCneg, hyneg⟩ := hcov𝒟 (fun _ ↦ -1)
    obtain ⟨Czero, hCzero, hyzero⟩ := hcov𝒟 (fun _ ↦ 0)
    obtain ⟨Cpos, hCpos, hypos⟩ := hcov𝒟 (fun _ ↦ 1)
    -- Helper: any point over `C ∈ 𝒟` lies in some cell of `stackCells C (θ C)`.
    have hstack_cov : ∀ (C : Set (Fin 1 → ℝ)) (hC : C ∈ 𝒟) (x : ℝ) (y : Fin 1 → ℝ),
        y ∈ C → ∃ E ∈ TauCeti.stackCells C (θ C), Fin.cons x y ∈ E := by
      intro C hC x y hy
      have hU := TauCeti.sUnion_stackCells (C := C) (θ := θ C)
        (fun z ↦ (hθ C hC).strictMono z |>.monotone)
      have hmem : Fin.cons x y ∈ ⋃₀ TauCeti.stackCells C (θ C) := by
        rw [hU]
        simpa using hy
      exact Set.mem_sUnion.mp hmem
    -- Distinctness of `Cneg`, `Czero`, `Cpos`.
    have hne_nz : Cneg ≠ Czero := by
      intro hEq
      obtain ⟨E, hE, h00⟩ := hstack_cov Czero hCzero 0 (fun _ ↦ 0) hyzero
      have htail := TauCeti.image_tail_of_mem_stackCells (hθ Czero hCzero).strictMono hE
      have hmem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Fin.tail '' E := by
        rw [htail, ← hEq]
        exact hyneg
      obtain ⟨v, hv, hvtail⟩ := hmem
      have hs := TauCeti.signInvariant_def.mp
        (hsign E (Set.mem_iUnion₂.mpr ⟨Czero, hCzero, hE⟩))
        (Fin.cons 0 (fun _ ↦ 0)) h00 v hv
      have hv1 : v 1 = -1 := congrFun hvtail 0
      have hpos : 0 < (v 0) ^ 2 - v 1 := by nlinarith
      simp only [eval_parabolaPoly, Fin.cons_zero] at hs
      rw [sign_pos hpos] at hs
      norm_num at hs
    have hne_np : Cneg ≠ Cpos := by
      intro hEq
      obtain ⟨E, hE, h01⟩ := hstack_cov Cpos hCpos 0 (fun _ ↦ 1) hypos
      have htail := TauCeti.image_tail_of_mem_stackCells (hθ Cpos hCpos).strictMono hE
      have hmem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ Fin.tail '' E := by
        rw [htail, ← hEq]
        exact hyneg
      obtain ⟨v, hv, hvtail⟩ := hmem
      have hs := TauCeti.signInvariant_def.mp
        (hsign E (Set.mem_iUnion₂.mpr ⟨Cpos, hCpos, hE⟩))
        (Fin.cons 0 (fun _ ↦ 1)) h01 v hv
      have hv1 : v 1 = -1 := congrFun hvtail 0
      have hpos : 0 < (v 0) ^ 2 - v 1 := by nlinarith
      simp only [eval_parabolaPoly, Fin.cons_zero] at hs
      rw [sign_pos hpos] at hs
      norm_num at hs
    have hne_zp : Czero ≠ Cpos := by
      intro hEq
      obtain ⟨E, hE, h01⟩ := hstack_cov Cpos hCpos 0 (fun _ ↦ 1) hypos
      have htail := TauCeti.image_tail_of_mem_stackCells (hθ Cpos hCpos).strictMono hE
      have hmem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ Fin.tail '' E := by
        rw [htail, ← hEq]
        exact hyzero
      obtain ⟨v, hv, hvtail⟩ := hmem
      have hs := TauCeti.signInvariant_def.mp
        (hsign E (Set.mem_iUnion₂.mpr ⟨Cpos, hCpos, hE⟩))
        (Fin.cons 0 (fun _ ↦ 1)) h01 v hv
      have hv1 : v 1 = 0 := congrFun hvtail 0
      have hnn : 0 ≤ (v 0) ^ 2 - v 1 := by nlinarith
      simp only [eval_parabolaPoly, Fin.cons_zero] at hs
      norm_num at hs
      rcases eq_or_lt_of_le hnn with h0 | hp
      · rw [← h0, sign_zero] at hs
        exact absurd hs (by decide)
      · rw [sign_pos hp] at hs
        exact absurd hs (by decide)
    -- Lower bound on stack size over `Czero`: at least 3 cells (points `-1, 0, 1` over `y = 0`).
    have hcard_zero : 3 ≤ 2 * k Czero + 1 := by
      obtain ⟨Em, hEm, hvm⟩ := hstack_cov Czero hCzero (-1) (fun _ ↦ 0) hyzero
      obtain ⟨Ez, hEz, hvz⟩ := hstack_cov Czero hCzero 0 (fun _ ↦ 0) hyzero
      obtain ⟨Ep, hEp, hvp⟩ := hstack_cov Czero hCzero 1 (fun _ ↦ 0) hyzero
      have hmz : Em ≠ Ez := by
        intro hEq
        have hs := TauCeti.signInvariant_def.mp
          (hsign Em (Set.mem_iUnion₂.mpr ⟨Czero, hCzero, hEm⟩))
          (Fin.cons (-1) (fun _ ↦ 0)) hvm (Fin.cons 0 (fun _ ↦ 0)) (hEq ▸ hvz)
        simp [eval_parabolaPoly] at hs
      have hzp : Ez ≠ Ep := by
        intro hEq
        have hs := TauCeti.signInvariant_def.mp
          (hsign Ez (Set.mem_iUnion₂.mpr ⟨Czero, hCzero, hEz⟩))
          (Fin.cons 0 (fun _ ↦ 0)) hvz (Fin.cons 1 (fun _ ↦ 0)) (hEq ▸ hvp)
        simp [eval_parabolaPoly] at hs
      have hmp : Em ≠ Ep := by
        intro hEq
        have hord := TauCeti.ordConnected_setOf_cons_mem_of_mem_stackCells hEm (fun _ ↦ 0)
        have h0in : Fin.cons (0 : ℝ) (fun _ ↦ 0) ∈ Em :=
          hord.out hvm (hEq ▸ hvp) ⟨by norm_num, by norm_num⟩
        have hs := TauCeti.signInvariant_def.mp
          (hsign Em (Set.mem_iUnion₂.mpr ⟨Czero, hCzero, hEm⟩))
          (Fin.cons (-1) (fun _ ↦ 0)) hvm (Fin.cons 0 (fun _ ↦ 0)) h0in
        simp [eval_parabolaPoly] at hs
      have hsub : ({Em, Ez, Ep} : Finset (Set (Fin 2 → ℝ))) ⊆
          (TauCeti.finite_stackCells Czero (θ Czero)).toFinset := by
        intro E hE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rw [Set.Finite.mem_toFinset]
        rcases hE with rfl | rfl | rfl <;> assumption
      have h3 : ({Em, Ez, Ep} : Finset (Set (Fin 2 → ℝ))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hmz, hmp]),
          Finset.card_insert_of_notMem (by simp [hzp]), Finset.card_singleton]
      have hsc : (TauCeti.finite_stackCells Czero (θ Czero)).toFinset.card = 2 * k Czero + 1 := by
        rw [← Set.ncard_coe_finset]
        simp only [Set.Finite.coe_toFinset]
        exact ncard_stackCells_eq (h𝒟.isConnected hCzero).nonempty (hθ Czero hCzero).strictMono
      calc
        3 = ({Em, Ez, Ep} : Finset (Set (Fin 2 → ℝ))).card := h3.symm
        _ ≤ (TauCeti.finite_stackCells Czero (θ Czero)).toFinset.card := Finset.card_le_card hsub
        _ = 2 * k Czero + 1 := hsc
    -- Lower bound on stack size over `Cpos`: at least 5 cells (`-2, -1, 0, 1, 2` over `y = 1`).
    have hcard_pos : 5 ≤ 2 * k Cpos + 1 := by
      let pts : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
      have hcells : ∀ i : Fin 5, ∃ E ∈ TauCeti.stackCells Cpos (θ Cpos),
          Fin.cons (pts i) (fun _ ↦ 1) ∈ E := fun i ↦
        hstack_cov Cpos hCpos (pts i) (fun _ ↦ 1) hypos
      choose cell hcell_mem hcell_in using hcells
      have hinj : Function.Injective cell := by
        intro i j hEq
        by_contra hne
        wlog hlt : i.val < j.val generalizing i j
        · exact this hEq.symm (Ne.symm hne)
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h ↦ hne (Fin.ext h.symm)))
        have hord := TauCeti.ordConnected_setOf_cons_mem_of_mem_stackCells (hcell_mem i) (fun _ ↦ 1)
        have hsi := fun a b ha hb ↦ TauCeti.signInvariant_def.mp
          (hsign (cell i) (Set.mem_iUnion₂.mpr ⟨Cpos, hCpos, hcell_mem i⟩))
          (Fin.cons a (fun _ ↦ 1)) ha (Fin.cons b (fun _ ↦ 1)) hb
        -- Show `cell i` cannot contain both `pts i` and `pts j`.
        have hpi : Fin.cons (pts i) (fun _ ↦ 1) ∈ cell i := hcell_in i
        have hpj : Fin.cons (pts j) (fun _ ↦ 1) ∈ cell i := hEq ▸ hcell_in j
        fin_cases i <;> fin_cases j <;> dsimp only at hlt
        · exact absurd hlt (by omega)
        · have hs := hsi (-2) (-1) hpi hpj; simp [eval_parabolaPoly] at hs
        · have hs := hsi (-2) 0 hpi hpj; simp [eval_parabolaPoly] at hs
        · have hs := hsi (-2) 1 hpi hpj; simp [eval_parabolaPoly] at hs
        · have h0in : Fin.cons (0 : ℝ) (fun _ ↦ 1) ∈ cell 0 :=
            hord.out hpi hpj ⟨by norm_num [pts], by norm_num [pts]⟩
          have hs := hsi (-2) 0 hpi h0in; simp [eval_parabolaPoly] at hs
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · have hs := hsi (-1) 0 hpi hpj; simp [eval_parabolaPoly] at hs
        · have h0in : Fin.cons (0 : ℝ) (fun _ ↦ 1) ∈ cell 1 :=
            hord.out hpi hpj ⟨by norm_num [pts], by norm_num [pts]⟩
          have hs := hsi (-1) 0 hpi h0in; simp [eval_parabolaPoly] at hs
        · have hs := hsi (-1) 2 hpi hpj; simp [eval_parabolaPoly] at hs
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · have hs := hsi 0 1 hpi hpj; simp [eval_parabolaPoly] at hs
        · have hs := hsi 0 2 hpi hpj; simp [eval_parabolaPoly] at hs
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · have hs := hsi 1 2 hpi hpj; simp [eval_parabolaPoly] at hs
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
        · exact absurd hlt (by omega)
      have hsub : Finset.univ.image cell ⊆ (TauCeti.finite_stackCells Cpos (θ Cpos)).toFinset := by
        intro E hE
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hE
        exact (Set.Finite.mem_toFinset _).mpr (hcell_mem i)
      have hsc : (TauCeti.finite_stackCells Cpos (θ Cpos)).toFinset.card = 2 * k Cpos + 1 := by
        rw [← Set.ncard_coe_finset]
        simp only [Set.Finite.coe_toFinset]
        exact ncard_stackCells_eq (h𝒟.isConnected hCpos).nonempty (hθ Cpos hCpos).strictMono
      calc
        5 = (Finset.univ : Finset (Fin 5)).card := by simp
        _ = (Finset.univ.image cell).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (TauCeti.finite_stackCells Cpos (θ Cpos)).toFinset.card := Finset.card_le_card hsub
        _ = 2 * k Cpos + 1 := hsc
    -- Sum over `{Cneg, Czero, Cpos} ⊆ h𝒟.finite.toFinset`.
    rw [ncard_biUnion_stackCells_eq_sum h𝒟 k θ hθ]
    have hsub3 : ({Cneg, Czero, Cpos} : Finset (Set (Fin 1 → ℝ))) ⊆ h𝒟.finite.toFinset := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rw [Set.Finite.mem_toFinset]
      rcases hC with rfl | rfl | rfl <;> assumption
    have hsum3 : ∑ C ∈ ({Cneg, Czero, Cpos} : Finset (Set (Fin 1 → ℝ))), (2 * k C + 1) =
        (2 * k Cneg + 1) + (2 * k Czero + 1) + (2 * k Cpos + 1) := by
      rw [Finset.sum_insert (by simp [hne_nz, hne_np]),
        Finset.sum_insert (by simp [hne_zp]), Finset.sum_singleton]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun C ↦ 2 * k C + 1) hsub3
    rw [hsum3] at hle
    omega

end Papers.arxiv_2206_13480
