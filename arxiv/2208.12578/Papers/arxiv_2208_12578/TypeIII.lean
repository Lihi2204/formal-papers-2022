module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.TypeIIICases

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Type III Surfaces of Revolution: Main Classification Theorem

Converse directions, Theorem 3, and minimal profile integration (`a₀ s³ + b₀`)
for the reparametrized `(4.43)` Type III surface of revolution `typeIIIParam k` under
`lorentzMPPSign` in `arXiv:2208.12578v1` (Section 3, Type III, lines 1889--2085).

## Main declarations

- `typeIII_minimal_implies_coordFiniteTypeIII`
- `typeIII_pseudosphere_deriv_neg`, `typeIII_pseudosphere_implies_coordFiniteTypeIII`
- `typeIII_hyperbolicSpace_deriv_pos`, `typeIII_hyperbolicSpace_implies_coordFiniteTypeIII`
- `typeIII_coordFiniteTypeIII_iff` (Theorem 3, for `typeIIIParam k`)
- `typeIII_minimal_profile`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 1889--2085):
  - Theorem 3 for `(4.43)`: `typeIII_coordFiniteTypeIII_iff`
  - Minimal Type III profile integration (`k(s) = a₀ s³ + b₀`): `typeIII_minimal_profile`

## Formalization notes

Theorem 3 holds across both causal branches (`k' > 0` spacelike, giving minimal or
`H²(0, c)` with `Δ^{III} x = -2 x`, and `k' < 0` timelike, giving minimal or `S²₁(0, c)` with
`Δ^{III} x = 2 x`); `S²₁(0, c)` (`c ≠ 0`) cannot occur when `k' > 0`
(`typeIII_pos_no_pseudosphere`). See `Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

private lemma contDiffOn_diffAt {n : WithTop ℕ∞} {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioo a b)) (hn : n ≠ 0) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ h s :=
  (hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn

private lemma contDiffOn_deriv_diffAt {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv h) s := by
  have h1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_diffAt h1 (by norm_num) hs

private lemma contDiffOn_deriv2_diffAt {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv (deriv k)) s := by
  have hk1 : ContDiffOn ℝ 2 (deriv k) (Set.Ioo a b) :=
    hk.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_deriv_diffAt hk1 hs

/-! ### 1. Converse Directions and Theorem 3 for `typeIIIParam` -/

/-- Every non-parabolic minimal `typeIIIParam k` satisfies `Δ^{III} x = 0`, hence is of
coordinate finite `III`-type. -/
theorem typeIII_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨σ, hσ, hk'⟩ := typeIIIParam_nonparabolic_sigma hJne hk hnp
  have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hode : ∀ s ∈ Set.Ioo a b, s * deriv (deriv k) s - 2 * deriv k s = 0 := by
    intro s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rwa [typeIIIParam_meanCurv_eq_zero_iff hσ hk hs (hne s hs).1 (hk' s hs) θ₀] at hH0
  have hW0 : ∀ s ∈ Set.Ioo a b, typeIIIW k s = 0 := by
    intro s hs
    have hk1_d := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).hasDerivAt
    have hk2_d := (contDiffOn_deriv2_diffAt hk hs).hasDerivAt
    have hd := ((hasDerivAt_id' s).fun_mul hk2_d).fun_sub (hk1_d.const_mul 2)
    have hev : (fun t ↦ t * deriv (deriv k) t - 2 * deriv k t) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hode
    have h0 := hd.deriv
    rw [hev.deriv_eq, deriv_const] at h0
    have hsk3 : s * deriv (deriv (deriv k)) s = deriv (deriv k) s := by linarith
    have hnum : s * (2 * deriv k s * deriv (deriv (deriv k)) s - deriv (deriv k) s ^ 2) = 0 := by
      calc s * (2 * deriv k s * deriv (deriv (deriv k)) s - deriv (deriv k) s ^ 2)
          = 2 * deriv k s * (s * deriv (deriv (deriv k)) s) - s * deriv (deriv k) s ^ 2 := by ring
        _ = 2 * deriv k s * deriv (deriv k) s - (s * deriv (deriv k) s) * deriv (deriv k) s := by
            rw [hsk3]; ring
        _ = (2 * deriv k s - s * deriv (deriv k) s) * deriv (deriv k) s := by ring
        _ = 0 := by
            rw [show 2 * deriv k s - s * deriv (deriv k) s = 0 by linarith [hode s hs], zero_mul]
    have hq := (mul_eq_zero.mp hnum).resolve_left (hne s hs).1
    rw [typeIIIW_def, hq, mul_zero, zero_div]
  refine isCoordFiniteTypeIII_iff.mpr ⟨0, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  have hk''0 := (hne (y 0) hy.1).2.2
  have hL := typeIIIParam_thirdFundLaplacianVec hσ hk hy.1 (hk' (y 0) hy.1) hk''0 (y 1)
  have hterm : -4 * deriv k (y 0) ^ 2 / deriv (deriv k) (y 0) + 2 * y 0 * deriv k (y 0) = 0 := by
    field_simp [hk''0]
    linear_combination 2 * deriv k (y 0) * (hode (y 0) hy.1)
  rw [← fin2_eta y]
  ext i
  fin_cases i
  · change thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k)
        ![y 0, y 1] 0 = _
    rw [hL.1, hW0 (y 0) hy.1, zero_mul, zero_sub]
    simp only [Matrix.zero_mulVec, Pi.zero_apply]
    linear_combination σ * hterm
  · change thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hW0 (y 0) hy.1, zero_mul, zero_sub]
    simp only [Matrix.zero_mulVec, Pi.zero_apply]
    linear_combination σ * hterm
  · change thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hW0 (y 0) hy.1]; simp

private lemma typeIII_quadric_deriv_sign {a b c sgn : ℝ} {k : ℝ → ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hc : c ≠ 0)
    (hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = sgn * c ^ 2) :
    (∀ s ∈ Set.Ioo a b, s ≠ 0 ∧ k s = sgn * c ^ 2 / (4 * s)) ∧
    (∀ s ∈ Set.Ioo a b, 0 < (-sgn) * deriv k s) := by
  have hs_ne : ∀ s ∈ Set.Ioo a b, s ≠ 0 := fun s hs h0 ↦ by
    have h := hrel s hs; rw [h0, mul_zero, zero_mul] at h
    rcases hsgn with rfl | rfl
    · rw [one_mul] at h; exact hc (eq_zero_of_pow_eq_zero h.symm)
    · have hc2 : c ^ 2 = 0 := by linarith
      exact hc (eq_zero_of_pow_eq_zero hc2)
  have hk_eq : ∀ s ∈ Set.Ioo a b, k s = sgn * c ^ 2 / (4 * s) := fun s hs ↦
    eq_div_of_mul_eq (mul_ne_zero (by norm_num) (hs_ne s hs)) (by linarith [hrel s hs])
  refine ⟨fun s hs ↦ ⟨hs_ne s hs, hk_eq s hs⟩, fun s hs ↦ ?_⟩
  have hs0 := hs_ne s hs
  have hd : HasDerivAt (fun t ↦ sgn * c ^ 2 / (4 * t)) (-(sgn * c ^ 2) / (4 * s ^ 2)) s := by
    have h := (hasDerivAt_const s (sgn * c ^ 2)).fun_div ((hasDerivAt_id' s).const_mul 4)
      (mul_ne_zero (by norm_num) hs0)
    refine h.congr_deriv ?_
    field_simp [hs0]; ring
  rw [(hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk_eq)).deriv]
  have hden : 0 < 4 * s ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hs0)
  have hnum : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rcases hsgn with rfl | rfl
  · rw [show (-1 : ℝ) * (-(1 * c ^ 2) / (4 * s ^ 2)) = c ^ 2 / (4 * s ^ 2) by ring]
    exact div_pos hnum hden
  · rw [show -(-1 : ℝ) * (-(-1 * c ^ 2) / (4 * s ^ 2)) = c ^ 2 / (4 * s ^ 2) by ring]
    exact div_pos hnum hden

private lemma typeIII_quadric_implies_coordFiniteTypeIII {a b c sgn : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hsgn : sgn = 1 ∨ sgn = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = sgn * c ^ 2) :
    SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      ((2 * sgn) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (paramRect (Set.Ioo a b) J) := by
  by_cases hI : (Set.Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hI
    have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
    have hc : c ≠ 0 := by
      intro h0
      have hk0 : ∀ s ∈ Set.Ioo a b, k s = 0 := fun s hs ↦ by
        have h := hrel s hs
        rw [h0, sq, zero_mul, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (hne s hs).1)
      have hev : k =ᶠ[nhds s₀] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hk0
      exact (hne s₀ hs₀).2.1 (by rw [hev.deriv_eq, deriv_const])
    obtain ⟨hk_eq, hk'_sgn⟩ := typeIII_quadric_deriv_sign hsgn hc hrel
    let C : ℝ := sgn * c ^ 2 / 4
    have hC : C ≠ 0 := by
      dsimp only [C]
      rcases hsgn with rfl | rfl
      · exact div_ne_zero (by simpa using pow_ne_zero 2 hc) (by norm_num)
      · exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) (by norm_num)
    have hkc : ∀ s ∈ Set.Ioo a b, k s = C / s := fun s hs ↦ by
      rw [(hk_eq s hs).2]; dsimp only [C]; ring
    have hk'c : ∀ s ∈ Set.Ioo a b, deriv k s = -C / s ^ 2 := fun s hs ↦ by
      have hs0 := (hk_eq s hs).1
      have hd := ((hasDerivAt_const s C).fun_div (hasDerivAt_id' s) hs0).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hkc)
      rw [hd.deriv]; simp
    have hk''c : ∀ s ∈ Set.Ioo a b, deriv (deriv k) s = 2 * C / s ^ 3 := fun s hs ↦ by
      have hs0 := (hk_eq s hs).1
      have hd := ((hasDerivAt_const s (-C)).fun_div (hasDerivAt_pow 2 s)
        (pow_ne_zero 2 hs0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk'c)
      rw [hd.deriv]; norm_num; field_simp [hs0]
    have hk'''c : ∀ s ∈ Set.Ioo a b, deriv (deriv (deriv k)) s = -6 * C / s ^ 4 := fun s hs ↦ by
      have hs0 := (hk_eq s hs).1
      have hd := ((hasDerivAt_const s (2 * C)).fun_div (hasDerivAt_pow 3 s)
        (pow_ne_zero 3 hs0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk''c)
      rw [hd.deriv]; norm_num; field_simp [hs0]; ring
    have hW_eq : ∀ s ∈ Set.Ioo a b, typeIIIW k s = -2 * s := fun s hs ↦ by
      have hs0 := (hk_eq s hs).1
      rw [typeIIIW_def, hk'c s hs, hk''c s hs, hk'''c s hs]
      field_simp [hs0, hC]; ring
    have hσ_sgn : -sgn = 1 ∨ -sgn = -1 := by
      rcases hsgn with rfl | rfl <;> [exact Or.inr (by norm_num); exact Or.inl (by norm_num)]
    refine satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_
    rw [mem_paramRect_iff] at hy
    have hs0 := (hk_eq (y 0) hy.1).1
    have hk''0 := (hne (y 0) hy.1).2.2
    have hL := typeIIIParam_thirdFundLaplacianVec hσ_sgn hk hy.1 (hk'_sgn (y 0) hy.1) hk''0 (y 1)
    rw [← fin2_eta y]
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, typeIIIParam_zero,
      typeIIIParam_one, typeIIIParam_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases i
    · change thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k)
          ![y 0, y 1] 0 = _
      rw [hL.1, hW_eq (y 0) hy.1, hkc (y 0) hy.1, hk'c (y 0) hy.1, hk''c (y 0) hy.1]
      simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceEq, mul_zero]
      rcases hsgn with rfl | rfl <;> field_simp [hs0, hC] <;> ring
    · change thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k)
          ![y 0, y 1] 1 = _
      rw [hL.2.1, hW_eq (y 0) hy.1, hkc (y 0) hy.1, hk'c (y 0) hy.1, hk''c (y 0) hy.1]
      simp only [↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq, mul_zero]
      rcases hsgn with rfl | rfl <;> field_simp [hs0, hC] <;> ring
    · change thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k)
          ![y 0, y 1] 2 = _
      rw [hL.2.2, hW_eq (y 0) hy.1]
      simp only [↓reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, mul_zero]
      rcases hsgn with rfl | rfl <;> ring
  · refine satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_
    exact False.elim (hI ⟨y 0, (mem_paramRect_iff.mp hy).1⟩)

/-- If `typeIIIParam k` lies on `S²₁(0, c)` (`c ≠ 0`) on `paramRect (Set.Ioo a b) J`, then
`k'(s) < 0` everywhere on `(a, b)`. -/
theorem typeIII_pseudosphere_deriv_neg {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hc : c ≠ 0)
    (hsph : IsOnPseudosphere lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) :
    ∀ s ∈ Set.Ioo a b, deriv k s < 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = 1 * c ^ 2 := fun s hs ↦ by
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    linarith
  have h := (typeIII_quadric_deriv_sign (Or.inl rfl) hc hrel).2
  intro s hs
  linarith [h s hs]

/-- Every non-parabolic `typeIIIParam k` lying on `S²₁(0, c)` satisfies `Δ^{III} x = 2 x`, hence
is of coordinate finite `III`-type. -/
theorem typeIII_pseudosphere_implies_coordFiniteTypeIII {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hsph : IsOnPseudosphere lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = 1 * c ^ 2 := fun s hs ↦ by
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    linarith
  exact isCoordFiniteTypeIII_iff.mpr
    ⟨_, typeIII_quadric_implies_coordFiniteTypeIII ⟨θ₀, hθ₀⟩ (Or.inl rfl) hk hnp hrel⟩

/-- Every non-parabolic `typeIIIParam k` lying on `S²₁(0, c)` satisfies `Δ^{III} x = 2 x`. -/
theorem typeIII_pseudosphere_satisfiesMatrixLaplaceIII {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hsph : IsOnPseudosphere lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) :
    SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (paramRect (Set.Ioo a b) J) := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = 1 * c ^ 2 := fun s hs ↦ by
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    linarith
  simpa using typeIII_quadric_implies_coordFiniteTypeIII ⟨θ₀, hθ₀⟩ (Or.inl rfl) hk hnp hrel

/-- If `typeIIIParam k` lies on `H²(0, c)` (`c ≠ 0`) on `paramRect (Set.Ioo a b) J`, then
`0 < k'(s)` everywhere on `(a, b)`. -/
theorem typeIII_hyperbolicSpace_deriv_pos {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hc : c ≠ 0)
    (hhy : IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) :
    ∀ s ∈ Set.Ioo a b, 0 < deriv k s := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = (-1) * c ^ 2 := fun s hs ↦ by
    have hmem := (isOnHyperbolicSpace_iff.mp hhy) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    linarith
  have h := (typeIII_quadric_deriv_sign (Or.inr rfl) hc hrel).2
  intro s hs
  linarith [h s hs]

/-- Every non-parabolic `typeIIIParam k` lying on `H²(0, c)` satisfies `Δ^{III} x = -2 x`, hence
is of coordinate finite `III`-type. -/
theorem typeIII_hyperbolicSpace_implies_coordFiniteTypeIII {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hhy : IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = (-1) * c ^ 2 := fun s hs ↦ by
    have hmem := (isOnHyperbolicSpace_iff.mp hhy) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    linarith
  exact isCoordFiniteTypeIII_iff.mpr
    ⟨_, typeIII_quadric_implies_coordFiniteTypeIII ⟨θ₀, hθ₀⟩ (Or.inr rfl) hk hnp hrel⟩

/-- Every non-parabolic `typeIIIParam k` lying on `H²(0, c)` satisfies `Δ^{III} x = -2 x`. -/
theorem typeIII_hyperbolicSpace_satisfiesMatrixLaplaceIII {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hhy : IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) :
    SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      ((-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (paramRect (Set.Ioo a b) J) := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hrel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = (-1) * c ^ 2 := fun s hs ↦ by
    have hmem := (isOnHyperbolicSpace_iff.mp hhy) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    linarith
  simpa using typeIII_quadric_implies_coordFiniteTypeIII ⟨θ₀, hθ₀⟩ (Or.inr rfl) hk hnp hrel

/-- Classification of non-parabolic Type III surfaces of revolution `(4.43)` of coordinate finite
`III`-type under `lorentzMPPSign` (`-dx² + dy² + dz²`) across both causal branches (`k' > 0` and
`k' < 0`; Theorem 3). -/
theorem typeIII_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
        (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) := by
  constructor
  · intro hft
    obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    obtain ⟨σ, hσ, hk'⟩ := typeIIIParam_nonparabolic_sigma hJne hk hnp
    have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
    obtain ⟨_, h445, h446, hd446⟩ := typeIII_matrix_reduce hab hJ hJne hσ hk hnp hk' hA
    by_cases heq : A 0 0 = A 1 1
    · by_cases hlam0 : A 0 0 = 0
      · left
        refine typeIII_caseI_minimal hσ hk hnp hk' fun s hs ↦ ?_
        have h := hd446 s hs
        rw [← heq, hlam0] at h
        rcases hσ with rfl | rfl <;> linarith
      · right
        have hq := typeIII_caseII_quadric (J := J) hab hσ hk hne hk' hlam0
          (fun s hs ↦ by
            have h := h446 s hs; rw [← heq] at h; rcases hσ with rfl | rfl <;> linarith)
          (fun s hs ↦ by
            have h := hd446 s hs; rw [← heq] at h; rcases hσ with rfl | rfl <;> linarith)
        rcases hq with ⟨_, _, c, hc, hhy⟩ | ⟨_, _, c, hc, hsph⟩
        · exact Or.inr ⟨c, hc, hhy⟩
        · exact Or.inl ⟨c, hc, hsph⟩
    · exact False.elim (typeIII_casesIII_V_false hab hk hne heq hσ h445 hd446)
  · rintro (hmin | ⟨c, _, hsph⟩ | ⟨c, _, hhy⟩)
    · exact typeIII_minimal_implies_coordFiniteTypeIII hJne hk hnp hmin
    · exact typeIII_pseudosphere_implies_coordFiniteTypeIII hJne hk hnp hsph
    · exact typeIII_hyperbolicSpace_implies_coordFiniteTypeIII hJne hk hnp hhy

/-- Profile integration for non-parabolic minimal `typeIIIParam k`: `k(s) = a₀ s³ + b₀` on
`(a, b)`, with `a₀ > 0` when `k' > 0` and `a₀ < 0` when `k' < 0`. -/
theorem typeIII_minimal_profile {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    ∃ a₀ b₀ : ℝ, a₀ ≠ 0 ∧
      (∀ s ∈ Set.Ioo a b, k s = a₀ * s ^ 3 + b₀) ∧
      ((∀ s ∈ Set.Ioo a b, 0 < deriv k s) → 0 < a₀) ∧
      ((∀ s ∈ Set.Ioo a b, deriv k s < 0) → a₀ < 0) := by
  obtain ⟨σ, hσ, hk'⟩ := typeIIIParam_nonparabolic_sigma hJne hk hnp
  have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hode : ∀ s ∈ Set.Ioo a b, s * deriv (deriv k) s - 2 * deriv k s = 0 := by
    intro s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rwa [typeIIIParam_meanCurv_eq_zero_iff hσ hk hs (hne s hs).1 (hk' s hs) θ₀] at hH0
  obtain ⟨a₀, b₀, ha₀pos, hk_eq⟩ :=
    typeIII_caseI_profile hab hk (fun s hs ↦ (hne s hs).1) hk' hode
  have ha₀_ne : a₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at ha₀pos; exact lt_irrefl 0 ha₀pos
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨a₀, b₀, ha₀_ne, hk_eq, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rcases hσ with rfl | rfl
    · simpa using ha₀pos
    · exact False.elim (lt_asymm (hpos _ hs₀) (by linarith [hk' _ hs₀]))
  · rcases hσ with rfl | rfl
    · exact False.elim (lt_asymm (hk' _ hs₀) (by linarith [hneg _ hs₀]))
    · linarith

end Papers.arxiv_2208_12578
