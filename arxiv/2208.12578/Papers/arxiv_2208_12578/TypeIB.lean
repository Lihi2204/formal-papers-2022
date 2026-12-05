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

public import Papers.arxiv_2208_12578.TypeIBPlus
public import Papers.arxiv_2208_12578.TypeIBMinus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Type IB Surfaces of Revolution: Arbitrary-Sign Classification and Minimal Catenoids

Full arbitrary-sign classification of non-parabolic Type IB surfaces of revolution
`x(s, θ) = (f(s) sinh θ, g(s), f(s) cosh θ)` (`g'^2 - f'^2 = ±1`) satisfying `Δ^{III} x = A x`
and minimal catenoid integration (`IsCatenoidSecondKind ∨ IsCatenoidFourthKind`) in
`arXiv:2208.12578v1` (Section 2, line 141).

## Main declarations

- `typeIBPlus_coordFiniteTypeIII_iff_anySign`, `typeIBPlus_minimal_isCatenoidSecondKind_anySign`
- `typeIBMinus_coordFiniteTypeIII_iff_anySign`, `typeIBMinus_minimal_isCatenoidFourthKind_anySign`
- `typeIB_coordFiniteTypeIII_iff`
- `typeIB_minimal_catenoid`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2, line 141):
  companion Type IB surface of revolution with spacelike axis and timelike profile plane.
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma contDiffOn_diffAt {n : WithTop ℕ∞} {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioo a b)) (hn : n ≠ 0) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ h s :=
  (hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn

private lemma typeIBPlus_not_on_pseudosphere {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hc : 0 < c)
    (hsph : IsOnPseudosphere lorentzPPMSign (typeIBParam f g)
      (paramRect (Set.Ioo a b) J) c) : False := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hsq : ∀ s ∈ Set.Ioo a b, g s ^ 2 - f s ^ 2 = c ^ 2 := by
    intro s hs
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign] at hmem
    simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    calc g s ^ 2 - f s ^ 2
        = g s ^ 2 - f s ^ 2 * (Real.cosh θ₀ ^ 2 - Real.sinh θ₀ ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = f s * Real.sinh θ₀ * (f s * Real.sinh θ₀) + g s * g s -
          f s * Real.cosh θ₀ * (f s * Real.cosh θ₀) := by ring
      _ = c ^ 2 := hmem
  have hf_d : HasDerivAt f (deriv f ((a + b) / 2)) ((a + b) / 2) :=
    (contDiffOn_diffAt hf (by norm_num) hs₀).hasDerivAt
  have hg_d : HasDerivAt g (deriv g ((a + b) / 2)) ((a + b) / 2) :=
    (contDiffOn_diffAt hg (by norm_num) hs₀).hasDerivAt
  have hqd : HasDerivAt (fun t ↦ g t ^ 2 - f t ^ 2)
      (2 * (g ((a + b) / 2) * deriv g ((a + b) / 2) -
        f ((a + b) / 2) * deriv f ((a + b) / 2))) ((a + b) / 2) := by
    have h := (hg_d.fun_pow 2).fun_sub (hf_d.fun_pow 2)
    convert h using 1; ring
  have hev : (fun t ↦ g t ^ 2 - f t ^ 2) =ᶠ[nhds ((a + b) / 2)] fun _ ↦ c ^ 2 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hsq
  have h0 : 2 * (g ((a + b) / 2) * deriv g ((a + b) / 2) -
      f ((a + b) / 2) * deriv f ((a + b) / 2)) = 0 := by
    rw [← hqd.deriv, hev.deriv_eq, deriv_const]
  have heq : g ((a + b) / 2) * deriv g ((a + b) / 2) =
      f ((a + b) / 2) * deriv f ((a + b) / 2) := by linarith
  have hprod : c ^ 2 * deriv g ((a + b) / 2) ^ 2 = -(f ((a + b) / 2) ^ 2) := by
    calc c ^ 2 * deriv g ((a + b) / 2) ^ 2
        = (g ((a + b) / 2) ^ 2 - f ((a + b) / 2) ^ 2) * deriv g ((a + b) / 2) ^ 2 := by
          rw [hsq _ hs₀]
      _ = (g ((a + b) / 2) * deriv g ((a + b) / 2)) ^ 2 -
          f ((a + b) / 2) ^ 2 * deriv g ((a + b) / 2) ^ 2 := by ring
      _ = f ((a + b) / 2) ^ 2 * (deriv f ((a + b) / 2) ^ 2 - deriv g ((a + b) / 2) ^ 2) := by
          rw [heq]; ring
      _ = -(f ((a + b) / 2) ^ 2) := by
          rw [show deriv f ((a + b) / 2) ^ 2 - deriv g ((a + b) / 2) ^ 2 = -1 by
            linarith [hunit _ hs₀]]; ring
  have hg2_ge : 1 ≤ deriv g ((a + b) / 2) ^ 2 := by
    linarith [hunit _ hs₀, sq_nonneg (deriv f ((a + b) / 2))]
  have hpos : 0 < c ^ 2 * deriv g ((a + b) / 2) ^ 2 :=
    mul_pos (sq_pos_of_pos hc) (by linarith)
  linarith [sq_nonneg (f ((a + b) / 2))]

private lemma typeIBMinus_not_on_hyperbolic {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hc : 0 < c)
    (hhyp : IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g)
      (paramRect (Set.Ioo a b) J) c) : False := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hsq : ∀ s ∈ Set.Ioo a b, f s ^ 2 - g s ^ 2 = c ^ 2 := by
    intro s hs
    have hmem := (isOnHyperbolicSpace_iff.mp hhyp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign] at hmem
    simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    have heq : g s ^ 2 - f s ^ 2 = -c ^ 2 := by
      calc g s ^ 2 - f s ^ 2
          = g s ^ 2 - f s ^ 2 * (Real.cosh θ₀ ^ 2 - Real.sinh θ₀ ^ 2) := by
            rw [Real.cosh_sq_sub_sinh_sq, mul_one]
        _ = f s * Real.sinh θ₀ * (f s * Real.sinh θ₀) + g s * g s -
            f s * Real.cosh θ₀ * (f s * Real.cosh θ₀) := by ring
        _ = -c ^ 2 := hmem
    linarith
  have hf_d : HasDerivAt f (deriv f ((a + b) / 2)) ((a + b) / 2) :=
    (contDiffOn_diffAt hf (by norm_num) hs₀).hasDerivAt
  have hg_d : HasDerivAt g (deriv g ((a + b) / 2)) ((a + b) / 2) :=
    (contDiffOn_diffAt hg (by norm_num) hs₀).hasDerivAt
  have hqd : HasDerivAt (fun t ↦ f t ^ 2 - g t ^ 2)
      (2 * (f ((a + b) / 2) * deriv f ((a + b) / 2) -
        g ((a + b) / 2) * deriv g ((a + b) / 2))) ((a + b) / 2) := by
    have h := (hf_d.fun_pow 2).fun_sub (hg_d.fun_pow 2)
    convert h using 1; ring
  have hev : (fun t ↦ f t ^ 2 - g t ^ 2) =ᶠ[nhds ((a + b) / 2)] fun _ ↦ c ^ 2 :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hsq
  have h0 : 2 * (f ((a + b) / 2) * deriv f ((a + b) / 2) -
      g ((a + b) / 2) * deriv g ((a + b) / 2)) = 0 := by
    rw [← hqd.deriv, hev.deriv_eq, deriv_const]
  have heq : f ((a + b) / 2) * deriv f ((a + b) / 2) =
      g ((a + b) / 2) * deriv g ((a + b) / 2) := by linarith
  have hprod : c ^ 2 * deriv f ((a + b) / 2) ^ 2 = -(g ((a + b) / 2) ^ 2) := by
    calc c ^ 2 * deriv f ((a + b) / 2) ^ 2
        = (f ((a + b) / 2) ^ 2 - g ((a + b) / 2) ^ 2) * deriv f ((a + b) / 2) ^ 2 := by
          rw [hsq _ hs₀]
      _ = (f ((a + b) / 2) * deriv f ((a + b) / 2)) ^ 2 -
          g ((a + b) / 2) ^ 2 * deriv f ((a + b) / 2) ^ 2 := by ring
      _ = g ((a + b) / 2) ^ 2 * (deriv g ((a + b) / 2) ^ 2 - deriv f ((a + b) / 2) ^ 2) := by
          rw [heq]; ring
      _ = -(g ((a + b) / 2) ^ 2) := by rw [hunit _ hs₀]; ring
  have hf2_ge : 1 ≤ deriv f ((a + b) / 2) ^ 2 := by
    linarith [hunit _ hs₀, sq_nonneg (deriv g ((a + b) / 2))]
  have hpos : 0 < c ^ 2 * deriv f ((a + b) / 2) ^ 2 :=
    mul_pos (sq_pos_of_pos hc) (by linarith)
  linarith [sq_nonneg (g ((a + b) / 2))]

/-- Classification of non-parabolic spacelike Type IB surfaces (`g'^2 - f'^2 = +1`, arbitrary sign
of `g'`) satisfying `Δ^{III} x = A x`. -/
theorem typeIBPlus_coordFiniteTypeIII_iff_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c := by
  have hg_ne : ∀ s ∈ Set.Ioo a b, deriv g s ≠ 0 := fun s hs h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv f s)]
  rcases typeIB_deriv_pos_or_neg hg hg_ne with hg_pos | hg_neg
  · exact typeIBPlus_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hg_pos hnp
  · have hunit' : ∀ s ∈ Set.Ioo a b, deriv (-g) s ^ 2 - deriv f s ^ 2 = 1 := fun s hs ↦ by
      rw [deriv.neg, neg_sq]; exact hunit s hs
    have hg_pos' : ∀ s ∈ Set.Ioo a b, 0 < deriv (-g) s := fun s hs ↦ by
      rw [deriv.neg, neg_pos]; exact hg_neg s hs
    have hnp' : IsNonParabolicOn lorentzPPMSign (typeIBParam f (-g)) (typeIBNormal f (-g))
        (paramRect (Set.Ioo a b) J) :=
      (typeIB_negG_invariance f g (paramRect (Set.Ioo a b) J) 0).1.mpr hnp
    have hiff := typeIBPlus_coordFiniteTypeIII_iff hab hJ hJne hf hg.neg hunit' hg_pos' hnp'
    have hinv := typeIB_negG_invariance f g (paramRect (Set.Ioo a b) J) 0
    constructor
    · intro hft
      rcases hiff.mp (hinv.2.2.1.mpr hft) with hmin | ⟨c, hc, hhyp⟩
      · exact Or.inl (hinv.2.1.mp hmin)
      · exact Or.inr ⟨c, hc,
          (typeIB_negG_invariance f g (paramRect (Set.Ioo a b) J) c).2.2.2.2.1.mp hhyp⟩
    · rintro (hmin | ⟨c, hc, hhyp⟩)
      · exact hinv.2.2.1.mp (hiff.mpr (Or.inl (hinv.2.1.mpr hmin)))
      · exact hinv.2.2.1.mp (hiff.mpr (Or.inr ⟨c, hc,
          (typeIB_negG_invariance f g (paramRect (Set.Ioo a b) J) c).2.2.2.2.1.mpr hhyp⟩))

/-- Every non-parabolic minimal spacelike Type IB surface (`g'^2 - f'^2 = +1`, arbitrary sign of
`g'`) is an open part of a catenoid of the 2nd kind. -/
theorem typeIBPlus_minimal_isCatenoidSecondKind_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidSecondKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) := by
  have hg_ne : ∀ s ∈ Set.Ioo a b, deriv g s ≠ 0 := fun s hs h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv f s)]
  rcases typeIB_deriv_pos_or_neg hg hg_ne with hg_pos | hg_neg
  · exact typeIBPlus_minimal_isCatenoidSecondKind hab hJne hf hg hunit hg_pos hnp hmin
  · have hunit' : ∀ s ∈ Set.Ioo a b, deriv (-g) s ^ 2 - deriv f s ^ 2 = 1 := fun s hs ↦ by
      rw [deriv.neg, neg_sq]; exact hunit s hs
    have hg_pos' : ∀ s ∈ Set.Ioo a b, 0 < deriv (-g) s := fun s hs ↦ by
      rw [deriv.neg, neg_pos]; exact hg_neg s hs
    have hinv := typeIB_negG_invariance f g (paramRect (Set.Ioo a b) J) 0
    exact hinv.2.2.2.2.2.1.mp (typeIBPlus_minimal_isCatenoidSecondKind hab hJne hf hg.neg hunit'
      hg_pos' (hinv.1.mpr hnp) (hinv.2.1.mpr hmin))

/-- Classification of non-parabolic timelike Type IB surfaces (`g'^2 - f'^2 = -1`, arbitrary sign
of `f'`) satisfying `Δ^{III} x = A x`. -/
theorem typeIBMinus_coordFiniteTypeIII_iff_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c := by
  have hf_ne : ∀ s ∈ Set.Ioo a b, deriv f s ≠ 0 := fun s hs h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv g s)]
  rcases typeIB_deriv_pos_or_neg hf hf_ne with hf_pos | hf_neg
  · exact typeIBMinus_coordFiniteTypeIII_iff hab hJ hJne hf hg hunit hf_pos hnp
  · have hunit' : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv (-f) s ^ 2 = -1 := fun s hs ↦ by
      rw [deriv.neg, neg_sq]; exact hunit s hs
    have hf_pos' : ∀ s ∈ Set.Ioo a b, 0 < deriv (-f) s := fun s hs ↦ by
      rw [deriv.neg, neg_pos]; exact hf_neg s hs
    have hnp' : IsNonParabolicOn lorentzPPMSign (typeIBParam (-f) g) (typeIBNormal (-f) g)
        (paramRect (Set.Ioo a b) J) :=
      (typeIB_negF_invariance f g (paramRect (Set.Ioo a b) J) 0).1.mpr hnp
    have hiff := typeIBMinus_coordFiniteTypeIII_iff hab hJ hJne hf.neg hg hunit' hf_pos' hnp'
    have hinv := typeIB_negF_invariance f g (paramRect (Set.Ioo a b) J) 0
    constructor
    · intro hft
      rcases hiff.mp (hinv.2.2.1.mpr hft) with hmin | ⟨c, hc, hsph⟩
      · exact Or.inl (hinv.2.1.mp hmin)
      · exact Or.inr ⟨c, hc, (typeIB_negF_invariance f g (paramRect (Set.Ioo a b) J) c).2.2.2.1.mp
          hsph⟩
    · rintro (hmin | ⟨c, hc, hsph⟩)
      · exact hinv.2.2.1.mp (hiff.mpr (Or.inl (hinv.2.1.mpr hmin)))
      · exact hinv.2.2.1.mp (hiff.mpr (Or.inr ⟨c, hc,
          (typeIB_negF_invariance f g (paramRect (Set.Ioo a b) J) c).2.2.2.1.mpr hsph⟩))

/-- Every non-parabolic minimal timelike Type IB surface (`g'^2 - f'^2 = -1`, arbitrary sign of
`f'`) is an open part of a catenoid of the 4th kind. -/
theorem typeIBMinus_minimal_isCatenoidFourthKind_anySign {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFourthKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) := by
  have hf_ne : ∀ s ∈ Set.Ioo a b, deriv f s ≠ 0 := fun s hs h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv g s)]
  rcases typeIB_deriv_pos_or_neg hf hf_ne with hf_pos | hf_neg
  · exact typeIBMinus_minimal_isCatenoidFourthKind hab hJne hf hg hunit hf_pos hnp hmin
  · have hunit' : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv (-f) s ^ 2 = -1 := fun s hs ↦ by
      rw [deriv.neg, neg_sq]; exact hunit s hs
    have hf_pos' : ∀ s ∈ Set.Ioo a b, 0 < deriv (-f) s := fun s hs ↦ by
      rw [deriv.neg, neg_pos]; exact hf_neg s hs
    have hinv := typeIB_negF_invariance f g (paramRect (Set.Ioo a b) J) 0
    exact hinv.2.2.2.2.2.2.mp (typeIBMinus_minimal_isCatenoidFourthKind hab hJne hf.neg hg hunit'
      hf_pos' (hinv.1.mpr hnp) (hinv.2.1.mpr hmin))

/-- Unified classification of non-parabolic Type IB surfaces of revolution
`x(s, θ) = (f(s) sinh θ, g(s), f(s) cosh θ)` (`g'^2 - f'^2 = ±1`, arbitrary profile signs) of
coordinate finite `III`-type: `Δ^{III} x = A x` iff the surface is minimal, lies on `S^2_1(0, c)`,
or lies on `H^2(0, c)` (`c > 0`). -/
theorem typeIB_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨
      deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c) ∨
      (∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c) := by
  rcases typeIB_unitSpeed_or_const hf hg hunit with hplus | hminus
  · have hiff := typeIBPlus_coordFiniteTypeIII_iff_anySign hab hJ hJne hf hg hplus hnp
    constructor
    · intro hft
      rcases hiff.mp hft with hmin | hhyp
      · exact Or.inl hmin
      · exact Or.inr (Or.inr hhyp)
    · rintro (hmin | ⟨c, hc, hsph⟩ | hhyp)
      · exact hiff.mpr (Or.inl hmin)
      · exact False.elim (typeIBPlus_not_on_pseudosphere hab hJne hf hg hplus hc hsph)
      · exact hiff.mpr (Or.inr hhyp)
  · have hiff := typeIBMinus_coordFiniteTypeIII_iff_anySign hab hJ hJne hf hg hminus hnp
    constructor
    · intro hft
      rcases hiff.mp hft with hmin | hsph
      · exact Or.inl hmin
      · exact Or.inr (Or.inl hsph)
    · rintro (hmin | hsph | ⟨c, hc, hhyp⟩)
      · exact hiff.mpr (Or.inl hmin)
      · exact hiff.mpr (Or.inr hsph)
      · exact False.elim (typeIBMinus_not_on_hyperbolic hab hJne hf hg hminus hc hhyp)

/-- Every non-parabolic minimal Type IB surface of revolution (`g'^2 - f'^2 = ±1`, arbitrary
profile signs) is an open part of a catenoid of the 2nd kind (`IB+`) or 4th kind (`IB-`). -/
theorem typeIB_minimal_catenoid {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨
      deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidSecondKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) ∨
      IsCatenoidFourthKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) := by
  rcases typeIB_unitSpeed_or_const hf hg hunit with hplus | hminus
  · exact Or.inl (typeIBPlus_minimal_isCatenoidSecondKind_anySign hab hJne hf hg hplus hnp hmin)
  · exact Or.inr (typeIBMinus_minimal_isCatenoidFourthKind_anySign hab hJne hf hg hminus hnp hmin)

end Papers.arxiv_2208_12578
