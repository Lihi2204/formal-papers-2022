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

public import Papers.arxiv_2208_12578.TypeIBPlusCases

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Type IB+ Surfaces of Revolution (`g'^2 - f'^2 = +1`): Classification and Minimal Integration

Converse finite-type proofs (`Δ^{III} x = 0`, `Δ^{III} x = -2 x`), branch classification
(`typeIBPlus_coordFiniteTypeIII_iff`), and minimal profile integration into catenoids of the 2nd
kind (`typeIBPlus_minimal_isCatenoidSecondKind`) for the spacelike Type IB branch (`IB+`:
`g'^2 - f'^2 = +1`, `g' > 0`) in `arXiv:2208.12578v1` (Section 2, line 141).

## Main declarations

- `typeIBPlus_minimal_isCatenoidSecondKind`
- `typeIBPlus_minimal_implies_coordFiniteTypeIII`
- `typeIBPlus_hyperbolic_implies_coordFiniteTypeIII`
- `typeIBPlus_coordFiniteTypeIII_iff`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2, line 141):
  spacelike Type IB branch (`g'^2 - f'^2 = +1`), minimal catenoid of the 2nd kind, and
  hyperbolic space `H^2(0, c)`.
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

private lemma deriv_sinh_of_hypAngle {a b s : ℝ} {u φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hu' : ∀ t ∈ Set.Ioo a b, deriv u t = Real.sinh (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv u) s = Real.cosh (φ s) * deriv φ s :=
  (((Real.hasDerivAt_sinh (φ s)).comp s
    (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hu')).deriv

private lemma deriv_cosh_of_hypAngle {a b s : ℝ} {u φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hu' : ∀ t ∈ Set.Ioo a b, deriv u t = Real.cosh (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv u) s = Real.sinh (φ s) * deriv φ s :=
  (((Real.hasDerivAt_cosh (φ s)).comp s
    (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hu')).deriv

private lemma exists_typeIBPlus_angle {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 ∧ deriv φ s ≠ 0) := by
  obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf hunit hg_pos
  exact ⟨φ, hφ, hf', hg', typeIBPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp⟩

/-- Every non-parabolic minimal `IB+` surface of revolution is an open part of a catenoid of the
2nd kind (`z^2 - x^2 = (a cos((y - g₀)/a))^2`). -/
theorem typeIBPlus_minimal_isCatenoidSecondKind {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidSecondKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeIBPlus_angle hJne hf hg hunit hg_pos hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hmin_eq : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = -Real.cosh (φ s) := by
    intro s hs
    have hf0 := (hne s hs).1
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIBPlus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    field_simp [hf0] at hH0; linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hfg'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv g s) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs)).differentiableWithinAt
  have hfg'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv g t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg1_d : HasDerivAt (deriv g) (Real.sinh (φ s) * deriv φ s) s := by
      rw [← deriv_cosh_of_hypAngle hφ hg' hs]
      exact (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs).hasDerivAt
    rw [(hf_d.fun_mul hg1_d).deriv, hg' s hs]
    calc Real.sinh (φ s) * Real.cosh (φ s) + f s * (Real.sinh (φ s) * deriv φ s)
        = Real.sinh (φ s) * (Real.cosh (φ s) + f s * deriv φ s) := by ring
      _ = Real.sinh (φ s) * (Real.cosh (φ s) + -Real.cosh (φ s)) := by rw [hmin_eq s hs]
      _ = 0 := by ring
  let C : ℝ := f ((a + b) / 2) * deriv g ((a + b) / 2)
  have hCne : C ≠ 0 := mul_ne_zero (hne _ hs₀).1 (hne _ hs₀).2.1
  have hfg'_const : ∀ s ∈ Set.Ioo a b, f s * deriv g s = C := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hfg'_diff hfg'_deriv hs hs₀
  have hff'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv f s + s) (Set.Ioo a b) := fun s hs ↦
    (((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs)).add
        differentiableAt_id).differentiableWithinAt
  have hff'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv f t + t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hf1_d : HasDerivAt (deriv f) (Real.cosh (φ s) * deriv φ s) s := by
      rw [← deriv_sinh_of_hypAngle hφ hf' hs]
      exact (contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs).hasDerivAt
    have hsum := (hf_d.fun_mul hf1_d).fun_add (hasDerivAt_id s)
    change deriv (fun t ↦ f t * deriv f t + id t) s = 0
    rw [hsum.deriv, hf' s hs]
    calc Real.sinh (φ s) * Real.sinh (φ s) + f s * (Real.cosh (φ s) * deriv φ s) + 1
        = Real.sinh (φ s) ^ 2 + (f s * deriv φ s) * Real.cosh (φ s) + 1 := by ring
      _ = Real.sinh (φ s) ^ 2 - Real.cosh (φ s) ^ 2 + 1 := by rw [hmin_eq s hs]; ring
      _ = 1 - (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by ring
      _ = 0 := by rw [Real.cosh_sq_sub_sinh_sq, sub_self]
  let s₀ : ℝ := f ((a + b) / 2) * deriv f ((a + b) / 2) + (a + b) / 2
  have hff'_eq : ∀ s ∈ Set.Ioo a b, f s * Real.sinh (φ s) = s₀ - s := fun s hs ↦ by
    have hconst : f s * deriv f s + s = s₀ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hff'_diff hff'_deriv hs hs₀
    rw [← hf' s hs]; linarith
  let U : ℝ → ℝ := fun s ↦ (s - s₀) * Real.cos (g s / C) - f s * Real.sin (g s / C)
  let V : ℝ → ℝ := fun s ↦ (s - s₀) * Real.sin (g s / C) + f s * Real.cos (g s / C)
  have hU_d : ∀ s ∈ Set.Ioo a b, HasDerivAt U 0 s := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hc_d : HasDerivAt (fun t ↦ Real.cos (g t / C))
        (-Real.sin (g s / C) * (Real.cosh (φ s) / C)) s :=
      (hg_d.div_const C).cos.congr_deriv (by ring)
    have hs_d : HasDerivAt (fun t ↦ Real.sin (g t / C))
        (Real.cos (g s / C) * (Real.cosh (φ s) / C)) s :=
      (hg_d.div_const C).sin.congr_deriv (by ring)
    have hU := (((hasDerivAt_id s).sub_const s₀).fun_mul hc_d).fun_sub (hf_d.fun_mul hs_d)
    refine hU.congr_deriv ?_
    have hfC : f s * Real.cosh (φ s) = C := by rw [← hg' s hs]; exact hfg'_const s hs
    have hfs : s - s₀ = -(f s * Real.sinh (φ s)) := by linarith [hff'_eq s hs]
    dsimp only [id]; rw [hfs]; field_simp [hCne]
    calc _
        = Real.cos (g s / C) * (C - f s * Real.cosh (φ s)) +
          Real.sin (g s / C) * Real.sinh (φ s) * (f s * Real.cosh (φ s) - C) := by ring
      _ = C * 0 := by rw [hfC]; ring
  have hV_d : ∀ s ∈ Set.Ioo a b, HasDerivAt V 0 s := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hc_d : HasDerivAt (fun t ↦ Real.cos (g t / C))
        (-Real.sin (g s / C) * (Real.cosh (φ s) / C)) s :=
      (hg_d.div_const C).cos.congr_deriv (by ring)
    have hs_d : HasDerivAt (fun t ↦ Real.sin (g t / C))
        (Real.cos (g s / C) * (Real.cosh (φ s) / C)) s :=
      (hg_d.div_const C).sin.congr_deriv (by ring)
    have hV := (((hasDerivAt_id s).sub_const s₀).fun_mul hs_d).fun_add (hf_d.fun_mul hc_d)
    refine hV.congr_deriv ?_
    have hfC : f s * Real.cosh (φ s) = C := by rw [← hg' s hs]; exact hfg'_const s hs
    have hfs : s - s₀ = -(f s * Real.sinh (φ s)) := by linarith [hff'_eq s hs]
    dsimp only [id]; rw [hfs]; field_simp [hCne]
    calc _
        = Real.sin (g s / C) * (C - f s * Real.cosh (φ s)) +
          Real.cos (g s / C) * Real.sinh (φ s) * (C - f s * Real.cosh (φ s)) := by ring
      _ = C * 0 := by rw [hfC]; ring
  let U₀ : ℝ := U ((a + b) / 2)
  let V₀ : ℝ := V ((a + b) / 2)
  have hU_eq : ∀ s ∈ Set.Ioo a b, U s = U₀ := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hU_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hU_d t ht).deriv) hs hs₀
  have hV_eq : ∀ s ∈ Set.Ioo a b, V s = V₀ := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hV_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hV_d t ht).deriv) hs hs₀
  have hC_pos : 0 < |C| := abs_pos.mpr hCne
  have hUV_sq : U₀ ^ 2 + V₀ ^ 2 = |C| ^ 2 := by
    have hfC : f ((a + b) / 2) * Real.cosh (φ ((a + b) / 2)) = C := by
      rw [← hg' _ hs₀]
    have hfs : (a + b) / 2 - s₀ = -(f ((a + b) / 2) * Real.sinh (φ ((a + b) / 2))) := by
      linarith [hff'_eq _ hs₀]
    dsimp only [U₀, V₀, U, V]
    calc (((a + b) / 2 - s₀) * Real.cos (g ((a + b) / 2) / C) -
            f ((a + b) / 2) * Real.sin (g ((a + b) / 2) / C)) ^ 2 +
          (((a + b) / 2 - s₀) * Real.sin (g ((a + b) / 2) / C) +
            f ((a + b) / 2) * Real.cos (g ((a + b) / 2) / C)) ^ 2
        = ((a + b) / 2 - s₀) ^ 2 *
            (Real.sin (g ((a + b) / 2) / C) ^ 2 + Real.cos (g ((a + b) / 2) / C) ^ 2) +
          f ((a + b) / 2) ^ 2 *
            (Real.sin (g ((a + b) / 2) / C) ^ 2 + Real.cos (g ((a + b) / 2) / C) ^ 2) := by ring
      _ = ((a + b) / 2 - s₀) ^ 2 + f ((a + b) / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
      _ = f ((a + b) / 2) ^ 2 * (Real.sinh (φ ((a + b) / 2)) ^ 2 + 1) := by rw [hfs]; ring
      _ = (f ((a + b) / 2) * Real.cosh (φ ((a + b) / 2))) ^ 2 := by
          have hC2 : Real.sinh (φ ((a + b) / 2)) ^ 2 + 1 = Real.cosh (φ ((a + b) / 2)) ^ 2 := by
            linarith [Real.cosh_sq_sub_sinh_sq (φ ((a + b) / 2))]
          rw [hC2]; ring
      _ = |C| ^ 2 := by rw [hfC, sq_abs]
  let u : ℝ := V₀ / |C|
  let v : ℝ := U₀ / |C|
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    rw [div_pow, div_pow, ← add_div, add_comm (V₀ ^ 2), hUV_sq,
      div_self (pow_ne_zero 2 hC_pos.ne')]
  have hu_bd : -1 ≤ u ∧ u ≤ 1 := by
    have hsq : u ^ 2 ≤ 1 := by linarith [sq_nonneg v]
    exact abs_le.mp (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq)
  let α : ℝ := if 0 ≤ v then Real.arccos u else -Real.arccos u
  have hcos_α : Real.cos α = u := by
    dsimp only [α]; split_ifs <;> simp [Real.cos_arccos hu_bd.1 hu_bd.2]
  have hsin_α : Real.sin α = v := by
    have h1u : 1 - u ^ 2 = v ^ 2 := by linarith
    dsimp only [α]; split_ifs with hv
    · rw [Real.sin_arccos, h1u, Real.sqrt_sq hv]
    · rw [Real.sin_neg, Real.sin_arccos, h1u, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hv)]
      ring
  have hV₀ : V₀ = |C| * Real.cos α := by
    dsimp only [u] at hcos_α; rw [hcos_α]; field_simp [hC_pos.ne']
  have hU₀ : U₀ = |C| * Real.sin α := by
    dsimp only [v] at hsin_α; rw [hsin_α]; field_simp [hC_pos.ne']
  rw [isCatenoidSecondKind_def]
  refine ⟨|C|, -C * α, hC_pos, fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two]
  have hf_rec : f (y 0) = V₀ * Real.cos (g (y 0) / C) - U₀ * Real.sin (g (y 0) / C) := by
    have h1 := hU_eq (y 0) hy.1
    have h2 := hV_eq (y 0) hy.1
    dsimp only [U, V] at h1 h2
    calc f (y 0) = f (y 0) * (Real.sin (g (y 0) / C) ^ 2 + Real.cos (g (y 0) / C) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = ((y 0 - s₀) * Real.sin (g (y 0) / C) + f (y 0) * Real.cos (g (y 0) / C)) *
            Real.cos (g (y 0) / C) -
          ((y 0 - s₀) * Real.cos (g (y 0) / C) - f (y 0) * Real.sin (g (y 0) / C)) *
            Real.sin (g (y 0) / C) := by ring
      _ = V₀ * Real.cos (g (y 0) / C) - U₀ * Real.sin (g (y 0) / C) := by rw [h1, h2]
  have hf_cos : f (y 0) = |C| * Real.cos (g (y 0) / C + α) := by
    rw [hf_rec, hV₀, hU₀, Real.cos_add]; ring
  have hcos_sq : Real.cos (g (y 0) / C + α) ^ 2 = Real.cos ((g (y 0) - -C * α) / |C|) ^ 2 := by
    rcases lt_or_gt_of_ne hCne with hneg | hpos
    · rw [abs_of_neg hneg,
        show (g (y 0) - -C * α) / -C = -(g (y 0) / C + α) by field_simp [hCne]; ring,
        Real.cos_neg]
    · rw [abs_of_pos hpos,
        show (g (y 0) - -C * α) / C = g (y 0) / C + α by field_simp [hCne]; ring]
  have hf2 : f (y 0) ^ 2 = (|C| * Real.cos ((g (y 0) - -C * α) / |C|)) ^ 2 := by
    rw [hf_cos, mul_pow, mul_pow, hcos_sq]
  calc (f (y 0) * Real.cosh (y 1)) ^ 2 - (f (y 0) * Real.sinh (y 1)) ^ 2
      = f (y 0) ^ 2 * (Real.cosh (y 1) ^ 2 - Real.sinh (y 1) ^ 2) := by ring
    _ = f (y 0) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    _ = (|C| * Real.cos ((g (y 0) - -C * α) / |C|)) ^ 2 := hf2

/-- Every non-parabolic minimal `IB+` surface satisfies `Δ^{III} x = 0`. -/
theorem typeIBPlus_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeIBPlus_angle hJne hf hg hunit hg_pos hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hr0 : ∀ s ∈ Set.Ioo a b, typeIBPlusR f φ s = 0 := by
    intro s hs
    obtain ⟨hf0, _, hφ'0⟩ := hne s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIBPlus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    rw [typeIBPlusR_def]
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hφ'0, hcosh0, hf0] at hH0 ⊢; linarith
  refine isCoordFiniteTypeIII_iff.mpr ⟨0, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  obtain ⟨_, _, hφ'0⟩ := hne (y 0) hy.1
  have hr'0 : deriv (typeIBPlusR f φ) (y 0) = 0 := by
    have hev : typeIBPlusR f φ =ᶠ[nhds (y 0)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy.1) hr0
    rw [hev.deriv_eq, deriv_const]
  have hL := typeIBPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hy.1 hφ'0 (y 1)
  rw [← fin2_eta y]
  ext i
  fin_cases i
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 0 = _
    rw [hL.1, hr0 (y 0) hy.1, hr'0]; simp
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hr0 (y 0) hy.1, hr'0]; simp
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hr0 (y 0) hy.1, hr'0]; simp

/-- Every non-parabolic `IB+` surface lying on `H^2(0, c)` satisfies `Δ^{III} x = -2 x`. -/
theorem typeIBPlus_hyperbolic_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {c : ℝ} (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hhyp : IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g)
      (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeIBPlus_angle hJne hf hg hunit hg_pos hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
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
  have horth : ∀ s ∈ Set.Ioo a b, f s * Real.sinh (φ s) - g s * Real.cosh (φ s) = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt (fun t ↦ f t ^ 2 - g t ^ 2)
        (2 * (f s * Real.sinh (φ s) - g s * Real.cosh (φ s))) s := by
      have h := (hf_d.fun_pow 2).fun_sub (hg_d.fun_pow 2)
      convert h using 1; ring
    have hev : (fun t ↦ f t ^ 2 - g t ^ 2) =ᶠ[nhds s] fun _ ↦ c ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq
    have h0 : 2 * (f s * Real.sinh (φ s) - g s * Real.cosh (φ s)) = 0 := by
      rw [← hqd.deriv, hev.deriv_eq, deriv_const]
    linarith
  have hfφ : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = Real.cosh (φ s) := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hd : HasDerivAt (fun t ↦ f t * Real.sinh (φ t) - g t * Real.cosh (φ t))
        ((Real.sinh (φ s) * Real.sinh (φ s) + f s * (Real.cosh (φ s) * deriv φ s)) -
          (Real.cosh (φ s) * Real.cosh (φ s) + g s * (Real.sinh (φ s) * deriv φ s))) s :=
      (hf_d.fun_mul ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt)).fun_sub
        (hg_d.fun_mul ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt))
    have hev : (fun t ↦ f t * Real.sinh (φ t) - g t * Real.cosh (φ t)) =ᶠ[nhds s] fun _ ↦ 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) horth
    have h0 : deriv φ s * (f s * Real.cosh (φ s) - g s * Real.sinh (φ s)) = 1 := by
      have h := hd.deriv
      rw [hev.deriv_eq, deriv_const] at h
      calc deriv φ s * (f s * Real.cosh (φ s) - g s * Real.sinh (φ s))
          = ((Real.sinh (φ s) * Real.sinh (φ s) + f s * (Real.cosh (φ s) * deriv φ s)) -
              (Real.cosh (φ s) * Real.cosh (φ s) + g s * (Real.sinh (φ s) * deriv φ s))) +
            (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by ring
        _ = 0 + 1 := by rw [h, Real.cosh_sq_sub_sinh_sq]
        _ = 1 := by ring
    have hg_eq : g s * Real.cosh (φ s) = f s * Real.sinh (φ s) := by linarith [horth s hs]
    have hmul := congr_arg (· * Real.cosh (φ s)) h0
    calc f s * deriv φ s = f s * deriv φ s * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = deriv φ s * (f s * Real.cosh (φ s) * Real.cosh (φ s) -
          f s * Real.sinh (φ s) * Real.sinh (φ s)) := by ring
      _ = deriv φ s * (f s * Real.cosh (φ s) - g s * Real.sinh (φ s)) * Real.cosh (φ s) := by
          rw [← hg_eq]; ring
      _ = Real.cosh (φ s) := by rw [hmul, one_mul]
  have hr_eq : ∀ s ∈ Set.Ioo a b, typeIBPlusR f φ s = 2 * f s / Real.cosh (φ s) := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    rw [typeIBPlusR_def]
    field_simp [hφ'0, hcosh0]
    linarith [hfφ s hs]
  have hr'0 : ∀ s ∈ Set.Ioo a b, deriv (typeIBPlusR f φ) s = 0 := by
    intro s hs
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hd : HasDerivAt (fun t ↦ 2 * f t / Real.cosh (φ t))
        ((2 * Real.sinh (φ s) * Real.cosh (φ s) -
          2 * f s * (Real.sinh (φ s) * deriv φ s)) / Real.cosh (φ s) ^ 2) s :=
      (hf_d.const_mul 2).div ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt) hcosh0
    have hev : typeIBPlusR f φ =ᶠ[nhds s] fun t ↦ 2 * f t / Real.cosh (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hr_eq
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hnum : 2 * Real.sinh (φ s) * Real.cosh (φ s) -
        2 * f s * (Real.sinh (φ s) * deriv φ s) = 0 := by
      calc 2 * Real.sinh (φ s) * Real.cosh (φ s) - 2 * f s * (Real.sinh (φ s) * deriv φ s)
          = 2 * Real.sinh (φ s) * (Real.cosh (φ s) - f s * deriv φ s) := by ring
        _ = 0 := by rw [hfφ s hs, sub_self, mul_zero]
    rw [hnum, zero_div]
  refine isCoordFiniteTypeIII_iff.mpr
    ⟨(-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  obtain ⟨_, _, hφ'0⟩ := hne (y 0) hy.1
  have hcosh0 : Real.cosh (φ (y 0)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hL := typeIBPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hy.1 hφ'0 (y 1)
  rw [← fin2_eta y]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, typeIBParam_zero, typeIBParam_one,
    typeIBParam_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 0 = _
    rw [hL.1, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_mul, zero_div]
    field_simp [hcosh0]
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_add, zero_mul, zero_div]
    field_simp [hcosh0]
    linarith [horth (y 0) hy.1]
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, zero_add, zero_mul, zero_div]
    field_simp [hcosh0]; ring

/-- Classification of non-parabolic `IB+` surfaces of coordinate finite `III`-type:
such a surface satisfies `Δ^{III} x = A x` iff it is minimal or lies on `H^2(0, c)` (`c > 0`). -/
theorem typeIBPlus_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c := by
  constructor
  · intro hft
    obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf hunit hg_pos
    obtain ⟨_, h1, _, hr, hr'1, hr'2⟩ :=
      typeIBPlus_matrix_diag hab hJ hJne hf hg hφ hf' hg' hnp hA
    by_cases heq : A 0 0 = A 1 1
    · by_cases hlam0 : A 0 0 = 0
      · left
        refine typeIBPlus_caseI_minimal hf hg hφ hf' hg' hnp fun s hs ↦ ?_
        have h := hr s hs
        rw [← heq, hlam0] at h
        simpa using h
      · right
        refine typeIBPlus_caseII_hyperbolic hab hJne hf hg hφ hf' hg' hnp hlam0 ?_ ?_
        · intro s hs; have h := hr'1 s hs; rwa [← heq] at h
        · intro s hs; have h := hr'2 s hs; rw [← heq] at h; simpa using h
    · exact False.elim (typeIBPlus_casesIII_V_false hab hJne hf hg hφ hf' hg' hnp heq h1 hr'2)
  · rintro (hmin | ⟨c, _, hhyp⟩)
    · exact typeIBPlus_minimal_implies_coordFiniteTypeIII hJne hf hg hunit hg_pos hnp hmin
    · exact typeIBPlus_hyperbolic_implies_coordFiniteTypeIII hJne hf hg hunit hg_pos hnp hhyp

end Papers.arxiv_2208_12578
