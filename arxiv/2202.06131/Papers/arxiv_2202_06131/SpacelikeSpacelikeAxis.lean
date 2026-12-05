module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06131.SpacelikeAxisGeometry

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spacelike Rotational `K^α`-Translators with Spacelike Axis: Speed & Necessity

Formalizes Proposition 3.6 and the necessity direction of Theorem 3.7 in Section 3.2 of
Aydin–López (`arXiv:2202.06131`), classifying spacelike
rotational $K^\alpha$-translators in $\mathbb{R}_1^3$ with spacelike rotation axis $\mathbb{R} e_1$.
Sufficiency, Corollary 3.8, and Corollary 3.9 ($\alpha = 1/4$) are in
`SpacelikeSpacelikeAxisExamples.lean`.

## Main declarations

- `speed_parallel_spacelikeAxis_of_spacelike` (Proposition 3.6, )
- `spacelikeAxisSpacelikeProfileHalf`, `spacelikeAxisSpacelikeProfileGen`
- `spacelike_spacelikeAxis_classification` (Theorem 3.7, )

## Source correspondence

- `main.tex` (`arXiv:2202.06131`), Section 3.2 (,
  lines 286–362).

## Formalization Notes

- In Section 3.2 (lines 297, 322, and 344–361), `main.tex` states
  $K = -f' f'' / (r (f'^2 - 1)^2)$ and integrates $h^{(\alpha - 1)/\alpha} h' = +r$, whereas the
  true Gauss curvature of `\eqref{p21}` is $K = +f' f'' / (r (f'^2 - 1)^2)$, giving
  $h^{(\alpha - 1)/\alpha} h' = -r$. Theorem 3.7 is formalized here in its sharp corrected form;
  counterexamples to the un-repaired source formulas appear in `ErrataCounterexamples.lean`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators Matrix Interval Topology Filter

namespace Papers.arxiv_2202_06131

/-! ### 1. Hyperbolic Linear Independence & Proposition 3.6 -/

private lemma minkowski3Inner_vec3 (a b c d e f : ℝ) :
    minkowski3Inner ![a, b, c] ![d, e, f] = a * d + b * e - c * f := by
  rw [minkowski3Inner_apply]; rfl

private lemma gaussCurv_eq_of_unitNormal_eq_or_neg {Ψ N N₀ : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {x : Fin 2 → ℝ} (h : N x = N₀ x ∨ N x = -N₀ x) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N₀ x := by
  rcases h with hpos | hneg
  · rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def, hpos]
    congr 3
    apply Matrix.ext; intro i j
    simp [PseudoEuclidean.secondFundForm_apply, hpos]
  · rw [PseudoEuclidean.gaussCurv_def, PseudoEuclidean.gaussCurv_def]
    have hsff : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x =
        -PseudoEuclidean.secondFundForm minkowski3Sign Ψ N₀ x := by
      apply Matrix.ext; intro i j
      simp [PseudoEuclidean.secondFundForm_apply, hneg]
    rw [hneg, hsff, PseudoEuclidean.signedInner_neg_left, PseudoEuclidean.signedInner_neg_right,
      neg_neg, Matrix.det_neg, Fintype.card_fin]
    norm_num

private lemma quadratic_three_roots_zero {c₂ c₁ c₀ u₁ u₂ u₃ : ℝ}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hr₁ : c₂ * u₁ ^ 2 + c₁ * u₁ + c₀ = 0)
    (hr₂ : c₂ * u₂ ^ 2 + c₁ * u₂ + c₀ = 0)
    (hr₃ : c₂ * u₃ ^ 2 + c₁ * u₃ + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have hd12 : (u₂ - u₁) * (c₂ * (u₂ + u₁) + c₁) = 0 := by linear_combination hr₂ - hr₁
  have hd13 : (u₃ - u₁) * (c₂ * (u₃ + u₁) + c₁) = 0 := by linear_combination hr₃ - hr₁
  have h12' : c₂ * (u₂ + u₁) + c₁ = 0 :=
    (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12.symm)
  have h13' : c₂ * (u₃ + u₁) + c₁ = 0 :=
    (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr h13.symm)
  have hd23 : c₂ * (u₃ - u₂) = 0 := by linear_combination h13' - h12'
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp hd23).resolve_right (sub_ne_zero.mpr h23.symm)
  have hc₁ : c₁ = 0 := by linear_combination h12' - (u₂ + u₁) * hc₂
  have hc₀ : c₀ = 0 := by linear_combination hr₁ - u₁ ^ 2 * hc₂ - u₁ * hc₁
  exact ⟨hc₂, hc₁, hc₀⟩

private lemma hyperbolic_three_points_zero {A B D φ₁ φ₂ φ₃ : ℝ}
    (h12 : φ₁ ≠ φ₂) (h13 : φ₁ ≠ φ₃) (h23 : φ₂ ≠ φ₃)
    (h₁ : A + B * Real.sinh φ₁ + D * Real.cosh φ₁ = 0)
    (h₂ : A + B * Real.sinh φ₂ + D * Real.cosh φ₂ = 0)
    (h₃ : A + B * Real.sinh φ₃ + D * Real.cosh φ₃ = 0) :
    A = 0 ∧ B = 0 ∧ D = 0 := by
  have hquad : ∀ φ : ℝ, A + B * Real.sinh φ + D * Real.cosh φ = 0 →
      (B + D) * Real.exp φ ^ 2 + (2 * A) * Real.exp φ + (D - B) = 0 := by
    intro φ hφ
    have hexp : Real.exp φ * Real.exp (-φ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq, Real.cosh_eq] at hφ
    have hmul : 2 * Real.exp φ * (A + B * ((Real.exp φ - Real.exp (-φ)) / 2) +
        D * ((Real.exp φ + Real.exp (-φ)) / 2)) = 0 := by rw [hφ, mul_zero]
    rw [sq]
    linear_combination hmul + (B - D) * hexp
  obtain ⟨hc₂, hc₁, hc₀⟩ := quadratic_three_roots_zero
    (Real.exp_injective.ne h12) (Real.exp_injective.ne h13) (Real.exp_injective.ne h23)
    (hquad φ₁ h₁) (hquad φ₂ h₂) (hquad φ₃ h₃)
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma pigeonhole_five_signs {P : Fin 5 → Prop}
    (hP : ∀ k : Fin 5, P k ∨ ¬P k) :
    ∃ (i j l : Fin 5), i < j ∧ j < l ∧
      ((P i ∧ P j ∧ P l) ∨ (¬P i ∧ ¬P j ∧ ¬P l)) := by
  rcases hP 0 with h0 | h0 <;> rcases hP 1 with h1 | h1 <;> rcases hP 2 with h2 | h2
  · exact ⟨0, 1, 2, by decide, by decide, Or.inl ⟨h0, h1, h2⟩⟩
  · rcases hP 3 with h3 | h3
    · exact ⟨0, 1, 3, by decide, by decide, Or.inl ⟨h0, h1, h3⟩⟩
    · rcases hP 4 with h4 | h4
      · exact ⟨0, 1, 4, by decide, by decide, Or.inl ⟨h0, h1, h4⟩⟩
      · exact ⟨2, 3, 4, by decide, by decide, Or.inr ⟨h2, h3, h4⟩⟩
  · rcases hP 3 with h3 | h3
    · exact ⟨0, 2, 3, by decide, by decide, Or.inl ⟨h0, h2, h3⟩⟩
    · rcases hP 4 with h4 | h4
      · exact ⟨0, 2, 4, by decide, by decide, Or.inl ⟨h0, h2, h4⟩⟩
      · exact ⟨1, 3, 4, by decide, by decide, Or.inr ⟨h1, h3, h4⟩⟩
  · rcases hP 3 with h3 | h3
    · rcases hP 4 with h4 | h4
      · exact ⟨0, 3, 4, by decide, by decide, Or.inl ⟨h0, h3, h4⟩⟩
      · exact ⟨1, 2, 4, by decide, by decide, Or.inr ⟨h1, h2, h4⟩⟩
    · exact ⟨1, 2, 3, by decide, by decide, Or.inr ⟨h1, h2, h3⟩⟩
  · rcases hP 3 with h3 | h3
    · exact ⟨1, 2, 3, by decide, by decide, Or.inl ⟨h1, h2, h3⟩⟩
    · rcases hP 4 with h4 | h4
      · exact ⟨1, 2, 4, by decide, by decide, Or.inl ⟨h1, h2, h4⟩⟩
      · exact ⟨0, 3, 4, by decide, by decide, Or.inr ⟨h0, h3, h4⟩⟩
  · rcases hP 3 with h3 | h3
    · rcases hP 4 with h4 | h4
      · exact ⟨1, 3, 4, by decide, by decide, Or.inl ⟨h1, h3, h4⟩⟩
      · exact ⟨0, 2, 4, by decide, by decide, Or.inr ⟨h0, h2, h4⟩⟩
    · exact ⟨0, 2, 3, by decide, by decide, Or.inr ⟨h0, h2, h3⟩⟩
  · rcases hP 3 with h3 | h3
    · rcases hP 4 with h4 | h4
      · exact ⟨2, 3, 4, by decide, by decide, Or.inl ⟨h2, h3, h4⟩⟩
      · exact ⟨0, 1, 4, by decide, by decide, Or.inr ⟨h0, h1, h4⟩⟩
    · exact ⟨0, 1, 3, by decide, by decide, Or.inr ⟨h0, h1, h3⟩⟩
  · exact ⟨0, 1, 2, by decide, by decide, Or.inr ⟨h0, h1, h2⟩⟩

/-- Proposition 3.6: If a spacelike rotational surface parametrized by
`\eqref{p21}` on `{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo θ₁ θ₂}` (`0 ≤ a < b`, `θ₁ < θ₂`) is a
`K^α`-translator with speed `v ∈ ℝ₁³`, then `v` is parallel to the spacelike rotation axis
`ℝ e₁` (`v 1 = 0 ∧ v 2 = 0`). -/
theorem speed_parallel_spacelikeAxis_of_spacelike {α a b θ₁ θ₂ : ℝ} {v : Fin 3 → ℝ}
    {f : ℝ → ℝ} {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α v (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    v 1 = 0 ∧ v 2 = 0 := by
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hr₀_pos : 0 < r₀ := lt_of_le_of_lt ha hr₀.1
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have hf_nhds : ∀ᶠ r in nhds r₀, DifferentiableAt ℝ f r := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀] with r hr
    exact hf1.differentiableAt (isOpen_Ioo.mem_nhds hr)
  have hf_at : DifferentiableAt ℝ f r₀ := hf_nhds.self_of_nhds
  have hf2_at : DifferentiableAt ℝ (deriv f) r₀ := hf2.differentiableAt (isOpen_Ioo.mem_nhds hr₀)
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  have hθ₀ : θ₀ ∈ Set.Ioo θ₁ θ₂ := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have hsp : 1 < deriv f r₀ ^ 2 :=
    (rotSpacelikeAxisHyperbolic_spacelike_iff (x := ![r₀, θ₀]) hf_at hr₀_ne).mp
      (hsol ![r₀, θ₀] ⟨hr₀, hθ₀⟩).1
  have hf'_ne : deriv f r₀ ≠ 0 := fun h0 ↦ by rw [h0] at hsp; norm_num at hsp
  have h1_pos : 0 < deriv f r₀ ^ 2 - 1 := sub_pos.mpr hsp
  have hsq_ne : Real.sqrt (deriv f r₀ ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1_pos)
  let K₀ : ℝ := (deriv f r₀ * deriv (deriv f) r₀) / (r₀ * (deriv f r₀ ^ 2 - 1) ^ 2)
  have hrel : ∀ θ ∈ Set.Ioo θ₁ θ₂,
      (v 0 + deriv f r₀ * Real.sinh θ * v 1 - deriv f r₀ * Real.cosh θ * v 2 =
        -Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) ∨
      (v 0 + deriv f r₀ * Real.sinh θ * v 1 - deriv f r₀ * Real.cosh θ * v 2 =
        Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) := by
    intro θ hθmem
    obtain ⟨_, _, hunit, _, htr⟩ := hsol ![r₀, θ] ⟨hr₀, hθmem⟩
    have huniq := (rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg
      (x := ![r₀, θ]) hf_at hr₀_ne hunit).1 hsp
    have hK_eq : PseudoEuclidean.gaussCurv minkowski3Sign
        (rotSpacelikeAxisHyperbolicParam f) N ![r₀, θ] = K₀ := by
      rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
      exact rotSpacelikeAxisHyperbolic_gaussCurv_spacelike (x := ![r₀, θ]) hf_nhds hf2_at hr₀_ne hsp
    rw [hK_eq] at htr
    rcases huniq with hpos | hneg
    · left
      rw [htr, hpos, rotSpacelikeAxisHyperbolicSpacelikeNormal_def,
        minkowski3Inner_smul_left, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      field_simp [hsq_ne]
    · right
      rw [htr, hneg, minkowski3Inner_neg_left,
        rotSpacelikeAxisHyperbolicSpacelikeNormal_def,
        minkowski3Inner_smul_left, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      field_simp [hsq_ne]
  let pts : Fin 5 → ℝ := fun k ↦ θ₁ + ((k : ℝ) + 1) * (θ₂ - θ₁) / 6
  have hpts_mem : ∀ k : Fin 5, pts k ∈ Set.Ioo θ₁ θ₂ := by
    intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast Fin.is_le k
    dsimp [pts]
    constructor <;> nlinarith
  have hpts_strict : StrictMono pts := by
    intro i j hij
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    dsimp [pts]
    nlinarith
  obtain ⟨i, j, l, hij, hjl, hsame⟩ := pigeonhole_five_signs
    (P := fun k ↦ v 0 + deriv f r₀ * Real.sinh (pts k) * v 1 -
      deriv f r₀ * Real.cosh (pts k) * v 2 = -Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α)
    (fun k ↦ by
      rcases hrel (pts k) (hpts_mem k) with hL | hR
      · exact Or.inl hL
      · by_cases hEq : v 0 + deriv f r₀ * Real.sinh (pts k) * v 1 -
            deriv f r₀ * Real.cosh (pts k) * v 2 = -Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α
        · exact Or.inl hEq
        · exact Or.inr hEq)
  have h12 : pts i ≠ pts j := ne_of_lt (hpts_strict hij)
  have h13 : pts i ≠ pts l := ne_of_lt (hpts_strict (lt_trans hij hjl))
  have h23 : pts j ≠ pts l := ne_of_lt (hpts_strict hjl)
  rcases hsame with ⟨hi, hj, hl⟩ | ⟨hi, hj, hl⟩
  · have h1' : (v 0 + Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) +
        (deriv f r₀ * v 1) * Real.sinh (pts i) +
        (-deriv f r₀ * v 2) * Real.cosh (pts i) = 0 := by linear_combination hi
    have h2' : (v 0 + Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) +
        (deriv f r₀ * v 1) * Real.sinh (pts j) +
        (-deriv f r₀ * v 2) * Real.cosh (pts j) = 0 := by linear_combination hj
    have h3' : (v 0 + Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) +
        (deriv f r₀ * v 1) * Real.sinh (pts l) +
        (-deriv f r₀ * v 2) * Real.cosh (pts l) = 0 := by linear_combination hl
    obtain ⟨_, hB, hD⟩ := hyperbolic_three_points_zero h12 h13 h23 h1' h2' h3'
    exact ⟨(mul_eq_zero.mp hB).resolve_left hf'_ne,
      (mul_eq_zero.mp hD).resolve_left (neg_ne_zero.mpr hf'_ne)⟩
  · have hiR : v 0 + deriv f r₀ * Real.sinh (pts i) * v 1 -
        deriv f r₀ * Real.cosh (pts i) * v 2 = Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α :=
      (hrel (pts i) (hpts_mem i)).resolve_left hi
    have hjR : v 0 + deriv f r₀ * Real.sinh (pts j) * v 1 -
        deriv f r₀ * Real.cosh (pts j) * v 2 = Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α :=
      (hrel (pts j) (hpts_mem j)).resolve_left hj
    have hlR : v 0 + deriv f r₀ * Real.sinh (pts l) * v 1 -
        deriv f r₀ * Real.cosh (pts l) * v 2 = Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α :=
      (hrel (pts l) (hpts_mem l)).resolve_left hl
    have h1' : (v 0 - Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) +
        (deriv f r₀ * v 1) * Real.sinh (pts i) +
        (-deriv f r₀ * v 2) * Real.cosh (pts i) = 0 := by linear_combination hiR
    have h2' : (v 0 - Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) +
        (deriv f r₀ * v 1) * Real.sinh (pts j) +
        (-deriv f r₀ * v 2) * Real.cosh (pts j) = 0 := by linear_combination hjR
    have h3' : (v 0 - Real.sqrt (deriv f r₀ ^ 2 - 1) * K₀ ^ α) +
        (deriv f r₀ * v 1) * Real.sinh (pts l) +
        (-deriv f r₀ * v 2) * Real.cosh (pts l) = 0 := by linear_combination hlR
    obtain ⟨_, hB, hD⟩ := hyperbolic_three_points_zero h12 h13 h23 h1' h2' h3'
    exact ⟨(mul_eq_zero.mp hB).resolve_left hf'_ne,
      (mul_eq_zero.mp hD).resolve_left (neg_ne_zero.mpr hf'_ne)⟩

/-! ### 2. Theorem 3.7: Classification and Maximal Domains -/

/-- Generating integrand `√(1 + m⁻² exp(r²))` for spacelike rotational `K^(1/2)`-translators
with spacelike axis. -/
noncomputable def spacelikeAxisSpacelikeProfileHalf (m r : ℝ) : ℝ :=
  Real.sqrt (1 + m⁻¹ ^ 2 * Real.exp (r ^ 2))

/-- Defining equation for `spacelikeAxisSpacelikeProfileHalf`. -/
theorem spacelikeAxisSpacelikeProfileHalf_def (m r : ℝ) :
    spacelikeAxisSpacelikeProfileHalf m r = Real.sqrt (1 + m⁻¹ ^ 2 * Real.exp (r ^ 2)) := rfl

/-- Generating integrand `√(1 + (m - (2α - 1)/(2α) r²)^(2α/(1 - 2α)))` for spacelike rotational
`K^α`-translators with spacelike axis (, repaired sign). -/
noncomputable def spacelikeAxisSpacelikeProfileGen (α m r : ℝ) : ℝ :=
  Real.sqrt (1 + (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)))

/-- Defining equation for `spacelikeAxisSpacelikeProfileGen`. -/
theorem spacelikeAxisSpacelikeProfileGen_def (α m r : ℝ) :
    spacelikeAxisSpacelikeProfileGen α m r =
      Real.sqrt (1 + (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α))) := rfl

private lemma spacelikeAxis_ode_of_translator {α a b θ₁ θ₂ : ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hα : α ≠ 0) (ha : 0 ≤ a) (_hab : a < b) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α ![-1, 0, 0] (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    let u : ℝ → ℝ := fun r ↦ (deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))
    DifferentiableOn ℝ u (Set.Ioo a b) ∧
      (∀ r ∈ Set.Ioo a b, 0 < u r) ∧
      (∀ r ∈ Set.Ioo a b, u r ^ ((α - 1) / α) * deriv u r = -r) := by
  let θ₀ : ℝ := (θ₁ + θ₂) / 2
  have hθ₀ : θ₀ ∈ Set.Ioo θ₁ θ₂ := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have hsp : ∀ r ∈ Set.Ioo a b, 1 < deriv f r ^ 2 := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
    have hf_at := hf1.differentiableAt (isOpen_Ioo.mem_nhds hr)
    exact (rotSpacelikeAxisHyperbolic_spacelike_iff (x := ![r, θ₀]) hf_at hr_ne).mp
      (hsol ![r, θ₀] ⟨hr, hθ₀⟩).1
  have hK_eq : ∀ r ∈ Set.Ioo a b,
      ((deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2)) ^ α =
        1 / Real.sqrt (deriv f r ^ 2 - 1) ∧
      0 < (deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) := by
    intro r hr
    have hr_ne : r ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hr.1)
    have hf_nhds : ∀ᶠ s in nhds r, DifferentiableAt ℝ f s := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hf1.differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hf_at := hf_nhds.self_of_nhds
    have hf2_at := hf2.differentiableAt (isOpen_Ioo.mem_nhds hr)
    obtain ⟨_, _, hunit, hKpos, htr⟩ := hsol ![r, θ₀] ⟨hr, hθ₀⟩
    have huniq := (rotSpacelikeAxisHyperbolic_unitNormal_eq_pos_or_neg
      (x := ![r, θ₀]) hf_at hr_ne hunit).1 (hsp r hr)
    have hKc : PseudoEuclidean.gaussCurv minkowski3Sign
        (rotSpacelikeAxisHyperbolicParam f) N ![r, θ₀] =
        (deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) := by
      rw [gaussCurv_eq_of_unitNormal_eq_or_neg huniq]
      exact rotSpacelikeAxisHyperbolic_gaussCurv_spacelike
        (x := ![r, θ₀]) hf_nhds hf2_at hr_ne (hsp r hr)
    rw [hKc] at hKpos htr
    have h1_pos : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr (hsp r hr)
    have hsq_pos : 0 < Real.sqrt (deriv f r ^ 2 - 1) := Real.sqrt_pos.mpr h1_pos
    rcases huniq with hpos | hneg
    · rw [hpos, rotSpacelikeAxisHyperbolicSpacelikeNormal_def,
        minkowski3Inner_smul_left, minkowski3Inner_apply] at htr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at htr
      have hrhs : (-(1 / Real.sqrt (deriv f r ^ 2 - 1))) *
          (1 * (-1) + deriv f r * Real.sinh θ₀ * 0 - deriv f r * Real.cosh θ₀ * 0) =
          1 / Real.sqrt (deriv f r ^ 2 - 1) := by ring
      rw [hrhs] at htr
      exact ⟨htr, hKpos⟩
    · exfalso
      rw [hneg, minkowski3Inner_neg_left,
        rotSpacelikeAxisHyperbolicSpacelikeNormal_def,
        minkowski3Inner_smul_left, minkowski3Inner_apply] at htr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at htr
      have hrhs : -(-(1 / Real.sqrt (deriv f r ^ 2 - 1)) *
          (1 * (-1) + deriv f r * Real.sinh θ₀ * 0 - deriv f r * Real.cosh θ₀ * 0)) =
          -(1 / Real.sqrt (deriv f r ^ 2 - 1)) := by ring
      rw [hrhs] at htr
      have hpow_pos : 0 < ((deriv f r * deriv (deriv f) r) /
          (r * (deriv f r ^ 2 - 1) ^ 2)) ^ α := Real.rpow_pos_of_pos hKpos α
      have hneg_rhs : -(1 / Real.sqrt (deriv f r ^ 2 - 1)) < 0 :=
        neg_lt_zero.mpr (one_div_pos.mpr hsq_pos)
      linarith
  dsimp only
  let u : ℝ → ℝ := fun r ↦ (deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))
  have hu_pos : ∀ r ∈ Set.Ioo a b, 0 < u r := fun r hr ↦
    Real.rpow_pos_of_pos (sub_pos.mpr (hsp r hr)) _
  have hu_at_deriv : ∀ r ∈ Set.Ioo a b,
      HasDerivAt u (-(deriv f r * deriv (deriv f) r) / (deriv f r ^ 2 - 1) ^ (3 / 2 : ℝ)) r := by
    intro r hr
    have hf2_at : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have h1_pos : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr (hsp r hr)
    have h1_ne : deriv f r ^ 2 - 1 ≠ 0 := ne_of_gt h1_pos
    have hbase : HasDerivAt (fun s ↦ deriv f s ^ 2 - 1) (2 * deriv f r * deriv (deriv f) r) r := by
      convert ((hf2_at.fun_mul hf2_at).sub_const 1) using 1
      · ext s; simp [sq]
      · ring
    have hrpow := hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1_ne)
    convert hrpow using 1
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg (le_of_lt h1_pos)]
    field_simp [h1_ne]
  refine ⟨fun r hr ↦ (hu_at_deriv r hr).differentiableAt.differentiableWithinAt, hu_pos, ?_⟩
  intro r hr
  have hr_pos : 0 < r := lt_of_le_of_lt ha hr.1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h1_pos : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr (hsp r hr)
  have h1_ne : deriv f r ^ 2 - 1 ≠ 0 := ne_of_gt h1_pos
  obtain ⟨heq, hKpos⟩ := hK_eq r hr
  have hu_eq_sqrt : u r = 1 / Real.sqrt (deriv f r ^ 2 - 1) := by
    dsimp [u]
    rw [Real.rpow_neg (le_of_lt h1_pos), ← Real.sqrt_eq_rpow, one_div]
  rw [← hu_eq_sqrt] at heq
  have hK_u : (deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2) = u r ^ (1 / α) := by
    calc (deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2)
        = (((deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2)) ^ α) ^ α⁻¹ :=
          (Real.rpow_rpow_inv (le_of_lt hKpos) hα).symm
      _ = u r ^ (1 / α) := by rw [heq, one_div]
  have hdu : deriv u r = -(deriv f r * deriv (deriv f) r) / (deriv f r ^ 2 - 1) ^ (3 / 2 : ℝ) :=
    (hu_at_deriv r hr).deriv
  have hprod : u r ^ ((α - 1) / α) * deriv u r = -r := by
    have hsplit : u r ^ ((α - 1) / α) = u r ^ (1 : ℝ) * u r ^ (-(1 / α)) := by
      rw [← Real.rpow_add (hu_pos r hr)]
      congr 1; field_simp [hα]; ring
    rw [hsplit, Real.rpow_one, Real.rpow_neg (le_of_lt (hu_pos r hr)), ← hK_u, hdu]
    have hpow_id : (deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ)) *
        ((deriv f r ^ 2 - 1) ^ (3 / 2 : ℝ))⁻¹ = (deriv f r ^ 2 - 1) ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg (le_of_lt h1_pos), ← Real.rpow_add h1_pos]
      congr 1; norm_num
    have hpow_neg2 : (deriv f r ^ 2 - 1) ^ (-2 : ℝ) = ((deriv f r ^ 2 - 1) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt h1_pos)]
      norm_num
    have hnum : deriv f r * deriv (deriv f) r ≠ 0 := by
      intro h0; rw [h0, zero_div] at hKpos; linarith
    dsimp [u]
    calc ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ)) *
          ((deriv f r * deriv (deriv f) r) / (r * (deriv f r ^ 2 - 1) ^ 2))⁻¹) *
            (-(deriv f r * deriv (deriv f) r) / (deriv f r ^ 2 - 1) ^ (3 / 2 : ℝ))
        = -((deriv f r * deriv (deriv f) r) * ((deriv f r * deriv (deriv f) r)⁻¹ *
            (r * (deriv f r ^ 2 - 1) ^ 2))) *
            ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ)) * ((deriv f r ^ 2 - 1) ^ (3 / 2 : ℝ))⁻¹) := by
          rw [inv_div]; ring
      _ = -(r * (deriv f r ^ 2 - 1) ^ 2) * ((deriv f r ^ 2 - 1) ^ 2)⁻¹ := by
          rw [← mul_assoc (deriv f r * deriv (deriv f) r), mul_inv_cancel₀ hnum, one_mul, hpow_id,
            hpow_neg2]
      _ = -r := by
          rw [neg_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h1_ne), mul_one]
  exact hprod

/-- Theorem 3.7 (, necessity): Every spacelike rotational `K^α`-translator with
spacelike axis (`\eqref{p21}`) and speed `(-1, 0, 0)` on
`{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo θ₁ θ₂}` has generating curve `f` given by the integral of
`± spacelikeAxisSpacelikeProfileHalf` (`α = 1/2`) or `± spacelikeAxisSpacelikeProfileGen`
(`α ≠ 1/2`), with the sharp maximal domain constraints. -/
theorem spacelike_spacelikeAxis_classification {α a b θ₁ θ₂ : ℝ} {f : ℝ → ℝ}
    {N : (Fin 2 → ℝ) → Fin 3 → ℝ} (hα : α ≠ 0) (ha : 0 ≤ a) (hab : a < b) (hθ : θ₁ < θ₂)
    (hf1 : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hsol : IsSpacelikeKAlphaTranslatorOn α ![-1, 0, 0] (rotSpacelikeAxisHyperbolicParam f) N
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a b ∧ x 1 ∈ Set.Ioo θ₁ θ₂}) :
    let r₀ : ℝ := (a + b) / 2
    (α = 1 / 2 → ∃ m > 0, ∃ c₀ : ℝ,
      (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in r₀..r, spacelikeAxisSpacelikeProfileHalf m t) ∨
      (∀ r ∈ Set.Ioo a b, f r = c₀ - ∫ t in r₀..r, spacelikeAxisSpacelikeProfileHalf m t)) ∧
    (0 < α ∧ α < 1 / 2 → ∃ m : ℝ,
      ((0 ≤ m) ∨ (m < 0 ∧ Real.sqrt (2 * α / (2 * α - 1) * m) ≤ a)) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in r₀..r, spacelikeAxisSpacelikeProfileGen α m t) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - ∫ t in r₀..r, spacelikeAxisSpacelikeProfileGen α m t)) ∧
    (α < 0 ∨ 1 / 2 < α → ∃ m > 0, b ≤ Real.sqrt (2 * α / (2 * α - 1) * m) ∧
      ∃ c₀ : ℝ,
        (∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in r₀..r, spacelikeAxisSpacelikeProfileGen α m t) ∨
        (∀ r ∈ Set.Ioo a b, f r = c₀ - ∫ t in r₀..r, spacelikeAxisSpacelikeProfileGen α m t)) := by
  let r₀ : ℝ := (a + b) / 2
  have hr₀ : r₀ ∈ Set.Ioo a b := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  obtain ⟨hudiff, hupos, huode⟩ := spacelikeAxis_ode_of_translator hα ha hab hθ hf1 hf2 hsol
  have hθ₀ : (θ₁ + θ₂) / 2 ∈ Set.Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have hsp : ∀ r ∈ Set.Ioo a b, 1 < deriv f r ^ 2 := fun r hr ↦
    (rotSpacelikeAxisHyperbolic_spacelike_iff (x := ![r, (θ₁ + θ₂) / 2])
      (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr))
      (ne_of_gt (lt_of_le_of_lt ha hr.1))).mp (hsol ![r, (θ₁ + θ₂) / 2] ⟨hr, hθ₀⟩).1
  refine ⟨?_, ?_, ?_⟩
  · intro hαh
    have huode' : ∀ r ∈ Set.Ioo a b,
        ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))) ^ (-1 : ℝ) *
          deriv (fun s ↦ (deriv f s ^ 2 - 1) ^ (-(1 / 2 : ℝ))) r = (-1 : ℝ) * r := by
      intro r hr
      have h0 := huode r hr
      have hexp : ((1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) = -1 := by norm_num
      rw [hαh, hexp] at h0
      simpa using h0
    obtain ⟨m, hm, hu_eq⟩ := solve_rpow_ode_half hab hudiff hupos huode'
    have hsq : ∀ r ∈ Set.Ioo a b,
        deriv f r ^ 2 = 1 + m⁻¹ ^ 2 * Real.exp (r ^ 2) ∧
          0 < 1 + m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
      intro r hr
      have h1_pos : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr (hsp r hr)
      have hur : (deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ)) = m * Real.exp (-r ^ 2 / 2) := by
        simpa [neg_div] using hu_eq r hr
      have hsq_u : (deriv f r ^ 2 - 1)⁻¹ = m ^ 2 * Real.exp (-r ^ 2) := by
        have h2 : ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))) ^ 2 = (m * Real.exp (-r ^ 2 / 2)) ^ 2 :=
          congrArg (· ^ 2) hur
        rw [← Real.rpow_natCast ((deriv f r ^ 2 - 1) ^ _), ← Real.rpow_mul (le_of_lt h1_pos)] at h2
        have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one] at h2
        calc (deriv f r ^ 2 - 1)⁻¹ = m ^ 2 * (Real.exp (-r ^ 2 / 2) * Real.exp (-r ^ 2 / 2)) := by
              rw [h2]; ring
          _ = m ^ 2 * Real.exp (-r ^ 2) := by
              rw [← Real.exp_add]; congr 2; ring
      have hsub : deriv f r ^ 2 - 1 = m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
        calc deriv f r ^ 2 - 1 = ((deriv f r ^ 2 - 1)⁻¹)⁻¹ := (inv_inv _).symm
          _ = (m ^ 2 * Real.exp (-r ^ 2))⁻¹ := by rw [hsq_u]
          _ = m⁻¹ ^ 2 * Real.exp (r ^ 2) := by
              rw [mul_inv, inv_pow, Real.exp_neg, inv_inv]
      refine ⟨by linarith, by positivity⟩
    rcases eq_pos_or_neg_sqrt_of_sq_eq hf2.continuousOn hsq with hpos | hneg
    · have hcont : ContinuousOn (spacelikeAxisSpacelikeProfileHalf m) (Set.Ioo a b) := by
        unfold spacelikeAxisSpacelikeProfileHalf
        fun_prop
      obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hpos
      exact ⟨m, hm, c₀, Or.inl hc₀⟩
    · have hcont : ContinuousOn (fun t ↦ -spacelikeAxisSpacelikeProfileHalf m t) (Set.Ioo a b) := by
        unfold spacelikeAxisSpacelikeProfileHalf
        fun_prop
      obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hneg
      refine ⟨m, hm, c₀, Or.inr fun r hr ↦ ?_⟩
      rw [hc₀ r hr, intervalIntegral.integral_neg, sub_eq_add_neg]
  · rintro ⟨hα_pos, hα_lt⟩
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    have hα2_ne : α ≠ 1 / 2 := ne_of_lt hα_lt
    have h2α_neg : 2 * α - 1 < 0 := by linarith
    have h12α_pos : 0 < 1 - 2 * α := by linarith
    have huode' : ∀ r ∈ Set.Ioo a b,
        ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))) ^ ((α - 1) / α) *
          deriv (fun s ↦ (deriv f s ^ 2 - 1) ^ (-(1 / 2 : ℝ))) r = (-1 : ℝ) * r :=
      fun r hr ↦ by simpa using huode r hr
    obtain ⟨m, hm_int⟩ := solve_rpow_ode_ne_half hα_ne hα2_ne hab hudiff hupos huode'
    have hdom : (0 ≤ m) ∨ (m < 0 ∧ Real.sqrt (2 * α / (2 * α - 1) * m) ≤ a) := by
      rcases le_or_gt 0 m with hm0 | hm_neg
      · exact Or.inl hm0
      · right
        refine ⟨hm_neg, ?_⟩
        by_contra hlt
        push Not at hlt
        let r₁ : ℝ := min ((a + b) / 2) ((a + Real.sqrt (2 * α / (2 * α - 1) * m)) / 2)
        have hr₁_mem : r₁ ∈ Set.Ioo a b := by
          dsimp [r₁]
          refine ⟨lt_min (by linarith) (by linarith), min_lt_iff.mpr (Or.inl (by linarith))⟩
        have hr₁_lt : r₁ < Real.sqrt (2 * α / (2 * α - 1) * m) := by
          dsimp [r₁]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hr₁_nonneg : 0 ≤ r₁ := le_trans ha (le_of_lt hr₁_mem.1)
        have hpos_m : 0 ≤ 2 * α / (2 * α - 1) * m :=
          mul_nonneg_of_nonpos_of_nonpos
            (div_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt h2α_neg)) (le_of_lt hm_neg)
        have hr₁_sq : r₁ ^ 2 < 2 * α / (2 * α - 1) * m := by
          calc r₁ ^ 2 < Real.sqrt (2 * α / (2 * α - 1) * m) ^ 2 :=
                sq_lt_sq.mpr (by rw [abs_of_nonneg hr₁_nonneg,
                  abs_of_nonneg (Real.sqrt_nonneg _)]; exact hr₁_lt)
            _ = 2 * α / (2 * α - 1) * m := Real.sq_sqrt hpos_m
        have hbase_pos := (hm_int r₁ hr₁_mem).1
        have hcoeff_neg : (2 * α - 1) / (2 * α) < 0 :=
          div_neg_of_neg_of_pos h2α_neg (by linarith)
        have hmul_gt : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) <
            (2 * α - 1) / (2 * α) * r₁ ^ 2 :=
          mul_lt_mul_of_neg_left hr₁_sq hcoeff_neg
        have hcancel : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) = m := by
          field_simp [hα_ne, ne_of_lt h2α_neg]
        linarith
    have hsq : ∀ r ∈ Set.Ioo a b,
        deriv f r ^ 2 = 1 + (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) ∧
          0 < 1 + (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
      intro r hr
      obtain ⟨hpos_b, hur⟩ := hm_int r hr
      have h1_pos : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr (hsp r hr)
      have hbase_eq : m + (2 * α - 1) / (2 * α) * (-1) * r ^ 2 =
          m - (2 * α - 1) / (2 * α) * r ^ 2 := by ring
      rw [hbase_eq] at hpos_b hur
      have h2 : ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) =
          ((m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (α / (2 * α - 1))) ^ (-2 : ℝ) :=
        congrArg (fun x : ℝ ↦ x ^ (-2 : ℝ)) hur
      rw [← Real.rpow_mul (le_of_lt h1_pos), ← Real.rpow_mul (le_of_lt hpos_b)] at h2
      have hexp1 : -(1 / 2 : ℝ) * (-2 : ℝ) = 1 := by norm_num
      have hexp2 : α / (2 * α - 1) * (-2 : ℝ) = 2 * α / (1 - 2 * α) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_lt h2α_neg) (ne_of_gt h12α_pos)]; ring
      rw [hexp1, Real.rpow_one, hexp2] at h2
      have hrpow_pos : 0 < (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
        Real.rpow_pos_of_pos hpos_b _
      refine ⟨by linarith, by linarith⟩
    rcases eq_pos_or_neg_sqrt_of_sq_eq hf2.continuousOn hsq with hpos | hneg
    · have hcont : ContinuousOn (spacelikeAxisSpacelikeProfileGen α m) (Set.Ioo a b) := by
        refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add ?_)
        refine ContinuousOn.rpow_const ?_ (fun r hr ↦ Or.inl (ne_of_gt ?_))
        · fun_prop
        · have hb := (hm_int r hr).1; linarith
      obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hpos
      exact ⟨m, hdom, c₀, Or.inl hc₀⟩
    · have hcont :
          ContinuousOn (fun t ↦ -spacelikeAxisSpacelikeProfileGen α m t) (Set.Ioo a b) := by
        refine ContinuousOn.neg (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add ?_))
        refine ContinuousOn.rpow_const ?_ (fun r hr ↦ Or.inl (ne_of_gt ?_))
        · fun_prop
        · have hb := (hm_int r hr).1; linarith
      obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hneg
      refine ⟨m, hdom, c₀, Or.inr fun r hr ↦ ?_⟩
      rw [hc₀ r hr, intervalIntegral.integral_neg, sub_eq_add_neg]
  · intro hα_out
    have hα_ne : α ≠ 0 := by rcases hα_out with h | h <;> linarith
    have h2α_ne : 2 * α - 1 ≠ 0 := by rcases hα_out with h | h <;> linarith
    have h12α_ne : 1 - 2 * α ≠ 0 := by rcases hα_out with h | h <;> linarith
    have hα2_ne : α ≠ 1 / 2 := by rcases hα_out with h | h <;> linarith
    have hcoeff_pos : 0 < (2 * α - 1) / (2 * α) := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    have hinv_pos : 0 < 2 * α / (2 * α - 1) := by
      rcases hα_out with h | h
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact div_pos (by linarith) (by linarith)
    have huode' : ∀ r ∈ Set.Ioo a b,
        ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))) ^ ((α - 1) / α) *
          deriv (fun s ↦ (deriv f s ^ 2 - 1) ^ (-(1 / 2 : ℝ))) r = (-1 : ℝ) * r :=
      fun r hr ↦ by simpa using huode r hr
    obtain ⟨m, hm_int⟩ := solve_rpow_ode_ne_half hα_ne hα2_ne hab hudiff hupos huode'
    have hm_pos : 0 < m := by
      have h0 := (hm_int r₀ hr₀).1
      have hr₀_pos : 0 < r₀ := lt_of_le_of_lt ha hr₀.1
      have hterm : 0 < (2 * α - 1) / (2 * α) * r₀ ^ 2 :=
        mul_pos hcoeff_pos (sq_pos_of_ne_zero (ne_of_gt hr₀_pos))
      linarith
    have hb_le : b ≤ Real.sqrt (2 * α / (2 * α - 1) * m) := by
      by_contra hlt
      push Not at hlt
      let r₁ : ℝ := max ((a + b) / 2) ((Real.sqrt (2 * α / (2 * α - 1) * m) + b) / 2)
      have hr₁_mem : r₁ ∈ Set.Ioo a b := by
        dsimp [r₁]
        refine ⟨lt_max_iff.mpr (Or.inl (by linarith)), max_lt (by linarith) (by linarith)⟩
      have hr₁_gt : Real.sqrt (2 * α / (2 * α - 1) * m) < r₁ :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hprod_pos : 0 < 2 * α / (2 * α - 1) * m := mul_pos hinv_pos hm_pos
      have hr₁_sq : 2 * α / (2 * α - 1) * m < r₁ ^ 2 := by
        calc 2 * α / (2 * α - 1) * m = Real.sqrt (2 * α / (2 * α - 1) * m) ^ 2 :=
              (Real.sq_sqrt (le_of_lt hprod_pos)).symm
          _ < r₁ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
                abs_of_pos (lt_of_le_of_lt ha hr₁_mem.1)]; exact hr₁_gt)
      have hbase_pos := (hm_int r₁ hr₁_mem).1
      have hmul_lt : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) <
          (2 * α - 1) / (2 * α) * r₁ ^ 2 := mul_lt_mul_of_pos_left hr₁_sq hcoeff_pos
      have hcancel : (2 * α - 1) / (2 * α) * (2 * α / (2 * α - 1) * m) = m := by
        field_simp [hα_ne, h2α_ne]
      linarith
    have hsq : ∀ r ∈ Set.Ioo a b,
        deriv f r ^ 2 = 1 + (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) ∧
          0 < 1 + (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) := by
      intro r hr
      obtain ⟨hpos_b, hur⟩ := hm_int r hr
      have h1_pos : 0 < deriv f r ^ 2 - 1 := sub_pos.mpr (hsp r hr)
      have hbase_eq : m + (2 * α - 1) / (2 * α) * (-1) * r ^ 2 =
          m - (2 * α - 1) / (2 * α) * r ^ 2 := by ring
      rw [hbase_eq] at hpos_b hur
      have h2 : ((deriv f r ^ 2 - 1) ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) =
          ((m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (α / (2 * α - 1))) ^ (-2 : ℝ) :=
        congrArg (fun x : ℝ ↦ x ^ (-2 : ℝ)) hur
      rw [← Real.rpow_mul (le_of_lt h1_pos), ← Real.rpow_mul (le_of_lt hpos_b)] at h2
      have hexp1 : -(1 / 2 : ℝ) * (-2 : ℝ) = 1 := by norm_num
      have hexp2 : α / (2 * α - 1) * (-2 : ℝ) = 2 * α / (1 - 2 * α) := by
        rw [div_mul_eq_mul_div, div_eq_div_iff h2α_ne h12α_ne]; ring
      rw [hexp1, Real.rpow_one, hexp2] at h2
      have hrpow_pos : 0 < (m - (2 * α - 1) / (2 * α) * r ^ 2) ^ (2 * α / (1 - 2 * α)) :=
        Real.rpow_pos_of_pos hpos_b _
      refine ⟨by linarith, by linarith⟩
    rcases eq_pos_or_neg_sqrt_of_sq_eq hf2.continuousOn hsq with hpos | hneg
    · have hcont : ContinuousOn (spacelikeAxisSpacelikeProfileGen α m) (Set.Ioo a b) := by
        refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add ?_)
        refine ContinuousOn.rpow_const ?_ (fun r hr ↦ Or.inl (ne_of_gt ?_))
        · fun_prop
        · have hb := (hm_int r hr).1; linarith
      obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hpos
      exact ⟨m, hm_pos, hb_le, c₀, Or.inl hc₀⟩
    · have hcont :
          ContinuousOn (fun t ↦ -spacelikeAxisSpacelikeProfileGen α m t) (Set.Ioo a b) := by
        refine ContinuousOn.neg (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add ?_))
        refine ContinuousOn.rpow_const ?_ (fun r hr ↦ Or.inl (ne_of_gt ?_))
        · fun_prop
        · have hb := (hm_int r hr).1; linarith
      obtain ⟨c₀, hc₀⟩ := exists_integral_eq_of_deriv_eq hr₀ hf1 hcont hneg
      refine ⟨m, hm_pos, hb_le, c₀, Or.inr fun r hr ↦ ?_⟩
      rw [hc₀ r hr, intervalIntegral.integral_neg, sub_eq_add_neg]

end Papers.arxiv_2202_06131
