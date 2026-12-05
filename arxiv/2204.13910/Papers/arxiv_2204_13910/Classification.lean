module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
U. A. Rozikov, M. V. Velasco, and B. A. Narkuziev,
"Classification in a rotational flow of two-dimensional algebras", arXiv:2204.13910v3 (2024-01-18),
https://arxiv.org/abs/2204.13910. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_13910.FlowStructure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Time-Dependent Classification of the Two-Dimensional Rotational Flow

Formalizes Theorem 2, Case 2 (`cos t₂ = -sin t₂`), Theorem 3 (
the full time-dependent classification of `(rotCubicMatrix t).Alg` across the five regimes of
`t ≥ 0` depicted in `Fig1.jpg`), uncountably many pairwise non-isomorphic algebras in the flow,
and the associativity remark (`\eqref{2.23}`): only `matA1` and `matA2` among the algebras in
Theorem 3 are associative, and `matA2` is both associative and commutative.

## Main declarations

- `RotationalFlow.matACosPos_algEquiv_matACosNeg_neg`: Theorem 2(1)
- `RotationalFlow.not_algEquiv_matACosPos`: Theorem 2(2)
- `RotationalFlow.not_algEquiv_matACosNeg`: Theorem 2(3)
- `RotationalFlow.not_algEquiv_matACosPos_matACosNeg`: Theorem 2(4)
- `RotationalFlow.rotCubicMatrix_algEquiv_matA1_of_pi_mul`,
  `RotationalFlow.rotCubicMatrix_algEquiv_matA0Pos_of_pi_div_two_add`,
  `RotationalFlow.rotCubicMatrix_algEquiv_matA2_of_three_pi_div_four_add`,
  `RotationalFlow.rotCubicMatrix_algEquiv_matACosPos_of_Ioo`,
  `RotationalFlow.rotCubicMatrix_algEquiv_matACosNeg_of_Ioo`: Theorem 3
- `RotationalFlow.rotCubicMatrix_time_classification`, `RotationalFlow.rotFlow_time_classification`:
  exhaustive 5-branch partition theorems for `0 ≤ t` and `s ≤ t` matching Theorem 3 and
  `Fig1.jpg`
- `RotationalFlow.not_algEquiv_rotCubicMatrix_five_pi_div_four_matACosPos_cos`,
  `RotationalFlow.not_algEquiv_rotCubicMatrix_two_pi_div_three_matACosNeg_cos`: counterexamples
  showing that `Theorem 3` requires `|cos t|` (not literal `cos t`) whenever `cos t < 0`
- `RotationalFlow.uncountable_pairwise_non_isomorphic_rotCubicMatrix`: uncountably many
  pairwise non-isomorphic algebras `(rotCubicMatrix t).Alg`
- `RotationalFlow.isAssociative_cubicMatrix_iff`, `RotationalFlow.isAssociative_matA1`,
  `RotationalFlow.isAssociative_matA2`, `RotationalFlow.not_isAssociative_matA0Pos`,
  `RotationalFlow.not_isAssociative_matACosPos`,
  `RotationalFlow.not_isAssociative_matACosNeg`: associativity remark after Theorem 3

## Source correspondence

- `RVN_Class_flow.tex` (`arXiv:2204.13910v3`):
  Theorem 2, Case 2, Theorem 3, `Fig1.jpg`, and the
  associativity equation `\eqref{2.23}` and following remark.
-/

@[expose] public section

namespace Papers.arxiv_2204_13910

namespace RotationalFlow

/-! ### Helper lemmas for basis changes and π-periodicity -/

private lemma changeBasis_diag_eq {M : TwoDimAlgebra.StructMatrix ℝ} {a : ℝ} (ha : a ≠ 0) :
    M.changeBasis (TwoDimAlgebra.gl2Mk a 0 0 a (by simpa [sq] using mul_ne_zero ha ha)) =
      ⟨a * M.α₁, a * M.α₂, a * M.α₃, a * M.α₄, a * M.β₁, a * M.β₂, a * M.β₃, a * M.β₄⟩ := by
  ext <;> simp only [TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₁,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₂,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₃,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_α₄,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₁,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₂,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₃,
    TwoDimAlgebra.StructMatrix.changeBasis_gl2Mk_β₄] <;>
  · field_simp [ha]
    ring

private lemma nonempty_algEquiv_of_toStructMatrix {Q₁ Q₂ : CubicMatrix ℝ 2}
    (g : GL (Fin 2) ℝ) (hg : Q₁.toStructMatrix.changeBasis g = Q₂.toStructMatrix) :
    Nonempty (Q₁.Alg ≃ₙₐ[ℝ] Q₂.Alg) := by
  have he : Nonempty (Q₁.toStructMatrix.Alg ≃ₙₐ[ℝ] Q₂.toStructMatrix.Alg) :=
    (TwoDimAlgebra.StructMatrix.nonempty_algEquiv_iff_exists_changeBasis _ _).mpr ⟨g, hg⟩
  obtain ⟨e⟩ := he
  exact ⟨(Q₁.toStructMatrixAlgEquiv.trans e).trans Q₂.toStructMatrixAlgEquiv.symm⟩

private lemma matACosPos_toAlg_changeBasis_neg (c : ℝ) :
    (matACosPos c).toStructMatrix.changeBasis
      (TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num)) =
      (matACosNeg (-c)).toStructMatrix := by
  rw [changeBasis_diag_eq (by norm_num : (-1 : ℝ) ≠ 0)]
  ext <;> simp

private lemma rotCubicMatrix_add_pi_changeBasis_neg (t : ℝ) :
    (rotCubicMatrix (t + Real.pi)).toStructMatrix.changeBasis
      (TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num)) =
      (rotCubicMatrix t).toStructMatrix := by
  rw [changeBasis_diag_eq (by norm_num : (-1 : ℝ) ≠ 0)]
  ext <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Negating both basis vectors gives an isomorphism `(rotCubicMatrix (t + π)).Alg ≃ₙₐ[ℝ]
(rotCubicMatrix t).Alg`. -/
theorem rotCubicMatrix_algEquiv_add_pi (t : ℝ) :
    Nonempty ((rotCubicMatrix (t + Real.pi)).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t).Alg) :=
  nonempty_algEquiv_of_toStructMatrix
    (TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num))
    (rotCubicMatrix_add_pi_changeBasis_neg t)

/-- Shifting time by `π * k` (`k : ℕ`) preserves the isomorphism class of
`(rotCubicMatrix t).Alg`. -/
theorem rotCubicMatrix_algEquiv_add_nat_pi (t : ℝ) (k : ℕ) :
    Nonempty ((rotCubicMatrix (t + Real.pi * k)).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t).Alg) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact ⟨NonUnitalAlgEquiv.refl ℝ _⟩
  | succ k ih =>
    obtain ⟨ek⟩ := ih
    obtain ⟨e1⟩ := rotCubicMatrix_algEquiv_add_pi (t + Real.pi * k)
    have heq : t + Real.pi * (↑(k + 1) : ℝ) = (t + Real.pi * k) + Real.pi := by
      push_cast; ring
    rw [heq]
    exact ⟨e1.trans ek⟩

/-! ### Theorem 2: Isomorphisms and non-isomorphisms for `matACosPos` and `matACosNeg` -/

/-- `matACosPos c` and `matACosNeg (-c)` are isomorphic as two-dimensional real algebras for
every `c : ℝ` (in particular for `c ∈ (-1, 1) \ {0}`). -/
theorem matACosPos_algEquiv_matACosNeg_neg (c : ℝ) :
    Nonempty ((matACosPos c).Alg ≃ₙₐ[ℝ] (matACosNeg (-c)).Alg) :=
  nonempty_algEquiv_of_toStructMatrix
    (TwoDimAlgebra.gl2Mk (-1) 0 0 (-1) (by norm_num))
    (matACosPos_toAlg_changeBasis_neg c)

private lemma matACosPos_eq_rotCubicMatrix {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    ∃ t : ℝ, Real.cos t = c ∧ Real.sin t = Real.sqrt (1 - c ^ 2) ∧
      rotCubicMatrix t = matACosPos c := by
  refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, Real.sin_arccos c, ?_⟩
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Real.cos_arccos hc1 hc2, Real.sin_arccos]

private lemma matACosNeg_eq_rotCubicMatrix {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    ∃ t : ℝ, Real.cos t = c ∧ Real.sin t = -Real.sqrt (1 - c ^ 2) ∧
      rotCubicMatrix t = matACosNeg c := by
  refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc1 hc2],
    by rw [Real.sin_neg, Real.sin_arccos], ?_⟩
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Real.cos_arccos hc1 hc2, Real.sin_arccos]

private lemma rotCubicMatrix_algEquiv_trig_eq {t₁ t₂ : ℝ}
    (hs1 : Real.sin t₁ ≠ 0) (hc1 : Real.cos t₁ ≠ 0) (h2_ncomm : Real.cos t₂ ≠ -Real.sin t₂)
    (hiso : Nonempty ((rotCubicMatrix t₁).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t₂).Alg)) :
    (Real.cos t₁ = Real.cos t₂ ∧ Real.sin t₁ = Real.sin t₂) ∨
      (Real.cos t₁ = -Real.cos t₂ ∧ Real.sin t₁ = -Real.sin t₂) := by
  obtain ⟨x₁, x₂, y₁, y₂, hsol⟩ :=
    (nonempty_algEquiv_rotCubicMatrix_iff_exists_solvesIsoSystem t₁ t₂).mp hiso
  obtain ⟨_, _, _, _, _, _, _, huv_eq⟩ := solvesIsoSystem_uv_eq hsol
  have hsum_ne : Real.cos t₂ + Real.sin t₂ ≠ 0 := fun h0 ↦ h2_ncomm (by linarith)
  have huv : x₁ + x₂ = y₁ + y₂ := sub_eq_zero.mp ((mul_eq_zero.mp huv_eq).resolve_right hsum_ne)
  obtain ⟨_, _, hsin_sub, _⟩ := solvesIsoSystem_case1_generic hsol huv hs1 hc1
  have hdiff_zero : Real.cos t₁ * Real.sin t₂ = Real.sin t₁ * Real.cos t₂ := by
    rw [Real.sin_sub] at hsin_sub
    linarith
  have hcross : (Real.cos t₁ * Real.sin t₂) ^ 2 = (Real.sin t₁ * Real.cos t₂) ^ 2 := by
    rw [hdiff_zero]
  have hsq1 : Real.cos t₁ ^ 2 + Real.sin t₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq t₁
  have hsq2 : Real.cos t₂ ^ 2 + Real.sin t₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq t₂
  have hcos_sq : Real.cos t₁ ^ 2 = Real.cos t₂ ^ 2 := by nlinarith [hcross, hsq1, hsq2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcos_sq with hce | hce
  · left
    refine ⟨hce, ?_⟩
    rw [hce] at hdiff_zero
    have hcos2_ne : Real.cos t₂ ≠ 0 := by rw [← hce]; exact hc1
    exact mul_left_cancel₀ hcos2_ne (by linarith)
  · right
    refine ⟨hce, ?_⟩
    rw [hce] at hdiff_zero
    have hcos2_ne : Real.cos t₂ ≠ 0 := fun h0 ↦ hc1 (by rw [hce, h0, neg_zero])
    exact mul_left_cancel₀ hcos2_ne (by linarith)

/-- For distinct `c₁, c₂ ∈ (0, 1)`, `matACosPos c₁` and `matACosPos c₂` are not isomorphic. -/
theorem not_algEquiv_matACosPos {c₁ c₂ : ℝ} (hc1 : c₁ ∈ Set.Ioo 0 1)
    (hc2 : c₂ ∈ Set.Ioo 0 1) (hne : c₁ ≠ c₂) :
    ¬ Nonempty ((matACosPos c₁).Alg ≃ₙₐ[ℝ] (matACosPos c₂).Alg) := by
  obtain ⟨t₁, hcos1, hsin1, hq1⟩ := matACosPos_eq_rotCubicMatrix (by linarith [hc1.1]) hc1.2.le
  obtain ⟨t₂, hcos2, hsin2, hq2⟩ := matACosPos_eq_rotCubicMatrix (by linarith [hc2.1]) hc2.2.le
  rw [← hq1, ← hq2]
  intro hiso
  have hs1_pos : 0 < Real.sin t₁ := by
    rw [hsin1]
    exact Real.sqrt_pos.mpr (by nlinarith [hc1.1, hc1.2])
  have hs2_pos : 0 < Real.sin t₂ := by
    rw [hsin2]
    exact Real.sqrt_pos.mpr (by nlinarith [hc2.1, hc2.2])
  have h2_ncomm : Real.cos t₂ ≠ -Real.sin t₂ := by linarith [hc2.1, hcos2, hs2_pos]
  rcases rotCubicMatrix_algEquiv_trig_eq hs1_pos.ne' (by linarith [hc1.1, hcos1])
      h2_ncomm hiso with ⟨hce, _⟩ | ⟨hce, _⟩
  · exact hne (by linarith)
  · linarith [hc1.1, hc2.1, hcos1, hcos2]

/-- For distinct `c₁, c₂ ∈ (0, 1)`, `matACosNeg c₁` and `matACosNeg c₂` are not isomorphic. -/
theorem not_algEquiv_matACosNeg {c₁ c₂ : ℝ} (hc1 : c₁ ∈ Set.Ioo 0 1)
    (hc2 : c₂ ∈ Set.Ioo 0 1) (hne : c₁ ≠ c₂) :
    ¬ Nonempty ((matACosNeg c₁).Alg ≃ₙₐ[ℝ] (matACosNeg c₂).Alg) := by
  obtain ⟨t₁, hcos1, hsin1, hq1⟩ := matACosNeg_eq_rotCubicMatrix (by linarith [hc1.1]) hc1.2.le
  obtain ⟨t₂, hcos2, hsin2, hq2⟩ := matACosNeg_eq_rotCubicMatrix (by linarith [hc2.1]) hc2.2.le
  rw [← hq1, ← hq2]
  intro hiso
  have hs1_neg : Real.sin t₁ < 0 := by
    rw [hsin1]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [hc1.1, hc1.2]))
  have hs2_neg : Real.sin t₂ < 0 := by
    rw [hsin2]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [hc2.1, hc2.2]))
  have h2_ncomm : Real.cos t₂ ≠ -Real.sin t₂ := by
    intro h0
    have hcomm1 : Real.cos t₁ = -Real.sin t₁ := cos_eq_neg_sin_of_algEquiv hiso h0
    have hsq1 : Real.cos t₁ ^ 2 + Real.sin t₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq t₁
    have hsq2 : Real.cos t₂ ^ 2 + Real.sin t₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq t₂
    have hcos_sq1 : Real.cos t₁ ^ 2 = 1 / 2 := by nlinarith [hsq1, hcomm1]
    have hcos_sq2 : Real.cos t₂ ^ 2 = 1 / 2 := by nlinarith [hsq2, h0]
    have hc_sq : c₁ ^ 2 = c₂ ^ 2 := by nlinarith [hcos1, hcos2, hcos_sq1, hcos_sq2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with h | h
    · exact hne h
    · linarith [hc1.1, hc2.1]
  rcases rotCubicMatrix_algEquiv_trig_eq hs1_neg.ne (by linarith [hc1.1, hcos1])
      h2_ncomm hiso with ⟨hce, _⟩ | ⟨hce, _⟩
  · exact hne (by linarith)
  · linarith [hc1.1, hc2.1, hcos1, hcos2]

/-- For all `c₁, c₂ ∈ (0, 1)`, `matACosPos c₁` is not isomorphic to `matACosNeg c₂`. -/
theorem not_algEquiv_matACosPos_matACosNeg {c₁ c₂ : ℝ} (hc1 : c₁ ∈ Set.Ioo 0 1)
    (hc2 : c₂ ∈ Set.Ioo 0 1) :
    ¬ Nonempty ((matACosPos c₁).Alg ≃ₙₐ[ℝ] (matACosNeg c₂).Alg) := by
  obtain ⟨t₁, hcos1, hsin1, hq1⟩ := matACosPos_eq_rotCubicMatrix (by linarith [hc1.1]) hc1.2.le
  obtain ⟨t₂, hcos2, hsin2, hq2⟩ := matACosNeg_eq_rotCubicMatrix (by linarith [hc2.1]) hc2.2.le
  rw [← hq1, ← hq2]
  intro hiso
  have hs1_pos : 0 < Real.sin t₁ := by
    rw [hsin1]
    exact Real.sqrt_pos.mpr (by nlinarith [hc1.1, hc1.2])
  have hs2_neg : Real.sin t₂ < 0 := by
    rw [hsin2]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr (by nlinarith [hc2.1, hc2.2]))
  have h1_ncomm : Real.cos t₁ ≠ -Real.sin t₁ := by linarith [hc1.1, hcos1, hs1_pos]
  have h2_ncomm : Real.cos t₂ ≠ -Real.sin t₂ := by
    intro h0
    exact h1_ncomm (cos_eq_neg_sin_of_algEquiv hiso h0)
  rcases rotCubicMatrix_algEquiv_trig_eq hs1_pos.ne' (by linarith [hc1.1, hcos1])
      h2_ncomm hiso with ⟨_, hse⟩ | ⟨hce, _⟩
  · linarith [hs1_pos, hs2_neg, hse]
  · linarith [hc1.1, hc2.1, hcos1, hcos2]

/-! ### Theorem 3: Time-dependent classification of `(rotCubicMatrix t).Alg` -/

/-- At `t = π * k` (`k : ℕ`), `(rotCubicMatrix t).Alg` is isomorphic to `matA1.Alg`. -/
theorem rotCubicMatrix_algEquiv_matA1_of_pi_mul (k : ℕ) :
    Nonempty ((rotCubicMatrix (Real.pi * k)).Alg ≃ₙₐ[ℝ] matA1.Alg) := by
  have h0 := rotCubicMatrix_algEquiv_add_nat_pi 0 k
  rw [zero_add, rotCubicMatrix_zero] at h0
  exact h0

/-- At `t = π / 2 + π * k` (`k : ℕ`), `(rotCubicMatrix t).Alg` is isomorphic to `matA0Pos.Alg`. -/
theorem rotCubicMatrix_algEquiv_matA0Pos_of_pi_div_two_add (k : ℕ) :
    Nonempty ((rotCubicMatrix (Real.pi / 2 + Real.pi * k)).Alg ≃ₙₐ[ℝ] matA0Pos.Alg) := by
  have h0 := rotCubicMatrix_algEquiv_add_nat_pi (Real.pi / 2) k
  rw [rotCubicMatrix_pi_div_two] at h0
  exact h0

/-- At `t = 3π / 4 + π * k` (`k : ℕ`), `(rotCubicMatrix t).Alg` is isomorphic to `matA2.Alg`. -/
theorem rotCubicMatrix_algEquiv_matA2_of_three_pi_div_four_add (k : ℕ) :
    Nonempty ((rotCubicMatrix (3 * Real.pi / 4 + Real.pi * k)).Alg ≃ₙₐ[ℝ] matA2.Alg) := by
  obtain ⟨e1⟩ := rotCubicMatrix_algEquiv_add_nat_pi (3 * Real.pi / 4) k
  rw [rotCubicMatrix_three_pi_div_four] at e1
  obtain ⟨e2⟩ := matANeg2_algEquiv_matA2
  exact ⟨e1.trans e2⟩

private lemma rotCubicMatrix_eq_matACosPos_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    rotCubicMatrix t = matACosPos (Real.cos t) := by
  have hsin : Real.sin t = Real.sqrt (1 - Real.cos t ^ 2) := by
    have hnonneg : 0 ≤ Real.sin t :=
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])).le
    have h1 : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq t]
    rw [h1, Real.sqrt_sq hnonneg]
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hsin]

private lemma rotCubicMatrix_eq_matACosNeg_of_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    rotCubicMatrix t = matACosPos (Real.cos t) := by
  have hsin : Real.sin t = Real.sqrt (1 - Real.cos t ^ 2) := by
    have hnonneg : 0 ≤ Real.sin t :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos]) ht.2).le
    have h1 : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq t]
    rw [h1, Real.sqrt_sq hnonneg]
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hsin]

/-- For `t ∈ (π * k, π / 2 + π * k)` (`k : ℕ`), `(rotCubicMatrix t).Alg` is isomorphic to
`(matACosPos |cos t|).Alg` with `|cos t| ∈ (0, 1)`. -/
theorem rotCubicMatrix_algEquiv_matACosPos_of_Ioo (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi * k) (Real.pi / 2 + Real.pi * k)) :
    |Real.cos t| ∈ Set.Ioo 0 1 ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] (matACosPos |Real.cos t|).Alg) := by
  set u := t - Real.pi * k
  have hu : u ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_u : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have hcos_lt : Real.cos u < 1 := by
    have hlt := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩ hu.1
    simpa using hlt
  have ht_eq : t = u + Real.pi * k := by ring
  have habs : |Real.cos t| = Real.cos u := by
    rw [ht_eq, mul_comm Real.pi (k : ℝ), Real.cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1]
    · simpa using abs_of_pos hcos_u
    · simpa using abs_of_neg (neg_lt_zero.mpr hcos_u)
  refine ⟨?_, ?_⟩
  · rw [habs]
    exact ⟨hcos_u, hcos_lt⟩
  · rw [habs]
    obtain ⟨ek⟩ := rotCubicMatrix_algEquiv_add_nat_pi u k
    rw [← ht_eq, rotCubicMatrix_eq_matACosPos_of_Ioo hu] at ek
    exact ⟨ek⟩

/-- For `t ∈ (π / 2 + π * k, π + π * k)` (`k : ℕ`), `(rotCubicMatrix t).Alg` is isomorphic to
`(matACosNeg |cos t|).Alg` with `|cos t| ∈ (0, 1)` (at `t = 3π / 4 + π * k`, this reduces to
`matA2`). -/
theorem rotCubicMatrix_algEquiv_matACosNeg_of_Ioo (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (Real.pi / 2 + Real.pi * k) (Real.pi + Real.pi * k)) :
    |Real.cos t| ∈ Set.Ioo 0 1 ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] (matACosNeg |Real.cos t|).Alg) := by
  set u := t - Real.pi * k
  have hu : u ∈ Set.Ioo (Real.pi / 2) Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcos_neg : Real.cos u < 0 := by
    have hlt := Real.strictAntiOn_cos ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩ hu.1
    simpa using hlt
  have hcos_gt : -1 < Real.cos u := by
    have hlt := Real.strictAntiOn_cos ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩
      ⟨Real.pi_pos.le, le_refl Real.pi⟩ hu.2
    simpa using hlt
  have ht_eq : t = u + Real.pi * k := by ring
  have habs : |Real.cos t| = -Real.cos u := by
    rw [ht_eq, mul_comm Real.pi (k : ℝ), Real.cos_add_nat_mul_pi]
    rcases neg_one_pow_eq_or ℝ k with h1 | h1 <;> rw [h1]
    · simpa using abs_of_neg hcos_neg
    · simpa [abs_neg] using abs_of_pos (neg_pos.mpr hcos_neg)
  refine ⟨?_, ?_⟩
  · rw [habs]
    exact ⟨by linarith, by linarith⟩
  · rw [habs]
    obtain ⟨ek⟩ := rotCubicMatrix_algEquiv_add_nat_pi u k
    rw [← ht_eq, rotCubicMatrix_eq_matACosNeg_of_Ioo hu] at ek
    obtain ⟨e2⟩ := matACosPos_algEquiv_matACosNeg_neg (Real.cos u)
    exact ⟨ek.trans e2⟩

/-- Exhaustive time-partition classification: for every `t ≥ 0`, `(rotCubicMatrix t).Alg` falls
into one of the five disjoint time sets and admits the corresponding algebra isomorphism. -/
theorem rotCubicMatrix_time_classification {t : ℝ} (ht : 0 ≤ t) :
    ((∃ k : ℕ, t = Real.pi * k) ∧ Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] matA1.Alg)) ∨
    ((∃ k : ℕ, t = Real.pi / 2 + Real.pi * k) ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] matA0Pos.Alg)) ∨
    ((∃ k : ℕ, t = 3 * Real.pi / 4 + Real.pi * k) ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] matA2.Alg)) ∨
    ((∃ k : ℕ, t ∈ Set.Ioo (Real.pi * k) (Real.pi / 2 + Real.pi * k)) ∧
      |Real.cos t| ∈ Set.Ioo 0 1 ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] (matACosPos |Real.cos t|).Alg)) ∨
    ((∃ k : ℕ, t ∈ Set.Ioo (Real.pi / 2 + Real.pi * k) (Real.pi + Real.pi * k) ∧
        t ≠ 3 * Real.pi / 4 + Real.pi * k) ∧
      |Real.cos t| ∈ Set.Ioo 0 1 ∧
      Nonempty ((rotCubicMatrix t).Alg ≃ₙₐ[ℝ] (matACosNeg |Real.cos t|).Alg)) := by
  let k : ℕ := Int.toNat ⌊t / Real.pi⌋
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfloor_nn : 0 ≤ ⌊t / Real.pi⌋ := Int.floor_nonneg.mpr (div_nonneg ht hpi.le)
  have hk_le : Real.pi * k ≤ t := by
    have hk_eq : (k : ℝ) = (⌊t / Real.pi⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfloor_nn
    rw [hk_eq]
    exact (le_div_iff₀' hpi).mp (Int.floor_le (t / Real.pi))
  have hk_lt : t < Real.pi * (k + 1) := by
    have hk_eq : (k : ℝ) = (⌊t / Real.pi⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfloor_nn
    rw [hk_eq]
    exact (div_lt_iff₀' hpi).mp (Int.lt_floor_add_one (t / Real.pi))
  rcases eq_or_lt_of_le hk_le with hkt | hgt
  · rw [← hkt]
    exact Or.inl ⟨⟨k, rfl⟩, rotCubicMatrix_algEquiv_matA1_of_pi_mul k⟩
  · rcases lt_trichotomy t (Real.pi / 2 + Real.pi * k) with hlt2 | heq2 | hgt2
    · obtain ⟨hm, he⟩ := rotCubicMatrix_algEquiv_matACosPos_of_Ioo k ⟨hgt, hlt2⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨k, hgt, hlt2⟩, hm, he⟩)))
    · rw [heq2]
      exact Or.inr (Or.inl ⟨⟨k, rfl⟩, rotCubicMatrix_algEquiv_matA0Pos_of_pi_div_two_add k⟩)
    · have hlt_pi : t < Real.pi + Real.pi * k := by linarith
      rcases eq_or_ne t (3 * Real.pi / 4 + Real.pi * k) with heq3 | hne3
      · rw [heq3]
        exact Or.inr (Or.inr (Or.inl ⟨⟨k, rfl⟩,
          rotCubicMatrix_algEquiv_matA2_of_three_pi_div_four_add k⟩))
      · obtain ⟨hm, he⟩ :=
          rotCubicMatrix_algEquiv_matACosNeg_of_Ioo k ⟨hgt2, hlt_pi⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨k, ⟨hgt2, hlt_pi⟩, hne3⟩, hm, he⟩)))

/-- Two-parameter flow partition classification: for every `s ≤ t` (in particular on the flow
domain `0 ≤ s ≤ t`), `(rotFlow s t).Alg` falls into one of the five regimes according to
`t - s`. -/
theorem rotFlow_time_classification {s t : ℝ} (hst : s ≤ t) :
    ((∃ k : ℕ, t - s = Real.pi * k) ∧ Nonempty ((rotFlow s t).Alg ≃ₙₐ[ℝ] matA1.Alg)) ∨
    ((∃ k : ℕ, t - s = Real.pi / 2 + Real.pi * k) ∧
      Nonempty ((rotFlow s t).Alg ≃ₙₐ[ℝ] matA0Pos.Alg)) ∨
    ((∃ k : ℕ, t - s = 3 * Real.pi / 4 + Real.pi * k) ∧
      Nonempty ((rotFlow s t).Alg ≃ₙₐ[ℝ] matA2.Alg)) ∨
    ((∃ k : ℕ, t - s ∈ Set.Ioo (Real.pi * k) (Real.pi / 2 + Real.pi * k)) ∧
      |Real.cos (t - s)| ∈ Set.Ioo 0 1 ∧
      Nonempty ((rotFlow s t).Alg ≃ₙₐ[ℝ] (matACosPos |Real.cos (t - s)|).Alg)) ∨
    ((∃ k : ℕ, t - s ∈ Set.Ioo (Real.pi / 2 + Real.pi * k) (Real.pi + Real.pi * k) ∧
        t - s ≠ 3 * Real.pi / 4 + Real.pi * k) ∧
      |Real.cos (t - s)| ∈ Set.Ioo 0 1 ∧
      Nonempty ((rotFlow s t).Alg ≃ₙₐ[ℝ] (matACosNeg |Real.cos (t - s)|).Alg)) := by
  rw [rotFlow_def]
  exact rotCubicMatrix_time_classification (sub_nonneg.mpr hst)

/-- Counterexample showing that odd `π`-intervals require `|cos t|` rather than literal `cos t`:
`t = 5π/4` lies in `(π * 1, π/2 + π * 1)`, yet `cos (5π/4) = -√2/2 ∉ (0, 1)` and
`(rotCubicMatrix (5π/4)).Alg` is not isomorphic to `(matACosPos (cos (5π/4))).Alg`. -/
theorem not_algEquiv_rotCubicMatrix_five_pi_div_four_matACosPos_cos :
    (5 * Real.pi / 4 ∈ Set.Ioo (Real.pi * (1 : ℕ)) (Real.pi / 2 + Real.pi * (1 : ℕ))) ∧
      Real.cos (5 * Real.pi / 4) ∉ Set.Ioo (0 : ℝ) 1 ∧
      ¬ Nonempty ((rotCubicMatrix (5 * Real.pi / 4)).Alg ≃ₙₐ[ℝ]
        (matACosPos (Real.cos (5 * Real.pi / 4))).Alg) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_four]
  have hsin : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
  have hmem : 5 * Real.pi / 4 ∈ Set.Ioo (Real.pi * (1 : ℕ)) (Real.pi / 2 + Real.pi * (1 : ℕ)) := by
    constructor <;> norm_num <;> linarith
  have hnot : Real.cos (5 * Real.pi / 4) ∉ Set.Ioo (0 : ℝ) 1 := by
    rw [hcos]
    intro h
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith [h.1, hpos]
  refine ⟨hmem, hnot, ?_⟩
  intro ⟨e⟩
  rw [hcos, matACosPos_neg_sqrt_two_div_two] at e
  obtain ⟨e2⟩ := matANeg2_algEquiv_matA2
  let f := e.trans e2
  have hcomm : ∀ u v : (rotCubicMatrix (5 * Real.pi / 4)).Alg, u * v = v * u := by
    intro u v
    apply f.injective
    have hcA2 : ∀ x y : matA2.Alg, x * y = y * x := by
      rw [CubicMatrix.isCommutative_alg_iff]
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
    rw [map_mul, map_mul, hcA2]
  have hcns := (isCommutative_rotCubicMatrix_iff (5 * Real.pi / 4)).mp hcomm
  rw [hcos, hsin] at hcns
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  linarith

/-- Counterexample showing that the negative-cosine branch requires `|cos t|` rather than literal
`cos t`: `t = 2π/3` lies in `(π/2, π) \ {3π/4}`, yet `cos (2π/3) = -1/2 ∉ (0, 1)` and
`(rotCubicMatrix (2π/3)).Alg` is not isomorphic to `(matACosNeg (cos (2π/3))).Alg`. -/
theorem not_algEquiv_rotCubicMatrix_two_pi_div_three_matACosNeg_cos :
    (2 * Real.pi / 3 ∈ Set.Ioo (Real.pi / 2 + Real.pi * (0 : ℕ)) (Real.pi + Real.pi * (0 : ℕ)) ∧
      2 * Real.pi / 3 ≠ 3 * Real.pi / 4 + Real.pi * (0 : ℕ)) ∧
      Real.cos (2 * Real.pi / 3) ∉ Set.Ioo (0 : ℝ) 1 ∧
      ¬ Nonempty ((rotCubicMatrix (2 * Real.pi / 3)).Alg ≃ₙₐ[ℝ]
        (matACosNeg (Real.cos (2 * Real.pi / 3))).Alg) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsqrt : Real.sqrt (1 - (2 ^ 2 : ℝ)⁻¹) = Real.sqrt 3 / 2 := by
    have hsq : 1 - (2 ^ 2 : ℝ)⁻¹ = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hmem : 2 * Real.pi / 3 ∈
      Set.Ioo (Real.pi / 2 + Real.pi * (0 : ℕ)) (Real.pi + Real.pi * (0 : ℕ)) := by
    constructor <;> norm_num <;> linarith
  have hne : 2 * Real.pi / 3 ≠ 3 * Real.pi / 4 + Real.pi * (0 : ℕ) := by
    norm_num
    linarith
  have hnot : Real.cos (2 * Real.pi / 3) ∉ Set.Ioo (0 : ℝ) 1 := by
    rw [hcos]
    intro h
    linarith [h.1]
  refine ⟨⟨hmem, hne⟩, hnot, ?_⟩
  intro ⟨e⟩
  have hq : rotCubicMatrix (2 * Real.pi / 3) = matACosPos (-(1 / 2)) := by
    ext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [hcos, hsin, hsqrt]
  rw [hq] at e
  rw [hcos] at e
  obtain ⟨e1⟩ := matACosPos_algEquiv_matACosNeg_neg (-(1 / 2))
  obtain ⟨e2⟩ := matACosPos_algEquiv_matACosNeg_neg (1 / 2)
  rw [neg_neg] at e1
  have hbad : Nonempty ((matACosPos (1 / 2)).Alg ≃ₙₐ[ℝ] (matACosNeg (1 / 2)).Alg) :=
    ⟨(e2.trans e.symm).trans e1⟩
  exact not_algEquiv_matACosPos_matACosNeg ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hbad

/-- The rotational flow contains uncountably many pairwise non-isomorphic algebras:
distinct `t₁, t₂ ∈ (0, π / 2)` produce non-isomorphic algebras `(rotCubicMatrix t₁).Alg` and
`(rotCubicMatrix t₂).Alg`. -/
theorem uncountable_pairwise_non_isomorphic_rotCubicMatrix :
    Set.Pairwise (Set.Ioo 0 (Real.pi / 2)) fun t₁ t₂ ↦
      ¬ Nonempty ((rotCubicMatrix t₁).Alg ≃ₙₐ[ℝ] (rotCubicMatrix t₂).Alg) := by
  intro t₁ ht1 t₂ ht2 hne hiso
  have hcos1 : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht1.1, Real.pi_pos], ht1.2⟩
  have hcos1_lt : Real.cos t₁ < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨ht1.1.le, by linarith [ht1.2, Real.pi_pos]⟩ ht1.1
  have hcos2 : 0 < Real.cos t₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht2.1, Real.pi_pos], ht2.2⟩
  have hcos2_lt : Real.cos t₂ < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨ht2.1.le, by linarith [ht2.2, Real.pi_pos]⟩ ht2.1
  have hcos_ne : Real.cos t₁ ≠ Real.cos t₂ := fun h ↦
    hne (Real.injOn_cos ⟨ht1.1.le, by linarith [ht1.2, Real.pi_pos]⟩
      ⟨ht2.1.le, by linarith [ht2.2, Real.pi_pos]⟩ h)
  rw [rotCubicMatrix_eq_matACosPos_of_Ioo ht1, rotCubicMatrix_eq_matACosPos_of_Ioo ht2] at hiso
  exact not_algEquiv_matACosPos ⟨hcos1, hcos1_lt⟩ ⟨hcos2, hcos2_lt⟩ hcos_ne hiso

/-! ### Associativity of the algebras in the flow (`\eqref{2.23}` and Remark) -/

private lemma stdBasis_mul_stdBasis_assoc_iff {R : Type*} [CommRing R] (Q : CubicMatrix R 2) :
    (∀ u v w : Q.Alg, (u * v) * w = u * (v * w)) ↔
      ∀ i j k : Fin 2, (Q.stdBasis i * Q.stdBasis j) * Q.stdBasis k =
        Q.stdBasis i * (Q.stdBasis j * Q.stdBasis k) := by
  refine ⟨fun h i j k ↦ h _ _ _, fun h u v w ↦ ?_⟩
  have hre : ∀ x : Q.Alg, x = x.coords 0 • Q.stdBasis 0 + x.coords 1 • Q.stdBasis 1 := by
    intro x
    ext i
    fin_cases i <;> simp
  rw [hre u, hre v, hre w]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  have h000 := h 0 0 0; have h001 := h 0 0 1; have h010 := h 0 1 0; have h011 := h 0 1 1
  have h100 := h 1 0 0; have h101 := h 1 0 1; have h110 := h 1 1 0; have h111 := h 1 1 1
  rw [h000, h001, h010, h011, h100, h101, h110, h111]

/-- Coordinatewise associativity criterion (`\eqref{2.23}`) for a `2 × 2 × 2` cubic matrix. -/
theorem isAssociative_cubicMatrix_iff {R : Type*} [CommRing R] (Q : CubicMatrix R 2) :
    (∀ u v w : Q.Alg, (u * v) * w = u * (v * w)) ↔
      ∀ i j k l : Fin 2,
        ∑ r : Fin 2, Q.entry i j r * Q.entry r k l =
          ∑ r : Fin 2, Q.entry i r l * Q.entry j k r := by
  rw [stdBasis_mul_stdBasis_assoc_iff]
  have hcoord : ∀ i j k l : Fin 2,
      ((Q.stdBasis i * Q.stdBasis j) * Q.stdBasis k).coords l =
        ∑ r : Fin 2, Q.entry i j r * Q.entry r k l ∧
      (Q.stdBasis i * (Q.stdBasis j * Q.stdBasis k)).coords l =
        ∑ r : Fin 2, Q.entry i r l * Q.entry j k r := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      exact ⟨by simp [CubicMatrix.stdBasis_mul_stdBasis, Fin.sum_univ_two],
        by simp [CubicMatrix.stdBasis_mul_stdBasis, Fin.sum_univ_two]; ring⟩
  constructor
  · intro h i j k l
    rw [← (hcoord i j k l).1, ← (hcoord i j k l).2, h i j k]
  · intro h i j k
    ext l
    rw [(hcoord i j k l).1, (hcoord i j k l).2, h i j k l]

/-- `matA1.Alg` is associative. -/
theorem isAssociative_matA1 : ∀ u v w : matA1.Alg, (u * v) * w = u * (v * w) := by
  rw [isAssociative_cubicMatrix_iff]
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_two]

/-- `matA2.Alg` is associative. -/
theorem isAssociative_matA2 : ∀ u v w : matA2.Alg, (u * v) * w = u * (v * w) := by
  rw [isAssociative_cubicMatrix_iff]
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_two]

/-- `matA2.Alg` is commutative. -/
theorem isCommutative_matA2 : ∀ u v : matA2.Alg, u * v = v * u := by
  rw [CubicMatrix.isCommutative_alg_iff]
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- `matA0Pos.Alg` is not associative. -/
theorem not_isAssociative_matA0Pos : ¬ (∀ u v w : matA0Pos.Alg, (u * v) * w = u * (v * w)) := by
  rw [isAssociative_cubicMatrix_iff]
  intro h
  have h0 := h 0 0 0 0
  simp [Fin.sum_univ_two] at h0

/-- For `c ∈ (0, 1)`, `(matACosPos c).Alg` is not associative. -/
theorem not_isAssociative_matACosPos {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    ¬ (∀ u v w : (matACosPos c).Alg, (u * v) * w = u * (v * w)) := by
  rw [isAssociative_cubicMatrix_iff]
  intro h
  have h01 := h 0 0 1 1
  simp only [Fin.sum_univ_two, Fin.isValue, matACosPos_0_0_0, matACosPos_0_0_1,
    matACosPos_0_1_1, matACosPos_1_1_1, matACosPos_0_1_0] at h01
  have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hc.1, hc.2])
  have hc_pos : 0 < c := hc.1
  nlinarith [h01, hc_pos, hs_pos]

/-- For `c ∈ (0, 1)` with `c ≠ √2 / 2`, `(matACosNeg c).Alg` is not associative (whereas at
`c = √2 / 2`, `matACosNeg (√2 / 2) = matA2` is associative). -/
theorem not_isAssociative_matACosNeg {c : ℝ} (hc : c ∈ Set.Ioo 0 1) (hne : c ≠ Real.sqrt 2 / 2) :
    ¬ (∀ u v w : (matACosNeg c).Alg, (u * v) * w = u * (v * w)) := by
  rw [isAssociative_cubicMatrix_iff]
  intro h
  have h01 := h 0 0 1 1
  simp only [Fin.sum_univ_two, Fin.isValue, matACosNeg_0_0_0, matACosNeg_0_0_1,
    matACosNeg_0_1_1, matACosNeg_1_1_1, matACosNeg_0_1_0] at h01
  have hs_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hc.1, hc.2])
  have hc_pos : 0 < c := hc.1
  have hdiff : Real.sqrt (1 - c ^ 2) * (Real.sqrt (1 - c ^ 2) - c) = 0 := by linarith [h01]
  have hsc : Real.sqrt (1 - c ^ 2) = c :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hs_pos.ne')
  have hsq : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have hc_sq : c ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [hsc, hsq, h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc_sq with heq | heq
  · exact hne heq
  · have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith [hc_pos, hpos, heq]

end RotationalFlow

end Papers.arxiv_2204_13910
