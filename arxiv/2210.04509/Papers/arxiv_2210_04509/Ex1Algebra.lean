module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sema Kazan, Cumali Yıldırım, "Screen Almost
   Semi-Invariant Lightlike Submanifolds of Indefinite Kaehler Manifolds", arXiv:2210.04509,
   https://arxiv.org/abs/2210.04509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Indefinite Linear Algebra and Frame Data for `ℝ¹²₂` and Example 1

Pure finite-dimensional bilinear, complex-structure, and frame calculations on `ℝ¹²₂` and `ℝ⁷`
for Example 1 (`arXiv:2210.04509v1`, `main.tex:485-564`), separated from manifold/bundle
structures to keep module elaboration lightweight.

## Main declarations

- `Papers.arxiv_2210_04509.V12`, `Papers.arxiv_2210_04509.V7`: ambient `ℝ¹²` and parameter
  `ℝ⁷`.
- `Papers.arxiv_2210_04509.indefR12Bilin`, `Papers.arxiv_2210_04509.indefR12J₀`: indefinite
  bilinear form of signature `(-,-,+,...,+)` and linear complex structure `\bar{J}` on `V12`.
- `Papers.arxiv_2210_04509.example1Map`, `Papers.arxiv_2210_04509.ex1LinearMap`,
  `Papers.arxiv_2210_04509.ex1_J_relations`, `Papers.arxiv_2210_04509.ex1_metric_relations`.
-/

public section

open Function

noncomputable section

namespace Papers.arxiv_2210_04509

/-- Ambient 12-dimensional Euclidean space `ℝ¹²` (`main.tex:491`). -/
abbrev V12 := EuclideanSpace ℝ (Fin 12)
/-- 7-dimensional parameter space `ℝ⁷` (`main.tex:499`). -/
abbrev V7 := EuclideanSpace ℝ (Fin 7)

/-- Standard basis vector `∂x_{i+1}` in `V12`. -/
@[expose] def e12 (i : Fin 12) : V12 := EuclideanSpace.single i 1
/-- Standard basis vector `∂y_{i+1}` in `V7`. -/
@[expose] def e7 (i : Fin 7) : V7 := EuclideanSpace.single i 1

@[simp] theorem e12_apply (i j : Fin 12) : e12 i j = if i = j then 1 else 0 := by
  simp [e12, eq_comm]

@[simp] theorem e7_apply (i j : Fin 7) : e7 i j = if i = j then 1 else 0 := by
  simp [e7, eq_comm]

/-- Indefinite symmetric bilinear form `\bar{ρ}` of signature `(-,-,+,+,+,+,+,+,+,+,+,+)` on
`V12` (`main.tex:491-492`). -/
@[expose] def indefR12Bilin : V12 →L[ℝ] V12 →L[ℝ] ℝ :=
  let B₀ : LinearMap.BilinForm ℝ V12 :=
    { toFun := fun p ↦
        { toFun := fun q ↦
            -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3 + p 4 * q 4 + p 5 * q 5 +
              p 6 * q 6 + p 7 * q 7 + p 8 * q 8 + p 9 * q 9 + p 10 * q 10 + p 11 * q 11
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring }
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ LinearMap.toContinuousLinearMap (B₀ p)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [B₀]; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [B₀] }

@[simp] theorem indefR12Bilin_apply (p q : V12) :
    indefR12Bilin p q =
      -p 0 * q 0 - p 1 * q 1 + p 2 * q 2 + p 3 * q 3 + p 4 * q 4 + p 5 * q 5 +
        p 6 * q 6 + p 7 * q 7 + p 8 * q 8 + p 9 * q 9 + p 10 * q 10 + p 11 * q 11 := rfl

theorem indefR12Bilin_symm (p q : V12) : indefR12Bilin p q = indefR12Bilin q p := by
  simp only [indefR12Bilin_apply]
  ring

theorem indefR12Bilin_nondegenerate : indefR12Bilin.toBilinForm.Nondegenerate := by
  have hleft : indefR12Bilin.toBilinForm.SeparatingLeft := by
    intro p hp
    ext i
    fin_cases i
    · exact neg_eq_zero.mp (by simpa using hp (e12 0))
    · exact neg_eq_zero.mp (by simpa using hp (e12 1))
    · simpa using hp (e12 2)
    · simpa using hp (e12 3)
    · simpa using hp (e12 4)
    · simpa using hp (e12 5)
    · simpa using hp (e12 6)
    · simpa using hp (e12 7)
    · simpa using hp (e12 8)
    · simpa using hp (e12 9)
    · simpa using hp (e12 10)
    · simpa using hp (e12 11)
  exact ⟨hleft, fun p hp ↦ hleft p fun q ↦ by
    have h := hp q
    change indefR12Bilin q p = 0 at h
    rw [indefR12Bilin_symm] at h
    exact h⟩

/-- Linear complex structure `\bar{J}` pairing `(x_{2k-1}, x_{2k}) ↦ (-x_{2k}, x_{2k-1})`
on `V12` (`main.tex:524, 547-557`). -/
@[expose] def indefR12J₀ : V12 →L[ℝ] V12 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 12 → ℝ)).symm
        ![-p 1, p 0, -p 3, p 2, -p 5, p 4, -p 7, p 6, -p 9, p 8, -p 11, p 10]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

theorem indefR12J₀_apply (p : V12) :
    indefR12J₀ p = (WithLp.equiv 2 (Fin 12 → ℝ)).symm
      ![-p 1, p 0, -p 3, p 2, -p 5, p 4, -p 7, p 6, -p 9, p 8, -p 11, p 10] := rfl

@[simp] theorem indefR12J₀_e12 (k : Fin 12) :
    indefR12J₀ (e12 k) =
      (![e12 1, -e12 0, e12 3, -e12 2, e12 5, -e12 4,
         e12 7, -e12 6, e12 9, -e12 8, e12 11, -e12 10] : Fin 12 → V12) k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [indefR12J₀_apply, e12]

@[simp] theorem indefR12J₀_single (k : Fin 12) :
    indefR12J₀ (EuclideanSpace.single k 1) =
      (![e12 1, -e12 0, e12 3, -e12 2, e12 5, -e12 4,
         e12 7, -e12 6, e12 9, -e12 8, e12 11, -e12 10] : Fin 12 → V12) k :=
  indefR12J₀_e12 k

theorem indefR12J₀_sq (p : V12) : indefR12J₀ (indefR12J₀ p) = -p := by
  ext i; fin_cases i <;> simp [indefR12J₀_apply]

theorem indefR12Bilin_hermitian (p q : V12) :
    indefR12Bilin (indefR12J₀ p) (indefR12J₀ q) = indefR12Bilin p q := by
  simp [indefR12Bilin_apply, indefR12J₀_apply]
  ring

/-! ### Example 1 Vectors and Linear Tangent Immersion (`main.tex:485-564`) -/

/-- Immersion `F(u, v, t, m, n, l, w) : ℝ⁷ → ℝ¹²₂` from Example 1 (`main.tex:499-504`). -/
@[expose] def example1Map (α β : ℝ) (y : V7) : V12 :=
  (WithLp.equiv 2 (Fin 12 → ℝ)).symm
    ![y 0, y 1, -Real.cos (y 2), Real.sin (y 2),
      -y 2 * Real.cos (y 3), -y 2 * Real.sin (y 3),
      y 4 * Real.cos β - y 6 * Real.sin β, y 4 * Real.sin β + y 6 * Real.cos β,
      Real.cos (y 5), Real.sin (y 5),
      y 0 * Real.cos α - y 1 * Real.sin α, y 0 * Real.sin α + y 1 * Real.cos α]

/-- Frame vector `F₁ = ∂x₁ + cos α ∂x₁₁ + sin α ∂x₁₂` (`main.tex:510`). -/
@[expose] def ex1F1 (α : ℝ) : V12 := e12 0 + Real.cos α • e12 10 + Real.sin α • e12 11

/-- Frame vector `F₂ = ∂x₂ - sin α ∂x₁₁ + cos α ∂x₁₂` (`main.tex:512`). -/
@[expose] def ex1F2 (α : ℝ) : V12 := e12 1 - Real.sin α • e12 10 + Real.cos α • e12 11

/-- Frame vector `F₃ = sin t ∂x₃ + cos t ∂x₄ - cos m ∂x₅ - sin m ∂x₆` (`main.tex:514`). -/
@[expose] def ex1F3 (t m : ℝ) : V12 :=
  Real.sin t • e12 2 + Real.cos t • e12 3 - Real.cos m • e12 4 - Real.sin m • e12 5

/-- Frame vector `F₄ = t sin m ∂x₅ - t cos m ∂x₆` (`main.tex:516`). -/
@[expose] def ex1F4 (t m : ℝ) : V12 := (t * Real.sin m) • e12 4 - (t * Real.cos m) • e12 5

/-- Frame vector `F₅ = cos β ∂x₇ + sin β ∂x₈` (`main.tex:517`). -/
@[expose] def ex1F5 (β : ℝ) : V12 := Real.cos β • e12 6 + Real.sin β • e12 7

/-- Frame vector `F₆ = -sin β ∂x₇ + cos β ∂x₈` (`main.tex:518`). -/
@[expose] def ex1F6 (β : ℝ) : V12 := -Real.sin β • e12 6 + Real.cos β • e12 7

/-- Frame vector `F₇ = -sin l ∂x₉ + cos l ∂x₁₀` (`main.tex:519`). -/
@[expose] def ex1F7 (l : ℝ) : V12 := -Real.sin l • e12 8 + Real.cos l • e12 9

/-- Lightlike transversal vector `N₁ = ½(-∂x₁ + cos α ∂x₁₁ + sin α ∂x₁₂)` (`main.tex:532`). -/
@[expose] def ex1N1 (α : ℝ) : V12 :=
  (1 / 2 : ℝ) • (-e12 0 + Real.cos α • e12 10 + Real.sin α • e12 11)

/-- Lightlike transversal vector `N₂ = ½(-∂x₂ - sin α ∂x₁₁ + cos α ∂x₁₂)` (`main.tex:534`). -/
@[expose] def ex1N2 (α : ℝ) : V12 :=
  (1 / 2 : ℝ) • (-e12 1 - Real.sin α • e12 10 + Real.cos α • e12 11)

/-- Screen transversal vector `W₁ = -cos t ∂x₃ + sin t ∂x₄` (`main.tex:540`). -/
@[expose] def ex1W1 (t : ℝ) : V12 := -Real.cos t • e12 2 + Real.sin t • e12 3

/-- Screen transversal vector `W₂ = -cos l ∂x₉ - sin l ∂x₁₀ = \bar{J} F₇`
(repaired sign in `∂x₁₀` from `main.tex:541`). -/
@[expose] def ex1W2 (l : ℝ) : V12 := -Real.cos l • e12 8 - Real.sin l • e12 9

/-- Screen transversal vector `W₃ = sin t ∂x₃ + cos t ∂x₄ + cos m ∂x₅ + sin m ∂x₆`
(`main.tex:542`). -/
@[expose] def ex1W3 (t m : ℝ) : V12 :=
  Real.sin t • e12 2 + Real.cos t • e12 3 + Real.cos m • e12 4 + Real.sin m • e12 5

@[simp] theorem ex1F1_apply (α : ℝ) (i : Fin 12) :
    ex1F1 α i = (if 0 = i then 1 else 0) + Real.cos α * (if 10 = i then 1 else 0) +
      Real.sin α * (if 11 = i then 1 else 0) := by simp [ex1F1]
@[simp] theorem ex1F2_apply (α : ℝ) (i : Fin 12) :
    ex1F2 α i = (if 1 = i then 1 else 0) - Real.sin α * (if 10 = i then 1 else 0) +
      Real.cos α * (if 11 = i then 1 else 0) := by simp [ex1F2]
@[simp] theorem ex1F3_apply (t m : ℝ) (i : Fin 12) :
    ex1F3 t m i = Real.sin t * (if 2 = i then 1 else 0) + Real.cos t * (if 3 = i then 1 else 0) -
      Real.cos m * (if 4 = i then 1 else 0) -
      Real.sin m * (if 5 = i then 1 else 0) := by simp [ex1F3]
@[simp] theorem ex1F4_apply (t m : ℝ) (i : Fin 12) :
    ex1F4 t m i = t * Real.sin m * (if 4 = i then 1 else 0) -
      t * Real.cos m * (if 5 = i then 1 else 0) := by simp [ex1F4]
@[simp] theorem ex1F5_apply (β : ℝ) (i : Fin 12) :
    ex1F5 β i = Real.cos β * (if 6 = i then 1 else 0) +
      Real.sin β * (if 7 = i then 1 else 0) := by simp [ex1F5]
@[simp] theorem ex1F6_apply (β : ℝ) (i : Fin 12) :
    ex1F6 β i = -Real.sin β * (if 6 = i then 1 else 0) +
      Real.cos β * (if 7 = i then 1 else 0) := by simp [ex1F6]; split_ifs <;> ring
@[simp] theorem ex1F7_apply (l : ℝ) (i : Fin 12) :
    ex1F7 l i = -Real.sin l * (if 8 = i then 1 else 0) +
      Real.cos l * (if 9 = i then 1 else 0) := by simp [ex1F7]; split_ifs <;> ring
@[simp] theorem ex1W1_apply (t : ℝ) (i : Fin 12) :
    ex1W1 t i = -Real.cos t * (if 2 = i then 1 else 0) +
      Real.sin t * (if 3 = i then 1 else 0) := by simp [ex1W1]; split_ifs <;> ring
@[simp] theorem ex1W2_apply (l : ℝ) (i : Fin 12) :
    ex1W2 l i = -Real.cos l * (if 8 = i then 1 else 0) -
      Real.sin l * (if 9 = i then 1 else 0) := by simp [ex1W2]; split_ifs <;> ring
@[simp] theorem ex1W3_apply (t m : ℝ) (i : Fin 12) :
    ex1W3 t m i = Real.sin t * (if 2 = i then 1 else 0) + Real.cos t * (if 3 = i then 1 else 0) +
      Real.cos m * (if 4 = i then 1 else 0) +
      Real.sin m * (if 5 = i then 1 else 0) := by simp [ex1W3]
@[simp] theorem ex1N1_apply (α : ℝ) (i : Fin 12) :
    ex1N1 α i = (1 / 2 : ℝ) * (-(if 0 = i then 1 else 0) +
      Real.cos α * (if 10 = i then 1 else 0) + Real.sin α * (if 11 = i then 1 else 0)) := by
  simp [ex1N1]; split_ifs <;> ring
@[simp] theorem ex1N2_apply (α : ℝ) (i : Fin 12) :
    ex1N2 α i = (1 / 2 : ℝ) * (-(if 1 = i then 1 else 0) -
      Real.sin α * (if 10 = i then 1 else 0) + Real.cos α * (if 11 = i then 1 else 0)) := by
  simp [ex1N2]; split_ifs <;> ring

/-- Verification of all `\bar{J}`-decomposition equations in Example 1 (`main.tex:524-557`)
for all `t ≠ 0` and all angles `α, β, m, l`. -/
theorem ex1_J_relations (α β t m l : ℝ) (ht : t ≠ 0) :
    indefR12J₀ (ex1F1 α) = ex1F2 α ∧
    indefR12J₀ (ex1F5 β) = ex1F6 β ∧
    indefR12J₀ (ex1F7 l) = ex1W2 l ∧
    indefR12J₀ (ex1N1 α) = ex1N2 α ∧
    indefR12J₀ (ex1F3 t m) = ex1W1 t + t⁻¹ • ex1F4 t m ∧
    indefR12J₀ (ex1F4 t m) = (t / 2) • ex1W3 t m - (t / 2) • ex1F3 t m ∧
    indefR12J₀ (ex1W1 t) = -(1 / 2 : ℝ) • ex1F3 t m - (1 / 2 : ℝ) • ex1W3 t m ∧
    indefR12J₀ (ex1W3 t m) = ex1W1 t - t⁻¹ • ex1F4 t m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [ex1F1, ex1F2]
  · ext i; fin_cases i <;> simp [ex1F5, ex1F6]
  · ext i; fin_cases i <;> simp [ex1F7, ex1W2]
  · ext i; fin_cases i <;> simp [ex1N1, ex1N2]
  · ext i; fin_cases i <;> simp [ex1F3, ex1W1, ex1F4, inv_mul_cancel_left₀ ht]
  · ext i; fin_cases i <;> simp [ex1F4, ex1W3, ex1F3] <;> ring
  · ext i; fin_cases i <;> simp [ex1W1, ex1F3, ex1W3] <;> ring
  · ext i; fin_cases i <;> simp [ex1W3, ex1W1, ex1F4, inv_mul_cancel_left₀ ht]

/-- Verification of the metric pairings and non-degeneracy norms in Example 1 (`main.tex:523-548`)
for all `t` and all angles `α, β, m, l`. -/
theorem ex1_metric_relations (α β t m l : ℝ) :
    indefR12Bilin (ex1F1 α) (ex1F1 α) = 0 ∧
    indefR12Bilin (ex1F2 α) (ex1F2 α) = 0 ∧
    indefR12Bilin (ex1F1 α) (ex1F2 α) = 0 ∧
    indefR12Bilin (ex1N1 α) (ex1N1 α) = 0 ∧
    indefR12Bilin (ex1N2 α) (ex1N2 α) = 0 ∧
    indefR12Bilin (ex1F1 α) (ex1N1 α) = 1 ∧
    indefR12Bilin (ex1F2 α) (ex1N2 α) = 1 ∧
    indefR12Bilin (ex1F1 α) (ex1N2 α) = 0 ∧
    indefR12Bilin (ex1F3 t m) (ex1F3 t m) = 2 ∧
    indefR12Bilin (ex1F4 t m) (ex1F4 t m) = t ^ 2 ∧
    indefR12Bilin (ex1F5 β) (ex1F5 β) = 1 ∧
    indefR12Bilin (ex1F6 β) (ex1F6 β) = 1 ∧
    indefR12Bilin (ex1F7 l) (ex1F7 l) = 1 ∧
    indefR12Bilin (ex1W1 t) (ex1W1 t) = 1 ∧
    indefR12Bilin (ex1W2 l) (ex1W2 l) = 1 ∧
    indefR12Bilin (ex1W3 t m) (ex1W3 t m) = 2 ∧
    indefR12Bilin (ex1W1 t) (ex1F3 t m) = 0 ∧
    indefR12Bilin (ex1W3 t m) (ex1F3 t m) = 0 ∧
    indefR12Bilin (ex1W3 t m) (ex1F4 t m) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [indefR12Bilin_apply, ex1F1]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F2]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F1, ex1F2]; ring
  · simp [indefR12Bilin_apply, ex1N1]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1N2]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F1, ex1N1]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F2, ex1N2]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F1, ex1N2]; ring
  · simp [indefR12Bilin_apply, ex1F3]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F4]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F5]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F6]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1F7]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1W1]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1W2]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1W3]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1W1, ex1F3]; ring
  · simp [indefR12Bilin_apply, ex1W3, ex1F3]; ring_nf; simp only [Real.cos_sq']; ring
  · simp [indefR12Bilin_apply, ex1W3, ex1F4]; ring

/-- Tangent-plane linear immersion `ℝ⁷ → ℝ¹²₂` matching `example1Map 0 0` at the regular point
`(0, 0, π/2, 0, 0, 0, 0)` (`main.tex:509-520`). -/
@[expose] def ex1LinearMap : V7 →L[ℝ] V12 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦
        y 0 • ex1F1 0 + y 1 • ex1F2 0 + y 2 • ex1F3 (Real.pi / 2) 0 +
          y 3 • ex1F4 (Real.pi / 2) 0 + y 4 • ex1F5 0 + y 5 • ex1F6 0 + y 6 • ex1F7 0
      map_add' := fun _ _ ↦ by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]
        module
      map_smul' := fun _ _ ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
          RingHom.id_apply] }

theorem ex1LinearMap_apply (y : V7) :
    ex1LinearMap y =
      y 0 • ex1F1 0 + y 1 • ex1F2 0 + y 2 • ex1F3 (Real.pi / 2) 0 +
        y 3 • ex1F4 (Real.pi / 2) 0 + y 4 • ex1F5 0 + y 5 • ex1F6 0 + y 6 • ex1F7 0 := rfl

@[simp] theorem ex1LinearMap_e7_0 : ex1LinearMap (e7 0) = ex1F1 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

@[simp] theorem ex1LinearMap_e7_1 : ex1LinearMap (e7 1) = ex1F2 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

@[simp] theorem ex1LinearMap_e7_2 : ex1LinearMap (e7 2) = ex1F3 (Real.pi / 2) 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

@[simp] theorem ex1LinearMap_e7_3 : ex1LinearMap (e7 3) = ex1F4 (Real.pi / 2) 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

@[simp] theorem ex1LinearMap_e7_4 : ex1LinearMap (e7 4) = ex1F5 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

@[simp] theorem ex1LinearMap_e7_5 : ex1LinearMap (e7 5) = ex1F6 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

@[simp] theorem ex1LinearMap_e7_6 : ex1LinearMap (e7 6) = ex1F7 0 := by
  rw [ex1LinearMap_apply]; ext i; fin_cases i <;> simp [e7]

/-- Explicit continuous linear left inverse of `ex1LinearMap`. -/
@[expose] def ex1LinearLeftInv : V12 →L[ℝ] V7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.equiv 2 (Fin 7 → ℝ)).symm
        ![(z 0 + z 10) / 2, (z 1 + z 11) / 2, (z 2 - z 4) / 2,
          -(2 / Real.pi) * z 5, z 6, z 7, z 9]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

theorem ex1LinearMap_leftInverse : LeftInverse ex1LinearLeftInv ex1LinearMap := by
  intro y
  rw [ex1LinearMap_apply]
  ext i; fin_cases i
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]
    field_simp [Real.pi_ne_zero]
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]
  · simp [ex1LinearLeftInv, ex1F1, ex1F2, ex1F3, ex1F4, ex1F5, ex1F6, ex1F7, e12]

end Papers.arxiv_2210_04509
