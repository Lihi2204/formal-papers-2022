module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic

/-!
# Shared Combinatorial Definitions for arXiv:2210.07196

This module records shared combinatorial objects for Sections 5 and 6 of Jacob Fox, Sammy Luo, Huy
Tuan Pham, and Yunkun Zhou, *Small subsets with large sumset: Beyond the Cauchy–Davenport bound*
(`arXiv:2210.07196`):

* `behrendSphere`: Behrend's constant-radius sphere in `Fin n → ZMod m`.
* `hadamardProd`: coordinatewise Hadamard product in `Fin m → ZMod 2`.

## Main declarations

* `Papers.arxiv_2210_07196.behrendSphere`
* `Papers.arxiv_2210_07196.hadamardProd`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`):
*  (line 560): `behrendSphere`.
*  (line 621): `hadamardProd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Shared Combinatorial Objects for Sections 5 and 6 -/

/-- Behrend's constant-radius sphere `X_{r, n}(t)` in `Fin n → ZMod m`, consisting of tuples whose
coordinates lift to `{1, ..., r}` (`ZMod.val x i ∈ Set.Icc 1 r`) with squared Euclidean norm
`∑ i, (ZMod.val (x i)) ^ 2 = t`. -/
def behrendSphere (m r n t : ℕ) [NeZero m] : Finset (Fin n → ZMod m) :=
  Finset.univ.filter fun x ↦
    (∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r) ∧
      (∑ i : Fin n, ((x i).val) ^ 2) = t

/-- Definitional unfolding of `behrendSphere`. -/
theorem behrendSphere_def (m r n t : ℕ) [NeZero m] :
    behrendSphere m r n t =
      Finset.univ.filter fun x ↦
        (∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r) ∧
          (∑ i : Fin n, ((x i).val) ^ 2) = t := rfl

@[simp, grind =]
theorem mem_behrendSphere_iff {m r n t : ℕ} [NeZero m] {x : Fin n → ZMod m} :
    x ∈ behrendSphere m r n t ↔
      (∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r) ∧
        (∑ i : Fin n, ((x i).val) ^ 2) = t := by
  simp [behrendSphere_def]

/-- Coordinatewise Hadamard product `(x ⊗ y)_i = x_i * y_i` in `Fin m → ZMod 2`. -/
def hadamardProd {m : ℕ} (x y : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ x i * y i

/-- Definitional unfolding of `hadamardProd`. -/
theorem hadamardProd_def {m : ℕ} (x y : Fin m → ZMod 2) :
    hadamardProd x y = fun i ↦ x i * y i := rfl

@[simp, grind =]
theorem hadamardProd_apply {m : ℕ} (x y : Fin m → ZMod 2) (i : Fin m) :
    hadamardProd x y i = x i * y i := rfl

end Papers.arxiv_2210_07196
