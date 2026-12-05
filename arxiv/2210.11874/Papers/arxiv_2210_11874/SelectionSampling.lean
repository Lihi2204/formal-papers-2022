module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Natali, Geert Leus, "Blind
   Polynomial Regression", arXiv:2210.11874 (v1), https://arxiv.org/abs/2210.11874. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.PascalVandermonde
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selection Sampling for Blind Polynomial Regression

Formalization of the selection sampling formulation for blind polynomial regression from
Alberto Natali and Geert Leus, *Blind Polynomial Regression* (`arXiv:2210.11874v1`).

When the unknown input locations are constrained to lie on a known candidate grid
`xGrid : Fin G → ℝ` (`G` candidate points) and `N` observations across `L` polynomial channels of
order `K` are represented by selection matrix `Φ : Matrix (Fin N) (Fin G) ℝ` and coefficient
matrix `W : Matrix (Fin K) (Fin L) ℝ`, the selection sampling objective minimizes
`‖Y - Φ * Vbar * W‖ ^ 2` in the Frobenius norm, where `Vbar = Matrix.vandermondeMat xGrid K`.
Projecting out `W` via the Moore–Penrose pseudoinverse `(Φ * Vbar).pinv` yields an exact
Pythagorean decomposition and reduces the problem to minimizing
`‖(1 - (Φ * Vbar) * (Φ * Vbar).pinv) * Y‖ ^ 2` over selection patterns.

## Main declarations

- `Papers.«arxiv-2210.11874».selectionMatrix`: indicator selection matrix associated with an index
  map `σ : Fin N → Fin G`, with `Papers.«arxiv-2210.11874».selectionMatrix_def`,
  `Papers.«arxiv-2210.11874».selectionMatrix_apply`, and
  `Papers.«arxiv-2210.11874».selectionMatrix_injective`.
- `Papers.«arxiv-2210.11874».IsSelectionMatrix`: predicate characterizing selection matrices, with
  `Papers.«arxiv-2210.11874».isSelectionMatrix_def` and
  `Papers.«arxiv-2210.11874».isSelectionMatrix_selectionMatrix`.
- `Papers.«arxiv-2210.11874».IsInjectiveSelectionMatrix`: predicate characterizing injective
  selection matrices, with `Papers.«arxiv-2210.11874».isInjectiveSelectionMatrix_def`,
  `Papers.«arxiv-2210.11874».isInjectiveSelectionMatrix_selectionMatrix`, and
  `Papers.«arxiv-2210.11874».IsInjectiveSelectionMatrix.isSelectionMatrix`.
- `Papers.«arxiv-2210.11874».selectionMatrix_mulVec`,
  `Papers.«arxiv-2210.11874».selectionMatrix_mul_vandermondeMat`, and
  `Papers.«arxiv-2210.11874».mulVec_injective_selectionMatrix_mul_vandermondeMat`: row-selection
  action on vectors and rectangular Vandermonde matrices, and full column rank `K` under
  injective grid sampling when `K ≤ N`.
- `Papers.«arxiv-2210.11874».selectionRegLoss` and
  `Papers.«arxiv-2210.11874».selectionReducedLoss`: Frobenius selection-regression loss and
  variable-projected reduced loss, with `Papers.«arxiv-2210.11874».selectionRegLoss_def` and
  `Papers.«arxiv-2210.11874».selectionReducedLoss_def`.
- `Papers.«arxiv-2210.11874».selectionRegLoss_pythagorean`,
  `Papers.«arxiv-2210.11874».selectionReducedLoss_le_selectionRegLoss`,
  `Papers.«arxiv-2210.11874».selectionRegLoss_pinv_eq`,
  `Papers.«arxiv-2210.11874».selectionRegLoss_eq_reduced_iff_of_mulVec_injective`, and
  `Papers.«arxiv-2210.11874».selectionReducedLoss_eq_zero_of_grid_factorization`: Pythagorean
  orthogonal decomposition of the selection loss, global optimality of the Moore–Penrose
  coefficient estimate, uniqueness of the minimizer, the normal-equation pseudoinverse formula
  `((Φ * Vbar)ᵀ * (Φ * Vbar))⁻¹ * (Φ * Vbar)ᵀ` when `(Φ * Vbar).mulVec` is injective, and
  exact zero reduced loss for grid-factorized observations.
- `Papers.«arxiv-2210.11874».card_unordered_selection_subsets`,
  `Papers.«arxiv-2210.11874».card_strictMono_selection_maps`,
  `Papers.«arxiv-2210.11874».card_injective_selection_maps`, and
  `Papers.«arxiv-2210.11874».natCard_isInjectiveSelectionMatrix`: combinatorial search-space
  cardinalities `Nat.choose G N` for unordered `N`-element subsets and strictly monotone index maps,
  and `Nat.descFactorial G N` for injective index maps and injective selection matrices.
- `Papers.«arxiv-2210.11874».selectionSampling_grid_recovery_witness`: concrete
  `N = 2, G = 4, K = 2, L = 2` non-vacuity and grid-recovery witness.

## Source correspondence

- `arXiv:2210.11874v1` (Natali & Leus, *Blind Polynomial Regression*, Proposed Problem Solutions —
  Selection Sampling): selection matrix definition, row-subsampling action on `Vbar`, Frobenius
  variable-projection reduction via the Moore–Penrose pseudoinverse (using the corrected
  full-column-rank normal-equation inverse `((Φ * Vbar)ᵀ * (Φ * Vbar))⁻¹ * (Φ * Vbar)ᵀ`),
  combinatorial search-space cardinalities, and concrete grid recovery.
-/

@[expose] public section

namespace Papers.arxiv_2210_11874

open scoped Matrix

/-! ### 1. Selection matrices and Vandermonde row subsampling -/

section SelectionMatrices

/-- The `N × G` indicator selection matrix associated with an index map `σ : Fin N → Fin G`,
whose `(i, g)`-entry is `1` when `g = σ i` and `0` otherwise. -/
def selectionMatrix {N G : ℕ} (σ : Fin N → Fin G) : Matrix (Fin N) (Fin G) ℝ :=
  Matrix.of fun i g ↦ if g = σ i then 1 else 0

/-- Definitional equality for `selectionMatrix`. -/
theorem selectionMatrix_def {N G : ℕ} (σ : Fin N → Fin G) :
    selectionMatrix σ = Matrix.of fun i g ↦ if g = σ i then 1 else 0 :=
  rfl

/-- Entry formula for `selectionMatrix`. -/
@[simp]
theorem selectionMatrix_apply {N G : ℕ} (σ : Fin N → Fin G) (i : Fin N) (g : Fin G) :
    selectionMatrix σ i g = if g = σ i then 1 else 0 :=
  rfl

/-- `selectionMatrix` is injective on index maps `Fin N → Fin G`. -/
theorem selectionMatrix_injective {N G : ℕ} :
    Function.Injective (selectionMatrix (N := N) (G := G)) := by
  intro σ₁ σ₂ h
  ext i
  have hi := congr_fun (congr_fun h i) (σ₁ i)
  simp only [selectionMatrix_apply, ↓reduceIte] at hi
  by_contra hne
  have hne' : σ₁ i ≠ σ₂ i := fun hEq ↦ hne (congr_arg Fin.val hEq)
  rw [ite_eq_right hne'] at hi
  exact one_ne_zero hi

/-- Predicate asserting that `Φ : Matrix (Fin N) (Fin G) ℝ` is a selection matrix
`selectionMatrix σ` for some index map `σ : Fin N → Fin G`. -/
def IsSelectionMatrix {N G : ℕ} (Φ : Matrix (Fin N) (Fin G) ℝ) : Prop :=
  ∃ σ : Fin N → Fin G, Φ = selectionMatrix σ

/-- Definitional equivalence for `IsSelectionMatrix`. -/
theorem isSelectionMatrix_def {N G : ℕ} (Φ : Matrix (Fin N) (Fin G) ℝ) :
    IsSelectionMatrix Φ ↔ ∃ σ : Fin N → Fin G, Φ = selectionMatrix σ :=
  Iff.rfl

/-- Every `selectionMatrix σ` satisfies `IsSelectionMatrix`. -/
theorem isSelectionMatrix_selectionMatrix {N G : ℕ} (σ : Fin N → Fin G) :
    IsSelectionMatrix (selectionMatrix σ) :=
  ⟨σ, rfl⟩

/-- Predicate asserting that `Φ : Matrix (Fin N) (Fin G) ℝ` is an injective selection matrix
`selectionMatrix σ` for some injective index map `σ : Fin N → Fin G`. -/
def IsInjectiveSelectionMatrix {N G : ℕ} (Φ : Matrix (Fin N) (Fin G) ℝ) : Prop :=
  ∃ σ : Fin N → Fin G, Function.Injective σ ∧ Φ = selectionMatrix σ

/-- Definitional equivalence for `IsInjectiveSelectionMatrix`. -/
theorem isInjectiveSelectionMatrix_def {N G : ℕ} (Φ : Matrix (Fin N) (Fin G) ℝ) :
    IsInjectiveSelectionMatrix Φ ↔
      ∃ σ : Fin N → Fin G, Function.Injective σ ∧ Φ = selectionMatrix σ :=
  Iff.rfl

/-- Every injective index map `σ` induces an injective selection matrix. -/
theorem isInjectiveSelectionMatrix_selectionMatrix {N G : ℕ} {σ : Fin N → Fin G}
    (hσ : Function.Injective σ) : IsInjectiveSelectionMatrix (selectionMatrix σ) :=
  ⟨σ, hσ, rfl⟩

/-- Every injective selection matrix is a selection matrix. -/
theorem IsInjectiveSelectionMatrix.isSelectionMatrix {N G : ℕ} {Φ : Matrix (Fin N) (Fin G) ℝ}
    (hΦ : IsInjectiveSelectionMatrix Φ) : IsSelectionMatrix Φ := by
  obtain ⟨σ, _, rfl⟩ := hΦ
  exact ⟨σ, rfl⟩

private lemma sum_ite_eq_mul {G : ℕ} (g₀ : Fin G) (f : Fin G → ℝ) :
    ∑ g : Fin G, (if g = g₀ then (1 : ℝ) else 0) * f g = f g₀ := by
  rw [Finset.sum_eq_single g₀]
  · simp
  · intro g _ hg
    rw [ite_eq_right hg, zero_mul]
  · simp

/-- Multiplying `selectionMatrix σ` on the right by `v : Fin G → ℝ` selects the entries
`i ↦ v (σ i)`. -/
theorem selectionMatrix_mulVec {N G : ℕ} (σ : Fin N → Fin G) (v : Fin G → ℝ) (i : Fin N) :
    (selectionMatrix σ *ᵥ v) i = v (σ i) := by
  simp only [Matrix.mulVec, dotProduct, selectionMatrix_apply]
  exact sum_ite_eq_mul (σ i) v

/-- Multiplying `selectionMatrix σ` on the right by the grid Vandermonde matrix
`Matrix.vandermondeMat xGrid K` yields the subsampled Vandermonde matrix
`Matrix.vandermondeMat (xGrid ∘ σ) K`. -/
theorem selectionMatrix_mul_vandermondeMat {N G : ℕ} (σ : Fin N → Fin G)
    (xGrid : Fin G → ℝ) (K : ℕ) :
    selectionMatrix σ * Matrix.vandermondeMat xGrid K = Matrix.vandermondeMat (xGrid ∘ σ) K := by
  ext i j
  rw [Matrix.mul_apply, Matrix.vandermondeMat_apply, Function.comp_apply]
  simp only [selectionMatrix_apply, Matrix.vandermondeMat_apply]
  exact sum_ite_eq_mul (σ i) fun g ↦ xGrid g ^ (j : ℕ)

/-- When `σ : Fin N → Fin G` and `xGrid : Fin G → ℝ` are injective and `K ≤ N`, the subsampled
Vandermonde matrix `selectionMatrix σ * Matrix.vandermondeMat xGrid K` has injective `mulVec`
and full column rank `K`. -/
theorem mulVec_injective_selectionMatrix_mul_vandermondeMat {N G K : ℕ}
    {σ : Fin N → Fin G} {xGrid : Fin G → ℝ}
    (hσ : Function.Injective σ) (hx : Function.Injective xGrid) (hK : K ≤ N) :
    Function.Injective (selectionMatrix σ * Matrix.vandermondeMat xGrid K).mulVec ∧
      (selectionMatrix σ * Matrix.vandermondeMat xGrid K).rank = K := by
  rw [selectionMatrix_mul_vandermondeMat]
  have hKN : K ≤ Fintype.card (Fin N) := by simpa using hK
  exact ⟨Matrix.mulVec_injective_vandermondeMat_of_injective (hx.comp hσ) hKN,
    Matrix.rank_vandermondeMat_of_injective (hx.comp hσ) hKN⟩

end SelectionMatrices

/-! ### 2. Selection sampling objective and Moore–Penrose variable projection -/

section VariableProjection

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Squared Frobenius selection-regression objective `‖Y - Φ * Vbar * W‖ ^ 2`. -/
noncomputable def selectionRegLoss {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ)
    (W : Matrix (Fin K) (Fin L) ℝ) : ℝ :=
  ‖Y - Φ * Vbar * W‖ ^ 2

/-- Definitional equality for `selectionRegLoss`. -/
theorem selectionRegLoss_def {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ)
    (W : Matrix (Fin K) (Fin L) ℝ) :
    selectionRegLoss Y Vbar Φ W = ‖Y - Φ * Vbar * W‖ ^ 2 :=
  rfl

/-- Variable-projected squared Frobenius selection objective
`‖(1 - (Φ * Vbar) * (Φ * Vbar).pinv) * Y‖ ^ 2` obtained after substituting the Moore–Penrose
pseudoinverse solution for `W`. -/
noncomputable def selectionReducedLoss {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ) : ℝ :=
  ‖(1 - (Φ * Vbar) * (Φ * Vbar).pinv) * Y‖ ^ 2

/-- Definitional equality for `selectionReducedLoss`. -/
theorem selectionReducedLoss_def {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ) :
    selectionReducedLoss Y Vbar Φ = ‖(1 - (Φ * Vbar) * (Φ * Vbar).pinv) * Y‖ ^ 2 :=
  rfl

private lemma sub_mul_eq_proj_add {N K L : ℕ} (A : Matrix (Fin N) (Fin K) ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) (W : Matrix (Fin K) (Fin L) ℝ) :
    Y - A * W = (1 - A * A.pinv) * Y + A * (A.pinv * Y - W) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private lemma frobenius_inner_proj_mul_eq_zero {N K L : ℕ}
    (A : Matrix (Fin N) (Fin K) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ)
    (W : Matrix (Fin K) (Fin L) ℝ) :
    ⟪(1 - A * A.pinv) * Y, A * (A.pinv * Y - W)⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hHerm : (1 - A * A.pinv)ᴴ = 1 - A * A.pinv := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (Matrix.isHermitian_mul_pinv A).eq]
  have hOrtho : (1 - A * A.pinv) * A = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  calc (((1 - A * A.pinv) * Y)ᴴ * (A * (A.pinv * Y - W))).trace
      = (Yᴴ * (1 - A * A.pinv)ᴴ * (A * (A.pinv * Y - W))).trace := by
          rw [Matrix.conjTranspose_mul]
    _ = (Yᴴ * ((1 - A * A.pinv) * A) * (A.pinv * Y - W)).trace := by
          rw [hHerm]
          simp only [Matrix.mul_assoc]
    _ = (0 : Matrix (Fin L) (Fin L) ℝ).trace := by
          rw [hOrtho, Matrix.mul_zero, Matrix.zero_mul]
    _ = 0 := Matrix.trace_zero (Fin L) ℝ

/-- **Pythagorean decomposition for selection sampling.** For all matrices `Y`, `Vbar`, `Φ`, and
`W`, the squared Frobenius residual decomposes orthogonally into the variable-projected loss plus
the squared norm of `(Φ * Vbar) * ((Φ * Vbar).pinv * Y - W)`. -/
theorem selectionRegLoss_pythagorean {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ)
    (W : Matrix (Fin K) (Fin L) ℝ) :
    selectionRegLoss Y Vbar Φ W =
      selectionReducedLoss Y Vbar Φ + ‖(Φ * Vbar) * ((Φ * Vbar).pinv * Y - W)‖ ^ 2 := by
  rw [selectionRegLoss_def, selectionReducedLoss_def, sub_mul_eq_proj_add (Φ * Vbar) Y W,
    norm_add_sq_real, frobenius_inner_proj_mul_eq_zero, mul_zero, add_zero]

/-- The variable-projected reduced loss is a global lower bound on `selectionRegLoss Y Vbar Φ W`
for every coefficient matrix `W`. -/
theorem selectionReducedLoss_le_selectionRegLoss {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ)
    (W : Matrix (Fin K) (Fin L) ℝ) :
    selectionReducedLoss Y Vbar Φ ≤ selectionRegLoss Y Vbar Φ W := by
  rw [selectionRegLoss_pythagorean]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Evaluating `selectionRegLoss` at the Moore–Penrose estimate `W = (Φ * Vbar).pinv * Y` achieves
`selectionReducedLoss Y Vbar Φ`. -/
theorem selectionRegLoss_pinv_eq {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ) :
    selectionRegLoss Y Vbar Φ ((Φ * Vbar).pinv * Y) = selectionReducedLoss Y Vbar Φ := by
  rw [selectionRegLoss_pythagorean, sub_self, Matrix.mul_zero, norm_zero, sq, mul_zero, add_zero]

/-- When `(Φ * Vbar).mulVec` is injective (full column rank), `W = (Φ * Vbar).pinv * Y` is the
unique minimizer achieving `selectionReducedLoss Y Vbar Φ`, and `(Φ * Vbar).pinv` equals
`((Φ * Vbar)ᵀ * (Φ * Vbar))⁻¹ * (Φ * Vbar)ᵀ`. -/
theorem selectionRegLoss_eq_reduced_iff_of_mulVec_injective {N G K L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℝ)
    (Vbar : Matrix (Fin G) (Fin K) ℝ)
    (Φ : Matrix (Fin N) (Fin G) ℝ)
    (W : Matrix (Fin K) (Fin L) ℝ)
    (h : Function.Injective (Φ * Vbar).mulVec) :
    (selectionRegLoss Y Vbar Φ W = selectionReducedLoss Y Vbar Φ ↔
        W = (Φ * Vbar).pinv * Y) ∧
      (Φ * Vbar).pinv = ((Φ * Vbar)ᵀ * (Φ * Vbar))⁻¹ * (Φ * Vbar)ᵀ := by
  refine ⟨⟨fun heq ↦ ?_, ?_⟩, ?_⟩
  · rw [selectionRegLoss_pythagorean, add_eq_left, sq_eq_zero_iff, norm_eq_zero] at heq
    have hD : (Φ * Vbar).pinv * Y - W = 0 := by
      ext k j
      have hcol : (Φ * Vbar) *ᵥ (fun i ↦ ((Φ * Vbar).pinv * Y - W) i j) = (Φ * Vbar) *ᵥ 0 := by
        ext r
        have hr := congr_fun (congr_fun heq r) j
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hr
      exact congr_fun (h hcol) k
    exact (sub_eq_zero.mp hD).symm
  · rintro rfl
    exact selectionRegLoss_pinv_eq Y Vbar Φ
  · simpa using Matrix.pinv_eq_of_mulVec_injective h

/-- If the observation matrix factorizes on the candidate grid as
`Y = Matrix.vandermondeMat (xGrid ∘ σ) K * W`, then the variable-projected reduced loss vanishes
at `Φ = selectionMatrix σ`. -/
theorem selectionReducedLoss_eq_zero_of_grid_factorization {N G K L : ℕ}
    (xGrid : Fin G → ℝ) (σ : Fin N → Fin G) (W : Matrix (Fin K) (Fin L) ℝ)
    {Y : Matrix (Fin N) (Fin L) ℝ} (hY : Y = Matrix.vandermondeMat (xGrid ∘ σ) K * W) :
    selectionReducedLoss Y (Matrix.vandermondeMat xGrid K) (selectionMatrix σ) = 0 := by
  subst hY
  have hle := selectionReducedLoss_le_selectionRegLoss
    (Matrix.vandermondeMat (xGrid ∘ σ) K * W) (Matrix.vandermondeMat xGrid K)
    (selectionMatrix σ) W
  have hnn : 0 ≤ selectionReducedLoss (Matrix.vandermondeMat (xGrid ∘ σ) K * W)
      (Matrix.vandermondeMat xGrid K) (selectionMatrix σ) := by
    rw [selectionReducedLoss_def]
    exact sq_nonneg _
  rw [selectionRegLoss_def, selectionMatrix_mul_vandermondeMat, sub_self, norm_zero,
    zero_pow two_ne_zero] at hle
  exact le_antisymm hle hnn

end VariableProjection

/-! ### 3. Combinatorial search-space cardinalities -/

section Combinatorics

/-- The number of unordered `N`-element subsets of a `G`-point grid `Fin G` is `Nat.choose G N`. -/
theorem card_unordered_selection_subsets (G N : ℕ) :
    Fintype.card {s : Finset (Fin G) // s.card = N} = Nat.choose G N := by
  have e : {s : Finset (Fin G) // s.card = N} ≃
      {s : Finset (Fin G) // s ∈ (Finset.univ : Finset (Fin G)).powersetCard N} :=
    Equiv.subtypeEquivRight fun s ↦ by
      rw [Finset.mem_powersetCard, and_iff_right (Finset.subset_univ s)]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The number of strictly monotone index selection maps `Fin N → Fin G` is `Nat.choose G N`,
matching the `N`-sparse ordered binary selection pattern count. -/
theorem card_strictMono_selection_maps (N G : ℕ) :
    Fintype.card {σ : Fin N → Fin G // StrictMono σ} = Nat.choose G N := by
  have e : {σ : Fin N → Fin G // StrictMono σ} ≃ {s : Finset (Fin G) // s.card = N} :=
    { toFun := fun σ ↦ ⟨Finset.univ.image σ.1, by
        rw [Finset.card_image_of_injective _ σ.2.injective, Finset.card_univ, Fintype.card_fin]⟩
      invFun := fun s ↦ ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
      left_inv := fun σ ↦ Subtype.ext <| (Finset.orderEmbOfFin_unique
        (s := Finset.univ.image σ.1)
        (by rw [Finset.card_image_of_injective _ σ.2.injective, Finset.card_univ,
          Fintype.card_fin])
        (fun j ↦ Finset.mem_image_of_mem σ.1 (Finset.mem_univ j)) σ.2).symm
      right_inv := fun s ↦ by
        ext x
        simp [Finset.image_orderEmbOfFin_univ] }
  rw [Fintype.card_congr e, card_unordered_selection_subsets]

/-- The number of injective index selection maps `Fin N → Fin G` is `Nat.descFactorial G N`. -/
theorem card_injective_selection_maps (N G : ℕ) :
    Fintype.card {σ : Fin N → Fin G // Function.Injective σ} = Nat.descFactorial G N := by
  have e : {σ : Fin N → Fin G // Function.Injective σ} ≃ (Fin N ↪ Fin G) :=
    { toFun := fun σ ↦ ⟨σ.1, σ.2⟩
      invFun := fun f ↦ ⟨f, f.injective⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- The number of injective `N × G` selection matrices is `Nat.descFactorial G N`, contrasting
the unconstrained injective row-selection count `G! / (G - N)!` with the ordered count
`Nat.choose G N`. -/
theorem natCard_isInjectiveSelectionMatrix (N G : ℕ) :
    Nat.card {Φ : Matrix (Fin N) (Fin G) ℝ // IsInjectiveSelectionMatrix Φ} =
      Nat.descFactorial G N := by
  let f : {σ : Fin N → Fin G // Function.Injective σ} →
      {Φ : Matrix (Fin N) (Fin G) ℝ // IsInjectiveSelectionMatrix Φ} :=
    fun σ ↦ ⟨selectionMatrix σ.1, isInjectiveSelectionMatrix_selectionMatrix σ.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun σ₁ σ₂ h ↦ Subtype.ext (selectionMatrix_injective (congr_arg Subtype.val h)),
      fun Φ ↦ ?_⟩
    obtain ⟨σ, hσ, hEq⟩ := Φ.2
    exact ⟨⟨σ, hσ⟩, Subtype.ext hEq.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    card_injective_selection_maps]

end Combinatorics

/-! ### 4. Concrete `N = 2, G = 4, K = 2, L = 2` non-vacuity and grid recovery witness -/

section Witness

open scoped Matrix.Norms.Frobenius

/-- Concrete `N = 2, G = 4, K = 2, L = 2` grid recovery witness: on the `4`-point grid
`xGrid = ![0, 1, 2, 3]` with `2` linear polynomial channels `WTrue = Matrix.of ![![1, -1], ![2, 3]]`
sampled at the injective index map `σTrue = ![1, 3]` (locations `1` and `3`), the observation matrix
`Y = Matrix.of ![![3, 2], ![7, 8]]` achieves exact zero selection loss and reduced loss at
`ΦTrue = selectionMatrix σTrue`, recovers `WTrue = (ΦTrue * Vbar).pinv * Y` uniquely, and
uniquely identifies `σTrue` among all index maps `Fin 2 → Fin 4` at `WTrue`. -/
theorem selectionSampling_grid_recovery_witness :
    let xGrid : Fin 4 → ℝ := ![0, 1, 2, 3]
    let σTrue : Fin 2 → Fin 4 := ![1, 3]
    let Vbar : Matrix (Fin 4) (Fin 2) ℝ := Matrix.vandermondeMat xGrid 2
    let ΦTrue : Matrix (Fin 2) (Fin 4) ℝ := selectionMatrix σTrue
    let WTrue : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![2, 3]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![7, 8]]
    Function.Injective xGrid ∧
      IsInjectiveSelectionMatrix ΦTrue ∧
      Function.Injective (ΦTrue * Vbar).mulVec ∧
      (ΦTrue * Vbar).rank = 2 ∧
      selectionRegLoss Y Vbar ΦTrue WTrue = 0 ∧
      selectionReducedLoss Y Vbar ΦTrue = 0 ∧
      (ΦTrue * Vbar).pinv * Y = WTrue ∧
      (∀ W : Matrix (Fin 2) (Fin 2) ℝ,
        selectionRegLoss Y Vbar ΦTrue W = 0 ↔ W = WTrue) ∧
      (∀ σ : Fin 2 → Fin 4,
        selectionRegLoss Y Vbar (selectionMatrix σ) WTrue = 0 ↔ σ = σTrue) := by
  intro xGrid σTrue Vbar ΦTrue WTrue Y
  have hx : Function.Injective xGrid := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [xGrid] at hij ⊢
  have hσ : Function.Injective σTrue := by decide
  have hRank := mulVec_injective_selectionMatrix_mul_vandermondeMat hσ hx (le_refl 2)
  have hY : Y = ΦTrue * Vbar * WTrue := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [ΦTrue, Vbar, selectionMatrix_mul_vandermondeMat, Matrix.vandermondeMat_apply,
      Function.comp_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Y, xGrid, σTrue, WTrue, Fin.sum_univ_two] <;> norm_num
  have hReg : selectionRegLoss Y Vbar ΦTrue WTrue = 0 := by
    rw [selectionRegLoss_def, ← hY, sub_self, norm_zero, sq, mul_zero]
  have hRed : selectionReducedLoss Y Vbar ΦTrue = 0 := by
    have hle := selectionReducedLoss_le_selectionRegLoss Y Vbar ΦTrue WTrue
    have hnn : 0 ≤ selectionReducedLoss Y Vbar ΦTrue := by rw [selectionReducedLoss_def]; positivity
    linarith
  have hW : (ΦTrue * Vbar).pinv * Y = WTrue := by
    have hiff := (selectionRegLoss_eq_reduced_iff_of_mulVec_injective Y Vbar ΦTrue WTrue hRank.1).1
    exact (hiff.mp (hReg.trans hRed.symm)).symm
  refine ⟨hx, isInjectiveSelectionMatrix_selectionMatrix hσ, hRank.1, hRank.2, hReg, hRed, hW,
    ?_, ?_⟩
  · intro W
    have hiff := (selectionRegLoss_eq_reduced_iff_of_mulVec_injective Y Vbar ΦTrue W hRank.1).1
    rw [← hRed, hiff, hW]
  · intro σ
    constructor
    · intro hLoss
      rw [selectionRegLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hLoss
      have h00 := congr_fun (congr_fun hLoss 0) 0
      have h10 := congr_fun (congr_fun hLoss 1) 0
      rw [Matrix.mul_apply] at h00 h10
      simp only [Vbar, selectionMatrix_mul_vandermondeMat, Matrix.vandermondeMat_apply,
        Function.comp_apply, Fin.sum_univ_two] at h00 h10
      ext i
      fin_cases i
      · obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ 0 = k := ⟨σ 0, rfl⟩
        fin_cases k <;> simp [hk, σTrue, Y, xGrid, WTrue] at h00 ⊢ <;> norm_num at h00
      · obtain ⟨k, hk⟩ : ∃ k : Fin 4, σ 1 = k := ⟨σ 1, rfl⟩
        fin_cases k <;> simp [hk, σTrue, Y, xGrid, WTrue] at h10 ⊢ <;> norm_num at h10
    · rintro rfl
      exact hReg

end Witness

end Papers.arxiv_2210_11874
