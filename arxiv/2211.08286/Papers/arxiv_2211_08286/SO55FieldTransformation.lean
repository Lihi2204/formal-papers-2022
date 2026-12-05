module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Sun, "U-duality and Courant Algebroid
   in Exceptional Field Theory", arXiv:2211.08286 (v1), https://arxiv.org/abs/2211.08286.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2211_08286.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# `SO(5,5)` Generalized Metric, Courant Anchor Mapping, and Non-Geometric U-Dual Frames

Complete formalization of Section 5 of Rui Sun, *U-duality and Courant Algebroid in Exceptional
Field Theory* (`arXiv:2211.08286v1`), under standard Lean axioms:
1. 16D extended spinor carrier `SO55Index` (`5 + 10 + 1 = 16`), 5D Levi-Civita duals
   `so55DualBivector` and `so55DualOneForm`, vielbein metric `so55MetricFromVielbein`, and section
   reduction `sum_so55Index_of_winding_zero`.
2. `16 × 16` generalized metric `so55GenMetric` and `1 / √2`-rescaled `so55GenMetricTensor`, twist
   `so55Twist`, `IsSymm`, `PosDef`, `det M = (det g)⁻¹ ^ 4`, and exact inverse `so55GenMetricInv`.
3. 4-term Lagrangian `so55LagrangianDensity` with global congruence invariance, general `3 × 3`
   transformation `so55TransformMatrix`, Courant anchor `so55Anchor` (`γ`), `so55Sigma` (`σ`),
   `so55Eta` (`η`), remainders `so55Delta1/2/3` and `so55Delta1/2/3Printed`, and dual fields.
4. Weak-constraint non-geometric U-dual frame (`δ₁ = δ₂ = δ₃ = 0`, `gDual = a⁻¹ g (aᵀ)⁻¹`,
   dual tri-vector and 1-vector, and `PosDef` of `so55DualGenMetric` and `so55DualGenMetricTensor`).

## Main declarations

- `Papers.«arxiv-2211.08286».SO55Index`, `Papers.«arxiv-2211.08286».so55DualBivector`,
  `Papers.«arxiv-2211.08286».so55GenMetric`, `Papers.«arxiv-2211.08286».so55GenMetricInv`,
  `Papers.«arxiv-2211.08286».so55GenMetric_mul_inv`,
  `Papers.«arxiv-2211.08286».so55GenMetricTensor_mul_inv`,
  `Papers.«arxiv-2211.08286».det_so55GenMetric`.
- `Papers.«arxiv-2211.08286».so55LagrangianDensity_invariant`,
  `Papers.«arxiv-2211.08286».so55Anchor`, `Papers.«arxiv-2211.08286».so55Block11_transform_inv`,
  `Papers.«arxiv-2211.08286».posDef_so55DualGenMetric`.

## Source correspondence

- `main-M.tex`, Section 5 (`\label{sec:so55}`, lines 840–1136):
  `\label{SO55m}` (lines 873–890), `\label{LagSO5}` (lines 908–920), `\label{abm}` and
  `\label{SO55m-inverse}` (lines 921–958), `\label{invg}` and `\label{invg2}` (lines 963–1070),
  and `\label{USO55m}` (lines 1072–1136).

## Formalization notes

- Inverse metric (`\label{SO55m-inverse}`, lines 945–957): the `(16, 16)` entry omits `det g`
  (`1 + V^2 / 2 + X^2 / 16` as printed vs. `det g * (1 + V^2 / 2 + X^2 / 16)`), propagating
  `(X^2 - |g| X^2) / 16` into `δ₁, δ₂, δ₃` (lines 985, 1016, 1048); both forms and the concrete
  disproof `so55GenMetricInvPrinted_counterexample` are formalized.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08286

open Matrix BigOperators Finset

/-! ### 1. 16D Extended Space, 5D Dualizations, and Generalized Vielbein -/

/-- Spinor index carrier `Fin 5 ⊕ (AntisymmPair 5 ⊕ Fin 1)` of dimension `5 + 10 + 1 = 16`. -/
abbrev SO55Index : Type := Fin 5 ⊕ (AntisymmPair 5 ⊕ Fin 1)

/-- The `SO(5,5)` extended index carrier `SO55Index` has cardinality `16`. -/
theorem card_so55Index : Fintype.card SO55Index = 16 := by
  rw [Fintype.card_sum, Fintype.card_sum, card_antisymmPair]; decide

/-- Assemble a `3 × 3` block matrix on `SO55Index` from nine blocks along `5 + 10 + 1`. -/
def so55FromBlocks (B₁₁ : Matrix (Fin 5) (Fin 5) ℝ) (B₁₂ : Matrix (Fin 5) (AntisymmPair 5) ℝ)
    (B₁₃ : Matrix (Fin 5) (Fin 1) ℝ) (B₂₁ : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (B₂₂ : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (B₂₃ : Matrix (AntisymmPair 5) (Fin 1) ℝ)
    (B₃₁ : Matrix (Fin 1) (Fin 5) ℝ) (B₃₂ : Matrix (Fin 1) (AntisymmPair 5) ℝ)
    (B₃₃ : Matrix (Fin 1) (Fin 1) ℝ) : Matrix SO55Index SO55Index ℝ :=
  fromBlocks B₁₁ (fromCols B₁₂ B₁₃) (fromRows B₂₁ B₃₁) (fromBlocks B₂₂ B₂₃ B₃₂ B₃₃)

/-- Extract the upper-left `5 × 5` block of a `16 × 16` matrix on `SO55Index`. -/
def so55Block11 (M : Matrix SO55Index SO55Index ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  of fun μ ν ↦ M (Sum.inl μ) (Sum.inl ν)

/-- Extract the upper-middle `5 × 10` block of a `16 × 16` matrix on `SO55Index`. -/
def so55Block12 (M : Matrix SO55Index SO55Index ℝ) : Matrix (Fin 5) (AntisymmPair 5) ℝ :=
  of fun μ q ↦ M (Sum.inl μ) (Sum.inr (Sum.inl q))

/-- Extract the upper-right `5 × 1` block of a `16 × 16` matrix on `SO55Index`. -/
def so55Block13 (M : Matrix SO55Index SO55Index ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  of fun μ z ↦ M (Sum.inl μ) (Sum.inr (Sum.inr z))

/-- Upper-left `5 × 5` block of `so55FromBlocks`. -/
@[simp, grind =] theorem so55Block11_fromBlocks {B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃} :
    so55Block11 (so55FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) = B₁₁ := by rfl

/-- Upper-middle `5 × 10` block of `so55FromBlocks`. -/
@[simp, grind =] theorem so55Block12_fromBlocks {B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃} :
    so55Block12 (so55FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) = B₁₂ := by rfl

/-- Upper-right `5 × 1` block of `so55FromBlocks`. -/
@[simp, grind =] theorem so55Block13_fromBlocks {B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃} :
    so55Block13 (so55FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) = B₁₃ := by rfl

private lemma leviCivita_five_contract_swap (T : Fin 5 → Fin 5 → Fin 5 → ℝ) (ν ρ : Fin 5) :
    (∑ α : Fin 5, ∑ β : Fin 5, ∑ γ : Fin 5, leviCivita ![ρ, ν, α, β, γ] * T α β γ) =
      -(∑ α : Fin 5, ∑ β : Fin 5, ∑ γ : Fin 5, leviCivita ![ν, ρ, α, β, γ] * T α β γ) := by
  have h : ∀ α β γ, leviCivita ![ρ, ν, α, β, γ] * T α β γ =
      -(leviCivita ![ν, ρ, α, β, γ] * T α β γ) := fun α β γ ↦ by
    have hidx : (![ρ, ν, α, β, γ] : Fin 5 → Fin 5) =
        ![ν, ρ, α, β, γ] ∘ Equiv.swap (0 : Fin 5) 1 := by ext i; fin_cases i <;> rfl
    rw [hidx, leviCivita_swap _ (by decide : (0 : Fin 5) ≠ 1), neg_mul]
  simp_rw [h, Finset.sum_neg_distrib]

/-- Five-dimensional contravariant Levi-Civita dual bivector
`V^{νρ} = (1 / 6) (√(det g))⁻¹ ∑_{α,β,γ} ε^{νραβγ} C_{αβγ}` of an internal 3-form `C`. -/
def so55DualBivector (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (ν ρ : Fin 5) : ℝ :=
  (6⁻¹ : ℝ) * (Real.sqrt g.det)⁻¹ *
    ∑ α : Fin 5, ∑ β : Fin 5, ∑ γ : Fin 5, leviCivita ![ν, ρ, α, β, γ] * C α β γ

/-- Pointwise evaluation formula for `so55DualBivector`. -/
@[simp, grind =] theorem so55DualBivector_apply (g : Matrix (Fin 5) (Fin 5) ℝ)
    (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (ν ρ : Fin 5) :
    so55DualBivector g C ν ρ = (6⁻¹ : ℝ) * (Real.sqrt g.det)⁻¹ *
      ∑ α : Fin 5, ∑ β : Fin 5, ∑ γ : Fin 5, leviCivita ![ν, ρ, α, β, γ] * C α β γ := by rfl

/-- Skew-symmetry `V^{ρν} = -V^{νρ}` of `so55DualBivector`. -/
theorem so55DualBivector_swap (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (ν ρ : Fin 5) : so55DualBivector g C ρ ν = -so55DualBivector g C ν ρ := by
  simp only [so55DualBivector_apply, leviCivita_five_contract_swap C ν ρ, mul_neg]

/-- Contraction `X_μ = ∑_{ν,ρ} C_{μνρ} V^{νρ}` of a 3-index tensor `C` with a bivector `V`. -/
def so55Contraction (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (V : Fin 5 → Fin 5 → ℝ) (μ : Fin 5) : ℝ :=
  ∑ ν : Fin 5, ∑ ρ : Fin 5, C μ ν ρ * V ν ρ

/-- Dualized 1-form `X_μ = C_{μνρ} V^{νρ}` built from `C` and `so55DualBivector g C`. -/
def so55DualOneForm (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (μ : Fin 5) : ℝ := so55Contraction C (so55DualBivector g C) μ

/-- Generalized metric `M = V * Vᵀ` built from a `16 × 16` generalized vielbein `V`. -/
def so55MetricFromVielbein (V_viel : Matrix SO55Index SO55Index ℝ) :
    Matrix SO55Index SO55Index ℝ := V_viel * V_vielᵀ

/-- Definitional formula `so55MetricFromVielbein V_viel = V_viel * V_vielᵀ`. -/
theorem so55MetricFromVielbein_def (V_viel : Matrix SO55Index SO55Index ℝ) :
    so55MetricFromVielbein V_viel = V_viel * V_vielᵀ := by rfl

/-- Two-sided inverse identities `V * V⁻¹ = 1` and `V⁻¹ * V = 1` for an invertible vielbein `V`. -/
theorem so55Vielbein_mul_inv_and_inv_mul {V_viel : Matrix SO55Index SO55Index ℝ}
    (hV : IsUnit V_viel.det) : V_viel * V_viel⁻¹ = 1 ∧ V_viel⁻¹ * V_viel = 1 :=
  ⟨mul_nonsing_inv V_viel hV, nonsing_inv_mul V_viel hV⟩

/-- Symmetry of `so55MetricFromVielbein V_viel`. -/
theorem isSymm_so55MetricFromVielbein (V_viel : Matrix SO55Index SO55Index ℝ) :
    (so55MetricFromVielbein V_viel).IsSymm := by
  rw [Matrix.IsSymm, so55MetricFromVielbein_def, transpose_mul, transpose_transpose]

/-- Positive definiteness of `so55MetricFromVielbein V_viel` for invertible `V_viel`. -/
theorem posDef_so55MetricFromVielbein {V_viel : Matrix SO55Index SO55Index ℝ}
    (hV : IsUnit V_viel.det) : (so55MetricFromVielbein V_viel).PosDef :=
  posDef_mul_transpose_self hV

/-- Under the section condition setting M2- and M5-brane winding components to zero, sums over
`SO55Index` reduce to `Fin 5`. -/
theorem sum_so55Index_of_winding_zero {F : SO55Index → ℝ}
    (hy : ∀ p : AntisymmPair 5, F (Sum.inr (Sum.inl p)) = 0)
    (hz : ∀ w : Fin 1, F (Sum.inr (Sum.inr w)) = 0) :
    ∑ M : SO55Index, F M = ∑ μ : Fin 5, F (Sum.inl μ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [hy, hz]

/-! ### Internal Block-Matrix, Spectral Determinant, and Skew-Contraction Helpers -/

private lemma so55FromBlocks_congr {A₁₁ B₁₁ A₁₂ B₁₂ A₁₃ B₁₃ A₂₁ B₂₁ A₂₂ B₂₂ A₂₃ B₂₃ A₃₁ B₃₁
    A₃₂ B₃₂ A₃₃ B₃₃} (h₁₁ : A₁₁ = B₁₁) (h₁₂ : A₁₂ = B₁₂) (h₁₃ : A₁₃ = B₁₃) (h₂₁ : A₂₁ = B₂₁)
    (h₂₂ : A₂₂ = B₂₂) (h₂₃ : A₂₃ = B₂₃) (h₃₁ : A₃₁ = B₃₁) (h₃₂ : A₃₂ = B₃₂) (h₃₃ : A₃₃ = B₃₃) :
    so55FromBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ =
      so55FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ := by subst_vars; rfl
private lemma so55FromBlocks_one :
    so55FromBlocks 1 0 0 0 1 0 0 0 1 = (1 : Matrix SO55Index SO55Index ℝ) := by
  simp [so55FromBlocks, fromBlocks_one]
private lemma so55FromBlocks_transpose (B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃) :
    (so55FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃)ᵀ =
      so55FromBlocks B₁₁ᵀ B₂₁ᵀ B₃₁ᵀ B₁₂ᵀ B₂₂ᵀ B₃₂ᵀ B₁₃ᵀ B₂₃ᵀ B₃₃ᵀ := by
  simp [so55FromBlocks, fromBlocks_transpose, transpose_fromCols, transpose_fromRows]
private lemma so55FromBlocks_mul {A₁₁ B₁₁ A₁₂ B₁₂ A₁₃ B₁₃ A₂₁ B₂₁ A₂₂ B₂₂ A₂₃ B₂₃ A₃₁ B₃₁
    A₃₂ B₃₂ A₃₃ B₃₃} :
    so55FromBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ *
        so55FromBlocks B₁₁ B₁₂ B₁₃ B₂₁ B₂₂ B₂₃ B₃₁ B₃₂ B₃₃ =
      so55FromBlocks
        (A₁₁ * B₁₁ + A₁₂ * B₂₁ + A₁₃ * B₃₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂ + A₁₃ * B₃₂)
        (A₁₁ * B₁₃ + A₁₂ * B₂₃ + A₁₃ * B₃₃) (A₂₁ * B₁₁ + A₂₂ * B₂₁ + A₂₃ * B₃₁)
        (A₂₁ * B₁₂ + A₂₂ * B₂₂ + A₂₃ * B₃₂) (A₂₁ * B₁₃ + A₂₂ * B₂₃ + A₂₃ * B₃₃)
        (A₃₁ * B₁₁ + A₃₂ * B₂₁ + A₃₃ * B₃₁) (A₃₁ * B₁₂ + A₃₂ * B₂₂ + A₃₃ * B₃₂)
        (A₃₁ * B₁₃ + A₃₂ * B₂₃ + A₃₃ * B₃₃) := by
  ext (i | (i | i)) (j | (j | j)) <;>
    simp [so55FromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]
private lemma det_so55FromBlocks_lower (A₁₁ A₂₁ A₂₂ A₃₁ A₃₂ A₃₃) :
    (so55FromBlocks A₁₁ 0 0 A₂₁ A₂₂ 0 A₃₁ A₃₂ A₃₃).det = A₁₁.det * (A₂₂.det * A₃₃.det) := by
  have hz : fromCols (0 : Matrix (Fin 5) (AntisymmPair 5) ℝ) (0 : Matrix (Fin 5) (Fin 1) ℝ) = 0 :=
    fromCols_zero
  rw [so55FromBlocks, hz, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂ A₂₂ A₃₂ A₃₃]
private lemma isSymm_of_posDef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
private lemma posDef_inv_of_posDef {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) : P⁻¹.PosDef := by
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hInvU : IsUnit P⁻¹.det := isUnit_iff_exists_inv.mpr
    ⟨P.det, by rw [← det_mul, nonsing_inv_mul P hPu, det_one]⟩
  have hsym : P⁻¹ᵀ = P⁻¹ := (Matrix.inv_eq_right_inv (by
    have h1 := congrArg transpose (nonsing_inv_mul P hPu)
    rwa [transpose_mul, (isSymm_of_posDef hP).eq, transpose_one] at h1)).symm
  have hcongr : P⁻¹ᵀ * P * P⁻¹ = P⁻¹ := by
    rw [hsym, Matrix.mul_assoc, mul_nonsing_inv P hPu, Matrix.mul_one]
  rw [← hcongr]; exact posDef_transpose_mul_mul hP hInvU
private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  cases nonempty_fintype m; cases nonempty_fintype n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (IsHermitian.fromBlocks hA.isHermitian (by simp) hD.isHermitian) fun x hx ↦ ?_
  have hsplit : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    conv_lhs => rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) by ext (_ | _) <;> rfl]
    simp [fromBlocks_mulVec, star_trivial, dotProduct, Fintype.sum_sum_type]
  rw [hsplit]
  by_cases h1 : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos fun h2 ↦ hx (by ext (i | j); exacts [congrFun h1 i, congrFun h2 j]))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
private lemma det_wedgeTwoMatrix_posDef {P : Matrix (Fin 5) (Fin 5) ℝ} (hP : P.PosDef) :
    (wedgeTwoMatrix P).det = P.det ^ 4 := by
  classical
  let u := hP.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin 5) (Fin 5) ℝ := u.1
  let lam : Fin 5 → ℝ := hP.isHermitian.eigenvalues
  have hev : ∀ i, 0 < lam i := hP.eigenvalues_pos
  have hspec : P = U * diagonal lam * Uᵀ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian.spectral_theorem
  have hUU : U * Uᵀ = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.mem_iff.mp u.2).2
  have hUdet : U.det * Uᵀ.det = 1 := by rw [← det_mul, hUU, det_one]
  have hWUdet : (wedgeTwoMatrix U).det * ((wedgeTwoMatrix U)ᵀ).det = 1 := by
    rw [wedgeTwoMatrix_transpose, ← det_mul, ← wedgeTwoMatrix_mul, hUU, wedgeTwoMatrix_one, det_one]
  have hdiag : wedgeTwoMatrix (diagonal lam) =
      diagonal (fun p : AntisymmPair 5 ↦ lam p.1.1 * lam p.1.2) := by
    ext ⟨⟨i₁, i₂⟩, hi⟩ ⟨⟨j₁, j₂⟩, hj⟩
    rcases eq_or_ne i₁ j₁ with rfl | h1
    · rcases eq_or_ne i₂ j₂ with rfl | h2
      · simp [wedgeTwoMatrix_apply, ne_of_lt hi, (ne_of_lt hi).symm]
      · simp [wedgeTwoMatrix_apply, diagonal_apply, Subtype.ext_iff, h2, ne_of_lt hj]
    · rcases eq_or_ne i₁ j₂ with rfl | h12
      · simp [wedgeTwoMatrix_apply, diagonal_apply, Subtype.ext_iff, h1,
          show i₂ ≠ j₁ from fun e ↦ absurd (lt_trans hi (e ▸ hj)) (lt_irrefl _)]
      · simp [wedgeTwoMatrix_apply, diagonal_apply, Subtype.ext_iff, h1, h12]
  have hPdet : P.det = ∏ i : Fin 5, lam i := by
    rw [hspec, det_mul, det_mul, det_diagonal]; linear_combination (∏ i, lam i) * hUdet
  have hWPdet : (wedgeTwoMatrix P).det = ∏ p : AntisymmPair 5, (lam p.1.1 * lam p.1.2) := by
    rw [hspec, wedgeTwoMatrix_mul, wedgeTwoMatrix_mul, ← wedgeTwoMatrix_transpose, det_mul,
      det_mul, hdiag, det_diagonal]
    linear_combination (∏ p : AntisymmPair 5, (lam p.1.1 * lam p.1.2)) * hWUdet
  rw [hWPdet, hPdet, ← Real.exp_log (Finset.prod_pos fun p _ ↦ mul_pos (hev p.1.1) (hev p.1.2)),
    ← Real.exp_log (pow_pos (Finset.prod_pos fun i _ ↦ hev i) 4)]; congr 1
  rw [Real.log_prod (fun p _ ↦ (mul_pos (hev p.1.1) (hev p.1.2)).ne'), Real.log_pow,
    Real.log_prod (fun i _ ↦ (hev i).ne')]
  have hpair : (∑ p : AntisymmPair 5, Real.log (lam p.1.1 * lam p.1.2)) =
      ∑ p : AntisymmPair 5, (Real.log (lam p.1.1) + Real.log (lam p.1.2) -
        if p.1.1 = p.1.2 then 2 * Real.log (lam p.1.1) else 0) :=
    Finset.sum_congr rfl fun p _ ↦ by
      simp [ne_of_lt p.2, Real.log_mul (hev p.1.1).ne' (hev p.1.2).ne']
  rw [hpair, sum_antisymmPair_eq_half_sum
    (fun i j ↦ Real.log (lam i) + Real.log (lam j) - if i = j then 2 * Real.log (lam i) else 0)
    (fun i j ↦ by by_cases hij : i = j <;> simp [hij, eq_comm, add_comm])
    (fun i ↦ by simp; ring)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]; ring

private lemma c_cyclic {C : Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hC₁₂ : ∀ i j k, C j i k = -C i j k) (hC₂₃ : ∀ i j k, C i k j = -C i j k)
    (i j k : Fin 5) : C i j k = C k i j := by linarith [hC₂₃ i j k, hC₁₂ k i j]

private lemma sum_skew_pair {S T : Fin 5 → Fin 5 → ℝ}
    (hS : ∀ i j, S j i = -S i j) (hT : ∀ i j, T j i = -T i j) :
    ∑ p : AntisymmPair 5, S p.1.1 p.1.2 * T p.1.1 p.1.2 =
      (2⁻¹ : ℝ) * ∑ α : Fin 5, ∑ β : Fin 5, S α β * T α β :=
  sum_antisymmPair_eq_half_sum (fun α β ↦ S α β * T α β)
    (fun α β ↦ by rw [hS β α, hT β α]; ring)
    (fun α ↦ by
      have h0 : S α α = 0 := by linarith [hS α α]
      rw [h0, zero_mul])

private lemma sum_skew_mul_wedgeTwoMatrix {S : Fin 5 → Fin 5 → ℝ}
    (hS : ∀ i j, S j i = -S i j) {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : A.IsSymm)
    (q : AntisymmPair 5) :
    ∑ p : AntisymmPair 5, S p.1.1 p.1.2 * wedgeTwoMatrix A p q =
      ∑ α : Fin 5, ∑ β : Fin 5, A q.1.1 α * A q.1.2 β * S α β := by
  have h1 := sum_skew_pair hS (T := fun α β ↦ A α q.1.1 * A β q.1.2 - A α q.1.2 * A β q.1.1)
    (fun α β ↦ by ring)
  simp only [wedgeTwoMatrix_apply]; rw [h1]; simp only [mul_sub, Finset.sum_sub_distrib]
  have hswap : (∑ α : Fin 5, ∑ β : Fin 5, S α β * (A α q.1.2 * A β q.1.1)) =
      -(∑ α : Fin 5, ∑ β : Fin 5, S α β * (A α q.1.1 * A β q.1.2)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hS α β]; ring
  have hsym : (∑ α : Fin 5, ∑ β : Fin 5, S α β * (A α q.1.1 * A β q.1.2)) =
      ∑ α : Fin 5, ∑ β : Fin 5, A q.1.1 α * A q.1.2 β * S α β :=
    Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
      have ha1 : A α q.1.1 = A q.1.1 α := by
        simpa [Matrix.transpose_apply] using congrFun₂ hA.eq q.1.1 α
      have ha2 : A β q.1.2 = A q.1.2 β := by
        simpa [Matrix.transpose_apply] using congrFun₂ hA.eq q.1.2 β
      rw [ha1, ha2]; ring
  rw [hswap, hsym]; ring

/-! ### 2. `16 × 16` Generalized Metric, Determinant Law, and Exact 9-Block Inverse -/

/-- Contract the last two indices `∑_{α,β} A_{ν₁ α} A_{ν₂ β} C_{μ α β}` of a 3-index tensor `C`. -/
def so55RaiseTwo (A : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (μ ν₁ ν₂ : Fin 5) : ℝ := ∑ α : Fin 5, ∑ β : Fin 5, A ν₁ α * A ν₂ β * C μ α β

/-- Raise the first index `C^μ{}_{ν₁ ν₂} = ∑_α g^{μ α} C_{α ν₁ ν₂}` of a 3-index tensor `C`. -/
def so55RaiseOne (gInv : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (μ ν₁ ν₂ : Fin 5) : ℝ := ∑ α : Fin 5, gInv μ α * C α ν₁ ν₂

/-- Lower both indices `V_{μ₁ μ₂} = ∑_{α,β} g_{μ₁ α} g_{μ₂ β} V^{α β}` of a bivector `V`. -/
def so55LowerBivector (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ)
    (μ₁ μ₂ : Fin 5) : ℝ := ∑ α : Fin 5, ∑ β : Fin 5, g μ₁ α * g μ₂ β * V α β

/-- Raise the index `X^μ = ∑_ν g^{μ ν} X_ν` of a covector `X`. -/
def so55RaiseVec (gInv : Matrix (Fin 5) (Fin 5) ℝ) (X : Fin 5 → ℝ) (μ : Fin 5) : ℝ :=
  ∑ ν : Fin 5, gInv μ ν * X ν

/-- Pair-indexed `10 × 5` matrix `C_{m₁ m₂, ν}` associated to a 3-index tensor `C`. -/
def so55ThreeFormMat (C : Fin 5 → Fin 5 → Fin 5 → ℝ) : Matrix (AntisymmPair 5) (Fin 5) ℝ :=
  of fun p ν ↦ C p.1.1 p.1.2 ν

/-- Row matrix `1 × 5` associated to a 5D covector `X`. -/
def so55OneFormRow (X : Fin 5 → ℝ) : Matrix (Fin 1) (Fin 5) ℝ := of fun _ ν ↦ X ν

/-- Column matrix `10 × 1` of lowered bivector components `V_{m₁ m₂}`. -/
def so55LowerBivectorCol (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ) :
    Matrix (AntisymmPair 5) (Fin 1) ℝ := of fun p _ ↦ so55LowerBivector g V p.1.1 p.1.2

/-- Diagonal scaling matrix `diag(I_5, (1 / √2) I_{10}, I_1)` for antisymmetric pair indices. -/
def so55Scale : Matrix SO55Index SO55Index ℝ :=
  so55FromBlocks 1 0 0 0 ((Real.sqrt 2)⁻¹ • 1) 0 0 0 1

/-- Block-diagonal untwisted `16 × 16` metric `diag(g, wedgeTwoMatrix g⁻¹, (det g)⁻¹ I_1)`. -/
def so55DiagMetric (g : Matrix (Fin 5) (Fin 5) ℝ) : Matrix SO55Index SO55Index ℝ :=
  so55FromBlocks g 0 0 0 (wedgeTwoMatrix g⁻¹) 0 0 0 ((g.det)⁻¹ • 1)

/-- Lower-unitriangular `16 × 16` gauge-twist matrix `so55Twist g C V` factoring `so55GenMetric`. -/
def so55Twist (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  let s := Real.sqrt g.det
  so55FromBlocks 1 0 0 (so55ThreeFormMat C) 1 0
    (((4⁻¹ : ℝ) * s) • so55OneFormRow (so55Contraction C V)) (s • of fun _ q ↦ V q.1.1 q.1.2) 1

/-- Explicit lower-unitriangular inverse of `so55Twist g C V`. -/
def so55TwistInv (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  let s := Real.sqrt g.det
  so55FromBlocks 1 0 0 (-so55ThreeFormMat C) 1 0
    (((4⁻¹ : ℝ) * s) • so55OneFormRow (so55Contraction C V)) (-(s • of fun _ q ↦ V q.1.1 q.1.2)) 1

/-- General 9-block `16 × 16` twisted metric with base block `G₁`, pair metric `wedgeTwoMatrix G₂`,
and volume determinant `detVal` in orthonormal `AntisymmPair 5` coordinates. -/
def so55GenMetricBlocks (G₁ G₂ : Matrix (Fin 5) (Fin 5) ℝ) (detVal : ℝ)
    (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  let X := so55Contraction C V; let sInv := (Real.sqrt detVal)⁻¹
  so55FromBlocks
    (of fun μ ν ↦ G₁ μ ν +
      (2⁻¹ : ℝ) * (∑ ρ : Fin 5, ∑ σ : Fin 5, so55RaiseTwo G₂ C μ ρ σ * C ν ρ σ) +
      (16⁻¹ : ℝ) * X μ * X ν)
    (of fun μ q ↦ so55RaiseTwo G₂ C μ q.1.1 q.1.2 + (4⁻¹ : ℝ) * X μ * V q.1.1 q.1.2)
    (of fun μ _ ↦ (4⁻¹ : ℝ) * sInv * X μ)
    (of fun p ν ↦ so55RaiseTwo G₂ C ν p.1.1 p.1.2 + (4⁻¹ : ℝ) * V p.1.1 p.1.2 * X ν)
    (of fun p q ↦ wedgeTwoMatrix G₂ p q + V p.1.1 p.1.2 * V q.1.1 q.1.2)
    (of fun p _ ↦ sInv * V p.1.1 p.1.2)
    (of fun _ ν ↦ (4⁻¹ : ℝ) * sInv * X ν) (of fun _ q ↦ sInv * V q.1.1 q.1.2) (detVal⁻¹ • 1)

/-- Explicit 9-block `16 × 16` generalized metric `M_{MN}` of `SO(5,5)` exceptional field theory. -/
def so55GenMetric (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ := so55GenMetricBlocks g g⁻¹ g.det C V

/-- Explicit 9-block `16 × 16` generalized metric `M_{MN}` in tensor-component normalization. -/
def so55GenMetricTensor (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  let X := so55Contraction C V; let sInv := (Real.sqrt g.det)⁻¹; let r2Inv := (Real.sqrt 2)⁻¹
  so55FromBlocks
    (of fun μ ν ↦ g μ ν +
      (2⁻¹ : ℝ) * (∑ ρ : Fin 5, ∑ σ : Fin 5, so55RaiseTwo g⁻¹ C μ ρ σ * C ν ρ σ) +
      (16⁻¹ : ℝ) * X μ * X ν)
    (of fun μ q ↦ r2Inv * so55RaiseTwo g⁻¹ C μ q.1.1 q.1.2 +
      (4⁻¹ : ℝ) * r2Inv * X μ * V q.1.1 q.1.2)
    (of fun μ _ ↦ (4⁻¹ : ℝ) * sInv * X μ)
    (of fun p ν ↦ r2Inv * so55RaiseTwo g⁻¹ C ν p.1.1 p.1.2 +
      (4⁻¹ : ℝ) * r2Inv * V p.1.1 p.1.2 * X ν)
    (of fun p q ↦ metricPairTensor g⁻¹ p.1.1 p.1.2 q.1.1 q.1.2 +
      (2⁻¹ : ℝ) * V p.1.1 p.1.2 * V q.1.1 q.1.2)
    (of fun p _ ↦ r2Inv * sInv * V p.1.1 p.1.2) (of fun _ ν ↦ (4⁻¹ : ℝ) * sInv * X ν)
    (of fun _ q ↦ r2Inv * sInv * V q.1.1 q.1.2) ((g.det)⁻¹ • 1)

/-- Diagonal `1 / √2` rescaling equivalence `so55GenMetricTensor = so55Scale * M * so55Scale`. -/
theorem so55GenMetricTensor_eq_scale_congruence (g : Matrix (Fin 5) (Fin 5) ℝ)
    (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (V : Fin 5 → Fin 5 → ℝ) :
    so55GenMetricTensor g C V = so55Scale * so55GenMetric g C V * so55Scale := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [so55GenMetricTensor, so55GenMetric, so55GenMetricBlocks, so55Scale]
  simp only [so55FromBlocks_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, add_zero, zero_add, hsq]
  refine so55FromBlocks_congr rfl ?_ rfl ?_ ?_ ?_ rfl ?_ rfl
  · ext; simp; ring
  · ext; simp; ring
  · ext; simp [wedgeTwoMatrix_apply, metricPairTensor_apply]; ring
  · ext; simp; ring
  · ext; simp; ring

private lemma so55Twist_congruence_blocks {g G₁ G₂ : Matrix (Fin 5) (Fin 5) ℝ}
    (hdet : 0 < g.det) (hG₂ : G₂.IsSymm) {C : Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hC₁₂ : ∀ i j k, C j i k = -C i j k) (hC₂₃ : ∀ i j k, C i k j = -C i j k)
    (V : Fin 5 → Fin 5 → ℝ) :
    so55GenMetricBlocks G₁ G₂ g.det C V =
      (so55Twist g C V)ᵀ * so55FromBlocks G₁ 0 0 0 (wedgeTwoMatrix G₂) 0 0 0 ((g.det)⁻¹ • 1) *
        so55Twist g C V := by
  have hs_ne : Real.sqrt g.det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hg_inv : (g.det)⁻¹ = (Real.sqrt g.det)⁻¹ * (Real.sqrt g.det)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hdet.le]
  have hCW : (so55ThreeFormMat C)ᵀ * wedgeTwoMatrix G₂ =
      of fun μ q ↦ so55RaiseTwo G₂ C μ q.1.1 q.1.2 := by
    ext μ q; rw [Matrix.mul_apply, Matrix.of_apply]
    have hrew : (∑ p : AntisymmPair 5, (so55ThreeFormMat C)ᵀ μ p * wedgeTwoMatrix G₂ p q) =
        ∑ p : AntisymmPair 5, C μ p.1.1 p.1.2 * wedgeTwoMatrix G₂ p q :=
      Finset.sum_congr rfl fun p _ ↦ by
        simp only [Matrix.transpose_apply, so55ThreeFormMat, Matrix.of_apply,
          c_cyclic hC₁₂ hC₂₃ p.1.1 p.1.2 μ]
    rw [hrew, sum_skew_mul_wedgeTwoMatrix (fun i j ↦ hC₂₃ μ i j) hG₂ q, so55RaiseTwo]
  have hWC : wedgeTwoMatrix G₂ * so55ThreeFormMat C =
      of fun p ν ↦ so55RaiseTwo G₂ C ν p.1.1 p.1.2 := by
    have hWsym : (wedgeTwoMatrix G₂)ᵀ = wedgeTwoMatrix G₂ := (isSymm_wedgeTwoMatrix hG₂).eq
    calc wedgeTwoMatrix G₂ * so55ThreeFormMat C
        = (((so55ThreeFormMat C)ᵀ * (wedgeTwoMatrix G₂)ᵀ))ᵀ := by
          rw [transpose_mul, transpose_transpose, transpose_transpose]
      _ = (of fun μ q ↦ so55RaiseTwo G₂ C μ q.1.1 q.1.2)ᵀ := by rw [hWsym, hCW]
      _ = _ := by ext p ν; rfl
  simp only [so55GenMetricBlocks, so55Twist, so55FromBlocks_transpose, so55FromBlocks_mul,
    transpose_one, transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hCW, hWC]
  refine so55FromBlocks_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl
  · ext μ ν
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, so55OneFormRow, so55ThreeFormMat, Matrix.of_apply,
      Fintype.sum_unique, Fin.default_eq_zero, ite_true, hg_inv]
    have hmid : (∑ q : AntisymmPair 5, so55RaiseTwo G₂ C μ q.1.1 q.1.2 * C q.1.1 q.1.2 ν) =
        (2⁻¹ : ℝ) * ∑ ρ : Fin 5, ∑ σ : Fin 5, so55RaiseTwo G₂ C μ ρ σ * C ν ρ σ := by
      simp_rw [show ∀ q : AntisymmPair 5, so55RaiseTwo G₂ C μ q.1.1 q.1.2 * C q.1.1 q.1.2 ν =
          so55RaiseTwo G₂ C μ q.1.1 q.1.2 * C ν q.1.1 q.1.2 from
        fun q ↦ by rw [c_cyclic hC₁₂ hC₂₃ q.1.1 q.1.2 ν]]
      refine sum_skew_pair (fun ρ σ ↦ ?_) (fun ρ σ ↦ hC₂₃ ν ρ σ)
      dsimp only [so55RaiseTwo]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hC₂₃ μ α β]; ring
    rw [hmid]; field_simp [hs_ne]; ring
  · ext μ q; simp [so55OneFormRow, Matrix.mul_apply, hg_inv, Function.swap]
    field_simp [hs_ne]
  · ext μ z; rcases Subsingleton.elim z 0 with rfl
    simp [so55OneFormRow, Matrix.mul_apply, hg_inv, Function.swap]
    field_simp [hs_ne]
  · ext p ν; simp [so55OneFormRow, Matrix.mul_apply, hg_inv, Function.swap]
    field_simp [hs_ne]
  · ext p q; simp [Matrix.mul_apply, hg_inv, Function.swap]; field_simp [hs_ne]
  · ext p z; rcases Subsingleton.elim z 0 with rfl
    simp [Matrix.mul_apply, hg_inv, Function.swap]; field_simp [hs_ne]
  · ext z ν; rcases Subsingleton.elim z 0 with rfl
    simp [so55OneFormRow, Matrix.mul_apply, hg_inv]; field_simp [hs_ne]
  · ext z q; rcases Subsingleton.elim z 0 with rfl
    simp [Matrix.mul_apply, hg_inv]; field_simp [hs_ne]

/-- Lower-unitriangular factorization `so55GenMetric g C V = Uᵀ * so55DiagMetric g * U`. -/
theorem so55GenMetric_eq_twist_congruence {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (V : Fin 5 → Fin 5 → ℝ) :
    so55GenMetric g C V = (so55Twist g C V)ᵀ * so55DiagMetric g * so55Twist g C V :=
  so55Twist_congruence_blocks hg.det_pos (isSymm_of_posDef (posDef_inv_of_posDef hg)) hC₁₂ hC₂₃ V

/-- Unit determinant `(so55Twist g C V).det = 1` of the lower-unitriangular twist matrix. -/
@[simp] theorem det_so55Twist (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : (so55Twist g C V).det = 1 := by
  rw [so55Twist, det_so55FromBlocks_lower, det_one, det_one, det_one, mul_one, mul_one]

private lemma posDef_so55DiagBlocks {g G₁ G₂ : Matrix (Fin 5) (Fin 5) ℝ}
    (hdet : 0 < g.det) (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef) :
    (so55FromBlocks G₁ 0 0 0 (wedgeTwoMatrix G₂) 0 0 0 ((g.det)⁻¹ • 1)).PosDef := by
  have h1 : ((g.det)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    rw [show (g.det)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal (fun _ : Fin 1 ↦ (g.det)⁻¹) by
      ext i j; simp [Subsingleton.elim i j]]
    exact posDef_diagonal_of_pos fun _ ↦ inv_pos.mpr hdet
  rw [so55FromBlocks, (fromCols_zero : fromCols (0 : Matrix (Fin 5) (AntisymmPair 5) ℝ)
      (0 : Matrix (Fin 5) (Fin 1) ℝ) = 0),
    (fromRows_zero : fromRows (0 : Matrix (AntisymmPair 5) (Fin 5) ℝ)
      (0 : Matrix (Fin 1) (Fin 5) ℝ) = 0)]
  exact posDef_fromBlocks_diag hG₁ (posDef_fromBlocks_diag (posDef_wedgeTwoMatrix hG₂) h1)

private lemma isUnit_det_so55Scale : IsUnit so55Scale.det := by
  simp only [so55Scale, det_so55FromBlocks_lower, det_smul, det_one, mul_one, one_mul]
  exact IsUnit.pow _ (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'))

private lemma so55Scale_transpose : so55Scaleᵀ = so55Scale := by
  simp [so55Scale, so55FromBlocks_transpose]

/-- Positive definiteness of `so55GenMetric g C V` for positive-definite `g` and alternating `C`. -/
theorem posDef_so55GenMetric {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (V : Fin 5 → Fin 5 → ℝ) :
    (so55GenMetric g C V).PosDef := by
  rw [so55GenMetric_eq_twist_congruence hg hC₁₂ hC₂₃ V]
  exact posDef_transpose_mul_mul (posDef_so55DiagBlocks hg.det_pos hg (posDef_inv_of_posDef hg))
    (by rw [det_so55Twist]; exact isUnit_one)

/-- Symmetry of `so55GenMetric g C V` and symmetry and positive definiteness of
`so55GenMetricTensor g C V`. -/
theorem isSymm_so55GenMetric {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (V : Fin 5 → Fin 5 → ℝ) :
    (so55GenMetric g C V).IsSymm ∧
      (so55GenMetricTensor g C V).IsSymm ∧ (so55GenMetricTensor g C V).PosDef := by
  have hp : (so55GenMetricTensor g C V).PosDef := by
    rw [so55GenMetricTensor_eq_scale_congruence]; nth_rw 1 [← so55Scale_transpose]
    exact posDef_transpose_mul_mul (posDef_so55GenMetric hg hC₁₂ hC₂₃ V) isUnit_det_so55Scale
  exact ⟨isSymm_of_posDef (posDef_so55GenMetric hg hC₁₂ hC₂₃ V), isSymm_of_posDef hp, hp⟩

/-- Exact determinant law `(so55GenMetric g C V).det = (g.det)⁻¹ ^ 4` for `so55GenMetric`. -/
theorem det_so55GenMetric {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (V : Fin 5 → Fin 5 → ℝ) :
    (so55GenMetric g C V).det = (g.det)⁻¹ ^ 4 := by
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hginv_det : g⁻¹.det = (g.det)⁻¹ := mul_left_cancel₀ hg.det_pos.ne'
    (by rw [← det_mul, mul_nonsing_inv g hgu, det_one, mul_inv_cancel₀ hg.det_pos.ne'])
  rw [so55GenMetric_eq_twist_congruence hg hC₁₂ hC₂₃ V, det_mul, det_mul, det_transpose,
    det_so55Twist, one_mul, mul_one, so55DiagMetric, det_so55FromBlocks_lower,
    det_wedgeTwoMatrix_posDef (posDef_inv_of_posDef hg), hginv_det]
  simp only [det_smul, Fintype.card_unique, pow_one, det_one, mul_one]; field_simp [hg.det_pos.ne']

/-- Exact two-sided inverse identities for `so55Twist` and `so55TwistInv`. -/
theorem so55Twist_mul_inv_and_inv_mul (g : Matrix (Fin 5) (Fin 5) ℝ)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j) :
    so55Twist g C V * so55TwistInv g C V = 1 ∧ so55TwistInv g C V * so55Twist g C V = 1 := by
  have hVC : (of fun _ : Fin 1 ↦ fun q : AntisymmPair 5 ↦ V q.1.1 q.1.2) * so55ThreeFormMat C =
      (2⁻¹ : ℝ) • so55OneFormRow (so55Contraction C V) := by
    ext z ν; rw [Matrix.mul_apply, Matrix.smul_apply, so55OneFormRow, Matrix.of_apply, smul_eq_mul]
    have hrew : (∑ p : AntisymmPair 5, V p.1.1 p.1.2 * so55ThreeFormMat C p ν) =
        ∑ p : AntisymmPair 5, V p.1.1 p.1.2 * C ν p.1.1 p.1.2 :=
      Finset.sum_congr rfl fun p _ ↦ by
        simp only [so55ThreeFormMat, Matrix.of_apply, c_cyclic hC₁₂ hC₂₃ p.1.1 p.1.2 ν]
    change (∑ p : AntisymmPair 5, V p.1.1 p.1.2 * so55ThreeFormMat C p ν) = _
    rw [hrew, sum_skew_pair hV (fun i j ↦ hC₂₃ ν i j), so55Contraction]; congr 1
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  constructor <;> {
    simp only [so55Twist, so55TwistInv, so55FromBlocks_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, hVC,
      smul_smul, neg_zero, add_zero, zero_add, add_neg_cancel, neg_add_cancel]
    have hcancel : (((4⁻¹ : ℝ) * Real.sqrt g.det) • so55OneFormRow (so55Contraction C V) +
        -((Real.sqrt g.det * (2⁻¹ : ℝ)) • so55OneFormRow (so55Contraction C V)) +
        ((4⁻¹ : ℝ) * Real.sqrt g.det) • so55OneFormRow (so55Contraction C V)) = 0 := by
      ext z ν; simp [so55OneFormRow, Matrix.add_apply]; ring
    rw [hcancel, so55FromBlocks_one] }

/-- Explicit 9-block inverse `M^{MN}` of `so55GenMetric g C V` in orthonormal `AntisymmPair 5`
coordinates, including the exact `g.det` factor on the `(16, 16)` block. -/
def so55GenMetricInv (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  let s := Real.sqrt g.det; let X := so55Contraction C V; let Xup := so55RaiseVec g⁻¹ X
  let Vsq := ∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β
  so55FromBlocks g⁻¹
    (of fun μ q ↦ -so55RaiseOne g⁻¹ C μ q.1.1 q.1.2) (of fun μ _ ↦ (4⁻¹ : ℝ) * s * Xup μ)
    (of fun p ν ↦ -(∑ α : Fin 5, C p.1.1 p.1.2 α * g⁻¹ α ν))
    (of fun p q ↦ wedgeTwoMatrix g p q +
      ∑ α : Fin 5, ∑ β : Fin 5, C p.1.1 p.1.2 α * g⁻¹ α β * C q.1.1 q.1.2 β)
    (of fun p _ ↦ -s * so55LowerBivector g V p.1.1 p.1.2 -
      (4⁻¹ : ℝ) * s * ∑ μ : Fin 5, C p.1.1 p.1.2 μ * Xup μ)
    (of fun _ ν ↦ (4⁻¹ : ℝ) * s * ∑ α : Fin 5, X α * g⁻¹ α ν)
    (of fun _ q ↦ -s * so55LowerBivector g V q.1.1 q.1.2 -
      (4⁻¹ : ℝ) * s * ∑ μ : Fin 5, C q.1.1 q.1.2 μ * Xup μ)
    ((g.det * (1 + (2⁻¹ : ℝ) * Vsq + (16⁻¹ : ℝ) * ∑ μ : Fin 5, Xup μ * X μ)) • 1)

private lemma so55BivectorRow_mul_wedgeTwo {g : Matrix (Fin 5) (Fin 5) ℝ} (hgsym : g.IsSymm)
    {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j) :
    (of fun _ : Fin 1 ↦ fun p : AntisymmPair 5 ↦ V p.1.1 p.1.2) * wedgeTwoMatrix g =
      (so55LowerBivectorCol g V)ᵀ ∧
    wedgeTwoMatrix g * (of fun _ : Fin 1 ↦ fun q : AntisymmPair 5 ↦ V q.1.1 q.1.2)ᵀ =
      so55LowerBivectorCol g V ∧
    (of fun _ : Fin 1 ↦ fun p : AntisymmPair 5 ↦ V p.1.1 p.1.2) * so55LowerBivectorCol g V =
      ((2⁻¹ : ℝ) * ∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β) • 1 := by
  have hVW : (of fun _ : Fin 1 ↦ fun p : AntisymmPair 5 ↦ V p.1.1 p.1.2) * wedgeTwoMatrix g =
      (so55LowerBivectorCol g V)ᵀ := by
    ext z q; rw [Matrix.mul_apply, Matrix.transpose_apply, so55LowerBivectorCol, Matrix.of_apply]
    simpa [Matrix.of_apply, so55LowerBivector] using sum_skew_mul_wedgeTwoMatrix hV hgsym q
  refine ⟨hVW, ?_, ?_⟩
  · calc wedgeTwoMatrix g * (of fun _ : Fin 1 ↦ fun q : AntisymmPair 5 ↦ V q.1.1 q.1.2)ᵀ
        = (((of fun _ : Fin 1 ↦ fun p : AntisymmPair 5 ↦ V p.1.1 p.1.2) * (wedgeTwoMatrix g)ᵀ))ᵀ :=
          by rw [transpose_mul, transpose_transpose]
      _ = so55LowerBivectorCol g V := by
          rw [(isSymm_wedgeTwoMatrix hgsym).eq, hVW, transpose_transpose]
  · ext z w; fin_cases z; fin_cases w
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      so55LowerBivectorCol, Matrix.of_apply]
    rw [show (∑ p : AntisymmPair 5, V p.1.1 p.1.2 * so55LowerBivector g V p.1.1 p.1.2) =
      ∑ p : AntisymmPair 5, so55LowerBivector g V p.1.1 p.1.2 * V p.1.1 p.1.2 from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    refine sum_skew_pair (fun i j ↦ ?_) hV
    dsimp only [so55LowerBivector]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ ↦ by rw [hV α β]; ring

private lemma so55GenMetricInv_eq_twistInv_congruence {g : Matrix (Fin 5) (Fin 5) ℝ}
    (hg : g.PosDef) {C : Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hC₁₂ : ∀ i j k, C j i k = -C i j k) (hC₂₃ : ∀ i j k, C i k j = -C i j k)
    {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j) :
    so55GenMetricInv g C V = so55TwistInv g C V *
      so55FromBlocks g⁻¹ 0 0 0 (wedgeTwoMatrix g) 0 0 0 (g.det • 1) * (so55TwistInv g C V)ᵀ := by
  have hs_sq : Real.sqrt g.det * Real.sqrt g.det = g.det := Real.mul_self_sqrt hg.det_pos.le
  have hgs : g⁻¹ᵀ = g⁻¹ := (isSymm_of_posDef (posDef_inv_of_posDef hg)).eq
  obtain ⟨hVW, hWV, hVV⟩ := so55BivectorRow_mul_wedgeTwo (isSymm_of_posDef hg) hV
  have hVcolT : (so55LowerBivectorCol g V)ᵀ *
      (of fun _ : Fin 1 ↦ fun q : AntisymmPair 5 ↦ V q.1.1 q.1.2)ᵀ =
      ((2⁻¹ : ℝ) * ∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β) • 1 := by
    rw [← transpose_mul, hVV, transpose_smul, transpose_one]
  simp only [so55TwistInv, so55GenMetricInv, so55FromBlocks_transpose, so55FromBlocks_mul,
    transpose_one, transpose_zero, transpose_neg, transpose_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, add_zero, zero_add, hVW, hWV, hVcolT]
  refine so55FromBlocks_congr rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext μ q; simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      so55ThreeFormMat, so55RaiseOne, Matrix.of_apply]; congr 1
    exact Finset.sum_congr rfl fun α _ ↦ by rw [c_cyclic hC₁₂ hC₂₃ q.1.1 q.1.2 α]
  · ext μ z; fin_cases z; simp [Matrix.smul_apply, Matrix.mul_apply, so55OneFormRow, so55RaiseVec]
  · ext p ν; simp [Matrix.neg_apply, Matrix.mul_apply, so55ThreeFormMat]
  · ext p q; simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      so55ThreeFormMat, Matrix.of_apply]; rw [add_comm]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun α _ ↦ (Finset.sum_mul _ _ _).symm
  · rw [Matrix.mul_assoc (so55ThreeFormMat C) g⁻¹]; ext p z; fin_cases z
    simp [Matrix.add_apply, Matrix.mul_apply, so55LowerBivectorCol, so55ThreeFormMat,
      so55OneFormRow, so55RaiseVec]; ring
  · ext z ν; fin_cases z; simp [Matrix.smul_apply, Matrix.mul_apply, so55OneFormRow]
  · have htr : so55OneFormRow (so55Contraction C V) * g⁻¹ * (so55ThreeFormMat C)ᵀ =
        (so55ThreeFormMat C * (g⁻¹ * (so55OneFormRow (so55Contraction C V))ᵀ))ᵀ := by
      simp only [transpose_mul, transpose_transpose, hgs, Matrix.mul_assoc]
    rw [htr]; ext z q; fin_cases z
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.mul_apply, so55LowerBivectorCol, so55ThreeFormMat,
      so55OneFormRow, Matrix.of_apply, so55RaiseVec]; ring
  · rw [Matrix.mul_assoc (so55OneFormRow (so55Contraction C V)) g⁻¹]
    ext z w; rcases Subsingleton.elim z 0 with rfl; rcases Subsingleton.elim w 0 with rfl
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, Matrix.mul_apply, Matrix.transpose_apply, so55OneFormRow,
      Matrix.of_apply, so55RaiseVec]
    rw [show (∑ x : Fin 5, so55Contraction C V x * ∑ j : Fin 5, g⁻¹ x j * so55Contraction C V j) =
      ∑ x : Fin 5, (∑ j : Fin 5, g⁻¹ x j * so55Contraction C V j) * so55Contraction C V x from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    linear_combination -(((16⁻¹ : ℝ) * (∑ x : Fin 5,
      (∑ j : Fin 5, g⁻¹ x j * so55Contraction C V j) * so55Contraction C V x) +
      (2⁻¹ : ℝ) * (∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β)) * hs_sq)

/-- **Exact 9-Block Inverse Theorem (`M * M⁻¹ = 1` and `M⁻¹ * M = 1`)**: `so55GenMetricInv g C V`
is the exact two-sided `16 × 16` inverse of `so55GenMetric g C V`. -/
theorem so55GenMetric_mul_inv {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j) :
    so55GenMetric g C V * so55GenMetricInv g C V = 1 ∧
      so55GenMetricInv g C V * so55GenMetric g C V = 1 := by
  have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  obtain ⟨hUV, hVU⟩ := so55Twist_mul_inv_and_inv_mul g hC₁₂ hC₂₃ hV
  have hUVt : (so55Twist g C V)ᵀ * (so55TwistInv g C V)ᵀ = 1 := by
    rw [← transpose_mul, hVU, transpose_one]
  have hVUt : (so55TwistInv g C V)ᵀ * (so55Twist g C V)ᵀ = 1 := by
    rw [← transpose_mul, hUV, transpose_one]
  let Dinv := so55FromBlocks g⁻¹ 0 0 0 (wedgeTwoMatrix g) 0 0 0 (g.det • 1)
  have hDD : so55DiagMetric g * Dinv = 1 ∧ Dinv * so55DiagMetric g = 1 := by
    constructor <;> simp [so55DiagMetric, Dinv, so55FromBlocks_mul, mul_nonsing_inv g hgu,
      nonsing_inv_mul g hgu, inv_mul_wedgeTwoMatrix hgu, wedgeTwoMatrix_mul_inv hgu,
      Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hg.det_pos.ne', mul_inv_cancel₀ hg.det_pos.ne',
      so55FromBlocks_one]
  rw [so55GenMetric_eq_twist_congruence hg hC₁₂ hC₂₃ V,
    so55GenMetricInv_eq_twistInv_congruence hg hC₁₂ hC₂₃ hV]; refine ⟨?_, ?_⟩
  · calc ((so55Twist g C V)ᵀ * so55DiagMetric g * so55Twist g C V) *
          (so55TwistInv g C V * Dinv * (so55TwistInv g C V)ᵀ)
        = (so55Twist g C V)ᵀ * so55DiagMetric g * (so55Twist g C V * so55TwistInv g C V) * Dinv *
            (so55TwistInv g C V)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUV, Matrix.mul_one, Matrix.mul_assoc _ _ Dinv, hDD.1, Matrix.mul_one, hUVt]
  · calc (so55TwistInv g C V * Dinv * (so55TwistInv g C V)ᵀ) *
          ((so55Twist g C V)ᵀ * so55DiagMetric g * so55Twist g C V)
        = so55TwistInv g C V * Dinv * ((so55TwistInv g C V)ᵀ * (so55Twist g C V)ᵀ) *
            so55DiagMetric g * so55Twist g C V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVUt, Matrix.mul_one, Matrix.mul_assoc _ Dinv, hDD.2, Matrix.mul_one, hVU]

/-- Tensor-normalized inverse metric `so55Scale * so55GenMetricInv g C V * so55Scale`. -/
def so55GenMetricInvTensor (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  so55Scale * so55GenMetricInv g C V * so55Scale

/-- Printed `16 × 16` matrix for the inverse generalized metric (omitting `g.det` on `(16, 16)`). -/
def so55GenMetricInvPrinted (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  let s := Real.sqrt g.det; let r2Inv := (Real.sqrt 2)⁻¹; let X := so55Contraction C V
  let Xup := so55RaiseVec g⁻¹ X
  let Vsq := ∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β
  so55FromBlocks g⁻¹ (of fun μ q ↦ -r2Inv * so55RaiseOne g⁻¹ C μ q.1.1 q.1.2)
    (of fun μ _ ↦ (4⁻¹ : ℝ) * s * Xup μ)
    (of fun p ν ↦ -r2Inv * ∑ α : Fin 5, C p.1.1 p.1.2 α * g⁻¹ α ν)
    (of fun p q ↦ metricPairTensor g p.1.1 p.1.2 q.1.1 q.1.2 +
      (2⁻¹ : ℝ) * ∑ α : Fin 5, ∑ β : Fin 5, C p.1.1 p.1.2 α * g⁻¹ α β * C q.1.1 q.1.2 β)
    (of fun p _ ↦ -r2Inv * s * so55LowerBivector g V p.1.1 p.1.2 -
      (4⁻¹ : ℝ) * r2Inv * s * ∑ μ : Fin 5, C p.1.1 p.1.2 μ * Xup μ)
    (of fun _ ν ↦ (4⁻¹ : ℝ) * s * ∑ α : Fin 5, X α * g⁻¹ α ν)
    (of fun _ q ↦ -r2Inv * s * so55LowerBivector g V q.1.1 q.1.2 -
      (4⁻¹ : ℝ) * r2Inv * s * ∑ μ : Fin 5, C q.1.1 q.1.2 μ * Xup μ)
    ((1 + (2⁻¹ : ℝ) * Vsq + (16⁻¹ : ℝ) * ∑ μ : Fin 5, Xup μ * X μ) • 1)

/-- Difference between `so55GenMetricInvPrinted` and `so55GenMetricInvTensor` on `(16, 16)`. -/
theorem so55GenMetricInvPrinted_eq_add_diff (g : Matrix (Fin 5) (Fin 5) ℝ)
    (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (V : Fin 5 → Fin 5 → ℝ) :
    let X := so55Contraction C V; let Vsq := ∑ α, ∑ β, so55LowerBivector g V α β * V α β
    so55GenMetricInvPrinted g C V = so55GenMetricInvTensor g C V + so55FromBlocks 0 0 0 0 0 0 0 0
      (((1 - g.det) * (1 + (2⁻¹ : ℝ) * Vsq +
        (16⁻¹ : ℝ) * ∑ μ : Fin 5, so55RaiseVec g⁻¹ X μ * X μ)) • 1) := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hadd33 : ∀ (A₁₁ : Matrix (Fin 5) (Fin 5) ℝ) A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ C₃₃,
      so55FromBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ + so55FromBlocks 0 0 0 0 0 0 0 0 C₃₃ =
        so55FromBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ (A₃₃ + C₃₃) := by
    intros; ext (i | (i | i)) (j | (j | j)) <;> simp [so55FromBlocks]
  dsimp only [so55GenMetricInvPrinted, so55GenMetricInvTensor, so55GenMetricInv, so55Scale]
  simp only [so55FromBlocks_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, add_zero, zero_add, hsq, hadd33]
  refine so55FromBlocks_congr rfl ?_ rfl ?_ ?_ ?_ rfl ?_ ?_
  · ext; simp
  · ext; simp
  · ext; simp [wedgeTwoMatrix_apply, metricPairTensor_apply]; ring
  · ext; simp; ring
  · ext; simp; ring
  · ext; simp [Matrix.add_apply]; ring

/-- Diagonal multiplicity matrix `diag(I_5, 2 I_{10}, I_1)` for `5 × 5` pair contractions. -/
def so55PairWeight : Matrix SO55Index SO55Index ℝ := so55FromBlocks 1 0 0 0 ((2 : ℝ) • 1) 0 0 0 1

private lemma so55Scale_pairWeight :
    so55Scale * so55PairWeight * so55Scale = 1 ∧ so55Scale * so55Scale * so55PairWeight = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨?_, ?_⟩ <;> {
    simp only [so55Scale, so55PairWeight, so55FromBlocks_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.mul_smul, smul_smul, smul_zero, add_zero, zero_add, ← so55FromBlocks_one]
    refine so55FromBlocks_congr rfl rfl rfl rfl ?_ rfl rfl rfl rfl
    ext p q; simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) p q * (2 * hsq) }

/-- Two-sided inverse relation for `so55GenMetricTensor` and `so55GenMetricInvTensor` under
`so55PairWeight`. -/
theorem so55GenMetricTensor_mul_inv {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j) :
    (so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvTensor g C V * so55PairWeight) = 1 ∧
      (so55GenMetricInvTensor g C V * so55PairWeight) *
        (so55GenMetricTensor g C V * so55PairWeight) = 1 := by
  obtain ⟨h1, h2⟩ := so55GenMetric_mul_inv hg hC₁₂ hC₂₃ hV
  obtain ⟨hSP1, hSP2⟩ := so55Scale_pairWeight
  rw [so55GenMetricTensor_eq_scale_congruence, so55GenMetricInvTensor]; refine ⟨?_, ?_⟩
  · calc (so55Scale * so55GenMetric g C V * so55Scale * so55PairWeight) *
          (so55Scale * so55GenMetricInv g C V * so55Scale * so55PairWeight)
        = so55Scale * so55GenMetric g C V * (so55Scale * so55PairWeight * so55Scale) *
            so55GenMetricInv g C V * so55Scale * so55PairWeight := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSP1, Matrix.mul_one, Matrix.mul_assoc so55Scale, h1, Matrix.mul_one, hSP2]
  · calc (so55Scale * so55GenMetricInv g C V * so55Scale * so55PairWeight) *
          (so55Scale * so55GenMetric g C V * so55Scale * so55PairWeight)
        = so55Scale * so55GenMetricInv g C V * (so55Scale * so55PairWeight * so55Scale) *
            so55GenMetric g C V * so55Scale * so55PairWeight := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSP1, Matrix.mul_one, Matrix.mul_assoc so55Scale, h2, Matrix.mul_one, hSP2]

/-- Whenever `g.PosDef` and `g.det ≠ 1`, `so55GenMetricInvPrinted g C V` fails the `16 × 16`
inverse relation with `so55GenMetricTensor g C V` on `(16, 16)`. -/
theorem so55GenMetricInvPrinted_ne_one_of_det_ne_one {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    (hdet : g.det ≠ 1) {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j) :
    (so55GenMetricTensor g C V * so55PairWeight) *
      (so55GenMetricInvPrinted g C V * so55PairWeight) ≠ 1 := by
  intro heq; let X := so55Contraction C V
  let Vsq := ∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β
  let Xsq := ∑ μ : Fin 5, so55RaiseVec g⁻¹ X μ * X μ
  let c := (1 - g.det) * (1 + (2⁻¹ : ℝ) * Vsq + (16⁻¹ : ℝ) * Xsq)
  have hXnn : 0 ≤ Xsq := by
    rw [show Xsq = star X ⬝ᵥ (g⁻¹ *ᵥ X) from by
      simp only [Xsq, so55RaiseVec, dotProduct, mulVec, star_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact (posDef_inv_of_posDef hg).posSemidef.dotProduct_mulVec_nonneg X
  have hVnn : 0 ≤ (2⁻¹ : ℝ) * Vsq := by
    let u : AntisymmPair 5 → ℝ := fun p ↦ V p.1.1 p.1.2
    obtain ⟨_, hWV, hVV⟩ := so55BivectorRow_mul_wedgeTwo (isSymm_of_posDef hg) hV
    have h1 := congrFun₂ hVV 0 0; rw [← hWV] at h1
    have hdot : ((of fun _ : Fin 1 ↦ u) * (wedgeTwoMatrix g * (of fun _ : Fin 1 ↦ u)ᵀ)) 0 0 =
        star u ⬝ᵥ (wedgeTwoMatrix g *ᵥ u) := by
      simp [Matrix.mul_apply, dotProduct, mulVec, star_trivial]
    rw [hdot] at h1
    rw [show 2⁻¹ * Vsq = star u ⬝ᵥ (wedgeTwoMatrix g *ᵥ u) by simpa [Vsq] using h1.symm]
    exact (posDef_wedgeTwoMatrix hg).posSemidef.dotProduct_mulVec_nonneg u
  have hc_ne : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hdet.symm) (by linarith)
  rw [so55GenMetricInvPrinted_eq_add_diff, Matrix.add_mul, Matrix.mul_add,
    (so55GenMetricTensor_mul_inv hg hC₁₂ hC₂₃ hV).1] at heq
  have h33 := congrFun₂ heq (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0))
  have hblk : ((so55GenMetricTensor g C V * so55PairWeight) *
      (so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) * so55PairWeight))
      (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) = (g.det)⁻¹ * c := by
    dsimp only [so55GenMetricTensor, so55PairWeight]
    simp only [so55FromBlocks_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add]
    simp [so55FromBlocks]; ring
  rw [Matrix.add_apply, hblk] at h33
  exact mul_ne_zero (inv_ne_zero hg.det_pos.ne') hc_ne (by linarith)
/-- For `C = 0, V = 0`, entry `(16, 16)` of `(M * M_printed)` equals `(g.det)⁻¹`. -/
theorem so55GenMetricTensor_zeroFlux_mul_printed_entry33 (g : Matrix (Fin 5) (Fin 5) ℝ) :
    ((so55GenMetricTensor g 0 0 * so55PairWeight) *
      (so55GenMetricInvPrinted g 0 0 * so55PairWeight))
      (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) = (g.det)⁻¹ := by
  simp [so55GenMetricTensor, so55GenMetricInvPrinted, so55PairWeight, so55FromBlocks,
    Matrix.mul_apply, Fintype.sum_sum_type, so55Contraction, so55RaiseVec, so55LowerBivector]
/-- Concrete positive-definite 5D metric `g = 2 • 1` (`det g = 32`) and non-zero alternating 3-form
`C_{ijk} = ε_{ijk34}` (`C_{012} = 1`) with `V = so55DualBivector g C`, inhabiting all Section 5
hypotheses while refuting `so55GenMetricInvPrinted`. -/
theorem so55GenMetricInvPrinted_counterexample :
    let g : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • 1
    let C : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4]
    let V := so55DualBivector g C
    g.PosDef ∧ C 0 1 2 = 1 ∧ (∀ i j k, C j i k = -C i j k) ∧ (∀ i j k, C i k j = -C i j k) ∧
      (so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvTensor g C V * so55PairWeight) = 1 ∧
      (so55GenMetricTensor g C V * so55PairWeight) *
        (so55GenMetricInvPrinted g C V * so55PairWeight) ≠ 1 := by
  let g : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • 1
  let C : Fin 5 → Fin 5 → Fin 5 → ℝ := fun i j k ↦ leviCivita ![i, j, k, 3, 4]
  have hg : g.PosDef := by
    rw [show g = diagonal fun _ : Fin 5 ↦ (2 : ℝ) by ext i j; by_cases h : i = j <;> simp [g, h]]
    exact posDef_diagonal_of_pos fun _ ↦ by norm_num
  have hdet : g.det ≠ 1 := by simp [g]; norm_num
  have hC012 : C 0 1 2 = 1 := by
    dsimp only [C]
    rw [show (![(0 : Fin 5), 1, 2, 3, 4] : Fin 5 → Fin 5) = id by ext a; fin_cases a <;> rfl]
    exact leviCivita_id 5
  have hC₁₂ : ∀ i j k, C j i k = -C i j k := fun i j k ↦ by
    have hidx : (![j, i, k, 3, 4] : Fin 5 → Fin 5) = ![i, j, k, 3, 4] ∘ Equiv.swap 0 1 := by
      ext a; fin_cases a <;> rfl
    simpa only [C, hidx] using leviCivita_swap (![i, j, k, 3, 4]) (by decide : (0 : Fin 5) ≠ 1)
  have hC₂₃ : ∀ i j k, C i k j = -C i j k := fun i j k ↦ by
    have hidx : (![i, k, j, 3, 4] : Fin 5 → Fin 5) = ![i, j, k, 3, 4] ∘ Equiv.swap 1 2 := by
      ext a; fin_cases a <;> rfl
    simpa only [C, hidx] using leviCivita_swap (![i, j, k, 3, 4]) (by decide : (1 : Fin 5) ≠ 2)
  exact ⟨hg, hC012, hC₁₂, hC₂₃,
    (so55GenMetricTensor_mul_inv hg hC₁₂ hC₂₃ (so55DualBivector_swap g C)).1,
    so55GenMetricInvPrinted_ne_one_of_det_ne_one hg hdet hC₁₂ hC₂₃ (so55DualBivector_swap g C)⟩

/-! ### 3. `SO(5,5)` Lagrangian Density and General Courant Anchor Decomposition -/

/-- The 4-term `SO(5,5)` exceptional field theory Lagrangian potential density. -/
def so55LagrangianDensity (sqrtDetExt : ℝ) (M : Matrix SO55Index SO55Index ℝ)
    (dM : SO55Index → Matrix SO55Index SO55Index ℝ) : ℝ :=
  let MInv := M⁻¹; let dMInv := fun N ↦ -(MInv * dM N * MInv)
  let dLog := fun P ↦ ∑ K : SO55Index, ∑ L : SO55Index, MInv K L * dM P K L
  sqrtDetExt *
    ((16⁻¹ : ℝ) * ∑ M', ∑ N', ∑ K, ∑ L, MInv M' N' * dMInv M' K L * dM N' K L -
      (2⁻¹ : ℝ) * ∑ M', ∑ N', ∑ K, ∑ L, MInv M' N' * dMInv N' K L * dM L M' K +
      (3 / 128 : ℝ) * ∑ M', ∑ N', MInv M' N' * dLog M' * dLog N' -
      (8⁻¹ : ℝ) * ∑ M', ∑ N', ∑ P, ∑ Q, MInv M' N' * MInv P Q * dLog P * dM M' N' Q)

/-- Induced global linear transformation on extended derivatives `∂_N M_{KL}`. -/
def so55TransformDeriv (U : Matrix SO55Index SO55Index ℝ)
    (dM : SO55Index → Matrix SO55Index SO55Index ℝ) (N : SO55Index) :
    Matrix SO55Index SO55Index ℝ := ∑ P : SO55Index, U P N • (Uᵀ * dM P * U)

private lemma sum_swap22_so55 (f : SO55Index → SO55Index → SO55Index → SO55Index → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 : ∀ g : SO55Index → SO55Index → SO55Index → ℝ,
      (∑ b, ∑ c, ∑ d, g b c d) = ∑ c, ∑ d, ∑ b, g b c d := fun g ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Eq.trans (Finset.sum_congr rfl fun a _ ↦ h1 (f a)) (h1 fun a c d ↦ ∑ b, f a b c d)

private lemma sandwich_mul_so55 {U X Y Z : Matrix SO55Index SO55Index ℝ} (hU : IsUnit U.det) :
    (U⁻¹ * X * (U⁻¹)ᵀ) * (Uᵀ * Y * U) * (U⁻¹ * Z * (U⁻¹)ᵀ) = U⁻¹ * (X * Y * Z) * (U⁻¹)ᵀ := by
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  calc (U⁻¹ * X * (U⁻¹)ᵀ) * (Uᵀ * Y * U) * (U⁻¹ * Z * (U⁻¹)ᵀ)
      = U⁻¹ * X * ((U⁻¹)ᵀ * Uᵀ) * Y * (U * U⁻¹) * Z * (U⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
    _ = U⁻¹ * (X * Y * Z) * (U⁻¹)ᵀ := by
        rw [hUtU, mul_nonsing_inv U hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma sum_congr_pair_so55 {U A B : Matrix SO55Index SO55Index ℝ} (hU : IsUnit U.det) :
    (∑ K, ∑ L, (U⁻¹ * A * (U⁻¹)ᵀ) K L * (Uᵀ * B * U) K L) = ∑ K, ∑ L, A K L * B K L := by
  have hUtU : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  have htr : ∀ X Y : Matrix SO55Index SO55Index ℝ,
      (∑ K, ∑ L, X K L * Y K L) = (Xᵀ * Y).trace := fun X Y ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [htr, htr, show (U⁻¹ * A * (U⁻¹)ᵀ)ᵀ * (Uᵀ * B * U) = U⁻¹ * (Aᵀ * B) * U by
    calc (U⁻¹ * A * (U⁻¹)ᵀ)ᵀ * (Uᵀ * B * U)
        = U⁻¹ * Aᵀ * ((U⁻¹)ᵀ * Uᵀ) * B * U := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = U⁻¹ * (Aᵀ * B) * U := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
  rw [trace_mul_cycle, mul_nonsing_inv U hU, Matrix.one_mul]

private lemma sum_congr_outer_so55 {U A : Matrix SO55Index SO55Index ℝ} (hU : IsUnit U.det)
    (P Q : SO55Index) :
    (∑ M', ∑ N', U P M' * U Q N' * (U⁻¹ * A * (U⁻¹)ᵀ) M' N') = A P Q := by
  have h1 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv U hU, transpose_one]
  calc (∑ M', ∑ N', U P M' * U Q N' * (U⁻¹ * A * (U⁻¹)ᵀ) M' N')
      = (U * (U⁻¹ * A * (U⁻¹)ᵀ) * Uᵀ) P Q := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ((U * U⁻¹) * A * ((U⁻¹)ᵀ * Uᵀ)) P Q := by simp only [Matrix.mul_assoc]
    _ = A P Q := by rw [mul_nonsing_inv U hU, h1, Matrix.one_mul, Matrix.mul_one]

/-- Global congruence invariance of `so55LagrangianDensity` under any invertible `16 × 16` `U`. -/
theorem so55LagrangianDensity_invariant (sqrtDetExt : ℝ) (M : Matrix SO55Index SO55Index ℝ)
    (dM : SO55Index → Matrix SO55Index SO55Index ℝ) {U : Matrix SO55Index SO55Index ℝ}
    (hU : IsUnit U.det) :
    so55LagrangianDensity sqrtDetExt (Uᵀ * M * U) (so55TransformDeriv U dM) =
      so55LagrangianDensity sqrtDetExt M dM := by
  have hMinv : (Uᵀ * M * U)⁻¹ = U⁻¹ * M⁻¹ * (U⁻¹)ᵀ := by
    have hUt : (Uᵀ)⁻¹ = (U⁻¹)ᵀ := Matrix.inv_eq_right_inv
      (by rw [← transpose_mul, nonsing_inv_mul U hU, transpose_one])
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUt, Matrix.mul_assoc]
  let dMInv := fun P ↦ -(M⁻¹ * dM P * M⁻¹)
  let dLog := fun P ↦ ∑ K : SO55Index, ∑ L : SO55Index, M⁻¹ K L * dM P K L
  have htr : ∀ X Y : Matrix SO55Index SO55Index ℝ,
      (∑ K, ∑ L, X K L * Y K L) = (Xᵀ * Y).trace := fun X Y ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hc_pair : ∀ (c : ℝ) (X Y : Matrix SO55Index SO55Index ℝ),
      (∑ K, ∑ L, c * X K L * Y K L) = c * (Xᵀ * Y).trace := fun c X Y ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, htr]
  have htrM : ((U⁻¹ * M⁻¹ * (U⁻¹)ᵀ))ᵀ = U⁻¹ * (M⁻¹)ᵀ * (U⁻¹)ᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hdMInv : ∀ N', -((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM N' * (Uᵀ * M * U)⁻¹) =
      ∑ P, U P N' • (U⁻¹ * dMInv P * (U⁻¹)ᵀ) := fun N' ↦ by
    rw [hMinv, so55TransformDeriv, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, sandwich_mul_so55 hU]
    simp only [dMInv, Matrix.mul_neg, Matrix.neg_mul]
  have hdLog : ∀ N', (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM N' K L) =
      ∑ P, U P N' * dLog P := fun N' ↦ by
    rw [htr, hMinv, so55TransformDeriv, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← htr, sum_congr_pair_so55 hU]
  have ht1 : (∑ M', ∑ N', ∑ K, ∑ L, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM M' * (Uᵀ * M * U)⁻¹)) K L *
        so55TransformDeriv U dM N' K L) =
      ∑ P, ∑ Q, ∑ K, ∑ L, M⁻¹ P Q * dMInv P K L * dM Q K L := by
    have hinner : ∀ M' N', (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM M' * (Uᵀ * M * U)⁻¹)) K L *
          so55TransformDeriv U dM N' K L) =
        ∑ P, ∑ Q, (U P M' * U Q N' * (Uᵀ * M * U)⁻¹ M' N') *
          (∑ K, ∑ L, dMInv P K L * dM Q K L) := fun M' N' ↦ by
      rw [hc_pair, hdMInv M', so55TransformDeriv, transpose_sum, Matrix.sum_mul, trace_sum,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul,
        ← htr, sum_congr_pair_so55 hU]; ring
    simp_rw [hinner]; rw [sum_swap22_so55]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    simp_rw [← Finset.sum_mul, hMinv, sum_congr_outer_so55 hU, Finset.mul_sum, mul_assoc]
  have ht2 : (∑ M', ∑ N', ∑ K, ∑ L, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM N' * (Uᵀ * M * U)⁻¹)) K L *
        so55TransformDeriv U dM L M' K) =
      ∑ M', ∑ N', ∑ K, ∑ L, M⁻¹ M' N' * dMInv N' K L * dM L M' K := by
    have hreord : ∀ (f : SO55Index → SO55Index → SO55Index → SO55Index → ℝ),
        (∑ M', ∑ N', ∑ K, ∑ L, f M' N' K L) = ∑ N', ∑ L, ∑ M', ∑ K, f M' N' K L := fun f ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      exact Eq.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) Finset.sum_comm
    have hmat : ∀ N' L, (∑ M', ∑ K, (Uᵀ * M * U)⁻¹ M' N' *
        (-((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM N' * (Uᵀ * M * U)⁻¹)) K L *
          so55TransformDeriv U dM L M' K) =
        ∑ P, ∑ Q, U P N' * U Q L * (U⁻¹ * ((M⁻¹)ᵀ * dM Q * dMInv P) * (U⁻¹)ᵀ) N' L := fun N' L ↦ by
      have hm1 : (∑ M', ∑ K, (Uᵀ * M * U)⁻¹ M' N' *
          (-((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM N' * (Uᵀ * M * U)⁻¹)) K L *
            so55TransformDeriv U dM L M' K) =
          (((Uᵀ * M * U)⁻¹)ᵀ * so55TransformDeriv U dM L *
            (-((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM N' * (Uᵀ * M * U)⁻¹))) N' L := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hm1, hdMInv N', so55TransformDeriv, hMinv, htrM, Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.smul_apply,
        smul_eq_mul, sandwich_mul_so55 hU]
    conv_lhs => rw [hreord]
    conv_rhs => rw [hreord]
    rw [Finset.sum_congr rfl fun N' _ ↦ Finset.sum_congr rfl fun L _ ↦ hmat N' L, sum_swap22_so55]
    refine Finset.sum_congr rfl fun N' _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
    rw [sum_congr_outer_so55 hU]; simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht3 : (∑ M', ∑ N', (Uᵀ * M * U)⁻¹ M' N' *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM M' K L) *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM N' K L)) =
      ∑ P, ∑ Q, M⁻¹ P Q * dLog P * dLog Q := by
    have hinner : ∀ M' N', (Uᵀ * M * U)⁻¹ M' N' *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM M' K L) *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM N' K L) =
        ∑ P, ∑ Q, (U P M' * U Q N' * (Uᵀ * M * U)⁻¹ M' N') * (dLog P * dLog Q) := fun M' N' ↦ by
      rw [hdLog M', hdLog N']
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [sum_swap22_so55]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    simp_rw [← Finset.sum_mul, hMinv, sum_congr_outer_so55 hU]; ring
  have ht4 : (∑ M', ∑ N', ∑ P', ∑ Q', (Uᵀ * M * U)⁻¹ M' N' * (Uᵀ * M * U)⁻¹ P' Q' *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM P' K L) *
        so55TransformDeriv U dM M' N' Q') =
      ∑ M', ∑ N', ∑ P, ∑ Q, M⁻¹ M' N' * M⁻¹ P Q * dLog P * dM M' N' Q := by
    have hreord : ∀ (f : SO55Index → SO55Index → SO55Index → SO55Index → ℝ),
        (∑ M', ∑ N', ∑ P', ∑ Q', f M' N' P' Q') = ∑ M', ∑ P', ∑ N', ∑ Q', f M' N' P' Q' :=
      fun f ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hmat : ∀ M' P', (∑ N', ∑ Q', (Uᵀ * M * U)⁻¹ M' N' * (Uᵀ * M * U)⁻¹ P' Q' *
        (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM P' K L) *
        so55TransformDeriv U dM M' N' Q') =
        ∑ S, ∑ R, (U S M' * U R P' * (U⁻¹ * (M⁻¹ * dM S * (M⁻¹)ᵀ) * (U⁻¹)ᵀ) M' P') * dLog R :=
      fun M' P' ↦ by
        have hm1 : (∑ N', ∑ Q', (Uᵀ * M * U)⁻¹ M' N' * (Uᵀ * M * U)⁻¹ P' Q' *
            (∑ K, ∑ L, (Uᵀ * M * U)⁻¹ K L * so55TransformDeriv U dM P' K L) *
            so55TransformDeriv U dM M' N' Q') =
            ((Uᵀ * M * U)⁻¹ * so55TransformDeriv U dM M' * ((Uᵀ * M * U)⁻¹)ᵀ) M' P' *
              (∑ R, U R P' * dLog R) := by
          rw [hdLog P']
          simp_rw [mul_right_comm _ (∑ R, U R P' * dLog R), ← Finset.sum_mul]
          congr 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hm1, hMinv, htrM, so55TransformDeriv, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
          Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          sandwich_mul_so55 hU]; ring
    conv_lhs => rw [hreord]
    conv_rhs => rw [hreord]
    rw [Finset.sum_congr rfl fun M' _ ↦ Finset.sum_congr rfl fun P' _ ↦ hmat M' P', sum_swap22_so55]
    refine Finset.sum_congr rfl fun M' _ ↦ Finset.sum_congr rfl fun P _ ↦ ?_
    simp_rw [← Finset.sum_mul, sum_congr_outer_so55 hU]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [so55LagrangianDensity]; rw [ht1, ht2, ht3, ht4]

/-- General `3 × 3` block `SO(5,5)` transformation matrix `U_M{}^N` acting on `5 + 10 + 1`. -/
def so55TransformMatrix (a : Matrix (Fin 5) (Fin 5) ℝ) (b : Matrix (Fin 5) (AntisymmPair 5) ℝ)
    (m : Matrix (Fin 5) (Fin 1) ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (n : Matrix (AntisymmPair 5) (Fin 1) ℝ)
    (p : Matrix (Fin 1) (Fin 5) ℝ) (q : Matrix (Fin 1) (AntisymmPair 5) ℝ)
    (z : Matrix (Fin 1) (Fin 1) ℝ) : Matrix SO55Index SO55Index ℝ :=
  so55FromBlocks a b m k d n p q z

/-- Column-generic anchor block `u₁ - (1 / √2) Cᵀ u₂ + (1 / 4) √(det g) Xᵀ u₃`. -/
def so55AnchorCol {J : Type*} (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (u₁ : Matrix (Fin 5) J ℝ) (u₂ : Matrix (AntisymmPair 5) J ℝ)
    (u₃ : Matrix (Fin 1) J ℝ) : Matrix (Fin 5) J ℝ :=
  u₁ - (Real.sqrt 2)⁻¹ • ((so55ThreeFormMat C)ᵀ * u₂) +
    ((4⁻¹ : ℝ) * Real.sqrt g.det) • ((so55OneFormRow (so55Contraction C V))ᵀ * u₃)

/-- The `SO(5,5)` Courant algebroid anchor `γ = a - (1 / √2) Cᵀ k + (1 / 4) √(det g) Xᵀ p`. -/
def so55Anchor (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (a : Matrix (Fin 5) (Fin 5) ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (p : Matrix (Fin 1) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ := so55AnchorCol g C V a k p

/-- Auxiliary `5 × 10` block `σ = b - (1 / √2) Cᵀ d + (1 / 4) √(det g) Xᵀ q` for the dual 3-form. -/
def so55Sigma (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (b : Matrix (Fin 5) (AntisymmPair 5) ℝ)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (q : Matrix (Fin 1) (AntisymmPair 5) ℝ) :
    Matrix (Fin 5) (AntisymmPair 5) ℝ := so55AnchorCol g C V b d q

/-- Auxiliary `5 × 1` block `η = m - (1 / √2) Cᵀ n + (1 / 4) √(det g) Xᵀ z` for the dual 1-form. -/
def so55Eta (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (m : Matrix (Fin 5) (Fin 1) ℝ) (n : Matrix (AntisymmPair 5) (Fin 1) ℝ)
    (z : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 5) (Fin 1) ℝ := so55AnchorCol g C V m n z

/-- Squared norm `∑_{α,β} V_{αβ} V^{αβ}` of a bivector `V` with respect to `g`. -/
def so55BivectorNormSq (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ) : ℝ :=
  ∑ α : Fin 5, ∑ β : Fin 5, so55LowerBivector g V α β * V α β

/-- Squared norm `∑_μ X^μ X_μ` of a 1-form `X` with respect to an inverse metric `gInv`. -/
def so55OneFormNormSq (gInv : Matrix (Fin 5) (Fin 5) ℝ) (X : Fin 5 → ℝ) : ℝ :=
  ∑ μ : Fin 5, so55RaiseVec gInv X μ * X μ

/-- Column-generic off-diagonal bundle-mixing remainder with `(16, 16)` scalar weight `w`. -/
def so55DeltaCol {J : Type*} (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ) (w : ℝ)
    (k : Matrix (AntisymmPair 5) (Fin 5) ℝ) (p : Matrix (Fin 1) (Fin 5) ℝ)
    (u₂ : Matrix (AntisymmPair 5) J ℝ) (u₃ : Matrix (Fin 1) J ℝ) : Matrix (Fin 5) J ℝ :=
  kᵀ * ((2⁻¹ : ℝ) • wedgeTwoMatrix g) * u₂ + w • (pᵀ * u₃) -
    ((Real.sqrt 2)⁻¹ * Real.sqrt g.det) •
      (kᵀ * so55LowerBivectorCol g V * u₃ + pᵀ * (so55LowerBivectorCol g V)ᵀ * u₂)

/-- Off-diagonal bundle-mixing remainder `δ₁` for `(1, 1)` of `so55GenMetricInvTensor`. -/
def so55Delta1 (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ)
    (k : Matrix (AntisymmPair 5) (Fin 5) ℝ) (p : Matrix (Fin 1) (Fin 5) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  so55DeltaCol g V (g.det * (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V)) k p k p

/-- Off-diagonal bundle-mixing remainder `δ₂` for `(1, 2)` of `so55GenMetricInvTensor`. -/
def so55Delta2 (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ)
    (k : Matrix (AntisymmPair 5) (Fin 5) ℝ) (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ)
    (p : Matrix (Fin 1) (Fin 5) ℝ) (q : Matrix (Fin 1) (AntisymmPair 5) ℝ) :
    Matrix (Fin 5) (AntisymmPair 5) ℝ :=
  so55DeltaCol g V (g.det * (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V)) k p d q

/-- Off-diagonal bundle-mixing remainder `δ₃` for `(1, 3)` of `so55GenMetricInvTensor`. -/
def so55Delta3 (g : Matrix (Fin 5) (Fin 5) ℝ) (V : Fin 5 → Fin 5 → ℝ)
    (k : Matrix (AntisymmPair 5) (Fin 5) ℝ) (n : Matrix (AntisymmPair 5) (Fin 1) ℝ)
    (p : Matrix (Fin 1) (Fin 5) ℝ) (z : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  so55DeltaCol g V (g.det * (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V)) k p n z

/-- Remainder `δ₁` for `so55GenMetricInvPrinted`, carrying `X^2 / 16 - |g| X^2 / 16`. -/
def so55Delta1Printed (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (p : Matrix (Fin 1) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let Xsq := so55OneFormNormSq g⁻¹ (so55Contraction C V)
  so55DeltaCol g V
    (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V + (16⁻¹ : ℝ) * Xsq - (16⁻¹ : ℝ) * g.det * Xsq) k p k p

/-- Remainder `δ₂` for `so55GenMetricInvPrinted`, carrying `X^2 / 16 - |g| X^2 / 16`. -/
def so55Delta2Printed (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (p : Matrix (Fin 1) (Fin 5) ℝ)
    (q : Matrix (Fin 1) (AntisymmPair 5) ℝ) : Matrix (Fin 5) (AntisymmPair 5) ℝ :=
  let Xsq := so55OneFormNormSq g⁻¹ (so55Contraction C V)
  so55DeltaCol g V
    (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V + (16⁻¹ : ℝ) * Xsq - (16⁻¹ : ℝ) * g.det * Xsq) k p d q

/-- Remainder `δ₃` for `so55GenMetricInvPrinted`, carrying `X^2 / 16 - |g| X^2 / 16`. -/
def so55Delta3Printed (g : Matrix (Fin 5) (Fin 5) ℝ) (C : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (V : Fin 5 → Fin 5 → ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (n : Matrix (AntisymmPair 5) (Fin 1) ℝ) (p : Matrix (Fin 1) (Fin 5) ℝ)
    (z : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  let Xsq := so55OneFormNormSq g⁻¹ (so55Contraction C V)
  so55DeltaCol g V
    (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V + (16⁻¹ : ℝ) * Xsq - (16⁻¹ : ℝ) * g.det * Xsq) k p n z

private lemma so55UpperBlocks_transform_shift {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    {C : Fin 5 → Fin 5 → Fin 5 → ℝ} (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j)
    (c : ℝ) (a : Matrix (Fin 5) (Fin 5) ℝ) (b : Matrix (Fin 5) (AntisymmPair 5) ℝ)
    (m : Matrix (Fin 5) (Fin 1) ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (n : Matrix (AntisymmPair 5) (Fin 1) ℝ)
    (p : Matrix (Fin 1) (Fin 5) ℝ) (q : Matrix (Fin 1) (AntisymmPair 5) ℝ)
    (z : Matrix (Fin 1) (Fin 1) ℝ) :
    let U := so55TransformMatrix a b m k d n p q z
    let M' := Uᵀ * (so55GenMetricInvTensor g C V + so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1)) * U
    let γ := so55Anchor g C V a k p
    so55Block11 M' = γᵀ * g⁻¹ * γ + so55Delta1 g V k p + c • (pᵀ * p) ∧
    so55Block12 M' = γᵀ * g⁻¹ * so55Sigma g C V b d q + so55Delta2 g V k d p q + c • (pᵀ * q) ∧
    so55Block13 M' = γᵀ * g⁻¹ * so55Eta g C V m n z + so55Delta3 g V k n p z + c • (pᵀ * z) := by
  have hs_sq : Real.sqrt g.det * Real.sqrt g.det = g.det := Real.mul_self_sqrt hg.det_pos.le
  have hr2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hVW, hWV, hVV⟩ := so55BivectorRow_mul_wedgeTwo (isSymm_of_posDef hg) hV
  let U := so55TransformMatrix a b m k d n p q z; let W := (so55TwistInv g C V)ᵀ * so55Scale * U
  let Dinv := so55FromBlocks g⁻¹ 0 0 0 (wedgeTwoMatrix g) 0 0 0 ((g.det + c) • 1)
  have hcongr : Uᵀ * (so55GenMetricInvTensor g C V + so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1)) * U =
      Wᵀ * Dinv * W := by
    have hD0 : Dinv = so55FromBlocks g⁻¹ 0 0 0 (wedgeTwoMatrix g) 0 0 0 (g.det • 1) +
        so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) := by
      dsimp only [Dinv]; rw [add_smul]; ext (i | (i | i)) (j | (j | j)) <;> simp [so55FromBlocks]
    have hT0 : so55TwistInv g C V * so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) *
        (so55TwistInv g C V)ᵀ = so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) := by
      simp [so55TwistInv, so55FromBlocks_transpose, so55FromBlocks_mul]
    have hDadd : so55TwistInv g C V *
        so55FromBlocks g⁻¹ 0 0 0 (wedgeTwoMatrix g) 0 0 0 (g.det • 1) * (so55TwistInv g C V)ᵀ +
        so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) =
        so55TwistInv g C V * Dinv * (so55TwistInv g C V)ᵀ := by
      rw [hD0, Matrix.mul_add, Matrix.add_mul, hT0]
    have hS0 : so55Scale * so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) * so55Scale =
        so55FromBlocks 0 0 0 0 0 0 0 0 (c • 1) := by simp [so55Scale, so55FromBlocks_mul]
    rw [← hS0]; dsimp only [so55GenMetricInvTensor, W]
    rw [← Matrix.add_mul, ← Matrix.mul_add, so55GenMetricInv_eq_twistInv_congruence hg hC₁₂ hC₂₃ hV,
      hDadd]
    simp only [transpose_mul, transpose_transpose, so55Scale_transpose, Matrix.mul_assoc]
  let Vrow : Matrix (Fin 1) (AntisymmPair 5) ℝ := of fun _ x ↦ V x.1.1 x.1.2
  have hW : W = so55FromBlocks
      (so55Anchor g C V a k p) (so55Sigma g C V b d q) (so55Eta g C V m n z)
      ((Real.sqrt 2)⁻¹ • k - Real.sqrt g.det • (Vrowᵀ * p))
      ((Real.sqrt 2)⁻¹ • d - Real.sqrt g.det • (Vrowᵀ * q))
      ((Real.sqrt 2)⁻¹ • n - Real.sqrt g.det • (Vrowᵀ * z)) p q z := by
    dsimp only [W, U, so55TransformMatrix, so55TwistInv, so55Scale, so55Anchor, so55Sigma, so55Eta,
      so55AnchorCol]
    simp only [so55FromBlocks_transpose, so55FromBlocks_mul, transpose_one, transpose_zero,
      transpose_neg, transpose_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_zero, smul_neg,
      add_zero, zero_add, zero_sub, ← sub_eq_add_neg]; rfl
  have hquad : ∀ {J : Type} (u₂ : Matrix (AntisymmPair 5) J ℝ) (u₃ : Matrix (Fin 1) J ℝ),
      (((Real.sqrt 2)⁻¹ • k - Real.sqrt g.det • (Vrowᵀ * p))ᵀ * wedgeTwoMatrix g) *
        ((Real.sqrt 2)⁻¹ • u₂ - Real.sqrt g.det • (Vrowᵀ * u₃)) +
        pᵀ * ((g.det + c) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * u₃ =
      so55DeltaCol g V (g.det * (1 + (2⁻¹ : ℝ) * so55BivectorNormSq g V)) k p u₂ u₃ +
        c • (pᵀ * u₃) := fun u₂ u₃ ↦ by
    have hVWT : pᵀ * Vrow * wedgeTwoMatrix g * u₂ = pᵀ * (so55LowerBivectorCol g V)ᵀ * u₂ := by
      rw [Matrix.mul_assoc pᵀ Vrow, hVW]
    have hWVT : kᵀ * wedgeTwoMatrix g * (Vrowᵀ * u₃) = kᵀ * so55LowerBivectorCol g V * u₃ := by
      rw [Matrix.mul_assoc _ _ (Vrowᵀ * u₃), ← Matrix.mul_assoc (wedgeTwoMatrix g), hWV,
        Matrix.mul_assoc]
    have hVVT : pᵀ * Vrow * wedgeTwoMatrix g * (Vrowᵀ * u₃) =
        ((2⁻¹ : ℝ) * so55BivectorNormSq g V) • (pᵀ * u₃) := by
      calc pᵀ * Vrow * wedgeTwoMatrix g * (Vrowᵀ * u₃)
          = pᵀ * (Vrow * (wedgeTwoMatrix g * Vrowᵀ)) * u₃ := by simp only [Matrix.mul_assoc]
        _ = ((2⁻¹ : ℝ) * so55BivectorNormSq g V) • (pᵀ * u₃) := by
            rw [hWV, hVV, so55BivectorNormSq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [so55DeltaCol, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hVWT, hWVT, hVVT]
    rw [Matrix.mul_one]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (kᵀ * wedgeTwoMatrix g * u₂) i j * hr2 +
      ((2⁻¹ : ℝ) * so55BivectorNormSq g V * (pᵀ * u₃) i j) * hs_sq
  dsimp only; rw [hcongr, hW]
  simp only [Dinv, so55FromBlocks_transpose, so55FromBlocks_mul, Matrix.mul_zero, add_zero,
    zero_add, so55Block11_fromBlocks, so55Block12_fromBlocks, so55Block13_fromBlocks]
  exact ⟨by rw [add_assoc, add_assoc]; exact congrArg (_ + ·) (hquad k p),
    by rw [add_assoc, add_assoc]; exact congrArg (_ + ·) (hquad d q),
    by rw [add_assoc, add_assoc]; exact congrArg (_ + ·) (hquad n z)⟩

section TransformTheorems

variable {g : Matrix (Fin 5) (Fin 5) ℝ} {C : Fin 5 → Fin 5 → Fin 5 → ℝ} {V : Fin 5 → Fin 5 → ℝ}
  (a : Matrix (Fin 5) (Fin 5) ℝ) (b : Matrix (Fin 5) (AntisymmPair 5) ℝ)
  (m : Matrix (Fin 5) (Fin 1) ℝ) (k : Matrix (AntisymmPair 5) (Fin 5) ℝ)
  (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (n : Matrix (AntisymmPair 5) (Fin 1) ℝ)
  (p : Matrix (Fin 1) (Fin 5) ℝ) (q : Matrix (Fin 1) (AntisymmPair 5) ℝ)
  (z : Matrix (Fin 1) (Fin 1) ℝ)

private lemma so55Zero33 :
    so55FromBlocks 0 0 0 0 0 0 0 0 ((0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
  ext (i | (i | i)) (j | (j | j)) <;> simp [so55FromBlocks]

/-- Transformed upper-left `(1, 1)` block `M'_{11} = γᵀ g⁻¹ γ + δ₁` for `so55GenMetricInvTensor`. -/
theorem so55Block11_transform_inv (hg : g.PosDef) (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (hV : ∀ i j, V j i = -V i j) :
    so55Block11 ((so55TransformMatrix a b m k d n p q z)ᵀ * so55GenMetricInvTensor g C V *
        so55TransformMatrix a b m k d n p q z) =
      (so55Anchor g C V a k p)ᵀ * g⁻¹ * so55Anchor g C V a k p + so55Delta1 g V k p := by
  have h := (so55UpperBlocks_transform_shift hg hC₁₂ hC₂₃ hV 0 a b m k d n p q z).1
  rwa [so55Zero33, add_zero, zero_smul, add_zero] at h

/-- Transformed upper-middle `(1, 2)` block `M'_{12} = γᵀ g⁻¹ σ + δ₂`. -/
theorem so55Block12_transform_inv (hg : g.PosDef) (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (hV : ∀ i j, V j i = -V i j) :
    so55Block12 ((so55TransformMatrix a b m k d n p q z)ᵀ * so55GenMetricInvTensor g C V *
        so55TransformMatrix a b m k d n p q z) =
      (so55Anchor g C V a k p)ᵀ * g⁻¹ * so55Sigma g C V b d q + so55Delta2 g V k d p q := by
  have h := (so55UpperBlocks_transform_shift hg hC₁₂ hC₂₃ hV 0 a b m k d n p q z).2.1
  rwa [so55Zero33, add_zero, zero_smul, add_zero] at h

/-- Transformed upper-right `(1, 3)` block `M'_{13} = γᵀ g⁻¹ η + δ₃`. -/
theorem so55Block13_transform_inv (hg : g.PosDef) (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (hV : ∀ i j, V j i = -V i j) :
    so55Block13 ((so55TransformMatrix a b m k d n p q z)ᵀ * so55GenMetricInvTensor g C V *
        so55TransformMatrix a b m k d n p q z) =
      (so55Anchor g C V a k p)ᵀ * g⁻¹ * so55Eta g C V m n z + so55Delta3 g V k n p z := by
  have h := (so55UpperBlocks_transform_shift hg hC₁₂ hC₂₃ hV 0 a b m k d n p q z).2.2
  rwa [so55Zero33, add_zero, zero_smul, add_zero] at h

/-- Transformed `(1, 1)`, `(1, 2)`, and `(1, 3)` blocks for `so55GenMetricInvPrinted`, matching
`so55Delta1Printed`, `so55Delta2Printed`, and `so55Delta3Printed`. -/
theorem so55UpperBlocks_transform_printed (hg : g.PosDef) (hC₁₂ : ∀ i j k, C j i k = -C i j k)
    (hC₂₃ : ∀ i j k, C i k j = -C i j k) (hV : ∀ i j, V j i = -V i j) :
    let U := so55TransformMatrix a b m k d n p q z
    let M' := Uᵀ * so55GenMetricInvPrinted g C V * U; let γ := so55Anchor g C V a k p
    so55Block11 M' = γᵀ * g⁻¹ * γ + so55Delta1Printed g C V k p ∧
    so55Block12 M' = γᵀ * g⁻¹ * so55Sigma g C V b d q + so55Delta2Printed g C V k d p q ∧
    so55Block13 M' = γᵀ * g⁻¹ * so55Eta g C V m n z + so55Delta3Printed g C V k n p z := by
  obtain ⟨h1, h2, h3⟩ := so55UpperBlocks_transform_shift hg hC₁₂ hC₂₃ hV
    ((1 - g.det) * (1 + (2⁻¹ : ℝ) * ∑ α, ∑ β, so55LowerBivector g V α β * V α β +
      (16⁻¹ : ℝ) * ∑ μ, so55RaiseVec g⁻¹ (so55Contraction C V) μ * so55Contraction C V μ))
    a b m k d n p q z
  dsimp only at h1 h2 h3 ⊢; rw [so55GenMetricInvPrinted_eq_add_diff, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> {
    ext i j; simp only [so55Delta1, so55Delta2, so55Delta3, so55Delta1Printed, so55Delta2Printed,
      so55Delta3Printed, so55DeltaCol, so55BivectorNormSq, so55OneFormNormSq, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring }

end TransformTheorems

/-- Factorized U-dual inverse metric identity and inverse metric recovery for invertible `γ`. -/
theorem so55DualMetricInv_factorized_and_recovery {g γ δ₁ : Matrix (Fin 5) (Fin 5) ℝ}
    (hγ : IsUnit γ.det) :
    γᵀ * g⁻¹ * γ + δ₁ = γᵀ * (g⁻¹ + γᵀ⁻¹ * δ₁ * γ⁻¹) * γ ∧
      g⁻¹ = γᵀ⁻¹ * ((γᵀ * g⁻¹ * γ + δ₁) - δ₁) * γ⁻¹ := by
  have hγt : IsUnit γᵀ.det := by rwa [det_transpose]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.add_mul]; simp only [← Matrix.mul_assoc]
    rw [mul_nonsing_inv γᵀ hγt, Matrix.one_mul, Matrix.mul_assoc _ γ⁻¹, nonsing_inv_mul γ hγ,
      Matrix.mul_one]
  · rw [add_sub_cancel_right]; simp only [← Matrix.mul_assoc]
    rw [nonsing_inv_mul γᵀ hγt, Matrix.one_mul, Matrix.mul_assoc _ γ, mul_nonsing_inv γ hγ,
      Matrix.mul_one]

/-- Reconstructed dual 3-form matrix `CDual = -√2 (γᵀ g⁻¹ σ + δ₂)ᵀ gDual` from `(1, 2)` block. -/
def so55RedefinedThreeFormMat (gInv gDual γ : Matrix (Fin 5) (Fin 5) ℝ)
    (σ δ₂ : Matrix (Fin 5) (AntisymmPair 5) ℝ) : Matrix (AntisymmPair 5) (Fin 5) ℝ :=
  (-Real.sqrt 2) • ((γᵀ * gInv * σ + δ₂)ᵀ * gDual)

/-- Reconstructed dual contravariant tri-vector matrix from `(1, 2)` block and `wedgeTwoMatrix`. -/
def so55DualTrivectorMat (gInv gDualInv γ : Matrix (Fin 5) (Fin 5) ℝ)
    (σ δ₂ : Matrix (Fin 5) (AntisymmPair 5) ℝ) : Matrix (Fin 5) (AntisymmPair 5) ℝ :=
  (-Real.sqrt 2) • ((γᵀ * gInv * σ + δ₂) * wedgeTwoMatrix gDualInv)

/-- Full 3-index dual contravariant tri-vector `Ω^{στκ}` raised by `gDualInv`. -/
def so55DualTrivector (gDualInv : Matrix (Fin 5) (Fin 5) ℝ) (CDual : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (σ τ κ : Fin 5) : ℝ :=
  ∑ μ : Fin 5, ∑ ν : Fin 5, ∑ ρ : Fin 5, gDualInv σ μ * gDualInv τ ν * gDualInv κ ρ * CDual μ ν ρ

/-- Reconstructed dual 1-form column `XDual = (4 / √(det gDual)) gDual (γᵀ g⁻¹ η + δ₃)`. -/
def so55RedefinedOneFormCol (gInv gDual γ : Matrix (Fin 5) (Fin 5) ℝ)
    (η δ₃ : Matrix (Fin 5) (Fin 1) ℝ) : Matrix (Fin 5) (Fin 1) ℝ :=
  (4 * (Real.sqrt gDual.det)⁻¹) • (gDual * (γᵀ * gInv * η + δ₃))

/-- Contravariant U-dual 1-vector column `XDualVec = gDualInv * XDual`. -/
def so55DualVectorCol (gDualInv : Matrix (Fin 5) (Fin 5) ℝ) (XDual : Matrix (Fin 5) (Fin 1) ℝ) :
    Matrix (Fin 5) (Fin 1) ℝ := gDualInv * XDual

/-- Five-dimensional covariant Levi-Civita dual bivector `VDual_{νρ}` of a dual tri-vector `Ω`. -/
def so55DualCovBivector (gDual : Matrix (Fin 5) (Fin 5) ℝ) (Ω : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (ν ρ : Fin 5) : ℝ :=
  (6⁻¹ : ℝ) * Real.sqrt gDual.det *
    ∑ α : Fin 5, ∑ β : Fin 5, ∑ γ : Fin 5, leviCivita ![ν, ρ, α, β, γ] * Ω α β γ

/-- Skew-symmetry `VDual_{ρν} = -VDual_{νρ}` of `so55DualCovBivector`. -/
theorem so55DualCovBivector_swap (gDual : Matrix (Fin 5) (Fin 5) ℝ)
    (Ω : Fin 5 → Fin 5 → Fin 5 → ℝ) (ν ρ : Fin 5) :
    so55DualCovBivector gDual Ω ρ ν = -so55DualCovBivector gDual Ω ν ρ := by
  simp only [so55DualCovBivector, leviCivita_five_contract_swap Ω ν ρ, mul_neg]

/-- Dualized contravariant 1-vector `XDual^μ = Ω^{μνρ} VDual_{νρ}`. -/
def so55DualCovOneVector (gDual : Matrix (Fin 5) (Fin 5) ℝ) (Ω : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (μ : Fin 5) : ℝ := so55Contraction Ω (so55DualCovBivector gDual Ω) μ

/-- Consistency of `so55RedefinedThreeFormMat`, `so55DualTrivectorMat`, `so55RedefinedOneFormCol`,
and `so55DualVectorCol` with the `(1, 2)` and `(1, 3)` transformed inverse-metric blocks. -/
theorem so55RedefinedFields_spec {gInv gDual γ : Matrix (Fin 5) (Fin 5) ℝ} (hgDual : gDual.PosDef)
    (σ δ₂ : Matrix (Fin 5) (AntisymmPair 5) ℝ) (η δ₃ : Matrix (Fin 5) (Fin 1) ℝ) :
    (-(Real.sqrt 2)⁻¹) • (gDual⁻¹ * (so55RedefinedThreeFormMat gInv gDual γ σ δ₂)ᵀ) =
        γᵀ * gInv * σ + δ₂ ∧
      gDual⁻¹ * (so55RedefinedThreeFormMat gInv gDual γ σ δ₂)ᵀ * wedgeTwoMatrix gDual⁻¹ =
        so55DualTrivectorMat gInv gDual⁻¹ γ σ δ₂ ∧
      ((4⁻¹ : ℝ) * Real.sqrt gDual.det) • (gDual⁻¹ * so55RedefinedOneFormCol gInv gDual γ η δ₃) =
        γᵀ * gInv * η + δ₃ ∧
      so55DualVectorCol gDual⁻¹ (so55RedefinedOneFormCol gInv gDual γ η δ₃) =
        (4 * (Real.sqrt gDual.det)⁻¹) • (γᵀ * gInv * η + δ₃) := by
  have hgU : IsUnit gDual.det := isUnit_iff_ne_zero.mpr hgDual.det_pos.ne'
  have hr2 : -(Real.sqrt 2)⁻¹ * -Real.sqrt 2 = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have hs : (4⁻¹ : ℝ) * Real.sqrt gDual.det * (4 * (Real.sqrt gDual.det)⁻¹) = 1 := by
    field_simp [(Real.sqrt_pos.mpr hgDual.det_pos).ne']
  have hC : gDual⁻¹ * (so55RedefinedThreeFormMat gInv gDual γ σ δ₂)ᵀ =
      (-Real.sqrt 2) • (γᵀ * gInv * σ + δ₂) := by
    rw [so55RedefinedThreeFormMat, transpose_smul, transpose_mul, transpose_transpose,
      (isSymm_of_posDef hgDual).eq, Matrix.mul_smul, ← Matrix.mul_assoc, nonsing_inv_mul gDual hgU,
      Matrix.one_mul]
  refine ⟨by rw [hC, smul_smul, hr2, one_smul], by rw [hC, Matrix.smul_mul, so55DualTrivectorMat],
    ?_, ?_⟩
  · rw [so55RedefinedOneFormCol, Matrix.mul_smul, ← Matrix.mul_assoc, nonsing_inv_mul gDual hgU,
      Matrix.one_mul, smul_smul, hs, one_smul]
  · rw [so55DualVectorCol, so55RedefinedOneFormCol, Matrix.mul_smul, ← Matrix.mul_assoc,
      nonsing_inv_mul gDual hgU, Matrix.one_mul]

/-! ### 4. Weak-Constraint Non-Geometric U-Dual Frames -/

/-- Under the weak constraint (`b = m = k = n = p = q = 0`), `δ₁ = δ₂ = δ₃ = 0` and `γ = a`. -/
theorem so55WeakConstraint_anchor_and_deltas (g : Matrix (Fin 5) (Fin 5) ℝ)
    (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (V : Fin 5 → Fin 5 → ℝ) (a : Matrix (Fin 5) (Fin 5) ℝ)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (z : Matrix (Fin 1) (Fin 1) ℝ) :
    so55Anchor g C V a 0 0 = a ∧
      so55Delta1 g V 0 0 = 0 ∧ so55Delta2 g V 0 d 0 0 = 0 ∧ so55Delta3 g V 0 0 0 z = 0 := by
  simp [so55Anchor, so55AnchorCol, so55Delta1, so55Delta2, so55Delta3, so55DeltaCol]

/-- Weak-constraint U-dual field redefinitions: `gDual = a⁻¹ * g * (aᵀ)⁻¹` is positive definite
with `gDual⁻¹ = aᵀ * g⁻¹ * a`, and the dual tri-vector and 1-vector match the anchor mapping. -/
theorem so55WeakConstraint_fieldRedefinitions {g a : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    (ha : IsUnit a.det) {C : Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hC₁₂ : ∀ i j k, C j i k = -C i j k) (hC₂₃ : ∀ i j k, C i k j = -C i j k)
    {V : Fin 5 → Fin 5 → ℝ} (hV : ∀ i j, V j i = -V i j)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) (z : Matrix (Fin 1) (Fin 1) ℝ) :
    let gDual := a⁻¹ * g * aᵀ⁻¹
    gDual.PosDef ∧
      so55Block11 ((so55TransformMatrix a 0 0 0 d 0 0 0 z)ᵀ * so55GenMetricInvTensor g C V *
          so55TransformMatrix a 0 0 0 d 0 0 0 z) = gDual⁻¹ ∧
      so55DualTrivectorMat g⁻¹ gDual⁻¹ (so55Anchor g C V a 0 0) (so55Sigma g C V 0 d 0)
          (so55Delta2 g V 0 d 0 0) =
        aᵀ * g⁻¹ * (so55ThreeFormMat C)ᵀ * d * wedgeTwoMatrix gDual⁻¹ ∧
      so55DualVectorCol gDual⁻¹ (so55RedefinedOneFormCol g⁻¹ gDual (so55Anchor g C V a 0 0)
          (so55Eta g C V 0 0 z) (so55Delta3 g V 0 0 0 z)) =
        (Real.sqrt g.det * (Real.sqrt gDual.det)⁻¹) •
          (aᵀ * g⁻¹ * (so55OneFormRow (so55Contraction C V))ᵀ * z) := by
  let gDual := a⁻¹ * g * aᵀ⁻¹
  have hat : IsUnit aᵀ.det := by rwa [det_transpose]
  have hat_inv : aᵀ⁻¹ = a⁻¹ᵀ := Matrix.inv_eq_right_inv
    (by rw [← transpose_mul, nonsing_inv_mul a ha, transpose_one])
  have hgDual_pos : gDual.PosDef := by
    have haInvU : IsUnit a⁻¹ᵀ.det := isUnit_iff_exists_inv.mpr
      ⟨a.det, by rw [det_transpose, ← det_mul, nonsing_inv_mul a ha, det_one]⟩
    rw [show gDual = (a⁻¹ᵀ)ᵀ * g * a⁻¹ᵀ by rw [transpose_transpose]; dsimp [gDual]; rw [hat_inv]]
    exact posDef_transpose_mul_mul hg haInvU
  have hgDual_inv : gDual⁻¹ = aᵀ * g⁻¹ * a := Matrix.inv_eq_right_inv (by
    have hgu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
    calc gDual * (aᵀ * g⁻¹ * a)
        = a⁻¹ * g * (aᵀ⁻¹ * aᵀ) * g⁻¹ * a := by dsimp [gDual]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul aᵀ hat, Matrix.mul_one, Matrix.mul_assoc a⁻¹ g g⁻¹,
          mul_nonsing_inv g hgu, Matrix.mul_one, nonsing_inv_mul a ha])
  obtain ⟨hγ, hd1, hd2, hd3⟩ := so55WeakConstraint_anchor_and_deltas g C V a d z
  refine ⟨hgDual_pos, by rw [so55Block11_transform_inv a 0 0 0 d 0 0 0 z hg hC₁₂ hC₂₃ hV, hγ, hd1,
    add_zero, hgDual_inv], ?_, ?_⟩
  · have hr2 : -Real.sqrt 2 * -(Real.sqrt 2)⁻¹ = 1 := by
      rw [neg_mul_neg, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hγ, hd2, so55DualTrivectorMat, so55Sigma, so55AnchorCol]
    simp only [add_zero, Matrix.mul_zero, smul_zero, zero_sub, Matrix.mul_smul,
      Matrix.smul_mul, ← neg_smul, smul_smul, hr2, one_smul, Matrix.mul_assoc]
  · rw [(so55RedefinedFields_spec (gInv := g⁻¹) hgDual_pos (so55Sigma g C V 0 d 0) 0
      (so55Eta g C V 0 0 z) (so55Delta3 g V 0 0 0 z)).2.2.2, hγ, hd3, add_zero, so55Eta,
      so55AnchorCol]; dsimp only [gDual]
    simp only [Matrix.mul_zero, smul_zero, sub_zero, zero_add, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]; congr 1; ring

/-- Diagonal specialization `a = 1, z = 1` with `10 × 10` pair operator `d`: `det U = det d`,
`gDual = g`, and `XDualVec = g⁻¹ Xᵀ`. -/
theorem so55WeakConstraint_identityAnchor {g : Matrix (Fin 5) (Fin 5) ℝ} (hg : g.PosDef)
    (C : Fin 5 → Fin 5 → Fin 5 → ℝ) (V : Fin 5 → Fin 5 → ℝ)
    (d : Matrix (AntisymmPair 5) (AntisymmPair 5) ℝ) :
    (so55TransformMatrix 1 0 0 0 d 0 0 0 1).det = d.det ∧
      (1 : Matrix (Fin 5) (Fin 5) ℝ)⁻¹ * g * (1 : Matrix (Fin 5) (Fin 5) ℝ)ᵀ⁻¹ = g ∧
      so55DualVectorCol g⁻¹ (so55RedefinedOneFormCol g⁻¹ g (so55Anchor g C V 1 0 0)
          (so55Eta g C V 0 0 1) (so55Delta3 g V 0 0 0 1)) =
        g⁻¹ * (so55OneFormRow (so55Contraction C V))ᵀ := by
  refine ⟨by rw [so55TransformMatrix, det_so55FromBlocks_lower, det_one, det_one, one_mul, mul_one],
    by simp, ?_⟩
  rw [(so55RedefinedFields_spec (gInv := g⁻¹) hg (so55Sigma g C V 0 d 0) 0
    (so55Eta g C V 0 0 1) (so55Delta3 g V 0 0 0 1)).2.2.2]
  simp only [so55Anchor, so55Eta, so55AnchorCol, so55Delta3, so55DeltaCol, Matrix.mul_zero,
    Matrix.zero_mul, sub_zero, zero_add, add_zero, transpose_zero, smul_zero, transpose_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, smul_smul]
  rw [show 4 * (Real.sqrt g.det)⁻¹ * (4⁻¹ * Real.sqrt g.det) = 1 by
    field_simp [(Real.sqrt_pos.mpr hg.det_pos).ne'], one_smul]

/-- Explicit 9-block `16 × 16` U-dual generalized metric `M^{MN}` on `T*M ⊕ Λ² TM ⊕ Λ⁵ TM`. -/
def so55DualGenMetric (gDual : Matrix (Fin 5) (Fin 5) ℝ) (Ω : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (VDual : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  so55GenMetricBlocks gDual gDual gDual.det Ω VDual

/-- Tensor-normalized `16 × 16` U-dual generalized metric carrying `1 / √2` factors. -/
def so55DualGenMetricTensor (gDual : Matrix (Fin 5) (Fin 5) ℝ) (Ω : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (VDual : Fin 5 → Fin 5 → ℝ) : Matrix SO55Index SO55Index ℝ :=
  so55Scale * so55DualGenMetric gDual Ω VDual * so55Scale

/-- Symmetry and positive definiteness of `so55DualGenMetric` and `so55DualGenMetricTensor`. -/
theorem posDef_so55DualGenMetric {gDual : Matrix (Fin 5) (Fin 5) ℝ} (hgDual : gDual.PosDef)
    {Ω : Fin 5 → Fin 5 → Fin 5 → ℝ} (hΩ₁₂ : ∀ i j k, Ω j i k = -Ω i j k)
    (hΩ₂₃ : ∀ i j k, Ω i k j = -Ω i j k) (VDual : Fin 5 → Fin 5 → ℝ) :
    (so55DualGenMetric gDual Ω VDual).IsSymm ∧ (so55DualGenMetric gDual Ω VDual).PosDef ∧
      (so55DualGenMetricTensor gDual Ω VDual).IsSymm ∧
      (so55DualGenMetricTensor gDual Ω VDual).PosDef := by
  have hpos : (so55DualGenMetric gDual Ω VDual).PosDef := by
    rw [so55DualGenMetric,
      so55Twist_congruence_blocks hgDual.det_pos (isSymm_of_posDef hgDual) hΩ₁₂ hΩ₂₃ VDual]
    exact posDef_transpose_mul_mul (posDef_so55DiagBlocks hgDual.det_pos hgDual hgDual)
      (by rw [det_so55Twist]; exact isUnit_one)
  have hposT : (so55DualGenMetricTensor gDual Ω VDual).PosDef := by
    rw [so55DualGenMetricTensor]; nth_rw 1 [← so55Scale_transpose]
    exact posDef_transpose_mul_mul hpos isUnit_det_so55Scale
  exact ⟨isSymm_of_posDef hpos, hpos, isSymm_of_posDef hposT, hposT⟩

end Papers.arxiv_2211_08286

end
