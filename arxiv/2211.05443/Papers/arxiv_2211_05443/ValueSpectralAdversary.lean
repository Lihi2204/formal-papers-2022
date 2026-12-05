module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Foundations.Quantum.Measurement.Restrict

/-!
# Negative-weight spectral adversary bound for quantum value-query algorithms

This module generalizes the negative-weight quantum adversary bound of Høyer–Lee–Špalek
([HoyerLeeSpalek2007], Theorem 2; Eqs. (34)–(35) of Section 3.4 in `arXiv:2211.05443`) from the
Boolean phase-oracle model (`Cslib.Quantum.run`) to the general non-Boolean quantum value-query
model (`Cslib.Quantum.ValueState`, `Cslib.Quantum.valueOracle`, `Cslib.Quantum.runValue`) over an
arbitrary finite query index type `ι`, finite input alphabet `α`, finite value register `V`, and
finite workspace `W`, for any unitary oracle family
`step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V)`.

## Main definitions

* `Papers.arxiv_2211_05443.valueDiffMatrix`: coordinate-disagreement matrix `Δᵢ[x, y] = 1` iff
  `x i ≠ y i` on `(ι → α) × (ι → α)`.
* `Papers.arxiv_2211_05443.valueMaxDiffNorm`: `max_{i : ι} ‖Γ ∘ Δᵢ‖`.
* `Papers.arxiv_2211_05443.IsValueAdversaryMatrix`: support predicate for a partial function
  `(P, f)` on `ι → α`.
* `Papers.arxiv_2211_05443.valueGeneralAdversary`: `ADV±(P, f)` matching Eq. (35).
* `Papers.arxiv_2211_05443.bipartiteAdversaryMatrix`: symmetric dilation of a bipartite matrix
  `B : Matrix X Y ℝ` on disjoint input subsets `X, Y ⊆ (ι → α)`.

## Main results

* `Papers.arxiv_2211_05443.one_sub_mul_opNorm_le_general_value_boolean`:
  `(1 - 2√(ε(1-ε))) ‖Γ‖ ≤ 2 T · valueMaxDiffNorm Γ` for Boolean functions on `ι → α`.
* `Papers.arxiv_2211_05443.one_sub_mul_valueGeneralAdversary_le_boolean`:
  `(1 - 2√(ε(1-ε))) · ADV±(P, f) ≤ 2 T` (Eq. (34)).
* `Papers.arxiv_2211_05443.valueGeneralAdversary_le_two_mul_exact`:
  exact (`ε = 0`) corollary `ADV±(P, f) ≤ 2 T`.
* `Papers.arxiv_2211_05443.one_sub_mul_valueGeneralAdversary_le`:
  multi-outcome version `(1 - 2√(ε(1-ε)) - ε) · ADV±(P, f) ≤ 2 T`.
* `Papers.arxiv_2211_05443.bipartiteAdversary_ratio_le_valueGeneralAdversary`:
  evaluating `ADV±` directly from rectangular `f⁻¹(1) × f⁻¹(0)` matrices (matching Eq. (35)).

## References

* P. Høyer, T. Lee, R. Špalek, *Negative weights make adversaries stronger*, STOC 2007, Theorem 2.
* G. Li, L. Li, *Optimal exact quantum algorithm for the promised element distinctness problem*,
  Section 3.4, Eqs. (34)–(35), `arXiv:2211.05443`.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Function Matrix Cslib.Quantum
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

section Helpers

private theorem sum_sq_mul_coord_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (u : EuclideanSpace ℝ κ) (φ : κ → EuclideanSpace ℂ ι) :
    ∑ p : ι × Bool, ∑ x,
        (u.ofLp x * if p.2 then ((φ x).ofLp p.1).im else ((φ x).ofLp p.1).re) ^ 2 =
      ∑ x, (u.ofLp x * ‖φ x‖) ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]
  exact sum_congr rfl fun k _ ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fintype.sum_bool,
      Bool.false_eq_true, ↓reduceIte]
    ring

private theorem abs_sum_mul_re_inner_le {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (M : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) (φ ψ : κ → EuclideanSpace ℂ ι) :
    |∑ x, ∑ y, M x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
        √(∑ x, (u.ofLp x * ‖φ x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖ψ y‖) ^ 2) := by
  let coord (χ : κ → EuclideanSpace ℂ ι) (x : κ) (p : ι × Bool) : ℝ :=
    if p.2 then ((χ x).ofLp p.1).im else ((χ x).ofLp p.1).re
  have hre (x y : κ) : RCLike.re (inner ℂ (φ x) (ψ y)) =
      ∑ p : ι × Bool, coord φ x p * coord ψ y p := by
    rw [PiLp.inner_apply, map_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ ↦ by
      simp only [RCLike.inner_apply', RCLike.re_to_complex, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, coord]
      ring
  have hrewrite :
      (∑ x, ∑ y, M x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (ψ y))) =
      ∑ p : ι × Bool, ∑ x, ∑ y,
        (u.ofLp x * coord φ x p) * M x y * (v.ofLp y * coord ψ y p) := by
    simp only [hre, mul_sum]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hrewrite, Matrix.l2_opNorm_toEuclideanCLM]
  calc |∑ p : ι × Bool, ∑ x, ∑ y,
        (u.ofLp x * coord φ x p) * M x y * (v.ofLp y * coord ψ y p)|
      ≤ ∑ p : ι × Bool, ‖M‖ * √(∑ x, (u.ofLp x * coord φ x p) ^ 2) *
          √(∑ y, (v.ofLp y * coord ψ y p) ^ 2) :=
          (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun p _ ↦ Matrix.abs_sum_mul_le_l2_opNorm M _ _)
    _ = ‖M‖ * ∑ p : ι × Bool,
          √(∑ x, (u.ofLp x * coord φ x p) ^ 2) * √(∑ y, (v.ofLp y * coord ψ y p) ^ 2) := by
          simp only [mul_assoc, ← mul_sum]
    _ ≤ ‖M‖ * (√(∑ p : ι × Bool, ∑ x, (u.ofLp x * coord φ x p) ^ 2) *
          √(∑ p : ι × Bool, ∑ y, (v.ofLp y * coord ψ y p) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ
            (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
            (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) (norm_nonneg _)
    _ = ‖M‖ * √(∑ x, (u.ofLp x * ‖φ x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖ψ y‖) ^ 2) := by
          rw [sum_sq_mul_coord_eq u φ, sum_sq_mul_coord_eq v ψ, mul_assoc]

private theorem mul_add_mul_le_two_mul_sqrt {a b p q ε : ℝ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpε : p ≤ ε) (hqε : q ≤ ε) (hε : 2 * ε ≤ 1)
    (hap : a ^ 2 + p ≤ 1) (hbq : b ^ 2 + q ≤ 1) :
    a * √q + √p * b ≤ 2 * √(ε * (1 - ε)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have h1q : 0 ≤ 1 - q := by linarith
  have hε1 : 0 ≤ 1 - ε := by linarith
  have hε0 : 0 ≤ ε := hp0.trans hpε
  have hsum : a * √q + √p * b ≤ √((1 - p) * q) + √(p * (1 - q)) := by
    rw [Real.sqrt_mul h1p, Real.sqrt_mul hp0]
    gcongr <;> exact Real.le_sqrt_of_sq_le (by linarith)
  have hquad {x : ℝ} (hx0 : 0 ≤ x) (hxε : x ≤ ε) : x * (1 - x) ≤ ε * (1 - ε) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxε) (by linarith : 0 ≤ 1 - ε - x)]
  have hprod : √((1 - p) * q) * √(p * (1 - q)) ≤ ε * (1 - ε) := by
    rw [← Real.sqrt_mul (mul_nonneg h1p hq0)]
    exact (Real.sqrt_le_sqrt <|
      (mul_le_mul (hquad hp0 hpε) (hquad hq0 hqε) (mul_nonneg hq0 h1q)
        (mul_nonneg hε0 hε1)).trans_eq' (by ring)).trans_eq
      (Real.sqrt_mul_self (mul_nonneg hε0 hε1))
  have hlin : (1 - p) * q + p * (1 - q) ≤ 2 * (ε * (1 - ε)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpε) (by linarith : 0 ≤ 1 - 2 * q),
      mul_nonneg (sub_nonneg.2 hqε) (by linarith : 0 ≤ 1 - 2 * ε)]
  have hsq : (√((1 - p) * q) + √(p * (1 - q))) ^ 2 ≤ (2 * √(ε * (1 - ε))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg h1p hq0), Real.sq_sqrt (mul_nonneg hp0 h1q),
      mul_pow, Real.sq_sqrt (mul_nonneg hε0 hε1)]
    linarith
  exact hsum.trans ((sq_le_sq₀ (by positivity) (by positivity)).1 hsq)

end Helpers

section Definitions

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Coordinate-disagreement matrix `Δᵢ` on `ι → α`: entry `(x, y)` is `1` if `x i ≠ y i` and `0`
otherwise. -/
@[expose] def valueDiffMatrix (i : ι) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y ↦ if x i ≠ y i then 1 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
/-- Coordinate evaluation of `valueDiffMatrix`. -/
@[simp] theorem valueDiffMatrix_apply (i : ι) (x y : ι → α) :
    valueDiffMatrix i x y = if x i ≠ y i then 1 else 0 :=
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
/-- `valueDiffMatrix i` is symmetric. -/
theorem valueDiffMatrix_transpose (i : ι) : (valueDiffMatrix (α := α) i)ᵀ = valueDiffMatrix i := by
  ext x y
  simp [ne_comm]

/-- Maximum coordinate-masked operator norm `max_{i : ι} ‖Γ ∘ Δᵢ‖`. -/
noncomputable def valueMaxDiffNorm (Γ : Matrix (ι → α) (ι → α) ℝ) : ℝ :=
  (((univ : Finset ι).sup fun i ↦
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (valueDiffMatrix i))‖₊ : NNReal) : ℝ)

theorem valueMaxDiffNorm_nonneg (Γ : Matrix (ι → α) (ι → α) ℝ) : 0 ≤ valueMaxDiffNorm Γ :=
  NNReal.coe_nonneg _

theorem norm_toEuclideanCLM_hadamard_le_valueMaxDiffNorm
    (Γ : Matrix (ι → α) (ι → α) ℝ) (i : ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (valueDiffMatrix i))‖ ≤ valueMaxDiffNorm Γ :=
  NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j ↦
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (valueDiffMatrix j))‖₊) (mem_univ i))

theorem valueMaxDiffNorm_le_iff {Γ : Matrix (ι → α) (ι → α) ℝ} {K : ℝ} (hK : 0 ≤ K) :
    valueMaxDiffNorm Γ ≤ K ↔
      ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (valueDiffMatrix i))‖ ≤ K := by
  refine ⟨fun h i ↦ (norm_toEuclideanCLM_hadamard_le_valueMaxDiffNorm Γ i).trans h, fun h ↦ ?_⟩
  rw [valueMaxDiffNorm, ← Real.coe_toNNReal K hK, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun i _ ↦ (Real.le_toNNReal_iff_coe_le hK).2 (h i)

/-- Support condition for an adversary matrix of a partial function `(P, f)` on `ι → α`: every
nonzero entry `(x, y)` connects valid inputs with distinct outputs. -/
@[expose] def IsValueAdversaryMatrix {β : Type*} (P : (ι → α) → Prop) (f : (ι → α) → β)
    (Γ : Matrix (ι → α) (ι → α) ℝ) : Prop :=
  ∀ x y, Γ x y ≠ 0 → P x ∧ P y ∧ f x ≠ f y

private theorem abs_le_valueMaxDiffNorm {β : Type*} {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsValueAdversaryMatrix P f Γ) (x y : ι → α) :
    |Γ x y| ≤ valueMaxDiffNorm Γ := by
  by_cases hxy0 : Γ x y = 0
  · simp only [hxy0, abs_zero, valueMaxDiffNorm_nonneg Γ]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h ↦ (hΓ x y hxy0).2.2 (congrArg f h)
  simpa only [Matrix.hadamard_apply, valueDiffMatrix_apply, hi, ne_eq, not_false_eq_true,
    ↓reduceIte, mul_one] using
    (Matrix.abs_entry_le_norm_toEuclideanCLM (Γ.hadamard (valueDiffMatrix i)) x y).trans
      (norm_toEuclideanCLM_hadamard_le_valueMaxDiffNorm Γ i)

theorem eq_zero_of_valueMaxDiffNorm_eq_zero {β : Type*} {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsValueAdversaryMatrix P f Γ)
    (h0 : valueMaxDiffNorm Γ = 0) : Γ = 0 :=
  Matrix.ext fun x y ↦ abs_nonpos_iff.1 ((abs_le_valueMaxDiffNorm hΓ x y).trans_eq h0)

/-- **Negative-weight adversary bound `ADV±(P, f)`** for non-Boolean input functions `ι → α`
(Eq. (35) of Section 3.4 in `arXiv:2211.05443`; [HoyerLeeSpalek2007], Definition 2). -/
noncomputable def valueGeneralAdversary {β : Type*} (P : (ι → α) → Prop) (f : (ι → α) → β) : ℝ :=
  sSup {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
    Γ.IsSymm ∧ IsValueAdversaryMatrix P f Γ ∧
      r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / valueMaxDiffNorm Γ}

private theorem norm_div_valueMaxDiffNorm_le_card {β : Type*} {P : (ι → α) → Prop}
    {f : (ι → α) → β} {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsValueAdversaryMatrix P f Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / valueMaxDiffNorm Γ ≤ (Fintype.card (ι → α) : ℝ) := by
  rcases (valueMaxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
  · simp only [← h0, div_zero, Nat.cast_nonneg]
  have hsum (g : (ι → α) → ℝ) (hg : ∀ z, g z ≤ valueMaxDiffNorm Γ) :
      ∑ z, g z ≤ (Fintype.card (ι → α) : ℝ) * valueMaxDiffNorm Γ :=
    (sum_le_sum fun z _ ↦ hg z).trans_eq (by simp only [sum_const, card_univ, nsmul_eq_mul])
  refine (div_le_iff₀ hpos).2 ((Matrix.opNorm_toEuclideanCLM_le_sqrt Γ (by positivity)
    (by positivity) (fun x ↦ hsum _ (abs_le_valueMaxDiffNorm hΓ x))
    fun y ↦ hsum _ (abs_le_valueMaxDiffNorm hΓ · y)).trans_eq (Real.sqrt_mul_self (by positivity)))

theorem bddAbove_valueGeneralAdversary {β : Type*} (P : (ι → α) → Prop) (f : (ι → α) → β) :
    BddAbove {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
      Γ.IsSymm ∧ IsValueAdversaryMatrix P f Γ ∧
        r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / valueMaxDiffNorm Γ} :=
  ⟨Fintype.card (ι → α), fun _ ⟨_, _, hΓ, h⟩ ↦ h ▸ norm_div_valueMaxDiffNorm_le_card hΓ⟩

theorem valueGeneralAdversary_nonneg {β : Type*} (P : (ι → α) → Prop) (f : (ι → α) → β) :
    0 ≤ valueGeneralAdversary P f :=
  Real.sSup_nonneg fun _ ⟨Γ, _, _, h⟩ ↦
    h ▸ div_nonneg (norm_nonneg _) (valueMaxDiffNorm_nonneg Γ)

theorem le_valueGeneralAdversary {β : Type*} {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hΓ : IsValueAdversaryMatrix P f Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / valueMaxDiffNorm Γ ≤ valueGeneralAdversary P f :=
  le_csSup (bddAbove_valueGeneralAdversary P f) ⟨Γ, hsym, hΓ, rfl⟩

theorem valueGeneralAdversary_le_iff {β : Type*} {P : (ι → α) → Prop} {f : (ι → α) → β}
    {K : ℝ} (hK : 0 ≤ K) :
    valueGeneralAdversary P f ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → IsValueAdversaryMatrix P f Γ →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * valueMaxDiffNorm Γ := by
  constructor
  · intro hle Γ hsym hΓ
    rcases (valueMaxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
    · rw [← h0, mul_zero, eq_zero_of_valueMaxDiffNorm_eq_zero hΓ h0.symm, map_zero, norm_zero]
    · exact (div_le_iff₀ hm).1 ((le_valueGeneralAdversary hsym hΓ).trans hle)
  · intro h
    refine Real.sSup_le (fun _ ⟨Γ, hsym, hΓ, hr⟩ ↦ ?_) hK
    rw [hr]
    rcases (valueMaxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
    · simp only [← h0, div_zero, hK]
    · exact (div_le_iff₀ hm).2 (h Γ hsym hΓ)

end Definitions

section ProgressCore

variable {ι α V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype V] [Fintype W]

/-- Bilinear adversary progress measure for value-query algorithms. -/
private noncomputable def valueAdvForm (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (φ : (ι → α) → ValueState ι V W) : ℝ :=
  ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (φ x) (φ y))

private theorem valueAdvForm_step_eq (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α))
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) (ψ₀ : ValueState ι V W) (t : ℕ) :
    valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x t) -
        valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x (t + 1)) =
      (∑ i : ι, ∑ x, ∑ y, (Γ.hadamard (valueDiffMatrix i)) x y * u.ofLp x * v.ofLp y *
          RCLike.re (inner ℂ (querySlice i (runValue step U ψ₀ x t))
            (querySlice i (runValue step U ψ₀ y t)))) -
      (∑ i : ι, ∑ x, ∑ y, (Γ.hadamard (valueDiffMatrix i)) x y * u.ofLp x * v.ofLp y *
          RCLike.re (inner ℂ (querySlice i (valueOracle step x (runValue step U ψ₀ x t)))
            (querySlice i (valueOracle step y (runValue step U ψ₀ y t))))) := by
  have hdiff (x y : ι → α) :
      RCLike.re (inner ℂ (runValue step U ψ₀ x t) (runValue step U ψ₀ y t)) -
        RCLike.re (inner ℂ (runValue step U ψ₀ x (t + 1)) (runValue step U ψ₀ y (t + 1))) =
      ∑ i : ι, valueDiffMatrix i x y *
        (RCLike.re (inner ℂ (querySlice i (runValue step U ψ₀ x t))
            (querySlice i (runValue step U ψ₀ y t))) -
         RCLike.re (inner ℂ (querySlice i (valueOracle step x (runValue step U ψ₀ x t)))
            (querySlice i (valueOracle step y (runValue step U ψ₀ y t))))) := by
    dsimp only [runValue]
    rw [(U (t + 1)).inner_map_map, inner_eq_sum_inner_querySlice, inner_eq_sum_inner_querySlice,
      map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [valueDiffMatrix_apply, ne_eq]
    by_cases hxy : x i = y i
    · simp only [hxy, not_true_eq_false, ↓reduceIte, zero_mul,
        inner_querySlice_valueOracle_of_eq step hxy, sub_self]
    · simp only [hxy, not_false_eq_true, ↓reduceIte, one_mul]
  simp only [valueAdvForm, ← sum_sub_distrib]
  simp_rw [← mul_sub, hdiff, mul_sum, mul_sub]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [sum_sub_distrib]
  congr 1 <;>
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      rw [Matrix.hadamard_apply]; ring

private theorem valueAdvForm_step_sub_le (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (t : ℕ) :
    |valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x t) -
        valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x (t + 1))| ≤
      2 * valueMaxDiffNorm Γ := by
  have hbound (φ ψ : (ι → α) → ValueState ι V W)
      (hφ : ∀ x, ‖φ x‖ = 1) (hψ : ∀ y, ‖ψ y‖ = 1) :
      |∑ i : ι, ∑ x, ∑ y, (Γ.hadamard (valueDiffMatrix i)) x y * u.ofLp x * v.ofLp y *
          RCLike.re (inner ℂ (querySlice i (φ x)) (querySlice i (ψ y)))| ≤
        valueMaxDiffNorm Γ := by
    have hslice (w : EuclideanSpace ℝ (ι → α)) (hw : ‖w‖ ≤ 1) (χ : (ι → α) → ValueState ι V W)
        (hχ : ∀ x, ‖χ x‖ = 1) :
        ∑ i : ι, ∑ x, (w.ofLp x * ‖querySlice i (χ x)‖) ^ 2 ≤ 1 := by
      rw [sum_comm]
      calc ∑ x, ∑ i : ι, (w.ofLp x * ‖querySlice i (χ x)‖) ^ 2
          = ∑ x, w.ofLp x ^ 2 * ∑ i : ι, ‖querySlice i (χ x)‖ ^ 2 :=
              sum_congr rfl fun x _ ↦ by simp only [mul_pow, ← mul_sum]
        _ = ∑ x, w.ofLp x ^ 2 :=
              sum_congr rfl fun x _ ↦ by rw [sum_sq_norm_querySlice, hχ x, one_pow, mul_one]
        _ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw
    calc |∑ i : ι, ∑ x, ∑ y, (Γ.hadamard (valueDiffMatrix i)) x y * u.ofLp x * v.ofLp y *
            RCLike.re (inner ℂ (querySlice i (φ x)) (querySlice i (ψ y)))|
        ≤ ∑ i : ι, valueMaxDiffNorm Γ *
            (√(∑ x, (u.ofLp x * ‖querySlice i (φ x)‖) ^ 2) *
             √(∑ y, (v.ofLp y * ‖querySlice i (ψ y)‖) ^ 2)) :=
            (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ ↦ by
              have hb := abs_sum_mul_re_inner_le (Γ.hadamard (valueDiffMatrix i)) u v
                (fun x ↦ querySlice i (φ x)) (fun y ↦ querySlice i (ψ y))
              rw [mul_assoc] at hb
              exact hb.trans (mul_le_mul_of_nonneg_right
                (norm_toEuclideanCLM_hadamard_le_valueMaxDiffNorm Γ i) (by positivity))
      _ = valueMaxDiffNorm Γ * ∑ i : ι,
            √(∑ x, (u.ofLp x * ‖querySlice i (φ x)‖) ^ 2) *
            √(∑ y, (v.ofLp y * ‖querySlice i (ψ y)‖) ^ 2) := (mul_sum _ _ _).symm
      _ ≤ valueMaxDiffNorm Γ *
            (√(∑ i : ι, ∑ x, (u.ofLp x * ‖querySlice i (φ x)‖) ^ 2) *
             √(∑ i : ι, ∑ y, (v.ofLp y * ‖querySlice i (ψ y)‖) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ
              (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
              (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) (valueMaxDiffNorm_nonneg Γ)
      _ ≤ valueMaxDiffNorm Γ * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_one.2 (hslice u hu φ hφ))
              (Real.sqrt_le_one.2 (hslice v hv ψ hψ))
              (Real.sqrt_nonneg _) zero_le_one)
            (valueMaxDiffNorm_nonneg Γ)
      _ = valueMaxDiffNorm Γ := by rw [mul_one, mul_one]
  rw [valueAdvForm_step_eq]
  have h1 := hbound (fun x ↦ runValue step U ψ₀ x t) (fun y ↦ runValue step U ψ₀ y t)
    (fun x ↦ by rw [norm_runValue, hψ₀]) (fun y ↦ by rw [norm_runValue, hψ₀])
  have h2 := hbound (fun x ↦ valueOracle step x (runValue step U ψ₀ x t))
    (fun y ↦ valueOracle step y (runValue step U ψ₀ y t))
    (fun x ↦ by rw [LinearIsometryEquiv.norm_map, norm_runValue, hψ₀])
    (fun y ↦ by rw [LinearIsometryEquiv.norm_map, norm_runValue, hψ₀])
  have htri := abs_sub_le
    (∑ i : ι, ∑ x, ∑ y, (Γ.hadamard (valueDiffMatrix i)) x y * u.ofLp x * v.ofLp y *
      RCLike.re (inner ℂ (querySlice i (runValue step U ψ₀ x t))
        (querySlice i (runValue step U ψ₀ y t))))
    (0 : ℝ)
    (∑ i : ι, ∑ x, ∑ y, (Γ.hadamard (valueDiffMatrix i)) x y * u.ofLp x * v.ofLp y *
      RCLike.re (inner ℂ (querySlice i (valueOracle step x (runValue step U ψ₀ x t)))
        (querySlice i (valueOracle step y (runValue step U ψ₀ y t)))))
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith

private theorem abs_inner_toEuclideanCLM_sub_valueAdvForm_le
    (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) :
    |inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) -
        valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x T)| ≤
      2 * T * valueMaxDiffNorm Γ := by
  have h0 : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) =
      valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x 0) := by
    have hinner : inner ℂ (U 0 ψ₀) (U 0 ψ₀) = (1 : ℂ) := by
      rw [LinearIsometry.inner_map_map, inner_self_eq_norm_sq_to_K, hψ₀]; norm_num
    rw [Matrix.inner_toEuclideanCLM]
    simp only [valueAdvForm, runValue, hinner, dotProduct, Matrix.mulVec, mul_sum, RCLike.one_re]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [h0, (sum_range_sub' (fun t ↦ valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x t)) T).symm]
  calc |∑ t ∈ range T,
        (valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x t) -
          valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x (t + 1)))|
      ≤ ∑ _t ∈ range T, 2 * valueMaxDiffNorm Γ := (abs_sum_le_sum_abs _ _).trans <|
          sum_le_sum fun t _ ↦ valueAdvForm_step_sub_le Γ u v hu hv step U hψ₀ t
    _ = 2 * T * valueMaxDiffNorm Γ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

private theorem valueAdvForm_proj_terms_le
    (Γ : Matrix (ι → α) (ι → α) ℝ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (αs βs : (ι → α) → ValueState ι V W) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (hnorm : ∀ x, ‖αs x‖ ^ 2 + ‖βs x‖ ^ 2 ≤ 1 ∧ ‖βs x‖ ^ 2 ≤ ε) :
    |∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (αs x) (βs y)) +
        ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (βs x) (αs y))| ≤
      2 * √(ε * (1 - ε)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ∧
      |valueAdvForm Γ u v βs| ≤ ε * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := by
  have hvec (w : EuclideanSpace ℝ (ι → α)) (hw : ‖w‖ ≤ 1) :
      (√(∑ x, (w.ofLp x * ‖αs x‖) ^ 2)) ^ 2 + ∑ x, (w.ofLp x * ‖βs x‖) ^ 2 ≤ 1 ∧
      ∑ x, (w.ofLp x * ‖βs x‖) ^ 2 ≤ ε := by
    have hw1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one w).1 hw
    rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), ← sum_add_distrib]
    refine ⟨(sum_le_sum fun x _ ↦ ?_).trans hw1,
      (sum_le_sum fun x _ ↦ ?_).trans <| by
        rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right hw1 hε0).trans_eq (one_mul ε)⟩
    · calc (w.ofLp x * ‖αs x‖) ^ 2 + (w.ofLp x * ‖βs x‖) ^ 2
          = w.ofLp x ^ 2 * (‖αs x‖ ^ 2 + ‖βs x‖ ^ 2) := by ring
        _ ≤ w.ofLp x ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hnorm x).1
    · rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hnorm x).2 (sq_nonneg _)
  have hAB := mul_add_mul_le_two_mul_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (hvec u hu).2 (hvec v hv).2 hε
    (hvec u hu).1 (hvec v hv).1
  have hBB : √(∑ x, (u.ofLp x * ‖βs x‖) ^ 2) * √(∑ y, (v.ofLp y * ‖βs y‖) ^ 2) ≤ ε :=
    (mul_le_mul (Real.sqrt_le_sqrt (hvec u hu).2) (Real.sqrt_le_sqrt (hvec v hv).2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hε0)
  refine ⟨(abs_add_le _ _).trans <| (add_le_add (abs_sum_mul_re_inner_le Γ u v αs βs)
      (abs_sum_mul_re_inner_le Γ u v βs αs)).trans <| ?_, ?_⟩
  · calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * _ * _ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ * _ * _
        = (_ * _ + _ * _) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := by ring
      _ ≤ 2 * √(ε * (1 - ε)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ :=
          mul_le_mul_of_nonneg_right hAB (norm_nonneg _)
  · exact (abs_sum_mul_re_inner_le Γ u v βs βs).trans <| by
      rw [mul_assoc, mul_comm ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖]
      exact mul_le_mul_of_nonneg_right hBB (norm_nonneg _)

private theorem abs_valueAdvForm_final_le_of_proj {β : Type*} {P : (ι → α) → Prop}
    {f : (ι → α) → β} {Γ : Matrix (ι → α) (ι → α) ℝ}
    (hΓ : IsValueAdversaryMatrix P f Γ)
    (u v : EuclideanSpace ℝ (ι → α)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S_out : β → Finset (ι × V × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_out (f x))) :
    |valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x T)| ≤
      (2 * √(ε * (1 - ε)) + ε) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ∧
      (∀ _h : (∀ x y, P x → P y → f x ≠ f y →
          ∀ k, k ∉ S_out (f x) → k ∈ S_out (f y)),
        |valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x T)| ≤
          2 * √(ε * (1 - ε)) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖) := by
  classical
  let αs : (ι → α) → ValueState ι V W := fun x ↦
    if P x then projOutcomes (· ∈ S_out (f x)) (runValue step U ψ₀ x T) else 0
  let βs : (ι → α) → ValueState ι V W := fun x ↦
    if P x then projOutcomes (fun k ↦ ¬(k ∈ S_out (f x))) (runValue step U ψ₀ x T) else 0
  have hnorm_sq (x : ι → α) : ‖αs x‖ ^ 2 + ‖βs x‖ ^ 2 ≤ 1 ∧ ‖βs x‖ ^ 2 ≤ ε := by
    by_cases hx : P x
    · have hcomp : univ.filter (fun k ↦ ¬(k ∈ S_out (f x))) = (S_out (f x))ᶜ :=
        ext fun _ ↦ by simp only [mem_filter, mem_univ, true_and, mem_compl]
      simp only [αs, βs, hx, ↓reduceIte]
      rw [norm_projOutcomes_sq_mem, norm_projOutcomes_sq, hcomp, measureProb_compl, norm_runValue,
        hψ₀, one_pow]
      exact ⟨by linarith, by linarith [herr x hx]⟩
    · simp only [αs, βs, hx, ↓reduceIte, norm_zero, zero_pow two_ne_zero, add_zero, zero_le_one,
        hε0, and_self]
  have ⟨hcross, hββ⟩ := valueAdvForm_proj_terms_le Γ u v hu hv αs βs hε0 hε hnorm_sq
  have hsum_all : valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x T) =
      (∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (αs x) (βs y)) +
        ∑ x, ∑ y, Γ x y * u.ofLp x * v.ofLp y * RCLike.re (inner ℂ (βs x) (αs y))) +
      valueAdvForm Γ u v βs := by
    simp only [valueAdvForm, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases hxy0 : Γ x y = 0
    · simp only [hxy0, zero_mul, add_zero]
    · obtain ⟨hx, hy, hf⟩ := hΓ x y hxy0
      have haa : inner ℂ (αs x) (αs y) = 0 := by
        simpa only [αs, hx, hy, ↓reduceIte] using inner_projOutcomes_eq_zero _ _
          (fun _ ⟨h1, h2⟩ ↦ Finset.disjoint_left.1 (hdisj hf) h1 h2) _ _
      have hsplit {z : ι → α} (hz : P z) : runValue step U ψ₀ z T = αs z + βs z := by
        simpa only [αs, βs, hz, ↓reduceIte] using (projOutcomes_add_projOutcomes_not _ _).symm
      rw [hsplit hx, hsplit hy, inner_add_left, inner_add_right, inner_add_right, haa, zero_add,
        map_add, map_add]
      ring
  refine ⟨hsum_all ▸ (abs_add_le _ _).trans ((add_le_add hcross hββ).trans_eq (by ring)), ?_⟩
  intro hβ
  have hβzero : valueAdvForm Γ u v βs = 0 := sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by
    by_cases hxy0 : Γ x y = 0
    · simp only [hxy0, zero_mul]
    · obtain ⟨hx, hy, hf⟩ := hΓ x y hxy0
      simp only [βs, hx, hy, ↓reduceIte, inner_projOutcomes_eq_zero
        (fun k ↦ ¬(k ∈ S_out (f x))) (fun k ↦ ¬(k ∈ S_out (f y)))
        (fun k ⟨h1, h2⟩ ↦ h2 (hβ x y hx hy hf k h1)), map_zero, mul_zero]
  rwa [hsum_all, hβzero, add_zero]

private theorem one_sub_mul_opNorm_le_of_valueAdvForm
    (Γ : Matrix (ι → α) (ι → α) ℝ)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hfin : ∀ u v : EuclideanSpace ℝ (ι → α), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |valueAdvForm Γ u v (fun x ↦ runValue step U ψ₀ x T)| ≤
        c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖) :
    (1 - c) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * valueMaxDiffNorm Γ := by
  have hbound := Matrix.opNorm_toEuclideanCLM_le_of_inner Γ
    (C := c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ + 2 * T * valueMaxDiffNorm Γ)
    (add_nonneg (mul_nonneg hc (norm_nonneg _))
      (mul_nonneg (by positivity) (valueMaxDiffNorm_nonneg _)))
    fun u v hu hv ↦ by
      have h1 :=
        (abs_le.1 (abs_inner_toEuclideanCLM_sub_valueAdvForm_le Γ u v hu hv step U hψ₀ T)).2
      linarith [h1, (abs_le.1 (hfin u v hu hv)).2]
  rw [sub_mul, one_mul]; linarith

/-- **Negative-weight adversary matrix bound for Boolean value-query algorithms**
([HoyerLeeSpalek2007], Theorem 2; Eq. (34) of `arXiv:2211.05443`). -/
theorem one_sub_mul_opNorm_le_general_value_boolean {P : (ι → α) → Prop}
    {f : (ι → α) → Bool} {Γ : Matrix (ι → α) (ι → α) ℝ}
    (hΓ : IsValueAdversaryMatrix P f Γ)
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S_acc : Finset (ι × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (runValue step U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤
      2 * T * valueMaxDiffNorm Γ := by
  classical
  let S_out : Bool → Finset (ι × V × W) := fun b ↦ if b then S_acc else S_accᶜ
  have hdisj : Pairwise (Disjoint on S_out) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂ <;>
      simp [Function.onFun, S_out, disjoint_compl_left, disjoint_compl_right] at hne ⊢
  have herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_out (f x)) := fun x hx ↦ by
    cases hfx : f x
    · simp only [S_out, Bool.false_eq_true, ↓reduceIte, measureProb_compl, norm_runValue, hψ₀,
        one_pow]
      linarith [h₀ x hx hfx]
    · simpa only [S_out, ↓reduceIte] using h₁ x hx hfx
  exact one_sub_mul_opNorm_le_of_valueAdvForm Γ step U hψ₀ T
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    fun u v hu hv ↦
      (abs_valueAdvForm_final_le_of_proj hΓ u v hu hv step U hψ₀ T S_out hdisj hε0 hε herr).2
        fun x y _ _ hne k hk ↦ by cases hfx : f x <;> cases hfy : f y <;> simp_all [S_out]

private theorem c_mul_valueGeneralAdversary_le {β : Type*} {P : (ι → α) → Prop}
    {f : (ι → α) → β} {c : ℝ} {T : ℕ}
    (hc_mat : ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → IsValueAdversaryMatrix P f Γ →
      c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ 2 * T * valueMaxDiffNorm Γ) :
    c * valueGeneralAdversary P f ≤ 2 * T := by
  rcases le_or_gt c 0 with hc0 | hcpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (valueGeneralAdversary_nonneg P f)).trans
      (by positivity)
  · rw [← le_div_iff₀' hcpos]
    refine (valueGeneralAdversary_le_iff (by positivity)).2 fun Γ hsym hΓ ↦ ?_
    simpa only [div_mul_eq_mul_div, le_div_iff₀' hcpos] using hc_mat Γ hsym hΓ

/-- **Eq. (34) (`[HoyerLeeSpalek2007]`, Theorem 2 for value-query Boolean functions)**:
`(1 - 2√(ε(1-ε))) · ADV±(P, f) ≤ 2 T`. -/
theorem one_sub_mul_valueGeneralAdversary_le_boolean {P : (ι → α) → Prop}
    {f : (ι → α) → Bool}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S_acc : Finset (ι × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (h₀ : ∀ x, P x → f x = false → measureProb (runValue step U ψ₀ x T) S_acc ≤ ε) :
    (1 - 2 * √(ε * (1 - ε))) * valueGeneralAdversary P f ≤ 2 * T :=
  c_mul_valueGeneralAdversary_le fun _ _ hΓ ↦
    one_sub_mul_opNorm_le_general_value_boolean hΓ step U hψ₀ T S_acc hε0 hε h₁ h₀

/-- **Exact (`ε = 0`) specialization of Eq. (34)**: any exact quantum value-query algorithm
computing `(P, f)` makes at least `ADV±(P, f) / 2` queries. -/
theorem valueGeneralAdversary_le_two_mul_exact {P : (ι → α) → Prop}
    {f : (ι → α) → Bool}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S_acc : Finset (ι × V × W))
    (h₁ : ∀ x, P x → f x = true → measureProb (runValue step U ψ₀ x T) S_acc = 1)
    (h₀ : ∀ x, P x → f x = false → measureProb (runValue step U ψ₀ x T) S_acc = 0) :
    valueGeneralAdversary P f ≤ 2 * T := by
  have h := one_sub_mul_valueGeneralAdversary_le_boolean step U hψ₀ T S_acc
    (ε := 0) le_rfl (by norm_num)
    (fun x hx hf ↦ by rw [h₁ x hx hf]; norm_num)
    (fun x hx hf ↦ by rw [h₀ x hx hf])
  simpa using h

/-- **Negative-weight adversary bound for arbitrary finite output alphabets** in the value-query
model: `(1 - 2√(ε(1-ε)) - ε) · ADV±(P, f) ≤ 2 T`. -/
theorem one_sub_mul_valueGeneralAdversary_le {β : Type*} {P : (ι → α) → Prop}
    {f : (ι → α) → β}
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState ι V W →ₗᵢ[ℂ] ValueState ι V W) {ψ₀ : ValueState ι V W} (hψ₀ : ‖ψ₀‖ = 1)
    (T : ℕ) (S_out : β → Finset (ι × V × W)) (hdisj : Pairwise (Disjoint on S_out))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (herr : ∀ x, P x → 1 - ε ≤ measureProb (runValue step U ψ₀ x T) (S_out (f x))) :
    (1 - 2 * √(ε * (1 - ε)) - ε) * valueGeneralAdversary P f ≤ 2 * T :=
  c_mul_valueGeneralAdversary_le fun Γ _ hΓ ↦ by
    rw [sub_sub]
    exact one_sub_mul_opNorm_le_of_valueAdvForm Γ step U hψ₀ T
      (add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hε0)
      fun u v hu hv ↦
        (abs_valueAdvForm_final_le_of_proj hΓ u v hu hv step U hψ₀ T S_out hdisj hε0 hε herr).1

end ProgressCore

section BipartiteAndPadding

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Symmetric bipartite dilation of a matrix `B : (ι → α) → (ι → α) → ℝ` supported on
`X × Y` where `X` and `Y` are disjoint predicates on `ι → α`. -/
@[expose] def bipartiteAdversaryMatrix (X Y : (ι → α) → Prop) [DecidablePred X] [DecidablePred Y]
    (B : (ι → α) → (ι → α) → ℝ) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y ↦
    if X x ∧ Y y then B x y
    else if Y x ∧ X y then B y x
    else 0

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- Entry evaluation of `bipartiteAdversaryMatrix`. -/
theorem bipartiteAdversaryMatrix_apply (X Y : (ι → α) → Prop) [DecidablePred X] [DecidablePred Y]
    (B : (ι → α) → (ι → α) → ℝ) (x y : ι → α) :
    bipartiteAdversaryMatrix X Y B x y =
      if X x ∧ Y y then B x y else if Y x ∧ X y then B y x else 0 := by
  simp [bipartiteAdversaryMatrix]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem bipartiteAdversaryMatrix_isSymm (X Y : (ι → α) → Prop) [DecidablePred X] [DecidablePred Y]
    (hdisj : ∀ z, ¬(X z ∧ Y z)) (B : (ι → α) → (ι → α) → ℝ) :
    (bipartiteAdversaryMatrix X Y B).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, bipartiteAdversaryMatrix, Matrix.of_apply]
  by_cases hxy : X x ∧ Y y
  · have hyx : ¬(X y ∧ Y x) := fun h ↦ hdisj x ⟨hxy.1, h.2⟩
    simp [hxy, hyx]
  · by_cases hyx : X y ∧ Y x
    · simp [hxy, hyx]
    · have h1 : ¬(Y x ∧ X y) := fun h ↦ hyx ⟨h.2, h.1⟩
      have h2 : ¬(Y y ∧ X x) := fun h ↦ hxy ⟨h.2, h.1⟩
      simp [hxy, hyx, h1, h2]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem bipartiteAdversaryMatrix_isAdversary {P : (ι → α) → Prop} {f : (ι → α) → Bool}
    (X Y : (ι → α) → Prop) [DecidablePred X] [DecidablePred Y]
    (hX : ∀ x, X x → P x ∧ f x = true) (hY : ∀ y, Y y → P y ∧ f y = false)
    (B : (ι → α) → (ι → α) → ℝ) :
    IsValueAdversaryMatrix P f (bipartiteAdversaryMatrix X Y B) := by
  intro x y hne
  simp only [bipartiteAdversaryMatrix, Matrix.of_apply] at hne
  split_ifs at hne with h1 h2
  · exact ⟨(hX x h1.1).1, (hY y h1.2).1, by rw [(hX x h1.1).2, (hY y h1.2).2]; decide⟩
  · exact ⟨(hY x h2.1).1, (hX y h2.2).1, by rw [(hY x h2.1).2, (hX y h2.2).2]; decide⟩
  · exact absurd rfl hne

/-- Operator-norm bound for a symmetric bipartite matrix `Γ = [[0, B], [Bᵀ, 0]]`: if the bilinear
form `|∑_{x ∈ X} ∑_{y ∈ Y} B x y u_x v_y| ≤ K ‖u‖_X ‖v‖_Y` for all `u, v`, then `‖Γ‖ ≤ K`. -/
theorem opNorm_bipartite_le (X Y : (ι → α) → Prop) [DecidablePred X] [DecidablePred Y]
    (hdisj : ∀ z, ¬(X z ∧ Y z)) (B : (ι → α) → (ι → α) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ u v : (ι → α) → ℝ,
      |∑ x with X x, ∑ y with Y y, B x y * u x * v y| ≤
        K * √(∑ x with X x, u x ^ 2) * √(∑ y with Y y, v y ^ 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (bipartiteAdversaryMatrix X Y B)‖ ≤ K := by
  refine Matrix.opNorm_toEuclideanCLM_le_of_inner _ hK fun u v hu hv ↦ ?_
  rw [Matrix.inner_toEuclideanCLM]
  have hsplit : u.ofLp ⬝ᵥ (bipartiteAdversaryMatrix X Y B).mulVec v.ofLp =
      (∑ x with X x, ∑ y with Y y, B x y * u.ofLp x * v.ofLp y) +
      (∑ x with X x, ∑ y with Y y, B x y * v.ofLp x * u.ofLp y) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum, bipartiteAdversaryMatrix, Matrix.of_apply]
    have hterm : ∀ x y : ι → α,
        u.ofLp x * ((if X x ∧ Y y then B x y else if Y x ∧ X y then B y x else 0) * v.ofLp y) =
          (if X x ∧ Y y then B x y * u.ofLp x * v.ofLp y else 0) +
          (if Y x ∧ X y then B y x * v.ofLp y * u.ofLp x else 0) := by
      intro x y
      by_cases h1 : X x ∧ Y y
      · have h2 : ¬(Y x ∧ X y) := fun h ↦ hdisj x ⟨h1.1, h.1⟩
        simp [h1, h2]; ring
      · by_cases h2 : Y x ∧ X y
        · simp [h1, h2]; ring
        · simp [h1, h2]
    simp_rw [hterm, sum_add_distrib]
    congr 1
    · simp only [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : X x <;> simp [hx]
    · rw [Finset.sum_comm]
      simp only [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : X x <;> simp [hx]
  rw [hsplit]
  set ux := √(∑ x with X x, u.ofLp x ^ 2)
  set uy := √(∑ y with Y y, u.ofLp y ^ 2)
  set vx := √(∑ x with X x, v.ofLp x ^ 2)
  set vy := √(∑ y with Y y, v.ofLp y ^ 2)
  have hu_sum : ∑ x with X x, u.ofLp x ^ 2 + ∑ y with Y y, u.ofLp y ^ 2 ≤ 1 := by
    have hd : Disjoint (univ.filter X) (univ.filter Y) := by
      rw [disjoint_left]; intro z h1 h2
      exact hdisj z ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    rw [← sum_union hd]
    exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).1 hu)
  have hv_sum : ∑ x with X x, v.ofLp x ^ 2 + ∑ y with Y y, v.ofLp y ^ 2 ≤ 1 := by
    have hd : Disjoint (univ.filter X) (univ.filter Y) := by
      rw [disjoint_left]; intro z h1 h2
      exact hdisj z ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    rw [← sum_union hd]
    exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
      ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).1 hv)
  have hcs : ux * vy + vx * uy ≤ 1 := by
    have hsq1 : ux ^ 2 + uy ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hu_sum
    have hsq2 : vx ^ 2 + vy ^ 2 ≤ 1 := by
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hv_sum
    nlinarith [sq_nonneg (ux - vy), sq_nonneg (vx - uy)]
  have hb1 := (le_abs_self _).trans (hB u.ofLp v.ofLp)
  have hb2 := (le_abs_self _).trans (hB v.ofLp u.ofLp)
  calc (∑ x with X x, ∑ y with Y y, B x y * u.ofLp x * v.ofLp y) +
        (∑ x with X x, ∑ y with Y y, B x y * v.ofLp x * u.ofLp y)
      ≤ K * ux * vy + K * vx * uy := add_le_add hb1 hb2
    _ = K * (ux * vy + vx * uy) := by ring
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hcs hK
    _ = K := mul_one K

/-- **Alphabet embedding (monotonicity of `ADV±`)**: an injective embedding `emb : α ↪ β` of input
alphabets lifts any adversary bound on `(P, f)` over `α` to `(P', f')` over `β` whenever
`P x → P' (emb ∘ x)` and `f' (emb ∘ x) = f x`. In particular, `ADV±(ED_{N, N}) ≤ ADV±(ED_{N, M})`
for all `M ≥ N`. -/
theorem valueGeneralAdversary_mono_embedding {β γ : Type*} [Fintype β] [DecidableEq β]
    (emb : α ↪ β) {P : (ι → α) → Prop} {f : (ι → α) → γ}
    {P' : (ι → β) → Prop} {f' : (ι → β) → γ}
    (hP : ∀ x, P x → P' (emb ∘ x)) (hf : ∀ x, P x → f' (emb ∘ x) = f x) :
    valueGeneralAdversary P f ≤ valueGeneralAdversary P' f' := by
  classical
  refine (valueGeneralAdversary_le_iff (valueGeneralAdversary_nonneg P' f')).2 fun Γ hsym hΓ ↦ ?_
  let lift : (ι → α) ↪ (ι → β) :=
    ⟨fun x i ↦ emb (x i), fun x y h ↦ funext fun i ↦ emb.injective (congrFun h i)⟩
  let Γ' : Matrix (ι → β) (ι → β) ℝ :=
    Matrix.of fun x' y' ↦
      if hx : ∃ x, lift x = x' then
        if hy : ∃ y, lift y = y' then Γ hx.choose hy.choose else 0
      else 0
  have hΓ'_lift (x y : ι → α) : Γ' (lift x) (lift y) = Γ x y := by
    have hx : ∃ a, lift a = lift x := ⟨x, rfl⟩
    have hy : ∃ b, lift b = lift y := ⟨y, rfl⟩
    have hxc : hx.choose = x := lift.injective hx.choose_spec
    have hyc : hy.choose = y := lift.injective hy.choose_spec
    simp only [Γ', Matrix.of_apply, hx, hy, ↓reduceDIte, hxc, hyc]
  have hsym' : Γ'.IsSymm := by
    ext x' y'
    simp only [Matrix.transpose_apply, Γ', Matrix.of_apply]
    by_cases hx : ∃ x, lift x = x' <;> by_cases hy : ∃ y, lift y = y'
    · simp only [hx, hy, ↓reduceDIte]
      exact congrFun (congrFun hsym.eq hx.choose) hy.choose
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  have hadv' : IsValueAdversaryMatrix P' f' Γ' := by
    intro x' y' hne
    simp only [Γ', Matrix.of_apply] at hne
    split_ifs at hne with hx hy
    · obtain ⟨hpx, hpy, hne_f⟩ := hΓ hx.choose hy.choose hne
      rw [← hx.choose_spec, ← hy.choose_spec]
      refine ⟨hP _ hpx, hP _ hpy, ?_⟩
      change f' (emb ∘ hx.choose) ≠ f' (emb ∘ hy.choose)
      rw [hf _ hpx, hf _ hpy]; exact hne_f
    · exact absurd rfl hne
    · exact absurd rfl hne
  have hsum_lift (g : (ι → β) → ℝ) (hg : ∀ z, (¬∃ x, lift x = z) → g z = 0) :
      ∑ z : ι → β, g z = ∑ x : ι → α, g (lift x) := by
    rw [← Finset.sum_map univ lift g]
    symm
    refine Finset.sum_subset (subset_univ _) fun z _ hz ↦
      hg z fun ⟨x, hx⟩ ↦ hz (mem_map.mpr ⟨x, mem_univ _, hx⟩)
  have hnorm_eq : ∀ (M : Matrix (ι → α) (ι → α) ℝ) (M' : Matrix (ι → β) (ι → β) ℝ),
      (∀ x y, M' (lift x) (lift y) = M x y) →
      (∀ x' y', (¬∃ x, lift x = x') ∨ (¬∃ y, lift y = y') → M' x' y' = 0) →
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M'‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
    intro M M' hM_lift hM_zero
    apply le_antisymm
    · refine Matrix.opNorm_toEuclideanCLM_le_of_inner M' (norm_nonneg _) fun u' v' hu' hv' ↦ ?_
      let u : EuclideanSpace ℝ (ι → α) := WithLp.toLp 2 fun x ↦ u'.ofLp (lift x)
      let v : EuclideanSpace ℝ (ι → α) := WithLp.toLp 2 fun y ↦ v'.ofLp (lift y)
      have hu : ‖u‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).2 <| by
        have hsub : ∑ x : ι → α, u'.ofLp (lift x) ^ 2 ≤ ∑ x' : ι → β, u'.ofLp x' ^ 2 := by
          rw [← Finset.sum_map univ lift (fun x' ↦ u'.ofLp x' ^ 2)]
          exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        exact hsub.trans ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one u').1 hu')
      have hv : ‖v‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).2 <| by
        have hsub : ∑ y : ι → α, v'.ofLp (lift y) ^ 2 ≤ ∑ y' : ι → β, v'.ofLp y' ^ 2 := by
          rw [← Finset.sum_map univ lift (fun y' ↦ v'.ofLp y' ^ 2)]
          exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        exact hsub.trans ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v').1 hv')
      have heq : inner ℝ u' (Matrix.toEuclideanCLM (𝕜 := ℝ) M' v') =
          inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) := by
        rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, Matrix.mulVec, mul_sum]
        rw [hsum_lift _ fun x' hx' ↦ sum_eq_zero fun y' _ ↦ by
          rw [hM_zero x' y' (Or.inl hx'), zero_mul, mul_zero]]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hsum_lift _ fun y' hy' ↦ by
          rw [hM_zero (lift x) y' (Or.inr hy'), zero_mul, mul_zero]]
        refine sum_congr rfl fun y _ ↦ ?_
        simp [u, v, hM_lift]
      rw [heq]
      exact (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm M hu hv)
    · refine Matrix.opNorm_toEuclideanCLM_le_of_inner M (norm_nonneg _) fun u v hu hv ↦ ?_
      let u' : EuclideanSpace ℝ (ι → β) := WithLp.toLp 2 fun x' ↦
        if hx : ∃ x, lift x = x' then u.ofLp hx.choose else 0
      let v' : EuclideanSpace ℝ (ι → β) := WithLp.toLp 2 fun y' ↦
        if hy : ∃ y, lift y = y' then v.ofLp hy.choose else 0
      have hu'_lift (x : ι → α) : u'.ofLp (lift x) = u.ofLp x := by
        have hx : ∃ a, lift a = lift x := ⟨x, rfl⟩
        have hxc : hx.choose = x := lift.injective hx.choose_spec
        simp only [u', hx, ↓reduceDIte, hxc]
      have hv'_lift (y : ι → α) : v'.ofLp (lift y) = v.ofLp y := by
        have hy : ∃ b, lift b = lift y := ⟨y, rfl⟩
        have hyc : hy.choose = y := lift.injective hy.choose_spec
        simp only [v', hy, ↓reduceDIte, hyc]
      have hu' : ‖u'‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u').2 <| by
        have heq_u : ∑ x' : ι → β, u'.ofLp x' ^ 2 = ∑ x : ι → α, u.ofLp x ^ 2 := by
          rw [hsum_lift _ fun x' hx' ↦ by simp [u', hx']]
          exact sum_congr rfl fun x _ ↦ by rw [hu'_lift]
        rw [heq_u]
        exact (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).1 hu
      have hv' : ‖v'‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v').2 <| by
        have heq_v : ∑ y' : ι → β, v'.ofLp y' ^ 2 = ∑ y : ι → α, v.ofLp y ^ 2 := by
          rw [hsum_lift _ fun y' hy' ↦ by simp [v', hy']]
          exact sum_congr rfl fun y _ ↦ by rw [hv'_lift]
        rw [heq_v]
        exact (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).1 hv
      have heq : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) =
          inner ℝ u' (Matrix.toEuclideanCLM (𝕜 := ℝ) M' v') := by
        rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, Matrix.mulVec, mul_sum]
        symm
        rw [hsum_lift _ fun x' hx' ↦ sum_eq_zero fun y' _ ↦ by
          rw [hM_zero x' y' (Or.inl hx'), zero_mul, mul_zero]]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hsum_lift _ fun y' hy' ↦ by
          rw [hM_zero (lift x) y' (Or.inr hy'), zero_mul, mul_zero]]
        refine sum_congr rfl fun y _ ↦ by rw [hu'_lift, hv'_lift, hM_lift]
      rw [heq]
      exact (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm M' hu' hv')
  have hnorm_Γ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ'‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ :=
    hnorm_eq Γ Γ' hΓ'_lift fun x' y' h ↦ by
      simp only [Γ', Matrix.of_apply]
      rcases h with hx | hy
      · simp [hx]
      · split_ifs <;> simp
  have hmax_i (i : ι) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ'.hadamard (valueDiffMatrix i))‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (valueDiffMatrix i))‖ :=
    hnorm_eq _ _ (fun x y ↦ by
      simp only [Matrix.hadamard_apply, hΓ'_lift, valueDiffMatrix_apply]
      congr 1
      have hiff : lift x i ≠ lift y i ↔ x i ≠ y i :=
        not_congr emb.injective.eq_iff
      by_cases hxy : x i ≠ y i
      · simp [hxy, hiff.mpr hxy]
      · simp [hxy, mt hiff.mp hxy])
    (fun x' y' h ↦ by
      simp only [Matrix.hadamard_apply, Γ', Matrix.of_apply]
      rcases h with hx | hy
      · simp [hx]
      · split_ifs <;> simp)
  have hmax_eq : valueMaxDiffNorm Γ' = valueMaxDiffNorm Γ := by
    apply le_antisymm
    · refine (valueMaxDiffNorm_le_iff (valueMaxDiffNorm_nonneg Γ)).2 fun i ↦ ?_
      rw [hmax_i i]; exact norm_toEuclideanCLM_hadamard_le_valueMaxDiffNorm Γ i
    · refine (valueMaxDiffNorm_le_iff (valueMaxDiffNorm_nonneg Γ')).2 fun i ↦ ?_
      rw [← hmax_i i]; exact norm_toEuclideanCLM_hadamard_le_valueMaxDiffNorm Γ' i
  have hle' := le_valueGeneralAdversary hsym' hadv'
  rw [hnorm_Γ, hmax_eq] at hle'
  rcases (valueMaxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · rw [← h0, mul_zero, eq_zero_of_valueMaxDiffNorm_eq_zero hΓ h0.symm, map_zero, norm_zero]
  · exact (div_le_iff₀ hm).1 hle'

end BipartiteAndPadding

end Papers.arxiv_2211_05443
