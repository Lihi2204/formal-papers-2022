module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v1),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09112.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Neretin Trapezoidal Selberg Integral and Dotsenko–Fateev Definitions

Defines Theorem 2, the auxiliary integral, the Dotsenko–Fateev–Aomoto
Corollary, and the classical complex Selberg integral
from Neretin (`arXiv:2212.09112v1`):

1. **Theorem 2 and Auxiliary Integral**:
   `neretinTrapezoidIntegrand`, `neretinTrapezoidIntegral`, `neretinTrapezoidRHS`,
   `IsNeretinTrapezoidNecConv`, `IsNeretinTrapezoidConv`, `neretinAuxIntegrand`,
   `neretinAuxIntegral`, `neretinAuxRHS`.
2. **Dotsenko–Fateev–Aomoto Corollary and Classical Form**:
   `dotsenkoFateevIntegrand`, `dotsenkoFateevIntegral`, `dotsenkoFateevRHS`,
   `dotsenkoFateevPaperRHS`, `IsDotsenkoFateevConv`, `dotsenkoFateevClassicalIntegrand`,
   `dotsenkoFateevClassicalIntegral`.
3. **Non-vacuity and sign-discrepancy witnesses**:
   `isNeretinTrapezoidConv_nonzeroSpin_witness`, `isDotsenkoFateevConv_nonzeroSpin_witness`,
   and `dotsenkoFateevPaperRHS_ne_dotsenkoFateevRHS_witness`.

## Main declarations

- `Papers.arxiv_2212_09112.neretinTrapezoidIntegrand`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegral`,
  `Papers.arxiv_2212_09112.neretinTrapezoidRHS`,
  `Papers.arxiv_2212_09112.IsNeretinTrapezoidNecConv`,
  `Papers.arxiv_2212_09112.IsNeretinTrapezoidConv`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegrand_one`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegral_one`,
  `Papers.arxiv_2212_09112.neretinTrapezoidRHS_one`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegrand_self`,
  `Papers.arxiv_2212_09112.neretinTrapezoidIntegral_self`,
  `Papers.arxiv_2212_09112.neretinTrapezoidRHS_self`.
- `Papers.arxiv_2212_09112.neretinAuxIntegrand`,
  `Papers.arxiv_2212_09112.neretinAuxIntegral`,
  `Papers.arxiv_2212_09112.neretinAuxRHS`,
  `Papers.arxiv_2212_09112.neretinAuxIntegrand_self`,
  `Papers.arxiv_2212_09112.neretinAuxIntegral_self`,
  `Papers.arxiv_2212_09112.neretinAuxRHS_self`,
  `Papers.arxiv_2212_09112.neretinAuxRHS_step`.
- `Papers.arxiv_2212_09112.dotsenkoFateevIntegrand`,
  `Papers.arxiv_2212_09112.dotsenkoFateevIntegral`,
  `Papers.arxiv_2212_09112.dotsenkoFateevRHS`,
  `Papers.arxiv_2212_09112.dotsenkoFateevPaperRHS`,
  `Papers.arxiv_2212_09112.IsDotsenkoFateevConv`,
  `Papers.arxiv_2212_09112.isDotsenkoFateevConv_of_trapezoid`,
  `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegrand`,
  `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegral`,
  `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegrand_eq_ofComplex_ae`,
  `Papers.arxiv_2212_09112.dotsenkoFateevClassicalIntegral_eq`.
- `Papers.arxiv_2212_09112.isNeretinTrapezoidConv_nonzeroSpin_witness`,
  `Papers.arxiv_2212_09112.isDotsenkoFateevConv_nonzeroSpin_witness`,
  `Papers.arxiv_2212_09112.dotsenkoFateevPaperRHS_ne_dotsenkoFateevRHS_witness`.

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: `\label{eq:df}`, `\label{eq:ds-convergence-1}`–
  `\label{eq:ds-convergence-3}`, and `\label{eq:H}`.

## Formalization Notes

- In `arXiv:2212.09112v1`, Eq. retains `(-1) ^ (θ * n * (n - 1) / 2)` from
  `\label{eq:trapezoid-1}`, whereas uniting `(z_β - z_α)^(θ - 1/2)` at `m = n` supplies the same
  sign on the left-hand side (`neretinTrapezoidIntegrand_self`), so the true identity has no
  `(-1)` prefactor (`dotsenkoFateevPaperRHS_ne_dotsenkoFateevRHS_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private helpers -/

private lemma measurable_cpow_const_left (c : ℂ) : Measurable (fun z : ℂ ↦ z ^ c) := by
  simp_rw [cpow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_exp.measurable.comp (measurable_log.mul_const c))

private lemma floor_sum {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    (∑ j ∈ s, α j).floor = ∑ j ∈ s, (α j).floor := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ih]

private lemma ofComplex_floor_sub_unit (α : FieldExponent) :
    FieldExponent.ofComplex α.floor - FieldExponent.unit =
      FieldExponent.ofComplex (α - FieldExponent.unit).floor := by
  rw [FieldExponent.floor_sub, FieldExponent.floor_unit, FieldExponent.unit_def,
    ← FieldExponent.ofComplex_sub, ofReal_sub, ofReal_one]

private lemma ofComplex_floor_sub_half (α : FieldExponent) :
    FieldExponent.ofComplex α.floor - FieldExponent.half =
      FieldExponent.ofComplex (α - FieldExponent.half).floor := by
  rw [FieldExponent.floor_sub, FieldExponent.floor_half, FieldExponent.half_def,
    ← FieldExponent.ofComplex_sub, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]

private lemma ofComplex_floor_sub_sub (α β γ : FieldExponent) :
    FieldExponent.ofComplex α.floor - FieldExponent.ofComplex β.floor -
        FieldExponent.ofComplex γ.floor =
      FieldExponent.ofComplex (α - β - γ).floor := by
  rw [← FieldExponent.ofComplex_sub, ← FieldExponent.ofComplex_sub,
    FieldExponent.floor_sub, FieldExponent.floor_sub, ofReal_sub, ofReal_sub]

private lemma ofComplex_floor_nsmul (k : ℕ) (α : FieldExponent) :
    k • FieldExponent.ofComplex α.floor = FieldExponent.ofComplex (k • α).floor := by
  ext <;> simp [FieldExponent.floor_nsmul]

private lemma fieldPow_ofComplex_unit (z : ℂ) :
    fieldPow z (FieldExponent.ofComplex FieldExponent.unit.floor) =
      fieldPow z FieldExponent.unit := by
  rw [FieldExponent.floor_unit, ofReal_one, ← FieldExponent.unit_def]

private lemma measurable_fieldPow_sub {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) (e : FieldExponent) :
    Measurable (fun x ↦ fieldPow (f x - g x) e) :=
  (measurable_fieldPow e).comp (hf.sub hg)

private lemma measurable_fieldPow_pair {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : Measurable f) (e₁ e₂ : FieldExponent) :
    Measurable (fun x ↦ fieldPow (f x) e₁ * fieldPow (1 - f x) e₂) :=
  ((measurable_fieldPow e₁).comp hf).mul
    ((measurable_fieldPow e₂).comp (measurable_const.sub hf))

private lemma two_mul_sum_Ioi_card_fin (n : ℕ) :
    2 * ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.Ioi (Fin.last m)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx ↦
        not_lt_of_ge (Fin.le_last x) (Finset.mem_Ioi.mp hx))
    have hcast : ∀ i : Fin m, (Finset.Ioi i.castSucc).card = (Finset.Ioi i).card + 1 := by
      intro i
      rw [show Finset.Ioi i.castSucc =
          insert (Fin.last m) ((Finset.Ioi i).map Fin.castSuccEmb) by
        ext x; refine Fin.lastCases ?_ (fun j ↦ ?_) x
        · simp [Fin.castSucc_lt_last]
        · simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
            Fin.castSucc_inj, exists_eq_right, Fin.castSucc_lt_castSucc_iff,
            (Fin.castSucc_lt_last j).ne, false_or]]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]
    simp_rw [hcast, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hlast, add_zero, mul_add, ih]
    cases m with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring

private lemma prod_Ioi_card_fin (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 :=
  Nat.eq_div_of_mul_eq_right two_ne_zero (two_mul_sum_Ioi_card_fin n)

private lemma prod_univ_erase_eq_prod_Ioi_gen {n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin n → Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  have huniv : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, f i j := by
    rw [Finset.prod_sigma' Finset.univ Finset.Iio f,
      Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j ↦ f j i)]
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j by
    simp_rw [huniv, Finset.prod_union (hdisj _), Finset.prod_mul_distrib], hswap, mul_comm]

/-! ### 1. Theorem 2 (`th:2`) and Auxiliary Integral (`eq:H`) -/

/-- Integrand of Theorem 2 (`eq:trapezoid-0`) on `NeretinTrapezoidSpace m n` for `1 ≤ m ≤ n`. -/
noncomputable def neretinTrapezoidIntegrand (m n : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace m n) : ℂ :=
  if h : 1 ≤ m ∧ m ≤ n then
    (∏ j : Fin (n - m), ∏ α : Fin (m + j.1),
      fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (σ ⟨j.1, by have hj := j.isLt; omega⟩ - σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
      fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (τ ⟨j.1, by have hj := j.isLt; omega⟩ - τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) *
    (∏ p : Fin (m + (n - m)),
      fieldPow (Z ⟨n - m, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - Z ⟨n - m, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
    (∏ α : Fin (m + 0), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) *
    (∏ j : Fin (n - m),
      (∏ α : Fin (m + j.1), ∏ p : Fin (m + (j.1 + 1)),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
      (∏ α : Fin (m + j.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))) *
    (∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p,
      fieldPow (Z ⟨n - m, by omega⟩ p - Z ⟨n - m, by omega⟩ q) FieldExponent.unit)
  else 0

/-- Unfolding identity for `neretinTrapezoidIntegrand` when `1 ≤ m` and `m ≤ n`. -/
theorem neretinTrapezoidIntegrand_def {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace m n) :
    neretinTrapezoidIntegrand m n σ τ ν θ Z =
      (∏ j : Fin (n - m), ∏ α : Fin (m + j.1),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
            σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
        fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
            τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) *
      (∏ p : Fin (m + (n - m)),
        fieldPow (Z ⟨n - m, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - m, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
      (∏ α : Fin (m + 0), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) *
      (∏ j : Fin (n - m),
        (∏ α : Fin (m + j.1), ∏ p : Fin (m + (j.1 + 1)),
          fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
        (∏ α : Fin (m + j.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))) *
      (∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n - m, by omega⟩ p - Z ⟨n - m, by omega⟩ q) FieldExponent.unit) :=
  dite_eq_left ⟨hm, hmn⟩

@[simp, grind =]
theorem neretinTrapezoidIntegrand_one (n : ℕ) (σ τ : Fin n → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent)
    (Z : NeretinTriangleSpace n) :
    neretinTrapezoidIntegrand 1 n σ τ ν θ Z = neretinTriangleIntegrand n σ τ θ Z := by
  by_cases hn : 1 ≤ n
  · rw [neretinTrapezoidIntegrand_def le_rfl hn, neretinTriangleIntegrand_def hn]
    have hdiag : (∏ α : Fin (1 + 0), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) = 1 :=
      Finset.prod_eq_one fun α _ ↦ Finset.prod_eq_one fun β hβ ↦
        False.elim (Finset.ne_of_mem_erase hβ (Fin.ext (by have := α.isLt; have := β.isLt; omega)))
    rw [hdiag, mul_one]
  · rw [neretinTriangleIntegrand_of_not_one_le hn]
    simp [neretinTrapezoidIntegrand, hn]

/-- Measurability of `Z ↦ neretinTrapezoidIntegrand m n σ τ ν θ Z`. -/
theorem measurable_neretinTrapezoidIntegrand (m n : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    Measurable (neretinTrapezoidIntegrand m n σ τ ν θ) := by
  by_cases h : 1 ≤ m ∧ m ≤ n
  · have hc : ∀ (j : Fin (n + 1 - m)) (α : Fin (m + j.1)),
        Measurable (fun Z : NeretinTrapezoidSpace m n ↦ Z j α) := fun j α ↦
      (measurable_pi_apply α).comp (measurable_pi_apply j)
    rw [show neretinTrapezoidIntegrand m n σ τ ν θ = _ from
      funext (neretinTrapezoidIntegrand_def h.1 h.2 σ τ ν θ)]
    refine ((((Finset.measurable_prod Finset.univ fun j _ ↦
        Finset.measurable_prod Finset.univ fun α _ ↦
          measurable_fieldPow_pair (hc ⟨j.1, by have hj := j.isLt; omega⟩ α) _ _).mul
      (Finset.measurable_prod Finset.univ fun p _ ↦
        measurable_fieldPow_pair (hc ⟨n - m, by omega⟩ p) _ _)).mul
      (Finset.measurable_prod Finset.univ fun α _ ↦
        Finset.measurable_prod (Finset.univ.erase α) fun β _ ↦
          measurable_fieldPow_sub (hc ⟨0, by omega⟩ β) (hc ⟨0, by omega⟩ α) _)).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod Finset.univ fun p _ ↦
          measurable_fieldPow_sub (hc ⟨j.1, by have hj := j.isLt; omega⟩ α)
            (hc ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) _).div
        (Finset.measurable_prod Finset.univ fun α _ ↦
          Finset.measurable_prod (Finset.univ.erase α) fun β _ ↦ measurable_fieldPow_sub
            (hc ⟨j.1, by have hj := j.isLt; omega⟩ α)
            (hc ⟨j.1, by have hj := j.isLt; omega⟩ β) _))).mul ?_
    exact Finset.measurable_prod Finset.univ fun p _ ↦ Finset.measurable_prod (Finset.Ioi p)
      fun q _ ↦ measurable_fieldPow_sub (hc ⟨n - m, by omega⟩ p) (hc ⟨n - m, by omega⟩ q) _
  · rw [show neretinTrapezoidIntegrand m n σ τ ν θ = 0 from funext fun _ ↦ dite_eq_right h]
    exact measurable_const

/-- Embedding of `‖neretinTrapezoidIntegrand m n σ τ ν θ Z‖` into `ℂ` for all `Z`. -/
theorem norm_neretinTrapezoidIntegrand_eq_ofComplex (m n : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace m n) :
    (‖neretinTrapezoidIntegrand m n σ τ ν θ Z‖ : ℂ) =
      neretinTrapezoidIntegrand m n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor) (FieldExponent.ofComplex ν.floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor) Z := by
  by_cases h : 1 ≤ m ∧ m ≤ n
  · rw [neretinTrapezoidIntegrand_def h.1 h.2, neretinTrapezoidIntegrand_def h.1 h.2]
    simp only [norm_mul, norm_div, norm_prod, ofReal_mul, ofReal_div, ofReal_prod,
      norm_fieldPow_eq_fieldPow_ofComplex, ofComplex_floor_sub_unit, ofComplex_floor_sub_half,
      ofComplex_floor_sub_sub, fieldPow_ofComplex_unit]
  · simp [neretinTrapezoidIntegrand, h]

/-- The trapezoidal Selberg integral $J_n^m$ over `NeretinTrapezoidSpace m n` (`eq:trapezoid-0`). -/
noncomputable def neretinTrapezoidIntegral (m n : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) : ℂ :=
  ∫ Z : NeretinTrapezoidSpace m n, neretinTrapezoidIntegrand m n σ τ ν θ Z

/-- Unfolding identity for `neretinTrapezoidIntegral`. -/
theorem neretinTrapezoidIntegral_def (m n : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinTrapezoidIntegral m n σ τ ν θ =
      ∫ Z : NeretinTrapezoidSpace m n, neretinTrapezoidIntegrand m n σ τ ν θ Z := rfl

@[simp, grind =]
theorem neretinTrapezoidIntegral_one (n : ℕ) (σ τ : Fin n → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    neretinTrapezoidIntegral 1 n σ τ ν θ = neretinTriangleIntegral n σ τ θ := by
  rw [neretinTrapezoidIntegral_def, neretinTriangleIntegral_def]
  simp_rw [neretinTrapezoidIntegrand_one]

/-- Closed-form right-hand side of Theorem 2 (`eq:trapezoid-1`). In the `j = m` factor of the
final product, $\sum_{\alpha=1}^{m-1} \theta_{(m-1)\alpha}$ evaluates to `(m - 1) • ν`. -/
noncomputable def neretinTrapezoidRHS (m n : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) : ℂ :=
  if h : 1 ≤ m ∧ m ≤ n then
    let sFirst : Fin (n + 1 - m) := ⟨0, by omega⟩
    (-1 : ℂ) ^ (((m * (m - 1) / 2 : ℕ) : ℤ) * ν.diff +
        ∑ j : Fin (n - m), ∑ α : Fin (m + j.1), (θ j α).diff) *
      (π : ℂ) ^ (n * (n + 1) / 2 - m * (m - 1) / 2) *
      (∏ j ∈ Finset.Icc m n, (j.factorial : ℂ)) *
      (∏ j ∈ Finset.Ico 1 m,
        (gammaC (σ sFirst + (m - j) • ν) * gammaC (τ sFirst + (m - j) • ν) *
            gammaC ((j + 1) • ν)) /
          (gammaC (σ sFirst + τ sFirst + (2 * m - j - 1) • ν) * gammaC ν)) *
      (∏ j : Fin (n - m), ∏ α : Fin (m + j.1), gammaC (θ j α)) *
      (∏ j : Fin (n + 1 - m), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
        if hj : j.1 = 0 then (m - 1) • ν
        else ∑ α : Fin (m + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α))
  else 0

/-- Unfolding identity for `neretinTrapezoidRHS` when `1 ≤ m` and `m ≤ n`. -/
theorem neretinTrapezoidRHS_def {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinTrapezoidRHS m n σ τ ν θ =
      let sFirst : Fin (n + 1 - m) := ⟨0, by omega⟩
      (-1 : ℂ) ^ (((m * (m - 1) / 2 : ℕ) : ℤ) * ν.diff +
          ∑ j : Fin (n - m), ∑ α : Fin (m + j.1), (θ j α).diff) *
        (π : ℂ) ^ (n * (n + 1) / 2 - m * (m - 1) / 2) *
        (∏ j ∈ Finset.Icc m n, (j.factorial : ℂ)) *
        (∏ j ∈ Finset.Ico 1 m,
          (gammaC (σ sFirst + (m - j) • ν) * gammaC (τ sFirst + (m - j) • ν) *
              gammaC ((j + 1) • ν)) /
            (gammaC (σ sFirst + τ sFirst + (2 * m - j - 1) • ν) * gammaC ν)) *
        (∏ j : Fin (n - m), ∏ α : Fin (m + j.1), gammaC (θ j α)) *
        (∏ j : Fin (n + 1 - m), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
          if hj : j.1 = 0 then (m - 1) • ν
          else ∑ α : Fin (m + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)) :=
  dite_eq_left ⟨hm, hmn⟩

@[simp, grind =]
theorem neretinTrapezoidRHS_one (n : ℕ) (σ τ : Fin n → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    neretinTrapezoidRHS 1 n σ τ ν θ = neretinTriangleRHS n σ τ θ := by
  by_cases hn : 1 ≤ n
  · rw [neretinTrapezoidRHS_def le_rfl hn, neretinTriangleRHS_def hn]; simp
  · rw [neretinTriangleRHS_of_not_one_le hn]
    simp [neretinTrapezoidRHS, hn]

/-- Necessary convergence conditions for Theorem 2. -/
def IsNeretinTrapezoidNecConv (m n : ℕ) (σ τ : Fin (n + 1 - m) → FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ (∀ j : Fin (n + 1 - m), 0 < (σ j).floor) ∧
    (∀ j : Fin (n + 1 - m), 0 < (τ j).floor) ∧
    (∀ (j : Fin (n - m)) (α : Fin (m + j.1)), 0 < (θ j α).floor) ∧
    (∀ j : Fin (n - m),
      (σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ + τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ +
        ∑ α : Fin (m + j.1), θ j α).floor < 1)

@[simp, grind =]
theorem isNeretinTrapezoidNecConv_iff (m n : ℕ) (σ τ : Fin (n + 1 - m) → FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    IsNeretinTrapezoidNecConv m n σ τ θ ↔
      1 ≤ m ∧ m ≤ n ∧ (∀ j : Fin (n + 1 - m), 0 < (σ j).floor) ∧
        (∀ j : Fin (n + 1 - m), 0 < (τ j).floor) ∧
        (∀ (j : Fin (n - m)) (α : Fin (m + j.1)), 0 < (θ j α).floor) ∧
        (∀ j : Fin (n - m),
          (σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ + τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ +
            ∑ α : Fin (m + j.1), θ j α).floor < 1) := Iff.rfl

/-- Sufficient convergence conditions for Theorem 2 (`th:2`). -/
def IsNeretinTrapezoidConv (m n : ℕ) (σ τ : Fin (n + 1 - m) → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) : Prop :=
  IsNeretinTrapezoidNecConv m n σ τ θ ∧ 0 < ν.floor ∧ (m • ν).floor < 1 ∧
    (∀ h0 : 0 < n + 1 - m, (σ ⟨0, h0⟩ + τ ⟨0, h0⟩ + (2 * (m - 1)) • ν).floor < 1)

@[simp, grind =]
theorem isNeretinTrapezoidConv_iff (m n : ℕ) (σ τ : Fin (n + 1 - m) → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    IsNeretinTrapezoidConv m n σ τ ν θ ↔
      IsNeretinTrapezoidNecConv m n σ τ θ ∧ 0 < ν.floor ∧ (m • ν).floor < 1 ∧
        (∀ h0 : 0 < n + 1 - m, (σ ⟨0, h0⟩ + τ ⟨0, h0⟩ + (2 * (m - 1)) • ν).floor < 1) := Iff.rfl

/-- Auxiliary integrand $H_n^{m, k}$ on `NeretinTrapezoidSpace k n` for
`1 ≤ k ≤ m ≤ n`. At `k = m` this coincides with `neretinTrapezoidIntegrand`. -/
noncomputable def neretinAuxIntegrand (m n k : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace k n) : ℂ :=
  if h : 1 ≤ k ∧ k ≤ m ∧ m ≤ n then
    (∏ r : Fin (m - k),
      (∏ α : Fin (k + r.1), ∏ p : Fin (k + (r.1 + 1)),
        fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
          Z ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
      (∏ α : Fin (k + r.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
          Z ⟨r.1, by have hr := r.isLt; omega⟩ β) (ν - FieldExponent.unit))) *
    (∏ α : Fin (k + 0), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) *
    (∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
      fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
        (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
        (σ ⟨s.1, by have hs := s.isLt; omega⟩ - σ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) *
      fieldPow (1 - Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
        (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
        (τ ⟨s.1, by have hs := s.isLt; omega⟩ - τ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α)) *
    (∏ p : Fin (k + (n - k)),
      fieldPow (Z ⟨n - k, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - Z ⟨n - k, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
    (∏ s : Fin (n - m),
      (∏ α : Fin (m + s.1), ∏ p : Fin (k + (m - k + s.1 + 1)),
        fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
          Z ⟨m - k + s.1 + 1, by have hs := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) /
      (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
          Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) β))
          (θ s α - FieldExponent.unit))) *
    (∏ p : Fin (k + (n - k)), ∏ q ∈ Finset.Ioi p,
      fieldPow (Z ⟨n - k, by omega⟩ p - Z ⟨n - k, by omega⟩ q) FieldExponent.unit)
  else 0

/-- Unfolding identity for `neretinAuxIntegrand` when `1 ≤ k`, `k ≤ m`, and `m ≤ n`. -/
theorem neretinAuxIntegrand_def {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace k n) :
    neretinAuxIntegrand m n k σ τ ν θ Z =
      (∏ r : Fin (m - k),
        (∏ α : Fin (k + r.1), ∏ p : Fin (k + (r.1 + 1)),
          fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
            Z ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
        (∏ α : Fin (k + r.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
            Z ⟨r.1, by have hr := r.isLt; omega⟩ β) (ν - FieldExponent.unit))) *
      (∏ α : Fin (k + 0), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) *
      (∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
        fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
          (σ ⟨s.1, by have hs := s.isLt; omega⟩ -
            σ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) *
        fieldPow (1 - Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
          (τ ⟨s.1, by have hs := s.isLt; omega⟩ -
            τ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α)) *
      (∏ p : Fin (k + (n - k)),
        fieldPow (Z ⟨n - k, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - k, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
      (∏ s : Fin (n - m),
        (∏ α : Fin (m + s.1), ∏ p : Fin (k + (m - k + s.1 + 1)),
          fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
            Z ⟨m - k + s.1 + 1, by have hs := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) /
        (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
            Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) β))
            (θ s α - FieldExponent.unit))) *
      (∏ p : Fin (k + (n - k)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n - k, by omega⟩ p - Z ⟨n - k, by omega⟩ q) FieldExponent.unit) :=
  dite_eq_left ⟨hk, hkm, hmn⟩

@[simp, grind =]
theorem neretinAuxIntegrand_self (m n : ℕ) (σ τ : Fin (n + 1 - m) → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace m n) :
    neretinAuxIntegrand m n m σ τ ν θ Z = neretinTrapezoidIntegrand m n σ τ ν θ Z := by
  by_cases h : 1 ≤ m ∧ m ≤ n
  · rw [neretinAuxIntegrand_def h.1 le_rfl h.2, neretinTrapezoidIntegrand_def h.1 h.2]
    have hr : (∏ r : Fin (m - m),
        (∏ α : Fin (m + r.1), ∏ p : Fin (m + (r.1 + 1)),
          fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
            Z ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
        (∏ α : Fin (m + r.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
            Z ⟨r.1, by have hr := r.isLt; omega⟩ β) (ν - FieldExponent.unit))) = 1 :=
      Finset.prod_eq_one fun r _ ↦ False.elim (by have := r.isLt; omega)
    have hrow : ∀ (a b : Fin (n + 1 - m)) (hab : a = b) (α : Fin (m + a.1)),
        Z a α = Z b (Fin.cast (by rw [hab]) α) := by rintro a b rfl α; rfl
    have hcast : ∀ (s : Fin (n - m)) (α : Fin (m + s.1)),
        Z ⟨m - m + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = m + (m - m + s.1) by omega) α) =
          Z ⟨s.1, by have hs := s.isLt; omega⟩ α := fun s α ↦ by
      have hid : (⟨m - m + s.1, by have hs := s.isLt; omega⟩ : Fin (n + 1 - m)) =
          ⟨s.1, by have hs := s.isLt; omega⟩ := by ext; simp
      rw [hrow _ _ hid _]; exact congrArg (Z ⟨s.1, by have hs := s.isLt; omega⟩) (Fin.ext rfl)
    have h1 : (∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
          fieldPow (Z ⟨m - m + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = m + (m - m + s.1) by omega) α))
            (σ ⟨s.1, by have hs := s.isLt; omega⟩ -
              σ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) *
          fieldPow (1 - Z ⟨m - m + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = m + (m - m + s.1) by omega) α))
            (τ ⟨s.1, by have hs := s.isLt; omega⟩ -
              τ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α)) =
        ∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
          fieldPow (Z ⟨s.1, by have hs := s.isLt; omega⟩ α)
            (σ ⟨s.1, by have hs := s.isLt; omega⟩ -
              σ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) *
          fieldPow (1 - Z ⟨s.1, by have hs := s.isLt; omega⟩ α)
            (τ ⟨s.1, by have hs := s.isLt; omega⟩ -
              τ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) :=
      Finset.prod_congr rfl fun s _ ↦ Finset.prod_congr rfl fun α _ ↦ by rw [hcast s α]
    have h2 : (∏ s : Fin (n - m),
          (∏ α : Fin (m + s.1), ∏ p : Fin (m + (m - m + s.1 + 1)),
            fieldPow (Z ⟨m - m + s.1, by have hs := s.isLt; omega⟩
                (Fin.cast (show m + s.1 = m + (m - m + s.1) by omega) α) -
              Z ⟨m - m + s.1 + 1, by have hs := s.isLt; omega⟩ p)
              (θ s α - FieldExponent.unit)) /
          (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
            fieldPow (Z ⟨m - m + s.1, by have hs := s.isLt; omega⟩
                (Fin.cast (show m + s.1 = m + (m - m + s.1) by omega) α) -
              Z ⟨m - m + s.1, by have hs := s.isLt; omega⟩
                (Fin.cast (show m + s.1 = m + (m - m + s.1) by omega) β))
              (θ s α - FieldExponent.unit))) =
        ∏ s : Fin (n - m),
          (∏ α : Fin (m + s.1), ∏ p : Fin (m + (s.1 + 1)),
            fieldPow (Z ⟨s.1, by have hs := s.isLt; omega⟩ α -
              Z ⟨s.1 + 1, by have hs := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) /
          (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
            fieldPow (Z ⟨s.1, by have hs := s.isLt; omega⟩ α -
              Z ⟨s.1, by have hs := s.isLt; omega⟩ β) (θ s α - FieldExponent.unit)) := by
      refine Finset.prod_congr rfl fun s _ ↦ ?_; congr 1
      · refine Finset.prod_congr rfl fun α _ ↦ ?_; rw [hcast s α]
        exact Finset.prod_bij (fun p _ ↦ Fin.cast (by omega) p) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun q _ ↦ ⟨Fin.cast (by omega) q, Finset.mem_univ _, by ext; rfl⟩)
          (fun p _ ↦ by
            have hid1 : (⟨m - m + s.1 + 1, by have hs := s.isLt; omega⟩ : Fin (n + 1 - m)) =
                ⟨s.1 + 1, by have hs := s.isLt; omega⟩ := by ext; simp
            rw [hrow _ _ hid1 p])
      · refine Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ ?_
        rw [hcast s α, hcast s β]
    rw [hr, one_mul, h1, h2]; ring
  · simp [neretinAuxIntegrand, neretinTrapezoidIntegrand, h]

/-- Measurability of `Z ↦ neretinAuxIntegrand m n k σ τ ν θ Z`. -/
theorem measurable_neretinAuxIntegrand (m n k : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    Measurable (neretinAuxIntegrand m n k σ τ ν θ) := by
  by_cases h : 1 ≤ k ∧ k ≤ m ∧ m ≤ n
  · have hc : ∀ (j : Fin (n + 1 - k)) (α : Fin (k + j.1)),
        Measurable (fun Z : NeretinTrapezoidSpace k n ↦ Z j α) := fun j α ↦
      (measurable_pi_apply α).comp (measurable_pi_apply j)
    rw [show neretinAuxIntegrand m n k σ τ ν θ = _ from
      funext (neretinAuxIntegrand_def h.1 h.2.1 h.2.2 σ τ ν θ)]
    refine (((((Finset.measurable_prod Finset.univ fun r _ ↦
        (Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod Finset.univ fun p _ ↦
          measurable_fieldPow_sub (hc ⟨r.1, by have hr := r.isLt; omega⟩ α)
            (hc ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) _).div
        (Finset.measurable_prod Finset.univ fun α _ ↦
          Finset.measurable_prod (Finset.univ.erase α) fun β _ ↦ measurable_fieldPow_sub
            (hc ⟨r.1, by have hr := r.isLt; omega⟩ α)
            (hc ⟨r.1, by have hr := r.isLt; omega⟩ β) _)).mul
      (Finset.measurable_prod Finset.univ fun α _ ↦
        Finset.measurable_prod (Finset.univ.erase α) fun β _ ↦
          measurable_fieldPow_sub (hc ⟨0, by omega⟩ β) (hc ⟨0, by omega⟩ α) _)).mul
      (Finset.measurable_prod Finset.univ fun s _ ↦ Finset.measurable_prod Finset.univ fun α _ ↦
        measurable_fieldPow_pair (hc ⟨m - k + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α)) _ _)).mul
      (Finset.measurable_prod Finset.univ fun p _ ↦
        measurable_fieldPow_pair (hc ⟨n - k, by omega⟩ p) _ _)).mul
      (Finset.measurable_prod Finset.univ fun s _ ↦
        (Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod Finset.univ fun p _ ↦
          measurable_fieldPow_sub (hc ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
            (hc ⟨m - k + s.1 + 1, by have hs := s.isLt; omega⟩ p) _).div
        (Finset.measurable_prod Finset.univ fun α _ ↦
          Finset.measurable_prod (Finset.univ.erase α) fun β _ ↦ measurable_fieldPow_sub
            (hc ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
            (hc ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) β)) _))).mul ?_
    exact Finset.measurable_prod Finset.univ fun p _ ↦ Finset.measurable_prod (Finset.Ioi p)
      fun q _ ↦ measurable_fieldPow_sub (hc ⟨n - k, by omega⟩ p) (hc ⟨n - k, by omega⟩ q) _
  · rw [show neretinAuxIntegrand m n k σ τ ν θ = 0 from funext fun _ ↦ dite_eq_right h]
    exact measurable_const

/-- Embedding of `‖neretinAuxIntegrand m n k σ τ ν θ Z‖` into `ℂ` for all `Z`. -/
theorem norm_neretinAuxIntegrand_eq_ofComplex (m n k : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace k n) :
    (‖neretinAuxIntegrand m n k σ τ ν θ Z‖ : ℂ) =
      neretinAuxIntegrand m n k (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor) (FieldExponent.ofComplex ν.floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor) Z := by
  by_cases h : 1 ≤ k ∧ k ≤ m ∧ m ≤ n
  · rw [neretinAuxIntegrand_def h.1 h.2.1 h.2.2, neretinAuxIntegrand_def h.1 h.2.1 h.2.2]
    simp only [norm_mul, norm_div, norm_prod, ofReal_mul, ofReal_div, ofReal_prod,
      norm_fieldPow_eq_fieldPow_ofComplex, ofComplex_floor_sub_unit, ofComplex_floor_sub_half,
      ofComplex_floor_sub_sub, fieldPow_ofComplex_unit]
  · simp [neretinAuxIntegrand, h]

/-- Auxiliary integral $H_n^{m, k}$ over `NeretinTrapezoidSpace k n`. -/
noncomputable def neretinAuxIntegral (m n k : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) : ℂ :=
  ∫ Z : NeretinTrapezoidSpace k n, neretinAuxIntegrand m n k σ τ ν θ Z

/-- Unfolding identity for `neretinAuxIntegral`. -/
theorem neretinAuxIntegral_def (m n k : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxIntegral m n k σ τ ν θ =
      ∫ Z : NeretinTrapezoidSpace k n, neretinAuxIntegrand m n k σ τ ν θ Z := rfl

@[simp, grind =]
theorem neretinAuxIntegral_self (m n : ℕ) (σ τ : Fin (n + 1 - m) → FieldExponent)
    (ν : FieldExponent) (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxIntegral m n m σ τ ν θ = neretinTrapezoidIntegral m n σ τ ν θ := by
  rw [neretinAuxIntegral_def, neretinTrapezoidIntegral_def]; simp_rw [neretinAuxIntegrand_self]

/-- Closed-form right-hand side for the auxiliary integral $H_n^{m, k}$. -/
noncomputable def neretinAuxRHS (m n k : ℕ)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) : ℂ :=
  if _ : 1 ≤ k ∧ k ≤ m ∧ m ≤ n then
    neretinTrapezoidRHS m n σ τ ν θ * ∏ j ∈ Finset.Ico k m,
      (π : ℂ) ^ j * (j.factorial : ℂ) * (gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν))
  else 0

/-- Unfolding identity for `neretinAuxRHS` when `1 ≤ k ≤ m ≤ n`. -/
theorem neretinAuxRHS_def {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxRHS m n k σ τ ν θ =
      neretinTrapezoidRHS m n σ τ ν θ * ∏ j ∈ Finset.Ico k m,
        (π : ℂ) ^ j * (j.factorial : ℂ) * (gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν)) :=
  dite_eq_left ⟨hk, hkm, hmn⟩

@[simp, grind =]
theorem neretinAuxRHS_self {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxRHS m n m σ τ ν θ = neretinTrapezoidRHS m n σ τ ν θ := by
  rw [neretinAuxRHS_def hm le_rfl hmn, Finset.Ico_self, Finset.prod_empty, mul_one]

/-- One-step recurrence for `neretinAuxRHS` (`l:H`) when `1 ≤ k < m ≤ n`. -/
theorem neretinAuxRHS_step {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    neretinAuxRHS m n k σ τ ν θ =
      neretinAuxRHS m n (k + 1) σ τ ν θ *
        ((π : ℂ) ^ k * (k.factorial : ℂ) * (gammaC ν ^ (k + 1) / gammaC ((k + 1) • ν))) := by
  rw [neretinAuxRHS_def hk hkm.le hmn, neretinAuxRHS_def (by omega) hkm hmn,
    Finset.prod_eq_prod_Ico_succ_bot hkm]; ring

/-! ### 2. Corollary and Classical Dotsenko–Fateev Integral -/

/-- Integrand of the extended Dotsenko–Fateev–Aomoto integral (`eq:dfa`) on `Fin n → ℂ`. -/
noncomputable def dotsenkoFateevIntegrand (n : ℕ) (σ τ θ : FieldExponent)
    (z : Fin n → ℂ) : ℂ :=
  (∏ j : Fin n, fieldPow (z j) (σ - FieldExponent.unit) *
      fieldPow (1 - z j) (τ - FieldExponent.unit)) *
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (z i - z j) ((2 : ℕ) • θ))

/-- Unfolding identity for `dotsenkoFateevIntegrand`. -/
theorem dotsenkoFateevIntegrand_def (n : ℕ) (σ τ θ : FieldExponent) (z : Fin n → ℂ) :
    dotsenkoFateevIntegrand n σ τ θ z =
      (∏ j : Fin n, fieldPow (z j) (σ - FieldExponent.unit) *
          fieldPow (1 - z j) (τ - FieldExponent.unit)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (z i - z j) ((2 : ℕ) • θ)) := rfl

@[simp, grind =]
theorem dotsenkoFateevIntegrand_zero (σ τ θ : FieldExponent) (z : Fin 0 → ℂ) :
    dotsenkoFateevIntegrand 0 σ τ θ z = 1 := by
  rw [dotsenkoFateevIntegrand_def]; simp

@[simp, grind =]
theorem dotsenkoFateevIntegrand_one (σ τ θ : FieldExponent) (z : Fin 1 → ℂ) :
    dotsenkoFateevIntegrand 1 σ τ θ z = betaCIntegrand σ τ (z 0) := by
  rw [dotsenkoFateevIntegrand_def, betaCIntegrand_def]; simp

/-- Measurability of `z ↦ dotsenkoFateevIntegrand n σ τ θ z` on `Fin n → ℂ`. -/
theorem measurable_dotsenkoFateevIntegrand (n : ℕ) (σ τ θ : FieldExponent) :
    Measurable (dotsenkoFateevIntegrand n σ τ θ) := by
  rw [show dotsenkoFateevIntegrand n σ τ θ = _ from funext (dotsenkoFateevIntegrand_def n σ τ θ)]
  refine (Finset.measurable_prod Finset.univ fun j _ ↦
    measurable_fieldPow_pair (continuous_apply j).measurable _ _).mul ?_
  exact Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod (Finset.Ioi i) fun j _ ↦
    measurable_fieldPow_sub (continuous_apply i).measurable (continuous_apply j).measurable _

/-- Modulus of `dotsenkoFateevIntegrand` away from `0`, `1`, and diagonals. -/
theorem norm_dotsenkoFateevIntegrand {n : ℕ} (σ τ θ : FieldExponent) {z : Fin n → ℂ}
    (hz0 : ∀ j, z j ≠ 0) (hz1 : ∀ j, z j ≠ 1) (hzz : ∀ i j, i < j → z i ≠ z j) :
    ‖dotsenkoFateevIntegrand n σ τ θ z‖ =
      (∏ j : Fin n, ‖z j‖ ^ (2 * σ.floor - 2) * ‖1 - z j‖ ^ (2 * τ.floor - 2)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (4 * θ.floor)) := by
  rw [dotsenkoFateevIntegrand_def, norm_mul, norm_prod, norm_prod]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [norm_mul, norm_fieldPow (hz0 j), norm_fieldPow (sub_ne_zero.mpr (hz1 j).symm),
      FieldExponent.floor_sub, FieldExponent.floor_sub, FieldExponent.floor_unit]; ring_nf
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_prod]; refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [norm_fieldPow (sub_ne_zero.mpr (hzz i j (Finset.mem_Ioi.mp hj))),
      FieldExponent.floor_nsmul]; ring_nf

/-- Embedding of `‖dotsenkoFateevIntegrand n σ τ θ z‖` into `ℂ` for all `z`. -/
theorem norm_dotsenkoFateevIntegrand_eq_ofComplex (n : ℕ) (σ τ θ : FieldExponent)
    (z : Fin n → ℂ) :
    (‖dotsenkoFateevIntegrand n σ τ θ z‖ : ℂ) =
      dotsenkoFateevIntegrand n (FieldExponent.ofComplex σ.floor)
        (FieldExponent.ofComplex τ.floor) (FieldExponent.ofComplex θ.floor) z := by
  rw [dotsenkoFateevIntegrand_def, dotsenkoFateevIntegrand_def]
  simp only [norm_mul, ofReal_mul, norm_prod, ofReal_prod, norm_fieldPow_eq_fieldPow_ofComplex,
    ofComplex_floor_sub_unit, ofComplex_floor_nsmul]

/-- The extended Dotsenko–Fateev–Aomoto integral over `Fin n → ℂ` (`eq:dfa`). -/
noncomputable def dotsenkoFateevIntegral (n : ℕ) (σ τ θ : FieldExponent) : ℂ :=
  ∫ z : Fin n → ℂ, dotsenkoFateevIntegrand n σ τ θ z

/-- Unfolding identity for `dotsenkoFateevIntegral`. -/
theorem dotsenkoFateevIntegral_def (n : ℕ) (σ τ θ : FieldExponent) :
    dotsenkoFateevIntegral n σ τ θ = ∫ z : Fin n → ℂ, dotsenkoFateevIntegrand n σ τ θ z := rfl

@[simp, grind =]
theorem dotsenkoFateevIntegral_zero (σ τ θ : FieldExponent) :
    dotsenkoFateevIntegral 0 σ τ θ = 1 := by
  rw [dotsenkoFateevIntegral_def]; simp_rw [dotsenkoFateevIntegrand_zero]
  rw [integral_const, measureReal_def, Measure.volume_pi_eq_dirac, measure_univ,
    ENNReal.toReal_one, one_smul]

@[simp, grind =]
theorem dotsenkoFateevIntegral_one (σ τ θ : FieldExponent) :
    dotsenkoFateevIntegral 1 σ τ θ = (π : ℂ) * betaC σ τ := by
  rw [dotsenkoFateevIntegral_def]; simp_rw [dotsenkoFateevIntegrand_one]
  have hcomp : ∫ z : Fin 1 → ℂ, betaCIntegrand σ τ (z 0) = ∫ w : ℂ, betaCIntegrand σ τ w :=
    (volume_preserving_funUnique (Fin 1) ℂ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (betaCIntegrand σ τ)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hcomp, betaC_def]; field_simp [hpi]

/-- True closed-form right-hand side of Eq., without the paper's extra
`(-1) ^ (θ * n * (n - 1) / 2)` prefactor. -/
noncomputable def dotsenkoFateevRHS (n : ℕ) (σ τ θ : FieldExponent) : ℂ :=
  (n.factorial : ℂ) * (π : ℂ) ^ n * ∏ j : Fin n,
    (gammaC (σ + j.1 • θ) * gammaC (τ + j.1 • θ) * gammaC ((j.1 + 1) • θ)) /
      (gammaC (σ + τ + (n + j.1 - 1) • θ) * gammaC θ)

/-- Unfolding identity for `dotsenkoFateevRHS`. -/
theorem dotsenkoFateevRHS_def (n : ℕ) (σ τ θ : FieldExponent) :
    dotsenkoFateevRHS n σ τ θ = (n.factorial : ℂ) * (π : ℂ) ^ n * ∏ j : Fin n,
      (gammaC (σ + j.1 • θ) * gammaC (τ + j.1 • θ) * gammaC ((j.1 + 1) • θ)) /
        (gammaC (σ + τ + (n + j.1 - 1) • θ) * gammaC θ) := rfl

@[simp, grind =]
theorem dotsenkoFateevRHS_zero (σ τ θ : FieldExponent) : dotsenkoFateevRHS 0 σ τ θ = 1 := by
  rw [dotsenkoFateevRHS_def]; simp

/-- In dimension `1`, `dotsenkoFateevRHS 1 σ τ θ = π * (gammaC σ * gammaC τ / gammaC (σ + τ))`
whenever `gammaC θ ≠ 0`. -/
theorem dotsenkoFateevRHS_one (σ τ θ : FieldExponent) (hθ : gammaC θ ≠ 0) :
    dotsenkoFateevRHS 1 σ τ θ = (π : ℂ) * (gammaC σ * gammaC τ / gammaC (σ + τ)) := by
  rw [dotsenkoFateevRHS_def]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, Fin.prod_univ_one, Fin.val_zero,
    zero_smul, add_zero, zero_add, one_smul, tsub_self]
  rw [mul_div_mul_right _ _ hθ]

/-- Paper's printed right-hand side for Eq., retaining the extra
`(-1) ^ (θ.diff * (n * (n - 1) / 2))` sign factor. -/
noncomputable def dotsenkoFateevPaperRHS (n : ℕ) (σ τ θ : FieldExponent) : ℂ :=
  (-1 : ℂ) ^ (θ.diff * (n * (n - 1) / 2 : ℕ)) * dotsenkoFateevRHS n σ τ θ

/-- Unfolding identity for `dotsenkoFateevPaperRHS`. -/
theorem dotsenkoFateevPaperRHS_def (n : ℕ) (σ τ θ : FieldExponent) :
    dotsenkoFateevPaperRHS n σ τ θ =
      (-1 : ℂ) ^ (θ.diff * (n * (n - 1) / 2 : ℕ)) * dotsenkoFateevRHS n σ τ θ := rfl

@[simp, grind =]
theorem dotsenkoFateevPaperRHS_zero (σ τ θ : FieldExponent) :
    dotsenkoFateevPaperRHS 0 σ τ θ = 1 := by
  rw [dotsenkoFateevPaperRHS_def]; simp

/-- In dimension `1`, `dotsenkoFateevPaperRHS 1 σ τ θ = π * (gammaC σ * gammaC τ / gammaC (σ + τ))`
whenever `gammaC θ ≠ 0`. -/
theorem dotsenkoFateevPaperRHS_one (σ τ θ : FieldExponent) (hθ : gammaC θ ≠ 0) :
    dotsenkoFateevPaperRHS 1 σ τ θ = (π : ℂ) * (gammaC σ * gammaC τ / gammaC (σ + τ)) := by
  rw [dotsenkoFateevPaperRHS_def, dotsenkoFateevRHS_one σ τ θ hθ]; simp

private lemma prod_erase_sub_mul_Ioi_unit_neg {n : ℕ} (z : Fin n → ℂ) (ν : FieldExponent) :
    (∏ α : Fin n, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (ν - FieldExponent.half)) *
        (∏ p : Fin n, ∏ q ∈ Finset.Ioi p, fieldPow (z p - z q) FieldExponent.unit) =
      (-1 : ℂ) ^ (ν.diff * (n * (n - 1) / 2 : ℕ)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (z i - z j) ((2 : ℕ) • ν) := by
  have hflip : (∏ α : Fin n, ∏ β ∈ Finset.Ioi α,
        fieldPow (z β - z α) (ν - FieldExponent.half)) =
      (-1 : ℂ) ^ (ν.diff * (n * (n - 1) / 2 : ℕ)) *
        ∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (ν - FieldExponent.half) := by
    have hterm : ∀ α β : Fin n, fieldPow (z β - z α) (ν - FieldExponent.half) =
        (-1 : ℂ) ^ ν.diff * fieldPow (z α - z β) (ν - FieldExponent.half) := fun α β ↦ by
      rw [← neg_sub (z α) (z β), fieldPow_neg_left, FieldExponent.sub_diff,
        FieldExponent.half_diff, sub_zero]
    have hstep1 : (∏ α : Fin n, ∏ β ∈ Finset.Ioi α,
          fieldPow (z β - z α) (ν - FieldExponent.half)) =
        ∏ α : Fin n, ∏ β ∈ Finset.Ioi α,
          ((-1 : ℂ) ^ ν.diff * fieldPow (z α - z β) (ν - FieldExponent.half)) :=
      Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ hterm α β
    rw [hstep1]; simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast, ← zpow_mul, prod_Ioi_card_fin]
  have hcomb : ∀ α β : Fin n, fieldPow (z α - z β) (ν - FieldExponent.half) *
      fieldPow (z α - z β) (ν - FieldExponent.half) * fieldPow (z α - z β) FieldExponent.unit =
      fieldPow (z α - z β) ((2 : ℕ) • ν) := fun α β ↦ by
    rw [← fieldPow_add, ← fieldPow_add]; congr 1; ext <;> simp [two_nsmul]; ring
  rw [prod_univ_erase_eq_prod_Ioi_gen (fun α β ↦ fieldPow (z β - z α) (ν - FieldExponent.half)),
    mul_comm (∏ α, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) _), hflip]
  have hmerge :
      (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (ν - FieldExponent.half)) *
        (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (ν - FieldExponent.half)) *
        (∏ p : Fin n, ∏ q ∈ Finset.Ioi p, fieldPow (z p - z q) FieldExponent.unit) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (z i - z j) ((2 : ℕ) • ν) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ hcomb α β
  calc _ = (-1 : ℂ) ^ (ν.diff * (n * (n - 1) / 2 : ℕ)) *
        ((∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (ν - FieldExponent.half)) *
          (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) (ν - FieldExponent.half)) *
          (∏ p : Fin n, ∏ q ∈ Finset.Ioi p, fieldPow (z p - z q) FieldExponent.unit)) := by ring
    _ = _ := by rw [hmerge]

/-- Relating `neretinTrapezoidIntegrand n n` to `dotsenkoFateevIntegrand` via
`neretinTrapezoidSelfEquiv n`. -/
theorem neretinTrapezoidIntegrand_self {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1 - n) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - n)) → Fin (n + j.1) → FieldExponent)
    (Z : NeretinTrapezoidSpace n n) :
    neretinTrapezoidIntegrand n n σ τ ν θ Z =
      (-1 : ℂ) ^ (ν.diff * (n * (n - 1) / 2 : ℕ)) *
        dotsenkoFateevIntegrand n (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν
          (neretinTrapezoidSelfEquiv n Z) := by
  let z : Fin n → ℂ := neretinTrapezoidSelfEquiv n Z
  rw [neretinTrapezoidIntegrand_def hn le_rfl, dotsenkoFateevIntegrand_def]
  have h1 : (∏ j : Fin (n - n), ∏ α : Fin (n + j.1),
      fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (σ ⟨j.1, by have hj := j.isLt; omega⟩ - σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
      fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (τ ⟨j.1, by have hj := j.isLt; omega⟩ - τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) =
      1 := Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.isLt; omega)
  have h4 : (∏ j : Fin (n - n),
      (∏ α : Fin (n + j.1), ∏ p : Fin (n + (j.1 + 1)),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
      (∏ α : Fin (n + j.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))) =
      1 := Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.isLt; omega)
  have hZ : ∀ (j : Fin (n + 1 - n)) (p : Fin (n + j.1)),
      Z j p = z (Fin.cast (by omega) p) := fun j p ↦ by
    rcases j with ⟨v, hv⟩; obtain rfl : v = 0 := by omega
    exact congrArg (Z ⟨0, hv⟩) (Fin.ext rfl)
  have hp1 : (∏ p : Fin (n + (n - n)),
      fieldPow (Z ⟨n - n, by omega⟩ p) (σ ⟨n - n, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - Z ⟨n - n, by omega⟩ p) (τ ⟨n - n, by omega⟩ - FieldExponent.unit)) =
      ∏ p : Fin n, fieldPow (z p) (σ ⟨0, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - z p) (τ ⟨0, by omega⟩ - FieldExponent.unit) :=
    Finset.prod_bij (fun p _ ↦ Fin.cast (by omega) p) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun q _ ↦ ⟨Fin.cast (by omega) q, Finset.mem_univ _, by ext; rfl⟩)
      (fun p _ ↦ by
        have hidx : (⟨n - n, by omega⟩ : Fin (n + 1 - n)) = ⟨0, by omega⟩ := by ext; omega
        rw [hZ ⟨n - n, by omega⟩ p,
          show σ ⟨n - n, by omega⟩ = σ ⟨0, by omega⟩ from congrArg σ hidx,
          show τ ⟨n - n, by omega⟩ = τ ⟨0, by omega⟩ from congrArg τ hidx])
  have hp2 : (∏ α : Fin (n + 0), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z ⟨0, by omega⟩ β - Z ⟨0, by omega⟩ α) (ν - FieldExponent.half)) =
      ∏ α : Fin n, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (ν - FieldExponent.half) :=
    Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦ rfl
  have hp3 : (∏ p : Fin (n + (n - n)), ∏ q ∈ Finset.Ioi p,
      fieldPow (Z ⟨n - n, by omega⟩ p - Z ⟨n - n, by omega⟩ q) FieldExponent.unit) =
      ∏ p : Fin n, ∏ q ∈ Finset.Ioi p, fieldPow (z p - z q) FieldExponent.unit :=
    Finset.prod_bij (fun p _ ↦ Fin.cast (by omega) p) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun q _ ↦ ⟨Fin.cast (by omega) q, Finset.mem_univ _, by ext; rfl⟩)
      (fun p _ ↦ Finset.prod_bij (fun q _ ↦ Fin.cast (by omega) q)
        (fun q hq ↦ by rw [Finset.mem_Ioi] at hq ⊢; exact Fin.lt_def.mpr (Fin.lt_def.mp hq))
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun q' hq' ↦ ⟨Fin.cast (by omega) q',
          by rw [Finset.mem_Ioi] at hq' ⊢; exact Fin.lt_def.mpr (Fin.lt_def.mp hq'),
          by ext; rfl⟩)
        (fun q _ ↦ by rw [hZ ⟨n - n, by omega⟩ p, hZ ⟨n - n, by omega⟩ q]))
  rw [h1, one_mul, hp1, hp2, hp3, h4, mul_one]
  calc _ = (∏ p : Fin n, fieldPow (z p) (σ ⟨0, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - z p) (τ ⟨0, by omega⟩ - FieldExponent.unit)) *
        ((∏ α : Fin n, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (ν - FieldExponent.half)) *
          (∏ p : Fin n, ∏ q ∈ Finset.Ioi p, fieldPow (z p - z q) FieldExponent.unit)) := by ring
    _ = _ := by rw [prod_erase_sub_mul_Ioi_unit_neg z ν]; ring

/-- At `m = n`, `neretinTrapezoidIntegral` equals
`(-1) ^ (ν.diff * (n * (n - 1) / 2)) * dotsenkoFateevIntegral`. -/
theorem neretinTrapezoidIntegral_self {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1 - n) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - n)) → Fin (n + j.1) → FieldExponent) :
    neretinTrapezoidIntegral n n σ τ ν θ =
      (-1 : ℂ) ^ (ν.diff * (n * (n - 1) / 2 : ℕ)) *
        dotsenkoFateevIntegral n (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν := by
  rw [neretinTrapezoidIntegral_def, dotsenkoFateevIntegral_def]
  simp_rw [neretinTrapezoidIntegrand_self hn σ τ ν θ]
  rw [integral_const_mul,
    (volume_preserving_neretinTrapezoidSelfEquiv n).integral_comp
      (neretinTrapezoidSelfEquiv n).measurableEmbedding
      (dotsenkoFateevIntegrand n (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν)]

private lemma prod_Ico_one_trapezoid_eq {k : ℕ} (σ τ ν : FieldExponent) (hν : gammaC ν ≠ 0) :
    (∏ j : Fin (k + 1),
        (gammaC (σ + j.1 • ν) * gammaC (τ + j.1 • ν) * gammaC ((j.1 + 1) • ν)) /
          (gammaC (σ + τ + (k + 1 + j.1 - 1) • ν) * gammaC ν)) =
      (∏ j ∈ Finset.Ico 1 (k + 1),
        (gammaC (σ + (k + 1 - j) • ν) * gammaC (τ + (k + 1 - j) • ν) *
            gammaC ((j + 1) • ν)) /
          (gammaC (σ + τ + (2 * (k + 1) - j - 1) • ν) * gammaC ν)) *
      (gammaC σ * gammaC τ / gammaC (σ + τ + k • ν)) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, zero_smul, add_zero, zero_add, one_smul, Nat.add_sub_cancel,
    Fin.val_succ, mul_div_mul_right _ _ hν]
  have h1 : (∏ x : Fin k, (gammaC (σ + (x.1 + 1) • ν) * gammaC (τ + (x.1 + 1) • ν)) /
        gammaC (σ + τ + (k + 1 + (x.1 + 1) - 1) • ν)) =
      ∏ j ∈ Finset.Ico 1 (k + 1), (gammaC (σ + (k + 1 - j) • ν) *
        gammaC (τ + (k + 1 - j) • ν)) / gammaC (σ + τ + (2 * (k + 1) - j - 1) • ν) :=
    Finset.prod_bij (fun x _ ↦ k - x.1) (fun x _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨k - j, by rw [Finset.mem_Ico] at hj; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Ico] at hj; dsimp; omega⟩)
      (fun x _ ↦ by
        rw [show k + 1 - (k - x.1) = x.1 + 1 by omega,
          show 2 * (k + 1) - (k - x.1) - 1 = k + 1 + (x.1 + 1) - 1 by omega])
  have h2 : (∏ x : Fin k, gammaC ((x.1 + 1 + 1) • ν) / gammaC ν) =
      ∏ j ∈ Finset.Ico 1 (k + 1), gammaC ((j + 1) • ν) / gammaC ν :=
    Finset.prod_bij (fun x _ ↦ x.1 + 1) (fun x _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Ico] at hj; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Ico] at hj; dsimp; omega⟩) (fun _ _ ↦ rfl)
  have hcomb : (∏ x : Fin k, (gammaC (σ + (x.1 + 1) • ν) * gammaC (τ + (x.1 + 1) • ν) *
        gammaC ((x.1 + 1 + 1) • ν)) / (gammaC (σ + τ + (k + 1 + (x.1 + 1) - 1) • ν) * gammaC ν)) =
      ∏ j ∈ Finset.Ico 1 (k + 1), (gammaC (σ + (k + 1 - j) • ν) *
        gammaC (τ + (k + 1 - j) • ν) * gammaC ((j + 1) • ν)) /
        (gammaC (σ + τ + (2 * (k + 1) - j - 1) • ν) * gammaC ν) := by
    calc _ = (∏ x : Fin k, (gammaC (σ + (x.1 + 1) • ν) * gammaC (τ + (x.1 + 1) • ν)) /
          gammaC (σ + τ + (k + 1 + (x.1 + 1) - 1) • ν)) *
          (∏ x : Fin k, gammaC ((x.1 + 1 + 1) • ν) / gammaC ν) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
      _ = _ := by
          rw [h1, h2, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hcomb, mul_comm]

/-- At `m = n` (and when `gammaC ν ≠ 0`), `neretinTrapezoidRHS` equals `dotsenkoFateevPaperRHS`. -/
theorem neretinTrapezoidRHS_self {n : ℕ} (hn : 1 ≤ n)
    (σ τ : Fin (n + 1 - n) → FieldExponent) {ν : FieldExponent} (hν : gammaC ν ≠ 0)
    (θ : (j : Fin (n - n)) → Fin (n + j.1) → FieldExponent) :
    neretinTrapezoidRHS n n σ τ ν θ =
      dotsenkoFateevPaperRHS n (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν := by
  rw [neretinTrapezoidRHS_def hn le_rfl, dotsenkoFateevPaperRHS_def, dotsenkoFateevRHS_def]
  have hsum : (∑ j : Fin (n - n), ∑ α : Fin (n + j.1), (θ j α).diff) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ False.elim (by have := j.isLt; omega)
  have hprod_theta : (∏ j : Fin (n - n), ∏ α : Fin (n + j.1), gammaC (θ j α)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.isLt; omega)
  have hpi_exp : n * (n + 1) / 2 - n * (n - 1) / 2 = n := by
    have hmul : n * (n + 1) = n * (n - 1) + 2 * n := by
      cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  have hprod_last :
      (∏ j : Fin (n + 1 - n), gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
        if hj : j.1 = 0 then (n - 1) • ν
        else ∑ α : Fin (n + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)) =
      gammaC (σ ⟨0, by omega⟩) * gammaC (τ ⟨0, by omega⟩) /
        gammaC (σ ⟨0, by omega⟩ + τ ⟨0, by omega⟩ + (n - 1) • ν) := by
    rw [Finset.prod_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; exact False.elim (hb (by ext; omega))
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hsum, add_zero, hpi_exp, Finset.Icc_self, Finset.prod_singleton, hprod_theta, hprod_last]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  rw [prod_Ico_one_trapezoid_eq (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν hν,
    mul_comm (((k + 1) * k / 2 : ℕ) : ℤ)]
  ring

/-- Convergence predicate (`\label{eq:ds-convergence-1}`–`\label{eq:ds-convergence-3}`) for the
extended Dotsenko–Fateev–Aomoto integral in terms of `FieldExponent.floor`. -/
def IsDotsenkoFateevConv (n : ℕ) (σ τ θ : FieldExponent) : Prop :=
  1 ≤ n ∧ 0 < σ.floor ∧ 0 < τ.floor ∧ -(1 / (n : ℝ)) < θ.floor ∧
    0 < (σ + (n - 1) • θ).floor ∧ 0 < (τ + (n - 1) • θ).floor ∧
    (σ + τ + (n - 1) • θ).floor < 1 ∧ (σ + τ + (2 * (n - 1)) • θ).floor < 1

@[simp, grind =]
theorem isDotsenkoFateevConv_iff (n : ℕ) (σ τ θ : FieldExponent) :
    IsDotsenkoFateevConv n σ τ θ ↔
      1 ≤ n ∧ 0 < σ.floor ∧ 0 < τ.floor ∧ -(1 / (n : ℝ)) < θ.floor ∧
        0 < (σ + (n - 1) • θ).floor ∧ 0 < (τ + (n - 1) • θ).floor ∧
        (σ + τ + (n - 1) • θ).floor < 1 ∧ (σ + τ + (2 * (n - 1)) • θ).floor < 1 := Iff.rfl

/-- `IsNeretinTrapezoidConv n n` implies `IsDotsenkoFateevConv n`. -/
theorem isDotsenkoFateevConv_of_trapezoid {n : ℕ}
    {σ τ : Fin (n + 1 - n) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - n)) → Fin (n + j.1) → FieldExponent}
    (h : IsNeretinTrapezoidConv n n σ τ ν θ) :
    IsDotsenkoFateevConv n (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν := by
  obtain ⟨⟨hn, _, hσ, hτ, _, _⟩, hν, _, hsum⟩ := h
  have hσ0 := hσ ⟨0, by omega⟩; have hτ0 := hτ ⟨0, by omega⟩; have hsum0 := hsum (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) ≤ (n - 1 : ℕ) := Nat.cast_nonneg _
  refine ⟨hn, hσ0, hτ0, lt_trans (neg_lt_zero.mpr (one_div_pos.mpr hn_pos)) hν, ?_, ?_, ?_, hsum0⟩
  · rw [FieldExponent.floor_add, FieldExponent.floor_nsmul]; linarith [mul_nonneg hn1 hν.le]
  · rw [FieldExponent.floor_add, FieldExponent.floor_nsmul]; linarith [mul_nonneg hn1 hν.le]
  · rw [FieldExponent.floor_add, FieldExponent.floor_nsmul] at hsum0 ⊢
    have hmul : ((n - 1 : ℕ) : ℝ) * ν.floor ≤ ((2 * (n - 1) : ℕ) : ℝ) * ν.floor := by
      push_cast; nlinarith
    linarith

/-- Classical complex-parameter Dotsenko–Fateev integrand (`eq:df`) on `Fin n → ℂ`. -/
noncomputable def dotsenkoFateevClassicalIntegrand (n : ℕ) (σ τ θ : ℂ) (z : Fin n → ℂ) : ℂ :=
  (∏ k : Fin n, (‖z k‖ : ℂ) ^ (2 * σ - 2) * (‖1 - z k‖ : ℂ) ^ (2 * τ - 2)) *
    (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (‖z k - z l‖ : ℂ) ^ (4 * θ))

/-- Unfolding identity for `dotsenkoFateevClassicalIntegrand`. -/
theorem dotsenkoFateevClassicalIntegrand_def (n : ℕ) (σ τ θ : ℂ) (z : Fin n → ℂ) :
    dotsenkoFateevClassicalIntegrand n σ τ θ z =
      (∏ k : Fin n, (‖z k‖ : ℂ) ^ (2 * σ - 2) * (‖1 - z k‖ : ℂ) ^ (2 * τ - 2)) *
        (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, (‖z k - z l‖ : ℂ) ^ (4 * θ)) := rfl

@[simp, grind =]
theorem dotsenkoFateevClassicalIntegrand_zero (σ τ θ : ℂ) (z : Fin 0 → ℂ) :
    dotsenkoFateevClassicalIntegrand 0 σ τ θ z = 1 := by
  rw [dotsenkoFateevClassicalIntegrand_def]; simp

@[simp, grind =]
theorem dotsenkoFateevClassicalIntegrand_one (σ τ θ : ℂ) (z : Fin 1 → ℂ) :
    dotsenkoFateevClassicalIntegrand 1 σ τ θ z =
      (‖z 0‖ : ℂ) ^ (2 * σ - 2) * (‖1 - z 0‖ : ℂ) ^ (2 * τ - 2) := by
  rw [dotsenkoFateevClassicalIntegrand_def]; simp

/-- Measurability of `z ↦ dotsenkoFateevClassicalIntegrand n σ τ θ z` on `Fin n → ℂ`. -/
theorem measurable_dotsenkoFateevClassicalIntegrand (n : ℕ) (σ τ θ : ℂ) :
    Measurable (dotsenkoFateevClassicalIntegrand n σ τ θ) := by
  rw [show dotsenkoFateevClassicalIntegrand n σ τ θ = _ from
    funext (dotsenkoFateevClassicalIntegrand_def n σ τ θ)]
  refine (Finset.measurable_prod Finset.univ fun k _ ↦
    ((measurable_cpow_const_left (2 * σ - 2)).comp
        (continuous_ofReal.comp (continuous_norm.comp (continuous_apply k))).measurable).mul
      ((measurable_cpow_const_left (2 * τ - 2)).comp
        (continuous_ofReal.comp
          (continuous_norm.comp (continuous_const.sub (continuous_apply k)))).measurable)).mul ?_
  exact Finset.measurable_prod Finset.univ fun k _ ↦ Finset.measurable_prod (Finset.Ioi k)
    fun l _ ↦ (measurable_cpow_const_left (4 * θ)).comp (continuous_ofReal.comp
      (continuous_norm.comp ((continuous_apply k).sub (continuous_apply l)))).measurable

/-- Modulus of `dotsenkoFateevClassicalIntegrand` away from `0`, `1`, and diagonals. -/
theorem norm_dotsenkoFateevClassicalIntegrand {n : ℕ} (σ τ θ : ℂ) {z : Fin n → ℂ}
    (hz0 : ∀ k, z k ≠ 0) (hz1 : ∀ k, z k ≠ 1) (hzz : ∀ k l, k < l → z k ≠ z l) :
    ‖dotsenkoFateevClassicalIntegrand n σ τ θ z‖ =
      (∏ k : Fin n, ‖z k‖ ^ (2 * σ.re - 2) * ‖1 - z k‖ ^ (2 * τ.re - 2)) *
        (∏ k : Fin n, ∏ l ∈ Finset.Ioi k, ‖z k - z l‖ ^ (4 * θ.re)) := by
  rw [dotsenkoFateevClassicalIntegrand_def, norm_mul, norm_prod, norm_prod]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr (hz0 k)),
      norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz1 k).symm))]
    simp [sub_re, mul_re]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [norm_prod]; refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [norm_cpow_eq_rpow_re_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hzz k l (Finset.mem_Ioi.mp hl))))]
    simp [mul_re]

private lemma norm_cpow_two_mul_eq_fieldPow_ofComplex {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    (‖w‖ : ℂ) ^ (2 * c) = fieldPow w (FieldExponent.ofComplex c) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw_pos.ne'
  have h2 : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos hw_pos).ne'
  rw [fieldPow_ofComplex_of_ne_zero hw, cpow_def_of_ne_zero h1, cpow_def_of_ne_zero h2,
    ← ofReal_log hw_pos.le, ← ofReal_log (sq_nonneg ‖w‖), Real.log_pow]
  congr 1; push_cast; ring

private lemma ae_fin_complex_nondegenerate (n : ℕ) :
    ∀ᵐ z : Fin n → ℂ, (∀ k, z k ≠ 0) ∧ (∀ k, z k ≠ 1) ∧ (∀ k l, k < l → z k ≠ z l) := by
  have h0 : ∀ᵐ z : Fin n → ℂ, ∀ k : Fin n, z k ≠ 0 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun k ↦ Measure.ae_eval_ne (fun _ : Fin n ↦ (volume : Measure ℂ)) k 0
  have h1 : ∀ᵐ z : Fin n → ℂ, ∀ k : Fin n, z k ≠ 1 := by
    rw [volume_pi]
    exact ae_all_iff.mpr fun k ↦ Measure.ae_eval_ne (fun _ : Fin n ↦ (volume : Measure ℂ)) k 1
  have hdiag : ∀ᵐ z : Fin n → ℂ, ∀ k l : Fin n, k < l → z k ≠ z l := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l
    by_cases hkl : k < l
    · refine Eventually.mono ?_ (fun _ hz _ ↦ hz)
      let L : (Fin n → ℂ) →ₗ[ℝ] ℂ :=
        (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ -
          (LinearMap.proj l : (Fin n → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ
      have hker : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
        have hmem : Pi.single k (1 : ℂ) ∈ LinearMap.ker L := htop ▸ trivial
        rw [LinearMap.mem_ker] at hmem; simp [L, hkl.ne'] at hmem
      have hvol : volume (LinearMap.ker L : Set (Fin n → ℂ)) = 0 := by
        rw [volume_pi]; exact Measure.addHaar_submodule _ L.ker hker
      rw [ae_iff]; convert hvol using 2; ext z; simp [L, LinearMap.mem_ker, sub_eq_zero]
    · exact Eventually.of_forall fun _ h ↦ False.elim (hkl h)
  exact h0.and (h1.and hdiag)

/-- Almost-everywhere equality between `dotsenkoFateevClassicalIntegrand n σ τ θ` and
`dotsenkoFateevIntegrand n` at diagonal complex exponents. -/
theorem dotsenkoFateevClassicalIntegrand_eq_ofComplex_ae (n : ℕ) (σ τ θ : ℂ) :
    dotsenkoFateevClassicalIntegrand n σ τ θ =ᵐ[volume]
      dotsenkoFateevIntegrand n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) := by
  filter_upwards [ae_fin_complex_nondegenerate n] with z ⟨hz0, hz1, hzz⟩
  rw [dotsenkoFateevClassicalIntegrand_def, dotsenkoFateevIntegrand_def]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show 2 * σ - 2 = 2 * (σ - 1) by ring, show 2 * τ - 2 = 2 * (τ - 1) by ring,
      norm_cpow_two_mul_eq_fieldPow_ofComplex (hz0 k),
      norm_cpow_two_mul_eq_fieldPow_ofComplex (sub_ne_zero.mpr (hz1 k).symm),
      FieldExponent.ofComplex_sub, FieldExponent.ofComplex_sub, ← FieldExponent.unit_def]
  · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l hl ↦ ?_
    have hkln : z k - z l ≠ 0 := sub_ne_zero.mpr (hzz k l (Finset.mem_Ioi.mp hl))
    have h2θ : FieldExponent.ofComplex (2 * θ) = (2 : ℕ) • FieldExponent.ofComplex θ := by
      ext <;> simp
    rw [show 4 * θ = 2 * (2 * θ) by ring, norm_cpow_two_mul_eq_fieldPow_ofComplex hkln, h2θ]

/-- The classical complex-parameter Dotsenko–Fateev integral $S_n^{\mathbb{C}}(\sigma, \tau;
\theta)$ (`eq:df`). -/
noncomputable def dotsenkoFateevClassicalIntegral (n : ℕ) (σ τ θ : ℂ) : ℂ :=
  ∫ z : Fin n → ℂ, dotsenkoFateevClassicalIntegrand n σ τ θ z

/-- Unfolding identity for `dotsenkoFateevClassicalIntegral`. -/
theorem dotsenkoFateevClassicalIntegral_def (n : ℕ) (σ τ θ : ℂ) :
    dotsenkoFateevClassicalIntegral n σ τ θ =
      ∫ z : Fin n → ℂ, dotsenkoFateevClassicalIntegrand n σ τ θ z := rfl

@[simp, grind =]
theorem dotsenkoFateevClassicalIntegral_zero (σ τ θ : ℂ) :
    dotsenkoFateevClassicalIntegral 0 σ τ θ = 1 := by
  rw [dotsenkoFateevClassicalIntegral_def]; simp_rw [dotsenkoFateevClassicalIntegrand_zero]
  rw [integral_const, measureReal_def, Measure.volume_pi_eq_dirac, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Identification of `dotsenkoFateevClassicalIntegral` with `dotsenkoFateevIntegral` at
diagonal complex exponents `FieldExponent.ofComplex`. -/
theorem dotsenkoFateevClassicalIntegral_eq (n : ℕ) (σ τ θ : ℂ) :
    dotsenkoFateevClassicalIntegral n σ τ θ =
      dotsenkoFateevIntegral n (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ)
        (FieldExponent.ofComplex θ) :=
  integral_congr_ae (dotsenkoFateevClassicalIntegrand_eq_ofComplex_ae n σ τ θ)

@[simp, grind =]
theorem dotsenkoFateevClassicalIntegral_one (σ τ θ : ℂ) :
    dotsenkoFateevClassicalIntegral 1 σ τ θ =
      (π : ℂ) * betaC (FieldExponent.ofComplex σ) (FieldExponent.ofComplex τ) := by
  rw [dotsenkoFateevClassicalIntegral_eq, dotsenkoFateevIntegral_one]

/-! ### 3. Non-vacuity and sign-discrepancy witnesses -/

private lemma witnessSpin_floor : (⟨5 / 8, 1⟩ : FieldExponent).floor = 1 / 8 := by
  rw [FieldExponent.floor_eq_fst_sub]; norm_num

/-- Concrete nonzero-spin witness inhabiting `IsNeretinTrapezoidConv` for `m = 2`, `n = 3`. -/
theorem isNeretinTrapezoidConv_nonzeroSpin_witness :
    IsNeretinTrapezoidConv 2 3 (fun _ ↦ ⟨5 / 8, 1⟩) (fun _ ↦ ⟨5 / 8, 1⟩)
      ⟨5 / 8, 1⟩ (fun _ _ ↦ ⟨5 / 8, 1⟩) := by
  refine ⟨⟨by norm_num, by norm_num, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun j ↦ ?_⟩,
      ?_, ?_, fun _ ↦ ?_⟩
  · rw [witnessSpin_floor]; norm_num
  · rw [witnessSpin_floor]; norm_num
  · rw [witnessSpin_floor]; norm_num
  · rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, witnessSpin_floor]
    have hj0 : j.1 = 0 := by omega
    rw [hj0]; norm_num
  · rw [witnessSpin_floor]; norm_num
  · rw [FieldExponent.floor_nsmul, witnessSpin_floor]; norm_num
  · rw [FieldExponent.floor_add, FieldExponent.floor_add, FieldExponent.floor_nsmul,
      witnessSpin_floor]; norm_num

/-- Concrete nonzero-spin witness inhabiting `IsDotsenkoFateevConv` for `n = 2`. -/
theorem isDotsenkoFateevConv_nonzeroSpin_witness :
    IsDotsenkoFateevConv 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [FieldExponent.floor_add, FieldExponent.floor_nsmul, witnessSpin_floor] <;> norm_num

/-- Discrepancy witness for `arXiv:2212.09112`, Eq.: at `n = 2` and
`σ = τ = θ = ⟨5 / 8, 1⟩`, `dotsenkoFateevRHS ≠ 0` while `dotsenkoFateevPaperRHS` differs from
`dotsenkoFateevRHS` by `-1`. -/
theorem dotsenkoFateevPaperRHS_ne_dotsenkoFateevRHS_witness :
    dotsenkoFateevPaperRHS 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ≠
      dotsenkoFateevRHS 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ := by
  have hne : dotsenkoFateevRHS 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ≠ 0 := by
    rw [dotsenkoFateevRHS_def]
    refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 2))
      (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (mul_ne_zero ?_ ?_) <;>
      refine gammaC_ne_zero_of_floor_mem_Ioo ?_ ?_ <;>
      simp only [FieldExponent.floor_add, FieldExponent.floor_nsmul, witnessSpin_floor] <;>
      fin_cases j <;> norm_num
  rw [dotsenkoFateevPaperRHS_def]
  intro h
  have hneg : (-1 : ℂ) * dotsenkoFateevRHS 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ =
      dotsenkoFateevRHS 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ := by simpa using h
  have h2 : (2 : ℂ) * dotsenkoFateevRHS 2 ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ ⟨5 / 8, 1⟩ = 0 := by
    linear_combination -hneg
  exact (mul_ne_zero (by norm_num) hne) h2

end Papers.arxiv_2212_09112
