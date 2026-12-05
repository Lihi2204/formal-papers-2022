module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2202_09900.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Moment Generating Function, Formal Power Series, and Integration by Parts for `arXiv:2202.09900`

Formalizes the analytic and formal-power-series moment generating function identities and the
integration-by-parts mixed recurrence from Ekhad and Zeilberger (`arXiv:2202.09900`, lines 95–128):

1. **Analytic MGF** (`integral_exp_dot_multivariateGaussian`):
   `∫ x, exp (∑ i, t i * x i) ∂(multivariateGaussian 0 C) = exp (1/2 * (t ⬝ᵥ C *ᵥ t))` for
   `C.PosSemidef`.
2. **Stein's Mixed Recurrence** (`symMixedMoment_mixed_recurrence`, `mixedMoment_mixed_recurrence`):
   - `symMixedMoment_mixed_recurrence`: `M_C^{sym}(m + e_r) = ∑_j C_{rj} m_j M_C^{sym}(m - e_j)`
     for any symmetric matrix `C` over any commutative semiring `R`.
   - `mixedMoment_mixed_recurrence`: `M_C(m + e_r) = ∑_j C_{rj} m_j M_C(m - e_j)` for any
     positive-semidefinite real matrix `C`.
3. **Formal MGF & Power-Series Expansion** (`mvExpQuad`, `pderiv_mvExpQuad`,
   `coeff_mvExpQuad_eq_symMixedMoment_div_factorial`, `prod_succ_le_pow_max`):
   `exp (1/2 * ∑_{i,j} t_i C_{ij} t_j) = ∑_m M_C^{sym}(m) * t^m / ∏_i m_i !` in
   `MvPowerSeries (Fin k) R` for any `ℚ`-algebra `R` and symmetric matrix `C`, together with the
   `∏_i (m_i + 1) ≤ (M + 1)^k` grid-size bound and the `k = 4`, `(3,3,3,3)` evaluation example.
4. **Integration by Parts & Inverse-Covariance Recurrence**
   (`integral_partial_mul_density_eq_zero`, `mixedMoment_inv_recurrence`):
   `∫ ∂_{x_r}(x^m f_C(x)) dx = 0` and
   `m_r M_C(m - e_r) = ∑_j (C⁻¹)_{rj} M_C(m + e_j)` for `C.PosDef`.

## Source correspondence

- `main.tex`: lines 95–118 (MGF, formal power series, `O(M^k)`
  grid count, `(3,3,3,3)` generic 4D example) and lines 119–128 (integration by parts and mixed
  recurrence).

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators MatrixOrder Nat Real

namespace Papers.arxiv_2202_09900

/-! ### 1. Analytic Moment Generating Function of Centered Multivariate Normals -/

/-- **Analytic Moment Generating Function**: for any positive-semidefinite covariance matrix
`C : Matrix (Fin k) (Fin k) ℝ` and any `t : Fin k → ℝ`,
`∫ x, exp (∑ i, t i * x i) ∂(multivariateGaussian 0 C) = exp (1/2 * (t ⬝ᵥ C *ᵥ t))`. -/
theorem integral_exp_dot_multivariateGaussian {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) (t : Fin k → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin k), Real.exp (∑ i : Fin k, t i * x i)
      ∂(multivariateGaussian 0 C) = Real.exp ((1 / 2 : ℝ) * (t ⬝ᵥ C.mulVec t)) := by
  let R : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt C
  have hR_symm : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hR_sq : R * R = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) R
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin k))).map L = multivariateGaussian 0 C :=
    (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt C).symm
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (R.mulVec t)
  have hlin (x : EuclideanSpace ℝ (Fin k)) :
      (∑ i : Fin k, t i * (L x) i) = ∑ j : Fin k, w j * x j := by
    have hLx (i : Fin k) : (L x) i = ∑ j : Fin k, R i j * x j :=
      Matrix.toEuclideanCLM_apply_apply R x i
    simp_rw [hLx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, Matrix.mulVec, dotProduct, hR_symm.apply j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun x : EuclideanSpace ℝ (Fin k) ↦ Real.exp (∑ i : Fin k, t i * (L x) i)) =
      fun x ↦ Real.exp (∑ j : Fin k, w j * x j) := by
    ext x; exact congrArg Real.exp (hlin x)
  rw [hrew, ← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have hprod_fn : (fun x : Fin k → ℝ ↦ Real.exp (∑ j : Fin k, w j * (WithLp.toLp 2 x) j)) =
      fun x : Fin k → ℝ ↦ ∏ j : Fin k, Real.exp (w j * x j) := by
    ext x; simp [Real.exp_sum]
  dsimp only [Function.comp_def]
  rw [hprod_fn]
  have hpi_prod :
      ∫ x : Fin k → ℝ, (∏ j : Fin k, Real.exp (w j * x j)) ∂(Measure.pi fun _ : Fin k ↦
          gaussianReal 0 1) =
        ∏ j : Fin k, ∫ x : ℝ, Real.exp (w j * x) ∂(gaussianReal 0 1) :=
    integral_fintype_prod_eq_prod (f := fun j (z : ℝ) ↦ Real.exp (w j * z))
  rw [hpi_prod]
  have h1d (j : Fin k) : ∫ x : ℝ, Real.exp (w j * x) ∂(gaussianReal 0 1) =
      Real.exp ((1 / 2 : ℝ) * w j ^ 2) := by
    have hlaw : HasLaw id (gaussianReal (0 : ℝ) 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hmgf := mgf_gaussianReal hlaw (w j)
    simp only [mgf, id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
    rw [hmgf]
    congr 1; ring
  simp_rw [h1d, ← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  calc ∑ j : Fin k, w j ^ 2
      = ∑ j : Fin k, (R *ᵥ t) j * (R *ᵥ t) j := Finset.sum_congr rfl fun j _ ↦ by
        simp [w, sq]
    _ = (R *ᵥ t) ⬝ᵥ (R *ᵥ t) := rfl
    _ = (t ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ t) := by nth_rw 1 [← Matrix.vecMul_transpose]
    _ = (t ᵥ* R) ⬝ᵥ (R *ᵥ t) := by nth_rw 1 [hR_symm.eq]
    _ = t ⬝ᵥ (R * R) *ᵥ t := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = t ⬝ᵥ C *ᵥ t := by rw [hR_sq]

/-! ### 2. Stein's Mixed Recurrence via Non-Dependent `Fin k × ℕ` Finsets -/

private def momBox {k : ℕ} (m : Fin k → ℕ) : Finset (Fin k × ℕ) :=
  Finset.univ.sigma (fun i ↦ Finset.range (m i)) |>.map
    ⟨fun p ↦ (p.1, p.2), by rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; cases h; rfl⟩

private lemma mem_momBox {k : ℕ} {m : Fin k → ℕ} {p : Fin k × ℕ} :
    p ∈ momBox m ↔ p.2 < m p.1 := by
  rcases p with ⟨i, j⟩
  simp only [momBox, mem_map, mem_sigma, mem_univ, mem_range, true_and, Sigma.exists]
  constructor
  · rintro ⟨a, b, hb, h⟩; cases h; exact hb
  · intro hj; exact ⟨i, j, hj, rfl⟩

private def momIdxBoxEquiv {k : ℕ} (m : Fin k → ℕ) :
    (Finset.univ : Finset (MomIdx m)) ≃ (momBox m) where
  toFun p := ⟨(p.1.1, (p.1.2 : ℕ)), mem_momBox.mpr p.1.2.isLt⟩
  invFun q := ⟨⟨q.1.1, ⟨q.1.2, mem_momBox.mp q.2⟩⟩, mem_univ _⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl

private lemma blockCovWeight_comm {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) {m : Fin k → ℕ} (u v : MomIdx m) :
    blockCovWeight C ({u, v} : Finset (MomIdx m)) = blockCovWeight C {v, u} := by
  rw [Finset.pair_comm]

private lemma sum_isPairing_weight_bij {α β R : Type*} [DecidableEq α] [DecidableEq β]
    [CommSemiring R] :
    ∀ (n : ℕ) (s : Finset α) (t : Finset β), #s = n → ∀ (e : s ≃ t)
      (w₁ : Finset α → R) (w₂ : Finset β → R),
      (∀ u v : α, w₁ {u, v} = w₁ {v, u}) →
      (∀ x y : β, w₂ {x, y} = w₂ {y, x}) →
      (∀ u v : s, (u : α) ≠ v → w₁ {u.1, v.1} = w₂ {(e u).1, (e v).1}) →
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing), ∏ B ∈ P.parts, w₁ B) =
        ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition t ↦ Q.IsPairing), ∏ B ∈ Q.parts, w₂ B
  | 0, s, t, hs, e, _, _, _, _, _ => by
      obtain rfl : s = ∅ := Finset.card_eq_zero.mp hs
      obtain rfl : t = ∅ := Finset.card_eq_zero.mp (by simpa using (Fintype.card_congr e).symm)
      have huniq₁ : (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsPairing) =
          {Finpartition.empty _} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hP : P = Finpartition.empty _ := by
          ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
        exact ⟨fun _ ↦ hP, fun h ↦ h ▸ by rw [Finpartition.isPairing_iff]; intro B hB; simp at hB⟩
      have huniq₂ : (Finset.univ.filter fun Q : Finpartition (∅ : Finset β) ↦ Q.IsPairing) =
          {Finpartition.empty _} := by
        ext Q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hQ : Q = Finpartition.empty _ := by
          ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
        exact ⟨fun _ ↦ hQ, fun h ↦ h ▸ by rw [Finpartition.isPairing_iff]; intro B hB; simp at hB⟩
      rw [huniq₁, huniq₂]; simp
  | 1, s, t, hs, e, _, _, _, _, _ => by
      have ht : #t = 1 := by simpa [hs] using (Fintype.card_congr e).symm
      rw [Finset.filter_eq_empty_iff.mpr fun _ _ ↦
          Finpartition.not_isPairing_of_not_even (hs ▸ by decide),
        Finset.filter_eq_empty_iff.mpr fun _ _ ↦
          Finpartition.not_isPairing_of_not_even (ht ▸ by decide),
        Finset.sum_empty, Finset.sum_empty]
  | n + 2, s, t, hs, e, w₁, w₂, hsym₁, hsym₂, hw => by
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      let x := hne.choose; have hx : x ∈ s := hne.choose_spec
      let x' := (e ⟨x, hx⟩).1; have hx' : x' ∈ t := (e ⟨x, hx⟩).2
      rw [Finpartition.sum_filter_isPairing_eq_sum_erase hx w₁,
        Finpartition.sum_filter_isPairing_eq_sum_erase hx' w₂]
      refine Finset.sum_bij (fun y hy ↦ (e ⟨y, mem_of_mem_erase hy⟩).1) ?_ ?_ ?_ ?_
      · exact fun y hy ↦ mem_erase.mpr ⟨fun hEq ↦ (mem_erase.mp hy).1
          (congrArg Subtype.val (e.injective (Subtype.ext hEq))),
          (e ⟨y, mem_of_mem_erase hy⟩).2⟩
      · exact fun _ _ _ _ hEq ↦ congrArg Subtype.val (e.injective (Subtype.ext hEq))
      · intro z hz
        refine ⟨(e.symm ⟨z, mem_of_mem_erase hz⟩).1, mem_erase.mpr ⟨fun hEq ↦ ?_,
          (e.symm ⟨z, mem_of_mem_erase hz⟩).2⟩, by simp⟩
        have h2 := congrArg (fun u ↦ (e u).1)
          (Subtype.ext hEq : e.symm ⟨z, mem_of_mem_erase hz⟩ = ⟨x, hx⟩)
        exact (mem_erase.mp hz).1 (by simpa using h2)
      · intro y hy
        have hy_ne_x : x ≠ y := (mem_erase.mp hy).1.symm
        have hy'_ne_x' : x' ≠ (e ⟨y, mem_of_mem_erase hy⟩).1 := fun h ↦
          hy_ne_x (congrArg Subtype.val (e.injective (Subtype.ext h)))
        rw [hw ⟨x, hx⟩ ⟨y, mem_of_mem_erase hy⟩ hy_ne_x]
        congr 1
        let e' : ((s.erase x).erase y) ≃ ((t.erase x').erase (e ⟨y, mem_of_mem_erase hy⟩).1) :=
          { toFun u := ⟨(e ⟨u.1, mem_of_mem_erase (mem_of_mem_erase u.2)⟩).1,
              mem_erase.mpr ⟨fun h ↦ (mem_erase.mp u.2).1
                (congrArg Subtype.val (e.injective (Subtype.ext h))),
              mem_erase.mpr ⟨fun h ↦ (mem_erase.mp (mem_of_mem_erase u.2)).1
                (congrArg Subtype.val (e.injective (Subtype.ext h))), (e ⟨u.1, _⟩).2⟩⟩⟩
            invFun v := ⟨(e.symm ⟨v.1, mem_of_mem_erase (mem_of_mem_erase v.2)⟩).1,
              mem_erase.mpr ⟨fun h ↦ (mem_erase.mp v.2).1 (by
                simpa using congrArg (fun w ↦ (e w).1)
                  (Subtype.ext h : e.symm ⟨v.1, _⟩ = ⟨y, mem_of_mem_erase hy⟩)),
              mem_erase.mpr ⟨fun h ↦ (mem_erase.mp (mem_of_mem_erase v.2)).1 (by
                simpa using congrArg (fun w ↦ (e w).1)
                  (Subtype.ext h : e.symm ⟨v.1, _⟩ = ⟨x, hx⟩)),
                (e.symm ⟨v.1, _⟩).2⟩⟩⟩
            left_inv _ := Subtype.ext (by simp)
            right_inv _ := Subtype.ext (by simp) }
        exact sum_isPairing_weight_bij n _ _
          (by rw [card_erase_of_mem hy, card_erase_of_mem hx, hs]; omega) e' w₁ w₂ hsym₁ hsym₂
          fun u v huv ↦ hw ⟨u.1, mem_of_mem_erase (mem_of_mem_erase u.2)⟩
            ⟨v.1, mem_of_mem_erase (mem_of_mem_erase v.2)⟩ huv

private def boxWeight {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) (B : Finset (Fin k × ℕ)) : R :=
  let S := B.image fun p ↦ toLex p
  if h : S.Nonempty then C (ofLex (S.min' h)).1 (ofLex (S.max' h)).1 else 1

private lemma boxWeight_comm {R : Type*} [CommSemiring R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) (u v : Fin k × ℕ) :
    boxWeight C ({u, v} : Finset (Fin k × ℕ)) = boxWeight C {v, u} := by
  rw [Finset.pair_comm]

private lemma boxWeight_pair {R : Type*} [CommSemiring R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm)
    {u v : Fin k × ℕ} (huv : u ≠ v) :
    boxWeight C ({u, v} : Finset (Fin k × ℕ)) = C u.1 v.1 := by
  rw [boxWeight]
  have hS : (({u, v} : Finset (Fin k × ℕ)).image toLex) = {toLex u, toLex v} := by simp
  have hne : ({toLex u, toLex v} : Finset (Fin k ×ₗ ℕ)).Nonempty :=
    ⟨toLex u, mem_insert_self _ _⟩
  simp_rw [hS]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  rcases lt_trichotomy (toLex u) (toLex v) with hlt | heq | hgt
  · rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton,
      min_eq_left hlt.le, Finset.max'_insert _ _ (Finset.singleton_nonempty _),
      Finset.max'_singleton, max_eq_right hlt.le]
    rfl
  · exact (huv (toLex.injective heq)).elim
  · rw [Finset.min'_insert _ _ (Finset.singleton_nonempty _), Finset.min'_singleton,
      min_eq_right hgt.le, Finset.max'_insert _ _ (Finset.singleton_nonempty _),
      Finset.max'_singleton, max_eq_left hgt.le]
    exact hCsym.apply u.1 v.1

private lemma symMixedMoment_eq_sum_momBox {R : Type*} [CommSemiring R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) (m : Fin k → ℕ) :
    symMixedMoment C m =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (momBox m) ↦ P.IsPairing),
        ∏ B ∈ P.parts, boxWeight C B := by
  classical
  rw [symMixedMoment_def]
  refine sum_isPairing_weight_bij (Finset.univ : Finset (MomIdx m)).card Finset.univ (momBox m)
    rfl (momIdxBoxEquiv m) (blockCovWeight C) (boxWeight C)
    (blockCovWeight_comm C) (boxWeight_comm C) ?_
  intro u v huv
  have huv1 : u.1 ≠ v.1 := huv
  have he_ne : (momIdxBoxEquiv m u).1 ≠ (momIdxBoxEquiv m v).1 := fun h ↦
    huv1 (congrArg Subtype.val ((momIdxBoxEquiv m).injective (Subtype.ext h)))
  rw [blockCovWeight_pair hCsym huv1, boxWeight_pair hCsym he_ne]
  rfl

private def boxEraseEquiv {k : ℕ} (m : Fin k → ℕ) (r : Fin k) (y : Fin k × ℕ)
    (hy : y ∈ momBox m) :
    (((momBox (Function.update m r (m r + 1))).erase (r, m r)).erase y) ≃
      (momBox (Function.update m y.1 (m y.1 - 1))) where
  toFun p :=
    have hp_mem : p.1 ∈ momBox (Function.update m r (m r + 1)) :=
      mem_of_mem_erase (mem_of_mem_erase p.2)
    have hp_ne_x₀ : p.1 ≠ (r, m r) := (mem_erase.mp (mem_of_mem_erase p.2)).1
    have hp_ne_y : p.1 ≠ y := (mem_erase.mp p.2).1
    have hp_lt_m : p.1.2 < m p.1.1 := by
      have h1 := mem_momBox.mp hp_mem
      by_cases hr : p.1.1 = r
      · rw [hr, Function.update_self] at h1
        have hne : p.1.2 ≠ m r := fun h ↦ hp_ne_x₀ (Prod.ext hr h)
        rw [hr]; omega
      · rwa [Function.update_of_ne hr] at h1
    if h : p.1.1 = y.1 then
      if hj : p.1.2 < y.2 then
        ⟨(y.1, p.1.2), mem_momBox.mpr (by
          rw [Function.update_self]
          have hy_lt : y.2 < m y.1 := mem_momBox.mp hy
          omega)⟩
      else
        ⟨(y.1, p.1.2 - 1), mem_momBox.mpr (by
          rw [Function.update_self]
          have hne : p.1.2 ≠ y.2 := fun heq ↦ hp_ne_y (Prod.ext h heq)
          have hp_lt' : p.1.2 < m y.1 := h ▸ hp_lt_m
          have hy_lt : y.2 < m y.1 := mem_momBox.mp hy
          omega)⟩
    else
      ⟨p.1, mem_momBox.mpr (by rw [Function.update_of_ne h]; exact hp_lt_m)⟩
  invFun q :=
    have hy_lt : y.2 < m y.1 := mem_momBox.mp hy
    let z : Fin k × ℕ := (q.1.1, if q.1.1 = y.1 ∧ y.2 ≤ q.1.2 then q.1.2 + 1 else q.1.2)
    have hz_lt_m : z.2 < m z.1 := by
      have hq := mem_momBox.mp q.2
      by_cases h : q.1.1 = y.1
      · simp only [z, h, true_and] at hq ⊢
        rw [Function.update_self] at hq
        split_ifs <;> omega
      · simp only [z, h, false_and, ↓reduceIte]
        rwa [Function.update_of_ne h] at hq
    have hz_mem : z ∈ momBox (Function.update m r (m r + 1)) := by
      rw [mem_momBox]
      by_cases hr : z.1 = r
      · rw [hr, Function.update_self]
        exact Nat.lt_succ_of_lt (hr ▸ hz_lt_m)
      · rw [Function.update_of_ne hr]
        exact hz_lt_m
    have hz_ne_x₀ : z ≠ (r, m r) := fun heq ↦ by
      have h1 : z.1 = r := congrArg Prod.fst heq
      have h2 : z.2 = m r := congrArg Prod.snd heq
      have hlt : z.2 < m r := h1 ▸ hz_lt_m
      omega
    have hz_ne_y : z ≠ y := fun heq ↦ by
      have h1 : z.1 = y.1 := congrArg Prod.fst heq
      have h2 : z.2 = y.2 := congrArg Prod.snd heq
      have h1' : q.1.1 = y.1 := h1
      simp only [z, h1', true_and] at h2
      split_ifs at h2 with hle <;> omega
    ⟨z, mem_erase.mpr ⟨hz_ne_y, mem_erase.mpr ⟨hz_ne_x₀, hz_mem⟩⟩⟩
  left_inv p := by
    apply Subtype.ext
    have hp_ne_y : p.1 ≠ y := (mem_erase.mp p.2).1
    dsimp only
    by_cases h : p.1.1 = y.1
    · have hne : p.1.2 ≠ y.2 := fun heq ↦ hp_ne_y (Prod.ext h heq)
      by_cases hj : p.1.2 < y.2
      · simp only [h, ↓reduceDIte, hj]
        refine Prod.ext h.symm ?_
        dsimp only
        have hnot : ¬ y.2 ≤ p.1.2 := not_le.mpr hj
        simp [hnot]
      · simp only [h, ↓reduceDIte, hj]
        refine Prod.ext h.symm ?_
        dsimp only
        have hle : y.2 ≤ p.1.2 - 1 := by omega
        have hadd : p.1.2 - 1 + 1 = p.1.2 := by omega
        simp [hle, hadd]
    · simp only [h, ↓reduceDIte]
      refine Prod.ext rfl ?_
      dsimp only
      simp
  right_inv q := by
    apply Subtype.ext
    dsimp only
    by_cases h : q.1.1 = y.1
    · by_cases hle : y.2 ≤ q.1.2
      · have hnot : ¬ q.1.2 + 1 < y.2 := by omega
        simp only [h, ↓reduceDIte, hle, and_self, ↓reduceIte, hnot]
        exact Prod.ext h.symm (by omega)
      · have hlt : q.1.2 < y.2 := not_le.mp hle
        simp only [h, ↓reduceDIte, hle, and_false, ↓reduceIte, hlt]
        exact Prod.ext h.symm rfl
    · simp only [h, ↓reduceDIte, false_and, ↓reduceIte]

/-- **Stein's Mixed Recurrence for Symbolic Moments**: for any commutative semiring `R`,
symmetric matrix `C : Matrix (Fin k) (Fin k) R`, index `r : Fin k`, and exponent tuple `m`:
`M_C^{sym}(m + e_r) = ∑ j, C_{r j} * m_j * M_C^{sym}(m - e_j)`. -/
theorem symMixedMoment_mixed_recurrence {R : Type*} [CommSemiring R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) (m : Fin k → ℕ) (r : Fin k) :
    symMixedMoment C (Function.update m r (m r + 1)) =
      ∑ j : Fin k, C r j * (m j : R) *
        (if m j = 0 then 0 else symMixedMoment C (Function.update m j (m j - 1))) := by
  classical
  let s' := momBox (Function.update m r (m r + 1))
  let x₀ : Fin k × ℕ := (r, m r)
  have hx₀ : x₀ ∈ s' := by simp [s', x₀, mem_momBox]
  rw [symMixedMoment_eq_sum_momBox hCsym,
    Finpartition.sum_filter_isPairing_eq_sum_erase hx₀ (boxWeight C)]
  have herase_eq : s'.erase x₀ = momBox m := by
    ext ⟨i, j⟩
    simp only [s', x₀, mem_erase, mem_momBox, ne_eq, Prod.mk.injEq]
    by_cases hi : i = r
    · subst hi; simp only [Function.update_self, true_and]
      omega
    · simp [hi]
  have hterm (y : Fin k × ℕ) (hy : y ∈ momBox m) :
      boxWeight C {x₀, y} *
          ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ((s'.erase x₀).erase y) ↦ Q.IsPairing),
            ∏ B ∈ Q.parts, boxWeight C B =
        C r y.1 * symMixedMoment C (Function.update m y.1 (m y.1 - 1)) := by
    have hx₀_ne_y : x₀ ≠ y := fun h ↦ by
      have h1 : x₀.1 = y.1 := congrArg Prod.fst h
      have h2 : x₀.2 = y.2 := congrArg Prod.snd h
      have hy' := mem_momBox.mp hy
      have hmr : m r = y.2 := h2
      have hyr : y.1 = r := h1.symm
      rw [hyr] at hy'
      omega
    rw [boxWeight_pair hCsym hx₀_ne_y, symMixedMoment_eq_sum_momBox hCsym]
    congr 1
    exact sum_isPairing_weight_bij _ _ _ rfl (boxEraseEquiv m r y hy)
      (boxWeight C) (boxWeight C) (boxWeight_comm C) (boxWeight_comm C) fun u v huv ↦ by
        have huv1 : u.1 ≠ v.1 := huv
        have he_ne : (boxEraseEquiv m r y hy u).1 ≠ (boxEraseEquiv m r y hy v).1 := fun h ↦
          huv1 (congrArg Subtype.val ((boxEraseEquiv m r y hy).injective (Subtype.ext h)))
        rw [boxWeight_pair hCsym huv1, boxWeight_pair hCsym he_ne]
        have hfst (w : ((s'.erase x₀).erase y)) : (boxEraseEquiv m r y hy w).1.1 = w.1.1 := by
          dsimp [boxEraseEquiv]
          split_ifs with h1 <;> simp [h1]
        rw [hfst u, hfst v]
  have hsum1 :
      ∑ y ∈ s'.erase x₀,
        boxWeight C {x₀, y} *
          ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ((s'.erase x₀).erase y) ↦ Q.IsPairing),
            ∏ B ∈ Q.parts, boxWeight C B =
      ∑ y ∈ momBox m, C r y.1 * symMixedMoment C (Function.update m y.1 (m y.1 - 1)) := by
    refine Finset.sum_bij (fun y _ ↦ y)
      (fun y hy ↦ herase_eq ▸ hy) (fun _ _ _ _ h ↦ h)
      (fun y hy ↦ ⟨y, herase_eq.symm ▸ hy, rfl⟩)
      (fun y hy ↦ hterm y (herase_eq ▸ hy))
  rw [hsum1, momBox, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hmj : m j = 0
  · simp [hmj]
  · simp only [hmj, ↓reduceIte]
    have hsum_j : (∑ x ∈ Finset.range (m j),
        C r j * symMixedMoment C (Function.update m j (m j - 1))) =
        C r j * (m j : R) * symMixedMoment C (Function.update m j (m j - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    exact hsum_j

/-- **Stein's Mixed Recurrence for Analytic Moments**: for any positive-semidefinite real
covariance matrix `C`, index `r : Fin k`, and exponent tuple `m`,
`M_C(m + e_r) = ∑ j, C_{r j} * m_j * M_C(m - e_j)`. -/
theorem mixedMoment_mixed_recurrence {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosSemidef) (m : Fin k → ℕ) (r : Fin k) :
    mixedMoment C (Function.update m r (m r + 1)) =
      ∑ j : Fin k, C r j * (m j : ℝ) *
        (if m j = 0 then 0 else mixedMoment C (Function.update m j (m j - 1))) := by
  have hCsym : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.isHermitian
  rw [mixedMoment_eq_symMixedMoment hC, symMixedMoment_mixed_recurrence hCsym m r]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hmj : m j = 0
  · simp [hmj]
  · simp [hmj, mixedMoment_eq_symMixedMoment hC]

/-! ### 3. Formal Power-Series Moment Generating Function and `O(M^k)` Grid Bound -/

/-- Formal exponential generating series `exp (1/2 * ∑_{i, j} t_i C_{ij} t_j)` in
`MvPowerSeries (Fin k) R` for a `ℚ`-algebra `R` and matrix `C`. -/
noncomputable def mvExpQuad {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) : MvPowerSeries (Fin k) R :=
  fun d ↦
    let m : Fin k → ℕ := (d : Fin k → ℕ)
    (algebraMap ℚ R (∏ i : Fin k, ((m i)! : ℚ))⁻¹) * symMixedMoment C m

/-- Coefficient formula for `mvExpQuad C`:
`coeff d (mvExpQuad C) = M_C^{sym}(d) / ∏ i, d(i)!`. -/
theorem coeff_mvExpQuad_eq_symMixedMoment_div_factorial {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (C : Matrix (Fin k) (Fin k) R) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (mvExpQuad C) =
      symMixedMoment C (d : Fin k → ℕ) *
        algebraMap ℚ R (∏ i : Fin k, ((d i)! : ℚ))⁻¹ := by
  simp only [mvExpQuad, MvPowerSeries.coeff_apply]
  exact mul_comm _ _

/-- Constant term of `mvExpQuad C` is `1`. -/
@[simp]
theorem constantCoeff_mvExpQuad {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    (C : Matrix (Fin k) (Fin k) R) :
    MvPowerSeries.constantCoeff (mvExpQuad C) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,
    coeff_mvExpQuad_eq_symMixedMoment_div_factorial]
  have h0 : ((0 : Fin k →₀ ℕ) : Fin k → ℕ) = 0 := rfl
  simp [h0]

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] {σ : Type*}
    (s : σ) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (MvPowerSeries.X s * f) =
      if Finsupp.single s 1 ≤ n then MvPowerSeries.coeff (n - Finsupp.single s 1) f else 0 := by
  classical
  change MvPowerSeries.coeff n (MvPowerSeries.monomial (Finsupp.single s 1) 1 * f) = _
  rw [MvPowerSeries.coeff_monomial_mul, one_mul]

/-- Fundamental partial differential equation
`∂_{t_r} (mvExpQuad C) = (∑ j, C_{rj} t_j) * mvExpQuad C` when `C` is symmetric, proving
`mvExpQuad C` is the unique exponential solution `exp (1/2 tᵀ C t)`. -/
theorem pderiv_mvExpQuad {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) (r : Fin k) :
    MvPowerSeries.pderiv r (mvExpQuad C) =
      (∑ j : Fin k, C r j • MvPowerSeries.X j) * mvExpQuad C := by
  ext d
  rw [MvPowerSeries.coeff_pderiv, coeff_mvExpQuad_eq_symMixedMoment_div_factorial,
    Finset.sum_mul, map_sum]
  have hr_up : ((d + Finsupp.single r 1 : Fin k →₀ ℕ) : Fin k → ℕ) =
      Function.update (d : Fin k → ℕ) r (d r + 1) := by
    ext i
    by_cases hi : i = r <;> simp [hi, Function.update]
  have hprod_r : (∏ i : Fin k, ((Function.update (d : Fin k → ℕ) r (d r + 1) i)! : ℚ)) =
      ((d r + 1 : ℕ) : ℚ) * ∏ i : Fin k, ((d i)! : ℚ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hfac : (Function.update (d : Fin k → ℕ) r (d r + 1) r)! = (d r + 1) * (d r)! := by
      rw [Function.update_self, Nat.factorial_succ]
    rw [hfac, Nat.cast_mul, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    rw [Function.update_of_ne hir]
  have hcast_r : ((d r : R) + 1) = algebraMap ℚ R ((d r + 1 : ℕ) : ℚ) := by
    simp [Nat.cast_add]
  rw [hr_up, symMixedMoment_mixed_recurrence hCsym (d : Fin k → ℕ) r, hprod_r, mul_inv,
    map_mul, hcast_r, mul_assoc]
  have hcancel : algebraMap ℚ R ((d r + 1 : ℕ) : ℚ)⁻¹ *
      algebraMap ℚ R ((d r + 1 : ℕ) : ℚ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), map_one]
  have hfac_cancel :
      algebraMap ℚ R ((d r + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R (∏ i : Fin k, ((d i)! : ℚ))⁻¹ *
          algebraMap ℚ R ((d r + 1 : ℕ) : ℚ) =
        algebraMap ℚ R (∏ i : Fin k, ((d i)! : ℚ))⁻¹ := by
    calc algebraMap ℚ R ((d r + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R (∏ i : Fin k, ((d i)! : ℚ))⁻¹ *
            algebraMap ℚ R ((d r + 1 : ℕ) : ℚ)
        = (algebraMap ℚ R ((d r + 1 : ℕ) : ℚ)⁻¹ * algebraMap ℚ R ((d r + 1 : ℕ) : ℚ)) *
            algebraMap ℚ R (∏ i : Fin k, ((d i)! : ℚ))⁻¹ := by ring
      _ = algebraMap ℚ R (∏ i : Fin k, ((d i)! : ℚ))⁻¹ := by rw [hcancel, one_mul]
  rw [hfac_cancel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPowerSeries.smul_eq_C_mul, mul_assoc (MvPowerSeries.C (C r j)),
    MvPowerSeries.coeff_C_mul, coeff_X_mul_eq]
  have hle_iff : Finsupp.single j 1 ≤ d ↔ d j ≠ 0 := by
    constructor
    · intro h
      have hj1 : 1 ≤ d j := by simpa using h j
      omega
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using Nat.one_le_iff_ne_zero.mpr h
      · simp [Finsupp.single_eq_of_ne hi]
  by_cases hdj : d j = 0
  · have hnot : ¬ Finsupp.single j 1 ≤ d := by rwa [hle_iff, not_not]
    simp [hdj, hnot]
  · have hle : Finsupp.single j 1 ≤ d := hle_iff.mpr hdj
    rw [ite_eq_right_iff.mpr (fun h ↦ (hdj h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hle).elim),
      coeff_mvExpQuad_eq_symMixedMoment_div_factorial]
    have hj_sub : ((d - Finsupp.single j 1 : Fin k →₀ ℕ) : Fin k → ℕ) =
        Function.update (d : Fin k → ℕ) j (d j - 1) := by
      ext i
      by_cases hi : i = j <;> simp [hi, Function.update]
    have hprod_j : (∏ i : Fin k, ((d i)! : ℚ)) =
        ((d j : ℕ) : ℚ) * ∏ i : Fin k, ((((d - Finsupp.single j 1 : Fin k →₀ ℕ) i)!) : ℚ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hfac : (d j)! = d j * (d j - 1)! := (Nat.mul_factorial_pred hdj).symm
      have hsub : (d - Finsupp.single j 1 : Fin k →₀ ℕ) j = d j - 1 := by simp
      rw [hsub, hfac, Nat.cast_mul, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, tsub_zero]
    have hdj_cast : (d j : R) = algebraMap ℚ R ((d j : ℕ) : ℚ) := by simp
    have hcancel_j : algebraMap ℚ R ((d j : ℕ) : ℚ) *
        algebraMap ℚ R ((d j : ℕ) : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdj), map_one]
    rw [hprod_j, mul_inv, map_mul, hdj_cast, hj_sub]
    calc C r j * algebraMap ℚ R ((d j : ℕ) : ℚ) *
          symMixedMoment C (Function.update (⇑d) j (d j - 1)) *
          (algebraMap ℚ R ((d j : ℕ) : ℚ)⁻¹ *
            algebraMap ℚ R (∏ i, ((Function.update (⇑d) j (d j - 1) i)! : ℚ))⁻¹)
        = C r j * ((algebraMap ℚ R ((d j : ℕ) : ℚ) * algebraMap ℚ R ((d j : ℕ) : ℚ)⁻¹) *
            (symMixedMoment C (Function.update (⇑d) j (d j - 1)) *
              algebraMap ℚ R (∏ i, ((Function.update (⇑d) j (d j - 1) i)! : ℚ))⁻¹)) := by
          ring
      _ = C r j * (symMixedMoment C (Function.update (⇑d) j (d j - 1)) *
            algebraMap ℚ R (∏ i, ((Function.update (⇑d) j (d j - 1) i)! : ℚ))⁻¹) := by
          rw [hcancel_j, one_mul]

/-- Identification of `mvExpQuad C` with the formal power series substitution
`(PowerSeries.exp R).subst (1/2 * ∑ i, ∑ j, C_{ij} X_i X_j)`. -/
theorem mvExpQuad_eq_powerSeries_exp_subst {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}
    {C : Matrix (Fin k) (Fin k) R} (hCsym : C.IsSymm) :
    mvExpQuad C = (PowerSeries.exp R).subst
      (algebraMap ℚ R (1 / 2) • ∑ i : Fin k, ∑ j : Fin k,
        C i j • (MvPowerSeries.X i * MvPowerSeries.X j)) := by
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  let Q : MvPowerSeries (Fin k) R :=
    algebraMap ℚ R (1 / 2) • ∑ i : Fin k, ∑ j : Fin k,
      C i j • (MvPowerSeries.X i * MvPowerSeries.X j)
  have hQ0 : MvPowerSeries.constantCoeff Q = 0 := by
    simp [Q, map_sum, MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X]
  have hQsubst : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero hQ0
  let E : MvPowerSeries (Fin k) R := (PowerSeries.exp R).subst Q
  have hE0 : MvPowerSeries.constantCoeff E = 1 := by
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hQ0,
      PowerSeries.constantCoeff_exp, map_one]
  have hQ_pderiv (r : Fin k) : MvPowerSeries.pderiv r Q =
      ∑ j : Fin k, C r j • MvPowerSeries.X j := by
    dsimp only [Q]
    rw [Derivation.map_smul, map_sum]
    have hinner : ∑ i : Fin k, ∑ j : Fin k, MvPowerSeries.pderiv r
        (C i j • ((MvPowerSeries.X i : MvPowerSeries (Fin k) R) * MvPowerSeries.X j)) =
        (2 : ℕ) • ∑ j : Fin k, C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) := by
      have hterm (i j : Fin k) :
          MvPowerSeries.pderiv r
              (C i j • ((MvPowerSeries.X i : MvPowerSeries (Fin k) R) * MvPowerSeries.X j)) =
            (if i = r then C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) else 0) +
              (if j = r then C i r • (MvPowerSeries.X i : MvPowerSeries (Fin k) R) else 0) := by
        rw [Derivation.map_smul, Derivation.leibniz, MvPowerSeries.pderiv_X,
          MvPowerSeries.pderiv_X]
        by_cases hi : i = r <;> by_cases hj : j = r <;>
          simp [hi, hj, smul_eq_mul, add_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin k, ∑ j : Fin k,
            if i = r then C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) else 0) =
          ∑ j : Fin k, C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) := by
        rw [Finset.sum_eq_single r (fun _ _ hi ↦ by simp [hi])
          (fun h ↦ (h (Finset.mem_univ r)).elim)]
        simp
      have h2 : (∑ i : Fin k, ∑ j : Fin k,
            if j = r then C i r • (MvPowerSeries.X i : MvPowerSeries (Fin k) R) else 0) =
          ∑ j : Fin k, C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) := by
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single r (fun _ _ hj ↦ by simp [hj])
          (fun h ↦ (h (Finset.mem_univ r)).elim)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hCsym.apply i r]
      rw [h1, h2, two_smul]
    simp_rw [map_sum] at hinner ⊢
    rw [hinner, two_smul, smul_add]
    have hhalf : algebraMap ℚ R (1 / 2) •
          ∑ j : Fin k, C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) +
        algebraMap ℚ R (1 / 2) •
          ∑ j : Fin k, C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R) =
        ((algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2)) •
          ∑ j : Fin k, C r j • (MvPowerSeries.X j : MvPowerSeries (Fin k) R)) :=
      (add_smul _ _ _).symm
    rw [hhalf, ← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one, one_smul]
  have hE_pderiv (r : Fin k) : MvPowerSeries.pderiv r E =
      (∑ j : Fin k, C r j • MvPowerSeries.X j) * E := by
    have hcoeff (d : Fin k →₀ ℕ) : MvPowerSeries.coeff d (MvPowerSeries.pderiv r E) =
        MvPowerSeries.coeff d ((∑ j : Fin k, C r j • MvPowerSeries.X j) * E) := by
      let N : ℕ := (d + Finsupp.single r 1).degree + 2
      let p : Polynomial R := (PowerSeries.exp R).trunc N
      let p' : Polynomial R := (PowerSeries.exp R).trunc (N - 1)
      have hp_deriv : p.derivative = p' := by
        ext m
        rw [Polynomial.coeff_derivative, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
        by_cases hm : m < N - 1
        · have hm1 : m + 1 < N := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hm1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
            PowerSeries.coeff_exp, PowerSeries.coeff_exp]
          have hcast : ((m : R) + 1) = algebraMap ℚ R ((m + 1 : ℕ) : ℚ) := by
            simp [Nat.cast_add]
          rw [hcast, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
          congr 1
          field_simp
        · have hm1 : ¬ m + 1 < N := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hm1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hm h).elim), zero_mul]
      have htrunc_eq (n : ℕ) (e : Fin k →₀ ℕ) (he : e.degree < n) :
          MvPowerSeries.coeff e E =
            MvPowerSeries.coeff e
              ((((PowerSeries.exp R).trunc n : Polynomial R) : PowerSeries R).subst Q) := by
        rw [PowerSeries.coeff_subst hQsubst, PowerSeries.coeff_subst hQsubst]
        refine finsum_congr fun i ↦ ?_
        by_cases hi : i < n
        · simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hi]
        · have hlt : (e.degree : ℕ∞) < (Q ^ i).order := by
            have h1 : (i : ℕ∞) ≤ (Q ^ i).order :=
              MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero i hQ0
            have h2 : (e.degree : ℕ∞) < (i : ℕ∞) :=
              Nat.cast_lt.mpr (lt_of_lt_of_le he (not_lt.mp hi))
            exact lt_of_lt_of_le h2 h1
          rw [MvPowerSeries.coeff_of_lt_order hlt, smul_zero, smul_zero]
      have hlhs : MvPowerSeries.coeff d (MvPowerSeries.pderiv r E) =
          MvPowerSeries.coeff d (MvPowerSeries.pderiv r (Polynomial.aeval Q p)) := by
        rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
          htrunc_eq N (d + Finsupp.single r 1) (by dsimp [N]; omega),
          PowerSeries.subst_coe hQsubst p]
      have hchain (q : Polynomial R) : MvPowerSeries.pderiv r (Polynomial.aeval Q q) =
          Polynomial.aeval Q q.derivative * MvPowerSeries.pderiv r Q := by
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ hq₁ hq₂ =>
          simp only [map_add, add_mul, hq₁, hq₂]
        | monomial m a =>
          simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Derivation.map_smul, MvPowerSeries.pderiv_pow, Derivation.map_smul,
            MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul,
            MvPowerSeries.smul_eq_C_mul]
          have hnat : ((m : MvPowerSeries (Fin k) R)) = MvPowerSeries.C (m : R) :=
            (map_natCast MvPowerSeries.C m).symm
          rw [hnat, map_mul MvPowerSeries.C a (m : R)]
          ring
      have hchain_p : MvPowerSeries.pderiv r (Polynomial.aeval Q p) =
          Polynomial.aeval Q p' * MvPowerSeries.pderiv r Q := by
        rw [← hp_deriv]; exact hchain p
      have hrhs : MvPowerSeries.coeff d (Polynomial.aeval Q p' * MvPowerSeries.pderiv r Q) =
          MvPowerSeries.coeff d ((∑ j : Fin k, C r j • MvPowerSeries.X j) * E) := by
        rw [← hQ_pderiv r, mul_comm (MvPowerSeries.pderiv r Q) E, MvPowerSeries.coeff_mul,
          MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
        have ha_lt : a.degree < N - 1 := by
          have ha_le : a.degree ≤ d.degree :=
            Finsupp.degree_mono (le_iff_exists_add.mpr ⟨b, (Finset.mem_antidiagonal.mp hab).symm⟩)
          have hdr : d.degree ≤ (d + Finsupp.single r 1).degree := by simp
          dsimp [N]; omega
        rw [← PowerSeries.subst_coe hQsubst p', htrunc_eq (N - 1) a ha_lt]
      rw [hlhs, hchain_p, hrhs]
    ext d; exact hcoeff d
  have hdeg : ∀ n : ℕ, ∀ d : Fin k →₀ ℕ, d.degree ≤ n →
      MvPowerSeries.coeff d (mvExpQuad C) = MvPowerSeries.coeff d E := by
    intro n
    induction n with
    | zero =>
      intro d hd
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd)
      subst hd0
      change MvPowerSeries.constantCoeff (mvExpQuad C) = MvPowerSeries.constantCoeff E
      rw [constantCoeff_mvExpQuad, hE0]
    | succ n ih =>
      intro d hd
      by_cases hdz : d = 0
      · subst hdz
        change MvPowerSeries.constantCoeff (mvExpQuad C) = MvPowerSeries.constantCoeff E
        rw [constantCoeff_mvExpQuad, hE0]
      · have hsup : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hdz
        obtain ⟨r, hr⟩ := hsup
        have hdr_pos : 0 < d r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
        let d' : Fin k →₀ ℕ := d - Finsupp.single r 1
        have hdd' : d' + Finsupp.single r 1 = d := by
          ext i
          by_cases hi : i = r
          · subst hi; simp [d']; omega
          · simp [d', hi]
        have hd'_deg : d'.degree ≤ n := by
          have hadd : (d' + Finsupp.single r 1).degree = d'.degree + 1 := by
            rw [map_add, Finsupp.degree_single]
          rw [hdd'] at hadd
          omega
        have hderiv_coeff :
            MvPowerSeries.coeff d' (MvPowerSeries.pderiv r (mvExpQuad C)) =
              MvPowerSeries.coeff d' (MvPowerSeries.pderiv r E) := by
          rw [pderiv_mvExpQuad hCsym r, hE_pderiv r, Finset.sum_mul, Finset.sum_mul,
            map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MvPowerSeries.smul_eq_C_mul, mul_assoc, mul_assoc, MvPowerSeries.coeff_C_mul,
            MvPowerSeries.coeff_C_mul, coeff_X_mul_eq, coeff_X_mul_eq]
          split_ifs with hj
          · rw [ih (d' - Finsupp.single j 1) ?_]
            have hle : (d' - Finsupp.single j 1).degree ≤ d'.degree :=
              Finsupp.degree_mono tsub_le_self
            exact hle.trans hd'_deg
          · simp
        rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hdd'] at hderiv_coeff
        have hns : (d' r + 1) • MvPowerSeries.coeff d (mvExpQuad C) =
            (d' r + 1) • MvPowerSeries.coeff d E := by
          simpa [nsmul_eq_mul, mul_comm ((d' r : R) + 1)] using hderiv_coeff
        exact HasUniqueDiv.nsmul_right_injective (Nat.succ_ne_zero _) hns
  ext d
  exact hdeg d.degree d le_rfl

/-- **Grid-size complexity bound (`O(M^k)`)**: the number of exponent tuples `n ≤ m` is
`∏ i, (m i + 1) ≤ (M + 1) ^ k` where `M = sup_i m_i`. -/
theorem prod_succ_le_pow_max {k : ℕ} (m : Fin k → ℕ) :
    (∏ i : Fin k, (m i + 1)) ≤ (Finset.univ.sup m + 1) ^ k := by
  calc ∏ i : Fin k, (m i + 1)
      ≤ ∏ _ : Fin k, (Finset.univ.sup m + 1) :=
        Finset.prod_le_prod fun i hi ↦ Nat.succ_le_succ (Finset.le_sup hi)
    _ = (Finset.univ.sup m + 1) ^ k := by simp

/-- Sanity evaluation of the 4-dimensional `(3,3,3,3)` equicorrelated / unit-correlation moment
(`(3+3+3+3 - 1)‼ = 11‼ = 10395`). -/
theorem symMixedMoment_fin4_three_all_ones :
    symMixedMoment (Matrix.of fun _ _ : Fin 4 ↦ (1 : ℝ)) (fun _ ↦ 3) = 10395 := by
  have h1 : ∀ P : Finpartition (Finset.univ : Finset (MomIdx (fun _ : Fin 4 ↦ 3))),
      P.IsPairing → ∏ B ∈ P.parts, blockCovWeight (Matrix.of fun _ _ : Fin 4 ↦ (1 : ℝ)) B = 1 := by
    intro P _
    refine Finset.prod_eq_one fun B _ ↦ ?_
    by_cases hB : (B.image fun p ↦ toLex (p.1, (p.2 : ℕ))).Nonempty
    · simp [blockCovWeight_def, hB]
    · simp [blockCovWeight_def, hB]
  rw [symMixedMoment_def, Finset.sum_congr rfl fun P hP ↦ h1 P (Finset.mem_filter.mp hP).2,
    Finset.sum_const, nsmul_eq_mul, mul_one,
    Finpartition.card_filter_isPairing_univ]
  have hcard : Fintype.card (MomIdx (fun _ : Fin 4 ↦ 3)) = 12 := by
    simp [Fintype.card_sigma]
  rw [hcard, ite_eq_left_iff.mpr (by decide)]
  norm_num [Nat.doubleFactorial]

/-! ### 4. Multivariate Gaussian Integration by Parts & Inverse-Covariance Recurrence -/

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Spectral coercivity of a positive-definite real matrix: `∃ c > 0, ∀ x, c * ‖x‖^2 ≤ xᵀ A x`. -/
private lemma exists_pos_mul_normSq_le_dotProduct_mulVec {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin k),
      c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ A.mulVec x.ofLp := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ x.ofLp ⬝ᵥ A.mulVec x.ofLp
  have hf_cont : Continuous f := by
    dsimp [f, Matrix.mulVec, dotProduct]
    fun_prop
  have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_sphere 0 1
  let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1).Nonempty := by
    refine ⟨WithLp.toLp 2 (Pi.single i0 1 : Fin k → ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin k, (Pi.single i0 1 : Fin k → ℝ) i ^ 2) = 1 := by
      rw [Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ (h (Finset.mem_univ i0)).elim)]
      simp
    simp [Real.norm_eq_abs, sq_abs, hsum]
  obtain ⟨u, hu_mem, hu_min⟩ := hsphere.exists_isMinOn hne hf_cont.continuousOn
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
    have : u = 0 := by ext i; exact congrFun h0 i
    simp [this] at hnorm
  have hpos : 0 < f u := by
    simpa [f] using hA.dotProduct_mulVec_pos hu_ne
  refine ⟨f u, hpos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : EuclideanSpace ℝ (Fin k) := ‖x‖⁻¹ • x
  have hy_mem : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hmin : f u ≤ f y := hu_min hy_mem
  have hscale : f y = (‖x‖ ^ 2)⁻¹ * f x := by
    dsimp [f, y]
    change (‖x‖⁻¹ • x.ofLp) ⬝ᵥ A.mulVec (‖x‖⁻¹ • x.ofLp) = (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ A.mulVec x.ofLp)
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hscale] at hmin
  have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖x‖)
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_mul, mul_comm] at hmul

private lemma continuous_paperMultivariateNormalPDF {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    Continuous (paperMultivariateNormalPDF C) := by
  have hfn : paperMultivariateNormalPDF C = fun x : EuclideanSpace ℝ (Fin k) ↦
      Real.exp (-(x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp) / 2) / Real.sqrt ((2 * Real.pi) ^ k * C.det) := by
    ext x
    exact paperMultivariateNormalPDF_def C x
  rw [hfn]
  dsimp [dotProduct, Matrix.mulVec]
  fun_prop

/-- Integrability of `∏ i, x_i^{d_i} * paperMultivariateNormalPDF C x` on `EuclideanSpace ℝ (Fin k)`
whenever `C.PosDef`. -/
private lemma integrable_monomial_mul_paperMultivariateNormalPDF {k : ℕ}
    {C : Matrix (Fin k) (Fin k) ℝ} (hC : C.PosDef) (d : Fin k → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
      (∏ i : Fin k, x i ^ d i) * paperMultivariateNormalPDF C x) := by
  obtain ⟨c, hc, hquad⟩ := exists_pos_mul_normSq_le_dotProduct_mulVec hC.inv
  let normFactor : ℝ := (Real.sqrt ((2 * Real.pi) ^ k * C.det))⁻¹
  have hgauss : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
      normFactor * ∏ i : Fin k, |x i| ^ d i * Real.exp (-(c / 2) * x i ^ 2)) := by
    refine Integrable.const_mul ?_ normFactor
    have hcomp_int : Integrable (fun x : Fin k → ℝ ↦
        ∏ i : Fin k, |x i| ^ d i * Real.exp (-(c / 2) * x i ^ 2)) volume := by
      refine Integrable.fintype_prod (μ := fun _ : Fin k ↦ (volume : Measure ℝ))
        (f := fun i (z : ℝ) ↦ |z| ^ d i * Real.exp (-(c / 2) * z ^ 2)) fun i ↦ ?_
      have hint := integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < c / 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) (d i)] : (-1 : ℝ) < (d i : ℝ))
      refine (hint.abs).congr (ae_of_all _ fun z ↦ ?_)
      simp only [abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact ((PiLp.volume_preserving_toLp (Fin k)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding).mp hcomp_int
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦
      (∏ i : Fin k, x i ^ d i) * paperMultivariateNormalPDF C x) := by
    have hp : Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin k, x i ^ d i) := by
      fun_prop
    exact hp.mul (continuous_paperMultivariateNormalPDF C)
  refine hgauss.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [paperMultivariateNormalPDF_def, div_eq_mul_inv, Real.norm_eq_abs, abs_mul, abs_prod,
    abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) k) hC.det_pos)))]
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin k, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hexp_le : Real.exp (-(x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp) / 2) ≤
      Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := hquad x
    linarith
  have hexp_prod : Real.exp (-(c / 2) * ‖x‖ ^ 2) =
      ∏ i : Fin k, Real.exp (-(c / 2) * x i ^ 2) := by
    rw [hnorm_sq, Finset.mul_sum, Real.exp_sum]
  have hpow_abs : (∏ i : Fin k, |x i ^ d i|) = ∏ i : Fin k, |x i| ^ d i :=
    Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
  rw [hpow_abs]
  calc (∏ i : Fin k, |x i| ^ d i) *
          (Real.exp (-(x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp) / 2) * normFactor)
      = normFactor * ((∏ i : Fin k, |x i| ^ d i) *
          Real.exp (-(x.ofLp ⬝ᵥ C⁻¹.mulVec x.ofLp) / 2)) := by ring
    _ ≤ normFactor * ((∏ i : Fin k, |x i| ^ d i) * Real.exp (-(c / 2) * ‖x‖ ^ 2)) := by
        gcongr
    _ = normFactor * ∏ i : Fin k, |x i| ^ d i * Real.exp (-(c / 2) * x i ^ 2) := by
        rw [hexp_prod, Finset.prod_mul_distrib]

/-- Partial derivative formula for
`t ↦ (update x r t)^m * paperMultivariateNormalPDF C (update x r t)`. -/
private lemma hasDerivAt_update_monomial_mul_density {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosDef) (m : Fin k → ℕ) (r : Fin k) (x : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        let y := WithLp.toLp 2 (Function.update x.ofLp r u)
        (∏ i : Fin k, y i ^ m i) * paperMultivariateNormalPDF C y)
      (let y := WithLp.toLp 2 (Function.update x.ofLp r t)
       ((if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin k, y i ^ Function.update m r (m r - 1) i) -
         (∑ j : Fin k, C⁻¹ r j * y j) * ∏ i : Fin k, y i ^ m i) *
         paperMultivariateNormalPDF C y) t := by
  let restProd : ℝ := ∏ i ∈ Finset.univ.erase r, x i ^ m i
  have hprod_eq (u : ℝ) :
      (∏ i : Fin k, (WithLp.toLp 2 (Function.update x.ofLp r u)) i ^ m i) =
        u ^ m r * restProd := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hir]
  have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ m r * restProd)
      (if m r = 0 then 0 else (m r : ℝ) * (t ^ (m r - 1) * restProd)) t := by
    by_cases hmr : m r = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmr).elim)]
      simpa only [hmr, pow_zero, one_mul] using hasDerivAt_const t restProd
    · have hpow := (hasDerivAt_pow (m r) t).mul_const restProd
      simpa [hmr, mul_assoc] using hpow
  have hCsym : C⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hC.inv.isHermitian
  let qA : ℝ := C⁻¹ r r
  let qB : ℝ := ∑ j ∈ Finset.univ.erase r, C⁻¹ r j * x j
  let qC : ℝ := ∑ i ∈ Finset.univ.erase r, ∑ j ∈ Finset.univ.erase r, x i * (C⁻¹ i j * x j)
  have hquad_eq (u : ℝ) :
      (Function.update x.ofLp r u) ⬝ᵥ C⁻¹.mulVec (Function.update x.ofLp r u) =
        qA * u ^ 2 + 2 * qB * u + qC := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hrow_r : Function.update x.ofLp r u r *
        ∑ j : Fin k, C⁻¹ r j * Function.update x.ofLp r u j =
        qA * u ^ 2 + qB * u := by
      rw [Function.update_self, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        Function.update_self]
      have hother : ∑ j ∈ Finset.univ.erase r, C⁻¹ r j * Function.update x.ofLp r u j = qB := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hother]
      dsimp only [qA]
      ring
    have hother_rows : ∑ i ∈ Finset.univ.erase r, Function.update x.ofLp r u i *
          ∑ j : Fin k, C⁻¹ i j * Function.update x.ofLp r u j =
        qB * u + qC := by
      have hterm (i : Fin k) (hi : i ∈ Finset.univ.erase r) :
          Function.update x.ofLp r u i * ∑ j : Fin k, C⁻¹ i j * Function.update x.ofLp r u j =
            (C⁻¹ r i * x i) * u + ∑ j ∈ Finset.univ.erase r, x i * (C⁻¹ i j * x j) := by
        have hir : i ≠ r := (Finset.mem_erase.mp hi).1
        rw [Function.update_of_ne hir,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
        have hjother : ∑ j ∈ Finset.univ.erase r, C⁻¹ i j * Function.update x.ofLp r u j =
            ∑ j ∈ Finset.univ.erase r, C⁻¹ i j * x j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
        rw [hjother, mul_add, Finset.mul_sum]
        have hsym : C⁻¹ i r = C⁻¹ r i := hCsym.apply r i
        rw [hsym]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hrow_r, hother_rows]
    ring
  have hqderiv : HasDerivAt (fun u : ℝ ↦ -(qA * u ^ 2 + 2 * qB * u + qC) / 2)
      (-(qA * t + qB)) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul qA).add ((hasDerivAt_id t).const_mul (2 * qB))
    have h2 : HasDerivAt (fun u : ℝ ↦ -((qA * u ^ 2 + 2 * qB * u) + qC) / 2)
        (-(qA * (↑2 * t ^ (2 - 1)) + 2 * qB * 1) / 2) t :=
      ((h1.add_const qC).neg).div_const 2
    have hfn : (fun u : ℝ ↦ -((qA * u ^ 2 + 2 * qB * u) + qC) / 2) =
        fun u ↦ -(qA * u ^ 2 + 2 * qB * u + qC) / 2 := by
      ext u; ring
    have hval : -(qA * (↑2 * t ^ (2 - 1)) + 2 * qB * 1) / 2 = -(qA * t + qB) := by
      ring
    rwa [hfn, hval] at h2
  let normConst : ℝ := (Real.sqrt ((2 * Real.pi) ^ k * C.det))⁻¹
  have hd_dens : HasDerivAt
      (fun u : ℝ ↦ Real.exp (-(qA * u ^ 2 + 2 * qB * u + qC) / 2) * normConst)
      ((-(qA * t + qB)) * (Real.exp (-(qA * t ^ 2 + 2 * qB * t + qC) / 2) * normConst)) t := by
    have he := hqderiv.exp.mul_const normConst
    convert he using 1
    ring
  have hmul := hpoly.mul hd_dens
  have hfn_eq : (fun u : ℝ ↦
        (∏ i : Fin k, (WithLp.toLp 2 (Function.update x.ofLp r u)) i ^ m i) *
          paperMultivariateNormalPDF C (WithLp.toLp 2 (Function.update x.ofLp r u))) =
      fun u : ℝ ↦ (u ^ m r * restProd) *
        (Real.exp (-(qA * u ^ 2 + 2 * qB * u + qC) / 2) * normConst) := by
    ext u
    rw [hprod_eq u, paperMultivariateNormalPDF_def, div_eq_mul_inv, hquad_eq u]
  rw [hfn_eq]
  have hy_prod :
      (∏ i : Fin k, (WithLp.toLp 2 (Function.update x.ofLp r t)) i ^ m i) =
        t ^ m r * restProd := hprod_eq t
  have hy_sub :
      (if m r = 0 then (0 : ℝ) else
        (m r : ℝ) * ∏ i : Fin k, (WithLp.toLp 2 (Function.update x.ofLp r t)) i ^
          Function.update m r (m r - 1) i) =
      if m r = 0 then 0 else (m r : ℝ) * (t ^ (m r - 1) * restProd) := by
    by_cases hmr : m r = 0
    · simp [hmr]
    · simp only [hmr, ↓reduceIte]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      simp [Function.update_of_ne hir]
  have hy_lin : (∑ j : Fin k, C⁻¹ r j * (WithLp.toLp 2 (Function.update x.ofLp r t)) j) =
      qA * t + qB := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase r, C⁻¹ r j *
        Function.update x.ofLp r t j = qB :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest]
  have hy_dens : paperMultivariateNormalPDF C (WithLp.toLp 2 (Function.update x.ofLp r t)) =
      Real.exp (-(qA * t ^ 2 + 2 * qB * t + qC) / 2) * normConst := by
    rw [paperMultivariateNormalPDF_def, div_eq_mul_inv, hquad_eq t]
  have hderiv_eq :
      (let y := WithLp.toLp 2 (Function.update x.ofLp r t)
       ((if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin k, y i ^ Function.update m r (m r - 1) i) -
         (∑ j : Fin k, C⁻¹ r j * y j) * ∏ i : Fin k, y i ^ m i) *
         paperMultivariateNormalPDF C y) =
      ((if m r = 0 then 0 else (m r : ℝ) * (t ^ (m r - 1) * restProd)) *
          (Real.exp (-(qA * t ^ 2 + 2 * qB * t + qC) / 2) * normConst) +
        (t ^ m r * restProd) *
          (-(qA * t + qB) * (Real.exp (-(qA * t ^ 2 + 2 * qB * t + qC) / 2) * normConst))) := by
    dsimp only
    rw [hy_prod, hy_sub, hy_lin, hy_dens]
    ring
  rw [hderiv_eq]
  exact hmul

private lemma integrability_parts_partial_mul_density {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosDef) (m : Fin k → ℕ) (r : Fin k) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
      (if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin k, x i ^ Function.update m r (m r - 1) i) *
        paperMultivariateNormalPDF C x) ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
      ((∑ j : Fin k, C⁻¹ r j * x j) * ∏ i : Fin k, x i ^ m i) *
        paperMultivariateNormalPDF C x) := by
  refine ⟨?_, ?_⟩
  · by_cases hmr : m r = 0
    · simp [hmr]
    · simp only [hmr, ↓reduceIte, mul_assoc]
      exact (integrable_monomial_mul_paperMultivariateNormalPDF hC _).const_mul (m r : ℝ)
  · have hterm (j : Fin k) : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
        C⁻¹ r j * ((∏ i : Fin k, x i ^ Function.update m j (m j + 1) i) *
          paperMultivariateNormalPDF C x)) :=
      (integrable_monomial_mul_paperMultivariateNormalPDF hC _).const_mul (C⁻¹ r j)
    refine (integrable_finset_sum_real Finset.univ fun j _ ↦ hterm j).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxprod : (∏ i : Fin k, x i ^ Function.update m j (m j + 1) i) =
        x j * ∏ i : Fin k, x i ^ m i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
        pow_succ']
      have hrest : ∏ i ∈ Finset.univ.erase j, x i ^ Function.update m j (m j + 1) i =
          ∏ i ∈ Finset.univ.erase j, x i ^ m i :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest]
      ring
    rw [hxprod]
    ring

/-- **Multivariate Gaussian Integration by Parts**: for any positive-definite covariance matrix
`C`, monomial exponent tuple `m`, and coordinate `r : Fin k`,
`∫ x, ∂_{x_r}(x^m f_C(x)) dx = 0`. -/
theorem integral_partial_mul_density_eq_zero {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosDef) (m : Fin k → ℕ) (r : Fin k) :
    ∫ x : EuclideanSpace ℝ (Fin k),
      ((if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin k, x i ^ Function.update m r (m r - 1) i) -
        (∑ j : Fin k, C⁻¹ r j * x j) * ∏ i : Fin k, x i ^ m i) *
        paperMultivariateNormalPDF C x = 0 := by
  rcases k with _ | n
  · exact Fin.elim0 r
  have hint_f : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (∏ i : Fin (n + 1), x i ^ m i) * paperMultivariateNormalPDF C x) :=
    integrable_monomial_mul_paperMultivariateNormalPDF hC m
  obtain ⟨h1, h2⟩ := integrability_parts_partial_mul_density hC m r
  have hint_df : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ((if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin (n + 1), x i ^ Function.update m r (m r - 1) i) -
        (∑ j : Fin (n + 1), C⁻¹ r j * x j) * ∏ i : Fin (n + 1), x i ^ m i) *
        paperMultivariateNormalPDF C x) := by
    refine (h1.sub h2).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  let eLp : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  let eSplit : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) r
  rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
      eLp.measurableEmbedding]
  have heSplit_mp :
      MeasurePreserving eSplit (Measure.pi fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) r
  have hint_f' : Integrable (fun z : ℝ × (Fin n → ℝ) ↦
      (∏ i : Fin (n + 1), eLp (eSplit.symm z) i ^ m i) *
        paperMultivariateNormalPDF C (eLp (eSplit.symm z))) (volume.prod volume) := by
    have hf1 := ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
      eLp.measurableEmbedding).mpr hint_f
    exact (heSplit_mp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr hf1
  have hint_df' : Integrable (fun z : ℝ × (Fin n → ℝ) ↦
      ((if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin (n + 1),
            eLp (eSplit.symm z) i ^ Function.update m r (m r - 1) i) -
        (∑ j : Fin (n + 1), C⁻¹ r j * eLp (eSplit.symm z) j) *
          ∏ i : Fin (n + 1), eLp (eSplit.symm z) i ^ m i) *
        paperMultivariateNormalPDF C (eLp (eSplit.symm z))) (volume.prod volume) := by
    have hdf1 := ((PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
      eLp.measurableEmbedding).mpr hint_df
    exact (heSplit_mp.symm.integrable_comp_emb eSplit.symm.measurableEmbedding).mpr hdf1
  have hcomp_int :
      (∫ x : Fin (n + 1) → ℝ,
        ((if m r = 0 then (0 : ℝ) else
            (m r : ℝ) * ∏ i : Fin (n + 1),
              (WithLp.toLp 2 x) i ^ Function.update m r (m r - 1) i) -
          (∑ j : Fin (n + 1), C⁻¹ r j * (WithLp.toLp 2 x) j) *
            ∏ i : Fin (n + 1), (WithLp.toLp 2 x) i ^ m i) *
          paperMultivariateNormalPDF C (WithLp.toLp 2 x)) =
      ∫ z : ℝ × (Fin n → ℝ),
        ((if m r = 0 then (0 : ℝ) else
            (m r : ℝ) * ∏ i : Fin (n + 1),
              eLp (eSplit.symm z) i ^ Function.update m r (m r - 1) i) -
          (∑ j : Fin (n + 1), C⁻¹ r j * eLp (eSplit.symm z) j) *
            ∏ i : Fin (n + 1), eLp (eSplit.symm z) i ^ m i) *
          paperMultivariateNormalPDF C (eLp (eSplit.symm z)) ∂(volume.prod volume) :=
    (heSplit_mp.symm.integral_comp eSplit.symm.measurableEmbedding _).symm
  rw [hcomp_int, integral_prod_symm _ hint_df']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hint_f'.prod_left_ae, hint_df'.prod_left_ae] with w hw_f hw_df
  let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := eLp (eSplit.symm (0, w))
  have hy_eq (u : ℝ) : eLp (eSplit.symm (u, w)) = WithLp.toLp 2 (Function.update x₀.ofLp r u) := by
    ext i
    simp only [eLp, eSplit, MeasurableEquiv.toLp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Equiv.coe_fn_mk, x₀, WithLp.ofLp_toLp]
    by_cases hir : i = r
    · subst hir; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hir
      simp [Fin.succAbove_ne]
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ ↦ (∏ i : Fin (n + 1), eLp (eSplit.symm (t, w)) i ^ m i) *
        paperMultivariateNormalPDF C (eLp (eSplit.symm (t, w))))
      (((if m r = 0 then (0 : ℝ) else
          (m r : ℝ) * ∏ i : Fin (n + 1),
            eLp (eSplit.symm (u, w)) i ^ Function.update m r (m r - 1) i) -
        (∑ j : Fin (n + 1), C⁻¹ r j * eLp (eSplit.symm (u, w)) j) *
          ∏ i : Fin (n + 1), eLp (eSplit.symm (u, w)) i ^ m i) *
        paperMultivariateNormalPDF C (eLp (eSplit.symm (u, w)))) u := by
    intro u
    have hd := hasDerivAt_update_monomial_mul_density hC m r x₀ u
    dsimp only at hd
    convert hd using 2 <;> simp only [hy_eq]
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hw_df hw_f

/-- **Inverse-Covariance Mixed Recurrence (from Integration by Parts)**:
for any positive-definite covariance matrix `C : Matrix (Fin k) (Fin k) ℝ`,
exponent tuple `m`, and coordinate `r : Fin k`,
`m_r * M_C(m - e_r) = ∑ j, (C⁻¹)_{rj} * M_C(m + e_j)`. -/
theorem mixedMoment_inv_recurrence {k : ℕ} {C : Matrix (Fin k) (Fin k) ℝ}
    (hC : C.PosDef) (m : Fin k → ℕ) (r : Fin k) :
    (if m r = 0 then (0 : ℝ) else (m r : ℝ) * mixedMoment C (Function.update m r (m r - 1))) =
      ∑ j : Fin k, C⁻¹ r j * mixedMoment C (Function.update m j (m j + 1)) := by
  have hibp := integral_partial_mul_density_eq_zero hC m r
  obtain ⟨h1, h2⟩ := integrability_parts_partial_mul_density hC m r
  have hsub :
      (∫ x : EuclideanSpace ℝ (Fin k),
        (if m r = 0 then (0 : ℝ) else
            (m r : ℝ) * ∏ i : Fin k, x i ^ Function.update m r (m r - 1) i) *
          paperMultivariateNormalPDF C x) -
      (∫ x : EuclideanSpace ℝ (Fin k),
        ((∑ j : Fin k, C⁻¹ r j * x j) * ∏ i : Fin k, x i ^ m i) *
          paperMultivariateNormalPDF C x) = 0 := by
    rw [← integral_sub h1 h2]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hibp
    dsimp only [Pi.sub_apply]
    ring
  have heq := sub_eq_zero.mp hsub
  have hlhs :
      (∫ x : EuclideanSpace ℝ (Fin k),
        (if m r = 0 then (0 : ℝ) else
            (m r : ℝ) * ∏ i : Fin k, x i ^ Function.update m r (m r - 1) i) *
          paperMultivariateNormalPDF C x) =
      if m r = 0 then (0 : ℝ) else (m r : ℝ) * mixedMoment C (Function.update m r (m r - 1)) := by
    by_cases hmr : m r = 0
    · simp [hmr]
    · simp only [hmr, ↓reduceIte, mul_assoc, integral_const_mul,
        mixedMoment_eq_integral_density hC]
  have hrhs :
      (∫ x : EuclideanSpace ℝ (Fin k),
        ((∑ j : Fin k, C⁻¹ r j * x j) * ∏ i : Fin k, x i ^ m i) *
          paperMultivariateNormalPDF C x) =
      ∑ j : Fin k, C⁻¹ r j * mixedMoment C (Function.update m j (m j + 1)) := by
    have hterm (j : Fin k) : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
        C⁻¹ r j * ((∏ i : Fin k, x i ^ Function.update m j (m j + 1) i) *
          paperMultivariateNormalPDF C x)) :=
      (integrable_monomial_mul_paperMultivariateNormalPDF hC _).const_mul (C⁻¹ r j)
    have hfun : (fun x : EuclideanSpace ℝ (Fin k) ↦
          ((∑ j : Fin k, C⁻¹ r j * x j) * ∏ i : Fin k, x i ^ m i) *
            paperMultivariateNormalPDF C x) =
        fun x ↦ ∑ j : Fin k, C⁻¹ r j *
          ((∏ i : Fin k, x i ^ Function.update m j (m j + 1) i) *
            paperMultivariateNormalPDF C x) := by
      ext x
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxprod : (∏ i : Fin k, x i ^ Function.update m j (m j + 1) i) =
          x j * ∏ i : Fin k, x i ^ m i := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
          pow_succ']
        have hrest : ∏ i ∈ Finset.univ.erase j, x i ^ Function.update m j (m j + 1) i =
            ∏ i ∈ Finset.univ.erase j, x i ^ m i :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest]
        ring
      rw [hxprod]
      ring
    rw [hfun, integral_finset_sum_real Finset.univ fun j _ ↦ hterm j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, mixedMoment_eq_integral_density hC]
  rw [hlhs, hrhs] at heq
  exact heq

end Papers.arxiv_2202_09900

