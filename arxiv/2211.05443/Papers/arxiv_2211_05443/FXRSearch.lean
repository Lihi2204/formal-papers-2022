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

public import Papers.arxiv_2211_05443.AlgorithmSync
public import Papers.arxiv_2211_05443.FXRMatrix

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Algorithm Analysis and Main Upper Bound (Theorem 1)

This module lifts the 2-dimensional FXR search theorem
(`Papers.arxiv_2211_05443.fxr_exact_angles`)
into the 5-dimensional subspace `ℋ₀ ⊆ ℂ^V`, couples it with two-register synchronization
(`Papers.arxiv_2211_05443.runValue_alg1Unitaries`), establishes the asymptotic `O(N^(2/3))`
query complexity via `Papers.arxiv_2211_05443.tendsto_inner_d`, and proves **Theorem 1
(`thm:intro`)** of Guanzhong Li and Lvzhou Li, *Optimal exact quantum algorithm for the promised
element distinctness problem* (`arXiv:2211.05443`).

## Main results

* `Papers.arxiv_2211_05443.alg1_exact_of_five_le`: exactness of Algorithm 1 (`alg:main_block`)
  for all `N ≥ 5`, `M ≥ N`, `M ≤ 2 ^ m` using `rParam N + 4 * t₁ * (10 * innerT2 N)` queries.
* `Papers.arxiv_2211_05443.theorem_exact_promised_ed`: **Theorem 1 (`thm:intro`)**, an exact
  quantum value-query algorithm solving Problem 1 (`problem:at_most_1`) for all `N ≥ 1`, `M ≥ N`,
  `M ≤ 2 ^ m` with query complexity `O(N^(2/3))`.
* `Papers.arxiv_2211_05443.nonvacuity_promised_ed_five`: concrete non-vacuity witness on
  `N = 5, M = 5, m = 3`.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Filter Topology Cslib.Quantum
open scoped Matrix

/-! ### Lifting `ℋ₁ ⊂ ℋ₀ ⊂ ℂ^V` and Exactness of Algorithm 1 for `N ≥ 5` -/

/-- The unit vector `|R⟩₅ ∈ ℂ⁵` orthogonal to `|T⟩ = e₄` such that
`|ψ₀⟩₅ = √(1 - λ) |R⟩₅ + √λ e₄`. -/
private noncomputable def ketR5 (N r : ℕ) : EuclideanSpace ℂ (Fin 5) :=
  WithLp.toLp 2 fun c ↦
    if c = 4 then 0
    else (((Real.sqrt (1 - targetRatio N r))⁻¹ : ℝ) : ℂ) * (psiZero5 N r).ofLp c

/-- Isometric embedding `ℋ₁ → ℋ₀` (`ℂ² → ℂ⁵`) sending `e₀ ↦ |R⟩₅` and `e₁ ↦ e₄` (`|T⟩`). -/
private noncomputable def embedH1 (N r : ℕ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 5) where
  toFun v :=
    v.ofLp 0 • ketR5 N r + v.ofLp 1 • WithLp.toLp 2 (fun c : Fin 5 ↦ if c = 4 then 1 else 0)
  map_add' v₁ v₂ := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul]
    abel
  map_smul' α v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

private theorem iterate_linearIsometryEquiv_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (U : E ≃ₗᵢ[ℂ] E) (k : ℕ) (c : ℂ) (x : E) :
    U^[k] (c • x) = c • U^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_smul, ih, Function.iterate_succ_apply]

private theorem psiZero5_four {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    (psiZero5 N r).ofLp 4 = ((Real.sqrt (targetRatio N r) : ℝ) : ℂ) := by
  rw [psiZero5_apply, etaCard_ratio_4_total hr hN]
  rfl

private theorem norm_psiZero_eq_one {N r : ℕ} (hr : r < N) : ‖psiZero N r‖ = 1 := by
  have hpos : 0 < Fintype.card (QJVertex N r) := by
    rw [card_qjVertex]
    exact Nat.mul_pos (Nat.choose_pos hr.le) (by omega)
  have hsq : ‖psiZero N r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ v : QJVertex N r,
        ‖(psiZero N r).ofLp v‖ ^ 2 = (Fintype.card (QJVertex N r) : ℝ)⁻¹ := by
      intro v
      rw [psiZero_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private theorem norm_sq_psiZero5 {N r : ℕ} (hr : 2 ≤ r) (hN : r + 3 ≤ N) :
    ∑ c : Fin 5, ‖(psiZero5 N r).ofLp c‖ ^ 2 = 1 := by
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp
  have h1 : ‖embedH0 r (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ (psiZero5 N r)‖ = 1 := by
    rw [embedH0_psiZero5 r _ _ hr hN]
    exact norm_psiZero_eq_one (by omega : r < N)
  rw [norm_embedH0 r hne hr hN] at h1
  have h2 : ‖psiZero5 N r‖ ^ 2 = 1 := by rw [h1, one_pow]
  rwa [EuclideanSpace.norm_sq_eq] at h2

private theorem psiZero5_eq_embedH1 {N r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ N) (hN : r + 3 ≤ N) :
    psiZero5 N r = embedH1 N r (WithLp.toLp 2
      ![((Real.sqrt (1 - targetRatio N r) : ℝ) : ℂ), ((Real.sqrt (targetRatio N r) : ℝ) : ℂ)]) := by
  have hlam := targetRatio_bounds hr h2r
  have hN2 : r + 2 ≤ N := by omega
  have ha_ne : Real.sqrt (1 - targetRatio N r) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [hlam.2])).ne'
  ext c
  simp only [embedH1, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ketR5]
  by_cases hc : c = 4
  · subst hc
    simp [psiZero5_four hr hN2]
  · simp only [hc, ↓reduceIte, mul_zero, add_zero]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_ne, Complex.ofReal_one, one_mul]

private theorem inner_psiZero5_ketR5 {N r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ N) (hN : r + 3 ≤ N) :
    star (psiZero5 N r).ofLp ⬝ᵥ (ketR5 N r).ofLp =
      ((Real.sqrt (1 - targetRatio N r) : ℝ) : ℂ) := by
  have hlam := targetRatio_bounds hr h2r
  have hN2 : r + 2 ≤ N := by omega
  have hsum := norm_sq_psiZero5 hr hN
  have h4 : ‖(psiZero5 N r).ofLp 4‖ ^ 2 = targetRatio N r := by
    rw [psiZero5_four hr hN2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hlam.1.le]
  have hrem : ∑ c ∈ (univ : Finset (Fin 5)).erase 4, ‖(psiZero5 N r).ofLp c‖ ^ 2 =
      1 - targetRatio N r := by
    have := add_sum_erase univ (fun c : Fin 5 ↦ ‖(psiZero5 N r).ofLp c‖ ^ 2) (mem_univ (4 : Fin 5))
    linarith
  have ha_pos : 0 < Real.sqrt (1 - targetRatio N r) := Real.sqrt_pos.mpr (by linarith [hlam.2])
  rw [dotProduct]
  have hterm : ∀ c : Fin 5,
      star (psiZero5 N r).ofLp c * (ketR5 N r).ofLp c =
        if c = 4 then 0
        else (((Real.sqrt (1 - targetRatio N r))⁻¹ : ℝ) : ℂ) *
          ((‖(psiZero5 N r).ofLp c‖ ^ 2 : ℝ) : ℂ) := by
    intro c
    change star (psiZero5 N r).ofLp c *
        (if c = 4 then 0
         else (((Real.sqrt (1 - targetRatio N r))⁻¹ : ℝ) : ℂ) * (psiZero5 N r).ofLp c) = _
    split_ifs
    · simp
    · rw [mul_left_comm]
      congr 1
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm]
  rw [← add_sum_erase _ _ (mem_univ (4 : Fin 5))]
  simp only [↓reduceIte, zero_add]
  have heq : ∑ c ∈ (univ : Finset (Fin 5)).erase 4,
      (if c = 4 then (0 : ℂ)
       else (((Real.sqrt (1 - targetRatio N r))⁻¹ : ℝ) : ℂ) *
        ((‖(psiZero5 N r).ofLp c‖ ^ 2 : ℝ) : ℂ)) =
      (((Real.sqrt (1 - targetRatio N r))⁻¹ : ℝ) : ℂ) *
        ((∑ c ∈ (univ : Finset (Fin 5)).erase 4, ‖(psiZero5 N r).ofLp c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun c hc ↦ ?_
    simp [ne_of_mem_erase hc]
  rw [heq, hrem, ← Complex.ofReal_mul]
  congr 1
  rw [inv_mul_eq_div, div_eq_iff ha_pos.ne', Real.mul_self_sqrt (by linarith [hlam.2])]

private theorem rT5_embedH1 {N r : ℕ} (α : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2 (rT5 α *ᵥ (embedH1 N r v).ofLp) =
      embedH1 N r (WithLp.toLp 2 (fxrSo α *ᵥ v.ofLp)) := by
  ext c
  change (rT5 α *ᵥ (embedH1 N r v).ofLp) c =
    (embedH1 N r (WithLp.toLp 2 (fxrSo α *ᵥ v.ofLp))).ofLp c
  rw [rT5_mulVec_apply, fxrSo_mulVec]
  fin_cases c <;> simp [embedH1, ketR5]

private theorem phaseRotPsiZero5_embedH1 {N r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ N)
    (hN : r + 3 ≤ N) (γ : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2 (phaseRotPsiZero5 N r γ *ᵥ (embedH1 N r v).ofLp) =
      embedH1 N r (WithLp.toLp 2 (fxrSr (targetRatio N r) γ *ᵥ v.ofLp)) := by
  have hN2 : r + 2 ≤ N := by omega
  let a : ℂ := ((Real.sqrt (1 - targetRatio N r) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt (targetRatio N r) : ℝ) : ℂ)
  have hinner :
      star (psiZero5 N r).ofLp ⬝ᵥ (embedH1 N r v).ofLp = a * v.ofLp 0 + b * v.ofLp 1 := by
    have he4 : star (psiZero5 N r).ofLp ⬝ᵥ (fun c : Fin 5 ↦ if c = 4 then (1 : ℂ) else 0) = b := by
      rw [dotProduct]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, Pi.star_apply,
        psiZero5_four hr hN2, Complex.star_def, Complex.conj_ofReal, b]
    change star (psiZero5 N r).ofLp ⬝ᵥ
        (v.ofLp 0 • (ketR5 N r).ofLp +
          v.ofLp 1 • (fun c : Fin 5 ↦ if c = 4 then (1 : ℂ) else 0)) = _
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      inner_psiZero5_ketR5 hr h2r hN, he4]
    ring
  have hpsi : (psiZero5 N r).ofLp =
      a • (ketR5 N r).ofLp + b • (fun c : Fin 5 ↦ if c = 4 then (1 : ℂ) else 0) := by
    have h := congrArg WithLp.ofLp (psiZero5_eq_embedH1 hr h2r hN)
    simpa [embedH1, a, b] using h
  have hfxr0 : (fxrSr (targetRatio N r) γ *ᵥ v.ofLp) 0 =
      v.ofLp 0 - (1 - Complex.exp (Complex.I * γ)) * (a * (a * v.ofLp 0 + b * v.ofLp 1)) :=
    fxrSr_mulVec_zero (targetRatio N r) γ v.ofLp
  have hfxr1 : (fxrSr (targetRatio N r) γ *ᵥ v.ofLp) 1 =
      v.ofLp 1 - (1 - Complex.exp (Complex.I * γ)) * (b * (a * v.ofLp 0 + b * v.ofLp 1)) :=
    fxrSr_mulVec_one (targetRatio N r) γ v.ofLp
  ext c
  have hvmv : (Matrix.vecMulVec (psiZero5 N r).ofLp (star (psiZero5 N r).ofLp) *ᵥ
      (embedH1 N r v).ofLp) c =
      (a * v.ofLp 0 + b * v.ofLp 1) * (psiZero5 N r).ofLp c := by
    rw [← hinner]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    ring
  change (phaseRotPsiZero5 N r γ *ᵥ (embedH1 N r v).ofLp) c =
    (embedH1 N r (WithLp.toLp 2 (fxrSr (targetRatio N r) γ *ᵥ v.ofLp))).ofLp c
  rw [phaseRotPsiZero5_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvmv]
  rw [hpsi]
  simp only [embedH1, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply,
    PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hfxr0, hfxr1]
  ring

private theorem outerStep_embedH1 {N r M : ℕ} {x : Fin N → Fin M} {i₁ i₂ : Fin N}
    (huniq : IsUniqueCollidingPair x i₁ i₂) (hr : 2 ≤ r) (h2r : 2 * r ≤ N) (hN : r + 3 ≤ N)
    {t₂ : ℕ} (ht₂ : 2 ≤ t₂) {θ₁ θ₂ α₁ α₂ : ℝ}
    (h1 : innerCosPhi N r 1 θ₁ θ₂ = -Real.cos ((1 - 2 / (10 : ℝ)) * Real.pi / t₂))
    (h2 : innerCosPhi N r 2 θ₁ θ₂ = -Real.cos (Real.pi / t₂))
    (v : EuclideanSpace ℂ (Fin 2)) :
    let γ : ℝ := ((10 * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2)
    ((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
      (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁)
      (embedH0 r i₁ i₂ (embedH1 N r v)) =
      Complex.exp (Complex.I * (2 * γ : ℝ)) •
        embedH0 r i₁ i₂ (embedH1 N r
          (WithLp.toLp 2 (fxrF (targetRatio N r) γ α₁ α₂ *ᵥ v.ofLp))) := by
  intro γ
  have hsingle : ∀ (α : ℝ) (u : EuclideanSpace ℂ (Fin 2)),
      (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂]
        (markOp x α (embedH0 r i₁ i₂ (embedH1 N r u))) =
        Complex.exp (Complex.I * (γ : ℂ)) •
          embedH0 r i₁ i₂ (embedH1 N r (WithLp.toLp 2 (fxrG (targetRatio N r) γ α *ᵥ u.ofLp))) := by
    intro α u
    rw [markOp_embedH0 r huniq α, rT5_embedH1, walkStep_iterate_embedH0 r huniq.1.ne hr hN,
      u5_pow_eq_phaseRot hr (by omega) ⟨5, rfl⟩ (by omega) ht₂ h1 h2, Matrix.smul_mulVec]
    have hgamma : Complex.I * ((10 * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2) = Complex.I * (γ : ℂ) := by
      dsimp only [γ]; push_cast; ring
    rw [hgamma]
    have hsmul : WithLp.toLp 2 (Complex.exp (Complex.I * (γ : ℂ)) •
        (phaseRotPsiZero5 N r γ *ᵥ (embedH1 N r (WithLp.toLp 2 (fxrSo α *ᵥ u.ofLp))).ofLp)) =
        Complex.exp (Complex.I * (γ : ℂ)) •
          WithLp.toLp 2 (phaseRotPsiZero5 N r γ *ᵥ
            (embedH1 N r (WithLp.toLp 2 (fxrSo α *ᵥ u.ofLp))).ofLp) := rfl
    rw [hsmul, map_smul, phaseRotPsiZero5_embedH1 hr h2r hN, fxrG_mulVec]
  simp only [Function.comp_apply]
  rw [hsingle α₁ v, map_smul, iterate_linearIsometryEquiv_smul, hsingle α₂, smul_smul,
    ← Complex.exp_add]
  congr 1
  · congr 1; push_cast; ring
  · rw [fxrF_mulVec]

/-- Exactness of Algorithm 1 (`alg:main_block`) for a fixed `N ≥ 5`: given any `d, θ₁, θ₂`
from Lemma 2 (`exists_inner_angles`) with `t₂ = innerT2 N` and `γ = 10 t₂ (θ₁ + θ₂) / 2`,
Algorithm 1 with `t₁ = outerIterCount N γ` and `r = rParam N` solves Problem 1 with probability `1`
on every input `x : Fin N → Fin M` (`M ≥ N`, `M ≤ 2 ^ m`) in `r + 40 * t₁ * t₂` queries. -/
theorem alg1_exact_of_five_le {N : ℕ} [NeZero N] (hN : 5 ≤ N) {d θ₁ θ₂ : ℝ}
    (hnot_mult : ∀ k : ℤ, 10 * d * Real.pi ≠ k * (2 * Real.pi))
    (havg : (θ₁ + θ₂) / 2 = Real.pi - d * (Real.pi / innerT2 N))
    (hphi1 : innerCosPhi N (rParam N) 1 θ₁ θ₂ =
      -Real.cos ((1 - 2 / (10 : ℝ)) * (Real.pi / innerT2 N)))
    (hphi2 : innerCosPhi N (rParam N) 2 θ₁ θ₂ = -Real.cos (Real.pi / innerT2 N)) :
    let γ : ℝ := ((10 * innerT2 N : ℕ) : ℝ) * ((θ₁ + θ₂) / 2)
    let t₁ : ℕ := outerIterCount N γ
    ∃ α₁ α₂ : ℝ, ∀ (M m : ℕ), M ≤ 2 ^ m →
      ∀ (x : Fin N → Fin M), HasAtMostOneCollision x →
        ∀ hnorm : ‖runValue (xorStep m M)
            (alg1Unitaries (m := m) (by have := rParam_add_two_lt hN; omega : rParam N < N)
              t₁ (10 * innerT2 N) θ₁ θ₂ α₁ α₂)
            (initWalkState N (rParam N) m) x (rParam N + 4 * t₁ * (10 * innerT2 N))‖ = 1,
        ∃ out : PromisedEDOutput N, IsCorrectOutput x out ∧
          measureOut
            (runValue (xorStep m M)
              (alg1Unitaries (m := m) (by have := rParam_add_two_lt hN; omega : rParam N < N)
                t₁ (10 * innerT2 N) θ₁ θ₂ α₁ α₂)
              (initWalkState N (rParam N) m) x (rParam N + 4 * t₁ * (10 * innerT2 N)))
            hnorm (walkReadout N (rParam N) m) = PMF.pure out := by
  intro γ t₁
  set r : ℕ := rParam N
  set t₂ : ℕ := innerT2 N
  have hr2 : 2 ≤ r := two_le_rParam hN
  have hrlt : r + 2 < N := rParam_add_two_lt hN
  have h2r : 2 * r ≤ N := two_mul_rParam_le hN
  have ht₂_le : Real.pi / 2 * Real.sqrt r ≤ (t₂ : ℝ) := le_innerT2 N
  have ht₂_ge2 : 2 ≤ t₂ := by
    have hsq2 : (1.41 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hsr : Real.sqrt 2 ≤ Real.sqrt r := Real.sqrt_le_sqrt (by exact_mod_cast hr2)
    have h2 : (2 : ℝ) < (t₂ : ℝ) := by nlinarith
    exact_mod_cast h2.le
  have ht₂_pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (by omega)
  have hlam := targetRatio_bounds hr2 h2r
  have hγ_half : γ / 2 = (5 * t₂ : ℕ) * Real.pi - 5 * d * Real.pi := by
    dsimp only [γ]
    rw [havg]
    push_cast
    field_simp [ht₂_pos.ne']
    ring
  have hsin_ne : Real.sin (γ / 2) ≠ 0 := by
    rw [hγ_half]
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have h10 : 10 * d * Real.pi = (((5 * t₂ : ℤ) - k) : ℤ) * (2 * Real.pi) := by
      push_cast at hk; push_cast; linarith
    exact hnot_mult ((5 * t₂ : ℤ) - k) h10
  let θ₀ : ℝ := Real.arcsin (Real.sqrt (targetRatio N r) * Real.sin (γ / 2))
  have hu_ne : Real.sqrt (targetRatio N r) * Real.sin (γ / 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hlam.1).ne' hsin_ne
  have hθ_ne : θ₀ ≠ 0 := by
    intro h0
    have h1 := congrArg Real.sin h0
    have hu_le : |Real.sqrt (targetRatio N r) * Real.sin (γ / 2)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.sqrt (targetRatio N r) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith [hlam.2]
      calc Real.sqrt (targetRatio N r) * |Real.sin (γ / 2)|
          ≤ 1 * 1 := mul_le_mul hsq (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [Real.sin_arcsin (abs_le.mp hu_le).1 (abs_le.mp hu_le).2, Real.sin_zero] at h1
    exact hu_ne h1
  have h4θ_pos : 0 < |4 * θ₀| := abs_pos.mpr (mul_ne_zero (by norm_num) hθ_ne)
  have h4θ_lt : |4 * θ₀| < Real.pi := by
    have hsqrt_lt : Real.sqrt (targetRatio N r) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact hlam.2
    have hu_lt : |Real.sqrt (targetRatio N r) * Real.sin (γ / 2)| < 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (targetRatio N r) * |Real.sin (γ / 2)|
          ≤ Real.sqrt (targetRatio N r) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
        _ < 1 / 2 := by linarith
    have hu_mem : Real.sqrt (targetRatio N r) * Real.sin (γ / 2) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp hu_lt).1], by linarith [(abs_lt.mp hu_lt).2]⟩
    have hθ_lt : |θ₀| < Real.pi / 6 := by
      dsimp only [θ₀]
      rw [abs_lt]
      constructor
      · have h := Real.strictMonoOn_arcsin (by norm_num : -(1 / 2 : ℝ) ∈ Set.Icc (-1) 1) hu_mem
          (by linarith [(abs_lt.mp hu_lt).1])
        rwa [Real.arcsin_neg, arcsin_one_half] at h
      · have h := Real.strictMonoOn_arcsin hu_mem (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1)
          (by linarith [(abs_lt.mp hu_lt).2])
        rwa [arcsin_one_half] at h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [Real.pi_pos]
  have hphi0_pos : 0 < fxrPhi0 (targetRatio N r) γ :=
    lt_min h4θ_pos (by linarith)
  have hphi0_le_half : fxrPhi0 (targetRatio N r) γ ≤ Real.pi / 2 :=
    fxrPhi0_le_pi_div_two (targetRatio N r) γ
  have ht₁_ge2 : 2 ≤ t₁ := by
    have h2le : (2 : ℝ) ≤ Real.pi / fxrPhi0 (targetRatio N r) γ := by
      rw [le_div_iff₀ hphi0_pos]; linarith
    have hceil : Real.pi / fxrPhi0 (targetRatio N r) γ ≤ (t₁ : ℝ) := le_outerIterCount N γ
    exact_mod_cast (h2le.trans hceil)
  have ht₁_bound : Real.pi / (t₁ : ℝ) ≤ |4 * θ₀| := by
    have ht₁_pos : (0 : ℝ) < t₁ := Nat.cast_pos.mpr (by omega)
    have hceil : Real.pi / fxrPhi0 (targetRatio N r) γ ≤ (t₁ : ℝ) := le_outerIterCount N γ
    have h1 : Real.pi / (t₁ : ℝ) ≤ fxrPhi0 (targetRatio N r) γ := by
      rw [div_le_iff₀ ht₁_pos]
      rw [div_le_iff₀ hphi0_pos] at hceil
      linarith
    exact h1.trans (min_le_left _ _)
  obtain ⟨α₁, α₂, ζ, _, hfxr⟩ := fxr_exact_angles hlam.1 hlam.2 hsin_ne ht₁_ge2 ht₁_bound
  refine ⟨α₁, α₂, fun M m hM x hprom hnorm ↦ ?_⟩
  have hrun := runValue_alg1Unitaries (m := m) (by omega : r < N) hM t₁ (10 * t₂) (by omega)
    θ₁ θ₂ α₁ α₂ x
  rcases hprom with hdist | ⟨i₁, i₂, huniq⟩
  · refine ⟨none, hdist, ?_⟩
    have hnorm' : ‖syncedState (m := m) x
        ((((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
          (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁)^[t₁])
            (psiZero N r))‖ = 1 := by
      rwa [← hrun]
    have hm := measureOut_synced_allDistinct hM hdist hnorm'
    rw [← hm]
    ext out
    simp only [measureOut_eq_ofReal_measureProb]
    dsimp only [r] at hrun ⊢
    rw [hrun]
  · refine ⟨some ⟨(i₁, i₂), huniq.1⟩, huniq, ?_⟩
    have hphi1' : innerCosPhi N r 1 θ₁ θ₂ = -Real.cos ((1 - 2 / (10 : ℝ)) * Real.pi / t₂) := by
      rw [hphi1]; congr 2; ring
    have hiter : ∀ k : ℕ,
        (((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
          (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁)^[k]) (psiZero N r) =
          Complex.exp (Complex.I * ((k : ℝ) * (2 * γ) : ℝ)) •
            embedH0 r i₁ i₂ (embedH1 N r (WithLp.toLp 2
              ((fxrF (targetRatio N r) γ α₁ α₂ ^ k) *ᵥ
                ![((Real.sqrt (1 - targetRatio N r) : ℝ) : ℂ),
                  ((Real.sqrt (targetRatio N r) : ℝ) : ℂ)]))) := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, one_smul, pow_zero, Matrix.one_mulVec]
        rw [← psiZero5_eq_embedH1 hr2 h2r (by omega), embedH0_psiZero5 r i₁ i₂ hr2 (by omega)]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hlin : ∀ (c : ℂ) (φ : EuclideanSpace ℂ (QJVertex N r)),
            ((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
              (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁) (c • φ) =
            c • ((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
              (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁) φ := by
          intro c φ
          simp only [Function.comp_apply, map_smul, iterate_linearIsometryEquiv_smul]
        rw [hlin, outerStep_embedH1 huniq hr2 h2r (by omega) ht₂_ge2 hphi1' hphi2, smul_smul,
          ← Complex.exp_add]
        have hphase : Complex.I * ((k : ℝ) * (2 * γ) : ℝ) + Complex.I * ((2 * γ : ℝ) : ℂ) =
            Complex.I * (((k + 1 : ℕ) : ℝ) * (2 * γ) : ℝ) := by
          push_cast; ring
        have hvec : fxrF (targetRatio N r) γ α₁ α₂ *ᵥ
            ((fxrF (targetRatio N r) γ α₁ α₂ ^ k) *ᵥ
              ![((Real.sqrt (1 - targetRatio N r) : ℝ) : ℂ),
                ((Real.sqrt (targetRatio N r) : ℝ) : ℂ)]) =
            (fxrF (targetRatio N r) γ α₁ α₂ ^ (k + 1)) *ᵥ
              ![((Real.sqrt (1 - targetRatio N r) : ℝ) : ℂ),
                ((Real.sqrt (targetRatio N r) : ℝ) : ℂ)] := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        rw [hphase, hvec]
    have hfinal_walk :
        (((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
          (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁)^[t₁]) (psiZero N r) =
          (Complex.exp (Complex.I * ((t₁ : ℝ) * (2 * γ) : ℝ)) * ζ) • etaKet r i₁ i₂ 4 := by
      rw [hiter t₁, hfxr]
      have he4 : embedH0 r i₁ i₂ (embedH1 N r (WithLp.toLp 2 (ζ • ![0, 1]))) =
          ζ • etaKet r i₁ i₂ 4 := by
        ext v
        simp only [embedH0_apply, embedH1, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_zero, zero_smul, zero_add, PiLp.smul_apply, mul_one, etaKet_apply]
        by_cases hv : etaClass i₁ i₂ v = 4 <;> simp [hv]
      rw [he4, smul_smul]
    have hnorm' : ‖syncedState (m := m) x
        ((((walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₂ ∘
          (walkStep (by omega : r < N) θ₁ θ₂)^[10 * t₂] ∘ markOp x α₁)^[t₁])
            (psiZero N r))‖ = 1 := by
      rwa [← hrun]
    have hm := measureOut_synced_target hM huniq
      (Complex.exp (Complex.I * ((t₁ : ℝ) * (2 * γ) : ℝ)) * ζ) hfinal_walk hnorm'
    rw [← hm]
    ext out
    simp only [measureOut_eq_ofReal_measureProb]
    dsimp only [r] at hrun ⊢
    rw [hrun]

/-! ### Exact `N`-Query Full-Scan Algorithm for Small `N` (`1 ≤ N ≤ 4`) -/

private abbrev ScanWork (N m : ℕ) := Fin N → BitWord m

private abbrev ScanState (N m : ℕ) := ValueState (Fin N) (BitWord m) (ScanWork N m)

private noncomputable def scanSwap {N m : ℕ} [NeZero N] (k : Fin N) :
    ScanState N m ≃ₗᵢ[ℂ] ScanState N m where
  toFun ψ := WithLp.toLp 2 fun p ↦
    ψ.ofLp (Equiv.swap 0 k p.1, p.2.2 k, Function.update p.2.2 k p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := WithLp.toLp 2 fun p ↦
    ψ.ofLp (Equiv.swap 0 k p.1, p.2.2 k, Function.update p.2.2 k p.2.1)
  left_inv ψ := by
    ext ⟨q, b, f⟩
    simp [Function.update_idem, Function.update_eq_self]
  right_inv ψ := by
    ext ⟨q, b, f⟩
    simp [Function.update_idem, Function.update_eq_self]
  norm_map' ψ := by
    let e : (Fin N × BitWord m × ScanWork N m) ≃ (Fin N × BitWord m × ScanWork N m) :=
      { toFun := fun p ↦ (Equiv.swap 0 k p.1, p.2.2 k, Function.update p.2.2 k p.2.1)
        invFun := fun p ↦ (Equiv.swap 0 k p.1, p.2.2 k, Function.update p.2.2 k p.2.1)
        left_inv := fun ⟨q, b, f⟩ ↦ by simp [Function.update_idem, Function.update_eq_self]
        right_inv := fun ⟨q, b, f⟩ ↦ by simp [Function.update_idem, Function.update_eq_self] }
    have hsq : ‖(WithLp.toLp 2 fun p ↦ ψ.ofLp (e p) : ScanState N m)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem scanSwap_apply {N m : ℕ} [NeZero N] (k : Fin N) (ψ : ScanState N m)
    (p : Fin N × BitWord m × ScanWork N m) :
    (scanSwap k ψ).ofLp p = ψ.ofLp (Equiv.swap 0 k p.1, p.2.2 k, Function.update p.2.2 k p.2.1) :=
  rfl

private noncomputable def scanInit (N m : ℕ) [NeZero N] : ScanState N m :=
  WithLp.toLp 2 fun p ↦ if p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 0 then 1 else 0

private noncomputable def scanReadout (N m : ℕ) (p : Fin N × BitWord m × ScanWork N m) :
    PromisedEDOutput N := by
  classical
  exact if h : ∃ a b : Fin N, a < b ∧ p.2.2 a = p.2.2 b then
    let a := Classical.choose h
    let hb := Classical.choose_spec h
    let b := Classical.choose hb
    let hab := Classical.choose_spec hb
    some ⟨(a, b), hab.1⟩
  else none

private theorem scan_exact (N M m : ℕ) [NeZero N] (hM : M ≤ 2 ^ m) :
    ∃ (U : ℕ → ScanState N m →ₗᵢ[ℂ] ScanState N m),
      ‖scanInit N m‖ = 1 ∧
      ∀ x : Fin N → Fin M, HasAtMostOneCollision x →
        ∀ hnorm : ‖runValue (xorStep m M) U (scanInit N m) x N‖ = 1,
        ∃ out : PromisedEDOutput N, IsCorrectOutput x out ∧
          measureOut (runValue (xorStep m M) U (scanInit N m) x N) hnorm (scanReadout N m) =
            PMF.pure out := by
  let pairs : List ((ScanState N m ≃ₗᵢ[ℂ] ScanState N m) × (ScanState N m ≃ₗᵢ[ℂ] ScanState N m)) :=
    (List.finRange N).map fun k ↦ (scanSwap k, scanSwap k)
  refine ⟨scheduleOfPairs pairs, ?_, ?_⟩
  · have hsq : ‖scanInit N m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ p : Fin N × BitWord m × ScanWork N m,
          ‖(scanInit N m).ofLp p‖ ^ 2 = if p = (0, 0, 0) then 1 else 0 := by
        rintro ⟨q, b, f⟩
        simp only [scanInit, Prod.mk.injEq]
        split_ifs <;> simp
      simp [hterm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  · intro x hprom hnorm
    let prefState (k : ℕ) : ScanState N m :=
      WithLp.toLp 2 fun p ↦
        if p.1 = 0 ∧ p.2.1 = 0 ∧
            p.2.2 = fun j : Fin N ↦ if j.val < k then bitEncode m (x j) else 0
        then 1 else 0
    have hstep : ∀ (k : Fin N),
        scanSwap k (valueOracle (xorStep m M) x (scanSwap k (prefState k.val))) =
          prefState (k.val + 1) := by
      intro k
      ext ⟨q, b, f⟩
      simp only [scanSwap_apply, valueOracle_apply, xorStep_apply, prefState,
        Equiv.swap_apply_self, Function.update_idem, Function.update_self]
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨rfl, rfl, hf⟩
        refine ⟨rfl, rfl, ?_⟩
        funext j
        have hj := congrFun hf j
        by_cases hjk : j = k
        · subst hjk
          simp only [Equiv.swap_apply_left, Function.update_self, Nat.lt_irrefl, ↓reduceIte] at hj
          have hfk : f j = bitEncode m (x j) := by
            have := congrArg (· + bitEncode m (x j)) hj
            simpa only [add_assoc, bitWord_add_self, add_zero, zero_add] using this
          simp [hfk]
        · simp only [Function.update_of_ne hjk] at hj
          have hlt_iff : j.val < k.val + 1 ↔ j.val < k.val := by
            have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
            omega
          simpa only [hlt_iff] using hj
      · rintro ⟨rfl, rfl, hf⟩
        refine ⟨rfl, rfl, ?_⟩
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp only [Equiv.swap_apply_left, Function.update_self, Nat.lt_irrefl, ↓reduceIte]
          rw [hf]
          simp [bitWord_add_self]
        · simp only [Function.update_of_ne hjk]
          rw [hf]
          have hlt_iff : j.val < k.val + 1 ↔ j.val < k.val := by
            have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
            omega
          simp [hlt_iff]
    have hfold : ∀ k (hk : k ≤ N),
        ((List.finRange N).take k).foldl
          (fun ψ j ↦ scanSwap j (valueOracle (xorStep m M) x (scanSwap j ψ))) (scanInit N m) =
          prefState k := by
      intro k
      induction k with
      | zero =>
        intro _
        ext ⟨q, b, f⟩
        simp only [List.take_zero, List.foldl_nil, scanInit, prefState, Nat.not_lt_zero,
          ↓reduceIte]
        have h0fun : (fun _ : Fin N ↦ (0 : BitWord m)) = (0 : ScanWork N m) := rfl
        rw [h0fun]
      | succ k ih =>
        intro hk
        have hlt : k < (List.finRange N).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih (by omega)]
        have hget : (List.finRange N)[k]'hlt = ⟨k, by omega⟩ := by simp
        rw [hget]
        exact hstep ⟨k, by omega⟩
    have hfinal : runValue (xorStep m M) (scheduleOfPairs pairs) (scanInit N m) x N =
        WithLp.toLp 2 fun p : Fin N × BitWord m × ScanWork N m ↦
          if p = (0, 0, fun j ↦ bitEncode m (x j)) then (1 : ℂ) else 0 := by
      have hlen : pairs.length = N := by simp [pairs]
      have hrun_eq : runValue (xorStep m M) (scheduleOfPairs pairs) (scanInit N m) x N =
          runValue (xorStep m M) (scheduleOfPairs pairs) (scanInit N m) x pairs.length := by
        rw [hlen]
      rw [hrun_eq, runValue_scheduleOfPairs]
      have hmap : pairs.foldl (fun ψ pr ↦ pr.2 (valueOracle (xorStep m M) x (pr.1 ψ)))
          (scanInit N m) =
          (List.finRange N).foldl
            (fun ψ j ↦ scanSwap j (valueOracle (xorStep m M) x (scanSwap j ψ)))
            (scanInit N m) := by
        dsimp only [pairs]; rw [List.foldl_map]
      rw [hmap]
      have hN' := hfold N le_rfl
      rw [show (List.finRange N).take N = List.finRange N by simp] at hN'
      rw [hN']
      ext ⟨q, b, f⟩
      simp only [prefState, Fin.is_lt, ↓reduceIte, Prod.mk.injEq]
    let p₀ : Fin N × BitWord m × ScanWork N m := (0, 0, fun j ↦ bitEncode m (x j))
    have hmeas : ∀ out : PromisedEDOutput N, scanReadout N m p₀ = out →
        measureOut (runValue (xorStep m M) (scheduleOfPairs pairs) (scanInit N m) x N)
          hnorm (scanReadout N m) = PMF.pure out := by
      intro out hout
      ext o
      rw [measureOut_eq_ofReal_measureProb, PMF.pure_apply]
      have hprob : measureProb (runValue (xorStep m M) (scheduleOfPairs pairs) (scanInit N m) x N)
          {p | scanReadout N m p = o} = if o = out then 1 else 0 := by
        rw [measureProb, hfinal]
        change (∑ p ∈ univ.filter (fun p ↦ scanReadout N m p = o),
            ‖(if p = p₀ then (1 : ℂ) else 0)‖ ^ 2) = if o = out then 1 else 0
        have hterm : ∀ p : Fin N × BitWord m × ScanWork N m,
            ‖(if p = p₀ then (1 : ℂ) else 0)‖ ^ 2 = if p = p₀ then 1 else 0 := by
          intro p; split_ifs <;> simp
        simp_rw [hterm]
        by_cases ho : o = out
        · subst ho
          have hmem : p₀ ∈ univ.filter (fun p ↦ scanReadout N m p = o) := by
            simp [hout]
          rw [Finset.sum_ite_eq']
          simp [hmem]
        · have hmem : p₀ ∉ univ.filter (fun p ↦ scanReadout N m p = o) := by
            simp [hout, Ne.symm ho]
          rw [Finset.sum_ite_eq']
          simp [ho, hmem]
      by_cases ho : o = out
      · subst ho
        simp only [↓reduceIte, hprob, ENNReal.ofReal_one]
      · simp only [ho, ↓reduceIte, hprob, ENNReal.ofReal_zero]
    rcases hprom with hdist | ⟨i₁, i₂, huniq⟩
    · refine ⟨none, hdist, hmeas none ?_⟩
      classical
      have hneg : ¬ ∃ a b : Fin N, a < b ∧ p₀.2.2 a = p₀.2.2 b := by
        rintro ⟨a, b, hab, heq⟩
        exact hab.ne (hdist (bitEncode_injective hM heq))
      simp [scanReadout, hneg]
    · refine ⟨some ⟨(i₁, i₂), huniq.1⟩, huniq, hmeas _ ?_⟩
      classical
      have hex : ∃ a b : Fin N, a < b ∧ p₀.2.2 a = p₀.2.2 b :=
        ⟨i₁, i₂, huniq.1, by simp [p₀, huniq.2.1]⟩
      simp only [scanReadout, hex, ↓reduceDIte]
      congr 1
      set a := Classical.choose hex
      set b := Classical.choose (Classical.choose_spec hex)
      have hab : a < b ∧ p₀.2.2 a = p₀.2.2 b := Classical.choose_spec (Classical.choose_spec hex)
      have heq : x a = x b := bitEncode_injective hM hab.2
      exact Subtype.ext (Prod.ext (huniq.2.2 a b hab.1 heq).1 (huniq.2.2 a b hab.1 heq).2)

/-! ### Asymptotic `O(N^(2/3))` Query Complexity and Theorem 1 (`thm:intro`) -/

/-- Canonical chosen inner-loop parameters `(d, θ₁, θ₂)` for all `N : ℕ` (used for `N ≥ 5`). -/
private noncomputable def alg1D (N : ℕ) : ℝ :=
  if hN : 5 ≤ N then Classical.choose (exists_inner_angles hN (le_innerT2 N)) else 1 / 2

private noncomputable def alg1Theta1 (N : ℕ) : ℝ :=
  if hN : 5 ≤ N then
    Classical.choose (Classical.choose_spec (exists_inner_angles hN (le_innerT2 N)))
  else 0

private noncomputable def alg1Theta2 (N : ℕ) : ℝ :=
  if hN : 5 ≤ N then
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (exists_inner_angles hN (le_innerT2 N))))
  else 0

private noncomputable def alg1Gamma (N : ℕ) : ℝ :=
  ((10 * innerT2 N : ℕ) : ℝ) * ((alg1Theta1 N + alg1Theta2 N) / 2)

private theorem alg1Params_spec {N : ℕ} (hN : 5 ≤ N) :
    alg1D N ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ k : ℤ, 10 * alg1D N * Real.pi ≠ k * (2 * Real.pi)) ∧
    cosRatio (alg1D N) (1 - 2 / (10 : ℝ)) (Real.pi / innerT2 N) =
      2 * (1 + 1 / ((N : ℝ) - 2)) ∧
    (alg1Theta1 N + alg1Theta2 N) / 2 = Real.pi - alg1D N * (Real.pi / innerT2 N) ∧
    innerCosPhi N (rParam N) 1 (alg1Theta1 N) (alg1Theta2 N) =
      -Real.cos ((1 - 2 / (10 : ℝ)) * (Real.pi / innerT2 N)) ∧
    innerCosPhi N (rParam N) 2 (alg1Theta1 N) (alg1Theta2 N) =
      -Real.cos (Real.pi / innerT2 N) := by
  have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_inner_angles hN (le_innerT2 N))))
  simp only [alg1D, alg1Theta1, alg1Theta2, hN, ↓reduceDIte]
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

private theorem eventually_query_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 5 ≤ N →
      ((rParam N + 4 * outerIterCount N (alg1Gamma N) * (10 * innerT2 N) : ℕ) : ℝ) ≤
        C * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  have hd_tend : Tendsto alg1D atTop (nhds (Real.sqrt 7 / 5)) :=
    tendsto_inner_d (t₂ := innerT2) (d := alg1D)
      (fun N _ ↦ le_innerT2 N)
      (fun N hN ↦ (alg1Params_spec hN).1)
      (fun N hN ↦ (alg1Params_spec hN).2.2.1)
  have h5d_tend : Tendsto (fun N ↦ 5 * alg1D N) atTop (nhds (Real.sqrt 7)) := by
    have h := hd_tend.const_mul 5
    have h5 : (5 : ℝ) * (Real.sqrt 7 / 5) = Real.sqrt 7 := by ring
    rwa [h5] at h
  have hsqrt7_gt : (2.6 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt7_lt : Real.sqrt 7 < (2.7 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hev_5d : ∀ᶠ N in atTop, 5 * alg1D N ∈ Set.Ioo (2.6 : ℝ) 2.7 :=
    h5d_tend.eventually (Ioo_mem_nhds hsqrt7_gt hsqrt7_lt)
  rw [Filter.eventually_atTop] at hev_5d
  obtain ⟨N₁, hN₁⟩ := hev_5d
  let N₀ : ℕ := max 8 N₁
  have hsin_lb : ∀ N ≥ N₀, (1 / 2 : ℝ) ≤ |Real.sin (alg1Gamma N / 2)| := by
    intro N hN
    have hN5 : 5 ≤ N := by omega
    have h5d := hN₁ N (by omega)
    have ht₂_pos : (0 : ℝ) < innerT2 N := by
      have hr2 := two_le_rParam hN5
      have hce : Real.pi / 2 * Real.sqrt (rParam N) ≤ (innerT2 N : ℝ) := le_innerT2 N
      have hpos : 0 < Real.pi / 2 * Real.sqrt (rParam N) := by
        have : (0 : ℝ) < rParam N := Nat.cast_pos.mpr (by omega)
        positivity
      linarith
    have hγ_half : alg1Gamma N / 2 = (5 * innerT2 N : ℕ) * Real.pi - 5 * alg1D N * Real.pi := by
      dsimp only [alg1Gamma]
      rw [(alg1Params_spec hN5).2.2.2.1]
      push_cast
      field_simp [ht₂_pos.ne']
      ring
    have habs_sin : |Real.sin (alg1Gamma N / 2)| = |Real.sin (5 * alg1D N * Real.pi)| := by
      rw [hγ_half, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, abs_neg,
        Real.cos_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs_sin]
    let u : ℝ := 5 * alg1D N * Real.pi - 2 * Real.pi
    have hu_eq : Real.sin (5 * alg1D N * Real.pi) = Real.sin u := by
      have : 5 * alg1D N * Real.pi = u + 2 * Real.pi := by dsimp only [u]; ring
      rw [this, Real.sin_add_two_pi]
    have hu_lo : Real.pi / 2 ≤ u := by dsimp only [u]; nlinarith [h5d.1, Real.pi_pos]
    have hu_hi : u ≤ 3 * Real.pi / 4 := by dsimp only [u]; nlinarith [h5d.2, Real.pi_pos]
    have hsin_ge : Real.sin (3 * Real.pi / 4) ≤ Real.sin u := by
      have h1 : Real.sin u = Real.sin (Real.pi - u) := (Real.sin_pi_sub u).symm
      have h2 : Real.sin (3 * Real.pi / 4) = Real.sin (Real.pi / 4) := by
        rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
      rw [h1, h2]
      refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ (by linarith)
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin34 : (1 / 2 : ℝ) ≤ Real.sin (3 * Real.pi / 4) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    rw [hu_eq]
    exact (hsin34.trans hsin_ge).trans (le_abs_self _)
  have hbig : ∀ N ≥ N₀,
      ((rParam N + 4 * outerIterCount N (alg1Gamma N) * (10 * innerT2 N) : ℕ) : ℝ) ≤
        1000 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    intro N hN
    have hN5 : 5 ≤ N := by omega
    have hN8 : 8 ≤ N := by omega
    have hr2 : 2 ≤ rParam N := two_le_rParam hN5
    have h2r : 2 * rParam N ≤ N := two_mul_rParam_le hN5
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN23_pos : (0 : ℝ) < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hN13_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hN13_sq : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hN13_cube : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    have hN13_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have h8 : (2 : ℝ) ^ 3 ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
        rw [hN13_cube]; exact_mod_cast hN8
      nlinarith [hN13_pos]
    have hN23_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith [hN13_sq, hN13_ge2]
    have hr_ub : (rParam N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := rParam_le N
    have hr_lb : (1 / 2 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (rParam N : ℝ) := by
      have h1 : (N : ℝ) ^ ((2 : ℝ) / 3) - 1 < (rParam N : ℝ) := by
        linarith [lt_rParam_add_one N]
      linarith
    have ht₂_ub : (innerT2 N : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have hce : (innerT2 N : ℝ) < Real.pi / 2 * Real.sqrt (rParam N) + 1 :=
        innerT2_lt_add_one N
      have hsr : Real.sqrt (rParam N) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_le_left hN13_pos.le, hN13_sq]; exact hr_ub
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.sqrt_nonneg (rParam N)]
    have hlam_lb : (1 / 16 : ℝ) / ((N : ℝ) ^ ((2 : ℝ) / 3)) ≤ targetRatio N (rParam N) := by
      rw [targetRatio_eq_div]
      have hr1 : (1 / 2 : ℝ) * (rParam N : ℝ) ≤ (rParam N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (rParam N : ℝ) := by exact_mod_cast hr2
        linarith
      have hnum : (1 / 8 : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤
          (rParam N : ℝ) * ((rParam N : ℝ) - 1) := by
        nlinarith [hr_lb, hr1]
      have hden_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
        have : (8 : ℝ) ≤ N := by exact_mod_cast hN8
        nlinarith
      have hden_le : (N : ℝ) * ((N : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hNsq : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (N : ℝ) ^ 2 =
          1 / (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (N : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
        field_simp [hN23_pos.ne', hN_pos.ne']
        linarith [h1]
      calc (1 / 16 : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3)
          ≤ (1 / 8 : ℝ) * (1 / (N : ℝ) ^ ((2 : ℝ) / 3)) := by
            rw [show (1 / 8 : ℝ) * (1 / (N : ℝ) ^ ((2 : ℝ) / 3)) =
              (1 / 8 : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) hN23_pos.le
        _ = (1 / 8 : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (N : ℝ) ^ 2 := by
            rw [← hNsq]; ring
        _ ≤ (rParam N : ℝ) * ((rParam N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hden_pos]
            nlinarith [hnum, hden_le, hden_pos]
    have hsqrt_lam_lb : (1 / 4 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        Real.sqrt (targetRatio N (rParam N)) := by
      have h1 := Real.sqrt_le_sqrt hlam_lb
      have h2 : Real.sqrt ((1 / 16 : ℝ) / (N : ℝ) ^ ((2 : ℝ) / 3)) =
          (1 / 4 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_div (by norm_num), ← hN13_sq, Real.sqrt_sq hN13_pos.le,
          show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h2] at h1
    have hphi0_lb : (1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        fxrPhi0 (targetRatio N (rParam N)) (alg1Gamma N) := by
      have hlam := targetRatio_bounds hr2 h2r
      let u := Real.sqrt (targetRatio N (rParam N)) * Real.sin (alg1Gamma N / 2)
      have hu_lb : (1 / 8 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ |u| := by
        dsimp only [u]
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc (1 / 8 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)
            = ((1 / 4 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) * (1 / 2) := by ring
          _ ≤ Real.sqrt (targetRatio N (rParam N)) * |Real.sin (alg1Gamma N / 2)| :=
              mul_le_mul hsqrt_lam_lb (hsin_lb N hN) (by norm_num) (Real.sqrt_nonneg _)
      have hu_le1 : |u| ≤ 1 := by
        dsimp only [u]
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq : Real.sqrt (targetRatio N (rParam N)) ≤ 1 := by
          rw [Real.sqrt_le_one]; linarith [hlam.2]
        calc Real.sqrt (targetRatio N (rParam N)) * |Real.sin (alg1Gamma N / 2)|
            ≤ 1 * 1 := mul_le_mul hsq (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have harcsin_ge : |u| ≤ |Real.arcsin u| := by
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu, abs_of_nonneg (Real.arcsin_nonneg.mpr hu)]
          have h := Real.sin_le (Real.arcsin_nonneg.mpr hu)
          rwa [Real.sin_arcsin (abs_le.mp hu_le1).1 (abs_le.mp hu_le1).2] at h
        · rw [abs_of_nonpos hu, abs_of_nonpos (Real.arcsin_nonpos.mpr hu)]
          have h := Real.sin_le (Real.arcsin_nonneg.mpr (neg_nonneg.mpr hu))
          rw [Real.arcsin_neg] at h
          have hsin_neg : Real.sin (-Real.arcsin u) = -u := by
            rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp hu_le1).1 (abs_le.mp hu_le1).2]
          linarith
      have h4_ge : (1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ |4 * Real.arcsin u| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h4eq : (1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) =
            4 * ((1 / 8 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        linarith
      have h4_lt : |4 * Real.arcsin u| ≤ 2 * Real.pi / 3 := by
        have hsqrt_lt : Real.sqrt (targetRatio N (rParam N)) ≤ 1 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num; exact hlam.2.le
        have hu_half : |u| ≤ 1 / 2 := by
          dsimp only [u]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc Real.sqrt (targetRatio N (rParam N)) * |Real.sin (alg1Gamma N / 2)|
              ≤ (1 / 2) * 1 := mul_le_mul hsqrt_lt (Real.abs_sin_le_one _) (abs_nonneg _)
                (by norm_num)
            _ = 1 / 2 := mul_one _
        have hθ_le : |Real.arcsin u| ≤ Real.pi / 6 := by
          rw [abs_le]
          constructor
          · have := Real.arcsin_le_arcsin (abs_le.mp hu_half).1
            rwa [Real.arcsin_neg, arcsin_one_half] at this
          · have := Real.arcsin_le_arcsin (abs_le.mp hu_half).2
            rwa [arcsin_one_half] at this
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hpi3 : (1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ Real.pi - |4 * Real.arcsin u| := by
        have h1 : (1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 4 := by
          rw [div_le_iff₀ hN13_pos]; linarith [hN13_ge2]
        linarith [Real.pi_gt_three]
      exact le_min h4_ge hpi3
    have ht₁_ub : (outerIterCount N (alg1Gamma N) : ℝ) ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have hphi0_pos : 0 < fxrPhi0 (targetRatio N (rParam N)) (alg1Gamma N) :=
        lt_of_lt_of_le (by positivity) hphi0_lb
      have hce : (outerIterCount N (alg1Gamma N) : ℝ) <
          Real.pi / fxrPhi0 (targetRatio N (rParam N)) (alg1Gamma N) + 1 :=
        outerIterCount_lt_add_one hphi0_pos
      have hdiv : Real.pi / fxrPhi0 (targetRatio N (rParam N)) (alg1Gamma N) ≤
          2 * Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [div_le_iff₀ hphi0_pos]
        have h1 : Real.pi = 2 * Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3) *
            ((1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by
          field_simp [hN13_pos.ne']
        calc Real.pi = 2 * Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3) *
              ((1 / 2 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) := h1
          _ ≤ 2 * Real.pi * (N : ℝ) ^ ((1 : ℝ) / 3) *
              fxrPhi0 (targetRatio N (rParam N)) (alg1Gamma N) :=
              mul_le_mul_of_nonneg_left hphi0_lb (by positivity)
      have hpi35 : Real.pi < 3.5 := by linarith [Real.pi_lt_d2]
      nlinarith [hN13_ge2]
    push_cast
    have hprod : (outerIterCount N (alg1Gamma N) : ℝ) * (innerT2 N : ℝ) ≤
        24 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 := mul_le_mul ht₁_ub ht₂_ub (Nat.cast_nonneg _) (by positivity)
      calc (outerIterCount N (alg1Gamma N) : ℝ) * (innerT2 N : ℝ)
          ≤ 8 * (N : ℝ) ^ ((1 : ℝ) / 3) * (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) := h1
        _ = 24 * ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
        _ = 24 * (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [hN13_sq]
    nlinarith [hr_ub, hprod, hN23_pos]
  let f : ℕ → ℝ := fun N ↦
    ((rParam N + 4 * outerIterCount N (alg1Gamma N) * (10 * innerT2 N) : ℕ) : ℝ) /
      (N : ℝ) ^ ((2 : ℝ) / 3)
  let C : ℝ := max 1000 (∑ N ∈ Finset.range N₀, f N)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN23_pos : (0 : ℝ) < (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
  by_cases hlt : N < N₀
  · have hf_le : f N ≤ ∑ k ∈ Finset.range N₀, f k :=
      single_le_sum (fun k _ ↦ by dsimp only [f]; positivity) (mem_range.mpr hlt)
    have hfC : f N ≤ C := hf_le.trans (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_right hfC hN23_pos.le
    dsimp only [f] at hmul
    rwa [div_mul_cancel₀ _ hN23_pos.ne'] at hmul
  · have hge : N₀ ≤ N := by omega
    calc ((rParam N + 4 * outerIterCount N (alg1Gamma N) * (10 * innerT2 N) : ℕ) : ℝ)
        ≤ 1000 * (N : ℝ) ^ ((2 : ℝ) / 3) := hbig N hge
      _ ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hN23_pos.le

/-- **Theorem 1 (`thm:intro`)**: There exists an exact (zero-error) quantum value-query algorithm
solving Problem 1 (`problem:at_most_1`, promised element distinctness with at most one colliding
pair) for all `N ≥ 1`, `M ≥ N`, and `m` with `M ≤ 2 ^ m`, using at most `C * N^(2/3)` queries
(with query count `T` depending only on `N`). -/
theorem theorem_exact_promised_ed :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ T : ℕ, (T : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3) ∧
      ∀ (M m : ℕ), N ≤ M → M ≤ 2 ^ m →
        ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
          (U : ℕ → ValueState (Fin N) (BitWord m) Work →ₗᵢ[ℂ] ValueState (Fin N) (BitWord m) Work)
          (init : ValueState (Fin N) (BitWord m) Work)
          (readout : Fin N × BitWord m × Work → PromisedEDOutput N),
          ‖init‖ = 1 ∧
          ∀ (x : Fin N → Fin M), HasAtMostOneCollision x →
            ∀ hnorm : ‖runValue (xorStep m M) U init x T‖ = 1,
            ∃ out : PromisedEDOutput N, IsCorrectOutput x out ∧
              measureOut (runValue (xorStep m M) U init x T) hnorm readout = PMF.pure out := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eventually_query_bound
  refine ⟨max C₀ 4, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun N _ ↦ ?_⟩
  by_cases hN5 : 5 ≤ N
  · have hspec := alg1Params_spec hN5
    let t₁ : ℕ := outerIterCount N (alg1Gamma N)
    let T : ℕ := rParam N + 4 * t₁ * (10 * innerT2 N)
    refine ⟨T, ?_, fun M m _ hM ↦ ?_⟩
    · have hN23 : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      calc (T : ℝ) ≤ C₀ * (N : ℝ) ^ ((2 : ℝ) / 3) := hC₀ N hN5
        _ ≤ max C₀ 4 * (N : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hN23
    · obtain ⟨α₁, α₂, halg⟩ := alg1_exact_of_five_le hN5 hspec.2.1 hspec.2.2.2.1
        hspec.2.2.2.2.1 hspec.2.2.2.2.2
      have hrlt : rParam N < N := by have := rParam_add_two_lt hN5; omega
      refine ⟨WalkWork N (rParam N) m, inferInstance, inferInstance,
        alg1Unitaries hrlt t₁ (10 * innerT2 N) (alg1Theta1 N) (alg1Theta2 N) α₁ α₂,
        initWalkState N (rParam N) m, walkReadout N (rParam N) m,
        norm_initWalkState hrlt, halg M m hM⟩
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    refine ⟨N, ?_, fun M m _ hM ↦ ?_⟩
    · have hN23_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        exact Real.one_le_rpow h1 (by norm_num)
      have hN4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
      calc (N : ℝ) ≤ 4 * 1 := by linarith
        _ ≤ 4 * (N : ℝ) ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hN23_ge1 (by norm_num)
        _ ≤ max C₀ 4 * (N : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · obtain ⟨U, hinit, hscan⟩ := scan_exact N M m hM
      exact ⟨ScanWork N m, inferInstance, inferInstance, U, scanInit N m, scanReadout N m,
        hinit, hscan⟩

/-! ### Non-Vacuity Witness on Intended Domain (`N = 5, M = 5, m = 3`) -/

/-- Non-vacuity witness showing that the hypotheses of Theorem 1 (`theorem_exact_promised_ed`)
and Algorithm 1 (`alg1_exact_of_five_le`) are jointly satisfied on a non-degenerate instance
(`N = 5, M = 5, m = 3`) admitting both an all-distinct input and a unique-collision input. -/
theorem nonvacuity_promised_ed_five :
    ∃ (xDist xColl : Fin 5 → Fin 5),
      5 ≤ (5 : ℕ) ∧ (5 : ℕ) ≤ 2 ^ 3 ∧
      IsAllDistinct xDist ∧ HasAtMostOneCollision xDist ∧
      IsUniqueCollidingPair xColl 0 2 ∧ HasAtMostOneCollision xColl := by
  let xDist : Fin 5 → Fin 5 := id
  let xColl : Fin 5 → Fin 5 := ![1, 2, 1, 3, 4]
  refine ⟨xDist, xColl, le_rfl, by norm_num, Function.injective_id, Or.inl Function.injective_id,
    ?_, Or.inr ⟨0, 2, ?_⟩⟩
  · refine ⟨by decide, by decide, fun a b hab heq ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [xColl]
  · refine ⟨by decide, by decide, fun a b hab heq ↦ ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all [xColl]

end Papers.arxiv_2211_05443
