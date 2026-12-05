module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.ZerothOrderTrajectory

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Safe Zeroth-Order Convergence and Sample Complexity (`corollary:zeroth-order`)

Completes Section 4.5.3 (`\label{corollary:zeroth-order}`, `ExtendedLogBarriers.tex` L1096–1133) of
`arXiv:2207.10415v1`: combines the Markov trajectory probability lifting (`ZerothOrderTrajectory`)
with the single-step sub-Gaussian and Chebyshev `L²` concentration bounds
(`ZerothOrderConcentration`) to establish end-to-end iterate and spherical query-point strict
feasibility, convergence, and explicit sample-complexity upper bounds across non-convex, convex,
and multi-round strongly-convex regimes under standard Lean axioms, together with an intended-domain
`Fin 2` Rademacher witness.

## Main declarations

- `Papers.«arxiv-2207.10415».hasSafeStart_neg_con_ge_boundaryBarC`,
  `Papers.«arxiv-2207.10415».zerothOrderSubGBatchConst`,
  `Papers.«arxiv-2207.10415».zerothOrderChebBatchConst`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_nonConvex_convergence_ge`,
  `Papers.«arxiv-2207.10415».batchSizeNonConvex_zerothOrder_le`,
  `Papers.«arxiv-2207.10415».zerothOrder_nonConvex_subgaussian_complexity_le`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_convex_convergence_ge`,
  `Papers.«arxiv-2207.10415».batchSizeConvex_zerothOrder_le`,
  `Papers.«arxiv-2207.10415».zerothOrder_convex_subgaussian_complexity_le`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_strConvex_convergence_ge`,
  `Papers.«arxiv-2207.10415».zerothOrder_strConvex_subgaussian_complexity_le`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_nonConvex_chebyshev_convergence_ge`,
  `Papers.«arxiv-2207.10415».batchSizeChebyshevNonConvex_zerothOrder_le`,
  `Papers.«arxiv-2207.10415».zerothOrder_nonConvex_chebyshev_complexity_le`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_convex_chebyshev_convergence_ge`,
  `Papers.«arxiv-2207.10415».batchSizeChebyshevConvex_zerothOrder_le`,
  `Papers.«arxiv-2207.10415».zerothOrder_convex_chebyshev_complexity_le`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_strConvex_chebyshev_convergence_ge`,
  `Papers.«arxiv-2207.10415».zerothOrder_strConvex_chebyshev_complexity_le`
- `Papers.«arxiv-2207.10415».exists_zerothOrder_safeConvergence_fin2_witness`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{corollary:zeroth-order}`, L1096–1133) of `arXiv:2207.10415v1`.

## Formalization notes

- Under componentwise sub-Gaussian vector concentration, the two-point spherical estimator has
  sub-Gaussian proxy `O(d² Lmax² + d² σ² / ν²)` plus Euclidean covering factor `d log 5`, yielding
  `O(d³ / η^{7,6,5})` high-probability sample complexity; under `L²` variance + Chebyshev
  concentration (`eq:variance`), the `d²` variance scaling recovers `O(d² / (η^{7,6,5} δ))`
  (`O(d² σ² / ε^{7,6,5})` at fixed failure probability). Both regimes are proved explicitly here.
-/

@[expose] public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Safe-Start Slack Bridge and Complexity Scaling Helpers -/

section Helpers

/-- Any Slater point `x₀` satisfying `P.HasSafeStart x₀ β` automatically satisfies the initial
keeping-distance slack bound `(boundaryBarC l K m / 2) * η ≤ -P.con i x₀` whenever `0 ≤ K`,
`l ≤ K`, `0 ≤ η`, and `η ≤ 2 * β`. -/
theorem hasSafeStart_neg_con_ge_boundaryBarC {d m : ℕ} {P : BarrierProgram d m}
    {x₀ : EuclideanSpace ℝ (Fin d)} {β l K η : ℝ} (hsafe : P.HasSafeStart x₀ β)
    (hK : 0 ≤ K) (hlK : l ≤ K) (hη : 0 ≤ η) (hηβ : η ≤ 2 * β) :
    ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀ := fun i ↦ by
  have hbar := boundaryBarC_le_one hK hlK m
  have hcon : β ≤ -P.con i x₀ := by linarith [hsafe.2 i]
  nlinarith

private lemma zerothOrder_ceil_dpow_le {d : ℕ} [NeZero d] {k : ℕ} {η η₀ a b a₀ b₀ : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ η₀) (ha : a ≤ ((d : ℝ) ^ k * a₀) / η ^ 4)
    (hb : b ≤ ((d : ℝ) ^ k * b₀) / η ^ 4) :
    (Nat.ceil (max 1 (max a b)) : ℝ) ≤ (2 * max (η₀ ^ 4) (max a₀ b₀)) * (d : ℝ) ^ k / η ^ 4 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  set M := max (η₀ ^ 4) (max a₀ b₀)
  have h1 : (1 : ℝ) ≤ ((d : ℝ) ^ k * M) / η ^ 4 :=
    ((one_le_div (pow_pos hη 4)).mpr (pow_le_pow_left₀ hη.le hη₀ 4)).trans
      (div_le_div_of_nonneg_right ((le_mul_of_one_le_left (by positivity) hd1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))) (by positivity))
  have hmax : max 1 (max a b) ≤ ((d : ℝ) ^ k * M) / η ^ 4 := max_le h1 (max_le
    (ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) (by positivity)))
    (hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) (by positivity))))
  have hceil := Nat.ceil_lt_add_one (a := max 1 (max a b)) (by positivity)
  have hge1 : (1 : ℝ) ≤ max 1 (max a b) := le_max_left _ _
  linarith [show 2 * (((d : ℝ) ^ k * M) / η ^ 4) = (2 * M) * (d : ℝ) ^ k / η ^ 4 by ring]

private lemma kVal_mul_eta_sq_le {c η η₀ k₃ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) :
    min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀)) k₃ * η ^ 2 ≤
      min (min ((c * η) / 2) (2 * c ^ 2 * η)) (k₃ * η ^ 2) := by
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  exact le_min (le_min
    ((mul_le_mul (min_le_of_left_le (min_le_left _ _)) (by nlinarith : η ^ 2 ≤ η * η₀)
      (sq_nonneg _) (by positivity)).trans_eq (by field_simp [hη₀_pos.ne']))
    ((mul_le_mul (min_le_of_left_le (min_le_right _ _)) (by nlinarith : η ^ 2 ≤ η * η₀)
      (sq_nonneg _) (by positivity)).trans_eq (by field_simp [hη₀_pos.ne'])))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

private lemma kGrad_mul_eta_le {c η η₀ K a₁ a₂ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hK : 0 < K) :
    min (min a₁ a₂) (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀)))) * η ≤
      min (min (a₁ * η) (K / 4)) (min (a₂ * η) (min (c * K) (K / 8))) := by
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  exact le_min (le_min
    (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_left _ _)) hη.le)
    ((mul_le_mul (min_le_of_right_le (min_le_left _ _)) hη₀ hη.le (by positivity)).trans_eq
      (by field_simp [hη₀_pos.ne'])))
    (le_min (mul_le_mul_of_nonneg_right (min_le_of_left_le (min_le_right _ _)) hη.le) (le_min
      ((mul_le_mul (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))) hη₀ hη.le
        (by positivity)).trans_eq (by field_simp [hη₀_pos.ne']))
      ((mul_le_mul (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))) hη₀ hη.le
        (by positivity)).trans_eq (by field_simp [hη₀_pos.ne']))))

private lemma zerothOrder_kVal_kGrad_bounds {c η η₀ K k₃ a₁ a₂ : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hK : 0 < K) (hk₃ : 0 < k₃) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀)) k₃
    let kGrad := min (min a₁ a₂) (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    0 < kVal ∧ 0 < kGrad ∧
      kVal * η ^ 2 ≤ min (min ((c * η) / 2) (2 * c ^ 2 * η)) (k₃ * η ^ 2) ∧
      kGrad * η ≤ min (min (a₁ * η) (K / 4)) (min (a₂ * η) (min (c * K) (K / 8))) := by
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  exact ⟨lt_min (lt_min (by positivity) (by positivity)) hk₃,
    lt_min (lt_min ha₁ ha₂) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    kVal_mul_eta_sq_le hc hη hη₀, kGrad_mul_eta_le hc hη hη₀ hK⟩

private lemma iter_bound_div_pow_le {m : ℕ} {c η η₀ K Mmax num T : ℝ} {p : ℕ}
    (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀) (hK : 0 < K) (hMmax : 0 ≤ Mmax) (hnum : 0 ≤ num)
    (hT : T ≤ 1 + num / (gammaLowerConst m c K Mmax η * η ^ p)) :
    T ≤ (η₀ ^ p + num / gammaLowerConst m c K Mmax η₀) / η ^ p := by
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < gammaLowerConst m c K Mmax η₀ :=
    gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hC_ge : gammaLowerConst m c K Mmax η₀ ≤ gammaLowerConst m c K Mmax η := by
    rw [gammaLowerConst_apply, gammaLowerConst_apply]
    exact div_le_div_of_nonneg_left (by positivity) (lt_max_of_lt_left (by positivity))
      (max_le_max (by gcongr) (by gcongr))
  calc T ≤ 1 + num / (gammaLowerConst m c K Mmax η * η ^ p) := hT
    _ ≤ η₀ ^ p / η ^ p + num / (gammaLowerConst m c K Mmax η₀ * η ^ p) := by
        gcongr; exact (one_le_div (pow_pos hη p)).mpr (pow_le_pow_left₀ hη.le hη₀ p)
    _ = (η₀ ^ p + num / gammaLowerConst m c K Mmax η₀) / η ^ p := by
        field_simp [hC₀_pos.ne', hη.ne']

/-- Dimension- and `η`-independent batch-size constant in sub-Gaussian zeroth-order `O(d³ / η⁴)`. -/
noncomputable def zerothOrderSubGBatchConst (η₀ Lmax σValMax σ kNu δ kVal kGrad : ℝ) : ℝ :=
  2 * max (η₀ ^ 4) (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
    (8 * (Lmax ^ 2 * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2) *
      (Real.log 5 + Real.log (1 / δ)) / kGrad ^ 2))

/-- Unapplied definitional equation for `zerothOrderSubGBatchConst`. -/
theorem zerothOrderSubGBatchConst_def (η₀ Lmax σValMax σ kNu δ kVal : ℝ) :
    zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal = fun kGrad ↦
      2 * max (η₀ ^ 4) (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
        (8 * (Lmax ^ 2 * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2) *
          (Real.log 5 + Real.log (1 / δ)) / kGrad ^ 2)) := rfl

/-- Pointwise evaluation of `zerothOrderSubGBatchConst`. -/
@[simp, grind =]
theorem zerothOrderSubGBatchConst_apply (η₀ Lmax σValMax σ kNu δ kVal kGrad : ℝ) :
    zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad =
      2 * max (η₀ ^ 4) (max (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)
        (8 * (Lmax ^ 2 * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2) *
          (Real.log 5 + Real.log (1 / δ)) / kGrad ^ 2)) := rfl

/-- Dimension-, `δ`-, and `η`-independent batch-size constant in Chebyshev zeroth-order
`O(d² / (η⁴ δ))`. -/
noncomputable def zerothOrderChebBatchConst (η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad : ℝ) : ℝ :=
  let Cvar := (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2
  2 * max (η₀ ^ 4) (max (σValMax ^ 2 / kVal ^ 2) (Cvar / kGrad ^ 2))

/-- Unapplied definitional equation for `zerothOrderChebBatchConst`. -/
theorem zerothOrderChebBatchConst_def (η₀ ν₀ Lmax Mmax σValMax σ kNu kVal : ℝ) :
    zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal = fun kGrad ↦
      let Cvar := (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2
      2 * max (η₀ ^ 4) (max (σValMax ^ 2 / kVal ^ 2) (Cvar / kGrad ^ 2)) := rfl

/-- Pointwise evaluation of `zerothOrderChebBatchConst`. -/
@[simp, grind =]
theorem zerothOrderChebBatchConst_apply (η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad : ℝ) :
    zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad =
      let Cvar := (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2
      2 * max (η₀ ^ 4) (max (σValMax ^ 2 / kVal ^ 2) (Cvar / kGrad ^ 2)) := rfl

private lemma zerothOrder_subgaussian_batch_le {d : ℕ} [NeZero d]
    {η η₀ Lmax σValMax σ kNu ν δ kVal kGrad epsVal epsGrad : ℝ} (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hkNu : 0 < kNu) (hν : kNu * η ≤ ν) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkV_pos : 0 < kVal) (hkG_pos : 0 < kGrad) (heV_ge : kVal * η ^ 2 ≤ epsVal)
    (heG_ge : kGrad * η ≤ epsGrad) :
    (Nat.ceil (max 1 (max (2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2)
      (8 * zerothOrderSigmaGradMax d ν Lmax σ ^ 2 *
        (d * Real.log 5 + Real.log (1 / δ)) / epsGrad ^ 2))) : ℝ) ≤
      zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad * (d : ℝ) ^ 3 / η ^ 4 := by
  rw [zerothOrderSubGBatchConst_apply]
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans one_le_two))
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd3 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hd1
  have hinvV : (epsVal ^ 2)⁻¹ ≤ (kVal ^ 2 * η ^ 4)⁻¹ := inv_anti₀ (by positivity)
    ((show kVal ^ 2 * η ^ 4 = (kVal * η ^ 2) ^ 2 by ring).symm ▸
      pow_le_pow_left₀ (by positivity) heV_ge 2)
  have hnVal_le : 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2 ≤
      ((d : ℝ) ^ 3 * (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2)) / η ^ 4 := by
    have h1 : 2 * σValMax ^ 2 * Real.log (2 / δ) / epsVal ^ 2 ≤
        (2 * σValMax ^ 2 * Real.log (2 / δ) / kVal ^ 2) / η ^ 4 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinvV (by positivity)).trans_eq (by ring)
    exact h1.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hd3)
      (by positivity))
  have hinvG : (epsGrad ^ 2)⁻¹ ≤ (kGrad ^ 2 * η ^ 2)⁻¹ := inv_anti₀ (by positivity)
    ((show kGrad ^ 2 * η ^ 2 = (kGrad * η) ^ 2 by ring).symm ▸
      pow_le_pow_left₀ (by positivity) heG_ge 2)
  have hsg := zerothOrderSigmaGradMax_sq_le d Lmax σ hkNu hη hη₀ hν
  have hlog_d : (d : ℝ) * Real.log 5 + Real.log (1 / δ) ≤
      (d : ℝ) * (Real.log 5 + Real.log (1 / δ)) := by
    have := le_mul_of_one_le_left hlog1 hd1; linarith
  have hnGrad_le : 8 * zerothOrderSigmaGradMax d ν Lmax σ ^ 2 *
      (d * Real.log 5 + Real.log (1 / δ)) / epsGrad ^ 2 ≤ ((d : ℝ) ^ 3 *
        (8 * (Lmax ^ 2 * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2) *
          (Real.log 5 + Real.log (1 / δ)) / kGrad ^ 2)) / η ^ 4 := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsg (by positivity)) hlog_d
      (by positivity) (by positivity)) hinvG (by positivity) (by positivity)).trans_eq ?_
    field_simp [hη.ne', hkG_pos.ne', hkNu.ne']
  exact zerothOrder_ceil_dpow_le hη hη₀ hnVal_le hnGrad_le

private lemma zerothOrder_chebyshev_batch_le {d : ℕ} [NeZero d]
    {η η₀ ν ν₀ Lmax Mmax σValMax σ kNu δ kVal kGrad epsVal epsGrad : ℝ}
    (hη : 0 < η) (hη₀ : η ≤ η₀) (hkNu : 0 < kNu) (hν_low : kNu * η ≤ ν) (hν_hi : ν ≤ ν₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hkV_pos : 0 < kVal) (hkG_pos : 0 < kGrad)
    (heV_ge : kVal * η ^ 2 ≤ epsVal) (heG_ge : kGrad * η ≤ epsGrad) :
    (Nat.ceil (max 1 (max (σValMax ^ 2 / (δ * epsVal ^ 2))
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ / (δ * epsGrad ^ 2)))) : ℝ) ≤
      (zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad / δ) *
        (d : ℝ) ^ 2 / η ^ 4 := by
  rw [zerothOrderChebBatchConst_apply]
  set Cvar := (3 * Lmax ^ 2 + 3 * Mmax ^ 2 * ν₀ ^ 2 / 4) * η₀ ^ 2 + 4 * σ ^ 2 / kNu ^ 2
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hCvar_nn : 0 ≤ Cvar := by dsimp [Cvar]; positivity
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hinvV : (δ * epsVal ^ 2)⁻¹ ≤ (δ * (kVal ^ 2 * η ^ 4))⁻¹ := inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((show kVal ^ 2 * η ^ 4 = (kVal * η ^ 2) ^ 2 by ring).symm ▸
      pow_le_pow_left₀ (by positivity) heV_ge 2) hδ0.le)
  have hnVal_le : σValMax ^ 2 / (δ * epsVal ^ 2) ≤
      ((d : ℝ) ^ 2 * (σValMax ^ 2 / (δ * kVal ^ 2))) / η ^ 4 := by
    have h1 : σValMax ^ 2 / (δ * epsVal ^ 2) ≤ (σValMax ^ 2 / (δ * kVal ^ 2)) / η ^ 4 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinvV (sq_nonneg _)).trans_eq (by ring)
    exact h1.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hd2)
      (by positivity))
  have hvar := zerothOrderGradVarMaxSq_le d Lmax Mmax σ hkNu hη hη₀ hν_low hν_hi
  have hinvG : (δ * epsGrad ^ 2)⁻¹ ≤ (δ * (kGrad ^ 2 * η ^ 2))⁻¹ := inv_anti₀ (by positivity)
    (mul_le_mul_of_nonneg_left ((show kGrad ^ 2 * η ^ 2 = (kGrad * η) ^ 2 by ring).symm ▸
      pow_le_pow_left₀ (by positivity) heG_ge 2) hδ0.le)
  have hnGrad_le : zerothOrderGradVarMaxSq d ν Lmax Mmax σ / (δ * epsGrad ^ 2) ≤
      ((d : ℝ) ^ 2 * (Cvar / (δ * kGrad ^ 2))) / η ^ 4 := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul hvar hinvG (by positivity) (by positivity)).trans_eq ?_
    dsimp [Cvar]; field_simp [hη.ne', hδ0.ne', hkG_pos.ne', hkNu.ne']
  have hceil := zerothOrder_ceil_dpow_le hη hη₀ hnVal_le hnGrad_le
  have hη_δ : η₀ ^ 4 ≤ η₀ ^ 4 / δ :=
    (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right (by positivity) hδ1)
  have hmax_δ : max (η₀ ^ 4) (max (σValMax ^ 2 / (δ * kVal ^ 2)) (Cvar / (δ * kGrad ^ 2))) ≤
      max (η₀ ^ 4) (max (σValMax ^ 2 / kVal ^ 2) (Cvar / kGrad ^ 2)) / δ := by
    refine max_le (hη_δ.trans (div_le_div_of_nonneg_right (le_max_left _ _) hδ0.le)) (max_le ?_ ?_)
    · rw [show σValMax ^ 2 / (δ * kVal ^ 2) = (σValMax ^ 2 / kVal ^ 2) / δ by ring]
      exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ0.le
    · rw [show Cvar / (δ * kGrad ^ 2) = (Cvar / kGrad ^ 2) / δ by ring]
      exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ0.le
  refine hceil.trans ?_
  calc (2 * max (η₀ ^ 4) (max (σValMax ^ 2 / (δ * kVal ^ 2)) (Cvar / (δ * kGrad ^ 2)))) *
        (d : ℝ) ^ 2 / η ^ 4
      ≤ (2 * (max (η₀ ^ 4) (max (σValMax ^ 2 / kVal ^ 2) (Cvar / kGrad ^ 2)) / δ)) *
          (d : ℝ) ^ 2 / η ^ 4 := by gcongr
    _ = (2 * max (η₀ ^ 4) (max (σValMax ^ 2 / kVal ^ 2) (Cvar / kGrad ^ 2)) / δ) *
          (d : ℝ) ^ 2 / η ^ 4 := by ring

end Helpers

/-! ### 2. Sub-Gaussian Safe Zeroth-Order Convergence and `O(d³ / η^{7,6,5})` Complexity -/

section SubGaussianConvergence

/-- **Safe non-convex zeroth-order convergence (`corollary:zeroth-order`, sub-Gaussian)**:
with probability `≥ 1 - T * (m * δVal + (m + 1) * δGrad)`, every iterate `x ω t` and every
spherical query point `x ω t + ν • s` remains strictly feasible, and `minNormGradIdx` yields an
`η`-KKT point. -/
theorem probReal_zerothOrder_nonConvex_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {c η R L₀ M₀ Lmax Mmax β ρ l K σ σValMax BStar δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {cObjPlus cObjMinus : ℝ≥0} {cConPlus cConMinus : Fin m → ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)}
    {T n : ℕ} (hc_eq : c = boundaryConstC l K m) (hT_pos : 0 < T) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hmfcq : P.HasExtendedMFCQ β ρ l) (hη : 0 < η) (hηρ : η ≤ ρ) (hL₀ : L₀ ≤ Lmax)
    (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ K) (hlK : l ≤ K)
    (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax) (hν_pos : 0 < ν)
    (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjPlus : HasSubgaussianMGF ξObjPlus cObjPlus μNoise)
    (hξObjMinus : HasSubgaussianMGF ξObjMinus cObjMinus μNoise)
    (hξConPlus : ∀ i, HasSubgaussianMGF (ξConPlus i) (cConPlus i) μNoise)
    (hξConMinus : ∀ i, HasSubgaussianMGF (ξConMinus i) (cConMinus i) μNoise)
    (hcObjPlus : (cObjPlus : ℝ) ≤ σ ^ 2) (hcObjMinus : (cObjMinus : ℝ) ≤ σ ^ 2)
    (hcConPlus : ∀ i, (cConPlus i : ℝ) ≤ σ ^ 2) (hcConMinus : ∀ i, (cConMinus i : ℝ) ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1)
    (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hn : batchSizeNonConvex m d c η Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) (min δVal δGrad) ≤ n)
    (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hB_low : ∀ z ∈ P.strictFeasibleSet, BStar ≤ P.logBarrier η z)
    (hT_bd : 11 * (P.logBarrier η x₀ - BStar) /
      (gammaLowerConst m c K Mmax η * η ^ 3) ≤ (T : ℝ)) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let radVal : Fin m → ℝ := fun i ↦ √(2 * ((cConMinus i : ℝ) / n) * Real.log (2 / δVal))
    let cGrad : Fin m → ℝ≥0 := fun i ↦ ⟨(d : ℝ) ^ 2 * L i ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * ((cConPlus i).sqrt + (cConMinus i).sqrt) ^ 2
    let radGrad : Fin m → ℝ := fun i ↦
      √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
    let x := zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (zerothOrderTrajMeasure d μNoise T n).real {ω |
        let g : ℕ → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ if ht : t < T then oracleLBGradEst O η (x ω t) n (ω ⟨t, ht⟩) else 0
        (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * η ≤ -P.con i (x ω t)) ∧
        (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
            x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
        ‖P.logBarrierGrad η (x ω (minNormGradIdx g T))‖ ≤ η ∧
        P.IsEpsKKTPoint η (x ω (minNormGradIdx g T))
          (fun i ↦ η / (-P.con i (x ω (minNormGradIdx g T))))} := by
  subst hc_eq; have hK : 0 < K := by linarith
  have hL_K : ∀ i, L i ≤ K := fun i ↦ by linarith [hL i]
  have hc_pos : 0 < boundaryConstC l K m := boundaryConstC_pos hmfcq.2.2.1 hK m
  refine probReal_zerothOrder_nonConvex_of_stepProb hT_pos hobj_cont hcon_cont hls hmfcq hL hM₀ hM
    hη hηρ hK hlK hL_K (by positivity) hν_pos.le hν_le hξObjPlus.aestronglyMeasurable.aemeasurable
    hξObjMinus.aestronglyMeasurable.aemeasurable
    (fun i ↦ (hξConPlus i).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hξConMinus i).aestronglyMeasurable.aemeasurable) hx₀ hB_low hT_bd
    fun z hz hslack ↦ probReal_zerothOrder_nonConvex_goodStep_ge hz hobj_cont hcon_cont hls
      hc_pos hη hL₀ hL hLmax hLK hM₀ hM hMmax (by simpa [mul_assoc] using hslack) hν_pos hν_le
      hξObjPlus hξObjMinus hξConPlus hξConMinus hcObjPlus hcObjMinus hcConPlus hcConMinus hσ_nn
      hσ_val hδVal0 hδVal1 hδGrad0 hδGrad1 hn

/-- `O(d³ / η⁴)` bound on `batchSizeNonConvex` when `0 < η ≤ η₀` and `kNu * η ≤ ν`. -/
theorem batchSizeNonConvex_zerothOrder_le (m d : ℕ) [NeZero d]
    {c η η₀ Lmax K σValMax σ kNu ν δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hLmax : 0 < Lmax) (hK : 0 < K) (hkNu : 0 < kNu) (hν : kNu * η ≤ ν)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let kGrad := min (min (1 / (4 * (3 * (m : ℝ) + 2))) (c / (4 * (3 * (m : ℝ) + 2))))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch₀ := zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad
    (batchSizeNonConvex m d c η Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) δ : ℝ) ≤ Cbatch₀ * (d : ℝ) ^ 3 / η ^ 4 := by
  intro kVal kGrad Cbatch₀
  obtain ⟨hkV, hkG, heV, heG⟩ := zerothOrder_kVal_kGrad_bounds hc hη hη₀ hK
    (k₃ := 2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    (a₁ := 1 / (4 * (3 * (m : ℝ) + 2))) (a₂ := c / (4 * (3 * (m : ℝ) + 2)))
    (by positivity) (by positivity) (by positivity)
  rw [batchSizeNonConvex_apply]
  exact zerothOrder_subgaussian_batch_le hη hη₀ hkNu hν hδ0 hδ1 hkV hkG
    (heV.trans_eq (by ring_nf)) (heG.trans_eq (by ring_nf))

/-- Total `O(d³ / η⁷)` sub-Gaussian zeroth-order sample complexity `T * n` for non-convex
problems when `0 < η ≤ η₀` and `kNu * η ≤ ν`. -/
theorem zerothOrder_nonConvex_subgaussian_complexity_le (m d T : ℕ) [NeZero d]
    {c η η₀ ΔB Lmax K Mmax σValMax σ kNu ν δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hΔB : 0 ≤ ΔB) (hLmax : 0 < Lmax) (hK : 0 < K) (hMmax : 0 ≤ Mmax) (hkNu : 0 < kNu)
    (hν : kNu * η ≤ ν) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : (T : ℝ) ≤ 1 + 11 * ΔB / (gammaLowerConst m c K Mmax η * η ^ 3)) :
    let C₀ := gammaLowerConst m c K Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let kGrad := min (min (1 / (4 * (3 * (m : ℝ) + 2))) (c / (4 * (3 * (m : ℝ) + 2))))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch₀ := zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad
    (T : ℝ) * (batchSizeNonConvex m d c η Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) δ : ℝ) ≤
      ((η₀ ^ 3 + 11 * ΔB / C₀) * Cbatch₀) * (d : ℝ) ^ 3 / η ^ 7 := by
  intro C₀ kVal kGrad Cbatch₀
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < gammaLowerConst m c K Mmax η₀ :=
    gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hT_le := iter_bound_div_pow_le hc hη hη₀ hK hMmax (by positivity) hT
  have hn_le := batchSizeNonConvex_zerothOrder_le m d (c := c) (Lmax := Lmax) (K := K)
    (σValMax := σValMax) (σ := σ) (ν := ν) (δ := δ) hc hη hη₀ hLmax hK hkNu hν hδ0 hδ1
  exact (mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Safe convex zeroth-order convergence (`corollary:zeroth-order`, sub-Gaussian)**:
with probability `≥ 1 - T * (m * δVal + (m + 1) * δGrad)`, every iterate and every spherical
query point `x ω t + ν • s` remains strictly feasible, and the weighted average iterate achieves
the barrier and primal objective suboptimality bounds. -/
theorem probReal_zerothOrder_convex_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {c η R L₀ M₀ Lmax Mmax β ρ l K βHat σ σValMax δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {cObjPlus cObjMinus : ℝ≥0} {cConPlus cConMinus : Fin m → ℝ≥0}
    {x₀ xSafe xEta xStar : EuclideanSpace ℝ (Fin d)} {T n : ℕ}
    (hc_eq : c = boundaryConstC l K m) (hdiam : P.HasBoundedDiameter R) (hT_pos : 0 < T)
    (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hsafe : P.HasSafeStart xSafe β)
    (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hη_le : η ≤ β / 2) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax)
    (hLK : 2 * Lmax ≤ K) (hlK : l ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hν_pos : 0 < ν) (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjPlus : HasSubgaussianMGF ξObjPlus cObjPlus μNoise)
    (hξObjMinus : HasSubgaussianMGF ξObjMinus cObjMinus μNoise)
    (hξConPlus : ∀ i, HasSubgaussianMGF (ξConPlus i) (cConPlus i) μNoise)
    (hξConMinus : ∀ i, HasSubgaussianMGF (ξConMinus i) (cConMinus i) μNoise)
    (hcObjPlus : (cObjPlus : ℝ) ≤ σ ^ 2) (hcObjMinus : (cObjMinus : ℝ) ≤ σ ^ 2)
    (hcConPlus : ∀ i, (cConPlus i : ℝ) ≤ σ ^ 2) (hcConMinus : ∀ i, (cConMinus i : ℝ) ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδVal1 : δVal ≤ 1)
    (hδGrad0 : 0 < δGrad) (hδGrad1 : δGrad ≤ 1)
    (hn : batchSizeConvex m d c η R Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) (min δVal δGrad) ≤ n)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta)
    (hxStar_mem : xStar ∈ P.feasibleSet) (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hT_bd : ‖x₀ - xEta‖ ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2) ≤ (T : ℝ)) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let radVal : Fin m → ℝ := fun i ↦ √(2 * ((cConMinus i : ℝ) / n) * Real.log (2 / δVal))
    let cGrad : Fin m → ℝ≥0 := fun i ↦ ⟨(d : ℝ) ^ 2 * L i ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν) ^ 2, by positivity⟩ * ((cConPlus i).sqrt + (cConMinus i).sqrt) ^ 2
    let radGrad : Fin m → ℝ := fun i ↦
      √(8 * ((cGrad i : ℝ) / n) * (d * Real.log 5 + Real.log (1 / δGrad)))
    let x := zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (zerothOrderTrajMeasure d μNoise T n).real {ω |
        let g := fun t ↦ if ht : t < T then oracleLBGradEst O η (x ω t) n (ω ⟨t, ht⟩) else 0
        let γ := fun t ↦ if ht : t < T then adaptiveGamma η M₀ M
          (fun i ↦ -batchAvgScalar (O.valCon i (x ω t)) n (ω ⟨t, ht⟩) - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x ω t)) n (ω ⟨t, ht⟩)) (g t)| +
            ν * M i + radGrad i) (g t) else 0
        let xHat := weightedAvgIterate γ (fun t ↦ x ω (t + 1)) T
        (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * η ≤ -P.con i (x ω t)) ∧
        (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
            x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
        xHat ∈ P.strictFeasibleSet ∧ P.logBarrier η xHat - P.logBarrier η xEta ≤ η ∧
        P.obj xHat - P.obj xStar ≤ η * ((m : ℝ) + 1) +
          η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))} := by
  subst hc_eq; have hK : 0 < K := by linarith
  have hL_K : ∀ i, L i ≤ K := fun i ↦ by linarith [hL i]
  have hc_pos : 0 < boundaryConstC l K m := boundaryConstC_pos hmfcq.2.2.1 hK m
  refine probReal_zerothOrder_convex_of_stepProb hdiam hT_pos hobj_cont hcon_cont hls hsafe hmfcq
    hconv hL₀ hL hM₀ hM hβHat_pos hβHat hη hηρ hη_le hK hlK hL_K (by positivity) hν_pos.le hν_le
    hξObjPlus.aestronglyMeasurable.aemeasurable hξObjMinus.aestronglyMeasurable.aemeasurable
    (fun i ↦ (hξConPlus i).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hξConMinus i).aestronglyMeasurable.aemeasurable) hxEta_mem hxEta_min hxStar_mem hx₀
    hT_bd fun z hz hslack ↦ probReal_zerothOrder_convex_goodStep_ge hz hobj_cont hcon_cont hls
      hc_pos hη hdiam.1 hL₀ hL hLmax hLK hM₀ hM hMmax (by simpa [mul_assoc] using hslack) hν_pos
      hν_le hξObjPlus hξObjMinus hξConPlus hξConMinus hcObjPlus hcObjMinus hcConPlus hcConMinus
      hσ_nn hσ_val hδVal0 hδVal1 hδGrad0 hδGrad1 hn

/-- `O(d³ / η⁴)` bound on `batchSizeConvex` when `0 < η ≤ η₀` and `kNu * η ≤ ν`. -/
theorem batchSizeConvex_zerothOrder_le (m d : ℕ) [NeZero d]
    {c η η₀ R Lmax K σValMax σ kNu ν δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K) (hkNu : 0 < kNu) (hν : kNu * η ≤ ν)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch₀ := zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad
    (batchSizeConvex m d c η R Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) δ : ℝ) ≤ Cbatch₀ * (d : ℝ) ^ 3 / η ^ 4 := by
  intro kVal kGrad Cbatch₀
  obtain ⟨hkV, hkG, heV, heG⟩ := zerothOrder_kVal_kGrad_bounds hc hη hη₀ hK
    (k₃ := c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    (a₁ := 1 / (2 * (3 * (m : ℝ) + 2) * R)) (a₂ := c / (2 * (3 * (m : ℝ) + 2) * R))
    (by positivity) (by positivity) (by positivity)
  rw [batchSizeConvex_apply]
  exact zerothOrder_subgaussian_batch_le hη hη₀ hkNu hν hδ0 hδ1 hkV hkG
    (heV.trans_eq (by ring_nf)) (heG.trans_eq (by ring_nf))

/-- Total `O(d³ / η⁶)` sub-Gaussian zeroth-order sample complexity `T * n` for convex problems
when `0 < η ≤ η₀` and `kNu * η ≤ ν`. -/
theorem zerothOrder_convex_subgaussian_complexity_le (m d T : ℕ) [NeZero d]
    {c η η₀ R Lmax K Mmax σValMax σ kNu ν δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K) (hMmax : 0 ≤ Mmax) (hkNu : 0 < kNu)
    (hν : kNu * η ≤ ν) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : (T : ℝ) ≤ 1 + R ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2)) :
    let C₀ := gammaLowerConst m c K Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Cbatch₀ := zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad
    (T : ℝ) * (batchSizeConvex m d c η R Lmax K σValMax
      (zerothOrderSigmaGradMax d ν Lmax σ) δ : ℝ) ≤
      ((η₀ ^ 2 + R ^ 2 / C₀) * Cbatch₀) * (d : ℝ) ^ 3 / η ^ 6 := by
  intro C₀ kVal kGrad Cbatch₀
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < gammaLowerConst m c K Mmax η₀ :=
    gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hT_le := iter_bound_div_pow_le hc hη hη₀ hK hMmax (by positivity) hT
  have hn_le := batchSizeConvex_zerothOrder_le m d (c := c) (R := R) (Lmax := Lmax) (K := K)
    (σValMax := σValMax) (σ := σ) (ν := ν) (δ := δ) hc hη hη₀ hR hLmax hK hkNu hν hδ0 hδ1
  exact (mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Safe multi-round strongly-convex zeroth-order convergence (`corollary:zeroth-order`,
sub-Gaussian)**: across rounds `k = 0..K`, with probability
`≥ 1 - ∑ k : Fin (K + 1), T k * (m * δVal k + (m + 1) * δGrad k)`, every iterate, spherical query
point, and round-end iterate remains strictly feasible, each round achieves barrier suboptimality
`≤ η_k`, and the final iterate achieves primal objective suboptimality. -/
theorem probReal_zerothOrder_strConvex_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {c R L₀ M₀ Lmax Mmax β ρ l Kgrad βHat η₀ ω μ σ σValMax : ℝ} {L M : Fin m → ℝ}
    {ν δVal δGrad : ℕ → ℝ} {ξObjPlus ξObjMinus : ΩNoise → ℝ}
    {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ} {cObjPlus cObjMinus : ℝ≥0}
    {cConPlus cConMinus : Fin m → ℝ≥0} {x₀ xSafe xStar : EuclideanSpace ℝ (Fin d)}
    {xEta : ℕ → EuclideanSpace ℝ (Fin d)} {T n : ℕ → ℕ} {K : ℕ}
    (hc_eq : c = boundaryConstC l Kgrad m) (hdiam : P.HasBoundedDiameter R)
    (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hsafe : P.HasSafeStart xSafe β)
    (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ Kgrad)
    (hlK : l ≤ Kgrad) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hη₀_pos : 0 < η₀) (hη₀ρ : η₀ ≤ ρ) (hη₀_le : η₀ ≤ β / 2)
    (hω_pos : 0 < ω) (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m) (hμ : 0 < μ)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (etaSchedule η₀ ω K)))
    (hxEta_mem : ∀ k ≤ K, xEta k ∈ P.strictFeasibleSet)
    (hxEta_min : ∀ k ≤ K,
      IsMinOn (P.logBarrier (etaSchedule η₀ ω k)) P.strictFeasibleSet (xEta k))
    (hxStar_mem : xStar ∈ P.feasibleSet) (hT_pos : ∀ k ≤ K, 0 < T k)
    (hν_pos : ∀ k ≤ K, 0 < ν k)
    (hν_le : ∀ k ≤ K, ν k ≤ safeSampleRadius m c (etaSchedule η₀ ω k) R Lmax Kgrad Mmax)
    (hξObjPlus : HasSubgaussianMGF ξObjPlus cObjPlus μNoise)
    (hξObjMinus : HasSubgaussianMGF ξObjMinus cObjMinus μNoise)
    (hξConPlus : ∀ i, HasSubgaussianMGF (ξConPlus i) (cConPlus i) μNoise)
    (hξConMinus : ∀ i, HasSubgaussianMGF (ξConMinus i) (cConMinus i) μNoise)
    (hcObjPlus : (cObjPlus : ℝ) ≤ σ ^ 2) (hcObjMinus : (cObjMinus : ℝ) ≤ σ ^ 2)
    (hcConPlus : ∀ i, (cConPlus i : ℝ) ≤ σ ^ 2) (hcConMinus : ∀ i, (cConMinus i : ℝ) ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax)
    (hδVal0 : ∀ k ≤ K, 0 < δVal k) (hδVal1 : ∀ k ≤ K, δVal k ≤ 1)
    (hδGrad0 : ∀ k ≤ K, 0 < δGrad k) (hδGrad1 : ∀ k ≤ K, δGrad k ≤ 1)
    (hn : ∀ k ≤ K, batchSizeConvex m d c (etaSchedule η₀ ω k) R Lmax Kgrad σValMax
      (zerothOrderSigmaGradMax d (ν k) Lmax σ) (min (δVal k) (δGrad k)) ≤ n k)
    (hx₀ : ∀ i, (boundaryBarC l Kgrad m / 2) * η₀ ≤ -P.con i x₀)
    (hT0 : ‖x₀ - xEta 0‖ ^ 2 / (gammaLowerConst m c Kgrad Mmax η₀ * η₀ ^ 2) ≤ (T 0 : ℝ))
    (hTk : ∀ k, k + 1 ≤ K →
      let C := gammaLowerConst m c Kgrad Mmax η₀
      let ηk := etaSchedule η₀ ω k; let ηnext := etaSchedule η₀ ω (k + 1)
      (2 * ηk / (μ * C * ηnext ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) ≤
          (T (k + 1) : ℝ)) :
    let O := fun k ↦ zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus (ν k)
    let radVal : ℕ → Fin m → ℝ := fun k i ↦
      √(2 * ((cConMinus i : ℝ) / n k) * Real.log (2 / δVal k))
    let cGrad : ℕ → Fin m → ℝ≥0 := fun k i ↦ ⟨(d : ℝ) ^ 2 * L i ^ 2, by positivity⟩ +
      ⟨((d : ℝ) / ν k) ^ 2, by positivity⟩ * ((cConPlus i).sqrt + (cConMinus i).sqrt) ^ 2
    let radGrad : ℕ → Fin m → ℝ := fun k i ↦
      √(8 * ((cGrad k i : ℝ) / n k) * (d * Real.log 5 + Real.log (1 / δGrad k)))
    let bCon := fun k i ↦ ν k * M i
    let start := zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀
    1 - ∑ k : Fin (K + 1), (T k : ℝ) * ((m : ℝ) * δVal k + ((m : ℝ) + 1) * δGrad k) ≤
      (zerothOrderMultiRoundMeasure d μNoise T n K).real {W |
        (∀ k : Fin (K + 1),
          let ηk := etaSchedule η₀ ω k
          let xk := zerothOrderTraj (O k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
            (start W k.1) (T k) (n k) (W k)
          let xHat := zerothOrderRoundEnd (O k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
            (T k) (n k) (start W k.1) (W k)
          (∀ t ≤ T k, xk t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * ηk ≤ -P.con i (xk t)) ∧
          (∀ t ≤ T k, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
              xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
          xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * c * ηk ≤ -P.con i xHat) ∧
          P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
        (let ηK := etaSchedule η₀ ω K
         let xHatK := zerothOrderRoundEnd (O K) ηK M₀ M (radVal K) (radGrad K) (bCon K)
           (T K) (n K) (start W K) (W ⟨K, Nat.lt_succ_self K⟩)
         P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
           ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)))} := by
  subst hc_eq; have hKgrad : 0 < Kgrad := by linarith
  have hL_K : ∀ i, L i ≤ Kgrad := fun i ↦ by linarith [hL i]
  have hc_pos : 0 < boundaryConstC l Kgrad m := boundaryConstC_pos hmfcq.2.2.1 hKgrad m
  refine probReal_zerothOrder_strConvex_of_stepProb hdiam hobj_cont hcon_cont hls hsafe hmfcq hconv
    hL₀ hL hM₀ hM hβHat_pos hβHat hKgrad hlK hL_K hη₀_pos hη₀ρ hη₀_le hω_pos hω_le hμ hstrong
    hxEta_mem hxEta_min hxStar_mem hT_pos
    (fun k hk ↦ by have := hδVal0 k hk; have := hδGrad0 k hk; positivity)
    (fun k hk ↦ (hν_pos k hk).le) hν_le hξObjPlus.aestronglyMeasurable.aemeasurable
    hξObjMinus.aestronglyMeasurable.aemeasurable
    (fun i ↦ (hξConPlus i).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hξConMinus i).aestronglyMeasurable.aemeasurable) hx₀ hT0 hTk
    fun k hk z hz hslack ↦ probReal_zerothOrder_convex_goodStep_ge hz hobj_cont hcon_cont hls
      hc_pos (etaSchedule_pos hη₀_pos hω_pos k) hdiam.1 hL₀ hL hLmax hLK hM₀ hM hMmax
      (by simpa [mul_assoc] using hslack) (hν_pos k hk) (hν_le k hk) hξObjPlus hξObjMinus
      hξConPlus hξConMinus hcObjPlus hcObjMinus hcConPlus hcConMinus hσ_nn hσ_val (hδVal0 k hk)
      (hδVal1 k hk) (hδGrad0 k hk) (hδGrad1 k hk) (hn k hk)

/-- Total `Õ(d³ / (μ η⁵))` sub-Gaussian zeroth-order sample complexity across rounds `k = 0..K`
for strongly-convex problems (`corollary:zeroth-order`, strongly-convex case). -/
theorem zerothOrder_strConvex_subgaussian_complexity_le (m d K : ℕ) [NeZero d] (T : ℕ → ℕ)
    {c η₀ ω η μ initSq R Lmax Kgrad Mmax βHat β σValMax σ kNu δ : ℝ} {ν : ℕ → ℝ}
    (hc : 0 < c) (hη₀ : 0 < η₀) (hη : 0 < η) (hη_le : η ≤ etaSchedule η₀ ω K)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) (hR : 0 < R) (hLmax : 0 < Lmax)
    (hKgrad : 0 < Kgrad) (hMmax : 0 ≤ Mmax) (hβHat : 0 < βHat) (hβ : 0 < β)
    (hkNu : 0 < kNu) (hν : ∀ k ≤ K, kNu * etaSchedule η₀ ω k ≤ ν k)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (harg_ge : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω 1 * β))
    (hT0 : (T 0 : ℝ) ≤ initSq / (gammaLowerConst m c Kgrad Mmax η₀ * η₀ ^ 2) + 1)
    (hTk : ∀ k ∈ Finset.Icc 1 K,
      let C := gammaLowerConst m c Kgrad Mmax η₀
      let ηprev := etaSchedule η₀ ω (k - 1)
      let ηk := etaSchedule η₀ ω k
      (T k : ℝ) ≤ (2 * ηprev / (μ * C * ηk ^ 2)) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηk * β))) + 1) :
    let C₀ := gammaLowerConst m c Kgrad Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + Kgrad / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (Kgrad / (4 * η₀)) (min (c * Kgrad / η₀) (Kgrad / (8 * η₀))))
    let Cbatch₀ := zerothOrderSubGBatchConst η₀ Lmax σValMax σ kNu δ kVal kGrad
    let n := fun k ↦ batchSizeConvex m d c (etaSchedule η₀ ω k) R Lmax Kgrad σValMax
      (zerothOrderSigmaGradMax d (ν k) Lmax σ) δ
    (T 0 : ℝ) * (n 0 : ℝ) + ∑ k ∈ Finset.Icc 1 K, (T k : ℝ) * (n k : ℝ) ≤
      (initSq / (C₀ * η₀ ^ 2) + 1) * ((Cbatch₀ * (d : ℝ) ^ 3) / η₀ ^ 4) +
        (K : ℝ) * (((2 * (1 + (m : ℝ) * (1 - ω) *
          Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C₀) + η) *
            (Cbatch₀ * (d : ℝ) ^ 3)) / η ^ 5) := by
  intro C₀ kVal kGrad Cbatch₀ n
  have hC₀_pos : 0 < C₀ := gammaLowerConst_pos hc hKgrad hMmax hη₀.le
  have hlog2 : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans one_le_two))
  have hlog1 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hCb_nn : 0 ≤ Cbatch₀ * (d : ℝ) ^ 3 := by
    dsimp [Cbatch₀]; positivity
  have hn_bd : ∀ k ≤ K, (n k : ℝ) ≤ (Cbatch₀ * (d : ℝ) ^ 3) / (etaSchedule η₀ ω k) ^ 4 :=
    fun k hk ↦ batchSizeConvex_zerothOrder_le m d hc (etaSchedule_pos hη₀ hω0 k)
      ((etaSchedule_antitone hη₀.le hω0.le hω1.le (Nat.zero_le k)).trans_eq (etaSchedule_zero η₀ ω))
      hR hLmax hKgrad hkNu (hν k hk) hδ0 hδ1
  exact strConvex_total_samples_le m K T n hη₀ hη hη_le hω0 hω1 hμ hC₀_pos hCb_nn hLmax hR
    hβHat hβ harg_ge hT0 hTk hn_bd

end SubGaussianConvergence

/-! ### 3. Chebyshev / `L²` Variance Safe Zeroth-Order Convergence and `O(d² / (η^{7,6,5} δ))` -/

section ChebyshevConvergence

/-- **Safe non-convex zeroth-order convergence under Chebyshev `L²` concentration**:
with probability `≥ 1 - T * (m * δVal + (m + 1) * δGrad)`, every iterate and spherical query point
remains strictly feasible and `minNormGradIdx` yields an `η`-KKT point. -/
theorem probReal_zerothOrder_nonConvex_chebyshev_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {c η R L₀ M₀ Lmax Mmax β ρ l K σ σValMax BStar δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T n : ℕ} (hc_eq : c = boundaryConstC l K m)
    (hT_pos : 0 < T) (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax)
    (hLK : 2 * Lmax ≤ K) (hlK : l ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hν_pos : 0 < ν) (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjP_lp : MemLp ξObjPlus 2 μNoise) (hξObjM_lp : MemLp ξObjMinus 2 μNoise)
    (hξConP_lp : ∀ i, MemLp (ξConPlus i) 2 μNoise)
    (hξConM_lp : ∀ i, MemLp (ξConMinus i) 2 μNoise)
    (hξObjP_mean : ∫ ω, ξObjPlus ω ∂μNoise = 0) (hξObjM_mean : ∫ ω, ξObjMinus ω ∂μNoise = 0)
    (hξConP_mean : ∀ i, ∫ ω, ξConPlus i ω ∂μNoise = 0)
    (hξConM_mean : ∀ i, ∫ ω, ξConMinus i ω ∂μNoise = 0)
    (hξObjP_var : ∫ ω, (ξObjPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξObjM_var : ∫ ω, (ξObjMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConP_var : ∀ i, ∫ ω, (ξConPlus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConM_var : ∀ i, ∫ ω, (ξConMinus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδGrad0 : 0 < δGrad)
    (hn : batchSizeChebyshevNonConvex m c η Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) (min δVal δGrad) ≤ n)
    (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hB_low : ∀ z ∈ P.strictFeasibleSet, BStar ≤ P.logBarrier η z)
    (hT_bd : 11 * (P.logBarrier η x₀ - BStar) /
      (gammaLowerConst m c K Mmax η * η ^ 3) ≤ (T : ℝ)) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
      (2 * (c * η) ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let epsGrad := min ((c * η) / (4 * (3 * (m : ℝ) + 2))) (min (c * K) (K / 8))
    let x := zerothOrderTraj O η M₀ M (fun _ ↦ epsVal) (fun _ ↦ epsGrad) (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (zerothOrderTrajMeasure d μNoise T n).real {ω |
        let g : ℕ → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ if ht : t < T then oracleLBGradEst O η (x ω t) n (ω ⟨t, ht⟩) else 0
        (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * η ≤ -P.con i (x ω t)) ∧
        (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
            x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
        ‖P.logBarrierGrad η (x ω (minNormGradIdx g T))‖ ≤ η ∧
        P.IsEpsKKTPoint η (x ω (minNormGradIdx g T))
          (fun i ↦ η / (-P.con i (x ω (minNormGradIdx g T))))} := by
  subst hc_eq; have hK : 0 < K := by linarith
  have hL_K : ∀ i, L i ≤ K := fun i ↦ by linarith [hL i]
  have hc_pos : 0 < boundaryConstC l K m := boundaryConstC_pos hmfcq.2.2.1 hK m
  refine probReal_zerothOrder_nonConvex_of_stepProb hT_pos hobj_cont hcon_cont hls hmfcq hL hM₀ hM
    hη hηρ hK hlK hL_K (by positivity) hν_pos.le hν_le hξObjP_lp.aestronglyMeasurable.aemeasurable
    hξObjM_lp.aestronglyMeasurable.aemeasurable
    (fun i ↦ (hξConP_lp i).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hξConM_lp i).aestronglyMeasurable.aemeasurable) hx₀ hB_low hT_bd
    fun z hz hslack ↦ probReal_zerothOrder_nonConvex_chebyshev_goodStep_ge hz hobj_cont hcon_cont
      hls hc_pos hη hL₀ hL hLmax hLK hM₀ hM hMmax (by simpa [mul_assoc] using hslack) hν_pos hν_le
      hξObjP_lp hξObjM_lp hξConP_lp hξConM_lp hξObjP_mean hξObjM_mean hξConP_mean hξConM_mean
      hξObjP_var hξObjM_var hξConP_var hξConM_var hσ_nn hσ_val hδVal0 hδGrad0 hn

/-- `O(d² / (η⁴ δ))` bound on `batchSizeChebyshevNonConvex` when `0 < η ≤ η₀` and
`kNu * η ≤ ν ≤ ν₀`. -/
theorem batchSizeChebyshevNonConvex_zerothOrder_le (m d : ℕ) [NeZero d]
    {c η η₀ ν ν₀ Lmax K Mmax σValMax σ kNu δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hLmax : 0 < Lmax) (hK : 0 < K) (hkNu : 0 < kNu) (hν_low : kNu * η ≤ ν) (hν_hi : ν ≤ ν₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let kGrad := min (min (1 / (4 * (3 * (m : ℝ) + 2))) (c / (4 * (3 * (m : ℝ) + 2))))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Ccheb₀ := zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad
    (batchSizeChebyshevNonConvex m c η Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) δ : ℝ) ≤ (Ccheb₀ / δ) * (d : ℝ) ^ 2 / η ^ 4 := by
  intro kVal kGrad Ccheb₀
  obtain ⟨hkV, hkG, heV, heG⟩ := zerothOrder_kVal_kGrad_bounds hc hη hη₀ hK
    (k₃ := 2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    (a₁ := 1 / (4 * (3 * (m : ℝ) + 2))) (a₂ := c / (4 * (3 * (m : ℝ) + 2)))
    (by positivity) (by positivity) (by positivity)
  rw [batchSizeChebyshevNonConvex_apply]
  exact zerothOrder_chebyshev_batch_le hη hη₀ hkNu hν_low hν_hi hδ0 hδ1 hkV hkG
    (heV.trans_eq (by ring_nf)) (heG.trans_eq (by ring_nf))

/-- Total `O(d² / (η⁷ δ))` Chebyshev zeroth-order sample complexity `T * n` for non-convex
problems (`O(d² σ² / η⁷)` at fixed per-step confidence `δ`). -/
theorem zerothOrder_nonConvex_chebyshev_complexity_le (m d T : ℕ) [NeZero d]
    {c η η₀ ΔB ν ν₀ Lmax K Mmax σValMax σ kNu δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hΔB : 0 ≤ ΔB) (hLmax : 0 < Lmax) (hK : 0 < K) (hMmax : 0 ≤ Mmax) (hkNu : 0 < kNu)
    (hν_low : kNu * η ≤ ν) (hν_hi : ν ≤ ν₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : (T : ℝ) ≤ 1 + 11 * ΔB / (gammaLowerConst m c K Mmax η * η ^ 3)) :
    let C₀ := gammaLowerConst m c K Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (2 * c ^ 2 / (4 * (3 * (m : ℝ) + 2) * (Lmax + K / 4)))
    let kGrad := min (min (1 / (4 * (3 * (m : ℝ) + 2))) (c / (4 * (3 * (m : ℝ) + 2))))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Ccheb₀ := zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad
    (T : ℝ) * (batchSizeChebyshevNonConvex m c η Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) δ : ℝ) ≤
      (((η₀ ^ 3 + 11 * ΔB / C₀) * Ccheb₀) / δ) * (d : ℝ) ^ 2 / η ^ 7 := by
  intro C₀ kVal kGrad Ccheb₀
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < gammaLowerConst m c K Mmax η₀ :=
    gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hT_le := iter_bound_div_pow_le hc hη hη₀ hK hMmax (by positivity) hT
  have hn_le := batchSizeChebyshevNonConvex_zerothOrder_le m d (c := c) (Lmax := Lmax) (K := K)
    (Mmax := Mmax) (σValMax := σValMax) (σ := σ) hc hη hη₀ hLmax hK hkNu hν_low hν_hi hδ0 hδ1
  exact (mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Safe convex zeroth-order convergence under Chebyshev `L²` concentration**:
with probability `≥ 1 - T * (m * δVal + (m + 1) * δGrad)`, every iterate and spherical query point
remains strictly feasible and the weighted-average iterate achieves the barrier and primal
suboptimality bounds. -/
theorem probReal_zerothOrder_convex_chebyshev_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {c η R L₀ M₀ Lmax Mmax β ρ l K βHat σ σValMax δVal δGrad ν : ℝ} {L M : Fin m → ℝ}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {x₀ xSafe xEta xStar : EuclideanSpace ℝ (Fin d)} {T n : ℕ}
    (hc_eq : c = boundaryConstC l K m) (hdiam : P.HasBoundedDiameter R) (hT_pos : 0 < T)
    (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hsafe : P.HasSafeStart xSafe β)
    (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex) (hη : 0 < η) (hηρ : η ≤ ρ)
    (hη_le : η ≤ β / 2) (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax)
    (hLK : 2 * Lmax ≤ K) (hlK : l ≤ K) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hν_pos : 0 < ν) (hν_le : ν ≤ safeSampleRadius m c η R Lmax K Mmax)
    (hξObjP_lp : MemLp ξObjPlus 2 μNoise) (hξObjM_lp : MemLp ξObjMinus 2 μNoise)
    (hξConP_lp : ∀ i, MemLp (ξConPlus i) 2 μNoise)
    (hξConM_lp : ∀ i, MemLp (ξConMinus i) 2 μNoise)
    (hξObjP_mean : ∫ ω, ξObjPlus ω ∂μNoise = 0) (hξObjM_mean : ∫ ω, ξObjMinus ω ∂μNoise = 0)
    (hξConP_mean : ∀ i, ∫ ω, ξConPlus i ω ∂μNoise = 0)
    (hξConM_mean : ∀ i, ∫ ω, ξConMinus i ω ∂μNoise = 0)
    (hξObjP_var : ∫ ω, (ξObjPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξObjM_var : ∫ ω, (ξObjMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConP_var : ∀ i, ∫ ω, (ξConPlus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConM_var : ∀ i, ∫ ω, (ξConMinus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax) (hδVal0 : 0 < δVal) (hδGrad0 : 0 < δGrad)
    (hn : batchSizeChebyshevConvex m c η R Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) (min δVal δGrad) ≤ n)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta)
    (hxStar_mem : xStar ∈ P.feasibleSet) (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hT_bd : ‖x₀ - xEta‖ ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2) ≤ (T : ℝ)) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let epsVal := min (min ((c * η) / 2) (2 * c ^ 2 * η))
      ((c * η) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let epsGrad := min ((c * η) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * K) (K / 8))
    let x := zerothOrderTraj O η M₀ M (fun _ ↦ epsVal) (fun _ ↦ epsGrad) (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * ((m : ℝ) * δVal + ((m : ℝ) + 1) * δGrad) ≤
      (zerothOrderTrajMeasure d μNoise T n).real {ω |
        let g := fun t ↦ if ht : t < T then oracleLBGradEst O η (x ω t) n (ω ⟨t, ht⟩) else 0
        let γ := fun t ↦ if ht : t < T then adaptiveGamma η M₀ M
          (fun i ↦ -batchAvgScalar (O.valCon i (x ω t)) n (ω ⟨t, ht⟩) - epsVal)
          (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x ω t)) n (ω ⟨t, ht⟩)) (g t)| +
            ν * M i + epsGrad) (g t) else 0
        let xHat := weightedAvgIterate γ (fun t ↦ x ω (t + 1)) T
        (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * η ≤ -P.con i (x ω t)) ∧
        (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
            x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
        xHat ∈ P.strictFeasibleSet ∧ P.logBarrier η xHat - P.logBarrier η xEta ≤ η ∧
        P.obj xHat - P.obj xStar ≤ η * ((m : ℝ) + 1) +
          η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))} := by
  subst hc_eq; have hK : 0 < K := by linarith
  have hL_K : ∀ i, L i ≤ K := fun i ↦ by linarith [hL i]
  have hc_pos : 0 < boundaryConstC l K m := boundaryConstC_pos hmfcq.2.2.1 hK m
  refine probReal_zerothOrder_convex_of_stepProb hdiam hT_pos hobj_cont hcon_cont hls hsafe hmfcq
    hconv hL₀ hL hM₀ hM hβHat_pos hβHat hη hηρ hη_le hK hlK hL_K (by positivity) hν_pos.le hν_le
    hξObjP_lp.aestronglyMeasurable.aemeasurable hξObjM_lp.aestronglyMeasurable.aemeasurable
    (fun i ↦ (hξConP_lp i).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hξConM_lp i).aestronglyMeasurable.aemeasurable) hxEta_mem hxEta_min hxStar_mem hx₀
    hT_bd fun z hz hslack ↦ probReal_zerothOrder_convex_chebyshev_goodStep_ge hz hobj_cont hcon_cont
      hls hc_pos hη hdiam.1 hL₀ hL hLmax hLK hM₀ hM hMmax (by simpa [mul_assoc] using hslack)
      hν_pos hν_le hξObjP_lp hξObjM_lp hξConP_lp hξConM_lp hξObjP_mean hξObjM_mean hξConP_mean
      hξConM_mean hξObjP_var hξObjM_var hξConP_var hξConM_var hσ_nn hσ_val hδVal0 hδGrad0 hn

/-- `O(d² / (η⁴ δ))` bound on `batchSizeChebyshevConvex` when `0 < η ≤ η₀` and
`kNu * η ≤ ν ≤ ν₀`. -/
theorem batchSizeChebyshevConvex_zerothOrder_le (m d : ℕ) [NeZero d]
    {c η η₀ ν ν₀ R Lmax K Mmax σValMax σ kNu δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K) (hkNu : 0 < kNu) (hν_low : kNu * η ≤ ν)
    (hν_hi : ν ≤ ν₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Ccheb₀ := zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad
    (batchSizeChebyshevConvex m c η R Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) δ : ℝ) ≤ (Ccheb₀ / δ) * (d : ℝ) ^ 2 / η ^ 4 := by
  intro kVal kGrad Ccheb₀
  obtain ⟨hkV, hkG, heV, heG⟩ := zerothOrder_kVal_kGrad_bounds hc hη hη₀ hK
    (k₃ := c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    (a₁ := 1 / (2 * (3 * (m : ℝ) + 2) * R)) (a₂ := c / (2 * (3 * (m : ℝ) + 2) * R))
    (by positivity) (by positivity) (by positivity)
  rw [batchSizeChebyshevConvex_apply]
  exact zerothOrder_chebyshev_batch_le hη hη₀ hkNu hν_low hν_hi hδ0 hδ1 hkV hkG
    (heV.trans_eq (by ring_nf)) (heG.trans_eq (by ring_nf))

/-- Total `O(d² / (η⁶ δ))` Chebyshev zeroth-order sample complexity `T * n` for convex problems
(`O(d² σ² / η⁶)` at fixed per-step confidence `δ`). -/
theorem zerothOrder_convex_chebyshev_complexity_le (m d T : ℕ) [NeZero d]
    {c η η₀ ν ν₀ R Lmax K Mmax σValMax σ kNu δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη₀ : η ≤ η₀)
    (hR : 0 < R) (hLmax : 0 < Lmax) (hK : 0 < K) (hMmax : 0 ≤ Mmax) (hkNu : 0 < kNu)
    (hν_low : kNu * η ≤ ν) (hν_hi : ν ≤ ν₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : (T : ℝ) ≤ 1 + R ^ 2 / (gammaLowerConst m c K Mmax η * η ^ 2)) :
    let C₀ := gammaLowerConst m c K Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + K / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (K / (4 * η₀)) (min (c * K / η₀) (K / (8 * η₀))))
    let Ccheb₀ := zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad
    (T : ℝ) * (batchSizeChebyshevConvex m c η R Lmax K σValMax
      (zerothOrderGradVarMaxSq d ν Lmax Mmax σ) δ : ℝ) ≤
      (((η₀ ^ 2 + R ^ 2 / C₀) * Ccheb₀) / δ) * (d : ℝ) ^ 2 / η ^ 6 := by
  intro C₀ kVal kGrad Ccheb₀
  have hη₀_pos : 0 < η₀ := lt_of_lt_of_le hη hη₀
  have hC₀_pos : 0 < gammaLowerConst m c K Mmax η₀ :=
    gammaLowerConst_pos hc hK hMmax hη₀_pos.le
  have hT_le := iter_bound_div_pow_le hc hη hη₀ hK hMmax (by positivity) hT
  have hn_le := batchSizeChebyshevConvex_zerothOrder_le m d (c := c) (R := R) (Lmax := Lmax)
    (K := K) (Mmax := Mmax) (σValMax := σValMax) (σ := σ) hc hη hη₀ hR hLmax hK hkNu hν_low
    hν_hi hδ0 hδ1
  exact (mul_le_mul hT_le hn_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

/-- **Safe multi-round strongly-convex zeroth-order convergence under Chebyshev `L²`
concentration**: across rounds `k = 0..K`, with probability
`≥ 1 - ∑ k : Fin (K + 1), T k * (m * δVal k + (m + 1) * δGrad k)`, all iterates, spherical query
points, and round-end iterates remain strictly feasible, each round achieves barrier suboptimality
`≤ η_k`, and the final iterate achieves primal objective suboptimality. -/
theorem probReal_zerothOrder_strConvex_chebyshev_convergence_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {c R L₀ M₀ Lmax Mmax β ρ l Kgrad βHat η₀ ω μ σ σValMax : ℝ} {L M : Fin m → ℝ}
    {ν δVal δGrad : ℕ → ℝ} {ξObjPlus ξObjMinus : ΩNoise → ℝ}
    {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ} {x₀ xSafe xStar : EuclideanSpace ℝ (Fin d)}
    {xEta : ℕ → EuclideanSpace ℝ (Fin d)} {T n : ℕ → ℕ} {K : ℕ}
    (hc_eq : c = boundaryConstC l Kgrad m) (hdiam : P.HasBoundedDiameter R)
    (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hsafe : P.HasSafeStart xSafe β)
    (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hLmax : 0 < Lmax) (hLK : 2 * Lmax ≤ Kgrad)
    (hlK : l ≤ Kgrad) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax) (hMmax : 0 < Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hη₀_pos : 0 < η₀) (hη₀ρ : η₀ ≤ ρ) (hη₀_le : η₀ ≤ β / 2)
    (hω_pos : 0 < ω) (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m) (hμ : 0 < μ)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (etaSchedule η₀ ω K)))
    (hxEta_mem : ∀ k ≤ K, xEta k ∈ P.strictFeasibleSet)
    (hxEta_min : ∀ k ≤ K,
      IsMinOn (P.logBarrier (etaSchedule η₀ ω k)) P.strictFeasibleSet (xEta k))
    (hxStar_mem : xStar ∈ P.feasibleSet) (hT_pos : ∀ k ≤ K, 0 < T k)
    (hν_pos : ∀ k ≤ K, 0 < ν k)
    (hν_le : ∀ k ≤ K, ν k ≤ safeSampleRadius m c (etaSchedule η₀ ω k) R Lmax Kgrad Mmax)
    (hξObjP_lp : MemLp ξObjPlus 2 μNoise) (hξObjM_lp : MemLp ξObjMinus 2 μNoise)
    (hξConP_lp : ∀ i, MemLp (ξConPlus i) 2 μNoise)
    (hξConM_lp : ∀ i, MemLp (ξConMinus i) 2 μNoise)
    (hξObjP_mean : ∫ ω, ξObjPlus ω ∂μNoise = 0) (hξObjM_mean : ∫ ω, ξObjMinus ω ∂μNoise = 0)
    (hξConP_mean : ∀ i, ∫ ω, ξConPlus i ω ∂μNoise = 0)
    (hξConM_mean : ∀ i, ∫ ω, ξConMinus i ω ∂μNoise = 0)
    (hξObjP_var : ∫ ω, (ξObjPlus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξObjM_var : ∫ ω, (ξObjMinus ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConP_var : ∀ i, ∫ ω, (ξConPlus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hξConM_var : ∀ i, ∫ ω, (ξConMinus i ω) ^ 2 ∂μNoise ≤ σ ^ 2)
    (hσ_nn : 0 ≤ σ) (hσ_val : σ ≤ σValMax)
    (hδVal0 : ∀ k ≤ K, 0 < δVal k) (hδGrad0 : ∀ k ≤ K, 0 < δGrad k)
    (hn : ∀ k ≤ K, batchSizeChebyshevConvex m c (etaSchedule η₀ ω k) R Lmax Kgrad σValMax
      (zerothOrderGradVarMaxSq d (ν k) Lmax Mmax σ) (min (δVal k) (δGrad k)) ≤ n k)
    (hx₀ : ∀ i, (boundaryBarC l Kgrad m / 2) * η₀ ≤ -P.con i x₀)
    (hT0 : ‖x₀ - xEta 0‖ ^ 2 / (gammaLowerConst m c Kgrad Mmax η₀ * η₀ ^ 2) ≤ (T 0 : ℝ))
    (hTk : ∀ k, k + 1 ≤ K →
      let C := gammaLowerConst m c Kgrad Mmax η₀
      let ηk := etaSchedule η₀ ω k; let ηnext := etaSchedule η₀ ω (k + 1)
      (2 * ηk / (μ * C * ηnext ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) ≤
          (T (k + 1) : ℝ)) :
    let O := fun k ↦ zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus (ν k)
    let epsVal := fun k ↦
      let ηk := etaSchedule η₀ ω k
      min (min ((c * ηk) / 2) (2 * c ^ 2 * ηk))
        ((c * ηk) ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + Kgrad / 4) * R))
    let epsGrad := fun k ↦
      let ηk := etaSchedule η₀ ω k
      min ((c * ηk) / (2 * (3 * (m : ℝ) + 2) * R)) (min (c * Kgrad) (Kgrad / 8))
    let radVal : ℕ → Fin m → ℝ := fun k _ ↦ epsVal k
    let radGrad : ℕ → Fin m → ℝ := fun k _ ↦ epsGrad k
    let bCon := fun k i ↦ ν k * M i
    let start := zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀
    1 - ∑ k : Fin (K + 1), (T k : ℝ) * ((m : ℝ) * δVal k + ((m : ℝ) + 1) * δGrad k) ≤
      (zerothOrderMultiRoundMeasure d μNoise T n K).real {W |
        (∀ k : Fin (K + 1),
          let ηk := etaSchedule η₀ ω k
          let xk := zerothOrderTraj (O k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
            (start W k.1) (T k) (n k) (W k)
          let xHat := zerothOrderRoundEnd (O k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
            (T k) (n k) (start W k.1) (W k)
          (∀ t ≤ T k, xk t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * ηk ≤ -P.con i (xk t)) ∧
          (∀ t ≤ T k, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
              xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
          xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * c * ηk ≤ -P.con i xHat) ∧
          P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
        (let ηK := etaSchedule η₀ ω K
         let xHatK := zerothOrderRoundEnd (O K) ηK M₀ M (radVal K) (radGrad K) (bCon K)
           (T K) (n K) (start W K) (W ⟨K, Nat.lt_succ_self K⟩)
         P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
           ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)))} := by
  subst hc_eq; have hKgrad : 0 < Kgrad := by linarith
  have hL_K : ∀ i, L i ≤ Kgrad := fun i ↦ by linarith [hL i]
  have hc_pos : 0 < boundaryConstC l Kgrad m := boundaryConstC_pos hmfcq.2.2.1 hKgrad m
  refine probReal_zerothOrder_strConvex_of_stepProb hdiam hobj_cont hcon_cont hls hsafe hmfcq hconv
    hL₀ hL hM₀ hM hβHat_pos hβHat hKgrad hlK hL_K hη₀_pos hη₀ρ hη₀_le hω_pos hω_le hμ hstrong
    hxEta_mem hxEta_min hxStar_mem hT_pos
    (fun k hk ↦ by have := hδVal0 k hk; have := hδGrad0 k hk; positivity)
    (fun k hk ↦ (hν_pos k hk).le) hν_le hξObjP_lp.aestronglyMeasurable.aemeasurable
    hξObjM_lp.aestronglyMeasurable.aemeasurable
    (fun i ↦ (hξConP_lp i).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hξConM_lp i).aestronglyMeasurable.aemeasurable) hx₀ hT0 hTk
    fun k hk z hz hslack ↦ probReal_zerothOrder_convex_chebyshev_goodStep_ge hz hobj_cont hcon_cont
      hls hc_pos (etaSchedule_pos hη₀_pos hω_pos k) hdiam.1 hL₀ hL hLmax hLK hM₀ hM hMmax
      (by simpa [mul_assoc] using hslack) (hν_pos k hk) (hν_le k hk) hξObjP_lp hξObjM_lp hξConP_lp
      hξConM_lp hξObjP_mean hξObjM_mean hξConP_mean hξConM_mean hξObjP_var hξObjM_var hξConP_var
      hξConM_var hσ_nn hσ_val (hδVal0 k hk) (hδGrad0 k hk) (hn k hk)

/-- Total `Õ(d² / (μ η⁵ δ))` Chebyshev zeroth-order sample complexity across rounds `k = 0..K`
for strongly-convex problems (`Õ(d² σ² / (μ η⁵))` at per-step confidence `δ`). -/
theorem zerothOrder_strConvex_chebyshev_complexity_le (m d K : ℕ) [NeZero d] (T : ℕ → ℕ)
    {c η₀ ω η μ initSq ν₀ R Lmax Kgrad Mmax βHat β σValMax σ kNu δ : ℝ} {ν : ℕ → ℝ}
    (hc : 0 < c) (hη₀ : 0 < η₀) (hη : 0 < η) (hη_le : η ≤ etaSchedule η₀ ω K)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hμ : 0 < μ) (hR : 0 < R) (hLmax : 0 < Lmax)
    (hKgrad : 0 < Kgrad) (hMmax : 0 ≤ Mmax) (hβHat : 0 < βHat) (hβ : 0 < β)
    (hkNu : 0 < kNu) (hν_low : ∀ k ≤ K, kNu * etaSchedule η₀ ω k ≤ ν k)
    (hν_hi : ∀ k ≤ K, ν k ≤ ν₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (harg_ge : 1 ≤ 2 * (m : ℝ) * Lmax * R * βHat / (etaSchedule η₀ ω 1 * β))
    (hT0 : (T 0 : ℝ) ≤ initSq / (gammaLowerConst m c Kgrad Mmax η₀ * η₀ ^ 2) + 1)
    (hTk : ∀ k ∈ Finset.Icc 1 K,
      let C := gammaLowerConst m c Kgrad Mmax η₀
      let ηprev := etaSchedule η₀ ω (k - 1)
      let ηk := etaSchedule η₀ ω k
      (T k : ℝ) ≤ (2 * ηprev / (μ * C * ηk ^ 2)) * (1 + (m : ℝ) * (1 - ω) *
        Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηk * β))) + 1) :
    let C₀ := gammaLowerConst m c Kgrad Mmax η₀
    let kVal := min (min (c / (2 * η₀)) (2 * c ^ 2 / η₀))
      (c ^ 2 / ((3 * (m : ℝ) + 2) * (Lmax + Kgrad / 4) * R))
    let kGrad := min (min (1 / (2 * (3 * (m : ℝ) + 2) * R)) (c / (2 * (3 * (m : ℝ) + 2) * R)))
      (min (Kgrad / (4 * η₀)) (min (c * Kgrad / η₀) (Kgrad / (8 * η₀))))
    let Ccheb₀ := zerothOrderChebBatchConst η₀ ν₀ Lmax Mmax σValMax σ kNu kVal kGrad
    let n := fun k ↦ batchSizeChebyshevConvex m c (etaSchedule η₀ ω k) R Lmax Kgrad σValMax
      (zerothOrderGradVarMaxSq d (ν k) Lmax Mmax σ) δ
    (T 0 : ℝ) * (n 0 : ℝ) + ∑ k ∈ Finset.Icc 1 K, (T k : ℝ) * (n k : ℝ) ≤
      (initSq / (C₀ * η₀ ^ 2) + 1) * (((Ccheb₀ / δ) * (d : ℝ) ^ 2) / η₀ ^ 4) +
        (K : ℝ) * (((2 * (1 + (m : ℝ) * (1 - ω) *
          Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))) / (ω * μ * C₀) + η) *
            ((Ccheb₀ / δ) * (d : ℝ) ^ 2)) / η ^ 5) := by
  intro C₀ kVal kGrad Ccheb₀ n
  have hC₀_pos : 0 < C₀ := gammaLowerConst_pos hc hKgrad hMmax hη₀.le
  have hCb_nn : 0 ≤ (Ccheb₀ / δ) * (d : ℝ) ^ 2 := by
    dsimp [Ccheb₀]; positivity
  have hn_bd : ∀ k ≤ K, (n k : ℝ) ≤ ((Ccheb₀ / δ) * (d : ℝ) ^ 2) / (etaSchedule η₀ ω k) ^ 4 :=
    fun k hk ↦ batchSizeChebyshevConvex_zerothOrder_le m d hc (etaSchedule_pos hη₀ hω0 k)
      ((etaSchedule_antitone hη₀.le hω0.le hω1.le (Nat.zero_le k)).trans_eq (etaSchedule_zero η₀ ω))
      hR hLmax hKgrad hkNu (hν_low k hk) (hν_hi k hk) hδ0 hδ1
  exact strConvex_total_samples_le m K T n hη₀ hη hη_le hω0 hω1 hμ hC₀_pos hCb_nn hLmax hR
    hβHat hβ harg_ge hT0 hTk hn_bd

end ChebyshevConvergence

/-! ### 4. Concrete `Fin 2` Rademacher Safe Zeroth-Order Convergence Witness -/

section Witness

/-- Concrete intended-domain witness on `EuclideanSpace ℝ (Fin 2)` with Rademacher noise
`rademacherProductMeasure (Fin 2)`: minimizing `‖x‖² / 2` over the unit disk `‖x‖² - 1 ≤ 0`
starting from non-stationary `x₀ = ![1 / 2, 0]` (`x₀ ≠ 0`) satisfies all hypotheses of
`probReal_zerothOrder_convex_convergence_ge` jointly, ensuring with probability `≥ 3 / 4` that
every Markov iterate and spherical query point remains strictly feasible while the weighted-average
iterate achieves the barrier and primal suboptimality guarantees. -/
theorem exists_zerothOrder_safeConvergence_fin2_witness :
    ∃ (P : BarrierProgram 2 1) (ξPlus ξMinus : (Fin 2 → Bool) → ℝ)
      (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (c ν : ℝ) (T n : ℕ)
      (radVal radGrad : Fin 1 → ℝ),
      0 < T ∧ 0 < n ∧ 0 < ν ∧ x₀ ≠ xStar ∧ P.IsConvex ∧ P.HasBoundedDiameter 2 ∧
      P.HasSafeStart 0 1 ∧ x₀ ∈ P.strictFeasibleSet ∧ xStar ∈ P.feasibleSet ∧
      IsMinOn P.obj P.feasibleSet xStar ∧
      let O := zerothOrderStochasticOracle P ξPlus ξMinus (fun _ ↦ ξPlus) (fun _ ↦ ξMinus) ν
      let x := zerothOrderTraj O (1 / 2) 1 (fun _ ↦ 2) radVal radGrad (fun _ ↦ ν * 2) x₀ T n
      (3 / 4 : ℝ) ≤ (zerothOrderTrajMeasure 2 (rademacherProductMeasure (Fin 2)) T n).real {ω |
        let g := fun t ↦ if ht : t < T then oracleLBGradEst O (1 / 2) (x ω t) n (ω ⟨t, ht⟩) else 0
        let γ := fun t ↦ if ht : t < T then adaptiveGamma (1 / 2) 1 (fun _ ↦ 2)
          (fun i ↦ -batchAvgScalar (O.valCon i (x ω t)) n (ω ⟨t, ht⟩) - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x ω t)) n (ω ⟨t, ht⟩)) (g t)| +
            ν * 2 + radGrad i) (g t) else 0
        let xHat := weightedAvgIterate γ (fun t ↦ x ω (t + 1)) T
        (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * c * (1 / 2) ≤ -P.con i (x ω t)) ∧
        (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          x ω t + ν • (s : EuclideanSpace ℝ (Fin 2)) ∈ P.strictFeasibleSet ∧
            x ω t + ν • (s : EuclideanSpace ℝ (Fin 2)) ∈ P.feasibleSet) ∧
        xHat ∈ P.strictFeasibleSet ∧
        P.logBarrier (1 / 2) xHat - P.logBarrier (1 / 2) xStar ≤ 1 / 2 ∧
        P.obj xHat - P.obj xStar ≤ (1 / 2 : ℝ) * ((1 : ℝ) + 1) +
          (1 / 2 : ℝ) * (1 : ℝ) * Real.log (2 * (1 : ℝ) * 2 * 2 * 1 / ((1 / 2 : ℝ) * 1))} := by
  let P : BarrierProgram 2 1 := ⟨fun z ↦ ‖z‖ ^ 2 / 2, fun _ z ↦ ‖z‖ ^ 2 - 1⟩
  let μNoise := rademacherProductMeasure (Fin 2)
  let ξPlus : (Fin 2 → Bool) → ℝ := fun ω ↦ rademacherEuclideanVec (Fin 2) ω 0
  let ξMinus : (Fin 2 → Bool) → ℝ := fun ω ↦ rademacherEuclideanVec (Fin 2) ω 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hfeas_norm : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ P.feasibleSet ↔ ‖z‖ ≤ 1 := fun z ↦ by
    simp only [BarrierProgram.mem_feasibleSet_iff, P]
    exact ⟨fun h ↦ by nlinarith [h 0, norm_nonneg z], fun h _ ↦ by nlinarith [norm_nonneg z]⟩
  have hdiam : P.HasBoundedDiameter 2 := ⟨two_pos, fun x hx y hy ↦
    (norm_sub_le x y).trans ((add_le_add ((hfeas_norm x).mp hx) ((hfeas_norm y).mp hy)).trans_eq
      (by norm_num))⟩
  have hsafe : P.HasSafeStart (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨one_pos, fun _ ↦ by simp [P]⟩
  have hstrong_obj : StrongConvexOn Set.univ 1 P.obj := by
    rw [strongConvexOn_iff_convex, show (fun z : EuclideanSpace ℝ (Fin 2) ↦
      P.obj z - 1 / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 from funext fun z ↦ by simp [P]; ring]
    exact convexOn_const 0 convex_univ
  have hstrong_con : StrongConvexOn Set.univ 2 (P.con 0) := by
    rw [strongConvexOn_iff_convex, show (fun z : EuclideanSpace ℝ (Fin 2) ↦
      P.con 0 z - 2 / 2 * ‖z‖ ^ 2) = fun _ ↦ -1 from funext fun z ↦ by simp [P]]
    exact convexOn_const (-1) convex_univ
  have hconv : P.IsConvex :=
    ⟨hstrong_obj.convexOn (fun _ ↦ by positivity),
      fun i ↦ by fin_cases i; exact hstrong_con.convexOn (fun _ ↦ by positivity)⟩
  have hobj_cont : Continuous P.obj := (continuous_norm.pow 2).div_const 2
  have hcon_cont : ∀ i, Continuous (P.con i) := fun _ ↦ (continuous_norm.pow 2).sub continuous_const
  have hdiff_obj : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt P.obj z z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((hasFDerivAt_id z).norm_sq.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [P]; ring)).congr_fderiv (by ext v; simp)
  have hdiff_con : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (P.con 0) ((2 : ℝ) • z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (((hasFDerivAt_id z).norm_sq.sub_const 1).congr_fderiv (by ext v; simp))
  have hls : P.HasLipSmoothOn P.feasibleSet 1 1 (fun _ ↦ 2) (fun _ ↦ 2) := by
    refine ⟨one_pos, one_pos, fun _ ↦ two_pos, fun _ ↦ two_pos,
      fun z _ ↦ (hdiff_obj z).differentiableAt, fun _ z _ ↦ (hdiff_con z).differentiableAt,
      fun x hx y hy ↦ ?_, fun _ x hx y hy ↦ ?_, fun x _ y _ ↦ ?_, fun _ x _ y _ ↦ ?_⟩
    · have hx1 := (hfeas_norm x).mp hx; have hy1 := (hfeas_norm y).mp hy
      have hid : |P.obj x - P.obj y| = ((‖x‖ + ‖y‖) / 2) * |‖x‖ - ‖y‖| := by
        dsimp [P]; rw [show ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 = ((‖x‖ + ‖y‖) / 2) * (‖x‖ - ‖y‖) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
      rw [hid]; exact (mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _)
        zero_le_one)
    · have hx1 := (hfeas_norm x).mp hx; have hy1 := (hfeas_norm y).mp hy
      have hid : |P.con 0 x - P.con 0 y| = (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| := by
        dsimp [P]; rw [show (‖x‖ ^ 2 - 1) - (‖y‖ ^ 2 - 1) = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
      rw [hid]; exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _) zero_le_two
    · rw [(hdiff_obj x).gradient, (hdiff_obj y).gradient, one_mul]
    · rw [(hdiff_con x).gradient, (hdiff_con y).gradient, ← smul_sub, norm_smul,
        Real.norm_of_nonneg zero_le_two]
  have hmfcq : P.HasExtendedMFCQ 1 (1 / 2) (1 / 8) := by
    convert P.hasExtendedMFCQ_of_convex hdiam hsafe hconv
      (fun _ z _ ↦ (hdiff_con z).differentiableAt) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) using 1
    norm_num
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
  have hx₀_strict : x₀ ∈ P.strictFeasibleSet := fun _ ↦ by change ‖x₀‖ ^ 2 - 1 < 0; linarith
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [x₀] at this
  have hx₀_slack : ∀ i, (boundaryBarC (1 / 8) 4 1 / 2) * (1 / 2 : ℝ) ≤ -P.con i x₀ := fun i ↦ by
    have hbar := boundaryBarC_le_one (l := 1 / 8) (K := 4) (by norm_num) (by norm_num) 1
    have h0 : -P.con i x₀ = 3 / 4 := by change -(‖x₀‖ ^ 2 - 1) = 3 / 4; linarith
    nlinarith
  have hβHat : ∀ (i : Fin 1), ∀ z ∈ P.feasibleSet, -P.con i z ≤ (1 : ℝ) := fun _ z hz ↦ by
    change -(‖z‖ ^ 2 - 1) ≤ 1; linarith [sq_nonneg ‖z‖]
  have h0_min_obj : IsMinOn P.obj P.feasibleSet 0 := fun z _ ↦ by
    dsimp [P]; rw [norm_zero]; norm_num; positivity
  have h0_min_bar : IsMinOn (P.logBarrier (1 / 2)) P.strictFeasibleSet 0 := fun z hz ↦ by
    simp only [BarrierProgram.logBarrier_apply, Fin.sum_univ_one]
    have hz_con : -P.con 0 z ≤ 1 := by change -(‖z‖ ^ 2 - 1) ≤ 1; linarith [sq_nonneg ‖z‖]
    have hlog := neg_nonneg.mpr (Real.log_nonpos (neg_pos.mpr (hz 0)).le hz_con)
    have h0 : P.obj 0 = 0 ∧ -P.con 0 0 = 1 := ⟨by simp [P], by simp [P]⟩
    rw [h0.1, h0.2, Real.log_one, neg_zero, mul_zero, add_zero]
    exact add_nonneg (by change 0 ≤ ‖z‖ ^ 2 / 2; positivity) (by positivity)
  set c := boundaryConstC (1 / 8) 4 1
  have hc_pos : 0 < c := boundaryConstC_pos (by norm_num) (by norm_num) 1
  have hC_pos : 0 < gammaLowerConst 1 c 4 2 (1 / 2) :=
    gammaLowerConst_pos hc_pos (by norm_num) (by norm_num) (by norm_num)
  set ν := safeSampleRadius 1 c (1 / 2) 2 2 4 2
  have hν_pos : 0 < ν := safeSampleRadius_pos (m := 1) (R := 2) (Lmax := 2)
    hc_pos (by norm_num) (by norm_num) two_pos
  set T := Nat.ceil (max 1 ((1 / 4 : ℝ) / (gammaLowerConst 1 c 4 2 (1 / 2) * (1 / 2 : ℝ) ^ 2)))
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hT_bd : ‖x₀ - 0‖ ^ 2 / (gammaLowerConst 1 c 4 2 (1 / 2) * (1 / 2 : ℝ) ^ 2) ≤ (T : ℝ) := by
    rw [sub_zero, hx₀_sq]
    exact (le_max_right 1 _).trans (Nat.le_ceil _)
  set δVal : ℝ := 1 / (8 * (T : ℝ))
  set δGrad : ℝ := 1 / (16 * (T : ℝ))
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_pos
  have hδV0 : 0 < δVal := by dsimp [δVal]; positivity
  have hδV1 : δVal ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hδG0 : 0 < δGrad := by dsimp [δGrad]; positivity
  have hδG1 : δGrad ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let hrad := isSubgaussianVec_rademacherEuclideanVec (Fin 2)
  have hξP := hrad.hasSubgaussianMGF_coord_euclideanSpace 0
  have hξM := hrad.hasSubgaussianMGF_coord_euclideanSpace 1
  set n := batchSizeConvex 1 2 c (1 / 2) 2 2 4 1 (zerothOrderSigmaGradMax 2 ν 2 1) (min δVal δGrad)
  have hn_pos : 0 < n := batchSizeConvex_pos _ _ _ _ _ _ _ _ _ _
  have hprob := probReal_zerothOrder_convex_convergence_ge (P := P) (c := c) (η := 1 / 2) (R := 2)
    (L₀ := 1) (M₀ := 1) (Lmax := 2) (Mmax := 2) (β := 1) (ρ := 1 / 2) (l := 1 / 8) (K := 4)
    (βHat := 1) (σ := 1) (σValMax := 1) (δVal := δVal) (δGrad := δGrad) (ν := ν)
    (ξObjPlus := ξPlus) (ξObjMinus := ξMinus) (ξConPlus := fun _ ↦ ξPlus)
    (ξConMinus := fun _ ↦ ξMinus) (x₀ := x₀) (xSafe := 0) (xEta := 0) (xStar := 0) (T := T)
    (n := n) rfl hdiam hT_pos hobj_cont hcon_cont hls hsafe hmfcq hconv (by norm_num) le_rfl
    le_rfl (by norm_num) (fun _ ↦ le_rfl) two_pos (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ le_rfl) two_pos one_pos hβHat hν_pos le_rfl hξP hξM (fun _ ↦ hξP) (fun _ ↦ hξM)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) zero_le_one le_rfl
    hδV0 hδV1 hδG0 hδG1 le_rfl hsafe.mem_strictFeasibleSet h0_min_bar hsafe.mem_feasibleSet
    hx₀_slack hT_bd
  have h34 : (3 / 4 : ℝ) = 1 - (T : ℝ) * ((1 : ℝ) * δVal + ((1 : ℝ) + 1) * δGrad) := by
    have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
    dsimp [δVal, δGrad]; field_simp [hTne]; norm_num
  let radVal : Fin 1 → ℝ := fun _ ↦ √(2 * (1 / (n : ℝ)) * Real.log (2 / δVal))
  let cGrad : Fin 1 → ℝ≥0 := fun _ ↦ ⟨(2 : ℝ) ^ 2 * 2 ^ 2, by positivity⟩ +
    ⟨((2 : ℝ) / ν) ^ 2, by positivity⟩ * (1 + 1 : ℝ≥0) ^ 2
  let radGrad : Fin 1 → ℝ := fun i ↦
    √(8 * ((cGrad i : ℝ) / (n : ℝ)) * (2 * Real.log 5 + Real.log (1 / δGrad)))
  refine ⟨P, ξPlus, ξMinus, x₀, 0, c, ν, T, n, radVal, radGrad, hT_pos, hn_pos, hν_pos,
    hx₀_ne, hconv, hdiam, hsafe, hx₀_strict, hsafe.mem_feasibleSet, h0_min_obj, ?_⟩
  exact h34.trans_le (by
    simpa only [radVal, radGrad, cGrad, Nat.cast_one, Nat.cast_ofNat, NNReal.coe_one,
      NNReal.sqrt_one] using hprob)

end Witness

end Papers.arxiv_2207_10415
