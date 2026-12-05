module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Jordana, Bilal Hammoud, Justin
   Carpentier, Ludovic Righetti, "Stagewise Newton Method for Dynamic Game Control with
   Imperfect State Observation", arXiv:2206.11341 (v1), https://arxiv.org/abs/2206.11341v1, DOI:
   https://doi.org/10.1109/LCSYS.2022.3184657. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11341.MeritFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cooperative Regime (`μ < 0`) and Direct Cost Descent

Formalizes Section III-E (`method.tex:204-210`) of Armand Jordana, Bilal Hammoud, Justin
Carpentier, and Ludovic Righetti, *Stagewise Newton Method for Dynamic Game Control with
Imperfect State Observation* (`arXiv:2206.11341v1`):

1. **Positive disturbance weights (`μ < 0`)**: proves `cooperative_neg_inv_two_mul_eq` and
   `unconstrainedObjective_cooperative_eq`, rewriting `-(1 / (2 * μ))` as `1 / (2 * |μ|) > 0`.
2. **Joint convexity and global optimality**: proves `convexOn_trajObjective_cooperative`,
   `IsStationaryPoint.isMinOn_of_convexOn`, `IsStationaryPoint.isLocalMin_of_convexOn`, and
   `IsStationaryPoint.isGlobalMin_cooperative`.
3. **Second-derivative PSD and direct Newton descent on `J`**: proves
   `sndFDeriv_nonneg_of_convexOn` (every `C^2` globally convex function has positive semidefinite
   second Fréchet derivative), `fderiv_newtonStep_le_zero_of_convexOn`,
   `fderiv_newtonStep_lt_zero_of_convexOn`, `fderiv_trajObjective_newtonStep_cooperative`, and
   `fderiv_trajObjective_stagewiseNewtonStep_cooperative`, showing that under `μ < 0`, symmetric
   PSD weights, convex costs, and affine dynamics/measurements, the Algorithm 1 step
   `stagewiseNewtonStep ... z` is always a descent direction (`fderiv ℝ J z p ≤ 0`, and strictly
   negative whenever `fderiv ℝ J z ≠ 0`), justifying the use of `J` directly as a merit function
   (`method.tex:209-210`).

## Main declarations

- `Papers.arxiv_2206_11341.cooperative_neg_inv_two_mul_eq`,
  `Papers.arxiv_2206_11341.unconstrainedObjective_cooperative_eq`,
  `Papers.arxiv_2206_11341.convexOn_trajObjective_cooperative`.
- `Papers.arxiv_2206_11341.IsStationaryPoint.isMinOn_of_convexOn`,
  `Papers.arxiv_2206_11341.IsStationaryPoint.isLocalMin_of_convexOn`,
  `Papers.arxiv_2206_11341.IsStationaryPoint.isGlobalMin_cooperative`.
- `Papers.arxiv_2206_11341.sndFDeriv_nonneg_of_convexOn`,
  `Papers.arxiv_2206_11341.fderiv_newtonStep_le_zero_of_convexOn`,
  `Papers.arxiv_2206_11341.fderiv_newtonStep_lt_zero_of_convexOn`,
  `Papers.arxiv_2206_11341.fderiv_trajObjective_newtonStep_cooperative`,
  `Papers.arxiv_2206_11341.fderiv_trajObjective_stagewiseNewtonStep_cooperative`.

## Source correspondence

- `method.tex:204-210` (Section III-E, Cooperative case):
  `unconstrainedObjective_cooperative_eq`, `convexOn_trajObjective_cooperative`,
  `IsStationaryPoint.isGlobalMin_cooperative`, `fderiv_trajObjective_newtonStep_cooperative`,
  `fderiv_trajObjective_stagewiseNewtonStep_cooperative`.
-/

public section

open Filter Finset Matrix Set
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2206_11341

section CooperativeCase

variable {T t nx ny nu : ℕ}

/-- In the cooperative regime (`μ < 0`, `method.tex:204-210`), the penalty coefficient
`-(1 / (2 * μ))` equals `1 / (2 * |μ|) > 0`. -/
theorem cooperative_neg_inv_two_mul_eq {μ : ℝ} (hμ : μ < 0) :
    -(1 / (2 * μ)) = 1 / (2 * |μ|) ∧ 0 < 1 / (2 * |μ|) := by
  have hneg : 0 < -μ := neg_pos.mpr hμ
  rw [abs_of_neg hμ]
  refine ⟨?_, by positivity⟩
  field_simp [hμ.ne]

/-- For `μ < 0`, `unconstrainedObjective` adds all disturbance quadratic penalties with positive
weight `1 / (2 * |μ|) > 0` (`method.tex:206-210`). -/
theorem unconstrainedObjective_cooperative_eq (T t : ℕ) {μ : ℝ} (hμ : μ < 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ)
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (x : ℕ → (Fin nx → ℝ)) (uFut : ℕ → (Fin nu → ℝ)) :
    unconstrainedObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R x uFut =
      let u := combineControl t uPast uFut
      (∑ j ∈ Finset.range T, ℓ j (x j) (u j)) + ℓT (x T) +
        (1 / (2 * |μ|)) * ((x 0 - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (x 0 - xHat0))) +
        (1 / (2 * |μ|)) *
          (∑ j ∈ Finset.Icc 1 t,
            (yMeas j - h j (x j)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (x j)))) +
        (1 / (2 * |μ|)) *
          (∑ j ∈ Finset.range T,
            (x (j + 1) - f j (x j) (u j)) ⬝ᵥ
              ((Q (j + 1))⁻¹ *ᵥ (x (j + 1) - f j (x j) (u j)))) := by
  rw [unconstrainedObjective_def]
  dsimp only
  have hc := (cooperative_neg_inv_two_mul_eq hμ).1
  rw [← hc]
  ring

private lemma convexOn_quadForm_of_isSymm_posSemidef {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsymm : A.IsSymm)
    (hApsd : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)) :
    ConvexOn ℝ Set.univ (fun v : Fin n → ℝ ↦ v ⬝ᵥ (A *ᵥ v)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hsym_uv : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAsymm.eq, dotProduct_comm]
  have hdiff_nonneg : 0 ≤ a * b * ((u - v) ⬝ᵥ (A *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) (hApsd (u - v))
  have hquad_sub : (u - v) ⬝ᵥ (A *ᵥ (u - v)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
    simp only [sub_dotProduct, mulVec_sub, dotProduct_sub, hsym_uv]
    ring
  have hquad_comb : (a • u + b • v) ⬝ᵥ (A *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (A *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (A *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
    simp only [add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hsym_uv]
    ring
  have ha2 : a ^ 2 = a - a * b := by
    calc a ^ 2 = a * (a + b) - a * b := by ring
      _ = a - a * b := by rw [hab, mul_one]
  have hb2 : b ^ 2 = b - a * b := by
    calc b ^ 2 = b * (a + b) - a * b := by ring
      _ = b - a * b := by rw [hab, mul_one]
  have hdiff_expand : 0 ≤ a * b * (u ⬝ᵥ (A *ᵥ u)) - 2 * (a * b * (u ⬝ᵥ (A *ᵥ v))) +
      a * b * (v ⬝ᵥ (A *ᵥ v)) := by
    calc 0 ≤ a * b * ((u - v) ⬝ᵥ (A *ᵥ (u - v))) := hdiff_nonneg
      _ = a * b * (u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v)) := by rw [hquad_sub]
      _ = _ := by ring
  rw [hquad_comb, ha2, hb2]
  simp only [smul_eq_mul]
  linarith [hdiff_expand]

/-- In the cooperative regime (`μ < 0`), when `P⁻¹`, `(Q (j + 1))⁻¹`, and `(R j)⁻¹` are symmetric
positive semidefinite, stage and terminal costs `ℓ_j, ℓ_T` are convex, and dynamics `f_j` and
measurements `h_j` are affine, `trajObjective` is jointly convex on `TrajectoryVec T t nx nu`. -/
theorem convexOn_trajObjective_cooperative (T t : ℕ) {μ : ℝ} (hμ : μ < 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hPsymm : P⁻¹.IsSymm)
    (hPpsd : ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ (P⁻¹ *ᵥ v))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (hQsymm : ∀ j < T, (Q (j + 1))⁻¹.IsSymm)
    (hQpsd : ∀ j < T, ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ ((Q (j + 1))⁻¹ *ᵥ v))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (hRsymm : ∀ j ∈ Finset.Icc 1 t, (R j)⁻¹.IsSymm)
    (hRpsd : ∀ j ∈ Finset.Icc 1 t, ∀ v : Fin ny → ℝ, 0 ≤ v ⬝ᵥ ((R j)⁻¹ *ᵥ v))
    (hℓ_conv : ∀ j < T,
      ConvexOn ℝ Set.univ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2))
    (hℓT_conv : ConvexOn ℝ Set.univ ℓT)
    (hf_aff : ∀ j < T, ∀ (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) (a b : ℝ),
      a + b = 1 →
      f j (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • f j x₁ u₁ + b • f j x₂ u₂)
    (hh_aff : ∀ j ∈ Finset.Icc 1 t, ∀ (x₁ x₂ : Fin nx → ℝ) (a b : ℝ),
      a + b = 1 → h j (a • x₁ + b • x₂) = a • h j x₁ + b • h j x₂) :
    ConvexOn ℝ Set.univ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) := by
  let sx : ℕ → TrajectoryVec T t nx nu → (Fin nx → ℝ) := fun k z ↦
    if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0
  let su : ℕ → TrajectoryVec T t nx nu → (Fin nu → ℝ) := fun j z ↦
    combineControl t uPast
      (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j
  have hsx_aff : ∀ k (z₁ z₂ : TrajectoryVec T t nx nu) (a b : ℝ),
      sx k (a • z₁ + b • z₂) = a • sx k z₁ + b • sx k z₂ := by
    intro k z₁ z₂ a b
    dsimp [sx]
    split_ifs
    · ext i; rfl
    · simp
  have hsu_aff : ∀ j (z₁ z₂ : TrajectoryVec T t nx nu) (a b : ℝ),
      a + b = 1 → su j (a • z₁ + b • z₂) = a • su j z₁ + b • su j z₂ := by
    intro j z₁ z₂ a b hab
    dsimp [su]
    by_cases hjt : j < t
    · simp only [combineControl_of_lt hjt]
      rw [← add_smul, hab, one_smul]
    · simp only [combineControl_of_le (Nat.le_of_not_lt hjt)]
      split_ifs
      · ext i; rfl
      · simp
  have hc_pos : 0 ≤ 1 / (2 * |μ|) := (cooperative_neg_inv_two_mul_eq hμ).2.le
  have hobj_eq : trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R =
      fun z ↦
        (∑ j ∈ Finset.range T, ℓ j (sx j z) (su j z)) + ℓT (sx T z) +
          (1 / (2 * |μ|)) * ((sx 0 z - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 z - xHat0))) +
          (1 / (2 * |μ|)) *
            (∑ j ∈ Finset.Icc 1 t,
              (yMeas j - h j (sx j z)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j z)))) +
          (1 / (2 * |μ|)) *
            (∑ j ∈ Finset.range T,
              (sx (j + 1) z - f j (sx j z) (su j z)) ⬝ᵥ
                ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) z - f j (sx j z) (su j z)))) := by
    ext z
    have htr : trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z =
        unconstrainedObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R
          (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
          (fun j ↦ if hj : j - t < T - t then unpackControl z ⟨j - t, hj⟩ else 0) := rfl
    rw [htr, unconstrainedObjective_cooperative_eq T t hμ]
  rw [hobj_eq]
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hterm_cost : ∑ j ∈ Finset.range T, ℓ j (sx j (a • z₁ + b • z₂)) (su j (a • z₁ + b • z₂)) ≤
      a * (∑ j ∈ Finset.range T, ℓ j (sx j z₁) (su j z₁)) +
        b * (∑ j ∈ Finset.range T, ℓ j (sx j z₂) (su j z₂)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    rw [hsx_aff, hsu_aff j z₁ z₂ a b hab]
    exact (hℓ_conv j hjT).2 (Set.mem_univ (sx j z₁, su j z₁))
      (Set.mem_univ (sx j z₂, su j z₂)) ha hb hab
  have hterm_T : ℓT (sx T (a • z₁ + b • z₂)) ≤ a * ℓT (sx T z₁) + b * ℓT (sx T z₂) := by
    rw [hsx_aff]
    exact hℓT_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hprior_aff : sx 0 (a • z₁ + b • z₂) - xHat0 =
      a • (sx 0 z₁ - xHat0) + b • (sx 0 z₂ - xHat0) := by
    rw [hsx_aff]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * sx 0 z₁ i + b * sx 0 z₂ i - xHat0 i
        = a * sx 0 z₁ i + b * sx 0 z₂ i - (a + b) * xHat0 i := by rw [hab, one_mul]
      _ = a * (sx 0 z₁ i - xHat0 i) + b * (sx 0 z₂ i - xHat0 i) := by ring
  have hprior : (sx 0 (a • z₁ + b • z₂) - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 (a • z₁ + b • z₂) - xHat0)) ≤
      a * ((sx 0 z₁ - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 z₁ - xHat0))) +
        b * ((sx 0 z₂ - xHat0) ⬝ᵥ (P⁻¹ *ᵥ (sx 0 z₂ - xHat0))) := by
    rw [hprior_aff]
    exact (convexOn_quadForm_of_isSymm_posSemidef hPsymm hPpsd).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hmeas : ∑ j ∈ Finset.Icc 1 t,
      (yMeas j - h j (sx j (a • z₁ + b • z₂))) ⬝ᵥ
        ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j (a • z₁ + b • z₂)))) ≤
      a * (∑ j ∈ Finset.Icc 1 t,
        (yMeas j - h j (sx j z₁)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j z₁)))) +
      b * (∑ j ∈ Finset.Icc 1 t,
        (yMeas j - h j (sx j z₂)) ⬝ᵥ ((R j)⁻¹ *ᵥ (yMeas j - h j (sx j z₂)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hγ_aff : yMeas j - h j (sx j (a • z₁ + b • z₂)) =
        a • (yMeas j - h j (sx j z₁)) + b • (yMeas j - h j (sx j z₂)) := by
      rw [hsx_aff, hh_aff j hj _ _ a b hab]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc yMeas j i - (a * h j (sx j z₁) i + b * h j (sx j z₂) i)
          = (a + b) * yMeas j i - (a * h j (sx j z₁) i + b * h j (sx j z₂) i) := by
            rw [hab, one_mul]
        _ = a * (yMeas j i - h j (sx j z₁) i) + b * (yMeas j i - h j (sx j z₂) i) := by ring
    rw [hγ_aff]
    exact (convexOn_quadForm_of_isSymm_posSemidef (hRsymm j hj) (hRpsd j hj)).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hproc : ∑ j ∈ Finset.range T,
      (sx (j + 1) (a • z₁ + b • z₂) - f j (sx j (a • z₁ + b • z₂)) (su j (a • z₁ + b • z₂))) ⬝ᵥ
        ((Q (j + 1))⁻¹ *ᵥ
          (sx (j + 1) (a • z₁ + b • z₂) -
            f j (sx j (a • z₁ + b • z₂)) (su j (a • z₁ + b • z₂)))) ≤
      a * (∑ j ∈ Finset.range T,
        (sx (j + 1) z₁ - f j (sx j z₁) (su j z₁)) ⬝ᵥ
          ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) z₁ - f j (sx j z₁) (su j z₁)))) +
      b * (∑ j ∈ Finset.range T,
        (sx (j + 1) z₂ - f j (sx j z₂) (su j z₂)) ⬝ᵥ
          ((Q (j + 1))⁻¹ *ᵥ (sx (j + 1) z₂ - f j (sx j z₂) (su j z₂)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjT := Finset.mem_range.mp hj
    have hw_aff :
        sx (j + 1) (a • z₁ + b • z₂) - f j (sx j (a • z₁ + b • z₂)) (su j (a • z₁ + b • z₂)) =
        a • (sx (j + 1) z₁ - f j (sx j z₁) (su j z₁)) +
          b • (sx (j + 1) z₂ - f j (sx j z₂) (su j z₂)) := by
      rw [hsx_aff, hsx_aff, hsu_aff j z₁ z₂ a b hab, hf_aff j hjT _ _ _ _ a b hab]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hw_aff]
    exact (convexOn_quadForm_of_isSymm_posSemidef (hQsymm j hjT) (hQpsd j hjT)).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hp1 := mul_le_mul_of_nonneg_left hprior hc_pos
  have hp2 := mul_le_mul_of_nonneg_left hmeas hc_pos
  have hp3 := mul_le_mul_of_nonneg_left hproc hc_pos
  dsimp only [smul_eq_mul]
  linarith [hterm_cost, hterm_T, hp1, hp2, hp3]

/-- Any stationary point `zStar` on a convex set `s` where `trajObjective` is convex is a
minimizer on `s` (`IsMinOn`). -/
theorem IsStationaryPoint.isMinOn_of_convexOn {T t nx ny nu : ℕ} {μ : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    {ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ}
    {ℓT : (Fin nx → ℝ) → ℝ}
    {xHat0 : Fin nx → ℝ} {uPast : ℕ → (Fin nu → ℝ)} {yMeas : ℕ → (Fin ny → ℝ)}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {s : Set (TrajectoryVec T t nx nu)} {zStar : TrajectoryVec T t nx nu}
    (hstat : IsStationaryPoint T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar)
    (_hs : Convex ℝ s) (hzStar : zStar ∈ s)
    (hconv : ConvexOn ℝ s (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R))
    (hdiff : DifferentiableAt ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar) :
    IsMinOn (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) s zStar := by
  intro z hz
  have hline : HasDerivAt
      (fun θ : ℝ ↦
        trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (zStar + θ • (z - zStar))) 0 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ zStar + θ • (z - zStar)) (z - zStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - zStar)).const_add zStar
    have h2 : HasFDerivAt (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)
        (0 : TrajectoryVec T t nx nu →L[ℝ] ℝ) (zStar + (0 : ℝ) • (z - zStar)) := by
      rw [zero_smul, add_zero,
        ← (isStationaryPoint_iff T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar).mp hstat]
      exact hdiff.hasFDerivAt
    simpa [Function.comp_def] using h2.comp_hasDerivAt 0 h1
  have hslopes : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      θ⁻¹ • (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (zStar + θ • (z - zStar)) -
        trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar) ≤
      trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z -
        trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar := by
    rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨1, zero_lt_one, fun θ hθ ↦ ?_⟩
    change θ⁻¹ * (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R (zStar + θ • (z - zStar)) -
        trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar) ≤
      trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z -
        trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar
    have hcomb : zStar + θ • (z - zStar) = (1 - θ) • zStar + θ • z := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hle := hconv.2 hzStar hz (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    rw [← hcomb] at hle
    simp only [smul_eq_mul] at hle
    rw [inv_mul_le_iff₀ hθ.1]
    linarith
  have htend := hline.tendsto_slope_zero_right
  simp only [zero_smul, zero_add, add_zero] at htend
  have hle0 : (0 : ℝ) ≤
      trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z -
        trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar :=
    le_of_tendsto htend hslopes
  exact sub_nonneg.mp hle0

/-- Any stationary point `zStar` on a convex neighborhood `s ∈ 𝓝 zStar` where `trajObjective` is
convex is a local minimizer (`IsLocalMin`, `method.tex:207-208`). -/
theorem IsStationaryPoint.isLocalMin_of_convexOn {T t nx ny nu : ℕ} {μ : ℝ}
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    {ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ}
    {ℓT : (Fin nx → ℝ) → ℝ}
    {xHat0 : Fin nx → ℝ} {uPast : ℕ → (Fin nu → ℝ)} {yMeas : ℕ → (Fin ny → ℝ)}
    {P : Matrix (Fin nx) (Fin nx) ℝ}
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    {s : Set (TrajectoryVec T t nx nu)} {zStar : TrajectoryVec T t nx nu}
    (hstat : IsStationaryPoint T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar)
    (hs : Convex ℝ s) (hs_nhds : s ∈ 𝓝 zStar)
    (hconv : ConvexOn ℝ s (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R))
    (hdiff : DifferentiableAt ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar) :
    IsLocalMin (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar :=
  (hstat.isMinOn_of_convexOn hs (mem_of_mem_nhds hs_nhds) hconv hdiff).isLocalMin hs_nhds

/-- **Cooperative global optimality (`μ < 0`, `method.tex:206-210`)**: in the cooperative
convex-cost affine-dynamics regime, every stationary point `zStar` is a global minimizer of `J`
jointly over `(x_{0:T}, u_{t:T-1})`. -/
theorem IsStationaryPoint.isGlobalMin_cooperative (T t : ℕ) {μ : ℝ} (hμ : μ < 0)
    {f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ)}
    {ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ}
    {ℓT : (Fin nx → ℝ) → ℝ}
    {xHat0 : Fin nx → ℝ} {uPast : ℕ → (Fin nu → ℝ)} {yMeas : ℕ → (Fin ny → ℝ)}
    {P : Matrix (Fin nx) (Fin nx) ℝ} (hPsymm : P⁻¹.IsSymm)
    (hPpsd : ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ (P⁻¹ *ᵥ v))
    {Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    (hQsymm : ∀ j < T, (Q (j + 1))⁻¹.IsSymm)
    (hQpsd : ∀ j < T, ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ ((Q (j + 1))⁻¹ *ᵥ v))
    {R : ℕ → Matrix (Fin ny) (Fin ny) ℝ}
    (hRsymm : ∀ j ∈ Finset.Icc 1 t, (R j)⁻¹.IsSymm)
    (hRpsd : ∀ j ∈ Finset.Icc 1 t, ∀ v : Fin ny → ℝ, 0 ≤ v ⬝ᵥ ((R j)⁻¹ *ᵥ v))
    (hℓ_conv : ∀ j < T,
      ConvexOn ℝ Set.univ (fun p : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j p.1 p.2))
    (hℓT_conv : ConvexOn ℝ Set.univ ℓT)
    (hf_aff : ∀ j < T, ∀ (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) (a b : ℝ),
      a + b = 1 →
      f j (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • f j x₁ u₁ + b • f j x₂ u₂)
    (hh_aff : ∀ j ∈ Finset.Icc 1 t, ∀ (x₁ x₂ : Fin nx → ℝ) (a b : ℝ),
      a + b = 1 → h j (a • x₁ + b • x₂) = a • h j x₁ + b • h j x₂)
    {zStar : TrajectoryVec T t nx nu}
    (hstat : IsStationaryPoint T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar)
    (hdiff : DifferentiableAt ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) zStar)
    (z : TrajectoryVec T t nx nu) :
    trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R zStar ≤
      trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z :=
  hstat.isMinOn_of_convexOn convex_univ (Set.mem_univ zStar)
    (convexOn_trajObjective_cooperative T t hμ f h ℓ ℓT xHat0 uPast yMeas P hPsymm hPpsd
      Q hQsymm hQpsd R hRsymm hRpsd hℓ_conv hℓT_conv hf_aff hh_aff)
    hdiff (Set.mem_univ z)

/-- Every `C^2` globally convex function on a normed space has positive semidefinite second
Fréchet derivative: `0 ≤ fderiv ℝ (fderiv ℝ φ) z v v`. -/
theorem sndFDeriv_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {z : E} (hcd : ContDiffAt ℝ 2 φ z) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) z v v := by
  let g : ℝ → ℝ := fun s ↦ φ (z + s • v)
  let dg : ℝ → ℝ := fun s ↦ fderiv ℝ φ (z + s • v) v
  obtain ⟨U, hU_nhds, hU_cd⟩ := hcd.contDiffOn (m := 1) (by norm_num) (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hzV⟩
  have hcont_line : Continuous (fun s : ℝ ↦ z + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hball_V : (fun s : ℝ ↦ z + s • v) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    hcont_line.continuousAt.preimage_mem_nhds (by simpa using hV_open.mem_nhds hzV)
  rcases Metric.nhds_basis_ball.mem_iff.mp hball_V with ⟨δ, hδ_pos, hδ_sub⟩
  have hφ_diff : ∀ s ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ φ (z + s • v) := fun s hs ↦
    ((hU_cd.mono hVU _ (hδ_sub hs)).contDiffAt (hV_open.mem_nhds (hδ_sub hs))).differentiableAt
      one_ne_zero
  have hderiv_g : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt g (dg s) s := fun s hs ↦ by
    have hγ : HasDerivAt (fun u : ℝ ↦ z + u • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add z
    exact (hφ_diff s hs).hasFDerivAt.comp_hasDerivAt s hγ
  have hφ' : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : HasFDerivAt (fun x' ↦ fderiv ℝ φ x' v) ((fderiv ℝ (fderiv ℝ φ) z).flip v) z := by
    simpa using hφ'.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hγ0 : HasDerivAt (fun u : ℝ ↦ z + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hdg_deriv : HasDerivAt dg (fderiv ℝ (fderiv ℝ φ) z v v) 0 := by
    have hcomp := (by simpa using hclm :
      HasFDerivAt (fun x' ↦ fderiv ℝ φ x' v)
        ((fderiv ℝ (fderiv ℝ φ) z).flip v) (z + (0 : ℝ) • v)).comp_hasDerivAt 0 hγ0
    convert hcomp using 1 <;> rfl
  have hslopes_dg : ∀ s ∈ Set.Ioo (0 : ℝ) δ, 0 ≤ s⁻¹ • (dg (0 + s) - dg 0) := by
    intro s hs
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs.1.le]; exact hs.2
    have hleft : dg 0 ≤ (g s - g 0) / s := by
      have htend := (hderiv_g 0 (Metric.mem_ball_self hδ_pos)).tendsto_slope_zero_right
      refine le_of_tendsto htend ?_
      rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
      refine ⟨s, hs.1, fun h hh ↦ ?_⟩
      have hcomb : z + h • v = (1 - h / s) • z + (h / s) • (z + s • v) := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ hs.1.ne']
      have hle := hconv.2 (Set.mem_univ z) (Set.mem_univ (z + s • v))
        (sub_nonneg.mpr (div_le_one_of_le₀ hh.2.le hs.1.le))
        (div_pos hh.1 hs.1).le (sub_add_cancel 1 (h / s))
      rw [← hcomb] at hle
      have hle' : g h ≤ (1 - h / s) * g 0 + (h / s) * g s := by
        simpa [g, smul_eq_mul] using hle
      have hs_mul : s * g h ≤ (s - h) * g 0 + h * g s := by
        have h1 : (1 - h / s) * g 0 + (h / s) * g s = ((s - h) * g 0 + h * g s) / s := by
          field_simp [hs.1.ne']
        rw [h1, le_div_iff₀ hs.1] at hle'
        linarith
      change h⁻¹ * (g (0 + h) - g 0) ≤ (g s - g 0) / s
      rw [zero_add, inv_mul_eq_div, div_le_div_iff₀ hh.1 hs.1]
      linarith
    have hright : (g s - g 0) / s ≤ dg s := by
      let gback : ℝ → ℝ := fun h ↦ g (s - h)
      have hgback_deriv : HasDerivAt gback (-dg s) 0 := by
        have hsub : HasDerivAt (fun h : ℝ ↦ s - h) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub s
        have hg := (hderiv_g (s - 0) (by simpa using hs_ball)).comp 0 hsub
        simpa [gback, Function.comp_def] using hg
      have htend := hgback_deriv.tendsto_slope_zero_right
      have hle_neg : -dg s ≤ -((g s - g 0) / s) := by
        refine le_of_tendsto htend ?_
        rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
        refine ⟨s, hs.1, fun h hh ↦ ?_⟩
        have hcomb : z + (s - h) • v = (1 - h / s) • (z + s • v) + (h / s) • z := by
          have h1 : (1 - h / s) * s = s - h := by field_simp [hs.1.ne']
          rw [smul_add, smul_smul, h1]
          module
        have hle := hconv.2 (Set.mem_univ (z + s • v)) (Set.mem_univ z)
          (sub_nonneg.mpr (div_le_one_of_le₀ hh.2.le hs.1.le))
          (div_pos hh.1 hs.1).le (sub_add_cancel 1 (h / s))
        rw [← hcomb] at hle
        have hle' : gback h ≤ (1 - h / s) * g s + (h / s) * g 0 := by
          simpa [gback, g, smul_eq_mul] using hle
        have hs_mul : s * gback h ≤ (s - h) * g s + h * g 0 := by
          have h1 : (1 - h / s) * g s + (h / s) * g 0 = ((s - h) * g s + h * g 0) / s := by
            field_simp [hs.1.ne']
          rw [h1, le_div_iff₀ hs.1] at hle'
          linarith
        change h⁻¹ * (gback (0 + h) - gback 0) ≤ -((g s - g 0) / s)
        have hg0 : gback 0 = g s := by simp [gback]
        rw [zero_add, hg0, inv_mul_eq_div, neg_div', div_le_div_iff₀ hh.1 hs.1]
        linarith
      linarith
    have hdiff_dg : 0 ≤ dg s - dg 0 := by linarith
    change 0 ≤ s⁻¹ * (dg (0 + s) - dg 0)
    rw [zero_add]
    exact mul_nonneg (inv_nonneg.mpr hs.1.le) hdiff_dg
  exact ge_of_tendsto hdg_deriv.tendsto_slope_zero_right
    (by
      rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset]
      exact ⟨δ, hδ_pos, hslopes_dg⟩)

/-- Along any Newton direction `p` (`D² φ(z) p = -Dφ(z)`) of a `C^2` globally convex function
`φ`, `fderiv ℝ φ z p = -D² φ(z)(p, p) ≤ 0`. -/
theorem fderiv_newtonStep_le_zero_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {z p : E} (hcd : ContDiffAt ℝ 2 φ z)
    (hnewt : fderiv ℝ (fderiv ℝ φ) z p = -fderiv ℝ φ z) :
    fderiv ℝ φ z p = -fderiv ℝ (fderiv ℝ φ) z p p ∧ fderiv ℝ φ z p ≤ 0 := by
  have heq : fderiv ℝ φ z p = -fderiv ℝ (fderiv ℝ φ) z p p := by
    rw [hnewt, neg_apply, neg_neg]
  have hnonneg := sndFDeriv_nonneg_of_convexOn hconv hcd p
  exact ⟨heq, by linarith⟩

/-- At any non-stationary point (`fderiv ℝ φ z ≠ 0`) of a `C^2` globally convex function `φ`,
every Newton direction `p` (`D² φ(z) p = -Dφ(z)`) satisfies strict descent
`fderiv ℝ φ z p < 0`. -/
theorem fderiv_newtonStep_lt_zero_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {z p : E} (hcd : ContDiffAt ℝ 2 φ z)
    (hnewt : fderiv ℝ (fderiv ℝ φ) z p = -fderiv ℝ φ z)
    (hnonstat : fderiv ℝ φ z ≠ 0) :
    fderiv ℝ φ z p < 0 := by
  have hle := (fderiv_newtonStep_le_zero_of_convexOn hconv hcd hnewt).2
  by_contra hnot
  have hzero : fderiv ℝ φ z p = 0 := le_antisymm hle (not_lt.mp hnot)
  have hBpp : fderiv ℝ (fderiv ℝ φ) z p p = 0 := by
    have hcongr := DFunLike.congr_fun hnewt p
    rw [neg_apply] at hcongr
    linarith
  have hsymm : IsSymmSndFDerivAt ℝ φ z := hcd.isSymmSndFDerivAt (by simp)
  apply hnonstat
  ext v
  simp only [zero_apply]
  have hBvv : 0 ≤ fderiv ℝ (fderiv ℝ φ) z v v := sndFDeriv_nonneg_of_convexOn hconv hcd v
  let B := fderiv ℝ (fderiv ℝ φ) z
  let s : ℝ := -(B p v) / (B v v + 1)
  have hquad := sndFDeriv_nonneg_of_convexOn hconv hcd (p + s • v)
  have hexpand : B (p + s • v) (p + s • v) = 2 * s * B p v + s ^ 2 * B v v := by
    have hB1 : B (p + s • v) = B p + s • B v := by rw [map_add, map_smul]
    change (B (p + s • v)) (p + s • v) = _
    rw [hB1, add_apply, smul_apply, map_add, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hBpp, hsymm v p]
    ring
  change 0 ≤ B (p + s • v) (p + s • v) at hquad
  rw [hexpand] at hquad
  have hbound : 2 * s * B p v + s ^ 2 * B v v ≤ -((B p v) ^ 2 / (B v v + 1)) := by
    have hs_le : s ^ 2 * B v v ≤ s ^ 2 * (B v v + 1) := by nlinarith [sq_nonneg s]
    have hden_ne : B v v + 1 ≠ 0 := by linarith
    have hid : 2 * s * B p v + s ^ 2 * (B v v + 1) = -((B p v) ^ 2 / (B v v + 1)) := by
      dsimp [s]; field_simp [hden_ne]; ring
    linarith
  have hsq_nonpos : (B p v) ^ 2 / (B v v + 1) ≤ 0 := by linarith
  have hsq_le : (B p v) ^ 2 ≤ 0 := by
    have hden_pos : 0 < B v v + 1 := by linarith
    rwa [div_le_iff₀ hden_pos, zero_mul] at hsq_nonpos
  have hBpv : B p v = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hdv : fderiv ℝ φ z v = -B p v := by
    have := DFunLike.congr_fun hnewt v
    rw [neg_apply] at this
    linarith
  rw [hdv, hBpv, neg_zero]

private lemma contDiff_of_affine {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V → W}
    (hg : ∀ x y (a b : ℝ), a + b = 1 → g (a • x + b • y) = a • g x + b • g y) :
    ContDiff ℝ 2 g := by
  have hsmul : ∀ (r : ℝ) (x : V), g (r • x) - g 0 = r • (g x - g 0) := by
    intro r x
    have h1 := hg x 0 r (1 - r) (add_sub_cancel r 1)
    simp only [smul_zero, add_zero] at h1
    rw [h1, sub_smul, one_smul, smul_sub]
    abel
  have hadd : ∀ x y : V, g (x + y) - g 0 = (g x - g 0) + (g y - g 0) := by
    intro x y
    have h1 := hg ((2 : ℝ) • x) ((2 : ℝ) • y) (1 / 2) (1 / 2) (by norm_num)
    have hx2 : (1 / 2 : ℝ) • ((2 : ℝ) • x) = x := by rw [smul_smul]; norm_num
    have hy2 : (1 / 2 : ℝ) • ((2 : ℝ) • y) = y := by rw [smul_smul]; norm_num
    rw [hx2, hy2] at h1
    have hsx : g ((2 : ℝ) • x) = (2 : ℝ) • (g x - g 0) + g 0 :=
      eq_add_of_sub_eq (hsmul 2 x)
    have hsy : g ((2 : ℝ) • y) = (2 : ℝ) • (g y - g 0) + g 0 :=
      eq_add_of_sub_eq (hsmul 2 y)
    rw [h1, hsx, hsy]
    module
  let L : V →ₗ[ℝ] W :=
    { toFun := fun x ↦ g x - g 0
      map_add' := hadd
      map_smul' := hsmul }
  have heq : g = fun x ↦ L.toContinuousLinearMap x + g 0 := by
    ext x; simp [L]
  rw [heq]
  exact (L.toContinuousLinearMap.contDiff.of_le le_top).add contDiff_const

/-- **Direct Lyapunov / merit descent on `J` in the cooperative convex regime
(`method.tex:209-210`)**: for `μ < 0`, symmetric PSD `P⁻¹, Q⁻¹, R⁻¹`, convex costs `ℓ_j, ℓ_T`,
and affine `f_j, h_j`, any Newton direction `p` (`D² J(z) p = -DJ(z)`) satisfies
`fderiv ℝ J z p = -D² J(z)(p, p) ≤ 0`, with strict descent `fderiv ℝ J z p < 0` whenever
`fderiv ℝ J z ≠ 0`. -/
theorem fderiv_trajObjective_newtonStep_cooperative
    (T t : ℕ) {μ : ℝ} (hμ : μ < 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hPsymm : P⁻¹.IsSymm)
    (hPpsd : ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ (P⁻¹ *ᵥ v))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (hQsymm : ∀ j < T, (Q (j + 1))⁻¹.IsSymm)
    (hQpsd : ∀ j < T, ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ ((Q (j + 1))⁻¹ *ᵥ v))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (hRsymm : ∀ j ∈ Finset.Icc 1 t, (R j)⁻¹.IsSymm)
    (hRpsd : ∀ j ∈ Finset.Icc 1 t, ∀ v : Fin ny → ℝ, 0 ≤ v ⬝ᵥ ((R j)⁻¹ *ᵥ v))
    (hℓ_conv : ∀ j < T,
      ConvexOn ℝ Set.univ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2))
    (hℓT_conv : ConvexOn ℝ Set.univ ℓT)
    (hf_aff : ∀ j < T, ∀ (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) (a b : ℝ),
      a + b = 1 →
      f j (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • f j x₁ u₁ + b • f j x₂ u₂)
    (hh_aff : ∀ j ∈ Finset.Icc 1 t, ∀ (x₁ x₂ : Fin nx → ℝ) (a b : ℝ),
      a + b = 1 → h j (a • x₁ + b • x₂) = a • h j x₁ + b • h j x₂)
    (z p : TrajectoryVec T t nx nu)
    (hℓ_cd : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT_cd : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hnewt : fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p =
      -fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z) :
    fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p =
      -fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p p ∧
    fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p ≤ 0 ∧
    (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z ≠ 0 →
      fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p < 0) := by
  have hconv := convexOn_trajObjective_cooperative T t hμ f h ℓ ℓT xHat0 uPast yMeas
    P hPsymm hPpsd Q hQsymm hQpsd R hRsymm hRpsd hℓ_conv hℓT_conv hf_aff hh_aff
  have hf_cd : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)) := by
    intro j hj
    exact (contDiff_of_affine (g := fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      (fun q₁ q₂ a b hab ↦ hf_aff j hj q₁.1 q₂.1 q₁.2 q₂.2 a b hab)).contDiffAt
  have hh_cd : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0) := fun j hj ↦
    (contDiff_of_affine (hh_aff j hj)).contDiffAt
  have hJ_cd := contDiffAt_trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z
    hf_cd hh_cd hℓ_cd hℓT_cd
  have hle := fderiv_newtonStep_le_zero_of_convexOn hconv hJ_cd hnewt
  exact ⟨hle.1, hle.2, fderiv_newtonStep_lt_zero_of_convexOn hconv hJ_cd hnewt⟩

/-- **Direct Lyapunov / merit descent on `J` for Algorithm 1 in the cooperative convex regime
(`method.tex:209-210`)**: under `μ < 0`, symmetric PSD `P⁻¹, Q⁻¹, R⁻¹`, convex `ℓ_j, ℓ_T`,
affine `f_j, h_j`, and `StagewiseNonsingular`, the Algorithm 1 step
`p = stagewiseNewtonStep T t μ ... z` yields `fderiv ℝ J z p ≤ 0` (and `< 0` when
`fderiv ℝ J z ≠ 0`). -/
theorem fderiv_trajObjective_stagewiseNewtonStep_cooperative
    {T t : ℕ} (ht : t ≤ T) {μ : ℝ} (hμ : μ < 0)
    (f : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (h : ℕ → (Fin nx → ℝ) → (Fin ny → ℝ))
    (ℓ : ℕ → (Fin nx → ℝ) → (Fin nu → ℝ) → ℝ)
    (ℓT : (Fin nx → ℝ) → ℝ)
    (xHat0 : Fin nx → ℝ) (uPast : ℕ → (Fin nu → ℝ)) (yMeas : ℕ → (Fin ny → ℝ))
    (P : Matrix (Fin nx) (Fin nx) ℝ) (hP : P.IsSymm)
    (hPpsd : ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ (P⁻¹ *ᵥ v))
    (Q : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (hQ : ∀ j < T, (Q (j + 1)).IsSymm)
    (hQpsd : ∀ j < T, ∀ v : Fin nx → ℝ, 0 ≤ v ⬝ᵥ ((Q (j + 1))⁻¹ *ᵥ v))
    (R : ℕ → Matrix (Fin ny) (Fin ny) ℝ)
    (hR : ∀ j ∈ Finset.Icc 1 t, (R j).IsSymm)
    (hRpsd : ∀ j ∈ Finset.Icc 1 t, ∀ v : Fin ny → ℝ, 0 ≤ v ⬝ᵥ ((R j)⁻¹ *ᵥ v))
    (hℓ_conv : ∀ j < T,
      ConvexOn ℝ Set.univ (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2))
    (hℓT_conv : ConvexOn ℝ Set.univ ℓT)
    (hf_aff : ∀ j < T, ∀ (x₁ x₂ : Fin nx → ℝ) (u₁ u₂ : Fin nu → ℝ) (a b : ℝ),
      a + b = 1 →
      f j (a • x₁ + b • x₂) (a • u₁ + b • u₂) = a • f j x₁ u₁ + b • f j x₂ u₂)
    (hh_aff : ∀ j ∈ Finset.Icc 1 t, ∀ (x₁ x₂ : Fin nx → ℝ) (a b : ℝ),
      a + b = 1 → h j (a • x₁ + b • x₂) = a • h j x₁ + b • h j x₂)
    (z : TrajectoryVec T t nx nu)
    (hℓ_cd : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ ℓ j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)))
    (hℓT_cd : ContDiffAt ℝ 2 ℓT
      (if hk : T < T + 1 then unpackState z ⟨T, hk⟩ else 0))
    (hns : StagewiseNonsingular T t μ f h ℓ ℓT xHat0 yMeas P Q R
      (fun k ↦ if hk : k < T + 1 then unpackState z ⟨k, hk⟩ else 0)
      (combineControl t uPast
        (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0))) :
    let p := stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z
    fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p =
      -fderiv ℝ (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R)) z p p ∧
    fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p ≤ 0 ∧
    (fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z ≠ 0 →
      fderiv ℝ (trajObjective T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R) z p < 0) := by
  have hf_cd : ∀ j < T, ContDiffAt ℝ 2 (fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      ((if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0),
       (combineControl t uPast
         (fun i ↦ if hi : i - t < T - t then unpackControl z ⟨i - t, hi⟩ else 0) j)) := by
    intro j hj
    exact (contDiff_of_affine (g := fun q : (Fin nx → ℝ) × (Fin nu → ℝ) ↦ f j q.1 q.2)
      (fun q₁ q₂ a b hab ↦ hf_aff j hj q₁.1 q₂.1 q₁.2 q₂.2 a b hab)).contDiffAt
  have hh_cd : ∀ j ∈ Finset.Icc 1 t, ContDiffAt ℝ 2 (h j)
      (if hk : j < T + 1 then unpackState z ⟨j, hk⟩ else 0) := fun j hj ↦
    (contDiff_of_affine (hh_aff j hj)).contDiffAt
  have hnewt := stagewiseNewtonStep_fderiv_hessian_eq ht μ f h ℓ ℓT xHat0 uPast yMeas
    P hP Q hQ R hR z hf_cd hh_cd hℓ_cd hℓT_cd hns
  exact fderiv_trajObjective_newtonStep_cooperative T t hμ f h ℓ ℓT xHat0 uPast yMeas
    P hP.inv hPpsd Q (fun j hj ↦ (hQ j hj).inv) hQpsd R (fun j hj ↦ (hR j hj).inv) hRpsd
    hℓ_conv hℓT_conv hf_aff hh_aff z (stagewiseNewtonStep T t μ f h ℓ ℓT xHat0 uPast yMeas P Q R z)
    hℓ_cd hℓT_cd hnewt

end CooperativeCase

end Papers.arxiv_2206_11341
