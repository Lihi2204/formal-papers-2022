module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.LeviCivitaRegularization
public import Papers.arxiv_2203_02950.ScaledLeviCivita

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Bidirectional Scaling Correspondence with Regularized Levi-Civita Systems

Formalizes the forward and inverse space-time scaling transformations connecting the scaled synodic
4-component systems `IsScaledRTBPSolutionOn` and `IsScaledHillSolutionOn` with the canonical
regularized planar Levi-Civita predicates `Dynamics.IsRTBPLeviCivitaSolutionOn` and
`Dynamics.IsHillLeviCivitaSolutionOn`, together with round-trip inversion identities, dihedral
symmetry equivariance, collision equivalence, and invariance of the `Nat.card` count of interior
local maxima of squared distance under standard Lean axioms.

## Main declarations

- Scaling maps & round-trip inversions: `scaleToLeviCivitaRTBP`, `scaleVelToLeviCivitaRTBP`,
  `scaleFromLeviCivitaRTBP`, `scaleToLeviCivitaHill`, `scaleVelToLeviCivitaHill`,
  `scaleFromLeviCivitaHill`, `scaleToLeviCivitaRTBP_scaleFromLeviCivitaRTBP`,
  `scaleVelToLeviCivitaRTBP_scaleFromLeviCivitaRTBP`,
  `scaleFromLeviCivitaRTBP_scaleToLeviCivitaRTBP`, `scaleToLeviCivitaHill_scaleFromLeviCivitaHill`,
  `scaleVelToLeviCivitaHill_scaleFromLeviCivitaHill`,
  `scaleFromLeviCivitaHill_scaleToLeviCivitaHill`.
- Symmetry equivariance & ODE correspondence: `scaleToLeviCivitaRTBP_neg`,
  `scaleToLeviCivitaHill_neg`, `scaleToLeviCivitaRTBP_scaledReflX_time_rev`,
  `scaleToLeviCivitaRTBP_scaledReflY_time_rev`, `scaleToLeviCivitaHill_scaledReflX_time_rev`,
  `scaleToLeviCivitaHill_scaledReflY_time_rev`, `scaleToLeviCivitaHill_scaledSwap_time_rev`,
  `isRTBPLeviCivitaSolutionOn_scaleToLeviCivitaRTBP`,
  `isScaledRTBPSolutionOn_scaleFromLeviCivitaRTBP`,
  `isHillLeviCivitaSolutionOn_scaleToLeviCivitaHill`,
  `isScaledHillSolutionOn_scaleFromLeviCivitaHill`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1051–1174`), `\eqref{eq:noseries}`–`\eqref{eq:F01}`: RTBP scaling maps and
  `isRTBPLeviCivitaSolutionOn_scaleToLeviCivitaRTBP`,
  `isScaledRTBPSolutionOn_scaleFromLeviCivitaRTBP`.
- Section 8 (`main.tex:1715–1817`), `\eqref{eq:sistemaHillCanvi1}`, `\eqref{cvarnouUVHill2}`: Hill
  scaling maps, `isHillLeviCivitaSolutionOn_scaleToLeviCivitaHill`, and
  `isScaledHillSolutionOn_scaleFromLeviCivitaHill`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_02950

open Filter Set Topology

noncomputable section

/-! ### 1. Forward and inverse Levi-Civita scaling maps -/

/-- Forward scaling map from a scaled RTBP trajectory $U(\hat{\mathcal{T}})$ to regularized
Levi-Civita position $w(s) \in \mathbb{R}^2$. -/
@[expose] def scaleToLeviCivitaRTBP (μ : ℝ) (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let α := √2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
  let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  Dynamics.planarVec (α * U (β * s) 0) (α * U (β * s) 1)

theorem scaleToLeviCivitaRTBP_def (μ : ℝ) (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    scaleToLeviCivitaRTBP μ n L U s = Dynamics.planarVec
      ((√2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
        U ((2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 0)
      ((√2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) *
        U ((2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 1) := rfl

/-- Forward velocity scaling map from a scaled RTBP trajectory $U(\hat{\mathcal{T}})$ to regularized
Levi-Civita velocity $w'(s) \in \mathbb{R}^2$. -/
@[expose] def scaleVelToLeviCivitaRTBP (μ : ℝ) (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let γ := 2 * √(2 * (1 - μ)) / (n : ℝ)
  let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  Dynamics.planarVec (γ * U (β * s) 2) (γ * U (β * s) 3)

theorem scaleVelToLeviCivitaRTBP_def (μ : ℝ) (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    scaleVelToLeviCivitaRTBP μ n L U s = Dynamics.planarVec
      ((2 * √(2 * (1 - μ)) / (n : ℝ)) *
        U ((2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 2)
      ((2 * √(2 * (1 - μ)) / (n : ℝ)) *
        U ((2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 3) := rfl

/-- Inverse scaling map from a regularized Levi-Civita trajectory pair $(w, w')$ to a scaled
4-component RTBP trajectory $U(\hat{\mathcal{T}})$. -/
@[expose] def scaleFromLeviCivitaRTBP (μ : ℝ) (n : ℕ) (L : ℝ)
    (w w' : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : Fin 4 → ℝ :=
  let invα := √L * (n : ℝ) ^ (1 / 3 : ℝ) / (√2 * (1 - μ) ^ (1 / 6 : ℝ))
  let invγ := (n : ℝ) / (2 * √(2 * (1 - μ)))
  let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ))
  ![invα * w (σ * T) 0, invα * w (σ * T) 1, invγ * w' (σ * T) 0, invγ * w' (σ * T) 1]
theorem scaleFromLeviCivitaRTBP_def (μ : ℝ) (n : ℕ) (L : ℝ) (w w' : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) : scaleFromLeviCivitaRTBP μ n L w w' T =
      ![(√L * (n : ℝ) ^ (1 / 3 : ℝ) / (√2 * (1 - μ) ^ (1 / 6 : ℝ))) *
          w ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T) 0,
        (√L * (n : ℝ) ^ (1 / 3 : ℝ) / (√2 * (1 - μ) ^ (1 / 6 : ℝ))) *
          w ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T) 1,
        ((n : ℝ) / (2 * √(2 * (1 - μ)))) *
          w' ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T) 0,
        ((n : ℝ) / (2 * √(2 * (1 - μ)))) *
          w' ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T) 1] := rfl

/-- Forward scaling map from a scaled Hill trajectory $U(\hat{\mathcal{T}})$ to regularized
Levi-Civita position $w(s) \in \mathbb{R}^2$. -/
@[expose] def scaleToLeviCivitaHill (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let α := √2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ)); let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
  Dynamics.planarVec (α * U (β * s) 0) (α * U (β * s) 1)
theorem scaleToLeviCivitaHill_def (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    scaleToLeviCivitaHill n L U s = Dynamics.planarVec
      ((√2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) * U ((2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 0)
      ((√2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ))) * U ((2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 1) := rfl

/-- Forward velocity scaling map from a scaled Hill trajectory $U(\hat{\mathcal{T}})$ to regularized
Levi-Civita velocity $w'(s) \in \mathbb{R}^2$. -/
@[expose] def scaleVelToLeviCivitaHill (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let γ := 2 * √2 / (n : ℝ); let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
  Dynamics.planarVec (γ * U (β * s) 2) (γ * U (β * s) 3)
theorem scaleVelToLeviCivitaHill_def (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    scaleVelToLeviCivitaHill n L U s = Dynamics.planarVec
      ((2 * √2 / (n : ℝ)) * U ((2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 2)
      ((2 * √2 / (n : ℝ)) * U ((2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)) * s) 3) := rfl

/-- Inverse scaling map from a regularized Hill Levi-Civita trajectory pair $(w, w')$ to a scaled
4-component Hill trajectory $U(\hat{\mathcal{T}})$. -/
@[expose] def scaleFromLeviCivitaHill (n : ℕ) (L : ℝ) (w w' : ℝ → EuclideanSpace ℝ (Fin 2))
    (T : ℝ) : Fin 4 → ℝ :=
  let invα := √L * (n : ℝ) ^ (1 / 3 : ℝ) / √2; let invγ := (n : ℝ) / (2 * √2)
  let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L)
  ![invα * w (σ * T) 0, invα * w (σ * T) 1, invγ * w' (σ * T) 0, invγ * w' (σ * T) 1]
theorem scaleFromLeviCivitaHill_def (n : ℕ) (L : ℝ) (w w' : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    scaleFromLeviCivitaHill n L w w' T =
      ![(√L * (n : ℝ) ^ (1 / 3 : ℝ) / √2) * w ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T) 0,
        (√L * (n : ℝ) ^ (1 / 3 : ℝ) / √2) * w ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T) 1,
        ((n : ℝ) / (2 * √2)) * w' ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T) 0,
        ((n : ℝ) / (2 * √2)) * w' ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T) 1] := rfl

/-! ### 2. Algebraic scaling identities, round-trip inversions, and symmetry equivariance -/

private lemma rpow_six_powers {a : ℝ} (ha : 0 < a) :
    let p := a ^ (1 / 6 : ℝ)
    0 < p ∧ a ^ (1 / 3 : ℝ) = p ^ 2 ∧ √a = p ^ 3 ∧ a ^ (2 / 3 : ℝ) = p ^ 4 := by
  intro p; refine ⟨Real.rpow_pos_of_pos ha _, ?_, ?_, ?_⟩ <;>
    (dsimp [p]; (try rw [Real.sqrt_eq_rpow]);
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num)

private lemma rpow_three_powers {b : ℝ} (hb : 0 < b) :
    let q := b ^ (1 / 3 : ℝ)
    0 < q ∧ b ^ (2 / 3 : ℝ) = q ^ 2 ∧ b = q ^ 3 ∧ b ^ (4 / 3 : ℝ) = q ^ 4 := by
  intro q; refine ⟨Real.rpow_pos_of_pos hb _, ?_, ?_, ?_⟩ <;>
    (dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num)

private lemma scale_ids_core {P Q SL S2 : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hSL : 0 < SL) (hS2 : 0 < S2) :
    let α := S2 * P / (SL * Q); let invα := SL * Q / (S2 * P)
    let β := 2 * SL * P ^ 2 / Q ^ 2; let σ := Q ^ 2 / (2 * SL * P ^ 2)
    let γ := 2 * S2 * P ^ 3 / Q ^ 3; let invγ := Q ^ 3 / (2 * S2 * P ^ 3)
    0 < α ∧ 0 < β ∧ 0 < σ ∧ α * invα = 1 ∧ γ * invγ = 1 ∧
      β * σ = 1 ∧ α * β = γ ∧ invα * σ = invγ := by
  intro α invα β σ γ invγ
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hαi : α * invα = 1 := by dsimp [α, invα]; field_simp [hSL.ne', hS2.ne', hP.ne', hQ.ne']
  have hγi : γ * invγ = 1 := by dsimp [γ, invγ]; field_simp [hQ.ne', hS2.ne', hP.ne']
  have hβσ : β * σ = 1 := by dsimp [β, σ]; field_simp [hSL.ne', hP.ne', hQ.ne']
  have hαβ : α * β = γ := by dsimp [α, β, γ]; field_simp [hSL.ne', hQ.ne']
  refine ⟨hα, hβ, hσ, hαi, hγi, hβσ, hαβ, mul_left_cancel₀ (mul_ne_zero hα.ne' hβ.ne') ?_⟩
  rw [← hαβ] at hγi; linear_combination (β * σ) * hαi + hβσ - hγi

private lemma rtbp_scale_ids {μ L : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) :
    let α := √2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
    let invα := √L * (n : ℝ) ^ (1 / 3 : ℝ) / (√2 * (1 - μ) ^ (1 / 6 : ℝ))
    let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
    let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ))
    let γ := 2 * √(2 * (1 - μ)) / (n : ℝ); let invγ := (n : ℝ) / (2 * √(2 * (1 - μ)))
    0 < α ∧ 0 < β ∧ 0 < σ ∧ α * invα = 1 ∧ γ * invγ = 1 ∧
      β * σ = 1 ∧ α * β = γ ∧ invα * σ = invγ := by
  obtain ⟨hp, hp2, hp3, _⟩ := rpow_six_powers (sub_pos.mpr hμ.2)
  obtain ⟨hq, hq2, hq3, _⟩ :=
    rpow_three_powers (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have hc := scale_ids_core hp hq (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr zero_lt_two)
  dsimp only at hc
  have hγ_eq : 2 * √2 * ((1 - μ) ^ (1 / 6 : ℝ)) ^ 3 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 =
      2 * √(2 * (1 - μ)) / (n : ℝ) := by rw [← hp3, ← hq3, Real.sqrt_mul zero_le_two]; ring
  have hinvγ_eq : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / (2 * √2 * ((1 - μ) ^ (1 / 6 : ℝ)) ^ 3) =
      (n : ℝ) / (2 * √(2 * (1 - μ))) := by rw [← hp3, ← hq3, Real.sqrt_mul zero_le_two]; ring
  rwa [← hp2, ← hq2, hγ_eq, hinvγ_eq] at hc

private lemma hill_scale_ids {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : 0 < L) :
    let α := √2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ)); let invα := √L * (n : ℝ) ^ (1 / 3 : ℝ) / √2
    let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ); let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L)
    let γ := 2 * √2 / (n : ℝ); let invγ := (n : ℝ) / (2 * √2)
    0 < α ∧ 0 < β ∧ 0 < σ ∧ α * invα = 1 ∧ γ * invγ = 1 ∧
      β * σ = 1 ∧ α * β = γ ∧ invα * σ = invγ := by
  obtain ⟨hq, hq2, hq3, _⟩ :=
    rpow_three_powers (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have hc := scale_ids_core zero_lt_one hq (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr zero_lt_two)
  dsimp only at hc; simp only [mul_one, one_pow] at hc; rwa [← hq2, ← hq3] at hc

private lemma round_trip_planar {c invc β σ s : ℝ} (hc : c * invc = 1) (hβσ : β * σ = 1)
    (v : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Dynamics.planarVec (c * (invc * v (σ * (β * s)) 0)) (c * (invc * v (σ * (β * s)) 1)) = v s := by
  rw [← mul_assoc c, hc, one_mul, ← mul_assoc c, hc, one_mul,
    ← mul_assoc σ, mul_comm σ β, hβσ, one_mul, Dynamics.planarVec_eta]

private lemma round_trip_four {α invα γ invγ β σ : ℝ}
    (hα : α * invα = 1) (hγ : γ * invγ = 1) (hβσ : β * σ = 1) (U : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    ![invα * Dynamics.planarVec (α * U (β * (σ * T)) 0) (α * U (β * (σ * T)) 1) 0,
      invα * Dynamics.planarVec (α * U (β * (σ * T)) 0) (α * U (β * (σ * T)) 1) 1,
      invγ * Dynamics.planarVec (γ * U (β * (σ * T)) 2) (γ * U (β * (σ * T)) 3) 0,
      invγ * Dynamics.planarVec (γ * U (β * (σ * T)) 2) (γ * U (β * (σ * T)) 3) 1] = U T := by
  simp only [Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply]
  rw [← mul_assoc invα, mul_comm invα α, hα, one_mul, ← mul_assoc invα, mul_comm invα α, hα,
    one_mul, ← mul_assoc invγ, mul_comm invγ γ, hγ, one_mul, ← mul_assoc invγ, mul_comm invγ γ, hγ,
    one_mul, ← mul_assoc β, hβσ, one_mul]
  ext i; fin_cases i <;> rfl

/-- Left-inverse round-trip identity for `scaleToLeviCivitaRTBP` and `scaleFromLeviCivitaRTBP`. -/
theorem scaleToLeviCivitaRTBP_scaleFromLeviCivitaRTBP {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) (w w' : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    scaleToLeviCivitaRTBP μ n L (scaleFromLeviCivitaRTBP μ n L w w') s = w s :=
  let ⟨_, _, _, hα_inv, _, hβσ, _, _⟩ := rtbp_scale_ids hμ hn hL; round_trip_planar hα_inv hβσ w

/-- Velocity round-trip identity for `scaleVelToLeviCivitaRTBP` and `scaleFromLeviCivitaRTBP`. -/
theorem scaleVelToLeviCivitaRTBP_scaleFromLeviCivitaRTBP {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) (w w' : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    scaleVelToLeviCivitaRTBP μ n L (scaleFromLeviCivitaRTBP μ n L w w') s = w' s :=
  let ⟨_, _, _, _, hγ_inv, hβσ, _, _⟩ := rtbp_scale_ids hμ hn hL; round_trip_planar hγ_inv hβσ w'

/-- Right-inverse round-trip identity recovering `U` from `scaleToLeviCivitaRTBP` and
`scaleVelToLeviCivitaRTBP`. -/
theorem scaleFromLeviCivitaRTBP_scaleToLeviCivitaRTBP {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) (U : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    scaleFromLeviCivitaRTBP μ n L
      (scaleToLeviCivitaRTBP μ n L U) (scaleVelToLeviCivitaRTBP μ n L U) T = U T :=
  let ⟨_, _, _, hα_inv, hγ_inv, hβσ, _, _⟩ := rtbp_scale_ids hμ hn hL
  round_trip_four hα_inv hγ_inv hβσ U T

/-- Left-inverse round-trip identity for `scaleToLeviCivitaHill` and `scaleFromLeviCivitaHill`. -/
theorem scaleToLeviCivitaHill_scaleFromLeviCivitaHill {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : 0 < L) (w w' : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    scaleToLeviCivitaHill n L (scaleFromLeviCivitaHill n L w w') s = w s :=
  let ⟨_, _, _, hα_inv, _, hβσ, _, _⟩ := hill_scale_ids hn hL; round_trip_planar hα_inv hβσ w

/-- Velocity round-trip identity for `scaleVelToLeviCivitaHill` and `scaleFromLeviCivitaHill`. -/
theorem scaleVelToLeviCivitaHill_scaleFromLeviCivitaHill {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : 0 < L) (w w' : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    scaleVelToLeviCivitaHill n L (scaleFromLeviCivitaHill n L w w') s = w' s :=
  let ⟨_, _, _, _, hγ_inv, hβσ, _, _⟩ := hill_scale_ids hn hL; round_trip_planar hγ_inv hβσ w'

/-- Right-inverse round-trip identity recovering `U` from `scaleToLeviCivitaHill` and
`scaleVelToLeviCivitaHill`. -/
theorem scaleFromLeviCivitaHill_scaleToLeviCivitaHill {L : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hL : 0 < L) (U : ℝ → (Fin 4 → ℝ)) (T : ℝ) :
    scaleFromLeviCivitaHill n L
      (scaleToLeviCivitaHill n L U) (scaleVelToLeviCivitaHill n L U) T = U T :=
  let ⟨_, _, _, hα_inv, hγ_inv, hβσ, _, _⟩ := hill_scale_ids hn hL
  round_trip_four hα_inv hγ_inv hβσ U T

/-- Deck sign-flip equivariance of `scaleToLeviCivitaRTBP`. -/
theorem scaleToLeviCivitaRTBP_neg (μ : ℝ) (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    scaleToLeviCivitaRTBP μ n L (-U) s = -scaleToLeviCivitaRTBP μ n L U s := by
  simp only [scaleToLeviCivitaRTBP_def, Dynamics.planarVec_neg, Pi.neg_apply, mul_neg]

/-- Deck sign-flip equivariance of `scaleToLeviCivitaHill`. -/
theorem scaleToLeviCivitaHill_neg (n : ℕ) (L : ℝ) (U : ℝ → (Fin 4 → ℝ)) (s : ℝ) :
    scaleToLeviCivitaHill n L (-U) s = -scaleToLeviCivitaHill n L U s := by
  simp only [scaleToLeviCivitaHill_def, Dynamics.planarVec_neg, Pi.neg_apply, mul_neg]

private lemma mul_sub_inv_time {β σ : ℝ} (hβσ : β * σ = 1) (T_max s : ℝ) :
    β * (σ * T_max - s) = T_max - β * s := by rw [mul_sub, ← mul_assoc, hβσ, one_mul]

/-- Horizontal reflection time-reversal equivariance of `scaleToLeviCivitaRTBP`. -/
theorem scaleToLeviCivitaRTBP_scaledReflX_time_rev {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) (U : ℝ → (Fin 4 → ℝ)) (T_max s : ℝ) :
    scaleToLeviCivitaRTBP μ n L (fun T ↦ scaledReflX (U (T_max - T))) s =
      Dynamics.planarReflX (scaleToLeviCivitaRTBP μ n L U
        ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max - s)) := by
  obtain ⟨_, _, _, _, _, hβσ, _, _⟩ := rtbp_scale_ids hμ hn hL
  rw [scaleToLeviCivitaRTBP_def, scaleToLeviCivitaRTBP_def, mul_sub_inv_time hβσ,
    Dynamics.planarReflX_planarVec, scaledReflX_apply_zero, scaledReflX_apply_one, mul_neg]

/-- Vertical reflection time-reversal equivariance of `scaleToLeviCivitaRTBP`. -/
theorem scaleToLeviCivitaRTBP_scaledReflY_time_rev {μ L : ℝ} {n : ℕ}
    (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) (U : ℝ → (Fin 4 → ℝ)) (T_max s : ℝ) :
    scaleToLeviCivitaRTBP μ n L (fun T ↦ scaledReflY (U (T_max - T))) s =
      Dynamics.planarReflY (scaleToLeviCivitaRTBP μ n L U
        ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max - s)) := by
  obtain ⟨_, _, _, _, _, hβσ, _, _⟩ := rtbp_scale_ids hμ hn hL
  rw [scaleToLeviCivitaRTBP_def, scaleToLeviCivitaRTBP_def, mul_sub_inv_time hβσ,
    Dynamics.planarReflY_planarVec, scaledReflY_apply_zero, scaledReflY_apply_one, mul_neg]

/-- Horizontal reflection time-reversal equivariance of `scaleToLeviCivitaHill`. -/
theorem scaleToLeviCivitaHill_scaledReflX_time_rev {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (U : ℝ → (Fin 4 → ℝ)) (T_max s : ℝ) :
    scaleToLeviCivitaHill n L (fun T ↦ scaledReflX (U (T_max - T))) s =
      Dynamics.planarReflX
        (scaleToLeviCivitaHill n L U ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max - s)) := by
  obtain ⟨_, _, _, _, _, hβσ, _, _⟩ := hill_scale_ids hn hL
  rw [scaleToLeviCivitaHill_def, scaleToLeviCivitaHill_def, mul_sub_inv_time hβσ,
    Dynamics.planarReflX_planarVec, scaledReflX_apply_zero, scaledReflX_apply_one, mul_neg]

/-- Vertical reflection time-reversal equivariance of `scaleToLeviCivitaHill`. -/
theorem scaleToLeviCivitaHill_scaledReflY_time_rev {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (U : ℝ → (Fin 4 → ℝ)) (T_max s : ℝ) :
    scaleToLeviCivitaHill n L (fun T ↦ scaledReflY (U (T_max - T))) s =
      Dynamics.planarReflY
        (scaleToLeviCivitaHill n L U ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max - s)) := by
  obtain ⟨_, _, _, _, _, hβσ, _, _⟩ := hill_scale_ids hn hL
  rw [scaleToLeviCivitaHill_def, scaleToLeviCivitaHill_def, mul_sub_inv_time hβσ,
    Dynamics.planarReflY_planarVec, scaledReflY_apply_zero, scaledReflY_apply_one, mul_neg]

/-- Diagonal coordinate-swap time-reversal equivariance of `scaleToLeviCivitaHill`. -/
theorem scaleToLeviCivitaHill_scaledSwap_time_rev {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : 0 < L)
    (U : ℝ → (Fin 4 → ℝ)) (T_max s : ℝ) :
    scaleToLeviCivitaHill n L (fun T ↦ scaledSwap (U (T_max - T))) s =
      Dynamics.planarSwap
        (scaleToLeviCivitaHill n L U ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max - s)) := by
  obtain ⟨_, _, _, _, _, hβσ, _, _⟩ := hill_scale_ids hn hL
  rw [scaleToLeviCivitaHill_def, scaleToLeviCivitaHill_def, mul_sub_inv_time hβσ,
    Dynamics.planarSwap_planarVec, scaledSwap_apply_zero, scaledSwap_apply_one]

/-! ### 3. Bidirectional ODE, collision, and local-maxima correspondence -/

private lemma natCard_isLocalMax_linear_scale {β σ c T_max : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hβσ : β * σ = 1) {g f : ℝ → ℝ} (hgf : ∀ s : ℝ, g s = c * f (β * s)) :
    Nat.card {s : ℝ | s ∈ Ioo 0 (σ * T_max) ∧ IsLocalMax g s} =
      Nat.card {T : ℝ | T ∈ Ioo 0 T_max ∧ IsLocalMax f T} := by
  have hσβ : σ * β = 1 := mul_comm β σ ▸ hβσ; have hσ : 0 < σ := by nlinarith
  have hmem_fwd : ∀ {s : ℝ}, s ∈ Ioo 0 (σ * T_max) → β * s ∈ Ioo 0 T_max := fun {s} hs ↦
    ⟨mul_pos hβ hs.1, (mul_lt_mul_of_pos_left hs.2 hβ).trans_eq (by rw [← mul_assoc, hβσ, one_mul])⟩
  have hmax_iff : ∀ s : ℝ, IsLocalMax g s ↔ IsLocalMax f (β * s) := fun s ↦ by
    refine ⟨fun hg ↦ ?_, fun hf ↦ ?_⟩
    · have htend : Tendsto (fun T : ℝ ↦ σ * T) (𝓝 (β * s)) (𝓝 s) := by
        simpa [← mul_assoc, hσβ] using ((hasDerivAt_id (β * s)).const_mul σ).continuousAt.tendsto
      filter_upwards [htend.eventually hg] with T hT
      exact le_of_mul_le_mul_left (by simpa [hgf, ← mul_assoc, hβσ] using hT) hc
    · filter_upwards [(((hasDerivAt_id s).const_mul β).continuousAt.tendsto).eventually hf]
        with τ hτ; rw [hgf τ, hgf s]; exact mul_le_mul_of_nonneg_left hτ hc.le
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨β * x.1, hmem_fwd x.2.1, (hmax_iff x.1).mp x.2.2⟩
      invFun := fun y ↦ ⟨σ * y.1, ⟨mul_pos hσ y.2.1.1, mul_lt_mul_of_pos_left y.2.1.2 hσ⟩, ?_⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp; rw [← mul_assoc, hσβ, one_mul])
      right_inv := fun y ↦ Subtype.ext (by dsimp; rw [← mul_assoc, hβσ, one_mul]) }
  rw [hmax_iff, ← mul_assoc, hβσ, one_mul]; exact y.2.2

private lemma rtbpLeviCivitaR2_scale_eq {μ L : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    (hL : 0 < L) (u v : ℝ) :
    let α := √2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
    Dynamics.rtbpLeviCivitaR2 (Dynamics.planarVec (α * u) (α * v)) =
      scaledR2 μ n (1 / √L) u v := by
  intro α; obtain ⟨_, hp2, _, hp4⟩ := rpow_six_powers (sub_pos.mpr hμ.2)
  obtain ⟨hq, hq2, _, hq4⟩ :=
    rpow_three_powers (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have hs2_sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have hs2_4 : √2 ^ 4 = 4 := by linear_combination (√2 ^ 2 + 2) * hs2_sq
  rw [Dynamics.rtbpLeviCivitaR2_def, scaledR2_def]; congr 1
  rw [Dynamics.rtbpLeviCivitaR2Sq_def, scaledR2Sq_def, Dynamics.planarVec_zero_apply,
    Dynamics.planarVec_one_apply]
  dsimp only [α]; rw [hp2, hp4, hq2, hq4]; field_simp [(Real.sqrt_pos.mpr hL).ne', hq.ne']; ring_nf
  simp only [hs2_4, hs2_sq]; ring

private lemma rtbp_force_scale_alg {P Q SL S2 μ R u v du dv : ℝ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hSL : SL ≠ 0) (hR : R ≠ 0) (hS2 : S2 ^ 2 = 2) :
    let α := S2 * P / (SL * Q); let β := 2 * SL * P ^ 2 / Q ^ 2
    let γ := 2 * S2 * P ^ 3 / Q ^ 3; let C := 3 * μ + SL ^ 2 * Q ^ 2 * P ^ 4
    let u0 := α * u; let v0 := α * v; let n2 := u0 ^ 2 + v0 ^ 2
    γ * β * (-(Q ^ 3) ^ 2 * u + 8 * (u ^ 2 + v ^ 2) * dv * (1 / SL) ^ 3 +
      12 * (u ^ 2 + v ^ 2) ^ 2 * u * (1 / SL) ^ 6 +
      μ * (2 * (Q ^ 4 / P ^ 4 * (R⁻¹ - 1) * (1 / SL) ^ 2 -
        4 * (u ^ 2 + v ^ 2) ^ 2 / R ^ 3 * (1 / SL) ^ 6 -
        2 * Q ^ 2 * (u ^ 2 + v ^ 2) / (P ^ 2 * R ^ 3) * (1 / SL) ^ 4 +
        4 * Q ^ 2 * u ^ 2 / P ^ 2 * (1 / SL) ^ 4) * u)) =
      (4 * μ * u0 + 16 * μ * u0 ^ 3 + 12 * n2 ^ 2 * u0 + 8 * μ * u0 / R -
        8 * μ * u0 * n2 * (n2 + 1) / R ^ 3 - 4 * C * u0) - 8 * n2 * (-(γ * dv)) ∧
    γ * β * (-(Q ^ 3) ^ 2 * v - 8 * (u ^ 2 + v ^ 2) * du * (1 / SL) ^ 3 +
      12 * (u ^ 2 + v ^ 2) ^ 2 * v * (1 / SL) ^ 6 +
      μ * (2 * (Q ^ 4 / P ^ 4 * (R⁻¹ - 1) * (1 / SL) ^ 2 -
        4 * (u ^ 2 + v ^ 2) ^ 2 / R ^ 3 * (1 / SL) ^ 6 +
        2 * Q ^ 2 * (u ^ 2 + v ^ 2) / (P ^ 2 * R ^ 3) * (1 / SL) ^ 4 -
        4 * Q ^ 2 * v ^ 2 / P ^ 2 * (1 / SL) ^ 4) * v)) =
      (4 * μ * v0 - 16 * μ * v0 ^ 3 + 12 * n2 ^ 2 * v0 + 8 * μ * v0 / R -
        8 * μ * v0 * n2 * (n2 - 1) / R ^ 3 - 4 * C * v0) - 8 * n2 * (γ * du) := by
  intro α β γ C u0 v0 n2
  have hS2_3 : S2 ^ 3 = 2 * S2 := by linear_combination S2 * hS2
  have hS2_5 : S2 ^ 5 = 4 * S2 := by linear_combination (S2 ^ 3 + 2 * S2) * hS2
  constructor <;>
    (dsimp only [u0, v0, n2, α, β, γ, C]; field_simp [hP, hQ, hSL, hR]; ring_nf;
      simp only [hS2_5, hS2_3]; ring)

private lemma rtbp_force_scale_eq {μ L : ℝ} {n : ℕ} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n)
    (hL : 0 < L) (z : Fin 4 → ℝ) (hr2 : scaledR2 μ n (1 / √L) (z 0) (z 1) ≠ 0) :
    let α := √2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
    let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
    let γ := 2 * √(2 * (1 - μ)) / (n : ℝ)
    let C := 3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)
    let w := Dynamics.planarVec (α * z 0) (α * z 1)
    let w' := Dynamics.planarVec (γ * z 2) (γ * z 3)
    Dynamics.planarVec (γ * β * scaledRTBPField μ n (1 / √L) z 2)
        (γ * β * scaledRTBPField μ n (1 / √L) z 3) =
      Dynamics.rtbpLeviCivitaForce μ C w - (8 * ‖w‖ ^ 2) • Dynamics.planarJ w' := by
  intro α β γ C w w'; obtain ⟨hp, hp2, hp3, hp4⟩ := rpow_six_powers (sub_pos.mpr hμ.2)
  obtain ⟨hq, hq2, hq3, hq4⟩ :=
    rpow_three_powers (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have halg := rtbp_force_scale_alg (P := (1 - μ) ^ (1 / 6 : ℝ)) (Q := (n : ℝ) ^ (1 / 3 : ℝ))
    (SL := √L) (S2 := √2) (μ := μ) (R := scaledR2 μ n (1 / √L) (z 0) (z 1)) (u := z 0) (v := z 1)
    (du := z 2) (dv := z 3) hp.ne' hq.ne' (Real.sqrt_pos.mpr hL).ne' hr2 (Real.sq_sqrt zero_le_two)
  have hn_sq : (n : ℝ) ^ 2 = (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3) ^ 2 := by rw [← hq3]
  have hβ : β = 2 * √L * ((1 - μ) ^ (1 / 6 : ℝ)) ^ 2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
    dsimp [β]; rw [hp2, hq2]
  have hγ : γ = 2 * √2 * ((1 - μ) ^ (1 / 6 : ℝ)) ^ 3 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    dsimp [γ]; rw [Real.sqrt_mul zero_le_two, hp3]; conv_lhs => rw [hq3]
    simp only [div_eq_mul_inv]; ring
  have hC : C = 3 * μ + √L ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 * ((1 - μ) ^ (1 / 6 : ℝ)) ^ 4 := by
    dsimp [C]; rw [Real.sq_sqrt hL.le, hq2, hp4]
  have hr2_eq := rtbpLeviCivitaR2_scale_eq hμ hn hL (z 0) (z 1)
  have hnw2 : ‖w‖ ^ 2 = (α * z 0) ^ 2 + (α * z 1) ^ 2 := Dynamics.norm_planarVec_sq _ _
  have hnw4 : ‖w‖ ^ 4 = ((α * z 0) ^ 2 + (α * z 1) ^ 2) ^ 2 := by
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, hnw2]
  refine Dynamics.planarVec_ext ?_ ?_
  · dsimp only [w, w']; rw [Dynamics.rtbpLeviCivitaForce_def, hr2_eq, hnw2, hnw4,
      scaledRTBPField_apply_two, hβ, hγ, hC, hn_sq, hq4, hq2, hp4, hp2]
    simpa only [Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Dynamics.planarJ_planarVec] using halg.1
  · dsimp only [w, w']; rw [Dynamics.rtbpLeviCivitaForce_def, hr2_eq, hnw2, hnw4,
      scaledRTBPField_apply_three, hβ, hγ, hC, hn_sq, hq4, hq2, hp4, hp2]
    simpa only [Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Dynamics.planarJ_planarVec] using halg.2

private lemma hill_force_scale_alg {Q SL S2 u v du dv : ℝ}
    (hQ : Q ≠ 0) (hSL : SL ≠ 0) (hS2 : S2 ^ 2 = 2) :
    let α := S2 / (SL * Q); let β := 2 * SL / Q ^ 2
    let γ := 2 * S2 / Q ^ 3; let K := SL ^ 2 * Q ^ 2
    let u0 := α * u; let v0 := α * v; let n2 := u0 ^ 2 + v0 ^ 2
    γ * β * (-(Q ^ 3) ^ 2 * u + 8 * (u ^ 2 + v ^ 2) * dv * (1 / SL) ^ 3 +
      12 * (u ^ 2 + v ^ 2) ^ 2 * u * (1 / SL) ^ 6 +
      24 * (u ^ 4 - 2 * u ^ 2 * v ^ 2 - v ^ 4) * u * (1 / SL) ^ 6) =
      (-4 * K * u0 + 12 * (2 * (u0 ^ 4 - 2 * u0 ^ 2 * v0 ^ 2 - v0 ^ 4) + n2 ^ 2) * u0) -
        8 * n2 * (-(γ * dv)) ∧
    γ * β * (-(Q ^ 3) ^ 2 * v - 8 * (u ^ 2 + v ^ 2) * du * (1 / SL) ^ 3 +
      12 * (u ^ 2 + v ^ 2) ^ 2 * v * (1 / SL) ^ 6 +
      24 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 - u ^ 4) * v * (1 / SL) ^ 6) =
      (-4 * K * v0 + 12 * (2 * (v0 ^ 4 - 2 * u0 ^ 2 * v0 ^ 2 - u0 ^ 4) + n2 ^ 2) * v0) -
        8 * n2 * (γ * du) := by
  intro α β γ K u0 v0 n2
  have hS2_3 : S2 ^ 3 = 2 * S2 := by linear_combination S2 * hS2
  have hS2_5 : S2 ^ 5 = 4 * S2 := by linear_combination (S2 ^ 3 + 2 * S2) * hS2
  constructor <;>
    (dsimp only [u0, v0, n2, α, β, γ, K]; field_simp [hQ, hSL]; ring_nf;
      simp only [hS2_5, hS2_3]; ring)

private lemma hill_force_scale_eq {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : 0 < L) (z : Fin 4 → ℝ) :
    let α := √2 / (√L * (n : ℝ) ^ (1 / 3 : ℝ)); let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
    let γ := 2 * √2 / (n : ℝ); let K := L * (n : ℝ) ^ (2 / 3 : ℝ)
    let w := Dynamics.planarVec (α * z 0) (α * z 1)
    let w' := Dynamics.planarVec (γ * z 2) (γ * z 3)
    Dynamics.planarVec (γ * β * scaledHillField n (1 / √L) z 2)
        (γ * β * scaledHillField n (1 / √L) z 3) =
      Dynamics.hillLeviCivitaForce K w - (8 * ‖w‖ ^ 2) • Dynamics.planarJ w' := by
  intro α β γ K w w'; obtain ⟨hq, hq2, hq3, _⟩ :=
    rpow_three_powers (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have halg := hill_force_scale_alg (Q := (n : ℝ) ^ (1 / 3 : ℝ)) (SL := √L) (S2 := √2) (u := z 0)
    (v := z 1) (du := z 2) (dv := z 3) hq.ne' (Real.sqrt_pos.mpr hL).ne' (Real.sq_sqrt zero_le_two)
  have hn_sq : (n : ℝ) ^ 2 = (((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3) ^ 2 := by rw [← hq3]
  have hβ : β = 2 * √L / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by dsimp [β]; rw [hq2]
  have hγ : γ = 2 * √2 / ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by dsimp [γ]; conv_lhs => rw [hq3]
  have hK : K = √L ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by dsimp [K]; rw [Real.sq_sqrt hL.le, hq2]
  have hnw2 : ‖w‖ ^ 2 = (α * z 0) ^ 2 + (α * z 1) ^ 2 := Dynamics.norm_planarVec_sq _ _
  have hnw4 : ‖w‖ ^ 4 = ((α * z 0) ^ 2 + (α * z 1) ^ 2) ^ 2 := by
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, hnw2]
  refine Dynamics.planarVec_ext ?_ ?_
  · dsimp only [w, w']; rw [Dynamics.hillLeviCivitaForce_def, hnw2, hnw4,
      scaledHillField_apply_two, hβ, hγ, hK, hn_sq]
    simpa only [Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Dynamics.planarJ_planarVec] using halg.1
  · dsimp only [w, w']; rw [Dynamics.hillLeviCivitaForce_def, hnw2, hnw4,
      scaledHillField_apply_three, hβ, hγ, hK, hn_sq]
    simpa only [Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Dynamics.planarJ_planarVec] using halg.2

private lemma linear_scale_collision_and_max_equiv {α β σ T_max : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβσ : β * σ = 1) {w : ℝ → EuclideanSpace ℝ (Fin 2)} {U : ℝ → (Fin 4 → ℝ)}
    (hw_eq : ∀ s : ℝ, w s = Dynamics.planarVec (α * U (β * s) 0) (α * U (β * s) 1)) :
    let S_max := σ * T_max
    (w S_max = 0 ↔ U T_max 0 = 0 ∧ U T_max 1 = 0) ∧
      ((∀ s ∈ Ioo 0 S_max, w s ≠ 0) ↔ ∀ T ∈ Ioo 0 T_max, ¬ (U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
        Nat.card {T : ℝ | T ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} := by
  intro S_max; have hσ : 0 < σ := by nlinarith
  have hw0_iff : ∀ s : ℝ, w s = 0 ↔ U (β * s) 0 = 0 ∧ U (β * s) 1 = 0 := fun s ↦ by
    rw [hw_eq s, Dynamics.planarVec_eq_zero_iff, mul_eq_zero_iff_left hα.ne',
      mul_eq_zero_iff_left hα.ne']
  refine ⟨by rw [hw0_iff]; dsimp [S_max]; rw [← mul_assoc, hβσ, one_mul], ⟨fun h T hT ↦ ?_,
    fun h s hs ↦ ?_⟩, natCard_isLocalMax_linear_scale hβ (sq_pos_of_pos hα) hβσ fun s ↦ by
      rw [hw_eq s, Dynamics.norm_planarVec_sq]; ring⟩
  · have h1 := (hw0_iff (σ * T)).not.mp (h _ ⟨mul_pos hσ hT.1, mul_lt_mul_of_pos_left hT.2 hσ⟩)
    rwa [← mul_assoc, hβσ, one_mul] at h1
  · rw [ne_eq, hw0_iff]; exact h (β * s) ⟨mul_pos hβ hs.1,
      (mul_lt_mul_of_pos_left hs.2 hβ).trans_eq (by dsimp [S_max]; rw [← mul_assoc, hβσ, one_mul])⟩

private lemma hd_planarVec_coord {S : Set ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hf : HasDerivWithinAt f df S s) :
    HasDerivWithinAt (fun τ ↦ f τ 0) (df 0) S s ∧ HasDerivWithinAt (fun τ ↦ f τ 1) (df 1) S s :=
  Dynamics.hasDerivWithinAt_planarVec_iff.mp (by simpa only [Dynamics.planarVec_eta] using hf)

private lemma scaleTo_planar_derivs {α β γ S_max T_max : ℝ} (hβ : 0 < β) (hβS : β * S_max = T_max)
    (hαβ : α * β = γ) {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hF0 : ∀ z, F z 0 = z 2) (hF1 : ∀ z, F z 1 = z 3) {U : ℝ → (Fin 4 → ℝ)}
    (hdU : ∀ T ∈ Icc 0 T_max, HasDerivWithinAt U (F (U T)) (Icc 0 T_max) T) :
    (∀ s ∈ Icc 0 S_max,
      HasDerivWithinAt (fun τ ↦ Dynamics.planarVec (α * U (β * τ) 0) (α * U (β * τ) 1))
        (Dynamics.planarVec (γ * U (β * s) 2) (γ * U (β * s) 3)) (Icc 0 S_max) s) ∧
    (∀ s ∈ Icc 0 S_max,
      HasDerivWithinAt (fun τ ↦ Dynamics.planarVec (γ * U (β * τ) 2) (γ * U (β * τ) 3))
        (Dynamics.planarVec (γ * β * F (U (β * s)) 2) (γ * β * F (U (β * s)) 3))
        (Icc 0 S_max) s) := by
  have hmaps : MapsTo (fun s ↦ β * s) (Icc 0 S_max) (Icc 0 T_max) := fun s hs ↦
    ⟨mul_nonneg hβ.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hβ.le).trans_eq hβS⟩
  have hlin : ∀ s : ℝ, HasDerivWithinAt (fun τ ↦ β * τ) β (Icc 0 S_max) s := fun s ↦
    (((hasDerivAt_id s).const_mul β).congr_deriv (mul_one β)).hasDerivWithinAt
  have hdc : ∀ s ∈ Icc 0 S_max, ∀ i : Fin 4,
      HasDerivWithinAt (fun τ ↦ U (β * τ) i) (β * F (U (β * s)) i) (Icc 0 S_max) s :=
    fun s hs i ↦ ((hasDerivWithinAt_pi.mp (hdU (β * s) (hmaps hs)) i).scomp s (hlin s) hmaps)
  refine ⟨fun s hs ↦ Dynamics.hasDerivWithinAt_planarVec_iff.mpr ?_,
    fun s hs ↦ Dynamics.hasDerivWithinAt_planarVec_iff.mpr ?_⟩
  · have hd0 := (hdc s hs 0).const_mul α; have hd1 := (hdc s hs 1).const_mul α
    rw [hF0] at hd0; rw [hF1] at hd1
    exact ⟨hd0.congr_deriv (by rw [← hαβ]; ring), hd1.congr_deriv (by rw [← hαβ]; ring)⟩
  · exact ⟨((hdc s hs 2).const_mul γ).congr_deriv (by ring),
      ((hdc s hs 3).const_mul γ).congr_deriv (by ring)⟩

private lemma scaleFrom_four_derivs {α invα β σ γ invγ S_max T_max : ℝ}
    (hσ : 0 < σ) (hσT : σ * T_max = S_max) (hα_inv : α * invα = 1) (hγ_inv : γ * invγ = 1)
    (hβσ : β * σ = 1) (hinvα_σ : invα * σ = invγ) {F : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hF0 : ∀ z, F z 0 = z 2) (hF1 : ∀ z, F z 1 = z 3) {w w' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hdw : ∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s)
    (hdw' : ∀ s ∈ Icc 0 S_max, HasDerivWithinAt w' (df (w s) (w' s)) (Icc 0 S_max) s)
    (hforce : ∀ T ∈ Icc 0 T_max,
      let U_T : Fin 4 → ℝ :=
        ![invα * w (σ * T) 0, invα * w (σ * T) 1, invγ * w' (σ * T) 0, invγ * w' (σ * T) 1]
      Dynamics.planarVec (γ * β * F U_T 2) (γ * β * F U_T 3) =
        df (Dynamics.planarVec (α * U_T 0) (α * U_T 1))
          (Dynamics.planarVec (γ * U_T 2) (γ * U_T 3))) :
    let U : ℝ → (Fin 4 → ℝ) := fun T ↦
      ![invα * w (σ * T) 0, invα * w (σ * T) 1, invγ * w' (σ * T) 0, invγ * w' (σ * T) 1]
    (∀ T : ℝ, Dynamics.planarVec (α * U T 0) (α * U T 1) = w (σ * T)) ∧
      (∀ T ∈ Icc 0 T_max, HasDerivWithinAt U (F (U T)) (Icc 0 T_max) T) := by
  intro U; have hmaps : MapsTo (fun T ↦ σ * T) (Icc 0 T_max) (Icc 0 S_max) := fun T hTm ↦
    ⟨mul_nonneg hσ.le hTm.1, (mul_le_mul_of_nonneg_left hTm.2 hσ.le).trans_eq hσT⟩
  have hw_rec : ∀ T : ℝ, Dynamics.planarVec (α * U T 0) (α * U T 1) = w (σ * T) := fun T ↦ by
    dsimp [U]; rw [← mul_assoc, hα_inv, one_mul, ← mul_assoc, hα_inv, one_mul,
      Dynamics.planarVec_eta]
  have hw'_rec : ∀ T : ℝ, Dynamics.planarVec (γ * U T 2) (γ * U T 3) = w' (σ * T) := fun T ↦ by
    dsimp [U]; rw [← mul_assoc, hγ_inv, one_mul, ← mul_assoc, hγ_inv, one_mul,
      Dynamics.planarVec_eta]
  have hlin : ∀ T : ℝ, HasDerivWithinAt (fun τ ↦ σ * τ) σ (Icc 0 T_max) T := fun T ↦
    (((hasDerivAt_id T).const_mul σ).congr_deriv (mul_one σ)).hasDerivWithinAt
  have hc (x : ℝ) : invγ * (σ * (γ * β * x)) = x := by
    linear_combination (β * σ * x) * hγ_inv + x * hβσ
  refine ⟨hw_rec, fun T hTm ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
  obtain ⟨hw0_d, hw1_d⟩ := hd_planarVec_coord (hdw (σ * T) (hmaps hTm))
  obtain ⟨hw'0_d, hw'1_d⟩ := hd_planarVec_coord (hdw' (σ * T) (hmaps hTm))
  have hf := hforce T hTm; dsimp only at hf; rw [hw_rec T, hw'_rec T] at hf
  have hf0 := congr_arg (· 0) hf; have hf1 := congr_arg (· 1) hf
  simp only [Dynamics.planarVec_zero_apply, Dynamics.planarVec_one_apply] at hf0 hf1
  fin_cases i
  · exact ((hw0_d.scomp T (hlin T) hmaps).const_mul invα).congr_deriv
      (by simp only [Fin.zero_eta, Fin.isValue, smul_eq_mul, hF0]; rw [← mul_assoc, hinvα_σ]; rfl)
  · exact ((hw1_d.scomp T (hlin T) hmaps).const_mul invα).congr_deriv
      (by simp only [Fin.mk_one, Fin.isValue, smul_eq_mul, hF1]; rw [← mul_assoc, hinvα_σ]; rfl)
  · exact ((hw'0_d.scomp T (hlin T) hmaps).const_mul invγ).congr_deriv
      (by dsimp only; rw [smul_eq_mul, ← hf0, hc]; rfl)
  · exact ((hw'1_d.scomp T (hlin T) hmaps).const_mul invγ).congr_deriv
      (by dsimp only; rw [smul_eq_mul, ← hf1, hc]; rfl)

/-- **Forward scaling correspondence for the RTBP**: a scaled ejection trajectory solving
`IsScaledRTBPSolutionOn μ n (1 / √L) (Set.Icc 0 T_max) U` with `U 0 = scaledEjectionInit n θ₀` maps
via `scaleToLeviCivitaRTBP` to `Dynamics.IsRTBPLeviCivitaSolutionOn`, preserving endpoint collision,
interior non-collision, and `Nat.card` of interior local maxima of squared distance. -/
theorem isRTBPLeviCivitaSolutionOn_scaleToLeviCivitaRTBP {μ L T_max θ₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L) (hT : 0 ≤ T_max)
    (hsol : IsScaledRTBPSolutionOn μ n (1 / √L) (Icc 0 T_max) U)
    (hinit : U 0 = scaledEjectionInit n θ₀) :
    let S_max := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max
    let C := 3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)
    let w := scaleToLeviCivitaRTBP μ n L U; let w' := scaleVelToLeviCivitaRTBP μ n L U
    Dynamics.IsRTBPLeviCivitaSolutionOn μ C (Icc 0 S_max) w ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w'
        (Dynamics.rtbpLeviCivitaForce μ C (w s) - (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
        (Icc 0 S_max) s) ∧
      w 0 = 0 ∧ w' 0 = Dynamics.planarVec (2 * √(2 * (1 - μ)) * Real.cos θ₀)
        (2 * √(2 * (1 - μ)) * Real.sin θ₀) ∧
      (w S_max = 0 ↔ U T_max 0 = 0 ∧ U T_max 1 = 0) ∧
      ((∀ s ∈ Ioo 0 S_max, w s ≠ 0) ↔ ∀ T ∈ Ioo 0 T_max, ¬ (U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
        Nat.card {T : ℝ | T ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} := by
  intro S_max C w w'; have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  obtain ⟨hα_pos, hβ_pos, hσ_pos, _, _, hβσ, hαβ, _⟩ := rtbp_scale_ids hμ hn hL
  have hβS : β * S_max = T_max := by dsimp [S_max]; rw [← mul_assoc, hβσ, one_mul]
  have hmaps : MapsTo (fun s ↦ β * s) (Icc 0 S_max) (Icc 0 T_max) := fun s hs ↦
    ⟨mul_nonneg hβ_pos.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hβ_pos.le).trans_eq hβS⟩
  have hr2 : ∀ s ∈ Icc 0 S_max, Dynamics.rtbpLeviCivitaR2 (w s) ≠ 0 := fun s hs ↦ by
    dsimp only [w, scaleToLeviCivitaRTBP]; rw [rtbpLeviCivitaR2_scale_eq hμ hn hL]
    exact hsol.1 (β * s) (hmaps hs)
  obtain ⟨hdw, hdw'_raw⟩ := scaleTo_planar_derivs hβ_pos hβS hαβ
    (scaledRTBPField_apply_zero μ n (1 / √L)) (scaledRTBPField_apply_one μ n (1 / √L)) hsol.2
  have hdw' : ∀ s ∈ Icc 0 S_max, HasDerivWithinAt w'
      (Dynamics.rtbpLeviCivitaForce μ C (w s) - (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
      (Icc 0 S_max) s := fun s hs ↦
    (hdw'_raw s hs).congr_deriv (rtbp_force_scale_eq hμ hn hL (U (β * s)) (hsol.1 _ (hmaps hs)))
  have hw0 : w 0 = 0 := by dsimp only [w, scaleToLeviCivitaRTBP]; rw [mul_zero, hinit]; simp
  have hw'0 : w' 0 = Dynamics.planarVec (2 * √(2 * (1 - μ)) * Real.cos θ₀)
      (2 * √(2 * (1 - μ)) * Real.sin θ₀) := by
    dsimp only [w', scaleVelToLeviCivitaRTBP]; rw [mul_zero, hinit, scaledEjectionInit_apply_two,
      scaledEjectionInit_apply_three]; congr 1 <;> field_simp [hn_pos.ne']
  have hen0 : ‖w' 0‖ ^ 2 = 8 * Dynamics.rtbpLeviCivitaEnergy μ C (w 0) := by
    rw [hw0, hw'0, Dynamics.rtbpLeviCivitaEnergy_zero, Dynamics.norm_planarVec_sq]
    linear_combination 4 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) *
      Real.sq_sqrt (show 0 ≤ 2 * (1 - μ) by positivity) + 8 * (1 - μ) * Real.cos_sq_add_sin_sq θ₀
  obtain ⟨hterm, hint, hcard⟩ :=
    linear_scale_collision_and_max_equiv (w := w) (U := U) hα_pos hβ_pos hβσ (fun _ ↦ rfl)
  exact ⟨Dynamics.isRTBPLeviCivitaSolutionOn_of_energy_at_point (convex_Icc 0 S_max) hr2 hdw hdw'
    (left_mem_Icc.mpr (mul_nonneg hσ_pos.le hT)) hen0, hdw, hdw', hw0, hw'0, hterm, hint, hcard⟩

/-- **Reverse scaling correspondence for the RTBP**: a regularized Levi-Civita trajectory $(w, w')$
on $[0, S_{\max}]$ starting from ejection data at $s = 0$ maps via `scaleFromLeviCivitaRTBP` to
`IsScaledRTBPSolutionOn` on $[0, T_{\max}]$, preserving ejection data, collisions, and `Nat.card`
of interior local maxima of squared distance. -/
theorem isScaledRTBPSolutionOn_scaleFromLeviCivitaRTBP {μ L T_max θ₀ : ℝ} {n : ℕ}
    {w w' : ℝ → EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ Ioo 0 1) (hn : 1 ≤ n) (hL : 0 < L)
    (hr2 : ∀ s ∈ Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max),
      Dynamics.rtbpLeviCivitaR2 (w s) ≠ 0)
    (hdw : ∀ s ∈ Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max),
      HasDerivWithinAt w (w' s)
        (Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max)) s)
    (hdw' : ∀ s ∈ Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max),
      HasDerivWithinAt w'
        (Dynamics.rtbpLeviCivitaForce μ
          (3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)) (w s) -
          (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
        (Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max)) s)
    (hw0 : w 0 = 0)
    (hw'0 : w' 0 = Dynamics.planarVec (2 * √(2 * (1 - μ)) * Real.cos θ₀)
      (2 * √(2 * (1 - μ)) * Real.sin θ₀)) :
    let S_max := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ)) * T_max
    let U := scaleFromLeviCivitaRTBP μ n L w w'
    IsScaledRTBPSolutionOn μ n (1 / √L) (Icc 0 T_max) U ∧ U 0 = scaledEjectionInit n θ₀ ∧
      (w S_max = 0 ↔ U T_max 0 = 0 ∧ U T_max 1 = 0) ∧
      ((∀ s ∈ Ioo 0 S_max, w s ≠ 0) ↔ ∀ T ∈ Ioo 0 T_max, ¬ (U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
        Nat.card {T : ℝ | T ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} := by
  intro S_max U; have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hs2m : 0 < √(2 * (1 - μ)) := Real.sqrt_pos.mpr (by positivity)
  let α := √2 * (1 - μ) ^ (1 / 6 : ℝ) / (√L * (n : ℝ) ^ (1 / 3 : ℝ))
  let β := 2 * √L * (1 - μ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)
  let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L * (1 - μ) ^ (1 / 3 : ℝ))
  obtain ⟨hα_pos, hβ_pos, hσ_pos, hα_inv, hγ_inv, hβσ, _, hinvα_σ⟩ := rtbp_scale_ids hμ hn hL
  have hmaps : MapsTo (fun T ↦ σ * T) (Icc 0 T_max) (Icc 0 S_max) := fun T hTm ↦
    ⟨mul_nonneg hσ_pos.le hTm.1, mul_le_mul_of_nonneg_left hTm.2 hσ_pos.le⟩
  have hw_rec : ∀ T : ℝ, Dynamics.planarVec (α * U T 0) (α * U T 1) = w (σ * T) := fun T ↦ by
    dsimp [U, scaleFromLeviCivitaRTBP]
    rw [← mul_assoc, hα_inv, one_mul, ← mul_assoc, hα_inv, one_mul, Dynamics.planarVec_eta]
  have hU_r2 : ∀ T ∈ Icc 0 T_max, scaledR2 μ n (1 / √L) (U T 0) (U T 1) ≠ 0 := fun T hTm ↦ by
    have heq := rtbpLeviCivitaR2_scale_eq hμ hn hL (U T 0) (U T 1)
    dsimp only at heq; rw [hw_rec T] at heq; rw [← heq]; exact hr2 (σ * T) (hmaps hTm)
  obtain ⟨_, hU_deriv⟩ := scaleFrom_four_derivs
    (df := fun u u' ↦ Dynamics.rtbpLeviCivitaForce μ
      (3 * μ + L * (n : ℝ) ^ (2 / 3 : ℝ) * (1 - μ) ^ (2 / 3 : ℝ)) u -
      (8 * ‖u‖ ^ 2) • Dynamics.planarJ u') hσ_pos rfl hα_inv hγ_inv hβσ hinvα_σ
    (scaledRTBPField_apply_zero μ n (1 / √L)) (scaledRTBPField_apply_one μ n (1 / √L)) hdw hdw'
    (fun T hTm ↦ rtbp_force_scale_eq hμ hn hL (U T) (hU_r2 T hTm))
  have hU0 : U 0 = scaledEjectionInit n θ₀ := by
    ext i; fin_cases i <;> dsimp [U, scaleFromLeviCivitaRTBP] <;>
      simp [hw0, hw'0] <;> field_simp [hs2m.ne']
  obtain ⟨hterm, hint, hcard⟩ :=
    linear_scale_collision_and_max_equiv (w := w) (U := U) hα_pos hβ_pos hβσ fun s ↦ by
      dsimp only [U, scaleFromLeviCivitaRTBP] at *
      rw [hw_rec (β * s), ← mul_assoc, mul_comm σ β, hβσ, one_mul]
  exact ⟨⟨hU_r2, hU_deriv⟩, hU0, hterm, hint, hcard⟩

/-- **Forward scaling correspondence for Hill's problem**: a scaled ejection trajectory solving
`IsScaledHillSolutionOn n (1 / √L) (Set.Icc 0 T_max) U` with `U 0 = scaledEjectionInit n θ₀` maps
via `scaleToLeviCivitaHill` to `Dynamics.IsHillLeviCivitaSolutionOn`, preserving endpoint collision,
interior non-collision, and `Nat.card` of interior local maxima of squared distance. -/
theorem isHillLeviCivitaSolutionOn_scaleToLeviCivitaHill {L T_max θ₀ : ℝ} {n : ℕ}
    {U : ℝ → (Fin 4 → ℝ)} (hn : 1 ≤ n) (hL : 0 < L) (hT : 0 ≤ T_max)
    (hsol : IsScaledHillSolutionOn n (1 / √L) (Icc 0 T_max) U)
    (hinit : U 0 = scaledEjectionInit n θ₀) :
    let S_max := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max; let K := L * (n : ℝ) ^ (2 / 3 : ℝ)
    let w := scaleToLeviCivitaHill n L U; let w' := scaleVelToLeviCivitaHill n L U
    Dynamics.IsHillLeviCivitaSolutionOn K (Icc 0 S_max) w ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w (w' s) (Icc 0 S_max) s) ∧
      (∀ s ∈ Icc 0 S_max, HasDerivWithinAt w'
        (Dynamics.hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
        (Icc 0 S_max) s) ∧
      w 0 = 0 ∧ w' 0 = Dynamics.planarVec (2 * √2 * Real.cos θ₀) (2 * √2 * Real.sin θ₀) ∧
      (w S_max = 0 ↔ U T_max 0 = 0 ∧ U T_max 1 = 0) ∧
      ((∀ s ∈ Ioo 0 S_max, w s ≠ 0) ↔ ∀ T ∈ Ioo 0 T_max, ¬ (U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
        Nat.card {T : ℝ | T ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} := by
  intro S_max K w w'; have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ)
  obtain ⟨hα_pos, hβ_pos, hσ_pos, _, _, hβσ, hαβ, _⟩ := hill_scale_ids hn hL
  have hβS : β * S_max = T_max := by dsimp [S_max]; rw [← mul_assoc, hβσ, one_mul]
  obtain ⟨hdw, hdw'_raw⟩ := scaleTo_planar_derivs hβ_pos hβS hαβ
    (scaledHillField_apply_zero n (1 / √L)) (scaledHillField_apply_one n (1 / √L)) hsol
  have hdw' : ∀ s ∈ Icc 0 S_max, HasDerivWithinAt w'
      (Dynamics.hillLeviCivitaForce K (w s) - (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
      (Icc 0 S_max) s := fun s hs ↦
    (hdw'_raw s hs).congr_deriv (hill_force_scale_eq hn hL (U (β * s)))
  have hw0 : w 0 = 0 := by dsimp only [w, scaleToLeviCivitaHill]; rw [mul_zero, hinit]; simp
  have hw'0 : w' 0 = Dynamics.planarVec (2 * √2 * Real.cos θ₀) (2 * √2 * Real.sin θ₀) := by
    dsimp only [w', scaleVelToLeviCivitaHill]; rw [mul_zero, hinit, scaledEjectionInit_apply_two,
      scaledEjectionInit_apply_three]; congr 1 <;> field_simp [hn_pos.ne']
  have hen0 : ‖w' 0‖ ^ 2 = 8 * Dynamics.hillLeviCivitaEnergy K (w 0) := by
    rw [hw0, hw'0, Dynamics.hillLeviCivitaEnergy_zero, Dynamics.norm_planarVec_sq]
    linear_combination 4 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * Real.sq_sqrt zero_le_two +
      8 * Real.cos_sq_add_sin_sq θ₀
  obtain ⟨hterm, hint, hcard⟩ :=
    linear_scale_collision_and_max_equiv (w := w) (U := U) hα_pos hβ_pos hβσ (fun _ ↦ rfl)
  exact ⟨Dynamics.isHillLeviCivitaSolutionOn_of_energy_at_point (convex_Icc 0 S_max) hdw hdw'
    (left_mem_Icc.mpr (mul_nonneg hσ_pos.le hT)) hen0, hdw, hdw', hw0, hw'0, hterm, hint, hcard⟩

/-- **Reverse scaling correspondence for Hill's problem**: a regularized Hill Levi-Civita trajectory
$(w, w')$ on $[0, S_{\max}]$ starting from ejection data at $s = 0$ maps via
`scaleFromLeviCivitaHill` to `IsScaledHillSolutionOn` on $[0, T_{\max}]$, preserving ejection data,
collisions, and `Nat.card` of interior local maxima of squared distance. -/
theorem isScaledHillSolutionOn_scaleFromLeviCivitaHill {L T_max θ₀ : ℝ} {n : ℕ}
    {w w' : ℝ → EuclideanSpace ℝ (Fin 2)} (hn : 1 ≤ n) (hL : 0 < L)
    (hdw : ∀ s ∈ Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max),
      HasDerivWithinAt w (w' s) (Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max)) s)
    (hdw' : ∀ s ∈ Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max),
      HasDerivWithinAt w'
        (Dynamics.hillLeviCivitaForce (L * (n : ℝ) ^ (2 / 3 : ℝ)) (w s) -
          (8 * ‖w s‖ ^ 2) • Dynamics.planarJ (w' s))
        (Icc 0 ((n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max)) s)
    (hw0 : w 0 = 0)
    (hw'0 : w' 0 = Dynamics.planarVec (2 * √2 * Real.cos θ₀) (2 * √2 * Real.sin θ₀)) :
    let S_max := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L) * T_max; let U := scaleFromLeviCivitaHill n L w w'
    IsScaledHillSolutionOn n (1 / √L) (Icc 0 T_max) U ∧ U 0 = scaledEjectionInit n θ₀ ∧
      (w S_max = 0 ↔ U T_max 0 = 0 ∧ U T_max 1 = 0) ∧
      ((∀ s ∈ Ioo 0 S_max, w s ≠ 0) ↔ ∀ T ∈ Ioo 0 T_max, ¬ (U T 0 = 0 ∧ U T 1 = 0)) ∧
      Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (fun τ ↦ ‖w τ‖ ^ 2) s} =
        Nat.card {T : ℝ | T ∈ Ioo 0 T_max ∧ IsLocalMax (fun τ ↦ U τ 0 ^ 2 + U τ 1 ^ 2) T} := by
  intro S_max U; have hs2 : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  let β := 2 * √L / (n : ℝ) ^ (2 / 3 : ℝ); let σ := (n : ℝ) ^ (2 / 3 : ℝ) / (2 * √L)
  obtain ⟨hα_pos, hβ_pos, hσ_pos, hα_inv, hγ_inv, hβσ, _, hinvα_σ⟩ := hill_scale_ids hn hL
  obtain ⟨hw_rec, hU_deriv⟩ := scaleFrom_four_derivs
    (df := fun u u' ↦ Dynamics.hillLeviCivitaForce (L * (n : ℝ) ^ (2 / 3 : ℝ)) u -
      (8 * ‖u‖ ^ 2) • Dynamics.planarJ u') hσ_pos rfl hα_inv hγ_inv hβσ hinvα_σ
    (scaledHillField_apply_zero n (1 / √L)) (scaledHillField_apply_one n (1 / √L)) hdw hdw'
    (fun T _ ↦ hill_force_scale_eq hn hL (U T))
  have hU0 : U 0 = scaledEjectionInit n θ₀ := by
    ext i; fin_cases i <;> dsimp [U, scaleFromLeviCivitaHill] <;>
      simp [hw0, hw'0] <;> field_simp [hs2.ne']
  obtain ⟨hterm, hint, hcard⟩ :=
    linear_scale_collision_and_max_equiv (w := w) (U := U) hα_pos hβ_pos hβσ fun s ↦ by
      dsimp only [U, scaleFromLeviCivitaHill] at *
      rw [hw_rec (β * s), ← mul_assoc, mul_comm σ β, hβσ, one_mul]
  exact ⟨hU_deriv, hU0, hterm, hint, hcard⟩

end

end Papers.arxiv_2203_02950
