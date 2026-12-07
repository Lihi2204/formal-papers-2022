module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v2),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15235.ImplicitOMD
public import Papers.arxiv_2205_15235.OneStepEquivalence
public import Papers.arxiv_2205_15235.PerturbedOMD

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Regret Bounds for Reparameterized Non-Convex OGD (`arXiv:2205.15235v2`)

This module establishes the headline discrete-time regret bounds of Ghai–Lu–Hazan
(`arXiv:2205.15235v2`):

1. **Theorem 1 (, `algorithm.tex:55-57` & `analysis.tex:92-94`)**:
   - `reparam_ogd_primal_regret_any_step_le` & `reparam_ogd_regret_any_step_le`: for *any* step
     size `0 < η`, combining Lemma 1 (`one_step_equivalence`, `C = 3 G^4 G_F^{3/2} η^{3/2}`) with
     repaired Lemma 2 (`perturbed_omd_regret_le_of_reparamJacobian`) bounds the regret of
     Algorithm 2 (`reparamOgdSeq`) by
     `3 * G ^ 5 * G_F ^ (3 / 2) * T * η ^ (1 / 2) + D / η + η * G_F ^ 2 * T / 2`
     both on the primal convex domain `S.K` (with primal actions `S.q (u_t)`) and equivalently on
     the non-convex reparameterized problem `(S.K', f_t ∘ S.q)`.
   - `reparam_ogd_regret_tuned_explicit_le`: setting the paper's exact step size
     `optimalStepSize T D G G_F = T^{-2/3} D^{2/3} G^{-10/3} G_F^{-1}` (`0 < T, D, G_F`),
     yields the exact unconditional bound
     `4 * T ^ (2 / 3) * D ^ (1 / 3) * G ^ (10 / 3) * G_F +
       (1 / 2) * T ^ (1 / 3) * D ^ (2 / 3) * G ^ (-10 / 3) * G_F`.
   - `reparam_ogd_regret_le`: whenever `D ≤ G ^ 20 * T` (for instance for every sufficiently large
     horizon `T ≥ D / G ^ 20`), the lower-order `T^{1/3}` term is absorbed and the regret of
     Algorithm 2 at `optimalStepSize T D G G_F` is at most
     `(9 / 2 : ℝ) * T ^ (2 / 3) * D ^ (1 / 3) * G ^ (10 / 3) * G_F`, matching
     `O(T^{2/3} D^{1/3} G^{10/3} G_F)`.

2. **Theorem 2 Regret Conclusion (, `application.tex:17-19`)**:
    - `implicit_omd_regret_le` & `implicit_omd_regret_of_diagonal_diffeo`: given
      `D : DiagonalReparam d` (or directly a `C³` map `q` with diagonal invertible Jacobian on an
      open product neighborhood of `K'`), there exist problem-dependent constants `C_reg > 0` and
      `c_η > 0` (independent of `T`, `G_F'`, `u₁`, and the adversarial loss sequence `f`) such that
      for any `0 < T`, `0 < G_F'`, `u₁ ∈ K'`, and losses `f_t` convex and differentiable on
      `q '' K'` with `‖gradient (fun z ↦ f t (q z)) u‖ ≤ G_F'` on `K'`, running reparameterized OGD
      with step size `η = c_η * G_F'⁻¹ * T^{-2/3}` achieves regret at most
      `C_reg * G_F' * T ^ (2 / 3)` (pure `O(T^{2/3})` with zero logarithmic factors).

## Main declarations

- `Papers.arxiv_2205_15235.optimalStepSize`, `Papers.arxiv_2205_15235.optimalStepSize_def`,
  `Papers.arxiv_2205_15235.optimalStepSize_pos`
- `Papers.arxiv_2205_15235.reparam_ogd_primal_regret_any_step_le`,
  `Papers.arxiv_2205_15235.reparam_ogd_regret_any_step_le`
- `Papers.arxiv_2205_15235.reparam_ogd_regret_tuned_explicit_le`,
  `Papers.arxiv_2205_15235.reparam_ogd_regret_le`
- `Papers.arxiv_2205_15235.implicit_omd_regret_le`,
  `Papers.arxiv_2205_15235.implicit_omd_regret_of_diagonal_diffeo`

## Source correspondence

- `algorithm.tex` (, lines 55–57) & `analysis.tex` (lines 92–94):
  `optimalStepSize`, `reparam_ogd_primal_regret_any_step_le`, `reparam_ogd_regret_any_step_le`,
  `reparam_ogd_regret_tuned_explicit_le`, `reparam_ogd_regret_le`.
- `application.tex` (, lines 17–19): `implicit_omd_regret_le`,
  `implicit_omd_regret_of_diagonal_diffeo`.

## Formalization Notes

- In `analysis.tex:93`, the proof of Theorem 1 drops the third term `\eta G_F^2 T / 2` from
  repaired Lemma 2 as a "lower order term"; at `\eta = T^{-2/3} D^{2/3} G^{-10/3} G_F^{-1}`, that
  term equals `(1 / 2) T^{1/3} D^{2/3} G^{-10/3} G_F`, which is absorbed into
  `O(T^{2/3} D^{1/3} G^{10/3} G_F)` whenever `D ≤ G^{20} T` (e.g. asymptotic in `T`). Both the
  unconditional two-term explicit bound (`reparam_ogd_regret_tuned_explicit_le`) and the absorbed
  `O(T^{2/3} D^{1/3} G^{10/3} G_F)` bound (`reparam_ogd_regret_le`) are proved here.
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set
open scoped BigOperators InnerProductSpace Topology

section MainTheorem

variable {d : ℕ}

/-- Prescribed step-size schedule `η = T^{-2/3} D^{2/3} G^{-10/3} G_F^{-1}` for reparameterized
online gradient descent. -/
@[expose] noncomputable def optimalStepSize (T : ℕ) (D G G_F : ℝ) : ℝ :=
  (T : ℝ) ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F⁻¹

/-- Definitional unfolding of `optimalStepSize`. -/
theorem optimalStepSize_def (T : ℕ) (D G G_F : ℝ) :
    optimalStepSize T D G G_F =
      (T : ℝ) ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F⁻¹ :=
  rfl

/-- Positivity of `optimalStepSize T D G G_F` when `0 < T`, `0 < D`, `0 < G`, and `0 < G_F`. -/
theorem optimalStepSize_pos {T : ℕ} {D G G_F : ℝ}
    (hT : 0 < T) (hD : 0 < D) (hG : 0 < G) (hGF : 0 < G_F) :
    0 < optimalStepSize T D G G_F := by
  rw [optimalStepSize_def]
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  positivity

/-- Image identity `S.q '' S.K' = S.K` for any `S : ReparamJacobian d`. -/
theorem ReparamJacobian.image_q_eq_K (S : ReparamJacobian d) : S.q '' S.K' = S.K := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact S.mapsTo_q hu
  · intro hx
    exact ⟨S.qInv x, S.mapsTo_qInv hx, S.rightInvOn hx⟩

/-- Primal-space general-step regret bound for reparameterized OGD: given `ReparamLipschitz S G`
and `BoundedLossAndDiameter S.K S.R f T G_F D`, for any step size `0 < η` and initial point
`u₁ ∈ S.K'`, the primal trajectory `t ↦ S.q (reparamOgdSeq S.K' S.q f η u₁ t)` on `S.K` achieves
OCO regret at most
`3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * T * η ^ ((1 : ℝ) / 2) + D / η + η * G_F ^ 2 * T / 2`. -/
theorem reparam_ogd_primal_regret_any_step_le {S : ReparamJacobian d} {G G_F D η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin d)}
    (hL : ReparamLipschitz S G)
    (hB : BoundedLossAndDiameter S.K S.R f T G_F D)
    (hη : 0 < η) (hu₁ : u₁ ∈ S.K') :
    ocoRegret S.K f T (fun t ↦ S.q (reparamOgdSeq S.K' S.q f η u₁ t)) ≤
      3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * η ^ ((1 : ℝ) / 2) +
        D / η + η * G_F ^ 2 * (T : ℝ) / 2 := by
  set uSeq := reparamOgdSeq S.K' S.q f η u₁
  set xSeq : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ S.q (uSeq t)
  set C : ℝ := 3 * G ^ 4 * G_F ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)
  have hu_mem : ∀ t : ℕ, uSeq t ∈ S.K' :=
    reparamOgdSeq_mem S.K'_nonempty S.K'_compact.isClosed S.K'_convex S.q f η hu₁
  have hx_mem : ∀ t ≤ T, xSeq t ∈ S.K := fun t _ ↦ S.mapsTo_q (hu_mem t)
  have hpert : ∀ t < T, ‖xSeq (t + 1) - omdStep S.K S.R (f t) η (xSeq t)‖ ≤ C := by
    intro t ht
    change ‖S.q (reparamOgdSeq S.K' S.q f η u₁ (t + 1)) -
        omdStep S.K S.R (f t) η (S.q (uSeq t))‖ ≤ C
    rw [reparamOgdSeq_succ, norm_sub_rev]
    exact one_step_equivalence_of_boundedLoss hL hB hη ht (hu_mem t)
  have hlem2 := perturbed_omd_regret_le_of_reparamJacobian hL hB hη hx_mem hpert
  have hη_rpow : η ^ ((3 : ℝ) / 2) / η = η ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_sub_one hη.ne' ((3 : ℝ) / 2)]
    norm_num
  have hCG : C * (T : ℝ) * G / η =
      3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * η ^ ((1 : ℝ) / 2) := by
    calc
      C * (T : ℝ) * G / η
          = 3 * (G ^ 4 * G) * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * (η ^ ((3 : ℝ) / 2) / η) := by
            dsimp [C]; ring
      _ = 3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * η ^ ((1 : ℝ) / 2) := by
            rw [hη_rpow]; ring
  linarith

/-- Reparameterized-space general-step regret bound: given `ReparamLipschitz S G` and
`BoundedLossAndDiameter S.K S.R f T G_F D`, for any step size `0 < η` and initial point
`u₁ ∈ S.K'`, the regret of `reparamOgdSeq S.K' S.q f η u₁` on the reparameterized loss sequence
`u ↦ f t (S.q u)` over `S.K'` is at most
`3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * T * η ^ ((1 : ℝ) / 2) + D / η + η * G_F ^ 2 * T / 2`. -/
theorem reparam_ogd_regret_any_step_le {S : ReparamJacobian d} {G G_F D η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin d)}
    (hL : ReparamLipschitz S G)
    (hB : BoundedLossAndDiameter S.K S.R f T G_F D)
    (hη : 0 < η) (hu₁ : u₁ ∈ S.K') :
    ocoRegret S.K' (fun t u ↦ f t (S.q u)) T (reparamOgdSeq S.K' S.q f η u₁) ≤
      3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * η ^ ((1 : ℝ) / 2) +
        D / η + η * G_F ^ 2 * (T : ℝ) / 2 := by
  rw [← ocoRegret_image_eq, S.image_q_eq_K]
  exact reparam_ogd_primal_regret_any_step_le hL hB hη hu₁

private lemma rpow_combine_mul {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    a ^ x * a ^ y = a ^ (x + y) :=
  (Real.rpow_add ha x y).symm

/-- Explicit tuned regret bound for reparameterized OGD: given `ReparamLipschitz S G` and
`BoundedLossAndDiameter S.K S.R f T G_F D` with `0 < T`, `0 < D`, and `0 < G_F`, running
`reparamOgdSeq` from `u₁ ∈ S.K'` with step size
`η = optimalStepSize T D G G_F = T^{-2/3} D^{2/3} G^{-10/3} G_F^{-1}` achieves regret at most
`4 * T ^ (2 / 3) * D ^ (1 / 3) * G ^ (10 / 3) * G_F +
  (1 / 2) * T ^ (1 / 3) * D ^ (2 / 3) * G ^ (-10 / 3) * G_F`. -/
theorem reparam_ogd_regret_tuned_explicit_le {S : ReparamJacobian d} {G G_F D : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin d)}
    (hL : ReparamLipschitz S G)
    (hB : BoundedLossAndDiameter S.K S.R f T G_F D)
    (hT : 0 < T) (hD : 0 < D) (hGF : 0 < G_F) (hu₁ : u₁ ∈ S.K') :
    ocoRegret S.K' (fun t u ↦ f t (S.q u)) T
        (reparamOgdSeq S.K' S.q f (optimalStepSize T D G G_F) u₁) ≤
      4 * (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F +
        (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) *
          G ^ (-(10 / 3 : ℝ)) * G_F := by
  have hG : 0 < G := hL.G_pos
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set η := optimalStepSize T D G G_F
  have hη_def : η = (T : ℝ) ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F⁻¹ :=
    optimalStepSize_def T D G G_F
  have hη : 0 < η := optimalStepSize_pos hT hD hG hGF
  have hbase := reparam_ogd_regret_any_step_le hL hB hη hu₁
  have hη_half :
      η ^ ((1 : ℝ) / 2) =
        (T : ℝ) ^ (-(1 / 3 : ℝ)) * D ^ (1 / 3 : ℝ) *
          G ^ (-(5 / 3 : ℝ)) * G_F ^ (-(1 / 2 : ℝ)) := by
    rw [hη_def, Real.mul_rpow (by positivity) (inv_nonneg.mpr hGF.le),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hG.le _),
      Real.mul_rpow (Real.rpow_nonneg hTr.le _) (Real.rpow_nonneg hD.le _),
      ← Real.rpow_mul hTr.le, ← Real.rpow_mul hD.le, ← Real.rpow_mul hG.le,
      ← Real.rpow_neg_one G_F, ← Real.rpow_mul hGF.le]
    norm_num
  have hterm1 :
      3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) * η ^ ((1 : ℝ) / 2) =
        3 * (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F := by
    rw [hη_half]
    have hG5 : G ^ 5 = G ^ (5 : ℝ) := (Real.rpow_natCast G 5).symm
    have hG_comb : G ^ (5 : ℝ) * G ^ (-(5 / 3 : ℝ)) = G ^ (10 / 3 : ℝ) := by
      rw [rpow_combine_mul hG]; norm_num
    have hGF_comb : G_F ^ ((3 : ℝ) / 2) * G_F ^ (-(1 / 2 : ℝ)) = G_F := by
      rw [rpow_combine_mul hGF, show ((3 : ℝ) / 2) + -(1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hT_comb : (T : ℝ) * (T : ℝ) ^ (-(1 / 3 : ℝ)) = (T : ℝ) ^ (2 / 3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [rpow_combine_mul hTr]; norm_num
    calc
      3 * G ^ 5 * G_F ^ ((3 : ℝ) / 2) * (T : ℝ) *
          ((T : ℝ) ^ (-(1 / 3 : ℝ)) * D ^ (1 / 3 : ℝ) *
            G ^ (-(5 / 3 : ℝ)) * G_F ^ (-(1 / 2 : ℝ)))
          = 3 * ((T : ℝ) * (T : ℝ) ^ (-(1 / 3 : ℝ))) * D ^ (1 / 3 : ℝ) *
              (G ^ (5 : ℝ) * G ^ (-(5 / 3 : ℝ))) *
              (G_F ^ ((3 : ℝ) / 2) * G_F ^ (-(1 / 2 : ℝ))) := by
            rw [hG5]; ring
      _ = 3 * (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F := by
            rw [hT_comb, hG_comb, hGF_comb]
  have hterm2 :
      D / η = (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F := by
    rw [div_eq_iff hη.ne', hη_def]
    have hT_c : (T : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (-(2 / 3 : ℝ)) = 1 := by
      rw [rpow_combine_mul hTr]; norm_num
    have hG_c : G ^ (10 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) = 1 := by
      rw [rpow_combine_mul hG]; norm_num
    have hD_c : D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) = D := by
      rw [rpow_combine_mul hD, show (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    calc
      D = (D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) *
            ((T : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (-(2 / 3 : ℝ))) *
            (G ^ (10 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ))) * (G_F * G_F⁻¹) := by
          rw [hT_c, hD_c, hG_c, mul_inv_cancel₀ hGF.ne']; ring
      _ = (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F *
            ((T : ℝ) ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F⁻¹) := by
          ring
  have hterm3 :
      η * G_F ^ 2 * (T : ℝ) / 2 =
        (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) *
          G ^ (-(10 / 3 : ℝ)) * G_F := by
    have hT_c : (T : ℝ) ^ (-(2 / 3 : ℝ)) * (T : ℝ) = (T : ℝ) ^ (1 / 3 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [rpow_combine_mul hTr]; norm_num
    have hGF_c : G_F⁻¹ * G_F ^ 2 = G_F := by field_simp [hGF.ne']
    calc
      η * G_F ^ 2 * (T : ℝ) / 2
          = (1 / 2 : ℝ) * ((T : ℝ) ^ (-(2 / 3 : ℝ)) * (T : ℝ)) * D ^ (2 / 3 : ℝ) *
              G ^ (-(10 / 3 : ℝ)) * (G_F⁻¹ * G_F ^ 2) := by
            rw [hη_def]; ring
      _ = (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) *
            G ^ (-(10 / 3 : ℝ)) * G_F := by
            rw [hT_c, hGF_c]
  linarith

/-- Absorbed `O(T^{2/3})` regret bound for reparameterized OGD: given `ReparamLipschitz S G` and
`BoundedLossAndDiameter S.K S.R f T G_F D` with `0 < T`, `0 < D`, `0 < G_F`, and `D ≤ G ^ 20 * T`,
setting `η = optimalStepSize T D G G_F` bounds the regret of `reparamOgdSeq` by
`(9 / 2 : ℝ) * T ^ (2 / 3) * D ^ (1 / 3) * G ^ (10 / 3) * G_F`. -/
theorem reparam_ogd_regret_le {S : ReparamJacobian d} {G G_F D : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    {u₁ : EuclideanSpace ℝ (Fin d)}
    (hL : ReparamLipschitz S G)
    (hB : BoundedLossAndDiameter S.K S.R f T G_F D)
    (hT : 0 < T) (hD : 0 < D) (hGF : 0 < G_F)
    (hDT : D ≤ G ^ 20 * (T : ℝ)) (hu₁ : u₁ ∈ S.K') :
    ocoRegret S.K' (fun t u ↦ f t (S.q u)) T
        (reparamOgdSeq S.K' S.q f (optimalStepSize T D G G_F) u₁) ≤
      (9 / 2 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F := by
  have hG : 0 < G := hL.G_pos
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hexp := reparam_ogd_regret_tuned_explicit_le hL hB hT hD hGF hu₁
  have hrpow : D ^ (1 / 3 : ℝ) ≤ (G ^ 20 * (T : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hD.le hDT (by norm_num)
  have hrhs_rpow :
      (G ^ 20 * (T : ℝ)) ^ (1 / 3 : ℝ) = G ^ (20 / 3 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hTr.le, ← Real.rpow_natCast G 20, ← Real.rpow_mul hG.le]
    norm_num
  rw [hrhs_rpow] at hrpow
  have habsorb :
      (T : ℝ) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F ≤
        (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F := by
    have hD23 : D ^ (2 / 3 : ℝ) = D ^ (1 / 3 : ℝ) * D ^ (1 / 3 : ℝ) := by
      rw [rpow_combine_mul hD]; norm_num
    have hG_prod : G ^ (20 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) = G ^ (10 / 3 : ℝ) := by
      rw [rpow_combine_mul hG]; norm_num
    have hT_prod : (T : ℝ) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) = (T : ℝ) ^ (2 / 3 : ℝ) := by
      rw [rpow_combine_mul hTr]; norm_num
    calc
      (T : ℝ) ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F
          = D ^ (1 / 3 : ℝ) * ((T : ℝ) ^ (1 / 3 : ℝ) * D ^ (1 / 3 : ℝ) *
              G ^ (-(10 / 3 : ℝ)) * G_F) := by
            rw [hD23]; ring
      _ ≤ (G ^ (20 / 3 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ)) *
            ((T : ℝ) ^ (1 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ)) * G_F) :=
          mul_le_mul_of_nonneg_right hrpow (by positivity)
      _ = ((T : ℝ) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ)) * D ^ (1 / 3 : ℝ) *
            (G ^ (20 / 3 : ℝ) * G ^ (-(10 / 3 : ℝ))) * G_F := by ring
      _ = (T : ℝ) ^ (2 / 3 : ℝ) * D ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * G_F := by
            rw [hT_prod, hG_prod]
  linarith

end MainTheorem

section ImplicitOMDRegret

variable {d : ℕ}

/-- Implicit OMD regret bound for separable diagonal reparameterizations: given
`D : DiagonalReparam d`, there exist problem-dependent constants `c_η > 0` and `C_reg > 0`
(depending only on the geometry `(D.K', D.q)` and independent of the horizon `T`, gradient bound
`G_F'`, initialization `u₁`, and adversarial loss sequence `f`) such that for every `0 < T`,
`0 < G_F'`, `u₁ ∈ D.K'`, and loss sequence `f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ` with `f_t`
convex and differentiable on `D.q '' D.K'` and `‖gradient (fun z ↦ f t (D.q z)) u‖ ≤ G_F'` on
`D.K'`, running `reparamOgdSeq` on `(D.K', D.q, f)` with step size
`η = c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))` achieves regret at most
`C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem implicit_omd_regret_le (D : DiagonalReparam d) :
    ∃ (c_η C_reg : ℝ), 0 < c_η ∧ 0 < C_reg ∧
      ∀ {T : ℕ}, 0 < T → ∀ {G_F' : ℝ}, 0 < G_F' →
        ∀ {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ t < T, ConvexOn ℝ (D.q '' D.K') (f t)) →
          (∀ t < T, ∀ x ∈ D.q '' D.K', DifferentiableAt ℝ (f t) x) →
          (∀ t < T, ∀ u ∈ D.K', ‖gradient (fun z ↦ f t (D.q z)) u‖ ≤ G_F') →
          ∀ {u₁ : EuclideanSpace ℝ (Fin d)}, u₁ ∈ D.K' →
            ocoRegret D.K' (fun t u ↦ f t (D.q u)) T
                (reparamOgdSeq D.K' D.q f (c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))) u₁) ≤
              C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨c, S, G, _, D_diam0, hc, hG_gt, hSK', hSq, _, hLip, _, hB0⟩ :=
    exists_rescaled_implicit_omd D (f := fun _ _ ↦ (0 : ℝ)) (T := 0) (G_F' := 0) le_rfl
      (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
      (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
      (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
  let D_pos : ℝ := max D_diam0 1
  have hD_pos : 0 < D_pos := lt_of_lt_of_le zero_lt_one (le_max_right D_diam0 1)
  have hG : 0 < G := hLip.G_pos
  let c_η : ℝ := D_pos ^ (2 / 3 : ℝ) * G ^ (-(13 / 3 : ℝ))
  let C_reg : ℝ :=
    4 * D_pos ^ (1 / 3 : ℝ) * G ^ (13 / 3 : ℝ) +
      (1 / 2 : ℝ) * D_pos ^ (2 / 3 : ℝ) * G ^ (-(7 / 3 : ℝ))
  refine ⟨c_η, C_reg, by positivity, by positivity, ?_⟩
  intro T hT G_F' hGF' f hf_conv hf_diff hf_grad_le u₁ hu₁
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr_ne : r ≠ 0 := hr.ne'
  let fHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun t xHat ↦ f t (r⁻¹ • xHat)
  have hcomp_eq : ∀ t : ℕ, (fun u ↦ fHat t (S.q u)) = (fun u ↦ f t (D.q u)) := by
    intro t; ext u
    dsimp [fHat]
    rw [hSq u, inv_smul_smul₀ hr_ne]
  have hseq_eq : ∀ η : ℝ, reparamOgdSeq S.K' S.q fHat η u₁ = reparamOgdSeq D.K' D.q f η u₁ := by
    intro η; rw [hSK']; funext n
    induction n with
    | zero => rfl
    | succ n ih => simp only [reparamOgdSeq_succ, ogdStep_def, hcomp_eq, ih]
  have hSK_eq : S.K = (fun x ↦ r • x) '' (D.q '' D.K') := by
    rw [← S.image_q_eq_K, hSK']
    ext xHat; simp only [mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩; rw [hSq u]; exact ⟨D.q u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, hSq u⟩
  have hB : BoundedLossAndDiameter S.K S.R fHat T (G * G_F') D_pos :=
    { G_F_nonneg := by positivity
      D_nonneg := hD_pos.le
      losses_convex := fun t ht ↦ by
        let scaleInv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          LinearMap.lsmul ℝ _ r⁻¹
        have hpre : S.K ⊆ scaleInv ⁻¹' (D.q '' D.K') := by
          rw [hSK_eq]
          rintro _ ⟨x, hx, rfl⟩
          change r⁻¹ • (r • x) ∈ D.q '' D.K'
          rwa [inv_smul_smul₀ hr_ne]
        exact ((hf_conv t ht).comp_linearMap scaleInv).subset hpre S.K_convex
      losses_diff := fun t ht xHat hxHat ↦ by
        have hx_mem : r⁻¹ • xHat ∈ D.q '' D.K' := by
          rw [hSK_eq] at hxHat
          rcases hxHat with ⟨x, hx, rfl⟩
          rwa [inv_smul_smul₀ hr_ne]
        exact (hf_diff t ht (r⁻¹ • xHat) hx_mem).comp xHat (differentiableAt_id.const_smul r⁻¹)
      losses_grad_le := by
        intro t ht xHat hxHat
        have hxK' : S.qInv xHat ∈ S.K' := S.mapsTo_qInv hxHat
        have hqu : S.q (S.qInv xHat) = xHat := S.rightInvOn hxHat
        set u := S.qInv xHat
        have huD : u ∈ D.K' := hSK' ▸ hxK'
        have hdiff_fHat : DifferentiableAt ℝ (fHat t) (S.q u) := by
          have hx_mem : r⁻¹ • (S.q u) ∈ D.q '' D.K' := by
            rw [hSq u, inv_smul_smul₀ hr_ne]
            exact ⟨u, huD, rfl⟩
          exact (hf_diff t ht _ hx_mem).comp (S.q u) (differentiableAt_id.const_smul r⁻¹)
        have hgrad_comp : gradient (fun z ↦ fHat t (S.q z)) u =
            (fderiv ℝ S.q u).adjoint (gradient (fHat t) (S.q u)) :=
          gradient_comp_eq_adjoint hdiff_fHat (S.q_differentiableAt hxK')
        have hqInv_u : S.qInv (S.q u) = u := S.leftInvOn hxK'
        have hgrad_inv : gradient (fHat t) (S.q u) =
            (fderiv ℝ S.qInv (S.q u)).adjoint (gradient (fun z ↦ fHat t (S.q z)) u) := by
          rw [hgrad_comp, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
          have hcomp_id : fderiv ℝ S.q u ∘SL fderiv ℝ S.qInv (S.q u) =
              ContinuousLinearMap.id ℝ _ := by
            conv_lhs => arg 1; rw [← hqInv_u]
            exact S.fderiv_q_comp_qInv (S.q u) (S.mapsTo_q hxK')
          rw [hcomp_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        rw [← hqu, hgrad_inv, hcomp_eq]
        have hop := (fderiv ℝ S.qInv (S.q u)).adjoint.le_opNorm (gradient (fun z ↦ f t (D.q z)) u)
        rw [ContinuousLinearMap.adjoint.norm_map] at hop
        exact hop.trans (mul_le_mul (hLip.qInv_fderiv_le (S.q u) (S.mapsTo_q hxK'))
          (hf_grad_le t ht u huD) (norm_nonneg _) hG.le)
      bregman_diam_le := fun x hx y hy ↦
        (hB0.bregman_diam_le x hx y hy).trans (le_max_left D_diam0 1) }
  have hGGF_pos : 0 < G * G_F' := mul_pos hG hGF'
  have hη_eq :
      c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ)) =
        optimalStepSize T D_pos G (G * G_F') := by
    rw [optimalStepSize_def, mul_inv]
    have hG_c : G ^ (-(13 / 3 : ℝ)) = G ^ (-(10 / 3 : ℝ)) * G⁻¹ := by
      rw [← Real.rpow_neg_one G, rpow_combine_mul hG]; norm_num
    dsimp [c_η]
    rw [hG_c]
    ring
  have hu₁S : u₁ ∈ S.K' := hSK'.symm ▸ hu₁
  have hreg_eq :
      ocoRegret D.K' (fun t u ↦ f t (D.q u)) T
          (reparamOgdSeq D.K' D.q f (c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))) u₁) =
        ocoRegret S.K' (fun t u ↦ fHat t (S.q u)) T
          (reparamOgdSeq S.K' S.q fHat (optimalStepSize T D_pos G (G * G_F')) u₁) := by
    have hfun : (fun t u ↦ fHat t (S.q u)) = (fun t u ↦ f t (D.q u)) :=
      funext hcomp_eq
    rw [hη_eq, ← hseq_eq, hSK', hfun]
  rw [hreg_eq]
  have htuned := reparam_ogd_regret_tuned_explicit_le hLip hB hT hD_pos hGGF_pos hu₁S
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_le : (T : ℝ) ^ (1 / 3 : ℝ) ≤ (T : ℝ) ^ (2 / 3 : ℝ) := by
    have h1le : (1 : ℝ) ≤ T := by exact_mod_cast hT
    exact Real.rpow_le_rpow_of_exponent_le h1le (by norm_num)
  have hG1 : G ^ (10 / 3 : ℝ) * G = G ^ (13 / 3 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one G]
    rw [rpow_combine_mul hG]; norm_num
  have hG2 : G ^ (-(10 / 3 : ℝ)) * G = G ^ (-(7 / 3 : ℝ)) := by
    conv_lhs => arg 2; rw [← Real.rpow_one G]
    rw [rpow_combine_mul hG]; norm_num
  have h1 :
      4 * (T : ℝ) ^ (2 / 3 : ℝ) * D_pos ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * (G * G_F') =
        4 * D_pos ^ (1 / 3 : ℝ) * G ^ (13 / 3 : ℝ) * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      4 * (T : ℝ) ^ (2 / 3 : ℝ) * D_pos ^ (1 / 3 : ℝ) * G ^ (10 / 3 : ℝ) * (G * G_F')
          = 4 * D_pos ^ (1 / 3 : ℝ) * (G ^ (10 / 3 : ℝ) * G) * G_F' *
              (T : ℝ) ^ (2 / 3 : ℝ) := by ring
      _ = 4 * D_pos ^ (1 / 3 : ℝ) * G ^ (13 / 3 : ℝ) * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) := by
            rw [hG1]
  have h2 :
      (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) * D_pos ^ (2 / 3 : ℝ) *
          G ^ (-(10 / 3 : ℝ)) * (G * G_F') ≤
        (1 / 2 : ℝ) * D_pos ^ (2 / 3 : ℝ) * G ^ (-(7 / 3 : ℝ)) * G_F' *
          (T : ℝ) ^ (2 / 3 : ℝ) := by
    have heq :
        (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) * D_pos ^ (2 / 3 : ℝ) *
            G ^ (-(10 / 3 : ℝ)) * (G * G_F') =
          ((1 / 2 : ℝ) * D_pos ^ (2 / 3 : ℝ) * G ^ (-(7 / 3 : ℝ)) * G_F') *
            (T : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 3 : ℝ) * D_pos ^ (2 / 3 : ℝ) *
            G ^ (-(10 / 3 : ℝ)) * (G * G_F')
            = (1 / 2 : ℝ) * D_pos ^ (2 / 3 : ℝ) * (G ^ (-(10 / 3 : ℝ)) * G) * G_F' *
                (T : ℝ) ^ (1 / 3 : ℝ) := by ring
        _ = ((1 / 2 : ℝ) * D_pos ^ (2 / 3 : ℝ) * G ^ (-(7 / 3 : ℝ)) * G_F') *
              (T : ℝ) ^ (1 / 3 : ℝ) := by rw [hG2]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hT_le (by positivity)
  have hcomb : C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) =
      4 * D_pos ^ (1 / 3 : ℝ) * G ^ (13 / 3 : ℝ) * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) +
        (1 / 2 : ℝ) * D_pos ^ (2 / 3 : ℝ) * G ^ (-(7 / 3 : ℝ)) * G_F' *
          (T : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [C_reg]; ring
  linarith

/-- Direct implicit OMD regret bound for a `C³` reparameterization `q` with diagonal invertible
Fréchet derivative on an open product box `{u | ∀ i, u i ∈ I' i}` of open convex intervals
containing nonempty compact convex `K'` with convex compact image `q '' K'`: there exist
geometry-only constants `c_η > 0` and `C_reg > 0` such that for every `0 < T`, `0 < G_F'`,
`u₁ ∈ K'`, and loss sequence `f` convex and differentiable on `q '' K'` with
`‖gradient (fun z ↦ f t (q z)) u‖ ≤ G_F'` on `K'`, running `reparamOgdSeq` directly on `(K', q, f)`
with step size `η = c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))` achieves regret at most
`C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem implicit_omd_regret_of_diagonal_diffeo
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'ne : K'.Nonempty) (hK'comp : IsCompact K')
    (hK'conv : Convex ℝ K') {I' : Fin d → Set ℝ} (hI'open : ∀ i, IsOpen (I' i))
    (hI'conv : ∀ i, Convex ℝ (I' i)) (hK'I' : ∀ u ∈ K', ∀ i, u i ∈ I' i)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 3 q {u | ∀ i, u i ∈ I' i})
    (hq_diag : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j, i ≠ j → (fderiv ℝ q u (EuclideanSpace.single j 1)) i = 0)
    (hq_diag_ne : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i, (fderiv ℝ q u (EuclideanSpace.single i 1)) i ≠ 0)
    (himg_conv : Convex ℝ (q '' K')) (himg_comp : IsCompact (q '' K')) :
    ∃ (c_η C_reg : ℝ), 0 < c_η ∧ 0 < C_reg ∧
      ∀ {T : ℕ}, 0 < T → ∀ {G_F' : ℝ}, 0 < G_F' →
        ∀ {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ},
          (∀ t < T, ConvexOn ℝ (q '' K') (f t)) →
          (∀ t < T, ∀ x ∈ q '' K', DifferentiableAt ℝ (f t) x) →
          (∀ t < T, ∀ u ∈ K', ‖gradient (fun z ↦ f t (q z)) u‖ ≤ G_F') →
          ∀ {u₁ : EuclideanSpace ℝ (Fin d)}, u₁ ∈ K' →
            ocoRegret K' (fun t u ↦ f t (q u)) T
                (reparamOgdSeq K' q f (c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))) u₁) ≤
              C_reg * G_F' * (T : ℝ) ^ (2 / 3 : ℝ) := by
  let D := DiagonalReparam.of_diagonal_fderiv hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
    hq_cd hq_diag hq_diag_ne himg_conv himg_comp
  have hDK' : D.K' = K' :=
    DiagonalReparam.of_diagonal_fderiv_K' hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
      hq_cd hq_diag hq_diag_ne himg_conv himg_comp
  have hDI' : D.I' = I' :=
    DiagonalReparam.of_diagonal_fderiv_I' hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
      hq_cd hq_diag hq_diag_ne himg_conv himg_comp
  have hDbox : D.boxDomain = {u | ∀ i, u i ∈ I' i} := by rw [D.boxDomain_def, hDI']
  have hDq_eq : EqOn D.q q {u | ∀ i, u i ∈ I' i} :=
    DiagonalReparam.of_diagonal_fderiv_q_eqOn hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
      hq_cd hq_diag hq_diag_ne himg_conv himg_comp
  have himg_eq : D.q '' D.K' = q '' K' := by
    rw [hDK']
    exact image_congr (fun u hu ↦ hDq_eq (hK'I' u hu))
  have hgrad_eq : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      ∀ u ∈ K', gradient (fun z ↦ g (D.q z)) u = gradient (fun z ↦ g (q z)) u := by
    intro g u hu
    have hev : (fun z ↦ g (D.q z)) =ᶠ[𝓝 u] (fun z ↦ g (q z)) := by
      have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ I' i}) := by
        simpa only [← hDbox] using D.isOpen_boxDomain
      filter_upwards [hopen.mem_nhds (hK'I' u hu)] with z hz
      exact congrArg g (hDq_eq hz)
    simp only [gradient, hev.fderiv_eq]
  obtain ⟨c_η, C_reg, hc_η, hC_reg, hreg⟩ := implicit_omd_regret_le D
  refine ⟨c_η, C_reg, hc_η, hC_reg, ?_⟩
  intro T hT G_F' hGF' f hf_conv hf_diff hf_grad_le u₁ hu₁
  have hseq_eq : ∀ η : ℝ, reparamOgdSeq D.K' D.q f η u₁ = reparamOgdSeq K' q f η u₁ := by
    intro η
    have hmem : ∀ n : ℕ, reparamOgdSeq K' q f η u₁ n ∈ K' :=
      reparamOgdSeq_mem hK'ne hK'comp.isClosed hK'conv q f η hu₁
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [reparamOgdSeq_succ, reparamOgdSeq_succ, ih, hDK', ogdStep_def, ogdStep_def,
        hgrad_eq (f n) _ (hmem n)]
  have hoco_eq : ∀ (uSeq : ℕ → EuclideanSpace ℝ (Fin d)),
      (∀ t < T, uSeq t ∈ K') →
        ocoRegret D.K' (fun t u ↦ f t (D.q u)) T uSeq =
          ocoRegret K' (fun t u ↦ f t (q u)) T uSeq := by
    intro uSeq huSeq
    simp only [ocoRegret_def, hDK']
    have hsum_act : (∑ t : Fin T, f t (D.q (uSeq t))) = ∑ t : Fin T, f t (q (uSeq t)) :=
      Finset.sum_congr rfl fun t _ ↦ congrArg (f t) (hDq_eq (hK'I' _ (huSeq t.1 t.2)))
    have hsum_img :
        ((fun u ↦ ∑ t : Fin T, f t (D.q u)) '' K') =
          ((fun u ↦ ∑ t : Fin T, f t (q u)) '' K') :=
      image_congr fun u hu ↦ Finset.sum_congr rfl fun t _ ↦ congrArg (f t) (hDq_eq (hK'I' u hu))
    rw [hsum_act, hsum_img]
  set η := c_η * G_F'⁻¹ * (T : ℝ) ^ (-(2 / 3 : ℝ))
  have hmem_η : ∀ t < T, reparamOgdSeq D.K' D.q f η u₁ t ∈ K' := by
    intro t _
    rw [hseq_eq]
    exact reparamOgdSeq_mem hK'ne hK'comp.isClosed hK'conv q f η hu₁ t
  rw [← hseq_eq η, ← hoco_eq _ hmem_η]
  exact hreg hT hGF' (himg_eq ▸ hf_conv) (himg_eq ▸ hf_diff)
    (fun t ht u hu ↦ by
      have huK' : u ∈ K' := hDK' ▸ hu
      rw [hgrad_eq (f t) u huK']; exact hf_grad_le t ht u huK')
    (hDK'.symm ▸ hu₁)

end ImplicitOMDRegret

end Papers.arxiv_2205_15235
