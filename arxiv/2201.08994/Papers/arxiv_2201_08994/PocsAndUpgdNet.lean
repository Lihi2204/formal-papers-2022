module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiwen He, Shaowen Xiong, Zhenyu An, Wei
   Zhang, Yongming Huang, Yaoxue Zhang, "An Unsupervised Deep Unrolling Framework for
   Constrained Optimization Problems in Wireless Networks", arXiv:2201.08994 (v1),
   https://arxiv.org/abs/2201.08994. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# POCS Projection and Unrolled PGD Network (UPGDNet)

Formalizes the Projection Onto Convex Sets (POCS) operator, the single-step Unrolled Projection
Gradient Descent Network (UPGDNet) update, the multi-task primal-dual loss function, and the
dual multiplier update from Section II of He et al. (`arXiv:2201.08994v1`).

## Main declarations

- `Papers.arxiv_2201_08994.euclidSqNorm`: squared Euclidean norm `∑ i, (x i) ^ 2` on `Fin d → ℝ`.
- `Papers.arxiv_2201_08994.pocsProj`: general POCS projection onto `{x : ℏ(x) ≤ ξ}`.
- `Papers.arxiv_2201_08994.pocsHalfspaceProj`: exact Euclidean half-space POCS projection.
- `Papers.arxiv_2201_08994.pocsHalfspaceProj_feasible`: half-space feasibility after projection.
- `Papers.arxiv_2201_08994.pocsHalfspaceProj_idempotent`: idempotence of half-space POCS.
- `Papers.arxiv_2201_08994.pocsHalfspaceProj_perm_equivariant`: permutation equivariance.
- `Papers.arxiv_2201_08994.composePocs`: sequential composition of POCS projections.
- `Papers.arxiv_2201_08994.upgdNetStep`: one-step UPGDNet update (Algorithm 1).
- `Papers.arxiv_2201_08994.multiTaskLoss`: multi-task primal-dual loss function.
- `Papers.arxiv_2201_08994.multiTaskLoss_ge_amgm`: AM–GM lower bound on `multiTaskLoss`.
- `Papers.arxiv_2201_08994.dualMultiplierUpdate`: projected gradient-ascent dual update.

## Source correspondence

- `uRLLCUnfolding-v16-_OneColumn_.tex`: Equations (4), (5), (6), Algorithm 1, and Algorithm 2
  line 10 (`arXiv:2201.08994v1`).
-/

public section

namespace Papers.arxiv_2201_08994

open Finset Matrix

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)^2` on `Fin d → ℝ`. -/
@[expose] def euclidSqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

lemma euclidSqNorm_def {d : ℕ} (x : Fin d → ℝ) :
    euclidSqNorm x = ∑ i : Fin d, (x i) ^ 2 := rfl

lemma euclidSqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclidSqNorm x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma euclidSqNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    euclidSqNorm x = 0 ↔ x = 0 := by
  rw [euclidSqNorm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

lemma euclidSqNorm_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < euclidSqNorm x := by
  refine lt_of_le_of_ne (euclidSqNorm_nonneg x) ?_
  rw [ne_eq, eq_comm, euclidSqNorm_eq_zero_iff]
  exact hx

lemma euclidSqNorm_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    euclidSqNorm (x ∘ σ) = euclidSqNorm x := by
  simp only [euclidSqNorm_def, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i ↦ (x i) ^ 2)

lemma dotProduct_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (a x : Fin d → ℝ) :
    dotProduct (a ∘ σ) (x ∘ σ) = dotProduct a x := by
  simp only [dotProduct, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i ↦ a i * x i)

/-- General Projection Onto Convex Sets (POCS) operator onto `{x : ℏ(x) ≤ ξ}` using first-order
linearization with gradient `gradHbar`. -/
@[expose] noncomputable def pocsProj {d : ℕ} (hbar : (Fin d → ℝ) → ℝ)
    (gradHbar : (Fin d → ℝ) → (Fin d → ℝ)) (xi : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  if hbar x ≤ xi then x
  else fun i ↦ x i + (xi - hbar x) / euclidSqNorm (gradHbar x) * gradHbar x i

lemma pocsProj_of_le {d : ℕ} {hbar : (Fin d → ℝ) → ℝ}
    {gradHbar : (Fin d → ℝ) → (Fin d → ℝ)} {xi : ℝ} {x : Fin d → ℝ}
    (h : hbar x ≤ xi) : pocsProj hbar gradHbar xi x = x :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

lemma pocsProj_of_gt {d : ℕ} {hbar : (Fin d → ℝ) → ℝ}
    {gradHbar : (Fin d → ℝ) → (Fin d → ℝ)} {xi : ℝ} {x : Fin d → ℝ}
    (h : xi < hbar x) :
    pocsProj hbar gradHbar xi x =
      fun i ↦ x i + (xi - hbar x) / euclidSqNorm (gradHbar x) * gradHbar x i :=
  ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)

/-- Exact Euclidean half-space POCS projection onto `{x : dotProduct a x ≤ xi}`. -/
@[expose] noncomputable def pocsHalfspaceProj {d : ℕ} (a : Fin d → ℝ) (xi : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  pocsProj (dotProduct a) (fun _ ↦ a) xi x

lemma pocsHalfspaceProj_eq_pocsProj {d : ℕ} (a : Fin d → ℝ) (xi : ℝ) (x : Fin d → ℝ) :
    pocsHalfspaceProj a xi x = pocsProj (dotProduct a) (fun _ ↦ a) xi x := rfl

lemma pocsHalfspaceProj_of_le {d : ℕ} {a : Fin d → ℝ} {xi : ℝ} {x : Fin d → ℝ}
    (h : dotProduct a x ≤ xi) : pocsHalfspaceProj a xi x = x :=
  pocsProj_of_le h

lemma pocsHalfspaceProj_of_gt {d : ℕ} {a : Fin d → ℝ} {xi : ℝ} {x : Fin d → ℝ}
    (h : xi < dotProduct a x) :
    pocsHalfspaceProj a xi x =
      fun i ↦ x i + (xi - dotProduct a x) / euclidSqNorm a * a i :=
  pocsProj_of_gt h

/-- When `a ≠ 0` and `xi < dotProduct a x`, `pocsHalfspaceProj a xi x` lands on the boundary
hyperplane `dotProduct a y = xi`. -/
theorem pocsHalfspaceProj_eq_on_violated {d : ℕ} {a : Fin d → ℝ} (ha : a ≠ 0)
    {xi : ℝ} {x : Fin d → ℝ} (hx : xi < dotProduct a x) :
    dotProduct a (pocsHalfspaceProj a xi x) = xi := by
  rw [pocsHalfspaceProj_of_gt hx]
  have hnorm : euclidSqNorm a ≠ 0 := ne_of_gt (euclidSqNorm_pos_of_ne_zero ha)
  calc
    dotProduct a (fun i ↦ x i + (xi - dotProduct a x) / euclidSqNorm a * a i)
      = ∑ i : Fin d, (a i * x i + (xi - dotProduct a x) / euclidSqNorm a * (a i ^ 2)) := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = dotProduct a x + (xi - dotProduct a x) / euclidSqNorm a * euclidSqNorm a := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct, euclidSqNorm_def]
    _ = xi := by
          rw [div_mul_cancel₀ _ hnorm]
          ring

/-- For any nonzero normal vector `a`, the half-space POCS projection always satisfies the linear
inequality `dotProduct a (pocsHalfspaceProj a xi x) ≤ xi`. -/
theorem pocsHalfspaceProj_feasible {d : ℕ} {a : Fin d → ℝ} (ha : a ≠ 0)
    (xi : ℝ) (x : Fin d → ℝ) :
    dotProduct a (pocsHalfspaceProj a xi x) ≤ xi := by
  by_cases h : dotProduct a x ≤ xi
  · rwa [pocsHalfspaceProj_of_le h]
  · exact le_of_eq (pocsHalfspaceProj_eq_on_violated ha (not_le.mp h))

/-- Half-space POCS projection is idempotent for any nonzero normal vector `a`. -/
theorem pocsHalfspaceProj_idempotent {d : ℕ} {a : Fin d → ℝ} (ha : a ≠ 0)
    (xi : ℝ) (x : Fin d → ℝ) :
    pocsHalfspaceProj a xi (pocsHalfspaceProj a xi x) = pocsHalfspaceProj a xi x :=
  pocsHalfspaceProj_of_le (pocsHalfspaceProj_feasible ha xi x)

/-- Coordinate upper-bound POCS projection (`x k ≤ u`) clamps the `k`-th coordinate to
`min (x k) u` and leaves all other coordinates unchanged. -/
theorem pocsHalfspaceProj_coordUpper {d : ℕ} (k : Fin d) (u : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    pocsHalfspaceProj (Pi.single k 1) u x j = if j = k then min (x k) u else x j := by
  have hdot : dotProduct (Pi.single k (1 : ℝ)) x = x k := by
    simp [dotProduct, Pi.single_apply]
  have hnorm : euclidSqNorm (Pi.single k (1 : ℝ)) = 1 := by
    simp [euclidSqNorm_def, Pi.single_apply]
  by_cases hle : x k ≤ u
  · have hle' : dotProduct (Pi.single k (1 : ℝ)) x ≤ u := by rwa [hdot]
    rw [pocsHalfspaceProj_of_le hle']
    split_ifs with hjk
    · subst hjk
      exact (min_eq_left hle).symm
    · rfl
  · have hgt : u < dotProduct (Pi.single k (1 : ℝ)) x := by
      rw [hdot]
      exact not_le.mp hle
    rw [pocsHalfspaceProj_of_gt hgt]
    simp only [hdot, hnorm, div_one, Pi.single_apply]
    split_ifs with hjk
    · subst hjk
      simp only [mul_one]
      rw [min_eq_right (le_of_lt (not_le.mp hle))]
      ring
    · simp

/-- Coordinate lower-bound POCS projection (`l ≤ x k`, written `-x k ≤ -l`) clamps the `k`-th
coordinate to `max (x k) l` and leaves all other coordinates unchanged. -/
theorem pocsHalfspaceProj_coordLower {d : ℕ} (k : Fin d) (l : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    pocsHalfspaceProj (Pi.single k (-1)) (-l) x j = if j = k then max (x k) l else x j := by
  have hdot : dotProduct (Pi.single k (-1 : ℝ)) x = -x k := by
    simp [dotProduct, Pi.single_apply]
  have hnorm : euclidSqNorm (Pi.single k (-1 : ℝ)) = 1 := by
    simp [euclidSqNorm_def, Pi.single_apply]
  by_cases hle : l ≤ x k
  · have hle' : dotProduct (Pi.single k (-1 : ℝ)) x ≤ -l := by
      rw [hdot]
      linarith
    rw [pocsHalfspaceProj_of_le hle']
    split_ifs with hjk
    · subst hjk
      exact (max_eq_left hle).symm
    · rfl
  · have hgt : -l < dotProduct (Pi.single k (-1 : ℝ)) x := by
      rw [hdot]
      linarith
    rw [pocsHalfspaceProj_of_gt hgt]
    simp only [hdot, hnorm, div_one, Pi.single_apply]
    split_ifs with hjk
    · subst hjk
      rw [max_eq_right (le_of_lt (not_le.mp hle))]
      ring
    · simp

/-- Sum upper-bound POCS projection (`∑ i, x i ≤ P`) shifts each entry uniformly by
`(P - ∑ i, x i) / d` when the budget is exceeded. -/
theorem pocsHalfspaceProj_sumUpper {d : ℕ} (P : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    pocsHalfspaceProj (fun _ ↦ 1) P x j =
      if ∑ i : Fin d, x i ≤ P then x j else x j + (P - ∑ i : Fin d, x i) / (d : ℝ) := by
  have hdot : dotProduct (fun _ : Fin d ↦ (1 : ℝ)) x = ∑ i : Fin d, x i := by
    simp [dotProduct]
  have hnorm : euclidSqNorm (fun _ : Fin d ↦ (1 : ℝ)) = (d : ℝ) := by
    simp [euclidSqNorm_def]
  by_cases hle : ∑ i : Fin d, x i ≤ P
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), pocsHalfspaceProj_of_le (by rwa [hdot])]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
      pocsHalfspaceProj_of_gt (by rw [hdot]; exact not_le.mp hle)]
    simp [hdot, hnorm]

/-- Half-space POCS projection is equivariant under simultaneous coordinate permutation of the
normal vector `a` and point `x`. -/
theorem pocsHalfspaceProj_perm_equivariant {d : ℕ} (σ : Equiv.Perm (Fin d))
    (a : Fin d → ℝ) (xi : ℝ) (x : Fin d → ℝ) :
    pocsHalfspaceProj (a ∘ σ) xi (x ∘ σ) = pocsHalfspaceProj a xi x ∘ σ := by
  have hdot : dotProduct (a ∘ σ) (x ∘ σ) = dotProduct a x := dotProduct_comp_perm σ a x
  have hnorm : euclidSqNorm (a ∘ σ) = euclidSqNorm a := euclidSqNorm_comp_perm σ a
  by_cases hle : dotProduct a x ≤ xi
  · rw [pocsHalfspaceProj_of_le (by rwa [hdot]), pocsHalfspaceProj_of_le hle]
  · have hgt : xi < dotProduct a x := not_le.mp hle
    rw [pocsHalfspaceProj_of_gt (by rwa [hdot]), pocsHalfspaceProj_of_gt hgt]
    ext i
    simp [hdot, hnorm]

/-- Sequential composition of a list of POCS projection operators `Π_{C_{N_h}} ⋯ Π_{C_1}(x)`. -/
@[expose] def composePocs {d : ℕ} (projs : List ((Fin d → ℝ) → (Fin d → ℝ))) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  projs.foldl (fun acc proj ↦ proj acc) x

@[simp]
lemma composePocs_nil {d : ℕ} (x : Fin d → ℝ) :
    composePocs ([] : List ((Fin d → ℝ) → (Fin d → ℝ))) x = x := rfl

@[simp]
lemma composePocs_cons {d : ℕ} (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (projs : List ((Fin d → ℝ) → (Fin d → ℝ))) (x : Fin d → ℝ) :
    composePocs (proj :: projs) x = composePocs projs (proj x) := rfl

/-- If every projector in `projs` commutes with coordinate permutation `σ`, then `composePocs projs`
is permutation equivariant. -/
theorem composePocs_perm_equivariant {d : ℕ} (σ : Equiv.Perm (Fin d))
    (projs : List ((Fin d → ℝ) → (Fin d → ℝ)))
    (hprojs : ∀ proj ∈ projs, ∀ x : Fin d → ℝ, proj (x ∘ σ) = proj x ∘ σ)
    (x : Fin d → ℝ) :
    composePocs projs (x ∘ σ) = composePocs projs x ∘ σ := by
  induction projs generalizing x with
  | nil => rfl
  | cons proj rest ih =>
      simp only [composePocs_cons]
      rw [hprojs proj List.mem_cons_self x]
      exact ih (fun p hp ↦ hprojs p (List.mem_cons_of_mem proj hp)) (proj x)

/-- Single-step Unrolled PGD Network (UPGDNet) update:
1. `xHat = x0 - eta * gradF x0`
2. `xTilde = xHat + xBar`
3. `xStar = composePocs projs xTilde`. -/
@[expose] def upgdNetStep {d : ℕ} (gradF : (Fin d → ℝ) → (Fin d → ℝ)) (eta : ℝ)
    (xBar : Fin d → ℝ) (projs : List ((Fin d → ℝ) → (Fin d → ℝ)))
    (x0 : Fin d → ℝ) : Fin d → ℝ :=
  let xHat : Fin d → ℝ := fun i ↦ x0 i - eta * gradF x0 i
  let xTilde : Fin d → ℝ := fun i ↦ xHat i + xBar i
  composePocs projs xTilde

lemma upgdNetStep_def {d : ℕ} (gradF : (Fin d → ℝ) → (Fin d → ℝ)) (eta : ℝ)
    (xBar : Fin d → ℝ) (projs : List ((Fin d → ℝ) → (Fin d → ℝ)))
    (x0 : Fin d → ℝ) :
    upgdNetStep gradF eta xBar projs x0 =
      composePocs projs (fun i ↦ (x0 i - eta * gradF x0 i) + xBar i) := rfl

/-- Permutation equivariance of `upgdNetStep` when `gradF` and `projs` commute with `σ` and the
perturbation vector permutes as `xBar ∘ σ`. -/
theorem upgdNetStep_perm_equivariant {d : ℕ} (σ : Equiv.Perm (Fin d))
    (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (hgrad : ∀ x : Fin d → ℝ, gradF (x ∘ σ) = gradF x ∘ σ)
    (eta : ℝ) (xBar : Fin d → ℝ)
    (projs : List ((Fin d → ℝ) → (Fin d → ℝ)))
    (hprojs : ∀ proj ∈ projs, ∀ x : Fin d → ℝ, proj (x ∘ σ) = proj x ∘ σ)
    (x0 : Fin d → ℝ) :
    upgdNetStep gradF eta (xBar ∘ σ) projs (x0 ∘ σ) =
      upgdNetStep gradF eta xBar projs x0 ∘ σ := by
  simp only [upgdNetStep_def]
  have hstep :
      (fun i ↦ ((x0 ∘ σ) i - eta * gradF (x0 ∘ σ) i) + (xBar ∘ σ) i) =
        (fun i ↦ (x0 i - eta * gradF x0 i) + xBar i) ∘ σ := by
    ext i
    have hg : gradF (x0 ∘ σ) i = gradF x0 (σ i) := congr_fun (hgrad x0) i
    simp [hg]
  rw [hstep]
  exact composePocs_perm_equivariant σ projs hprojs _

/-- Multi-task primal-dual loss function `\mathcal{L}^{(\ell)}` with learnable log-variance
scale parameters `(s₁, s₂)`. -/
@[expose] noncomputable def multiTaskLoss (loss1 loss2 s1 s2 : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * s1) * loss1 + Real.exp (-(1 / 2 : ℝ) * s2) * loss2 +
    Real.exp ((1 / 2 : ℝ) * s1) + Real.exp ((1 / 2 : ℝ) * s2)

lemma multiTaskLoss_def (loss1 loss2 s1 s2 : ℝ) :
    multiTaskLoss loss1 loss2 s1 s2 =
      Real.exp (-(1 / 2 : ℝ) * s1) * loss1 + Real.exp (-(1 / 2 : ℝ) * s2) * loss2 +
        Real.exp ((1 / 2 : ℝ) * s1) + Real.exp ((1 / 2 : ℝ) * s2) := rfl

private lemma exp_neg_mul_add_exp_ge_two_sqrt {L : ℝ} (hL : 0 ≤ L) (s : ℝ) :
    2 * Real.sqrt L ≤ Real.exp (-(1 / 2 : ℝ) * s) * L + Real.exp ((1 / 2 : ℝ) * s) := by
  have ha : 0 ≤ Real.exp (-(1 / 2 : ℝ) * s) * L :=
    mul_nonneg (Real.exp_nonneg _) hL
  have hb : 0 ≤ Real.exp ((1 / 2 : ℝ) * s) := Real.exp_nonneg _
  have hsq : 0 ≤ (Real.sqrt (Real.exp (-(1 / 2 : ℝ) * s) * L) -
      Real.sqrt (Real.exp ((1 / 2 : ℝ) * s))) ^ 2 := sq_nonneg _
  have hprod :
      Real.sqrt (Real.exp (-(1 / 2 : ℝ) * s) * L) *
        Real.sqrt (Real.exp ((1 / 2 : ℝ) * s)) = Real.sqrt L := by
    rw [← Real.sqrt_mul ha, mul_right_comm, ← Real.exp_add]
    have hzero : -(1 / 2 : ℝ) * s + (1 / 2 : ℝ) * s = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hsq_expand :
      (Real.sqrt (Real.exp (-(1 / 2 : ℝ) * s) * L) -
        Real.sqrt (Real.exp ((1 / 2 : ℝ) * s))) ^ 2 =
      Real.exp (-(1 / 2 : ℝ) * s) * L + Real.exp ((1 / 2 : ℝ) * s) - 2 * Real.sqrt L := by
    calc
      (Real.sqrt (Real.exp (-(1 / 2 : ℝ) * s) * L) -
          Real.sqrt (Real.exp ((1 / 2 : ℝ) * s))) ^ 2
        = Real.sqrt (Real.exp (-(1 / 2 : ℝ) * s) * L) ^ 2 +
            Real.sqrt (Real.exp ((1 / 2 : ℝ) * s)) ^ 2 -
            2 * (Real.sqrt (Real.exp (-(1 / 2 : ℝ) * s) * L) *
              Real.sqrt (Real.exp ((1 / 2 : ℝ) * s))) := by ring
      _ = Real.exp (-(1 / 2 : ℝ) * s) * L + Real.exp ((1 / 2 : ℝ) * s) - 2 * Real.sqrt L := by
            rw [Real.sq_sqrt ha, Real.sq_sqrt hb, hprod]
  linarith

/-- AM–GM lower bound on `multiTaskLoss`: whenever `0 ≤ loss1` and `0 ≤ loss2`,
`2 * √loss1 + 2 * √loss2 ≤ multiTaskLoss loss1 loss2 s1 s2`. -/
theorem multiTaskLoss_ge_amgm {loss1 loss2 : ℝ} (h1 : 0 ≤ loss1) (h2 : 0 ≤ loss2)
    (s1 s2 : ℝ) :
    2 * Real.sqrt loss1 + 2 * Real.sqrt loss2 ≤ multiTaskLoss loss1 loss2 s1 s2 := by
  have hb1 := exp_neg_mul_add_exp_ge_two_sqrt h1 s1
  have hb2 := exp_neg_mul_add_exp_ge_two_sqrt h2 s2
  rw [multiTaskLoss_def]
  linarith

/-- Nonnegativity of `multiTaskLoss` whenever `0 ≤ loss1` and `0 ≤ loss2`. -/
theorem multiTaskLoss_nonneg {loss1 loss2 : ℝ} (h1 : 0 ≤ loss1) (h2 : 0 ≤ loss2)
    (s1 s2 : ℝ) :
    0 ≤ multiTaskLoss loss1 loss2 s1 s2 := by
  have h1' : 0 ≤ 2 * Real.sqrt loss1 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h2' : 0 ≤ 2 * Real.sqrt loss2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  linarith [multiTaskLoss_ge_amgm h1 h2 s1 s2]

/-- Projected gradient-ascent dual multiplier update
`λ_i^{(ℓ+1)} = λ_i^{(ℓ)} + ε_λ [𝔼_θ{g_i(x_ℓ; θ)}]⁺`. -/
@[expose] def dualMultiplierUpdate {Ng : ℕ} (lambda : Fin Ng → ℝ) (epsLambda : ℝ)
    (expectedViolation : Fin Ng → ℝ) : Fin Ng → ℝ :=
  fun i ↦ lambda i + epsLambda * max (expectedViolation i) 0

lemma dualMultiplierUpdate_nonneg {Ng : ℕ} {lambda : Fin Ng → ℝ}
    (hlam : ∀ i, 0 ≤ lambda i) {epsLambda : ℝ} (heps : 0 ≤ epsLambda)
    (expectedViolation : Fin Ng → ℝ) (i : Fin Ng) :
    0 ≤ dualMultiplierUpdate lambda epsLambda expectedViolation i := by
  dsimp [dualMultiplierUpdate]
  exact add_nonneg (hlam i) (mul_nonneg heps (le_max_right _ _))

lemma dualMultiplierUpdate_eq_of_feasible {Ng : ℕ} (lambda : Fin Ng → ℝ) (epsLambda : ℝ)
    {expectedViolation : Fin Ng → ℝ} {i : Fin Ng} (hfeas : expectedViolation i ≤ 0) :
    dualMultiplierUpdate lambda epsLambda expectedViolation i = lambda i := by
  simp [dualMultiplierUpdate, max_eq_right hfeas]

end Papers.arxiv_2201_08994
