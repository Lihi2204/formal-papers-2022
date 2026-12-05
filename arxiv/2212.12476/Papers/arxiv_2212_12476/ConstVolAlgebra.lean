module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.Defs

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Constant-Volatility Lie Bracket Commutator Table

Formalization of the constant-volatility (`f(y) = f₀ = const`) 6-dimensional Lie symmetry algebra
commutator table (`main.tex:198-214`) of L.N. Bakirova, M.A. Shurygina, and V.V. Shurygin, jr.,
*Symmetries of the Black-Scholes-Merton equation for European options* (`arXiv:2212.12476v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Pairwise Lie brackets `bsmX1_lieBracket_bsmX2`, `bsmX1_lieBracket_bsmX3`,
  `bsmX2_lieBracket_bsmX3`, `bsmX1_lieBracket_bsmConstX4`, `bsmX1_lieBracket_bsmConstX5_apply`,
  `bsmX1_lieBracket_bsmConstX6`, `bsmX2_lieBracket_bsmConstX4`,
  `bsmX2_lieBracket_bsmConstX5_apply`, `bsmX2_lieBracket_bsmConstX6`,
  `bsmX3_lieBracket_bsmConstX4`, `bsmX3_lieBracket_bsmConstX5_apply`,
  `bsmX3_lieBracket_bsmConstX6`, `bsmConstX4_lieBracket_bsmConstX5_apply`,
  `bsmConstX4_lieBracket_bsmConstX6`, `bsmConstX5_lieBracket_bsmConstX6_apply`.
- Combined commutator table `bsmConstVol_lieBracket_table`.

## Source correspondence

`main.tex` (`arXiv:2212.12476v1`, Subsection 2.1, lines 198–214):
- Commutator table (`main.tex:198-214`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2212_12476

open Manifold
open ScalarPdeVectorField (lieBracket_xi_eq_coord_sum lieBracket_eta_eq_coord_sum
  actionBase_eq_coord_sum actionBase_const)

/-! ### Private directional-derivative and differentiability helpers -/

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [left; (right; left); (right; right)] <;> rfl

private lemma hasSpatialDeriv_coord (j k : Fin 3) (z : Fin 3 → ℝ) :
    HasSpatialDerivAt j (fun w : Fin 3 → ℝ ↦ w k) (if k = j then 1 else 0) z := by
  rcases fin3_eq j with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ↓reduceIte]
  · exact hasSpatialDerivAt_coord_self 0 z
  · exact hasSpatialDerivAt_coord_ne 1 (by decide) z
  · exact hasSpatialDerivAt_coord_ne 2 (by decide) z
  · exact hasSpatialDerivAt_coord_ne 0 (by decide) z
  · exact hasSpatialDerivAt_coord_self 1 z
  · exact hasSpatialDerivAt_coord_ne 2 (by decide) z
  · exact hasSpatialDerivAt_coord_ne 0 (by decide) z
  · exact hasSpatialDerivAt_coord_ne 1 (by decide) z
  · exact hasSpatialDerivAt_coord_self 2 z

private lemma indepPartial_time_mul_x {g : ℝ → ℝ} (j : Fin 3) (z : Fin 3 → ℝ) (u : ℝ)
    {dg : ℝ} (hg : HasDerivAt g dg (z 2)) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦ g (q.1 2) * q.1 0) z u =
      (if j = 2 then dg * z 0 else 0) + (if j = 0 then g (z 2) else 0) := by
  have hd := ((hasSpatialDeriv_coord j 2 z).comp_real hg).mul (hasSpatialDeriv_coord j 0 z)
  rw [indepPartial_of_hasSpatialDerivAt hd]
  rcases fin3_eq j with rfl | rfl | rfl <;> simp

private lemma indepPartial_time_only {g : ℝ → ℝ} (j : Fin 3) (z : Fin 3 → ℝ) (u : ℝ)
    {dg : ℝ} (hg : HasDerivAt g dg (z 2)) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦ g (q.1 2)) z u =
      if j = 2 then dg else 0 := by
  have hd := (hasSpatialDeriv_coord j 2 z).comp_real hg
  rw [indepPartial_of_hasSpatialDerivAt hd]
  rcases fin3_eq j with rfl | rfl | rfl <;> simp

private lemma indepPartial_x2_xi (j i : Fin 3) (z : Fin 3 → ℝ) (u : ℝ) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦ bsmX2.xi q.1 q.2 i) z u =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  rcases fin3_eq i with rfl | rfl | rfl
  · have hd := hasSpatialDeriv_coord j 0 z
    have h : indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) z u = if 0 = j then 1 else 0 :=
      indepPartial_of_hasSpatialDerivAt hd
    rcases fin3_eq j with rfl | rfl | rfl <;> simpa [bsmX2_xi] using h
  · simp [bsmX2_xi, indepPartial_const]
  · simp [bsmX2_xi, indepPartial_const]

private lemma indepPartial_x4_xi (alpha : ℝ) (j i : Fin 3) (z : Fin 3 → ℝ) (u : ℝ) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX4 alpha).xi q.1 q.2 i) z u =
      if i = 1 ∧ j = 2 then -alpha * Real.exp (-alpha * z 2) else 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ Real.exp (-alpha * t))
      (-alpha * Real.exp (-alpha * z 2)) (z 2) :=
    (((hasDerivAt_id' (z 2)).const_mul (-alpha)).exp).congr_deriv (by ring)
  have hd := indepPartial_time_only j z u hg
  rcases fin3_eq i with rfl | rfl | rfl
  · simp [bsmConstX4_xi, indepPartial_const]
  · rcases fin3_eq j with rfl | rfl | rfl <;> simpa [bsmConstX4_xi] using hd
  · simp [bsmConstX4_xi, indepPartial_const]

private lemma indepPartial_x5_xi (r ρ alpha beta f₀ : ℝ) (j i : Fin 3) (z : Fin 3 → ℝ)
    (u : ℝ) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦
        (bsmConstX5 r ρ alpha beta f₀).xi q.1 q.2 i) z u =
      if i = 0 then (if j = 2 then f₀ ^ 2 * alpha * z 0 else 0) +
        (if j = 0 then f₀ ^ 2 * (ρ ^ 2 + alpha * z 2) else 0) else 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ f₀ ^ 2 * (ρ ^ 2 + alpha * t)) (f₀ ^ 2 * alpha) (z 2) :=
    ((((hasDerivAt_id' (z 2)).const_mul alpha).const_add (ρ ^ 2)).const_mul
      (f₀ ^ 2)).congr_deriv (by ring)
  rcases fin3_eq i with rfl | rfl | rfl
  · simpa only [bsmConstX5_xi, Matrix.cons_val_zero, ↓reduceIte] using
      indepPartial_time_mul_x j z u hg
  · simp [bsmConstX5_xi, indepPartial_const]
  · simp [bsmConstX5_xi, indepPartial_const]

private lemma indepPartial_x6_xi (r ρ m mu alpha beta f₀ : ℝ) (j i : Fin 3) (z : Fin 3 → ℝ)
    (u : ℝ) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦
        (bsmConstX6 r ρ m mu alpha beta f₀).xi q.1 q.2 i) z u =
      (if i = 0 then
        (if j = 2 then 2 * beta * f₀ ^ 2 * ρ * (alpha * Real.exp (alpha * z 2)) * z 0 else 0) +
          (if j = 0 then 2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * z 2) else 0) else 0) +
      (if i = 1 then
        (if j = 2 then beta ^ 2 * f₀ * (alpha * Real.exp (alpha * z 2)) else 0) else 0) := by
  have hg0 : HasDerivAt (fun t : ℝ ↦ 2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * t))
      (2 * beta * f₀ ^ 2 * ρ * (alpha * Real.exp (alpha * z 2))) (z 2) :=
    ((((hasDerivAt_id' (z 2)).const_mul alpha).exp).const_mul
      (2 * beta * f₀ ^ 2 * ρ)).congr_deriv (by ring)
  have hg1 : HasDerivAt (fun t : ℝ ↦ beta ^ 2 * f₀ * Real.exp (alpha * t))
      (beta ^ 2 * f₀ * (alpha * Real.exp (alpha * z 2))) (z 2) :=
    ((((hasDerivAt_id' (z 2)).const_mul alpha).exp).const_mul (beta ^ 2 * f₀)).congr_deriv
      (by ring)
  rcases fin3_eq i with rfl | rfl | rfl
  · simpa only [bsmConstX6_xi, Matrix.cons_val_zero, ↓reduceIte, zero_ne_one, add_zero] using
      indepPartial_time_mul_x j z u hg0
  · simpa only [bsmConstX6_xi, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      one_ne_zero, ↓reduceIte, zero_add] using indepPartial_time_only j z u hg1
  · simp [bsmConstX6_xi, indepPartial_const]

private lemma depPartial_x2_xi (i : Fin 3) (z : Fin 3 → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ bsmX2.xi q.1 q.2 i) z u = 0 :=
  depPartial_fst_only (fun w ↦ ![w 0, 0, 0] i) z u

private lemma depPartial_x4_xi (alpha : ℝ) (i : Fin 3) (z : Fin 3 → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX4 alpha).xi q.1 q.2 i) z u = 0 :=
  depPartial_fst_only (fun w ↦ ![0, Real.exp (-alpha * w 2), 0] i) z u

private lemma depPartial_x5_xi (r ρ alpha beta f₀ : ℝ) (i : Fin 3) (z : Fin 3 → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX5 r ρ alpha beta f₀).xi q.1 q.2 i) z u =
      0 :=
  depPartial_fst_only
    (fun w ↦ ![f₀ ^ 2 * (ρ ^ 2 + alpha * w 2) * w 0, f₀ * ρ * beta, 0] i) z u

private lemma depPartial_x6_xi (r ρ m mu alpha beta f₀ : ℝ) (i : Fin 3) (z : Fin 3 → ℝ)
    (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦
        (bsmConstX6 r ρ m mu alpha beta f₀).xi q.1 q.2 i) z u = 0 :=
  depPartial_fst_only (fun w ↦ ![2 * beta * f₀ ^ 2 * ρ * Real.exp (alpha * w 2) * w 0,
    beta ^ 2 * f₀ * Real.exp (alpha * w 2), 0] i) z u

private lemma indepPartial_x5_eta (r ρ alpha beta f₀ : ℝ) (j : Fin 3) {z : Fin 3 → ℝ}
    (hz : 0 < z 0) (u : ℝ) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦
        (bsmConstX5 r ρ alpha beta f₀).eta q.1 q.2) z u =
      (if j = 2 then (1 / 2 : ℝ) * alpha * (f₀ ^ 2 - 2 * r) * u else 0) +
        (if j = 0 then alpha * (z 0)⁻¹ * u else 0) := by
  have hlog := (hasSpatialDeriv_coord j 0 z).log hz.ne'
  have h1 := (hasSpatialDeriv_coord j 2 z).mul (hasSpatialDerivAt_const j (f₀ ^ 2 - 2 * r) z)
  have hd := (((h1.add (hlog.const_mul 2)).const_mul ((1 / 2 : ℝ) * alpha)).mul
    (hasSpatialDerivAt_const j u z))
  rw [show (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX5 r ρ alpha beta f₀).eta q.1 q.2) =
    fun q ↦ (1 / 2 : ℝ) * alpha * (q.1 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (q.1 0)) * q.2 from
      funext fun q ↦ bsmConstX5_eta r ρ alpha beta f₀ q.1 q.2]
  rw [indepPartial_of_hasSpatialDerivAt hd]
  rcases fin3_eq j with rfl | rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte] <;> ring

private lemma depPartial_x5_eta (r ρ alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX5 r ρ alpha beta f₀).eta q.1 q.2) z u =
      (1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul
    ((1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)))
  have h : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦
      (bsmConstX5 r ρ alpha beta f₀).eta q.1 q.2) z u =
      (1 / 2 : ℝ) * alpha * (z 2 * (f₀ ^ 2 - 2 * r) + 2 * Real.log (z 0)) * 1 := by
    simpa only [bsmConstX5_eta] using depPartial_of_hasDerivAt hd
  rw [h]; ring

private lemma indepPartial_x6_eta (r ρ m mu alpha beta f₀ : ℝ) (j : Fin 3) (z : Fin 3 → ℝ)
    (u : ℝ) :
    indepPartial j (fun q : (Fin 3 → ℝ) × ℝ ↦
        (bsmConstX6 r ρ m mu alpha beta f₀).eta q.1 q.2) z u =
      (if j = 2 then alpha * (bsmConstX6 r ρ m mu alpha beta f₀).eta z u else 0) +
        (if j = 1 then 2 * alpha * f₀ * Real.exp (alpha * z 2) * u else 0) := by
  have hexp := ((hasSpatialDeriv_coord j 2 z).const_mul alpha).exp
  have hy := (((hasSpatialDerivAt_const j m z).sub (hasSpatialDeriv_coord j 1 z)).const_mul
    (alpha * f₀)).add (hasSpatialDerivAt_const j (beta * ρ * (r - mu)) z)
  have hd := ((hexp.const_mul (-2)).mul hy).mul (hasSpatialDerivAt_const j u z)
  rw [show (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX6 r ρ m mu alpha beta f₀).eta q.1 q.2) =
    fun q ↦ -2 * Real.exp (alpha * q.1 2) *
      (alpha * f₀ * (m - q.1 1) + beta * ρ * (r - mu)) * q.2 from
      funext fun q ↦ bsmConstX6_eta r ρ m mu alpha beta f₀ q.1 q.2]
  rw [indepPartial_of_hasSpatialDerivAt hd, bsmConstX6_eta]
  rcases fin3_eq j with rfl | rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte] <;> ring

private lemma depPartial_x6_eta (r ρ m mu alpha beta f₀ : ℝ) (z : Fin 3 → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX6 r ρ m mu alpha beta f₀).eta q.1 q.2) z u =
      -2 * Real.exp (alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).const_add u).const_mul
    (-2 * Real.exp (alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)))
  have h : depPartial (fun q : (Fin 3 → ℝ) × ℝ ↦
      (bsmConstX6 r ρ m mu alpha beta f₀).eta q.1 q.2) z u =
      -2 * Real.exp (alpha * z 2) * (alpha * f₀ * (m - z 1) + beta * ρ * (r - mu)) * 1 := by
    simpa only [bsmConstX6_eta] using depPartial_of_hasDerivAt hd
  rw [h]; ring

private lemma diffAt_x5_eta (r ρ alpha beta f₀ : ℝ) {p : (Fin 3 → ℝ) × ℝ} (hp : 0 < p.1 0) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
      (bsmConstX5 r ρ alpha beta f₀).eta q.1 q.2) p := by
  have hlog := (Real.differentiableAt_log hp.ne').comp p (diffAt_indep_coord 0 p)
  exact ((differentiableAt_const ((1 / 2 : ℝ) * alpha)).mul
    (((diffAt_indep_coord 2 p).mul (differentiableAt_const (f₀ ^ 2 - 2 * r))).add
      ((differentiableAt_const (2 : ℝ)).mul hlog))).mul (diffAt_dep_snd p)

private lemma diffAt_x6_eta (r ρ m mu alpha beta f₀ : ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
      (bsmConstX6 r ρ m mu alpha beta f₀).eta q.1 q.2) p := by
  have hexp := ((differentiableAt_const alpha).mul (diffAt_indep_coord 2 p)).exp
  exact (((differentiableAt_const (-2 : ℝ)).mul hexp).mul
    (((differentiableAt_const (alpha * f₀)).mul
      ((differentiableAt_const m).sub (diffAt_indep_coord 1 p))).add
      (differentiableAt_const (beta * ρ * (r - mu))))).mul (diffAt_dep_snd p)

private lemma diffAt_x2_xi (i : Fin 3) (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ bsmX2.xi q.1 q.2 i) p := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [bsmX2_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · exact diffAt_indep_coord 0 p
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0

private lemma diffAt_x4_xi (alpha : ℝ) (i : Fin 3) (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ (bsmConstX4 alpha).xi q.1 q.2 i) p := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [bsmConstX4_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · exact differentiableAt_const 0
  · exact ((differentiableAt_const (-alpha)).mul (diffAt_indep_coord 2 p)).exp
  · exact differentiableAt_const 0

private lemma diffAt_x5_xi (r ρ alpha beta f₀ : ℝ) (i : Fin 3) (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
      (bsmConstX5 r ρ alpha beta f₀).xi q.1 q.2 i) p := by
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [bsmConstX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · exact ((differentiableAt_const (f₀ ^ 2)).mul ((differentiableAt_const (ρ ^ 2)).add
      ((differentiableAt_const alpha).mul (diffAt_indep_coord 2 p)))).mul
      (diffAt_indep_coord 0 p)
  · exact differentiableAt_const _
  · exact differentiableAt_const 0

private lemma diffAt_x6_xi (r ρ m mu alpha beta f₀ : ℝ) (i : Fin 3) (p : (Fin 3 → ℝ) × ℝ) :
    DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦
      (bsmConstX6 r ρ m mu alpha beta f₀).xi q.1 q.2 i) p := by
  have hexp := ((differentiableAt_const alpha).mul (diffAt_indep_coord 2 p)).exp
  rcases fin3_eq i with rfl | rfl | rfl <;>
    simp only [bsmConstX6_xi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · exact ((differentiableAt_const (2 * beta * f₀ ^ 2 * ρ)).mul hexp).mul (diffAt_indep_coord 0 p)
  · exact (differentiableAt_const (beta ^ 2 * f₀)).mul hexp
  · exact differentiableAt_const 0

/-! ### Pairwise Lie bracket relations (`main.tex:198-214`) -/

/-- `[X₁, X₂] = 0`. -/
theorem bsmX1_lieBracket_bsmX2 : bsmX1.lieBracket bsmX2 = 0 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _) (diffAt_x2_xi i _)]
    simp only [Fin.sum_univ_three, indepPartial_x2_xi, depPartial_x2_xi]
    simp
  · simp [ScalarPdeVectorField.lieBracket_eta, actionBase_const]

/-- `[X₁, X₃] = 0`. -/
theorem bsmX1_lieBracket_bsmX3 : bsmX1.lieBracket bsmX3 = 0 := by
  ext z u i
  · simp [ScalarPdeVectorField.lieBracket_xi, actionBase_const]
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _) (diffAt_dep_snd _)]
    simp

/-- `[X₂, X₃] = 0`. -/
theorem bsmX2_lieBracket_bsmX3 : bsmX2.lieBracket bsmX3 = 0 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (diffAt_x2_xi i _) (differentiableAt_const _)]
    simp only [Fin.sum_univ_three, depPartial_x2_xi]
    simp
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _) (diffAt_dep_snd _)]
    simp

/-- `[X₁, X₄] = -α X₄`. -/
theorem bsmX1_lieBracket_bsmConstX4 (alpha : ℝ) :
    bsmX1.lieBracket (bsmConstX4 alpha) = (-alpha) • bsmConstX4 alpha := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _) (diffAt_x4_xi alpha i _)]
    simp only [Fin.sum_univ_three, indepPartial_x4_xi, depPartial_x4_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  · simp [ScalarPdeVectorField.lieBracket_eta, actionBase_const]

/-- `[X₁, X₅] = f₀² α X₂ + α ((1/2) f₀² - r) X₃` for `0 < z 0`. -/
theorem bsmX1_lieBracket_bsmConstX5_apply (r ρ alpha beta f₀ : ℝ) {z : Fin 3 → ℝ} (hz : 0 < z 0)
    (u : ℝ) :
    (bsmX1.lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u =
        ((f₀ ^ 2 * alpha) • bsmX2 + (alpha * ((1 / 2 : ℝ) * f₀ ^ 2 - r)) • bsmX3).xi z u ∧
      (bsmX1.lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u =
        ((f₀ ^ 2 * alpha) • bsmX2 + (alpha * ((1 / 2 : ℝ) * f₀ ^ 2 - r)) • bsmX3).eta z u := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _)
      (diffAt_x5_xi r ρ alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x5_xi, depPartial_x5_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _)
      (diffAt_x5_eta r ρ alpha beta f₀ hz)]
    simp only [Fin.sum_univ_three, indepPartial_x5_eta _ _ _ _ _ _ hz]
    simp only [bsmX1_xi, bsmX1_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ScalarPdeVectorField.add_eta,
      ScalarPdeVectorField.smul_eta, bsmX2_eta, bsmX3_eta, indepPartial_const, depPartial_const,
      Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
    ring

/-- `[X₁, X₆] = α X₆`. -/
theorem bsmX1_lieBracket_bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) :
    bsmX1.lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) =
      alpha • bsmConstX6 r ρ m mu alpha beta f₀ := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _)
      (diffAt_x6_xi r ρ m mu alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x6_xi, depPartial_x6_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp <;> ring
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _)
      (diffAt_x6_eta r ρ m mu alpha beta f₀ _)]
    simp only [Fin.sum_univ_three, indepPartial_x6_eta]
    simp only [bsmX1_xi, bsmX1_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ScalarPdeVectorField.smul_eta, indepPartial_const,
      depPartial_const, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, one_mul, add_zero, zero_add,
      sub_zero]

/-- `[X₂, X₄] = 0`. -/
theorem bsmX2_lieBracket_bsmConstX4 (alpha : ℝ) :
    bsmX2.lieBracket (bsmConstX4 alpha) = 0 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (diffAt_x2_xi i _) (diffAt_x4_xi alpha i _)]
    simp only [Fin.sum_univ_three, indepPartial_x2_xi, indepPartial_x4_xi,
      depPartial_x2_xi, depPartial_x4_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  · simp [ScalarPdeVectorField.lieBracket_eta, actionBase_const]

/-- `[X₂, X₅] = α X₃` for `0 < z 0`. -/
theorem bsmX2_lieBracket_bsmConstX5_apply (r ρ alpha beta f₀ : ℝ) {z : Fin 3 → ℝ} (hz : 0 < z 0)
    (u : ℝ) :
    (bsmX2.lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u = (alpha • bsmX3).xi z u ∧
      (bsmX2.lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u = (alpha • bsmX3).eta z u := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [lieBracket_xi_eq_coord_sum i (diffAt_x2_xi i _) (diffAt_x5_xi r ρ alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x2_xi, indepPartial_x5_xi,
      depPartial_x2_xi, depPartial_x5_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp; ring
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _) (diffAt_x5_eta r ρ alpha beta f₀ hz)]
    simp only [Fin.sum_univ_three, indepPartial_x5_eta _ _ _ _ _ _ hz]
    simp only [bsmX2_xi, bsmX2_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, ScalarPdeVectorField.smul_eta, bsmX3_eta,
      indepPartial_const, depPartial_const, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero]
    field_simp [hz.ne']

/-- `[X₂, X₆] = 0`. -/
theorem bsmX2_lieBracket_bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) :
    bsmX2.lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) = 0 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (diffAt_x2_xi i _) (diffAt_x6_xi r ρ m mu alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x2_xi, indepPartial_x6_xi,
      depPartial_x2_xi, depPartial_x6_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp; ring
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _)
      (diffAt_x6_eta r ρ m mu alpha beta f₀ _)]
    simp only [Fin.sum_univ_three, indepPartial_x6_eta]
    simp

/-- `[X₃, X₄] = 0`. -/
theorem bsmX3_lieBracket_bsmConstX4 (alpha : ℝ) :
    bsmX3.lieBracket (bsmConstX4 alpha) = 0 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _) (diffAt_x4_xi alpha i _)]
    simp only [Fin.sum_univ_three, depPartial_x4_xi]
    simp
  · rw [lieBracket_eta_eq_coord_sum (diffAt_dep_snd _) (differentiableAt_const _)]
    simp

/-- `[X₃, X₅] = 0` for `0 < z 0`. -/
theorem bsmX3_lieBracket_bsmConstX5_apply (r ρ alpha beta f₀ : ℝ) {z : Fin 3 → ℝ} (hz : 0 < z 0)
    (u : ℝ) :
    (bsmX3.lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u = 0 ∧
      (bsmX3.lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u = 0 := by
  refine ⟨by
    ext i
    rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _)
      (diffAt_x5_xi r ρ alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, depPartial_x5_xi]
    simp, ?_⟩
  rw [lieBracket_eta_eq_coord_sum (diffAt_dep_snd _) (diffAt_x5_eta r ρ alpha beta f₀ hz)]
  simp only [Fin.sum_univ_three, depPartial_x5_eta]
  simp only [bsmX3_xi, bsmX3_eta, bsmConstX5_eta, Pi.zero_apply, indepPartial_snd_id,
    depPartial_snd_id, zero_mul, mul_zero, mul_one, add_zero, zero_add]
  ring

/-- `[X₃, X₆] = 0`. -/
theorem bsmX3_lieBracket_bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) :
    bsmX3.lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) = 0 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (differentiableAt_const _)
      (diffAt_x6_xi r ρ m mu alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, depPartial_x6_xi]
    simp
  · rw [lieBracket_eta_eq_coord_sum (diffAt_dep_snd _)
      (diffAt_x6_eta r ρ m mu alpha beta f₀ _)]
    simp only [Fin.sum_univ_three, depPartial_x6_eta]
    simp only [bsmX3_xi, bsmX3_eta, bsmConstX6_eta, ScalarPdeVectorField.zero_eta, Pi.zero_apply,
      indepPartial_snd_id, depPartial_snd_id, zero_mul, mul_zero, mul_one, add_zero, zero_add]
    ring

/-- `[X₄, X₅] = 0` for `0 < z 0`. -/
theorem bsmConstX4_lieBracket_bsmConstX5_apply (r ρ alpha beta f₀ : ℝ) {z : Fin 3 → ℝ}
    (hz : 0 < z 0) (u : ℝ) :
    ((bsmConstX4 alpha).lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u = 0 ∧
      ((bsmConstX4 alpha).lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u = 0 := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [lieBracket_xi_eq_coord_sum i (diffAt_x4_xi alpha i _)
      (diffAt_x5_xi r ρ alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x4_xi, indepPartial_x5_xi,
      depPartial_x4_xi, depPartial_x5_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _)
      (diffAt_x5_eta r ρ alpha beta f₀ hz)]
    simp only [Fin.sum_univ_three, indepPartial_x5_eta _ _ _ _ _ _ hz]
    simp

/-- `[X₄, X₆] = 2 α f₀ X₃`. -/
theorem bsmConstX4_lieBracket_bsmConstX6 (r ρ m mu alpha beta f₀ : ℝ) :
    (bsmConstX4 alpha).lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) =
      (2 * alpha * f₀) • bsmX3 := by
  ext z u i
  · rw [lieBracket_xi_eq_coord_sum i (diffAt_x4_xi alpha i _)
      (diffAt_x6_xi r ρ m mu alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x4_xi, indepPartial_x6_xi,
      depPartial_x4_xi, depPartial_x6_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp
  · rw [lieBracket_eta_eq_coord_sum (differentiableAt_const _)
      (diffAt_x6_eta r ρ m mu alpha beta f₀ _)]
    simp only [Fin.sum_univ_three, indepPartial_x6_eta]
    simp only [bsmConstX4_xi, bsmConstX4_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ScalarPdeVectorField.smul_eta,
      bsmX3_eta, indepPartial_const, depPartial_const, Fin.reduceEq, ↓reduceIte, zero_mul,
      mul_zero, zero_add, add_zero, sub_zero]
    calc Real.exp (-alpha * z 2) * (2 * alpha * f₀ * Real.exp (alpha * z 2) * u)
        = (Real.exp (-alpha * z 2) * Real.exp (alpha * z 2)) * (2 * alpha * f₀ * u) := by ring
      _ = 2 * alpha * f₀ * u := by rw [← Real.exp_add]; simp

/-- `[X₅, X₆] = 0` for `0 < z 0`. -/
theorem bsmConstX5_lieBracket_bsmConstX6_apply (r ρ m mu alpha beta f₀ : ℝ) {z : Fin 3 → ℝ}
    (hz : 0 < z 0) (u : ℝ) :
    ((bsmConstX5 r ρ alpha beta f₀).lieBracket
        (bsmConstX6 r ρ m mu alpha beta f₀)).xi z u = 0 ∧
      ((bsmConstX5 r ρ alpha beta f₀).lieBracket
        (bsmConstX6 r ρ m mu alpha beta f₀)).eta z u = 0 := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [lieBracket_xi_eq_coord_sum i (diffAt_x5_xi r ρ alpha beta f₀ i _)
      (diffAt_x6_xi r ρ m mu alpha beta f₀ i _)]
    simp only [Fin.sum_univ_three, indepPartial_x5_xi, indepPartial_x6_xi,
      depPartial_x5_xi, depPartial_x6_xi]
    rcases fin3_eq i with rfl | rfl | rfl <;> simp; ring
  · rw [lieBracket_eta_eq_coord_sum (diffAt_x5_eta r ρ alpha beta f₀ hz)
      (diffAt_x6_eta r ρ m mu alpha beta f₀ _)]
    simp only [Fin.sum_univ_three, indepPartial_x5_eta _ _ _ _ _ _ hz, indepPartial_x6_eta,
      depPartial_x5_eta, depPartial_x6_eta]
    simp only [bsmConstX5_xi, bsmConstX5_eta, bsmConstX6_xi, bsmConstX6_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.reduceEq, ↓reduceIte, add_zero, zero_mul]
    field_simp [hz.ne']; ring

/-- Combined commutator table for the 6-dimensional constant-volatility Lie algebra (`0 < z 0`). -/
theorem bsmConstVol_lieBracket_table (r ρ m mu alpha beta f₀ : ℝ) {z : Fin 3 → ℝ}
    (hz : 0 < z 0) (u : ℝ) :
    bsmX1.lieBracket bsmX2 = 0 ∧
      bsmX1.lieBracket bsmX3 = 0 ∧
      bsmX2.lieBracket bsmX3 = 0 ∧
      bsmX1.lieBracket (bsmConstX4 alpha) = (-alpha) • bsmConstX4 alpha ∧
      ((bsmX1.lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u =
        ((f₀ ^ 2 * alpha) • bsmX2 + (alpha * ((1 / 2 : ℝ) * f₀ ^ 2 - r)) • bsmX3).xi z u ∧
       (bsmX1.lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u =
        ((f₀ ^ 2 * alpha) • bsmX2 + (alpha * ((1 / 2 : ℝ) * f₀ ^ 2 - r)) • bsmX3).eta z u) ∧
      bsmX1.lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) =
        alpha • bsmConstX6 r ρ m mu alpha beta f₀ ∧
      bsmX2.lieBracket (bsmConstX4 alpha) = 0 ∧
      ((bsmX2.lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u = (alpha • bsmX3).xi z u ∧
       (bsmX2.lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u = (alpha • bsmX3).eta z u) ∧
      bsmX2.lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) = 0 ∧
      bsmX3.lieBracket (bsmConstX4 alpha) = 0 ∧
      ((bsmX3.lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u = 0 ∧
       (bsmX3.lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u = 0) ∧
      bsmX3.lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) = 0 ∧
      (((bsmConstX4 alpha).lieBracket (bsmConstX5 r ρ alpha beta f₀)).xi z u = 0 ∧
       ((bsmConstX4 alpha).lieBracket (bsmConstX5 r ρ alpha beta f₀)).eta z u = 0) ∧
      (bsmConstX4 alpha).lieBracket (bsmConstX6 r ρ m mu alpha beta f₀) =
        (2 * alpha * f₀) • bsmX3 ∧
      (((bsmConstX5 r ρ alpha beta f₀).lieBracket
          (bsmConstX6 r ρ m mu alpha beta f₀)).xi z u = 0 ∧
       ((bsmConstX5 r ρ alpha beta f₀).lieBracket
          (bsmConstX6 r ρ m mu alpha beta f₀)).eta z u = 0) :=
  ⟨bsmX1_lieBracket_bsmX2, bsmX1_lieBracket_bsmX3, bsmX2_lieBracket_bsmX3,
   bsmX1_lieBracket_bsmConstX4 alpha, bsmX1_lieBracket_bsmConstX5_apply r ρ alpha beta f₀ hz u,
   bsmX1_lieBracket_bsmConstX6 r ρ m mu alpha beta f₀, bsmX2_lieBracket_bsmConstX4 alpha,
   bsmX2_lieBracket_bsmConstX5_apply r ρ alpha beta f₀ hz u,
   bsmX2_lieBracket_bsmConstX6 r ρ m mu alpha beta f₀, bsmX3_lieBracket_bsmConstX4 alpha,
   bsmX3_lieBracket_bsmConstX5_apply r ρ alpha beta f₀ hz u,
   bsmX3_lieBracket_bsmConstX6 r ρ m mu alpha beta f₀,
   bsmConstX4_lieBracket_bsmConstX5_apply r ρ alpha beta f₀ hz u,
   bsmConstX4_lieBracket_bsmConstX6 r ρ m mu alpha beta f₀,
   bsmConstX5_lieBracket_bsmConstX6_apply r ρ m mu alpha beta f₀ hz u⟩

end Papers.arxiv_2212_12476
