module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v3), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07192.PolynomialStar
public import Papers.arxiv_2211_07192.SchwartzOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Parameter Representation, Bopp-Star Schwartz Action, and Momentum No-Go Theorems

This module formalizes the two-parameter `(r, s)` operator representation, the Bopp-star Schwartz
representation `starActionPoly` of `PlaneStarPoly r ϑ`, and the `(3.2)` no-go theorems of
Chowdhury and Chowdhury (`arXiv:2211.07192`, Sections 2 and 3):

- `twoParamPosXOp`, `twoParamPosYOp`, `twoParamDualXOp`, `twoParamDualYOp`,
  `twoParamKinMomXOp`, and `twoParamKinMomYOp` from `(2.1)`, together with their canonical
  commutation relations, formal `L²` symmetry on `𝓢(Plane2D, ℂ)`, and separation for distinct
  gauge parameters `(r, s)`;
- polynomial multiplication operators `evalPolyCLM`, the bidifferential Bopp-star operator
  `starActionPoly r ϑ : MvPolynomial (Fin 2) ℂ → (𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))`,
  its multiplicativity `starActionPoly_polyStarMul` and bundled algebra homomorphism
  `starActionPolyAlgHom`, and equations `(3.1)`, `(3.3)`, `(3.4)`, `(3.11)–(3.15)`, and
  `(3.16)–(3.19)` (`landauSchwartzOp_eq_starActionPoly` and
  `landauSchwartzOp_eq_lambdaBar_starActionPoly`);
- the `(3.2)` no-go theorems `no_smoothPlane_starZero_momXOp`, `no_smoothPlane_starZero_momYOp`,
  `no_poly_starAction_momXOp`, and `no_poly_starAction_momYOp` showing that when `ħ ≠ 0`,
  neither pointwise multiplication by any `F : SmoothPlane` nor `starActionPoly r ϑ F` for any
  polynomial `F` realizes `momXOp ħ` or `momYOp ħ`.

## Main declarations

* `Papers.arxiv_2211_07192.twoParamPosXOp`, `Papers.arxiv_2211_07192.twoParamPosYOp`,
  `Papers.arxiv_2211_07192.twoParamDualXOp`, `Papers.arxiv_2211_07192.twoParamDualYOp`,
  `Papers.arxiv_2211_07192.twoParamKinMomXOp`, `Papers.arxiv_2211_07192.twoParamKinMomYOp`:
  two-parameter `(r, s)` operators `(2.1)`, CCRs, `L²` symmetry, and parameter separation.
* `Papers.arxiv_2211_07192.evalPolyCLM`, `Papers.arxiv_2211_07192.starActionPoly`,
  `Papers.arxiv_2211_07192.starActionPoly_polyStarMul`,
  `Papers.arxiv_2211_07192.starActionPolyAlgHom`:
  Bopp-star representation `(3.1)`, `(3.3)–(3.7)`, `(3.11)–(3.19)`.
* `Papers.arxiv_2211_07192.ncGaugePolyX`, `Papers.arxiv_2211_07192.ncGaugePolyY`,
  `Papers.arxiv_2211_07192.landauSchwartzOp_eq_starActionPoly`,
  `Papers.arxiv_2211_07192.landauSchwartzOp_eq_lambdaBar_starActionPoly`:
  polynomial gauge fields `(3.3)`, deformed kinetic momenta `(3.4)`, `(3.13)–(3.15)`, and
  Bopp-star Landau Hamiltonian representations `(3.11)–(3.12)` and `(3.16)–(3.19)`.
* `Papers.arxiv_2211_07192.no_smoothPlane_starZero_momXOp`,
  `Papers.arxiv_2211_07192.no_smoothPlane_starZero_momYOp`,
  `Papers.arxiv_2211_07192.no_poly_starAction_momXOp`,
  `Papers.arxiv_2211_07192.no_poly_starAction_momYOp`: no-go theorems for `(3.2)`.

## Source correspondence

From `main.tex`:
* `(2.1)`: two-parameter `(r, s)` representation.
* `(3.1)–(3.4)`,
  `(3.7)`, `(3.11)–(3.15)`, and `(3.16)–(3.19)`.

## Formalization Notes

* Equation `(3.2)` holds only formally/symbolically: when
  `ħ ≠ 0`, neither pointwise multiplication by a smooth function nor `starActionPoly r ϑ F`
  for any polynomial `F` equals `momXOp ħ` or `momYOp ħ`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open Complex MeasureTheory MvPolynomial SchwartzMap
open scoped ComplexConjugate InnerProductSpace LineDeriv SchwartzMap

section Helpers

private lemma lie_add_left (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma lie_add_right (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel

private lemma lie_sub_right (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by simp only [Ring.lie_def, sub_mul, mul_sub]; abel

private lemma lie_smul_left (c : ℂ) (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_sub]

private lemma lie_smul_right (c : ℂ) (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_sub]

private lemma lie_swap (A B : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) : ⁅A, B⁆ = -⁅B, A⁆ := by
  simp only [Ring.lie_def, neg_sub]

private lemma lie_self_zero (A : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) : ⁅A, A⁆ = 0 := by
  simp only [Ring.lie_def, sub_self]

private lemma lie_mul_right (A B C : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    ⁅A, B * C⁆ = ⁅A, B⁆ * C + B * ⁅A, C⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

private lemma smul_one_ne_of_ne {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) :
    c₁ • (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) ≠ c₂ • 1 := by
  intro heq
  have hψ := congrArg (fun T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) ↦
    T (SchwartzMap.hermitePiSchwartz 2 0)) heq
  simp only [smul_apply, one_apply_eq_self] at hψ
  have hdiff : (c₁ - c₂) • SchwartzMap.hermitePiSchwartz 2 0 = 0 := by
    rw [sub_smul, hψ, sub_self]
  exact (SchwartzMap.hermitePiSchwartz_zero_ne_zero 2)
    ((smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc))

private lemma hasTemperateGrowth_coord (i : Fin 2) :
    Function.HasTemperateGrowth (fun p : Plane2D ↦ (p i : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (EuclideanSpace.proj i).hasTemperateGrowth

private lemma totalDegree_pderiv_le (a : Fin 2) (F : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a F).totalDegree ≤ F.totalDegree - 1 := by
  refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hle := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

private lemma iterate_pderiv_two_eq_zero_of_lt {i j : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hij : F.totalDegree < i + j) :
    (pderiv (R := ℂ) 0)^[i] ((pderiv (R := ℂ) 1)^[j] F) = 0 := by
  have hkill : ∀ (a : Fin 2) (k : ℕ), (pderiv (R := ℂ) a)^[k] 0 = 0 := fun a k ↦ by
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hdeg : ∀ (a : Fin 2) (k : ℕ) (P : MvPolynomial (Fin 2) ℂ),
      ((pderiv (R := ℂ) a)^[k] P).totalDegree ≤ P.totalDegree - k := fun a k P ↦ by
    induction k generalizing P with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (ih _).trans (by have := totalDegree_pderiv_le a P; omega)
  have hvan : ∀ (a : Fin 2) (k : ℕ) (P : MvPolynomial (Fin 2) ℂ),
      P.totalDegree < k → (pderiv (R := ℂ) a)^[k] P = 0 := fun a k P hk ↦ by
    induction k generalizing P with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      by_cases h0 : P.totalDegree = 0
      · have hp0 : pderiv (R := ℂ) a P = 0 := by
          ext d; rw [coeff_pderiv]; simp only [AddMonoidAlgebra.coeff_zero]
          by_cases hc : P.coeff (d + Finsupp.single a 1) = 0
          · simp [hc]
          · have hle := le_totalDegree (mem_support_iff.mpr hc)
            rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl, h0] at hle
            omega
        rw [hp0, hkill]
      · exact ih _ (by have := totalDegree_pderiv_le a P; omega)
  by_cases hj : F.totalDegree < j
  · rw [hvan 1 j F hj, hkill]
  · exact hvan 0 i _ (by have := hdeg 1 j F; omega)

private lemma iterate_pderiv_add (a : Fin 2) (k : ℕ) (P Q : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a)^[k] (P + Q) =
      (pderiv (R := ℂ) a)^[k] P + (pderiv (R := ℂ) a)^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_add, ih]

private lemma iterate_pderiv_smul (a : Fin 2) (k : ℕ) (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a)^[k] (c • P) = c • (pderiv (R := ℂ) a)^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, Derivation.map_smul, ih]

end Helpers

section TwoParamRepresentation

/-- Two-parameter noncommutative `x`-position operator `X̂^s = ncPosXOp s ħ ϑ` `(2.1)`. -/
noncomputable def twoParamPosXOp (s ħ ϑ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  ncPosXOp s ħ ϑ

theorem twoParamPosXOp_def (s ħ ϑ : ℝ) : twoParamPosXOp s ħ ϑ = ncPosXOp s ħ ϑ := rfl

/-- Two-parameter noncommutative `y`-position operator `Ŷ^s = ncPosYOp s ħ ϑ` `(2.1)`. -/
noncomputable def twoParamPosYOp (s ħ ϑ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  ncPosYOp s ħ ϑ

theorem twoParamPosYOp_def (s ħ ϑ : ℝ) : twoParamPosYOp s ħ ϑ = ncPosYOp s ħ ϑ := rfl

/-- Dual `x`-coordinate operator `D^s_x = x̂ + (s ϑ / ħ) p̂_y` commuting with `X̂^s, Ŷ^s`. -/
noncomputable def twoParamDualXOp (s ħ ϑ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  posXOp + ((s * ϑ / ħ : ℝ) : ℂ) • momYOp ħ

theorem twoParamDualXOp_def (s ħ ϑ : ℝ) :
    twoParamDualXOp s ħ ϑ = posXOp + ((s * ϑ / ħ : ℝ) : ℂ) • momYOp ħ := rfl

/-- Dual `y`-coordinate operator `D^s_y = ŷ + ((s - 1) ϑ / ħ) p̂_x` commuting with `X̂^s, Ŷ^s`. -/
noncomputable def twoParamDualYOp (s ħ ϑ : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  posYOp + (((s - 1) * ϑ / ħ : ℝ) : ℂ) • momXOp ħ

theorem twoParamDualYOp_def (s ħ ϑ : ℝ) :
    twoParamDualYOp s ħ ϑ = posYOp + (((s - 1) * ϑ / ħ : ℝ) : ℂ) • momXOp ħ := rfl

/-- Two-parameter kinetic `x`-momentum operator `Π̂^{r,s}_x` from `(2.1)`. -/
noncomputable def twoParamKinMomXOp (r s ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momXOp ħ + (((r - 1) * B : ℝ) : ℂ) • twoParamDualXOp s ħ ϑ +
    (((1 - r) * B : ℝ) : ℂ) • twoParamDualYOp s ħ ϑ

theorem twoParamKinMomXOp_def (r s ħ ϑ B : ℝ) :
    twoParamKinMomXOp r s ħ ϑ B =
      momXOp ħ + (((r - 1) * B : ℝ) : ℂ) • twoParamDualXOp s ħ ϑ +
        (((1 - r) * B : ℝ) : ℂ) • twoParamDualYOp s ħ ϑ := rfl

/-- Two-parameter kinetic `y`-momentum operator `Π̂^{r,s}_y` from `(2.1)`. -/
noncomputable def twoParamKinMomYOp (r s ħ ϑ B : ℝ) : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  momYOp ħ - ((r * B : ℝ) : ℂ) • twoParamDualXOp s ħ ϑ +
    ((r * B : ℝ) : ℂ) • twoParamDualYOp s ħ ϑ

theorem twoParamKinMomYOp_def (r s ħ ϑ B : ℝ) :
    twoParamKinMomYOp r s ħ ϑ B =
      momYOp ħ - ((r * B : ℝ) : ℂ) • twoParamDualXOp s ħ ϑ +
        ((r * B : ℝ) : ℂ) • twoParamDualYOp s ħ ϑ := rfl

/-- Vanishing commutator `[X̂^s, D^s_x] = 0`. -/
theorem twoParamPosXOp_comm_twoParamDualXOp (s ħ ϑ : ℝ) :
    ⁅twoParamPosXOp s ħ ϑ, twoParamDualXOp s ħ ϑ⁆ = 0 := by
  rw [twoParamPosXOp_def, ncPosXOp_def, twoParamDualXOp_def]
  simp only [lie_add_left, lie_add_right, lie_smul_left, lie_smul_right]
  rw [lie_self_zero, posXOp_comm_momYOp, lie_swap (momYOp ħ) posXOp, posXOp_comm_momYOp,
    lie_self_zero]
  simp

/-- Vanishing commutator `[X̂^s, D^s_y] = 0`. -/
theorem twoParamPosXOp_comm_twoParamDualYOp (s ħ ϑ : ℝ) :
    ⁅twoParamPosXOp s ħ ϑ, twoParamDualYOp s ħ ϑ⁆ = 0 := by
  rw [twoParamPosXOp_def, ncPosXOp_def, twoParamDualYOp_def]
  simp only [lie_add_left, lie_add_right, lie_smul_left, lie_smul_right]
  rw [posXOp_comm_posYOp, posXOp_comm_momXOp, lie_swap (momYOp ħ) posYOp, posYOp_comm_momYOp,
    lie_swap (momYOp ħ) (momXOp ħ), momXOp_comm_momYOp]
  simp only [neg_zero, smul_zero, add_zero, zero_add, smul_neg, smul_smul]
  module

/-- Vanishing commutator `[Ŷ^s, D^s_x] = 0`. -/
theorem twoParamPosYOp_comm_twoParamDualXOp (s ħ ϑ : ℝ) :
    ⁅twoParamPosYOp s ħ ϑ, twoParamDualXOp s ħ ϑ⁆ = 0 := by
  rw [twoParamPosYOp_def, ncPosYOp_def, twoParamDualXOp_def]
  simp only [lie_add_left, lie_add_right, lie_smul_left, lie_smul_right]
  rw [lie_swap posYOp posXOp, posXOp_comm_posYOp, posYOp_comm_momYOp,
    lie_swap (momXOp ħ) posXOp, posXOp_comm_momXOp, momXOp_comm_momYOp]
  simp only [neg_zero, smul_zero, add_zero, zero_add, smul_neg, smul_smul]
  module

/-- Vanishing commutator `[Ŷ^s, D^s_y] = 0`. -/
theorem twoParamPosYOp_comm_twoParamDualYOp (s ħ ϑ : ℝ) :
    ⁅twoParamPosYOp s ħ ϑ, twoParamDualYOp s ħ ϑ⁆ = 0 := by
  rw [twoParamPosYOp_def, ncPosYOp_def, twoParamDualYOp_def]
  simp only [lie_add_left, lie_add_right, lie_smul_left, lie_smul_right]
  rw [lie_self_zero, posYOp_comm_momXOp, lie_swap (momXOp ħ) posYOp, posYOp_comm_momXOp,
    lie_self_zero]
  simp

/-- Dual position commutator `[D^s_x, D^s_y] = -i ϑ 1` whenever `ħ ≠ 0`. -/
theorem twoParamDualXOp_comm_twoParamDualYOp {s ħ ϑ : ℝ} (hħ : ħ ≠ 0) :
    ⁅twoParamDualXOp s ħ ϑ, twoParamDualYOp s ħ ϑ⁆ = (-Complex.I * (ϑ : ℂ)) • 1 := by
  rw [twoParamDualXOp_def, twoParamDualYOp_def]
  simp only [lie_add_left, lie_add_right, lie_smul_left, lie_smul_right]
  rw [posXOp_comm_posYOp, posXOp_comm_momXOp, lie_swap (momYOp ħ) posYOp, posYOp_comm_momYOp,
    lie_swap (momYOp ħ) (momXOp ħ), momXOp_comm_momYOp]
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  trans (-(((s * ϑ / ħ : ℝ) : ℂ) * (Complex.I * (ħ : ℂ))) +
      (((s - 1) * ϑ / ħ : ℝ) : ℂ) * (Complex.I * (ħ : ℂ))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))
  · simp only [neg_zero, smul_zero, add_zero, zero_add, smul_neg, smul_smul]; module
  · congr 1; push_cast; field_simp; ring

/-- Commutator `[p̂_x, D^s_x] = -i ħ 1`. -/
theorem momXOp_comm_twoParamDualXOp (s ħ ϑ : ℝ) :
    ⁅momXOp ħ, twoParamDualXOp s ħ ϑ⁆ = (-Complex.I * (ħ : ℂ)) • 1 := by
  rw [twoParamDualXOp_def, lie_add_right, lie_smul_right, lie_swap (momXOp ħ) posXOp,
    posXOp_comm_momXOp, momXOp_comm_momYOp, smul_zero, add_zero, ← neg_smul]
  congr 1; ring

/-- Commutator `[p̂_y, D^s_y] = -i ħ 1`. -/
theorem momYOp_comm_twoParamDualYOp (s ħ ϑ : ℝ) :
    ⁅momYOp ħ, twoParamDualYOp s ħ ϑ⁆ = (-Complex.I * (ħ : ℂ)) • 1 := by
  rw [twoParamDualYOp_def, lie_add_right, lie_smul_right, lie_swap (momYOp ħ) posYOp,
    posYOp_comm_momYOp, lie_swap (momYOp ħ) (momXOp ħ), momXOp_comm_momYOp, neg_zero, smul_zero,
    add_zero, ← neg_smul]
  congr 1; ring

/-- Vanishing commutator `[p̂_x, D^s_y] = 0`. -/
theorem momXOp_comm_twoParamDualYOp (s ħ ϑ : ℝ) : ⁅momXOp ħ, twoParamDualYOp s ħ ϑ⁆ = 0 := by
  rw [twoParamDualYOp_def, lie_add_right, lie_smul_right, lie_swap (momXOp ħ) posYOp,
    posYOp_comm_momXOp, lie_self_zero, smul_zero, neg_zero, add_zero]

/-- Vanishing commutator `[p̂_y, D^s_x] = 0`. -/
theorem momYOp_comm_twoParamDualXOp (s ħ ϑ : ℝ) : ⁅momYOp ħ, twoParamDualXOp s ħ ϑ⁆ = 0 := by
  rw [twoParamDualXOp_def, lie_add_right, lie_smul_right, lie_swap (momYOp ħ) posXOp,
    posXOp_comm_momYOp, lie_self_zero, smul_zero, neg_zero, add_zero]

/-- Noncommutative plane relation `[X̂^s, Ŷ^s] = i ϑ 1` from `(2.1)` whenever `ħ ≠ 0`. -/
theorem twoParamPosXOp_comm_twoParamPosYOp {s ħ ϑ : ℝ} (hħ : ħ ≠ 0) :
    ⁅twoParamPosXOp s ħ ϑ, twoParamPosYOp s ħ ϑ⁆ = (Complex.I * (ϑ : ℂ)) • 1 :=
  ncPosXOp_comm_ncPosYOp hħ

/-- Canonical commutator `[X̂^s, Π̂^{r,s}_x] = i ħ 1` from `(2.1)`. -/
theorem twoParamPosXOp_comm_twoParamKinMomXOp (r s ħ ϑ B : ℝ) :
    ⁅twoParamPosXOp s ħ ϑ, twoParamKinMomXOp r s ħ ϑ B⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [twoParamKinMomXOp_def, lie_add_right, lie_add_right, lie_smul_right, lie_smul_right,
    twoParamPosXOp_comm_twoParamDualXOp, twoParamPosXOp_comm_twoParamDualYOp,
    twoParamPosXOp_def, ncPosXOp_comm_momXOp]
  simp

/-- Canonical commutator `[Ŷ^s, Π̂^{r,s}_y] = i ħ 1` from `(2.1)`. -/
theorem twoParamPosYOp_comm_twoParamKinMomYOp (r s ħ ϑ B : ℝ) :
    ⁅twoParamPosYOp s ħ ϑ, twoParamKinMomYOp r s ħ ϑ B⁆ = (Complex.I * (ħ : ℂ)) • 1 := by
  rw [twoParamKinMomYOp_def, lie_add_right, lie_sub_right, lie_smul_right, lie_smul_right,
    twoParamPosYOp_comm_twoParamDualXOp, twoParamPosYOp_comm_twoParamDualYOp,
    twoParamPosYOp_def, ncPosYOp_comm_momYOp]
  simp

/-- Vanishing cross commutator `[X̂^s, Π̂^{r,s}_y] = 0` from `(2.1)`. -/
theorem twoParamPosXOp_comm_twoParamKinMomYOp (r s ħ ϑ B : ℝ) :
    ⁅twoParamPosXOp s ħ ϑ, twoParamKinMomYOp r s ħ ϑ B⁆ = 0 := by
  rw [twoParamKinMomYOp_def, lie_add_right, lie_sub_right, lie_smul_right, lie_smul_right,
    twoParamPosXOp_comm_twoParamDualXOp, twoParamPosXOp_comm_twoParamDualYOp,
    twoParamPosXOp_def, ncPosXOp_comm_momYOp]
  simp

/-- Vanishing cross commutator `[Ŷ^s, Π̂^{r,s}_x] = 0` from `(2.1)`. -/
theorem twoParamPosYOp_comm_twoParamKinMomXOp (r s ħ ϑ B : ℝ) :
    ⁅twoParamPosYOp s ħ ϑ, twoParamKinMomXOp r s ħ ϑ B⁆ = 0 := by
  rw [twoParamKinMomXOp_def, lie_add_right, lie_add_right, lie_smul_right, lie_smul_right,
    twoParamPosYOp_comm_twoParamDualXOp, twoParamPosYOp_comm_twoParamDualYOp,
    twoParamPosYOp_def, ncPosYOp_comm_momXOp]
  simp

/-- Magnetic field commutator `[Π̂^{r,s}_x, Π̂^{r,s}_y] = i ħ B 1` from `(2.1)` (`ħ ≠ 0`). -/
theorem twoParamKinMomXOp_comm_twoParamKinMomYOp {r s ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    ⁅twoParamKinMomXOp r s ħ ϑ B, twoParamKinMomYOp r s ħ ϑ B⁆ =
      (Complex.I * ((ħ * B : ℝ) : ℂ)) • 1 := by
  rw [twoParamKinMomXOp_def, twoParamKinMomYOp_def]
  simp only [lie_add_left, lie_add_right, lie_sub_right, lie_smul_left, lie_smul_right]
  rw [momXOp_comm_momYOp, momXOp_comm_twoParamDualXOp, momXOp_comm_twoParamDualYOp,
    lie_swap (twoParamDualXOp s ħ ϑ) (momYOp ħ), momYOp_comm_twoParamDualXOp,
    lie_self_zero, twoParamDualXOp_comm_twoParamDualYOp hħ,
    lie_swap (twoParamDualYOp s ħ ϑ) (momYOp ħ), momYOp_comm_twoParamDualYOp,
    lie_swap (twoParamDualYOp s ħ ϑ) (twoParamDualXOp s ħ ϑ),
    twoParamDualXOp_comm_twoParamDualYOp hħ, lie_self_zero]
  trans ((-(((r * B : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ))) -
      (((1 - r) * B : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ)) +
      (((r - 1) * B : ℝ) : ℂ) * (((r * B : ℝ) : ℂ) * (-Complex.I * (ϑ : ℂ))) +
      (((1 - r) * B : ℝ) : ℂ) * (((r * B : ℝ) : ℂ) * (-Complex.I * (ϑ : ℂ)))) •
      (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)))
  · simp only [neg_zero, smul_zero, add_zero, smul_neg, smul_smul]; module
  · congr 1; push_cast; ring

private def IsSymmOp (T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) : Prop :=
  ∀ f g : 𝓢(Plane2D, ℂ), ⟪(T f).toLp 2, g.toLp 2⟫_ℂ = ⟪f.toLp 2, (T g).toLp 2⟫_ℂ

private lemma isSymmOp_add {T₁ T₂ : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h₁ : IsSymmOp T₁) (h₂ : IsSymmOp T₂) : IsSymmOp (T₁ + T₂) := fun f g ↦ by
  have h (u : 𝓢(Plane2D, ℂ)) : ((T₁ + T₂) u).toLp 2 (volume : Measure Plane2D) =
      (T₁ u).toLp 2 (volume : Measure Plane2D) + (T₂ u).toLp 2 (volume : Measure Plane2D) := rfl
  rw [h f, h g, inner_add_left, inner_add_right, h₁ f g, h₂ f g]

private lemma isSymmOp_sub {T₁ T₂ : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h₁ : IsSymmOp T₁) (h₂ : IsSymmOp T₂) : IsSymmOp (T₁ - T₂) := fun f g ↦ by
  have h (u : 𝓢(Plane2D, ℂ)) : ((T₁ - T₂) u).toLp 2 (volume : Measure Plane2D) =
      (T₁ u).toLp 2 (volume : Measure Plane2D) - (T₂ u).toLp 2 (volume : Measure Plane2D) := rfl
  rw [h f, h g, inner_sub_left, inner_sub_right, h₁ f g, h₂ f g]

private lemma isSymmOp_real_smul (c : ℝ) {T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)}
    (h : IsSymmOp T) : IsSymmOp ((c : ℂ) • T) := fun f g ↦ by
  have hsm (u : 𝓢(Plane2D, ℂ)) : (((c : ℂ) • T) u).toLp 2 (volume : Measure Plane2D) =
      (c : ℂ) • (T u).toLp 2 (volume : Measure Plane2D) := rfl
  rw [hsm f, hsm g, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h f g]

/-- Formal `L²` symmetry of `twoParamDualXOp s ħ ϑ`. -/
theorem twoParamDualXOp_inner_symm (s ħ ϑ : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(twoParamDualXOp s ħ ϑ f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (twoParamDualXOp s ħ ϑ g).toLp 2⟫_ℂ :=
  isSymmOp_add posXOp_inner_symm
    (isSymmOp_real_smul (s * ϑ / ħ) (momYOp_inner_symm ħ)) f g

/-- Formal `L²` symmetry of `twoParamDualYOp s ħ ϑ`. -/
theorem twoParamDualYOp_inner_symm (s ħ ϑ : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(twoParamDualYOp s ħ ϑ f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (twoParamDualYOp s ħ ϑ g).toLp 2⟫_ℂ :=
  isSymmOp_add posYOp_inner_symm
    (isSymmOp_real_smul ((s - 1) * ϑ / ħ) (momXOp_inner_symm ħ)) f g

/-- Formal `L²` symmetry of `twoParamKinMomXOp r s ħ ϑ B`. -/
theorem twoParamKinMomXOp_inner_symm (r s ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(twoParamKinMomXOp r s ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (twoParamKinMomXOp r s ħ ϑ B g).toLp 2⟫_ℂ :=
  isSymmOp_add
    (isSymmOp_add (momXOp_inner_symm ħ)
      (isSymmOp_real_smul ((r - 1) * B) (twoParamDualXOp_inner_symm s ħ ϑ)))
    (isSymmOp_real_smul ((1 - r) * B) (twoParamDualYOp_inner_symm s ħ ϑ)) f g

/-- Formal `L²` symmetry of `twoParamKinMomYOp r s ħ ϑ B`. -/
theorem twoParamKinMomYOp_inner_symm (r s ħ ϑ B : ℝ) (f g : 𝓢(Plane2D, ℂ)) :
    ⟪(twoParamKinMomYOp r s ħ ϑ B f).toLp 2, g.toLp 2⟫_ℂ =
      ⟪f.toLp 2, (twoParamKinMomYOp r s ħ ϑ B g).toLp 2⟫_ℂ :=
  isSymmOp_add
    (isSymmOp_sub (momYOp_inner_symm ħ)
      (isSymmOp_real_smul (r * B) (twoParamDualXOp_inner_symm s ħ ϑ)))
    (isSymmOp_real_smul (r * B) (twoParamDualYOp_inner_symm s ħ ϑ)) f g

/-- Distinct `s ≠ s'` separate `twoParamPosXOp` whenever `ħ ≠ 0` and `ϑ ≠ 0`. -/
theorem twoParamPosXOp_ne_of_ne {s s' ħ ϑ : ℝ} (hħ : ħ ≠ 0) (hϑ : ϑ ≠ 0) (hs : s ≠ s') :
    twoParamPosXOp s ħ ϑ ≠ twoParamPosXOp s' ħ ϑ := by
  intro heq
  have hcomm := congrArg (fun T ↦ ⁅posYOp, T⁆) heq
  have evalC (u : ℝ) : ⁅posYOp, twoParamPosXOp u ħ ϑ⁆ =
      (Complex.I * (((u - 1) * ϑ : ℝ) : ℂ)) • (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) := by
    rw [twoParamPosXOp_def, ncPosXOp_def, lie_add_right,
      (lie_swap posYOp posXOp).trans (by rw [posXOp_comm_posYOp, neg_zero]), zero_add,
      lie_smul_right, posYOp_comm_momYOp, smul_smul]
    congr 1; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    push_cast; field_simp
  rw [evalC s, evalC s'] at hcomm
  refine smul_one_ne_of_ne ?_ hcomm
  intro hval
  have hr := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hval)
  exact hs (by linarith [mul_right_cancel₀ hϑ hr])

/-- Distinct `s ≠ s'` separate `twoParamPosYOp` whenever `ħ ≠ 0` and `ϑ ≠ 0`. -/
theorem twoParamPosYOp_ne_of_ne {s s' ħ ϑ : ℝ} (hħ : ħ ≠ 0) (hϑ : ϑ ≠ 0) (hs : s ≠ s') :
    twoParamPosYOp s ħ ϑ ≠ twoParamPosYOp s' ħ ϑ := by
  intro heq
  have hcomm := congrArg (fun T ↦ ⁅posXOp, T⁆) heq
  have evalC (u : ℝ) : ⁅posXOp, twoParamPosYOp u ħ ϑ⁆ =
      (Complex.I * ((u * ϑ : ℝ) : ℂ)) • (1 : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) := by
    rw [twoParamPosYOp_def, ncPosYOp_def, lie_add_right, posXOp_comm_posYOp, zero_add,
      lie_smul_right, posXOp_comm_momXOp, smul_smul]
    congr 1; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    push_cast; field_simp
  rw [evalC s, evalC s'] at hcomm
  refine smul_one_ne_of_ne ?_ hcomm
  intro hval
  exact hs (mul_right_cancel₀ hϑ
    (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hval)))

/-- Distinct `r ≠ r'` separate `twoParamKinMomXOp` whenever `ħ ≠ 0` and `B ≠ 0`. -/
theorem twoParamKinMomXOp_ne_of_ne {r r' s s' ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hB : B ≠ 0) (hr : r ≠ r') :
    twoParamKinMomXOp r s ħ ϑ B ≠ twoParamKinMomXOp r' s' ħ ϑ B := by
  intro heq
  have hcomm := congrArg (fun T ↦ ⁅momXOp ħ, T⁆) heq
  have evalC (u v : ℝ) : ⁅momXOp ħ, twoParamKinMomXOp u v ħ ϑ B⁆ =
      ((((u - 1) * B : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ))) • 1 := by
    rw [twoParamKinMomXOp_def, lie_add_right, lie_add_right, lie_self_zero, zero_add,
      lie_smul_right, lie_smul_right, momXOp_comm_twoParamDualXOp, momXOp_comm_twoParamDualYOp,
      smul_zero, add_zero, smul_smul]
  rw [evalC r s, evalC r' s'] at hcomm
  refine smul_one_ne_of_ne ?_ hcomm
  intro hval
  have hħc : -Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hħ)
  have hreal := Complex.ofReal_injective (mul_right_cancel₀ hħc hval)
  exact hr (by linarith [mul_right_cancel₀ hB hreal])

/-- Distinct `r ≠ r'` separate `twoParamKinMomYOp` whenever `ħ ≠ 0` and `B ≠ 0`. -/
theorem twoParamKinMomYOp_ne_of_ne {r r' s s' ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hB : B ≠ 0) (hr : r ≠ r') :
    twoParamKinMomYOp r s ħ ϑ B ≠ twoParamKinMomYOp r' s' ħ ϑ B := by
  intro heq
  have hcomm := congrArg (fun T ↦ ⁅momXOp ħ, T⁆) heq
  have evalC (u v : ℝ) : ⁅momXOp ħ, twoParamKinMomYOp u v ħ ϑ B⁆ =
      (-((u * B : ℝ) : ℂ) * (-Complex.I * (ħ : ℂ))) • 1 := by
    rw [twoParamKinMomYOp_def, lie_add_right, lie_sub_right, lie_smul_right, lie_smul_right,
      momXOp_comm_momYOp, momXOp_comm_twoParamDualXOp, momXOp_comm_twoParamDualYOp,
      smul_zero, add_zero, zero_sub, ← neg_smul, smul_smul]
  rw [evalC r s, evalC r' s'] at hcomm
  refine smul_one_ne_of_ne ?_ hcomm
  intro hval
  have hħc : -Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hħ)
  have hreal := Complex.ofReal_injective (neg_inj.mp (mul_right_cancel₀ hħc hval))
  exact hr (mul_right_cancel₀ hB hreal)

/-- Distinct gauge pairs `(r, s) ≠ (r', s')` separate the 4-tuple of `(2.1)` operators
`(X̂^s, Ŷ^s, Π̂^{r,s}_x, Π̂^{r,s}_y)` whenever `ħ ≠ 0`, `ϑ ≠ 0`, and `B ≠ 0`. -/
theorem twoParamRep_ne_of_ne {r r' s s' ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hϑ : ϑ ≠ 0) (hB : B ≠ 0) (hrs : (r, s) ≠ (r', s')) :
    (twoParamPosXOp s ħ ϑ, twoParamPosYOp s ħ ϑ,
        twoParamKinMomXOp r s ħ ϑ B, twoParamKinMomYOp r s ħ ϑ B) ≠
      (twoParamPosXOp s' ħ ϑ, twoParamPosYOp s' ħ ϑ,
        twoParamKinMomXOp r' s' ħ ϑ B, twoParamKinMomYOp r' s' ħ ϑ B) := by
  intro heq
  by_cases hr : r = r'
  · exact twoParamPosXOp_ne_of_ne hħ hϑ (fun hs ↦ hrs (Prod.ext hr hs)) (congrArg (·.1) heq)
  · exact twoParamKinMomXOp_ne_of_ne hħ hB hr (congrArg (·.2.2.1) heq)

end TwoParamRepresentation

section BoppStarRepresentation

private lemma hasTemperateGrowth_evalPoly (F : MvPolynomial (Fin 2) ℂ) :
    Function.HasTemperateGrowth (fun p : Plane2D ↦ MvPolynomial.eval (fun i ↦ (p i : ℂ)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using Function.HasTemperateGrowth.const a
  | add F₁ F₂ ih₁ ih₂ => convert ih₁.add ih₂ using 1; ext p; simp
  | mul_X F i ih => convert ih.mul (hasTemperateGrowth_coord i) using 1; ext p; simp

/-- Pointwise multiplication operator by a bivariate polynomial `F` on `𝓢(Plane2D, ℂ)`. -/
noncomputable def evalPolyCLM (F : MvPolynomial (Fin 2) ℂ) :
    𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ MvPolynomial.eval (fun i ↦ (p i : ℂ)) F)

theorem evalPolyCLM_def (F : MvPolynomial (Fin 2) ℂ) :
    evalPolyCLM F =
      SchwartzMap.smulLeftCLM ℂ (fun p : Plane2D ↦ MvPolynomial.eval (fun i ↦ (p i : ℂ)) F) :=
  rfl

@[simp]
theorem evalPolyCLM_apply (F : MvPolynomial (Fin 2) ℂ) (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D) :
    evalPolyCLM F ψ p = MvPolynomial.eval (fun i ↦ (p i : ℂ)) F * ψ p := by
  rw [evalPolyCLM_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_evalPoly F),
    smul_eq_mul]

@[simp] theorem evalPolyCLM_zero : evalPolyCLM 0 = 0 := by ext ψ p; simp
@[simp] theorem evalPolyCLM_one : evalPolyCLM 1 = 1 := by ext ψ p; simp
@[simp] theorem evalPolyCLM_C (c : ℂ) : evalPolyCLM (C c) = c • 1 := by ext ψ p; simp
@[simp] theorem evalPolyCLM_X_zero : evalPolyCLM (X 0) = posXOp := by ext ψ p; simp
@[simp] theorem evalPolyCLM_X_one : evalPolyCLM (X 1) = posYOp := by ext ψ p; simp

@[simp] theorem evalPolyCLM_add (F G : MvPolynomial (Fin 2) ℂ) :
    evalPolyCLM (F + G) = evalPolyCLM F + evalPolyCLM G := by ext ψ p; simp [add_mul]

@[simp] theorem evalPolyCLM_sub (F G : MvPolynomial (Fin 2) ℂ) :
    evalPolyCLM (F - G) = evalPolyCLM F - evalPolyCLM G := by ext ψ p; simp [sub_mul]

@[simp] theorem evalPolyCLM_smul (c : ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    evalPolyCLM (c • F) = c • evalPolyCLM F := by ext ψ p; simp [mul_assoc]

@[simp] theorem evalPolyCLM_mul (F G : MvPolynomial (Fin 2) ℂ) :
    evalPolyCLM (F * G) = (evalPolyCLM F).comp (evalPolyCLM G) := by ext ψ p; simp [mul_assoc]

/-- Commutator `[∂_x, evalPolyCLM F] = evalPolyCLM (pderiv 0 F)`. -/
theorem partialXOp_comm_evalPolyCLM (F : MvPolynomial (Fin 2) ℂ) :
    ⁅partialXOp, evalPolyCLM F⁆ = evalPolyCLM (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Ring.lie_def]
  | add F₁ F₂ ih₁ ih₂ => simp only [evalPolyCLM_add, map_add, lie_add_right, ih₁, ih₂]
  | mul_X F i ih =>
    rw [evalPolyCLM_mul, ← ContinuousLinearMap.mul_def, lie_mul_right, ih, pderiv_mul]
    fin_cases i
    · simp [partialXOp_comm_posXOp, ContinuousLinearMap.mul_def]
    · simp [partialXOp_comm_posYOp, ContinuousLinearMap.mul_def]

/-- Commutator `[∂_y, evalPolyCLM F] = evalPolyCLM (pderiv 1 F)`. -/
theorem partialYOp_comm_evalPolyCLM (F : MvPolynomial (Fin 2) ℂ) :
    ⁅partialYOp, evalPolyCLM F⁆ = evalPolyCLM (pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Ring.lie_def]
  | add F₁ F₂ ih₁ ih₂ => simp only [evalPolyCLM_add, map_add, lie_add_right, ih₁, ih₂]
  | mul_X F i ih =>
    rw [evalPolyCLM_mul, ← ContinuousLinearMap.mul_def, lie_mul_right, ih, pderiv_mul]
    fin_cases i
    · simp [partialYOp_comm_posXOp, ContinuousLinearMap.mul_def]
    · simp [partialYOp_comm_posYOp, ContinuousLinearMap.mul_def]

/-- Schwartz-space Bopp-star representation `(3.7)` of a polynomial `F : MvPolynomial (Fin 2) ℂ`:
`ψ ↦ F *_{r,ϑ} ψ`. -/
noncomputable def starActionPoly (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) :=
  ∑ m ∈ Finset.range (F.totalDegree + 1),
    ∑ ij ∈ Finset.antidiagonal m,
      (((ϑ : ℂ) ^ m * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
        ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) •
        (evalPolyCLM ((pderiv (R := ℂ) 0)^[ij.1] ((pderiv (R := ℂ) 1)^[ij.2] F))).comp
          ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2))

theorem starActionPoly_def (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ F =
      ∑ m ∈ Finset.range (F.totalDegree + 1),
        ∑ ij ∈ Finset.antidiagonal m,
          (((ϑ : ℂ) ^ m * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
            ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) •
            (evalPolyCLM ((pderiv (R := ℂ) 0)^[ij.1] ((pderiv (R := ℂ) 1)^[ij.2] F))).comp
              ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2)) := rfl

/-- Truncation invariance of `starActionPoly` for any `N > F.totalDegree`. -/
theorem starActionPoly_eq_sum_range (r ϑ : ℝ) {F : MvPolynomial (Fin 2) ℂ}
    {N : ℕ} (hN : F.totalDegree < N) :
    starActionPoly r ϑ F =
      ∑ m ∈ Finset.range N,
        ∑ ij ∈ Finset.antidiagonal m,
          (((ϑ : ℂ) ^ m * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
            ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) •
            (evalPolyCLM ((pderiv (R := ℂ) 0)^[ij.1] ((pderiv (R := ℂ) 1)^[ij.2] F))).comp
              ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2)) := by
  rw [starActionPoly_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun m _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [iterate_pderiv_two_eq_zero_of_lt (by omega), evalPolyCLM_zero, ContinuousLinearMap.zero_comp,
    smul_zero]

@[simp] theorem starActionPoly_zero (r ϑ : ℝ) : starActionPoly r ϑ 0 = 0 := by
  rw [starActionPoly_def]; simp

@[simp] theorem starActionPoly_C (r ϑ : ℝ) (c : ℂ) : starActionPoly r ϑ (C c) = c • 1 := by
  rw [starActionPoly_def]; ext ψ p; simp

@[simp] theorem starActionPoly_one (r ϑ : ℝ) : starActionPoly r ϑ 1 = 1 := by
  simpa using starActionPoly_C r ϑ 1

theorem starActionPoly_add (r ϑ : ℝ) (F₁ F₂ : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (F₁ + F₂) = starActionPoly r ϑ F₁ + starActionPoly r ϑ F₂ := by
  let N := max (max F₁.totalDegree F₂.totalDegree) (F₁ + F₂).totalDegree + 1
  rw [starActionPoly_eq_sum_range r ϑ (N := N) (by omega),
    starActionPoly_eq_sum_range r ϑ (N := N) (by omega),
    starActionPoly_eq_sum_range r ϑ (N := N) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [iterate_pderiv_add, iterate_pderiv_add, evalPolyCLM_add,
    ContinuousLinearMap.add_comp, smul_add]

theorem starActionPoly_smul (r ϑ : ℝ) (c : ℂ) (F : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (c • F) = c • starActionPoly r ϑ F := by
  let N := max F.totalDegree (c • F).totalDegree + 1
  rw [starActionPoly_eq_sum_range r ϑ (N := N) (by omega),
    starActionPoly_eq_sum_range r ϑ (N := N) (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [iterate_pderiv_smul, iterate_pderiv_smul, evalPolyCLM_smul, ContinuousLinearMap.smul_comp,
    smul_comm]

theorem starActionPoly_sub (r ϑ : ℝ) (F₁ F₂ : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (F₁ - F₂) = starActionPoly r ϑ F₁ - starActionPoly r ϑ F₂ := by
  rw [sub_eq_add_neg, starActionPoly_add, ← neg_one_smul ℂ F₂, starActionPoly_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- Action of `X 0` under `starActionPoly r ϑ`. -/
theorem starActionPoly_X_zero (r ϑ : ℝ) :
    starActionPoly r ϑ (X 0) = posXOp + (ϑ : ℂ) • ncStarWeightLeft r • partialYOp := by
  have h1 : Finset.antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [starActionPoly_def, totalDegree_X, Finset.sum_range_succ, Finset.sum_range_one, h1,
    Finset.sum_pair (by decide)]
  ext ψ p; simp [smul_smul]

/-- Action of `X 1` under `starActionPoly r ϑ`. -/
theorem starActionPoly_X_one (r ϑ : ℝ) :
    starActionPoly r ϑ (X 1) = posYOp + (ϑ : ℂ) • ncStarWeightRight r • partialXOp := by
  have h1 : Finset.antidiagonal 1 = {(1, 0), (0, 1)} := by decide
  rw [starActionPoly_def, totalDegree_X, Finset.sum_range_succ, Finset.sum_range_one, h1,
    Finset.sum_pair (by decide)]
  ext ψ p; simp [smul_smul]

/-- Equation `(3.1)` for `x *^r ψ = X̂^r ψ` whenever `ħ ≠ 0`. -/
theorem starActionPoly_X_zero_eq_ncPosXOp (r : ℝ) {ħ ϑ : ℝ} (hħ : ħ ≠ 0) :
    starActionPoly r ϑ (X 0) = ncPosXOp r ħ ϑ := by
  rw [starActionPoly_X_zero, ncPosXOp_def, momYOp_def, ncStarWeightLeft_def, smul_smul, smul_smul]
  congr 2; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  push_cast; field_simp

/-- Equation `(3.1)` for `y *^r ψ = Ŷ^r ψ` whenever `ħ ≠ 0`. -/
theorem starActionPoly_X_one_eq_ncPosYOp (r : ℝ) {ħ ϑ : ℝ} (hħ : ħ ≠ 0) :
    starActionPoly r ϑ (X 1) = ncPosYOp r ħ ϑ := by
  rw [starActionPoly_X_one, ncPosYOp_def, momXOp_def, ncStarWeightRight_def, smul_smul, smul_smul]
  congr 2; have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  push_cast; field_simp

private lemma clm_comp_sum {ι : Type*} (s : Finset ι)
    (T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) (f : ι → 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    T.comp (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp (f i) := by ext ψ p; simp

private lemma iterate_pderiv_X_mul_self (a : Fin 2) (k : ℕ) (G : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a)^[k] (X a * G) =
      X a * (pderiv (R := ℂ) a)^[k] G + (k : ℂ) • (pderiv (R := ℂ) a)^[k - 1] G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Derivation.map_smul, pderiv_mul, pderiv_X_self,
      one_mul]
    rcases k with _ | k
    · simp [add_comm]
    · simp only [Nat.succ_sub_one, Function.iterate_succ_apply', Nat.cast_succ, add_smul,
        one_smul]
      abel

private lemma iterate_pderiv_X_mul_ne {a b : Fin 2} (hab : a ≠ b) (k : ℕ)
    (G : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a)^[k] (X b * G) = X b * (pderiv (R := ℂ) a)^[k] G := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_mul, pderiv_X_of_ne hab.symm, zero_mul, zero_add]
    exact congrArg (X b * ·) (Function.iterate_succ_apply' (pderiv (R := ℂ) a) k G).symm

private lemma comp_partialX_evalPoly (H : MvPolynomial (Fin 2) ℂ)
    (T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    (evalPolyCLM H).comp (partialXOp.comp T) =
      partialXOp.comp ((evalPolyCLM H).comp T) - (evalPolyCLM (pderiv 0 H)).comp T := by
  have h : partialXOp.comp (evalPolyCLM H) - (evalPolyCLM H).comp partialXOp =
      evalPolyCLM (pderiv 0 H) := partialXOp_comm_evalPolyCLM H
  have hcomm : (evalPolyCLM H).comp partialXOp =
      partialXOp.comp (evalPolyCLM H) - evalPolyCLM (pderiv 0 H) := by rw [← h]; abel
  rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc]

private lemma comp_partialY_evalPoly (H : MvPolynomial (Fin 2) ℂ)
    (T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) :
    (evalPolyCLM H).comp (partialYOp.comp T) =
      partialYOp.comp ((evalPolyCLM H).comp T) - (evalPolyCLM (pderiv 1 H)).comp T := by
  have h : partialYOp.comp (evalPolyCLM H) - (evalPolyCLM H).comp partialYOp =
      evalPolyCLM (pderiv 1 H) := partialYOp_comm_evalPolyCLM H
  have hcomm : (evalPolyCLM H).comp partialYOp =
      partialYOp.comp (evalPolyCLM H) - evalPolyCLM (pderiv 1 H) := by rw [← h]; abel
  rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_assoc]

private lemma starActionPoly_X_mul_aux (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (X 0 * F) =
      posXOp.comp (starActionPoly r ϑ F) +
        (ϑ : ℂ) • ncStarWeightLeft r • partialYOp.comp (starActionPoly r ϑ F) -
        (ϑ : ℂ) • ncStarWeightLeft r • starActionPoly r ϑ (pderiv 1 F) ∧
    starActionPoly r ϑ (X 1 * F) =
      posYOp.comp (starActionPoly r ϑ F) +
        (ϑ : ℂ) • ncStarWeightRight r • partialXOp.comp (starActionPoly r ϑ F) -
        (ϑ : ℂ) • ncStarWeightRight r • starActionPoly r ϑ (pderiv 0 F) := by
  let N := F.totalDegree + 2
  have hN0 : (X 0 * F).totalDegree < N :=
    (totalDegree_mul _ _).trans_lt (by rw [totalDegree_X]; omega)
  have hN1 : (X 1 * F).totalDegree < N :=
    (totalDegree_mul _ _).trans_lt (by rw [totalDegree_X]; omega)
  have hNF : F.totalDegree < F.totalDegree + 1 := Nat.lt_succ_self _
  have hNd1 : (pderiv (R := ℂ) 1 F).totalDegree < F.totalDegree + 1 :=
    (totalDegree_pderiv_le 1 F).trans_lt (by omega)
  have hNd0 : (pderiv (R := ℂ) 0 F).totalDegree < F.totalDegree + 1 :=
    (totalDegree_pderiv_le 0 F).trans_lt (by omega)
  have hfac_cast : ∀ k : ℕ, ((k.factorial : ℕ) : ℂ) ≠ 0 :=
    fun k ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpc : ∀ (a b : Fin 2) (k : ℕ) (P : MvPolynomial (Fin 2) ℂ),
      pderiv (R := ℂ) a ((pderiv (R := ℂ) b)^[k] P) =
        (pderiv (R := ℂ) b)^[k] (pderiv (R := ℂ) a P) :=
    fun a b k P ↦ (MvPolynomial.commute_pderiv a b).iterate_right k P
  have hpos_sum : ∀ op : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ),
      (∑ m ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal m,
        (((ϑ : ℂ) ^ m * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
          ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) •
          op.comp ((evalPolyCLM ((pderiv 0)^[ij.1] ((pderiv 1)^[ij.2] F))).comp
            ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2)))) =
        op.comp (starActionPoly r ϑ F) := fun op ↦ by
    rw [starActionPoly_eq_sum_range r ϑ (N := N) (by omega), clm_comp_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [clm_comp_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ (ContinuousLinearMap.comp_smul _ _ _).symm
  constructor
  · rw [starActionPoly_eq_sum_range r ϑ hN0]
    have hderiv0 : ∀ i j,
        (pderiv (R := ℂ) 0)^[i] ((pderiv (R := ℂ) 1)^[j] (X 0 * F)) =
          X 0 * (pderiv 0)^[i] ((pderiv 1)^[j] F) +
            (i : ℂ) • (pderiv 0)^[i - 1] ((pderiv 1)^[j] F) := fun i j ↦ by
      rw [iterate_pderiv_X_mul_ne (by decide : (1 : Fin 2) ≠ 0), iterate_pderiv_X_mul_self]
    simp_rw [hderiv0, evalPolyCLM_add, evalPolyCLM_mul, evalPolyCLM_X_zero, evalPolyCLM_smul,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, smul_add,
      Finset.sum_add_distrib, ContinuousLinearMap.comp_assoc]
    rw [hpos_sum posXOp, Finset.sum_range_succ']
    have hm0 : ∑ ij ∈ Finset.antidiagonal (0 : ℕ),
        (((ϑ : ℂ) ^ 0 * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
          ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) •
          ((ij.1 : ℂ) • (evalPolyCLM ((pderiv 0)^[ij.1 - 1] ((pderiv 1)^[ij.2] F))).comp
            ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2))) = 0 := by simp
    rw [hm0, add_zero, add_sub_assoc]
    congr 1
    rw [starActionPoly_eq_sum_range r ϑ hNF, starActionPoly_eq_sum_range r ϑ hNd1,
      clm_comp_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
    simp only [Nat.cast_zero, zero_smul, smul_zero, zero_add, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Function.Embedding.refl_apply, Prod.map,
      Nat.succ_sub_succ_eq_sub, tsub_zero, clm_comp_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hpow : partialYOp ^ ij.1.succ = partialYOp.comp (partialYOp ^ ij.1) := by
      rw [pow_succ', ContinuousLinearMap.mul_def]
    rw [hpow, ContinuousLinearMap.comp_assoc, comp_partialY_evalPoly]
    simp only [ContinuousLinearMap.comp_smul, hpc 1 0, ← Function.iterate_succ_apply']
    have hcoeff :
        (((ϑ : ℂ) ^ (m + 1) * ncStarWeightLeft r ^ (ij.1 + 1) * ncStarWeightRight r ^ ij.2) /
          (((ij.1 + 1).factorial * ij.2.factorial : ℕ) : ℂ)) * ((ij.1 + 1 : ℕ) : ℂ) =
        (ϑ : ℂ) * ncStarWeightLeft r *
          (((ϑ : ℂ) ^ m * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
            ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) := by
      have hi : ((ij.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hf1 := hfac_cast ij.1
      have hf2 := hfac_cast ij.2
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; field_simp; push_cast; ring
    rw [smul_smul, hcoeff, ← smul_smul, ← smul_smul, smul_sub, smul_sub, smul_sub,
      Function.iterate_succ_apply]
  · rw [starActionPoly_eq_sum_range r ϑ hN1]
    have hderiv1 : ∀ i j,
        (pderiv (R := ℂ) 0)^[i] ((pderiv (R := ℂ) 1)^[j] (X 1 * F)) =
          X 1 * (pderiv 0)^[i] ((pderiv 1)^[j] F) +
            (j : ℂ) • (pderiv 0)^[i] ((pderiv 1)^[j - 1] F) := fun i j ↦ by
      rw [iterate_pderiv_X_mul_self 1 j F, iterate_pderiv_add, iterate_pderiv_smul,
        iterate_pderiv_X_mul_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp_rw [hderiv1, evalPolyCLM_add, evalPolyCLM_mul, evalPolyCLM_X_one, evalPolyCLM_smul,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, smul_add,
      Finset.sum_add_distrib, ContinuousLinearMap.comp_assoc]
    rw [hpos_sum posYOp, Finset.sum_range_succ']
    have hm0 : ∑ ij ∈ Finset.antidiagonal (0 : ℕ),
        (((ϑ : ℂ) ^ 0 * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
          ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) •
          ((ij.2 : ℂ) • (evalPolyCLM ((pderiv 0)^[ij.1] ((pderiv 1)^[ij.2 - 1] F))).comp
            ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2))) = 0 := by simp
    rw [hm0, add_zero, add_sub_assoc]
    congr 1
    rw [starActionPoly_eq_sum_range r ϑ hNF, starActionPoly_eq_sum_range r ϑ hNd0,
      clm_comp_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.Nat.antidiagonal_succ', Finset.sum_cons, Finset.sum_map]
    simp only [Nat.cast_zero, zero_smul, smul_zero, zero_add, Function.Embedding.coe_prodMap,
      Function.Embedding.coeFn_mk, Function.Embedding.refl_apply, Prod.map,
      Nat.succ_sub_succ_eq_sub, tsub_zero, clm_comp_sum, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hcomm_p : Commute partialXOp partialYOp := by
      rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, partialXOp_comm_partialYOp]
    have hpow : (partialYOp ^ ij.1).comp (partialXOp ^ ij.2.succ) =
        partialXOp.comp ((partialYOp ^ ij.1).comp (partialXOp ^ ij.2)) := by
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
        pow_succ', ← mul_assoc, ← (hcomm_p.pow_right ij.1).eq, mul_assoc,
        ← ContinuousLinearMap.mul_def]
    rw [hpow, comp_partialX_evalPoly]
    simp only [ContinuousLinearMap.comp_smul, ← hpc 0 1, ← Function.iterate_succ_apply']
    have hcoeff :
        (((ϑ : ℂ) ^ (m + 1) * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ (ij.2 + 1)) /
          ((ij.1.factorial * (ij.2 + 1).factorial : ℕ) : ℂ)) * ((ij.2 + 1 : ℕ) : ℂ) =
        (ϑ : ℂ) * ncStarWeightRight r *
          (((ϑ : ℂ) ^ m * ncStarWeightLeft r ^ ij.1 * ncStarWeightRight r ^ ij.2) /
            ((ij.1.factorial * ij.2.factorial : ℕ) : ℂ)) := by
      have hi : ((ij.2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hf1 := hfac_cast ij.1
      have hf2 := hfac_cast ij.2
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; field_simp; push_cast; ring
    rw [smul_smul, hcoeff, ← smul_smul, ← smul_smul, smul_sub, smul_sub, smul_sub,
      Function.iterate_succ_apply]

/-- Left-multiplication homomorphism property for `X 0`. -/
theorem starActionPoly_polyStarMul_X_zero (r ϑ : ℝ) (G : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (polyStarMul r ϑ (X 0) G) =
      (starActionPoly r ϑ (X 0)).comp (starActionPoly r ϑ G) := by
  rw [polyStarMul_X_zero, starActionPoly_add, starActionPoly_smul, starActionPoly_smul,
    (starActionPoly_X_mul_aux r ϑ G).1, sub_add_cancel, starActionPoly_X_zero,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]

/-- Left-multiplication homomorphism property for `X 1`. -/
theorem starActionPoly_polyStarMul_X_one (r ϑ : ℝ) (G : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (polyStarMul r ϑ (X 1) G) =
      (starActionPoly r ϑ (X 1)).comp (starActionPoly r ϑ G) := by
  rw [polyStarMul_X_one, starActionPoly_add, starActionPoly_smul, starActionPoly_smul,
    (starActionPoly_X_mul_aux r ϑ G).2, sub_add_cancel, starActionPoly_X_one,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]

/-- Multiplicativity of the Bopp-star Schwartz action `(3.7)`:
`(F *_{r,ϑ} G) *_{r,ϑ} ψ = F *_{r,ϑ} (G *_{r,ϑ} ψ)`. -/
theorem starActionPoly_polyStarMul (r ϑ : ℝ) (F G : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ (polyStarMul r ϑ F G) =
      (starActionPoly r ϑ F).comp (starActionPoly r ϑ G) := by
  refine polyStar_induction r ϑ
    (fun A ↦ ∀ H, starActionPoly r ϑ (polyStarMul r ϑ A H) =
      (starActionPoly r ϑ A).comp (starActionPoly r ϑ H))
    (fun H ↦ by simp) (fun H ↦ by ext ψ p; simp)
    (fun A B hA hB H ↦ by
      simp only [polyStarMul_add_left, starActionPoly_add, ContinuousLinearMap.add_comp, hA, hB])
    (fun c A hA H ↦ by
      simp only [polyStarMul_smul_left, starActionPoly_smul, ContinuousLinearMap.smul_comp, hA])
    (fun A hA H ↦ by
      rw [polyStarMul_assoc, starActionPoly_polyStarMul_X_zero, hA,
        ← ContinuousLinearMap.comp_assoc, ← starActionPoly_polyStarMul_X_zero])
    (fun A hA H ↦ by
      rw [polyStarMul_assoc, starActionPoly_polyStarMul_X_one, hA,
        ← ContinuousLinearMap.comp_assoc, ← starActionPoly_polyStarMul_X_one])
    F G

/-- Bundled `ℂ`-algebra homomorphism from `PlaneStarPoly r ϑ` to continuous linear operators on
`𝓢(Plane2D, ℂ)` implementing the Bopp-star representation `(3.7)`. -/
noncomputable def starActionPolyAlgHom (r ϑ : ℝ) :
    PlaneStarPoly r ϑ →ₐ[ℂ] (𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ)) where
  toFun a := starActionPoly r ϑ a.toPoly
  map_one' := by simp
  map_mul' a b := by
    rw [PlaneStarPoly.toPoly_mul, starActionPoly_polyStarMul, ContinuousLinearMap.mul_def]
  map_zero' := by simp
  map_add' a b := by simpa using starActionPoly_add r ϑ a.toPoly b.toPoly
  commutes' c := by
    rw [PlaneStarPoly.toPoly_algebraMap, starActionPoly_C, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem starActionPolyAlgHom_apply (r ϑ : ℝ) (a : PlaneStarPoly r ϑ) :
    starActionPolyAlgHom r ϑ a = starActionPoly r ϑ a.toPoly := rfl

/-- Polynomial noncommutative `x`-gauge function `A^{nc}_x = ncFieldCoeffX · y` `(3.3)`. -/
noncomputable def ncGaugePolyX (r e ħ ϑ B : ℝ) : MvPolynomial (Fin 2) ℂ :=
  (ncFieldCoeffX r e ħ ϑ B : ℂ) • X 1

theorem ncGaugePolyX_def (r e ħ ϑ B : ℝ) :
    ncGaugePolyX r e ħ ϑ B = (ncFieldCoeffX r e ħ ϑ B : ℂ) • X 1 := rfl

/-- Polynomial noncommutative `y`-gauge function `A^{nc}_y = ncFieldCoeffY · x` `(3.3)`. -/
noncomputable def ncGaugePolyY (r e ħ ϑ B : ℝ) : MvPolynomial (Fin 2) ℂ :=
  (ncFieldCoeffY r e ħ ϑ B : ℂ) • X 0

theorem ncGaugePolyY_def (r e ħ ϑ B : ℝ) :
    ncGaugePolyY r e ħ ϑ B = (ncFieldCoeffY r e ħ ϑ B : ℂ) • X 0 := rfl

/-- Equation `(3.3)` for `x`: `starActionPoly r ϑ (ncGaugePolyX r e ħ ϑ B) = ncGaugeOpX r e ħ ϑ B`
whenever `ħ ≠ 0`. -/
theorem starActionPoly_ncGaugePolyX (r e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ) :
    starActionPoly r ϑ (ncGaugePolyX r e ħ ϑ B) = ncGaugeOpX r e ħ ϑ B := by
  rw [ncGaugePolyX_def, starActionPoly_smul, starActionPoly_X_one_eq_ncPosYOp r hħ, ncGaugeOpX_def]

/-- Equation `(3.3)` for `y`: `starActionPoly r ϑ (ncGaugePolyY r e ħ ϑ B) = ncGaugeOpY r e ħ ϑ B`
whenever `ħ ≠ 0`. -/
theorem starActionPoly_ncGaugePolyY (r e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ) :
    starActionPoly r ϑ (ncGaugePolyY r e ħ ϑ B) = ncGaugeOpY r e ħ ϑ B := by
  rw [ncGaugePolyY_def, starActionPoly_smul, starActionPoly_X_zero_eq_ncPosXOp r hħ, ncGaugeOpY_def]

/-- Equation `(3.4)` for `x`: `p̂_x - e A^{nc}_x *^r = Π̂^r_x` whenever `ħ ≠ 0`. -/
theorem kinMomXOp_eq_starActionPoly (r e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ) :
    momXOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyX r e ħ ϑ B) = kinMomXOp r e ħ ϑ B := by
  rw [starActionPoly_ncGaugePolyX r e hħ ϑ B, kinMomXOp_def]

/-- Equation `(3.4)` for `y`: `p̂_y - e A^{nc}_y *^r = Π̂^r_y` whenever `ħ ≠ 0`. -/
theorem kinMomYOp_eq_starActionPoly (r e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ) :
    momYOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyY r e ħ ϑ B) = kinMomYOp r e ħ ϑ B := by
  rw [starActionPoly_ncGaugePolyY r e hħ ϑ B, kinMomYOp_def]

/-- Equations `(3.13)–(3.15)` for `x`:
`(p̂_x - e A^{nc}_x *^r) = \bar{\Lambda}(r) (p̂_x - e_* A^{nc}_x)`. -/
theorem kinMomXOp_eq_lambdaBar_starActionPoly {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    momXOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyX r e ħ ϑ B) =
      (lambdaBar r e ħ ϑ B : ℂ) •
        (momXOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpX r e ħ ϑ B) := by
  rw [kinMomXOp_eq_starActionPoly r e hħ.ne' ϑ B, kinMomXOp_eq_lambdaBar_smul hħ hdisc]

/-- Equations `(3.13)–(3.15)` for `y`:
`(p̂_y - e A^{nc}_y *^r) = \bar{\Lambda}(r) (p̂_y - e_* A^{nc}_y)`. -/
theorem kinMomYOp_eq_lambdaBar_starActionPoly {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    momYOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyY r e ħ ϑ B) =
      (lambdaBar r e ħ ϑ B : ℂ) •
        (momYOp ħ - (effCharge r e ħ ϑ B : ℂ) • commGaugeOpY r e ħ ϑ B) := by
  rw [kinMomYOp_eq_starActionPoly r e hħ.ne' ϑ B, kinMomYOp_eq_lambdaBar_smul hħ hdisc]

/-- Bopp-star representation `(3.11)`–`(3.12)` of `landauSchwartzOp` whenever `ħ ≠ 0`:
`Ĥ^r = (1 / (2 m)) ((p̂_x - e A^{nc}_x *^r)^2 + (p̂_y - e A^{nc}_y *^r)^2)`. -/
theorem landauSchwartzOp_eq_starActionPoly (r mass e : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (ϑ B : ℝ) :
    let kinX := momXOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyX r e ħ ϑ B)
    let kinY := momYOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyY r e ħ ϑ B)
    landauSchwartzOp r mass e ħ ϑ B =
      ((1 / (2 * mass) : ℝ) : ℂ) • (kinX.comp kinX + kinY.comp kinY) := by
  intro kinX kinY
  dsimp only [kinX, kinY]
  rw [landauSchwartzOp_def, kinMomXOp_eq_starActionPoly r e hħ ϑ B,
    kinMomYOp_eq_starActionPoly r e hħ ϑ B]

/-- Renormalized Bopp-star representation `(3.16)–(3.19)` of `landauSchwartzOp` whenever
`0 < ħ`, `0 ≤ ncDisc r e ħ ϑ B`, and `mass ≠ 0`. -/
theorem landauSchwartzOp_eq_lambdaBar_starActionPoly {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hmass : mass ≠ 0) :
    let kinX := momXOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyX r e ħ ϑ B)
    let kinY := momYOp ħ - (e : ℂ) • starActionPoly r ϑ (ncGaugePolyY r e ħ ϑ B)
    ((1 / (2 * mass) : ℝ) : ℂ) • (kinX.comp kinX + kinY.comp kinY) =
      ((1 / (2 * effMass r mass e ħ ϑ B) : ℝ) : ℂ) •
        ((deformedMomXOp r e ħ ϑ B).comp (deformedMomXOp r e ħ ϑ B) +
          (deformedMomYOp r e ħ ϑ B).comp (deformedMomYOp r e ħ ϑ B)) := by
  intro kinX kinY
  dsimp only [kinX, kinY]
  rw [← landauSchwartzOp_eq_starActionPoly r mass e hħ.ne' ϑ B,
    landauSchwartzOp_eq_deformed hħ hdisc hmass]

private lemma no_smoothPlane_starZero_aux {ħ : ℝ} (hħ : ħ ≠ 0) (i : Fin 2)
    (posOp momOp : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))
    (hpos : ∀ u p, posOp u p = (p i : ℂ) * u p)
    (hcomm : ⁅posOp, momOp⁆ = (Complex.I * (ħ : ℂ)) • 1) :
    ¬ ∃ F : SmoothPlane, ∀ (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D),
      F ⟨p, trivial⟩ * ψ p = momOp ψ p := by
  rintro ⟨F, hF⟩
  let ψ := SchwartzMap.hermitePiSchwartz 2 0
  have hnz : ∃ p₀ : Plane2D, ψ p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact (SchwartzMap.hermitePiSchwartz_zero_ne_zero 2) (SchwartzMap.ext hall)
  obtain ⟨p₀, hp₀⟩ := hnz
  let u : 𝓢(Plane2D, ℂ) := posOp ψ - (p₀ i : ℂ) • ψ
  have hu0 : u p₀ = 0 := by simp [u, hpos]
  have hL : momOp u p₀ = 0 := by rw [← hF u p₀, hu0, mul_zero]
  have hmc : momOp (posOp ψ) = posOp (momOp ψ) - (Complex.I * (ħ : ℂ)) • ψ := by
    have h1 := congrArg (fun T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ) ↦ T ψ) hcomm
    rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      smul_apply, one_apply_eq_self] at h1
    change posOp (momOp ψ) - momOp (posOp ψ) = (Complex.I * (ħ : ℂ)) • ψ at h1
    rw [← h1]; abel
  have hR : momOp u p₀ = -(Complex.I * (ħ : ℂ)) * ψ p₀ := by
    simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hmc, hpos]
    ring
  rw [hR] at hL
  have hIħ : -(Complex.I * (ħ : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ))
  exact (mul_ne_zero hIħ hp₀) hL

/-- No-go theorem for `(3.2)` at `ϑ = 0` (`x`-momentum): no `F : SmoothPlane` represents
`momXOp ħ` by pointwise multiplication whenever `ħ ≠ 0`. -/
theorem no_smoothPlane_starZero_momXOp {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ ∃ F : SmoothPlane, ∀ (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D),
      F ⟨p, trivial⟩ * ψ p = momXOp ħ ψ p :=
  no_smoothPlane_starZero_aux hħ 0 posXOp (momXOp ħ) posXOp_apply (posXOp_comm_momXOp ħ)

/-- No-go theorem for `(3.2)` at `ϑ = 0` (`y`-momentum): no `F : SmoothPlane` represents
`momYOp ħ` by pointwise multiplication whenever `ħ ≠ 0`. -/
theorem no_smoothPlane_starZero_momYOp {ħ : ℝ} (hħ : ħ ≠ 0) :
    ¬ ∃ F : SmoothPlane, ∀ (ψ : 𝓢(Plane2D, ℂ)) (p : Plane2D),
      F ⟨p, trivial⟩ * ψ p = momYOp ħ ψ p :=
  no_smoothPlane_starZero_aux hħ 1 posYOp (momYOp ħ) posYOp_apply (posYOp_comm_momYOp ħ)

/-- Any operator `T` commuting with `starActionPoly r ϑ (X 0)` and `starActionPoly r ϑ (X 1)`
commutes with `starActionPoly r ϑ F` for every polynomial `F`. -/
theorem commute_starActionPoly_of_commute (r ϑ : ℝ) (T : 𝓢(Plane2D, ℂ) →L[ℂ] 𝓢(Plane2D, ℂ))
    (h0 : ⁅starActionPoly r ϑ (X 0), T⁆ = 0)
    (h1 : ⁅starActionPoly r ϑ (X 1), T⁆ = 0)
    (F : MvPolynomial (Fin 2) ℂ) : ⁅starActionPoly r ϑ F, T⁆ = 0 := by
  have hmul : ∀ A B, ⁅starActionPoly r ϑ A, T⁆ = 0 → ⁅starActionPoly r ϑ B, T⁆ = 0 →
      ⁅starActionPoly r ϑ (polyStarMul r ϑ A B), T⁆ = 0 := fun A B hA hB ↦ by
    rw [starActionPoly_polyStarMul, ← ContinuousLinearMap.mul_def, lie_swap, lie_mul_right,
      lie_swap T (starActionPoly r ϑ A), lie_swap T (starActionPoly r ϑ B), hA, hB]
    simp
  exact polyStar_induction r ϑ (fun A ↦ ⁅starActionPoly r ϑ A, T⁆ = 0)
    (by simp [Ring.lie_def]) (by simp [Ring.lie_def])
    (fun A B hA hB ↦ by rw [starActionPoly_add, lie_add_left, hA, hB, add_zero])
    (fun c A hA ↦ by rw [starActionPoly_smul, lie_smul_left, hA, smul_zero])
    (hmul (X 0) · h0) (hmul (X 1) · h1) F

/-- No-go theorem for `(3.2)` (`x`-momentum): for all `r, ϑ : ℝ` and `ħ ≠ 0`, no polynomial
`F : MvPolynomial (Fin 2) ℂ` has `starActionPoly r ϑ F = momXOp ħ`. -/
theorem no_poly_starAction_momXOp (r ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (F : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ F ≠ momXOp ħ := by
  intro heq
  have h0 : ⁅starActionPoly r ϑ (X 0), twoParamDualXOp r ħ ϑ⁆ = 0 := by
    rw [starActionPoly_X_zero_eq_ncPosXOp r hħ, ← twoParamPosXOp_def,
      twoParamPosXOp_comm_twoParamDualXOp]
  have h1 : ⁅starActionPoly r ϑ (X 1), twoParamDualXOp r ħ ϑ⁆ = 0 := by
    rw [starActionPoly_X_one_eq_ncPosYOp r hħ, ← twoParamPosYOp_def,
      twoParamPosYOp_comm_twoParamDualXOp]
  have hcomm := commute_starActionPoly_of_commute r ϑ (twoParamDualXOp r ħ ϑ) h0 h1 F
  rw [heq, momXOp_comm_twoParamDualXOp] at hcomm
  refine smul_one_ne_of_ne ?_ (hcomm.trans (zero_smul ℂ _).symm)
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hħ)

/-- No-go theorem for `(3.2)` (`y`-momentum): for all `r, ϑ : ℝ` and `ħ ≠ 0`, no polynomial
`F : MvPolynomial (Fin 2) ℂ` has `starActionPoly r ϑ F = momYOp ħ`. -/
theorem no_poly_starAction_momYOp (r ϑ : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) (F : MvPolynomial (Fin 2) ℂ) :
    starActionPoly r ϑ F ≠ momYOp ħ := by
  intro heq
  have h0 : ⁅starActionPoly r ϑ (X 0), twoParamDualYOp r ħ ϑ⁆ = 0 := by
    rw [starActionPoly_X_zero_eq_ncPosXOp r hħ, ← twoParamPosXOp_def,
      twoParamPosXOp_comm_twoParamDualYOp]
  have h1 : ⁅starActionPoly r ϑ (X 1), twoParamDualYOp r ħ ϑ⁆ = 0 := by
    rw [starActionPoly_X_one_eq_ncPosYOp r hħ, ← twoParamPosYOp_def,
      twoParamPosYOp_comm_twoParamDualYOp]
  have hcomm := commute_starActionPoly_of_commute r ϑ (twoParamDualYOp r ħ ϑ) h0 h1 F
  rw [heq, momYOp_comm_twoParamDualYOp] at hcomm
  refine smul_one_ne_of_ne ?_ (hcomm.trans (zero_smul ℂ _).symm)
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hħ)

end BoppStarRepresentation

end Papers.arxiv_2211_07192
