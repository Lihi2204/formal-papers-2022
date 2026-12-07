/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Behr, Georg Dolzmann, Klaus Hackl,
   Ghina Jezdan, "Analytical and numerical relaxation results for models in soil mechanics",
   arXiv:2212.11783 (arXiv:2212.11783v1), https://arxiv.org/abs/2212.11783, DOI:
   https://doi.org/10.1007/s00161-023-01225-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CoerciveEnvelope
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2212_11783.OneDimModelProblem

/-!
# Relaxation Candidate, Supporting Curves, and Differentiability (`arXiv:2212.11783`)

Formalization of the first half of Section 5 of Behr, Dolzmann, Hackl, and Jezdan,
*Analytical and numerical relaxation results for models in soil mechanics* (`arXiv:2212.11783v1`,
lines 478--594): Griewank--Rabier `(SG)` specialization, candidate supporting curves and triples,
the five-region phase-plane partition, the candidate relaxed energy `relaxedEnergy1D`, global
continuity, and the exact Fréchet gradient `relaxedEnergy1DGrad`.

## Main declarations

* `VariationalPlasticity.IsSubgradientTuple`,
  `VariationalPlasticity.condensedEnergy_caratheodory_subdifferential`,
  `VariationalPlasticity.convexEnvelopeOf_eq_of_isSubgradientTuple`,
  `VariationalPlasticity.convexEnvelopeOf_eq_taylor_of_isSubgradientTuple`.
* `VariationalPlasticity.alphaMin`--`VariationalPlasticity.betaInfty`,
  `VariationalPlasticity.condensedEnergy_betaMin_eq_taylor_alphaMin`,
  `VariationalPlasticity.condensedEnergy_betaMax_eq_taylor_alphaMax`,
  `VariationalPlasticity.hasGradientAt_condensedEnergy_rZero_yStar`,
  `VariationalPlasticity.condensedEnergy_rZero_yStarMin_eq_taylor`,
  `VariationalPlasticity.condensedEnergy_rZero_yStarMax_eq_taylor`.
* `VariationalPlasticity.relaxY1`--`VariationalPlasticity.relaxY4`,
  `VariationalPlasticity.regions5_union_eq_univ`, `VariationalPlasticity.regions5_pairwiseDisjoint`,
  `VariationalPlasticity.mem_relaxY1_imp_mem_Ioo`, `VariationalPlasticity.ne_yMid_of_mem_relaxY2`,
  `VariationalPlasticity.ne_zero_snd_of_mem_relaxY2`,
  `VariationalPlasticity.ne_zero_snd_of_mem_relaxY3`,
  `VariationalPlasticity.ne_zero_snd_of_mem_relaxY4`,
  `VariationalPlasticity.relaxY1_subset_regionY0`.
* `VariationalPlasticity.relaxedEnergy1D`, `VariationalPlasticity.relaxedEnergy1D_pair_neg_right`,
  `VariationalPlasticity.continuous_relaxedEnergy1D`, `VariationalPlasticity.relaxedEnergy1DGrad`,
  `VariationalPlasticity.hasGradientAt_relaxedEnergy1D_of_mem_strip`,
  `VariationalPlasticity.hasGradientAt_relaxedEnergy1D_of_lt`,
  `VariationalPlasticity.hasGradientAt_relaxedEnergy1D_of_gt`.

## Source correspondence

Read against `Behr_ea_2022.tex` (`arXiv:2212.11783v1`, Section 5):
* Eqs. (5.6)--(5.9) and (SG) (lines 478--499):
  `IsSubgradientTuple`, `condensedEnergy_caratheodory_subdifferential`,
  `convexEnvelopeOf_eq_of_isSubgradientTuple`, `convexEnvelopeOf_eq_taylor_of_isSubgradientTuple`.
* Supporting curves and triples (lines 507--556): `alphaMin`--`betaInfty` and supporting-plane
  identities.
* Theorem 1 (Section 5) regions and candidate formula/gradient (lines 558--594):
  `relaxY1`--`relaxY4`, `relaxedEnergy1D`, `continuous_relaxedEnergy1D`, `relaxedEnergy1DGrad`,
  `hasGradientAt_relaxedEnergy1D_of_mem_strip`, `hasGradientAt_relaxedEnergy1D_of_lt`,
  `hasGradientAt_relaxedEnergy1D_of_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_11783.VariationalPlasticity

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Griewank--Rabier Subgradient Tuple `(SG)` Specialization -/

section SubgradientTuple

/-- Subgradient optimality condition `(SG)` for a `q`-tuple of points
`y : Fin q → EuclideanSpace ℝ (Fin 2)` and common subgradient `v : EuclideanSpace ℝ (Fin 2)`:
`v` lies in the inner-product subdifferential of `f` at every `y i`, and all affine intercepts
`f (y i) - ⟪v, y i⟫_ℝ` coincide. -/
def IsSubgradientTuple (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : ℕ}
    (y : Fin q → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i : Fin q, v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
    (fun z ↦ (f z : EReal)) (y i)) ∧
    ∀ i j : Fin q, f (y i) - ⟪v, y i⟫_ℝ = f (y j) - ⟪v, y j⟫_ℝ

theorem isSubgradientTuple_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : ℕ}
    (y : Fin q → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    IsSubgradientTuple f y v = ((∀ i : Fin q,
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (f z : EReal)) (y i)) ∧
      ∀ i j : Fin q, f (y i) - ⟪v, y i⟫_ℝ = f (y j) - ⟪v, y j⟫_ℝ) := by rfl

@[simp, grind =] theorem isSubgradientTuple_iff {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℕ}
    {y : Fin q → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} :
    IsSubgradientTuple f y v ↔ (∀ i : Fin q,
      v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (f z : EReal)) (y i)) ∧
      ∀ i j : Fin q, f (y i) - ⟪v, y i⟫_ℝ = f (y j) - ⟪v, y j⟫_ℝ := Iff.rfl

/-- Characterization of `IsSubgradientTuple` in terms of global affine minorant inequalities. -/
theorem isSubgradientTuple_iff_forall_inner_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℕ}
    {y : Fin q → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} :
    IsSubgradientTuple f y v ↔
      (∀ i : Fin q, ∀ z : EuclideanSpace ℝ (Fin 2), f (y i) + ⟪v, z - y i⟫_ℝ ≤ f z) ∧
        ∀ i j : Fin q, f (y i) - ⟪v, y i⟫_ℝ = f (y j) - ⟪v, y j⟫_ℝ := by
  simp only [isSubgradientTuple_iff, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply,
    real_inner_comm]

/-- **Griewank--Rabier Carathéodory subdifferential attainment** for `condensedEnergy b r 0`: when
`0 < b` and `r` is admissible, every `y : EuclideanSpace ℝ (Fin 2)` is a strictly positive convex
combination of `1 ≤ q ≤ 3` pairwise distinct points satisfying `IsSubgradientTuple` with respect
to any subgradient `v ∈ ∂f_c(y)`. -/
theorem condensedEnergy_caratheodory_subdifferential {y_min y_max b : ℝ} {r : ℝ → ℝ}
    (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ∃ (q : ℕ) (w : Fin q → ℝ) (p : Fin q → EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2)),
      1 ≤ q ∧ q ≤ 3 ∧ Function.Injective p ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
        (∑ i, w i • p i = y) ∧
        (∑ i, w i * condensedEnergy b r 0 (p i) =
          Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y) ∧
        v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) z : EReal)) y ∧
        (∀ i, condensedEnergy b r 0 (p i) - ⟪v, p i⟫_ℝ =
          Convex.convexEnvelopeOf Set.univ (condensedEnergy b r 0) y - ⟪v, y⟫_ℝ) ∧
        IsSubgradientTuple (condensedEnergy b r 0) p v := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := condensedEnergy b r 0
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_condensedEnergy hr.continuous 0).lowerSemicontinuous
  have hf_sup : Tendsto (fun z ↦ f z / ‖z‖) (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    tendsto_condensedEnergy_div_norm_atTop hb hr.nonneg
  have hf_bdd := Convex.bddBelow_range_of_lowerSemicontinuous_superlinear hf_lsc hf_sup
  obtain ⟨w₀, p₀, hw₀_nn, hw₀_sum, hcomb₀, hatt₀⟩ :=
    Convex.exists_caratheodory_convexEnvelopeOf_univ hf_lsc hf_sup y
  obtain ⟨v, hv⟩ := Convex.inner_subdifferential_convexEnvelopeOf_univ_nonempty hf_lsc hf_sup y
  let n := Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1
  have hfin : n = 3 := by dsimp [n]; rw [finrank_euclideanSpace_fin]
  let s₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < w₀ i
  have hs₀_ne : s₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ i, w₀ i = 0 := fun i ↦ by
      have hnot : i ∉ s₀ := hemp ▸ Finset.notMem_empty i
      simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hw₀_nn i)
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ hall0 i]
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := s₀.image p₀
  let e : Fin T.card ≃ T := (Finset.equivFin T).symm
  let p : Fin T.card → EuclideanSpace ℝ (Fin 2) := fun i ↦ (e i).1
  let w : Fin T.card → ℝ := fun i ↦ ∑ j ∈ s₀ with p₀ j = p i, w₀ j
  have hw_s₀ : ∀ i ∉ s₀, w₀ i = 0 := fun i hi ↦ by
    simp only [s₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hw₀_nn i)
  have hsum_reduce : ∀ {M : Type} [AddCommMonoid M] (g : Fin n → EuclideanSpace ℝ (Fin 2) → M)
      (g₀ : Fin n → M), (∀ j, g j (p₀ j) = g₀ j) → (∀ j ∉ s₀, g₀ j = 0) →
      ∑ i, (∑ j ∈ s₀ with p₀ j = p i, g j (p i)) = ∑ j, g₀ j := fun g g₀ hg hg₀ ↦ by
    calc ∑ i, (∑ j ∈ s₀ with p₀ j = p i, g j (p i))
        = ∑ z ∈ T.attach, ∑ j ∈ s₀ with p₀ j = z.1, g j z.1 :=
          Equiv.sum_comp e (fun z : T ↦ ∑ j ∈ s₀ with p₀ j = z.1, g j z.1)
      _ = ∑ z ∈ T, ∑ j ∈ s₀ with p₀ j = z, g₀ j := by
          rw [Finset.sum_attach T (fun z ↦ ∑ j ∈ s₀ with p₀ j = z, g j z)]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j hj ↦ by
            rw [← (Finset.mem_filter.mp hj).2, hg j]
      _ = ∑ j ∈ s₀, g₀ j :=
          Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem p₀ hj) g₀
      _ = ∑ j, g₀ j := Finset.sum_subset (Finset.subset_univ s₀) fun j _ hj ↦ hg₀ j hj
  have hpick : ∀ i : Fin T.card, ∃ j ∈ s₀, p i = p₀ j := fun i ↦
    let ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (e i).2; ⟨j, hj, hj_eq.symm⟩
  have heq_sub : ∀ i, f (p i) - ⟪v, p i⟫_ℝ = Convex.convexEnvelopeOf Set.univ f y - ⟪v, y⟫_ℝ :=
    fun i ↦ let ⟨j, hj, hpj⟩ := hpick i; hpj ▸
      Convex.eq_sub_inner_of_caratheodory_mem_subdifferential hf_bdd (fun k _ ↦ hw₀_nn k)
        hw₀_sum hcomb₀ hatt₀ hv (Finset.mem_univ j) (Finset.mem_filter.mp hj).2
  have hmem_sub : ∀ i, v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun z ↦ (f z : EReal)) (p i) := fun i ↦ let ⟨j, hj, hpj⟩ := hpick i; hpj ▸
    Convex.mem_inner_subdifferential_of_caratheodory_mem_subdifferential hf_bdd
      (fun k _ ↦ hw₀_nn k) hw₀_sum hcomb₀ hatt₀ hv (Finset.mem_univ j)
      (Finset.mem_filter.mp hj).2
  refine ⟨T.card, w, p, v, Finset.card_pos.mpr (hs₀_ne.image p₀),
    (Finset.card_image_le.trans (Finset.card_le_univ s₀)).trans (by simp [hfin]),
    Subtype.val_injective.comp e.injective, fun i ↦ ?_,
    (hsum_reduce (fun _ _ ↦ w₀ _) w₀ (fun _ ↦ rfl) hw_s₀).trans hw₀_sum, ?_, ?_, hv, heq_sub,
    ⟨hmem_sub, fun i j ↦ by rw [heq_sub i, heq_sub j]⟩⟩
  · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.mem_image.mp (e i).2
    exact lt_of_lt_of_le (Finset.mem_filter.mp hj₀).2
      (Finset.single_le_sum (fun j _ ↦ hw₀_nn j) (Finset.mem_filter.mpr ⟨hj₀, hj₀_eq⟩))
  · rw [show ∑ i, w i • p i = ∑ i, ∑ j ∈ s₀ with p₀ j = p i, w₀ j • p i from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul]
    exact (hsum_reduce (fun j z ↦ w₀ j • z) (fun j ↦ w₀ j • p₀ j) (fun _ ↦ rfl)
      fun j hj ↦ by rw [hw_s₀ j hj, zero_smul]).trans hcomb₀
  · rw [show ∑ i, w i * f (p i) = ∑ i, ∑ j ∈ s₀ with p₀ j = p i, w₀ j * f (p i) from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _]
    exact (hsum_reduce (fun j z ↦ w₀ j * f z) (fun j ↦ w₀ j * f (p₀ j)) (fun _ ↦ rfl)
      fun j hj ↦ by rw [hw_s₀ j hj, zero_mul]).trans hatt₀

/-- Subgradient-hull optimality criterion specialized to `IsSubgradientTuple`: if `y` and `v`
satisfy `IsSubgradientTuple f y v`, then `convexEnvelopeOf Set.univ f` evaluates to
`∑ i, w i * f (y i)` at every convex combination `∑ i, w i • y i`. -/
theorem convexEnvelopeOf_eq_of_isSubgradientTuple {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℕ}
    {y : Fin q → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (hsg : IsSubgradientTuple f y v)
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    Convex.convexEnvelopeOf Set.univ f (∑ i, w i • y i) = ∑ i, w i * f (y i) := by
  obtain ⟨hsub, heq⟩ := isSubgradientTuple_iff_forall_inner_le.mp hsg
  exact Convex.convexEnvelopeOf_eq_of_subgradientCondition (fun i _ z ↦ hsub i z)
    (fun i _ j _ ↦ heq i j) (fun i _ ↦ hw i) hsum

/-- Differentiable subgradient-hull optimality criterion specialized to `IsSubgradientTuple`: if
`IsSubgradientTuple f y v` holds and `f` admits gradient `g` at some `y i₀`, then `v = g` and
`convexEnvelopeOf Set.univ f (∑ i, w i • y i) = f (y i₀) + ⟪g, (∑ i, w i • y i) - y i₀⟫_ℝ`. -/
theorem convexEnvelopeOf_eq_taylor_of_isSubgradientTuple {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℕ}
    {y : Fin q → EuclideanSpace ℝ (Fin 2)} {v g : EuclideanSpace ℝ (Fin 2)}
    (hsg : IsSubgradientTuple f y v)
    (i₀ : Fin q) (hg : HasGradientAt f g (y i₀))
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    v = g ∧
      Convex.convexEnvelopeOf Set.univ f (∑ i, w i • y i) =
        f (y i₀) + ⟪g, (∑ i, w i • y i) - y i₀⟫_ℝ := by
  obtain ⟨hsub, heq⟩ := isSubgradientTuple_iff_forall_inner_le.mp hsg
  exact Convex.convexEnvelopeOf_eq_taylor_of_subgradientCondition (fun i _ z ↦ hsub i z)
    (fun i _ j _ ↦ heq i j) (Finset.mem_univ i₀) hg (fun i _ ↦ hw i) hsum

end SubgradientTuple

/-! ### 2. Candidate Supporting Curves and Triples -/

section SupportingCurves

/-- Lower-branch supporting curve `α_min^±(s) = (y_min + s, sgn * √b * s)` in `Y₀`. -/
noncomputable def alphaMin (y_min b sgn s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair (y_min + s) (sgn * √b * s)
theorem alphaMin_def (y_min b sgn s : ℝ) :
    alphaMin y_min b sgn s = pair (y_min + s) (sgn * √b * s) := by rfl
@[simp, grind =] theorem alphaMin_apply_zero (y_min b sgn s : ℝ) :
    alphaMin y_min b sgn s 0 = y_min + s := by simp [alphaMin_def]
@[simp, grind =] theorem alphaMin_apply_one (y_min b sgn s : ℝ) :
    alphaMin y_min b sgn s 1 = sgn * √b * s := by simp [alphaMin_def]

/-- Outer-boundary partner `β_min^±(s) = (y_min, sgn * ((b + 1) / √b) * s)` on `∂Ỹ`. -/
noncomputable def betaMin (y_min b sgn s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair y_min (sgn * ((b + 1) / √b) * s)
theorem betaMin_def (y_min b sgn s : ℝ) :
    betaMin y_min b sgn s = pair y_min (sgn * ((b + 1) / √b) * s) := by rfl
@[simp, grind =] theorem betaMin_apply_zero (y_min b sgn s : ℝ) :
    betaMin y_min b sgn s 0 = y_min := by simp [betaMin_def]
@[simp, grind =] theorem betaMin_apply_one (y_min b sgn s : ℝ) :
    betaMin y_min b sgn s 1 = sgn * ((b + 1) / √b) * s := by simp [betaMin_def]

/-- Upper-branch supporting curve `α_max^±(s) = (y_max - s, sgn * √b * s)` in `Y₀`. -/
noncomputable def alphaMax (y_max b sgn s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair (y_max - s) (sgn * √b * s)
theorem alphaMax_def (y_max b sgn s : ℝ) :
    alphaMax y_max b sgn s = pair (y_max - s) (sgn * √b * s) := by rfl
@[simp, grind =] theorem alphaMax_apply_zero (y_max b sgn s : ℝ) :
    alphaMax y_max b sgn s 0 = y_max - s := by simp [alphaMax_def]
@[simp, grind =] theorem alphaMax_apply_one (y_max b sgn s : ℝ) :
    alphaMax y_max b sgn s 1 = sgn * √b * s := by simp [alphaMax_def]

/-- Outer-boundary partner `β_max^±(s) = (y_max, sgn * ((b + 1) / √b) * s)` on `∂Ỹ`. -/
noncomputable def betaMax (y_max b sgn s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair y_max (sgn * ((b + 1) / √b) * s)
theorem betaMax_def (y_max b sgn s : ℝ) :
    betaMax y_max b sgn s = pair y_max (sgn * ((b + 1) / √b) * s) := by rfl
@[simp, grind =] theorem betaMax_apply_zero (y_max b sgn s : ℝ) :
    betaMax y_max b sgn s 0 = y_max := by simp [betaMax_def]
@[simp, grind =] theorem betaMax_apply_one (y_max b sgn s : ℝ) :
    betaMax y_max b sgn s 1 = sgn * ((b + 1) / √b) * s := by simp [betaMax_def]

/-- Intersection pinch vertex `y_*^± = (yMid, sgn * √b * halfWidth)` of `α_min^±` and `α_max^±`. -/
noncomputable def yStar (y_min y_max b sgn : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair (yMid y_min y_max) (sgn * √b * halfWidth y_min y_max)
theorem yStar_def (y_min y_max b sgn : ℝ) :
    yStar y_min y_max b sgn = pair (yMid y_min y_max) (sgn * √b * halfWidth y_min y_max) := by rfl
@[simp, grind =] theorem yStar_apply_zero (y_min y_max b sgn : ℝ) :
    yStar y_min y_max b sgn 0 = yMid y_min y_max := by simp [yStar_def]
@[simp, grind =] theorem yStar_apply_one (y_min y_max b sgn : ℝ) :
    yStar y_min y_max b sgn 1 = sgn * √b * halfWidth y_min y_max := by simp [yStar_def]

/-- Left outer triangle vertex `y_{* min}^± = (y_min, sgn * ((b + 1) / √b) * halfWidth)`. -/
noncomputable def yStarMin (y_min y_max b sgn : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair y_min (sgn * ((b + 1) / √b) * halfWidth y_min y_max)
theorem yStarMin_def (y_min y_max b sgn : ℝ) :
    yStarMin y_min y_max b sgn = pair y_min (sgn * ((b + 1) / √b) * halfWidth y_min y_max) := by rfl
@[simp, grind =] theorem yStarMin_apply_zero (y_min y_max b sgn : ℝ) :
    yStarMin y_min y_max b sgn 0 = y_min := by simp [yStarMin_def]
@[simp, grind =] theorem yStarMin_apply_one (y_min y_max b sgn : ℝ) :
    yStarMin y_min y_max b sgn 1 = sgn * ((b + 1) / √b) * halfWidth y_min y_max := by
  simp [yStarMin_def]

/-- Right outer triangle vertex `y_{* max}^± = (y_max, sgn * ((b + 1) / √b) * halfWidth)`. -/
noncomputable def yStarMax (y_min y_max b sgn : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pair y_max (sgn * ((b + 1) / √b) * halfWidth y_min y_max)
theorem yStarMax_def (y_min y_max b sgn : ℝ) :
    yStarMax y_min y_max b sgn = pair y_max (sgn * ((b + 1) / √b) * halfWidth y_min y_max) := by rfl
@[simp, grind =] theorem yStarMax_apply_zero (y_min y_max b sgn : ℝ) :
    yStarMax y_min y_max b sgn 0 = y_max := by simp [yStarMax_def]
@[simp, grind =] theorem yStarMax_apply_one (y_min y_max b sgn : ℝ) :
    yStarMax y_min y_max b sgn 1 = sgn * ((b + 1) / √b) * halfWidth y_min y_max := by
  simp [yStarMax_def]

/-- Left asymptotic boundary curve `α_∞^±(s) = (y_min, sgn * s)`. -/
noncomputable def alphaInfty (y_min sgn s : ℝ) : EuclideanSpace ℝ (Fin 2) := pair y_min (sgn * s)
theorem alphaInfty_def (y_min sgn s : ℝ) : alphaInfty y_min sgn s = pair y_min (sgn * s) := by rfl
@[simp, grind =] theorem alphaInfty_apply_zero (y_min sgn s : ℝ) :
    alphaInfty y_min sgn s 0 = y_min := by simp [alphaInfty_def]
@[simp, grind =] theorem alphaInfty_apply_one (y_min sgn s : ℝ) :
    alphaInfty y_min sgn s 1 = sgn * s := by simp [alphaInfty_def]

/-- Right asymptotic boundary curve `β_∞^±(s) = (y_max, sgn * s)`. -/
noncomputable def betaInfty (y_max sgn s : ℝ) : EuclideanSpace ℝ (Fin 2) := pair y_max (sgn * s)
theorem betaInfty_def (y_max sgn s : ℝ) : betaInfty y_max sgn s = pair y_max (sgn * s) := by rfl
@[simp, grind =] theorem betaInfty_apply_zero (y_max sgn s : ℝ) :
    betaInfty y_max sgn s 0 = y_max := by simp [betaInfty_def]
@[simp, grind =] theorem betaInfty_apply_one (y_max sgn s : ℝ) :
    betaInfty y_max sgn s 1 = sgn * s := by simp [betaInfty_def]

theorem alphaMin_halfWidth (y_min y_max b sgn : ℝ) :
    alphaMin y_min b sgn (halfWidth y_min y_max) = yStar y_min y_max b sgn := by
  ext i; fin_cases i <;> simp [yMid_def, halfWidth_def]; ring
theorem alphaMax_halfWidth (y_min y_max b sgn : ℝ) :
    alphaMax y_max b sgn (halfWidth y_min y_max) = yStar y_min y_max b sgn := by
  ext i; fin_cases i <;> simp [yMid_def, halfWidth_def]; ring
theorem betaMin_halfWidth (y_min y_max b sgn : ℝ) :
    betaMin y_min b sgn (halfWidth y_min y_max) = yStarMin y_min y_max b sgn := by rfl
theorem betaMax_halfWidth (y_min y_max b sgn : ℝ) :
    betaMax y_max b sgn (halfWidth y_min y_max) = yStarMax y_min y_max b sgn := by rfl

private lemma condensedEnergy_beta_eq_taylor_alpha_aux {y_bd σ b sgn s : ℝ} {r : ℝ → ℝ}
    (hb : 0 < b) (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) (hs : 0 ≤ s)
    (hr_bd : r y_bd = 0) (hr_pt : √b * s ≤ r (y_bd + σ * s)) :
    condensedEnergy b r 0 (pair y_bd (sgn * ((b + 1) / √b) * s)) =
      condensedEnergy b r 0 (pair (y_bd + σ * s) (sgn * √b * s)) +
        ⟪pair (y_bd + σ * s) (sgn * √b * s),
          pair y_bd (sgn * ((b + 1) / √b) * s) - pair (y_bd + σ * s) (sgn * √b * s)⟫_ℝ := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hmax_a : max 0 (|sgn * √b * s| - r (y_bd + σ * s)) = 0 := by
    rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hb_sqrt, abs_of_nonneg hs]
    exact max_eq_left (sub_nonpos.mpr hr_pt)
  have hmax_b : max 0 (|sgn * ((b + 1) / √b) * s| - r y_bd) = |sgn * ((b + 1) / √b) * s| := by
    rw [hr_bd, sub_zero, max_eq_right (abs_nonneg _)]
  simp only [condensedEnergy_def, pair_apply_zero, pair_apply_one, sub_zero, inner_fin2,
    PiLp.sub_apply]
  rw [hmax_a, hmax_b, sq_abs]
  set sb : ℝ := √b
  have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
  norm_num; field_simp [hb_sqrt.ne']
  ring_nf; rw [hsb, hsgn_sq, hσ_sq]; ring

/-- Supporting-plane equality
`f(β_min^±(s)) = f(α_min^±(s)) + ⟪α_min^±(s), β_min^±(s) - α_min^±(s)⟫`
whenever `r y_min = 0` and `√b * s ≤ r (y_min + s)`. -/
theorem condensedEnergy_betaMin_eq_taylor_alphaMin {y_min b sgn s : ℝ} {r : ℝ → ℝ}
    (hb : 0 < b) (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) (hs : 0 ≤ s)
    (hr_min : r y_min = 0) (hr_pt : √b * s ≤ r (y_min + s)) :
    condensedEnergy b r 0 (betaMin y_min b sgn s) =
      condensedEnergy b r 0 (alphaMin y_min b sgn s) +
        ⟪alphaMin y_min b sgn s, betaMin y_min b sgn s - alphaMin y_min b sgn s⟫_ℝ := by
  simpa only [alphaMin_def, betaMin_def, one_mul] using
    condensedEnergy_beta_eq_taylor_alpha_aux (σ := 1) hb (Or.inr rfl) hsgn hs hr_min
      (by simpa using hr_pt)

/-- Supporting-plane equality
`f(β_max^±(s)) = f(α_max^±(s)) + ⟪α_max^±(s), β_max^±(s) - α_max^±(s)⟫`
whenever `r y_max = 0` and `√b * s ≤ r (y_max - s)`. -/
theorem condensedEnergy_betaMax_eq_taylor_alphaMax {y_max b sgn s : ℝ} {r : ℝ → ℝ}
    (hb : 0 < b) (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) (hs : 0 ≤ s)
    (hr_max : r y_max = 0) (hr_pt : √b * s ≤ r (y_max - s)) :
    condensedEnergy b r 0 (betaMax y_max b sgn s) =
      condensedEnergy b r 0 (alphaMax y_max b sgn s) +
        ⟪alphaMax y_max b sgn s, betaMax y_max b sgn s - alphaMax y_max b sgn s⟫_ℝ := by
  simpa only [alphaMax_def, betaMax_def, neg_mul, one_mul, ← sub_eq_add_neg] using
    condensedEnergy_beta_eq_taylor_alpha_aux (σ := -1) hb (Or.inl rfl) hsgn hs hr_max
      (by simpa [sub_eq_add_neg] using hr_pt)

private lemma isLittleO_quad_fin2 (y : EuclideanSpace ℝ (Fin 2)) (C : ℝ) (hC : 0 ≤ C)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ∀ z, |φ z| ≤ C * ‖z - y‖ ^ 2) :
    φ =o[𝓝 y] fun z ↦ z - y := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · filter_upwards with z
    have h0 := (hφ z).trans_eq (zero_mul _)
    have h1 := h0.trans (mul_nonneg hε.le (norm_nonneg (z - y)))
    simpa only [Real.norm_eq_abs] using h1
  · filter_upwards [Metric.ball_mem_nhds y (div_pos hε hC_pos)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hle : C * ‖z - y‖ ≤ ε := (le_div_iff₀' hC_pos).mp hz.le
    calc ‖φ z‖ = |φ z| := Real.norm_eq_abs _
      _ ≤ C * ‖z - y‖ ^ 2 := hφ z
      _ = C * ‖z - y‖ * ‖z - y‖ := by ring
      _ ≤ ε * ‖z - y‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma abs_coord_sub_le_norm (z y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i - y i| ≤ ‖z - y‖ := by
  have hsq : (z i - y i) ^ 2 ≤ ‖z - y‖ ^ 2 := by
    rw [norm_sq_fin2, PiLp.sub_apply, PiLp.sub_apply]
    fin_cases i <;> dsimp <;> [linarith [sq_nonneg (z 1 - y 1)]; linarith [sq_nonneg (z 0 - y 0)]]
  exact (sq_le_sq.mp (by simpa only [sq_abs] using hsq)).trans_eq (abs_of_nonneg (norm_nonneg _))

/-- At `yStar y_min y_max b sgn` (`sgn ∈ {-1, 1}`), `condensedEnergy b (rZero y_min y_max b) 0` is
Fréchet differentiable with gradient `yStar y_min y_max b sgn` (even though `rZero` has a kink at
`yMid`). -/
theorem hasGradientAt_condensedEnergy_rZero_yStar {y_min y_max b sgn : ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) :
    HasGradientAt (condensedEnergy b (rZero y_min y_max b) 0)
      (yStar y_min y_max b sgn) (yStar y_min y_max b sgn) := by
  rw [hasGradientAt_iff_isLittleO]
  let y₀ : EuclideanSpace ℝ (Fin 2) := yStar y_min y_max b sgn
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hw_nn : 0 ≤ halfWidth y_min y_max := (halfWidth_pos hymm).le
  have hy₀_r : rZero y_min y_max b (y₀ 0) = √b * halfWidth y_min y_max := by
    simpa [y₀, yStar_apply_zero] using rZero_mid hymm.le
  have hy₀_abs : |y₀ 1| = rZero y_min y_max b (y₀ 0) := by
    rw [hy₀_r, yStar_apply_one, abs_mul, abs_mul, hsgn_abs, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg b), abs_of_nonneg hw_nn]
  have hr_lip : ∀ x : ℝ, |rZero y_min y_max b x - rZero y_min y_max b (y₀ 0)| ≤
      √b * |x - y₀ 0| := fun x ↦ by
    rw [hy₀_r, rZero_eq_max]
    by_cases hle : 0 ≤ √b * (halfWidth y_min y_max - |x - yMid y_min y_max|)
    · rw [max_eq_right hle, show √b * (halfWidth y_min y_max - |x - yMid y_min y_max|) -
          √b * halfWidth y_min y_max = -(√b * |x - y₀ 0|) by simp [y₀, yStar_apply_zero]; ring,
        abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg b), abs_abs]
    · rw [max_eq_left (not_le.mp hle).le, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg b) hw_nn)]
      have hlt := not_le.mp hle; simp only [y₀, yStar_apply_zero]; nlinarith
  refine isLittleO_quad_fin2 y₀ (1 / 2 + (1 + √b) ^ 2 / (2 * (b + 1))) (by positivity) fun z ↦ ?_
  have hnsq : (z 0 - y₀ 0) ^ 2 + (z 1 - y₀ 1) ^ 2 = ‖z - y₀‖ ^ 2 := by rw [norm_sq_fin2]; simp
  have hpen_le : max 0 (|z 1| - rZero y_min y_max b (z 0)) ≤ (1 + √b) * ‖z - y₀‖ := by
    have hz0 := abs_coord_sub_le_norm z y₀ 0; have hz1 := abs_coord_sub_le_norm z y₀ 1
    have h1 := abs_sub_abs_le_abs_sub (z 1) (y₀ 1)
    have h2 := neg_le_abs (rZero y_min y_max b (z 0) - rZero y_min y_max b (y₀ 0))
    exact max_le (mul_nonneg (by positivity) (norm_nonneg _))
      (by linarith [hr_lip (z 0), mul_le_mul_of_nonneg_left hz0 (Real.sqrt_nonneg b)])
  have hpen_sq : (max 0 (|z 1| - rZero y_min y_max b (z 0))) ^ 2 / (2 * (b + 1)) ≤
      (1 + √b) ^ 2 / (2 * (b + 1)) * ‖z - y₀‖ ^ 2 := by
    have hsq := (pow_le_pow_left₀ (le_max_left _ _) hpen_le 2).trans_eq (mul_pow _ _ _)
    calc _ ≤ ((1 + √b) ^ 2 * ‖z - y₀‖ ^ 2) / (2 * (b + 1)) :=
          div_le_div_of_nonneg_right hsq (by linarith)
      _ = _ := by ring
  have hval : condensedEnergy b (rZero y_min y_max b) 0 z -
      condensedEnergy b (rZero y_min y_max b) 0 y₀ - ⟪y₀, z - y₀⟫_ℝ =
      (1 / 2 : ℝ) * ‖z - y₀‖ ^ 2 -
        (max 0 (|z 1| - rZero y_min y_max b (z 0))) ^ 2 / (2 * (b + 1)) := by
    simp only [condensedEnergy_def, sub_zero]
    rw [hy₀_abs, sub_self, max_eq_left le_rfl, ← hnsq]
    simp only [zero_pow two_ne_zero, zero_div, inner_fin2, PiLp.sub_apply]; ring
  rw [hval]
  calc _ ≤ |(1 / 2 : ℝ) * ‖z - y₀‖ ^ 2| +
        |(max 0 (|z 1| - rZero y_min y_max b (z 0))) ^ 2 / (2 * (b + 1))| := abs_sub _ _
    _ = (1 / 2 : ℝ) * ‖z - y₀‖ ^ 2 +
        (max 0 (|z 1| - rZero y_min y_max b (z 0))) ^ 2 / (2 * (b + 1)) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    _ ≤ (1 / 2 + (1 + √b) ^ 2 / (2 * (b + 1))) * ‖z - y₀‖ ^ 2 := by linarith

/-- Supporting-plane equality for `yStarMin` with respect to `T_{yStar}(condensedEnergy b r₀ 0)`. -/
theorem condensedEnergy_rZero_yStarMin_eq_taylor {y_min y_max b sgn : ℝ}
    (hymm : y_min ≤ y_max) (hb : 0 < b) (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) :
    condensedEnergy b (rZero y_min y_max b) 0 (yStarMin y_min y_max b sgn) =
      condensedEnergy b (rZero y_min y_max b) 0 (yStar y_min y_max b sgn) +
        ⟪yStar y_min y_max b sgn, yStarMin y_min y_max b sgn - yStar y_min y_max b sgn⟫_ℝ := by
  have hw : 0 ≤ halfWidth y_min y_max := by rw [halfWidth_def]; linarith
  have hr_pt : √b * halfWidth y_min y_max ≤
      rZero y_min y_max b (y_min + halfWidth y_min y_max) := by
    rw [show y_min + halfWidth y_min y_max = yMid y_min y_max by rw [halfWidth_def, yMid_def]; ring,
      rZero_mid hymm]
  simpa only [alphaMin_halfWidth, betaMin_halfWidth] using
    condensedEnergy_betaMin_eq_taylor_alphaMin hb hsgn hw (rZero_left hymm) hr_pt

/-- Supporting-plane equality for `yStarMax` with respect to `T_{yStar}(condensedEnergy b r₀ 0)`. -/
theorem condensedEnergy_rZero_yStarMax_eq_taylor {y_min y_max b sgn : ℝ}
    (hymm : y_min ≤ y_max) (hb : 0 < b) (hsgn : sgn ∈ ({-1, 1} : Set ℝ)) :
    condensedEnergy b (rZero y_min y_max b) 0 (yStarMax y_min y_max b sgn) =
      condensedEnergy b (rZero y_min y_max b) 0 (yStar y_min y_max b sgn) +
        ⟪yStar y_min y_max b sgn, yStarMax y_min y_max b sgn - yStar y_min y_max b sgn⟫_ℝ := by
  have hw : 0 ≤ halfWidth y_min y_max := by rw [halfWidth_def]; linarith
  have hr_pt : √b * halfWidth y_min y_max ≤
      rZero y_min y_max b (y_max - halfWidth y_min y_max) := by
    rw [show y_max - halfWidth y_min y_max = yMid y_min y_max by rw [halfWidth_def, yMid_def]; ring,
      rZero_mid hymm]
  simpa only [alphaMax_halfWidth, betaMax_halfWidth] using
    condensedEnergy_betaMax_eq_taylor_alphaMax (y_max := y_max) hb hsgn hw (rZero_right hymm) hr_pt

end SupportingCurves

/-! ### 3. Five-Region Phase-Plane Partition -/

section FiveRegions

/-- Core elastic region `Y₁ = {y ∈ ℝ² | |y₂| < r₀(y₁)}`. -/
def relaxY1 (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | |y 1| < rZero y_min y_max b (y 0)}
theorem relaxY1_def (y_min y_max b : ℝ) :
    relaxY1 y_min y_max b = {y : EuclideanSpace ℝ (Fin 2) | |y 1| < rZero y_min y_max b (y 0)} := by
  rfl
@[simp, grind =] theorem mem_relaxY1_iff {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ relaxY1 y_min y_max b ↔ |y 1| < rZero y_min y_max b (y 0) := Iff.rfl

/-- Lower laminate region
`Y₂ = {y ∈ (y_min, y_max) × ℝ | r₀(y₁) ≤ |y₂| < ((b + 1)/√b) halfWidth - r₀(y₁)/b}`. -/
def relaxY2 (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ rZero y_min y_max b (y 0) ≤ |y 1| ∧
    |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b}
theorem relaxY2_def (y_min y_max b : ℝ) :
    relaxY2 y_min y_max b = {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo y_min y_max ∧
      rZero y_min y_max b (y 0) ≤ |y 1| ∧
      |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b} := by rfl
@[simp, grind =] theorem mem_relaxY2_iff {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ relaxY2 y_min y_max b ↔ y 0 ∈ Ioo y_min y_max ∧ rZero y_min y_max b (y 0) ≤ |y 1| ∧
      |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b := Iff.rfl

/-- Triangular affine region
`Y₃ = {y ∈ (y_min, y_max) × ℝ | ((b + 1)/√b) halfWidth - r₀(y₁)/b ≤ |y₂| ≤ ((b + 1)/√b) halfWidth}`.
-/
def relaxY3 (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧
    (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ |y 1| ∧
    |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max}
theorem relaxY3_def (y_min y_max b : ℝ) :
    relaxY3 y_min y_max b = {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo y_min y_max ∧
      (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ |y 1| ∧
      |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max} := by rfl
@[simp, grind =] theorem mem_relaxY3_iff {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ relaxY3 y_min y_max b ↔ y 0 ∈ Ioo y_min y_max ∧
      (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ |y 1| ∧
      |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max := Iff.rfl

/-- Upper asymptotic laminate region
`Y₄ = {y ∈ (y_min, y_max) × ℝ | ((b + 1)/√b) halfWidth < |y₂|}`. -/
def relaxY4 (y_min y_max b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Ioo y_min y_max ∧ (b + 1) / √b * halfWidth y_min y_max < |y 1|}
theorem relaxY4_def (y_min y_max b : ℝ) :
    relaxY4 y_min y_max b = {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ Ioo y_min y_max ∧ (b + 1) / √b * halfWidth y_min y_max < |y 1|} := by rfl
@[simp, grind =] theorem mem_relaxY4_iff {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ relaxY4 y_min y_max b ↔
      y 0 ∈ Ioo y_min y_max ∧ (b + 1) / √b * halfWidth y_min y_max < |y 1| := Iff.rfl

private lemma rZero_le_sqrt_mul_halfWidth {y_min y_max b : ℝ}
    (hymm : y_min ≤ y_max) (y₁ : ℝ) :
    rZero y_min y_max b y₁ ≤ √b * halfWidth y_min y_max := by
  by_cases hy : y₁ ∈ Icc y_min y_max
  · rw [rZero_of_mem_Icc hy]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) (Real.sqrt_nonneg b)
  · rw [rZero_of_notMem_Icc hy]
    exact mul_nonneg (Real.sqrt_nonneg b) (by rw [halfWidth_def]; linarith)

private lemma rZero_le_upper_sub {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) (hb : 0 < b)
    (y₁ : ℝ) :
    rZero y_min y_max b y₁ ≤
      (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b y₁ / b := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hle := rZero_le_sqrt_mul_halfWidth (b := b) hymm y₁
  rw [le_sub_iff_add_le, show rZero y_min y_max b y₁ + rZero y_min y_max b y₁ / b =
      (b + 1) / b * rZero y_min y_max b y₁ by field_simp [hb.ne']]
  calc (b + 1) / b * rZero y_min y_max b y₁
      ≤ (b + 1) / b * (√b * halfWidth y_min y_max) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (b + 1) / √b * halfWidth y_min y_max := by
        field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]

private lemma sqrt_mul_halfWidth_le_upper_sub {y_min y_max b : ℝ} (hymm : y_min ≤ y_max)
    (hb : 0 < b) (y₁ : ℝ) :
    √b * halfWidth y_min y_max ≤
      (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b y₁ / b := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hle := div_le_div_of_nonneg_right (rZero_le_sqrt_mul_halfWidth (b := b) hymm y₁) hb.le
  have heq : (b + 1) / √b * halfWidth y_min y_max - √b * halfWidth y_min y_max / b =
      √b * halfWidth y_min y_max := by
    field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  linarith

/-- Every point of `relaxY1` lies in the open strip `(y_min, y_max) × ℝ`. -/
theorem mem_relaxY1_imp_mem_Ioo {y_min y_max b : ℝ} (hymm : y_min ≤ y_max)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY1 y_min y_max b) :
    y 0 ∈ Ioo y_min y_max := by
  have hpos : 0 < rZero y_min y_max b (y 0) := (abs_nonneg (y 1)).trans_lt hy
  by_contra hnot
  by_cases hy_icc : y 0 ∈ Icc y_min y_max
  · rcases eq_or_lt_of_le hy_icc.1 with heq | hlt
    · rw [← heq, rZero_left hymm] at hpos; exact lt_irrefl 0 hpos
    · have h2 : y 0 = y_max := le_antisymm hy_icc.2 (not_lt.mp fun h ↦ hnot ⟨hlt, h⟩)
      rw [h2, rZero_right hymm] at hpos; exact lt_irrefl 0 hpos
  · rw [rZero_of_notMem_Icc hy_icc] at hpos; exact lt_irrefl 0 hpos

/-- The five phase-plane regions `tildeY`, `relaxY1`, `relaxY2`, `relaxY3`, `relaxY4` cover
`EuclideanSpace ℝ (Fin 2)`. -/
theorem regions5_union_eq_univ (y_min y_max b : ℝ) :
    tildeY y_min y_max ∪ relaxY1 y_min y_max b ∪ relaxY2 y_min y_max b ∪
      relaxY3 y_min y_max b ∪ relaxY4 y_min y_max b = Set.univ := by
  ext y; simp only [mem_union, mem_tildeY_iff, mem_relaxY1_iff, mem_relaxY2_iff, mem_relaxY3_iff,
    mem_relaxY4_iff, mem_univ, iff_true]
  rcases le_or_gt (y 0) y_min with h1 | h1
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
  · rcases le_or_gt y_max (y 0) with h2 | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · rcases lt_or_ge |y 1| (rZero y_min y_max b (y 0)) with h3 | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · rcases lt_or_ge |y 1|
            ((b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b) with h4 | h4
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, h4⟩))
        · rcases le_or_gt |y 1| ((b + 1) / √b * halfWidth y_min y_max) with h5 | h5
          · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, h4, h5⟩)
          · exact Or.inr ⟨⟨h1, h2⟩, h5⟩

/-- When `y_min < y_max` and `0 < b`, the five phase-plane regions are pairwise disjoint. -/
theorem regions5_pairwiseDisjoint {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b) :
    Set.Pairwise ({tildeY y_min y_max, relaxY1 y_min y_max b, relaxY2 y_min y_max b,
        relaxY3 y_min y_max b, relaxY4 y_min y_max b} : Set (Set (EuclideanSpace ℝ (Fin 2))))
      Disjoint := by
  intro A hA B hB hAB; rw [Set.disjoint_left]; intro y hyA hyB
  have h1 := rZero_le_upper_sub hymm.le hb (y 0)
  have h2 : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤
      (b + 1) / √b * halfWidth y_min y_max :=
    sub_le_self _ (div_nonneg (rZero_nonneg _ _ _ _) hb.le)
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hAB rfl
    | (have hi := mem_relaxY1_imp_mem_Ioo hymm.le hyB
       rw [mem_tildeY_iff] at hyA; rcases hyA with h | h <;> linarith [hi.1, hi.2])
    | (have hi := mem_relaxY1_imp_mem_Ioo hymm.le hyA
       rw [mem_tildeY_iff] at hyB; rcases hyB with h | h <;> linarith [hi.1, hi.2])
    | (simp only [mem_tildeY_iff, mem_relaxY2_iff, mem_relaxY3_iff, mem_relaxY4_iff] at hyA hyB
       rcases hyA with h | h <;> linarith [hyB.1.1, hyB.1.2])
    | (simp only [mem_tildeY_iff, mem_relaxY2_iff, mem_relaxY3_iff, mem_relaxY4_iff] at hyA hyB
       rcases hyB with h | h <;> linarith [hyA.1.1, hyA.1.2])
    | (simp only [mem_relaxY1_iff, mem_relaxY2_iff, mem_relaxY3_iff, mem_relaxY4_iff] at hyA hyB
       linarith)

/-- Every point of `relaxY2` satisfies `y 0 ≠ yMid y_min y_max`. -/
theorem ne_yMid_of_mem_relaxY2 {y_min y_max b : ℝ} (hymm : y_min ≤ y_max) (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY2 y_min y_max b) : y 0 ≠ yMid y_min y_max := by
  intro heq; rw [mem_relaxY2_iff, heq, rZero_mid hymm] at hy
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have heq_bd : (b + 1) / √b * halfWidth y_min y_max - √b * halfWidth y_min y_max / b =
      √b * halfWidth y_min y_max := by
    field_simp [hb.ne', hb_sqrt.ne']; rw [Real.sq_sqrt hb.le]; ring
  linarith [hy.2.1, hy.2.2]

/-- Every point of `relaxY2` has nonzero second coordinate (`y 1 ≠ 0`). -/
theorem ne_zero_snd_of_mem_relaxY2 {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY2 y_min y_max b) : y 1 ≠ 0 := by
  have hr := (isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy.1
  intro h0; rw [mem_relaxY2_iff, h0, abs_zero] at hy; linarith

/-- Every point of `relaxY3` has nonzero second coordinate (`y 1 ≠ 0`). -/
theorem ne_zero_snd_of_mem_relaxY3 {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY3 y_min y_max b) : y 1 ≠ 0 := by
  have hpos : 0 < √b * halfWidth y_min y_max :=
    mul_pos (Real.sqrt_pos.mpr hb) (halfWidth_pos hymm)
  have hle := sqrt_mul_halfWidth_le_upper_sub hymm.le hb (y 0)
  intro h0; rw [mem_relaxY3_iff, h0, abs_zero] at hy; linarith

/-- Every point of `relaxY4` has nonzero second coordinate (`y 1 ≠ 0`). -/
theorem ne_zero_snd_of_mem_relaxY4 {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY4 y_min y_max b) : y 1 ≠ 0 := by
  have hpos : 0 < (b + 1) / √b * halfWidth y_min y_max := by
    have := Real.sqrt_pos.mpr hb; have := halfWidth_pos hymm; positivity
  intro h0; rw [mem_relaxY4_iff, h0, abs_zero] at hy; linarith

/-- Under `ConditionSmallb`, the core region `relaxY1` is contained in `regionY0 y_min y_max r`. -/
theorem relaxY1_subset_regionY0 {y_min y_max b : ℝ} {r : ℝ → ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) (hr : IsAdmissibleDissipation y_min y_max r)
    (hsmall : ConditionSmallb y_min y_max b r) :
    relaxY1 y_min y_max b ⊆ regionY0 y_min y_max r := fun y hy ↦
  mem_regionY0_iff.mpr ⟨mem_relaxY1_imp_mem_Ioo hymm.le hy,
    hy.trans_le (rZero_le_of_conditionSmallb hymm hb hr hsmall (y 0))⟩

end FiveRegions

/-! ### 4. Candidate Relaxed Energy, Continuity, and Exact Gradient -/

section CandidateEnergy

/-- Candidate relaxed energy `f_a` on `EuclideanSpace ℝ (Fin 2)` for the five-region partition
`Ỹ, Y₁, Y₂, Y₃, Y₄`. -/
noncomputable def relaxedEnergy1D (y_min y_max b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if y 0 ≤ y_min ∨ y_max ≤ y 0 then (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2
  else if |y 1| < rZero y_min y_max b (y 0) then (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2)
  else if |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b then
    (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1))
  else if |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max then
    (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) -
      (1 / 2 : ℝ) * (b / (b + 1)) *
        (|y 1| - (b + 1) / √b * halfWidth y_min y_max + rZero y_min y_max b (y 0) / b) ^ 2
  else (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 +
    (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0)

theorem relaxedEnergy1D_def (y_min y_max b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    relaxedEnergy1D y_min y_max b y =
      if y 0 ≤ y_min ∨ y_max ≤ y 0 then
        (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2
      else if |y 1| < rZero y_min y_max b (y 0) then (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2)
      else if |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b then
        (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1))
      else if |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max then
        (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
          (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) -
          (1 / 2 : ℝ) * (b / (b + 1)) *
            (|y 1| - (b + 1) / √b * halfWidth y_min y_max + rZero y_min y_max b (y 0) / b) ^ 2
      else (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 +
        (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) := by rfl

theorem relaxedEnergy1D_eq_of_mem_tildeY {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ tildeY y_min y_max) :
    relaxedEnergy1D y_min y_max b y =
      (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 := by
  simp [relaxedEnergy1D_def, mem_tildeY_iff.mp hy]

theorem relaxedEnergy1D_eq_of_mem_relaxY1 {y_min y_max b : ℝ} (hymm : y_min ≤ y_max)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY1 y_min y_max b) :
    relaxedEnergy1D y_min y_max b y = (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by
  have hi := mem_relaxY1_imp_mem_Ioo hymm hy
  simp [relaxedEnergy1D_def, not_le.mpr hi.1, not_le.mpr hi.2, mem_relaxY1_iff.mp hy]

theorem relaxedEnergy1D_eq_of_mem_relaxY2 {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ relaxY2 y_min y_max b) :
    relaxedEnergy1D y_min y_max b y = (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
      (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) := by
  rw [mem_relaxY2_iff] at hy
  simp [relaxedEnergy1D_def, not_le.mpr hy.1.1, not_le.mpr hy.1.2, not_lt.mpr hy.2.1, hy.2.2]

theorem relaxedEnergy1D_eq_of_mem_relaxY3 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY3 y_min y_max b) :
    relaxedEnergy1D y_min y_max b y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) -
        (1 / 2 : ℝ) * (b / (b + 1)) *
          (|y 1| - (b + 1) / √b * halfWidth y_min y_max + rZero y_min y_max b (y 0) / b) ^ 2 := by
  rw [mem_relaxY3_iff] at hy
  have hr := (rZero_le_upper_sub hymm.le hb (y 0)).trans hy.2.1
  simp [relaxedEnergy1D_def, not_le.mpr hy.1.1, not_le.mpr hy.1.2, not_lt.mpr hr,
    not_lt.mpr hy.2.1, hy.2.2]

theorem relaxedEnergy1D_eq_of_mem_relaxY4 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY4 y_min y_max b) :
    relaxedEnergy1D y_min y_max b y =
      (1 / 2 : ℝ) * y 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 +
        (1 / 2 : ℝ) * (y 0 - y_min) * (y_max - y 0) := by
  rw [mem_relaxY4_iff] at hy
  have h2 : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ |y 1| :=
    (sub_le_self _ (div_nonneg (rZero_nonneg _ _ _ _) hb.le)).trans hy.2.le
  have hr := (rZero_le_upper_sub hymm.le hb (y 0)).trans h2
  simp [relaxedEnergy1D_def, not_le.mpr hy.1.1, not_le.mpr hy.1.2, not_lt.mpr hr,
    not_lt.mpr h2, not_le.mpr hy.2]

private lemma relaxY2_quad_aux {b y₀ y₁ y_bd s₁ s₂ : ℝ} (hb : 0 < b) (hs₁ : s₁ ^ 2 = 1)
    (hs₂ : s₂ ^ 2 = 1) :
    (1 / 2 : ℝ) * (y₀ ^ 2 + y₁ ^ 2) - (s₂ * y₁ - √b * (s₁ * (y₀ - y_bd))) ^ 2 / (2 * (b + 1)) =
      (y₀ + s₁ * s₂ * √b * y₁ - y_bd) ^ 2 / (2 * (b + 1)) +
        y_bd * y₀ - (1 / 2 : ℝ) * y_bd ^ 2 := by
  have hb1 : b + 1 ≠ 0 := by linarith
  field_simp [hb1]; ring_nf; simp only [Real.sq_sqrt hb.le, hs₁, hs₂]; ring

/-- Simplified quadratic form of `relaxedEnergy1D` on the left-positive quadrant of `relaxY2`. -/
theorem relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos {y_min y_max b : ℝ} (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY2 y_min y_max b)
    (hy0 : y 0 ≤ yMid y_min y_max) (hy1 : 0 ≤ y 1) :
    relaxedEnergy1D y_min y_max b y =
      (y 0 + √b * y 1 - y_min) ^ 2 / (2 * (b + 1)) + y_min * y 0 - (1 / 2 : ℝ) * y_min ^ 2 := by
  rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy, rZero_eq_left ⟨hy.1.1.le, hy0⟩, abs_of_nonneg hy1]
  simpa using relaxY2_quad_aux (y₀ := y 0) (y₁ := y 1) (y_bd := y_min) (s₁ := 1) (s₂ := 1)
    hb (by norm_num) (by norm_num)

/-- Simplified quadratic form of `relaxedEnergy1D` on the left-negative quadrant of `relaxY2`. -/
theorem relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_neg {y_min y_max b : ℝ} (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY2 y_min y_max b)
    (hy0 : y 0 ≤ yMid y_min y_max) (hy1 : y 1 ≤ 0) :
    relaxedEnergy1D y_min y_max b y =
      (y 0 - √b * y 1 - y_min) ^ 2 / (2 * (b + 1)) + y_min * y 0 - (1 / 2 : ℝ) * y_min ^ 2 := by
  rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy, rZero_eq_left ⟨hy.1.1.le, hy0⟩, abs_of_nonpos hy1]
  simpa [sub_eq_add_neg] using relaxY2_quad_aux (y₀ := y 0) (y₁ := y 1) (y_bd := y_min)
    (s₁ := 1) (s₂ := -1) hb (by norm_num) (by norm_num)

/-- Simplified quadratic form of `relaxedEnergy1D` on the right-positive quadrant of `relaxY2`. -/
theorem relaxedEnergy1D_eq_quad_of_mem_relaxY2_right_pos {y_min y_max b : ℝ} (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY2 y_min y_max b)
    (hy0 : yMid y_min y_max ≤ y 0) (hy1 : 0 ≤ y 1) :
    relaxedEnergy1D y_min y_max b y =
      (y 0 - √b * y 1 - y_max) ^ 2 / (2 * (b + 1)) + y_max * y 0 - (1 / 2 : ℝ) * y_max ^ 2 := by
  rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy, rZero_eq_right ⟨hy0, hy.1.2.le⟩, abs_of_nonneg hy1]
  simpa [sub_eq_add_neg] using relaxY2_quad_aux (y₀ := y 0) (y₁ := y 1) (y_bd := y_max)
    (s₁ := -1) (s₂ := 1) hb (by norm_num) (by norm_num)

/-- Simplified quadratic form of `relaxedEnergy1D` on the right-negative quadrant of `relaxY2`. -/
theorem relaxedEnergy1D_eq_quad_of_mem_relaxY2_right_neg {y_min y_max b : ℝ} (hb : 0 < b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY2 y_min y_max b)
    (hy0 : yMid y_min y_max ≤ y 0) (hy1 : y 1 ≤ 0) :
    relaxedEnergy1D y_min y_max b y =
      (y 0 + √b * y 1 - y_max) ^ 2 / (2 * (b + 1)) + y_max * y 0 - (1 / 2 : ℝ) * y_max ^ 2 := by
  rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy, rZero_eq_right ⟨hy0, hy.1.2.le⟩, abs_of_nonpos hy1]
  simpa [sub_eq_add_neg] using relaxY2_quad_aux (y₀ := y 0) (y₁ := y 1) (y_bd := y_max)
    (s₁ := -1) (s₂ := -1) hb (by norm_num) (by norm_num)

private lemma relaxY3_formula_eq_affine {y_min y_max b y₁ a₂ : ℝ} (hb : 0 < b)
    (hy₁ : y₁ ∈ Icc y_min y_max) :
    (1 / 2 : ℝ) * (y₁ ^ 2 + a₂ ^ 2) - (a₂ - rZero y_min y_max b y₁) ^ 2 / (2 * (b + 1)) -
        (1 / 2 : ℝ) * (b / (b + 1)) *
          (a₂ - (b + 1) / √b * halfWidth y_min y_max + rZero y_min y_max b y₁ / b) ^ 2 =
      yMid y_min y_max * y₁ + √b * halfWidth y_min y_max * a₂ -
        (1 / 2 : ℝ) * yMid y_min y_max ^ 2 - (b / 2) * halfWidth y_min y_max ^ 2 := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  rcases le_total y₁ (yMid y_min y_max) with h | h
  · rw [rZero_eq_left ⟨hy₁.1, h⟩, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    field_simp [hb.ne', hb_sqrt.ne', hb1]; rw [hsb]; ring
  · rw [rZero_eq_right ⟨h, hy₁.2⟩, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    field_simp [hb.ne', hb_sqrt.ne', hb1]; rw [hsb]; ring

/-- Simplified affine-in-`(|y₂|, y₁)` form of `relaxedEnergy1D` on `relaxY3`. -/
theorem relaxedEnergy1D_eq_affine_of_mem_relaxY3 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY3 y_min y_max b) :
    relaxedEnergy1D y_min y_max b y =
      yMid y_min y_max * y 0 + √b * halfWidth y_min y_max * |y 1| -
        (1 / 2 : ℝ) * yMid y_min y_max ^ 2 - (b / 2) * halfWidth y_min y_max ^ 2 := by
  rw [relaxedEnergy1D_eq_of_mem_relaxY3 hymm hb hy, ← sq_abs (y 1)]
  exact relaxY3_formula_eq_affine hb (Ioo_subset_Icc_self hy.1)

/-- Simplified quadratic form of `relaxedEnergy1D` on `relaxY4`. -/
theorem relaxedEnergy1D_eq_quad_of_mem_relaxY4 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY4 y_min y_max b) :
    relaxedEnergy1D y_min y_max b y = yMid y_min y_max * y 0 +
      (1 / 2 : ℝ) * (b / (b + 1)) * y 1 ^ 2 - (1 / 2 : ℝ) * y_min * y_max := by
  rw [relaxedEnergy1D_eq_of_mem_relaxY4 hymm hb hy, yMid_def]; ring

/-- Evenness of `relaxedEnergy1D` in the second coordinate `y₂`. -/
theorem relaxedEnergy1D_pair_neg_right (y_min y_max b y₁ y₂ : ℝ) :
    relaxedEnergy1D y_min y_max b (pair y₁ (-y₂)) = relaxedEnergy1D y_min y_max b (pair y₁ y₂) := by
  simp only [relaxedEnergy1D_def, pair_apply_zero, pair_apply_one, abs_neg, neg_sq]

private lemma relaxedEnergy1D_eq_global_max {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) (y : EuclideanSpace ℝ (Fin 2)) :
    relaxedEnergy1D y_min y_max b y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
        (max 0 (|y 1| - rZero y_min y_max b (y 0))) ^ 2 / (2 * (b + 1)) -
        (1 / 2 : ℝ) * (b / (b + 1)) *
          (max 0 (|y 1| - ((b + 1) / √b * halfWidth y_min y_max -
            rZero y_min y_max b (y 0) / b))) ^ 2 +
        (1 / 2 : ℝ) * (b / (b + 1)) *
          (max 0 (|y 1| - (b + 1) / √b * halfWidth y_min y_max)) ^ 2 := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  have h_all : y ∈ tildeY y_min y_max ∪ relaxY1 y_min y_max b ∪ relaxY2 y_min y_max b ∪
      relaxY3 y_min y_max b ∪ relaxY4 y_min y_max b := by
    rw [regions5_union_eq_univ]; exact Set.mem_univ y
  have h1 := rZero_le_upper_sub hymm.le hb (y 0)
  have h2 : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤
      (b + 1) / √b * halfWidth y_min y_max :=
    sub_le_self _ (div_nonneg (rZero_nonneg _ _ _ _) hb.le)
  rcases h_all with (((hy | hy) | hy) | hy) | hy
  · have hr0 : rZero y_min y_max b (y 0) = 0 := by
      rcases mem_tildeY_iff.mp hy with h | h
      · rcases eq_or_lt_of_le h with rfl | hlt
        · exact rZero_left hymm.le
        · exact rZero_of_notMem_Icc fun hm ↦ not_lt_of_ge hm.1 hlt
      · rcases eq_or_lt_of_le h with h_eq | hlt
        · rw [← h_eq]; exact rZero_right hymm.le
        · exact rZero_of_notMem_Icc fun hm ↦ not_lt_of_ge hm.2 hlt
    rw [relaxedEnergy1D_eq_of_mem_tildeY hy, hr0, sub_zero, zero_div, sub_zero,
      max_eq_right (abs_nonneg _), sq_abs]
    field_simp [hb1]; ring
  · rw [mem_relaxY1_iff] at hy
    rw [relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hy, max_eq_left (sub_nonpos.mpr hy.le),
      max_eq_left (sub_nonpos.mpr (hy.le.trans h1)),
      max_eq_left (sub_nonpos.mpr (hy.le.trans (h1.trans h2)))]
    ring
  · rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy]
    rw [max_eq_right (sub_nonneg.mpr hy.2.1), max_eq_left (sub_nonpos.mpr hy.2.2.le),
      max_eq_left (sub_nonpos.mpr (hy.2.2.le.trans h2))]
    ring
  · rw [relaxedEnergy1D_eq_of_mem_relaxY3 hymm hb hy]
    rw [max_eq_right (sub_nonneg.mpr (h1.trans hy.2.1)), max_eq_right (sub_nonneg.mpr hy.2.1),
      max_eq_left (sub_nonpos.mpr hy.2.2)]
    ring_nf
  · rw [relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb hy]
    have hlo : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ |y 1| :=
      h2.trans hy.2.le
    rw [max_eq_right (sub_nonneg.mpr (h1.trans hlo)), max_eq_right (sub_nonneg.mpr hlo),
      max_eq_right (sub_nonneg.mpr hy.2.le)]
    have haff := relaxY3_formula_eq_affine (a₂ := |y 1|) hb (Ioo_subset_Icc_self hy.1)
    have hsub3 : (1 / 2 : ℝ) * (y 0 ^ 2 + |y 1| ^ 2) -
        (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) -
        (1 / 2 : ℝ) * (b / (b + 1)) *
          (|y 1| - (b + 1) / √b * halfWidth y_min y_max + rZero y_min y_max b (y 0) / b) ^ 2 =
        (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) -
          (|y 1| - rZero y_min y_max b (y 0)) ^ 2 / (2 * (b + 1)) -
          (1 / 2 : ℝ) * (b / (b + 1)) *
            (|y 1| - ((b + 1) / √b * halfWidth y_min y_max -
              rZero y_min y_max b (y 0) / b)) ^ 2 := by
      rw [sq_abs]; ring_nf
    rw [← hsub3, haff, ← sq_abs (y 1), yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    field_simp [hb.ne', hb_sqrt.ne', hb1]; rw [hsb]; ring

/-- Global continuity of `relaxedEnergy1D y_min y_max b` when `y_min < y_max` and `0 < b`. -/
@[fun_prop]
theorem continuous_relaxedEnergy1D {y_min y_max b : ℝ} (hymm : y_min < y_max) (hb : 0 < b) :
    Continuous (relaxedEnergy1D y_min y_max b) := by
  rw [show relaxedEnergy1D y_min y_max b = _ from funext (relaxedEnergy1D_eq_global_max hymm hb)]
  have h0 : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) := continuous_apply_fin2 0
  have hr : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ rZero y_min y_max b (y 0)) :=
    (continuous_rZero y_min y_max b).comp h0
  have ha : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 1|) :=
    continuous_abs.comp (continuous_apply_fin2 1)
  fun_prop

/-- Explicit Fréchet gradient `∇ f_a(y)` of the candidate relaxed energy on
`interior Ỹ ∪ ((y_min, y_max) × ℝ)`. -/
noncomputable def relaxedEnergy1DGrad (y_min y_max b : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if y 0 ≤ y_min ∨ y_max ≤ y 0 then pair (y 0) ((b / (b + 1)) * y 1)
  else if |y 1| < rZero y_min y_max b (y 0) then pair (y 0) (y 1)
  else if |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b then
    pair
      (y 0 + Real.sign (yMid y_min y_max - y 0) * √b / (b + 1) *
        (|y 1| - rZero y_min y_max b (y 0)))
      ((b / (b + 1)) * y 1 + Real.sign (y 1) * rZero y_min y_max b (y 0) / (b + 1))
  else if |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max then
    pair (yMid y_min y_max) (Real.sign (y 1) * √b * halfWidth y_min y_max)
  else pair (yMid y_min y_max) ((b / (b + 1)) * y 1)

theorem relaxedEnergy1DGrad_def (y_min y_max b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    relaxedEnergy1DGrad y_min y_max b y =
      if y 0 ≤ y_min ∨ y_max ≤ y 0 then pair (y 0) ((b / (b + 1)) * y 1)
      else if |y 1| < rZero y_min y_max b (y 0) then pair (y 0) (y 1)
      else if |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b then
        pair
          (y 0 + Real.sign (yMid y_min y_max - y 0) * √b / (b + 1) *
            (|y 1| - rZero y_min y_max b (y 0)))
          ((b / (b + 1)) * y 1 + Real.sign (y 1) * rZero y_min y_max b (y 0) / (b + 1))
      else if |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max then
        pair (yMid y_min y_max) (Real.sign (y 1) * √b * halfWidth y_min y_max)
      else pair (yMid y_min y_max) ((b / (b + 1)) * y 1) := by rfl

theorem relaxedEnergy1DGrad_eq_of_mem_tildeY {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ tildeY y_min y_max) :
    relaxedEnergy1DGrad y_min y_max b y = pair (y 0) ((b / (b + 1)) * y 1) := by
  simp [relaxedEnergy1DGrad_def, mem_tildeY_iff.mp hy]

theorem relaxedEnergy1DGrad_eq_of_mem_relaxY1 {y_min y_max b : ℝ} (hymm : y_min ≤ y_max)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY1 y_min y_max b) :
    relaxedEnergy1DGrad y_min y_max b y = pair (y 0) (y 1) := by
  have hi := mem_relaxY1_imp_mem_Ioo hymm hy
  simp [relaxedEnergy1DGrad_def, not_le.mpr hi.1, not_le.mpr hi.2, mem_relaxY1_iff.mp hy]

theorem relaxedEnergy1DGrad_eq_of_mem_relaxY2 {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ relaxY2 y_min y_max b) :
    relaxedEnergy1DGrad y_min y_max b y =
      pair (y 0 + Real.sign (yMid y_min y_max - y 0) * √b / (b + 1) *
          (|y 1| - rZero y_min y_max b (y 0)))
        ((b / (b + 1)) * y 1 + Real.sign (y 1) * rZero y_min y_max b (y 0) / (b + 1)) := by
  rw [mem_relaxY2_iff] at hy
  simp [relaxedEnergy1DGrad_def, not_le.mpr hy.1.1, not_le.mpr hy.1.2, not_lt.mpr hy.2.1, hy.2.2]

theorem relaxedEnergy1DGrad_eq_of_mem_relaxY3 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY3 y_min y_max b) :
    relaxedEnergy1DGrad y_min y_max b y =
      pair (yMid y_min y_max) (Real.sign (y 1) * √b * halfWidth y_min y_max) := by
  rw [mem_relaxY3_iff] at hy
  have hr := (rZero_le_upper_sub hymm.le hb (y 0)).trans hy.2.1
  simp [relaxedEnergy1DGrad_def, not_le.mpr hy.1.1, not_le.mpr hy.1.2, not_lt.mpr hr,
    not_lt.mpr hy.2.1, hy.2.2]

theorem relaxedEnergy1DGrad_eq_of_mem_relaxY4 {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ relaxY4 y_min y_max b) :
    relaxedEnergy1DGrad y_min y_max b y = pair (yMid y_min y_max) ((b / (b + 1)) * y 1) := by
  rw [mem_relaxY4_iff] at hy
  have h2 : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ |y 1| :=
    (sub_le_self _ (div_nonneg (rZero_nonneg _ _ _ _) hb.le)).trans hy.2.le
  have hr := (rZero_le_upper_sub hymm.le hb (y 0)).trans h2
  simp [relaxedEnergy1DGrad_def, not_le.mpr hy.1.1, not_le.mpr hy.1.2, not_lt.mpr hr,
    not_lt.mpr h2, not_le.mpr hy.2]

private noncomputable def reflectSnd (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pair (y 0) (-y 1)

private lemma hasGradientAt_of_quad_remainder {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g y : EuclideanSpace ℝ (Fin 2)} (c₀ c₁ c₂ : ℝ)
    (hrem : ∀ z, f z - f y - ⟪g, z - y⟫_ℝ =
      c₀ * (z 0 - y 0) ^ 2 + c₁ * (z 0 - y 0) * (z 1 - y 1) + c₂ * (z 1 - y 1) ^ 2) :
    HasGradientAt f g y := by
  rw [hasGradientAt_iff_isLittleO]
  refine isLittleO_quad_fin2 y (|c₀| + |c₁| + |c₂|) (by positivity) fun z ↦ ?_
  rw [hrem z]
  have h0 := abs_coord_sub_le_norm z y 0
  have h1 := abs_coord_sub_le_norm z y 1
  have h_tri : |c₀ * (z 0 - y 0) ^ 2 + c₁ * (z 0 - y 0) * (z 1 - y 1) + c₂ * (z 1 - y 1) ^ 2| ≤
      |c₀ * (z 0 - y 0) ^ 2| + |c₁ * (z 0 - y 0) * (z 1 - y 1)| + |c₂ * (z 1 - y 1) ^ 2| := by
    linarith [abs_add_le (c₀ * (z 0 - y 0) ^ 2 + c₁ * (z 0 - y 0) * (z 1 - y 1))
        (c₂ * (z 1 - y 1) ^ 2),
      abs_add_le (c₀ * (z 0 - y 0) ^ 2) (c₁ * (z 0 - y 0) * (z 1 - y 1))]
  calc |c₀ * (z 0 - y 0) ^ 2 + c₁ * (z 0 - y 0) * (z 1 - y 1) + c₂ * (z 1 - y 1) ^ 2|
      ≤ |c₀ * (z 0 - y 0) ^ 2| + |c₁ * (z 0 - y 0) * (z 1 - y 1)| + |c₂ * (z 1 - y 1) ^ 2| := h_tri
    _ = |c₀| * |z 0 - y 0| ^ 2 + |c₁| * |z 0 - y 0| * |z 1 - y 1| + |c₂| * |z 1 - y 1| ^ 2 := by
        simp only [abs_mul, abs_pow]
    _ ≤ |c₀| * ‖z - y‖ ^ 2 + |c₁| * ‖z - y‖ * ‖z - y‖ + |c₂| * ‖z - y‖ ^ 2 := by gcongr
    _ = (|c₀| + |c₁| + |c₂|) * ‖z - y‖ ^ 2 := by ring

private lemma hasGradientAt_of_finite_cover {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g y : EuclideanSpace ℝ (Fin 2)} {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hq_grad : ∀ i, HasGradientAt (q i) g y) (hq_val : ∀ i, q i y = f y)
    (hcover : ∀ᶠ z in 𝓝 y, ∃ i, f z = q i z) : HasGradientAt f g y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hall : ∀ᶠ z in 𝓝 y, ∀ i : Fin n, ‖q i z - q i y - ⟪g, z - y⟫_ℝ‖ ≤ ε * ‖z - y‖ :=
    Filter.eventually_all.mpr fun i ↦
      Asymptotics.isLittleO_iff.mp (hasGradientAt_iff_isLittleO.mp (hq_grad i)) hε
  filter_upwards [hall, hcover] with z hz ⟨i, hzi⟩
  simpa only [hzi, ← hq_val i] using hz i

private lemma hasGradientAt_of_reflectSnd {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g y : EuclideanSpace ℝ (Fin 2)} (heven : ∀ z, f (reflectSnd z) = f z)
    (hg : HasGradientAt f g (reflectSnd y)) : HasGradientAt f (reflectSnd g) y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hg ⊢
  intro ε hε
  have hcont : Continuous reflectSnd :=
    continuous_pair (continuous_apply_fin2 0) (continuous_apply_fin2 1).neg
  refine (hcont.continuousAt.eventually (hg hε)).mono fun z hz ↦ ?_
  have hnorm : ‖reflectSnd z - reflectSnd y‖ = ‖z - y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [norm_sq_fin2, PiLp.sub_apply, reflectSnd, pair_apply_zero, pair_apply_one]; ring
  have hinner : f z - f y - ⟪reflectSnd g, z - y⟫_ℝ =
      f (reflectSnd z) - f (reflectSnd y) - ⟪g, reflectSnd z - reflectSnd y⟫_ℝ := by
    rw [heven z, heven y]
    simp only [reflectSnd, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring
  change ‖f z - f y - ⟪reflectSnd g, z - y⟫_ℝ‖ ≤ ε * ‖z - y‖
  rw [hinner, ← hnorm]; exact hz

private lemma relaxedEnergy1DGrad_reflectSnd (y_min y_max b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    reflectSnd (relaxedEnergy1DGrad y_min y_max b (reflectSnd y)) =
      relaxedEnergy1DGrad y_min y_max b y := by
  by_cases h1 : y 0 ≤ y_min ∨ y_max ≤ y 0
  · simp [relaxedEnergy1DGrad_def, reflectSnd, h1]
  · by_cases h2 : |y 1| < rZero y_min y_max b (y 0)
    · simp [relaxedEnergy1DGrad_def, reflectSnd, h1, h2]
    · by_cases h3 : |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b
      · simp only [relaxedEnergy1DGrad_def, reflectSnd, pair_apply_zero, pair_apply_one, abs_neg,
          Real.sign_neg, h1, h2, h3, ↓reduceIte]
        ext i; fin_cases i <;> simp; ring
      · by_cases h4 : |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max
        · simp [relaxedEnergy1DGrad_def, reflectSnd, h1, h2, h3, h4, Real.sign_neg]
        · simp [relaxedEnergy1DGrad_def, reflectSnd, h1, h2, h3, h4]

private noncomputable def reflectFst (y_min y_max : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pair (y_min + y_max - y 0) (y 1)

private lemma rZero_reflectFst (y_min y_max b y₁ : ℝ) :
    rZero y_min y_max b (y_min + y_max - y₁) = rZero y_min y_max b y₁ := by
  have hmem : y_min + y_max - y₁ ∈ Icc y_min y_max ↔ y₁ ∈ Icc y_min y_max :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  by_cases hy : y₁ ∈ Icc y_min y_max
  · rw [rZero_of_mem_Icc (hmem.mpr hy), rZero_of_mem_Icc hy, yMid_def,
      show y_min + y_max - y₁ - (y_min + y_max) / 2 = -(y₁ - (y_min + y_max) / 2) by ring,
      abs_neg]
  · rw [rZero_of_notMem_Icc (fun h ↦ hy (hmem.mp h)), rZero_of_notMem_Icc hy]

private lemma relaxedEnergy1D_reflectFst (y_min y_max b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    relaxedEnergy1D y_min y_max b (reflectFst y_min y_max z) =
      relaxedEnergy1D y_min y_max b z + 2 * yMid y_min y_max ^ 2 - 2 * yMid y_min y_max * z 0 := by
  have htilde : (y_min + y_max - z 0 ≤ y_min ∨ y_max ≤ y_min + y_max - z 0) ↔
      (z 0 ≤ y_min ∨ y_max ≤ z 0) :=
    ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩
  simp only [relaxedEnergy1D_def, reflectFst, pair_apply_zero, pair_apply_one, rZero_reflectFst,
    htilde, yMid_def]
  split_ifs <;> ring

private lemma relaxedEnergy1DGrad_reflectFst (y_min y_max b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    pair (2 * yMid y_min y_max - relaxedEnergy1DGrad y_min y_max b (reflectFst y_min y_max y) 0)
        (relaxedEnergy1DGrad y_min y_max b (reflectFst y_min y_max y) 1) =
      relaxedEnergy1DGrad y_min y_max b y := by
  have htilde : (y_min + y_max - y 0 ≤ y_min ∨ y_max ≤ y_min + y_max - y 0) ↔
      (y 0 ≤ y_min ∨ y_max ≤ y 0) :=
    ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩
  have hsgn : Real.sign (yMid y_min y_max - (y_min + y_max - y 0)) =
      -Real.sign (yMid y_min y_max - y 0) := by
    rw [← Real.sign_neg]; congr 1; rw [yMid_def]; ring
  by_cases h1 : y 0 ≤ y_min ∨ y_max ≤ y 0
  · simp only [relaxedEnergy1DGrad_def, reflectFst, pair_apply_zero, pair_apply_one, htilde, h1,
      ↓reduceIte]
    ext i; fin_cases i <;> simp [yMid_def]; ring
  · by_cases h2 : |y 1| < rZero y_min y_max b (y 0)
    · simp only [relaxedEnergy1DGrad_def, reflectFst, pair_apply_zero, pair_apply_one,
        rZero_reflectFst, htilde, h1, h2, ↓reduceIte]
      ext i; fin_cases i <;> simp [yMid_def]; ring
    · by_cases h3 : |y 1| < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b
      · simp only [relaxedEnergy1DGrad_def, reflectFst, pair_apply_zero, pair_apply_one,
          rZero_reflectFst, htilde, hsgn, h1, h2, h3, ↓reduceIte]
        ext i; fin_cases i <;> simp [yMid_def]; ring
      · by_cases h4 : |y 1| ≤ (b + 1) / √b * halfWidth y_min y_max
        · simp only [relaxedEnergy1DGrad_def, reflectFst, pair_apply_zero, pair_apply_one,
            rZero_reflectFst, htilde, h1, h2, h3, h4, ↓reduceIte]
          ext i; fin_cases i <;> simp; ring
        · simp only [relaxedEnergy1DGrad_def, reflectFst, pair_apply_zero, pair_apply_one,
            rZero_reflectFst, htilde, h1, h2, h3, h4, ↓reduceIte]
          ext i; fin_cases i <;> simp; ring

private lemma hasGradientAt_of_reflectFst {y_min y_max b : ℝ} {g y : EuclideanSpace ℝ (Fin 2)}
    (hg : HasGradientAt (relaxedEnergy1D y_min y_max b) g (reflectFst y_min y_max y)) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (pair (2 * yMid y_min y_max - g 0) (g 1)) y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hg ⊢
  intro ε hε
  have hcont : Continuous (reflectFst y_min y_max) :=
    continuous_pair (continuous_const.sub (continuous_apply_fin2 0)) (continuous_apply_fin2 1)
  refine (hcont.continuousAt.eventually (hg hε)).mono fun z hz ↦ ?_
  have hnorm : ‖reflectFst y_min y_max z - reflectFst y_min y_max y‖ = ‖z - y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [norm_sq_fin2, PiLp.sub_apply, reflectFst, pair_apply_zero, pair_apply_one]; ring
  have hinner : relaxedEnergy1D y_min y_max b z - relaxedEnergy1D y_min y_max b y -
      ⟪pair (2 * yMid y_min y_max - g 0) (g 1), z - y⟫_ℝ =
      relaxedEnergy1D y_min y_max b (reflectFst y_min y_max z) -
        relaxedEnergy1D y_min y_max b (reflectFst y_min y_max y) -
        ⟪g, reflectFst y_min y_max z - reflectFst y_min y_max y⟫_ℝ := by
    rw [relaxedEnergy1D_reflectFst, relaxedEnergy1D_reflectFst]
    simp only [reflectFst, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring
  change ‖relaxedEnergy1D y_min y_max b z - relaxedEnergy1D y_min y_max b y -
      ⟪pair (2 * yMid y_min y_max - g 0) (g 1), z - y⟫_ℝ‖ ≤ ε * ‖z - y‖
  rw [hinner, ← hnorm]; exact hz

private noncomputable def qEl (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
private noncomputable def qLP (y_min b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0 + √b * z 1 - y_min) ^ 2 / (2 * (b + 1)) + y_min * z 0 - (1 / 2 : ℝ) * y_min ^ 2
private noncomputable def qRP (y_max b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 0 - √b * z 1 - y_max) ^ 2 / (2 * (b + 1)) + y_max * z 0 - (1 / 2 : ℝ) * y_max ^ 2
private noncomputable def q3P (y_min y_max b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  yMid y_min y_max * z 0 + √b * halfWidth y_min y_max * z 1 -
    (1 / 2 : ℝ) * yMid y_min y_max ^ 2 - (b / 2) * halfWidth y_min y_max ^ 2
private noncomputable def q4 (y_min y_max b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  yMid y_min y_max * z 0 + (1 / 2 : ℝ) * (b / (b + 1)) * z 1 ^ 2 - (1 / 2 : ℝ) * y_min * y_max

private lemma hasGradientAt_qEl (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt qEl (pair (u 0) (u 1)) u :=
  hasGradientAt_of_quad_remainder (1 / 2) 0 (1 / 2) fun z ↦ by
    simp only [qEl, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring

private lemma hasGradientAt_qLP {b : ℝ} (hb : 0 < b) (y_min : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (qLP y_min b) (pair ((u 0 + √b * u 1 - y_min) / (b + 1) + y_min)
      (√b * (u 0 + √b * u 1 - y_min) / (b + 1))) u :=
  hasGradientAt_of_quad_remainder (1 / (2 * (b + 1))) (√b / (b + 1)) (b / (2 * (b + 1))) fun z ↦ by
    simp only [qLP, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]
    have hb1 : b + 1 ≠ 0 := by linarith
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    field_simp [hb1]; rw [hsb]; ring

private lemma hasGradientAt_qRP {b : ℝ} (hb : 0 < b) (y_max : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (qRP y_max b) (pair ((u 0 - √b * u 1 - y_max) / (b + 1) + y_max)
      (-√b * (u 0 - √b * u 1 - y_max) / (b + 1))) u :=
  hasGradientAt_of_quad_remainder (1 / (2 * (b + 1))) (-√b / (b + 1)) (b / (2 * (b + 1)))
    fun z ↦ by
      simp only [qRP, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]
      have hb1 : b + 1 ≠ 0 := by linarith
      set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
      field_simp [hb1]; rw [hsb]; ring

private lemma hasGradientAt_q3P (y_min y_max b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (q3P y_min y_max b) (pair (yMid y_min y_max) (√b * halfWidth y_min y_max)) u :=
  hasGradientAt_of_quad_remainder 0 0 0 fun z ↦ by
    simp only [q3P, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring

private lemma hasGradientAt_q4 (y_min y_max b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (q4 y_min y_max b) (pair (yMid y_min y_max) ((b / (b + 1)) * u 1)) u :=
  hasGradientAt_of_quad_remainder 0 0 ((1 / 2 : ℝ) * (b / (b + 1))) fun z ↦ by
    simp only [q4, inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring

private lemma nhds_lt_abs_of_lt {y : EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : Continuous φ) (hlt : |y 1| < φ y) : ∀ᶠ z in 𝓝 y, |z 1| < φ z :=
  (isOpen_lt (continuous_abs.comp (continuous_apply_fin2 1)) hφ).mem_nhds hlt

private lemma nhds_gt_abs_of_gt {y : EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : Continuous φ) (hgt : φ y < |y 1|) : ∀ᶠ z in 𝓝 y, φ z < |z 1| :=
  (isOpen_lt hφ (continuous_abs.comp (continuous_apply_fin2 1))).mem_nhds hgt

private lemma hasGradientAt_strip_yStar_pos {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy0 : y 0 = yMid y_min y_max)
    (hy1 : y 1 = √b * halfWidth y_min y_max) :
    HasGradientAt (relaxedEnergy1D y_min y_max b)
      (pair (yMid y_min y_max) (√b * halfWidth y_min y_max)) y := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hw_pos : 0 < halfWidth y_min y_max := halfWidth_pos hymm
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hy1_pos : 0 < y 1 := by rw [hy1]; positivity
  have hy_mem : y ∈ relaxY3 y_min y_max b := by
    have hmid_eq : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b =
        √b * halfWidth y_min y_max := by
      rw [hy0, rZero_mid hymm.le]
      set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
      field_simp [hb.ne', hb_sqrt.ne']; rw [hsb]; ring
    have hle : √b * halfWidth y_min y_max ≤ (b + 1) / √b * halfWidth y_min y_max :=
      mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hb_sqrt, Real.mul_self_sqrt hb.le]; linarith)
        hw_pos.le
    exact ⟨hy0 ▸ yMid_mem_Ioo hymm, by rw [abs_of_pos hy1_pos, hy1, hmid_eq],
      by rw [abs_of_pos hy1_pos, hy1]; exact hle⟩
  have hf_val : relaxedEnergy1D y_min y_max b y = q3P y_min y_max b y := by
    rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb hy_mem, abs_of_pos hy1_pos]; rfl
  have hval_el : qEl y = q3P y_min y_max b y := by
    simp only [qEl, q3P, hy0, hy1, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm; rw [hsb]; ring
  have hval_lp : qLP y_min b y = q3P y_min y_max b y := by
    simp only [qLP, q3P, hy0, hy1, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    field_simp [hb1]; rw [hsb]; ring
  have hval_rp : qRP y_max b y = q3P y_min y_max b y := by
    simp only [qRP, q3P, hy0, hy1, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    field_simp [hb1]; rw [hsb]; ring
  have hg_lp : pair ((y 0 + √b * y 1 - y_min) / (b + 1) + y_min)
      (√b * (y 0 + √b * y 1 - y_min) / (b + 1)) =
      pair (yMid y_min y_max) (√b * halfWidth y_min y_max) := by
    rw [hy0, hy1, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    ext k; fin_cases k <;> simp <;> field_simp [hb1] <;> rw [hsb] <;> ring
  have hg_rp : pair ((y 0 - √b * y 1 - y_max) / (b + 1) + y_max)
      (-√b * (y 0 - √b * y 1 - y_max) / (b + 1)) =
      pair (yMid y_min y_max) (√b * halfWidth y_min y_max) := by
    rw [hy0, hy1, yMid_def, halfWidth_def]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    ext k; fin_cases k <;> simp <;> field_simp [hb1] <;> rw [hsb] <;> ring
  refine hasGradientAt_of_finite_cover ![qEl, qLP y_min b, qRP y_max b, q3P y_min y_max b]
    (fun i ↦ by fin_cases i
                · simpa [hy0, hy1] using hasGradientAt_qEl y
                · simpa [hg_lp] using hasGradientAt_qLP hb y_min y
                · have hq := hasGradientAt_qRP hb y_max y; rwa [hg_rp] at hq
                · exact hasGradientAt_q3P y_min y_max b y)
    (fun i ↦ by fin_cases i <;> [exact hval_el.trans hf_val.symm;
      exact hval_lp.trans hf_val.symm; exact hval_rp.trans hf_val.symm; exact hf_val.symm]) ?_
  have hz_ioo := (isOpen_Ioo.preimage (continuous_apply_fin2 0)).mem_nhds
    (show y 0 ∈ Ioo y_min y_max by rw [hy0]; exact yMid_mem_Ioo hymm)
  have hz1_pos := (isOpen_lt continuous_const (continuous_apply_fin2 1)).mem_nhds hy1_pos
  have hz_ltH := nhds_lt_abs_of_lt (φ := fun _ ↦ (b + 1) / √b * halfWidth y_min y_max)
    continuous_const (by rw [abs_of_pos hy1_pos, hy1]; refine mul_lt_mul_of_pos_right ?_ hw_pos
                         rw [lt_div_iff₀ hb_sqrt, Real.mul_self_sqrt hb.le]; linarith)
  filter_upwards [hz_ioo, hz1_pos, hz_ltH] with z hz0 hz1 hzh
  rcases lt_or_ge |z 1|
      ((b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (z 0) / b) with hzu | hzu
  · rcases le_total (z 0) (yMid y_min y_max) with hzm | hzm
    · rcases lt_or_ge |z 1| (rZero y_min y_max b (z 0)) with hr | hr
      · exact ⟨0, relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hr⟩
      · exact ⟨1, relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb ⟨hz0, hr, hzu⟩ hzm hz1.le⟩
    · rcases lt_or_ge |z 1| (rZero y_min y_max b (z 0)) with hr | hr
      · exact ⟨0, relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hr⟩
      · exact ⟨2, relaxedEnergy1D_eq_quad_of_mem_relaxY2_right_pos hb ⟨hz0, hr, hzu⟩ hzm hz1.le⟩
  · refine ⟨3, ?_⟩
    rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb ⟨hz0, hzu, hzh.le⟩, abs_of_pos hz1]; rfl

private lemma hasGradientAt_strip_relaxY2_left {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy0 : y 0 ∈ Ioo y_min y_max)
    (hy_mid : y 0 ≤ yMid y_min y_max) (hy1 : 0 ≤ y 1)
    (h1 : rZero y_min y_max b (y 0) ≤ y 1)
    (h2 : y 1 < (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b y) y := by
  have hb1 : b + 1 ≠ 0 := by linarith
  have hy_abs : |y 1| = y 1 := abs_of_nonneg hy1
  have hy_mem : y ∈ relaxY2 y_min y_max b := ⟨hy0, by rwa [hy_abs], by rwa [hy_abs]⟩
  have hy1_pos : 0 < y 1 :=
    ((isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy0).trans_le h1
  have hlt_m : y 0 < yMid y_min y_max :=
    lt_of_le_of_ne hy_mid (ne_yMid_of_mem_relaxY2 hymm.le hb hy_mem)
  have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := continuous_apply_fin2 0
  have hz_ioo := (isOpen_Ioo.preimage hcont0).mem_nhds hy0
  have hz1_pos := (isOpen_lt continuous_const (continuous_apply_fin2 1)).mem_nhds hy1_pos
  have hz_m :=
    (isOpen_lt hcont0 (continuous_const : Continuous fun _ ↦ yMid y_min y_max)).mem_nhds hlt_m
  have hzU := nhds_lt_abs_of_lt (φ := fun z ↦ (b + 1) / √b * halfWidth y_min y_max -
    rZero y_min y_max b (z 0) / b) (by fun_prop) (by rwa [hy_abs])
  have hg_eq : relaxedEnergy1DGrad y_min y_max b y =
      pair ((y 0 + √b * y 1 - y_min) / (b + 1) + y_min)
        (√b * (y 0 + √b * y 1 - y_min) / (b + 1)) := by
    rw [relaxedEnergy1DGrad_eq_of_mem_relaxY2 hy_mem, hy_abs, Real.sign_of_pos hy1_pos,
      Real.sign_of_pos (sub_pos.mpr hlt_m), rZero_eq_left ⟨hy0.1.le, hy_mid⟩]
    set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
    ext i; fin_cases i <;> simp <;> field_simp [hb1] <;> rw [hsb] <;> ring
  rw [hg_eq]
  rcases eq_or_lt_of_le h1 with heq1 | hlt1
  · have hq_eq : pair (y 0) (y 1) = pair ((y 0 + √b * y 1 - y_min) / (b + 1) + y_min)
        (√b * (y 0 + √b * y 1 - y_min) / (b + 1)) := by
      have hrz : rZero y_min y_max b (y 0) = √b * (y 0 - y_min) := rZero_eq_left ⟨hy0.1.le, hy_mid⟩
      rw [heq1] at hrz; rw [hrz]
      set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
      ext k; fin_cases k <;> simp <;> field_simp [hb1] <;> rw [hsb] <;> ring
    have hv0 : qEl y = relaxedEnergy1D y_min y_max b y := by
      rw [relaxedEnergy1D_eq_of_mem_relaxY2 hy_mem, hy_abs, heq1]; simp [qEl]
    refine hasGradientAt_of_finite_cover ![qEl, qLP y_min b]
      (fun i ↦ by fin_cases i <;> [simpa [hq_eq] using hasGradientAt_qEl y;
        exact hasGradientAt_qLP hb y_min y])
      (fun i ↦ by fin_cases i <;> [exact hv0;
        exact (relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb hy_mem hy_mid hy1).symm]) ?_
    filter_upwards [hz_ioo, hz1_pos, hz_m, hzU] with z hz0 hz1 hzm hzu
    rcases lt_or_ge |z 1| (rZero y_min y_max b (z 0)) with hr | hr
    · exact ⟨0, relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hr⟩
    · exact ⟨1, relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb ⟨hz0, hr, hzu⟩ hzm.le hz1.le⟩
  · refine (hasGradientAt_qLP hb y_min y).congr_of_eventuallyEq ?_
    have hz_r := nhds_gt_abs_of_gt ((continuous_rZero y_min y_max b).comp hcont0) (by rwa [hy_abs])
    filter_upwards [hz_ioo, hz1_pos, hz_m, hzU, hz_r] with z hz0 hz1 hzm hzu hzr
    exact relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb ⟨hz0, hzr.le, hzu⟩ hzm.le hz1.le

private lemma hasGradientAt_strip_relaxY3_left {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy0 : y 0 ∈ Ioo y_min y_max)
    (hy_mid : y 0 ≤ yMid y_min y_max) (hy1 : 0 ≤ y 1)
    (h2 : (b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b ≤ y 1)
    (h3 : y 1 ≤ (b + 1) / √b * halfWidth y_min y_max) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b y) y := by
  have hb_sqrt : 0 < √b := Real.sqrt_pos.mpr hb
  have hb1 : b + 1 ≠ 0 := by linarith
  let H : ℝ := (b + 1) / √b * halfWidth y_min y_max
  let hU : ℝ → ℝ := fun x ↦ H - rZero y_min y_max b x / b
  have hy_abs : |y 1| = y 1 := abs_of_nonneg hy1
  have hy1_pos : 0 < y 1 :=
    ((isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy0).trans_le
      ((rZero_le_upper_sub hymm.le hb (y 0)).trans h2)
  have hy_mem : y ∈ relaxY3 y_min y_max b := ⟨hy0, by rwa [hy_abs], by rwa [hy_abs]⟩
  rw [relaxedEnergy1DGrad_eq_of_mem_relaxY3 hymm hb hy_mem, Real.sign_of_pos hy1_pos, one_mul]
  have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := continuous_apply_fin2 0
  have hz_ioo := (isOpen_Ioo.preimage hcont0).mem_nhds hy0
  have hz1_pos := (isOpen_lt continuous_const (continuous_apply_fin2 1)).mem_nhds hy1_pos
  have h3_eq : ∀ z, z 0 ∈ Ioo y_min y_max → 0 < z 1 → hU (z 0) ≤ |z 1| → |z 1| ≤ H →
      relaxedEnergy1D y_min y_max b z = q3P y_min y_max b z := fun z hz0 hz1 hlo hhi ↦ by
    rw [relaxedEnergy1D_eq_affine_of_mem_relaxY3 hymm hb ⟨hz0, hlo, hhi⟩, abs_of_pos hz1]; rfl
  rcases eq_or_lt_of_le h2 with heq2 | hlt2
  · rcases eq_or_lt_of_le hy_mid with heq_m | hlt_m
    · have hy1_eq : y 1 = √b * halfWidth y_min y_max := by
        rw [← heq2]; dsimp [hU, H]; rw [heq_m, rZero_mid hymm.le]
        set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
        field_simp [hb.ne', hb_sqrt.ne']; rw [hsb]; ring
      exact hasGradientAt_strip_yStar_pos hymm hb heq_m hy1_eq
    · have hltH : y 1 < H := by
        have hr_pos := (isAdmissibleDissipation_rZero hymm hb).pos_of_mem_Ioo hymm hy0
        dsimp [hU] at heq2; linarith [div_pos hr_pos hb]
      have hz_m :=
        (isOpen_lt hcont0 (continuous_const : Continuous fun _ ↦ yMid y_min y_max)).mem_nhds hlt_m
      have hr_lt : rZero y_min y_max b (y 0) < y 1 := by
        rw [rZero_eq_left ⟨hy0.1.le, hy_mid⟩, ← heq2]
        have hlt_hw : y 0 - y_min < halfWidth y_min y_max := by
          rw [← yMid_sub_left y_min y_max]; linarith
        exact (mul_lt_mul_of_pos_left hlt_hw hb_sqrt).trans_le
          (sqrt_mul_halfWidth_le_upper_sub hymm.le hb (y 0))
      have heq' : y 1 = H - √b * (y 0 - y_min) / b := by
        rw [← heq2]; dsimp [hU]; rw [rZero_eq_left ⟨hy0.1.le, hy_mid⟩]
      have hg_eq : pair ((y 0 + √b * y 1 - y_min) / (b + 1) + y_min)
          (√b * (y 0 + √b * y 1 - y_min) / (b + 1)) =
          pair (yMid y_min y_max) (√b * halfWidth y_min y_max) := by
        dsimp [H] at heq'; rw [heq', yMid_def, halfWidth_def]
        set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
        ext k; fin_cases k <;> simp <;> field_simp [hb.ne', hb_sqrt.ne', hb1] <;>
          rw [hsb] <;> ring
      have hval0 : qLP y_min b y = relaxedEnergy1D y_min y_max b y := by
        rw [h3_eq y hy0 hy1_pos (by dsimp [hU, H]; rw [hy_abs, heq2]) (by rwa [hy_abs])]
        dsimp [qLP, q3P, H] at heq' ⊢; rw [heq', yMid_def, halfWidth_def]
        set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
        field_simp [hb.ne', hb_sqrt.ne', hb1]; rw [hsb]; ring
      refine hasGradientAt_of_finite_cover ![qLP y_min b, q3P y_min y_max b]
        (fun i ↦ by fin_cases i <;> [simpa [hg_eq] using hasGradientAt_qLP hb y_min y;
          exact hasGradientAt_q3P y_min y_max b y])
        (fun i ↦ by fin_cases i <;> [exact hval0;
          exact (h3_eq y hy0 hy1_pos (by dsimp [hU, H]; rw [hy_abs, heq2])
            (by rwa [hy_abs])).symm]) ?_
      have hz_r :=
        nhds_gt_abs_of_gt ((continuous_rZero y_min y_max b).comp hcont0) (by rwa [hy_abs])
      have hz_ltH := nhds_lt_abs_of_lt (φ := fun _ ↦ H) continuous_const (by rwa [hy_abs])
      filter_upwards [hz_ioo, hz1_pos, hz_m, hz_r, hz_ltH] with z hz0 hz1 hzm hzr hzh
      rcases lt_or_ge |z 1| (hU (z 0)) with hzu | hzu
      · exact ⟨0, relaxedEnergy1D_eq_quad_of_mem_relaxY2_left_pos hb ⟨hz0, hzr.le, hzu⟩ hzm.le
          hz1.le⟩
      · exact ⟨1, h3_eq z hz0 hz1 hzu hzh.le⟩
  · have hz_gtU := nhds_gt_abs_of_gt (φ := fun z ↦ hU (z 0)) (by fun_prop) (by rwa [hy_abs])
    rcases eq_or_lt_of_le h3 with heq3 | hlt3
    · have hg_eq : pair (yMid y_min y_max) ((b / (b + 1)) * y 1) =
          pair (yMid y_min y_max) (√b * halfWidth y_min y_max) := by
        rw [heq3]; dsimp [H]; set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
        ext k; fin_cases k <;> [simp; (simp; field_simp [hb_sqrt.ne', hb1]; rw [hsb])]
      have hval1 : q4 y_min y_max b y = relaxedEnergy1D y_min y_max b y := by
        rw [h3_eq y hy0 hy1_pos (by rwa [hy_abs]) (by rwa [hy_abs])]
        dsimp [q4, q3P]; rw [heq3]; dsimp [H]; rw [yMid_def, halfWidth_def]
        set sb : ℝ := √b; have hsb : b = sb ^ 2 := (Real.sq_sqrt hb.le).symm
        field_simp [hb.ne', hb_sqrt.ne', hb1]; rw [hsb]; ring
      refine hasGradientAt_of_finite_cover ![q3P y_min y_max b, q4 y_min y_max b]
        (fun i ↦ by fin_cases i <;> [exact hasGradientAt_q3P y_min y_max b y;
          simpa [hg_eq] using hasGradientAt_q4 y_min y_max b y])
        (fun i ↦ by fin_cases i <;> [
          exact (h3_eq y hy0 hy1_pos (by rwa [hy_abs]) (by rwa [hy_abs])).symm; exact hval1]) ?_
      filter_upwards [hz_ioo, hz1_pos, hz_gtU] with z hz0 hz1 hzu
      rcases le_or_gt |z 1| H with hzh | hzh
      · exact ⟨0, h3_eq z hz0 hz1 hzu.le hzh⟩
      · exact ⟨1, relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb ⟨hz0, hzh⟩⟩
    · refine (hasGradientAt_q3P y_min y_max b y).congr_of_eventuallyEq ?_
      have hz_ltH := nhds_lt_abs_of_lt (φ := fun _ ↦ H) continuous_const (by rwa [hy_abs])
      filter_upwards [hz_ioo, hz1_pos, hz_gtU, hz_ltH] with z hz0 hz1 hzu hzh
      exact h3_eq z hz0 hz1 hzu.le hzh.le

private lemma hasGradientAt_relaxedEnergy1D_left_nonneg {y_min y_max b : ℝ}
    (hymm : y_min < y_max) (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)}
    (hy0 : y 0 ∈ Ioo y_min y_max) (hy_mid : y 0 ≤ yMid y_min y_max) (hy1 : 0 ≤ y 1) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b y) y := by
  have hy_abs : |y 1| = y 1 := abs_of_nonneg hy1
  have hcont0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := continuous_apply_fin2 0
  rcases lt_or_ge (y 1) (rZero y_min y_max b (y 0)) with h1 | h1
  · rw [relaxedEnergy1DGrad_eq_of_mem_relaxY1 hymm.le (by rwa [mem_relaxY1_iff, hy_abs])]
    exact (hasGradientAt_qEl y).congr_of_eventuallyEq <|
      (nhds_lt_abs_of_lt ((continuous_rZero y_min y_max b).comp hcont0)
        (by rwa [hy_abs])).mono fun z hz ↦ relaxedEnergy1D_eq_of_mem_relaxY1 hymm.le hz
  · rcases lt_or_ge (y 1)
        ((b + 1) / √b * halfWidth y_min y_max - rZero y_min y_max b (y 0) / b) with h2 | h2
    · exact hasGradientAt_strip_relaxY2_left hymm hb hy0 hy_mid hy1 h1 h2
    · rcases le_or_gt (y 1) ((b + 1) / √b * halfWidth y_min y_max) with h3 | h3
      · exact hasGradientAt_strip_relaxY3_left hymm hb hy0 hy_mid hy1 h2 h3
      · rw [relaxedEnergy1DGrad_eq_of_mem_relaxY4 hymm hb ⟨hy0, by rwa [hy_abs]⟩]
        refine (hasGradientAt_q4 y_min y_max b y).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.preimage hcont0).mem_nhds hy0,
            nhds_gt_abs_of_gt (φ := fun _ ↦ (b + 1) / √b * halfWidth y_min y_max)
              continuous_const (by rwa [hy_abs])] with z hz0 hzh
        exact relaxedEnergy1D_eq_quad_of_mem_relaxY4 hymm hb ⟨hz0, hzh⟩

/-- On the open strip `(y_min, y_max) × ℝ`, `relaxedEnergy1D y_min y_max b` is everywhere
Fréchet differentiable with exact gradient `relaxedEnergy1DGrad y_min y_max b y`. -/
theorem hasGradientAt_relaxedEnergy1D_of_mem_strip {y_min y_max b : ℝ} (hymm : y_min < y_max)
    (hb : 0 < b) {y : EuclideanSpace ℝ (Fin 2)} (hy : y 0 ∈ Ioo y_min y_max) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b y) y := by
  have hnonneg : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 ∈ Ioo y_min y_max → 0 ≤ u 1 →
      HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b u) u := by
    intro u hu0 hu1
    rcases le_total (u 0) (yMid y_min y_max) with hmid | hmid
    · exact hasGradientAt_relaxedEnergy1D_left_nonneg hymm hb hu0 hmid hu1
    · have href_mem : reflectFst y_min y_max u 0 ∈ Ioo y_min y_max :=
        ⟨by simp [reflectFst]; linarith [hu0.2], by simp [reflectFst]; linarith [hu0.1]⟩
      have href_mid : reflectFst y_min y_max u 0 ≤ yMid y_min y_max := by
        simp [reflectFst, yMid_def] at hmid ⊢; linarith
      have hu1' : 0 ≤ reflectFst y_min y_max u 1 := by simpa [reflectFst] using hu1
      have hg := hasGradientAt_relaxedEnergy1D_left_nonneg hymm hb href_mem href_mid hu1'
      have hres := hasGradientAt_of_reflectFst hg
      rwa [relaxedEnergy1DGrad_reflectFst] at hres
  rcases le_total 0 (y 1) with hy1 | hy1
  · exact hnonneg y hy hy1
  · have heven : ∀ z, relaxedEnergy1D y_min y_max b (reflectSnd z) =
        relaxedEnergy1D y_min y_max b z := fun z ↦ by
      have hz : reflectSnd z = pair (z 0) (-z 1) := by rfl
      rw [hz, relaxedEnergy1D_pair_neg_right, pair_coords_eq]
    have hy' : reflectSnd y 0 ∈ Ioo y_min y_max := by simpa [reflectSnd] using hy
    have hy1' : 0 ≤ reflectSnd y 1 := by simpa [reflectSnd] using neg_nonneg.mpr hy1
    have hgrad := hnonneg (reflectSnd y) hy' hy1'
    have hres := hasGradientAt_of_reflectSnd heven hgrad
    rwa [relaxedEnergy1DGrad_reflectSnd] at hres

/-- On the left outer half-plane `y₁ < y_min`, `relaxedEnergy1D` has exact gradient
`relaxedEnergy1DGrad y_min y_max b y`. -/
theorem hasGradientAt_relaxedEnergy1D_of_lt {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y 0 < y_min) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b y) y := by
  rw [relaxedEnergy1DGrad_eq_of_mem_tildeY (mem_tildeY_iff.mpr (Or.inl hy.le))]
  have hev : relaxedEnergy1D y_min y_max b =ᶠ[𝓝 y]
      fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * z 1 ^ 2 := by
    filter_upwards [(continuous_apply_fin2 0).continuousAt.eventually (eventually_lt_nhds hy)]
      with z hz
    exact relaxedEnergy1D_eq_of_mem_tildeY (mem_tildeY_iff.mpr (Or.inl hz.le))
  refine (hasGradientAt_of_quad_remainder (1 / 2) 0 ((1 / 2 : ℝ) * (b / (b + 1))) fun z ↦ by
    simp only [inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring
    ).congr_of_eventuallyEq hev

/-- On the right outer half-plane `y_max < y₁`, `relaxedEnergy1D` has exact gradient
`relaxedEnergy1DGrad y_min y_max b y`. -/
theorem hasGradientAt_relaxedEnergy1D_of_gt {y_min y_max b : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y_max < y 0) :
    HasGradientAt (relaxedEnergy1D y_min y_max b) (relaxedEnergy1DGrad y_min y_max b y) y := by
  rw [relaxedEnergy1DGrad_eq_of_mem_tildeY (mem_tildeY_iff.mpr (Or.inr hy.le))]
  have hev : relaxedEnergy1D y_min y_max b =ᶠ[𝓝 y]
      fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * (b / (b + 1)) * z 1 ^ 2 := by
    filter_upwards [(continuous_apply_fin2 0).continuousAt.eventually (eventually_gt_nhds hy)]
      with z hz
    exact relaxedEnergy1D_eq_of_mem_tildeY (mem_tildeY_iff.mpr (Or.inr hz.le))
  refine (hasGradientAt_of_quad_remainder (1 / 2) 0 ((1 / 2 : ℝ) * (b / (b + 1))) fun z ↦ by
    simp only [inner_fin2, PiLp.sub_apply, pair_apply_zero, pair_apply_one]; ring
    ).congr_of_eventuallyEq hev

end CandidateEnergy
end Papers.arxiv_2212_11783.VariationalPlasticity
