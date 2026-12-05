module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.Manifolds
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pointwise Hodge Raising, Lowering, and Minkowski Hodge Star

This module formalizes the pointwise algebraic Hodge star constructions of Fecko (2024), Section
2 and Appendix A.2:

1. Musical sharp map (`sharpCovector`), elementary basis wedges (`basisCovectorWedge`), and
   mixed tensors (`raisedMixedTensor`, `loweredMixedTensor`).
2. Frame-independent pointwise Hodge raising (`hodgeRaiseAt`) and lowering (`hodgeLowerAt`)
   operators via Mathlib's `MultilinearMap` and `AlternatingMap`, with basis-form actions.
3. Pointwise Minkowski/Lorentzian cometric (`minkowskiCometricAt`) with signature `(+, -, ..., -)`
   and pointwise Minkowski Hodge star (`minkowskiHodgeStarAt`) defined via `hodgeRaiseAt`.
-/

public section

noncomputable section

open scoped Manifold Topology
open Module TauCeti

namespace Papers.arxiv_2206_09788

section PointwiseHodge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V]

/-- Musical sharp vector `H♯(θ) ∈ V` associated to a type-`(2, 0)` tensor
`H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ` and a covector `θ : V →L[ℝ] ℝ`, defined in any
basis `e` by `∑ i, H(θ, eⁱ) • eᵢ`. -/
def sharpCovector (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (θ : V →L[ℝ] ℝ) : V :=
  let b := Module.finBasis ℝ V
  ∑ i, H θ (continuousDualBasis b i) • b i

/-- Evaluating any covector `φ` on `sharpCovector H θ` returns `H θ φ`. -/
@[simp]
theorem apply_sharpCovector (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (θ φ : V →L[ℝ] ℝ) : φ (sharpCovector H θ) = H θ φ := by
  let b := Module.finBasis ℝ V
  change φ (∑ i, H θ (continuousDualBasis b i) • b i) = H θ φ
  rw [map_sum]
  have hsum : ∑ i, φ (H θ (continuousDualBasis b i) • b i) =
      H θ (∑ i, φ (b i) • continuousDualBasis b i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hsum]; congr 1; ext v; rw [sum_apply]
  conv_rhs => rw [← b.sum_repr v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, map_smul, smul_eq_mul, continuousDualBasis_apply, mul_comm]

/-- `sharpCovector H θ` expands as `∑ i, H(θ, eⁱ) • eᵢ` in any basis `e` of `V`. -/
theorem sharpCovector_eq_of_basis {m : ℕ}
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (e : Basis (Fin m) ℝ V) (θ : V →L[ℝ] ℝ) :
    sharpCovector H θ = ∑ i, H θ (continuousDualBasis e i) • e i := by
  conv_lhs => rw [← e.sum_repr (sharpCovector H θ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [← continuousDualBasis_apply e i, apply_sharpCovector]

@[simp]
theorem sharpCovector_zero (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) :
    sharpCovector H 0 = 0 := by simp [sharpCovector]

@[simp]
theorem sharpCovector_add (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (θ₁ θ₂ : V →L[ℝ] ℝ) :
    sharpCovector H (θ₁ + θ₂) = sharpCovector H θ₁ + sharpCovector H θ₂ := by
  simp [sharpCovector, add_smul, Finset.sum_add_distrib]

@[simp]
theorem sharpCovector_smul (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (c : ℝ) (θ : V →L[ℝ] ℝ) : sharpCovector H (c • θ) = c • sharpCovector H θ := by
  simp [sharpCovector, mul_smul, Finset.smul_sum]

/-- Elementary basis `p`-covector `e^{c₀} ∧ ⋯ ∧ e^{c_{p-1}}` associated to a basis `e` of `V` and
an index tuple `c : Fin p → Fin (n + 1)` (`\eqref{*nabaze}`). -/
def basisCovectorWedge {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (c : Fin p → Fin (n + 1)) :
    V [⋀^Fin p]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi fun i : Fin p ↦ (continuousDualBasis e (c i)).toLinearMap))

@[simp]
theorem basisCovectorWedge_apply {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (c : Fin p → Fin (n + 1)) (v : Fin p → V) :
    basisCovectorWedge e c v =
      (Matrix.of fun i j : Fin p ↦ continuousDualBasis e (c i) (v j)).det := by
  unfold basisCovectorWedge
  simp only [AlternatingMap.coe_toContinuousAlternatingMap, AlternatingMap.compLinearMap_apply]
  rw [← Matrix.det_transpose]; rfl

/-- Evaluation of `basisCovectorWedge e c` on a basis tuple `e ∘ a`. -/
theorem basisCovectorWedge_apply_basis {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (c a : Fin p → Fin (n + 1)) :
    basisCovectorWedge e c (e ∘ a) =
      ∑ σ : Equiv.Perm (Fin p),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin p, if c (σ i) = a i then (1 : ℝ) else 0 := by
  rw [basisCovectorWedge_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Matrix.of_apply, Function.comp_apply, continuousDualBasis_apply, Basis.repr_self,
    Finsupp.single_apply, eq_comm]

private lemma multilinear_expand_vec {W : Type*} [AddCommGroup W] [Module ℝ W] {k m : ℕ}
    (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ W) ℝ) (v : Fin k → W) (b : Fin m → W)
    (C : Fin k → Fin m → ℝ) (hv : ∀ r, v r = ∑ d, C r d • b d) :
    f v = ∑ d : Fin k → Fin m, (∏ r : Fin k, C r (d r)) * f (b ∘ d) := by
  have hv' : v = fun r : Fin k ↦ ∑ d ∈ (Finset.univ : Finset (Fin m)), C r d • b d := funext hv
  conv_lhs => rw [hv']
  rw [f.map_sum_finset, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [f.map_smul_univ, smul_eq_mul]; rfl

private lemma sum_alt_mul_dual_prod {n q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (A : AlternatingMap ℝ V ℝ (Fin q)) (v : Fin q → V) :
    (∑ b : Fin q → Fin (n + 1), A (e ∘ b) * ∏ s : Fin q, continuousDualBasis e (b s) (v s)) =
      A v := by
  symm; change A.toMultilinearMap v = _
  rw [multilinear_expand_vec A.toMultilinearMap v e
    (fun s b_s ↦ continuousDualBasis e b_s (v s)) fun s ↦ by
      conv_lhs => rw [← e.sum_repr (v s)]
      exact Finset.sum_congr rfl fun b_s _ ↦ by rw [continuousDualBasis_apply]]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma sum_basisCovectorWedge_mul_right {W : Type*} [AddCommGroup W] [Module ℝ W]
    {n q : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (v : Fin q → V)
    (B : AlternatingMap ℝ W ℝ (Fin q)) (g : Fin (n + 1) → W) :
    (∑ b : Fin q → Fin (n + 1), B (g ∘ b) * basisCovectorWedge e b v) =
      (Nat.factorial q : ℝ) *
        ∑ b : Fin q → Fin (n + 1), B (g ∘ b) * ∏ s : Fin q, continuousDualBasis e (b s) (v s) := by
  have hrhs : (∑ b : Fin q → Fin (n + 1), B (g ∘ b) * basisCovectorWedge e b v) =
      ∑ σ : Equiv.Perm (Fin q), ∑ b : Fin q → Fin (n + 1),
        (Equiv.Perm.sign σ : ℝ) * B (g ∘ b) *
          ∏ s : Fin q, continuousDualBasis e (b (σ s)) (v s) := by
    simp only [basisCovectorWedge_apply, Matrix.det_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]; simp only [Matrix.of_apply, mul_assoc, mul_left_comm]
  rw [hrhs]
  have hperm (σ : Equiv.Perm (Fin q)) :
      (∑ b : Fin q → Fin (n + 1), (Equiv.Perm.sign σ : ℝ) * B (g ∘ b) *
        ∏ s : Fin q, continuousDualBasis e (b (σ s)) (v s)) =
      ∑ b : Fin q → Fin (n + 1), B (g ∘ b) * ∏ s : Fin q, continuousDualBasis e (b s) (v s) := by
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Fin q ↦ Fin (n + 1)) σ.symm)
      _ _ fun b ↦ ?_
    have hcomp : g ∘ (Equiv.piCongrLeft' (fun _ : Fin q ↦ Fin (n + 1)) σ.symm b) = (g ∘ b) ∘ σ :=
      rfl
    have hprod : (∏ s : Fin q, continuousDualBasis e (b (σ s)) (v s)) = ∏ s : Fin q,
        continuousDualBasis e ((Equiv.piCongrLeft' _ σ.symm b) s) (v s) := rfl
    rw [hcomp, hprod, B.map_perm, Units.smul_def, zsmul_eq_mul]
  simp_rw [hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Every continuous `p`-form `α` expands in terms of `basisCovectorWedge e c` as
`α = (1 / p!) ∑_{c} α(e_{c₀}, …, e_{c_{p-1}}) e^{c₀} ∧ ⋯ ∧ e^{c_{p-1}}`. -/
theorem eq_sum_basisCovectorWedge {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    α = ((Nat.factorial p : ℝ)⁻¹) •
      ∑ c : Fin p → Fin (n + 1), α (e ∘ c) • basisCovectorWedge e c := by
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  change α v = ((Nat.factorial p : ℝ)⁻¹) *
    ∑ b : Fin p → Fin (n + 1), α.toAlternatingMap (e ∘ b) * basisCovectorWedge e b v
  rw [sum_basisCovectorWedge_mul_right e v α.toAlternatingMap e, sum_alt_mul_dual_prod,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]
  rfl

/-- Mixed tensor `ω^{a₁…a_p}_{b₁…b_q} := H^{a₁â₁}⋯H^{a_pâ_p} Ω_{â₁…â_p b₁…b_q}` obtained by
raising the first `p` indices of a top-degree form `Ω` with a type-`(2, 0)` tensor `H`
(`\eqref{defHodge2}`, `\eqref{omegaabcdviahab}`, `\eqref{omegaabcdviatildekab1}`). -/
def raisedMixedTensor {n p q : ℕ} (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) : ℝ :=
  ∑ aHat : Fin p → Fin (n + 1),
    (∏ r : Fin p, H (continuousDualBasis e (a r)) (continuousDualBasis e (aHat r))) *
      Ω (Fin.append (e ∘ aHat) (e ∘ b) ∘ finCongr hpq.symm)

theorem raisedMixedTensor_def {n p q : ℕ} (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) :
    raisedMixedTensor H Ω e hpq a b =
      ∑ aHat : Fin p → Fin (n + 1),
        (∏ r : Fin p, H (continuousDualBasis e (a r)) (continuousDualBasis e (aHat r))) *
          Ω (Fin.append (e ∘ aHat) (e ∘ b) ∘ finCongr hpq.symm) :=
  raisedMixedTensor.eq_def H Ω e hpq a b

/-- Mixed tensor `ω^{a₁…a_p}_{b₁…b_q} := Ω̃^{a₁…a_p b̂₁…b̂_q} h̃_{b₁b̂₁}⋯h̃_{b_qb̂_q}` obtained by
lowering the last `q` indices of a top-degree polyvector `Ω̃` with a type-`(0, 2)` tensor `h̃`
(`\eqref{omegaabcdviatildehab}`, `\eqref{omegaabcdviakab1}`). -/
def loweredMixedTensor {n p q : ℕ} (hTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) : ℝ :=
  ∑ bHat : Fin q → Fin (n + 1),
    ΩTilde (Fin.append (continuousDualBasis e ∘ a) (continuousDualBasis e ∘ bHat) ∘
      finCongr hpq.symm) * (∏ s : Fin q, hTilde (e (b s)) (e (bHat s)))

theorem loweredMixedTensor_def {n p q : ℕ} (hTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) :
    loweredMixedTensor hTilde ΩTilde e hpq a b =
      ∑ bHat : Fin q → Fin (n + 1),
        ΩTilde (Fin.append (continuousDualBasis e ∘ a) (continuousDualBasis e ∘ bHat) ∘
          finCongr hpq.symm) * (∏ s : Fin q, hTilde (e (b s)) (e (bHat s))) :=
  loweredMixedTensor.eq_def hTilde ΩTilde e hpq a b

private lemma fin_append_update_inl {W : Type*} {n p q : ℕ} {_ : DecidableEq (Fin p)}
    (hpq : p + q = n + 1) (u : Fin p → W) (v : Fin q → W) (i : Fin p) (z : W) :
    Fin.append (Function.update u i z) v ∘ finCongr hpq.symm =
      Function.update (Fin.append u v ∘ finCongr hpq.symm)
        (finCongr hpq (finSumFinEquiv (m := p) (n := q) (Sum.inl i))) z := by
  ext idx
  obtain ⟨r | s, hs⟩ := (finSumFinEquiv (m := p) (n := q)).surjective (finCongr hpq.symm idx)
  · have hidx : idx = finCongr hpq (finSumFinEquiv (Sum.inl r)) :=
      Fin.ext (congrArg Fin.val hs).symm
    subst hidx; by_cases hri : r = i <;>
      simp [hri, Function.update_apply, finSumFinEquiv_apply_left, Fin.append_left]
  · have hidx : idx = finCongr hpq (finSumFinEquiv (Sum.inr s)) :=
      Fin.ext (congrArg Fin.val hs).symm
    subst hidx
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
    simp [finSumFinEquiv_apply_right, Fin.append_right]

private lemma fin_append_update_inr {W : Type*} {n p q : ℕ} {_ : DecidableEq (Fin q)}
    (hpq : p + q = n + 1) (u : Fin p → W) (v : Fin q → W) (i : Fin q) (z : W) :
    Fin.append u (Function.update v i z) ∘ finCongr hpq.symm =
      Function.update (Fin.append u v ∘ finCongr hpq.symm)
        (finCongr hpq (finSumFinEquiv (m := p) (n := q) (Sum.inr i))) z := by
  ext idx
  obtain ⟨r | s, hs⟩ := (finSumFinEquiv (m := p) (n := q)).surjective (finCongr hpq.symm idx)
  · have hidx : idx = finCongr hpq (finSumFinEquiv (Sum.inl r)) :=
      Fin.ext (congrArg Fin.val hs).symm
    subst hidx
    rw [Function.update_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
    simp [finSumFinEquiv_apply_left, Fin.append_left]
  · have hidx : idx = finCongr hpq (finSumFinEquiv (Sum.inr s)) :=
      Fin.ext (congrArg Fin.val hs).symm
    subst hidx; by_cases hsi : s = i <;>
      simp [hsi, Function.update_apply, finSumFinEquiv_apply_right, Fin.append_right]

private def topPrefixAlt {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {n p q : ℕ} (Ω : W [⋀^Fin (n + 1)]→L[ℝ] ℝ) (hpq : p + q = n + 1)
    (u : Fin p → W) : AlternatingMap ℝ W ℝ (Fin q) where
  toFun := fun y ↦ Ω (Fin.append u y ∘ finCongr hpq.symm)
  map_update_add' := fun v i x y ↦ by
    rw [fin_append_update_inr hpq u v i (x + y), fin_append_update_inr hpq u v i x,
      fin_append_update_inr hpq u v i y, Ω.map_update_add]
  map_update_smul' := fun v i c x ↦ by
    rw [fin_append_update_inr hpq u v i (c • x), fin_append_update_inr hpq u v i x,
      Ω.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' := fun v i j hv hij ↦ by
    refine Ω.map_eq_zero_of_eq _ (i := finCongr hpq (finSumFinEquiv (Sum.inr i)))
      (j := finCongr hpq (finSumFinEquiv (Sum.inr j))) (by simp [Fin.append, hv]) fun h ↦
      hij (Sum.inr.inj ((finSumFinEquiv (m := p) (n := q)).injective ((finCongr hpq).injective h)))

private def topSuffixAlt {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {n p q : ℕ} (Ω : W [⋀^Fin (n + 1)]→L[ℝ] ℝ) (hpq : p + q = n + 1)
    (v : Fin q → W) : AlternatingMap ℝ W ℝ (Fin p) where
  toFun := fun x ↦ Ω (Fin.append x v ∘ finCongr hpq.symm)
  map_update_add' := fun u i x y ↦ by
    rw [fin_append_update_inl hpq u v i (x + y), fin_append_update_inl hpq u v i x,
      fin_append_update_inl hpq u v i y, Ω.map_update_add]
  map_update_smul' := fun u i c x ↦ by
    rw [fin_append_update_inl hpq u v i (c • x), fin_append_update_inl hpq u v i x,
      Ω.map_update_smul, RingHom.id_apply]
  map_eq_zero_of_eq' := fun u i j hu hij ↦ by
    refine Ω.map_eq_zero_of_eq _ (i := finCongr hpq (finSumFinEquiv (Sum.inl i)))
      (j := finCongr hpq (finSumFinEquiv (Sum.inl j))) (by simp [Fin.append, hu]) fun h ↦
      hij (Sum.inl.inj ((finSumFinEquiv (m := p) (n := q)).injective ((finCongr hpq).injective h)))

private lemma sum_basis_change_contract {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂] {k m : ℕ}
    (f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ W₁) ℝ)
    (g : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ W₂) ℝ)
    (u b : Fin m → W₁) (w bTilde : Fin m → W₂) (M N : Matrix (Fin m) (Fin m) ℝ) (hMN : M * N = 1)
    (hu : ∀ r, u r = ∑ c, M c r • b c) (hw : ∀ r, w r = ∑ d, N r d • bTilde d) :
    (∑ a : Fin k → Fin m, f (u ∘ a) * g (w ∘ a)) =
      ∑ c : Fin k → Fin m, f (b ∘ c) * g (bTilde ∘ c) := by
  have hf (a) : f (u ∘ a) = ∑ c : Fin k → Fin m, (∏ r : Fin k, M (c r) (a r)) * f (b ∘ c) :=
    multilinear_expand_vec f (u ∘ a) b (fun r c ↦ M c (a r)) fun r ↦ hu (a r)
  have hg (a) : g (w ∘ a) = ∑ d : Fin k → Fin m, (∏ r : Fin k, N (a r) (d r)) * g (bTilde ∘ d) :=
    multilinear_expand_vec g (w ∘ a) bTilde (fun r d ↦ N (a r) d) fun r ↦ hw (a r)
  simp_rw [hf, hg, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_comm]
  have hcontract (d : Fin k → Fin m) :
      (∑ a : Fin k → Fin m, ((∏ r, M (c r) (a r)) * f (b ∘ c)) *
        ((∏ r, N (a r) (d r)) * g (bTilde ∘ d))) =
      (∏ r : Fin k, (1 : Matrix (Fin m) (Fin m) ℝ) (c r) (d r)) *
        (f (b ∘ c) * g (bTilde ∘ d)) := by
    have hprod (a : Fin k → Fin m) : ((∏ r, M (c r) (a r)) * f (b ∘ c)) *
          ((∏ r, N (a r) (d r)) * g (bTilde ∘ d)) =
        (∏ r : Fin k, M (c r) (a r) * N (a r) (d r)) * (f (b ∘ c) * g (bTilde ∘ d)) := by
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hprod, ← Finset.sum_mul, ← Fintype.prod_sum (fun r x ↦ M (c r) x * N x (d r))]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← hMN, Matrix.mul_apply]
  simp_rw [hcontract]; rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc; obtain ⟨r, hr⟩ := Function.ne_iff.mp hdc
    have hz : (1 : Matrix (Fin m) (Fin m) ℝ) (c r) (d r) = 0 := Matrix.one_apply_ne (Ne.symm hr)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hz, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma sum_basisCovectorWedge_mul_left {W : Type*} [AddCommGroup W] [Module ℝ W]
    {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (c : Fin p → Fin (n + 1))
    (A : AlternatingMap ℝ W ℝ (Fin p)) (f : Fin (n + 1) → W) :
    (∑ a : Fin p → Fin (n + 1), basisCovectorWedge e c (e ∘ a) * A (f ∘ a)) =
      (Nat.factorial p : ℝ) * A (f ∘ c) := by
  simp_rw [basisCovectorWedge_apply_basis, Finset.sum_mul]; rw [Finset.sum_comm]
  have hperm (σ : Equiv.Perm (Fin p)) : ∑ a : Fin p → Fin (n + 1),
      (Equiv.Perm.sign σ : ℝ) * (∏ i, if c (σ i) = a i then (1 : ℝ) else 0) * A (f ∘ a) =
      A (f ∘ c) := by
    rw [Finset.sum_eq_single (c ∘ σ)]
    · have h1 : (∏ i : Fin p, if c (σ i) = (c ∘ σ) i then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp
      have hcomp : f ∘ (c ∘ σ) = (f ∘ c) ∘ σ := rfl
      rw [h1, mul_one, hcomp, A.map_perm, Units.smul_def, zsmul_eq_mul, ← mul_assoc,
        ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    · intro a _ ha; obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi), mul_zero, zero_mul]
    · intro hc; exact absurd (Finset.mem_univ (c ∘ σ)) hc
  simp_rw [hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private def hodgeRaiseAlt {n p q : ℕ} (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) : AlternatingMap ℝ V ℝ (Fin q) :=
  ((Nat.factorial p : ℝ)⁻¹) •
    ∑ a : Fin p → Fin (n + 1),
      α (e ∘ a) • topPrefixAlt Ω hpq (sharpCovector H ∘ continuousDualBasis e ∘ a)

/-- Pointwise Hodge raising operator `*_{H, Ω} : Λ^p(V*) → Λ^q(V*)` (`p + q = n + 1`) formed
by raising indices of `Ω` via `H` (`\eqref{defHodge2}`). -/
def hodgeRaiseAt {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin q]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (hodgeRaiseAlt H Ω (finBasisOfFinrankEq ℝ V hV) hpq α)

/-- Frame-independence of `hodgeRaiseAt`: in any basis `e` of `V`,
`(hodgeRaiseAt hV H Ω hpq α) v` equals
`(1 / p!) ∑_a α(e_{a₀},…,e_{a_{p-1}}) Ω(H♯e^{a₀},…,H♯e^{a_{p-1}},v)`. -/
theorem hodgeRaiseAt_eq_of_basis {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) (v : Fin q → V) :
    hodgeRaiseAt hV H Ω hpq α v =
      ((Nat.factorial p : ℝ)⁻¹) *
        ∑ a : Fin p → Fin (n + 1),
          α (e ∘ a) * Ω (Fin.append (sharpCovector H ∘ continuousDualBasis e ∘ a) v ∘
            finCongr hpq.symm) := by
  unfold hodgeRaiseAt
  rw [AlternatingMap.coe_toContinuousAlternatingMap]
  change hodgeRaiseAlt H Ω (finBasisOfFinrankEq ℝ V hV) hpq α v = _
  dsimp only [hodgeRaiseAlt, topPrefixAlt]
  simp only [smul_apply, sum_apply, smul_eq_mul]
  congr 1; symm
  let b := finBasisOfFinrankEq ℝ V hV
  refine sum_basis_change_contract α.toAlternatingMap.toMultilinearMap
    (topSuffixAlt Ω hpq v).toMultilinearMap e b
    (sharpCovector H ∘ continuousDualBasis e) (sharpCovector H ∘ continuousDualBasis b)
    (b.toMatrix e) (e.toMatrix b) (b.toMatrix_mul_toMatrix_flip e) ?_ ?_
  · intro r; rw [← b.sum_repr (e r)]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (b.repr (e r)) c • b c = (b.toMatrix e) c r • b c; rw [Basis.toMatrix_apply]
  · intro r; simp only [Function.comp_apply, continuousDualBasis_changeOfBasis b e r]; clear v
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction_on with
    | empty => simp
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd, sharpCovector_add, sharpCovector_smul, ih, Finset.sum_insert hd]

/-- Action of `hodgeRaiseAt` on elementary basis forms `\eqref{*nabaze}`:
`*_{H,Ω}(e^{c₀} ∧ ⋯ ∧ e^{c_{p-1}}) =
(1 / q!) ∑_{b} ω^{c₀…c_{p-1}}_{b₀…b_{q-1}} e^{b₀} ∧ ⋯ ∧ e^{b_{q-1}}`. -/
theorem hodgeRaiseAt_apply_basis {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (e : Basis (Fin (n + 1)) ℝ V) (c : Fin p → Fin (n + 1)) :
    hodgeRaiseAt hV H Ω hpq (basisCovectorWedge e c) =
      ((Nat.factorial q : ℝ)⁻¹) •
        ∑ b : Fin q → Fin (n + 1),
          raisedMixedTensor H Ω e hpq c b • basisCovectorWedge e b := by
  ext v
  rw [hodgeRaiseAt_eq_of_basis hV H Ω hpq e, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  let fSharp : Fin (n + 1) → V := fun r ↦ sharpCovector H (continuousDualBasis e r)
  have hlhs := sum_basisCovectorWedge_mul_left e c (topSuffixAlt Ω hpq v) fSharp
  change ((Nat.factorial p : ℝ)⁻¹) * (∑ a : Fin p → Fin (n + 1),
      basisCovectorWedge e c (e ∘ a) * (topSuffixAlt Ω hpq v) (fSharp ∘ a)) = _
  rw [hlhs, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]
  change (topSuffixAlt Ω hpq v).toMultilinearMap (fSharp ∘ c) = _
  rw [multilinear_expand_vec (topSuffixAlt Ω hpq v).toMultilinearMap (fSharp ∘ c) e
    (fun r s ↦ H (continuousDualBasis e (c r)) (continuousDualBasis e s))
    (fun r ↦ sharpCovector_eq_of_basis H e (continuousDualBasis e (c r)))]
  have hrhs_swap : (∑ b : Fin q → Fin (n + 1),
        (raisedMixedTensor H Ω e hpq c b • basisCovectorWedge e b) v) =
      ∑ aHat : Fin p → Fin (n + 1),
        (∏ r : Fin p, H (continuousDualBasis e (c r)) (continuousDualBasis e (aHat r))) *
          ∑ b : Fin q → Fin (n + 1),
            (topPrefixAlt Ω hpq (e ∘ aHat)) (e ∘ b) * basisCovectorWedge e b v := by
    simp only [raisedMixedTensor, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    change _ = _ * (Ω (Fin.append (e ∘ aHat) (e ∘ b) ∘ finCongr hpq.symm) * _); ring
  rw [hrhs_swap]; simp_rw [sum_basisCovectorWedge_mul_right e v _ e, sum_alt_mul_dual_prod]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  have hq : (Nat.factorial q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  change _ * (topPrefixAlt Ω hpq (e ∘ aHat)) v =
    ((Nat.factorial q : ℝ)⁻¹) * (_ * ((Nat.factorial q : ℝ) * (topPrefixAlt Ω hpq (e ∘ aHat)) v))
  field_simp

@[simp] theorem hodgeRaiseAt_zero {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) : hodgeRaiseAt hV H Ω hpq 0 = 0 := by
  ext v; rw [hodgeRaiseAt_eq_of_basis hV H Ω hpq (finBasisOfFinrankEq ℝ V hV)]; simp

@[simp] theorem hodgeRaiseAt_add {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeRaiseAt hV H Ω hpq (α + β) = hodgeRaiseAt hV H Ω hpq α + hodgeRaiseAt hV H Ω hpq β := by
  ext v; simp only [hodgeRaiseAt_eq_of_basis hV H Ω hpq (finBasisOfFinrankEq ℝ V hV),
    ContinuousAlternatingMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem hodgeRaiseAt_smul {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (c : ℝ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeRaiseAt hV H Ω hpq (c • α) = c • hodgeRaiseAt hV H Ω hpq α := by
  ext v; simp only [hodgeRaiseAt_eq_of_basis hV H Ω hpq (finBasisOfFinrankEq ℝ V hV),
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem hodgeRaiseAt_neg {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeRaiseAt hV H Ω hpq (-α) = -hodgeRaiseAt hV H Ω hpq α := by
  rw [← neg_one_smul ℝ α, hodgeRaiseAt_smul, neg_one_smul]

@[simp] theorem hodgeRaiseAt_sub {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeRaiseAt hV H Ω hpq (α - β) = hodgeRaiseAt hV H Ω hpq α - hodgeRaiseAt hV H Ω hpq β := by
  rw [sub_eq_add_neg, hodgeRaiseAt_add, hodgeRaiseAt_neg, sub_eq_add_neg]

private def hodgeLowerAlt {n p q : ℕ} (hTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) : AlternatingMap ℝ V ℝ (Fin q) :=
  ((Nat.factorial p : ℝ)⁻¹) • ∑ a : Fin p → Fin (n + 1), α (e ∘ a) •
    (topPrefixAlt ΩTilde hpq (continuousDualBasis e ∘ a)).compLinearMap hTilde.toLinearMap

/-- Pointwise Hodge lowering operator `*_{h̃, Ω̃} : Λ^p(V*) → Λ^q(V*)` (`p + q = n + 1`) formed
by lowering indices of a top-degree polyvector `Ω̃` via `h̃`
(`\eqref{omegaabcdviatildehab}`, `\eqref{omegaabcdviakab1}`). -/
def hodgeLowerAt {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin q]→L[ℝ] ℝ :=
  AlternatingMap.toContinuousAlternatingMap
    (hodgeLowerAlt hTilde ΩTilde (finBasisOfFinrankEq ℝ V hV) hpq α)

/-- Frame-independence of `hodgeLowerAt`. -/
theorem hodgeLowerAt_eq_of_basis {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (e : Basis (Fin (n + 1)) ℝ V)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) (v : Fin q → V) :
    hodgeLowerAt hV hTilde ΩTilde hpq α v =
      ((Nat.factorial p : ℝ)⁻¹) *
        ∑ a : Fin p → Fin (n + 1),
          α (e ∘ a) * ΩTilde (Fin.append (continuousDualBasis e ∘ a) (hTilde ∘ v) ∘
            finCongr hpq.symm) := by
  unfold hodgeLowerAt
  rw [AlternatingMap.coe_toContinuousAlternatingMap]
  change hodgeLowerAlt hTilde ΩTilde (finBasisOfFinrankEq ℝ V hV) hpq α v = _
  dsimp only [hodgeLowerAlt, topPrefixAlt]
  simp only [AlternatingMap.compLinearMap_apply, smul_apply, sum_apply, smul_eq_mul,
    ContinuousLinearMap.coe_coe]
  congr 1; symm
  let b := finBasisOfFinrankEq ℝ V hV
  refine sum_basis_change_contract α.toAlternatingMap.toMultilinearMap
    (topSuffixAlt ΩTilde hpq (hTilde ∘ v)).toMultilinearMap e b
    (continuousDualBasis e) (continuousDualBasis b)
    (b.toMatrix e) (e.toMatrix b) (b.toMatrix_mul_toMatrix_flip e) ?_ ?_
  · intro r; rw [← b.sum_repr (e r)]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (b.repr (e r)) c • b c = (b.toMatrix e) c r • b c; rw [Basis.toMatrix_apply]
  · intro r; exact continuousDualBasis_changeOfBasis b e r

/-- Action of `hodgeLowerAt` on elementary basis forms `\eqref{*nabaze}`:
`*_{h̃,Ω̃}(e^{c₀} ∧ ⋯ ∧ e^{c_{p-1}}) =
(1 / q!) ∑_{b} ω^{c₀…c_{p-1}}_{b₀…b_{q-1}} e^{b₀} ∧ ⋯ ∧ e^{b_{q-1}}`. -/
theorem hodgeLowerAt_apply_basis {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (e : Basis (Fin (n + 1)) ℝ V) (c : Fin p → Fin (n + 1)) :
    hodgeLowerAt hV hTilde ΩTilde hpq (basisCovectorWedge e c) =
      ((Nat.factorial q : ℝ)⁻¹) •
        ∑ b : Fin q → Fin (n + 1),
          loweredMixedTensor hTilde ΩTilde e hpq c b • basisCovectorWedge e b := by
  ext v
  rw [hodgeLowerAt_eq_of_basis hV hTilde ΩTilde hpq e, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  have hlhs := sum_basisCovectorWedge_mul_left e c
    (topSuffixAlt ΩTilde hpq (hTilde ∘ v)) (continuousDualBasis e)
  change ((Nat.factorial p : ℝ)⁻¹) * (∑ a : Fin p → Fin (n + 1),
      basisCovectorWedge e c (e ∘ a) *
        (topSuffixAlt ΩTilde hpq (hTilde ∘ v)) (continuousDualBasis e ∘ a)) = _
  rw [hlhs, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))]
  let P : AlternatingMap ℝ (V →L[ℝ] ℝ) ℝ (Fin q) :=
    topPrefixAlt ΩTilde hpq (continuousDualBasis e ∘ c)
  let B : AlternatingMap ℝ V ℝ (Fin q) := P.compLinearMap hTilde.toLinearMap
  have hP_exp (u : Fin q → V) : B u = ∑ bHat : Fin q → Fin (n + 1),
      P (continuousDualBasis e ∘ bHat) * ∏ s : Fin q, hTilde (u s) (e (bHat s)) := by
    change P.toMultilinearMap (hTilde ∘ u) = _
    rw [multilinear_expand_vec P.toMultilinearMap (hTilde ∘ u)
      (fun s ↦ (continuousDualBasis e s : V →L[ℝ] ℝ)) (fun s b_s ↦ hTilde (u s) (e b_s))
      fun s ↦ by
        ext w; rw [Function.comp_apply, sum_apply]
        conv_lhs => rw [← e.sum_repr w, map_sum]
        refine Finset.sum_congr rfl fun b_s _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, continuousDualBasis_apply, mul_comm]]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlow (b : Fin q → Fin (n + 1)) : loweredMixedTensor hTilde ΩTilde e hpq c b = B (e ∘ b) := by
    rw [loweredMixedTensor_def, hP_exp (e ∘ b)]; rfl
  simp_rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hlow]
  rw [sum_basisCovectorWedge_mul_right e v B e, sum_alt_mul_dual_prod e B v,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))]; rfl

@[simp] theorem hodgeLowerAt_zero {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) : hodgeLowerAt hV hTilde ΩTilde hpq 0 = 0 := by
  ext v; rw [hodgeLowerAt_eq_of_basis hV hTilde ΩTilde hpq (finBasisOfFinrankEq ℝ V hV)]; simp

@[simp] theorem hodgeLowerAt_add {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeLowerAt hV hTilde ΩTilde hpq (α + β) =
      hodgeLowerAt hV hTilde ΩTilde hpq α + hodgeLowerAt hV hTilde ΩTilde hpq β := by
  ext v; simp only [hodgeLowerAt_eq_of_basis hV hTilde ΩTilde hpq (finBasisOfFinrankEq ℝ V hV),
    ContinuousAlternatingMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem hodgeLowerAt_smul {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (c : ℝ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeLowerAt hV hTilde ΩTilde hpq (c • α) = c • hodgeLowerAt hV hTilde ΩTilde hpq α := by
  ext v; simp only [hodgeLowerAt_eq_of_basis hV hTilde ΩTilde hpq (finBasisOfFinrankEq ℝ V hV),
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem hodgeLowerAt_neg {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeLowerAt hV hTilde ΩTilde hpq (-α) = -hodgeLowerAt hV hTilde ΩTilde hpq α := by
  rw [← neg_one_smul ℝ α, hodgeLowerAt_smul, neg_one_smul]

@[simp] theorem hodgeLowerAt_sub {n p q : ℕ} (hV : finrank ℝ V = n + 1)
    (hTilde : V →L[ℝ] V →L[ℝ] ℝ) (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (hpq : p + q = n + 1) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeLowerAt hV hTilde ΩTilde hpq (α - β) =
      hodgeLowerAt hV hTilde ΩTilde hpq α - hodgeLowerAt hV hTilde ΩTilde hpq β := by
  rw [sub_eq_add_neg, hodgeLowerAt_add, hodgeLowerAt_neg, sub_eq_add_neg]

/-- Pointwise Minkowski/Lorentzian cometric `g⁻¹(α, β) = α(e₀) β(e₀) - ∑_{i=1}^n α(eᵢ) β(eᵢ)`
with mostly-minus signature `(+, -, ..., -)` associated to a basis `e` (`\eqref{starMinkowski1}`,
`\eqref{fixlambdaandhij}`, `\eqref{needfulfill3}`). -/
def minkowskiCometricAt {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α : V →L[ℝ] ℝ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun β : V →L[ℝ] ℝ ↦
            ∑ a : Fin (n + 1), (if a = 0 then (1 : ℝ) else -1) • (α (e a) * β (e a))
          map_add' := fun _ _ ↦ by
            simp only [add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun _ _ ↦ by
        ext β; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          add_apply, smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext β; simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

omit [IsTopologicalAddGroup V] [T2Space V] in
@[simp] theorem minkowskiCometricAt_apply {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (α β : V →L[ℝ] ℝ) : minkowskiCometricAt e α β =
      ∑ a : Fin (n + 1), (if a = 0 then (1 : ℝ) else -1) • (α (e a) * β (e a)) := by
  rw [minkowskiCometricAt.eq_def]; rfl

theorem minkowskiCometricAt_apply_dual {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (a b : Fin (n + 1)) : minkowskiCometricAt e (continuousDualBasis e a)
      (continuousDualBasis e b) = if a = b then (if a = 0 then (1 : ℝ) else -1) else 0 := by
  rw [minkowskiCometricAt_apply]
  simp only [continuousDualBasis_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · intro c _ hca; simp [hca]
  · intro ha; exact absurd (Finset.mem_univ a) ha

omit [IsTopologicalAddGroup V] [T2Space V] in
theorem minkowskiCometricAt_symm {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) (α β : V →L[ℝ] ℝ) :
    minkowskiCometricAt e α β = minkowskiCometricAt e β α := by
  simp only [minkowskiCometricAt_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- Pointwise Lorentzian/Minkowski Hodge star operator `*` associated to a frame `e`
(`(+, -, ..., -)` signature), defined genuinely by raising indices of `frameVolumeForm e`
via `minkowskiCometricAt e` (`\eqref{starMinkowski1}`). -/
def minkowskiHodgeStarAt {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) : V [⋀^Fin q]→L[ℝ] ℝ :=
  hodgeRaiseAt ((Module.finrank_eq_card_basis e).trans (Fintype.card_fin (n + 1)))
    (minkowskiCometricAt e) (frameVolumeForm e) hpq α

theorem minkowskiHodgeStarAt_def {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) : minkowskiHodgeStarAt e hpq α =
      hodgeRaiseAt ((Module.finrank_eq_card_basis e).trans (Fintype.card_fin (n + 1)))
        (minkowskiCometricAt e) (frameVolumeForm e) hpq α := minkowskiHodgeStarAt.eq_def e hpq α

@[simp] theorem minkowskiHodgeStarAt_zero {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) : minkowskiHodgeStarAt e hpq 0 = 0 := by
  rw [minkowskiHodgeStarAt_def, hodgeRaiseAt_zero]

@[simp] theorem minkowskiHodgeStarAt_add {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (α β : V [⋀^Fin p]→L[ℝ] ℝ) : minkowskiHodgeStarAt e hpq (α + β) =
      minkowskiHodgeStarAt e hpq α + minkowskiHodgeStarAt e hpq β := by
  simp only [minkowskiHodgeStarAt_def, hodgeRaiseAt_add]

@[simp] theorem minkowskiHodgeStarAt_smul {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (c : ℝ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    minkowskiHodgeStarAt e hpq (c • α) = c • minkowskiHodgeStarAt e hpq α := by
  simp only [minkowskiHodgeStarAt_def, hodgeRaiseAt_smul]

@[simp] theorem minkowskiHodgeStarAt_neg {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    minkowskiHodgeStarAt e hpq (-α) = -minkowskiHodgeStarAt e hpq α := by
  simp only [minkowskiHodgeStarAt_def, hodgeRaiseAt_neg]

end PointwiseHodge

end Papers.arxiv_2206_09788

