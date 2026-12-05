module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Cant, "Contactomorphisms of the
   sphere without translated points", arXiv:2210.11002, https://arxiv.org/abs/2210.11002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11002.ExplicitConstruction
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Diffeomorphism.Sphere

/-!
# Focal Property of the Möbius Contactomorphism and Counterexamples to Sandon's Conjecture

This module completes the proof of Proposition 5 and Theorem 1 of Dylan Cant, *Contactomorphisms
of the sphere without
translated points*, `arXiv:2210.11002`.

## Main declarations

* `Papers.arxiv_2210_11002.fderiv_projAct_mobiusMatrix_poleP` and
  `Papers.arxiv_2210_11002.fderiv_projAct_mobiusMatrix_poleQ`: exact differentials of `φ_a` at
  `P = (-1, 0, …, 0)` and `Q = (1, 0, …, 0)` (Proposition 5).
* `Papers.arxiv_2210_11002.mapsTo_mobiusContactomorphism_ball_poleQ` and
  `Papers.arxiv_2210_11002.tendsto_mobiusContactomorphism_iterate_poleQ`: attracting ball
  invariance and basin convergence `φ_a^[k](z) → Q` for `z ≠ P`.
* `isFocalContactomorphism_mobiusContactomorphism`: Proposition 5 — for `a ∈ (0, 1)`, `φ_a` has
  the focal property for `(P, Q)`.
* `Papers.arxiv_2210_11002.exists_focalContactomorphism_of_not_onSameReebOrbit`: existence of a
  focal contactomorphism isotopic to the identity for any pair `(p, q)` not on the same Hopf
  circle.
* `Papers.arxiv_2210_11002.exists_contactomorphism_without_translatedPoints` and
  `Papers.arxiv_2210_11002.exists_realSphere_contactomorphism_without_translatedPoints`:
  Theorem 1 — for every `n > 1`, there exists a
  contactomorphism of `(S^{2n-1}, α_{\mathrm{std}})`, smoothly isotopic to the identity through
  contactomorphisms, with no translated points.
* `Papers.arxiv_2210_11002.not_sandonConjecture`: negation of `SandonConjecture`.

## Source correspondence

* Section 4, Proposition 5: `fderiv_projAct_mobiusMatrix_poleP`,
  `fderiv_projAct_mobiusMatrix_poleQ`, `mapsTo_mobiusContactomorphism_ball_poleQ`,
  `tendsto_mobiusContactomorphism_iterate_poleQ`,
  `isFocalContactomorphism_mobiusContactomorphism`.
* Section 4 & Section 1, Theorem 1:
  `exists_focalContactomorphism_of_not_onSameReebOrbit`,
  `exists_contactomorphism_without_translatedPoints`,
  `exists_realSphere_contactomorphism_without_translatedPoints`,
  `not_sandonConjecture`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Papers.arxiv_2210_11002 unitInterval

namespace Papers.arxiv_2210_11002

section FocalVerification

/-- Fréchet derivative formula for `A.projAct` at `z ∈ S^{2n-1}`. -/
private theorem fderiv_projAct_apply {n : ℕ} (A : UnitaryIndef n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ A.projAct z v =
      (-((A.toLinearEquiv (UnitaryIndef.liftVec z)).1 ^ 2)⁻¹ *
        (A.toLinearEquiv (0, v)).1) •
        (A.toLinearEquiv (UnitaryIndef.liftVec z)).2 +
      ((A.toLinearEquiv (UnitaryIndef.liftVec z)).1)⁻¹ •
        (A.toLinearEquiv (0, v)).2 := by
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] IndefSpace n :=
    { toFun := fun w ↦ (0, w)
      map_add' := fun w₁ w₂ ↦ by ext <;> simp
      map_smul' := fun c w ↦ by ext <;> simp }
  let Lc : EuclideanSpace ℂ (Fin n) →L[ℝ] IndefSpace n :=
    (L.restrictScalars ℝ).toContinuousLinearMap
  let Ac : IndefSpace n →L[ℝ] IndefSpace n :=
    (A.toLinearEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  let u := A.toLinearEquiv (UnitaryIndef.liftVec z)
  let w := A.toLinearEquiv (0, v)
  have hu1 : u.1 ≠ 0 := A.apply_liftVec_fst_ne_zero hz
  have hlift_hd : HasFDerivAt (fun x ↦ A.toLinearEquiv (UnitaryIndef.liftVec x)) (Ac ∘SL Lc) z := by
    have heq : (fun x ↦ A.toLinearEquiv (UnitaryIndef.liftVec x)) =
        fun x ↦ Ac (1, 0) + (Ac ∘SL Lc) x := by
      funext x
      have h1 : UnitaryIndef.liftVec x = (1, 0) + L x := by
        ext <;> simp [UnitaryIndef.liftVec_def, L]
      change A.toLinearEquiv (UnitaryIndef.liftVec x) =
        A.toLinearEquiv (1, 0) + A.toLinearEquiv (L x)
      rw [h1, map_add]
    rw [heq]
    have hsum := (hasFDerivAt_const (Ac (1, 0)) z).add (Ac ∘SL Lc).hasFDerivAt
    rw [zero_add] at hsum
    exact hsum
  have hfst_hd : HasFDerivAt (fun x ↦ (A.toLinearEquiv (UnitaryIndef.liftVec x)).1)
      ((ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))) ∘SL (Ac ∘SL Lc)) z :=
    (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))).hasFDerivAt.comp z hlift_hd
  have hsnd_hd : HasFDerivAt (fun x ↦ (A.toLinearEquiv (UnitaryIndef.liftVec x)).2)
      ((ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℂ (Fin n))) ∘SL (Ac ∘SL Lc)) z :=
    (ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℂ (Fin n))).hasFDerivAt.comp z hlift_hd
  have hinv0 : HasFDerivAt Inv.inv
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(u.1 ^ 2)⁻¹)).restrictScalars ℝ)
      ((A.toLinearEquiv (UnitaryIndef.liftVec z)).1) :=
    (hasFDerivAt_inv hu1).restrictScalars ℝ
  have hinv_hd : HasFDerivAt (fun x ↦ (A.toLinearEquiv (UnitaryIndef.liftVec x)).1⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(u.1 ^ 2)⁻¹)).restrictScalars ℝ) ∘SL
        ((ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℂ (Fin n))) ∘SL (Ac ∘SL Lc))) z :=
    hinv0.comp z hfst_hd
  have hproj_hd := hinv_hd.smul hsnd_hd
  have heq_proj : A.projAct =
      (fun x ↦ (A.toLinearEquiv (UnitaryIndef.liftVec x)).1⁻¹) •
        (fun x ↦ (A.toLinearEquiv (UnitaryIndef.liftVec x)).2) := rfl
  rw [heq_proj, hproj_hd.fderiv]
  simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, Pi.smul_apply]
  change u.1⁻¹ • w.2 + (w.1 * -(u.1 ^ 2)⁻¹) • u.2 = (-(u.1 ^ 2)⁻¹ * w.1) • u.2 + u.1⁻¹ • w.2
  rw [add_comm, mul_comm w.1]

/-- Ambient differential of `φ_a` at `P = (-1, 0, …, 0)`:
`d(ψ_{M_a})_P(v) = a⁻² v_1 e_1 + a⁻¹ (v - v_1 e_1)`. -/
theorem fderiv_projAct_mobiusMatrix_poleP (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a)
    (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (mobiusMatrix n a ha).projAct
        (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)) v =
      ((a⁻¹ ^ 2 : ℝ) : ℂ) •
        (v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ •
          EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ (1 : ℂ)) +
      ((a⁻¹ : ℝ) : ℂ) •
        (v - v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ •
          EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ (1 : ℂ)) := by
  have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [fderiv_projAct_apply (mobiusMatrix n a ha)
    (norm_eq_of_mem_sphere (UnitaryIndef.poleP n)) v]
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  have hr1 : ((1 + a ^ 2) / (2 * a)) * 1 + ((1 - a ^ 2) / (2 * a)) * (-1) = a := by
    field_simp [ha.ne']
    ring
  have hr2 : ((1 - a ^ 2) / (2 * a)) * 1 + ((1 + a ^ 2) / (2 * a)) * (-1) = (-a) * 1 := by
    field_simp [ha.ne']
    ring
  have hr3 : (-(a ^ 2))⁻¹ * ((1 - a ^ 2) / (2 * a)) * (-a) +
      a⁻¹ * (1 + (1 - a) ^ 2 / (2 * a)) = a⁻¹ ^ 2 := by
    field_simp [ha.ne']
    ring
  have hc3 : (-((a : ℂ) ^ 2))⁻¹ * (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (-(a : ℂ)) +
      (a : ℂ)⁻¹ * (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) = ((a⁻¹ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hr3
  have hu1 : ((mobiusMatrix n a ha).toLinearEquiv
      (UnitaryIndef.liftVec (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)))).1 = (a : ℂ) := by
    rw [mobiusMatrix_apply_fst]
    change (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
        (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)) i₀ = (a : ℂ)
    simp only [UnitaryIndef.coe_poleP, i₀, PiLp.single_apply, ↓reduceIte]
    exact_mod_cast hr1
  have hu2 : ((mobiusMatrix n a ha).toLinearEquiv
      (UnitaryIndef.liftVec (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)))).2 =
      (-(a : ℂ)) • e₀ := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      rw [mobiusMatrix_apply_snd_zero]
      change (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
          (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) *
            (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)) i₀ =
        (-(a : ℂ)) * e₀ i₀
      simp only [e₀, UnitaryIndef.coe_poleP, i₀, PiLp.single_apply, ↓reduceIte]
      exact_mod_cast hr2
    · rw [mobiusMatrix_apply_snd_ne _ _ _ _ hj]
      simp [e₀, UnitaryIndef.coe_poleP, UnitaryIndef.liftVec_def, i₀, hj]
  have hw1 : ((mobiusMatrix n a ha).toLinearEquiv (0, v)).1 =
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * v i₀ := by
    rw [mobiusMatrix_apply_fst]
    simp only [mul_zero, zero_add]
    rfl
  have hw2 : ((mobiusMatrix n a ha).toLinearEquiv (0, v)).2 =
      v + ((((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ) * v i₀) • e₀ := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      rw [mobiusMatrix_apply_snd_zero]
      dsimp only [i₀, e₀]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, mul_zero, zero_add]
      push_cast
      field_simp [ha_c]
      ring
    · rw [mobiusMatrix_apply_snd_ne _ _ _ _ hj]
      simp [e₀, i₀, hj]
  rw [hu1, hu2, hw1, hw2]
  ext j
  by_cases hj : j = i₀
  · subst hj
    dsimp only [e₀, i₀]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, sub_self, mul_zero, add_zero]
    rw [← hc3]
    ring
  · dsimp only [e₀, i₀] at hj ⊢
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      hj, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    push_cast
    ring

/-- Ambient differential of `φ_a` at `Q = (1, 0, …, 0)`:
`d(ψ_{M_a})_Q(v) = a² v_1 e_1 + a (v - v_1 e_1)`. -/
theorem fderiv_projAct_mobiusMatrix_poleQ (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a)
    (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (mobiusMatrix n a ha).projAct
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)) v =
      ((a ^ 2 : ℝ) : ℂ) •
        (v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ •
          EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ (1 : ℂ)) +
      ((a : ℝ) : ℂ) •
        (v - v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ •
          EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ (1 : ℂ)) := by
  have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [fderiv_projAct_apply (mobiusMatrix n a ha)
    (norm_eq_of_mem_sphere (UnitaryIndef.poleQ n)) v]
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  have hr1 : ((1 + a ^ 2) / (2 * a)) * 1 + ((1 - a ^ 2) / (2 * a)) * 1 = a⁻¹ := by
    field_simp [ha.ne']
    ring
  have hr2 : ((1 - a ^ 2) / (2 * a)) * 1 + ((1 + a ^ 2) / (2 * a)) * 1 = a⁻¹ * 1 := by
    field_simp [ha.ne']
    ring
  have hr3 : (-(a⁻¹ ^ 2))⁻¹ * ((1 - a ^ 2) / (2 * a)) * a⁻¹ +
      (a⁻¹)⁻¹ * (1 + (1 - a) ^ 2 / (2 * a)) = a ^ 2 := by
    field_simp [ha.ne']
    ring
  have hc3 : (-((a : ℂ)⁻¹ ^ 2))⁻¹ * (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (a : ℂ)⁻¹ +
      ((a : ℂ)⁻¹)⁻¹ * (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) = ((a ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hr3
  have hu1 : ((mobiusMatrix n a ha).toLinearEquiv
      (UnitaryIndef.liftVec (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)))).1 = (a⁻¹ : ℂ) := by
    rw [mobiusMatrix_apply_fst]
    change (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)) i₀ = (a⁻¹ : ℂ)
    simp only [UnitaryIndef.coe_poleQ, i₀, PiLp.single_apply, ↓reduceIte]
    exact_mod_cast hr1
  have hu2 : ((mobiusMatrix n a ha).toLinearEquiv
      (UnitaryIndef.liftVec (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)))).2 =
      (a⁻¹ : ℂ) • e₀ := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      rw [mobiusMatrix_apply_snd_zero]
      change (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
          (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) *
            (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)) i₀ =
        (a⁻¹ : ℂ) * e₀ i₀
      simp only [e₀, UnitaryIndef.coe_poleQ, i₀, PiLp.single_apply, ↓reduceIte]
      exact_mod_cast hr2
    · rw [mobiusMatrix_apply_snd_ne _ _ _ _ hj]
      simp [e₀, UnitaryIndef.coe_poleQ, UnitaryIndef.liftVec_def, i₀, hj]
  have hw1 : ((mobiusMatrix n a ha).toLinearEquiv (0, v)).1 =
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * v i₀ := by
    rw [mobiusMatrix_apply_fst]
    simp only [mul_zero, zero_add]
    rfl
  have hw2 : ((mobiusMatrix n a ha).toLinearEquiv (0, v)).2 =
      v + ((((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ) * v i₀) • e₀ := by
    ext j
    by_cases hj : j = i₀
    · subst hj
      rw [mobiusMatrix_apply_snd_zero]
      dsimp only [i₀, e₀]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, mul_zero, zero_add]
      push_cast
      field_simp [ha_c]
      ring
    · rw [mobiusMatrix_apply_snd_ne _ _ _ _ hj]
      simp [e₀, i₀, hj]
  rw [hu1, hu2, hw1, hw2]
  ext j
  by_cases hj : j = i₀
  · subst hj
    dsimp only [e₀, i₀]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one, sub_self, mul_zero, add_zero]
    rw [← hc3]
    ring
  · dsimp only [e₀, i₀] at hj ⊢
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
      hj, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    simp

/-- Squared distance to `Q = (1, 0, …, 0)` on `S^{2n-1}` equals `2(1 - Re(z_1))`. -/
private theorem norm_sub_poleQ_sq (n : ℕ) [Fact (1 ≤ n)] (z : StdSphere n) :
    ‖(z : EuclideanSpace ℂ (Fin n)) - (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
      2 * (1 - ((z : EuclideanSpace ℂ (Fin n))
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩).re) := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  have hsum : ∑ j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere z, one_pow]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2) (Finset.mem_univ i₀)
  rw [EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0_term : ‖((z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))) i₀‖ ^ 2 =
      ‖(z : EuclideanSpace ℂ (Fin n)) i₀‖ ^ 2 -
        2 * ((z : EuclideanSpace ℂ (Fin n)) i₀).re + 1 := by
    simp only [UnitaryIndef.coe_poleQ, i₀, PiLp.sub_apply, PiLp.single_apply, ↓reduceIte,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im]
    ring
  have hrest : ∑ j ∈ Finset.univ.erase i₀,
      ‖((z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))) j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase i₀, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne := (Finset.mem_erase.mp hj).1
    simp [UnitaryIndef.coe_poleQ, i₀, hne]
  rw [h0_term, hrest]
  linarith

/-- Explicit bound on `‖φ_a(z) - Q‖²` on `S^{2n-1}` for `0 < a ≤ 1`. -/
private theorem norm_mobius_sub_poleQ_sq_le (n : ℕ) [Fact (1 ≤ n)] {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (z : StdSphere n) :
    ‖(mobiusContactomorphism n a ha0 z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2 ≤
      (4 * a ^ 2 / Complex.normSq (((1 - a ^ 2 : ℝ) : ℂ) *
          (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ +
        ((1 + a ^ 2 : ℝ) : ℂ))) *
      ‖(z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2 := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let D : ℂ := (((1 - a ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) i₀ +
    ((1 + a ^ 2 : ℝ) : ℂ))
  have hden : D ≠ 0 := mobiusDenom_ne_zero n ha0 z
  have hD_normSq_pos : 0 < Complex.normSq D := Complex.normSq_pos.mpr hden
  have hsum : ∑ j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere z, one_pow]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2) (Finset.mem_univ i₀)
  rw [EuclideanSpace.norm_sq_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0_diff : ((mobiusContactomorphism n a ha0 z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))) i₀ =
      ((2 * a ^ 2 : ℝ) : ℂ) * ((z : EuclideanSpace ℂ (Fin n)) i₀ - 1) / D := by
    have hz0 := mobiusContactomorphism_apply_zero n a ha0 z
    have hq0 : (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)) i₀ = 1 := by
      simp [UnitaryIndef.coe_poleQ, i₀]
    rw [PiLp.sub_apply, hq0, hz0]
    change (((1 + a ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) i₀ +
        ((1 - a ^ 2 : ℝ) : ℂ)) / D - 1 = _
    rw [div_sub_one hden, div_eq_div_iff hden hden]
    dsimp only [D]
    push_cast
    ring
  have h0_norm : ‖((mobiusContactomorphism n a ha0 z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))) i₀‖ ^ 2 =
      4 * a ^ 4 * ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 / Complex.normSq D := by
    rw [h0_diff, norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.normSq_eq_norm_sq]
    ring
  have hrest : ∑ j ∈ Finset.univ.erase i₀,
      ‖((mobiusContactomorphism n a ha0 z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))) j‖ ^ 2 =
      (4 * a ^ 2 / Complex.normSq D) *
        ∑ j ∈ Finset.univ.erase i₀, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ :=
      (Finset.mem_erase.mp hj).1
    have hqj : (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)) j = 0 := by
      simp [UnitaryIndef.coe_poleQ, hne]
    rw [PiLp.sub_apply, hqj, sub_zero, mobiusContactomorphism_apply_ne _ _ _ _ hne]
    change ‖((2 * a : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) j / D‖ ^ 2 = _
    rw [norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.normSq_eq_norm_sq]
    ring
  have hQ_eq : ‖(z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2 =
      ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase i₀, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 := by
    rw [norm_sub_poleQ_sq]
    have h1 : ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 =
        ‖(z : EuclideanSpace ℂ (Fin n)) i₀‖ ^ 2 -
          2 * ((z : EuclideanSpace ℂ (Fin n)) i₀).re + 1 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    linarith
  rw [h0_norm, hrest, hQ_eq]
  have ha4_le : a ^ 4 ≤ a ^ 2 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  have hnum_le : 4 * a ^ 4 * ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 ≤
      4 * a ^ 2 * ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖]
  have hdiv_le : 4 * a ^ 4 * ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 / Complex.normSq D ≤
      4 * a ^ 2 * ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 / Complex.normSq D :=
    div_le_div_of_nonneg_right hnum_le hD_normSq_pos.le
  linarith [show 4 * a ^ 2 * ‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 / Complex.normSq D +
      4 * a ^ 2 / Complex.normSq D *
        ∑ j ∈ Finset.univ.erase i₀, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 =
      4 * a ^ 2 / Complex.normSq D *
        (‖(z : EuclideanSpace ℂ (Fin n)) i₀ - 1‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase i₀, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2) by ring]

/-- Every open ball `B(Q, r)` with `0 < r ≤ 1` is mapped into itself by `φ_a` (`0 < a < 1`). -/
theorem mapsTo_mobiusContactomorphism_ball_poleQ (n : ℕ) [Fact (1 ≤ n)]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    MapsTo (mobiusContactomorphism n a ha0)
      (Metric.ball (UnitaryIndef.poleQ n) r) (Metric.ball (UnitaryIndef.poleQ n) r) := by
  intro z hz
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hz ⊢
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  have hnorm_sq_lt : ‖(z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg ((z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)))]
  have hre_gt : (1 / 2 : ℝ) < ((z : EuclideanSpace ℂ (Fin n)) i₀).re := by
    have hq := norm_sub_poleQ_sq n z
    linarith
  let D : ℂ := (((1 - a ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) i₀ +
    ((1 + a ^ 2 : ℝ) : ℂ))
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have hD_re : (3 + a ^ 2) / 2 < D.re := by
    have hre : D.re = (1 - a ^ 2) * ((z : EuclideanSpace ℂ (Fin n)) i₀).re + (1 + a ^ 2) := by
      dsimp only [D]
      rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re]
      ring
    nlinarith
  have h2a_lt : 2 * a < (3 + a ^ 2) / 2 := by nlinarith [sq_nonneg (a - 1)]
  have hD_normSq_gt : 4 * a ^ 2 < Complex.normSq D := by
    have hre_sq : D.re ^ 2 ≤ Complex.normSq D := by
      rw [sq]
      exact Complex.re_sq_le_normSq D
    nlinarith [mul_pos two_pos ha0]
  have hfac_le : 4 * a ^ 2 / Complex.normSq D ≤ 1 := by
    rw [div_le_one (by linarith [sq_nonneg a])]
    exact hD_normSq_gt.le
  have hsq_le := norm_mobius_sub_poleQ_sq_le n ha0 ha1.le z
  have hdist_le : ‖(mobiusContactomorphism n a ha0 z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ≤
      ‖(z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ := by
    nlinarith [norm_nonneg ((mobiusContactomorphism n a ha0 z : EuclideanSpace ℂ (Fin n)) -
      (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))),
      norm_nonneg ((z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))),
      sq_nonneg ‖(z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖]
  exact hdist_le.trans_lt hz

/-- For every `z ≠ P` on `S^{2n-1}` and `a ∈ (0, 1)`, `φ_a^[k](z) → Q` as `k → ∞`. -/
theorem tendsto_mobiusContactomorphism_iterate_poleQ (n : ℕ) [Fact (1 ≤ n)]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {z : StdSphere n} (hzP : z ≠ UnitaryIndef.poleP n) :
    Tendsto (fun k : ℕ ↦ (mobiusContactomorphism n a ha0)^[k] z)
      atTop (𝓝 (UnitaryIndef.poleQ n)) := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  have hz_ne_neg1 : (z : EuclideanSpace ℂ (Fin n)) i₀ + 1 ≠ 0 := by
    intro h0
    apply hzP
    have hz0 : (z : EuclideanSpace ℂ (Fin n)) i₀ = -1 := add_eq_zero_iff_eq_neg.mp h0
    have hsum : ∑ j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere z, one_pow]
    ext j
    by_cases hj : j = i₀
    · subst hj
      simp [UnitaryIndef.coe_poleP, i₀, hz0]
    · have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin n ↦ ‖(z : EuclideanSpace ℂ (Fin n)) k‖ ^ 2) (Finset.mem_univ i₀)
      rw [hz0, norm_neg, norm_one, one_pow] at hsplit
      have hrest_zero : ∑ k ∈ Finset.univ.erase i₀,
          ‖(z : EuclideanSpace ℂ (Fin n)) k‖ ^ 2 = 0 := by linarith
      have hj_zero : ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest_zero j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      have hzj : (z : EuclideanSpace ℂ (Fin n)) j = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hj_zero)
      simp [UnitaryIndef.coe_poleP, i₀, hj, hzj]
  have hlim_pow : Tendsto (fun k : ℕ ↦ a ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1
  let D_fun : ℕ → ℂ := fun k ↦
    (((1 - (a ^ k) ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) i₀ +
      ((1 + (a ^ k) ^ 2 : ℝ) : ℂ))
  have hD_lim : Tendsto D_fun atTop (𝓝 ((z : EuclideanSpace ℂ (Fin n)) i₀ + 1)) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((1 - (a ^ k) ^ 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h1r : Tendsto (fun k : ℕ ↦ 1 - (a ^ k) ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hlim_pow.pow 2)
      exact (Complex.ofRealCLM.continuous.continuousAt.tendsto.comp h1r :
        Tendsto (fun k : ℕ ↦ ((1 - (a ^ k) ^ 2 : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)))
    have h2 : Tendsto (fun k : ℕ ↦ ((1 + (a ^ k) ^ 2 : ℝ) : ℂ)) atTop (𝓝 1) := by
      have h2r : Tendsto (fun k : ℕ ↦ 1 + (a ^ k) ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (hlim_pow.pow 2)
      exact (Complex.ofRealCLM.continuous.continuousAt.tendsto.comp h2r :
        Tendsto (fun k : ℕ ↦ ((1 + (a ^ k) ^ 2 : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)))
    simpa [D_fun] using (h1.mul tendsto_const_nhds).add h2
  have hnormSq_lim : Tendsto (fun k : ℕ ↦ Complex.normSq (D_fun k)) atTop
      (𝓝 (Complex.normSq ((z : EuclideanSpace ℂ (Fin n)) i₀ + 1))) :=
    Complex.continuous_normSq.continuousAt.tendsto.comp hD_lim
  have hnormSq_ne : Complex.normSq ((z : EuclideanSpace ℂ (Fin n)) i₀ + 1) ≠ 0 :=
    (Complex.normSq_pos.mpr hz_ne_neg1).ne'
  have hratio_lim : Tendsto
      (fun k : ℕ ↦ (4 * (a ^ k) ^ 2 / Complex.normSq (D_fun k)) *
        ‖(z : EuclideanSpace ℂ (Fin n)) -
          (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2)
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun k : ℕ ↦ 4 * (a ^ k) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hlim_pow.pow 2)
    simpa using (hnum.div hnormSq_lim hnormSq_ne).mul tendsto_const_nhds
  have hsq_lim : Tendsto
      (fun k : ℕ ↦ ‖((mobiusContactomorphism n a ha0)^[k] z : EuclideanSpace ℂ (Fin n)) -
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n))‖ ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hratio_lim
      (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    rw [mobiusContactomorphism_iterate]
    exact norm_mobius_sub_poleQ_sq_le n (pow_pos ha0 k) (pow_le_one₀ ha0.le ha1.le) z
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- For `a ∈ (0, 1)`, the explicit Möbius contactomorphism `φ_a` of `(S^{2n-1}, α_{\mathrm{std}})`
satisfies the focal property for `(P, Q) = ((-1, 0, …, 0), (1, 0, …, 0))`. -/
theorem isFocalContactomorphism_mobiusContactomorphism (n : ℕ) [Fact (1 ≤ n)]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsFocalContactomorphism (isContactForm_stdSphereContactForm n)
      (preservesCoorientation_mobiusContactomorphism n a ha0)
      (UnitaryIndef.poleP n) (UnitaryIndef.poleQ n) where
  fix_source := mobiusContactomorphism_poleP n a ha0
  fix_target := mobiusContactomorphism_poleQ n a ha0
  scalingFactor_source_pos := scalingFactor_mobiusContactomorphism_poleP n ha0 ha1
  scalingFactor_target_neg := scalingFactor_mobiusContactomorphism_poleQ n ha0 ha1
  attracting_target V hV := by
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hV
    refine ⟨Metric.ball (UnitaryIndef.poleQ n) (min ε 1),
      Metric.ball_mem_nhds _ (lt_min hε zero_lt_one),
      (Metric.ball_subset_ball (min_le_left ε 1)).trans hball,
      mapsTo_mobiusContactomorphism_ball_poleQ n ha0 ha1 (lt_min hε zero_lt_one)
        (min_le_right ε 1)⟩
  tendsto_target z hzP := tendsto_mobiusContactomorphism_iterate_poleQ n ha0 ha1 hzP

end FocalVerification

section MainTheorem

/-- For any two points `p, q ∈ S^{2n-1}` such that `q` does not lie on the Reeb flow line through
`p`, there exists a contactomorphism `φ` of `(S^{2n-1}, α_{\mathrm{std}})`, smoothly isotopic to
the identity through contactomorphisms, having the focal property for `(p, q)`. -/
theorem exists_focalContactomorphism_of_not_onSameReebOrbit (n : ℕ) [Fact (1 ≤ n)]
    {p q : StdSphere n} (hpq : ∀ t : ℝ, stdSphereReebFlow n t p ≠ q) :
    ∃ (φ : StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n)
      (hφ : φ.PreservesCoorientation (stdSphereContactForm n) (stdSphereContactForm n))
      (Φ : TauCeti.Diffeotopy (𝓡 (2 * n - 1)) ∞ (StdSphere n)),
      Φ.final = φ ∧
      (∀ t : I, (Φ.timeSlice t).PreservesCoorientation
        (stdSphereContactForm n) (stdSphereContactForm n)) ∧
      IsFocalContactomorphism (isContactForm_stdSphereContactForm n) hφ p q := by
  have hpq_ne : p ≠ q := fun hpq_eq ↦ by
    have h0 := hpq 0
    subst hpq_eq
    have hfix0 : stdSphereReebFlow n 0 p = p := stdSphereReebFlow_zero n p
    exact h0 hfix0
  obtain ⟨A, hAP, hAQ⟩ := UnitaryIndef.exists_unitaryIndef_map_poles n hpq_ne
  let g : StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n := A.toSphereDiffeomorph n
  have hg : g.PreservesCoorientation (stdSphereContactForm n) (stdSphereContactForm n) :=
    A.preservesCoorientation n
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  let φ₀ := mobiusContactomorphism n (1 / 2) ha0
  have hφ₀ := preservesCoorientation_mobiusContactomorphism n (1 / 2) ha0
  let Φ₀ := mobiusDiffeotopy n (1 / 2) ha0
  let φ := (g.symm.trans φ₀).trans g
  have hφ : φ.PreservesCoorientation (stdSphereContactForm n) (stdSphereContactForm n) :=
    ((Diffeomorph.PreservesCoorientation.symm hg).trans hφ₀).trans hg
  refine ⟨φ, hφ, Φ₀.transDiffeomorph g, ?_, ?_, ?_⟩
  · exact (TauCeti.Diffeotopy.final_transDiffeomorph Φ₀ g).trans (by
      rw [mobiusDiffeotopy_final])
  · intro t
    have hslice : (Φ₀.transDiffeomorph g).timeSlice t =
        (g.symm.trans (Φ₀.timeSlice t)).trans g := by
      apply _root_.Diffeomorph.ext
      intro z
      rw [TauCeti.Diffeotopy.timeSlice_apply, TauCeti.Diffeotopy.transDiffeomorph_apply,
        Diffeomorph.coe_trans, Diffeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
        TauCeti.Diffeotopy.timeSlice_apply]
    rw [hslice]
    exact ((Diffeomorph.PreservesCoorientation.symm hg).trans
      (preservesCoorientation_mobiusDiffeotopy_timeSlice n (1 / 2) ha0 t)).trans hg
  · rw [← hAP, ← hAQ]
    exact (isFocalContactomorphism_mobiusContactomorphism n ha0 ha1).conj hg

/-- Helper folding `k` copies of a diffeotopy `Φ₀` into a diffeotopy with final map `φ₀ ^ k`. -/
private def iterateDiffeotopy {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (Φ₀ : TauCeti.Diffeotopy J ∞ M) : ℕ → TauCeti.Diffeotopy J ∞ M
  | 0 => TauCeti.Diffeotopy.refl J ∞ M
  | m + 1 => (iterateDiffeotopy Φ₀ m).trans Φ₀

private theorem iterateDiffeotopy_final {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (Φ₀ : TauCeti.Diffeotopy J ∞ M) (k : ℕ) :
    (iterateDiffeotopy Φ₀ k).final = Φ₀.final ^ k := by
  induction k with
  | zero =>
    simp only [iterateDiffeotopy, TauCeti.Diffeotopy.final_refl, pow_zero, Diffeomorph.one_def]
  | succ m ihm =>
    simp only [iterateDiffeotopy, TauCeti.Diffeotopy.final_trans, ihm, pow_succ',
      Diffeomorph.mul_def]

private theorem iterateDiffeotopy_preservesCoorientation {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {α : TauCeti.SmoothForm J M ℝ 1}
    (Φ₀ : TauCeti.Diffeotopy J ∞ M)
    (hΦ₀ : ∀ t : I, (Φ₀.timeSlice t).PreservesCoorientation α α)
    (k : ℕ) (t : I) :
    ((iterateDiffeotopy Φ₀ k).timeSlice t).PreservesCoorientation α α := by
  induction k with
  | zero =>
    simp only [iterateDiffeotopy, TauCeti.Diffeotopy.timeSlice_refl]
    exact Diffeomorph.preservesCoorientation_refl α
  | succ m ihm =>
    simp only [iterateDiffeotopy, TauCeti.Diffeotopy.timeSlice_trans]
    exact ihm.trans (hΦ₀ t)

/-- For every `n > 1`, there exists a coorientation-preserving contactomorphism `φ` of the
complex unit sphere `(S^{2n-1}, α_{\mathrm{std}})`, smoothly isotopic to the identity through
contactomorphisms, which has no translated points. -/
theorem exists_contactomorphism_without_translatedPoints (n : ℕ) [Fact (1 ≤ n)] (hn : 1 < n) :
    ∃ (φ : StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n)
      (hφ : φ.PreservesCoorientation (stdSphereContactForm n) (stdSphereContactForm n))
      (Φ : TauCeti.Diffeotopy (𝓡 (2 * n - 1)) ∞ (StdSphere n)),
      Φ.final = φ ∧
      (∀ t : I, (Φ.timeSlice t).PreservesCoorientation
        (stdSphereContactForm n) (stdSphereContactForm n)) ∧
      ∀ z : StdSphere n, ¬ IsTranslatedPoint (isContactForm_stdSphereContactForm n) hφ z := by
  let i₁ : Fin n := ⟨1, hn⟩
  let p : StdSphere n := UnitaryIndef.poleP n
  let q : StdSphere n := ⟨EuclideanSpace.single i₁ 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  have hpq : ∀ t : ℝ, stdSphereReebFlow n t p ≠ q := by
    intro t ht
    have h1 := congrArg (fun w : StdSphere n ↦ (w : EuclideanSpace ℂ (Fin n)) i₁) ht
    simp only [coe_stdSphereReebFlow, PiLp.smul_apply, smul_eq_mul, p, q, UnitaryIndef.coe_poleP,
      PiLp.single_apply, i₁, Fin.mk.injEq, one_ne_zero, ↓reduceIte, mul_zero] at h1
    exact zero_ne_one h1
  obtain ⟨φ₀, hφ₀, Φ₀, hΦ₀_final, hΦ₀_contact, hfoc⟩ :=
    exists_focalContactomorphism_of_not_onSameReebOrbit n hpq
  have hev := hfoc.eventually_no_isTranslatedPoint_stdSphere n hpq
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  let k : ℕ := max K 1
  have hk_ge : K ≤ k := le_max_left K 1
  let φ : StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n := φ₀ ^ k
  have hφ : φ.PreservesCoorientation (stdSphereContactForm n) (stdSphereContactForm n) :=
    preservesCoorientation_pow hφ₀ k
  let Φ : TauCeti.Diffeotopy (𝓡 (2 * n - 1)) ∞ (StdSphere n) := iterateDiffeotopy Φ₀ k
  refine ⟨φ, hφ, Φ, ?_, iterateDiffeotopy_preservesCoorientation Φ₀ hΦ₀_contact k, hK k hk_ge⟩
  rw [iterateDiffeotopy_final, hΦ₀_final]

/-- Real dimension instance equipping `S^{2n-1} ⊂ ℝ^{2n}` with its `𝓡 (2 * n - 1)` manifold
structure. -/
scoped instance instFactFinrankReal (n : ℕ) [Fact (1 ≤ n)] :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = (2 * n - 1) + 1) :=
  ⟨by
    rw [finrank_euclideanSpace_fin]
    have hn : 1 ≤ n := Fact.out
    omega⟩

private theorem reebVectorField_mpullback_sphere (n : ℕ) [Fact (1 ≤ n)]
    (e : StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)
    (α : TauCeti.SmoothForm (𝓡 (2 * n - 1)) (StdSphere n) ℝ 1) (hα : α.IsContactForm)
    (w : StdSphere n) :
    mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e w (α.reebVectorField w) =
      (TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff α).reebVectorField (e w) := by
  have hpull := hα.mfderiv_reebVectorField_mpullback (⇑e.symm) e.symm.contMDiff
    (fun x ↦ (e.symm.isInvertible_mfderiv (x := x) (by simp)).bijective) (e w)
  have hcomp :
      (mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e (e.symm (e w))).comp
        (mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e.symm (e w)) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 (2 * n - 1)) (e w)) := by
    rw [← mfderiv_comp (e w) (e.contMDiff.mdifferentiable (by simp) _)
      (e.symm.contMDiff.mdifferentiable (by simp) _)]
    have hid : (⇑e ∘ ⇑e.symm :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) = id :=
      funext fun y ↦ e.apply_symm_apply y
    rw [hid, mfderiv_id]
  have hleft :
      mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e w
          (mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e.symm (e w)
            ((TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff α).reebVectorField (e w))) =
        (TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff α).reebVectorField (e w) := by
    have h1 := DFunLike.congr_fun hcomp
      ((TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff α).reebVectorField (e w))
    rw [e.symm_apply_apply] at h1
    exact h1
  have h2 :
      α.reebVectorField w =
        mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e.symm (e w)
          ((TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff α).reebVectorField (e w)) := by
    rw [e.symm_apply_apply] at hpull
    exact hpull.symm
  rw [← hleft]
  exact congrArg (mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e w) h2

/-- For every `n > 1`, transporting via `TauCeti.complexEuclideanRealLinearIsometryEquiv n` yields
a contactomorphism of the real Euclidean sphere `S^{2n-1} ⊂ ℝ^{2n}` (for the standard contact form
pushed forward from `ℂ^n`), smoothly isotopic to the identity through contactomorphisms, with no
translated points. -/
theorem exists_realSphere_contactomorphism_without_translatedPoints (n : ℕ)
    [Fact (1 ≤ n)] (hn : 1 < n) :
    let e := (TauCeti.complexEuclideanRealLinearIsometryEquiv n).unitSphereDiffeomorph
      (n := 2 * n - 1) (k := 2 * n - 1) ∞
    let α_real := TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff (stdSphereContactForm n)
    ∃ (hα_real : α_real.IsContactForm)
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)
      (hφ : φ.PreservesCoorientation α_real α_real)
      (Φ : TauCeti.Diffeotopy (𝓡 (2 * n - 1)) ∞
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)),
      Φ.final = φ ∧
      (∀ t : I, (Φ.timeSlice t).PreservesCoorientation α_real α_real) ∧
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1,
        ¬ IsTranslatedPoint hα_real hφ z := by
  intro e α_real
  have hα_real : α_real.IsContactForm :=
    (e.symm.isContactForm_mpullback_iff (stdSphereContactForm n)).mpr
      (isContactForm_stdSphereContactForm n)
  obtain ⟨φ₀, hφ₀, Φ₀, hΦ₀_final, hΦ₀_contact, hno_tp⟩ :=
    exists_contactomorphism_without_translatedPoints n hn
  have h1 : e.symm.PreservesCoorientation α_real (stdSphereContactForm n) := by
    rw [Diffeomorph.preservesCoorientation_def]
    intro x
    exact ⟨1, zero_lt_one, by simp [α_real]⟩
  have h2 : e.PreservesCoorientation (stdSphereContactForm n) α_real := by
    rw [Diffeomorph.preservesCoorientation_def]
    intro x
    refine ⟨1, zero_lt_one, ?_⟩
    simp [α_real, TauCeti.SmoothForm.mpullback_mpullback_symm]
  let φ := (e.symm.trans φ₀).trans e
  have hφ : φ.PreservesCoorientation α_real α_real := (h1.trans hφ₀).trans h2
  refine ⟨hα_real, φ, hφ, Φ₀.transDiffeomorph e, ?_, ?_, fun z htp ↦ ?_⟩
  · exact (TauCeti.Diffeotopy.final_transDiffeomorph Φ₀ e).trans (by rw [hΦ₀_final])
  · intro t
    have hslice : (Φ₀.transDiffeomorph e).timeSlice t =
        (e.symm.trans (Φ₀.timeSlice t)).trans e := by
      apply _root_.Diffeomorph.ext
      intro z
      rw [TauCeti.Diffeotopy.timeSlice_apply, TauCeti.Diffeotopy.transDiffeomorph_apply,
        Diffeomorph.coe_trans, Diffeomorph.coe_trans, Function.comp_apply, Function.comp_apply,
        TauCeti.Diffeotopy.timeSlice_apply]
    rw [hslice]
    exact (h1.trans (hΦ₀_contact t)).trans h2
  · obtain ⟨hg0, horb⟩ := (isTranslatedPoint_iff hα_real hφ z).mp htp
    have hg0' : scalingFactor (isContactForm_stdSphereContactForm n) hφ₀ (e.symm z) = 0 := by
      let g₀ := scalingFactor (isContactForm_stdSphereContactForm n) hφ₀
      have hpull_eq :
          (TauCeti.SmoothForm.mpullback φ φ.contMDiff α_real).1 z =
            Real.exp (g₀ (e.symm z)) • α_real.1 z := by
        have hcomp1 :
            TauCeti.SmoothForm.mpullback φ φ.contMDiff α_real =
              TauCeti.SmoothForm.mpullback (⇑e.symm ∘ ⇑φ)
                (e.symm.contMDiff.comp φ.contMDiff) (stdSphereContactForm n) := by
          dsimp only [α_real]
          rw [TauCeti.SmoothForm.mpullback_mpullback]
        have hfn : (⇑e.symm ∘ ⇑φ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n))) 1 → StdSphere n) =
            ⇑φ₀ ∘ ⇑e.symm := by
          ext w
          simp [φ, Diffeomorph.coe_trans]
        have hcomp2 :
            TauCeti.SmoothForm.mpullback (⇑e.symm ∘ ⇑φ)
                (e.symm.contMDiff.comp φ.contMDiff) (stdSphereContactForm n) =
              TauCeti.SmoothForm.mpullback (⇑e.symm) e.symm.contMDiff
                (TauCeti.SmoothForm.mpullback (⇑φ₀) φ₀.contMDiff (stdSphereContactForm n)) := by
          rw [TauCeti.SmoothForm.mpullback_mpullback]
          simp only [hfn]
        rw [hcomp1, hcomp2]
        ext v
        rw [TauCeti.SmoothForm.mpullback_apply, scalingFactor_spec,
          ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.smul_apply, TauCeti.SmoothForm.mpullback_apply]
      have huniq := scalingFactor_eq_of_mpullback_eq hα_real hφ hpull_eq
      dsimp only [g₀] at huniq
      linarith
    obtain ⟨t, -, hflow⟩ := (onSameReebOrbit_def α_real z (φ z)).mp horb
    have hreeb_e (w : StdSphere n) :
        mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e w
            ((stdSphereContactForm n).reebVectorField w) =
          α_real.reebVectorField (e w) :=
      reebVectorField_mpullback_sphere n e (stdSphereContactForm n)
        (isContactForm_stdSphereContactForm n) w
    have hcurve : IsMIntegralCurve (fun s : ℝ ↦ e (stdSphereReebFlow n s (e.symm z)))
        α_real.reebVectorField := by
      intro s
      have h1_curve := isMIntegralCurve_stdSphereReebFlow n (e.symm z) s
      have he_diff := e.contMDiff.mdifferentiable (by simp) (stdSphereReebFlow n s (e.symm z))
      have hcomp := HasMFDerivAt.comp s he_diff.hasMFDerivAt h1_curve
      dsimp only [Function.comp_def] at hcomp
      have hmap :
          (mfderiv (𝓡 (2 * n - 1)) (𝓡 (2 * n - 1)) e (stdSphereReebFlow n s (e.symm z))).comp
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
                ((stdSphereContactForm n).reebVectorField (stdSphereReebFlow n s (e.symm z)))) =
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (α_real.reebVectorField (e (stdSphereReebFlow n s (e.symm z)))) := by
        apply ContinuousLinearMap.ext
        intro x
        simp [hreeb_e]
      exact hcomp.congr_mfderiv hmap
    have hv_real := hα_real.contMDiff_reebVectorField.of_le (m := 1) (by simp)
    have hflow_real :
        TauCeti.flowOf α_real.reebVectorField t z = e (stdSphereReebFlow n t (e.symm z)) := by
      have h0 := TauCeti.flowOf_eq_of_isMIntegralCurve hv_real hcurve t
      simpa [e.apply_symm_apply z] using h0
    have hflow0 : stdSphereReebFlow n t (e.symm z) = φ₀ (e.symm z) := by
      apply e.injective
      change e (stdSphereReebFlow n t (e.symm z)) = e (φ₀ (e.symm z))
      rw [← hflow_real, hflow]
      simp [φ, Diffeomorph.coe_trans]
    have hflow_std :
        TauCeti.flowOf (stdSphereContactForm n).reebVectorField t (e.symm z) =
          stdSphereReebFlow n t (e.symm z) :=
      flowOf_reebVectorField_stdSphereContactForm n t (e.symm z)
    refine hno_tp (e.symm z) ?_
    rw [isTranslatedPoint_iff, onSameReebOrbit_def]
    exact ⟨hg0', t, (isComplete_reebVectorField_stdSphereContactForm n).mem_flowDomain t (e.symm z),
      hflow_std.trans hflow0⟩

/-- Refutation of Sandon's conjecture: `SandonConjecture` is false, witnessed by
`(S^3, α_{\mathrm{std}})` (`n = 2`). -/
theorem not_sandonConjecture : ¬ SandonConjecture := by
  intro hSandon
  have : Fact (1 ≤ 2) := ⟨by omega⟩
  have : Nonempty (StdSphere 2) := ⟨UnitaryIndef.poleQ 2⟩
  rw [sandonConjecture_def] at hSandon
  obtain ⟨φ, hφ, Φ, hΦ_final, hΦ_contact, hno_tp⟩ :=
    exists_contactomorphism_without_translatedPoints 2 (by omega)
  obtain ⟨z, htp⟩ := hSandon 1 (StdSphere 2) (stdSphereContactForm 2)
    (isContactForm_stdSphereContactForm 2) φ hφ ⟨Φ, hΦ_final, hΦ_contact⟩
  exact hno_tp z htp

end MainTheorem

end Papers.arxiv_2210_11002
