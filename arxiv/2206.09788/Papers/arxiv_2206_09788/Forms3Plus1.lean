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

public import Papers.arxiv_2206_09788.FourHodgeFormulae

/-!
# `(1 + 3)`-Dimensional Differential Forms and 3D Spatial Hodge Star Identities

Formalization of the `(1 + 3)`-dimensional differential form constructors and 3D Euclidean
Hodge star identities of Appendix A.3 (, equations
`\eqref{adaptedcoordframe}`–`\eqref{E3hat*}`, `\eqref{adr2}`–`\eqref{dV2}`) of Fecko (2024):

1. Covector-wedge and basis-wedge identities (`wedgeCovector_constOfIsEmpty_one`,
   `oneFormOfCovector_spatial_eq_spatialBasisWedge`,
   `wedgeCovector_spatial_eq_spatialBasisWedge`).
2. `(1 + 3)`-dimensional spatial differential form constructors `vecDotDr` (`a · dr`),
   `vecDotDS` (`a · dS`), and `spatialVol3` (`dV = e¹ ∧ e² ∧ e³`), with algebraic
   properties, spatiality predicates, and frame volume decomposition `ω = e⁰ ∧ dV`
   (`frameVolumeForm_eq_wedge_spatialVol3`).
3. 3D Euclidean Hodge star identities `\eqref{E3hat*}` (`spatialHodgeStarAt_const_three`,
   `spatialHodgeStarAt_vecDotDr`, `spatialHodgeStarAt_vecDotDS`,
   `spatialHodgeStarAt_smul_spatialVol3`).
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2206_09788

section Forms3Plus1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Left covector wedge with the unit `0`-form recovers `oneFormOfCovector`. -/
theorem wedgeCovector_constOfIsEmpty_one (θ : V →L[ℝ] ℝ) :
    ContinuousAlternatingMap.wedgeCovector θ
        (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1) =
      oneFormOfCovector θ := by
  ext v
  rw [ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_one]
  simp [oneFormOfCovector_apply]

omit [FiniteDimensional ℝ V] in
/-- Expressing `f • oneFormOfCovector θ` as a covector wedge with a constant `0`-form. -/
theorem smul_oneFormOfCovector_eq_wedge_const (θ : V →L[ℝ] ℝ) (f : ℝ) :
    f • oneFormOfCovector θ =
      ContinuousAlternatingMap.wedgeCovector θ
        (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f) := by
  have hc : ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f =
      f • ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 := by
    ext v; simp
  rw [hc, ContinuousAlternatingMap.wedgeCovector_smul_right, wedgeCovector_constOfIsEmpty_one]

/-- A spatial basis `1`-covector `e^{i+1}` equals `spatialBasisWedge e ![i]`. -/
theorem oneFormOfCovector_spatial_eq_spatialBasisWedge {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (i : Fin n) :
    oneFormOfCovector (continuousDualBasis e i.succ) = spatialBasisWedge e ![i] := by
  ext v
  rw [oneFormOfCovector_apply, spatialBasisWedge_def, basisCovectorWedge_apply,
    Matrix.det_fin_one]
  rfl

/-- A wedge of two spatial basis `1`-covectors `e^{i+1} ∧ e^{j+1}` equals
`spatialBasisWedge e ![i, j]`. -/
theorem wedgeCovector_spatial_eq_spatialBasisWedge {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (i j : Fin n) :
    ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e i.succ)
        (oneFormOfCovector (continuousDualBasis e j.succ)) =
      spatialBasisWedge e ![i, j] := by
  ext v
  simp [ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_two, spatialBasisWedge_def,
    basisCovectorWedge_apply, Matrix.det_fin_two, Fin.removeNth, Fin.succAbove,
    oneFormOfCovector_apply]
  ring

/-- The spatial `1`-form `a · dr = a₀ e¹ + a₁ e² + a₂ e³` (`\eqref{adr}`, `\eqref{adr2}`). -/
def vecDotDr (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  a 0 • oneFormOfCovector (continuousDualBasis e 1) +
    a 1 • oneFormOfCovector (continuousDualBasis e 2) +
    a 2 • oneFormOfCovector (continuousDualBasis e 3)

theorem vecDotDr_def (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    vecDotDr e a =
      a 0 • oneFormOfCovector (continuousDualBasis e 1) +
        a 1 • oneFormOfCovector (continuousDualBasis e 2) +
        a 2 • oneFormOfCovector (continuousDualBasis e 3) :=
  vecDotDr.eq_def e a

/-- Expansion of `vecDotDr e a` in terms of `spatialBasisWedge e`. -/
theorem vecDotDr_eq_sum_spatialBasisWedge (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    vecDotDr e a =
      a 0 • spatialBasisWedge e ![0] + a 1 • spatialBasisWedge e ![1] +
        a 2 • spatialBasisWedge e ![2] := by
  rw [vecDotDr_def]
  simp only [← oneFormOfCovector_spatial_eq_spatialBasisWedge e]
  rfl

/-- The spatial `2`-form `a · dS = a₀ (e² ∧ e³) + a₁ (e³ ∧ e¹) + a₂ (e¹ ∧ e²)`
(`\eqref{adS}`, `\eqref{adS2}`). -/
def vecDotDS (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  a 0 • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 2)
      (oneFormOfCovector (continuousDualBasis e 3)) +
    a 1 • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 3)
      (oneFormOfCovector (continuousDualBasis e 1)) +
    a 2 • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 1)
      (oneFormOfCovector (continuousDualBasis e 2))

theorem vecDotDS_def (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    vecDotDS e a =
      a 0 • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 2)
          (oneFormOfCovector (continuousDualBasis e 3)) +
        a 1 • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 3)
          (oneFormOfCovector (continuousDualBasis e 1)) +
        a 2 • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 1)
          (oneFormOfCovector (continuousDualBasis e 2)) :=
  vecDotDS.eq_def e a

/-- Expansion of `vecDotDS e a` in terms of `spatialBasisWedge e`. -/
theorem vecDotDS_eq_sum_spatialBasisWedge (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    vecDotDS e a =
      a 0 • spatialBasisWedge e ![1, 2] + a 1 • spatialBasisWedge e ![2, 0] +
        a 2 • spatialBasisWedge e ![0, 1] := by
  rw [vecDotDS_def]
  simp only [← wedgeCovector_spatial_eq_spatialBasisWedge e]
  rfl

/-- The spatial volume `3`-form `dV = e¹ ∧ e² ∧ e³` (`\eqref{dV}`, `\eqref{dV2}`). -/
def spatialVol3 (e : Basis (Fin 4) ℝ V) : V [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 1)
    (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 2)
      (oneFormOfCovector (continuousDualBasis e 3)))

theorem spatialVol3_def (e : Basis (Fin 4) ℝ V) :
    spatialVol3 e =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 1)
        (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 2)
          (oneFormOfCovector (continuousDualBasis e 3))) :=
  spatialVol3.eq_def e

/-- `spatialVol3 e` coincides with `spatialVolumeForm e` (`e¹ ∧ e² ∧ e³`). -/
theorem spatialVol3_eq_spatialVolumeForm (e : Basis (Fin 4) ℝ V) :
    spatialVol3 e = spatialVolumeForm e := by
  ext v
  rw [spatialVol3_def, spatialVolumeForm_def, spatialBasisWedge_def,
    basisCovectorWedge_apply, Matrix.det_fin_three,
    ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, Fin.val_two,
    ContinuousAlternatingMap.wedgeCovector_apply, Fin.removeNth, Fin.succAbove,
    oneFormOfCovector_apply, Matrix.of_apply, Function.comp_apply, id_eq, smul_eq_mul]
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_mul, Fin.lt_def,
    Fin.val_castSucc]
  norm_num
  ring

@[simp] theorem vecDotDr_zero (e : Basis (Fin 4) ℝ V) : vecDotDr e 0 = 0 := by
  simp [vecDotDr_def]

@[simp] theorem vecDotDr_add (e : Basis (Fin 4) ℝ V) (a b : Fin 3 → ℝ) :
    vecDotDr e (a + b) = vecDotDr e a + vecDotDr e b := by
  simp only [vecDotDr_def, Pi.add_apply, add_smul]
  abel

@[simp] theorem vecDotDr_smul (e : Basis (Fin 4) ℝ V) (c : ℝ) (a : Fin 3 → ℝ) :
    vecDotDr e (c • a) = c • vecDotDr e a := by
  simp only [vecDotDr_def, Pi.smul_apply, smul_eq_mul, ← smul_assoc, smul_add]

@[simp] theorem vecDotDr_neg (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    vecDotDr e (-a) = -vecDotDr e a := by
  simp only [vecDotDr_def, Pi.neg_apply, neg_smul]
  abel

@[simp] theorem vecDotDr_sub (e : Basis (Fin 4) ℝ V) (a b : Fin 3 → ℝ) :
    vecDotDr e (a - b) = vecDotDr e a - vecDotDr e b := by
  rw [sub_eq_add_neg, vecDotDr_add, vecDotDr_neg, sub_eq_add_neg]

@[simp] theorem vecDotDS_zero (e : Basis (Fin 4) ℝ V) : vecDotDS e 0 = 0 := by
  simp [vecDotDS_def]

@[simp] theorem vecDotDS_add (e : Basis (Fin 4) ℝ V) (a b : Fin 3 → ℝ) :
    vecDotDS e (a + b) = vecDotDS e a + vecDotDS e b := by
  simp only [vecDotDS_def, Pi.add_apply, add_smul]
  abel

@[simp] theorem vecDotDS_smul (e : Basis (Fin 4) ℝ V) (c : ℝ) (a : Fin 3 → ℝ) :
    vecDotDS e (c • a) = c • vecDotDS e a := by
  simp only [vecDotDS_def, Pi.smul_apply, smul_eq_mul, ← smul_assoc, smul_add]

@[simp] theorem vecDotDS_neg (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    vecDotDS e (-a) = -vecDotDS e a := by
  simp only [vecDotDS_def, Pi.neg_apply, neg_smul]
  abel

@[simp] theorem vecDotDS_sub (e : Basis (Fin 4) ℝ V) (a b : Fin 3 → ℝ) :
    vecDotDS e (a - b) = vecDotDS e a - vecDotDS e b := by
  rw [sub_eq_add_neg, vecDotDS_add, vecDotDS_neg, sub_eq_add_neg]

/-- `vecDotDr e a` is spatial relative to `e`. -/
theorem isSpatialForm_vecDotDr (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    IsSpatialForm e (vecDotDr e a) := by
  rw [vecDotDr_eq_sum_spatialBasisWedge]
  exact isSpatialForm_add e
    (isSpatialForm_add e
      (isSpatialForm_smul e (a 0) (isSpatialForm_spatialBasisWedge e ![0]))
      (isSpatialForm_smul e (a 1) (isSpatialForm_spatialBasisWedge e ![1])))
    (isSpatialForm_smul e (a 2) (isSpatialForm_spatialBasisWedge e ![2]))

/-- `vecDotDS e a` is spatial relative to `e`. -/
theorem isSpatialForm_vecDotDS (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    IsSpatialForm e (vecDotDS e a) := by
  rw [vecDotDS_eq_sum_spatialBasisWedge]
  exact isSpatialForm_add e
    (isSpatialForm_add e
      (isSpatialForm_smul e (a 0) (isSpatialForm_spatialBasisWedge e ![1, 2]))
      (isSpatialForm_smul e (a 1) (isSpatialForm_spatialBasisWedge e ![2, 0])))
    (isSpatialForm_smul e (a 2) (isSpatialForm_spatialBasisWedge e ![0, 1]))

/-- `spatialVol3 e` is spatial relative to `e`. -/
theorem isSpatialForm_spatialVol3 (e : Basis (Fin 4) ℝ V) :
    IsSpatialForm e (spatialVol3 e) := by
  rw [spatialVol3_eq_spatialVolumeForm, spatialVolumeForm_def]
  exact isSpatialForm_spatialBasisWedge e id

private lemma spatialHodgeStarAt_basis1_cyclic (e : Basis (Fin 4) ℝ V) (i j k : Fin 3)
    (hijk : (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1)) :
    spatialHodgeStarAt e (by decide : 1 + 2 = 3) (spatialBasisWedge e ![i]) =
      spatialBasisWedge e ![j, k] := by
  rw [spatialHodgeStarAt_spatialBasisWedge]
  let e₂ : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun d ↦ (d 0, d 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun d ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun _ ↦ rfl }
  have hsum : (∑ d : Fin 2 → Fin 3,
      leviCivitaSign (Fin.append ![i] d ∘ finCongr (by decide : 1 + 2 = 3).symm) •
        spatialBasisWedge e d) = ∑ d₀ : Fin 3, ∑ d₁ : Fin 3,
      leviCivitaSign ![i, d₀, d₁] • spatialBasisWedge e ![d₀, d₁] := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_bijective e₂ e₂.bijective _ _ fun d ↦ ?_
    have happ : (Fin.append ![i] d ∘ finCongr (by decide : 1 + 2 = 3).symm) =
        ![i, (e₂ d).1, (e₂ d).2] := by
      ext r; fin_cases r <;> rfl
    rw [happ]
    congr 2
    ext r; fin_cases r <;> rfl
  have hswap : spatialBasisWedge e ![k, j] = -spatialBasisWedge e ![j, k] := by
    have hp := spatialBasisWedge_comp_perm e ![j, k] (Equiv.swap (0 : Fin 2) 1)
    have hc : (![j, k] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![k, j] := by
      ext r; fin_cases r <;> rfl
    rw [hc, Equiv.Perm.sign_swap (by decide)] at hp
    simpa using hp
  rw [hsum, show (∑ d₀ : Fin 3, ∑ d₁ : Fin 3,
      leviCivitaSign ![i, d₀, d₁] • spatialBasisWedge e ![d₀, d₁]) =
      (2 : ℝ) • spatialBasisWedge e ![j, k] by
    rcases hijk with h | h | h <;> cases h <;>
      (simp only [Fin.sum_univ_three, leviCivitaSign_def, Matrix.det_fin_three, Matrix.of_apply]
       norm_num
       rw [hswap]
       module), smul_smul, Nat.factorial_two]
  norm_num

/-- `\eqref{E3hat*}` (1): `*̂(f) = f • dV` in 3D Euclidean space. -/
theorem spatialHodgeStarAt_const_three (e : Basis (Fin 4) ℝ V) (f : ℝ) :
    spatialHodgeStarAt e (by decide : 0 + 3 = 3)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f) =
      f • spatialVol3 e := by
  have hc : ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f =
      f • ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1 := by
    ext v; simp
  rw [hc, spatialHodgeStarAt_smul, spatialHodgeStarAt_const, spatialVol3_eq_spatialVolumeForm]

/-- `\eqref{E3hat*}` (2): `*̂(a · dr) = a · dS` in 3D Euclidean space. -/
theorem spatialHodgeStarAt_vecDotDr (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    spatialHodgeStarAt e (by decide : 1 + 2 = 3) (vecDotDr e a) = vecDotDS e a := by
  rw [vecDotDr_eq_sum_spatialBasisWedge, vecDotDS_eq_sum_spatialBasisWedge,
    spatialHodgeStarAt_add, spatialHodgeStarAt_add, spatialHodgeStarAt_smul,
    spatialHodgeStarAt_smul, spatialHodgeStarAt_smul,
    spatialHodgeStarAt_basis1_cyclic e 0 1 2 (Or.inl rfl),
    spatialHodgeStarAt_basis1_cyclic e 1 2 0 (Or.inr (Or.inl rfl)),
    spatialHodgeStarAt_basis1_cyclic e 2 0 1 (Or.inr (Or.inr rfl))]

/-- `\eqref{E3hat*}` (3): `*̂(a · dS) = a · dr` in 3D Euclidean space. -/
theorem spatialHodgeStarAt_vecDotDS (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) :
    spatialHodgeStarAt e (by decide : 2 + 1 = 3) (vecDotDS e a) = vecDotDr e a := by
  rw [← spatialHodgeStarAt_vecDotDr e a]
  simpa using spatialHodgeStarAt_spatialHodgeStarAt e (by decide : 1 + 2 = 3)
    (isSpatialForm_vecDotDr e a)

/-- `\eqref{E3hat*}` (4): `*̂(f • dV) = f` in 3D Euclidean space. -/
theorem spatialHodgeStarAt_smul_spatialVol3 (e : Basis (Fin 4) ℝ V) (f : ℝ) :
    spatialHodgeStarAt e (by decide : 3 + 0 = 3) (f • spatialVol3 e) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f := by
  rw [spatialHodgeStarAt_smul, spatialVol3_eq_spatialVolumeForm,
    spatialHodgeStarAt_spatialVolumeForm]
  ext v
  simp

/-- Decomposition `ω = e⁰ ∧ dV` of the `(1 + 3)`-dimensional frame volume form. -/
theorem frameVolumeForm_eq_wedge_spatialVol3 (e : Basis (Fin 4) ℝ V) :
    frameVolumeForm e =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e) := by
  rw [spatialVol3_eq_spatialVolumeForm, spatialVolumeForm_def,
    wedgeCovector_zero_spatialBasisWedge e (id : Fin 3 → Fin 3),
    show (Fin.cons (0 : Fin 4) (Fin.succ ∘ (id : Fin 3 → Fin 3))) = id from
      funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k]
  ext v
  rw [frameVolumeForm_apply, basisCovectorWedge_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

end Forms3Plus1

end Papers.arxiv_2206_09788
