module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.Subrank

/-!
# Bilinear Subrank and Coordinate Matrix Actions

Foundational definitions and equivalences from Section 1.1 of Harm Derksen, Visu Makam, and
Jeroen Zuiddam, *Subrank and optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms on top of `PaperLib.LinearAlgebra.PiTensorProduct.Subrank`:

1. Coordinate diagonal tensors `diagCoord` and the modewise matrix-action characterization
   `coordMatAction`, `coordRestrictsTo_iff_exists_matAction`, and `coordMatAction_gl`.
2. Bilinear map reductions (`BilinReducesTo`), independent scalar multiplication maps
   (`scalarMulBilin`), bilinear subrank (`bilinSubrank`), coordinate tensor-to-bilinear-map
   equivalences (`coordTensorToBilin`), and exact agreement with coordinate tensor restriction
   and subrank.

## Main declarations

- `Papers.«arxiv-2205.15168».diagCoord`, `Papers.«arxiv-2205.15168».coordSubrank_diagCoord`,
  `Papers.«arxiv-2205.15168».coordMatAction`,
  `Papers.«arxiv-2205.15168».coordRestrictsTo_iff_exists_matAction`,
  `Papers.«arxiv-2205.15168».coordMatAction_gl`: coordinate diagonal tensors and matrix-action
  restriction.
- `Papers.«arxiv-2205.15168».BilinReducesTo`, `Papers.«arxiv-2205.15168».scalarMulBilin`,
  `Papers.«arxiv-2205.15168».bilinSubrank`,
  `Papers.«arxiv-2205.15168».bilinSubrank_mono_of_bddAbove`,
  `Papers.«arxiv-2205.15168».coordTensorToBilin`,
  `Papers.«arxiv-2205.15168».bilinReducesTo_iff_restrictsTo`,
  `Papers.«arxiv-2205.15168».bilinSubrank_coordTensorToBilin`: bilinear reduction and subrank
  equivalence.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 1.1, lines 181–188 (bilinear map reduction, `I_r`, and subrank):
  `BilinReducesTo`, `scalarMulBilin`, `bilinSubrank`, `bilinSubrank_mono_of_bddAbove`.
- Section 1.1, lines 201–206 (coordinate tensor restriction via slice matrix multiplication,
  diagonal tensor `I_r`, and equivalence with bilinear subrank): `diagCoord`, `coordMatAction`,
  `coordRestrictsTo_iff_exists_matAction`, `coordTensorToBilin`,
  `bilinReducesTo_iff_restrictsTo`, `bilinSubrank_coordTensorToBilin`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct

/-! ### Coordinate diagonal tensors and matrix-action restriction -/

section CoordMatrixAction

variable (K ι : Type*) [CommSemiring K]

/-- The `r`-dimensional coordinate diagonal tensor `I_r : (ι → Fin r) → K`, equal to `1` on
constant tuples `(a, ..., a)` and `0` elsewhere. -/
noncomputable def diagCoord [Finite ι] (r : ℕ) : (ι → Fin r) → K :=
  piFunEquiv (R := K) (fun _ : ι ↦ Fin r) (diagTensor K ι r)

/-- Unfolding identity for `diagCoord`. -/
theorem diagCoord_def [Finite ι] (r : ℕ) :
    diagCoord K ι r = piFunEquiv (R := K) (fun _ : ι ↦ Fin r) (diagTensor K ι r) := by
  rfl

@[simp, grind =] theorem diagCoord_zero [Finite ι] : diagCoord K ι 0 = 0 := by
  simp [diagCoord_def]

@[simp, grind =] theorem diagCoord_apply [Fintype ι] [Nonempty ι] (r : ℕ) (x : ι → Fin r) :
    diagCoord K ι r x = if ∃ a : Fin r, x = fun _ ↦ a then 1 else 0 := by
  rw [diagCoord_def, piFunEquiv_diagTensor_apply]

variable {K ι}

/-- Over a field `K` and `2 ≤ Fintype.card ι`, `coordSubrank K (diagCoord K ι r) = r`. -/
@[simp] theorem coordSubrank_diagCoord {K : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (r : ℕ) : coordSubrank K (diagCoord K ι r) = r := by
  rw [coordSubrank_def, diagCoord_def, LinearEquiv.symm_apply_apply, subrank_diagTensor hι r]

/-- Action of a modewise family of matrices `A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K` on a
coordinate tensor `T : (∀ i, Fin (n i)) → K`. -/
noncomputable def coordMatAction [Fintype ι] {m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    (∀ i, Fin (m i)) → K :=
  let _ : DecidableEq ι := Classical.decEq ι
  fun x ↦ ∑ y : ∀ i, Fin (n i), (∏ i, A i (x i) (y i)) * T y

/-- Unfolding identity for `coordMatAction`. -/
theorem coordMatAction_def [Fintype ι] [DecidableEq ι] {m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    coordMatAction A T =
      fun x ↦ ∑ y : ∀ i, Fin (n i), (∏ i, A i (x i) (y i)) * T y := by
  ext x
  dsimp [coordMatAction]
  convert rfl

@[simp, grind =] theorem coordMatAction_apply [Fintype ι] [DecidableEq ι] {m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K)
    (x : ∀ i, Fin (m i)) :
    coordMatAction A T x = ∑ y : ∀ i, Fin (n i), (∏ i, A i (x i) (y i)) * T y := by
  dsimp [coordMatAction]
  convert rfl

@[simp] theorem coordMatAction_zero [Fintype ι] {m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K) :
    coordMatAction A (0 : (∀ i, Fin (n i)) → K) = 0 := by
  classical
  ext x; simp

/-- `coordMatAction` is additive in the tensor argument. -/
theorem coordMatAction_add [Fintype ι] {m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K) (T₁ T₂ : (∀ i, Fin (n i)) → K) :
    coordMatAction A (T₁ + T₂) = coordMatAction A T₁ + coordMatAction A T₂ := by
  classical
  ext x; simp [mul_add, Finset.sum_add_distrib]

/-- `coordMatAction` is `K`-homogeneous in the tensor argument. -/
theorem coordMatAction_smul [Fintype ι] {m n : ι → ℕ}
    (A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K) (c : K) (T : (∀ i, Fin (n i)) → K) :
    coordMatAction A (c • T) = c • coordMatAction A T := by
  classical
  ext x; simp [Finset.mul_sum, mul_left_comm]

private lemma piFunEquiv_map_symm_eq_coordMatAction [Fintype ι] {m n : ι → ℕ}
    (φ : ∀ i, (Fin (n i) → K) →ₗ[K] (Fin (m i) → K)) (T : (∀ i, Fin (n i)) → K) :
    piFunEquiv (R := K) (fun i ↦ Fin (m i))
      (PiTensorProduct.map φ ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T)) =
      coordMatAction (fun i ↦ LinearMap.toMatrix' (φ i)) T := by
  classical
  ext x
  rw [piFunEquiv_symm_apply, map_sum, map_sum, Finset.sum_apply, coordMatAction_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [map_smul, map_tprod, Pi.smul_apply, piFunEquiv_tprod_apply, smul_eq_mul,
    LinearMap.toMatrix'_apply]
  exact mul_comm _ _

/-- Coordinate restriction `S ≤ T` is equivalent to the existence of modewise matrices `A i`
mapping `T` to `S` via `coordMatAction`. -/
theorem coordRestrictsTo_iff_exists_matAction [Fintype ι] {m n : ι → ℕ}
    (S : (∀ i, Fin (m i)) → K) (T : (∀ i, Fin (n i)) → K) :
    RestrictsTo K ((piFunEquiv (R := K) (fun i ↦ Fin (m i))).symm S)
        ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T) ↔
      ∃ A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) K, coordMatAction A T = S := by
  rw [restrictsTo_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun i ↦ LinearMap.toMatrix' (φ i), ?_⟩
    rw [← piFunEquiv_map_symm_eq_coordMatAction, hφ, LinearEquiv.apply_symm_apply]
  · rintro ⟨A, rfl⟩
    refine ⟨fun i ↦ Matrix.toLin' (A i), (piFunEquiv (R := K) (fun i ↦ Fin (m i))).injective ?_⟩
    rw [piFunEquiv_map_symm_eq_coordMatAction]
    simp

/-- For invertible matrices `A : ∀ i, GL (Fin (n i)) K`, `coordMatAction` coincides with
`glPiAction`. -/
theorem coordMatAction_gl {K : Type*} [Field K] [Fintype ι] {n : ι → ℕ}
    (A : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    coordMatAction (fun i ↦ (A i : Matrix (Fin (n i)) (Fin (n i)) K)) T =
      glPiAction K A T := by
  classical
  ext x
  rw [coordMatAction_apply, glPiAction_apply]

end CoordMatrixAction

/-! ### Dependent 3-tuples and bilinear map reductions -/

section BilinearReduction

/-- Dependent 3-tuple constructor `(a, b, c) : ∀ i : Fin 3, Fin (n i)`. -/
def vec3Dep {n : Fin 3 → ℕ} (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    ∀ i : Fin 3, Fin (n i) :=
  Fin.cons a (Fin.cons b (Fin.cons c finZeroElim))

/-- Unfolding identity for `vec3Dep`. -/
theorem vec3Dep_def {n : Fin 3 → ℕ} (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    vec3Dep a b c = Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)) := by
  rfl

@[simp] theorem vec3Dep_zero {n : Fin 3 → ℕ} (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    vec3Dep a b c 0 = a := by
  rfl

@[simp] theorem vec3Dep_one {n : Fin 3 → ℕ} (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    vec3Dep a b c 1 = b := by
  rfl

@[simp] theorem vec3Dep_two {n : Fin 3 → ℕ} (a : Fin (n 0)) (b : Fin (n 1)) (c : Fin (n 2)) :
    vec3Dep a b c 2 = c := by
  rfl

@[simp] theorem vec3Dep_eta {n : Fin 3 → ℕ} (y : ∀ i : Fin 3, Fin (n i)) :
    vec3Dep (y 0) (y 1) (y 2) = y := by
  ext i
  fin_cases i <;> rfl

/-- Summation over dependent 3-tuples `∀ i : Fin 3, Fin (m i)` splits as an iterated triple sum. -/
theorem fin3_sum_split {M : Type*} [AddCommMonoid M] {m : Fin 3 → ℕ}
    (f : (∀ i : Fin 3, Fin (m i)) → M) :
    (∑ y : ∀ i : Fin 3, Fin (m i), f y) =
      ∑ a : Fin (m 0), ∑ b : Fin (m 1), ∑ c : Fin (m 2), f (vec3Dep a b c) := by
  let e : Fin (m 0) × Fin (m 1) × Fin (m 2) ≃ (∀ i : Fin 3, Fin (m i)) :=
    { toFun := fun p ↦ vec3Dep p.1 p.2.1 p.2.2
      invFun := fun y ↦ (y 0, y 1, y 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := vec3Dep_eta }
  rw [← Fintype.sum_equiv e _ f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

variable {K V₁ V₂ V₃ W₁ W₂ W₃ : Type*} [CommSemiring K]
variable [AddCommMonoid V₁] [Module K V₁] [AddCommMonoid V₂] [Module K V₂]
variable [AddCommMonoid V₃] [Module K V₃] [AddCommMonoid W₁] [Module K W₁]
variable [AddCommMonoid W₂] [Module K W₂] [AddCommMonoid W₃] [Module K W₃]

/-- Reduction preorder on bilinear maps: `S` reduces to `T` if there exist linear maps
`L₁ : V₁ →ₗ[K] W₁`, `L₂ : V₂ →ₗ[K] W₂`, and `L₃ : W₃ →ₗ[K] V₃` satisfying
`S v₁ v₂ = L₃ (T (L₁ v₁) (L₂ v₂))`. -/
def BilinReducesTo (S : V₁ →ₗ[K] V₂ →ₗ[K] V₃) (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) : Prop :=
  ∃ (L₁ : V₁ →ₗ[K] W₁) (L₂ : V₂ →ₗ[K] W₂) (L₃ : W₃ →ₗ[K] V₃),
    ∀ v₁ v₂, S v₁ v₂ = L₃ (T (L₁ v₁) (L₂ v₂))

/-- Unfolding identity for `BilinReducesTo`. -/
theorem bilinReducesTo_def (S : V₁ →ₗ[K] V₂ →ₗ[K] V₃) (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) :
    BilinReducesTo S T = ∃ (L₁ : V₁ →ₗ[K] W₁) (L₂ : V₂ →ₗ[K] W₂) (L₃ : W₃ →ₗ[K] V₃),
      ∀ v₁ v₂, S v₁ v₂ = L₃ (T (L₁ v₁) (L₂ v₂)) := by
  rfl

@[simp, grind =] theorem bilinReducesTo_iff {S : V₁ →ₗ[K] V₂ →ₗ[K] V₃}
    {T : W₁ →ₗ[K] W₂ →ₗ[K] W₃} :
    BilinReducesTo S T ↔ ∃ (L₁ : V₁ →ₗ[K] W₁) (L₂ : V₂ →ₗ[K] W₂) (L₃ : W₃ →ₗ[K] V₃),
      ∀ v₁ v₂, S v₁ v₂ = L₃ (T (L₁ v₁) (L₂ v₂)) := by
  rfl

/-- Reflexivity of `BilinReducesTo`. -/
theorem BilinReducesTo.refl (T : V₁ →ₗ[K] V₂ →ₗ[K] V₃) : BilinReducesTo T T :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun _ _ ↦ rfl⟩

/-- Transitivity of `BilinReducesTo`. -/
theorem BilinReducesTo.trans {U₁ U₂ U₃ : Type*} [AddCommMonoid U₁] [Module K U₁]
    [AddCommMonoid U₂] [Module K U₂] [AddCommMonoid U₃] [Module K U₃]
    {S : U₁ →ₗ[K] U₂ →ₗ[K] U₃} {T : V₁ →ₗ[K] V₂ →ₗ[K] V₃} {R : W₁ →ₗ[K] W₂ →ₗ[K] W₃}
    (hST : BilinReducesTo S T) (hTR : BilinReducesTo T R) : BilinReducesTo S R := by
  rcases hST with ⟨L₁, L₂, L₃, hS⟩
  rcases hTR with ⟨M₁, M₂, M₃, hT⟩
  exact ⟨M₁.comp L₁, M₂.comp L₂, L₃.comp M₃, fun v₁ v₂ ↦ by simp [hS, hT]⟩

variable (K)

/-- The `r`-dimensional independent scalar multiplication bilinear map
`I_r : K^r × K^r → K^r`, sending `(v₁, v₂)` to `fun i ↦ v₁ i * v₂ i`. -/
def scalarMulBilin (r : ℕ) : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K) where
  toFun v₁ :=
    { toFun := fun v₂ i ↦ v₁ i * v₂ i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [smul_eq_mul, mul_left_comm] }
  map_add' _ _ := by
    refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
    simp [add_mul]
  map_smul' _ _ := by
    refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
    simp [smul_eq_mul, mul_assoc]

/-- Unfolding identity for `scalarMulBilin`. -/
theorem scalarMulBilin_def (r : ℕ) :
    scalarMulBilin K r =
      { toFun := fun v₁ ↦
          { toFun := fun v₂ i ↦ v₁ i * v₂ i
            map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
            map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [smul_eq_mul, mul_left_comm] }
        map_add' := fun _ _ ↦ by
          refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
          simp [add_mul]
        map_smul' := fun _ _ ↦ by
          refine LinearMap.ext fun _ ↦ funext fun _ ↦ ?_
          simp [smul_eq_mul, mul_assoc] } := by
  rfl

@[simp, grind =] theorem scalarMulBilin_apply (r : ℕ) (v₁ v₂ : Fin r → K) (i : Fin r) :
    scalarMulBilin K r v₁ v₂ i = v₁ i * v₂ i := by
  rfl

/-- Subrank of a bilinear map `T : W₁ →ₗ[K] W₂ →ₗ[K] W₃`, defined as the supremum of `r` such
that `scalarMulBilin K r` reduces to `T`. -/
noncomputable def bilinSubrank (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) : ℕ :=
  sSup {r : ℕ | BilinReducesTo (scalarMulBilin K r) T}

/-- Unfolding identity for `bilinSubrank`. -/
theorem bilinSubrank_def (T : W₁ →ₗ[K] W₂ →ₗ[K] W₃) :
    bilinSubrank K T = sSup {r : ℕ | BilinReducesTo (scalarMulBilin K r) T} := by
  rfl

/-- Monotonicity of `bilinSubrank` under `BilinReducesTo` when the target subrank set is bounded
above. -/
theorem bilinSubrank_mono_of_bddAbove {S : V₁ →ₗ[K] V₂ →ₗ[K] V₃}
    {T : W₁ →ₗ[K] W₂ →ₗ[K] W₃} (hST : BilinReducesTo S T)
    (hbdd : BddAbove {r : ℕ | BilinReducesTo (scalarMulBilin K r) T}) :
    bilinSubrank K S ≤ bilinSubrank K T := by
  rw [bilinSubrank_def, bilinSubrank_def]
  exact csSup_le_csSup hbdd ⟨0, ⟨0, 0, 0, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
    fun _ hr ↦ hr.trans hST

variable {K}

/-- Canonical `K`-linear equivalence between coordinate 3-tensors `(∀ i : Fin 3, Fin (n i)) → K`
and bilinear maps `(Fin (n 0) → K) →ₗ[K] (Fin (n 1) → K) →ₗ[K] (Fin (n 2) → K)`. -/
def coordTensorToBilin {n : Fin 3 → ℕ} :
    ((∀ i : Fin 3, Fin (n i)) → K) ≃ₗ[K]
      ((Fin (n 0) → K) →ₗ[K] (Fin (n 1) → K) →ₗ[K] (Fin (n 2) → K)) where
  toFun T :=
    { toFun := fun v₁ ↦
        { toFun := fun v₂ k ↦
            ∑ a : Fin (n 0), ∑ b : Fin (n 1), v₁ a * v₂ b * T (vec3Dep a b k)
          map_add' := fun u v ↦ by
            ext k; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring }
      map_add' := fun u v ↦ by
        refine LinearMap.ext fun w ↦ funext fun k ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        refine LinearMap.ext fun w ↦ funext fun k ↦ ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring }
  invFun B y := B (Pi.single (y 0) 1) (Pi.single (y 1) 1) (y 2)
  map_add' T₁ T₂ := by
    refine LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ funext fun k ↦ ?_
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    refine LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ funext fun k ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  left_inv T := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (y 0), Finset.sum_eq_single (y 1)]
    · simp only [Pi.single_eq_same, one_mul, vec3Dep_eta]
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  right_inv B := by
    refine LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ funext fun k ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hv₁ : v₁ = ∑ a : Fin (n 0), v₁ a • Pi.single a (1 : K) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    have hv₂ : v₂ = ∑ b : Fin (n 1), v₂ b • Pi.single b (1 : K) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv₁, hv₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [vec3Dep_zero, vec3Dep_one, vec3Dep_two]
    ring

@[simp, grind =] theorem coordTensorToBilin_apply {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) (v₁ : Fin (n 0) → K) (v₂ : Fin (n 1) → K)
    (k : Fin (n 2)) :
    (coordTensorToBilin T v₁ v₂) k = ∑ a : Fin (n 0), ∑ b : Fin (n 1),
      v₁ a * v₂ b * T (vec3Dep a b k) := by
  rfl

/-- Evaluation of `coordTensorToBilin` on equidimensional 3-tensors `(Fin 3 → Fin m) → K`
written using vector notation `![a, b, k]`. -/
theorem coordTensorToBilin_const_apply {m : ℕ} (T : (Fin 3 → Fin m) → K)
    (v₁ v₂ : Fin m → K) (k : Fin m) :
    (coordTensorToBilin T v₁ v₂) k = ∑ a : Fin m, ∑ b : Fin m, v₁ a * v₂ b * T ![a, b, k] := by
  rw [coordTensorToBilin_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hcons : (vec3Dep a b k : Fin 3 → Fin m) = ![a, b, k] := by
    ext i; fin_cases i <;> rfl
  rw [hcons]

@[simp, grind =] theorem coordTensorToBilin_symm_apply {n : Fin 3 → ℕ}
    (B : (Fin (n 0) → K) →ₗ[K] (Fin (n 1) → K) →ₗ[K] (Fin (n 2) → K))
    (y : ∀ i : Fin 3, Fin (n i)) :
    ((coordTensorToBilin (K := K) (n := n)).symm B) y =
      B (Pi.single (y 0) 1) (Pi.single (y 1) 1) (y 2) := by
  rfl

@[simp] theorem coordTensorToBilin_diagCoord (r : ℕ) :
    coordTensorToBilin (diagCoord K (Fin 3) r) = scalarMulBilin K r := by
  refine LinearMap.ext fun v₁ ↦ LinearMap.ext fun v₂ ↦ funext fun k ↦ ?_
  rw [coordTensorToBilin_const_apply, scalarMulBilin_apply]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · have hex : ∃ a : Fin r, ![k, k, k] = fun _ ↦ a := ⟨k, by ext i; fin_cases i <;> rfl⟩
    simp [hex]
  · intro b _ hb
    have hnot : ¬ ∃ a : Fin r, ![k, b, k] = fun _ ↦ a := by
      rintro ⟨a, ha⟩
      exact hb ((congrFun ha 1).trans (congrFun ha 0).symm)
    simp [hnot]
  · intro hk; exact (hk (Finset.mem_univ _)).elim
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hnot : ¬ ∃ c : Fin r, ![a, b, k] = fun _ ↦ c := by
      rintro ⟨c, hc⟩
      exact ha ((congrFun hc 0).trans (congrFun hc 2).symm)
    simp [hnot]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

/-- Equivalence between bilinear reduction of `coordTensorToBilin S` to `coordTensorToBilin T`
and tensor restriction of the corresponding 3-tensors. -/
theorem bilinReducesTo_iff_restrictsTo {n m : Fin 3 → ℕ}
    (S : (∀ i : Fin 3, Fin (n i)) → K) (T : (∀ i : Fin 3, Fin (m i)) → K) :
    BilinReducesTo (coordTensorToBilin S) (coordTensorToBilin T) ↔
      RestrictsTo K ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm S)
        ((piFunEquiv (R := K) (fun i ↦ Fin (m i))).symm T) := by
  rw [coordRestrictsTo_iff_exists_matAction, bilinReducesTo_iff]
  constructor
  · rintro ⟨L₁, L₂, L₃, hST⟩
    let A : ∀ i : Fin 3, Matrix (Fin (n i)) (Fin (m i)) K :=
      Fin.cases (motive := fun i : Fin 3 ↦ Matrix (Fin (n i)) (Fin (m i)) K)
        (LinearMap.toMatrix' L₁)ᵀ
        (Fin.cases (motive := fun i : Fin 2 ↦ Matrix (Fin (n i.succ)) (Fin (m i.succ)) K)
          (LinearMap.toMatrix' L₂)ᵀ
          (Fin.cases
            (motive := fun i : Fin 1 ↦ Matrix (Fin (n i.succ.succ)) (Fin (m i.succ.succ)) K)
            (LinearMap.toMatrix' L₃) finZeroElim))
    refine ⟨A, funext fun x ↦ ?_⟩
    have hx := congrFun (hST (Pi.single (x 0) 1) (Pi.single (x 1) 1)) (x 2)
    have hL₃ (w : Fin (m 2) → K) (k : Fin (n 2)) :
        L₃ w k = ∑ c : Fin (m 2), LinearMap.toMatrix' L₃ k c * w c := by
      conv_lhs => rw [show w = ∑ c : Fin (m 2), w c • Pi.single c (1 : K) by
        ext c; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [Finset.sum_apply, LinearMap.toMatrix'_apply, mul_comm]
    have hS_lhs : coordTensorToBilin S (Pi.single (x 0) 1) (Pi.single (x 1) 1) (x 2) = S x := by
      rw [← coordTensorToBilin_symm_apply (K := K) (n := n) (coordTensorToBilin S) x,
        LinearEquiv.symm_apply_apply]
    rw [hS_lhs, hL₃] at hx
    simp_rw [coordTensorToBilin_apply] at hx
    rw [coordMatAction_apply, fin3_sum_split, hx]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fin.prod_univ_three]
    change _ = LinearMap.toMatrix' L₃ (x 2) c *
      (L₁ (Pi.single (x 0) 1) a * L₂ (Pi.single (x 1) 1) b * T (vec3Dep a b c))
    have hA0 : A 0 (x 0) a = L₁ (Pi.single (x 0) 1) a := by
      change LinearMap.toMatrix' L₁ a (x 0) = _; rw [LinearMap.toMatrix'_apply]
    have hA1 : A 1 (x 1) b = L₂ (Pi.single (x 1) 1) b := by
      change LinearMap.toMatrix' L₂ b (x 1) = _; rw [LinearMap.toMatrix'_apply]
    have hA2 : A 2 (x 2) c = LinearMap.toMatrix' L₃ (x 2) c := rfl
    rw [vec3Dep_zero, vec3Dep_one, vec3Dep_two, hA0, hA1, hA2]
    ring
  · rintro ⟨A, rfl⟩
    let L₁ : (Fin (n 0) → K) →ₗ[K] (Fin (m 0) → K) := Matrix.toLin' (A 0)ᵀ
    let L₂ : (Fin (n 1) → K) →ₗ[K] (Fin (m 1) → K) := Matrix.toLin' (A 1)ᵀ
    let L₃ : (Fin (m 2) → K) →ₗ[K] (Fin (n 2) → K) := Matrix.toLin' (A 2)
    refine ⟨L₁, L₂, L₃, fun v₁ v₂ ↦ ?_⟩
    have hv₁ : v₁ = ∑ i : Fin (n 0), v₁ i • Pi.single i (1 : K) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hv₂ : v₂ = ∑ j : Fin (n 1), v₂ j • Pi.single j (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv₁, hv₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext k
    have h1 : L₁ (Pi.single i 1) = fun a ↦ A 0 i a := by
      ext a; simp [L₁, Matrix.toLin'_apply']
    have h2 : L₂ (Pi.single j 1) = fun b ↦ A 1 j b := by
      ext b; simp [L₂, Matrix.toLin'_apply']
    have hL₃ (w : Fin (m 2) → K) : L₃ w k = ∑ c : Fin (m 2), A 2 k c * w c := by
      simp [L₃, Matrix.toLin'_apply', Matrix.mulVec, dotProduct]
    have hS : coordTensorToBilin (coordMatAction A T) (Pi.single i 1) (Pi.single j 1) k =
        coordMatAction A T (vec3Dep i j k) := by
      change (coordTensorToBilin (K := K) (n := n)).symm
        (coordTensorToBilin (coordMatAction A T)) (vec3Dep i j k) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [hS, hL₃, h1, h2, coordMatAction_apply, fin3_sum_split]
    simp_rw [coordTensorToBilin_apply]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Fin.prod_univ_three]
    simp only [vec3Dep_zero, vec3Dep_one, vec3Dep_two]
    ring

/-- The bilinear subrank of `coordTensorToBilin T` equals the coordinate subrank of `T`. -/
theorem bilinSubrank_coordTensorToBilin {K : Type*} [Field K] {n : Fin 3 → ℕ}
    (T : (∀ i : Fin 3, Fin (n i)) → K) :
    bilinSubrank K (coordTensorToBilin T) = coordSubrank K T := by
  rw [bilinSubrank_def, coordSubrank_def, subrank_def]
  congr 1
  ext r
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← coordTensorToBilin_diagCoord,
    bilinReducesTo_iff_restrictsTo, diagCoord_def, LinearEquiv.symm_apply_apply,
    hasSubrankAtLeast_def]

end BilinearReduction

end Papers.arxiv_2205_15168
