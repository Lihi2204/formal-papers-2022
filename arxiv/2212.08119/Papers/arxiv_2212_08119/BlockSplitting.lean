module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Spaces

/-!
# Coordinate Isometry and Orthogonal Block Decompositions on Interval $L_2$ Spaces

This module formalizes the coordinate linear isometry between $L_2^m[a, b]$ and finite Euclidean
products of scalar $L_2(a, b)$ spaces, together with binary ($m_1 + m_2$) and ternary
($m_0 + m_1 + m_2$) orthogonal block projections, inclusions, completeness identities, adjoint
relations, and Pythagorean inner-product/norm splittings on `EuclideanSpace` and `IntervalL2`.

## Main declarations

- **Coordinate isometry**:
  - `euclidCoordCLM`, `euclidSingleCLM`, `IntervalL2.piLpEquiv`.
- **Binary orthogonal block splitting ($m_1 + m_2$)**:
  - `euclidInclLeft`, `euclidInclRight`, `euclidProjLeft`, `euclidProjRight`,
    `inner_euclid_split`, `norm_sq_euclid_split`.
- **Ternary orthogonal block splitting ($m_0 + m_1 + m_2$)**:
  - `euclidIncl30`, `euclidIncl31`, `euclidIncl32`, `euclidProj30`, `euclidProj31`,
    `euclidProj32`, `inner_euclid_split3`, `norm_sq_euclid_split3`.
  - `IntervalL2.incl30`, `IntervalL2.incl31`, `IntervalL2.incl32`, `IntervalL2.proj30`,
    `IntervalL2.proj31`, `IntervalL2.proj32`, `IntervalL2.inner_split3`,
    `IntervalL2.norm_sq_split3`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`),
  Sections II and IV: orthogonal state partitions
  $\mathbf{x} = (\mathbf{x}_0, \mathbf{x}_1, \mathbf{x}_2)$ for $n = (n_0, n_1, n_2)$ and
  two-block decompositions for boundary and derivative vectors.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2212_08119

/-! ### Functoriality helpers for `ContinuousLinearMap.compLpL` -/

private lemma compLpL_id {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.id ℝ E).compLpL p μ = ContinuousLinearMap.id ℝ (Lp E p μ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext_iff.mpr
  filter_upwards [(ContinuousLinearMap.id ℝ E).coeFn_compLpL f] with a ha
  simpa using ha

private lemma compLpL_zero {α E F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (0 : E →L[ℝ] F).compLpL p μ = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext_iff.mpr
  filter_upwards [(0 : E →L[ℝ] F).coeFn_compLpL f, Lp.coeFn_zero F p μ] with a ha h0
  rw [zero_apply, ha, zero_apply, h0, Pi.zero_apply]

private lemma compLpL_comp {α E F G : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₂ : F →L[ℝ] G) (L₁ : E →L[ℝ] F) :
    (L₂.compLpL p μ).comp (L₁.compLpL p μ) = (L₂.comp L₁).compLpL p μ := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext_iff.mpr
  filter_upwards [L₂.coeFn_compLpL (L₁.compLpL p μ f), L₁.coeFn_compLpL f,
    (L₂.comp L₁).coeFn_compLpL f] with a ha2 ha1 hacomp
  simp [ha2, ha1, hacomp]

private lemma compLpL_sum {α ι E F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (L : ι → E →L[ℝ] F) :
    (∑ i ∈ s, L i).compLpL p μ = ∑ i ∈ s, (L i).compLpL p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compLpL_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ContinuousLinearMap.add_compLpL, ih]

private lemma adjoint_compLpL_two {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) :
    (L.compLpL 2 μ).adjoint = L.adjoint.compLpL 2 μ := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_compLpL f, L.adjoint.coeFn_compLpL g] with a hf hg
  rw [hf, hg, ContinuousLinearMap.adjoint_inner_right]

/-! ### Coordinate projections, inclusions, and product $L_2$ isometry -/

/-- Continuous linear projection onto the `i`-th coordinate of `EuclideanSpace ℝ (Fin m)`. -/
def euclidCoordCLM {m : ℕ} (i : Fin m) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
theorem euclidCoordCLM_apply {m : ℕ} (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    euclidCoordCLM i x = x i := by
  rfl

/-- Continuous linear inclusion of `ℝ` into the `i`-th coordinate of `EuclideanSpace ℝ (Fin m)`. -/
def euclidSingleCLM {m : ℕ} (i : Fin m) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

@[simp]
theorem euclidSingleCLM_apply {m : ℕ} (i : Fin m) (c : ℝ) :
    euclidSingleCLM i c = EuclideanSpace.single i c := by
  ext j
  simp [euclidSingleCLM]

@[simp]
theorem euclidCoordCLM_comp_euclidSingleCLM_same {m : ℕ} (i : Fin m) :
    (euclidCoordCLM i).comp (euclidSingleCLM i) = ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro c
  simp

/-- Orthogonality of distinct coordinate projections and unit basis inclusions. -/
theorem euclidCoordCLM_comp_euclidSingleCLM_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (euclidCoordCLM i).comp (euclidSingleCLM j) = 0 := by
  apply ContinuousLinearMap.ext
  intro c
  simp [hij]

@[simp]
theorem adjoint_euclidCoordCLM {m : ℕ} (i : Fin m) :
    (euclidCoordCLM i).adjoint = euclidSingleCLM i := by
  apply ContinuousLinearMap.ext
  intro c
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [EuclideanSpace.inner_single_right]

@[simp]
theorem adjoint_euclidSingleCLM {m : ℕ} (i : Fin m) :
    (euclidSingleCLM i).adjoint = euclidCoordCLM i := by
  rw [← adjoint_euclidCoordCLM, ContinuousLinearMap.adjoint_adjoint]

/-- Coordinate completeness identity on `EuclideanSpace ℝ (Fin m)`. -/
theorem sum_euclidSingleCLM_comp_euclidCoordCLM {m : ℕ} :
    (∑ i : Fin m, (euclidSingleCLM i).comp (euclidCoordCLM i)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  apply ContinuousLinearMap.ext
  intro x
  ext j
  simp [PiLp.ofLp_single]

private def piLpLinearEquiv (a b : ℝ) (m : ℕ) :
    IntervalL2 a b m ≃ₗ[ℝ] PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume.restrict (Set.Ioo a b))) where
  toFun u := WithLp.toLp 2 (fun i : Fin m ↦ (euclidCoordCLM i).compLpL 2 _ u)
  map_add' u v := by
    apply PiLp.ext
    intro i
    rw [PiLp.add_apply]
    exact map_add ((euclidCoordCLM i).compLpL 2 _) u v
  map_smul' c u := by
    apply PiLp.ext
    intro i
    rw [PiLp.smul_apply, RingHom.id_apply]
    exact map_smul ((euclidCoordCLM i).compLpL 2 _) c u
  invFun w := ∑ i : Fin m, (euclidSingleCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) (w i)
  left_inv u := by
    change ∑ i : Fin m,
        ((euclidSingleCLM i).compLpL 2 _).comp ((euclidCoordCLM i).compLpL 2 _) u = u
    simp_rw [compLpL_comp]
    rw [← sum_apply, ← compLpL_sum, sum_euclidSingleCLM_comp_euclidCoordCLM, compLpL_id]
    exact ContinuousLinearMap.id_apply u
  right_inv w := by
    ext1 j
    change (euclidCoordCLM j).compLpL 2 _
        (∑ i : Fin m, (euclidSingleCLM i).compLpL 2 _ (w i)) = w j
    rw [map_sum]
    have hterm : ∀ i : Fin m,
        (euclidCoordCLM j).compLpL 2 (volume.restrict (Set.Ioo a b))
          ((euclidSingleCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) (w i)) =
          if i = j then w j else 0 := by
      intro i
      change ((euclidCoordCLM j).compLpL 2 _).comp ((euclidSingleCLM i).compLpL 2 _) (w i) = _
      rw [compLpL_comp]
      by_cases hij : i = j
      · subst hij
        simp [euclidCoordCLM_comp_euclidSingleCLM_same, compLpL_id]
      · simp [hij, euclidCoordCLM_comp_euclidSingleCLM_of_ne (Ne.symm hij), compLpL_zero]
    simp [hterm]

/-- Linear isometric equivalence between `IntervalL2 a b m` and the Euclidean product of `m`
copies of the scalar space $L_2(a, b)$. -/
def IntervalL2.piLpEquiv (a b : ℝ) (m : ℕ) :
    IntervalL2 a b m ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :=
  { piLpLinearEquiv a b m with
    norm_map' := fun u ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ i : Fin m,
          ‖piLpLinearEquiv a b m u i‖ ^ 2 =
            ∫ s, ‖u s i‖ ^ 2 ∂volume.restrict (Set.Ioo a b) := by
        intro i
        change ‖(euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) u‖ ^ 2 = _
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(euclidCoordCLM i).coeFn_compLpL u] with s hs
        rw [real_inner_self_eq_norm_sq, hs, euclidCoordCLM_apply]
      simp_rw [hcoord]
      have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          Integrable (fun s ↦ ‖u s i‖ ^ 2) (volume.restrict (Set.Ioo a b)) := by
        intro i _
        have hsq := L2.integrable_inner (𝕜 := ℝ)
          ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) u)
          ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) u)
        refine hsq.congr ?_
        filter_upwards [(euclidCoordCLM i).coeFn_compLpL u] with s hs
        rw [real_inner_self_eq_norm_sq, hs, euclidCoordCLM_apply]
      rw [← integral_finsetSum Finset.univ hint, ← real_inner_self_eq_norm_sq u, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq (u s), PiLp.norm_sq_eq_of_L2] }

@[simp]
theorem IntervalL2.piLpEquiv_apply (a b : ℝ) (m : ℕ) (u : IntervalL2 a b m) (i : Fin m) :
    IntervalL2.piLpEquiv a b m u i =
      (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) u := by
  rfl

/-- Coordinate evaluation of `(IntervalL2.piLpEquiv a b m).symm`. -/
theorem IntervalL2.compLpL_euclidCoordCLM_piLpEquiv_symm (a b : ℝ) (m : ℕ)
    (w : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume.restrict (Set.Ioo a b)))) (i : Fin m) :
    (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b))
        ((IntervalL2.piLpEquiv a b m).symm w) = w i := by
  rw [← IntervalL2.piLpEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Explicit sum formula for `(IntervalL2.piLpEquiv a b m).symm`. -/
theorem IntervalL2.piLpEquiv_symm_eq_sum (a b : ℝ) (m : ℕ)
    (w : PiLp 2 (fun _ : Fin m ↦ Lp ℝ 2 (volume.restrict (Set.Ioo a b)))) :
    (IntervalL2.piLpEquiv a b m).symm w =
      ∑ i : Fin m, (euclidSingleCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) (w i) := by
  rfl

/-! ### Binary orthogonal block splitting on `EuclideanSpace` -/

/-- Orthogonal block inclusion of `EuclideanSpace ℝ (Fin m₁)` into the first `m₁` coordinates of
`EuclideanSpace ℝ (Fin (m₁ + m₂))`. -/
def euclidInclLeft {m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin (m₁ + m₂)) :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (Fin.addCases (m := m₁) (n := m₂) (fun i ↦ u i) (fun _ ↦ 0))
      map_add' := fun u v ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      map_smul' := fun c u ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      norm_map' := fun u ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
        simp }

/-- Orthogonal block inclusion of `EuclideanSpace ℝ (Fin m₂)` into the last `m₂` coordinates of
`EuclideanSpace ℝ (Fin (m₁ + m₂))`. -/
def euclidInclRight {m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin (m₁ + m₂)) :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.addCases (m := m₁) (n := m₂) (fun _ ↦ 0) (fun j ↦ v j))
      map_add' := fun u v ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      map_smul' := fun c u ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
        simp }

/-- Orthogonal block projection from `EuclideanSpace ℝ (Fin (m₁ + m₂))` onto the first `m₁`
coordinates. -/
def euclidProjLeft {m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin (m₁ + m₂)) →L[ℝ] EuclideanSpace ℝ (Fin m₁) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin m₁ ↦ x (Fin.castAdd m₂ i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Orthogonal block projection from `EuclideanSpace ℝ (Fin (m₁ + m₂))` onto the last `m₂`
coordinates. -/
def euclidProjRight {m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin (m₁ + m₂)) →L[ℝ] EuclideanSpace ℝ (Fin m₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin m₂ ↦ x (Fin.natAdd m₁ j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

@[simp]
theorem euclidProjLeft_apply {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₁ + m₂))) (i : Fin m₁) :
    euclidProjLeft x i = x (Fin.castAdd m₂ i) := by
  rfl

@[simp]
theorem euclidProjRight_apply {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₁ + m₂))) (j : Fin m₂) :
    euclidProjRight x j = x (Fin.natAdd m₁ j) := by
  rfl

@[simp]
theorem euclidInclLeft_apply_castAdd {m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) (i : Fin m₁) :
    euclidInclLeft (m₂ := m₂) u (Fin.castAdd m₂ i) = u i := by
  simp [euclidInclLeft]

@[simp]
theorem euclidInclLeft_apply_natAdd {m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) (j : Fin m₂) :
    euclidInclLeft (m₂ := m₂) u (Fin.natAdd m₁ j) = 0 := by
  simp [euclidInclLeft]

@[simp]
theorem euclidInclRight_apply_castAdd {m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₂)) (i : Fin m₁) :
    euclidInclRight (m₁ := m₁) v (Fin.castAdd m₂ i) = 0 := by
  simp [euclidInclRight]

@[simp]
theorem euclidInclRight_apply_natAdd {m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₂)) (j : Fin m₂) :
    euclidInclRight (m₁ := m₁) v (Fin.natAdd m₁ j) = v j := by
  simp [euclidInclRight]

@[simp]
theorem euclidProjLeft_euclidInclLeft {m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) :
    euclidProjLeft (euclidInclLeft (m₂ := m₂) u) = u := by
  ext i
  simp

@[simp]
theorem euclidProjRight_euclidInclRight {m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₂)) :
    euclidProjRight (euclidInclRight (m₁ := m₁) v) = v := by
  ext j
  simp

@[simp]
theorem euclidProjLeft_euclidInclRight {m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₂)) :
    euclidProjLeft (euclidInclRight (m₁ := m₁) v) = 0 := by
  ext i
  simp

@[simp]
theorem euclidProjRight_euclidInclLeft {m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) :
    euclidProjRight (euclidInclLeft (m₂ := m₂) u) = 0 := by
  ext j
  simp

@[simp]
theorem euclidProjLeft_comp_euclidInclLeft {m₁ m₂ : ℕ} :
    (euclidProjLeft (m₁ := m₁) (m₂ := m₂)).comp euclidInclLeft =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m₁)) := by
  apply ContinuousLinearMap.ext
  exact euclidProjLeft_euclidInclLeft

@[simp]
theorem euclidProjRight_comp_euclidInclRight {m₁ m₂ : ℕ} :
    (euclidProjRight (m₁ := m₁) (m₂ := m₂)).comp euclidInclRight =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m₂)) := by
  apply ContinuousLinearMap.ext
  exact euclidProjRight_euclidInclRight

@[simp]
theorem euclidProjLeft_comp_euclidInclRight {m₁ m₂ : ℕ} :
    (euclidProjLeft (m₁ := m₁) (m₂ := m₂)).comp euclidInclRight = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProjLeft_euclidInclRight

@[simp]
theorem euclidProjRight_comp_euclidInclLeft {m₁ m₂ : ℕ} :
    (euclidProjRight (m₁ := m₁) (m₂ := m₂)).comp euclidInclLeft = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProjRight_euclidInclLeft

@[simp]
theorem euclidInclLeft_projLeft_add_right {m₁ m₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    euclidInclLeft (euclidProjLeft x) + euclidInclRight (euclidProjRight x) = x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Operator completeness identity for binary orthogonal block projections and inclusions on
`EuclideanSpace ℝ (Fin (m₁ + m₂))`. -/
theorem euclidInclLeft_comp_projLeft_add_right {m₁ m₂ : ℕ} :
    (euclidInclLeft (m₁ := m₁) (m₂ := m₂)).comp euclidProjLeft +
      euclidInclRight.comp euclidProjRight =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m₁ + m₂))) := by
  apply ContinuousLinearMap.ext
  exact euclidInclLeft_projLeft_add_right

/-- Binary orthogonal block decomposition of the inner product on
`EuclideanSpace ℝ (Fin (m₁ + m₂))`. -/
theorem inner_euclid_split {m₁ m₂ : ℕ} (x y : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    inner ℝ x y =
      inner ℝ (euclidProjLeft x) (euclidProjLeft y) +
        inner ℝ (euclidProjRight x) (euclidProjRight y) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_add, euclidProjLeft_apply, euclidProjRight_apply]

/-- Binary orthogonal block decomposition of the squared norm on
`EuclideanSpace ℝ (Fin (m₁ + m₂))`. -/
theorem norm_sq_euclid_split {m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₁ + m₂))) :
    ‖x‖ ^ 2 = ‖euclidProjLeft x‖ ^ 2 + ‖euclidProjRight x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_euclid_split x x

@[simp]
theorem adjoint_euclidInclLeft {m₁ m₂ : ℕ} :
    (euclidInclLeft (m₁ := m₁) (m₂ := m₂)).adjoint = euclidProjLeft := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, inner_euclid_split]
  simp

@[simp]
theorem adjoint_euclidInclRight {m₁ m₂ : ℕ} :
    (euclidInclRight (m₁ := m₁) (m₂ := m₂)).adjoint = euclidProjRight := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right, inner_euclid_split]
  simp

@[simp]
theorem adjoint_euclidProjLeft {m₁ m₂ : ℕ} :
    (euclidProjLeft (m₁ := m₁) (m₂ := m₂)).adjoint = euclidInclLeft := by
  rw [← adjoint_euclidInclLeft, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem adjoint_euclidProjRight {m₁ m₂ : ℕ} :
    (euclidProjRight (m₁ := m₁) (m₂ := m₂)).adjoint = euclidInclRight := by
  rw [← adjoint_euclidInclRight, ContinuousLinearMap.adjoint_adjoint]

/-! ### Three-way orthogonal block splitting on `EuclideanSpace` -/

/-- Orthogonal block inclusion of the $0$-th block `EuclideanSpace ℝ (Fin m₀)` into
`EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))`. -/
def euclidIncl30 {m₀ m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin m₀) →L[ℝ] EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)) :=
  (euclidInclLeft (m₁ := m₀ + m₁) (m₂ := m₂)).comp (euclidInclLeft (m₁ := m₀) (m₂ := m₁))

/-- Orthogonal block inclusion of the $1$-st block `EuclideanSpace ℝ (Fin m₁)` into
`EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))`. -/
def euclidIncl31 {m₀ m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)) :=
  (euclidInclLeft (m₁ := m₀ + m₁) (m₂ := m₂)).comp (euclidInclRight (m₁ := m₀) (m₂ := m₁))

/-- Orthogonal block inclusion of the $2$-nd block `EuclideanSpace ℝ (Fin m₂)` into
`EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))`. -/
def euclidIncl32 {m₀ m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)) :=
  euclidInclRight (m₁ := m₀ + m₁) (m₂ := m₂)

/-- Orthogonal block projection from `EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))` onto the $0$-th block
`EuclideanSpace ℝ (Fin m₀)`. -/
def euclidProj30 {m₀ m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)) →L[ℝ] EuclideanSpace ℝ (Fin m₀) :=
  (euclidProjLeft (m₁ := m₀) (m₂ := m₁)).comp (euclidProjLeft (m₁ := m₀ + m₁) (m₂ := m₂))

/-- Orthogonal block projection from `EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))` onto the $1$-st block
`EuclideanSpace ℝ (Fin m₁)`. -/
def euclidProj31 {m₀ m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)) →L[ℝ] EuclideanSpace ℝ (Fin m₁) :=
  (euclidProjRight (m₁ := m₀) (m₂ := m₁)).comp (euclidProjLeft (m₁ := m₀ + m₁) (m₂ := m₂))

/-- Orthogonal block projection from `EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))` onto the $2$-nd block
`EuclideanSpace ℝ (Fin m₂)`. -/
def euclidProj32 {m₀ m₁ m₂ : ℕ} :
    EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)) →L[ℝ] EuclideanSpace ℝ (Fin m₂) :=
  euclidProjRight (m₁ := m₀ + m₁) (m₂ := m₂)

/-- Unfolding identity for `euclidIncl30`. -/
theorem euclidIncl30_def {m₀ m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₀)) :
    euclidIncl30 (m₁ := m₁) (m₂ := m₂) v = euclidInclLeft (euclidInclLeft v) := by
  unfold euclidIncl30; rfl

/-- Unfolding identity for `euclidIncl31`. -/
theorem euclidIncl31_def {m₀ m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₁)) :
    euclidIncl31 (m₀ := m₀) (m₂ := m₂) v = euclidInclLeft (euclidInclRight v) := by
  unfold euclidIncl31; rfl

/-- Unfolding identity for `euclidIncl32`. -/
theorem euclidIncl32_def {m₀ m₁ m₂ : ℕ} (v : EuclideanSpace ℝ (Fin m₂)) :
    euclidIncl32 (m₀ := m₀) (m₁ := m₁) v = euclidInclRight v := by
  unfold euclidIncl32; rfl

/-- Unfolding identity for `euclidProj30`. -/
theorem euclidProj30_def {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) :
    euclidProj30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) x = euclidProjLeft (euclidProjLeft x) := by
  unfold euclidProj30; rfl

/-- Unfolding identity for `euclidProj31`. -/
theorem euclidProj31_def {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) :
    euclidProj31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) x = euclidProjRight (euclidProjLeft x) := by
  unfold euclidProj31; rfl

/-- Unfolding identity for `euclidProj32`. -/
theorem euclidProj32_def {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) :
    euclidProj32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) x = euclidProjRight x := by
  unfold euclidProj32; rfl

@[simp]
theorem euclidProj30_apply {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)))
    (i : Fin m₀) :
    euclidProj30 x i = x (Fin.castAdd m₂ (Fin.castAdd m₁ i)) := by
  rfl

@[simp]
theorem euclidProj31_apply {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)))
    (j : Fin m₁) :
    euclidProj31 x j = x (Fin.castAdd m₂ (Fin.natAdd m₀ j)) := by
  rfl

@[simp]
theorem euclidProj32_apply {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂)))
    (k : Fin m₂) :
    euclidProj32 x k = x (Fin.natAdd (m₀ + m₁) k) := by
  rfl

@[simp]
theorem euclidProj30_euclidIncl30 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₀)) :
    euclidProj30 (euclidIncl30 (m₁ := m₁) (m₂ := m₂) u) = u := by
  simp [euclidProj30, euclidIncl30]

@[simp]
theorem euclidProj30_euclidIncl31 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) :
    euclidProj30 (euclidIncl31 (m₀ := m₀) (m₂ := m₂) u) = 0 := by
  simp [euclidProj30, euclidIncl31]

@[simp]
theorem euclidProj30_euclidIncl32 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₂)) :
    euclidProj30 (euclidIncl32 (m₀ := m₀) (m₁ := m₁) u) = 0 := by
  simp [euclidProj30, euclidIncl32]

@[simp]
theorem euclidProj31_euclidIncl30 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₀)) :
    euclidProj31 (euclidIncl30 (m₁ := m₁) (m₂ := m₂) u) = 0 := by
  simp [euclidProj31, euclidIncl30]

@[simp]
theorem euclidProj31_euclidIncl31 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) :
    euclidProj31 (euclidIncl31 (m₀ := m₀) (m₂ := m₂) u) = u := by
  simp [euclidProj31, euclidIncl31]

@[simp]
theorem euclidProj31_euclidIncl32 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₂)) :
    euclidProj31 (euclidIncl32 (m₀ := m₀) (m₁ := m₁) u) = 0 := by
  simp [euclidProj31, euclidIncl32]

@[simp]
theorem euclidProj32_euclidIncl30 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₀)) :
    euclidProj32 (euclidIncl30 (m₁ := m₁) (m₂ := m₂) u) = 0 := by
  simp [euclidProj32, euclidIncl30]

@[simp]
theorem euclidProj32_euclidIncl31 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₁)) :
    euclidProj32 (euclidIncl31 (m₀ := m₀) (m₂ := m₂) u) = 0 := by
  simp [euclidProj32, euclidIncl31]

@[simp]
theorem euclidProj32_euclidIncl32 {m₀ m₁ m₂ : ℕ} (u : EuclideanSpace ℝ (Fin m₂)) :
    euclidProj32 (euclidIncl32 (m₀ := m₀) (m₁ := m₁) u) = u := by
  simp [euclidProj32, euclidIncl32]

@[simp]
theorem euclidProj30_comp_euclidIncl30 {m₀ m₁ m₂ : ℕ} :
    (euclidProj30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl30 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m₀)) := by
  apply ContinuousLinearMap.ext
  exact euclidProj30_euclidIncl30

@[simp]
theorem euclidProj30_comp_euclidIncl31 {m₀ m₁ m₂ : ℕ} :
    (euclidProj30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl31 = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProj30_euclidIncl31

@[simp]
theorem euclidProj30_comp_euclidIncl32 {m₀ m₁ m₂ : ℕ} :
    (euclidProj30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl32 = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProj30_euclidIncl32

@[simp]
theorem euclidProj31_comp_euclidIncl30 {m₀ m₁ m₂ : ℕ} :
    (euclidProj31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl30 = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProj31_euclidIncl30

@[simp]
theorem euclidProj31_comp_euclidIncl31 {m₀ m₁ m₂ : ℕ} :
    (euclidProj31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl31 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m₁)) := by
  apply ContinuousLinearMap.ext
  exact euclidProj31_euclidIncl31

@[simp]
theorem euclidProj31_comp_euclidIncl32 {m₀ m₁ m₂ : ℕ} :
    (euclidProj31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl32 = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProj31_euclidIncl32

@[simp]
theorem euclidProj32_comp_euclidIncl30 {m₀ m₁ m₂ : ℕ} :
    (euclidProj32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl30 = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProj32_euclidIncl30

@[simp]
theorem euclidProj32_comp_euclidIncl31 {m₀ m₁ m₂ : ℕ} :
    (euclidProj32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl31 = 0 := by
  apply ContinuousLinearMap.ext
  exact euclidProj32_euclidIncl31

@[simp]
theorem euclidProj32_comp_euclidIncl32 {m₀ m₁ m₂ : ℕ} :
    (euclidProj32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidIncl32 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m₂)) := by
  apply ContinuousLinearMap.ext
  exact euclidProj32_euclidIncl32

@[simp]
theorem euclidIncl3_proj3_sum {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) :
    euclidIncl30 (euclidProj30 x) + euclidIncl31 (euclidProj31 x) +
      euclidIncl32 (euclidProj32 x) = x := by
  simp only [euclidIncl30, euclidIncl31, euclidIncl32, euclidProj30, euclidProj31,
    euclidProj32, ContinuousLinearMap.comp_apply, ← map_add, euclidInclLeft_projLeft_add_right]

/-- Operator completeness identity for the three-way orthogonal block decomposition on
`EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))`. -/
theorem euclidIncl3_comp_proj3_sum {m₀ m₁ m₂ : ℕ} :
    (euclidIncl30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp euclidProj30 +
      euclidIncl31.comp euclidProj31 + euclidIncl32.comp euclidProj32 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) := by
  apply ContinuousLinearMap.ext
  exact euclidIncl3_proj3_sum

@[simp]
theorem adjoint_euclidIncl30 {m₀ m₁ m₂ : ℕ} :
    (euclidIncl30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint = euclidProj30 := by
  rw [euclidIncl30, euclidProj30, ContinuousLinearMap.adjoint_comp, adjoint_euclidInclLeft,
    adjoint_euclidInclLeft]

@[simp]
theorem adjoint_euclidIncl31 {m₀ m₁ m₂ : ℕ} :
    (euclidIncl31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint = euclidProj31 := by
  rw [euclidIncl31, euclidProj31, ContinuousLinearMap.adjoint_comp, adjoint_euclidInclRight,
    adjoint_euclidInclLeft]

@[simp]
theorem adjoint_euclidIncl32 {m₀ m₁ m₂ : ℕ} :
    (euclidIncl32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint = euclidProj32 :=
  adjoint_euclidInclRight

@[simp]
theorem adjoint_euclidProj30 {m₀ m₁ m₂ : ℕ} :
    (euclidProj30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint = euclidIncl30 := by
  rw [← adjoint_euclidIncl30, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem adjoint_euclidProj31 {m₀ m₁ m₂ : ℕ} :
    (euclidProj31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint = euclidIncl31 := by
  rw [← adjoint_euclidIncl31, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem adjoint_euclidProj32 {m₀ m₁ m₂ : ℕ} :
    (euclidProj32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint = euclidIncl32 := by
  rw [← adjoint_euclidIncl32, ContinuousLinearMap.adjoint_adjoint]

/-- Three-way orthogonal block decomposition of the inner product on
`EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))`. -/
theorem inner_euclid_split3 {m₀ m₁ m₂ : ℕ} (x y : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) :
    inner ℝ x y =
      inner ℝ (euclidProj30 x) (euclidProj30 y) +
        inner ℝ (euclidProj31 x) (euclidProj31 y) +
        inner ℝ (euclidProj32 x) (euclidProj32 y) := by
  rw [inner_euclid_split x y, inner_euclid_split (euclidProjLeft x) (euclidProjLeft y)]
  rfl

/-- Three-way orthogonal block decomposition of the squared norm on
`EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))`. -/
theorem norm_sq_euclid_split3 {m₀ m₁ m₂ : ℕ} (x : EuclideanSpace ℝ (Fin (m₀ + m₁ + m₂))) :
    ‖x‖ ^ 2 = ‖euclidProj30 x‖ ^ 2 + ‖euclidProj31 x‖ ^ 2 + ‖euclidProj32 x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact inner_euclid_split3 x x

/-! ### Three-way orthogonal block splitting lifted to `IntervalL2` -/

/-- Lifted $0$-th block inclusion $L_2^{m_0}[a, b] \to L_2^{m_0 + m_1 + m_2}[a, b]$. -/
def IntervalL2.incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    IntervalL2 a b m₀ →L[ℝ] IntervalL2 a b (m₀ + m₁ + m₂) :=
  (euclidIncl30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Lifted $1$-st block inclusion $L_2^{m_1}[a, b] \to L_2^{m_0 + m_1 + m_2}[a, b]$. -/
def IntervalL2.incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    IntervalL2 a b m₁ →L[ℝ] IntervalL2 a b (m₀ + m₁ + m₂) :=
  (euclidIncl31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Lifted $2$-nd block inclusion $L_2^{m_2}[a, b] \to L_2^{m_0 + m_1 + m_2}[a, b]$. -/
def IntervalL2.incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    IntervalL2 a b m₂ →L[ℝ] IntervalL2 a b (m₀ + m₁ + m₂) :=
  (euclidIncl32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Lifted $0$-th block projection $L_2^{m_0 + m_1 + m_2}[a, b] \to L_2^{m_0}[a, b]$. -/
def IntervalL2.proj30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    IntervalL2 a b (m₀ + m₁ + m₂) →L[ℝ] IntervalL2 a b m₀ :=
  (euclidProj30 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Lifted $1$-st block projection $L_2^{m_0 + m_1 + m_2}[a, b] \to L_2^{m_1}[a, b]$. -/
def IntervalL2.proj31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    IntervalL2 a b (m₀ + m₁ + m₂) →L[ℝ] IntervalL2 a b m₁ :=
  (euclidProj31 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Lifted $2$-nd block projection $L_2^{m_0 + m_1 + m_2}[a, b] \to L_2^{m_2}[a, b]$. -/
def IntervalL2.proj32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    IntervalL2 a b (m₀ + m₁ + m₂) →L[ℝ] IntervalL2 a b m₂ :=
  (euclidProj32 (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Almost-everywhere evaluation of `IntervalL2.incl30` on `(a, b)`. -/
theorem IntervalL2.coeFn_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₀) :
    (IntervalL2.incl30 (m₁ := m₁) (m₂ := m₂) u : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ euclidIncl30 (u s) :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- Almost-everywhere evaluation of `IntervalL2.incl31` on `(a, b)`. -/
theorem IntervalL2.coeFn_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₁) :
    (IntervalL2.incl31 (m₀ := m₀) (m₂ := m₂) u : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ euclidIncl31 (u s) :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- Almost-everywhere evaluation of `IntervalL2.incl32` on `(a, b)`. -/
theorem IntervalL2.coeFn_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₂) :
    (IntervalL2.incl32 (m₀ := m₀) (m₁ := m₁) u : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ euclidIncl32 (u s) :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- Almost-everywhere evaluation of `IntervalL2.proj30` on `(a, b)`. -/
theorem IntervalL2.coeFn_proj30 {a b : ℝ} {m₀ m₁ m₂ : ℕ}
    (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    (IntervalL2.proj30 u : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ euclidProj30 (u s) :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- Almost-everywhere evaluation of `IntervalL2.proj31` on `(a, b)`. -/
theorem IntervalL2.coeFn_proj31 {a b : ℝ} {m₀ m₁ m₂ : ℕ}
    (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    (IntervalL2.proj31 u : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ euclidProj31 (u s) :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- Almost-everywhere evaluation of `IntervalL2.proj32` on `(a, b)`. -/
theorem IntervalL2.coeFn_proj32 {a b : ℝ} {m₀ m₁ m₂ : ℕ}
    (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    (IntervalL2.proj32 u : ℝ → _) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ euclidProj32 (u s) :=
  ContinuousLinearMap.coeFn_compLpL _ u

@[simp]
theorem IntervalL2.proj30_comp_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj30 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl30 = ContinuousLinearMap.id ℝ (IntervalL2 a b m₀) := by
  simp [IntervalL2.proj30, IntervalL2.incl30, compLpL_comp, compLpL_id]

@[simp]
theorem IntervalL2.proj30_comp_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj30 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl31 = 0 := by
  simp [IntervalL2.proj30, IntervalL2.incl31, compLpL_comp, compLpL_zero]

@[simp]
theorem IntervalL2.proj30_comp_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj30 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl32 = 0 := by
  simp [IntervalL2.proj30, IntervalL2.incl32, compLpL_comp, compLpL_zero]

@[simp]
theorem IntervalL2.proj31_comp_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj31 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl30 = 0 := by
  simp [IntervalL2.proj31, IntervalL2.incl30, compLpL_comp, compLpL_zero]

@[simp]
theorem IntervalL2.proj31_comp_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj31 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl31 = ContinuousLinearMap.id ℝ (IntervalL2 a b m₁) := by
  simp [IntervalL2.proj31, IntervalL2.incl31, compLpL_comp, compLpL_id]

@[simp]
theorem IntervalL2.proj31_comp_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj31 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl32 = 0 := by
  simp [IntervalL2.proj31, IntervalL2.incl32, compLpL_comp, compLpL_zero]

@[simp]
theorem IntervalL2.proj32_comp_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj32 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl30 = 0 := by
  simp [IntervalL2.proj32, IntervalL2.incl30, compLpL_comp, compLpL_zero]

@[simp]
theorem IntervalL2.proj32_comp_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj32 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl31 = 0 := by
  simp [IntervalL2.proj32, IntervalL2.incl31, compLpL_comp, compLpL_zero]

@[simp]
theorem IntervalL2.proj32_comp_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj32 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.incl32 = ContinuousLinearMap.id ℝ (IntervalL2 a b m₂) := by
  simp [IntervalL2.proj32, IntervalL2.incl32, compLpL_comp, compLpL_id]

@[simp]
theorem IntervalL2.proj30_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₀) :
    IntervalL2.proj30 (IntervalL2.incl30 (m₁ := m₁) (m₂ := m₂) u) = u :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj30_comp_incl30) u

@[simp]
theorem IntervalL2.proj30_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₁) :
    IntervalL2.proj30 (IntervalL2.incl31 (m₀ := m₀) (m₂ := m₂) u) = 0 :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj30_comp_incl31) u

@[simp]
theorem IntervalL2.proj30_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₂) :
    IntervalL2.proj30 (IntervalL2.incl32 (m₀ := m₀) (m₁ := m₁) u) = 0 :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj30_comp_incl32) u

@[simp]
theorem IntervalL2.proj31_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₀) :
    IntervalL2.proj31 (IntervalL2.incl30 (m₁ := m₁) (m₂ := m₂) u) = 0 :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj31_comp_incl30) u

@[simp]
theorem IntervalL2.proj31_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₁) :
    IntervalL2.proj31 (IntervalL2.incl31 (m₀ := m₀) (m₂ := m₂) u) = u :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj31_comp_incl31) u

@[simp]
theorem IntervalL2.proj31_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₂) :
    IntervalL2.proj31 (IntervalL2.incl32 (m₀ := m₀) (m₁ := m₁) u) = 0 :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj31_comp_incl32) u

@[simp]
theorem IntervalL2.proj32_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₀) :
    IntervalL2.proj32 (IntervalL2.incl30 (m₁ := m₁) (m₂ := m₂) u) = 0 :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj32_comp_incl30) u

@[simp]
theorem IntervalL2.proj32_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₁) :
    IntervalL2.proj32 (IntervalL2.incl31 (m₀ := m₀) (m₂ := m₂) u) = 0 :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj32_comp_incl31) u

@[simp]
theorem IntervalL2.proj32_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} (u : IntervalL2 a b m₂) :
    IntervalL2.proj32 (IntervalL2.incl32 (m₀ := m₀) (m₁ := m₁) u) = u :=
  congrFun (congrArg DFunLike.coe IntervalL2.proj32_comp_incl32) u

/-- Operator completeness identity for the three-way orthogonal block decomposition on
`IntervalL2 a b (m₀ + m₁ + m₂)`. -/
theorem IntervalL2.incl3_comp_proj3_sum {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.incl30 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).comp
      IntervalL2.proj30 +
      IntervalL2.incl31.comp IntervalL2.proj31 +
      IntervalL2.incl32.comp IntervalL2.proj32 =
      ContinuousLinearMap.id ℝ (IntervalL2 a b (m₀ + m₁ + m₂)) := by
  simp only [IntervalL2.incl30, IntervalL2.incl31, IntervalL2.incl32, IntervalL2.proj30,
    IntervalL2.proj31, IntervalL2.proj32, compLpL_comp, ← ContinuousLinearMap.add_compLpL,
    euclidIncl3_comp_proj3_sum, compLpL_id]

@[simp]
theorem IntervalL2.incl3_proj3_sum {a b : ℝ} {m₀ m₁ m₂ : ℕ}
    (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    IntervalL2.incl30 (IntervalL2.proj30 u) +
      IntervalL2.incl31 (IntervalL2.proj31 u) +
      IntervalL2.incl32 (IntervalL2.proj32 u) = u :=
  congrFun (congrArg DFunLike.coe IntervalL2.incl3_comp_proj3_sum) u

@[simp]
theorem IntervalL2.adjoint_incl30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.incl30 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint =
      IntervalL2.proj30 := by
  rw [IntervalL2.incl30, IntervalL2.proj30, adjoint_compLpL_two, adjoint_euclidIncl30]

@[simp]
theorem IntervalL2.adjoint_incl31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.incl31 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint =
      IntervalL2.proj31 := by
  rw [IntervalL2.incl31, IntervalL2.proj31, adjoint_compLpL_two, adjoint_euclidIncl31]

@[simp]
theorem IntervalL2.adjoint_incl32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.incl32 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint =
      IntervalL2.proj32 := by
  rw [IntervalL2.incl32, IntervalL2.proj32, adjoint_compLpL_two, adjoint_euclidIncl32]

@[simp]
theorem IntervalL2.adjoint_proj30 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj30 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint =
      IntervalL2.incl30 := by
  rw [← IntervalL2.adjoint_incl30, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem IntervalL2.adjoint_proj31 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj31 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint =
      IntervalL2.incl31 := by
  rw [← IntervalL2.adjoint_incl31, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem IntervalL2.adjoint_proj32 {a b : ℝ} {m₀ m₁ m₂ : ℕ} :
    (IntervalL2.proj32 (a := a) (b := b) (m₀ := m₀) (m₁ := m₁) (m₂ := m₂)).adjoint =
      IntervalL2.incl32 := by
  rw [← IntervalL2.adjoint_incl32, ContinuousLinearMap.adjoint_adjoint]

/-- Three-way orthogonal block decomposition of the $L_2$ inner product on
`IntervalL2 a b (m₀ + m₁ + m₂)`. -/
theorem IntervalL2.inner_split3 {a b : ℝ} {m₀ m₁ m₂ : ℕ}
    (u v : IntervalL2 a b (m₀ + m₁ + m₂)) :
    inner ℝ u v =
      inner ℝ (IntervalL2.proj30 u) (IntervalL2.proj30 v) +
        inner ℝ (IntervalL2.proj31 u) (IntervalL2.proj31 v) +
        inner ℝ (IntervalL2.proj32 u) (IntervalL2.proj32 v) := by
  calc
    inner ℝ u v =
        inner ℝ u (IntervalL2.incl30 (IntervalL2.proj30 v) +
          IntervalL2.incl31 (IntervalL2.proj31 v) +
          IntervalL2.incl32 (IntervalL2.proj32 v)) := by
      rw [IntervalL2.incl3_proj3_sum]
    _ = inner ℝ u (IntervalL2.incl30 (IntervalL2.proj30 v)) +
          inner ℝ u (IntervalL2.incl31 (IntervalL2.proj31 v)) +
          inner ℝ u (IntervalL2.incl32 (IntervalL2.proj32 v)) := by
      rw [inner_add_right, inner_add_right]
    _ = inner ℝ (IntervalL2.proj30 u) (IntervalL2.proj30 v) +
          inner ℝ (IntervalL2.proj31 u) (IntervalL2.proj31 v) +
          inner ℝ (IntervalL2.proj32 u) (IntervalL2.proj32 v) := by
      rw [← IntervalL2.adjoint_proj30, ← IntervalL2.adjoint_proj31,
        ← IntervalL2.adjoint_proj32, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

/-- Three-way orthogonal block decomposition of the squared $L_2$ norm on
`IntervalL2 a b (m₀ + m₁ + m₂)`. -/
theorem IntervalL2.norm_sq_split3 {a b : ℝ} {m₀ m₁ m₂ : ℕ}
    (u : IntervalL2 a b (m₀ + m₁ + m₂)) :
    ‖u‖ ^ 2 =
      ‖IntervalL2.proj30 u‖ ^ 2 + ‖IntervalL2.proj31 u‖ ^ 2 +
        ‖IntervalL2.proj32 u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  exact IntervalL2.inner_split3 u u

end Papers.arxiv_2212_08119
