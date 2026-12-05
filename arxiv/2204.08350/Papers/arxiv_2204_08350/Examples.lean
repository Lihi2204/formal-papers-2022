module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Equivalences
public import Papers.arxiv_2204_08350.Realization
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Concrete Simplicial Vector-Field Realizations: Guckenheimer–Holmes and Lorenz–Sel'kov

Formalization of the two concrete higher-order dynamical system realizations in Appendix B of
`arXiv:2204.08350v1` ("Exempla bonissima"), proved under standard Lean axioms on top of
`Papers.arxiv_2204_08350.Equivalences` and `Papers.arxiv_2204_08350.Realization`:

1. **Guckenheimer–Holmes cycle on the full tetrahedron (`dssc.tex:1699-1740`)**:
   Lexicographic edge (`Fin 6`) and triangle (`Fin 4`) bases on
   `tetrahedronComplex := (⊤ : AbstractSimplicialComplex (Fin 4))`, `6 × 4` boundary matrix
   `ghBoundaryMatrix` of rank `3` with kernel spanned by `(1, -1, 1, -1)ᵀ`, `(3, 0, 4)`-vector
   field `guckenheimerHolmes4D`, inverse pair `ghMinvMatrix` and `ghMMatrix`, exact Moore–Penrose
   realization `downCoupling tetrahedronComplex 2 (ghInputMap μ a b c) = ghSimplicialTarget μ a b c`
   with `F₂^↓(y) = Aᵀ G(A y)` (`A = B₂⁺`), linear conjugacy, smoothness, and conservation of the
   fourth coordinate along ODE trajectories.
2. **Lorenz–Sel'kov `(3, 2, 5)`-system on `diamondComplex` (`dssc.tex:1741-1832`)**:
   `4 × 5` and `5 × 2` boundary matrices `lsB1Matrix` and `lsB2Matrix`, Hodge ranks `(3, 2, 5)`
   with `harmonicSpace = ⊥`, block vector fields `lorenzSelkovVectorField` and
   `lorenzClassicalSelkovVectorField`, printed inverse pair `lsPrintedMinv` and `lsPrintedM`,
   genuine-carrier counterexamples `lorenzSelkov_printed_not_simplicialCoupling` and
   `lorenzClassicalSelkov_printed_not_simplicialCoupling` refuting the row-stacked printed matrix,
   and sharp transposed repair `lorenzSelkov_transposed_realization` (`lsPrintedMinvᵀ`,
   `lsPrintedMᵀ`) realizing the conjugated system identically via smooth Moore–Penrose maps.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped InnerProductSpace Matrix

/-! ### 1. Internal coordinate-isometry and Euclidean-matrix helpers -/

section CoordHelpers

private def chainFinIsometryEquiv {ι : Type*} {K : AbstractSimplicialComplex ι} {d n : ℕ}
    (e : K.RealizationCell d ≃ Fin n) : K.HilbertChain d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ x (e.symm i)
  invFun v :=
    let : Finite (K.RealizationCell d) := Finite.of_equiv (Fin n) e.symm
    ⟨fun c ↦ v (e c), Memℓp.all _⟩
  left_inv x := by ext c; simp
  right_inv v := PiLp.ext fun i ↦ by simp
  map_add' _ _ := PiLp.ext fun _ ↦ rfl
  map_smul' _ _ := PiLp.ext fun _ ↦ rfl
  norm_map' x := by
    let := Fintype.ofEquiv (Fin n) e.symm
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    exact Fintype.sum_equiv e.symm (fun i : Fin n ↦ ‖x (e.symm i)‖ ^ 2)
      (fun c : K.RealizationCell d ↦ ⟪x c, x c⟫_ℝ) fun i ↦
        (real_inner_self_eq_norm_sq (x (e.symm i))).symm

private theorem chainFinIsometryEquiv_hilbertBasis {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d n : ℕ} (e : K.RealizationCell d ≃ Fin n) (j : Fin n) :
    chainFinIsometryEquiv e (K.hilbertBasis d (e.symm j)) = EuclideanSpace.single j 1 := by
  refine PiLp.ext fun i ↦ ?_; rw [PiLp.single_apply]
  change K.hilbertBasis d (e.symm j) (e.symm i) = if i = j then 1 else 0
  split_ifs with hij
  · subst hij; exact K.hilbertBasis_apply_self d _
  · exact K.hilbertBasis_apply_of_ne d fun h ↦ hij (e.symm.injective h)

private theorem chainFinIsometryEquiv_symm_single {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d n : ℕ} (e : K.RealizationCell d ≃ Fin n) (j : Fin n) :
    (chainFinIsometryEquiv e).symm (EuclideanSpace.single j 1) = K.hilbertBasis d (e.symm j) :=
  (chainFinIsometryEquiv e).injective
    (by rw [(chainFinIsometryEquiv e).apply_symm_apply, chainFinIsometryEquiv_hilbertBasis])

private theorem toEuclideanLin_conj_eq_of_basis {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d m n : ℕ}
    (em : K.RealizationCell d ≃ Fin m) (en : K.RealizationCell (d + 1) ≃ Fin n)
    (L : K.HilbertChain (d + 1) →L[ℝ] K.HilbertChain d) (A : Matrix (Fin m) (Fin n) ℝ)
    (hbasis : ∀ j : Fin n, chainFinIsometryEquiv em (L (K.hilbertBasis (d + 1) (en.symm j))) =
      A.toEuclideanLin (EuclideanSpace.single j 1))
    (x : K.HilbertChain (d + 1)) :
    chainFinIsometryEquiv em (L x) = A.toEuclideanLin (chainFinIsometryEquiv en x) := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (chainFinIsometryEquiv em).toLinearEquiv.toLinearMap.comp
      (L.toLinearMap.comp (chainFinIsometryEquiv en).symm.toLinearEquiv.toLinearMap)
  have hf : f = A.toEuclideanLin := by
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext; intro j
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simpa [f, chainFinIsometryEquiv_symm_single] using hbasis j
  simpa [f] using LinearMap.congr_fun hf (chainFinIsometryEquiv en x)

private theorem adjoint_conj_eq_transpose {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {m n : ℕ} (em : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (en : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (L : V →L[ℝ] W) (A : Matrix (Fin m) (Fin n) ℝ)
    (hL : ∀ x : V, em (L x) = A.toEuclideanLin (en x)) (y : W) :
    en (ContinuousLinearMap.adjoint L y) = Aᵀ.toEuclideanLin (em y) := by
  apply ext_inner_right ℝ; intro v
  calc ⟪en (ContinuousLinearMap.adjoint L y), v⟫_ℝ
      = ⟪en (ContinuousLinearMap.adjoint L y), en (en.symm v)⟫_ℝ := by rw [en.apply_symm_apply]
    _ = ⟪ContinuousLinearMap.adjoint L y, en.symm v⟫_ℝ := en.inner_map_map _ _
    _ = ⟪y, L (en.symm v)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left L (en.symm v) y
    _ = ⟪em y, em (L (en.symm v))⟫_ℝ := (em.inner_map_map _ _).symm
    _ = ⟪em y, A.toEuclideanLin v⟫_ℝ := by rw [hL (en.symm v), en.apply_symm_apply]
    _ = ⟪Aᵀ.toEuclideanLin (em y), v⟫_ℝ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private def matrixPairCLE {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) ℝ)
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofLinearMap M.toEuclideanLin Minv.toEuclideanLin
      (by rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, h1, Matrix.toLin_one])
      (by rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, h2,
        Matrix.toLin_one]))

private theorem euclidean_eq_sum_single {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    y = ∑ j : Fin n, y j • EuclideanSpace.single j 1 :=
  PiLp.ext fun i ↦ by simp [Pi.single_apply]
private theorem contDiff_toLp_fin {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ ⊤ (fun u ↦ f u i)) :
    ContDiff ℝ ⊤ (fun u ↦ (WithLp.toLp 2 (f u) : EuclideanSpace ℝ (Fin n))) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr hf)
private theorem abn325_ofLp (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 5)) :
    (abnBlockVectorField (by decide : 3 + 2 ≤ 5) H₁ H₂ v).ofLp =
      ![H₁ (WithLp.toLp 2 ![v 0, v 1, v 2]) 0, H₁ (WithLp.toLp 2 ![v 0, v 1, v 2]) 1,
        H₁ (WithLp.toLp 2 ![v 0, v 1, v 2]) 2, H₂ (WithLp.toLp 2 ![v 3, v 4]) 0,
        H₂ (WithLp.toLp 2 ![v 3, v 4]) 1] := by
  ext i; change abnBlockVectorField (by decide : 3 + 2 ≤ 5) H₁ H₂ v i = _
  rw [abnBlockVectorField_apply, finThreeBlockEquiv_apply,
    show ((finThreeBlockEquiv (by decide : 3 + 2 ≤ 5)).symm v).1 =
      WithLp.toLp 2 ![v 0, v 1, v 2] from
      PiLp.ext fun k ↦ by rw [finThreeBlockEquiv_symm_fst_apply]; fin_cases k <;> rfl,
    show ((finThreeBlockEquiv (by decide : 3 + 2 ≤ 5)).symm v).2.1 =
      WithLp.toLp 2 ![v 3, v 4] from
      PiLp.ext fun k ↦ by rw [finThreeBlockEquiv_symm_snd_fst_apply]; fin_cases k <;> rfl]
  fin_cases i <;> simp
private theorem ker_boundaryDown_succ_eq {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (d : ℕ) :
    LinearMap.ker (boundaryDown K (d + 1)).toLinearMap =
      LinearMap.ker (boundaryUp K d).toLinearMap :=
  congrArg (fun T ↦ LinearMap.ker T.toLinearMap) (boundaryDown_succ K d)
private theorem adjoint_boundaryUp_mem_range_down {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (d : ℕ)
    (y : K.HilbertChain d) :
    ContinuousLinearMap.adjoint (boundaryUp K d) y ∈
      LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown K (d + 1))).toLinearMap := by
  rw [congrArg (fun T ↦ LinearMap.range (ContinuousLinearMap.adjoint T).toLinearMap)
    (boundaryDown_succ K d)]; exact LinearMap.mem_range_self _ y

end CoordHelpers

/-! ### 2. Full tetrahedron complex, lexicographic bases, and boundary matrix -/

section TetrahedronBoundary

/-- Full all-to-all simplicial complex on `4` vertices (`Fin 4`). -/
abbrev tetrahedronComplex : AbstractSimplicialComplex (Fin 4) := ⊤

/-- The full tetrahedron complex on `Fin 4` has finitely many faces. -/
theorem finite_face_tetrahedronComplex : Finite (TauCeti.SetLike.Face tetrahedronComplex) :=
  inferInstance

private abbrev TetraCell := tetrahedronComplex.RealizationCell
private def tetraE0 : TetraCell 1 := ⟨⟨{0, 1}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraE1 : TetraCell 1 := ⟨⟨{0, 2}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraE2 : TetraCell 1 := ⟨⟨{0, 3}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraE3 : TetraCell 1 := ⟨⟨{1, 2}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraE4 : TetraCell 1 := ⟨⟨{1, 3}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraE5 : TetraCell 1 := ⟨⟨{2, 3}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraT0 : TetraCell 2 := ⟨⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraT1 : TetraCell 2 := ⟨⟨{0, 1, 3}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraT2 : TetraCell 2 := ⟨⟨{0, 2, 3}, Finset.insert_nonempty _ _⟩, by decide⟩
private def tetraT3 : TetraCell 2 := ⟨⟨{1, 2, 3}, Finset.insert_nonempty _ _⟩, by decide⟩

private def tetraEdgeIdx (σ : Finset (Fin 4)) : Fin 6 :=
  if σ = {0, 1} then 0 else if σ = {0, 2} then 1 else if σ = {0, 3} then 2
  else if σ = {1, 2} then 3 else if σ = {1, 3} then 4 else 5

/-- Lexicographic enumeration `tetrahedronComplex.RealizationCell 1 ≃ Fin 6` of the six edges. -/
def tetrahedronEdgeEquiv : tetrahedronComplex.RealizationCell 1 ≃ Fin 6 where
  toFun c := tetraEdgeIdx c.1.1
  invFun | 0 => tetraE0 | 1 => tetraE1 | 2 => tetraE2 | 3 => tetraE3 | 4 => tetraE4 | 5 => tetraE5
  left_inv c := by
    rcases c with ⟨⟨σ, _⟩, hcard⟩
    have hc := (by decide : ∀ s : Finset (Fin 4), s.card = 2 →
      s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3} ∨ s = {1, 2} ∨ s = {1, 3} ∨ s = {2, 3}) σ hcard
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show tetraEdgeIdx {0, 1} = 0 from by decide]; rfl
    · rw [show tetraEdgeIdx {0, 2} = 1 from by decide]; rfl
    · rw [show tetraEdgeIdx {0, 3} = 2 from by decide]; rfl
    · rw [show tetraEdgeIdx {1, 2} = 3 from by decide]; rfl
    · rw [show tetraEdgeIdx {1, 3} = 4 from by decide]; rfl
    · rw [show tetraEdgeIdx {2, 3} = 5 from by decide]; rfl
  right_inv i := by
    fin_cases i <;> dsimp only [tetraEdgeIdx, tetraE0, tetraE1, tetraE2, tetraE3, tetraE4, tetraE5]
      <;> decide

private def tetraTriIdx (σ : Finset (Fin 4)) : Fin 4 :=
  if σ = {0, 1, 2} then 0 else if σ = {0, 1, 3} then 1 else if σ = {0, 2, 3} then 2 else 3

/-- Lexicographic enumeration `tetrahedronComplex.RealizationCell 2 ≃ Fin 4` of the triangles. -/
def tetrahedronTriangleEquiv : tetrahedronComplex.RealizationCell 2 ≃ Fin 4 where
  toFun c := tetraTriIdx c.1.1
  invFun | 0 => tetraT0 | 1 => tetraT1 | 2 => tetraT2 | 3 => tetraT3
  left_inv c := by
    rcases c with ⟨⟨σ, _⟩, hcard⟩
    have hc := (by decide : ∀ s : Finset (Fin 4), s.card = 3 →
      s = {0, 1, 2} ∨ s = {0, 1, 3} ∨ s = {0, 2, 3} ∨ s = {1, 2, 3}) σ hcard
    rcases hc with rfl | rfl | rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show tetraTriIdx {0, 1, 2} = 0 from by decide]; rfl
    · rw [show tetraTriIdx {0, 1, 3} = 1 from by decide]; rfl
    · rw [show tetraTriIdx {0, 2, 3} = 2 from by decide]; rfl
    · rw [show tetraTriIdx {1, 2, 3} = 3 from by decide]; rfl
  right_inv i := by
    fin_cases i <;> dsimp only [tetraTriIdx, tetraT0, tetraT1, tetraT2, tetraT3] <;> decide

/-- Isometric coordinate equivalence `tetrahedronComplex.HilbertChain 1 ≃ₗᵢ[ℝ] ℝ⁶`. -/
def tetrahedronChain1Equiv : tetrahedronComplex.HilbertChain 1 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
  chainFinIsometryEquiv tetrahedronEdgeEquiv
/-- Coordinate evaluation of `tetrahedronChain1Equiv`. -/
@[simp, grind =] theorem tetrahedronChain1Equiv_apply
    (x : tetrahedronComplex.HilbertChain 1) (i : Fin 6) :
    tetrahedronChain1Equiv x i = x (tetrahedronEdgeEquiv.symm i) := by rfl
/-- Inverse evaluation of `tetrahedronChain1Equiv`. -/
@[simp, grind =] theorem tetrahedronChain1Equiv_symm_apply
    (v : EuclideanSpace ℝ (Fin 6)) (e : tetrahedronComplex.RealizationCell 1) :
    tetrahedronChain1Equiv.symm v e = v (tetrahedronEdgeEquiv e) := by rfl

/-- Isometric coordinate equivalence `tetrahedronComplex.HilbertChain 2 ≃ₗᵢ[ℝ] ℝ⁴`. -/
def tetrahedronChain2Equiv : tetrahedronComplex.HilbertChain 2 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  chainFinIsometryEquiv tetrahedronTriangleEquiv
/-- Coordinate evaluation of `tetrahedronChain2Equiv`. -/
@[simp, grind =] theorem tetrahedronChain2Equiv_apply
    (x : tetrahedronComplex.HilbertChain 2) (i : Fin 4) :
    tetrahedronChain2Equiv x i = x (tetrahedronTriangleEquiv.symm i) := by rfl
/-- Inverse evaluation of `tetrahedronChain2Equiv`. -/
@[simp, grind =] theorem tetrahedronChain2Equiv_symm_apply
    (v : EuclideanSpace ℝ (Fin 4)) (t : tetrahedronComplex.RealizationCell 2) :
    tetrahedronChain2Equiv.symm v t = v (tetrahedronTriangleEquiv t) := by rfl

/-- Explicit `6 × 4` triangle-to-edge boundary matrix `B₂` on the full tetrahedron. -/
def ghBoundaryMatrix : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of fun i : Fin 6 ↦ match i with
    | 0 => ![(1 : ℝ), 1, 0, 0] | 1 => ![(-1 : ℝ), 0, 1, 0] | 2 => ![(0 : ℝ), -1, -1, 0]
    | 3 => ![(1 : ℝ), 0, 0, 1] | 4 => ![(0 : ℝ), 1, 0, -1] | 5 => ![(0 : ℝ), 0, 1, 1]
/-- Definitional unfolding of `ghBoundaryMatrix`. -/
theorem ghBoundaryMatrix_def : ghBoundaryMatrix = Matrix.of fun i : Fin 6 ↦ match i with
    | 0 => ![(1 : ℝ), 1, 0, 0] | 1 => ![(-1 : ℝ), 0, 1, 0] | 2 => ![(0 : ℝ), -1, -1, 0]
    | 3 => ![(1 : ℝ), 0, 0, 1] | 4 => ![(0 : ℝ), 1, 0, -1] | 5 => ![(0 : ℝ), 0, 1, 1] := by rfl
/-- Entry evaluation of `ghBoundaryMatrix`. -/
@[simp, grind =] theorem ghBoundaryMatrix_apply (i : Fin 6) (j : Fin 4) :
    ghBoundaryMatrix i j = (match i with
      | 0 => ![(1 : ℝ), 1, 0, 0] | 1 => ![(-1 : ℝ), 0, 1, 0] | 2 => ![(0 : ℝ), -1, -1, 0]
      | 3 => ![(1 : ℝ), 0, 0, 1] | 4 => ![(0 : ℝ), 1, 0, -1] | 5 => ![(0 : ℝ), 0, 1, 1]) j := by
  rfl

private theorem boundaryUp_tetra_basis (t : tetrahedronComplex.RealizationCell 2)
    {a b d : Fin 4} {k0 k1 k2 : Fin 6} (hab : a < b) (hbd : b < d) (ht : t.1.1 = {a, b, d})
    (h0 : (tetrahedronEdgeEquiv.symm k0).1.1 = {b, d})
    (h1 : (tetrahedronEdgeEquiv.symm k1).1.1 = {a, d})
    (h2 : (tetrahedronEdgeEquiv.symm k2).1.1 = {a, b}) :
    chainFinIsometryEquiv tetrahedronEdgeEquiv
        (boundaryUp tetrahedronComplex 1 (tetrahedronComplex.hilbertBasis 2 t)) =
      EuclideanSpace.single k2 1 - EuclideanSpace.single k1 1 + EuclideanSpace.single k0 1 := by
  have hf := face_triple_fin4 t hab hbd ht
  rw [boundaryUp_hilbertBasis, Fin.sum_univ_three, RealizationCell.ext (hf.1.trans h0.symm),
    RealizationCell.ext (hf.2.1.trans h1.symm), RealizationCell.ext (hf.2.2.trans h2.symm)]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two, sq,
    neg_one_mul, neg_neg, map_add, map_neg, chainFinIsometryEquiv_hilbertBasis]; abel

/-- Coordinate representation of `boundaryUp tetrahedronComplex 1` via `ghBoundaryMatrix`. -/
theorem tetrahedron_boundaryUp_one_eq (x : tetrahedronComplex.HilbertChain 2) :
    tetrahedronChain1Equiv (boundaryUp tetrahedronComplex 1 x) =
      ghBoundaryMatrix.toEuclideanLin (tetrahedronChain2Equiv x) :=
  toEuclideanLin_conj_eq_of_basis tetrahedronEdgeEquiv tetrahedronTriangleEquiv
    (boundaryUp tetrahedronComplex 1) ghBoundaryMatrix (fun
    | 0 => by rw [show tetrahedronTriangleEquiv.symm 0 = tetraT0 from rfl,
                boundaryUp_tetra_basis tetraT0 (k0 := 3) (k1 := 1) (k2 := 0)
                  (by decide) (by decide) rfl rfl rfl rfl]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 1 => by rw [show tetrahedronTriangleEquiv.symm 1 = tetraT1 from rfl,
                boundaryUp_tetra_basis tetraT1 (k0 := 4) (k1 := 2) (k2 := 0)
                  (by decide) (by decide) rfl rfl rfl rfl]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 2 => by rw [show tetrahedronTriangleEquiv.symm 2 = tetraT2 from rfl,
                boundaryUp_tetra_basis tetraT2 (k0 := 5) (k1 := 2) (k2 := 1)
                  (by decide) (by decide) rfl rfl rfl rfl]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 3 => by rw [show tetrahedronTriangleEquiv.symm 3 = tetraT3 from rfl,
                boundaryUp_tetra_basis tetraT3 (k0 := 5) (k1 := 4) (k2 := 3)
                  (by decide) (by decide) rfl rfl rfl rfl]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]) x

/-- Coordinate representation of `boundaryDown tetrahedronComplex 2` via `ghBoundaryMatrix`. -/
theorem tetrahedron_boundaryDown_two_eq (x : tetrahedronComplex.HilbertChain 2) :
    tetrahedronChain1Equiv (boundaryDown tetrahedronComplex 2 x) =
      ghBoundaryMatrix.toEuclideanLin (tetrahedronChain2Equiv x) :=
  (congrArg (fun y ↦ tetrahedronChain1Equiv y)
    (DFunLike.congr_fun (boundaryDown_succ tetrahedronComplex 1) x)).trans
    (tetrahedron_boundaryUp_one_eq x)

/-- Coordinate representation of `(boundaryUp tetrahedronComplex 1)*` via `ghBoundaryMatrixᵀ`. -/
theorem tetrahedron_adjoint_boundaryUp_one_eq (y : tetrahedronComplex.HilbertChain 1) :
    tetrahedronChain2Equiv (ContinuousLinearMap.adjoint (boundaryUp tetrahedronComplex 1) y) =
      ghBoundaryMatrixᵀ.toEuclideanLin (tetrahedronChain1Equiv y) :=
  adjoint_conj_eq_transpose tetrahedronChain1Equiv tetrahedronChain2Equiv
    (boundaryUp tetrahedronComplex 1) ghBoundaryMatrix tetrahedron_boundaryUp_one_eq y

/-- Generator `(1, -1, 1, -1)ᵀ` of the triangle-boundary kernel in `ℝ⁴`. -/
def ghKernelVec : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(1 : ℝ), -1, 1, -1]
/-- Definitional unfolding of `ghKernelVec`. -/
theorem ghKernelVec_def : ghKernelVec = WithLp.toLp 2 ![(1 : ℝ), -1, 1, -1] := by rfl
/-- Coordinate evaluation of `ghKernelVec`. -/
@[simp, grind =] theorem ghKernelVec_apply (j : Fin 4) :
    ghKernelVec j = (![(1 : ℝ), -1, 1, -1] : Fin 4 → ℝ) j := by rfl

private theorem ker_ghBoundaryMatrix_toEuclideanLin :
    LinearMap.ker ghBoundaryMatrix.toEuclideanLin = ℝ ∙ ghKernelVec := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 0) hv
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 1) hv
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 6) ↦ w 3) hv
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h3
    exact ⟨v 0, PiLp.ext fun j ↦ by fin_cases j <;> simp <;> linarith⟩
  · rw [← hr, map_smul, show ghBoundaryMatrix.toEuclideanLin ghKernelVec = 0 from
      PiLp.ext fun i ↦ by fin_cases i <;>
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four], smul_zero]

/-- The kernel of `boundaryDown tetrahedronComplex 2` is spanned by `(1, -1, 1, -1)ᵀ`. -/
theorem ker_boundaryDown_tetrahedronComplex_two :
    LinearMap.ker (boundaryDown tetrahedronComplex 2).toLinearMap =
      ℝ ∙ tetrahedronChain2Equiv.symm ghKernelVec := by
  rw [ker_boundaryDown_succ_eq]; ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← tetrahedronChain1Equiv.map_eq_zero_iff,
    tetrahedron_boundaryUp_one_eq, ← LinearMap.mem_ker, ker_ghBoundaryMatrix_toEuclideanLin,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, tetrahedronChain2Equiv.injective
      (by rw [map_smul, tetrahedronChain2Equiv.apply_symm_apply, hr])⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, by rw [← hr, map_smul, tetrahedronChain2Equiv.apply_symm_apply]⟩⟩

/-- Number of `2`-cells in `tetrahedronComplex`. -/
@[simp, grind =] theorem faceCount_tetrahedronComplex_two :
    tetrahedronComplex.faceCount 2 = 4 := by
  rw [← tetrahedronComplex.natCard_realizationCell_eq_faceCount,
    Nat.card_congr tetrahedronTriangleEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
/-- Rank `downRank tetrahedronComplex 2 = 3` of the tetrahedron triangle-to-edge boundary map. -/
theorem downRank_tetrahedronComplex_two : downRank tetrahedronComplex 2 = 3 := by
  have hne : tetrahedronChain2Equiv.symm ghKernelVec ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0)
      ((tetrahedronChain2Equiv.apply_symm_apply ghKernelVec).symm.trans (by rw [h, map_zero]))
    simp at this
  have hker : Module.finrank ℝ (LinearMap.ker (boundaryDown tetrahedronComplex 2).toLinearMap) =
      1 := by rw [ker_boundaryDown_tetrahedronComplex_two, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (boundaryDown tetrahedronComplex 2).toLinearMap
  rw [finrank_hilbertChain, faceCount_tetrahedronComplex_two, hker,
    ← downRank_eq_finrank_range_boundaryDown] at hrn; omega
/-- Simp-normal rank `upRank tetrahedronComplex 1 = 3` of `boundaryUp tetrahedronComplex 1`. -/
@[simp, grind =] theorem upRank_tetrahedronComplex_one : upRank tetrahedronComplex 1 = 3 := by
  rw [← downRank_succ, downRank_tetrahedronComplex_two]

end TetrahedronBoundary

/-! ### 3. Guckenheimer–Holmes heteroclinic cycle realization on the full tetrahedron -/

section GuckenheimerHolmes

/-- Three-dimensional Guckenheimer–Holmes vector field on `ℝ³` with parameters `(μ, a, b, c)`. -/
def guckenheimerHolmes3D (μ a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 0 * (μ - (a * u 0 ^ 2 + b * u 1 ^ 2 + c * u 2 ^ 2)),
    u 1 * (μ - (a * u 1 ^ 2 + b * u 2 ^ 2 + c * u 0 ^ 2)),
    u 2 * (μ - (a * u 2 ^ 2 + b * u 0 ^ 2 + c * u 1 ^ 2))]
/-- Definitional unfolding of `guckenheimerHolmes3D`. -/
theorem guckenheimerHolmes3D_def (μ a b c : ℝ) : guckenheimerHolmes3D μ a b c = fun u ↦
    WithLp.toLp 2 ![u 0 * (μ - (a * u 0 ^ 2 + b * u 1 ^ 2 + c * u 2 ^ 2)),
      u 1 * (μ - (a * u 1 ^ 2 + b * u 2 ^ 2 + c * u 0 ^ 2)),
      u 2 * (μ - (a * u 2 ^ 2 + b * u 0 ^ 2 + c * u 1 ^ 2))] := by rfl
/-- Coordinate evaluation of `guckenheimerHolmes3D`. -/
@[simp, grind =] theorem guckenheimerHolmes3D_apply (μ a b c : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : guckenheimerHolmes3D μ a b c u i =
      (![u 0 * (μ - (a * u 0 ^ 2 + b * u 1 ^ 2 + c * u 2 ^ 2)),
         u 1 * (μ - (a * u 1 ^ 2 + b * u 2 ^ 2 + c * u 0 ^ 2)),
         u 2 * (μ - (a * u 2 ^ 2 + b * u 0 ^ 2 + c * u 1 ^ 2))] : Fin 3 → ℝ) i := by rfl
/-- Smoothness (`C^∞`) of `guckenheimerHolmes3D`. -/
theorem contDiff_guckenheimerHolmes3D (μ a b c : ℝ) :
    ContDiff ℝ ⊤ (guckenheimerHolmes3D μ a b c) := by
  refine contDiff_toLp_fin fun i ↦ ?_; fin_cases i
  · change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.proj 0 u *
      (μ - (a * (EuclideanSpace.proj 0 u) ^ 2 + b * (EuclideanSpace.proj 1 u) ^ 2 +
        c * (EuclideanSpace.proj 2 u) ^ 2))); fun_prop
  · change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.proj 1 u *
      (μ - (a * (EuclideanSpace.proj 1 u) ^ 2 + b * (EuclideanSpace.proj 2 u) ^ 2 +
        c * (EuclideanSpace.proj 0 u) ^ 2))); fun_prop
  · change ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.proj 2 u *
      (μ - (a * (EuclideanSpace.proj 2 u) ^ 2 + b * (EuclideanSpace.proj 0 u) ^ 2 +
        c * (EuclideanSpace.proj 1 u) ^ 2))); fun_prop

/-- Four-dimensional `(3, 0, 4)` Guckenheimer–Holmes vector field on `ℝ⁴` adjoining `w' = 0`. -/
def guckenheimerHolmes4D (μ a b c : ℝ) : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  abnBlockVectorField (by decide : 3 + 0 ≤ 4) (guckenheimerHolmes3D μ a b c) 0
/-- Definitional unfolding of `guckenheimerHolmes4D`. -/
theorem guckenheimerHolmes4D_def (μ a b c : ℝ) : guckenheimerHolmes4D μ a b c =
    abnBlockVectorField (by decide : 3 + 0 ≤ 4) (guckenheimerHolmes3D μ a b c) 0 := by rfl
/-- Evaluation of `guckenheimerHolmes4D`. -/
@[simp, grind =] theorem guckenheimerHolmes4D_apply (μ a b c : ℝ) (u : EuclideanSpace ℝ (Fin 4)) :
    guckenheimerHolmes4D μ a b c u =
      abnBlockVectorField (by decide : 3 + 0 ≤ 4) (guckenheimerHolmes3D μ a b c) 0 u := by rfl
/-- `guckenheimerHolmes4D` is a `(3, 0, 4)`-vector field. -/
theorem isABNVectorField_guckenheimerHolmes4D (μ a b c : ℝ) :
    IsABNVectorField 3 0 4 (guckenheimerHolmes4D μ a b c) :=
  isABNVectorField_abnBlockVectorField (by decide : 3 + 0 ≤ 4) (guckenheimerHolmes3D μ a b c) 0
/-- Smoothness (`C^∞`) of `guckenheimerHolmes4D`. -/
theorem contDiff_guckenheimerHolmes4D (μ a b c : ℝ) :
    ContDiff ℝ ⊤ (guckenheimerHolmes4D μ a b c) :=
  contDiff_abnBlockVectorField (by decide : 3 + 0 ≤ 4)
    (contDiff_guckenheimerHolmes3D μ a b c) contDiff_const

/-- Explicit `4 × 4` basis matrix `M⁻¹` on `ℝ⁴` for the Guckenheimer–Holmes realization. -/
def ghMinvMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i : Fin 4 ↦ match i with
    | 0 => ![(1 : ℝ), 1, 0, 1] | 1 => ![(1 : ℝ), 0, 0, -1]
    | 2 => ![(0 : ℝ), 0, 1, 1] | 3 => ![(0 : ℝ), 1, 1, -1]
/-- Definitional unfolding of `ghMinvMatrix`. -/
theorem ghMinvMatrix_def : ghMinvMatrix = Matrix.of fun i : Fin 4 ↦ match i with
    | 0 => ![(1 : ℝ), 1, 0, 1] | 1 => ![(1 : ℝ), 0, 0, -1]
    | 2 => ![(0 : ℝ), 0, 1, 1] | 3 => ![(0 : ℝ), 1, 1, -1] := by rfl
/-- Entry evaluation of `ghMinvMatrix`. -/
@[simp, grind =] theorem ghMinvMatrix_apply (i j : Fin 4) :
    ghMinvMatrix i j = (match i with
      | 0 => ![(1 : ℝ), 1, 0, 1] | 1 => ![(1 : ℝ), 0, 0, -1]
      | 2 => ![(0 : ℝ), 0, 1, 1] | 3 => ![(0 : ℝ), 1, 1, -1]) j := by rfl

/-- Explicit `4 × 4` matrix `M` inverse to `ghMinvMatrix`. -/
def ghMMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun i : Fin 4 ↦ match i with
    | 0 => ![(1 : ℝ), 3, 1, -1] | 1 => ![(2 : ℝ), -2, -2, 2]
    | 2 => ![(-1 : ℝ), 1, 3, 1] | 3 => ![(1 : ℝ), -1, 1, -1]
/-- Definitional unfolding of `ghMMatrix`. -/
theorem ghMMatrix_def : ghMMatrix = (1 / 4 : ℝ) • Matrix.of fun i : Fin 4 ↦ match i with
    | 0 => ![(1 : ℝ), 3, 1, -1] | 1 => ![(2 : ℝ), -2, -2, 2]
    | 2 => ![(-1 : ℝ), 1, 3, 1] | 3 => ![(1 : ℝ), -1, 1, -1] := by rfl
/-- Entry evaluation of `ghMMatrix`. -/
@[simp, grind =] theorem ghMMatrix_apply (i j : Fin 4) :
    ghMMatrix i j = (1 / 4 : ℝ) * (match i with
      | 0 => ![(1 : ℝ), 3, 1, -1] | 1 => ![(2 : ℝ), -2, -2, 2]
      | 2 => ![(-1 : ℝ), 1, 3, 1] | 3 => ![(1 : ℝ), -1, 1, -1]) j := by rfl
/-- Left-inverse verification `ghMMatrix * ghMinvMatrix = 1`. -/
@[simp, grind =] theorem ghMMatrix_mul_ghMinvMatrix : ghMMatrix * ghMinvMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
/-- Right-inverse verification `ghMinvMatrix * ghMMatrix = 1`. -/
@[simp, grind =] theorem ghMinvMatrix_mul_ghMMatrix : ghMinvMatrix * ghMMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Continuous linear isomorphism `tetrahedronComplex.HilbertChain 2 ≃L[ℝ] ℝ⁴` induced by `M`. -/
def ghCoordEquiv : tetrahedronComplex.HilbertChain 2 ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  tetrahedronChain2Equiv.toContinuousLinearEquiv.trans
    (matrixPairCLE ghMMatrix ghMinvMatrix ghMMatrix_mul_ghMinvMatrix ghMinvMatrix_mul_ghMMatrix)
/-- Forward evaluation of `ghCoordEquiv`. -/
@[simp, grind =] theorem ghCoordEquiv_apply (x : tetrahedronComplex.HilbertChain 2) :
    ghCoordEquiv x = ghMMatrix.toEuclideanLin (tetrahedronChain2Equiv x) := by rfl
/-- Inverse evaluation of `ghCoordEquiv`. -/
@[simp, grind =] theorem ghCoordEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 4)) :
    ghCoordEquiv.symm y = tetrahedronChain2Equiv.symm (ghMinvMatrix.toEuclideanLin y) := by rfl

/-- Columns `0, 1, 2` of `ghMinvMatrix` correspond to rows `0, 3, 5` of `ghBoundaryMatrix` (hence
lie in `range B₂*`), and column `3` equals `ghKernelVec` (hence lies in `ker B₂`). -/
theorem ghMinvMatrix_cols_mem_range_and_ker :
    (∀ j : Fin 3, ghCoordEquiv.symm (EuclideanSpace.single ⟨j, by omega⟩ 1) =
      ContinuousLinearMap.adjoint (boundaryUp tetrahedronComplex 1)
        (tetrahedronComplex.hilbertBasis 1 (tetrahedronEdgeEquiv.symm (![0, 3, 5] j)))) ∧
    (∀ j : Fin 3, ghCoordEquiv.symm (EuclideanSpace.single ⟨j, by omega⟩ 1) ∈
      LinearMap.range
        (ContinuousLinearMap.adjoint (boundaryDown tetrahedronComplex 2)).toLinearMap) ∧
    ghCoordEquiv.symm (EuclideanSpace.single 3 1) = tetrahedronChain2Equiv.symm ghKernelVec ∧
    ghCoordEquiv.symm (EuclideanSpace.single 3 1) ∈
      LinearMap.ker (boundaryDown tetrahedronComplex 2).toLinearMap := by
  have hcol : ∀ j : Fin 3, ghCoordEquiv.symm (EuclideanSpace.single ⟨j, by omega⟩ 1) =
      ContinuousLinearMap.adjoint (boundaryUp tetrahedronComplex 1)
        (tetrahedronComplex.hilbertBasis 1 (tetrahedronEdgeEquiv.symm (![0, 3, 5] j))) := fun j ↦ by
    apply tetrahedronChain2Equiv.injective
    rw [ghCoordEquiv_symm_apply, tetrahedronChain2Equiv.apply_symm_apply,
      tetrahedron_adjoint_boundaryUp_one_eq,
      show tetrahedronChain1Equiv = chainFinIsometryEquiv tetrahedronEdgeEquiv from rfl,
      chainFinIsometryEquiv_hilbertBasis]
    fin_cases j <;> (refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [Matrix.toLpLin_apply])
  have h3 : ghCoordEquiv.symm (EuclideanSpace.single 3 1) =
      tetrahedronChain2Equiv.symm ghKernelVec := by
    rw [ghCoordEquiv_symm_apply]
    congr 1; exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
  refine ⟨hcol, fun j ↦ ?_, h3, ?_⟩
  · rw [hcol j]; exact adjoint_boundaryUp_mem_range_down tetrahedronComplex 1 _
  · rw [h3, ker_boundaryDown_tetrahedronComplex_two]; exact Submodule.mem_span_singleton_self _

/-- Conjugated Guckenheimer–Holmes target vector field `G(x) = M⁻¹ H(M x)`. -/
def ghSimplicialTarget (μ a b c : ℝ) (x : tetrahedronComplex.HilbertChain 2) :
    tetrahedronComplex.HilbertChain 2 :=
  ghCoordEquiv.symm (guckenheimerHolmes4D μ a b c (ghCoordEquiv x))
/-- Definitional unfolding of `ghSimplicialTarget`. -/
theorem ghSimplicialTarget_def (μ a b c : ℝ) : ghSimplicialTarget μ a b c = fun x ↦
    ghCoordEquiv.symm (guckenheimerHolmes4D μ a b c (ghCoordEquiv x)) := by rfl
/-- Pointwise evaluation of `ghSimplicialTarget`. -/
@[simp, grind =] theorem ghSimplicialTarget_apply (μ a b c : ℝ)
    (x : tetrahedronComplex.HilbertChain 2) : ghSimplicialTarget μ a b c x =
      ghCoordEquiv.symm (guckenheimerHolmes4D μ a b c (ghCoordEquiv x)) := by rfl

/-- Moore–Penrose edge input map `F₂^↓` realizing `ghSimplicialTarget` on `tetrahedronComplex`. -/
def ghInputMap (μ a b c : ℝ) :
    tetrahedronComplex.PrevHilbertChain 2 → tetrahedronComplex.PrevHilbertChain 2 :=
  realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown tetrahedronComplex 2))
    (ghSimplicialTarget μ a b c)
/-- Definitional unfolding of `ghInputMap`. -/
theorem ghInputMap_def (μ a b c : ℝ) : ghInputMap μ a b c =
    realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown tetrahedronComplex 2))
      (ghSimplicialTarget μ a b c) := by rfl
/-- Pointwise evaluation of `ghInputMap`. -/
@[simp, grind =] theorem ghInputMap_apply (μ a b c : ℝ)
    (y : tetrahedronComplex.PrevHilbertChain 2) : ghInputMap μ a b c y =
      realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown tetrahedronComplex 2))
        (ghSimplicialTarget μ a b c) y := by rfl

/-- Explicit Moore–Penrose transpose identity `F₂^↓(y) = A* G(A y)` with `A = B₂⁺`. -/
theorem ghInputMap_eq_adjoint_moorePenrose (μ a b c : ℝ)
    (y : tetrahedronComplex.PrevHilbertChain 2) :
    ghInputMap μ a b c y =
      ContinuousLinearMap.adjoint (moorePenroseCLM (boundaryDown tetrahedronComplex 2))
        (ghSimplicialTarget μ a b c (moorePenroseCLM (boundaryDown tetrahedronComplex 2) y)) := by
  rw [ghInputMap_apply, realizedInputMap_apply, moorePenroseCLM_adjoint,
    ContinuousLinearMap.adjoint_adjoint]

/-- Exact realization `downCoupling tetrahedronComplex 2 (ghInputMap ...) = ghSimplicialTarget`. -/
theorem downCoupling_ghInputMap (μ a b c : ℝ) :
    downCoupling tetrahedronComplex 2 (ghInputMap μ a b c) = ghSimplicialTarget μ a b c := by
  let L := ContinuousLinearMap.adjoint (boundaryDown tetrahedronComplex 2)
  have hIndep : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L)).toLinearMap)
      (ghSimplicialTarget μ a b c) := by
    rw [isIndependentOfSubspace_iff]; rintro v₁ hv₁ v₂ _
    rw [ContinuousLinearMap.adjoint_adjoint, ker_boundaryDown_tetrahedronComplex_two,
      Submodule.mem_span_singleton] at hv₁
    obtain ⟨r, rfl⟩ := hv₁
    have hker_coord : ghCoordEquiv (tetrahedronChain2Equiv.symm ghKernelVec) =
        EuclideanSpace.single 3 1 := by
      rw [← ghMinvMatrix_cols_mem_range_and_ker.2.2.1, ghCoordEquiv.apply_symm_apply]
    have hblock : ((finThreeBlockEquiv (by decide : 3 + 0 ≤ 4)).symm
        (ghCoordEquiv (r • tetrahedronChain2Equiv.symm ghKernelVec + v₂))).1 =
        ((finThreeBlockEquiv (by decide : 3 + 0 ≤ 4)).symm (ghCoordEquiv v₂)).1 :=
      PiLp.ext fun i ↦ by
        rw [finThreeBlockEquiv_symm_fst_apply, finThreeBlockEquiv_symm_fst_apply,
          ghCoordEquiv.map_add, ghCoordEquiv.map_smul, hker_coord, PiLp.add_apply,
          PiLp.smul_apply, PiLp.single_apply]
        fin_cases i <;> simp
    simp only [ghSimplicialTarget_apply, guckenheimerHolmes4D_apply, abnBlockVectorField_apply,
      Pi.zero_apply, hblock]
  have hRange : Set.range (ghSimplicialTarget μ a b c) ⊆
      (LinearMap.range L.toLinearMap : Set (tetrahedronComplex.HilbertChain 2)) := by
    rintro _ ⟨x, rfl⟩
    let y := guckenheimerHolmes4D μ a b c (ghCoordEquiv x)
    have hy3 : y 3 = 0 := by
      dsimp only [y]
      rw [guckenheimerHolmes4D_apply, abnBlockVectorField_apply, finThreeBlockEquiv_apply]; simp
    have hy : y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 +
        y 2 • EuclideanSpace.single 2 1 := by
      conv_lhs => rw [euclidean_eq_sum_single y, Fin.sum_univ_four]
      rw [hy3, zero_smul, add_zero]
    rw [ghSimplicialTarget_apply, show guckenheimerHolmes4D μ a b c (ghCoordEquiv x) = y from rfl,
      hy, map_add, map_add, map_smul, map_smul, map_smul]
    have hcols := ghMinvMatrix_cols_mem_range_and_ker.2.1
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hcols 0)) (Submodule.smul_mem _ _ (hcols 1)))
      (Submodule.smul_mem _ _ (hcols 2))
  funext x
  have hreal := comp_realizedInputMap_comp_adjoint L hIndep hRange x
  rw [ContinuousLinearMap.adjoint_adjoint] at hreal
  simpa only [downCoupling_apply, ghInputMap_def, L] using hreal

/-- Linear conjugacy between the realized tetrahedron triangle flow and `guckenheimerHolmes4D`. -/
theorem areLinearlyConjugate_gh (μ a b c : ℝ) :
    AreLinearlyConjugate (downCoupling tetrahedronComplex 2 (ghInputMap μ a b c))
      (guckenheimerHolmes4D μ a b c) := by
  rw [downCoupling_ghInputMap, areLinearlyConjugate_iff]
  exact ⟨ghCoordEquiv.toLinearEquiv, fun x ↦ by
    rw [ghSimplicialTarget_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ghCoordEquiv.apply_symm_apply]⟩

/-- Smoothness (`C^∞`) of the realized edge input map `ghInputMap μ a b c`. -/
theorem contDiff_ghInputMap (μ a b c : ℝ) : ContDiff ℝ ⊤ (ghInputMap μ a b c) :=
  contDiff_realizedInputMap _ (ghCoordEquiv.symm.contDiff.comp
    ((contDiff_guckenheimerHolmes4D μ a b c).comp ghCoordEquiv.contDiff))

/-- Along every ODE trajectory of `downCoupling tetrahedronComplex 2 (ghInputMap μ a b c)`, the
fourth coordinate `(ghCoordEquiv (θ t)) 3` is conserved for all `t : ℝ`. -/
theorem gh_fourth_coord_conserved {μ a b c : ℝ} {θ : ℝ → tetrahedronComplex.HilbertChain 2}
    (hθ : ∀ t : ℝ, HasDerivAt θ (downCoupling tetrahedronComplex 2 (ghInputMap μ a b c) (θ t)) t)
    (t : ℝ) : ghCoordEquiv (θ t) 3 = ghCoordEquiv (θ 0) 3 := by
  let L_clm : tetrahedronComplex.HilbertChain 2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (3 : Fin 4)).comp ghCoordEquiv.toContinuousLinearMap
  have hf_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ L_clm (θ u)) 0 s := fun s ↦ by
    have hd := L_clm.hasFDerivAt.comp_hasDerivAt s (hθ s)
    have hzero : L_clm (downCoupling tetrahedronComplex 2 (ghInputMap μ a b c) (θ s)) = 0 := by
      change ghCoordEquiv (downCoupling tetrahedronComplex 2 (ghInputMap μ a b c) (θ s)) 3 = 0
      rw [downCoupling_ghInputMap, ghSimplicialTarget_apply, ghCoordEquiv.apply_symm_apply,
        guckenheimerHolmes4D_apply, abnBlockVectorField_apply, finThreeBlockEquiv_apply]; simp
    rwa [hzero] at hd
  exact is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
    (fun s ↦ (hf_deriv s).deriv) t 0

/-- Specialization of fourth-coordinate conservation when `(ghCoordEquiv (θ 0)) 3 = 1 / 3`. -/
theorem gh_fourth_coord_eq_one_third {μ a b c : ℝ} {θ : ℝ → tetrahedronComplex.HilbertChain 2}
    (hθ : ∀ t : ℝ, HasDerivAt θ (downCoupling tetrahedronComplex 2 (ghInputMap μ a b c) (θ t)) t)
    (h0 : ghCoordEquiv (θ 0) 3 = 1 / 3) (t : ℝ) : ghCoordEquiv (θ t) 3 = 1 / 3 :=
  (gh_fourth_coord_conserved hθ t).trans h0

end GuckenheimerHolmes

/-! ### 4. Diamond complex boundary matrices and `(3, 2, 5)` Hodge ranks -/

section DiamondBoundaryAndRanks

private def lsEdgeIdx (σ : Finset (Fin 4)) : Fin 5 :=
  if σ = {0, 1} then 0 else if σ = {1, 2} then 1 else if σ = {0, 2} then 2
  else if σ = {0, 3} then 3 else 4

/-- Enumeration `diamondComplex.RealizationCell 1 ≃ Fin 5` of `diamondE1 .. diamondE5`. -/
def lsEdgeEquiv : diamondComplex.RealizationCell 1 ≃ Fin 5 where
  toFun c := lsEdgeIdx c.1.1
  invFun | 0 => diamondE1 | 1 => diamondE2 | 2 => diamondE3 | 3 => diamondE4 | 4 => diamondE5
  left_inv c := by
    rcases c with ⟨⟨σ, hmem⟩, hcard⟩
    have hc := (by decide : ∀ s : Finset (Fin 4), (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 2, 3}) → s.card = 2 →
      s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} ∨ s = {0, 3} ∨ s = {2, 3}) σ
      (mem_diamondComplex_iff.mp hmem).2 hcard
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show lsEdgeIdx {0, 1} = 0 from by decide]; exact diamondE1_val
    · rw [show lsEdgeIdx {1, 2} = 1 from by decide]; exact diamondE2_val
    · rw [show lsEdgeIdx {0, 2} = 2 from by decide]; exact diamondE3_val
    · rw [show lsEdgeIdx {0, 3} = 3 from by decide]; exact diamondE4_val
    · rw [show lsEdgeIdx {2, 3} = 4 from by decide]; exact diamondE5_val
  right_inv i := by
    fin_cases i <;> simp only [lsEdgeIdx, diamondE1_val, diamondE2_val, diamondE3_val,
      diamondE4_val, diamondE5_val] <;> decide

private def lsTriIdx (σ : Finset (Fin 4)) : Fin 2 := if σ = {0, 1, 2} then 0 else 1

/-- Enumeration `diamondComplex.RealizationCell 2 ≃ Fin 2` of `diamondT1` and `diamondT2`. -/
def lsTriangleEquiv : diamondComplex.RealizationCell 2 ≃ Fin 2 where
  toFun c := lsTriIdx c.1.1
  invFun | 0 => diamondT1 | 1 => diamondT2
  left_inv c := by
    rcases c with ⟨⟨σ, hmem⟩, hcard⟩
    have hc := (by decide : ∀ s : Finset (Fin 4), (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 2, 3}) → s.card = 3 →
      s = {0, 1, 2} ∨ s = {0, 2, 3}) σ (mem_diamondComplex_iff.mp hmem).2 hcard
    rcases hc with rfl | rfl <;> apply RealizationCell.ext <;> dsimp only
    · rw [show lsTriIdx {0, 1, 2} = 0 from by decide]; exact diamondT1_val
    · rw [show lsTriIdx {0, 2, 3} = 1 from by decide]; exact diamondT2_val
  right_inv i := by
    fin_cases i <;> simp only [lsTriIdx, diamondT1_val, diamondT2_val] <;> decide

/-- Isometric coordinate equivalence `diamondComplex.HilbertChain 0 ≃ₗᵢ[ℝ] ℝ⁴`. -/
def diamondChain0Equiv : diamondComplex.HilbertChain 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  chainFinIsometryEquiv diamondCellZeroEquiv
/-- Coordinate evaluation of `diamondChain0Equiv`. -/
@[simp, grind =] theorem diamondChain0Equiv_apply (x : diamondComplex.HilbertChain 0) (i : Fin 4) :
    diamondChain0Equiv x i = x (diamondCellZeroEquiv.symm i) := by rfl
/-- Inverse evaluation of `diamondChain0Equiv`. -/
@[simp, grind =] theorem diamondChain0Equiv_symm_apply
    (v : EuclideanSpace ℝ (Fin 4)) (c : diamondComplex.RealizationCell 0) :
    diamondChain0Equiv.symm v c = v (diamondCellZeroEquiv c) := by rfl

/-- Isometric coordinate equivalence `diamondComplex.HilbertChain 1 ≃ₗᵢ[ℝ] ℝ⁵`. -/
def diamondChain1Equiv : diamondComplex.HilbertChain 1 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5) :=
  chainFinIsometryEquiv lsEdgeEquiv
/-- Coordinate evaluation of `diamondChain1Equiv`. -/
@[simp, grind =] theorem diamondChain1Equiv_apply (x : diamondComplex.HilbertChain 1) (i : Fin 5) :
    diamondChain1Equiv x i = x (lsEdgeEquiv.symm i) := by rfl
/-- Inverse evaluation of `diamondChain1Equiv`. -/
@[simp, grind =] theorem diamondChain1Equiv_symm_apply
    (v : EuclideanSpace ℝ (Fin 5)) (e : diamondComplex.RealizationCell 1) :
    diamondChain1Equiv.symm v e = v (lsEdgeEquiv e) := by rfl

/-- Isometric coordinate equivalence `diamondComplex.HilbertChain 2 ≃ₗᵢ[ℝ] ℝ²`. -/
def diamondChain2Equiv : diamondComplex.HilbertChain 2 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  chainFinIsometryEquiv lsTriangleEquiv
/-- Coordinate evaluation of `diamondChain2Equiv`. -/
@[simp, grind =] theorem diamondChain2Equiv_apply (x : diamondComplex.HilbertChain 2) (i : Fin 2) :
    diamondChain2Equiv x i = x (lsTriangleEquiv.symm i) := by rfl
/-- Inverse evaluation of `diamondChain2Equiv`. -/
@[simp, grind =] theorem diamondChain2Equiv_symm_apply
    (v : EuclideanSpace ℝ (Fin 2)) (t : diamondComplex.RealizationCell 2) :
    diamondChain2Equiv.symm v t = v (lsTriangleEquiv t) := by rfl

/-- Explicit `4 × 5` edge-to-vertex boundary matrix `B₁` on `diamondComplex`. -/
def lsB1Matrix : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 4 ↦ match i with
    | 0 => ![(-1 : ℝ), 0, -1, -1, 0] | 1 => ![(1 : ℝ), -1, 0, 0, 0]
    | 2 => ![(0 : ℝ), 1, 1, 0, -1] | 3 => ![(0 : ℝ), 0, 0, 1, 1]
/-- Definitional unfolding of `lsB1Matrix`. -/
theorem lsB1Matrix_def : lsB1Matrix = Matrix.of fun i : Fin 4 ↦ match i with
    | 0 => ![(-1 : ℝ), 0, -1, -1, 0] | 1 => ![(1 : ℝ), -1, 0, 0, 0]
    | 2 => ![(0 : ℝ), 1, 1, 0, -1] | 3 => ![(0 : ℝ), 0, 0, 1, 1] := by rfl
/-- Entry evaluation of `lsB1Matrix`. -/
@[simp, grind =] theorem lsB1Matrix_apply (i : Fin 4) (j : Fin 5) :
    lsB1Matrix i j = (match i with
      | 0 => ![(-1 : ℝ), 0, -1, -1, 0] | 1 => ![(1 : ℝ), -1, 0, 0, 0]
      | 2 => ![(0 : ℝ), 1, 1, 0, -1] | 3 => ![(0 : ℝ), 0, 0, 1, 1]) j := by rfl

/-- Explicit `5 × 2` triangle-to-edge boundary matrix `B₂` on `diamondComplex`. -/
def lsB2Matrix : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![(1 : ℝ), 0] | 1 => ![(1 : ℝ), 0] | 2 => ![(-1 : ℝ), 1]
    | 3 => ![(0 : ℝ), -1] | 4 => ![(0 : ℝ), 1]
/-- Definitional unfolding of `lsB2Matrix`. -/
theorem lsB2Matrix_def : lsB2Matrix = Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![(1 : ℝ), 0] | 1 => ![(1 : ℝ), 0] | 2 => ![(-1 : ℝ), 1]
    | 3 => ![(0 : ℝ), -1] | 4 => ![(0 : ℝ), 1] := by rfl
/-- Entry evaluation of `lsB2Matrix`. -/
@[simp, grind =] theorem lsB2Matrix_apply (i : Fin 5) (j : Fin 2) :
    lsB2Matrix i j = (match i with
      | 0 => ![(1 : ℝ), 0] | 1 => ![(1 : ℝ), 0] | 2 => ![(-1 : ℝ), 1]
      | 3 => ![(0 : ℝ), -1] | 4 => ![(0 : ℝ), 1]) j := by rfl

/-- Coordinate representation of `boundaryUp diamondComplex 0` via `lsB1Matrix`. -/
theorem diamond_boundaryUp_zero_eq (x : diamondComplex.HilbertChain 1) :
    diamondChain0Equiv (boundaryUp diamondComplex 0 x) =
      lsB1Matrix.toEuclideanLin (diamondChain1Equiv x) := by
  have step (e : diamondComplex.RealizationCell 1) (j : Fin 5) (a b : Fin 4)
      (he : lsEdgeEquiv.symm j = e)
      (hb : boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 e) =
        diamondComplex.hilbertBasis 0 (diamondVertex a) -
          diamondComplex.hilbertBasis 0 (diamondVertex b)) :
      chainFinIsometryEquiv diamondCellZeroEquiv
          (boundaryUp diamondComplex 0 (diamondComplex.hilbertBasis 1 (lsEdgeEquiv.symm j))) =
        EuclideanSpace.single a 1 - EuclideanSpace.single b 1 := by
    rw [he, hb, map_sub, ← diamondCellZeroEquiv_symm_apply, ← diamondCellZeroEquiv_symm_apply,
      chainFinIsometryEquiv_hilbertBasis, chainFinIsometryEquiv_hilbertBasis]
  exact toEuclideanLin_conj_eq_of_basis diamondCellZeroEquiv lsEdgeEquiv
    (boundaryUp diamondComplex 0) lsB1Matrix (fun
    | 0 => by rw [step diamondE1 0 1 0 rfl boundaryUp_diamondE1]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 1 => by rw [step diamondE2 1 2 1 rfl boundaryUp_diamondE2]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 2 => by rw [step diamondE3 2 2 0 rfl boundaryUp_diamondE3]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 3 => by rw [step diamondE4 3 3 0 rfl boundaryUp_diamondE4]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 4 => by rw [step diamondE5 4 3 2 rfl boundaryUp_diamondE5]
              exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]) x

/-- Coordinate representation of `boundaryDown diamondComplex 1` via `lsB1Matrix`. -/
theorem diamond_boundaryDown_one_eq (x : diamondComplex.HilbertChain 1) :
    diamondChain0Equiv (boundaryDown diamondComplex 1 x) =
      lsB1Matrix.toEuclideanLin (diamondChain1Equiv x) :=
  (congrArg (fun y ↦ diamondChain0Equiv y)
    (DFunLike.congr_fun (boundaryDown_succ diamondComplex 0) x)).trans
    (diamond_boundaryUp_zero_eq x)

/-- Coordinate representation of `(boundaryUp diamondComplex 0)*` via `lsB1Matrixᵀ`. -/
theorem diamond_adjoint_boundaryUp_zero_eq (y : diamondComplex.HilbertChain 0) :
    diamondChain1Equiv (ContinuousLinearMap.adjoint (boundaryUp diamondComplex 0) y) =
      lsB1Matrixᵀ.toEuclideanLin (diamondChain0Equiv y) :=
  adjoint_conj_eq_transpose diamondChain0Equiv diamondChain1Equiv
    (boundaryUp diamondComplex 0) lsB1Matrix diamond_boundaryUp_zero_eq y

/-- Coordinate representation of `boundaryUp diamondComplex 1` via `lsB2Matrix`. -/
theorem diamond_boundaryUp_one_eq (z : diamondComplex.HilbertChain 2) :
    diamondChain1Equiv (boundaryUp diamondComplex 1 z) =
      lsB2Matrix.toEuclideanLin (diamondChain2Equiv z) :=
  toEuclideanLin_conj_eq_of_basis lsEdgeEquiv lsTriangleEquiv
    (boundaryUp diamondComplex 1) lsB2Matrix (fun
    | 0 => by
        rw [show lsTriangleEquiv.symm 0 = diamondT1 from rfl, boundaryUp_diamondT1, map_sub,
          map_add, show diamondE1 = lsEdgeEquiv.symm 0 from rfl,
          show diamondE2 = lsEdgeEquiv.symm 1 from rfl,
          show diamondE3 = lsEdgeEquiv.symm 2 from rfl, chainFinIsometryEquiv_hilbertBasis,
          chainFinIsometryEquiv_hilbertBasis, chainFinIsometryEquiv_hilbertBasis]
        exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
    | 1 => by
        rw [show lsTriangleEquiv.symm 1 = diamondT2 from rfl, boundaryUp_diamondT2, map_add,
          map_sub, show diamondE3 = lsEdgeEquiv.symm 2 from rfl,
          show diamondE4 = lsEdgeEquiv.symm 3 from rfl,
          show diamondE5 = lsEdgeEquiv.symm 4 from rfl, chainFinIsometryEquiv_hilbertBasis,
          chainFinIsometryEquiv_hilbertBasis, chainFinIsometryEquiv_hilbertBasis]
        exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]) z

/-- Coordinate representation of `(boundaryUp diamondComplex 1)*` via `lsB2Matrixᵀ`. -/
theorem diamond_adjoint_boundaryUp_one_eq (x : diamondComplex.HilbertChain 1) :
    diamondChain2Equiv (ContinuousLinearMap.adjoint (boundaryUp diamondComplex 1) x) =
      lsB2Matrixᵀ.toEuclideanLin (diamondChain1Equiv x) :=
  adjoint_conj_eq_transpose diamondChain1Equiv diamondChain2Equiv
    (boundaryUp diamondComplex 1) lsB2Matrix diamond_boundaryUp_one_eq x

/-- Number of `1`-cells (`faceCount 1 = 5`) in `diamondComplex`. -/
@[simp, grind =] theorem faceCount_diamondComplex_one : diamondComplex.faceCount 1 = 5 := by
  rw [← diamondComplex.natCard_realizationCell_eq_faceCount, card_diamondCell_one]

/-- Rank `upRank diamondComplex 1 = 2` of `boundaryUp diamondComplex 1`. -/
@[simp, grind =] theorem upRank_diamondComplex_one : upRank diamondComplex 1 = 2 := by
  have hinj : Function.Injective (boundaryUp diamondComplex 1).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← diamondChain1Equiv.map_eq_zero_iff, diamond_boundaryUp_one_eq] at hz
    generalize hu_eq : diamondChain2Equiv z = u at hz
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 0) hz
    have h4 := congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 4) hz
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h4
    have hu : u = 0 := PiLp.ext fun j ↦ by fin_cases j <;> simp <;> linarith
    exact diamondChain2Equiv.injective ((hu_eq.trans hu).trans diamondChain2Equiv.map_zero.symm)
  rw [upRank_def, LinearMap.finrank_range_of_inj hinj, finrank_diamondHilbertChain_two]

/-- Exactness in degree `1` on `diamondComplex`: `ker B₁ = range B₂`. -/
theorem ker_boundaryDown_eq_range_boundaryUp_diamondComplex_one :
    LinearMap.ker (boundaryDown diamondComplex 1).toLinearMap =
      LinearMap.range (boundaryUp diamondComplex 1).toLinearMap := by
  rw [ker_boundaryDown_succ_eq]
  refine le_antisymm (fun x hx ↦ ?_) (fun x ⟨z, hz⟩ ↦ ?_)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← diamondChain0Equiv.map_eq_zero_iff, diamond_boundaryUp_zero_eq] at hx
    generalize hv : diamondChain1Equiv x = v at hx
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 1) hx
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 2) hx
    have h3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 3) hx
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at h1 h2 h3
    refine ⟨diamondChain2Equiv.symm (WithLp.toLp 2 ![v 0, v 4]), ?_⟩
    apply diamondChain1Equiv.injective
    rw [ContinuousLinearMap.coe_coe, diamond_boundaryUp_one_eq,
      diamondChain2Equiv.apply_symm_apply, hv]
    exact PiLp.ext fun i ↦ by fin_cases i <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  · rw [LinearMap.mem_ker, ← hz, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      ← ContinuousLinearMap.comp_apply, boundaryUp_comp_boundaryUp, zero_apply]

/-- Vanishing of the first harmonic space `harmonicSpace diamondComplex 1 = ⊥`. -/
@[simp, grind =] theorem harmonicSpace_diamondComplex_one : harmonicSpace diamondComplex 1 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have hx_ker : x ∈ LinearMap.ker (boundaryDown diamondComplex 1).toLinearMap :=
    ((mem_harmonicSpace_iff diamondComplex 1).mp hx).1
  rw [ker_boundaryDown_eq_range_boundaryUp_diamondComplex_one] at hx_ker
  exact Submodule.disjoint_def.mp
    (isOrtho_range_boundaryUp_harmonicSpace diamondComplex 1).disjoint x hx_ker hx

/-- Rank `downRank diamondComplex 1 = 3` of `(boundaryDown diamondComplex 1)*`. -/
theorem downRank_diamondComplex_one : downRank diamondComplex 1 = 3 := by
  have h := downRank_add_upRank_add_finrank_harmonicSpace diamondComplex 1
  rw [upRank_diamondComplex_one, harmonicSpace_diamondComplex_one, finrank_bot,
    faceCount_diamondComplex_one] at h; omega
/-- Simp-normal rank `upRank diamondComplex 0 = 3` of `boundaryUp diamondComplex 0`. -/
@[simp, grind =] theorem upRank_diamondComplex_zero : upRank diamondComplex 0 = 3 := by
  rw [← downRank_succ, downRank_diamondComplex_one]
/-- Vanishing of the first Betti number `diamondComplex.bettiNumber ℝ 1 = 0`. -/
@[simp, grind =] theorem bettiNumber_diamondComplex_one : diamondComplex.bettiNumber ℝ 1 = 0 := by
  have h := downRank_add_upRank_add_bettiNumber diamondComplex 1
  rw [downRank_diamondComplex_one, upRank_diamondComplex_one, faceCount_diamondComplex_one] at h
  omega

end DiamondBoundaryAndRanks

/-! ### 5. Lorenz–Sel'kov `(3, 2, 5)`-system, printed-matrix counterexample, and repair -/

section LorenzSelkov

/-- Lorenz vector field on `ℝ³` as printed in the source display equation (`x y - β x`). -/
def lorenzPaperVectorField (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 0]
/-- Definitional unfolding of `lorenzPaperVectorField`. -/
theorem lorenzPaperVectorField_def (σ ρ β : ℝ) : lorenzPaperVectorField σ ρ β = fun u ↦
    WithLp.toLp 2 ![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 0] := by rfl
/-- Coordinate evaluation of `lorenzPaperVectorField`. -/
@[simp, grind =] theorem lorenzPaperVectorField_apply (σ ρ β : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : lorenzPaperVectorField σ ρ β u i =
      (![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 0] : Fin 3 → ℝ) i := by rfl
/-- Smoothness (`C^∞`) of `lorenzPaperVectorField`. -/
theorem contDiff_lorenzPaperVectorField (σ ρ β : ℝ) :
    ContDiff ℝ ⊤ (lorenzPaperVectorField σ ρ β) := by
  refine contDiff_toLp_fin fun i ↦ ?_; fin_cases i
  · change ContDiff ℝ ⊤ (fun u : _ ↦ σ * (EuclideanSpace.proj 1 u - EuclideanSpace.proj 0 u))
    fun_prop
  · change ContDiff ℝ ⊤ (fun u : _ ↦
      EuclideanSpace.proj 0 u * (ρ - EuclideanSpace.proj 2 u) - EuclideanSpace.proj 1 u); fun_prop
  · change ContDiff ℝ ⊤ (fun u : _ ↦
      EuclideanSpace.proj 0 u * EuclideanSpace.proj 1 u - β * EuclideanSpace.proj 0 u); fun_prop

/-- Classical Lorenz vector field on `ℝ³` (`x y - β z` in the third component). -/
def lorenzClassicalVectorField (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 2]
/-- Definitional unfolding of `lorenzClassicalVectorField`. -/
theorem lorenzClassicalVectorField_def (σ ρ β : ℝ) : lorenzClassicalVectorField σ ρ β = fun u ↦
    WithLp.toLp 2 ![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 2] := by rfl
/-- Coordinate evaluation of `lorenzClassicalVectorField`. -/
@[simp, grind =] theorem lorenzClassicalVectorField_apply (σ ρ β : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : lorenzClassicalVectorField σ ρ β u i =
      (![σ * (u 1 - u 0), u 0 * (ρ - u 2) - u 1, u 0 * u 1 - β * u 2] : Fin 3 → ℝ) i := by rfl
/-- Smoothness (`C^∞`) of `lorenzClassicalVectorField`. -/
theorem contDiff_lorenzClassicalVectorField (σ ρ β : ℝ) :
    ContDiff ℝ ⊤ (lorenzClassicalVectorField σ ρ β) := by
  refine contDiff_toLp_fin fun i ↦ ?_; fin_cases i
  · change ContDiff ℝ ⊤ (fun u : _ ↦ σ * (EuclideanSpace.proj 1 u - EuclideanSpace.proj 0 u))
    fun_prop
  · change ContDiff ℝ ⊤ (fun u : _ ↦
      EuclideanSpace.proj 0 u * (ρ - EuclideanSpace.proj 2 u) - EuclideanSpace.proj 1 u); fun_prop
  · change ContDiff ℝ ⊤ (fun u : _ ↦
      EuclideanSpace.proj 0 u * EuclideanSpace.proj 1 u - β * EuclideanSpace.proj 2 u); fun_prop

/-- Amplitude-rescaled Sel'kov glycolysis vector field on `ℝ²`. -/
def selkovScaledVectorField (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 0 + a * v 1 + v 0 ^ 2 * v 1 / 400, b - a * v 1 - v 0 ^ 2 * v 1 / 400]
/-- Definitional unfolding of `selkovScaledVectorField`. -/
theorem selkovScaledVectorField_def (a b : ℝ) : selkovScaledVectorField a b = fun v ↦ WithLp.toLp 2
    ![-v 0 + a * v 1 + v 0 ^ 2 * v 1 / 400, b - a * v 1 - v 0 ^ 2 * v 1 / 400] := by rfl
/-- Coordinate evaluation of `selkovScaledVectorField`. -/
@[simp, grind =] theorem selkovScaledVectorField_apply (a b : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : selkovScaledVectorField a b v i =
      (![-v 0 + a * v 1 + v 0 ^ 2 * v 1 / 400,
         b - a * v 1 - v 0 ^ 2 * v 1 / 400] : Fin 2 → ℝ) i := by rfl
/-- Smoothness (`C^∞`) of `selkovScaledVectorField`. -/
theorem contDiff_selkovScaledVectorField (a b : ℝ) :
    ContDiff ℝ ⊤ (selkovScaledVectorField a b) := by
  refine contDiff_toLp_fin fun i ↦ ?_; fin_cases i
  · change ContDiff ℝ ⊤ (fun v : _ ↦ -EuclideanSpace.proj 0 v +
      a * EuclideanSpace.proj 1 v + (EuclideanSpace.proj 0 v) ^ 2 * EuclideanSpace.proj 1 v / 400)
    fun_prop
  · change ContDiff ℝ ⊤ (fun v : _ ↦ b -
      a * EuclideanSpace.proj 1 v - (EuclideanSpace.proj 0 v) ^ 2 * EuclideanSpace.proj 1 v / 400)
    fun_prop

/-- Combined `(3, 2, 5)` Lorenz–Sel'kov block vector field on `ℝ⁵`. -/
def lorenzSelkovVectorField (σ ρ β a b : ℝ) : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  abnBlockVectorField (by decide : 3 + 2 ≤ 5)
    (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b)
/-- Definitional unfolding of `lorenzSelkovVectorField`. -/
theorem lorenzSelkovVectorField_def (σ ρ β a b : ℝ) : lorenzSelkovVectorField σ ρ β a b =
    abnBlockVectorField (by decide : 3 + 2 ≤ 5)
      (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b) := by rfl
/-- Evaluation of `lorenzSelkovVectorField`. -/
@[simp, grind =] theorem lorenzSelkovVectorField_apply (σ ρ β a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : lorenzSelkovVectorField σ ρ β a b x =
      abnBlockVectorField (by decide : 3 + 2 ≤ 5)
        (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b) x := by rfl
/-- `lorenzSelkovVectorField` is a `(3, 2, 5)`-vector field. -/
theorem isABNVectorField_lorenzSelkovVectorField (σ ρ β a b : ℝ) :
    IsABNVectorField 3 2 5 (lorenzSelkovVectorField σ ρ β a b) :=
  isABNVectorField_abnBlockVectorField (by decide : 3 + 2 ≤ 5)
    (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b)
/-- Smoothness (`C^∞`) of `lorenzSelkovVectorField`. -/
theorem contDiff_lorenzSelkovVectorField (σ ρ β a b : ℝ) :
    ContDiff ℝ ⊤ (lorenzSelkovVectorField σ ρ β a b) :=
  contDiff_abnBlockVectorField (by decide : 3 + 2 ≤ 5)
    (contDiff_lorenzPaperVectorField σ ρ β) (contDiff_selkovScaledVectorField a b)

/-- Combined `(3, 2, 5)` classical Lorenz–Sel'kov block vector field on `ℝ⁵` (`x y - β z`). -/
def lorenzClassicalSelkovVectorField (σ ρ β a b : ℝ) :
    EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
  abnBlockVectorField (by decide : 3 + 2 ≤ 5)
    (lorenzClassicalVectorField σ ρ β) (selkovScaledVectorField a b)
/-- Definitional unfolding of `lorenzClassicalSelkovVectorField`. -/
theorem lorenzClassicalSelkovVectorField_def (σ ρ β a b : ℝ) :
    lorenzClassicalSelkovVectorField σ ρ β a b = abnBlockVectorField (by decide : 3 + 2 ≤ 5)
      (lorenzClassicalVectorField σ ρ β) (selkovScaledVectorField a b) := by rfl
/-- Evaluation of `lorenzClassicalSelkovVectorField`. -/
@[simp, grind =] theorem lorenzClassicalSelkovVectorField_apply (σ ρ β a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : lorenzClassicalSelkovVectorField σ ρ β a b x =
      abnBlockVectorField (by decide : 3 + 2 ≤ 5)
        (lorenzClassicalVectorField σ ρ β) (selkovScaledVectorField a b) x := by rfl
/-- `lorenzClassicalSelkovVectorField` is a `(3, 2, 5)`-vector field. -/
theorem isABNVectorField_lorenzClassicalSelkovVectorField (σ ρ β a b : ℝ) :
    IsABNVectorField 3 2 5 (lorenzClassicalSelkovVectorField σ ρ β a b) :=
  isABNVectorField_abnBlockVectorField (by decide : 3 + 2 ≤ 5)
    (lorenzClassicalVectorField σ ρ β) (selkovScaledVectorField a b)
/-- Smoothness (`C^∞`) of `lorenzClassicalSelkovVectorField`. -/
theorem contDiff_lorenzClassicalSelkovVectorField (σ ρ β a b : ℝ) :
    ContDiff ℝ ⊤ (lorenzClassicalSelkovVectorField σ ρ β a b) :=
  contDiff_abnBlockVectorField (by decide : 3 + 2 ≤ 5)
    (contDiff_lorenzClassicalVectorField σ ρ β) (contDiff_selkovScaledVectorField a b)

/-- Printed `5 × 5` matrix `M⁻¹` stacking the five basis vectors as rows rather than columns. -/
def lsPrintedMinv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![(-1 : ℝ), 0, -1, -1, 0] | 1 => ![(1 : ℝ), -1, 0, 0, 0]
    | 2 => ![(0 : ℝ), 1, 1, 0, -1] | 3 => ![(1 : ℝ), 1, -1, 0, 0]
    | 4 => ![(0 : ℝ), 0, 1, -1, 1]
/-- Definitional unfolding of `lsPrintedMinv`. -/
theorem lsPrintedMinv_def : lsPrintedMinv = Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![(-1 : ℝ), 0, -1, -1, 0] | 1 => ![(1 : ℝ), -1, 0, 0, 0]
    | 2 => ![(0 : ℝ), 1, 1, 0, -1] | 3 => ![(1 : ℝ), 1, -1, 0, 0]
    | 4 => ![(0 : ℝ), 0, 1, -1, 1] := by rfl
/-- Entry evaluation of `lsPrintedMinv`. -/
@[simp, grind =] theorem lsPrintedMinv_apply (i j : Fin 5) :
    lsPrintedMinv i j = (match i with
      | 0 => ![(-1 : ℝ), 0, -1, -1, 0] | 1 => ![(1 : ℝ), -1, 0, 0, 0]
      | 2 => ![(0 : ℝ), 1, 1, 0, -1] | 3 => ![(1 : ℝ), 1, -1, 0, 0]
      | 4 => ![(0 : ℝ), 0, 1, -1, 1]) j := by rfl

/-- Printed `5 × 5` matrix `M` inverse to `lsPrintedMinv`. -/
def lsPrintedM : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 8 : ℝ) • Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![(-1 : ℝ), 4, 1, 3, 1] | 1 => ![(-1 : ℝ), -4, 1, 3, 1]
    | 2 => ![(-2 : ℝ), 0, 2, -2, 2] | 3 => ![(-5 : ℝ), -4, -3, -1, -3]
    | 4 => ![(-3 : ℝ), -4, -5, 1, 3]
/-- Definitional unfolding of `lsPrintedM`. -/
theorem lsPrintedM_def : lsPrintedM = (1 / 8 : ℝ) • Matrix.of fun i : Fin 5 ↦ match i with
    | 0 => ![(-1 : ℝ), 4, 1, 3, 1] | 1 => ![(-1 : ℝ), -4, 1, 3, 1]
    | 2 => ![(-2 : ℝ), 0, 2, -2, 2] | 3 => ![(-5 : ℝ), -4, -3, -1, -3]
    | 4 => ![(-3 : ℝ), -4, -5, 1, 3] := by rfl
/-- Entry evaluation of `lsPrintedM`. -/
@[simp, grind =] theorem lsPrintedM_apply (i j : Fin 5) :
    lsPrintedM i j = (1 / 8 : ℝ) * (match i with
      | 0 => ![(-1 : ℝ), 4, 1, 3, 1] | 1 => ![(-1 : ℝ), -4, 1, 3, 1]
      | 2 => ![(-2 : ℝ), 0, 2, -2, 2] | 3 => ![(-5 : ℝ), -4, -3, -1, -3]
      | 4 => ![(-3 : ℝ), -4, -5, 1, 3]) j := by rfl
/-- Left-inverse verification `lsPrintedM * lsPrintedMinv = 1`. -/
@[simp, grind =] theorem lsPrintedM_mul_lsPrintedMinv : lsPrintedM * lsPrintedMinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
/-- Right-inverse verification `lsPrintedMinv * lsPrintedM = 1`. -/
@[simp, grind =] theorem lsPrintedMinv_mul_lsPrintedM : lsPrintedMinv * lsPrintedM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

/-- Coordinate isomorphism `diamondComplex.HilbertChain 1 ≃L[ℝ] ℝ⁵` induced by `lsPrintedM`. -/
def lsPrintedCoordEquiv : diamondComplex.HilbertChain 1 ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  diamondChain1Equiv.toContinuousLinearEquiv.trans
    (matrixPairCLE lsPrintedM lsPrintedMinv lsPrintedM_mul_lsPrintedMinv
      lsPrintedMinv_mul_lsPrintedM)
/-- Forward evaluation of `lsPrintedCoordEquiv`. -/
@[simp, grind =] theorem lsPrintedCoordEquiv_apply (x : diamondComplex.HilbertChain 1) :
    lsPrintedCoordEquiv x = lsPrintedM.toEuclideanLin (diamondChain1Equiv x) := by rfl
/-- Inverse evaluation of `lsPrintedCoordEquiv`. -/
@[simp, grind =] theorem lsPrintedCoordEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 5)) :
    lsPrintedCoordEquiv.symm y = diamondChain1Equiv.symm (lsPrintedMinv.toEuclideanLin y) := by rfl

/-- Vector field `G(x) = lsPrintedMinv H(lsPrintedM x)` on `diamondComplex.HilbertChain 1` using
the printed matrices and `lorenzSelkovVectorField`. -/
def lsPrintedVectorField (σ ρ β a b : ℝ) (x : diamondComplex.HilbertChain 1) :
    diamondComplex.HilbertChain 1 :=
  lsPrintedCoordEquiv.symm (lorenzSelkovVectorField σ ρ β a b (lsPrintedCoordEquiv x))
/-- Definitional unfolding of `lsPrintedVectorField`. -/
theorem lsPrintedVectorField_def (σ ρ β a b : ℝ) : lsPrintedVectorField σ ρ β a b = fun x ↦
    lsPrintedCoordEquiv.symm (lorenzSelkovVectorField σ ρ β a b (lsPrintedCoordEquiv x)) := by rfl
/-- Pointwise evaluation of `lsPrintedVectorField`. -/
@[simp, grind =] theorem lsPrintedVectorField_apply (σ ρ β a b : ℝ)
    (x : diamondComplex.HilbertChain 1) : lsPrintedVectorField σ ρ β a b x =
      lsPrintedCoordEquiv.symm (lorenzSelkovVectorField σ ρ β a b (lsPrintedCoordEquiv x)) := by rfl

/-- Vector field `G(x) = lsPrintedMinv H(lsPrintedM x)` using `lorenzClassicalSelkovVectorField`. -/
def lsPrintedClassicalVectorField (σ ρ β a b : ℝ) (x : diamondComplex.HilbertChain 1) :
    diamondComplex.HilbertChain 1 :=
  lsPrintedCoordEquiv.symm (lorenzClassicalSelkovVectorField σ ρ β a b (lsPrintedCoordEquiv x))
/-- Definitional unfolding of `lsPrintedClassicalVectorField`. -/
theorem lsPrintedClassicalVectorField_def (σ ρ β a b : ℝ) :
    lsPrintedClassicalVectorField σ ρ β a b = fun x ↦ lsPrintedCoordEquiv.symm
      (lorenzClassicalSelkovVectorField σ ρ β a b (lsPrintedCoordEquiv x)) := by rfl
/-- Pointwise evaluation of `lsPrintedClassicalVectorField`. -/
@[simp, grind =] theorem lsPrintedClassicalVectorField_apply (σ ρ β a b : ℝ)
    (x : diamondComplex.HilbertChain 1) : lsPrintedClassicalVectorField σ ρ β a b x =
      lsPrintedCoordEquiv.symm
        (lorenzClassicalSelkovVectorField σ ρ β a b (lsPrintedCoordEquiv x)) := by rfl

private theorem not_simplicialCoupling_of_printed_eval
    (H : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    (hne : (lsB1Matrix.toEuclideanLin (lsPrintedMinv.toEuclideanLin (H 0))) 0 ≠
      (lsB1Matrix.toEuclideanLin
        (lsPrintedMinv.toEuclideanLin (H (WithLp.toLp 2 ![(2 : ℝ), -6, -4, -6, -2])))) 0) :
    ¬ ∃ (fDown : diamondComplex.PrevHilbertChain 1 → diamondComplex.PrevHilbertChain 1)
        (fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2),
        (fun x ↦ lsPrintedCoordEquiv.symm (H (lsPrintedCoordEquiv x))) =
          simplicialCoupling diamondComplex 1 fDown fUp := by
  rintro ⟨fDown, fUp, hEq⟩
  let x : diamondComplex.HilbertChain 1 :=
    (8 : ℝ) • boundaryUp diamondComplex 1 (diamondComplex.hilbertBasis 2 diamondT1)
  have hkill : ∀ z : diamondComplex.HilbertChain 1,
      boundaryDown diamondComplex 1 (upCoupling diamondComplex 1 fUp z) = 0 := fun z ↦ by
    rw [upCoupling_apply, ← ContinuousLinearMap.comp_apply, boundaryDown_comp_boundaryUp,
      zero_apply]
  have hBx : boundaryDown diamondComplex 1 (0 : diamondComplex.HilbertChain 1) =
      boundaryDown diamondComplex 1 x := by
    rw [map_zero, map_smul, ← ContinuousLinearMap.comp_apply, boundaryDown_comp_boundaryUp,
      zero_apply, smul_zero]
  have hcongr : boundaryDown diamondComplex 1
        (simplicialCoupling diamondComplex 1 fDown fUp 0) =
      boundaryDown diamondComplex 1 (simplicialCoupling diamondComplex 1 fDown fUp x) := by
    simp only [simplicialCoupling_apply, map_add, hkill, add_zero, downCoupling_apply, hBx]
  rw [← hEq] at hcongr
  have hv0 := congrArg (fun z : diamondComplex.HilbertChain 0 ↦ diamondChain0Equiv z 0) hcongr
  dsimp only at hv0
  rw [diamond_boundaryDown_one_eq, diamond_boundaryDown_one_eq, map_zero,
    lsPrintedCoordEquiv_symm_apply, lsPrintedCoordEquiv_symm_apply,
    diamondChain1Equiv.apply_symm_apply, diamondChain1Equiv.apply_symm_apply] at hv0
  have hx_coord : lsPrintedCoordEquiv x = WithLp.toLp 2 ![(2 : ℝ), -6, -4, -6, -2] := by
    rw [lsPrintedCoordEquiv_apply]
    have h1 : diamondChain1Equiv x =
        (8 : ℝ) • lsB2Matrix.toEuclideanLin (EuclideanSpace.single 0 1) := by
      change diamondChain1Equiv ((8 : ℝ) • boundaryUp diamondComplex 1
        (diamondComplex.hilbertBasis 2 (lsTriangleEquiv.symm 0))) = _
      rw [map_smul, diamond_boundaryUp_one_eq,
        show diamondChain2Equiv = chainFinIsometryEquiv lsTriangleEquiv from rfl,
        chainFinIsometryEquiv_hilbertBasis]
    rw [h1]
    exact PiLp.ext fun i ↦ by fin_cases i <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
  rw [hx_coord] at hv0; exact hne hv0

/-- Counterexample refuting the printed row-stacked matrix `lsPrintedMinv`: at the plotted
parameters `(σ, ρ, β, a, b) = (10, 28, 8/3, 1/10, 3/2)`, `lsPrintedVectorField` is not equal to
`simplicialCoupling diamondComplex 1 fDown fUp` for any maps `fDown` and `fUp`. -/
theorem lorenzSelkov_printed_not_simplicialCoupling :
    ¬ ∃ (fDown : diamondComplex.PrevHilbertChain 1 → diamondComplex.PrevHilbertChain 1)
        (fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2),
        lsPrintedVectorField 10 28 (8 / 3) (1 / 10) (3 / 2) =
          simplicialCoupling diamondComplex 1 fDown fUp := by
  rw [lsPrintedVectorField_def]; refine not_simplicialCoupling_of_printed_eval _ ?_
  simp [-abnBlockVectorField_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_five, abn325_ofLp]; norm_num
/-- Counterexample refuting `lsPrintedMinv` under the classical Lorenz third component `x y - β z`
as well, at `(σ, ρ, β, a, b) = (10, 28, 8/3, 1/10, 3/2)`. -/
theorem lorenzClassicalSelkov_printed_not_simplicialCoupling :
    ¬ ∃ (fDown : diamondComplex.PrevHilbertChain 1 → diamondComplex.PrevHilbertChain 1)
        (fUp : diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2),
        lsPrintedClassicalVectorField 10 28 (8 / 3) (1 / 10) (3 / 2) =
          simplicialCoupling diamondComplex 1 fDown fUp := by
  rw [lsPrintedClassicalVectorField_def]; refine not_simplicialCoupling_of_printed_eval _ ?_
  simp [-abnBlockVectorField_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_five, abn325_ofLp]; norm_num

/-- Repaired `5 × 5` basis matrix `lsTransposedMinv := lsPrintedMinvᵀ`, placing the first three
rows of `B₁` and the two columns of `B₂` as columns. -/
def lsTransposedMinv : Matrix (Fin 5) (Fin 5) ℝ := lsPrintedMinv.transpose
/-- Definitional unfolding of `lsTransposedMinv`. -/
theorem lsTransposedMinv_def : lsTransposedMinv = lsPrintedMinv.transpose := by rfl
/-- Entry evaluation of `lsTransposedMinv`. -/
@[simp, grind =] theorem lsTransposedMinv_apply (i j : Fin 5) :
    lsTransposedMinv i j = lsPrintedMinv j i := by rfl

/-- Repaired `5 × 5` inverse matrix `lsTransposedM := lsPrintedMᵀ`. -/
def lsTransposedM : Matrix (Fin 5) (Fin 5) ℝ := lsPrintedM.transpose
/-- Definitional unfolding of `lsTransposedM`. -/
theorem lsTransposedM_def : lsTransposedM = lsPrintedM.transpose := by rfl
/-- Entry evaluation of `lsTransposedM`. -/
@[simp, grind =] theorem lsTransposedM_apply (i j : Fin 5) :
    lsTransposedM i j = lsPrintedM j i := by rfl

/-- Left-inverse verification `lsTransposedM * lsTransposedMinv = 1`. -/
@[simp, grind =] theorem lsTransposedM_mul_lsTransposedMinv :
    lsTransposedM * lsTransposedMinv = 1 := by
  rw [lsTransposedM_def, lsTransposedMinv_def, ← Matrix.transpose_mul,
    lsPrintedMinv_mul_lsPrintedM, Matrix.transpose_one]
/-- Right-inverse verification `lsTransposedMinv * lsTransposedM = 1`. -/
@[simp, grind =] theorem lsTransposedMinv_mul_lsTransposedM :
    lsTransposedMinv * lsTransposedM = 1 := by
  rw [lsTransposedMinv_def, lsTransposedM_def, ← Matrix.transpose_mul,
    lsPrintedM_mul_lsPrintedMinv, Matrix.transpose_one]

/-- Repaired coordinate isomorphism `diamondComplex.HilbertChain 1 ≃L[ℝ] ℝ⁵`. -/
def lsTransposedCoordEquiv : diamondComplex.HilbertChain 1 ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  diamondChain1Equiv.toContinuousLinearEquiv.trans
    (matrixPairCLE lsTransposedM lsTransposedMinv lsTransposedM_mul_lsTransposedMinv
      lsTransposedMinv_mul_lsTransposedM)
/-- Forward evaluation of `lsTransposedCoordEquiv`. -/
@[simp, grind =] theorem lsTransposedCoordEquiv_apply (x : diamondComplex.HilbertChain 1) :
    lsTransposedCoordEquiv x = lsTransposedM.toEuclideanLin (diamondChain1Equiv x) := by rfl
/-- Inverse evaluation of `lsTransposedCoordEquiv`. -/
@[simp, grind =] theorem lsTransposedCoordEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 5)) :
    lsTransposedCoordEquiv.symm y =
      diamondChain1Equiv.symm (lsTransposedMinv.toEuclideanLin y) := by rfl

/-- Basis specification for `lsTransposedMinv`: the first three standard basis vectors map to the
first three rows of `lsB1Matrix` (in `range B₁*`), and the last two map to the two columns of
`lsB2Matrix` (in `range B₂`). -/
theorem lsTransposedMinv_basis_spec :
    (∀ j : Fin 3, lsTransposedMinv.toEuclideanLin (EuclideanSpace.single ⟨j, by omega⟩ 1) =
      WithLp.toLp 2 (lsB1Matrix ⟨j, by omega⟩)) ∧
    (∀ k : Fin 2, lsTransposedMinv.toEuclideanLin (EuclideanSpace.single ⟨3 + k, by omega⟩ 1) =
      WithLp.toLp 2 fun i ↦ lsB2Matrix i k) ∧
    (∀ j : Fin 3, lsTransposedCoordEquiv.symm (EuclideanSpace.single ⟨j, by omega⟩ 1) =
      ContinuousLinearMap.adjoint (boundaryUp diamondComplex 0)
        (diamondComplex.hilbertBasis 0 (diamondVertex ⟨j, by omega⟩))) ∧
    (lsTransposedCoordEquiv.symm (EuclideanSpace.single 3 1) =
      boundaryUp diamondComplex 1 (diamondComplex.hilbertBasis 2 diamondT1)) ∧
    (lsTransposedCoordEquiv.symm (EuclideanSpace.single 4 1) =
      boundaryUp diamondComplex 1 (diamondComplex.hilbertBasis 2 diamondT2)) := by
  refine ⟨fun j ↦ ?_, fun k ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j <;> (refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [Matrix.toLpLin_apply])
  · fin_cases k <;> (refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [Matrix.toLpLin_apply])
  · apply diamondChain1Equiv.injective
    rw [lsTransposedCoordEquiv_symm_apply, diamondChain1Equiv.apply_symm_apply,
      diamond_adjoint_boundaryUp_zero_eq,
      show diamondChain0Equiv = chainFinIsometryEquiv diamondCellZeroEquiv from rfl,
      ← diamondCellZeroEquiv_symm_apply, chainFinIsometryEquiv_hilbertBasis]
    fin_cases j <;> (refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp [Matrix.toLpLin_apply])
  · apply diamondChain1Equiv.injective
    rw [lsTransposedCoordEquiv_symm_apply, diamondChain1Equiv.apply_symm_apply,
      diamond_boundaryUp_one_eq,
      show diamondChain2Equiv = chainFinIsometryEquiv lsTriangleEquiv from rfl,
      show diamondT1 = lsTriangleEquiv.symm 0 from rfl, chainFinIsometryEquiv_hilbertBasis]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]
  · apply diamondChain1Equiv.injective
    rw [lsTransposedCoordEquiv_symm_apply, diamondChain1Equiv.apply_symm_apply,
      diamond_boundaryUp_one_eq,
      show diamondChain2Equiv = chainFinIsometryEquiv lsTriangleEquiv from rfl,
      show diamondT2 = lsTriangleEquiv.symm 1 from rfl, chainFinIsometryEquiv_hilbertBasis]
    exact PiLp.ext fun i ↦ by fin_cases i <;> simp [Matrix.toLpLin_apply]

private theorem lsTransposedCoordEquiv_mem_range_down_iff (x : diamondComplex.HilbertChain 1) :
    x ∈ LinearMap.range (ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1)).toLinearMap ↔
      lsTransposedCoordEquiv x 3 = 0 ∧ lsTransposedCoordEquiv x 4 = 0 := by
  let proj34 : diamondComplex.HilbertChain 1 →ₗ[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (3 : Fin 5)).toLinearMap.prod
      (EuclideanSpace.proj (4 : Fin 5)).toLinearMap).comp
      lsTransposedCoordEquiv.toLinearEquiv.toLinearMap
  let S : Submodule ℝ (diamondComplex.HilbertChain 1) := LinearMap.ker proj34
  have hle : S ≤ LinearMap.range
      (ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1)).toLinearMap := fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz; let y := lsTransposedCoordEquiv z
    have hy : y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 +
        y 2 • EuclideanSpace.single 2 1 := by
      conv_lhs => rw [euclidean_eq_sum_single y, Fin.sum_univ_five]
      rw [show y 3 = 0 from congrArg Prod.fst hz, show y 4 = 0 from congrArg Prod.snd hz,
        zero_smul, zero_smul, add_zero, add_zero]
    rw [(lsTransposedCoordEquiv.symm_apply_apply z).symm,
      show lsTransposedCoordEquiv z = y from rfl, hy, map_add, map_add, map_smul, map_smul,
      map_smul]
    have hc := lsTransposedMinv_basis_spec.2.2.1
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rw [show (0 : Fin 5) = ⟨(0 : Fin 3), by omega⟩ from rfl, hc 0]
      exact Submodule.smul_mem _ _ (adjoint_boundaryUp_mem_range_down diamondComplex 0 _)
    · rw [show (1 : Fin 5) = ⟨(1 : Fin 3), by omega⟩ from rfl, hc 1]
      exact Submodule.smul_mem _ _ (adjoint_boundaryUp_mem_range_down diamondComplex 0 _)
    · rw [show (2 : Fin 5) = ⟨(2 : Fin 3), by omega⟩ from rfl, hc 2]
      exact Submodule.smul_mem _ _ (adjoint_boundaryUp_mem_range_down diamondComplex 0 _)
  have hsurj : Function.Surjective proj34 := fun ⟨a, b⟩ ↦
    ⟨lsTransposedCoordEquiv.symm (a • EuclideanSpace.single 3 1 + b • EuclideanSpace.single 4 1),
      Prod.ext
        (by change lsTransposedCoordEquiv (lsTransposedCoordEquiv.symm _) 3 = a
            rw [lsTransposedCoordEquiv.apply_symm_apply]; simp)
        (by change lsTransposedCoordEquiv (lsTransposedCoordEquiv.symm _) 4 = b
            rw [lsTransposedCoordEquiv.apply_symm_apply]; simp)⟩
  have hfin : Module.finrank ℝ S = Module.finrank ℝ (LinearMap.range
      (ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1)).toLinearMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj34
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      finrank_diamondHilbertChain_one] at hrn
    rw [← downRank_def, downRank_diamondComplex_one]; dsimp only [S]; omega
  rw [← Submodule.eq_of_le_of_finrank_eq hle hfin]; exact Prod.ext_iff

private theorem lsTransposedCoordEquiv_mem_range_up_iff (x : diamondComplex.HilbertChain 1) :
    x ∈ LinearMap.range (boundaryUp diamondComplex 1).toLinearMap ↔
      lsTransposedCoordEquiv x 0 = 0 ∧ lsTransposedCoordEquiv x 1 = 0 ∧
        lsTransposedCoordEquiv x 2 = 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  · subst hz
    have hz_eq : boundaryUp diamondComplex 1 z =
        diamondChain2Equiv z 0 • lsTransposedCoordEquiv.symm (EuclideanSpace.single 3 1) +
        diamondChain2Equiv z 1 • lsTransposedCoordEquiv.symm (EuclideanSpace.single 4 1) := by
      rw [lsTransposedMinv_basis_spec.2.2.2.1, lsTransposedMinv_basis_spec.2.2.2.2]
      apply diamondChain1Equiv.injective
      change diamondChain1Equiv (boundaryUp diamondComplex 1 z) = diamondChain1Equiv
        (diamondChain2Equiv z 0 • boundaryUp diamondComplex 1
          (diamondComplex.hilbertBasis 2 (lsTriangleEquiv.symm 0)) +
         diamondChain2Equiv z 1 • boundaryUp diamondComplex 1
          (diamondComplex.hilbertBasis 2 (lsTriangleEquiv.symm 1)))
      rw [map_add, map_smul, map_smul, diamond_boundaryUp_one_eq, diamond_boundaryUp_one_eq,
        diamond_boundaryUp_one_eq,
        show diamondChain2Equiv = chainFinIsometryEquiv lsTriangleEquiv from rfl,
        chainFinIsometryEquiv_hilbertBasis, chainFinIsometryEquiv_hilbertBasis]
      exact PiLp.ext fun i ↦ by fin_cases i <;>
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [ContinuousLinearMap.coe_coe, hz_eq, map_add, map_smul, map_smul,
      lsTransposedCoordEquiv.apply_symm_apply, lsTransposedCoordEquiv.apply_symm_apply]; simp
  · let y := lsTransposedCoordEquiv x
    have hy : y = y 3 • EuclideanSpace.single 3 1 + y 4 • EuclideanSpace.single 4 1 := by
      conv_lhs => rw [euclidean_eq_sum_single y, Fin.sum_univ_five]
      dsimp only [y] at *; rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, zero_add, zero_add,
        zero_add]
    rw [(lsTransposedCoordEquiv.symm_apply_apply x).symm,
      show lsTransposedCoordEquiv x = y from rfl, hy, map_add, map_smul, map_smul,
      lsTransposedMinv_basis_spec.2.2.2.1, lsTransposedMinv_basis_spec.2.2.2.2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
      (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))

/-- Repaired conjugated vector field `lsTransposedMinv (H₁ ⊕ H₂)(lsTransposedM x)` on
`diamondComplex.HilbertChain 1` for arbitrary `H₁ : ℝ³ → ℝ³` and `H₂ : ℝ² → ℝ²`. -/
def lsTransposedGeneralTarget (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : diamondComplex.HilbertChain 1) : diamondComplex.HilbertChain 1 :=
  lsTransposedCoordEquiv.symm
    (abnBlockVectorField (by decide : 3 + 2 ≤ 5) H₁ H₂ (lsTransposedCoordEquiv x))
/-- Definitional unfolding of `lsTransposedGeneralTarget`. -/
theorem lsTransposedGeneralTarget_def (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    lsTransposedGeneralTarget H₁ H₂ = fun x ↦ lsTransposedCoordEquiv.symm
      (abnBlockVectorField (by decide : 3 + 2 ≤ 5) H₁ H₂ (lsTransposedCoordEquiv x)) := by rfl
/-- Pointwise evaluation of `lsTransposedGeneralTarget`. -/
@[simp, grind =] theorem lsTransposedGeneralTarget_apply
    (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : diamondComplex.HilbertChain 1) : lsTransposedGeneralTarget H₁ H₂ x =
      lsTransposedCoordEquiv.symm
        (abnBlockVectorField (by decide : 3 + 2 ≤ 5) H₁ H₂ (lsTransposedCoordEquiv x)) := by rfl

/-- Explicit Moore–Penrose lower input map `F₁^↓` for `lsTransposedGeneralTarget`. -/
def lsTransposedGeneralDownInput (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    diamondComplex.PrevHilbertChain 1 → diamondComplex.PrevHilbertChain 1 :=
  realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1))
    (lsTransposedGeneralTarget H₁ 0)
/-- Definitional unfolding of `lsTransposedGeneralDownInput`. -/
theorem lsTransposedGeneralDownInput_def
    (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : lsTransposedGeneralDownInput H₁ =
      realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1))
        (lsTransposedGeneralTarget H₁ 0) := by rfl
/-- Pointwise evaluation of `lsTransposedGeneralDownInput`. -/
@[simp, grind =] theorem lsTransposedGeneralDownInput_apply
    (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : diamondComplex.PrevHilbertChain 1) : lsTransposedGeneralDownInput H₁ y =
      realizedInputMap (ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1))
        (lsTransposedGeneralTarget H₁ 0) y := by rfl

/-- Explicit Moore–Penrose upper input map `F₁^↑` for `lsTransposedGeneralTarget`. -/
def lsTransposedGeneralUpInput (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    diamondComplex.HilbertChain 2 → diamondComplex.HilbertChain 2 :=
  realizedInputMap (boundaryUp diamondComplex 1) (lsTransposedGeneralTarget 0 H₂)
/-- Definitional unfolding of `lsTransposedGeneralUpInput`. -/
theorem lsTransposedGeneralUpInput_def
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : lsTransposedGeneralUpInput H₂ =
      realizedInputMap (boundaryUp diamondComplex 1) (lsTransposedGeneralTarget 0 H₂) := by rfl
/-- Pointwise evaluation of `lsTransposedGeneralUpInput`. -/
@[simp, grind =] theorem lsTransposedGeneralUpInput_apply
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : diamondComplex.HilbertChain 2) : lsTransposedGeneralUpInput H₂ z =
      realizedInputMap (boundaryUp diamondComplex 1) (lsTransposedGeneralTarget 0 H₂) z := by rfl

/-- General repaired realization on `diamondComplex`: for every `H₁ : ℝ³ → ℝ³` and
`H₂ : ℝ² → ℝ²`, `lsTransposedGeneralTarget H₁ H₂` equals
`simplicialCoupling diamondComplex 1` applied to `lsTransposedGeneralDownInput H₁` and
`lsTransposedGeneralUpInput H₂`, and is linearly conjugate to `abnBlockVectorField _ H₁ H₂`. -/
theorem lsTransposedGeneral_realization (H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    simplicialCoupling diamondComplex 1
        (lsTransposedGeneralDownInput H₁) (lsTransposedGeneralUpInput H₂) =
      lsTransposedGeneralTarget H₁ H₂ ∧
    AreLinearlyConjugate (lsTransposedGeneralTarget H₁ H₂)
      (abnBlockVectorField (by decide : 3 + 2 ≤ 5) H₁ H₂) := by
  let L₁ := ContinuousLinearMap.adjoint (boundaryDown diamondComplex 1)
  let L₂ := boundaryUp diamondComplex 1
  have hIndep₁ : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L₁).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L₁)).toLinearMap)
      (lsTransposedGeneralTarget H₁ 0) := by
    rw [isIndependentOfSubspace_iff]; rintro v₁ hv₁ v₂ _
    rw [ContinuousLinearMap.adjoint_adjoint,
      ker_boundaryDown_eq_range_boundaryUp_diamondComplex_one,
      lsTransposedCoordEquiv_mem_range_up_iff] at hv₁
    have hfst : ((finThreeBlockEquiv (by decide : 3 + 2 ≤ 5)).symm
        (lsTransposedCoordEquiv (v₁ + v₂))).1 =
        ((finThreeBlockEquiv (by decide : 3 + 2 ≤ 5)).symm (lsTransposedCoordEquiv v₂)).1 :=
      PiLp.ext fun i ↦ by
        rw [finThreeBlockEquiv_symm_fst_apply, finThreeBlockEquiv_symm_fst_apply,
          lsTransposedCoordEquiv.map_add, PiLp.add_apply]
        fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hv₁.1, hv₁.2.1,
          hv₁.2.2, zero_add]; rfl)
    simp only [lsTransposedGeneralTarget_apply, abnBlockVectorField_apply, Pi.zero_apply, hfst]
  have hRange₁ : Set.range (lsTransposedGeneralTarget H₁ 0) ⊆
      (LinearMap.range L₁.toLinearMap : Set (diamondComplex.HilbertChain 1)) := by
    rintro _ ⟨x, rfl⟩; rw [SetLike.mem_coe, lsTransposedCoordEquiv_mem_range_down_iff,
      lsTransposedGeneralTarget_apply, lsTransposedCoordEquiv.apply_symm_apply,
      abnBlockVectorField_apply, finThreeBlockEquiv_apply, finThreeBlockEquiv_apply]; simp
  have hIndep₂ : IsIndependentOfSubspace
      (LinearMap.ker (ContinuousLinearMap.adjoint L₂).toLinearMap)
      (LinearMap.range (ContinuousLinearMap.adjoint (moorePenroseCLM L₂)).toLinearMap)
      (lsTransposedGeneralTarget 0 H₂) := by
    rw [isIndependentOfSubspace_iff]; rintro v₁ hv₁ v₂ _
    rw [ker_adjoint_boundaryUp_eq_sup, harmonicSpace_diamondComplex_one, sup_bot_eq,
      lsTransposedCoordEquiv_mem_range_down_iff] at hv₁
    have hsnd : ((finThreeBlockEquiv (by decide : 3 + 2 ≤ 5)).symm
        (lsTransposedCoordEquiv (v₁ + v₂))).2.1 =
        ((finThreeBlockEquiv (by decide : 3 + 2 ≤ 5)).symm (lsTransposedCoordEquiv v₂)).2.1 :=
      PiLp.ext fun j ↦ by
        rw [finThreeBlockEquiv_symm_snd_fst_apply, finThreeBlockEquiv_symm_snd_fst_apply,
          lsTransposedCoordEquiv.map_add, PiLp.add_apply]
        fin_cases j <;> simp only [Fin.val_zero, add_zero, Fin.val_one, Nat.reduceAdd,
          Fin.reduceFinMk, hv₁.1, hv₁.2, zero_add]
    simp only [lsTransposedGeneralTarget_apply, abnBlockVectorField_apply, Pi.zero_apply, hsnd]
  have hRange₂ : Set.range (lsTransposedGeneralTarget 0 H₂) ⊆
      (LinearMap.range L₂.toLinearMap : Set (diamondComplex.HilbertChain 1)) := by
    rintro _ ⟨x, rfl⟩; rw [SetLike.mem_coe, lsTransposedCoordEquiv_mem_range_up_iff,
      lsTransposedGeneralTarget_apply, lsTransposedCoordEquiv.apply_symm_apply,
      abnBlockVectorField_apply, finThreeBlockEquiv_apply, finThreeBlockEquiv_apply,
      finThreeBlockEquiv_apply]; simp
  refine ⟨funext fun x ↦ ?_, areLinearlyConjugate_iff.mpr
    ⟨lsTransposedCoordEquiv.toLinearEquiv, fun x ↦ by
      rw [lsTransposedGeneralTarget_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        lsTransposedCoordEquiv.apply_symm_apply]⟩⟩
  have hd := comp_realizedInputMap_comp_adjoint L₁ hIndep₁ hRange₁ x
  rw [ContinuousLinearMap.adjoint_adjoint] at hd
  have hu := comp_realizedInputMap_comp_adjoint L₂ hIndep₂ hRange₂ x
  rw [simplicialCoupling_apply, downCoupling_apply, upCoupling_apply,
    lsTransposedGeneralDownInput_def, lsTransposedGeneralUpInput_def]
  change L₁ (realizedInputMap L₁ _ (boundaryDown diamondComplex 1 x)) +
      L₂ (realizedInputMap L₂ _ (ContinuousLinearMap.adjoint L₂ x)) = _
  rw [hd, hu, lsTransposedGeneralTarget_apply, lsTransposedGeneralTarget_apply,
    lsTransposedGeneralTarget_apply, ← map_add]
  congr 1; rw [abnBlockVectorField_apply, abnBlockVectorField_apply, abnBlockVectorField_apply,
    ← map_add (finThreeBlockEquiv _)]; congr 1; simp

private theorem contDiff_lsTransposedGeneralDownInput
    {H₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hH₁ : ContDiff ℝ ⊤ H₁) :
    ContDiff ℝ ⊤ (lsTransposedGeneralDownInput H₁) :=
  contDiff_realizedInputMap _ (lsTransposedCoordEquiv.symm.contDiff.comp
    ((contDiff_abnBlockVectorField (by decide : 3 + 2 ≤ 5) hH₁ contDiff_const).comp
      lsTransposedCoordEquiv.contDiff))
private theorem contDiff_lsTransposedGeneralUpInput
    {H₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH₂ : ContDiff ℝ ⊤ H₂) :
    ContDiff ℝ ⊤ (lsTransposedGeneralUpInput H₂) :=
  contDiff_realizedInputMap _ (lsTransposedCoordEquiv.symm.contDiff.comp
    ((contDiff_abnBlockVectorField (by decide : 3 + 2 ≤ 5) contDiff_const hH₂).comp
      lsTransposedCoordEquiv.contDiff))

/-- Repaired Lorenz–Sel'kov vector field on `diamondComplex.HilbertChain 1`. -/
def lsTransposedVectorField (σ ρ β a b : ℝ) :
    diamondComplex.HilbertChain 1 → diamondComplex.HilbertChain 1 :=
  lsTransposedGeneralTarget (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b)
/-- Definitional unfolding of `lsTransposedVectorField`. -/
theorem lsTransposedVectorField_def (σ ρ β a b : ℝ) : lsTransposedVectorField σ ρ β a b =
    lsTransposedGeneralTarget (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b) := by rfl
/-- Pointwise evaluation of `lsTransposedVectorField`. -/
@[simp, grind =] theorem lsTransposedVectorField_apply (σ ρ β a b : ℝ)
    (x : diamondComplex.HilbertChain 1) : lsTransposedVectorField σ ρ β a b x =
      lsTransposedCoordEquiv.symm
        (lorenzSelkovVectorField σ ρ β a b (lsTransposedCoordEquiv x)) := by rfl

/-- Sharp transposed repair for the Lorenz–Sel'kov `(3, 2, 5)`-system: for all parameters
`(σ, ρ, β, a, b)`, `lsTransposedVectorField σ ρ β a b` is realized identically as
`simplicialCoupling diamondComplex 1 fDown fUp` for explicit `C^∞` Moore–Penrose coupling maps
`fDown` and `fUp`, and is linearly conjugate to `lorenzSelkovVectorField σ ρ β a b`. -/
theorem lorenzSelkov_transposed_realization (σ ρ β a b : ℝ) :
    let fDown := lsTransposedGeneralDownInput (lorenzPaperVectorField σ ρ β)
    let fUp := lsTransposedGeneralUpInput (selkovScaledVectorField a b)
    ContDiff ℝ ⊤ fDown ∧ ContDiff ℝ ⊤ fUp ∧
      simplicialCoupling diamondComplex 1 fDown fUp = lsTransposedVectorField σ ρ β a b ∧
      AreLinearlyConjugate (lsTransposedVectorField σ ρ β a b)
        (lorenzSelkovVectorField σ ρ β a b) := by
  have hgen := lsTransposedGeneral_realization
    (lorenzPaperVectorField σ ρ β) (selkovScaledVectorField a b)
  exact ⟨contDiff_lsTransposedGeneralDownInput (contDiff_lorenzPaperVectorField σ ρ β),
    contDiff_lsTransposedGeneralUpInput (contDiff_selkovScaledVectorField a b), hgen.1, hgen.2⟩

/-- Repaired realization for the classical Lorenz–Sel'kov `(3, 2, 5)`-system (`x y - β z`) as
well, valid for all parameters `(σ, ρ, β, a, b)`. -/
theorem lorenzClassicalSelkov_transposed_realization (σ ρ β a b : ℝ) :
    let fDown := lsTransposedGeneralDownInput (lorenzClassicalVectorField σ ρ β)
    let fUp := lsTransposedGeneralUpInput (selkovScaledVectorField a b)
    ContDiff ℝ ⊤ fDown ∧ ContDiff ℝ ⊤ fUp ∧
      simplicialCoupling diamondComplex 1 fDown fUp =
        lsTransposedGeneralTarget (lorenzClassicalVectorField σ ρ β)
          (selkovScaledVectorField a b) ∧
      AreLinearlyConjugate (lsTransposedGeneralTarget (lorenzClassicalVectorField σ ρ β)
        (selkovScaledVectorField a b)) (lorenzClassicalSelkovVectorField σ ρ β a b) := by
  have hgen := lsTransposedGeneral_realization
    (lorenzClassicalVectorField σ ρ β) (selkovScaledVectorField a b)
  exact ⟨contDiff_lsTransposedGeneralDownInput (contDiff_lorenzClassicalVectorField σ ρ β),
    contDiff_lsTransposedGeneralUpInput (contDiff_selkovScaledVectorField a b), hgen.1, hgen.2⟩

end LorenzSelkov

end Papers.arxiv_2204_08350
