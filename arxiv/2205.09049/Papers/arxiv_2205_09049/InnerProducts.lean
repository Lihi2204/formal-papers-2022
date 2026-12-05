module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Cantarella, Tetsuo Deguchi, Clayton
   Shonkwiler, Erica Uehara, "Random graph embeddings with general edge potentials",
   arXiv:2205.09049 (v1), https://arxiv.org/abs/2205.09049. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09049.Defs
public import Papers.arxiv_2205_09049.LinearAlgebra
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Graph Inner Products, Partial Isometries, Incompatible Displacements, and Centered Embeddings

Formalizes Sections 2.3 and 2.4 together with the incompatible-displacement subspace `ID`, the
orthogonal group action of `O(d)`, and the centered-embedding theory and reconstruction algorithm of
Section 3 of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings with general edge
potentials* (`arXiv:2205.09049v1`), under standard Lean axioms:

- Nonstandard inner products `vcInner G` (`vcInnerMatrix G = (augLaplacianMatrix G)⁻¹`) on `VC V`
  and `vpInner G d` (`vpInnerMatrix G d = 1 ⊗ₖ augLaplacianMatrix G`) on `VP V d`, their positive
  definiteness on connected multigraphs, and Frobenius compatibility.
- The Ghosh–Boyd–Saberi inverse formula `(augLaplacianMatrix G)⁻¹ = L⁺ + (1 / |V|) • 1_{V × V}`,
  the factorization `L⁺ = ∂ᵀ⁺ ∘ₗ ∂⁺`, and Moore–Penrose invariance of `∂⁺`, `∂ᵀ⁺`, `L⁺`, and `∂*⁺`
  under replacing the standard inner products on `VC V` and `VP V d` by `vcInner` and `vpInner`.
- Partial isometries `IsPartialIsometry`, initial-space characterization `(ker A)ᗮ = range A⁺`, and
  proofs that `∂ : EC E → (VC V, vcInner)` and `∂* : (VP V d, vpInner) → ED E d` are partial
  isometries on connected multigraphs.
- Incompatible displacement space `ID G d = (range (bdyStar G d))ᗮ`, orthogonal projections
  `projIDSub` and `projID`, loop failure-to-close `failureToClose`, cycle-rank dimension formula
  `finrank (ID G d) = d * G.toGraph.cyclomaticNumber`, and exactness criterion.
- Isometric `O(d)` action `orthAct` on `VP V d`, `ED E d`, and `ID G d`, equivariance of `bdyStar`,
  `(bdyStar G d)⁺`, and `projID`, and `O(d)`-invariant measures `IsOrthInvariantED` and
  `IsOrthInvariantVP`.
- Center of mass `centerOfMass`, centered embeddings `IsCentered` / `centeredSubspace`, equality of
  all five characterizations of centered embeddings, correspondence between centered
  `O(d)`-invariant probability measures on `VP V d` and compatible displacement measures on
  `ED E d`, and the matrix-product reconstruction algorithm
  `vecEquivMatrix X = vecEquivMatrix W * mat(∂⁺)`.

## Main declarations

- `Papers.arxiv_2205_09049.vcInnerMatrix`, `Papers.arxiv_2205_09049.vcInner`,
  `Papers.arxiv_2205_09049.vpInnerMatrix`, `Papers.arxiv_2205_09049.vpInner`
- `Papers.arxiv_2205_09049.moorePenroseInverse_laplacian_eq`,
  `Papers.arxiv_2205_09049.vcInnerMatrix_toEuclideanLin_eq`,
  `Papers.arxiv_2205_09049.moorePenroseInverse_bdy_vcInner_eq`,
  `Papers.arxiv_2205_09049.moorePenroseInverse_bdy_adjoint_vcInner_eq`,
  `Papers.arxiv_2205_09049.moorePenroseInverse_laplacian_vcInner_eq`,
  `Papers.arxiv_2205_09049.moorePenroseInverse_bdyStar_eq`,
  `Papers.arxiv_2205_09049.moorePenroseInverse_bdyStar_vpInner_eq`
- `Papers.arxiv_2205_09049.IsPartialIsometry`,
  `Papers.arxiv_2205_09049.isPartialIsometry_bdy`,
  `Papers.arxiv_2205_09049.isPartialIsometry_bdyStar`
- `Papers.arxiv_2205_09049.ID`, `Papers.arxiv_2205_09049.projIDSub`,
  `Papers.arxiv_2205_09049.projID`, `Papers.arxiv_2205_09049.failureToClose`,
  `Papers.arxiv_2205_09049.orthAct`, `Papers.arxiv_2205_09049.orthActID`,
  `Papers.arxiv_2205_09049.IsOrthInvariantED`, `Papers.arxiv_2205_09049.IsOrthInvariantVP`
- `Papers.arxiv_2205_09049.centerOfMass`, `Papers.arxiv_2205_09049.IsCentered`,
  `Papers.arxiv_2205_09049.centeredSubspace`,
  `Papers.arxiv_2205_09049.range_bdyStar_moorePenroseInverse_eq_centeredSubspace`,
  `Papers.arxiv_2205_09049.exists_ed_measure_of_centered_orthInvariant`,
  `Papers.arxiv_2205_09049.existsUnique_centered_disp_eq`,
  `Papers.arxiv_2205_09049.vecEquivMatrix_bdyStar_moorePenroseInverse`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{def:VCprod and ECprod}`, `\label{def:VPprod and EDprod}`: `vcInnerMatrix`, `vcInner`,
  `posDef_vcInnerMatrix`, `vpInnerMatrix`, `vpInner`, `posDef_vpInnerMatrix`,
  `frobeniusInner_vpInner_eq`.
- `\label{eq:Ltilde inverse}`, `\label{cor:samesies star}`:
  `moorePenroseInverse_laplacian_eq`, `laplacian_comp_moorePenroseInverse_eq_bdy`,
  `moorePenroseInverse_comp_laplacian_eq_bdy`, `vcInnerMatrix_toEuclideanLin_eq`,
  `vcInnerMatrix_toEuclideanLin_eq_bdy`, `moorePenroseInverse_bdy_vcInner_eq`,
  `moorePenroseInverse_bdy_adjoint_vcInner_eq`, `moorePenroseInverse_laplacian_vcInner_eq`,
  `moorePenroseInverse_bdyStar_eq`, `moorePenroseInverse_bdyStar_vpInner_eq`.
- `\label{def:partial isometry}`,
  `\label{prop:bdystar is a partial isometry}`: `IsPartialIsometry`,
  `orthogonal_ker_eq_range_moorePenroseInverse`, `isPartialIsometry_bdy`, `vcInner_bdy_eq_inner`,
  `isPartialIsometry_bdyStar`, `inner_bdyStar_eq_vpInner`.
- Section 3 (`ID` definition & `\label{prop:basic ID properties}`): `ID`, `projIDSub`, `projID`,
  `failureToClose`, `finrank_ID_eq`, `failureToClose_projID_eq`,
  `mem_range_bdyStar_iff_failureToClose_eq_zero`, `disp_eq_iff_failureToClose_eq_zero`.
- Section 3–4 (`O(d)` action & invariance): `orthAct`, `orthActID`, `bdyStar_orthAct`,
  `bdyStar_moorePenroseInverse_orthAct`, `projID_orthAct`, `IsOrthInvariantED`, `IsOrthInvariantVP`.
- `\label{def:centered}`, and Reconstruction
  Algorithm: `centerOfMass`, `IsCentered`, `centeredSubspace`,
  `range_bdyStar_moorePenroseInverse_eq_centeredSubspace`,
  `centeredSubspace_eq_ker_onesMatrix_pullback`, `centeredSubspace_eq_range_bdy_adjoint_pullback`,
  `centeredSubspace_eq_orthogonal_ker_bdyStar`, `vpEquivHom_centeredSubspace_eq_annihilator`,
  `exists_ed_measure_of_centered_orthInvariant`, `existsUnique_centered_disp_eq`,
  `vecEquivMatrix_bdyStar_moorePenroseInverse`,
  `transpose_vecEquivMatrix_bdyStar_moorePenroseInverse`,
  `transpose_vecEquivMatrix_bdyStar_moorePenroseInverse_adjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09049

open Matrix InnerProductSpace MeasureTheory
open scoped BigOperators Kronecker RealInnerProductSpace Graph

/-! ### Nonstandard Inner Products on `VC` and `VP` -/

section GraphInnerProducts

/-- Matrix `L̃⁻¹` defining the nonstandard inner product on `VC V` in the vertex basis. -/
noncomputable def vcInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) : Matrix V V ℝ := (augLaplacianMatrix G)⁻¹

/-- Definitional expansion of `vcInnerMatrix`. -/
theorem vcInnerMatrix_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) : vcInnerMatrix G = (augLaplacianMatrix G)⁻¹ := by rfl

/-- On a connected multigraph `G`, `vcInnerMatrix G` is positive-definite. -/
theorem posDef_vcInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) : (vcInnerMatrix G).PosDef :=
  (posDef_augLaplacianMatrix hconn).inv

/-- On a connected multigraph `G`, `vcInnerMatrix G` is symmetric (`IsHermitian`). -/
theorem isHermitian_vcInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) : (vcInnerMatrix G).IsHermitian :=
  (posDef_vcInnerMatrix hconn).isHermitian

/-- Right-inverse identity `augLaplacianMatrix G * vcInnerMatrix G = 1` on connected `G`. -/
theorem augLaplacianMatrix_mul_vcInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    augLaplacianMatrix G * vcInnerMatrix G = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_augLaplacianMatrix hconn))

/-- Left-inverse identity `vcInnerMatrix G * augLaplacianMatrix G = 1` on connected `G`. -/
theorem vcInnerMatrix_mul_augLaplacianMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    vcInnerMatrix G * augLaplacianMatrix G = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_augLaplacianMatrix hconn))

/-- Inverse of `vcInnerMatrix G` recovers `augLaplacianMatrix G` on connected `G`. -/
theorem inv_vcInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    (vcInnerMatrix G)⁻¹ = augLaplacianMatrix G :=
  Matrix.nonsing_inv_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_augLaplacianMatrix hconn))

/-- Nonstandard inner product `⟨x, y⟩_{L̃⁻¹}` on `VC V`. -/
noncomputable def vcInner {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (x y : VC V) : ℝ := weightedInner (vcInnerMatrix G) x y

/-- Definitional expansion of `vcInner`. -/
theorem vcInner_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (x y : VC V) :
    vcInner G x y = weightedInner (vcInnerMatrix G) x y := by rfl

@[simp]
theorem vcInner_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (x y : VC V) :
    vcInner G x y = ⟪x, (vcInnerMatrix G).toEuclideanLin y⟫_ℝ := by
  rw [vcInner_def, weightedInner_apply]

/-- Matrix `I_d ⊗ₖ L̃` defining the nonstandard inner product on `VP V d`. -/
noncomputable def vpInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) : Matrix (Fin d × V) (Fin d × V) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ augLaplacianMatrix G

/-- Definitional expansion of `vpInnerMatrix`. -/
theorem vpInnerMatrix_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    vpInnerMatrix G d = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ augLaplacianMatrix G := by rfl

/-- On a connected multigraph `G`, `vpInnerMatrix G d` is positive-definite for all `d : ℕ`. -/
theorem posDef_vpInnerMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    (vpInnerMatrix G d).PosDef :=
  Matrix.PosDef.one.kronecker (posDef_augLaplacianMatrix hconn)

/-- Nonstandard inner product `⟨X, Y⟩_{L̃*}` on `VP V d`. -/
noncomputable def vpInner {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) (X Y : VP V d) : ℝ :=
  weightedInner (vpInnerMatrix G d) X Y

/-- Definitional expansion of `vpInner`. -/
theorem vpInner_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) (X Y : VP V d) :
    vpInner G d X Y = weightedInner (vpInnerMatrix G d) X Y := by rfl

@[simp]
theorem vpInner_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DirectedMultigraph V E) (d : ℕ) (X Y : VP V d) :
    vpInner G d X Y = ⟪X, (vpInnerMatrix G d).toEuclideanLin Y⟫_ℝ := by
  rw [vpInner_def, weightedInner_apply]

/-- On a connected multigraph `G`, `vpInner G d` coincides with the Frobenius inner product on
`Hom((VC V, vcInner G), ℝ^d)` induced by `vcInnerMatrix G` on `VC V` and `1` on `ℝ^d`. -/
theorem frobeniusInner_vpInner_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) (X Y : VP V d) :
    let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
    let _ : Fact (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := ⟨Matrix.PosDef.one⟩
    frobeniusInner
        ((WeightedEuclidean.ofEuclidean (Fin d) 1).toLinearMap ∘ₗ
          (vecEquivMatrix (Fin d) V X).toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).symm.toLinearMap)
        ((WeightedEuclidean.ofEuclidean (Fin d) 1).toLinearMap ∘ₗ
          (vecEquivMatrix (Fin d) V Y).toEuclideanLin ∘ₗ
          (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).symm.toLinearMap) =
      vpInner G d X Y := by
  dsimp only
  let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
  let _ : Fact (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := ⟨Matrix.PosDef.one⟩
  rw [frobeniusInner_weightedEuclidean_eq_weightedInner_kronecker, inv_vcInnerMatrix hconn,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← vpInnerMatrix_def, ← vpInner_def]

end GraphInnerProducts

/-! ### Ghosh–Boyd–Saberi Inverse Formula and Moore–Penrose Invariance -/

section MoorePenroseInvariance

private theorem bdy_adjoint_comp_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    (bdy G).adjoint ∘ₗ (bdy G).adjoint.moorePenroseInverse = (bdy G).moorePenroseInverse ∘ₗ bdy G :=
  by rw [LinearMap.moorePenroseInverse_adjoint, ← LinearMap.adjoint_comp,
    (bdy G).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'.adjoint_eq]

private theorem bdy_adjoint_moorePenroseInverse_comp_adjoint {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    (bdy G).adjoint.moorePenroseInverse ∘ₗ (bdy G).adjoint = bdy G ∘ₗ (bdy G).moorePenroseInverse :=
  by rw [LinearMap.moorePenroseInverse_adjoint, ← LinearMap.adjoint_comp,
    (bdy G).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp.adjoint_eq]

private theorem bdy_moorePenroseInverse_onesVec {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    (bdy G).moorePenroseInverse (onesVec V) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [ker_moorePenroseInverse]; ext e; simp

private theorem augLaplacian_comp_vcInnerMatrix {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    augLaplacian G ∘ₗ (vcInnerMatrix G).toEuclideanLin = LinearMap.id := by
  rw [augLaplacian_eq_toEuclideanLin, ← Matrix.toLpLin_mul_same,
    augLaplacianMatrix_mul_vcInnerMatrix hconn, Matrix.toLpLin_one]

/-- Factorization `(laplacian G)⁺ = ∂†⁺ ∘ₗ ∂⁺` of the Moore–Penrose pseudoinverse of the graph
Laplacian. -/
theorem moorePenroseInverse_laplacian_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    (laplacian G).moorePenroseInverse =
      (bdy G).adjoint.moorePenroseInverse ∘ₗ (bdy G).moorePenroseInverse := by
  let B := bdy G
  let M := B.adjoint.moorePenroseInverse ∘ₗ B.moorePenroseInverse
  have hB := B.isMoorePenroseInverse_moorePenroseInverse
  have hBadj := B.adjoint.isMoorePenroseInverse_moorePenroseInverse
  have hprojE : ∀ u, B.adjoint (B.adjoint.moorePenroseInverse u) = B.moorePenroseInverse (B u) :=
    fun u ↦ by simpa [B] using LinearMap.congr_fun (bdy_adjoint_comp_moorePenroseInverse G) u
  have hprojV : ∀ x, B.adjoint.moorePenroseInverse (B.adjoint x) = B (B.moorePenroseInverse x) :=
    fun x ↦ by
      simpa [B] using LinearMap.congr_fun (bdy_adjoint_moorePenroseInverse_comp_adjoint G) x
  have hLM : laplacian G ∘ₗ M = B ∘ₗ B.moorePenroseInverse := by
    ext1 x; simp only [laplacian_def, M, B, LinearMap.comp_apply]
    rw [hprojE _, hB.apply_apply_apply]
  have hML : M ∘ₗ laplacian G = B ∘ₗ B.moorePenroseInverse := by
    ext1 x; simp only [laplacian_def, M, B, LinearMap.comp_apply]
    rw [← hprojE _, hBadj.apply_apply_apply', hprojV _]
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, hLM ▸ hB.isSymmetric_comp, hML ▸ hB.isSymmetric_comp⟩
  · ext1 x
    have hx := LinearMap.congr_fun hLM (laplacian G x)
    simp only [LinearMap.comp_apply, M, B] at hx ⊢
    rw [hx, laplacian_def, LinearMap.comp_apply, hB.apply_apply_apply]
  · ext1 x
    have hx := LinearMap.congr_fun hML (M x)
    simp only [LinearMap.comp_apply, M, B] at hx ⊢
    rw [hx, ← hprojV _, hprojE _, hB.apply_apply_apply']

/-- Orthogonal projection identity `laplacian G ∘ₗ (laplacian G)⁺ = bdy G ∘ₗ (bdy G)⁺`. -/
theorem laplacian_comp_moorePenroseInverse_eq_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    laplacian G ∘ₗ (laplacian G).moorePenroseInverse = bdy G ∘ₗ (bdy G).moorePenroseInverse := by
  ext1 x
  rw [moorePenroseInverse_laplacian_eq, laplacian_def]
  simp only [LinearMap.comp_apply]
  have hx := LinearMap.congr_fun (bdy_adjoint_comp_moorePenroseInverse G)
    ((bdy G).moorePenroseInverse x)
  simp only [LinearMap.comp_apply] at hx
  rw [hx, (bdy G).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply]

/-- Orthogonal projection identity `(laplacian G)⁺ ∘ₗ laplacian G = bdy G ∘ₗ (bdy G)⁺`. -/
theorem moorePenroseInverse_comp_laplacian_eq_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    (laplacian G).moorePenroseInverse ∘ₗ laplacian G = bdy G ∘ₗ (bdy G).moorePenroseInverse := by
  ext1 x
  rw [moorePenroseInverse_laplacian_eq, laplacian_def]
  simp only [LinearMap.comp_apply]
  have hx := LinearMap.congr_fun (bdy_adjoint_comp_moorePenroseInverse G) ((bdy G).adjoint x)
  simp only [LinearMap.comp_apply] at hx
  rw [← hx, (bdy G).adjoint.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply']
  exact LinearMap.congr_fun (bdy_adjoint_moorePenroseInverse_comp_adjoint G) x

/-- Ghosh–Boyd–Saberi formula for `(vcInnerMatrix G).toEuclideanLin = L̃⁻¹`: on a connected
multigraph `G`, `L̃⁻¹ = L⁺ + (1 / |V|) • 1_{V × V}`. -/
theorem vcInnerMatrix_toEuclideanLin_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    (vcInnerMatrix G).toEuclideanLin =
      (laplacian G).moorePenroseInverse +
        ((1 / (Fintype.card V : ℝ)) • onesMatrix V V).toEuclideanLin := by
  obtain ⟨v₀, -⟩ := hconn.nonempty
  have : Nonempty V := ⟨v₀⟩
  let J := ((1 / (Fintype.card V : ℝ)) • onesMatrix V V).toEuclideanLin
  have hJbdy : ∀ w : EC E, J (bdy G w) = 0 := fun w ↦ by
    dsimp only [J]
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_onesMatrix_apply, sum_bdy_apply,
      zero_smul, smul_zero]
  have hrhs : augLaplacian G ∘ₗ ((laplacian G).moorePenroseInverse + J) = LinearMap.id := by
    have hsub : LinearMap.range (bdy G) ⊔ Submodule.span ℝ {onesVec V} = ⊤ := by
      rw [← range_onesMatrix, ← (ker_laplacian_eq hconn).2, ← orthogonal_range_eq_ker_adjoint]
      exact (LinearMap.range (bdy G)).sup_orthogonal_of_hasOrthogonalProjection
    refine sub_eq_zero.mp ?_
    rw [← LinearMap.ker_eq_top, ← top_le_iff, ← hsub, sup_le_iff]
    constructor
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        hJbdy w, add_zero, LinearMap.id_apply]
      have hrange : LinearMap.range (bdy G).adjoint.moorePenroseInverse =
          LinearMap.range (bdy G) := by rw [range_moorePenroseInverse, LinearMap.adjoint_adjoint]
      have hLw : (laplacian G).moorePenroseInverse (bdy G w) ∈ LinearMap.range (bdy G) := by
        rw [moorePenroseInverse_laplacian_eq, LinearMap.comp_apply, ← hrange]
        exact ⟨(bdy G).moorePenroseInverse (bdy G w), rfl⟩
      rw [augLaplacian_apply_of_mem_range_bdy G hLw]
      have hproj := LinearMap.congr_fun (laplacian_comp_moorePenroseInverse_eq_bdy G) (bdy G w)
      simp only [LinearMap.comp_apply] at hproj
      rw [hproj, (bdy G).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply w, sub_self]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply]
      have hL0 : (laplacian G).moorePenroseInverse (onesVec V) = 0 := by
        rw [moorePenroseInverse_laplacian_eq, LinearMap.comp_apply,
          bdy_moorePenroseInverse_onesVec, map_zero]
      have hJ1 : J (onesVec V) = onesVec V := by
        have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        dsimp only [J]
        rw [map_smul, LinearMap.smul_apply, toEuclideanLin_onesMatrix_onesVec, smul_smul,
          one_div_mul_cancel hcard, one_smul]
      rw [hL0, zero_add, hJ1, augLaplacian_onesVec, sub_self]
  ext1 x
  apply LinearMap.ker_eq_bot.mp (ker_augLaplacian_eq_bot hconn)
  simpa only [LinearMap.comp_apply] using
    LinearMap.congr_fun ((augLaplacian_comp_vcInnerMatrix hconn).trans hrhs.symm) x

/-- Factored Ghosh–Boyd–Saberi formula `L̃⁻¹ = ∂†⁺ ∘ₗ ∂⁺ + (1 / |V|) • 1_{V × V}` on a connected
multigraph `G`. -/
theorem vcInnerMatrix_toEuclideanLin_eq_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    (vcInnerMatrix G).toEuclideanLin =
      (bdy G).adjoint.moorePenroseInverse ∘ₗ (bdy G).moorePenroseInverse +
        ((1 / (Fintype.card V : ℝ)) • onesMatrix V V).toEuclideanLin := by
  rw [vcInnerMatrix_toEuclideanLin_eq hconn, moorePenroseInverse_laplacian_eq]

private theorem augLaplacian_comp_proj_range_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    augLaplacian G ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) = laplacian G := by
  have hB := (bdy G).isMoorePenroseInverse_moorePenroseInverse
  have hadj : (bdy G).adjoint ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) = (bdy G).adjoint := by
    rw [← LinearMap.adjoint_adjoint ((bdy G).adjoint ∘ₗ _), LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint, hB.isSymmetric_comp.adjoint_eq, LinearMap.comp_assoc,
      hB.comp_comp_self]
  ext1 x; simp only [LinearMap.comp_apply]
  rw [augLaplacian_apply_of_mem_range_bdy G ⟨(bdy G).moorePenroseInverse x, rfl⟩, laplacian_def]
  simpa only [LinearMap.comp_apply] using congrArg (bdy G) (LinearMap.congr_fun hadj x)

private theorem proj_range_bdy_comp_augLaplacian {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) :
    (bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ augLaplacian G = laplacian G := by
  ext1 x
  rw [LinearMap.comp_apply, augLaplacian_def, LinearMap.add_apply, map_add, LinearMap.comp_apply,
    LinearMap.comp_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_onesMatrix_apply, map_smul,
    map_smul, map_smul, bdy_moorePenroseInverse_onesVec, smul_zero, map_zero, smul_zero, add_zero,
    laplacian_def, LinearMap.comp_apply,
    (bdy G).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply]

private theorem isSymmetric_proj_range_bdy_vcInner {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
    let eV := WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)
    (eV.toLinearMap ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ
      eV.symm.toLinearMap).IsSymmetric := by
  dsimp only
  let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
  have hB := (bdy G).isMoorePenroseInverse_moorePenroseInverse
  have hLinv := augLaplacian_comp_vcInnerMatrix hconn
  have hcomm : (bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ (vcInnerMatrix G).toEuclideanLin =
      (vcInnerMatrix G).toEuclideanLin ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) := by
    ext1 x
    apply LinearMap.ker_eq_bot.mp (ker_augLaplacian_eq_bot hconn)
    have h1 : augLaplacian G (((bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ
        (vcInnerMatrix G).toEuclideanLin) x) =
          (laplacian G ∘ₗ (vcInnerMatrix G).toEuclideanLin) x := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_assoc, augLaplacian_comp_proj_range_bdy]
    have h2 : augLaplacian G (((vcInnerMatrix G).toEuclideanLin ∘ₗ
        (bdy G ∘ₗ (bdy G).moorePenroseInverse)) x) =
          (laplacian G ∘ₗ (vcInnerMatrix G).toEuclideanLin) x := by
      calc augLaplacian G (((vcInnerMatrix G).toEuclideanLin ∘ₗ
              (bdy G ∘ₗ (bdy G).moorePenroseInverse)) x)
          = (bdy G ∘ₗ (bdy G).moorePenroseInverse) x := by
              simpa [LinearMap.comp_assoc] using LinearMap.congr_fun hLinv
                ((bdy G ∘ₗ (bdy G).moorePenroseInverse) x)
        _ = ((bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ augLaplacian G ∘ₗ
              (vcInnerMatrix G).toEuclideanLin) x := by rw [hLinv, LinearMap.comp_id]
        _ = (laplacian G ∘ₗ (vcInnerMatrix G).toEuclideanLin) x := by
              rw [← LinearMap.comp_assoc, proj_range_bdy_comp_augLaplacian]
    exact h1.trans h2.symm
  intro x y
  rw [WeightedEuclidean.inner_eq_weightedInner, WeightedEuclidean.inner_eq_weightedInner]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WeightedEuclidean.ofEuclidean_val,
    WeightedEuclidean.ofEuclidean_symm_apply, weightedInner_apply]
  have hsym := hB.isSymmetric_comp x.val ((vcInnerMatrix G).toEuclideanLin y.val)
  simp only [LinearMap.comp_apply] at hsym
  rw [hsym]; congr 1
  exact LinearMap.congr_fun hcomm y.val

/-- On a connected multigraph `G`, the Moore–Penrose pseudoinverse of `∂ : EC E → (VC V, vcInner G)`
equals the Euclidean Moore–Penrose pseudoinverse `(bdy G).moorePenroseInverse`. -/
theorem moorePenroseInverse_bdy_vcInner_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
    ((WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).toLinearMap ∘ₗ
        bdy G).moorePenroseInverse =
      (bdy G).moorePenroseInverse ∘ₗ
        (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).symm.toLinearMap := by
  dsimp only
  let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
  let eV := WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)
  have hB := (bdy G).isMoorePenroseInverse_moorePenroseInverse
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, by simpa [LinearMap.comp_assoc] using isSymmetric_proj_range_bdy_vcInner hconn,
    ?_⟩
  · ext1 u; apply WeightedEuclidean.ext; simpa using hB.apply_apply_apply u
  · ext1 x; simpa using hB.apply_apply_apply' x.val
  · have hcomp : ((bdy G).moorePenroseInverse ∘ₗ eV.symm.toLinearMap) ∘ₗ
        (eV.toLinearMap ∘ₗ bdy G) = (bdy G).moorePenroseInverse ∘ₗ bdy G := by ext1 u; simp [eV]
    exact hcomp ▸ hB.isSymmetric_comp'

/-- On a connected multigraph `G`, the Moore–Penrose pseudoinverse of
`∂ᵀ : (VC V, vcInner G) → EC E` equals the Euclidean Moore–Penrose pseudoinverse
`(bdy G).adjoint.moorePenroseInverse`. -/
theorem moorePenroseInverse_bdy_adjoint_vcInner_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
    ((bdy G).adjoint ∘ₗ
        (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).symm.toLinearMap).moorePenroseInverse =
      (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).toLinearMap ∘ₗ
        (bdy G).adjoint.moorePenroseInverse := by
  dsimp only
  let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
  let eV := WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)
  have hB := (bdy G).isMoorePenroseInverse_moorePenroseInverse
  have hBadj := (bdy G).adjoint.isMoorePenroseInverse_moorePenroseInverse
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1 x; simpa using hBadj.apply_apply_apply x.val
  · ext1 u; apply WeightedEuclidean.ext; simpa using hBadj.apply_apply_apply' u
  · have hcomp : ((bdy G).adjoint ∘ₗ eV.symm.toLinearMap) ∘ₗ
        (eV.toLinearMap ∘ₗ (bdy G).adjoint.moorePenroseInverse) =
          (bdy G).moorePenroseInverse ∘ₗ bdy G := by
      rw [← bdy_adjoint_comp_moorePenroseInverse]; ext1 u; simp [eV]
    exact hcomp ▸ hB.isSymmetric_comp'
  · have hcomp : (eV.toLinearMap ∘ₗ (bdy G).adjoint.moorePenroseInverse) ∘ₗ
        ((bdy G).adjoint ∘ₗ eV.symm.toLinearMap) =
          eV.toLinearMap ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ eV.symm.toLinearMap := by
      rw [← bdy_adjoint_moorePenroseInverse_comp_adjoint]
      ext1 x; apply WeightedEuclidean.ext; simp [eV]
    exact hcomp ▸ isSymmetric_proj_range_bdy_vcInner hconn

/-- On a connected multigraph `G`, the Moore–Penrose pseudoinverse of `L` on `(VC V, vcInner G)`
equals the Euclidean Moore–Penrose pseudoinverse `(laplacian G).moorePenroseInverse`. -/
theorem moorePenroseInverse_laplacian_vcInner_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
    ((WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).toLinearMap ∘ₗ laplacian G ∘ₗ
        (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).symm.toLinearMap).moorePenroseInverse =
      (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).toLinearMap ∘ₗ
        (laplacian G).moorePenroseInverse ∘ₗ
        (WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).symm.toLinearMap := by
  dsimp only
  let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
  let eV := WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)
  have hL := (laplacian G).isMoorePenroseInverse_moorePenroseInverse
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1 x; apply WeightedEuclidean.ext; simpa using hL.apply_apply_apply x.val
  · ext1 x; apply WeightedEuclidean.ext; simpa using hL.apply_apply_apply' x.val
  · have hcomp : (eV.toLinearMap ∘ₗ laplacian G ∘ₗ eV.symm.toLinearMap) ∘ₗ
        (eV.toLinearMap ∘ₗ (laplacian G).moorePenroseInverse ∘ₗ eV.symm.toLinearMap) =
          eV.toLinearMap ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ eV.symm.toLinearMap := by
      rw [← laplacian_comp_moorePenroseInverse_eq_bdy]
      ext1 x; apply WeightedEuclidean.ext; simp [eV]
    exact hcomp ▸ isSymmetric_proj_range_bdy_vcInner hconn
  · have hcomp : (eV.toLinearMap ∘ₗ (laplacian G).moorePenroseInverse ∘ₗ eV.symm.toLinearMap) ∘ₗ
        (eV.toLinearMap ∘ₗ laplacian G ∘ₗ eV.symm.toLinearMap) =
          eV.toLinearMap ∘ₗ (bdy G ∘ₗ (bdy G).moorePenroseInverse) ∘ₗ eV.symm.toLinearMap := by
      rw [← moorePenroseInverse_comp_laplacian_eq_bdy]
      ext1 x; apply WeightedEuclidean.ext; simp [eV]
    exact hcomp ▸ isSymmetric_proj_range_bdy_vcInner hconn

/-- Contravariant formula `(bdyStar G d)⁺ = homPullbackEuclidean (Fin d) (bdy G)⁺` in standard
Euclidean inner products. -/
theorem moorePenroseInverse_bdyStar_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (bdyStar G d).moorePenroseInverse = homPullbackEuclidean (Fin d) (bdy G).moorePenroseInverse :=
  by rw [bdyStar_def, moorePenroseInverse_homPullbackEuclidean]

/-- On a connected multigraph `G`, `∂*⁺ : ED E d → (VP V d, vpInner G d)` coincides with the
standard Euclidean Moore–Penrose pseudoinverse `(bdyStar G d).moorePenroseInverse`. -/
theorem moorePenroseInverse_bdyStar_vpInner_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
    (bdyStar G d ∘ₗ
        (WeightedEuclidean.ofEuclidean (Fin d × V)
          (vpInnerMatrix G d)).symm.toLinearMap).moorePenroseInverse =
      (WeightedEuclidean.ofEuclidean (Fin d × V) (vpInnerMatrix G d)).toLinearMap ∘ₗ
        (bdyStar G d).moorePenroseInverse := by
  dsimp only
  let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
  let eVP := WeightedEuclidean.ofEuclidean (Fin d × V) (vpInnerMatrix G d)
  have hS := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse
  have hB := (bdy G).isMoorePenroseInverse_moorePenroseInverse
  let P : Matrix V V ℝ := Matrix.toEuclideanLin.symm (bdy G ∘ₗ (bdy G).moorePenroseInverse)
  have hP_eq : bdy G ∘ₗ (bdy G).moorePenroseInverse = P.toEuclideanLin :=
    (Matrix.toEuclideanLin.apply_symm_apply _).symm
  have hPT : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mp (hP_eq ▸ hB.isSymmetric_comp)).eq
  have hPA : P * augLaplacianMatrix G = laplacianMatrix G := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, ← hP_eq, ← augLaplacian_eq_toEuclideanLin,
      proj_range_bdy_comp_augLaplacian, laplacian_eq_toEuclideanLin]
  have hAP : augLaplacianMatrix G * P = laplacianMatrix G := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, ← hP_eq, ← augLaplacian_eq_toEuclideanLin,
      augLaplacian_comp_proj_range_bdy, laplacian_eq_toEuclideanLin]
  have hSS : (bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d =
      ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ P).toEuclideanLin := by
    rw [moorePenroseInverse_bdyStar_eq, bdyStar_def, ← homPullbackEuclidean_comp, hP_eq,
      homPullbackEuclidean_toEuclideanLin, hPT]
  symm
  rw [← LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext1 X; simpa using hS.apply_apply_apply X.val
  · ext1 W; apply WeightedEuclidean.ext; simpa using hS.apply_apply_apply' W
  · have hcomp : (bdyStar G d ∘ₗ eVP.symm.toLinearMap) ∘ₗ
        (eVP.toLinearMap ∘ₗ (bdyStar G d).moorePenroseInverse) =
          bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse := by ext1 W; simp [eVP]
    exact hcomp ▸ hS.isSymmetric_comp
  · intro X Y
    rw [WeightedEuclidean.inner_eq_weightedInner, WeightedEuclidean.inner_eq_weightedInner]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, WeightedEuclidean.ofEuclidean_val,
      WeightedEuclidean.ofEuclidean_symm_apply, weightedInner_apply]
    have hsym := hS.isSymmetric_comp' X.val ((vpInnerMatrix G d).toEuclideanLin Y.val)
    simp only [LinearMap.comp_apply] at hsym
    rw [hsym]; congr 1
    have hcomm : ((bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d) ∘ₗ
        (vpInnerMatrix G d).toEuclideanLin =
          (vpInnerMatrix G d).toEuclideanLin ∘ₗ
            ((bdyStar G d).moorePenroseInverse ∘ₗ bdyStar G d) := by
      rw [hSS, vpInnerMatrix_def, toEuclideanLin_kronecker_comp, toEuclideanLin_kronecker_comp,
        one_mul, hPA, hAP]
    exact LinearMap.congr_fun hcomm Y.val

end MoorePenroseInvariance

/-! ### Partial Isometries -/

section PartialIsometries

/-- A linear map `A : U →ₗ[ℝ] W` between real inner product spaces is a **partial isometry** if it
preserves inner products on its initial space `(LinearMap.ker A)ᗮ`. -/
def IsPartialIsometry {U W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : U →ₗ[ℝ] W) : Prop :=
  ∀ x ∈ (LinearMap.ker A)ᗮ, ∀ y ∈ (LinearMap.ker A)ᗮ, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ

/-- Definitional expansion of `IsPartialIsometry`. -/
theorem isPartialIsometry_def {U W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : U →ₗ[ℝ] W) :
    IsPartialIsometry A =
      (∀ x ∈ (LinearMap.ker A)ᗮ, ∀ y ∈ (LinearMap.ker A)ᗮ, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ) := by rfl

@[simp]
theorem isPartialIsometry_iff {U W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : U →ₗ[ℝ] W} :
    IsPartialIsometry A ↔
      ∀ x ∈ (LinearMap.ker A)ᗮ, ∀ y ∈ (LinearMap.ker A)ᗮ, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ := Iff.rfl

/-- In finite dimensions, the initial space `(LinearMap.ker A)ᗮ` equals
`LinearMap.range A.moorePenroseInverse`. -/
theorem orthogonal_ker_eq_range_moorePenroseInverse {U W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (A : U →ₗ[ℝ] W) :
    (LinearMap.ker A)ᗮ = LinearMap.range A.moorePenroseInverse := by
  rw [orthogonal_ker_eq_range_adjoint, range_moorePenroseInverse]

/-- On `(LinearMap.ker (bdy G))ᗮ ⊆ EC E`, `vcInner G (bdy G u) (bdy G w) = ⟪u, w⟫_ℝ` for any
connected multigraph `G`. -/
theorem vcInner_bdy_eq_inner {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected)
    {u w : EC E} (hu : u ∈ (LinearMap.ker (bdy G))ᗮ) (hw : w ∈ (LinearMap.ker (bdy G))ᗮ) :
    vcInner G (bdy G u) (bdy G w) = ⟪u, w⟫_ℝ := by
  have hB := (bdy G).isMoorePenroseInverse_moorePenroseInverse
  rw [orthogonal_ker_eq_range_moorePenroseInverse] at hu hw
  obtain ⟨xu, rfl⟩ := hu; obtain ⟨xw, rfl⟩ := hw
  have hones : ((1 / (Fintype.card V : ℝ)) • onesMatrix V V).toEuclideanLin
      (bdy G ((bdy G).moorePenroseInverse xw)) = 0 := by
    rw [map_smul, LinearMap.smul_apply, toEuclideanLin_onesMatrix_apply, sum_bdy_apply,
      zero_smul, smul_zero]
  rw [vcInner_apply, vcInnerMatrix_toEuclideanLin_eq_bdy hconn, LinearMap.add_apply, hones,
    add_zero, LinearMap.comp_apply, hB.apply_apply_apply' xw, LinearMap.moorePenroseInverse_adjoint,
    LinearMap.adjoint_inner_right]
  congr 1; exact hB.apply_apply_apply' xu

/-- On a connected multigraph `G`, `∂ : EC E → (VC V, vcInner G)` is a partial isometry. -/
theorem isPartialIsometry_bdy {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) :
    let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
    IsPartialIsometry
      ((WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)).toLinearMap ∘ₗ bdy G) := by
  dsimp only
  let _ : Fact (vcInnerMatrix G).PosDef := ⟨posDef_vcInnerMatrix hconn⟩
  let eV := WeightedEuclidean.ofEuclidean V (vcInnerMatrix G)
  have hker : LinearMap.ker (eV.toLinearMap ∘ₗ bdy G) = LinearMap.ker (bdy G) := by
    ext u; simp [eV]
  rw [isPartialIsometry_iff, hker]
  intro u hu w hw
  rw [LinearMap.comp_apply, LinearMap.comp_apply, WeightedEuclidean.inner_eq_weightedInner,
    LinearEquiv.coe_coe, WeightedEuclidean.ofEuclidean_val, WeightedEuclidean.ofEuclidean_val,
    ← vcInner_def]
  exact vcInner_bdy_eq_inner hconn hu hw

private theorem bdyStar_adjoint_eq_kronecker {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (bdyStar G d).adjoint = ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ bdyMatrix G).toEuclideanLin := by
  rw [bdyStar_eq_kronecker, ← transposeViaStar_eq_adjoint, transposeViaStar_toEuclideanLin,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose]

private theorem inner_bdyStar_eq_vpInner_of_mem_right {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : DirectedMultigraph V E) (d : ℕ)
    (X : VP V d) {Y : VP V d} (hY : Y ∈ (LinearMap.ker (bdyStar G d))ᗮ) :
    ⟪bdyStar G d X, bdyStar G d Y⟫_ℝ = vpInner G d X Y := by
  rw [orthogonal_ker_eq_range_adjoint] at hY
  obtain ⟨W, rfl⟩ := hY
  have hSadj := bdyStar_adjoint_eq_kronecker G d
  have hBS : (bdyStar G d).adjoint ∘ₗ bdyStar G d =
      ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ laplacianMatrix G).toEuclideanLin := by
    rw [hSadj, bdyStar_eq_kronecker, toEuclideanLin_kronecker_comp, one_mul, ← laplacianMatrix_def]
  have hones : (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
      ((1 / (Fintype.card V : ℝ)) • onesMatrix V V)).toEuclideanLin)
        ((bdyStar G d).adjoint W) = 0 := by
    rw [hSadj, ← LinearMap.comp_apply, toEuclideanLin_kronecker_comp, one_mul,
      Matrix.smul_mul, onesMatrix_mul_bdyMatrix, smul_zero, Matrix.kronecker_zero, map_zero,
      LinearMap.zero_apply]
  have hsplit : (vpInnerMatrix G d).toEuclideanLin =
      (bdyStar G d).adjoint ∘ₗ bdyStar G d +
        ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
          ((1 / (Fintype.card V : ℝ)) • onesMatrix V V)).toEuclideanLin := by
    rw [vpInnerMatrix_def, augLaplacianMatrix_def, Matrix.kronecker_add, map_add, hBS]
  rw [vpInner_apply, hsplit, LinearMap.add_apply, hones, add_zero, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right]

/-- The linear equivalence `WeightedEuclidean.ofEuclidean (Fin d × V) (vpInnerMatrix G d)` maps the
Euclidean orthogonal complement `(LinearMap.ker (bdyStar G d))ᗮ` onto the `vpInner`-orthogonal
complement `(LinearMap.ker (bdyStar G d ∘ₗ ...))ᗮ`. -/
theorem map_orthogonal_ker_bdyStar_vpInner {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
    let eVP := WeightedEuclidean.ofEuclidean (Fin d × V) (vpInnerMatrix G d)
    Submodule.map eVP.toLinearMap (LinearMap.ker (bdyStar G d))ᗮ =
      (LinearMap.ker (bdyStar G d ∘ₗ eVP.symm.toLinearMap))ᗮ := by
  dsimp only
  let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
  rw [orthogonal_ker_eq_range_moorePenroseInverse (bdyStar G d),
    orthogonal_ker_eq_range_moorePenroseInverse,
    moorePenroseInverse_bdyStar_vpInner_eq hconn d, LinearMap.range_comp]

/-- On a connected multigraph `G`, `∂* : (VP V d, vpInner G d) → ED E d` is a partial isometry. -/
theorem isPartialIsometry_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
    IsPartialIsometry
      (bdyStar G d ∘ₗ
        (WeightedEuclidean.ofEuclidean (Fin d × V) (vpInnerMatrix G d)).symm.toLinearMap) := by
  dsimp only
  let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
  rw [isPartialIsometry_iff, ← map_orthogonal_ker_bdyStar_vpInner hconn d]
  rintro _ ⟨X, -, rfl⟩ _ ⟨Y, hY, rfl⟩
  simpa [WeightedEuclidean.inner_eq_weightedInner, ← vpInner_def] using
    inner_bdyStar_eq_vpInner_of_mem_right G d X hY

/-- On `(LinearMap.ker (bdyStar G d))ᗮ ⊆ VP V d` (standard inner product),
`⟪bdyStar G d X, bdyStar G d Y⟫_ℝ = vpInner G d X Y` for any connected multigraph `G`. -/
theorem inner_bdyStar_eq_vpInner {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {X Y : VP V d} (hX : X ∈ (LinearMap.ker (bdyStar G d))ᗮ)
    (hY : Y ∈ (LinearMap.ker (bdyStar G d))ᗮ) :
    ⟪bdyStar G d X, bdyStar G d Y⟫_ℝ = vpInner G d X Y := by
  let _ : Fact (vpInnerMatrix G d).PosDef := ⟨posDef_vpInnerMatrix hconn d⟩
  let eVP := WeightedEuclidean.ofEuclidean (Fin d × V) (vpInnerMatrix G d)
  have hX' : eVP X ∈ (LinearMap.ker (bdyStar G d ∘ₗ eVP.symm.toLinearMap))ᗮ :=
    (map_orthogonal_ker_bdyStar_vpInner hconn d) ▸ ⟨X, hX, rfl⟩
  have hY' : eVP Y ∈ (LinearMap.ker (bdyStar G d ∘ₗ eVP.symm.toLinearMap))ᗮ :=
    (map_orthogonal_ker_bdyStar_vpInner hconn d) ▸ ⟨Y, hY, rfl⟩
  simpa [eVP, WeightedEuclidean.inner_eq_weightedInner, ← vpInner_def] using
    (isPartialIsometry_iff.mp (isPartialIsometry_bdyStar hconn d)) (eVP X) hX' (eVP Y) hY'

end PartialIsometries

/-! ### Incompatible Displacement Space `ID` and Loop Failure to Close -/

section IncompatibleDisplacements

/-- Incompatible displacement subspace `ID G d = (LinearMap.range (bdyStar G d))ᗮ ⊆ ED E d`. -/
noncomputable def ID {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : Submodule ℝ (ED E d) :=
  (LinearMap.range (bdyStar G d))ᗮ

/-- Definitional expansion of `ID`. -/
theorem ID_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : ID G d = (LinearMap.range (bdyStar G d))ᗮ := by rfl

/-- `ID G d` equals `LinearMap.ker (bdyStar G d).adjoint`. -/
theorem ID_eq_ker_bdyStar_adjoint {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : ID G d = LinearMap.ker (bdyStar G d).adjoint := by
  rw [ID_def, orthogonal_range_eq_ker_adjoint]

/-- `ID G d` equals `LinearMap.ker (bdyStar G d).moorePenroseInverse`. -/
theorem ID_eq_ker_bdyStar_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    ID G d = LinearMap.ker (bdyStar G d).moorePenroseInverse := by
  rw [ID_eq_ker_bdyStar_adjoint, ker_moorePenroseInverse]

/-- Orthogonal complement `(ID G d)ᗮ` recovers `LinearMap.range (bdyStar G d)`. -/
@[simp]
theorem orthogonal_ID {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : (ID G d)ᗮ = LinearMap.range (bdyStar G d) := by
  rw [ID_def, Submodule.orthogonal_orthogonal]

/-- Continuous orthogonal projection `projIDSub G d : ED E d →L[ℝ] ID G d` onto `ID G d`. -/
noncomputable def projIDSub {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : ED E d →L[ℝ] ID G d :=
  (ID G d).orthogonalProjectionOnto

/-- Definitional expansion of `projIDSub`. -/
theorem projIDSub_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : projIDSub G d = (ID G d).orthogonalProjectionOnto := by
  rfl

/-- Underlying linear map of `projIDSub G d` equals `(ID G d).orthogonalProjectionOnto`. -/
theorem projIDSub_toLinearMap_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    (projIDSub G d).toLinearMap = (ID G d).orthogonalProjectionOnto.toLinearMap := by rfl

/-- Ambient orthogonal projection `projID G d : ED E d →ₗ[ℝ] ED E d` onto `ID G d`. -/
noncomputable def projID {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : ED E d →ₗ[ℝ] ED E d :=
  (Submodule.starProjection (ID G d)).toLinearMap

/-- Definitional expansion of `projID`. -/
theorem projID_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    projID G d = (Submodule.starProjection (ID G d)).toLinearMap := by rfl

@[simp]
theorem coe_projIDSub_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ED E d) :
    (projIDSub G d W : ED E d) = projID G d W := by rfl

@[simp]
theorem projID_apply_mem {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ED E d) : projID G d W ∈ ID G d :=
  Submodule.starProjection_apply_mem (ID G d) W

/-- Formula `projID G d = id - bdyStar G d ∘ₗ (bdyStar G d)⁺`. -/
theorem projID_eq_id_sub_comp_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    projID G d = LinearMap.id - bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse := by
  ext1 W
  rw [projID_def, ID_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_orthogonal_val,
    LinearMap.sub_apply, LinearMap.id_apply, ← ContinuousLinearMap.coe_coe,
    ← comp_moorePenroseInverse_eq_starProjection]

/-- For every `W : ED E d`, `W - projID G d W ∈ LinearMap.range (bdyStar G d)`. -/
theorem sub_projID_mem_range_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ED E d) :
    W - projID G d W ∈ LinearMap.range (bdyStar G d) := by
  rw [← orthogonal_ID, projID_def, ContinuousLinearMap.coe_coe]
  exact Submodule.sub_starProjection_mem_orthogonal W

/-- Kernel of `projID G d` equals `LinearMap.range (bdyStar G d)`. -/
theorem ker_projID_eq_range_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    LinearMap.ker (projID G d) = LinearMap.range (bdyStar G d) := by
  ext W
  rw [LinearMap.mem_ker, projID_def, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_apply_eq_zero_iff, orthogonal_ID]

/-- Failure to close `W(ℓ) ∈ ℝ^d` of an edge displacement `W : ED E d` around a chain `ℓ : EC E`. -/
noncomputable def failureToClose {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (W : ED E d) (ℓ : EC E) : EuclideanSpace ℝ (Fin d) := edEquivHom E d W ℓ

/-- Definitional expansion of `failureToClose`. -/
theorem failureToClose_def {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (W : ED E d) (ℓ : EC E) : failureToClose W ℓ = edEquivHom E d W ℓ := by rfl

@[simp]
theorem failureToClose_apply {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (W : ED E d) (ℓ : EC E) (k : Fin d) :
    failureToClose W ℓ k = ∑ e : E, W (k, e) * ℓ e := by rw [failureToClose_def, edEquivHom_apply]

private noncomputable def idEquivPiLoopSpace {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) : (Fin d → loopSpace G) ≃ₗ[ℝ] ID G d where
  toFun f :=
    ⟨WithLp.toLp 2 fun ke : Fin d × E ↦ (f ke.1 : EC E) ke.2, by
      rw [ID_eq_ker_bdyStar_adjoint, LinearMap.mem_ker, bdyStar_adjoint_eq_kronecker]
      ext ⟨k, v⟩
      have hk : bdy G (f k : EC E) v = 0 := by rw [(mem_loopSpace G _).mp (f k).2]; rfl
      rw [bdy_def] at hk
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] using hk⟩
  map_add' _ _ := by ext ke; rfl
  map_smul' _ _ := by ext ke; rfl
  invFun W k :=
    ⟨WithLp.toLp 2 fun e : E ↦ W.1 (k, e), by
      rw [mem_loopSpace, bdy_def]
      have hW : W.1 ∈ LinearMap.ker (bdyStar G d).adjoint :=
        (ID_eq_ker_bdyStar_adjoint G d) ▸ W.2
      rw [LinearMap.mem_ker, bdyStar_adjoint_eq_kronecker] at hW
      ext v
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] using
        congrArg (fun Y : VP V d ↦ Y (k, v)) hW⟩
  left_inv _ := by ext k e; rfl
  right_inv _ := by ext ⟨k, e⟩; rfl

/-- Dimension formula `Module.finrank ℝ (ID G d) = d * G.toGraph.cyclomaticNumber` for any directed
multigraph `G` and ambient dimension `d`. -/
theorem finrank_ID_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) :
    Module.finrank ℝ (ID G d) = d * G.toGraph.cyclomaticNumber := by
  rw [← (idEquivPiLoopSpace G d).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_loopSpace_eq_cyclomaticNumber]

/-- Orthogonal projection onto `ID G d` preserves the failure to close around every loop
`ℓ ∈ loopSpace G`. -/
theorem failureToClose_projID_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (W : ED E d) {ℓ : EC E} (hℓ : ℓ ∈ loopSpace G) :
    failureToClose (projID G d W) ℓ = failureToClose W ℓ := by
  have hmem : W - projID G d W ∈ (LinearMap.range (bdyStar G d) : Set (ED E d)) :=
    sub_projID_mem_range_bdyStar G d W
  rw [range_bdyStar_eq] at hmem
  have hzero := hmem ℓ hℓ
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hzero
  rw [failureToClose_def, failureToClose_def, hzero]

/-- An edge displacement `W : ED E d` lies in `LinearMap.range (bdyStar G d)` if and only if its
failure to close around every loop `ℓ ∈ loopSpace G` vanishes. -/
theorem mem_range_bdyStar_iff_failureToClose_eq_zero {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (W : ED E d) :
    W ∈ LinearMap.range (bdyStar G d) ↔ ∀ ℓ ∈ loopSpace G, failureToClose W ℓ = 0 := by
  rw [← SetLike.mem_coe, range_bdyStar_eq]; rfl

/-- An edge displacement `W : ED E d` is realized as `disp G d X` for some `X : VP V d` if and only
if `failureToClose W ℓ = 0` for all `ℓ ∈ loopSpace G`. -/
theorem disp_eq_iff_failureToClose_eq_zero {V E : Type*}
    [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (W : ED E d) :
    (∃ X : VP V d, disp G d X = W) ↔ ∀ ℓ ∈ loopSpace G, failureToClose W ℓ = 0 := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [disp_eq_bdyStar, ← LinearMap.mem_range, mem_range_bdyStar_iff_failureToClose_eq_zero]

end IncompatibleDisplacements

/-! ### Isometric `O(d)` Action and Equivariance -/

section OrthogonalGroupAction

/-- Isometric action of `Q : Matrix.orthogonalGroup (Fin d) ℝ` on `EuclideanSpace ℝ (Fin d × ι)`
given in standard coordinates by `(Q ⊗ₖ 1).toEuclideanLin`. -/
noncomputable def orthAct (ι : Type*) [Fintype ι] [DecidableEq ι] {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d × ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × ι) :=
  let M : Matrix (Fin d × ι) (Fin d × ι) ℝ :=
    (Q : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)
  let M_inv : Matrix (Fin d × ι) (Fin d × ι) ℝ :=
    (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)
  have hQT_Q : (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ_QT : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap M.toEuclideanLin M_inv.toEuclideanLin
        (by rw [toEuclideanLin_kronecker_comp, hQ_QT, mul_one, Matrix.one_kronecker_one,
          Matrix.toLpLin_one])
        (by rw [toEuclideanLin_kronecker_comp, hQT_Q, mul_one, Matrix.one_kronecker_one,
          Matrix.toLpLin_one])
    norm_map' := fun X ↦ by
      change ‖M.toEuclideanLin X‖ = ‖X‖
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
      have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin M 1 X
      rw [Matrix.toLpLin_one, LinearMap.id_apply] at hquad
      have hunit : Mᴴ * 1 * M = 1 := by
        rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
        dsimp only [M]
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_eq_transpose_of_trivial,
          kronecker_mul_kronecker, hQT_Q, mul_one, Matrix.one_kronecker_one]
      rw [hquad, hunit, Matrix.toLpLin_one, LinearMap.id_apply] }

/-- Underlying linear map of `orthAct ι Q` equals `(Q ⊗ₖ 1).toEuclideanLin`. -/
theorem orthAct_toLinearMap (ι : Type*) [Fintype ι] [DecidableEq ι] {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (orthAct ι Q).toLinearMap =
      ((Q : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin := by rfl

/-- Pointwise evaluation of `orthAct ι Q` as `(Q ⊗ₖ 1).toEuclideanLin X`. -/
theorem orthAct_apply (ι : Type*) [Fintype ι] [DecidableEq ι] {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : EuclideanSpace ℝ (Fin d × ι)) :
    orthAct ι Q X = ((Q : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin X := by
  rfl

/-- Inverse of `orthAct ι Q` equals `orthAct ι Q⁻¹`. -/
@[simp]
theorem orthAct_symm (ι : Type*) [Fintype ι] [DecidableEq ι] {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) : (orthAct ι Q).symm = orthAct ι Q⁻¹ := by
  ext X ⟨k, i⟩
  change (((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin X) (k, i) =
    (((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
      (1 : Matrix ι ι ℝ)).toEuclideanLin X (k, i)
  have hinv : ((Q⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hinv]

/-- Action of `orthAct V Q` on each vertex position vector `vertexPos X v` is `Q.toEuclideanLin`. -/
@[simp]
theorem vertexPos_orthAct {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : VP V d) (v : V) :
    vertexPos (orthAct V Q X) v =
      (Q : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (vertexPos X v) := by
  ext k; rw [vertexPos_apply, orthAct_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Action of `orthAct E Q` on each edge displacement `edgeDisp W e` is `Q.toEuclideanLin`. -/
@[simp]
theorem edgeDisp_orthAct {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ED E d) (e : E) :
    edgeDisp (orthAct E Q W) e = (Q : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (edgeDisp W e) := by
  ext k; rw [edgeDisp_apply, orthAct_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- `O(d)`-equivariance of `homPullbackEuclidean (Fin d) F`. -/
theorem homPullbackEuclidean_orthAct {ιU ιV : Type*}
    [Fintype ιU] [DecidableEq ιU] [Fintype ιV] [DecidableEq ιV] {d : ℕ}
    (F : EuclideanSpace ℝ ιU →ₗ[ℝ] EuclideanSpace ℝ ιV)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : EuclideanSpace ℝ (Fin d × ιV)) :
    homPullbackEuclidean (Fin d) F (orthAct ιV Q X) =
      orthAct ιU Q (homPullbackEuclidean (Fin d) F X) := by
  simpa [orthAct_apply] using
    LinearMap.congr_fun (homPullbackEuclidean_kronecker_comm F (Q : Matrix (Fin d) (Fin d) ℝ)) X

/-- `O(d)`-equivariance of `bdyStar G d`. -/
theorem bdyStar_orthAct {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) (X : VP V d) :
    bdyStar G d (orthAct V Q X) = orthAct E Q (bdyStar G d X) := by
  rw [bdyStar_def, homPullbackEuclidean_orthAct]

/-- `O(d)`-equivariance of `(bdyStar G d).moorePenroseInverse`. -/
theorem bdyStar_moorePenroseInverse_orthAct {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ED E d) :
    (bdyStar G d).moorePenroseInverse (orthAct E Q W) =
      orthAct V Q ((bdyStar G d).moorePenroseInverse W) := by
  rw [moorePenroseInverse_bdyStar_eq, homPullbackEuclidean_orthAct]

/-- `O(d)`-equivariance of `projID G d`. -/
theorem projID_orthAct {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ED E d) :
    projID G d (orthAct E Q W) = orthAct E Q (projID G d W) := by
  rw [projID_eq_id_sub_comp_moorePenroseInverse]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
  rw [bdyStar_moorePenroseInverse_orthAct, bdyStar_orthAct]

private theorem orthAct_mem_ID {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    {W : ED E d} (hW : W ∈ ID G d) : orthAct E Q W ∈ ID G d := by
  have hproj : projID G d W = W := by
    rw [projID_def, ContinuousLinearMap.coe_coe]
    exact Submodule.starProjection_eq_self_iff.mpr hW
  rw [← hproj, ← projID_orthAct]
  exact projID_apply_mem G d _

/-- Induced isometric action of `O(d)` on the incompatible displacement subspace `ID G d`. -/
noncomputable def orthActID {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    ID G d ≃ₗᵢ[ℝ] ID G d where
  toFun W := ⟨orthAct E Q W.1, orthAct_mem_ID G Q W.2⟩
  map_add' _ _ := by ext1; simp
  map_smul' _ _ := by ext1; simp
  invFun W := ⟨orthAct E Q⁻¹ W.1, orthAct_mem_ID G Q⁻¹ W.2⟩
  left_inv W := by
    ext1; change orthAct E Q⁻¹ (orthAct E Q W.1) = W.1
    rw [← orthAct_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv W := by
    ext1; change orthAct E Q (orthAct E Q⁻¹ W.1) = W.1
    rw [← orthAct_symm, LinearIsometryEquiv.apply_symm_apply]
  norm_map' W := (orthAct E Q).norm_map W.1

@[simp]
theorem coe_orthActID_apply {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ID G d) :
    (orthActID G d Q W : ED E d) = orthAct E Q W.1 := by rfl

/-- `O(d)`-equivariance of `projIDSub G d` with respect to `orthAct` and `orthActID`. -/
theorem orthActID_projIDSub {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ) (W : ED E d) :
    orthActID G d Q (projIDSub G d W) = projIDSub G d (orthAct E Q W) := by
  ext1; rw [coe_orthActID_apply, coe_projIDSub_apply, coe_projIDSub_apply, projID_orthAct]

/-- `O(d)`-invariance of a Borel measure `μ` on `ED E d`. -/
def IsOrthInvariantED (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ)
    (μ : Measure (ED E d)) : Prop :=
  ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, μ.map (orthAct E Q) = μ

/-- Definitional expansion of `IsOrthInvariantED`. -/
theorem isOrthInvariantED_def (E : Type*) [Fintype E] [DecidableEq E] (d : ℕ)
    (μ : Measure (ED E d)) :
    IsOrthInvariantED E d μ = (∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, μ.map (orthAct E Q) = μ) :=
  by rfl

@[simp]
theorem isOrthInvariantED_iff {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
    {μ : Measure (ED E d)} :
    IsOrthInvariantED E d μ ↔ ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, μ.map (orthAct E Q) = μ :=
  Iff.rfl

/-- `O(d)`-invariance of a Borel measure `ν` on `VP V d`. -/
def IsOrthInvariantVP (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)
    (ν : Measure (VP V d)) : Prop :=
  ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ν.map (orthAct V Q) = ν

/-- Definitional expansion of `IsOrthInvariantVP`. -/
theorem isOrthInvariantVP_def (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ)
    (ν : Measure (VP V d)) :
    IsOrthInvariantVP V d ν = (∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ν.map (orthAct V Q) = ν) :=
  by rfl

@[simp]
theorem isOrthInvariantVP_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {ν : Measure (VP V d)} :
    IsOrthInvariantVP V d ν ↔ ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ν.map (orthAct V Q) = ν :=
  Iff.rfl

end OrthogonalGroupAction

/-! ### Centered Embeddings, Measure Correspondence, and Reconstruction Algorithm -/

section CenteredEmbeddings

/-- Center of mass `(1 / |V|) • ∑ v, vertexPos X v ∈ ℝ^d` of a vertex configuration `X : VP V d`. -/
noncomputable def centerOfMass {V : Type*} [Fintype V] {d : ℕ}
    (X : VP V d) : EuclideanSpace ℝ (Fin d) :=
  (1 / (Fintype.card V : ℝ)) • ∑ v : V, vertexPos X v

/-- Definitional expansion of `centerOfMass`. -/
theorem centerOfMass_def {V : Type*} [Fintype V] {d : ℕ} (X : VP V d) :
    centerOfMass X = (1 / (Fintype.card V : ℝ)) • ∑ v : V, vertexPos X v := by rfl

@[simp]
theorem centerOfMass_apply {V : Type*} [Fintype V] {d : ℕ} (X : VP V d) (k : Fin d) :
    centerOfMass X k = (1 / (Fintype.card V : ℝ)) * ∑ v : V, X (k, v) := by simp [centerOfMass_def]

/-- Expression of `centerOfMass X` via `vpEquivHom V d X (onesVec V)`. -/
theorem centerOfMass_eq_vpEquivHom_onesVec {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (X : VP V d) :
    centerOfMass X = (1 / (Fintype.card V : ℝ)) • vpEquivHom V d X (onesVec V) := by
  ext k; simp [centerOfMass_apply]

/-- A vertex configuration `X : VP V d` is **centered** if `centerOfMass X = 0`. -/
def IsCentered {V : Type*} [Fintype V] {d : ℕ} (X : VP V d) : Prop := centerOfMass X = 0

/-- Definitional expansion of `IsCentered`. -/
theorem isCentered_def {V : Type*} [Fintype V] {d : ℕ} (X : VP V d) :
    IsCentered X = (centerOfMass X = 0) := by rfl

@[simp]
theorem isCentered_iff {V : Type*} [Fintype V] {d : ℕ} {X : VP V d} :
    IsCentered X ↔ centerOfMass X = 0 := Iff.rfl

/-- Characterization `IsCentered X ↔ vpEquivHom V d X (onesVec V) = 0`. -/
theorem isCentered_iff_vpEquivHom_onesVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {X : VP V d} : IsCentered X ↔ vpEquivHom V d X (onesVec V) = 0 := by
  rw [isCentered_iff, centerOfMass_eq_vpEquivHom_onesVec]
  by_cases hV : Nonempty V
  · exact smul_eq_zero_iff_right (one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · rw [not_nonempty_iff] at hV
    have hzero : vpEquivHom V d X (onesVec V) = 0 := by ext k; simp
    simp [hzero]

/-- Submodule of centered vertex configurations in `VP V d`. -/
noncomputable def centeredSubspace (V : Type*) [Fintype V] (d : ℕ) : Submodule ℝ (VP V d) where
  carrier := {X : VP V d | IsCentered X}
  add_mem' {X Y} hX hY := by
    rw [Set.mem_ofPred_eq, isCentered_iff] at hX hY ⊢
    ext k
    have hkX := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hX
    have hkY := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hY
    simp only [centerOfMass_apply, PiLp.zero_apply] at hkX hkY ⊢
    simp only [PiLp.add_apply, Finset.sum_add_distrib, mul_add, hkX, hkY, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, isCentered_iff]; ext k; simp
  smul_mem' c {X} hX := by
    rw [Set.mem_ofPred_eq, isCentered_iff] at hX ⊢
    ext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) hX
    simp only [centerOfMass_apply, PiLp.zero_apply] at hk ⊢
    calc 1 / (Fintype.card V : ℝ) * ∑ v : V, c * X (k, v)
        = c * (1 / (Fintype.card V : ℝ) * ∑ v : V, X (k, v)) := by rw [← Finset.mul_sum]; ring
      _ = 0 := by rw [hk, mul_zero]

/-- Definitional carrier characterization of `centeredSubspace`. -/
theorem centeredSubspace_def (V : Type*) [Fintype V] (d : ℕ) :
    (centeredSubspace V d : Set (VP V d)) = {X : VP V d | IsCentered X} := by rfl

@[simp]
theorem mem_centeredSubspace_iff {V : Type*} [Fintype V] {d : ℕ} {X : VP V d} :
    X ∈ centeredSubspace V d ↔ IsCentered X := Iff.rfl

/-- Under `vpEquivHom V d`, `centeredSubspace V d` corresponds to the annihilator of
`LinearMap.range (onesMatrix V V).toEuclideanLin`. -/
theorem vpEquivHom_centeredSubspace_eq_annihilator_onesMatrix (V : Type*)
    [Fintype V] [DecidableEq V] (d : ℕ) :
    Submodule.map (vpEquivHom V d).toLinearMap (centeredSubspace V d) =
      annihilator (LinearMap.range (onesMatrix V V).toEuclideanLin) := by
  ext A
  rw [Submodule.mem_map, mem_annihilator, range_onesMatrix, Submodule.span_singleton_le_iff_mem,
    LinearMap.mem_ker]
  refine ⟨?_, fun hA ↦ ⟨(vpEquivHom V d).symm A, ?_, (vpEquivHom V d).apply_symm_apply A⟩⟩
  · rintro ⟨X, hX, rfl⟩
    exact isCentered_iff_vpEquivHom_onesVec_eq_zero.mp hX
  · rwa [mem_centeredSubspace_iff, isCentered_iff_vpEquivHom_onesVec_eq_zero,
      LinearEquiv.apply_symm_apply]

/-- `centeredSubspace V d` equals `ker (homPullbackEuclidean (Fin d) (onesMatrix V V))`. -/
theorem centeredSubspace_eq_ker_onesMatrix_pullback (V : Type*)
    [Fintype V] [DecidableEq V] (d : ℕ) :
    centeredSubspace V d =
      LinearMap.ker (homPullbackEuclidean (Fin d) (onesMatrix V V).toEuclideanLin) := by
  ext X
  have hmem := SetLike.ext_iff.mp (vpEquivHom_centeredSubspace_eq_annihilator_onesMatrix V d)
    (vpEquivHom V d X)
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    ← ker_homPullback_eq_annihilator_range, LinearMap.mem_ker] at hmem
  rw [hmem, LinearMap.mem_ker, ← (vpEquivHom V d).map_eq_zero_iff]
  simp [vpEquivHom_def]

/-- On a connected multigraph `G`, under `vpEquivHom V d`, `centeredSubspace V d` equals both
`annihilator (range (onesMatrix V V))` and `annihilator (ker (bdy G).adjoint)`. -/
theorem vpEquivHom_centeredSubspace_eq_annihilator {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    Submodule.map (vpEquivHom V d).toLinearMap (centeredSubspace V d) =
        annihilator (LinearMap.range (onesMatrix V V).toEuclideanLin) ∧
      annihilator (W := EuclideanSpace ℝ (Fin d))
          (LinearMap.range (onesMatrix V V).toEuclideanLin) =
        annihilator (LinearMap.ker (bdy G).adjoint) :=
  ⟨vpEquivHom_centeredSubspace_eq_annihilator_onesMatrix V d, by rw [(ker_laplacian_eq hconn).2]⟩

/-- On a connected multigraph `G`, `LinearMap.range (bdyStar G d).moorePenroseInverse` is the
subspace of centered embeddings `centeredSubspace V d`. -/
theorem range_bdyStar_moorePenroseInverse_eq_centeredSubspace {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    LinearMap.range (bdyStar G d).moorePenroseInverse = centeredSubspace V d := by
  apply Submodule.map_injective_of_injective (vpEquivHom V d).injective
  rw [(vpEquivHom_centeredSubspace_eq_annihilator hconn d).1,
    (vpEquivHom_centeredSubspace_eq_annihilator hconn d).2,
    ← ker_moorePenroseInverse (bdy G), ← range_homPullback_eq_annihilator_ker,
    moorePenroseInverse_bdyStar_eq]
  ext A; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨W, rfl⟩, rfl⟩
    exact ⟨edEquivHom E d W, by simp [vpEquivHom_def, edEquivHom_def]⟩
  · rintro ⟨B, rfl⟩
    exact ⟨homPullbackEuclidean (Fin d) (bdy G).moorePenroseInverse ((edEquivHom E d).symm B),
      ⟨(edEquivHom E d).symm B, rfl⟩, by simp [vpEquivHom_def, edEquivHom_def]⟩

/-- On a connected multigraph `G`, `centeredSubspace V d` equals
`LinearMap.range (homPullbackEuclidean (Fin d) (bdy G).adjoint)`. -/
theorem centeredSubspace_eq_range_bdy_adjoint_pullback {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    centeredSubspace V d = LinearMap.range (homPullbackEuclidean (Fin d) (bdy G).adjoint) := by
  apply Submodule.map_injective_of_injective (vpEquivHom V d).injective
  rw [(vpEquivHom_centeredSubspace_eq_annihilator hconn d).1,
    (vpEquivHom_centeredSubspace_eq_annihilator hconn d).2,
    ← range_homPullback_eq_annihilator_ker]
  ext A; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, rfl⟩
    exact ⟨homPullbackEuclidean (Fin d) (bdy G).adjoint ((edEquivHom E d).symm B),
      ⟨(edEquivHom E d).symm B, rfl⟩, by simp [vpEquivHom_def, edEquivHom_def]⟩
  · rintro ⟨_, ⟨W, rfl⟩, rfl⟩
    exact ⟨edEquivHom E d W, by simp [vpEquivHom_def, edEquivHom_def]⟩

/-- On a connected multigraph `G`, `centeredSubspace V d` equals
`(LinearMap.ker (bdyStar G d))ᗮ`. -/
theorem centeredSubspace_eq_orthogonal_ker_bdyStar {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ) :
    centeredSubspace V d = (LinearMap.ker (bdyStar G d))ᗮ := by
  rw [orthogonal_ker_eq_range_moorePenroseInverse,
    range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]

/-- Every `O(d)`-invariant Borel probability measure `ν` on `VP V d` concentrated on
`LinearMap.range (bdyStar G d).moorePenroseInverse` is the pushforward along
`(bdyStar G d).moorePenroseInverse` of the `O(d)`-invariant probability measure
`μG := ν.map (bdyStar G d)` concentrated on `LinearMap.range (bdyStar G d)`. -/
theorem exists_ed_measure_of_centered_orthInvariant {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (ν : Measure (VP V d)) [IsProbabilityMeasure ν]
    (hν_orth : IsOrthInvariantVP V d ν)
    (hν_supp : ν (LinearMap.range (bdyStar G d).moorePenroseInverse : Set (VP V d))ᶜ = 0) :
    ∃ μG : Measure (ED E d),
      IsProbabilityMeasure μG ∧ IsOrthInvariantED E d μG ∧
      μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 ∧
      ν = μG.map (bdyStar G d).moorePenroseInverse := by
  have hmS : Measurable (bdyStar G d) :=
    (LinearMap.continuous_of_finiteDimensional (bdyStar G d)).measurable
  have hmSp : Measurable (bdyStar G d).moorePenroseInverse :=
    (LinearMap.continuous_of_finiteDimensional (bdyStar G d).moorePenroseInverse).measurable
  refine ⟨ν.map (bdyStar G d),
    (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).mpr inferInstance, ?_, ?_, ?_⟩
  · intro Q
    have hcomm : (orthAct E Q : ED E d → ED E d) ∘ bdyStar G d =
        bdyStar G d ∘ (orthAct V Q : VP V d → VP V d) :=
      funext fun X ↦ (bdyStar_orthAct G Q X).symm
    rw [Measure.map_map (orthAct E Q).continuous.measurable hmS, hcomm,
      ← Measure.map_map hmS (orthAct V Q).continuous.measurable, hν_orth Q]
  · have hclosed : IsClosed (LinearMap.range (bdyStar G d) : Set (ED E d)) :=
      Submodule.isClosed_of_finiteDimensional _
    rw [Measure.map_apply hmS hclosed.measurableSet.compl]
    have hempty : (bdyStar G d) ⁻¹' (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = ∅ := by
      ext X; simp
    simp [hempty]
  · rw [Measure.map_map hmSp hmS]
    have hae : ((bdyStar G d).moorePenroseInverse ∘ bdyStar G d) =ᵐ[ν] id := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun X hX ↦ ?_) hν_supp
      rintro ⟨W, rfl⟩
      exact hX ((bdyStar G d).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply' W)
    rw [Measure.map_congr hae, Measure.map_id]

/-- Explicit reconstruction theorem: on a connected multigraph `G`, for every compatible edge
displacement `W ∈ LinearMap.range (bdyStar G d)`, `X := (bdyStar G d).moorePenroseInverse W` is the
unique centered vertex configuration satisfying `disp G d X = W`. -/
theorem existsUnique_centered_disp_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) {d : ℕ}
    {W : ED E d} (hW : W ∈ LinearMap.range (bdyStar G d)) :
    (IsCentered ((bdyStar G d).moorePenroseInverse W) ∧
        disp G d ((bdyStar G d).moorePenroseInverse W) = W) ∧
      ∀ X : VP V d, IsCentered X ∧ disp G d X = W →
        X = (bdyStar G d).moorePenroseInverse W := by
  have hS := (bdyStar G d).isMoorePenroseInverse_moorePenroseInverse
  refine ⟨⟨?_, ?_⟩, fun X ⟨hXc, hXd⟩ ↦ ?_⟩
  · rw [← mem_centeredSubspace_iff, ← range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d]
    exact ⟨W, rfl⟩
  · obtain ⟨X₀, rfl⟩ := hW; rw [disp_eq_bdyStar]; exact hS.apply_apply_apply X₀
  · obtain ⟨U, rfl⟩ : X ∈ LinearMap.range (bdyStar G d).moorePenroseInverse := by
      rwa [range_bdyStar_moorePenroseInverse_eq_centeredSubspace hconn d, mem_centeredSubspace_iff]
    rw [← hXd, disp_eq_bdyStar, hS.apply_apply_apply' U]

/-- Matrix-multiplication formula for vertex reconstruction: viewing `X` and `W` as `d × |V|` and
`d × |E|` matrices via `vecEquivMatrix`, `(bdyStar G d).moorePenroseInverse W` equals
`vecEquivMatrix (Fin d) E W * mat(∂⁺)`. -/
theorem vecEquivMatrix_bdyStar_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ED E d) :
    vecEquivMatrix (Fin d) V ((bdyStar G d).moorePenroseInverse W) =
      vecEquivMatrix (Fin d) E W * Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse := by
  have hV : ∀ Y : VP V d, (vecEquivMatrix (Fin d) V Y).toEuclideanLin =
      homEuclideanEquiv V (Fin d) Y := fun _ ↦ by rw [homEuclideanEquiv_def]; rfl
  have hE : ∀ Z : ED E d, (vecEquivMatrix (Fin d) E Z).toEuclideanLin =
      homEuclideanEquiv E (Fin d) Z := fun _ ↦ by rw [homEuclideanEquiv_def]; rfl
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin.apply_symm_apply,
    moorePenroseInverse_bdyStar_eq, hV, homEuclideanEquiv_homPullbackEuclidean, homPullback_apply]
  change _ = (vecEquivMatrix (Fin d) E W).toEuclideanLin ∘ₗ _
  rw [hE]

/-- Transpose matrix-multiplication formula for vertex reconstruction via `(mat(∂⁺))ᵀ`:
`(vecEquivMatrix (Fin d) V ((bdyStar G d).moorePenroseInverse W))ᵀ =
  (mat(∂⁺))ᵀ * (vecEquivMatrix (Fin d) E W)ᵀ`. -/
theorem transpose_vecEquivMatrix_bdyStar_moorePenroseInverse {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ED E d) :
    (vecEquivMatrix (Fin d) V ((bdyStar G d).moorePenroseInverse W))ᵀ =
      (Matrix.toEuclideanLin.symm (bdy G).moorePenroseInverse)ᵀ *
        (vecEquivMatrix (Fin d) E W)ᵀ := by
  rw [vecEquivMatrix_bdyStar_moorePenroseInverse, Matrix.transpose_mul]

/-- Transpose matrix-multiplication formula for vertex reconstruction via `mat(∂ᵀ⁺)`:
`(vecEquivMatrix (Fin d) V ((bdyStar G d).moorePenroseInverse W))ᵀ =
  mat(∂ᵀ⁺) * (vecEquivMatrix (Fin d) E W)ᵀ`. -/
theorem transpose_vecEquivMatrix_bdyStar_moorePenroseInverse_adjoint {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (d : ℕ) (W : ED E d) :
    (vecEquivMatrix (Fin d) V ((bdyStar G d).moorePenroseInverse W))ᵀ =
      Matrix.toEuclideanLin.symm (bdy G).adjoint.moorePenroseInverse *
        (vecEquivMatrix (Fin d) E W)ᵀ := by
  rw [transpose_vecEquivMatrix_bdyStar_moorePenroseInverse]
  congr 1
  apply Matrix.toEuclideanLin.injective
  rw [← transposeViaStar_toEuclideanLin, transposeViaStar_eq_adjoint,
    Matrix.toEuclideanLin.apply_symm_apply, Matrix.toEuclideanLin.apply_symm_apply,
    LinearMap.moorePenroseInverse_adjoint]

end CenteredEmbeddings

end Papers.arxiv_2205_09049
