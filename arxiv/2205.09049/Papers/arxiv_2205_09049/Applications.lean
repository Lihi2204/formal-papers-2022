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

public import Papers.arxiv_2205_09049.MeansVariances
public import Papers.arxiv_2205_09049.SubdivisionCompatibility

import PaperLib.Probability.Distributions.RayleighWalkFourier
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Applications: Phantom Network Projections, Subdivided `α`-Graph, and Freely Jointed Networks

Formalizes the applications in Section 7 (`\label{prop:projections}`, the subdivided `α`-graph
computations, freely jointed networks `\label{prop:freely jointed network}`, and the centered
`K₄` parametrization) of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings
with general edge potentials* (`arXiv:2205.09049v1`), on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms:

- **Phantom network projections**: the flower graph `flowerGraph r`
  (`r` loop edges plus one bridge edge) and its chain maps `flowerF0`, `flowerF1`, the general
  edge-chain squared-norm expectation `phantom_network_edgeChain_sq_norm`, and the vertex
  squared-distance formula `phantom_network_projections`.
- **Subdivided `α`-graph (`K₄`) phantom-network computations**: `alphaGraph` (`4` vertices, `6`
  edges, cyclomatic number `3`), the explicit Gram–Schmidt loop basis `alphaSubdivLoopBasis n` on
  `subdivideGraph alphaGraph n`, expected squared edge length `d * (1 - 1 / (2 * n))`
  (`alphaSubdiv_phantom_edge_sq_norm`), and expected squared junction-to-junction distance
  `d * n / 2` (`alphaSubdiv_phantom_junction_sq_dist`).
- **Freely jointed networks**: uniform unit-sphere edge
  law `uniformSphereVecMeasure`, product measure `freelyJointedNetworkMeasure`, compatibility of
  subdivided freely jointed networks (`n ≥ 3`), reduction to Rayleigh's `sinc`-integral edge law,
  and equality of expectations for observables factoring through the structure graph
  (`freely_jointed_network`).
- **Centered `K₄` parametrization**: linear isomorphism `alphaCenteredParam` from `(ℝ³)³` onto
  `centeredSubspace (Fin 4) 3` and explicit edge displacements under `bdyStar alphaGraph 3`
  (`edgeDisp_bdyStar_alphaCenteredParam`).

## Main declarations

- `Papers.arxiv_2205_09049.flowerGraph`, `Papers.arxiv_2205_09049.isConnected_flowerGraph`,
  `Papers.arxiv_2205_09049.cyclomaticNumber_flowerGraph`,
  `Papers.arxiv_2205_09049.flowerF0`, `Papers.arxiv_2205_09049.flowerF1`,
  `Papers.arxiv_2205_09049.isChainMap_flower`,
  `Papers.arxiv_2205_09049.phantom_network_edgeChain_sq_norm`,
  `Papers.arxiv_2205_09049.phantom_network_projections`
- `Papers.arxiv_2205_09049.alphaGraph`, `Papers.arxiv_2205_09049.isConnected_alphaGraph`,
  `Papers.arxiv_2205_09049.cyclomaticNumber_alphaGraph`,
  `Papers.arxiv_2205_09049.alphaSubdivLoopBasis`,
  `Papers.arxiv_2205_09049.alphaSubdiv_phantom_edge_sq_norm`,
  `Papers.arxiv_2205_09049.alphaSubdiv_phantom_junction_sq_dist`
- `Papers.arxiv_2205_09049.uniformSphereVecMeasure`,
  `Papers.arxiv_2205_09049.freelyJointedNetworkMeasure`,
  `Papers.arxiv_2205_09049.freely_jointed_network`
- `Papers.arxiv_2205_09049.alphaCenteredParam`,
  `Papers.arxiv_2205_09049.injective_alphaCenteredParam`,
  `Papers.arxiv_2205_09049.range_alphaCenteredParam_eq_centeredSubspace`,
  `Papers.arxiv_2205_09049.edgeDisp_bdyStar_alphaCenteredParam`

## Source correspondence

Source file: `general-potentials.tex` (`arXiv:2205.09049v1`)

- `\label{prop:projections}` (`fig:flower`): `flowerGraph`, `isConnected_flowerGraph`,
  `cyclomaticNumber_flowerGraph`, `flowerF0`, `flowerF1`, `isChainMap_flower`,
  `phantom_network_edgeChain_sq_norm`, `phantom_network_projections`.
- Subdivided `α`-graph (`fig:subdivisions`, `fig:basis`): `alphaGraph`,
  `isConnected_alphaGraph`, `cyclomaticNumber_alphaGraph`, `alphaSubdivLoopBasis`,
  `alphaSubdiv_phantom_edge_sq_norm`, `alphaSubdiv_phantom_junction_sq_dist`.
- Freely jointed network definition and `\label{prop:freely jointed network}`:
  `uniformSphereVecMeasure`, `freelyJointedNetworkMeasure`, `freely_jointed_network`.
- Centered `K₄` parametrization: `alphaCenteredParam`, `injective_alphaCenteredParam`,
  `range_alphaCenteredParam_eq_centeredSubspace`, `edgeDisp_bdyStar_alphaCenteredParam`.
-/

public section

namespace Papers.arxiv_2205_09049

open Filter Function InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Kronecker RealInnerProductSpace

/-! ### Phantom Network Projections and Flower Graph -/

section PhantomProjections

/-- The flower graph (`fig:flower`) on `Fin 2` with `r` loop edges `0, ..., r - 1` from `0` to `0`
and one bridge edge `Fin.last r` from `0` to `1`. -/
def flowerGraph (r : ℕ) : DirectedMultigraph (Fin 2) (Fin (r + 1)) where
  src _ := 0
  tgt e := if e.1 < r then 0 else 1

@[simp]
theorem flowerGraph_src (r : ℕ) (e : Fin (r + 1)) : (flowerGraph r).src e = 0 := by rfl

@[simp]
theorem flowerGraph_tgt (r : ℕ) (e : Fin (r + 1)) :
    (flowerGraph r).tgt e = if e.1 < r then 0 else 1 := by rfl

theorem flowerGraph_tgt_castSucc (r : ℕ) (k : Fin r) :
    (flowerGraph r).tgt k.castSucc = 0 := by
  simp [flowerGraph_tgt]

theorem flowerGraph_tgt_last (r : ℕ) : (flowerGraph r).tgt (Fin.last r) = 1 := by
  simp [flowerGraph_tgt]

/-- The flower graph with `r` loops and one bridge edge is connected. -/
theorem isConnected_flowerGraph (r : ℕ) : (flowerGraph r).toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨(0 : Fin 2), by simp⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ z : Fin 2, (flowerGraph r).toGraph.Reachable 0 z := fun z ↦ by
    fin_cases z
    · exact Graph.Reachable.refl (by simp)
    · refine Graph.IsLink.reachable (e := Fin.last r) ?_
      rw [(flowerGraph r).toGraph_isLink]
      exact Or.inl ⟨rfl, flowerGraph_tgt_last r⟩
  exact (h0 x).symm.trans (h0 y)

/-- The flower graph with `r` loops and one bridge edge has cyclomatic number `r`. -/
theorem cyclomaticNumber_flowerGraph (r : ℕ) :
    (flowerGraph r).toGraph.cyclomaticNumber = r := by
  rw [← finrank_loopSpace_eq_cyclomaticNumber,
    finrank_loopSpace_of_connected (isConnected_flowerGraph r)]
  simp

/-- Vertex chain map `f₀ : VC (Fin 2) →ₗ[ℝ] VC V` sending vertex `0` to `vj` and vertex `1` to
`vi`. -/
noncomputable def flowerF0 {V : Type*} [DecidableEq V] (vi vj : V) : VC (Fin 2) →ₗ[ℝ] VC V where
  toFun x := x 0 • EuclideanSpace.single vj 1 + x 1 • EuclideanSpace.single vi 1
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- Definitional expansion of `flowerF0`. -/
theorem flowerF0_def {V : Type*} [DecidableEq V] (vi vj : V) (x : VC (Fin 2)) :
    flowerF0 vi vj x = x 0 • EuclideanSpace.single vj 1 + x 1 • EuclideanSpace.single vi 1 := by
  rfl

@[simp]
theorem flowerF0_single_zero {V : Type*} [DecidableEq V] (vi vj : V) :
    flowerF0 vi vj (EuclideanSpace.single 0 1) = EuclideanSpace.single vj 1 := by
  simp [flowerF0_def, EuclideanSpace.single]

@[simp]
theorem flowerF0_single_one {V : Type*} [DecidableEq V] (vi vj : V) :
    flowerF0 vi vj (EuclideanSpace.single 1 1) = EuclideanSpace.single vi 1 := by
  simp [flowerF0_def, EuclideanSpace.single]

/-- Edge chain map `f₁ : EC (Fin (r + 1)) →ₗ[ℝ] EC E` sending loop edge `k.castSucc` to `ℓ k` and
the bridge edge `Fin.last r` to `p`. -/
noncomputable def flowerF1 {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {r : ℕ} (ℓ : Fin r → loopSpace G) (p : EC E) :
    EC (Fin (r + 1)) →ₗ[ℝ] EC E where
  toFun w := (∑ k : Fin r, w k.castSucc • (ℓ k : EC E)) + w (Fin.last r) • p
  map_add' w₁ w₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c w := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
      smul_smul]

/-- Definitional expansion of `flowerF1`. -/
theorem flowerF1_def {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {r : ℕ} (ℓ : Fin r → loopSpace G) (p : EC E)
    (w : EC (Fin (r + 1))) :
    flowerF1 ℓ p w = (∑ k : Fin r, w k.castSucc • (ℓ k : EC E)) + w (Fin.last r) • p := by rfl

@[simp]
theorem flowerF1_single_castSucc {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {r : ℕ} (ℓ : Fin r → loopSpace G) (p : EC E) (k : Fin r) :
    flowerF1 ℓ p (EuclideanSpace.single k.castSucc 1) = (ℓ k : EC E) := by
  rw [flowerF1_def]
  have hlast : (EuclideanSpace.single k.castSucc (1 : ℝ)) (Fin.last r) = 0 := by
    simp [EuclideanSpace.single, Fin.castSucc_ne_last]
  have hsum : ∑ j : Fin r,
      (EuclideanSpace.single k.castSucc (1 : ℝ)) j.castSucc • (ℓ j : EC E) = (ℓ k : EC E) := by
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk
      have hne : j.castSucc ≠ k.castSucc := fun h ↦ hjk (Fin.castSucc_injective r h)
      simp [EuclideanSpace.single, hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum, hlast, zero_smul, add_zero]

@[simp]
theorem flowerF1_single_last {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {r : ℕ} (ℓ : Fin r → loopSpace G) (p : EC E) :
    flowerF1 ℓ p (EuclideanSpace.single (Fin.last r) 1) = p := by
  rw [flowerF1_def]
  have hsum : ∑ j : Fin r,
      (EuclideanSpace.single (Fin.last r) (1 : ℝ)) j.castSucc • (ℓ j : EC E) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [EuclideanSpace.single, Fin.castSucc_ne_last]
  rw [hsum, zero_add]
  simp [EuclideanSpace.single]

/-- `(flowerF0 vi vj, flowerF1 ℓ p)` is a chain map from `flowerGraph r` into `G` whenever
`bdy G p = single vi 1 - single vj 1`. -/
theorem isChainMap_flower {V E : Type*}
    [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {r : ℕ} (ℓ : Fin r → loopSpace G)
    {vi vj : V} {p : EC E}
    (hp : bdy G p = EuclideanSpace.single vi 1 - EuclideanSpace.single vj 1) :
    IsChainMap G (flowerGraph r) (flowerF0 vi vj) (flowerF1 ℓ p) := by
  rw [isChainMap_iff]
  ext w v
  have hw : w = ∑ e : Fin (r + 1), w e • EuclideanSpace.single e (1 : ℝ) := by
    ext e
    simp [EuclideanSpace.single, Pi.single_apply]
  have hsingle : ∀ e : Fin (r + 1),
      flowerF0 vi vj (bdy (flowerGraph r) (EuclideanSpace.single e 1)) =
        bdy G (flowerF1 ℓ p (EuclideanSpace.single e 1)) := fun e ↦ by
    refine Fin.lastCases ?_ (fun k ↦ ?_) e
    · rw [bdy_single, flowerGraph_tgt_last, flowerGraph_src, map_sub, flowerF0_single_one,
        flowerF0_single_zero, flowerF1_single_last, hp]
    · rw [bdy_single, flowerGraph_tgt_castSucc, flowerGraph_src, sub_self, map_zero,
        flowerF1_single_castSucc, (mem_loopSpace G (ℓ k : EC E)).mp (ℓ k).2]
  have hlin : flowerF0 vi vj (bdy (flowerGraph r) w) = bdy G (flowerF1 ℓ p w) := by
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, hsingle]
  exact congrArg (fun x : VC V ↦ x v) hlin.symm

private lemma inner_bdy_moorePenrose_comp_bdy_eq {V E ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
    (G : DirectedMultigraph V E) (ℓ : OrthonormalBasis ι ℝ (loopSpace G)) (p : EC E) :
    ⟪p, ((bdy G).moorePenroseInverse ∘ₗ bdy G) p⟫_ℝ =
      ⟪p, p⟫_ℝ - ∑ k : ι, ⟪p, (ℓ k : EC E)⟫_ℝ ^ 2 := by
  rw [moorePenroseInverse_comp_eq_starProjection]
  have hker : LinearMap.range (bdy G).adjoint = (loopSpace G)ᗮ := by
    rw [← orthogonal_ker_eq_range_adjoint, loopSpace_def]
  have hproj : ((LinearMap.range (bdy G).adjoint).starProjection p : EC E) =
      p - ((loopSpace G).starProjection p : EC E) := by
    let u : EC E := (loopSpace G).starProjection p
    let v : EC E := p - u
    have hu_orth : u ∈ (LinearMap.range (bdy G).adjoint)ᗮ := by
      rw [hker]
      exact Submodule.le_orthogonal_orthogonal (loopSpace G)
        (Submodule.starProjection_apply_mem (loopSpace G) p)
    have hv_mem : v ∈ LinearMap.range (bdy G).adjoint := by
      rw [hker]
      exact Submodule.sub_starProjection_mem_orthogonal p
    have hp_eq : p = u + v := by simp [v]
    have hu0 : (LinearMap.range (bdy G).adjoint).starProjection u = 0 := by
      set y := (LinearMap.range (bdy G).adjoint).starProjection u
      have hy_mem : y ∈ LinearMap.range (bdy G).adjoint :=
        Submodule.starProjection_apply_mem _ u
      have hy_orth : y ∈ (LinearMap.range (bdy G).adjoint)ᗮ := by
        have hsub :=
          Submodule.sub_starProjection_mem_orthogonal (K := LinearMap.range (bdy G).adjoint) u
        simpa [y] using Submodule.sub_mem _ hu_orth hsub
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ y).mp hy_orth y hy_mem)
    calc ((LinearMap.range (bdy G).adjoint).starProjection p : EC E)
        = (LinearMap.range (bdy G).adjoint).starProjection u +
            (LinearMap.range (bdy G).adjoint).starProjection v := by
          conv_lhs => rw [hp_eq]
          rw [map_add]
      _ = 0 + v := by
          rw [hu0, Submodule.starProjection_eq_self_iff.mpr hv_mem]
      _ = v := zero_add v
  have hsum : ((loopSpace G).starProjection p : EC E) =
      ∑ k : ι, ⟪(ℓ k : EC E), p⟫_ℝ • (ℓ k : EC E) := by
    have hrepr := ℓ.sum_repr' ((loopSpace G).orthogonalProjectionOnto p)
    have hcoe := congrArg (Subtype.val : loopSpace G → EC E) hrepr
    simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
    rw [← Submodule.coe_orthogonalProjectionOnto_apply, ← hcoe]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    change ⟪(ℓ k : EC E), ((loopSpace G).orthogonalProjectionOnto p : EC E)⟫_ℝ =
      ⟪(ℓ k : EC E), p⟫_ℝ
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have hsub := (Submodule.mem_orthogonal _ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := loopSpace G) p) (ℓ k : EC E) (ℓ k).2
    rw [inner_sub_right, sub_eq_zero] at hsub
    exact hsub.symm
  change ⟪p, ((LinearMap.range (bdy G).adjoint).starProjection p : EC E)⟫_ℝ = _
  rw [hproj, hsum, inner_sub_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (ℓ k : EC E) p, sq]

/-- General phantom-network squared-norm identity: for a connected multigraph `G`, ambient
dimension `d`, orthonormal basis `ℓ` of `loopSpace G`, and edge chain `p : EC E`, the expected
squared Euclidean norm of `edEquivHom E d W p` under `condDistZero G d (stdGaussian (ED E d))`
equals `d * (⟪p, p⟫ - ∑ k, ⟪p, ℓ k⟫²)`. -/
theorem phantom_network_edgeChain_sq_norm {V E ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    (ℓ : OrthonormalBasis ι ℝ (loopSpace G)) (p : EC E) :
    let μG := condDistZero G d (stdGaussian (ED E d))
    ∫ W, ‖edEquivHom E d W p‖ ^ 2 ∂μG =
      (d : ℝ) * (⟪p, p⟫_ℝ - ∑ k : ι, ⟪p, (ℓ k : EC E)⟫_ℝ ^ 2) := by
  intro μG
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : ∀ W : ED E 0, ‖edEquivHom E 0 W p‖ ^ 2 = 0 := fun W ↦ by
      have hv : edEquivHom E 0 W p = 0 := Subsingleton.elim _ _
      simp [hv]
    simp [hzero]
  · have : NeZero d := ⟨hd⟩
    have hcompat : IsGraphCompatible G d (stdGaussian (ED E d)) :=
      (compatibility_stdGaussian_phantom hconn d).2
    have hdist : μG = multivariateGaussian 0 (P_im G d) := (condDistZero_stdGaussian_eq hconn d).2
    have _ : IsProbabilityMeasure μG := by rw [hdist]; infer_instance
    have horth : IsOrthInvariantED E d μG := (disintegration_orthInvariant hcompat).2.1
    obtain ⟨hcov, hmem, hed⟩ := covMatrix_condDistZero_stdGaussian hconn d
    have hP_kron : P_im G d =
        (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ
          Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G) := by
      rw [← hcov, covMatrix_eq_kronecker_of_isOrthInvariantED horth hmem, hed.2]
    let u : Fin d → ED E d :=
      fun a ↦ WithLp.toLp 2 fun ke : Fin d × E ↦ if ke.1 = a then p ke.2 else 0
    have hinner : ∀ (W : ED E d) (a : Fin d), edEquivHom E d W p a = ⟪W, u a⟫_ℝ := fun W a ↦ by
      rw [edEquivHom_apply, PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [RCLike.inner_apply, conj_trivial, u]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun e _ ↦ by simp [mul_comm]
      · intro b _ hba
        exact Finset.sum_eq_zero fun e _ ↦ by simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hnorm : ∀ W : ED E d, ‖edEquivHom E d W p‖ ^ 2 = ∑ a : Fin d, ⟪W, u a⟫_ℝ ^ 2 := fun W ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, hinner W a]
    have hint_coord : ∀ a : Fin d, Integrable (fun W : ED E d ↦ ⟪W, u a⟫_ℝ ^ 2) μG := fun a ↦ by
      have h1 : MemLp (fun W : ED E d ↦ ⟪W, u a⟫_ℝ) 2 μG := by
        convert (innerSL ℝ (u a)).comp_memLp' hmem using 1
        ext W
        simp [real_inner_comm]
      convert h1.integrable_mul h1 using 1
      ext W
      simp [sq]
    have hmem' : MemLp id 2 (multivariateGaussian 0 (P_im G d)) := hdist ▸ hmem
    have hcoord_val : ∀ a : Fin d,
        ∫ W : ED E d, ⟪W, u a⟫_ℝ ^ 2 ∂μG =
          ⟪p, ((bdy G).moorePenroseInverse ∘ₗ bdy G) p⟫_ℝ := fun a ↦ by
      have hcb : covarianceBilin μG (u a) (u a) = ∫ W : ED E d, ⟪W, u a⟫_ℝ ^ 2 ∂μG := by
        rw [hdist, covarianceBilin_apply hmem', ProbabilityTheory.integral_id_multivariateGaussian']
        refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
        simp [sq, real_inner_comm]
      rw [← hcb, hdist, covarianceBilin_multivariateGaussian (posSemidef_P_im G d) (u a) (u a),
        hP_kron]
      let M : Matrix E E ℝ := Matrix.toEuclideanLin.symm ((bdy G).moorePenroseInverse ∘ₗ bdy G)
      have hquad : (u a).ofLp ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ M) *ᵥ (u a).ofLp) =
          star p.ofLp ⬝ᵥ (M *ᵥ p.ofLp) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, Matrix.one_apply, u]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          simp only [ite_true]
          congr 1
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun e₂ _ ↦ by simp
          · intro b _ hba
            exact Finset.sum_eq_zero fun e₂ _ ↦ by simp [hba]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro b _ hba
          exact Finset.sum_eq_zero fun e₁ _ ↦ by simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      change (u a).ofLp ⬝ᵥ (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ M) *ᵥ (u a).ofLp) = _
      rw [hquad, ← weightedInner_eq_dotProduct_mulVec, weightedInner_def]
      simp [M]
    have hsum_int : ∀ s : Finset (Fin d),
        Integrable (fun W : ED E d ↦ ∑ a ∈ s, ⟪W, u a⟫_ℝ ^ 2) μG ∧
          ∫ W : ED E d, (∑ a ∈ s, ⟪W, u a⟫_ℝ ^ 2) ∂μG =
            ∑ a ∈ s, ∫ W : ED E d, ⟪W, u a⟫_ℝ ^ 2 ∂μG := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
          simp
      | @insert a s ha ih =>
          have hadd : (fun W : ED E d ↦ ∑ b ∈ insert a s, ⟪W, u b⟫_ℝ ^ 2) =
              fun W : ED E d ↦ ⟪W, u a⟫_ℝ ^ 2 + ∑ b ∈ s, ⟪W, u b⟫_ℝ ^ 2 := by
            funext W; exact Finset.sum_insert ha
          refine ⟨?_, ?_⟩
          · rw [hadd]; exact (hint_coord a).add ih.1
          · rw [hadd, integral_add (hint_coord a) ih.1, ih.2, Finset.sum_insert ha]
    calc ∫ W, ‖edEquivHom E d W p‖ ^ 2 ∂μG
        = ∫ W, ∑ a : Fin d, ⟪W, u a⟫_ℝ ^ 2 ∂μG := by
            simp_rw [hnorm]
      _ = ∑ a : Fin d, ∫ W, ⟪W, u a⟫_ℝ ^ 2 ∂μG :=
            (hsum_int Finset.univ).2
      _ = ∑ _a : Fin d, ⟪p, ((bdy G).moorePenroseInverse ∘ₗ bdy G) p⟫_ℝ :=
            Finset.sum_congr rfl fun a _ ↦ hcoord_val a
      _ = (d : ℝ) * (⟪p, p⟫_ℝ - ∑ k : ι, ⟪p, (ℓ k : EC E)⟫_ℝ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              inner_bdy_moorePenrose_comp_bdy_eq G ℓ p]

/-- **Phantom network projection formula**: for any connected
multigraph `G`, ambient dimension `d`, orthonormal basis `ℓ : OrthonormalBasis (Fin r) ℝ
(loopSpace G)`, and edge chain `p : EC E` with `bdy G p = single vi 1 - single vj 1`, the expected
squared Euclidean distance `‖X(vi) - X(vj)‖²` under the phantom network vertex measure `νG` equals
`d * (⟪p, p⟫ - ∑ k, ⟪p, ℓ k⟫²)`. -/
theorem phantom_network_projections {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected) (d : ℕ)
    {r : ℕ} (ℓ : OrthonormalBasis (Fin r) ℝ (loopSpace G))
    {vi vj : V} {p : EC E}
    (hp : bdy G p = EuclideanSpace.single vi 1 - EuclideanSpace.single vj 1) :
    let μG := condDistZero G d (stdGaussian (ED E d))
    let νG := μG.map (bdyStar G d).moorePenroseInverse
    ∫ X, ‖vertexPos X vi - vertexPos X vj‖ ^ 2 ∂νG =
      (d : ℝ) * (⟪p, p⟫_ℝ - ∑ k : Fin r, ⟪p, (ℓ k : EC E)⟫_ℝ ^ 2) := by
  intro μG νG
  have hcompat : IsGraphCompatible G d (stdGaussian (ED E d)) :=
    (compatibility_stdGaussian_phantom hconn d).2
  have hsupp : μG (LinearMap.range (bdyStar G d) : Set (ED E d))ᶜ = 0 :=
    (disintegration_orthInvariant hcompat).1
  have hcont_f : Continuous fun X : VP V d ↦ ‖vertexPos X vi - vertexPos X vj‖ ^ 2 := by
    have hv : ∀ v : V, Continuous fun X : VP V d ↦ vertexPos X v := fun v ↦ by
      have heq : (fun X : VP V d ↦ vertexPos X v) =
          WithLp.toLp 2 ∘ fun X : VP V d ↦ fun k : Fin d ↦ X (k, v) := by
        funext X; ext k; simp [vertexPos_apply]
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ PiLp.continuous_apply 2 (fun _ : Fin d × V ↦ ℝ) (k, v))
    exact ((hv vi).sub (hv vj)).norm.pow 2
  have hmp_cont : Continuous (bdyStar G d).moorePenroseInverse :=
    LinearMap.continuous_of_finiteDimensional _
  rw [show νG = μG.map (bdyStar G d).moorePenroseInverse from rfl,
    integral_map hmp_cont.aemeasurable hcont_f.aestronglyMeasurable]
  have hae : (fun W : ED E d ↦
      ‖vertexPos ((bdyStar G d).moorePenroseInverse W) vi -
        vertexPos ((bdyStar G d).moorePenroseInverse W) vj‖ ^ 2) =ᵐ[μG]
      fun W : ED E d ↦ ‖edEquivHom E d W p‖ ^ 2 := by
    have hmem_ae : ∀ᵐ W ∂μG, W ∈ (LinearMap.range (bdyStar G d) : Set (ED E d)) :=
      ae_iff.mpr hsupp
    filter_upwards [hmem_ae] with W hW
    have hfix : bdyStar G d ((bdyStar G d).moorePenroseInverse W) = W := by
      change (bdyStar G d ∘ₗ (bdyStar G d).moorePenroseInverse) W = W
      rw [comp_moorePenroseInverse_eq_starProjection]
      exact Submodule.starProjection_eq_self_iff.mpr hW
    rw [← edEquivHom_bdyStar_path hp ((bdyStar G d).moorePenroseInverse W), hfix]
  rw [integral_congr_ae hae]
  exact phantom_network_edgeChain_sq_norm hconn d ℓ p

end PhantomProjections

/-! ### Subdivided `α`-Graph (`K₄`) Phantom-Network Computations -/

section AlphaGraph

/-- The directed `α`-graph (`K₄`, `fig:subdivisions` and `fig:basis`) on `Fin 4` (`0` = center,
`1` = bottom-left, `2` = bottom-right, `3` = top) with `6` edges: `0: 0→1`, `1: 0→2`, `2: 0→3`,
`3: 2→1`, `4: 2→3`, `5: 3→1`. -/
def alphaGraph : DirectedMultigraph (Fin 4) (Fin 6) where
  src := ![0, 0, 0, 2, 2, 3]
  tgt := ![1, 2, 3, 1, 3, 1]

@[simp]
theorem alphaGraph_src (e : Fin 6) : alphaGraph.src e = ![0, 0, 0, 2, 2, 3] e := by rfl

@[simp]
theorem alphaGraph_tgt (e : Fin 6) : alphaGraph.tgt e = ![1, 2, 3, 1, 3, 1] e := by rfl

/-- The `α`-graph (`K₄`) is connected. -/
theorem isConnected_alphaGraph : alphaGraph.toGraph.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨(0 : Fin 4), by simp⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ z : Fin 4, alphaGraph.toGraph.Reachable 0 z := fun z ↦ by
    fin_cases z
    · exact Graph.Reachable.refl (by simp)
    · exact Graph.IsLink.reachable (e := (0 : Fin 6))
        ((alphaGraph.toGraph_isLink 0 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact Graph.IsLink.reachable (e := (1 : Fin 6))
        ((alphaGraph.toGraph_isLink 1 0 2).mpr (Or.inl ⟨rfl, rfl⟩))
    · exact Graph.IsLink.reachable (e := (2 : Fin 6))
        ((alphaGraph.toGraph_isLink 2 0 3).mpr (Or.inl ⟨rfl, rfl⟩))
  exact (h0 x).symm.trans (h0 y)

/-- The `α`-graph (`K₄`) has cyclomatic number `3`. -/
theorem cyclomaticNumber_alphaGraph : alphaGraph.toGraph.cyclomaticNumber = 3 := by
  rw [← finrank_loopSpace_eq_cyclomaticNumber,
    finrank_loopSpace_of_connected isConnected_alphaGraph]
  simp

private noncomputable def alphaBaseLoop : Fin 3 → EC (Fin 6)
  | 0 => EuclideanSpace.single 0 1 - EuclideanSpace.single 3 1 - EuclideanSpace.single 1 1
  | 1 => EuclideanSpace.single 1 1 + EuclideanSpace.single 4 1 - EuclideanSpace.single 2 1
  | 2 => EuclideanSpace.single 2 1 + EuclideanSpace.single 5 1 - EuclideanSpace.single 0 1

private lemma alphaBaseLoop_mem (j : Fin 3) : alphaBaseLoop j ∈ loopSpace alphaGraph := by
  rw [mem_loopSpace]
  fin_cases j <;> simp [alphaBaseLoop, bdy_single]

private lemma inner_alphaBaseLoop (j k : Fin 3) :
    ⟪alphaBaseLoop j, alphaBaseLoop k⟫_ℝ = if j = k then 3 else -1 := by
  have hsing : ∀ a b : Fin 6,
      ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
        if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 6))
  fin_cases j <;> fin_cases k <;>
    simp only [alphaBaseLoop, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsing, Fin.reduceEq, ↓reduceIte] <;> norm_num

private noncomputable def alphaSubdivLoop (n : ℕ) [NeZero n] (j : Fin 3) :
    loopSpace (subdivideGraph alphaGraph n) :=
  ⟨subdivideF1 (Fin 6) n (alphaBaseLoop j), by
    rw [mem_loopSpace]
    have hcm := LinearMap.congr_fun (isChainMap_iff.mp (isChainMap_subdivide alphaGraph n))
      (alphaBaseLoop j)
    dsimp only [LinearMap.comp_apply] at hcm
    rw [hcm, (mem_loopSpace alphaGraph (alphaBaseLoop j)).mp (alphaBaseLoop_mem j), map_zero]⟩

private lemma inner_alphaSubdivLoop (n : ℕ) [NeZero n] (j k : Fin 3) :
    ⟪alphaSubdivLoop n j, alphaSubdivLoop n k⟫_ℝ =
      if j = k then 3 * (n : ℝ) else -(n : ℝ) := by
  change ⟪subdivideF1 (Fin 6) n (alphaBaseLoop j),
      subdivideF1 (Fin 6) n (alphaBaseLoop k)⟫_ℝ = _
  rw [inner_subdivideF1, inner_alphaBaseLoop]
  split_ifs <;> ring

private noncomputable def alphaSubdivLoopVec (n : ℕ) [NeZero n] :
    Fin 3 → loopSpace (subdivideGraph alphaGraph n)
  | 0 => Real.sqrt (1 / (3 * (n : ℝ))) • alphaSubdivLoop n 0
  | 1 => Real.sqrt (1 / (24 * (n : ℝ))) • alphaSubdivLoop n 0 +
      Real.sqrt (3 / (8 * (n : ℝ))) • alphaSubdivLoop n 1
  | 2 => Real.sqrt (1 / (8 * (n : ℝ))) • alphaSubdivLoop n 0 +
      Real.sqrt (1 / (8 * (n : ℝ))) • alphaSubdivLoop n 1 +
      Real.sqrt (1 / (2 * (n : ℝ))) • alphaSubdivLoop n 2

private lemma sqrt_mul_sqrt_cancel {a b : ℝ} (ha : 0 ≤ a) :
    Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) :=
  (Real.sqrt_mul ha b).symm

private lemma orthonormal_alphaSubdivLoopVec (n : ℕ) [NeZero n] :
    Orthonormal ℝ (alphaSubdivLoopVec n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsq : ∀ {c : ℝ}, 0 ≤ c → Real.sqrt c * Real.sqrt c = c := fun hc ↦ Real.mul_self_sqrt hc
  have h1 : Real.sqrt (1 / (3 * (n : ℝ))) * Real.sqrt (1 / (24 * (n : ℝ))) =
      Real.sqrt (1 / (72 * (n : ℝ) ^ 2)) := by
    rw [sqrt_mul_sqrt_cancel (by positivity)]; congr 1; ring
  have h2 : Real.sqrt (1 / (3 * (n : ℝ))) * Real.sqrt (3 / (8 * (n : ℝ))) =
      Real.sqrt (1 / (8 * (n : ℝ) ^ 2)) := by
    rw [sqrt_mul_sqrt_cancel (by positivity)]; congr 1; field_simp
  have h3 : Real.sqrt (1 / (24 * (n : ℝ))) * Real.sqrt (3 / (8 * (n : ℝ))) =
      1 / (8 * (n : ℝ)) := by
    rw [sqrt_mul_sqrt_cancel (by positivity)]
    have heq : 1 / (24 * (n : ℝ)) * (3 / (8 * (n : ℝ))) = (1 / (8 * (n : ℝ))) ^ 2 := by
      field_simp; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have h4 : Real.sqrt (1 / (8 * (n : ℝ))) * 2 = Real.sqrt (1 / (2 * (n : ℝ))) := by
    have h2eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    calc Real.sqrt (1 / (8 * (n : ℝ))) * 2
        = Real.sqrt (1 / (8 * (n : ℝ))) * Real.sqrt 4 := by rw [← h2eq]
      _ = Real.sqrt (1 / (8 * (n : ℝ)) * 4) := sqrt_mul_sqrt_cancel (by positivity)
      _ = Real.sqrt (1 / (2 * (n : ℝ))) := by congr 1; ring
  have h5 : Real.sqrt (1 / (2 * (n : ℝ))) * Real.sqrt (1 / (8 * (n : ℝ))) =
      1 / (4 * (n : ℝ)) := by
    rw [sqrt_mul_sqrt_cancel (by positivity)]
    have heq : 1 / (2 * (n : ℝ)) * (1 / (8 * (n : ℝ))) = (1 / (4 * (n : ℝ))) ^ 2 := by
      field_simp; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have h6 : Real.sqrt (1 / (72 * (n : ℝ) ^ 2)) * 3 = Real.sqrt (1 / (8 * (n : ℝ) ^ 2)) := by
    have h3eq : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    calc Real.sqrt (1 / (72 * (n : ℝ) ^ 2)) * 3
        = Real.sqrt (1 / (72 * (n : ℝ) ^ 2)) * Real.sqrt 9 := by rw [← h3eq]
      _ = Real.sqrt (1 / (72 * (n : ℝ) ^ 2) * 9) := sqrt_mul_sqrt_cancel (by positivity)
      _ = Real.sqrt (1 / (8 * (n : ℝ) ^ 2)) := by congr 1; ring
  have hw0_2 : ⟪alphaSubdivLoop n 0, alphaSubdivLoopVec n 2⟫_ℝ = 0 := by
    simp only [alphaSubdivLoopVec, inner_add_right, inner_smul_right, inner_alphaSubdivLoop,
      Fin.reduceEq, ↓reduceIte]
    linear_combination (n : ℝ) * h4
  have hw1_2 : ⟪alphaSubdivLoop n 1, alphaSubdivLoopVec n 2⟫_ℝ = 0 := by
    simp only [alphaSubdivLoopVec, inner_add_right, inner_smul_right, inner_alphaSubdivLoop,
      Fin.reduceEq, ↓reduceIte]
    linear_combination (n : ℝ) * h4
  have h01 : ⟪alphaSubdivLoopVec n 0, alphaSubdivLoopVec n 1⟫_ℝ = 0 := by
    simp only [alphaSubdivLoopVec, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, inner_alphaSubdivLoop, Fin.reduceEq, ↓reduceIte]
    calc _ = (Real.sqrt (1 / (3 * (n : ℝ))) * Real.sqrt (1 / (24 * (n : ℝ)))) * 3 * (n : ℝ) -
          (Real.sqrt (1 / (3 * (n : ℝ))) * Real.sqrt (3 / (8 * (n : ℝ)))) * (n : ℝ) := by ring
      _ = Real.sqrt (1 / (72 * (n : ℝ) ^ 2)) * 3 * (n : ℝ) -
          Real.sqrt (1 / (8 * (n : ℝ) ^ 2)) * (n : ℝ) := by rw [h1, h2]
      _ = 0 := by rw [h6]; ring
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [alphaSubdivLoopVec, inner_smul_left, inner_smul_right, conj_trivial,
      inner_alphaSubdivLoop, ↓reduceIte]
    rw [← mul_assoc, hsq (by positivity)]; field_simp
  · simpa using h01
  · change ⟪Real.sqrt (1 / (3 * (n : ℝ))) • alphaSubdivLoop n 0, alphaSubdivLoopVec n 2⟫_ℝ = 0
    rw [inner_smul_left, conj_trivial, hw0_2, mul_zero]
  · change ⟪alphaSubdivLoopVec n 1, alphaSubdivLoopVec n 0⟫_ℝ = 0
    rw [real_inner_comm]; exact h01
  · simp only [alphaSubdivLoopVec, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, inner_alphaSubdivLoop, Fin.reduceEq, ↓reduceIte]
    have hsq1 := hsq (show (0 : ℝ) ≤ 1 / (24 * (n : ℝ)) by positivity)
    have hsq2 := hsq (show (0 : ℝ) ≤ 3 / (8 * (n : ℝ)) by positivity)
    calc _ = (Real.sqrt (1 / (24 * (n : ℝ))) * Real.sqrt (1 / (24 * (n : ℝ)))) * (3 * (n : ℝ)) -
              2 * (Real.sqrt (1 / (24 * (n : ℝ))) * Real.sqrt (3 / (8 * (n : ℝ)))) * (n : ℝ) +
              (Real.sqrt (3 / (8 * (n : ℝ))) * Real.sqrt (3 / (8 * (n : ℝ)))) * (3 * (n : ℝ)) := by
            ring
      _ = (1 / (24 * (n : ℝ))) * (3 * (n : ℝ)) - 2 * (1 / (8 * (n : ℝ))) * (n : ℝ) +
            (3 / (8 * (n : ℝ))) * (3 * (n : ℝ)) := by rw [hsq1, hsq2, h3]
      _ = 1 := by field_simp; ring
  · change ⟪Real.sqrt (1 / (24 * (n : ℝ))) • alphaSubdivLoop n 0 +
        Real.sqrt (3 / (8 * (n : ℝ))) • alphaSubdivLoop n 1, alphaSubdivLoopVec n 2⟫_ℝ = 0
    rw [inner_add_left, inner_smul_left, inner_smul_left, hw0_2, hw1_2]
    simp
  · change ⟪alphaSubdivLoopVec n 2, alphaSubdivLoopVec n 0⟫_ℝ = 0
    rw [real_inner_comm]
    change ⟪Real.sqrt (1 / (3 * (n : ℝ))) • alphaSubdivLoop n 0, alphaSubdivLoopVec n 2⟫_ℝ = 0
    rw [inner_smul_left, conj_trivial, hw0_2, mul_zero]
  · change ⟪alphaSubdivLoopVec n 2, alphaSubdivLoopVec n 1⟫_ℝ = 0
    rw [real_inner_comm]
    change ⟪Real.sqrt (1 / (24 * (n : ℝ))) • alphaSubdivLoop n 0 +
        Real.sqrt (3 / (8 * (n : ℝ))) • alphaSubdivLoop n 1, alphaSubdivLoopVec n 2⟫_ℝ = 0
    rw [inner_add_left, inner_smul_left, inner_smul_left, hw0_2, hw1_2]
    simp
  · simp only [↓reduceIte]
    change ⟪Real.sqrt (1 / (8 * (n : ℝ))) • alphaSubdivLoop n 0 +
        Real.sqrt (1 / (8 * (n : ℝ))) • alphaSubdivLoop n 1 +
        Real.sqrt (1 / (2 * (n : ℝ))) • alphaSubdivLoop n 2, alphaSubdivLoopVec n 2⟫_ℝ = 1
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hw0_2, hw1_2]
    simp only [mul_zero, add_zero, zero_add, conj_trivial]
    simp only [alphaSubdivLoopVec, inner_add_right, inner_smul_right, inner_alphaSubdivLoop,
      Fin.reduceEq, ↓reduceIte]
    have hsq3 := hsq (show (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) by positivity)
    calc _ = -2 * (Real.sqrt (1 / (2 * (n : ℝ))) * Real.sqrt (1 / (8 * (n : ℝ)))) * (n : ℝ) +
              (Real.sqrt (1 / (2 * (n : ℝ))) * Real.sqrt (1 / (2 * (n : ℝ)))) * (3 * (n : ℝ)) := by
            ring
      _ = -2 * (1 / (4 * (n : ℝ))) * (n : ℝ) + (1 / (2 * (n : ℝ))) * (3 * (n : ℝ)) := by
            rw [h5, hsq3]
      _ = 1 := by field_simp; ring

/-- Explicit Gram–Schmidt orthonormal basis `(ℓ₁, ℓ₂, ℓ₃)` for the 3-dimensional loop space of the
`n`-part subdivided `α`-graph (`subdivideGraph alphaGraph n`). -/
noncomputable def alphaSubdivLoopBasis (n : ℕ) [NeZero n] :
    OrthonormalBasis (Fin 3) ℝ (loopSpace (subdivideGraph alphaGraph n)) :=
  OrthonormalBasis.mk (orthonormal_alphaSubdivLoopVec n) (by
    have hcard :
        Fintype.card (Fin 3) =
          Module.finrank ℝ (loopSpace (subdivideGraph alphaGraph n)) := by
      rw [finrank_loopSpace_eq_cyclomaticNumber,
        cyclomaticNumber_subdivideGraph isConnected_alphaGraph n, cyclomaticNumber_alphaGraph,
        Fintype.card_fin]
    have hspan : Submodule.span ℝ (Set.range (alphaSubdivLoopVec n)) = ⊤ := by
      have h := (basisOfOrthonormalOfCardEqFinrank (orthonormal_alphaSubdivLoopVec n) hcard).span_eq
      rwa [coe_basisOfOrthonormalOfCardEqFinrank] at h
    exact hspan.ge)

private lemma alphaSubdivLoopBasis_apply (n : ℕ) [NeZero n] (j : Fin 3) :
    (alphaSubdivLoopBasis n j : EC (Fin 6 × Fin n)) =
      (alphaSubdivLoopVec n j : EC (Fin 6 × Fin n)) := by
  simp [alphaSubdivLoopBasis]

/-- Expected squared length of any subdivided edge in the phantom network on the `n`-part
subdivided `α`-graph equals `d * (1 - 1 / (2 * n))`. -/
theorem alphaSubdiv_phantom_edge_sq_norm (n : ℕ) [NeZero n] (d : ℕ) (k : Fin n) :
    let Gn := subdivideGraph alphaGraph n
    let μGn := condDistZero Gn d (stdGaussian (ED (Fin 6 × Fin n) d))
    ∫ W, ‖edgeDisp W (5, k)‖ ^ 2 ∂μGn = (d : ℝ) * (1 - 1 / (2 * (n : ℝ))) := by
  intro Gn μGn
  have hconn := isConnected_subdivideGraph isConnected_alphaGraph n
  have hmain := phantom_network_edgeChain_sq_norm hconn d (alphaSubdivLoopBasis n)
    (EuclideanSpace.single ((5 : Fin 6), k) 1)
  simp_rw [edEquivHom_single] at hmain
  rw [hmain]
  congr 1
  have hpp : ⟪EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ),
      EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ)⟫_ℝ = 1 := by
    simp
  have hsing : ∀ a b : Fin 6,
      ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
        if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 6))
  have hw : ∀ j : Fin 3,
      ⟪EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ),
        (alphaSubdivLoop n j : EC (Fin 6 × Fin n))⟫_ℝ = if j = 2 then 1 else 0 := fun j ↦ by
    change ⟪EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ),
        subdivideF1 (Fin 6) n (alphaBaseLoop j)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left]
    simp only [conj_trivial, one_mul, subdivideF1_apply]
    have hcoord : (alphaBaseLoop j) (5 : Fin 6) =
        ⟪EuclideanSpace.single (5 : Fin 6) (1 : ℝ), alphaBaseLoop j⟫_ℝ := by
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hcoord]
    fin_cases j <;>
      simp only [alphaBaseLoop, inner_add_right, inner_sub_right, hsing, Fin.reduceEq,
        ↓reduceIte] <;> norm_num
  have hℓ0 : ⟪EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ),
      (alphaSubdivLoopBasis n 0 : EC (Fin 6 × Fin n))⟫_ℝ = 0 := by
    rw [alphaSubdivLoopBasis_apply]
    simp [alphaSubdivLoopVec, inner_smul_right, hw]
  have hℓ1 : ⟪EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ),
      (alphaSubdivLoopBasis n 1 : EC (Fin 6 × Fin n))⟫_ℝ = 0 := by
    rw [alphaSubdivLoopBasis_apply]
    simp [alphaSubdivLoopVec, inner_add_right, inner_smul_right, hw]
  have hℓ2 : ⟪EuclideanSpace.single ((5 : Fin 6), k) (1 : ℝ),
      (alphaSubdivLoopBasis n 2 : EC (Fin 6 × Fin n))⟫_ℝ = Real.sqrt (1 / (2 * (n : ℝ))) := by
    rw [alphaSubdivLoopBasis_apply]
    simp [alphaSubdivLoopVec, inner_add_right, inner_smul_right, hw]
  rw [hpp, Fin.sum_univ_three, hℓ0, hℓ1, hℓ2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Expected squared junction-to-junction distance in the phantom network on the `n`-part
subdivided `α`-graph equals `d * n / 2`. -/
theorem alphaSubdiv_phantom_junction_sq_dist (n : ℕ) [NeZero n] (d : ℕ) :
    let Gn := subdivideGraph alphaGraph n
    let μGn := condDistZero Gn d (stdGaussian (ED (Fin 6 × Fin n) d))
    let νGn := μGn.map (bdyStar Gn d).moorePenroseInverse
    ∫ X, ‖vertexPos X (Sum.inl 1) - vertexPos X (Sum.inl 3)‖ ^ 2 ∂νGn =
      (d : ℝ) * (n : ℝ) / 2 := by
  intro Gn μGn νGn
  have hconn := isConnected_subdivideGraph isConnected_alphaGraph n
  let p : EC (Fin 6 × Fin n) := subdivideF1 (Fin 6) n (EuclideanSpace.single 5 1)
  have hp : bdy Gn p =
      EuclideanSpace.single (Sum.inl (1 : Fin 4)) 1 -
        EuclideanSpace.single (Sum.inl (3 : Fin 4)) 1 := by
    dsimp only [Gn, p]
    have hcm := LinearMap.congr_fun (isChainMap_iff.mp (isChainMap_subdivide alphaGraph n))
      (EuclideanSpace.single (5 : Fin 6) (1 : ℝ))
    dsimp only [LinearMap.comp_apply] at hcm
    rw [hcm, bdy_single]
    simp [alphaGraph_tgt, alphaGraph_src, map_sub, subdivideF0_single]
  rw [phantom_network_projections hconn d (alphaSubdivLoopBasis n) hp]
  have hpp : ⟪p, p⟫_ℝ = (n : ℝ) := by
    dsimp only [p]
    rw [inner_subdivideF1]
    simp
  have hsing : ∀ a b : Fin 6,
      ⟪EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
        if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 6))
  have hw : ∀ j : Fin 3,
      ⟪p, (alphaSubdivLoop n j : EC (Fin 6 × Fin n))⟫_ℝ = if j = 2 then (n : ℝ) else 0 := fun j ↦ by
    change ⟪subdivideF1 (Fin 6) n (EuclideanSpace.single 5 1),
        subdivideF1 (Fin 6) n (alphaBaseLoop j)⟫_ℝ = _
    rw [inner_subdivideF1]
    have hinner5 : ⟪EuclideanSpace.single (5 : Fin 6) (1 : ℝ), alphaBaseLoop j⟫_ℝ =
        if j = 2 then 1 else 0 := by
      fin_cases j <;>
        simp only [alphaBaseLoop, inner_add_right, inner_sub_right, hsing, Fin.reduceEq,
          ↓reduceIte] <;> norm_num
    rw [hinner5]
    split_ifs <;> ring
  have hℓ0 : ⟪p, (alphaSubdivLoopBasis n 0 : EC (Fin 6 × Fin n))⟫_ℝ = 0 := by
    rw [alphaSubdivLoopBasis_apply]
    simp [alphaSubdivLoopVec, inner_smul_right, hw]
  have hℓ1 : ⟪p, (alphaSubdivLoopBasis n 1 : EC (Fin 6 × Fin n))⟫_ℝ = 0 := by
    rw [alphaSubdivLoopBasis_apply]
    simp [alphaSubdivLoopVec, inner_add_right, inner_smul_right, hw]
  have hℓ2 : ⟪p, (alphaSubdivLoopBasis n 2 : EC (Fin 6 × Fin n))⟫_ℝ =
      Real.sqrt (1 / (2 * (n : ℝ))) * (n : ℝ) := by
    rw [alphaSubdivLoopBasis_apply]
    simp [alphaSubdivLoopVec, inner_add_right, inner_smul_right, hw]
  rw [hpp, Fin.sum_univ_three, hℓ0, hℓ1, hℓ2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

end AlphaGraph

/-! ### Freely Jointed Networks -/

section FreelyJointedNetworks

/-- Uniform area probability measure on the unit sphere `S² ⊂ ℝ³`, pushed forward as a probability
measure on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def uniformSphereVecMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val

/-- Definitional expansion of `uniformSphereVecMeasure`. -/
theorem uniformSphereVecMeasure_def :
    uniformSphereVecMeasure =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map Subtype.val := by
  rfl

/-- `uniformSphereVecMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 3)`. -/
instance isProbabilityMeasure_uniformSphereVecMeasure :
    IsProbabilityMeasure uniformSphereVecMeasure :=
  (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.aemeasurable).mpr inferInstance

private noncomputable def orthEuclideanLIE3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let M : Matrix (Fin 3) (Fin 3) ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ)
  have hQT_Q : Mᵀ * M = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hQ_QT : M * Mᵀ = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp Q.2
  { toLinearEquiv :=
      LinearEquiv.ofLinearMap M.toEuclideanLin Mᵀ.toEuclideanLin
        (by rw [← Matrix.toLpLin_mul_same, hQ_QT, Matrix.toLpLin_one])
        (by rw [← Matrix.toLpLin_mul_same, hQT_Q, Matrix.toLpLin_one])
    norm_map' := fun x ↦ by
      change ‖M.toEuclideanLin x‖ = ‖x‖
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; congr 1
      have hquad := Matrix.inner_toEuclideanLin_toEuclideanLin M 1 x
      rw [Matrix.toLpLin_one, LinearMap.id_apply] at hquad
      have hunit : Mᴴ * 1 * M = 1 := by
        rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hQT_Q]
      rw [hquad, hunit, Matrix.toLpLin_one, LinearMap.id_apply] }

/-- `uniformSphereVecMeasure` is `O(3)`-invariant. -/
theorem uniformSphereVecMeasure_orthInvariant (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    uniformSphereVecMeasure.map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)) =
      uniformSphereVecMeasure := by
  let eQ := orthEuclideanLIE3 Q
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Subtype.map eQ fun x hx ↦ by simpa using hx
  have hcomm : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) =
      Subtype.val ∘ f := by
    funext x
    rfl
  have hf_meas : Measurable f :=
    (eQ.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  rw [uniformSphereVecMeasure_def,
    Measure.map_map (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous.measurable
      continuous_subtype_val.measurable,
    hcomm, ← Measure.map_map continuous_subtype_val.measurable hf_meas,
    eQ.map_uniformSphereMeasure]

/-- `uniformSphereVecMeasure` has finite first moment. -/
theorem integrable_norm_uniformSphereVecMeasure :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖) uniformSphereVecMeasure := by
  rw [uniformSphereVecMeasure_def,
    integrable_map_measure continuous_norm.aestronglyMeasurable
      continuous_subtype_val.aemeasurable]
  exact (continuous_norm.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Joint distribution on `ED (E × Fin n) 3` of independent edge displacements chosen from the
uniform area measure on `S² ⊂ ℝ³` (Definition of a freely jointed network). -/
noncomputable def freelyJointedNetworkMeasure (E : Type*) [Fintype E] (n : ℕ) :
    Measure (ED (E × Fin n) 3) :=
  jointEdgeMeasure (fun _ : E × Fin n ↦ uniformSphereVecMeasure)

/-- Definitional expansion of `freelyJointedNetworkMeasure`. -/
theorem freelyJointedNetworkMeasure_def (E : Type*) [Fintype E] (n : ℕ) :
    freelyJointedNetworkMeasure E n =
      jointEdgeMeasure (fun _ : E × Fin n ↦ uniformSphereVecMeasure) := by rfl

/-- `freelyJointedNetworkMeasure E n` is a probability measure. -/
instance isProbabilityMeasure_freelyJointedNetworkMeasure (E : Type*) [Fintype E] (n : ℕ) :
    IsProbabilityMeasure (freelyJointedNetworkMeasure E n) := by
  rw [freelyJointedNetworkMeasure_def]
  infer_instance

private lemma measure_pi_uniformSphereVecMeasure_eq (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ uniformSphereVecMeasure) = freelyJointedArmVecMeasure n := by
  rw [freelyJointedArmVecMeasure_def, freelyJointedArmMeasure_def]
  simp_rw [uniformSphereVecMeasure_def]
  exact (Measure.pi_map_pi (fun _ : Fin n ↦ continuous_subtype_val.aemeasurable)).symm

private lemma rayleighWalkDensity_bdd {n : ℕ} (hn : 3 ≤ n) :
    ∃ B : ℝ, ∀ r : ℝ, 0 ≤ r → rayleighWalkDensity n r ≤ B := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (n : ℝ)) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image (continuous_rayleighWalkDensity hn).continuousOn
  refine ⟨max B 0, fun r hr ↦ ?_⟩
  by_cases hrn : r ≤ (n : ℝ)
  · exact (hB ⟨r, ⟨hr, hrn⟩, rfl⟩).trans (le_max_left _ _)
  · have h0 : rayleighWalkDensity n r = 0 :=
      rayleighWalkDensity_eq_zero_of_natCast_le hn
        (by rw [abs_of_nonneg hr]; exact le_of_not_ge hrn)
    rw [h0]
    exact le_max_right _ _

private lemma rayleighWalkDensity_isLittleO {n : ℕ} (hn : 3 ≤ n) (m : ℤ) :
    Asymptotics.IsLittleO Filter.atTop (rayleighWalkDensity n) (fun r : ℝ ↦ r ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (n : ℝ)] with r hr
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg n) hr
  have h0 : rayleighWalkDensity n r = 0 :=
    rayleighWalkDensity_eq_zero_of_natCast_le hn (by rwa [abs_of_nonneg hr0])
  rw [h0, norm_zero]
  exact mul_nonneg hc.le (norm_nonneg _)

/-- **Freely jointed networks**.
For any connected multigraph `G` and subdivision order `n ≥ 3`, the freely jointed network
measure `μn := freelyJointedNetworkMeasure E n` is compatible with `Gn := subdivideGraph G n`;
its pushforward along `subdivideF1 E n` is
`μ := jointEdgeMeasure (fun _ ↦ uniformSphereSumMeasure n)`, whose marginal has Rayleigh's
`sinc`-integral density, `μ` is compatible with `G`, and every measurable `O(3)`- and
translation-invariant observable `gn = g ∘ subdivideF0*` satisfies
`∫ X, gn X ∂νGn = ∫ X', g X' ∂νG`. -/
theorem freely_jointed_network {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} (hconn : G.toGraph.Connected)
    {n : ℕ} (hn : 3 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    let Gn := subdivideGraph G n
    let μn : Measure (ED (E × Fin n) 3) := freelyJointedNetworkMeasure E n
    let μ : Measure (ED E 3) := jointEdgeMeasure (fun _ : E ↦ uniformSphereSumMeasure n)
    let νGn := (condDistZero Gn 3 μn).map (bdyStar Gn 3).moorePenroseInverse
    let νG := (condDistZero G 3 μ).map (bdyStar G 3).moorePenroseInverse
    IsGraphCompatible Gn 3 μn ∧
      μn.map (homPullbackEuclidean (Fin 3) (subdivideF1 E n)) = μ ∧
      uniformSphereSumMeasure n =
        volume.withDensity (fun x ↦ ENNReal.ofReal (rayleighWalkIntegralDensity n ‖x‖)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
        rayleighWalkIntegralDensity n ‖x‖ =
          (1 / (2 * Real.pi ^ 2 * ‖x‖)) *
            ∫ y in Set.Ioi (0 : ℝ), y * Real.sin (‖x‖ * y) * Real.sinc y ^ n) ∧
      IsGraphCompatible G 3 μ ∧
      ∀ {gn : VP (V ⊕ (E × Fin (n - 1))) 3 → ℝ} {g : VP V 3 → ℝ},
        gn = g ∘ homPullbackEuclidean (Fin 3) (subdivideF0 V E n) →
        Measurable gn →
        (∀ (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
          (X : VP (V ⊕ (E × Fin (n - 1))) 3),
          gn (orthAct (V ⊕ (E × Fin (n - 1))) Q X) = gn X) →
        (∀ Y ∈ LinearMap.ker (bdyStar Gn 3),
          ∀ X : VP (V ⊕ (E × Fin (n - 1))) 3, gn (X + Y) = gn X) →
        Measurable g ∧ (Integrable gn νGn ↔ Integrable g νG) ∧
          ∫ X, gn X ∂νGn = ∫ X', g X' ∂νG := by
  intro _ Gn μn μ νGn νG
  have har := conditional_probability_for_arms_vec hn
  have hpi : Measure.pi (fun _ : Fin n ↦ uniformSphereVecMeasure) =
      freelyJointedArmVecMeasure n :=
    measure_pi_uniformSphereVecMeasure_eq n
  have hftc_eq : ftc n 3 = fun v : Fin n → EuclideanSpace ℝ (Fin 3) ↦ ∑ i, v i :=
    funext (ftc_def n 3)
  have hpush_arm : (Measure.pi (fun _ : Fin n ↦ uniformSphereVecMeasure)).map (ftc n 3) =
      uniformSphereSumMeasure n := by
    rw [hpi, hftc_eq]
    exact har.1
  have hρ_decomp : ∀ _e : E,
      IsTjurDecomposition (Measure.pi fun _ : Fin n ↦ uniformSphereVecMeasure) (ftc n 3)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (n : ℝ))
        (fun y ↦ (rayleighWalkCondMeasure n y).map fun x i ↦ (x i : EuclideanSpace ℝ (Fin 3)))
        ((Measure.pi fun _ : Fin n ↦ uniformSphereVecMeasure).map (ftc n 3)) := fun _ ↦ by
    rw [hpush_arm, hpi, hftc_eq]
    exact har.2.2.2.1
  have hρ_dens : ∀ _e : E,
      uniformSphereSumMeasure n =
        volume.withDensity fun x : EuclideanSpace ℝ (Fin 3) ↦
          ENNReal.ofReal (rayleighWalkDensity n ‖x‖) := fun _ ↦
    uniformSphereSumMeasure_eq_withDensity hn
  have hp_cont : ∀ _e : E, ContinuousOn (rayleighWalkDensity n) (Set.Ici 0) := fun _ ↦
    (continuous_rayleighWalkDensity hn).continuousOn
  have hp_nonneg : ∀ (_e : E) (r : ℝ), 0 ≤ r → 0 ≤ rayleighWalkDensity n r := fun _ _ hr ↦
    rayleighWalkDensity_nonneg hn hr
  have hp_bdd : ∀ _e : E, ∃ B, ∀ r, 0 ≤ r → rayleighWalkDensity n r ≤ B := fun _ ↦
    rayleighWalkDensity_bdd hn
  have hp_pos : ∀ _e : E, ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → 0 < rayleighWalkDensity n r := fun _ ↦
    ⟨(n : ℝ), Nat.cast_pos.mpr (by omega), fun r hr0 hrn ↦
      rayleighWalkDensity_pos_of_lt hn hr0 hrn⟩
  have hp_decay : ∀ (_e : E) (m : ℤ),
      Asymptotics.IsLittleO Filter.atTop (rayleighWalkDensity n) (fun r : ℝ ↦ r ^ m) := fun _ m ↦
    rayleighWalkDensity_isLittleO hn m
  have hp_vanish : ∀ (_e : E) (x : EuclideanSpace ℝ (Fin 3)),
      x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (n : ℝ) →
        rayleighWalkDensity n ‖x‖ = 0 := fun _ x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
    exact rayleighWalkDensity_eq_zero_of_natCast_le hn (by rwa [abs_of_nonneg (norm_nonneg x)])
  have hcompat_G : IsGraphCompatible G 3 μ :=
    (compatibility_for_joint_distributions hconn hρ_dens hp_cont hp_nonneg hp_bdd hp_pos
      hp_decay).2.2.1
  have hconc_G :=
    exists_ball_condDist_subset_of_jointDensity hconn hρ_dens hp_cont hp_nonneg hp_bdd hp_pos
      hp_decay hp_vanish
  have hsub := subdivisions_and_compatibility (V := V) (E := E) (G := G) hconn (n := n) (d := 3)
    (ρSub := fun _ _ ↦ uniformSphereVecMeasure)
    (fun _ _ Q ↦ uniformSphereVecMeasure_orthInvariant Q)
    (U := fun _ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (n : ℝ))
    (fun _ ↦ Metric.isOpen_ball) hρ_decomp
    (by simpa [hpush_arm] using hcompat_G)
    (by simpa [hpush_arm] using hconc_G)
  have hμn_eq : μn = jointEdgeMeasure (fun _ : E × Fin n ↦ uniformSphereVecMeasure) :=
    freelyJointedNetworkMeasure_def E n
  have hμ_eq : jointEdgeMeasure (fun _ : E ↦
      (Measure.pi fun _ : Fin n ↦ uniformSphereVecMeasure).map (ftc n 3)) = μ := by
    simp_rw [hpush_arm]; rfl
  refine ⟨?_, ?_, uniformSphereSumMeasure_eq_withDensity_rayleighWalkIntegralDensity hn,
    fun x hx ↦ rayleighWalkIntegralDensity_of_ne_zero hn (norm_ne_zero_iff.mpr hx),
    hcompat_G, ?_⟩
  · simpa only [Gn, hμn_eq] using hsub.1
  · simpa only [hμn_eq, hμ_eq] using hsub.2.1
  · intro gn g hg hm ho ht
    simpa only [Gn, νGn, νG, hμn_eq, hμ_eq] using hsub.2.2.2 hg hm ho ht

end FreelyJointedNetworks

/-! ### Centered `K₄` (`α`-Graph) Parametrization -/

section AlphaCenteredParam

private noncomputable def alphaCenteredVertex (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => (1 / 4 : ℝ) • (x 0 + x 1 + x 2)
  | 1 => (1 / 4 : ℝ) • (x 0 - x 1 - x 2)
  | 2 => (1 / 4 : ℝ) • (-x 0 + x 1 - x 2)
  | 3 => (1 / 4 : ℝ) • (-x 0 - x 1 + x 2)

/-- Linear parametrization `(x₁, x₂, x₃) ↦ (1/4)(x₁+x₂+x₃, x₁-x₂-x₃, -x₁+x₂-x₃, -x₁-x₂+x₃)` of
centered four-vertex configurations `centeredSubspace (Fin 4) 3 ⊂ VP (Fin 4) 3`. -/
noncomputable def alphaCenteredParam :
    (Fin 3 → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] VP (Fin 4) 3 where
  toFun x := WithLp.toLp 2 fun kv : Fin 3 × Fin 4 ↦ alphaCenteredVertex x kv.2 kv.1
  map_add' x y := by
    ext ⟨k, v⟩
    fin_cases v <;> simp [alphaCenteredVertex] <;> ring
  map_smul' c x := by
    ext ⟨k, v⟩
    fin_cases v <;> simp [alphaCenteredVertex] <;> ring

/-- Definitional expansion of `alphaCenteredParam`. -/
theorem alphaCenteredParam_def (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    alphaCenteredParam x =
      WithLp.toLp 2 fun kv : Fin 3 × Fin 4 ↦
        match kv.2 with
        | 0 => ((1 / 4 : ℝ) • (x 0 + x 1 + x 2)) kv.1
        | 1 => ((1 / 4 : ℝ) • (x 0 - x 1 - x 2)) kv.1
        | 2 => ((1 / 4 : ℝ) • (-x 0 + x 1 - x 2)) kv.1
        | 3 => ((1 / 4 : ℝ) • (-x 0 - x 1 + x 2)) kv.1 := by
  ext ⟨k, v⟩
  fin_cases v <;> rfl

@[simp]
theorem vertexPos_alphaCenteredParam_zero (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    vertexPos (alphaCenteredParam x) 0 = (1 / 4 : ℝ) • (x 0 + x 1 + x 2) := by
  ext k; rw [vertexPos_apply]; rfl

@[simp]
theorem vertexPos_alphaCenteredParam_one (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    vertexPos (alphaCenteredParam x) 1 = (1 / 4 : ℝ) • (x 0 - x 1 - x 2) := by
  ext k; rw [vertexPos_apply]; rfl

@[simp]
theorem vertexPos_alphaCenteredParam_two (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    vertexPos (alphaCenteredParam x) 2 = (1 / 4 : ℝ) • (-x 0 + x 1 - x 2) := by
  ext k; rw [vertexPos_apply]; rfl

@[simp]
theorem vertexPos_alphaCenteredParam_three (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    vertexPos (alphaCenteredParam x) 3 = (1 / 4 : ℝ) • (-x 0 - x 1 + x 2) := by
  ext k; rw [vertexPos_apply]; rfl

/-- `alphaCenteredParam` is injective. -/
theorem injective_alphaCenteredParam : Function.Injective alphaCenteredParam := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : vertexPos (alphaCenteredParam x) 0 = 0 := by rw [hx]; ext k; simp [vertexPos_apply]
  have h1 : vertexPos (alphaCenteredParam x) 1 = 0 := by rw [hx]; ext k; simp [vertexPos_apply]
  have h2 : vertexPos (alphaCenteredParam x) 2 = 0 := by rw [hx]; ext k; simp [vertexPos_apply]
  have h3 : vertexPos (alphaCenteredParam x) 3 = 0 := by rw [hx]; ext k; simp [vertexPos_apply]
  funext i
  ext k
  have hk0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h0
  have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h1
  have hk2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h2
  have hk3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) h3
  simp only [vertexPos_alphaCenteredParam_zero, vertexPos_alphaCenteredParam_one,
    vertexPos_alphaCenteredParam_two, vertexPos_alphaCenteredParam_three, PiLp.smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul] at hk0 hk1 hk2 hk3
  fin_cases i
  · change (x 0) k = 0; linarith
  · change (x 1) k = 0; linarith
  · change (x 2) k = 0; linarith

/-- The range of `alphaCenteredParam` is the full 9-dimensional subspace
`centeredSubspace (Fin 4) 3` of centered four-vertex configurations in `ℝ³`. -/
theorem range_alphaCenteredParam_eq_centeredSubspace :
    LinearMap.range alphaCenteredParam = centeredSubspace (Fin 4) 3 := by
  ext X
  rw [LinearMap.mem_range, mem_centeredSubspace_iff, isCentered_iff]
  constructor
  · rintro ⟨x, rfl⟩
    ext k
    simp only [centerOfMass_apply, PiLp.zero_apply, Fin.sum_univ_four, Fintype.card_fin]
    have hv : ∀ v : Fin 4, (alphaCenteredParam x) (k, v) = vertexPos (alphaCenteredParam x) v k :=
      fun v ↦ (vertexPos_apply _ v k).symm
    simp_rw [hv]
    simp only [vertexPos_alphaCenteredParam_zero, vertexPos_alphaCenteredParam_one,
      vertexPos_alphaCenteredParam_two, vertexPos_alphaCenteredParam_three, PiLp.smul_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    norm_num; ring
  · intro hX
    let x : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![(2 : ℝ) • (vertexPos X 0 + vertexPos X 1),
        (2 : ℝ) • (vertexPos X 0 + vertexPos X 2),
        (2 : ℝ) • (vertexPos X 0 + vertexPos X 3)]
    refine ⟨x, ?_⟩
    ext ⟨k, v⟩
    have hsum := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z k) hX
    simp only [centerOfMass_apply, PiLp.zero_apply, Fin.sum_univ_four, Fintype.card_fin] at hsum
    have hsum' : X (k, 0) + X (k, 1) + X (k, 2) + X (k, 3) = 0 := by linarith
    fin_cases v
    · change (alphaCenteredParam x) (k, 0) = X (k, 0)
      rw [← vertexPos_apply]
      simp only [vertexPos_alphaCenteredParam_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, PiLp.add_apply,
        vertexPos_apply, smul_eq_mul]
      linarith
    · change (alphaCenteredParam x) (k, 1) = X (k, 1)
      rw [← vertexPos_apply]
      simp only [vertexPos_alphaCenteredParam_one, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, vertexPos_apply, smul_eq_mul]
      linarith
    · change (alphaCenteredParam x) (k, 2) = X (k, 2)
      rw [← vertexPos_apply]
      simp only [vertexPos_alphaCenteredParam_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.neg_apply, vertexPos_apply, smul_eq_mul]
      linarith
    · change (alphaCenteredParam x) (k, 3) = X (k, 3)
      rw [← vertexPos_apply]
      simp only [vertexPos_alphaCenteredParam_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.neg_apply, vertexPos_apply, smul_eq_mul]
      linarith

/-- Explicit edge displacements of `bdyStar alphaGraph 3 (alphaCenteredParam x)` along all six
edges of `alphaGraph`: each edge displacement is `± (1 / 2) • (x_a ± x_b)`. -/
theorem edgeDisp_bdyStar_alphaCenteredParam (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) 0 = -(1 / 2 : ℝ) • (x 1 + x 2) ∧
      edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) 1 = -(1 / 2 : ℝ) • (x 0 + x 2) ∧
      edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) 2 = -(1 / 2 : ℝ) • (x 0 + x 1) ∧
      edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) 3 = (1 / 2 : ℝ) • (x 0 - x 1) ∧
      edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) 4 = -(1 / 2 : ℝ) • (x 1 - x 2) ∧
      edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) 5 = (1 / 2 : ℝ) • (x 0 - x 2) := by
  have hedge : ∀ e : Fin 6,
      edgeDisp (bdyStar alphaGraph 3 (alphaCenteredParam x)) e =
        vertexPos (alphaCenteredParam x) (alphaGraph.tgt e) -
          vertexPos (alphaCenteredParam x) (alphaGraph.src e) := fun e ↦ by
    rw [← disp_eq_bdyStar, edgeDisp_disp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hedge]; ext k; simp [alphaGraph_src, alphaGraph_tgt]; ring)

end AlphaCenteredParam

end Papers.arxiv_2205_09049
