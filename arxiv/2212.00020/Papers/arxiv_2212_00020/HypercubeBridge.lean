module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "Abstract Model of Continuous-Time
   Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer", arXiv:2212.00020
   (v1), https://arxiv.org/abs/2212.00020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00020.GraphAndTransfer
public import PaperLib.Combinatorics.SpectralGraph.HypercubeStateTransfer
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Canonical Hypercube and Quantum-Walk Bridge

This module connects the finite-subset CTQW objects from Sections 3.2-3.4 of Ce Wang's
*Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State
Transfer* (`arXiv:2212.00020v1`) to Mathlib's `SimpleGraph.lapMatrix` and PaperLib's
`SimpleGraph.hypercubeGraph`, `SimpleGraph.quantumWalk`, `SimpleGraph.HasPerfectStateTransferAt`,
and `SimpleGraph.IsPeriodicGraph`.

## Main declarations

- `gammaL_symmDiff_group_laws`: explicit group laws on `\Gamma_L` under symmetric difference.
- `cubeGraphIsoHypercube`, `cubeGraphIsoHypercube_apply`, `cubeGraphIsoHypercube_symm_apply_mem`,
  `cubeGraphIsoHypercube_compl`: canonical graph isomorphism
  `cubeGraph L ≃g SimpleGraph.hypercubeGraph (L + 1)`.
- `graphLaplacian_apply_eq_lapMatrix_mulVec`, `lapMatrix_cubeGraph_eq_sub_adjMatrix`:
  identification of `\widetilde{\Delta}_L` with `(cubeGraph L).lapMatrix ℂ`.
- `exp_graphLaplacian_basis_apply`, `inner_ctqwUnitary_zVecL_eq_cubeGraph_quantumWalk`,
  `inner_ctqwUnitary_zVecL_eq_hypercube_quantumWalk`, `norm_inner_ctqwUnitary_eq_norm_quantumWalk`:
  phase-shifted identification of CTQW amplitudes with `SimpleGraph.quantumWalk`.
- `hasPerfectStateTransfer_iff_cubeGraph_hasPerfectStateTransferAt`,
  `cubeGraph_hasPerfectStateTransferAt_half_pi`, `cubeGraph_isPeriodicGraph`: equivalence between
  `HasPerfectStateTransfer` and `SimpleGraph.HasPerfectStateTransferAt`, antipodal PST at
  `Real.pi / 2`, and global periodicity of `cubeGraph L`.

## Source correspondence

- `arXiv:2212.00020v1`, Subsection 3.2: `gammaL_symmDiff_group_laws`.
- `arXiv:2212.00020v1`, Subsections 3.3-3.4: `cubeGraphIsoHypercube`,
  `graphLaplacian_apply_eq_lapMatrix_mulVec`, `lapMatrix_cubeGraph_eq_sub_adjMatrix`,
  `exp_graphLaplacian_basis_apply`, `inner_ctqwUnitary_zVecL_eq_cubeGraph_quantumWalk`,
  `inner_ctqwUnitary_zVecL_eq_hypercube_quantumWalk`,
  `hasPerfectStateTransfer_iff_cubeGraph_hasPerfectStateTransferAt`,
  `cubeGraph_hasPerfectStateTransferAt_half_pi`, `cubeGraph_isPeriodicGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00020

open scoped Matrix symmDiff

/-! ### Group Laws on `\Gamma_L` and Isomorphism with `hypercubeGraph (L + 1)` -/

/-- Explicit algebraic group laws on `\Gamma_L` under symmetric difference `\triangle`:
closure, associativity, commutativity, identity `\emptyset`, and self-inverse property. -/
theorem gammaL_symmDiff_group_laws (L : ℕ) :
    (∀ {σ τ}, σ ∈ GammaL L → τ ∈ GammaL L → σ ∆ τ ∈ GammaL L) ∧
      (∀ σ τ γ : Gamma, (σ ∆ τ) ∆ γ = σ ∆ (τ ∆ γ)) ∧
      (∀ σ τ : Gamma, σ ∆ τ = τ ∆ σ) ∧
      (∅ ∈ GammaL L ∧ ∀ σ : Gamma, ∅ ∆ σ = σ ∧ σ ∆ ∅ = σ) ∧
      (∀ σ : Gamma, σ ∆ σ = ∅) :=
  ⟨fun hσ hτ ↦ symmDiff_mem_GammaL hσ hτ, symmDiff_assoc, symmDiff_comm,
    ⟨empty_mem_GammaL L, fun σ ↦ ⟨bot_symmDiff σ, symmDiff_bot σ⟩⟩, symmDiff_self⟩

/-- Canonical graph isomorphism `cubeGraph L ≃g SimpleGraph.hypercubeGraph (L + 1)` sending
`\sigma \in \Gamma_L` to its indicator bitstring `i \mapsto \mathrm{decide}(i \in \sigma)`. -/
@[expose]
def cubeGraphIsoHypercube (L : ℕ) : cubeGraph L ≃g SimpleGraph.hypercubeGraph (L + 1) where
  toEquiv :=
    { toFun := fun σ i ↦ decide (i.1 ∈ σ.1)
      invFun := fun x ↦
        ⟨(Finset.univ.filter (fun i : Fin (L + 1) ↦ x i = true)).map Fin.valEmbedding, by
          rw [mem_GammaL_iff_forall_le]
          intro k hk
          rw [Finset.mem_map] at hk
          rcases hk with ⟨i, _, rfl⟩
          exact Nat.lt_succ_iff.mp i.2⟩
      left_inv := fun σ ↦ by
        ext k
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hk
          have hklt : k < L + 1 := Nat.lt_succ_of_le ((mem_GammaL_iff_forall_le L σ.1).mp σ.2 k hk)
          exact ⟨⟨k, hklt⟩, hk, rfl⟩
      right_inv := fun x ↦ by
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply, Fin.val_eq_val]
        by_cases hxi : x i = true
        · simp [hxi]
        · simp [Bool.eq_false_iff.mpr hxi] }
  map_rel_iff' := by
    intro σ τ
    simp only [Equiv.coe_fn_mk, SimpleGraph.hypercubeGraph_adj_iff_existsUnique,
      cubeGraph_adj_iff]
    constructor
    · rintro ⟨i, hne, huniq⟩
      have hsd : symmDiff σ.1 τ.1 = {i.1} := by
        ext k
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        constructor
        · intro hk
          have hklt : k < L + 1 := by
            rcases hk with ⟨hkσ, _⟩ | ⟨hkτ, _⟩
            · exact Nat.lt_succ_of_le ((mem_GammaL_iff_forall_le L σ.1).mp σ.2 k hkσ)
            · exact Nat.lt_succ_of_le ((mem_GammaL_iff_forall_le L τ.1).mp τ.2 k hkτ)
          have hnek : decide (k ∈ σ.1) ≠ decide (k ∈ τ.1) := by
            rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          exact congrArg Fin.val (huniq ⟨k, hklt⟩ hnek)
        · rintro rfl
          by_cases hσ : i.1 ∈ σ.1 <;> by_cases hτ : i.1 ∈ τ.1 <;> simp_all
      rw [hsd, Finset.card_singleton]
    · intro hcard
      obtain ⟨k, hsd⟩ := Finset.card_eq_one.mp hcard
      have hkmem : k ∈ symmDiff σ.1 τ.1 := hsd ▸ Finset.mem_singleton_self k
      have hkL : k ≤ L := (mem_GammaL_iff_forall_le L _).mp (symmDiff_mem_GammaL σ.2 τ.2) k hkmem
      let i : Fin (L + 1) := ⟨k, Nat.lt_succ_of_le hkL⟩
      refine ⟨i, ?_, fun j hj ↦ ?_⟩
      · rcases Finset.mem_symmDiff.mp hkmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [i, h1, h2]
      · have hjmem : j.1 ∈ symmDiff σ.1 τ.1 := by
          rw [Finset.mem_symmDiff]
          by_cases hσ : j.1 ∈ σ.1 <;> by_cases hτ : j.1 ∈ τ.1 <;> simp_all
        rw [hsd, Finset.mem_singleton] at hjmem
        exact Fin.ext hjmem

@[simp]
theorem cubeGraphIsoHypercube_apply (L : ℕ) (σ : ↥(GammaL L)) (i : Fin (L + 1)) :
    cubeGraphIsoHypercube L σ i = decide (i.1 ∈ σ.1) :=
  rfl

@[simp]
theorem cubeGraphIsoHypercube_symm_apply_mem (L : ℕ) (x : Fin (L + 1) → Bool) (i : Fin (L + 1)) :
    i.1 ∈ ((cubeGraphIsoHypercube L).symm x).1 ↔ x i = true := by
  change i.1 ∈ (Finset.univ.filter (fun j : Fin (L + 1) ↦ x j = true)).map Fin.valEmbedding ↔
    x i = true
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, ha, h⟩ ↦ Fin.ext h ▸ ha, fun h ↦ ⟨i, h, rfl⟩⟩

@[simp]
theorem cubeGraphIsoHypercube_compl (L : ℕ) (σ : ↥(GammaL L)) :
    cubeGraphIsoHypercube L ⟨natPrefix L \ σ.1, sdiff_mem_GammaL (natPrefix_mem_GammaL L)⟩ =
      fun i ↦ !(cubeGraphIsoHypercube L σ i) := by
  ext i
  have hi : i.1 ∈ natPrefix L := (mem_natPrefix_iff L i.1).mpr (Nat.lt_succ_iff.mp i.2)
  by_cases h : i.1 ∈ σ.1 <;> simp [h, hi]

/-! ### Matrix Laplacian and Quantum Walk Bridge -/

/-- The graph Laplacian `\widetilde{\Delta}_L` on `C(\Gamma_L)` acts by left-multiplying by
Mathlib's `SimpleGraph.lapMatrix`. -/
theorem graphLaplacian_apply_eq_lapMatrix_mulVec (L : ℕ) (f : GraphFunSpace L)
    (σ : ↥(GammaL L)) :
    graphLaplacian L f σ = ((cubeGraph L).lapMatrix ℂ *ᵥ f.ofLp) σ := by
  rw [graphLaplacian_apply, SimpleGraph.lapMatrix_mulVec_apply']

/-- For the `(L + 1)`-regular graph `cubeGraph L`, `lapMatrix ℂ` equals `(L + 1) • 1 - adjMatrix ℂ`.
-/
theorem lapMatrix_cubeGraph_eq_sub_adjMatrix (L : ℕ) :
    (cubeGraph L).lapMatrix ℂ =
      ((L + 1 : ℕ) : ℂ) • (1 : Matrix ↥(GammaL L) ↥(GammaL L) ℂ) -
        (cubeGraph L).adjMatrix ℂ := by
  rw [SimpleGraph.lapMatrix]
  congr 1
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [SimpleGraph.degMatrix, cubeGraph_degree]
  · simp [SimpleGraph.degMatrix, h]

private noncomputable def matrixToCLM (L : ℕ) :
    Matrix ↥(GammaL L) ↥(GammaL L) ℂ →+* (GraphFunSpace L →L[ℂ] GraphFunSpace L) where
  toFun M := LinearMap.toContinuousLinearMap M.toEuclideanLin
  map_one' := by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
    simp [Matrix.toEuclideanLin]
  map_mul' A B := by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  map_zero' := by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
    simp [Matrix.toEuclideanLin]
  map_add' A B := by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma continuous_matrixToCLM (L : ℕ) : Continuous (matrixToCLM L) := by
  let φL : Matrix ↥(GammaL L) ↥(GammaL L) ℂ →ₗ[ℂ] (GraphFunSpace L →L[ℂ] GraphFunSpace L) :=
    { toFun := matrixToCLM L
      map_add' := (matrixToCLM L).map_add
      map_smul' := fun c M ↦ by
        refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
        simp [matrixToCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
  exact φL.continuous_of_finiteDimensional

private lemma graphLaplacian_eq_matrixToCLM (L : ℕ) :
    graphLaplacian L = matrixToCLM L ((cubeGraph L).lapMatrix ℂ) := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
  rw [graphLaplacian_apply_eq_lapMatrix_mulVec]
  simp [matrixToCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private noncomputable def clmToMatrix (L : ℕ) :
    (GraphFunSpace L →L[ℂ] GraphFunSpace L) →ₗ[ℂ] Matrix ↥(GammaL L) ↥(GammaL L) ℂ where
  toFun T τ σ := T (graphBasisVec L σ) τ
  map_add' S T := by
    ext τ σ
    rfl
  map_smul' c T := by
    ext τ σ
    rfl

private lemma clmToMatrix_matrixToCLM (L : ℕ) (M : Matrix ↥(GammaL L) ↥(GammaL L) ℂ) :
    clmToMatrix L (matrixToCLM L M) = M := by
  ext τ σ
  have hbas : (graphBasisVec L σ).ofLp = Pi.single σ (1 : ℂ) := by
    ext γ
    rw [graphBasisVec_apply, Pi.single_apply]
  change (M *ᵥ (graphBasisVec L σ).ofLp) τ = M τ σ
  rw [hbas, Matrix.mulVec_single_one, Matrix.col_apply]

private lemma matrixToCLM_smul (L : ℕ) (c : ℂ) (M : Matrix ↥(GammaL L) ↥(GammaL L) ℂ) :
    matrixToCLM L (c • M) = c • matrixToCLM L M := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun σ ↦ ?_
  simp [matrixToCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma matrixToCLM_exp (L : ℕ) (X : Matrix ↥(GammaL L) ↥(GammaL L) ℂ) :
    NormedSpace.exp (matrixToCLM L X) = matrixToCLM L (NormedSpace.exp X) := by
  have hs_clm : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (matrixToCLM L X) ^ n) :=
    NormedSpace.expSeries_summable' (matrixToCLM L X)
  have hcont_inv : Continuous (clmToMatrix L) := (clmToMatrix L).continuous_of_finiteDimensional
  have hs_mat : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • X ^ n) := by
    have hmap := hs_clm.map (clmToMatrix L).toAddMonoidHom hcont_inv
    have hterm :
        (⇑(clmToMatrix L).toAddMonoidHom ∘
          fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (matrixToCLM L X) ^ n) =
          fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • X ^ n := by
      ext n τ σ
      change clmToMatrix L (((n.factorial : ℂ)⁻¹) • (matrixToCLM L X) ^ n) τ σ = _
      rw [← map_pow (matrixToCLM L), ← matrixToCLM_smul, clmToMatrix_matrixToCLM]
    rwa [hterm] at hmap
  have hsum_map :
      HasSum (fun n : ℕ ↦ matrixToCLM L (((n.factorial : ℂ)⁻¹) • X ^ n))
        (matrixToCLM L (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • X ^ n)) :=
    hs_mat.hasSum.map (matrixToCLM L).toAddMonoidHom (continuous_matrixToCLM L)
  have hterm_map :
      (fun n : ℕ ↦ matrixToCLM L (((n.factorial : ℂ)⁻¹) • X ^ n)) =
        fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • (matrixToCLM L X) ^ n := by
    ext n
    rw [matrixToCLM_smul, map_pow]
  simp_rw [NormedSpace.exp_eq_tsum ℂ]
  rw [hterm_map] at hsum_map
  exact hsum_map.tsum_eq

/-- Explicit matrix exponential formula for `exp (i t \widetilde{\Delta}_L)` in terms of
`SimpleGraph.quantumWalk`:
`exp(i t \widetilde{\Delta}_L)(e_\sigma)(\tau) =`
`e^{i t (L + 1)} * U_{cubeGraph L}(-t)_{\tau, \sigma}`. -/
theorem exp_graphLaplacian_basis_apply (L : ℕ) (t : ℝ) (σ τ : ↥(GammaL L)) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • graphLaplacian L) (graphBasisVec L σ) τ =
      Complex.exp (Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) *
        (cubeGraph L).quantumWalk (-t) τ σ := by
  let A : Matrix ↥(GammaL L) ↥(GammaL L) ℂ :=
    (Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) • (1 : Matrix ↥(GammaL L) ↥(GammaL L) ℂ)
  let B : Matrix ↥(GammaL L) ↥(GammaL L) ℂ :=
    (Complex.I * ((-t : ℝ) : ℂ)) • (cubeGraph L).adjMatrix ℂ
  have hsmul :
      (Complex.I * (t : ℂ)) • graphLaplacian L = matrixToCLM L (A + B) := by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun γ ↦ ?_
    have hL : (matrixToCLM L) ((cubeGraph L).lapMatrix ℂ) f γ = graphLaplacian L f γ :=
      congrArg (fun g : GraphFunSpace L ↦ g γ)
        (DFunLike.congr_fun (graphLaplacian_eq_matrixToCLM L).symm f)
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← hL,
      matrixToCLM, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      lapMatrix_cubeGraph_eq_sub_adjMatrix, A, B]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hcomm : Commute A B := by
    simp only [A, B]
    exact ((Commute.one_left _).smul_left _).smul_right _
  have hexp_add : NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
    Matrix.exp_add_of_commute A B hcomm
  have hexpA :
      NormedSpace.exp A =
        Complex.exp (Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) •
          (1 : Matrix ↥(GammaL L) ↥(GammaL L) ℂ) := by
    have hdiag : A = Matrix.diagonal (fun _ ↦ Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) := by
      ext i j
      by_cases h : i = j <;> simp [A, h]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, Complex.exp_eq_exp_ℂ]
  have hexpB : NormedSpace.exp B = (cubeGraph L).quantumWalk (-t) := by
    rw [SimpleGraph.quantumWalk_def]
  rw [hsmul, matrixToCLM_exp, hexp_add, hexpB]
  have hbas : (graphBasisVec L σ).ofLp = Pi.single σ (1 : ℂ) := by
    ext γ
    rw [graphBasisVec_apply, Pi.single_apply]
  simp [hexpA, matrixToCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hbas]

/-- Exact phase-shifted identity equating the CTQW transition amplitude
`\langle U_L(t) Z_\sigma, Z_\tau \rangle` with `(cubeGraph L).quantumWalk t \sigma \tau`. -/
theorem inner_ctqwUnitary_zVecL_eq_cubeGraph_quantumWalk (θ : ℕ → ℝ)
    (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ) (σ τ : ↥(GammaL L)) :
    inner ℂ (ctqwUnitary θ hθ L t (zVecL θ hθ L σ.1)) (zVecL θ hθ L τ.1) =
      Complex.exp (-Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) *
        (cubeGraph L).quantumWalk t σ τ := by
  have h1 :
      inner ℂ (ctqwUnitary θ hθ L t (zVecL θ hθ L σ.1)) (zVecL θ hθ L τ.1) =
        inner ℂ (NormedSpace.exp ((Complex.I * (t : ℂ)) • graphLaplacian L) (graphBasisVec L σ))
          (graphBasisVec L τ) := by
    calc
      inner ℂ (ctqwUnitary θ hθ L t (zVecL θ hθ L σ.1)) (zVecL θ hθ L τ.1)
        = inner ℂ ((fourierIso θ hθ L).symm (ctqwUnitary θ hθ L t (zVecL θ hθ L σ.1)))
            ((fourierIso θ hθ L).symm (zVecL θ hθ L τ.1)) :=
          ((fourierIso θ hθ L).symm.inner_map_map _ _).symm
      _ = inner ℂ
            (((fourierIso θ hθ L).symm.toLinearIsometry.toContinuousLinearMap ∘L
                ctqwUnitary θ hθ L t ∘L
                (fourierIso θ hθ L).toLinearIsometry.toContinuousLinearMap) (graphBasisVec L σ))
            (graphBasisVec L τ) := by
          rw [fourierIso_symm_zVecL, ← fourierIso_graphBasisVec θ hθ L σ]
          rfl
      _ = _ := by
          rw [conj_ctqwUnitary_eq_exp_graphLaplacian θ hθ L t]
  have h2 :
      inner ℂ (NormedSpace.exp ((Complex.I * (t : ℂ)) • graphLaplacian L) (graphBasisVec L σ))
          (graphBasisVec L τ) =
        star (NormedSpace.exp ((Complex.I * (t : ℂ)) • graphLaplacian L) (graphBasisVec L σ) τ)
          := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [Finset.sum_eq_single τ]
    · simp [graphBasisVec_apply]
    · intro γ _ hne
      simp [graphBasisVec_apply, hne]
    · intro hnot
      exact absurd (Finset.mem_univ τ) hnot
  rw [h1, h2, exp_graphLaplacian_basis_apply, star_mul']
  have hstar_exp :
      star (Complex.exp (Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ))) =
        Complex.exp (-Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [mul_assoc]
  have hstar_walk :
      star ((cubeGraph L).quantumWalk (-t) τ σ) = (cubeGraph L).quantumWalk t σ τ := by
    have hct := congrArg (fun M : Matrix ↥(GammaL L) ↥(GammaL L) ℂ ↦ M σ τ)
      ((cubeGraph L).quantumWalk_conjTranspose (-t))
    simpa [Matrix.conjTranspose_apply, neg_neg] using hct
  rw [hstar_exp, hstar_walk, mul_comm]

/-- Exact phase-shifted identity equating the CTQW transition amplitude
`\langle U_L(t) Z_\sigma, Z_\tau \rangle` with
`(SimpleGraph.hypercubeGraph (L + 1)).quantumWalk t`. -/
theorem inner_ctqwUnitary_zVecL_eq_hypercube_quantumWalk (θ : ℕ → ℝ)
    (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) (t : ℝ) (σ τ : ↥(GammaL L)) :
    inner ℂ (ctqwUnitary θ hθ L t (zVecL θ hθ L σ.1)) (zVecL θ hθ L τ.1) =
      Complex.exp (-Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) *
        (SimpleGraph.hypercubeGraph (L + 1)).quantumWalk t
          (cubeGraphIsoHypercube L σ) (cubeGraphIsoHypercube L τ) := by
  rw [inner_ctqwUnitary_zVecL_eq_cubeGraph_quantumWalk, (cubeGraphIsoHypercube L).quantumWalk_apply]

/-- Equality of transition-amplitude moduli between `ctqwUnitary` and
`(cubeGraph L).quantumWalk`. -/
theorem norm_inner_ctqwUnitary_eq_norm_quantumWalk (θ : ℕ → ℝ) (hθ : ∀ n, 0 < θ n ∧ θ n < 1)
    (L : ℕ) (t : ℝ) (σ τ : ↥(GammaL L)) :
    ‖inner ℂ (ctqwUnitary θ hθ L t (zVecL θ hθ L σ.1)) (zVecL θ hθ L τ.1)‖ =
      ‖(cubeGraph L).quantumWalk t σ τ‖ := by
  rw [inner_ctqwUnitary_zVecL_eq_cubeGraph_quantumWalk, norm_mul]
  have hexp : Complex.exp (-Complex.I * (t : ℂ) * ((L + 1 : ℕ) : ℂ)) =
      Complex.exp (((-(t * (L + 1 : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Perfect State Transfer and Periodicity Bridge -/

/-- For distinct nodes `\sigma \ne \tau` in `\Gamma_L` and `t_0 > 0`, the paper's PST condition
`HasPerfectStateTransfer` coincides with PaperLib's `SimpleGraph.HasPerfectStateTransferAt` on
`cubeGraph L`. -/
theorem hasPerfectStateTransfer_iff_cubeGraph_hasPerfectStateTransferAt (θ : ℕ → ℝ)
    (hθ : ∀ n, 0 < θ n ∧ θ n < 1) (L : ℕ) {σ τ : ↥(GammaL L)} (hne : σ ≠ τ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasPerfectStateTransfer θ hθ L σ.1 τ.1 t₀ ↔
      (cubeGraph L).HasPerfectStateTransferAt σ τ t₀ := by
  rw [hasPerfectStateTransfer_def, SimpleGraph.hasPerfectStateTransferAt_iff_norm_eq_one,
    norm_inner_ctqwUnitary_eq_norm_quantumWalk]
  exact ⟨fun h ↦ ⟨hne, ht₀, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Every vertex `\sigma \in \Gamma_L` of `cubeGraph L` exhibits perfect state transfer to its
complement `\mathbb{N}_L \setminus \sigma` at time `Real.pi / 2`. -/
theorem cubeGraph_hasPerfectStateTransferAt_half_pi (L : ℕ) (σ : ↥(GammaL L)) :
    (cubeGraph L).HasPerfectStateTransferAt σ
      ⟨natPrefix L \ σ.1, sdiff_mem_GammaL (natPrefix_mem_GammaL L)⟩ (Real.pi / 2) := by
  rw [← (cubeGraphIsoHypercube L).hasPerfectStateTransferAt_iff, cubeGraphIsoHypercube_compl]
  exact SimpleGraph.hypercubeGraph_hasPerfectStateTransferAt_half_pi (Nat.succ_pos L)
    (cubeGraphIsoHypercube L σ)

/-- Every hypercube graph `cubeGraph L` is a periodic graph. -/
theorem cubeGraph_isPeriodicGraph (L : ℕ) : (cubeGraph L).IsPeriodicGraph := by
  rw [← (cubeGraphIsoHypercube L).isPeriodicGraph_iff]
  exact SimpleGraph.hypercubeGraph_isPeriodicGraph (L + 1)

end Papers.arxiv_2212_00020
