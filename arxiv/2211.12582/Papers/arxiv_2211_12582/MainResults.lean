module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iliyas Noman, Yuan Yao, "Spectral
   conditions for spherical 2-distance sets", arXiv:2211.12582,
   https://arxiv.org/abs/2211.12582, DOI: https://doi.org/10.1016/j.disc.2025.114795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12582.Defs
public import Papers.arxiv_2211_12582.Representability
public import Papers.arxiv_2211_12582.SecondEigenvalue
public import Papers.arxiv_2211_12582.InterlacingBridge
public import Papers.arxiv_2211_12582.PosSemidefReduction
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Main Spectral Characterizations, Interlacing Cutoff, Regular Graphs, and Witnesses

Formalizes Sections 1 and 6 (`Introduction` and `finsec`, `paper.tex` lines 18--26 and 322--360)
of Noman and Yao, *Spectral Conditions for Spherical Two-Distance Sets* (`arXiv:2211.12582`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12582».isSphericallyRepresentable_iff_spectral`: Theorem 1.1
  (`\label{mainres}`), characterizing spherical representability of a graph on `d + 2` vertices in
  `ℝ^d` via the maximum eigenvalue and multiplicity of `λ₂` in `P A_G P`.
* `Papers.«arxiv-2211.12582».isSphericallyRepresentable_dim_iff_of_isSphericallyRepresentable`:
  Proposition 1.2 (`\label{lowestdimensionspherical}`), characterizing lower-dimensional
  Euclidean and spherical representability via `secondEigenvalueMultExclFirst`.
* `Papers.«arxiv-2211.12582».isSphericallyRepresentable_iff_interlacing_cutoff`,
  `Papers.«arxiv-2211.12582».lowestRepresentableDim_eq_of_interlacing_cutoff`: Theorem 6.1
  (repaired Cauchy interlacing cutoff characterization with explicit `0 < λ₂` and lowest
  representable dimension `|V| - (k + 1)`).
* `Papers.«arxiv-2211.12582»`
  `.isSphericallyRepresentable_of_isRegular_of_not_isCompleteMultipartite`:
  Corollary 6.2, showing every regular non-complete-multipartite graph on `d + 2` vertices is
  spherically representable in `ℝ^d`.
* Concrete witnesses: `cycleGraph 5` (`d = 3`, via Corollary 6.2), the non-regular square pyramid
  `squarePyramidGraph` (`2 K_2 ⊔ K_1` in `ℝ^3`), and `cycleGraph 4` (`K_{2,2}` on `Fin 4`,
  `d = 2`) showing necessity of `0 < λ₂` in the reduced-spectrum cutoff condition and sharpness
  of the multiplicity condition in Theorem 1.1.

## Source correspondence

* `paper.tex`, Section `Introduction` (L18--26): Theorem 1.1 (`\label{mainres}`) and
  Proposition 1.2 (`\label{lowestdimensionspherical}`).
* `paper.tex`, Section `finsec` (L322--360): proof of Theorem 1.1 and Proposition 1.2, Cauchy
  interlacing cutoff equivalence, and Corollary 6.2.

## Formalization notes

* In `paper.tex` (L350--351), the equivalent cutoff condition expressed using the `(d + 1)`
  eigenvalues `μ_1 ≥ ... ≥ μ_{n-1}` of the compression of `P A_G P` onto `1⊥` (omitting the zero
  eigenvalue on `1`) omits the positivity condition `λ₂(G) > 0`. For `K_{2,2} = C_4` on `4`
  vertices (`d = 2`), `μ₀ = λ₂ = 0` and the reduced cutoff holds at `k = 3` (1-indexed), yet
  `P A_G P` has multiplicity `3` for `0` instead of `2` and `K_{2,2}` is not spherical. We
  include `0 < secondEigenvalue G` in `isSphericallyRepresentable_iff_interlacing_cutoff` and
  verify the `K_{2,2}` witness explicitly.
-/

namespace Papers.arxiv_2211_12582

open Matrix SimpleGraph
open scoped BigOperators

public section

/-! ### Section 1: Main Spectral Characterization (Theorem 1.1) -/

section MainTheorem

private lemma projectedBBar_eq_mulVec_of_mem_onesOrth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {w : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) :
    (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ w =
      onesOrthProjMatrix V *ᵥ (spectralMatrixBBar G hV *ᵥ w) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    onesOrthProjMatrix_mulVec_of_mem_onesOrthSubmodule hw]

private lemma ker_spectralMatrixBBar_inter_onesOrth_le_projected
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    LinearMap.ker (spectralMatrixBBar G hV).mulVecLin ⊓ onesOrthSubmodule V ≤
      LinearMap.ker
        (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
        onesOrthSubmodule V := by
  intro w hw
  rw [Submodule.mem_inf, LinearMap.mem_ker] at hw ⊢
  refine ⟨?_, hw.2⟩
  change (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ w = 0
  rw [projectedBBar_eq_mulVec_of_mem_onesOrth G hV hw.2]
  change onesOrthProjMatrix V *ᵥ ((spectralMatrixBBar G hV).mulVecLin w) = 0
  rw [hw.1, Matrix.mulVec_zero]

private lemma ker_spectralMatrixBBar_inter_onesOrth_finrank
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV)) :
    Module.finrank ℝ
        ↥(LinearMap.ker (spectralMatrixBBar G hV).mulVecLin ⊓ onesOrthSubmodule V) =
      secondEigenvalueMultExclFirst G hV := by
  let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  let E₂ : Submodule ℝ (EuclideanSpace ℝ V) :=
    Module.End.eigenspace (G.adjMatrix ℝ).toEuclideanLin (secondEigenvalue G hV)
  let H : Submodule ℝ (EuclideanSpace ℝ V) :=
    (onesOrthSubmodule V).map e.symm.toLinearMap
  have hmap : (E₂ ⊓ H).map e.toLinearMap =
      LinearMap.ker (spectralMatrixBBar G hV).mulVecLin ⊓ onesOrthSubmodule V := by
    ext w
    simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, ⟨hxE, hxH⟩, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hxE
      have hx_eig : G.adjMatrix ℝ *ᵥ x.ofLp = secondEigenvalue G hV • x.ofLp := by
        simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hxE
      have hx_ker : spectralMatrixBBar G hV *ᵥ x.ofLp = 0 := by
        rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, hx_eig, sub_self]
      have hx_orth : x.ofLp ∈ onesOrthSubmodule V := by
        rcases Submodule.mem_map.mp hxH with ⟨y, hy, hyx⟩
        have hyx' : y = x.ofLp := (e.apply_symm_apply y).symm.trans (congrArg e hyx)
        exact hyx' ▸ hy
      exact ⟨hx_ker, hx_orth⟩
    · rintro ⟨hker, horth⟩
      refine ⟨e.symm w, ⟨?_, Submodule.mem_map.mpr ⟨w, horth, rfl⟩⟩, e.apply_symm_apply w⟩
      rw [Module.End.mem_eigenspace_iff]
      have hker' : spectralMatrixBBar G hV *ᵥ w = 0 := hker
      rw [spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker'
      exact WithLp.ofLp_injective 2 (by simpa [e, Matrix.toLpLin_apply] using hker'.symm)
  rw [← hmap, LinearEquiv.finrank_map_eq]
  exact finrank_eigenspace_secondEigenvalue_inter_onesOrth G hV h1

private lemma projectedBBar_mulVec_eq_zero_of_cond1Bar_dot_zero
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) (h1 : Cond1Bar (spectralMatrixBBar G hV)) {w : V → ℝ}
    (hw : w ∈ onesOrthSubmodule V) (hw0 : w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0) :
    (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ w = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let M := spectralMatrixBBar G hV
  let z : V → ℝ := (onesOrthProjMatrix V * M * onesOrthProjMatrix V) *ᵥ w
  have hz_eq : z = onesOrthProjMatrix V *ᵥ (M *ᵥ w) :=
    projectedBBar_eq_mulVec_of_mem_onesOrth G hV hw
  have hz_mem : z ∈ onesOrthSubmodule V := by
    rw [hz_eq]
    exact onesOrthProjMatrix_mulVec_mem_onesOrthSubmodule (M *ᵥ w)
  have hzw : z ⬝ᵥ (M *ᵥ w) = z ⬝ᵥ z := by
    calc z ⬝ᵥ (M *ᵥ w)
        = (onesOrthProjMatrix V *ᵥ z) ⬝ᵥ (M *ᵥ w) := by
            rw [onesOrthProjMatrix_mulVec_of_mem_onesOrthSubmodule hz_mem]
      _ = z ⬝ᵥ (onesOrthProjMatrix V *ᵥ (M *ᵥ w)) := by
            conv_lhs =>
              rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
                onesOrthProjMatrix_transpose, dotProduct_comm]
      _ = z ⬝ᵥ z := by rw [hz_eq]
  have hwz : w ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, spectralMatrixBBar_transpose, dotProduct_comm, hzw]
  let a : ℝ := z ⬝ᵥ (M *ᵥ z)
  let b : ℝ := z ⬝ᵥ z
  have ha : 0 ≤ a := (cond1Bar_def M).mp h1 z hz_mem
  have hb_nonneg : 0 ≤ b := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
  let t : ℝ := -b / (a + 1)
  have ht_mem : w + t • z ∈ onesOrthSubmodule V :=
    (onesOrthSubmodule V).add_mem hw ((onesOrthSubmodule V).smul_mem t hz_mem)
  have hquad := (cond1Bar_def M).mp h1 (w + t • z) ht_mem
  have hexp : (w + t • z) ⬝ᵥ (M *ᵥ (w + t • z)) = 2 * t * b + t ^ 2 * a := by
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw0, hzw, hwz]
    change 0 + t * b + (t * b + t * (t * a)) = 2 * t * b + t ^ 2 * a
    ring
  rw [hexp] at hquad
  have hden : 0 < a + 1 := by linarith
  have hcalc : 2 * t * b + t ^ 2 * a = -(b ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    dsimp only [t]; field_simp; ring
  rw [hcalc] at hquad
  have hnum : 0 ≤ -(b ^ 2 * (a + 2)) := by
    have hsq : 0 < (a + 1) ^ 2 := sq_pos_of_pos hden
    exact (div_nonneg_iff.mp hquad).resolve_right (fun h ↦ by linarith) |>.1
  have hb0 : z ⬝ᵥ z = 0 := sq_eq_zero_iff.mp (by nlinarith : b ^ 2 = 0)
  have hzero : ∀ i ∈ (Finset.univ : Finset V), z i * z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (z i)).mp hb0
  ext i
  exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))

/-- Spectral characterization of spherical representability: a graph `G` on `d + 2` vertices has
a spherical representation in `ℝ^d` if and only if the largest eigenvalue of `P A_G P` equals
`λ₂(G)` and the multiplicity of `λ₂(G)` in `A_G` (excluding `λ₁(G)` if `λ₁(G) = λ₂(G)`) equals
the multiplicity of `λ₂(G)` in `P A_G P`. -/
theorem isSphericallyRepresentable_iff_spectral {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hcard : Fintype.card V = d + 2) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSphericallyRepresentable G d ↔
      maxEigenvalue (isHermitian_projectedAdjMatrix G) (by omega) =
          secondEigenvalue G (by omega) ∧
        secondEigenvalueMultExclFirst G (by omega) =
          eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G)
            (secondEigenvalue G (by omega)) := by
  have hV : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin (Fintype.card V - 1)) := ⟨⟨0, by omega⟩⟩
  have hBcard : 1 ≤ Fintype.card (Fin (Fintype.card V - 1)) := by
    rw [Fintype.card_fin]; omega
  constructor
  · intro hsph
    obtain ⟨hpos, h1, hker⟩ := (isSphericallyRepresentable_iff_cond1Bar_ker hcard G).mp hsph
    have hmax_le := (cond1Bar_spectralMatrixBBar_iff_maxEigenvalue_le G hV).mp h1
    obtain ⟨v₂, hv₂_ne, hv₂_mem, hv₂_eig⟩ :=
      exists_eigenvector_secondEigenvalue_mem_onesOrth G hV h1
    obtain ⟨c, hc⟩ := exists_onesOrthIsoMatrix_mulVec_of_mem hv₂_mem
    have hc_ne : c ≠ 0 := fun h0 ↦ hv₂_ne (by rw [← hc, h0, Matrix.mulVec_zero])
    have hc_pos : 0 < c ⬝ᵥ c := by
      simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff).mpr hc_ne
    have hBsym : (projectedAdjReduced G).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (isHermitian_projectedAdjReduced G)
    have hc_quad : c ⬝ᵥ (projectedAdjReduced G *ᵥ c) = secondEigenvalue G hV * (c ⬝ᵥ c) := by
      have hUU : (onesOrthIsoMatrix V *ᵥ c) ⬝ᵥ (onesOrthIsoMatrix V *ᵥ c) = c ⬝ᵥ c := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          onesOrthIsoMatrix_transpose_mul_self, one_mulVec]
      calc c ⬝ᵥ (projectedAdjReduced G *ᵥ c)
          = (onesOrthIsoMatrix V *ᵥ c) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (onesOrthIsoMatrix V *ᵥ c)) := by
              rw [projectedAdjReduced_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
                dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
                Matrix.mulVec_mulVec, dotProduct_comm]
        _ = v₂ ⬝ᵥ (G.adjMatrix ℝ *ᵥ v₂) := by rw [hc]
        _ = secondEigenvalue G hV * (v₂ ⬝ᵥ v₂) := by
              rw [hv₂_eig, dotProduct_smul, smul_eq_mul]
        _ = secondEigenvalue G hV * (c ⬝ᵥ c) := by rw [← hc, hUU]
    have hray := hBsym.dotProduct_mulVec_le_maxEigenvalue_mul c
    rw [hc_quad, hBsym.maxEigenvalue_eq_eigenvalues₀_zero,
      ← maxEigenvalue_def (isHermitian_projectedAdjReduced G) hBcard] at hray
    have hmax_red : maxEigenvalue (isHermitian_projectedAdjReduced G) hBcard =
        secondEigenvalue G hV := le_antisymm hmax_le (by nlinarith)
    have hmax_full : maxEigenvalue (isHermitian_projectedAdjMatrix G) (by omega) =
        secondEigenvalue G hV := by
      rw [maxEigenvalue_projectedAdjMatrix_eq G hV, hmax_red, max_eq_right hpos.le]
    have hsub_eq :
        LinearMap.ker (spectralMatrixBBar G hV).mulVecLin ⊓ onesOrthSubmodule V =
          LinearMap.ker
            (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
            onesOrthSubmodule V := by
      refine le_antisymm (ker_spectralMatrixBBar_inter_onesOrth_le_projected G hV) ?_
      intro w hw
      rw [Submodule.mem_inf, LinearMap.mem_ker] at hw ⊢
      have hw_dot : w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) = 0 := by
        calc w ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w)
            = (onesOrthProjMatrix V *ᵥ w) ⬝ᵥ (spectralMatrixBBar G hV *ᵥ w) := by
                rw [onesOrthProjMatrix_mulVec_of_mem_onesOrthSubmodule hw.2]
          _ = w ⬝ᵥ (onesOrthProjMatrix V *ᵥ (spectralMatrixBBar G hV *ᵥ w)) := by
                conv_lhs =>
                  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
                    onesOrthProjMatrix_transpose, dotProduct_comm]
          _ = w ⬝ᵥ ((onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ
                w) := by rw [projectedBBar_eq_mulVec_of_mem_onesOrth G hV hw.2]
          _ = 0 := by
                have hPmul : (onesOrthProjMatrix V * spectralMatrixBBar G hV *
                    onesOrthProjMatrix V) *ᵥ w = 0 := hw.1
                rw [hPmul, dotProduct_zero]
      exact ⟨hker w hw.2 hw_dot, hw.2⟩
    have hmult : secondEigenvalueMultExclFirst G hV =
        eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G) (secondEigenvalue G hV) := by
      rw [eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'), zero_add,
        ← finrank_projectedNull_eq_eigenvalueMultiplicity G hV, ← hsub_eq,
        ker_spectralMatrixBBar_inter_onesOrth_finrank G hV h1]
    exact ⟨hmax_full, hmult⟩
  · rintro ⟨hmax, hmult⟩
    rw [maxEigenvalue_projectedAdjMatrix_eq G hV] at hmax
    have hnonneg : 0 ≤ secondEigenvalue G hV := hmax ▸ le_max_left _ _
    have hmax_le : maxEigenvalue (isHermitian_projectedAdjReduced G) hBcard ≤
        secondEigenvalue G hV := hmax ▸ le_max_right _ _
    have h1 : Cond1Bar (spectralMatrixBBar G hV) :=
      (cond1Bar_spectralMatrixBBar_iff_maxEigenvalue_le G hV).mpr hmax_le
    have hmult_eq :
        Module.finrank ℝ
            ↥(LinearMap.ker (spectralMatrixBBar G hV).mulVecLin ⊓ onesOrthSubmodule V) =
          (if secondEigenvalue G hV = 0 then 1 else 0) +
            Module.finrank ℝ
              ↥(LinearMap.ker
                (onesOrthProjMatrix V * spectralMatrixBBar G hV *
                  onesOrthProjMatrix V).mulVecLin ⊓ onesOrthSubmodule V) := by
      rw [ker_spectralMatrixBBar_inter_onesOrth_finrank G hV h1, hmult,
        eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
        finrank_projectedNull_eq_eigenvalueMultiplicity G hV]
    have hfin_le :=
      Submodule.finrank_mono (ker_spectralMatrixBBar_inter_onesOrth_le_projected G hV)
    have hne0 : secondEigenvalue G hV ≠ 0 := by
      intro h0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hmult_eq
      omega
    have hpos : 0 < secondEigenvalue G hV := lt_of_le_of_ne hnonneg (Ne.symm hne0)
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne0), zero_add] at hmult_eq
    have hsub_eq :
        LinearMap.ker (spectralMatrixBBar G hV).mulVecLin ⊓ onesOrthSubmodule V =
          LinearMap.ker
            (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
            onesOrthSubmodule V :=
      Submodule.eq_of_le_of_finrank_eq
        (ker_spectralMatrixBBar_inter_onesOrth_le_projected G hV) hmult_eq
    refine (isSphericallyRepresentable_iff_cond1Bar_ker hcard G).mpr ⟨hpos, h1, fun w hw hw0 ↦ ?_⟩
    have hmemP : w ∈ LinearMap.ker
        (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
        onesOrthSubmodule V :=
      ⟨LinearMap.mem_ker.mpr (projectedBBar_mulVec_eq_zero_of_cond1Bar_dot_zero G hV h1 hw hw0),
        hw⟩
    exact LinearMap.mem_ker.mp (hsub_eq ▸ hmemP).1

end MainTheorem

/-! ### Section 2: Lowest Representable Dimension (Proposition 1.2) -/

section LowestDimension

private lemma lift_eucl_dist {n d : ℕ} (hnd : n ≤ d)
    (x y : EuclideanSpace ℝ (Fin n)) :
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ if h : i.1 < n then z ⟨i.1, h⟩ else 0)
    dist (f x) (f y) = dist x y := by
  intro f
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  let s : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb hnd)
  have hmem : ∀ i : Fin d, i ∈ s ↔ i.1 < n := fun i ↦ by
    simp only [s, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩
  have hsum_eq : ∑ i : Fin d, (f x - f y) i ^ 2 = ∑ i ∈ s, (f x - f y) i ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_).symm
    have hnot : ¬ i.1 < n := fun hlt ↦ hi ((hmem i).mpr hlt)
    simp [f, hnot]
  rw [hsum_eq, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (Fin.castLEEmb hnd j).1 < n := j.2
  simp [f]

private lemma isRepresentableWithRatio_mono {V : Type*} (G : SimpleGraph V) {n d : ℕ}
    (hnd : n ≤ d) {k : ℝ} (hrep : IsRepresentableWithRatio G n k) :
    IsRepresentableWithRatio G d k := by
  rcases (isRepresentableWithRatio_def G n k).mp hrep with ⟨hk, S, hS, hr, ⟨iso⟩⟩
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ if h : i.1 < n then z ⟨i.1, h⟩ else 0)
  have hf_dist : ∀ x y, dist (f x) (f y) = dist x y := fun x y ↦ lift_eucl_dist hnd x y
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    rw [← dist_eq_zero, ← hf_dist x y, hxy, _root_.dist_self]
  let S' : Set (EuclideanSpace ℝ (Fin d)) := f '' S
  have hD : S'.distances = S.distances := by
    ext r
    simp only [S', Set.mem_distances_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, rfl⟩
      exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg f h), (hf_dist x y).symm⟩
    · rintro ⟨x, hx, y, hy, hne, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, fun h ↦ hne (hf_inj h), hf_dist x y⟩
  have hS' : S'.IsTwoDistanceSet := by
    rw [isTwoDistanceSet_iff_ncard_distances_eq_two, hD,
      ← isTwoDistanceSet_iff_ncard_distances_eq_two]
    exact hS
  have hdist_pair := distances_eq_pair_longer_shorter hS
  have hdist_eq := shorterDistance_and_longerDistance_eq_of_distances_eq hS' hdist_pair.2.1
    (hD.trans hdist_pair.2.2)
  have hratio' : distanceRatio hS' = k := by
    rw [distanceRatio_def, hdist_eq.2, hdist_eq.1, ← distanceRatio_def, hr]
  let eqv : S ≃ S' := Equiv.Set.image f S hf_inj
  have heqv_adj : ∀ x y : S, (associatedGraph hS').Adj (eqv x) (eqv y) ↔
      (associatedGraph hS).Adj x y := fun x y ↦ by
    rw [associatedGraph_adj, associatedGraph_adj, hdist_eq.2]
    change dist (f x.1) (f y.1) = longerDistance hS ↔ dist x.1 y.1 = longerDistance hS
    rw [hf_dist]
  exact (isRepresentableWithRatio_def G d k).mpr
    ⟨hk, S', hS', hratio',
      ⟨iso.trans { toEquiv := eqv, map_rel_iff' := fun {x y} ↦ heqv_adj x y }⟩⟩

private lemma dist_inv_shorter_iso_eq {V : Type*} [DecidableEq V] {d : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set (EuclideanSpace ℝ (Fin d))} {hS : S.IsTwoDistanceSet} {k : ℝ}
    (hr : distanceRatio hS = k) (iso : G ≃g associatedGraph hS) (u v : V) :
    dist ((shorterDistance hS)⁻¹ • (iso u : EuclideanSpace ℝ (Fin d)))
        ((shorterDistance hS)⁻¹ • (iso v : EuclideanSpace ℝ (Fin d))) =
      if u = v then 0 else if G.Adj u v then k else 1 := by
  have hs_pos : 0 < shorterDistance hS := shorterDistance_pos hS
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
    ← dist_eq_norm]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : iso u ≠ iso v := fun h ↦ huv (iso.injective h)
    by_cases hadj : G.Adj u v
    · have hadj' : (associatedGraph hS).Adj (iso u) (iso v) := iso.map_rel_iff.mpr hadj
      rw [associatedGraph_adj] at hadj'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hadj', ← hr, distanceRatio_def]
      field_simp [hs_pos.ne']
    · have hnadj' : ¬ (associatedGraph hS).Adj (iso u) (iso v) :=
        fun h ↦ hadj (iso.map_rel_iff.mp h)
      have hdist := dist_eq_shorterDistance_of_not_adj hS hne hnadj'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hadj), hdist]
      field_simp [hs_pos.ne']

private lemma isSphericallyRepresentable_of_isRepresentableWithRatio_of_sph
    {V : Type*} {d n : ℕ} {G : SimpleGraph V} {k : ℝ}
    (hsph : IsSphericallyRepresentableWithRatio G d k)
    (hrep : IsRepresentableWithRatio G n k) :
    IsSphericallyRepresentable G n := by
  classical
  rcases (isSphericallyRepresentableWithRatio_def G d k).mp hsph with
    ⟨_, S₁, hS₁, hsph₁, hr₁, ⟨iso₁⟩⟩
  rcases (isRepresentableWithRatio_def G n k).mp hrep with ⟨_, S₂, hS₂, hr₂, ⟨iso₂⟩⟩
  let α₁ : ℝ := (shorterDistance hS₁)⁻¹
  let α₂ : ℝ := (shorterDistance hS₂)⁻¹
  have hα₁_ne : α₁ ≠ 0 := inv_ne_zero (shorterDistance_pos hS₁).ne'
  have hα₂_ne : α₂ ≠ 0 := inv_ne_zero (shorterDistance_pos hS₂).ne'
  let S₁' : Set (EuclideanSpace ℝ (Fin d)) := (α₁ • ·) '' S₁
  let S₂' : Set (EuclideanSpace ℝ (Fin n)) := (α₂ • ·) '' S₂
  have hS₁'_sph : S₁'.IsSpherical := isSpherical_image_smul hsph₁
  let f₁ : V ≃ S₁' :=
    iso₁.toEquiv.trans (Equiv.Set.image (α₁ • ·) S₁ (smul_right_injective _ hα₁_ne))
  let f₂ : V ≃ S₂' :=
    iso₂.toEquiv.trans (Equiv.Set.image (α₂ • ·) S₂ (smul_right_injective _ hα₂_ne))
  let e : S₁' ≃ S₂' := f₁.symm.trans f₂
  have hcongr : S₁'.AreCongruent S₂' := by
    rw [Set.areCongruent_def]
    refine ⟨e, fun x y ↦ ?_⟩
    let u : V := f₁.symm x
    let v : V := f₁.symm y
    have hx : (x : EuclideanSpace ℝ (Fin d)) = α₁ • (iso₁ u : EuclideanSpace ℝ (Fin d)) :=
      (congrArg Subtype.val (f₁.apply_symm_apply x)).symm
    have hy : (y : EuclideanSpace ℝ (Fin d)) = α₁ • (iso₁ v : EuclideanSpace ℝ (Fin d)) :=
      (congrArg Subtype.val (f₁.apply_symm_apply y)).symm
    have hex : (e x : EuclideanSpace ℝ (Fin n)) = α₂ • (iso₂ u : EuclideanSpace ℝ (Fin n)) := rfl
    have hey : (e y : EuclideanSpace ℝ (Fin n)) = α₂ • (iso₂ v : EuclideanSpace ℝ (Fin n)) := rfl
    dsimp only
    rw [edist_dist, edist_dist, hx, hy, hex, hey,
      dist_inv_shorter_iso_eq hr₁ iso₁ u v, dist_inv_shorter_iso_eq hr₂ iso₂ u v]
  have hS₂'_sph : S₂'.IsSpherical := areCongruent_isSpherical hcongr hS₁'_sph
  have hs₂_ne : shorterDistance hS₂ ≠ 0 := (shorterDistance_pos hS₂).ne'
  have hS₂_back : S₂ = (shorterDistance hS₂ • ·) '' S₂' := by
    ext z
    simp only [S₂', Set.mem_image]
    constructor
    · intro hz
      exact ⟨α₂ • z, ⟨z, hz, rfl⟩, by rw [smul_smul, mul_inv_cancel₀ hs₂_ne, one_smul]⟩
    · rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
      rwa [smul_smul, mul_inv_cancel₀ hs₂_ne, one_smul]
  exact (isSphericallyRepresentable_def G n).mpr
    ⟨S₂, hS₂, hS₂_back ▸ isSpherical_image_smul hS₂'_sph, ⟨iso₂⟩⟩

private lemma pinnedNullspaceSubmodule_eq_projectedNull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    let k : ℝ := Real.sqrt (1 / secondEigenvalue G hV + 1)
    0 < secondEigenvalue G hV →
      pinnedNullspaceSubmodule G k =
        LinearMap.ker
          (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V).mulVecLin ⊓
          onesOrthSubmodule V := by
  intro k hpos
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hk_sq : k ^ 2 - 1 = 1 / secondEigenvalue G hV := by
    have h := Real.sq_sqrt (show 0 ≤ 1 / secondEigenvalue G hV + 1 by positivity)
    linarith
  have hk_ne : k ^ 2 - 1 ≠ 0 := by rw [hk_sq]; exact one_div_ne_zero hpos.ne'
  have hB_mul : ∀ w ∈ onesOrthSubmodule V,
      distMatrixB G k *ᵥ w = (k ^ 2 - 1) • (spectralMatrixBBar G hV *ᵥ w) := fun w hw ↦ by
    rw [distMatrixB_eq, hk_sq, sub_mulVec, sub_mulVec, one_mulVec,
      allOnesMatrix_mulVec_of_mem_onesOrthSubmodule hw, sub_zero, smul_mulVec,
      spectralMatrixBBar_def, sub_mulVec, smul_mulVec, one_mulVec, smul_sub, smul_smul,
      one_div_mul_cancel hpos.ne', one_smul]
  ext w
  rw [mem_pinnedNullspaceSubmodule_iff, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨hw, γ, hγ⟩
    refine ⟨?_, hw⟩
    change (onesOrthProjMatrix V * spectralMatrixBBar G hV * onesOrthProjMatrix V) *ᵥ w = 0
    rw [projectedBBar_eq_mulVec_of_mem_onesOrth G hV hw]
    have hmul : spectralMatrixBBar G hV *ᵥ w = (γ / (k ^ 2 - 1)) • onesVec V := by
      have hsc := congrArg ((k ^ 2 - 1)⁻¹ • ·) (hB_mul w hw).symm
      rw [hγ, smul_smul, smul_smul, inv_mul_cancel₀ hk_ne, one_smul] at hsc
      simpa [div_eq_mul_inv, mul_comm] using hsc
    rw [hmul, Matrix.mulVec_smul, onesOrthProjMatrix_mulVec_onesVec, smul_zero]
  · rintro ⟨hker, hw⟩
    refine ⟨hw, ?_⟩
    change (onesOrthProjMatrix V * spectralMatrixBBar G hV *
      onesOrthProjMatrix V) *ᵥ w = 0 at hker
    rw [projectedBBar_eq_mulVec_of_mem_onesOrth G hV hw, onesOrthProjMatrix_def, sub_mulVec,
      one_mulVec, smul_mulVec, allOnesMatrix_mulVec, sub_eq_zero] at hker
    let s : ℝ := ∑ v : V, (spectralMatrixBBar G hV *ᵥ w) v
    refine ⟨(k ^ 2 - 1) * (1 / (Fintype.card V : ℝ)) * s, ?_⟩
    conv_lhs => rw [hB_mul w hw, hker]
    simp only [s, smul_smul, mul_assoc]

/-- Lower-dimensional representability criterion: if a graph `G` on `d + 2` vertices is
spherically representable in `ℝ^d`, then for any `1 ≤ n ≤ d`, `G` is spherically representable
(equivalently, Euclidean representable) in `ℝ^n` if and only if
`secondEigenvalueMultExclFirst G (by omega) ≥ d + 1 - n`. -/
theorem isSphericallyRepresentable_dim_iff_of_isSphericallyRepresentable
    {V : Type*} [Fintype V] [DecidableEq V] {d n : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d)
    (hcard : Fintype.card V = d + 2) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hsph : IsSphericallyRepresentable G d) :
    (IsSphericallyRepresentable G n ↔
        d + 1 - n ≤ secondEigenvalueMultExclFirst G (by omega)) ∧
      (IsRepresentable G n ↔ d + 1 - n ≤ secondEigenvalueMultExclFirst G (by omega)) := by
  have hV : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  obtain ⟨k₀, hsph_k₀⟩ := (exists_isSphericallyRepresentableWithRatio_iff G d).mpr hsph
  obtain ⟨hpos, hk₀_eq, _⟩ :=
    distanceRatio_eq_of_isSphericallyRepresentableWithRatio hcard G hsph_k₀
  let k : ℝ := Real.sqrt (1 / secondEigenvalue G hV + 1)
  have hsph_k : IsSphericallyRepresentableWithRatio G d k := by
    rw [hk₀_eq] at hsph_k₀; exact hsph_k₀
  have hrep_k : IsRepresentableWithRatio G d k := hsph_k.isRepresentableWithRatio
  have hncmp : ¬ G.IsCompleteMultipartite := fun hcmp ↦
    (einhorn_schoenberg hcard G).1 hcmp k hrep_k
  have huniq := (einhorn_schoenberg hcard G).2 hncmp
  have hrep_n_iff : IsRepresentable G n ↔ IsRepresentableWithRatio G n k := by
    rw [isRepresentable_def]
    constructor
    · rintro ⟨k', hk'⟩
      exact (huniq.unique (isRepresentableWithRatio_mono G hnd hk') hrep_k) ▸ hk'
    · intro hk'; exact ⟨k, hk'⟩
  have hpin_d := (isRepresentableWithRatio_iff_pinnedMatrixB' G v₀ (by omega) k).mp hrep_k
  have hrep_rank : IsRepresentable G n ↔ (pinnedMatrixB' G v₀ k).rank ≤ n := by
    rw [hrep_n_iff, isRepresentableWithRatio_iff_pinnedMatrixB' G v₀ (by omega) k]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hpin_d.1, hpin_d.2.1, h⟩⟩
  have hspec := (isSphericallyRepresentable_iff_spectral hcard G).mp hsph
  have hnull_dim : Module.finrank ℝ (pinnedNullspaceSubmodule G k) =
      secondEigenvalueMultExclFirst G hV := by
    rw [pinnedNullspaceSubmodule_eq_projectedNull G hV hpos,
      finrank_projectedNull_eq_eigenvalueMultiplicity G hV, hspec.2,
      eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'), zero_add]
  have hrank_eq : (pinnedMatrixB' G v₀ k).rank =
      (d + 1) - secondEigenvalueMultExclFirst G hV := by
    rw [rank_pinnedMatrixB'_eq, hcard, hnull_dim]
    omega
  have hrep_iff : IsRepresentable G n ↔ d + 1 - n ≤ secondEigenvalueMultExclFirst G hV := by
    rw [hrep_rank, hrank_eq]
    omega
  have hsph_iff_rep : IsSphericallyRepresentable G n ↔ IsRepresentable G n :=
    ⟨IsSphericallyRepresentable.isRepresentable, fun hrep ↦
      isSphericallyRepresentable_of_isRepresentableWithRatio_of_sph hsph_k (hrep_n_iff.mp hrep)⟩
  exact ⟨hsph_iff_rep.trans hrep_iff, hrep_iff⟩

end LowestDimension

/-! ### Section 3: Cauchy Interlacing Cutoff and Regular Graphs (Theorem 6.1, Corollary 6.2) -/

section InterlacingAndRegular

private lemma card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  refine Finset.card_bij (fun j _ ↦ ⟨j.1, by
    have hj := (Finset.mem_filter.mp (by assumption)).2; exact hj⟩) (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ |>.trans (Finset.card_fin k)
  · intro _ _ _ _ hab; exact Fin.ext (congrArg (Fin.val (n := k)) hab)
  · intro j _
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩

private lemma card_filter_one_le_le {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 ≤ k).card = k := by
  refine Finset.card_bij (fun j _ ↦ ⟨j.1 - 1, by
    have hj := (Finset.mem_filter.mp (by assumption)).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_fin k)
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    have hsub := congrArg Fin.val hab
    ext; dsimp at hsub; omega
  · intro j _
    exact ⟨⟨j.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      by ext; simp⟩

private lemma sum_adjEigenvalues_lt_of_pos_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V)
    (hpos : 0 < secondEigenvalue G hV) :
    G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ < secondEigenvalue G hV := by
  have hle : G.adjEigenvalues ⟨Fintype.card V - 1, by omega⟩ ≤ secondEigenvalue G hV := by
    rw [secondEigenvalue_def]
    exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hge : ∀ i : Fin (Fintype.card V), secondEigenvalue G hV ≤ G.adjEigenvalues i := fun i ↦ by
    rw [← heq]
    exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega))
  have hsum : (Fintype.card V : ℝ) * secondEigenvalue G hV ≤
      ∑ i : Fin (Fintype.card V), G.adjEigenvalues i := by
    calc (Fintype.card V : ℝ) * secondEigenvalue G hV
        = ∑ _ : Fin (Fintype.card V), secondEigenvalue G hV := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (Fintype.card V), G.adjEigenvalues i :=
            Finset.sum_le_sum fun i _ ↦ hge i
  rw [G.sum_adjEigenvalues_eq_zero] at hsum
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

private lemma secondEigenvalueMultExclFirst_eq_of_cutoff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (hk₂ : k + 1 < Fintype.card V)
    (h_eq : ∀ j : Fin (Fintype.card V), 1 ≤ j.1 → j.1 ≤ k →
      G.adjEigenvalues j = secondEigenvalue G hV)
    (h_lt : G.adjEigenvalues ⟨k + 1, hk₂⟩ < secondEigenvalue G hV) :
    secondEigenvalueMultExclFirst G hV = k := by
  rw [secondEigenvalueMultExclFirst_def]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      i.1 ≠ 0 ∧ G.adjEigenvalues i = secondEigenvalue G hV) =
      Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 ≤ i.1 ∧ i.1 ≤ k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi0, hi_eq⟩
      refine ⟨by omega, ?_⟩
      by_contra hgt
      have hle := G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega) :
        (⟨k + 1, hk₂⟩ : Fin (Fintype.card V)) ≤ i)
      linarith
    · rintro ⟨hi1, hik⟩
      exact ⟨by omega, h_eq i hi1 hik⟩
  rw [hfilt, card_filter_one_le_le (by omega)]

/-- Reduced-spectrum Cauchy interlacing cutoff characterization: a graph `G` on `d + 2` vertices is
spherically representable in `ℝ^d` if and only if `0 < λ₂(G)`, the largest eigenvalue `μ₀` of the
`(d + 1) × (d + 1)` reduced matrix `projectedAdjReduced G` equals `λ₂(G)`, and at the cutoff index
`k` (`1 ≤ k`, `k + 1 < |V|`) where `λ₁ ≥ λ₂ = ... = λ_{k+1} > λ_{k+2}` (0-indexed: `j = 1..k`
equal `λ₂` and `j = k + 1` is `< λ₂`), we have `μ_k < λ₂(G)`. -/
theorem isSphericallyRepresentable_iff_interlacing_cutoff
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hcard : Fintype.card V = d + 2)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsSphericallyRepresentable G d ↔
      0 < secondEigenvalue G (by omega) ∧
        (isHermitian_projectedAdjReduced G).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ =
          secondEigenvalue G (by omega) ∧
        ∃ k : ℕ, 1 ≤ k ∧ ∃ hk₂ : k + 1 < Fintype.card V,
          (∀ j : Fin (Fintype.card V), 1 ≤ j.1 → j.1 ≤ k →
            G.adjEigenvalues j = secondEigenvalue G (by omega)) ∧
          G.adjEigenvalues ⟨k + 1, hk₂⟩ < secondEigenvalue G (by omega) ∧
          (isHermitian_projectedAdjReduced G).eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ <
            secondEigenvalue G (by omega) := by
  have hV : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let hB := isHermitian_projectedAdjReduced G
  have hBcard : 1 ≤ Fintype.card (Fin (Fintype.card V - 1)) := by rw [Fintype.card_fin]; omega
  constructor
  · intro hsph
    obtain ⟨hpos, _, _⟩ := (isSphericallyRepresentable_iff_cond1Bar_ker hcard G).mp hsph
    obtain ⟨hmax, hmult⟩ := (isSphericallyRepresentable_iff_spectral hcard G).mp hsph
    have hmu0 : hB.eigenvalues₀ ⟨0, hBcard⟩ = secondEigenvalue G hV := by
      rw [maxEigenvalue_projectedAdjMatrix_eq G hV] at hmax
      have hle_max : maxEigenvalue hB hBcard ≤ secondEigenvalue G hV := hmax ▸ le_max_right _ _
      have hge_lam : secondEigenvalue G hV ≤ maxEigenvalue hB hBcard := by
        have hinter := (projectedAdjReduced_eigenvalues₀_interlaces G ⟨0, by omega⟩).1
        rw [← secondEigenvalue_def G hV] at hinter
        exact hinter.trans (le_of_eq (by rw [maxEigenvalue_def]; rfl))
      exact (maxEigenvalue_def hB hBcard).symm.trans (le_antisymm hle_max hge_lam)
    let S := Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      j.1 ≠ 0 ∧ G.adjEigenvalues j = secondEigenvalue G hV
    let k : ℕ := secondEigenvalueMultExclFirst G hV
    have hk_eq : k = S.card := secondEigenvalueMultExclFirst_def G hV
    have hk₁ : 1 ≤ k := hk_eq ▸ Finset.card_pos.mpr ⟨⟨1, hV⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, (secondEigenvalue_def G hV).symm⟩⟩
    have hlast_lt := sum_adjEigenvalues_lt_of_pos_le G hV hpos
    have hS_sub : S ⊆ Finset.univ.filter fun j : Fin (Fintype.card V) ↦
        1 ≤ j.1 ∧ j.1 ≤ Fintype.card V - 2 := fun j hj ↦ by
      have hj' := Finset.mem_filter.mp hj
      have hj_lt := j.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
      by_contra hge
      have : j = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this] at hj'; linarith [hj'.2.2]
    have hk₂ : k + 1 < Fintype.card V := by
      have := (Finset.card_le_card hS_sub).trans_eq (card_filter_one_le_le (by omega))
      omega
    have h_eq : ∀ j : Fin (Fintype.card V), 1 ≤ j.1 → j.1 ≤ k →
        G.adjEigenvalues j = secondEigenvalue G hV := by
      have hk_mem : (⟨k, by omega⟩ : Fin (Fintype.card V)) ∈ S := by
        by_contra hk_not
        have hS_sub2 : S ⊆ Finset.univ.filter fun j : Fin (Fintype.card V) ↦
            1 ≤ j.1 ∧ j.1 ≤ k - 1 := fun j hj ↦ by
          have hj' := Finset.mem_filter.mp hj
          have hj_lt := j.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩
          by_contra hge
          apply hk_not
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, le_antisymm ?_ ?_⟩
          · rw [secondEigenvalue_def]; exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hk₁)
          · rw [← hj'.2.2]; exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega))
        have hle' := (Finset.card_le_card hS_sub2).trans_eq (card_filter_one_le_le (by omega))
        omega
      intro j hj1 hjk
      refine le_antisymm ?_ ?_
      · rw [secondEigenvalue_def]; exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hj1)
      · rw [← (Finset.mem_filter.mp hk_mem).2.2]
        exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hjk)
    have hk1_lt : G.adjEigenvalues ⟨k + 1, hk₂⟩ < secondEigenvalue G hV := by
      have hle : G.adjEigenvalues ⟨k + 1, hk₂⟩ ≤ secondEigenvalue G hV := by
        rw [secondEigenvalue_def]; exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr (by omega))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hsub_le : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
          1 ≤ j.1 ∧ j.1 ≤ k + 1) ⊆ S := fun j hj ↦ by
        have hj' := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, le_antisymm ?_ ?_⟩
        · rw [secondEigenvalue_def]; exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hj'.2.1)
        · rw [← heq]; exact G.adjEigenvalues_antitone (Fin.mk_le_mk.mpr hj'.2.2)
      have := (card_filter_one_le_le hk₂).symm.trans_le (Finset.card_le_card hsub_le)
      omega
    have hmu_lt : hB.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ <
        secondEigenvalue G hV := by
      have hle : hB.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ ≤
          secondEigenvalue G hV :=
        hmu0 ▸ hB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hmult_red : eigenvalueMultiplicity hB (secondEigenvalue G hV) = k := by
        have hmul_full : eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G)
            (secondEigenvalue G hV) = k := hmult.symm
        rw [eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'), zero_add] at hmul_full
        exact hmul_full
      have hsub_le :
          (Finset.univ.filter fun j : Fin (Fintype.card (Fin (Fintype.card V - 1))) ↦
            j.1 < k + 1) ⊆
            Finset.univ.filter fun j : Fin (Fintype.card (Fin (Fintype.card V - 1))) ↦
              hB.eigenvalues₀ j = secondEigenvalue G hV := fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _,
          le_antisymm (hmu0 ▸ hB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))) ?_⟩
        rw [← heq]; exact hB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      have hcard_ge := (card_filter_lt (by rw [Fintype.card_fin]; omega)).symm.trans_le
        (Finset.card_le_card hsub_le)
      rw [eigenvalueMultiplicity_def] at hmult_red
      omega
    exact ⟨hpos, hmu0, k, hk₁, hk₂, h_eq, hk1_lt, hmu_lt⟩
  · rintro ⟨hpos, hmu0, k, _, hk₂, h_eq, h_lam_lt, h_mu_lt⟩
    have hmax_red : maxEigenvalue hB hBcard = secondEigenvalue G hV := by
      rw [maxEigenvalue_def]; exact hmu0
    have hmax_full : maxEigenvalue (isHermitian_projectedAdjMatrix G) (by omega) =
        secondEigenvalue G hV := by
      rw [maxEigenvalue_projectedAdjMatrix_eq G hV, hmax_red, max_eq_right hpos.le]
    have hmult_excl : secondEigenvalueMultExclFirst G hV = k :=
      secondEigenvalueMultExclFirst_eq_of_cutoff G hV hk₂ h_eq h_lam_lt
    have hmult_red : eigenvalueMultiplicity hB (secondEigenvalue G hV) = k := by
      rw [eigenvalueMultiplicity_def]
      have hfilt : (Finset.univ.filter fun j : Fin (Fintype.card (Fin (Fintype.card V - 1))) ↦
          hB.eigenvalues₀ j = secondEigenvalue G hV) =
          Finset.univ.filter fun j : Fin (Fintype.card (Fin (Fintype.card V - 1))) ↦ j.1 < k := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj_eq
          by_contra hge
          have hle : hB.eigenvalues₀ j ≤ hB.eigenvalues₀ ⟨k, by rw [Fintype.card_fin]; omega⟩ :=
            hB.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
          linarith
        · intro hj_lt
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, hBcard⟩ := Fin.ext hj0; rwa [this]
          · have hj_fin : j.1 < Fintype.card V - 1 := by simpa [Fintype.card_fin] using j.2
            let j' : Fin (Fintype.card V - 1) := ⟨j.1, hj_fin⟩
            have hinter := projectedAdjReduced_eigenvalues₀_interlaces G j'
            have hj_cast : Fin.cast (Fintype.card_fin _).symm j' = j := by ext; rfl
            rw [hj_cast, h_eq ⟨j'.1, by omega⟩ (by dsimp [j']; omega) (by dsimp [j']; omega),
              h_eq ⟨j'.1 + 1, by omega⟩ (by dsimp [j']; omega) (by dsimp [j']; omega)] at hinter
            exact le_antisymm hinter.2 hinter.1
      rw [hfilt, card_filter_lt (by rw [Fintype.card_fin]; omega)]
    have hmult_full : secondEigenvalueMultExclFirst G hV =
        eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G) (secondEigenvalue G hV) := by
      rw [eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'), zero_add, hmult_red, hmult_excl]
    exact (isSphericallyRepresentable_iff_spectral hcard G).mpr ⟨hmax_full, hmult_full⟩

/-- Lowest representable dimension formula: for a spherical graph `G` on `d + 2` vertices with
cutoff index `k` (so `k + 1` in 1-based indexing satisfies `λ_{k+1} = λ₂ > λ_{k+2}`), the lowest
representable dimension is `|V| - (k + 1)`. -/
theorem lowestRepresentableDim_eq_of_interlacing_cutoff
    {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hcard : Fintype.card V = d + 2)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hsph : IsSphericallyRepresentable G d)
    {k : ℕ} (hk₂ : k + 1 < Fintype.card V)
    (h_eq : ∀ j : Fin (Fintype.card V), 1 ≤ j.1 → j.1 ≤ k →
      G.adjEigenvalues j = secondEigenvalue G (by omega))
    (h_lt : G.adjEigenvalues ⟨k + 1, hk₂⟩ < secondEigenvalue G (by omega)) :
    1 ≤ Fintype.card V - (k + 1) ∧
      ∀ {n : ℕ}, 1 ≤ n → n ≤ d →
        (IsSphericallyRepresentable G n ↔ Fintype.card V - (k + 1) ≤ n) := by
  have hV : 2 ≤ Fintype.card V := by omega
  have hmult : secondEigenvalueMultExclFirst G hV = k :=
    secondEigenvalueMultExclFirst_eq_of_cutoff G hV hk₂ h_eq h_lt
  refine ⟨by omega, fun {n} hn hnd ↦ ?_⟩
  have hdim := (isSphericallyRepresentable_dim_iff_of_isSphericallyRepresentable hn hnd hcard
    hsph).1
  rw [hdim, hmult]
  omega

/-- Every regular graph on `d + 2` vertices that is not complete multipartite is spherically
representable in `ℝ^d`. -/
theorem isSphericallyRepresentable_of_isRegular_of_not_isCompleteMultipartite
    {V : Type*} [Fintype V] {d : ℕ} (hcard : Fintype.card V = d + 2)
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hncmp : ¬ G.IsCompleteMultipartite) :
    IsSphericallyRepresentable G d := by
  classical
  have hV : 2 ≤ Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpos : 0 < secondEigenvalue G hV :=
    secondEigenvalue_pos_of_isRegular_of_not_isCompleteMultipartite hV hreg hncmp
  let hB := isHermitian_projectedAdjReduced G
  have hBcard : 1 ≤ Fintype.card (Fin (Fintype.card V - 1)) := by rw [Fintype.card_fin]; omega
  have hmu0 : maxEigenvalue hB hBcard = secondEigenvalue G hV := by
    rw [maxEigenvalue_def]
    have heig := projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨0, by omega⟩
    simpa [secondEigenvalue_def] using heig
  have hmax : maxEigenvalue (isHermitian_projectedAdjMatrix G) (by omega) =
      secondEigenvalue G hV := by
    rw [maxEigenvalue_projectedAdjMatrix_eq G hV, hmu0, max_eq_right hpos.le]
  have hmult_red : secondEigenvalueMultExclFirst G hV =
      eigenvalueMultiplicity hB (secondEigenvalue G hV) := by
    rw [secondEigenvalueMultExclFirst_def, eigenvalueMultiplicity_def]
    refine Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_fin _).symm ⟨i.1 - 1, by
      have hi := Finset.mem_filter.mp (by assumption)
      omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heig := projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨i.1 - 1, by omega⟩
      have hid : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (Fintype.card V)) = i := by
        ext; dsimp; omega
      rw [heig, hid]
      exact hi.2.2
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      have hsub := congrArg Fin.val hab
      simp only [Fin.val_cast] at hsub
      ext; omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hj_lt : j.1 < Fintype.card V - 1 := by simpa [Fintype.card_fin] using j.2
      refine ⟨⟨j.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩, ?_⟩
      · have heig := projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨j.1, hj_lt⟩
        have hcast : Fin.cast (Fintype.card_fin _).symm ⟨j.1, hj_lt⟩ = j := by ext; rfl
        rw [hcast] at heig
        simpa [← heig] using hj.2
      · ext; simp
  have hmult : secondEigenvalueMultExclFirst G hV =
      eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G) (secondEigenvalue G hV) := by
    rw [eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hpos.ne'), zero_add, hmult_red]
  exact (isSphericallyRepresentable_iff_spectral hcard G).mpr ⟨hmax, hmult⟩

end InterlacingAndRegular

/-! ### Section 4: Concrete Domain Witnesses (`C_5`, `2K_2 ⊔ K_1`, and `K_{2,2}`) -/

section ConcreteWitnesses

/-- Witness on `C_5` (`SimpleGraph.cycleGraph 5`): `C_5` is `2`-regular, not complete
multipartite, and hence spherically representable in `ℝ^3`, jointly inhabiting the spectral
characterization. -/
theorem cycleGraph_five_spherical_witness :
    (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 ∧
      ¬ (SimpleGraph.cycleGraph 5).IsCompleteMultipartite ∧
      IsSphericallyRepresentable (SimpleGraph.cycleGraph 5) 3 ∧
      maxEigenvalue (isHermitian_projectedAdjMatrix (SimpleGraph.cycleGraph 5)) (by simp) =
        secondEigenvalue (SimpleGraph.cycleGraph 5) (by simp) ∧
      secondEigenvalueMultExclFirst (SimpleGraph.cycleGraph 5) (by simp) =
        eigenvalueMultiplicity (isHermitian_projectedAdjMatrix (SimpleGraph.cycleGraph 5))
          (secondEigenvalue (SimpleGraph.cycleGraph 5) (by simp)) := by
  have hreg : (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have hncmp : ¬ (SimpleGraph.cycleGraph 5).IsCompleteMultipartite := by
    rw [SimpleGraph.not_isCompleteMultipartite_iff_exists_isPathGraph3Compl]
    exact ⟨3, 0, 1, ⟨by decide, by decide, by decide⟩⟩
  have hcard : Fintype.card (Fin 5) = 3 + 2 := by simp
  have hsph : IsSphericallyRepresentable (SimpleGraph.cycleGraph 5) 3 :=
    isSphericallyRepresentable_of_isRegular_of_not_isCompleteMultipartite hcard hreg hncmp
  obtain ⟨hmax, hmult⟩ :=
    (isSphericallyRepresentable_iff_spectral hcard (SimpleGraph.cycleGraph 5)).mp hsph
  exact ⟨hreg, hncmp, hsph, hmax, hmult⟩

/-- The graph `2 K_2 ⊔ K_1` on `Fin 5` with edges `{0, 1}` and `{2, 3}` and isolated vertex `4`,
realized by the square pyramid on the unit sphere in `ℝ^3`. -/
def squarePyramidGraph : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

theorem squarePyramidGraph_def :
    squarePyramidGraph =
      { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := by rfl

@[simp]
theorem squarePyramidGraph_adj (i j : Fin 5) :
    squarePyramidGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by rfl

instance instDecidableRelSquarePyramidGraphAdj : DecidableRel squarePyramidGraph.Adj :=
  fun i j ↦ decidable_of_iff
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
    (squarePyramidGraph_adj i j).symm

/-- Five points in `ℝ^3` on the unit sphere forming a square pyramid (`2 K_2 ⊔ K_1`). -/
noncomputable def squarePyramidPoints : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0],
    WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, -1, 0], WithLp.toLp 2 ![0, 0, 1]]

theorem squarePyramidPoints_def :
    squarePyramidPoints =
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![-1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, -1, 0], WithLp.toLp 2 ![0, 0, 1]] := by rfl

private lemma squarePyramidPoints_dist_sq (i j : Fin 5) :
    dist (squarePyramidPoints i) (squarePyramidPoints j) ^ 2 =
      if i = j then 0 else if squarePyramidGraph.Adj i j then 4 else 2 := by
  fin_cases i <;> fin_cases j <;>
    simp [squarePyramidPoints_def, squarePyramidGraph_adj, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] <;> norm_num

/-- Witness on the non-regular square pyramid graph `2 K_2 ⊔ K_1` on `5` vertices: non-regular
(`deg 0 = 1 ≠ 0 = deg 4`), realized by five points on the unit sphere in `ℝ^3`, and jointly
satisfying the spectral characterization. -/
theorem squarePyramidGraph_nonregular_spherical_witness :
    (¬ ∃ r : ℕ, squarePyramidGraph.IsRegularOfDegree r) ∧
      IsSphericallyRepresentable squarePyramidGraph 3 ∧
      maxEigenvalue (isHermitian_projectedAdjMatrix squarePyramidGraph) (by simp) =
        secondEigenvalue squarePyramidGraph (by simp) ∧
      secondEigenvalueMultExclFirst squarePyramidGraph (by simp) =
        eigenvalueMultiplicity (isHermitian_projectedAdjMatrix squarePyramidGraph)
          (secondEigenvalue squarePyramidGraph (by simp)) := by
  have hnreg : ¬ ∃ r : ℕ, squarePyramidGraph.IsRegularOfDegree r := by
    rintro ⟨r, hr⟩
    have h0 : squarePyramidGraph.degree 0 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; decide
    have h4 : squarePyramidGraph.degree 4 = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; decide
    have hdeg : squarePyramidGraph.degree 0 = squarePyramidGraph.degree 4 := by
      rw [hr 0, hr 4]
    omega
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Set.range squarePyramidPoints
  have hinj : Function.Injective squarePyramidPoints := fun i j hij ↦ by
    by_contra hne
    have hsq := squarePyramidPoints_dist_sq i j
    rw [hij, _root_.dist_self, zero_pow two_ne_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hsq
    split_ifs at hsq <;> norm_num at hsq
  have hS : S.IsTwoDistanceSet := by
    rw [Set.isTwoDistanceSet_def]
    refine ⟨2, 4, by norm_num, by norm_num, ?_,
      ⟨squarePyramidPoints 0, ⟨0, rfl⟩, squarePyramidPoints 2, ⟨2, rfl⟩, ?_⟩,
      ⟨squarePyramidPoints 0, ⟨0, rfl⟩, squarePyramidPoints 1, ⟨1, rfl⟩, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hne : i ≠ j := fun h ↦ hij (congrArg squarePyramidPoints h)
      have hsq := squarePyramidPoints_dist_sq i j
      rw [dist_eq_norm, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hsq
      split_ifs at hsq <;> [right; left] <;> exact hsq
    · rw [← dist_eq_norm, squarePyramidPoints_dist_sq 0 2]; simp [squarePyramidGraph_adj]
    · rw [← dist_eq_norm, squarePyramidPoints_dist_sq 0 1]; simp [squarePyramidGraph_adj]
  have hsph_set : S.IsSpherical := by
    refine (isSpherical_iff_subset_sphere_pos hS).mpr ⟨0, 1, zero_lt_one, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 : ‖squarePyramidPoints i‖ ^ 2 = 1 := by
      fin_cases i <;> simp [squarePyramidPoints_def, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
    nlinarith [norm_nonneg (squarePyramidPoints i)]
  have hD : S.distances = {2, Real.sqrt 2} := by
    ext r
    simp only [S, Set.mem_distances_iff, Set.mem_range, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hne, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg squarePyramidPoints h)
      have hsq := squarePyramidPoints_dist_sq i j
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)] at hsq
      split_ifs at hsq
      · left; exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by linarith)
      · right; exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp
          (by rw [hsq, Real.sq_sqrt (by norm_num)])
    · rintro (rfl | rfl)
      · refine ⟨squarePyramidPoints 0, ⟨0, rfl⟩, squarePyramidPoints 1, ⟨1, rfl⟩,
          fun h ↦ by have := hinj h; contradiction, ?_⟩
        have hsq := squarePyramidPoints_dist_sq 0 1
        simp only [squarePyramidGraph_adj] at hsq
        exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by rw [hsq]; norm_num)
      · refine ⟨squarePyramidPoints 0, ⟨0, rfl⟩, squarePyramidPoints 2, ⟨2, rfl⟩,
          fun h ↦ by have := hinj h; contradiction, ?_⟩
        have hsq := squarePyramidPoints_dist_sq 0 2
        simp only [squarePyramidGraph_adj] at hsq
        exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp
          (by rw [Real.sq_sqrt (by norm_num), hsq]; norm_num)
  have hlt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hl := (shorterDistance_and_longerDistance_eq_of_distances_eq hS hlt hD).2
  let eqv : Fin 5 ≃ S := Equiv.ofInjective squarePyramidPoints hinj
  have heqv_adj : ∀ i j : Fin 5, (associatedGraph hS).Adj (eqv i) (eqv j) ↔
      squarePyramidGraph.Adj i j := fun i j ↦ by
    rw [associatedGraph_adj, hl]
    change dist (squarePyramidPoints i) (squarePyramidPoints j) = 2 ↔ squarePyramidGraph.Adj i j
    have hsq := squarePyramidPoints_dist_sq i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)] at hsq
      by_cases hadj : squarePyramidGraph.Adj i j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)] at hsq
        exact ⟨fun _ ↦ hadj, fun _ ↦ (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by linarith)⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hadj)] at hsq
        exact ⟨fun hd ↦ by rw [hd] at hsq; norm_num at hsq, fun h ↦ absurd h hadj⟩
  have hsph : IsSphericallyRepresentable squarePyramidGraph 3 :=
    (isSphericallyRepresentable_def squarePyramidGraph 3).mpr
      ⟨S, hS, hsph_set, ⟨{ toEquiv := eqv, map_rel_iff' := fun {i j} ↦ heqv_adj i j }⟩⟩
  have hcard : Fintype.card (Fin 5) = 3 + 2 := by simp
  obtain ⟨hmax, hmult⟩ :=
    (isSphericallyRepresentable_iff_spectral hcard squarePyramidGraph).mp hsph
  exact ⟨hnreg, hsph, hmax, hmult⟩

private lemma cycleGraph_four_charpoly :
    ((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * Polynomial.X * Polynomial.X *
        (Polynomial.X - Polynomial.C (-2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  have hadj : ∀ i j : Fin 4,
      ((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charmatrix i j =
        if i = j then Polynomial.X
        else if (SimpleGraph.cycleGraph 4).Adj i j then -1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix]
    · by_cases ha : (SimpleGraph.cycleGraph 4).Adj i j
      · simp [Matrix.charmatrix, hij, ha]
      · simp [Matrix.charmatrix, hij, ha]
  simp only [hadj]
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have h02 : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by decide
  have h03 : (SimpleGraph.cycleGraph 4).Adj 0 3 := by decide
  have h10 : (SimpleGraph.cycleGraph 4).Adj 1 0 := by decide
  have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
  have h13 : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3 := by decide
  have h20 : ¬ (SimpleGraph.cycleGraph 4).Adj 2 0 := by decide
  have h21 : (SimpleGraph.cycleGraph 4).Adj 2 1 := by decide
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have h30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
  have h31 : ¬ (SimpleGraph.cycleGraph 4).Adj 3 1 := by decide
  have h32 : (SimpleGraph.cycleGraph 4).Adj 3 2 := by decide
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h01, h02, h03, h10, h12, h13,
    h20, h21, h23, h30, h31, h32, map_ofNat, map_neg]
  ring

private lemma cycleGraph_four_eigenvalues (i : Fin 4) :
    (SimpleGraph.cycleGraph 4).adjEigenvalues i = ![(2 : ℝ), 0, 0, -2] i := by
  let L₁ : List ℝ := List.ofFn (SimpleGraph.cycleGraph 4).adjEigenvalues
  let L₂ : List ℝ := [2, 0, 0, -2]
  have hp₁ : List.Pairwise (· ≥ ·) L₁ :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦
      (SimpleGraph.cycleGraph 4).adjEigenvalues_antitone hij.le
  have hp₂ : List.Pairwise (· ≥ ·) L₂ := by
    simp only [L₂, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hroots : (((SimpleGraph.cycleGraph 4).adjMatrix ℝ).charpoly).roots =
      (L₂ : Multiset ℝ) := by
    rw [cycleGraph_four_charpoly]
    have hp1 : (Polynomial.X - Polynomial.C (2 : ℝ)) * Polynomial.X * Polynomial.X ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) Polynomial.X_ne_zero)
        Polynomial.X_ne_zero
    have hp2 : (Polynomial.X - Polynomial.C (2 : ℝ)) * Polynomial.X ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) Polynomial.X_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero hp1 (Polynomial.X_sub_C_ne_zero (-2))),
      Polynomial.roots_mul (mul_ne_zero hp2 Polynomial.X_ne_zero),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) Polynomial.X_ne_zero),
      Polynomial.roots_X_sub_C, Polynomial.roots_X, Polynomial.roots_X_sub_C]
    rfl
  have hperm : List.Perm L₁ L₂ := by
    rw [← Multiset.coe_eq_coe, ← hroots]
    have hs :=
      (SimpleGraph.cycleGraph 4).isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
    simp only [RCLike.re_to_real, Multiset.map_id'] at hs
    have h1' := congrArg (fun l : List ℝ ↦ (l : Multiset ℝ)) hs
    rw [Multiset.sort_eq] at h1'
    simpa [L₁, SimpleGraph.adjEigenvalues_def] using h1'.symm
  have heq := hperm.eq_of_pairwise' hp₁ hp₂
  have hget : L₁[i.1]'(by simp [L₁]) = (SimpleGraph.cycleGraph 4).adjEigenvalues i := by
    simp only [L₁, List.getElem_ofFn]
    exact congrArg (SimpleGraph.cycleGraph 4).adjEigenvalues (Fin.ext rfl)
  have hi := congrArg (fun l : List ℝ ↦ l[i.1]?) heq
  rw [List.getElem?_eq_getElem (by simp [L₁]), hget,
    List.getElem?_eq_getElem (by simp [L₂]), Option.some.injEq] at hi
  rw [hi]
  fin_cases i <;> norm_num [L₂]

/-- Counterexample witness on `K_{2,2} = C_4` (`Fin 4`, `d = 2`): satisfies
`maxEigenvalue (P A P) = λ₂ = 0`, `μ₀ = λ₂ = 0`, and the `(d + 1)`-eigenvalue reduced-spectrum
cutoff condition at `k = 2` (`μ₀ = 0`, `μ₂ = -2 < 0`), yet
`eigenvalueMultiplicity (P A P) 0 = 3 ≠ 2 = secondEigenvalueMultExclFirst` and
`¬ IsSphericallyRepresentable (cycleGraph 4) 2`. This shows both sharpness of the multiplicity
condition and necessity of `0 < λ₂` for the reduced-spectrum cutoff condition. -/
theorem cycleGraph_four_counterexample_witness :
    let G := SimpleGraph.cycleGraph 4
    let hV : 2 ≤ Fintype.card (Fin 4) := by simp
    let hB := isHermitian_projectedAdjReduced G
    secondEigenvalue G hV = 0 ∧
      maxEigenvalue (isHermitian_projectedAdjMatrix G) (by simp) = secondEigenvalue G hV ∧
      hB.eigenvalues₀ ⟨0, by simp⟩ = secondEigenvalue G hV ∧
      (∀ j : Fin 4, 1 ≤ j.1 → j.1 ≤ 2 → G.adjEigenvalues j = secondEigenvalue G hV) ∧
      G.adjEigenvalues ⟨3, by simp⟩ < secondEigenvalue G hV ∧
      hB.eigenvalues₀ ⟨2, by simp⟩ < secondEigenvalue G hV ∧
      secondEigenvalueMultExclFirst G hV = 2 ∧
      eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G) (secondEigenvalue G hV) = 3 ∧
      ¬ IsSphericallyRepresentable G 2 := by
  intro G hV hB
  have hl : ∀ i : Fin (Fintype.card (Fin 4)),
      G.adjEigenvalues i = ![(2 : ℝ), 0, 0, -2] ⟨i.1, by simpa using i.2⟩ := fun i ↦
    cycleGraph_four_eigenvalues ⟨i.1, by simpa using i.2⟩
  have hlam2 : secondEigenvalue G hV = 0 := by
    rw [secondEigenvalue_def]; exact cycleGraph_four_eigenvalues ⟨1, by simp⟩
  have hreg : G.IsRegularOfDegree 2 := by
    intro v; rw [← SimpleGraph.card_neighborFinset_eq_degree]; fin_cases v <;> decide
  have hmu0 : hB.eigenvalues₀ ⟨0, by simp⟩ = 0 := by
    simpa [hB] using (projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨0, by simp⟩).trans
      (cycleGraph_four_eigenvalues ⟨1, by simp⟩)
  have hmu1 : hB.eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    simpa [hB] using (projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨1, by simp⟩).trans
      (cycleGraph_four_eigenvalues ⟨2, by simp⟩)
  have hmu2 : hB.eigenvalues₀ ⟨2, by simp⟩ = -2 := by
    simpa [hB] using (projectedAdjReduced_eigenvalues₀_eq_of_isRegular hreg ⟨2, by simp⟩).trans
      (cycleGraph_four_eigenvalues ⟨3, by simp⟩)
  have hmax : maxEigenvalue (isHermitian_projectedAdjMatrix G) (by simp) =
      secondEigenvalue G hV := by
    rw [maxEigenvalue_projectedAdjMatrix_eq G hV, maxEigenvalue_def, hmu0, hlam2, max_self]
  have h_eq : ∀ j : Fin 4, 1 ≤ j.1 → j.1 ≤ 2 →
      G.adjEigenvalues j = secondEigenvalue G hV := fun j hj1 hj2 ↦ by
    rw [hlam2]
    fin_cases j
    · simp at hj1
    · exact cycleGraph_four_eigenvalues ⟨1, by simp⟩
    · exact cycleGraph_four_eigenvalues ⟨2, by simp⟩
    · simp at hj2
  have hlam3_lt : G.adjEigenvalues ⟨3, by simp⟩ < secondEigenvalue G hV := by
    rw [hlam2, hl ⟨3, by simp⟩]; norm_num
  have hmu2_lt : hB.eigenvalues₀ ⟨2, by simp⟩ < secondEigenvalue G hV := by
    rw [hlam2, hmu2]; norm_num
  have hmult_excl : secondEigenvalueMultExclFirst G hV = 2 := by
    rw [secondEigenvalueMultExclFirst_def]
    have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 4)) ↦
        i.1 ≠ 0 ∧ G.adjEigenvalues i = secondEigenvalue G hV) = {1, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hlam2]
      fin_cases i <;> simp [hl, Fin.ext_iff]
    rw [hfilt]; decide
  have hmult_red : eigenvalueMultiplicity hB 0 = 2 := by
    rw [eigenvalueMultiplicity_def]
    have hfilt_red :
        (Finset.univ.filter fun i : Fin (Fintype.card (Fin (Fintype.card (Fin 4) - 1))) ↦
          hB.eigenvalues₀ i = 0) = {⟨0, by simp⟩, ⟨1, by simp⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases i
      · simp [hmu0]
      · simp [hmu1]
      · simp [hmu2, Fin.ext_iff]
    rw [hfilt_red, Finset.card_pair (by decide)]
  have hmult_full : eigenvalueMultiplicity (isHermitian_projectedAdjMatrix G)
      (secondEigenvalue G hV) = 3 := by
    rw [eigenvalueMultiplicity_projectedAdjMatrix_eq G (secondEigenvalue G hV),
      ite_eq_left_iff.mpr (fun h ↦ absurd hlam2 h), hlam2, hmult_red]
  have hnot_sph : ¬ IsSphericallyRepresentable G 2 := by
    intro hsph
    have hspec := (isSphericallyRepresentable_iff_spectral
      (by simp : Fintype.card (Fin 4) = 2 + 2) G).mp hsph
    omega
  exact ⟨hlam2, hmax, hmu0.trans hlam2.symm, h_eq, hlam3_lt, hmu2_lt, hmult_excl, hmult_full,
    hnot_sph⟩

/-- Existential separation theorem showing that omitting `0 < secondEigenvalue G` from the
`(d + 1)`-eigenvalue reduced-spectrum cutoff condition is unsound, witnessed by
`K_{2,2} = cycleGraph 4` (`d = 2`). -/
theorem exists_interlacing_cutoff_without_pos_not_isSphericallyRepresentable :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (d : ℕ) (hcard : Fintype.card V = d + 2)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      1 ≤ d ∧
        (isHermitian_projectedAdjReduced G).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ =
            secondEigenvalue G (by omega) ∧
          (∃ k : ℕ, 1 ≤ k ∧ ∃ hk₂ : k + 1 < Fintype.card V,
            (∀ j : Fin (Fintype.card V), 1 ≤ j.1 → j.1 ≤ k →
              G.adjEigenvalues j = secondEigenvalue G (by omega)) ∧
            G.adjEigenvalues ⟨k + 1, hk₂⟩ < secondEigenvalue G (by omega) ∧
            (isHermitian_projectedAdjReduced G).eigenvalues₀
                ⟨k, by rw [Fintype.card_fin]; omega⟩ <
              secondEigenvalue G (by omega)) ∧
          ¬ IsSphericallyRepresentable G d := by
  obtain ⟨_, _, hmu0, h_eq, hlam3, hmu2, _, _, hnot_sph⟩ := cycleGraph_four_counterexample_witness
  refine ⟨Fin 4, inferInstance, inferInstance, 2, by simp, SimpleGraph.cycleGraph 4,
    inferInstance, by norm_num, hmu0, ⟨2, by norm_num, by simp, h_eq, hlam3, hmu2⟩, hnot_sph⟩

end ConcreteWitnesses

end

end Papers.arxiv_2211_12582
