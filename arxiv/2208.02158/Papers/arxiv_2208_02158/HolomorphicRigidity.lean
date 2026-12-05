module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Boumuki, "An example of a domain
   in a complex flag manifold", arXiv:2208.02158 (v1), https://arxiv.org/abs/2208.02158. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Complex
public import Papers.arxiv_2208_02158.Algebra
public import Papers.arxiv_2208_02158.Decomposition
public import Papers.arxiv_2208_02158.FlagManifolds
public import Papers.arxiv_2208_02158.LieGroups
public import Papers.arxiv_2208_02158.RealForm
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Topology.LocallyConstant.Basic
import Papers.arxiv_2208_02158.SimplyConnected
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Holomorphic Rigidity on the Flag Domain `D = G · originX`

This module formalizes claim `(c4)` $\mathcal{O}(D) \cong \mathbb{C}$ (*all holomorphic functions
on the open flag domain $D = G \cdot o \subset Sp(2, \mathbb{C}) / B$ are constant*) from Nobutaka
Boumuki, *An example of a domain in a complex flag manifold* (`arXiv:2208.02158v1`, Example 1),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2208.02158».isOpen_orbitG`, `Papers.«arxiv-2208.02158».domainOpens`:
  openness of the `G`-orbit `MulAction.orbit G originX` in `Sp2C ⧸ B` and its `Opens` bundle.
- `Papers.«arxiv-2208.02158».apply_eq_of_mdifferentiableOn_orbitG`,
  `Papers.«arxiv-2208.02158».exists_const_of_mdifferentiableOn_orbitG`,
  `Papers.«arxiv-2208.02158».mdifferentiable_domainOpens_eq_const`: constancy of holomorphic
  functions on `MulAction.orbit G originX`.
- `Papers.«arxiv-2208.02158».holomorphicDomainAlgEquiv`,
  `Papers.«arxiv-2208.02158».structureSheafDomainAlgEquiv`: the canonical $\mathbb{C}$-algebra
  isomorphisms $\mathcal{O}(D) \simeq_{\mathbb{C}} \mathbb{C}$ on analytic functions and on
  `TauCeti.holomorphicStructureSheaf`.
-/

public section

namespace Papers.arxiv_2208_02158

open CategoryTheory Matrix Opposite Set TopologicalSpace Topology
open scoped ContDiff Manifold

/-! ### Step 0: Openness of `MulAction.orbit G originX` and holomorphic quotient map -/

private def gRealMatLocal (v : Fin 10 → ℝ) : Mat4 :=
  Matrix.of fun i j ↦ match i, j with
    | .inl 0, .inl 0 => Complex.I * (v 0 : ℂ) | .inl 1, .inl 1 => Complex.I * (v 1 : ℂ)
    | .inr 0, .inr 0 => -Complex.I * (v 0 : ℂ) | .inr 1, .inr 1 => -Complex.I * (v 1 : ℂ)
    | .inl 0, .inl 1 => (v 2 : ℂ) + Complex.I * (v 3 : ℂ)
    | .inl 1, .inl 0 => (v 2 : ℂ) - Complex.I * (v 3 : ℂ)
    | .inr 1, .inr 0 => -(v 2 : ℂ) - Complex.I * (v 3 : ℂ)
    | .inr 0, .inr 1 => -(v 2 : ℂ) + Complex.I * (v 3 : ℂ)
    | .inl 0, .inr 0 => (v 4 : ℂ) + Complex.I * (v 5 : ℂ)
    | .inl 0, .inr 1 => (v 8 : ℂ) + Complex.I * (v 9 : ℂ)
    | .inl 1, .inr 0 => (v 8 : ℂ) + Complex.I * (v 9 : ℂ)
    | .inl 1, .inr 1 => (v 6 : ℂ) + Complex.I * (v 7 : ℂ)
    | .inr 0, .inl 0 => -(v 4 : ℂ) + Complex.I * (v 5 : ℂ)
    | .inr 0, .inl 1 => (v 8 : ℂ) - Complex.I * (v 9 : ℂ)
    | .inr 1, .inl 0 => (v 8 : ℂ) - Complex.I * (v 9 : ℂ)
    | .inr 1, .inl 1 => -(v 6 : ℂ) + Complex.I * (v 7 : ℂ)

private lemma gRealMatLocal_zero : gRealMatLocal 0 = 0 := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [gRealMatLocal]

private lemma gRealMatLocal_smul (s : ℝ) (v : Fin 10 → ℝ) :
    gRealMatLocal (s • v) = (s : ℂ) • gRealMatLocal v := by
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [gRealMatLocal, Complex.ofReal_mul] <;> ring

private lemma gRealMatLocal_mem_sp2C (v : Fin 10 → ℝ) : gRealMatLocal v ∈ sp2C := by
  rw [Matrix.mem_symplecticLieAlgebra_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> simp [gRealMatLocal] <;> ring

private lemma gRealMatLocal_mem_gReal (v : Fin 10 → ℝ) :
    (RestrictScalars.addEquiv ℝ ℂ sp2C).symm
      ⟨gRealMatLocal v, gRealMatLocal_mem_sp2C v⟩ ∈ gReal := by
  rw [mem_gReal_iff]
  ext i j
  have hK11 : K11 = Matrix.diagonal (Sum.elim ![1, -1] ![1, -1]) := by
    ext a b
    by_cases hab : a = b
    · subst hab; rcases a with c | c <;> fin_cases c <;> simp [Fin.zero_eta, Fin.mk_one]
    · rw [K11_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [hK11]; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, gRealMatLocal, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.zero_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_neg, map_mul, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal] <;> ring

private def gRealSp2C (v : Fin 10 → ℝ) : sp2C :=
  ⟨gRealMatLocal v, gRealMatLocal_mem_sp2C v⟩

private lemma contDiff_sp2CEquiv_gRealSp2C (r : ℕ∞ω) :
    ContDiff ℝ r (fun v : Fin 10 → ℝ ↦ sp2CEquiv (gRealSp2C v)) := by
  let L : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 10 → ℂ) :=
    { toFun := fun v ↦ sp2CEquiv (gRealSp2C v)
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; ext i j
        rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [gRealSp2C, gRealMatLocal] <;> ring
      map_smul' := fun s x ↦ by
        have hsm : gRealSp2C (s • x) = (s : ℂ) • gRealSp2C x :=
          Subtype.ext (gRealMatLocal_smul s x)
        rw [hsm, map_smul]; rfl }
  exact L.toContinuousLinearMap.contDiff

private def emb8 (w : Fin 8 → ℝ) : Fin 10 → ℝ :=
  ![0, 0, w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7]

private lemma contDiff_emb8 (r : ℕ∞ω) : ContDiff ℝ r emb8 :=
  contDiff_pi.mpr fun k ↦ by fin_cases k <;> simp [emb8, contDiff_const, contDiff_apply]

private lemma emb8_zero : emb8 0 = 0 := by ext k; fin_cases k <;> simp [emb8]

private lemma emb8_smul (s : ℝ) (w : Fin 8 → ℝ) : emb8 (s • w) = s • emb8 w := by
  ext k; fin_cases k <;> simp [emb8]

private noncomputable def lin8 : (Fin 8 → ℝ) ≃L[ℝ] (Fin 4 → ℂ) :=
  (LinearEquiv.ofLinearMap
    { toFun := fun dw ↦ ![2 * (dw 0 + Complex.I * dw 1), 2 * (dw 2 + Complex.I * dw 3),
        2 * (dw 6 + Complex.I * dw 7), 2 * (dw 4 + Complex.I * dw 5)]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp [Complex.ofReal_add] <;> ring
      map_smul' := fun _ _ ↦ by
        ext k; fin_cases k <;> simp [Complex.ofReal_mul, Complex.real_smul] <;> ring }
    { toFun := fun z ↦ ![(z 0).re / 2, (z 0).im / 2, (z 1).re / 2, (z 1).im / 2,
        (z 3).re / 2, (z 3).im / 2, (z 2).re / 2, (z 2).im / 2]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp <;> ring }
    (LinearMap.ext fun _ ↦ funext fun k ↦ by
      fin_cases k <;> apply Complex.ext <;> simp <;> ring)
    (LinearMap.ext fun _ ↦ funext fun k ↦ by fin_cases k <;> simp)).toContinuousLinearEquiv

private noncomputable def phi8 (w : Fin 8 → ℝ) : Fin 4 → ℂ :=
  bigCellBVecMat ((cayleySp2CFun (sp2CEquiv (gRealSp2C (emb8 w))) : Sp2C) : Mat4)

private lemma gRealSp2C_zero : gRealSp2C 0 = 0 := Subtype.ext gRealMatLocal_zero

private lemma gRealSp2C_smul (s : ℝ) (v : Fin 10 → ℝ) :
    gRealSp2C (s • v) = (s : ℂ) • gRealSp2C v := Subtype.ext (gRealMatLocal_smul s v)

private lemma phi8_zero : phi8 0 = 0 := by
  have h2 : cayleySp2CFun (sp2CEquiv (gRealSp2C (emb8 0))) = 1 := by
    rw [emb8_zero, gRealSp2C_zero, map_zero, cayleySp2CFun_zero]
  have h3 := bruhatChartB_mk_apply_of_mem 1 1 (by simpa using one_mem_bigCellB)
  rw [inv_one, one_mul, bruhatChartB_self_eq_zero] at h3
  rw [phi8, h2]
  exact h3.symm

private lemma contDiffAt_bigCellBVecMat_cayley :
    ContDiffAt ℂ ω
      (fun u : Fin 10 → ℂ ↦ bigCellBVecMat ((cayleySp2CFun u : Sp2C) : Mat4)) 0 := by
  let U : Set (Fin 10 → ℂ) := cayleyOpenSp2C ∩ cayleySp2CFun ⁻¹' bigCellB
  have hU_open : IsOpen U :=
    (contMDiffOn_cayleySp2CFun ω).continuousOn.isOpen_inter_preimage
      isOpen_cayleyOpenSp2C isOpen_bigCellB
  have h0U : (0 : Fin 10 → ℂ) ∈ U := by
    refine ⟨zero_mem_cayleyOpenSp2C, ?_⟩
    change cayleySp2CFun 0 ∈ bigCellB
    rw [cayleySp2CFun_zero]
    exact one_mem_bigCellB
  have hf_entry : ∀ i j, ContDiffOn ℂ ω
      (fun u : Fin 10 → ℂ ↦ ((cayleySp2CFun u : Sp2C) : Mat4) i j) U := fun i j ↦
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_sp2C_entry ω i j).comp_contMDiffOn
        ((contMDiffOn_cayleySp2CFun ω).mono inter_subset_left))
  have hmem : ∀ u ∈ U, ((cayleySp2CFun u : Sp2C) : Mat4) (.inr 0) (.inr 0) ≠ 0 ∧
      ((cayleySp2CFun u : Sp2C) : Mat4).toBlocks₂₂.det ≠ 0 :=
    fun u hu ↦ mem_bigCellB_iff.mp hu.2
  exact (contDiffOn_bigCellBVec_entries hf_entry hmem).contDiffAt (hU_open.mem_nhds h0U)

private lemma contDiffAt_phi8_zero : ContDiffAt ℝ ω phi8 0 := by
  have hR : ContDiffAt ℝ ω
      (fun u : Fin 10 → ℂ ↦ bigCellBVecMat ((cayleySp2CFun u : Sp2C) : Mat4)) 0 :=
    contDiffAt_bigCellBVecMat_cayley.restrict_scalars ℝ
  have h_in : ContDiff ℝ ω (fun w : Fin 8 → ℝ ↦ sp2CEquiv (gRealSp2C (emb8 w))) :=
    (contDiff_sp2CEquiv_gRealSp2C ω).comp (contDiff_emb8 ω)
  have h_in0 : sp2CEquiv (gRealSp2C (emb8 0)) = 0 := by
    rw [emb8_zero, gRealSp2C_zero, map_zero]
  have hcomp : ContDiffAt ℝ ω
      ((fun u : Fin 10 → ℂ ↦ bigCellBVecMat ((cayleySp2CFun u : Sp2C) : Mat4)) ∘
        fun w : Fin 8 → ℝ ↦ sp2CEquiv (gRealSp2C (emb8 w))) 0 :=
    ContDiffAt.comp (x := (0 : Fin 8 → ℝ)) (by rw [h_in0]; exact hR) h_in.contDiffAt
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma coe_nBVec_blocks (v : Fin 4 → ℂ) :
    (nBVec v : Mat4) =
      Matrix.fromBlocks !![1, v 0; 0, 1]
        !![v 1 - v 0 * v 2, v 2 + v 0 * v 3; v 2, v 3] 0 !![1, 0; -v 0, 1] := by
  rw [nBVec_apply, coe_nB, coe_nQ, coe_eQ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma coe_nBVec_inv_blocks (v : Fin 4 → ℂ) :
    (((nBVec v)⁻¹ : Sp2C) : Mat4) =
      Matrix.fromBlocks !![1, -v 0; 0, 1]
        !![v 0 * v 2 - v 1, -v 2; -(v 2 + v 0 * v 3), -v 3] 0 !![1, 0; v 0, 1] := by
  rw [SymplecticGroup.coe_inv, coe_nBVec_blocks]
  ext i j
  rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.J]

private lemma hasDerivAt_nBVec_inv_line {φ : ℝ → Fin 4 → ℂ} {φ' : Fin 4 → ℂ}
    (h0 : φ 0 = 0) (hd : ∀ k, HasDerivAt (fun s ↦ φ s k) (φ' k) 0) :
    HasDerivAt (fun s ↦ (((nBVec (φ s))⁻¹ : Sp2C) : Mat4) (.inr 1) (.inr 0)) (φ' 0) 0 ∧
    HasDerivAt (fun s ↦ (((nBVec (φ s))⁻¹ : Sp2C) : Mat4) (.inl 0) (.inr 0)) (-φ' 1) 0 ∧
    HasDerivAt (fun s ↦ (((nBVec (φ s))⁻¹ : Sp2C) : Mat4) (.inl 1) (.inr 0)) (-φ' 2) 0 ∧
    HasDerivAt (fun s ↦ (((nBVec (φ s))⁻¹ : Sp2C) : Mat4) (.inl 1) (.inr 1)) (-φ' 3) 0 := by
  have h0k (k : Fin 4) : φ 0 k = 0 := by rw [h0]; rfl
  simp_rw [coe_nBVec_inv_blocks]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hd 0
  · have hm := ((hd 0).fun_mul (hd 2)).sub (hd 1)
    have hval : φ' 0 * φ 0 2 + φ 0 0 * φ' 2 - φ' 1 = -φ' 1 := by simp [h0k]
    rw [hval] at hm
    exact hm
  · have hm := ((hd 2).add ((hd 0).fun_mul (hd 3))).fun_neg
    have hval : -(φ' 2 + (φ' 0 * φ 0 3 + φ 0 0 * φ' 3)) = -φ' 2 := by simp [h0k]
    rw [hval] at hm
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
  · exact (hd 3).fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasDerivAt_phi8_zero_line (w : Fin 8 → ℝ) :
    HasDerivAt (fun s : ℝ ↦ phi8 (s • w)) (lin8 w) 0 := by
  let gLine : ℝ → Sp2C := fun s ↦ cayleySp2CFun (sp2CEquiv (gRealSp2C (emb8 (s • w))))
  let M : Mat4 := gRealMatLocal (emb8 w)
  have h_in_cont : Continuous (fun s : ℝ ↦ sp2CEquiv (gRealSp2C (emb8 (s • w)))) :=
    (contDiff_sp2CEquiv_gRealSp2C 0).continuous.comp
      ((contDiff_emb8 0).continuous.comp (continuous_id.smul continuous_const))
  have h_in0 : sp2CEquiv (gRealSp2C (emb8 ((0 : ℝ) • w))) = 0 := by
    rw [zero_smul, emb8_zero, gRealSp2C_zero, map_zero]
  have hev_open : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      sp2CEquiv (gRealSp2C (emb8 (s • w))) ∈ cayleyOpenSp2C ∧ gLine s ∈ bigCellB := by
    have hU : IsOpen (cayleyOpenSp2C ∩ cayleySp2CFun ⁻¹' bigCellB) :=
      (contMDiffOn_cayleySp2CFun ω).continuousOn.isOpen_inter_preimage
        isOpen_cayleyOpenSp2C isOpen_bigCellB
    have h0U : sp2CEquiv (gRealSp2C (emb8 ((0 : ℝ) • w))) ∈
        cayleyOpenSp2C ∩ cayleySp2CFun ⁻¹' bigCellB := by
      rw [h_in0]
      refine ⟨zero_mem_cayleyOpenSp2C, ?_⟩
      change cayleySp2CFun 0 ∈ bigCellB
      rw [cayleySp2CFun_zero]
      exact one_mem_bigCellB
    exact h_in_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0U)
  have hg_zero : gLine 0 = 1 := by
    dsimp only [gLine]; rw [h_in0, cayleySp2CFun_zero]
  have hg_deriv (i j : Fin 2 ⊕ Fin 2) :
      HasDerivAt (fun s : ℝ ↦ (gLine s : Mat4) i j) (2 * M i j) 0 := by
    have hC := (hasDerivAt_cayleyMat_entry_zero M i j).comp_ofReal (z := (0 : ℝ))
    refine hC.congr_of_eventuallyEq ?_
    filter_upwards [hev_open] with s hs
    simp only [gLine, coe_cayleySp2CFun hs.1, LinearEquiv.symm_apply_apply]
    rw [emb8_smul, gRealSp2C_smul]
    rfl
  have hphi_diff : DifferentiableAt ℝ (fun s : ℝ ↦ phi8 (s • w)) 0 := by
    have hsm : ContDiff ℝ ω (fun s : ℝ ↦ s • w) := contDiff_id.smul contDiff_const
    have hc : ContDiffAt ℝ ω (phi8 ∘ fun s : ℝ ↦ s • w) 0 :=
      ContDiffAt.comp (x := (0 : ℝ)) (by rw [zero_smul]; exact contDiffAt_phi8_zero) hsm.contDiffAt
    exact hc.differentiableAt (by simp)
  set φ' : Fin 4 → ℂ := deriv (fun s : ℝ ↦ phi8 (s • w)) 0
  have hphi_hd : HasDerivAt (fun s : ℝ ↦ phi8 (s • w)) φ' 0 := hphi_diff.hasDerivAt
  have hphi_k (k : Fin 4) : HasDerivAt (fun s : ℝ ↦ phi8 (s • w) k) (φ' k) 0 :=
    (hasDerivAt_pi.mp hphi_hd) k
  have hphi0 : phi8 ((0 : ℝ) • w) = 0 := by rw [zero_smul, phi8_zero]
  obtain ⟨hn0, hn1, hn2, hn3⟩ := hasDerivAt_nBVec_inv_line hphi0 hphi_k
  have hn_other (i j : Fin 2 ⊕ Fin 2) :
      DifferentiableAt ℝ (fun s : ℝ ↦ (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i j) 0 := by
    simp_rw [coe_nBVec_inv_blocks]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one]
    exacts [differentiableAt_const _, (hphi_k 0).differentiableAt.neg,
      differentiableAt_const _, differentiableAt_const _,
      (((hphi_k 0).differentiableAt.mul (hphi_k 2).differentiableAt).sub
        (hphi_k 1).differentiableAt),
      (hphi_k 2).differentiableAt.neg,
      ((hphi_k 2).differentiableAt.add
        ((hphi_k 0).differentiableAt.mul (hphi_k 3).differentiableAt)).neg,
      (hphi_k 3).differentiableAt.neg,
      differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _,
      (hphi_k 0).differentiableAt, differentiableAt_const _]
  have hprod_mem_B : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), (nBVec (phi8 (s • w)))⁻¹ * gLine s ∈ B := by
    filter_upwards [hev_open] with s hs
    have hch := bruhatChartB_mk_apply_of_mem 1 (gLine s) (by simpa using hs.2)
    rw [inv_one, one_mul] at hch
    have hleft := (bruhatChartB 1).left_inv
      (show (gLine s : Sp2C ⧸ B) ∈ (bruhatChartB 1).source by
        rw [bruhatChartB_source, mem_cellSetB_mk_iff, inv_one, one_mul]; exact hs.2)
    rw [hch, bruhatChartB_symm_apply, one_mul] at hleft
    exact QuotientGroup.eq.mp hleft
  have hprod_zero (i j : Fin 2 ⊕ Fin 2)
      (hB_ij : ∀ b ∈ B, (b : Mat4) i j = 0) :
      deriv (fun s : ℝ ↦ ((((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) * (gLine s : Mat4)) i j)
        0 = 0 := by
    have hev0 : (fun s : ℝ ↦ ((((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) * (gLine s : Mat4)) i j)
        =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hprod_mem_B] with s hs
      rw [← Submonoid.coe_mul]
      exact hB_ij _ hs
    rw [hev0.deriv_eq, deriv_const]
  have hn_at0 (i j : Fin 2 ⊕ Fin 2) :
      (((nBVec (phi8 ((0 : ℝ) • w)))⁻¹ : Sp2C) : Mat4) i j = (1 : Mat4) i j := by
    rw [hphi0, nBVec_zero, inv_one]; rfl
  have hg_at0 (i j : Fin 2 ⊕ Fin 2) : (gLine 0 : Mat4) i j = (1 : Mat4) i j := by
    rw [hg_zero]; rfl
  have hmul_deriv (i j : Fin 2 ⊕ Fin 2) {d_n : ℂ}
      (hdn : HasDerivAt (fun s : ℝ ↦ (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i j) d_n 0) :
      HasDerivAt (fun s : ℝ ↦
        ((((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) * (gLine s : Mat4)) i j)
        (d_n + 2 * M i j) 0 := by
    simp_rw [Matrix.mul_apply]
    have hterm (k : Fin 2 ⊕ Fin 2) : HasDerivAt
        (fun s : ℝ ↦ (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i k * (gLine s : Mat4) k j)
        ((if k = j then d_n else deriv (fun s : ℝ ↦
          (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i k) 0 * (1 : Mat4) k j) +
          (1 : Mat4) i k * (2 * M k j)) 0 := by
      by_cases hkj : k = j
      · subst hkj
        have hm := hdn.fun_mul (hg_deriv k k)
        have hv : d_n * (gLine 0 : Mat4) k k +
            (((nBVec (phi8 ((0 : ℝ) • w)))⁻¹ : Sp2C) : Mat4) i k * (2 * M k k) =
            (if k = k then d_n else deriv (fun s : ℝ ↦
              (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i k) 0 * (1 : Mat4) k k) +
              (1 : Mat4) i k * (2 * M k k) := by rw [hn_at0, hg_at0]; simp
        rwa [hv] at hm
      · have hm := (hn_other i k).hasDerivAt.fun_mul (hg_deriv k j)
        have hv : deriv (fun s : ℝ ↦ (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i k) 0 *
            (gLine 0 : Mat4) k j +
            (((nBVec (phi8 ((0 : ℝ) • w)))⁻¹ : Sp2C) : Mat4) i k * (2 * M k j) =
            (if k = j then d_n else deriv (fun s : ℝ ↦
              (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i k) 0 * (1 : Mat4) k j) +
              (1 : Mat4) i k * (2 * M k j) := by rw [hn_at0, hg_at0]; simp [hkj]
        rwa [hv] at hm
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    have hv_sum : (∑ k : Fin 2 ⊕ Fin 2, ((if k = j then d_n else deriv (fun s : ℝ ↦
          (((nBVec (phi8 (s • w)))⁻¹ : Sp2C) : Mat4) i k) 0 * (1 : Mat4) k j) +
          (1 : Mat4) i k * (2 * M k j))) = d_n + 2 * M i j := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
      rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.one_apply] <;> ring
    rwa [hv_sum] at hsum
  have h32 : φ' 0 + 2 * M (.inr 1) (.inr 0) = 0 :=
    (hmul_deriv (.inr 1) (.inr 0) hn0).deriv.symm.trans
      (hprod_zero (.inr 1) (.inr 0) fun _ hb ↦ (mem_B_iff_blocks.mp hb).2)
  have h02 : -φ' 1 + 2 * M (.inl 0) (.inr 0) = 0 :=
    (hmul_deriv (.inl 0) (.inr 0) hn1).deriv.symm.trans
      (hprod_zero (.inl 0) (.inr 0) fun _ hb ↦ congrFun (congrFun (mem_B_iff_blocks.mp hb).1 0) 0)
  have h12 : -φ' 2 + 2 * M (.inl 1) (.inr 0) = 0 :=
    (hmul_deriv (.inl 1) (.inr 0) hn2).deriv.symm.trans
      (hprod_zero (.inl 1) (.inr 0) fun _ hb ↦ congrFun (congrFun (mem_B_iff_blocks.mp hb).1 1) 0)
  have h13 : -φ' 3 + 2 * M (.inl 1) (.inr 1) = 0 :=
    (hmul_deriv (.inl 1) (.inr 1) hn3).deriv.symm.trans
      (hprod_zero (.inl 1) (.inr 1) fun _ hb ↦ congrFun (congrFun (mem_B_iff_blocks.mp hb).1 1) 1)
  have hφ_eq : φ' = lin8 w := by
    ext k; fin_cases k
    · rw [Fin.zero_eta, show φ' 0 = -2 * M (.inr 1) (.inr 0) by linear_combination h32]
      simp [M, gRealMatLocal, emb8, lin8]; ring
    · rw [Fin.mk_one, show φ' 1 = 2 * M (.inl 0) (.inr 0) by linear_combination -h02]
      simp [M, gRealMatLocal, emb8, lin8]
    · change φ' 2 = lin8 w 2
      rw [show φ' 2 = 2 * M (.inl 1) (.inr 0) by linear_combination -h12]
      simp [M, gRealMatLocal, emb8, lin8]
    · change φ' 3 = lin8 w 3
      rw [show φ' 3 = 2 * M (.inl 1) (.inr 1) by linear_combination -h13]
      simp [M, gRealMatLocal, emb8, lin8]
  rwa [← hφ_eq]

private lemma hasFDerivAt_phi8_zero :
    HasFDerivAt phi8 (lin8 : (Fin 8 → ℝ) →L[ℝ] (Fin 4 → ℂ)) 0 := by
  have hf : DifferentiableAt ℝ phi8 0 := contDiffAt_phi8_zero.differentiableAt (by simp)
  have heq : fderiv ℝ phi8 0 = (lin8 : (Fin 8 → ℝ) →L[ℝ] (Fin 4 → ℂ)) := by
    ext w k
    have hsm : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hcomp : HasDerivAt (fun s : ℝ ↦ phi8 (s • w)) ((fderiv ℝ phi8 0) w) 0 :=
      hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hsm (zero_smul ℝ w).symm
    exact congrFun (hcomp.deriv.symm.trans (hasDerivAt_phi8_zero_line w).deriv) k
  rw [← heq]; exact hf.hasFDerivAt

/-- Openness of the flag domain `D = G · originX` inside `Sp(2, ℂ) / B`. -/
theorem isOpen_orbitG : IsOpen (MulAction.orbit G originX) := by
  have hstrict : HasStrictFDerivAt phi8 (lin8 : (Fin 8 → ℝ) →L[ℝ] (Fin 4 → ℂ)) 0 :=
    contDiffAt_phi8_zero.hasStrictFDerivAt hasFDerivAt_phi8_zero (by simp)
  have hmap : Filter.map phi8 (𝓝 0) = 𝓝 0 := by
    simpa [phi8_zero] using hstrict.map_nhds_eq_of_equiv
  let W8 : Set (Fin 8 → ℝ) :=
    {w | sp2CEquiv (gRealSp2C (emb8 w)) ∈ cayleyOpenSp2C ∧
      cayleySp2CFun (sp2CEquiv (gRealSp2C (emb8 w))) ∈ bigCellB}
  have hW8_nhds : W8 ∈ 𝓝 (0 : Fin 8 → ℝ) := by
    have h_in_cont : Continuous (fun w : Fin 8 → ℝ ↦ sp2CEquiv (gRealSp2C (emb8 w))) :=
      (contDiff_sp2CEquiv_gRealSp2C 0).continuous.comp (contDiff_emb8 0).continuous
    have hU : IsOpen (cayleyOpenSp2C ∩ cayleySp2CFun ⁻¹' bigCellB) :=
      (contMDiffOn_cayleySp2CFun ω).continuousOn.isOpen_inter_preimage
        isOpen_cayleyOpenSp2C isOpen_bigCellB
    have h0U : sp2CEquiv (gRealSp2C (emb8 0)) ∈ cayleyOpenSp2C ∩ cayleySp2CFun ⁻¹' bigCellB := by
      rw [emb8_zero, gRealSp2C_zero, map_zero]
      refine ⟨zero_mem_cayleyOpenSp2C, ?_⟩
      change cayleySp2CFun 0 ∈ bigCellB; rw [cayleySp2CFun_zero]; exact one_mem_bigCellB
    exact h_in_cont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0U)
  have himg_nhds : phi8 '' W8 ∈ 𝓝 (0 : Fin 4 → ℂ) := by
    rw [← hmap, Filter.mem_map]
    exact Filter.mem_of_superset hW8_nhds (subset_preimage_image phi8 W8)
  have horigin_nhds : MulAction.orbit G originX ∈ 𝓝 originX := by
    have hchart_cont : ContinuousAt (bruhatChartB 1) originX :=
      (bruhatChartB 1).continuousOn.continuousAt ((bruhatChartB 1).open_source.mem_nhds
        (by rw [originX_eq_mk_one, bruhatChartB_source]; exact mem_cellSetB_self 1))
    have hch0 : bruhatChartB 1 originX = 0 := by
      rw [originX_eq_mk_one, bruhatChartB_self_eq_zero]
    have hpre : (bruhatChartB 1) ⁻¹' (phi8 '' W8) ∩ cellSetB 1 ∈ 𝓝 originX :=
      Filter.inter_mem (hchart_cont.preimage_mem_nhds (hch0 ▸ himg_nhds))
        ((isOpen_cellSetB 1).mem_nhds (by rw [originX_eq_mk_one]; exact mem_cellSetB_self 1))
    refine Filter.mem_of_superset hpre ?_
    rintro x ⟨⟨w, hw, hw_eq⟩, hx_cell⟩
    let gW : Sp2C := cayleySp2CFun (sp2CEquiv (gRealSp2C (emb8 w)))
    have hgW_mat : (gW : Mat4) = cayleyMat (gRealMatLocal (emb8 w)) := by
      dsimp only [gW]; rw [coe_cayleySp2CFun hw.1, LinearEquiv.symm_apply_apply]; rfl
    have hdet : (1 - (gRealSp2C (emb8 w) : Mat4)).det ≠ 0 := by
      have h := mem_cayleyOpenSp2C_iff.mp hw.1; rwa [LinearEquiv.symm_apply_apply] at h
    have hgW_G : gW ∈ G := by
      have hg' := cayleyMat_mem_G (gRealMatLocal_mem_gReal (emb8 w)) hdet
      rwa [show gW = ⟨cayleyMat (gRealMatLocal (emb8 w)), cayleyMat_mem_Sp2C hdet⟩ from
        Subtype.ext hgW_mat]
    have hch_gW : bruhatChartB 1 (gW : Sp2C ⧸ B) = phi8 w := by
      have h := bruhatChartB_mk_apply_of_mem 1 gW (by simpa [gW] using hw.2)
      rwa [inv_one, one_mul] at h
    have hx_eq : x = (gW : Sp2C ⧸ B) := (bruhatChartB 1).injOn
      (by rwa [bruhatChartB_source])
      (by rw [bruhatChartB_source, mem_cellSetB_mk_iff, inv_one, one_mul]; exact hw.2)
      (hw_eq.symm.trans hch_gW.symm)
    rw [hx_eq, ← smul_originX]; exact ⟨⟨gW, hgW_G⟩, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨g, rfl⟩
  have hcont : ContinuousAt (fun y : Sp2C ⧸ B ↦ g.1⁻¹ • y) (g • originX) :=
    ((contMDiff_leftMul_quotientB g.1⁻¹ ω).continuous).continuousAt
  have hpre : (fun y : Sp2C ⧸ B ↦ g.1⁻¹ • y) ⁻¹' MulAction.orbit G originX ∈ 𝓝 (g • originX) :=
    hcont.preimage_mem_nhds (by
      change MulAction.orbit G originX ∈ 𝓝 (g.1⁻¹ • (g.1 • originX))
      rwa [inv_smul_smul])
  refine Filter.mem_of_superset hpre fun y ⟨h, hh⟩ ↦ ⟨g * h, ?_⟩
  change (g.1 * h.1) • originX = y
  rw [mul_smul, show h.1 • originX = g.1⁻¹ • y from hh, smul_inv_smul]

/-- The open flag domain `D = G · originX` bundled as an element of
`TopologicalSpace.Opens (Sp2C ⧸ B)`. -/
def domainOpens : TopologicalSpace.Opens (Sp2C ⧸ B) :=
  ⟨MulAction.orbit G originX, isOpen_orbitG⟩

@[simp]
theorem coe_domainOpens : (domainOpens : Set (Sp2C ⧸ B)) = MulAction.orbit G originX := by
  rw [domainOpens]; rfl

private lemma contMDiff_quotientB_mk (r : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) := by
  intro g₀
  let U : Set Sp2C := (fun g : Sp2C ↦ g₀⁻¹ * g) ⁻¹' bigCellB
  have hU_open : IsOpen U := isOpen_bigCellB.preimage (continuous_const.mul continuous_id)
  have hg₀_mem : g₀ ∈ U := by
    change g₀⁻¹ * g₀ ∈ bigCellB; rw [inv_mul_cancel]; exact one_mem_bigCellB
  have hf_entry : ∀ i j, ContMDiff 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) r
      (fun g : Sp2C ↦ ((g₀⁻¹ * g : Sp2C) : Mat4) i j) := fun i j ↦
    (contMDiff_sp2C_entry r i j).comp (contMDiff_mul_left (a := g₀⁻¹))
  have hchart_symm : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r (bruhatChartB g₀).symm := by
    rw [← contMDiffOn_univ]
    simpa using contMDiffOn_symm_of_mem_maximalAtlas (bruhatChartB_mem_maximalAtlas g₀ r)
  have hvec_at : ContMDiffAt 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) r
      (fun g : Sp2C ↦ bigCellBVecMat ((g₀⁻¹ * g : Sp2C) : Mat4)) g₀ := by
    rw [TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm]
    let e := extChartAt 𝓘(ℂ, Fin 10 → ℂ) g₀
    let V : Set (Fin 10 → ℂ) := e.target ∩ e.symm ⁻¹' U
    have hV_open : IsOpen V :=
      (continuousOn_extChartAt_symm g₀).isOpen_inter_preimage (isOpen_extChartAt_target g₀) hU_open
    have hfV : ∀ i j, ContDiffOn ℂ r
        (fun z : Fin 10 → ℂ ↦ ((g₀⁻¹ * e.symm z : Sp2C) : Mat4) i j) V := fun i j z hz ↦
      (contMDiffAt_iff_contDiffAt.mp (((hf_entry i j).contMDiffAt (x := e.symm z)).comp z
        ((contMDiffOn_extChartAt_symm g₀).contMDiffAt
          ((isOpen_extChartAt_target g₀).mem_nhds hz.1)))).contDiffWithinAt
    exact (contDiffOn_bigCellBVec_entries hfV fun z hz ↦ mem_bigCellB_iff.mp hz.2).contDiffAt
      (hV_open.mem_nhds ⟨mem_extChartAt_target g₀, by simp [e, hg₀_mem]⟩)
  refine (hchart_symm.contMDiffAt.comp g₀ hvec_at).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hg₀_mem] with g hg
  simp only [Function.comp_apply, ← bruhatChartB_mk_apply_of_mem g₀ g hg]
  exact ((bruhatChartB g₀).left_inv
    (by rw [bruhatChartB_source, mem_cellSetB_mk_iff]; exact hg)).symm

private lemma mdifferentiable_quotientB_mk :
    MDifferentiable 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) :=
  (contMDiff_quotientB_mk ω).mdifferentiable (by simp)

/-! ### Step 1: Unipotent generation of `SL(2, ℂ)` and right `KC`-invariance via Liouville -/

private def sl2Upper (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, z; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private def sl2Lower (z : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; z, 1], by rw [Matrix.det_fin_two_of]; ring⟩

private lemma sl2_eq_three_unipotents {A : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hc : A.1 1 0 ≠ 0) :
    A = sl2Upper ((A.1 0 0 - 1) / A.1 1 0) * sl2Lower (A.1 1 0) *
      sl2Upper ((A.1 1 1 - 1) / A.1 1 0) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.2
  apply Subtype.ext; ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [sl2Upper, sl2Lower, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hc]
  · ring
  · linear_combination -hdet
  · ring
  · ring

private lemma sl2_eq_four_unipotents (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ z₁ z₂ z₃ z₄ : ℂ, A = sl2Lower z₁ * sl2Upper z₂ * sl2Lower z₃ * sl2Upper z₄ := by
  by_cases hc : A.1 1 0 ≠ 0
  · refine ⟨0, (A.1 0 0 - 1) / A.1 1 0, A.1 1 0, (A.1 1 1 - 1) / A.1 1 0, ?_⟩
    have h0 : sl2Lower 0 = 1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower]
    rw [h0, one_mul]; exact sl2_eq_three_unipotents hc
  · push Not at hc
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact A.2
    rw [hc, mul_zero, sub_zero] at hdet
    let A' : Matrix.SpecialLinearGroup (Fin 2) ℂ := sl2Lower 1 * A
    have hc' : A'.1 1 0 ≠ 0 := by
      have hA' : A'.1 1 0 = A.1 0 0 := by
        dsimp only [A']; rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [sl2Lower, hc]
      rw [hA']; exact left_ne_zero_of_mul_eq_one hdet
    refine ⟨-1, (A'.1 0 0 - 1) / A'.1 1 0, A'.1 1 0, (A'.1 1 1 - 1) / A'.1 1 0, ?_⟩
    have hinv : sl2Lower (-1) * sl2Lower 1 = 1 := by
      apply Subtype.ext; ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [sl2Lower]
    calc A = sl2Lower (-1) * (sl2Lower 1 * A) := by rw [← mul_assoc, hinv, one_mul]
      _ = sl2Lower (-1) * (sl2Upper ((A'.1 0 0 - 1) / A'.1 1 0) * sl2Lower (A'.1 1 0) *
            sl2Upper ((A'.1 1 1 - 1) / A'.1 1 0)) := by rw [← sl2_eq_three_unipotents hc']
      _ = _ := by simp only [mul_assoc]

private lemma cayleySp2CFun_of_sq_zero {N : sp2C} (hsq : (N : Mat4) * (N : Mat4) = 0) (z : ℂ) :
    (z / 2) • sp2CEquiv N ∈ cayleyOpenSp2C ∧
      (cayleySp2CFun ((z / 2) • sp2CEquiv N) : Mat4) = 1 + z • (N : Mat4) := by
  let M : Mat4 := (z / 2) • (N : Mat4)
  have hM_eq : (sp2CEquiv.symm ((z / 2) • sp2CEquiv N) : Mat4) = M := by
    rw [map_smul, LinearEquiv.symm_apply_apply]; rfl
  have hMsq : M * M = 0 := by
    dsimp only [M]; rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_zero, smul_zero]
  have hmul1 : (1 - M) * (1 + M) = 1 := by
    calc (1 - M) * (1 + M) = 1 - M * M := by noncomm_ring
      _ = 1 := by rw [hMsq, sub_zero]
  have hdet : (1 - M).det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
  have hmem : (z / 2) • sp2CEquiv N ∈ cayleyOpenSp2C := by
    rw [mem_cayleyOpenSp2C_iff, hM_eq]; exact hdet
  refine ⟨hmem, ?_⟩
  rw [coe_cayleySp2CFun hmem, hM_eq, cayleyMat_second_order hdet, hMsq, zero_mul, smul_zero,
    add_zero]
  dsimp only [M]; rw [smul_smul, show (2 : ℂ) * (z / 2) = z by ring]

private lemma pullback_mul_KC_eq {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {g : Sp2C} (hg : g ∈ G) {m : Sp2C} (hm : m ∈ KC) :
    f ((g * m : Sp2C) : Sp2C ⧸ B) = f (g : Sp2C ⧸ B) := by
  let Ω : Set Sp2C := (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) ⁻¹' (MulAction.orbit G originX)
  let F : Sp2C → ℂ := fun h ↦ f (h : Sp2C ⧸ B)
  have hF_mdiff : MDifferentiableOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) F Ω :=
    hf.comp mdifferentiable_quotientB_mk.mdifferentiableOn (subset_refl _)
  have hF_B : ∀ (h : Sp2C) {b : Sp2C}, b ∈ B → F (h * b) = F h := fun h {b} hb ↦ by
    dsimp only [F]; congr 1; refine QuotientGroup.eq.mpr ?_
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact B.inv_mem hb
  have hKC_in_K : ∀ n ∈ KC, (g * n ∈ Ω) ∧ ∃ k : ↥K, F (g * n) = F (g * k.1) := by
    intro n hn; rw [KC_eq_kCHom_range] at hn
    obtain ⟨u, huK, b, ⟨_, hbB⟩, rfl⟩ := exists_K_mul_kCHom_range_inf_B n hn
    have hgu_orb : ((g * u : Sp2C) : Sp2C ⧸ B) ∈ MulAction.orbit G originX :=
      ⟨⟨g * u, G.mul_mem hg (K_le_G huK)⟩, smul_originX (g * u)⟩
    have hmk_eq : ((g * (u * b) : Sp2C) : Sp2C ⧸ B) = ((g * u : Sp2C) : Sp2C ⧸ B) := by
      rw [← mul_assoc]; refine QuotientGroup.eq.mpr ?_
      rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact B.inv_mem hbB
    exact ⟨show ((g * (u * b) : Sp2C) : Sp2C ⧸ B) ∈ MulAction.orbit G originX from
      hmk_eq ▸ hgu_orb, ⟨u, huK⟩, by rw [← mul_assoc, hF_B (g * u) hbB]⟩
  have hK_bdd : Bornology.IsBounded (Set.range (fun k : ↥K ↦ F (g * k.1))) :=
    (isCompact_range <| hf.continuousOn.comp_continuous
      (QuotientGroup.continuous_mk.comp (continuous_const.mul continuous_subtype_val)) fun k ↦
      ⟨⟨g * k.1, G.mul_mem hg (K_le_G k.2)⟩, smul_originX (g * k.1)⟩).isBounded
  have hnil_step : ∀ {m₀ : Sp2C}, m₀ ∈ KC → ∀ {N : sp2C}, (N : Mat4) * (N : Mat4) = 0 →
      (∀ z : ℂ, ∃ n ∈ KC, (n : Mat4) = 1 + z • (N : Mat4)) →
      ∀ z : ℂ, ∀ {n : Sp2C}, n ∈ KC → (n : Mat4) = 1 + z • (N : Mat4) →
        F (g * (m₀ * n)) = F (g * m₀) := by
    intro m₀ hm₀ N hsq hNKC z n hnKC hn_mat
    let γ : ℂ → Sp2C := fun w ↦ (g * m₀) * cayleySp2CFun ((w / 2) • sp2CEquiv N)
    have hγ_eq : ∀ w : ℂ, ∃ nw ∈ KC, γ w = g * (m₀ * nw) ∧ (nw : Mat4) = 1 + w • (N : Mat4) := by
      intro w; obtain ⟨nw, hnwKC, hnw_mat⟩ := hNKC w
      refine ⟨nw, hnwKC, ?_, hnw_mat⟩
      dsimp only [γ]; rw [mul_assoc]; congr 1; apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, (cayleySp2CFun_of_sq_zero hsq w).2, hnw_mat]
    have hγ_mdiff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 10 → ℂ) γ := by
      have hlin_md : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 10 → ℂ)
          (fun w : ℂ ↦ (w / 2) • sp2CEquiv N) :=
        (((contDiff_id.div_const (2 : ℂ)).smul contDiff_const :
          ContDiff ℂ ω (fun w : ℂ ↦ (w / 2) • sp2CEquiv N)).contMDiff).mdifferentiable
          (by simp)
      have hcay : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 10 → ℂ)
          (fun w : ℂ ↦ cayleySp2CFun ((w / 2) • sp2CEquiv N)) :=
        mdifferentiableOn_univ.mp <|
          mdifferentiableOn_cayleySp2CFun.comp hlin_md.mdifferentiableOn
            fun w _ ↦ (cayleySp2CFun_of_sq_zero hsq w).1
      exact ((contMDiff_mul_left (a := g * m₀)).mdifferentiable one_ne_zero).comp hcay
    have hFγ_diff : Differentiable ℂ (F ∘ γ) := fun w ↦
      mdifferentiableAt_iff_differentiableAt.mp <|
        (mdifferentiableOn_univ.mp <| hF_mdiff.comp hγ_mdiff.mdifferentiableOn fun u _ ↦ by
          obtain ⟨nw, hnwKC, hγu, _⟩ := hγ_eq u
          rw [mem_preimage, hγu]; exact (hKC_in_K (m₀ * nw) (KC.mul_mem hm₀ hnwKC)).1) w
    have hFγ_bdd : Bornology.IsBounded (Set.range (F ∘ γ)) := by
      refine hK_bdd.subset ?_; rintro _ ⟨w, rfl⟩
      obtain ⟨nw, hnwKC, hγw, _⟩ := hγ_eq w
      obtain ⟨k, hk⟩ := (hKC_in_K (m₀ * nw) (KC.mul_mem hm₀ hnwKC)).2
      exact ⟨k, hk.symm.trans (by simp [Function.comp_apply, hγw])⟩
    have hγz : γ z = g * (m₀ * n) := by
      dsimp only [γ]; rw [mul_assoc]; congr 1; apply Subtype.ext
      rw [Submonoid.coe_mul, Submonoid.coe_mul, (cayleySp2CFun_of_sq_zero hsq z).2, hn_mat]
    simpa only [Function.comp_apply, hγz, show γ 0 = g * m₀ by simp [γ]] using
      hFγ_diff.apply_eq_apply_of_bounded hFγ_bdd z 0
  let E2_01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let E2_10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hE01_sq : E2_01 * E2_01 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2_01, Matrix.mul_apply, Fin.sum_univ_two]
  have hE10_sq : E2_10 * E2_10 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E2_10, Matrix.mul_apply, Fin.sum_univ_two]
  let N₁u : sp2C := ⟨blockDiagSymp E2_01 0,
    blockDiagSymp_mem_sp_iff.mpr ⟨by simp [E2_01, Matrix.trace_fin_two], by simp⟩⟩
  let N₁l : sp2C := ⟨blockDiagSymp E2_10 0,
    blockDiagSymp_mem_sp_iff.mpr ⟨by simp [E2_10, Matrix.trace_fin_two], by simp⟩⟩
  let N₂u : sp2C := ⟨blockDiagSymp 0 E2_01,
    blockDiagSymp_mem_sp_iff.mpr ⟨by simp, by simp [E2_01, Matrix.trace_fin_two]⟩⟩
  let N₂l : sp2C := ⟨blockDiagSymp 0 E2_10,
    blockDiagSymp_mem_sp_iff.mpr ⟨by simp, by simp [E2_10, Matrix.trace_fin_two]⟩⟩
  have hblk_u (w : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ)
      (hA : A = 1 + w • C) (hB : B = 1 + w • D) :
      blockDiagSymp A B = 1 + w • blockDiagSymp C D := by
    rw [← blockDiagSymp_one, blockDiagSymp_smul, blockDiagSymp_add, hA, hB]
  have hN₁u_mat (w : ℂ) : (kCHom (sl2Upper w, 1) : Mat4) = 1 + w • (N₁u : Mat4) := by
    rw [coe_kCHom_apply]
    exact hblk_u w _ 1 E2_01 0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper, E2_01])
      (by simp)
  have hN₁l_mat (w : ℂ) : (kCHom (sl2Lower w, 1) : Mat4) = 1 + w • (N₁l : Mat4) := by
    rw [coe_kCHom_apply]
    exact hblk_u w _ 1 E2_10 0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower, E2_10])
      (by simp)
  have hN₂u_mat (w : ℂ) : (kCHom (1, sl2Upper w) : Mat4) = 1 + w • (N₂u : Mat4) := by
    rw [coe_kCHom_apply]
    exact hblk_u w 1 _ 0 E2_01 (by simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper, E2_01])
  have hN₂l_mat (w : ℂ) : (kCHom (1, sl2Lower w) : Mat4) = 1 + w • (N₂l : Mat4) := by
    rw [coe_kCHom_apply]
    exact hblk_u w 1 _ 0 E2_10 (by simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower, E2_10])
  have hbd0 : blockDiagSymp (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
    ext i j; rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [blockDiagSymp_apply]
  have hN₁u_sq : (N₁u : Mat4) * (N₁u : Mat4) = 0 := by
    change blockDiagSymp E2_01 0 * blockDiagSymp E2_01 0 = 0
    rw [blockDiagSymp_mul, hE01_sq, mul_zero, hbd0]
  have hN₁l_sq : (N₁l : Mat4) * (N₁l : Mat4) = 0 := by
    change blockDiagSymp E2_10 0 * blockDiagSymp E2_10 0 = 0
    rw [blockDiagSymp_mul, hE10_sq, mul_zero, hbd0]
  have hN₂u_sq : (N₂u : Mat4) * (N₂u : Mat4) = 0 := by
    change blockDiagSymp 0 E2_01 * blockDiagSymp 0 E2_01 = 0
    rw [blockDiagSymp_mul, hE01_sq, mul_zero, hbd0]
  have hN₂l_sq : (N₂l : Mat4) * (N₂l : Mat4) = 0 := by
    change blockDiagSymp 0 E2_10 * blockDiagSymp 0 E2_10 = 0
    rw [blockDiagSymp_mul, hE10_sq, mul_zero, hbd0]
  have hkC_mem (p) : kCHom p ∈ KC := by rw [KC_eq_kCHom_range]; exact ⟨p, rfl⟩
  have h1u : ∀ {m₀}, m₀ ∈ KC → ∀ w, F (g * (m₀ * kCHom (sl2Upper w, 1))) = F (g * m₀) :=
    fun hm₀ w ↦
      hnil_step hm₀ hN₁u_sq (fun z ↦ ⟨_, hkC_mem _, hN₁u_mat z⟩) w (hkC_mem _) (hN₁u_mat w)
  have h1l : ∀ {m₀}, m₀ ∈ KC → ∀ w, F (g * (m₀ * kCHom (sl2Lower w, 1))) = F (g * m₀) :=
    fun hm₀ w ↦
      hnil_step hm₀ hN₁l_sq (fun z ↦ ⟨_, hkC_mem _, hN₁l_mat z⟩) w (hkC_mem _) (hN₁l_mat w)
  have h2u : ∀ {m₀}, m₀ ∈ KC → ∀ w, F (g * (m₀ * kCHom (1, sl2Upper w))) = F (g * m₀) :=
    fun hm₀ w ↦
      hnil_step hm₀ hN₂u_sq (fun z ↦ ⟨_, hkC_mem _, hN₂u_mat z⟩) w (hkC_mem _) (hN₂u_mat w)
  have h2l : ∀ {m₀}, m₀ ∈ KC → ∀ w, F (g * (m₀ * kCHom (1, sl2Lower w))) = F (g * m₀) :=
    fun hm₀ w ↦
      hnil_step hm₀ hN₂l_sq (fun z ↦ ⟨_, hkC_mem _, hN₂l_mat z⟩) w (hkC_mem _) (hN₂l_mat w)
  rw [KC_eq_kCHom_range] at hm
  obtain ⟨⟨M₁, M₂⟩, rfl⟩ := hm
  obtain ⟨z₁, z₂, z₃, z₄, hM₁⟩ := sl2_eq_four_unipotents M₁
  obtain ⟨w₁, w₂, w₃, w₄, hM₂⟩ := sl2_eq_four_unipotents M₂
  have hdecomp : kCHom (M₁, M₂) =
      (((((((kCHom (sl2Lower z₁, 1) * kCHom (sl2Upper z₂, 1)) * kCHom (sl2Lower z₃, 1)) *
        kCHom (sl2Upper z₄, 1)) * kCHom (1, sl2Lower w₁)) * kCHom (1, sl2Upper w₂)) *
        kCHom (1, sl2Lower w₃)) * kCHom (1, sl2Upper w₄)) := by
    simp only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, ← hM₁, ← hM₂]
  change F (g * kCHom (M₁, M₂)) = F g
  rw [hdecomp]
  rw [h2u (KC.mul_mem (KC.mul_mem (KC.mul_mem (KC.mul_mem (KC.mul_mem (KC.mul_mem
    (hkC_mem _) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)),
    h2l (KC.mul_mem (KC.mul_mem (KC.mul_mem (KC.mul_mem (KC.mul_mem
    (hkC_mem _) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)),
    h2u (KC.mul_mem (KC.mul_mem (KC.mul_mem (KC.mul_mem
    (hkC_mem _) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)),
    h2l (KC.mul_mem (KC.mul_mem (KC.mul_mem (hkC_mem _) (hkC_mem _)) (hkC_mem _)) (hkC_mem _)),
    h1u (KC.mul_mem (KC.mul_mem (hkC_mem _) (hkC_mem _)) (hkC_mem _)),
    h1l (KC.mul_mem (hkC_mem _) (hkC_mem _)),
    h1u (hkC_mem _)]
  simpa using h1l KC.one_mem z₁

/-! ### Step 2: Infinitesimal vanishing on `kAlg` and `bAlg` at every `g ∈ G` -/

private noncomputable def localPsi (f : Sp2C ⧸ B → ℂ) (h : Sp2C) (u : Fin 10 → ℂ) : ℂ :=
  f ((h * cayleySp2CFun u : Sp2C) : Sp2C ⧸ B)

private noncomputable def lieDerivPullback (f : Sp2C ⧸ B → ℂ) (h : Sp2C) : sp2C →ₗ[ℂ] ℂ :=
  (fderiv ℂ (localPsi f h) 0).toLinearMap.comp sp2CEquiv.toLinearMap

private lemma contDiffAt_localPsi {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {h : Sp2C} (hh : (h : Sp2C ⧸ B) ∈ MulAction.orbit G originX) :
    ContDiffAt ℂ ω (localPsi f h) 0 := by
  let Ω : Set Sp2C := (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) ⁻¹' (MulAction.orbit G originX)
  have hΩ_open : IsOpen Ω := isOpen_orbitG.preimage QuotientGroup.continuous_mk
  have hF_cm : ContMDiffOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : Sp2C ↦ f (x : Sp2C ⧸ B)) Ω :=
    (hf.comp mdifferentiable_quotientB_mk.mdifferentiableOn (subset_refl _)).contMDiffOn hΩ_open
  let V : Set (Fin 10 → ℂ) := cayleyOpenSp2C ∩ (fun u ↦ h * cayleySp2CFun u) ⁻¹' Ω
  have hmul_cm : ContMDiffOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, Fin 10 → ℂ) ω
      (fun u : Fin 10 → ℂ ↦ h * cayleySp2CFun u) cayleyOpenSp2C :=
    (contMDiff_mul_left (a := h)).comp_contMDiffOn (contMDiffOn_cayleySp2CFun ω)
  have hV_open : IsOpen V :=
    hmul_cm.continuousOn.isOpen_inter_preimage isOpen_cayleyOpenSp2C hΩ_open
  have h0V : (0 : Fin 10 → ℂ) ∈ V :=
    ⟨zero_mem_cayleyOpenSp2C, by simpa [Ω] using hh⟩
  have hcomp : ContMDiffOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) ω (localPsi f h) V :=
    hF_cm.comp (hmul_cm.mono inter_subset_left) inter_subset_right
  exact (contMDiffOn_iff_contDiffOn.mp hcomp).contDiffAt (hV_open.mem_nhds h0V)

private lemma hasDerivAt_localPsi_line {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {h : Sp2C} (hh : (h : Sp2C ⧸ B) ∈ MulAction.orbit G originX) (X : sp2C) :
    HasDerivAt (fun t : ℂ ↦ localPsi f h (t • sp2CEquiv X)) (lieDerivPullback f h X) 0 := by
  have hd : DifferentiableAt ℂ (localPsi f h) 0 :=
    (contDiffAt_localPsi hf hh).differentiableAt (by simp)
  have hsm : HasDerivAt (fun t : ℂ ↦ t • sp2CEquiv X) (sp2CEquiv X) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (sp2CEquiv X)
  have hd0 : HasFDerivAt (localPsi f h) (fderiv ℂ (localPsi f h) 0) ((0 : ℂ) • sp2CEquiv X) := by
    rw [zero_smul]; exact hd.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) hd0 hsm

private lemma det_one_add_eq_det_one_sub_fin2 {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    (1 + A).det = (1 - A).det := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    ↓reduceIte, zero_ne_one, one_ne_zero, zero_add, zero_sub]
  linear_combination 2 * htr

private lemma cayleyMat_mem_KC_of_mem_kAlg {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hAtr : A.trace = 0) (hBtr : B.trace = 0)
    (hAdet : (1 - A).det ≠ 0) (hBdet : (1 - B).det ≠ 0)
    (hXdet : (1 - blockDiagSymp A B).det ≠ 0) :
    (⟨cayleyMat (blockDiagSymp A B),
      cayleyMat_mem_Sp2C (X := ⟨blockDiagSymp A B,
        blockDiagSymp_mem_sp_iff.mpr ⟨hAtr, hBtr⟩⟩) hXdet⟩ : Sp2C) ∈ KC := by
  let cA : Matrix (Fin 2) (Fin 2) ℂ := (1 + A) * (1 - A)⁻¹
  let cB : Matrix (Fin 2) (Fin 2) ℂ := (1 + B) * (1 - B)⁻¹
  have hcA_det : cA.det = 1 := by
    dsimp only [cA]
    rw [Matrix.det_mul, det_one_add_eq_det_one_sub_fin2 hAtr,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hAdet]
  have hcB_det : cB.det = 1 := by
    dsimp only [cB]
    rw [Matrix.det_mul, det_one_add_eq_det_one_sub_fin2 hBtr,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hBdet]
  have hinv_eq : (1 - blockDiagSymp A B)⁻¹ = blockDiagSymp (1 - A)⁻¹ (1 - B)⁻¹ := by
    have hmul : (1 - blockDiagSymp A B) * blockDiagSymp (1 - A)⁻¹ (1 - B)⁻¹ = 1 := by
      have hsub : 1 - blockDiagSymp A B = blockDiagSymp (1 - A) (1 - B) := by
        rw [← blockDiagSymp_one, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
        have hnA : -(blockDiagSymp A B) = blockDiagSymp (-A) (-B) := by
          simpa using blockDiagSymp_smul (-1 : ℂ) A B
        rw [hnA, blockDiagSymp_add]
      rw [hsub, blockDiagSymp_mul, Matrix.mul_nonsing_inv _ hAdet.isUnit,
        Matrix.mul_nonsing_inv _ hBdet.isUnit, blockDiagSymp_one]
    calc (1 - blockDiagSymp A B)⁻¹
        = (1 - blockDiagSymp A B)⁻¹ *
            ((1 - blockDiagSymp A B) * blockDiagSymp (1 - A)⁻¹ (1 - B)⁻¹) := by
          rw [hmul, Matrix.mul_one]
      _ = blockDiagSymp (1 - A)⁻¹ (1 - B)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXdet.isUnit, Matrix.one_mul]
  rw [KC_eq_kCHom_range]
  refine ⟨(⟨cA, hcA_det⟩, ⟨cB, hcB_det⟩), ?_⟩
  apply Subtype.ext
  rw [coe_kCHom_apply]
  change blockDiagSymp cA cB = cayleyMat (blockDiagSymp A B)
  rw [cayleyMat_def, hinv_eq, ← blockDiagSymp_one, blockDiagSymp_add, blockDiagSymp_mul]

private lemma lieDerivPullback_eq_zero_of_mem_bAlg {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {h : Sp2C} (hh : (h : Sp2C ⧸ B) ∈ MulAction.orbit G originX)
    {X : sp2C} (hX : X ∈ bAlg) :
    lieDerivPullback f h X = 0 := by
  have hd := hasDerivAt_localPsi_line hf hh X
  have hev : (fun t : ℂ ↦ localPsi f h (t • sp2CEquiv X)) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ f (h : Sp2C ⧸ B) := by
    have hcont : Continuous (fun t : ℂ ↦ t • sp2CEquiv X) := continuous_id.smul continuous_const
    have hopen : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t • sp2CEquiv X ∈ cayleyOpenSp2C :=
      hcont.continuousAt.preimage_mem_nhds
        (isOpen_cayleyOpenSp2C.mem_nhds (by rw [zero_smul]; exact zero_mem_cayleyOpenSp2C))
    filter_upwards [hopen] with t ht
    have hdet : (1 - ((t • X : sp2C) : Mat4)).det ≠ 0 := by
      have hm := mem_cayleyOpenSp2C_iff.mp ht
      rwa [← map_smul, LinearEquiv.symm_apply_apply] at hm
    have hcB := cayleyMat_mem_B (bAlg.smul_mem t hX) hdet
    have hc_eq : cayleySp2CFun (t • sp2CEquiv X) =
        ⟨cayleyMat ((t • X : sp2C) : Mat4), cayleyMat_mem_Sp2C hdet⟩ := by
      apply Subtype.ext
      rw [coe_cayleySp2CFun ht, ← map_smul, LinearEquiv.symm_apply_apply]
    dsimp only [localPsi]; rw [hc_eq]; congr 1
    refine QuotientGroup.eq.mpr ?_
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact B.inv_mem hcB
  exact hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const (0 : ℂ) _))

private lemma lieDerivPullback_eq_zero_of_mem_kAlg {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {g : Sp2C} (hg : g ∈ G) {X : sp2C} (hX : X ∈ kAlg) :
    lieDerivPullback f g X = 0 := by
  have hg_orb : (g : Sp2C ⧸ B) ∈ MulAction.orbit G originX := ⟨⟨g, hg⟩, smul_originX g⟩
  have hd := hasDerivAt_localPsi_line hf hg_orb X
  obtain ⟨A, B_mat, hAtr, hBtr, hXeq⟩ := mem_kAlg_iff_blocks.mp hX
  have hcont_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
      ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), (1 - t • M).det ≠ 0 := by
    have hc : Continuous (fun t : ℂ ↦ (1 - t • M).det) := by
      simp_rw [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]
      exact ((continuous_const.sub (continuous_id.mul continuous_const)).mul
        (continuous_const.sub (continuous_id.mul continuous_const))).sub
        ((continuous_const.sub (continuous_id.mul continuous_const)).mul
        (continuous_const.sub (continuous_id.mul continuous_const)))
    exact hc.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (by simp))
  have hev : (fun t : ℂ ↦ localPsi f g (t • sp2CEquiv X)) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ f (g : Sp2C ⧸ B) := by
    have hopenX : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), t • sp2CEquiv X ∈ cayleyOpenSp2C :=
      (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_cayleyOpenSp2C.mem_nhds (by simp))
    filter_upwards [hopenX, hcont_det A, hcont_det B_mat] with t ht hAt hBt
    have hdet : (1 - ((t • X : sp2C) : Mat4)).det ≠ 0 := by
      have hm := mem_cayleyOpenSp2C_iff.mp ht
      rwa [← map_smul, LinearEquiv.symm_apply_apply] at hm
    have htAtr : (t • A).trace = 0 := by rw [Matrix.trace_smul, hAtr, smul_zero]
    have htBtr : (t • B_mat).trace = 0 := by rw [Matrix.trace_smul, hBtr, smul_zero]
    have htXeq : ((t • X : sp2C) : Mat4) = blockDiagSymp (t • A) (t • B_mat) := by
      change t • (X : Mat4) = _; rw [hXeq, blockDiagSymp_smul]
    have hdet_blk : (1 - blockDiagSymp (t • A) (t • B_mat)).det ≠ 0 := by rwa [← htXeq]
    have hcKC := cayleyMat_mem_KC_of_mem_kAlg htAtr htBtr hAt hBt hdet_blk
    have hc_eq : cayleySp2CFun (t • sp2CEquiv X) =
        ⟨cayleyMat (blockDiagSymp (t • A) (t • B_mat)),
          cayleyMat_mem_Sp2C (X := ⟨blockDiagSymp (t • A) (t • B_mat),
            blockDiagSymp_mem_sp_iff.mpr ⟨htAtr, htBtr⟩⟩) hdet_blk⟩ := by
      apply Subtype.ext
      rw [coe_cayleySp2CFun ht, ← map_smul, LinearEquiv.symm_apply_apply]
      exact congrArg cayleyMat htXeq
    dsimp only [localPsi]; rw [hc_eq]
    exact pullback_mul_KC_eq hf hg hcKC
  exact hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const (0 : ℂ) _))

private lemma exists_alpha_beta_lieDerivPullback {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX)) :
    ∃ α β : Sp2C → ℂ, ∀ {g : Sp2C}, g ∈ G → ∀ X : sp2C,
      lieDerivPullback f g X =
        α g * (X : Mat4) (.inl 0) (.inl 1) + β g * (X : Mat4) (.inl 0) (.inr 1) := by
  let hsp (M : Mat4)
      (h12 : ∀ i j, M (.inl i) (.inr j) = M (.inl j) (.inr i))
      (h21 : ∀ i j, M (.inr i) (.inl j) = M (.inr j) (.inl i))
      (hd : ∀ i j, M (.inr i) (.inr j) = -M (.inl j) (.inl i)) : sp2C :=
    ⟨M, (Matrix.mem_symplecticLieAlgebra_iff M).mpr ⟨h12, h21, hd⟩⟩
  let H₁ : sp2C := hsp (Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 0) 1)
    (fun i j ↦ by simp) (fun i j ↦ by simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  let H₂ : sp2C := hsp (Matrix.single (.inl 1) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 1) 1)
    (fun i j ↦ by simp) (fun i j ↦ by simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  let E₁ : sp2C := hsp (Matrix.single (.inl 0) (.inr 0) 1)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i j ↦ by simp) (fun i j ↦ by simp)
  let E₂ : sp2C := hsp (Matrix.single (.inl 1) (.inr 1) 1)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun i j ↦ by simp) (fun i j ↦ by simp)
  refine ⟨fun g ↦ lieDerivPullback f g ⁅E₁, negRootW₃⁆,
    fun g ↦ -lieDerivPullback f g ⁅E₁, negRootW₁⁆, fun {g} hg X ↦ ?_⟩
  have hg_orb : (g : Sp2C ⧸ B) ∈ MulAction.orbit G originX := ⟨⟨g, hg⟩, smul_originX g⟩
  have hH₁ : lieDerivPullback f g H₁ = 0 := lieDerivPullback_eq_zero_of_mem_bAlg hf hg_orb
    (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [H₁, hsp]))
  have hH₂ : lieDerivPullback f g H₂ = 0 := lieDerivPullback_eq_zero_of_mem_bAlg hf hg_orb
    (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [H₂, hsp]))
  have hW₁ : lieDerivPullback f g negRootW₁ = 0 := lieDerivPullback_eq_zero_of_mem_bAlg hf hg_orb
    (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coe_negRootW₁]))
  have hW₂ : lieDerivPullback f g negRootW₂ = 0 := lieDerivPullback_eq_zero_of_mem_bAlg hf hg_orb
    (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coe_negRootW₂]))
  have hW₃ : lieDerivPullback f g negRootW₃ = 0 := lieDerivPullback_eq_zero_of_mem_bAlg hf hg_orb
    (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coe_negRootW₃]))
  have hW₄ : lieDerivPullback f g negRootW₄ = 0 := lieDerivPullback_eq_zero_of_mem_bAlg hf hg_orb
    (mem_bAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coe_negRootW₄]))
  have hE₁ : lieDerivPullback f g E₁ = 0 := lieDerivPullback_eq_zero_of_mem_kAlg hf hg
    (mem_kAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [E₁, hsp]))
  have hE₂ : lieDerivPullback f g E₂ = 0 := lieDerivPullback_eq_zero_of_mem_kAlg hf hg
    (mem_kAlg_iff.mpr (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [E₂, hsp]))
  have hEW₃_mat : ((⁅E₁, negRootW₃⁆ : sp2C) : Mat4) =
      Matrix.single (.inl 0) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 0) 1 := by
    ext i j
    change ((E₁ : Mat4) * (negRootW₃ : Mat4) - (negRootW₃ : Mat4) * (E₁ : Mat4)) i j = _
    have hE1 : (E₁ : Mat4) = Matrix.single (.inl 0) (.inr 0) 1 := rfl
    rw [hE1, coe_negRootW₃]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.single_apply]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> norm_num
  have hEW₁_mat : ((⁅E₁, negRootW₁⁆ : sp2C) : Mat4) =
      -(Matrix.single (.inl 0) (.inr 1) 1 + Matrix.single (.inl 1) (.inr 0) 1) := by
    ext i j
    change ((E₁ : Mat4) * (negRootW₁ : Mat4) - (negRootW₁ : Mat4) * (E₁ : Mat4)) i j = _
    have hE1 : (E₁ : Mat4) = Matrix.single (.inl 0) (.inr 0) 1 := rfl
    rw [hE1, coe_negRootW₁]
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.single_apply]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;> norm_num
  have hXeq : X =
      X.1 (.inl 0) (.inl 0) • H₁ + X.1 (.inl 1) (.inl 1) • H₂ +
        X.1 (.inl 1) (.inl 0) • negRootW₁ + X.1 (.inr 0) (.inl 0) • negRootW₂ +
        X.1 (.inr 0) (.inl 1) • negRootW₃ + X.1 (.inr 1) (.inl 1) • negRootW₄ +
        X.1 (.inl 0) (.inr 0) • E₁ + X.1 (.inl 1) (.inr 1) • E₂ +
        X.1 (.inl 0) (.inl 1) • ⁅E₁, negRootW₃⁆ -
        X.1 (.inl 0) (.inr 1) • ⁅E₁, negRootW₁⁆ := by
    obtain ⟨h12, h21, hd⟩ := (Matrix.mem_symplecticLieAlgebra_iff X.1).mp X.2
    apply Subtype.ext; ext i j
    change (X : Mat4) i j =
      (X.1 (.inl 0) (.inl 0) • H₁.1 + X.1 (.inl 1) (.inl 1) • H₂.1 +
        X.1 (.inl 1) (.inl 0) • negRootW₁.1 + X.1 (.inr 0) (.inl 0) • negRootW₂.1 +
        X.1 (.inr 0) (.inl 1) • negRootW₃.1 + X.1 (.inr 1) (.inl 1) • negRootW₄.1 +
        X.1 (.inl 0) (.inr 0) • E₁.1 + X.1 (.inl 1) (.inr 1) • E₂.1 +
        X.1 (.inl 0) (.inl 1) • ((⁅E₁, negRootW₃⁆ : sp2C) : Mat4) -
        X.1 (.inl 0) (.inr 1) • ((⁅E₁, negRootW₁⁆ : sp2C) : Mat4)) i j
    have hH₁' : H₁.1 = Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 0) 1 := rfl
    have hH₂' : H₂.1 = Matrix.single (.inl 1) (.inl 1) 1 - Matrix.single (.inr 1) (.inr 1) 1 := rfl
    have hE₁' : E₁.1 = Matrix.single (.inl 0) (.inr 0) 1 := rfl
    have hE₂' : E₂.1 = Matrix.single (.inl 1) (.inr 1) 1 := rfl
    rw [hEW₃_mat, hEW₁_mat, hH₁', hH₂', hE₁', hE₂',
      coe_negRootW₁, coe_negRootW₂, coe_negRootW₃, coe_negRootW₄]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, Matrix.single_apply]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [h12 1 0, h21 1 0, hd 0 0, hd 0 1, hd 1 0, hd 1 1]
  conv_lhs => rw [hXeq]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hH₁, hH₂, hW₁, hW₂, hW₃, hW₄, hE₁, hE₂,
    mul_zero, add_zero, zero_add]; ring

/-! ### Step 3: Vanishing of `lieDerivPullback` via single-element `K`-conjugation -/

private lemma conj_cayleyMat_eq (k : Sp2C) (M : Mat4) (hdet : (1 - M).det ≠ 0) :
    (k : Mat4) * cayleyMat M * ((k⁻¹ : Sp2C) : Mat4) =
      cayleyMat ((k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4)) := by
  have hkm : ((k : Mat4) * ((k⁻¹ : Sp2C) : Mat4)) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have hmk : (((k⁻¹ : Sp2C) : Mat4) * (k : Mat4)) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  have hsub : 1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4) =
      (k : Mat4) * (1 - M) * ((k⁻¹ : Sp2C) : Mat4) := by
    calc 1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4)
        = (k : Mat4) * 1 * ((k⁻¹ : Sp2C) : Mat4) - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4) := by
          rw [Matrix.mul_one, hkm]
      _ = (k : Mat4) * (1 - M) * ((k⁻¹ : Sp2C) : Mat4) := by noncomm_ring
  have hadd : 1 + (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4) =
      (k : Mat4) * (1 + M) * ((k⁻¹ : Sp2C) : Mat4) := by
    calc 1 + (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4)
        = (k : Mat4) * 1 * ((k⁻¹ : Sp2C) : Mat4) + (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4) := by
          rw [Matrix.mul_one, hkm]
      _ = (k : Mat4) * (1 + M) * ((k⁻¹ : Sp2C) : Mat4) := by noncomm_ring
  have hinv : (1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4))⁻¹ =
      (k : Mat4) * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4) := by
    have hdet_conj : (1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4)).det ≠ 0 := by
      rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm ((k : Mat4).det) ((1 - M).det),
        ← Matrix.det_mul, hkm, Matrix.det_one, one_mul]
      exact hdet
    have hmul : (1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4)) *
        ((k : Mat4) * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4)) = 1 := by
      rw [hsub]
      calc ((k : Mat4) * (1 - M) * ((k⁻¹ : Sp2C) : Mat4)) *
            ((k : Mat4) * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4))
          = (k : Mat4) * (1 - M) * ((((k⁻¹ : Sp2C) : Mat4) * (k : Mat4)) *
              (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4)) := by noncomm_ring
        _ = (k : Mat4) * ((1 - M) * (1 - M)⁻¹) * ((k⁻¹ : Sp2C) : Mat4) := by
            rw [hmk, one_mul]; noncomm_ring
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.mul_one, hkm]
    calc (1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4))⁻¹
        = (1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4))⁻¹ *
            ((1 - (k : Mat4) * M * ((k⁻¹ : Sp2C) : Mat4)) *
              ((k : Mat4) * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4))) := by rw [hmul, mul_one]
      _ = (k : Mat4) * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_conj.isUnit, one_mul]
  rw [cayleyMat_def, cayleyMat_def, hadd, hinv]
  calc (k : Mat4) * ((1 + M) * (1 - M)⁻¹) * ((k⁻¹ : Sp2C) : Mat4)
      = (k : Mat4) * (1 + M) * 1 * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4) := by
        rw [Matrix.mul_one]; noncomm_ring
    _ = ((k : Mat4) * (1 + M) * ((k⁻¹ : Sp2C) : Mat4)) *
          ((k : Mat4) * (1 - M)⁻¹ * ((k⁻¹ : Sp2C) : Mat4)) := by
        rw [← hmk]; noncomm_ring

private lemma lieDerivPullback_eq_zero_of_mem_G {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {g : Sp2C} (hg : g ∈ G) (X : sp2C) :
    lieDerivPullback f g X = 0 := by
  obtain ⟨α, β, hαβ⟩ := exists_alpha_beta_lieDerivPullback hf
  let J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hJ2_su : J2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, by rw [Matrix.det_fin_two_of]; ring⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J2, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  let k₀ : Sp2C := ⟨blockDiagSymp J2 1,
    blockDiagSymp_mem_symplecticGroup_iff.mpr ⟨(Matrix.mem_specialUnitaryGroup_iff.mp hJ2_su).2,
      Matrix.det_one⟩⟩
  have hk₀_K : k₀ ∈ K := mem_K_iff_blocks.mpr ⟨⟨J2, hJ2_su⟩, 1, rfl⟩
  have hk₀_G : k₀ ∈ G := K_le_G hk₀_K
  have hk₀_KC : k₀ ∈ KC := K_le_KC hk₀_K
  have hk_inv : ((k₀⁻¹ : Sp2C) : Mat4) = blockDiagSymp J2ᴴ 1 := by
    have hunit : (k₀ : Mat4) * blockDiagSymp J2ᴴ 1 = 1 := by
      have hJ : J2 * J2ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hJ2_su.1
      change blockDiagSymp J2 1 * blockDiagSymp J2ᴴ 1 = 1
      rw [blockDiagSymp_mul, hJ, mul_one, blockDiagSymp_one]
    have hkm : ((k₀⁻¹ : Sp2C) : Mat4) * (k₀ : Mat4) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    calc ((k₀⁻¹ : Sp2C) : Mat4)
        = ((k₀⁻¹ : Sp2C) : Mat4) * ((k₀ : Mat4) * blockDiagSymp J2ᴴ 1) := by rw [hunit, mul_one]
      _ = blockDiagSymp J2ᴴ 1 := by rw [← Matrix.mul_assoc, hkm, one_mul]
  have hconj_deriv : ∀ {h : Sp2C}, h ∈ G → ∀ w : Fin 10 → ℝ,
      lieDerivPullback f (h * k₀) (gRealSp2C w) =
        lieDerivPullback f h (sympAd k₀ (gRealSp2C w)) := by
    intro h hh w
    let W : sp2C := gRealSp2C w
    let Wc : sp2C := sympAd k₀ W
    have hh_orb : (h : Sp2C ⧸ B) ∈ MulAction.orbit G originX := ⟨⟨h, hh⟩, smul_originX h⟩
    have hhk_G : h * k₀ ∈ G := G.mul_mem hh hk₀_G
    have hhk_orb : ((h * k₀ : Sp2C) : Sp2C ⧸ B) ∈ MulAction.orbit G originX :=
      ⟨⟨h * k₀, hhk_G⟩, smul_originX (h * k₀)⟩
    have hdL := (hasDerivAt_localPsi_line hf hhk_orb W).comp_ofReal (z := (0 : ℝ))
    have hdR := (hasDerivAt_localPsi_line hf hh_orb Wc).comp_ofReal (z := (0 : ℝ))
    have hev : (fun t : ℝ ↦ localPsi f (h * k₀) ((t : ℂ) • sp2CEquiv W)) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ localPsi f h ((t : ℂ) • sp2CEquiv Wc) := by
      have hopen1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t : ℂ) • sp2CEquiv W ∈ cayleyOpenSp2C :=
        (Complex.continuous_ofReal.smul continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_cayleyOpenSp2C.mem_nhds (by simp))
      have hopen2 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (t : ℂ) • sp2CEquiv Wc ∈ cayleyOpenSp2C :=
        (Complex.continuous_ofReal.smul continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_cayleyOpenSp2C.mem_nhds (by simp))
      filter_upwards [hopen1, hopen2] with t ht1 ht2
      have hdet1 : (1 - ((t : ℂ) • (W : Mat4))).det ≠ 0 := by
        have hm := mem_cayleyOpenSp2C_iff.mp ht1
        rwa [← map_smul, LinearEquiv.symm_apply_apply] at hm
      have hreal : (RestrictScalars.addEquiv ℝ ℂ sp2C).symm ((t : ℂ) • W) ∈ gReal := by
        have hsw : (gRealSp2C (t • w) : sp2C) = (t : ℂ) • W := Subtype.ext (gRealMatLocal_smul t w)
        rw [← hsw]
        exact gRealMatLocal_mem_gReal (t • w)
      have hc_eq : cayleySp2CFun ((t : ℂ) • sp2CEquiv W) =
          ⟨cayleyMat (((t : ℂ) • W : sp2C) : Mat4), cayleyMat_mem_Sp2C hdet1⟩ := by
        apply Subtype.ext
        rw [coe_cayleySp2CFun ht1, ← map_smul, LinearEquiv.symm_apply_apply]
      have hcG : cayleySp2CFun ((t : ℂ) • sp2CEquiv W) ∈ G := by
        rw [hc_eq]
        exact cayleyMat_mem_G hreal hdet1
      have hconj_sp : k₀ * cayleySp2CFun ((t : ℂ) • sp2CEquiv W) * k₀⁻¹ =
          cayleySp2CFun ((t : ℂ) • sp2CEquiv Wc) := by
        apply Subtype.ext
        rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_cayleySp2CFun ht1, coe_cayleySp2CFun ht2,
          ← map_smul, ← map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        change (k₀ : Mat4) * cayleyMat ((t : ℂ) • (W : Mat4)) * ((k₀⁻¹ : Sp2C) : Mat4) =
          cayleyMat ((t : ℂ) • (Wc : Mat4))
        rw [conj_cayleyMat_eq k₀ ((t : ℂ) • (W : Mat4)) hdet1]
        congr 1; rw [Matrix.mul_smul, Matrix.smul_mul, coe_sympAd_apply]
      have hG_conj : h * (k₀ * cayleySp2CFun ((t : ℂ) • sp2CEquiv W) * k₀⁻¹) ∈ G :=
        G.mul_mem hh (G.mul_mem (G.mul_mem hk₀_G hcG) (G.inv_mem hk₀_G))
      have hpull := pullback_mul_KC_eq hf hG_conj hk₀_KC
      dsimp only [localPsi]; rw [← hconj_sp]
      calc f (((h * k₀ * cayleySp2CFun ((t : ℂ) • sp2CEquiv W) : Sp2C) : Sp2C ⧸ B))
          = f (((h * (k₀ * cayleySp2CFun ((t : ℂ) • sp2CEquiv W) * k₀⁻¹) * k₀ : Sp2C) :
              Sp2C ⧸ B)) := by
            simp only [mul_assoc, inv_mul_cancel, mul_one]
        _ = f (((h * (k₀ * cayleySp2CFun ((t : ℂ) • sp2CEquiv W) * k₀⁻¹) : Sp2C) :
              Sp2C ⧸ B)) := hpull
    exact hdL.deriv.symm.trans (hev.deriv_eq.trans hdR.deriv)
  have hvanish : ∀ (i₁ i₂ : Fin 10) (W : sp2C),
      gRealSp2C (Pi.single i₁ 1) + Complex.I • gRealSp2C (Pi.single i₂ 1) = (2 : ℂ) • W →
      (W : Mat4) (.inl 0) (.inl 1) = 0 → (W : Mat4) (.inl 0) (.inr 1) = 0 →
      α g * ((sympAd k₀ W : sp2C) : Mat4) (.inl 0) (.inl 1) +
        β g * ((sympAd k₀ W : sp2C) : Mat4) (.inl 0) (.inr 1) = 0 := by
    intro i₁ i₂ W hsum h01 h03
    have hL : lieDerivPullback f (g * k₀) (gRealSp2C (Pi.single i₁ 1)) +
        Complex.I * lieDerivPullback f (g * k₀) (gRealSp2C (Pi.single i₂ 1)) = 0 := by
      calc _ = lieDerivPullback f (g * k₀) ((2 : ℂ) • W) := by
            rw [← hsum, map_add, map_smul, smul_eq_mul]
        _ = (2 : ℂ) * (α (g * k₀) * (W : Mat4) (.inl 0) (.inl 1) +
              β (g * k₀) * (W : Mat4) (.inl 0) (.inr 1)) := by
            rw [map_smul, smul_eq_mul, hαβ (G.mul_mem hg hk₀_G)]
        _ = 0 := by rw [h01, h03, mul_zero, mul_zero, add_zero, mul_zero]
    have hR : lieDerivPullback f g (sympAd k₀ (gRealSp2C (Pi.single i₁ 1))) +
        Complex.I * lieDerivPullback f g (sympAd k₀ (gRealSp2C (Pi.single i₂ 1))) =
        2 * (α g * ((sympAd k₀ W : sp2C) : Mat4) (.inl 0) (.inl 1) +
          β g * ((sympAd k₀ W : sp2C) : Mat4) (.inl 0) (.inr 1)) := by
      calc _ = lieDerivPullback f g (sympAd k₀ ((2 : ℂ) • W)) := by
            rw [← hsum, map_add, map_smul, map_add, map_smul, smul_eq_mul]
        _ = 2 * lieDerivPullback f g (sympAd k₀ W) := by rw [map_smul, map_smul, smul_eq_mul]
        _ = _ := by rw [hαβ hg]
    have hc1 := hconj_deriv hg (Pi.single i₁ 1)
    have hc2 := hconj_deriv hg (Pi.single i₂ 1)
    rw [hc1, hc2, hR] at hL
    linear_combination hL / 2
  have hβ_eq := hvanish 2 3 negRootW₁ (by
    apply Subtype.ext; ext i j
    change (gRealMatLocal (Pi.single 2 1) + Complex.I • gRealMatLocal (Pi.single 3 1)) i j =
      ((2 : ℂ) • (negRootW₁ : Mat4)) i j
    rw [coe_negRootW₁]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [gRealMatLocal] <;> ring) (by simp [coe_negRootW₁]) (by simp [coe_negRootW₁])
  have hα_eq := hvanish 8 9 negRootW₃ (by
    apply Subtype.ext; ext i j
    change (gRealMatLocal (Pi.single 8 1) + Complex.I • gRealMatLocal (Pi.single 9 1)) i j =
      ((2 : ℂ) • (negRootW₃ : Mat4)) i j
    rw [coe_negRootW₃]
    rcases i with a | a <;> rcases j with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [gRealMatLocal] <;> ring) (by simp [coe_negRootW₃]) (by simp [coe_negRootW₃])
  have hw1 : ((sympAd k₀ negRootW₁ : sp2C) : Mat4) (.inl 0) (.inl 1) = 0 ∧
      ((sympAd k₀ negRootW₁ : sp2C) : Mat4) (.inl 0) (.inr 1) = -1 := by
    rw [coe_sympAd_apply, coe_negRootW₁, hk_inv]
    let M₁ : Mat4 := blockDiagSymp J2 1 *
      (Matrix.single (.inl 1) (.inl 0) 1 - Matrix.single (.inr 0) (.inr 1) 1) * blockDiagSymp J2ᴴ 1
    change M₁ (.inl 0) (.inl 1) = 0 ∧ M₁ (.inl 0) (.inr 1) = -1
    simp only [M₁, Matrix.mul_apply, Matrix.sub_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      blockDiagSymp_apply, Matrix.single_apply, J2, Matrix.conjTranspose_apply, Matrix.of_apply]
    constructor <;> norm_num
  have hw3 : ((sympAd k₀ negRootW₃ : sp2C) : Mat4) (.inl 0) (.inl 1) = 1 ∧
      ((sympAd k₀ negRootW₃ : sp2C) : Mat4) (.inl 0) (.inr 1) = 0 := by
    rw [coe_sympAd_apply, coe_negRootW₃, hk_inv]
    let M₃ : Mat4 := blockDiagSymp J2 1 *
      (Matrix.single (.inr 0) (.inl 1) 1 + Matrix.single (.inr 1) (.inl 0) 1) * blockDiagSymp J2ᴴ 1
    change M₃ (.inl 0) (.inl 1) = 1 ∧ M₃ (.inl 0) (.inr 1) = 0
    simp only [M₃, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      blockDiagSymp_apply, Matrix.single_apply, J2, Matrix.conjTranspose_apply, Matrix.of_apply]
    constructor <;> norm_num
  rw [hw1.1, hw1.2, mul_zero, zero_add] at hβ_eq
  rw [hw3.1, hw3.2, mul_one, mul_zero, add_zero] at hα_eq
  have hβ : β g = 0 := by linear_combination -hβ_eq
  rw [hαβ hg, hα_eq, hβ, zero_mul, zero_mul, add_zero]

/-! ### Step 4: Local constancy on `G` and constancy on `MulAction.orbit G originX` -/

private lemma fderiv_localPsi_eq_zero {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {g : Sp2C} (hg : g ∈ G) :
    fderiv ℂ (localPsi f g) 0 = 0 := by
  ext v
  have h := lieDerivPullback_eq_zero_of_mem_G hf hg (sp2CEquiv.symm v)
  simpa [lieDerivPullback, LinearEquiv.apply_symm_apply] using h

private lemma isLocallyConstant_pullback_G {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX)) :
    IsLocallyConstant (fun g : ↥G ↦ f ((g : Sp2C) : Sp2C ⧸ B)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let φ : (Fin 10 → ℝ) → ℂ := fun u ↦ f (((g.1 * (cayleyGFun u : Sp2C) : Sp2C) : Sp2C ⧸ B))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (isOpen_cayleyOpenG.mem_nhds zero_mem_cayleyOpenG)
  let B₀ : Set (Fin 10 → ℝ) := Metric.ball 0 r
  have hφ_cd : ContDiffOn ℝ ω φ B₀ := by
    let Ω : Set Sp2C := (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) ⁻¹' (MulAction.orbit G originX)
    have hΩ_open : IsOpen Ω := isOpen_orbitG.preimage QuotientGroup.continuous_mk
    have hF_cm : ContMDiffOn 𝓘(ℝ, Fin 10 → ℂ) 𝓘(ℝ, ℂ) ω
        (fun x : Sp2C ↦ f (x : Sp2C ⧸ B)) Ω := by
      have hC : ContMDiffOn 𝓘(ℂ, Fin 10 → ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : Sp2C ↦ f (x : Sp2C ⧸ B)) Ω :=
        (hf.comp mdifferentiable_quotientB_mk.mdifferentiableOn (subset_refl _)).contMDiffOn
          (n := ω) hΩ_open
      have hCR := hC.restrictScalars ℝ
      rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hCR
    have hG_cm : ContMDiffOn 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 10 → ℂ) ω
        (fun u : Fin 10 → ℝ ↦ g.1 * (cayleyGFun u : Sp2C)) cayleyOpenG :=
      (contMDiff_mul_left (I := 𝓘(ℝ, Fin 10 → ℂ)) (a := g.1)).comp_contMDiffOn
        ((contMDiff_G_incl ω).comp_contMDiffOn (contMDiffOn_cayleyGFun ω))
    have hsub : B₀ ⊆ cayleyOpenG ∩
        (fun u : Fin 10 → ℝ ↦ g.1 * (cayleyGFun u : Sp2C)) ⁻¹' Ω := fun u hu ↦
      ⟨hr_sub hu, ⟨⟨g.1 * (cayleyGFun u : Sp2C), G.mul_mem g.2 (cayleyGFun u).2⟩, smul_originX _⟩⟩
    exact contMDiffOn_iff_contDiffOn.mp
      ((hF_cm.comp (hG_cm.mono inter_subset_left) inter_subset_right).mono hsub)
  have hφ_const : ∀ u ∈ B₀, φ u = φ 0 := fun u hu ↦ by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball 0 r)
      (hφ_cd.differentiableOn (by simp)) ?_ hu (Metric.mem_ball_self hr_pos)
    intro u₀ hu₀
    let g₀ : ↥G := g * cayleyGFun u₀
    have hu₀_open : u₀ ∈ cayleyOpenG := hr_sub hu₀
    have hfd_loc : HasFDerivAt (localPsi f g₀.1) (0 : (Fin 10 → ℂ) →L[ℂ] ℂ) 0 := by
      have hd := (contDiffAt_localPsi hf ⟨g₀, smul_originX g₀.1⟩).differentiableAt (by simp)
      rw [← fderiv_localPsi_eq_zero hf g₀.2]; exact hd.hasFDerivAt
    let η : (Fin 10 → ℝ) → (Fin 10 → ℂ) := fun u ↦
      chartAt (Fin 10 → ℂ) (1 : Sp2C) ((cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u : Sp2C))
    have hη0 : η u₀ = 0 := by
      have h1 : (cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u₀ : Sp2C) = cayleySp2CFun 0 := by
        rw [inv_mul_cancel, cayleySp2CFun_zero]
      dsimp only [η]; rw [h1, chartAt_one_cayleySp2CFun zero_mem_cayleyOpenSp2C]
    have hmul_cont : ContinuousAt
        (fun u : Fin 10 → ℝ ↦ (cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u : Sp2C)) u₀ :=
      continuousAt_const.mul ((contMDiff_G_incl ω).continuous.continuousAt.comp
        ((contMDiffOn_cayleyGFun ω).continuousOn.continuousAt
          (isOpen_cayleyOpenG.mem_nhds hu₀_open)))
    have hη_cont : ContinuousAt η u₀ :=
      ((chartAt (Fin 10 → ℂ) (1 : Sp2C)).continuousAt
        (mem_chart_source (Fin 10 → ℂ) (1 : Sp2C))).comp_of_eq hmul_cont (inv_mul_cancel _)
    have hη_ev : ∀ᶠ u in 𝓝 u₀,
        (cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u : Sp2C) ∈
          (chartAt (Fin 10 → ℂ) (1 : Sp2C)).source ∧ η u ∈ cayleyOpenSp2C :=
      Filter.Eventually.and
        (hmul_cont.preimage_mem_nhds ((chartAt (Fin 10 → ℂ) (1 : Sp2C)).open_source.mem_nhds
          (by rw [inv_mul_cancel]; exact mem_chart_source (Fin 10 → ℂ) (1 : Sp2C))))
        (hη_cont.preimage_mem_nhds
          (isOpen_cayleyOpenSp2C.mem_nhds (hη0 ▸ zero_mem_cayleyOpenSp2C)))
    have hη_diff : DifferentiableAt ℝ η u₀ := by
      have hcm1 : ContMDiffAt 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 10 → ℂ) ω
          (fun u : Fin 10 → ℝ ↦ (cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u : Sp2C)) u₀ :=
        ((contMDiff_mul_left (I := 𝓘(ℝ, Fin 10 → ℂ))
          (a := (cayleyGFun u₀ : Sp2C)⁻¹)).contMDiffAt).comp u₀
          (((contMDiff_G_incl ω).comp_contMDiffOn (contMDiffOn_cayleyGFun ω)).contMDiffAt
            (isOpen_cayleyOpenG.mem_nhds hu₀_open))
      have hcm2 : ContMDiffAt 𝓘(ℝ, Fin 10 → ℂ) 𝓘(ℝ, Fin 10 → ℂ) ω
          (chartAt (Fin 10 → ℂ) (1 : Sp2C)) (1 : Sp2C) :=
        (contMDiffOn_chart (I := 𝓘(ℝ, Fin 10 → ℂ)) (n := ω) (x := (1 : Sp2C))).contMDiffAt
          ((chartAt (Fin 10 → ℂ) (1 : Sp2C)).open_source.mem_nhds
            (mem_chart_source (Fin 10 → ℂ) (1 : Sp2C)))
      have hcm_comp : ContMDiffAt 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, Fin 10 → ℂ) ω η u₀ :=
        hcm2.comp_of_eq hcm1 (inv_mul_cancel _)
      exact (contMDiffAt_iff_contDiffAt.mp hcm_comp).differentiableAt (by simp)
    have hφ_ev : φ =ᶠ[𝓝 u₀] (localPsi f g₀.1) ∘ η := by
      filter_upwards [hη_ev] with u hu
      dsimp only [φ, localPsi, Function.comp_apply, g₀]
      have hsp : cayleySp2CFun (η u) = (cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u : Sp2C) :=
        (chartAt (Fin 10 → ℂ) (1 : Sp2C)).injOn
          (mem_chartAt_one_source_cayleySp2CFun hu.2) hu.1 (chartAt_one_cayleySp2CFun hu.2)
      rw [hsp]; congr 1
      have hmul : (g.1 * (cayleyGFun u₀ : Sp2C)) *
          ((cayleyGFun u₀ : Sp2C)⁻¹ * (cayleyGFun u : Sp2C)) = g.1 * (cayleyGFun u : Sp2C) := by
        rw [mul_assoc, ← mul_assoc (cayleyGFun u₀ : Sp2C), mul_inv_cancel, one_mul]
      exact congrArg (QuotientGroup.mk : Sp2C → Sp2C ⧸ B) hmul.symm
    have hfd_comp : HasFDerivAt φ (0 : (Fin 10 → ℝ) →L[ℝ] ℂ) u₀ := by
      have hfd0 : HasFDerivAt (localPsi f g₀.1) (0 : (Fin 10 → ℂ) →L[ℝ] ℂ) (η u₀) := by
        rw [hη0]; exact hfd_loc.restrictScalars ℝ
      simpa using (hfd0.comp u₀ hη_diff.hasFDerivAt).congr_of_eventuallyEq hφ_ev
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hu₀]
    exact hfd_comp.fderiv
  have hg_mul_cont : ContinuousAt (fun h : ↥G ↦ g⁻¹ * h) g :=
    (continuous_const.mul continuous_id).continuousAt
  have hg_cont : ContinuousAt (fun h : ↥G ↦ chartAt (Fin 10 → ℝ) (1 : ↥G) (g⁻¹ * h)) g :=
    ((chartAt (Fin 10 → ℝ) (1 : ↥G)).continuousAt
      (mem_chart_source (Fin 10 → ℝ) (1 : ↥G))).comp_of_eq hg_mul_cont (inv_mul_cancel g)
  have hev_h : ∀ᶠ h : ↥G in 𝓝 g,
      g⁻¹ * h ∈ (chartAt (Fin 10 → ℝ) (1 : ↥G)).source ∧
        chartAt (Fin 10 → ℝ) (1 : ↥G) (g⁻¹ * h) ∈ B₀ :=
    Filter.Eventually.and
      (hg_mul_cont.preimage_mem_nhds ((chartAt (Fin 10 → ℝ) (1 : ↥G)).open_source.mem_nhds
        (by rw [inv_mul_cancel]; exact mem_chart_source (Fin 10 → ℝ) (1 : ↥G))))
      (hg_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds <| by
        have h1 : g⁻¹ * g = cayleyGFun 0 := by rw [inv_mul_cancel, cayleyGFun_zero]
        change chartAt (Fin 10 → ℝ) (1 : ↥G) (g⁻¹ * g) ∈ B₀
        rw [h1, chartAt_one_cayleyGFun zero_mem_cayleyOpenG]
        exact Metric.mem_ball_self hr_pos))
  filter_upwards [hev_h] with h hh
  have h1 : cayleyGFun (chartAt (Fin 10 → ℝ) (1 : ↥G) (g⁻¹ * h)) = g⁻¹ * h := by
    have hu := hr_sub hh.2
    exact (chartAt (Fin 10 → ℝ) (1 : ↥G)).injOn (mem_chartAt_one_source_cayleyGFun hu) hh.1
      (chartAt_one_cayleyGFun hu)
  have h2 : g.1 * (cayleyGFun (chartAt (Fin 10 → ℝ) (1 : ↥G) (g⁻¹ * h)) : Sp2C) = h.1 := by
    rw [h1]; exact mul_inv_cancel_left g.1 h.1
  have h0 : φ 0 = f ((g : Sp2C) : Sp2C ⧸ B) := by
    dsimp only [φ]; rw [cayleyGFun_zero]; simp
  rw [← h2]
  exact (hφ_const _ hh.2).trans h0

/-! ### Step 5: Main holomorphic rigidity theorems and structure sheaf isomorphism -/

/-- Any holomorphic function on the open flag domain `D = G · originX ⊂ Sp(2, ℂ) / B` takes
the same value at every pair of points in `D` (`arXiv:2208.02158v1`, Example 1 `(c4)`). -/
theorem apply_eq_of_mdifferentiableOn_orbitG {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX))
    {x y : Sp2C ⧸ B} (hx : x ∈ MulAction.orbit G originX)
    (hy : y ∈ MulAction.orbit G originX) :
    f x = f y := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨h, rfl⟩ := hy
  change f (g.1 • originX) = f (h.1 • originX)
  rw [smul_originX, smul_originX]
  exact (isLocallyConstant_pullback_G hf).apply_eq_of_preconnectedSpace g h

/-- Every holomorphic function on `D = G · originX` is constant on `D`
(`arXiv:2208.02158v1`, Example 1 `(c4)`). -/
theorem exists_const_of_mdifferentiableOn_orbitG {f : Sp2C ⧸ B → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f (MulAction.orbit G originX)) :
    ∃ c : ℂ, ∀ x ∈ MulAction.orbit G originX, f x = c :=
  ⟨f originX, fun _ hx ↦
    apply_eq_of_mdifferentiableOn_orbitG hf hx ⟨1, one_smul _ _⟩⟩

/-- Any holomorphic function `domainOpens → ℂ` on the open flag domain `D` is constant. -/
theorem mdifferentiable_domainOpens_eq_const {f : domainOpens → ℂ}
    (hf : MDifferentiable 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) f) (x y : domainOpens) :
    f x = f y := by
  let F : Sp2C ⧸ B → ℂ := Subtype.val.extend f 0
  have hF_cm : ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) ω F (MulAction.orbit G originX) := by
    intro p hp
    have hfc : ContMDiffAt 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) ω f ⟨p, hp⟩ :=
      (hf.contMDiff (n := ω)).contMDiffAt
    exact (hfc.extend_subtypeVal 0).contMDiffWithinAt
  have hF_md : MDifferentiableOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, ℂ) F (MulAction.orbit G originX) :=
    (TauCeti.contMDiffOn_iff_mdifferentiableOn (n := ω) (by simp) isOpen_orbitG).mp hF_cm
  have hx : F x.1 = f x := Subtype.val_injective.extend_apply f 0 x
  have hy : F y.1 = f y := Subtype.val_injective.extend_apply f 0 y
  rw [← hx, ← hy]; exact apply_eq_of_mdifferentiableOn_orbitG hF_md x.2 y.2

/-- Canonical `ℂ`-algebra isomorphism $\mathcal{O}(D) \simeq_{\mathbb{C}} \mathbb{C}$ for
complex-analytic functions on the flag domain `D = G · originX` (`arXiv:2208.02158v1`,
Example 1 `(c4)`). -/
noncomputable def holomorphicDomainAlgEquiv :
    C^ω⟮𝓘(ℂ, Fin 4 → ℂ), domainOpens; 𝓘(ℂ, ℂ), ℂ⟯ ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℂ C^ω⟮𝓘(ℂ, Fin 4 → ℂ), domainOpens; 𝓘(ℂ, ℂ), ℂ⟯)
    ⟨fun c d h ↦ by
      have hpt := congrArg (fun f : C^ω⟮𝓘(ℂ, Fin 4 → ℂ), domainOpens; 𝓘(ℂ, ℂ), ℂ⟯ ↦
        f ⟨originX, ⟨1, one_smul _ _⟩⟩) h
      simpa [Algebra.algebraMap_eq_smul_one] using hpt,
    fun f ↦ ⟨f ⟨originX, ⟨1, one_smul _ _⟩⟩, ContMDiffMap.ext fun x ↦
      (mdifferentiable_domainOpens_eq_const
        (f.contMDiff.mdifferentiable (by simp)) x ⟨originX, ⟨1, one_smul _ _⟩⟩).symm⟩⟩).symm

/-- Canonical `ℂ`-algebra isomorphism identifying sections of `TauCeti.holomorphicStructureSheaf`
over `domainOpens` with `ℂ` (`arXiv:2208.02158v1`, Example 1 `(c4)`). -/
noncomputable def structureSheafDomainAlgEquiv :
    ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (Sp2C ⧸ B)).obj.obj
      (Opposite.op domainOpens)) ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective
    (Algebra.ofId ℂ ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ) (Sp2C ⧸ B)).obj.obj
      (Opposite.op domainOpens)))
    ⟨fun c d h ↦ by
      have hpt := congrArg (fun f : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin 4 → ℂ)
          (Sp2C ⧸ B)).obj.obj (Opposite.op domainOpens) ↦
        f ⟨originX, ⟨1, one_smul _ _⟩⟩) h
      simpa only [Algebra.ofId_apply, TauCeti.holomorphicStructureSheaf.algebraMap_apply] using hpt,
    fun f ↦ by
      refine ⟨f ⟨originX, ⟨1, one_smul _ _⟩⟩, TauCeti.holomorphicStructureSheaf.ext fun x ↦ ?_⟩
      rw [Algebra.ofId_apply, TauCeti.holomorphicStructureSheaf.algebraMap_apply]
      exact (mdifferentiable_domainOpens_eq_const
        (TauCeti.holomorphicStructureSheaf.mdifferentiable f)
        x ⟨originX, ⟨1, one_smul _ _⟩⟩).symm⟩).symm

end Papers.arxiv_2208_02158
