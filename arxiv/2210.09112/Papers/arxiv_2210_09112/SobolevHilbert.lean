module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loc H. Nguyen, Huong T. Vu, "Reconstructing
   a space-dependent source term via the quasi-reversibility method", arXiv:2210.09112,
   https://arxiv.org/abs/2210.09112, DOI: https://doi.org/10.1090/conm/784/15755. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.BiharmonicSpectrum
public import Papers.arxiv_2210_09112.CarlemanCoercivity

import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert-Space $H^2(\Omega; \mathbb{C})^N$ Carrier and Admissible Cauchy-Data Subspace

Alias and complex vector Sobolev Hilbert space construction built over the canonical Euclidean
$H^2(\Omega)$ Hilbert space carrier `TauCeti.PDE.Biharmonic.H2Hilbert` from
`PaperLib.Analysis.PDE.BiharmonicSpectrum`, together with the complex vector Sobolev Hilbert
spaces `ComplexH2 Ω` and `ComplexH2Vec Ω N`, the closed zero-Cauchy-trace subspace
`complexH02VecSubmodule Ω N`, and the nonempty admissible affine space `admissibleSet Ω N W_bg`
(, lines 631--639) of Loc H. Nguyen and Huong T. T. Vu, *Reconstructing a
space-dependent source term via the quasi-reversibility method*
(`LocNguyenR1.tex`, arXiv:2210.09112), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_09112.H2Hilbert`: abbreviation for the canonical real Hilbert space
  `TauCeti.PDE.Biharmonic.H2Hilbert Ω` over `TauCeti.Wkp volume Ω 2 2`.
* `Papers.arxiv_2210_09112.h2HilbertEquivWkp`: abbreviation for the canonical bi-Lipschitz
  continuous linear equivalence `TauCeti.PDE.Biharmonic.H2Hilbert.toWkpCLE Ω`.
* `Papers.arxiv_2210_09112.norm_toWkp_le_norm_h2Hilbert`,
  `Papers.arxiv_2210_09112.norm_toWkp_sq_le_norm_h2Hilbert_sq`,
  `Papers.arxiv_2210_09112.norm_h2Hilbert_le_mul_norm_toWkp`: norm equivalence inequalities
  between `H2Hilbert Ω` and `TauCeti.Wkp volume Ω 2 2`.
* `Papers.arxiv_2210_09112.ComplexH2`, `Papers.arxiv_2210_09112.ComplexH2Vec`: complex-valued
  $H^2(\Omega; \mathbb{C})$ and $H^2(\Omega; \mathbb{C})^N$ Hilbert spaces.
* `Papers.arxiv_2210_09112.complexH02VecSubmodule`,
  `Papers.arxiv_2210_09112.mem_complexH02VecSubmodule_iff`,
  `Papers.arxiv_2210_09112.isClosed_complexH02VecSubmodule`,
  `Papers.arxiv_2210_09112.instCompleteSpaceComplexH02VecSubmodule`,
  `Papers.arxiv_2210_09112.complexH02VecToSubmodule`,
  `Papers.arxiv_2210_09112.coe_complexH02VecToSubmodule_apply`,
  `Papers.arxiv_2210_09112.complexH02VecSubmoduleToH02`,
  `Papers.arxiv_2210_09112.coe_complexH02VecSubmoduleToH02_apply`: closed zero-Cauchy-trace
  subspace $H_0^2(\Omega; \mathbb{C})^N$.
* `Papers.arxiv_2210_09112.admissibleSet`, `Papers.arxiv_2210_09112.mem_admissibleSet_iff`,
  `Papers.arxiv_2210_09112.self_mem_admissibleSet`,
  `Papers.arxiv_2210_09112.sub_mem_complexH02VecSubmodule_of_mem_admissibleSet`,
  `Papers.arxiv_2210_09112.add_mem_admissibleSet_of_mem`: admissible affine space $H$.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2210_09112

section AdmissibleSet

/-- Real Hilbert space $H^2(\Omega)$ over `TauCeti.Wkp volume Ω 2 2`, instantiated via the
canonical `TauCeti.PDE.Biharmonic.H2Hilbert` carrier. -/
abbrev H2Hilbert {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.PDE.Biharmonic.H2Hilbert Ω

/-- Continuous linear equivalence between the Hilbert space `H2Hilbert Ω` and the canonical
Banach Sobolev space `TauCeti.Wkp volume Ω 2 2`. -/
abbrev h2HilbertEquivWkp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H2Hilbert Ω ≃L[ℝ] TauCeti.Wkp volume Ω 2 2 :=
  TauCeti.PDE.Biharmonic.H2Hilbert.toWkpCLE Ω

/-- Norm bound `‖u.toWkp‖ ≤ ‖u‖`. -/
theorem norm_toWkp_le_norm_h2Hilbert {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : H2Hilbert Ω) :
    ‖u.toWkp‖ ≤ ‖u‖ :=
  TauCeti.PDE.Biharmonic.H2Hilbert.norm_toWkp_le u

/-- Squared norm bound `‖u.toWkp‖ ^ 2 ≤ ‖u‖ ^ 2`. -/
theorem norm_toWkp_sq_le_norm_h2Hilbert_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : H2Hilbert Ω) :
    ‖u.toWkp‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (TauCeti.PDE.Biharmonic.H2Hilbert.norm_toWkp_le u) 2

/-- Norm bound `‖u‖ ≤ Real.sqrt (1 + (d ^ 2 : ℝ)) * ‖u.toWkp‖`. -/
theorem norm_h2Hilbert_le_mul_norm_toWkp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : H2Hilbert Ω) :
    ‖u‖ ≤ Real.sqrt (1 + (d ^ 2 : ℝ)) * ‖u.toWkp‖ :=
  TauCeti.PDE.Biharmonic.H2Hilbert.norm_ofWkp_le u.toWkp

/-- Complex-valued second-order Sobolev Hilbert space $H^2(\Omega; \mathbb{C})$ represented via
real and imaginary parts in `PiLp 2`. -/
abbrev ComplexH2 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin 2 ↦ H2Hilbert Ω)

/-- $N$-component complex-valued second-order Sobolev Hilbert space $H^2(\Omega; \mathbb{C})^N$. -/
abbrev ComplexH2Vec {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ ComplexH2 Ω)

/-- Closed linear subspace $H_0^2(\Omega; \mathbb{C})^N \subseteq H^2(\Omega; \mathbb{C})^N$ of
fields with vanishing Dirichlet and Neumann boundary traces. -/
def complexH02VecSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    Submodule ℝ (ComplexH2Vec Ω N) where
  carrier :=
    { U | ∀ (m : Fin N) (j : Fin 2), (U m j).toWkp ∈ TauCeti.wkp0Submodule volume Ω 2 2 }
  zero_mem' _ _ := by
    change (0 : H2Hilbert Ω).toWkp ∈ _
    rw [TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_zero]
    exact (TauCeti.wkp0Submodule volume Ω 2 2).zero_mem
  add_mem' {U V} hU hV m j := by
    change (U m j + V m j).toWkp ∈ _
    rw [TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_add]
    exact (TauCeti.wkp0Submodule volume Ω 2 2).add_mem (hU m j) (hV m j)
  smul_mem' c {U} hU m j := by
    change (c • U m j).toWkp ∈ _
    rw [TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_smul]
    exact (TauCeti.wkp0Submodule volume Ω 2 2).smul_mem c (hU m j)

/-- Characterization of membership in `complexH02VecSubmodule`. -/
@[simp, grind =]
theorem mem_complexH02VecSubmodule_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {U : ComplexH2Vec Ω N} :
    U ∈ complexH02VecSubmodule Ω N ↔
      ∀ (m : Fin N) (j : Fin 2), (U m j).toWkp ∈ TauCeti.wkp0Submodule volume Ω 2 2 :=
  Iff.rfl

/-- `complexH02VecSubmodule Ω N` is topologically closed in `ComplexH2Vec Ω N`. -/
theorem isClosed_complexH02VecSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    IsClosed (complexH02VecSubmodule Ω N : Set (ComplexH2Vec Ω N)) := by
  have heq :
      (complexH02VecSubmodule Ω N : Set (ComplexH2Vec Ω N)) =
        ⋂ (m : Fin N) (j : Fin 2),
          (fun U : ComplexH2Vec Ω N ↦ (U m j).toWkp) ⁻¹'
            (TauCeti.wkp0Submodule volume Ω 2 2 : Set (TauCeti.Wkp volume Ω 2 2)) := by
    ext U; simp
  rw [heq]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun j ↦ ?_
  have h1 : Continuous (fun U : ComplexH2Vec Ω N ↦ U m) :=
    (continuous_apply m).comp (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ComplexH2 Ω))
  have h2 : Continuous (fun U : ComplexH2Vec Ω N ↦ U m j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ H2Hilbert Ω))).comp h1
  have h3 : Continuous (fun u : H2Hilbert Ω ↦ u.toWkp) :=
    (h2HilbertEquivWkp Ω).continuous.congr fun _ ↦ rfl
  have hcont : Continuous (fun U : ComplexH2Vec Ω N ↦ (U m j).toWkp) := h3.comp h2
  exact (TauCeti.wkp0Submodule volume Ω 2 2).isClosed.preimage hcont

/-- Completeness of the closed zero-trace Hilbert subspace `complexH02VecSubmodule Ω N`. -/
instance instCompleteSpaceComplexH02VecSubmodule {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    CompleteSpace (complexH02VecSubmodule Ω N) :=
  (isClosed_complexH02VecSubmodule Ω N).completeSpace_coe

private lemma norm_complexH2Vec_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (U : ComplexH2Vec Ω N) :
    ‖U‖ ^ 2 = ∑ m : Fin N, ∑ j : Fin 2, ‖U m j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

private lemma norm_complexH02Vec_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    (U : ComplexH02Vec Ω N) :
    ‖U‖ ^ 2 = ∑ m : Fin N, ∑ j : Fin 2, ‖U m j‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

private lemma norm_complexH02VecToSubmodule_le {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) (U : ComplexH02Vec Ω N) :
    ‖(WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦
      (⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩ : H2Hilbert Ω) : ComplexH2Vec Ω N)‖ ≤
      Real.sqrt (1 + (d ^ 2 : ℝ)) * ‖U‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hcomp : ∀ (m : Fin N) (j : Fin 2),
      ‖(⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩ : H2Hilbert Ω)‖ ^ 2 ≤
        (1 + (d ^ 2 : ℝ)) * ‖(U m j : TauCeti.Wkp volume Ω 2 2)‖ ^ 2 := by
    intro m j
    have h1 := TauCeti.PDE.Biharmonic.H2Hilbert.norm_ofWkp_le
      (U m j : TauCeti.Wkp volume Ω 2 2)
    calc ‖(⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩ : H2Hilbert Ω)‖ ^ 2
        ≤ (Real.sqrt (1 + (d ^ 2 : ℝ)) * ‖(U m j : TauCeti.Wkp volume Ω 2 2)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 + (d ^ 2 : ℝ)) * ‖(U m j : TauCeti.Wkp volume Ω 2 2)‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc ‖(WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦
          (⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩ : H2Hilbert Ω) : ComplexH2Vec Ω N)‖ ^ 2
      = ∑ m : Fin N, ∑ j : Fin 2,
          ‖(⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩ : H2Hilbert Ω)‖ ^ 2 :=
        norm_complexH2Vec_sq _
    _ ≤ ∑ m : Fin N, ∑ j : Fin 2,
          (1 + (d ^ 2 : ℝ)) * ‖(U m j : TauCeti.Wkp volume Ω 2 2)‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ hcomp m j
    _ = (1 + (d ^ 2 : ℝ)) * ∑ m : Fin N, ∑ j : Fin 2, ‖U m j‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]; rfl
    _ = (Real.sqrt (1 + (d ^ 2 : ℝ)) * ‖U‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), norm_complexH02Vec_sq U]

/-- Canonical continuous inclusion `ComplexH02Vec Ω N →L[ℝ] complexH02VecSubmodule Ω N`. -/
def complexH02VecToSubmodule {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    ComplexH02Vec Ω N →L[ℝ] complexH02VecSubmodule Ω N :=
  LinearMap.mkContinuous
    { toFun := fun U ↦
        ⟨WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦
          ⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩,
          fun m j ↦ (U m j).2⟩
      map_add' := fun U V ↦
        Subtype.ext (WithLp.ofLp_injective (p := 2) (funext fun m ↦
          WithLp.ofLp_injective (p := 2) (funext fun j ↦
            congrArg TauCeti.PDE.Biharmonic.H2Hilbert.mk
              (TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_add
                ⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩
                ⟨(V m j : TauCeti.Wkp volume Ω 2 2)⟩).symm)))
      map_smul' := fun c U ↦
        Subtype.ext (WithLp.ofLp_injective (p := 2) (funext fun m ↦
          WithLp.ofLp_injective (p := 2) (funext fun j ↦
            congrArg TauCeti.PDE.Biharmonic.H2Hilbert.mk
              (TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_smul c
                ⟨(U m j : TauCeti.Wkp volume Ω 2 2)⟩).symm))) }
    (Real.sqrt (1 + (d ^ 2 : ℝ)))
    (norm_complexH02VecToSubmodule_le Ω N)

/-- Componentwise value of `complexH02VecToSubmodule`. -/
@[simp, grind =]
theorem coe_complexH02VecToSubmodule_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} (U : ComplexH02Vec Ω N) (m : Fin N) (j : Fin 2) :
    (((complexH02VecToSubmodule Ω N U : complexH02VecSubmodule Ω N) : ComplexH2Vec Ω N) m j).toWkp =
      (U m j : TauCeti.Wkp volume Ω 2 2) := by
  dsimp only [complexH02VecToSubmodule]
  rfl

/-- Canonical continuous lift `complexH02VecSubmodule Ω N →L[ℝ] ComplexH02Vec Ω N`. -/
def complexH02VecSubmoduleToH02 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    complexH02VecSubmodule Ω N →L[ℝ] ComplexH02Vec Ω N :=
  LinearMap.mkContinuous
    { toFun := fun U ↦
        WithLp.toLp 2 fun m ↦ WithLp.toLp 2 fun j ↦
          (⟨(U.1 m j).toWkp, U.2 m j⟩ : TauCeti.Wkp0 volume Ω 2 2)
      map_add' := fun U V ↦
        WithLp.ofLp_injective (p := 2) (funext fun m ↦
          WithLp.ofLp_injective (p := 2) (funext fun j ↦
            Subtype.ext (TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_add (U.1 m j) (V.1 m j))))
      map_smul' := fun c U ↦
        WithLp.ofLp_injective (p := 2) (funext fun m ↦
          WithLp.ofLp_injective (p := 2) (funext fun j ↦
            Subtype.ext (TauCeti.PDE.Biharmonic.H2Hilbert.toWkp_smul c (U.1 m j)))) }
    1
    fun U ↦ by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg U)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_complexH02Vec_sq]
      have hterm : ∀ (m : Fin N) (j : Fin 2),
          ‖(⟨(U.1 m j).toWkp, U.2 m j⟩ : TauCeti.Wkp0 volume Ω 2 2)‖ ^ 2 ≤
            ‖U.1 m j‖ ^ 2 := fun m j ↦ norm_toWkp_sq_le_norm_h2Hilbert_sq (U.1 m j)
      calc ∑ m : Fin N, ∑ j : Fin 2,
              ‖(⟨(U.1 m j).toWkp, U.2 m j⟩ : TauCeti.Wkp0 volume Ω 2 2)‖ ^ 2
          ≤ ∑ m : Fin N, ∑ j : Fin 2, ‖U.1 m j‖ ^ 2 :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ hterm m j
        _ = ‖U.1‖ ^ 2 := (norm_complexH2Vec_sq U.1).symm
        _ = ‖U‖ ^ 2 := rfl

/-- Componentwise value of `complexH02VecSubmoduleToH02`. -/
@[simp, grind =]
theorem coe_complexH02VecSubmoduleToH02_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} (U : complexH02VecSubmodule Ω N) (m : Fin N) (j : Fin 2) :
    ((complexH02VecSubmoduleToH02 Ω N U m j : TauCeti.Wkp0 volume Ω 2 2) :
        TauCeti.Wkp volume Ω 2 2) = (U.1 m j).toWkp := by
  dsimp only [complexH02VecSubmoduleToH02, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- Admissible affine subspace $H = \{V \in H^2(\Omega; \mathbb{C})^N : V|_{\partial\Omega} =
F^\delta,\; \partial_\nu V|_{\partial\Omega} = G^\delta\}$, parameterized by a
background extension $W_{\mathrm{bg}} \in H^2(\Omega; \mathbb{C})^N$ carrying the noisy Cauchy
boundary data $(F^\delta, G^\delta)$. -/
def admissibleSet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (W_bg : ComplexH2Vec Ω N) : Set (ComplexH2Vec Ω N) :=
  { V : ComplexH2Vec Ω N | V - W_bg ∈ complexH02VecSubmodule Ω N }

/-- Characterization of membership in `admissibleSet`. -/
@[simp, grind =]
theorem mem_admissibleSet_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {W_bg V : ComplexH2Vec Ω N} :
    V ∈ admissibleSet Ω N W_bg ↔ V - W_bg ∈ complexH02VecSubmodule Ω N :=
  Iff.rfl

/-- The background boundary extension $W_{\mathrm{bg}}$ belongs to `admissibleSet Ω N W_bg`,
confirming nonemptiness ($H \ne \emptyset$) as assumed in . -/
theorem self_mem_admissibleSet {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (N : ℕ)
    (W_bg : ComplexH2Vec Ω N) :
    W_bg ∈ admissibleSet Ω N W_bg := by
  rw [mem_admissibleSet_iff, sub_self]
  exact (complexH02VecSubmodule Ω N).zero_mem

/-- The difference of any two elements in `admissibleSet Ω N W_bg` lies in
`complexH02VecSubmodule Ω N`. -/
theorem sub_mem_complexH02VecSubmodule_of_mem_admissibleSet {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ} {W_bg W₁ W₂ : ComplexH2Vec Ω N}
    (h₁ : W₁ ∈ admissibleSet Ω N W_bg) (h₂ : W₂ ∈ admissibleSet Ω N W_bg) :
    W₁ - W₂ ∈ complexH02VecSubmodule Ω N := by
  have heq : W₁ - W₂ = (W₁ - W_bg) - (W₂ - W_bg) := by abel
  rw [heq]
  exact (complexH02VecSubmodule Ω N).sub_mem h₁ h₂

/-- Translating an element of `admissibleSet Ω N W_bg` by a zero-trace perturbation in
`complexH02VecSubmodule Ω N` stays in `admissibleSet Ω N W_bg`. -/
theorem add_mem_admissibleSet_of_mem {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {N : ℕ}
    {W_bg W V : ComplexH2Vec Ω N} (hW : W ∈ admissibleSet Ω N W_bg)
    (hV : V ∈ complexH02VecSubmodule Ω N) :
    W + V ∈ admissibleSet Ω N W_bg := by
  rw [mem_admissibleSet_iff]
  have heq : (W + V) - W_bg = (W - W_bg) + V := by abel
  rw [heq]
  exact (complexH02VecSubmodule Ω N).add_mem hW hV

end AdmissibleSet

end Papers.arxiv_2210_09112

end
