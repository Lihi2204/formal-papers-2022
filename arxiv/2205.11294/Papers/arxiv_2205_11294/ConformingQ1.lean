module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.SobolevSpaces
public import Papers.arxiv_2205_11294.RectangularMesh

import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Conforming Piecewise Multilinear Finite Element Spaces and $L^2$ Projection

Formalizes the $H^1_0(\Omega)$-conforming piecewise multilinear ($\mathcal{Q}_1$) finite element
space $V_h$, the coupled $N$-continuum space $\mathbf{V}_h = V_h^N$, their finite-dimensionality,
completeness, and $W^{1,\infty}$ essential value and weak-gradient bounds, the $[L^2(\Omega)]^N$
orthogonal projection $P_h$ onto $\mathbf{V}_h$, and explicit interior pyramid basis witnesses
(`arXiv:2205.11294v1`, Section 3) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.bilinearQ1Submodule`,
  `Papers.arxiv_2205_11294.exists_value_gradient_ae_le_of_mem_bilinearQ1Submodule`:
  conforming $\mathcal{Q}_1$ subspace $V_h \le H^1_0(\Omega)$ and $W^{1,\infty}$ essential bounds.
- `Papers.arxiv_2205_11294.multiContinuumQ1Submodule`,
  `Papers.arxiv_2205_11294.multiContinuumValueL_injective`,
  `Papers.arxiv_2205_11294.exists_value_gradient_ae_le_of_mem_multiContinuumQ1Submodule`,
  `Papers.arxiv_2205_11294.fineGridL2Proj`: coupled space $\mathbf{V}_h = V_h^N$, uniform
  essential bounds, and $[L^2(\Omega)]^N$ orthogonal projection $P_h$.
- `Papers.arxiv_2205_11294.interiorTentElement`,
  `Papers.arxiv_2205_11294.unitSquareUniformGrid`,
  `Papers.arxiv_2205_11294.nontrivial_bilinearQ1Submodule_unitSquare`: explicit basis witnesses.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 3 (, lines 643--655, `\eqref{Vh}`): fine grid $\mathcal{T}_h$, spaces
  $V_h$ and $\mathbf{V}_h = V_h^N$, and $[L^2(\Omega)]^N$ projection $P_h$.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Single-Continuum Conforming $\mathcal{Q}_1$ Finite Element Space $V_h$ -/

section BilinearQ1Space

variable {d : ℕ} {a b : Fin d → ℝ}

/-- Conforming $H^1_0(\Omega)$ piecewise multilinear ($\mathcal{Q}_1$) finite element subspace
$V_h$ over a Cartesian rectangular grid `G`. -/
def bilinearQ1Submodule (G : CartesianBoxGrid d a b) :
    Submodule ℝ (RichardsSpace (FiniteElement.openBox a b)) where
  carrier := {v : RichardsSpace (FiniteElement.openBox a b) |
    ∀ K : G.CellIndex, ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 1),
      ∀ᵐ x ∂volume.restrict (G.cellBox K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (v : TauCeti.W1p volume (FiniteElement.openBox a b) 2) x = q x}
  zero_mem' K := by
    refine ⟨0, Submodule.zero_mem _, ?_⟩; rw [← TauCeti.W1p0.valueL_apply, map_zero]
    exact ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cellBox_le_openBox K))
      (Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))))
  add_mem' {v₁ v₂} hv₁ hv₂ K := by
    obtain ⟨q₁, hq₁, hae₁⟩ := hv₁ K; obtain ⟨q₂, hq₂, hae₂⟩ := hv₂ K
    refine ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, ?_⟩
    rw [← TauCeti.W1p0.valueL_apply, map_add,
      TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cellBox_le_openBox K))
        (Lp.coeFn_add (TauCeti.W1p.value v₁.1) (TauCeti.W1p.value v₂.1)), hae₁, hae₂]
      with x hx h₁ h₂
    rw [hx, Pi.add_apply, h₁, h₂, Pi.add_apply]
  smul_mem' c {v} hv K := by
    obtain ⟨q, hq, hae⟩ := hv K; refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
    rw [← TauCeti.W1p0.valueL_apply, map_smul, TauCeti.W1p0.valueL_apply]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (G.cellBox_le_openBox K))
        (Lp.coeFn_smul c (TauCeti.W1p.value v.1)), hae] with x hx h
    rw [hx, Pi.smul_apply, h, Pi.smul_apply]

/-- Definitional unfolding of `bilinearQ1Submodule`. -/
theorem bilinearQ1Submodule_def (G : CartesianBoxGrid d a b) :
    (bilinearQ1Submodule G : Set (RichardsSpace (FiniteElement.openBox a b))) =
      {v : RichardsSpace (FiniteElement.openBox a b) |
        ∀ K : G.CellIndex, ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 1),
          ∀ᵐ x ∂volume.restrict (G.cellBox K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value
              (v : TauCeti.W1p volume (FiniteElement.openBox a b) 2) x = q x} := by rfl

/-- Membership characterization for `bilinearQ1Submodule`. -/
@[simp, grind =] theorem mem_bilinearQ1Submodule_iff (G : CartesianBoxGrid d a b)
    {v : RichardsSpace (FiniteElement.openBox a b)} :
    v ∈ bilinearQ1Submodule G ↔
      ∀ K : G.CellIndex, ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 1),
        ∀ᵐ x ∂volume.restrict (G.cellBox K : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (v : TauCeti.W1p volume (FiniteElement.openBox a b) 2) x = q x := by
  rfl

private def cellPolyRep (G : CartesianBoxGrid d a b) (v : bilinearQ1Submodule G)
    (K : G.CellIndex) : FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 1) :=
  ⟨(v.2 K).choose, (v.2 K).choose_spec.1⟩

private lemma cellPolyRep_ae (G : CartesianBoxGrid d a b) (v : bilinearQ1Submodule G)
    (K : G.CellIndex) :
    ∀ᵐ x ∂volume.restrict (G.cellBox K : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value v.1.1 x = (cellPolyRep G v K).1 x := (v.2 K).choose_spec.2

private def cellPolyRepLM (G : CartesianBoxGrid d a b) :
    bilinearQ1Submodule G →ₗ[ℝ]
      (G.CellIndex → FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 1)) where
  toFun := cellPolyRep G
  map_add' v₁ v₂ := by
    funext K; apply Subtype.ext
    refine eq_of_ae_eq_on_openBox_of_mem_coordPolySubmodule
      (fun r ↦ G.knot_strictMono r (K r).castSucc_lt_succ) (cellPolyRep G (v₁ + v₂) K).2
      (Submodule.add_mem _ (cellPolyRep G v₁ K).2 (cellPolyRep G v₂ K).2) ?_
    rw [← G.cellBox_def]
    have hadd : TauCeti.W1p.value (v₁ + v₂).1.1 =
        TauCeti.W1p.value v₁.1.1 + TauCeti.W1p.value v₂.1.1 := by
      rw [Submodule.coe_add, ← TauCeti.W1p0.valueL_apply, map_add,
        TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]
    filter_upwards [cellPolyRep_ae G (v₁ + v₂) K, cellPolyRep_ae G v₁ K, cellPolyRep_ae G v₂ K,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (G.cellBox_le_openBox K))
        (Lp.coeFn_add (TauCeti.W1p.value v₁.1.1) (TauCeti.W1p.value v₂.1.1))] with x h12 h1 h2 hx
    rw [← h12, hadd, hx, Pi.add_apply, h1, h2]; rfl
  map_smul' c v := by
    funext K; apply Subtype.ext
    refine eq_of_ae_eq_on_openBox_of_mem_coordPolySubmodule
      (fun r ↦ G.knot_strictMono r (K r).castSucc_lt_succ) (cellPolyRep G (c • v) K).2
      (Submodule.smul_mem _ c (cellPolyRep G v K).2) ?_
    rw [← G.cellBox_def]
    have hsmul : TauCeti.W1p.value (c • v).1.1 = c • TauCeti.W1p.value v.1.1 := by
      rw [Submodule.coe_smul, ← TauCeti.W1p0.valueL_apply, map_smul, TauCeti.W1p0.valueL_apply]
    filter_upwards [cellPolyRep_ae G (c • v) K, cellPolyRep_ae G v K,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (G.cellBox_le_openBox K))
        (Lp.coeFn_smul c (TauCeti.W1p.value v.1.1))] with x hcv hv hx
    rw [← hcv, hsmul, hx, Pi.smul_apply, hv]; rfl

/-- Injectivity of `TauCeti.W1p0.valueL` on `RichardsSpace Ω`. -/
theorem w1p0_valueL_injective (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (TauCeti.W1p0.valueL
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω) (p := 2)) :=
  fun _ _ huv ↦ Subtype.ext
    (TauCeti.W1p.ext_value (by simpa only [TauCeti.W1p0.valueL_apply] using huv))

/-- Finite-dimensionality of the conforming $\mathcal{Q}_1$ space `bilinearQ1Submodule G`. -/
instance instFiniteDimensionalBilinearQ1Submodule (G : CartesianBoxGrid d a b) :
    FiniteDimensional ℝ (bilinearQ1Submodule G) := by
  refine FiniteDimensional.of_injective (cellPolyRepLM G) fun v₁ v₂ hv ↦ ?_
  apply Subtype.ext; apply w1p0_valueL_injective (FiniteElement.openBox a b); apply Lp.ext
  rw [Filter.EventuallyEq, G.toOpenBlockPartition.ae_restrict_iff_forall_block]; intro j
  let K : G.CellIndex := (Fintype.equivFin G.CellIndex).symm j
  rw [G.toOpenBlockPartition_block]
  filter_upwards [(v₁.2 K).choose_spec.2, (v₂.2 K).choose_spec.2] with x hx₁ hx₂
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply]
  exact hx₁.trans (congrFun (congrArg Subtype.val (congr_fun hv K)) x |>.trans hx₂.symm)

/-- Topological closedness of `bilinearQ1Submodule G` in `RichardsSpace (openBox a b)`. -/
theorem isClosed_bilinearQ1Submodule (G : CartesianBoxGrid d a b) :
    IsClosed (bilinearQ1Submodule G : Set (RichardsSpace (FiniteElement.openBox a b))) :=
  Submodule.isClosed_of_finiteDimensional (bilinearQ1Submodule G)

/-- Completeness of the conforming $\mathcal{Q}_1$ space `bilinearQ1Submodule G`. -/
instance instCompleteSpaceBilinearQ1Submodule (G : CartesianBoxGrid d a b) :
    CompleteSpace (bilinearQ1Submodule G) := (isClosed_bilinearQ1Submodule G).completeSpace_coe

/-- Essential $W^{1,\infty}$ boundedness on `bilinearQ1Submodule G`: every `v ∈ V_h` admits
nonnegative constants bounding `|value v x|` and `‖gradient v x‖` a.e. on `openBox a b`. -/
theorem exists_value_gradient_ae_le_of_mem_bilinearQ1Submodule (G : CartesianBoxGrid d a b)
    {v : RichardsSpace (FiniteElement.openBox a b)} (hv : v ∈ bilinearQ1Submodule G) :
    ∃ M_val ≥ (0 : ℝ), ∃ M_grad ≥ (0 : ℝ),
      ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value v.1 x| ≤ M_val ∧ ‖TauCeti.W1p.gradient v.1 x‖ ≤ M_grad := by
  have hcell : ∀ K : G.CellIndex, ∃ m_val ≥ (0 : ℝ), ∃ m_grad ≥ (0 : ℝ),
      ∀ᵐ x ∂volume.restrict (G.cellBox K : Set (EuclideanSpace ℝ (Fin d))),
        |TauCeti.W1p.value v.1 x| ≤ m_val ∧ ‖TauCeti.W1p.gradient v.1 x‖ ≤ m_grad := fun K ↦ by
    obtain ⟨q, hq_mem, hq_val⟩ := hv K
    have hq_smooth := FiniteElement.contDiff_of_mem_coordPolySubmodule hq_mem
    have hq_c1 : ContDiffOn ℝ 1 q Set.univ :=
      (hq_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    have hcompK : IsCompact (closure (G.cellBox K : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [G.cellBox_def]; exact (FiniteElement.isBounded_openBox _ _).isCompact_closure
    obtain ⟨wK, hwK_val, hwK_grad⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
        (Omega := G.cellBox K) (p := 2) isOpen_univ hq_c1 hcompK
        subset_closure (Set.subset_univ _)
    have hrest : TauCeti.W1p.restrictL (G.cellBox_le_openBox K) v.1 = wK :=
      TauCeti.W1p.restrictL_eq_of_value_ae_eq (G.cellBox_le_openBox K)
        (Filter.EventuallyEq.trans hq_val hwK_val.symm)
    have hgrad_ae : TauCeti.W1p.gradient v.1 =ᵐ[
        volume.restrict (G.cellBox K : Set (EuclideanSpace ℝ (Fin d)))] ∇ q := by
      have h1 := TauCeti.W1p.gradient_restrictL_ae (G.cellBox_le_openBox K) v.1
      rw [hrest] at h1; exact h1.symm.trans hwK_grad
    have hgrad_cont : ContinuousOn (∇ q) Set.univ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
        (hq_c1.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl)
    obtain ⟨c_val, hc_val⟩ :=
      hcompK.exists_bound_of_continuousOn hq_smooth.continuous.continuousOn
    obtain ⟨c_grad, hc_grad⟩ :=
      hcompK.exists_bound_of_continuousOn (hgrad_cont.mono (Set.subset_univ _))
    refine ⟨max c_val 0, le_max_right _ _, max c_grad 0, le_max_right _ _, ?_⟩
    filter_upwards [hq_val, hgrad_ae, ae_restrict_mem (G.cellBox K).isOpen.measurableSet]
      with x hxv hxg hxK
    refine ⟨?_, ?_⟩
    · rw [hxv, ← Real.norm_eq_abs]; exact (hc_val x (subset_closure hxK)).trans (le_max_left _ _)
    · rw [hxg]; exact (hc_grad x (subset_closure hxK)).trans (le_max_left _ _)
  choose m_val hm_val hrest_cell using hcell; choose m_grad hm_grad hae_cell using hrest_cell
  refine ⟨∑ K : G.CellIndex, m_val K, Finset.sum_nonneg fun K _ ↦ hm_val K,
    ∑ K : G.CellIndex, m_grad K, Finset.sum_nonneg fun K _ ↦ hm_grad K, ?_⟩
  rw [G.toOpenBlockPartition.ae_restrict_iff_forall_block]; intro j
  let K : G.CellIndex := (Fintype.equivFin G.CellIndex).symm j; rw [G.toOpenBlockPartition_block]
  filter_upwards [hae_cell K] with x hx
  exact ⟨hx.1.trans (Finset.single_le_sum (fun J _ ↦ hm_val J) (Finset.mem_univ K)),
    hx.2.trans (Finset.single_le_sum (fun J _ ↦ hm_grad J) (Finset.mem_univ K))⟩

end BilinearQ1Space

/-! ### 2. Multi-Continuum $\mathcal{Q}_1$ Space $\mathbf{V}_h$ and $L^2$ Projection $P_h$ -/

section MultiContinuumQ1

variable {d : ℕ} {a b : Fin d → ℝ}

/-- Injectivity of the coordinatewise $[L^2(\Omega)]^N$ value embedding `multiContinuumValueL`. -/
theorem multiContinuumValueL_injective (N : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Function.Injective (multiContinuumValueL N Ω) := fun _ _ huv ↦
  PiLp.ext fun i ↦ w1p0_valueL_injective Ω
    (by simpa only [multiContinuumValueL_apply_eq_valueL] using
      congrArg (fun z : MultiContinuumL2 N Ω ↦ z i) huv)

/-- Coupled $N$-continuum conforming $\mathcal{Q}_1$ finite element subspace
$\mathbf{V}_h = V_h^N$ inside `MultiContinuumSpace N (FiniteElement.openBox a b)`. -/
def multiContinuumQ1Submodule (N : ℕ) (G : CartesianBoxGrid d a b) :
    Submodule ℝ (MultiContinuumSpace N (FiniteElement.openBox a b)) where
  carrier := {p | ∀ i : Fin N, p i ∈ bilinearQ1Submodule G}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hp hq i := Submodule.add_mem _ (hp i) (hq i)
  smul_mem' c _ hp i := Submodule.smul_mem _ c (hp i)

/-- Definitional unfolding of `multiContinuumQ1Submodule`. -/
theorem multiContinuumQ1Submodule_def (N : ℕ) (G : CartesianBoxGrid d a b) :
    (multiContinuumQ1Submodule N G : Set (MultiContinuumSpace N (FiniteElement.openBox a b))) =
      {p | ∀ i : Fin N, p i ∈ bilinearQ1Submodule G} := by rfl

/-- Membership characterization for `multiContinuumQ1Submodule`. -/
@[simp, grind =] theorem mem_multiContinuumQ1Submodule_iff {N : ℕ} (G : CartesianBoxGrid d a b)
    {p : MultiContinuumSpace N (FiniteElement.openBox a b)} :
    p ∈ multiContinuumQ1Submodule N G ↔ ∀ i : Fin N, p i ∈ bilinearQ1Submodule G := by rfl

/-- Inserting `v_i ∈ bilinearQ1Submodule G` in the `i`-th continuum slot and `0` elsewhere yields
a multi-continuum element in `multiContinuumQ1Submodule N G`. -/
theorem exists_single_mem_multiContinuumQ1Submodule (N : ℕ) (G : CartesianBoxGrid d a b)
    (i : Fin N) {v_i : RichardsSpace (FiniteElement.openBox a b)}
    (hv_i : v_i ∈ bilinearQ1Submodule G) :
    ∃ v : MultiContinuumSpace N (FiniteElement.openBox a b),
      v ∈ multiContinuumQ1Submodule N G ∧ v i = v_i ∧ ∀ j ≠ i, v j = 0 := by
  let g : Fin N → RichardsSpace (FiniteElement.openBox a b) := Pi.single i v_i
  obtain ⟨v, hv_def⟩ : ∃ v : MultiContinuumSpace N (FiniteElement.openBox a b), ∀ j, v j = g j :=
    ⟨WithLp.toLp 2 g, fun _ ↦ rfl⟩
  refine ⟨v, fun j ↦ ?_, ?_, fun j hj ↦ ?_⟩
  · rw [hv_def j]; by_cases hji : j = i
    · subst hji; simpa only [g, Pi.single_eq_same (M := fun _ : Fin N ↦
        RichardsSpace (FiniteElement.openBox a b))] using hv_i
    · rw [show g j = 0 from Pi.single_eq_of_ne (M := fun _ : Fin N ↦
        RichardsSpace (FiniteElement.openBox a b)) hji v_i]
      exact Submodule.zero_mem _
  · rw [hv_def i]
    exact Pi.single_eq_same (M := fun _ : Fin N ↦ RichardsSpace (FiniteElement.openBox a b)) i v_i
  · rw [hv_def j]; exact Pi.single_eq_of_ne
      (M := fun _ : Fin N ↦ RichardsSpace (FiniteElement.openBox a b)) hj v_i

/-- Uniform essential $W^{1,\infty}$ boundedness on `multiContinuumQ1Submodule N G` across all
continua `i : Fin N` almost everywhere on `openBox a b`. -/
theorem exists_value_gradient_ae_le_of_mem_multiContinuumQ1Submodule {N : ℕ}
    (G : CartesianBoxGrid d a b) {p : MultiContinuumSpace N (FiniteElement.openBox a b)}
    (hp : p ∈ multiContinuumQ1Submodule N G) :
    ∃ M_val ≥ (0 : ℝ), ∃ M_grad ≥ (0 : ℝ),
      ∀ᵐ x ∂volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))),
        ∀ i : Fin N,
          |TauCeti.W1p.value (p i).1 x| ≤ M_val ∧ ‖TauCeti.W1p.gradient (p i).1 x‖ ≤ M_grad := by
  choose m_val hm_val hrest using fun i : Fin N ↦
    exists_value_gradient_ae_le_of_mem_bilinearQ1Submodule G (hp i)
  choose m_grad hm_grad hae using hrest
  refine ⟨∑ i : Fin N, m_val i, Finset.sum_nonneg fun i _ ↦ hm_val i,
    ∑ i : Fin N, m_grad i, Finset.sum_nonneg fun i _ ↦ hm_grad i, ae_all_iff.mpr fun i ↦ ?_⟩
  filter_upwards [hae i] with x hx
  exact ⟨hx.1.trans (Finset.single_le_sum (fun j _ ↦ hm_val j) (Finset.mem_univ i)),
    hx.2.trans (Finset.single_le_sum (fun j _ ↦ hm_grad j) (Finset.mem_univ i))⟩

variable (N : ℕ)

/-- Linear equivalence `multiContinuumQ1Submodule N G ≃ₗ[ℝ] (Fin N → bilinearQ1Submodule G)`. -/
def multiContinuumQ1Equiv (G : CartesianBoxGrid d a b) :
    multiContinuumQ1Submodule N G ≃ₗ[ℝ] (Fin N → bilinearQ1Submodule G) where
  toFun p i := ⟨p.1 i, p.2 i⟩
  invFun q := ⟨WithLp.toLp 2 (fun i ↦ (q i).1), fun i ↦ (q i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext (PiLp.ext fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

/-- Coordinatewise evaluation of `multiContinuumQ1Equiv`. -/
@[simp, grind =] theorem multiContinuumQ1Equiv_apply (G : CartesianBoxGrid d a b)
    (p : multiContinuumQ1Submodule N G) (i : Fin N) :
    ((multiContinuumQ1Equiv N G p i : bilinearQ1Submodule G) :
      RichardsSpace (FiniteElement.openBox a b)) = p.1 i := by rfl

/-- Finite-dimensionality of `multiContinuumQ1Submodule N G`. -/
instance instFiniteDimensionalMultiContinuumQ1Submodule (G : CartesianBoxGrid d a b) :
    FiniteDimensional ℝ (multiContinuumQ1Submodule N G) :=
  FiniteDimensional.of_injective (multiContinuumQ1Equiv N G).toLinearMap
    (multiContinuumQ1Equiv N G).injective

/-- Topological closedness of `multiContinuumQ1Submodule N G`. -/
theorem isClosed_multiContinuumQ1Submodule (G : CartesianBoxGrid d a b) :
    IsClosed (multiContinuumQ1Submodule N G :
      Set (MultiContinuumSpace N (FiniteElement.openBox a b))) :=
  Submodule.isClosed_of_finiteDimensional (multiContinuumQ1Submodule N G)

/-- Completeness of `multiContinuumQ1Submodule N G`. -/
instance instCompleteSpaceMultiContinuumQ1Submodule (G : CartesianBoxGrid d a b) :
    CompleteSpace (multiContinuumQ1Submodule N G) :=
  (isClosed_multiContinuumQ1Submodule N G).completeSpace_coe

/-- Embedded finite-dimensional `[L^2(openBox a b)]^N` subspace representing $\mathbf{V}_h$. -/
def multiContinuumQ1L2Submodule (G : CartesianBoxGrid d a b) :
    Submodule ℝ (MultiContinuumL2 N (FiniteElement.openBox a b)) :=
  LinearMap.range ((multiContinuumValueL N (FiniteElement.openBox a b)).comp
    (multiContinuumQ1Submodule N G).subtypeL).toLinearMap

/-- Definitional unfolding of `multiContinuumQ1L2Submodule`. -/
theorem multiContinuumQ1L2Submodule_def (G : CartesianBoxGrid d a b) :
    multiContinuumQ1L2Submodule N G =
      LinearMap.range ((multiContinuumValueL N (FiniteElement.openBox a b)).comp
        (multiContinuumQ1Submodule N G).subtypeL).toLinearMap := by rfl

/-- Membership characterization for `multiContinuumQ1L2Submodule`. -/
@[simp, grind =] theorem mem_multiContinuumQ1L2Submodule_iff (G : CartesianBoxGrid d a b)
    {y : MultiContinuumL2 N (FiniteElement.openBox a b)} :
    y ∈ multiContinuumQ1L2Submodule N G ↔ ∃ p ∈ multiContinuumQ1Submodule N G,
      multiContinuumValueL N (FiniteElement.openBox a b) p = y :=
  ⟨fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, h⟩⟩

/-- Finite-dimensionality of `multiContinuumQ1L2Submodule N G`. -/
instance instFiniteDimensionalMultiContinuumQ1L2Submodule (G : CartesianBoxGrid d a b) :
    FiniteDimensional ℝ (multiContinuumQ1L2Submodule N G) :=
  LinearMap.finiteDimensional_range ((multiContinuumValueL N (FiniteElement.openBox a b)).comp
    (multiContinuumQ1Submodule N G).subtypeL).toLinearMap

/-- Completeness of `multiContinuumQ1L2Submodule N G`. -/
instance instCompleteSpaceMultiContinuumQ1L2Submodule (G : CartesianBoxGrid d a b) :
    CompleteSpace (multiContinuumQ1L2Submodule N G) :=
  FiniteDimensional.completeSpace ℝ (multiContinuumQ1L2Submodule N G)

private def multiContinuumQ1L2Equiv (G : CartesianBoxGrid d a b) :
    multiContinuumQ1Submodule N G ≃ₗ[ℝ] multiContinuumQ1L2Submodule N G :=
  LinearEquiv.ofInjective
    ((multiContinuumValueL N (FiniteElement.openBox a b)).comp
      (multiContinuumQ1Submodule N G).subtypeL).toLinearMap
    ((multiContinuumValueL_injective N (FiniteElement.openBox a b)).comp Subtype.val_injective)

/-- Subtype-valued $[L^2(\Omega)]^N$ projection onto `multiContinuumQ1Submodule N G`. -/
def fineGridL2ProjOnto (G : CartesianBoxGrid d a b) :
    MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ] multiContinuumQ1Submodule N G :=
  (LinearMap.toContinuousLinearMap (multiContinuumQ1L2Equiv N G).symm.toLinearMap).comp
    ((multiContinuumQ1L2Submodule N G).starProjection.codRestrict
      (multiContinuumQ1L2Submodule N G)
      (Submodule.starProjection_apply_mem (multiContinuumQ1L2Submodule N G)))

/-- Canonical $[L^2(\Omega)]^N$ orthogonal projection operator $P_h$ onto $\mathbf{V}_h$. -/
def fineGridL2Proj (G : CartesianBoxGrid d a b) :
    MultiContinuumL2 N (FiniteElement.openBox a b) →L[ℝ]
      MultiContinuumSpace N (FiniteElement.openBox a b) :=
  (multiContinuumQ1Submodule N G).subtypeL.comp (fineGridL2ProjOnto N G)

/-- Definitional unfolding of `fineGridL2Proj` via `fineGridL2ProjOnto`. -/
theorem fineGridL2Proj_def (G : CartesianBoxGrid d a b)
    (u : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    fineGridL2Proj N G u = (fineGridL2ProjOnto N G u).1 := by rfl

/-- Every projected element `fineGridL2Proj N G u` belongs to `multiContinuumQ1Submodule N G`. -/
theorem fineGridL2Proj_mem (G : CartesianBoxGrid d a b)
    (u : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    fineGridL2Proj N G u ∈ multiContinuumQ1Submodule N G := (fineGridL2ProjOnto N G u).2

/-- Embedding `fineGridL2Proj N G u` into `[L^2(openBox a b)]^N` via `multiContinuumValueL`
recovers `Submodule.starProjection` onto `multiContinuumQ1L2Submodule N G`. -/
@[simp, grind =] theorem multiContinuumValueL_fineGridL2Proj (G : CartesianBoxGrid d a b)
    (u : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    multiContinuumValueL N (FiniteElement.openBox a b) (fineGridL2Proj N G u) =
      (multiContinuumQ1L2Submodule N G).starProjection u :=
  congrArg Subtype.val ((multiContinuumQ1L2Equiv N G).apply_symm_apply
    ⟨(multiContinuumQ1L2Submodule N G).starProjection u,
      Submodule.starProjection_apply_mem (multiContinuumQ1L2Submodule N G) u⟩)

/-- $[L^2(\Omega)]^N$-orthogonality $(u - P_h u, w)_{[L^2(\Omega)]^N} = 0$ for every test
function `w ∈ multiContinuumQ1Submodule N G`. -/
theorem inner_sub_fineGridL2Proj_eq_zero (G : CartesianBoxGrid d a b)
    (u : MultiContinuumL2 N (FiniteElement.openBox a b))
    {w : MultiContinuumSpace N (FiniteElement.openBox a b)}
    (hw : w ∈ multiContinuumQ1Submodule N G) :
    ⟪u - multiContinuumValueL N (FiniteElement.openBox a b) (fineGridL2Proj N G u),
      multiContinuumValueL N (FiniteElement.openBox a b) w⟫_ℝ = 0 := by
  rw [multiContinuumValueL_fineGridL2Proj]
  exact Submodule.starProjection_inner_eq_zero u _ ⟨⟨w, hw⟩, rfl⟩

/-- Galerkin $[L^2(\Omega)]^N$ projection identity $(P_h u, w)_{[L^2(\Omega)]^N} =
(u, w)_{[L^2(\Omega)]^N}$ for every `w ∈ multiContinuumQ1Submodule N G`. -/
theorem inner_fineGridL2Proj_eq (G : CartesianBoxGrid d a b)
    (u : MultiContinuumL2 N (FiniteElement.openBox a b))
    {w : MultiContinuumSpace N (FiniteElement.openBox a b)}
    (hw : w ∈ multiContinuumQ1Submodule N G) :
    ⟪multiContinuumValueL N (FiniteElement.openBox a b) (fineGridL2Proj N G u),
      multiContinuumValueL N (FiniteElement.openBox a b) w⟫_ℝ =
      ⟪u, multiContinuumValueL N (FiniteElement.openBox a b) w⟫_ℝ := by
  have h0 := inner_sub_fineGridL2Proj_eq_zero N G u hw
  rw [inner_sub_left] at h0; linarith

/-- `fineGridL2Proj N G` reproduces every element `v ∈ multiContinuumQ1Submodule N G`. -/
theorem fineGridL2Proj_of_mem (G : CartesianBoxGrid d a b)
    {v : MultiContinuumSpace N (FiniteElement.openBox a b)}
    (hv : v ∈ multiContinuumQ1Submodule N G) :
    fineGridL2Proj N G (multiContinuumValueL N (FiniteElement.openBox a b) v) = v := by
  apply multiContinuumValueL_injective N (FiniteElement.openBox a b)
  rw [multiContinuumValueL_fineGridL2Proj]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨⟨v, hv⟩, rfl⟩

/-- $[L^2(\Omega)]^N$ contractivity $\|P_h u\|_{[L^2(\Omega)]^N} \le \|u\|_{[L^2(\Omega)]^N}$. -/
theorem norm_fineGridL2Proj_L2_le (G : CartesianBoxGrid d a b)
    (u : MultiContinuumL2 N (FiniteElement.openBox a b)) :
    ‖multiContinuumValueL N (FiniteElement.openBox a b) (fineGridL2Proj N G u)‖ ≤ ‖u‖ := by
  rw [multiContinuumValueL_fineGridL2Proj]
  exact (multiContinuumQ1L2Submodule N G).norm_starProjection_apply_le u

end MultiContinuumQ1

/-! ### 3. Explicit Piecewise Multilinear Pyramid Witness in `bilinearQ1Submodule` -/

section NonTrivialityWitness

private lemma eq_zero_on_openBox_of_ae_zero {d : ℕ} {c₁ c₂ : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (hae : ∀ᵐ x ∂volume.restrict (FiniteElement.openBox c₁ c₂ : Set (EuclideanSpace ℝ (Fin d))),
      f x = 0) : ∀ x ∈ FiniteElement.openBox c₁ c₂, f x = 0 := by
  intro x hx; by_contra hne
  refine ((isOpen_ne_fun hf continuous_const).inter
    (FiniteElement.openBox c₁ c₂).isOpen).measure_ne_zero volume ⟨x, hne, hx⟩ ?_
  rw [← Measure.restrict_apply (isOpen_ne_fun hf continuous_const).measurableSet]
  exact ae_iff.mp hae

private def tent1D (t₀ t₁ t₂ s : ℝ) : ℝ :=
  max 0 (min ((s - t₀) / (t₁ - t₀)) ((t₂ - s) / (t₂ - t₁)))

private lemma tent1D_le_one {t₀ t₁ t₂ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂) (s : ℝ) :
    tent1D t₀ t₁ t₂ s ≤ 1 := by
  refine max_le zero_le_one ?_; rcases le_or_gt s t₁ with hs | hs
  · exact min_le_of_left_le ((div_le_one (sub_pos.mpr h₀₁)).mpr (by linarith))
  · exact min_le_of_right_le ((div_le_one (sub_pos.mpr h₁₂)).mpr (by linarith))

private lemma tent1D_of_le_left {t₀ t₁ t₂ s : ℝ} (h₀₁ : t₀ < t₁) (hs : s ≤ t₀) :
    tent1D t₀ t₁ t₂ s = 0 :=
  max_eq_left (min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

private lemma tent1D_of_right_le {t₀ t₁ t₂ s : ℝ} (h₁₂ : t₁ < t₂) (hs : t₂ ≤ s) :
    tent1D t₀ t₁ t₂ s = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

private lemma tent1D_eq_left_of_mem_Ioo {t₀ t₁ t₂ s : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂)
    (hs : s ∈ Ioo t₀ t₁) : tent1D t₀ t₁ t₂ s = (-t₀ / (t₁ - t₀)) + (1 / (t₁ - t₀)) * s := by
  rw [tent1D, min_eq_left (((div_le_one (sub_pos.mpr h₀₁)).mpr (by linarith [hs.2])).trans
      ((one_le_div (sub_pos.mpr h₁₂)).mpr (by linarith [hs.2]))),
    max_eq_right (div_nonneg (by linarith [hs.1]) (by linarith))]; ring

private lemma tent1D_eq_right_of_mem_Ioo {t₀ t₁ t₂ s : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂)
    (hs : s ∈ Ioo t₁ t₂) : tent1D t₀ t₁ t₂ s = (t₂ / (t₂ - t₁)) + (-1 / (t₂ - t₁)) * s := by
  rw [tent1D, min_eq_right (((div_le_one (sub_pos.mpr h₁₂)).mpr (by linarith [hs.1])).trans
      ((one_le_div (sub_pos.mpr h₀₁)).mpr (by linarith [hs.1]))),
    max_eq_right (div_nonneg (by linarith [hs.2]) (by linarith))]; ring

private lemma exists_lipschitzWith_tent1D (t₀ t₁ t₂ : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (tent1D t₀ t₁ t₂) := by
  have h₁ : LipschitzWith ‖(t₁ - t₀)⁻¹‖₊ (fun s : ℝ ↦ (s - t₀) / (t₁ - t₀)) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs,
        show (s₁ - t₀) / (t₁ - t₀) - (s₂ - t₀) / (t₁ - t₀) = (t₁ - t₀)⁻¹ * (s₁ - s₂) by ring,
        abs_mul]
  have h₂ : LipschitzWith ‖(t₂ - t₁)⁻¹‖₊ (fun s : ℝ ↦ (t₂ - s) / (t₂ - t₁)) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs,
        show (t₂ - s₁) / (t₂ - t₁) - (t₂ - s₂) / (t₂ - t₁) = -(t₂ - t₁)⁻¹ * (s₁ - s₂) by ring,
        abs_mul, abs_neg]
  exact ⟨_, (h₁.min h₂).const_max 0⟩

variable {d : ℕ} {a b : Fin d → ℝ}

private def knotIdx (G : CartesianBoxGrid d a b) (hcells : ∀ r : Fin d, 2 ≤ G.cells r)
    (k : Fin 3) (r : Fin d) : Fin (G.cells r + 1) := ⟨k, by have := hcells r; omega⟩

private lemma knot_zero_lt_one (G : CartesianBoxGrid d a b) (hcells : ∀ r : Fin d, 2 ≤ G.cells r)
    (r : Fin d) : G.knot r 0 < G.knot r (knotIdx G hcells 1 r) :=
  G.knot_strictMono r (Fin.lt_def.mpr (by simp [knotIdx]))

private lemma knot_one_lt_two (G : CartesianBoxGrid d a b) (hcells : ∀ r : Fin d, 2 ≤ G.cells r)
    (r : Fin d) : G.knot r (knotIdx G hcells 1 r) < G.knot r (knotIdx G hcells 2 r) :=
  G.knot_strictMono r (Fin.lt_def.mpr (by simp [knotIdx]))

/-- Tensor-product $\mathcal{Q}_1$ pyramid function centered at `(knot r 1)_r`. -/
def gridTentFun (G : CartesianBoxGrid d a b) (hcells : ∀ r : Fin d, 2 ≤ G.cells r)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin d, tent1D (G.knot r 0) (G.knot r (knotIdx G hcells 1 r))
    (G.knot r (knotIdx G hcells 2 r)) (x r)

private lemma exists_lipschitzWith_gridTentFun (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) :
    ∃ L : ℝ≥0, LipschitzWith L (gridTentFun G hcells) := by
  let f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun r x ↦
    tent1D (G.knot r 0) (G.knot r (knotIdx G hcells 1 r)) (G.knot r (knotIdx G hcells 2 r)) (x r)
  have hfbdd : ∀ r x, |f r x| ≤ 1 := fun r x ↦ (abs_of_nonneg (le_max_left 0 _)).trans_le
    (tent1D_le_one (knot_zero_lt_one G hcells r) (knot_one_lt_two G hcells r) (x r))
  have hfin : ∀ S : Finset (Fin d), (∀ x, |∏ r ∈ S, f r x| ≤ 1) ∧
      ∃ C ≥ (0 : ℝ), ∀ x y, |(∏ r ∈ S, f r x) - (∏ r ∈ S, f r y)| ≤ C * ‖x - y‖ := by
    classical
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ by simp, 0, le_rfl, fun _ _ ↦ by simp⟩
    | insert r S hr ih =>
      obtain ⟨hbS, CS, hCS0, hlipS⟩ := ih
      obtain ⟨Kr, hKr⟩ := exists_lipschitzWith_tent1D (G.knot r 0)
        (G.knot r (knotIdx G hcells 1 r)) (G.knot r (knotIdx G hcells 2 r))
      refine ⟨fun x ↦ ?_, (Kr : ℝ) + CS, add_nonneg Kr.coe_nonneg hCS0, fun x y ↦ ?_⟩
      · rw [Finset.prod_insert hr, abs_mul]
        nlinarith [hfbdd r x, hbS x, abs_nonneg (f r x), abs_nonneg (∏ i ∈ S, f i x)]
      · have hlipr : |f r x - f r y| ≤ (Kr : ℝ) * ‖x - y‖ := by
          have hd := hKr.dist_le_mul (x r) (y r); rw [Real.dist_eq, Real.dist_eq] at hd
          exact hd.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) r) Kr.coe_nonneg)
        rw [Finset.prod_insert hr, Finset.prod_insert hr, show
          f r x * (∏ i ∈ S, f i x) - f r y * (∏ i ∈ S, f i y) = (f r x - f r y) *
            (∏ i ∈ S, f i x) + f r y * ((∏ i ∈ S, f i x) - (∏ i ∈ S, f i y)) by ring]
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        exact (add_le_add (mul_le_mul hlipr (hbS x) (abs_nonneg _) (by positivity))
          (mul_le_mul (hfbdd r y) (hlipS x y) (abs_nonneg _) zero_le_one)).trans_eq (by ring)
  obtain ⟨_, C, hC0, hC⟩ := hfin Finset.univ
  refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC0]; exact hC x y

private lemma gridTentFun_eq_zero_on_frontier (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    gridTentFun G hcells x = 0 := by
  rw [(FiniteElement.openBox a b).isOpen.frontier_eq, Set.mem_sdiff] at hx
  have hcl_sub : closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {y : EuclideanSpace ℝ (Fin d) | ∀ r : Fin d, a r ≤ y r ∧ y r ≤ b r} := by
    refine closure_minimal (fun y hy r ↦ ?_) ?_
    · rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hy; exact ⟨(hy r).1.le, (hy r).2.le⟩
    · rw [show {y : EuclideanSpace ℝ (Fin d) | ∀ r : Fin d, a r ≤ y r ∧ y r ≤ b r} =
          ⋂ r : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y r) ⁻¹' Icc (a r) (b r) by
        ext y; simp [mem_Icc]]
      exact isClosed_iInter fun r ↦ isClosed_Icc.preimage (EuclideanSpace.proj r).continuous
  have hIcc := hcl_sub hx.1; have hnot := hx.2
  rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hnot; push Not at hnot
  obtain ⟨r, hr⟩ := hnot; refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  by_cases hleft : a r < x r
  · exact tent1D_of_right_le (knot_one_lt_two G hcells r)
      ((G.knot_mem_Icc r _).2.trans (hr hleft))
  · exact tent1D_of_le_left (knot_zero_lt_one G hcells r)
      (by rw [G.knot_zero r]; linarith [(hIcc r).1])

private lemma gridTentFun_cell_coordPoly (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) (K : G.CellIndex) :
    ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ 1),
      ∀ x ∈ G.cellBox K, gridTentFun G hcells x = q x := by
  have h1D : ∀ r : Fin d, ∃ c m : ℝ, ∀ s ∈ Ioo (G.knot r (K r).castSucc) (G.knot r (K r).succ),
      tent1D (G.knot r 0) (G.knot r (knotIdx G hcells 1 r)) (G.knot r (knotIdx G hcells 2 r)) s =
        c + m * s := fun r ↦ by
    let k₁ := knotIdx G hcells 1 r; let k₂ := knotIdx G hcells 2 r
    have h01 := knot_zero_lt_one G hcells r; have h12 := knot_one_lt_two G hcells r
    rcases eq_or_ne (K r : ℕ) 0 with hr0 | hr0
    · refine ⟨-G.knot r 0 / (G.knot r k₁ - G.knot r 0),
        1 / (G.knot r k₁ - G.knot r 0), fun s hs ↦ ?_⟩
      rw [show (K r).castSucc = 0 from Fin.ext (by simp [hr0]),
        show (K r).succ = k₁ from Fin.ext (by simp [k₁, knotIdx, hr0])] at hs
      exact tent1D_eq_left_of_mem_Ioo h01 h12 hs
    · rcases eq_or_ne (K r : ℕ) 1 with hr1 | hr1
      · refine ⟨G.knot r k₂ / (G.knot r k₂ - G.knot r k₁),
          -1 / (G.knot r k₂ - G.knot r k₁), fun s hs ↦ ?_⟩
        rw [show (K r).castSucc = k₁ from Fin.ext (by simp [k₁, knotIdx, hr1]),
          show (K r).succ = k₂ from Fin.ext (by simp [k₂, knotIdx, hr1])] at hs
        exact tent1D_eq_right_of_mem_Ioo h01 h12 hs
      · refine ⟨0, 0, fun s hs ↦ ?_⟩
        have hk2 : G.knot r k₂ ≤ G.knot r (K r).castSucc :=
          (G.knot_strictMono r).monotone (Fin.le_def.mpr (by simp [k₂, knotIdx]; omega))
        rw [tent1D_of_right_le h12 (hk2.trans hs.1.le)]; ring
  choose c m hcm using h1D
  refine ⟨fun x ↦ FiniteElement.monomialFun (fun _ : Fin d ↦ 1)
      (WithLp.toLp 2 (fun r ↦ c r + m r * x r)),
    FiniteElement.comp_axisAffine_mem_coordPolySubmodule c m
      (FiniteElement.monomialFun_mem_coordPolySubmodule fun _ ↦ le_rfl), fun x hx ↦ ?_⟩
  rw [CartesianBoxGrid.mem_cellBox_iff] at hx
  simp only [gridTentFun, FiniteElement.monomialFun_def, pow_one]
  exact Finset.prod_congr rfl fun r _ ↦ hcm r (x r) (hx r)

private lemma exists_w1p0_gridTentFun (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) : ∃ v : RichardsSpace (FiniteElement.openBox a b),
      TauCeti.W1p.value (v : TauCeti.W1p volume (FiniteElement.openBox a b) 2) =ᵐ[
        volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
        gridTentFun G hcells := by
  let Ω := FiniteElement.openBox a b
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    FiniteElement.isBounded_openBox a b
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨L, hlip⟩ := exists_lipschitzWith_gridTentFun G hcells
  have hmem_u := hlip.continuous.continuousOn.memLp_restrict_of_subset_isCompact
    hbdd.isCompact_closure Ω.isOpen.measurableSet subset_closure 2 (μ := volume)
  have hmem_D : MemLp (fderiv ℝ (gridTentFun G hcells)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound (measurable_fderiv ℝ (gridTentFun G hcells)).aestronglyMeasurable L
      (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hlip)
  obtain ⟨u, hu, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_u hmem_D
    hlip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  exact ⟨⟨u, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) hbdd
      hlip.continuous.continuousOn (fun _ hx ↦ gridTentFun_eq_zero_on_frontier G hcells hx) hu⟩,
    hu⟩

/-- Explicit conforming `RichardsSpace (FiniteElement.openBox a b)` element representing
`gridTentFun G hcells` on any grid with at least two cells in each coordinate direction. -/
def interiorTentElement (G : CartesianBoxGrid d a b) (hcells : ∀ r : Fin d, 2 ≤ G.cells r) :
    RichardsSpace (FiniteElement.openBox a b) := (exists_w1p0_gridTentFun G hcells).choose

/-- `interiorTentElement G hcells` agrees a.e. on `openBox a b` with `gridTentFun G hcells`. -/
theorem value_interiorTentElement_ae (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) :
    TauCeti.W1p.value (interiorTentElement G hcells :
      TauCeti.W1p volume (FiniteElement.openBox a b) 2) =ᵐ[
      volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))]
      gridTentFun G hcells := (exists_w1p0_gridTentFun G hcells).choose_spec

/-- Membership of `interiorTentElement G hcells` in `bilinearQ1Submodule G`. -/
theorem interiorTentElement_mem_bilinearQ1Submodule (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) :
    interiorTentElement G hcells ∈ bilinearQ1Submodule G := fun K ↦ by
  obtain ⟨q, hq, hqK⟩ := gridTentFun_cell_coordPoly G hcells K; refine ⟨q, hq, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (G.cellBox_le_openBox K))
      (value_interiorTentElement_ae G hcells),
    ae_restrict_mem (G.cellBox K).isOpen.measurableSet] with x hx hxK
  exact hx.trans (hqK x hxK)

/-- Nonvanishing `interiorTentElement G hcells ≠ 0` whenever every coordinate has `≥ 2` cells. -/
theorem interiorTentElement_ne_zero (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) : interiorTentElement G hcells ≠ 0 := by
  intro h0
  let x_peak : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun r ↦ G.knot r (knotIdx G hcells 1 r))
  have hx_mem : x_peak ∈ FiniteElement.openBox a b :=
    (FiniteElement.mem_openBox_iff).mpr fun r ↦ ⟨G.knot_zero r ▸ knot_zero_lt_one G hcells r,
      G.knot_last r ▸ G.knot_strictMono r
        (Fin.lt_def.mpr (by simp [knotIdx, Fin.val_last]; have := hcells r; omega))⟩
  have hpeak_val : gridTentFun G hcells x_peak = 1 := by
    simp only [gridTentFun, x_peak]
    exact Finset.prod_eq_one fun r _ ↦ by
      simp only [tent1D, div_self (sub_ne_zero.mpr (knot_zero_lt_one G hcells r).ne'),
        div_self (sub_ne_zero.mpr (knot_one_lt_two G hcells r).ne'), min_self,
        max_eq_right zero_le_one]
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
    (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))
  have h0_ae : (TauCeti.W1p0.valueL (interiorTentElement G hcells) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μΩ] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [h0, map_zero]; exact Lp.coeFn_zero ℝ 2 μΩ
  have hae0 : ∀ᵐ x ∂μΩ, gridTentFun G hcells x = 0 := by
    filter_upwards [(value_interiorTentElement_ae G hcells).symm, h0_ae] with x hx h0x
    rw [hx, ← TauCeti.W1p0.valueL_apply, h0x, Pi.zero_apply]
  obtain ⟨_, hlip⟩ := exists_lipschitzWith_gridTentFun G hcells
  linarith [eq_zero_on_openBox_of_ae_zero hlip.continuous hae0 x_peak hx_mem]

/-- Non-triviality of `bilinearQ1Submodule G` whenever every coordinate has at least two cells. -/
theorem nontrivial_bilinearQ1Submodule (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) : Nontrivial (bilinearQ1Submodule G) :=
  ⟨⟨⟨interiorTentElement G hcells, interiorTentElement_mem_bilinearQ1Submodule G hcells⟩, 0,
    fun h ↦ interiorTentElement_ne_zero G hcells (congrArg Subtype.val h)⟩⟩

/-- Non-triviality of `multiContinuumQ1Submodule N G` for `0 < N` and `∀ r, 2 ≤ G.cells r`. -/
theorem nontrivial_multiContinuumQ1Submodule {N : ℕ} (hN : 0 < N) (G : CartesianBoxGrid d a b)
    (hcells : ∀ r : Fin d, 2 ≤ G.cells r) : Nontrivial (multiContinuumQ1Submodule N G) := by
  obtain ⟨w, hw_mem, hw_eq, -⟩ := exists_single_mem_multiContinuumQ1Submodule N G ⟨0, hN⟩
    (interiorTentElement_mem_bilinearQ1Submodule G hcells)
  exact ⟨⟨⟨w, hw_mem⟩, 0, fun h ↦ interiorTentElement_ne_zero G hcells
    (hw_eq ▸ congrArg (fun z : multiContinuumQ1Submodule N G ↦ z.1 ⟨0, hN⟩) h)⟩⟩

/-- Canonical `n × n` uniform rectangular mesh on the planar unit square $(0, 1)^2$. -/
@[expose]
def unitSquareUniformGrid (n : ℕ) (hn : 0 < n) : CartesianBoxGrid 2 0 1 :=
  uniformCartesianBoxGrid (fun _ ↦ zero_lt_one) (fun _ ↦ n) (fun _ ↦ hn)

/-- Definitional unfolding of `unitSquareUniformGrid`. -/
theorem unitSquareUniformGrid_def (n : ℕ) (hn : 0 < n) :
    unitSquareUniformGrid n hn =
      uniformCartesianBoxGrid (fun _ ↦ zero_lt_one) (fun _ ↦ n) (fun _ ↦ hn) := by rfl

/-- Non-triviality of `bilinearQ1Submodule` on the `2 × 2` planar unit-square grid. -/
theorem nontrivial_bilinearQ1Submodule_unitSquare :
    Nontrivial (bilinearQ1Submodule (unitSquareUniformGrid 2 Nat.two_pos)) :=
  nontrivial_bilinearQ1Submodule (unitSquareUniformGrid 2 Nat.two_pos) (fun _ ↦ le_rfl)

end NonTrivialityWitness

end Papers.arxiv_2205_11294
