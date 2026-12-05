module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinzhuang Yi, Shumon Koga, Bogdan Gavrea,
   Nikolay Atanasov, "Control Synthesis for Stability and Safety by Differential Complementarity
   Problem", arXiv:2210.01978 (v3), https://arxiv.org/abs/2210.01978, DOI:
   https://doi.org/10.1109/LCSYS.2022.3228726. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2210_01978.DcpControl
public import Papers.arxiv_2210_01978.Defs
public import Papers.arxiv_2210_01978.LocallyLipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibrium Analysis for the Modified CLF-CBF-DCP Controller

Existence of safety-preserving perturbation directions under the rank condition on `G(x)` (both
abstract orthogonal and explicit null-space basis forms), invariance of the CBF complementarity
inner product, closed-loop decomposition, elimination and equivalence of non-origin interior
equilibria, full boundary equilibrium characterization, topological closure equivalence for
`dcpLimitBoundarySet`, compact-boundary regularity, and an unbounded-boundary counterexample for
*Control Synthesis for Stability and Safety by Differential Complementarity Problem*
(`arXiv:2210.01978v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01978.exists_perturbation_of_rank_ge_two`,
  `Papers.arxiv_2210_01978.exists_perturbation_of_rank_ge_two_nullBasis`:
  existence of a nonzero perturbation direction orthogonal to `ker (G x)` and annihilated by
  `ODE.lieDerivMap G h x` whenever `2 ≤ Module.finrank ℝ (LinearMap.range (G x).toLinearMap)`,
  together with the explicit null-space basis formulation matching Eq. `\eqref{eq:assumption3}`.
* `Papers.arxiv_2210_01978.lieDerivG_modifiedWh`,
  `Papers.arxiv_2210_01978.dcpClosedFormUh_modifiedWh`,
  `Papers.arxiv_2210_01978.dcpModifiedClosedLoop_eq`,
  `Papers.arxiv_2210_01978.dcpUnforcedField_zero`,
  `Papers.arxiv_2210_01978.dcpModifiedClosedLoop_zero`: invariance of the CBF inner product,
  closed-loop decomposition, and equilibrium property at the origin.
* `Papers.arxiv_2210_01978.inner_gradient_V_unforced_of_uh_zero`,
  `Papers.arxiv_2210_01978.inner_gradient_h_unforced_of_uh_pos`,
  `Papers.arxiv_2210_01978.dcpModifiedClosedLoop_eq_zero_props`,
  `Papers.arxiv_2210_01978.dcpModifiedClosedLoop_eq_zero_iff`,
  `Papers.arxiv_2210_01978.prop_no_interior_equilibria`,
  `Papers.arxiv_2210_01978.prop_interior_equilibria_iff`: CLF/CBF identities along the
  unperturbed vector field, full boundary-equilibrium characterization on `D \ {0}`, and
  exact interior-equilibrium equivalence in `interior (Dynamics.safeSet h)`.
* `Papers.arxiv_2210_01978.mem_dcpActiveBoundarySet_of_closedLoop_eq_zero`,
  `Papers.arxiv_2210_01978.mem_dcpLimitBoundarySet_iff_mem_closure`,
  `Papers.arxiv_2210_01978.no_nonzero_equilibria_of_activeBoundarySet_empty`,
  `Papers.arxiv_2210_01978.no_nonzero_equilibria_of_gain_gt`,
  `Papers.arxiv_2210_01978.prop_local_equilibria`,
  `Papers.arxiv_2210_01978.dcpActiveBoundarySet_reg_of_compact_frontier`,
  `Papers.arxiv_2210_01978.prop_local_equilibria_of_compact_frontier`: equilibrium elimination,
  topological closure characterization of `dcpLimitBoundarySet`, localization to
  `dcpResidualEquilibriaSet`, and automatic regularity on compact boundaries.
* `Papers.arxiv_2210_01978.counterexample_prop5_unbounded_boundary`: explicit planar system with
  unbounded safe-set boundary where `inf_{x ∈ X} ‖G x (w_p x)‖ = 0`,
  `inf_{x ∈ X} u_h(x) * ‖G x (w_p x)‖ = 0`, `sup_{x ∈ X} ‖F_u x‖ = ∞`, and arbitrarily large gain
  `k > 6` still admits non-origin equilibria outside `dcpResidualEquilibriaSet` for `ν = 1 / 2`.
* `Papers.arxiv_2210_01978.counterexample_empty_activeBoundarySet_nonpos_gain`: explicit planar
  system where `dcpActiveBoundarySet` is empty yet non-origin closed-loop equilibria exist at
  `k = 0` and for every `k < 0`, demonstrating sharpness of the `0 < k` hypothesis in
  `no_nonzero_equilibria_of_activeBoundarySet_empty` and `prop_local_equilibria`.

## Source correspondence

* `tex/DCP_control.tex` (`arXiv:2210.01978v3`):
  - `\label{wp-cond}`, `\label{eq:assumption3}`, and Assumption 3:
    `exists_perturbation_of_rank_ge_two`, `exists_perturbation_of_rank_ge_two_nullBasis`.
  - `\label{sel: bfw}`, `\label{sys: cl}`: `lieDerivG_modifiedWh`,
    `dcpClosedFormUh_modifiedWh`, `dcpModifiedClosedLoop_eq`, `dcpUnforcedField_zero`,
    `dcpModifiedClosedLoop_zero`.
  - `\label{le: no_int}` (Proposition 4): `inner_gradient_V_unforced_of_uh_zero`,
    `inner_gradient_h_unforced_of_uh_pos`, `dcpModifiedClosedLoop_eq_zero_props`,
    `dcpModifiedClosedLoop_eq_zero_iff`, `prop_no_interior_equilibria`,
    `prop_interior_equilibria_iff`.
  - `\label{criteria: k}`, `\label{criteria: relax_k}`, `\label{local_equilibria}` (Proposition 5):
    `mem_dcpActiveBoundarySet_of_closedLoop_eq_zero`, `mem_dcpLimitBoundarySet_iff_mem_closure`,
    `no_nonzero_equilibria_of_activeBoundarySet_empty`, `no_nonzero_equilibria_of_gain_gt`,
    `prop_local_equilibria`, `dcpActiveBoundarySet_reg_of_compact_frontier`,
    `prop_local_equilibria_of_compact_frontier`.

## Formalization notes

See `Papers/arxiv-2210.01978/README.md` (`## Formalization Notes`) for the unbounded-boundary
and empty-active-set hypothesis clarifications in `\label{local_equilibria}` witnessed by
`counterexample_prop5_unbounded_boundary` and
`counterexample_empty_activeBoundarySet_nonpos_gain`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2210_01978

/-! ### Existence of Perturbation Direction under Rank Condition -/

section PerturbationExistence

/-- If the input matrix `G x` has rank at least two, then there exists a control perturbation
`w_p` orthogonal to `ker (G x)` that lies in the null space of `ODE.lieDerivMap G h x` while
producing a nonzero velocity `G x w_p`. -/
theorem exists_perturbation_of_rank_ge_two {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range (G x).toLinearMap)) :
    ∃ w_p : EuclideanSpace ℝ (Fin m),
      w_p ∈ (LinearMap.ker (G x).toLinearMap)ᗮ ∧
        ODE.lieDerivMap G h x w_p = 0 ∧ G x w_p ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (G x).toLinearMap
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range L
  let φ : R →ₗ[ℝ] ℝ := (fderiv ℝ h x).toLinearMap.comp R.subtype
  have hrn :
      Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ (LinearMap.ker φ) =
        Module.finrank ℝ R :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    calc
      Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ ℝ :=
        Submodule.finrank_le (LinearMap.range φ)
      _ = 1 := Module.finrank_self ℝ
  have hR_ge : 2 ≤ Module.finrank ℝ R := hrank
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    omega
  have : Nontrivial (LinearMap.ker φ) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨z, hz_ne⟩ := exists_ne (0 : LinearMap.ker φ)
  let v : EuclideanSpace ℝ (Fin n) := z.1.1
  have hv_ne : v ≠ 0 := fun hv0 ↦ hz_ne (Subtype.ext (Subtype.ext hv0))
  have hv_mem : v ∈ R := z.1.2
  have hv_ker : fderiv ℝ h x v = 0 := LinearMap.mem_ker.mp z.2
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hv_mem
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.ker L
  have hsup : K ⊔ Kᗮ = ⊤ := K.sup_orthogonal_of_hasOrthogonalProjection
  have hu_mem : u ∈ K ⊔ Kᗮ := by
    rw [hsup]
    trivial
  obtain ⟨u_ker, hu_ker, w_p, hw_p, hsum⟩ := Submodule.mem_sup.mp hu_mem
  have hG_ker : G x u_ker = 0 := LinearMap.mem_ker.mp hu_ker
  have hG_wp : G x w_p = v := by
    have h1 : G x u_ker + G x w_p = G x u := by
      rw [← map_add, hsum]
    rw [hG_ker, zero_add] at h1
    exact h1.trans hu
  refine ⟨w_p, hw_p, ?_, ?_⟩
  · rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, hG_wp, hv_ker]
  · rw [hG_wp]
    exact hv_ne

/-- Explicit null-space basis formulation of perturbation existence matching Eq.
`\eqref{eq:assumption3}`: under `2 ≤ rank (G x)`, there exists an orthonormal basis `N` of
`ker (G x)` whose columns span `ker (G x)`; for any spanning family `N : Fin r → ℝᵐ` of
`ker (G x)`, there exists a nonzero `w_p` satisfying `ODE.lieDerivMap G h x w_p = 0` and
`∀ i, ⟪N i, w_p⟫ = 0`; and any nonzero `w_p` satisfying `∀ i, ⟪N i, w_p⟫ = 0` satisfies
`G x w_p ≠ 0` (yielding `\eqref{wp-cond}`). -/
theorem exists_perturbation_of_rank_ge_two_nullBasis {n m : ℕ}
    {G : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hrank : 2 ≤ Module.finrank ℝ (LinearMap.range (G x).toLinearMap)) :
    (∃ N : OrthonormalBasis
        (Fin (Module.finrank ℝ (LinearMap.ker (G x).toLinearMap))) ℝ
        (LinearMap.ker (G x).toLinearMap),
      Submodule.span ℝ (Set.range fun i ↦ (N i : EuclideanSpace ℝ (Fin m))) =
        LinearMap.ker (G x).toLinearMap) ∧
    (∀ {r : ℕ} (N : Fin r → EuclideanSpace ℝ (Fin m)),
      Submodule.span ℝ (Set.range N) = LinearMap.ker (G x).toLinearMap →
      (∃ w_p : EuclideanSpace ℝ (Fin m),
        w_p ≠ 0 ∧ ODE.lieDerivMap G h x w_p = 0 ∧ ∀ i : Fin r, inner ℝ (N i) w_p = 0) ∧
      (∀ w_p : EuclideanSpace ℝ (Fin m),
        w_p ≠ 0 → (∀ i : Fin r, inner ℝ (N i) w_p = 0) → G x w_p ≠ 0)) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.ker (G x).toLinearMap
  refine ⟨⟨stdOrthonormalBasis ℝ K, ?_⟩, fun {r} N hspan ↦ ⟨?_, ?_⟩⟩
  · let N₀ := stdOrthonormalBasis ℝ K
    have hrange : Set.range (fun i ↦ (N₀ i : EuclideanSpace ℝ (Fin m))) =
        K.subtype '' Set.range N₀ := by
      ext v
      simp [Set.mem_image, Set.mem_range]
    rw [hrange, ← Submodule.map_span, ← N₀.coe_toBasis, N₀.toBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  · obtain ⟨w_p, hw_orth, hw_lie, hw_G⟩ := exists_perturbation_of_rank_ge_two h hrank
    refine ⟨w_p, fun hw0 ↦ hw_G (by rw [hw0, map_zero]), hw_lie, fun i ↦ ?_⟩
    have hNi : N i ∈ K := by
      dsimp only [K]
      rw [← hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    exact (Submodule.mem_orthogonal K w_p).mp hw_orth (N i) hNi
  · intro w_p hw_ne hw_orth hG0
    have hw_ker : w_p ∈ K := LinearMap.mem_ker.mpr hG0
    have hw_orth_K : w_p ∈ Kᗮ := by
      rw [show K = Submodule.span ℝ (Set.range N) from hspan.symm, Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact hw_orth i
      | zero => exact inner_zero_left w_p
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, starRingEnd_apply, star_trivial, ha, mul_zero]
    have hw_bot : w_p ∈ K ⊓ Kᗮ := ⟨hw_ker, hw_orth_K⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hw_bot
    exact hw_ne hw_bot

end PerturbationExistence

/-! ### Invariance of CBF Inner Product and Closed-Loop Decomposition -/

section ClosedLoopDecomposition

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {V h : EuclideanSpace ℝ (Fin n) → ℝ}
variable {α_l α_h : ℝ → ℝ}
variable {w_p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x : EuclideanSpace ℝ (Fin n)} {k : ℝ}

/-- Adding a perturbation `k • w_p x` in the null space of `ODE.lieDerivMap G h x` leaves the CBF
inner product `ODE.lieDerivMap G h x (modifiedWh G h w_p x k)` equal to
`‖lieDerivGVec G h x‖ ^ 2`. -/
theorem lieDerivG_modifiedWh (hwp : ODE.lieDerivMap G h x (w_p x) = 0) :
    ODE.lieDerivMap G h x (modifiedWh G h w_p x k) = ‖lieDerivGVec G h x‖ ^ 2 := by
  rw [modifiedWh_apply, map_add, map_smul, hwp, smul_zero, add_zero, lieDerivMap_lieDerivGVec]

/-- When `ODE.lieDerivMap G h x (w_p x) = 0`, the CBF control magnitude computed with `modifiedWh`
agrees with `dcpNaiveUh`. -/
theorem dcpClosedFormUh_modifiedWh (hwp : ODE.lieDerivMap G h x (w_p x) = 0) :
    dcpClosedFormUh f G h α_h (naiveWl G V) (fun y ↦ modifiedWh G h w_p y k) x
        (dcpNaiveUl f G V α_l x) =
      dcpNaiveUh f G V h α_l α_h x := by
  rw [dcpNaiveUh_def, dcpClosedFormUh_def, dcpClosedFormUh_def]
  rw [lieDerivG_modifiedWh hwp, lieDerivMap_lieDerivGVec]

/-- Closed-loop decomposition of `dcpModifiedClosedLoop` into the unperturbed vector field
`dcpUnforcedField` plus the tangential forcing term `(dcpNaiveUh * k) • G x (w_p x)`. -/
theorem dcpModifiedClosedLoop_eq (hwp : ODE.lieDerivMap G h x (w_p x) = 0) :
    dcpModifiedClosedLoop f G V h α_l α_h w_p x k =
      dcpUnforcedField f G V h α_l α_h x +
        (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) := by
  rw [dcpModifiedClosedLoop_def, ← dcpNaiveUl_def, dcpClosedFormUh_modifiedWh hwp]
  rw [dcpInput_apply, naiveWl_apply, modifiedWh_apply, dcpUnforcedField_def]
  rw [smul_add, smul_smul, ← add_assoc, map_add, map_smul, add_assoc]

/-- At the origin with `f 0 = 0`, the CLF control magnitude `dcpNaiveUl` vanishes. -/
theorem dcpNaiveUl_zero (hCLF : IsCLF f G D V α_l) (hf0 : f 0 = 0) :
    dcpNaiveUl f G V α_l 0 = 0 := by
  obtain ⟨_, _, _, _, hV_pd, hαl_K, _⟩ := isCLF_iff.mp hCLF
  obtain ⟨hV0, _⟩ := ODE.isPositiveDefiniteOn_iff.mp hV_pd
  have hmargin : clfMargin f V α_l 0 = 0 := by
    rw [clfMargin_apply, lieDeriv_eq_inner_gradient, hf0, inner_zero_right, zero_add, hV0,
      hαl_K.map_zero]
  rw [dcpNaiveUl_def, dcpAltUl_def, hmargin]
  exact ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl (0 : ℝ) hlt).elim

/-- At the origin with `f 0 = 0`, the CBF control magnitude `dcpNaiveUh` vanishes. -/
theorem dcpNaiveUh_zero (hCLF : IsCLF f G D V α_l) (hReg : IsRegularCBFOn f G D h α_h)
    (hf0 : f 0 = 0) :
    dcpNaiveUh f G V h α_l α_h 0 = 0 := by
  obtain ⟨_, _, h0D, _, _, _, _⟩ := isCLF_iff.mp hCLF
  obtain ⟨_, hCBF, hh0_pos, _⟩ := isRegularCBFOn_iff.mp hReg
  obtain ⟨_, hαh_K, _⟩ := isCBF_iff.mp hCBF
  have hul0 : dcpNaiveUl f G V α_l 0 = 0 := dcpNaiveUl_zero hCLF hf0
  have hmargin : cbfMargin f h α_h 0 = α_h (h 0) := by
    rw [cbfMargin_apply, lieDeriv_eq_inner_gradient, hf0, inner_zero_right, zero_add]
  have hαh_pos : 0 < α_h (h 0) := hαh_K.pos_of_pos hh0_pos
  have hden_pos : 0 < ‖lieDerivGVec G h 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hReg.lieDerivGVec_ne_zero h0D))
  rw [dcpNaiveUh_def, dcpClosedFormUh_def, hul0, mul_zero, add_zero, hmargin,
    lieDerivMap_lieDerivGVec]
  exact max_eq_right (neg_nonpos.mpr (div_nonneg hαh_pos.le hden_pos.le))

/-- The origin is an equilibrium of the unperturbed CLF-CBF-DCP vector field whenever `f 0 = 0`. -/
theorem dcpUnforcedField_zero (hCLF : IsCLF f G D V α_l) (hReg : IsRegularCBFOn f G D h α_h)
    (hf0 : f 0 = 0) :
    dcpUnforcedField f G V h α_l α_h 0 = 0 := by
  rw [dcpUnforcedField_def, dcpNaiveUl_zero hCLF hf0, dcpNaiveUh_zero hCLF hReg hf0,
    hf0, zero_smul, zero_smul, add_zero, map_zero, add_zero]

/-- The origin is an equilibrium of the modified CLF-CBF-DCP closed-loop vector field whenever
`f 0 = 0` and `ODE.lieDerivMap G h 0 (w_p 0) = 0`. -/
theorem dcpModifiedClosedLoop_zero (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf0 : f 0 = 0)
    (hwp0 : ODE.lieDerivMap G h 0 (w_p 0) = 0) :
    dcpModifiedClosedLoop f G V h α_l α_h w_p 0 k = 0 := by
  rw [dcpModifiedClosedLoop_eq hwp0, dcpUnforcedField_zero hCLF hReg hf0,
    dcpNaiveUh_zero hCLF hReg hf0, zero_mul, zero_smul, add_zero]

end ClosedLoopDecomposition

/-! ### CLF/CBF Identities and Non-Existence of Interior Equilibria -/

section InteriorEquilibria

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {V h : EuclideanSpace ℝ (Fin n) → ℝ}
variable {α_l α_h : ℝ → ℝ}
variable {w_p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x : EuclideanSpace ℝ (Fin n)} {k : ℝ}

/-- Whenever the safety constraint is inactive (`dcpNaiveUh = 0`), the unperturbed closed-loop
vector field satisfies the CLF decay inequality on `D \ {0}`. -/
theorem inner_gradient_V_unforced_of_uh_zero (hCLF : IsCLF f G D V α_l)
    (hx : x ∈ D \ {0}) (huh : dcpNaiveUh f G V h α_l α_h x = 0) :
    inner ℝ (gradient V x) (dcpUnforcedField f G V h α_l α_h x) ≤ -α_l (V x) := by
  rw [dcpUnforcedField_def, huh, zero_smul, add_zero, inner_gradient_affine]
  rw [map_smul, map_neg, lieDerivMap_lieDerivGVec, smul_eq_mul]
  rw [dcpNaiveUl_def, dcpAltUl_def]
  by_cases hpos : 0 < clfMargin f V α_l x
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hpos).elim]
    have hGV_ne : ODE.lieDerivMap G V x ≠ 0 := by
      intro hGV0
      have hle := hCLF.lieDeriv_le_of_lieDerivMap_eq_zero hx hGV0
      rw [clfMargin_apply] at hpos
      linarith
    have hnorm_ne : ‖lieDerivGVec G V x‖ ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
      rwa [ne_eq, lieDerivGVec_eq_zero_iff]
    have hwl : ODE.lieDerivMap G V x (naiveWl G V x) = -(‖lieDerivGVec G V x‖ ^ 2) := by
      rw [naiveWl_apply, map_neg, lieDerivMap_lieDerivGVec]
    rw [hwl, div_neg, neg_neg, mul_neg, div_mul_cancel₀ _ hnorm_ne, clfMargin_apply]
    linarith
  · rw [ite_eq_right_iff.mpr fun hlt ↦ (hpos hlt).elim]
    rw [zero_mul, add_zero]
    rw [clfMargin_apply] at hpos
    linarith

/-- Whenever `dcpNaiveUh = 0` at `x ∈ D \ {0}`, the unperturbed vector field is nonzero. -/
theorem dcpUnforcedField_ne_zero_of_uh_zero (hCLF : IsCLF f G D V α_l)
    (hx : x ∈ D \ {0}) (huh : dcpNaiveUh f G V h α_l α_h x = 0) :
    dcpUnforcedField f G V h α_l α_h x ≠ 0 := by
  intro hFu0
  have hdec := inner_gradient_V_unforced_of_uh_zero hCLF hx huh
  rw [hFu0, inner_zero_right] at hdec
  obtain ⟨_, _, _, _, hV_pd, hαl_K, _⟩ := isCLF_iff.mp hCLF
  obtain ⟨_, hV_pos⟩ := ODE.isPositiveDefiniteOn_iff.mp hV_pd
  have hα_pos : 0 < α_l (V x) := hαl_K.pos (hV_pos x hx.1 hx.2)
  linarith

/-- Whenever the safety constraint is strictly active (`0 < dcpNaiveUh`), the unperturbed vector
field achieves exact equality in the CBF condition `⟪∇h(x), F_u(x)⟫ = -α_h(h(x))`. -/
theorem inner_gradient_h_unforced_of_uh_pos (hReg : IsRegularCBFOn f G D h α_h)
    (hx : x ∈ D) (huh : 0 < dcpNaiveUh f G V h α_l α_h x) :
    inner ℝ (gradient h x) (dcpUnforcedField f G V h α_l α_h x) = -α_h (h x) := by
  have hnorm_ne : ‖lieDerivGVec G h x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hReg.lieDerivGVec_ne_zero hx))
  have huh_eq :
      dcpNaiveUh f G V h α_l α_h x =
        -((cbfMargin f h α_h x +
            ODE.lieDerivMap G h x (naiveWl G V x) * dcpNaiveUl f G V α_l x) /
          ‖lieDerivGVec G h x‖ ^ 2) := by
    have hdef :
        dcpNaiveUh f G V h α_l α_h x =
          max (-((cbfMargin f h α_h x +
              ODE.lieDerivMap G h x (naiveWl G V x) * dcpNaiveUl f G V α_l x) /
            ‖lieDerivGVec G h x‖ ^ 2)) 0 := by
      rw [dcpNaiveUh_def, dcpClosedFormUh_def, lieDerivMap_lieDerivGVec]
    rw [hdef] at huh ⊢
    refine max_eq_left (lt_of_not_ge fun hle ↦ ?_).le
    rw [max_eq_right hle] at huh
    exact lt_irrefl 0 huh
  rw [dcpUnforcedField_def, inner_gradient_affine, map_add, map_smul, map_smul]
  rw [← naiveWl_apply, lieDerivMap_lieDerivGVec, smul_eq_mul, smul_eq_mul]
  rw [huh_eq, neg_mul, div_mul_cancel₀ _ hnorm_ne, cbfMargin_apply]
  ring

/-- Any non-origin equilibrium of the modified CLF-CBF-DCP closed-loop system in `D \ {0}` lies on
the safe-set boundary `frontier (Dynamics.safeSet h)`, has strictly positive `dcpNaiveUh`, and
satisfies the force-balance identity `-F_u(x) = (u_h(x) * k) • G(x) w_p(x)`. -/
theorem dcpModifiedClosedLoop_eq_zero_props (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hx : x ∈ D \ {0})
    (heq : dcpModifiedClosedLoop f G V h α_l α_h w_p x k = 0) :
    x ∈ frontier (Dynamics.safeSet h) ∧
      0 < dcpNaiveUh f G V h α_l α_h x ∧
      -dcpUnforcedField f G V h α_l α_h x =
        (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) := by
  have hwp : ODE.lieDerivMap G h x (w_p x) = 0 := hwp_orth x hx
  have hsum :
      dcpUnforcedField f G V h α_l α_h x +
        (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) = 0 := by
    rwa [← dcpModifiedClosedLoop_eq hwp]
  have hbal :
      -dcpUnforcedField f G V h α_l α_h x =
        (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) :=
    (eq_neg_of_add_eq_zero_right hsum).symm
  have huh_nonneg : 0 ≤ dcpNaiveUh f G V h α_l α_h x := by
    rw [dcpNaiveUh_def]
    exact dcpClosedFormUh_nonneg _ _ _ _ _ _ _ _
  have huh_pos : 0 < dcpNaiveUh f G V h α_l α_h x := by
    rcases huh_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have hFu0 : dcpUnforcedField f G V h α_l α_h x = 0 := by
        have hneg0 : -dcpUnforcedField f G V h α_l α_h x = 0 := by
          rw [hbal, ← h0, zero_mul, zero_smul]
        exact neg_eq_zero.mp hneg0
      exact dcpUnforcedField_ne_zero_of_uh_zero hCLF hx h0.symm hFu0
    · exact hpos
  have hgrad_h : inner ℝ (gradient h x) (dcpUnforcedField f G V h α_l α_h x) = -α_h (h x) :=
    inner_gradient_h_unforced_of_uh_pos hReg hx.1 huh_pos
  have hgrad_zero : inner ℝ (gradient h x) (dcpUnforcedField f G V h α_l α_h x) = 0 := by
    have hFu_eq :
        dcpUnforcedField f G V h α_l α_h x =
          -((dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x)) :=
      eq_neg_of_add_eq_zero_left hsum
    rw [hFu_eq, inner_neg_right, inner_smul_right, ← lieDerivMap_eq_inner_gradient, hwp, mul_zero,
      neg_zero]
  have hαh0 : α_h (h x) = 0 := by
    linarith
  obtain ⟨_, hCBF, _, _⟩ := isRegularCBFOn_iff.mp hReg
  obtain ⟨_, hαh_K, _⟩ := isCBF_iff.mp hCBF
  have hhx0 : h x = 0 :=
    hαh_K.strictMono.injective (hαh0.trans hαh_K.map_zero.symm)
  exact ⟨(hReg.mem_frontier_safeSet_iff hx.1).mpr hhx0, huh_pos, hbal⟩

/-- Full equivalence characterizing equilibria of the modified CLF-CBF-DCP closed-loop system on
`D \ {0}`: `dcpModifiedClosedLoop ... x k = 0` iff `x ∈ frontier (Dynamics.safeSet h)`,
`0 < dcpNaiveUh ... x`, and `-F_u(x) = (u_h(x) * k) • G(x) w_p(x)`. -/
theorem dcpModifiedClosedLoop_eq_zero_iff (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hx : x ∈ D \ {0}) :
    dcpModifiedClosedLoop f G V h α_l α_h w_p x k = 0 ↔
      x ∈ frontier (Dynamics.safeSet h) ∧
        0 < dcpNaiveUh f G V h α_l α_h x ∧
        -dcpUnforcedField f G V h α_l α_h x =
          (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) := by
  refine ⟨dcpModifiedClosedLoop_eq_zero_props hCLF hReg hwp_orth hx, ?_⟩
  rintro ⟨_, _, hbal⟩
  rw [dcpModifiedClosedLoop_eq (hwp_orth x hx), ← hbal, add_neg_cancel]

/-- The modified CLF-CBF-DCP closed-loop system has no equilibria in `interior (Dynamics.safeSet h)`
other than the origin. -/
theorem prop_no_interior_equilibria (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0) :
    ∀ x ∈ interior (Dynamics.safeSet h) \ {0},
      dcpModifiedClosedLoop f G V h α_l α_h w_p x k ≠ 0 := by
  intro x hx heq
  obtain ⟨hC_sub, _, _, _⟩ := isRegularCBFOn_iff.mp hReg
  have hxD : x ∈ D \ {0} := ⟨hC_sub (interior_subset hx.1), hx.2⟩
  have ⟨hx_fr, _, _⟩ := dcpModifiedClosedLoop_eq_zero_props hCLF hReg hwp_orth hxD heq
  exact hx_fr.2 hx.1

/-- Exact equivalence for Proposition 4 (`\label{le: no_int}`): a point `x ∈ interior
(Dynamics.safeSet h)` is an equilibrium of the modified CLF-CBF-DCP closed-loop system if and only
if `x = 0`. Note `0 ∈ interior (Dynamics.safeSet h)` via `0 ∈ D` and `0 < h 0`. -/
theorem prop_interior_equilibria_iff (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h) (hf0 : f 0 = 0)
    (hwp_orth : ∀ y ∈ D, ODE.lieDerivMap G h y (w_p y) = 0) :
    ∀ x ∈ interior (Dynamics.safeSet h),
      dcpModifiedClosedLoop f G V h α_l α_h w_p x k = 0 ↔ x = 0 := by
  obtain ⟨_, _, h0D, _, _, _, _⟩ := isCLF_iff.mp hCLF
  intro x hx
  constructor
  · intro heq
    by_contra hx0
    exact prop_no_interior_equilibria hCLF hReg (fun y hy ↦ hwp_orth y hy.1)
      x ⟨hx, hx0⟩ heq
  · rintro rfl
    exact dcpModifiedClosedLoop_zero hCLF hReg hf0 (hwp_orth 0 h0D)

end InteriorEquilibria

/-! ### Boundary Equilibrium Elimination and Localization -/

section BoundaryEquilibria

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {G : EuclideanSpace ℝ (Fin n) →
  (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))}
variable {D : Set (EuclideanSpace ℝ (Fin n))}
variable {V h : EuclideanSpace ℝ (Fin n) → ℝ}
variable {α_l α_h : ℝ → ℝ}
variable {w_p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x : EuclideanSpace ℝ (Fin n)} {k ν : ℝ}

/-- For positive gain `k > 0`, every non-origin equilibrium in `D \ {0}` belongs to
`dcpActiveBoundarySet`. -/
theorem mem_dcpActiveBoundarySet_of_closedLoop_eq_zero (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_ne : ∀ y ∈ D \ {0}, G y (w_p y) ≠ 0)
    (hk : 0 < k) (hx : x ∈ D \ {0})
    (heq : dcpModifiedClosedLoop f G V h α_l α_h w_p x k = 0) :
    x ∈ dcpActiveBoundarySet f G V h α_l α_h w_p := by
  obtain ⟨hx_fr, huh_pos, hbal⟩ := dcpModifiedClosedLoop_eq_zero_props hCLF hReg hwp_orth hx heq
  have hc_pos : 0 < dcpNaiveUh f G V h α_l α_h x * k := mul_pos huh_pos hk
  have hFu_ne : dcpUnforcedField f G V h α_l α_h x ≠ 0 := by
    intro hFu0
    have h0 : (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) = 0 := by
      rw [← hbal, hFu0, neg_zero]
    rcases smul_eq_zero.mp h0 with hc0 | hG0
    · exact hc_pos.ne' hc0
    · exact hwp_ne x hx hG0
  rw [mem_dcpActiveBoundarySet_iff, mem_dcpCollinearBoundarySet_iff, sameDirection_iff]
  exact ⟨⟨hx_fr, ⟨dcpNaiveUh f G V h α_l α_h x * k, hc_pos, hbal⟩, hFu_ne⟩, huh_pos⟩

/-- Topological closure equivalence for `dcpLimitBoundarySet` ($\mathcal{S}$): `y ∈
dcpLimitBoundarySet` if and only if `y ∈ dcpCollinearBoundarySet`, `dcpNaiveUh ... y = 0`, and
`y ∈ closure (dcpActiveBoundarySet ...)`. -/
theorem mem_dcpLimitBoundarySet_iff_mem_closure {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ dcpLimitBoundarySet f G V h α_l α_h w_p ↔
      y ∈ dcpCollinearBoundarySet f G V h α_l α_h w_p ∧
        dcpNaiveUh f G V h α_l α_h y = 0 ∧
        y ∈ closure (dcpActiveBoundarySet f G V h α_l α_h w_p) := by
  rw [mem_dcpLimitBoundarySet_iff, Metric.mem_closure_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hball ε hε ↦ ?_, fun hcl ε hε ↦ ?_⟩
  · obtain ⟨z, hz_ball, hz_mem⟩ := hball ε hε
    exact ⟨z, hz_mem, by simpa [dist_comm] using Metric.mem_ball.mp hz_ball⟩
  · obtain ⟨z, hz_mem, hz_dist⟩ := hcl ε hε
    exact ⟨z, Metric.mem_ball.mpr (by simpa [dist_comm] using hz_dist), hz_mem⟩

/-- When `dcpActiveBoundarySet` is empty and `0 < k`, the modified closed-loop system has no
non-origin equilibria in `D \ {0}`. -/
theorem no_nonzero_equilibria_of_activeBoundarySet_empty (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_ne : ∀ y ∈ D \ {0}, G y (w_p y) ≠ 0)
    (hk : 0 < k) (hX : dcpActiveBoundarySet f G V h α_l α_h w_p = ∅) :
    ∀ x ∈ D \ {0}, dcpModifiedClosedLoop f G V h α_l α_h w_p x k ≠ 0 := by
  intro x hx heq
  have hxX := mem_dcpActiveBoundarySet_of_closedLoop_eq_zero hCLF hReg hwp_orth hwp_ne hk hx heq
  rw [hX] at hxX
  exact hxX

/-- If the gain `k` strictly exceeds the ratio of the supremum of `‖F_u‖` to the infimum of
`u_h * ‖G w_p‖` over `dcpActiveBoundarySet`, then no non-origin equilibrium exists in `D \ {0}`. -/
theorem no_nonzero_equilibria_of_gain_gt (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_ne : ∀ y ∈ D \ {0}, G y (w_p y) ≠ 0)
    (hX_ne : (dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty)
    (hBdd : BddAbove
      ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
        dcpActiveBoundarySet f G V h α_l α_h w_p))
    (hInf_pos : 0 < sInf
      ((fun y ↦ dcpNaiveUh f G V h α_l α_h y * ‖G y (w_p y)‖) ''
        dcpActiveBoundarySet f G V h α_l α_h w_p))
    (hk : sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
        dcpActiveBoundarySet f G V h α_l α_h w_p) /
      sInf ((fun y ↦ dcpNaiveUh f G V h α_l α_h y * ‖G y (w_p y)‖) ''
        dcpActiveBoundarySet f G V h α_l α_h w_p) < k) :
    ∀ x ∈ D \ {0}, dcpModifiedClosedLoop f G V h α_l α_h w_p x k ≠ 0 := by
  let X := dcpActiveBoundarySet f G V h α_l α_h w_p
  obtain ⟨y₀, hy₀⟩ := hX_ne
  have hSup_nonneg : 0 ≤ sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) '' X) :=
    (norm_nonneg _).trans (le_csSup hBdd ⟨y₀, hy₀, rfl⟩)
  have hk_pos : 0 < k := (div_nonneg hSup_nonneg hInf_pos.le).trans_lt hk
  intro x hx heq
  have hxX : x ∈ X :=
    mem_dcpActiveBoundarySet_of_closedLoop_eq_zero hCLF hReg hwp_orth hwp_ne hk_pos hx heq
  obtain ⟨_, huh_pos, hbal⟩ := dcpModifiedClosedLoop_eq_zero_props hCLF hReg hwp_orth hx heq
  have hnorm_eq :
      ‖dcpUnforcedField f G V h α_l α_h x‖ =
        k * (dcpNaiveUh f G V h α_l α_h x * ‖G x (w_p x)‖) := by
    have h1 := congrArg norm hbal
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_pos huh_pos hk_pos).le] at h1
    linarith
  have hFu_le :
      ‖dcpUnforcedField f G V h α_l α_h x‖ ≤
        sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) '' X) :=
    le_csSup hBdd ⟨x, hxX, rfl⟩
  have hBddBelow : BddBelow ((fun y ↦ dcpNaiveUh f G V h α_l α_h y * ‖G y (w_p y)‖) '' X) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mul_nonneg ((mem_dcpActiveBoundarySet_iff.mp hy).2.le) (norm_nonneg _)
  have hInf_le :
      sInf ((fun y ↦ dcpNaiveUh f G V h α_l α_h y * ‖G y (w_p y)‖) '' X) ≤
        dcpNaiveUh f G V h α_l α_h x * ‖G x (w_p x)‖ :=
    csInf_le hBddBelow ⟨x, hxX, rfl⟩
  have hSup_lt :
      sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) '' X) <
        k * sInf ((fun y ↦ dcpNaiveUh f G V h α_l α_h y * ‖G y (w_p y)‖) '' X) :=
    (div_lt_iff₀ hInf_pos).mp hk
  have hmul_le :
      k * sInf ((fun y ↦ dcpNaiveUh f G V h α_l α_h y * ‖G y (w_p y)‖) '' X) ≤
        k * (dcpNaiveUh f G V h α_l α_h x * ‖G x (w_p x)‖) :=
    mul_le_mul_of_nonneg_left hInf_le hk_pos.le
  linarith

/-- Under the relaxed gain threshold for a prescribed tolerance `ν > 0`, every non-origin
equilibrium of the modified CLF-CBF-DCP closed-loop system in `D \ {0}` lies in the residual
boundary set `dcpResidualEquilibriaSet` and satisfies the force-balance identity. -/
theorem prop_local_equilibria (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_ne : ∀ y ∈ D \ {0}, G y (w_p y) ≠ 0)
    (hν : 0 < ν)
    (hX_reg : (dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty →
      BddAbove ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
        dcpActiveBoundarySet f G V h α_l α_h w_p) ∧
      0 < sInf ((fun y ↦ ‖G y (w_p y)‖) '' dcpActiveBoundarySet f G V h α_l α_h w_p))
    (hk_empty : dcpActiveBoundarySet f G V h α_l α_h w_p = ∅ → 0 < k)
    (hk : (dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty →
      sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
          dcpActiveBoundarySet f G V h α_l α_h w_p) /
        (ν * sInf ((fun y ↦ ‖G y (w_p y)‖) ''
          dcpActiveBoundarySet f G V h α_l α_h w_p)) < k) :
    ∀ x ∈ D \ {0},
      dcpModifiedClosedLoop f G V h α_l α_h w_p x k = 0 →
        x ∈ dcpResidualEquilibriaSet f G V h α_l α_h w_p ν ∧
          -dcpUnforcedField f G V h α_l α_h x =
            (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) := by
  let X := dcpActiveBoundarySet f G V h α_l α_h w_p
  intro x hx heq
  by_cases hX_empty : X = ∅
  · exact (no_nonzero_equilibria_of_activeBoundarySet_empty hCLF hReg hwp_orth hwp_ne
      (hk_empty hX_empty) hX_empty x hx heq).elim
  · have hX_ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hX_empty
    obtain ⟨hBdd, hInf_pos⟩ := hX_reg hX_ne
    have hk_bound := hk hX_ne
    obtain ⟨y₀, hy₀⟩ := hX_ne
    have hSup_nonneg : 0 ≤ sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) '' X) :=
      (norm_nonneg _).trans (le_csSup hBdd ⟨y₀, hy₀, rfl⟩)
    have hden_pos : 0 < ν * sInf ((fun y ↦ ‖G y (w_p y)‖) '' X) := mul_pos hν hInf_pos
    have hk_pos : 0 < k := (div_nonneg hSup_nonneg hden_pos.le).trans_lt hk_bound
    have hxX : x ∈ X :=
      mem_dcpActiveBoundarySet_of_closedLoop_eq_zero hCLF hReg hwp_orth hwp_ne hk_pos hx heq
    obtain ⟨hxΩ, huh_pos⟩ := mem_dcpActiveBoundarySet_iff.mp hxX
    obtain ⟨_, _, hbal⟩ := dcpModifiedClosedLoop_eq_zero_props hCLF hReg hwp_orth hx heq
    have huh_lt : dcpNaiveUh f G V h α_l α_h x < ν := by
      by_contra hnot
      have hge : ν ≤ dcpNaiveUh f G V h α_l α_h x := not_lt.mp hnot
      have hnorm_eq :
          ‖dcpUnforcedField f G V h α_l α_h x‖ =
            k * (dcpNaiveUh f G V h α_l α_h x * ‖G x (w_p x)‖) := by
        have h1 := congrArg norm hbal
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (mul_pos huh_pos hk_pos).le] at h1
        linarith
      have hFu_le :
          ‖dcpUnforcedField f G V h α_l α_h x‖ ≤
            sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) '' X) :=
        le_csSup hBdd ⟨x, hxX, rfl⟩
      have hBddBelow : BddBelow ((fun y ↦ ‖G y (w_p y)‖) '' X) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨y, _, rfl⟩
        exact norm_nonneg _
      have hInf_le : sInf ((fun y ↦ ‖G y (w_p y)‖) '' X) ≤ ‖G x (w_p x)‖ :=
        csInf_le hBddBelow ⟨x, hxX, rfl⟩
      have hSup_lt :
          sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) '' X) <
            k * (ν * sInf ((fun y ↦ ‖G y (w_p y)‖) '' X)) :=
        (div_lt_iff₀ hden_pos).mp hk_bound
      have hstep1 :
          ν * sInf ((fun y ↦ ‖G y (w_p y)‖) '' X) ≤
            dcpNaiveUh f G V h α_l α_h x * ‖G x (w_p x)‖ :=
        mul_le_mul hge hInf_le hInf_pos.le huh_pos.le
      have hstep2 :
          k * (ν * sInf ((fun y ↦ ‖G y (w_p y)‖) '' X)) ≤
            k * (dcpNaiveUh f G V h α_l α_h x * ‖G x (w_p x)‖) :=
        mul_le_mul_of_nonneg_left hstep1 hk_pos.le
      linarith
    exact ⟨mem_dcpResidualEquilibriaSet_iff.mpr ⟨hxΩ, huh_pos, huh_lt⟩, hbal⟩

/-- Compactness of `frontier (Dynamics.safeSet h)` together with continuity of `G · (w_p ·)` and
`dcpUnforcedField` on the boundary automatically yields both regularity bounds required for
boundary equilibrium localization. -/
theorem dcpActiveBoundarySet_reg_of_compact_frontier (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_ne : ∀ y ∈ D \ {0}, G y (w_p y) ≠ 0)
    (hCompact : IsCompact (frontier (Dynamics.safeSet h)))
    (hContGwp : ContinuousOn (fun y ↦ G y (w_p y)) (frontier (Dynamics.safeSet h)))
    (hContFu : ContinuousOn (dcpUnforcedField f G V h α_l α_h) (frontier (Dynamics.safeSet h)))
    (hX_ne : (dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty) :
    BddAbove ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
        dcpActiveBoundarySet f G V h α_l α_h w_p) ∧
      0 < sInf ((fun y ↦ ‖G y (w_p y)‖) '' dcpActiveBoundarySet f G V h α_l α_h w_p) := by
  let X := dcpActiveBoundarySet f G V h α_l α_h w_p
  have hX_sub : X ⊆ frontier (Dynamics.safeSet h) := fun y hy ↦
    (mem_dcpCollinearBoundarySet_iff.mp (mem_dcpActiveBoundarySet_iff.mp hy).1).1
  refine ⟨?_, ?_⟩
  · have hcomp_img :
        IsCompact ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
          frontier (Dynamics.safeSet h)) :=
      hCompact.image_of_continuousOn hContFu.norm
    exact hcomp_img.bddAbove.mono (Set.image_mono hX_sub)
  · have hFr_ne : (frontier (Dynamics.safeSet h)).Nonempty := hX_ne.mono hX_sub
    obtain ⟨y_min, hy_min_fr, hy_min⟩ :=
      hCompact.exists_isMinOn hFr_ne hContGwp.norm
    have hy_min_D : y_min ∈ D \ {0} := hReg.frontier_safeSet_subset_diff_zero hy_min_fr
    have hpos : 0 < ‖G y_min (w_p y_min)‖ := norm_pos_iff.mpr (hwp_ne y_min hy_min_D)
    have hle : ‖G y_min (w_p y_min)‖ ≤ sInf ((fun y ↦ ‖G y (w_p y)‖) '' X) := by
      refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨y, hyX, rfl⟩
      exact hy_min (hX_sub hyX)
    exact hpos.trans_le hle

/-- Localization of non-origin equilibria to `dcpResidualEquilibriaSet` when the safe-set boundary
is compact and both `G · (w_p ·)` and `dcpUnforcedField` are continuous on the boundary. -/
theorem prop_local_equilibria_of_compact_frontier (hCLF : IsCLF f G D V α_l)
    (hReg : IsRegularCBFOn f G D h α_h)
    (hwp_orth : ∀ y ∈ D \ {0}, ODE.lieDerivMap G h y (w_p y) = 0)
    (hwp_ne : ∀ y ∈ D \ {0}, G y (w_p y) ≠ 0)
    (hCompact : IsCompact (frontier (Dynamics.safeSet h)))
    (hContGwp : ContinuousOn (fun y ↦ G y (w_p y)) (frontier (Dynamics.safeSet h)))
    (hContFu : ContinuousOn (dcpUnforcedField f G V h α_l α_h) (frontier (Dynamics.safeSet h)))
    (hν : 0 < ν)
    (hk_empty : dcpActiveBoundarySet f G V h α_l α_h w_p = ∅ → 0 < k)
    (hk : (dcpActiveBoundarySet f G V h α_l α_h w_p).Nonempty →
      sSup ((fun y ↦ ‖dcpUnforcedField f G V h α_l α_h y‖) ''
          dcpActiveBoundarySet f G V h α_l α_h w_p) /
        (ν * sInf ((fun y ↦ ‖G y (w_p y)‖) ''
          dcpActiveBoundarySet f G V h α_l α_h w_p)) < k) :
    ∀ x ∈ D \ {0},
      dcpModifiedClosedLoop f G V h α_l α_h w_p x k = 0 →
        x ∈ dcpResidualEquilibriaSet f G V h α_l α_h w_p ν ∧
          -dcpUnforcedField f G V h α_l α_h x =
            (dcpNaiveUh f G V h α_l α_h x * k) • G x (w_p x) :=
  prop_local_equilibria hCLF hReg hwp_orth hwp_ne hν
    (dcpActiveBoundarySet_reg_of_compact_frontier hReg hwp_ne hCompact hContGwp hContFu)
    hk_empty hk

end BoundaryEquilibria

/-! ### Unbounded-Boundary Counterexample -/

section Counterexample

private def ceDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 3 * x 1]

private def ceInput (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private noncomputable def ceV (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private def ceH (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 + 1

private noncomputable def ceWp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 + (x 0) ^ 2)⁻¹, 0]

private def ceE1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private lemma toLp_apply_zero (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private lemma toLp_apply_one (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

private lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl

private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma ce_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma ce_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ce_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma ce_hasFDerivAt_V (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceV (innerSL ℝ x) x := by
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * inner ℝ (id y) (id y)) = ceV := by
    ext y
    simp [ceV]
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp [real_inner_comm x v]
  ring

private lemma ce_fderiv_V (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ceV x = innerSL ℝ x :=
  (ce_hasFDerivAt_V x).fderiv

private lemma ce_lieDerivG_V (x u : EuclideanSpace ℝ (Fin 2)) :
    ODE.lieDerivMap ceInput ceV x u = inner ℝ x u := by
  rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, ce_fderiv_V]
  simp [ceInput]

private lemma ce_lieDerivGVec_V (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivGVec ceInput ceV x = x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_lieDerivGVec, ce_lieDerivG_V]

private lemma ce_lieDeriv_f_V (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.lieDeriv ceDrift ceV x = (x 0) ^ 2 + 3 * (x 1) ^ 2 := by
  rw [Dynamics.lieDeriv_def, ce_fderiv_V, innerSL_apply_apply, ce_inner_eq,
    ceDrift, toLp_apply_zero, toLp_apply_one]
  ring

private lemma ce_hasFDerivAt_h (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceH (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have h1 : HasFDerivAt ceH (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) x)
  rwa [add_zero] at h1

private lemma ce_fderiv_h (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ceH x = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
  (ce_hasFDerivAt_h x).fderiv

private lemma ce_lieDerivG_h (x u : EuclideanSpace ℝ (Fin 2)) :
    ODE.lieDerivMap ceInput ceH x u = u 1 := by
  rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, ce_fderiv_h]
  rfl

private lemma ce_lieDerivGVec_h (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivGVec ceInput ceH x = ceE1 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_lieDerivGVec, ce_lieDerivG_h, ce_inner_eq, ceE1, toLp_apply_zero, toLp_apply_one]
  ring

private lemma ce_lieDeriv_f_h (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.lieDeriv ceDrift ceH x = 3 * x 1 := by
  rw [Dynamics.lieDeriv_def, ce_fderiv_h]
  rfl

private lemma ce_norm_e1 : ‖ceE1‖ ^ 2 = 1 := by
  rw [ce_norm_sq_eq, ceE1, toLp_apply_zero, toLp_apply_one]
  norm_num

private lemma ce_isCLF : IsCLF ceDrift ceInput Set.univ ceV id := by
  rw [isCLF_iff]
  refine ⟨isOpen_univ, isConnected_univ, Set.mem_univ 0, contDiff_const.mul (contDiff_norm_sq ℝ),
    ?_, ODE.isClassKInf_id.isClassK, ?_⟩
  · rw [ODE.isPositiveDefiniteOn_iff]
    refine ⟨by simp [ceV], fun x _ hx0 ↦ ?_⟩
    have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    simp only [ceV]
    linarith
  · intro x _
    have hle :
        Dynamics.lieDeriv ceDrift ceV x +
            ODE.lieDerivMap ceInput ceV x (-ceDrift x - (1 / 2 : ℝ) • x) ≤
          -id (ceV x) := by
      rw [Dynamics.lieDeriv_def, ce_fderiv_V, ce_lieDerivG_V, innerSL_apply_apply,
        ← inner_add_right, sub_eq_add_neg, add_neg_cancel_left, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      simp [ceV]
    exact (iInf_le
      (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ((Dynamics.lieDeriv ceDrift ceV x + ODE.lieDerivMap ceInput ceV x u : ℝ) : EReal))
      (-ceDrift x - (1 / 2 : ℝ) • x)).trans (EReal.coe_le_coe_iff.mpr hle)

private lemma ce_isRegularCBF : IsRegularCBFOn ceDrift ceInput Set.univ ceH id := by
  rw [isRegularCBFOn_iff]
  refine ⟨Set.subset_univ _, ?_, by simp [ceH], ?_⟩
  · rw [isCBF_iff]
    refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const,
      ODE.isExtendedClassK_id, ?_⟩
    intro x _
    let u : EuclideanSpace ℝ (Fin 2) := (-4 * x 1 - 1) • ceE1
    have hge :
        -id (ceH x) ≤ Dynamics.lieDeriv ceDrift ceH x + ODE.lieDerivMap ceInput ceH x u := by
      rw [ce_lieDeriv_f_h, ce_lieDerivG_h]
      simp only [u, ceE1, ceH, PiLp.smul_apply, smul_eq_mul, id_eq, vec2_one]
      linarith
    exact (EReal.coe_le_coe_iff.mpr hge).trans
      (le_iSup
        (fun v : EuclideanSpace ℝ (Fin 2) ↦
          ((Dynamics.lieDeriv ceDrift ceH x + ODE.lieDerivMap ceInput ceH x v : ℝ) : EReal)) u)
  · intro x _ h0
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L ceE1) h0
    rw [ce_lieDerivG_h, ceE1, toLp_apply_one] at h1
    norm_num at h1

private lemma ce_pt_ul (t : ℝ) :
    dcpNaiveUl ceDrift ceInput ceV id (WithLp.toLp 2 ![t, -1]) =
      3 / 2 + 2 / (t ^ 2 + 1) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -1]
  have hden_pos : 0 < t ^ 2 + 1 := by positivity
  have hmargin : clfMargin ceDrift ceV id x = (3 / 2 : ℝ) * t ^ 2 + 7 / 2 := by
    rw [clfMargin_apply, ce_lieDeriv_f_V, id_eq, ceV, ce_norm_sq_eq]
    simp only [x, vec2_zero, vec2_one]
    ring
  have hmargin_pos : 0 < clfMargin ceDrift ceV id x := by rw [hmargin]; positivity
  have hwl : ODE.lieDerivMap ceInput ceV x (naiveWl ceInput ceV x) = -(t ^ 2 + 1) := by
    rw [naiveWl_apply, map_neg, lieDerivMap_lieDerivGVec, ce_lieDerivGVec_V, ce_norm_sq_eq]
    simp only [x, vec2_zero, vec2_one]
    ring
  change dcpNaiveUl ceDrift ceInput ceV id x = 3 / 2 + 2 / (t ^ 2 + 1)
  rw [dcpNaiveUl_def, dcpAltUl_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hmargin_pos).elim,
    hmargin, hwl]
  field_simp [hden_pos.ne']
  ring

private lemma ce_pt_uh (t : ℝ) (ht : 1 ≤ t) :
    dcpNaiveUh ceDrift ceInput ceV ceH id id (WithLp.toLp 2 ![t, -1]) =
      3 / 2 - 2 / (t ^ 2 + 1) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -1]
  have hden_pos : 0 < t ^ 2 + 1 := by positivity
  have hcbf : cbfMargin ceDrift ceH id x = -3 := by
    rw [cbfMargin_apply, ce_lieDeriv_f_h, id_eq, ceH]
    simp only [x, vec2_one]
    ring
  have hghwl : ODE.lieDerivMap ceInput ceH x (naiveWl ceInput ceV x) = 1 := by
    rw [naiveWl_apply, ce_lieDerivG_h, ce_lieDerivGVec_V, PiLp.neg_apply]
    simp [x]
  have hghwh : ODE.lieDerivMap ceInput ceH x (lieDerivGVec ceInput ceH x) = 1 := by
    rw [lieDerivMap_lieDerivGVec, ce_lieDerivGVec_h, ce_norm_e1]
  have hval : 0 ≤ (3 / 2 : ℝ) - 2 / (t ^ 2 + 1) := by
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    have hdiv : 2 / (t ^ 2 + 1) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    linarith
  change dcpNaiveUh ceDrift ceInput ceV ceH id id x = 3 / 2 - 2 / (t ^ 2 + 1)
  rw [dcpNaiveUh_def, dcpClosedFormUh_def, hcbf, hghwl, hghwh, ce_pt_ul]
  have hsimp : -((-3 + 1 * (3 / 2 + 2 / (t ^ 2 + 1))) / 1) = 3 / 2 - 2 / (t ^ 2 + 1) := by ring
  rw [hsimp, max_eq_left hval]

private lemma ce_pt_unforced (t : ℝ) (ht : 1 ≤ t) :
    dcpUnforcedField ceDrift ceInput ceV ceH id id (WithLp.toLp 2 ![t, -1]) =
      WithLp.toLp 2 ![-t * (1 / 2 + 2 / (t ^ 2 + 1)), 0] := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -1]
  change dcpUnforcedField ceDrift ceInput ceV ceH id id x = _
  rw [dcpUnforcedField_def, ce_pt_ul t, ce_pt_uh t ht, ce_lieDerivGVec_V, ce_lieDerivGVec_h]
  refine ce_ext ?_ ?_
  · simp only [ceDrift, ceInput, ceE1, x, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, vec2_zero]
    ring
  · simp only [ceDrift, ceInput, ceE1, x, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, vec2_one]
    ring

private lemma ce_pt_mem_active (t : ℝ) (ht : 1 ≤ t) :
    WithLp.toLp 2 ![t, -1] ∈
      dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -1]
  have hden_pos : 0 < t ^ 2 + 1 := by positivity
  have ht_pos : 0 < t := by linarith
  have hfr : x ∈ frontier (Dynamics.safeSet ceH) := by
    rw [ce_isRegularCBF.mem_frontier_safeSet_iff (Set.mem_univ x), ceH, toLp_apply_one]
    norm_num
  have hFu := ce_pt_unforced t ht
  have huh_pos : 0 < dcpNaiveUh ceDrift ceInput ceV ceH id id x := by
    rw [ce_pt_uh t ht]
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    have hdiv : 2 / (t ^ 2 + 1) ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    linarith
  have hsame :
      SameDirection (-dcpUnforcedField ceDrift ceInput ceV ceH id id x) (ceInput x (ceWp x)) := by
    rw [sameDirection_iff]
    refine ⟨t * (1 / 2 + 2 / (t ^ 2 + 1)) * (1 + t ^ 2), by positivity, ?_⟩
    rw [hFu]
    refine ce_ext ?_ ?_
    · simp only [ceInput, ceWp, x, ContinuousLinearMap.id_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, vec2_zero]
      have h1 : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [h1]
    · simp only [ceInput, ceWp, x, ContinuousLinearMap.id_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, vec2_one]
      ring
  have hFu_ne : dcpUnforcedField ceDrift ceInput ceV ceH id id x ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hFu.symm.trans h0)
    simp only [vec2_zero, PiLp.zero_apply] at h0'
    have hfac_pos : 0 < t * (1 / 2 + 2 / (t ^ 2 + 1)) := by positivity
    linarith
  rw [mem_dcpActiveBoundarySet_iff, mem_dcpCollinearBoundarySet_iff]
  exact ⟨⟨hfr, hsame, hFu_ne⟩, huh_pos⟩

/-- Counterexample showing that without compactness of `frontier (Dynamics.safeSet h)`, the
assumptions `IsCLF`, `IsRegularCBFOn`, `ODE.lieDerivMap G h x (w_p x) = 0`, `G x (w_p x) ≠ 0`,
and `rank (G x) ≥ 2` do not prevent `inf_{x ∈ X} ‖G x (w_p x)‖ = 0`,
`inf_{x ∈ X} u_h(x) * ‖G x (w_p x)‖ = 0`, unbounded `‖F_u‖` on `X`, or the persistence of
non-origin equilibria outside `dcpResidualEquilibriaSet` for arbitrarily large gain `k > 6` at
`ν = 1 / 2`. -/
theorem counterexample_prop5_unbounded_boundary :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 3 * x 1]
    let G : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1 + 1
    let w_p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![(1 + (x 0) ^ 2)⁻¹, 0]
    IsCLF f G Set.univ V id ∧
      IsRegularCBFOn f G Set.univ h id ∧
      f 0 = 0 ∧
      LocallyLipschitz f ∧
      LocallyLipschitz G ∧
      IsDcpLipschitzRegular Set.univ V h id id ∧
      LocallyLipschitz w_p ∧
      (∀ x, ODE.lieDerivMap G h x (w_p x) = 0) ∧
      (∀ x, G x (w_p x) ≠ 0) ∧
      (∀ x, 2 ≤ Module.finrank ℝ (LinearMap.range (G x).toLinearMap)) ∧
      (dcpActiveBoundarySet f G V h id id w_p).Nonempty ∧
      sInf ((fun y ↦ ‖G y (w_p y)‖) '' dcpActiveBoundarySet f G V h id id w_p) = 0 ∧
      sInf ((fun y ↦ dcpNaiveUh f G V h id id y * ‖G y (w_p y)‖) ''
        dcpActiveBoundarySet f G V h id id w_p) = 0 ∧
      ¬ BddAbove ((fun y ↦ ‖dcpUnforcedField f G V h id id y‖) ''
        dcpActiveBoundarySet f G V h id id w_p) ∧
      ∀ k : ℝ, 6 < k →
        ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0},
          dcpModifiedClosedLoop f G V h id id w_p x k = 0 ∧
            x ∉ dcpResidualEquilibriaSet f G V h id id w_p (1 / 2) := by
  dsimp only
  change IsCLF ceDrift ceInput Set.univ ceV id ∧
    IsRegularCBFOn ceDrift ceInput Set.univ ceH id ∧
    ceDrift 0 = 0 ∧
    LocallyLipschitz ceDrift ∧
    LocallyLipschitz ceInput ∧
    IsDcpLipschitzRegular Set.univ ceV ceH id id ∧
    LocallyLipschitz ceWp ∧
    (∀ x, ODE.lieDerivMap ceInput ceH x (ceWp x) = 0) ∧
    (∀ x, ceInput x (ceWp x) ≠ 0) ∧
    (∀ x, 2 ≤ Module.finrank ℝ (LinearMap.range (ceInput x).toLinearMap)) ∧
    (dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp).Nonempty ∧
    sInf ((fun y ↦ ‖ceInput y (ceWp y)‖) ''
      dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) = 0 ∧
    sInf ((fun y ↦ dcpNaiveUh ceDrift ceInput ceV ceH id id y * ‖ceInput y (ceWp y)‖) ''
      dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) = 0 ∧
    ¬ BddAbove ((fun y ↦ ‖dcpUnforcedField ceDrift ceInput ceV ceH id id y‖) ''
      dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) ∧
    ∀ k : ℝ, 6 < k →
      ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0},
        dcpModifiedClosedLoop ceDrift ceInput ceV ceH id id ceWp x k = 0 ∧
          x ∉ dcpResidualEquilibriaSet ceDrift ceInput ceV ceH id id ceWp (1 / 2)
  have hf0 : ceDrift 0 = 0 := ce_ext (by simp [ceDrift, toLp_apply_zero])
    (by simp [ceDrift, toLp_apply_one])
  have hf_lip : LocallyLipschitz ceDrift := by
    refine (LipschitzWith.locallyLipschitz (K := 3) (lipschitzWith_iff_dist_le_mul.mpr ?_))
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖ceDrift x - ceDrift y‖ ^ 2 ≤ (3 * ‖x - y‖) ^ 2 := by
      rw [mul_pow, ce_norm_sq_eq, ce_norm_sq_eq]
      simp only [ceDrift, PiLp.sub_apply, vec2_zero, vec2_one]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have hnn : 0 ≤ (3 : ℝ) * ‖x - y‖ := by positivity
    exact le_of_sq_le_sq hsq hnn
  have hG_lip : LocallyLipschitz ceInput := (LipschitzWith.const _).locallyLipschitz
  have hgradV : gradient ceV = id := funext fun x ↦ ext_inner_right ℝ fun v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, ce_fderiv_V, innerSL_apply_apply, id_eq]
  have hgradh : gradient ceH = fun _ ↦ ceE1 := funext fun x ↦ ext_inner_right ℝ fun v ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, ce_fderiv_h, ce_inner_eq, ceE1,
      toLp_apply_zero, toLp_apply_one]
    simp [EuclideanSpace.proj]
  have hRegLip : IsDcpLipschitzRegular Set.univ ceV ceH id id := isDcpLipschitzRegular_iff.mpr
    ⟨by rw [hgradV]; exact LipschitzWith.id.locallyLipschitz.locallyLipschitzOn,
      by rw [hgradh]; exact (LipschitzWith.const ceE1).locallyLipschitz.locallyLipschitzOn,
      LipschitzWith.id.locallyLipschitz.locallyLipschitzOn, LipschitzWith.id.locallyLipschitz⟩
  have hwp_lip : LocallyLipschitz ceWp := by
    have hden : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) + (x 0) ^ 2) :=
      contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)
    have hinv : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 : ℝ) + (x 0) ^ 2)⁻¹) :=
      hden.inv fun x ↦ by positivity
    have heq : ceWp = fun x ↦ (((1 : ℝ) + (x 0) ^ 2)⁻¹) • (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
      funext x
      refine ce_ext ?_ ?_
      · simp [ceWp, toLp_apply_zero]
      · simp [ceWp, toLp_apply_one]
    rw [heq]
    exact (hinv.smul contDiff_const).locallyLipschitz
  have hwp_orth : ∀ x, ODE.lieDerivMap ceInput ceH x (ceWp x) = 0 := fun x ↦ by
    rw [ce_lieDerivG_h, ceWp, toLp_apply_one]
  have hwp_ne : ∀ x, ceInput x (ceWp x) ≠ 0 := fun x h0 ↦ by
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [ceInput, ceWp, ContinuousLinearMap.id_apply, toLp_apply_zero,
      PiLp.zero_apply, inv_eq_zero] at h0'
    nlinarith [sq_nonneg (x 0)]
  have hrank : ∀ x, 2 ≤ Module.finrank ℝ (LinearMap.range (ceInput x).toLinearMap) := fun x ↦ by
    have hr : LinearMap.range (ceInput x).toLinearMap = ⊤ := LinearMap.range_id
    rw [hr, finrank_top, finrank_euclideanSpace_fin]
  have hX_ne : (dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp).Nonempty :=
    ⟨WithLp.toLp 2 ![1, -1], ce_pt_mem_active 1 le_rfl⟩
  have hInf0 :
      sInf ((fun y ↦ ‖ceInput y (ceWp y)‖) ''
        dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) = 0 := by
    have hBddBelow : BddBelow ((fun y ↦ ‖ceInput y (ceWp y)‖) ''
        dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (hX_ne.image _) (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _))
    rw [zero_add]
    let t : ℝ := max 1 ε⁻¹
    have ht1 : 1 ≤ t := le_max_left _ _
    have htε : ε⁻¹ ≤ t := le_max_right _ _
    have hnorm_wp : ‖ceInput (WithLp.toLp 2 ![t, -1]) (ceWp (WithLp.toLp 2 ![t, -1]))‖ =
        (1 + t ^ 2)⁻¹ := by
      have hpos : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      have hsq :
          ‖ceInput (WithLp.toLp 2 ![t, -1]) (ceWp (WithLp.toLp 2 ![t, -1]))‖ ^ 2 =
            ((1 + t ^ 2)⁻¹) ^ 2 := by
        rw [ce_norm_sq_eq]
        simp [ceInput, ceWp, toLp_apply_zero, toLp_apply_one]
      nlinarith [norm_nonneg (ceInput (WithLp.toLp 2 ![t, -1]) (ceWp (WithLp.toLp 2 ![t, -1])))]
    have hle_inf :
        sInf ((fun y ↦ ‖ceInput y (ceWp y)‖) ''
          dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) ≤ (1 + t ^ 2)⁻¹ := by
      rw [← hnorm_wp]
      exact csInf_le hBddBelow ⟨WithLp.toLp 2 ![t, -1], ce_pt_mem_active t ht1, rfl⟩
    have hlt : (1 + t ^ 2)⁻¹ ≤ ε := by
      have ht_le_sq : t ≤ t ^ 2 := by nlinarith
      have h1 := inv_anti₀ (inv_pos.mpr hε) (show ε⁻¹ ≤ 1 + t ^ 2 by linarith)
      rwa [inv_inv] at h1
    exact hle_inf.trans hlt
  have hInfProd0 :
      sInf ((fun y ↦ dcpNaiveUh ceDrift ceInput ceV ceH id id y * ‖ceInput y (ceWp y)‖) ''
        dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) = 0 := by
    have hBddBelow : BddBelow
        ((fun y ↦ dcpNaiveUh ceDrift ceInput ceV ceH id id y * ‖ceInput y (ceWp y)‖) ''
          dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_nonneg (mem_dcpActiveBoundarySet_iff.mp hy).2.le (norm_nonneg _)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (hX_ne.image _) (by
        rintro _ ⟨y, hy, rfl⟩
        exact mul_nonneg (mem_dcpActiveBoundarySet_iff.mp hy).2.le (norm_nonneg _)))
    rw [zero_add]
    let t : ℝ := max 1 (2 * ε⁻¹)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htε : 2 * ε⁻¹ ≤ t := le_max_right _ _
    have hnorm_wp : ‖ceInput (WithLp.toLp 2 ![t, -1]) (ceWp (WithLp.toLp 2 ![t, -1]))‖ =
        (1 + t ^ 2)⁻¹ := by
      have hpos : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      have hsq :
          ‖ceInput (WithLp.toLp 2 ![t, -1]) (ceWp (WithLp.toLp 2 ![t, -1]))‖ ^ 2 =
            ((1 + t ^ 2)⁻¹) ^ 2 := by
        rw [ce_norm_sq_eq]
        simp [ceInput, ceWp, toLp_apply_zero, toLp_apply_one]
      nlinarith [norm_nonneg (ceInput (WithLp.toLp 2 ![t, -1]) (ceWp (WithLp.toLp 2 ![t, -1])))]
    have huh_le : dcpNaiveUh ceDrift ceInput ceV ceH id id (WithLp.toLp 2 ![t, -1]) ≤ 2 := by
      rw [ce_pt_uh t ht1]
      have hpos : 0 ≤ 2 / (t ^ 2 + 1) := by positivity
      linarith
    have hle_inf :
        sInf ((fun y ↦ dcpNaiveUh ceDrift ceInput ceV ceH id id y * ‖ceInput y (ceWp y)‖) ''
          dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have hmem := csInf_le hBddBelow
        ⟨WithLp.toLp 2 ![t, -1], ce_pt_mem_active t ht1, rfl⟩
      dsimp only at hmem
      rw [hnorm_wp] at hmem
      exact hmem.trans (mul_le_mul_of_nonneg_right huh_le (by positivity))
    have hlt : 2 * (1 + t ^ 2)⁻¹ ≤ ε := by
      have ht_le_sq : t ≤ t ^ 2 := by nlinarith
      have hinv : (1 + t ^ 2)⁻¹ ≤ (2 * ε⁻¹)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      have heq : (2 : ℝ) * (2 * ε⁻¹)⁻¹ = ε := by
        field_simp [hε.ne']
      linarith
    exact hle_inf.trans hlt
  have hUnbdd :
      ¬ BddAbove ((fun y ↦ ‖dcpUnforcedField ceDrift ceInput ceV ceH id id y‖) ''
        dcpActiveBoundarySet ceDrift ceInput ceV ceH id id ceWp) := by
    rintro ⟨M, hM⟩
    let t : ℝ := max 1 (2 * M + 2)
    have ht1 : 1 ≤ t := le_max_left _ _
    have htM : 2 * M + 2 ≤ t := le_max_right _ _
    have hbound : ‖dcpUnforcedField ceDrift ceInput ceV ceH id id (WithLp.toLp 2 ![t, -1])‖ ≤ M :=
      hM ⟨WithLp.toLp 2 ![t, -1], ce_pt_mem_active t ht1, rfl⟩
    have hnorm_Fu :
        ‖dcpUnforcedField ceDrift ceInput ceV ceH id id (WithLp.toLp 2 ![t, -1])‖ =
          t * (1 / 2 + 2 / (t ^ 2 + 1)) := by
      rw [ce_pt_unforced t ht1]
      have ht0 : 0 < t := by linarith
      have hpos : 0 ≤ t * (1 / 2 + 2 / (t ^ 2 + 1)) := by positivity
      have hsq :
          ‖(WithLp.toLp 2 ![-t * (1 / 2 + 2 / (t ^ 2 + 1)), 0] :
            EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (t * (1 / 2 + 2 / (t ^ 2 + 1))) ^ 2 := by
        rw [ce_norm_sq_eq, toLp_apply_zero, toLp_apply_one]
        ring
      nlinarith [norm_nonneg
        (WithLp.toLp 2 ![-t * (1 / 2 + 2 / (t ^ 2 + 1)), 0] : EuclideanSpace ℝ (Fin 2))]
    have hdiv_nonneg : 0 ≤ 2 / (t ^ 2 + 1) := by positivity
    have hlow : t / 2 ≤ t * (1 / 2 + 2 / (t ^ 2 + 1)) := by nlinarith
    linarith
  refine ⟨ce_isCLF, ce_isRegularCBF, hf0, hf_lip, hG_lip, hRegLip, hwp_lip, hwp_orth, hwp_ne,
    hrank, hX_ne, hInf0, hInfProd0, hUnbdd, ?_⟩
  intro k hk
  let P : ℝ → ℝ := fun t ↦ t * (t ^ 2 + 1) * (t ^ 2 + 5) - k * (3 * t ^ 2 - 1)
  have hP_cont : Continuous P := by fun_prop
  have hP1 : P 1 < 0 := by dsimp only [P]; linarith
  have hPk : 0 < P k := by
    have h1 : P k = k * (k ^ 4 + 3 * k ^ 2 + 6) := by dsimp only [P]; ring
    rw [h1]
    have hk0 : 0 < k := by linarith
    positivity
  obtain ⟨t, ht_Ioo, hPt⟩ :=
    intermediate_value_Ioo (show (1 : ℝ) ≤ k by linarith) hP_cont.continuousOn ⟨hP1, hPk⟩
  have ht_gt : 1 < t := ht_Ioo.1
  have ht1 : 1 ≤ t := ht_gt.le
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, -1]
  refine ⟨x, ⟨Set.mem_univ x, ?_⟩, ?_, ?_⟩
  · intro hx0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx0
    simp only [x, vec2_one, PiLp.zero_apply] at h1
    norm_num at h1
  · rw [dcpModifiedClosedLoop_eq (hwp_orth x), ce_pt_unforced t ht1, ce_pt_uh t ht1]
    refine ce_ext ?_ ?_
    · simp only [ceInput, ceWp, x, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, vec2_zero]
      have hden1 : t ^ 2 + 1 ≠ 0 := by positivity
      have hden2 : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [hden1, hden2]
      dsimp only [P] at hPt
      linarith
    · simp only [ceInput, ceWp, x, ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul, vec2_one]
      ring
  · intro hxQ
    have huh_lt : dcpNaiveUh ceDrift ceInput ceV ceH id id x < 1 / 2 :=
      (mem_dcpResidualEquilibriaSet_iff.mp hxQ).2.2
    rw [ce_pt_uh t ht1] at huh_lt
    have hden_pos : 0 < t ^ 2 + 1 := by positivity
    have hdiv_lt : 2 / (t ^ 2 + 1) < 1 := (div_lt_one hden_pos).mpr (by nlinarith)
    linarith

private def ce2Drift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(4 * x 0 - 2 * x 1) * (x 0 - 2 * x 1) ^ 2, 10 * x 0 - 6 * x 1]

private noncomputable def ce2V (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((2 * x 0 - x 1) ^ 2 + (x 1) ^ 2)

private def ce2H (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 - x 1
private def ce2Wp (_ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-1, 0]
private def ce2E0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def ce2GradV (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 * x 0 - 2 * x 1, 2 * x 1 - 2 * x 0]

private lemma ce2_fderiv_V (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ce2V x = innerSL ℝ (ce2GradV x) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  refine (((((p0.hasFDerivAt (x := x)).const_mul 2).sub (p1.hasFDerivAt (x := x))).pow 2).add
    ((p1.hasFDerivAt (x := x)).pow 2)).const_mul (1 / 2 : ℝ) |>.congr_fderiv ?_ |>.fderiv
  ext v; simp [p0, p1, ce_inner_eq, ce2GradV]; ring

private lemma ce2_lieDerivGVec_V (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivGVec ceInput ce2V x = ce2GradV x :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_lieDerivGVec, ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, ce2_fderiv_V]
    simp [ceInput]

private lemma ce2_gradV_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : ce2GradV x ≠ 0 := by
  intro h0
  have h00 : 4 * x 0 - 2 * x 1 = 0 := by simpa [ce2GradV] using congrArg (· 0) h0
  have h01 : 2 * x 1 - 2 * x 0 = 0 := by simpa [ce2GradV] using congrArg (· 1) h0
  exact hx (ce_ext (by simpa using show x 0 = 0 by linarith)
    (by simpa using show x 1 = 0 by linarith))

private lemma ce2_fderiv_h (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ce2H x = -EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
  (((hasFDerivAt_const (1 : ℝ) x).sub
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).congr_fderiv (by ext v; simp)).fderiv

private lemma ce2_lieDerivG_h (x u : EuclideanSpace ℝ (Fin 2)) :
    ODE.lieDerivMap ceInput ce2H x u = -u 1 := by
  rw [ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply, ce2_fderiv_h]; simp [ceInput]

private lemma ce2_lieDerivGVec_h (x : EuclideanSpace ℝ (Fin 2)) :
    lieDerivGVec ceInput ce2H x = -ceE1 :=
  ext_inner_right ℝ fun v ↦ by
    rw [inner_lieDerivGVec, ce2_lieDerivG_h, inner_neg_left, ce_inner_eq, ceE1]; simp

private lemma ce2_lieDeriv_f_h (x : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.lieDeriv ce2Drift ce2H x = -(10 * x 0 - 6 * x 1) := by
  rw [Dynamics.lieDeriv_def, ce2_fderiv_h, neg_apply]; simp [ce2Drift]

private lemma ce2_isCLF : IsCLF ce2Drift ceInput Set.univ ce2V id := by
  rw [isCLF_iff]
  refine ⟨isOpen_univ, isConnected_univ, Set.mem_univ 0, contDiff_const.mul
    ((((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)), ?_,
    ODE.isClassKInf_id.isClassK, fun x hx ↦ ?_⟩
  · rw [ODE.isPositiveDefiniteOn_iff]
    refine ⟨by simp [ce2V], fun x _ hx0 ↦ ?_⟩
    have hpos : 0 < (2 * x 0 - x 1) ^ 2 + (x 1) ^ 2 := by
      by_cases h1 : x 1 = 0
      · have h0 : 2 * x 0 - x 1 ≠ 0 := fun h2 ↦
          hx0 (ce_ext (by simpa using show x 0 = 0 by linarith) (by simpa using h1))
        positivity
      · positivity
    simp only [ce2V]; positivity
  · let u := -ce2Drift x - ((ce2V x / ‖ce2GradV x‖ ^ 2) • ce2GradV x)
    refine (iInf_le (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ((Dynamics.lieDeriv ce2Drift ce2V x + ODE.lieDerivMap ceInput ce2V x v : ℝ) : EReal))
      u).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hnorm_ne : ‖ce2GradV x‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (ce2_gradV_ne_zero hx.2))
    simp only [Dynamics.lieDeriv_def, ODE.lieDerivMap_apply, ContinuousLinearMap.comp_apply,
      ce2_fderiv_V, innerSL_apply_apply, ceInput, ContinuousLinearMap.id_apply, ← inner_add_right,
      show ce2Drift x + u = -((ce2V x / ‖ce2GradV x‖ ^ 2) • ce2GradV x) by dsimp only [u]; abel,
      inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_ne, id_eq, le_refl]

private lemma ce2_isRegularCBF : IsRegularCBFOn ce2Drift ceInput Set.univ ce2H id := by
  rw [isRegularCBFOn_iff]
  refine ⟨Set.subset_univ _, isCBF_iff.mpr ⟨contDiff_const.sub
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff, ODE.isExtendedClassK_id, fun x _ ↦ ?_⟩,
    by simp [ce2H], fun x _ h0 ↦ ?_⟩
  · refine (EReal.coe_le_coe_iff.mpr ?_).trans (le_iSup (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ((Dynamics.lieDeriv ce2Drift ce2H x + ODE.lieDerivMap ceInput ce2H x v : ℝ) : EReal))
      ((-10 * x 0 + 5 * x 1 + 1) • ceE1))
    rw [ce2_lieDeriv_f_h, ce2_lieDerivG_h]
    simp only [ceE1, ce2H, PiLp.smul_apply, smul_eq_mul, id_eq, vec2_one]; linarith
  · have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L ceE1) h0
    rw [ce2_lieDerivG_h, ceE1, toLp_apply_one] at h1; norm_num at h1

private lemma ce2_pt_closedLoop (t k : ℝ) (ht : 2 ≤ t) :
    dcpModifiedClosedLoop ce2Drift ceInput ce2V ce2H id id ce2Wp (WithLp.toLp 2 ![t, 1]) k =
      WithLp.toLp 2 ![-((4 * t - 2) * (t - 2) ^ 2 + k * (10 * t - 6)), 0] := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 1]
  have hlt : clfMargin ce2Drift ce2V id x < 0 := by
    rw [clfMargin_apply, Dynamics.lieDeriv_def, ce2_fderiv_V, innerSL_apply_apply, ce_inner_eq,
      id_eq, ce2V]
    simp only [ce2GradV, ce2Drift, x, vec2_zero, vec2_one]
    have ht2 : 0 ≤ t - 2 := by linarith
    nlinarith [sq_nonneg ((4 * t - 2) * (t - 2)), sq_nonneg (t - 2)]
  have hul : dcpNaiveUl ce2Drift ceInput ce2V id x = 0 := by
    rw [dcpNaiveUl_def, dcpAltUl_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt.le)]
  have huh : dcpNaiveUh ce2Drift ceInput ce2V ce2H id id x = 10 * t - 6 := by
    rw [dcpNaiveUh_def, dcpClosedFormUh_def, cbfMargin_apply, ce2_lieDeriv_f_h, id_eq, ce2H,
      lieDerivMap_lieDerivGVec, ce2_lieDerivGVec_h, norm_neg, ce_norm_e1, hul]
    simp only [x, vec2_zero, vec2_one]
    rw [mul_zero, add_zero, div_one, show -(-(10 * t - 6 * 1) + (1 - 1)) = 10 * t - 6 by ring]
    exact max_eq_left (by linarith)
  change dcpModifiedClosedLoop ce2Drift ceInput ce2V ce2H id id ce2Wp x k = _
  rw [dcpModifiedClosedLoop_eq (by rw [ce2_lieDerivG_h, ce2Wp, toLp_apply_one, neg_zero]),
    dcpUnforcedField_def, hul, huh, ce2_lieDerivGVec_h]
  refine ce_ext ?_ ?_ <;>
    simp only [ce2Drift, ceInput, ceE1, ce2Wp, x, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, vec2_zero, vec2_one] <;> ring

private lemma ce2_activeBoundarySet_empty :
    dcpActiveBoundarySet ce2Drift ceInput ce2V ce2H id id ce2Wp = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_dcpActiveBoundarySet_iff, mem_dcpCollinearBoundarySet_iff, sameDirection_iff] at hx
  obtain ⟨⟨hx_fr, ⟨c, hc_pos, hbal⟩, _⟩, huh_pos⟩ := hx
  have hx1 : x 1 = 1 := by
    have hh0 := (ce2_isRegularCBF.mem_frontier_safeSet_iff (Set.mem_univ x)).mp hx_fr
    simp only [ce2H] at hh0; linarith
  have hul_nn : 0 ≤ dcpNaiveUl ce2Drift ceInput ce2V id x := by
    rw [dcpNaiveUl_def, dcpAltUl_def]; split_ifs
    · rw [naiveWl_apply, map_neg, lieDerivMap_lieDerivGVec, ce2_lieDerivGVec_V, div_neg, neg_neg]
      positivity
    · exact le_rfl
  rcases le_or_gt (x 0) (1 / 2) with hx0 | hx0
  · have hprod : 0 ≤ (2 - 2 * x 0) * dcpNaiveUl ce2Drift ceInput ce2V id x :=
      mul_nonneg (by linarith) hul_nn
    have huh0 : dcpNaiveUh ce2Drift ceInput ce2V ce2H id id x = 0 := by
      rw [dcpNaiveUh_def, dcpClosedFormUh_def, cbfMargin_apply, ce2_lieDeriv_f_h, id_eq, ce2H,
        naiveWl_apply, ce2_lieDerivG_h, ce2_lieDerivGVec_V, PiLp.neg_apply, ce2GradV,
        toLp_apply_one, lieDerivMap_lieDerivGVec, ce2_lieDerivGVec_h, norm_neg, ce_norm_e1, hx1,
        div_one]
      exact max_eq_right (by linarith)
    linarith
  · have hFu0 : dcpUnforcedField ce2Drift ceInput ce2V ce2H id id x 0 =
        -(4 * x 0 - 2) * ((x 0 - 2) ^ 2 + dcpNaiveUl ce2Drift ceInput ce2V id x) := by
      rw [dcpUnforcedField_def, ce2_lieDerivGVec_V, ce2_lieDerivGVec_h]
      simp only [ce2Drift, ceInput, ce2GradV, ceE1, ContinuousLinearMap.id_apply, PiLp.add_apply,
        PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, vec2_zero]
      rw [hx1]; ring
    have hFu_le : dcpUnforcedField ce2Drift ceInput ce2V ce2H id id x 0 ≤ 0 := by
      rw [hFu0]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hbal0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hbal
    simp only [ceInput, ce2Wp, ContinuousLinearMap.id_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, vec2_zero] at hbal0; linarith

/-- Counterexample showing that even when `dcpActiveBoundarySet` is empty, non-origin closed-loop
equilibria can persist at `k = 0` and for every negative gain `k < 0`, demonstrating sharpness of
the `0 < k` hypothesis in `no_nonzero_equilibria_of_activeBoundarySet_empty` and
`prop_local_equilibria`. -/
theorem counterexample_empty_activeBoundarySet_nonpos_gain :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-(4 * x 0 - 2 * x 1) * (x 0 - 2 * x 1) ^ 2, 10 * x 0 - 6 * x 1]
    let G : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ((2 * x 0 - x 1) ^ 2 + (x 1) ^ 2)
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - x 1
    let w_p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-1, 0]
    IsCLF f G Set.univ V id ∧ IsRegularCBFOn f G Set.univ h id ∧
      f 0 = 0 ∧ LocallyLipschitz f ∧ LocallyLipschitz G ∧ IsDcpLipschitzRegular Set.univ V h id id ∧
      (∀ y ∈ clfNullMarginSet f V id Set.univ, ODE.lieDerivMap G V y ≠ 0) ∧
      LocallyLipschitz w_p ∧ (∀ x, ODE.lieDerivMap G h x (w_p x) = 0) ∧ (∀ x, G x (w_p x) ≠ 0) ∧
      (∀ x, 2 ≤ Module.finrank ℝ (LinearMap.range (G x).toLinearMap)) ∧
      dcpActiveBoundarySet f G V h id id w_p = ∅ ∧
      (∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0},
        dcpModifiedClosedLoop f G V h id id w_p x 0 = 0) ∧
      (∀ k : ℝ, k < 0 → ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0},
        dcpModifiedClosedLoop f G V h id id w_p x k = 0) := by
  dsimp only
  change IsCLF ce2Drift ceInput Set.univ ce2V id ∧
    IsRegularCBFOn ce2Drift ceInput Set.univ ce2H id ∧
    ce2Drift 0 = 0 ∧ LocallyLipschitz ce2Drift ∧ LocallyLipschitz ceInput ∧
    IsDcpLipschitzRegular Set.univ ce2V ce2H id id ∧
    (∀ y ∈ clfNullMarginSet ce2Drift ce2V id Set.univ, ODE.lieDerivMap ceInput ce2V y ≠ 0) ∧
    LocallyLipschitz ce2Wp ∧ (∀ x, ODE.lieDerivMap ceInput ce2H x (ce2Wp x) = 0) ∧
    (∀ x, ceInput x (ce2Wp x) ≠ 0) ∧
    (∀ x, 2 ≤ Module.finrank ℝ (LinearMap.range (ceInput x).toLinearMap)) ∧
    dcpActiveBoundarySet ce2Drift ceInput ce2V ce2H id id ce2Wp = ∅ ∧
    (∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0},
      dcpModifiedClosedLoop ce2Drift ceInput ce2V ce2H id id ce2Wp x 0 = 0) ∧
    (∀ k : ℝ, k < 0 → ∃ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) \ {0},
      dcpModifiedClosedLoop ce2Drift ceInput ce2V ce2H id id ce2Wp x k = 0)
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hf_lip : LocallyLipschitz ce2Drift := by
    rw [show ce2Drift = fun x ↦ (-(4 * x 0 - 2 * x 1) * (x 0 - 2 * x 1) ^ 2) • ce2E0 +
      (10 * x 0 - 6 * x 1) • ceE1 from funext fun x ↦
      ce_ext (by simp [ce2Drift, ce2E0, ceE1]) (by simp [ce2Drift, ce2E0, ceE1])]
    exact ((((((contDiff_const.mul hp0).sub (contDiff_const.mul hp1)).neg).mul
      ((hp0.sub (contDiff_const.mul hp1)).pow 2)).smul contDiff_const).add
      (((contDiff_const.mul hp0).sub
        (contDiff_const.mul hp1)).smul
        contDiff_const)).locallyLipschitz
  have hgradV_c1 : ContDiff ℝ 1 ce2GradV := by
    rw [show ce2GradV =
        fun x ↦ (4 * x 0 - 2 * x 1) • ce2E0 + (2 * x 1 - 2 * x 0) • ceE1 from
      funext fun x ↦
        ce_ext (by simp [ce2GradV, ce2E0, ceE1]) (by simp [ce2GradV, ce2E0, ceE1])]
    exact (((contDiff_const.mul hp0).sub (contDiff_const.mul hp1)).smul contDiff_const).add
      (((contDiff_const.mul hp1).sub (contDiff_const.mul hp0)).smul contDiff_const)
  have hRegLip : IsDcpLipschitzRegular Set.univ ce2V ce2H id id := isDcpLipschitzRegular_iff.mpr
    ⟨by rw [show gradient ce2V = ce2GradV from funext fun x ↦ ext_inner_right ℝ fun v ↦ by
          rw [gradient, InnerProductSpace.toDual_symm_apply, ce2_fderiv_V, innerSL_apply_apply]]
        exact hgradV_c1.locallyLipschitz.locallyLipschitzOn,
      by rw [show gradient ce2H = fun _ ↦ -ceE1 from funext fun x ↦ ext_inner_right ℝ fun v ↦ by
          rw [gradient, InnerProductSpace.toDual_symm_apply, ce2_fderiv_h, inner_neg_left,
            ce_inner_eq, ceE1, toLp_apply_zero, toLp_apply_one]; simp [EuclideanSpace.proj]]
         exact (LipschitzWith.const (-ceE1)).locallyLipschitz.locallyLipschitzOn,
      LipschitzWith.id.locallyLipschitz.locallyLipschitzOn, LipschitzWith.id.locallyLipschitz⟩
  have hpt_ne : ∀ t : ℝ, (WithLp.toLp 2 ![t, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun t h0 ↦ by
    have h1 : (WithLp.toLp 2 ![t, 1] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by rw [h0]; rfl
    norm_num [toLp_apply_one] at h1
  refine ⟨ce2_isCLF, ce2_isRegularCBF, ce_ext (by simp [ce2Drift]) (by simp [ce2Drift]), hf_lip,
    (LipschitzWith.const _).locallyLipschitz, hRegLip, fun y hy ↦ ?_,
    (LipschitzWith.const _).locallyLipschitz,
    fun x ↦ by rw [ce2_lieDerivG_h, ce2Wp, toLp_apply_one, neg_zero],
    fun x h0 ↦ by
      have h0' : (ceInput x (ce2Wp x)) 0 = 0 := by rw [h0]; rfl
      simp only [ceInput, ce2Wp, ContinuousLinearMap.id_apply, toLp_apply_zero] at h0'
      norm_num at h0',
    fun x ↦ by
      rw [show LinearMap.range (ceInput x).toLinearMap = ⊤ from LinearMap.range_id, finrank_top,
        finrank_euclideanSpace_fin],
    ce2_activeBoundarySet_empty, ?_, ?_⟩
  · rw [ne_eq, ← lieDerivGVec_eq_zero_iff, ce2_lieDerivGVec_V]
    exact ce2_gradV_ne_zero (mem_clfNullMarginSet_iff.mp hy).1.2
  · refine ⟨WithLp.toLp 2 ![2, 1], ⟨Set.mem_univ _, hpt_ne 2⟩, ?_⟩
    rw [ce2_pt_closedLoop 2 0 le_rfl]
    refine ce_ext ?_ ?_ <;> norm_num [toLp_apply_zero, toLp_apply_one]
  · intro k hk
    let Q : ℝ → ℝ := fun t ↦ (4 * t - 2) * (t - 2) ^ 2 + k * (10 * t - 6)
    have hQ2 : Q 2 < 0 := by dsimp only [Q]; linarith
    have hQb : 0 < Q (4 + 3 * (-k)) := by
      rw [show Q (4 + 3 * (-k)) = 56 + 182 * (-k) + 240 * (-k) ^ 2 + 108 * (-k) ^ 3 by
        dsimp only [Q]; ring]
      have hk_pos : 0 < -k := by linarith
      positivity
    obtain ⟨t, ht_Ioo, hQt⟩ := intermediate_value_Ioo (show (2 : ℝ) ≤ 4 + 3 * (-k) by linarith)
      (by fun_prop : Continuous Q).continuousOn ⟨hQ2, hQb⟩
    refine ⟨WithLp.toLp 2 ![t, 1], ⟨Set.mem_univ _, hpt_ne t⟩, ?_⟩
    rw [ce2_pt_closedLoop t k ht_Ioo.1.le,
      show (4 * t - 2) * (t - 2) ^ 2 + k * (10 * t - 6) = 0 from hQt, neg_zero]
    refine ce_ext ?_ ?_ <;> norm_num [toLp_apply_zero, toLp_apply_one]

end Counterexample

end Papers.arxiv_2210_01978
