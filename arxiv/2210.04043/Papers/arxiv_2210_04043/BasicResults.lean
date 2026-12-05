module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Ahmad,
   "Compactification of Perception Pairs and Spaces of Group Equivariant non-Expansive Operators",
   arXiv:2210.04043 (v1), https://arxiv.org/abs/2210.04043. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.IsometryGroup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2210_04043.Defs

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Basic Results on Topological Groups and Group Equivariant Non-Expansive Operators

This module formalizes Section 3 and the supplementary proofs in Appendix A of Faraz Ahmad,
*Compactification of Perception Pairs and Spaces of Group
Equivariant non-Expansive Operators*, `arXiv:2210.04043v1`.

## Main declarations

- **Proposition 1 and initial-topology comparison**:
  - `PerceptionPair.lipschitzWith_one_signal_of_mem`,
    `PerceptionPair.uniformContinuous_signal_of_mem`, `PerceptionPair.lipschitzWith_one_signal`,
    `PerceptionPair.uniformContinuous_signal`: non-expansiveness and uniform continuity of signals
    with respect to $D_X$.
  - `PerceptionPair.signalTopology_le_initialTopology`,
    `PerceptionPair.isOpen_signalTopology_of_isOpen_initialTopology`: $\tau_{D_X}$ is finer than
    $\tau_{\mathrm{in}}$.
- **Theorem 2**:
  - `PerceptionPair.signalTopology_eq_initialTopology`,
    `PerceptionPair.signalTopology_eq_initialTopology_of_pair`: coincidence $\tau_{D_X} =
    \tau_{\mathrm{in}}$ when $\Phi$ is totally bounded.
- **Theorem 3**:
  - `PerceptionPair.totallyBounded_signalDomain`, `PerceptionPair.totallyBounded_domain`: total
    boundedness of $(X, D_X)$ when $\Phi$ is totally bounded.
- **Proposition 4**:
  - `PerceptionPair.isometry_signalDomain_of_mem_signalAut`,
    `PerceptionPair.signalAutToIsometryEquiv`, `PerceptionPair.autToUniformIso`,
    `PerceptionPair.autToUniformIso_injective`, `PerceptionPair.isometry_autToUniformIso`,
    `PerceptionPair.groupToUniformIso`, `PerceptionPair.groupToUniformIso_injective`,
    `PerceptionPair.isometry_groupToUniformIso`: isometric embedding
    $\mathrm{Aut}_\Phi(X) \hookrightarrow \mathrm{Iso}(X)$ preserving $D_{\mathrm{Aut}} = d_\infty$.
- **Proposition 5**:
  - `PerceptionPair.isTopologicalGroup_topologicalClosure`,
    `PerceptionPair.isTopologicalGroup_topologicalClosure_autSpace`,
    `PerceptionPair.isTopologicalGroup_topologicalClosure_uniformIso`: the topological closure of
    any subgroup of a topological group (in particular in `AutSpace Φ` or
    `UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)`) is a closed topological subgroup.
- **Theorem 6**:
  - `PerceptionPair.edist_autGroup_mul_mul_le`, `PerceptionPair.edist_autGroup_inv_inv`,
    `PerceptionPair.instIsUniformGroupAutGroup`, `PerceptionPair.instIsTopologicalGroupAutGroup`,
    `PerceptionPair.instIsUniformGroupGroupSpace`,
    `PerceptionPair.instIsTopologicalGroupGroupSpace`,
    `PerceptionPair.continuous_signalRightAction`, `PerceptionPair.continuous_act`: topological
    group structure on $\mathrm{Aut}_\Phi(X)$ (and any subgroup $G$) and joint continuity of the
    right action $\rho : \Phi \times \mathrm{Aut}_\Phi(X) \to \Phi$.
- **Theorem 7**:
  - `PerceptionPair.totallyBounded_autGroup`, `PerceptionPair.totallyBounded_groupSpace`: total
    boundedness of $(\mathrm{Aut}_\Phi(X), D_{\mathrm{Aut}})$ and $(G, D_{\mathrm{Aut}})$ when
    $\Phi$ is totally bounded.
- **Proposition 8**:
  - `PerceptionPair.compactSpace_uniformIsometryEquiv_signalDomain`,
    `PerceptionPair.compactSpace_domainUniformIso`: compactness of $(\mathrm{Iso}(X), d_\infty)$
    when $(X, D_X)$ is a compact metric space.
- **Theorem 9 and Appendix A Hausdorff non-expansivity**:
  - `PerceptionPair.hausdorffEDist_image_compRight_le`,
    `PerceptionPair.hausdorffDist_image_compRight_le`: Hausdorff non-expansivity
    $d_{\mathcal{H}}(\Phi g, \Phi h) \le d_\infty(g, h)$ for $g, h \in \mathrm{Iso}(X)$.
  - `PerceptionPair.isClosed_range_autToUniformIso`,
    `PerceptionPair.isCompact_range_autToUniformIso`,
    `PerceptionPair.compactSpace_autGroup_of_isCompact`, `PerceptionPair.instCompactSpaceAutGroup`:
    closedness of $\mathrm{Aut}_\Phi(X)$ in $\mathrm{Iso}(X)$ when $\Phi$ is closed, and
    compactness when both $\Phi$ and $(X, D_X)$ are compact metric spaces.
- **Theorem 10**:
  - `GENEO.toContinuousMap`, `GENEO.isometry_toContinuousMap`,
    `GENEO.range_toContinuousMap_eq`, `GENEO.isClosed_range_toContinuousMap`,
    `GENEO.instCompactSpace`, `GENEO.isCompact_univ_of_isCompact`: compactness of
    $(\mathcal{F}_T^{\mathrm{all}}, D_{\mathrm{GENEO}})$ whenever $\Phi$ and $\Psi$ are compact.

## Source correspondence

Corresponds to Section 3 (, `lines 298–350`) and Appendix A (,
`lines 1253–1390`) of `arXiv:2210.04043v1`:

- Proposition 1 (, `lines 303–307, 1258–1261`):
  `PerceptionPair.lipschitzWith_one_signal_of_mem`,
  `PerceptionPair.uniformContinuous_signal_of_mem`,
  `PerceptionPair.signalTopology_le_initialTopology`,
  `PerceptionPair.isOpen_signalTopology_of_isOpen_initialTopology`.
- Theorem 2 (, `lines 309–311`):
  `PerceptionPair.signalTopology_eq_initialTopology`.
- Theorem 3 (, `lines 313–315, 1263–1286`):
  `PerceptionPair.totallyBounded_signalDomain`, `PerceptionPair.totallyBounded_domain`.
- Proposition 4 (, `lines 317–321`):
  `PerceptionPair.isometry_signalDomain_of_mem_signalAut`,
  `PerceptionPair.signalAutToIsometryEquiv`, `PerceptionPair.autToUniformIso`,
  `PerceptionPair.isometry_autToUniformIso`, `PerceptionPair.groupToUniformIso`,
  `PerceptionPair.isometry_groupToUniformIso`.
- Proposition 5 (, `lines 325–327`):
  `PerceptionPair.isTopologicalGroup_topologicalClosure`,
  `PerceptionPair.isTopologicalGroup_topologicalClosure_autSpace`,
  `PerceptionPair.isTopologicalGroup_topologicalClosure_uniformIso`.
- Theorem 6 (, `lines 331–333`):
  `PerceptionPair.instIsTopologicalGroupAutGroup`,
  `PerceptionPair.instIsTopologicalGroupGroupSpace`,
  `PerceptionPair.continuous_signalRightAction`, `PerceptionPair.continuous_act`.
- Theorem 7 (, `lines 335–337, 1288–1307`):
  `PerceptionPair.totallyBounded_autGroup`, `PerceptionPair.totallyBounded_groupSpace`.
- Proposition 8 (, `lines 339–341, 1310–1322`):
  `PerceptionPair.compactSpace_uniformIsometryEquiv_signalDomain`,
  `PerceptionPair.compactSpace_domainUniformIso`.
- Theorem 9 (, `lines 343–345, 1325–1390`):
  `PerceptionPair.hausdorffDist_image_compRight_le`,
  `PerceptionPair.isClosed_range_autToUniformIso`,
  `PerceptionPair.isCompact_range_autToUniformIso`,
  `PerceptionPair.compactSpace_autGroup_of_isCompact`, `PerceptionPair.instCompactSpaceAutGroup`.
- Theorem 10 (, `lines 347–349`):
  `GENEO.instCompactSpace`, `GENEO.isCompact_univ_of_isCompact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04043

noncomputable section

open Filter Function Metric Set UniformSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology UniformConvergence lp

universe u v

namespace PerceptionPair

private lemma exists_pos_ne_top_add_three_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≠ ⊤ ∧ δ + δ + δ < ε := by
  let δ : ℝ≥0∞ := min (ε / 4) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
  have hδ_top : δ ≠ ⊤ := (min_lt_of_right_lt ENNReal.one_lt_top).ne
  refine ⟨δ, hδ_pos, hδ_top, ?_⟩
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hδ_top.lt_top, hδ_top.lt_top⟩,
      hδ_top.lt_top⟩
  · have hle : δ ≤ ε / 4 := min_le_left _ _
    have hlt : (3 : ℝ≥0∞) * (ε / 4) < 4 * (ε / 4) :=
      ENNReal.mul_lt_mul_left (ENNReal.div_pos hε.ne' (by norm_num)).ne'
        (ENNReal.div_ne_top hε_top (by norm_num)) (by norm_num)
    calc
      δ + δ + δ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hle hle) hle
      _ = 3 * (ε / 4) := by ring
      _ < 4 * (ε / 4) := hlt
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-! ### 1. Proposition 1 and Theorem 2 -/

section SignalContinuityAndInitialTopology

variable {X : Type u}

/-- Every signal $\varphi \in \Phi$ is non-expansive
(`1`-Lipschitz) on `SignalDomain Φ` with respect to $D_X$. -/
theorem lipschitzWith_one_signal_of_mem {Φ : Set ℓ^∞(X, ℝ)} {φ : ℓ^∞(X, ℝ)} (hφ : φ ∈ Φ) :
    LipschitzWith 1 (fun x : SignalDomain Φ ↦ φ ((toSignalDomain Φ).symm x)) := fun x₁ x₂ ↦ by
  simpa only [ENNReal.coe_one, one_mul, edist_signalDomain_eq] using
    edist_apply_le_signalEDist hφ ((toSignalDomain Φ).symm x₁) ((toSignalDomain Φ).symm x₂)

/-- Every signal $\varphi \in \Phi$ is uniformly continuous
on `SignalDomain Φ` with respect to $D_X$. -/
theorem uniformContinuous_signal_of_mem {Φ : Set ℓ^∞(X, ℝ)} {φ : ℓ^∞(X, ℝ)} (hφ : φ ∈ Φ) :
    UniformContinuous (fun x : SignalDomain Φ ↦ φ ((toSignalDomain Φ).symm x)) :=
  (lipschitzWith_one_signal_of_mem hφ).uniformContinuous

/-- Each $\varphi \in P.\mathrm{Signals}$ is
`1`-Lipschitz on `P.Domain`. -/
theorem lipschitzWith_one_signal [Nonempty X] (P : PerceptionPair X) (φ : P.Signals) :
    LipschitzWith 1 (fun x : P.Domain ↦ φ.1 ((toSignalDomain P.signals).symm x)) :=
  lipschitzWith_one_signal_of_mem φ.2

/-- Each $\varphi \in P.\mathrm{Signals}$ is
uniformly continuous on `P.Domain`. -/
theorem uniformContinuous_signal [Nonempty X] (P : PerceptionPair X) (φ : P.Signals) :
    UniformContinuous (fun x : P.Domain ↦ φ.1 ((toSignalDomain P.signals).symm x)) :=
  uniformContinuous_signal_of_mem φ.2

/-- The topology $\tau_{D_X}$ (`signalTopology Φ`) induced by $D_X$ is finer than the initial
topology $\tau_{\mathrm{in}}$ (`initialTopology Φ`), i.e., `signalTopology Φ ≤ initialTopology Φ`
in the lattice of topologies on $X$. -/
theorem signalTopology_le_initialTopology (Φ : Set ℓ^∞(X, ℝ)) :
    signalTopology Φ ≤ initialTopology Φ := by
  rw [initialTopology_def]
  refine le_iInf₂ fun φ hφ ↦ ?_
  rw [signalTopology_def]
  intro U hU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  exact ⟨(fun z : SignalDomain Φ ↦ φ ((toSignalDomain Φ).symm z)) ⁻¹' V,
    (uniformContinuous_signal_of_mem hφ).continuous.isOpen_preimage V hV, rfl⟩

/-- Explicit open-set statement that $\tau_{D_X}$ is finer than $\tau_{\mathrm{in}}$: every set open
in `initialTopology Φ` is open in `signalTopology Φ`. -/
theorem isOpen_signalTopology_of_isOpen_initialTopology {Φ : Set ℓ^∞(X, ℝ)} {U : Set X}
    (hU : IsOpen[initialTopology Φ] U) : IsOpen[signalTopology Φ] U :=
  signalTopology_le_initialTopology Φ U hU

/-- If $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is totally
bounded, then the topology $\tau_{D_X}$ induced by $D_X$ coincides with the initial topology
$\tau_{\mathrm{in}}$ on $X$. -/
theorem signalTopology_eq_initialTopology {Φ : Set ℓ^∞(X, ℝ)} (hΦ : TotallyBounded Φ) :
    signalTopology Φ = initialTopology Φ := by
  refine le_antisymm (signalTopology_le_initialTopology Φ) ?_
  rw [le_iff_nhds]
  intro x U hU
  rw [signalTopology_def, nhds_induced] at hU
  obtain ⟨V, hV, hVU⟩ := mem_comap.mp hU
  obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.mp hV
  obtain ⟨δ, hδ_pos, -, h3δ⟩ := exists_pos_ne_top_add_three_lt hε
  obtain ⟨t, htΦ, ht_fin, hcover⟩ := EMetric.totallyBounded_iff'.mp hΦ δ hδ_pos
  have ht_nhds : ∀ ψ ∈ t, {y : X | edist (ψ y) (ψ x) < δ} ∈ @nhds X (initialTopology Φ) x := by
    intro ψ hψ
    have hψΦ : ψ ∈ Φ := htΦ hψ
    have hball_ψ : Metric.eball (ψ x) δ ∈ 𝓝 (ψ x) := Metric.eball_mem_nhds (ψ x) hδ_pos
    have hmem_ind : (fun y : X ↦ ψ y) ⁻¹' Metric.eball (ψ x) δ ∈
        @nhds X (TopologicalSpace.induced (fun y : X ↦ ψ y) inferInstance) x := by
      rw [nhds_induced]
      exact preimage_mem_comap hball_ψ
    have hle_ind : initialTopology Φ ≤ TopologicalSpace.induced (fun y : X ↦ ψ y) inferInstance :=
      initialTopology_def Φ ▸ iInf₂_le ψ hψΦ
    exact Filter.le_def.mp (nhds_mono hle_ind) _ hmem_ind
  have hinter : (⋂ ψ ∈ t, {y : X | edist (ψ y) (ψ x) < δ}) ∈ @nhds X (initialTopology Φ) x :=
    (Filter.biInter_mem ht_fin).mpr ht_nhds
  refine Filter.mem_of_superset hinter fun y hy ↦ hVU (hball (a := toSignalDomain Φ y) ?_)
  rw [Metric.mem_eball, edist_toSignalDomain]
  refine lt_of_le_of_lt (iSup₂_le fun φ hφ ↦ ?_) h3δ
  obtain ⟨ψ, hψt, hφψ⟩ := mem_iUnion₂.mp (hcover hφ)
  have hφψ' : edist φ ψ < δ := Metric.mem_eball.mp hφψ
  have hψyx : edist (ψ y) (ψ x) < δ := mem_iInter₂.mp hy ψ hψt
  have hpt : ∀ z : X, edist (φ z) (ψ z) ≤ edist φ ψ := fun z ↦ by
    rw [edist_signal_eq_iSup]
    exact le_iSup (fun w : X ↦ edist (φ w) (ψ w)) z
  calc
    edist (φ y) (φ x)
        ≤ edist (φ y) (ψ y) + edist (ψ y) (ψ x) + edist (ψ x) (φ x) := edist_triangle4 _ _ _ _
    _ = edist (φ y) (ψ y) + edist (ψ y) (ψ x) + edist (φ x) (ψ x) := by rw [edist_comm (ψ x) (φ x)]
    _ ≤ edist φ ψ + edist (ψ y) (ψ x) + edist φ ψ :=
        add_le_add (add_le_add (hpt y) le_rfl) (hpt x)
    _ ≤ δ + δ + δ := add_le_add (add_le_add hφψ'.le hψyx.le) hφψ'.le

/-- For any perception pair `P` with totally bounded `P.signals`, `signalTopology P.signals`
coincides with `initialTopology P.signals`. -/
theorem signalTopology_eq_initialTopology_of_pair [Nonempty X] (P : PerceptionPair X)
    (hΦ : TotallyBounded P.signals) :
    signalTopology P.signals = initialTopology P.signals :=
  signalTopology_eq_initialTopology hΦ

end SignalContinuityAndInitialTopology

/-! ### 2. Theorem 3: Total Boundedness of $(X, D_X)$ -/

section TotallyBoundedDomain

variable {X : Type u}

/-- If $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is totally
bounded, then $(X, D_X)$ (`SignalDomain Φ`) is totally bounded. -/
theorem totallyBounded_signalDomain {Φ : Set ℓ^∞(X, ℝ)} (hΦ : TotallyBounded Φ) :
    TotallyBounded (Set.univ : Set (SignalDomain Φ)) := by
  rw [totallyBounded_iff_ultrafilter]
  intro u _
  rw [EMetric.cauchy_iff]
  refine ⟨u.neBot.ne, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, -, h3δ⟩ := exists_pos_ne_top_add_three_lt hε
  obtain ⟨t, htΦ, ht_fin, hcover⟩ := EMetric.totallyBounded_iff'.mp hΦ δ hδ_pos
  have hcauchy : ∀ ψ : t, ∃ S ∈ (u : Filter (SignalDomain Φ)),
      ∀ x ∈ S, ∀ y ∈ S, edist (ψ.1 ((toSignalDomain Φ).symm x))
        (ψ.1 ((toSignalDomain Φ).symm y)) < δ := by
    intro ψ
    let evalψ : SignalDomain Φ → ℝ := fun x ↦ ψ.1 ((toSignalDomain Φ).symm x)
    have hball : evalψ '' Set.univ ⊆ Metric.closedBall (0 : ℝ) ‖ψ.1‖ := by
      rintro _ ⟨x, -, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero ψ.1 ((toSignalDomain Φ).symm x)
    have htb_ψ : TotallyBounded (evalψ '' Set.univ) :=
      (isCompact_closedBall (0 : ℝ) ‖ψ.1‖).totallyBounded.subset hball
    have hle_princ : (u.map evalψ : Filter ℝ) ≤ 𝓟 (evalψ '' Set.univ) := by
      rw [Filter.le_principal_iff]
      exact image_mem_map univ_mem
    have hc_ψ : Cauchy (u.map evalψ : Filter ℝ) :=
      (u.map evalψ).cauchy_of_totallyBounded htb_ψ hle_princ
    obtain ⟨V, hV, hV_dist⟩ := (EMetric.cauchy_iff.mp hc_ψ).2 δ hδ_pos
    exact ⟨evalψ ⁻¹' V, hV, fun x hx y hy ↦ hV_dist (evalψ x) hx (evalψ y) hy⟩
  choose S hSu hS_dist using hcauchy
  have : Finite t := ht_fin.to_subtype
  refine ⟨⋂ ψ : t, S ψ, Filter.iInter_mem.mpr hSu, fun x hx y hy ↦ ?_⟩
  rw [edist_signalDomain_eq]
  refine lt_of_le_of_lt (iSup₂_le fun φ hφ ↦ ?_) h3δ
  obtain ⟨ψ, hψt, hφψ⟩ := mem_iUnion₂.mp (hcover hφ)
  have hφψ' : edist φ ψ < δ := Metric.mem_eball.mp hφψ
  have hψxy : edist (ψ ((toSignalDomain Φ).symm x)) (ψ ((toSignalDomain Φ).symm y)) < δ :=
    hS_dist ⟨ψ, hψt⟩ x (mem_iInter.mp hx ⟨ψ, hψt⟩) y (mem_iInter.mp hy ⟨ψ, hψt⟩)
  have hpt : ∀ z : X, edist (φ z) (ψ z) ≤ edist φ ψ := fun z ↦ by
    rw [edist_signal_eq_iSup]
    exact le_iSup (fun w : X ↦ edist (φ w) (ψ w)) z
  let x' := (toSignalDomain Φ).symm x
  let y' := (toSignalDomain Φ).symm y
  calc
    edist (φ x') (φ y')
        ≤ edist (φ x') (ψ x') + edist (ψ x') (ψ y') + edist (ψ y') (φ y') :=
          edist_triangle4 _ _ _ _
    _ = edist (φ x') (ψ x') + edist (ψ x') (ψ y') + edist (φ y') (ψ y') := by
          rw [edist_comm (ψ y') (φ y')]
    _ ≤ edist φ ψ + edist (ψ x') (ψ y') + edist φ ψ :=
          add_le_add (add_le_add (hpt x') le_rfl) (hpt y')
    _ ≤ δ + δ + δ := add_le_add (add_le_add hφψ'.le hψxy.le) hφψ'.le

/-- If `P.signals` is totally
bounded, then `P.Domain` is totally bounded. -/
theorem totallyBounded_domain [Nonempty X] (P : PerceptionPair X)
    (hΦ : TotallyBounded P.signals) :
    TotallyBounded (Set.univ : Set P.Domain) :=
  totallyBounded_signalDomain hΦ

end TotallyBoundedDomain

/-! ### 3. Proposition 4: $\mathrm{Aut}_\Phi(X) \subseteq \mathrm{Iso}(X)$ -/

section AutIsIsometry

variable {X : Type u}

/-- Every invertible $\Phi$-operation $g \in
\mathrm{Aut}_\Phi(X)$ preserves `signalEDist Φ` identically on $X$. -/
theorem signalEDist_comp_of_mem_signalAut {Φ : Set ℓ^∞(X, ℝ)} {g : Equiv.Perm X}
    (hg : g ∈ signalAut Φ) (x₁ x₂ : X) :
    signalEDist Φ (g x₁) (g x₂) = signalEDist Φ x₁ x₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun φ hφ ↦ ?_
    change edist (compRight φ g x₁) (compRight φ g x₂) ≤ signalEDist Φ x₁ x₂
    exact edist_apply_le_signalEDist (hg.1 φ hφ) x₁ x₂
  · refine iSup₂_le fun φ hφ ↦ ?_
    have h := edist_apply_le_signalEDist (hg.2 φ hφ) (g x₁) (g x₂)
    simpa only [compRight_apply, g.symm_apply_apply] using h

/-- Every $g \in \mathrm{Aut}_\Phi(X)$ induces an isometry
of `SignalDomain Φ`. -/
theorem isometry_signalDomain_of_mem_signalAut {Φ : Set ℓ^∞(X, ℝ)} {g : Equiv.Perm X}
    (hg : g ∈ signalAut Φ) :
    Isometry (toSignalDomain Φ ∘ g ∘ (toSignalDomain Φ).symm) := fun x₁ x₂ ↦
  signalEDist_comp_of_mem_signalAut hg ((toSignalDomain Φ).symm x₁) ((toSignalDomain Φ).symm x₂)

/-- Group homomorphism $\mathrm{Aut}_\Phi(X) \to (X \simeqᵢ X)$ implementing the inclusion
$\mathrm{Aut}_\Phi(X) \subseteq \mathrm{Iso}(X)$. -/
def signalAutToIsometryEquiv (Φ : Set ℓ^∞(X, ℝ)) :
    signalAut Φ →* (SignalDomain Φ ≃ᵢ SignalDomain Φ) where
  toFun g :=
    { toEquiv := ((toSignalDomain Φ).symm.trans g.1).trans (toSignalDomain Φ)
      isometry_toFun := isometry_signalDomain_of_mem_signalAut g.2 }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Pointwise evaluation formula for `PerceptionPair.signalAutToIsometryEquiv`. -/
theorem signalAutToIsometryEquiv_def (Φ : Set ℓ^∞(X, ℝ)) (g : signalAut Φ)
    (x : SignalDomain Φ) :
    signalAutToIsometryEquiv Φ g x = toSignalDomain Φ (g.1 ((toSignalDomain Φ).symm x)) :=
  rfl

@[simp, grind =]
theorem signalAutToIsometryEquiv_apply (Φ : Set ℓ^∞(X, ℝ)) (g : signalAut Φ)
    (x : SignalDomain Φ) :
    signalAutToIsometryEquiv Φ g x = toSignalDomain Φ (g.1 ((toSignalDomain Φ).symm x)) :=
  rfl

/-- Group homomorphism embedding `↥(autSubgroup Φ (signalAut Φ))` (equipped with $D_{\mathrm{Aut}}$)
into `UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)` (equipped with $d_\infty$). -/
def autToUniformIso (Φ : Set ℓ^∞(X, ℝ)) :
    ↥(autSubgroup Φ (signalAut Φ)) →*
      UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ) where
  toFun g := UniformIsometryEquiv.ofIsometryEquiv
    (signalAutToIsometryEquiv Φ ⟨toPerm Φ g.1, g.2⟩)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Explicit formula for `PerceptionPair.autToUniformIso`. -/
theorem autToUniformIso_def (Φ : Set ℓ^∞(X, ℝ)) (g : ↥(autSubgroup Φ (signalAut Φ))) :
    autToUniformIso Φ g =
      UniformIsometryEquiv.ofIsometryEquiv (signalAutToIsometryEquiv Φ ⟨toPerm Φ g.1, g.2⟩) :=
  rfl

@[simp, grind =]
theorem autToUniformIso_apply (Φ : Set ℓ^∞(X, ℝ)) (g : ↥(autSubgroup Φ (signalAut Φ)))
    (x : SignalDomain Φ) :
    autToUniformIso Φ g x = toSignalDomain Φ (toPerm Φ g.1 ((toSignalDomain Φ).symm x)) :=
  rfl

@[simp, grind =]
theorem autToUniformIso_symm_apply (Φ : Set ℓ^∞(X, ℝ)) (g : ↥(autSubgroup Φ (signalAut Φ)))
    (x : SignalDomain Φ) :
    (autToUniformIso Φ g).symm x =
      toSignalDomain Φ ((toPerm Φ g.1).symm ((toSignalDomain Φ).symm x)) :=
  rfl

/-- `PerceptionPair.autToUniformIso Φ` is injective (`\mathrm{Aut}_\Phi(X) \subseteq
\mathrm{Iso}(X)`). -/
theorem autToUniformIso_injective (Φ : Set ℓ^∞(X, ℝ)) :
    Function.Injective (autToUniformIso Φ) := by
  intro f g h
  apply Subtype.ext
  apply (toPerm Φ).injective
  ext x
  have hx := congr($h (toSignalDomain Φ x))
  simpa only [autToUniformIso_apply, toSignalDomain_symm_apply, Equiv.apply_eq_iff_eq] using hx

/-- `PerceptionPair.autToUniformIso Φ` is an isometry ($d_\infty|_{\mathrm{Aut}_\Phi(X)} =
D_{\mathrm{Aut}}$). -/
theorem isometry_autToUniformIso (Φ : Set ℓ^∞(X, ℝ)) :
    Isometry (autToUniformIso Φ) := fun f g ↦ by
  rw [UniformIsometryEquiv.edist_def, Subtype.edist_eq, edist_autSpace_eq,
    autEDist_eq_uniformEDist, uniformEDist_def]
  exact (toSignalDomain Φ).symm.iSup_congr fun _ ↦ rfl

/-- Canonical group homomorphism embedding `P.GroupSpace` into
`UniformIsometryEquiv P.Domain P.Domain`. -/
def groupToUniformIso [Nonempty X] (P : PerceptionPair X) :
    P.GroupSpace →* UniformIsometryEquiv P.Domain P.Domain :=
  (autToUniformIso P.signals).comp (Subgroup.inclusion fun _ hg ↦ P.group_le_aut hg)

/-- Explicit definition of `PerceptionPair.groupToUniformIso`. -/
theorem groupToUniformIso_def [Nonempty X] (P : PerceptionPair X) :
    P.groupToUniformIso =
      (autToUniformIso P.signals).comp
        (Subgroup.inclusion (H := autSubgroup P.signals P.group)
          (K := autSubgroup P.signals (signalAut P.signals)) fun _ hg ↦ P.group_le_aut hg) :=
  rfl

@[simp, grind =]
theorem groupToUniformIso_apply [Nonempty X] (P : PerceptionPair X) (g : P.GroupSpace)
    (x : P.Domain) :
    P.groupToUniformIso g x =
      toSignalDomain P.signals (P.groupPerm g ((toSignalDomain P.signals).symm x)) :=
  rfl

/-- `P.groupToUniformIso` is injective ($G \subseteq \mathrm{Iso}(X)$). -/
theorem groupToUniformIso_injective [Nonempty X] (P : PerceptionPair X) :
    Function.Injective P.groupToUniformIso :=
  (autToUniformIso_injective P.signals).comp (Subgroup.inclusion_injective _)

/-- `P.groupToUniformIso` is an isometry with respect to $D_{\mathrm{Aut}}$ and $d_\infty$. -/
theorem isometry_groupToUniformIso [Nonempty X] (P : PerceptionPair X) :
    Isometry P.groupToUniformIso := fun f g ↦
  isometry_autToUniformIso P.signals ⟨f.1, P.group_le_aut f.2⟩ ⟨g.1, P.group_le_aut g.2⟩

end AutIsIsometry

/-! ### 4. Proposition 5 and Theorem 6 -/

section TopologicalGroupAndAction

variable {X : Type u}

/-- For any subgroup $A$ of a topological group $G$, its
topological closure `A.topologicalClosure` has underlying set `closure (A : Set G)`, is closed in
$G$, and forms a topological group under the subspace topology. -/
theorem isTopologicalGroup_topologicalClosure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Subgroup G) :
    (A.topologicalClosure : Set G) = closure (A : Set G) ∧
      IsClosed (A.topologicalClosure : Set G) ∧
      IsTopologicalGroup ↥A.topologicalClosure :=
  ⟨A.topologicalClosure_coe, A.isClosed_topologicalClosure, inferInstance⟩

/-- For any subgroup `H` of `UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)`, its
topological closure has underlying set `closure H`, is closed, and forms a topological group. -/
theorem isTopologicalGroup_topologicalClosure_uniformIso (Φ : Set ℓ^∞(X, ℝ))
    (H : Subgroup (UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ))) :
    (H.topologicalClosure : Set (UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ))) =
      closure (H : Set (UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ))) ∧
      IsClosed (H.topologicalClosure :
        Set (UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ))) ∧
      IsTopologicalGroup ↥H.topologicalClosure :=
  isTopologicalGroup_topologicalClosure H

/-- Subadditivity of $D_{\mathrm{Aut}}$ under multiplication in `↥(autSubgroup Φ (signalAut Φ))`. -/
theorem edist_autGroup_mul_mul_le {Φ : Set ℓ^∞(X, ℝ)}
    (f₁ f₂ g₁ g₂ : ↥(autSubgroup Φ (signalAut Φ))) :
    edist (f₁ * g₁) (f₂ * g₂) ≤ edist f₁ f₂ + edist g₁ g₂ := by
  rw [← (isometry_autToUniformIso Φ).edist_eq, ← (isometry_autToUniformIso Φ).edist_eq f₁ f₂,
    ← (isometry_autToUniformIso Φ).edist_eq g₁ g₂, map_mul, map_mul]
  exact UniformIsometryEquiv.edist_mul_mul_le _ _ _ _

/-- Inversion in `↥(autSubgroup Φ (signalAut Φ))` preserves $D_{\mathrm{Aut}}$ identically. -/
theorem edist_autGroup_inv_inv {Φ : Set ℓ^∞(X, ℝ)} (f g : ↥(autSubgroup Φ (signalAut Φ))) :
    edist f⁻¹ g⁻¹ = edist f g := by
  rw [← (isometry_autToUniformIso Φ).edist_eq, ← (isometry_autToUniformIso Φ).edist_eq f g,
    map_inv, map_inv, UniformIsometryEquiv.edist_inv_inv]

/-- $\mathrm{Aut}_\Phi(X)$ (`↥(autSubgroup Φ (signalAut Φ))`)
is a uniform group under $D_{\mathrm{Aut}}$. -/
instance instIsUniformGroupAutGroup (Φ : Set ℓ^∞(X, ℝ)) :
    IsUniformGroup ↥(autSubgroup Φ (signalAut Φ)) :=
  (isometry_autToUniformIso Φ).isUniformInducing.isUniformGroup (autToUniformIso Φ)

/-- $\mathrm{Aut}_\Phi(X)$ (`↥(autSubgroup Φ (signalAut Φ))`)
is a topological group under $D_{\mathrm{Aut}}$. -/
instance instIsTopologicalGroupAutGroup (Φ : Set ℓ^∞(X, ℝ)) :
    IsTopologicalGroup ↥(autSubgroup Φ (signalAut Φ)) :=
  IsUniformGroup.isTopologicalGroup

/-- For any subgroup `H` of $\mathrm{Aut}_\Phi(X)$, its topological closure has underlying set
`closure H`, is closed, and forms a topological group. -/
theorem isTopologicalGroup_topologicalClosure_autSpace (Φ : Set ℓ^∞(X, ℝ))
    (H : Subgroup ↥(autSubgroup Φ (signalAut Φ))) :
    (H.topologicalClosure : Set ↥(autSubgroup Φ (signalAut Φ))) =
      closure (H : Set ↥(autSubgroup Φ (signalAut Φ))) ∧
      IsClosed (H.topologicalClosure : Set ↥(autSubgroup Φ (signalAut Φ))) ∧
      IsTopologicalGroup ↥H.topologicalClosure :=
  isTopologicalGroup_topologicalClosure H

/-- Every perception pair's equivariance group `P.GroupSpace` is a uniform group under
$D_{\mathrm{Aut}}$. -/
instance instIsUniformGroupGroupSpace [Nonempty X] (P : PerceptionPair X) :
    IsUniformGroup P.GroupSpace :=
  P.isometry_groupToUniformIso.isUniformInducing.isUniformGroup P.groupToUniformIso

/-- Every perception pair's equivariance group `P.GroupSpace` is a topological group under
$D_{\mathrm{Aut}}$. -/
instance instIsTopologicalGroupGroupSpace [Nonempty X] (P : PerceptionPair X) :
    IsTopologicalGroup P.GroupSpace :=
  IsUniformGroup.isTopologicalGroup

/-- Subadditivity of $D_\Phi$ along the right action $\rho(\varphi, g) = \varphi \circ g$:
`edist (φ₁ ∘ g₁) (φ₂ ∘ g₂) ≤ edist φ₁ φ₂ + edist g₁ g₂`. -/
theorem edist_compRight_aut_le {Φ : Set ℓ^∞(X, ℝ)} (φ₁ φ₂ : Φ)
    (g₁ g₂ : ↥(autSubgroup Φ (signalAut Φ))) :
    edist (compRight φ₁.1 (toPerm Φ g₁.1)) (compRight φ₂.1 (toPerm Φ g₂.1)) ≤
      edist φ₁ φ₂ + edist g₁ g₂ := by
  calc
    edist (compRight φ₁.1 (toPerm Φ g₁.1)) (compRight φ₂.1 (toPerm Φ g₂.1))
        ≤ edist (compRight φ₁.1 (toPerm Φ g₁.1)) (compRight φ₂.1 (toPerm Φ g₁.1)) +
            edist (compRight φ₂.1 (toPerm Φ g₁.1)) (compRight φ₂.1 (toPerm Φ g₂.1)) :=
          edist_triangle _ _ _
    _ = edist φ₁ φ₂ + edist (compRight φ₂.1 (toPerm Φ g₁.1)) (compRight φ₂.1 (toPerm Φ g₂.1)) := by
          rw [edist_compRight_equiv, Subtype.edist_eq]
    _ ≤ edist φ₁ φ₂ + edist g₁ g₂ := by
          refine add_le_add le_rfl ?_
          rw [Subtype.edist_eq, edist_autSpace_eq, autEDist_def]
          exact le_iSup₂ (f := fun ψ (_ : ψ ∈ Φ) ↦
            edist (compRight ψ (toPerm Φ g₁.1)) (compRight ψ (toPerm Φ g₂.1))) φ₂.1 φ₂.2

/-- The right action
$\rho : \Phi \times \mathrm{Aut}_\Phi(X) \to \Phi$, $(\varphi, g) \mapsto \varphi \circ g$
(`signalRightAction` along `autSubgroupMulEquiv`), is jointly continuous (`2`-Lipschitz on the
product space). -/
theorem continuous_signalRightAction (Φ : Set ℓ^∞(X, ℝ)) :
    Continuous (fun p : Φ × ↥(autSubgroup Φ (signalAut Φ)) ↦
      signalRightAction Φ p.1 (autSubgroupMulEquiv Φ (signalAut Φ) p.2)) := by
  refine (LipschitzWith.continuous (K := 2) fun p q ↦ ?_)
  calc
    edist (signalRightAction Φ p.1 (autSubgroupMulEquiv Φ (signalAut Φ) p.2))
        (signalRightAction Φ q.1 (autSubgroupMulEquiv Φ (signalAut Φ) q.2))
        = edist (compRight p.1.1 (toPerm Φ p.2.1)) (compRight q.1.1 (toPerm Φ q.2.1)) := rfl
    _ ≤ edist p.1 q.1 + edist p.2 q.2 := edist_compRight_aut_le p.1 q.1 p.2 q.2
    _ ≤ edist p q + edist p q := add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = (2 : ℝ≥0) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

/-- The right action
`P.act : P.Signals × P.GroupSpace → P.Signals` is jointly continuous. -/
theorem continuous_act [Nonempty X] (P : PerceptionPair X) :
    Continuous (fun p : P.Signals × P.GroupSpace ↦ P.act p.1 p.2) := by
  let inclGroup : P.GroupSpace → P.AutGroup := fun g ↦ ⟨g.1, P.group_le_aut g.2⟩
  have hiso : Isometry inclGroup := fun _ _ ↦ rfl
  let incl : P.Signals × P.GroupSpace → P.Signals × P.AutGroup :=
    fun p ↦ (p.1, inclGroup p.2)
  have hincl : Continuous incl := continuous_fst.prodMk (hiso.continuous.comp continuous_snd)
  exact (continuous_signalRightAction P.signals).comp hincl

end TopologicalGroupAndAction

/-! ### 5. Theorem 7: Total Boundedness of $(G, D_{\mathrm{Aut}})$ -/

section TotallyBoundedGroup

variable {X : Type u}

/-- If $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is totally
bounded, then $(\mathrm{Aut}_\Phi(X), D_{\mathrm{Aut}})$ is totally bounded. -/
theorem totallyBounded_autGroup {Φ : Set ℓ^∞(X, ℝ)} (hΦ : TotallyBounded Φ) :
    TotallyBounded (Set.univ : Set ↥(autSubgroup Φ (signalAut Φ))) := by
  rw [totallyBounded_iff_ultrafilter]
  intro u _
  rw [EMetric.cauchy_iff]
  refine ⟨u.neBot.ne, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, -, h3δ⟩ := exists_pos_ne_top_add_three_lt hε
  obtain ⟨t, htΦ, ht_fin, hcover⟩ := EMetric.totallyBounded_iff'.mp hΦ δ hδ_pos
  have hcauchy : ∀ ψ : t, ∃ S ∈ (u : Filter ↥(autSubgroup Φ (signalAut Φ))),
      ∀ g ∈ S, ∀ h ∈ S,
        edist (compRight ψ.1 (toPerm Φ g.1)) (compRight ψ.1 (toPerm Φ h.1)) < δ := by
    intro ψ
    have hψΦ : ψ.1 ∈ Φ := htΦ ψ.2
    let orbψ : ↥(autSubgroup Φ (signalAut Φ)) → ℓ^∞(X, ℝ) :=
      fun g ↦ compRight ψ.1 (toPerm Φ g.1)
    have hsub : orbψ '' Set.univ ⊆ Φ := by
      rintro _ ⟨g, -, rfl⟩
      exact g.2.1 ψ.1 hψΦ
    have hle_princ : (u.map orbψ : Filter ℓ^∞(X, ℝ)) ≤ 𝓟 Φ := by
      rw [Filter.le_principal_iff]
      exact Filter.mem_of_superset (image_mem_map univ_mem) hsub
    have hc_ψ : Cauchy (u.map orbψ : Filter ℓ^∞(X, ℝ)) :=
      (u.map orbψ).cauchy_of_totallyBounded hΦ hle_princ
    obtain ⟨V, hV, hV_dist⟩ := (EMetric.cauchy_iff.mp hc_ψ).2 δ hδ_pos
    exact ⟨orbψ ⁻¹' V, hV, fun g hg h hh ↦ hV_dist (orbψ g) hg (orbψ h) hh⟩
  choose S hSu hS_dist using hcauchy
  have : Finite t := ht_fin.to_subtype
  refine ⟨⋂ ψ : t, S ψ, Filter.iInter_mem.mpr hSu, fun g hg h hh ↦ ?_⟩
  rw [Subtype.edist_eq, edist_autSpace_eq, autEDist_def]
  refine lt_of_le_of_lt (iSup₂_le fun φ hφ ↦ ?_) h3δ
  obtain ⟨ψ, hψt, hφψ⟩ := mem_iUnion₂.mp (hcover hφ)
  have hφψ' : edist φ ψ < δ := Metric.mem_eball.mp hφψ
  have hψgh : edist (compRight ψ (toPerm Φ g.1)) (compRight ψ (toPerm Φ h.1)) < δ :=
    hS_dist ⟨ψ, hψt⟩ g (mem_iInter.mp hg ⟨ψ, hψt⟩) h (mem_iInter.mp hh ⟨ψ, hψt⟩)
  calc
    edist (compRight φ (toPerm Φ g.1)) (compRight φ (toPerm Φ h.1))
        ≤ edist (compRight φ (toPerm Φ g.1)) (compRight ψ (toPerm Φ g.1)) +
            edist (compRight ψ (toPerm Φ g.1)) (compRight ψ (toPerm Φ h.1)) +
            edist (compRight ψ (toPerm Φ h.1)) (compRight φ (toPerm Φ h.1)) :=
          edist_triangle4 _ _ _ _
    _ = edist φ ψ + edist (compRight ψ (toPerm Φ g.1)) (compRight ψ (toPerm Φ h.1)) +
          edist φ ψ := by
          rw [edist_compRight_equiv, edist_compRight_equiv, edist_comm ψ φ]
    _ ≤ δ + δ + δ := add_le_add (add_le_add hφψ'.le hψgh.le) hφψ'.le

/-- For every perception pair $P = (\Phi, G)$ with totally
bounded $\Phi$, $(G, D_{\mathrm{Aut}})$ (`P.GroupSpace`) is totally bounded. -/
theorem totallyBounded_groupSpace [Nonempty X] (P : PerceptionPair X)
    (hΦ : TotallyBounded P.signals) :
    TotallyBounded (Set.univ : Set P.GroupSpace) := by
  let incl : P.GroupSpace → P.AutGroup := fun g ↦ ⟨g.1, P.group_le_aut g.2⟩
  have hiso : Isometry incl := fun _ _ ↦ rfl
  rw [← totallyBounded_image_iff hiso.isUniformInducing]
  exact (totallyBounded_autGroup hΦ).subset (subset_univ _)

end TotallyBoundedGroup

/-! ### 6. Proposition 8 and Theorem 9 -/

section CompactnessOfIsoAndAut

variable {X : Type u}

/-- If $(X, D_X)$ (`SignalDomain Φ` under
`[IsSignalMetric Φ]`) is compact, then $(\mathrm{Iso}(X), d_\infty)$
(`UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)`) is compact. -/
theorem compactSpace_uniformIsometryEquiv_signalDomain (Φ : Set ℓ^∞(X, ℝ)) [IsSignalMetric Φ]
    [CompactSpace (SignalDomain Φ)] :
    CompactSpace (UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) :=
  inferInstance

/-- Whenever `P.Domain` is a compact metric space, `UniformIsometryEquiv P.Domain P.Domain` is
compact. -/
theorem compactSpace_domainUniformIso [Nonempty X] (P : PerceptionPair X)
    [IsSignalMetric P.signals] [CompactSpace P.Domain] :
    CompactSpace (UniformIsometryEquiv P.Domain P.Domain) :=
  inferInstance

/-- Underlying self-map of $X$ associated with an element $g \in
\mathrm{Iso}(\mathrm{SignalDomain}\,\Phi)$. -/
def domainIsoFun {Φ : Set ℓ^∞(X, ℝ)}
    (g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) : X → X :=
  (toSignalDomain Φ).symm ∘ g ∘ toSignalDomain Φ

/-- Explicit definition of `PerceptionPair.domainIsoFun`. -/
theorem domainIsoFun_def {Φ : Set ℓ^∞(X, ℝ)}
    (g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) :
    domainIsoFun g = (toSignalDomain Φ).symm ∘ g ∘ toSignalDomain Φ :=
  rfl

@[simp, grind =]
theorem domainIsoFun_apply {Φ : Set ℓ^∞(X, ℝ)}
    (g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) (x : X) :
    domainIsoFun g x = (toSignalDomain Φ).symm (g (toSignalDomain Φ x)) :=
  rfl

/-- Pointwise extended distance bound $\mathrm{edist}(\varphi \circ g, \varphi \circ h) \le
d_\infty(g, h)$ for every $\varphi \in \Phi$ and $g, h \in \mathrm{Iso}(X)$. -/
theorem edist_compRight_domainIsoFun_le {Φ : Set ℓ^∞(X, ℝ)} {φ : ℓ^∞(X, ℝ)} (hφ : φ ∈ Φ)
    (g h : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) :
    edist (compRight φ (domainIsoFun g)) (compRight φ (domainIsoFun h)) ≤ edist g h := by
  rw [edist_signal_eq_iSup]
  refine iSup_le fun x ↦ ?_
  calc
    edist (compRight φ (domainIsoFun g) x) (compRight φ (domainIsoFun h) x)
        = edist (φ (domainIsoFun g x)) (φ (domainIsoFun h x)) := rfl
    _ ≤ signalEDist Φ (domainIsoFun g x) (domainIsoFun h x) :=
          edist_apply_le_signalEDist hφ (domainIsoFun g x) (domainIsoFun h x)
    _ = edist (g (toSignalDomain Φ x)) (h (toSignalDomain Φ x)) := by
          simp [edist_signalDomain_eq, domainIsoFun]
    _ ≤ edist g h := UniformIsometryEquiv.edist_apply_le g h (toSignalDomain Φ x)

/-- Extended Hausdorff non-expansivity: for all
$g, h \in \mathrm{Iso}(X)$, $d_{\mathcal{H}}(\Phi g, \Phi h) \le d_\infty(g, h)$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem hausdorffEDist_image_compRight_le (Φ : Set ℓ^∞(X, ℝ))
    (g h : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) :
    Metric.hausdorffEDist ((fun φ ↦ compRight φ (domainIsoFun g)) '' Φ)
      ((fun φ ↦ compRight φ (domainIsoFun h)) '' Φ) ≤ edist g h := by
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨compRight φ (domainIsoFun h), mem_image_of_mem _ hφ,
      edist_compRight_domainIsoFun_le hφ g h⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨compRight φ (domainIsoFun g), mem_image_of_mem _ hφ, ?_⟩
    rw [edist_comm]
    exact edist_compRight_domainIsoFun_le hφ g h

/-- When $(X, D_X)$ is a bounded
metric space (in particular when $(X, D_X)$ is compact), the map $g \mapsto \Phi g$ is
non-expansive from $(\mathrm{Iso}(X), d_\infty)$ into subsets of $\ell^\infty(X, \mathbb{R})$ with
the Hausdorff distance $d_{\mathcal{H}}$. -/
theorem hausdorffDist_image_compRight_le (Φ : Set ℓ^∞(X, ℝ)) [IsSignalMetric Φ]
    [BoundedSpace (SignalDomain Φ)]
    (g h : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)) :
    Metric.hausdorffDist ((fun φ ↦ compRight φ (domainIsoFun g)) '' Φ)
      ((fun φ ↦ compRight φ (domainIsoFun h)) '' Φ) ≤ dist g h := by
  rw [Metric.hausdorffDist, dist_edist]
  exact ENNReal.toReal_mono (edist_ne_top g h) (hausdorffEDist_image_compRight_le Φ g h)

/-- Characterization of the image of $\mathrm{Aut}_\Phi(X)$ inside $\mathrm{Iso}(X)$: an isometry
$g \in \mathrm{Iso}(X)$ lies in `Set.range (autToUniformIso Φ)` if and only if both $g$ and
$g^{-1}$ map $\Phi$ into $\Phi$ by right composition. -/
theorem mem_range_autToUniformIso_iff {Φ : Set ℓ^∞(X, ℝ)}
    {g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)} :
    g ∈ Set.range (autToUniformIso Φ) ↔
      IsSignalOperation Φ (domainIsoFun g) ∧ IsSignalOperation Φ (domainIsoFun g.symm) := by
  constructor
  · rintro ⟨f, rfl⟩
    have heq₁ : domainIsoFun (autToUniformIso Φ f) = ⇑(toPerm Φ f.1) := by
      ext x; simp [domainIsoFun]
    have heq₂ : domainIsoFun (autToUniformIso Φ f).symm = ⇑(toPerm Φ f.1).symm := by
      ext x; simp [domainIsoFun]
    rw [heq₁, heq₂]
    exact f.2
  · rintro ⟨hg₁, hg₂⟩
    let p : Equiv.Perm X := ((toSignalDomain Φ).trans g.toIsometryEquiv.toEquiv).trans
      (toSignalDomain Φ).symm
    have hp_coe : ⇑p = domainIsoFun g := rfl
    have hp_symm : ⇑p.symm = domainIsoFun g.symm := rfl
    have hp_mem : p ∈ signalAut Φ := ⟨hp_coe ▸ hg₁, hp_symm ▸ hg₂⟩
    refine ⟨⟨(toPerm Φ).symm p, hp_mem⟩, ?_⟩
    ext x
    simp [p]

/-- Whenever $\Phi \subseteq
\ell^\infty(X, \mathbb{R})$ is closed, the image of $\mathrm{Aut}_\Phi(X)$ under
`autToUniformIso Φ` is closed in `UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ)` (for any
extended pseudometric domain, without requiring $\Phi \neq \emptyset$ or compactness). -/
theorem isClosed_range_autToUniformIso {Φ : Set ℓ^∞(X, ℝ)} (hΦ : IsClosed Φ) :
    IsClosed (Set.range (autToUniformIso Φ)) := by
  have hrange : Set.range (autToUniformIso Φ) =
      (⋂ φ ∈ Φ, {g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ) |
        compRight φ (domainIsoFun g) ∈ Φ}) ∩
      (⋂ φ ∈ Φ, {g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ) |
        compRight φ (domainIsoFun g.symm) ∈ Φ}) := by
    ext g
    rw [Set.mem_inter_iff, Set.mem_iInter₂, Set.mem_iInter₂, mem_range_autToUniformIso_iff,
      isSignalOperation_iff, isSignalOperation_iff]
    rfl
  rw [hrange]
  have hcont_orb : ∀ φ ∈ Φ,
      Continuous (fun g : UniformIsometryEquiv (SignalDomain Φ) (SignalDomain Φ) ↦
        compRight φ (domainIsoFun g)) := fun φ hφ ↦
    LipschitzWith.continuous (K := 1) fun g h ↦ by
      simpa only [ENNReal.coe_one, one_mul] using edist_compRight_domainIsoFun_le hφ g h
  refine IsClosed.inter ?_ ?_
  · exact isClosed_biInter fun φ hφ ↦ hΦ.preimage (hcont_orb φ hφ)
  · exact isClosed_biInter fun φ hφ ↦
      hΦ.preimage ((hcont_orb φ hφ).comp UniformIsometryEquiv.isometry_symm.continuous)

/-- If $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is compact
and $(X, D_X)$ (`SignalDomain Φ` under `[IsSignalMetric Φ]`) is compact, then the image of
$\mathrm{Aut}_\Phi(X)$ in $\mathrm{Iso}(X)$ is compact. -/
theorem isCompact_range_autToUniformIso {Φ : Set ℓ^∞(X, ℝ)} [IsSignalMetric Φ]
    [CompactSpace (SignalDomain Φ)] (hΦ : _root_.IsCompact Φ) :
    _root_.IsCompact (Set.range (autToUniformIso Φ)) :=
  (isClosed_range_autToUniformIso hΦ.isClosed).isCompact

/-- If $\Phi \subseteq \ell^\infty(X, \mathbb{R})$ is compact
and $(X, D_X)$ is a compact metric space, then $(\mathrm{Aut}_\Phi(X), D_{\mathrm{Aut}})$ is
compact. -/
theorem compactSpace_autGroup_of_isCompact {Φ : Set ℓ^∞(X, ℝ)} [IsSignalMetric Φ]
    [CompactSpace (SignalDomain Φ)] (hΦ : _root_.IsCompact Φ) :
    CompactSpace ↥(autSubgroup Φ (signalAut Φ)) :=
  ⟨(isometry_autToUniformIso Φ).isEmbedding.isCompact_iff.mpr
    (by rw [image_univ]; exact isCompact_range_autToUniformIso hΦ)⟩

/-- When `P.Signals` and `P.Domain` are
compact and `[IsSignalMetric P.signals]`, `P.AutGroup` is compact. -/
instance instCompactSpaceAutGroup [Nonempty X] (P : PerceptionPair X) [IsSignalMetric P.signals]
    [CompactSpace P.Signals] [CompactSpace P.Domain] :
    CompactSpace P.AutGroup := by
  have hΦ : _root_.IsCompact P.signals := isCompact_iff_compactSpace.mpr ‹CompactSpace P.Signals›
  exact compactSpace_autGroup_of_isCompact hΦ

end CompactnessOfIsoAndAut

end PerceptionPair

/-! ### 7. Theorem 10: Compactness of the Space of All GENEOs -/

namespace GENEO

section CompactSpace

variable {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
  {P : PerceptionPair X} {Q : PerceptionPair Y} {T : P.GroupSpace →* Q.GroupSpace}

/-- Bundle a GENEO $F : P.\mathrm{Signals} \to Q.\mathrm{Signals}$ as a continuous map
`C(P.Signals, Q.Signals)`. -/
def toContinuousMap (F : GENEO P Q T) : C(P.Signals, Q.Signals) :=
  ⟨F, F.lipschitz.continuous⟩

/-- Explicit definition of `GENEO.toContinuousMap`. -/
theorem toContinuousMap_def (F : GENEO P Q T) :
    F.toContinuousMap = ⟨F, F.lipschitz.continuous⟩ :=
  rfl

@[simp, grind =]
theorem toContinuousMap_apply (F : GENEO P Q T) (φ : P.Signals) :
    F.toContinuousMap φ = F φ :=
  rfl

/-- When `P.Signals` is compact, `GENEO.toContinuousMap` is an isometric embedding from
`GENEO P Q T` into `C(P.Signals, Q.Signals)`. -/
theorem isometry_toContinuousMap [CompactSpace P.Signals] :
    Isometry (toContinuousMap : GENEO P Q T → C(P.Signals, Q.Signals)) := fun F₁ F₂ ↦ by
  rw [ContinuousMap.edist_eq_iSup]
  rfl

/-- Characterization of the image of `GENEO P Q T` inside `C(P.Signals, Q.Signals)`. -/
theorem range_toContinuousMap_eq :
    Set.range (toContinuousMap : GENEO P Q T → C(P.Signals, Q.Signals)) =
      {f : C(P.Signals, Q.Signals) | PerceptionPair.IsGENEO P Q T f} := by
  refine Subset.antisymm (range_subset_iff.mpr fun F ↦ F.isGENEO) fun f hf ↦ ?_
  exact ⟨⟨f, hf.1, hf.2⟩, rfl⟩

/-- The image of `GENEO P Q T` in `C(P.Signals, Q.Signals)` is closed. -/
theorem isClosed_range_toContinuousMap :
    IsClosed (Set.range (toContinuousMap : GENEO P Q T → C(P.Signals, Q.Signals))) := by
  rw [range_toContinuousMap_eq]
  have heq : {f : C(P.Signals, Q.Signals) | PerceptionPair.IsGENEO P Q T f} =
      (⋂ (φ : P.Signals) (g : P.GroupSpace),
        {f : C(P.Signals, Q.Signals) | f (P.act φ g) = Q.act (f φ) (T g)}) ∩
      (⋂ (φ₁ : P.Signals) (φ₂ : P.Signals),
        {f : C(P.Signals, Q.Signals) | dist (f φ₁) (f φ₂) ≤ dist φ₁ φ₂}) := by
    ext f
    simp [PerceptionPair.isGENEO_iff, PerceptionPair.isGEO_iff, lipschitzWith_iff_dist_le_mul]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun φ ↦ isClosed_iInter fun g ↦ ?_
    have hact_cont : Continuous (fun ψ : Q.Signals ↦ Q.act ψ (T g)) :=
      (Isometry.of_dist_eq fun ψ₁ ψ₂ ↦ Q.dist_act_act ψ₁ ψ₂ (T g)).continuous
    exact isClosed_eq (continuous_eval_const (P.act φ g))
      (hact_cont.comp (continuous_eval_const φ))
  · refine isClosed_iInter fun φ₁ ↦ isClosed_iInter fun φ₂ ↦ ?_
    exact isClosed_le ((continuous_eval_const φ₁).dist (continuous_eval_const φ₂))
      continuous_const

/-- Whenever the signal spaces $\Phi$ (`P.Signals`) and $\Psi$
(`Q.Signals`) are compact, the space $(\mathcal{F}_T^{\mathrm{all}}, D_{\mathrm{GENEO}})$
(`GENEO P Q T`) of all GENEOs with respect to $T$ is compact. -/
instance instCompactSpace [CompactSpace P.Signals] [CompactSpace Q.Signals] :
    CompactSpace (GENEO P Q T) := by
  let Φ_iso : C(P.Signals, Q.Signals) ≃ᵢ (P.Signals →ᵇ Q.Signals) :=
    ContinuousMap.isometryEquivBoundedOfCompact P.Signals Q.Signals
  let S : Set C(P.Signals, Q.Signals) :=
    Set.range (toContinuousMap : GENEO P Q T → C(P.Signals, Q.Signals))
  have hclosedB : IsClosed (Φ_iso '' S) :=
    Φ_iso.toHomeomorph.isClosed_image.mpr isClosed_range_toContinuousMap
  have hequi : Equicontinuous ((↑) : Φ_iso '' S → P.Signals → Q.Signals) := by
    refine (LipschitzWith.uniformEquicontinuous
      (fun (g : Φ_iso '' S) φ ↦ g.1 φ) 1 ?_).equicontinuous
    rintro ⟨g, f, hfS, rfl⟩
    have hf_gen : PerceptionPair.IsGENEO P Q T f := by
      change f ∈ Set.range toContinuousMap at hfS
      rw [range_toContinuousMap_eq] at hfS
      exact hfS
    exact hf_gen.2
  have hcompB : IsCompact (Φ_iso '' S) :=
    BoundedContinuousFunction.arzela_ascoli₁ (Φ_iso '' S) hclosedB hequi
  have hcompS : IsCompact S := by
    simpa only [S, image_image, Φ_iso.symm_apply_apply, image_id'] using
      hcompB.image Φ_iso.symm.continuous
  exact ⟨isometry_toContinuousMap.isEmbedding.isCompact_iff.mpr (by rwa [image_univ])⟩

/-- Whenever `P.signals` and `Q.signals` are compact subsets of $\ell^\infty$, the set of all
GENEOs `GENEO P Q T` is compact. -/
theorem isCompact_univ_of_isCompact (P : PerceptionPair X) (Q : PerceptionPair Y)
    (T : P.GroupSpace →* Q.GroupSpace) (hΦ : IsCompact P.signals) (hΨ : IsCompact Q.signals) :
    IsCompact (Set.univ : Set (GENEO P Q T)) := by
  have : CompactSpace P.Signals := isCompact_iff_compactSpace.mp hΦ
  have : CompactSpace Q.Signals := isCompact_iff_compactSpace.mp hΨ
  exact isCompact_univ

end CompactSpace

end GENEO

end

end Papers.arxiv_2210_04043
