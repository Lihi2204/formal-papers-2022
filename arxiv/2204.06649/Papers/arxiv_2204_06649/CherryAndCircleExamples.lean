module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.TopologicalStability
public import PaperLib.Dynamics.Circle.ExpandingMap
public import PaperLib.Dynamics.Circle.MapLift
public import PaperLib.Dynamics.Flow.MinimalSet
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.CompactOpen

import Mathlib.NumberTheory.Real.Irrational

/-!
# Cherry Flows, Concrete Bebutov Realization, and Circle Doubling Invariants

This module formalizes the Cherry flow system, absence of nonstationary periodic orbits,
topological transitivity on the complement of the sink basin, concrete Bebutov-shift Cherry model
inhabitation, and expansivity and shadowing invariants of the circle doubling map and its
homeomorphic conjugates from Section 4 of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff
Topological Stability for non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis
Eduardo Osorio Acevedo) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».CherryFlowSystem`,
  `Papers.«arxiv-2204.06649».CherryFlowSystem.no_nonstationary_periodic_orbit`,
  `Papers.«arxiv-2204.06649».CherryFlowSystem.closure_forwardOrbit_c_eq_complSinkBasin`,
  `Papers.«arxiv-2204.06649».CherryFlowSystem.isTopologicallyTransitive_complSinkBasin`:
  Cherry flows, absence of periodic orbits, and transitivity on `Λ = M \ W^s(p_s)`.
- `Papers.«arxiv-2204.06649».CherryModelCarrier`,
  `Papers.«arxiv-2204.06649».cherryModelSystem`,
  `Papers.«arxiv-2204.06649».nonempty_cherryFlowSystem`: concrete inhabited `CherryFlowSystem`
  realized as an invariant subspace of the Bebutov shift flow on `C(ℝ, ℂ × ℝ)`.
- `Papers.«arxiv-2204.06649».isPositivelyExpansive_circleMulMap_two`,
  `Papers.«arxiv-2204.06649».hasShadowingProperty_circleMulMap_two`,
  `Papers.«arxiv-2204.06649».isPositivelyExpansive_conj_circleMulMap_two`,
  `Papers.«arxiv-2204.06649».isUniformPositivelyExpansive_conj_circleMulMap_two`,
  `Papers.«arxiv-2204.06649».hasShadowingProperty_conj_circleMulMap_two`: expansivity and
  shadowing of `Dynamics.circleMulMap 2` and any homeomorphic conjugate `i_n ∘ g ∘ i_n⁻¹`.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 4:
  Example 2 and Lemma 4.3 (L1297–1332) and Example 3 (L1366–1376).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Dynamics
open scoped Topology ENNReal

/-! ### Cherry flow systems, absence of periodic orbits, and transitivity -/

/-- A Cherry flow on a Hausdorff space `M`: a continuous flow `φ : Flow ℝ M` with distinct
stationary saddle `σ` and attracting sink `p_s`, a transverse circle embedding
`sec : UnitAddCircle → M` disjoint from `{σ, p_s}`, a sink open arc `Dynamics.circleIoo a b`
whose positive orbits converge to `p_s`, stable separatrices at `a` and `b` converging forward to
`σ`, an unstable separatrix crossing `sec γ` converging backward to `σ`, and a continuous
degree-one Poincaré lift `F : CircleDeg1Lift` that is constant `γ` on `[a, b]`, `lam`-expanding
outside `[a, b]`, and has irrational translation number. -/
structure CherryFlowSystem (M : Type*) [TopologicalSpace M] [T2Space M] where
  /-- Underlying continuous real flow on `M`. -/
  φ : Flow ℝ M
  /-- Saddle equilibrium point of `φ`. -/
  σ : M
  /-- Attracting sink equilibrium point of `φ`. -/
  p_s : M
  σ_ne_sink : σ ≠ p_s
  isStationaryPt_σ : φ.IsStationaryPt σ
  isStationaryPt_sink : φ.IsStationaryPt p_s
  sink_attracting : ∃ U ∈ 𝓝 p_s, ∀ z ∈ U, Tendsto (fun t : ℝ ↦ φ t z) atTop (𝓝 p_s)
  /-- Transverse meridian circle embedding into `M`. -/
  sec : UnitAddCircle → M
  isEmbedding_section : Topology.IsEmbedding sec
  σ_notMem_section : σ ∉ range sec
  sink_notMem_section : p_s ∉ range sec
  /-- Uniform positive lower bound on Poincaré return times. -/
  sectionSep : ℝ
  sectionSep_pos : 0 < sectionSep
  /-- Left endpoint of the flat sink interval in `ℝ`. -/
  a : ℝ
  /-- Right endpoint of the flat sink interval in `ℝ`. -/
  b : ℝ
  /-- Unstable-separatrix hit coordinate in `ℝ`. -/
  γ : ℝ
  /-- Expansion factor outside `[a, b]`. -/
  lam : ℝ
  a_lt_b : a < b
  b_sub_a_lt_one : b - a < 1
  one_lt_lam : 1 < lam
  /-- Monotone degree-one lift of the extended Poincaré map on `sec`. -/
  F : CircleDeg1Lift
  continuous_lift : Continuous F
  lift_eq_on_Icc : ∀ x ∈ Icc a b, F x = γ
  expanding_outside_Icc : ∀ x y : ℝ, b ≤ x → x ≤ y → y ≤ a + 1 → lam * (y - x) ≤ F y - F x
  irrational_translationNumber : Irrational F.translationNumber
  tendsto_sink_on_Ioo :
    ∀ θ ∈ Dynamics.circleIoo a b, Tendsto (fun t : ℝ ↦ φ t (sec θ)) atTop (𝓝 p_s)
  tendsto_σ_at_a : Tendsto (fun t : ℝ ↦ φ t (sec a)) atTop (𝓝 σ)
  tendsto_σ_at_b : Tendsto (fun t : ℝ ↦ φ t (sec b)) atTop (𝓝 σ)
  tendsto_σ_at_c_neg : Tendsto (fun t : ℝ ↦ φ (-t) (sec γ)) atTop (𝓝 σ)
  /-- First positive return time to `range sec` for points outside `Dynamics.circleIcc a b`. -/
  returnTime : UnitAddCircle → ℝ
  sectionSep_le_returnTime : ∀ θ ∉ Dynamics.circleIcc a b, sectionSep ≤ returnTime θ
  flow_returnTime_eq :
    ∀ θ ∉ Dynamics.circleIcc a b, φ (returnTime θ) (sec θ) = sec (F.toCircle θ)
  notMem_section_before_return :
    ∀ θ ∉ Dynamics.circleIcc a b, ∀ t ∈ Ioo 0 (returnTime θ), φ t (sec θ) ∉ range sec
  orbit_decomp :
    ∀ z : M, z = σ ∨ z = p_s ∨ Tendsto (fun t : ℝ ↦ φ t z) atTop (𝓝 p_s) ∨
      ∃ (t : ℝ) (θ : UnitAddCircle), z = φ t (sec θ)

namespace CherryFlowSystem

variable {M : Type*} [TopologicalSpace M] [T2Space M] (C : CherryFlowSystem M)

/-- Complement `Λ = M \ W^s(p_s)` of the stable basin of the sink `p_s`. -/
@[expose]
def complSinkBasin : Set M :=
  {z : M | ¬ Tendsto (fun t : ℝ ↦ C.φ t z) atTop (𝓝 C.p_s)}

private lemma periodicPts_toCircle_eq_empty : periodicPts C.F.toCircle = ∅ := by
  by_contra hne
  rcases (C.F.periodicPts_toCircle_nonempty_iff_exists_rat_translationNumber
    C.continuous_lift).mp (nonempty_iff_ne_empty.mpr hne) with ⟨m, n, -, hτ⟩
  exact C.irrational_translationNumber ⟨(m : ℚ) / (n : ℚ), by push_cast; exact hτ.symm⟩
private lemma eq_of_periodic_tendsto {z q : M} {T : ℝ} (hT : 0 < T) (hper : C.φ T z = z)
    (htend : Tendsto (fun t : ℝ ↦ C.φ t z) atTop (𝓝 q)) : z = q := by
  have hiter : ∀ k : ℕ, C.φ ((k : ℝ) * T) z = z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [(by push_cast; ring : ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T), C.φ.map_add, ih, hper]
  have hlim := htend.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  simp only [Function.comp_def, hiter] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim
private lemma mem_circleIcc_iff_or_endpoints (θ : UnitAddCircle) :
    θ ∈ Dynamics.circleIcc C.a C.b ↔
      θ ∈ Dynamics.circleIoo C.a C.b ∨ θ = (C.a : UnitAddCircle) ∨ θ = (C.b : UnitAddCircle) := by
  refine ⟨fun ⟨x, ⟨hxa, hxb⟩, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hxa with rfl | hxa'
    · exact Or.inr (Or.inl h.symm)
    · rcases eq_or_lt_of_le hxb with rfl | hxb'
      · exact Or.inr (Or.inr h.symm)
      · exact Or.inl ⟨x, ⟨hxa', hxb'⟩, h⟩
  · rcases h with h | rfl | rfl
    · exact Dynamics.circleIoo_subset_circleIcc C.a C.b h
    · exact ⟨C.a, ⟨le_rfl, C.a_lt_b.le⟩, rfl⟩
    · exact ⟨C.b, ⟨C.a_lt_b.le, le_rfl⟩, rfl⟩
private def returnTimeSum (θ : UnitAddCircle) : ℕ → ℝ
  | 0 => 0
  | k + 1 => returnTimeSum θ k + C.returnTime (C.F.toCircle^[k] θ)
private lemma returnTimeSum_step {θ : UnitAddCircle} {k : ℕ}
    (hout : ∀ j < k, C.F.toCircle^[j] θ ∉ Dynamics.circleIcc C.a C.b) :
    (k : ℝ) * C.sectionSep ≤ C.returnTimeSum θ k ∧
      C.φ (C.returnTimeSum θ k) (C.sec θ) = C.sec (C.F.toCircle^[k] θ) := by
  induction k with
  | zero => simp [returnTimeSum]
  | succ k ih =>
    rcases ih (fun j hj ↦ hout j (Nat.lt_succ_of_lt hj)) with ⟨hle, hφ⟩
    have hjk := hout k (Nat.lt_succ_self k); rw [returnTimeSum]
    exact ⟨by push_cast; linarith [C.sectionSep_le_returnTime _ hjk], by
      rw [add_comm, C.φ.map_add, hφ, C.flow_returnTime_eq _ hjk, Function.iterate_succ_apply']⟩
private lemma eq_returnTimeSum_of_mem_section {θ : UnitAddCircle}
    (hout : ∀ j : ℕ, C.F.toCircle^[j] θ ∉ Dynamics.circleIcc C.a C.b) {T : ℝ} (hT : 0 ≤ T)
    (hmem : C.φ T (C.sec θ) ∈ range C.sec) : ∃ k : ℕ, T = C.returnTimeSum θ k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T / C.sectionSep)
  have hex : ∃ k : ℕ, T < C.returnTimeSum θ k := ⟨N, by
    linarith [(div_lt_iff₀ C.sectionSep_pos).mp hN,
      (C.returnTimeSum_step (θ := θ) (k := N) fun j _ ↦ hout j).1]⟩
  classical
  let m := Nat.find hex
  have hm_lt : T < C.returnTimeSum θ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, returnTimeSum] at hm_lt; linarith
  obtain ⟨k, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rcases eq_or_lt_of_le (le_of_not_gt (Nat.find_min hex (hm_eq ▸ Nat.lt_succ_self k)))
    with rfl | hk_lt
  · exact ⟨k, rfl⟩
  · exfalso; rw [hm_eq, returnTimeSum] at hm_lt
    have hnot := C.notMem_section_before_return _ (hout k) (T - C.returnTimeSum θ k)
      ⟨by linarith, by linarith⟩
    have heq : C.φ (T - C.returnTimeSum θ k) (C.sec (C.F.toCircle^[k] θ)) = C.φ T (C.sec θ) := by
      rw [← (C.returnTimeSum_step (θ := θ) (k := k) fun j _ ↦ hout j).2, ← C.φ.map_add,
        sub_add_cancel]
    exact hnot (heq ▸ hmem)

/-- Every Cherry flow has no nonstationary periodic orbits. -/
theorem no_nonstationary_periodic_orbit {z : M} (hz : ¬ C.φ.IsStationaryPt z)
    {T : ℝ} (hT : 0 < T) : C.φ T z ≠ z := by
  intro hper
  rcases C.orbit_decomp z with rfl | rfl | hsink | ⟨t₀, θ₀, rfl⟩
  · exact hz C.isStationaryPt_σ
  · exact hz C.isStationaryPt_sink
  · exact hz (C.eq_of_periodic_tendsto hT hper hsink ▸ C.isStationaryPt_sink)
  · have hper₀ : C.φ T (C.sec θ₀) = C.sec θ₀ := by
      have h1 : C.φ (-t₀ + (T + t₀)) (C.sec θ₀) = C.φ (-t₀ + t₀) (C.sec θ₀) := by
        rw [C.φ.map_add (-t₀), C.φ.map_add (-t₀), C.φ.map_add T t₀, hper]
      rwa [(by ring : -t₀ + (T + t₀) = T), (by ring : -t₀ + t₀ = 0), C.φ.map_zero_apply] at h1
    have hout : ∀ j : ℕ, C.F.toCircle^[j] θ₀ ∉ Dynamics.circleIcc C.a C.b := fun j hj ↦ by
      classical
      let hex : ∃ i : ℕ, C.F.toCircle^[i] θ₀ ∈ Dynamics.circleIcc C.a C.b := ⟨j, hj⟩
      let i₀ := Nat.find hex
      have hS := (C.returnTimeSum_step (θ := θ₀) (k := i₀) fun r hr ↦ Nat.find_min hex hr).2
      have hper_i : C.φ T (C.sec (C.F.toCircle^[i₀] θ₀)) = C.sec (C.F.toCircle^[i₀] θ₀) := by
        rw [← hS, ← C.φ.map_add, add_comm T, C.φ.map_add, hper₀]
      rcases (C.mem_circleIcc_iff_or_endpoints _).mp (Nat.find_spec hex) with hIoo | heq | heq
      · exact C.sink_notMem_section ⟨_, C.eq_of_periodic_tendsto hT hper_i
          (C.tendsto_sink_on_Ioo _ hIoo)⟩
      · rw [heq] at hper_i
        exact C.σ_notMem_section ⟨_, C.eq_of_periodic_tendsto hT hper_i C.tendsto_σ_at_a⟩
      · rw [heq] at hper_i
        exact C.σ_notMem_section ⟨_, C.eq_of_periodic_tendsto hT hper_i C.tendsto_σ_at_b⟩
    rcases C.eq_returnTimeSum_of_mem_section hout hT.le ⟨θ₀, hper₀.symm⟩ with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0, returnTimeSum] at hk; linarith
    have hinj : C.F.toCircle^[k] θ₀ = θ₀ := C.isEmbedding_section.injective
      (((C.returnTimeSum_step (θ := θ₀) (k := k) fun j _ ↦ hout j).2).symm.trans (hk ▸ hper₀))
    have hmem_per : θ₀ ∈ periodicPts C.F.toCircle := ⟨k, hk_pos, hinj⟩
    rw [C.periodicPts_toCircle_eq_empty] at hmem_per; exact hmem_per

private lemma tendsto_flow_shift_iff (s : ℝ) (z q : M) :
    Tendsto (fun t : ℝ ↦ C.φ t (C.φ s z)) atTop (𝓝 q) ↔
      Tendsto (fun t : ℝ ↦ C.φ t z) atTop (𝓝 q) :=
  ⟨fun h ↦ (h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr
      fun t ↦ by simp [Function.comp_apply, ← C.φ.map_add],
   fun h ↦ (h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr
      fun t ↦ by simp [Function.comp_apply, ← C.φ.map_add]⟩

/-- The complement `complSinkBasin` of the sink basin is invariant under `φ`. -/
theorem isInvariant_complSinkBasin : IsInvariant C.φ C.complSinkBasin :=
  fun s z hz h ↦ hz ((C.tendsto_flow_shift_iff s z C.p_s).mp h)

/-- The complement `complSinkBasin` of the sink basin is closed in `M`. -/
theorem isClosed_complSinkBasin : IsClosed C.complSinkBasin := by
  rw [complSinkBasin, ← isOpen_compl_iff]
  have hset : ({z : M | ¬ Tendsto (fun t : ℝ ↦ C.φ t z) atTop (𝓝 C.p_s)})ᶜ =
      {z : M | Tendsto (fun t : ℝ ↦ C.φ t z) atTop (𝓝 C.p_s)} := by ext z; simp
  rw [hset, isOpen_iff_mem_nhds]; intro z hz
  rcases C.sink_attracting with ⟨U, hU, hattr⟩
  rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀_open, hpU₀⟩
  rcases (hz.eventually (hU₀_open.mem_nhds hpU₀)).exists with ⟨T, hT⟩
  filter_upwards [(C.φ.continuous_toFun T).continuousAt.preimage_mem_nhds
    (hU₀_open.mem_nhds hT)] with w hw
  exact (C.tendsto_flow_shift_iff T w C.p_s).mp (hattr _ (hU₀U hw))

private lemma iterate_c_notMem_circleIcc (n : ℕ) :
    C.F.toCircle^[n] (C.γ : UnitAddCircle) ∉ Dynamics.circleIcc C.a C.b := by
  rintro ⟨x, hx, heq⟩
  have hper : Function.IsPeriodicPt C.F.toCircle (n + 1) (C.γ : UnitAddCircle) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', ← heq,
      CircleDeg1Lift.toCircle_coe, C.lift_eq_on_Icc x hx]
  have hmem : (C.γ : UnitAddCircle) ∈ periodicPts C.F.toCircle := ⟨n + 1, Nat.succ_pos n, hper⟩
  rw [C.periodicPts_toCircle_eq_empty] at hmem; exact hmem
private lemma not_tendsto_sink_of_forall_notMem_Icc {θ : UnitAddCircle}
    (hout : ∀ k : ℕ, C.F.toCircle^[k] θ ∉ Dynamics.circleIcc C.a C.b) :
    C.sec θ ∈ C.complSinkBasin := by
  intro htend
  have hK : IsClosed (range C.sec) := (isCompact_range C.isEmbedding_section.continuous).isClosed
  rcases Filter.eventually_atTop.mp
      (htend.eventually (hK.isOpen_compl.mem_nhds C.sink_notMem_section)) with ⟨R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 R / C.sectionSep)
  have hstep := C.returnTimeSum_step (θ := θ) (k := n) fun j _ ↦ hout j
  have hR_le : R ≤ C.returnTimeSum θ n := by
    linarith [le_max_right (0 : ℝ) R, (div_lt_iff₀ C.sectionSep_pos).mp hn, hstep.1]
  exact hR _ hR_le (hstep.2 ▸ mem_range_self _)
private lemma c_mem_complSinkBasin : C.sec (C.γ : UnitAddCircle) ∈ C.complSinkBasin :=
  C.not_tendsto_sink_of_forall_notMem_Icc C.iterate_c_notMem_circleIcc
private lemma mem_complSinkBasin_section_iff (θ : UnitAddCircle) :
    C.sec θ ∈ C.complSinkBasin ↔ ∀ k : ℕ, C.F.toCircle^[k] θ ∉ Dynamics.circleIoo C.a C.b := by
  refine ⟨fun hθ k hk ↦ ?_, fun hno ↦ ?_⟩
  · classical
    let hex : ∃ i : ℕ, C.F.toCircle^[i] θ ∈ Dynamics.circleIoo C.a C.b := ⟨k, hk⟩
    let i₀ := Nat.find hex
    have hi₀ : C.F.toCircle^[i₀] θ ∈ Dynamics.circleIoo C.a C.b := Nat.find_spec hex
    have hout : ∀ j < i₀, C.F.toCircle^[j] θ ∉ Dynamics.circleIcc C.a C.b := fun j hj hj_mem ↦ by
      have htail : ∀ x ∈ Icc C.a C.b, C.F.toCircle^[j] θ = (x : UnitAddCircle) → False := by
        intro x hx heq
        have hstep : C.F.toCircle^[j + 1] θ = (C.γ : UnitAddCircle) := by
          rw [Function.iterate_succ_apply', heq, CircleDeg1Lift.toCircle_coe,
            C.lift_eq_on_Icc x hx]
        have hsplit : i₀ = (i₀ - (j + 1)) + (j + 1) := by omega
        have hi_eq : C.F.toCircle^[i₀] θ = C.F.toCircle^[i₀ - (j + 1)] (C.γ : UnitAddCircle) := by
          conv_lhs => rw [hsplit]
          rw [Function.iterate_add_apply, hstep]
        exact C.iterate_c_notMem_circleIcc _ (hi_eq ▸ Dynamics.circleIoo_subset_circleIcc _ _ hi₀)
      rcases (C.mem_circleIcc_iff_or_endpoints _).mp hj_mem with hIoo | heq | heq
      · exact Nat.find_min hex hj hIoo
      · exact htail C.a ⟨le_rfl, C.a_lt_b.le⟩ heq
      · exact htail C.b ⟨C.a_lt_b.le, le_rfl⟩ heq
    have hS := (C.returnTimeSum_step (θ := θ) (k := i₀) hout).2
    exact hθ ((C.tendsto_flow_shift_iff _ (C.sec θ) C.p_s).mp (hS ▸ C.tendsto_sink_on_Ioo _ hi₀))
  · by_cases hex : ∃ k : ℕ, C.F.toCircle^[k] θ ∈ Dynamics.circleIcc C.a C.b
    · intro htend; classical
      let k₀ := Nat.find hex
      have hS := (C.returnTimeSum_step (θ := θ) (k := k₀) fun r hr ↦ Nat.find_min hex hr).2
      have htend' : Tendsto (fun t : ℝ ↦ C.φ t (C.sec (C.F.toCircle^[k₀] θ))) atTop (𝓝 C.p_s) :=
        hS ▸ (C.tendsto_flow_shift_iff _ (C.sec θ) C.p_s).mpr htend
      rcases (C.mem_circleIcc_iff_or_endpoints _).mp (Nat.find_spec hex) with hIoo | heq | heq
      · exact hno k₀ hIoo
      · rw [heq] at htend'; exact C.σ_ne_sink (tendsto_nhds_unique C.tendsto_σ_at_a htend')
      · rw [heq] at htend'; exact C.σ_ne_sink (tendsto_nhds_unique C.tendsto_σ_at_b htend')
    · push Not at hex; exact C.not_tendsto_sink_of_forall_notMem_Icc hex
private lemma lift_expanding_step {u v : ℝ} (huv : u ≤ v)
    (hu : (u : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b)
    (hv : (v : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b)
    (hdisj : ∀ m : ℤ, ¬ (Ioo (C.a + (m : ℝ)) (C.b + (m : ℝ)) ⊆ Ioo u v)) :
    C.lam * (v - u) ≤ C.F v - C.F u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · let m : ℤ := ⌊u - C.b⌋
    have hbm : C.b + (m : ℝ) ≤ u := by linarith [Int.floor_le (u - C.b)]
    have hum1 : u < C.b + (m : ℝ) + 1 := by linarith [Int.lt_floor_add_one (u - C.b)]
    have hua1 : u ≤ C.a + (m : ℝ) + 1 := by
      by_contra hgt; replace hgt := lt_of_not_ge hgt
      exact hu ⟨u - (m + 1 : ℤ), ⟨by push_cast; linarith, by push_cast; linarith⟩,
        UnitAddCircle.coe_sub_int u (m + 1)⟩
    have hva1 : v ≤ C.a + (m : ℝ) + 1 := by
      by_contra hgt; replace hgt := lt_of_not_ge hgt
      have hbv : C.b + (m : ℝ) + 1 ≤ v := by
        by_contra hltb; replace hltb := lt_of_not_ge hltb
        exact hv ⟨v - (m + 1 : ℤ), ⟨by push_cast; linarith, by push_cast; linarith⟩,
          UnitAddCircle.coe_sub_int v (m + 1)⟩
      exact hdisj (m + 1) fun w hw ↦
        ⟨by push_cast at hw; linarith [hw.1], by push_cast at hw; linarith [hw.2]⟩
    have hexp := C.expanding_outside_Icc (u - m) (v - m) (by linarith) (by linarith) (by linarith)
    linarith [C.F.map_sub_int u m, C.F.map_sub_int v m]
private def omegaSet : Set UnitAddCircle :=
  ⋂ N : ℕ, closure {θ : UnitAddCircle | ∃ n ≥ N, C.F.toCircle^[n] (C.γ : UnitAddCircle) = θ}
private lemma isClosed_omegaSet : IsClosed C.omegaSet := isClosed_iInter fun _ ↦ isClosed_closure
private lemma nonempty_omegaSet : C.omegaSet.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun _ ↦ closure_mono fun _ ⟨n, hn, h⟩ ↦ ⟨n, Nat.le_of_succ_le hn, h⟩)
    (fun N ↦ ⟨C.F.toCircle^[N] (C.γ : UnitAddCircle), subset_closure ⟨N, le_rfl, rfl⟩⟩)
    isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
private lemma coe_real_add_int (x : ℝ) (m : ℤ) :
    (((x + (m : ℝ)) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := UnitAddCircle.coe_add_int x m
private lemma coe_real_sub_int (x : ℝ) (m : ℤ) :
    (((x - (m : ℝ)) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := UnitAddCircle.coe_sub_int x m
private lemma omegaSet_image_eq : C.F.toCircle '' C.omegaSet = C.omegaSet := by
  let g := C.F.toCircle
  have hg : Continuous g := C.F.continuous_toCircle C.continuous_lift
  let S : ℕ → Set UnitAddCircle :=
    fun N ↦ {θ : UnitAddCircle | ∃ n ≥ N, g^[n] (C.γ : UnitAddCircle) = θ}
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨θ, hθ, rfl⟩; rw [omegaSet, mem_iInter] at hθ ⊢; intro N
    have hsub1 : g '' closure (S N) ⊆ closure (S (N + 1)) :=
      (image_closure_subset_closure_image hg).trans <| closure_mono <| by
        rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n + 1, Nat.succ_le_succ hn, Function.iterate_succ_apply' g n _⟩
    have hsub2 : closure (S (N + 1)) ⊆ closure (S N) :=
      closure_mono fun _ ⟨n, hn, h⟩ ↦ ⟨n, Nat.le_of_succ_le hn, h⟩
    exact hsub2 (hsub1 ⟨θ, hθ N, rfl⟩)
  · intro w hw; rw [omegaSet, mem_iInter] at hw
    let A : ℕ → Set UnitAddCircle := fun N ↦ closure (S N) ∩ g ⁻¹' {w}
    have hAne : ∀ N : ℕ, (A N).Nonempty := fun N ↦ by
      have hsub : S (N + 1) ⊆ g '' closure (S N) := by
        rintro _ ⟨n, hn, rfl⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        exact ⟨g^[m] (C.γ : UnitAddCircle), subset_closure ⟨m, by omega, rfl⟩,
          (Function.iterate_succ_apply' g m _).symm⟩
      rcases Set.mem_image _ _ _ |>.mp
        (closure_minimal hsub (isClosed_closure.isCompact.image hg).isClosed (hw (N + 1)))
        with ⟨z, hz, hgz⟩
      exact ⟨z, hz, hgz⟩
    have hAcl : ∀ N : ℕ, IsClosed (A N) :=
      fun _ ↦ isClosed_closure.inter (isClosed_singleton.preimage hg)
    have hAanti : ∀ N : ℕ, A (N + 1) ⊆ A N := fun _ ↦
      inter_subset_inter_left _ (closure_mono fun _ ⟨n, hn, h⟩ ↦ ⟨n, Nat.le_of_succ_le hn, h⟩)
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
      hAanti hAne (hAcl 0).isCompact hAcl with ⟨z, hz⟩
    rw [mem_iInter] at hz; exact ⟨z, mem_iInter.mpr fun N ↦ (hz N).1, (hz 0).2⟩
private lemma omegaSet_subset_sectionBasin :
    C.omegaSet ⊆ {θ : UnitAddCircle | C.sec θ ∈ C.complSinkBasin} := by
  refine (iInter_subset _ 0).trans (closure_minimal ?_
    (C.isClosed_complSinkBasin.preimage C.isEmbedding_section.continuous))
  rintro _ ⟨n, -, rfl⟩; change C.sec _ ∈ C.complSinkBasin
  rw [C.mem_complSinkBasin_section_iff]
  exact fun k hk ↦ C.iterate_c_notMem_circleIcc (k + n)
    (Function.iterate_add_apply C.F.toCircle k n _ ▸ Dynamics.circleIoo_subset_circleIcc _ _ hk)

private lemma omegaLift_image_eq :
    C.F '' (((↑) : ℝ → UnitAddCircle) ⁻¹' C.omegaSet) =
      ((↑) : ℝ → UnitAddCircle) ⁻¹' C.omegaSet := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; change (C.F x : UnitAddCircle) ∈ C.omegaSet
    rw [← CircleDeg1Lift.toCircle_coe, ← C.omegaSet_image_eq]
    exact ⟨(x : UnitAddCircle), hx, rfl⟩
  · intro y hy
    rcases (C.omegaSet_image_eq.symm ▸ hy : (y : UnitAddCircle) ∈ C.F.toCircle '' C.omegaSet)
      with ⟨θ, hθ, hθy⟩
    induction θ using QuotientAddGroup.induction_on with | H z₀ =>
    rw [CircleDeg1Lift.toCircle_coe] at hθy
    rcases (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y (C.F z₀)).mp hθy.symm with ⟨k, hk⟩
    exact ⟨z₀ + (k : ℝ), mem_preimage.mpr ((coe_real_add_int z₀ k).symm ▸ hθ),
      by rw [C.F.map_add_int]; linarith⟩
private lemma omegaLift_gap_iterate {u v : ℝ}
    (hu : (u : UnitAddCircle) ∈ C.omegaSet) (hv : (v : UnitAddCircle) ∈ C.omegaSet)
    (hgap : ∀ w ∈ Ioo u v, (w : UnitAddCircle) ∉ C.omegaSet) (n : ℕ) :
    ((C.F^[n] u : ℝ) : UnitAddCircle) ∈ C.omegaSet ∧
      ((C.F^[n] v : ℝ) : UnitAddCircle) ∈ C.omegaSet ∧
      (∀ w ∈ Ioo (C.F^[n] u) (C.F^[n] v), (w : UnitAddCircle) ∉ C.omegaSet) ∧
      C.F^[n] v - C.F^[n] u ≤ 1 := by
  have himg := C.omegaLift_image_eq
  have hmain : ((C.F^[n] u : ℝ) : UnitAddCircle) ∈ C.omegaSet ∧
      ((C.F^[n] v : ℝ) : UnitAddCircle) ∈ C.omegaSet ∧
      ∀ w ∈ Ioo (C.F^[n] u) (C.F^[n] v), (w : UnitAddCircle) ∉ C.omegaSet := by
    induction n with
    | zero => exact ⟨hu, hv, hgap⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have hu' : C.F (C.F^[n] u) ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' C.omegaSet := by
        rw [← himg]; exact ⟨_, ih.1, rfl⟩
      have hv' : C.F (C.F^[n] v) ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' C.omegaSet := by
        rw [← himg]; exact ⟨_, ih.2.1, rfl⟩
      refine ⟨hu', hv', fun w hw hwΩ ↦ ?_⟩
      have hw' : w ∈ C.F '' (((↑) : ℝ → UnitAddCircle) ⁻¹' C.omegaSet) := by rw [himg]; exact hwΩ
      rcases hw' with ⟨z, hzΩ, rfl⟩
      exact ih.2.2 z ⟨lt_of_not_ge fun h ↦ not_le_of_gt hw.1 (C.F.mono h),
        lt_of_not_ge fun h ↦ not_le_of_gt hw.2 (C.F.mono h)⟩ hzΩ
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  by_contra hgt; replace hgt := lt_of_not_ge hgt
  have hu1 : (((C.F^[n] u + ((1 : ℤ) : ℝ)) : ℝ) : UnitAddCircle) ∈ C.omegaSet :=
    (coe_real_add_int (C.F^[n] u) 1).symm ▸ hmain.1
  exact hmain.2.2 (C.F^[n] u + 1) ⟨by linarith, by linarith⟩ (by simpa using hu1)
private lemma eq_of_sub_gap {u v p q : ℝ}
    (hu : (u : UnitAddCircle) ∈ C.omegaSet) (hv : (v : UnitAddCircle) ∈ C.omegaSet)
    (hgap : ∀ w ∈ Ioo u v, (w : UnitAddCircle) ∉ C.omegaSet)
    (hup : u ≤ p) (hpq : p ≤ q) (hqv : q ≤ v)
    (hp_out : ∀ n : ℕ, ((C.F^[n] p : ℝ) : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b)
    (hq_out : ∀ n : ℕ, ((C.F^[n] q : ℝ) : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b)
    (hno_flat : ∀ n : ℕ, ∀ m : ℤ,
      ¬ (Ioo (C.a + (m : ℝ)) (C.b + (m : ℝ)) ⊆ Ioo (C.F^[n] p) (C.F^[n] q))) : p = q := by
  refine le_antisymm hpq ?_; by_contra hlt; replace hlt := lt_of_not_ge hlt
  have hgrow : ∀ n : ℕ, C.lam ^ n * (q - p) ≤ C.F^[n] q - C.F^[n] p := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith [C.one_lt_lam])).trans
        (C.lift_expanding_step (C.F.monotone.iterate n hpq) (hp_out n) (hq_out n) (hno_flat n))
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt C.one_lt_lam).eventually_gt_atTop (1 / (q - p)))
  have h1 : 1 < C.lam ^ n * (q - p) := (div_lt_iff₀ (by linarith)).mp (hn n le_rfl)
  linarith [hgrow n, (C.omegaLift_gap_iterate hu hv hgap n).2.2.2,
    C.F.monotone.iterate n hup, C.F.monotone.iterate n hqv]
private lemma omegaLift_not_Ioo {x : ℝ} (hx : (x : UnitAddCircle) ∈ C.omegaSet) :
    (x : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b :=
  (C.mem_complSinkBasin_section_iff _).mp (C.omegaSet_subset_sectionBasin hx) 0
private lemma flat_bounds_of_mid_mem {r s : ℝ} {m : ℤ}
    (hr : (r : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b)
    (hs : (s : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b)
    (hm1 : r < (C.a + C.b) / 2 + (m : ℝ)) (hm2 : (C.a + C.b) / 2 + (m : ℝ) < s) :
    r ≤ C.a + (m : ℝ) ∧ C.b + (m : ℝ) ≤ s :=
  ⟨by by_contra hg; exact hr ⟨r - m, ⟨by linarith, by linarith [C.a_lt_b]⟩, coe_real_sub_int r m⟩,
   by by_contra hl; exact hs ⟨s - m, ⟨by linarith [C.a_lt_b], by linarith⟩, coe_real_sub_int s m⟩⟩
private lemma exists_enclosing_omega_bounds (p q : ℝ) :
    ∃ u v : ℝ, (u : UnitAddCircle) ∈ C.omegaSet ∧ (v : UnitAddCircle) ∈ C.omegaSet ∧
      u ≤ p ∧ q ≤ v ∧
      (∀ w, u < w → w ≤ p → (w : UnitAddCircle) ∉ C.omegaSet) ∧
      (∀ w, q ≤ w → w < v → (w : UnitAddCircle) ∉ C.omegaSet) := by
  let Ω := ((↑) : ℝ → UnitAddCircle) ⁻¹' C.omegaSet
  have hcl : IsClosed Ω :=
    C.isClosed_omegaSet.preimage UnitAddCircle.uniformContinuous_coe.continuous
  rcases C.nonempty_omegaSet with ⟨θ₀, hθ₀⟩
  induction θ₀ using QuotientAddGroup.induction_on with | H z₀ =>
  have hper : ∀ k : ℤ, z₀ + (k : ℝ) ∈ Ω :=
    fun k ↦ mem_preimage.mpr ((coe_real_add_int z₀ k).symm ▸ hθ₀)
  have hu := (hcl.inter isClosed_Iic).csSup_mem
    ⟨z₀ + (⌊p - z₀⌋ : ℝ), hper _, mem_Iic.mpr (by linarith [Int.floor_le (p - z₀)])⟩
    ⟨p, fun _ h ↦ h.2⟩
  have hv := (hcl.inter isClosed_Ici).csInf_mem
    ⟨z₀ + (⌈q - z₀⌉ : ℝ), hper _, mem_Ici.mpr (by linarith [Int.le_ceil (q - z₀)])⟩
    ⟨q, fun _ h ↦ h.2⟩
  exact ⟨_, _, hu.1, hv.1, hu.2, hv.2,
    fun w hwu hwp hwΩ ↦ not_le_of_gt hwu (le_csSup ⟨p, fun _ h ↦ h.2⟩ ⟨hwΩ, hwp⟩),
    fun w hqw hwv hwΩ ↦ not_le_of_gt hwv (csInf_le ⟨q, fun _ h ↦ h.2⟩ ⟨hwΩ, hqw⟩)⟩
private lemma endpoints_mem_omegaSet :
    (C.a : UnitAddCircle) ∈ C.omegaSet ∧ (C.b : UnitAddCircle) ∈ C.omegaSet := by
  rcases C.exists_enclosing_omega_bounds C.a C.b with ⟨u₀, v₀, hu₀, hv₀, hua_le, hbv_le, hgL, hgR⟩
  have hgap₀ : ∀ w ∈ Ioo u₀ v₀, (w : UnitAddCircle) ∉ C.omegaSet := fun w hw hwΩ ↦ by
    rcases le_or_gt w C.a with hwa | haw
    · exact hgL w hw.1 hwa hwΩ
    · rcases le_or_gt C.b w with hbw | hwb
      · exact hgR w hbw hw.2 hwΩ
      · exact C.omegaLift_not_Ioo hwΩ ⟨w, ⟨haw, hwb⟩, rfl⟩
  have hp_out : ∀ p : ℝ, (p = C.a ∨ p = C.b) → ∀ n : ℕ,
      ((C.F^[n] p : ℝ) : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b := fun p hp n ↦ by
    cases n with
    | zero =>
      rcases hp with rfl | rfl
      · exact (C.mem_complSinkBasin_section_iff _).mp
          (fun h ↦ C.σ_ne_sink (tendsto_nhds_unique C.tendsto_σ_at_a h)) 0
      · exact (C.mem_complSinkBasin_section_iff _).mp
          (fun h ↦ C.σ_ne_sink (tendsto_nhds_unique C.tendsto_σ_at_b h)) 0
    | succ n =>
      have hp_mem : p ∈ Icc C.a C.b := by
        rcases hp with rfl | rfl <;> exact ⟨by linarith [C.a_lt_b], by linarith [C.a_lt_b]⟩
      rw [Function.iterate_succ_apply, C.lift_eq_on_Icc p hp_mem,
        ← CircleDeg1Lift.toCircle_iterate_coe]
      exact fun h ↦ C.iterate_c_notMem_circleIcc n (Dynamics.circleIoo_subset_circleIcc _ _ h)
  have hgap_no_flat : ∀ n : ℕ, ∀ m : ℤ, 1 ≤ n ∨ m ≠ 0 →
      ¬ (Ioo (C.a + (m : ℝ)) (C.b + (m : ℝ)) ⊆ Ioo (C.F^[n] u₀) (C.F^[n] v₀)) := by
    intro n m hnm hsub
    have hgi := C.omegaLift_gap_iterate hu₀ hv₀ hgap₀ n
    let mid : ℝ := (C.a + C.b) / 2 + m
    have hmid : mid ∈ Ioo (C.F^[n] u₀) (C.F^[n] v₀) :=
      hsub ⟨by dsimp [mid]; linarith [C.a_lt_b], by dsimp [mid]; linarith [C.a_lt_b]⟩
    rcases C.flat_bounds_of_mid_mem (C.omegaLift_not_Ioo hgi.1)
      (C.omegaLift_not_Ioo hgi.2.1) hmid.1 hmid.2 with ⟨hu_le, hv_ge⟩
    cases n with
    | zero =>
      simp only [Function.iterate_zero_apply] at hu_le hv_ge hgi
      refine hnm.resolve_left (by omega) (by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith [hgi.2.2.2, hbv_le, C.a_lt_b]
        · have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith [hgi.2.2.2, hua_le, C.a_lt_b])
    | succ k =>
      have hum : (((u₀ + (m : ℝ)) : ℝ) : UnitAddCircle) ∈ C.omegaSet :=
        (coe_real_add_int u₀ m).symm ▸ hu₀
      have heq_u : C.F^[k + 1] u₀ = u₀ + (m : ℝ) := by
        rcases lt_trichotomy (C.F^[k + 1] u₀) (u₀ + (m : ℝ)) with hlt | heq | hgt
        · exact False.elim (hgi.2.2.1 (u₀ + m) ⟨hlt, by linarith [hua_le, C.a_lt_b]⟩ hum)
        · exact heq
        · have hw : (((C.F^[k + 1] u₀ - (m : ℝ)) : ℝ) : UnitAddCircle) ∈ C.omegaSet :=
            (coe_real_sub_int (C.F^[k + 1] u₀) m).symm ▸ hgi.1
          exact False.elim (hgap₀ (C.F^[k + 1] u₀ - m)
            ⟨by linarith, by linarith [hgi.2.2.2, hbv_le, C.a_lt_b]⟩ hw)
      have hpow : (C.F ^ (k + 1)) u₀ = u₀ + (m : ℝ) := by rwa [CircleDeg1Lift.coe_pow]
      have hτ := C.F.translationNumber_of_map_pow_eq_add_int hpow (Nat.succ_pos k)
      exact C.irrational_translationNumber ⟨(m : ℚ) / ((k + 1 : ℕ) : ℚ), by
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]; exact hτ.symm⟩
  have hua : u₀ = C.a := C.eq_of_sub_gap hu₀ hv₀ hgap₀ le_rfl hua_le (C.a_lt_b.le.trans hbv_le)
    (fun n ↦ C.omegaLift_not_Ioo (C.omegaLift_gap_iterate hu₀ hv₀ hgap₀ n).1)
    (hp_out C.a (Or.inl rfl)) fun n m hs ↦ by
      cases n with
      | zero =>
        have hmne : m ≠ 0 := fun hm0 ↦ by
          have hm : (C.a + C.b) / 2 + m ∈ Ioo u₀ C.a :=
            hs ⟨by linarith [C.a_lt_b], by linarith [C.a_lt_b]⟩
          simp only [hm0, Int.cast_zero, add_zero] at hm; linarith [C.a_lt_b, hm.2]
        exact hgap_no_flat 0 m (Or.inr hmne) fun w hw ↦
          ⟨(hs hw).1, (hs hw).2.trans (C.a_lt_b.trans_le hbv_le)⟩
      | succ k =>
        exact hgap_no_flat (k + 1) m (Or.inl (Nat.succ_pos k)) fun w hw ↦
          ⟨(hs hw).1, (hs hw).2.trans_le
            (C.F.monotone.iterate (k + 1) (C.a_lt_b.le.trans hbv_le))⟩
  have hvb : C.b = v₀ := C.eq_of_sub_gap hu₀ hv₀ hgap₀ (hua_le.trans C.a_lt_b.le) hbv_le le_rfl
    (hp_out C.b (Or.inr rfl))
    (fun n ↦ C.omegaLift_not_Ioo (C.omegaLift_gap_iterate hu₀ hv₀ hgap₀ n).2.1) fun n m hs ↦ by
      cases n with
      | zero =>
        have hmne : m ≠ 0 := fun hm0 ↦ by
          have hm : (C.a + C.b) / 2 + m ∈ Ioo C.b v₀ :=
            hs ⟨by linarith [C.a_lt_b], by linarith [C.a_lt_b]⟩
          simp only [hm0, Int.cast_zero, add_zero] at hm; linarith [C.a_lt_b, hm.1]
        exact hgap_no_flat 0 m (Or.inr hmne) fun w hw ↦
          ⟨(hua_le.trans_lt C.a_lt_b).trans (hs hw).1, (hs hw).2⟩
      | succ k =>
        exact hgap_no_flat (k + 1) m (Or.inl (Nat.succ_pos k)) fun w hw ↦
          ⟨(C.F.monotone.iterate (k + 1) (hua_le.trans C.a_lt_b.le)).trans_lt (hs hw).1,
            (hs hw).2⟩
  exact ⟨hua ▸ hu₀, hvb.symm ▸ hv₀⟩

private lemma sectionBasin_subset_omegaSet :
    {θ : UnitAddCircle | C.sec θ ∈ C.complSinkBasin} ⊆ C.omegaSet := by
  intro θ₀ hθ₀; by_contra hnot
  induction θ₀ using QuotientAddGroup.induction_on with | H x₀ =>
  rcases C.endpoints_mem_omegaSet with ⟨haΩ, hbΩ⟩
  rcases C.exists_enclosing_omega_bounds x₀ x₀ with ⟨u, v, hu, hv, hux_le, hxv_le, hgL, hgR⟩
  have hux : u < x₀ := lt_of_le_of_ne hux_le fun h ↦ hnot (h ▸ hu)
  have hxv : x₀ < v := lt_of_le_of_ne hxv_le fun h ↦ hnot (h ▸ hv)
  have hgap : ∀ w ∈ Ioo u v, (w : UnitAddCircle) ∉ C.omegaSet := fun w hw hwΩ ↦ by
    rcases le_or_gt w x₀ with hwx | hxw
    · exact hgL w hw.1 hwx hwΩ
    · exact hgR w hxw.le hw.2 hwΩ
  have hx_out : ∀ n : ℕ, ((C.F^[n] x₀ : ℝ) : UnitAddCircle) ∉ Dynamics.circleIoo C.a C.b :=
    fun n ↦ CircleDeg1Lift.toCircle_iterate_coe C.F n x₀ ▸
      (C.mem_complSinkBasin_section_iff _).mp hθ₀ n
  have hstrict : ∀ n : ℕ, C.F^[n] u < C.F^[n] x₀ ∧ C.F^[n] x₀ < C.F^[n] v := fun n ↦ by
    induction n with
    | zero => exact ⟨hux, hxv⟩
    | succ n ih =>
      have hgi := C.omegaLift_gap_iterate hu hv hgap n
      have hno_flat : ∀ m : ℤ,
          ¬ (Ioo (C.a + (m : ℝ)) (C.b + (m : ℝ)) ⊆ Ioo (C.F^[n] u) (C.F^[n] v)) := by
        intro m hsub
        let mid : ℝ := (C.a + C.b) / 2 + m
        have hmid : mid ∈ Ioo (C.F^[n] u) (C.F^[n] v) :=
          hsub ⟨by dsimp [mid]; linarith [C.a_lt_b], by dsimp [mid]; linarith [C.a_lt_b]⟩
        rcases C.flat_bounds_of_mid_mem (C.omegaLift_not_Ioo hgi.1)
          (C.omegaLift_not_Ioo hgi.2.1) hmid.1 hmid.2 with ⟨hu_le, hb_le⟩
        have ham := (coe_real_add_int C.a m).symm ▸ haΩ
        have hbm := (coe_real_add_int C.b m).symm ▸ hbΩ
        have hu_eq : C.F^[n] u = C.a + (m : ℝ) := le_antisymm hu_le
          (by by_contra hl; exact hgi.2.2.1 _ ⟨lt_of_not_ge hl, by linarith [C.a_lt_b]⟩ ham)
        have hv_eq : C.F^[n] v = C.b + (m : ℝ) := le_antisymm
          (by by_contra hg; exact hgi.2.2.1 _ ⟨by linarith [C.a_lt_b], lt_of_not_ge hg⟩ hbm) hb_le
        exact hx_out n ⟨C.F^[n] x₀ - m,
          ⟨by linarith [ih.1, hu_eq], by linarith [ih.2, hv_eq]⟩, coe_real_sub_int _ m⟩
      have h1 := C.lift_expanding_step ih.1.le (C.omegaLift_not_Ioo hgi.1) (hx_out n)
        fun m hs ↦ hno_flat m fun w hw ↦ ⟨(hs hw).1, (hs hw).2.trans ih.2⟩
      have h2 := C.lift_expanding_step ih.2.le (hx_out n) (C.omegaLift_not_Ioo hgi.2.1)
        fun m hs ↦ hno_flat m fun w hw ↦ ⟨ih.1.trans (hs hw).1, (hs hw).2⟩
      simp only [Function.iterate_succ_apply']
      exact ⟨by linarith [mul_pos (zero_lt_one.trans C.one_lt_lam) (sub_pos.mpr ih.1)],
        by linarith [mul_pos (zero_lt_one.trans C.one_lt_lam) (sub_pos.mpr ih.2)]⟩
  have heq : u = x₀ := C.eq_of_sub_gap hu hv hgap le_rfl hux.le hxv.le
    (fun n ↦ C.omegaLift_not_Ioo (C.omegaLift_gap_iterate hu hv hgap n).1) hx_out
    fun n m hs ↦ by
      have hgi := C.omegaLift_gap_iterate hu hv hgap n
      let mid : ℝ := (C.a + C.b) / 2 + m
      have hmid : mid ∈ Ioo (C.F^[n] u) (C.F^[n] x₀) :=
        hs ⟨by dsimp [mid]; linarith [C.a_lt_b], by dsimp [mid]; linarith [C.a_lt_b]⟩
      rcases C.flat_bounds_of_mid_mem (C.omegaLift_not_Ioo hgi.1) (hx_out n) hmid.1 hmid.2
        with ⟨_, hb_le⟩
      exact hgi.2.2.1 (C.b + m) ⟨by dsimp [mid] at hmid; linarith [C.a_lt_b, hmid.1],
        hb_le.trans_lt (hstrict n).2⟩ ((coe_real_add_int C.b m).symm ▸ hbΩ)
  exact hux.ne heq

/-- Every forward tail `{φ s (sec γ) | s ≥ T}` of the unstable separatrix point `sec γ` has
closure equal to `complSinkBasin`. -/
theorem closure_forwardTail_c_eq_complSinkBasin (T : ℝ) :
    closure {z : M | ∃ s ≥ T, C.φ s (C.sec (C.γ : UnitAddCircle)) = z} = C.complSinkBasin := by
  refine Subset.antisymm (closure_minimal
    (fun _ ⟨s, _, h⟩ ↦ h ▸ C.isInvariant_complSinkBasin s C.c_mem_complSinkBasin)
    C.isClosed_complSinkBasin) ?_
  have hsec_sub : ∀ (t₀ : ℝ) (θ₀ : UnitAddCircle), C.sec θ₀ ∈ C.complSinkBasin →
      C.φ t₀ (C.sec θ₀) ∈ closure {z : M | ∃ s ≥ T, C.φ s (C.sec (C.γ : UnitAddCircle)) = z} := by
    intro t₀ θ₀ hθ₀
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (T - t₀) / C.sectionSep)
    have hω := mem_iInter.mp (C.sectionBasin_subset_omegaSet hθ₀) N
    have hcont : Continuous (fun θ : UnitAddCircle ↦ C.φ t₀ (C.sec θ)) :=
      (C.φ.continuous_toFun t₀).comp C.isEmbedding_section.continuous
    refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨θ₀, hω, rfl⟩)
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    have hstep := C.returnTimeSum_step (θ := (C.γ : UnitAddCircle)) (k := n)
      fun j _ ↦ C.iterate_c_notMem_circleIcc j
    refine ⟨t₀ + C.returnTimeSum (C.γ : UnitAddCircle) n, ?_, by rw [C.φ.map_add, hstep.2]⟩
    have h2 : (N : ℝ) * C.sectionSep ≤ (n : ℝ) * C.sectionSep :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) C.sectionSep_pos.le
    linarith [le_max_right (0 : ℝ) (T - t₀), (div_lt_iff₀ C.sectionSep_pos).mp hN, hstep.1]
  intro z hz
  rcases C.orbit_decomp z with rfl | rfl | hsink | ⟨t₀, θ₀, rfl⟩
  · exact isClosed_closure.mem_of_tendsto C.tendsto_σ_at_a (Eventually.of_forall fun t ↦
      hsec_sub t (C.a : UnitAddCircle)
        fun h ↦ C.σ_ne_sink (tendsto_nhds_unique C.tendsto_σ_at_a h))
  · exact False.elim (hz (tendsto_const_nhds.congr fun t ↦ (C.isStationaryPt_sink t).symm))
  · exact False.elim (hz hsink)
  · exact hsec_sub t₀ θ₀ fun h ↦ hz ((C.tendsto_flow_shift_iff t₀ (C.sec θ₀) C.p_s).mpr h)

/-- The forward orbit `{φ s (sec γ) | s ≥ 0}` of `sec γ` is dense in `complSinkBasin`. -/
theorem closure_forwardOrbit_c_eq_complSinkBasin :
    closure {z : M | ∃ s ≥ 0, C.φ s (C.sec (C.γ : UnitAddCircle)) = z} = C.complSinkBasin :=
  C.closure_forwardTail_c_eq_complSinkBasin 0

/-- `complSinkBasin` (`Λ = M \ W^s(p_s)`) is topologically transitive for `φ`. -/
theorem isTopologicallyTransitive_complSinkBasin :
    ∀ U V : Set M, IsOpen U → IsOpen V →
      (U ∩ C.complSinkBasin).Nonempty → (V ∩ C.complSinkBasin).Nonempty →
      ∃ t ≥ 0, ((C.φ t '' (U ∩ C.complSinkBasin)) ∩ (V ∩ C.complSinkBasin)).Nonempty := by
  intro U V hU hV ⟨x, hxU, hxΛ⟩ ⟨y, hyV, hyΛ⟩
  rw [← C.closure_forwardOrbit_c_eq_complSinkBasin, mem_closure_iff] at hxΛ
  rcases hxΛ U hU hxU with ⟨_, hwU, t₁, -, rfl⟩
  rw [← C.closure_forwardTail_c_eq_complSinkBasin t₁, mem_closure_iff] at hyΛ
  rcases hyΛ V hV hyV with ⟨_, hwV, t₂, ht₂, rfl⟩
  exact ⟨t₂ - t₁, by linarith, C.φ t₂ (C.sec (C.γ : UnitAddCircle)),
    ⟨C.φ t₁ (C.sec (C.γ : UnitAddCircle)),
      ⟨hwU, C.isInvariant_complSinkBasin t₁ C.c_mem_complSinkBasin⟩,
      by rw [← C.φ.map_add, sub_add_cancel]⟩,
    ⟨hwV, C.isInvariant_complSinkBasin t₂ C.c_mem_complSinkBasin⟩⟩

end CherryFlowSystem

/-! ### Concrete Bebutov-shift realization of an inhabited `CherryFlowSystem` -/

private def cherryBase (x : ℝ) : ℝ := (⌊x⌋ : ℝ) + max 0 (2 * Int.fract x - 1)
private lemma monotone_floor_add_fract {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (h0 : ∀ u ≥ 0, 0 ≤ ψ u) (h1 : ∀ u < 1, ψ u ≤ 1) :
    Monotone (fun z : ℝ ↦ (⌊z⌋ : ℝ) + ψ (Int.fract z)) := fun x y hxy ↦ by
  dsimp only
  rcases eq_or_lt_of_le (Int.floor_mono hxy) with heq | hlt
  · have hf : Int.fract x ≤ Int.fract y := by simp only [Int.fract, heq]; linarith
    rw [heq]; exact add_le_add_right (hmono hf) _
  · have hle1 : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [h1 _ (Int.fract_lt_one x), h0 _ (Int.fract_nonneg y)]
private lemma cherryBase_mono : Monotone cherryBase :=
  monotone_floor_add_fract (ψ := fun u ↦ max 0 (2 * u - 1))
    (fun _ _ h ↦ max_le_max le_rfl (by linarith))
    (fun _ _ ↦ le_max_left _ _) (fun _ h ↦ max_le zero_le_one (by linarith))
private lemma continuous_cherryBase : Continuous cherryBase := by
  have h2 : Monotone (fun z : ℝ ↦ 2 * z - cherryBase z) := by
    have heq : (fun z : ℝ ↦ 2 * z - cherryBase z) =
        fun z : ℝ ↦ (⌊z⌋ : ℝ) + min (2 * Int.fract z) 1 := by
      ext z; simp only [cherryBase, Int.fract]
      rcases le_total (2 * (z - (⌊z⌋ : ℝ))) 1 with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]; ring
      · rw [max_eq_right (by linarith), min_eq_right h]; ring
    rw [heq]
    exact monotone_floor_add_fract (ψ := fun u ↦ min (2 * u) 1)
      (fun _ _ h ↦ min_le_min (by linarith) le_rfl)
      (fun _ h ↦ le_min (by linarith) zero_le_one) (fun _ _ ↦ min_le_right _ _)
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).continuous
  simp only [NNReal.coe_ofNat, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (cherryBase x), abs_of_nonneg (sub_nonneg.mpr (cherryBase_mono hxy)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith [h2 hxy]
  · rw [abs_of_nonneg (sub_nonneg.mpr (cherryBase_mono hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith [h2 hyx]
private lemma cherryBase_add_int (x : ℝ) (k : ℤ) : cherryBase (x + k) = cherryBase x + k := by
  have hf : Int.fract (x + k) = Int.fract x := by
    unfold Int.fract; rw [Int.floor_add_intCast]; push_cast; ring
  simp only [cherryBase, Int.floor_add_intCast, hf, Int.cast_add]; ring
private lemma cherryBase_eq_zero {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) : cherryBase x = 0 := by
  have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1, by linarith [hx.2]⟩
  simp [cherryBase, Int.fract, hfl, max_eq_left (by linarith [hx.2] : 2 * x - 1 ≤ 0)]
private lemma cherryBase_eq_two_mul_sub_one {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    cherryBase x = 2 * x - 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have h1 := cherryBase_add_int 0 1; push_cast at h1
    rw [zero_add, cherryBase_eq_zero ⟨le_rfl, by norm_num⟩] at h1; linarith
  · have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hx.1], hlt⟩
    simp [cherryBase, Int.fract, hfl, max_eq_right (by linarith [hx.1] : 0 ≤ 2 * x - 1)]
private def cherryLift (β : ℝ) : CircleDeg1Lift where
  toFun x := β + cherryBase x
  monotone' _ _ h := add_le_add_right (cherryBase_mono h) β
  map_add_one' x := by simpa [add_assoc] using congr_arg (β + ·) (cherryBase_add_int x 1)
private lemma continuous_translationNumber_cherryLift :
    Continuous (fun β : ℝ ↦ (cherryLift β).translationNumber) := by
  have hpow_cont : ∀ n : ℕ, Continuous (fun β : ℝ ↦ ((cherryLift β ^ n) 0)) := fun n ↦ by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      have heq : (fun β : ℝ ↦ ((cherryLift β ^ (n + 1)) 0)) =
          fun β : ℝ ↦ β + cherryBase ((cherryLift β ^ n) 0) := by
        ext β; rw [pow_succ', CircleDeg1Lift.mul_apply]; rfl
      rw [heq]; exact continuous_id.add (continuous_cherryBase.comp ih)
  rw [Metric.continuous_iff]; intro β₀ ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  have hgn : Continuous (fun β : ℝ ↦ ((cherryLift β ^ (n + 1)) 0) / ((n : ℝ) + 1)) :=
    (hpow_cont (n + 1)).div_const _
  rcases Metric.continuousAt_iff.mp hgn.continuousAt (ε / 3) (by positivity) with ⟨δ, hδ, hclose⟩
  refine ⟨δ, hδ, fun β hβ ↦ ?_⟩
  have hbnd : ∀ b : ℝ,
      |((cherryLift b ^ (n + 1)) 0) / ((n : ℝ) + 1) - (cherryLift b).translationNumber| ≤
        1 / ((n : ℝ) + 1) := fun b ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
    simpa [Real.dist_eq, Nat.cast_add, Nat.cast_one] using
      (cherryLift b).dist_pow_map_zero_mul_translationNumber_le (n + 1)
  have hgn_dist := hclose hβ; rw [Real.dist_eq] at hgn_dist ⊢
  let qβ := ((cherryLift β ^ (n + 1)) 0) / ((n : ℝ) + 1)
  let qβ₀ := ((cherryLift β₀ ^ (n + 1)) 0) / ((n : ℝ) + 1)
  linarith [abs_sub_le (cherryLift β).translationNumber qβ (cherryLift β₀).translationNumber,
    abs_sub_le qβ qβ₀ (cherryLift β₀).translationNumber,
    abs_sub_comm qβ (cherryLift β).translationNumber, hbnd β, hbnd β₀]
private lemma exists_cherryBetaStar :
    ∃ β : ℝ, Irrational (cherryLift β).translationNumber := by
  have hτ0 : (cherryLift (1 / 2)).translationNumber = 0 := by
    have h0 : (cherryLift (1 / 2)) (1 / 2) = 1 / 2 + (0 : ℤ) := by
      change (1 / 2 : ℝ) + cherryBase (1 / 2) = _
      rw [cherryBase_eq_zero ⟨by norm_num, le_rfl⟩]; simp
    simpa using (cherryLift (1 / 2)).translationNumber_of_eq_add_int h0
  have hτ1 : (cherryLift 1).translationNumber = 1 := by
    have h1 : (cherryLift 1) 0 = 0 + (1 : ℤ) := by
      change (1 : ℝ) + cherryBase 0 = _
      rw [cherryBase_eq_zero ⟨le_rfl, by norm_num⟩]; simp
    simpa using (cherryLift 1).translationNumber_of_eq_add_int h1
  have hmem : Real.sqrt 2 - 1 ∈ Icc ((cherryLift (1 / 2)).translationNumber)
      ((cherryLift 1).translationNumber) := by
    rw [hτ0, hτ1]
    have hle1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    have hle2 : Real.sqrt 2 ≤ 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact h4 ▸ Real.sqrt_le_sqrt (by norm_num)
    exact ⟨by linarith, by linarith⟩
  rcases intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    continuous_translationNumber_cherryLift.continuousOn hmem with ⟨β, -, hβ⟩
  dsimp only at hβ; refine ⟨β, ?_⟩; rw [hβ]
  simpa [sub_eq_add_neg] using irrational_sqrt_two.add_intCast (-1)
private def cherryBetaStar : ℝ := exists_cherryBetaStar.choose
private def cherryModelLift : CircleDeg1Lift := cherryLift cherryBetaStar
private def cherryMap : UnitAddCircle → UnitAddCircle := cherryModelLift.toCircle
private def cherryC : UnitAddCircle := (cherryBetaStar : UnitAddCircle)
private def circleEmbedℂ (θ : UnitAddCircle) : ℂ := (AddCircle.homeomorphCircle one_ne_zero θ : ℂ)
private lemma continuous_circleEmbedℂ : Continuous circleEmbedℂ :=
  continuous_subtype_val.comp (AddCircle.homeomorphCircle one_ne_zero).continuous
private lemma injective_circleEmbedℂ : Injective circleEmbedℂ :=
  Subtype.val_injective.comp (AddCircle.homeomorphCircle one_ne_zero).injective
private lemma continuous_cherryMap : Continuous cherryMap :=
  cherryModelLift.continuous_toCircle (continuous_const.add continuous_cherryBase)
private def cherryInvLift (θ : UnitAddCircle) : ℝ :=
  ((AddCircle.equivIco (1 : ℝ) cherryBetaStar θ : ℝ) - cherryBetaStar + 1) / 2
private def cherryInv (θ : UnitAddCircle) : UnitAddCircle := (cherryInvLift θ : UnitAddCircle)
private lemma cherryInv_props {θ : UnitAddCircle} (hθ : θ ≠ cherryC) :
    cherryInvLift θ ∈ Ioo (1 / 2 : ℝ) 1 ∧
      cherryInv θ ∉ Dynamics.circleIcc 0 (1 / 2) ∧ cherryMap (cherryInv θ) = θ := by
  have hmem := (AddCircle.equivIco (1 : ℝ) cherryBetaStar θ).2
  have hcoe : ((AddCircle.equivIco (1 : ℝ) cherryBetaStar θ : ℝ) : UnitAddCircle) = θ :=
    AddCircle.coe_equivIco
  have hgt : cherryBetaStar < (AddCircle.equivIco (1 : ℝ) cherryBetaStar θ : ℝ) :=
    lt_of_le_of_ne hmem.1 fun heq ↦ hθ (by rw [← hcoe, ← heq]; rfl)
  have hx : cherryInvLift θ ∈ Ioo (1 / 2 : ℝ) 1 := by
    dsimp [cherryInvLift]; exact ⟨by linarith [hgt], by linarith [hmem.2]⟩
  refine ⟨hx, fun ⟨y, hy, hyx⟩ ↦ ?_, ?_⟩
  · have heq := UnitAddCircle.injOn_coe_Ico 0 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ hyx
    linarith [hy.2, hx.1]
  · change cherryModelLift.toCircle (cherryInvLift θ : UnitAddCircle) = θ
    have hval : cherryModelLift (cherryInvLift θ) =
        (AddCircle.equivIco (1 : ℝ) cherryBetaStar θ : ℝ) := by
      change cherryBetaStar + cherryBase (cherryInvLift θ) = _
      rw [cherryBase_eq_two_mul_sub_one ⟨hx.1.le, hx.2.le⟩]; dsimp [cherryInvLift]; ring
    rw [CircleDeg1Lift.toCircle_coe, hval, hcoe]
private lemma cherryMap_outside_props {θ : UnitAddCircle}
    (hθ : θ ∉ Dynamics.circleIcc 0 (1 / 2)) :
    cherryMap θ ≠ cherryC ∧ cherryInv (cherryMap θ) = θ := by
  let x := (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  have hx_mem := (AddCircle.equivIco (1 : ℝ) 0 θ).2
  have hx_coe : (x : UnitAddCircle) = θ := AddCircle.coe_equivIco
  have hx_gt : 1 / 2 < x := by
    by_contra hle; exact hθ ⟨x, ⟨hx_mem.1, le_of_not_gt hle⟩, hx_coe⟩
  have hval : cherryModelLift x = cherryBetaStar + (2 * x - 1) := by
    change cherryBetaStar + cherryBase x = _
    rw [cherryBase_eq_two_mul_sub_one ⟨hx_gt.le, by linarith [hx_mem.2]⟩]
  have hgθ : cherryMap θ = ((cherryBetaStar + (2 * x - 1) : ℝ) : UnitAddCircle) := by
    rw [← hx_coe]; change cherryModelLift.toCircle _ = _
    rw [CircleDeg1Lift.toCircle_coe, hval]
  have heq_ico : (AddCircle.equivIco (1 : ℝ) cherryBetaStar (cherryMap θ) : ℝ) =
      cherryBetaStar + (2 * x - 1) :=
    (UnitAddCircle.eq_equivIco_iff.mpr ⟨⟨by linarith, by linarith [hx_mem.2]⟩, hgθ.symm⟩).symm
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have hc_ico : (AddCircle.equivIco (1 : ℝ) cherryBetaStar cherryC : ℝ) = cherryBetaStar :=
      (UnitAddCircle.eq_equivIco_iff.mpr ⟨⟨le_rfl, by linarith⟩, rfl⟩).symm
    rw [hc, hc_ico] at heq_ico; linarith
  · simp only [cherryInv, cherryInvLift, heq_ico]; convert hx_coe using 2; ring
private lemma continuousAt_cherryInv {θ₀ : UnitAddCircle} (hθ₀ : θ₀ ≠ cherryC) :
    ContinuousAt cherryInv θ₀ := by
  refine ContinuousOn.continuousAt (s := {cherryC}ᶜ) ?_
    (isClosed_singleton.isOpen_compl.mem_nhds hθ₀)
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]; intro U hU
  let K := Dynamics.circleIcc (1 / 2) 1 ∩ Uᶜ
  have hW_open : IsOpen (cherryMap '' K)ᶜ :=
    (((Dynamics.isCompact_circleIcc (1 / 2) 1).inter_right hU.isClosed_compl).image
      continuous_cherryMap).isClosed.isOpen_compl
  rw [isOpen_induced_iff]; refine ⟨(cherryMap '' K)ᶜ, hW_open, ?_⟩
  ext ⟨θ, hθ⟩
  simp only [mem_preimage, domRestrict_apply, mem_compl_iff, mem_image, not_exists, not_and]
  refine ⟨fun h ↦ ?_, fun hUθ z hzK hgz ↦ ?_⟩
  · by_contra hnotU; rcases cherryInv_props hθ with ⟨hx, -, hg⟩
    exact h (cherryInv θ) ⟨⟨cherryInvLift θ, ⟨hx.1.le, hx.2.le⟩, rfl⟩, hnotU⟩ hg
  · by_cases hz : z ∈ Dynamics.circleIcc 0 (1 / 2)
    · rcases hz with ⟨w, hw, rfl⟩
      have hval : cherryModelLift w = cherryBetaStar := by
        change cherryBetaStar + cherryBase w = _; rw [cherryBase_eq_zero hw, add_zero]
      have hgw : cherryMap (w : UnitAddCircle) = cherryC := by
        change cherryModelLift.toCircle _ = _; rw [CircleDeg1Lift.toCircle_coe, hval]; rfl
      exact hθ (hgz ▸ hgw)
    · have hz_eq := (cherryMap_outside_props hz).2
      rw [hgz] at hz_eq; exact hzK.2 (hz_eq ▸ hUθ)
private def cherryTrajZero (θ : UnitAddCircle) (s : ℝ) : ℂ × ℝ :=
  if |s| ≤ 1 then ((1 - |s|) • circleEmbedℂ θ, |s|) else (0, 1)
private lemma cherryTrajZero_of_abs_ge_one {θ : UnitAddCircle} {s : ℝ} (h : 1 ≤ |s|) :
    cherryTrajZero θ s = (0, 1) := by
  simp only [cherryTrajZero]; split_ifs with hle
  · rw [le_antisymm hle h]; simp
  · rfl
private def cherrySinkS (θ : UnitAddCircle) : ℝ :=
  5 + (Metric.infDist θ (Dynamics.circleIoo 0 (1 / 2))ᶜ)⁻¹
private def cherryBackT (θ : UnitAddCircle) : ℝ := 5 + 2 * (dist θ cherryC)⁻¹
private def cherryReturnTime (θ : UnitAddCircle) : ℝ := cherryBackT (cherryMap θ)
private lemma cherryBackT_ge_nine {θ : UnitAddCircle} (hθ : θ ≠ cherryC) :
    9 ≤ cherryBackT θ := by
  have hd_pos : 0 < dist θ cherryC := dist_pos.mpr hθ
  have hinv : 2 ≤ (dist θ cherryC)⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hd_pos).mpr
    (by linarith [Dynamics.dist_le_half_unitAddCircle θ cherryC])
  dsimp [cherryBackT]; linarith
private lemma cherryReturnTime_ge_nine {θ : UnitAddCircle}
    (hθ : θ ∉ Dynamics.circleIcc 0 (1 / 2)) : 9 ≤ cherryReturnTime θ :=
  cherryBackT_ge_nine (cherryMap_outside_props hθ).1
private lemma cherrySinkS_ge_seven {θ : UnitAddCircle}
    (hθ : θ ∈ Dynamics.circleIoo 0 (1 / 2)) : 7 ≤ cherrySinkS θ := by
  have hne : ((Dynamics.circleIoo 0 (1 / 2))ᶜ : Set UnitAddCircle).Nonempty :=
    ⟨(0 : UnitAddCircle), fun ⟨x, hx, hx0⟩ ↦ by
      have heq := UnitAddCircle.injOn_coe_Ico 0 ⟨hx.1.le, by linarith [hx.2]⟩
        ⟨le_rfl, by norm_num⟩ hx0
      linarith [hx.1]⟩
  have hd_pos : 0 < Metric.infDist θ (Dynamics.circleIoo 0 (1 / 2))ᶜ :=
    (Dynamics.isOpen_circleIoo 0 (1 / 2)).isClosed_compl.notMem_iff_infDist_pos hne |>.mp
      (not_not.mpr hθ)
  have hd_le : Metric.infDist θ (Dynamics.circleIoo 0 (1 / 2))ᶜ ≤ 1 / 2 :=
    (Metric.infDist_le_dist_of_mem hne.some_mem).trans (Dynamics.dist_le_half_unitAddCircle _ _)
  have hinv : 2 ≤ (Metric.infDist θ (Dynamics.circleIoo 0 (1 / 2))ᶜ)⁻¹ :=
    (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hd_pos).mpr (by linarith [hd_le])
  dsimp [cherrySinkS]; linarith
private def cherryTrajAux : ℕ → UnitAddCircle → ℝ → ℂ × ℝ
  | 0, θ, s => cherryTrajZero θ s
  | n + 1, θ, s => by
    classical
    exact
      if s ≤ -2 then
        if θ = cherryC then (0, 1)
        else if -(cherryBackT θ - 1) ≤ s then (0, 1)
        else cherryTrajAux n (cherryInv θ) (s + cherryBackT θ)
      else if s < 2 then cherryTrajZero θ s
      else if θ ∈ Dynamics.circleIoo 0 (1 / 2) then
        (0, min 2 (max 1 (1 + s - cherrySinkS θ)))
      else if θ ∈ Dynamics.circleIcc 0 (1 / 2) then (0, 1)
      else if s ≤ cherryReturnTime θ - 1 then (0, 1)
      else cherryTrajAux n (cherryMap θ) (s - cherryReturnTime θ)
private lemma continuousAt_if_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → ℝ} {A B : X → Y} {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) (heq : f x₀ = g x₀ → A x₀ = B x₀) :
    ContinuousAt (fun x ↦ if f x ≤ g x then A x else B x) x₀ := by
  rcases lt_trichotomy (f x₀) (g x₀) with hlt | hfg | hgt
  · exact hA.congr (Eventually.mono ((hf.sub hg).eventually (gt_mem_nhds (sub_neg.mpr hlt)))
      fun x hx ↦ (ite_eq_left (sub_neg.mp hx).le).symm)
  · rw [ContinuousAt, tendsto_iff_forall_eventually_mem]; intro V hV
    rw [ite_eq_left hfg.le] at hV
    filter_upwards [hA.eventually hV, hB.eventually (heq hfg ▸ hV)] with x hxA hxB
    by_cases h : f x ≤ g x
    · simpa [h] using hxA
    · simpa [h] using hxB
  · exact hB.congr (Eventually.mono ((hf.sub hg).eventually (lt_mem_nhds (sub_pos.mpr hgt)))
      fun x hx ↦ (ite_eq_right (not_le.mpr (sub_pos.mp hx))).symm)
private lemma continuous_cherryTrajZero : Continuous (uncurry cherryTrajZero) := by
  rw [continuous_iff_continuousAt]; rintro ⟨θ₀, s₀⟩
  exact continuousAt_if_le (continuous_abs.comp continuous_snd).continuousAt continuousAt_const
    ((((continuous_const.sub (continuous_abs.comp continuous_snd)).smul
      (continuous_circleEmbedℂ.comp continuous_fst)).prodMk
        (continuous_abs.comp continuous_snd)).continuousAt)
    continuousAt_const fun hs ↦ by simp [hs]
private lemma cherryTrajAux_eq_zero_on_mid (n : ℕ) {θ : UnitAddCircle} {s : ℝ}
    (hs : s ∈ Ioo (-4 : ℝ) 4) : cherryTrajAux n θ s = cherryTrajZero θ s := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [cherryTrajAux]
    by_cases hs1 : s ≤ -2
    · rw [ite_eq_left hs1, cherryTrajZero_of_abs_ge_one (by linarith [neg_le_abs s])]
      split_ifs with hc hbt <;> first | rfl | (exfalso; linarith [cherryBackT_ge_nine hc, hs.1])
    · rw [ite_eq_right hs1]
      by_cases hs2 : s < 2
      · exact ite_eq_left hs2
      · rw [ite_eq_right hs2, cherryTrajZero_of_abs_ge_one (by linarith [le_abs_self s])]
        split_ifs with hIoo hIcc hret
        · congr 1
          rw [max_eq_left (by linarith [cherrySinkS_ge_seven hIoo, hs.2]),
            min_eq_right one_le_two]
        · rfl
        · rfl
        · exfalso; linarith [cherryReturnTime_ge_nine hIcc, hs.2]
private lemma cherryTrajAux_at_pm_one (n : ℕ) (θ : UnitAddCircle) :
    cherryTrajAux n θ 1 = (0, 1) ∧ cherryTrajAux n θ (-1) = (0, 1) := by
  rw [cherryTrajAux_eq_zero_on_mid n ⟨by norm_num, by norm_num⟩,
    cherryTrajAux_eq_zero_on_mid n ⟨by norm_num, by norm_num⟩]
  simp [cherryTrajZero]
private lemma continuous_cherryTrajAux (n : ℕ) : Continuous (uncurry (cherryTrajAux n)) := by
  induction n with
  | zero => exact continuous_cherryTrajZero
  | succ n ih =>
    rw [continuous_iff_continuousAt]; rintro ⟨θ₀, s₀⟩
    by_cases hmid : s₀ ∈ Ioo (-3 : ℝ) 3
    · refine continuous_cherryTrajZero.continuousAt.congr ?_
      filter_upwards [prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds
        (⟨by linarith [hmid.1], by linarith [hmid.2]⟩ : s₀ ∈ Ioo (-4 : ℝ) 4))] with ⟨θ, s⟩ hp
      exact (cherryTrajAux_eq_zero_on_mid (n + 1) hp.2).symm
    · rcases le_or_gt s₀ (-3) with hle3 | hgt3
      · by_cases hc₀ : θ₀ = cherryC
        · subst hc₀; refine (continuousAt_const (y := ((0 : ℂ), (1 : ℝ)))).congr ?_
          have hpos : 0 < (|s₀| + 2)⁻¹ := inv_pos.mpr (by positivity)
          filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds cherryC hpos)
            (isOpen_Ioo.mem_nhds (⟨by linarith [neg_abs_le s₀], by linarith⟩ :
              s₀ ∈ Ioo (-(|s₀| + 2)) (-2)))] with ⟨θ, s⟩ ⟨hθb, hsb⟩
          dsimp only at hθb hsb; simp only [uncurry, cherryTrajAux, ite_eq_left hsb.2.le]
          split_ifs with hc hbt
          · rfl
          · rfl
          · exfalso
            have hinv : |s₀| + 2 < (dist θ cherryC)⁻¹ :=
              (lt_inv_comm₀ (by positivity) (dist_pos.mpr hc)).mpr (Metric.mem_ball.mp hθb)
            dsimp [cherryBackT] at hbt; linarith [hsb.1, hinv, abs_nonneg s₀]
        · have hT_cont : ContinuousAt (fun p : UnitAddCircle × ℝ ↦ cherryBackT p.1) (θ₀, s₀) := by
            dsimp [cherryBackT]
            exact continuousAt_const.add (continuousAt_const.mul
              (((continuous_fst.dist continuous_const).continuousAt).inv₀ (dist_ne_zero.mpr hc₀)))
          have hrec_cont : ContinuousAt
              (fun p : UnitAddCircle × ℝ ↦
                cherryTrajAux n (cherryInv p.1) (p.2 + cherryBackT p.1)) (θ₀, s₀) :=
            ContinuousAt.comp (g := uncurry (cherryTrajAux n))
              (f := fun p : UnitAddCircle × ℝ ↦ (cherryInv p.1, p.2 + cherryBackT p.1))
              ih.continuousAt
              ((ContinuousAt.comp (g := cherryInv) (f := Prod.fst)
                (continuousAt_cherryInv hc₀) continuous_fst.continuousAt).prodMk
                (continuous_snd.continuousAt.add hT_cont))
          refine (continuousAt_if_le (f := fun p : UnitAddCircle × ℝ ↦ -(cherryBackT p.1 - 1))
            (g := Prod.snd) (A := fun _ ↦ ((0 : ℂ), (1 : ℝ)))
            ((hT_cont.sub (continuousAt_const (y := (1 : ℝ)))).neg)
            continuous_snd.continuousAt (continuousAt_const (y := ((0 : ℂ), (1 : ℝ))))
            hrec_cont fun heq ↦ ?_).congr ?_
          · have hs1 : s₀ + cherryBackT θ₀ = 1 := by linarith
            dsimp only; rw [hs1, (cherryTrajAux_at_pm_one n (cherryInv θ₀)).1]
          · filter_upwards [prod_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hc₀)
              (isOpen_Iio.mem_nhds (by linarith : s₀ < -2))] with ⟨θ, s⟩ ⟨hθ, hs⟩
            dsimp only at hθ hs; simp [uncurry, cherryTrajAux, hs.le, show θ ≠ cherryC from hθ]
      · have hs3 : 3 ≤ s₀ := not_lt.mp fun h ↦ hmid ⟨hgt3, h⟩
        by_cases hIoo₀ : θ₀ ∈ Dynamics.circleIoo 0 (1 / 2)
        · have hnot_cl : θ₀ ∉ closure (Dynamics.circleIoo 0 (1 / 2))ᶜ := by
            rw [(Dynamics.isOpen_circleIoo 0 (1 / 2)).isClosed_compl.closure_eq]
            exact not_not.mpr hIoo₀
          have hS_fst : ContinuousAt (fun p : UnitAddCircle × ℝ ↦ cherrySinkS p.1) (θ₀, s₀) :=
            ContinuousAt.comp (g := cherrySinkS) (f := Prod.fst)
              (continuousAt_const.add (Metric.continuousAt_inv_infDist_pt hnot_cl))
              continuous_fst.continuousAt
          have hval_cont : ContinuousAt (fun p : UnitAddCircle × ℝ ↦
              ((0 : ℂ), min (2 : ℝ) (max 1 (1 + p.2 - cherrySinkS p.1)))) (θ₀, s₀) :=
            continuousAt_const.prodMk (continuousAt_const.min (continuousAt_const.max
              ((continuousAt_const.add continuous_snd.continuousAt).sub hS_fst)))
          refine hval_cont.congr ?_
          filter_upwards [prod_mem_nhds ((Dynamics.isOpen_circleIoo 0 (1 / 2)).mem_nhds hIoo₀)
            (isOpen_Ioi.mem_nhds (by linarith : 2 < s₀))] with ⟨θ, s⟩ ⟨hθ, hs⟩
          dsimp only at hθ hs
          simp only [uncurry, cherryTrajAux,
            ite_eq_right (by linarith [mem_Ioi.mp hs] : ¬ s ≤ -2),
            ite_eq_right (not_lt.mpr (mem_Ioi.mp hs).le), ite_eq_left hθ]
        · by_cases hIcc₀ : θ₀ ∈ Dynamics.circleIcc 0 (1 / 2)
          · refine (continuousAt_const (y := ((0 : ℂ), (1 : ℝ)))).congr ?_
            have hd1_zero : Metric.infDist θ₀ (Dynamics.circleIoo 0 (1 / 2))ᶜ = 0 :=
              Metric.infDist_zero_of_mem hIoo₀
            have hg_eq : cherryMap θ₀ = cherryC := by
              rcases hIcc₀ with ⟨x, hx, rfl⟩
              have hval : cherryModelLift x = cherryBetaStar := by
                change cherryBetaStar + cherryBase x = _; rw [cherryBase_eq_zero hx, add_zero]
              change cherryModelLift.toCircle _ = _; rw [CircleDeg1Lift.toCircle_coe, hval]; rfl
            have hpos : 0 < (s₀ + 2)⁻¹ := inv_pos.mpr (by linarith)
            have hU1 := (Metric.continuous_infDist_pt
              (Dynamics.circleIoo 0 (1 / 2))ᶜ).continuousAt.eventually
              (Iio_mem_nhds (hd1_zero ▸ hpos))
            have hU2 := (continuous_cherryMap.dist continuous_const).continuousAt.eventually
              (Iio_mem_nhds (by dsimp only; rw [hg_eq, dist_self]; exact hpos))
            filter_upwards [prod_mem_nhds (hU1.and hU2)
              (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : s₀ ∈ Ioo 2 (s₀ + 2)))]
              with ⟨θ, s⟩ ⟨⟨hd1, hd2⟩, hs⟩
            dsimp only at hd1 hd2 hs
            simp only [uncurry, cherryTrajAux, ite_eq_right (by linarith [hs.1] : ¬ s ≤ -2),
              ite_eq_right (not_lt.mpr hs.1.le)]
            split_ifs with h1 h2 h3
            · congr 1
              have hne_c : ((Dynamics.circleIoo 0 (1 / 2))ᶜ : Set UnitAddCircle).Nonempty :=
                ⟨θ₀, hIoo₀⟩
              have hd_pos := (Dynamics.isOpen_circleIoo 0 (1 / 2)).isClosed_compl
                |>.notMem_iff_infDist_pos hne_c |>.mp (not_not.mpr h1)
              have hinv : s₀ + 2 < (Metric.infDist θ (Dynamics.circleIoo 0 (1 / 2))ᶜ)⁻¹ :=
                (lt_inv_comm₀ (by linarith) hd_pos).mpr hd1
              dsimp [cherrySinkS]; rw [max_eq_left (by linarith [hs.2]), min_eq_right one_le_two]
            · rfl
            · rfl
            · exfalso
              have hinv : s₀ + 2 < (dist (cherryMap θ) cherryC)⁻¹ :=
                (lt_inv_comm₀ (by linarith) (dist_pos.mpr (cherryMap_outside_props h2).1)).mpr hd2
              dsimp [cherryReturnTime, cherryBackT] at h3; linarith [hs.2]
          · have hne : cherryMap θ₀ ≠ cherryC := (cherryMap_outside_props hIcc₀).1
            have hR_cont : ContinuousAt (fun p : UnitAddCircle × ℝ ↦ cherryReturnTime p.1)
                (θ₀, s₀) := by
              dsimp [cherryReturnTime, cherryBackT]
              exact continuousAt_const.add (continuousAt_const.mul
                ((((continuous_cherryMap.comp continuous_fst).dist
                  continuous_const).continuousAt).inv₀ (dist_ne_zero.mpr hne)))
            have hrec_cont : ContinuousAt
                (fun p : UnitAddCircle × ℝ ↦ cherryTrajAux n (cherryMap p.1)
                  (p.2 - cherryReturnTime p.1)) (θ₀, s₀) :=
              ContinuousAt.comp (g := uncurry (cherryTrajAux n))
                (f := fun p : UnitAddCircle × ℝ ↦ (cherryMap p.1, p.2 - cherryReturnTime p.1))
                ih.continuousAt ((continuous_cherryMap.comp continuous_fst).continuousAt.prodMk
                  (continuous_snd.continuousAt.sub hR_cont))
            refine (continuousAt_if_le (f := Prod.snd)
              (g := fun p : UnitAddCircle × ℝ ↦ cherryReturnTime p.1 - 1)
              (A := fun _ ↦ ((0 : ℂ), (1 : ℝ))) continuous_snd.continuousAt
              (hR_cont.sub (continuousAt_const (y := (1 : ℝ))))
              (continuousAt_const (y := ((0 : ℂ), (1 : ℝ)))) hrec_cont fun heq ↦ ?_).congr ?_
            · have hs_neg1 : s₀ - cherryReturnTime θ₀ = -1 := by linarith
              dsimp only; rw [hs_neg1, (cherryTrajAux_at_pm_one n (cherryMap θ₀)).2]
            · filter_upwards [prod_mem_nhds
                ((Dynamics.isClosed_circleIcc 0 (1 / 2)).isOpen_compl.mem_nhds hIcc₀)
                (isOpen_Ioi.mem_nhds (by linarith : 2 < s₀))] with ⟨θ, s⟩ ⟨hθ, hs⟩
              dsimp only at hθ hs
              have hnIoo : θ ∉ Dynamics.circleIoo 0 (1 / 2) :=
                fun h ↦ hθ (Dynamics.circleIoo_subset_circleIcc 0 (1 / 2) h)
              simp only [uncurry, cherryTrajAux,
                ite_eq_right (by linarith [mem_Ioi.mp hs] : ¬ s ≤ -2),
                ite_eq_right (not_lt.mpr (mem_Ioi.mp hs).le), ite_eq_right hnIoo,
                ite_eq_right (show θ ∉ Dynamics.circleIcc 0 (1 / 2) from hθ)]
private lemma cherryTrajAux_eq_of_le (n : ℕ) :
    ∀ {m : ℕ}, n ≤ m → ∀ (θ : UnitAddCircle) {s : ℝ}, |s| ≤ 8 * (n : ℝ) + 1 →
      cherryTrajAux m θ s = cherryTrajAux n θ s := by
  induction n with
  | zero =>
    intro m _ θ s hs; simp only [Nat.cast_zero, mul_zero, zero_add] at hs
    exact cherryTrajAux_eq_zero_on_mid m
      ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  | succ n ih =>
    intro m hm θ s hs
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hm' : n ≤ m' := Nat.le_of_succ_le_succ hm
    push_cast at hs; rcases abs_le.mp hs with ⟨hsL, hsR⟩; simp only [cherryTrajAux]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · rfl
    · rfl
    · exact ih hm' _
        (abs_le.mpr ⟨by linarith [cherryBackT_ge_nine h2], by linarith [not_le.mp h3]⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ih hm' _
        (abs_le.mpr ⟨by linarith [not_le.mp h7], by linarith [cherryReturnTime_ge_nine h6]⟩)
private def cherryTraj (θ : UnitAddCircle) (s : ℝ) : ℂ × ℝ :=
  cherryTrajAux (Nat.ceil |s| + 1) θ s
private lemma cherryTraj_eq_aux {n : ℕ} (θ : UnitAddCircle) {s : ℝ}
    (hs : |s| ≤ 8 * (n : ℝ) + 1) : cherryTraj θ s = cherryTrajAux n θ s := by
  have h1 := cherryTrajAux_eq_of_le (Nat.ceil |s| + 1) (le_max_right n (Nat.ceil |s| + 1)) θ
    (by push_cast; linarith [Nat.le_ceil |s|, abs_nonneg s])
  have h2 := cherryTrajAux_eq_of_le n (le_max_left n (Nat.ceil |s| + 1)) θ hs
  exact h1.symm.trans h2
private lemma continuous_cherryTraj : Continuous (uncurry cherryTraj) := by
  rw [continuous_iff_continuousAt]; rintro ⟨θ₀, s₀⟩
  let N := Nat.ceil |s₀| + 1
  refine (continuous_cherryTrajAux N).continuousAt.congr ?_
  have hmem : s₀ ∈ Ioo (-(8 * (N : ℝ) + 1)) (8 * (N : ℝ) + 1) := by
    dsimp only [N]; push_cast
    exact ⟨by linarith [neg_abs_le s₀, Nat.le_ceil |s₀|],
      by linarith [le_abs_self s₀, Nat.le_ceil |s₀|]⟩
  filter_upwards [prod_mem_nhds univ_mem (isOpen_Ioo.mem_nhds hmem)] with ⟨θ, s⟩ hs
  exact (cherryTraj_eq_aux θ (abs_le.mpr ⟨hs.2.1.le, hs.2.2.le⟩)).symm
private lemma cherryTraj_return_eq {θ : UnitAddCircle}
    (hθ : θ ∉ Dynamics.circleIcc 0 (1 / 2)) (s : ℝ) :
    cherryTraj θ (s + cherryReturnTime θ) = cherryTraj (cherryMap θ) s := by
  let T := cherryReturnTime θ
  have hT9 : 9 ≤ T := cherryReturnTime_ge_nine hθ
  rcases cherryMap_outside_props hθ with ⟨hne, hinv⟩
  have hback : cherryBackT (cherryMap θ) = T := rfl
  let N := Nat.ceil (|s| + T) + 2
  have htr : |s + T| ≤ |s| + T := by
    have h := abs_add_le s T; rwa [abs_of_pos (by linarith : 0 < T)] at h
  have hb1 : |s + T| ≤ 8 * ((N + 1 : ℕ) : ℝ) + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (|s| + T), abs_nonneg s]
  have hb2 : |s| ≤ 8 * (N : ℝ) + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (|s| + T), abs_nonneg s]
  have hb3 : |s| ≤ 8 * ((N + 1 : ℕ) : ℝ) + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (|s| + T), abs_nonneg s]
  have hb4 : |s + T| ≤ 8 * (N : ℝ) + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.le_ceil (|s| + T), abs_nonneg s]
  have hnIoo : θ ∉ Dynamics.circleIoo 0 (1 / 2) :=
    fun h ↦ hθ (Dynamics.circleIoo_subset_circleIcc 0 (1 / 2) h)
  rcases lt_or_ge (-1 : ℝ) s with hs1 | hs1
  · rw [cherryTraj_eq_aux θ hb1, cherryTraj_eq_aux (cherryMap θ) hb2]
    have hn2 : ¬ s + T ≤ -2 := by linarith
    have hn2' : ¬ s + T < 2 := by linarith
    have hnret : ¬ s + T ≤ cherryReturnTime θ - 1 := by dsimp only [T] at *; linarith
    conv_lhs =>
      simp only [cherryTrajAux, ite_eq_right hn2, ite_eq_right hn2', ite_eq_right hnIoo,
        ite_eq_right hθ, ite_eq_right hnret]
    congr 1; dsimp only [T]; ring
  · rcases le_or_gt (-(T - 1)) s with hsT | hsT
    · have hL : cherryTraj θ (s + T) = (0, 1) := by
        rw [cherryTraj_eq_aux θ hb1]
        have hn2 : ¬ s + T ≤ -2 := by linarith
        simp only [cherryTrajAux, ite_eq_right hn2]
        by_cases hlt2 : s + T < 2
        · rw [ite_eq_left hlt2]
          exact cherryTrajZero_of_abs_ge_one (by linarith [le_abs_self (s + T)])
        · have hret : s + T ≤ cherryReturnTime θ - 1 := by dsimp only [T] at *; linarith
          rw [ite_eq_right hlt2, ite_eq_right hnIoo, ite_eq_right hθ, ite_eq_left hret]
      have hR : cherryTraj (cherryMap θ) s = (0, 1) := by
        rw [cherryTraj_eq_aux (cherryMap θ) hb3]; simp only [cherryTrajAux]
        by_cases hle2 : s ≤ -2
        · rw [ite_eq_left hle2, ite_eq_right hne, hback, ite_eq_left hsT]
        · rw [ite_eq_right hle2, ite_eq_left (by linarith : s < 2)]
          exact cherryTrajZero_of_abs_ge_one (by linarith [neg_le_abs s])
      exact hL.trans hR.symm
    · rw [cherryTraj_eq_aux θ hb4, cherryTraj_eq_aux (cherryMap θ) hb3]
      have hle2 : s ≤ -2 := by linarith
      conv_rhs =>
        simp only [cherryTrajAux, ite_eq_left hle2, ite_eq_right hne, hback,
          ite_eq_right (not_le.mpr hsT), hinv]

/-- Bebutov time-shift flow `(t, f) ↦ (s ↦ f (s + t))` on `C(ℝ, ℂ × ℝ)`. -/
@[expose]
def cherryAmbientFlow : Flow ℝ C(ℝ, ℂ × ℝ) where
  toFun t f := ⟨fun s ↦ f (s + t), f.continuous.comp (continuous_id.add continuous_const)⟩
  cont' := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_fst.comp continuous_fst))))
  map_add' t₁ t₂ f := ContinuousMap.ext fun s ↦ by simp [add_assoc, add_comm t₁ t₂]
  map_zero' f := ContinuousMap.ext fun s ↦ by simp

private def cherrySaddleCurve : C(ℝ, ℂ × ℝ) := ContinuousMap.const ℝ (0, 1)
private def cherrySinkCurve : C(ℝ, ℂ × ℝ) := ContinuousMap.const ℝ (0, 2)
private def cherrySecCurve (θ : UnitAddCircle) : C(ℝ, ℂ × ℝ) :=
  ⟨cherryTraj θ, continuous_cherryTraj.comp (Continuous.prodMk_right θ)⟩

/-- Predicate cutting out the invariant Cherry model subspace inside `C(ℝ, ℂ × ℝ)`. -/
def IsCherryModelCurve (f : C(ℝ, ℂ × ℝ)) : Prop :=
  f = cherrySaddleCurve ∨ f = cherrySinkCurve ∨
    ∃ (t : ℝ) (θ : UnitAddCircle), f = cherryAmbientFlow t (cherrySecCurve θ)

/-- Concrete Hausdorff topological carrier realizing an inhabited `CherryFlowSystem`. -/
abbrev CherryModelCarrier : Type := {f : C(ℝ, ℂ × ℝ) // IsCherryModelCurve f}

private lemma cherryTraj_zero (θ : UnitAddCircle) : cherryTraj θ 0 = (circleEmbedℂ θ, 0) := by
  rw [cherryTraj_eq_aux θ (n := 0) (by norm_num)]; norm_num [cherryTrajAux, cherryTrajZero]
private lemma isInvariant_cherryModelCurve :
    IsInvariant cherryAmbientFlow {f : C(ℝ, ℂ × ℝ) | IsCherryModelCurve f} := by
  rintro s f (rfl | rfl | ⟨t, θ, rfl⟩)
  · exact Or.inl (ContinuousMap.ext fun _ ↦ rfl)
  · exact Or.inr (Or.inl (ContinuousMap.ext fun _ ↦ rfl))
  · exact Or.inr (Or.inr ⟨s + t, θ, (cherryAmbientFlow.map_add s t _).symm⟩)
private lemma tendsto_ambient_const {f : C(ℝ, ℂ × ℝ)} {y₀ : ℂ × ℝ} {T₀ : ℝ}
    (hev : ∀ r ≥ T₀, f r = y₀) :
    Tendsto (fun t : ℝ ↦ cherryAmbientFlow t f) atTop (𝓝 (ContinuousMap.const ℝ y₀)) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]; intro K hK U _hU hg
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ ↦ mapsTo_empty _ _
  · rcases hK.bddBelow with ⟨b, hb⟩
    have hy₀ : y₀ ∈ U := hg hKne.some_mem
    filter_upwards [Filter.eventually_ge_atTop (T₀ - b)] with t ht s hs
    have hval : (cherryAmbientFlow t f) s = y₀ := hev (s + t) (by linarith [hb hs])
    rw [hval]; exact hy₀
private lemma isEmbedding_of_compact_t2 {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (hinj : Injective f) :
    Topology.IsEmbedding f := by
  refine ⟨⟨le_antisymm hf.le_induced fun U hU ↦ isOpen_induced_iff.mpr ?_⟩, hinj⟩
  refine ⟨(f '' Uᶜ)ᶜ, ((hU.isClosed_compl.isCompact.image hf).isClosed).isOpen_compl, ?_⟩
  rw [preimage_compl, hinj.preimage_image, compl_compl]
private lemma cherryTrajAux_gt_three_halves (n : ℕ) :
    ∀ (θ : UnitAddCircle) (s : ℝ), 3 / 2 < (cherryTrajAux n θ s).2 →
      ∃ (t₁ : ℝ) (θ₁ : UnitAddCircle), θ₁ ∈ Dynamics.circleIoo 0 (1 / 2) ∧
        ∀ r : ℝ, cherryTraj θ (s + r) = cherryTraj θ₁ (t₁ + r) := by
  induction n with
  | zero =>
    intro θ s hs; simp only [cherryTrajAux, cherryTrajZero] at hs
    split_ifs at hs with h <;> linarith
  | succ n ih =>
    intro θ s hs; simp only [cherryTrajAux] at hs
    split_ifs at hs with h1 h2 h3 h4 h5 h6 h7
    · linarith
    · linarith
    · rcases ih (cherryInv θ) (s + cherryBackT θ) hs with ⟨t₁, θ₁, hθ₁, heq⟩
      refine ⟨t₁, θ₁, hθ₁, fun r ↦ ?_⟩
      rcases cherryInv_props h2 with ⟨-, hout, hmap⟩
      have hret := cherryTraj_return_eq hout (s + r)
      have hb : cherryReturnTime (cherryInv θ) = cherryBackT θ := by
        dsimp [cherryReturnTime]; rw [hmap]
      rw [← hmap, ← hret, hb, ← heq r]; congr 1; ring
    · simp only [cherryTrajZero] at hs; split_ifs at hs with ha <;> linarith
    · exact ⟨s, θ, h5, fun _ ↦ rfl⟩
    · linarith
    · linarith
    · rcases ih (cherryMap θ) (s - cherryReturnTime θ) hs with ⟨t₁, θ₁, hθ₁, heq⟩
      refine ⟨t₁, θ₁, hθ₁, fun r ↦ ?_⟩
      have hret := cherryTraj_return_eq h6 (s - cherryReturnTime θ + r)
      rw [← heq r, ← hret]; congr 1; ring
private lemma tendsto_sink_of_mem_Ioo {θ : UnitAddCircle}
    (hθ : θ ∈ Dynamics.circleIoo 0 (1 / 2)) :
    Tendsto (fun t : ℝ ↦ cherryAmbientFlow t (cherrySecCurve θ)) atTop (𝓝 cherrySinkCurve) := by
  refine tendsto_ambient_const (T₀ := cherrySinkS θ + 2) fun r hr ↦ ?_
  have hr_ge : 9 ≤ r := by linarith [cherrySinkS_ge_seven hθ]
  change cherryTraj θ r = (0, 2)
  rw [cherryTraj_eq_aux θ (n := Nat.ceil |r| + 1)
    (by push_cast; linarith [Nat.le_ceil |r|, abs_nonneg r])]
  simp only [cherryTrajAux, ite_eq_right (by linarith : ¬ r ≤ -2),
    ite_eq_right (by linarith : ¬ r < 2), ite_eq_left hθ]
  congr 1; rw [max_eq_right (by linarith), min_eq_left (by linarith)]

private lemma isCherryModelCurve_sec (θ : UnitAddCircle) :
    IsCherryModelCurve (cherrySecCurve θ) :=
  Or.inr (Or.inr ⟨0, θ, (cherryAmbientFlow.map_zero_apply _).symm⟩)
private lemma tendsto_σ_of_mem_Icc_not_Ioo {θ : UnitAddCircle}
    (hIcc : θ ∈ Dynamics.circleIcc 0 (1 / 2)) (hnIoo : θ ∉ Dynamics.circleIoo 0 (1 / 2)) :
    Tendsto (fun t : ℝ ↦ cherryAmbientFlow t (cherrySecCurve θ)) atTop (𝓝 cherrySaddleCurve) := by
  refine tendsto_ambient_const (T₀ := 3) fun r hr ↦ ?_
  change cherryTraj θ r = (0, 1)
  rw [cherryTraj_eq_aux θ (n := Nat.ceil |r| + 1)
    (by push_cast; linarith [Nat.le_ceil |r|, abs_nonneg r])]
  simp only [cherryTrajAux, ite_eq_right (by linarith : ¬ r ≤ -2),
    ite_eq_right (by linarith : ¬ r < 2), ite_eq_right hnIoo, ite_eq_left hIcc]

/-- Concrete `CherryFlowSystem` instance on `CherryModelCarrier`. -/
def cherryModelSystem : CherryFlowSystem CherryModelCarrier where
  φ := cherryAmbientFlow.restrict isInvariant_cherryModelCurve
  σ := ⟨cherrySaddleCurve, Or.inl rfl⟩
  p_s := ⟨cherrySinkCurve, Or.inr (Or.inl rfl)⟩
  σ_ne_sink h := by
    have h0 := congr_arg (fun z : CherryModelCarrier ↦ (z.1 0).2) h
    change (1 : ℝ) = 2 at h0; norm_num at h0
  isStationaryPt_σ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  isStationaryPt_sink _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  sink_attracting := by
    let U : Set CherryModelCarrier := {z | (3 / 2 : ℝ) < (z.1 0).2}
    have hU_open : IsOpen U := (isOpen_Ioi (a := (3 / 2 : ℝ))).preimage
      (continuous_snd.comp ((continuous_eval_const 0).comp continuous_subtype_val))
    refine ⟨U, hU_open.mem_nhds (by dsimp [U, cherrySinkCurve]; norm_num), ?_⟩
    rintro ⟨f, hf⟩ hzU; rw [tendsto_subtype_rng]
    rcases hf with rfl | rfl | ⟨t₀, θ₀, rfl⟩
    · change (3 / 2 : ℝ) < 1 at hzU; linarith
    · exact tendsto_ambient_const (T₀ := 0) fun _ _ ↦ rfl
    · have hzU' : (3 / 2 : ℝ) < (cherryTraj θ₀ t₀).2 := by
        change (3 / 2 : ℝ) < (cherryTraj θ₀ (0 + t₀)).2 at hzU; rwa [zero_add] at hzU
      rcases cherryTrajAux_gt_three_halves (Nat.ceil |t₀| + 1) θ₀ t₀ hzU' with ⟨t₁, θ₁, hθ₁, heq⟩
      refine ((tendsto_sink_of_mem_Ioo hθ₁).comp
        (tendsto_atTop_add_const_left atTop t₁ tendsto_id)).congr fun r ↦ ?_
      apply ContinuousMap.ext; intro u
      change cherryTraj θ₁ (u + (t₁ + r)) = cherryTraj θ₀ ((u + r) + t₀)
      rw [(by ring : (u + r) + t₀ = t₀ + (u + r)), (by ring : u + (t₁ + r) = t₁ + (u + r)),
        heq (u + r)]
  sec θ := ⟨cherrySecCurve θ, isCherryModelCurve_sec θ⟩
  isEmbedding_section := isEmbedding_of_compact_t2
    (Continuous.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry _ continuous_cherryTraj) _)
    fun θ₁ θ₂ h ↦ injective_circleEmbedℂ <| by
      have h0 := congr_arg (fun z : CherryModelCarrier ↦ (z.1 0).1) h
      change (cherryTraj θ₁ 0).1 = (cherryTraj θ₂ 0).1 at h0; simpa [cherryTraj_zero] using h0
  σ_notMem_section := by
    rintro ⟨θ, h⟩; have h0 := congr_arg (fun z : CherryModelCarrier ↦ (z.1 0).2) h
    change (cherryTraj θ 0).2 = 1 at h0; rw [cherryTraj_zero] at h0; norm_num at h0
  sink_notMem_section := by
    rintro ⟨θ, h⟩; have h0 := congr_arg (fun z : CherryModelCarrier ↦ (z.1 0).2) h
    change (cherryTraj θ 0).2 = 2 at h0; rw [cherryTraj_zero] at h0; norm_num at h0
  sectionSep := 5
  sectionSep_pos := by norm_num
  a := 0
  b := 1 / 2
  γ := cherryBetaStar
  lam := 2
  a_lt_b := by norm_num
  b_sub_a_lt_one := by norm_num
  one_lt_lam := by norm_num
  F := cherryModelLift
  continuous_lift := continuous_const.add continuous_cherryBase
  lift_eq_on_Icc x hx := by
    change cherryBetaStar + cherryBase x = cherryBetaStar; rw [cherryBase_eq_zero hx, add_zero]
  expanding_outside_Icc x y hbx hxy hy1 := by
    change 2 * (y - x) ≤ (cherryBetaStar + cherryBase y) - (cherryBetaStar + cherryBase x)
    rw [cherryBase_eq_two_mul_sub_one ⟨hbx, hxy.trans (by linarith)⟩,
      cherryBase_eq_two_mul_sub_one ⟨hbx.trans hxy, by linarith⟩]; linarith
  irrational_translationNumber := exists_cherryBetaStar.choose_spec
  tendsto_sink_on_Ioo _ hθ := tendsto_subtype_rng.mpr (tendsto_sink_of_mem_Ioo hθ)
  tendsto_σ_at_a := tendsto_subtype_rng.mpr <|
    tendsto_σ_of_mem_Icc_not_Ioo ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩ fun ⟨x, hx, hx0⟩ ↦ by
      have := UnitAddCircle.injOn_coe_Ico 0 ⟨hx.1.le, by linarith [hx.2]⟩
        ⟨le_rfl, by norm_num⟩ hx0
      linarith [hx.1]
  tendsto_σ_at_b := tendsto_subtype_rng.mpr <|
    tendsto_σ_of_mem_Icc_not_Ioo ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩ fun ⟨x, hx, hxh⟩ ↦ by
      have := UnitAddCircle.injOn_coe_Ico 0 ⟨hx.1.le, by linarith [hx.2]⟩
        ⟨by norm_num, by norm_num⟩ hxh
      linarith [hx.2]
  tendsto_σ_at_c_neg := by
    rw [tendsto_subtype_rng, ContinuousMap.tendsto_nhds_compactOpen]; intro K hK U _hU hg
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ ↦ mapsTo_empty _ _
    · rcases hK.bddAbove with ⟨B, hB⟩
      filter_upwards [Filter.eventually_ge_atTop (B + 3)] with t ht s hs
      change cherryTraj cherryC (s + (-t)) ∈ U
      rw [cherryTraj_eq_aux cherryC (n := Nat.ceil |s + (-t)| + 1)
        (by push_cast; linarith [Nat.le_ceil |s + (-t)|, abs_nonneg (s + (-t))])]
      simp only [cherryTrajAux, ite_eq_left (by linarith [hB hs] : s + (-t) ≤ -2), ↓reduceIte]
      exact hg hKne.some_mem
  returnTime := cherryReturnTime
  sectionSep_le_returnTime θ hθ := by linarith [cherryReturnTime_ge_nine hθ]
  flow_returnTime_eq θ hθ := Subtype.ext (ContinuousMap.ext fun s ↦ cherryTraj_return_eq hθ s)
  notMem_section_before_return θ hθ t ht := by
    rintro ⟨θ', h⟩; have h0 := congr_arg (fun z : CherryModelCarrier ↦ (z.1 0).2) h
    have h0' : (cherryTraj θ t).2 = 0 := by
      change (cherryTraj θ' 0).2 = (cherryTraj θ (0 + t)).2 at h0
      rw [cherryTraj_zero, zero_add] at h0; exact h0.symm
    have hpos : 0 < (cherryTraj θ t).2 := by
      have hnIoo : θ ∉ Dynamics.circleIoo 0 (1 / 2) :=
        fun hm ↦ hθ (Dynamics.circleIoo_subset_circleIcc 0 (1 / 2) hm)
      by_cases ht2 : t < 2
      · rw [cherryTraj_eq_aux θ (n := 1) (by push_cast; linarith [abs_of_pos ht.1])]
        simp only [cherryTrajAux, ite_eq_right (by linarith [ht.1] : ¬ t ≤ -2),
          ite_eq_left ht2, cherryTrajZero]
        split_ifs <;> simp [abs_of_pos ht.1, ht.1]
      · by_cases ht_ret : t ≤ cherryReturnTime θ - 1
        · change 0 < (cherryTrajAux (Nat.ceil |t| + 1) θ t).2
          simp only [cherryTrajAux, ite_eq_right (by linarith : ¬ t ≤ -2), ite_eq_right ht2,
            ite_eq_right hnIoo, ite_eq_right hθ, ite_eq_left ht_ret]; norm_num
        · have heq : t = (t - cherryReturnTime θ) + cherryReturnTime θ := by ring
          rw [heq, cherryTraj_return_eq hθ (t - cherryReturnTime θ),
            cherryTraj_eq_aux (cherryMap θ) (n := 0)
              (by push_cast; rw [abs_of_neg (by linarith [ht.2])]; linarith)]
          have habs : |t - cherryReturnTime θ| ≤ 1 := by
            rw [abs_of_neg (by linarith [ht.2])]; linarith
          simp [cherryTrajAux, cherryTrajZero, habs, sub_ne_zero_of_ne ht.2.ne]
    linarith
  orbit_decomp := by
    rintro ⟨f, rfl | rfl | ⟨t, θ, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨t, θ, rfl⟩))

/-- The concrete carrier `CherryModelCarrier` admits a `CherryFlowSystem`. -/
theorem nonempty_cherryFlowSystem : Nonempty (CherryFlowSystem CherryModelCarrier) :=
  ⟨cherryModelSystem⟩

/-! ### Circle doubling map and homeomorphic-conjugate invariants -/

/-- The circle doubling map `g(θ) = 2θ` on `UnitAddCircle` is `(1 / 8)`-positively expansive. -/
theorem isPositivelyExpansiveWith_circleMulMap_two :
    Dynamics.IsPositivelyExpansiveWith (1 / 8) (Dynamics.circleMulMap 2) := by
  convert Dynamics.isPositivelyExpansiveWith_circleMulMap (m := 2) (by omega) using 2
  norm_num

/-- The circle doubling map `g(θ) = 2θ` on `UnitAddCircle` is positively expansive. -/
theorem isPositivelyExpansive_circleMulMap_two :
    Dynamics.IsPositivelyExpansive (Dynamics.circleMulMap 2) :=
  Dynamics.isPositivelyExpansive_circleMulMap (m := 2) (by omega)

/-- The circle doubling map `g(θ) = 2θ` on `UnitAddCircle` has the pseudo-orbit shadowing
property. -/
theorem hasShadowingProperty_circleMulMap_two :
    Dynamics.HasShadowingProperty (Dynamics.circleMulMap 2) :=
  Dynamics.hasShadowingProperty_circleMulMap (m := 2) (by omega)

/-- Every homeomorphic conjugate `i_n ∘ circleMulMap 2 ∘ i_n.symm` on a metric space `Yn` is
positively expansive. -/
theorem isPositivelyExpansive_conj_circleMulMap_two {Yn : Type*} [MetricSpace Yn]
    (in_ : UnitAddCircle ≃ₜ Yn) :
    Dynamics.IsPositivelyExpansive (in_ ∘ Dynamics.circleMulMap 2 ∘ in_.symm) := by
  have : CompactSpace Yn := ⟨in_.surjective.range_eq ▸ isCompact_range in_.continuous⟩
  have hconj : Function.Semiconj in_ (Dynamics.circleMulMap 2)
      (in_ ∘ Dynamics.circleMulMap 2 ∘ in_.symm) := fun θ ↦ by simp
  exact (Dynamics.isPositivelyExpansive_iff_of_homeomorph_compactSpace hconj).mp
    isPositivelyExpansive_circleMulMap_two

/-- Every homeomorphic conjugate `i_n ∘ circleMulMap 2 ∘ i_n.symm` on a metric space `Yn` is
uniformly positively expansive. -/
theorem isUniformPositivelyExpansive_conj_circleMulMap_two {Yn : Type*} [MetricSpace Yn]
    (in_ : UnitAddCircle ≃ₜ Yn) :
    Dynamics.IsUniformPositivelyExpansive (in_ ∘ Dynamics.circleMulMap 2 ∘ in_.symm) :=
  Dynamics.isPositivelyExpansive_iff_isUniformPositivelyExpansive.mp
    (isPositivelyExpansive_conj_circleMulMap_two in_)

/-- Every homeomorphic conjugate `i_n ∘ circleMulMap 2 ∘ i_n.symm` on a metric space `Yn` has the
pseudo-orbit shadowing property. -/
theorem hasShadowingProperty_conj_circleMulMap_two {Yn : Type*} [MetricSpace Yn]
    (in_ : UnitAddCircle ≃ₜ Yn) :
    Dynamics.HasShadowingProperty (in_ ∘ Dynamics.circleMulMap 2 ∘ in_.symm) := by
  have : CompactSpace Yn := ⟨in_.surjective.range_eq ▸ isCompact_range in_.continuous⟩
  let fn : Yn → Yn := in_ ∘ Dynamics.circleMulMap 2 ∘ in_.symm
  have hconj : Function.Semiconj in_ (Dynamics.circleMulMap 2) fn := fun θ ↦ by simp [fn]
  rw [Dynamics.hasShadowingProperty_iff]
  intro ε hε
  rcases Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous in_.continuous) ε hε with ⟨ε₁, hε₁, huc₁⟩
  rcases Dynamics.hasShadowingProperty_iff.mp hasShadowingProperty_circleMulMap_two ε₁ hε₁
    with ⟨δ₁, hδ₁, hsh⟩
  rcases Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous in_.symm.continuous) δ₁ hδ₁ with ⟨δ, hδ, huc₂⟩
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hx : Dynamics.IsPseudoOrbit (Dynamics.circleMulMap 2) δ₁ (fun n ↦ in_.symm (y n)) := by
    rw [Dynamics.isPseudoOrbit_iff]; intro n
    have hstep := Dynamics.isPseudoOrbit_iff.mp hy n
    have heq : Dynamics.circleMulMap 2 (in_.symm (y n)) = in_.symm (fn (y n)) := by simp [fn]
    rw [heq]; exact huc₂ hstep
  rcases hsh _ hx with ⟨z, hz⟩
  refine ⟨in_ z, Dynamics.shadows_iff.mpr fun n ↦ ?_⟩
  rw [← hconj.iterate_right n z, ← in_.apply_symm_apply (y n)]
  exact huc₁ (Dynamics.shadows_iff.mp hz n)

end Papers.arxiv_2204_06649
