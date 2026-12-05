module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14059.Semibranching

/-!
# Shift-Invariant Measures on Stationary Generalized Bratteli Diagrams

Shift preimage fibers, incoming row sums, shift-invariant Perron tail-invariant measures, uniform
Radon–Nikodym bounds under bounded incoming row sums, shift-invariant stationary Markov measures,
and shift-invariant non-stationary Markov measures (including the repaired `i ≥ 0` infinite-product
criterion and a concrete non-atomic probability counterexample to the `i ≥ 1` statement) from
Section 2.4 of `arXiv:2210.14059`, formalized under standard Lean axioms.

## Main declarations

- `StationaryGenBratteli.shift_preimage_singleton`, `StationaryGenBratteli.ncard_preimage_shift`,
  `StationaryGenBratteli.tsum_incidence_eq_dim_one`, `StationaryGenBratteli.map_shift_cylinder`:
  explicit `σ`-preimage description, fiber cardinality `|σ⁻¹(x)| = H^{(1)}_{s(x_0)}`, and
  pushforward evaluation on cylinders.
- `StationaryGenBratteli.map_shift_perronMeasure_eq_withDensity`,
  `StationaryGenBratteli.rnDeriv_map_shift_perronMeasure_ae_eq`,
  `StationaryGenBratteli.map_shift_perronMeasure_eq_iff`,
  `StationaryGenBratteli.map_shift_perronMeasure_eq_iff_of_isIrreducible`,
  `StationaryGenBratteli.rnDeriv_map_shift_perronMeasure_bounds`: shift-invariance criterion
  `H^{(1)}_v = λ` and two-sided Radon–Nikodym bounds `λ⁻¹ ≤ d(μ ∘ σ⁻¹)/dμ ≤ M λ⁻¹` for stationary
  Perron measures.
- `StationaryMarkovMatrix.IsShiftInvariantInit`, `StationaryMarkovMatrix.vertexProb`,
  `StationaryGenBratteli.map_shift_stationaryMarkovMeasure_eq_iff`,
  `StationaryGenBratteli.map_shift_stationaryMarkovMeasure_eq_iff_vertexProb`: shift-invariance
  characterization `q P = q` for stationary Markov measures (for general and `0-1` diagrams).
- `MarkovMatrixSeq.IsShiftInvariantInitZero`, `StationaryGenBratteli.fullRatioPartialProd`,
  `StationaryGenBratteli.rnDeriv_map_shift_markovMeasure_ae_eq`,
  `StationaryGenBratteli.map_shift_markovMeasure_eq_iff`,
  `StationaryGenBratteli.map_shift_markovMeasure_eq_iff_stationary`: repaired `i ≥ 0`
  Radon–Nikodym and shift-invariance characterizations for non-stationary Markov measures under
  `q P_0 = q`.
- `biasedWalkUniformPerronMeasure`, `biasedWalkStationaryShiftMatrix`,
  `biasedWalkShiftCounterexampleSeq`, `counterexample_unrepaired_shift_markov`: concrete intended
  domain witnesses on `biasedWalkDiagram` and genuine counterexample to the `i ≥ 1` indexing.

## Source correspondence

Corresponds to `IFS.tex` Section 2.4 (`\label{ss_shift inv}`):
- `\label{eq preimage for sigma}` ↔ `StationaryGenBratteli.shift_preimage_singleton`,
  `StationaryGenBratteli.ncard_preimage_shift`, `StationaryGenBratteli.natCard_preimage_shift`.
- Proposition 2.18 and Remark 2.19 (lines 916–968) ↔
  `StationaryGenBratteli.rnDeriv_map_shift_perronMeasure_ae_eq`,
  `StationaryGenBratteli.map_shift_perronMeasure_eq_iff`,
  `StationaryGenBratteli.rnDeriv_map_shift_perronMeasure_bounds`.
- Theorem 2.20 and `\label{eq: qP = q}` (lines 982–1005; note the display typo `q P = P` on
  line 984 for `q P = q` used throughout its proof) ↔
  `StationaryGenBratteli.map_shift_stationaryMarkovMeasure_eq_iff`,
  `StationaryGenBratteli.map_shift_stationaryMarkovMeasure_eq_iff_vertexProb`.
- Proposition 2.21 (lines 1015–1032) ↔
  `StationaryGenBratteli.rnDeriv_map_shift_markovMeasure_ae_eq`,
  `StationaryGenBratteli.map_shift_markovMeasure_eq_iff`,
  `counterexample_unrepaired_shift_markov`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal NNReal

universe u v

namespace Papers.arxiv_2210_14059

/-! ### 1. Shift Preimages, Incoming Row Sums, and Cylinder Pushforwards -/

namespace StationaryGenBratteli

section PreimageAndPushforward

variable (B : StationaryGenBratteli.{u, v})

/-- The level-`1` dimension `H^{(1)}_v` equals the `ℝ≥0∞`-valued row sum of the incidence matrix
`∑' w, f_{v, w}`. -/
theorem tsum_incidence_eq_dim_one (v : B.V) :
    ∑' w : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) =
      (B.toGenBratteliDiagram.dim 1 v : ℝ≥0∞) := by
  classical
  let v' : B.toGenBratteliDiagram.V := v
  change ∑' w : B.toGenBratteliDiagram.V, (B.toGenBratteliDiagram.incidence 0 v' w : ℝ≥0∞) =
    (B.toGenBratteliDiagram.dim 1 v' : ℝ≥0∞)
  have hfin : ({w : B.toGenBratteliDiagram.V |
      B.toGenBratteliDiagram.incidence 0 v' w ≠ 0} : Set B.toGenBratteliDiagram.V).Finite :=
    B.toGenBratteliDiagram.finite_support_incidence 0 v'
  let S : Finset B.toGenBratteliDiagram.V := hfin.toFinset
  have htsum : ∑' w : B.toGenBratteliDiagram.V, (B.toGenBratteliDiagram.incidence 0 v' w : ℝ≥0∞) =
      ∑ w ∈ S, (B.toGenBratteliDiagram.incidence 0 v' w : ℝ≥0∞) :=
    tsum_eq_sum fun w hw ↦ by
      have hz : B.toGenBratteliDiagram.incidence 0 v' w = 0 :=
        not_imp_comm.1 (fun hne ↦ hfin.mem_toFinset.2 hne) hw
      simp [hz]
  have hnat : B.toGenBratteliDiagram.dim 1 v' =
      ∑ w ∈ S, B.toGenBratteliDiagram.incidence 0 v' w := by
    rw [B.toGenBratteliDiagram.dim_one_eq_inDeg v',
      ← B.toGenBratteliDiagram.finsum_incidence_eq_inDeg 0 v',
      finsum_eq_sum_of_support_subset _ fun w hw ↦ hfin.mem_toFinset.2 hw]
  rw [htsum, hnat, Nat.cast_sum]

/-- Explicit description of the `σ`-preimage fiber of a path `x`:
`σ⁻¹({x}) = {y ∈ X_B | r(y_0) = s(x_0) ∧ ∀ i, y_{i+1} = x_i}`. -/
theorem shift_preimage_singleton (x : B.toGenBratteliDiagram.PathSpace) :
    B.shift ⁻¹' {x} = {y : B.toGenBratteliDiagram.PathSpace |
      B.r (y.edge 0) = B.s (x.edge 0) ∧ ∀ i : ℕ, y.edge (i + 1) = x.edge i} := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun ⟨_, hedge⟩ ↦ GenBratteliDiagram.PathSpace.ext_edge hedge⟩
  have hedge : ∀ i : ℕ, y.edge (i + 1) = x.edge i := fun i ↦
    congrArg (fun z : B.toGenBratteliDiagram.PathSpace ↦ z.edge i) hy
  have hyt : B.r (y.edge 0) = B.s (y.edge 1) := y.tgt_eq_src 0
  exact ⟨hyt.trans (congrArg B.s (hedge 0)), hedge⟩

/-- Set cardinality `|σ⁻¹({x})| = H^{(1)}_{s(x_0)}`. -/
theorem ncard_preimage_shift (x : B.toGenBratteliDiagram.PathSpace) :
    (B.shift ⁻¹' {x}).ncard = B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) := by
  rw [← Nat.card_coe_set_eq]
  exact B.natCard_preimage_shift x

/-- The prepended cylinders `[cons e q]` indexed by incoming edges `e : inEdges 0 q.start` are
pairwise disjoint. -/
theorem pairwise_disjoint_cylinder_cons {n : ℕ} (q : B.toGenBratteliDiagram.RootPath n) :
    Pairwise (Disjoint on fun e : B.toGenBratteliDiagram.inEdges 0 q.start ↦
      B.toGenBratteliDiagram.cylinder (B.cons e.1 q e.2.symm)) := fun e₁ e₂ hne ↦
  B.toGenBratteliDiagram.cylinder_disjoint_of_ne fun hcons ↦ hne <| Subtype.ext <| by
    have h1 := B.cons_edge_zero e₁.1 q e₁.2.symm
    have h2 := B.cons_edge_zero e₂.1 q e₂.2.symm
    exact h1.symm.trans ((congrArg (fun r ↦ r.edge 0) hcons).trans h2)

/-- Evaluation of the pushforward measure `m.map B.shift` on any cylinder `[q]`:
`(m.map σ)([q]) = ∑_{e : r(e) = q.start} m([cons e q])`. -/
theorem map_shift_cylinder (m : Measure B.toGenBratteliDiagram.PathSpace) {n : ℕ}
    (q : B.toGenBratteliDiagram.RootPath n) :
    (m.map B.shift) (B.toGenBratteliDiagram.cylinder q) =
      ∑' e : B.toGenBratteliDiagram.inEdges 0 q.start,
        m (B.toGenBratteliDiagram.cylinder (B.cons e.1 q e.2.symm)) := by
  rw [Measure.map_apply B.measurable_shift (B.toGenBratteliDiagram.measurableSet_cylinder q),
    B.shift_preimage_cylinder q,
    measure_iUnion (B.pairwise_disjoint_cylinder_cons q)
      (fun _ ↦ B.toGenBratteliDiagram.measurableSet_cylinder _)]

/-- Any function factoring through `x ↦ B.s (x.edge 0)` is locally constant, hence continuous. -/
theorem continuous_comp_src_edge_zero {α : Type*} [TopologicalSpace α] (f : B.V → α) :
    Continuous (fun x : B.toGenBratteliDiagram.PathSpace ↦ f (B.s (x.edge 0))) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hev : (fun y : B.toGenBratteliDiagram.PathSpace ↦ f (B.s (y.edge 0))) =ᶠ[𝓝 x]
      fun _ ↦ f (B.s (x.edge 0)) :=
    Filter.eventuallyEq_iff_exists_mem.2
      ⟨B.toGenBratteliDiagram.vertCylinder 0 (B.s (x.edge 0)),
        (B.toGenBratteliDiagram.isClopen_vertCylinder 0 _).isOpen.mem_nhds
          (B.toGenBratteliDiagram.mem_vertCylinder_iff.2 rfl),
        fun y hy ↦ congrArg f (B.toGenBratteliDiagram.mem_vertCylinder_iff.1 hy)⟩
  exact continuousAt_const.congr hev.symm

/-- Measurability of any function factoring through `x ↦ B.s (x.edge 0)`. -/
theorem measurable_comp_src_edge_zero {β : Type*} [MeasurableSpace β] (f : B.V → β) :
    Measurable (fun x : B.toGenBratteliDiagram.PathSpace ↦ f (B.s (x.edge 0))) := fun S _ ↦ by
  have heq : (fun x : B.toGenBratteliDiagram.PathSpace ↦ f (B.s (x.edge 0))) ⁻¹' S =
      ⋃ v : {v : B.toGenBratteliDiagram.V // f v ∈ S},
        B.toGenBratteliDiagram.vertCylinder 0 v.1 := by
    ext x
    simp only [mem_preimage, mem_iUnion, GenBratteliDiagram.mem_vertCylinder_iff, Subtype.exists]
    refine ⟨fun hx ↦ ⟨B.s (x.edge 0), hx, rfl⟩, fun ⟨v, hv, hxv⟩ ↦ ?_⟩
    change B.s (x.edge 0) = v at hxv
    rwa [hxv]
  rw [heq]
  exact MeasurableSet.iUnion fun v ↦ B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v.1

end PreimageAndPushforward

/-! ### 2. Shift-Invariant Tail-Invariant Perron Measures and Bounded Row Sums -/

section PerronShiftInvariant

variable (B : StationaryGenBratteli.{u, v})

private lemma eigenvec_pos_of_reaches {t : B.V → ℝ≥0} {lam : ℝ≥0}
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞))
    {m n : ℕ} {w v : B.toGenBratteliDiagram.V}
    (hr : B.toGenBratteliDiagram.Reaches m n w v) (hv : 0 < t v) : 0 < t w := by
  have hout := (B.tsum_outEdges_eq_lam_mul_iff t lam).2 ht
  induction hr with
  | refl => exact hv
  | @step _ _ u _ e he ih =>
    apply ih
    have hle : (t (B.r e) : ℝ≥0∞) ≤ (lam : ℝ≥0∞) * (t u : ℝ≥0∞) := by
      rw [← hout u]
      exact le_tsum (fun e' : B.toGenBratteliDiagram.outEdges 0 u ↦ (t (B.r e'.1) : ℝ≥0∞)) ⟨e, he⟩
    have hpos : (0 : ℝ≥0∞) < (lam : ℝ≥0∞) * (t u : ℝ≥0∞) :=
      (ENNReal.coe_pos.2 hv).trans_le hle
    exact ENNReal.coe_pos.1 (pos_iff_ne_zero.2 fun hz ↦ by simp [hz] at hpos)

/-- On an irreducible stationary generalized Bratteli diagram, any nonzero right eigenvector `t`
of `A = F^T` for `λ > 0` is strictly positive at every vertex. -/
theorem perron_eigenvec_pos_of_isIrreducible (hirr : B.toGenBratteliDiagram.IsIrreducible)
    (t : B.V → ℝ≥0) (lam : ℝ≥0)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞))
    (hne : ∃ v₀ : B.V, 0 < t v₀) (w : B.V) : 0 < t w := by
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨m, _, hr⟩ := hirr 0 w v₀
  exact B.eigenvec_pos_of_reaches ht hr hv₀

/-- Pushforward of `B.perronMeasure` on a cylinder `[q]`:
`(μ.map σ)([q]) = (H^{(1)}_{q.start} * λ⁻¹) * μ([q])`. -/
theorem map_shift_perronMeasure_cylinder (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) {n : ℕ} (q : B.toGenBratteliDiagram.RootPath n) :
    ((B.perronMeasure t lam hlam ht).map B.shift) (B.toGenBratteliDiagram.cylinder q) =
      ((B.toGenBratteliDiagram.dim 1 q.start : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹) *
        (B.perronMeasure t lam hlam ht) (B.toGenBratteliDiagram.cylinder q) := by
  classical
  let _ : Fintype (B.toGenBratteliDiagram.inEdges 0 q.start) := Fintype.ofFinite _
  rw [B.map_shift_cylinder, tsum_fintype, B.perronMeasure_cylinder]
  have hterm : ∀ e : B.toGenBratteliDiagram.inEdges 0 q.start,
      B.perronMeasure t lam hlam ht (B.toGenBratteliDiagram.cylinder (B.cons e.1 q e.2.symm)) =
        (lam : ℝ≥0∞)⁻¹ * ((t q.target : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n) := fun e ↦ by
    rw [B.perronMeasure_cylinder]
    have htgt : (B.cons e.1 q e.2.symm).target = q.target := by
      cases n with | zero => exact e.2 | succ _ => rfl
    rw [htgt, pow_succ', div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (ENNReal.coe_pos.2 hlam).ne') (Or.inl ENNReal.coe_ne_top)]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← B.toGenBratteliDiagram.inDeg_def 0 q.start, ← B.toGenBratteliDiagram.dim_one_eq_inDeg q.start,
    nsmul_eq_mul, mul_assoc]

/-- Exact density identity for the shift pushforward of `B.perronMeasure`:
`μ.map σ = μ.withDensity (fun x ↦ H^{(1)}_{s(x_0)} * λ⁻¹)`. -/
theorem map_shift_perronMeasure_eq_withDensity (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    (B.perronMeasure t lam hlam ht).map B.shift =
      (B.perronMeasure t lam hlam ht).withDensity
        (fun x ↦ (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹) := by
  have hfin : ∀ v : B.toGenBratteliDiagram.V,
      ((B.perronMeasure t lam hlam ht).map B.shift)
        (B.toGenBratteliDiagram.vertCylinder 0 v) < ⊤ := fun v ↦ by
    rw [← B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero v,
      B.map_shift_perronMeasure_cylinder, B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero,
      B.perronMeasure_vertCylinder_zero]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.inv_lt_top.2 (ENNReal.coe_pos.2 hlam))) ENNReal.coe_lt_top
  refine B.toGenBratteliDiagram.measure_ext_of_cylinder hfin fun n q ↦ ?_
  rw [B.map_shift_perronMeasure_cylinder,
    withDensity_apply _ (B.toGenBratteliDiagram.measurableSet_cylinder q)]
  have hcongr : ∫⁻ x in B.toGenBratteliDiagram.cylinder q,
      (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹
        ∂(B.perronMeasure t lam hlam ht) =
      ∫⁻ _ in B.toGenBratteliDiagram.cylinder q,
        (B.toGenBratteliDiagram.dim 1 q.start : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹
          ∂(B.perronMeasure t lam hlam ht) := by
    refine setLIntegral_congr_fun (B.toGenBratteliDiagram.measurableSet_cylinder q) fun x hx ↦ ?_
    have hs : B.s (x.edge 0) = q.start :=
      congrArg GenBratteliDiagram.RootPath.start (GenBratteliDiagram.mem_cylinder_iff.1 hx)
    rw [hs]
  rw [hcongr, setLIntegral_const]

/-- Radon–Nikodym derivative of `μ.map σ` with respect to `μ = B.perronMeasure`:
`d(μ ∘ σ⁻¹)/dμ(x) = H^{(1)}_{s(x_0)} * λ⁻¹` `μ`-almost everywhere. -/
theorem rnDeriv_map_shift_perronMeasure_ae_eq (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    ((B.perronMeasure t lam hlam ht).map B.shift).rnDeriv (B.perronMeasure t lam hlam ht) =ᵐ[
        B.perronMeasure t lam hlam ht]
      fun x ↦ (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹ := by
  rw [B.map_shift_perronMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity _ (B.measurable_comp_src_edge_zero
    fun v ↦ (B.toGenBratteliDiagram.dim 1 v : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹)

/-- Shift-invariance criterion for a stationary Perron measure with strictly positive eigenvector:
`μ.map σ = μ` if and only if `H^{(1)}_v = λ` for every `v ∈ V`. -/
theorem map_shift_perronMeasure_eq_iff (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht_pos : ∀ v : B.V, 0 < t v)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    (B.perronMeasure t lam hlam ht).map B.shift = B.perronMeasure t lam hlam ht ↔
      ∀ v : B.V, (B.toGenBratteliDiagram.dim 1 v : ℝ≥0) = lam := by
  constructor
  · intro heq v
    let v' : B.toGenBratteliDiagram.V := v
    have hcyl := congrArg
      (fun m : Measure B.toGenBratteliDiagram.PathSpace ↦
        m (B.toGenBratteliDiagram.cylinder (GenBratteliDiagram.RootPath.nil _ v'))) heq
    rw [B.map_shift_perronMeasure_cylinder, GenBratteliDiagram.RootPath.nil_start,
      B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero,
      B.perronMeasure_vertCylinder_zero] at hcyl
    have htv0 : (t v' : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 (ht_pos v)).ne'
    have h1 : (B.toGenBratteliDiagram.dim 1 v' : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹ = 1 := by
      have hmul : ((B.toGenBratteliDiagram.dim 1 v' : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹) * (t v' : ℝ≥0∞) =
          1 * (t v' : ℝ≥0∞) := by simpa using hcyl
      exact (ENNReal.mul_left_inj htv0 ENNReal.coe_ne_top).1 hmul
    have hdim : (B.toGenBratteliDiagram.dim 1 v' : ℝ≥0∞) = (lam : ℝ≥0∞) := by
      calc (B.toGenBratteliDiagram.dim 1 v' : ℝ≥0∞)
          = ((B.toGenBratteliDiagram.dim 1 v' : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹) * (lam : ℝ≥0∞) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_pos.2 hlam).ne' ENNReal.coe_ne_top,
              mul_one]
        _ = (lam : ℝ≥0∞) := by rw [h1, one_mul]
    rw [← ENNReal.coe_natCast] at hdim
    exact ENNReal.coe_inj.1 hdim
  · intro hdim
    rw [B.map_shift_perronMeasure_eq_withDensity]
    have h1 : (fun x : B.toGenBratteliDiagram.PathSpace ↦
        (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹) = 1 := by
      ext x
      have hv : (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) = (lam : ℝ≥0∞) := by
        simpa using congrArg (fun c : ℝ≥0 ↦ (c : ℝ≥0∞)) (hdim (B.s (x.edge 0)))
      simp [hv, ENNReal.mul_inv_cancel (ENNReal.coe_pos.2 hlam).ne' ENNReal.coe_ne_top]
    rw [h1, withDensity_one]

/-- On an irreducible stationary generalized Bratteli diagram, for any nonzero right eigenvector
`t` of `A` with eigenvalue `λ > 0`, `μ.map σ = μ` iff `H^{(1)}_v = λ` for all `v ∈ V`. -/
theorem map_shift_perronMeasure_eq_iff_of_isIrreducible
    (hirr : B.toGenBratteliDiagram.IsIrreducible) (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (hne : ∃ v₀ : B.V, 0 < t v₀)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    (B.perronMeasure t lam hlam ht).map B.shift = B.perronMeasure t lam hlam ht ↔
      ∀ v : B.V, (B.toGenBratteliDiagram.dim 1 v : ℝ≥0) = lam :=
  B.map_shift_perronMeasure_eq_iff t lam hlam
    (B.perron_eigenvec_pos_of_isIrreducible hirr t lam ht hne) ht

/-- Mutual absolute continuity of `μ.map σ` and `μ` for any stationary Perron measure `μ`. -/
theorem absolutelyContinuous_map_shift_perronMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    (B.perronMeasure t lam hlam ht).map B.shift ≪ B.perronMeasure t lam hlam ht ∧
      B.perronMeasure t lam hlam ht ≪ (B.perronMeasure t lam hlam ht).map B.shift := by
  let μ := B.perronMeasure t lam hlam ht
  have hwd := B.map_shift_perronMeasure_eq_withDensity t lam hlam ht
  refine ⟨by rw [hwd]; exact withDensity_absolutelyContinuous μ _, ?_⟩
  have hle : (lam : ℝ≥0∞)⁻¹ • μ ≤ μ.map B.shift := by
    rw [hwd, ← withDensity_const]
    refine withDensity_mono (ae_of_all μ fun x ↦ ?_)
    have h1 : (1 : ℝ≥0∞) ≤ (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) :=
      Nat.one_le_cast.2 (B.toGenBratteliDiagram.dim_pos 1 _)
    simpa using mul_le_mul_of_nonneg_right h1 bot_le
  refine fun A hA ↦ ?_
  have h0 : ((lam : ℝ≥0∞)⁻¹ • μ) A = 0 := le_antisymm ((hle A).trans hA.le) bot_le
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0
  exact h0.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)

/-- Two-sided uniform Radon–Nikodym bounds when `H^{(1)}_v ≤ M` for all `v ∈ V`:
`λ⁻¹ ≤ d(μ ∘ σ⁻¹)/dμ(x) ≤ M λ⁻¹` `μ`-almost everywhere. -/
theorem rnDeriv_map_shift_perronMeasure_bounds (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) {M : ℕ}
    (hM : ∀ v : B.V, B.toGenBratteliDiagram.dim 1 v ≤ M) :
    ∀ᵐ x ∂(B.perronMeasure t lam hlam ht),
      (lam : ℝ≥0∞)⁻¹ ≤
        ((B.perronMeasure t lam hlam ht).map B.shift).rnDeriv (B.perronMeasure t lam hlam ht) x ∧
      ((B.perronMeasure t lam hlam ht).map B.shift).rnDeriv (B.perronMeasure t lam hlam ht) x ≤
        (M : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹ := by
  filter_upwards [B.rnDeriv_map_shift_perronMeasure_ae_eq t lam hlam ht] with x hx
  rw [hx]
  have h1 : (1 : ℝ≥0∞) ≤ (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) :=
    Nat.one_le_cast.2 (B.toGenBratteliDiagram.dim_pos 1 _)
  have h2 : (B.toGenBratteliDiagram.dim 1 (B.s (x.edge 0)) : ℝ≥0∞) ≤ (M : ℝ≥0∞) :=
    Nat.cast_le.2 (hM (B.s (x.edge 0)))
  exact ⟨by simpa using mul_le_mul_of_nonneg_right h1 bot_le,
    mul_le_mul_of_nonneg_right h2 bot_le⟩

end PerronShiftInvariant

end StationaryGenBratteli

/-! ### 3. Shift-Invariant Stationary Markov Measures (`q P = q`) -/

section StationaryMarkovShiftInvariant

namespace StationaryMarkovMatrix

variable {B : StationaryGenBratteli.{u, v}} (P : StationaryMarkovMatrix B)

/-- Condition `q P = q` that the initial distribution `P.q` is invariant under `P`:
`∑_{e : r(e) = w} q_{s(e)} p_{s(e), e} = q_w` for every vertex `w ∈ V`. -/
def IsShiftInvariantInit : Prop :=
  ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
    (P.q (B.s e.1) : ℝ≥0∞) * (P.prob (B.s e.1) e.1 : ℝ≥0∞) = (P.q w : ℝ≥0∞)

/-- Definitional unfolding of `StationaryMarkovMatrix.IsShiftInvariantInit`. -/
theorem isShiftInvariantInit_def :
    P.IsShiftInvariantInit = ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
      (P.q (B.s e.1) : ℝ≥0∞) * (P.prob (B.s e.1) e.1 : ℝ≥0∞) = (P.q w : ℝ≥0∞) := rfl

/-- Logical characterization of `StationaryMarkovMatrix.IsShiftInvariantInit`. -/
@[simp, grind =]
theorem isShiftInvariantInit_iff :
    P.IsShiftInvariantInit ↔ ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
      (P.q (B.s e.1) : ℝ≥0∞) * (P.prob (B.s e.1) e.1 : ℝ≥0∞) = (P.q w : ℝ≥0∞) := Iff.rfl

/-- Vertex-indexed transition matrix entry `P_{u, w} = ∑_{e : s(e) = u, r(e) = w} p_{u, e}`. -/
noncomputable def vertexProb (u w : B.V) : ℝ≥0 := by
  have _ : Finite {e : B.E // B.s e = u ∧ B.r e = w} :=
    B.toGenBratteliDiagram.instFiniteParallelEdges 0 w u
  let _ : Fintype {e : B.E // B.s e = u ∧ B.r e = w} := Fintype.ofFinite _
  exact ∑ e : {e : B.E // B.s e = u ∧ B.r e = w}, P.prob u e.1

/-- On a `0-1` stationary diagram, `P.vertexProb u w` equals `P.prob u e` for the unique edge
`e : u → w`. -/
theorem vertexProb_eq_of_isZeroOne (h01 : B.toGenBratteliDiagram.IsZeroOne)
    {u w : B.V} (e : B.E) (hs : B.s e = u) (hr : B.r e = w) :
    P.vertexProb u w = P.prob u e := by
  dsimp only [vertexProb]
  have _ : Finite {f : B.E // B.s f = u ∧ B.r f = w} :=
    B.toGenBratteliDiagram.instFiniteParallelEdges 0 w u
  let _ : Fintype {f : B.E // B.s f = u ∧ B.r f = w} := Fintype.ofFinite _
  have hinj : Injective (fun f : B.E ↦ (B.s f, B.r f)) :=
    (B.toGenBratteliDiagram.isZeroOne_iff_injective.1 h01) 0
  rw [Finset.sum_eq_single ⟨e, hs, hr⟩]
  · intro b _ hne
    exact absurd (Subtype.ext (hinj (Prod.ext (b.2.1.trans hs.symm) (b.2.2.trans hr.symm)))) hne
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `P.vertexProb u w = 0` when there is no edge from `u` to `w`. -/
theorem vertexProb_eq_zero_of_isEmpty {u w : B.V}
    (hemp : IsEmpty {e : B.E // B.s e = u ∧ B.r e = w}) :
    P.vertexProb u w = 0 := by
  dsimp only [vertexProb]
  have _ : Finite {f : B.E // B.s f = u ∧ B.r f = w} :=
    B.toGenBratteliDiagram.instFiniteParallelEdges 0 w u
  let _ : Fintype {f : B.E // B.s f = u ∧ B.r f = w} := Fintype.ofFinite _
  simp

/-- Equivalence between the incoming-edge formulation `P.IsShiftInvariantInit` and the vertex
matrix-vector equation `∑_u q_u P_{u, w} = q_w` (`q P = q`). -/
theorem isShiftInvariantInit_iff_vertexProb :
    P.IsShiftInvariantInit ↔
      ∀ w : B.V, ∑' u : B.V, (P.q u : ℝ≥0∞) * (P.vertexProb u w : ℝ≥0∞) = (P.q w : ℝ≥0∞) := by
  classical
  refine forall_congr' fun w ↦ ?_
  let hsigma : (Σ u : B.V, {e : B.E // B.s e = u ∧ B.r e = w}) ≃
      B.toGenBratteliDiagram.inEdges 0 w :=
    { toFun := fun p ↦ ⟨p.2.1, p.2.2.2⟩
      invFun := fun e ↦ ⟨B.s e.1, ⟨e.1, rfl, e.2⟩⟩
      left_inv := fun ⟨u, ⟨e, hs, hr⟩⟩ ↦ by subst hs; rfl
      right_inv := fun _ ↦ rfl }
  have hlhs : (∑' u : B.V, (P.q u : ℝ≥0∞) * (P.vertexProb u w : ℝ≥0∞)) =
      ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
        (P.q (B.s e.1) : ℝ≥0∞) * (P.prob (B.s e.1) e.1 : ℝ≥0∞) := by
    have hterm : ∀ u : B.V, (P.q u : ℝ≥0∞) * (P.vertexProb u w : ℝ≥0∞) =
        ∑' e : {e : B.E // B.s e = u ∧ B.r e = w}, (P.q u : ℝ≥0∞) * (P.prob u e.1 : ℝ≥0∞) :=
      fun u ↦ by
        dsimp only [vertexProb]
        have _ : Finite {e : B.E // B.s e = u ∧ B.r e = w} :=
          B.toGenBratteliDiagram.instFiniteParallelEdges 0 w u
        let _ : Fintype {e : B.E // B.s e = u ∧ B.r e = w} := Fintype.ofFinite _
        rw [tsum_fintype]; push_cast; rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← tsum_sigma, ← hsigma.tsum_eq]
    refine tsum_congr fun ⟨u, ⟨e, hs, hr⟩⟩ ↦ ?_
    subst hs; rfl
  rw [hlhs]

end StationaryMarkovMatrix

namespace StationaryGenBratteli

variable (B : StationaryGenBratteli.{u, v})

/-- Pushforward of a stationary Markov measure `m(P)` on a cylinder `[q]`:
`(m.map σ)([q]) = (∑_{f : r(f) = q.start} q_{s(f)} p_{s(f), f}) * ∏_{k < n} p_{s(q_k), q_k}`. -/
theorem map_shift_stationaryMarkovMeasure_cylinder (P : StationaryMarkovMatrix B) {n : ℕ}
    (q : B.toGenBratteliDiagram.RootPath n) :
    ((B.stationaryMarkovMeasure P).map B.shift) (B.toGenBratteliDiagram.cylinder q) =
      (∑' f : B.toGenBratteliDiagram.inEdges 0 q.start,
        (P.q (B.s f.1) : ℝ≥0∞) * (P.prob (B.s f.1) f.1 : ℝ≥0∞)) *
      ∏ k : Fin n, (P.prob (B.s (q.edge k)) (q.edge k) : ℝ≥0∞) := by
  rw [B.map_shift_cylinder]
  have hterm : ∀ f : B.toGenBratteliDiagram.inEdges 0 q.start,
      B.stationaryMarkovMeasure P (B.toGenBratteliDiagram.cylinder (B.cons f.1 q f.2.symm)) =
        ((P.q (B.s f.1) : ℝ≥0∞) * (P.prob (B.s f.1) f.1 : ℝ≥0∞)) *
          ∏ k : Fin n, (P.prob (B.s (q.edge k)) (q.edge k) : ℝ≥0∞) := fun f ↦ by
    let f0 : B.E := f.1
    have hf0 : q.start = B.r f0 := f.2.symm
    change B.stationaryMarkovMeasure P (B.toGenBratteliDiagram.cylinder (B.cons f0 q hf0)) = _
    rw [B.stationaryMarkovMeasure_cylinder, cons_start, Fin.prod_univ_succ]
    simp only [cons_edge_zero, cons_edge_succ, mul_assoc]
    rfl
  simp_rw [hterm, ENNReal.tsum_mul_right]

/-- Shift-invariance characterization for stationary Markov measures: `m(P)` is `σ`-invariant if
and only if `q P = q` (`P.IsShiftInvariantInit`). -/
theorem map_shift_stationaryMarkovMeasure_eq_iff (P : StationaryMarkovMatrix B) :
    (B.stationaryMarkovMeasure P).map B.shift = B.stationaryMarkovMeasure P ↔
      P.IsShiftInvariantInit := by
  constructor
  · intro heq w
    let w' : B.toGenBratteliDiagram.V := w
    have hcyl := congrArg
      (fun m : Measure B.toGenBratteliDiagram.PathSpace ↦
        m (B.toGenBratteliDiagram.cylinder (GenBratteliDiagram.RootPath.nil _ w'))) heq
    rw [B.map_shift_stationaryMarkovMeasure_cylinder, B.stationaryMarkovMeasure_cylinder,
      GenBratteliDiagram.RootPath.nil_start, Fin.prod_univ_zero, mul_one, mul_one] at hcyl
    exact hcyl
  · intro hqP
    have hfin : ∀ w : B.toGenBratteliDiagram.V,
        ((B.stationaryMarkovMeasure P).map B.shift)
          (B.toGenBratteliDiagram.vertCylinder 0 w) < ⊤ := fun w ↦ by
      rw [← B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero w,
        B.map_shift_stationaryMarkovMeasure_cylinder, GenBratteliDiagram.RootPath.nil_start,
        hqP w, Fin.prod_univ_zero, mul_one]
      exact ENNReal.coe_lt_top
    refine B.toGenBratteliDiagram.measure_ext_of_cylinder hfin fun n q ↦ ?_
    rw [B.map_shift_stationaryMarkovMeasure_cylinder, hqP q.start,
      B.stationaryMarkovMeasure_cylinder]

/-- Vertex matrix-vector form (`q P = q`) of the shift-invariance characterization for stationary
Markov measures. -/
theorem map_shift_stationaryMarkovMeasure_eq_iff_vertexProb (P : StationaryMarkovMatrix B) :
    (B.stationaryMarkovMeasure P).map B.shift = B.stationaryMarkovMeasure P ↔
      ∀ w : B.V, ∑' u : B.V, (P.q u : ℝ≥0∞) * (P.vertexProb u w : ℝ≥0∞) = (P.q w : ℝ≥0∞) :=
  (B.map_shift_stationaryMarkovMeasure_eq_iff P).trans P.isShiftInvariantInit_iff_vertexProb

end StationaryGenBratteli

end StationaryMarkovShiftInvariant

/-! ### 4. Shift-Invariant Non-Stationary Markov Measures (Repaired `i ≥ 0` Product) -/

section NonStationaryMarkovShiftInvariant

/-- Condition `q P_0 = q` on a non-stationary Markov matrix sequence `P`:
`∑_{e : r(e) = w} q_{s(e)} p^{(0)}_{s(e), e} = q_w` for every vertex `w ∈ V`. -/
def MarkovMatrixSeq.IsShiftInvariantInitZero {B : StationaryGenBratteli.{u, v}}
    (P : MarkovMatrixSeq B.toGenBratteliDiagram) : Prop :=
  ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
    (P.q (B.s e.1) : ℝ≥0∞) * (P.prob 0 (B.s e.1) e.1 : ℝ≥0∞) = (P.q w : ℝ≥0∞)

/-- Definitional unfolding of `MarkovMatrixSeq.IsShiftInvariantInitZero`. -/
theorem MarkovMatrixSeq.isShiftInvariantInitZero_def {B : StationaryGenBratteli.{u, v}}
    (P : MarkovMatrixSeq B.toGenBratteliDiagram) :
    P.IsShiftInvariantInitZero = ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
      (P.q (B.s e.1) : ℝ≥0∞) * (P.prob 0 (B.s e.1) e.1 : ℝ≥0∞) = (P.q w : ℝ≥0∞) := rfl

/-- Logical characterization of `MarkovMatrixSeq.IsShiftInvariantInitZero`. -/
@[simp, grind =]
theorem MarkovMatrixSeq.isShiftInvariantInitZero_iff {B : StationaryGenBratteli.{u, v}}
    {P : MarkovMatrixSeq B.toGenBratteliDiagram} :
    P.IsShiftInvariantInitZero ↔ ∀ w : B.V, ∑' e : B.toGenBratteliDiagram.inEdges 0 w,
      (P.q (B.s e.1) : ℝ≥0∞) * (P.prob 0 (B.s e.1) e.1 : ℝ≥0∞) = (P.q w : ℝ≥0∞) := Iff.rfl

namespace StationaryGenBratteli

variable (B : StationaryGenBratteli.{u, v})

/-- Full (`i ≥ 0`) level-`N` partial ratio product
`∏_{i=0}^{N-1} p^{(i+1)}_{s(x_i), x_i} / p^{(i)}_{s(x_i), x_i}` for `P` on `B`. -/
noncomputable def fullRatioPartialProd (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) : ℝ :=
  ∏ i ∈ Finset.range N,
    ((P.prob (i + 1) (B.s (x.edge i)) (x.edge i) : ℝ) /
      (P.prob i (B.s (x.edge i)) (x.edge i) : ℝ))

/-- Definitional unfolding of `StationaryGenBratteli.fullRatioPartialProd`. -/
theorem fullRatioPartialProd_def (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) :
    B.fullRatioPartialProd P x N =
      ∏ i ∈ Finset.range N,
        ((P.prob (i + 1) (B.s (x.edge i)) (x.edge i) : ℝ) /
          (P.prob i (B.s (x.edge i)) (x.edge i) : ℝ)) := rfl

/-- At level `0`, `B.fullRatioPartialProd P x 0 = 1`. -/
@[simp, grind =]
theorem fullRatioPartialProd_zero (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) :
    B.fullRatioPartialProd P x 0 = 1 := by simp [fullRatioPartialProd_def]

/-- Every full partial ratio product is strictly positive. -/
theorem fullRatioPartialProd_pos (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) :
    0 < B.fullRatioPartialProd P x N :=
  Finset.prod_pos fun i _ ↦ div_pos
    (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := i + 1) rfl))
    (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := i) rfl))

/-- For `N ≥ 1`, `fullRatioPartialProd` factors as the `i = 0` ratio times `tailRatioPartialProd`:
`∏_{i=0}^{N-1} = (p^{(1)}_{s(x_0), x_0} / p^{(0)}_{s(x_0), x_0}) * ∏_{i=1}^{N-1}`. -/
theorem fullRatioPartialProd_eq_mul_tailRatioPartialProd
    (P : MarkovMatrixSeq B.toGenBratteliDiagram) (x : B.toGenBratteliDiagram.PathSpace)
    {N : ℕ} (hN : 1 ≤ N) :
    B.fullRatioPartialProd P x N =
      ((P.prob 1 (B.s (x.edge 0)) (x.edge 0) : ℝ) /
        (P.prob 0 (B.s (x.edge 0)) (x.edge 0) : ℝ)) * B.tailRatioPartialProd P x N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [add_comm 1 M, fullRatioPartialProd_def, tailRatioPartialProd_def]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.prod_insert (by simp)]

/-- Pushforward of a non-stationary Markov measure `m(P)` on a cylinder `[q]`:
`(m.map σ)([q]) = (∑_{f : r(f) = q.start} q_{s(f)} p^{(0)}_{s(f), f}) * ∏_{k < n} p^{(k+1)}`. -/
theorem map_shift_markovMeasure_cylinder (P : MarkovMatrixSeq B.toGenBratteliDiagram) {n : ℕ}
    (q : B.toGenBratteliDiagram.RootPath n) :
    ((B.toGenBratteliDiagram.markovMeasure P).map B.shift) (B.toGenBratteliDiagram.cylinder q) =
      (∑' f : B.toGenBratteliDiagram.inEdges 0 q.start,
        (P.q (B.s f.1) : ℝ≥0∞) * (P.prob 0 (B.s f.1) f.1 : ℝ≥0∞)) *
      ∏ k : Fin n, (P.prob (k.1 + 1) (B.s (q.edge k)) (q.edge k) : ℝ≥0∞) := by
  rw [B.map_shift_cylinder]
  have hterm : ∀ f : B.toGenBratteliDiagram.inEdges 0 q.start,
      B.toGenBratteliDiagram.markovMeasure P
          (B.toGenBratteliDiagram.cylinder (B.cons f.1 q f.2.symm)) =
        ((P.q (B.s f.1) : ℝ≥0∞) * (P.prob 0 (B.s f.1) f.1 : ℝ≥0∞)) *
          ∏ k : Fin n, (P.prob (k.1 + 1) (B.s (q.edge k)) (q.edge k) : ℝ≥0∞) := fun f ↦ by
    let f0 : B.E := f.1
    have hf0 : q.start = B.r f0 := f.2.symm
    change B.toGenBratteliDiagram.markovMeasure P
      (B.toGenBratteliDiagram.cylinder (B.cons f0 q hf0)) = _
    rw [B.toGenBratteliDiagram.markovMeasure_cylinder, cons_start, Fin.prod_univ_succ]
    simp only [cons_edge_zero, cons_edge_succ, Fin.val_zero, Fin.val_succ, mul_assoc]
    rfl
  simp_rw [hterm, ENNReal.tsum_mul_right]

/-- Under `q P_0 = q`, the level-`N` cylinder ratio of `m` and `m.map σ` equals
`ENNReal.ofReal (B.fullRatioPartialProd P x N)` for every `x` and `N`. -/
theorem map_shift_markovMeasure_cylRatio_eq (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqP : P.IsShiftInvariantInitZero) (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ) :
    B.toGenBratteliDiagram.cylRatio (B.toGenBratteliDiagram.markovMeasure P)
        ((B.toGenBratteliDiagram.markovMeasure P).map B.shift) N x =
      ENNReal.ofReal (B.fullRatioPartialProd P x N) := by
  rw [GenBratteliDiagram.cylRatio_def, B.map_shift_markovMeasure_cylinder,
    B.toGenBratteliDiagram.markovMeasure_cylinder, hqP (x.prefixPath N).start]
  have hq_pos : (P.q (x.prefixPath N).start : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 (P.q_pos _)).ne'
  have hnum : (∏ k : Fin N, (P.prob (k.1 + 1) (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞)) =
      ((∏ k : Fin N, P.prob (k.1 + 1) (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  have hden_pos : 0 < ∏ k : Fin N, P.prob k.1 (B.s (x.edge k.1)) (x.edge k.1) :=
    Finset.prod_pos fun k _ ↦ P.prob_pos_of_eq rfl
  have hden : (∏ k : Fin N, (P.prob k.1 (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞)) =
      ((∏ k : Fin N, P.prob k.1 (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  change ((P.q (x.prefixPath N).start : ℝ≥0∞) *
      ∏ k : Fin N, (P.prob (k.1 + 1) (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞)) /
    ((P.q (x.prefixPath N).start : ℝ≥0∞) *
      ∏ k : Fin N, (P.prob k.1 (B.s (x.edge k.1)) (x.edge k.1) : ℝ≥0∞)) = _
  rw [ENNReal.mul_div_mul_left _ _ hq_pos ENNReal.coe_ne_top, hnum, hden,
    ← ENNReal.coe_div hden_pos.ne', ← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_div, NNReal.coe_prod, NNReal.coe_prod, ← Finset.prod_div_distrib,
    fullRatioPartialProd_def, ← Fin.prod_univ_eq_prod_range]

private lemma restrict_cylRatio_eq_of_pos
    {μ₁ μ₂ : Measure B.toGenBratteliDiagram.PathSpace} {v : B.toGenBratteliDiagram.V}
    {x : B.toGenBratteliDiagram.PathSpace}
    (hx : x ∈ B.toGenBratteliDiagram.vertCylinder 0 v) {N : ℕ} (hN : 1 ≤ N) :
    B.toGenBratteliDiagram.cylRatio
        (μ₁.restrict (B.toGenBratteliDiagram.vertCylinder 0 v))
        (μ₂.restrict (B.toGenBratteliDiagram.vertCylinder 0 v)) N x =
      B.toGenBratteliDiagram.cylRatio μ₁ μ₂ N x := by
  have hsub : B.toGenBratteliDiagram.cylinder (x.prefixPath N) ⊆
      B.toGenBratteliDiagram.vertCylinder 0 v := fun y hy ↦ by
    have h0 : y.edge 0 = x.edge 0 :=
      congrArg (fun r : B.toGenBratteliDiagram.RootPath N ↦ r.edge ⟨0, hN⟩)
        (GenBratteliDiagram.mem_cylinder_iff.1 hy)
    rw [GenBratteliDiagram.mem_vertCylinder_iff] at hx ⊢
    change B.s (y.edge 0) = v; rw [h0]; exact hx
  rw [GenBratteliDiagram.cylRatio_def, GenBratteliDiagram.cylRatio_def,
    Measure.restrict_apply (B.toGenBratteliDiagram.measurableSet_cylinder _),
    Measure.restrict_apply (B.toGenBratteliDiagram.measurableSet_cylinder _),
    inter_eq_left.2 hsub]

/-- Repaired Radon–Nikodym formula for the shift pushforward of a quasi-stationary Markov measure
under `q P_0 = q`: `d(m ∘ σ⁻¹)/dm(x) = lim_{N→∞} ∏_{i=0}^{N-1} (p^{(i+1)} / p^{(i)})` `m`-a.e.,
and `m.map σ` is mutually absolutely continuous with `m`. -/
theorem rnDeriv_map_shift_markovMeasure_ae_eq (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqP : P.IsShiftInvariantInitZero) (hqs : P.IsQuasiStationary) :
    ((B.toGenBratteliDiagram.markovMeasure P).map B.shift ≪
        B.toGenBratteliDiagram.markovMeasure P ∧
      B.toGenBratteliDiagram.markovMeasure P ≪
        (B.toGenBratteliDiagram.markovMeasure P).map B.shift) ∧
    ((B.toGenBratteliDiagram.markovMeasure P).map B.shift).rnDeriv
        (B.toGenBratteliDiagram.markovMeasure P) =ᵐ[B.toGenBratteliDiagram.markovMeasure P]
      fun x ↦ ENNReal.ofReal (limUnder atTop (B.fullRatioPartialProd P x)) := by
  have _ : SigmaFinite (B.toGenBratteliDiagram.markovMeasure P) :=
    B.toGenBratteliDiagram.instSigmaFiniteMarkovMeasure P
  let Rlim : B.toGenBratteliDiagram.PathSpace → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (liminf (B.fullRatioPartialProd P x) atTop)
  have hRlim_meas : Measurable Rlim :=
    ENNReal.measurable_ofReal.comp <| Measurable.liminf fun N ↦ by
      have hheq : (fun x ↦ B.fullRatioPartialProd P x N) = fun x ↦
          (B.toGenBratteliDiagram.cylRatio (B.toGenBratteliDiagram.markovMeasure P)
            ((B.toGenBratteliDiagram.markovMeasure P).map B.shift) N x).toReal := by
        ext x
        rw [B.map_shift_markovMeasure_cylRatio_eq P hqP x N,
          ENNReal.toReal_ofReal (B.fullRatioPartialProd_pos P x N).le]
      rw [hheq]
      exact (B.toGenBratteliDiagram.measurable_cylRatio _ _ N).ennreal_toReal
  have hRlim_val : ∀ x : B.toGenBratteliDiagram.PathSpace,
      Rlim x = ENNReal.ofReal (limUnder atTop (B.fullRatioPartialProd P x)) ∧
      0 < Rlim x ∧ Rlim x < ⊤ ∧
      Tendsto (fun N ↦ B.toGenBratteliDiagram.cylRatio (B.toGenBratteliDiagram.markovMeasure P)
          ((B.toGenBratteliDiagram.markovMeasure P).map B.shift) N x)
        atTop (𝓝 (Rlim x)) := fun x ↦ by
    obtain ⟨L, hL, htL⟩ := hqs x
    let c0 : ℝ := (P.prob 1 (B.s (x.edge 0)) (x.edge 0) : ℝ) /
      (P.prob 0 (B.s (x.edge 0)) (x.edge 0) : ℝ)
    have hc0 : 0 < c0 := div_pos (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := 1) rfl))
      (NNReal.coe_pos.2 (P.prob_pos_of_eq (n := 0) rfl))
    have ht_full : Tendsto (B.fullRatioPartialProd P x) atTop (𝓝 (c0 * L)) := by
      refine (htL.const_mul c0).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (B.fullRatioPartialProd_eq_mul_tailRatioPartialProd P x hN).symm
    have hEq : Rlim x = ENNReal.ofReal (c0 * L) := by
      dsimp only [Rlim]; rw [ht_full.liminf_eq]
    have ht_enn : Tendsto (fun N ↦ B.toGenBratteliDiagram.cylRatio
        (B.toGenBratteliDiagram.markovMeasure P)
        ((B.toGenBratteliDiagram.markovMeasure P).map B.shift) N x)
        atTop (𝓝 (ENNReal.ofReal (c0 * L))) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp ht_full).congr fun N ↦
        (B.map_shift_markovMeasure_cylRatio_eq P hqP x N).symm
    rw [ht_full.limUnder_eq, hEq]
    exact ⟨rfl, ENNReal.ofReal_pos.2 (mul_pos hc0 hL), ENNReal.ofReal_lt_top, ht_enn⟩
  have hwd_vert : ∀ v : B.toGenBratteliDiagram.V,
      ((B.toGenBratteliDiagram.markovMeasure P).map B.shift).restrict
          (B.toGenBratteliDiagram.vertCylinder 0 v) =
        ((B.toGenBratteliDiagram.markovMeasure P).restrict
          (B.toGenBratteliDiagram.vertCylinder 0 v)).withDensity Rlim := fun v ↦ by
    have _ : IsFiniteMeasure ((B.toGenBratteliDiagram.markovMeasure P).restrict
        (B.toGenBratteliDiagram.vertCylinder 0 v)) := ⟨by
      rw [Measure.restrict_apply_univ, B.toGenBratteliDiagram.markovMeasure_vertCylinder_zero]
      exact ENNReal.coe_lt_top⟩
    have _ : IsFiniteMeasure (((B.toGenBratteliDiagram.markovMeasure P).map B.shift).restrict
        (B.toGenBratteliDiagram.vertCylinder 0 v)) := ⟨by
      rw [Measure.restrict_apply_univ, ← B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero v,
        B.map_shift_markovMeasure_cylinder, GenBratteliDiagram.RootPath.nil_start, hqP v,
        Fin.prod_univ_zero, mul_one]
      exact ENNReal.coe_lt_top⟩
    have hv_ae : ∀ᵐ x ∂((B.toGenBratteliDiagram.markovMeasure P).restrict
          (B.toGenBratteliDiagram.vertCylinder 0 v) +
        ((B.toGenBratteliDiagram.markovMeasure P).map B.shift).restrict
          (B.toGenBratteliDiagram.vertCylinder 0 v)),
        x ∈ B.toGenBratteliDiagram.vertCylinder 0 v :=
      ae_add_measure_iff.2 ⟨ae_restrict_mem (B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v),
        ae_restrict_mem (B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v)⟩
    refine (GenBratteliDiagram.withDensity_eq_of_ae_tendsto_cylRatio hRlim_meas
      (ae_of_all _ fun x ↦ (hRlim_val x).2.1) (ae_of_all _ fun x ↦ (hRlim_val x).2.2.1) ?_).1
    filter_upwards [hv_ae] with x hxv
    refine (hRlim_val x).2.2.2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (B.restrict_cylRatio_eq_of_pos hxv hN).symm
  have hwd : (B.toGenBratteliDiagram.markovMeasure P).map B.shift =
      (B.toGenBratteliDiagram.markovMeasure P).withDensity Rlim := by
    ext A hA
    have hunion : A = ⋃ v : B.toGenBratteliDiagram.V,
        A ∩ B.toGenBratteliDiagram.vertCylinder 0 v := by
      rw [← inter_iUnion, B.toGenBratteliDiagram.iUnion_vertCylinder_eq_univ 0, inter_univ]
    have hdisj : Pairwise (Disjoint on fun v : B.toGenBratteliDiagram.V ↦
        A ∩ B.toGenBratteliDiagram.vertCylinder 0 v) := fun v₁ v₂ hne ↦
      (B.toGenBratteliDiagram.pairwise_disjoint_vertCylinder 0 hne).mono
        inter_subset_right inter_subset_right
    have hm_set : ∀ v : B.toGenBratteliDiagram.V,
        MeasurableSet (A ∩ B.toGenBratteliDiagram.vertCylinder 0 v) :=
      fun v ↦ hA.inter (B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v)
    rw [hunion, measure_iUnion hdisj hm_set, measure_iUnion hdisj hm_set]
    refine tsum_congr fun v ↦ ?_
    have hv := congrArg (fun μ ↦ μ A) (hwd_vert v)
    rw [Measure.restrict_apply hA,
      ← restrict_withDensity (B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v),
      Measure.restrict_apply hA] at hv
    exact hv
  have hac_1 : (B.toGenBratteliDiagram.markovMeasure P).map B.shift ≪
      B.toGenBratteliDiagram.markovMeasure P := by
    rw [hwd]; exact withDensity_absolutelyContinuous _ Rlim
  have hac_2 : B.toGenBratteliDiagram.markovMeasure P ≪
      (B.toGenBratteliDiagram.markovMeasure P).map B.shift := fun A hA ↦ by
    obtain ⟨U, hAU, hUm, hU0⟩ := exists_measurable_superset_of_null hA
    rw [hwd, withDensity_apply _ hUm, lintegral_eq_zero_iff hRlim_meas] at hU0
    have hfalse : ∀ᵐ _ ∂((B.toGenBratteliDiagram.markovMeasure P).restrict U), False :=
      hU0.mono fun x hx0 ↦ (hRlim_val x).2.1.ne' hx0
    have hμU : (B.toGenBratteliDiagram.markovMeasure P) U = 0 := by
      simpa [Measure.restrict_apply_univ, ae_iff] using hfalse
    exact measure_mono_null hAU hμU
  refine ⟨⟨hac_1, hac_2⟩, ?_⟩
  have hrn : ((B.toGenBratteliDiagram.markovMeasure P).map B.shift).rnDeriv
      (B.toGenBratteliDiagram.markovMeasure P) =ᵐ[B.toGenBratteliDiagram.markovMeasure P] Rlim := by
    rw [hwd]; exact Measure.rnDeriv_withDensity _ hRlim_meas
  filter_upwards [hrn] with x hx
  rw [hx, (hRlim_val x).1]

/-- Repaired shift-invariance characterization for non-stationary Markov measures: under
`q P_0 = q`, `m(P)` is `σ`-invariant if and only if the full `i ≥ 0` ratio product
`B.fullRatioPartialProd P x N = ∏_{i=0}^{N-1} (p^{(i+1)}_{s(x_i), x_i} / p^{(i)}_{s(x_i), x_i})`
converges to `1` for `m(P)`-almost every `x ∈ X_B`. -/
theorem map_shift_markovMeasure_eq_iff (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqP : P.IsShiftInvariantInitZero) :
    (B.toGenBratteliDiagram.markovMeasure P).map B.shift =
        B.toGenBratteliDiagram.markovMeasure P ↔
      ∀ᵐ x ∂(B.toGenBratteliDiagram.markovMeasure P),
        Tendsto (B.fullRatioPartialProd P x) atTop (𝓝 1) := by
  constructor
  · intro heq
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr fun N ↦ ?_
    have hcyl := B.map_shift_markovMeasure_cylRatio_eq P hqP x N
    rw [heq] at hcyl
    have hm_pos : B.toGenBratteliDiagram.markovMeasure P
        (B.toGenBratteliDiagram.cylinder (x.prefixPath N)) ≠ 0 := by
      rw [B.toGenBratteliDiagram.markovMeasure_cylinder]
      exact mul_ne_zero (ENNReal.coe_pos.2 (P.q_pos _)).ne'
        (Finset.prod_ne_zero_iff.2 fun k _ ↦
          (ENNReal.coe_pos.2 (P.prob_pos_of_eq rfl)).ne')
    have hm_top : B.toGenBratteliDiagram.markovMeasure P
        (B.toGenBratteliDiagram.cylinder (x.prefixPath N)) ≠ ⊤ :=
      (B.toGenBratteliDiagram.markovMeasure_cylinder_lt_top P _).ne
    rw [GenBratteliDiagram.cylRatio_def, ENNReal.div_self hm_pos hm_top] at hcyl
    have hreal := congrArg ENNReal.toReal hcyl
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (B.fullRatioPartialProd_pos P x N).le] at hreal
    exact hreal
  · intro hae
    have hvert : ∀ v : B.toGenBratteliDiagram.V,
        ((B.toGenBratteliDiagram.markovMeasure P).map B.shift).restrict
            (B.toGenBratteliDiagram.vertCylinder 0 v) =
          (B.toGenBratteliDiagram.markovMeasure P).restrict
            (B.toGenBratteliDiagram.vertCylinder 0 v) := fun v ↦ by
      let μ₁ := (B.toGenBratteliDiagram.markovMeasure P).restrict
        (B.toGenBratteliDiagram.vertCylinder 0 v)
      let μ₂ := ((B.toGenBratteliDiagram.markovMeasure P).map B.shift).restrict
        (B.toGenBratteliDiagram.vertCylinder 0 v)
      have hmV : (B.toGenBratteliDiagram.markovMeasure P)
          (B.toGenBratteliDiagram.vertCylinder 0 v) = P.q v :=
        B.toGenBratteliDiagram.markovMeasure_vertCylinder_zero P v
      have hmapV : ((B.toGenBratteliDiagram.markovMeasure P).map B.shift)
          (B.toGenBratteliDiagram.vertCylinder 0 v) = P.q v := by
        rw [← B.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero v,
          B.map_shift_markovMeasure_cylinder, GenBratteliDiagram.RootPath.nil_start, hqP v,
          Fin.prod_univ_zero, mul_one]
      have _ : IsFiniteMeasure μ₁ :=
        ⟨by rw [Measure.restrict_apply_univ, hmV]; exact ENNReal.coe_lt_top⟩
      have _ : IsFiniteMeasure μ₂ :=
        ⟨by rw [Measure.restrict_apply_univ, hmapV]; exact ENNReal.coe_lt_top⟩
      have htend1 : ∀ᵐ x ∂μ₁, Tendsto (fun N ↦ B.toGenBratteliDiagram.cylRatio μ₁ μ₂ N x)
          atTop (𝓝 (1 : ℝ≥0∞)) := by
        filter_upwards [ae_restrict_of_ae hae,
          ae_restrict_mem (B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v)] with x hx hxv
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
        rw [h1]
        refine ((ENNReal.continuous_ofReal.tendsto 1).comp hx).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        dsimp only [Function.comp_apply, μ₁, μ₂]
        rw [B.restrict_cylRatio_eq_of_pos hxv hN, B.map_shift_markovMeasure_cylRatio_eq P hqP x N]
      have hle : μ₁ ≤ μ₂ := by
        simpa [withDensity_one] using
          GenBratteliDiagram.withDensity_le_of_ae_tendsto_cylRatio (f := fun _ ↦ (1 : ℝ≥0∞)) htend1
      have huniv : μ₁ univ = μ₂ univ := by
        rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hmV, hmapV]
      ext A hA
      have hA_le : μ₁ A ≤ μ₂ A := hle A
      have hAc_le : μ₁ Aᶜ ≤ μ₂ Aᶜ := hle Aᶜ
      have hsum1 : μ₁ A + μ₁ Aᶜ = μ₁ univ := measure_add_measure_compl hA
      have hsum2 : μ₂ A + μ₂ Aᶜ = μ₂ univ := measure_add_measure_compl hA
      have hfinAc : μ₁ Aᶜ ≠ ⊤ := measure_ne_top μ₁ Aᶜ
      refine le_antisymm ?_ hA_le
      by_contra! hlt
      have hstrict : μ₁ A + μ₁ Aᶜ < μ₂ A + μ₂ Aᶜ :=
        ENNReal.add_lt_add_of_lt_of_le hfinAc hlt hAc_le
      exact hstrict.ne (hsum1.trans (huniv.trans hsum2.symm))
    ext A hA
    have hunion : A = ⋃ v : B.toGenBratteliDiagram.V,
        A ∩ B.toGenBratteliDiagram.vertCylinder 0 v := by
      rw [← inter_iUnion, B.toGenBratteliDiagram.iUnion_vertCylinder_eq_univ 0, inter_univ]
    have hdisj : Pairwise (Disjoint on fun v : B.toGenBratteliDiagram.V ↦
        A ∩ B.toGenBratteliDiagram.vertCylinder 0 v) := fun v₁ v₂ hne ↦
      (B.toGenBratteliDiagram.pairwise_disjoint_vertCylinder 0 hne).mono
        inter_subset_right inter_subset_right
    have hm_set : ∀ v : B.toGenBratteliDiagram.V,
        MeasurableSet (A ∩ B.toGenBratteliDiagram.vertCylinder 0 v) :=
      fun v ↦ hA.inter (B.toGenBratteliDiagram.measurableSet_vertCylinder 0 v)
    rw [hunion, measure_iUnion hdisj hm_set, measure_iUnion hdisj hm_set]
    refine tsum_congr fun v ↦ ?_
    have hv := congrArg (fun μ ↦ μ A) (hvert v)
    rwa [Measure.restrict_apply hA, Measure.restrict_apply hA] at hv

/-- Under `q P_0 = q`, `m(P)` is `σ`-invariant if and only if the full `i ≥ 0` ratio product
converges to `1` pointwise for every `x ∈ X_B`, and if and only if the transition matrices are
stationary (`P.prob n v e = P.prob 0 v e` for all `n, v, e`). -/
theorem map_shift_markovMeasure_eq_iff_stationary (P : MarkovMatrixSeq B.toGenBratteliDiagram)
    (hqP : P.IsShiftInvariantInitZero) :
    (B.toGenBratteliDiagram.markovMeasure P).map B.shift =
        B.toGenBratteliDiagram.markovMeasure P ↔
      ∀ (n : ℕ) (v : B.V) (e : B.E), P.prob n v e = P.prob 0 v e := by
  constructor
  · intro heq
    have hfull1 : ∀ (x : B.toGenBratteliDiagram.PathSpace) (N : ℕ),
        B.fullRatioPartialProd P x N = 1 := fun x N ↦ by
      have hcyl := B.map_shift_markovMeasure_cylRatio_eq P hqP x N
      rw [heq] at hcyl
      have hm_pos : B.toGenBratteliDiagram.markovMeasure P
          (B.toGenBratteliDiagram.cylinder (x.prefixPath N)) ≠ 0 := by
        rw [B.toGenBratteliDiagram.markovMeasure_cylinder]
        exact mul_ne_zero (ENNReal.coe_pos.2 (P.q_pos _)).ne'
          (Finset.prod_ne_zero_iff.2 fun k _ ↦ (ENNReal.coe_pos.2 (P.prob_pos_of_eq rfl)).ne')
      have hm_top : B.toGenBratteliDiagram.markovMeasure P
          (B.toGenBratteliDiagram.cylinder (x.prefixPath N)) ≠ ⊤ :=
        (B.toGenBratteliDiagram.markovMeasure_cylinder_lt_top P _).ne
      rw [GenBratteliDiagram.cylRatio_def, ENNReal.div_self hm_pos hm_top] at hcyl
      have hr := congrArg ENNReal.toReal hcyl
      rwa [ENNReal.toReal_one,
        ENNReal.toReal_ofReal (B.fullRatioPartialProd_pos P x N).le, eq_comm] at hr
    have hstep : ∀ (m : ℕ) (v : B.V) (e : B.E), P.prob (m + 1) v e = P.prob m v e := by
      intro m v e
      by_cases hs : B.s e = v
      · obtain ⟨p₀⟩ := B.toGenBratteliDiagram.instNonemptyFinPath m v
        have hp₀t : p₀.1.target = B.s e := p₀.2.trans hs.symm
        let p := p₀.1.snoc e hp₀t
        let x := p.extend
        have hx_edge : x.edge m = e := by
          have hpref : x.prefixPath (m + 1) = p := GenBratteliDiagram.RootPath.extend_prefixPath p
          have hm : x.edge m = (x.prefixPath (m + 1)).edge (Fin.last m) := rfl
          rw [hm, hpref]
          exact GenBratteliDiagram.RootPath.snoc_edge_last p₀.1 e hp₀t
        have hsucc := hfull1 x (m + 1)
        rw [fullRatioPartialProd_def, Finset.prod_range_succ, ← fullRatioPartialProd_def,
          hfull1 x m, one_mul, hx_edge, hs] at hsucc
        have hden : (P.prob m v e : ℝ) ≠ 0 := (NNReal.coe_pos.2 (P.prob_pos_of_eq hs)).ne'
        exact NNReal.coe_inj.1 ((div_eq_one_iff_eq hden).1 hsucc)
      · rw [P.prob_eq_zero_of_ne (n := m + 1) hs, P.prob_eq_zero_of_ne (n := m) hs]
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ m ih => intro v e; exact (hstep m v e).trans (ih v e)
  · intro hstat
    rw [B.map_shift_markovMeasure_eq_iff P hqP]
    refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr fun N ↦ ?_
    rw [fullRatioPartialProd_def]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    let ei : B.E := x.edge i
    have hp : 0 < P.prob 0 (B.s ei) ei := (P.prob_pos_iff 0 (B.s ei) ei).2 rfl
    change ((P.prob (i + 1) (B.s ei) ei : ℝ) / (P.prob i (B.s ei) ei : ℝ)) = 1
    rw [hstat (i + 1), hstat i, div_self (NNReal.coe_pos.2 hp).ne']

end StationaryGenBratteli

end NonStationaryMarkovShiftInvariant

/-! ### 5. Concrete Intended-Domain Witnesses and Counterexample to `i ≥ 1` Indexing -/

section ConcreteWitnessesAndCounterexample

private def biasedWalkInEquiv (w : ℕ) :
    biasedWalkDiagram.toGenBratteliDiagram.inEdges 0 w ≃ Bool where
  toFun e := e.1.inTag
  invFun b := match w, b with
    | 0, false => ⟨.loopZero, rfl⟩
    | 0, true => ⟨.down 0, rfl⟩
    | m + 1, false => ⟨.up m, rfl⟩
    | m + 1, true => ⟨.down (m + 1), rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    change WalkEdge.tgt e = w at he
    cases e with
    | up m => subst he; rfl
    | down m => subst he; cases m <;> rfl
    | loopZero => subst he; rfl
  right_inv b := by cases w <;> cases b <;> rfl

private def biasedWalkOutZeroEquiv (w : ℕ) :
    biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w ≃ Bool where
  toFun e := e.1.outTag
  invFun b := match w, b with
    | 0, false => ⟨.loopZero, rfl⟩
    | 0, true => ⟨.up 0, rfl⟩
    | m + 1, false => ⟨.down m, rfl⟩
    | m + 1, true => ⟨.up (m + 1), rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    change WalkEdge.src e = w at he
    cases e with
    | up m => subst he; cases m <;> rfl
    | down _ => subst he; rfl
    | loopZero => subst he; rfl
  right_inv b := by cases w <;> cases b <;> rfl

/-- Every vertex of `biasedWalkDiagram` has incoming row sum `H^{(1)}_w = 2`. -/
theorem dim_one_biasedWalkDiagram (w : biasedWalkDiagram.V) :
    biasedWalkDiagram.toGenBratteliDiagram.dim 1 w = 2 := by
  let w' : biasedWalkDiagram.toGenBratteliDiagram.V := w
  change biasedWalkDiagram.toGenBratteliDiagram.dim 1 w' = 2
  rw [biasedWalkDiagram.toGenBratteliDiagram.dim_one_eq_inDeg,
    biasedWalkDiagram.toGenBratteliDiagram.inDeg_def,
    Nat.card_congr (biasedWalkInEquiv w'), Nat.card_eq_fintype_card]
  rfl

/-- Right-eigenpair identity `A 1 = 2 · 1` on `biasedWalkDiagram`. -/
theorem biasedWalkUniformEigen :
    ∀ w : biasedWalkDiagram.V,
      ∑' v : biasedWalkDiagram.V,
        (biasedWalkDiagram.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) *
          ((1 : ℝ≥0) : ℝ≥0∞) =
        ((2 : ℝ≥0) : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) := by
  rw [← biasedWalkDiagram.tsum_outEdges_eq_lam_mul_iff (fun _ ↦ 1) 2]
  intro w
  let w' : ℕ := w
  change ∑' _ : biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w',
    ((1 : ℝ≥0) : ℝ≥0∞) = _
  rw [← Equiv.tsum_eq (biasedWalkOutZeroEquiv w').symm, tsum_fintype, Fintype.sum_bool]
  norm_num

/-- Shift-invariant non-atomic `σ`-finite Perron measure on `biasedWalkDiagram` for
`(t ≡ 1, λ = 2)`, satisfying `H^{(1)}_v = 2 = λ` at every vertex `v ∈ ℕ`. -/
noncomputable def biasedWalkUniformPerronMeasure :
    Measure biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  biasedWalkDiagram.perronMeasure (fun _ ↦ 1) 2 (by norm_num) biasedWalkUniformEigen

/-- Concrete witness for the Perron shift-invariance criterion: `biasedWalkUniformPerronMeasure`
is a `σ`-finite, non-atomic, `σ`-invariant tail-invariant Borel measure on `biasedWalkDiagram`. -/
theorem biasedWalkUniformPerronMeasure_shiftInvariant :
    NullSingletonClass biasedWalkUniformPerronMeasure ∧
    biasedWalkUniformPerronMeasure.map biasedWalkDiagram.shift =
      biasedWalkUniformPerronMeasure := by
  refine ⟨biasedWalkDiagram.nullSingletonClass_perronMeasure_of_one_lt_of_bdd _ _ _ _
    (by norm_num) ⟨1, fun _ ↦ le_rfl⟩, ?_⟩
  dsimp only [biasedWalkUniformPerronMeasure]
  rw [biasedWalkDiagram.map_shift_perronMeasure_eq_iff _ _ _ (fun _ ↦ zero_lt_one) _]
  intro v; rw [dim_one_biasedWalkDiagram]; rfl

/-- Biased level-`0` transition weight `1/3` (`outTag = true`, i.e. `.up`) and `2/3`
(`outTag = false`, i.e. `.down`/`.loopZero`) on `biasedWalkDiagram`, for which `geomInitDist`
satisfies `q P_0 = q`. -/
noncomputable def biasedWalkShiftZeroProb (w : ℕ) (e : WalkEdge) : ℝ≥0 :=
  if e.src = w then (if e.outTag then 1 / 3 else 2 / 3) else 0

private lemma biasedWalkShiftZeroProb_src (e : WalkEdge) :
    biasedWalkShiftZeroProb e.src e = if e.outTag then 1 / 3 else 2 / 3 := by
  dsimp only [biasedWalkShiftZeroProb]; exact ite_eq_left rfl

/-- Stationary Markov matrix on `biasedWalkDiagram` with `q_n = (1/2)^{n+1}` and transition rates
`1/3` up, `2/3` down/loop, satisfying `q P = q`. -/
noncomputable def biasedWalkStationaryShiftMatrix :
    StationaryMarkovMatrix biasedWalkDiagram where
  q := geomInitDist
  q_pos := geomInitDist_pos
  prob := biasedWalkShiftZeroProb
  prob_pos_iff (w : ℕ) (e : WalkEdge) := by
    change (0 < biasedWalkShiftZeroProb w e) ↔ e.src = w
    dsimp only [biasedWalkShiftZeroProb]
    split_ifs with hs ht <;> simp [hs]
  tsum_prob_eq_one (w : ℕ) := by
    rw [← Equiv.tsum_eq (biasedWalkOutZeroEquiv w).symm, tsum_fintype, Fintype.sum_bool]
    let et : WalkEdge := ((biasedWalkOutZeroEquiv w).symm true).1
    let ef : WalkEdge := ((biasedWalkOutZeroEquiv w).symm false).1
    have h1 : biasedWalkShiftZeroProb w et = 1 / 3 := by
      have hs : et.src = w := ((biasedWalkOutZeroEquiv w).symm true).2
      have ht : et.outTag = true := by dsimp [et, biasedWalkOutZeroEquiv]; cases w <;> rfl
      rw [← hs, biasedWalkShiftZeroProb_src, ht]; rfl
    have h2 : biasedWalkShiftZeroProb w ef = 2 / 3 := by
      have hs : ef.src = w := ((biasedWalkOutZeroEquiv w).symm false).2
      have ht : ef.outTag = false := by dsimp [ef, biasedWalkOutZeroEquiv]; cases w <;> rfl
      rw [← hs, biasedWalkShiftZeroProb_src, ht]; rfl
    change (biasedWalkShiftZeroProb w et : ℝ≥0∞) + (biasedWalkShiftZeroProb w ef : ℝ≥0∞) = 1
    rw [h1, h2, ← ENNReal.coe_add]
    have h3 : (1 / 3 : ℝ≥0) + 2 / 3 = 1 := by rw [← NNReal.coe_inj]; push_cast; norm_num
    rw [h3, ENNReal.coe_one]

/-- `biasedWalkStationaryShiftMatrix` satisfies `q P = q` (`IsShiftInvariantInit`). -/
theorem isShiftInvariantInit_biasedWalkStationaryShiftMatrix :
    biasedWalkStationaryShiftMatrix.IsShiftInvariantInit := by
  intro w
  let w' : ℕ := w
  change ∑' e : biasedWalkDiagram.toGenBratteliDiagram.inEdges 0 w',
      (geomInitDist (biasedWalkDiagram.s e.1) : ℝ≥0∞) *
        (biasedWalkShiftZeroProb (biasedWalkDiagram.s e.1) e.1 : ℝ≥0∞) =
    (geomInitDist w' : ℝ≥0∞)
  rw [← Equiv.tsum_eq (biasedWalkInEquiv w').symm, tsum_fintype, Fintype.sum_bool]
  match w' with
  | 0 =>
    have h1 : geomInitDist (biasedWalkDiagram.s ((biasedWalkInEquiv 0).symm true).1) *
        biasedWalkShiftZeroProb (biasedWalkDiagram.s ((biasedWalkInEquiv 0).symm true).1)
          ((biasedWalkInEquiv 0).symm true).1 = (1 / 2 : ℝ≥0) ^ 2 * (2 / 3) := rfl
    have h2 : geomInitDist (biasedWalkDiagram.s ((biasedWalkInEquiv 0).symm false).1) *
        biasedWalkShiftZeroProb (biasedWalkDiagram.s ((biasedWalkInEquiv 0).symm false).1)
          ((biasedWalkInEquiv 0).symm false).1 = (1 / 2 : ℝ≥0) ^ 1 * (2 / 3) := rfl
    have h0 : geomInitDist 0 = (1 / 2 : ℝ≥0) ^ 1 := rfl
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, h1, h2, h0, ENNReal.coe_inj,
      ← NNReal.coe_inj]
    push_cast; norm_num
  | m + 1 =>
    let et : WalkEdge := .down (m + 1)
    let ef : WalkEdge := .up m
    have h1 : geomInitDist et.src * biasedWalkShiftZeroProb et.src et =
        (1 / 2 : ℝ≥0) ^ (m + 3) * (2 / 3) := by
      have hs : et.src = m + 2 := rfl
      have ht : et.outTag = false := rfl
      rw [biasedWalkShiftZeroProb_src, ht, hs]; rfl
    have h2 : geomInitDist ef.src * biasedWalkShiftZeroProb ef.src ef =
        (1 / 2 : ℝ≥0) ^ (m + 1) * (1 / 3) := by
      have hs : ef.src = m := rfl
      have ht : ef.outTag = true := rfl
      rw [biasedWalkShiftZeroProb_src, ht, hs]; rfl
    have hm : geomInitDist (m + 1) = (1 / 2 : ℝ≥0) ^ (m + 2) := rfl
    change ((geomInitDist et.src : ℝ≥0∞) * (biasedWalkShiftZeroProb et.src et : ℝ≥0∞)) +
      ((geomInitDist ef.src : ℝ≥0∞) * (biasedWalkShiftZeroProb ef.src ef : ℝ≥0∞)) =
        (geomInitDist (m + 1) : ℝ≥0∞)
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, h1, h2, hm, ENNReal.coe_inj,
      ← NNReal.coe_inj]
    push_cast; ring

/-- Concrete non-atomic probability witness for shift-invariant stationary Markov measures:
`biasedWalkDiagram.stationaryMarkovMeasure biasedWalkStationaryShiftMatrix` is a non-atomic
`σ`-invariant Borel probability measure. -/
theorem biasedWalkStationaryShiftMeasure_shiftInvariant :
    IsProbabilityMeasure
      (biasedWalkDiagram.stationaryMarkovMeasure biasedWalkStationaryShiftMatrix) ∧
    NullSingletonClass
      (biasedWalkDiagram.stationaryMarkovMeasure biasedWalkStationaryShiftMatrix) ∧
    (biasedWalkDiagram.stationaryMarkovMeasure biasedWalkStationaryShiftMatrix).map
      biasedWalkDiagram.shift =
      biasedWalkDiagram.stationaryMarkovMeasure biasedWalkStationaryShiftMatrix := by
  have hprob : biasedWalkStationaryShiftMatrix.toMarkovMatrixSeq.IsProbInit := tsum_geomInitDist
  refine ⟨(biasedWalkDiagram.toGenBratteliDiagram.isProbabilityMeasure_markovMeasure_iff _).2 hprob,
    ?_, (biasedWalkDiagram.map_shift_stationaryMarkovMeasure_eq_iff _).2
      isShiftInvariantInit_biasedWalkStationaryShiftMatrix⟩
  refine biasedWalkDiagram.toGenBratteliDiagram.nullSingletonClass_markovMeasure_of_le
    biasedWalkStationaryShiftMatrix.toMarkovMatrixSeq (c := ((2 / 3 : ℝ≥0) : ℝ≥0∞))
    (ENNReal.coe_lt_one_iff.2 (by norm_num)) fun _ v e ↦ ?_
  rw [ENNReal.coe_le_coe]
  let v' : ℕ := v; let e' : WalkEdge := e
  change biasedWalkShiftZeroProb v' e' ≤ 2 / 3
  dsimp only [biasedWalkShiftZeroProb]
  split_ifs <;> (apply NNReal.coe_le_coe.1; push_cast; norm_num)

/-- Fair level-`n` (`n ≥ 1`) transition weight `1/2` on `biasedWalkDiagram`. -/
noncomputable def biasedWalkFairProb (w : ℕ) (e : WalkEdge) : ℝ≥0 :=
  if e.src = w then 1 / 2 else 0

private lemma biasedWalkFairProb_src (e : WalkEdge) :
    biasedWalkFairProb e.src e = 1 / 2 := by
  dsimp only [biasedWalkFairProb]; exact ite_eq_left rfl

/-- Non-stationary Markov matrix sequence on `biasedWalkDiagram` with `q = geomInitDist`,
`P_0 = biasedWalkShiftZeroProb` (so `q P_0 = q`), and `P_{n+1} = biasedWalkFairProb` (`1/2, 1/2`
for all `n ≥ 0`), providing a counterexample to the `i ≥ 1` shift-invariance criterion. -/
noncomputable def biasedWalkShiftCounterexampleSeq :
    MarkovMatrixSeq biasedWalkDiagram.toGenBratteliDiagram where
  q := geomInitDist
  q_pos := geomInitDist_pos
  prob
    | 0 => biasedWalkShiftZeroProb
    | _ + 1 => biasedWalkFairProb
  prob_pos_iff n (w : ℕ) (e : WalkEdge) := by
    cases n with
    | zero => exact biasedWalkStationaryShiftMatrix.prob_pos_iff w e
    | succ _ =>
      change (0 < biasedWalkFairProb w e) ↔ e.src = w
      dsimp only [biasedWalkFairProb]; split_ifs with hs <;> simp [hs]
  tsum_prob_eq_one n (w : ℕ) := by
    cases n with
    | zero => exact biasedWalkStationaryShiftMatrix.tsum_prob_eq_one w
    | succ m =>
      change ∑' e : biasedWalkDiagram.toGenBratteliDiagram.outEdges (m + 1) w,
        (biasedWalkFairProb w e.1 : ℝ≥0∞) = 1
      let eqv : biasedWalkDiagram.toGenBratteliDiagram.outEdges (m + 1) w ≃
          biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w := Equiv.refl _
      rw [← Equiv.tsum_eq eqv.symm, ← Equiv.tsum_eq (biasedWalkOutZeroEquiv w).symm,
        tsum_fintype, Fintype.sum_bool]
      let et : WalkEdge := ((biasedWalkOutZeroEquiv w).symm true).1
      let ef : WalkEdge := ((biasedWalkOutZeroEquiv w).symm false).1
      have h1 : biasedWalkFairProb w et = 1 / 2 := by
        have hs : et.src = w := ((biasedWalkOutZeroEquiv w).symm true).2
        rw [← hs, biasedWalkFairProb_src]
      have h2 : biasedWalkFairProb w ef = 1 / 2 := by
        have hs : ef.src = w := ((biasedWalkOutZeroEquiv w).symm false).2
        rw [← hs, biasedWalkFairProb_src]
      change (biasedWalkFairProb w et : ℝ≥0∞) + (biasedWalkFairProb w ef : ℝ≥0∞) = 1
      rw [h1, h2, ← ENNReal.coe_add]
      have hhalf : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := by rw [← NNReal.coe_inj]; push_cast; norm_num
      rw [hhalf, ENNReal.coe_one]

/-- Counterexample to the `i ≥ 1` shift-invariance criterion for non-stationary Markov measures:
on the infinite, stationary, 0-1, irreducible, aperiodic, locally compact generalized Bratteli
diagram `biasedWalkDiagram` without isolated points, the Markov measure `m` of
`biasedWalkShiftCounterexampleSeq` is a non-atomic Borel probability measure satisfying `q P_0 = q`
and `∏_{i=1}^{N-1} (p^{(i+1)}_{s(x_i), x_i} / p^{(i)}_{s(x_i), x_i}) = 1` for every `x ∈ X_B`
and every `N ∈ ℕ` (so the `i ≥ 1` infinite product equals `1` everywhere), yet
`(m.map σ)(R_{up 0}) = 1/4 ≠ 1/6 = m(R_{up 0})`, so `m` is not `σ`-invariant and
`d(m ∘ σ⁻¹)/dm` is not a.e. equal to `1`. -/
theorem counterexample_unrepaired_shift_markov :
    let m := biasedWalkDiagram.toGenBratteliDiagram.markovMeasure biasedWalkShiftCounterexampleSeq
    Infinite biasedWalkDiagram.toGenBratteliDiagram.V ∧
    biasedWalkDiagram.toGenBratteliDiagram.IsZeroOne ∧
    biasedWalkDiagram.toGenBratteliDiagram.IsIrreducible ∧
    biasedWalkDiagram.toGenBratteliDiagram.IsAperiodic ∧
    LocallyCompactSpace biasedWalkDiagram.toGenBratteliDiagram.PathSpace ∧
    (∀ x : biasedWalkDiagram.toGenBratteliDiagram.PathSpace, (𝓝[≠] x).NeBot) ∧
    IsProbabilityMeasure m ∧
    NullSingletonClass m ∧
    biasedWalkShiftCounterexampleSeq.IsShiftInvariantInitZero ∧
    biasedWalkShiftCounterexampleSeq.IsQuasiStationary ∧
    (∀ (x : biasedWalkDiagram.toGenBratteliDiagram.PathSpace) (N : ℕ),
      biasedWalkDiagram.tailRatioPartialProd biasedWalkShiftCounterexampleSeq x N = 1) ∧
    (∀ x : biasedWalkDiagram.toGenBratteliDiagram.PathSpace,
      Tendsto (biasedWalkDiagram.tailRatioPartialProd biasedWalkShiftCounterexampleSeq x)
        atTop (𝓝 1)) ∧
    m (biasedWalkDiagram.rangeEdge (.up 0)) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) ∧
    (m.map biasedWalkDiagram.shift) (biasedWalkDiagram.rangeEdge (.up 0)) =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    m.map biasedWalkDiagram.shift ≠ m ∧
    ¬ ((m.map biasedWalkDiagram.shift).rnDeriv m =ᵐ[m] 1) := by
  let P := biasedWalkShiftCounterexampleSeq
  let m := biasedWalkDiagram.toGenBratteliDiagram.markovMeasure P
  have hprob : P.IsProbInit := tsum_geomInitDist
  have hpm : IsProbabilityMeasure m :=
    (biasedWalkDiagram.toGenBratteliDiagram.isProbabilityMeasure_markovMeasure_iff P).2 hprob
  have hns : NullSingletonClass m := by
    refine biasedWalkDiagram.toGenBratteliDiagram.nullSingletonClass_markovMeasure_of_le P
      (c := ((2 / 3 : ℝ≥0) : ℝ≥0∞)) (ENNReal.coe_lt_one_iff.2 (by norm_num)) fun n v e ↦ ?_
    rw [ENNReal.coe_le_coe]
    let v' : ℕ := v; let e' : WalkEdge := e
    cases n with
    | zero =>
      change biasedWalkShiftZeroProb v' e' ≤ 2 / 3
      dsimp only [biasedWalkShiftZeroProb]
      split_ifs <;> (apply NNReal.coe_le_coe.1; push_cast; norm_num)
    | succ _ =>
      change biasedWalkFairProb v' e' ≤ 2 / 3
      dsimp only [biasedWalkFairProb]
      split_ifs <;> (apply NNReal.coe_le_coe.1; push_cast; norm_num)
  have hqP : P.IsShiftInvariantInitZero := isShiftInvariantInit_biasedWalkStationaryShiftMatrix
  have htail1 : ∀ (x : biasedWalkDiagram.toGenBratteliDiagram.PathSpace) (N : ℕ),
      biasedWalkDiagram.tailRatioPartialProd P x N = 1 := fun x N ↦ by
    rw [StationaryGenBratteli.tailRatioPartialProd_def]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.1 hi).1
    rw [add_comm 1 k]
    let ek : WalkEdge := x.edge (k + 1)
    change (biasedWalkFairProb ek.src ek : ℝ) / (biasedWalkFairProb ek.src ek : ℝ) = 1
    rw [biasedWalkFairProb_src]; norm_num
  have htend1 : ∀ x : biasedWalkDiagram.toGenBratteliDiagram.PathSpace,
      Tendsto (biasedWalkDiagram.tailRatioPartialProd P x) atTop (𝓝 1) := fun x ↦
    tendsto_const_nhds.congr fun N ↦ (htail1 x N).symm
  have hqs : P.IsQuasiStationary := fun x ↦ ⟨1, zero_lt_one, htend1 x⟩
  let q_up := biasedWalkDiagram.cons (.up 0)
    (GenBratteliDiagram.RootPath.nil biasedWalkDiagram.toGenBratteliDiagram (1 : ℕ)) rfl
  have hq0 : P.q q_up.start = (1 / 2 : ℝ≥0) ^ 1 := rfl
  have hm_up : m (biasedWalkDiagram.rangeEdge (.up 0)) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) := by
    rw [biasedWalkDiagram.rangeEdge_eq_cylinder (.up 0)]
    change m (biasedWalkDiagram.toGenBratteliDiagram.cylinder q_up) = ((1 / 6 : ℝ≥0) : ℝ≥0∞)
    rw [biasedWalkDiagram.toGenBratteliDiagram.markovMeasure_cylinder, Fin.prod_univ_one]
    have hp0 : P.prob 0 (biasedWalkDiagram.s (q_up.edge 0)) (q_up.edge 0) = 1 / 3 := rfl
    change (P.q q_up.start : ℝ≥0∞) *
      (P.prob 0 (biasedWalkDiagram.s (q_up.edge 0)) (q_up.edge 0) : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞)
    rw [hq0, hp0, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast; norm_num
  have hmap_up : (m.map biasedWalkDiagram.shift) (biasedWalkDiagram.rangeEdge (.up 0)) =
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [biasedWalkDiagram.rangeEdge_eq_cylinder (.up 0)]
    change (m.map biasedWalkDiagram.shift)
      (biasedWalkDiagram.toGenBratteliDiagram.cylinder q_up) = ((1 / 4 : ℝ≥0) : ℝ≥0∞)
    rw [biasedWalkDiagram.map_shift_markovMeasure_cylinder, hqP q_up.start, Fin.prod_univ_one]
    have hp1 : P.prob 1 (biasedWalkDiagram.s (q_up.edge 0)) (q_up.edge 0) = 1 / 2 := rfl
    change (P.q q_up.start : ℝ≥0∞) *
      (P.prob 1 (biasedWalkDiagram.s (q_up.edge 0)) (q_up.edge 0) : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞)
    rw [hq0, hp1, ← ENNReal.coe_mul, ENNReal.coe_inj, ← NNReal.coe_inj]
    push_cast; norm_num
  have hne_meas : m.map biasedWalkDiagram.shift ≠ m := fun heq ↦ by
    have h := congrArg (fun μ ↦ μ (biasedWalkDiagram.rangeEdge (.up 0))) heq
    rw [hmap_up, hm_up, ENNReal.coe_inj, ← NNReal.coe_inj] at h
    push_cast at h; norm_num at h
  have hnot_rn1 : ¬ ((m.map biasedWalkDiagram.shift).rnDeriv m =ᵐ[m] 1) := fun hrn1 ↦ by
    have hac : m.map biasedWalkDiagram.shift ≪ m :=
      (biasedWalkDiagram.rnDeriv_map_shift_markovMeasure_ae_eq P hqP hqs).1.1
    have heq : m.map biasedWalkDiagram.shift = m := by
      rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_congr_ae hrn1, withDensity_one]
    exact hne_meas heq
  exact ⟨inferInstance, biasedWalkDiagram_isZeroOne, biasedWalkDiagram_isIrreducible,
    biasedWalkDiagram_isAperiodic, locallyCompactSpace_biasedWalkDiagram,
    neBot_nhdsWithin_compl_biasedWalkDiagram, hpm, hns, hqP, hqs, htail1, htend1,
    hm_up, hmap_up, hne_meas, hnot_rn1⟩

end ConcreteWitnessesAndCounterexample

end Papers.arxiv_2210_14059
