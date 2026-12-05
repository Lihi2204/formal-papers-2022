module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Aldous, Alice Contat, Nicolas Curien,
   Olivier Hénard, "Parking on the infinite binary tree", arXiv:2205.15932,
   https://arxiv.org/abs/2205.15932, DOI: https://doi.org/10.1007/s00440-023-01189-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15932.ParkingProcess
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.Infix
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Combinatorial Decomposition of Parked Clusters and `F`-Characterization of Subcriticality

Combinatorial decomposition of the parking configuration on `𝔹` into root fully parked clusters
and empty outer-boundary subtrees, the subcritical fixed-point and flux-law equations, the
conditional cluster-size generating series given zero outgoing root flux, and the equivalence
between subcriticality and existence of a positive root of `1 = μ({0}) x 𝐅_0(x)^2` under standard
Lean axioms.

## Main declarations
* `Papers.arxiv_2205_15932.rootClusterEvent`, `mem_rootClusterEvent_iff_outerBoundary`,
  `measureReal_rootClusterEvent`, `pairwiseDisjoint_rootClusterEvent`,
  `exists_mem_fptFinset_rootClusterEvent`: root parked-cluster events, boundary-void
  characterization, product-measure law `w(t) p_∘^{|t| + 1}`, disjointness, and reconstruction.
* `Papers.arxiv_2205_15932.hasSum_fptCoeff_voidProb`,
  `visitProb_succ_eq_voidProb_mul_fptFluxSeries`, `zeroFluxClusterProb_eq_voidProb_mul_sub`,
  `mu0_mul_voidProb_mul_fptBoldZero_sq`, `eq_of_pos_of_mu0_mul_fptBoldZero_sq_eq_one`,
  `voidProb_mul_fptBoldSeries_one`, `tsum_condZeroFluxClusterSize_mul_pow`: subcritical
  fundamental equations, uniqueness of positive root, and conditional zero-flux size series.
* `Papers.arxiv_2205_15932.quadFluxSol`, `one_le_radius_fptFluxPowerSeries_of_fptBoldZero_eq`,
  `isSubcritical_of_pos_fptBoldZero_eq`, `isSubcritical_iff_exists_pos_fptBoldZero_eq`: quadratic
  catalytic branch, Vivanti–Pringsheim radius bound, stationary flux RDE domination, and the
  `𝐅_0`-characterization of subcriticality.

## Source correspondence
`ParkingBinary.tex` (arXiv:2205.15932): Introduction line 297,
Section 3.2, and Proposition 2.

## Formalization Notes
None.
-/

public section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal PowerSeries Topology
namespace Papers.arxiv_2205_15932
private abbrev Cfg := List Bool → ℕ
private abbrev DBT := DecoratedBinTree

/-! ### Root Decorated Cluster Events and Finite-Cluster Reconstruction -/

private lemma prefix_snoc_iff {w u : List Bool} {b : Bool} :
    w <+: u ++ [b] ↔ w <+: u ∨ w = u ++ [b] := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_,
    fun h ↦ h.elim (·.trans (List.prefix_append _ _)) (· ▸ List.prefix_rfl)⟩
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil] at ht; exact Or.inr ht
  | append_singleton t' _ _ =>
    rw [← List.append_assoc] at ht; exact Or.inl ⟨t', by simpa using congrArg List.dropLast ht⟩
private lemma vertices_mem_of_prefix {t : DBT} {w u : List Bool}
    (hw : w <+: u) (hu : u ∈ t.vertices) : w ∈ t.vertices := by
  rcases hw with ⟨s, rfl⟩; induction s using List.reverseRecOn with
  | nil => simpa using hu
  | append_singleton _ _ ih =>
    rw [← List.append_assoc] at hu; exact ih (DecoratedBinTree.vertices_prefix_closed hu)
/-- Event that the occupied black cluster at the root `[]` equals `t.vertices` and has car
arrivals matching `t.arrivalAt` on `t.vertices`. -/
def rootClusterEvent (t : DecoratedBinTree) : Set (List Bool → ℕ) :=
  {ω | blackCluster ω [] = (t.vertices : Set (List Bool)) ∧ ∀ u ∈ t.vertices, ω u = t.arrivalAt u}
/-- Definitional equation for `rootClusterEvent`. -/
theorem rootClusterEvent_def (t : DecoratedBinTree) :
    rootClusterEvent t = {ω | blackCluster ω [] = (t.vertices : Set (List Bool)) ∧
      ∀ u ∈ t.vertices, ω u = t.arrivalAt u} := by rfl
/-- Membership characterization for `rootClusterEvent t`. -/
@[simp, grind =] theorem mem_rootClusterEvent_iff {t : DecoratedBinTree} {ω : List Bool → ℕ} :
    ω ∈ rootClusterEvent t ↔ blackCluster ω [] = (t.vertices : Set (List Bool)) ∧
      ∀ u ∈ t.vertices, ω u = t.arrivalAt u := Iff.rfl
private lemma outerBoundary_void_of_mem_rootClusterEvent {t : DBT} {ω : Cfg}
    (hω : ω ∈ rootClusterEvent t) : (∀ u ∈ t.vertices, ω u = t.arrivalAt u) ∧
      ∀ v ∈ t.outerBoundary, parkingVisits (binShift v ω) [] = 0 := by
  rcases hω with ⟨hcl, harr⟩; refine ⟨harr, fun v hv ↦ ?_⟩
  obtain ⟨hv_not, u, b, hu, rfl⟩ := DecoratedBinTree.mem_outerBoundary_iff.mp hv
  have hu_cl : u ∈ blackCluster ω [] := hcl ▸ hu
  rw [parkingVisits_binShift, List.append_nil]; by_contra hne
  have hocc : IsOccupied ω (u ++ [b]) := by
    rw [isOccupied_def]; cases hv_eq : parkingVisits ω (u ++ [b]) with
    | top => simp
    | coe k => exact Nat.cast_le.mpr (Nat.pos_of_ne_zero fun hk ↦ hne (by simp [hv_eq, hk]))
  have hv_cl : u ++ [b] ∈ blackCluster ω [] := mem_blackCluster_nil_iff.mpr fun w hw ↦
    (prefix_snoc_iff.mp hw).elim (mem_blackCluster_nil_iff.mp hu_cl w) (· ▸ hocc)
  rw [hcl, Finset.mem_coe] at hv_cl; exact hv_not hv_cl
private lemma child_visits_and_flux {c : Bool} {o : Option DBT} {ω : Cfg}
    (ih : ∀ s ∈ o, ∀ η : Cfg, (∀ w ∈ s.vertices, η w = s.arrivalAt w) →
      (∀ v ∈ s.outerBoundary, parkingVisits (binShift v η) [] = 0) →
      ∀ w ∈ s.vertices, parkingVisits η w = (s.visitsAt w : ℕ∞))
    (ha : ∀ s ∈ o, ∀ z ∈ s.vertices, ω (c :: z) = s.arrivalAt z)
    (hb0 : o = none → parkingVisits (binShift [c] ω) [] = 0)
    (hbs : ∀ s ∈ o, ∀ v ∈ s.outerBoundary, parkingVisits (binShift (c :: v) ω) [] = 0) :
    (∀ s ∈ o, ∀ w ∈ s.vertices, parkingVisits ω (c :: w) = (s.visitsAt w : ℕ∞)) ∧
      parkingFlux ω [c] = ((o.elim 0 DecoratedBinTree.treeFlux : ℕ) : ℕ∞) := by
  have hsub : ∀ s ∈ o, ∀ w ∈ s.vertices, parkingVisits ω (c :: w) = (s.visitsAt w : ℕ∞) :=
    fun s hs w hw ↦ by
      simpa [parkingVisits_binShift] using ih s hs (binShift [c] ω)
        (fun z hz ↦ by simpa using ha s hs z hz)
        (fun v hv ↦ by simpa [← binShift_append] using hbs s hs v hv) w hw
  refine ⟨hsub, ?_⟩; cases o with
  | none =>
    have h0 := hb0 rfl; rw [parkingVisits_binShift, List.append_nil] at h0
    simp [parkingFlux_def, h0]
  | some s =>
    rw [Option.elim_some, parkingFlux_def, hsub s rfl [] (DecoratedBinTree.nil_mem_vertices s),
      DecoratedBinTree.visitsAt_nil, DecoratedBinTree.treeFlux_def, ENat.natCast_sub,
      Nat.cast_one]
@[elab_as_elim]
private lemma recOnNode {P : DBT → Prop}
    (hnode : ∀ a l r, (∀ tl ∈ l, P tl) → (∀ tr ∈ r, P tr) → P (.node a l r)) : ∀ t, P t
  | .node a l r =>
      hnode a l r
        (match l with
          | none => fun _ h ↦ by cases h
          | some tl => fun _ h ↦ by cases h; exact recOnNode hnode tl)
        (match r with
          | none => fun _ h ↦ by cases h
          | some tr => fun _ h ↦ by cases h; exact recOnNode hnode tr)
private lemma parkingVisits_eq_visitsAt_of_outerBoundary {t : DBT} {ω : Cfg}
    (harr : ∀ u ∈ t.vertices, ω u = t.arrivalAt u)
    (hbdy : ∀ v ∈ t.outerBoundary, parkingVisits (binShift v ω) [] = 0) :
    ∀ u ∈ t.vertices, parkingVisits ω u = (t.visitsAt u : ℕ∞) := by
  refine recOnNode (P := fun s ↦ ∀ η : Cfg,
    (∀ u ∈ s.vertices, η u = s.arrivalAt u) →
    (∀ v ∈ s.outerBoundary, parkingVisits (binShift v η) [] = 0) →
    ∀ u ∈ s.vertices, parkingVisits η u = (s.visitsAt u : ℕ∞))
    (fun a l r ihl ihr η ha hb u hu ↦ ?_) t ω harr hbdy
  obtain ⟨hvl, hfl⟩ := child_visits_and_flux (c := false) (o := l) (ω := η) ihl
    (fun s hs z hz ↦ by
      rcases Option.mem_def.mp hs with rfl
      simpa using ha (false :: z)
        ((DecoratedBinTree.cons_false_mem_vertices_iff a _ r z).mpr ⟨s, rfl, hz⟩))
    (fun hl ↦ hb [false]
      ((DecoratedBinTree.cons_false_mem_outerBoundary_iff a l r []).mpr (Or.inl ⟨hl, rfl⟩)))
    (fun s hs v hv ↦ hb (false :: v)
      ((DecoratedBinTree.cons_false_mem_outerBoundary_iff a l r v).mpr (Or.inr ⟨s, hs, hv⟩)))
  obtain ⟨hvr, hfr⟩ := child_visits_and_flux (c := true) (o := r) (ω := η) ihr
    (fun s hs z hz ↦ by
      rcases Option.mem_def.mp hs with rfl
      simpa using ha (true :: z)
        ((DecoratedBinTree.cons_true_mem_vertices_iff a l _ z).mpr ⟨s, rfl, hz⟩))
    (fun hr ↦ hb [true]
      ((DecoratedBinTree.cons_true_mem_outerBoundary_iff a l r []).mpr (Or.inl ⟨hr, rfl⟩)))
    (fun s hs v hv ↦ hb (true :: v)
      ((DecoratedBinTree.cons_true_mem_outerBoundary_iff a l r v).mpr (Or.inr ⟨s, hs, hv⟩)))
  cases u with
  | nil =>
    have ha0 : η [] = a := by simpa using ha [] (DecoratedBinTree.nil_mem_vertices _)
    rw [parkingVisits_eq η [], List.nil_append, List.nil_append, ha0, hfl, hfr,
      DecoratedBinTree.visitsAt_nil, DecoratedBinTree.treeVisits_node]; push_cast; rfl
  | cons b w => cases b with
    | false =>
      obtain ⟨tl, htl, hw⟩ := (DecoratedBinTree.cons_false_mem_vertices_iff a l r w).mp hu
      rcases Option.mem_def.mp htl with rfl; simpa using hvl tl rfl w hw
    | true =>
      obtain ⟨tr, htr, hw⟩ := (DecoratedBinTree.cons_true_mem_vertices_iff a l r w).mp hu
      rcases Option.mem_def.mp htr with rfl; simpa using hvr tr rfl w hw
/-- For a fully parked tree `t`, `ω ∈ rootClusterEvent t` if and only if `ω` agrees with
`t.arrivalAt` on `t.vertices` and every outer boundary vertex of `t` is empty in its shifted
subtree. -/
theorem mem_rootClusterEvent_iff_outerBoundary {t : DecoratedBinTree} (ht : t.IsFullyParked)
    {ω : List Bool → ℕ} : ω ∈ rootClusterEvent t ↔ (∀ u ∈ t.vertices, ω u = t.arrivalAt u) ∧
      ∀ v ∈ t.outerBoundary, parkingVisits (binShift v ω) [] = 0 := by
  refine ⟨outerBoundary_void_of_mem_rootClusterEvent, fun ⟨harr, hbdy⟩ ↦ ⟨?_, harr⟩⟩
  have hvis := parkingVisits_eq_visitsAt_of_outerBoundary harr hbdy
  have hpos := DecoratedBinTree.isFullyParked_iff_forall_visitsAt_pos.mp ht
  refine Subset.antisymm (fun w hw ↦ ?_) (fun u hu ↦ mem_blackCluster_nil_iff.mpr fun w hw ↦ ?_)
  · induction w using List.reverseRecOn with
    | nil => exact DecoratedBinTree.nil_mem_vertices t
    | append_singleton u b ih =>
      have hu_v : u ∈ t.vertices := ih <| mem_blackCluster_nil_iff.mpr fun z hz ↦
        mem_blackCluster_nil_iff.mp hw z (hz.trans (List.prefix_append u [b]))
      by_contra hnot
      have h0 := hbdy (u ++ [b])
        (DecoratedBinTree.mem_outerBoundary_iff.mpr ⟨hnot, u, b, hu_v, rfl⟩)
      rw [parkingVisits_binShift, List.append_nil] at h0
      have h1 := (isOccupied_def ω _).mp (mem_blackCluster_nil_iff.mp hw _ List.prefix_rfl)
      rw [h0] at h1; norm_cast at h1
  · have hw_v := vertices_mem_of_prefix hw hu
    rw [isOccupied_def, hvis w hw_v]; exact Nat.cast_le.mpr (hpos w hw_v)
/-- On `rootClusterEvent t` for a fully parked tree `t`, `parkingVisits ω []` equals
`t.treeFlux + 1`. -/
theorem parkingVisits_nil_of_mem_rootClusterEvent {t : DecoratedBinTree} (ht : t.IsFullyParked)
    {ω : List Bool → ℕ} (hω : ω ∈ rootClusterEvent t) :
    parkingVisits ω [] = ((t.treeFlux + 1 : ℕ) : ℕ∞) := by
  rcases outerBoundary_void_of_mem_rootClusterEvent hω with ⟨harr, hbdy⟩
  have h0 := parkingVisits_eq_visitsAt_of_outerBoundary harr hbdy []
    (DecoratedBinTree.nil_mem_vertices t)
  rw [h0, DecoratedBinTree.visitsAt_nil]
  have := ht.one_le_treeVisits; have := DecoratedBinTree.treeFlux_def t; congr 1; omega
/-- Every root cluster event `rootClusterEvent t` is measurable. -/
theorem measurableSet_rootClusterEvent (t : DecoratedBinTree) :
    MeasurableSet (rootClusterEvent t) := by
  have hm_cl (u : List Bool) : MeasurableSet {ω | u ∈ blackCluster ω []} := by
    rw [show {ω | u ∈ blackCluster ω []} = ⋂ w ∈ u.inits.toFinset, {ω | 1 ≤ parkingVisits ω w} by
      ext ω; simp [mem_blackCluster_nil_iff, List.mem_inits, isOccupied_def]]
    exact Finset.measurableSet_biInter _ fun w _ ↦
      measurable_parkingVisits w (MeasurableSet.of_discrete (s := Ici 1))
  rw [show rootClusterEvent t = (⋂ u : List Bool,
      if u ∈ t.vertices then {ω | u ∈ blackCluster ω []} else {ω | u ∈ blackCluster ω []}ᶜ) ∩
      ⋂ u ∈ t.vertices, {ω | ω u = t.arrivalAt u} by
    ext ω; simp only [mem_rootClusterEvent_iff, Set.ext_iff, Finset.mem_coe, mem_inter_iff,
      mem_iInter]; refine and_congr ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩ Iff.rfl
    · split_ifs with hu <;> simp [h u, hu]
    · specialize h u; by_cases hu : u ∈ t.vertices <;> simp [hu] at h <;> simp [hu, h]]
  refine (MeasurableSet.iInter fun u ↦ ?_).inter (Finset.measurableSet_biInter _ fun u _ ↦
    measurable_pi_apply u (measurableSet_singleton _))
  split_ifs <;> [exact hm_cl u; exact (hm_cl u).compl]
/-- Under `parkingMeasure μ`, the probability of `rootClusterEvent t` for a fully parked tree `t`
equals `weight μ t * (voidProb μ) ^ (t.size + 1)`. -/
theorem measureReal_rootClusterEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {t : DecoratedBinTree} (ht : t.IsFullyParked) :
    (parkingMeasure μ).real (rootClusterEvent t) = weight μ t * (voidProb μ) ^ (t.size + 1) := by
  let V := t.vertices; let B := t.outerBoundary
  let Φ : Cfg → (V → ℕ) × (B → Cfg) := fun ω ↦ (fun u : V ↦ ω u.1, fun b : B ↦ binShift b.1 ω)
  have hmΦ : Measurable Φ := (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1).prodMk
    (measurable_pi_iff.mpr fun b ↦ measurable_binShift b.1)
  have hmap := parkingMeasure_map_vertices_and_boundary (V := V) (B := B) μ
    (fun _ hb₁ _ hb₂ ↦ DecoratedBinTree.outerBoundary_prefix_free hb₁ hb₂)
    (fun _ hb _ hu ↦ DecoratedBinTree.not_prefix_vertices_of_mem_outerBoundary hb hu)
  let S₁ : Set (V → ℕ) := Set.univ.pi fun u : V ↦ {t.arrivalAt u.1}
  let S₂ : Set (B → Cfg) := Set.univ.pi fun _ : B ↦ {η | parkingVisits η [] = 0}
  have hmS₁ : MeasurableSet S₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
  have hmS₂ : MeasurableSet S₂ := MeasurableSet.univ_pi fun _ ↦
    measurable_parkingVisits [] (MeasurableSet.of_discrete (s := {(0 : ℕ∞)}))
  have hpre : rootClusterEvent t = Φ ⁻¹' (S₁ ×ˢ S₂) := by
    ext ω; rw [mem_rootClusterEvent_iff_outerBoundary ht]; simp [Φ, S₁, S₂, V, B, Subtype.forall]
  have hmeas : (parkingMeasure μ) (rootClusterEvent t) = (∏ u ∈ t.vertices, μ {t.arrivalAt u}) *
      ((parkingMeasure μ) {η | parkingVisits η [] = 0}) ^ (t.size + 1) := by
    rw [hpre, ← Measure.map_apply hmΦ (hmS₁.prod hmS₂), hmap, Measure.prod_prod, Measure.pi_pi,
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      DecoratedBinTree.card_outerBoundary]
    exact congrArg (· * _) (Finset.prod_coe_sort V fun u ↦ μ {t.arrivalAt u})
  rw [measureReal_def, hmeas, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow,
    weight_def, voidProb_def, visitProb_def, Nat.cast_zero, measureReal_def]; rfl
private lemma opt_eq_of_branch {o₁ o₂ : Option DBT}
    (ih : ∀ s₁ ∈ o₁, ∀ s₂ : DBT,
      (s₁.vertices : Set (List Bool)) = (s₂.vertices : Set (List Bool)) →
      (∀ u ∈ s₁.vertices, s₁.arrivalAt u = s₂.arrivalAt u) → s₁ = s₂)
    (hm : ∀ w, (∃ s ∈ o₁, w ∈ s.vertices) ↔ ∃ s ∈ o₂, w ∈ s.vertices)
    (ha : ∀ s₁ ∈ o₁, ∀ s₂ ∈ o₂, ∀ w ∈ s₁.vertices, s₁.arrivalAt w = s₂.arrivalAt w) :
    o₁ = o₂ := by
  cases o₁ with
  | none => cases o₂ with
    | none => rfl
    | some s₂ =>
      obtain ⟨_, hs, _⟩ := (hm []).mpr ⟨s₂, rfl, DecoratedBinTree.nil_mem_vertices s₂⟩; cases hs
  | some s₁ => cases o₂ with
    | none =>
      obtain ⟨_, hs, _⟩ := (hm []).mp ⟨s₁, rfl, DecoratedBinTree.nil_mem_vertices s₁⟩; cases hs
    | some s₂ =>
      congr 1; exact ih s₁ rfl s₂ (Set.ext fun w ↦ by simpa using hm w) (ha s₁ rfl s₂ rfl)
/-- A decorated binary tree is uniquely determined by its vertex set and its vertex arrivals. -/
theorem DecoratedBinTree.eq_of_vertices_eq_of_arrivalAt_eq {t₁ t₂ : DecoratedBinTree}
    (hvert : (t₁.vertices : Set (List Bool)) = (t₂.vertices : Set (List Bool)))
    (harr : ∀ u ∈ t₁.vertices, t₁.arrivalAt u = t₂.arrivalAt u) : t₁ = t₂ := by
  refine recOnNode (P := fun s₁ ↦ ∀ s₂ : DBT,
    (s₁.vertices : Set (List Bool)) = (s₂.vertices : Set (List Bool)) →
    (∀ u ∈ s₁.vertices, s₁.arrivalAt u = s₂.arrivalAt u) → s₁ = s₂)
    (fun a₁ l₁ r₁ ihl ihr s₂ hv ha ↦ ?_) t₁ t₂ hvert harr
  cases s₂ with | node a₂ l₂ r₂ =>
    have ha0 : a₁ = a₂ := by simpa using ha [] (DecoratedBinTree.nil_mem_vertices _)
    subst ha0
    have hmem (u : List Bool) : u ∈ (DecoratedBinTree.node a₁ l₁ r₁).vertices ↔
        u ∈ (DecoratedBinTree.node a₁ l₂ r₂).vertices := by simpa using Set.ext_iff.mp hv u
    have hl : l₁ = l₂ := opt_eq_of_branch ihl
      (fun w ↦ by rw [← DecoratedBinTree.cons_false_mem_vertices_iff a₁ l₁ r₁,
        ← DecoratedBinTree.cons_false_mem_vertices_iff a₁ l₂ r₂]; exact hmem (false :: w))
      (fun s₁ hs₁ s₂ hs₂ w hw ↦ by
        have heq := ha (false :: w)
          ((DecoratedBinTree.cons_false_mem_vertices_iff a₁ l₁ r₁ w).mpr ⟨s₁, hs₁, hw⟩)
        simpa [Option.mem_def.mp hs₁, Option.mem_def.mp hs₂] using heq)
    have hr : r₁ = r₂ := opt_eq_of_branch ihr
      (fun w ↦ by rw [← DecoratedBinTree.cons_true_mem_vertices_iff a₁ l₁ r₁,
        ← DecoratedBinTree.cons_true_mem_vertices_iff a₁ l₂ r₂]; exact hmem (true :: w))
      (fun s₁ hs₁ s₂ hs₂ w hw ↦ by
        have heq := ha (true :: w)
          ((DecoratedBinTree.cons_true_mem_vertices_iff a₁ l₁ r₁ w).mpr ⟨s₁, hs₁, hw⟩)
        simpa [Option.mem_def.mp hs₁, Option.mem_def.mp hs₂] using heq)
    rw [hl, hr]
/-- Distinct decorated binary trees define pairwise disjoint root cluster events. -/
theorem pairwiseDisjoint_rootClusterEvent :
    Pairwise fun t₁ t₂ : DecoratedBinTree ↦
      Disjoint (rootClusterEvent t₁) (rootClusterEvent t₂) :=
  fun _ t₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨hc₁, ha₁⟩ ⟨hc₂, ha₂⟩ ↦ hne <|
    DecoratedBinTree.eq_of_vertices_eq_of_arrivalAt_eq (hc₁.symm.trans hc₂) fun u hu ↦
      (ha₁ u hu).symm.trans <| ha₂ u <| by
        have h : u ∈ (_ : Set (List Bool)) := hu; rwa [← hc₁, hc₂] at h
private def buildTreeFromFinset : ℕ → Finset (List Bool) → Cfg → List Bool → DBT
  | 0, _, ω, u => .node (ω u) none none
  | m + 1, S, ω, u => .node (ω u)
      (if u ++ [false] ∈ S then some (buildTreeFromFinset m S ω (u ++ [false])) else none)
      (if u ++ [true] ∈ S then some (buildTreeFromFinset m S ω (u ++ [true])) else none)
private lemma buildTreeFromFinset_spec {m : ℕ} {S : Finset (List Bool)} {ω : Cfg} {u : List Bool}
    (hu : u ∈ S) (hclosed : ∀ w b, u ++ (w ++ [b]) ∈ S → u ++ w ∈ S)
    (hlen : ∀ w, u ++ w ∈ S → w.length ≤ m) :
    (∀ w, w ∈ (buildTreeFromFinset m S ω u).vertices ↔ u ++ w ∈ S) ∧
      ∀ w ∈ (buildTreeFromFinset m S ω u).vertices,
        (buildTreeFromFinset m S ω u).arrivalAt w = ω (u ++ w) := by
  induction m generalizing u with
  | zero =>
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · simp only [buildTreeFromFinset, DecoratedBinTree.vertices_node, Option.elim_none,
        Finset.union_empty, Finset.mem_singleton]
      exact ⟨fun h ↦ by subst h; simpa using hu,
        fun h ↦ List.length_eq_zero_iff.mp (Nat.le_zero.mp (hlen w h))⟩
    · simp only [buildTreeFromFinset, DecoratedBinTree.vertices_node, Option.elim_none,
        Finset.union_empty, Finset.mem_singleton] at hw; subst hw; simp [buildTreeFromFinset]
  | succ m ih =>
    have hdesc (c : Bool) (w : List Bool) : u ++ (c :: w) ∈ S → u ++ [c] ∈ S := by
      induction w using List.reverseRecOn with
      | nil => exact id
      | append_singleton w' b ihw => intro h; exact ihw (hclosed (c :: w') b (by simpa using h))
    have hstep (c : Bool) (hc : u ++ [c] ∈ S) :
        (∀ w, w ∈ (buildTreeFromFinset m S ω (u ++ [c])).vertices ↔ u ++ (c :: w) ∈ S) ∧
        ∀ w ∈ (buildTreeFromFinset m S ω (u ++ [c])).vertices,
          (buildTreeFromFinset m S ω (u ++ [c])).arrivalAt w = ω (u ++ (c :: w)) := by
      simpa [List.append_assoc] using ih hc
        (fun w b h ↦ by
          have h' : u ++ ((c :: w) ++ [b]) ∈ S := by simpa [List.append_assoc] using h
          simpa [List.append_assoc] using hclosed (c :: w) b h')
        (fun w h ↦ by simpa using hlen (c :: w) (by simpa [List.append_assoc] using h))
    refine ⟨fun | [] => by simp [buildTreeFromFinset, hu] | c :: w' => ?_,
      fun | [], _ => by simp [buildTreeFromFinset] | c :: w', hw => ?_⟩
    · cases c <;> [rw [buildTreeFromFinset, DecoratedBinTree.cons_false_mem_vertices_iff];
        rw [buildTreeFromFinset, DecoratedBinTree.cons_true_mem_vertices_iff]]
      · by_cases hc : u ++ [false] ∈ S <;> [simp [hc, (hstep false hc).1 w'];
          exact ⟨fun ⟨_, h1, _⟩ ↦ by simp [hc] at h1, fun h ↦ (hc (hdesc false w' h)).elim⟩]
      · by_cases hc : u ++ [true] ∈ S <;> [simp [hc, (hstep true hc).1 w'];
          exact ⟨fun ⟨_, h1, _⟩ ↦ by simp [hc] at h1, fun h ↦ (hc (hdesc true w' h)).elim⟩]
    · cases c <;> [rw [buildTreeFromFinset, DecoratedBinTree.cons_false_mem_vertices_iff] at hw;
        rw [buildTreeFromFinset, DecoratedBinTree.cons_true_mem_vertices_iff] at hw]
      · by_cases hc : u ++ [false] ∈ S <;> [skip; simp [hc] at hw]
        simp only [hc, ↓reduceIte, Option.mem_def, Option.some.injEq] at hw
        obtain ⟨_, rfl, hw'⟩ := hw
        simpa [buildTreeFromFinset, hc] using (hstep false hc).2 w' hw'
      · by_cases hc : u ++ [true] ∈ S <;> [skip; simp [hc] at hw]
        simp only [hc, ↓reduceIte, Option.mem_def, Option.some.injEq] at hw
        obtain ⟨_, rfl, hw'⟩ := hw
        simpa [buildTreeFromFinset, hc] using (hstep true hc).2 w' hw'
/-- Any configuration whose root black cluster is finite and has `k + 1` root visits belongs to
`rootClusterEvent t` for a fully parked tree `t ∈ fptFinset n k` of positive size `n`. -/
theorem exists_mem_fptFinset_rootClusterEvent {ω : List Bool → ℕ} {k : ℕ}
    (hfin : (blackCluster ω []).Finite) (hvis : parkingVisits ω [] = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ n ≥ 1, ∃ t ∈ fptFinset n k, ω ∈ rootClusterEvent t := by
  let S := hfin.toFinset
  have hnil : [] ∈ S := by
    rw [Set.Finite.mem_toFinset, mem_blackCluster_nil_iff]
    intro w hw; obtain rfl : w = [] := by simpa using hw
    rw [isOccupied_def, hvis]; exact Nat.cast_le.mpr (by omega)
  have hclosed (w : List Bool) (b : Bool) (h : [] ++ (w ++ [b]) ∈ S) : [] ++ w ∈ S := by
    rw [List.nil_append, Set.Finite.mem_toFinset] at h ⊢
    exact mem_blackCluster_nil_iff.mpr fun z hz ↦
      mem_blackCluster_nil_iff.mp h z (hz.trans (List.prefix_append w [b]))
  let t := buildTreeFromFinset (S.sup List.length) S ω []
  obtain ⟨hvert, harr⟩ := buildTreeFromFinset_spec hnil hclosed fun w hw ↦
    Finset.le_sup (f := List.length) (by simpa using hw)
  have hmem : ω ∈ rootClusterEvent t := ⟨Set.ext fun w ↦ by
    rw [Finset.mem_coe, hvert w, List.nil_append, Set.Finite.mem_toFinset],
    fun u hu ↦ (harr u hu).symm⟩
  rcases outerBoundary_void_of_mem_rootClusterEvent hmem with ⟨ha, hb⟩
  have hv_eq := parkingVisits_eq_visitsAt_of_outerBoundary ha hb
  have hfp : t.IsFullyParked := DecoratedBinTree.isFullyParked_iff_forall_visitsAt_pos.mpr
    fun u hu ↦ Nat.cast_le.mp <| by
      rw [← hv_eq u hu]; exact (isOccupied_def ω u).mp
        (mem_blackCluster_nil_iff.mp (hmem.1.symm ▸ hu) u List.prefix_rfl)
  have hfl : t.treeFlux = k := by
    have hroot := hv_eq [] (DecoratedBinTree.nil_mem_vertices t)
    rw [hvis, DecoratedBinTree.visitsAt_nil] at hroot
    have htv : t.treeVisits = k + 1 := (Nat.cast_injective (R := ℕ∞) hroot).symm
    rw [DecoratedBinTree.treeFlux_def, htv]; omega
  exact ⟨t.size, t.size_pos, t, mem_fptFinset_iff.mpr ⟨hfp, rfl, hfl⟩, hmem⟩

/-! ### Subcritical Fundamental Equations and Conditional Cluster-Size Series -/

/-- Under subcriticality and `μ({0}) + μ({1}) < 1`, decomposing the finite root black cluster by
its vertex count expresses `visitProb μ (k + 1)` as a power series in `voidProb μ`. -/
theorem hasSum_fptCoeff_voidProb {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ fptCoeff μ n k * (voidProb μ) ^ (n + 1)) (visitProb μ (k + 1)) := by
  let P := parkingMeasure μ; let E : Set Cfg := {ω | parkingVisits ω [] = ((k + 1 : ℕ) : ℕ∞)}
  let U : ℕ → Set Cfg := fun n ↦ ⋃ t ∈ fptFinset n k, rootClusterEvent t
  have hmU (n : ℕ) : MeasurableSet (U n) :=
    Finset.measurableSet_biUnion _ fun t _ ↦ measurableSet_rootClusterEvent t
  have hdisjU : Pairwise fun m n : ℕ ↦ Disjoint (U m) (U n) := fun m n hmn ↦
    Set.disjoint_left.mpr fun _ hωm hωn ↦ by
      rcases mem_iUnion₂.mp hωm with ⟨t₁, ht₁, h₁⟩; rcases mem_iUnion₂.mp hωn with ⟨t₂, ht₂, h₂⟩
      refine Set.disjoint_left.mp (pairwiseDisjoint_rootClusterEvent fun hEq ↦ hmn ?_) h₁ h₂
      rw [← (mem_fptFinset_iff.mp ht₁).2.1, ← (mem_fptFinset_iff.mp ht₂).2.1, hEq]
  have hU_sub : (⋃ n : ℕ, U n) ⊆ E := fun ω hω ↦ by
    rcases mem_iUnion.mp hω with ⟨_, hn⟩; rcases mem_iUnion₂.mp hn with ⟨t, ht, hωt⟩
    obtain ⟨hfp, _, hfl⟩ := mem_fptFinset_iff.mp ht
    change parkingVisits ω [] = ((k + 1 : ℕ) : ℕ∞)
    rw [parkingVisits_nil_of_mem_rootClusterEvent hfp hωt, hfl]
  have hdiff_null : P (E \ ⋃ n : ℕ, U n) = 0 :=
    measure_mono_null (t := {ω | ¬∀ u, (blackCluster ω u).Finite})
      (fun ω ⟨hE, hnot⟩ hall ↦ hnot <|
        let ⟨n, _, t, ht, hωt⟩ := exists_mem_fptFinset_rootClusterEvent (hall []) hE
        mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨t, ht, hωt⟩⟩)
      (ae_iff.mp (no_infinite_black_cluster hμ hsub))
  have hPE : P E = ∑' n : ℕ, P (U n) := by
    have hle : P E ≤ P (⋃ n : ℕ, U n) :=
      ((measure_mono (s := E) (t := (⋃ n, U n) ∪ (E \ ⋃ n, U n)) fun ω hω ↦
        (Classical.em (ω ∈ ⋃ n, U n)).imp_right fun hn ↦ ⟨hω, hn⟩).trans
        (measure_union_le _ _)).trans_eq (by rw [hdiff_null, add_zero])
    rw [le_antisymm hle (measure_mono hU_sub), measure_iUnion hdisjU hmU]
  have hs := ENNReal.hasSum_toReal (hPE ▸ measure_ne_top P E)
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P _, ← hPE, ← measureReal_def,
    ← visitProb_def] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [← measureReal_def, measureReal_biUnion_finset
    (fun _ _ _ _ hne ↦ pairwiseDisjoint_rootClusterEvent hne)
    (fun t _ ↦ measurableSet_rootClusterEvent t), Finset.sum_congr rfl fun t ht ↦ by
      obtain ⟨hfp, hsz, _⟩ := mem_fptFinset_iff.mp ht
      rw [measureReal_rootClusterEvent μ hfp, hsz],
    ← Finset.sum_mul, fptCoeff_def]
/-- Under subcriticality and `μ({0}) + μ({1}) < 1`, the `k`-th flux slice `fptFluxSeries` is
summable at `voidProb μ`. -/
theorem summable_fptBoldCoeff_voidProb {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) (k : ℕ) :
    Summable fun n : ℕ ↦ fptBoldCoeff μ n k * (voidProb μ) ^ n := by
  have hp0 := voidProb_pos_of_isSubcritical hμ hsub
  have hc : Summable fun n : ℕ ↦ fptCoeff μ n k * (voidProb μ) ^ n :=
    ((hasSum_fptCoeff_voidProb hμ hsub k).summable.mul_left (voidProb μ)⁻¹).congr fun n ↦ by
      rw [pow_succ']; field_simp [hp0.ne']
  rw [← summable_nat_add_iff 1] at hc ⊢; exact hc.congr fun n ↦ by simp
/-- Root visit probability formula for `visitProb μ (k + 1)` in terms of
`fptFluxSeries μ (voidProb μ) k` under subcriticality. -/
theorem visitProb_succ_eq_voidProb_mul_fptFluxSeries {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) (k : ℕ) :
    visitProb μ (k + 1) =
      voidProb μ * (fptFluxSeries μ (voidProb μ) k - if k = 0 then 1 else 0) := by
  have hs := summable_fptBoldCoeff_voidProb hμ hsub k
  have hc := hasSum_fptCoeff_voidProb hμ hsub k
  rw [← hc.tsum_eq, fptFluxSeries_def, hs.tsum_eq_zero_add, hc.summable.tsum_eq_zero_add]
  have htail : (∑' n : ℕ, fptCoeff μ (n + 1) k * (voidProb μ) ^ (n + 1 + 1)) =
      voidProb μ * ∑' n : ℕ, fptBoldCoeff μ (n + 1) k * (voidProb μ) ^ (n + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [fptBoldCoeff_succ, pow_succ']; ring
  cases k <;> simp [htail]
/-- For positive root flux `k + 1`, `visitProb μ (k + 2)` equals
`voidProb μ * fptFluxSeries μ (voidProb μ) (k + 1)`. -/
theorem visitProb_add_two_eq_voidProb_mul_fptFluxSeries {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) (k : ℕ) :
    visitProb μ (k + 2) = voidProb μ * fptFluxSeries μ (voidProb μ) (k + 1) := by
  simpa using visitProb_succ_eq_voidProb_mul_fptFluxSeries hμ hsub (k + 1)
/-- Subcritical fixed-point identity `p_• = p_∘ (𝐅_0(p_∘) - 1)` for the zero-flux root cluster
probability. -/
theorem zeroFluxClusterProb_eq_voidProb_mul_sub {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    zeroFluxClusterProb μ = voidProb μ * (fptBoldZero μ (voidProb μ) - 1) := by
  rw [zeroFluxClusterProb_def, visitProb_succ_eq_voidProb_mul_fptFluxSeries hμ hsub 0,
    fptFluxSeries_zero]; simp
/-- Subcritical sum identity `p_∘ + p_• = p_∘ 𝐅_0(p_∘)`. -/
theorem voidProb_add_zeroFluxClusterProb_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    voidProb μ + zeroFluxClusterProb μ = voidProb μ * fptBoldZero μ (voidProb μ) := by
  rw [zeroFluxClusterProb_eq_voidProb_mul_sub hμ hsub]; ring
/-- In the subcritical regime with `μ({0}) + μ({1}) < 1`, empty arrivals occur with strictly
positive probability `μ({0}) > 0`. -/
theorem mu0_pos_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) : 0 < μ.real {0} := by
  have hp0 := voidProb_pos_of_isSubcritical hμ hsub; have heq := voidProb_eq_mu0_mul_sq μ
  exact lt_of_le_of_ne measureReal_nonneg fun h0 ↦ by rw [← h0, zero_mul] at heq; linarith
/-- Fundamental equation `μ({0}) * p_∘ * 𝐅_0(p_∘)^2 = 1` for `voidProb μ` in the subcritical
regime. -/
theorem mu0_mul_voidProb_mul_fptBoldZero_sq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    μ.real {0} * voidProb μ * (fptBoldZero μ (voidProb μ)) ^ 2 = 1 := by
  have hp0 := voidProb_pos_of_isSubcritical hμ hsub; have heq := voidProb_eq_mu0_mul_sq μ
  rw [voidProb_add_zeroFluxClusterProb_eq hμ hsub] at heq
  exact mul_left_cancel₀ hp0.ne' (by linarith)
/-- Subcritical relation `p_• = √(p_∘ / μ({0})) - p_∘` expressing `zeroFluxClusterProb μ` in terms
of `voidProb μ` and `μ({0})`. -/
theorem zeroFluxClusterProb_eq_sqrt_div_sub {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    zeroFluxClusterProb μ = Real.sqrt (voidProb μ / μ.real {0}) - voidProb μ := by
  have hμ0 := mu0_pos_of_isSubcritical hμ hsub
  have hnn : 0 ≤ voidProb μ + zeroFluxClusterProb μ := by
    rw [voidProb_def, zeroFluxClusterProb_def, visitProb_def, visitProb_def]
    exact add_nonneg measureReal_nonneg measureReal_nonneg
  have hsq : (voidProb μ + zeroFluxClusterProb μ) ^ 2 = voidProb μ / μ.real {0} := by
    rw [eq_div_iff hμ0.ne']; linarith [voidProb_eq_mu0_mul_sq μ]
  have hrt := congrArg Real.sqrt hsq; rw [Real.sqrt_sq hnn] at hrt; linarith
private lemma summable_and_mu0_pos_of_fptBoldZero_eq {μ : Measure ℕ} {x : ℝ}
    (hx : 0 < x) (heq : 1 = μ.real {0} * x * (fptBoldZero μ x) ^ 2) :
    0 < μ.real {0} ∧ Summable (fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n) ∧ 1 ≤ fptBoldZero μ x := by
  have hμ0 : 0 < μ.real {0} := lt_of_le_of_ne measureReal_nonneg fun h0 ↦ by
    rw [← h0, zero_mul, zero_mul] at heq; norm_num at heq
  have hs : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * x ^ n := by
    by_contra hns
    rw [fptBoldZero_eq_tsum, tsum_eq_zero_of_not_summable hns] at heq; norm_num at heq
  refine ⟨hμ0, hs, ?_⟩; rw [fptBoldZero_eq_tsum]
  simpa using hs.le_tsum 0 fun n _ ↦ mul_nonneg (fptBoldCoeff_nonneg μ n 0) (pow_nonneg hx.le n)
/-- The equation `1 = μ({0}) * x * 𝐅_0(x)^2` admits at most one positive real solution `x > 0`. -/
theorem eq_of_pos_of_mu0_mul_fptBoldZero_sq_eq_one {μ : Measure ℕ} {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (h₁ : 1 = μ.real {0} * x₁ * (fptBoldZero μ x₁) ^ 2)
    (h₂ : 1 = μ.real {0} * x₂ * (fptBoldZero μ x₂) ^ 2) : x₁ = x₂ := by
  have hlt_absurd : ∀ {a b : ℝ}, 0 < a → a < b → 1 = μ.real {0} * a * (fptBoldZero μ a) ^ 2 →
      1 = μ.real {0} * b * (fptBoldZero μ b) ^ 2 → False := fun {a b} ha hab eq_a eq_b ↦ by
    obtain ⟨hμ0, hsa, h1a⟩ := summable_and_mu0_pos_of_fptBoldZero_eq ha eq_a
    obtain ⟨_, hsb, _⟩ := summable_and_mu0_pos_of_fptBoldZero_eq (ha.trans hab) eq_b
    have hle : fptBoldZero μ a ≤ fptBoldZero μ b := by
      rw [fptBoldZero_eq_tsum, fptBoldZero_eq_tsum]
      exact hsa.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le hab.le n) (fptBoldCoeff_nonneg μ n 0)) hsb
    have hsq_le : (fptBoldZero μ a) ^ 2 ≤ (fptBoldZero μ b) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hle 2
    have hlt1 : μ.real {0} * a * (fptBoldZero μ a) ^ 2 <
        μ.real {0} * b * (fptBoldZero μ a) ^ 2 := by
      nlinarith [mul_pos hμ0 (by positivity : 0 < (fptBoldZero μ a) ^ 2)]
    have hle2 : μ.real {0} * b * (fptBoldZero μ a) ^ 2 ≤ μ.real {0} * b * (fptBoldZero μ b) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by have := ha.trans hab; positivity)
    linarith
  exact (lt_trichotomy x₁ x₂).resolve_left (fun h ↦ hlt_absurd hx₁ h h₁ h₂) |>.resolve_right
    fun h ↦ hlt_absurd hx₂ h h₂ h₁
/-- In the subcritical regime with `μ({0}) + μ({1}) < 1`, any positive root of
`1 = μ({0}) * x * 𝐅_0(x)^2` equals `voidProb μ`. -/
theorem eq_voidProb_of_mu0_mul_fptBoldZero_sq_eq_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) {x : ℝ} (hx : 0 < x)
    (hx_eq : 1 = μ.real {0} * x * (fptBoldZero μ x) ^ 2) : x = voidProb μ :=
  eq_of_pos_of_mu0_mul_fptBoldZero_sq_eq_one hx (voidProb_pos_of_isSubcritical hμ hsub) hx_eq
    (mu0_mul_voidProb_mul_fptBoldZero_sq hμ hsub).symm
/-- Total mass identity `p_∘ 𝐅(p_∘, 1) = 1` obtained by summing the root visit probabilities in
the subcritical regime. -/
theorem voidProb_mul_fptBoldSeries_one {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    voidProb μ * fptBoldSeries μ (voidProb μ) 1 = 1 := by
  let x := voidProb μ; have hx : 0 < x := voidProb_pos_of_isSubcritical hμ hsub
  have hv := hasSum_visitProb_of_isSubcritical hsub
  have hv_shift : Summable fun p : ℕ ↦ visitProb μ (p + 1) :=
    (summable_nat_add_iff 1).mpr hv.summable
  have htsum_shift : ∑' p : ℕ, visitProb μ (p + 1) = 1 - x := by
    have h0 := hv.tsum_eq; rw [hv.summable.tsum_eq_zero_add, ← voidProb_def] at h0; linarith
  have hinner := hasSum_fptCoeff_voidProb hμ hsub
  have hg'_sum : Summable (Function.uncurry fun p n : ℕ ↦ fptCoeff μ n p * x ^ (n + 1)) :=
    (summable_prod_of_nonneg fun pn ↦
      mul_nonneg (fptCoeff_nonneg μ pn.2 pn.1) (pow_nonneg hx.le _)).mpr
      ⟨fun p ↦ (hinner p).summable, hv_shift.congr fun p ↦ ((hinner p).tsum_eq).symm⟩
  have hcomm : ∑' n : ℕ, ∑' p : ℕ, fptCoeff μ n p * x ^ (n + 1) = 1 - x := by
    rw [Summable.tsum_comm hg'_sum, tsum_congr fun p ↦ (hinner p).tsum_eq, htsum_shift]
  have hxF : x * fptSeries μ x 1 = 1 - x := by
    rw [fptSeries_def, ← tsum_mul_left, ← hcomm]; refine tsum_congr fun n ↦ ?_
    rw [← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by rw [one_pow, mul_one, pow_succ']; ring
  rw [fptBoldSeries_def]; change x * (1 + fptSeries μ x 1) = 1; linarith
private def chainTree (a : ℕ) : ℕ → DBT
  | 0 => .node a none none
  | j + 1 => .node 0 (some (chainTree a j)) none
private lemma chainTree_props (μ : Measure ℕ) (k : ℕ) :
    ∀ j ≤ k, (chainTree (k + 1) j).IsFullyParked ∧ (chainTree (k + 1) j).size = j + 1 ∧
      (chainTree (k + 1) j).treeFlux = k - j ∧
      weight μ (chainTree (k + 1) j) = (μ.real {0}) ^ j * μ.real {k + 1} := by
  intro j; induction j with
  | zero => intro _; simp [chainTree]
  | succ j ih =>
    intro hjk; obtain ⟨hfp, hsz, hfl, hw⟩ := ih (by omega)
    refine ⟨by simp [chainTree, hfp, hfl]; omega, by simp [chainTree, hsz]; omega,
      by simp [chainTree, hfl]; omega, by simp [chainTree, hw, pow_succ']; ring⟩
/-- Under subcriticality and `μ({0}) + μ({1}) < 1`, the root is parked with zero outgoing flux
with strictly positive probability `zeroFluxClusterProb μ > 0`. -/
theorem zeroFluxClusterProb_pos_of_isSubcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) :
    0 < zeroFluxClusterProb μ := by
  have hp0 := voidProb_pos_of_isSubcritical hμ hsub; have hμ0 := mu0_pos_of_isSubcritical hμ hsub
  obtain ⟨m, hm2, hμm⟩ : ∃ m ≥ 2, 0 < μ.real {m} := by
    by_contra! hall; have h1 := pgfVal_one μ; rw [pgfVal_eq_tsum] at h1
    simp only [one_pow, mul_one] at h1
    rw [tsum_eq_sum (s := Finset.range 2) fun m hm ↦ le_antisymm
      (hall m (by simp only [Finset.mem_range] at hm; omega)) measureReal_nonneg,
      Finset.sum_range_succ, Finset.sum_range_one] at h1; linarith
  obtain ⟨hfp, hsz, hfl, hw⟩ := chainTree_props μ (m - 1) (m - 1) le_rfl
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hm_eq] at hfp hsz hfl hw; rw [Nat.sub_self] at hfl
  have hc_pos : 0 < fptCoeff μ m 0 := (by rw [hw]; positivity : 0 < weight μ _).trans_le <| by
    rw [fptCoeff_def]; exact Finset.single_le_sum (f := weight μ) (fun _ _ ↦ weight_nonneg μ _)
      (mem_fptFinset_iff.mpr ⟨hfp, hsz, hfl⟩)
  have hs := summable_fptBoldCoeff_voidProb hμ hsub 0
  have hpair_sub : ({0, m} : Finset ℕ) ⊆ Finset.range (m + 1) := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hpair_le : ∑ i ∈ ({0, m} : Finset ℕ), fptBoldCoeff μ i 0 * (voidProb μ) ^ i ≤
      fptBoldZero μ (voidProb μ) := by
    rw [fptBoldZero_eq_tsum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun i _ _ ↦
      mul_nonneg (fptBoldCoeff_nonneg μ i 0) (pow_nonneg hp0.le i)).trans
      (hs.sum_le_tsum _ fun i _ ↦ mul_nonneg (fptBoldCoeff_nonneg μ i 0) (pow_nonneg hp0.le i))
  rw [Finset.sum_pair (by omega : 0 ≠ m),
    show fptBoldCoeff μ m 0 = fptCoeff μ m 0 by rw [← hm_eq, fptBoldCoeff_succ]] at hpair_le
  simp only [fptBoldCoeff_zero_zero, pow_zero, mul_one] at hpair_le
  rw [zeroFluxClusterProb_eq_voidProb_mul_sub hμ hsub]
  nlinarith [show 0 < fptCoeff μ m 0 * (voidProb μ) ^ m by positivity]
/-- Conditional cluster-size generating series given zero outgoing root flux (`X(∅) = 1`): for
`|z| ≤ 1`, the conditional generating series of the root cluster size equals
`(𝐅_0(p_∘ z) - 1) / (𝐅_0(p_∘) - 1)`. -/
theorem tsum_condZeroFluxClusterSize_mul_pow {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) (hsub : IsSubcritical μ) {z : ℝ} (hz : |z| ≤ 1) :
    ∑' n : ℕ, ((∑ t ∈ fptFinset n 0, (parkingMeasure μ).real (rootClusterEvent t)) /
      zeroFluxClusterProb μ) * z ^ n =
      (fptBoldZero μ (voidProb μ * z) - 1) / (fptBoldZero μ (voidProb μ) - 1) := by
  have hp0 := voidProb_pos_of_isSubcritical hμ hsub
  have hp1 := zeroFluxClusterProb_pos_of_isSubcritical hμ hsub
  have hp1_eq := zeroFluxClusterProb_eq_voidProb_mul_sub hμ hsub
  have hden_ne : fptBoldZero μ (voidProb μ) - 1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hp1_eq; linarith
  have hterm (n : ℕ) : ((∑ t ∈ fptFinset n 0, (parkingMeasure μ).real (rootClusterEvent t)) /
      zeroFluxClusterProb μ) * z ^ n =
      (fptCoeff μ n 0 * (voidProb μ * z) ^ n) / (fptBoldZero μ (voidProb μ) - 1) := by
    have hsum_t : ∑ t ∈ fptFinset n 0, (parkingMeasure μ).real (rootClusterEvent t) =
        voidProb μ * (fptCoeff μ n 0 * (voidProb μ) ^ n) := by
      rw [Finset.sum_congr rfl fun t ht ↦ by
        obtain ⟨hfp, hsz, _⟩ := mem_fptFinset_iff.mp ht
        rw [measureReal_rootClusterEvent μ hfp, hsz],
        ← Finset.sum_mul, fptCoeff_def, pow_succ']; ring
    rw [hsum_t, hp1_eq, mul_pow]; field_simp [hp0.ne', hden_ne]
  simp_rw [hterm, tsum_div_const]; congr 1
  have hs0 := summable_fptBoldCoeff_voidProb hμ hsub 0
  have hsz : Summable fun n : ℕ ↦ fptBoldCoeff μ n 0 * (voidProb μ * z) ^ n :=
    Summable.of_norm <| hs0.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fptBoldCoeff_nonneg μ n 0), abs_pow, abs_mul,
        abs_of_pos hp0, mul_pow]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (abs_nonneg z) hz) (pow_nonneg hp0.le n))
        (fptBoldCoeff_nonneg μ n 0)).trans_eq (by ring)
  have hsc : Summable fun n : ℕ ↦ fptCoeff μ n 0 * (voidProb μ * z) ^ n := by
    rw [← summable_nat_add_iff 1]; exact ((summable_nat_add_iff 1).mpr hsz).congr fun n ↦ by simp
  rw [fptBoldZero_eq_tsum, hsz.tsum_eq_zero_add, hsc.tsum_eq_zero_add]; simp

/-! ### Quadratic Catalytic Solution, Pringsheim Bound, and `𝐅_0`-Characterization -/

private lemma summable_measureReal_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Summable fun k : ℕ ↦ μ.real {k} := by
  have h1 : ∑' k : ℕ, μ {k} = 1 := by
    simpa [Set.iUnion_of_singleton] using (measure_iUnion (μ := μ)
      (f := fun k : ℕ ↦ ({k} : Set ℕ)) (fun i j hij ↦ by simp [hij])
      (fun k ↦ measurableSet_singleton k)).symm
  exact ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
private lemma onOpenDisc_of_le_radius {f : ℝ⟦X⟧} {R : ℝ} (hrad : ENNReal.ofReal R ≤ f.radius) :
    f.OnOpenDisc R :=
  PowerSeries.onOpenDisc_iff.mpr fun _ hr0 hrR ↦ PowerSeries.isRestricted_of_lt_radius <|
    Real.eNorm_eq_ofReal hr0.le ▸
      ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrR)).mpr hrR).trans_le hrad
private lemma evalAt_sub_onOpenDisc {a b : ℝ⟦X⟧} {R y : ℝ} (ha : a.OnOpenDisc R)
    (hb : b.OnOpenDisc R) (hy : ‖y‖ < R) : (a - b).evalAt y = a.evalAt y - b.evalAt y := by
  rw [sub_eq_add_neg, ha.evalAt_add hb.neg hy, PowerSeries.evalAt_neg, ← sub_eq_add_neg]
private lemma analyticOnNhd_evalAt_Ioo {f : ℝ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hrad : ENNReal.ofReal R ≤ f.radius) : AnalyticOnNhd ℝ (f.evalAt : ℝ → ℝ) (Ioo (-R) R) := by
  let p := FormalMultilinearSeries.ofScalars ℝ fun k ↦ PowerSeries.coeff k f
  have hpr : ENNReal.ofReal R ≤ p.radius := by rwa [← PowerSeries.radius_eq_radius_ofScalars ℝ f]
  have hb : Metric.eball (0 : ℝ) (ENNReal.ofReal R) = Ioo (-R) R := by
    rw [Metric.eball_ofReal]; ext z; simp [abs_lt]
  have hp := p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr hR).trans_le hpr)
  rw [funext (PowerSeries.evalAt_eq_ofScalarsSum f), ← hb]
  exact (hp.mono (ENNReal.ofReal_pos.mpr hR) hpr).analyticOnNhd
private lemma continuousOn_evalAt_Icc {f : ℝ⟦X⟧} [PowerSeries.HasNonnegCoeffs f] {T : ℝ}
    (hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k f * T ^ k) :
    ContinuousOn (f.evalAt : ℝ → ℝ) (Icc 0 T) := by
  rw [show (f.evalAt : ℝ → ℝ) = fun z : ℝ ↦ ∑' k : ℕ, PowerSeries.coeff k f * z ^ k by
    ext z; simp [PowerSeries.evalAt_def, smul_eq_mul]]
  refine continuousOn_tsum (fun k ↦ by fun_prop) hsum fun k z hz ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (PowerSeries.coeff_nonneg f k) (pow_nonneg hz.1 k))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 hz.2 k) (PowerSeries.coeff_nonneg f k)
private lemma exists_complex_analyticAt {φ : ℝ → ℝ} {r : ℝ} (hφ : AnalyticAt ℝ φ r) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (r : ℂ) ∧ ∀ z : ℝ, g z = (φ z : ℂ) := by
  classical rcases hφ with ⟨p, R, hp⟩; let c : ℕ → ℝ := fun n ↦ p n (fun _ ↦ 1)
  let pc : FormalMultilinearSeries ℂ ℂ ℂ := .ofScalars ℂ fun n ↦ (c n : ℂ)
  have hrl : p.radius ≤ pc.radius := FormalMultilinearSeries.radius_le_of_le fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    have h1 := (p n).le_opNorm fun _ : Fin n ↦ (1 : ℝ); simp [c] at h1 ⊢
  have hpc := (hp.r_pos.trans_le hp.r_le).trans_le hrl
  obtain ⟨δ, hδp, hδl⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ R :=
    (eq_or_ne R ⊤).elim (fun h ↦ ⟨1, one_pos, by simp [h]⟩) fun h ↦
      ⟨R.toReal, ENNReal.toReal_pos hp.r_pos.ne' h, by simp [ENNReal.ofReal_toReal h]⟩
  have hang : AnalyticAt ℂ (fun z : ℂ ↦ pc.sum (z - r)) r :=
    AnalyticAt.comp (g := pc.sum) (f := fun z : ℂ ↦ z - r)
      (by simpa using (pc.hasFPowerSeriesOnBall hpc).analyticAt)
      (analyticAt_id.fun_sub analyticAt_const)
  let g : ℂ → ℂ := fun z ↦ if dist z (r : ℂ) < δ then pc.sum (z - r) else φ z.re
  refine ⟨g, hang.congr ?_, fun z ↦ ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (r : ℂ) hδp] with z hz
    simp only [g, ite_eq_left_iff.mpr fun h ↦ absurd (Metric.mem_ball.mp hz) h]
  simp only [g]; split_ifs with hz; swap; · simp
  have hm : z - r ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ((ENNReal.ofReal_lt_ofReal_iff hδp).mpr
      (by simpa [dist_eq_norm, ← Complex.ofReal_sub] using hz)).trans_le hδl
  have hsc : HasSum (fun n ↦ c n * (z - r) ^ n) (φ z) :=
    (add_sub_cancel r z ▸ hp.hasSum hm).congr_fun fun n ↦ by
      rw [show (fun _ : Fin n ↦ z - r) = fun _ ↦ (z - r) • (1 : ℝ) by simp, (p n).map_smul_univ]
      simp [c, mul_comm]
  rw [FormalMultilinearSeries.sum,
    show (fun n ↦ pc n fun _ ↦ (z : ℂ) - (r : ℂ)) = fun n ↦ ((c n * (z - r) ^ n : ℝ) : ℂ) by
      ext n; rw [← Complex.ofReal_sub, FormalMultilinearSeries.ofScalars_apply_eq]
      simp [smul_eq_mul], (Complex.hasSum_ofReal.mpr hsc).tsum_eq]
/-- Combinatorial root `(y + √(y^2 + 4 x₀ (1 - y) G(y))) / (2 x₀ G(y))` of Tutte's quadratic
equation in `y` at `x = x₀`. -/
noncomputable def quadFluxSol (μ : Measure ℕ) (x₀ y : ℝ) : ℝ :=
  (y + Real.sqrt (y ^ 2 + 4 * x₀ * (1 - y) * pgfVal μ y)) / (2 * x₀ * pgfVal μ y)
/-- Definitional equation for `quadFluxSol`. -/
theorem quadFluxSol_def (μ : Measure ℕ) (x₀ y : ℝ) :
    quadFluxSol μ x₀ y =
      (y + Real.sqrt (y ^ 2 + 4 * x₀ * (1 - y) * pgfVal μ y)) / (2 * x₀ * pgfVal μ y) := by rfl
/-- At `y = 1`, `quadFluxSol μ x₀ 1` evaluates to `1 / x₀` for `x₀ > 0`. -/
@[simp] theorem quadFluxSol_one (μ : Measure ℕ) [IsProbabilityMeasure μ] {x₀ : ℝ} (hx₀ : 0 < x₀) :
    quadFluxSol μ x₀ 1 = 1 / x₀ := by
  rw [quadFluxSol_def, pgfVal_one, sub_self, mul_zero, zero_mul, add_zero, one_pow, Real.sqrt_one]
  field_simp [hx₀.ne']; ring
private lemma pgfVal_pos_and_radicand_pos {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ y : ℝ} (hx₀ : 0 < x₀) (hμ0 : 0 < μ.real {0}) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < pgfVal μ y ∧ 0 < y ^ 2 + 4 * x₀ * (1 - y) * pgfVal μ y := by
  have hs : Summable fun k : ℕ ↦ μ.real {k} * y ^ k :=
    (summable_measureReal_nat μ).of_nonneg_of_le
      (fun k ↦ mul_nonneg measureReal_nonneg (pow_nonneg hy.1 k)) fun k ↦
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hy.1 hy.2) measureReal_nonneg).trans_eq (mul_one _)
  have hGp : 0 < pgfVal μ y := hμ0.trans_le <| by
    rw [pgfVal_eq_tsum]
    simpa using hs.le_tsum 0 fun k _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hy.1 k)
  refine ⟨hGp, ?_⟩; rcases hy.1.eq_or_lt with rfl | hyp
  · positivity
  · have := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4 * x₀) (sub_nonneg.mpr hy.2)) hGp.le
    nlinarith [sq_pos_of_pos hyp]
/-- Continuity of `quadFluxSol μ x₀` on `[0, 1]` when `x₀ > 0` and `μ({0}) > 0`. -/
theorem continuousOn_quadFluxSol {μ : Measure ℕ} [IsProbabilityMeasure μ] {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hμ0 : 0 < μ.real {0}) : ContinuousOn (quadFluxSol μ x₀) (Icc 0 1) := by
  have hcG : ContinuousOn (pgfVal μ) (Icc 0 1) := funext (pgfVal_def μ) ▸
    continuousOn_evalAt_Icc ((summable_measureReal_nat μ).congr fun _ ↦ by simp)
  rw [funext (quadFluxSol_def μ x₀)]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ by
    have := (pgfVal_pos_and_radicand_pos hx₀ hμ0 hy).1; positivity
/-- Real-analyticity of `quadFluxSol μ x₀` on `[0, 1)` when `x₀ > 0` and `μ({0}) > 0`. -/
theorem analyticOnNhd_quadFluxSol {μ : Measure ℕ} [IsProbabilityMeasure μ] {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hμ0 : 0 < μ.real {0}) : AnalyticOnNhd ℝ (quadFluxSol μ x₀) (Ico 0 1) := by
  have hanG : AnalyticOnNhd ℝ (pgfVal μ) (Ioo (-1) 1) := funext (pgfVal_def μ) ▸
    analyticOnNhd_evalAt_Ioo one_pos (by simpa using one_le_radius_pgfSeries μ)
  intro y hy; have := hanG y ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨hGp, hrad_pos⟩ := pgfVal_pos_and_radicand_pos hx₀ hμ0 ⟨hy.1, hy.2.le⟩
  let u : ℝ → ℝ := fun s ↦ s ^ 2 + 4 * x₀ * (1 - s) * pgfVal μ s
  have han_u : AnalyticAt ℝ u y := by fun_prop
  have han_sq : AnalyticAt ℝ (fun s ↦ Real.sqrt (u s)) y :=
    (((han_u.log hrad_pos).fun_div analyticAt_const two_ne_zero).rexp').congr <| by
      filter_upwards [han_u.continuousAt.eventually (Ioi_mem_nhds hrad_pos)] with s hs
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs]; ring_nf
  rw [funext (quadFluxSol_def μ x₀)]
  exact AnalyticAt.fun_div (by fun_prop) (by fun_prop) (by positivity)
private lemma evalAt_fptFluxPowerSeries_eq_quadFluxSol {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ R : ℝ} (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2)
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hrad : ENNReal.ofReal R ≤ (fptFluxPowerSeries μ x₀).radius) :
    ∀ y ∈ Ico 0 R, (fptFluxPowerSeries μ x₀).evalAt y = quadFluxSol μ x₀ y := by
  obtain ⟨hμ0, h0, hF0_ge⟩ := summable_and_mu0_pos_of_fptBoldZero_eq hx₀ hx₀_eq
  let f := fptFluxPowerSeries μ x₀; have hf_disc : f.OnOpenDisc R := onOpenDisc_of_le_radius hrad
  have hG_disc : (pgfSeries μ).OnOpenDisc R := onOpenDisc_of_le_radius <|
    (ENNReal.ofReal_le_ofReal hR1).trans (by simpa using one_le_radius_pgfSeries μ)
  have htutte := fptFluxPowerSeries_tutte_eq hx₀ hμ0 h0
  have hsq_id (z : ℝ) (hz : z ∈ Ico 0 R) :
      (2 * x₀ * pgfVal μ z * f.evalAt z - z) ^ 2 = z ^ 2 + 4 * x₀ * (1 - z) * pgfVal μ z := by
    have hz_norm : ‖z‖ < R := by rw [Real.norm_of_nonneg hz.1]; exact hz.2
    have heval := congrArg (PowerSeries.evalAt · z) htutte
    rw [(PowerSeries.onOpenDisc_X).evalAt_mul (hf_disc.sub PowerSeries.onOpenDisc_one) hz_norm,
      PowerSeries.evalAt_X, evalAt_sub_onOpenDisc hf_disc PowerSeries.onOpenDisc_one hz_norm,
      PowerSeries.evalAt_one, (PowerSeries.onOpenDisc_C x₀).evalAt_mul
        (((hf_disc.pow 2).mul hG_disc).sub (PowerSeries.onOpenDisc_C _)) hz_norm,
      PowerSeries.evalAt_C,
      evalAt_sub_onOpenDisc ((hf_disc.pow 2).mul hG_disc) (PowerSeries.onOpenDisc_C _) hz_norm,
      (hf_disc.pow 2).evalAt_mul hG_disc hz_norm, sq f, hf_disc.evalAt_mul hf_disc hz_norm,
      PowerSeries.evalAt_C, ← pgfVal_def] at heval
    dsimp only [Algebra.algebraMap_self, RingHom.id_apply] at heval
    have heq' : z * (f.evalAt z - 1) = x₀ * (f.evalAt z * f.evalAt z * pgfVal μ z) - 1 := by
      have : x₀ * ((fptBoldZero μ x₀) ^ 2 * μ.real {0}) = 1 := by linarith
      linarith [mul_sub x₀ (f.evalAt z * f.evalAt z * pgfVal μ z)
        ((fptBoldZero μ x₀) ^ 2 * μ.real {0})]
    linear_combination -4 * x₀ * pgfVal μ z * heq'
  let s : ℝ → ℝ := fun z ↦ 2 * x₀ * pgfVal μ z * f.evalAt z - z
  have hs0 : 0 < s 0 := by
    have hf0 : f.evalAt (0 : ℝ) = fptBoldZero μ x₀ := by
      rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
        coeff_fptFluxPowerSeries, fptFluxSeries_zero]; rfl
    simp only [s, pgfVal_zero, hf0, sub_zero]; positivity
  have han_f := analyticOnNhd_evalAt_Ioo hR0 hrad
  have hcG : ContinuousOn (pgfVal μ) (Icc 0 1) := funext (pgfVal_def μ) ▸
    continuousOn_evalAt_Icc ((summable_measureReal_nat μ).congr fun _ ↦ by simp)
  intro y hy; have hs_pos : 0 < s y := by
    by_contra! hle
    have hcont_s : ContinuousOn s (Icc 0 y) := by
      have := hcG.mono fun z (hz : z ∈ Icc 0 y) ↦ ⟨hz.1, hz.2.trans (hy.2.le.trans hR1)⟩
      have := han_f.continuousOn.mono fun z (hz : z ∈ Icc 0 y) ↦
        ⟨by linarith [hz.1, hR0], hz.2.trans_lt hy.2⟩
      fun_prop
    obtain ⟨z, hz, hsz⟩ := intermediate_value_Icc' hy.1 hcont_s ⟨hle, hs0.le⟩
    have hzR : z ∈ Ico 0 R := ⟨hz.1, hz.2.trans_lt hy.2⟩
    have hrad_z := (pgfVal_pos_and_radicand_pos hx₀ hμ0 ⟨hz.1, hzR.2.le.trans hR1⟩).2
    have hsq_z := hsq_id z hzR; change (s z) ^ 2 = _ at hsq_z
    rw [hsz, zero_pow two_ne_zero] at hsq_z; linarith
  obtain ⟨hGp, _⟩ := pgfVal_pos_and_radicand_pos hx₀ hμ0 ⟨hy.1, hy.2.le.trans hR1⟩
  have hrt := congrArg Real.sqrt (hsq_id y hy); change Real.sqrt ((s y) ^ 2) = _ at hrt
  rw [Real.sqrt_sq hs_pos.le] at hrt
  rw [quadFluxSol_def, eq_div_iff (by positivity : 2 * x₀ * pgfVal μ y ≠ 0)]
  dsimp only [s] at hrt; linarith
private lemma flux_at_one_props {μ : Measure ℕ} [IsProbabilityMeasure μ] {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    (1 : ℝ≥0∞) ≤ (fptFluxPowerSeries μ x₀).radius ∧
      HasSum (fptFluxSeries μ x₀) (1 / x₀) ∧ x₀ * fptBoldSeries μ x₀ 1 = 1 := by
  obtain ⟨hμ0, h0, _⟩ := summable_and_mu0_pos_of_fptBoldZero_eq hx₀ hx₀_eq
  let f := fptFluxPowerSeries μ x₀
  have hf_nn : PowerSeries.HasNonnegCoeffs f := hasNonnegCoeffs_fptFluxPowerSeries μ hx₀.le
  have hc_nn (p : ℕ) : 0 ≤ fptFluxSeries μ x₀ p := by simpa [f] using hf_nn.coeff_nonneg p
  have hrad : (1 : ℝ≥0∞) ≤ f.radius := by
    by_contra! hlt; have hlt' : f.radius < ENNReal.ofReal 1 := by simpa using hlt
    have hr_nt : f.radius ≠ ⊤ := ne_top_of_lt hlt'
    have hr_pos := ENNReal.toReal_pos (fptFluxPowerSeries_radius_pos hx₀ hμ0 h0).ne' hr_nt
    have hr_lt := ENNReal.toReal_lt_of_lt_ofReal hlt'
    have hr_eq : f.radius = ENNReal.ofReal f.radius.toReal := (ENNReal.ofReal_toReal hr_nt).symm
    obtain ⟨g, hga, hge⟩ := exists_complex_analyticAt
      (analyticOnNhd_quadFluxSol hx₀ hμ0 f.radius.toReal ⟨hr_pos.le, hr_lt⟩)
    refine @PowerSeries.not_exists_analyticAt_radius_of_hasNonnegCoeffs f hf_nn
      f.radius.toReal hr_pos hr_eq ⟨g, hga, fun z hz ↦ ?_⟩
    rw [hge z, ← evalAt_fptFluxPowerSeries_eq_quadFluxSol hx₀ hx₀_eq hr_pos hr_lt.le hr_eq.ge
      z ⟨hz.1.le, hz.2⟩, ← PowerSeries.evalAt_complex_ofReal]
  have hrad1 : ENNReal.ofReal 1 ≤ f.radius := by simpa using hrad
  have hf_disc := onOpenDisc_of_le_radius hrad1
  have heq := evalAt_fptFluxPowerSeries_eq_quadFluxSol hx₀ hx₀_eq one_pos le_rfl hrad1
  have hlim_q : Tendsto (quadFluxSol μ x₀) (𝓝[<] 1) (𝓝 (1 / x₀)) := by
    rw [← quadFluxSol_one μ hx₀]
    exact ((continuousOn_quadFluxSol hx₀ hμ0) 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left <|
      nhdsWithin_le_iff.mpr <| by
        filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using ⟨hy.1.le, hy.2.le⟩
  have hs_p : Summable (fptFluxSeries μ x₀) :=
    summable_of_sum_range_le (c := 1 / x₀) hc_nn fun N ↦ by
      have hcs : Continuous fun y : ℝ ↦ ∑ p ∈ Finset.range N, fptFluxSeries μ x₀ p * y ^ p := by
        fun_prop
      refine le_of_tendsto_of_tendsto
        (by simpa using (hcs.tendsto 1).mono_left nhdsWithin_le_nhds) hlim_q ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy
      have hsy : Summable fun p : ℕ ↦ fptFluxSeries μ x₀ p * y ^ p :=
        (hf_disc.summable_coeff_mul_pow (by rw [Real.norm_of_nonneg hy.1.le]; exact hy.2)).congr
          fun p ↦ by rw [coeff_fptFluxPowerSeries]
      refine (hsy.sum_le_tsum (Finset.range N) fun p _ ↦
        mul_nonneg (hc_nn p) (pow_nonneg hy.1.le p)).trans_eq ?_
      rw [← heq y ⟨hy.1.le, hy.2⟩, PowerSeries.evalAt_def]
      exact tsum_congr fun p ↦ by rw [coeff_fptFluxPowerSeries, smul_eq_mul]
  have hcf : ContinuousOn (f.evalAt : ℝ → ℝ) (Icc 0 1) :=
    @continuousOn_evalAt_Icc f hf_nn 1 (hs_p.congr fun p ↦ by simp [f])
  have hlim_f : Tendsto (f.evalAt : ℝ → ℝ) (𝓝[<] 1) (𝓝 (f.evalAt (1 : ℝ))) :=
    (hcf 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using ⟨hy.1.le, hy.2.le⟩
  have hf1 : f.evalAt (1 : ℝ) = 1 / x₀ := tendsto_nhds_unique (hlim_f.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with y hy using heq y ⟨hy.1.le, hy.2⟩) hlim_q
  have htsum_p : ∑' p : ℕ, fptFluxSeries μ x₀ p = 1 / x₀ := by
    simpa [PowerSeries.evalAt_def, f] using hf1
  have hhas_p : HasSum (fptFluxSeries μ x₀) (1 / x₀) := htsum_p ▸ hs_p.hasSum
  have hg_sum : Summable (Function.uncurry fun p n : ℕ ↦ fptBoldCoeff μ n p * x₀ ^ n) :=
    (summable_prod_of_nonneg fun pn ↦
      mul_nonneg (fptBoldCoeff_nonneg μ pn.2 pn.1) (pow_nonneg hx₀.le pn.2)).mpr
      ⟨summable_fptFluxSeries_of_zero hx₀ hμ0 h0, hs_p.congr fun p ↦ fptFluxSeries_def μ x₀ p⟩
  have hcomm : ∑' n : ℕ, ∑' p : ℕ, fptBoldCoeff μ n p * x₀ ^ n = 1 / x₀ := by
    rw [Summable.tsum_comm hg_sum, tsum_congr fun p ↦ (fptFluxSeries_def μ x₀ p).symm, htsum_p]
  have hs_outer : Summable fun n : ℕ ↦ ∑' p : ℕ, fptBoldCoeff μ n p * x₀ ^ n :=
    ((summable_prod_of_nonneg fun np : ℕ × ℕ ↦
      mul_nonneg (fptBoldCoeff_nonneg μ np.1 np.2) (pow_nonneg hx₀.le np.1)).mp
      ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_sum)).2
  rw [hs_outer.tsum_eq_zero_add] at hcomm
  have hzero : (∑' p : ℕ, fptBoldCoeff μ 0 p * x₀ ^ 0) = 1 := by
    rw [tsum_eq_single 0 fun p hp ↦ by cases p with | zero => exact absurd rfl hp | succ => simp]
    simp
  have htail :
      (∑' n : ℕ, ∑' p : ℕ, fptBoldCoeff μ (n + 1) p * x₀ ^ (n + 1)) = fptSeries μ x₀ 1 := by
    have hs_f : Summable fun n : ℕ ↦ (∑' p : ℕ, fptCoeff μ n p * (1 : ℝ) ^ p) * x₀ ^ n := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff 1).mpr hs_outer).congr fun n ↦ by
        rw [← tsum_mul_right]; exact tsum_congr fun p ↦ by simp
    rw [fptSeries_def, hs_f.tsum_eq_zero_add]
    simp only [fptCoeff_zero_left, zero_mul, tsum_zero, zero_add]
    exact tsum_congr fun n ↦ by rw [← tsum_mul_right]; exact tsum_congr fun p ↦ by simp
  rw [hzero, htail, ← fptBoldSeries_def] at hcomm
  exact ⟨hrad, hhas_p, by rw [hcomm]; field_simp [hx₀.ne']⟩
/-- Whenever `1 = μ({0}) * x₀ * 𝐅_0(x₀)^2` with `x₀ > 0`, the flux power series
`fptFluxPowerSeries μ x₀` has radius of convergence at least `1`. -/
theorem one_le_radius_fptFluxPowerSeries_of_fptBoldZero_eq {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    (1 : ℝ≥0∞) ≤ (fptFluxPowerSeries μ x₀).radius := (flux_at_one_props hx₀ hx₀_eq).1
/-- Summability of `p ↦ fptFluxSeries μ x₀ p` when `0 < x₀` and `1 = μ({0}) * x₀ * 𝐅_0(x₀)^2`. -/
theorem summable_fptFluxSeries_of_fptBoldZero_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    Summable (fptFluxSeries μ x₀) := (flux_at_one_props hx₀ hx₀_eq).2.1.summable
/-- When `0 < x₀` and `1 = μ({0}) * x₀ * 𝐅_0(x₀)^2`, the flux slices sum to `1 / x₀`. -/
theorem tsum_fptFluxSeries_of_fptBoldZero_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    ∑' p : ℕ, fptFluxSeries μ x₀ p = 1 / x₀ := (flux_at_one_props hx₀ hx₀_eq).2.1.tsum_eq
/-- When `0 < x₀` and `1 = μ({0}) * x₀ * 𝐅_0(x₀)^2`, `x₀ * fptBoldSeries μ x₀ 1 = 1`. -/
theorem mul_fptBoldSeries_one_of_fptBoldZero_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    x₀ * fptBoldSeries μ x₀ 1 = 1 := (flux_at_one_props hx₀ hx₀_eq).2.2
private def rdeOp (x : ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2 - 1
private lemma measure_tail_rdeOp_mono (μ : Measure ℕ) {ν₁ ν₂ : Measure ℕ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hdom : ∀ k : ℕ, ν₁ (Ioi k) ≤ ν₂ (Ioi k)) (k : ℕ) :
    ((μ.prod (ν₁.prod ν₁)).map rdeOp) (Ioi k) ≤ ((μ.prod (ν₂.prod ν₂)).map rdeOp) (Ioi k) := by
  have hshift (c m : ℕ) : ν₁ {u : ℕ | m < c + u - 1} ≤ ν₂ {u : ℕ | m < c + u - 1} := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [show {u : ℕ | m < 0 + u - 1} = Ioi (m + 1) by ext u; simp; omega]; exact hdom (m + 1)
    · by_cases hmc : m + 1 < c
      · rw [show {u : ℕ | m < c + u - 1} = Set.univ by ext u; simp; omega, measure_univ,
          measure_univ]
      · rw [show {u : ℕ | m < c + u - 1} = Ioi (m + 1 - c) by ext u; simp; omega]
        exact hdom (m + 1 - c)
  have hpair (a : ℕ) : (ν₁.prod ν₁) {z : ℕ × ℕ | k < a + z.1 + z.2 - 1} ≤
      (ν₂.prod ν₂) {z : ℕ × ℕ | k < a + z.1 + z.2 - 1} := by
    let S : Set (ℕ × ℕ) := {z | k < a + z.1 + z.2 - 1}
    have hstep (α : Measure ℕ) [IsProbabilityMeasure α] : (α.prod ν₁) S ≤ (α.prod ν₂) S := by
      rw [Measure.prod_apply .of_discrete, Measure.prod_apply .of_discrete, lintegral_countable',
        lintegral_countable']
      exact tsum_le_tsum fun z₁ ↦ mul_le_mul_of_nonneg_right (hshift (a + z₁) k) zero_le
    have hswap (α β : Measure ℕ) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
        (α.prod β) S = (β.prod α) S := by
      rw [← lintegral_indicator_one .of_discrete, ← lintegral_prod_swap,
        show (fun z : ℕ × ℕ ↦ S.indicator 1 z.swap) = S.indicator 1 by
          ext ⟨z₁, z₂⟩; by_cases h : k < a + z₁ + z₂ - 1 <;>
            simp [S, h, show a + z₂ + z₁ = a + z₁ + z₂ by omega],
        lintegral_indicator_one .of_discrete]
    exact (hstep ν₁).trans ((hswap ν₁ ν₂).trans_le ((hstep ν₂).trans_eq (hswap ν₂ ν₂)))
  rw [Measure.map_apply .of_discrete .of_discrete, Measure.map_apply .of_discrete .of_discrete,
    Measure.prod_apply .of_discrete, Measure.prod_apply .of_discrete, lintegral_countable',
    lintegral_countable']
  exact tsum_le_tsum fun a ↦ mul_le_mul_of_nonneg_right (hpair a) zero_le
private lemma nu_tutte_rec {μ : Measure ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) (p : ℕ) :
    (if p = 0 then (x₀ * fptFluxSeries μ x₀ 0) ^ 2 * μ.real {0} else 0) +
      ∑ q ∈ Finset.range (p + 2), (∑ p₁ ∈ Finset.range (q + 1),
        (x₀ * fptFluxSeries μ x₀ p₁) * (x₀ * fptFluxSeries μ x₀ (q - p₁))) * μ.real {p + 1 - q} =
      x₀ * fptFluxSeries μ x₀ p := by
  obtain ⟨hμ0, h0, _⟩ := summable_and_mu0_pos_of_fptBoldZero_eq hx₀ hx₀_eq
  let f := fptFluxPowerSeries μ x₀
  have hc := congrArg (PowerSeries.coeff (p + 1)) (fptFluxPowerSeries_tutte_eq hx₀ hμ0 h0)
  rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_fptFluxPowerSeries, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C] at hc
  simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero] at hc
  have hcp : PowerSeries.coeff (p + 1) (f ^ 2 * pgfSeries μ) =
      ∑ q ∈ Finset.range (p + 2), (∑ p₁ ∈ Finset.range (q + 1),
        fptFluxSeries μ x₀ p₁ * fptFluxSeries μ x₀ (q - p₁)) * μ.real {p + 1 - q} := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (f ^ 2) * PowerSeries.coeff b (pgfSeries μ)) (p + 1)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b f) q]; simp [f]
  rw [hcp] at hc; have hmul := congrArg (x₀ * ·) hc
  have hconv : x₀ * (x₀ * ∑ q ∈ Finset.range (p + 2), (∑ p₁ ∈ Finset.range (q + 1),
        fptFluxSeries μ x₀ p₁ * fptFluxSeries μ x₀ (q - p₁)) * μ.real {p + 1 - q}) =
      ∑ q ∈ Finset.range (p + 2), (∑ p₁ ∈ Finset.range (q + 1),
        (x₀ * fptFluxSeries μ x₀ p₁) * (x₀ * fptFluxSeries μ x₀ (q - p₁))) *
        μ.real {p + 1 - q} := by
    rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    exact congrArg (· * _) (Finset.sum_congr rfl fun p₁ _ ↦ by ring)
  rw [hconv] at hmul; by_cases hp : p = 0
  · subst hp
    have hnu0_sq : (x₀ * fptFluxSeries μ x₀ 0) ^ 2 * μ.real {0} = x₀ := by
      rw [fptFluxSeries_zero]; linear_combination -x₀ * hx₀_eq
    simp only [↓reduceIte, hnu0_sq] at hmul ⊢; linarith
  · simp only [hp, ↓reduceIte, sub_zero, zero_add] at hmul ⊢; exact hmul.symm
private lemma exists_stationary_flux_measure {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ (μ.prod (ν.prod ν)).map rdeOp = ν ∧
      0 < x₀ * fptFluxSeries μ x₀ 0 ∧ ν {0} = ENNReal.ofReal (x₀ * fptFluxSeries μ x₀ 0) := by
  obtain ⟨hμ0, h0, hF0_ge⟩ := summable_and_mu0_pos_of_fptBoldZero_eq hx₀ hx₀_eq
  let nu : ℕ → ℝ := fun p ↦ x₀ * fptFluxSeries μ x₀ p
  have hnu_nn (p : ℕ) : 0 ≤ nu p := mul_nonneg hx₀.le <| by
    rw [fptFluxSeries_def]
    exact tsum_nonneg fun n ↦ mul_nonneg (fptBoldCoeff_nonneg μ n p) (pow_nonneg hx₀.le n)
  have hnu_sum : HasSum nu 1 := by
    have hs := (summable_fptFluxSeries_of_fptBoldZero_eq hx₀ hx₀_eq).hasSum.mul_left x₀
    rwa [tsum_fptFluxSeries_of_fptBoldZero_eq hx₀ hx₀_eq, mul_one_div_cancel hx₀.ne'] at hs
  have hnu0_pos : 0 < nu 0 := by dsimp only [nu]; rw [fptFluxSeries_zero]; positivity
  let ν : Measure ℕ := Measure.sum fun p ↦ ENNReal.ofReal (nu p) • Measure.dirac p
  have hν_sing (p : ℕ) : ν {p} = ENNReal.ofReal (nu p) := by
    rw [Measure.sum_apply _ (measurableSet_singleton p),
      tsum_eq_single p fun i hi ↦ by simp [Measure.dirac_apply' _ .of_discrete, hi]]
    simp [Measure.dirac_apply' _ .of_discrete]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnu_nn hnu_sum.summable, hnu_sum.tsum_eq,
      ENNReal.ofReal_one]⟩
  have hν_pair (q : ℕ) : (ν.prod ν) {z : ℕ × ℕ | z.1 + z.2 = q} =
      ENNReal.ofReal (∑ p₁ ∈ Finset.range (q + 1), nu p₁ * nu (q - p₁)) := by
    rw [Measure.prod_apply .of_discrete, lintegral_countable',
      tsum_eq_sum (s := Finset.range (q + 1)) fun p₁ hp₁ ↦ by
        simp only [Finset.mem_range, not_lt] at hp₁
        rw [show Prod.mk p₁ ⁻¹' {z : ℕ × ℕ | z.1 + z.2 = q} = ∅ by ext p₂; simp; omega,
          measure_empty, zero_mul],
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (hnu_nn _) (hnu_nn _)]
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
    rw [show Prod.mk p₁ ⁻¹' {z : ℕ × ℕ | z.1 + z.2 = q} = {q - p₁} by ext p₂; simp; omega,
      hν_sing, hν_sing, ← ENNReal.ofReal_mul (hnu_nn _), mul_comm]
  refine ⟨ν, hν_prob, Measure.ext_of_singleton fun p ↦ ?_, hnu0_pos, hν_sing 0⟩
  let σ := (ν.prod ν).map (fun z : ℕ × ℕ ↦ z.1 + z.2)
  have hσ_prob : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hσ_sing (q : ℕ) :
      σ {q} = ENNReal.ofReal (∑ p₁ ∈ Finset.range (q + 1), nu p₁ * nu (q - p₁)) := by
    rw [Measure.map_apply .of_discrete .of_discrete]; exact hν_pair q
  let g2 : ℕ × ℕ → ℕ := fun qa ↦ qa.2 + qa.1 - 1
  have hmap_eq : (μ.prod (ν.prod ν)).map rdeOp = (σ.prod μ).map g2 := by
    have h1 : (μ.prod (ν.prod ν)).map (Prod.map id fun z : ℕ × ℕ ↦ z.1 + z.2) = μ.prod σ := by
      rw [← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id]
    rw [← (Measure.prod_swap : (μ.prod σ).map Prod.swap = σ.prod μ), ← h1,
      Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete]
    congr 1; ext ⟨a, z₁, z₂⟩; simp [rdeOp, g2, Nat.add_assoc]
  rw [hmap_eq, Measure.map_apply .of_discrete .of_discrete, Measure.prod_apply .of_discrete,
    lintegral_countable', hν_sing]
  dsimp only [nu]; rw [← nu_tutte_rec hx₀ hx₀_eq p]; change _ = ENNReal.ofReal
    ((if p = 0 then (nu 0) ^ 2 * μ.real {0} else 0) + ∑ q ∈ Finset.range (p + 2),
      (∑ p₁ ∈ Finset.range (q + 1), nu p₁ * nu (q - p₁)) * μ.real {p + 1 - q})
  cases p with
  | zero =>
    rw [tsum_eq_sum (s := Finset.range 2) fun q hq ↦ by
      simp only [Finset.mem_range, not_lt] at hq
      rw [show Prod.mk q ⁻¹' (g2 ⁻¹' {0}) = ∅ by ext a; simp [g2]; omega, measure_empty, zero_mul]]
    simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self]
    rw [show Prod.mk 0 ⁻¹' (g2 ⁻¹' {0}) = ({0} ∪ {1} : Set ℕ) by ext a; simp [g2]; omega,
      show Prod.mk 1 ⁻¹' (g2 ⁻¹' {0}) = ({0} : Set ℕ) by ext a; simp [g2],
      measure_union (by simp) (measurableSet_singleton 1), hσ_sing 0, hσ_sing 1,
      ← ofReal_measureReal (μ := μ) (s := {0}), ← ofReal_measureReal (μ := μ) (s := {1})]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero]
    have hnn0 := hnu_nn 0; have hnn1 := hnu_nn 1
    have hm0 : 0 ≤ μ.real {0} := measureReal_nonneg; have hm1 : 0 ≤ μ.real {1} := measureReal_nonneg
    rw [← ENNReal.ofReal_add hm0 hm1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [tsum_eq_sum (s := Finset.range (m + 3)) fun q hq ↦ by
      simp only [Finset.mem_range, not_lt] at hq
      rw [show Prod.mk q ⁻¹' (g2 ⁻¹' {m + 1}) = ∅ by ext a; simp [g2]; omega,
        measure_empty, zero_mul],
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hnu_nn _) (hnu_nn _)) measureReal_nonneg]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [show Prod.mk q ⁻¹' (g2 ⁻¹' {m + 1}) = {m + 2 - q} by ext a; simp [g2]; omega,
      hσ_sing q, ← ofReal_measureReal (μ := μ), ← ENNReal.ofReal_mul measureReal_nonneg, mul_comm]
/-- **Converse of the `𝐅_0`-characterization**: if `1 = μ({0}) * x₀ * 𝐅_0(x₀)^2` admits a
positive solution `x₀ > 0`, then the arrival law `μ` is subcritical. -/
theorem isSubcritical_of_pos_fptBoldZero_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀_eq : 1 = μ.real {0} * x₀ * (fptBoldZero μ x₀) ^ 2) :
    IsSubcritical μ := by
  obtain ⟨ν, hν_prob, hν_rde, hnu0_pos, hν_sing0⟩ := exists_stationary_flux_measure hx₀ hx₀_eq
  let nu0 := x₀ * fptFluxSeries μ x₀ 0
  let P := parkingMeasure μ; let F : ℕ → Cfg → ℕ := fun n ω ↦ parkingVisitsTrunc n ω [] - 1
  have hmF (n : ℕ) : Measurable (F n) :=
    (Measurable.of_discrete (f := (· - 1))).comp (measurable_parkingVisitsTrunc n [])
  let νn : ℕ → Measure ℕ := fun n ↦ P.map (F n)
  have hνn_prob (n : ℕ) : IsProbabilityMeasure (νn n) :=
    (Measure.isProbabilityMeasure_map_iff (hmF n).aemeasurable).mpr inferInstance
  have hdom : ∀ n k : ℕ, (νn n) (Ioi k) ≤ ν (Ioi k) := by
    intro n; induction n with
    | zero =>
      intro k
      have hν0 : νn 0 = (μ.prod ((Measure.dirac 0).prod (Measure.dirac 0))).map rdeOp := by
        refine Measure.ext_of_singleton fun p ↦ ?_
        rw [Measure.map_apply (hmF 0) .of_discrete, Measure.map_apply .of_discrete .of_discrete,
          Measure.prod_apply .of_discrete, lintegral_countable']
        have hev : P (F 0 ⁻¹' {p}) = μ {a : ℕ | a - 1 = p} := by
          rw [← (measurePreserving_eval_parkingMeasure μ []).map_eq,
            Measure.map_apply (measurable_pi_apply []) .of_discrete]; congr 1; ext ω; simp [F]
        rw [hev, ← lintegral_indicator_one .of_discrete, lintegral_countable']
        refine tsum_congr fun a ↦ congrArg (· * μ {a}) ?_
        rw [Measure.prod_apply .of_discrete, lintegral_countable',
          tsum_eq_single 0 fun z₁ hz₁ ↦ by simp [Measure.dirac_apply' _ .of_discrete, hz₁]]
        by_cases ha : a - 1 = p <;> simp [rdeOp, ha, Measure.dirac_apply' _ .of_discrete]
      rw [hν0, ← hν_rde]
      exact measure_tail_rdeOp_mono μ (fun _ ↦ by simp [Measure.dirac_apply' _ .of_discrete]) k
    | succ n ih =>
      intro k
      have hstep_map : νn (n + 1) = (μ.prod ((νn n).prod (νn n))).map rdeOp := by
        have hcomp : F (n + 1) = rdeOp ∘ Prod.map id (Prod.map (F n) (F n)) ∘
            fun ω ↦ (ω [], binShift [false] ω, binShift [true] ω) := by
          ext ω; simp [F, rdeOp, parkingVisitsTrunc_def, parkingRootTrunc_succ]
        rw [show νn (n + 1) = P.map (F (n + 1)) from rfl, hcomp,
          ← Measure.map_map .of_discrete ((measurable_id.prodMap ((hmF n).prodMap (hmF n))).comp
            ((measurable_pi_apply []).prodMk
              ((measurable_binShift [false]).prodMk (measurable_binShift [true])))),
          ← Measure.map_map (measurable_id.prodMap ((hmF n).prodMap (hmF n)))
            ((measurable_pi_apply []).prodMk
              ((measurable_binShift [false]).prodMk (measurable_binShift [true]))),
          parkingMeasure_map_root_left_right,
          ← Measure.map_prod_map _ _ measurable_id ((hmF n).prodMap (hmF n)), Measure.map_id,
          ← Measure.map_prod_map _ _ (hmF n) (hmF n)]
      rw [hstep_map, ← hν_rde]; exact measure_tail_rdeOp_mono μ ih k
  let A : ℕ → Set Cfg := fun n ↦ {ω | parkingVisitsTrunc n ω [] ≤ 1}
  have hA_lb (n : ℕ) : ENNReal.ofReal nu0 ≤ P (A n) := by
    have hP1 : P (A n) + (νn n) (Ioi 0) = 1 := by
      rw [Measure.map_apply (hmF n) .of_discrete,
        ← measure_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          simp only [A, F, mem_preimage, mem_Ioi, Set.mem_ofPred_eq] at h1 h2; omega)
          (hmF n .of_discrete),
        show A n ∪ F n ⁻¹' Ioi 0 = Set.univ by
          ext ω; simp only [A, F, mem_union, mem_preimage, mem_Ioi, Set.mem_ofPred_eq, mem_univ]
          exact iff_of_true (by omega) trivial, measure_univ]
    have hν1 : ENNReal.ofReal nu0 + ν (Ioi 0) = 1 := by
      rw [← hν_sing0, ← measure_union (by simp) .of_discrete,
        show ({0} ∪ Ioi 0 : Set ℕ) = Set.univ by ext m; simp, measure_univ]
    have hle : P (A n) + (νn n) (Ioi 0) ≤ P (A n) + ν (Ioi 0) :=
      add_le_add_right (hdom n 0) (P (A n))
    rw [hP1, ← hν1] at hle; exact ENNReal.le_of_add_le_add_right (measure_ne_top ν (Ioi 0)) hle
  have hlim := tendsto_measure_iInter_atTop
    (fun n ↦ (show MeasurableSet (A n) from measurable_parkingVisitsTrunc n []
      (MeasurableSet.of_discrete (s := Iic 1))).nullMeasurableSet)
    (fun _ _ hmn ω hω ↦ (monotone_parkingVisitsTrunc ω [] hmn).trans hω)
    ⟨0, measure_ne_top P (A 0)⟩
  have hle_inter : ENNReal.ofReal nu0 ≤ P (⋂ n : ℕ, A n) := ge_of_tendsto' hlim hA_lb
  have hle_lt_top : ENNReal.ofReal nu0 ≤ P {ω | parkingVisits ω [] < ⊤} :=
    hle_inter.trans <| measure_mono fun ω hω ↦ by
      have h1 : parkingVisits ω [] ≤ 1 := by
        rw [parkingVisits_def]; exact iSup_le fun n ↦ Nat.cast_le.mpr (mem_iInter.mp hω n)
      exact h1.trans_lt (WithTop.coe_lt_top 1)
  refine isSubcritical_of_prob_lt_top ?_; rw [measureReal_def]
  exact hnu0_pos.trans_le ((ENNReal.toReal_ofReal hnu0_pos.le).symm ▸
    ENNReal.toReal_mono (measure_ne_top P _) hle_lt_top)
/-- **`𝐅_0`-characterization of subcriticality**: for any probability measure `μ` on `ℕ`
satisfying `μ({0}) + μ({1}) < 1`, the parking process on `𝔹` is subcritical if and only if there
exists `x > 0` such that `1 = μ({0}) * x * 𝐅_0(x)^2`. -/
theorem isSubcritical_iff_exists_pos_fptBoldZero_eq {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : μ.real {0} + μ.real {1} < 1) :
    IsSubcritical μ ↔ ∃ x : ℝ, 0 < x ∧ 1 = μ.real {0} * x * (fptBoldZero μ x) ^ 2 :=
  ⟨fun hsub ↦ ⟨voidProb μ, voidProb_pos_of_isSubcritical hμ hsub,
    (mu0_mul_voidProb_mul_fptBoldZero_sq hμ hsub).symm⟩,
   fun ⟨_, hx, hx_eq⟩ ↦ isSubcritical_of_pos_fptBoldZero_eq hx hx_eq⟩

end Papers.arxiv_2205_15932
