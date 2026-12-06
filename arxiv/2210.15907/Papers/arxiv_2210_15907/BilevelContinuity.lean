module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Jessica Lazarus, Alexandre
   Bayen, Marco Pavone, "Credit-Based Congestion Pricing: Equilibrium Properties and Optimal
   Scheme Design", arXiv:2210.15907 (v1), https://arxiv.org/abs/2210.15907v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import PaperLib.Topology.Semicontinuity.BergeMaximum
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2210_15907.ConvexProgram

import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Correspondence Regularity, Kreps's Berge Maximum Theorem, and Equilibrium Continuity

Formalization of correspondence regularity (Appendix B, Definitions 4–6), Kreps's sequential
Berge Maximum Theorem (Appendix C.9), feasible-flow hemicontinuity, and
Lemma 7 (Section 6.2 and Appendix C.9) of Jalota, Lazarus, Bayen,
and Pavone (`arXiv:2210.15907v1`) under standard Lean axioms.

## Main declarations

- `equilibriumSet`, `positiveCBCPSet`, `IsLocallyBoundedCorrespondence`,
  `IsSeqUpperSemicontinuous`, `IsSeqLowerSemicontinuous`,
  `upperHemicontinuousOn_of_isSeqUpperSemicontinuous_of_isLocallyBounded`,
  `lowerHemicontinuousOn_of_isSeqLowerSemicontinuous`, `berge_maximum_kreps`,
  `berge_maximum_kreps_witness`,
  `upperHemicontinuousOn_feasibleFlows`, `lowerHemicontinuousOn_feasibleFlows`,
  `upperHemicontinuousOn_equilibriumSet`, `continuousOn_uniqueEquilibriumEdgeFlow`,
  `continuousOn_equilibriumFlow_of_singleton`, `continuousOn_uniqueEquilibriumEdgeFlow_open`,
  `continuousOn_equilibriumFlow_of_singleton_open` (all in `Papers.arxiv_2210_15907`).

## Source correspondence

`Jalota.ea.Arxiv_Oct27_2022.tex` (`\arxivtrue`): Section 6.2, Appendix B Definitions 4–6
(`:1451-1505`), Theorem 3 (`:1839-1853`, Appendix C.9), and Lemma 7 (`:759-762`, Appendix C.9
`:1835-2026`).

## Formalization Notes

Theorem 3 (`berge_maximum_kreps`) cites Kreps (*A Course in Microeconomic Theory*), whose ambient
spaces are finite-dimensional Euclidean spaces and whose constraint correspondence `A` is
nonempty-valued. In general metric spaces, `berge_maximum_kreps` explicitly records
`[ProperSpace Y]` (ensuring closed bounded subsets are compact, automatic on
`EuclideanSpace ℝ ι`) and `∀ θ ∈ S, (A θ).Nonempty` (without which `A θ = B θ = ∅` gives empty
`correspondenceArgmax`), and states the supremum equality in `EReal` so no artificial `BddAbove`
or `(B θ).Nonempty` guards are needed.
-/

public section

namespace Papers.arxiv_2210_15907

open Filter Set Topology

/-! ### Equilibrium Correspondence and Positive CBCP Parameter Domain -/

/-- Set of CBCP equilibrium flows `Y(τ, B)` associated with a scheme `p = (τ, B)`. -/
def equilibriumSet (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ} (v : Fin T → GE ⊕ GI → ℝ)
    (l : Fin 2 → ℝ → ℝ) (p : CBCPParams T) : Set (Flow GE GI T) :=
  {y | IsCBCPEquilibrium v l p.1 p.2 y}
/-- Definitional equality for `equilibriumSet`. -/
theorem equilibriumSet_def (GE GI : Type*) [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (p : CBCPParams T) :
    equilibriumSet GE GI v l p = {y | IsCBCPEquilibrium v l p.1 p.2 y} := by rfl
/-- Membership characterization for `equilibriumSet`. -/
@[simp, grind =]
theorem mem_equilibriumSet_iff {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} {l : Fin 2 → ℝ → ℝ} {p : CBCPParams T} {y : Flow GE GI T} :
    y ∈ equilibriumSet GE GI v l p ↔ IsCBCPEquilibrium v l p.1 p.2 y := by exact Iff.rfl

/-- Equivalence between `equilibriumSet` and the convex-program minimizer correspondence. -/
theorem equilibriumSet_eq_correspondenceArgmin {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g))
    {l : Fin 2 → ℝ → ℝ} (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0)) (p : CBCPParams T) :
    equilibriumSet GE GI v l p = correspondenceArgmin
      (fun q : CBCPParams T ↦ feasibleFlows GE GI q.1 q.2)
      (fun q y ↦ convexProgramObj v l q.1 y) p := by
  ext y; rw [mem_equilibriumSet_iff, correspondenceArgmin_def, Set.mem_ofPred_eq,
    isMinOn_convexProgramObj_iff_isCBCPEquilibrium hv_pos hv_time hl_cont hl_mono]

/-- Domain of CBCP schemes `(τ, B)` with strictly positive tolls and nonnegative budget. -/
def positiveCBCPSet (T : ℕ) : Set (CBCPParams T) := {p | (∀ t, 0 < p.1 t) ∧ 0 ≤ p.2}
/-- Definitional equality for `positiveCBCPSet`. -/
theorem positiveCBCPSet_def (T : ℕ) :
    positiveCBCPSet T = {p | (∀ t, 0 < p.1 t) ∧ 0 ≤ p.2} := by rfl
/-- Membership characterization for `positiveCBCPSet`. -/
@[grind =]
theorem mem_positiveCBCPSet_iff {T : ℕ} {p : CBCPParams T} :
    p ∈ positiveCBCPSet T ↔ (∀ t, 0 < p.1 t) ∧ 0 ≤ p.2 := by exact Iff.rfl

/-! ### Correspondence Regularity Definitions and Sequential-Topological Bridges -/

/-- Local boundedness of a correspondence `φ : X → Set Y` on `S ⊆ X`. -/
def IsLocallyBoundedCorrespondence {X Y : Type*} [PseudoMetricSpace X] [Bornology Y]
    (S : Set X) (φ : X → Set Y) : Prop :=
  ∀ x ∈ S, ∃ ε > 0, ∃ B : Set Y, Bornology.IsBounded B ∧ ∀ x' ∈ S, dist x' x < ε → φ x' ⊆ B
/-- Definitional equality for `IsLocallyBoundedCorrespondence`. -/
theorem isLocallyBoundedCorrespondence_def {X Y : Type*} [PseudoMetricSpace X] [Bornology Y]
    (S : Set X) (φ : X → Set Y) : IsLocallyBoundedCorrespondence S φ = (∀ x ∈ S, ∃ ε > 0,
      ∃ B : Set Y, Bornology.IsBounded B ∧ ∀ x' ∈ S, dist x' x < ε → φ x' ⊆ B) := by rfl

/-- Sequential closed-graph upper semicontinuity of `φ : X → Set Y` on `S`. -/
def IsSeqUpperSemicontinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (φ : X → Set Y) : Prop :=
  ∀ (xSeq : ℕ → X) (ySeq : ℕ → Y) (x : X) (y : Y), (∀ n, xSeq n ∈ S) → x ∈ S →
    Tendsto xSeq atTop (𝓝 x) → (∀ n, ySeq n ∈ φ (xSeq n)) → Tendsto ySeq atTop (𝓝 y) → y ∈ φ x
/-- Definitional equality for `IsSeqUpperSemicontinuous`. -/
theorem isSeqUpperSemicontinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (φ : X → Set Y) : IsSeqUpperSemicontinuous S φ = (∀ (xSeq : ℕ → X) (ySeq : ℕ → Y)
      (x : X) (y : Y), (∀ n, xSeq n ∈ S) → x ∈ S → Tendsto xSeq atTop (𝓝 x) →
      (∀ n, ySeq n ∈ φ (xSeq n)) → Tendsto ySeq atTop (𝓝 y) → y ∈ φ x) := by rfl

/-- Sequential lower semicontinuity of `φ : X → Set Y` on `S`. -/
def IsSeqLowerSemicontinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (φ : X → Set Y) : Prop :=
  ∀ (x : X) (xSeq : ℕ → X) (y : Y), x ∈ S → (∀ n, xSeq n ∈ S) → Tendsto xSeq atTop (𝓝 x) →
    y ∈ φ x → ∃ ySeq : ℕ → Y, (∀ᶠ n in atTop, ySeq n ∈ φ (xSeq n)) ∧ Tendsto ySeq atTop (𝓝 y)
/-- Definitional equality for `IsSeqLowerSemicontinuous`. -/
theorem isSeqLowerSemicontinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (φ : X → Set Y) : IsSeqLowerSemicontinuous S φ = (∀ (x : X) (xSeq : ℕ → X) (y : Y),
      x ∈ S → (∀ n, xSeq n ∈ S) → Tendsto xSeq atTop (𝓝 x) → y ∈ φ x →
      ∃ ySeq : ℕ → Y, (∀ᶠ n in atTop, ySeq n ∈ φ (xSeq n)) ∧ Tendsto ySeq atTop (𝓝 y)) := by rfl

/-- In a regular space `Y`, an upper hemicontinuous closed-valued correspondence on `S` is
sequentially upper semicontinuous on `S`. -/
theorem isSeqUpperSemicontinuous_of_upperHemicontinuousOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y] {S : Set X} {φ : X → Set Y}
    (hU : UpperHemicontinuousOn φ S) (hClosed : ∀ x ∈ S, IsClosed (φ x)) :
    IsSeqUpperSemicontinuous S φ := fun _ _ x _ hxSeq hx htx hyMem hty ↦
  UpperHemicontinuousAt.mem_of_tendsto ((upperHemicontinuousOn_iff_restrict.mpr hU) ⟨x, hx⟩)
    (hClosed x hx) ((tendsto_subtype_rng (f := fun n ↦ (⟨_, hxSeq n⟩ : S))).mpr htx)
    (Frequently.of_forall fun n ↦ hyMem n) hty

/-- In a first-countable space `Y`, a lower hemicontinuous correspondence on `S` is sequentially
lower semicontinuous on `S`. -/
theorem lowerHemicontinuousOn_implies_isSeqLowerSemicontinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    {S : Set X} {φ : X → Set Y} (hL : LowerHemicontinuousOn φ S) :
    IsSeqLowerSemicontinuous S φ := fun x _ _ hx hxSeq htx hy ↦
  LowerHemicontinuousAt.exists_seq_tendsto ((lowerHemicontinuous_restrict_iff.mpr hL) ⟨x, hx⟩)
    ((tendsto_subtype_rng (f := fun n ↦ (⟨_, hxSeq n⟩ : S))).mpr htx) hy

/-- In metric spaces with proper codomain `Y`, sequential upper semicontinuity and local
boundedness on `S` imply topological upper hemicontinuity on `S`. -/
theorem upperHemicontinuousOn_of_isSeqUpperSemicontinuous_of_isLocallyBounded
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace Y]
    {S : Set X} {φ : X → Set Y} (hU : IsSeqUpperSemicontinuous S φ)
    (hB : IsLocallyBoundedCorrespondence S φ) : UpperHemicontinuousOn φ S := fun x hx ↦
  upperHemicontinuousWithinAt_iff_frequently.mpr fun t ht hfreq ↦ by
    obtain ⟨r, hr_pos, B, hB_bdd, hB_sub⟩ := hB x hx
    have hex : ∀ n : ℕ, ∃ p : X × Y, p.1 ∈ S ∧
        dist p.1 x < min r (1 / ((n : ℝ) + 1)) ∧ p.2 ∈ φ p.1 ∧ p.2 ∈ t := fun n ↦ by
      obtain ⟨x', ⟨y, hyφ, hyt⟩, hx'S, hx'd⟩ := (hfreq.and_eventually (Filter.inter_mem
        self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds x
          (lt_min hr_pos (one_div_pos.mpr (Nat.cast_add_one_pos n))))))).exists
      exact ⟨(x', y), hx'S, hx'd, hyφ, hyt⟩
    choose p hpS hpDist hpφ hpt using hex
    have htx : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      exact ⟨N, fun n hn ↦ (hpDist n).trans_le ((min_le_right _ _).trans
        ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le))⟩
    obtain ⟨y, _, ψ, hψ_mono, hy_lim⟩ := hB_bdd.isCompact_closure.tendsto_subseq fun n ↦
      subset_closure (hB_sub (p n).1 (hpS n) ((hpDist n).trans_le (min_le_left _ _)) (hpφ n))
    exact ⟨y, hU (fun n ↦ (p (ψ n)).1) (fun n ↦ (p (ψ n)).2) x y (fun n ↦ hpS (ψ n)) hx
      (htx.comp hψ_mono.tendsto_atTop) (fun n ↦ hpφ (ψ n)) hy_lim,
      ht.mem_of_tendsto hy_lim (Eventually.of_forall fun n ↦ hpt (ψ n))⟩

/-- In a first-countable space `X`, sequential lower semicontinuity on `S` implies topological
lower hemicontinuity on `S`. -/
theorem lowerHemicontinuousOn_of_isSeqLowerSemicontinuous
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y]
    {S : Set X} {φ : X → Set Y} (hL : IsSeqLowerSemicontinuous S φ) :
    LowerHemicontinuousOn φ S := by
  rw [lowerHemicontinuousOn_iff]; intro x hx
  rw [lowerHemicontinuousWithinAt_iff]; intro U hUo ⟨y, hyφ, hyU⟩
  by_contra hnot; obtain ⟨V, hV⟩ := Filter.exists_antitone_basis (𝓝 x)
  have hex : ∀ n : ℕ, ∃ x' ∈ S, x' ∈ V n ∧ ¬ (φ x' ∩ U).Nonempty := fun n ↦ by
    obtain ⟨x', hEmpty, hx'S, hx'V⟩ := ((Filter.not_eventually.mp hnot).and_eventually
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV.mem n)))).exists
    exact ⟨x', hx'S, hx'V, hEmpty⟩
  choose xSeq hxSeq hxV hxEmpty using hex
  have htx : Tendsto xSeq atTop (𝓝 x) := hV.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
    eventually_atTop.mpr ⟨n, fun m hm ↦ hV.antitone hm (hxV m)⟩
  obtain ⟨ySeq, hyMem, hyLim⟩ := hL x xSeq y hx hxSeq htx hyφ
  obtain ⟨n, hnφ, hnU⟩ := (hyMem.and (hyLim (hUo.mem_nhds hyU))).exists
  exact hxEmpty n ⟨ySeq n, hnφ, hnU⟩

/-! ### Kreps's Sequential Berge Maximum Theorem -/

/-- Kreps's sequential Berge Maximum Theorem on metric spaces with proper codomain `Y`. -/
theorem berge_maximum_kreps {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace Y]
    {S : Set X} {F : X → Y → ℝ} {A B : X → Set Y}
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hA_lsc : IsSeqLowerSemicontinuous S A) (hB_usc : IsSeqUpperSemicontinuous S B)
    (hB_bdd : IsLocallyBoundedCorrespondence S B) (hBA : ∀ θ ∈ S, B θ ⊆ A θ)
    (hA_ne : ∀ θ ∈ S, (A θ).Nonempty)
    (hZ_sub : ∀ θ ∈ S, correspondenceArgmax A F θ ⊆ B θ)
    (hSup : ∀ θ ∈ S, (⨆ z ∈ B θ, (F θ z : EReal)) = ⨆ z ∈ A θ, (F θ z : EReal)) :
    ((∀ θ ∈ S, (correspondenceArgmax A F θ).Nonempty) ∧
      IsSeqUpperSemicontinuous S (correspondenceArgmax A F) ∧
      UpperHemicontinuousOn (correspondenceArgmax A F) S ∧
      IsLocallyBoundedCorrespondence S (correspondenceArgmax A F)) ∧
    ∀ {U : Set X} {zStar : X → Y}, IsOpen U → U ⊆ S →
      (∀ θ ∈ U, correspondenceArgmax A F θ = {zStar θ}) → ContinuousOn zStar U := by
  have hB_comp : ∀ θ ∈ S, IsCompact (B θ) := fun θ hθ ↦ by
    obtain ⟨ε, hε, K, hK_bdd, hK_sub⟩ := hB_bdd θ hθ
    exact Metric.isCompact_of_isClosed_isBounded
      (IsSeqClosed.isClosed fun ySeq y hyMem hty ↦
        hB_usc (fun _ ↦ θ) ySeq θ y (fun _ ↦ hθ) hθ tendsto_const_nhds hyMem hty)
      (hK_bdd.subset (hK_sub θ hθ (by simpa [dist_self] using hε)))
  have hB_ne : ∀ θ ∈ S, (B θ).Nonempty := fun θ hθ ↦ by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    obtain ⟨a, ha⟩ := hA_ne θ hθ
    have hbot : (F θ a : EReal) ≤ ⊥ := by
      calc (F θ a : EReal) ≤ ⨆ z ∈ A θ, (F θ z : EReal) :=
          le_iSup₂ (f := fun z _ ↦ (F θ z : EReal)) a ha
        _ = ⨆ z ∈ B θ, (F θ z : EReal) := (hSup θ hθ).symm
        _ = ⊥ := by simp [hEmpty]
    exact EReal.coe_ne_bot (F θ a) (le_bot_iff.mp hbot)
  have hZ_ne : ∀ θ ∈ S, (correspondenceArgmax A F θ).Nonempty := fun θ hθ ↦ by
    have hFθ : ContinuousOn (F θ) (B θ) :=
      hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ _ ↦ ⟨hθ, trivial⟩
    obtain ⟨z, hz⟩ := nonempty_correspondenceArgmax_of_continuousOn (hB_comp θ hθ) (hB_ne θ hθ) hFθ
    refine ⟨z, mem_correspondenceArgmax_iff.mpr ⟨hBA θ hθ hz.1, fun y hy ↦ ?_⟩⟩
    have hle : (F θ y : EReal) ≤ (F θ z : EReal) := by
      calc (F θ y : EReal) ≤ ⨆ w ∈ A θ, (F θ w : EReal) :=
          le_iSup₂ (f := fun w _ ↦ (F θ w : EReal)) y hy
        _ = ⨆ w ∈ B θ, (F θ w : EReal) := (hSup θ hθ).symm
        _ ≤ (F θ z : EReal) := iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr (hz.2 hw)
    exact EReal.coe_le_coe_iff.mp hle
  have hZ_usc : IsSeqUpperSemicontinuous S (correspondenceArgmax A F) := fun θSeq zSeq θ z hθSeq hθ
      htθ hzMem htz ↦ mem_correspondenceArgmax_iff.mpr ⟨hBA θ hθ (hB_usc θSeq zSeq θ z hθSeq hθ htθ
      (fun n ↦ hZ_sub (θSeq n) (hθSeq n) (hzMem n)) htz), fun y hy ↦ by
    obtain ⟨ySeq, hyMem, hty⟩ := hA_lsc θ θSeq y hθ hθSeq htθ hy
    have hFl : ∀ {u : ℕ → Y} {u₀ : Y}, Tendsto u atTop (𝓝 u₀) →
        Tendsto (fun n ↦ F (θSeq n) (u n)) atTop (𝓝 (F θ u₀)) := fun {u u₀} htu ↦
      (hF (θ, u₀) ⟨hθ, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htθ.prodMk_nhds htu)
          (Eventually.of_forall fun n ↦ ⟨hθSeq n, trivial⟩))
    exact le_of_tendsto_of_tendsto (hFl hty) (hFl htz)
      (hyMem.mono fun n hn ↦ (mem_correspondenceArgmax_iff.mp (hzMem n)).2 hn)⟩
  have hZ_bdd : IsLocallyBoundedCorrespondence S (correspondenceArgmax A F) := fun θ hθ ↦ by
    obtain ⟨ε, hε, K, hK_bdd, hK_sub⟩ := hB_bdd θ hθ
    exact ⟨ε, hε, K, hK_bdd, fun θ' hθ' hd ↦ (hZ_sub θ' hθ').trans (hK_sub θ' hθ' hd)⟩
  have hZ_uhc : UpperHemicontinuousOn (correspondenceArgmax A F) S :=
    upperHemicontinuousOn_of_isSeqUpperSemicontinuous_of_isLocallyBounded hZ_usc hZ_bdd
  refine ⟨⟨hZ_ne, hZ_usc, hZ_uhc, hZ_bdd⟩, fun {U} {zStar} hU_open hUS hsing ↦
    hU_open.continuousOn_iff.mpr fun θ₀ hθ₀ ↦ ?_⟩
  rw [ContinuousAt, tendsto_nhds]; intro V hVo hz₀
  have hSub : ∀ᶠ θ in 𝓝 θ₀, correspondenceArgmax A F θ ⊆ V := by
    rw [← nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset (hU_open.mem_nhds hθ₀) hUS)]
    exact UpperHemicontinuousWithinAt.forall_isOpen (hZ_uhc θ₀ (hUS hθ₀)) V hVo
      (by rw [hsing θ₀ hθ₀, singleton_subset_iff]; exact hz₀)
  filter_upwards [hU_open.mem_nhds hθ₀, hSub] with θ hθU hθSub
  exact hθSub (by rw [hsing θ hθU]; exact mem_singleton _)

/-- Non-vacuity witness for `berge_maximum_kreps` on unbounded `A θ = Set.Ici 0`,
compact `B θ = Set.Icc 0 1`, and `F θ y = -(y - θ) ^ 2` over `S = Set.Icc (0 : ℝ) 1`. -/
theorem berge_maximum_kreps_witness :
    let S : Set ℝ := Set.Icc 0 1
    let A : ℝ → Set ℝ := fun _ ↦ Set.Ici 0
    let B : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
    let F : ℝ → ℝ → ℝ := fun θ y ↦ -(y - θ) ^ 2
    ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ) ∧
      IsSeqLowerSemicontinuous S A ∧ IsSeqUpperSemicontinuous S B ∧
      IsLocallyBoundedCorrespondence S B ∧ (∀ θ ∈ S, B θ ⊆ A θ) ∧
      (∀ θ ∈ S, (A θ).Nonempty) ∧ (∀ θ ∈ S, correspondenceArgmax A F θ ⊆ B θ) ∧
      (∀ θ ∈ S, (⨆ z ∈ B θ, (F θ z : EReal)) = ⨆ z ∈ A θ, (F θ z : EReal)) := by
  intro S A B F
  have hF : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ) :=
    (Continuous.neg ((continuous_snd.sub continuous_fst).pow 2)).continuousOn
  have hA_lsc : IsSeqLowerSemicontinuous S A :=
    fun _ _ y _ _ _ hy ↦ ⟨fun _ ↦ y, Eventually.of_forall fun _ ↦ hy, tendsto_const_nhds⟩
  have hB_usc : IsSeqUpperSemicontinuous S B :=
    fun _ _ _ _ _ _ _ hy hty ↦ isClosed_Icc.mem_of_tendsto hty (Eventually.of_forall hy)
  have hB_bdd : IsLocallyBoundedCorrespondence S B :=
    fun _ _ ↦ ⟨1, zero_lt_one, Set.Icc 0 1, Metric.isBounded_Icc 0 1, fun _ _ _ ↦ Subset.rfl⟩
  refine ⟨hF, hA_lsc, hB_usc, hB_bdd, fun _ _ ↦ Set.Icc_subset_Ici_self,
    fun _ _ ↦ ⟨0, le_rfl⟩, fun θ hθ z hz ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hge : -(θ - θ) ^ 2 ≤ -(z - θ) ^ 2 :=
      (mem_correspondenceArgmax_iff.mp hz).2 hθ.1
    have hsq : (z - θ) ^ 2 ≤ 0 := by linarith
    have hz_eq : z = θ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    exact hz_eq ▸ hθ
  · refine le_antisymm
      (iSup₂_le fun z hz ↦ le_iSup₂ (f := fun w _ ↦ (F θ w : EReal)) z hz.1)
      (iSup₂_le fun z _ ↦ le_trans
        (EReal.coe_le_coe_iff.mpr (show F θ z ≤ F θ θ by dsimp [F]; nlinarith [sq_nonneg (z - θ)]))
        (le_iSup₂ (f := fun w _ ↦ (F θ w : EReal)) θ hθ))

/-! ### Feasible-Flow Hemicontinuity and Equilibrium Continuity Relations -/

/-- Compact unit hypercube `[0, 1]^I` in `Flow GE GI T` containing every feasible flow. -/
def flowCube (GE GI : Type*) (T : ℕ) : Set (Flow GE GI T) := {y | ∀ p, y p ∈ Set.Icc (0 : ℝ) 1}
/-- Definitional equality for `flowCube`. -/
theorem flowCube_def (GE GI : Type*) (T : ℕ) :
    flowCube GE GI T = {y | ∀ p, y p ∈ Set.Icc (0 : ℝ) 1} := by rfl
/-- Membership characterization for `flowCube`. -/
@[grind =]
theorem mem_flowCube_iff {GE GI : Type*} {T : ℕ} {y : Flow GE GI T} :
    y ∈ flowCube GE GI T ↔ ∀ p, y p ∈ Set.Icc (0 : ℝ) 1 := by exact Iff.rfl

/-- `flowCube GE GI T` is compact in `Flow GE GI T`. -/
theorem isCompact_flowCube (GE GI : Type*) (T : ℕ) : IsCompact (flowCube GE GI T) := by
  rw [← show (WithLp.toLp 2 ''
      Set.pi Set.univ fun _ : (GE ⊕ GI) × (Fin T × Fin 2) ↦ Set.Icc (0 : ℝ) 1) =
      flowCube GE GI T from by
    ext y; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, mem_flowCube_iff]
    exact ⟨fun ⟨f, hf, hfy⟩ p ↦ hfy ▸ hf p, fun hy ↦ ⟨WithLp.ofLp y, hy, rfl⟩⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Every feasible flow lies in `flowCube GE GI T`. -/
theorem feasibleFlows_subset_flowCube {GE GI : Type*} {T : ℕ} {τ : Fin T → ℝ} {B : ℝ} :
    feasibleFlows GE GI τ B ⊆ flowCube GE GI T := fun _ hy p ↦ mem_Icc_of_mem_feasibleFlows hy p

/-- Upper hemicontinuity of `p ↦ feasibleFlows GE GI p.1 p.2` on any parameter set `S`. -/
theorem upperHemicontinuousOn_feasibleFlows (GE GI : Type*) {T : ℕ} (S : Set (CBCPParams T)) :
    UpperHemicontinuousOn (fun p : CBCPParams T ↦ feasibleFlows GE GI p.1 p.2) S := by
  refine upperHemicontinuousOn_of_isCompact_of_isClosed_graph (isCompact_flowCube GE GI T)
    (fun _ _ ↦ feasibleFlows_subset_flowCube) ?_
  have hclosed : IsClosed
      {q : CBCPParams T × Flow GE GI T | q.2 ∈ feasibleFlows GE GI q.1.1 q.1.2} := by
    rw [show {q : CBCPParams T × Flow GE GI T | q.2 ∈ feasibleFlows GE GI q.1.1 q.1.2} =
      (⋂ p : (GE ⊕ GI) × (Fin T × Fin 2),
          (fun q : CBCPParams T × Flow GE GI T ↦ q.2 p) ⁻¹' Set.Ici 0) ∩
        (⋂ g : GE ⊕ GI, ⋂ t : Fin T,
          (fun q : CBCPParams T × Flow GE GI T ↦ q.2 (g, t, 0) + q.2 (g, t, 1)) ⁻¹' {1}) ∩
        ⋂ g : GE, {q : CBCPParams T × Flow GE GI T |
          ∑ t : Fin T, q.1.1 t * q.2 (.inl g, t, 0) ≤ q.1.2} from by
      ext q; simp only [Set.mem_ofPred_eq, mem_feasibleFlows_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff, and_assoc]]
    refine ((isClosed_iInter fun p ↦ isClosed_Ici.preimage
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) p).comp continuous_snd)).inter
      (isClosed_iInter fun g ↦ isClosed_iInter fun t ↦ isClosed_singleton.preimage
        (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (g, t, 0)).comp continuous_snd).add
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) (g, t, 1)).comp continuous_snd)))).inter
      (isClosed_iInter fun g ↦ isClosed_le (continuous_finsetSum Finset.univ fun t _ ↦
        ((continuous_apply t).comp (continuous_fst.comp continuous_fst)).mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
            ((Sum.inl g, t, 0) : (GE ⊕ GI) × Fin T × Fin 2)).comp continuous_snd))
        (continuous_snd.comp continuous_fst))
  exact hclosed.preimage (continuous_subtype_val.prodMap continuous_subtype_val)

/-- Lower hemicontinuity of `p ↦ feasibleFlows GE GI p.1 p.2` on `positiveCBCPSet T`. -/
theorem lowerHemicontinuousOn_feasibleFlows (GE GI : Type*) [Finite GE] {T : ℕ} :
    LowerHemicontinuousOn (fun p : CBCPParams T ↦ feasibleFlows GE GI p.1 p.2)
      (positiveCBCPSet T) := by
  classical
  rw [lowerHemicontinuousOn_iff]; intro p₀ hp₀
  rw [lowerHemicontinuousWithinAt_iff]; intro U hUo ⟨y₀, hy₀_feas, hy₀_U⟩
  let s₀ : GE → ℝ := fun g ↦ ∑ t : Fin T, p₀.1 t * y₀ (.inl g, t, 0)
  let denom : GE → CBCPParams T → ℝ := fun g p ↦ ∑ t : Fin T, p.1 t * y₀ (.inl g, t, 0)
  let α : GE → CBCPParams T → ℝ := fun g p ↦ if s₀ g = 0 then 1 else min 1 (p.2 / denom g p)
  let yMap : CBCPParams T → Flow GE GI T := fun p ↦ WithLp.toLp 2 fun q ↦ match q.1 with
    | .inl g => if q.2.2 = 0 then α g p * y₀ (.inl g, q.2.1, 0)
        else 1 - α g p * y₀ (.inl g, q.2.1, 0)
    | .inr g => y₀ (.inr g, q.2)
  have hyMap_inl : ∀ p g t, yMap p (.inl g, t, 0) = α g p * y₀ (.inl g, t, 0) ∧
      yMap p (.inl g, t, 1) = 1 - α g p * y₀ (.inl g, t, 0) := fun p g t ↦
    ⟨rfl, by dsimp only [yMap]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]⟩
  have hy₀_mem := mem_feasibleFlows_iff.mp hy₀_feas
  have hs₀_nn : ∀ g : GE, 0 ≤ s₀ g := fun g ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp₀.1 t).le (hy₀_mem.1 (.inl g, t, 0))
  have hzero : ∀ g : GE, s₀ g = 0 → ∀ t : Fin T, y₀ (.inl g, t, 0) = 0 := fun g hg0 t ↦
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_nonneg (hp₀.1 s).le
      (hy₀_mem.1 (.inl g, s, 0))).mp hg0 t (Finset.mem_univ t))).resolve_left (hp₀.1 t).ne'
  have hα_p0 : ∀ g : GE, α g p₀ = 1 := fun g ↦ by
    by_cases hg0 : s₀ g = 0; · simp only [α, hg0, ↓reduceIte]
    · have hdiv : 1 ≤ p₀.2 / denom g p₀ :=
        (one_le_div (lt_of_le_of_ne (hs₀_nn g) (Ne.symm hg0))).mpr (hy₀_mem.2.2 g)
      simp only [α, hg0, ↓reduceIte, min_eq_left hdiv]
  have hyMap_p0 : yMap p₀ = y₀ := by
    ext ⟨q, t, e⟩; cases q with
    | inr g => rfl
    | inl g =>
      rcases e with ⟨_ | _ | _, _⟩
      · change yMap p₀ (.inl g, t, 0) = y₀ (.inl g, t, 0)
        rw [(hyMap_inl p₀ g t).1, hα_p0 g, one_mul]
      · change yMap p₀ (.inl g, t, 1) = y₀ (.inl g, t, 1)
        rw [(hyMap_inl p₀ g t).2, hα_p0 g, one_mul]; linarith [hy₀_mem.2.1 (.inl g) t]
      · omega
  have hdenom_cont : ∀ g : GE, Continuous (denom g) := fun g ↦ continuous_finsetSum Finset.univ
    fun t _ ↦ ((continuous_apply t).comp continuous_fst).mul continuous_const
  have hα_cont : ∀ g : GE, ContinuousAt (α g) p₀ := fun g ↦ by
    by_cases hg0 : s₀ g = 0; · simp only [α, hg0, ↓reduceIte]; exact continuousAt_const
    · have hmin : ContinuousAt (fun p : CBCPParams T ↦ min 1 (p.2 / denom g p)) p₀ :=
        continuousAt_const.min (continuousAt_snd.div (hdenom_cont g).continuousAt hg0)
      simpa only [α, hg0, ↓reduceIte] using hmin
  have hyMap_cont : ContinuousAt yMap p₀ :=
    (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun ⟨q, _, _⟩ ↦ by
      cases q with
      | inr g => exact continuousAt_const
      | inl g => dsimp only; split_ifs <;>
        [exact (hα_cont g).mul continuousAt_const;
         exact continuousAt_const.sub ((hα_cont g).mul continuousAt_const)])
  have hev_denom : ∀ᶠ p in 𝓝 p₀, ∀ g : GE, s₀ g ≠ 0 → 0 < denom g p := by
    rw [Filter.eventually_all]; intro g; by_cases hg0 : s₀ g = 0
    · exact Eventually.of_forall fun _ hne ↦ absurd hg0 hne
    · exact (continuousAt_const.eventually_lt (hdenom_cont g).continuousAt
        (lt_of_le_of_ne (hs₀_nn g) (Ne.symm hg0))).mono fun _ hp _ ↦ hp
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hyMap_cont.preimage_mem_nhds
    (by rw [hyMap_p0]; exact hUo.mem_nhds hy₀_U)), nhdsWithin_le_nhds hev_denom] with
      p hpS hpU hpDenom
  refine ⟨yMap p, mem_feasibleFlows_iff.mpr ⟨?_, ?_, ?_⟩, hpU⟩
  · have hα_bnd : ∀ g : GE, 0 ≤ α g p ∧ α g p ≤ 1 := fun g ↦ by
      by_cases hg0 : s₀ g = 0; · simp only [α, hg0, ↓reduceIte]; exact ⟨zero_le_one, le_rfl⟩
      · simp only [α, hg0, ↓reduceIte]
        exact ⟨le_min zero_le_one (div_nonneg hpS.2 (hpDenom g hg0).le), min_le_left _ _⟩
    intro ⟨q, t, e⟩; cases q with
    | inr g => exact hy₀_mem.1 (.inr g, t, e)
    | inl g =>
      have hy0 := mem_Icc_of_mem_feasibleFlows hy₀_feas (.inl g, t, 0)
      rcases e with ⟨_ | _ | _, _⟩
      · change 0 ≤ yMap p (.inl g, t, 0); rw [(hyMap_inl p g t).1]
        exact mul_nonneg (hα_bnd g).1 hy0.1
      · change 0 ≤ yMap p (.inl g, t, 1); rw [(hyMap_inl p g t).2, sub_nonneg]
        simpa only [one_mul] using mul_le_mul (hα_bnd g).2 hy0.2 hy0.1 zero_le_one
      · omega
  · intro q t; cases q with
    | inl g => rw [(hyMap_inl p g t).1, (hyMap_inl p g t).2]; ring
    | inr g => exact hy₀_mem.2.1 (.inr g) t
  · intro g; by_cases hg0 : s₀ g = 0
    · rw [Finset.sum_eq_zero fun t _ ↦ by
        rw [(hyMap_inl p g t).1, hzero g hg0 t, mul_zero, mul_zero]]; exact hpS.2
    · have hd : 0 < denom g p := hpDenom g hg0
      calc ∑ t : Fin T, p.1 t * yMap p (.inl g, t, 0)
          = ∑ t : Fin T, α g p * (p.1 t * y₀ (.inl g, t, 0)) :=
            Finset.sum_congr rfl fun t _ ↦ by rw [(hyMap_inl p g t).1]; ring
        _ = α g p * denom g p := by rw [← Finset.mul_sum]
        _ ≤ (p.2 / denom g p) * denom g p := mul_le_mul_of_nonneg_right
            (by simp only [α, hg0, ↓reduceIte]; exact min_le_right _ _) hd.le
        _ = p.2 := div_mul_cancel₀ p.2 hd.ne'

/-- Local boundedness of `feasibleFlows` on any parameter set `S`. -/
theorem isLocallyBoundedCorrespondence_feasibleFlows (GE GI : Type*) [Finite GE] [Finite GI]
    {T : ℕ} (S : Set (CBCPParams T)) :
    IsLocallyBoundedCorrespondence S (fun p : CBCPParams T ↦ feasibleFlows GE GI p.1 p.2) := by
  have := Fintype.ofFinite GE; have := Fintype.ofFinite GI
  exact fun _ _ ↦ ⟨1, zero_lt_one, flowCube GE GI T, (isCompact_flowCube GE GI T).isBounded,
    fun _ _ _ ↦ feasibleFlows_subset_flowCube⟩

/-- Sequential upper semicontinuity of `feasibleFlows` on any parameter set `S`. -/
theorem isSeqUpperSemicontinuous_feasibleFlows (GE GI : Type*) {T : ℕ} (S : Set (CBCPParams T)) :
    IsSeqUpperSemicontinuous S (fun p : CBCPParams T ↦ feasibleFlows GE GI p.1 p.2) :=
  isSeqUpperSemicontinuous_of_upperHemicontinuousOn (upperHemicontinuousOn_feasibleFlows GE GI S)
    fun p _ ↦ isClosed_feasibleFlows GE GI p.1 p.2

/-- Sequential lower semicontinuity of `feasibleFlows` on `positiveCBCPSet T`. -/
theorem isSeqLowerSemicontinuous_feasibleFlows (GE GI : Type*) [Finite GE] [Finite GI] {T : ℕ} :
    IsSeqLowerSemicontinuous (positiveCBCPSet T)
      (fun p : CBCPParams T ↦ feasibleFlows GE GI p.1 p.2) :=
  lowerHemicontinuousOn_implies_isSeqLowerSemicontinuous (lowerHemicontinuousOn_feasibleFlows GE GI)

/-- Every CBCP equilibrium belongs to `feasibleFlows`. -/
theorem equilibriumSet_subset_feasibleFlows {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (p : CBCPParams T) :
    equilibriumSet GE GI v l p ⊆ feasibleFlows GE GI p.1 p.2 := fun _ hy ↦ by
  rw [mem_equilibriumSet_iff, isCBCPEquilibrium_def] at hy; exact hy.1

/-- `equilibriumSet GE GI v l p` is compact under positive VoTs, time-invariant eligible VoTs,
and continuous monotone latencies on `Set.Ici 0`. -/
theorem isCompact_equilibriumSet {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    (p : CBCPParams T) : IsCompact (equilibriumSet GE GI v l p) := by
  rw [equilibriumSet_eq_correspondenceArgmin hv_pos hv_time hl_cont hl_mono]
  exact isCompact_correspondenceArgmin_of_continuousOn (isCompact_feasibleFlows GE GI p.1 p.2)
    (continuousOn_convexProgramObj v hl_cont p.1 p.2)

/-- `equilibriumSet GE GI v l p` is closed in `Flow GE GI T`. -/
theorem isClosed_equilibriumSet {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    (p : CBCPParams T) : IsClosed (equilibriumSet GE GI v l p) :=
  (isCompact_equilibriumSet hv_pos hv_time hl_cont hl_mono p).isClosed

/-- Upper hemicontinuity of `equilibriumSet` on any `S ⊆ positiveCBCPSet T`. -/
theorem upperHemicontinuousOn_equilibriumSet {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    {S : Set (CBCPParams T)} (hS : S ⊆ positiveCBCPSet T) :
    UpperHemicontinuousOn (equilibriumSet GE GI v l) S := by
  rw [show equilibriumSet GE GI v l = correspondenceArgmin (fun q : CBCPParams T ↦
    feasibleFlows GE GI q.1 q.2) (fun q y ↦ convexProgramObj v l q.1 y) from funext fun p ↦
      equilibriumSet_eq_correspondenceArgmin hv_pos hv_time hl_cont hl_mono p]
  exact upperHemicontinuousOn_correspondenceArgmin (upperHemicontinuousOn_feasibleFlows GE GI S)
    ((lowerHemicontinuousOn_feasibleFlows GE GI).mono hS)
    (fun p _ ↦ isCompact_feasibleFlows GE GI p.1 p.2) (fun p _ _ hy ↦ edgeFlow_nonneg hy)
    ((continuousOn_convexProgramObj_params v hl_cont).mono
      (Set.prod_mono (subset_univ S) Subset.rfl))

/-- Sequential upper semicontinuity of `equilibriumSet` on any `S ⊆ positiveCBCPSet T`. -/
theorem isSeqUpperSemicontinuous_equilibriumSet {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    {S : Set (CBCPParams T)} (hS : S ⊆ positiveCBCPSet T) :
    IsSeqUpperSemicontinuous S (equilibriumSet GE GI v l) :=
  isSeqUpperSemicontinuous_of_upperHemicontinuousOn
    (upperHemicontinuousOn_equilibriumSet hv_pos hv_time hl_cont hl_mono hS)
    fun p _ ↦ isClosed_equilibriumSet hv_pos hv_time hl_cont hl_mono p

/-- Local boundedness of `equilibriumSet` on any `S : Set (CBCPParams T)`. -/
theorem isLocallyBoundedCorrespondence_equilibriumSet {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} (v : Fin T → GE ⊕ GI → ℝ) (l : Fin 2 → ℝ → ℝ) (S : Set (CBCPParams T)) :
    IsLocallyBoundedCorrespondence S (equilibriumSet GE GI v l) := fun _ _ ↦ ⟨1, zero_lt_one,
  flowCube GE GI T, (isCompact_flowCube GE GI T).isBounded, fun p' _ _ ↦
    (equilibriumSet_subset_feasibleFlows v l p').trans feasibleFlows_subset_flowCube⟩

/-- Continuity of `p ↦ uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2` on `S ⊆ positiveCBCPSet T`. -/
theorem continuousOn_uniqueEquilibriumEdgeFlow {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {S : Set (CBCPParams T)}
    (hS : S ⊆ positiveCBCPSet T) :
    ContinuousOn (fun p : CBCPParams T ↦ uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2) S := by
  have hUhc := upperHemicontinuousOn_equilibriumSet hv_pos hv_time hl_cont
    (fun e ↦ (hl_strict e).monotoneOn) hS
  intro p₀ hp₀; rw [ContinuousWithinAt, tendsto_nhds]; intro U hUo hx₀
  have hsub : equilibriumSet GE GI v l p₀ ⊆ edgeFlow (GE := GE) (GI := GI) (T := T) ⁻¹' U :=
    fun y hy ↦ by rw [mem_preimage, uniqueEquilibriumEdgeFlow_spec hv_pos hl_strict
      (fun t ↦ ((hS hp₀).1 t).le) (hS hp₀).2 hy]; exact hx₀
  filter_upwards [self_mem_nhdsWithin, UpperHemicontinuousWithinAt.forall_isOpen (hUhc p₀ hp₀) _
    (hUo.preimage continuous_edgeFlow) hsub] with p hpS hpSub
  obtain ⟨y, hy⟩ := exists_isCBCPEquilibrium GE GI v hl_cont p.1 (hS hpS).2
  rw [mem_preimage, ← uniqueEquilibriumEdgeFlow_spec hv_pos hl_strict
    (fun t ↦ ((hS hpS).1 t).le) (hS hpS).2 hy]; exact hpSub hy

/-- Open-subset continuity of `uniqueEquilibriumEdgeFlow` over any open `U ⊆ FU` with
`FU ⊆ positiveCBCPSet T`. -/
theorem continuousOn_uniqueEquilibriumEdgeFlow_open {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {FU U : Set (CBCPParams T)}
    (hFU : FU ⊆ positiveCBCPSet T) (hU_open : IsOpen U) (hU_sub : U ⊆ FU) :
    ContinuousOn (fun p : CBCPParams T ↦ uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2) U :=
  hU_open.continuousOn_iff.mpr fun p₀ hp₀ ↦
    (continuousOn_uniqueEquilibriumEdgeFlow hv_pos hv_time hl_cont hl_strict
      (hU_sub.trans hFU) p₀ hp₀).continuousAt (hU_open.mem_nhds hp₀)

/-- Continuity of a singleton equilibrium selection `yStar` on `S ⊆ positiveCBCPSet T`. -/
theorem continuousOn_equilibriumFlow_of_singleton {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    {S : Set (CBCPParams T)} (hS : S ⊆ positiveCBCPSet T) {yStar : CBCPParams T → Flow GE GI T}
    (hsing : ∀ p ∈ S, equilibriumSet GE GI v l p = {yStar p}) : ContinuousOn yStar S := by
  have hUhc := upperHemicontinuousOn_equilibriumSet hv_pos hv_time hl_cont hl_mono hS
  intro p₀ hp₀; rw [ContinuousWithinAt, tendsto_nhds]; intro U hUo hy₀
  filter_upwards [self_mem_nhdsWithin, UpperHemicontinuousWithinAt.forall_isOpen (hUhc p₀ hp₀) U
    hUo (by rw [hsing p₀ hp₀, singleton_subset_iff]; exact hy₀)] with p hpS hpSub
  exact hpSub (by rw [hsing p hpS]; exact mem_singleton _)

/-- Open-subset continuity of a singleton equilibrium selection `yStar` over any open `U ⊆ FU`
with `FU ⊆ positiveCBCPSet T`. -/
theorem continuousOn_equilibriumFlow_of_singleton_open {GE GI : Type*} [Fintype GE] [Fintype GI]
    {T : ℕ} {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g)
    (hv_time : ∀ (g : GE) (t₁ t₂ : Fin T), v t₁ (.inl g) = v t₂ (.inl g)) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0)) (hl_mono : ∀ e, MonotoneOn (l e) (Set.Ici 0))
    {FU U : Set (CBCPParams T)} (hFU : FU ⊆ positiveCBCPSet T) (hU_open : IsOpen U)
    (hU_sub : U ⊆ FU) {yStar : CBCPParams T → Flow GE GI T}
    (hsing : ∀ p ∈ U, equilibriumSet GE GI v l p = {yStar p}) : ContinuousOn yStar U :=
  hU_open.continuousOn_iff.mpr fun p₀ hp₀ ↦
    (continuousOn_equilibriumFlow_of_singleton hv_pos hv_time hl_cont hl_mono
      (hU_sub.trans hFU) hsing p₀ hp₀).continuousAt (hU_open.mem_nhds hp₀)

/-- Nonnegativity of all coordinates of `uniqueEquilibriumEdgeFlow` on `positiveCBCPSet T`. -/
theorem uniqueEquilibriumEdgeFlow_nonneg {GE GI : Type*} [Fintype GE] [Fintype GI] {T : ℕ}
    {v : Fin T → GE ⊕ GI → ℝ} (hv_pos : ∀ t g, 0 < v t g) {l : Fin 2 → ℝ → ℝ}
    (hl_cont : ∀ e, ContinuousOn (l e) (Set.Ici 0))
    (hl_strict : ∀ e, StrictMonoOn (l e) (Set.Ici 0)) {p : CBCPParams T}
    (hp : p ∈ positiveCBCPSet T) (e : Fin 2) (t : Fin T) :
    0 ≤ uniqueEquilibriumEdgeFlow GE GI v l p.1 p.2 (e, t) := by
  rw [mem_positiveCBCPSet_iff] at hp
  obtain ⟨y, hy⟩ := exists_isCBCPEquilibrium GE GI v hl_cont p.1 hp.2
  rw [← uniqueEquilibriumEdgeFlow_spec hv_pos hl_strict (fun t ↦ (hp.1 t).le) hp.2 hy]
  rw [isCBCPEquilibrium_def] at hy
  exact edgeFlow_nonneg hy.1 e t

end Papers.arxiv_2210_15907
