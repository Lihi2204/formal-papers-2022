module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Brazas, "Constructing arcs from
   paths using Zorn's Lemma", arXiv:2207.07242v1, https://arxiv.org/abs/2207.07242, DOI:
   https://doi.org/10.1216/rmj.2024.54.965. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Zorn
public import Mathlib.Topology.Order.MonotoneContinuity
public import Papers.arxiv_2207_07242.Defs
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Collapsing Functions, Loop-Reductions, Maximal Loop-Cancellations, and Theorem 1

Section 1 (lines 121–159) of Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma*
(`arXiv:2207.07242v1`):

- Collapsing functions $\Gamma_{\mathscr{U}} : [0, 1] \to [0, 1]$ for collections of open intervals
  with pairwise-disjoint closures (`IsCollapsingFunction`), uniqueness up to increasing
  homeomorphism (`IsCollapsingFunction.exists_homeomorph_comp_eq`), the ternary Cantor function
  example (`cantorUnitInterval`), and existence of collapsing functions
  (`exists_isCollapsingFunction`, `LoopCancellation.IsCollapsible.exists_isCollapsingFunction`).
- Collapsed paths $\alpha_{\mathscr{U}}$ (`LoopCancellation.collapsedPath`) and
  $\mathscr{U}$-reductions $\beta$ with $\beta \circ \Gamma_{\mathscr{U}} = \alpha_{\mathscr{U}}$
  (`LoopCancellation.IsReductionWith`, `LoopCancellation.IsReduction`, Section 1, Definition 4),
  together with uniqueness up to reparameterization
  (`LoopCancellation.isReparameterization_of_isReduction`).
- Injectivity of $\mathscr{U}$-reductions for maximal loop-cancellations (Proposition 1,
  `LoopCancellation.injective_of_isReduction_of_isMaximal`).
- Existence of a maximal loop-cancellation via Zorn's Lemma in any space that permits loop deletion
  (Lemma 3, `exists_isMaximal_loopCancellation`).
- Proof of Theorem 1 (`\label{hausdorfftheorem}`,
  `arcwiseConnectedSpace_of_isPathConnectedSpace_of_t2Space`): every path-connected Hausdorff space
  is arcwise connected.
-/

public section

open Filter Function Order Set Topology
open scoped unitInterval

namespace Papers.arxiv_2207_07242

variable {X : Type*} [TopologicalSpace X]

private theorem LoopCancellation.pairwiseDisjoint {x y : X} {α : Path x y}
    (𝒰 : LoopCancellation α) : 𝒰.intervals.PairwiseDisjoint id :=
  ((isLoopCancellation_iff α 𝒰.intervals).mp 𝒰.isLoopCancellation).1

private theorem LoopCancellation.exists_Ioo {x y : X} {α : Path x y}
    (𝒰 : LoopCancellation α) {U : Set I} (hU : U ∈ 𝒰.intervals) :
    ∃ a b : I, a < b ∧ U = Ioo a b ∧ α a = α b :=
  ((isLoopCancellation_iff α 𝒰.intervals).mp 𝒰.isLoopCancellation).2 U hU

/-! ### Collapsing functions and uniqueness up to increasing homeomorphism -/

/-- A collection $\mathscr{U}$ of subsets of $[0, 1]$ is a *collapsible open-interval collection*
if every $U \in \mathscr{U}$ is a nonempty open interval $(a, b)$ ($a < b$),
$\mathscr{U} \neq \{(0, 1)\}$, and the elements of $\mathscr{U}$ have pairwise-disjoint closures
(Section 1, L113-121). -/
def IsCollapsibleIntervalCollection (𝒰 : Set (Set I)) : Prop :=
  (∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b) ∧
    𝒰 ≠ {Ioo (0 : I) 1} ∧ 𝒰.PairwiseDisjoint closure

theorem isCollapsibleIntervalCollection_def (𝒰 : Set (Set I)) :
    IsCollapsibleIntervalCollection 𝒰 =
      ((∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b) ∧
        𝒰 ≠ {Ioo (0 : I) 1} ∧ 𝒰.PairwiseDisjoint closure) := by rfl

@[simp]
theorem isCollapsibleIntervalCollection_iff (𝒰 : Set (Set I)) :
    IsCollapsibleIntervalCollection 𝒰 ↔
      (∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b) ∧
        𝒰 ≠ {Ioo (0 : I) 1} ∧ 𝒰.PairwiseDisjoint closure := by rfl

theorem LoopCancellation.IsCollapsible.isCollapsibleIntervalCollection
    {x y : X} {α : Path x y} {𝒰 : LoopCancellation α} (h𝒰 : 𝒰.IsCollapsible) :
    IsCollapsibleIntervalCollection 𝒰.intervals := by
  rw [LoopCancellation.isCollapsible_iff] at h𝒰
  refine ⟨fun U hU ↦ ?_, h𝒰.1, h𝒰.2⟩
  obtain ⟨a, b, hab, rfl, _⟩ := 𝒰.exists_Ioo hU
  exact ⟨a, b, hab, rfl⟩

/-- Section 1, L121: A function $\Gamma : [0, 1] \to [0, 1]$ is a *collapsing function* for a
collection $\mathscr{U}$ of open intervals in $[0, 1]$ if $\Gamma$ is continuous, non-decreasing,
and surjective, is constant on $\overline{U}$ for each $U \in \mathscr{U}$, and strictly separates
any two points $s < t$ not lying in a common closure $\overline{U}$ ($U \in \mathscr{U}$). -/
def IsCollapsingFunction (𝒰 : Set (Set I)) (Γ : I → I) : Prop :=
  Continuous Γ ∧ Monotone Γ ∧ Surjective Γ ∧
    (∀ U ∈ 𝒰, ∀ s ∈ closure U, ∀ t ∈ closure U, Γ s = Γ t) ∧
    (∀ ⦃s t : I⦄, s < t → (¬ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U) → Γ s < Γ t)

theorem isCollapsingFunction_def (𝒰 : Set (Set I)) (Γ : I → I) :
    IsCollapsingFunction 𝒰 Γ =
      (Continuous Γ ∧ Monotone Γ ∧ Surjective Γ ∧
        (∀ U ∈ 𝒰, ∀ s ∈ closure U, ∀ t ∈ closure U, Γ s = Γ t) ∧
        (∀ ⦃s t : I⦄, s < t → (¬ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U) → Γ s < Γ t)) := by
  rfl

@[simp]
theorem isCollapsingFunction_iff (𝒰 : Set (Set I)) (Γ : I → I) :
    IsCollapsingFunction 𝒰 Γ ↔
      Continuous Γ ∧ Monotone Γ ∧ Surjective Γ ∧
        (∀ U ∈ 𝒰, ∀ s ∈ closure U, ∀ t ∈ closure U, Γ s = Γ t) ∧
        (∀ ⦃s t : I⦄, s < t → (¬ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U) → Γ s < Γ t) := by
  rfl

namespace IsCollapsingFunction

variable {𝒰 : Set (Set I)} {Γ Γ' : I → I}

theorem continuous (h : IsCollapsingFunction 𝒰 Γ) : Continuous Γ := h.1

theorem monotone (h : IsCollapsingFunction 𝒰 Γ) : Monotone Γ := h.2.1

theorem surjective (h : IsCollapsingFunction 𝒰 Γ) : Surjective Γ := h.2.2.1

theorem eq_of_mem_closure (h : IsCollapsingFunction 𝒰 Γ) {U : Set I} (hU : U ∈ 𝒰)
    {s t : I} (hs : s ∈ closure U) (ht : t ∈ closure U) : Γ s = Γ t :=
  h.2.2.2.1 U hU s hs t ht

theorem lt_of_lt_of_not_mem_closure (h : IsCollapsingFunction 𝒰 Γ) {s t : I} (hst : s < t)
    (hnot : ¬ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U) : Γ s < Γ t :=
  h.2.2.2.2 hst hnot

/-- Section 1, L121: A collapsing function $\Gamma_{\mathscr{U}}$ is strictly increasing on
$[0, 1] \setminus \bigcup \{\overline{U} \mid U \in \mathscr{U}\}$. -/
theorem strictMonoOn_compl_biUnion_closure (h : IsCollapsingFunction 𝒰 Γ) :
    StrictMonoOn Γ ((⋃ U ∈ 𝒰, closure U)ᶜ) := fun _ hs _ _ hst ↦
  h.lt_of_lt_of_not_mem_closure hst fun ⟨_, hU, hsU, _⟩ ↦ hs (mem_biUnion hU hsU)

theorem apply_zero (h : IsCollapsingFunction 𝒰 Γ) : Γ 0 = 0 := by
  obtain ⟨t, ht⟩ := h.surjective 0
  exact le_antisymm ((h.monotone t.2.1).trans_eq ht) (Γ 0).2.1

theorem apply_one (h : IsCollapsingFunction 𝒰 Γ) : Γ 1 = 1 := by
  obtain ⟨t, ht⟩ := h.surjective 1
  exact le_antisymm (Γ 1).2.2 (ht.symm.trans_le (h.monotone t.2.2))

theorem eq_iff (h : IsCollapsingFunction 𝒰 Γ) {s t : I} :
    Γ s = Γ t ↔ s = t ∨ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases lt_trichotomy s t with hlt | rfl | hgt
    · by_contra hnot
      exact (h.lt_of_lt_of_not_mem_closure hlt fun hU ↦ hnot (Or.inr hU)).ne heq
    · exact Or.inl rfl
    · by_contra hnot
      exact (h.lt_of_lt_of_not_mem_closure hgt fun ⟨U, hU, htU, hsU⟩ ↦
        hnot (Or.inr ⟨U, hU, hsU, htU⟩)).ne heq.symm
  · rintro (rfl | ⟨U, hU, hsU, htU⟩)
    · rfl
    · exact h.eq_of_mem_closure hU hsU htU

theorem lt_iff (h : IsCollapsingFunction 𝒰 Γ) {s t : I} :
    Γ s < Γ t ↔ s < t ∧ ¬ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U := by
  refine ⟨fun hlt ↦ ⟨?_, fun ⟨U, hU, hsU, htU⟩ ↦ hlt.ne (h.eq_of_mem_closure hU hsU htU)⟩,
    fun ⟨hst, hnot⟩ ↦ h.lt_of_lt_of_not_mem_closure hst hnot⟩
  by_contra hge
  exact hlt.not_ge (h.monotone (not_lt.mp hge))

theorem le_iff (h : IsCollapsingFunction 𝒰 Γ) {s t : I} :
    Γ s ≤ Γ t ↔ s ≤ t ∨ ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U := by
  rw [le_iff_lt_or_eq, h.lt_iff, h.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hlt, _⟩ | rfl | hU)
    · exact Or.inl hlt.le
    · exact Or.inl le_rfl
    · exact Or.inr hU
  · rintro (hle | hU)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · by_cases hU : ∃ U ∈ 𝒰, s ∈ closure U ∧ t ∈ closure U
        · exact Or.inr (Or.inr hU)
        · exact Or.inl ⟨hlt, hU⟩
    · exact Or.inr (Or.inr hU)

/-- Every collapsing function $\Gamma : [0, 1] \to [0, 1]$ is a quotient map. -/
theorem isQuotientMap (h : IsCollapsingFunction 𝒰 Γ) : IsQuotientMap Γ :=
  h.continuous.isClosedMap.isQuotientMap h.continuous h.surjective

/-- Section 1, L121: If $\Gamma$ and $\Gamma'$ are two collapsing functions for $\mathscr{U}$,
then $h \circ \Gamma = \Gamma'$ for some strictly increasing homeomorphism
$h : [0, 1] \to [0, 1]$. -/
theorem exists_homeomorph_comp_eq (hΓ : IsCollapsingFunction 𝒰 Γ)
    (hΓ' : IsCollapsingFunction 𝒰 Γ') :
    ∃ h : I ≃ₜ I, StrictMono h ∧ h ∘ Γ = Γ' := by
  let toFun : I → I := fun y ↦ Γ' (surjInv hΓ.surjective y)
  let invFun : I → I := fun y ↦ Γ (surjInv hΓ'.surjective y)
  have h_comp : ∀ t : I, toFun (Γ t) = Γ' t := fun t ↦ by
    dsimp [toFun]; rw [hΓ'.eq_iff, ← hΓ.eq_iff]; exact surjInv_eq hΓ.surjective (Γ t)
  have h_inv_comp : ∀ t : I, invFun (Γ' t) = Γ t := fun t ↦ by
    dsimp [invFun]; rw [hΓ.eq_iff, ← hΓ'.eq_iff]; exact surjInv_eq hΓ'.surjective (Γ' t)
  have h_left : LeftInverse invFun toFun := fun y ↦ by
    conv_lhs => rw [← surjInv_eq hΓ.surjective y]
    rw [h_comp, h_inv_comp, surjInv_eq hΓ.surjective y]
  have h_right : RightInverse invFun toFun := fun y ↦ by
    conv_lhs => rw [← surjInv_eq hΓ'.surjective y]
    rw [h_inv_comp, h_comp, surjInv_eq hΓ'.surjective y]
  have h_cont : Continuous toFun := by
    rw [hΓ.isQuotientMap.continuous_iff, show toFun ∘ Γ = Γ' from funext h_comp]
    exact hΓ'.continuous
  have h_inv_cont : Continuous invFun := by
    rw [hΓ'.isQuotientMap.continuous_iff, show invFun ∘ Γ' = Γ from funext h_inv_comp]
    exact hΓ.continuous
  let h : I ≃ₜ I :=
    { toFun := toFun, invFun := invFun, left_inv := h_left, right_inv := h_right
      continuous_toFun := h_cont, continuous_invFun := h_inv_cont }
  have h_strict : StrictMono h := fun y₁ y₂ hy ↦ by
    change Γ' (surjInv hΓ.surjective y₁) < Γ' (surjInv hΓ.surjective y₂)
    rw [hΓ'.lt_iff, ← hΓ.lt_iff]
    simpa [surjInv_eq hΓ.surjective] using hy
  exact ⟨h, h_strict, funext h_comp⟩

end IsCollapsingFunction

/-! ### Ternary Cantor function on the unit interval (Section 1, L121) -/

/-- Section 1, L121: The ternary Cantor function restricted to a self-map of the unit interval
$[0, 1]$. -/
noncomputable def cantorUnitInterval (t : I) : I :=
  ⟨TauCeti.cantorFunction t, TauCeti.cantorFunction_nonneg t, TauCeti.cantorFunction_le_one t⟩

theorem cantorUnitInterval_def (t : I) :
    cantorUnitInterval t =
      ⟨TauCeti.cantorFunction t,
        TauCeti.cantorFunction_nonneg t, TauCeti.cantorFunction_le_one t⟩ := by
  rfl

@[simp]
theorem coe_cantorUnitInterval (t : I) :
    (cantorUnitInterval t : ℝ) = TauCeti.cantorFunction t := by rfl

@[simp]
theorem cantorUnitInterval_zero : cantorUnitInterval 0 = 0 := by ext; simp

@[simp]
theorem cantorUnitInterval_one : cantorUnitInterval 1 = 1 := by ext; simp

theorem continuous_cantorUnitInterval : Continuous cantorUnitInterval :=
  (TauCeti.continuous_cantorFunction.comp continuous_subtype_val).subtype_mk _

theorem monotone_cantorUnitInterval : Monotone cantorUnitInterval :=
  fun _ _ hab ↦ TauCeti.monotone_cantorFunction hab

theorem surjective_cantorUnitInterval : Surjective cantorUnitInterval := by
  intro y
  have hy : (y : ℝ) ∈ range TauCeti.cantorFunction := by
    rw [TauCeti.range_cantorFunction]; exact y.2
  rcases hy with ⟨x, hx⟩
  by_cases hx0 : x ≤ 0
  · refine ⟨0, Subtype.ext ?_⟩
    change TauCeti.cantorFunction (0 : ℝ) = y
    rw [TauCeti.cantorFunction_zero, ← hx, TauCeti.cantorFunction_of_nonpos hx0]
  · by_cases hx1 : 1 ≤ x
    · refine ⟨1, Subtype.ext ?_⟩
      change TauCeti.cantorFunction (1 : ℝ) = y
      rw [TauCeti.cantorFunction_one, ← hx, TauCeti.cantorFunction_of_one_le hx1]
    · push Not at hx0 hx1
      exact ⟨⟨x, hx0.le, hx1.le⟩, Subtype.ext hx⟩

/-- The ternary Cantor function is constant on the closure $[a, b]$ of any open interval
$(a, b) \subseteq [0, 1] \setminus C$ disjoint from the ternary Cantor set $C$. -/
theorem cantorUnitInterval_eq_on_closure_Ioo_of_disjoint_cantorSet {a b : I} (hab : a < b)
    (hdisj : ∀ t ∈ Ioo a b, (t : ℝ) ∉ cantorSet)
    {s t : I} (hs : s ∈ closure (Ioo a b)) (ht : t ∈ closure (Ioo a b)) :
    cantorUnitInterval s = cantorUnitInterval t := by
  obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo hab
  have hconst_Ioo : ∀ x ∈ Ioo (a : ℝ) (b : ℝ),
      TauCeti.cantorFunction x = TauCeti.cantorFunction m := by
    let U : Set ℝ := interior {x : ℝ | TauCeti.cantorFunction x = TauCeti.cantorFunction m}
    let V : Set ℝ := interior {x : ℝ | TauCeti.cantorFunction x ≠ TauCeti.cantorFunction m}
    have h_cov : Ioo (a : ℝ) (b : ℝ) ⊆ U ∪ V := by
      intro x hx
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨a.2.1.trans hx.1.le, hx.2.le.trans b.2.2⟩
      have h_ev := TauCeti.cantorFunction_eventuallyEq_of_notMem (hdisj ⟨x, hxI⟩ hx)
      by_cases hxm : TauCeti.cantorFunction x = TauCeti.cantorFunction m
      · refine Or.inl (mem_interior_iff_mem_nhds.mpr ?_)
        filter_upwards [h_ev] with y hy using hy.trans hxm
      · refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
        filter_upwards [h_ev] with y hy using fun h ↦ hxm (hy.symm.trans h)
    have hm_U : (m : ℝ) ∈ Ioo (a : ℝ) (b : ℝ) ∩ U := by
      have hm_ab : (m : ℝ) ∈ Ioo (a : ℝ) (b : ℝ) := hm
      rcases h_cov hm_ab with hU | hV
      · exact ⟨hm_ab, hU⟩
      · exact False.elim ((interior_subset hV) rfl)
    intro x hx
    by_contra hne
    have hx_V : x ∈ Ioo (a : ℝ) (b : ℝ) ∩ V := by
      rcases h_cov hx with hU | hV
      · exact False.elim (hne (interior_subset hU))
      · exact ⟨hx, hV⟩
    obtain ⟨z, _, hzU, hzV⟩ :=
      isPreconnected_Ioo (a := (a : ℝ)) (b := (b : ℝ)) U V
        isOpen_interior isOpen_interior h_cov ⟨m, hm_U⟩ ⟨x, hx_V⟩
    exact (interior_subset hzV) (interior_subset hzU)
  have h_cl : closure (Ioo a b) ⊆ {x : I | cantorUnitInterval x = cantorUnitInterval m} :=
    (isClosed_eq continuous_cantorUnitInterval continuous_const).closure_subset_iff.mpr
      fun x hx ↦ Subtype.ext (hconst_Ioo x hx)
  exact (h_cl hs).trans (h_cl ht).symm

/-! ### Existence of a collapsing function (Section 1, L121) -/

/-- Whether a point $x \in [0, 1]$ lies in the closure $[a, b]$ of some open interval
$(a, b) \in \mathscr{U}$ ($a < b$). -/
private def HasClosedInterval (𝒰 : Set (Set I)) (x : I) : Prop :=
  ∃ a b : I, a < b ∧ Ioo a b ∈ 𝒰 ∧ x ∈ Icc a b

/-- Left endpoint of the fiber of $x$ with respect to $\mathscr{U}$. -/
private noncomputable def leftEnd (𝒰 : Set (Set I)) (x : I) : I := by
  classical
  exact if h : HasClosedInterval 𝒰 x then Classical.choose h else x

/-- Right endpoint of the fiber of $x$ with respect to $\mathscr{U}$. -/
private noncomputable def rightEnd (𝒰 : Set (Set I)) (x : I) : I := by
  classical
  exact if h : HasClosedInterval 𝒰 x then Classical.choose (Classical.choose_spec h) else x

private theorem leftEnd_rightEnd_of_mem (𝒰 : Set (Set I)) (hdisj : 𝒰.PairwiseDisjoint closure)
    {a b x : I} (hab : a < b) (hU : Ioo a b ∈ 𝒰) (hx : x ∈ Icc a b) :
    leftEnd 𝒰 x = a ∧ rightEnd 𝒰 x = b := by
  have h : HasClosedInterval 𝒰 x := ⟨a, b, hab, hU, hx⟩
  simp only [leftEnd, rightEnd, h, ↓reduceDIte]
  set a' := Classical.choose h
  set b' := Classical.choose (Classical.choose_spec h)
  obtain ⟨hab', hU', hx'⟩ := Classical.choose_spec (Classical.choose_spec h)
  have h_eq : Ioo a' b' = Ioo a b := by
    by_contra hne
    have hcl := hdisj hU' hU hne
    rw [Function.onFun, closure_Ioo_unitInterval hab', closure_Ioo_unitInterval hab] at hcl
    exact Set.disjoint_left.mp hcl hx' hx
  exact (Ioo_eq_Ioo_iff_unitInterval hab' hab).mp h_eq

private theorem leftEnd_le_and_le_rightEnd (𝒰 : Set (Set I)) (x : I) :
    leftEnd 𝒰 x ≤ x ∧ x ≤ rightEnd 𝒰 x := by
  by_cases h : HasClosedInterval 𝒰 x
  · simp only [leftEnd, rightEnd, h, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec h)).2.2
  · simp [leftEnd, rightEnd, h]

private theorem hasClosedInterval_iff_exists_mem_closure {𝒰 : Set (Set I)}
    (h_ioo : ∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b) (x : I) :
    HasClosedInterval 𝒰 x ↔ ∃ U ∈ 𝒰, x ∈ closure U := by
  refine ⟨fun ⟨a, b, hab, hU, hx⟩ ↦ ⟨Ioo a b, hU, by rwa [closure_Ioo_unitInterval hab]⟩, ?_⟩
  rintro ⟨U, hU, hx⟩
  obtain ⟨a, b, hab, rfl⟩ := h_ioo U hU
  rw [closure_Ioo_unitInterval hab] at hx
  exact ⟨a, b, hab, hU, hx⟩

private theorem mem_Icc_leftEnd_rightEnd_iff {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x y : I} :
    y ∈ Icc (leftEnd 𝒰 x) (rightEnd 𝒰 x) ↔
      (x = y ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U) := by
  by_cases h : HasClosedInterval 𝒰 x
  · rcases h with ⟨a, b, hab, hU, hx⟩
    obtain ⟨hL, hR⟩ := leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hx
    rw [hL, hR]
    refine ⟨fun hy ↦ Or.inr ⟨Ioo a b, hU, by rwa [closure_Ioo_unitInterval hab],
      by rwa [closure_Ioo_unitInterval hab]⟩, ?_⟩
    rintro (rfl | ⟨U, hU', hxU, hyU⟩)
    · exact hx
    · obtain ⟨a', b', hab', rfl⟩ := h𝒰.1 U hU'
      have heq : Ioo a' b' = Ioo a b := by
        by_contra hne
        refine Set.disjoint_left.mp (h𝒰.2.2 hU' hU hne) hxU ?_
        rwa [closure_Ioo_unitInterval hab]
      rw [heq, closure_Ioo_unitInterval hab] at hyU
      exact hyU
  · have hL : leftEnd 𝒰 x = x := by simp [leftEnd, h]
    have hR : rightEnd 𝒰 x = x := by simp [rightEnd, h]
    rw [hL, hR, Icc_self, mem_singleton_iff]
    refine ⟨fun hy ↦ Or.inl hy.symm, ?_⟩
    rintro (rfl | ⟨U, hU, hxU, _⟩)
    · rfl
    · exact False.elim (h ((hasClosedInterval_iff_exists_mem_closure h𝒰.1 x).mpr ⟨U, hU, hxU⟩))

private theorem sameFiber_symm {𝒰 : Set (Set I)} {x y : I}
    (h : x = y ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U) :
    y = x ∨ ∃ U ∈ 𝒰, y ∈ closure U ∧ x ∈ closure U := by
  rcases h with rfl | ⟨U, hU, hxU, hyU⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨U, hU, hyU, hxU⟩

private theorem sameFiber_trans {𝒰 : Set (Set I)} (h𝒰 : IsCollapsibleIntervalCollection 𝒰)
    {x y z : I}
    (h₁ : x = y ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U)
    (h₂ : y = z ∨ ∃ U ∈ 𝒰, y ∈ closure U ∧ z ∈ closure U) :
    x = z ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ z ∈ closure U := by
  rw [← mem_Icc_leftEnd_rightEnd_iff h𝒰] at h₁ h₂ ⊢
  rcases (mem_Icc_leftEnd_rightEnd_iff h𝒰).mp h₁ with rfl | ⟨U, hU, hxU, hyU⟩
  · exact h₂
  · obtain ⟨a, b, hab, rfl⟩ := h𝒰.1 U hU
    rw [closure_Ioo_unitInterval hab] at hxU hyU
    obtain ⟨hLx, hRx⟩ := leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hxU
    obtain ⟨hLy, hRy⟩ := leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hyU
    rw [hLx, hRx]; rwa [hLy, hRy] at h₂

private theorem rightEnd_eq_rightEnd_iff {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x y : I} :
    rightEnd 𝒰 x = rightEnd 𝒰 y ↔
      (x = y ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U) := by
  have hRx : x = rightEnd 𝒰 x ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ rightEnd 𝒰 x ∈ closure U :=
    (mem_Icc_leftEnd_rightEnd_iff h𝒰).mp
      ⟨(leftEnd_le_and_le_rightEnd 𝒰 x).1.trans (leftEnd_le_and_le_rightEnd 𝒰 x).2, le_rfl⟩
  have hRy : y = rightEnd 𝒰 y ∨ ∃ U ∈ 𝒰, y ∈ closure U ∧ rightEnd 𝒰 y ∈ closure U :=
    (mem_Icc_leftEnd_rightEnd_iff h𝒰).mp
      ⟨(leftEnd_le_and_le_rightEnd 𝒰 y).1.trans (leftEnd_le_and_le_rightEnd 𝒰 y).2, le_rfl⟩
  refine ⟨fun hR ↦ sameFiber_trans h𝒰 (hR ▸ hRx) (sameFiber_symm hRy), ?_⟩
  rintro (rfl | ⟨U, hU, hxU, hyU⟩)
  · rfl
  · obtain ⟨a, b, hab, rfl⟩ := h𝒰.1 U hU
    rw [closure_Ioo_unitInterval hab] at hxU hyU
    rw [(leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hxU).2,
      (leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hyU).2]

private theorem leftEnd_eq_leftEnd_iff {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x y : I} :
    leftEnd 𝒰 x = leftEnd 𝒰 y ↔
      (x = y ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U) := by
  have hLx : x = leftEnd 𝒰 x ∨ ∃ U ∈ 𝒰, x ∈ closure U ∧ leftEnd 𝒰 x ∈ closure U :=
    (mem_Icc_leftEnd_rightEnd_iff h𝒰).mp
      ⟨le_rfl, (leftEnd_le_and_le_rightEnd 𝒰 x).1.trans (leftEnd_le_and_le_rightEnd 𝒰 x).2⟩
  have hLy : y = leftEnd 𝒰 y ∨ ∃ U ∈ 𝒰, y ∈ closure U ∧ leftEnd 𝒰 y ∈ closure U :=
    (mem_Icc_leftEnd_rightEnd_iff h𝒰).mp
      ⟨le_rfl, (leftEnd_le_and_le_rightEnd 𝒰 y).1.trans (leftEnd_le_and_le_rightEnd 𝒰 y).2⟩
  refine ⟨fun hL ↦ sameFiber_trans h𝒰 (hL ▸ hLx) (sameFiber_symm hLy), ?_⟩
  rintro (rfl | ⟨U, hU, hxU, hyU⟩)
  · rfl
  · obtain ⟨a, b, hab, rfl⟩ := h𝒰.1 U hU
    rw [closure_Ioo_unitInterval hab] at hxU hyU
    rw [(leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hxU).1,
      (leftEnd_rightEnd_of_mem 𝒰 h𝒰.2.2 hab hU hyU).1]

private theorem rightEnd_lt_leftEnd_iff {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x y : I} :
    rightEnd 𝒰 x < leftEnd 𝒰 y ↔
      x < y ∧ ¬ ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U := by
  refine ⟨fun hlt ↦ ⟨((leftEnd_le_and_le_rightEnd 𝒰 x).2.trans_lt hlt).trans_le
    (leftEnd_le_and_le_rightEnd 𝒰 y).1, fun hU ↦ ?_⟩, fun ⟨hxy, hnot⟩ ↦ ?_⟩
  · have hR : rightEnd 𝒰 x = rightEnd 𝒰 y := (rightEnd_eq_rightEnd_iff h𝒰).mpr (Or.inr hU)
    exact hlt.not_ge (hR ▸ (leftEnd_le_and_le_rightEnd 𝒰 y).1.trans
      (leftEnd_le_and_le_rightEnd 𝒰 y).2)
  · by_contra hge
    push Not at hge
    have h_not_mem : y ∉ Icc (leftEnd 𝒰 x) (rightEnd 𝒰 x) := by
      rw [mem_Icc_leftEnd_rightEnd_iff h𝒰]
      exact fun h ↦ h.elim (fun h1 ↦ hxy.ne h1) hnot
    have hRx_lt_y : rightEnd 𝒰 x < y := not_le.mp fun hy_le ↦
      h_not_mem ⟨(leftEnd_le_and_le_rightEnd 𝒰 x).1.trans hxy.le, hy_le⟩
    have hRx_mem_y : rightEnd 𝒰 x ∈ Icc (leftEnd 𝒰 y) (rightEnd 𝒰 y) :=
      ⟨hge, hRx_lt_y.le.trans (leftEnd_le_and_le_rightEnd 𝒰 y).2⟩
    have hRx_mem_x : rightEnd 𝒰 x ∈ Icc (leftEnd 𝒰 x) (rightEnd 𝒰 x) :=
      ⟨(leftEnd_le_and_le_rightEnd 𝒰 x).1.trans (leftEnd_le_and_le_rightEnd 𝒰 x).2, le_rfl⟩
    rcases sameFiber_trans h𝒰 ((mem_Icc_leftEnd_rightEnd_iff h𝒰).mp hRx_mem_x)
        (sameFiber_symm ((mem_Icc_leftEnd_rightEnd_iff h𝒰).mp hRx_mem_y)) with rfl | hU
    · exact hxy.ne rfl
    · exact hnot hU

private theorem rightEnd_mono {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) : Monotone (rightEnd 𝒰) := fun x y hxy ↦ by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_cases hU : ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U
    · exact ((rightEnd_eq_rightEnd_iff h𝒰).mpr (Or.inr hU)).le
    · exact (((rightEnd_lt_leftEnd_iff h𝒰).mpr ⟨hlt, hU⟩).trans_le
        ((leftEnd_le_and_le_rightEnd 𝒰 y).1.trans (leftEnd_le_and_le_rightEnd 𝒰 y).2)).le

private theorem leftEnd_mono {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) : Monotone (leftEnd 𝒰) := fun x y hxy ↦ by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_cases hU : ∃ U ∈ 𝒰, x ∈ closure U ∧ y ∈ closure U
    · exact ((leftEnd_eq_leftEnd_iff h𝒰).mpr (Or.inr hU)).le
    · exact (((leftEnd_le_and_le_rightEnd 𝒰 x).1.trans
        (leftEnd_le_and_le_rightEnd 𝒰 x).2).trans_lt
        ((rightEnd_lt_leftEnd_iff h𝒰).mpr ⟨hlt, hU⟩)).le

private theorem rightEnd_lt_leftEnd_of_rightEnd_lt_rightEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x y : I}
    (hlt : rightEnd 𝒰 x < rightEnd 𝒰 y) :
    rightEnd 𝒰 x < leftEnd 𝒰 y :=
  (rightEnd_lt_leftEnd_iff h𝒰).mpr
    ⟨not_le.mp fun hge ↦ hlt.not_ge (rightEnd_mono h𝒰 hge),
      fun hU ↦ hlt.ne ((rightEnd_eq_rightEnd_iff h𝒰).mpr (Or.inr hU))⟩

private theorem rightEnd_lt_leftEnd_of_leftEnd_lt_leftEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x y : I}
    (hlt : leftEnd 𝒰 x < leftEnd 𝒰 y) :
    rightEnd 𝒰 x < leftEnd 𝒰 y :=
  (rightEnd_lt_leftEnd_iff h𝒰).mpr
    ⟨not_le.mp fun hge ↦ hlt.not_ge (leftEnd_mono h𝒰 hge),
      fun hU ↦ hlt.ne ((leftEnd_eq_leftEnd_iff h𝒰).mpr (Or.inr hU))⟩

private theorem le_rightEnd_iff_rightEnd_le_rightEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {x a : I} :
    x ≤ rightEnd 𝒰 a ↔ rightEnd 𝒰 x ≤ rightEnd 𝒰 a :=
  ⟨fun hle ↦ not_lt.mp fun hlt ↦ ((rightEnd_lt_leftEnd_of_rightEnd_lt_rightEnd h𝒰 hlt).trans_le
    (leftEnd_le_and_le_rightEnd 𝒰 x).1).not_ge hle,
    fun hle ↦ (leftEnd_le_and_le_rightEnd 𝒰 x).2.trans hle⟩

private theorem leftEnd_le_iff_leftEnd_le_leftEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a x : I} :
    leftEnd 𝒰 a ≤ x ↔ leftEnd 𝒰 a ≤ leftEnd 𝒰 x :=
  ⟨fun hle ↦ not_lt.mp fun hlt ↦ ((leftEnd_le_and_le_rightEnd 𝒰 x).2.trans_lt
    (rightEnd_lt_leftEnd_of_leftEnd_lt_leftEnd h𝒰 hlt)).not_ge hle,
    fun hle ↦ hle.trans (leftEnd_le_and_le_rightEnd 𝒰 x).1⟩

private theorem rightEnd_zero_lt_leftEnd_one {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) :
    rightEnd 𝒰 0 < leftEnd 𝒰 1 := by
  rw [rightEnd_lt_leftEnd_iff h𝒰]
  refine ⟨zero_lt_one, fun ⟨U, hU, h0, h1⟩ ↦ ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := h𝒰.1 U hU
  rw [closure_Ioo_unitInterval hab] at h0 h1
  have ha : a = 0 := le_antisymm h0.1 a.2.1
  have hb : b = 1 := le_antisymm b.2.2 h1.2
  subst ha hb
  refine h𝒰.2.1 (Set.ext fun V ↦ ⟨fun hV ↦ ?_, fun hV ↦ (mem_singleton_iff.mp hV) ▸ hU⟩)
  rw [mem_singleton_iff]
  by_contra hne
  obtain ⟨c, d, hcd, rfl⟩ := h𝒰.1 V hV
  have hcl := h𝒰.2.2 hV hU hne
  rw [Function.onFun, closure_Ioo_unitInterval hcd, closure_Ioo_unitInterval zero_lt_one] at hcl
  exact Set.disjoint_left.mp hcl ⟨le_rfl, hcd.le⟩ ⟨c.2.1, c.2.2⟩

private noncomputable def midPoint (𝒰 : Set (Set I)) (a b : I) : I :=
  ⟨((rightEnd 𝒰 a : ℝ) + (leftEnd 𝒰 b : ℝ)) / 2,
    by linarith [(rightEnd 𝒰 a).2.1, (leftEnd 𝒰 b).2.1],
    by linarith [(rightEnd 𝒰 a).2.2, (leftEnd 𝒰 b).2.2]⟩

private theorem midPoint_spec {𝒰 : Set (Set I)} (h𝒰 : IsCollapsibleIntervalCollection 𝒰)
    {a b : I} (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) :
    rightEnd 𝒰 a < leftEnd 𝒰 (midPoint 𝒰 a b) ∧
      rightEnd 𝒰 (midPoint 𝒰 a b) < leftEnd 𝒰 b ∧
      a ≤ midPoint 𝒰 a b ∧ midPoint 𝒰 a b ≤ b ∧
      (leftEnd 𝒰 (midPoint 𝒰 a b) : ℝ) - rightEnd 𝒰 a ≤
        ((leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 a) / 2 ∧
      (leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 (midPoint 𝒰 a b) ≤
        ((leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 a) / 2 := by
  let m := midPoint 𝒰 a b
  have hRa_lt_m : (rightEnd 𝒰 a : ℝ) < (m : ℝ) := by
    dsimp [m, midPoint]; linarith [show (rightEnd 𝒰 a : ℝ) < leftEnd 𝒰 b from hab]
  have hm_lt_Lb : (m : ℝ) < (leftEnd 𝒰 b : ℝ) := by
    dsimp [m, midPoint]; linarith [show (rightEnd 𝒰 a : ℝ) < leftEnd 𝒰 b from hab]
  have h1 : rightEnd 𝒰 a < leftEnd 𝒰 m := (rightEnd_lt_leftEnd_iff h𝒰).mpr
    ⟨(leftEnd_le_and_le_rightEnd 𝒰 a).2.trans_lt hRa_lt_m, fun hU ↦
      hRa_lt_m.not_ge ((mem_Icc_leftEnd_rightEnd_iff h𝒰).mpr (Or.inr hU)).2⟩
  have h2 : rightEnd 𝒰 m < leftEnd 𝒰 b := (rightEnd_lt_leftEnd_iff h𝒰).mpr
    ⟨hm_lt_Lb.trans_le (leftEnd_le_and_le_rightEnd 𝒰 b).1, fun ⟨U, hU, hmU, hbU⟩ ↦
      hm_lt_Lb.not_ge ((mem_Icc_leftEnd_rightEnd_iff h𝒰).mpr (Or.inr ⟨U, hU, hbU, hmU⟩)).1⟩
  have hLm_le_m : (leftEnd 𝒰 m : ℝ) ≤ m := (leftEnd_le_and_le_rightEnd 𝒰 m).1
  have hm_le_Rm : (m : ℝ) ≤ rightEnd 𝒰 m := (leftEnd_le_and_le_rightEnd 𝒰 m).2
  refine ⟨h1, h2, (leftEnd_le_and_le_rightEnd 𝒰 a).2.trans hRa_lt_m.le,
    hm_lt_Lb.le.trans (leftEnd_le_and_le_rightEnd 𝒰 b).1, ?_, ?_⟩
  · dsimp [m, midPoint] at hLm_le_m ⊢; linarith
  · dsimp [m, midPoint] at hm_le_Rm ⊢; linarith

private noncomputable def dyadicStep (𝒰 : Set (Set I)) : ℕ → I → I → I → ℝ
  | 0, a, _, x => if x ≤ rightEnd 𝒰 a then 0 else 1
  | n + 1, a, b, x =>
    let m := midPoint 𝒰 a b
    if x ≤ rightEnd 𝒰 m then (1 / 2) * dyadicStep 𝒰 n a m x
    else (1 / 2) + (1 / 2) * dyadicStep 𝒰 n m b x

private theorem dyadicStep_zero (𝒰 : Set (Set I)) (a b x : I) :
    dyadicStep 𝒰 0 a b x = if x ≤ rightEnd 𝒰 a then 0 else 1 := rfl

private theorem dyadicStep_succ (𝒰 : Set (Set I)) (n : ℕ) (a b x : I) :
    dyadicStep 𝒰 (n + 1) a b x =
      if x ≤ rightEnd 𝒰 (midPoint 𝒰 a b) then (1 / 2) * dyadicStep 𝒰 n a (midPoint 𝒰 a b) x
      else (1 / 2) + (1 / 2) * dyadicStep 𝒰 n (midPoint 𝒰 a b) b x := rfl

private theorem dyadicStep_bounds (𝒰 : Set (Set I)) (n : ℕ) (a b x : I) :
    0 ≤ dyadicStep 𝒰 n a b x ∧ dyadicStep 𝒰 n a b x ≤ 1 := by
  induction n generalizing a b with
  | zero => rw [dyadicStep_zero]; split_ifs <;> constructor <;> norm_num
  | succ n ih =>
    rw [dyadicStep_succ]
    split_ifs
    · obtain ⟨h0, h1⟩ := ih a (midPoint 𝒰 a b); constructor <;> linarith
    · obtain ⟨h0, h1⟩ := ih (midPoint 𝒰 a b) b; constructor <;> linarith

private theorem dyadicStep_of_le_rightEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : x ≤ rightEnd 𝒰 a) :
    dyadicStep 𝒰 n a b x = 0 := by
  induction n generalizing a b with
  | zero => simp [dyadicStep_zero, hx]
  | succ n ih =>
    obtain ⟨h1, _, _, _, _, _⟩ := midPoint_spec h𝒰 hab
    have hxm : x ≤ rightEnd 𝒰 (midPoint 𝒰 a b) := (hx.trans h1.le).trans
      ((leftEnd_le_and_le_rightEnd 𝒰 _).1.trans (leftEnd_le_and_le_rightEnd 𝒰 _).2)
    simp [dyadicStep_succ, hxm, ih h1 hx]

private theorem dyadicStep_of_leftEnd_le {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : leftEnd 𝒰 b ≤ x) :
    dyadicStep 𝒰 n a b x = 1 := by
  induction n generalizing a b with
  | zero => simp [dyadicStep_zero, not_le_of_gt (hab.trans_le hx)]
  | succ n ih =>
    obtain ⟨_, h2, _, _, _, _⟩ := midPoint_spec h𝒰 hab
    have hxm : ¬ (x ≤ rightEnd 𝒰 (midPoint 𝒰 a b)) := not_le_of_gt (h2.trans_le hx)
    rw [dyadicStep_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hxm, ih h2 hx]; norm_num

private theorem dyadicStep_succ_of_leftEnd_midPoint_le {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ x) :
    dyadicStep 𝒰 (n + 1) a b x =
      (1 / 2) + (1 / 2) * dyadicStep 𝒰 n (midPoint 𝒰 a b) b x := by
  obtain ⟨h1, h2, _, _, _, _⟩ := midPoint_spec h𝒰 hab
  rw [dyadicStep_succ]
  split_ifs with hle
  · rw [dyadicStep_of_leftEnd_le h𝒰 n h1 hx, dyadicStep_of_le_rightEnd h𝒰 n h2 hle]; ring
  · rfl

private theorem dyadicStep_monotone {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) :
    Monotone (dyadicStep 𝒰 n a b) := by
  induction n generalizing a b with
  | zero =>
    intro x y hxy
    rw [dyadicStep_zero, dyadicStep_zero]
    split_ifs with hx hy hy <;> [exact le_rfl; exact zero_le_one;
      exact absurd (hxy.trans hy) hx; exact le_rfl]
  | succ n ih =>
    obtain ⟨h1, h2, _, _, _, _⟩ := midPoint_spec h𝒰 hab
    intro x y hxy
    rw [dyadicStep_succ, dyadicStep_succ]
    split_ifs with hx hy hy
    · linarith [ih h1 hxy]
    · linarith [(dyadicStep_bounds 𝒰 n a (midPoint 𝒰 a b) x).2,
        (dyadicStep_bounds 𝒰 n (midPoint 𝒰 a b) b y).1]
    · exact absurd (hxy.trans hy) hx
    · linarith [ih h2 hxy]

private theorem dyadicStep_congr_rightEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) (a b : I) {x y : I}
    (hxy : rightEnd 𝒰 x = rightEnd 𝒰 y) :
    dyadicStep 𝒰 n a b x = dyadicStep 𝒰 n a b y := by
  induction n generalizing a b with
  | zero =>
    rw [dyadicStep_zero, dyadicStep_zero]
    split_ifs with hx hy hy
    · rfl
    · rw [le_rightEnd_iff_rightEnd_le_rightEnd h𝒰, hxy,
        ← le_rightEnd_iff_rightEnd_le_rightEnd h𝒰] at hx; exact absurd hx hy
    · rw [le_rightEnd_iff_rightEnd_le_rightEnd h𝒰, ← hxy,
        ← le_rightEnd_iff_rightEnd_le_rightEnd h𝒰] at hy; exact absurd hy hx
    · rfl
  | succ n ih =>
    rw [dyadicStep_succ, dyadicStep_succ]
    split_ifs with hx hy hy
    · rw [ih]
    · rw [le_rightEnd_iff_rightEnd_le_rightEnd h𝒰, hxy,
        ← le_rightEnd_iff_rightEnd_le_rightEnd h𝒰] at hx; exact absurd hx hy
    · rw [le_rightEnd_iff_rightEnd_le_rightEnd h𝒰, ← hxy,
        ← le_rightEnd_iff_rightEnd_le_rightEnd h𝒰] at hy; exact absurd hy hx
    · rw [ih]

private theorem abs_dyadicStep_succ_sub_le {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (x : I) :
    |dyadicStep 𝒰 (n + 1) a b x - dyadicStep 𝒰 n a b x| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  induction n generalizing a b with
  | zero =>
    by_cases hx : x ≤ rightEnd 𝒰 a
    · rw [dyadicStep_of_le_rightEnd h𝒰 1 hab hx, dyadicStep_of_le_rightEnd h𝒰 0 hab hx, sub_self,
        abs_zero]; norm_num
    · have h0 : dyadicStep 𝒰 0 a b x = 1 := by simp [dyadicStep_zero, hx]
      have h1_ge : (1 / 2 : ℝ) ≤ dyadicStep 𝒰 1 a b x := by
        rw [dyadicStep_succ]
        split_ifs with hxm
        · rw [dyadicStep_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hx]; norm_num
        · linarith [(dyadicStep_bounds 𝒰 0 (midPoint 𝒰 a b) b x).1]
      rw [h0, pow_one, abs_le]
      constructor <;> linarith [(dyadicStep_bounds 𝒰 1 a b x).2]
  | succ n ih =>
    obtain ⟨h1, h2, _, _, _, _⟩ := midPoint_spec h𝒰 hab
    have h_step1 := dyadicStep_succ 𝒰 (n + 1) a b x
    have h_step2 := dyadicStep_succ 𝒰 n a b x
    rw [h_step1, h_step2]
    split_ifs with hxm
    · have hdiff : (1 / 2) * dyadicStep 𝒰 (n + 1) a (midPoint 𝒰 a b) x -
          (1 / 2) * dyadicStep 𝒰 n a (midPoint 𝒰 a b) x =
        (1 / 2) * (dyadicStep 𝒰 (n + 1) a (midPoint 𝒰 a b) x -
          dyadicStep 𝒰 n a (midPoint 𝒰 a b) x) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (ih h1) (by norm_num)
    · have hdiff : (1 / 2 + (1 / 2) * dyadicStep 𝒰 (n + 1) (midPoint 𝒰 a b) b x) -
          (1 / 2 + (1 / 2) * dyadicStep 𝒰 n (midPoint 𝒰 a b) b x) =
        (1 / 2) * (dyadicStep 𝒰 (n + 1) (midPoint 𝒰 a b) b x -
          dyadicStep 𝒰 n (midPoint 𝒰 a b) b x) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ']
      exact mul_le_mul_of_nonneg_left (ih h2) (by norm_num)

private theorem cauchySeq_dyadicStep {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (x : I) :
    CauchySeq (fun n ↦ dyadicStep 𝒰 n a b x) := by
  refine cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun n ↦ ?_
  rw [Real.dist_eq, abs_sub_comm, ← pow_succ']
  exact abs_dyadicStep_succ_sub_le h𝒰 n hab x

private noncomputable def dyadicLimit (𝒰 : Set (Set I)) (a b x : I) : ℝ :=
  limUnder atTop (fun n ↦ dyadicStep 𝒰 n a b x)

private theorem tendsto_dyadicStep {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (x : I) :
    Tendsto (fun n ↦ dyadicStep 𝒰 n a b x) atTop (𝓝 (dyadicLimit 𝒰 a b x)) :=
  (cauchySeq_dyadicStep h𝒰 hab x).tendsto_limUnder

private theorem dyadicLimit_bounds {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (x : I) :
    0 ≤ dyadicLimit 𝒰 a b x ∧ dyadicLimit 𝒰 a b x ≤ 1 :=
  ⟨ge_of_tendsto (tendsto_dyadicStep h𝒰 hab x)
      (Filter.Eventually.of_forall fun n ↦ (dyadicStep_bounds 𝒰 n a b x).1),
    le_of_tendsto (tendsto_dyadicStep h𝒰 hab x)
      (Filter.Eventually.of_forall fun n ↦ (dyadicStep_bounds 𝒰 n a b x).2)⟩

private theorem dyadicLimit_of_le_rightEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : x ≤ rightEnd 𝒰 a) :
    dyadicLimit 𝒰 a b x = 0 := by
  have h1 := tendsto_dyadicStep h𝒰 hab x
  simp only [dyadicStep_of_le_rightEnd h𝒰 _ hab hx] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private theorem dyadicLimit_of_leftEnd_le {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : leftEnd 𝒰 b ≤ x) :
    dyadicLimit 𝒰 a b x = 1 := by
  have h1 := tendsto_dyadicStep h𝒰 hab x
  simp only [dyadicStep_of_leftEnd_le h𝒰 _ hab hx] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

private theorem dyadicLimit_monotone {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) :
    Monotone (dyadicLimit 𝒰 a b) :=
  fun x y hxy ↦ le_of_tendsto_of_tendsto
    (tendsto_dyadicStep h𝒰 hab x) (tendsto_dyadicStep h𝒰 hab y)
    (Filter.Eventually.of_forall fun n ↦ dyadicStep_monotone h𝒰 n hab hxy)

private theorem dyadicLimit_congr_rightEnd {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b x y : I}
    (hxy : rightEnd 𝒰 x = rightEnd 𝒰 y) :
    dyadicLimit 𝒰 a b x = dyadicLimit 𝒰 a b y := by
  unfold dyadicLimit; simp only [dyadicStep_congr_rightEnd h𝒰 _ a b hxy]

private theorem dyadicLimit_of_le_rightEnd_midPoint {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : x ≤ rightEnd 𝒰 (midPoint 𝒰 a b)) :
    dyadicLimit 𝒰 a b x = (1 / 2) * dyadicLimit 𝒰 a (midPoint 𝒰 a b) x := by
  obtain ⟨h1, _, _, _, _, _⟩ := midPoint_spec h𝒰 hab
  have h_lhs := (tendsto_dyadicStep h𝒰 hab x).comp (tendsto_add_atTop_nat 1)
  have h_eq : (fun n ↦ dyadicStep 𝒰 (n + 1) a b x) =
      fun n ↦ (1 / 2) * dyadicStep 𝒰 n a (midPoint 𝒰 a b) x := by
    ext n; simp [dyadicStep_succ, hx]
  rw [Function.comp_def, h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs ((tendsto_dyadicStep h𝒰 h1 x).const_mul (1 / 2))

private theorem dyadicLimit_of_leftEnd_midPoint_le {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b x : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hx : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ x) :
    dyadicLimit 𝒰 a b x = (1 / 2) + (1 / 2) * dyadicLimit 𝒰 (midPoint 𝒰 a b) b x := by
  obtain ⟨_, h2, _, _, _, _⟩ := midPoint_spec h𝒰 hab
  have h_lhs := (tendsto_dyadicStep h𝒰 hab x).comp (tendsto_add_atTop_nat 1)
  have h_eq : (fun n ↦ dyadicStep 𝒰 (n + 1) a b x) =
      fun n ↦ (1 / 2) + (1 / 2) * dyadicStep 𝒰 n (midPoint 𝒰 a b) b x :=
    funext fun n ↦ dyadicStep_succ_of_leftEnd_midPoint_le h𝒰 n hab hx
  rw [Function.comp_def, h_eq] at h_lhs
  exact tendsto_nhds_unique h_lhs
    (tendsto_const_nhds.add ((tendsto_dyadicStep h𝒰 h2 x).const_mul (1 / 2)))

private theorem dyadicLimit_lt_one_aux {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) :
    ∀ (n : ℕ) {a b s : I},
      rightEnd 𝒰 a < leftEnd 𝒰 b → rightEnd 𝒰 s < leftEnd 𝒰 b →
      (leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 a < (2 : ℝ) ^ n * ((leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 s) →
      dyadicLimit 𝒰 a b s < 1 := by
  intro n
  induction n with
  | zero =>
    intro a b s hab _ hlen
    rw [pow_zero, one_mul] at hlen
    have hRs_lt_Ra : rightEnd 𝒰 s < rightEnd 𝒰 a := by
      change (rightEnd 𝒰 s : ℝ) < rightEnd 𝒰 a; linarith
    rw [dyadicLimit_of_le_rightEnd h𝒰 hab
      ((le_rightEnd_iff_rightEnd_le_rightEnd h𝒰).mpr hRs_lt_Ra.le)]
    exact zero_lt_one
  | succ n ih =>
    intro a b s hab hsb hlen
    obtain ⟨h1, h2, _, _, _, hlen2⟩ := midPoint_spec h𝒰 hab
    by_cases hsm : s ≤ rightEnd 𝒰 (midPoint 𝒰 a b)
    · rw [dyadicLimit_of_le_rightEnd_midPoint h𝒰 hab hsm]
      linarith [(dyadicLimit_bounds h𝒰 h1 s).2]
    · push Not at hsm
      have hLm_le_s : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ s :=
        ((leftEnd_le_and_le_rightEnd 𝒰 _).1.trans (leftEnd_le_and_le_rightEnd 𝒰 _).2).trans hsm.le
      rw [dyadicLimit_of_leftEnd_midPoint_le h𝒰 hab hLm_le_s]
      have hlen_mb : (leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 (midPoint 𝒰 a b) <
          (2 : ℝ) ^ n * ((leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 s) := by
        rw [pow_succ'] at hlen; linarith
      linarith [ih h2 hsb hlen_mb]

private theorem dyadicLimit_lt_one {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) {a b s : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) (hsb : rightEnd 𝒰 s < leftEnd 𝒰 b) :
    dyadicLimit 𝒰 a b s < 1 := by
  have h_pos : (0 : ℝ) < (leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 s := sub_pos.mpr hsb
  obtain ⟨n, hn⟩ := exists_nat_gt (((leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 a) /
    ((leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 s))
  have h_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h1 := (div_lt_iff₀ h_pos).mp hn
  exact dyadicLimit_lt_one_aux h𝒰 n hab hsb (by nlinarith)

private theorem dyadicLimit_strict_sep_aux {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) :
    ∀ (n : ℕ) {a b s t : I},
      rightEnd 𝒰 a < leftEnd 𝒰 b → rightEnd 𝒰 a ≤ rightEnd 𝒰 s →
      rightEnd 𝒰 s < leftEnd 𝒰 t → leftEnd 𝒰 t ≤ leftEnd 𝒰 b →
      (leftEnd 𝒰 b : ℝ) - rightEnd 𝒰 a < (2 : ℝ) ^ n * ((leftEnd 𝒰 t : ℝ) - rightEnd 𝒰 s) →
      dyadicLimit 𝒰 a b s < dyadicLimit 𝒰 a b t := by
  intro n
  induction n with
  | zero =>
    intro a b s t _ has _ htb hlen
    rw [pow_zero, one_mul] at hlen
    linarith [show (rightEnd 𝒰 a : ℝ) ≤ rightEnd 𝒰 s from has,
      show (leftEnd 𝒰 t : ℝ) ≤ leftEnd 𝒰 b from htb]
  | succ n ih =>
    intro a b s t hab has hst htb hlen
    obtain ⟨h1, h2, _, _, hlen1, hlen2⟩ := midPoint_spec h𝒰 hab
    have hLm_le_Rm : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ rightEnd 𝒰 (midPoint 𝒰 a b) :=
      (leftEnd_le_and_le_rightEnd 𝒰 (midPoint 𝒰 a b)).1.trans
        (leftEnd_le_and_le_rightEnd 𝒰 (midPoint 𝒰 a b)).2
    by_cases ht_le : leftEnd 𝒰 t ≤ leftEnd 𝒰 (midPoint 𝒰 a b)
    · have hs_le_Rm : s ≤ rightEnd 𝒰 (midPoint 𝒰 a b) :=
        (leftEnd_le_and_le_rightEnd 𝒰 s).2.trans ((hst.le.trans ht_le).trans hLm_le_Rm)
      have ht_le_Rm : t ≤ rightEnd 𝒰 (midPoint 𝒰 a b) := by
        rw [le_rightEnd_iff_rightEnd_le_rightEnd h𝒰]
        by_contra hgt
        exact (hLm_le_Rm.trans_lt
          (rightEnd_lt_leftEnd_of_rightEnd_lt_rightEnd h𝒰 (not_le.mp hgt))).not_ge ht_le
      rw [dyadicLimit_of_le_rightEnd_midPoint h𝒰 hab hs_le_Rm,
        dyadicLimit_of_le_rightEnd_midPoint h𝒰 hab ht_le_Rm]
      rw [pow_succ'] at hlen
      exact mul_lt_mul_of_pos_left (ih h1 has hst ht_le (by linarith)) (by norm_num)
    · push Not at ht_le
      by_cases hs_ge : rightEnd 𝒰 (midPoint 𝒰 a b) ≤ rightEnd 𝒰 s
      · have hs_ge_Lm : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ s := by
          rw [leftEnd_le_iff_leftEnd_le_leftEnd h𝒰]
          by_contra hlt
          exact ((rightEnd_lt_leftEnd_of_leftEnd_lt_leftEnd h𝒰 (not_le.mp hlt)).trans_le
            hLm_le_Rm).not_ge hs_ge
        have ht_ge_Lm : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ t :=
          hs_ge_Lm.trans ((leftEnd_le_and_le_rightEnd 𝒰 s).2.trans
            (hst.le.trans (leftEnd_le_and_le_rightEnd 𝒰 t).1))
        rw [dyadicLimit_of_leftEnd_midPoint_le h𝒰 hab hs_ge_Lm,
          dyadicLimit_of_leftEnd_midPoint_le h𝒰 hab ht_ge_Lm]
        rw [pow_succ'] at hlen
        linarith [ih h2 hs_ge hst htb (by linarith)]
      · push Not at hs_ge
        have hRs_lt_Lm := rightEnd_lt_leftEnd_of_rightEnd_lt_rightEnd h𝒰 hs_ge
        have hs_le_Rm : s ≤ rightEnd 𝒰 (midPoint 𝒰 a b) :=
          (leftEnd_le_and_le_rightEnd 𝒰 s).2.trans hs_ge.le
        have ht_ge_Lm : leftEnd 𝒰 (midPoint 𝒰 a b) ≤ t :=
          ht_le.le.trans (leftEnd_le_and_le_rightEnd 𝒰 t).1
        rw [dyadicLimit_of_le_rightEnd_midPoint h𝒰 hab hs_le_Rm,
          dyadicLimit_of_leftEnd_midPoint_le h𝒰 hab ht_ge_Lm]
        linarith [dyadicLimit_lt_one h𝒰 h1 hRs_lt_Lm, (dyadicLimit_bounds h𝒰 h2 t).1]

private theorem exists_dyadicLimit_approx {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) (n : ℕ) {a b : I}
    (hab : rightEnd 𝒰 a < leftEnd 𝒰 b) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc a b, |dyadicLimit 𝒰 a b x - y| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing a b y with
  | zero =>
    refine ⟨a, ⟨le_rfl, (leftEnd_le_and_le_rightEnd 𝒰 a).2.trans
      (hab.le.trans (leftEnd_le_and_le_rightEnd 𝒰 b).1)⟩, ?_⟩
    rw [dyadicLimit_of_le_rightEnd h𝒰 hab (leftEnd_le_and_le_rightEnd 𝒰 a).2,
      zero_sub, abs_neg, abs_of_nonneg hy.1, pow_zero]
    exact hy.2
  | succ n ih =>
    let m := midPoint 𝒰 a b
    obtain ⟨h1, h2, ham, hmb, _, _⟩ := midPoint_spec h𝒰 hab
    by_cases hy_half : y ≤ 1 / 2
    · obtain ⟨x, hx, happrox⟩ := ih h1 (y := 2 * y) ⟨by linarith [hy.1], by linarith⟩
      refine ⟨x, ⟨hx.1, hx.2.trans hmb⟩, ?_⟩
      rw [dyadicLimit_of_le_rightEnd_midPoint h𝒰 hab
        (hx.2.trans (leftEnd_le_and_le_rightEnd 𝒰 m).2), pow_succ']
      have hdiff : (1 / 2) * dyadicLimit 𝒰 a m x - y =
          (1 / 2) * (dyadicLimit 𝒰 a m x - 2 * y) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left happrox (by norm_num)
    · push Not at hy_half
      obtain ⟨x, hx, happrox⟩ := ih h2 (y := 2 * y - 1) ⟨by linarith, by linarith [hy.2]⟩
      refine ⟨x, ⟨ham.trans hx.1, hx.2⟩, ?_⟩
      rw [dyadicLimit_of_leftEnd_midPoint_le h𝒰 hab
        ((leftEnd_le_and_le_rightEnd 𝒰 m).1.trans hx.1), pow_succ']
      have hdiff : (1 / 2 + (1 / 2) * dyadicLimit 𝒰 m b x) - y =
          (1 / 2) * (dyadicLimit 𝒰 m b x - (2 * y - 1)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left happrox (by norm_num)

/-- Section 1, L121: For every collapsible collection $\mathscr{U}$ of open intervals in $[0, 1]$
with pairwise-disjoint closures, there exists a collapsing function
$\Gamma_{\mathscr{U}} : [0, 1] \to [0, 1]$. -/
theorem exists_isCollapsingFunction {𝒰 : Set (Set I)}
    (h𝒰 : IsCollapsibleIntervalCollection 𝒰) :
    ∃ Γ : I → I, IsCollapsingFunction 𝒰 Γ := by
  have h01 : rightEnd 𝒰 0 < leftEnd 𝒰 1 := rightEnd_zero_lt_leftEnd_one h𝒰
  let Γ : I → I := fun x ↦
    ⟨dyadicLimit 𝒰 0 1 x, (dyadicLimit_bounds h𝒰 h01 x).1, (dyadicLimit_bounds h𝒰 h01 x).2⟩
  have h_mono : Monotone Γ := dyadicLimit_monotone h𝒰 h01
  have h_dense : DenseRange Γ := Metric.denseRange_iff.mpr fun y ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨x, _, hx⟩ := exists_dyadicLimit_approx h𝒰 n h01 y.2
    refine ⟨x, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    exact lt_of_le_of_lt (by simpa [Γ, abs_sub_comm] using hx) hn
  have h_cont : Continuous Γ := h_mono.continuous_of_denseRange h_dense
  have h_surj : Surjective Γ := by
    rw [← range_eq_univ, ← (isCompact_range h_cont).isClosed.closure_eq]
    exact h_dense.closure_range
  refine ⟨Γ, h_cont, h_mono, h_surj, fun U hU s hs t ht ↦ ?_, fun s t hst hnot ↦ ?_⟩
  · ext
    exact dyadicLimit_congr_rightEnd h𝒰
      ((rightEnd_eq_rightEnd_iff h𝒰).mpr (Or.inr ⟨U, hU, hs, ht⟩))
  · change dyadicLimit 𝒰 0 1 s < dyadicLimit 𝒰 0 1 t
    have hRs_lt_Lt : rightEnd 𝒰 s < leftEnd 𝒰 t :=
      (rightEnd_lt_leftEnd_iff h𝒰).mpr ⟨hst, hnot⟩
    have h_pos : (0 : ℝ) < (leftEnd 𝒰 t : ℝ) - rightEnd 𝒰 s := sub_pos.mpr hRs_lt_Lt
    obtain ⟨n, hn⟩ := exists_nat_gt (((leftEnd 𝒰 1 : ℝ) - rightEnd 𝒰 0) /
      ((leftEnd 𝒰 t : ℝ) - rightEnd 𝒰 s))
    have h_pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 := (div_lt_iff₀ h_pos).mp hn
    exact dyadicLimit_strict_sep_aux h𝒰 n h01
      (rightEnd_mono h𝒰 s.2.1) hRs_lt_Lt (leftEnd_mono h𝒰 t.2.2) (by nlinarith)

/-- Every collapsible loop-cancellation $\mathscr{U} \in \mathscr{L}(\alpha)$ admits a collapsing
function $\Gamma_{\mathscr{U}} : [0, 1] \to [0, 1]$. -/
theorem LoopCancellation.IsCollapsible.exists_isCollapsingFunction
    {x y : X} {α : Path x y} {𝒰 : LoopCancellation α} (h𝒰 : 𝒰.IsCollapsible) :
    ∃ Γ : I → I, IsCollapsingFunction 𝒰.intervals Γ :=
  Papers.arxiv_2207_07242.exists_isCollapsingFunction h𝒰.isCollapsibleIntervalCollection

/-! ### Definition 4: $\alpha_{\mathscr{U}}$ and $\mathscr{U}$-reductions (Section 1, L123-127) -/

namespace LoopCancellation

variable {x y : X} {α : Path x y}

/-- Underlying function of the collapsed path $\alpha_{\mathscr{U}} : [0, 1] \to X$
(Section 1, Definition 4, L123-125). -/
private noncomputable def collapsedFun (𝒰 : LoopCancellation α) (t : I) : X := by
  classical
  exact if h : ∃ U ∈ 𝒰.intervals, t ∈ U then
    α (Classical.choose (𝒰.exists_Ioo (Classical.choose_spec h).1))
  else
    α t

private theorem collapsedFun_of_notMem_sUnion (𝒰 : LoopCancellation α) {t : I}
    (ht : t ∉ ⋃₀ 𝒰.intervals) : 𝒰.collapsedFun t = α t := by
  have h : ¬ ∃ U ∈ 𝒰.intervals, t ∈ U := fun ⟨U, hU, htU⟩ ↦ ht ⟨U, hU, htU⟩
  simp [collapsedFun, h]

private theorem collapsedFun_of_mem_Ioo (𝒰 : LoopCancellation α) {a b t : I}
    (hab : a < b) (hU : Ioo a b ∈ 𝒰.intervals) (ht : t ∈ Ioo a b) :
    𝒰.collapsedFun t = α a := by
  have h : ∃ U ∈ 𝒰.intervals, t ∈ U := ⟨Ioo a b, hU, ht⟩
  simp only [collapsedFun, h, ↓reduceDIte]
  set U' := Classical.choose h
  obtain ⟨hU', htU'⟩ := Classical.choose_spec h
  obtain ⟨b', hab', hU'_eq, _⟩ := Classical.choose_spec (𝒰.exists_Ioo hU')
  have h_eq : U' = Ioo a b := by
    by_contra hne
    exact Set.disjoint_left.mp (𝒰.pairwiseDisjoint hU' hU hne) htU' ht
  exact congr_arg α ((Ioo_eq_Ioo_iff_unitInterval hab hab').mp (h_eq.symm.trans hU'_eq)).1.symm

private theorem collapsedFun_of_mem_Icc (𝒰 : LoopCancellation α) {a b t : I}
    (hab : a < b) (hU : Ioo a b ∈ 𝒰.intervals) (ht : t ∈ Icc a b) :
    𝒰.collapsedFun t = α a := by
  obtain ⟨ha_not, hb_not⟩ := 𝒰.isLoopCancellation.endpoints_notMem_sUnion hab hU
  obtain ⟨a', b', hab', heq, hα_ab⟩ := 𝒰.exists_Ioo hU
  obtain ⟨rfl, rfl⟩ := (Ioo_eq_Ioo_iff_unitInterval hab hab').mp heq
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact 𝒰.collapsedFun_of_notMem_sUnion ha_not
  · rcases eq_or_lt_of_le ht.2 with rfl | htb
    · exact (𝒰.collapsedFun_of_notMem_sUnion hb_not).trans hα_ab.symm
    · exact 𝒰.collapsedFun_of_mem_Ioo hab hU ⟨hat, htb⟩

private theorem continuous_collapsedFun (𝒰 : LoopCancellation α) :
    Continuous 𝒰.collapsedFun := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ ∈ ⋃₀ 𝒰.intervals
  · rcases ht₀ with ⟨U, hU, ht₀U⟩
    obtain ⟨a, b, hab, rfl, _⟩ := 𝒰.exists_Ioo hU
    have h_ev : 𝒰.collapsedFun =ᶠ[𝓝 t₀] fun _ ↦ α a :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀U)
        fun t ht ↦ 𝒰.collapsedFun_of_mem_Ioo hab hU ht
    exact continuousAt_const.congr h_ev.symm
  · rw [ContinuousAt, 𝒰.collapsedFun_of_notMem_sUnion ht₀]
    intro W hW
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (α.continuous.continuousAt hW)
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases ht_mem : t ∈ ⋃₀ 𝒰.intervals
    · rcases ht_mem with ⟨V, hV, htV⟩
      obtain ⟨c, d, hcd, rfl, hα_cd⟩ := 𝒰.exists_Ioo hV
      have ht₀_not : t₀ ∉ Ioo c d := fun h ↦ ht₀ ⟨Ioo c d, hV, h⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht₀_not
      rw [mem_preimage, 𝒰.collapsedFun_of_mem_Ioo hcd hV htV]
      have ht_dist : |(t : ℝ) - t₀| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht
      rw [abs_lt] at ht_dist
      rcases ht₀_not with h_le_c | h_d_le
      · refine hball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht_dist.1, ht_dist.2,
          show (t₀ : ℝ) ≤ c from h_le_c, show (c : ℝ) < t from htV.1]
      · rw [hα_cd]
        refine hball ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht_dist.1, ht_dist.2,
          show (d : ℝ) ≤ t₀ from h_d_le, show (t : ℝ) < d from htV.2]
    · rw [mem_preimage, 𝒰.collapsedFun_of_notMem_sUnion ht_mem]
      exact hball ht

/-- Section 1, Definition 4 (L123-125): Given a loop-cancellation
$\mathscr{U} \in \mathscr{L}(\alpha)$, $\alpha_{\mathscr{U}} : [0, 1] \to X$ is the path that
agrees with $\alpha$ on $[0, 1] \setminus \bigcup \mathscr{U}$ and is constant on $\overline{U}$
for each $U \in \mathscr{U}$, taking the common value $\alpha(\partial U)$. -/
noncomputable def collapsedPath (𝒰 : LoopCancellation α) : Path x y where
  toFun := 𝒰.collapsedFun
  continuous_toFun := 𝒰.continuous_collapsedFun
  source' :=
    (𝒰.collapsedFun_of_notMem_sUnion 𝒰.isLoopCancellation.zero_notMem_sUnion).trans α.source
  target' :=
    (𝒰.collapsedFun_of_notMem_sUnion 𝒰.isLoopCancellation.one_notMem_sUnion).trans α.target

theorem collapsedPath_apply_of_notMem_sUnion (𝒰 : LoopCancellation α) {t : I}
    (ht : t ∉ ⋃₀ 𝒰.intervals) : 𝒰.collapsedPath t = α t :=
  𝒰.collapsedFun_of_notMem_sUnion ht

theorem collapsedPath_apply_of_mem_Icc (𝒰 : LoopCancellation α) {a b t : I}
    (hab : a < b) (hU : Ioo a b ∈ 𝒰.intervals) (ht : t ∈ Icc a b) :
    𝒰.collapsedPath t = α a :=
  𝒰.collapsedFun_of_mem_Icc hab hU ht

theorem collapsedPath_eq_of_mem_closure (𝒰 : LoopCancellation α) {U : Set I}
    (hU : U ∈ 𝒰.intervals) {s t : I} (hs : s ∈ closure U) (ht : t ∈ closure U) :
    𝒰.collapsedPath s = 𝒰.collapsedPath t := by
  obtain ⟨a, b, hab, rfl, _⟩ := 𝒰.exists_Ioo hU
  rw [closure_Ioo_unitInterval hab] at hs ht
  rw [𝒰.collapsedPath_apply_of_mem_Icc hab hU hs, 𝒰.collapsedPath_apply_of_mem_Icc hab hU ht]

/-- Section 1, Definition 4 (L123-125): A path $\beta : [0, 1] \to X$ is a *$\mathscr{U}$-reduction
of $\alpha$ with respect to $\Gamma$* if $\Gamma$ is a collapsing function for $\mathscr{U}$ and
$\beta \circ \Gamma = \alpha_{\mathscr{U}}$. -/
def IsReductionWith (𝒰 : LoopCancellation α) (Γ : I → I) (β : Path x y) : Prop :=
  IsCollapsingFunction 𝒰.intervals Γ ∧ ∀ t : I, β (Γ t) = 𝒰.collapsedPath t

theorem isReductionWith_def (𝒰 : LoopCancellation α) (Γ : I → I) (β : Path x y) :
    𝒰.IsReductionWith Γ β =
      (IsCollapsingFunction 𝒰.intervals Γ ∧ ∀ t : I, β (Γ t) = 𝒰.collapsedPath t) := by rfl

@[simp]
theorem isReductionWith_iff (𝒰 : LoopCancellation α) (Γ : I → I) (β : Path x y) :
    𝒰.IsReductionWith Γ β ↔
      IsCollapsingFunction 𝒰.intervals Γ ∧ ∀ t : I, β (Γ t) = 𝒰.collapsedPath t := by rfl

/-- Section 1, Definition 4 (L123-125): A path $\beta : [0, 1] \to X$ is a *$\mathscr{U}$-reduction
of $\alpha$* if $\beta \circ \Gamma_{\mathscr{U}} = \alpha_{\mathscr{U}}$ for some collapsing
function $\Gamma_{\mathscr{U}}$ for $\mathscr{U}$. -/
def IsReduction (𝒰 : LoopCancellation α) (β : Path x y) : Prop :=
  ∃ Γ : I → I, 𝒰.IsReductionWith Γ β

theorem isReduction_def (𝒰 : LoopCancellation α) (β : Path x y) :
    𝒰.IsReduction β = (∃ Γ : I → I, 𝒰.IsReductionWith Γ β) := by rfl

@[simp]
theorem isReduction_iff (𝒰 : LoopCancellation α) (β : Path x y) :
    𝒰.IsReduction β ↔ ∃ Γ : I → I, 𝒰.IsReductionWith Γ β := by rfl

/-- Section 1, Definition 4 (L124-125): "By the universal property of the quotient map
$\Gamma_{\mathscr{U}}$, there exists a unique path $\beta : [0, 1] \to X$ satisfying
$\beta \circ \Gamma_{\mathscr{U}} = \alpha_{\mathscr{U}}$." -/
theorem existsUnique_isReductionWith (𝒰 : LoopCancellation α) {Γ : I → I}
    (hΓ : IsCollapsingFunction 𝒰.intervals Γ) :
    ∃! β : Path x y, 𝒰.IsReductionWith Γ β := by
  let bFun : I → X := fun y ↦ 𝒰.collapsedPath (surjInv hΓ.surjective y)
  have hb_comp : ∀ t : I, bFun (Γ t) = 𝒰.collapsedPath t := fun t ↦ by
    dsimp [bFun]
    rcases hΓ.eq_iff.mp (surjInv_eq hΓ.surjective (Γ t)) with h1 | ⟨U, hU, hsU, htU⟩
    · rw [h1]
    · exact 𝒰.collapsedPath_eq_of_mem_closure hU hsU htU
  have hb_cont : Continuous bFun := by
    rw [hΓ.isQuotientMap.continuous_iff, show bFun ∘ Γ = 𝒰.collapsedPath from funext hb_comp]
    exact 𝒰.collapsedPath.continuous
  let β : Path x y :=
    { toFun := bFun
      continuous_toFun := hb_cont
      source' := by rw [← hΓ.apply_zero, hb_comp 0, 𝒰.collapsedPath.source]
      target' := by rw [← hΓ.apply_one, hb_comp 1, 𝒰.collapsedPath.target] }
  refine ⟨β, ⟨hΓ, hb_comp⟩, fun β' ⟨_, hβ'⟩ ↦ ?_⟩
  ext y
  obtain ⟨t, rfl⟩ := hΓ.surjective y
  exact (hβ' t).trans (hb_comp t).symm

/-- Every collapsible loop-cancellation $\mathscr{U} \in \mathscr{L}(\alpha)$ admits a
$\mathscr{U}$-reduction $\beta : [0, 1] \to X$. -/
theorem IsCollapsible.exists_isReduction {𝒰 : LoopCancellation α} (h𝒰 : 𝒰.IsCollapsible) :
    ∃ β : Path x y, 𝒰.IsReduction β := by
  obtain ⟨Γ, hΓ⟩ := h𝒰.exists_isCollapsingFunction
  obtain ⟨β, hβ, _⟩ := 𝒰.existsUnique_isReductionWith hΓ
  exact ⟨β, Γ, hβ⟩

/-- Section 1, L127: "Since any two collapsing functions for $\mathscr{U}$ differ by a
homeomorphism, it follows that if $\beta$ and $\beta'$ are two $\mathscr{U}$-reductions of $\alpha$
(constructed using different collapsing functions), then $\beta \equiv \beta'$." -/
theorem isReparameterization_of_isReduction {𝒰 : LoopCancellation α} {β β' : Path x y}
    (hβ : 𝒰.IsReduction β) (hβ' : 𝒰.IsReduction β') :
    IsReparameterization β β' := by
  rcases hβ with ⟨Γ, hΓ, hβΓ⟩
  rcases hβ' with ⟨Γ', hΓ', hβ'Γ'⟩
  obtain ⟨h, hh_strict, hh_comp⟩ := hΓ.exists_homeomorph_comp_eq hΓ'
  rw [isReparameterization_iff]
  refine ⟨h, hh_strict, fun y ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hΓ.surjective y
  have h_eq : h (Γ t) = Γ' t := congr_fun hh_comp t
  rw [h_eq, hβΓ t, hβ'Γ' t]

/-! ### Proposition 1: Injectivity of maximal loop-reductions (Section 1, L134-140) -/

/-- Proposition 1 (Section 1, L134-140): If
$\mathscr{U} \in \mathscr{L}(\alpha)$ is maximal and $\beta$ is a $\mathscr{U}$-reduction of
$\alpha$, then $\beta$ is injective. -/
theorem injective_of_isReduction_of_isMaximal {𝒰 : LoopCancellation α} (hmax : 𝒰.IsMaximal)
    {β : Path x y} (hβ : 𝒰.IsReduction β) :
    Injective β := by
  rcases hβ with ⟨Γ, hΓ, hβΓ⟩
  intro a₀ b₀ hab_eq
  by_contra hne
  wlog hab : a₀ < b₀ generalizing a₀ b₀
  · exact this hab_eq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
  let S : Set I := Γ ⁻¹' Icc a₀ b₀
  obtain ⟨ta, hta⟩ := hΓ.surjective a₀
  obtain ⟨tb, htb⟩ := hΓ.surjective b₀
  have hta_S : ta ∈ S := by simp [S, hta, hab.le]
  have htb_S : tb ∈ S := by simp [S, htb, hab.le]
  have hS_closed : IsClosed S := isClosed_Icc.preimage hΓ.continuous
  let c : I := sInf S
  let d : I := sSup S
  have hc_mem : c ∈ S := hS_closed.csInf_mem ⟨ta, hta_S⟩ (OrderBot.bddBelow S)
  have hd_mem : d ∈ S := hS_closed.csSup_mem ⟨tb, htb_S⟩ (OrderTop.bddAbove S)
  have hS_eq : S = Icc c d := Subset.antisymm
    (fun t ht ↦ ⟨csInf_le (OrderBot.bddBelow S) ht, le_csSup (OrderTop.bddAbove S) ht⟩)
    fun _ ht ↦ ⟨hc_mem.1.trans (hΓ.monotone ht.1), (hΓ.monotone ht.2).trans hd_mem.2⟩
  have hΓc : Γ c = a₀ :=
    le_antisymm ((hΓ.monotone (csInf_le (OrderBot.bddBelow S) hta_S)).trans_eq hta) hc_mem.1
  have hΓd : Γ d = b₀ :=
    le_antisymm hd_mem.2 (htb.symm.trans_le (hΓ.monotone (le_csSup (OrderTop.bddAbove S) htb_S)))
  have hcd : c < d := by
    by_contra hge
    exact hab.not_ge (hΓd ▸ hΓc ▸ hΓ.monotone (not_lt.mp hge))
  have h_interval_dichotomy : ∀ U ∈ 𝒰.intervals,
      (closure U ⊆ Icc c d ∧ U ⊆ Ioo c d) ∨ Disjoint U (Icc c d) := by
    intro U hU
    by_cases h_inter : (U ∩ Icc c d).Nonempty
    · rcases h_inter with ⟨t, htU, htcd⟩
      have h_cl : closure U ⊆ Icc c d := by
        intro s hsU
        rw [← hS_eq] at htcd ⊢
        change Γ s ∈ Icc a₀ b₀
        rwa [hΓ.eq_of_mem_closure hU hsU (subset_closure htU)]
      obtain ⟨u, v, huv, rfl, _⟩ := 𝒰.exists_Ioo hU
      rw [closure_Ioo_unitInterval huv] at h_cl
      exact Or.inl ⟨by rwa [closure_Ioo_unitInterval huv],
        Ioo_subset_Ioo (h_cl ⟨le_rfl, huv.le⟩).1 (h_cl ⟨huv.le, le_rfl⟩).2⟩
    · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h_inter
      exact Or.inr h_inter
  have hc_notMem : c ∉ ⋃₀ 𝒰.intervals := by
    rintro ⟨U, hU, hcU⟩
    rcases h_interval_dichotomy U hU with ⟨_, hU_sub⟩ | hdisj
    · exact (hU_sub hcU).1.ne rfl
    · exact Set.disjoint_left.mp hdisj hcU ⟨le_rfl, hcd.le⟩
  have hd_notMem : d ∉ ⋃₀ 𝒰.intervals := by
    rintro ⟨U, hU, hdU⟩
    rcases h_interval_dichotomy U hU with ⟨_, hU_sub⟩ | hdisj
    · exact (hU_sub hdU).2.ne rfl
    · exact Set.disjoint_left.mp hdisj hdU ⟨hcd.le, le_rfl⟩
  have hα_cd : α c = α d := by
    calc α c = 𝒰.collapsedPath c := (𝒰.collapsedPath_apply_of_notMem_sUnion hc_notMem).symm
      _ = β (Γ c) := (hβΓ c).symm
      _ = β a₀ := by rw [hΓc]
      _ = β b₀ := hab_eq
      _ = β (Γ d) := by rw [hΓd]
      _ = 𝒰.collapsedPath d := hβΓ d
      _ = α d := 𝒰.collapsedPath_apply_of_notMem_sUnion hd_notMem
  let V_set : Set (Set I) := {U ∈ 𝒰.intervals | Disjoint U (Icc c d)} ∪ {Ioo c d}
  have hV_loop : IsLoopCancellation α V_set := by
    rw [isLoopCancellation_iff]
    refine ⟨fun U₁ hU₁ U₂ hU₂ hne ↦ ?_, ?_⟩
    · rcases hU₁ with ⟨hU₁_mem, hU₁_disj⟩ | hU₁_cd <;>
        rcases hU₂ with ⟨hU₂_mem, hU₂_disj⟩ | hU₂_cd
      · exact 𝒰.pairwiseDisjoint hU₁_mem hU₂_mem hne
      · rw [mem_singleton_iff.mp hU₂_cd]; exact hU₁_disj.mono_right Ioo_subset_Icc_self
      · rw [mem_singleton_iff.mp hU₁_cd]; exact (hU₂_disj.mono_right Ioo_subset_Icc_self).symm
      · exact absurd ((mem_singleton_iff.mp hU₁_cd).trans (mem_singleton_iff.mp hU₂_cd).symm) hne
    · rintro U (⟨hU_mem, _⟩ | hU_cd)
      · exact 𝒰.exists_Ioo hU_mem
      · rw [mem_singleton_iff.mp hU_cd]; exact ⟨c, d, hcd, rfl, hα_cd⟩
  let 𝒱 : LoopCancellation α := ⟨V_set, hV_loop⟩
  have hle : 𝒰 ≤ 𝒱 := (LoopCancellation.le_iff 𝒰 𝒱).mpr fun U hU ↦ by
    rcases h_interval_dichotomy U hU with ⟨_, hU_sub⟩ | hdisj
    · exact ⟨Ioo c d, Or.inr (mem_singleton _), hU_sub⟩
    · exact ⟨U, Or.inl ⟨hU, hdisj⟩, Subset.rfl⟩
  have hcd_mem_V : Ioo c d ∈ 𝒱.intervals := Or.inr (mem_singleton _)
  rw [((LoopCancellation.isMaximal_iff 𝒰).mp hmax) hle] at hcd_mem_V
  have hΓ_cd : Γ c = Γ d := by
    refine hΓ.eq_of_mem_closure hcd_mem_V ?_ ?_ <;> rw [closure_Ioo_unitInterval hcd]
    · exact ⟨le_rfl, hcd.le⟩
    · exact ⟨hcd.le, le_rfl⟩
  exact hab.ne (hΓc ▸ hΓd ▸ hΓ_cd)

end LoopCancellation

/-! ### Lemma 3: Existence of maximal loop-cancellations via Zorn's Lemma (Section 1, L144-154) -/

/-- For a nonempty chain $S \subseteq \mathscr{L}(\alpha)$ and any compact interval
$[a, b] \subseteq \bigcup_{\mathscr{U} \in S} \bigcup \mathscr{U}$, there exists a single
$\mathscr{U} \in S$ and a single interval $(c', d') \in \mathscr{U}$ such that
$[a, b] \subseteq (c', d')$. -/
private theorem exists_mem_chain_Icc_subset_Ioo {x y : X} {α : Path x y}
    {S : Set (LoopCancellation α)} (hS_chain : IsChain (· ≤ ·) S)
    {a b : I} (hab : a ≤ b)
    (hcov : Icc a b ⊆ ⋃ 𝒰 ∈ S, ⋃₀ 𝒰.intervals) :
    ∃ 𝒰 ∈ S, ∃ c' d' : I, c' < d' ∧ Ioo c' d' ∈ 𝒰.intervals ∧ Icc a b ⊆ Ioo c' d' := by
  rcases mem_iUnion₂.mp (hcov ⟨le_rfl, hab⟩) with ⟨𝒰₀, h𝒰₀, _⟩
  let ι := {𝒰 : LoopCancellation α // 𝒰 ∈ S}
  have : Nonempty ι := ⟨⟨𝒰₀, h𝒰₀⟩⟩
  have h_open : ∀ i : ι, IsOpen (⋃₀ i.1.intervals) := fun i ↦
    isOpen_sUnion fun U hU ↦ i.1.isLoopCancellation.isOpen_of_mem hU
  have hcov' : Icc a b ⊆ ⋃ i : ι, ⋃₀ i.1.intervals := fun t ht ↦ by
    rcases mem_iUnion₂.mp (hcov ht) with ⟨𝒰, h𝒰, ht𝒰⟩
    exact mem_iUnion.mpr ⟨⟨𝒰, h𝒰⟩, ht𝒰⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun i : ι ↦ ⋃₀ i.1.intervals) h_open hcov'
  have h_dir : Directed (fun i j : ι ↦ i.1 ≤ j.1) (id : ι → ι) := fun i j ↦
    (hS_chain.total i.2 j.2).elim (fun hij ↦ ⟨j, hij, le_rfl⟩) (fun hji ↦ ⟨i, le_rfl, hji⟩)
  obtain ⟨i_max, hi_max⟩ := h_dir.finset_le F
  have h_sub_max : Icc a b ⊆ ⋃₀ i_max.1.intervals := fun t ht ↦ by
    rcases mem_iUnion₂.mp (hF ht) with ⟨i, hiF, hti⟩
    exact LoopCancellation.sUnion_subset_sUnion_of_le (hi_max i hiF) hti
  rcases h_sub_max ⟨le_rfl, hab⟩ with ⟨U, hU, haU⟩
  obtain ⟨c', d', hc'd', rfl, _⟩ := i_max.1.exists_Ioo hU
  have hbd' : b < d' := by
    by_contra hle
    exact (i_max.1.isLoopCancellation.endpoints_notMem_sUnion hc'd' hU).2
      (h_sub_max ⟨haU.2.le, not_lt.mp hle⟩)
  exact ⟨i_max.1, i_max.2, c', d', hc'd', hU,
    fun t ht ↦ ⟨lt_of_lt_of_le haU.1 ht.1, lt_of_le_of_lt ht.2 hbd'⟩⟩

/-- Lemma 3 (Section 1, L144-154): If $X$ permits loop
deletion, then for every path $\alpha : [0, 1] \to X$, there exists a maximal loop-cancellation
$\mathscr{V} \in \mathscr{L}(\alpha)$. -/
theorem exists_isMaximal_loopCancellation [PermitsLoopDeletion X] {x y : X} (α : Path x y) :
    ∃ 𝒱 : LoopCancellation α, 𝒱.IsMaximal := by
  by_cases hloop : IsLoop α
  · exact ⟨LoopCancellation.fullLoopCancellation α hloop,
      LoopCancellation.isMaximal_fullLoopCancellation hloop⟩
  · suffices h_zorn : ∃ 𝒱 : LoopCancellation α, Maximal (fun _ ↦ True) 𝒱 by
      rcases h_zorn with ⟨𝒱, h𝒱⟩
      exact ⟨𝒱, (LoopCancellation.isMaximal_iff 𝒱).mpr fun 𝒲 hle ↦
        le_antisymm (h𝒱.2 trivial hle) hle⟩
    refine zorn_le₀ (Set.univ : Set (LoopCancellation α)) fun S _ hS_chain ↦ ?_
    by_cases hS_ne : S.Nonempty
    · let V : Set I := ⋃ 𝒰 ∈ S, ⋃₀ 𝒰.intervals
      let V_set : Set (Set I) := {C | ∃ t ∈ V, C = connectedComponentIn V t}
      have h_sub_comp : ∀ 𝒰 ∈ S, ∀ U ∈ 𝒰.intervals, ∀ t ∈ U,
          U ⊆ connectedComponentIn V t := by
        intro 𝒰 h𝒰 U hU t htU
        obtain ⟨a, b, _, hU_eq, _⟩ := 𝒰.exists_Ioo hU
        subst hU_eq
        exact isPreconnected_Ioo.subset_connectedComponentIn htU
          fun s hs ↦ mem_iUnion₂.mpr ⟨𝒰, h𝒰, Ioo a b, hU, hs⟩
      have hC_Ioo : ∀ C ∈ V_set, C = Ioo (sInf C) (sSup C) ∧ sInf C < sSup C := by
        rintro C ⟨t₀, ht₀V, rfl⟩
        set C := connectedComponentIn V t₀
        let c : I := sInf C
        let d : I := sSup C
        have ht₀C : t₀ ∈ C := mem_connectedComponentIn ht₀V
        have h_sub_Ioo : C ⊆ Ioo c d := by
          intro s hsC
          rcases mem_iUnion₂.mp (connectedComponentIn_subset V t₀ hsC) with ⟨𝒰, h𝒰, U, hU, hsU⟩
          have hU_sub : U ⊆ C :=
            (h_sub_comp 𝒰 h𝒰 U hU s hsU).trans (connectedComponentIn_eq hsC).symm.subset
          obtain ⟨a, b, hab, rfl, _⟩ := 𝒰.exists_Ioo hU
          obtain ⟨m₁, hm₁⟩ := exists_midpoint_mem_Ioo hsU.1
          obtain ⟨m₂, hm₂⟩ := exists_midpoint_mem_Ioo hsU.2
          have hm₁C : m₁ ∈ C := hU_sub ⟨hm₁.1, hm₁.2.trans hsU.2⟩
          have hm₂C : m₂ ∈ C := hU_sub ⟨hsU.1.trans hm₂.1, hm₂.2⟩
          exact ⟨lt_of_le_of_lt (csInf_le (OrderBot.bddBelow C) hm₁C) hm₁.2,
            lt_of_lt_of_le hm₂.1 (le_csSup (OrderTop.bddAbove C) hm₂C)⟩
        have hcd : c < d := (h_sub_Ioo ht₀C).1.trans (h_sub_Ioo ht₀C).2
        refine ⟨Subset.antisymm h_sub_Ioo fun s hs ↦ ?_, hcd⟩
        obtain ⟨s₁, hs₁C, hs₁_lt⟩ :=
          (csInf_lt_iff (OrderBot.bddBelow C) ⟨t₀, ht₀C⟩).mp hs.1
        obtain ⟨s₂, hs₂C, hs₂_gt⟩ :=
          (lt_csSup_iff (OrderTop.bddAbove C) ⟨t₀, ht₀C⟩).mp hs.2
        exact (isPreconnected_connectedComponentIn.Icc_subset hs₁C hs₂C) ⟨hs₁_lt.le, hs₂_gt.le⟩
      have hV_loop : IsLoopCancellation α V_set := by
        rw [isLoopCancellation_iff]
        refine ⟨fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun C hC ↦ ?_⟩
        · rcases hC₁ with ⟨t₁, _, rfl⟩
          rcases hC₂ with ⟨t₂, _, rfl⟩
          rw [Function.onFun, id, id, Set.disjoint_left]
          exact fun s hs₁ hs₂ ↦
            hne ((connectedComponentIn_eq hs₁).trans (connectedComponentIn_eq hs₂).symm)
        · obtain ⟨hC_eq, hcd⟩ := hC_Ioo C hC
          let c : I := sInf C
          let d : I := sSup C
          refine ⟨c, d, hcd, hC_eq, ?_⟩
          have hcd_pos : (0 : ℝ) < (d : ℝ) - c := sub_pos.mpr hcd
          let aSeq : ℕ → I := fun n ↦
            ⟨(c : ℝ) + ((d : ℝ) - c) / (n + 3 : ℝ),
              add_nonneg c.2.1 (div_nonneg hcd_pos.le (by positivity)),
              by linarith [div_le_self hcd_pos.le (by linarith : (1 : ℝ) ≤ n + 3), d.2.2]⟩
          let bSeq : ℕ → I := fun n ↦
            ⟨(d : ℝ) - ((d : ℝ) - c) / (n + 3 : ℝ),
              by linarith [div_le_self hcd_pos.le (by linarith : (1 : ℝ) ≤ n + 3), c.2.1],
              (sub_le_self _ (div_nonneg hcd_pos.le (by positivity))).trans d.2.2⟩
          have ha_lt_b : ∀ n, aSeq n < bSeq n := fun n ↦ by
            change (c : ℝ) + ((d : ℝ) - c) / (n + 3 : ℝ) <
              (d : ℝ) - ((d : ℝ) - c) / (n + 3 : ℝ)
            have h1 : 2 * (((d : ℝ) - c) / (n + 3 : ℝ)) < (d : ℝ) - c := by
              rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
            linarith
          have ha_gt_c : ∀ n, c < aSeq n := fun n ↦ by
            change (c : ℝ) < (c : ℝ) + ((d : ℝ) - c) / (n + 3 : ℝ)
            linarith [div_pos hcd_pos (by positivity : (0 : ℝ) < n + 3)]
          have hb_lt_d : ∀ n, bSeq n < d := fun n ↦ by
            change (d : ℝ) - ((d : ℝ) - c) / (n + 3 : ℝ) < (d : ℝ)
            linarith [div_pos hcd_pos (by positivity : (0 : ℝ) < n + 3)]
          have ha_anti : Antitone aSeq := fun m n hmn ↦ by
            change (c : ℝ) + ((d : ℝ) - c) / (n + 3 : ℝ) ≤
              (c : ℝ) + ((d : ℝ) - c) / (m + 3 : ℝ)
            gcongr
          have hb_mono : Monotone bSeq := fun m n hmn ↦ by
            change (d : ℝ) - ((d : ℝ) - c) / (m + 3 : ℝ) ≤
              (d : ℝ) - ((d : ℝ) - c) / (n + 3 : ℝ)
            gcongr
          have hIcc_sub_V : ∀ n, Icc (aSeq n) (bSeq n) ⊆ V := fun n t ht ↦ by
            have htC : t ∈ C := hC_eq ▸ ⟨lt_of_lt_of_le (ha_gt_c n) ht.1,
              lt_of_le_of_lt ht.2 (hb_lt_d n)⟩
            rcases hC with ⟨t₀, _, rfl⟩
            exact connectedComponentIn_subset V t₀ htC
          have h_step : ∀ n, ∃ 𝒰 ∈ S, ∃ c' d' : I,
              c' < d' ∧ Ioo c' d' ∈ 𝒰.intervals ∧ Icc (aSeq n) (bSeq n) ⊆ Ioo c' d' :=
            fun n ↦ exists_mem_chain_Icc_subset_Ioo hS_chain (ha_lt_b n).le (hIcc_sub_V n)
          choose 𝒰₀ h𝒰₀ c₀ d₀ _ hU₀ hsub₀ using h_step
          classical
          let 𝒰Seq : ℕ → {𝒰 : LoopCancellation α // 𝒰 ∈ S} :=
            Nat.rec ⟨𝒰₀ 0, h𝒰₀ 0⟩ fun n prev ↦
              if prev.1 ≤ 𝒰₀ (n + 1) then ⟨𝒰₀ (n + 1), h𝒰₀ (n + 1)⟩ else prev
          have h𝒰Seq_mono : Monotone (fun n ↦ (𝒰Seq n).1) :=
            monotone_nat_of_le_succ fun n ↦ by
              dsimp [𝒰Seq]; split_ifs with hle <;> [exact hle; exact le_rfl]
          have h𝒰₀_le : ∀ n, 𝒰₀ n ≤ (𝒰Seq n).1 := fun n ↦ by
            cases n with
            | zero => exact le_rfl
            | succ n =>
              dsimp [𝒰Seq]
              split_ifs with hle
              · exact le_rfl
              · exact (hS_chain.total (𝒰Seq n).2 (h𝒰₀ (n + 1))).resolve_left hle
          have h_interval_n : ∀ n, ∃ c' d' : I,
              c' < d' ∧ Ioo c' d' ∈ (𝒰Seq n).1.intervals ∧
                Icc (aSeq n) (bSeq n) ⊆ Ioo c' d' ∧
                c ≤ c' ∧ d' ≤ d ∧ α c' = α d' := fun n ↦ by
            obtain ⟨U, hU, hU₀_sub⟩ :=
              ((LoopCancellation.le_iff _ _).mp (h𝒰₀_le n)) (Ioo (c₀ n) (d₀ n)) (hU₀ n)
            obtain ⟨c', d', hc'd', rfl, hα_c'd'⟩ := (𝒰Seq n).1.exists_Ioo hU
            have hsub : Icc (aSeq n) (bSeq n) ⊆ Ioo c' d' := (hsub₀ n).trans hU₀_sub
            have ha_in : aSeq n ∈ Ioo c' d' := hsub ⟨le_rfl, (ha_lt_b n).le⟩
            have ha_in_C : aSeq n ∈ C := hC_eq ▸ ⟨ha_gt_c n, (ha_lt_b n).trans (hb_lt_d n)⟩
            have hU_sub_C : Ioo c' d' ⊆ C := by
              rcases hC with ⟨t₀, _, rfl⟩
              exact (h_sub_comp (𝒰Seq n).1 (𝒰Seq n).2 (Ioo c' d') hU (aSeq n) ha_in).trans
                (connectedComponentIn_eq ha_in_C).symm.subset
            rw [hC_eq] at hU_sub_C
            obtain ⟨hcc', hd'd⟩ := (Ioo_subset_Ioo_iff_unitInterval hc'd').mp hU_sub_C
            exact ⟨c', d', hc'd', hU, hsub, hcc', hd'd, hα_c'd'⟩
          choose cSeq dSeq hcdSeq hUSeq hsubSeq hc_le_cSeq hdSeq_le_d hαSeq using h_interval_n
          have h_nested : ∀ n, cSeq (n + 1) ≤ cSeq n ∧ dSeq n ≤ dSeq (n + 1) := fun n ↦ by
            obtain ⟨V', hV', hUV'⟩ :=
              ((LoopCancellation.le_iff _ _).mp (h𝒰Seq_mono (Nat.le_succ n)))
                (Ioo (cSeq n) (dSeq n)) (hUSeq n)
            have ha0_in_n : aSeq 0 ∈ Ioo (cSeq n) (dSeq n) :=
              hsubSeq n ⟨ha_anti (Nat.zero_le n), (ha_lt_b 0).le.trans (hb_mono (Nat.zero_le n))⟩
            have ha0_in_succ : aSeq 0 ∈ Ioo (cSeq (n + 1)) (dSeq (n + 1)) :=
              hsubSeq (n + 1)
                ⟨ha_anti (Nat.zero_le _), (ha_lt_b 0).le.trans (hb_mono (Nat.zero_le _))⟩
            have hV'_eq : V' = Ioo (cSeq (n + 1)) (dSeq (n + 1)) := by
              by_contra hne
              exact Set.disjoint_left.mp
                ((𝒰Seq (n + 1)).1.pairwiseDisjoint hV' (hUSeq (n + 1)) hne)
                (hUV' ha0_in_n) ha0_in_succ
            rw [hV'_eq] at hUV'
            exact (Ioo_subset_Ioo_iff_unitInterval (hcdSeq n)).mp hUV'
          have hdiv_tendsto : Tendsto (fun n : ℕ ↦ ((d : ℝ) - c) / (n + 3 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          have ha_lim : Tendsto aSeq atTop (𝓝 c) :=
            tendsto_subtype_rng.mpr (by simpa [aSeq] using tendsto_const_nhds.add hdiv_tendsto)
          have hb_lim : Tendsto bSeq atTop (𝓝 d) :=
            tendsto_subtype_rng.mpr (by simpa [bSeq] using tendsto_const_nhds.sub hdiv_tendsto)
          exact PermitsLoopDeletion.eq_of_subinterval α hcd hc_le_cSeq hdSeq_le_d
            (antitone_nat_of_succ_le fun n ↦ (h_nested n).1)
            (monotone_nat_of_le_succ fun n ↦ (h_nested n).2) (hcdSeq 0)
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_lim hc_le_cSeq
              fun n ↦ (hsubSeq n ⟨le_rfl, (ha_lt_b n).le⟩).1.le)
            (tendsto_of_tendsto_of_tendsto_of_le_of_le hb_lim tendsto_const_nhds
              (fun n ↦ (hsubSeq n ⟨(ha_lt_b n).le, le_rfl⟩).2.le) hdSeq_le_d) hαSeq
      let 𝒱 : LoopCancellation α := ⟨V_set, hV_loop⟩
      refine ⟨𝒱, trivial, fun 𝒰 h𝒰 ↦ (LoopCancellation.le_iff 𝒰 𝒱).mpr fun U hU ↦ ?_⟩
      obtain ⟨t, htU⟩ := 𝒰.isLoopCancellation.nonempty_of_mem hU
      have htV : t ∈ V := mem_iUnion₂.mpr ⟨𝒰, h𝒰, U, hU, htU⟩
      exact ⟨connectedComponentIn V t, ⟨t, htV, rfl⟩, h_sub_comp 𝒰 h𝒰 U hU t htU⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
      subst hS_ne
      exact ⟨⊥, trivial, fun _ h ↦ False.elim h⟩

/-! ### Theorem 1: Path-connected Hausdorff spaces are arcwise connected -/

/-- General arcwise-connectedness criterion from Section 1 (L156-158): if $X$ is path-connected,
permits loop deletion, and every injective path in $X$ is a topological embedding, then $X$ is
arcwise connected. -/
theorem arcwiseConnectedSpace_of_permitsLoopDeletion [PermitsLoopDeletion X]
    (hpath : IsPathConnectedSpace X)
    (hemb : ∀ ⦃x y : X⦄ (β : Path x y), Injective β → IsEmbedding β) :
    ArcwiseConnectedSpace X where
  exists_isEmbedding_path {x y} hxy := by
    obtain ⟨α⟩ := isPathConnectedSpace_iff.mp hpath x y
    have hnot_loop : ¬ IsLoop α := by simpa using hxy
    obtain ⟨𝒱, hmax⟩ := exists_isMaximal_loopCancellation α
    have hcoll : 𝒱.IsCollapsible := 𝒱.isCollapsible_of_isMaximal hnot_loop hmax
    obtain ⟨β, hβ⟩ := hcoll.exists_isReduction
    have hinj : Injective β := 𝒱.injective_of_isReduction_of_isMaximal hmax hβ
    exact ⟨β, hemb β hinj⟩

/-- Theorem 1 (Section 1, L58-60 & L156-158): Every path-connected
Hausdorff space is arcwise connected. -/
theorem arcwiseConnectedSpace_of_isPathConnectedSpace_of_t2Space [T2Space X]
    (hpath : IsPathConnectedSpace X) :
    ArcwiseConnectedSpace X :=
  arcwiseConnectedSpace_of_permitsLoopDeletion hpath fun _ _ β hinj ↦
    (β.continuous.isClosedEmbedding hinj).isEmbedding

/-- Typeclass instance form of Theorem 1: every `PathConnectedSpace`
that is a `T2Space` is an `ArcwiseConnectedSpace`. -/
instance [PathConnectedSpace X] [T2Space X] : ArcwiseConnectedSpace X :=
  arcwiseConnectedSpace_of_isPathConnectedSpace_of_t2Space
    isPathConnectedSpace_of_pathConnectedSpace

end Papers.arxiv_2207_07242
