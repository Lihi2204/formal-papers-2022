module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarun Kumar Chauhan, Varun Jindal,
   "Cardinal Functions, Bornologies and Strong Whitney convergence", arXiv:2202.02023 (v1),
   https://arxiv.org/abs/2202.02023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Separation.PSpace
public import Papers.arxiv_2202_02023.Invariants

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Bornology.Real

/-!
# Character of Strong Whitney and Whitney Bornology Convergence Topologies

This module formalizes the domination-number characterizations and space-character formulas
for the strong Whitney topology $\tau_{\mathcal{B}}^{sw}$, the Whitney topology
$\tau_{\mathcal{B}}^w$, the strong uniform topology $\tau_{\mathcal{B}}^s$, the uniform
bornology topology $\tau_{\mathcal{B}}$, and the global Whitney topology $\tau^w$ on
$C(X, \mathbb{R})$ from `arXiv:2202.02023v1` under standard Lean axioms:

- Equivalence of compact bornology bases with countable domination and strong domination
  numbers $dn_{\mathcal{B}}^s(X) = dn_{\mathcal{B}}(X) = \aleph_0$, together with the metric
  compactness characterization of $dn(X) = \aleph_0$ and the topological / pseudocompactness
  characterizations of $dn_{\mathcal{B}}(X) = \aleph_0$ and $dn(X) = \aleph_0$.
- Equality of domination and strong domination numbers under `BoundedSpace`, enlargement
  stability, and `Bornology.IsShieldedFromClosed`, together with the cofinite counterexample on
  $[0, 1]$ showing that the converses fail for `BoundedSpace` and enlargement stability.
- Exact character formulas $\chi(C(X), \tau_{\mathcal{B}}^{sw}) = dn_{\mathcal{B}}^s(X) \cdot
  w_X(\mathcal{B})$, $\chi(C(X), \tau_{\mathcal{B}}^s) = w_X(\mathcal{B})$,
  $\chi(C(X), \tau_{\mathcal{B}}) = w_X(\mathcal{B})$,
  $\chi(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot w_X(\mathcal{B})$, and
  $\chi(C(X), \tau^w) = dn(X)$ (including Tychonoff versions for $\tau_{\mathcal{B}}$,
  $\tau_{\mathcal{B}}^w$, and $\tau^w$).
- Sandwich inequalities for $\chi(C(X), \tau_{\mathcal{B}}^{sw})$, the relatively compact
  counterexample on $\mathbb{R}$ separating $\chi(C(\mathbb{R}), \tau_{\mathcal{K}}^{sw})$ from
  $dn(\mathbb{R}) \cdot w_{\mathbb{R}}(\mathcal{K})$, and the three-way equivalence between first
  countability of $\tau_{\mathcal{B}}^{sw}$, first countability of $\tau_{\mathcal{B}}^w$, and
  existence of a countable compact bornology base.

## Main declarations

- `hasCompactBase_tfae`, `strongDominationNumber_eq_aleph0_iff_hasCompactBase`,
  `dominationNumber_eq_aleph0_iff_hasCompactBase`
- `globalDominationNumber_eq_aleph0_iff_compactSpace`,
  `dominationNumber_eq_aleph0_iff_forall_image_isBounded`,
  `globalDominationNumber_eq_aleph0_iff_isPseudocompact`
- `dominationNumber_eq_global_of_boundedSpace`,
  `dominationNumber_eq_strongDominationNumber_of_isEnlargementStable`,
  `cofinite_Icc_zero_one_domination_eq_not_boundedSpace_not_enlargementStable`,
  `dominationNumber_eq_strongDominationNumber_of_isShieldedFromClosed`
- `cardChar_tauBsw`, `cardChar_tauBs`, `cardChar_tauB_of_t35Space`, `cardChar_tauB`,
  `cardChar_tauBw_of_t35Space`, `cardChar_tauBw`, `cardChar_tauW_of_t35Space`, `cardChar_tauW`
- `domination_mul_weight_le_cardChar_tauBsw_le`, `counterexample_caserta_real_relativelyCompact`
- `cardChar_eq_aleph0_tfae`, `cardChar_tauBsw_eq_aleph0_iff_hasCountableCompactBase`,
  `cardChar_tauBw_eq_aleph0_iff_hasCountableCompactBase`

## Source correspondence

- Source paper: `arXiv:2202.02023v1` (`Cardinal_Functions_bornologies_SWC.tex`).
-  (L264–277):
  `hasCompactBase_tfae`, `strongDominationNumber_eq_aleph0_iff_hasCompactBase`,
  `dominationNumber_eq_aleph0_iff_hasCompactBase`.
-  (L291–292): `globalDominationNumber_eq_aleph0_iff_compactSpace`.
- Remark L294: `dominationNumber_eq_aleph0_iff_forall_image_isBounded`,
  `globalDominationNumber_eq_aleph0_iff_isPseudocompact`.
-  (L296–297) and enlargement-stability observation
  (L299): `dominationNumber_eq_global_of_boundedSpace`,
  `dominationNumber_eq_strongDominationNumber_of_isEnlargementStable`,
  `cofinite_Icc_zero_one_domination_eq_not_boundedSpace_not_enlargementStable`.
-  (L306–309):
  `dominationNumber_eq_strongDominationNumber_of_isShieldedFromClosed`.
-  (L342–354): `cardChar_tauBsw`.
- Holá–Novotný Theorem 3.2 cited at L615 and L671: `cardChar_tauBs`, `cardChar_tauB_of_t35Space`,
  `cardChar_tauB`.
-  (L358–370) and  (L593):
  `cardChar_tauBw_of_t35Space`, `cardChar_tauBw`.
-  (L372–373) and L380: `cardChar_tauW_of_t35Space`, `cardChar_tauW`,
  `domination_mul_weight_le_cardChar_tauBsw_le`.
-  (L382–384): `counterexample_caserta_real_relativelyCompact`.
-  (L387–392):
  `cardChar_eq_aleph0_tfae`, `cardChar_tauBsw_eq_aleph0_iff_hasCountableCompactBase`,
  `cardChar_tauBw_eq_aleph0_iff_hasCountableCompactBase`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped Cardinal

universe u

namespace Papers.arxiv_2202_02023

section PrivateHelpers

private lemma card_range_nat_le_aleph0 {α : Type u} (f : ℕ → α) :
    #(Set.range f) ≤ Cardinal.aleph0 := by
  rw [Cardinal.mk_le_aleph0_iff, Set.countable_coe_iff]
  exact Set.countable_range f

private lemma mul_eq_aleph0_iff_of_aleph0_le {κ₁ κ₂ : Cardinal.{u}}
    (h₁ : Cardinal.aleph0 ≤ κ₁) (h₂ : Cardinal.aleph0 ≤ κ₂) :
    κ₁ * κ₂ = Cardinal.aleph0 ↔ κ₁ = Cardinal.aleph0 ∧ κ₂ = Cardinal.aleph0 := by
  rw [Cardinal.mul_eq_max h₁ h₂]
  refine ⟨fun h ↦ ?_, fun ⟨e₁, e₂⟩ ↦ by rw [e₁, e₂, max_self]⟩
  exact ⟨le_antisymm ((le_max_left _ _).trans_eq h) h₁,
    le_antisymm ((le_max_right _ _).trans_eq h) h₂⟩

private lemma bddAbove_of_isBounded_real {S : Set ℝ} (hS : Bornology.IsBounded S) :
    BddAbove S := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hS
  refine ⟨R, fun y hy ↦ ?_⟩
  have hle : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
  rw [dist_zero_right, Real.norm_eq_abs] at hle
  exact (le_abs_self y).trans hle

private lemma isBounded_real_of_bddAbove_and_neg {S : Set ℝ} (h₁ : BddAbove S)
    (h₂ : BddAbove ((fun y ↦ -y) '' S)) : Bornology.IsBounded S := by
  obtain ⟨M₁, hM₁⟩ := h₁
  obtain ⟨M₂, hM₂⟩ := h₂
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨max |M₁| |M₂|, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  have hy₁ : y ≤ |M₁| := (hM₁ hy).trans (le_abs_self M₁)
  have hy₂ : -y ≤ |M₂| := (hM₂ ⟨y, hy, rfl⟩).trans (le_abs_self M₂)
  exact ⟨by linarith [le_max_right |M₁| |M₂|], hy₁.trans (le_max_left |M₁| |M₂|)⟩

private lemma exists_closed_ball_sep_of_isClosed {X : Type*} [MetricSpace X] {B : Set X}
    (hB : IsClosed B) {x₀ : X} (hx₀ : x₀ ∉ B) :
    ∃ δ > 0, x₀ ∉ closure (Metric.thickening δ B) ∧
      ∃ g : C(X, ℝ), (∀ x ∈ closure (Metric.thickening δ B), g x = 0) ∧ g x₀ = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl x₀ hx₀
  have hnot : x₀ ∉ closure (Metric.thickening (r / 2) B) := fun hmem ↦ by
    obtain ⟨y, hyB, hxy⟩ :=
      Metric.mem_thickening_iff.mp (closure_thickening_half_subset B hr hmem)
    rw [dist_comm] at hxy
    exact hball (Metric.mem_ball.mpr hxy) hyB
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    isClosed_singleton (Set.disjoint_singleton_right.mpr hnot)
  exact ⟨r / 2, half_pos hr, hnot, g, fun x hx ↦ hg0 hx, hg1 rfl⟩

private lemma exists_zero_on_closed_one_at_of_completelyRegular {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {B : Set X} (hB : IsClosed B) {x₀ : X} (hx₀ : x₀ ∉ B) :
    ∃ g : C(X, ℝ), (∀ x ∈ B, g x = 0) ∧ g x₀ = 1 := by
  obtain ⟨f, hf_cont, hfx₀, hfB⟩ :=
    CompletelyRegularSpace.completely_regular x₀ B hB hx₀
  refine ⟨⟨fun x ↦ 1 - (f x : ℝ), continuous_const.sub (continuous_subtype_val.comp hf_cont)⟩,
    fun x hx ↦ ?_, ?_⟩
  · have hx1 : (f x : ℝ) = 1 := congrArg Subtype.val (hfB hx)
    simp [hx1]
  · have hx0 : (f x₀ : ℝ) = 0 := congrArg Subtype.val hfx₀
    simp [hx0]

private lemma exists_nhds_sub_of_openNhds_base {Y : Type u} {τ : TopologicalSpace Y} {y : Y}
    {ℬ : Set (Set Y)}
    (hbase : ∀ W, @IsOpen Y τ W → y ∈ W → ∃ U ∈ ℬ, U ⊆ W)
    {W : Set Y} (hW : W ∈ @nhds Y τ y) :
    ∃ U ∈ ℬ, U ⊆ W := by
  let _ : TopologicalSpace Y := τ
  obtain ⟨U, hUℬ, hUW⟩ := hbase (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr hW)
  exact ⟨U, hUℬ, hUW.trans interior_subset⟩

private lemma tauW_eq_tauBw_top (X : Type*) [TopologicalSpace X] : tauW X = tauBw X ⊤ := by
  refine TopologicalSpace.ext_nhds fun f ↦ Filter.ext fun U ↦ ?_
  rw [mem_nhds_tauW_iff X f U, mem_nhds_tauBw_iff X ⊤ f U]
  exact ⟨fun ⟨ε, hε⟩ ↦ ⟨Set.univ, ε, @Bornology.isBounded_top X Set.univ, hε⟩,
    fun ⟨B, ε, _, hε⟩ ↦ ⟨ε, fun g hg ↦
      hε (mem_whitneyBall.mpr fun x _ ↦ mem_whitneyBall.mp hg x trivial)⟩⟩

end PrivateHelpers

/-! ### Compact Bornology Bases and Countable Domination Numbers -/

section CompactBaseAndDomination

/-- On a metric space with a closed bornology `b`, having a compact base is equivalent to
`strongDominationNumber X b = ℵ₀` and to `dominationNumber X b = ℵ₀`. -/
theorem hasCompactBase_tfae (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    List.TFAE
      [HasCompactBase X b,
       strongDominationNumber X b = Cardinal.aleph0,
       dominationNumber X b = Cardinal.aleph0] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨B₀, hB₀, hK⟩ := hasCompactBase_iff.mp h
    let F : Set C(X, ℝ) := Set.range fun n : ℕ ↦ ContinuousMap.const X (n : ℝ)
    have hFs : IsStronglyDominating b F := isStronglyDominating_iff.mpr fun f B hB ↦ by
      obtain ⟨K, hKB₀, hBK⟩ := (@Bornology.IsBase.exists_subset X b B₀ hB₀) hB
      obtain ⟨δ, hδ, hbdd⟩ := isBounded_image_of_isCompact_continuous (hK K hKB₀) f
      obtain ⟨M, hM⟩ := bddAbove_of_isBounded_real hbdd
      obtain ⟨n, hn⟩ := exists_nat_ge M
      refine ⟨δ, hδ, ContinuousMap.const X (n : ℝ), ⟨n, rfl⟩, fun x hx ↦ ?_⟩
      have hxK : x ∈ Metric.thickening δ K := Metric.thickening_subset_of_subset δ hBK hx
      exact (hM ⟨x, hxK, rfl⟩).trans hn
    exact le_antisymm
      ((strongDominationNumber_le_of_isStronglyDominating hFs).trans
        (max_le le_rfl (card_range_nat_le_aleph0 _)))
      (aleph0_le_strongDominationNumber X b)
  tfae_have 2 → 3 := fun h ↦
    le_antisymm ((dominationNumber_le_strongDominationNumber X b).trans_eq h)
      (aleph0_le_dominationNumber X b)
  tfae_have 3 → 1 := fun h ↦ by
    obtain ⟨F, hF, hcard⟩ := exists_isDominating_card_le X b
    have hF_cnt : F.Countable :=
      Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp (hcard.trans_eq h))
    obtain ⟨f, rfl⟩ := hF_cnt.exists_eq_range hF.nonempty
    have hcpt : ∀ B : Set X, @Bornology.IsBounded X b B → IsCompact (closure B) := by
      intro B hB
      by_contra hnc
      have hB_cl : @Bornology.IsBounded X b (closure B) :=
        @Bornology.IsBounded.closure_of_isClosedBornology X _ b _ _ hB
      obtain ⟨x, hx_inj, hx_mem, hx_closed, hx_disc⟩ :=
        exists_closed_discrete_nat_of_not_isCompact_closed isClosed_closure hnc
      let e : ℕ ≃ Set.range x := Equiv.ofInjective x hx_inj
      let g₀ : C(Set.range x, ℝ) :=
        ⟨fun y ↦ f (e.symm y) y.1 + 1, continuous_of_discreteTopology⟩
      obtain ⟨G, hG⟩ := g₀.exists_restrict_eq hx_closed
      obtain ⟨_, ⟨n, rfl⟩, hle⟩ := isDominating_iff.mp hF G (closure B) hB_cl
      have hGx : G (x n) = f n (x n) + 1 := by
        have hpt := DFunLike.congr_fun hG ⟨x n, ⟨n, rfl⟩⟩
        rw [ContinuousMap.restrict_apply] at hpt
        have he : e.symm ⟨x n, ⟨n, rfl⟩⟩ = n := e.symm_apply_eq.mpr (Subtype.ext rfl)
        simpa [g₀, he] using hpt
      linarith [hle (x n) (hx_mem n)]
    refine hasCompactBase_iff.mpr
      ⟨{C : Set X | IsClosed C ∧ @Bornology.IsBounded X b C},
        @Bornology.isBase_closed_of_isClosedBornology X _ b ‹_›, fun C hC ↦ ?_⟩
    rw [← hC.1.closure_eq]
    exact hcpt C hC.2
  tfae_finish

/-- On a metric space with a closed bornology `b`, `strongDominationNumber X b = ℵ₀` if and only
if `b` admits a compact base. -/
theorem strongDominationNumber_eq_aleph0_iff_hasCompactBase (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    strongDominationNumber X b = Cardinal.aleph0 ↔ HasCompactBase X b :=
  (hasCompactBase_tfae X b).out 2 1

/-- On a metric space with a closed bornology `b`, `dominationNumber X b = ℵ₀` if and only if `b`
admits a compact base. -/
theorem dominationNumber_eq_aleph0_iff_hasCompactBase (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    dominationNumber X b = Cardinal.aleph0 ↔ HasCompactBase X b :=
  (hasCompactBase_tfae X b).out 3 1

/-- For a metric space `X`, `globalDominationNumber X = ℵ₀` if and only if `X` is compact. -/
theorem globalDominationNumber_eq_aleph0_iff_compactSpace (X : Type u) [MetricSpace X] :
    globalDominationNumber X = Cardinal.aleph0 ↔ CompactSpace X := by
  have hb : @BoundedSpace X ⊤ := @Bornology.boundedSpace_top X
  have _ : @Bornology.IsClosedBornology X _ ⊤ := @BoundedSpace.instIsClosedBornology X _ ⊤ hb
  rw [globalDominationNumber_def, dominationNumber_eq_aleph0_iff_hasCompactBase X ⊤,
    hasCompactBase_iff]
  refine ⟨fun ⟨B₀, hB₀, hK⟩ ↦ ?_, fun _ ↦
    ⟨{Set.univ}, @Bornology.isBase_singleton_univ X ⊤ hb,
      fun K hK ↦ Set.mem_singleton_iff.mp hK ▸ isCompact_univ⟩⟩
  obtain ⟨K, hKB₀, huniv⟩ :=
    (@Bornology.IsBase.exists_subset X ⊤ B₀ hB₀) (@Bornology.isBounded_top X Set.univ)
  exact isCompact_univ_iff.mp (Set.univ_subset_iff.mp huniv ▸ hK K hKB₀)

private lemma step_one_seq_closed_discrete {y : ℕ → ℝ} (hy : ∀ k, y k + 1 < y (k + 1)) :
    Function.Injective y ∧ IsClosed (Set.range y) ∧ DiscreteTopology (Set.range y) := by
  have hmono : ∀ {j k : ℕ}, j < k → y j + 1 ≤ y k := by
    intro j k hjk
    induction k with
    | zero => exact absurd hjk (Nat.not_lt_zero _)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · linarith [ih hlt, hy k]
      · exact (hy j).le
  have hdist_ge : ∀ {j k : ℕ}, j ≠ k → 1 ≤ dist (y j) (y k) := by
    intro j k hne
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono hlt; rw [abs_of_neg (by linarith)]; linarith
    · have := hmono hgt; rw [abs_of_pos (by linarith)]; linarith
  have hinj : Function.Injective y := fun j k heq ↦ by
    by_contra hne
    have h1 := hdist_ge hne
    rw [heq, dist_self] at h1
    linarith
  refine ⟨hinj, ?_, ?_⟩
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    by_cases hex : ∃ m : ℕ, dist (y m) z < 1 / 2
    · obtain ⟨m, hm⟩ := hex
      have hm' : dist z (y m) < 1 / 2 := by rwa [dist_comm]
      have hzm : 0 < dist z (y m) := dist_pos.mpr fun h ↦ hz ⟨m, h.symm⟩
      refine ⟨min (1 / 2) (dist z (y m)), lt_min (by norm_num) hzm, ?_⟩
      rintro _ hw ⟨n, rfl⟩
      rw [Metric.mem_ball] at hw
      by_cases hnm : n = m
      · subst hnm
        rw [dist_comm] at hw
        linarith [min_le_right (1 / 2) (dist z (y n))]
      · have htri : dist (y n) (y m) ≤ dist (y n) z + dist z (y m) := dist_triangle _ _ _
        linarith [hdist_ge hnm, min_le_left (1 / 2) (dist z (y m)), hm']
    · push Not at hex
      refine ⟨1 / 2, by norm_num, ?_⟩
      rintro _ hw ⟨n, rfl⟩
      exact (hex n).not_gt (by simpa [dist_comm] using Metric.mem_ball.mp hw)
  · rw [discreteTopology_subtype_iff']
    rintro _ ⟨m, rfl⟩
    refine ⟨Metric.ball (y m) (1 / 2), Metric.isOpen_ball, ?_⟩
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨hw, n, rfl⟩
      rw [Set.mem_singleton_iff]
      by_contra hnm
      have hne : n ≠ m := fun h ↦ hnm (congrArg y h)
      have hlt : dist (y n) (y m) < 1 / 2 := Metric.mem_ball.mp hw
      linarith [hdist_ge hne]
    · rw [Set.mem_singleton_iff] at hw; subst hw
      exact ⟨Metric.mem_ball_self (by norm_num), Set.mem_range_self m⟩

/-- On any topological space `X` with bornology `b`, `dominationNumber X b = ℵ₀` if and only if
every `f : C(X, ℝ)` is bounded on every `b`-bounded subset of `X`. -/
theorem dominationNumber_eq_aleph0_iff_forall_image_isBounded (X : Type u) [TopologicalSpace X]
    (b : Bornology X) :
    dominationNumber X b = Cardinal.aleph0 ↔
      ∀ B : Set X, @Bornology.IsBounded X b B → ∀ f : C(X, ℝ), Bornology.IsBounded (f '' B) := by
  refine ⟨fun h B hB g ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, hF, hcard⟩ := exists_isDominating_card_le X b
    have hF_cnt : F.Countable :=
      Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp (hcard.trans_eq h))
    obtain ⟨f, rfl⟩ := hF_cnt.exists_eq_range hF.nonempty
    have hbdd_above : ∀ h₀ : C(X, ℝ), BddAbove (h₀ '' B) := by
      intro h₀
      by_contra hnot
      rw [not_bddAbove_iff] at hnot
      have hstep : ∀ r : ℝ, ∃ x ∈ B, r < h₀ x := fun r ↦ by
        obtain ⟨_, ⟨x, hxB, rfl⟩, hr⟩ := hnot r
        exact ⟨x, hxB, hr⟩
      let x : ℕ → X := Nat.rec (hstep 0).choose fun _ xk ↦ (hstep (h₀ xk + 1)).choose
      have hxB : ∀ k, x k ∈ B := fun k ↦ by
        cases k with
        | zero => exact (hstep 0).choose_spec.1
        | succ k => exact (hstep (h₀ (x k) + 1)).choose_spec.1
      have hy_step : ∀ k, h₀ (x k) + 1 < h₀ (x (k + 1)) := fun k ↦
        (hstep (h₀ (x k) + 1)).choose_spec.2
      let y : ℕ → ℝ := fun k ↦ h₀ (x k)
      obtain ⟨hy_inj, hy_closed, hy_disc⟩ := step_one_seq_closed_discrete (y := y) hy_step
      let e : ℕ ≃ Set.range y := Equiv.ofInjective y hy_inj
      let φ₀ : C(Set.range y, ℝ) :=
        ⟨fun z ↦
          let k := e.symm z
          (Finset.Iic k).sup' Finset.nonempty_Iic (fun i ↦ f i (x k)) + 1,
          continuous_of_discreteTopology⟩
      obtain ⟨φ, hφ⟩ := φ₀.exists_restrict_eq hy_closed
      obtain ⟨_, ⟨j, rfl⟩, hdom⟩ := isDominating_iff.mp hF (φ.comp h₀) B hB
      have hle := hdom (x j) (hxB j)
      have hval : (φ.comp h₀) (x j) =
          (Finset.Iic j).sup' Finset.nonempty_Iic (fun i ↦ f i (x j)) + 1 := by
        have hpt := DFunLike.congr_fun hφ ⟨y j, ⟨j, rfl⟩⟩
        rw [ContinuousMap.restrict_apply] at hpt
        have he : e.symm ⟨y j, ⟨j, rfl⟩⟩ = j := e.symm_apply_eq.mpr (Subtype.ext rfl)
        simpa [φ₀, y, he] using hpt
      have hsup : f j (x j) ≤ (Finset.Iic j).sup' Finset.nonempty_Iic (fun i ↦ f i (x j)) :=
        Finset.le_sup' (fun i ↦ f i (x j)) (Finset.mem_Iic.mpr le_rfl)
      linarith
    refine isBounded_real_of_bddAbove_and_neg (hbdd_above g) ?_
    have heq : (fun y ↦ -y) '' (g '' B) = ((-g : C(X, ℝ)) '' B) := by
      ext r
      simp only [Set.mem_image, exists_exists_and_eq_and, ContinuousMap.neg_apply]
    rw [heq]
    exact hbdd_above (-g)
  · let F : Set C(X, ℝ) := Set.range fun n : ℕ ↦ ContinuousMap.const X (n : ℝ)
    have hFd : IsDominating b F := isDominating_iff.mpr fun f B hB ↦ by
      obtain ⟨M, hM⟩ := bddAbove_of_isBounded_real (h B hB f)
      obtain ⟨n, hn⟩ := exists_nat_ge M
      exact ⟨ContinuousMap.const X (n : ℝ), ⟨n, rfl⟩, fun x hx ↦ (hM ⟨x, hx, rfl⟩).trans hn⟩
    exact le_antisymm
      ((dominationNumber_le_of_isDominating hFd).trans
        (max_le le_rfl (card_range_nat_le_aleph0 _)))
      (aleph0_le_dominationNumber X b)

/-- On any topological space `X`, `globalDominationNumber X = ℵ₀` if and only if `X` is
pseudocompact (`TopologicalSpace.IsPseudocompact X`). -/
theorem globalDominationNumber_eq_aleph0_iff_isPseudocompact (X : Type u) [TopologicalSpace X] :
    globalDominationNumber X = Cardinal.aleph0 ↔ TopologicalSpace.IsPseudocompact X := by
  rw [globalDominationNumber_def, dominationNumber_eq_aleph0_iff_forall_image_isBounded X ⊤,
    TopologicalSpace.isPseudocompact_iff]
  refine ⟨fun h f ↦ ?_, fun h B _ f ↦ (h f).subset (Set.image_subset_range f B)⟩
  simpa [Set.image_univ] using h Set.univ (@Bornology.isBounded_top X Set.univ) f

end CompactBaseAndDomination

/-! ### Equality of Domination and Strong Domination Numbers -/

section EqualityOfDominationNumbers

/-- If `X` is `b`-bounded (`BoundedSpace`), both `dominationNumber X b` and
`strongDominationNumber X b` coincide with `globalDominationNumber X`. -/
theorem dominationNumber_eq_global_of_boundedSpace (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) (hb : @BoundedSpace X b) :
    dominationNumber X b = globalDominationNumber X ∧
      strongDominationNumber X b = globalDominationNumber X :=
  ⟨dominationNumber_of_boundedSpace hb, strongDominationNumber_of_boundedSpace hb⟩

/-- If a bornology `b` on a pseudometric space `X` is stable under small enlargements, then
`dominationNumber X b = strongDominationNumber X b`. -/
theorem dominationNumber_eq_strongDominationNumber_of_isEnlargementStable (X : Type u)
    [PseudoMetricSpace X] (b : Bornology X) (hb : Bornology.IsEnlargementStable X b) :
    dominationNumber X b = strongDominationNumber X b := by
  refine le_antisymm (dominationNumber_le_strongDominationNumber X b) ?_
  obtain ⟨F, hF, hcard⟩ := exists_isDominating_card_le X b
  have hFs : IsStronglyDominating b F := isStronglyDominating_iff.mpr fun f B hB ↦ by
    obtain ⟨δ, hδ, hthick⟩ := (Bornology.isEnlargementStable_iff X b).mp hb B hB
    obtain ⟨g, hgF, hfg⟩ := isDominating_iff.mp hF f (Metric.thickening δ B) hthick
    exact ⟨δ, hδ, g, hgF, hfg⟩
  exact (strongDominationNumber_le_of_isStronglyDominating hFs).trans
    (max_le (aleph0_le_dominationNumber X b) hcard)

/-- On `[0, 1]` endowed with the cofinite bornology, `dn_{\mathcal{F}}([0, 1]) =
dn_{\mathcal{F}}^s([0, 1]) = dn([0, 1]) = ℵ₀`, yet `[0, 1]` is neither bounded nor enlargement
stable in `Bornology.cofinite`. -/
theorem cofinite_Icc_zero_one_domination_eq_not_boundedSpace_not_enlargementStable :
    dominationNumber (Set.Icc (0 : ℝ) 1) Bornology.cofinite =
        strongDominationNumber (Set.Icc (0 : ℝ) 1) Bornology.cofinite ∧
      strongDominationNumber (Set.Icc (0 : ℝ) 1) Bornology.cofinite =
        globalDominationNumber (Set.Icc (0 : ℝ) 1) ∧
      ¬ @BoundedSpace (Set.Icc (0 : ℝ) 1) Bornology.cofinite ∧
      ¬ Bornology.IsEnlargementStable (Set.Icc (0 : ℝ) 1) Bornology.cofinite := by
  let I := Set.Icc (0 : ℝ) 1
  have hglob : globalDominationNumber I = Cardinal.aleph0 :=
    (globalDominationNumber_eq_aleph0_iff_compactSpace I).mpr inferInstance
  have hsdn : strongDominationNumber I Bornology.cofinite = Cardinal.aleph0 :=
    le_antisymm
      ((strongDominationNumber_le_globalDominationNumber I Bornology.cofinite).trans_eq hglob)
      (aleph0_le_strongDominationNumber I Bornology.cofinite)
  have hdn : dominationNumber I Bornology.cofinite = Cardinal.aleph0 :=
    le_antisymm
      ((dominationNumber_le_strongDominationNumber I Bornology.cofinite).trans_eq hsdn)
      (aleph0_le_dominationNumber I Bornology.cofinite)
  have hinf_nat : Function.Injective (fun n : ℕ ↦ (⟨1 / ((n : ℝ) + 2), by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩ : I)) := by
    intro m n hmn
    have hval : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg Subtype.val hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hmul : 1 * ((n : ℝ) + 2) = 1 * ((m : ℝ) + 2) :=
      (div_eq_div_iff hm_pos.ne' hn_pos.ne').mp hval
    exact Nat.cast_inj.mp (by linarith : (m : ℝ) = (n : ℝ))
  have hnot_bdd : ¬ @BoundedSpace I Bornology.cofinite := by
    rw [Bornology.boundedSpace_cofinite_iff]
    exact not_finite_iff_infinite.mpr (Infinite.of_injective _ hinf_nat)
  have hnot_enl : ¬ Bornology.IsEnlargementStable I Bornology.cofinite := by
    intro henl
    let z₀ : I := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hz₀ : @Bornology.IsBounded I Bornology.cofinite ({z₀} : Set I) :=
      Bornology.isBounded_cofinite_iff.mpr (Set.finite_singleton z₀)
    obtain ⟨ζ, hζ, hthick⟩ :=
      (Bornology.isEnlargementStable_iff I Bornology.cofinite).mp henl {z₀} hz₀
    have hfin : (Metric.thickening ζ ({z₀} : Set I)).Finite :=
      Bornology.isBounded_cofinite_iff.mp hthick
    let r : ℝ := min 1 (ζ / 2)
    have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hζ)
    let ι : ℕ → Metric.thickening ζ ({z₀} : Set I) := fun n ↦
      ⟨⟨r / ((n : ℝ) + 2), ⟨by positivity,
          (div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
            (min_le_left 1 (ζ / 2))⟩⟩,
        Metric.mem_thickening_iff.mpr ⟨z₀, rfl, by
          change dist (r / ((n : ℝ) + 2)) (0 : ℝ) < ζ
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact ((div_le_self hr_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
            (min_le_right 1 (ζ / 2))).trans_lt (half_lt_self hζ)⟩⟩
    have hι_inj : Function.Injective ι := fun m n hmn ↦ by
      have hval : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) :=
        congrArg (fun p ↦ p.1.1) hmn
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hmul : r * ((n : ℝ) + 2) = r * ((m : ℝ) + 2) :=
        (div_eq_div_iff hm_pos.ne' hn_pos.ne').mp hval
      have heq : (n : ℝ) + 2 = (m : ℝ) + 2 := mul_left_cancel₀ hr_pos.ne' hmul
      exact Nat.cast_inj.mp (by linarith : (m : ℝ) = (n : ℝ))
    exact not_finite_iff_infinite.mpr (Infinite.of_injective ι hι_inj) hfin.to_subtype
  exact ⟨hdn.trans hsdn.symm, hsdn.trans hglob.symm, hnot_bdd, hnot_enl⟩

/-- If a closed bornology `b` on a metric space `X` is shielded from closed sets, then
`dominationNumber X b = strongDominationNumber X b`. -/
theorem dominationNumber_eq_strongDominationNumber_of_isShieldedFromClosed (X : Type u)
    [MetricSpace X] (b : Bornology X) [@Bornology.IsClosedBornology X _ b]
    (hb : Bornology.IsShieldedFromClosed X b) :
    dominationNumber X b = strongDominationNumber X b := by
  refine le_antisymm (dominationNumber_le_strongDominationNumber X b) ?_
  obtain ⟨F, hF, hcard⟩ := exists_isDominating_card_le X b
  have hFs : IsStronglyDominating b F := isStronglyDominating_iff.mpr fun f B hB ↦ by
    let B' : Set X := closure B
    have hB'_bdd : @Bornology.IsBounded X b B' :=
      @Bornology.IsBounded.closure_of_isClosedBornology X _ b _ _ hB
    obtain ⟨B₁, hB₁_bdd, hsh⟩ := hb.exists_isShield hB'_bdd
    obtain ⟨g, hgF, hfg₁⟩ := isDominating_iff.mp hF (ContinuousMap.const X 1 + f) B₁ hB₁_bdd
    suffices hex : ∃ δ > 0, ∀ x ∈ Metric.thickening δ B', f x ≤ g x by
      obtain ⟨δ, hδ, hle⟩ := hex
      exact ⟨δ, hδ, g, hgF, fun x hx ↦ hle x (by rwa [Metric.thickening_closure])⟩
    by_contra! hbad
    have hstep : ∀ n : ℕ, ∃ x ∈ Metric.thickening (1 / ((n : ℝ) + 1)) B', g x < f x :=
      fun n ↦ hbad (1 / ((n : ℝ) + 1)) (by positivity)
    choose x hx_thick hgf using hstep
    let A : Set X := Set.range x
    have hdisj : Disjoint A B₁ := Set.disjoint_left.mpr <| by
      rintro _ ⟨n, rfl⟩ hxB₁
      have h1 : 1 + f (x n) ≤ g (x n) := hfg₁ (x n) hxB₁
      linarith [hgf n]
    by_cases hA_closed : IsClosed A
    · obtain ⟨δ, hδ, hdisj_thick⟩ := hsh.exists_disjoint_thickening hA_closed hdisj
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact Set.disjoint_left.mp hdisj_thick ⟨n, rfl⟩
        (Metric.thickening_mono hn.le B' (hx_thick n))
    · have hnot_sub : ¬ closure A ⊆ A := fun hsub ↦
        hA_closed (closure_eq_iff_isClosed.mp (Set.Subset.antisymm hsub subset_closure))
      obtain ⟨x₀, hx₀_cl, hx₀_notA⟩ := Set.not_subset.mp hnot_sub
      have hx₀_B' : x₀ ∈ B' := by
        change x₀ ∈ closure B
        rw [← isClosed_closure.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
        let F_N : Set X := x '' {k : ℕ | k < N}
        have hFN_closed : IsClosed F_N := ((Set.finite_lt_nat N).image x).isClosed
        have hx₀_notFN : x₀ ∉ F_N := by
          rintro ⟨k, _, rfl⟩
          exact hx₀_notA ⟨k, rfl⟩
        have hU_open : IsOpen (Metric.ball x₀ (ε / 2) ∩ F_Nᶜ) :=
          Metric.isOpen_ball.inter hFN_closed.isOpen_compl
        obtain ⟨_, ⟨⟨hball, hnotFN⟩, n, rfl⟩⟩ :=
          mem_closure_iff.mp hx₀_cl _ hU_open ⟨Metric.mem_ball_self (half_pos hε), hx₀_notFN⟩
        have hNn : N ≤ n := by
          by_contra hlt
          exact hnotFN ⟨n, not_le.mp hlt, rfl⟩
        obtain ⟨y, hyB', hxy⟩ := Metric.mem_thickening_iff.mp (hx_thick n)
        have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
        refine ⟨y, hyB', ?_⟩
        have htri : dist x₀ y ≤ dist x₀ (x n) + dist (x n) y := dist_triangle _ _ _
        rw [Metric.mem_ball, dist_comm] at hball
        linarith
      have h1 : 1 + f x₀ ≤ g x₀ := hfg₁ x₀ (hsh.subset hx₀_B')
      have h2 : g x₀ ≤ f x₀ :=
        closure_minimal (by rintro _ ⟨n, rfl⟩; exact (hgf n).le)
          (isClosed_le g.continuous f.continuous) hx₀_cl
      linarith
  exact (strongDominationNumber_le_of_isStronglyDominating hFs).trans
    (max_le (aleph0_le_dominationNumber X b) hcard)

end EqualityOfDominationNumbers

/-! ### Character of Strong Whitney, Strong Uniform, Uniform, and Whitney Topologies -/

section CharacterFormulas

private lemma cardPointChar_le_mul_of_prod_nhds {Y : Type u} {τ : TopologicalSpace Y} {y : Y}
    {α β : Type u} {s : Set α} {t : Set β} (f : ↥s × ↥t → Set Y) {κ₁ κ₂ : Cardinal.{u}}
    (hℵ₁ : Cardinal.aleph0 ≤ κ₁) (hℵ₂ : Cardinal.aleph0 ≤ κ₂) (ht : #t ≤ κ₁) (hs : #s ≤ κ₂)
    (hsub : ∀ p : ↥s × ↥t, f p ∈ @nhds Y τ y)
    (hbase : ∀ U ∈ @nhds Y τ y, ∃ p : ↥s × ↥t, f p ⊆ U) :
    cardPointChar τ y ≤ κ₁ * κ₂ := by
  have hcard : #(Set.range f) ≤ κ₁ * κ₂ := calc
    #(Set.range f) ≤ #(↥s × ↥t) := Cardinal.mk_range_le
    _ = #s * #t := by simp [Cardinal.mk_prod]
    _ = #t * #s := mul_comm _ _
    _ ≤ κ₁ * κ₂ := mul_le_mul' ht hs
  have hℵ₀ : Cardinal.aleph0 ≤ κ₁ * κ₂ := by
    rw [Cardinal.mul_eq_max hℵ₁ hℵ₂]; exact le_max_of_le_left hℵ₁
  refine (cardPointChar_le_of_nhds_base (ℬ := Set.range f) ?_ ?_).trans (max_le hℵ₀ hcard)
  · rintro _ ⟨p, rfl⟩; exact hsub p
  · intro U hU; obtain ⟨p, hp⟩ := hbase U hU; exact ⟨f p, ⟨p, rfl⟩, hp⟩

private lemma cardPointChar_le_bornologyWeight_of_unif {X : Type u} [TopologicalSpace X]
    {b : Bornology X} {τ : TopologicalSpace C(X, ℝ)} (ball0 : Set X → ℝ → Set C(X, ℝ))
    (hmem : ∀ {B : Set X} {ε : ℝ}, @Bornology.IsBounded X b B → 0 < ε →
      ball0 B ε ∈ @nhds C(X, ℝ) τ 0)
    (hnhds : ∀ U ∈ @nhds C(X, ℝ) τ 0, ∃ (B : Set X) (ε : ℝ),
      @Bornology.IsBounded X b B ∧ 0 < ε ∧ ball0 B ε ⊆ U)
    (hmono : ∀ {B₁ B : Set X} {ε₁ ε₂ : ℝ}, B₁ ⊆ B → ε₁ < ε₂ → ball0 B ε₁ ⊆ ball0 B₁ ε₂) :
    cardPointChar τ 0 ≤ bornologyWeight X b := by
  obtain ⟨B₀, hB₀, hB₀_card⟩ := exists_isBase_card_le_bornologyWeight X b
  have hle := cardPointChar_le_mul_of_prod_nhds (s := B₀) (t := (Set.univ : Set (ULift.{u} ℕ)))
    (fun p ↦ ball0 p.1.1 (1 / ((p.2.1.down : ℝ) + 1))) le_rfl (aleph0_le_bornologyWeight X b)
    (by simp) hB₀_card
    (fun p ↦ hmem (@Bornology.IsBase.isBounded X b B₀ hB₀ p.1.1 p.1.2) (by positivity))
    fun U hU ↦ by
      obtain ⟨B₁, ε, hB₁, hε, hεU⟩ := hnhds U hU
      obtain ⟨B, hBB₀, hB₁B⟩ := (@Bornology.IsBase.exists_subset X b B₀ hB₀) hB₁
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨(⟨B, hBB₀⟩, ⟨ULift.up n, trivial⟩), (hmono hB₁B hn).trans hεU⟩
  simpa [Cardinal.mul_eq_max le_rfl (aleph0_le_bornologyWeight X b),
    max_eq_right (aleph0_le_bornologyWeight X b)] using hle

private lemma bornologyWeight_le_of_local_sep {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {τ : TopologicalSpace C(X, ℝ)} {ℬ : Set (Set C(X, ℝ))}
    (hcard : #ℬ ≤ cardChar τ)
    (hbase : ∀ W, @IsOpen C(X, ℝ) τ W → (0 : C(X, ℝ)) ∈ W → ∃ U ∈ ℬ, U ⊆ W)
    {B_u : ℬ → Set X} {ball_u : ℬ → Set C(X, ℝ)}
    (hB_bdd : ∀ u : ℬ, @Bornology.IsBounded X b (B_u u))
    (hball_sub : ∀ u : ℬ, ball_u u ⊆ u.1)
    (hsep : ∀ B' : Set X, @Bornology.IsBounded X b B' →
      ∃ W ∈ @nhds C(X, ℝ) τ 0, ∀ u : ℬ, ∀ x₀ ∈ B', x₀ ∉ B_u u →
        ∃ g ∈ ball_u u, g ∉ W) :
    bornologyWeight X b ≤ cardChar τ := by
  have hbase_B : @Bornology.IsBase X b (Set.range B_u) := by
    refine (@Bornology.isBase_iff X b).mpr ⟨(by rintro _ ⟨u, rfl⟩; exact hB_bdd u),
      fun B' hB' ↦ ?_⟩
    obtain ⟨W, hW, hW_sep⟩ := hsep B' hB'
    obtain ⟨U, hUℬ, hUW⟩ := exists_nhds_sub_of_openNhds_base hbase hW
    let u : ℬ := ⟨U, hUℬ⟩
    refine ⟨B_u u, ⟨u, rfl⟩, fun x₀ hx₀ ↦ ?_⟩
    by_contra hx₀_not
    obtain ⟨g, hg_in, hg_out⟩ := hW_sep u x₀ hx₀ hx₀_not
    exact hg_out (hUW (hball_sub u hg_in))
  exact (bornologyWeight_le_of_isBase hbase_B).trans
    (max_le (aleph0_le_cardChar _) (Cardinal.mk_range_le.trans hcard))

/-- Character of the strong Whitney topology: for any metric space `X` and closed bornology `b`,
`\chi(C(X), \tau_{\mathcal{B}}^{sw}) = dn_{\mathcal{B}}^s(X) \cdot w_X(\mathcal{B})`. -/
theorem cardChar_tauBsw (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauBsw X b) = strongDominationNumber X b * bornologyWeight X b := by
  have hhom : cardChar (tauBsw X b) = cardPointChar (tauBsw X b) 0 :=
    cardChar_eq_cardPointChar (isTopologicallyHomogeneous_tauBsw X b) 0
  refine le_antisymm ?_ ?_
  · obtain ⟨B₀, hB₀, hB₀_card⟩ := exists_isBase_card_le_bornologyWeight X b
    obtain ⟨F, hF_card, hF⟩ := exists_pos_stronglyDominating_card_le X b
    rw [hhom]
    refine cardPointChar_le_mul_of_prod_nhds
      (fun p : ↥B₀ × ↥F ↦ strongWhitneyBall p.1.1 p.2.1.inv 0)
      (aleph0_le_strongDominationNumber X b) (aleph0_le_bornologyWeight X b) hF_card hB₀_card
      (fun p ↦ strongWhitneyBall_mem_nhds_tauBsw X b
        (@Bornology.IsBase.isBounded X b B₀ hB₀ p.1.1 p.1.2) p.2.1.inv 0)
      fun U hU ↦ ?_
    obtain ⟨B₁, ψ, hB₁, hψU⟩ := (mem_nhds_tauBsw_zero_iff X b U).mp hU
    obtain ⟨B, hBB₀, hB₁B⟩ := (@Bornology.IsBase.exists_subset X b B₀ hB₀) hB₁
    obtain ⟨δ₁, hδ₁, φ, hφF, hφ⟩ :=
      hF ψ.inv.toContinuousMap B (@Bornology.IsBase.isBounded X b B₀ hB₀ B hBB₀)
    refine ⟨(⟨B, hBB₀⟩, ⟨φ, hφF⟩), fun g hg ↦ hψU ?_⟩
    obtain ⟨δ₂, hδ₂, hg₂⟩ := mem_strongWhitneyBall_zero.mp hg
    refine mem_strongWhitneyBall_zero.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
    have hxB : x ∈ Metric.thickening (min δ₁ δ₂) B :=
      Metric.thickening_subset_of_subset _ hB₁B hx
    have hlt : |g x| < (φ x)⁻¹ := by
      have h := hg₂ x (Metric.thickening_mono (min_le_right δ₁ δ₂) B hxB)
      rwa [PosContinuousMap.inv_apply] at h
    have hle_inv : (ψ x)⁻¹ ≤ φ x := by
      have h := hφ x (Metric.thickening_mono (min_le_left δ₁ δ₂) B hxB)
      rwa [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.inv_apply] at h
    exact hlt.trans_le ((inv_anti₀ (inv_pos.mpr (ψ.apply_pos x)) hle_inv).trans_eq (inv_inv _))
  · obtain ⟨ℬ, hsub, hcard, hbase⟩ := exists_openNhds_base_card_le_cardPointChar (tauBsw X b) 0
    rw [← hhom] at hcard
    have hnhds : ∀ u : ℬ, ∃ (B : Set X) (φ : PosContinuousMap X),
        IsClosed B ∧ @Bornology.IsBounded X b B ∧ strongWhitneyBall B φ 0 ⊆ u.1 := fun u ↦
      (mem_nhds_tauBsw_zero_iff_closed X b u.1).mp
        (@IsOpen.mem_nhds C(X, ℝ) (tauBsw X b) 0 u.1 (hsub u.1 u.2).1 (hsub u.1 u.2).2)
    choose B_u φ_u hB_closed hB_bdd hball_sub using hnhds
    have hw_le : bornologyWeight X b ≤ cardChar (tauBsw X b) :=
      bornologyWeight_le_of_local_sep hcard hbase hB_bdd hball_sub fun B' hB' ↦ by
        let c_half : PosContinuousMap X := PosContinuousMap.const X (1 / 2) (by norm_num)
        refine ⟨strongWhitneyBall B' c_half 0,
          strongWhitneyBall_mem_nhds_tauBsw X b hB' c_half 0, fun u x₀ hx₀ hx₀_not ↦ ?_⟩
        obtain ⟨δ, hδ, -, g, hg0, hg1⟩ := exists_closed_ball_sep_of_isClosed (hB_closed u) hx₀_not
        refine ⟨g, mem_strongWhitneyBall_zero.mpr ⟨δ, hδ, fun x hx ↦ by
          rw [hg0 x (subset_closure hx), abs_zero]; exact (φ_u u).apply_pos x⟩, fun hg_out ↦ ?_⟩
        obtain ⟨δ', hδ', hg_lt⟩ := mem_strongWhitneyBall_zero.mp hg_out
        have h1 : |g x₀| < c_half x₀ := hg_lt x₀ (Metric.self_subset_thickening hδ' B' hx₀)
        rw [PosContinuousMap.const_apply, hg1, abs_one] at h1
        linarith
    have hdom : IsStronglyDominating b
        (Set.range fun u : ℬ ↦ (φ_u u).inv.toContinuousMap) := by
      rw [isStronglyDominating_iff]
      intro g B' hB'
      let ψ : PosContinuousMap X := PosContinuousMap.oneAddAbs g
      let ε' : PosContinuousMap X := ((PosContinuousMap.const X 2 zero_lt_two).mul ψ).inv
      obtain ⟨U, hUℬ, hUW⟩ := exists_nhds_sub_of_openNhds_base hbase
        (strongWhitneyBall_mem_nhds_tauBsw X b hB' ε' 0)
      let u : ℬ := ⟨U, hUℬ⟩
      let H : PosContinuousMap X := (φ_u u).half.min ε'
      have hH_in : H.toContinuousMap ∈ strongWhitneyBall (B_u u) (φ_u u) 0 :=
        mem_strongWhitneyBall_zero.mpr ⟨1, zero_lt_one, fun x _ ↦ by
          rw [PosContinuousMap.toContinuousMap_apply, abs_of_pos (H.apply_pos x),
            show H x = Min.min ((φ_u u).half x) (ε' x) from PosContinuousMap.min_apply _ _ x,
            PosContinuousMap.half_apply]
          exact (min_le_left _ _).trans_lt (half_lt_self ((φ_u u).apply_pos x))⟩
      obtain ⟨δ, hδ, hH_lt⟩ := mem_strongWhitneyBall_zero.mp (hUW (hball_sub u hH_in))
      refine ⟨δ, hδ, (φ_u u).inv.toContinuousMap, ⟨u, rfl⟩, fun x hx ↦ ?_⟩
      have hφ_le : φ_u u x ≤ (ψ x)⁻¹ := by
        by_contra! hgt
        have hε_lt : ε' x < (φ_u u).half x := by
          have hε_eq : ε' x = (2 * ψ x)⁻¹ := by
            simp [ε', PosContinuousMap.inv_apply, PosContinuousMap.mul_apply,
              PosContinuousMap.const_apply]
          rw [hε_eq, PosContinuousMap.half_apply, mul_inv_rev, ← div_eq_mul_inv]
          exact div_lt_div_of_pos_right hgt zero_lt_two
        have hHx : H x = ε' x :=
          (PosContinuousMap.min_apply _ _ x).trans (min_eq_right hε_lt.le)
        have hlt := hH_lt x hx
        rw [PosContinuousMap.toContinuousMap_apply, hHx, abs_of_pos (ε'.apply_pos x)] at hlt
        exact lt_irrefl _ hlt
      rw [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.inv_apply]
      exact (PosContinuousMap.le_oneAddAbs g x).trans
        (((inv_inv (ψ x)).symm).trans_le (inv_anti₀ ((φ_u u).apply_pos x) hφ_le))
    have hdn_le : strongDominationNumber X b ≤ cardChar (tauBsw X b) :=
      (strongDominationNumber_le_of_isStronglyDominating hdom).trans
        (max_le (aleph0_le_cardChar _) (Cardinal.mk_range_le.trans hcard))
    rw [Cardinal.mul_eq_max (aleph0_le_strongDominationNumber X b)
      (aleph0_le_bornologyWeight X b)]
    exact max_le hdn_le hw_le

/-- Character of the strong uniform topology: for any metric space `X` and closed bornology `b`,
`\chi(C(X), \tau_{\mathcal{B}}^s) = w_X(\mathcal{B})`. -/
theorem cardChar_tauBs (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauBs X b) = bornologyWeight X b := by
  have hhom : cardChar (tauBs X b) = cardPointChar (tauBs X b) 0 :=
    cardChar_eq_cardPointChar (isTopologicallyHomogeneous_tauBs X b) 0
  refine le_antisymm ?_ ?_
  · rw [hhom]
    exact cardPointChar_le_bornologyWeight_of_unif (fun B ε ↦ strongUniformBall B ε 0)
      (fun hB hε ↦ strongUniformBall_mem_nhds_tauBs X b hB hε 0)
      (fun U hU ↦ (mem_nhds_tauBs_zero_iff X b U).mp hU)
      fun hB₁B hε g hg ↦
        let ⟨δ, hδ, hgδ⟩ := mem_strongUniformBall_zero.mp hg
        mem_strongUniformBall_zero.mpr
          ⟨δ, hδ, fun x hx ↦ (hgδ x (Metric.thickening_subset_of_subset δ hB₁B hx)).trans hε⟩
  · obtain ⟨ℬ, hsub, hcard, hbase⟩ := exists_openNhds_base_card_le_cardPointChar (tauBs X b) 0
    rw [← hhom] at hcard
    choose B_u ε_u hB_closed hB_bdd hε_pos hball_sub using fun u : ℬ ↦
      (mem_nhds_tauBs_zero_iff_closed X b u.1).mp
        (@IsOpen.mem_nhds C(X, ℝ) (tauBs X b) 0 u.1 (hsub u.1 u.2).1 (hsub u.1 u.2).2)
    exact bornologyWeight_le_of_local_sep hcard hbase hB_bdd hball_sub fun B' hB' ↦ by
      refine ⟨strongUniformBall B' (1 / 2) 0,
        strongUniformBall_mem_nhds_tauBs X b hB' (by norm_num) 0, fun u x₀ hx₀ hx₀_not ↦ ?_⟩
      obtain ⟨δ, hδ, -, g, hg0, hg1⟩ := exists_closed_ball_sep_of_isClosed (hB_closed u) hx₀_not
      refine ⟨g, mem_strongUniformBall_zero.mpr ⟨δ, hδ, fun x hx ↦ by
        rw [hg0 x (subset_closure hx), abs_zero]; exact hε_pos u⟩, fun hg_out ↦ ?_⟩
      obtain ⟨δ', hδ', hg_lt⟩ := mem_strongUniformBall_zero.mp hg_out
      have h1 : |g x₀| < 1 / 2 := hg_lt x₀ (Metric.self_subset_thickening hδ' B' hx₀)
      rw [hg1, abs_one] at h1; linarith

/-- Character of the uniform bornology topology `\tau_{\mathcal{B}}` on any Tychonoff space `X`
with a closed bornology `b`: `\chi(C(X), \tau_{\mathcal{B}}) = w_X(\mathcal{B})`. -/
theorem cardChar_tauB_of_t35Space (X : Type u) [TopologicalSpace X] [T35Space X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauB X b) = bornologyWeight X b := by
  have hhom : cardChar (tauB X b) = cardPointChar (tauB X b) 0 :=
    cardChar_eq_cardPointChar (isTopologicallyHomogeneous_tauB X b) 0
  refine le_antisymm ?_ ?_
  · rw [hhom]
    exact cardPointChar_le_bornologyWeight_of_unif (fun B ε ↦ uniformBall B ε 0)
      (fun hB hε ↦ uniformBall_mem_nhds_tauB X b hB hε 0)
      (fun U hU ↦ (mem_nhds_tauB_zero_iff X b U).mp hU)
      fun hB₁B hε g hg ↦ mem_uniformBall_zero.mpr fun x hx ↦
        (mem_uniformBall_zero.mp hg x (hB₁B hx)).trans hε
  · obtain ⟨ℬ, hsub, hcard, hbase⟩ := exists_openNhds_base_card_le_cardPointChar (tauB X b) 0
    rw [← hhom] at hcard
    choose B_u ε_u hB_closed hB_bdd hε_pos hball_sub using fun u : ℬ ↦
      (mem_nhds_tauB_zero_iff_closed X b u.1).mp
        (@IsOpen.mem_nhds C(X, ℝ) (tauB X b) 0 u.1 (hsub u.1 u.2).1 (hsub u.1 u.2).2)
    exact bornologyWeight_le_of_local_sep hcard hbase hB_bdd hball_sub fun B' hB' ↦ by
      refine ⟨uniformBall B' (1 / 2) 0,
        uniformBall_mem_nhds_tauB X b hB' (by norm_num) 0, fun u x₀ hx₀ hx₀_not ↦ ?_⟩
      obtain ⟨g, hg0, hg1⟩ :=
        exists_zero_on_closed_one_at_of_completelyRegular (hB_closed u) hx₀_not
      refine ⟨g, mem_uniformBall_zero.mpr fun x hx ↦ by
        rw [hg0 x hx, abs_zero]; exact hε_pos u, fun hg_out ↦ ?_⟩
      have h1 : |g x₀| < 1 / 2 := mem_uniformBall_zero.mp hg_out x₀ hx₀
      rw [hg1, abs_one] at h1; linarith

/-- Character of the uniform bornology topology `\tau_{\mathcal{B}}` on a metric space `X` with a
closed bornology `b`: `\chi(C(X), \tau_{\mathcal{B}}) = w_X(\mathcal{B})`. -/
theorem cardChar_tauB (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauB X b) = bornologyWeight X b :=
  cardChar_tauB_of_t35Space X b

/-- Character of the Whitney bornology topology `\tau_{\mathcal{B}}^w` on any Tychonoff space `X`
with a closed bornology `b`:
`\chi(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot w_X(\mathcal{B})`. -/
theorem cardChar_tauBw_of_t35Space (X : Type u) [TopologicalSpace X] [T35Space X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauBw X b) = dominationNumber X b * bornologyWeight X b := by
  have hhom : cardChar (tauBw X b) = cardPointChar (tauBw X b) 0 :=
    cardChar_eq_cardPointChar (isTopologicallyHomogeneous_tauBw X b) 0
  refine le_antisymm ?_ ?_
  · obtain ⟨B₀, hB₀, hB₀_card⟩ := exists_isBase_card_le_bornologyWeight X b
    obtain ⟨F, hF_card, hF⟩ := exists_pos_dominating_card_le X b
    rw [hhom]
    refine cardPointChar_le_mul_of_prod_nhds (fun p : ↥B₀ × ↥F ↦ whitneyBall p.1.1 p.2.1.inv 0)
      (aleph0_le_dominationNumber X b) (aleph0_le_bornologyWeight X b) hF_card hB₀_card
      (fun p ↦ whitneyBall_mem_nhds_tauBw X b
        (@Bornology.IsBase.isBounded X b B₀ hB₀ p.1.1 p.1.2) p.2.1.inv 0)
      fun U hU ↦ ?_
    obtain ⟨B₁, ψ, hB₁, hψU⟩ := (mem_nhds_tauBw_zero_iff X b U).mp hU
    obtain ⟨B, hBB₀, hB₁B⟩ := (@Bornology.IsBase.exists_subset X b B₀ hB₀) hB₁
    obtain ⟨φ, hφF, hφ⟩ :=
      hF ψ.inv.toContinuousMap B (@Bornology.IsBase.isBounded X b B₀ hB₀ B hBB₀)
    refine ⟨(⟨B, hBB₀⟩, ⟨φ, hφF⟩), fun g hg ↦ hψU (mem_whitneyBall_zero.mpr fun x hx ↦ ?_)⟩
    have hlt : |g x| < (φ x)⁻¹ := by
      have h := mem_whitneyBall_zero.mp hg x (hB₁B hx)
      rwa [PosContinuousMap.inv_apply] at h
    have hle_inv : (ψ x)⁻¹ ≤ φ x := by
      have h := hφ x (hB₁B hx)
      rwa [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.inv_apply] at h
    exact hlt.trans_le ((inv_anti₀ (inv_pos.mpr (ψ.apply_pos x)) hle_inv).trans_eq (inv_inv _))
  · obtain ⟨ℬ, hsub, hcard, hbase⟩ := exists_openNhds_base_card_le_cardPointChar (tauBw X b) 0
    rw [← hhom] at hcard
    choose B_u φ_u hB_closed hB_bdd hball_sub using fun u : ℬ ↦
      (mem_nhds_tauBw_zero_iff_closed X b u.1).mp
        (@IsOpen.mem_nhds C(X, ℝ) (tauBw X b) 0 u.1 (hsub u.1 u.2).1 (hsub u.1 u.2).2)
    have hw_le : bornologyWeight X b ≤ cardChar (tauBw X b) :=
      bornologyWeight_le_of_local_sep hcard hbase hB_bdd hball_sub fun B' hB' ↦ by
        let c_half : PosContinuousMap X := PosContinuousMap.const X (1 / 2) (by norm_num)
        refine ⟨whitneyBall B' c_half 0, whitneyBall_mem_nhds_tauBw X b hB' c_half 0,
          fun u x₀ hx₀ hx₀_not ↦ ?_⟩
        obtain ⟨g, hg0, hg1⟩ :=
          exists_zero_on_closed_one_at_of_completelyRegular (hB_closed u) hx₀_not
        refine ⟨g, mem_whitneyBall_zero.mpr fun x hx ↦ by
          rw [hg0 x hx, abs_zero]; exact (φ_u u).apply_pos x, fun hg_out ↦ ?_⟩
        have h1 : |g x₀| < c_half x₀ := mem_whitneyBall_zero.mp hg_out x₀ hx₀
        rw [PosContinuousMap.const_apply, hg1, abs_one] at h1; linarith
    have hdom : IsDominating b (Set.range fun u : ℬ ↦ (φ_u u).inv.toContinuousMap) := by
      rw [isDominating_iff]
      intro g B' hB'
      let ψ : PosContinuousMap X := PosContinuousMap.oneAddAbs g
      obtain ⟨U, hUℬ, hUW⟩ := exists_nhds_sub_of_openNhds_base hbase
        (whitneyBall_mem_nhds_tauBw X b hB' ψ.inv 0)
      let u : ℬ := ⟨U, hUℬ⟩
      refine ⟨(φ_u u).inv.toContinuousMap, ⟨u, rfl⟩, fun x₀ hx₀ ↦ ?_⟩
      have hφ_le : φ_u u x₀ ≤ (ψ x₀)⁻¹ := by
        by_contra! hgt
        have hprod_gt : 1 < φ_u u x₀ * ψ x₀ := by
          have hm := mul_lt_mul_of_pos_right hgt (ψ.apply_pos x₀)
          rwa [inv_mul_cancel₀ (ψ.apply_ne_zero x₀)] at hm
        let t : ℝ := 1 / (φ_u u x₀ * ψ x₀)
        have ht_pos : 0 < t := one_div_pos.mpr (zero_lt_one.trans hprod_gt)
        have ht_lt : t < 1 := div_lt_one (zero_lt_one.trans hprod_gt) |>.mpr hprod_gt
        let h : C(X, ℝ) := ContinuousMap.const X t * (φ_u u).toContinuousMap
        have hh_in : h ∈ whitneyBall (B_u u) (φ_u u) 0 :=
          mem_whitneyBall_zero.mpr fun x _ ↦ by
            simp only [h, ContinuousMap.mul_apply, ContinuousMap.const_apply,
              PosContinuousMap.toContinuousMap_apply]
            rw [abs_of_pos (mul_pos ht_pos ((φ_u u).apply_pos x))]
            exact mul_lt_of_lt_one_left ((φ_u u).apply_pos x) ht_lt
        have hh_out : |h x₀| < (ψ x₀)⁻¹ := by
          have ho := mem_whitneyBall_zero.mp (hUW (hball_sub u hh_in)) x₀ hx₀
          rwa [PosContinuousMap.inv_apply] at ho
        have hh_eq : h x₀ = (ψ x₀)⁻¹ := by
          simp only [h, ContinuousMap.mul_apply, ContinuousMap.const_apply,
            PosContinuousMap.toContinuousMap_apply, t]
          have hne : φ_u u x₀ ≠ 0 := (φ_u u).apply_ne_zero x₀
          field_simp
        rw [hh_eq, abs_of_pos (inv_pos.mpr (ψ.apply_pos x₀))] at hh_out
        exact lt_irrefl _ hh_out
      rw [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.inv_apply]
      exact (PosContinuousMap.le_oneAddAbs g x₀).trans
        (((inv_inv (ψ x₀)).symm).trans_le (inv_anti₀ ((φ_u u).apply_pos x₀) hφ_le))
    have hdn_le : dominationNumber X b ≤ cardChar (tauBw X b) :=
      (dominationNumber_le_of_isDominating hdom).trans
        (max_le (aleph0_le_cardChar _) (Cardinal.mk_range_le.trans hcard))
    rw [Cardinal.mul_eq_max (aleph0_le_dominationNumber X b) (aleph0_le_bornologyWeight X b)]
    exact max_le hdn_le hw_le

/-- Character of the Whitney bornology topology `\tau_{\mathcal{B}}^w` on a metric space `X` with
a closed bornology `b`:
`\chi(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot w_X(\mathcal{B})`. -/
theorem cardChar_tauBw (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauBw X b) = dominationNumber X b * bornologyWeight X b :=
  cardChar_tauBw_of_t35Space X b

/-- Character of the global Whitney topology `\tau^w` on any Tychonoff space `X`:
`\chi(C(X), \tau^w) = dn(X)`. -/
theorem cardChar_tauW_of_t35Space (X : Type u) [TopologicalSpace X] [T35Space X] :
    cardChar (tauW X) = globalDominationNumber X := by
  have hb : @BoundedSpace X ⊤ := @Bornology.boundedSpace_top X
  have _ : @Bornology.IsClosedBornology X _ ⊤ := @BoundedSpace.instIsClosedBornology X _ ⊤ hb
  rw [tauW_eq_tauBw_top X, cardChar_tauBw_of_t35Space X ⊤, bornologyWeight_top X,
    ← globalDominationNumber_def X,
    Cardinal.mul_eq_max (aleph0_le_globalDominationNumber X) le_rfl,
    max_eq_left (aleph0_le_globalDominationNumber X)]

/-- Character of the global Whitney topology `\tau^w` on a metric space `X`:
`\chi(C(X), \tau^w) = dn(X)`. -/
theorem cardChar_tauW (X : Type u) [MetricSpace X] :
    cardChar (tauW X) = globalDominationNumber X :=
  cardChar_tauW_of_t35Space X

/-- Sandwich bounds for the character of `\tau_{\mathcal{B}}^{sw}`:
`dn_{\mathcal{B}}(X) \cdot w_X(\mathcal{B}) \le \chi(C(X), \tau_{\mathcal{B}}^{sw}) \le
dn(X) \cdot w_X(\mathcal{B})`. -/
theorem domination_mul_weight_le_cardChar_tauBsw_le (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    dominationNumber X b * bornologyWeight X b ≤ cardChar (tauBsw X b) ∧
      cardChar (tauBsw X b) ≤ globalDominationNumber X * bornologyWeight X b := by
  rw [cardChar_tauBsw X b]
  exact ⟨mul_le_mul' (dominationNumber_le_strongDominationNumber X b) le_rfl,
    mul_le_mul' (strongDominationNumber_le_globalDominationNumber X b) le_rfl⟩

end CharacterFormulas

/-! ### Relatively Compact Counterexample on `ℝ` and First Countability -/

section CounterexampleAndFirstCountability

/-- On `ℝ` endowed with the bornology `Bornology.relativelyCompact ℝ` of relatively compact
subsets, `w_{\mathbb{R}}(\mathcal{K}) = dn_{\mathcal{K}}(\mathbb{R}) =
\chi(C(\mathbb{R}), \tau_{\mathcal{K}}^{sw}) = ℵ₀`, whereas `ℵ₀ < dn(\mathbb{R})` and
`\chi(C(\mathbb{R}), \tau_{\mathcal{K}}^{sw}) ≠ dn(\mathbb{R}) \cdot
w_{\mathbb{R}}(\mathcal{K})`. -/
theorem counterexample_caserta_real_relativelyCompact :
    bornologyWeight ℝ (Bornology.relativelyCompact ℝ) = Cardinal.aleph0 ∧
      dominationNumber ℝ (Bornology.relativelyCompact ℝ) = Cardinal.aleph0 ∧
      cardChar (tauBsw ℝ (Bornology.relativelyCompact ℝ)) = Cardinal.aleph0 ∧
      Cardinal.aleph0 < globalDominationNumber ℝ ∧
      cardChar (tauBsw ℝ (Bornology.relativelyCompact ℝ)) ≠
        globalDominationNumber ℝ * bornologyWeight ℝ (Bornology.relativelyCompact ℝ) := by
  let bK : Bornology ℝ := Bornology.relativelyCompact ℝ
  let B₀ : Set (Set ℝ) := Set.range fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hB₀_cpt : ∀ K ∈ B₀, IsCompact K := by
    rintro _ ⟨n, rfl⟩; exact isCompact_Icc
  have hB₀_base : @Bornology.IsBase ℝ bK B₀ := by
    refine (@Bornology.isBase_iff ℝ bK).mpr ⟨fun K hK ↦ ?_, fun s hs ↦ ?_⟩
    · rw [Bornology.relativelyCompact.isBounded_iff, (hB₀_cpt K hK).isClosed.closure_eq]
      exact hB₀_cpt K hK
    · have hcpt : IsCompact (closure s) := Bornology.relativelyCompact.isBounded_iff.mp hs
      obtain ⟨r, hr⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ)
      obtain ⟨n, hn⟩ := exists_nat_ge r
      refine ⟨Set.Icc (-(n : ℝ)) (n : ℝ), ⟨n, rfl⟩, subset_closure.trans (hr.trans ?_)⟩
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
      exact Set.Icc_subset_Icc (neg_le_neg hn) hn
  have hw : bornologyWeight ℝ bK = Cardinal.aleph0 :=
    bornologyWeight_eq_aleph0_iff.mpr ⟨B₀, Set.countable_range _, hB₀_base⟩
  have hcpt_base : HasCompactBase ℝ bK := hasCompactBase_iff.mpr ⟨B₀, hB₀_base, hB₀_cpt⟩
  have hdn : dominationNumber ℝ bK = Cardinal.aleph0 :=
    (dominationNumber_eq_aleph0_iff_hasCompactBase ℝ bK).mpr hcpt_base
  have hsdn : strongDominationNumber ℝ bK = Cardinal.aleph0 :=
    (strongDominationNumber_eq_aleph0_iff_hasCompactBase ℝ bK).mpr hcpt_base
  have hchar : cardChar (tauBsw ℝ bK) = Cardinal.aleph0 := by
    rw [cardChar_tauBsw ℝ bK, hsdn, hw, Cardinal.aleph0_mul_aleph0]
  have hglob_ne : globalDominationNumber ℝ ≠ Cardinal.aleph0 := fun heq ↦
    Real.not_isPseudocompact ((globalDominationNumber_eq_aleph0_iff_isPseudocompact ℝ).mp heq)
  have hglob_gt : Cardinal.aleph0 < globalDominationNumber ℝ :=
    lt_of_le_of_ne (aleph0_le_globalDominationNumber ℝ) hglob_ne.symm
  have hmul : globalDominationNumber ℝ * bornologyWeight ℝ bK = globalDominationNumber ℝ := by
    rw [hw, Cardinal.mul_eq_max (aleph0_le_globalDominationNumber ℝ) le_rfl,
      max_eq_left (aleph0_le_globalDominationNumber ℝ)]
  refine ⟨hw, hdn, hchar, hglob_gt, ?_⟩
  rw [hchar, hmul]
  exact hglob_gt.ne

/-- For a metric space `X` and a closed bornology `b`, first countability of
`\tau_{\mathcal{B}}^{sw}` (`\chi = ℵ₀`), first countability of `\tau_{\mathcal{B}}^w`
(`\chi = ℵ₀`), and existence of a countable compact base for `b` are equivalent. -/
theorem cardChar_eq_aleph0_tfae (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    List.TFAE
      [cardChar (tauBsw X b) = Cardinal.aleph0,
       cardChar (tauBw X b) = Cardinal.aleph0,
       HasCountableCompactBase X b] := by
  tfae_have 1 ↔ 3 := by
    rw [cardChar_tauBsw X b,
      mul_eq_aleph0_iff_of_aleph0_le (aleph0_le_strongDominationNumber X b)
        (aleph0_le_bornologyWeight X b),
      strongDominationNumber_eq_aleph0_iff_hasCompactBase X b,
      bornologyWeight_eq_aleph0_iff, hasCompactBase_iff, hasCountableCompactBase_iff]
    refine ⟨fun ⟨⟨K₀, hK₀_base, hK₀_cpt⟩, ⟨C₀, hC₀_cnt, hC₀_base⟩⟩ ↦ ?_,
      fun ⟨B₀, hcnt, hbase, hcpt⟩ ↦ ⟨⟨B₀, hbase, hcpt⟩, ⟨B₀, hcnt, hbase⟩⟩⟩
    have hex : ∀ c : C₀, ∃ K ∈ K₀, c.1 ⊆ K := fun c ↦
      (@Bornology.IsBase.exists_subset X b K₀ hK₀_base)
        (@Bornology.IsBase.isBounded X b C₀ hC₀_base c.1 c.2)
    choose K_of hK_mem hK_sub using hex
    have _ : Countable C₀ := hC₀_cnt.to_subtype
    have hbdd_K : ∀ K ∈ Set.range K_of, @Bornology.IsBounded X b K := by
      rintro _ ⟨c, rfl⟩
      exact @Bornology.IsBase.isBounded X b K₀ hK₀_base _ (hK_mem c)
    have hcpt_K : ∀ K ∈ Set.range K_of, IsCompact K := by
      rintro _ ⟨c, rfl⟩
      exact hK₀_cpt _ (hK_mem c)
    refine ⟨Set.range K_of, Set.countable_range K_of,
      (@Bornology.isBase_iff X b).mpr ⟨hbdd_K, fun s hs ↦ ?_⟩, hcpt_K⟩
    obtain ⟨C, hCC₀, hsC⟩ := (@Bornology.IsBase.exists_subset X b C₀ hC₀_base) hs
    exact ⟨K_of ⟨C, hCC₀⟩, ⟨⟨C, hCC₀⟩, rfl⟩, hsC.trans (hK_sub ⟨C, hCC₀⟩)⟩
  tfae_have 2 ↔ 1 := by
    rw [cardChar_tauBw X b, cardChar_tauBsw X b,
      mul_eq_aleph0_iff_of_aleph0_le (aleph0_le_dominationNumber X b)
        (aleph0_le_bornologyWeight X b),
      mul_eq_aleph0_iff_of_aleph0_le (aleph0_le_strongDominationNumber X b)
        (aleph0_le_bornologyWeight X b),
      dominationNumber_eq_aleph0_iff_hasCompactBase X b,
      strongDominationNumber_eq_aleph0_iff_hasCompactBase X b]
  tfae_finish

/-- `\chi(C(X), \tau_{\mathcal{B}}^{sw}) = ℵ₀` if and only if `b` admits a countable compact
base. -/
theorem cardChar_tauBsw_eq_aleph0_iff_hasCountableCompactBase (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauBsw X b) = Cardinal.aleph0 ↔ HasCountableCompactBase X b :=
  (cardChar_eq_aleph0_tfae X b).out 1 3

/-- `\chi(C(X), \tau_{\mathcal{B}}^w) = ℵ₀` if and only if `b` admits a countable compact base. -/
theorem cardChar_tauBw_eq_aleph0_iff_hasCountableCompactBase (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    cardChar (tauBw X b) = Cardinal.aleph0 ↔ HasCountableCompactBase X b :=
  (cardChar_eq_aleph0_tfae X b).out 2 3

end CounterexampleAndFirstCountability

end Papers.arxiv_2202_02023
