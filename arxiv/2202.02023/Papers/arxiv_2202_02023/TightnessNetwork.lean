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

public import PaperLib.Topology.Separation.NiemytzkyPlane
public import PaperLib.Topology.Separation.ZEmbedded
public import Papers.arxiv_2202_02023.Invariants

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Tightness and Network Weight of Strong Whitney and Whitney Convergence Topologies

This module formalizes Section 4.1 of `arXiv:2202.02023v1`
(`Cardinal_Functions_bornologies_SWC.tex`, L396–527), together with the cited tightness and
network-weight formulas for uniform and strong uniform convergence on bornologies (Holá–Novotný,
*Ann. Mat. Pura Appl.* 193 (2014), 1319–1327, Theorems 3.5, 3.6, and 3.8) and the counterexample
on the Niemytzky plane witnessing the normality requirement in Remark
(L593), all under standard Lean axioms:

- Equality of strong and weak $\mathcal{B}$-Lindelöf degrees
  $L^s(X, \mathcal{B}) = L(X, \mathcal{B})$ when $\mathcal{B}$ is shielded from closed sets, and
  the converse counterexample on $\mathbb{R}$ with base $\{[a, b] \cup \mathbb{N} : a < b \in
  \mathbb{Z}\}$.
- Lower and upper bounds and exact product identities for the tightness of
  $(C(X), \tau_{\mathcal{B}}^{sw})$, $(C(X), \tau_{\mathcal{B}}^w)$,
  $(C(X), \tau_{\mathcal{B}}^s)$, and $(C(X), \tau_{\mathcal{B}})$.
- Lower and upper bounds and exact product identities for the network weight of
  $(C(X), \tau_{\mathcal{B}}^{sw})$, $(C(X), \tau_{\mathcal{B}}^w)$,
  $(C(X), \tau_{\mathcal{B}}^s)$, and $(C(X), \tau_{\mathcal{B}})$.
- Genuine counterexample on $(X, \mathcal{B}) = (\mathrm{NiemytzkyPlane}, \top)$ showing that
  $nw(X, \mathcal{B}) \le nw(C(X), \tau_{\mathcal{B}}^w)$ and
  $nw(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_{\mathcal{B}}^w) \cdot
  nw(X, \mathcal{B})$ can fail on a non-normal Tychonoff space, whereas both hold on every normal
  space with a closed bornology.

## Main declarations

- `Papers.arxiv_2202_02023.strongBornologyLindelof_eq_bornologyLindelof_of_isShieldedFromClosed`
- `Papers.arxiv_2202_02023.intIntervalUnionNatBase`,
  `Papers.arxiv_2202_02023.isBase_intIntervalUnionNatBase`,
  `Papers.arxiv_2202_02023.countable_intIntervalUnionNatBase`,
  `Papers.arxiv_2202_02023.example_lindelof_eq_aleph0_not_shielded`
- `Papers.arxiv_2202_02023.dominationNumber_le_cardTightness_tauBw`,
  `Papers.arxiv_2202_02023.strongDominationNumber_le_cardTightness_tauBsw`,
  `Papers.arxiv_2202_02023.bornologyLindelof_le_cardTightness_tauBw_of_normalSpace`,
  `Papers.arxiv_2202_02023.bornologyLindelof_le_cardTightness_tauBw`,
  `Papers.arxiv_2202_02023.strongBornologyLindelof_le_cardTightness_tauBsw`,
  `Papers.arxiv_2202_02023.bornologyLindelof_le_cardTightness_tauB`,
  `Papers.arxiv_2202_02023.strongBornologyLindelof_le_cardTightness_tauBs`
- `Papers.arxiv_2202_02023.cardTightness_tauBsw_le_mul`,
  `Papers.arxiv_2202_02023.cardTightness_tauBw_le_mul_of_topologicalSpace`,
  `Papers.arxiv_2202_02023.cardTightness_tauBw_le_mul`,
  `Papers.arxiv_2202_02023.cardTightness_tauBsw`,
  `Papers.arxiv_2202_02023.cardTightness_tauBw_of_normalSpace`,
  `Papers.arxiv_2202_02023.cardTightness_tauBw`,
  `Papers.arxiv_2202_02023.cardTightness_tauBs`,
  `Papers.arxiv_2202_02023.cardTightness_tauB`
- `Papers.arxiv_2202_02023.bornologyNetworkWeight_le_cardNetworkWeight_tauB_of_normalSpace`,
  `Papers.arxiv_2202_02023.bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace`,
  `Papers.arxiv_2202_02023.bornologyNetworkWeight_le_cardNetworkWeight_tauBw`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw_le_tauBsw`,
  `Papers.arxiv_2202_02023.bornologyNetworkWeight_le_cardNetworkWeight_tauBs`,
  `Papers.arxiv_2202_02023.strongDominationNumber_le_cardNetworkWeight_tauBsw`,
  `Papers.arxiv_2202_02023.dominationNumber_le_cardNetworkWeight_tauBw`
- `Papers.arxiv_2202_02023.cardNetworkWeight_tauBsw_le_mul`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw_le_mul_of_isClosedBornology`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw_le_mul`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBsw`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw_of_normalSpace`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauBs`,
  `Papers.arxiv_2202_02023.cardNetworkWeight_tauB`
- `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw_niemytzkyPlane_le_continuum`,
  `Papers.arxiv_2202_02023.two_pow_continuum_le_bornologyNetworkWeight_niemytzkyPlane`,
  `Papers.arxiv_2202_02023.not_bornologyNetworkWeight_le_cardNetworkWeight_tauBw_niemytzkyPlane`
- `Papers.arxiv_2202_02023.cardNetworkWeight_tauBw_ne_mul_niemytzkyPlane`

## Source correspondence

- Source paper: `arXiv:2202.02023v1` (`Cardinal_Functions_bornologies_SWC.tex`).
-  (L415–420):
  `strongBornologyLindelof_eq_bornologyLindelof_of_isShieldedFromClosed`.
- Example L424–425: `intIntervalUnionNatBase`, `isBase_intIntervalUnionNatBase`,
  `countable_intIntervalUnionNatBase`, `example_lindelof_eq_aleph0_not_shielded`.
-  (L436–447):
  `dominationNumber_le_cardTightness_tauBw`, `strongDominationNumber_le_cardTightness_tauBsw`,
  `bornologyLindelof_le_cardTightness_tauBw_of_normalSpace`,
  `bornologyLindelof_le_cardTightness_tauBw`,
  `strongBornologyLindelof_le_cardTightness_tauBsw`,
  `bornologyLindelof_le_cardTightness_tauB`, `strongBornologyLindelof_le_cardTightness_tauBs`.
-  (L449–458):
  `cardTightness_tauBsw_le_mul`, `cardTightness_tauBw_le_mul_of_topologicalSpace`,
  `cardTightness_tauBw_le_mul`.
-  (L471–476) and Holá–Novotný Theorem 3.5 (L617):
  `cardTightness_tauBsw`, `cardTightness_tauBw_of_normalSpace`, `cardTightness_tauBw`,
  `cardTightness_tauBs`, `cardTightness_tauB`.
-  (L486–495) and Holá–Novotný Theorem 3.6 (L492):
  `bornologyNetworkWeight_le_cardNetworkWeight_tauB_of_normalSpace`,
  `bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace`,
  `bornologyNetworkWeight_le_cardNetworkWeight_tauBw`,
  `cardNetworkWeight_tauBw_le_tauBsw`, `bornologyNetworkWeight_le_cardNetworkWeight_tauBs`,
  `strongDominationNumber_le_cardNetworkWeight_tauBsw`,
  `dominationNumber_le_cardNetworkWeight_tauBw`.
-  (L497–506):
  `cardNetworkWeight_tauBsw_le_mul`, `cardNetworkWeight_tauBw_le_mul_of_isClosedBornology`,
  `cardNetworkWeight_tauBw_le_mul`.
-  (L520–525) and Holá–Novotný Theorem 3.8 (L673):
  `cardNetworkWeight_tauBsw`, `cardNetworkWeight_tauBw_of_normalSpace`, `cardNetworkWeight_tauBw`,
  `cardNetworkWeight_tauBs`, `cardNetworkWeight_tauB`.

## Formalization Notes

- Remark  (`Cardinal_Functions_bornologies_SWC.tex`, L593,
  `arXiv:2202.02023v1`) states that all results proved in the paper for
  $(C(X), \tau_{\mathcal{B}}^w)$ remain true when the metric space $(X, d)$ is replaced by an
  arbitrary Tychonoff space $X$. However, both the tightness lower bound
  $L(X, \mathcal{B}) \le t(C(X), \tau_{\mathcal{B}}^w)$ in
  (ii) (and equality in
  (ii)) and the network-weight lower bound
  $nw(X, \mathcal{B}) \le nw(C(X), \tau_{\mathcal{B}}^w)$ in
  (i) (and equality in
  (ii)) rely on separating a closed bounded set
  $\overline{B}$ from the closed complement $X \setminus U$ by a continuous function, which
  requires normality rather than Tychonoff separation. On the Niemytzky plane
  $X = \mathrm{NiemytzkyPlane}$ (`T35Space`, `SeparableSpace`) with the top bornology
  $\mathcal{B} = \top$, one has $nw(C(X), \tau_{\top}^w) \le |C(X, \mathbb{R})| \le \mathfrak{c}$
  while $nw(X, \top) \ge 2^{\mathfrak{c}} > \mathfrak{c}$ because the boundary axis is a closed
  discrete subset of cardinality $\mathfrak{c}$
  (`not_bornologyNetworkWeight_le_cardNetworkWeight_tauBw_niemytzkyPlane` and
  `cardNetworkWeight_tauBw_ne_mul_niemytzkyPlane`). Adding `[NormalSpace X]` restores both the
  tightness results (`bornologyLindelof_le_cardTightness_tauBw_of_normalSpace`,
  `cardTightness_tauBw_of_normalSpace`) and the network-weight results
  (`bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace`,
  `cardNetworkWeight_tauBw_of_normalSpace`), while the corresponding upper bounds hold on any
  topological space (with a closed bornology for network weight).
-/

public section
noncomputable section

open Filter Set Topology
open scoped Cardinal

universe u

namespace Papers.arxiv_2202_02023

/-! ### Shielded Bornologies and $\mathcal{B}$-Lindelöf Degrees -/

section ShieldedLindelof
open Bornology

/-- If a bornology `b` on a metric space `X` is shielded from closed sets, then the strong and
weak `b`-Lindelöf degrees coincide: `L^s(X, \mathcal{B}) = L(X, \mathcal{B})`. -/
theorem strongBornologyLindelof_eq_bornologyLindelof_of_isShieldedFromClosed (X : Type u)
    [MetricSpace X] (b : Bornology X) (hb : Bornology.IsShieldedFromClosed X b) :
    strongBornologyLindelof X b = bornologyLindelof X b := by
  refine le_antisymm (strongBornologyLindelof_le_bornologyLindelof X b) ?_
  rw [bornologyLindelof_le_iff]
  refine ⟨aleph0_le_strongBornologyLindelof X b, fun G hG ↦ ?_⟩
  rw [isOpenBCover_iff] at hG
  choose U_of hU_mem hU_sub using fun S : {S : Set X // @IsBounded X b S} ↦ hG.2 S.1 S.2
  let G₁ : Set (Set X) :=
    {V | ∃ (B S : {S : Set X // @IsBounded X b S}), IsShield B.1 S.1 ∧ V = U_of S}
  have hG₁_sub : G₁ ⊆ G := by
    rintro _ ⟨_, S, _, rfl⟩
    exact hU_mem S
  have hG₁_strong : IsStrongOpenBCover b G₁ := by
    rw [isStrongOpenBCover_iff]
    refine ⟨fun V hV ↦ hG.1 V (hG₁_sub hV), fun B hB ↦ ?_⟩
    obtain ⟨S, hS_bdd, hsh⟩ := hb.exists_isShield hB
    let S' : {S : Set X // @IsBounded X b S} := ⟨S, hS_bdd⟩
    obtain ⟨δ, hδ, hthick⟩ :=
      hsh.exists_thickening_subset (hG.1 (U_of S') (hU_mem S')) (hU_sub S')
    exact ⟨U_of S', ⟨⟨B, hB⟩, S', hsh, rfl⟩, δ, hδ, hthick⟩
  obtain ⟨G₀, hG₀_sub, hG₀_card, hG₀_strong⟩ := exists_subcover_of_isStrongOpenBCover hG₁_strong
  exact ⟨G₀, hG₀_sub.trans hG₁_sub, hG₀_card, hG₀_strong.isOpenBCover⟩

/-- The countable family `{[a, b] ∪ ℕ : a, b ∈ ℤ, a < b}` of subsets of `ℝ`. -/
def intIntervalUnionNatBase : Set (Set ℝ) :=
  {s | ∃ a b : ℤ, a < b ∧ s = Set.Icc (a : ℝ) (b : ℝ) ∪ Set.range ((↑) : ℕ → ℝ)}

theorem intIntervalUnionNatBase_def :
    intIntervalUnionNatBase =
      {s | ∃ a b : ℤ, a < b ∧ s = Set.Icc (a : ℝ) (b : ℝ) ∪ Set.range ((↑) : ℕ → ℝ)} := by rfl

@[simp] theorem mem_intIntervalUnionNatBase_iff {s : Set ℝ} :
    s ∈ intIntervalUnionNatBase ↔
      ∃ a b : ℤ, a < b ∧ s = Set.Icc (a : ℝ) (b : ℝ) ∪ Set.range ((↑) : ℕ → ℝ) := by rfl

/-- `intIntervalUnionNatBase` is a bornology base for
`Bornology.unboundedDiscretePlusCompactBornology` on `ℝ`. -/
theorem isBase_intIntervalUnionNatBase :
    @Bornology.IsBase ℝ Bornology.unboundedDiscretePlusCompactBornology
      intIntervalUnionNatBase := by
  rw [@Bornology.isBase_iff ℝ Bornology.unboundedDiscretePlusCompactBornology]
  refine ⟨?_, ?_⟩
  · rintro s ⟨a, b, -, rfl⟩
    rw [Bornology.isBounded_unboundedDiscretePlusCompactBornology_iff]
    refine ⟨max |(a : ℝ)| |(b : ℝ)|, Set.union_subset_union_left _ fun x hx ↦ ⟨?_, ?_⟩⟩
    · linarith [hx.1, neg_abs_le (a : ℝ), le_max_left |(a : ℝ)| |(b : ℝ)|]
    · linarith [hx.2, le_abs_self (b : ℝ), le_max_right |(a : ℝ)| |(b : ℝ)|]
  · intro s hs
    rw [Bornology.isBounded_unboundedDiscretePlusCompactBornology_iff] at hs
    obtain ⟨r, hr⟩ := hs
    obtain ⟨n, hn⟩ := exists_nat_ge r
    let k : ℤ := (n : ℤ) + 1
    have hk_pos : (0 : ℤ) < k := by omega
    refine ⟨Set.Icc ((-k : ℤ) : ℝ) (k : ℝ) ∪ Set.range ((↑) : ℕ → ℝ),
      ⟨-k, k, by omega, rfl⟩, hr.trans (Set.union_subset_union_left _ fun x hx ↦ ⟨?_, ?_⟩)⟩
    · push_cast [k]; linarith [hx.1, hn]
    · push_cast [k]; linarith [hx.2, hn]

/-- The bornology base `intIntervalUnionNatBase` is countable. -/
theorem countable_intIntervalUnionNatBase : intIntervalUnionNatBase.Countable := by
  refine (Set.countable_range
    (fun p : ℤ × ℤ ↦ Set.Icc (p.1 : ℝ) (p.2 : ℝ) ∪ Set.range ((↑) : ℕ → ℝ))).mono ?_
  rintro s ⟨a, b, -, rfl⟩
  exact ⟨(a, b), rfl⟩

/-- On `ℝ` equipped with `Bornology.unboundedDiscretePlusCompactBornology`, both `b`-Lindelöf
degrees equal `ℵ₀`, yet the bornology is not shielded from closed sets. -/
theorem example_lindelof_eq_aleph0_not_shielded :
    strongBornologyLindelof ℝ Bornology.unboundedDiscretePlusCompactBornology = Cardinal.aleph0 ∧
      bornologyLindelof ℝ Bornology.unboundedDiscretePlusCompactBornology = Cardinal.aleph0 ∧
      ¬ Bornology.IsShieldedFromClosed ℝ Bornology.unboundedDiscretePlusCompactBornology := by
  have hw : bornologyWeight ℝ Bornology.unboundedDiscretePlusCompactBornology = Cardinal.aleph0 :=
    bornologyWeight_eq_aleph0_iff.mpr
      ⟨intIntervalUnionNatBase, countable_intIntervalUnionNatBase, isBase_intIntervalUnionNatBase⟩
  exact ⟨strongBornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0 hw,
    bornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0 hw,
    Bornology.not_isShieldedFromClosed_unboundedDiscretePlusCompactBornology⟩

end ShieldedLindelof

/-! ### Tightness of Whitney and Strong Whitney Topologies -/

section Tightness
open Bornology TopologicalSpace

private lemma le_inv_of_abs_lt_oneAddAbs_inv {X : Type u} [TopologicalSpace X] {g : C(X, ℝ)}
    {φ : PosContinuousMap X} {x : X} (h : |φ x| < (PosContinuousMap.oneAddAbs g).inv x) :
    g x ≤ φ.inv.toContinuousMap x := by
  rw [PosContinuousMap.inv_apply] at h
  rw [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.inv_apply]
  have hψ_pos := (PosContinuousMap.oneAddAbs g).apply_pos x
  have hφ_lt : φ x < ((PosContinuousMap.oneAddAbs g) x)⁻¹ := (le_abs_self _).trans_lt h
  have hψ_lt : (PosContinuousMap.oneAddAbs g) x < (φ x)⁻¹ := by
    have h1 := (inv_lt_inv₀ (inv_pos.mpr hψ_pos) (φ.apply_pos x)).mpr hφ_lt
    rwa [inv_inv] at h1
  exact (PosContinuousMap.le_oneAddAbs g x).trans hψ_lt.le

private lemma inv_le_of_inv_le {X : Type u} [TopologicalSpace X] {ε φ : PosContinuousMap X}
    {x : X} (h : ε.inv.toContinuousMap x ≤ φ x) :
    (φ x)⁻¹ ≤ ε x := by
  rw [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.inv_apply] at h
  have h1 := (inv_le_inv₀ (φ.apply_pos x) (inv_pos.mpr (ε.apply_pos x))).mpr h
  rwa [inv_inv] at h1

private lemma mk_range_nat_le_aleph0 {α : Type u} (f : ℕ → α) :
    #(Set.range f) ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr (Set.countable_range f))

/-- For any bornology `b` on a topological space `X`,
`dn_{\mathcal{B}}(X) ≤ t(C(X), \tau_b^w)`. -/
theorem dominationNumber_le_cardTightness_tauBw (X : Type u) [TopologicalSpace X]
    (b : Bornology X) :
    dominationNumber X b ≤ cardTightness (tauBw X b) := by
  obtain ⟨D₀, hD₀_sub, hD₀_card, h0D₀⟩ :=
    exists_subset_closure_card_le_cardPointTightness (zero_mem_closure_posContinuousMap_tauBw X b)
  choose φ hφ using fun d : D₀ ↦ hD₀_sub d.2
  let E : Set C(X, ℝ) := Set.range fun d : D₀ ↦ (φ d).inv.toContinuousMap
  have hdom : IsDominating b E := by
    rw [isDominating_iff]
    intro g B hB
    let ψ := PosContinuousMap.oneAddAbs g
    have hnhds := whitneyBall_mem_nhds_tauBw X b hB ψ.inv 0
    obtain ⟨h, hh_ball, hh_D₀⟩ :=
      (@mem_closure_iff_nhds C(X, ℝ) (tauBw X b) 0 D₀).mp h0D₀ _ hnhds
    let d : D₀ := ⟨h, hh_D₀⟩
    refine ⟨(φ d).inv.toContinuousMap, ⟨d, rfl⟩, fun x hxB ↦ ?_⟩
    have hx := mem_whitneyBall_zero.mp hh_ball x hxB
    have hd : (φ d) x = h x := DFunLike.congr_fun (hφ d) x
    rw [← hd] at hx
    exact le_inv_of_abs_lt_oneAddAbs_inv hx
  exact (dominationNumber_le_of_isDominating hdom).trans
    (max_le (aleph0_le_cardTightness _)
      (Cardinal.mk_range_le.trans (hD₀_card.trans (cardPointTightness_le_cardTightness _ 0))))

/-- For any bornology `b` on a metric space `X`,
`dn_{\mathcal{B}}^s(X) ≤ t(C(X), \tau_b^{sw})`. -/
theorem strongDominationNumber_le_cardTightness_tauBsw (X : Type u) [MetricSpace X]
    (b : Bornology X) :
    strongDominationNumber X b ≤ cardTightness (tauBsw X b) := by
  obtain ⟨D₀, hD₀_sub, hD₀_card, h0D₀⟩ :=
    exists_subset_closure_card_le_cardPointTightness
      (zero_mem_closure_posContinuousMap_tauBsw X b)
  choose φ hφ using fun d : D₀ ↦ hD₀_sub d.2
  let E : Set C(X, ℝ) := Set.range fun d : D₀ ↦ (φ d).inv.toContinuousMap
  have hdom : IsStronglyDominating b E := by
    rw [isStronglyDominating_iff]
    intro g B hB
    let ψ := PosContinuousMap.oneAddAbs g
    have hnhds := strongWhitneyBall_mem_nhds_tauBsw X b hB ψ.inv 0
    obtain ⟨h, hh_ball, hh_D₀⟩ :=
      (@mem_closure_iff_nhds C(X, ℝ) (tauBsw X b) 0 D₀).mp h0D₀ _ hnhds
    obtain ⟨δ, hδ, hthick⟩ := mem_strongWhitneyBall_zero.mp hh_ball
    let d : D₀ := ⟨h, hh_D₀⟩
    refine ⟨δ, hδ, (φ d).inv.toContinuousMap, ⟨d, rfl⟩, fun x hx ↦ ?_⟩
    have hx' := hthick x hx
    have hd : (φ d) x = h x := DFunLike.congr_fun (hφ d) x
    rw [← hd] at hx'
    exact le_inv_of_abs_lt_oneAddAbs_inv hx'
  exact (strongDominationNumber_le_of_isStronglyDominating hdom).trans
    (max_le (aleph0_le_cardTightness _)
      (Cardinal.mk_range_le.trans (hD₀_card.trans (cardPointTightness_le_cardTightness _ 0))))

private lemma bornologyLindelof_le_cardTightness_of_sandwich {X : Type u} [TopologicalSpace X]
    [NormalSpace X] {b : Bornology X} [@Bornology.IsClosedBornology X _ b]
    {τ : TopologicalSpace C(X, ℝ)} (h_low : tauBw X b ≤ τ) (h_high : τ ≤ tauB X b) :
    bornologyLindelof X b ≤ cardTightness τ := by
  rw [bornologyLindelof_le_iff]
  refine ⟨aleph0_le_cardTightness τ, fun G hG ↦ ?_⟩
  rw [isOpenBCover_iff] at hG
  let Bdd := {B : Set X // @IsBounded X b B}
  have hcov_cl : ∀ B : Bdd, ∃ U ∈ G, closure B.1 ⊆ U := fun B ↦
    hG.2 (closure B.1) (@IsBounded.closure_of_isClosedBornology X _ b _ _ B.2)
  choose U_B hU_mem hcl_sub using hcov_cl
  have h_ury : ∀ B : Bdd, ∃ f : C(X, ℝ), EqOn f 0 (closure B.1) ∧ EqOn f 1 (U_B B)ᶜ := fun B ↦ by
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      (hG.1 (U_B B) (hU_mem B)).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hcl_sub B))
    exact ⟨f, hf0, hf1⟩
  choose f_B hf0 hf1 using h_ury
  let E : Set C(X, ℝ) := Set.range f_B
  have h0_cl : (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) τ E := by
    rw [@mem_closure_iff_nhds C(X, ℝ) τ]
    intro W hW
    obtain ⟨B, ε, hB, hsub⟩ :=
      (mem_nhds_tauBw_zero_iff X b W).mp (@nhds_mono C(X, ℝ) (tauBw X b) τ 0 h_low W hW)
    refine ⟨f_B ⟨B, hB⟩, hsub (mem_whitneyBall_zero.mpr fun x hx ↦ ?_), ⟨⟨B, hB⟩, rfl⟩⟩
    have hx0 : f_B ⟨B, hB⟩ x = 0 := hf0 ⟨B, hB⟩ (subset_closure hx)
    rw [hx0, abs_zero]
    exact ε.apply_pos x
  obtain ⟨E₀, hE₀_sub, hE₀_card, h0_E₀⟩ := exists_subset_closure_card_le_cardPointTightness h0_cl
  choose idx hidx using fun e : E₀ ↦ hE₀_sub e.2
  let G₀ : Set (Set X) := Set.range fun e : E₀ ↦ U_B (idx e)
  have hG₀_sub : G₀ ⊆ G := by rintro _ ⟨e, rfl⟩; exact hU_mem (idx e)
  refine ⟨G₀, hG₀_sub,
    Cardinal.mk_range_le.trans (hE₀_card.trans (cardPointTightness_le_cardTightness τ 0)),
    isOpenBCover_iff.mpr ⟨fun V hV ↦ hG.1 V (hG₀_sub hV), fun B' hB' ↦ ?_⟩⟩
  have hball_nhds : uniformBall B' (1 / 2) 0 ∈ @nhds C(X, ℝ) τ 0 :=
    @nhds_mono C(X, ℝ) τ (tauB X b) 0 h_high _
      (uniformBall_mem_nhds_tauB X b hB' (by positivity) 0)
  obtain ⟨h, hh_ball, hh_E₀⟩ :=
    (@mem_closure_iff_nhds C(X, ℝ) τ 0 E₀).mp h0_E₀ _ hball_nhds
  let e : E₀ := ⟨h, hh_E₀⟩
  refine ⟨U_B (idx e), ⟨e, rfl⟩, fun x hxB' ↦ ?_⟩
  by_contra hxU
  have hx1 : f_B (idx e) x = 1 := hf1 (idx e) hxU
  have hx_lt : |f_B (idx e) x| < 1 / 2 := by
    have heq : f_B (idx e) x = h x := DFunLike.congr_fun (hidx e) x
    rw [heq]; exact mem_uniformBall_zero.mp hh_ball x hxB'
  rw [hx1, abs_one] at hx_lt
  linarith

/-- For any closed bornology `b` on a normal space `X`,
`L(X, \mathcal{B}) ≤ t(C(X), \tau_b^w)`. -/
theorem bornologyLindelof_le_cardTightness_tauBw_of_normalSpace (X : Type u) [TopologicalSpace X]
    [NormalSpace X] (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    bornologyLindelof X b ≤ cardTightness (tauBw X b) :=
  bornologyLindelof_le_cardTightness_of_sandwich le_rfl (tauBw_le_tauB X b)

/-- For any closed bornology `b` on a metric space `X`,
`L(X, \mathcal{B}) ≤ t(C(X), \tau_b^w)`. -/
theorem bornologyLindelof_le_cardTightness_tauBw (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    bornologyLindelof X b ≤ cardTightness (tauBw X b) :=
  bornologyLindelof_le_cardTightness_tauBw_of_normalSpace X b

/-- For any closed bornology `b` on a metric space `X`,
`L(X, \mathcal{B}) ≤ t(C(X), \tau_b)`. -/
theorem bornologyLindelof_le_cardTightness_tauB (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    bornologyLindelof X b ≤ cardTightness (tauB X b) :=
  bornologyLindelof_le_cardTightness_of_sandwich (tauBw_le_tauB X b) le_rfl

private lemma strongBornologyLindelof_le_cardTightness_of_sandwich {X : Type u} [MetricSpace X]
    {b : Bornology X} {τ : TopologicalSpace C(X, ℝ)} (h_low : tauBsw X b ≤ τ)
    (h_high : τ ≤ tauBs X b) :
    strongBornologyLindelof X b ≤ cardTightness τ := by
  rw [strongBornologyLindelof_le_iff]
  refine ⟨aleph0_le_cardTightness τ, fun G hG ↦ ?_⟩
  rw [isStrongOpenBCover_iff] at hG
  let Bdd := {B : Set X // @IsBounded X b B}
  choose U_B hU_mem δ_B hδ_pos hthick_sub using fun B : Bdd ↦ hG.2 B.1 B.2
  have h_ury : ∀ B : Bdd, ∃ f : C(X, ℝ),
      EqOn f 0 (closure (Metric.thickening (δ_B B / 2) B.1)) ∧ EqOn f 1 (U_B B)ᶜ := fun B ↦ by
    have hsub : closure (Metric.thickening (δ_B B / 2) B.1) ⊆ U_B B :=
      (closure_thickening_half_subset B.1 (hδ_pos B)).trans (hthick_sub B)
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      (hG.1 (U_B B) (hU_mem B)).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hsub)
    exact ⟨f, hf0, hf1⟩
  choose f_B hf0 hf1 using h_ury
  let E : Set C(X, ℝ) := Set.range f_B
  have h0_cl : (0 : C(X, ℝ)) ∈ @closure C(X, ℝ) τ E := by
    rw [@mem_closure_iff_nhds C(X, ℝ) τ]
    intro W hW
    obtain ⟨B, ε, hB, hsub⟩ :=
      (mem_nhds_tauBsw_zero_iff X b W).mp (@nhds_mono C(X, ℝ) (tauBsw X b) τ 0 h_low W hW)
    refine ⟨f_B ⟨B, hB⟩, hsub (mem_strongWhitneyBall_zero.mpr
      ⟨δ_B ⟨B, hB⟩ / 2, half_pos (hδ_pos ⟨B, hB⟩), fun x hx ↦ ?_⟩), ⟨⟨B, hB⟩, rfl⟩⟩
    have hx0 : f_B ⟨B, hB⟩ x = 0 := hf0 ⟨B, hB⟩ (subset_closure hx)
    rw [hx0, abs_zero]
    exact ε.apply_pos x
  obtain ⟨E₀, hE₀_sub, hE₀_card, h0_E₀⟩ := exists_subset_closure_card_le_cardPointTightness h0_cl
  choose idx hidx using fun e : E₀ ↦ hE₀_sub e.2
  let G₀ : Set (Set X) := Set.range fun e : E₀ ↦ U_B (idx e)
  have hG₀_sub : G₀ ⊆ G := by rintro _ ⟨e, rfl⟩; exact hU_mem (idx e)
  refine ⟨G₀, hG₀_sub,
    Cardinal.mk_range_le.trans (hE₀_card.trans (cardPointTightness_le_cardTightness τ 0)),
    isStrongOpenBCover_iff.mpr ⟨fun V hV ↦ hG.1 V (hG₀_sub hV), fun B' hB' ↦ ?_⟩⟩
  have hball_nhds : strongUniformBall B' (1 / 2) 0 ∈ @nhds C(X, ℝ) τ 0 :=
    @nhds_mono C(X, ℝ) τ (tauBs X b) 0 h_high _
      (strongUniformBall_mem_nhds_tauBs X b hB' (by positivity) 0)
  obtain ⟨h, hh_ball, hh_E₀⟩ :=
    (@mem_closure_iff_nhds C(X, ℝ) τ 0 E₀).mp h0_E₀ _ hball_nhds
  obtain ⟨δ, hδ, hthick⟩ := mem_strongUniformBall_zero.mp hh_ball
  let e : E₀ := ⟨h, hh_E₀⟩
  refine ⟨U_B (idx e), ⟨e, rfl⟩, δ, hδ, fun x hx ↦ ?_⟩
  by_contra hxU
  have hx1 : f_B (idx e) x = 1 := hf1 (idx e) hxU
  have hx_lt : |f_B (idx e) x| < 1 / 2 := by
    have heq : f_B (idx e) x = h x := DFunLike.congr_fun (hidx e) x
    rw [heq]; exact hthick x hx
  rw [hx1, abs_one] at hx_lt
  linarith

/-- For any bornology `b` on a metric space `X`,
`L^s(X, \mathcal{B}) ≤ t(C(X), \tau_b^{sw})`. -/
theorem strongBornologyLindelof_le_cardTightness_tauBsw (X : Type u) [MetricSpace X]
    (b : Bornology X) :
    strongBornologyLindelof X b ≤ cardTightness (tauBsw X b) :=
  strongBornologyLindelof_le_cardTightness_of_sandwich le_rfl (tauBsw_le_tauBs X b)

/-- For any bornology `b` on a metric space `X`,
`L^s(X, \mathcal{B}) ≤ t(C(X), \tau_b^s)`. -/
theorem strongBornologyLindelof_le_cardTightness_tauBs (X : Type u) [MetricSpace X]
    (b : Bornology X) :
    strongBornologyLindelof X b ≤ cardTightness (tauBs X b) :=
  strongBornologyLindelof_le_cardTightness_of_sandwich (tauBsw_le_tauBs X b) le_rfl

private lemma cardTightness_le_of_strong_family {X : Type u} [PseudoMetricSpace X]
    {b : Bornology X} {τ : TopologicalSpace C(X, ℝ)}
    (hhom : @IsTopologicallyHomogeneous C(X, ℝ) τ) {Φ : Set (PosContinuousMap X)}
    (h_nhds : ∀ φ ∈ Φ, ∀ {B : Set X}, @IsBounded X b B →
      strongWhitneyBall B φ.inv 0 ∈ @nhds C(X, ℝ) τ 0)
    (h_basis : ∀ U ∈ @nhds C(X, ℝ) τ 0, ∃ B : Set X, @IsBounded X b B ∧ ∃ φ ∈ Φ,
      ∀ g : C(X, ℝ), (∃ δ₁ > 0, ∀ x ∈ Metric.thickening δ₁ B, |φ x * g x| < 1) → g ∈ U) :
    cardTightness τ ≤ max Cardinal.aleph0 #Φ * strongBornologyLindelof X b := by
  rw [cardTightness_eq_cardPointTightness hhom 0, cardPointTightness_le_iff]
  have hℵ₀ : Cardinal.aleph0 ≤ max Cardinal.aleph0 #Φ * strongBornologyLindelof X b := by
    rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_strongBornologyLindelof X b)]
    exact le_max_of_le_left (le_max_left _ _)
  refine ⟨hℵ₀, fun D h0D ↦ ?_⟩
  let A_set : PosContinuousMap X → C(X, ℝ) → Set X := fun φ f ↦ {x : X | |φ x * f x| < 1}
  have hA_open : ∀ φ f, IsOpen (A_set φ f) := fun φ f ↦
    isOpen_lt ((map_continuous φ).mul f.continuous).abs continuous_const
  let 𝒜 : Φ → Set (Set X) := fun φ ↦ Set.range fun f : D ↦ A_set φ.1 f.1
  have h𝒜_cov : ∀ φ : Φ, IsStrongOpenBCover b (𝒜 φ) := fun φ ↦ by
    rw [isStrongOpenBCover_iff]
    refine ⟨by rintro _ ⟨f, rfl⟩; exact hA_open φ.1 f.1, fun B hB ↦ ?_⟩
    obtain ⟨f, hf_ball, hf_D⟩ :=
      (@mem_closure_iff_nhds C(X, ℝ) τ 0 D).mp h0D _ (h_nhds φ.1 φ.2 hB)
    obtain ⟨δ, hδ, hthick⟩ := mem_strongWhitneyBall_zero.mp hf_ball
    refine ⟨A_set φ.1 f, ⟨⟨f, hf_D⟩, rfl⟩, δ, hδ, fun x hx ↦ ?_⟩
    have hlt : |f x| < (φ.1 x)⁻¹ := by simpa using hthick x hx
    change |φ.1 x * f x| < 1
    rw [abs_mul, abs_of_pos (φ.1.apply_pos x)]
    exact (mul_lt_mul_of_pos_left hlt (φ.1.apply_pos x)).trans_eq
      (mul_inv_cancel₀ (φ.1.apply_ne_zero x))
  choose 𝒜₀ h𝒜₀_sub h𝒜₀_card h𝒜₀_cov using
    fun φ : Φ ↦ exists_subcover_of_isStrongOpenBCover (h𝒜_cov φ)
  choose pick hpick using fun (φ : Φ) (V : 𝒜₀ φ) ↦ h𝒜₀_sub φ V.2
  let D₀ : Set C(X, ℝ) := Set.range fun p : Σ φ : Φ, 𝒜₀ φ ↦ (pick p.1 p.2).1
  have hD₀_sub : D₀ ⊆ D := by rintro _ ⟨p, rfl⟩; exact (pick p.1 p.2).2
  have hD₀_card : #D₀ ≤ max Cardinal.aleph0 #Φ * strongBornologyLindelof X b := by
    calc #D₀ ≤ #(Σ φ : Φ, 𝒜₀ φ) := Cardinal.mk_range_le
      _ = Cardinal.sum (fun φ : Φ ↦ #(𝒜₀ φ)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : Φ ↦ strongBornologyLindelof X b) :=
          Cardinal.sum_le_sum _ _ fun φ ↦ h𝒜₀_card φ
      _ = #Φ * strongBornologyLindelof X b := by simp
      _ ≤ max Cardinal.aleph0 #Φ * strongBornologyLindelof X b :=
          mul_le_mul' (le_max_right _ _) le_rfl
  refine ⟨D₀, hD₀_sub, hD₀_card, (@mem_closure_iff_nhds C(X, ℝ) τ 0 D₀).mpr fun U hU ↦ ?_⟩
  obtain ⟨B, hB, φ, hφ, hU_imp⟩ := h_basis U hU
  let φ' : Φ := ⟨φ, hφ⟩
  obtain ⟨V, hV, δ₁, hδ₁, hthick⟩ := (isStrongOpenBCover_iff.mp (h𝒜₀_cov φ')).2 B hB
  let V' : 𝒜₀ φ' := ⟨V, hV⟩
  refine ⟨(pick φ' V').1, hU_imp _ ⟨δ₁, hδ₁, fun x hx ↦ ?_⟩, ⟨⟨φ', V'⟩, rfl⟩⟩
  have hxV : x ∈ A_set φ (pick φ' V').1 := by
    have heq : A_set φ (pick φ' V').1 = V := hpick φ' V'
    rw [heq]; exact hthick hx
  exact hxV

private lemma cardTightness_le_of_weak_family {X : Type u} [TopologicalSpace X]
    {b : Bornology X} {τ : TopologicalSpace C(X, ℝ)}
    (hhom : @IsTopologicallyHomogeneous C(X, ℝ) τ) {Φ : Set (PosContinuousMap X)}
    (h_nhds : ∀ φ ∈ Φ, ∀ {B : Set X}, @IsBounded X b B →
      whitneyBall B φ.inv 0 ∈ @nhds C(X, ℝ) τ 0)
    (h_basis : ∀ U ∈ @nhds C(X, ℝ) τ 0, ∃ B : Set X, @IsBounded X b B ∧ ∃ φ ∈ Φ,
      ∀ g : C(X, ℝ), (∀ x ∈ B, |φ x * g x| < 1) → g ∈ U) :
    cardTightness τ ≤ max Cardinal.aleph0 #Φ * bornologyLindelof X b := by
  rw [cardTightness_eq_cardPointTightness hhom 0, cardPointTightness_le_iff]
  have hℵ₀ : Cardinal.aleph0 ≤ max Cardinal.aleph0 #Φ * bornologyLindelof X b := by
    rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_bornologyLindelof X b)]
    exact le_max_of_le_left (le_max_left _ _)
  refine ⟨hℵ₀, fun D h0D ↦ ?_⟩
  let A_set : PosContinuousMap X → C(X, ℝ) → Set X := fun φ f ↦ {x : X | |φ x * f x| < 1}
  have hA_open : ∀ φ f, IsOpen (A_set φ f) := fun φ f ↦
    isOpen_lt ((map_continuous φ).mul f.continuous).abs continuous_const
  let 𝒜 : Φ → Set (Set X) := fun φ ↦ Set.range fun f : D ↦ A_set φ.1 f.1
  have h𝒜_cov : ∀ φ : Φ, IsOpenBCover b (𝒜 φ) := fun φ ↦ by
    rw [isOpenBCover_iff]
    refine ⟨by rintro _ ⟨f, rfl⟩; exact hA_open φ.1 f.1, fun B hB ↦ ?_⟩
    obtain ⟨f, hf_ball, hf_D⟩ :=
      (@mem_closure_iff_nhds C(X, ℝ) τ 0 D).mp h0D _ (h_nhds φ.1 φ.2 hB)
    refine ⟨A_set φ.1 f, ⟨⟨f, hf_D⟩, rfl⟩, fun x hx ↦ ?_⟩
    have hlt : |f x| < (φ.1 x)⁻¹ := by simpa using mem_whitneyBall_zero.mp hf_ball x hx
    change |φ.1 x * f x| < 1
    rw [abs_mul, abs_of_pos (φ.1.apply_pos x)]
    exact (mul_lt_mul_of_pos_left hlt (φ.1.apply_pos x)).trans_eq
      (mul_inv_cancel₀ (φ.1.apply_ne_zero x))
  choose 𝒜₀ h𝒜₀_sub h𝒜₀_card h𝒜₀_cov using fun φ : Φ ↦ exists_subcover_of_isOpenBCover (h𝒜_cov φ)
  choose pick hpick using fun (φ : Φ) (V : 𝒜₀ φ) ↦ h𝒜₀_sub φ V.2
  let D₀ : Set C(X, ℝ) := Set.range fun p : Σ φ : Φ, 𝒜₀ φ ↦ (pick p.1 p.2).1
  have hD₀_sub : D₀ ⊆ D := by rintro _ ⟨p, rfl⟩; exact (pick p.1 p.2).2
  have hD₀_card : #D₀ ≤ max Cardinal.aleph0 #Φ * bornologyLindelof X b := by
    calc #D₀ ≤ #(Σ φ : Φ, 𝒜₀ φ) := Cardinal.mk_range_le
      _ = Cardinal.sum (fun φ : Φ ↦ #(𝒜₀ φ)) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : Φ ↦ bornologyLindelof X b) :=
          Cardinal.sum_le_sum _ _ fun φ ↦ h𝒜₀_card φ
      _ = #Φ * bornologyLindelof X b := by simp
      _ ≤ max Cardinal.aleph0 #Φ * bornologyLindelof X b :=
          mul_le_mul' (le_max_right _ _) le_rfl
  refine ⟨D₀, hD₀_sub, hD₀_card, (@mem_closure_iff_nhds C(X, ℝ) τ 0 D₀).mpr fun U hU ↦ ?_⟩
  obtain ⟨B, hB, φ, hφ, hU_imp⟩ := h_basis U hU
  let φ' : Φ := ⟨φ, hφ⟩
  obtain ⟨V, hV, hBV⟩ := (isOpenBCover_iff.mp (h𝒜₀_cov φ')).2 B hB
  let V' : 𝒜₀ φ' := ⟨V, hV⟩
  refine ⟨(pick φ' V').1, hU_imp _ fun x hx ↦ ?_, ⟨⟨φ', V'⟩, rfl⟩⟩
  have hxV : x ∈ A_set φ (pick φ' V').1 := by
    have heq : A_set φ (pick φ' V').1 = V := hpick φ' V'
    rw [heq]; exact hBV hx
  exact hxV

/-- Upper bound `t(C(X), \tau_b^{sw}) ≤ dn_{\mathcal{B}}^s(X) \cdot L^s(X, \mathcal{B})`. -/
theorem cardTightness_tauBsw_le_mul (X : Type u) [MetricSpace X] (b : Bornology X) :
    cardTightness (tauBsw X b) ≤ strongDominationNumber X b * strongBornologyLindelof X b := by
  obtain ⟨Φ, hΦ_card, hΦ_dom⟩ := exists_pos_stronglyDominating_card_le X b
  refine (cardTightness_le_of_strong_family (isTopologicallyHomogeneous_tauBsw X b)
    (fun φ _ _ hB ↦ strongWhitneyBall_mem_nhds_tauBsw X b hB φ.inv 0) ?_).trans
    (mul_le_mul' (max_le (aleph0_le_strongDominationNumber X b) hΦ_card) le_rfl)
  intro U hU
  obtain ⟨B, ε, hB, hsub⟩ := (mem_nhds_tauBsw_zero_iff X b U).mp hU
  obtain ⟨δ₀, hδ₀, φ, hφ, hdom⟩ := hΦ_dom ε.inv.toContinuousMap B hB
  refine ⟨B, hB, φ, hφ, fun g ⟨δ₁, hδ₁, hg⟩ ↦ hsub (mem_strongWhitneyBall_zero.mpr
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx ↦ ?_⟩)⟩
  have hx₀ := hdom x (Metric.thickening_mono (min_le_left _ _) B hx)
  have hx₁ := hg x (Metric.thickening_mono (min_le_right _ _) B hx)
  rw [abs_mul, abs_of_pos (φ.apply_pos x)] at hx₁
  have hgx : |g x| < (φ x)⁻¹ :=
    (lt_div_iff₀' (φ.apply_pos x)).mpr (by simpa [one_div] using hx₁) |>.trans_eq (one_div _)
  exact hgx.trans_le (inv_le_of_inv_le hx₀)

/-- Upper bound `t(C(X), \tau_b^w) ≤ dn_{\mathcal{B}}(X) \cdot L(X, \mathcal{B})` for any
topological space `X` and bornology `b`. -/
theorem cardTightness_tauBw_le_mul_of_topologicalSpace (X : Type u) [TopologicalSpace X]
    (b : Bornology X) :
    cardTightness (tauBw X b) ≤ dominationNumber X b * bornologyLindelof X b := by
  obtain ⟨Φ, hΦ_card, hΦ_dom⟩ := exists_pos_dominating_card_le X b
  refine (cardTightness_le_of_weak_family (isTopologicallyHomogeneous_tauBw X b)
    (fun φ _ _ hB ↦ whitneyBall_mem_nhds_tauBw X b hB φ.inv 0) ?_).trans
    (mul_le_mul' (max_le (aleph0_le_dominationNumber X b) hΦ_card) le_rfl)
  intro U hU
  obtain ⟨B, ε, hB, hsub⟩ := (mem_nhds_tauBw_zero_iff X b U).mp hU
  obtain ⟨φ, hφ, hdom⟩ := hΦ_dom ε.inv.toContinuousMap B hB
  refine ⟨B, hB, φ, hφ, fun g hg ↦ hsub (mem_whitneyBall_zero.mpr fun x hx ↦ ?_)⟩
  have hx₀ := hdom x hx
  have hx₁ := hg x hx
  rw [abs_mul, abs_of_pos (φ.apply_pos x)] at hx₁
  have hgx : |g x| < (φ x)⁻¹ :=
    (lt_div_iff₀' (φ.apply_pos x)).mpr (by simpa [one_div] using hx₁) |>.trans_eq (one_div _)
  exact hgx.trans_le (inv_le_of_inv_le hx₀)

/-- Upper bound `t(C(X), \tau_b^w) ≤ dn_{\mathcal{B}}(X) \cdot L(X, \mathcal{B})` for a metric
space `X` and bornology `b`. -/
theorem cardTightness_tauBw_le_mul (X : Type u) [MetricSpace X] (b : Bornology X) :
    cardTightness (tauBw X b) ≤ dominationNumber X b * bornologyLindelof X b :=
  cardTightness_tauBw_le_mul_of_topologicalSpace X b

/-- Tightness of strong Whitney convergence on a metric space `X` for any bornology `b`:
`t(C(X), \tau_b^{sw}) = dn_{\mathcal{B}}^s(X) \cdot L^s(X, \mathcal{B})`. -/
theorem cardTightness_tauBsw (X : Type u) [MetricSpace X] (b : Bornology X) :
    cardTightness (tauBsw X b) = strongDominationNumber X b * strongBornologyLindelof X b := by
  refine le_antisymm (cardTightness_tauBsw_le_mul X b) ?_
  rw [Cardinal.mul_eq_max (aleph0_le_strongDominationNumber X b)
    (aleph0_le_strongBornologyLindelof X b)]
  exact max_le (strongDominationNumber_le_cardTightness_tauBsw X b)
    (strongBornologyLindelof_le_cardTightness_tauBsw X b)

/-- Tightness of Whitney convergence on a normal space `X` with a closed bornology `b`:
`t(C(X), \tau_b^w) = dn_{\mathcal{B}}(X) \cdot L(X, \mathcal{B})`. -/
theorem cardTightness_tauBw_of_normalSpace (X : Type u) [TopologicalSpace X] [NormalSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    cardTightness (tauBw X b) = dominationNumber X b * bornologyLindelof X b := by
  refine le_antisymm (cardTightness_tauBw_le_mul_of_topologicalSpace X b) ?_
  rw [Cardinal.mul_eq_max (aleph0_le_dominationNumber X b) (aleph0_le_bornologyLindelof X b)]
  exact max_le (dominationNumber_le_cardTightness_tauBw X b)
    (bornologyLindelof_le_cardTightness_tauBw_of_normalSpace X b)

/-- Tightness of Whitney convergence on a metric space `X` with a closed bornology `b`:
`t(C(X), \tau_b^w) = dn_{\mathcal{B}}(X) \cdot L(X, \mathcal{B})`. -/
theorem cardTightness_tauBw (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardTightness (tauBw X b) = dominationNumber X b * bornologyLindelof X b :=
  cardTightness_tauBw_of_normalSpace X b

/-- Tightness of strong uniform convergence on a metric space `X` for any bornology `b`:
`t(C(X), \tau_b^s) = L^s(X, \mathcal{B})`. -/
theorem cardTightness_tauBs (X : Type u) [MetricSpace X] (b : Bornology X) :
    cardTightness (tauBs X b) = strongBornologyLindelof X b := by
  refine le_antisymm ?_ (strongBornologyLindelof_le_cardTightness_tauBs X b)
  let cNat : ℕ → PosContinuousMap X :=
    fun n ↦ PosContinuousMap.const X (n + 1 : ℝ) (by positivity)
  let Φ : Set (PosContinuousMap X) := Set.range cNat
  have hΦ_card : max Cardinal.aleph0 #Φ ≤ strongBornologyLindelof X b :=
    max_le (aleph0_le_strongBornologyLindelof X b)
      ((mk_range_nat_le_aleph0 cNat).trans (aleph0_le_strongBornologyLindelof X b))
  have hmul :
      max Cardinal.aleph0 #Φ * strongBornologyLindelof X b ≤ strongBornologyLindelof X b := by
    rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_strongBornologyLindelof X b)]
    exact max_le hΦ_card le_rfl
  refine (cardTightness_le_of_strong_family (isTopologicallyHomogeneous_tauBs X b)
    ?_ ?_).trans hmul
  · rintro _ ⟨n, rfl⟩ B hB
    have heq : strongUniformBall B ((n + 1 : ℝ)⁻¹) 0 = strongWhitneyBall B (cNat n).inv 0 := by
      ext g; simp [cNat]
    rw [← heq]
    exact strongUniformBall_mem_nhds_tauBs X b hB (by positivity) 0
  · intro U hU
    obtain ⟨B, ε, hB, hε, hsub⟩ := (mem_nhds_tauBs_zero_iff X b U).mp hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨B, hB, cNat n, ⟨n, rfl⟩, fun g ⟨δ₁, hδ₁, hg⟩ ↦
      hsub (mem_strongUniformBall_zero.mpr ⟨δ₁, hδ₁, fun x hx ↦ ?_⟩)⟩
    have hx₁ := hg x hx
    simp only [cNat, PosContinuousMap.const_apply] at hx₁
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hx₁
    have hgx : |g x| < 1 / ((n : ℝ) + 1) := (lt_div_iff₀' (by positivity)).mpr hx₁
    exact hgx.trans hn

/-- Tightness of uniform convergence on `b`-bounded sets on a metric space `X` with a closed
bornology `b`: `t(C(X), \tau_b) = L(X, \mathcal{B})`. -/
theorem cardTightness_tauB (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardTightness (tauB X b) = bornologyLindelof X b := by
  refine le_antisymm ?_ (bornologyLindelof_le_cardTightness_tauB X b)
  let cNat : ℕ → PosContinuousMap X :=
    fun n ↦ PosContinuousMap.const X (n + 1 : ℝ) (by positivity)
  let Φ : Set (PosContinuousMap X) := Set.range cNat
  have hΦ_card : max Cardinal.aleph0 #Φ ≤ bornologyLindelof X b :=
    max_le (aleph0_le_bornologyLindelof X b)
      ((mk_range_nat_le_aleph0 cNat).trans (aleph0_le_bornologyLindelof X b))
  have hmul : max Cardinal.aleph0 #Φ * bornologyLindelof X b ≤ bornologyLindelof X b := by
    rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_bornologyLindelof X b)]
    exact max_le hΦ_card le_rfl
  refine (cardTightness_le_of_weak_family (isTopologicallyHomogeneous_tauB X b) ?_ ?_).trans hmul
  · rintro _ ⟨n, rfl⟩ B hB
    have heq : uniformBall B ((n + 1 : ℝ)⁻¹) 0 = whitneyBall B (cNat n).inv 0 := by
      ext g; simp [cNat]
    rw [← heq]
    exact uniformBall_mem_nhds_tauB X b hB (by positivity) 0
  · intro U hU
    obtain ⟨B, ε, hB, hε, hsub⟩ := (mem_nhds_tauB_zero_iff X b U).mp hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨B, hB, cNat n, ⟨n, rfl⟩, fun g hg ↦
      hsub (mem_uniformBall_zero.mpr fun x hx ↦ ?_)⟩
    have hx₁ := hg x hx
    simp only [cNat, PosContinuousMap.const_apply] at hx₁
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hx₁
    have hgx : |g x| < 1 / ((n : ℝ) + 1) := (lt_div_iff₀' (by positivity)).mpr hx₁
    exact hgx.trans hn

end Tightness

/-! ### Network Weight of Whitney and Strong Whitney Topologies -/

section NetworkWeight
open Bornology TopologicalSpace

/-- For any closed bornology `b` on a normal space `X`,
`nw(X, \mathcal{B}) ≤ nw(C(X), \tau_b)`. -/
theorem bornologyNetworkWeight_le_cardNetworkWeight_tauB_of_normalSpace (X : Type u)
    [TopologicalSpace X] [NormalSpace X] (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    bornologyNetworkWeight X b ≤ cardNetworkWeight (tauB X b) := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le_cardNetworkWeight (tauB X b)
  let C_of : Set C(X, ℝ) → Set X := fun N ↦ {x : X | ∀ f ∈ N, |f x| < 1 / 2}
  let Λ : Set (Set X) := {C ∈ C_of '' 𝒩 | C.Nonempty}
  have hΛ_card : #Λ ≤ cardNetworkWeight (tauB X b) :=
    ((Cardinal.mk_subtype_mono fun _ hC ↦ hC.1).trans Cardinal.mk_image_le).trans hcard
  have hΛ_net : IsBornologyNetwork b Λ := by
    rw [isBornologyNetwork_iff]
    refine ⟨fun _ hC ↦ hC.2, fun B hB_ne hB_bdd U hU_open hBU ↦ ?_⟩
    obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      hU_open.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hBU)
    have hcl_bdd : @IsBounded X b (closure B) :=
      @IsBounded.closure_of_isClosedBornology X _ b _ _ hB_bdd
    let W := @interior C(X, ℝ) (tauB X b) (uniformBall (closure B) (1 / 2) 0)
    have hgW : g ∈ W := by
      rw [@mem_interior_iff_mem_nhds C(X, ℝ) (tauB X b), mem_nhds_tauB_iff]
      refine ⟨closure B, 1 / 4, hcl_bdd, by positivity, fun f hf ↦
        mem_uniformBall_zero.mpr fun x hx ↦ ?_⟩
      have hfg : |g x - f x| < 1 / 4 := mem_uniformBall.mp hf x hx
      have hg0x : g x = 0 := hg0 hx
      rw [hg0x, zero_sub, abs_neg] at hfg
      linarith
    obtain ⟨N, hN𝒩, hgN, hNW⟩ :=
      (@isTopologicalNetwork_iff C(X, ℝ) (tauB X b) 𝒩).mp h𝒩
        (@isOpen_interior C(X, ℝ) (tauB X b) _) g hgW
    have hN_ball : N ⊆ uniformBall (closure B) (1 / 2) 0 :=
      hNW.trans (@interior_subset C(X, ℝ) (tauB X b) _)
    have hcl_C : closure B ⊆ C_of N := fun x hx f hfN ↦
      mem_uniformBall_zero.mp (hN_ball hfN) x hx
    have hC_U : C_of N ⊆ U := by
      intro x hxC
      by_contra hxU
      have hg_lt : |g x| < 1 / 2 := hxC g hgN
      have hg1x : g x = 1 := hg1 hxU
      rw [hg1x, abs_one] at hg_lt
      linarith
    exact ⟨C_of N, ⟨⟨N, hN𝒩, rfl⟩, hB_ne.mono (subset_closure.trans hcl_C)⟩, hcl_C, hC_U⟩
  exact (bornologyNetworkWeight_le_of_isBornologyNetwork hΛ_net).trans
    (max_le (aleph0_le_cardNetworkWeight _) hΛ_card)

/-- For any closed bornology `b` on a normal space `X`,
`nw(X, \mathcal{B}) ≤ nw(C(X), \tau_b^w)`. -/
theorem bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace (X : Type u)
    [TopologicalSpace X] [NormalSpace X] (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    bornologyNetworkWeight X b ≤ cardNetworkWeight (tauBw X b) :=
  (bornologyNetworkWeight_le_cardNetworkWeight_tauB_of_normalSpace X b).trans
    (cardNetworkWeight_antitone (tauBw_le_tauB X b))

/-- For any closed bornology `b` on a metric space `X`,
`nw(X, \mathcal{B}) ≤ nw(C(X), \tau_b^w)`. -/
theorem bornologyNetworkWeight_le_cardNetworkWeight_tauBw (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    bornologyNetworkWeight X b ≤ cardNetworkWeight (tauBw X b) :=
  bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace X b

/-- For any bornology `b` on a metric space `X`,
`nw(C(X), \tau_b^w) ≤ nw(C(X), \tau_b^{sw})`. -/
theorem cardNetworkWeight_tauBw_le_tauBsw (X : Type u) [MetricSpace X] (b : Bornology X) :
    cardNetworkWeight (tauBw X b) ≤ cardNetworkWeight (tauBsw X b) :=
  cardNetworkWeight_antitone (tauBsw_le_tauBw X b)

/-- For any closed bornology `b` on a metric space `X`,
`nw(X, \mathcal{B}) ≤ nw(C(X), \tau_b^s)`. -/
theorem bornologyNetworkWeight_le_cardNetworkWeight_tauBs (X : Type u) [MetricSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    bornologyNetworkWeight X b ≤ cardNetworkWeight (tauBs X b) :=
  (bornologyNetworkWeight_le_cardNetworkWeight_tauB_of_normalSpace X b).trans
    (cardNetworkWeight_antitone (tauBs_le_tauB X b))

/-- For any bornology `b` on a metric space `X`,
`dn_{\mathcal{B}}^s(X) ≤ nw(C(X), \tau_b^{sw})`. -/
theorem strongDominationNumber_le_cardNetworkWeight_tauBsw (X : Type u) [MetricSpace X]
    (b : Bornology X) :
    strongDominationNumber X b ≤ cardNetworkWeight (tauBsw X b) := by
  obtain ⟨𝒩, h_ne, h𝒩, hcard⟩ :=
    exists_nonempty_isTopologicalNetwork_card_le_cardNetworkWeight (tauBsw X b)
  choose φ_N hφ_N using fun N : 𝒩 ↦ h_ne N.1 N.2
  let E : Set C(X, ℝ) :=
    Set.range fun N : 𝒩 ↦ (PosContinuousMap.oneAddAbs (φ_N N)).toContinuousMap
  have hdom : IsStronglyDominating b E := by
    rw [isStronglyDominating_iff]
    intro g B hB
    let onePos := PosContinuousMap.const X 1 zero_lt_one
    let W := @interior C(X, ℝ) (tauBsw X b) (strongWhitneyBall B onePos g)
    have hgW : g ∈ W :=
      @mem_of_mem_nhds C(X, ℝ) (tauBsw X b) g W
        (interior_strongWhitneyBall_mem_nhds_tauBsw X b hB onePos g)
    obtain ⟨N, hN𝒩, -, hNW⟩ :=
      (@isTopologicalNetwork_iff C(X, ℝ) (tauBsw X b) 𝒩).mp h𝒩
        (@isOpen_interior C(X, ℝ) (tauBsw X b) _) g hgW
    let N' : 𝒩 := ⟨N, hN𝒩⟩
    have hφ_mem : φ_N N' ∈ strongWhitneyBall B onePos g :=
      (@interior_subset C(X, ℝ) (tauBsw X b) _) (hNW (hφ_N N'))
    obtain ⟨δ, hδ, hthick⟩ := mem_strongWhitneyBall.mp hφ_mem
    refine ⟨δ, hδ, (PosContinuousMap.oneAddAbs (φ_N N')).toContinuousMap, ⟨N', rfl⟩,
      fun x hx ↦ ?_⟩
    have hlt : |g x - φ_N N' x| < 1 := by simpa [onePos] using hthick x hx
    have h1 : g x - φ_N N' x < 1 := (le_abs_self _).trans_lt hlt
    have h2 : φ_N N' x ≤ |φ_N N' x| := le_abs_self _
    rw [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.oneAddAbs_apply]
    linarith
  exact (strongDominationNumber_le_of_isStronglyDominating hdom).trans
    (max_le (aleph0_le_cardNetworkWeight _) (Cardinal.mk_range_le.trans hcard))

/-- For any bornology `b` on a topological space `X`,
`dn_{\mathcal{B}}(X) ≤ nw(C(X), \tau_b^w)`. -/
theorem dominationNumber_le_cardNetworkWeight_tauBw (X : Type u) [TopologicalSpace X]
    (b : Bornology X) :
    dominationNumber X b ≤ cardNetworkWeight (tauBw X b) := by
  obtain ⟨𝒩, h_ne, h𝒩, hcard⟩ :=
    exists_nonempty_isTopologicalNetwork_card_le_cardNetworkWeight (tauBw X b)
  choose φ_N hφ_N using fun N : 𝒩 ↦ h_ne N.1 N.2
  let E : Set C(X, ℝ) :=
    Set.range fun N : 𝒩 ↦ (PosContinuousMap.oneAddAbs (φ_N N)).toContinuousMap
  have hdom : IsDominating b E := by
    rw [isDominating_iff]
    intro g B hB
    let onePos := PosContinuousMap.const X 1 zero_lt_one
    let W := @interior C(X, ℝ) (tauBw X b) (whitneyBall B onePos g)
    have hgW : g ∈ W :=
      @mem_of_mem_nhds C(X, ℝ) (tauBw X b) g W
        (interior_whitneyBall_mem_nhds_tauBw X b hB onePos g)
    obtain ⟨N, hN𝒩, -, hNW⟩ :=
      (@isTopologicalNetwork_iff C(X, ℝ) (tauBw X b) 𝒩).mp h𝒩
        (@isOpen_interior C(X, ℝ) (tauBw X b) _) g hgW
    let N' : 𝒩 := ⟨N, hN𝒩⟩
    have hφ_mem : φ_N N' ∈ whitneyBall B onePos g :=
      (@interior_subset C(X, ℝ) (tauBw X b) _) (hNW (hφ_N N'))
    refine ⟨(PosContinuousMap.oneAddAbs (φ_N N')).toContinuousMap, ⟨N', rfl⟩, fun x hx ↦ ?_⟩
    have hlt : |g x - φ_N N' x| < 1 := by simpa [onePos] using mem_whitneyBall.mp hφ_mem x hx
    have h1 : g x - φ_N N' x < 1 := (le_abs_self _).trans_lt hlt
    have h2 : φ_N N' x ≤ |φ_N N' x| := le_abs_self _
    rw [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.oneAddAbs_apply]
    linarith
  exact (dominationNumber_le_of_isDominating hdom).trans
    (max_le (aleph0_le_cardNetworkWeight _) (Cardinal.mk_range_le.trans hcard))

private lemma cardNetworkWeight_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (τ : TopologicalSpace C(X, ℝ)) :
    cardNetworkWeight τ ≤ Cardinal.aleph0 := by
  have hsub : Subsingleton C(X, ℝ) :=
    ⟨fun f g ↦ ContinuousMap.ext fun x ↦ IsEmpty.elim ‹IsEmpty X› x⟩
  have hcard : #C(X, ℝ) ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_univ]
    exact (Cardinal.mk_le_one_iff_set_subsingleton.mpr Set.subsingleton_univ).trans
      Cardinal.one_le_aleph0
  exact (cardNetworkWeight_le_max_aleph0_mk τ).trans (max_le le_rfl hcard)

private def twoPhiInv {X : Type u} [TopologicalSpace X] (φ : PosContinuousMap X) :
    PosContinuousMap X :=
  ((PosContinuousMap.const X 2 zero_lt_two).mul φ).inv

private lemma twoPhiInv_apply {X : Type u} [TopologicalSpace X] (φ : PosContinuousMap X) (x : X) :
    twoPhiInv φ x = (2 * φ x)⁻¹ := by
  simp [twoPhiInv]

private lemma twoPhiInv_add_twoPhiInv {X : Type u} [TopologicalSpace X] (φ : PosContinuousMap X)
    (x : X) :
    twoPhiInv φ x + twoPhiInv φ x = (φ x)⁻¹ := by
  rw [twoPhiInv_apply]
  have hφ : φ x ≠ 0 := φ.apply_ne_zero x
  field_simp
  norm_num

private lemma closure_subset_thickening_of_pos {X : Type u} [PseudoMetricSpace X] {δ : ℝ}
    (hδ : 0 < δ) (B : Set X) :
    closure B ⊆ Metric.thickening δ B := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx δ hδ
  exact Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩

private lemma thickening_subset_two_mul_of_subset {X : Type u} [PseudoMetricSpace X]
    {B C : Set X} {δ : ℝ} (hC : C ⊆ Metric.thickening δ B) :
    Metric.thickening δ C ⊆ Metric.thickening (2 * δ) B := by
  intro x hx
  obtain ⟨c, hcC, hxc⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨b₀, hb₀, hcb₀⟩ := Metric.mem_thickening_iff.mp (hC hcC)
  exact Metric.mem_thickening_iff.mpr ⟨b₀, hb₀, (dist_triangle x c b₀).trans_lt (by linarith)⟩

private lemma cardNetworkWeight_le_of_strong_family {X : Type u} [MetricSpace X]
    {b : Bornology X} {τ : TopologicalSpace C(X, ℝ)} {Φ : Set (PosContinuousMap X)}
    (h_nhds : ∀ φ ∈ Φ, ∀ {B : Set X}, @IsBounded X b B → ∀ f : C(X, ℝ),
      strongWhitneyBall B (twoPhiInv φ) f ∈ @nhds C(X, ℝ) τ f)
    (h_basis : ∀ {U : Set C(X, ℝ)} {f : C(X, ℝ)}, @IsOpen C(X, ℝ) τ U → f ∈ U →
      ∃ B : Set X, @IsBounded X b B ∧ ∃ φ ∈ Φ, ∃ δ₁ > 0,
        ∀ h : C(X, ℝ), (∃ δ > 0, δ ≤ δ₁ ∧ ∀ x ∈ Metric.thickening δ B, |f x - h x| < (φ x)⁻¹) →
          h ∈ U) :
    cardNetworkWeight τ ≤
      max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b := by
  have hℵ₀ : Cardinal.aleph0 ≤
      max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b := by
    have h1 : Cardinal.aleph0 ≤ max Cardinal.aleph0 #Φ * cardDensity τ := by
      rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_cardDensity τ)]
      exact le_max_of_le_left (le_max_left _ _)
    rw [Cardinal.mul_eq_max h1 (aleph0_le_bornologyNetworkWeight X b)]
    exact le_max_of_le_left h1
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · exact (cardNetworkWeight_of_isEmpty τ).trans hℵ₀
  let x₀ : X := Classical.choice hne
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_le_cardDensity τ
  obtain ⟨Λ, hΛ_net, hΛ_card⟩ := exists_isBornologyNetwork_card_le X b
  rw [isBornologyNetwork_iff] at hΛ_net
  let 𝒜 : Set (Set C(X, ℝ)) :=
    Set.range fun p : ↥Φ × ↥D × ↥Λ ↦ strongWhitneyBall p.2.2.1 (twoPhiInv p.1.1) p.2.1.1
  have h𝒜_card : #𝒜 ≤ max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b := by
    calc #𝒜 ≤ #(↥Φ × ↥D × ↥Λ) := Cardinal.mk_range_le
      _ = #Φ * (#D * #Λ) := by simp [Cardinal.mk_prod]
      _ = #Φ * #D * #Λ := (mul_assoc _ _ _).symm
      _ ≤ max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b :=
          mul_le_mul' (mul_le_mul' (le_max_right _ _) hD_card) hΛ_card
  have h𝒜_net : @IsTopologicalNetwork C(X, ℝ) τ 𝒜 := by
    rw [@isTopologicalNetwork_iff C(X, ℝ) τ]
    intro W hW f hfW
    obtain ⟨B₀, hB₀, φ, hφ, δ₁, hδ₁, hW_imp⟩ := h_basis hW hfW
    let B₁ := B₀ ∪ {x₀}
    have hB₁_ne : B₁.Nonempty := ⟨x₀, Or.inr rfl⟩
    have hB₁_bdd : @IsBounded X b B₁ :=
      @IsBounded.union X b _ _ hB₀ (@isBounded_singleton X b x₀)
    have hf_int : f ∈ @interior C(X, ℝ) τ (strongWhitneyBall B₁ (twoPhiInv φ) f) :=
      @mem_of_mem_nhds C(X, ℝ) τ f _
        ((@interior_mem_nhds C(X, ℝ) τ f _).mpr (h_nhds φ hφ hB₁_bdd f))
    obtain ⟨g, hg_int, hgD⟩ :=
      (@dense_iff_inter_open C(X, ℝ) τ D).mp hD_dense _
        (@isOpen_interior C(X, ℝ) τ _) ⟨f, hf_int⟩
    obtain ⟨η, hη, hfg⟩ :=
      mem_strongWhitneyBall.mp ((@interior_subset C(X, ℝ) τ _) hg_int)
    let δ₂ := η / 2
    have hδ₂ : 0 < δ₂ := half_pos hη
    obtain ⟨C, hCΛ, hcl_C, hC_sub⟩ := hΛ_net.2 B₁ hB₁_ne hB₁_bdd (Metric.thickening δ₂ B₁)
      Metric.isOpen_thickening (closure_subset_thickening_of_pos hδ₂ B₁)
    refine ⟨strongWhitneyBall C (twoPhiInv φ) g, ⟨(⟨φ, hφ⟩, ⟨g, hgD⟩, ⟨C, hCΛ⟩), rfl⟩, ?_, ?_⟩
    · refine mem_strongWhitneyBall.mpr ⟨δ₂, hδ₂, fun x hx ↦ ?_⟩
      have hx_η : x ∈ Metric.thickening η B₁ := by
        have h2 : 2 * δ₂ = η := mul_div_cancel₀ _ two_ne_zero
        rw [← h2]
        exact thickening_subset_two_mul_of_subset hC_sub hx
      rw [abs_sub_comm]
      exact hfg x hx_η
    · intro h hh
      obtain ⟨δ₃, hδ₃, hgh⟩ := mem_strongWhitneyBall.mp hh
      let δ := min δ₁ (min η δ₃)
      have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hη hδ₃)
      refine hW_imp h ⟨δ, hδ_pos, min_le_left _ _, fun x hx ↦ ?_⟩
      have hxB₁ : x ∈ Metric.thickening δ B₁ :=
        Metric.thickening_subset_of_subset δ subset_union_left hx
      have hx_η : x ∈ Metric.thickening η B₁ :=
        Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) B₁ hxB₁
      have hx_C : x ∈ Metric.thickening δ₃ C :=
        Metric.thickening_mono ((min_le_right _ _).trans (min_le_right _ _)) C
          (Metric.thickening_subset_of_subset δ (subset_closure.trans hcl_C) hxB₁)
      calc |f x - h x| ≤ |f x - g x| + |g x - h x| := abs_sub_le (f x) (g x) (h x)
        _ < twoPhiInv φ x + twoPhiInv φ x := add_lt_add (hfg x hx_η) (hgh x hx_C)
        _ = (φ x)⁻¹ := twoPhiInv_add_twoPhiInv φ x
  exact (cardNetworkWeight_le_of_isTopologicalNetwork h𝒜_net).trans (max_le hℵ₀ h𝒜_card)

private lemma cardNetworkWeight_le_of_weak_family {X : Type u} [TopologicalSpace X]
    {b : Bornology X} [@Bornology.IsClosedBornology X _ b] {τ : TopologicalSpace C(X, ℝ)}
    {Φ : Set (PosContinuousMap X)}
    (h_nhds : ∀ φ ∈ Φ, ∀ {B : Set X}, @IsBounded X b B → ∀ f : C(X, ℝ),
      whitneyBall B (twoPhiInv φ) f ∈ @nhds C(X, ℝ) τ f)
    (h_basis : ∀ {U : Set C(X, ℝ)} {f : C(X, ℝ)}, @IsOpen C(X, ℝ) τ U → f ∈ U →
      ∃ (B : Set X) (r : PosContinuousMap X), @IsBounded X b B ∧ whitneyBall B r f ⊆ U ∧
        ∀ {S : Set X}, @IsBounded X b S → ∃ φ ∈ Φ, ∀ x ∈ S, (φ x)⁻¹ < r x) :
    cardNetworkWeight τ ≤
      max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b := by
  have hℵ₀ : Cardinal.aleph0 ≤
      max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b := by
    have h1 : Cardinal.aleph0 ≤ max Cardinal.aleph0 #Φ * cardDensity τ := by
      rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_cardDensity τ)]
      exact le_max_of_le_left (le_max_left _ _)
    rw [Cardinal.mul_eq_max h1 (aleph0_le_bornologyNetworkWeight X b)]
    exact le_max_of_le_left h1
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · exact (cardNetworkWeight_of_isEmpty τ).trans hℵ₀
  let x₀ : X := Classical.choice hne
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_le_cardDensity τ
  obtain ⟨Λ, hΛ_net, hΛ_card⟩ := exists_isBornologyNetwork_card_le X b
  rw [isBornologyNetwork_iff] at hΛ_net
  let 𝒜 : Set (Set C(X, ℝ)) :=
    Set.range fun p : ↥Φ × ↥D × ↥Λ ↦ whitneyBall p.2.2.1 (twoPhiInv p.1.1) p.2.1.1
  have h𝒜_card : #𝒜 ≤ max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b := by
    calc #𝒜 ≤ #(↥Φ × ↥D × ↥Λ) := Cardinal.mk_range_le
      _ = #Φ * (#D * #Λ) := by simp [Cardinal.mk_prod]
      _ = #Φ * #D * #Λ := (mul_assoc _ _ _).symm
      _ ≤ max Cardinal.aleph0 #Φ * cardDensity τ * bornologyNetworkWeight X b :=
          mul_le_mul' (mul_le_mul' (le_max_right _ _) hD_card) hΛ_card
  have h𝒜_net : @IsTopologicalNetwork C(X, ℝ) τ 𝒜 := by
    rw [@isTopologicalNetwork_iff C(X, ℝ) τ]
    intro W hW f hfW
    obtain ⟨B₀, r, hB₀, hsubW, hdom_r⟩ := h_basis hW hfW
    let B₁ := B₀ ∪ {x₀}
    have hB₁_ne : B₁.Nonempty := ⟨x₀, Or.inr rfl⟩
    have hB₁_bdd : @IsBounded X b B₁ :=
      @IsBounded.union X b _ _ hB₀ (@isBounded_singleton X b x₀)
    have hcl_bdd : @IsBounded X b (closure B₁) :=
      @IsBounded.closure_of_isClosedBornology X _ b _ _ hB₁_bdd
    obtain ⟨φ, hφ, hφ_lt⟩ := hdom_r hcl_bdd
    have hf_int : f ∈ @interior C(X, ℝ) τ (whitneyBall (closure B₁) (twoPhiInv φ) f) :=
      @mem_of_mem_nhds C(X, ℝ) τ f _
        ((@interior_mem_nhds C(X, ℝ) τ f _).mpr (h_nhds φ hφ hcl_bdd f))
    obtain ⟨g, hg_int, hgD⟩ :=
      (@dense_iff_inter_open C(X, ℝ) τ D).mp hD_dense _
        (@isOpen_interior C(X, ℝ) τ _) ⟨f, hf_int⟩
    have hfg : ∀ x ∈ closure B₁, |f x - g x| < twoPhiInv φ x :=
      mem_whitneyBall.mp ((@interior_subset C(X, ℝ) τ _) hg_int)
    let U : Set X := {x : X | (φ x)⁻¹ < r x ∧ |f x - g x| < twoPhiInv φ x}
    have hU_open : IsOpen U :=
      (isOpen_lt ((map_continuous φ).inv₀ φ.apply_ne_zero) (map_continuous r)).inter
        (isOpen_lt (f.continuous.sub g.continuous).abs (map_continuous (twoPhiInv φ)))
    have hcl_U : closure B₁ ⊆ U := fun x hx ↦ ⟨hφ_lt x hx, hfg x hx⟩
    obtain ⟨C, hCΛ, hcl_C, hC_U⟩ := hΛ_net.2 B₁ hB₁_ne hB₁_bdd U hU_open hcl_U
    refine ⟨whitneyBall C (twoPhiInv φ) g, ⟨(⟨φ, hφ⟩, ⟨g, hgD⟩, ⟨C, hCΛ⟩), rfl⟩, ?_, ?_⟩
    · refine mem_whitneyBall.mpr fun x hxC ↦ ?_
      rw [abs_sub_comm]
      exact (hC_U hxC).2
    · intro h hh
      refine hsubW (mem_whitneyBall.mpr fun x hxB₀ ↦ ?_)
      have hxC : x ∈ C := hcl_C (subset_closure (Or.inl hxB₀))
      have hxU := hC_U hxC
      have hgh := mem_whitneyBall.mp hh x hxC
      calc |f x - h x| ≤ |f x - g x| + |g x - h x| := abs_sub_le (f x) (g x) (h x)
        _ < twoPhiInv φ x + twoPhiInv φ x := add_lt_add hxU.2 hgh
        _ = (φ x)⁻¹ := twoPhiInv_add_twoPhiInv φ x
        _ < r x := hxU.1
  exact (cardNetworkWeight_le_of_isTopologicalNetwork h𝒜_net).trans (max_le hℵ₀ h𝒜_card)

/-- Upper bound `nw(C(X), \tau_b^{sw}) ≤ dn_{\mathcal{B}}^s(X) \cdot d(C(X), \tau_b^{sw}) \cdot
nw(X, \mathcal{B})`. -/
theorem cardNetworkWeight_tauBsw_le_mul (X : Type u) [MetricSpace X] (b : Bornology X) :
    cardNetworkWeight (tauBsw X b) ≤
      strongDominationNumber X b * cardDensity (tauBsw X b) * bornologyNetworkWeight X b := by
  obtain ⟨Φ, hΦ_card, hΦ_dom⟩ := exists_pos_stronglyDominating_card_le X b
  refine (cardNetworkWeight_le_of_strong_family
    (fun φ _ _ hB f ↦ strongWhitneyBall_mem_nhds_tauBsw X b hB (twoPhiInv φ) f) ?_).trans
    (mul_le_mul' (mul_le_mul' (max_le (aleph0_le_strongDominationNumber X b) hΦ_card) le_rfl)
      le_rfl)
  intro U f hUo hfU
  obtain ⟨B, ε, hB, hsub⟩ :=
    (mem_nhds_tauBsw_iff X b f U).mp (@IsOpen.mem_nhds C(X, ℝ) (tauBsw X b) f U hUo hfU)
  obtain ⟨δ₁, hδ₁, φ, hφ, hdom⟩ := hΦ_dom ε.inv.toContinuousMap B hB
  refine ⟨B, hB, φ, hφ, δ₁, hδ₁, fun h ⟨δ, hδ_pos, hδ_le, hh⟩ ↦
    hsub (mem_strongWhitneyBall.mpr ⟨δ, hδ_pos, fun x hx ↦ ?_⟩)⟩
  have hx₁ := hdom x (Metric.thickening_mono hδ_le B hx)
  exact (hh x hx).trans_le (inv_le_of_inv_le hx₁)

/-- Upper bound `nw(C(X), \tau_b^w) ≤ dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_b^w) \cdot
nw(X, \mathcal{B})` for any topological space `X` with a closed bornology `b`. -/
theorem cardNetworkWeight_tauBw_le_mul_of_isClosedBornology (X : Type u) [TopologicalSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauBw X b) ≤
      dominationNumber X b * cardDensity (tauBw X b) * bornologyNetworkWeight X b := by
  obtain ⟨Φ, hΦ_card, hΦ_dom⟩ := exists_pos_dominating_card_le X b
  refine (cardNetworkWeight_le_of_weak_family
    (fun φ _ _ hB f ↦ whitneyBall_mem_nhds_tauBw X b hB (twoPhiInv φ) f) ?_).trans
    (mul_le_mul' (mul_le_mul' (max_le (aleph0_le_dominationNumber X b) hΦ_card) le_rfl) le_rfl)
  intro U f hUo hfU
  obtain ⟨B, ε, hB, hsub⟩ :=
    (mem_nhds_tauBw_iff X b f U).mp (@IsOpen.mem_nhds C(X, ℝ) (tauBw X b) f U hUo hfU)
  refine ⟨B, ε, hB, hsub, fun {S} hS ↦ ?_⟩
  let twoOverEps := (PosContinuousMap.const X 2 zero_lt_two).div ε
  obtain ⟨φ, hφ, hdom⟩ := hΦ_dom twoOverEps.toContinuousMap S hS
  refine ⟨φ, hφ, fun x hx ↦ ?_⟩
  have hle : 2 / ε x ≤ φ x := by
    have h := hdom x hx
    rwa [PosContinuousMap.toContinuousMap_apply, PosContinuousMap.div_apply,
      PosContinuousMap.const_apply] at h
  have hpos_ε : 0 < ε x := ε.apply_pos x
  have hpos_φ : 0 < φ x := φ.apply_pos x
  have hmul : 2 ≤ φ x * ε x := by
    have h1 := mul_le_mul_of_nonneg_right hle hpos_ε.le
    rwa [div_mul_cancel₀ 2 hpos_ε.ne'] at h1
  have hlt : 1 < ε x * φ x := by linarith
  exact (inv_lt_iff_one_lt_mul₀ hpos_φ).mpr hlt

/-- Upper bound `nw(C(X), \tau_b^w) ≤ dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_b^w) \cdot
nw(X, \mathcal{B})` for a metric space `X` with a closed bornology `b`. -/
theorem cardNetworkWeight_tauBw_le_mul (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauBw X b) ≤
      dominationNumber X b * cardDensity (tauBw X b) * bornologyNetworkWeight X b :=
  cardNetworkWeight_tauBw_le_mul_of_isClosedBornology X b

/-- Network weight of strong Whitney convergence on a metric space `X` with a closed
bornology `b`: `nw(C(X), \tau_b^{sw}) = dn_{\mathcal{B}}^s(X) \cdot d(C(X), \tau_b^{sw}) \cdot
nw(X, \mathcal{B})`. -/
theorem cardNetworkWeight_tauBsw (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauBsw X b) =
      strongDominationNumber X b * cardDensity (tauBsw X b) * bornologyNetworkWeight X b := by
  refine le_antisymm (cardNetworkWeight_tauBsw_le_mul X b) ?_
  have h1 : Cardinal.aleph0 ≤ strongDominationNumber X b * cardDensity (tauBsw X b) := by
    rw [Cardinal.mul_eq_max (aleph0_le_strongDominationNumber X b) (aleph0_le_cardDensity _)]
    exact le_max_of_le_left (aleph0_le_strongDominationNumber X b)
  rw [Cardinal.mul_eq_max h1 (aleph0_le_bornologyNetworkWeight X b),
    Cardinal.mul_eq_max (aleph0_le_strongDominationNumber X b) (aleph0_le_cardDensity _)]
  exact max_le
    (max_le (strongDominationNumber_le_cardNetworkWeight_tauBsw X b)
      (cardDensity_le_cardNetworkWeight _))
    ((bornologyNetworkWeight_le_cardNetworkWeight_tauBw X b).trans
      (cardNetworkWeight_tauBw_le_tauBsw X b))

/-- Network weight of Whitney convergence on a normal space `X` with a closed bornology `b`:
`nw(C(X), \tau_b^w) = dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_b^w) \cdot nw(X, \mathcal{B})`. -/
theorem cardNetworkWeight_tauBw_of_normalSpace (X : Type u) [TopologicalSpace X] [NormalSpace X]
    (b : Bornology X) [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauBw X b) =
      dominationNumber X b * cardDensity (tauBw X b) * bornologyNetworkWeight X b := by
  refine le_antisymm (cardNetworkWeight_tauBw_le_mul_of_isClosedBornology X b) ?_
  have h1 : Cardinal.aleph0 ≤ dominationNumber X b * cardDensity (tauBw X b) := by
    rw [Cardinal.mul_eq_max (aleph0_le_dominationNumber X b) (aleph0_le_cardDensity _)]
    exact le_max_of_le_left (aleph0_le_dominationNumber X b)
  rw [Cardinal.mul_eq_max h1 (aleph0_le_bornologyNetworkWeight X b),
    Cardinal.mul_eq_max (aleph0_le_dominationNumber X b) (aleph0_le_cardDensity _)]
  exact max_le
    (max_le (dominationNumber_le_cardNetworkWeight_tauBw X b)
      (cardDensity_le_cardNetworkWeight _))
    (bornologyNetworkWeight_le_cardNetworkWeight_tauBw_of_normalSpace X b)

/-- Network weight of Whitney convergence on a metric space `X` with a closed bornology `b`:
`nw(C(X), \tau_b^w) = dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_b^w) \cdot nw(X, \mathcal{B})`. -/
theorem cardNetworkWeight_tauBw (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauBw X b) =
      dominationNumber X b * cardDensity (tauBw X b) * bornologyNetworkWeight X b :=
  cardNetworkWeight_tauBw_of_normalSpace X b

/-- Network weight of strong uniform convergence on a metric space `X` with a closed
bornology `b`: `nw(C(X), \tau_b^s) = d(C(X), \tau_b^s) \cdot nw(X, \mathcal{B})`. -/
theorem cardNetworkWeight_tauBs (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauBs X b) = cardDensity (tauBs X b) * bornologyNetworkWeight X b := by
  refine le_antisymm ?_ ?_
  · let cNat : ℕ → PosContinuousMap X :=
      fun n ↦ PosContinuousMap.const X (n + 1 : ℝ) (by positivity)
    let Φ : Set (PosContinuousMap X) := Set.range cNat
    have hΦ_le : max Cardinal.aleph0 #Φ ≤ cardDensity (tauBs X b) :=
      max_le (aleph0_le_cardDensity _)
        ((mk_range_nat_le_aleph0 cNat).trans (aleph0_le_cardDensity _))
    have hmul : max Cardinal.aleph0 #Φ * cardDensity (tauBs X b) ≤ cardDensity (tauBs X b) := by
      rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_cardDensity _)]
      exact max_le hΦ_le le_rfl
    refine (cardNetworkWeight_le_of_strong_family ?_ ?_).trans (mul_le_mul' hmul le_rfl)
    · rintro _ ⟨n, rfl⟩ B hB f
      have heq : strongUniformBall B ((2 * ((n : ℝ) + 1))⁻¹) f =
          strongWhitneyBall B (twoPhiInv (cNat n)) f := by
        ext g; simp [cNat, twoPhiInv]
      rw [← heq]
      exact strongUniformBall_mem_nhds_tauBs X b hB (by positivity) f
    · intro U f hUo hfU
      obtain ⟨B, ε, hB, hε, hsub⟩ :=
        (mem_nhds_tauBs_iff X b f U).mp (@IsOpen.mem_nhds C(X, ℝ) (tauBs X b) f U hUo hfU)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨B, hB, cNat n, ⟨n, rfl⟩, 1, zero_lt_one, fun h ⟨δ, hδ_pos, _, hh⟩ ↦
        hsub (mem_strongUniformBall.mpr ⟨δ, hδ_pos, fun x hx ↦ ?_⟩)⟩
      have hlt : |f x - h x| < 1 / ((n : ℝ) + 1) := by simpa [cNat, one_div] using hh x hx
      exact hlt.trans hn
  · rw [Cardinal.mul_eq_max (aleph0_le_cardDensity _) (aleph0_le_bornologyNetworkWeight X b)]
    exact max_le (cardDensity_le_cardNetworkWeight _)
      (bornologyNetworkWeight_le_cardNetworkWeight_tauBs X b)

/-- Network weight of uniform convergence on `b`-bounded sets on a metric space `X` with a closed
bornology `b`: `nw(C(X), \tau_b) = d(C(X), \tau_b) \cdot nw(X, \mathcal{B})`. -/
theorem cardNetworkWeight_tauB (X : Type u) [MetricSpace X] (b : Bornology X)
    [@Bornology.IsClosedBornology X _ b] :
    cardNetworkWeight (tauB X b) = cardDensity (tauB X b) * bornologyNetworkWeight X b := by
  refine le_antisymm ?_ ?_
  · let cNat : ℕ → PosContinuousMap X :=
      fun n ↦ PosContinuousMap.const X (n + 1 : ℝ) (by positivity)
    let Φ : Set (PosContinuousMap X) := Set.range cNat
    have hΦ_le : max Cardinal.aleph0 #Φ ≤ cardDensity (tauB X b) :=
      max_le (aleph0_le_cardDensity _)
        ((mk_range_nat_le_aleph0 cNat).trans (aleph0_le_cardDensity _))
    have hmul : max Cardinal.aleph0 #Φ * cardDensity (tauB X b) ≤ cardDensity (tauB X b) := by
      rw [Cardinal.mul_eq_max (le_max_left _ _) (aleph0_le_cardDensity _)]
      exact max_le hΦ_le le_rfl
    refine (cardNetworkWeight_le_of_weak_family ?_ ?_).trans (mul_le_mul' hmul le_rfl)
    · rintro _ ⟨n, rfl⟩ B hB f
      have heq : uniformBall B ((2 * ((n : ℝ) + 1))⁻¹) f =
          whitneyBall B (twoPhiInv (cNat n)) f := by
        ext g; simp [cNat, twoPhiInv]
      rw [← heq]
      exact uniformBall_mem_nhds_tauB X b hB (by positivity) f
    · intro U f hUo hfU
      obtain ⟨B, ε, hB, hε, hsub⟩ :=
        (mem_nhds_tauB_iff X b f U).mp (@IsOpen.mem_nhds C(X, ℝ) (tauB X b) f U hUo hfU)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨B, PosContinuousMap.const X ε hε, hB,
        (uniformBall_eq_whitneyBall_const B hε f).symm.subset.trans hsub, fun _ ↦
          ⟨cNat n, ⟨n, rfl⟩, fun _ _ ↦ ?_⟩⟩
      simpa [cNat, one_div] using hn
  · rw [Cardinal.mul_eq_max (aleph0_le_cardDensity _) (aleph0_le_bornologyNetworkWeight X b)]
    exact max_le (cardDensity_le_cardNetworkWeight _)
      (bornologyNetworkWeight_le_cardNetworkWeight_tauB_of_normalSpace X b)

end NetworkWeight

/-! ### Niemytzky Plane Counterexample to Tychonoff Network Weight Equality -/

section NiemytzkyPlaneCounterexample
open Bornology TopologicalSpace

/-- On the separable Tychonoff space `NiemytzkyPlane` with the top bornology `⊤`, the network
weight of `(C(NiemytzkyPlane, ℝ), \tau_⊤^w)` is at most the continuum `\mathfrak{c}`. -/
theorem cardNetworkWeight_tauBw_niemytzkyPlane_le_continuum :
    cardNetworkWeight (tauBw TopologicalSpace.NiemytzkyPlane ⊤) ≤ Cardinal.continuum :=
  (cardNetworkWeight_le_max_aleph0_mk (tauBw TopologicalSpace.NiemytzkyPlane ⊤)).trans
    (max_le Cardinal.aleph0_le_continuum
      (TopologicalSpace.card_continuousMap_real_le_continuum TopologicalSpace.NiemytzkyPlane))

/-- On `NiemytzkyPlane` with the top bornology `⊤`, the bornology network weight satisfies
`2^{\mathfrak{c}} ≤ nw(NiemytzkyPlane, ⊤)` because the boundary axis is a closed discrete subset
of cardinality `\mathfrak{c}`. -/
theorem two_pow_continuum_le_bornologyNetworkWeight_niemytzkyPlane :
    (2 : Cardinal.{0}) ^ Cardinal.continuum ≤
      bornologyNetworkWeight TopologicalSpace.NiemytzkyPlane ⊤ := by
  obtain ⟨Λ, hΛ_net, hΛ_card⟩ :=
    exists_isBornologyNetwork_card_le TopologicalSpace.NiemytzkyPlane ⊤
  rw [isBornologyNetwork_iff] at hΛ_net
  let axisMap : ℝ → niemytzkyAxis := niemytzkyAxisEquivReal.symm
  let S_of : Set ℝ → Set niemytzkyAxis :=
    fun T ↦ insert (axisMap 0) ((fun x : ℝ ↦ axisMap (Real.exp x)) '' T)
  let B_of : Set ℝ → Set NiemytzkyPlane := fun T ↦ Subtype.val '' S_of T
  let U_of : Set ℝ → Set NiemytzkyPlane := fun T ↦ (Subtype.val '' (S_of T)ᶜ)ᶜ
  have himg_closed : ∀ K : Set niemytzkyAxis,
      IsClosed ((Subtype.val '' K) : Set NiemytzkyPlane) := fun K ↦ by
    obtain ⟨F, hF, rfl⟩ := isClosed_induced_iff.mp (isClosed_discrete K)
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact hF.inter isClosed_niemytzkyAxis
  have h_sep : ∀ T : Set ℝ, ∃ C ∈ Λ, B_of T ⊆ C ∧ C ⊆ U_of T := fun T ↦ by
    have hB_closed : IsClosed (B_of T) := himg_closed (S_of T)
    have hU_open : IsOpen (U_of T) := isOpen_compl_iff.mpr (himg_closed (S_of T)ᶜ)
    have hB_ne : (B_of T).Nonempty := ⟨(axisMap 0).1, axisMap 0, Set.mem_insert _ _, rfl⟩
    have hBU : closure (B_of T) ⊆ U_of T := by
      rw [hB_closed.closure_eq]
      rintro _ ⟨a, haS, rfl⟩ ⟨a', ha'S, heq⟩
      exact ha'S (Subtype.val_injective heq ▸ haS)
    obtain ⟨C, hCΛ, hcl_C, hC_U⟩ :=
      hΛ_net.2 (B_of T) hB_ne (Bornology.isBounded_top _) (U_of T) hU_open hBU
    exact ⟨C, hCΛ, subset_closure.trans hcl_C, hC_U⟩
  choose C_of hC_mem hB_sub hC_sub using h_sep
  let pick : Set ℝ → Λ := fun T ↦ ⟨C_of T, hC_mem T⟩
  have hmem_S : ∀ (T : Set ℝ) (x : ℝ), axisMap (Real.exp x) ∈ S_of T ↔ x ∈ T := fun T x ↦ by
    simp only [S_of, Set.mem_insert_iff, Set.mem_image]
    refine ⟨?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
    rintro (h0 | ⟨y, hy, hxy⟩)
    · exfalso; exact (Real.exp_pos x).ne' (niemytzkyAxisEquivReal.symm.injective h0)
    · exact Real.exp_injective (niemytzkyAxisEquivReal.symm.injective hxy) ▸ hy
  have hpick_inj : Function.Injective pick := by
    intro T₁ T₂ heq
    have hC_eq : C_of T₁ = C_of T₂ := congrArg Subtype.val heq
    ext x
    have h_imp : ∀ {A₁ A₂ : Set ℝ}, C_of A₁ = C_of A₂ → x ∈ A₁ → x ∈ A₂ := by
      intro A₁ A₂ hCe hxA₁
      have hpB : (axisMap (Real.exp x)).1 ∈ B_of A₁ :=
        ⟨axisMap (Real.exp x), (hmem_S A₁ x).mpr hxA₁, rfl⟩
      have hpU : (axisMap (Real.exp x)).1 ∈ U_of A₂ := hC_sub A₂ (hCe ▸ hB_sub A₁ hpB)
      have hinS : axisMap (Real.exp x) ∈ S_of A₂ := by
        by_contra hc
        exact hpU ⟨axisMap (Real.exp x), hc, rfl⟩
      exact (hmem_S A₂ x).mp hinS
    exact ⟨h_imp hC_eq, h_imp hC_eq.symm⟩
  calc (2 : Cardinal.{0}) ^ Cardinal.continuum
      = (2 : Cardinal.{0}) ^ #ℝ := by rw [Cardinal.mk_real]
    _ = #(Set ℝ) := (Cardinal.mk_set (α := ℝ)).symm
    _ ≤ #Λ := Cardinal.mk_le_of_injective hpick_inj
    _ ≤ bornologyNetworkWeight TopologicalSpace.NiemytzkyPlane ⊤ := hΛ_card

/-- On the Tychonoff space `NiemytzkyPlane` with the top bornology `⊤`, the inequality
`nw(X, \mathcal{B}) ≤ nw(C(X), \tau_{\mathcal{B}}^w)` is false. -/
theorem not_bornologyNetworkWeight_le_cardNetworkWeight_tauBw_niemytzkyPlane :
    ¬ (bornologyNetworkWeight TopologicalSpace.NiemytzkyPlane ⊤ ≤
        cardNetworkWeight (tauBw TopologicalSpace.NiemytzkyPlane ⊤)) := by
  intro hle
  have hlt : Cardinal.continuum < (2 : Cardinal.{0}) ^ Cardinal.continuum :=
    Cardinal.cantor Cardinal.continuum
  exact hlt.not_ge ((two_pow_continuum_le_bornologyNetworkWeight_niemytzkyPlane.trans hle).trans
    cardNetworkWeight_tauBw_niemytzkyPlane_le_continuum)

/-- On the Tychonoff space `NiemytzkyPlane` with the top bornology `⊤`, the product formula
`nw(C(X), \tau_{\mathcal{B}}^w) = dn_{\mathcal{B}}(X) \cdot d(C(X), \tau_{\mathcal{B}}^w) \cdot
nw(X, \mathcal{B})` does not hold. -/
theorem cardNetworkWeight_tauBw_ne_mul_niemytzkyPlane :
    cardNetworkWeight (tauBw TopologicalSpace.NiemytzkyPlane ⊤) ≠
      dominationNumber TopologicalSpace.NiemytzkyPlane ⊤ *
        cardDensity (tauBw TopologicalSpace.NiemytzkyPlane ⊤) *
        bornologyNetworkWeight TopologicalSpace.NiemytzkyPlane ⊤ := by
  intro heq
  apply not_bornologyNetworkWeight_le_cardNetworkWeight_tauBw_niemytzkyPlane
  rw [heq]
  have h1 : Cardinal.aleph0 ≤
      dominationNumber TopologicalSpace.NiemytzkyPlane ⊤ *
        cardDensity (tauBw TopologicalSpace.NiemytzkyPlane ⊤) := by
    rw [Cardinal.mul_eq_max (aleph0_le_dominationNumber _ _) (aleph0_le_cardDensity _)]
    exact le_max_of_le_left (aleph0_le_dominationNumber _ _)
  rw [Cardinal.mul_eq_max h1 (aleph0_le_bornologyNetworkWeight _ _)]
  exact le_max_right _ _

end NiemytzkyPlaneCounterexample

end Papers.arxiv_2202_02023

