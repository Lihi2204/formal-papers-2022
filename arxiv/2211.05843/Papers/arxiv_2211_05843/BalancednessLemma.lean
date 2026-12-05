module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bartl and Miklós Pintér,
   "The κ-core and the κ-balancedness of TU games", arXiv:2211.05843 (v1),
   https://arxiv.org/abs/2211.05843. Original paper copyright (c) 2022 David Bartl and
   Miklós Pintér, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2211_05843.CoreDefs

/-!
# Relating Schmeidler $\kappa$-Balancedness to Sign-Unrestricted Nets

This module formalizes Lemma 16 from Subsection 4.2 of David Bartl and Miklós
Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"* (`arXiv:2211.05843v1`),
proving that a TU game $v \in \mathcal{G}^{\mathcal{A}'}$ is Schmeidler $\kappa$-balanced if and
only if no right-directed net $(\lambda^j)_{j \in J} \subseteq \mathbb{R}_*^{(\mathcal{A}')}$ with
$A(\lambda^j) \xrightarrow{w} \chi_N$, $c(\lambda^j) \to z$, and
$\liminf_{j \in J} \lambda^j_N > -\infty$ achieves a limit $z > v(N)$. Consequently, full
$\kappa$-balancedness strictly strengthens Schmeidler $\kappa$-balancedness solely through nets
whose grand-coalition weights $(\lambda^j_N)_{j \in J}$ are unbounded below. We also derive the
single-vector algebraic specialization showing that Schmeidler balancedness is equivalent to
bounding $c(\lambda) \le v(N)$ across all exact balancing weights in
$\mathbb{R}_*^{(\mathcal{A}')}$.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `TUGame.schmeidlerKappaNetFiber`, `TUGame.boundedBelowGrandNetFiber`: the sets of real objective
  limits attained along weak-$\sigma(\Lambda(\mathcal{A}), \mathrm{ba}^\kappa(\mathcal{A}))$
  balancing nets in $\mathbb{R}_+^{(\mathcal{A}')}$ and in $\mathbb{R}_*^{(\mathcal{A}')}$ with
  $\liminf \lambda^j_N > -\infty$.
- `TUGame.mem_schmeidlerKappaNetFiber_iff`,
  `TUGame.sSup_schmeidlerKappaNetFiber_le_iff_isSchmeidlerKappaBalanced`: equivalence between the
  net supremum condition over $\mathbb{R}_+^{(\mathcal{A}')}$ and Schmeidler $\kappa$-balancedness.
- `TUGame.sSup_schmeidlerKappaNetFiber_le_iff_sSup_boundedBelowGrandNetFiber_le`,
  `TUGame.isSchmeidlerKappaBalanced_iff_forall_boundedBelowGrandNetFiber`: equivalence between
  Schmeidler $\kappa$-balancedness and bounded-below-grand-weight net balancedness.
- `TUGame.isSchmeidlerBalanced_iff_forall_starWeightCone`: exact-fiber specialization showing that
  Schmeidler balancedness is equivalent to $c(\lambda) \le v(N)$ for all
  $\lambda \in \mathbb{R}_*^{(\mathcal{A}')}$ with $A(\lambda) = \chi_N$.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, ):
  - Lines 557–634 (Lemma 16, ): `TUGame.schmeidlerKappaNetFiber`,
    `TUGame.boundedBelowGrandNetFiber`,
    `TUGame.sSup_schmeidlerKappaNetFiber_le_iff_sSup_boundedBelowGrandNetFiber_le`,
    `TUGame.isSchmeidlerKappaBalanced_iff_forall_boundedBelowGrandNetFiber`.
  - Lines 673–674 (constant-net specialization used in the finite-player reduction):
    `TUGame.isSchmeidlerBalanced_iff_forall_starWeightCone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

namespace TUGame

section BalancednessNetEquivalence

variable {N : Type u} {𝒜' : Set (Set N)}

/-- The set of real numbers `z` attained as $\lim_{i \in I} c(\lambda^i)$ along nonempty
right-directed nets $(\lambda^i)_{i \in I} \subseteq \mathbb{R}_+^{(\mathcal{A}')}$ satisfying
$A(\lambda^i) \xrightarrow{w} \chi_N$ with respect to $\mathrm{ba}^\kappa(\mathcal{A})$. -/
def schmeidlerKappaNetFiber (v : TUGame 𝒜') (κ : Cardinal.{v}) : Set ℝ :=
  {z : ℝ |
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
      (lam : I → (𝒜' →₀ ℝ)),
      (∀ i, 0 ≤ lam i) ∧
      Tendsto (fun i ↦ toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (coalitionalLinearMap 𝒜' (lam i))) atTop
        (𝓝 (toWeakDualPair
          (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'))) ∧
      Tendsto (fun i ↦ v.objectiveLinearMap (lam i)) atTop (𝓝 z)}

/-- Definitional unfolding of `TUGame.schmeidlerKappaNetFiber`. -/
lemma schmeidlerKappaNetFiber_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.schmeidlerKappaNetFiber κ =
      {z : ℝ |
        ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
          (lam : I → (𝒜' →₀ ℝ)),
          (∀ i, 0 ≤ lam i) ∧
          Tendsto (fun i ↦ toWeakDualPair
            (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
            (coalitionalLinearMap 𝒜' (lam i))) atTop
            (𝓝 (toWeakDualPair
              (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
              (grandIndicator 𝒜'))) ∧
          Tendsto (fun i ↦ v.objectiveLinearMap (lam i)) atTop (𝓝 z)} := by rfl

/-- The set of real numbers `z` attained as $\lim_{j \in J} c(\lambda^j)$ along nonempty
right-directed nets $(\lambda^j)_{j \in J} \subseteq \mathbb{R}_*^{(\mathcal{A}')}$ satisfying
$A(\lambda^j) \xrightarrow{w} \chi_N$ with respect to $\mathrm{ba}^\kappa(\mathcal{A})$ and
$\liminf_{j \in J} \lambda^j_N > -\infty$. -/
def boundedBelowGrandNetFiber (v : TUGame 𝒜') (κ : Cardinal.{v}) : Set ℝ :=
  {z : ℝ |
    ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
      (lam : J → (𝒜' →₀ ℝ)),
      (∀ j, lam j ∈ v.starWeightCone) ∧
      Tendsto (fun j ↦ toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (coalitionalLinearMap 𝒜' (lam j))) atTop
        (𝓝 (toWeakDualPair
          (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'))) ∧
      Tendsto (fun j ↦ v.objectiveLinearMap (lam j)) atTop (𝓝 z) ∧
      (⊥ : EReal) < Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop}

/-- Definitional unfolding of `TUGame.boundedBelowGrandNetFiber`. -/
lemma boundedBelowGrandNetFiber_def (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.boundedBelowGrandNetFiber κ =
      {z : ℝ |
        ∃ (J : Type u) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
          (lam : J → (𝒜' →₀ ℝ)),
          (∀ j, lam j ∈ v.starWeightCone) ∧
          Tendsto (fun j ↦ toWeakDualPair
            (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
            (coalitionalLinearMap 𝒜' (lam j))) atTop
            (𝓝 (toWeakDualPair
              (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
              (grandIndicator 𝒜'))) ∧
          Tendsto (fun j ↦ v.objectiveLinearMap (lam j)) atTop (𝓝 z) ∧
          (⊥ : EReal) < Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop} := by rfl

/-- `z ∈ v.schmeidlerKappaNetFiber κ` if and only if `(\chi_N, z) ∈ closure (v.posGameCone κ)`. -/
theorem mem_schmeidlerKappaNetFiber_iff (v : TUGame 𝒜') (κ : Cardinal.{v}) {z : ℝ} :
    z ∈ v.schmeidlerKappaNetFiber κ ↔
      (toWeakDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (grandIndicator 𝒜'), z) ∈ closure (v.posGameCone κ) := by
  rw [schmeidlerKappaNetFiber_def, v.posGameCone_def, mem_closure_primalCone_iff_exists_net]
  simp only [Set.mem_ofPred_eq, PointedCone.mem_positive]

/-- The extended-real supremum over `v.schmeidlerKappaNetFiber κ` is at most `v(N)` if and only if
`v` is Schmeidler $\kappa$-balanced. -/
theorem sSup_schmeidlerKappaNetFiber_le_iff_isSchmeidlerKappaBalanced
    (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    sSup ((fun z : ℝ ↦ (z : EReal)) '' v.schmeidlerKappaNetFiber κ) ≤ (v.grandValue : EReal) ↔
      v.IsSchmeidlerKappaBalanced κ := by
  rw [sSup_le_iff, isSchmeidlerKappaBalanced_iff]
  constructor
  · intro h z hz
    exact EReal.coe_le_coe_iff.mp
      (h (z : EReal) ⟨z, (v.mem_schmeidlerKappaNetFiber_iff κ).mpr hz, rfl⟩)
  · rintro h _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h z ((v.mem_schmeidlerKappaNetFiber_iff κ).mp hz))

/-- Inclusion `v.schmeidlerKappaNetFiber κ ⊆ v.boundedBelowGrandNetFiber κ`: every non-negative
balancing net belongs to `v.starWeightCone` and satisfies `0 ≤ liminf λ^i_N`. -/
theorem schmeidlerKappaNetFiber_subset_boundedBelowGrandNetFiber
    (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.schmeidlerKappaNetFiber κ ⊆ v.boundedBelowGrandNetFiber κ := by
  rw [schmeidlerKappaNetFiber_def, boundedBelowGrandNetFiber_def]
  rintro z ⟨I, instPre, instDir, instNe, lam, hnn, hA, hc⟩
  refine ⟨I, instPre, instDir, instNe, lam,
    fun i ↦ v.positive_le_starWeightCone ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr (hnn i)),
    hA, hc, ?_⟩
  have h0_le : (0 : EReal) ≤ Filter.liminf (fun i ↦ (lam i v.grandCoalition : EReal)) atTop := by
    rw [Filter.liminf_eq]
    exact le_sSup (Filter.Eventually.of_forall fun i ↦
      EReal.coe_nonneg.mpr (hnn i v.grandCoalition))
  exact EReal.bot_lt_zero.trans_le h0_le

/-- Erasing the grand-coalition coordinate and dividing by `1 - r` (`r ≤ 0`) maps any
`w ∈ v.starWeightCone` into the non-negative cone `0 ≤ barW` with exact linear combinations for
`coalitionalLinearMap` and `objectiveLinearMap`. -/
private noncomputable def eraseGrandNormalized (v : TUGame 𝒜') (r : ℝ) (w : 𝒜' →₀ ℝ) : 𝒜' →₀ ℝ :=
  (1 - r)⁻¹ • (w - Finsupp.single v.grandCoalition (w v.grandCoalition))

private lemma eraseGrandNormalized_nonneg {v : TUGame 𝒜'} {r : ℝ} (hr : r ≤ 0) {w : 𝒜' →₀ ℝ}
    (hw : w ∈ v.starWeightCone) : 0 ≤ eraseGrandNormalized v r w := by
  intro S
  simp only [eraseGrandNormalized, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  have hpos : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  by_cases hS : S = v.grandCoalition
  · subst hS
    simp
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hS), sub_zero]
    exact mul_nonneg hpos ((v.mem_starWeightCone_iff.mp hw) S hS)

private lemma coalitionalLinearMap_eraseGrandNormalized (v : TUGame 𝒜') (r : ℝ) (w : 𝒜' →₀ ℝ) :
    coalitionalLinearMap 𝒜' (eraseGrandNormalized v r w) =
      (1 - r)⁻¹ • (coalitionalLinearMap 𝒜' w - w v.grandCoalition • grandIndicator 𝒜') := by
  simp only [eraseGrandNormalized, map_smul, map_sub]
  congr 2
  rw [← Finsupp.smul_single_one v.grandCoalition (w v.grandCoalition), map_smul,
    v.coalitionalLinearMap_single_grandCoalition]

private lemma objectiveLinearMap_eraseGrandNormalized (v : TUGame 𝒜') (r : ℝ) (w : 𝒜' →₀ ℝ) :
    v.objectiveLinearMap (eraseGrandNormalized v r w) =
      (1 - r)⁻¹ * (v.objectiveLinearMap w - w v.grandCoalition * v.grandValue) := by
  simp only [eraseGrandNormalized, map_smul, map_sub, v.objectiveLinearMap_single, smul_eq_mul,
    ← v.grandValue_def]

/-- Cluster-point extraction at a finite `liminf`: if `Filter.liminf (fun j ↦ (u j : EReal)) atTop`
equals `(L : EReal)` on a nonempty directed preorder `J`, then for every `j₁ : J` and `n : ℕ` there
exists `j ≥ j₁` with `|u j - L| < 1 / (n + 1)`. -/
private lemma exists_ge_abs_sub_lt_of_liminf_eq_coe {J : Type u} [Preorder J]
    [IsDirected J (· ≤ ·)] [Nonempty J] {u : J → ℝ} {L : ℝ}
    (hL : Filter.liminf (fun j ↦ (u j : EReal)) atTop = (L : EReal)) (j₁ : J) (n : ℕ) :
    ∃ j : J, j₁ ≤ j ∧ |u j - L| < 1 / ((n : ℝ) + 1) := by
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := one_div_pos.mpr (by positivity)
  have hlow_lt : ((L - ε / 2 : ℝ) : EReal) <
      sSup {a : EReal | ∀ᶠ j in atTop, a ≤ (u j : EReal)} := by
    rw [← Filter.liminf_eq, hL]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨a, ha_ev, ha_gt⟩ := lt_sSup_iff.mp hlow_lt
  have hev_gt : ∀ᶠ j in atTop, L - ε < u j := by
    filter_upwards [ha_ev] with j hj
    have hlt : ((L - ε / 2 : ℝ) : EReal) < (u j : EReal) := ha_gt.trans_le hj
    linarith [EReal.coe_lt_coe_iff.mp hlt]
  obtain ⟨j₂, hj₂⟩ := Filter.eventually_atTop.mp hev_gt
  obtain ⟨j₃, hj₁₃, hj₂₃⟩ := directed_of (· ≤ ·) j₁ j₂
  have hex_up : ∃ j : J, j₃ ≤ j ∧ u j < L + ε / 2 := by
    by_contra! hall
    have hev_up : ∀ᶠ j in atTop, ((L + ε / 2 : ℝ) : EReal) ≤ (u j : EReal) :=
      Filter.eventually_atTop.mpr ⟨j₃, fun j hj ↦ EReal.coe_le_coe_iff.mpr (hall j hj)⟩
    have hle : ((L + ε / 2 : ℝ) : EReal) ≤ Filter.liminf (fun j ↦ (u j : EReal)) atTop := by
      rw [Filter.liminf_eq]
      exact le_sSup hev_up
    rw [hL] at hle
    linarith [EReal.coe_le_coe_iff.mp hle]
  obtain ⟨j, hj₃j, huj_up⟩ := hex_up
  refine ⟨j, hj₁₃.trans hj₃j, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [hj₂ j (hj₂₃.trans hj₃j)]
  · linarith

private lemma isDualPair_kappaDualSubmodule (κ : Cardinal.{v}) (𝒜' : Set (Set N)) :
    IsDualPair (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))) :=
  isDualPair_iff_separatingLeft.mpr
    (separatingLeft_kappaDualSubmodule κ isSetAlgebra_generateSetAlgebra)

private lemma mem_schmeidlerKappaNetFiber_of_liminf_eq_coe
    {v : TUGame 𝒜'} {κ : Cardinal.{v}} {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)]
    [Nonempty J] {lam : J → (𝒜' →₀ ℝ)} (hstar : ∀ j, lam j ∈ v.starWeightCone)
    (hA : Tendsto (fun j ↦ toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (coalitionalLinearMap 𝒜' (lam j))) atTop
      (𝓝 (toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (grandIndicator 𝒜'))))
    {z L : ℝ} (hc : Tendsto (fun j ↦ v.objectiveLinearMap (lam j)) atTop (𝓝 z))
    (hL : Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop = (L : EReal))
    (hL_nonpos : L ≤ 0) :
    (1 - L)⁻¹ * (z - L * v.grandValue) ∈ v.schmeidlerKappaNetFiber κ := by
  have h1L_pos : 0 < 1 - L := by linarith
  have hex_cl : ∀ (j₁ : J) (n : ℕ),
      ∃ j : J, j₁ ≤ j ∧ |lam j v.grandCoalition - L| < 1 / ((n : ℝ) + 1) :=
    exists_ge_abs_sub_lt_of_liminf_eq_coe hL
  let I : Type u := {p : J × ℕ // |lam p.1 v.grandCoalition - L| < 1 / ((p.2 : ℝ) + 1)}
  have instDirI : IsDirected I (· ≤ ·) := ⟨fun p q ↦ by
    obtain ⟨j₁, hpj₁, hqj₁⟩ := directed_of (· ≤ ·) p.1.1 q.1.1
    obtain ⟨j₂, hj₁₂, hj₂_lt⟩ := hex_cl j₁ (max p.1.2 q.1.2)
    exact ⟨⟨(j₂, max p.1.2 q.1.2), hj₂_lt⟩,
      ⟨hpj₁.trans hj₁₂, le_max_left _ _⟩, ⟨hqj₁.trans hj₁₂, le_max_right _ _⟩⟩⟩
  have instNeI : Nonempty I := by
    obtain ⟨j, -, hj⟩ := hex_cl (Classical.arbitrary J) 0
    exact ⟨⟨(j, 0), hj⟩⟩
  have hproj_atTop : Tendsto (fun p : I ↦ p.1.1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun j₁ ↦ by
      obtain ⟨j₂, hj₁₂, hj₂_lt⟩ := hex_cl j₁ 0
      exact Filter.eventually_atTop.mpr ⟨⟨(j₂, 0), hj₂_lt⟩, fun p hp ↦ hj₁₂.trans hp.1⟩
  have hgrand_lim : Tendsto (fun p : I ↦ lam p.1.1 v.grandCoalition) atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨j₂, -, hj₂_lt⟩ := hex_cl (Classical.arbitrary J) n
    refine Filter.eventually_atTop.mpr ⟨⟨(j₂, n), hj₂_lt⟩, fun p hp ↦ ?_⟩
    rw [Real.dist_eq]
    have hn_le : (n : ℝ) ≤ (p.1.2 : ℝ) := Nat.cast_le.mpr hp.2
    have hle_div : 1 / ((p.1.2 : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact p.2.trans_le (hle_div.trans hn.le)
  have hdp := isDualPair_kappaDualSubmodule κ 𝒜'
  have hA_eval := (tendsto_toWeakDualPair_iff_forall_mem hdp).mp hA
  rw [schmeidlerKappaNetFiber_def]
  refine ⟨I, inferInstance, instDirI, instNeI,
    fun p ↦ eraseGrandNormalized v L (lam p.1.1),
    fun p ↦ eraseGrandNormalized_nonneg hL_nonpos (hstar p.1.1), ?_, ?_⟩
  · rw [tendsto_toWeakDualPair_iff_forall_mem hdp]
    intro y hy
    have hy_sub := (hA_eval y hy).comp hproj_atTop
    have hfun_y : (fun p : I ↦ y (coalitionalLinearMap 𝒜' (eraseGrandNormalized v L (lam p.1.1)))) =
        fun p : I ↦ (1 - L)⁻¹ *
          (y (coalitionalLinearMap 𝒜' (lam p.1.1)) -
            lam p.1.1 v.grandCoalition * y (grandIndicator 𝒜')) := by
      ext p : 1
      rw [coalitionalLinearMap_eraseGrandNormalized, map_smul, map_sub, map_smul, smul_eq_mul,
        smul_eq_mul]
    rw [hfun_y]
    have hlim_y := (hy_sub.sub (hgrand_lim.mul_const (y (grandIndicator 𝒜')))).const_mul (1 - L)⁻¹
    have htarget : (1 - L)⁻¹ * (y (grandIndicator 𝒜') - L * y (grandIndicator 𝒜')) =
        y (grandIndicator 𝒜') := by
      have h1 : y (grandIndicator 𝒜') - L * y (grandIndicator 𝒜') =
          (1 - L) * y (grandIndicator 𝒜') := by ring
      rw [h1, ← mul_assoc, inv_mul_cancel₀ h1L_pos.ne', one_mul]
    rwa [htarget] at hlim_y
  · have hc_sub := hc.comp hproj_atTop
    have hfun_c : (fun p : I ↦ v.objectiveLinearMap (eraseGrandNormalized v L (lam p.1.1))) =
        fun p : I ↦ (1 - L)⁻¹ *
          (v.objectiveLinearMap (lam p.1.1) - lam p.1.1 v.grandCoalition * v.grandValue) := by
      ext p : 1
      exact objectiveLinearMap_eraseGrandNormalized v L (lam p.1.1)
    rw [hfun_c]
    exact (hc_sub.sub (hgrand_lim.mul_const v.grandValue)).const_mul (1 - L)⁻¹

/-- A TU game `v` is Schmeidler $\kappa$-balanced if and only if every real limit `z` attained
along a net in $\mathbb{R}_*^{(\mathcal{A}')}$ with $A(\lambda^j) \xrightarrow{w} \chi_N$,
$c(\lambda^j) \to z$, and $\liminf \lambda^j_N > -\infty$ satisfies `z ≤ v(N)`. -/
theorem isSchmeidlerKappaBalanced_iff_forall_boundedBelowGrandNetFiber
    (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    v.IsSchmeidlerKappaBalanced κ ↔ ∀ z ∈ v.boundedBelowGrandNetFiber κ, z ≤ v.grandValue := by
  rw [isSchmeidlerKappaBalanced_iff]
  constructor
  · intro hbal z hz
    by_contra! hz_gt
    rw [boundedBelowGrandNetFiber_def] at hz
    rcases hz with ⟨J, instPreJ, instDirJ, instNeJ, lam, hstar, hA, hc, hliminf⟩
    by_cases hL_pos : (0 : EReal) < Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop
    · rw [Filter.liminf_eq] at hL_pos
      obtain ⟨a, ha_ev, ha_pos⟩ := lt_sSup_iff.mp hL_pos
      have hev_nn : ∀ᶠ j in atTop, 0 ≤ lam j v.grandCoalition := by
        filter_upwards [ha_ev] with j hj
        exact EReal.coe_nonneg.mp (ha_pos.le.trans hj)
      obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hev_nn
      let I : Type u := {j : J // j₀ ≤ j}
      have instDirI : IsDirected I (· ≤ ·) := ⟨fun a b ↦
        let ⟨k, hak, hbk⟩ := directed_of (· ≤ ·) a.1 b.1
        ⟨⟨k, a.2.trans hak⟩, hak, hbk⟩⟩
      have instNeI : Nonempty I := ⟨⟨j₀, le_rfl⟩⟩
      have hsub_atTop : Tendsto (Subtype.val : I → J) atTop atTop :=
        Filter.tendsto_atTop.mpr fun j₁ ↦ by
          obtain ⟨k, hj₀k, hj₁k⟩ := directed_of (· ≤ ·) j₀ j₁
          exact Filter.eventually_atTop.mpr ⟨⟨k, hj₀k⟩, fun i hik ↦ hj₁k.trans hik⟩
      have hz_mem : z ∈ v.schmeidlerKappaNetFiber κ := by
        rw [schmeidlerKappaNetFiber_def]
        refine ⟨I, inferInstance, instDirI, instNeI, fun i ↦ lam i.1, fun i S ↦ ?_,
          hA.comp hsub_atTop, hc.comp hsub_atTop⟩
        by_cases hS : S = v.grandCoalition
        · subst hS; exact hj₀ i.1 i.2
        · exact (v.mem_starWeightCone_iff.mp (hstar i.1)) S hS
      linarith [hbal z ((v.mem_schmeidlerKappaNetFiber_iff κ).mp hz_mem)]
    · push Not at hL_pos
      have hne_bot : Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop ≠ ⊥ :=
        hliminf.ne'
      have hne_top : Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop ≠ ⊤ :=
        (hL_pos.trans_lt EReal.zero_lt_top).ne
      set L_e := Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop with hLe_def
      have hL_coe : (L_e.toReal : EReal) = L_e := EReal.coe_toReal hne_top hne_bot
      have hL_nonpos : L_e.toReal ≤ 0 := EReal.coe_le_coe_iff.mp (hL_coe ▸ hL_pos)
      have h1L_pos : 0 < 1 - L_e.toReal := by linarith
      have hz_bar_mem := mem_schmeidlerKappaNetFiber_of_liminf_eq_coe hstar hA hc
        (hLe_def.symm.trans hL_coe.symm) hL_nonpos
      have hle := hbal _ ((v.mem_schmeidlerKappaNetFiber_iff κ).mp hz_bar_mem)
      have hmul := mul_le_mul_of_nonneg_left hle h1L_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ h1L_pos.ne', one_mul] at hmul
      linarith
  · intro h z hz
    exact h z (v.schmeidlerKappaNetFiber_subset_boundedBelowGrandNetFiber κ
      ((v.mem_schmeidlerKappaNetFiber_iff κ).mpr hz))

/-- Extended-real supremum equivalence between non-negative balancing nets and sign-unrestricted
grand-coalition balancing nets bounded below at `N`:
$$\sup_{A(\lambda^i) \xrightarrow{w} \chi_N,\ \lambda^i \ge 0} z \le v(N) \iff
\sup_{A(\lambda^j) \xrightarrow{w} \chi_N,\ \lambda^j \in \mathbb{R}_*^{(\mathcal{A}')},\
\liminf \lambda^j_N > -\infty} z \le v(N).$$ -/
theorem sSup_schmeidlerKappaNetFiber_le_iff_sSup_boundedBelowGrandNetFiber_le
    (v : TUGame 𝒜') (κ : Cardinal.{v}) :
    sSup ((fun z : ℝ ↦ (z : EReal)) '' v.schmeidlerKappaNetFiber κ) ≤ (v.grandValue : EReal) ↔
      sSup ((fun z : ℝ ↦ (z : EReal)) '' v.boundedBelowGrandNetFiber κ) ≤
        (v.grandValue : EReal) := by
  rw [v.sSup_schmeidlerKappaNetFiber_le_iff_isSchmeidlerKappaBalanced κ,
    v.isSchmeidlerKappaBalanced_iff_forall_boundedBelowGrandNetFiber κ, sSup_le_iff]
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h z hz)
  · intro h z hz
    exact EReal.coe_le_coe_iff.mp (h (z : EReal) ⟨z, hz, rfl⟩)

/-- Exact-fiber algebraic specialization: a game `v` is Schmeidler balanced if and only if
`v.objectiveLinearMap w ≤ v(N)` holds for every sign-unrestricted-grand-coalition weight
`w ∈ v.starWeightCone` satisfying `coalitionalLinearMap 𝒜' w = grandIndicator 𝒜'`. -/
theorem isSchmeidlerBalanced_iff_forall_starWeightCone (v : TUGame 𝒜') :
    v.IsSchmeidlerBalanced ↔
      ∀ w ∈ v.starWeightCone, coalitionalLinearMap 𝒜' w = grandIndicator 𝒜' →
        v.objectiveLinearMap w ≤ v.grandValue := by
  rw [isSchmeidlerBalanced_iff]
  constructor
  · intro h w hw hAw
    by_cases hwN : 0 ≤ w v.grandCoalition
    · refine h w (fun S ↦ ?_) hAw
      by_cases hS : S = v.grandCoalition
      · subst hS; exact hwN
      · exact (v.mem_starWeightCone_iff.mp hw) S hS
    · push Not at hwN
      let r : ℝ := w v.grandCoalition
      have hr_le : r ≤ 0 := hwN.le
      have h1r_pos : 0 < 1 - r := by linarith
      let barW := eraseGrandNormalized v r w
      have hbar_nn : 0 ≤ barW := eraseGrandNormalized_nonneg hr_le hw
      have hbar_A : coalitionalLinearMap 𝒜' barW = grandIndicator 𝒜' := by
        dsimp only [barW]
        rw [coalitionalLinearMap_eraseGrandNormalized, hAw]
        have hsub_eq : grandIndicator 𝒜' - r • grandIndicator 𝒜' =
            (1 - r) • grandIndicator 𝒜' := by
          rw [sub_smul, one_smul]
        change (1 - r)⁻¹ • (grandIndicator 𝒜' - r • grandIndicator 𝒜') = grandIndicator 𝒜'
        rw [hsub_eq, smul_smul, inv_mul_cancel₀ h1r_pos.ne', one_smul]
      have hle := h barW hbar_nn hbar_A
      dsimp only [barW] at hle
      rw [objectiveLinearMap_eraseGrandNormalized] at hle
      have hmul := mul_le_mul_of_nonneg_left hle h1r_pos.le
      change (1 - r) * ((1 - r)⁻¹ * (v.objectiveLinearMap w - r * v.grandValue)) ≤
        (1 - r) * v.grandValue at hmul
      rw [← mul_assoc, mul_inv_cancel₀ h1r_pos.ne', one_mul] at hmul
      linarith
  · intro h w hw hAw
    exact h w (v.positive_le_starWeightCone ((PointedCone.mem_positive ℝ (𝒜' →₀ ℝ)).mpr hw)) hAw

end BalancednessNetEquivalence

end TUGame

end Papers.arxiv_2211_05843
