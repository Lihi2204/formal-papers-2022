module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v1),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.SetTheory.Cardinal.WeakPower
public import PaperLib.Topology.Compactness.PCompact
public import Mathlib.Analysis.Real.Pi.Irrational
public import Papers.arxiv_2210_08688.UltrapowerPLim

import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Cardinal Regularity, Torus Separation, Countably Compact Powers, and Tuple Enumerations

This module develops the cardinal-arithmetic, topological, and transfinite-enumeration foundations
for constructing torsion-free countably compact group topologies on subgroups of
$\mathbb{T}^{2^{\mathfrak{c}}}$ answering Comfort's question on powers:

- Regularity of $2^{\mathfrak{c}}$ and weak self-exponentiation
  $(2^{\mathfrak{c}})^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ under the hypothesis
  $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$
  (`isRegular_two_pow_continuum_of_two_powerlt`,
  `powerlt_self_two_pow_continuum_of_two_powerlt`), consistency with
  $2^{\mathfrak{c}} = \mathfrak{c}^+$ (`two_powerlt_two_pow_continuum_of_succ`), and strict
  boundedness and union-cardinality lemmas on initial-ordinal subtypes
  $\{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$.
- Nonvanishing of nonzero integer multiples of $[\pi] \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$
  (`zsmul_pi_coe_unitAddCircle_ne_zero`, `pi_coe_unitAddCircle_ne_zero`,
  `neg_pi_coe_unitAddCircle_ne_zero`) and coordinatewise separation from cluster points and
  free-ultrafilter limits in $\mathbb{T}^\iota$
  (`not_mapClusterPt_of_eventually_coord_ne`, `not_tendsto_isFree_of_eventually_coord_ne`).
- Reduction of countable compactness to injective sequences
  (`countablyCompactSpace_of_injective_seq_clusterPt`,
  `countablyCompactSpace_iff_injective_seq_clusterPt`) and monotonicity of countable compactness of
  Cartesian powers $G^\gamma$ in the index cardinality (`countablyCompactSpace_pi_of_card_le`,
  `countablyCompactSpace_pi_of_isEmpty`).
- Packaging of bounded-support injective sequences of $\gamma$-tuples in
  $\mathbb{Q}^{((2^{\mathfrak{c}}).\mathrm{ord})}$ (`BoundedTupleSeq`) and construction of a
  $2^{\mathfrak{c}}$-repeated transfinite enumeration over
  $[\omega, (2^{\mathfrak{c}}).\mathrm{ord})$ with support strictly below each stage ordinal
  (`exists_two_pow_c_repeated_enumeration`).
- Verification of the boundary degeneracy of literal index ranges $[\omega, \alpha)$ and pairs of
  limit ordinals $\beta_1 < \beta_2 < \alpha$ when $\alpha = \aleph_0$
  (`counterexample_lemaalpha_aleph0`).

## Main declarations

- `Papers.arxiv_2210_08688.aleph0_lt_two_pow_continuum`,
  `Papers.arxiv_2210_08688.isRegular_two_pow_continuum_of_two_powerlt`,
  `Papers.arxiv_2210_08688.powerlt_self_two_pow_continuum_of_two_powerlt`,
  `Papers.arxiv_2210_08688.two_powerlt_two_pow_continuum_of_succ`,
  `Papers.arxiv_2210_08688.omega0_lt_two_pow_continuum_ord`,
  `Papers.arxiv_2210_08688.add_natCast_lt_ord`,
  `Papers.arxiv_2210_08688.add_omega0_lt_ord`,
  `Papers.arxiv_2210_08688.exists_strict_upper_bound_ord_ge`,
  `Papers.arxiv_2210_08688.exists_strict_upper_bound_ord`,
  `Papers.arxiv_2210_08688.card_iUnion_lt_ord_of_isRegular`,
  `Papers.arxiv_2210_08688.exists_mem_chain_of_subset_iUnion_of_card_lt`,
  `Papers.arxiv_2210_08688.exists_subset_Ici_ord_equiv`
- `Papers.arxiv_2210_08688.zsmul_pi_coe_unitAddCircle_ne_zero`,
  `Papers.arxiv_2210_08688.pi_coe_unitAddCircle_ne_zero`,
  `Papers.arxiv_2210_08688.neg_pi_coe_unitAddCircle_ne_zero`,
  `Papers.arxiv_2210_08688.not_mapClusterPt_of_eventually_coord_ne`,
  `Papers.arxiv_2210_08688.not_tendsto_isFree_of_eventually_coord_ne`
- `Papers.arxiv_2210_08688.countablyCompactSpace_of_injective_seq_clusterPt`,
  `Papers.arxiv_2210_08688.countablyCompactSpace_iff_injective_seq_clusterPt`,
  `Papers.arxiv_2210_08688.countablyCompactSpace_pi_of_isEmpty`,
  `Papers.arxiv_2210_08688.countablyCompactSpace_pi_of_card_le`
- `Papers.arxiv_2210_08688.BoundedTupleSeq`,
  `Papers.arxiv_2210_08688.mk_boundedTupleSeq_le_two_pow_continuum`,
  `Papers.arxiv_2210_08688.exists_two_pow_c_repeated_enumeration`
- `Papers.arxiv_2210_08688.counterexample_lemaalpha_aleph0`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 4:
  - Standing cardinal hypothesis $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, regularity of
    $2^{\mathfrak{c}}$, and transfinite support boundedness in `\label{Prop2c}`,
    `\label{Lemaalpha}` ->
    `Papers.arxiv_2210_08688.isRegular_two_pow_continuum_of_two_powerlt`,
    `Papers.arxiv_2210_08688.powerlt_self_two_pow_continuum_of_two_powerlt`,
    `Papers.arxiv_2210_08688.exists_strict_upper_bound_ord_ge`,
    `Papers.arxiv_2210_08688.card_iUnion_lt_ord_of_isRegular`,
    `Papers.arxiv_2210_08688.exists_two_pow_c_repeated_enumeration`
  - Torus element $[\pi] \in \mathbb{T}$ separation and power countable-compactness reductions in
    `\label{Prop2c}`, and the final
    theorem of Section 4.2 ->
    `Papers.arxiv_2210_08688.pi_coe_unitAddCircle_ne_zero`,
    `Papers.arxiv_2210_08688.not_mapClusterPt_of_eventually_coord_ne`,
    `Papers.arxiv_2210_08688.countablyCompactSpace_of_injective_seq_clusterPt`,
    `Papers.arxiv_2210_08688.countablyCompactSpace_pi_of_card_le`

## Formalization Notes

- In `main.tex` (`arXiv:2210.08688v1`), Section 4.2, Proposition and Lemma are stated for every
  infinite cardinal
  $\alpha < 2^{\mathfrak{c}}$, indexing tuple lengths over $\gamma \in [\omega, \alpha)$ and
  defining $P_\xi$ in item (i) of `\label{Lemaalpha}` via pairs of distinct limit ordinals
  $\beta_1 < \beta_2 < \alpha$. When $\alpha = \aleph_0$ ($\alpha.\mathrm{ord} = \omega$), the
  interval $[\omega, \omega)$ is empty (leaving no non-repeating sequence choices for item (iii) of
  `\label{Lemaalpha}`) and there do not exist two limit ordinals (nor even two prelimit ordinals)
  $\beta_1 < \beta_2 < \omega$, forcing the literal formula for $P_\xi$ to be empty at every stage;
  see `Papers.arxiv_2210_08688.counterexample_lemaalpha_aleph0`. Allowing positive tuple lengths
  $1 \le \gamma < \alpha.\mathrm{ord}$ in `BoundedTupleSeq` (`1 ∈ Γ`) covers finite powers at
  $\alpha = \aleph_0$ uniformly alongside uncountable $\alpha < 2^{\mathfrak{c}}$.
-/

public section

open Filter Function Set Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

/-! ### Cardinal Arithmetic, Regularity of $2^{\mathfrak{c}}$, and Ordinal Boundedness -/

section CardinalRegularityAndOrdinals

universe u

private lemma continuum_lt_two_pow_continuum :
    Cardinal.continuum < (2 : Cardinal.{0}) ^ Cardinal.continuum :=
  Cardinal.cantor Cardinal.continuum

/-- The cardinal $2^{\mathfrak{c}}$ is uncountable ($\aleph_0 < 2^{\mathfrak{c}}$). -/
theorem aleph0_lt_two_pow_continuum :
    (ℵ₀ : Cardinal.{0}) < (2 : Cardinal.{0}) ^ Cardinal.continuum :=
  Cardinal.aleph0_lt_continuum.trans continuum_lt_two_pow_continuum

/-- For any infinite cardinal $\kappa \ge \aleph_0$, if $2^{< 2^\kappa} = 2^\kappa$, then
$2^\kappa$ is a regular cardinal. -/
theorem isRegular_two_pow_of_two_powerlt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcard : (2 : Cardinal.{u}) ^< ((2 : Cardinal.{u}) ^ κ) = (2 : Cardinal.{u}) ^ κ) :
    ((2 : Cardinal.{u}) ^ κ).IsRegular := by
  let μ : Cardinal.{u} := (2 : Cardinal.{u}) ^ κ
  have hμ_inf : ℵ₀ ≤ μ := hκ.trans (Cardinal.cantor κ).le
  rcases Cardinal.isRegular_or_isSingular hμ_inf with hreg | hsing
  · exact hreg
  · exfalso
    have hcof_gt : κ < μ.ord.cof := Cardinal.lt_cof_ord_power hκ Cardinal.one_lt_two
    have hle_pow : μ ≤ (2 : Cardinal.{u}) ^ μ.ord.cof :=
      Cardinal.power_le_power_left (two_ne_zero : (2 : Cardinal.{u}) ≠ 0) hcof_gt.le
    have hlt_pow : μ < (2 : Cardinal.{u}) ^ μ.ord.cof :=
      hsing.lt_two_power_cof_ord_of_le hle_pow
    have hpow_le : (2 : Cardinal.{u}) ^ μ.ord.cof ≤ μ :=
      (Cardinal.le_powerlt 2 hsing.cof_ord_lt).trans_eq hcard
    exact hlt_pow.not_ge hpow_le

/-- Under the cardinal arithmetic hypothesis $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, the
cardinal $2^{\mathfrak{c}}$ is regular. -/
theorem isRegular_two_pow_continuum_of_two_powerlt
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum) :
    ((2 : Cardinal.{0}) ^ Cardinal.continuum).IsRegular :=
  isRegular_two_pow_of_two_powerlt Cardinal.aleph0_lt_continuum.le hcard

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, weak self-exponentiation satisfies
$(2^{\mathfrak{c}})^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$. -/
theorem powerlt_self_two_pow_continuum_of_two_powerlt
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum) :
    ((2 : Cardinal.{0}) ^ Cardinal.continuum) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum := by
  have hreg := isRegular_two_pow_continuum_of_two_powerlt hcard
  rw [hreg.powerlt_self_eq_two_powerlt aleph0_lt_two_pow_continuum, hcard]

/-- Whenever $2^{\mathfrak{c}} = \mathfrak{c}^+$, the weak-power identity
$2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ holds unconditionally. -/
theorem two_powerlt_two_pow_continuum_of_succ
    (hsucc : (2 : Cardinal.{0}) ^ Cardinal.continuum = Order.succ Cardinal.continuum) :
    (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum := by
  conv_lhs => rw [hsucc]
  exact Cardinal.two_powerlt_succ Cardinal.continuum

/-- Lifting $2^{< \mu} = \mu$ to the next universe level yields
$2^{< \mathrm{lift}\,\mu} = \mathrm{lift}\,\mu$. -/
theorem two_powerlt_lift_eq_of_two_powerlt {μ : Cardinal.{u}}
    (hcard : (2 : Cardinal.{u}) ^< μ = μ) :
    (2 : Cardinal.{u + 1}) ^< Cardinal.lift.{u + 1} μ = Cardinal.lift.{u + 1} μ := by
  refine le_antisymm (Cardinal.powerlt_le.mpr fun ν hν ↦ ?_)
    (Cardinal.self_le_two_powerlt (Cardinal.lift.{u + 1} μ))
  obtain ⟨ν₀, rfl⟩ := Cardinal.mem_range_lift_of_le hν.le
  have hν₀ : ν₀ < μ := Cardinal.lift_lt.mp hν
  have hle : (2 : Cardinal.{u}) ^ ν₀ ≤ μ := (Cardinal.le_powerlt 2 hν₀).trans_eq hcard
  have hpow : (2 : Cardinal.{u + 1}) ^ Cardinal.lift.{u + 1} ν₀ =
      Cardinal.lift.{u + 1} ((2 : Cardinal.{u}) ^ ν₀) := by
    simp
  rw [hpow, Cardinal.lift_le]
  exact hle

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, the lifted cardinal
$M = \mathrm{lift}(2^{\mathfrak{c}}) : \mathrm{Cardinal}.\{1\}$ satisfies $M^{< M} = M$. -/
theorem powerlt_self_lift_two_pow_continuum_of_two_powerlt
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum) :
    (Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ^<
        (Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) =
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  have hreg : (Cardinal.lift.{1} μ).IsRegular :=
    (isRegular_two_pow_continuum_of_two_powerlt hcard).lift
  have h0 : (ℵ₀ : Cardinal.{1}) < Cardinal.lift.{1} μ := by
    have hlt : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} μ :=
      Cardinal.lift_lt.mpr aleph0_lt_two_pow_continuum
    rwa [Cardinal.lift_aleph0] at hlt
  rw [hreg.powerlt_self_eq_two_powerlt h0]
  exact two_powerlt_lift_eq_of_two_powerlt hcard

private lemma omega0_lt_ord_of_aleph0_lt {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) :
    Ordinal.omega0 < μ.ord := by
  rwa [Cardinal.lt_ord, Ordinal.card_omega0]

/-- The first infinite ordinal $\omega$ is strictly less than $(2^{\mathfrak{c}}).\mathrm{ord}$. -/
theorem omega0_lt_two_pow_continuum_ord :
    Ordinal.omega0 < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord :=
  omega0_lt_ord_of_aleph0_lt aleph0_lt_two_pow_continuum

/-- For any infinite cardinal $\alpha \ge \aleph_0$, ordinal $\beta < \alpha.\mathrm{ord}$, and
natural number $n$, we have $\beta + n < \alpha.\mathrm{ord}$. -/
theorem add_natCast_lt_ord {α : Cardinal.{u}} (hα : ℵ₀ ≤ α) {β : Ordinal.{u}}
    (hβ : β < α.ord) (n : ℕ) : β + (n : Ordinal.{u}) < α.ord := by
  have hn : (n : Ordinal.{u}) < α.ord :=
    (Ordinal.natCast_lt_omega0 n).trans_le (Cardinal.omega0_le_ord.mpr hα)
  exact Ordinal.isPrincipal_add_ord hα hβ hn

/-- For any uncountable cardinal $\mu > \aleph_0$ and ordinal $\delta < \mu.\mathrm{ord}$, we have
$\delta + \omega < \mu.\mathrm{ord}$. -/
theorem add_omega0_lt_ord {μ : Cardinal.{u}} (hμ : ℵ₀ < μ) {δ : Ordinal.{u}}
    (hδ : δ < μ.ord) : δ + Ordinal.omega0 < μ.ord :=
  Ordinal.isPrincipal_add_ord hμ.le hδ (omega0_lt_ord_of_aleph0_lt hμ)

/-- The initial-segment subtype $\{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$ has
cardinality $\mathrm{lift}\,\mu$. -/
theorem mk_Iio_ord_eq_lift (μ : Cardinal.{u}) :
    #{ξ : Ordinal.{u} // ξ < μ.ord} = Cardinal.lift.{u + 1} μ := by
  change #(Set.Iio μ.ord) = Cardinal.lift.{u + 1} μ
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]

/-- For every ordinal $\xi < \mu.\mathrm{ord}$, the initial segment $\{\eta // \eta < \xi\}$ has
cardinality strictly less than $\mathrm{lift}\,\mu$. -/
theorem mk_Iio_lt_lift_of_lt_ord {μ : Cardinal.{u}} {ξ : Ordinal.{u}} (hξ : ξ < μ.ord) :
    #{η : Ordinal.{u} // η < ξ} < Cardinal.lift.{u + 1} μ := by
  change #(Set.Iio ξ) < Cardinal.lift.{u + 1} μ
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lt]
  exact Cardinal.lt_ord.mp hξ

/-- On $\{\theta : \mathrm{Ordinal} // \theta < \mu.\mathrm{ord}\}$, the strict initial segment
below any element $\xi$ has cardinality strictly less than $\mathrm{lift}\,\mu$. -/
theorem mk_subtype_lt_lift_of_lt_ord {μ : Cardinal.{u}}
    (ξ : {θ : Ordinal.{u} // θ < μ.ord}) :
    #{η : {θ : Ordinal.{u} // θ < μ.ord} // η < ξ} < Cardinal.lift.{u + 1} μ := by
  let e : {η : {θ : Ordinal.{u} // θ < μ.ord} // η < ξ} ≃ {η : Ordinal.{u} // η < ξ.1} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.trans ξ.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr e]
  exact mk_Iio_lt_lift_of_lt_ord ξ.2

/-- When $\mu$ is a regular cardinal, any subset $S$ of
$\{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$ of cardinality strictly less than
$\mathrm{lift}\,\mu$ admits a strict upper bound $\delta \ge \mathrm{base}$ below
$\mu.\mathrm{ord}$. -/
theorem exists_strict_upper_bound_ord_ge {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    (S : Set {ξ : Ordinal.{u} // ξ < μ.ord}) (hS : #S < Cardinal.lift.{u + 1} μ)
    (base : {ξ : Ordinal.{u} // ξ < μ.ord}) :
    ∃ δ : {ξ : Ordinal.{u} // ξ < μ.ord}, base ≤ δ ∧ ∀ x ∈ S, x < δ := by
  let s : Set Ordinal.{u} := insert base.1 (Subtype.val '' S)
  have hs_lt_ord : ∀ i ∈ s, i < μ.ord := by
    rintro i (rfl | ⟨x, -, rfl⟩)
    · exact base.2
    · exact x.2
  have hM_inf : (ℵ₀ : Cardinal.{u + 1}) ≤ Cardinal.lift.{u + 1} μ :=
    Cardinal.aleph0_le_lift.mpr hμ.aleph0_le
  have himg_lt : #(Subtype.val '' S) < Cardinal.lift.{u + 1} μ :=
    Cardinal.mk_image_le.trans_lt hS
  have hs_card : #s < (Ordinal.lift.{u + 1} μ.ord).cof := by
    rw [← Ordinal.lift_cof, hμ.cof_ord]
    calc #s ≤ #(Subtype.val '' S) + 1 := Cardinal.mk_insert_le
      _ < Cardinal.lift.{u + 1} μ :=
        Cardinal.add_lt_of_lt hM_inf himg_lt (Cardinal.one_lt_aleph0.trans_le hM_inf)
  have hd_lt : sSup ((· + 1) '' s) < μ.ord :=
    Ordinal.sSup_add_one_lt_of_lt_cof hs_card hs_lt_ord
  have hbdd : BddAbove ((· + 1) '' s) := by
    refine ⟨μ.ord, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact ((Cardinal.isSuccLimit_ord hμ.aleph0_le).add_one_lt (hs_lt_ord i hi)).le
  have hlt_sup : ∀ i ∈ s, i < sSup ((· + 1) '' s) := fun i hi ↦ by
    have hlt1 : i < i + 1 := Order.succ_eq_add_one i ▸ Order.lt_succ i
    exact hlt1.trans_le (le_csSup hbdd ⟨i, hi, rfl⟩)
  refine ⟨⟨sSup ((· + 1) '' s), hd_lt⟩, ?_, ?_⟩
  · exact (hlt_sup base.1 (Set.mem_insert _ _)).le
  · intro x hx
    exact hlt_sup x.1 (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)

/-- When $\mu$ is regular, every subset $S$ of
$\{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$ with $\#S < \mathrm{lift}\,\mu$ is bounded
strictly below $\mu.\mathrm{ord}$. -/
theorem exists_strict_upper_bound_ord {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    (S : Set {ξ : Ordinal.{u} // ξ < μ.ord}) (hS : #S < Cardinal.lift.{u + 1} μ) :
    ∃ δ : {ξ : Ordinal.{u} // ξ < μ.ord}, ∀ x ∈ S, x < δ := by
  obtain ⟨δ, -, hδ⟩ := exists_strict_upper_bound_ord_ge hμ S hS ⟨0, hμ.ord_pos⟩
  exact ⟨δ, hδ⟩

/-- When $\mu > \aleph_0$ is regular, every subset $S$ of
$\{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$ with $\#S < \mathrm{lift}\,\mu$ admits a
strict upper bound $\delta \ge \mathrm{base}$ satisfying $\delta + \omega < \mu.\mathrm{ord}$. -/
theorem exists_strict_upper_bound_ord_add_omega0 {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    (h0 : ℵ₀ < μ) (S : Set {ξ : Ordinal.{u} // ξ < μ.ord})
    (hS : #S < Cardinal.lift.{u + 1} μ) (base : {ξ : Ordinal.{u} // ξ < μ.ord}) :
    ∃ δ : {ξ : Ordinal.{u} // ξ < μ.ord},
      base ≤ δ ∧ (∀ x ∈ S, x < δ) ∧ δ.1 + Ordinal.omega0 < μ.ord := by
  obtain ⟨δ, hbase, hδ⟩ := exists_strict_upper_bound_ord_ge hμ S hS base
  exact ⟨δ, hbase, hδ, add_omega0_lt_ord h0 δ.2⟩

/-- When $\mu$ is regular and $\xi < \mu.\mathrm{ord}$, any family
$F : \{\eta // \eta < \xi\} \to \mathrm{Set}\,\alpha$ of sets each of cardinality strictly below
$\mathrm{lift}\,\mu$ has union of cardinality strictly below $\mathrm{lift}\,\mu$. -/
theorem card_iUnion_lt_ord_of_isRegular {μ : Cardinal.{u}} {α : Type (u + 1)}
    (hμ : μ.IsRegular) {ξ : Ordinal.{u}} (hξ : ξ < μ.ord)
    (F : {η : Ordinal.{u} // η < ξ} → Set α)
    (hF : ∀ i, #(F i) < Cardinal.lift.{u + 1} μ) :
    #(⋃ i, F i) < Cardinal.lift.{u + 1} μ :=
  (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hμ.lift
    (mk_Iio_lt_lift_of_lt_ord hξ)).mpr hF

/-- If $J$ is a monotone chain of subsets indexed by
$\{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$ for a regular cardinal $\mu$, then any
subset $S \subseteq \bigcup_\xi J_\xi$ with $\#S < \mathrm{lift}\,\mu$ is contained in a single
stage $J_\delta$. -/
theorem exists_mem_chain_of_subset_iUnion_of_card_lt {μ : Cardinal.{u}} {α : Type (u + 1)}
    (hμ : μ.IsRegular) {J : {ξ : Ordinal.{u} // ξ < μ.ord} → Set α} (hmono : Monotone J)
    {S : Set α} (hsub : S ⊆ ⋃ ξ, J ξ) (hS : #S < Cardinal.lift.{u + 1} μ) :
    ∃ δ : {ξ : Ordinal.{u} // ξ < μ.ord}, S ⊆ J δ := by
  have hex : ∀ x : S, ∃ ξ : {ξ : Ordinal.{u} // ξ < μ.ord}, x.1 ∈ J ξ := fun x ↦
    Set.mem_iUnion.mp (hsub x.2)
  choose ξOf hξOf using hex
  have hrange : #(Set.range ξOf) < Cardinal.lift.{u + 1} μ :=
    Cardinal.mk_range_le.trans_lt hS
  obtain ⟨δ, hδ⟩ := exists_strict_upper_bound_ord hμ (Set.range ξOf) hrange
  refine ⟨δ, fun x hx ↦ ?_⟩
  exact hmono (hδ (ξOf ⟨x, hx⟩) ⟨⟨x, hx⟩, rfl⟩).le (hξOf ⟨x, hx⟩)

/-- For any infinite cardinal $\mu \ge \aleph_0$, ordinal $\theta_0 < \mu.\mathrm{ord}$, and type
$B$ with $\#B \le \mathrm{lift}\,\mu$, there exists a subset
$A \subseteq \{\xi : \mathrm{Ordinal} // \xi < \mu.\mathrm{ord}\}$ lying entirely in
$[\theta_0, \mu.\mathrm{ord})$ with $\#A = \#B$ and $A \simeq B$. -/
theorem exists_subset_Ici_ord_equiv {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {θ₀ : Ordinal.{u}}
    (hθ₀ : θ₀ < μ.ord) (B : Type (u + 1)) (hB : #B ≤ Cardinal.lift.{u + 1} μ) :
    ∃ (A : Set {ξ : Ordinal.{u} // ξ < μ.ord}),
      (∀ a ∈ A, θ₀ ≤ a.1) ∧ #A = #B ∧ Nonempty (A ≃ B) := by
  classical
  let I := {ξ : Ordinal.{u} // ξ < μ.ord}
  let s : Set I := {a : I | θ₀ ≤ a.1}
  have hM_inf : (ℵ₀ : Cardinal.{u + 1}) ≤ Cardinal.lift.{u + 1} μ :=
    Cardinal.aleph0_le_lift.mpr hμ
  have hhead_lt : #(sᶜ : Set I) < Cardinal.lift.{u + 1} μ := by
    let e : (sᶜ : Set I) ≃ {η : Ordinal.{u} // η < θ₀} :=
      { toFun := fun x ↦ ⟨x.1.1, not_le.mp x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.trans hθ₀⟩, not_le.mpr y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr e]
    exact mk_Iio_lt_lift_of_lt_ord hθ₀
  have hsum : #s + #(sᶜ : Set I) = Cardinal.lift.{u + 1} μ := by
    rw [← mk_Iio_ord_eq_lift μ]
    simpa only [Cardinal.mk_sum, Cardinal.lift_id] using
      Cardinal.mk_congr (Equiv.Set.sumCompl s)
  have hs_eq : #s = Cardinal.lift.{u + 1} μ := by
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq (mk_Iio_ord_eq_lift μ)) ?_
    by_contra! hlt
    have hmax_lt : max #s #(sᶜ : Set I) < Cardinal.lift.{u + 1} μ := max_lt hlt hhead_lt
    have hle_max : Cardinal.lift.{u + 1} μ ≤ max #s #(sᶜ : Set I) := by
      rcases lt_or_ge (max #s #(sᶜ : Set I)) ℵ₀ with hfin | hinf
      · exfalso
        have h1 : #s < ℵ₀ := (le_max_left _ _).trans_lt hfin
        have h2 : #(sᶜ : Set I) < ℵ₀ := (le_max_right _ _).trans_lt hfin
        have hadd : #s + #(sᶜ : Set I) < ℵ₀ := Cardinal.add_lt_aleph0 h1 h2
        rw [hsum] at hadd
        exact hadd.not_ge hM_inf
      · calc Cardinal.lift.{u + 1} μ = #s + #(sᶜ : Set I) := hsum.symm
          _ ≤ max #s #(sᶜ : Set I) + max #s #(sᶜ : Set I) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = max #s #(sᶜ : Set I) := Cardinal.add_eq_self hinf
    exact hmax_lt.not_ge hle_max
  obtain ⟨A, hAs, hA_card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hB.trans_eq hs_eq.symm)
  exact ⟨A, fun a ha ↦ hAs ha, hA_card, Cardinal.eq.mp hA_card⟩

end CardinalRegularityAndOrdinals

/-! ### Irrationality of $\pi$ and Separation in $\mathbb{T} = \mathrm{UnitAddCircle}$ -/

section PiAndTorusSeparation

/-- Every nonzero integer multiple of $[\pi] \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$ is nonzero in
`UnitAddCircle`. -/
theorem zsmul_pi_coe_unitAddCircle_ne_zero {k : ℤ} (hk : k ≠ 0) :
    k • ((Real.pi : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h0
  have hmk : k • ((Real.pi : ℝ) : UnitAddCircle) = (((k : ℝ) * Real.pi : ℝ) : UnitAddCircle) := by
    have h := (map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) k Real.pi).symm
    rwa [zsmul_eq_mul] at h
  rw [hmk, AddCircle.coe_eq_zero_iff] at h0
  rcases h0 with ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one] at hm
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpi_eq : (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) = Real.pi := by
    push_cast
    exact (div_eq_iff hk_real).mpr (by linarith)
  exact irrational_pi ⟨(m : ℚ) / (k : ℚ), hpi_eq⟩

/-- The class $[\pi] \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$ is nonzero in `UnitAddCircle`. -/
theorem pi_coe_unitAddCircle_ne_zero : ((Real.pi : ℝ) : UnitAddCircle) ≠ 0 := by
  simpa using zsmul_pi_coe_unitAddCircle_ne_zero (k := 1) one_ne_zero

/-- The negated class $-[\pi] \in \mathbb{T} = \mathbb{R}/\mathbb{Z}$ is nonzero in
`UnitAddCircle`. -/
theorem neg_pi_coe_unitAddCircle_ne_zero : -((Real.pi : ℝ) : UnitAddCircle) ≠ 0 :=
  neg_ne_zero.mpr pi_coe_unitAddCircle_ne_zero

/-- In a torus product $\iota \to \mathrm{UnitAddCircle}$, if a sequence $z$ is eventually equal at
some coordinate $i$ to a constant $c \neq x(i)$, then $x$ is not a cluster point of $z$ along
`Filter.atTop`. -/
theorem not_mapClusterPt_of_eventually_coord_ne {ι : Type*}
    {z : ℕ → ι → UnitAddCircle} {x : ι → UnitAddCircle}
    (h : ∃ i : ι, ∃ c : UnitAddCircle, c ≠ x i ∧ ∀ᶠ n in Filter.atTop, z n i = c) :
    ¬ MapClusterPt x Filter.atTop z := by
  rintro hcl
  rcases h with ⟨i, c, hne, hev⟩
  have hcoord : MapClusterPt (x i) Filter.atTop (fun n ↦ z n i) :=
    hcl.continuousAt_comp (continuous_apply i).continuousAt
  obtain ⟨U, V, -, hV, hcU, hxV, hUV⟩ := t2_separation hne
  have hfreq : ∃ᶠ n in Filter.atTop, z n i ∈ V := hcoord.frequently (hV.mem_nhds hxV)
  obtain ⟨n, hnV, hnc⟩ := (hfreq.and_eventually hev).exists
  exact Set.disjoint_left.mp hUV hcU (hnc ▸ hnV)

/-- In $\iota \to \mathrm{UnitAddCircle}$, if $z$ is eventually equal at some coordinate $i$ to a
constant $c \neq x(i)$, then $z$ does not converge to $x$ along any free ultrafilter $p$ on
$\mathbb{N}$. -/
theorem not_tendsto_isFree_of_eventually_coord_ne {ι : Type*}
    {z : ℕ → ι → UnitAddCircle} {x : ι → UnitAddCircle}
    (h : ∃ i : ι, ∃ c : UnitAddCircle, c ≠ x i ∧ ∀ᶠ n in Filter.atTop, z n i = c)
    {p : Ultrafilter ℕ} (hp : p.IsFree) :
    ¬ Filter.Tendsto z p (𝓝 x) := fun htend ↦
  not_mapClusterPt_of_eventually_coord_ne h (mapClusterPt_of_isFree_tendsto hp htend)

/-- Combined non-accumulation and free-ultrafilter non-convergence criterion in
$\iota \to \mathrm{UnitAddCircle}$ from eventual disagreement at a single coordinate. -/
theorem not_mapClusterPt_and_not_tendsto_of_eventually_coord_ne {ι : Type*}
    {z : ℕ → ι → UnitAddCircle} {x : ι → UnitAddCircle}
    (h : ∃ i : ι, ∃ c : UnitAddCircle, c ≠ x i ∧ ∀ᶠ n in Filter.atTop, z n i = c) :
    ¬ MapClusterPt x Filter.atTop z ∧
      ∀ p : Ultrafilter ℕ, p.IsFree → ¬ Filter.Tendsto z p (𝓝 x) :=
  ⟨not_mapClusterPt_of_eventually_coord_ne h, fun _ hp ↦
    not_tendsto_isFree_of_eventually_coord_ne h hp⟩

end PiAndTorusSeparation

/-! ### Countable Compactness Reductions for Injective Sequences and Powers -/

section CountablyCompactReductions

/-- A topological space $X$ is countably compact whenever every injective sequence
$y : \mathbb{N} \to X$ admits a cluster point along `Filter.atTop`. -/
theorem countablyCompactSpace_of_injective_seq_clusterPt {X : Type*} [TopologicalSpace X]
    (h : ∀ y : ℕ → X, Function.Injective y → ∃ x : X, MapClusterPt x Filter.atTop y) :
    CountablyCompactSpace X := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
  intro y _
  by_cases hinf : ∃ x : X, {n : ℕ | y n = x}.Infinite
  · rcases hinf with ⟨x, hx_inf⟩
    refine ⟨x, Set.mem_univ x, mapClusterPt_iff_frequently.mpr fun s hs ↦ ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hyn, hnN⟩ := (hx_inf.sdiff (Set.finite_Iio N)).nonempty
    exact ⟨n, not_lt.mp hnN, hyn.symm ▸ mem_of_mem_nhds hs⟩
  · classical
    push Not at hinf
    let bad (prev : ℕ) (seen : Finset X) : Set ℕ :=
      Set.Iic prev ∪ ⋃ x ∈ (seen : Set X), {n : ℕ | y n = x}
    have hcompl_ne (prev : ℕ) (seen : Finset X) : (Set.univ \ bad prev seen).Nonempty := by
      have hbad_fin : (bad prev seen).Finite :=
        (Set.finite_Iic prev).union (seen.finite_toSet.biUnion fun x _ ↦ hinf x)
      exact (Set.infinite_univ.sdiff hbad_fin).nonempty
    let nxt (prev : ℕ) (seen : Finset X) : ℕ := (hcompl_ne prev seen).some
    have hnxt_gt (prev : ℕ) (seen : Finset X) : prev < nxt prev seen := by
      have hm := (hcompl_ne prev seen).some_mem.2
      exact not_le.mp fun hle ↦ hm (Or.inl hle)
    have hnxt_notMem (prev : ℕ) (seen : Finset X) : y (nxt prev seen) ∉ seen := by
      intro hmem
      have hm := (hcompl_ne prev seen).some_mem.2
      exact hm (Or.inr (Set.mem_biUnion hmem rfl))
    let state : ℕ → ℕ × Finset X :=
      Nat.rec (0, {y 0}) fun _ st ↦
        let m := nxt st.1 st.2
        (m, insert (y m) st.2)
    let φ : ℕ → ℕ := fun k ↦ (state k).1
    have hφ_lt : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦ hnxt_gt (state k).1 (state k).2
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
    have hseen : ∀ (k j : ℕ), j ≤ k → y (φ j) ∈ (state k).2 := by
      intro k
      induction k with
      | zero =>
        intro j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        exact Finset.mem_singleton_self (y 0)
      | succ k ih =>
        intro j hj
        rcases Nat.of_le_succ hj with hjk | rfl
        · exact Finset.mem_insert_of_mem (ih j hjk)
        · exact Finset.mem_insert_self _ _
    have hfresh : ∀ k : ℕ, y (φ (k + 1)) ∉ (state k).2 := fun k ↦
      hnxt_notMem (state k).1 (state k).2
    have hinj_lt : ∀ {i j : ℕ}, i < j → y (φ i) ≠ y (φ j) := by
      intro i j hij heq
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hij).ne'
      have hik : i ≤ k := Nat.lt_succ_iff.mp hij
      exact hfresh k (heq ▸ hseen k i hik)
    have hinj : Function.Injective (y ∘ φ) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd hij (hinj_lt hlt)
      · rfl
      · exact absurd hij.symm (hinj_lt hgt)
    obtain ⟨x, hx⟩ := h (y ∘ φ) hinj
    exact ⟨x, Set.mem_univ x, hx.of_comp hφ_mono.tendsto_atTop⟩

/-- A topological space is countably compact if and only if every injective sequence admits a
cluster point along `Filter.atTop`. -/
theorem countablyCompactSpace_iff_injective_seq_clusterPt {X : Type*} [TopologicalSpace X] :
    CountablyCompactSpace X ↔
      ∀ y : ℕ → X, Function.Injective y → ∃ x : X, MapClusterPt x Filter.atTop y := by
  refine ⟨fun h y _ ↦ ?_, countablyCompactSpace_of_injective_seq_clusterPt⟩
  obtain ⟨x, -, hx⟩ := (isCountablyCompact_iff_seq_clusterPt.mp h.isCountablyCompact_univ) y
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
  exact ⟨x, hx⟩

/-- Every Cartesian power indexed by an empty type is countably compact, without any nonemptiness
hypothesis on the base space $G$. -/
theorem countablyCompactSpace_pi_of_isEmpty {γ G : Type*} [TopologicalSpace G] [IsEmpty γ] :
    CountablyCompactSpace (γ → G) := by
  have : Finite (γ → G) := Finite.of_subsingleton
  infer_instance

/-- If $\gamma_2 \to G$ is countably compact and $\#\gamma_1 \le \#\gamma_2$ (across arbitrary
universes), then $\gamma_1 \to G$ is countably compact; this holds unconditionally for both empty
and nonempty index types and spaces. -/
theorem countablyCompactSpace_pi_of_card_le.{u₁, u₂, u₃}
    {γ₁ : Type u₁} {γ₂ : Type u₂} {G : Type u₃} [TopologicalSpace G]
    [hcc : CountablyCompactSpace (γ₂ → G)]
    (hcard : Cardinal.lift.{u₂} #γ₁ ≤ Cardinal.lift.{u₁} #γ₂) :
    CountablyCompactSpace (γ₁ → G) := by
  by_cases hγ₁ : IsEmpty γ₁
  · exact countablyCompactSpace_pi_of_isEmpty
  · rw [not_isEmpty_iff] at hγ₁
    by_cases hG : IsEmpty G
    · obtain ⟨i₀⟩ := hγ₁
      have : IsEmpty (γ₁ → G) := ⟨fun f ↦ hG.false (f i₀)⟩
      infer_instance
    · rw [not_isEmpty_iff] at hG
      obtain ⟨g₀⟩ := hG
      obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hcard
      let π : (γ₂ → G) → (γ₁ → G) := fun f i ↦ f (e i)
      have hπ_cont : Continuous π := continuous_pi fun i ↦ continuous_apply (e i)
      have hπ_surj : Function.Surjective π := by
        classical
        intro u
        refine ⟨fun j ↦ if h : ∃ i : γ₁, e i = j then u h.choose else g₀, funext fun i ↦ ?_⟩
        have hex : ∃ i' : γ₁, e i' = e i := ⟨i, rfl⟩
        simp only [π, dite_eq_left hex]
        exact congrArg u (e.injective hex.choose_spec)
      rw [← isCountablyCompact_univ_iff, ← hπ_surj.range_eq, ← Set.image_univ]
      exact hcc.isCountablyCompact_univ.image hπ_cont

/-- Same-universe specialization of `countablyCompactSpace_pi_of_card_le`: if $\gamma_2 \to G$ is
countably compact and $\#\gamma_1 \le \#\gamma_2$, then $\gamma_1 \to G$ is countably compact. -/
theorem countablyCompactSpace_pi_of_mk_le.{u, v} {γ₁ γ₂ : Type u} {G : Type v}
    [TopologicalSpace G] [CountablyCompactSpace (γ₂ → G)] (hcard : #γ₁ ≤ #γ₂) :
    CountablyCompactSpace (γ₁ → G) :=
  countablyCompactSpace_pi_of_card_le.{u, u, v} (by simpa only [Cardinal.lift_id] using hcard)

end CountablyCompactReductions

/-! ### Canonical $2^{\mathfrak{c}}$-Repeated Enumeration of Bounded-Support Tuple Sequences -/

section RepeatedTupleEnumeration

/-- An injective sequence of rational finitely-supported vector families indexed by an ordinal
$\gamma \in \Gamma$, whose combined coordinate supports are bounded strictly below
$\mu.\mathrm{ord}$. -/
structure BoundedTupleSeq (μ : Cardinal.{0}) (Γ : Set Ordinal.{0}) : Type 1 where
  /-- The indexing ordinal $\gamma \in \Gamma$. -/
  γ : Γ
  /-- The injective sequence of $\gamma$-tuples in $\mathbb{Q}^{(\mu.\mathrm{ord})}$. -/
  g : ℕ → ({β : Ordinal.{0} // β < γ.1} → ({ξ : Ordinal.{0} // ξ < μ.ord} →₀ ℚ))
  /-- Injectivity of the sequence $n \mapsto g(n)$. -/
  injective_g : Function.Injective g
  /-- Existence of a strict ordinal upper bound $< \mu.\mathrm{ord}$ on all coordinate supports. -/
  exists_support_bound : ∃ ξ₀ < μ.ord, ∀ (n : ℕ) (β : {β : Ordinal.{0} // β < γ.1})
    (θ : {ξ : Ordinal.{0} // ξ < μ.ord}), θ ∈ (g n β).support → θ.1 < ξ₀

/-- The combined coordinate support
$I_s = \{\theta < \mu.\mathrm{ord} \mid \exists n,\; \exists \beta < \gamma,\;
\theta \in \mathrm{supp}(g_n(\beta))\}$ of a `BoundedTupleSeq`. -/
def BoundedTupleSeq.totalSupport {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (s : BoundedTupleSeq μ Γ) : Set {ξ : Ordinal.{0} // ξ < μ.ord} :=
  {θ | ∃ (n : ℕ) (β : {β : Ordinal.{0} // β < s.γ.1}), θ ∈ (s.g n β).support}

lemma BoundedTupleSeq.totalSupport_def {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (s : BoundedTupleSeq μ Γ) :
    s.totalSupport =
      {θ | ∃ (n : ℕ) (β : {β : Ordinal.{0} // β < s.γ.1}), θ ∈ (s.g n β).support} := by
  rfl

@[simp]
lemma BoundedTupleSeq.mem_totalSupport_iff {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (s : BoundedTupleSeq μ Γ) (θ : {ξ : Ordinal.{0} // ξ < μ.ord}) :
    θ ∈ s.totalSupport ↔
      ∃ (n : ℕ) (β : {β : Ordinal.{0} // β < s.γ.1}), θ ∈ (s.g n β).support := by
  rfl

/-- When $\mu > \aleph_0$ is regular and $\gamma < \mu.\mathrm{ord}$, any sequence
$g : \mathbb{N} \to (\{\beta // \beta < \gamma\} \to \mathbb{Q}^{(\mu.\mathrm{ord})})$ has combined
coordinate support of cardinality strictly less than $\mathrm{lift}\,\mu$. -/
theorem card_seq_tuple_support_lt {μ : Cardinal.{0}} (hμ : μ.IsRegular) (h0 : ℵ₀ < μ)
    {γ : Ordinal.{0}} (hγ : γ < μ.ord)
    (g : ℕ → ({β : Ordinal.{0} // β < γ} → ({ξ : Ordinal.{0} // ξ < μ.ord} →₀ ℚ))) :
    #{θ : {ξ : Ordinal.{0} // ξ < μ.ord} |
        ∃ (n : ℕ) (β : {β : Ordinal.{0} // β < γ}), θ ∈ (g n β).support} <
      Cardinal.lift.{1} μ := by
  let I := {ξ : Ordinal.{0} // ξ < μ.ord}
  let Idx : Type 1 := ULift.{1} ℕ × {β : Ordinal.{0} // β < γ}
  let F : Idx → Set I := fun p ↦ ((g p.1.down p.2).support : Set I)
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ Cardinal.lift.{1} μ :=
    Cardinal.aleph0_le_lift.mpr hμ.aleph0_le
  have h0_lift : (ℵ₀ : Cardinal.{1}) < Cardinal.lift.{1} μ := by
    have hlt : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} μ :=
      Cardinal.lift_lt.mpr h0
    rwa [Cardinal.lift_aleph0] at hlt
  have hIdx_lt : #Idx < Cardinal.lift.{1} μ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat,
      Cardinal.lift_aleph0]
    exact Cardinal.mul_lt_of_lt hM_inf h0_lift (mk_Iio_lt_lift_of_lt_ord hγ)
  have hF_lt : ∀ p : Idx, #(F p) < Cardinal.lift.{1} μ := fun p ↦
    (Cardinal.finset_card_lt_aleph0 (g p.1.down p.2).support).trans_le hM_inf
  have hunion : {θ : I | ∃ (n : ℕ) (β : {β : Ordinal.{0} // β < γ}), θ ∈ (g n β).support} =
      ⋃ p : Idx, F p := by
    ext θ
    constructor
    · rintro ⟨n, β, h⟩
      exact Set.mem_iUnion.mpr ⟨(⟨n⟩, β), h⟩
    · intro h
      obtain ⟨⟨⟨n⟩, β⟩, h⟩ := Set.mem_iUnion.mp h
      exact ⟨n, β, h⟩
  rw [hunion]
  exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hμ.lift hIdx_lt).mpr hF_lt

/-- Smart constructor building a `BoundedTupleSeq μ Γ` from any injective sequence $g$ whenever
$\mu > \aleph_0$ is regular and $\gamma < \mu.\mathrm{ord}$. -/
@[expose]
noncomputable def BoundedTupleSeq.ofInjective {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (hμ : μ.IsRegular) (h0 : ℵ₀ < μ) (γ : Γ) (hγ : γ.1 < μ.ord)
    (g : ℕ → ({β : Ordinal.{0} // β < γ.1} → ({ξ : Ordinal.{0} // ξ < μ.ord} →₀ ℚ)))
    (hinj : Function.Injective g) : BoundedTupleSeq μ Γ where
  γ := γ
  g := g
  injective_g := hinj
  exists_support_bound := by
    have hlt := card_seq_tuple_support_lt hμ h0 hγ g
    obtain ⟨δ, hδ⟩ := exists_strict_upper_bound_ord hμ _ hlt
    exact ⟨δ.1, δ.2, fun n β θ hθ ↦ hδ θ ⟨n, β, hθ⟩⟩

@[simp]
lemma BoundedTupleSeq.ofInjective_γ {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (hμ : μ.IsRegular) (h0 : ℵ₀ < μ) (γ : Γ) (hγ : γ.1 < μ.ord)
    (g : ℕ → ({β : Ordinal.{0} // β < γ.1} → ({ξ : Ordinal.{0} // ξ < μ.ord} →₀ ℚ)))
    (hinj : Function.Injective g) :
    (BoundedTupleSeq.ofInjective hμ h0 γ hγ g hinj).γ = γ :=
  rfl

@[simp]
lemma BoundedTupleSeq.ofInjective_g {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (hμ : μ.IsRegular) (h0 : ℵ₀ < μ) (γ : Γ) (hγ : γ.1 < μ.ord)
    (g : ℕ → ({β : Ordinal.{0} // β < γ.1} → ({ξ : Ordinal.{0} // ξ < μ.ord} →₀ ℚ)))
    (hinj : Function.Injective g) (n : ℕ) (β : {β : Ordinal.{0} // β < γ.1}) :
    (BoundedTupleSeq.ofInjective hμ h0 γ hγ g hinj).g n β = g n β :=
  rfl

/-- When $\mu > \aleph_0$ is regular and $s.\gamma < \mu.\mathrm{ord}$, the total support of $s$
has cardinality strictly less than $\mathrm{lift}\,\mu$. -/
theorem BoundedTupleSeq.card_totalSupport_lt {μ : Cardinal.{0}} {Γ : Set Ordinal.{0}}
    (hμ : μ.IsRegular) (h0 : ℵ₀ < μ) (s : BoundedTupleSeq μ Γ) (hγ : s.γ.1 < μ.ord) :
    #s.totalSupport < Cardinal.lift.{1} μ :=
  card_seq_tuple_support_lt hμ h0 hγ s.g

private lemma signedNatSucc_abs (P : Prop) [Decidable P] (n : ℕ) :
    |if P then ((n + 1 : ℕ) : ℚ) else -((n + 1 : ℕ) : ℚ)| = ((n + 1 : ℕ) : ℚ) := by
  have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  split_ifs
  · exact abs_of_pos hpos
  · rw [abs_neg, abs_of_pos hpos]

private lemma signedNatSucc_ne_zero (P : Prop) [Decidable P] (n : ℕ) :
    (if P then ((n + 1 : ℕ) : ℚ) else -((n + 1 : ℕ) : ℚ)) ≠ 0 := by
  have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
  split_ifs
  · exact hpos.ne'
  · exact neg_ne_zero.mpr hpos.ne'

private noncomputable def seedBoundedTupleSeq {μ : Cardinal.{0}} (hμ : 1 < μ.ord)
    {Γ : Set Ordinal.{0}} (γ₀ : Γ) (hγ₀ : 0 < γ₀.1) (S : Set ℕ) : BoundedTupleSeq μ Γ := by
  classical
  let z : {ξ : Ordinal.{0} // ξ < μ.ord} := ⟨0, zero_lt_one.trans hμ⟩
  refine
    { γ := γ₀
      g := fun n _ ↦
        Finsupp.single z (if n ∈ S then ((n + 1 : ℕ) : ℚ) else -((n + 1 : ℕ) : ℚ))
      injective_g := ?_
      exists_support_bound := ⟨1, hμ, fun n β θ hθ ↦ ?_⟩ }
  · intro n₁ n₂ h
    have heval := DFunLike.congr_fun (congrFun h ⟨0, hγ₀⟩) z
    simp only [Finsupp.single_eq_same] at heval
    have habs := congrArg abs heval
    rw [signedNatSucc_abs, signedNatSucc_abs] at habs
    exact Nat.succ.inj (Nat.cast_injective habs)
  · rw [Finsupp.support_single z (signedNatSucc_ne_zero (n ∈ S) n), Finset.mem_singleton] at hθ
    subst hθ
    exact zero_lt_one

private lemma seedBoundedTupleSeq_support_lt_one {μ : Cardinal.{0}} (hμ : 1 < μ.ord)
    {Γ : Set Ordinal.{0}} (γ₀ : Γ) (hγ₀ : 0 < γ₀.1) (S : Set ℕ) (n : ℕ)
    (β : {β : Ordinal.{0} // β < (seedBoundedTupleSeq hμ γ₀ hγ₀ S).γ.1})
    (θ : {ξ : Ordinal.{0} // ξ < μ.ord})
    (hθ : θ ∈ ((seedBoundedTupleSeq hμ γ₀ hγ₀ S).g n β).support) :
    θ.1 < 1 := by
  classical
  change θ ∈ (Finsupp.single (⟨0, zero_lt_one.trans hμ⟩ : {ξ : Ordinal.{0} // ξ < μ.ord})
    (if n ∈ S then ((n + 1 : ℕ) : ℚ) else -((n + 1 : ℕ) : ℚ))).support at hθ
  rw [Finsupp.support_single _ (signedNatSucc_ne_zero (n ∈ S) n), Finset.mem_singleton] at hθ
  subst hθ
  exact zero_lt_one

/-- Whenever $\Gamma$ contains at least one positive ordinal, `BoundedTupleSeq` over
$2^{\mathfrak{c}}$ has cardinality at least $\mathrm{lift}\,\mathfrak{c}$. -/
theorem continuum_le_mk_boundedTupleSeq {Γ : Set Ordinal.{0}} (hne : ∃ γ ∈ Γ, 0 < γ) :
    Cardinal.lift.{1, 0} (Cardinal.continuum : Cardinal.{0}) ≤
      #(BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ) := by
  classical
  rcases hne with ⟨γ, hγΓ, hγ0⟩
  have h1 : (1 : Ordinal.{0}) < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord :=
    Ordinal.one_lt_omega0.trans omega0_lt_two_pow_continuum_ord
  let f : ULift.{1} (Set ℕ) → BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ :=
    fun S ↦ seedBoundedTupleSeq h1 ⟨γ, hγΓ⟩ hγ0 S.down
  have hf_inj : Function.Injective f := by
    intro S₁ S₂ h
    have hheq : HEq (f S₁).g (f S₂).g := by rw [h]
    have hg_eq : (f S₁).g = (f S₂).g := eq_of_heq hheq
    ext n
    have hg := DFunLike.congr_fun (congrFun (congrFun hg_eq n) ⟨0, hγ0⟩) ⟨0, zero_lt_one.trans h1⟩
    simp only [f, seedBoundedTupleSeq, Finsupp.single_eq_same] at hg
    have hpos : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := by positivity
    split_ifs at hg with h₁ h₂ h₂
    · exact iff_of_true h₁ h₂
    · linarith
    · linarith
    · exact iff_of_false h₁ h₂
  have hmk : #(ULift.{1} (Set ℕ)) = Cardinal.lift.{1, 0} (Cardinal.continuum : Cardinal.{0}) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rw [← hmk]
  exact Cardinal.mk_le_of_injective hf_inj

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, if every $\gamma \in \Gamma$ satisfies
$\#\{\beta // \beta < \gamma\} < \mathrm{lift}(2^{\mathfrak{c}})$, then
$\#\mathrm{BoundedTupleSeq}(2^{\mathfrak{c}}, \Gamma) \le \mathrm{lift}(2^{\mathfrak{c}})$. -/
theorem mk_boundedTupleSeq_le_two_pow_continuum {Γ : Set Ordinal.{0}}
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    (hΓ : ∀ γ ∈ Γ, #{β : Ordinal.{0} // β < γ} <
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) :
    #(BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ) ≤
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let M : Cardinal.{1} := Cardinal.lift.{1} μ
  let I : Type 1 := {ξ : Ordinal.{0} // ξ < μ.ord}
  have hM_pow : M ^< M = M := powerlt_self_lift_two_pow_continuum_of_two_powerlt hcard
  have h0_lift : (ℵ₀ : Cardinal.{1}) < M := by
    have hlt : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < M :=
      Cardinal.lift_lt.mpr aleph0_lt_two_pow_continuum
    rwa [Cardinal.lift_aleph0] at hlt
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M := h0_lift.le
  have hΓ_sub : Γ ⊆ Set.Iio μ.ord := by
    intro γ hγ
    have hlt := hΓ γ hγ
    change #(Set.Iio γ) < Cardinal.lift.{1} μ at hlt
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_lt] at hlt
    exact Cardinal.lt_ord.mpr hlt
  have hΓ_le : #Γ ≤ M :=
    (Cardinal.mk_le_mk_of_subset hΓ_sub).trans_eq (mk_Iio_ord_eq_lift μ)
  have hI_inf : Infinite I := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨(n : Ordinal.{0}),
      (Ordinal.natCast_lt_omega0 n).trans omega0_lt_two_pow_continuum_ord⟩ : I)) ?_
    intro a b h
    exact Nat.cast_injective (congrArg Subtype.val h)
  have hmk_finsupp : #(I →₀ ℚ) = M := by
    rw [Cardinal.mk_finsupp_lift_of_infinite I ℚ, Cardinal.lift_id' #I, mk_Iio_ord_eq_lift μ]
    have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
    rw [hrat]
    exact max_eq_left hM_inf
  let Raw : Type 1 := Σ γ : Γ, (ℕ → ({β : Ordinal.{0} // β < γ.1} → (I →₀ ℚ)))
  let toRaw : BoundedTupleSeq μ Γ → Raw := fun s ↦ ⟨s.γ, s.g⟩
  have htoRaw_inj : Function.Injective toRaw := by
    rintro ⟨γ₁, g₁, _, _⟩ ⟨γ₂, g₂, _, _⟩ h
    cases h
    rfl
  have hfiber : ∀ γ : Γ, #(ℕ → ({β : Ordinal.{0} // β < γ.1} → (I →₀ ℚ))) ≤ M := by
    intro γ
    let B := {β : Ordinal.{0} // β < γ.1}
    let e : (ℕ → (B → (I →₀ ℚ))) ≃ (ULift.{1} ℕ × B → (I →₀ ℚ)) :=
      (Equiv.ulift.arrowCongr (Equiv.refl _)).symm.trans (Equiv.curry _ _ _).symm
    rw [Cardinal.mk_congr e, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hmk_finsupp,
      Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat,
      Cardinal.lift_aleph0]
    have hexp : (ℵ₀ : Cardinal.{1}) * #B < M :=
      Cardinal.mul_lt_of_lt hM_inf h0_lift (hΓ γ.1 γ.2)
    exact (Cardinal.le_powerlt M hexp).trans_eq hM_pow
  calc #(BoundedTupleSeq μ Γ) ≤ #Raw := Cardinal.mk_le_of_injective htoRaw_inj
    _ = Cardinal.sum (fun γ : Γ ↦ #(ℕ → ({β : Ordinal.{0} // β < γ.1} → (I →₀ ℚ)))) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : Γ ↦ M) := Cardinal.sum_le_sum _ _ hfiber
    _ = #Γ * M := by simp only [Cardinal.sum_const, Cardinal.lift_id]
    _ ≤ M * M := mul_le_mul' hΓ_le le_rfl
    _ = M := Cardinal.mul_eq_self hM_inf

/-- When additionally $\mathfrak{c}.\mathrm{ord} \in \Gamma$, `BoundedTupleSeq` over
$2^{\mathfrak{c}}$ has cardinality equal to $\mathrm{lift}(2^{\mathfrak{c}})$. -/
theorem mk_boundedTupleSeq_eq_two_pow_continuum {Γ : Set Ordinal.{0}}
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    (hΓ : ∀ γ ∈ Γ, #{β : Ordinal.{0} // β < γ} <
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum))
    (hc : (Cardinal.continuum : Cardinal.{0}).ord ∈ Γ) :
    #(BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ) =
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum) := by
  classical
  refine le_antisymm (mk_boundedTupleSeq_le_two_pow_continuum hcard hΓ) ?_
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  have h1 : (1 : Ordinal.{0}) < μ.ord :=
    Ordinal.one_lt_omega0.trans omega0_lt_two_pow_continuum_ord
  let z : {ξ : Ordinal.{0} // ξ < μ.ord} := ⟨0, zero_lt_one.trans h1⟩
  let B := {β : Ordinal.{0} // β < (Cardinal.continuum : Cardinal.{0}).ord}
  have h0B : (0 : Ordinal.{0}) < (Cardinal.continuum : Cardinal.{0}).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]
    exact Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum
  let F : Set B → BoundedTupleSeq μ Γ := fun A ↦
    { γ := ⟨(Cardinal.continuum : Cardinal.{0}).ord, hc⟩
      g := fun n β ↦
        Finsupp.single z (if β ∈ A then ((n + 1 : ℕ) : ℚ) else -((n + 1 : ℕ) : ℚ))
      injective_g := by
        intro n₁ n₂ h
        have heval := DFunLike.congr_fun (congrFun h ⟨0, h0B⟩) z
        simp only [Finsupp.single_eq_same] at heval
        have habs := congrArg abs heval
        rw [signedNatSucc_abs, signedNatSucc_abs] at habs
        exact Nat.succ.inj (Nat.cast_injective habs)
      exists_support_bound := ⟨1, h1, fun n β θ hθ ↦ by
        rw [Finsupp.support_single z (signedNatSucc_ne_zero (β ∈ A) n),
          Finset.mem_singleton] at hθ
        subst hθ
        exact zero_lt_one⟩ }
  have hF_inj : Function.Injective F := by
    intro A₁ A₂ h
    have hheq : HEq (F A₁).g (F A₂).g := by rw [h]
    have hg_eq : (F A₁).g = (F A₂).g := eq_of_heq hheq
    ext β
    have hg := DFunLike.congr_fun (congrFun (congrFun hg_eq 0) β) z
    simp only [F, Finsupp.single_eq_same, Nat.zero_add, Nat.cast_one] at hg
    split_ifs at hg with h₁ h₂ h₂
    · exact iff_of_true h₁ h₂
    · norm_num at hg
    · norm_num at hg
    · exact iff_of_false h₁ h₂
  have hmk_setB : #(Set B) = Cardinal.lift.{1} μ := by
    rw [Cardinal.mk_set, mk_Iio_ord_eq_lift (Cardinal.continuum : Cardinal.{0})]
    simp [μ]
  rw [← hmk_setB]
  exact Cardinal.mk_le_of_injective hF_inj

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, for any set $\Gamma$ of ordinals containing
at least one positive ordinal and satisfying
$\#\{\beta // \beta < \gamma\} < \mathrm{lift}(2^{\mathfrak{c}})$ for all $\gamma \in \Gamma$,
there exists a transfinite enumeration
`enum : {ξ : I // ω ≤ ξ.1} → BoundedTupleSeq (2 ^ 𝔠) Γ` (where
`I = {ξ : Ordinal // ξ < (2 ^ 𝔠).ord}`) such that at every stage $\xi \ge \omega$ all coordinate
supports of `enum ξ` lie strictly below $\xi$, and every `s : BoundedTupleSeq (2 ^ 𝔠) Γ` appears
$\mathrm{lift}(2^{\mathfrak{c}})$ times (in particular, cofinally above every ordinal below
$(2^{\mathfrak{c}}).\mathrm{ord}$). -/
theorem exists_two_pow_c_repeated_enumeration {Γ : Set Ordinal.{0}}
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    (hΓ : ∀ γ ∈ Γ, #{β : Ordinal.{0} // β < γ} <
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum))
    (hne : ∃ γ ∈ Γ, 0 < γ) :
    ∃ enum : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
          BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ,
      (∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
            Ordinal.omega0 ≤ ξ.1})
          (n : ℕ) (β : {β : Ordinal.{0} // β < (enum ξ).γ.1})
          (θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
        θ ∈ ((enum ξ).g n β).support → θ < ξ.1) ∧
      (∀ s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ,
        #{ξ | enum ξ = s} = Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      (∀ (s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) Γ)
          (ξ₀ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
        ∃ ξ, ξ₀ ≤ ξ.1 ∧ enum ξ = s) := by
  classical
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let M : Cardinal.{1} := Cardinal.lift.{1} μ
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let I_ge : Type 1 := {ξ : I // Ordinal.omega0 ≤ ξ.1}
  let SeqT : Type 1 := BoundedTupleSeq μ Γ
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M :=
    Cardinal.aleph0_le_lift.mpr aleph0_lt_two_pow_continuum.le
  have h1 : (1 : Ordinal.{0}) < μ.ord :=
    Ordinal.one_lt_omega0.trans omega0_lt_two_pow_continuum_ord
  rcases hne with ⟨γ₀, hγ₀Γ, hγ₀_pos⟩
  let s₀ : SeqT := seedBoundedTupleSeq h1 ⟨γ₀, hγ₀Γ⟩ hγ₀_pos ∅
  have hs₀_supp : ∀ (ξ : I_ge) (n : ℕ) (β : {β : Ordinal.{0} // β < s₀.γ.1}) (θ : I),
      θ ∈ (s₀.g n β).support → θ < ξ.1 := fun ξ n β θ hθ ↦
    (seedBoundedTupleSeq_support_lt_one h1 ⟨γ₀, hγ₀Γ⟩ hγ₀_pos ∅ n β θ hθ).trans_le
      (Ordinal.one_lt_omega0.le.trans ξ.2)
  have hI_mk : #I = M := mk_Iio_ord_eq_lift μ
  have hprod_mk : #(SeqT × I) = M := by
    refine le_antisymm ?_ ?_
    · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hI_mk]
      calc #SeqT * M ≤ M * M :=
          mul_le_mul' (mk_boundedTupleSeq_le_two_pow_continuum hcard hΓ) le_rfl
        _ = M := Cardinal.mul_eq_self hM_inf
    · rw [← hI_mk]
      exact Cardinal.mk_le_of_injective (f := fun i : I ↦ (s₀, i)) fun _ _ h ↦ (Prod.mk.inj h).2
  obtain ⟨e⟩ := Cardinal.eq.mp (hI_mk.trans hprod_mk.symm)
  choose bnd hbnd_lt hbnd_supp using fun s : SeqT ↦ s.exists_support_bound
  let wfI : WellFounded (· < · : I → I → Prop) :=
    InvImage.wf (fun x : I ↦ x.1) (wellFounded_lt (α := Ordinal.{0}))
  let step : ∀ i : I, (∀ j : I, j < i → I_ge) → I_ge := fun i prev ↦
    let U : Set I := Set.range (fun j : {j : I // j < i} ↦ (prev j.1 j.2).1)
    have hU_lt : #U < M := Cardinal.mk_range_le.trans_lt (mk_subtype_lt_lift_of_lt_ord i)
    let base : I := ⟨max Ordinal.omega0 (bnd (e i).1),
      max_lt omega0_lt_two_pow_continuum_ord (hbnd_lt (e i).1)⟩
    let hex := exists_strict_upper_bound_ord_ge hreg U hU_lt base
    ⟨Classical.choose hex, (le_max_left _ _).trans (Classical.choose_spec hex).1⟩
  let ψ : I → I_ge := wfI.fix step
  have hψ_eq : ∀ i : I, ψ i = step i (fun j _ ↦ ψ j) := fun i ↦ wfI.fix_eq step i
  have hex_i (i : I) : ∃ δ : I,
      ⟨max Ordinal.omega0 (bnd (e i).1),
        max_lt omega0_lt_two_pow_continuum_ord (hbnd_lt (e i).1)⟩ ≤ δ ∧
        ∀ x ∈ Set.range (fun k : {k : I // k < i} ↦ (ψ k.1).1), x < δ :=
    exists_strict_upper_bound_ord_ge hreg
      (Set.range (fun k : {k : I // k < i} ↦ (ψ k.1).1))
      (Cardinal.mk_range_le.trans_lt (mk_subtype_lt_lift_of_lt_ord i))
      ⟨max Ordinal.omega0 (bnd (e i).1),
        max_lt omega0_lt_two_pow_continuum_ord (hbnd_lt (e i).1)⟩
  have hψ_val : ∀ i : I, (ψ i).1 = Classical.choose (hex_i i) :=
    fun i ↦ congrArg Subtype.val (hψ_eq i)
  have hψ_base : ∀ i : I, max Ordinal.omega0 (bnd (e i).1) ≤ (ψ i).1.1 := by
    intro i
    have hle : max Ordinal.omega0 (bnd (e i).1) ≤ (Classical.choose (hex_i i)).1 :=
      (Classical.choose_spec (hex_i i)).1
    rwa [← hψ_val i] at hle
  have hψ_lt : ∀ {j i : I}, j < i → (ψ j).1 < (ψ i).1 := by
    intro j i hji
    have hlt := (Classical.choose_spec (hex_i i)).2 (ψ j).1 ⟨⟨j, hji⟩, rfl⟩
    rwa [← hψ_val i] at hlt
  have hψ_inj : Function.Injective ψ := by
    intro i₁ i₂ h
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd (congrArg Subtype.val h) (hψ_lt hlt).ne
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (hψ_lt hgt).ne
  let enum : I_ge → SeqT := fun ξ ↦
    if hξ : ∃ i : I, ψ i = ξ then (e hξ.choose).1 else s₀
  have henum_ψ : ∀ i : I, enum (ψ i) = (e i).1 := by
    intro i
    have hex : ∃ k : I, ψ k = ψ i := ⟨i, rfl⟩
    simp only [enum, dite_eq_left hex]
    rw [hψ_inj hex.choose_spec]
  have hfib_mk : ∀ s : SeqT, #{ξ : I_ge | enum ξ = s} = M := by
    intro s
    refine le_antisymm ?_ ?_
    · calc #{ξ : I_ge | enum ξ = s} ≤ #I_ge := Cardinal.mk_subtype_le _
        _ ≤ #I := Cardinal.mk_subtype_le _
        _ = M := hI_mk
    · rw [← hI_mk]
      let ι : I → {ξ : I_ge | enum ξ = s} := fun α ↦
        ⟨ψ (e.symm (s, α)), by
          change enum (ψ (e.symm (s, α))) = s
          rw [henum_ψ, Equiv.apply_symm_apply]⟩
      have hι_inj : Function.Injective ι := fun α₁ α₂ h ↦ by
        have hval : ψ (e.symm (s, α₁)) = ψ (e.symm (s, α₂)) := Subtype.ext_iff.mp h
        exact (Prod.mk.inj (e.symm.injective (hψ_inj hval))).2
      exact Cardinal.mk_le_of_injective hι_inj
  refine ⟨enum, ?_, hfib_mk, ?_⟩
  · intro ξ n β θ hθ
    by_cases hξ : ∃ i : I, ψ i = ξ
    · obtain ⟨i, rfl⟩ := hξ
      have hi_eq : enum (ψ i) = (e i).1 := henum_ψ i
      revert β hθ
      rw [hi_eq]
      intro β hθ
      exact (hbnd_supp (e i).1 n β θ hθ).trans_le ((le_max_right _ _).trans (hψ_base i))
    · have h0_eq : enum ξ = s₀ := by simp only [enum, hξ, ↓reduceDIte]
      revert β hθ
      rw [h0_eq]
      intro β hθ
      exact hs₀_supp ξ n β θ hθ
  · intro s ξ₀
    by_contra! hall
    let f : {ξ : I_ge | enum ξ = s} → {η : I // η < ξ₀} :=
      fun x ↦ ⟨x.1.1, not_le.mp fun hle ↦ hall x.1 hle x.2⟩
    have hf_inj : Function.Injective f := fun x₁ x₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : {η : I // η < ξ₀} ↦ z.1) h))
    have hlt_M : #{ξ : I_ge | enum ξ = s} < M :=
      (Cardinal.mk_le_of_injective hf_inj).trans_lt (mk_subtype_lt_lift_of_lt_ord ξ₀)
    exact hlt_M.ne (hfib_mk s)

end RepeatedTupleEnumeration

/-! ### Boundary Disproof at $\alpha = \aleph_0$ for Limit-Ordinal Pairs Below $\omega$ -/

section CounterexampleLemaalphaAleph0

/-- No ordinal strictly below $\omega$ is a successor limit ordinal (`Order.IsSuccLimit`). -/
theorem not_isSuccLimit_of_lt_omega0 {β : Ordinal.{0}} (hβ : β < Ordinal.omega0) :
    ¬ Order.IsSuccLimit β := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  cases n with
  | zero =>
    simp
  | succ m =>
    have hsucc : ((m + 1 : ℕ) : Ordinal.{0}) = Order.succ (m : Ordinal.{0}) := by
      rw [Nat.cast_succ, Order.succ_eq_add_one]
    rw [hsucc]
    exact Order.not_isSuccLimit_succ (m : Ordinal.{0})

/-- The only successor prelimit ordinal (`Order.IsSuccPrelimit`) strictly below $\omega$ is $0$. -/
theorem eq_zero_of_lt_omega0_of_isSuccPrelimit {β : Ordinal.{0}} (hβ : β < Ordinal.omega0)
    (hlim : Order.IsSuccPrelimit β) : β = 0 := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  cases n with
  | zero => rfl
  | succ m =>
    exfalso
    have hsucc : ((m + 1 : ℕ) : Ordinal.{0}) = Order.succ (m : Ordinal.{0}) := by
      rw [Nat.cast_succ, Order.succ_eq_add_one]
    rw [hsucc] at hlim
    obtain ⟨c, hmc, hc_lt⟩ := hlim.nonempty_Ioo_of_lt (Order.lt_succ (m : Ordinal.{0}))
    exact hc_lt.not_ge (Order.succ_le_of_lt hmc)

/-- At $\alpha = \aleph_0$ ($\alpha.\mathrm{ord} = \omega$), the ordinal interval
$[\omega, \omega)$ is empty (making `BoundedTupleSeq` over $[\omega, \omega)$ empty), and there
exist neither two limit ordinals $\beta_1 < \beta_2 < \omega$ nor even two prelimit ordinals
$\beta_1 < \beta_2 < \omega$. -/
theorem counterexample_lemaalpha_aleph0 :
    (Cardinal.aleph0 : Cardinal.{0}).ord = Ordinal.omega0 ∧
      Set.Ico Ordinal.omega0 Ordinal.omega0 = ∅ ∧
      IsEmpty (BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico Ordinal.omega0 Ordinal.omega0)) ∧
      (¬ ∃ β₁ β₂ : Ordinal.{0},
        β₁ < β₂ ∧ β₂ < Ordinal.omega0 ∧ Order.IsSuccLimit β₁ ∧ Order.IsSuccLimit β₂) ∧
      (¬ ∃ β₁ β₂ : Ordinal.{0},
        β₁ < β₂ ∧ β₂ < Ordinal.omega0 ∧ Order.IsSuccPrelimit β₁ ∧ Order.IsSuccPrelimit β₂) := by
  refine ⟨Cardinal.ord_aleph0, Set.Ico_self Ordinal.omega0, ?_, ?_, ?_⟩
  · exact ⟨fun s ↦ (Set.mem_Ico.mp s.γ.2).1.not_gt (Set.mem_Ico.mp s.γ.2).2⟩
  · rintro ⟨β₁, β₂, -, hβ₂, -, hlim₂⟩
    exact not_isSuccLimit_of_lt_omega0 hβ₂ hlim₂
  · rintro ⟨β₁, β₂, hlt, hβ₂, hpre₁, hpre₂⟩
    have h₁ : β₁ = 0 := eq_zero_of_lt_omega0_of_isSuccPrelimit (hlt.trans hβ₂) hpre₁
    have h₂ : β₂ = 0 := eq_zero_of_lt_omega0_of_isSuccPrelimit hβ₂ hpre₂
    rw [h₁, h₂] at hlt
    exact lt_irrefl 0 hlt

end CounterexampleLemaalphaAleph0

end Papers.arxiv_2210_08688
