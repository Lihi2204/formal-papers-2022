module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v1),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Filter.SelectiveFamily
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2210_08688.CardinalComfortBase

import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2210_08688.TransfiniteHomomorphism

/-!
# Prescribed-Value and Ultralimit-Separating Embedding for $\alpha < 2^{\mathfrak{c}}$

This module proves the prescribed-value and ultralimit-separating embedding
for any infinite cardinal $\aleph_0 \le \alpha < 2^{\mathfrak{c}}$ (assuming
$2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and a family of $2^{\mathfrak{c}}$ pairwise
Rudin–Keisler incomparable selective ultrafilters):

- pairwise disjoint sets $A_\xi \subseteq [\alpha.\mathrm{ord}, (2^{\mathfrak{c}}).\mathrm{ord})$
  of cardinality $< \mathrm{lift}\,\alpha$, and
- an injective additive group homomorphism
  $\Phi : \mathbb{Q}^{((2^{\mathfrak{c}}).\mathrm{ord})} \to+
  \mathbb{T}^{(2^{\mathfrak{c}}).\mathrm{ord}}$

such that every enumerated $\gamma$-tuple sequence $(g_{\xi,\beta}(n))_n$ has $p_\xi$-limit in
$\Phi(\mathbb{Q}^{(I_\xi \cup A_\xi)})$, every subset $B \subseteq \alpha.\mathrm{ord}$ is realized
on a coordinate $\theta$ with $\Phi(\chi_\eta)(\theta) = [\pi]$ on $B$ and vanishing on
$\mathbb{Q}^{(\alpha.\mathrm{ord} \setminus B)}$, and ultrafilter limits of shifted prelimit
blocks $(x_{1, \beta + n})_n$ separate both distinct ultrafilters and distinct prelimit ordinals.

## Main declarations

- `Papers.arxiv_2210_08688.prop_alpha`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 4.2:
  - Proposition -> `Papers.arxiv_2210_08688.prop_alpha`

## Formalization Notes

- As documented in `Papers/arxiv_2210_08688/CardinalComfortBase.lean`
  (`counterexample_lemaalpha_aleph0`), `BoundedTupleSeq` uses positive tuple lengths
  $1 \le \gamma < \alpha.\mathrm{ord}$ so that $\alpha = \aleph_0$ is covered uniformly alongside
  uncountable $\alpha < 2^{\mathfrak{c}}$. In item (iii), the separation of ultrafilter limits is
  proved by splitting directly on whether the pairs $\{\beta_0, \gamma_0\}$ and
  $\{\beta_1, \gamma_1\}$ coincide, avoiding an interval-overlap oversight in the source proof of
  `\label{Propalpha}`.
-/

public section

open Filter Function Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

section Helpers

private lemma add_natCast_lt_of_lt_isSuccPrelimit {η₁ η₂ : Ordinal.{0}}
    (hlt : η₁ < η₂) (hlim : Order.IsSuccPrelimit η₂) (m : ℕ) :
    η₁ + (m : Ordinal.{0}) < η₂ := by
  induction m with
  | zero => simpa using hlt
  | succ m ih =>
    have hsucc : η₁ + ((m + 1 : ℕ) : Ordinal.{0}) = Order.succ (η₁ + (m : Ordinal.{0})) := by
      rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
    rw [hsucc]
    exact Order.isSuccPrelimit_iff_succ_lt.mp hlim _ ih

private lemma add_natCast_ne_add_natCast_of_ne {η₁ η₂ : Ordinal.{0}}
    (hne : η₁ ≠ η₂) (h₁ : Order.IsSuccPrelimit η₁) (h₂ : Order.IsSuccPrelimit η₂)
    (m n : ℕ) : η₁ + (m : Ordinal.{0}) ≠ η₂ + (n : Ordinal.{0}) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ((add_natCast_lt_of_lt_isSuccPrelimit hlt h₂ m).trans_le le_self_add).ne
  · exact ((add_natCast_lt_of_lt_isSuccPrelimit hgt h₁ n).trans_le le_self_add).ne'

private lemma pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq {ι : Type*}
    (p : Ultrafilter ℕ) (u : ℕ → (ι → UnitAddCircle)) (θ : ι) (c : UnitAddCircle)
    (hev : ∀ᶠ n in (p : Filter ℕ), u n θ = c) :
    (p : Filter ℕ).limUnder u θ = c := by
  have hpi : ∃ y : ι → UnitAddCircle, Filter.Tendsto u (p : Filter ℕ) (𝓝 y) := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' (p.map u)
      (Filter.mem_map.mpr (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _))
    exact ⟨y, hy⟩
  have hlim : Filter.Tendsto u (p : Filter ℕ) (𝓝 ((p : Filter ℕ).limUnder u)) :=
    tendsto_nhds_limUnder hpi
  have hcoord :
      Filter.Tendsto (fun n ↦ u n θ) (p : Filter ℕ) (𝓝 ((p : Filter ℕ).limUnder u θ)) :=
    (continuous_apply θ).continuousAt.tendsto.comp hlim
  have hconst : Filter.Tendsto (fun n ↦ u n θ) (p : Filter ℕ) (𝓝 c) :=
    tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)
  exact tendsto_nhds_unique hcoord hconst

private lemma exists_mem_compl_mem_of_ne {α : Type*} {U V : Ultrafilter α} (h : U ≠ V) :
    ∃ S : Set α, S ∈ U ∧ Sᶜ ∈ V := by
  by_contra hnot
  push Not at hnot
  apply h
  ext S
  refine ⟨fun hSU ↦ (V.mem_or_compl_mem S).resolve_right (hnot S hSU), fun hSV ↦ ?_⟩
  by_contra hnotU
  have hcU : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnotU
  have hccV : Sᶜᶜ ∉ V := hnot Sᶜ hcU
  rw [compl_compl] at hccV
  exact hccV hSV

private lemma stage_set_exists
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {α : Cardinal.{0}} (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum)
    (U : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
    (hU : #U < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum))
    (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
      Ordinal.omega0 ≤ ξ.1})
    (B : Type 1) (hB : #B < Cardinal.lift.{1} α) :
    ∃ S : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
      (∀ a ∈ S, α.ord ≤ a.1 ∧ ξ.1.1 ≤ a.1) ∧
      (∀ x ∈ U, ∀ a ∈ S, x < a) ∧
      #S = #B ∧ Nonempty (S ≃ B) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hα_ord_lt : α.ord < μ.ord := Cardinal.ord_lt_ord.mpr hα_lt
  let base : {θ : Ordinal.{0} // θ < μ.ord} :=
    ⟨max α.ord ξ.1.1, max_lt hα_ord_lt ξ.1.2⟩
  obtain ⟨δ, hbase, hU_lt⟩ := exists_strict_upper_bound_ord_ge hreg U hU base
  have hB_le : #B ≤ Cardinal.lift.{1} μ :=
    (hB.trans (Cardinal.lift_lt.mpr hα_lt)).le
  obtain ⟨S, hS_ge, hS_card, hS_eqv⟩ :=
    exists_subset_Ici_ord_equiv aleph0_lt_two_pow_continuum.le δ.2 B hB_le
  refine ⟨S, fun a ha ↦ ?_, fun x hx a ha ↦ ?_, hS_card, hS_eqv⟩
  · have hda : δ.1 ≤ a.1 := hS_ge a ha
    have hbd : base.1 ≤ δ.1 := hbase
    exact ⟨(le_max_left α.ord ξ.1.1).trans (hbd.trans hda),
      (le_max_right α.ord ξ.1.1).trans (hbd.trans hda)⟩
  · exact (hU_lt x hx).trans_le (hS_ge a ha)

private lemma card_finsupp_rat_I_eq :
    #({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) =
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  have hI_inf : Infinite I := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨(n : Ordinal.{0}),
      (Ordinal.natCast_lt_omega0 n).trans omega0_lt_two_pow_continuum_ord⟩ : I)) ?_
    intro a b h
    exact Nat.cast_injective (congrArg Subtype.val h)
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ Cardinal.lift.{1} μ :=
    Cardinal.aleph0_le_lift.mpr aleph0_lt_two_pow_continuum.le
  rw [Cardinal.mk_finsupp_lift_of_infinite I ℚ, Cardinal.lift_id' #I, mk_Iio_ord_eq_lift μ]
  have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
  rw [hrat]
  exact max_eq_left hM_inf

private lemma card_sub_Iio_ord_le
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {α : Cardinal.{0}} (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum) :
    #{B : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        ∀ η ∈ B, η.1 < α.ord} ≤
      Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  have hα_ord_lt : α.ord < μ.ord := Cardinal.ord_lt_ord.mpr hα_lt
  let f : {B : Set I // ∀ η ∈ B, η.1 < α.ord} → Set {η : Ordinal.{0} // η < α.ord} :=
    fun B ↦ {η : {η : Ordinal.{0} // η < α.ord} | ⟨η.1, η.2.trans hα_ord_lt⟩ ∈ B.1}
  have hf_inj : Function.Injective f := by
    intro B₁ B₂ hEq
    refine Subtype.ext (Set.ext fun θ ↦ ?_)
    by_cases hθ : θ.1 < α.ord
    · have hmem := Set.ext_iff.mp hEq ⟨θ.1, hθ⟩
      simpa [f] using hmem
    · constructor
      · intro h1
        exact absurd (B₁.2 θ h1) hθ
      · intro h2
        exact absurd (B₂.2 θ h2) hθ
  calc #{B : Set I // ∀ η ∈ B, η.1 < α.ord}
      ≤ #(Set {η : Ordinal.{0} // η < α.ord}) := Cardinal.mk_le_of_injective hf_inj
    _ = (2 : Cardinal.{1}) ^ #{η : Ordinal.{0} // η < α.ord} := Cardinal.mk_set
    _ = (2 : Cardinal.{1}) ^ Cardinal.lift.{1} α := by rw [mk_Iio_ord_eq_lift α]
    _ = Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ α) := by simp
    _ ≤ Cardinal.lift.{1} μ :=
      Cardinal.lift_le.mpr ((Cardinal.le_powerlt 2 hα_lt).trans_eq hcard)

private lemma sep_pairs_of_prescribed
    {α : Cardinal.{0}} (hα_ge : ℵ₀ ≤ α)
    (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum)
    (Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
      ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} → UnitAddCircle))
    (hΦ_pres : ∀ B : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
      (∀ η ∈ B, η.1 < α.ord) →
      ∃ θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
        {η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
          η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
        ∀ v ∈ suppSubmodule
          ({η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
            η.1 < α.ord} \ B),
          Φ v θ = 0)
    (p q : Ultrafilter ℕ) (hpq : p ≠ q) (β₀ γ₀ β₁ γ₁ : Ordinal.{0})
    (hpreβ₀ : Order.IsSuccPrelimit β₀) (hpreγ₀ : Order.IsSuccPrelimit γ₀)
    (hpreβ₁ : Order.IsSuccPrelimit β₁) (hpreγ₁ : Order.IsSuccPrelimit γ₁)
    (hβ₀ : β₀ < α.ord) (hγ₀ : γ₀ < α.ord) (hβ₁ : β₁ < α.ord) (hγ₁ : γ₁ < α.ord)
    (hne₀ : β₀ ≠ γ₀) (hne₁ : β₁ ≠ γ₁) :
    (p : Filter ℕ).limUnder (fun n : ℕ ↦
      Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_ge hβ₀ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩) +
      Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_ge hγ₀ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
    (q : Filter ℕ).limUnder (fun n : ℕ ↦
      Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_ge hβ₁ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩) +
      Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_ge hγ₁ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∧
    (p : Filter ℕ).limUnder (fun n : ℕ ↦
      Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_ge hβ₀ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
      Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_ge hγ₀ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
    (q : Filter ℕ).limUnder (fun n : ℕ ↦
      Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_ge hβ₁ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
      Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_ge hγ₁ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  have hα_ord_lt : α.ord < μ.ord := Cardinal.ord_lt_ord.mpr hα_lt
  let ι (η : Ordinal.{0}) (hη : η < α.ord) (n : ℕ) : I :=
    ⟨η + n, (add_natCast_lt_ord hα_ge hη n).trans hα_ord_lt⟩
  have hval_pi {B : Set I} (θ : I)
      (h1 : {η : I | η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B)
      {x : I} (hx : x ∈ B) :
      Φ (chi x) θ = ((Real.pi : ℝ) : UnitAddCircle) := by
    have hmem : x ∈ {η : I | η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} :=
      h1 ▸ hx
    exact hmem.2
  have hval_zero {B : Set I} (θ : I)
      (h2 : ∀ v ∈ suppSubmodule ({η : I | η.1 < α.ord} \ B), Φ v θ = 0)
      {x : I} (hx_lt : x.1 < α.ord) (hx_not : x ∉ B) :
      Φ (chi x) θ = 0 :=
    h2 (chi x) (chi_mem_suppSubmodule ⟨hx_lt, hx_not⟩)
  by_cases hcase1 : β₁ ≠ β₀ ∧ β₁ ≠ γ₀
  · let B : Set I := Set.range (ι β₁ hβ₁)
    have hB_lt : ∀ η ∈ B, η.1 < α.ord := by
      rintro η ⟨n, rfl⟩
      exact add_natCast_lt_ord hα_ge hβ₁ n
    obtain ⟨θ, h1, h2⟩ := hΦ_pres B hB_lt
    have hB0_not : ∀ n : ℕ, ι β₀ hβ₀ n ∉ B := by
      rintro n ⟨m, hm⟩
      exact add_natCast_ne_add_natCast_of_ne hcase1.1.symm hpreβ₀ hpreβ₁ n m
        (congrArg Subtype.val hm).symm
    have hG0_not : ∀ n : ℕ, ι γ₀ hγ₀ n ∉ B := by
      rintro n ⟨m, hm⟩
      exact add_natCast_ne_add_natCast_of_ne hcase1.2.symm hpreγ₀ hpreβ₁ n m
        (congrArg Subtype.val hm).symm
    have hB1_mem : ∀ n : ℕ, ι β₁ hβ₁ n ∈ B := fun n ↦ ⟨n, rfl⟩
    have hG1_not : ∀ n : ℕ, ι γ₁ hγ₁ n ∉ B := by
      rintro n ⟨m, hm⟩
      exact add_natCast_ne_add_natCast_of_ne hne₁.symm hpreγ₁ hpreβ₁ n m
        (congrArg Subtype.val hm).symm
    have hp_add :
        (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₀ hβ₀ n)) + Φ (chi (ι γ₀ hγ₀ n))) θ = 0 :=
      pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ 0
        (Filter.Eventually.of_forall fun n ↦ by
          change Φ (chi (ι β₀ hβ₀ n)) θ + Φ (chi (ι γ₀ hγ₀ n)) θ = 0
          rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₀ n) (hB0_not n),
            hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₀ n) (hG0_not n), add_zero])
    have hp_sub :
        (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₀ hβ₀ n)) - Φ (chi (ι γ₀ hγ₀ n))) θ = 0 :=
      pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ 0
        (Filter.Eventually.of_forall fun n ↦ by
          change Φ (chi (ι β₀ hβ₀ n)) θ - Φ (chi (ι γ₀ hγ₀ n)) θ = 0
          rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₀ n) (hB0_not n),
            hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₀ n) (hG0_not n), sub_zero])
    have hq_add :
        (q : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₁ hβ₁ n)) + Φ (chi (ι γ₁ hγ₁ n))) θ =
          ((Real.pi : ℝ) : UnitAddCircle) :=
      pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q _ θ _
        (Filter.Eventually.of_forall fun n ↦ by
          change Φ (chi (ι β₁ hβ₁ n)) θ + Φ (chi (ι γ₁ hγ₁ n)) θ = _
          rw [hval_pi θ h1 (hB1_mem n),
            hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₁ n) (hG1_not n), add_zero])
    have hq_sub :
        (q : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₁ hβ₁ n)) - Φ (chi (ι γ₁ hγ₁ n))) θ =
          ((Real.pi : ℝ) : UnitAddCircle) :=
      pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q _ θ _
        (Filter.Eventually.of_forall fun n ↦ by
          change Φ (chi (ι β₁ hβ₁ n)) θ - Φ (chi (ι γ₁ hγ₁ n)) θ = _
          rw [hval_pi θ h1 (hB1_mem n),
            hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₁ n) (hG1_not n), sub_zero])
    exact ⟨fun heq ↦ pi_coe_unitAddCircle_ne_zero (by rw [← hq_add, ← hp_add, heq]),
      fun heq ↦ pi_coe_unitAddCircle_ne_zero (by rw [← hq_sub, ← hp_sub, heq])⟩
  · by_cases hcase2 : γ₁ ≠ β₀ ∧ γ₁ ≠ γ₀
    · let B : Set I := Set.range (ι γ₁ hγ₁)
      have hB_lt : ∀ η ∈ B, η.1 < α.ord := by
        rintro η ⟨n, rfl⟩
        exact add_natCast_lt_ord hα_ge hγ₁ n
      obtain ⟨θ, h1, h2⟩ := hΦ_pres B hB_lt
      have hB0_not : ∀ n : ℕ, ι β₀ hβ₀ n ∉ B := by
        rintro n ⟨m, hm⟩
        exact add_natCast_ne_add_natCast_of_ne hcase2.1.symm hpreβ₀ hpreγ₁ n m
          (congrArg Subtype.val hm).symm
      have hG0_not : ∀ n : ℕ, ι γ₀ hγ₀ n ∉ B := by
        rintro n ⟨m, hm⟩
        exact add_natCast_ne_add_natCast_of_ne hcase2.2.symm hpreγ₀ hpreγ₁ n m
          (congrArg Subtype.val hm).symm
      have hB1_not : ∀ n : ℕ, ι β₁ hβ₁ n ∉ B := by
        rintro n ⟨m, hm⟩
        exact add_natCast_ne_add_natCast_of_ne hne₁ hpreβ₁ hpreγ₁ n m
          (congrArg Subtype.val hm).symm
      have hG1_mem : ∀ n : ℕ, ι γ₁ hγ₁ n ∈ B := fun n ↦ ⟨n, rfl⟩
      have hp_add :
          (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₀ hβ₀ n)) + Φ (chi (ι γ₀ hγ₀ n))) θ = 0 :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ 0
          (Filter.Eventually.of_forall fun n ↦ by
            change Φ (chi (ι β₀ hβ₀ n)) θ + Φ (chi (ι γ₀ hγ₀ n)) θ = 0
            rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₀ n) (hB0_not n),
              hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₀ n) (hG0_not n), add_zero])
      have hp_sub :
          (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₀ hβ₀ n)) - Φ (chi (ι γ₀ hγ₀ n))) θ = 0 :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ 0
          (Filter.Eventually.of_forall fun n ↦ by
            change Φ (chi (ι β₀ hβ₀ n)) θ - Φ (chi (ι γ₀ hγ₀ n)) θ = 0
            rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₀ n) (hB0_not n),
              hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₀ n) (hG0_not n), sub_zero])
      have hq_add :
          (q : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₁ hβ₁ n)) + Φ (chi (ι γ₁ hγ₁ n))) θ =
            ((Real.pi : ℝ) : UnitAddCircle) :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q _ θ _
          (Filter.Eventually.of_forall fun n ↦ by
            change Φ (chi (ι β₁ hβ₁ n)) θ + Φ (chi (ι γ₁ hγ₁ n)) θ = _
            rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₁ n) (hB1_not n),
              hval_pi θ h1 (hG1_mem n), zero_add])
      have hq_sub :
          (q : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₁ hβ₁ n)) - Φ (chi (ι γ₁ hγ₁ n))) θ =
            -((Real.pi : ℝ) : UnitAddCircle) :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q _ θ _
          (Filter.Eventually.of_forall fun n ↦ by
            change Φ (chi (ι β₁ hβ₁ n)) θ - Φ (chi (ι γ₁ hγ₁ n)) θ = _
            rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₁ n) (hB1_not n),
              hval_pi θ h1 (hG1_mem n), zero_sub])
      exact ⟨fun heq ↦ pi_coe_unitAddCircle_ne_zero (by rw [← hq_add, ← hp_add, heq]),
        fun heq ↦ neg_pi_coe_unitAddCircle_ne_zero (by rw [← hq_sub, ← hp_sub, heq])⟩
    · have hβ₁_mem : β₁ = β₀ ∨ β₁ = γ₀ := by
        by_contra! hnot
        exact hcase1 hnot
      have hγ₁_mem : γ₁ = β₀ ∨ γ₁ = γ₀ := by
        by_contra! hnot
        exact hcase2 hnot
      obtain ⟨S, hSp, hSq⟩ := exists_mem_compl_mem_of_ne hpq
      let B : Set I := (ι β₀ hβ₀) '' S
      have hB_lt : ∀ η ∈ B, η.1 < α.ord := by
        rintro η ⟨n, -, rfl⟩
        exact add_natCast_lt_ord hα_ge hβ₀ n
      obtain ⟨θ, h1, h2⟩ := hΦ_pres B hB_lt
      have hG0_not : ∀ n : ℕ, ι γ₀ hγ₀ n ∉ B := by
        rintro n ⟨m, -, hm⟩
        exact add_natCast_ne_add_natCast_of_ne hne₀.symm hpreγ₀ hpreβ₀ n m
          (congrArg Subtype.val hm).symm
      have hpair_not : ∀ (η : Ordinal.{0}) (hpre : Order.IsSuccPrelimit η) (hη : η < α.ord),
          η = β₀ ∨ η = γ₀ → ∀ n ∈ Sᶜ, ι η hη n ∉ B := by
        intro η hpre hη hmem n hn ⟨m, hmS, hm⟩
        rcases hmem with rfl | rfl
        · have hnm : m = n :=
            Nat.cast_injective (add_left_cancel (congrArg Subtype.val hm))
          exact hn (hnm ▸ hmS)
        · exact add_natCast_ne_add_natCast_of_ne hne₀.symm hpre hpreβ₀ n m
            (congrArg Subtype.val hm).symm
      have hp_add :
          (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₀ hβ₀ n)) + Φ (chi (ι γ₀ hγ₀ n))) θ =
            ((Real.pi : ℝ) : UnitAddCircle) :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ _
          (Filter.Eventually.mono hSp fun n hn ↦ by
            change Φ (chi (ι β₀ hβ₀ n)) θ + Φ (chi (ι γ₀ hγ₀ n)) θ = _
            rw [hval_pi θ h1 ⟨n, hn, rfl⟩,
              hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₀ n) (hG0_not n), add_zero])
      have hp_sub :
          (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₀ hβ₀ n)) - Φ (chi (ι γ₀ hγ₀ n))) θ =
            ((Real.pi : ℝ) : UnitAddCircle) :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ _
          (Filter.Eventually.mono hSp fun n hn ↦ by
            change Φ (chi (ι β₀ hβ₀ n)) θ - Φ (chi (ι γ₀ hγ₀ n)) θ = _
            rw [hval_pi θ h1 ⟨n, hn, rfl⟩,
              hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₀ n) (hG0_not n), sub_zero])
      have hq_add :
          (q : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₁ hβ₁ n)) + Φ (chi (ι γ₁ hγ₁ n))) θ = 0 :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q _ θ 0
          (Filter.Eventually.mono hSq fun n hn ↦ by
            change Φ (chi (ι β₁ hβ₁ n)) θ + Φ (chi (ι γ₁ hγ₁ n)) θ = 0
            rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₁ n)
                (hpair_not β₁ hpreβ₁ hβ₁ hβ₁_mem n hn),
              hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₁ n)
                (hpair_not γ₁ hpreγ₁ hγ₁ hγ₁_mem n hn), add_zero])
      have hq_sub :
          (q : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β₁ hβ₁ n)) - Φ (chi (ι γ₁ hγ₁ n))) θ = 0 :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q _ θ 0
          (Filter.Eventually.mono hSq fun n hn ↦ by
            change Φ (chi (ι β₁ hβ₁ n)) θ - Φ (chi (ι γ₁ hγ₁ n)) θ = 0
            rw [hval_zero θ h2 (add_natCast_lt_ord hα_ge hβ₁ n)
                (hpair_not β₁ hpreβ₁ hβ₁ hβ₁_mem n hn),
              hval_zero θ h2 (add_natCast_lt_ord hα_ge hγ₁ n)
                (hpair_not γ₁ hpreγ₁ hγ₁ hγ₁_mem n hn), sub_zero])
      exact ⟨fun heq ↦ pi_coe_unitAddCircle_ne_zero (by rw [← hp_add, ← hq_add, heq]),
        fun heq ↦ pi_coe_unitAddCircle_ne_zero (by rw [← hp_sub, ← hq_sub, heq])⟩

private lemma sep_single_of_prescribed
    {α : Cardinal.{0}} (hα_ge : ℵ₀ ≤ α)
    (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum)
    (Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
      ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} → UnitAddCircle))
    (hΦ_pres : ∀ B : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
      (∀ η ∈ B, η.1 < α.ord) →
      ∃ θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
        {η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
          η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
        ∀ v ∈ suppSubmodule
          ({η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
            η.1 < α.ord} \ B),
          Φ v θ = 0)
    (p : Ultrafilter ℕ) (β γ : Ordinal.{0})
    (hpreβ : Order.IsSuccPrelimit β) (hpreγ : Order.IsSuccPrelimit γ)
    (hβ : β < α.ord) (hγ : γ < α.ord) (hne : β ≠ γ) :
    (p : Filter ℕ).limUnder (fun n : ℕ ↦
      Φ (chi ⟨β + n, (add_natCast_lt_ord hα_ge hβ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
    (p : Filter ℕ).limUnder (fun n : ℕ ↦
      Φ (chi ⟨γ + n, (add_natCast_lt_ord hα_ge hγ n).trans
        (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  have hα_ord_lt : α.ord < μ.ord := Cardinal.ord_lt_ord.mpr hα_lt
  let ι (η : Ordinal.{0}) (hη : η < α.ord) (n : ℕ) : I :=
    ⟨η + n, (add_natCast_lt_ord hα_ge hη n).trans hα_ord_lt⟩
  let B : Set I := Set.range (ι β hβ)
  have hB_lt : ∀ η ∈ B, η.1 < α.ord := by
    rintro η ⟨n, rfl⟩
    exact add_natCast_lt_ord hα_ge hβ n
  obtain ⟨θ, h1, h2⟩ := hΦ_pres B hB_lt
  have hG_not : ∀ n : ℕ, ι γ hγ n ∉ B := by
    rintro n ⟨m, hm⟩
    exact add_natCast_ne_add_natCast_of_ne hne.symm hpreγ hpreβ n m
      (congrArg Subtype.val hm).symm
  have hp_β :
      (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι β hβ n))) θ =
        ((Real.pi : ℝ) : UnitAddCircle) :=
    pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ _
      (Filter.Eventually.of_forall fun n ↦ by
        have hmem : ι β hβ n ∈
            {η : I | η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} :=
          h1 ▸ ⟨n, rfl⟩
        exact hmem.2)
  have hp_γ : (p : Filter ℕ).limUnder (fun n ↦ Φ (chi (ι γ hγ n))) θ = 0 :=
    pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq p _ θ 0
      (Filter.Eventually.of_forall fun n ↦
        h2 (chi (ι γ hγ n)) (chi_mem_suppSubmodule ⟨add_natCast_lt_ord hα_ge hγ n, hG_not n⟩))
  intro heq
  exact pi_coe_unitAddCircle_ne_zero (by rw [← hp_β, heq, hp_γ])

end Helpers

section MainTheorem

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, for every infinite cardinal
$\aleph_0 \le \alpha < 2^{\mathfrak{c}}$, every family
$(p_\xi)_{\omega \le \xi < (2^{\mathfrak{c}}).\mathrm{ord}}$ of pairwise Rudin–Keisler
incomparable selective ultrafilters, and every family $(g_\xi)$ of bounded-support injective
tuple sequences of lengths in $[1, \alpha.\mathrm{ord})$ supported strictly below $\xi$, there exist
pairwise disjoint subsets $A_\xi \subseteq [\alpha.\mathrm{ord}, (2^{\mathfrak{c}}).\mathrm{ord})$
with $|A_\xi| < \mathrm{lift}\,\alpha$ and an injective additive homomorphism
$\Phi : \mathbb{Q}^{((2^{\mathfrak{c}}).\mathrm{ord})} \to+
\mathbb{T}^{(2^{\mathfrak{c}}).\mathrm{ord}}$ such that each $(g_\xi)_\beta$ has $p_\xi$-limit in
$\Phi(\mathbb{Q}^{(I_\xi \cup A_\xi)})$, every subset $B \subseteq \alpha.\mathrm{ord}$ is
realized on a coordinate $\theta$ where $\Phi(\chi_\eta)(\theta) = [\pi]$ on $B$ and $\Phi$
vanishes on $\mathbb{Q}^{(\alpha.\mathrm{ord} \setminus B)}$, and ultrafilter limits of sums,
differences, and single shifted prelimit blocks separate distinct ultrafilters and distinct
prelimit ordinals below $\alpha.\mathrm{ord}$. -/
theorem prop_alpha
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {α : Cardinal.{0}} (hα_ge : ℵ₀ ≤ α)
    (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (hp_sel : ∀ ξ, (p ξ).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (g_seq :
      {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum) (Set.Ico (1 : Ordinal.{0}) α.ord))
    (hg_supp : ∀
      (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1})
      (n : ℕ) (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1})
      (θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
      θ ∈ ((g_seq ξ).g n β).support → θ < ξ.1) :
    ∃ (A : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1} →
        Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
      (Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
        ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} → UnitAddCircle)),
      Pairwise (Disjoint on A) ∧
      (∀ ξ, ∀ a ∈ A ξ, α.ord ≤ a.1) ∧
      (∀ ξ, #(A ξ) < Cardinal.lift.{1} α) ∧
      Function.Injective Φ ∧
      (∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
            Ordinal.omega0 ≤ ξ.1})
          (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
        ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
          Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y)) ∧
      (∀ B : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
        (∀ η ∈ B, η.1 < α.ord) →
        ∃ θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
          {η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
            η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
          ∀ v ∈ suppSubmodule
            ({η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
              η.1 < α.ord} \ B),
            Φ v θ = 0) ∧
      (∀ (p q : Ultrafilter ℕ), p ≠ q →
        ∀ (β₀ γ₀ β₁ γ₁ : Ordinal.{0}),
          Order.IsSuccPrelimit β₀ → Order.IsSuccPrelimit γ₀ →
          Order.IsSuccPrelimit β₁ → Order.IsSuccPrelimit γ₁ →
          ∀ (hβ₀ : β₀ < α.ord) (hγ₀ : γ₀ < α.ord) (hβ₁ : β₁ < α.ord) (hγ₁ : γ₁ < α.ord),
          β₀ ≠ γ₀ → β₁ ≠ γ₁ →
          ((p : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_ge hβ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) +
            Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_ge hγ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
          (q : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_ge hβ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) +
            Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_ge hγ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∧
          (p : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_ge hβ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
            Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_ge hγ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
          (q : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_ge hβ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
            Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_ge hγ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)))) ∧
      (∀ (p : Ultrafilter ℕ) (β γ : Ordinal.{0}),
        Order.IsSuccPrelimit β → Order.IsSuccPrelimit γ →
        ∀ (hβ : β < α.ord) (hγ : γ < α.ord), β ≠ γ →
        (p : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β + n, (add_natCast_lt_ord hα_ge hβ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
        (p : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨γ + n, (add_natCast_lt_ord hα_ge hγ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩))) := by
  classical
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let M : Cardinal.{1} := Cardinal.lift.{1} μ
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let I_ge : Type 1 := {ξ : I // Ordinal.omega0 ≤ ξ.1}
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M :=
    Cardinal.aleph0_le_lift.mpr aleph0_lt_two_pow_continuum.le
  have hα_lt_M : Cardinal.lift.{1} α < M := Cardinal.lift_lt.mpr hα_lt
  have hω_le_α : Ordinal.omega0 ≤ α.ord := Cardinal.omega0_le_ord.mpr hα_ge
  choose B_set _ hB_span hB_li_all using fun ξ : I_ge ↦
    exists_basis_extension_ultrapower_of_support (p ξ) (I := (g_seq ξ).totalSupport)
      (g := fun (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}) (n : ℕ) ↦ (g_seq ξ).g n β)
      (fun β n θ hθ ↦ (g_seq ξ).mem_totalSupport_iff θ |>.mpr ⟨n, β, hθ⟩)
  have hB_card_lt : ∀ ξ : I_ge, #(B_set ξ) < Cardinal.lift.{1} α := fun ξ ↦
    (Cardinal.mk_subtype_le _).trans_lt
      (mk_Iio_lt_lift_of_lt_ord (Set.mem_Ico.mp (g_seq ξ).γ.2).2)
  let wf : WellFounded (· < · : I_ge → I_ge → Prop) :=
    InvImage.wf (fun x : I_ge ↦ x.1.1) (wellFounded_lt (α := Ordinal.{0}))
  let step : ∀ ξ : I_ge, (∀ η : I_ge, η < ξ → {S : Set I // #S < Cardinal.lift.{1} α}) →
      {S : Set I // #S < Cardinal.lift.{1} α} := fun ξ prev ↦
    let U : Set I := ⋃ η : {η : I_ge // η < ξ}, (prev η.1 η.2).1
    have hIdx_lt : #{η : I_ge // η < ξ} < M := by
      let emb : {η : I_ge // η < ξ} → {η : I // η < ξ.1} := fun x ↦ ⟨x.1.1, x.2⟩
      have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : {η : I // η < ξ.1} ↦ z.1) h))
      exact (Cardinal.mk_le_of_injective hemb_inj).trans_lt (mk_subtype_lt_lift_of_lt_ord ξ.1)
    have hU_lt : #U < M :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift hIdx_lt).mpr fun η ↦
        (prev η.1 η.2).2.trans hα_lt_M
    let hex := stage_set_exists hcard hα_lt U hU_lt ξ (B_set ξ) (hB_card_lt ξ)
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.2.1.symm ▸ hB_card_lt ξ⟩
  let A_rec : I_ge → {S : Set I // #S < Cardinal.lift.{1} α} := wf.fix step
  let A : I_ge → Set I := fun ξ ↦ (A_rec ξ).1
  have hU_A_lt : ∀ ξ : I_ge, #(⋃ η : {η : I_ge // η < ξ}, A η.1) < M := fun ξ ↦ by
    let emb : {η : I_ge // η < ξ} → {η : I // η < ξ.1} := fun x ↦ ⟨x.1.1, x.2⟩
    have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : {η : I // η < ξ.1} ↦ z.1) h))
    have hIdx_lt : #{η : I_ge // η < ξ} < M :=
      (Cardinal.mk_le_of_injective hemb_inj).trans_lt (mk_subtype_lt_lift_of_lt_ord ξ.1)
    exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift hIdx_lt).mpr fun η ↦
      (A_rec η.1).2.trans hα_lt_M
  have hex_A (ξ : I_ge) :
      ∃ S : Set I, (∀ a ∈ S, α.ord ≤ a.1 ∧ ξ.1.1 ≤ a.1) ∧
        (∀ x ∈ (⋃ η : {η : I_ge // η < ξ}, A η.1), ∀ a ∈ S, x < a) ∧
        #S = #(B_set ξ) ∧ Nonempty (S ≃ B_set ξ) :=
    stage_set_exists hcard hα_lt (⋃ η : {η : I_ge // η < ξ}, A η.1) (hU_A_lt ξ)
      ξ (B_set ξ) (hB_card_lt ξ)
  have hA_eq (ξ : I_ge) : A ξ = Classical.choose (hex_A ξ) := by
    change (wf.fix step ξ).1 = _
    rw [wf.fix_eq step ξ]
  have hA_spec (ξ : I_ge) :
      (∀ a ∈ A ξ, α.ord ≤ a.1 ∧ ξ.1.1 ≤ a.1) ∧
      (∀ x ∈ (⋃ η : {η : I_ge // η < ξ}, A η.1), ∀ a ∈ A ξ, x < a) ∧
      #(A ξ) = #(B_set ξ) ∧ Nonempty (A ξ ≃ B_set ξ) := by
    rw [hA_eq ξ]
    exact Classical.choose_spec (hex_A ξ)
  have hA_α : ∀ ξ, ∀ a ∈ A ξ, α.ord ≤ a.1 := fun ξ a ha ↦ ((hA_spec ξ).1 a ha).1
  have hA_xi_le : ∀ ξ, ∀ a ∈ A ξ, ξ.1.1 ≤ a.1 := fun ξ a ha ↦ ((hA_spec ξ).1 a ha).2
  have hA_ge : ∀ ξ, ∀ a ∈ A ξ, Ordinal.omega0 ≤ a.1 :=
    fun ξ a ha ↦ hω_le_α.trans (hA_α ξ a ha)
  have hA_card : ∀ ξ, #(A ξ) < Cardinal.lift.{1} α := fun ξ ↦ (A_rec ξ).2
  have hA_disj : Pairwise (Disjoint on A) := by
    intro ξ₁ ξ₂ hne
    refine Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
    rcases lt_or_gt_of_ne (fun hval ↦ hne (Subtype.ext (Subtype.ext hval))) with hlt | hgt
    · have hlt_aa : a < a :=
        (hA_spec ξ₂).2.1 a (Set.mem_iUnion.mpr ⟨⟨ξ₁, hlt⟩, ha₁⟩) a ha₂
      exact lt_irrefl a hlt_aa
    · have hlt_aa : a < a :=
        (hA_spec ξ₁).2.1 a (Set.mem_iUnion.mpr ⟨⟨ξ₂, hgt⟩, ha₂⟩) a ha₁
      exact lt_irrefl a hlt_aa
  let e_ξ : ∀ ξ : I_ge, A ξ ≃ B_set ξ := fun ξ ↦ Classical.choice (hA_spec ξ).2.2.2
  let f : I_ge → ℕ → (I →₀ ℚ) := fun a n ↦
    if ha : ∃ ξ : I_ge, a.1 ∈ A ξ then
      (g_seq ha.choose).g n (e_ξ ha.choose ⟨a.1, ha.choose_spec⟩).1
    else 0
  have hf_eq : ∀ (ξ : I_ge) (a : I) (ha : a ∈ A ξ),
      f ⟨a, hA_ge ξ a ha⟩ = fun n ↦ (g_seq ξ).g n (e_ξ ξ ⟨a, ha⟩).1 := by
    intro ξ a ha
    have hex : ∃ ξ' : I_ge, a ∈ A ξ' := ⟨ξ, ha⟩
    have hξ' : hex.choose = ξ := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec ha
    funext n
    dsimp only [f]
    rw [dite_eq_left hex]
    subst hξ'
    rfl
  have hf_supp : ∀ (a : I_ge) (n : ℕ) (θ : I), θ ∈ (f a n).support → θ.1 < a.1.1 := by
    intro a n θ hθ
    dsimp only [f] at hθ
    split_ifs at hθ with ha
    · have hlt_xi : θ < ha.choose.1 :=
        hg_supp ha.choose n (e_ξ ha.choose ⟨a.1, ha.choose_spec⟩).1 θ hθ
      exact hlt_xi.trans_le (hA_xi_le ha.choose a.1 ha.choose_spec)
    · simp at hθ
  have hA_LI : ∀ ξ : I_ge, LinearIndependent ℚ
      (Sum.elim
        (fun a : A ξ ↦ (f ⟨a.1, hA_ge ξ a.1 a.2⟩ : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
        (fun ν : I ↦ (constSeq (chi ν) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) := by
    intro ξ
    have hcomp :
        Sum.elim
            (fun a : A ξ ↦ (f ⟨a.1, hA_ge ξ a.1 a.2⟩ : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun ν : I ↦ (constSeq (chi ν) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))) =
          (Sum.elim
            (fun b : B_set ξ ↦
              ((fun n ↦ (g_seq ξ).g n b.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun ν : I ↦ (constSeq (chi ν) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) ∘
            Sum.map (e_ξ ξ) id := by
      funext z
      cases z with
      | inl a =>
        simp only [Sum.elim_inl, Function.comp_apply, Sum.map_inl]
        rw [hf_eq ξ a.1 a.2]
      | inr ν => rfl
    rw [hcomp]
    exact (hB_li_all ξ).comp (Sum.map (e_ξ ξ) id)
      ((e_ξ ξ).injective.sumMap Function.injective_id)
  choose φ hφ_ne hφ_lim using fun d : {d : I →₀ ℚ // d ≠ 0} ↦
    transfinite_hom_nonzero μ aleph0_lt_two_pow_continuum.le hp_sel hp_inc
      f hf_supp A hA_ge hA_disj hA_LI d.2
  choose ψ hψ_pres hψ_zero hψ_lim using fun B : {B : Set I // ∀ η ∈ B, η.1 < α.ord} ↦
    transfinite_hom_prescribed (p := p) μ f hf_supp A hA_disj hα_ge hA_α B.1 B.2
  let D : Type 1 := {d : I →₀ ℚ // d ≠ 0}
  let Sub : Type 1 := {B : Set I // ∀ η ∈ B, η.1 < α.ord}
  have hI_mk : #I = M := mk_Iio_ord_eq_lift μ
  have hDS_mk : #(D ⊕ Sub) = #I := by
    rw [hI_mk]
    refine le_antisymm ?_ ?_
    · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have hD_le : #D ≤ M := (Cardinal.mk_subtype_le _).trans_eq card_finsupp_rat_I_eq
      have hSub_le : #Sub ≤ M := card_sub_Iio_ord_le hcard hα_lt
      calc #D + #Sub ≤ M + M := add_le_add hD_le hSub_le
        _ = M := Cardinal.add_eq_self hM_inf
    · rw [← hI_mk]
      let ι : I → D ⊕ Sub := fun θ ↦ Sum.inl ⟨chi θ, by
        intro h0
        have h1 : (1 : ℚ) = 0 := by simpa [chi_apply_self] using DFunLike.congr_fun h0 θ
        exact one_ne_zero h1⟩
      refine Cardinal.mk_le_of_injective (f := ι) fun θ₁ θ₂ h ↦ ?_
      have hchi : chi θ₁ = chi θ₂ := congrArg Subtype.val (Sum.inl.inj h)
      exact Finsupp.single_left_injective one_ne_zero hchi
  obtain ⟨e_idx⟩ := Cardinal.eq.mp hDS_mk.symm
  let H : I → ((I →₀ ℚ) →+ UnitAddCircle) := fun θ ↦
    Sum.elim φ ψ (e_idx θ)
  let Φ : (I →₀ ℚ) →+ (I → UnitAddCircle) := inducedTorusHom H
  have hΦ_inj : Function.Injective Φ := by
    refine injective_inducedTorusHom fun d hd ↦ ?_
    refine ⟨e_idx.symm (Sum.inl ⟨d, hd⟩), ?_⟩
    simp only [H, Equiv.apply_symm_apply, Sum.elim_inl]
    exact hφ_ne ⟨d, hd⟩
  have hΦ_lim_A : ∀ (ξ : I_ge) (a : I) (ha : a ∈ A ξ) (N : ℕ), 0 < N →
      Filter.Tendsto (fun n ↦ Φ (((N : ℚ)⁻¹) • f ⟨a, hA_ge ξ a ha⟩ n))
        (p ξ : Filter ℕ) (𝓝 (Φ (((N : ℚ)⁻¹) • chi a))) := by
    intro ξ a ha N hN
    refine tendsto_pi_nhds.mpr fun θ ↦ ?_
    simp only [Φ, inducedTorusHom_apply, H]
    cases hθ : e_idx θ with
    | inl d => exact hφ_lim d ξ a ha N hN
    | inr B => exact hψ_lim B ξ a ha N hN
  have hΦ_plim : ∀ (ξ : I_ge) (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
      ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
        Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y) := by
    intro ξ β
    let B_seq : Set (ℕ → (I →₀ ℚ)) :=
      Set.range (fun a : A ξ ↦ f ⟨a.1, hA_ge ξ a.1 a.2⟩) ∪
        Set.range (fun ν : (g_seq ξ).totalSupport ↦ constSeq (chi ν.1))
    let M_sub : Submodule ℚ (ℕ → (I →₀ ℚ)) :=
      Submodule.span ℚ
        (Set.range (fun β' : {β : Ordinal.{0} // β < (g_seq ξ).γ.1} ↦ fun n ↦ (g_seq ξ).g n β'))
    have hM_span : ∀ h ∈ M_sub, (h : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) ∈
        Submodule.span ℚ (Filter.Germ.ofFun (l := (p ξ : Filter ℕ)) '' B_seq) := by
      have himg_mk :
          Filter.Germ.ofFun (l := (p ξ : Filter ℕ)) '' B_seq =
            Set.range (Sum.elim
              (fun b : B_set ξ ↦
                ((fun n ↦ (g_seq ξ).g n b.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
              (fun ν : (g_seq ξ).totalSupport ↦
                (constSeq (chi ν.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) := by
        ext u
        constructor
        · rintro ⟨s, (⟨a, rfl⟩ | ⟨ν, rfl⟩), rfl⟩
          · refine ⟨Sum.inl (e_ξ ξ a), ?_⟩
            simp only [Sum.elim_inl]
            exact congrArg (Filter.Germ.ofFun (l := (p ξ : Filter ℕ))) (hf_eq ξ a.1 a.2).symm
          · exact ⟨Sum.inr ν, rfl⟩
        · rintro ⟨(b | ν), rfl⟩
          · refine ⟨f ⟨((e_ξ ξ).symm b).1, hA_ge ξ _ ((e_ξ ξ).symm b).2⟩,
              Or.inl ⟨(e_ξ ξ).symm b, rfl⟩, ?_⟩
            rw [hf_eq ξ ((e_ξ ξ).symm b).1 ((e_ξ ξ).symm b).2, Equiv.apply_symm_apply]
            simp only [Sum.elim_inl]
          · exact ⟨constSeq (chi ν.1), Or.inr ⟨ν, rfl⟩, rfl⟩
      intro x hx
      dsimp only [M_sub] at hx
      rw [himg_mk, hB_span ξ]
      refine Submodule.span_induction (p := fun (y : ℕ → (I →₀ ℚ)) _ ↦
          (y : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) ∈ Submodule.span ℚ _)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨β', rfl⟩
        exact Submodule.subset_span (Or.inl ⟨β', rfl⟩)
      · rw [Filter.Germ.coe_zero]
        exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [Filter.Germ.coe_add]
        exact Submodule.add_mem _ hx₁ hx₂
      · intro c x₁ _ hx₁
        rw [Filter.Germ.coe_smul]
        exact Submodule.smul_mem _ c hx₁
    let a_lim : ℕ → (ℕ → (I →₀ ℚ)) → (I → UnitAddCircle) := fun N h ↦
      if h₁ : ∃ x : A ξ, f ⟨x.1, hA_ge ξ x.1 x.2⟩ = h then
        Φ (((N : ℚ)⁻¹) • chi h₁.choose.1)
      else if h₂ : ∃ ν : (g_seq ξ).totalSupport, constSeq (chi ν.1) = h then
        Φ (((N : ℚ)⁻¹) • chi h₂.choose.1)
      else 0
    have ha_tend : ∀ h ∈ B_seq, ∀ N : ℕ, 0 < N →
        Filter.Tendsto (fun n ↦ Φ (((N : ℚ)⁻¹) • h n)) (p ξ : Filter ℕ) (𝓝 (a_lim N h)) := by
      intro h hh N hN
      dsimp only [a_lim]
      rcases hh with ⟨x, rfl⟩ | ⟨ν, rfl⟩
      · have h₁ : ∃ x' : A ξ, f ⟨x'.1, hA_ge ξ x'.1 x'.2⟩ = f ⟨x.1, hA_ge ξ x.1 x.2⟩ := ⟨x, rfl⟩
        rw [dite_eq_left h₁]
        have hx'_eq : h₁.choose = x := by
          have hinj := (hA_LI ξ).injective
          have hmk :
              (f ⟨h₁.choose.1, hA_ge ξ h₁.choose.1 h₁.choose.2⟩ :
                  Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) =
                (f ⟨x.1, hA_ge ξ x.1 x.2⟩ : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) :=
            congrArg (Filter.Germ.ofFun (l := (p ξ : Filter ℕ))) h₁.choose_spec
          exact Sum.inl.inj (hinj (a₁ := Sum.inl h₁.choose) (a₂ := Sum.inl x) hmk)
        rw [hx'_eq]
        exact hΦ_lim_A ξ x.1 x.2 N hN
      · by_cases h₁ : ∃ x' : A ξ, f ⟨x'.1, hA_ge ξ x'.1 x'.2⟩ = constSeq (chi ν.1)
        · exfalso
          have hinj := (hA_LI ξ).injective
          have hmk :
              (f ⟨h₁.choose.1, hA_ge ξ h₁.choose.1 h₁.choose.2⟩ :
                  Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) =
                (constSeq (chi ν.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) :=
            congrArg (Filter.Germ.ofFun (l := (p ξ : Filter ℕ))) h₁.choose_spec
          exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl h₁.choose) (a₂ := Sum.inr ν.1) hmk)
        · have h₂ : ∃ ν' : (g_seq ξ).totalSupport, constSeq (chi ν'.1) = constSeq (chi ν.1) :=
            ⟨ν, rfl⟩
          rw [dite_eq_right h₁, dite_eq_left h₂]
          have hfun : (fun n ↦ Φ (((N : ℚ)⁻¹) • constSeq (chi ν.1) n)) =
              fun _ ↦ Φ (((N : ℚ)⁻¹) • chi h₂.choose.1) := by
            funext n
            have hconst := congrFun h₂.choose_spec n
            simp only [constSeq_apply] at hconst
            simp only [constSeq_apply, hconst]
          rw [hfun]
          exact tendsto_const_nhds
    have hmem_M : (fun n ↦ (g_seq ξ).g n β) ∈ M_sub :=
      Submodule.subset_span ⟨β, rfl⟩
    obtain ⟨y, hy_mem, hy_tend⟩ :=
      prop_plim_mem_addSubgroup_closure (p ξ) Φ M_sub B_seq hM_span a_lim ha_tend _ hmem_M
    have hcl_sub :
        AddSubgroup.closure
            {g : I → UnitAddCircle | ∃ N : ℕ, 0 < N ∧ ∃ h ∈ B_seq, g = a_lim N h} ≤
          (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ := by
      rw [← addSubgroup_closure_div_chi_eq Φ ((g_seq ξ).totalSupport ∪ A ξ)]
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨N, hN, h, hhB, rfl⟩
      dsimp only [a_lim]
      split_ifs with h₁ h₂
      · exact ⟨N, hN, h₁.choose.1, Or.inr h₁.choose.2, rfl⟩
      · exact ⟨N, hN, h₂.choose.1, Or.inl h₂.choose.2, rfl⟩
      · exfalso
        rcases hhB with ⟨x, rfl⟩ | ⟨ν, rfl⟩
        · exact h₁ ⟨x, rfl⟩
        · exact h₂ ⟨ν, rfl⟩
    exact ⟨y, hcl_sub hy_mem, hy_tend⟩
  have hΦ_pres : ∀ B : Set I, (∀ η ∈ B, η.1 < α.ord) →
      ∃ θ : I,
        {η : I | η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
        ∀ v ∈ suppSubmodule ({η : I | η.1 < α.ord} \ B), Φ v θ = 0 := by
    intro B hB
    refine ⟨e_idx.symm (Sum.inr ⟨B, hB⟩), ?_, ?_⟩
    · simpa [Φ, inducedTorusHom_apply, H] using hψ_pres ⟨B, hB⟩
    · intro v hv
      simpa [Φ, inducedTorusHom_apply, H] using hψ_zero ⟨B, hB⟩ v hv
  refine ⟨A, Φ, hA_disj, hA_α, hA_card, hΦ_inj, hΦ_plim, hΦ_pres, ?_, ?_⟩
  · intro p q hpq β₀ γ₀ β₁ γ₁ hpreβ₀ hpreγ₀ hpreβ₁ hpreγ₁ hβ₀ hγ₀ hβ₁ hγ₁ hne₀ hne₁
    exact sep_pairs_of_prescribed hα_ge hα_lt Φ hΦ_pres p q hpq β₀ γ₀ β₁ γ₁
      hpreβ₀ hpreγ₀ hpreβ₁ hpreγ₁ hβ₀ hγ₀ hβ₁ hγ₁ hne₀ hne₁
  · intro p β γ hpreβ hpreγ hβ hγ hne
    exact sep_single_of_prescribed hα_ge hα_lt Φ hΦ_pres p β γ hpreβ hpreγ hβ hγ hne

end MainTheorem

end Papers.arxiv_2210_08688
