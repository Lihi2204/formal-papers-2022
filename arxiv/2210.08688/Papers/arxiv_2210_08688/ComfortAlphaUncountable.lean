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
public import PaperLib.Topology.Compactness.PCompact
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2210_08688.CardinalComfortBase

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2210_08688.ComfortAlphaProp
import Papers.arxiv_2210_08688.Defs
import Papers.arxiv_2210_08688.UltrapowerPLim

/-!
# Comfort's Question for Uncountable $\alpha < 2^{\mathfrak{c}}$

This module formalizes Section 4.2 (`\label{Lemaalpha}` and Theorem 4.7 for
$\aleph_0 < \alpha < 2^{\mathfrak{c}}$) of `arXiv:2210.08688v1`: under the cardinal arithmetic
assumption $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and the existence of $2^{\mathfrak{c}}$
pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$, for every uncountable
cardinal $\aleph_0 < \alpha < 2^{\mathfrak{c}}$ there exists a torsion-free Hausdorff topological
Abelian group $G$ whose powers $G^\gamma$ are countably compact for all $\gamma < \alpha$ while
$G^\alpha$ fails to be countably compact.

## Main declarations

- `Papers.arxiv_2210_08688.lema_alpha`: transfinite construction of the monotone support chain
  $(K_\xi)_{\xi < 2^{\mathfrak{c}}}$, forbidden-coordinate chain
  $(S_\xi)_{\xi < 2^{\mathfrak{c}}}$, caught-ultrafilter chain $(P_\xi)_{\xi < 2^{\mathfrak{c}}}$,
  and diagonalization selector $(\lambda_\xi)_{\xi < 2^{\mathfrak{c}}}$ satisfying properties
  (i)–(vii) of `\label{Lemaalpha}`.
- `Papers.arxiv_2210_08688.comfort_uncountable_lt`: existence of the `Type`-level torsion-free
  Hausdorff topological Abelian group $G$ answering Comfort's question for every uncountable
  $\aleph_0 < \alpha < 2^{\mathfrak{c}}$.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 4.2:
  - Lemma -> `Papers.arxiv_2210_08688.lema_alpha`
  - Final theorem of Section 4.2 ($\aleph_0 < \alpha < 2^{\mathfrak{c}}$) ->
    `Papers.arxiv_2210_08688.comfort_uncountable_lt`

## Formalization Notes

- As documented in `Papers/arxiv_2210_08688/CardinalComfortBase.lean`
  (`counterexample_lemaalpha_aleph0`), `BoundedTupleSeq` indexes tuple lengths over
  $[1, \alpha.\mathrm{ord})$ rather than $[\omega, \alpha.\mathrm{ord})$. In `lema_alpha`, the
  stage selection is represented sharply as `Option` (`some ν` vs. `none` when every
  bounded-support tuple sequence supported in $K_\xi$ has already been enumerated at an earlier
  stage), since when e.g. $2^{\mathfrak{c}} = \mathfrak{c}^+$ and $\alpha \le \mathfrak{c}$ all
  sequences supported in $K_\xi$ can be exhausted before stage $2^{\mathfrak{c}}$.
-/

public section

open Filter Function Set Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

section Helpers

private abbrev twoPowC : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum

private abbrev twoPowCLift : Cardinal.{1} := Cardinal.lift.{1} twoPowC

private abbrev OrdI : Type 1 := {θ : Ordinal.{0} // θ < twoPowC.ord}

private abbrev OrdIGe : Type 1 := {ξ : OrdI // Ordinal.omega0 ≤ ξ.1}

private lemma aleph0_le_lift_twoPowC : (ℵ₀ : Cardinal.{1}) ≤ twoPowCLift :=
  Cardinal.aleph0_le_lift.mpr aleph0_lt_two_pow_continuum.le

private lemma mk_ordI_eq : #OrdI = twoPowCLift :=
  mk_Iio_ord_eq_lift twoPowC

private lemma mk_ordIGe_eq : #OrdIGe = twoPowCLift := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_ordI_eq) ?_
  rw [← mk_ordI_eq]
  refine Cardinal.mk_le_of_injective
    (f := fun θ : OrdI ↦ (⟨⟨Ordinal.omega0 + θ.1,
      Ordinal.isPrincipal_add_ord aleph0_lt_two_pow_continuum.le
        omega0_lt_two_pow_continuum_ord θ.2⟩,
      le_self_add⟩ : OrdIGe)) ?_
  intro a b h
  exact Subtype.ext (add_left_cancel (congrArg (fun x : OrdIGe ↦ x.1.1) h))

private lemma mk_finsupp_rat_twoPowC : #(OrdI →₀ ℚ) = twoPowCLift := by
  have hI_inf : Infinite OrdI := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨(n : Ordinal.{0}),
      (Ordinal.natCast_lt_omega0 n).trans omega0_lt_two_pow_continuum_ord⟩ : OrdI)) ?_
    intro a b h
    exact Nat.cast_injective (congrArg Subtype.val h)
  rw [Cardinal.mk_finsupp_lift_of_infinite OrdI ℚ, Cardinal.lift_id' #OrdI, mk_ordI_eq]
  have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
  rw [hrat]
  exact max_eq_left aleph0_le_lift_twoPowC

private lemma wf_ordI_lt : WellFounded (· < · : OrdI → OrdI → Prop) :=
  InvImage.wf Subtype.val wellFounded_lt

private lemma wf_ordIGe_lt : WellFounded (· < · : OrdIGe → OrdIGe → Prop) :=
  InvImage.wf (fun x : OrdIGe ↦ x.1.1) wellFounded_lt

private def zeroI : OrdI :=
  ⟨0, Ordinal.omega0_pos.trans omega0_lt_two_pow_continuum_ord⟩

private def succI (ξ : OrdI) : OrdI :=
  ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord aleph0_lt_two_pow_continuum.le).add_one_lt ξ.2⟩

private lemma lt_succI (ξ : OrdI) : ξ < succI ξ := by
  change ξ.1 < ξ.1 + 1
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ ξ.1

private lemma lt_succI_iff (η ξ : OrdI) : η < succI ξ ↔ η ≤ ξ := by
  change η.1 < ξ.1 + 1 ↔ η.1 ≤ ξ.1
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ_iff

private lemma succI_ne_zero (η : OrdI) : succI η ≠ zeroI := by
  intro h
  have h1 : η.1 + 1 = 0 := congrArg Subtype.val h
  rw [← Order.succ_eq_add_one] at h1
  exact Order.succ_ne_bot η.1 h1

private lemma succI_injective : Function.Injective succI := by
  intro a b h
  have h1 : a.1 + 1 = b.1 + 1 := congrArg Subtype.val h
  rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at h1
  exact Subtype.ext (le_antisymm (Order.succ_le_succ_iff.mp h1.le)
    (Order.succ_le_succ_iff.mp h1.ge))

private lemma isSuccLimit_of_ne_zero_not_succI {ξ : OrdI} (h0 : ξ ≠ zeroI)
    (hs : ¬ ∃ η : OrdI, succI η = ξ) : Order.IsSuccLimit ξ.1 := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit ξ.1 with hz | ⟨b, hb⟩ | hlim
  · exact absurd (Subtype.ext hz) h0
  · exfalso
    have hb_lt : b < twoPowC.ord := (Order.lt_succ b).trans (hb.symm ▸ ξ.2)
    refine hs ⟨⟨b, hb_lt⟩, Subtype.ext ?_⟩
    change b + 1 = ξ.1
    rw [← Order.succ_eq_add_one]
    exact hb
  · exact hlim

private lemma pi_unitAddCircle_tendsto_limUnder {ι : Type*} (p : Ultrafilter ℕ)
    (u : ℕ → (ι → UnitAddCircle)) :
    Filter.Tendsto u (p : Filter ℕ) (𝓝 ((p : Filter ℕ).limUnder u)) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' (p.map u)
    (Filter.mem_map.mpr (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _))
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private lemma pi_unitAddCircle_limUnder_sub {ι : Type*} (p : Ultrafilter ℕ)
    (u v : ℕ → (ι → UnitAddCircle)) :
    (p : Filter ℕ).limUnder (fun n ↦ u n - v n) =
      (p : Filter ℕ).limUnder u - (p : Filter ℕ).limUnder v :=
  ((pi_unitAddCircle_tendsto_limUnder p u).sub
    (pi_unitAddCircle_tendsto_limUnder p v)).limUnder_eq

private lemma mk_ordI_head_eq (α : Cardinal.{0}) (hα : α < twoPowC) :
    #{θ : OrdI | θ.1 < α.ord} = Cardinal.lift.{1} α := by
  have hord : α.ord < twoPowC.ord := Cardinal.ord_lt_ord.mpr hα
  let e : {θ : OrdI | θ.1 < α.ord} ≃ {θ : Ordinal.{0} // θ < α.ord} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.trans hord⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr e, mk_Iio_ord_eq_lift α]

private lemma card_isSuccLimit_lt_ord {α : Cardinal.{0}} (hα_gt : ℵ₀ < α) :
    #{β : Ordinal.{0} // Order.IsSuccLimit β ∧ β < α.ord} = Cardinal.lift.{1} α := by
  refine le_antisymm ?_ ?_
  · rw [← mk_Iio_ord_eq_lift α]
    exact Cardinal.mk_le_of_injective
      (f := fun β : {β : Ordinal.{0} // Order.IsSuccLimit β ∧ β < α.ord} ↦
        (⟨β.1, β.2.2⟩ : {η : Ordinal.{0} // η < α.ord}))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  · rw [← mk_Iio_ord_eq_lift α]
    let f : {η : Ordinal.{0} // η < α.ord} →
        {β : Ordinal.{0} // Order.IsSuccLimit β ∧ β < α.ord} := fun η ↦
      ⟨Ordinal.omega0 * (η.1 + 1),
        by
          rw [mul_add, mul_one]
          exact Ordinal.isSuccLimit_add (Ordinal.omega0 * η.1) Ordinal.isSuccLimit_omega0,
        by
          rw [Cardinal.lt_ord, Ordinal.card_mul, Ordinal.card_add, Ordinal.card_omega0,
            Ordinal.card_one]
          have h1 : (1 : Cardinal.{0}) < α := Cardinal.one_lt_aleph0.trans hα_gt
          have hη : η.1.card < α := Cardinal.lt_ord.mp η.2
          exact Cardinal.mul_lt_of_lt hα_gt.le hα_gt
            (Cardinal.add_lt_of_lt hα_gt.le hη h1)⟩
    refine Cardinal.mk_le_of_injective (f := f) fun η₁ η₂ h ↦ ?_
    have heq : Ordinal.omega0 * (η₁.1 + 1) = Ordinal.omega0 * (η₂.1 + 1) :=
      congrArg Subtype.val h
    rcases lt_trichotomy η₁.1 η₂.1 with hlt | he | hgt
    · exfalso
      have hsucc : η₁.1 + 1 < η₂.1 + 1 := by
        rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
        exact Order.succ_lt_succ_iff.mpr hlt
      exact (mul_lt_mul_of_pos_left hsucc Ordinal.omega0_pos).ne heq
    · exact Subtype.ext he
    · exfalso
      have hsucc : η₂.1 + 1 < η₁.1 + 1 := by
        rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]
        exact Order.succ_lt_succ_iff.mpr hgt
      exact (mul_lt_mul_of_pos_left hsucc Ordinal.omega0_pos).ne heq.symm

private lemma card_finsupp_rat_lt_of_card_lt {S : Set OrdI} {α : Cardinal.{0}}
    (hα_gt : ℵ₀ < α) (hS : #S < Cardinal.lift.{1} α) :
    #(S →₀ ℚ) < Cardinal.lift.{1} α := by
  have h0_lift : (ℵ₀ : Cardinal.{1}) < Cardinal.lift.{1} α := by
    have hlt : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} α :=
      Cardinal.lift_lt.mpr hα_gt
    rwa [Cardinal.lift_aleph0] at hlt
  rcases finite_or_infinite S with hfin | hinf
  · have : Countable (S → ℚ) := inferInstance
    have hle1 : #(S →₀ ℚ) ≤ #(S → ℚ) := Cardinal.mk_le_of_injective DFunLike.coe_injective
    have hle2 : #(S → ℚ) ≤ (ℵ₀ : Cardinal.{1}) := Cardinal.mk_le_aleph0
    exact (hle1.trans hle2).trans_lt h0_lift
  · rw [Cardinal.mk_finsupp_lift_of_infinite S ℚ]
    have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
    have hs : Cardinal.lift.{0, 1} #S = #S := Cardinal.lift_id' #S
    rw [hrat, hs]
    exact max_lt hS h0_lift

private lemma finsupp_subtypeDomain_eq_imp_eq {K : Set OrdI} {d₁ d₂ : OrdI →₀ ℚ}
    (hd₁ : d₁ ∈ suppSubmodule K) (hd₂ : d₂ ∈ suppSubmodule K)
    (heq : d₁.subtypeDomain (· ∈ K) = d₂.subtypeDomain (· ∈ K)) : d₁ = d₂ := by
  ext θ
  by_cases hθ : θ ∈ K
  · have h := DFunLike.congr_fun heq ⟨θ, hθ⟩
    simpa only [Finsupp.subtypeDomain_apply] using h
  · have h1 : θ ∉ d₁.support := fun hs ↦ hθ (mem_suppSubmodule_iff.mp hd₁ hs)
    have h2 : θ ∉ d₂.support := fun hs ↦ hθ (mem_suppSubmodule_iff.mp hd₂ hs)
    rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]

private lemma card_iUnion_le_of_forall_le {ι : Type 1} {F : ι → Set OrdI} {B : Cardinal.{1}}
    (hB_inf : (ℵ₀ : Cardinal.{1}) ≤ B) (hι : #ι ≤ B) (hF : ∀ i, #(F i) ≤ B) :
    #(⋃ i, F i) ≤ B := by
  let g : (Σ i : ι, F i) → ⋃ i, F i := fun p ↦ ⟨p.2.1, Set.mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  have hle : #(⋃ i, F i) ≤ #(Σ i : ι, F i) := Cardinal.mk_le_of_surjective hg
  calc #(⋃ i, F i) ≤ Cardinal.sum (fun i : ι ↦ #(F i)) := by
        simpa [Cardinal.mk_sigma] using hle
    _ ≤ Cardinal.sum (fun _ : ι ↦ B) := Cardinal.sum_le_sum _ _ hF
    _ = #ι * B := by simp only [Cardinal.sum_const, Cardinal.lift_id]
    _ ≤ B * B := mul_le_mul' hι le_rfl
    _ = B := Cardinal.mul_eq_self hB_inf

private lemma add_le_of_le_of_aleph0_le {a b M : Cardinal.{1}} (hM : (ℵ₀ : Cardinal.{1}) ≤ M)
    (ha : a ≤ M) (hb : b ≤ M) : a + b ≤ M :=
  (add_le_add ha hb).trans_eq (Cardinal.add_eq_self hM)

private lemma mk_subtype_lt_mono {ξ₁ ξ₂ : OrdI} (h : ξ₁ ≤ ξ₂) :
    #{ζ : OrdI // ζ < ξ₁} ≤ #{ζ : OrdI // ζ < ξ₂} :=
  Cardinal.mk_le_of_injective
    (f := fun x : {ζ : OrdI // ζ < ξ₁} ↦ ⟨x.1, x.2.trans_le h⟩)
    (fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))

private lemma mono_of_succ_of_lim {F : OrdI → Set OrdI}
    (hsucc : ∀ η, F η ⊆ F (succI η))
    (hlim : ∀ ξ, Order.IsSuccLimit ξ.1 → F ξ = ⋃ η : {η : OrdI // η < ξ}, F η.1) :
    Monotone F := by
  have hlt : ∀ ξ η : OrdI, η < ξ → F η ⊆ F ξ := by
    intro ξ
    induction ξ using wf_ordI_lt.induction with
    | h ξ ih =>
      intro η hηξ
      by_cases h0 : ξ = zeroI
      · rw [h0] at hηξ
        change η.1 < ⊥ at hηξ
        exact absurd hηξ not_lt_bot
      · by_cases hs : ∃ ζ, succI ζ = ξ
        · rcases hs with ⟨ζ, rfl⟩
          rcases eq_or_lt_of_le ((lt_succI_iff η ζ).mp hηξ) with rfl | hlt_ζ
          · exact hsucc η
          · exact (ih ζ (lt_succI ζ) η hlt_ζ).trans (hsucc ζ)
        · rw [hlim ξ (isSuccLimit_of_ne_zero_not_succI h0 hs)]
          exact Set.subset_iUnion (fun x : {x : OrdI // x < ξ} ↦ F x.1) ⟨η, hηξ⟩
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt_ab
  · exact Subset.rfl
  · exact hlt b a hlt_ab

end Helpers

section LemaAlphaSection

private structure LemaAlphaStage (α : Cardinal.{0}) : Type 1 where
  K : Set OrdI
  S : Set OrdI
  lam_opt : Option OrdIGe
  head_sub : {θ : OrdI | θ.1 < α.ord} ⊆ K
  card_K_lt : #K < twoPowCLift
  card_S_lt : #S < twoPowCLift

/-- Transfinite construction for uncountable $\aleph_0 < \alpha < 2^{\mathfrak{c}}$ producing
monotone chains $(K_\xi)$, $(S_\xi)$, $(P_\xi)$ and diagonalization selectors $\lambda_\xi$
satisfying all properties of the saturation lemma (using `Option` for the stage selector). -/
theorem lema_alpha
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {α : Cardinal.{0}} (hα_gt : ℵ₀ < α)
    (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (g_seq : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico (1 : Ordinal.{0}) α.ord))
    (hg_rep : ∀ s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico (1 : Ordinal.{0}) α.ord),
      #{ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1} | g_seq ξ = s} =
        Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum))
    {A : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}}
    (hA_disj : Pairwise (Disjoint on A))
    (hA_card : ∀ ξ, #(A ξ) < Cardinal.lift.{1} α)
    {Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
      ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        UnitAddCircle)}
    (hΦ_inj : Function.Injective Φ)
    (hΦ_plim : ∀ (ξ : {ξ : {θ : Ordinal.{0} //
          θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // Ordinal.omega0 ≤ ξ.1})
        (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
      ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
        Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y))
    (hΦ_pres : ∀ B : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
      (∀ η ∈ B, η.1 < α.ord) →
      ∃ θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
        {η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
          η.1 < α.ord ∧ Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
        ∀ v ∈ suppSubmodule
          ({η : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
            η.1 < α.ord} \ B),
          Φ v θ = 0)
    (hΦ_sep_sub : ∀ (q₁ q₂ : Ultrafilter ℕ), q₁ ≠ q₂ →
      ∀ (β₀ γ₀ β₁ γ₁ : Ordinal.{0}),
        Order.IsSuccPrelimit β₀ → Order.IsSuccPrelimit γ₀ →
        Order.IsSuccPrelimit β₁ → Order.IsSuccPrelimit γ₁ →
        ∀ (hβ₀ : β₀ < α.ord) (hγ₀ : γ₀ < α.ord) (hβ₁ : β₁ < α.ord) (hγ₁ : γ₁ < α.ord),
        β₀ ≠ γ₀ → β₁ ≠ γ₁ →
        (q₁ : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_gt.le hβ₀ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
          Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_gt.le hγ₀ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
        (q₂ : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_gt.le hβ₁ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
          Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_gt.le hγ₁ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩))) :
    ∃ (K S : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
      (P : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        Set (Ultrafilter ℕ))
      (lam_opt : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        Option {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1}),
      Monotone K ∧
      Monotone S ∧
      Monotone P ∧
      K ⟨0, Ordinal.omega0_pos.trans omega0_lt_two_pow_continuum_ord⟩ =
        {θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
          θ.1 < α.ord} ∧
      (∀ ξ, #(K ξ) ≤ #{η : {θ : Ordinal.{0} //
          θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // η < ξ} + Cardinal.lift.{1} α) ∧
      (∀ ξ, Cardinal.lift.{1} #(P ξ) ≤ #{η : {θ : Ordinal.{0} //
          θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // η < ξ} + Cardinal.lift.{1} α) ∧
      (∀ ξ, #(S ξ) ≤ #{η : {θ : Ordinal.{0} //
          θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // η < ξ} + Cardinal.lift.{1} α) ∧
      (∀ ξ, #(K ξ) < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      (∀ ξ, Cardinal.lift.{1} #(P ξ) <
        Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      (∀ ξ, #(S ξ) < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      (∀ ξ, Disjoint (K ξ) (S ξ)) ∧
      (∀ ξ, ∀ θ ∈ S ξ, α.ord ≤ θ.1) ∧
      (∀ ξ, P ξ ⊆ {q : Ultrafilter ℕ | q.IsFree ∧ ∀ (θ : Ordinal.{0}),
        Order.IsSuccLimit θ → ∀ (hθ : θ < α.ord),
          (q : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨θ + n, (add_natCast_lt_ord hα_gt.le hθ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∈ Φ.range}) ∧
      (∀ ξ q, q ∈ P ξ ↔
        (q.IsFree ∧ ∀ (θ : Ordinal.{0}), Order.IsSuccLimit θ → ∀ (hθ : θ < α.ord),
          (q : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨θ + n, (add_natCast_lt_ord hα_gt.le hθ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∈ Φ.range) ∧
        ∃ (β₁ β₂ : Ordinal.{0}) (hβ₁ : β₁ < α.ord) (hβ₂ : β₂ < α.ord),
          Order.IsSuccLimit β₁ ∧ Order.IsSuccLimit β₂ ∧ β₁ < β₂ ∧
          (q : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_gt.le hβ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
            Φ (chi ⟨β₂ + n, (add_natCast_lt_ord hα_gt.le hβ₂ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∈
            (suppSubmodule (K ξ)).toAddSubgroup.map Φ) ∧
      (∀ ξ, ∀ q ∈ P ξ, ∃ (β : Ordinal.{0}) (hβ : β < α.ord), Order.IsSuccLimit β ∧
        (q : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β + n, (add_natCast_lt_ord hα_gt.le hβ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∉
          (suppSubmodule (S ξ)ᶜ).toAddSubgroup.map Φ) ∧
      (∀ ξ, match lam_opt ξ with
        | some ν =>
          (g_seq ν).totalSupport ⊆ K ξ ∧
          (∀ η < ξ, ∀ ν', lam_opt η = some ν' → g_seq ν ≠ g_seq ν') ∧
          (∃ δ, g_seq ν = g_seq δ ∧ ∀ γ, (g_seq γ).totalSupport ⊆ K ξ →
            (∀ η < ξ, ∀ ν', lam_opt η = some ν' → g_seq γ ≠ g_seq ν') → δ ≤ γ) ∧
          ∀ β : {β : Ordinal.{0} // β < (g_seq ν).γ.1},
            ∃ y ∈ (suppSubmodule (K ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord
              aleph0_lt_two_pow_continuum.le).add_one_lt ξ.2⟩)).toAddSubgroup.map Φ,
              Filter.Tendsto (fun n ↦ Φ ((g_seq ν).g n β)) (p ν : Filter ℕ) (𝓝 y)
        | none =>
          K ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord
            aleph0_lt_two_pow_continuum.le).add_one_lt ξ.2⟩ = K ξ ∧
          ∀ s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
              (Set.Ico (1 : Ordinal.{0}) α.ord),
            s.totalSupport ⊆ K ξ → ∃ η < ξ, ∃ ν, lam_opt η = some ν ∧ g_seq ν = s) ∧
      (∀ ξ, Order.IsSuccLimit ξ.1 →
        P ξ = (⋃ η : {η // η < ξ}, P η.1) ∧
        S ξ = (⋃ η : {η // η < ξ}, S η.1)) := by
  classical
  let μ : Cardinal.{0} := twoPowC
  let M : Cardinal.{1} := twoPowCLift
  let I : Type 1 := OrdI
  let I_ge : Type 1 := OrdIGe
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M := aleph0_le_lift_twoPowC
  have hα_lt_M : Cardinal.lift.{1} α < M := Cardinal.lift_lt.mpr hα_lt
  have hα_lift_inf : (ℵ₀ : Cardinal.{1}) ≤ Cardinal.lift.{1} α := by
    have hlt : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} α :=
      Cardinal.lift_lt.mpr hα_gt
    rw [Cardinal.lift_aleph0] at hlt
    exact hlt.le
  let ordShift (β : Ordinal.{0}) (hβ : β < α.ord) (n : ℕ) : I :=
    ⟨β + n, (add_natCast_lt_ord hα_gt.le hβ n).trans (Cardinal.ord_lt_ord.mpr hα_lt)⟩
  let P_cal : Set (Ultrafilter ℕ) := {q : Ultrafilter ℕ | q.IsFree ∧
    ∀ (θ : Ordinal.{0}), Order.IsSuccLimit θ → ∀ (hθ : θ < α.ord),
      (q : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift θ hθ n))) ∈ Φ.range}
  let P_of_K : Set I → Set (Ultrafilter ℕ) := fun K ↦ {q : Ultrafilter ℕ | q ∈ P_cal ∧
    ∃ (β₁ β₂ : Ordinal.{0}) (hβ₁ : β₁ < α.ord) (hβ₂ : β₂ < α.ord),
      Order.IsSuccLimit β₁ ∧ Order.IsSuccLimit β₂ ∧ β₁ < β₂ ∧
      (q : Filter ℕ).limUnder (fun n : ℕ ↦
        Φ (chi (ordShift β₁ hβ₁ n)) - Φ (chi (ordShift β₂ hβ₂ n))) ∈
        (suppSubmodule K).toAddSubgroup.map Φ}
  have hP_of_K_mono : Monotone P_of_K := by
    intro K₁ K₂ hsub q ⟨hqcal, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt, d, hd, hdeq⟩
    exact ⟨hqcal, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt, d,
      mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans hsub), hdeq⟩
  have hcard_P_le_K : ∀ K : Set I, ({θ : I | θ.1 < α.ord} ⊆ K) →
      Cardinal.lift.{1} #(P_of_K K) ≤ #K := by
    intro K hK_head
    have hhead_inf : Infinite {θ : I | θ.1 < α.ord} := by
      have h0 : (ℵ₀ : Cardinal.{1}) ≤ #{θ : I | θ.1 < α.ord} := by
        rw [mk_ordI_head_eq α hα_lt]
        exact hα_lift_inf
      exact Cardinal.aleph0_le_mk_iff.mp h0
    have hK_inf : Infinite K := Infinite.of_injective
      (fun x : {θ : I | θ.1 < α.ord} ↦ (⟨x.1, hK_head x.2⟩ : K))
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hex_witness : ∀ q : P_of_K K,
        ∃ (β₁ β₂ : Ordinal.{0}) (hβ₁ : β₁ < α.ord) (hβ₂ : β₂ < α.ord) (d : I →₀ ℚ),
          Order.IsSuccLimit β₁ ∧ Order.IsSuccLimit β₂ ∧ β₁ < β₂ ∧
          d ∈ suppSubmodule K ∧
          Φ d = (q.1 : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi (ordShift β₁ hβ₁ n)) - Φ (chi (ordShift β₂ hβ₂ n))) := by
      rintro ⟨q, _, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt, d, hd, hdeq⟩
      exact ⟨β₁, β₂, hβ₁, hβ₂, d, hl₁, hl₂, hlt, hd, hdeq⟩
    choose β₁Of β₂Of hβ₁Of hβ₂Of dOf hl₁Of hl₂Of hltOf hdOf hdeqOf using hex_witness
    let mapK : ULift.{1} (P_of_K K) → (K →₀ ℚ) := fun q ↦ (dOf q.down).subtypeDomain (· ∈ K)
    have hmapK_inj : Function.Injective mapK := by
      intro q₁ q₂ heq
      by_contra hne
      have hq_ne : q₁.down ≠ q₂.down := fun h ↦ hne (ULift.down_injective h)
      have hd_eq : dOf q₁.down = dOf q₂.down :=
        finsupp_subtypeDomain_eq_imp_eq (hdOf q₁.down) (hdOf q₂.down) heq
      have hΦ_eq : Φ (dOf q₁.down) = Φ (dOf q₂.down) := congrArg Φ hd_eq
      rw [hdeqOf q₁.down, hdeqOf q₂.down] at hΦ_eq
      exact hΦ_sep_sub q₁.down.1 q₂.down.1 (Subtype.coe_ne_coe.mpr hq_ne)
        (β₁Of q₁.down) (β₂Of q₁.down) (β₁Of q₂.down) (β₂Of q₂.down)
        (hl₁Of q₁.down).isSuccPrelimit (hl₂Of q₁.down).isSuccPrelimit
        (hl₁Of q₂.down).isSuccPrelimit (hl₂Of q₂.down).isSuccPrelimit
        (hβ₁Of q₁.down) (hβ₂Of q₁.down) (hβ₁Of q₂.down) (hβ₂Of q₂.down)
        (hltOf q₁.down).ne (hltOf q₂.down).ne hΦ_eq
    have h1 : Cardinal.lift.{1} #(P_of_K K) ≤ #(K →₀ ℚ) :=
      (Cardinal.mk_uLift (P_of_K K)).symm.trans_le (Cardinal.mk_le_of_injective hmapK_inj)
    have h2 : #(K →₀ ℚ) = #K := by
      rw [Cardinal.mk_finsupp_lift_of_infinite K ℚ]
      have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
      have hK_lift : Cardinal.lift.{0, 1} #K = #K := Cardinal.lift_id' #K
      rw [hrat, hK_lift]
      exact max_eq_left (Cardinal.aleph0_le_mk_iff.mpr hK_inf)
    exact h1.trans_eq h2
  let KSInv (ξ : I) (prev : ∀ η : I, η < ξ → LemaAlphaStage α)
      (K_here S_here : Set I) : Prop :=
    (ξ = zeroI → K_here = {θ : I | θ.1 < α.ord} ∧ S_here = ∅) ∧
    (∀ (η : I) (hη : η < ξ), ξ = succI η →
      (∀ ν : I_ge, (prev η hη).lam_opt = some ν →
        K_here = (prev η hη).K ∪ A ν ∧
        #S_here ≤ #(prev η hη).S + Cardinal.lift.{1} #(P_of_K K_here) ∧
        (∀ θ ∈ S_here \ (prev η hη).S, θ ∉ K_here) ∧
        (prev η hη).S ⊆ S_here ∧
        (∀ q ∈ P_of_K K_here \ P_of_K (prev η hη).K,
          ∃ (β : Ordinal.{0}) (hβ : β < α.ord) (d : I →₀ ℚ),
            Order.IsSuccLimit β ∧
            (q : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift β hβ n))) = Φ d ∧
            ∃ θ ∈ d.support, θ ∈ S_here ∧ θ ∉ K_here)) ∧
      ((prev η hη).lam_opt = none → K_here = (prev η hη).K ∧ S_here = (prev η hη).S)) ∧
    (Order.IsSuccLimit ξ.1 →
      K_here = (⋃ η : {η : I // η < ξ}, (prev η.1 η.2).K) ∧
      S_here = (⋃ η : {η : I // η < ξ}, (prev η.1 η.2).S))
  let KSOut (ξ : I) (prev : ∀ η : I, η < ξ → LemaAlphaStage α) :
      { p : Set I × Set I //
        {θ : I | θ.1 < α.ord} ⊆ p.1 ∧ #p.1 < M ∧ #p.2 < M ∧ KSInv ξ prev p.1 p.2 } :=
    if h0 : ξ = zeroI then
      ⟨({θ : I | θ.1 < α.ord}, ∅),
        Subset.rfl,
        (mk_ordI_head_eq α hα_lt).symm ▸ hα_lt_M,
        (Cardinal.mk_eq_zero ↥(∅ : Set I)).symm ▸ Cardinal.aleph0_pos.trans_le hM_inf,
        fun _ ↦ ⟨rfl, rfl⟩,
        fun η _ hEq ↦ absurd (hEq.symm.trans h0) (succI_ne_zero η),
        fun hlim ↦ absurd ((show zeroI.1 = (⊥ : Ordinal.{0}) from rfl) ▸ (h0 ▸ hlim))
          Order.not_isSuccLimit_bot⟩
    else if hs : ∃ η : I, succI η = ξ then by
      let η : I := hs.choose
      let hη_eq : succI η = ξ := hs.choose_spec
      let hη_lt : η < ξ := hη_eq ▸ lt_succI η
      let st_prev : LemaAlphaStage α := prev η hη_lt
      by_cases hlam : st_prev.lam_opt.isSome
      · let ν : I_ge := st_prev.lam_opt.get hlam
        let hν_eq : st_prev.lam_opt = some ν := Option.eq_some_of_isSome hlam
        let K_here : Set I := st_prev.K ∪ A ν
        have hK_head : {θ : I | θ.1 < α.ord} ⊆ K_here :=
          st_prev.head_sub.trans Set.subset_union_left
        have hK_lt : #K_here < M :=
          (Cardinal.mk_union_le _ _).trans_lt
            (Cardinal.add_lt_of_lt hM_inf st_prev.card_K_lt ((hA_card ν).trans hα_lt_M))
        have hex_witness : ∀ q : ↥(P_of_K K_here \ P_of_K st_prev.K),
            ∃ (β : Ordinal.{0}) (hβ : β < α.ord) (d : I →₀ ℚ),
              Order.IsSuccLimit β ∧
              (q.1 : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift β hβ n))) = Φ d ∧
              ∃ θ ∈ d.support, θ ∉ K_here := by
          rintro ⟨q, hq_in, hq_not⟩
          have hnot_all : ¬ ∀ (β : Ordinal.{0}) (hβ : β < α.ord), Order.IsSuccLimit β →
              (q : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift β hβ n))) ∈
                (suppSubmodule K_here).toAddSubgroup.map Φ := by
            intro hall
            let LimLt := {β : Ordinal.{0} // Order.IsSuccLimit β ∧ β < α.ord}
            have hq_d : ∀ β : LimLt, ∃ d : I →₀ ℚ, d ∈ suppSubmodule K_here ∧
                Φ d = (q : Filter ℕ).limUnder (fun n : ℕ ↦
                  Φ (chi (ordShift β.1 β.2.2 n))) := fun β ↦
              hall β.1 β.2.2 β.2.1
            choose d_β hd_β_mem hd_β_eq using hq_d
            let t_β : LimLt → (A ν →₀ ℚ) := fun β ↦
              ((d_β β).filter (· ∉ st_prev.K)).subtypeDomain (· ∈ A ν)
            have ht_not_inj : ¬ Function.Injective (fun u : ULift.{1} LimLt ↦ t_β u.down) := by
              intro hinj
              have hle : #(ULift.{1} LimLt) ≤ #(A ν →₀ ℚ) := Cardinal.mk_le_of_injective hinj
              have hmk_lim : #(ULift.{1} LimLt) = Cardinal.lift.{1} α := by
                rw [Cardinal.mk_uLift, card_isSuccLimit_lt_ord hα_gt, Cardinal.lift_id]
              rw [hmk_lim] at hle
              exact (card_finsupp_rat_lt_of_card_lt hα_gt (hA_card ν)).not_ge hle
            dsimp only [Function.Injective] at ht_not_inj
            push Not at ht_not_inj
            rcases ht_not_inj with ⟨⟨u₁⟩, ⟨u₂⟩, hteq, hne⟩
            have hne' : u₁ ≠ u₂ := fun h ↦ hne (congrArg ULift.up h)
            have hsub_t (β : LimLt) : (d_β β).filter (· ∉ st_prev.K) ∈ suppSubmodule (A ν) := by
              intro θ hθ
              rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hθ
              rcases mem_suppSubmodule_iff.mp (hd_β_mem β) hθ.1 with hK | hA
              · exact absurd hK hθ.2
              · exact hA
            have ht_eq : (d_β u₁).filter (· ∉ st_prev.K) = (d_β u₂).filter (· ∉ st_prev.K) :=
              finsupp_subtypeDomain_eq_imp_eq (hsub_t u₁) (hsub_t u₂) hteq
            let β₁ := min u₁ u₂
            let β₂ := max u₁ u₂
            have hβ_lt : β₁.1 < β₂.1 := min_lt_max.mpr (Subtype.coe_ne_coe.mpr hne')
            have hf_sub (β : LimLt) :
                (d_β β).filter (· ∈ st_prev.K) ∈ suppSubmodule st_prev.K := by
              intro θ hθ
              rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hθ
              exact hθ.2
            have ht_eq' :
                (d_β β₁).filter (· ∉ st_prev.K) = (d_β β₂).filter (· ∉ st_prev.K) := by
              rcases le_total u₁ u₂ with hle | hle
              · simp [β₁, β₂, hle, ht_eq]
              · simp [β₁, β₂, hle, ht_eq.symm]
            have hdecomp (β : LimLt) : d_β β =
                (d_β β).filter (· ∈ st_prev.K) + (d_β β).filter (· ∉ st_prev.K) :=
              (Finsupp.filter_add_filter_not (d_β β) (· ∈ st_prev.K)).symm
            have hdiff_mem : d_β β₁ - d_β β₂ ∈ suppSubmodule st_prev.K := by
              have hdiff_eq : d_β β₁ - d_β β₂ =
                  (d_β β₁).filter (· ∈ st_prev.K) - (d_β β₂).filter (· ∈ st_prev.K) := by
                conv_lhs => rw [hdecomp β₁, hdecomp β₂, ht_eq']
                exact add_sub_add_right_eq_sub _ _ _
              rw [hdiff_eq]
              exact (suppSubmodule st_prev.K).sub_mem (hf_sub β₁) (hf_sub β₂)
            have hlim_eq : (q : Filter ℕ).limUnder (fun n : ℕ ↦
                Φ (chi (ordShift β₁.1 β₁.2.2 n)) - Φ (chi (ordShift β₂.1 β₂.2.2 n))) =
                Φ (d_β β₁ - d_β β₂) := by
              rw [pi_unitAddCircle_limUnder_sub, ← hd_β_eq β₁, ← hd_β_eq β₂, map_sub]
            exact hq_not ⟨hq_in.1, β₁.1, β₂.1, β₁.2.2, β₂.2.2, β₁.2.1, β₂.2.1, hβ_lt,
              d_β β₁ - d_β β₂, hdiff_mem, hlim_eq.symm⟩
          push Not at hnot_all
          rcases hnot_all with ⟨β, hβ, hblim, hnot_mem⟩
          obtain ⟨d, hd_eq⟩ := hq_in.1.2 β hblim hβ
          have hd_not : ¬ ((d.support : Set I) ⊆ K_here) := fun hsub ↦
            hnot_mem ⟨d, mem_suppSubmodule_iff.mpr hsub, hd_eq⟩
          rw [Set.not_subset] at hd_not
          rcases hd_not with ⟨θ, hθ_supp, hθ_not⟩
          exact ⟨β, hβ, d, hblim, hd_eq.symm, θ, hθ_supp, hθ_not⟩
        choose β_q hβ_q d_q hl_q hd_q θ_q hθ_supp hθ_not using hex_witness
        let S_here : Set I := st_prev.S ∪ Set.range θ_q
        have hP_lt : Cardinal.lift.{1} #(P_of_K K_here) < M :=
          (hcard_P_le_K K_here hK_head).trans_lt hK_lt
        have hrange_le : #(Set.range θ_q) ≤ Cardinal.lift.{1} #(P_of_K K_here) := by
          have h1 : #(Set.range θ_q) ≤
              Cardinal.lift.{1} #(↥(P_of_K K_here \ P_of_K st_prev.K)) := by
            simpa using @Cardinal.mk_range_le_lift _ _ θ_q
          exact h1.trans (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset Set.sdiff_subset))
        have hS_le_union : #S_here ≤ #st_prev.S + Cardinal.lift.{1} #(P_of_K K_here) :=
          (Cardinal.mk_union_le _ _).trans (add_le_add le_rfl hrange_le)
        have hS_lt : #S_here < M :=
          (Cardinal.mk_union_le _ _).trans_lt
            (Cardinal.add_lt_of_lt hM_inf st_prev.card_S_lt (hrange_le.trans_lt hP_lt))
        have hnot_lim : ¬ Order.IsSuccLimit ξ.1 := fun hlim ↦ by
          rw [← hη_eq] at hlim
          dsimp only [succI] at hlim
          rw [← Order.succ_eq_add_one] at hlim
          exact Order.not_isSuccLimit_succ η.1 hlim
        refine ⟨(K_here, S_here), hK_head, hK_lt, hS_lt,
          fun hEq ↦ absurd hEq h0, ?_, fun hlim ↦ absurd hlim hnot_lim⟩
        intro η' hη'_lt hEq_succ
        have hη'_eq : η' = η := (succI_injective (hη_eq.trans hEq_succ)).symm
        subst hη'_eq
        refine ⟨fun ν' hν' ↦ ?_, fun hnone ↦ absurd (hν_eq.symm.trans hnone) (by simp)⟩
        have hν_eq' : ν = ν' := Option.some.inj (hν_eq.symm.trans hν')
        subst hν_eq'
        refine ⟨rfl, hS_le_union, ?_, Set.subset_union_left, fun q hq ↦ ?_⟩
        · rintro θ ⟨hθS, hθ_prev⟩
          rcases hθS with h1 | ⟨q, rfl⟩
          · exact absurd h1 hθ_prev
          · exact hθ_not q
        · exact ⟨β_q ⟨q, hq⟩, hβ_q ⟨q, hq⟩, d_q ⟨q, hq⟩, hl_q ⟨q, hq⟩, hd_q ⟨q, hq⟩,
            θ_q ⟨q, hq⟩, hθ_supp ⟨q, hq⟩, Or.inr ⟨⟨q, hq⟩, rfl⟩, hθ_not ⟨q, hq⟩⟩
      · have hnone_eq : st_prev.lam_opt = none := Option.eq_none_iff_forall_not_mem.mpr
          fun a ha ↦ hlam (Option.isSome_iff_exists.mpr ⟨a, ha⟩)
        have hnot_lim : ¬ Order.IsSuccLimit ξ.1 := fun hlim ↦ by
          rw [← hη_eq] at hlim
          dsimp only [succI] at hlim
          rw [← Order.succ_eq_add_one] at hlim
          exact Order.not_isSuccLimit_succ η.1 hlim
        refine ⟨(st_prev.K, st_prev.S), st_prev.head_sub, st_prev.card_K_lt, st_prev.card_S_lt,
          fun hEq ↦ absurd hEq h0, ?_, fun hlim ↦ absurd hlim hnot_lim⟩
        intro η' hη'_lt hEq_succ
        have hη'_eq : η' = η := (succI_injective (hη_eq.trans hEq_succ)).symm
        subst hη'_eq
        exact ⟨fun ν hν ↦ absurd (hnone_eq.symm.trans hν) (by simp), fun _ ↦ ⟨rfl, rfl⟩⟩
    else by
      have hlim : Order.IsSuccLimit ξ.1 := isSuccLimit_of_ne_zero_not_succI h0 hs
      let K_here : Set I := ⋃ η : {η : I // η < ξ}, (prev η.1 η.2).K
      let S_here : Set I := ⋃ η : {η : I // η < ξ}, (prev η.1 η.2).S
      have hzero_lt : zeroI < ξ := pos_iff_ne_zero.mpr (fun h ↦ h0 (Subtype.ext h))
      have hK_head : {θ : I | θ.1 < α.ord} ⊆ K_here :=
        (prev zeroI hzero_lt).head_sub.trans
          (Set.subset_iUnion (fun η : {η : I // η < ξ} ↦ (prev η.1 η.2).K) ⟨zeroI, hzero_lt⟩)
      have hidx_lt : #{η : I // η < ξ} < M := mk_subtype_lt_lift_of_lt_ord ξ
      have hK_lt : #K_here < M :=
        (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift hidx_lt).mpr
          fun η ↦ (prev η.1 η.2).card_K_lt
      have hS_lt : #S_here < M :=
        (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift hidx_lt).mpr
          fun η ↦ (prev η.1 η.2).card_S_lt
      refine ⟨(K_here, S_here), hK_head, hK_lt, hS_lt,
        fun hEq ↦ absurd hEq h0, fun η _ hEq ↦ absurd ⟨η, hEq.symm⟩ hs, fun _ ↦ ⟨rfl, rfl⟩⟩
  let stageOut (ξ : I) (prev : ∀ η : I, η < ξ → LemaAlphaStage α) :
      { st : LemaAlphaStage α //
        KSInv ξ prev st.K st.S ∧
        ((∀ ν : I_ge, st.lam_opt = some ν →
          Disjoint (A ν) st.S ∧
          (g_seq ν).totalSupport ⊆ st.K ∧
          (∀ (η : I) (hη : η < ξ) (ν' : I_ge),
            (prev η hη).lam_opt = some ν' → g_seq ν ≠ g_seq ν') ∧
          (∃ δ : I_ge, g_seq ν = g_seq δ ∧ ∀ γ : I_ge, (g_seq γ).totalSupport ⊆ st.K →
            (∀ (η : I) (hη : η < ξ) (ν' : I_ge),
              (prev η hη).lam_opt = some ν' → g_seq γ ≠ g_seq ν') → δ ≤ γ)) ∧
        (st.lam_opt = none →
          ∀ s : BoundedTupleSeq μ (Set.Ico (1 : Ordinal.{0}) α.ord),
            s.totalSupport ⊆ st.K →
            ∃ (η : I) (hη : η < ξ) (ν' : I_ge),
              (prev η hη).lam_opt = some ν' ∧ g_seq ν' = s)) } :=
    let ks := KSOut ξ prev
    let K_here : Set I := ks.1.1
    let S_here : Set I := ks.1.2
    have hK_head := ks.2.1
    have hK_lt := ks.2.2.1
    have hS_lt := ks.2.2.2.1
    let Cand : Set I_ge := {δ : I_ge | (g_seq δ).totalSupport ⊆ K_here ∧
      ∀ (η : I) (hη : η < ξ) (ν' : I_ge), (prev η hη).lam_opt = some ν' → g_seq δ ≠ g_seq ν'}
    if hne : Cand.Nonempty then
      let δ₀ : I_ge := wf_ordIGe_lt.min Cand hne
      have hδ₀_mem : δ₀ ∈ Cand := wf_ordIGe_lt.min_mem Cand hne
      have hex_ν : ∃ ν : I_ge, g_seq ν = g_seq δ₀ ∧ Disjoint (A ν) S_here := by
        by_contra hbad
        push Not at hbad
        let Bad : Set I_ge := {ν : I_ge | ¬ Disjoint (A ν) S_here}
        have hsub_bad : {ν : I_ge | g_seq ν = g_seq δ₀} ⊆ Bad := fun ν hν ↦ hbad ν hν
        have hex_pt : ∀ ν : Bad, ∃ a : I, a ∈ A ν.1 ∧ a ∈ S_here :=
          fun ν ↦ Set.not_disjoint_iff.mp ν.2
        choose aOf haOf_A haOf_S using hex_pt
        let toS : Bad → S_here := fun ν ↦ ⟨aOf ν, haOf_S ν⟩
        have htoS_inj : Function.Injective toS := by
          intro ν₁ ν₂ heq
          by_contra hne_ν
          have ha_eq : aOf ν₁ = aOf ν₂ := congrArg Subtype.val heq
          exact Set.disjoint_left.mp (hA_disj (Subtype.coe_ne_coe.mpr hne_ν))
            (haOf_A ν₁) (ha_eq ▸ haOf_A ν₂)
        have hBad_lt : #Bad < M := (Cardinal.mk_le_of_injective htoS_inj).trans_lt hS_lt
        have hM_lt : Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum) < M := by
          have h1 := (Cardinal.mk_le_mk_of_subset hsub_bad).trans_lt hBad_lt
          rwa [hg_rep (g_seq δ₀)] at h1
        exact lt_irrefl M hM_lt
      let ν : I_ge := hex_ν.choose
      have hν_eq : g_seq ν = g_seq δ₀ := hex_ν.choose_spec.1
      have hν_disj : Disjoint (A ν) S_here := hex_ν.choose_spec.2
      ⟨{ K := K_here
         S := S_here
         lam_opt := some ν
         head_sub := hK_head
         card_K_lt := hK_lt
         card_S_lt := hS_lt },
        ks.2.2.2.2,
        ⟨fun ν₁ hν₁ ↦ by
          have hEq : ν = ν₁ := Option.some.inj hν₁
          subst hEq
          refine ⟨hν_disj, ?_, ?_, ⟨δ₀, hν_eq, fun γ hγ_sub hγ_ne ↦
            not_lt.mp (wf_ordIGe_lt.not_lt_min Cand ⟨hγ_sub, hγ_ne⟩)⟩⟩
          · rw [hν_eq]; exact hδ₀_mem.1
          · intro η hη ν' hν'; rw [hν_eq]; exact hδ₀_mem.2 η hη ν' hν',
        fun hnone ↦ absurd hnone (by simp)⟩⟩
    else
      ⟨{ K := K_here
         S := S_here
         lam_opt := none
         head_sub := hK_head
         card_K_lt := hK_lt
         card_S_lt := hS_lt },
        ks.2.2.2.2,
        ⟨fun ν hν ↦ absurd hν (by simp), fun _ s hs_sub ↦ by
          have hnonemp : {δ : I_ge | g_seq δ = s}.Nonempty := by
            rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hg_rep s]
            exact (Cardinal.aleph0_pos.trans_le hM_inf).ne'
          obtain ⟨δ, hδ_eq⟩ := hnonemp
          by_contra hno
          push Not at hno
          exact hne ⟨δ, by rw [hδ_eq]; exact hs_sub, fun η hη ν' hν' heq ↦
            hno η hη ν' hν' (heq.symm.trans hδ_eq)⟩⟩⟩
  let step : ∀ ξ : I, (∀ η : I, η < ξ → LemaAlphaStage α) → LemaAlphaStage α :=
    fun ξ prev ↦ (stageOut ξ prev).1
  let res : I → LemaAlphaStage α := wf_ordI_lt.fix step
  have hres_eq : ∀ ξ : I, res ξ = (stageOut ξ (fun η _ ↦ res η)).1 :=
    fun ξ ↦ wf_ordI_lt.fix_eq step ξ
  let K : I → Set I := fun ξ ↦ (res ξ).K
  let S : I → Set I := fun ξ ↦ (res ξ).S
  let P : I → Set (Ultrafilter ℕ) := fun ξ ↦ P_of_K (K ξ)
  let lam_opt : I → Option I_ge := fun ξ ↦ (res ξ).lam_opt
  have hres_K (ξ : I) : K ξ = (stageOut ξ (fun η _ ↦ res η)).1.K :=
    congrArg LemaAlphaStage.K (hres_eq ξ)
  have hres_S (ξ : I) : S ξ = (stageOut ξ (fun η _ ↦ res η)).1.S :=
    congrArg LemaAlphaStage.S (hres_eq ξ)
  have hres_lam (ξ : I) : lam_opt ξ = (stageOut ξ (fun η _ ↦ res η)).1.lam_opt :=
    congrArg LemaAlphaStage.lam_opt (hres_eq ξ)
  have hK_head : ∀ ξ : I, {θ : I | θ.1 < α.ord} ⊆ K ξ := fun ξ ↦ (res ξ).head_sub
  have hK_lt : ∀ ξ : I, #(K ξ) < M := fun ξ ↦ (res ξ).card_K_lt
  have hS_lt : ∀ ξ : I, #(S ξ) < M := fun ξ ↦ (res ξ).card_S_lt
  have hP_lt : ∀ ξ : I, Cardinal.lift.{1} #(P ξ) < M := fun ξ ↦
    (hcard_P_le_K (K ξ) (hK_head ξ)).trans_lt (hK_lt ξ)
  have hKS_inv : ∀ ξ : I, KSInv ξ (fun η _ ↦ res η) (K ξ) (S ξ) := fun ξ ↦ by
    have h := (stageOut ξ (fun η _ ↦ res η)).2.1
    rwa [← hres_K ξ, ← hres_S ξ] at h
  have hstage_zero : K zeroI = {θ : I | θ.1 < α.ord} ∧ S zeroI = ∅ := (hKS_inv zeroI).1 rfl
  have hstage_succ_some : ∀ (η : I) (ν : I_ge), lam_opt η = some ν →
      K (succI η) = K η ∪ A ν ∧
      #(S (succI η)) ≤ #(S η) + Cardinal.lift.{1} #(P (succI η)) ∧
      (∀ θ ∈ S (succI η) \ S η, θ ∉ K (succI η)) ∧
      S η ⊆ S (succI η) ∧
      (∀ q ∈ P (succI η) \ P η,
        ∃ (β : Ordinal.{0}) (hβ : β < α.ord) (d : I →₀ ℚ),
          Order.IsSuccLimit β ∧
          (q : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift β hβ n))) = Φ d ∧
          ∃ θ ∈ d.support, θ ∈ S (succI η) ∧ θ ∉ K (succI η)) :=
    fun η ν hν ↦ ((hKS_inv (succI η)).2.1 η (lt_succI η) rfl).1 ν hν
  have hstage_succ_none : ∀ η : I, lam_opt η = none →
      K (succI η) = K η ∧ S (succI η) = S η :=
    fun η hnone ↦ ((hKS_inv (succI η)).2.1 η (lt_succI η) rfl).2 hnone
  have hstage_lim : ∀ ξ : I, Order.IsSuccLimit ξ.1 →
      K ξ = (⋃ η : {η : I // η < ξ}, K η.1) ∧
      S ξ = (⋃ η : {η : I // η < ξ}, S η.1) :=
    fun ξ hlim ↦ (hKS_inv ξ).2.2 hlim
  have hstage_lam_some : ∀ (ξ : I) (ν : I_ge), lam_opt ξ = some ν →
      Disjoint (A ν) (S ξ) ∧
      (g_seq ν).totalSupport ⊆ K ξ ∧
      (∀ (η : I), η < ξ → ∀ ν' : I_ge, lam_opt η = some ν' → g_seq ν ≠ g_seq ν') ∧
      (∃ δ : I_ge, g_seq ν = g_seq δ ∧ ∀ γ : I_ge, (g_seq γ).totalSupport ⊆ K ξ →
        (∀ (η : I), η < ξ → ∀ ν' : I_ge, lam_opt η = some ν' → g_seq γ ≠ g_seq ν') → δ ≤ γ) := by
    intro ξ ν hν
    have h := (stageOut ξ (fun ζ _ ↦ res ζ)).2.2.1 ν ((hres_lam ξ).symm.trans hν)
    rw [hres_K ξ, hres_S ξ]
    exact ⟨h.1, h.2.1, fun η hη ν' hν' ↦ h.2.2.1 η hη ν' hν',
      let ⟨δ, hδ₁, hδ₂⟩ := h.2.2.2
      ⟨δ, hδ₁, fun γ hγ₁ hγ₂ ↦ hδ₂ γ hγ₁ fun η hη ν' hν' ↦ hγ₂ η hη ν' hν'⟩⟩
  have hstage_lam_none : ∀ ξ : I, lam_opt ξ = none →
      ∀ s : BoundedTupleSeq μ (Set.Ico (1 : Ordinal.{0}) α.ord),
        s.totalSupport ⊆ K ξ → ∃ η < ξ, ∃ ν' : I_ge, lam_opt η = some ν' ∧ g_seq ν' = s := by
    intro ξ hnone s hs
    obtain ⟨η, hη, ν', hν', hEq⟩ :=
      (stageOut ξ (fun ζ _ ↦ res ζ)).2.2.2 ((hres_lam ξ).symm.trans hnone) s (hres_K ξ ▸ hs)
    exact ⟨η, hη, ν', hν', hEq⟩
  have hK_succ_sub : ∀ η : I, K η ⊆ K (succI η) := by
    intro η
    cases h : lam_opt η with
    | none => rw [(hstage_succ_none η h).1]
    | some ν => rw [(hstage_succ_some η ν h).1]; exact Set.subset_union_left
  have hS_succ_sub : ∀ η : I, S η ⊆ S (succI η) := by
    intro η
    cases h : lam_opt η with
    | none => rw [(hstage_succ_none η h).2]
    | some ν => exact (hstage_succ_some η ν h).2.2.2.1
  have hK_mono : Monotone K :=
    mono_of_succ_of_lim hK_succ_sub fun ξ hlim ↦ (hstage_lim ξ hlim).1
  have hS_mono : Monotone S :=
    mono_of_succ_of_lim hS_succ_sub fun ξ hlim ↦ (hstage_lim ξ hlim).2
  have hP_mono : Monotone P := fun _ _ h ↦ hP_of_K_mono (hK_mono h)
  have hP_zero : P zeroI = ∅ := by
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hq_free, _⟩, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt, t, ht, hteq⟩
    rw [hstage_zero.1] at ht
    let B : Set I := {η : I | (∃ n : ℕ, η.1 = β₁ + n) ∧ η ∉ t.support}
    have hB_lt : ∀ η ∈ B, η.1 < α.ord := by
      rintro η ⟨⟨n, hn⟩, _⟩
      rw [hn]
      exact add_natCast_lt_ord hα_gt.le hβ₁ n
    obtain ⟨θ, hθ_eq, hθ_zero⟩ := hΦ_pres B hB_lt
    have ht_zero : Φ t θ = 0 := by
      refine hθ_zero t (mem_suppSubmodule_iff.mpr fun η hη ↦ ?_)
      exact ⟨mem_suppSubmodule_iff.mp ht hη, fun hB ↦ hB.2 (Finset.mem_coe.mp hη)⟩
    have hB₁_ev : ∀ᶠ n : ℕ in Filter.atTop,
        Φ (chi (ordShift β₁ hβ₁ n)) θ = ((Real.pi : ℝ) : UnitAddCircle) := by
      have hinj_s : Function.Injective (fun n : ℕ ↦ ordShift β₁ hβ₁ n) := by
        intro m n hmn
        exact Nat.cast_injective (add_left_cancel (congrArg Subtype.val hmn))
      have hfin : {n : ℕ | ordShift β₁ hβ₁ n ∈ t.support}.Finite :=
        t.support.finite_toSet.preimage hinj_s.injOn
      obtain ⟨N, hN⟩ := hfin.bddAbove
      refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      have hnot : ordShift β₁ hβ₁ n ∉ t.support := fun hmem ↦
        (Nat.lt_succ_of_le (hN hmem)).not_ge hn
      have hmemB : ordShift β₁ hβ₁ n ∈ B := ⟨⟨n, rfl⟩, hnot⟩
      rw [← hθ_eq] at hmemB
      exact hmemB.2
    have hB₂_all : ∀ n : ℕ, Φ (chi (ordShift β₂ hβ₂ n)) θ = 0 := by
      intro n
      refine hθ_zero (chi (ordShift β₂ hβ₂ n)) (chi_mem_suppSubmodule ⟨?_, ?_⟩)
      · exact add_natCast_lt_ord hα_gt.le hβ₂ n
      · rintro ⟨⟨m, hm⟩, _⟩
        have hlt_m : β₁ + (m : Ordinal.{0}) < β₂ := by
          clear hm
          induction m with
          | zero => simpa using hlt
          | succ k ih =>
            have hs : β₁ + ((k + 1 : ℕ) : Ordinal.{0}) =
                Order.succ (β₁ + (k : Ordinal.{0})) := by
              rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
            rw [hs]
            exact hl₂.succ_lt ih
        exact (hlt_m.trans_le le_self_add).ne hm.symm
    let z : ℕ → (I → UnitAddCircle) := fun n ↦
      Φ (chi (ordShift β₁ hβ₁ n)) - Φ (chi (ordShift β₂ hβ₂ n))
    have hz_ev : ∀ᶠ n in Filter.atTop, z n θ = ((Real.pi : ℝ) : UnitAddCircle) :=
      hB₁_ev.mono fun n hn ↦ by
        change Φ (chi (ordShift β₁ hβ₁ n)) θ - Φ (chi (ordShift β₂ hβ₂ n)) θ = _
        rw [hn, hB₂_all n, sub_zero]
    have hz_tend : Filter.Tendsto z (q : Filter ℕ) (𝓝 (Φ t)) := by
      rw [hteq]
      exact pi_unitAddCircle_tendsto_limUnder q z
    exact not_tendsto_isFree_of_eventually_coord_ne
      ⟨θ, ((Real.pi : ℝ) : UnitAddCircle), by rw [ht_zero]; exact pi_coe_unitAddCircle_ne_zero,
        hz_ev⟩ hq_free hz_tend
  have hP_lim : ∀ ξ : I, Order.IsSuccLimit ξ.1 → P ξ = ⋃ η : {η : I // η < ξ}, P η.1 := by
    intro ξ hlim
    refine le_antisymm ?_ (Set.iUnion_subset fun η ↦ hP_mono η.2.le)
    rintro q ⟨hqcal, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt, d, hd, hdeq⟩
    rw [(hstage_lim ξ hlim).1] at hd
    by_cases hne : d.support.Nonempty
    · have hex : ∀ θ : d.support, ∃ η : I, η < ξ ∧ θ.1 ∈ K η := by
        rintro ⟨θ, hθ⟩
        obtain ⟨η, hη⟩ := Set.mem_iUnion.mp (mem_suppSubmodule_iff.mp hd hθ)
        exact ⟨η.1, η.2, hη⟩
      choose ηOf hη_lt hη_mem using hex
      let η₀ : I := d.support.attach.sup' (Finset.attach_nonempty_iff.mpr hne) ηOf
      have hη₀_lt : η₀ < ξ :=
        (Finset.sup'_lt_iff _).mpr fun θ _ ↦ hη_lt θ
      refine Set.mem_iUnion.mpr ⟨⟨η₀, hη₀_lt⟩, hqcal, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt,
        d, mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_, hdeq⟩
      have hle : ηOf ⟨θ, hθ⟩ ≤ η₀ := Finset.le_sup' ηOf (Finset.mem_attach _ ⟨θ, hθ⟩)
      exact hK_mono hle (hη_mem ⟨θ, hθ⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hd0 : d = 0 := Finsupp.support_eq_empty.mp hne
      have hzero_lt : zeroI < ξ := pos_iff_ne_zero.mpr hlim.ne_bot
      exact Set.mem_iUnion.mpr ⟨⟨zeroI, hzero_lt⟩, hqcal, β₁, β₂, hβ₁, hβ₂, hl₁, hl₂, hlt,
        0, (suppSubmodule (K zeroI)).zero_mem, hd0 ▸ hdeq⟩
  have hdisj : ∀ ξ : I, Disjoint (K ξ) (S ξ) := by
    intro ξ
    induction ξ using wf_ordI_lt.induction with
    | h ξ ih =>
      by_cases h0 : ξ = zeroI
      · subst h0
        rw [hstage_zero.2]
        exact disjoint_bot_right
      · by_cases hs : ∃ η : I, succI η = ξ
        · rcases hs with ⟨η, rfl⟩
          rw [Set.disjoint_left]
          intro x hxK hxS
          by_cases hxS_prev : x ∈ S η
          · cases h : lam_opt η with
            | none =>
              rw [(hstage_succ_none η h).1] at hxK
              exact Set.disjoint_left.mp (ih η (lt_succI η)) hxK hxS_prev
            | some ν =>
              rw [(hstage_succ_some η ν h).1] at hxK
              rcases hxK with hxK_η | hxA
              · exact Set.disjoint_left.mp (ih η (lt_succI η)) hxK_η hxS_prev
              · exact Set.disjoint_left.mp (hstage_lam_some η ν h).1 hxA hxS_prev
          · cases h : lam_opt η with
            | none =>
              rw [(hstage_succ_none η h).2] at hxS
              exact hxS_prev hxS
            | some ν =>
              exact (hstage_succ_some η ν h).2.2.1 x ⟨hxS, hxS_prev⟩ hxK
        · have hlim := isSuccLimit_of_ne_zero_not_succI h0 hs
          rw [Set.disjoint_left]
          intro x hxK hxS
          rw [(hstage_lim ξ hlim).1] at hxK
          rw [(hstage_lim ξ hlim).2] at hxS
          obtain ⟨η₁, hxK₁⟩ := Set.mem_iUnion.mp hxK
          obtain ⟨η₂, hxS₂⟩ := Set.mem_iUnion.mp hxS
          let ζ := max η₁.1 η₂.1
          have hζ_lt : ζ < ξ := max_lt η₁.2 η₂.2
          exact Set.disjoint_left.mp (ih ζ hζ_lt)
            (hK_mono (le_max_left _ _) hxK₁) (hS_mono (le_max_right _ _) hxS₂)
  have hS_ge : ∀ ξ : I, ∀ θ ∈ S ξ, α.ord ≤ θ.1 := by
    intro ξ θ hθS
    by_contra! hlt
    exact Set.disjoint_left.mp (hdisj ξ) (hK_head ξ hlt) hθS
  have hP_ii : ∀ ξ : I, ∀ q ∈ P ξ, ∃ (β : Ordinal.{0}) (hβ : β < α.ord),
      Order.IsSuccLimit β ∧
      (q : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift β hβ n))) ∉
        (suppSubmodule (S ξ)ᶜ).toAddSubgroup.map Φ := by
    intro ξ
    induction ξ using wf_ordI_lt.induction with
    | h ξ ih =>
      intro q hq
      by_cases h0 : ξ = zeroI
      · subst h0
        rw [hP_zero] at hq
        exact False.elim hq
      · by_cases hs : ∃ η : I, succI η = ξ
        · rcases hs with ⟨η, rfl⟩
          by_cases hq_prev : q ∈ P η
          · obtain ⟨β, hβ, hl, hnot⟩ := ih η (lt_succI η) q hq_prev
            refine ⟨β, hβ, hl, fun hmem ↦ hnot ?_⟩
            rcases hmem with ⟨d, hd, hdeq⟩
            refine ⟨d, mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_, hdeq⟩
            exact fun hSη ↦ mem_suppSubmodule_iff.mp hd hθ (hS_mono (lt_succI η).le hSη)
          · cases h : lam_opt η with
            | none =>
              exfalso
              have hP_eq : P (succI η) = P η := by
                change P_of_K (K (succI η)) = P_of_K (K η)
                rw [(hstage_succ_none η h).1]
              exact hq_prev (hP_eq ▸ hq)
            | some ν =>
              obtain ⟨β, hβ, d, hl, hd_eq, θ, hθ_supp, hθ_S, _⟩ :=
                (hstage_succ_some η ν h).2.2.2.2 q ⟨hq, hq_prev⟩
              refine ⟨β, hβ, hl, ?_⟩
              rintro ⟨d', hd', hd'_eq⟩
              rw [hd_eq] at hd'_eq
              have heq_d : d' = d := hΦ_inj hd'_eq
              subst heq_d
              exact mem_suppSubmodule_iff.mp hd' hθ_supp hθ_S
        · have hlim := isSuccLimit_of_ne_zero_not_succI h0 hs
          rw [hP_lim ξ hlim] at hq
          obtain ⟨η, hqη⟩ := Set.mem_iUnion.mp hq
          obtain ⟨β, hβ, hl, hnot⟩ := ih η.1 η.2 q hqη
          refine ⟨β, hβ, hl, fun hmem ↦ hnot ?_⟩
          rcases hmem with ⟨d, hd, hdeq⟩
          refine ⟨d, mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_, hdeq⟩
          exact fun hSη ↦ mem_suppSubmodule_iff.mp hd hθ (hS_mono η.2.le hSη)
  have hcard_KS_le : ∀ ξ : I,
      #(K ξ) ≤ #{η : I // η < ξ} + Cardinal.lift.{1} α ∧
      #(S ξ) ≤ #{η : I // η < ξ} + Cardinal.lift.{1} α := by
    intro ξ
    induction ξ using wf_ordI_lt.induction with
    | h ξ ih =>
      let B : Cardinal.{1} := #{η : I // η < ξ} + Cardinal.lift.{1} α
      have hB_inf : (ℵ₀ : Cardinal.{1}) ≤ B := hα_lift_inf.trans le_add_self
      by_cases h0 : ξ = zeroI
      · subst h0
        rw [hstage_zero.1, hstage_zero.2, mk_ordI_head_eq α hα_lt]
        exact ⟨le_add_self, by simp⟩
      · by_cases hs : ∃ η : I, succI η = ξ
        · rcases hs with ⟨η, rfl⟩
          have hη_lt := lt_succI η
          obtain ⟨hK_η, hS_η⟩ := ih η hη_lt
          have hidx_le : #{ζ : I // ζ < η} ≤ #{ζ : I // ζ < succI η} :=
            mk_subtype_lt_mono hη_lt.le
          have hK_η' : #(K η) ≤ B := hK_η.trans (add_le_add hidx_le le_rfl)
          have hS_η' : #(S η) ≤ B := hS_η.trans (add_le_add hidx_le le_rfl)
          cases h : lam_opt η with
          | none =>
            rw [(hstage_succ_none η h).1, (hstage_succ_none η h).2]
            exact ⟨hK_η', hS_η'⟩
          | some ν =>
            have hA_le : #(A ν) ≤ B := (hA_card ν).le.trans le_add_self
            have hK_succ : #(K (succI η)) ≤ B := by
              rw [(hstage_succ_some η ν h).1]
              exact (Cardinal.mk_union_le _ _).trans
                (add_le_of_le_of_aleph0_le hB_inf hK_η' hA_le)
            have hP_succ : Cardinal.lift.{1} #(P (succI η)) ≤ B :=
              (hcard_P_le_K (K (succI η)) (hK_head (succI η))).trans hK_succ
            have hS_succ : #(S (succI η)) ≤ B :=
              (hstage_succ_some η ν h).2.1.trans
                (add_le_of_le_of_aleph0_le hB_inf hS_η' hP_succ)
            exact ⟨hK_succ, hS_succ⟩
        · have hlim := isSuccLimit_of_ne_zero_not_succI h0 hs
          have hidx_le : #{η : I // η < ξ} ≤ B := le_self_add
          have hK_lim : #(K ξ) ≤ B := by
            rw [(hstage_lim ξ hlim).1]
            exact card_iUnion_le_of_forall_le hB_inf hidx_le fun η ↦
              (ih η.1 η.2).1.trans (add_le_add (mk_subtype_lt_mono η.2.le) le_rfl)
          have hS_lim : #(S ξ) ≤ B := by
            rw [(hstage_lim ξ hlim).2]
            exact card_iUnion_le_of_forall_le hB_inf hidx_le fun η ↦
              (ih η.1 η.2).2.trans (add_le_add (mk_subtype_lt_mono η.2.le) le_rfl)
          exact ⟨hK_lim, hS_lim⟩
  refine ⟨K, S, P, lam_opt, hK_mono, hS_mono, hP_mono, hstage_zero.1,
    fun ξ ↦ (hcard_KS_le ξ).1,
    fun ξ ↦ (hcard_P_le_K (K ξ) (hK_head ξ)).trans (hcard_KS_le ξ).1,
    fun ξ ↦ (hcard_KS_le ξ).2,
    hK_lt, hP_lt, hS_lt, hdisj, hS_ge,
    fun ξ q hq ↦ hq.1, fun _ _ ↦ Iff.rfl, hP_ii, ?_, ?_⟩
  · intro ξ
    cases h : lam_opt ξ with
    | some ν =>
      obtain ⟨_, hsupp, hne_prev, δ, hδ_eq, hδ_min⟩ := hstage_lam_some ξ ν h
      refine ⟨hsupp, hne_prev, ⟨δ, hδ_eq, hδ_min⟩, fun β ↦ ?_⟩
      obtain ⟨y, hy_mem, hy_tend⟩ := hΦ_plim ν β
      refine ⟨y, ?_, hy_tend⟩
      have hsub : (g_seq ν).totalSupport ∪ A ν ⊆ K (succI ξ) := by
        refine Set.union_subset (hsupp.trans (hK_mono (lt_succI ξ).le)) ?_
        rw [(hstage_succ_some ξ ν h).1]
        exact Set.subset_union_right
      rcases hy_mem with ⟨d, hd, rfl⟩
      exact ⟨d, mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans hsub), rfl⟩
    | none =>
      refine ⟨(hstage_succ_none ξ h).1, hstage_lam_none ξ h⟩
  · intro ξ hlim
    exact ⟨hP_lim ξ hlim, (hstage_lim ξ hlim).2⟩

end LemaAlphaSection

section ComfortUncountableLtSection

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and the existence of a family of
$2^{\mathfrak{c}}$ pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$,
for every uncountable cardinal $\aleph_0 < \alpha < 2^{\mathfrak{c}}$ there exists a
torsion-free Hausdorff topological Abelian group $G$ (`G : Type`) such that $G^\gamma$ is
countably compact for every type $\gamma : \mathrm{Type}$ with $\#\gamma < \alpha$, while
$G^\kappa$ fails to be countably compact for every type $\kappa : \mathrm{Type}$ with
$\#\kappa = \alpha$. -/
theorem comfort_uncountable_lt
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {ι : Type} (hι : #ι = (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : ι → Ultrafilter ℕ} (hp_sel : ∀ i, (p i).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (α : Cardinal.{0}) (hα_gt : ℵ₀ < α)
    (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G)
      (_ : IsTopologicalAddGroup G) (_ : T2Space G),
      IsAddTorsionFree G ∧
      (∀ (γ : Type), #γ < α → CountablyCompactSpace (γ → G)) ∧
      (∀ (κ : Type), #κ = α → ¬ CountablyCompactSpace (κ → G)) := by
  classical
  have hreg : twoPowC.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hι_mk : #(ULift.{1} ι) = twoPowCLift := by
    rw [Cardinal.mk_uLift, hι]
  obtain ⟨e_p⟩ := Cardinal.eq.mp (mk_ordIGe_eq.trans hι_mk.symm)
  let p' : OrdIGe → Ultrafilter ℕ := fun ξ ↦ p (e_p ξ).down
  have hp'_sel : ∀ ξ, (p' ξ).IsSelective := fun ξ ↦ hp_sel (e_p ξ).down
  have hp'_inc : Ultrafilter.PairwiseRKIncomparable p' := fun ξ₁ ξ₂ hne ↦
    hp_inc (fun h ↦ hne (e_p.injective (ULift.down_injective h)))
  have hα_ord_lt : α.ord < twoPowC.ord := Cardinal.ord_lt_ord.mpr hα_lt
  have hω_le_α : Ordinal.omega0 ≤ α.ord := Cardinal.omega0_le_ord.mpr hα_gt.le
  have hΓ : ∀ γ ∈ Set.Ico (1 : Ordinal.{0}) α.ord,
      #{β : Ordinal.{0} // β < γ} < twoPowCLift :=
    fun _ hγ ↦ mk_Iio_lt_lift_of_lt_ord ((Set.mem_Ico.mp hγ).2.trans hα_ord_lt)
  have hne : ∃ γ ∈ Set.Ico (1 : Ordinal.{0}) α.ord, 0 < γ :=
    ⟨1, ⟨le_rfl, Ordinal.one_lt_omega0.trans_le hω_le_α⟩, zero_lt_one⟩
  obtain ⟨g_seq, hg_supp, hg_rep, _⟩ :=
    exists_two_pow_c_repeated_enumeration hcard hΓ hne
  obtain ⟨A, Φ, hA_disj, _, hA_card, hΦ_inj, hΦ_plim, hΦ_pres, hΦ_sep_pair, _⟩ :=
    prop_alpha hcard hα_gt.le hα_lt hp'_sel hp'_inc g_seq hg_supp
  have hΦ_sep_sub : ∀ (q₁ q₂ : Ultrafilter ℕ), q₁ ≠ q₂ →
      ∀ (β₀ γ₀ β₁ γ₁ : Ordinal.{0}),
        Order.IsSuccPrelimit β₀ → Order.IsSuccPrelimit γ₀ →
        Order.IsSuccPrelimit β₁ → Order.IsSuccPrelimit γ₁ →
        ∀ (hβ₀ : β₀ < α.ord) (hγ₀ : γ₀ < α.ord) (hβ₁ : β₁ < α.ord) (hγ₁ : γ₁ < α.ord),
        β₀ ≠ γ₀ → β₁ ≠ γ₁ →
        (q₁ : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_gt.le hβ₀ n).trans hα_ord_lt⟩) -
          Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_gt.le hγ₀ n).trans hα_ord_lt⟩)) ≠
        (q₂ : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_gt.le hβ₁ n).trans hα_ord_lt⟩) -
          Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_gt.le hγ₁ n).trans hα_ord_lt⟩)) :=
    fun q₁ q₂ hne β₀ γ₀ β₁ γ₁ hp0 hq0 hp1 hq1 hb0 hg0 hb1 hg1 h0 h1 ↦
      (hΦ_sep_pair q₁ q₂ hne β₀ γ₀ β₁ γ₁ hp0 hq0 hp1 hq1 hb0 hg0 hb1 hg1 h0 h1).2
  obtain ⟨K, S, P, lam_opt, hK_mono, hS_mono, _, hK_zero, _, _, _, _, _, _, hKS_disj, _, _,
      hP_iff, hP_ii, hlam_spec, _⟩ :=
    lema_alpha hcard hα_gt hα_lt g_seq hg_rep hA_disj hA_card hΦ_inj hΦ_plim hΦ_pres hΦ_sep_sub
  let K_all : Set OrdI := ⋃ ξ : OrdI, K ξ
  have hK_all_compl : ∀ ξ : OrdI, K_all ⊆ (S ξ)ᶜ := by
    intro ξ x hx hxS
    obtain ⟨ζ, hxK⟩ := Set.mem_iUnion.mp hx
    let m := max ξ ζ
    exact Set.disjoint_left.mp (hKS_disj m)
      (hK_mono (le_max_right _ _) hxK) (hS_mono (le_max_left _ _) hxS)
  let G₁_sub : AddSubgroup (OrdI → UnitAddCircle) := (suppSubmodule K_all).toAddSubgroup.map Φ
  let G₁ : Type 1 := G₁_sub
  have hG₁_tor : IsAddTorsionFree G₁ :=
    pi_embedding_subgroup_torsionFree hΦ_inj (suppSubmodule K_all).toAddSubgroup
  have hG₁_le : #G₁ ≤ #(ULift.{1} (Set (Set ℕ))) := by
    let pick : G₁ → (OrdI →₀ ℚ) := fun x ↦ Classical.choose x.2
    have hpick_inj : Function.Injective pick := by
      intro x y hxy
      apply Subtype.ext
      have hx := (Classical.choose_spec x.2).2
      have hy := (Classical.choose_spec y.2).2
      rw [← hx, ← hy, show Classical.choose x.2 = Classical.choose y.2 from hxy]
    have hK₀_mk : #(ULift.{1} (Set (Set ℕ))) = twoPowCLift := by
      rw [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat,
        Cardinal.two_power_aleph0]
    rw [hK₀_mk, ← mk_finsupp_rat_twoPowC]
    exact Cardinal.mk_le_of_injective hpick_inj
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hG₁_le
  let f_emb : G₁ → Set (Set ℕ) := fun x ↦ (emb x).down
  have hf_emb_inj : Function.Injective f_emb := fun x y h ↦
    emb.injective (ULift.down_injective h)
  let G : Type := Set.range f_emb
  let e : G ≃ G₁ := (Equiv.ofInjective f_emb hf_emb_inj).symm
  let addG : AddCommGroup G := e.addCommGroup
  let eHom : @AddMonoidHom G G₁ addG.toAddZeroClass.toAddZero inferInstance :=
    { toFun := e
      map_zero' := e.apply_symm_apply 0
      map_add' := fun x y ↦ e.apply_symm_apply (e x + e y) }
  let topG : TopologicalSpace G := TopologicalSpace.induced eHom inferInstance
  have htopAdd : @IsTopologicalAddGroup G topG addG.toAddGroup :=
    @isTopologicalAddGroup_induced G₁ G inferInstance inferInstance inferInstance
      (@AddMonoidHom G G₁ addG.toAddZeroClass.toAddZero inferInstance) addG.toAddGroup _ _ eHom
  have he_homeo : @Homeomorph G G₁ topG inferInstance :=
    { toEquiv := e
      continuous_toFun := @continuous_induced_dom G G₁ inferInstance (f := eHom)
      continuous_invFun := by
        refine (@continuous_iff_le_induced G₁ G e.symm inferInstance topG).mpr ?_
        dsimp only [topG]
        rw [induced_compose]
        have hcomp : (⇑eHom ∘ ⇑e.symm) = id := funext fun x ↦ e.apply_symm_apply x
        rw [hcomp, induced_id] }
  have hT2 : @T2Space G topG := he_homeo.isEmbedding.t2Space
  have hTor : @IsAddTorsionFree G addG.toAddMonoid :=
    @Function.Injective.isAddTorsionFree G G₁ addG.toAddMonoid inferInstance hG₁_tor
      eHom e.injective
  refine ⟨G, addG, topG, htopAdd, hT2, hTor, ?_, ?_⟩
  · intro γ hγ
    let γ₀ : Ordinal.{0} := max (1 : Ordinal.{0}) (#γ).ord
    have hγ₀_mem : γ₀ ∈ Set.Ico (1 : Ordinal.{0}) α.ord :=
      ⟨le_max_left _ _,
        max_lt (Ordinal.one_lt_omega0.trans_le hω_le_α) (Cardinal.ord_lt_ord.mpr hγ)⟩
    let B : Type 1 := {β : Ordinal.{0} // β < γ₀}
    have hB_cc : CountablyCompactSpace (B → G₁) := by
      refine countablyCompactSpace_of_injective_seq_clusterPt fun y hy_inj ↦ ?_
      have hex_z : ∀ (n : ℕ) (β : B), ∃ z ∈ suppSubmodule K_all, Φ z = (y n β).1 :=
        fun n β ↦ (y n β).2
      choose z hz_mem hz_eq using hex_z
      have hz_inj : Function.Injective z := by
        intro n₁ n₂ h
        apply hy_inj
        ext1 β
        apply Subtype.ext
        rw [← hz_eq n₁ β, ← hz_eq n₂ β, h]
      let s := BoundedTupleSeq.ofInjective hreg aleph0_lt_two_pow_continuum
        ⟨γ₀, hγ₀_mem⟩ (hγ₀_mem.2.trans hα_ord_lt) z hz_inj
      have hs_sub : s.totalSupport ⊆ K_all := by
        intro θ hθ
        rw [BoundedTupleSeq.mem_totalSupport_iff] at hθ
        rcases hθ with ⟨n, β, hmem⟩
        exact mem_suppSubmodule_iff.mp (hz_mem n β) hmem
      have hs_card : #s.totalSupport < twoPowCLift :=
        BoundedTupleSeq.card_totalSupport_lt hreg aleph0_lt_two_pow_continuum s
          (hγ₀_mem.2.trans hα_ord_lt)
      obtain ⟨ξ₀, hξ₀_sub⟩ :=
        exists_mem_chain_of_subset_iUnion_of_card_lt hreg hK_mono hs_sub hs_card
      have hex_ξ : ∃ ξ : OrdI, ∃ ν : OrdIGe, lam_opt ξ = some ν ∧ g_seq ν = s := by
        by_contra hnone
        push Not at hnone
        have hex_some : ∀ ξ : {ξ : OrdI // ξ₀ ≤ ξ}, ∃ ν : OrdIGe, lam_opt ξ.1 = some ν := by
          intro ξ
          cases hlam : lam_opt ξ.1 with
          | some ν => exact ⟨ν, rfl⟩
          | none =>
            exfalso
            have hs_K : s.totalSupport ⊆ K ξ.1 := hξ₀_sub.trans (hK_mono ξ.2)
            have hspec := hlam_spec ξ.1
            rw [hlam] at hspec
            obtain ⟨η, -, ν, hη_lam, hν_s⟩ := hspec.2 s hs_K
            exact hnone η ν hη_lam hν_s
        choose νOf hνOf using hex_some
        have hex_δ : ∀ ξ : {ξ : OrdI // ξ₀ ≤ ξ},
            ∃ δ : OrdIGe, g_seq (νOf ξ) = g_seq δ ∧
              ∀ γ' : OrdIGe, (g_seq γ').totalSupport ⊆ K ξ.1 →
                (∀ η < ξ.1, ∀ ν', lam_opt η = some ν' → g_seq γ' ≠ g_seq ν') → δ ≤ γ' := by
          intro ξ
          have hspec := hlam_spec ξ.1
          rw [hνOf ξ] at hspec
          exact hspec.2.2.1
        choose δOf hδOf_eq hδOf_min using hex_δ
        have hθ₀_ex : {θ : OrdIGe | g_seq θ = s}.Nonempty := by
          rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hg_rep s]
          exact (Cardinal.aleph0_pos.trans_le aleph0_le_lift_twoPowC).ne'
        obtain ⟨θ₀, hθ₀⟩ := hθ₀_ex
        have hδ_le : ∀ ξ : {ξ : OrdI // ξ₀ ≤ ξ}, δOf ξ ≤ θ₀ := by
          intro ξ
          refine hδOf_min ξ θ₀ ?_ fun η _ ν' hν' ↦ ?_
          · rw [hθ₀]
            exact hξ₀_sub.trans (hK_mono ξ.2)
          · rw [hθ₀]
            exact (hnone η ν' hν').symm
        have hδ_inj : Function.Injective (fun ξ : {ξ : OrdI // ξ₀ ≤ ξ} ↦
            (⟨δOf ξ, hδ_le ξ⟩ : {δ : OrdIGe // δ ≤ θ₀})) := by
          intro ξ₁ ξ₂ hEq
          have hval : δOf ξ₁ = δOf ξ₂ := congrArg Subtype.val hEq
          rcases lt_trichotomy ξ₁.1 ξ₂.1 with hlt | heq | hgt
          · exfalso
            have hspec₂ := hlam_spec ξ₂.1
            rw [hνOf ξ₂] at hspec₂
            have hne₂ := hspec₂.2.1 ξ₁.1 hlt (νOf ξ₁) (hνOf ξ₁)
            rw [hδOf_eq ξ₂, ← hval, ← hδOf_eq ξ₁] at hne₂
            exact hne₂ rfl
          · exact Subtype.ext heq
          · exfalso
            have hspec₁ := hlam_spec ξ₁.1
            rw [hνOf ξ₁] at hspec₁
            have hne₁ := hspec₁.2.1 ξ₂.1 hgt (νOf ξ₂) (hνOf ξ₂)
            rw [hδOf_eq ξ₁, hval, ← hδOf_eq ξ₂] at hne₁
            exact hne₁ rfl
        have htail_ge : twoPowCLift ≤ #{ξ : OrdI // ξ₀ ≤ ξ} := by
          rw [← mk_ordI_eq]
          refine Cardinal.mk_le_of_injective
            (f := fun η : OrdI ↦ (⟨⟨ξ₀.1 + η.1,
              Ordinal.isPrincipal_add_ord aleph0_lt_two_pow_continuum.le ξ₀.2 η.2⟩,
              show ξ₀.1 ≤ ξ₀.1 + η.1 from le_self_add⟩ : {ξ : OrdI // ξ₀ ≤ ξ})) ?_
          intro a b h
          exact Subtype.ext (add_left_cancel
            (congrArg (fun x : {ξ : OrdI // ξ₀ ≤ ξ} ↦ x.1.1) h))
        have hhead_lt : #{δ : OrdIGe // δ ≤ θ₀} < twoPowCLift := by
          have hθ₀_succ : θ₀.1.1 + 1 < twoPowC.ord :=
            (Cardinal.isSuccLimit_ord aleph0_lt_two_pow_continuum.le).add_one_lt θ₀.1.2
          let ι' : {δ : OrdIGe // δ ≤ θ₀} → {α' : Ordinal.{0} // α' < θ₀.1.1 + 1} :=
            fun δ ↦ ⟨δ.1.1.1, show δ.1.1.1 < θ₀.1.1 + 1 from
              Order.succ_eq_add_one θ₀.1.1 ▸ Order.lt_succ_of_le (show δ.1.1.1 ≤ θ₀.1.1 from δ.2)⟩
          have hι'_inj : Function.Injective ι' := fun a b h ↦
            Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          exact (Cardinal.mk_le_of_injective hι'_inj).trans_lt
            (mk_Iio_lt_lift_of_lt_ord hθ₀_succ)
        exact (htail_ge.trans (Cardinal.mk_le_of_injective hδ_inj)).not_gt hhead_lt
      obtain ⟨ξ, ν, hlam_eq, hν_eq⟩ := hex_ξ
      have hspec := hlam_spec ξ
      rw [hlam_eq] at hspec
      have hlim_s : ∀ β : {β : Ordinal.{0} // β < s.γ.1},
          ∃ w ∈ (suppSubmodule (K (succI ξ))).toAddSubgroup.map Φ,
            Filter.Tendsto (fun n ↦ Φ (s.g n β)) (p' ν : Filter ℕ) (𝓝 w) := by
        rw [← hν_eq]
        exact hspec.2.2.2
      choose w hw_mem hw_tend using hlim_s
      have hw_G₁ : ∀ β : B, w β ∈ G₁_sub := fun β ↦ by
        rcases hw_mem β with ⟨d, hd, hd_eq⟩
        exact ⟨d, mem_suppSubmodule_iff.mpr
          ((mem_suppSubmodule_iff.mp hd).trans (Set.subset_iUnion K _)), hd_eq⟩
      let w_G₁ : B → G₁ := fun β ↦ ⟨w β, hw_G₁ β⟩
      refine ⟨w_G₁, mapClusterPt_of_isFree_tendsto (hp'_sel ν).isFree
        (tendsto_pi_nhds.mpr fun β ↦ ?_)⟩
      rw [IsEmbedding.subtypeVal.tendsto_nhds_iff]
      have h_eq : (Subtype.val ∘ fun i ↦ y i β) = fun n ↦ Φ (s.g n β) :=
        funext fun n ↦ (hz_eq n β).symm
      rw [h_eq]
      exact hw_tend β
    have hγ_le_B : Cardinal.lift.{1} #γ ≤ Cardinal.lift.{0} #B := by
      have hB_mk : #B = Cardinal.lift.{1} γ₀.card := Ordinal.cardinalMk_Iio γ₀
      rw [hB_mk, Cardinal.lift_uzero, Cardinal.lift_le]
      calc #γ = (#γ).ord.card := (Cardinal.card_ord #γ).symm
        _ ≤ γ₀.card := Ordinal.card_le_card (le_max_right _ _)
    have hγ_cc_G₁ : CountablyCompactSpace (γ → G₁) :=
      @countablyCompactSpace_pi_of_card_le γ B G₁ inferInstance hB_cc hγ_le_B
    have hpi_homeo : @Homeomorph (γ → G) (γ → G₁) (@Pi.topologicalSpace γ (fun _ ↦ G)
        (fun _ ↦ topG)) inferInstance :=
      @Homeomorph.piCongrRight γ (fun _ ↦ G) (fun _ ↦ G₁) (fun _ ↦ topG)
        (fun _ ↦ inferInstance) (fun _ ↦ he_homeo)
    refine (@isCountablyCompact_univ_iff (γ → G) (@Pi.topologicalSpace γ (fun _ ↦ G)
        (fun _ ↦ topG))).mp ?_
    refine (@Topology.IsInducing.isCountablyCompact_iff (γ → G) (γ → G₁)
        (@Pi.topologicalSpace γ (fun _ ↦ G) (fun _ ↦ topG)) inferInstance
        Set.univ hpi_homeo hpi_homeo.isInducing).mpr ?_
    rw [Set.image_univ, hpi_homeo.surjective.range_eq]
    exact hγ_cc_G₁.isCountablyCompact_univ
  · intro κ hκ hcc
    have hpi_homeo : @Homeomorph (κ → G) (κ → G₁) (@Pi.topologicalSpace κ (fun _ ↦ G)
        (fun _ ↦ topG)) inferInstance :=
      @Homeomorph.piCongrRight κ (fun _ ↦ G) (fun _ ↦ G₁) (fun _ ↦ topG)
        (fun _ ↦ inferInstance) (fun _ ↦ he_homeo)
    have hcc_G₁ : CountablyCompactSpace (κ → G₁) := by
      rw [← isCountablyCompact_univ_iff, ← hpi_homeo.surjective.range_eq, ← Set.image_univ]
      exact (@CountablyCompactSpace.isCountablyCompact_univ (κ → G)
        (@Pi.topologicalSpace κ (fun _ ↦ G) (fun _ ↦ topG)) hcc).image
        (@Homeomorph.continuous (κ → G) (κ → G₁)
          (@Pi.topologicalSpace κ (fun _ ↦ G) (fun _ ↦ topG)) inferInstance hpi_homeo)
    let LimLt := {θ : Ordinal.{0} // Order.IsSuccLimit θ ∧ θ < α.ord}
    have hκ_mk : #(ULift.{1} κ) = #LimLt := by
      rw [Cardinal.mk_uLift, hκ, card_isSuccLimit_lt_ord hα_gt]
    obtain ⟨e_lim⟩ := Cardinal.eq.mp hκ_mk
    let ordShift (β : Ordinal.{0}) (hβ : β < α.ord) (n : ℕ) : OrdI :=
      ⟨β + n, (add_natCast_lt_ord hα_gt.le hβ n).trans hα_ord_lt⟩
    have hshift_mem : ∀ (β : Ordinal.{0}) (hβ : β < α.ord) (n : ℕ),
        Φ (chi (ordShift β hβ n)) ∈ G₁_sub := by
      intro β hβ n
      refine ⟨chi (ordShift β hβ n), chi_mem_suppSubmodule (Set.mem_iUnion.mpr ⟨zeroI, ?_⟩), rfl⟩
      rw [show zeroI = ⟨0, Ordinal.omega0_pos.trans omega0_lt_two_pow_continuum_ord⟩ from rfl,
        hK_zero]
      exact add_natCast_lt_ord hα_gt.le hβ n
    let z₁ : ℕ → (κ → G₁) := fun n k ↦
      ⟨Φ (chi (ordShift (e_lim ⟨k⟩).1 (e_lim ⟨k⟩).2.2 n)),
        hshift_mem (e_lim ⟨k⟩).1 (e_lim ⟨k⟩).2.2 n⟩
    obtain ⟨q₀, hq₀_free, x₀, hx₀⟩ :=
      countablyCompactSpace_iff_forall_exists_isFree_tendsto.mp hcc_G₁ z₁
    have hq₀_lim_eq : ∀ (β : Ordinal.{0}) (hl : Order.IsSuccLimit β) (hβ : β < α.ord),
        (q₀ : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift β hβ n))) =
          (x₀ (e_lim.symm ⟨β, hl, hβ⟩).down).1 := by
      intro β hl hβ
      let k : κ := (e_lim.symm ⟨β, hl, hβ⟩).down
      have hek : e_lim ⟨k⟩ = ⟨β, hl, hβ⟩ := e_lim.apply_symm_apply _
      have hcoord : Filter.Tendsto (fun n ↦ z₁ n k) (q₀ : Filter ℕ) (𝓝 (x₀ k)) :=
        (tendsto_pi_nhds.mp hx₀) k
      have hval_tend :
          Filter.Tendsto (fun n ↦ Φ (chi (ordShift β hβ n))) (q₀ : Filter ℕ) (𝓝 (x₀ k).1) := by
        have hfun : (fun n ↦ Φ (chi (ordShift β hβ n))) = fun n ↦ (z₁ n k).1 := funext fun n ↦ by
          dsimp only [z₁]
          exact congrArg (fun x ↦ Φ (chi x)) (Subtype.ext (by rw [hek]))
        rw [hfun]
        exact (IsEmbedding.subtypeVal.continuous.tendsto (x₀ k)).comp hcoord
      exact hval_tend.limUnder_eq
    have hq₀_cal : q₀.IsFree ∧ ∀ (θ : Ordinal.{0}), Order.IsSuccLimit θ → ∀ (hθ : θ < α.ord),
        (q₀ : Filter ℕ).limUnder (fun n : ℕ ↦ Φ (chi (ordShift θ hθ n))) ∈ Φ.range := by
      refine ⟨hq₀_free, fun θ hl hθ ↦ ?_⟩
      rw [hq₀_lim_eq θ hl hθ]
      rcases (x₀ (e_lim.symm ⟨θ, hl, hθ⟩).down).2 with ⟨d, -, hd_eq⟩
      exact ⟨d, hd_eq⟩
    have hω_lim : Order.IsSuccLimit Ordinal.omega0 := Ordinal.isSuccLimit_omega0
    have hω2_lim : Order.IsSuccLimit (Ordinal.omega0 + Ordinal.omega0) :=
      Ordinal.isSuccLimit_add Ordinal.omega0 Ordinal.isSuccLimit_omega0
    have hω_lt : Ordinal.omega0 < α.ord := by
      rw [Cardinal.lt_ord, Ordinal.card_omega0]
      exact hα_gt
    have hω2_lt : Ordinal.omega0 + Ordinal.omega0 < α.ord := by
      rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0, Cardinal.add_eq_self le_rfl]
      exact hα_gt
    have hω_lt_ω2 : Ordinal.omega0 < Ordinal.omega0 + Ordinal.omega0 :=
      lt_add_of_pos_right Ordinal.omega0 Ordinal.omega0_pos
    obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ :=
      (x₀ (e_lim.symm ⟨Ordinal.omega0, hω_lim, hω_lt⟩).down).2
    obtain ⟨d₂, hd₂_mem, hd₂_eq⟩ :=
      (x₀ (e_lim.symm ⟨Ordinal.omega0 + Ordinal.omega0, hω2_lim, hω2_lt⟩).down).2
    have hsupp_fin : ((d₁.support ∪ d₂.support : Finset OrdI) : Set OrdI) ⊆ K_all := by
      rintro θ hθ
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hθ) with h1 | h2
      · exact mem_suppSubmodule_iff.mp hd₁_mem h1
      · exact mem_suppSubmodule_iff.mp hd₂_mem h2
    have hsupp_card : #(((d₁.support ∪ d₂.support : Finset OrdI) : Set OrdI)) < twoPowCLift :=
      (Cardinal.finset_card_lt_aleph0 _).trans_le aleph0_le_lift_twoPowC
    obtain ⟨ξ, hξ_sub⟩ :=
      exists_mem_chain_of_subset_iUnion_of_card_lt hreg hK_mono hsupp_fin hsupp_card
    have hd₁_ξ : d₁ ∈ suppSubmodule (K ξ) := mem_suppSubmodule_iff.mpr fun θ hθ ↦
      hξ_sub (Finset.mem_coe.mpr (Finset.mem_union_left _ hθ))
    have hd₂_ξ : d₂ ∈ suppSubmodule (K ξ) := mem_suppSubmodule_iff.mpr fun θ hθ ↦
      hξ_sub (Finset.mem_coe.mpr (Finset.mem_union_right _ hθ))
    have hq₀_P : q₀ ∈ P ξ := by
      rw [hP_iff ξ q₀]
      refine ⟨hq₀_cal, Ordinal.omega0, Ordinal.omega0 + Ordinal.omega0, hω_lt, hω2_lt,
        hω_lim, hω2_lim, hω_lt_ω2, d₁ - d₂, (suppSubmodule (K ξ)).sub_mem hd₁_ξ hd₂_ξ, ?_⟩
      rw [map_sub, hd₁_eq, hd₂_eq, pi_unitAddCircle_limUnder_sub,
        hq₀_lim_eq Ordinal.omega0 hω_lim hω_lt,
        hq₀_lim_eq (Ordinal.omega0 + Ordinal.omega0) hω2_lim hω2_lt]
    obtain ⟨β, hβ, hl, hnot⟩ := hP_ii ξ q₀ hq₀_P
    apply hnot
    rw [hq₀_lim_eq β hl hβ]
    rcases (x₀ (e_lim.symm ⟨β, hl, hβ⟩).down).2 with ⟨d, hd, hdeq⟩
    exact ⟨d, mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans (hK_all_compl ξ)),
      hdeq⟩

end ComfortUncountableLtSection

end Papers.arxiv_2210_08688
