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
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactness.CountablyCompact

import PaperLib.Topology.Compactness.PCompact
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2210_08688.CardinalComfortBase
import Papers.arxiv_2210_08688.ComfortAlphaProp
import Papers.arxiv_2210_08688.ComfortAlphaUncountable
import Papers.arxiv_2210_08688.Defs
import Papers.arxiv_2210_08688.UltrapowerPLim

/-!
# Comfort's Question for $\alpha = \aleph_0$ and All Infinite $\alpha < 2^{\mathfrak{c}}$

This module completes the formalization of Section 4.2 of `arXiv:2210.08688v1`, proving the
final theorem of Section 4.2 for $\alpha = \aleph_0$ (`comfort_aleph0`) and assembling it with
`comfort_uncountable_lt` to establish Theorem 4.7 (`comfort_lt_two_pow_continuum`) for every
infinite cardinal $\aleph_0 \le \alpha < 2^{\mathfrak{c}}$: under
$2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and the existence of $2^{\mathfrak{c}}$ pairwise
Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$, there exists a torsion-free
Hausdorff topological Abelian group $G$ (`G : Type`) such that $G^\gamma$ is countably compact for
every $\gamma$ with $\#\gamma < \alpha$ while $G^\alpha$ is not countably compact.

## Main declarations

- `Papers.arxiv_2210_08688.comfort_aleph0`: construction for $\alpha = \aleph_0$ via finite
  tuple sequences ($1 \le \gamma < \omega$), Cantor-paired sequences in $\omega$, and a
  finite-rank linear-dependence argument over $\mathbb{Q}$ at successor stages.
- `Papers.arxiv_2210_08688.comfort_lt_two_pow_continuum`: unified statement of Theorem 4.7 for
  all infinite cardinals $\aleph_0 \le \alpha < 2^{\mathfrak{c}}$.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 4.2:
  - Theorem 4.7 ($\alpha = \aleph_0$ case) -> `Papers.arxiv_2210_08688.comfort_aleph0`
  - Theorem 4.7 (all $\aleph_0 \le \alpha < 2^{\mathfrak{c}}$) ->
    `Papers.arxiv_2210_08688.comfort_lt_two_pow_continuum`

## Formalization Notes

- As documented in `Papers/arxiv_2210_08688/CardinalComfortBase.lean`
  (`counterexample_lemaalpha_aleph0`), the literal statement of `\label{Lemaalpha}` indexes
  tuple lengths over $[\omega, \alpha)$ and defines $P_\xi$ using pairs of limit ordinals
  $\beta_1 < \beta_2 < \alpha$; at $\alpha = \aleph_0$, $[\omega, \omega)$ is empty and no pairs
  of limit ordinals exist below $\omega$. Here `comfort_aleph0` repairs `\label{Lemaalpha}` at
  $\alpha = \aleph_0$ by taking $\Gamma = [1, \omega)$ for `BoundedTupleSeq`, indexing sequences
  via `Nat.pairEquiv` inside $\omega$, defining $P_\xi$ via nonzero finitely supported integer
  linear combinations $m : \mathbb{N} \to_0 \mathbb{Z}$, and establishing the successor-stage
  escape via finite-dimensional $\mathbb{Q}$-linear dependence on $A_\nu \setminus K_\eta$
  together with the `Option` saturation branch (returning `none` once all bounded-support
  sequences supported in $K_\xi$ have been exhausted).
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

private lemma aleph0_lt_lift_twoPowC : (ℵ₀ : Cardinal.{1}) < twoPowCLift := by
  have hlt : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < twoPowCLift :=
    Cardinal.lift_lt.mpr aleph0_lt_two_pow_continuum
  rwa [Cardinal.lift_aleph0] at hlt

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

private lemma mk_ordI_head_aleph0 :
    #{θ : OrdI | θ.1 < (ℵ₀ : Cardinal.{0}).ord} = (ℵ₀ : Cardinal.{1}) := by
  have hord : (ℵ₀ : Cardinal.{0}).ord < twoPowC.ord :=
    Cardinal.ord_lt_ord.mpr aleph0_lt_two_pow_continuum
  let e : {θ : OrdI | θ.1 < (ℵ₀ : Cardinal.{0}).ord} ≃
      {θ : Ordinal.{0} // θ < (ℵ₀ : Cardinal.{0}).ord} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.trans hord⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr e, mk_Iio_ord_eq_lift (ℵ₀ : Cardinal.{0}), Cardinal.lift_aleph0]

private lemma pi_unitAddCircle_tendsto_limUnder {ι : Type*} (p : Ultrafilter ℕ)
    (u : ℕ → (ι → UnitAddCircle)) :
    Filter.Tendsto u (p : Filter ℕ) (𝓝 ((p : Filter ℕ).limUnder u)) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' (p.map u)
    (Filter.mem_map.mpr (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _))
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private lemma pi_unitAddCircle_tendsto_finset_sum {ι α : Type*} (p : Ultrafilter ℕ)
    (s : Finset α) (u : α → ℕ → (ι → UnitAddCircle)) (y : α → (ι → UnitAddCircle))
    (hu : ∀ i ∈ s, Filter.Tendsto (u i) (p : Filter ℕ) (𝓝 (y i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, u i k) (p : Filter ℕ) (𝓝 (∑ i ∈ s, y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun k ↦ ∑ i ∈ insert a s, u i k) = fun k ↦ u a k + ∑ i ∈ s, u i k := by
      funext k
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma pi_unitAddCircle_limUnder_finsupp_sum {ι : Type*} (p : Ultrafilter ℕ)
    (m : ℕ →₀ ℤ) (u : ℕ → ℕ → (ι → UnitAddCircle)) :
    (p : Filter ℕ).limUnder (fun k ↦ m.sum (fun i c ↦ c • u i k)) =
      m.sum (fun i c ↦ c • (p : Filter ℕ).limUnder (u i)) := by
  have htend :
      Filter.Tendsto (fun k ↦ m.sum (fun i c ↦ c • u i k)) (p : Filter ℕ)
        (𝓝 (m.sum (fun i c ↦ c • (p : Filter ℕ).limUnder (u i)))) := by
    simp only [Finsupp.sum]
    exact pi_unitAddCircle_tendsto_finset_sum p m.support (fun i k ↦ m i • u i k)
      (fun i ↦ m i • (p : Filter ℕ).limUnder (u i))
      fun i _ ↦ (pi_unitAddCircle_tendsto_limUnder p (u i)).zsmul (m i)
  exact htend.limUnder_eq

private lemma pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq {ι : Type*}
    (p : Ultrafilter ℕ) (u : ℕ → (ι → UnitAddCircle)) (θ : ι) (c : UnitAddCircle)
    (hev : ∀ᶠ k in (p : Filter ℕ), u k θ = c) :
    (p : Filter ℕ).limUnder u θ = c := by
  have hlim : Filter.Tendsto u (p : Filter ℕ) (𝓝 ((p : Filter ℕ).limUnder u)) :=
    pi_unitAddCircle_tendsto_limUnder p u
  have hcoord :
      Filter.Tendsto (fun k ↦ u k θ) (p : Filter ℕ) (𝓝 ((p : Filter ℕ).limUnder u θ)) :=
    (continuous_apply θ).continuousAt.tendsto.comp hlim
  have hconst : Filter.Tendsto (fun k ↦ u k θ) (p : Filter ℕ) (𝓝 c) :=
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

private noncomputable def pairOrd (n k : ℕ) : OrdI :=
  ⟨(Nat.pairEquiv (n, k) : Ordinal.{0}),
    (Ordinal.natCast_lt_omega0 _).trans omega0_lt_two_pow_continuum_ord⟩

private lemma pairOrd_lt_aleph0_ord (n k : ℕ) :
    (pairOrd n k).1 < (ℵ₀ : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph0]
  exact Ordinal.natCast_lt_omega0 _

private lemma pairOrd_injective : Function.Injective (fun p : ℕ × ℕ ↦ pairOrd p.1 p.2) := by
  intro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
  have h1 : (Nat.pairEquiv (n₁, k₁) : Ordinal.{0}) = Nat.pairEquiv (n₂, k₂) :=
    congrArg Subtype.val h
  exact Nat.pairEquiv.injective (Nat.cast_injective h1)

private lemma pairOrd_right_injective (n : ℕ) : Function.Injective (pairOrd n) :=
  fun _ _ h ↦ (Prod.mk.inj (pairOrd_injective h)).2

private lemma pairOrd_ne_of_ne_left {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) (k₁ k₂ : ℕ) :
    pairOrd n₁ k₁ ≠ pairOrd n₂ k₂ :=
  fun h ↦ hne (Prod.mk.inj (pairOrd_injective h)).1

private lemma suppSubmodule_eq_span_image_chi {D : Set OrdI} (hD : D.Finite) :
    suppSubmodule D = Submodule.span ℚ ((hD.toFinset.image chi : Finset (OrdI →₀ ℚ)) :
      Set (OrdI →₀ ℚ)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have hx_sum : x = ∑ θ ∈ x.support, x θ • chi θ := by
      conv_lhs => rw [← Finsupp.sum_single x]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      change Finsupp.single θ (x θ) = x θ • Finsupp.single θ (1 : ℚ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun θ hθ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem chi
      (hD.mem_toFinset.mpr (mem_suppSubmodule_iff.mp hx hθ)))
  · rintro _ hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨θ, hθ, rfl⟩
    exact chi_mem_suppSubmodule (hD.mem_toFinset.mp hθ)

private lemma exists_nonzero_int_comb_of_supp_finite {D : Set OrdI} (hD : D.Finite)
    (t : ℕ → (OrdI →₀ ℚ)) (ht : ∀ n : ℕ, t n ∈ suppSubmodule D) :
    ∃ m : ℕ →₀ ℤ, m ≠ 0 ∧ m.sum (fun k a ↦ a • t k) = 0 := by
  classical
  let D_fin : Finset OrdI := hD.toFinset
  let S_chi : Finset (OrdI →₀ ℚ) := D_fin.image chi
  let r : ℕ := D_fin.card
  let W : Submodule ℚ (OrdI →₀ ℚ) := suppSubmodule D
  have hW_eq : W = Submodule.span ℚ (S_chi : Set (OrdI →₀ ℚ)) :=
    suppSubmodule_eq_span_image_chi hD
  have hW_fin : Module.Finite ℚ W := by
    rw [hW_eq]
    exact Module.Finite.span_of_finite ℚ S_chi.finite_toSet
  have hW_rk : Module.finrank ℚ W ≤ r := by
    rw [hW_eq]
    have hle := finrank_span_le_card (R := ℚ) (S_chi : Set (OrdI →₀ ℚ))
    have hto : (S_chi : Set (OrdI →₀ ℚ)).toFinset = S_chi := by ext x; simp
    rw [hto] at hle
    exact hle.trans Finset.card_image_le
  let v : Fin (r + 1) → W := fun i ↦ ⟨t i.1, ht i.1⟩
  have hnot_li : ¬ LinearIndependent ℚ v := by
    intro hli
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_fin] at hcard
    exact (Nat.lt_succ_self r).not_ge (hcard.trans hW_rk)
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  rcases hnot_li with ⟨c, hcsum, i₀, hi₀⟩
  have hsum_t : ∑ i : Fin (r + 1), c i • t i.1 = 0 := by
    have hval := congrArg Subtype.val hcsum
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hval
  let denProd : ℕ := ∏ i : Fin (r + 1), (c i).den
  have hden_pos : 0 < denProd := Finset.prod_pos fun i _ ↦ (c i).pos
  let m_fin : Fin (r + 1) → ℤ := fun i ↦ (c i).num * ((denProd / (c i).den : ℕ) : ℤ)
  have hm_cast : ∀ i : Fin (r + 1), (m_fin i : ℚ) = (denProd : ℚ) * c i := by
    intro i
    have hdvd : (c i).den ∣ denProd := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    have hmul : ((denProd / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (denProd : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hdiv : ((denProd / (c i).den : ℕ) : ℚ) = (denProd : ℚ) / ((c i).den : ℚ) :=
      (eq_div_iff hden_ne).mpr hmul
    calc (m_fin i : ℚ)
        = ((c i).num : ℚ) * ((denProd / (c i).den : ℕ) : ℤ) := by
          simp only [m_fin, Int.cast_mul, Int.cast_natCast]
      _ = ((c i).num : ℚ) * ((denProd : ℚ) / ((c i).den : ℚ)) := by
          rw [Int.cast_natCast, hdiv]
      _ = (denProd : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by ring
      _ = (denProd : ℚ) * c i := by rw [Rat.num_div_den]
  let m : ℕ →₀ ℤ := ∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (m_fin i)
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hval : m i₀.1 = 0 := DFunLike.congr_fun hm0 i₀.1
    have happ : m i₀.1 = m_fin i₀ := by
      simp only [m, Finset.sum_apply']
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        simp [Fin.val_injective.ne hj]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    have hq0 : (m_fin i₀ : ℚ) = 0 := by rw [← happ, hval]; simp
    rw [hm_cast i₀] at hq0
    have hdp_ne : (denProd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    exact hi₀ ((mul_eq_zero.mp hq0).resolve_left hdp_ne)
  have hz : ∀ k : ℕ, (0 : ℤ) • t k = 0 := fun k ↦ zero_smul ℤ (t k)
  have hadd : ∀ (k : ℕ) (a b : ℤ), (a + b) • t k = a • t k + b • t k :=
    fun k a b ↦ add_smul a b (t k)
  have hsum_single : ∀ s : Finset (Fin (r + 1)),
      (∑ i ∈ s, Finsupp.single (i : ℕ) (m_fin i)).sum (fun k a ↦ a • t k) =
        ∑ i ∈ s, m_fin i • t (i : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' hz hadd, Finset.sum_insert ha, ih,
        Finsupp.sum_single_index (hz a.1)]
  refine ⟨m, hm_ne, ?_⟩
  rw [hsum_single Finset.univ]
  calc ∑ i : Fin (r + 1), m_fin i • t (i : ℕ)
      = ∑ i : Fin (r + 1), (m_fin i : ℚ) • t (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Int.cast_smul_eq_zsmul ℚ (m_fin i) (t i.1)).symm
    _ = ∑ i : Fin (r + 1), ((denProd : ℚ) * c i) • t (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hm_cast i]
    _ = (denProd : ℚ) • ∑ i : Fin (r + 1), c i • t (i : ℕ) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul]
    _ = 0 := by rw [hsum_t, smul_zero]

end Helpers

section LemaAlpha0Section

private structure LemaAlpha0Stage : Type 1 where
  K : Set OrdI
  S : Set OrdI
  lam_opt : Option OrdIGe
  head_sub : {θ : OrdI | θ.1 < (ℵ₀ : Cardinal.{0}).ord} ⊆ K
  card_K_lt : #K < twoPowCLift
  card_S_lt : #S < twoPowCLift

private theorem lema_alpha_aleph0
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : OrdIGe → Ultrafilter ℕ}
    (g_seq : OrdIGe →
      BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord))
    (hg_rep : ∀ s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord),
      #{ξ : OrdIGe | g_seq ξ = s} =
        Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum))
    {A : OrdIGe → Set OrdI}
    (hA_disj : Pairwise (Disjoint on A))
    (hA_card : ∀ ξ, #(A ξ) < Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}))
    {Φ : (OrdI →₀ ℚ) →+ (OrdI → UnitAddCircle)}
    (hΦ_inj : Function.Injective Φ)
    (hΦ_plim : ∀ (ξ : OrdIGe) (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
      ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
        Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y))
    (hΦ_pres : ∀ B : Set OrdI,
      (∀ η ∈ B, η.1 < (ℵ₀ : Cardinal.{0}).ord) →
      ∃ θ : OrdI,
        {η : OrdI | η.1 < (ℵ₀ : Cardinal.{0}).ord ∧
          Φ (chi η) θ = ((Real.pi : ℝ) : UnitAddCircle)} = B ∧
        ∀ v ∈ suppSubmodule ({η : OrdI | η.1 < (ℵ₀ : Cardinal.{0}).ord} \ B),
          Φ v θ = 0) :
    ∃ (K S : OrdI → Set OrdI) (P : OrdI → Set (Ultrafilter ℕ))
      (lam_opt : OrdI → Option OrdIGe),
      Monotone K ∧
      Monotone S ∧
      K zeroI = {θ : OrdI | θ.1 < (ℵ₀ : Cardinal.{0}).ord} ∧
      (∀ ξ, Disjoint (K ξ) (S ξ)) ∧
      (∀ ξ q, q ∈ P ξ ↔
        (q.IsFree ∧ ∀ n : ℕ,
          (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) ∈ Φ.range) ∧
        ∃ m : ℕ →₀ ℤ, m ≠ 0 ∧
          (q : Filter ℕ).limUnder (fun k ↦ m.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) ∈
            (suppSubmodule (K ξ)).toAddSubgroup.map Φ) ∧
      (∀ ξ, ∀ q ∈ P ξ, ∃ n : ℕ,
        (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) ∉
          (suppSubmodule (S ξ)ᶜ).toAddSubgroup.map Φ) ∧
      (∀ ξ, match lam_opt ξ with
        | some ν =>
          (g_seq ν).totalSupport ⊆ K ξ ∧
          (∀ η < ξ, ∀ ν', lam_opt η = some ν' → g_seq ν ≠ g_seq ν') ∧
          (∃ δ, g_seq ν = g_seq δ ∧ ∀ γ, (g_seq γ).totalSupport ⊆ K ξ →
            (∀ η < ξ, ∀ ν', lam_opt η = some ν' → g_seq γ ≠ g_seq ν') → δ ≤ γ) ∧
          ∀ β : {β : Ordinal.{0} // β < (g_seq ν).γ.1},
            ∃ y ∈ (suppSubmodule (K (succI ξ))).toAddSubgroup.map Φ,
              Filter.Tendsto (fun n ↦ Φ ((g_seq ν).g n β)) (p ν : Filter ℕ) (𝓝 y)
        | none =>
          K (succI ξ) = K ξ ∧
          ∀ s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
              (Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord),
            s.totalSupport ⊆ K ξ → ∃ η < ξ, ∃ ν, lam_opt η = some ν ∧ g_seq ν = s) := by
  classical
  let μ : Cardinal.{0} := twoPowC
  let M : Cardinal.{1} := twoPowCLift
  let I : Type 1 := OrdI
  let I_ge : Type 1 := OrdIGe
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M := aleph0_le_lift_twoPowC
  have h0_lt_M : (ℵ₀ : Cardinal.{1}) < M := aleph0_lt_lift_twoPowC
  let K₀ : Set I := {θ : I | θ.1 < (ℵ₀ : Cardinal.{0}).ord}
  have hK₀_lt : #K₀ < M := mk_ordI_head_aleph0.symm ▸ h0_lt_M
  let P_cal_0 : Set (Ultrafilter ℕ) := {q : Ultrafilter ℕ | q.IsFree ∧
    ∀ n : ℕ, (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) ∈ Φ.range}
  let P_set : Set I → Set (Ultrafilter ℕ) := fun K ↦ {q : Ultrafilter ℕ | q ∈ P_cal_0 ∧
    ∃ m : ℕ →₀ ℤ, m ≠ 0 ∧
      (q : Filter ℕ).limUnder (fun k ↦ m.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) ∈
        (suppSubmodule K).toAddSubgroup.map Φ}
  have hP_set_mono : Monotone P_set := by
    intro K₁ K₂ hsub q ⟨hqcal, m, hm, d, hd, hdeq⟩
    exact ⟨hqcal, m, hm, d,
      mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans hsub), hdeq⟩
  have hcard_P_lt : ∀ K : Set I, #K < M → Cardinal.lift.{1} #(P_set K) < M := by
    intro K hK_lt
    have hex_w : ∀ q : P_set K, ∃ m : ℕ →₀ ℤ, m ≠ 0 ∧
        (q.1 : Filter ℕ).limUnder (fun k ↦ m.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) ∈
          (suppSubmodule K).toAddSubgroup.map Φ :=
      fun ⟨q, _, m, hm, hmem⟩ ↦ ⟨m, hm, hmem⟩
    choose mOf hmOf_ne hmOf_mem using hex_w
    let mapP : ULift.{1} (P_set K) →
        (ℕ →₀ ℤ) × ↥((suppSubmodule K).toAddSubgroup.map Φ) :=
      fun q ↦ (mOf q.down,
        ⟨(q.down.1 : Filter ℕ).limUnder
          (fun k ↦ (mOf q.down).sum (fun i c ↦ c • Φ (chi (pairOrd i k)))),
         hmOf_mem q.down⟩)
    have hmapP_inj : Function.Injective mapP := by
      intro q₁ q₂ heq
      by_contra hne
      have hq_ne : q₁.down.1 ≠ q₂.down.1 := fun h ↦
        hne (ULift.ext (Subtype.ext h))
      have hm_eq : mOf q₁.down = mOf q₂.down := (Prod.mk.inj heq).1
      have hy_eq :
          (q₁.down.1 : Filter ℕ).limUnder
            (fun k ↦ (mOf q₁.down).sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) =
          (q₂.down.1 : Filter ℕ).limUnder
            (fun k ↦ (mOf q₁.down).sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) := by
        have h2 := congrArg Subtype.val (Prod.mk.inj heq).2
        simpa only [mapP, ← hm_eq] using h2
      obtain ⟨S, hSq₁, hSq₂⟩ := exists_mem_compl_mem_of_ne hq_ne
      let m := mOf q₁.down
      have hm_ne : m ≠ 0 := hmOf_ne q₁.down
      obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
      have hmi₀_ne : m i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
      let B : Set I := {η : I | ∃ k ∈ S, η.1 = (Nat.pairEquiv (i₀, k) : Ordinal.{0})}
      have hB_lt : ∀ η ∈ B, η.1 < (ℵ₀ : Cardinal.{0}).ord := by
        rintro η ⟨k, _, hk⟩
        rw [hk, Cardinal.ord_aleph0]
        exact Ordinal.natCast_lt_omega0 _
      obtain ⟨θ, hθ_eq, hθ_zero⟩ := hΦ_pres B hB_lt
      let u : ℕ → (I → UnitAddCircle) := fun k ↦ m.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))
      have hu_in_S : ∀ k ∈ S, u k θ = m i₀ • ((Real.pi : ℝ) : UnitAddCircle) := by
        intro k hkS
        have hpair_B : pairOrd i₀ k ∈ B := ⟨k, hkS, rfl⟩
        have hpi : Φ (chi (pairOrd i₀ k)) θ = ((Real.pi : ℝ) : UnitAddCircle) := by
          rw [← hθ_eq] at hpair_B
          exact hpair_B.2
        have hzero_other : ∀ i ∈ m.support, i ≠ i₀ → Φ (chi (pairOrd i k)) θ = 0 := by
          intro i _ hne_i
          refine hθ_zero (chi (pairOrd i k))
            (chi_mem_suppSubmodule ⟨pairOrd_lt_aleph0_ord i k, ?_⟩)
          rintro ⟨k', _, hk'⟩
          exact pairOrd_ne_of_ne_left hne_i k k' (Subtype.ext hk')
        simp only [u, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single i₀]
        · rw [hpi]
        · intro i hi hne_i
          rw [hzero_other i hi hne_i, smul_zero]
        · intro hnot
          exact absurd hi₀ hnot
      have hu_not_S : ∀ k ∈ Sᶜ, u k θ = 0 := by
        intro k hkSc
        have hzero_all : ∀ i : ℕ, Φ (chi (pairOrd i k)) θ = 0 := by
          intro i
          refine hθ_zero (chi (pairOrd i k))
            (chi_mem_suppSubmodule ⟨pairOrd_lt_aleph0_ord i k, ?_⟩)
          rintro ⟨k', hk'S, hk'⟩
          have hpair : pairOrd i k = pairOrd i₀ k' := Subtype.ext hk'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pairOrd_injective hpair)
          exact hkSc hk'S
        simp only [u, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero_all i, smul_zero]
      have h1 : (q₁.down.1 : Filter ℕ).limUnder u θ = m i₀ • ((Real.pi : ℝ) : UnitAddCircle) :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q₁.down.1 u θ _
          (Filter.eventually_iff.mpr (Filter.mem_of_superset hSq₁ hu_in_S))
      have h2 : (q₂.down.1 : Filter ℕ).limUnder u θ = 0 :=
        pi_unitAddCircle_limUnder_apply_eq_of_eventuallyEq q₂.down.1 u θ 0
          (Filter.eventually_iff.mpr (Filter.mem_of_superset hSq₂ hu_not_S))
      have h12 : (q₁.down.1 : Filter ℕ).limUnder u θ = (q₂.down.1 : Filter ℕ).limUnder u θ :=
        congrFun hy_eq θ
      rw [h1, h2] at h12
      exact zsmul_pi_coe_unitAddCircle_ne_zero hmi₀_ne h12
    have hsub_card : #↥((suppSubmodule K).toAddSubgroup.map Φ) ≤ #(K →₀ ℚ) := by
      let g : ↥((suppSubmodule K).toAddSubgroup.map Φ) → (K →₀ ℚ) := fun y ↦
        (Classical.choose y.2).subtypeDomain (· ∈ K)
      have hg_inj : Function.Injective g := by
        intro y₁ y₂ h
        apply Subtype.ext
        have hd₁ := Classical.choose_spec y₁.2
        have hd₂ := Classical.choose_spec y₂.2
        have heq_d : Classical.choose y₁.2 = Classical.choose y₂.2 :=
          finsupp_subtypeDomain_eq_imp_eq hd₁.1 hd₂.1 h
        rw [← hd₁.2, ← hd₂.2, heq_d]
      exact Cardinal.mk_le_of_injective hg_inj
    have hK_finsupp_lt : #(K →₀ ℚ) < M := by
      rcases finite_or_infinite K with hfin | hinf
      · have : Countable (K → ℚ) := inferInstance
        have hle1 : #(K →₀ ℚ) ≤ #(K → ℚ) := Cardinal.mk_le_of_injective DFunLike.coe_injective
        have hle2 : #(K → ℚ) ≤ (ℵ₀ : Cardinal.{1}) := Cardinal.mk_le_aleph0
        exact (hle1.trans hle2).trans_lt h0_lt_M
      · rw [Cardinal.mk_finsupp_lift_of_infinite K ℚ]
        have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
        have hKs : Cardinal.lift.{0, 1} #K = #K := Cardinal.lift_id' #K
        rw [hrat, hKs]
        exact max_lt hK_lt h0_lt_M
    have hZ_le : Cardinal.lift.{1} #(ℕ →₀ ℤ) ≤ (ℵ₀ : Cardinal.{1}) := by
      rw [Cardinal.mk_finsupp_of_infinite ℕ ℤ, Cardinal.mk_nat, Cardinal.mk_int, max_self,
        Cardinal.lift_aleph0]
    have hprod_lt : #((ℕ →₀ ℤ) × ↥((suppSubmodule K).toAddSubgroup.map Φ)) < M := by
      rw [Cardinal.mk_prod, Cardinal.lift_id' #↥((suppSubmodule K).toAddSubgroup.map Φ)]
      exact Cardinal.mul_lt_of_lt hM_inf (hZ_le.trans_lt h0_lt_M)
        (hsub_card.trans_lt hK_finsupp_lt)
    calc Cardinal.lift.{1} #(P_set K)
        = #(ULift.{1} (P_set K)) := (Cardinal.mk_uLift _).symm
      _ ≤ #((ℕ →₀ ℤ) × ↥((suppSubmodule K).toAddSubgroup.map Φ)) :=
        Cardinal.mk_le_of_injective hmapP_inj
      _ < M := hprod_lt
  let KSInv (ξ : I) (prev : ∀ η : I, η < ξ → LemaAlpha0Stage)
      (K_here S_here : Set I) : Prop :=
    (ξ = zeroI → K_here = K₀ ∧ S_here = ∅) ∧
    (∀ (η : I) (hη : η < ξ), ξ = succI η →
      (∀ ν : I_ge, (prev η hη).lam_opt = some ν →
        K_here = (prev η hη).K ∪ A ν ∧
        #S_here ≤ #(prev η hη).S + Cardinal.lift.{1} #(P_set K_here) ∧
        (∀ θ ∈ S_here \ (prev η hη).S, θ ∉ K_here) ∧
        (prev η hη).S ⊆ S_here ∧
        (∀ q ∈ P_set K_here \ P_set (prev η hη).K,
          ∃ (n : ℕ) (d : I →₀ ℚ),
            (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) = Φ d ∧
            ∃ θ ∈ d.support, θ ∈ S_here ∧ θ ∉ K_here)) ∧
      ((prev η hη).lam_opt = none → K_here = (prev η hη).K ∧ S_here = (prev η hη).S)) ∧
    (Order.IsSuccLimit ξ.1 →
      K_here = (⋃ η : {η : I // η < ξ}, (prev η.1 η.2).K) ∧
      S_here = (⋃ η : {η : I // η < ξ}, (prev η.1 η.2).S))
  let KSOut (ξ : I) (prev : ∀ η : I, η < ξ → LemaAlpha0Stage) :
      { p : Set I × Set I // K₀ ⊆ p.1 ∧ #p.1 < M ∧ #p.2 < M ∧ KSInv ξ prev p.1 p.2 } :=
    if h0 : ξ = zeroI then
      ⟨(K₀, ∅),
        Subset.rfl,
        hK₀_lt,
        (Cardinal.mk_eq_zero ↥(∅ : Set I)).symm ▸ Cardinal.aleph0_pos.trans_le hM_inf,
        fun _ ↦ ⟨rfl, rfl⟩,
        fun η _ hEq ↦ absurd (hEq.symm.trans h0) (succI_ne_zero η),
        fun hlim ↦ absurd ((show zeroI.1 = (⊥ : Ordinal.{0}) from rfl) ▸ (h0 ▸ hlim))
          Order.not_isSuccLimit_bot⟩
    else if hs : ∃ η : I, succI η = ξ then by
      let η : I := hs.choose
      let hη_eq : succI η = ξ := hs.choose_spec
      let hη_lt : η < ξ := hη_eq ▸ lt_succI η
      let st_prev : LemaAlpha0Stage := prev η hη_lt
      by_cases hlam : st_prev.lam_opt.isSome
      · let ν : I_ge := st_prev.lam_opt.get hlam
        let hν_eq : st_prev.lam_opt = some ν := Option.eq_some_of_isSome hlam
        let K_here : Set I := st_prev.K ∪ A ν
        have hK_head : K₀ ⊆ K_here := st_prev.head_sub.trans Set.subset_union_left
        have hA_lt_M : #(A ν) < M := by
          have h := hA_card ν
          rw [Cardinal.lift_aleph0] at h
          exact h.trans h0_lt_M
        have hK_lt : #K_here < M :=
          (Cardinal.mk_union_le _ _).trans_lt
            (Cardinal.add_lt_of_lt hM_inf st_prev.card_K_lt hA_lt_M)
        have hA_fin : (A ν).Finite := by
          have h := hA_card ν
          rw [Cardinal.lift_aleph0, Cardinal.lt_aleph0_iff_set_finite] at h
          exact h
        have hex_witness : ∀ q : ↥(P_set K_here \ P_set st_prev.K),
            ∃ (n : ℕ) (d : I →₀ ℚ),
              (q.1 : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) = Φ d ∧
              ∃ θ ∈ d.support, θ ∉ K_here := by
          rintro ⟨q, hq_in, hq_not⟩
          have hnot_all : ¬ ∀ n : ℕ,
              (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) ∈
                (suppSubmodule K_here).toAddSubgroup.map Φ := by
            intro hall
            choose d_n hd_n_mem hd_n_eq using hall
            let u : ℕ → (I →₀ ℚ) := fun n ↦ (d_n n).filter (· ∈ st_prev.K)
            let t : ℕ → (I →₀ ℚ) := fun n ↦ (d_n n).filter (· ∉ st_prev.K)
            have hu_mem : ∀ n : ℕ, u n ∈ suppSubmodule st_prev.K := by
              intro n θ hθ
              rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hθ
              exact hθ.2
            have ht_mem : ∀ n : ℕ, t n ∈ suppSubmodule (A ν \ st_prev.K) := by
              intro n θ hθ
              rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hθ
              rcases mem_suppSubmodule_iff.mp (hd_n_mem n) hθ.1 with hK | hA
              · exact absurd hK hθ.2
              · exact ⟨hA, hθ.2⟩
            obtain ⟨m, hm_ne, hm_t⟩ :=
              exists_nonzero_int_comb_of_supp_finite (hA_fin.subset Set.sdiff_subset) t ht_mem
            have hd_decomp : ∀ n : ℕ, d_n n = u n + t n := fun n ↦
              (Finsupp.filter_add_filter_not (d_n n) (· ∈ st_prev.K)).symm
            have hm_d_eq : m.sum (fun i c ↦ c • d_n i) = m.sum (fun i c ↦ c • u i) := by
              have hsum_add : m.sum (fun i c ↦ c • d_n i) =
                  m.sum (fun i c ↦ c • u i) + m.sum (fun i c ↦ c • t i) := by
                simp only [Finsupp.sum, hd_decomp, smul_add, Finset.sum_add_distrib]
              rw [hsum_add, hm_t, add_zero]
            have hm_u_mem : m.sum (fun i c ↦ c • u i) ∈ suppSubmodule st_prev.K := by
              simp only [Finsupp.sum]
              refine (suppSubmodule st_prev.K).sum_mem fun i _ ↦ ?_
              rw [← Int.cast_smul_eq_zsmul ℚ]
              exact (suppSubmodule st_prev.K).smul_mem _ (hu_mem i)
            have hm_lim_eq :
                (q : Filter ℕ).limUnder (fun k ↦ m.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) =
                  Φ (m.sum (fun i c ↦ c • d_n i)) := by
              rw [pi_unitAddCircle_limUnder_finsupp_sum]
              simp only [Finsupp.sum, map_sum, map_zsmul]
              exact Finset.sum_congr rfl fun i _ ↦ congrArg (m i • ·) (hd_n_eq i).symm
            exact hq_not ⟨hq_in.1, m, hm_ne, m.sum (fun i c ↦ c • u i), hm_u_mem,
              by rw [← hm_d_eq, hm_lim_eq]⟩
          push Not at hnot_all
          rcases hnot_all with ⟨n, hnot_mem⟩
          obtain ⟨d, hd_eq⟩ := hq_in.1.2 n
          have hd_not : ¬ ((d.support : Set I) ⊆ K_here) := fun hsub ↦
            hnot_mem ⟨d, mem_suppSubmodule_iff.mpr hsub, hd_eq⟩
          rw [Set.not_subset] at hd_not
          rcases hd_not with ⟨θ, hθ_supp, hθ_not⟩
          exact ⟨n, d, hd_eq.symm, θ, hθ_supp, hθ_not⟩
        choose n_q d_q hd_q θ_q hθ_supp hθ_not using hex_witness
        let S_here : Set I := st_prev.S ∪ Set.range θ_q
        have hP_lt : Cardinal.lift.{1} #(P_set K_here) < M := hcard_P_lt K_here hK_lt
        have hrange_le : #(Set.range θ_q) ≤ Cardinal.lift.{1} #(P_set K_here) := by
          have h1 : #(Set.range θ_q) ≤
              Cardinal.lift.{1} #(↥(P_set K_here \ P_set st_prev.K)) := by
            simpa using @Cardinal.mk_range_le_lift _ _ θ_q
          exact h1.trans (Cardinal.lift_le.mpr (Cardinal.mk_le_mk_of_subset Set.sdiff_subset))
        have hS_le_union : #S_here ≤ #st_prev.S + Cardinal.lift.{1} #(P_set K_here) :=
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
        · exact ⟨n_q ⟨q, hq⟩, d_q ⟨q, hq⟩, hd_q ⟨q, hq⟩, θ_q ⟨q, hq⟩, hθ_supp ⟨q, hq⟩,
            Or.inr ⟨⟨q, hq⟩, rfl⟩, hθ_not ⟨q, hq⟩⟩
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
      have hK_head : K₀ ⊆ K_here :=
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
  let stageOut (ξ : I) (prev : ∀ η : I, η < ξ → LemaAlpha0Stage) :
      { st : LemaAlpha0Stage //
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
          ∀ s : BoundedTupleSeq μ (Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord),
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
  let step : ∀ ξ : I, (∀ η : I, η < ξ → LemaAlpha0Stage) → LemaAlpha0Stage :=
    fun ξ prev ↦ (stageOut ξ prev).1
  let res : I → LemaAlpha0Stage := wf_ordI_lt.fix step
  have hres_eq : ∀ ξ : I, res ξ = (stageOut ξ (fun η _ ↦ res η)).1 :=
    fun ξ ↦ wf_ordI_lt.fix_eq step ξ
  let K : I → Set I := fun ξ ↦ (res ξ).K
  let S : I → Set I := fun ξ ↦ (res ξ).S
  let P : I → Set (Ultrafilter ℕ) := fun ξ ↦ P_set (K ξ)
  let lam_opt : I → Option I_ge := fun ξ ↦ (res ξ).lam_opt
  have hres_K (ξ : I) : K ξ = (stageOut ξ (fun η _ ↦ res η)).1.K :=
    congrArg LemaAlpha0Stage.K (hres_eq ξ)
  have hres_S (ξ : I) : S ξ = (stageOut ξ (fun η _ ↦ res η)).1.S :=
    congrArg LemaAlpha0Stage.S (hres_eq ξ)
  have hres_lam (ξ : I) : lam_opt ξ = (stageOut ξ (fun η _ ↦ res η)).1.lam_opt :=
    congrArg LemaAlpha0Stage.lam_opt (hres_eq ξ)
  have hKS_inv : ∀ ξ : I, KSInv ξ (fun η _ ↦ res η) (K ξ) (S ξ) := fun ξ ↦ by
    have h := (stageOut ξ (fun η _ ↦ res η)).2.1
    rwa [← hres_K ξ, ← hres_S ξ] at h
  have hstage_zero : K zeroI = K₀ ∧ S zeroI = ∅ := (hKS_inv zeroI).1 rfl
  have hstage_succ_some : ∀ (η : I) (ν : I_ge), lam_opt η = some ν →
      K (succI η) = K η ∪ A ν ∧
      #(S (succI η)) ≤ #(S η) + Cardinal.lift.{1} #(P (succI η)) ∧
      (∀ θ ∈ S (succI η) \ S η, θ ∉ K (succI η)) ∧
      S η ⊆ S (succI η) ∧
      (∀ q ∈ P (succI η) \ P η,
        ∃ (n : ℕ) (d : I →₀ ℚ),
          (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) = Φ d ∧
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
      ∀ s : BoundedTupleSeq μ (Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord),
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
  have hP_mono : Monotone P := fun _ _ h ↦ hP_set_mono (hK_mono h)
  have hP_zero : P zeroI = ∅ := by
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hq_free, _⟩, m, hm_ne, t, ht, hteq⟩
    rw [hstage_zero.1] at ht
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
    have hmi₀_ne : m i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    let B : Set I := {η : I | (∃ k : ℕ, η.1 = (Nat.pairEquiv (i₀, k) : Ordinal.{0})) ∧
      η ∉ t.support}
    have hB_lt : ∀ η ∈ B, η.1 < (ℵ₀ : Cardinal.{0}).ord := by
      rintro η ⟨⟨k, hk⟩, _⟩
      rw [hk, Cardinal.ord_aleph0]
      exact Ordinal.natCast_lt_omega0 _
    obtain ⟨θ, hθ_eq, hθ_zero⟩ := hΦ_pres B hB_lt
    have ht_zero : Φ t θ = 0 := by
      refine hθ_zero t (mem_suppSubmodule_iff.mpr fun η hη ↦ ?_)
      exact ⟨mem_suppSubmodule_iff.mp ht hη, fun hB ↦ hB.2 (Finset.mem_coe.mp hη)⟩
    have hB_ev : ∀ᶠ k : ℕ in Filter.atTop,
        Φ (chi (pairOrd i₀ k)) θ = ((Real.pi : ℝ) : UnitAddCircle) := by
      have hfin : {k : ℕ | pairOrd i₀ k ∈ t.support}.Finite :=
        t.support.finite_toSet.preimage (pairOrd_right_injective i₀).injOn
      obtain ⟨N, hN⟩ := hfin.bddAbove
      refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk ↦ ?_⟩
      have hnot : pairOrd i₀ k ∉ t.support := fun hmem ↦
        (Nat.lt_succ_of_le (hN hmem)).not_ge hk
      have hmemB : pairOrd i₀ k ∈ B := ⟨⟨k, rfl⟩, hnot⟩
      rw [← hθ_eq] at hmemB
      exact hmemB.2
    let z : ℕ → (I → UnitAddCircle) := fun k ↦ m.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))
    have hz_ev : ∀ᶠ k in Filter.atTop, z k θ = m i₀ • ((Real.pi : ℝ) : UnitAddCircle) := by
      refine hB_ev.mono fun k hk ↦ ?_
      have hzero_other : ∀ i ∈ m.support, i ≠ i₀ → Φ (chi (pairOrd i k)) θ = 0 := by
        intro i _ hne_i
        refine hθ_zero (chi (pairOrd i k))
          (chi_mem_suppSubmodule ⟨pairOrd_lt_aleph0_ord i k, ?_⟩)
        rintro ⟨⟨k', hk'⟩, _⟩
        exact pairOrd_ne_of_ne_left hne_i k k' (Subtype.ext hk')
      simp only [z, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [hk]
      · intro i hi hne_i
        rw [hzero_other i hi hne_i, smul_zero]
      · intro hnot
        exact absurd hi₀ hnot
    have hz_tend : Filter.Tendsto z (q : Filter ℕ) (𝓝 (Φ t)) := by
      rw [hteq]
      exact pi_unitAddCircle_tendsto_limUnder q z
    exact not_tendsto_isFree_of_eventually_coord_ne
      ⟨θ, m i₀ • ((Real.pi : ℝ) : UnitAddCircle),
        by rw [ht_zero]; exact zsmul_pi_coe_unitAddCircle_ne_zero hmi₀_ne, hz_ev⟩
      hq_free hz_tend
  have hP_lim : ∀ ξ : I, Order.IsSuccLimit ξ.1 → P ξ = ⋃ η : {η : I // η < ξ}, P η.1 := by
    intro ξ hlim
    refine le_antisymm ?_ (Set.iUnion_subset fun η ↦ hP_mono η.2.le)
    rintro q ⟨hqcal, m, hm, d, hd, hdeq⟩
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
      refine Set.mem_iUnion.mpr ⟨⟨η₀, hη₀_lt⟩, hqcal, m, hm,
        d, mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_, hdeq⟩
      have hle : ηOf ⟨θ, hθ⟩ ≤ η₀ := Finset.le_sup' ηOf (Finset.mem_attach _ ⟨θ, hθ⟩)
      exact hK_mono hle (hη_mem ⟨θ, hθ⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hd0 : d = 0 := Finsupp.support_eq_empty.mp hne
      have hzero_lt : zeroI < ξ := pos_iff_ne_zero.mpr hlim.ne_bot
      exact Set.mem_iUnion.mpr ⟨⟨zeroI, hzero_lt⟩, hqcal, m, hm,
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
  have hP_ii : ∀ ξ : I, ∀ q ∈ P ξ, ∃ n : ℕ,
      (q : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) ∉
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
          · obtain ⟨n, hnot⟩ := ih η (lt_succI η) q hq_prev
            refine ⟨n, fun hmem ↦ hnot ?_⟩
            rcases hmem with ⟨d, hd, hdeq⟩
            refine ⟨d, mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_, hdeq⟩
            exact fun hSη ↦ mem_suppSubmodule_iff.mp hd hθ (hS_mono (lt_succI η).le hSη)
          · cases h : lam_opt η with
            | none =>
              exfalso
              have hP_eq : P (succI η) = P η := by
                change P_set (K (succI η)) = P_set (K η)
                rw [(hstage_succ_none η h).1]
              exact hq_prev (hP_eq ▸ hq)
            | some ν =>
              obtain ⟨n, d, hd_eq, θ, hθ_supp, hθ_S, _⟩ :=
                (hstage_succ_some η ν h).2.2.2.2 q ⟨hq, hq_prev⟩
              refine ⟨n, ?_⟩
              rintro ⟨d', hd', hd'_eq⟩
              rw [hd_eq] at hd'_eq
              have heq_d : d' = d := hΦ_inj hd'_eq
              subst heq_d
              exact mem_suppSubmodule_iff.mp hd' hθ_supp hθ_S
        · have hlim := isSuccLimit_of_ne_zero_not_succI h0 hs
          rw [hP_lim ξ hlim] at hq
          obtain ⟨η, hqη⟩ := Set.mem_iUnion.mp hq
          obtain ⟨n, hnot⟩ := ih η.1 η.2 q hqη
          refine ⟨n, fun hmem ↦ hnot ?_⟩
          rcases hmem with ⟨d, hd, hdeq⟩
          refine ⟨d, mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_, hdeq⟩
          exact fun hSη ↦ mem_suppSubmodule_iff.mp hd hθ (hS_mono η.2.le hSη)
  refine ⟨K, S, P, lam_opt, hK_mono, hS_mono, hstage_zero.1, hdisj, fun _ _ ↦ Iff.rfl, hP_ii, ?_⟩
  intro ξ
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
    exact ⟨(hstage_succ_none ξ h).1, hstage_lam_none ξ h⟩

end LemaAlpha0Section

section MainTheorems

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and the existence of a family of
$2^{\mathfrak{c}}$ pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$,
for $\alpha = \aleph_0$ there exists a torsion-free Hausdorff topological Abelian group $G$
(`G : Type`) such that every finite power $G^\gamma$ ($\#\gamma < \aleph_0$) is countably compact,
while every countably infinite power $G^\kappa$ ($\#\kappa = \aleph_0$) fails to be countably
compact. -/
theorem comfort_aleph0
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {ι : Type} (hι : #ι = (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : ι → Ultrafilter ℕ} (hp_sel : ∀ i, (p i).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G)
      (_ : IsTopologicalAddGroup G) (_ : T2Space G),
      IsAddTorsionFree G ∧
      (∀ (γ : Type), #γ < ℵ₀ → CountablyCompactSpace (γ → G)) ∧
      (∀ (κ : Type), #κ = ℵ₀ → ¬ CountablyCompactSpace (κ → G)) := by
  classical
  have hreg : twoPowC.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hι_mk : #(ULift.{1} ι) = twoPowCLift := by
    rw [Cardinal.mk_uLift, hι]
  obtain ⟨e_p⟩ := Cardinal.eq.mp (mk_ordIGe_eq.trans hι_mk.symm)
  let p' : OrdIGe → Ultrafilter ℕ := fun ξ ↦ p (e_p ξ).down
  have hp'_sel : ∀ ξ, (p' ξ).IsSelective := fun ξ ↦ hp_sel (e_p ξ).down
  have hp'_inc : Ultrafilter.PairwiseRKIncomparable p' := fun ξ₁ ξ₂ hne ↦
    hp_inc (fun h ↦ hne (e_p.injective (ULift.down_injective h)))
  have hα_ord_lt : (ℵ₀ : Cardinal.{0}).ord < twoPowC.ord :=
    Cardinal.ord_lt_ord.mpr aleph0_lt_two_pow_continuum
  have hΓ : ∀ γ ∈ Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord,
      #{β : Ordinal.{0} // β < γ} < twoPowCLift :=
    fun _ hγ ↦ mk_Iio_lt_lift_of_lt_ord ((Set.mem_Ico.mp hγ).2.trans hα_ord_lt)
  have hne : ∃ γ ∈ Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord, 0 < γ :=
    ⟨1, ⟨le_rfl, Cardinal.ord_aleph0.symm ▸ Ordinal.one_lt_omega0⟩, zero_lt_one⟩
  obtain ⟨g_seq, hg_supp, hg_rep, _⟩ :=
    exists_two_pow_c_repeated_enumeration hcard hΓ hne
  obtain ⟨A, Φ, hA_disj, _, hA_card, hΦ_inj, hΦ_plim, hΦ_pres, _, _⟩ :=
    prop_alpha hcard (le_rfl : (ℵ₀ : Cardinal.{0}) ≤ ℵ₀) aleph0_lt_two_pow_continuum
      hp'_sel hp'_inc g_seq hg_supp
  obtain ⟨K, S, P, lam_opt, hK_mono, hS_mono, hK_zero, hKS_disj, hP_iff, hP_ii, hlam_spec⟩ :=
    lema_alpha_aleph0 hcard g_seq hg_rep hA_disj hA_card hΦ_inj hΦ_plim hΦ_pres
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
    have hγ₀_mem : γ₀ ∈ Set.Ico (1 : Ordinal.{0}) (ℵ₀ : Cardinal.{0}).ord :=
      ⟨le_max_left _ _,
        max_lt (Cardinal.ord_aleph0.symm ▸ Ordinal.one_lt_omega0) (Cardinal.ord_lt_ord.mpr hγ)⟩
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
              Order.succ_eq_add_one θ₀.1.1 ▸
                Order.lt_succ_of_le (show δ.1.1.1 ≤ θ₀.1.1 from δ.2)⟩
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
    obtain ⟨e_κ⟩ := Cardinal.eq.mp (hκ.trans Cardinal.mk_nat.symm)
    have hpair_mem : ∀ n k : ℕ, Φ (chi (pairOrd n k)) ∈ G₁_sub := fun n k ↦ by
      refine ⟨chi (pairOrd n k), chi_mem_suppSubmodule (Set.mem_iUnion.mpr ⟨zeroI, ?_⟩), rfl⟩
      rw [hK_zero]
      exact pairOrd_lt_aleph0_ord n k
    let z₁ : ℕ → (κ → G₁) := fun k x ↦ ⟨Φ (chi (pairOrd (e_κ x) k)), hpair_mem (e_κ x) k⟩
    obtain ⟨q₀, hq₀_free, x₀, hx₀⟩ :=
      countablyCompactSpace_iff_forall_exists_isFree_tendsto.mp hcc_G₁ z₁
    have hq₀_lim_eq : ∀ n : ℕ,
        (q₀ : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) = (x₀ (e_κ.symm n)).1 := by
      intro n
      let x : κ := e_κ.symm n
      have hcoord : Filter.Tendsto (fun k ↦ z₁ k x) (q₀ : Filter ℕ) (𝓝 (x₀ x)) :=
        (tendsto_pi_nhds.mp hx₀) x
      have hfun : (fun k ↦ Φ (chi (pairOrd n k))) = fun k ↦ (z₁ k x).1 := funext fun k ↦ by
        dsimp only [z₁, x]
        rw [e_κ.apply_symm_apply]
      rw [hfun]
      exact ((IsEmbedding.subtypeVal.continuous.tendsto (x₀ x)).comp hcoord).limUnder_eq
    have hq₀_cal : q₀.IsFree ∧ ∀ n : ℕ,
        (q₀ : Filter ℕ).limUnder (fun k ↦ Φ (chi (pairOrd n k))) ∈ Φ.range := by
      refine ⟨hq₀_free, fun n ↦ ?_⟩
      rw [hq₀_lim_eq n]
      rcases (x₀ (e_κ.symm n)).2 with ⟨d, -, hd_eq⟩
      exact ⟨d, hd_eq⟩
    obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := (x₀ (e_κ.symm 0)).2
    have hsupp_fin : (d₀.support : Set OrdI) ⊆ K_all := fun θ hθ ↦
      mem_suppSubmodule_iff.mp hd₀_mem hθ
    have hsupp_card : #(d₀.support : Set OrdI) < twoPowCLift :=
      (Cardinal.finset_card_lt_aleph0 _).trans_le aleph0_le_lift_twoPowC
    obtain ⟨ξ, hξ_sub⟩ :=
      exists_mem_chain_of_subset_iUnion_of_card_lt hreg hK_mono hsupp_fin hsupp_card
    have hd₀_ξ : d₀ ∈ suppSubmodule (K ξ) := mem_suppSubmodule_iff.mpr fun θ hθ ↦ hξ_sub hθ
    let m₀ : ℕ →₀ ℤ := Finsupp.single 0 (1 : ℤ)
    have hm₀_ne : m₀ ≠ 0 := by
      intro h0
      have h1 : m₀ 0 = 0 := DFunLike.congr_fun h0 0
      simp [m₀] at h1
    have hq₀_P : q₀ ∈ P ξ := by
      rw [hP_iff ξ q₀]
      refine ⟨hq₀_cal, m₀, hm₀_ne, d₀, hd₀_ξ, ?_⟩
      have hfun : (fun k ↦ m₀.sum (fun i c ↦ c • Φ (chi (pairOrd i k)))) =
          fun k ↦ Φ (chi (pairOrd 0 k)) := by
        funext k
        simp [m₀]
      rw [hfun, hq₀_lim_eq 0, hd₀_eq]
    obtain ⟨n, hnot⟩ := hP_ii ξ q₀ hq₀_P
    apply hnot
    rw [hq₀_lim_eq n]
    rcases (x₀ (e_κ.symm n)).2 with ⟨d, hd, hdeq⟩
    exact ⟨d, mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans (hK_all_compl ξ)),
      hdeq⟩

/-- Theorem 4.7 of `arXiv:2210.08688v1` for all infinite cardinals $\aleph_0 \le \alpha <
2^{\mathfrak{c}}$: assuming $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and a family of
$2^{\mathfrak{c}}$ pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$,
there exists a torsion-free Hausdorff topological Abelian group $G$ (`G : Type`) such that
$G^\gamma$ is countably compact for every $\gamma : \mathrm{Type}$ with $\#\gamma < \alpha$, while
$G^\kappa$ fails to be countably compact for every $\kappa : \mathrm{Type}$ with $\#\kappa =
\alpha$. -/
theorem comfort_lt_two_pow_continuum
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {ι : Type} (hι : #ι = (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : ι → Ultrafilter ℕ} (hp_sel : ∀ i, (p i).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (α : Cardinal.{0}) (hα_ge : ℵ₀ ≤ α)
    (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G)
      (_ : IsTopologicalAddGroup G) (_ : T2Space G),
      IsAddTorsionFree G ∧
      (∀ (γ : Type), #γ < α → CountablyCompactSpace (γ → G)) ∧
      (∀ (κ : Type), #κ = α → ¬ CountablyCompactSpace (κ → G)) := by
  rcases hα_ge.eq_or_lt with rfl | hα_gt
  · exact comfort_aleph0 hcard hι hp_sel hp_inc
  · exact comfort_uncountable_lt hcard hι hp_sel hp_inc α hα_gt hα_lt

end MainTheorems

end Papers.arxiv_2210_08688
