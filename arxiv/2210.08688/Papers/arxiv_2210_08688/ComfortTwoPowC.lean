module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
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
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2210_08688.Defs
import Papers.arxiv_2210_08688.TransfiniteHomomorphism
import Papers.arxiv_2210_08688.UltrapowerPLim

/-!
# Comfort's Question at $2^{\mathfrak{c}}$

This module formalizes Section 4.1 of
`arXiv:2210.08688v2`: under the existence of $2^{\mathfrak{c}}$ pairwise Rudin–Keisler
incomparable selective ultrafilters and the cardinal arithmetic assumption
$2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, there exists a torsion-free Abelian topological
group $G$ such that $G^\gamma$ is countably compact for every cardinal $\gamma < 2^{\mathfrak{c}}$
while $G^{2^{\mathfrak{c}}}$ is not countably compact.

## Main declarations

- `Papers.arxiv_2210_08688.prop_2c`: transfinite construction of the disjoint coordinate blocks
  $A_\xi$ above $\delta_\xi + \omega$ and the embedding
  $\Phi : \mathbb{Q}^{(2^{\mathfrak{c}})} \to+ \mathbb{T}^{2^{\mathfrak{c}}}$ realizing
  $p_\xi$-limits of bounded-support tuple sequences while separating
  $(\Phi(\chi_{\delta_\xi + n}))_{n \in \mathbb{N}}$ from
  $\Phi(\mathbb{Q}^{(\delta_\xi + \omega)})$.
- `Papers.arxiv_2210_08688.lema_2c`: transfinite selection of the support chain $J_\xi$,
  forbidden-coordinate chain $S_\xi$, and diagonalized sequence stages $\mu_\xi, \delta_\xi$
  against an enumeration $(q_\xi)_{\xi < 2^{\mathfrak{c}}}$ of free ultrafilters on $\mathbb{N}$.
- `Papers.arxiv_2210_08688.caso_2c`: construction of the `Type`-level torsion-free Hausdorff
  topological Abelian group $G$ whose powers $G^\gamma$ are countably compact for all
  $\gamma < 2^{\mathfrak{c}}$ and non-countably compact at power $2^{\mathfrak{c}}$.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 4.1:
  - Proposition 4.2 -> `Papers.arxiv_2210_08688.prop_2c`
  - Lemma 4.3 -> `Papers.arxiv_2210_08688.lema_2c`
  - Theorem 4.4 -> `Papers.arxiv_2210_08688.caso_2c`

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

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

private lemma mk_ordIGe_lt_prev (ξ : OrdIGe) : #{η : OrdIGe // η < ξ} < twoPowCLift := by
  let ι : {η : OrdIGe // η < ξ} → {θ : Ordinal.{0} // θ < ξ.1.1} := fun η ↦ ⟨η.1.1.1, η.2⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
  exact (Cardinal.mk_le_of_injective hι_inj).trans_lt (mk_Iio_lt_lift_of_lt_ord ξ.1.2)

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

section Prop2cSection

private structure Prop2cStage : Type 1 where
  δ : OrdI
  A : Set OrdI
  card_A_lt : #A < twoPowCLift

private lemma exists_add_natCast_gt_of_lt_add_omega0 {α θ : Ordinal.{0}}
    (h : θ < α + Ordinal.omega0) : ∃ k : ℕ, θ < α + (k : Ordinal.{0}) := by
  rcases lt_or_ge θ α with hlt | hle
  · exact ⟨1, hlt.trans_le le_self_add⟩
  · have hsub : α + (θ - α) = θ := Ordinal.add_sub_cancel_of_le hle
    have hlt_w : θ - α < Ordinal.omega0 := by
      rwa [← add_lt_add_iff_left α, hsub]
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt_w
    refine ⟨k + 1, ?_⟩
    rw [← hsub, hk]
    exact add_lt_add_right (by exact_mod_cast Nat.lt_succ_self k) α

private lemma finset_exists_add_natCast_gt {ι : Type*} (s : Finset ι) (val : ι → Ordinal.{0})
    (α : Ordinal.{0}) (hs : ∀ x ∈ s, val x < α + Ordinal.omega0) :
    ∃ n₀ : ℕ, ∀ x ∈ s, val x < α + (n₀ : Ordinal.{0}) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x hx ↦ absurd hx (Finset.notMem_empty x)⟩
  | @insert a s ha ih =>
    obtain ⟨n₁, hn₁⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨n₂, hn₂⟩ := exists_add_natCast_gt_of_lt_add_omega0 (hs a (Finset.mem_insert_self a s))
    refine ⟨max n₁ n₂, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hn₂.trans_le (add_le_add_right (Nat.cast_le.mpr (le_max_right _ _)) α)
    · exact (hn₁ x hxs).trans_le (add_le_add_right (Nat.cast_le.mpr (le_max_left _ _)) α)

private lemma chi_injective {κ : Type*} : Function.Injective (chi (κ := κ)) := by
  classical
  intro a b h
  have heval := DFunLike.congr_fun h a
  rw [chi_apply_self, chi_apply] at heval
  by_contra hne
  have hba : b ≠ a := fun hEq ↦ hne hEq.symm
  rw [ite_eq_right hba] at heval
  exact one_ne_zero heval

private lemma chi_ne_zero {κ : Type*} (a : κ) : chi a ≠ 0 := by
  intro h
  have heval := DFunLike.congr_fun h a
  rw [chi_apply_self, Finsupp.coe_zero, Pi.zero_apply] at heval
  exact one_ne_zero heval

/-- Given $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$, a family $(p_\xi)_{\omega \le \xi <
2^{\mathfrak{c}}}$ of pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$,
and a family of bounded-support tuple sequences $g_\xi$ supported strictly below $\xi$, there exist
a strictly increasing ordinal family $(\delta_\xi)_{\omega \le \xi < 2^{\mathfrak{c}}}$, pairwise
disjoint coordinate blocks $A_\xi$ of size $< 2^{\mathfrak{c}}$ with
$\sup_{\eta < \xi} A_\eta < \delta_\xi < \delta_\xi + \omega < \min A_\xi$, and an injective
homomorphism $\Phi : \mathbb{Q}^{(2^{\mathfrak{c}})} \to+ \mathbb{T}^{2^{\mathfrak{c}}}$
realizing $p_\xi$-limits of $g_\xi(\cdot, \beta)$ inside $\Phi(\mathbb{Q}^{(I_\xi \cup A_\xi)})$
while separating the sequence $(\Phi(\chi_{\delta_\xi + n}))_{n \in \mathbb{N}}$ from all cluster
points in $\Phi(\mathbb{Q}^{(\delta_\xi + \omega)})$. -/
theorem prop_2c
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (hp_sel : ∀ ξ, (p ξ).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p)
    (g_seq : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico Ordinal.omega0 ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord))
    (hg_supp : ∀ (ξ : {ξ : {θ : Ordinal.{0} //
        θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // Ordinal.omega0 ≤ ξ.1})
      (n : ℕ) (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1})
      (θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
      θ ∈ ((g_seq ξ).g n β).support → θ < ξ.1) :
    ∃ (δ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
        {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
      (A : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
        Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
      (Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
        ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
          UnitAddCircle)),
      StrictMono δ ∧
      (∀ ξ, Ordinal.omega0 ≤ (δ ξ).1) ∧
      (∀ ξ, ξ.1 ≤ (δ ξ).1) ∧
      (∀ η ξ, η < ξ →
        ∃ b : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord},
          b < δ ξ ∧ ∀ a ∈ A η, a ≤ b) ∧
      (∀ ξ, ∀ a ∈ A ξ, (δ ξ).1 + Ordinal.omega0 < a.1) ∧
      (∀ ξ, #(A ξ) < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      Function.Injective Φ ∧
      (∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1})
        (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
        ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
          Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y)) ∧
      (∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1}),
        ∀ t ∈ (suppSubmodule {θ : {θ : Ordinal.{0} //
            θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
            θ.1 < (δ ξ).1 + Ordinal.omega0}).toAddSubgroup.map Φ,
        ¬ MapClusterPt t Filter.atTop
          (fun n : ℕ ↦ Φ (chi ⟨(δ ξ).1 + n,
            add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ ξ).2 n⟩))) := by
  classical
  let μ : Cardinal.{0} := twoPowC
  let M : Cardinal.{1} := twoPowCLift
  let I : Type 1 := OrdI
  let I_ge : Type 1 := OrdIGe
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have h0 : ℵ₀ < μ := aleph0_lt_two_pow_continuum
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M := aleph0_le_lift_twoPowC
  have hbasis_ex : ∀ ξ : I_ge, ∃ B : Set {β : Ordinal.{0} // β < (g_seq ξ).γ.1},
      LinearIndependent ℚ
        (Sum.elim
          (fun b : B ↦ ((fun n ↦ (g_seq ξ).g n b.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (fun ν : (g_seq ξ).totalSupport ↦
            (constSeq (chi ν.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) ∧
      Submodule.span ℚ
          (Set.range (Sum.elim
            (fun b : B ↦ ((fun n ↦ (g_seq ξ).g n b.1) :
              Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun ν : (g_seq ξ).totalSupport ↦
              (constSeq (chi ν.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))))) =
        Submodule.span ℚ
          (Set.range (fun β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1} ↦
              ((fun n ↦ (g_seq ξ).g n β) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))) ∪
            Set.range (fun ν : (g_seq ξ).totalSupport ↦
              (constSeq (chi ν.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) ∧
      LinearIndependent ℚ
        (Sum.elim
          (fun b : B ↦ ((fun n ↦ (g_seq ξ).g n b.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (fun ν : I ↦ (constSeq (chi ν) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) := by
    intro ξ
    refine exists_basis_extension_ultrapower_of_support (p ξ) (I := (g_seq ξ).totalSupport)
      (g := fun β n ↦ (g_seq ξ).g n β) ?_
    intro β n θ hθ
    exact (BoundedTupleSeq.mem_totalSupport_iff _ _).mpr ⟨n, β, hθ⟩
  choose B hB_li_I hB_span hB_li_all using hbasis_ex
  have hB_card_lt : ∀ ξ : I_ge, #(B ξ) < M := fun ξ ↦ by
    have hγ_lt : (g_seq ξ).γ.1 < μ.ord := (Set.mem_Ico.mp (g_seq ξ).γ.2).2
    exact (Cardinal.mk_set_le (B ξ)).trans_lt (mk_Iio_lt_lift_of_lt_ord hγ_lt)
  let stageOut (ξ : I_ge) (prev : ∀ η : I_ge, η < ξ → Prop2cStage) :
      { st : Prop2cStage //
        ξ.1 ≤ st.δ ∧
        (∃ b : I, b < st.δ ∧
          ∀ x ∈ (⋃ η : {η : I_ge // η < ξ}, (prev η.1 η.2).A), x ≤ b) ∧
        (∀ x ∈ Set.range (fun η : {η : I_ge // η < ξ} ↦ (prev η.1 η.2).δ), x < st.δ) ∧
        (st.δ).1 + Ordinal.omega0 < μ.ord ∧
        (∀ a ∈ st.A, (st.δ).1 + Ordinal.omega0 < a.1) ∧
        Nonempty (st.A ≃ B ξ) } :=
    let U : Set I :=
      (⋃ η : {η : I_ge // η < ξ}, (prev η.1 η.2).A) ∪
        Set.range (fun η : {η : I_ge // η < ξ} ↦ (prev η.1 η.2).δ)
    have hU₁ : #(⋃ η : {η : I_ge // η < ξ}, (prev η.1 η.2).A) < M :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift (mk_ordIGe_lt_prev ξ)).mpr
        fun η ↦ (prev η.1 η.2).card_A_lt
    have hU₂ : #(Set.range (fun η : {η : I_ge // η < ξ} ↦ (prev η.1 η.2).δ)) < M :=
      Cardinal.mk_range_le.trans_lt (mk_ordIGe_lt_prev ξ)
    have hU_lt : #U < M :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hM_inf hU₁ hU₂)
    let hex_δ := exists_strict_upper_bound_ord_add_omega0 hreg h0 U hU_lt ξ.1
    let b : I := hex_δ.choose
    have hb_spec := hex_δ.choose_spec
    let δ_ξ : I := ⟨b.1 + 1, (Cardinal.isSuccLimit_ord h0.le).add_one_lt b.2⟩
    have hb_lt_δ : b < δ_ξ := by
      change b.1 < b.1 + 1
      rw [← Order.succ_eq_add_one]
      exact Order.lt_succ b.1
    have hδ_lt_omega0 : δ_ξ.1 + Ordinal.omega0 < μ.ord := add_omega0_lt_ord h0 δ_ξ.2
    have hδ_lt_1 : (δ_ξ.1 + Ordinal.omega0) + 1 < μ.ord :=
      (Cardinal.isSuccLimit_ord h0.le).add_one_lt hδ_lt_omega0
    let hex_A := exists_subset_Ici_ord_equiv h0.le hδ_lt_1 (B ξ) (hB_card_lt ξ).le
    have hA_spec := hex_A.choose_spec
    ⟨{ δ := δ_ξ
       A := hex_A.choose
       card_A_lt := hA_spec.2.1.symm ▸ hB_card_lt ξ },
      hb_spec.1.trans hb_lt_δ.le,
      ⟨b, hb_lt_δ, fun x hx ↦ (hb_spec.2.1 x (Or.inl hx)).le⟩,
      fun x hx ↦ (hb_spec.2.1 x (Or.inr hx)).trans hb_lt_δ,
      hδ_lt_omega0,
      fun a ha ↦ by
        have hlt1 : δ_ξ.1 + Ordinal.omega0 < (δ_ξ.1 + Ordinal.omega0) + 1 :=
          Order.succ_eq_add_one (δ_ξ.1 + Ordinal.omega0) ▸
            Order.lt_succ (δ_ξ.1 + Ordinal.omega0)
        exact hlt1.trans_le (hA_spec.1 a ha),
      hA_spec.2.2⟩
  let step : ∀ ξ : I_ge, (∀ η : I_ge, η < ξ → Prop2cStage) → Prop2cStage :=
    fun ξ prev ↦ (stageOut ξ prev).1
  let res : I_ge → Prop2cStage := wf_ordIGe_lt.fix step
  have hres_eq : ∀ ξ : I_ge, res ξ = (stageOut ξ (fun η _ ↦ res η)).1 :=
    fun ξ ↦ wf_ordIGe_lt.fix_eq step ξ
  let δ : I_ge → I := fun ξ ↦ (res ξ).δ
  let A : I_ge → Set I := fun ξ ↦ (res ξ).A
  have hA_card : ∀ ξ : I_ge, #(A ξ) < M := fun ξ ↦ (res ξ).card_A_lt
  have hprop : ∀ ξ : I_ge,
      ξ.1 ≤ δ ξ ∧
      (∃ b : I, b < δ ξ ∧ ∀ x ∈ (⋃ η : {η : I_ge // η < ξ}, A η.1), x ≤ b) ∧
      (∀ x ∈ Set.range (fun η : {η : I_ge // η < ξ} ↦ δ η.1), x < δ ξ) ∧
      (δ ξ).1 + Ordinal.omega0 < μ.ord ∧
      (∀ a ∈ A ξ, (δ ξ).1 + Ordinal.omega0 < a.1) ∧
      Nonempty (A ξ ≃ B ξ) := fun ξ ↦ by
    have h := (stageOut ξ (fun η _ ↦ res η)).2
    dsimp only [δ, A]
    rw [hres_eq ξ]
    exact h
  have hδ_ge : ∀ ξ : I_ge, ξ.1 ≤ δ ξ := fun ξ ↦ (hprop ξ).1
  have hδ_omega : ∀ ξ : I_ge, Ordinal.omega0 ≤ (δ ξ).1 := fun ξ ↦ ξ.2.trans (hδ_ge ξ)
  have hδ_mono : StrictMono δ := fun η ξ hηξ ↦
    (hprop ξ).2.2.1 (δ η) ⟨⟨η, hηξ⟩, rfl⟩
  have hA_lt : ∀ η ξ : I_ge, η < ξ → ∃ b : I, b < δ ξ ∧ ∀ a ∈ A η, a ≤ b := fun η ξ hηξ ↦ by
    obtain ⟨b, hb_lt, hb_le⟩ := (hprop ξ).2.1
    exact ⟨b, hb_lt, fun a ha ↦ hb_le a (Set.mem_iUnion.mpr ⟨⟨η, hηξ⟩, ha⟩)⟩
  have hA_gt : ∀ ξ : I_ge, ∀ a ∈ A ξ, (δ ξ).1 + Ordinal.omega0 < a.1 :=
    fun ξ ↦ (hprop ξ).2.2.2.2.1
  have hA_ge : ∀ ξ : I_ge, ∀ a ∈ A ξ, Ordinal.omega0 ≤ a.1 := fun ξ a ha ↦
    ((hδ_omega ξ).trans le_self_add).trans (hA_gt ξ a ha).le
  have hA_disj : Pairwise (Disjoint on A) := by
    intro η ξ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro a haη haξ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨b, hb_lt, hb_le⟩ := hA_lt η ξ hlt
      exact (Subtype.coe_lt_coe.mpr ((hb_le a haη).trans_lt hb_lt) |>.trans_le
        le_self_add).not_gt (hA_gt ξ a haξ)
    · obtain ⟨b, hb_lt, hb_le⟩ := hA_lt ξ η hgt
      exact (Subtype.coe_lt_coe.mpr ((hb_le a haξ).trans_lt hb_lt) |>.trans_le
        le_self_add).not_gt (hA_gt η a haη)
  let e_ξ : ∀ ξ : I_ge, A ξ ≃ B ξ := fun ξ ↦ Classical.choice (hprop ξ).2.2.2.2.2
  let f : I_ge → ℕ → (I →₀ ℚ) := fun ζ n ↦
    if hζ : ∃ ξ : I_ge, ζ.1 ∈ A ξ then
      (g_seq hζ.choose).g n (e_ξ hζ.choose ⟨ζ.1, hζ.choose_spec⟩).1
    else 0
  have hf_eq_on_A : ∀ (ξ : I_ge) (a : A ξ),
      f ⟨a.1, hA_ge ξ a.1 a.2⟩ = fun n ↦ (g_seq ξ).g n (e_ξ ξ a).1 := by
    intro ξ a
    have hex : ∃ ξ' : I_ge, a.1 ∈ A ξ' := ⟨ξ, a.2⟩
    have hξ' : hex.choose = ξ := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec a.2
    funext n
    dsimp only [f]
    rw [dite_eq_left hex]
    have hfun : ∀ (ξ' : I_ge), ξ' = ξ → ∀ (ha' : a.1 ∈ A ξ'),
        (g_seq ξ').g n (e_ξ ξ' ⟨a.1, ha'⟩).1 = (g_seq ξ).g n (e_ξ ξ a).1 := by
      rintro ξ' rfl ha'
      rfl
    exact hfun hex.choose hξ' hex.choose_spec
  have hf_supp : ∀ (ζ : I_ge) (n : ℕ) (θ : I), θ ∈ (f ζ n).support → θ.1 < ζ.1.1 := by
    intro ζ n θ hθ
    dsimp only [f] at hθ
    split_ifs at hθ with hζ
    · have hlt_choose : θ < hζ.choose.1 := hg_supp hζ.choose n _ θ hθ
      have hle_δ : hζ.choose.1 ≤ δ hζ.choose := hδ_ge hζ.choose
      have hlt_a : (δ hζ.choose).1 + Ordinal.omega0 < ζ.1.1 :=
        hA_gt hζ.choose ζ.1 hζ.choose_spec
      exact ((Subtype.coe_lt_coe.mpr (hlt_choose.trans_le hle_δ)).trans_le le_self_add).trans hlt_a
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
            (fun b : B ξ ↦
              ((fun n ↦ (g_seq ξ).g n b.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun ν : I ↦ (constSeq (chi ν) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) ∘
            Sum.map (e_ξ ξ) id := by
      funext z
      cases z with
      | inl a =>
        simp only [Function.comp_apply, Sum.map_inl, Sum.elim_inl]
        rw [hf_eq_on_A ξ a]
      | inr ν => rfl
    rw [hcomp]
    exact (hB_li_all ξ).comp (Sum.map (e_ξ ξ) id)
      ((e_ξ ξ).injective.sumMap Function.injective_id)
  have hφ_all : ∀ d : {d : I →₀ ℚ // d ≠ 0},
      ∃ φ : (I →₀ ℚ) →+ UnitAddCircle,
        φ d.1 ≠ 0 ∧
        ∀ (ξ : I_ge) (β : I) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
          Filter.Tendsto
            (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n))
            (p ξ : Filter ℕ)
            (𝓝 (φ (((N : ℚ)⁻¹) • chi β))) :=
    fun d ↦ transfinite_hom_nonzero μ h0.le hp_sel hp_inc f hf_supp A hA_ge hA_disj hA_LI d.2
  choose φ_d hφ_d_ne hφ_d_lim using hφ_all
  have hψ_all : ∀ (p_idx : I_ge × ℕ),
      ∃ ψ : (I →₀ ℚ) →+ UnitAddCircle,
        {β : I | β.1 < (δ p_idx.1).1 + Ordinal.omega0 ∧
            ψ (chi β) = ((Real.pi : ℝ) : UnitAddCircle)} =
          {θ : I | (δ p_idx.1).1 + (p_idx.2 : Ordinal.{0}) ≤ θ.1 ∧
            θ.1 < (δ p_idx.1).1 + Ordinal.omega0} ∧
        (∀ x ∈ suppSubmodule
            ({β : I | β.1 < (δ p_idx.1).1 + Ordinal.omega0} \
              {θ : I | (δ p_idx.1).1 + (p_idx.2 : Ordinal.{0}) ≤ θ.1 ∧
                θ.1 < (δ p_idx.1).1 + Ordinal.omega0}),
          ψ x = 0) ∧
        ∀ (η : I_ge) (β : I) (hβ : β ∈ A η) (N : ℕ), 0 < N →
          Filter.Tendsto
            (fun n ↦ ψ (((N : ℚ)⁻¹) • f ⟨β, hA_ge η β hβ⟩ n))
            (p η : Filter ℕ)
            (𝓝 (ψ (((N : ℚ)⁻¹) • chi β))) := by
    rintro ⟨ξ, m⟩
    let α₀ : Ordinal.{0} := (δ ξ).1 + Ordinal.omega0
    let A' : I_ge → Set I := fun η ↦ if ξ ≤ η then A η else ∅
    have hA'_disj : Pairwise (Disjoint on A') := by
      intro η₁ η₂ hne
      refine (hA_disj hne).mono ?_ ?_
      · intro x hx
        dsimp only [A'] at hx
        split_ifs at hx <;> [exact hx; exact False.elim hx]
      · intro x hx
        dsimp only [A'] at hx
        split_ifs at hx <;> [exact hx; exact False.elim hx]
    have hA'_α₀ : ∀ η : I_ge, ∀ β ∈ A' η, α₀ ≤ β.1 := by
      intro η β hβ
      dsimp only [A'] at hβ
      split_ifs at hβ with hξη
      · have hle : α₀ ≤ (δ η).1 + Ordinal.omega0 :=
          add_le_add_left (Subtype.coe_le_coe.mpr (hδ_mono.monotone hξη)) Ordinal.omega0
        exact hle.trans (hA_gt η β hβ).le
      · exact False.elim hβ
    let B_set : Set I := {θ : I | (δ ξ).1 + (m : Ordinal.{0}) ≤ θ.1 ∧ θ.1 < α₀}
    have hα₀_ge : Ordinal.omega0 ≤ α₀ := (hδ_omega ξ).trans le_self_add
    obtain ⟨ψ, hψ_B, hψ_zero, hψ_lim⟩ := transfinite_hom_prescribed_lt μ (p := p) f hf_supp A'
      hA'_disj hα₀_ge hA'_α₀ B_set (fun _ hθ ↦ hθ.2)
    refine ⟨ψ, hψ_B, hψ_zero, fun η β hβ N hN ↦ ?_⟩
    by_cases hξη : ξ ≤ η
    · have hβ' : β ∈ A' η := by
        dsimp only [A']
        rw [ite_eq_left hξη]
        exact hβ
      exact hψ_lim η β hβ' N hN
    · have hηξ : η < ξ := lt_of_not_ge hξη
      obtain ⟨b_sup, hb_lt, hb_le⟩ := hA_lt η ξ hηξ
      have hβ_lt : β < δ ξ := (hb_le β hβ).trans_lt hb_lt
      have hβ_lt_coe : β.1 < (δ ξ).1 := hβ_lt
      have hβ_sub : β ∈ {θ : I | θ.1 < α₀} \ B_set :=
        ⟨hβ_lt_coe.trans_le le_self_add, fun hB ↦ (hβ_lt_coe.trans_le le_self_add).not_ge hB.1⟩
      have hchi0 : ψ (((N : ℚ)⁻¹) • chi β) = 0 :=
        hψ_zero _ ((suppSubmodule _).smul_mem _ (chi_mem_suppSubmodule hβ_sub))
      have hf0 : ∀ n : ℕ, ψ (((N : ℚ)⁻¹) • f ⟨β, hA_ge η β hβ⟩ n) = 0 := by
        intro n
        refine hψ_zero _ ((suppSubmodule _).smul_mem _ (mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_))
        have hθ_lt : θ.1 < (δ ξ).1 := (hf_supp ⟨β, hA_ge η β hβ⟩ n θ hθ).trans hβ_lt
        exact ⟨hθ_lt.trans_le le_self_add, fun hB ↦ (hθ_lt.trans_le le_self_add).not_ge hB.1⟩
      simp_rw [hf0, hchi0]
      exact tendsto_const_nhds
  choose ψ_pair hψ_B hψ_zero hψ_lim using hψ_all
  let J_idx : Type 1 := {d : I →₀ ℚ // d ≠ 0} ⊕ (I_ge × ℕ)
  have hJ_mk : #J_idx = M := by
    refine le_antisymm ?_ ?_
    · rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      have h1 : #{d : I →₀ ℚ // d ≠ 0} ≤ M :=
        (Cardinal.mk_subtype_le _).trans_eq mk_finsupp_rat_twoPowC
      have h2 : #(I_ge × ℕ) ≤ M := by
        rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
        calc #I_ge * ℵ₀ ≤ M * ℵ₀ :=
              mul_le_mul' ((Cardinal.mk_subtype_le _).trans_eq mk_ordI_eq) le_rfl
          _ ≤ M * M := mul_le_mul' le_rfl hM_inf
          _ = M := Cardinal.mul_eq_self hM_inf
      exact (add_le_add h1 h2).trans_eq (Cardinal.add_eq_self hM_inf)
    · dsimp only [M]
      rw [← mk_ordI_eq]
      refine Cardinal.mk_le_of_injective (f := fun θ : I ↦ Sum.inl ⟨chi θ, chi_ne_zero θ⟩) ?_
      intro a b h
      exact chi_injective (congrArg Subtype.val (Sum.inl.inj h))
  obtain ⟨e_idx⟩ := Cardinal.eq.mp (mk_ordI_eq.trans hJ_mk.symm)
  let H : I → ((I →₀ ℚ) →+ UnitAddCircle) := fun i ↦
    match e_idx i with
    | Sum.inl d => φ_d d
    | Sum.inr pm => ψ_pair pm
  let Φ : (I →₀ ℚ) →+ (I → UnitAddCircle) := inducedTorusHom H
  have hΦ_inj : Function.Injective Φ := by
    refine injective_inducedTorusHom fun d hd ↦ ?_
    refine ⟨e_idx.symm (Sum.inl ⟨d, hd⟩), ?_⟩
    dsimp only [H]
    rw [Equiv.apply_symm_apply]
    exact hφ_d_ne ⟨d, hd⟩
  have hΦ_lim : ∀ (ξ : I_ge) (β : I) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
      Filter.Tendsto
        (fun n ↦ Φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n))
        (p ξ : Filter ℕ)
        (𝓝 (Φ (((N : ℚ)⁻¹) • chi β))) := by
    intro ξ β hβ N hN
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simp only [Φ, inducedTorusHom_apply]
    dsimp only [H]
    cases he : e_idx i with
    | inl d => exact hφ_d_lim d ξ β hβ N hN
    | inr pm => exact hψ_lim pm ξ β hβ N hN
  refine ⟨δ, A, Φ, hδ_mono, hδ_omega, hδ_ge, hA_lt, hA_gt, hA_card, hΦ_inj, ?_, ?_⟩
  · intro ξ β
    let B_seq : Set (ℕ → (I →₀ ℚ)) :=
      Set.range (fun b : B ξ ↦ fun n ↦ (g_seq ξ).g n b.1) ∪
        Set.range (fun ν : (g_seq ξ).totalSupport ↦ constSeq (chi ν.1))
    let M_sub : Submodule ℚ (ℕ → (I →₀ ℚ)) :=
      Submodule.span ℚ (Set.range (fun β' : {β' : Ordinal.{0} // β' < (g_seq ξ).γ.1} ↦
        fun n ↦ (g_seq ξ).g n β'))
    have hrange_B :
        Set.range (Sum.elim
          (fun b : B ξ ↦ ((fun n ↦ (g_seq ξ).g n b.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (fun ν : (g_seq ξ).totalSupport ↦
            (constSeq (chi ν.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) =
        Filter.Germ.ofFun (l := (p ξ : Filter ℕ)) '' B_seq := by
      ext u
      simp only [B_seq, Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Set.mem_image,
        Set.mem_union]
      constructor
      · rintro (⟨b, rfl⟩ | ⟨ν, rfl⟩)
        · exact ⟨fun n ↦ (g_seq ξ).g n b.1, Or.inl ⟨b, rfl⟩, rfl⟩
        · exact ⟨constSeq (chi ν.1), Or.inr ⟨ν, rfl⟩, rfl⟩
      · rintro ⟨h, ⟨b, rfl⟩ | ⟨ν, rfl⟩, rfl⟩
        · exact Or.inl ⟨b, rfl⟩
        · exact Or.inr ⟨ν, rfl⟩
    have hB_le : ∀ h ∈ M_sub, (h : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) ∈
        Submodule.span ℚ (Filter.Germ.ofFun (l := (p ξ : Filter ℕ)) '' B_seq) := by
      intro h hh
      dsimp only [M_sub] at hh
      rw [← hrange_B, hB_span ξ]
      refine Submodule.span_induction (p := fun (y : ℕ → (I →₀ ℚ)) _ ↦
          (y : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) ∈ Submodule.span ℚ _)
        ?_ ?_ ?_ ?_ hh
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
      if h1 : ∃ b : B ξ, (fun n ↦ (g_seq ξ).g n b.1) = h then
        Φ (((N : ℚ)⁻¹) • chi ((e_ξ ξ).symm h1.choose).1)
      else if h2 : ∃ ν : (g_seq ξ).totalSupport, constSeq (chi ν.1) = h then
        Φ (((N : ℚ)⁻¹) • chi h2.choose.1)
      else 0
    have ha_tend : ∀ h ∈ B_seq, ∀ N : ℕ, 0 < N →
        Filter.Tendsto (fun n ↦ Φ (((N : ℚ)⁻¹) • h n)) (p ξ : Filter ℕ) (𝓝 (a_lim N h)) := by
      intro h hh N hN
      dsimp only [a_lim]
      by_cases h1 : ∃ b : B ξ, (fun n ↦ (g_seq ξ).g n b.1) = h
      · rw [dite_eq_left h1]
        let a_pt := (e_ξ ξ).symm h1.choose
        have heq_f : (fun n ↦ (g_seq ξ).g n h1.choose.1) = f ⟨a_pt.1, hA_ge ξ a_pt.1 a_pt.2⟩ := by
          have hb_eq : (e_ξ ξ a_pt).1 = h1.choose.1 :=
            congrArg Subtype.val ((e_ξ ξ).apply_symm_apply h1.choose)
          rw [hf_eq_on_A ξ a_pt, hb_eq]
        have heq_h : ∀ n : ℕ, h n = f ⟨a_pt.1, hA_ge ξ a_pt.1 a_pt.2⟩ n := fun n ↦ by
          rw [← h1.choose_spec, heq_f]
        simp_rw [heq_h]
        exact hΦ_lim ξ a_pt.1 a_pt.2 N hN
      · rw [dite_eq_right h1]
        have h2 : ∃ ν : (g_seq ξ).totalSupport, constSeq (chi ν.1) = h := by
          rcases hh with ⟨b, hb⟩ | h2
          · exact absurd ⟨b, hb⟩ h1
          · exact h2
        rw [dite_eq_left h2]
        have h_const : ∀ n : ℕ, h n = chi h2.choose.1 := fun n ↦
          (congrFun h2.choose_spec n).symm
        simp_rw [h_const]
        exact tendsto_const_nhds
    have hmem_M : (fun n ↦ (g_seq ξ).g n β) ∈ M_sub :=
      Submodule.subset_span ⟨β, rfl⟩
    obtain ⟨y, hy_mem, hy_tend⟩ := prop_plim_mem_addSubgroup_closure (p ξ) Φ M_sub B_seq
      hB_le a_lim ha_tend _ hmem_M
    refine ⟨y, ?_, hy_tend⟩
    rw [← addSubgroup_closure_div_chi_eq Φ ((g_seq ξ).totalSupport ∪ A ξ)]
    refine AddSubgroup.closure_mono ?_ hy_mem
    rintro _ ⟨N, hN, h, hh, rfl⟩
    dsimp only [a_lim]
    by_cases h1 : ∃ b : B ξ, (fun n ↦ (g_seq ξ).g n b.1) = h
    · rw [dite_eq_left h1]
      exact ⟨N, hN, ((e_ξ ξ).symm h1.choose).1, Or.inr ((e_ξ ξ).symm h1.choose).2, rfl⟩
    · rw [dite_eq_right h1]
      have h2 : ∃ ν : (g_seq ξ).totalSupport, constSeq (chi ν.1) = h := by
        rcases hh with ⟨b, hb⟩ | h2
        · exact absurd ⟨b, hb⟩ h1
        · exact h2
      rw [dite_eq_left h2]
      exact ⟨N, hN, h2.choose.1, Or.inl h2.choose.2, rfl⟩
  · rintro ξ t ⟨d, hd, rfl⟩
    obtain ⟨n₀, hn₀⟩ := finset_exists_add_natCast_gt d.support Subtype.val (δ ξ).1
      (fun θ hθ ↦ mem_suppSubmodule_iff.mp hd hθ)
    let i : I := e_idx.symm (Sum.inr (ξ, n₀))
    have hHi : H i = ψ_pair (ξ, n₀) := by
      dsimp only [H, i]
      rw [Equiv.apply_symm_apply]
    have hti : Φ d i = 0 := by
      change H i d = 0
      rw [hHi]
      refine hψ_zero (ξ, n₀) d (mem_suppSubmodule_iff.mpr fun θ hθ ↦ ?_)
      refine ⟨mem_suppSubmodule_iff.mp hd hθ, fun hB ↦ ?_⟩
      exact (hn₀ θ hθ).not_ge hB.1
    refine not_mapClusterPt_of_eventually_coord_ne
      ⟨i, ((Real.pi : ℝ) : UnitAddCircle), ?_, ?_⟩
    · rw [hti]
      exact pi_coe_unitAddCircle_ne_zero
    · refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
      change H i (chi ⟨(δ ξ).1 + (n : Ordinal.{0}),
        add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ ξ).2 n⟩) =
        ((Real.pi : ℝ) : UnitAddCircle)
      rw [hHi]
      have hmem : (⟨(δ ξ).1 + (n : Ordinal.{0}),
            add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ ξ).2 n⟩ : I) ∈
          {θ : I | (δ ξ).1 + (n₀ : Ordinal.{0}) ≤ θ.1 ∧
            θ.1 < (δ ξ).1 + Ordinal.omega0} :=
        ⟨add_le_add_right (Nat.cast_le.mpr hn) (δ ξ).1,
          add_lt_add_right (Ordinal.natCast_lt_omega0 n) (δ ξ).1⟩
      rw [← hψ_B (ξ, n₀)] at hmem
      exact hmem.2

end Prop2cSection

section Lema2cSection

private structure Lema2cStage (μ : Cardinal.{0}) : Type 1 where
  J : Set {θ : Ordinal.{0} // θ < μ.ord}
  S : Set {θ : Ordinal.{0} // θ < μ.ord}
  μ_idx : {ξ : {θ : Ordinal.{0} // θ < μ.ord} // Ordinal.omega0 ≤ ξ.1}
  δ_idx : {ξ : {θ : Ordinal.{0} // θ < μ.ord} // Ordinal.omega0 ≤ ξ.1}
  β_idx : {ξ : {θ : Ordinal.{0} // θ < μ.ord} // Ordinal.omega0 ≤ ξ.1}
  θ_idx : {θ : Ordinal.{0} // θ < μ.ord}
  y_val : {θ : Ordinal.{0} // θ < μ.ord} → UnitAddCircle
  card_J_lt : #J < Cardinal.lift.{1} μ
  card_S_lt : #S < Cardinal.lift.{1} μ

private noncomputable def cantorSeedSeq {μ : Cardinal.{0}} (κ : Cardinal.{0})
    (hκ_ge : ℵ₀ ≤ κ) (hκ_lt : κ < μ)
    (u : {β : Ordinal.{0} // β < κ.ord} → Bool) :
    BoundedTupleSeq μ (Set.Ico Ordinal.omega0 μ.ord) := by
  classical
  have hκ_mem : κ.ord ∈ Set.Ico Ordinal.omega0 μ.ord :=
    ⟨Cardinal.omega0_le_ord.mpr hκ_ge, Cardinal.ord_lt_ord.mpr hκ_lt⟩
  have h0_κ : (0 : Ordinal.{0}) < κ.ord :=
    Ordinal.omega0_pos.trans_le hκ_mem.1
  have h1_μ : (1 : Ordinal.{0}) < μ.ord :=
    (Ordinal.one_lt_omega0).trans_le (hκ_mem.1.trans_lt hκ_mem.2).le
  let z₀ : {θ : Ordinal.{0} // θ < μ.ord} := ⟨0, zero_lt_one.trans h1_μ⟩
  refine
    { γ := ⟨κ.ord, hκ_mem⟩
      g := fun n β ↦
        Finsupp.single z₀ (if n = 0 then (if u β then (1 : ℚ) else 2) else ((n + 2 : ℕ) : ℚ))
      injective_g := ?_
      exists_support_bound := ⟨1, h1_μ, fun n β θ hθ ↦ ?_⟩ }
  · intro n₁ n₂ h
    have heval := DFunLike.congr_fun (congrFun h ⟨0, h0_κ⟩) z₀
    simp only [Finsupp.single_eq_same] at heval
    rcases n₁ with _ | m₁ <;> rcases n₂ with _ | m₂
    · rfl
    · exfalso
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at heval
      split_ifs at heval <;> norm_num at heval <;> linarith
    · exfalso
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at heval
      split_ifs at heval <;> norm_num at heval <;> linarith
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at heval
      have hcast : m₁ + 1 + 2 = m₂ + 1 + 2 := Nat.cast_injective heval
      omega
  · have hne : (if n = 0 then (if u β then (1 : ℚ) else 2) else ((n + 2 : ℕ) : ℚ)) ≠ 0 := by
      split_ifs <;> positivity
    rw [Finsupp.support_single z₀ hne, Finset.mem_singleton] at hθ
    subst hθ
    exact zero_lt_one

private lemma cantorSeedSeq_injective {μ : Cardinal.{0}} (κ : Cardinal.{0})
    (hκ_ge : ℵ₀ ≤ κ) (hκ_lt : κ < μ) :
    Function.Injective (cantorSeedSeq (μ := μ) κ hκ_ge hκ_lt) := by
  intro u₁ u₂ h
  have hheq : HEq (cantorSeedSeq (μ := μ) κ hκ_ge hκ_lt u₁).g
      (cantorSeedSeq (μ := μ) κ hκ_ge hκ_lt u₂).g := by rw [h]
  have hg_eq : (cantorSeedSeq (μ := μ) κ hκ_ge hκ_lt u₁).g =
      (cantorSeedSeq (μ := μ) κ hκ_ge hκ_lt u₂).g := eq_of_heq hheq
  have h1_μ : (1 : Ordinal.{0}) < μ.ord :=
    Ordinal.one_lt_omega0.trans_le
      ((Cardinal.omega0_le_ord.mpr hκ_ge).trans_lt (Cardinal.ord_lt_ord.mpr hκ_lt)).le
  let z₀ : {θ : Ordinal.{0} // θ < μ.ord} := ⟨0, zero_lt_one.trans h1_μ⟩
  ext β
  have heval := DFunLike.congr_fun (congrFun (congrFun hg_eq 0) β) z₀
  simp only [cantorSeedSeq, ↓reduceIte] at heval
  dsimp only [z₀] at heval
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at heval
  cases h1 : u₁ β <;> cases h2 : u₂ β
  · rfl
  · rw [h1, h2] at heval
    simp only [Bool.false_eq_true, ↓reduceIte] at heval
    norm_num at heval
  · rw [h1, h2] at heval
    simp only [Bool.false_eq_true, ↓reduceIte] at heval
    norm_num at heval
  · rfl

private lemma cantorSeedSeq_totalSupport_subset {μ : Cardinal.{0}} (κ : Cardinal.{0})
    (hκ_ge : ℵ₀ ≤ κ) (hκ_lt : κ < μ)
    (u : {β : Ordinal.{0} // β < κ.ord} → Bool) :
    (cantorSeedSeq (μ := μ) κ hκ_ge hκ_lt u).totalSupport ⊆
      {θ : {θ : Ordinal.{0} // θ < μ.ord} | θ.1 < Ordinal.omega0} := by
  intro θ hθ
  rw [BoundedTupleSeq.mem_totalSupport_iff] at hθ
  rcases hθ with ⟨n, β, hmem⟩
  have hlt1 : θ.1 < 1 := by
    have hne : (if n = 0 then (if u β then (1 : ℚ) else 2) else ((n + 2 : ℕ) : ℚ)) ≠ 0 := by
      split_ifs <;> positivity
    change θ ∈ (Finsupp.single _ _).support at hmem
    rw [Finsupp.support_single _ hne, Finset.mem_singleton] at hmem
    subst hmem
    exact zero_lt_one
  exact hlt1.trans Ordinal.one_lt_omega0

/-- Transfinite construction of the monotone support chain $(J_\xi)_{\xi < 2^{\mathfrak{c}}}$,
monotone excluded-coordinate chain $(S_\xi)_{\xi < 2^{\mathfrak{c}}}$, and enumeration indices
$(\mu_\xi, \delta_\xi)_{\xi < 2^{\mathfrak{c}}}$ satisfying $J_\xi \cap S_\xi = \emptyset$,
$g_{\mu_\xi} = g_{\delta_\xi}$ is the least unused sequence supported in $J_\xi$,
$p_{\mu_\xi}$-limits of $g_{\mu_\xi}$ land in $\Phi(\mathbb{Q}^{(J_{\xi+1})})$, and
$\Phi(\mathbb{Q}^{(J_\xi \cup K)})$ is not $q_\xi$-compact for any $K$ disjoint from $S_\xi$. -/
theorem lema_2c
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    {g_seq : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico Ordinal.omega0 ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord)}
    (hg_cof : ∀ (s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico Ordinal.omega0 ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord))
      (ξ₀ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
      ∃ ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1}, ξ₀ ≤ ξ.1 ∧ g_seq ξ = s)
    {δ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}}
    (hδ_ge : ∀ ξ, ξ.1 ≤ (δ ξ).1)
    {A : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}}
    (hA_gt : ∀ ξ, ∀ a ∈ A ξ, (δ ξ).1 + Ordinal.omega0 < a.1)
    (hA_card : ∀ ξ, #(A ξ) < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum))
    {Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
      ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        UnitAddCircle)}
    (hΦ_inj : Function.Injective Φ)
    (h_plim : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1})
        (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
        ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
          Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y))
    (h_nocl : ∀ (ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1}),
        ∀ t ∈ (suppSubmodule {θ : {θ : Ordinal.{0} //
            θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} |
            θ.1 < (δ ξ).1 + Ordinal.omega0}).toAddSubgroup.map Φ,
        ¬ MapClusterPt t Filter.atTop
          (fun n : ℕ ↦ Φ (chi ⟨(δ ξ).1 + n,
            add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ ξ).2 n⟩)))
    (q : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
      {u : Ultrafilter ℕ // u.IsFree}) :
    ∃ (J S : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
      (μ_seq δ_seq : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
        {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1}),
      Monotone J ∧
      Monotone S ∧
      (∀ ξ, #(J ξ) < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      (∀ ξ, #(S ξ) < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      (∀ ξ, Disjoint (J ξ) (S ξ)) ∧
      (∀ ξ, g_seq (μ_seq ξ) = g_seq (δ_seq ξ) ∧
        (g_seq (δ_seq ξ)).totalSupport ⊆ J ξ ∧
        (∀ η < ξ, g_seq (δ_seq ξ) ≠ g_seq (μ_seq η)) ∧
        ∀ γ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
            Ordinal.omega0 ≤ ξ.1},
          (g_seq γ).totalSupport ⊆ J ξ → (∀ η < ξ, g_seq γ ≠ g_seq (μ_seq η)) →
          δ_seq ξ ≤ γ) ∧
      (∀ (ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
          (β : {β : Ordinal.{0} // β < (g_seq (μ_seq ξ)).γ.1}),
        ∃ y ∈ (suppSubmodule (J ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord
            aleph0_lt_two_pow_continuum.le).add_one_lt ξ.2⟩)).toAddSubgroup.map Φ,
          Filter.Tendsto (fun n ↦ Φ ((g_seq (μ_seq ξ)).g n β)) (p (μ_seq ξ) : Filter ℕ) (𝓝 y)) ∧
      (∀ (ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
          (K : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
        Disjoint K (S ξ) →
        ¬ IsPCompact (q ξ).1 ((suppSubmodule (J ξ ∪ K)).toAddSubgroup.map Φ :
          Set ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
            UnitAddCircle))) := by
  classical
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let M : Cardinal.{1} := Cardinal.lift.{1} μ
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let I_ge : Type 1 := {ξ : I // Ordinal.omega0 ≤ ξ.1}
  have hreg : μ.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have h0 : ℵ₀ < μ := aleph0_lt_two_pow_continuum
  have hM_inf : (ℵ₀ : Cardinal.{1}) ≤ M := Cardinal.aleph0_le_lift.mpr h0.le
  let wfI : WellFounded (· < · : I → I → Prop) :=
    InvImage.wf Subtype.val wellFounded_lt
  let wf_ge : WellFounded (· < · : I_ge → I_ge → Prop) :=
    InvImage.wf (fun x : I_ge ↦ x.1.1) wellFounded_lt
  have hhead_lt : #{θ : I | θ.1 < Ordinal.omega0} < M := by
    let ι : {θ : I | θ.1 < Ordinal.omega0} → {θ : Ordinal.{0} // θ < Ordinal.omega0} :=
      fun x ↦ ⟨x.1.1, x.2⟩
    have hι_inj : Function.Injective ι := fun a b h ↦
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    exact (Cardinal.mk_le_of_injective hι_inj).trans_lt
      (mk_Iio_lt_lift_of_lt_ord omega0_lt_two_pow_continuum_ord)
  let stageOut (ξ : I) (prev : ∀ η : I, η < ξ → Lema2cStage μ) :
      { st : Lema2cStage μ //
        st.J = ({θ : I | θ.1 < Ordinal.omega0} ∪
            ⋃ η : {η : I // η < ξ}, ((prev η.1 η.2).J ∪ A (prev η.1 η.2).μ_idx)) ∪
            {α : I | (δ st.β_idx).1 ≤ α.1 ∧ α.1 < (δ st.β_idx).1 + Ordinal.omega0} ∧
        st.S = (⋃ η : {η : I // η < ξ}, (prev η.1 η.2).S) ∪ {st.θ_idx} ∧
        (∀ x ∈ ({θ : I | θ.1 < Ordinal.omega0} ∪
            ⋃ η : {η : I // η < ξ}, ((prev η.1 η.2).J ∪ A (prev η.1 η.2).μ_idx)) ∪
            (⋃ η : {η : I // η < ξ}, (prev η.1 η.2).S), x < δ st.β_idx) ∧
        (δ st.β_idx).1 + Ordinal.omega0 ≤ st.θ_idx.1 ∧
        Filter.Tendsto (fun n : ℕ ↦ Φ (chi ⟨(δ st.β_idx).1 + (n : Ordinal.{0}),
          add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ st.β_idx).2 n⟩))
          ((q ξ).1 : Filter ℕ) (𝓝 st.y_val) ∧
        st.y_val ∉ (suppSubmodule {α : I | α ≠ st.θ_idx}).toAddSubgroup.map Φ ∧
        g_seq st.μ_idx = g_seq st.δ_idx ∧
        st.θ_idx < st.μ_idx.1 ∧
        (g_seq st.δ_idx).totalSupport ⊆ st.J ∧
        (∀ (η : I) (hη : η < ξ), g_seq st.δ_idx ≠ g_seq (prev η hη).μ_idx) ∧
        ∀ γ : I_ge, (g_seq γ).totalSupport ⊆ st.J →
          (∀ (η : I) (hη : η < ξ), g_seq γ ≠ g_seq (prev η hη).μ_idx) → st.δ_idx ≤ γ } :=
    let L : Set I := {θ : I | θ.1 < Ordinal.omega0} ∪
      ⋃ η : {η : I // η < ξ}, ((prev η.1 η.2).J ∪ A (prev η.1 η.2).μ_idx)
    let T : Set I := ⋃ η : {η : I // η < ξ}, (prev η.1 η.2).S
    have hprev_lt : #{η : I // η < ξ} < M := mk_subtype_lt_lift_of_lt_ord ξ
    have hL_union : #(⋃ η : {η : I // η < ξ},
        ((prev η.1 η.2).J ∪ A (prev η.1 η.2).μ_idx)) < M :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift hprev_lt).mpr fun η ↦
        (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hM_inf
          (prev η.1 η.2).card_J_lt (hA_card (prev η.1 η.2).μ_idx))
    have hL_lt : #L < M :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hM_inf hhead_lt hL_union)
    have hT_lt : #T < M :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg.lift hprev_lt).mpr fun η ↦
        (prev η.1 η.2).card_S_lt
    have hLT_lt : #(L ∪ T : Set I) < M :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hM_inf hL_lt hT_lt)
    let hex_β := exists_strict_upper_bound_ord_ge hreg (L ∪ T) hLT_lt
      ⟨Ordinal.omega0, omega0_lt_two_pow_continuum_ord⟩
    let β_ξ : I_ge := ⟨hex_β.choose, hex_β.choose_spec.1⟩
    let z_ξ : ℕ → (I → UnitAddCircle) := fun n ↦
      Φ (chi ⟨(δ β_ξ).1 + (n : Ordinal.{0}),
        add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ β_ξ).2 n⟩)
    have hex_y : ∃ y : I → UnitAddCircle, Filter.Tendsto z_ξ ((q ξ).1 : Filter ℕ) (𝓝 y) := by
      obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' ((q ξ).1.map z_ξ)
        (Filter.mem_map.mpr (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _))
      exact ⟨y, hy⟩
    let y_ξ : I → UnitAddCircle := hex_y.choose
    have hy_tend : Filter.Tendsto z_ξ ((q ξ).1 : Filter ℕ) (𝓝 y_ξ) := hex_y.choose_spec
    have hy_cl : MapClusterPt y_ξ Filter.atTop z_ξ :=
      mapClusterPt_of_isFree_tendsto (q ξ).2 hy_tend
    have hex_θ : ∃ θ : I, (δ β_ξ).1 + Ordinal.omega0 ≤ θ.1 ∧
        y_ξ ∉ (suppSubmodule {α : I | α ≠ θ}).toAddSubgroup.map Φ := by
      by_cases hy_rng : y_ξ ∈ Φ.range
      · rcases hy_rng with ⟨d, hd⟩
        have hnot_sub : ¬ ((d.support : Set I) ⊆ {α : I | α.1 < (δ β_ξ).1 + Ordinal.omega0}) := by
          intro hsub
          have hmem_t : y_ξ ∈ (suppSubmodule
              {α : I | α.1 < (δ β_ξ).1 + Ordinal.omega0}).toAddSubgroup.map Φ :=
            ⟨d, mem_suppSubmodule_iff.mpr hsub, hd⟩
          exact h_nocl β_ξ y_ξ hmem_t hy_cl
        rw [Set.not_subset] at hnot_sub
        rcases hnot_sub with ⟨θ, hθ_supp, hθ_ge⟩
        refine ⟨θ, not_lt.mp hθ_ge, ?_⟩
        rintro ⟨d', hd', hd'_eq⟩
        have hd_eq : d' = d := hΦ_inj (hd'_eq.trans hd.symm)
        subst hd_eq
        exact (mem_suppSubmodule_iff.mp hd' hθ_supp) rfl
      · refine ⟨⟨(δ β_ξ).1 + Ordinal.omega0, add_omega0_lt_ord h0 (δ β_ξ).2⟩, le_rfl, ?_⟩
        rintro ⟨d', -, hd'_eq⟩
        exact hy_rng ⟨d', hd'_eq⟩
    let θ_ξ : I := hex_θ.choose
    let J_ξ : Set I :=
      L ∪ {α : I | (δ β_ξ).1 ≤ α.1 ∧ α.1 < (δ β_ξ).1 + Ordinal.omega0}
    let S_ξ : Set I := T ∪ {θ_ξ}
    have hcan_ex : ∃ γ : I_ge, (g_seq γ).totalSupport ⊆ J_ξ ∧
        ∀ (η : I) (hη : η < ξ), g_seq γ ≠ g_seq (prev η hη).μ_idx := by
      let κ_ξ : Cardinal.{0} := max ℵ₀ ξ.1.card
      have hκ_ge : ℵ₀ ≤ κ_ξ := le_max_left _ _
      have hκ_lt : κ_ξ < μ := max_lt h0 (Cardinal.lt_ord.mp ξ.2)
      let Seed := Set.range (cantorSeedSeq (μ := μ) κ_ξ hκ_ge hκ_lt)
      let Bad := Set.range (fun η : {η : I // η < ξ} ↦ g_seq (prev η.1 η.2).μ_idx)
      have hSeed_mk : #Seed = Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ κ_ξ) := by
        let eS : ({β : Ordinal.{0} // β < κ_ξ.ord} → Bool) ≃ Seed :=
          Equiv.ofInjective _ (cantorSeedSeq_injective κ_ξ hκ_ge hκ_lt)
        rw [← Cardinal.mk_congr eS, Cardinal.mk_arrow, Cardinal.mk_bool,
          mk_Iio_ord_eq_lift κ_ξ, Cardinal.lift_two, Cardinal.lift_power]
        simp
      have hBad_lt : #Bad < #Seed := by
        have h1 : #Bad ≤ #{η : I // η < ξ} := Cardinal.mk_range_le
        have h2 : #{η : I // η < ξ} ≤ Cardinal.lift.{1} κ_ξ := by
          let ι : {η : I // η < ξ} → {θ : Ordinal.{0} // θ < ξ.1} := fun η ↦ ⟨η.1.1, η.2⟩
          have hι_inj : Function.Injective ι := fun a b h ↦
            Subtype.ext (Subtype.ext (Subtype.mk.inj h))
          refine (Cardinal.mk_le_of_injective hι_inj).trans ?_
          rw [show #{θ : Ordinal.{0} // θ < ξ.1} = #(Set.Iio ξ.1) from rfl,
            Ordinal.cardinalMk_Iio, Cardinal.lift_le]
          exact le_max_right _ _
        have h3 : Cardinal.lift.{1} κ_ξ < Cardinal.lift.{1} ((2 : Cardinal.{0}) ^ κ_ξ) :=
          Cardinal.lift_lt.mpr (Cardinal.cantor κ_ξ)
        exact (h1.trans h2).trans_lt (h3.trans_eq hSeed_mk.symm)
      have hnot_sub : ¬ (Seed ⊆ Bad) := fun hsub ↦
        hBad_lt.not_ge (Cardinal.mk_le_mk_of_subset hsub)
      rw [Set.not_subset] at hnot_sub
      rcases hnot_sub with ⟨s, ⟨u, rfl⟩, hs_not_bad⟩
      obtain ⟨γ, -, hγ_eq⟩ := hg_cof (cantorSeedSeq κ_ξ hκ_ge hκ_lt u)
        ⟨0, Ordinal.omega0_pos.trans omega0_lt_two_pow_continuum_ord⟩
      refine ⟨γ, ?_, fun η hη hEq ↦ hs_not_bad ⟨⟨η, hη⟩, hEq.symm.trans hγ_eq⟩⟩
      rw [hγ_eq]
      exact (cantorSeedSeq_totalSupport_subset κ_ξ hκ_ge hκ_lt u).trans
        (Set.subset_union_left.trans Set.subset_union_left)
    let Cand : Set I_ge := {γ : I_ge | (g_seq γ).totalSupport ⊆ J_ξ ∧
      ∀ (η : I) (hη : η < ξ), g_seq γ ≠ g_seq (prev η hη).μ_idx}
    let δ_ξ : I_ge := wf_ge.min Cand hcan_ex
    let θ_succ : I := ⟨θ_ξ.1 + 1, (Cardinal.isSuccLimit_ord h0.le).add_one_lt θ_ξ.2⟩
    let hex_μ := hg_cof (g_seq δ_ξ) θ_succ
    let μ_ξ : I_ge := hex_μ.choose
    have hIco_lt : #{α : I | (δ β_ξ).1 ≤ α.1 ∧ α.1 < (δ β_ξ).1 + Ordinal.omega0} < M := by
      let ι : {α : I | (δ β_ξ).1 ≤ α.1 ∧ α.1 < (δ β_ξ).1 + Ordinal.omega0} →
          {α : Ordinal.{0} // α < (δ β_ξ).1 + Ordinal.omega0} := fun x ↦ ⟨x.1.1, x.2.2⟩
      have hι_inj : Function.Injective ι := fun a b h ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      exact (Cardinal.mk_le_of_injective hι_inj).trans_lt
        (mk_Iio_lt_lift_of_lt_ord (add_omega0_lt_ord h0 (δ β_ξ).2))
    have hJ_lt : #J_ξ < M :=
      (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hM_inf hL_lt hIco_lt)
    have hS_lt : #S_ξ < M :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt hM_inf hT_lt ((Cardinal.mk_singleton _).symm ▸
          Cardinal.one_lt_aleph0.trans_le hM_inf))
    have hmin_mem : δ_ξ ∈ Cand := wf_ge.min_mem Cand hcan_ex
    have hμ_gt : θ_ξ < μ_ξ.1 := by
      have hlt1 : θ_ξ.1 < θ_ξ.1 + 1 := Order.succ_eq_add_one θ_ξ.1 ▸ Order.lt_succ θ_ξ.1
      exact hlt1.trans_le hex_μ.choose_spec.1
    ⟨{ J := J_ξ
       S := S_ξ
       μ_idx := μ_ξ
       δ_idx := δ_ξ
       β_idx := β_ξ
       θ_idx := θ_ξ
       y_val := y_ξ
       card_J_lt := hJ_lt
       card_S_lt := hS_lt },
      rfl, rfl, fun x hx ↦ (hex_β.choose_spec.2 x hx).trans_le (hδ_ge β_ξ),
      hex_θ.choose_spec.1, hy_tend, hex_θ.choose_spec.2, hex_μ.choose_spec.2, hμ_gt,
      hmin_mem.1, hmin_mem.2, fun γ hγ_sub hγ_ne ↦
        not_lt.mp (wf_ge.not_lt_min Cand ⟨hγ_sub, hγ_ne⟩)⟩
  let step : ∀ ξ : I, (∀ η : I, η < ξ → Lema2cStage μ) → Lema2cStage μ :=
    fun ξ prev ↦ (stageOut ξ prev).1
  let res : I → Lema2cStage μ := wfI.fix step
  have hres_eq : ∀ ξ : I, res ξ = (stageOut ξ (fun η _ ↦ res η)).1 :=
    fun ξ ↦ wfI.fix_eq step ξ
  let J : I → Set I := fun ξ ↦ (res ξ).J
  let S : I → Set I := fun ξ ↦ (res ξ).S
  let μ_seq : I → I_ge := fun ξ ↦ (res ξ).μ_idx
  let δ_seq : I → I_ge := fun ξ ↦ (res ξ).δ_idx
  let β_seq : I → I_ge := fun ξ ↦ (res ξ).β_idx
  let θ_seq : I → I := fun ξ ↦ (res ξ).θ_idx
  let y_seq : I → (I → UnitAddCircle) := fun ξ ↦ (res ξ).y_val
  have hstage : ∀ ξ : I,
      J ξ = ({θ : I | θ.1 < Ordinal.omega0} ∪
          ⋃ η : {η : I // η < ξ}, (J η.1 ∪ A (μ_seq η.1))) ∪
          {α : I | (δ (β_seq ξ)).1 ≤ α.1 ∧ α.1 < (δ (β_seq ξ)).1 + Ordinal.omega0} ∧
      S ξ = (⋃ η : {η : I // η < ξ}, S η.1) ∪ {θ_seq ξ} ∧
      (∀ x ∈ ({θ : I | θ.1 < Ordinal.omega0} ∪
          ⋃ η : {η : I // η < ξ}, (J η.1 ∪ A (μ_seq η.1))) ∪
          (⋃ η : {η : I // η < ξ}, S η.1), x < δ (β_seq ξ)) ∧
      (δ (β_seq ξ)).1 + Ordinal.omega0 ≤ (θ_seq ξ).1 ∧
      Filter.Tendsto (fun n : ℕ ↦ Φ (chi ⟨(δ (β_seq ξ)).1 + (n : Ordinal.{0}),
        add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ (β_seq ξ)).2 n⟩))
        ((q ξ).1 : Filter ℕ) (𝓝 (y_seq ξ)) ∧
      y_seq ξ ∉ (suppSubmodule {α : I | α ≠ θ_seq ξ}).toAddSubgroup.map Φ ∧
      g_seq (μ_seq ξ) = g_seq (δ_seq ξ) ∧
      θ_seq ξ < (μ_seq ξ).1 ∧
      (g_seq (δ_seq ξ)).totalSupport ⊆ J ξ ∧
      (∀ η < ξ, g_seq (δ_seq ξ) ≠ g_seq (μ_seq η)) ∧
      ∀ γ : I_ge, (g_seq γ).totalSupport ⊆ J ξ →
        (∀ η < ξ, g_seq γ ≠ g_seq (μ_seq η)) → δ_seq ξ ≤ γ := fun ξ ↦ by
    have h := (stageOut ξ (fun η _ ↦ res η)).2
    have hJ : J ξ = (stageOut ξ (fun η _ ↦ res η)).1.J := congrArg Lema2cStage.J (hres_eq ξ)
    have hS : S ξ = (stageOut ξ (fun η _ ↦ res η)).1.S := congrArg Lema2cStage.S (hres_eq ξ)
    have hμ : μ_seq ξ = (stageOut ξ (fun η _ ↦ res η)).1.μ_idx :=
      congrArg Lema2cStage.μ_idx (hres_eq ξ)
    have hδ : δ_seq ξ = (stageOut ξ (fun η _ ↦ res η)).1.δ_idx :=
      congrArg Lema2cStage.δ_idx (hres_eq ξ)
    have hβ : β_seq ξ = (stageOut ξ (fun η _ ↦ res η)).1.β_idx :=
      congrArg Lema2cStage.β_idx (hres_eq ξ)
    have hθ : θ_seq ξ = (stageOut ξ (fun η _ ↦ res η)).1.θ_idx :=
      congrArg Lema2cStage.θ_idx (hres_eq ξ)
    have hy : y_seq ξ = (stageOut ξ (fun η _ ↦ res η)).1.y_val :=
      congrArg Lema2cStage.y_val (hres_eq ξ)
    have hf_eq :
        (fun n : ℕ ↦ Φ (chi ⟨(δ (β_seq ξ)).1 + (n : Ordinal.{0}),
          add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ (β_seq ξ)).2 n⟩)) =
        (fun n : ℕ ↦ Φ (chi ⟨(δ (stageOut ξ (fun η _ ↦ res η)).1.β_idx).1 + (n : Ordinal.{0}),
          add_natCast_lt_ord aleph0_lt_two_pow_continuum.le
            (δ (stageOut ξ (fun η _ ↦ res η)).1.β_idx).2 n⟩)) :=
      funext fun n ↦ congrArg (fun a ↦ Φ (chi a)) (Subtype.ext (by rw [hβ]))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hJ, hβ]
    · rw [hS, hθ]
    · rw [hβ]; exact h.2.2.1
    · rw [hβ, hθ]; exact h.2.2.2.1
    · rw [hf_eq, hy]; exact h.2.2.2.2.1
    · rw [hy, hθ]; exact h.2.2.2.2.2.1
    · rw [hμ, hδ]; exact h.2.2.2.2.2.2.1
    · rw [hθ, hμ]; exact h.2.2.2.2.2.2.2.1
    · rw [hδ, hJ]; exact h.2.2.2.2.2.2.2.2.1
    · rw [hδ]; exact h.2.2.2.2.2.2.2.2.2.1
    · intro γ h1 h2; rw [hδ]; exact h.2.2.2.2.2.2.2.2.2.2 γ (hJ ▸ h1) h2
  have hJ_mono : Monotone J := by
    intro η ξ hηξ
    rcases eq_or_lt_of_le hηξ with rfl | hlt
    · exact Subset.rfl
    · rw [(hstage ξ).1]
      intro x hx
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨η, hlt⟩, Or.inl hx⟩))
  have hS_mono : Monotone S := by
    intro η ξ hηξ
    rcases eq_or_lt_of_le hηξ with rfl | hlt
    · exact Subset.rfl
    · rw [(hstage ξ).2.1]
      intro x hx
      exact Or.inl (Set.mem_iUnion.mpr ⟨⟨η, hlt⟩, hx⟩)
  have hA_sub_J_lt : ∀ {η ξ : I}, η < ξ → A (μ_seq η) ⊆ J ξ := by
    intro η ξ hηξ x hx
    rw [(hstage ξ).1]
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨η, hηξ⟩, Or.inr hx⟩))
  have hS_lt_ω : ∀ ξ : I, ∀ s ∈ S ξ, Ordinal.omega0 ≤ s.1 := by
    intro ξ
    induction ξ using wfI.induction with
    | h ξ ih =>
      intro s hs
      rw [(hstage ξ).2.1] at hs
      rcases hs with hs_T | rfl
      · obtain ⟨η, hsη⟩ := Set.mem_iUnion.mp hs_T
        exact ih η.1 η.2 s hsη
      · exact ((β_seq ξ).2.trans (hδ_ge (β_seq ξ))).trans (le_self_add.trans (hstage ξ).2.2.2.1)
  have hS_lt_μ : ∀ ξ : I, ∀ s ∈ S ξ, s < (μ_seq ξ).1 := by
    intro ξ s hs
    rw [(hstage ξ).2.1] at hs
    rcases hs with hs_T | rfl
    · have hs_lt : s < δ (β_seq ξ) := (hstage ξ).2.2.1 s (Or.inr hs_T)
      have hδ_lt : (δ (β_seq ξ)).1 < (δ (β_seq ξ)).1 + Ordinal.omega0 := by
        calc (δ (β_seq ξ)).1 = (δ (β_seq ξ)).1 + 0 := (add_zero _).symm
          _ < (δ (β_seq ξ)).1 + Ordinal.omega0 :=
            add_lt_add_right Ordinal.omega0_pos (δ (β_seq ξ)).1
      exact Subtype.coe_lt_coe.mp (((Subtype.coe_lt_coe.mpr hs_lt).trans hδ_lt).trans_le
        ((hstage ξ).2.2.2.1.trans (Subtype.coe_le_coe.mpr (hstage ξ).2.2.2.2.2.2.2.1.le)))
    · exact (hstage ξ).2.2.2.2.2.2.2.1
  have hdisj : ∀ ξ : I, Disjoint (J ξ) (S ξ) := by
    intro ξ
    induction ξ using wfI.induction with
    | h ξ ih =>
      rw [Set.disjoint_left]
      intro x hxJ hxS
      have hxS' := hxS
      rw [(hstage ξ).1] at hxJ
      rw [(hstage ξ).2.1] at hxS
      rcases hxJ with (hx_head | hx_L) | hx_Ico
      · exact (hS_lt_ω ξ x hxS').not_gt hx_head
      · obtain ⟨γ, hx_JA⟩ := Set.mem_iUnion.mp hx_L
        rcases hxS with hx_T | rfl
        · obtain ⟨η, hx_Sη⟩ := Set.mem_iUnion.mp hx_T
          rcases hx_JA with hx_Jγ | hx_Aγ
          · let ζ := max γ.1 η.1
            exact Set.disjoint_left.mp (ih ζ (max_lt γ.2 η.2))
              (hJ_mono (le_max_left _ _) hx_Jγ) (hS_mono (le_max_right _ _) hx_Sη)
          · rcases le_or_gt η.1 γ.1 with hle | hgt
            · have hx_lt : x < (μ_seq γ.1).1 := hS_lt_μ γ.1 x (hS_mono hle hx_Sη)
              have hx_gt : (μ_seq γ.1).1.1 < x.1 :=
                (hδ_ge (μ_seq γ.1)).trans_lt (le_self_add.trans_lt (hA_gt (μ_seq γ.1) x hx_Aγ))
              exact (Subtype.coe_lt_coe.mpr hx_lt).not_ge hx_gt.le
            · exact Set.disjoint_left.mp (ih η.1 η.2) (hA_sub_J_lt hgt hx_Aγ) hx_Sη
        · have hlt : θ_seq ξ < δ (β_seq ξ) :=
            (hstage ξ).2.2.1 (θ_seq ξ) (Or.inl (Or.inr hx_L))
          have hle : (δ (β_seq ξ)).1 ≤ (θ_seq ξ).1 := le_self_add.trans (hstage ξ).2.2.2.1
          exact (Subtype.coe_lt_coe.mpr hlt).not_ge hle
      · rcases hxS with hx_T | rfl
        · exact (Subtype.coe_lt_coe.mpr ((hstage ξ).2.2.1 x (Or.inr hx_T))).not_ge hx_Ico.1
        · exact hx_Ico.2.not_ge (hstage ξ).2.2.2.1
  refine ⟨J, S, μ_seq, δ_seq, hJ_mono, hS_mono, fun ξ ↦ (res ξ).card_J_lt,
    fun ξ ↦ (res ξ).card_S_lt, hdisj, ?_, ?_, ?_⟩
  · intro ξ
    exact ⟨(hstage ξ).2.2.2.2.2.2.1, (hstage ξ).2.2.2.2.2.2.2.2.1,
      (hstage ξ).2.2.2.2.2.2.2.2.2.1, (hstage ξ).2.2.2.2.2.2.2.2.2.2⟩
  · intro ξ β
    obtain ⟨y, hy_mem, hy_tend⟩ := h_plim (μ_seq ξ) β
    refine ⟨y, ?_, hy_tend⟩
    have hsub : (g_seq (μ_seq ξ)).totalSupport ∪ A (μ_seq ξ) ⊆
        J ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord h0.le).add_one_lt ξ.2⟩ := by
      have hξ_lt : ξ < ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord h0.le).add_one_lt ξ.2⟩ :=
        show ξ.1 < ξ.1 + 1 from Order.succ_eq_add_one ξ.1 ▸ Order.lt_succ ξ.1
      refine Set.union_subset ?_ (hA_sub_J_lt hξ_lt)
      have hsup_eq : (g_seq (μ_seq ξ)).totalSupport = (g_seq (δ_seq ξ)).totalSupport := by
        rw [(hstage ξ).2.2.2.2.2.2.1]
      rw [hsup_eq]
      exact (hstage ξ).2.2.2.2.2.2.2.2.1.trans (hJ_mono hξ_lt.le)
    rcases hy_mem with ⟨d, hd, rfl⟩
    exact ⟨d, mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans hsub), rfl⟩
  · intro ξ K hKS hcpt
    let z_ξ : ℕ → (I → UnitAddCircle) := fun n ↦
      Φ (chi ⟨(δ (β_seq ξ)).1 + (n : Ordinal.{0}),
        add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ (β_seq ξ)).2 n⟩)
    have hz_mem : ∀ n : ℕ,
        z_ξ n ∈ ((suppSubmodule (J ξ ∪ K)).toAddSubgroup.map Φ : Set (I → UnitAddCircle)) := by
      intro n
      refine ⟨chi ⟨(δ (β_seq ξ)).1 + (n : Ordinal.{0}),
          add_natCast_lt_ord aleph0_lt_two_pow_continuum.le (δ (β_seq ξ)).2 n⟩, ?_, rfl⟩
      refine chi_mem_suppSubmodule (Or.inl ?_)
      rw [(hstage ξ).1]
      exact Or.inr ⟨le_self_add, add_lt_add_right (Ordinal.natCast_lt_omega0 n) (δ (β_seq ξ)).1⟩
    obtain ⟨y', hy'_mem, hy'_tend⟩ := hcpt z_ξ hz_mem
    have hy'_eq : y' = y_seq ξ := tendsto_nhds_unique hy'_tend (hstage ξ).2.2.2.2.1
    rw [hy'_eq] at hy'_mem
    have hsub : J ξ ∪ K ⊆ {α : I | α ≠ θ_seq ξ} := by
      intro α hα hEq
      subst hEq
      rcases hα with hJα | hKα
      · exact Set.disjoint_left.mp (hdisj ξ) hJα (by rw [(hstage ξ).2.1]; exact Or.inr rfl)
      · exact Set.disjoint_left.mp hKS hKα (by rw [(hstage ξ).2.1]; exact Or.inr rfl)
    rcases hy'_mem with ⟨d, hd, hd_eq⟩
    exact (hstage ξ).2.2.2.2.2.1
      ⟨d, mem_suppSubmodule_iff.mpr ((mem_suppSubmodule_iff.mp hd).trans hsub), hd_eq⟩

end Lema2cSection

section Caso2cSection

/-- Under $2^{< 2^{\mathfrak{c}}} = 2^{\mathfrak{c}}$ and the existence of a family of
$2^{\mathfrak{c}}$ pairwise Rudin–Keisler incomparable selective ultrafilters on $\mathbb{N}$,
there exists a torsion-free Hausdorff topological Abelian group $G$ (`G : Type`) such that
$G^\gamma$ is countably compact for every type $\gamma : \mathrm{Type}$ with
$\#\gamma < 2^{\mathfrak{c}}$, while $G^\kappa$ fails to be countably compact for every type
$\kappa : \mathrm{Type}$ with $\#\kappa = 2^{\mathfrak{c}}$. -/
theorem caso_2c
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {ι : Type} (hι : #ι = (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p : ι → Ultrafilter ℕ} (hp_sel : ∀ i, (p i).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G)
      (_ : IsTopologicalAddGroup G) (_ : T2Space G),
      IsAddTorsionFree G ∧
      (∀ (γ : Type), #γ < (2 : Cardinal.{0}) ^ Cardinal.continuum →
        CountablyCompactSpace (γ → G)) ∧
      (∀ (κ : Type), #κ = (2 : Cardinal.{0}) ^ Cardinal.continuum →
        ¬ CountablyCompactSpace (κ → G)) := by
  classical
  have hreg : twoPowC.IsRegular := isRegular_two_pow_continuum_of_two_powerlt hcard
  have hι_mk : #(ULift.{1} ι) = twoPowCLift := by
    rw [Cardinal.mk_uLift, hι]
  obtain ⟨e_p⟩ := Cardinal.eq.mp (mk_ordIGe_eq.trans hι_mk.symm)
  let p' : OrdIGe → Ultrafilter ℕ := fun ξ ↦ p (e_p ξ).down
  have hp'_sel : ∀ ξ, (p' ξ).IsSelective := fun ξ ↦ hp_sel (e_p ξ).down
  have hp'_inc : Ultrafilter.PairwiseRKIncomparable p' := fun ξ₁ ξ₂ hne ↦
    hp_inc (fun h ↦ hne (e_p.injective (ULift.down_injective h)))
  have hΓ : ∀ γ ∈ Set.Ico Ordinal.omega0 twoPowC.ord,
      #{β : Ordinal.{0} // β < γ} < twoPowCLift :=
    fun _ hγ ↦ mk_Iio_lt_lift_of_lt_ord (Set.mem_Ico.mp hγ).2
  have hne : ∃ γ ∈ Set.Ico Ordinal.omega0 twoPowC.ord, 0 < γ :=
    ⟨Ordinal.omega0, ⟨le_rfl, omega0_lt_two_pow_continuum_ord⟩, Ordinal.omega0_pos⟩
  obtain ⟨g_seq, hg_supp, _, hg_cof⟩ :=
    exists_two_pow_c_repeated_enumeration hcard hΓ hne
  obtain ⟨δ, A, Φ, _, _, hδ_ge, _, hA_gt, hA_card, hΦ_inj, h_plim, h_nocl⟩ :=
    prop_2c hcard hp'_sel hp'_inc g_seq hg_supp
  have hq_mk : #(ULift.{1} {u : Ultrafilter ℕ // u.IsFree}) = twoPowCLift := by
    rw [Cardinal.mk_uLift, Cardinal.mk_isFree_ultrafilter_nat]
  obtain ⟨e_q⟩ := Cardinal.eq.mp (mk_ordI_eq.trans hq_mk.symm)
  let q : OrdI → {u : Ultrafilter ℕ // u.IsFree} := fun ξ ↦ (e_q ξ).down
  have hq_surj : Function.Surjective q := fun u ↦
    ⟨e_q.symm ⟨u⟩, by dsimp only [q]; rw [Equiv.apply_symm_apply]⟩
  obtain ⟨J, S, μ_seq, δ_seq, hJ_mono, hS_mono, _, _, hdisj, h_diag, h_lema_iii, h_lema_iv⟩ :=
    lema_2c hcard hg_cof hδ_ge hA_gt hA_card hΦ_inj h_plim h_nocl q
  let J_all : Set OrdI := ⋃ ξ : OrdI, J ξ
  let G₁_sub : AddSubgroup (OrdI → UnitAddCircle) := (suppSubmodule J_all).toAddSubgroup.map Φ
  let G₁ : Type 1 := G₁_sub
  have hG₁_tor : IsAddTorsionFree G₁ :=
    pi_embedding_subgroup_torsionFree hΦ_inj (suppSubmodule J_all).toAddSubgroup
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
    let γ₀ : Ordinal.{0} := max Ordinal.omega0 (#γ).ord
    have hγ₀_mem : γ₀ ∈ Set.Ico Ordinal.omega0 twoPowC.ord :=
      ⟨le_max_left _ _, max_lt omega0_lt_two_pow_continuum_ord (Cardinal.ord_lt_ord.mpr hγ)⟩
    let B : Type 1 := {β : Ordinal.{0} // β < γ₀}
    have hB_cc : CountablyCompactSpace (B → G₁) := by
      refine countablyCompactSpace_of_injective_seq_clusterPt fun y hy_inj ↦ ?_
      have hex_z : ∀ (n : ℕ) (β : B), ∃ z ∈ suppSubmodule J_all, Φ z = (y n β).1 := fun n β ↦
        (y n β).2
      choose z hz_mem hz_eq using hex_z
      have hz_inj : Function.Injective z := by
        intro n₁ n₂ h
        apply hy_inj
        ext1 β
        apply Subtype.ext
        rw [← hz_eq n₁ β, ← hz_eq n₂ β, h]
      let s := BoundedTupleSeq.ofInjective hreg aleph0_lt_two_pow_continuum
        ⟨γ₀, hγ₀_mem⟩ hγ₀_mem.2 z hz_inj
      have hs_sub : s.totalSupport ⊆ J_all := by
        intro θ hθ
        rw [BoundedTupleSeq.mem_totalSupport_iff] at hθ
        rcases hθ with ⟨n, β, hmem⟩
        exact mem_suppSubmodule_iff.mp (hz_mem n β) hmem
      have hs_card : #s.totalSupport < twoPowCLift :=
        BoundedTupleSeq.card_totalSupport_lt hreg aleph0_lt_two_pow_continuum s hγ₀_mem.2
      obtain ⟨ξ₀, hξ₀_sub⟩ :=
        exists_mem_chain_of_subset_iUnion_of_card_lt hreg hJ_mono hs_sub hs_card
      have hex_ξ : ∃ ξ : OrdI, g_seq (μ_seq ξ) = s := by
        by_contra hnone
        push Not at hnone
        obtain ⟨θ₀, -, hθ₀⟩ := hg_cof s
          ⟨Ordinal.omega0, omega0_lt_two_pow_continuum_ord⟩
        have hδ_le : ∀ ξ : {ξ : OrdI // ξ₀ ≤ ξ}, δ_seq ξ.1 ≤ θ₀ := by
          intro ξ
          refine (h_diag ξ.1).2.2.2 θ₀ ?_ fun η hη ↦ ?_
          · rw [hθ₀]
            exact hξ₀_sub.trans (hJ_mono ξ.2)
          · rw [hθ₀]
            exact (hnone η).symm
        have hδ_inj : Function.Injective (fun ξ : {ξ : OrdI // ξ₀ ≤ ξ} ↦
            (⟨δ_seq ξ.1, hδ_le ξ⟩ : {δ : OrdIGe // δ ≤ θ₀})) := by
          intro ξ₁ ξ₂ hEq
          have hval : δ_seq ξ₁.1 = δ_seq ξ₂.1 := congrArg Subtype.val hEq
          rcases lt_trichotomy ξ₁.1 ξ₂.1 with hlt | heq | hgt
          · exfalso
            have hne := (h_diag ξ₂.1).2.2.1 ξ₁.1 hlt
            rw [← hval, ← (h_diag ξ₁.1).1] at hne
            exact hne rfl
          · exact Subtype.ext heq
          · exfalso
            have hne := (h_diag ξ₁.1).2.2.1 ξ₂.1 hgt
            rw [hval, ← (h_diag ξ₂.1).1] at hne
            exact hne rfl
        have htail_ge : twoPowCLift ≤ #{ξ : OrdI // ξ₀ ≤ ξ} := by
          rw [← mk_ordI_eq]
          refine Cardinal.mk_le_of_injective
            (f := fun η : OrdI ↦ (⟨⟨ξ₀.1 + η.1,
              Ordinal.isPrincipal_add_ord aleph0_lt_two_pow_continuum.le ξ₀.2 η.2⟩,
              show ξ₀.1 ≤ ξ₀.1 + η.1 from le_self_add⟩ : {ξ : OrdI // ξ₀ ≤ ξ})) ?_
          intro a b h
          exact Subtype.ext (add_left_cancel (congrArg (fun x : {ξ : OrdI // ξ₀ ≤ ξ} ↦ x.1.1) h))
        have hhead_lt : #{δ : OrdIGe // δ ≤ θ₀} < twoPowCLift := by
          have hθ₀_succ : θ₀.1.1 + 1 < twoPowC.ord :=
            (Cardinal.isSuccLimit_ord aleph0_lt_two_pow_continuum.le).add_one_lt θ₀.1.2
          let ι : {δ : OrdIGe // δ ≤ θ₀} → {α : Ordinal.{0} // α < θ₀.1.1 + 1} := fun δ ↦
            ⟨δ.1.1.1, show δ.1.1.1 < θ₀.1.1 + 1 from
              Order.succ_eq_add_one θ₀.1.1 ▸ Order.lt_succ_of_le (show δ.1.1.1 ≤ θ₀.1.1 from δ.2)⟩
          have hι_inj : Function.Injective ι := fun a b h ↦
            Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          exact (Cardinal.mk_le_of_injective hι_inj).trans_lt
            (mk_Iio_lt_lift_of_lt_ord hθ₀_succ)
        exact (htail_ge.trans (Cardinal.mk_le_of_injective hδ_inj)).not_gt hhead_lt
      obtain ⟨ξ, hξ_eq⟩ := hex_ξ
      have hlim_s : ∀ β : {β : Ordinal.{0} // β < s.γ.1},
          ∃ w ∈ (suppSubmodule (J ⟨ξ.1 + 1, (Cardinal.isSuccLimit_ord
              aleph0_lt_two_pow_continuum.le).add_one_lt ξ.2⟩)).toAddSubgroup.map Φ,
            Filter.Tendsto (fun n ↦ Φ (s.g n β)) (p' (μ_seq ξ) : Filter ℕ) (𝓝 w) := by
        rw [← hξ_eq]
        exact h_lema_iii ξ
      choose w hw_mem hw_tend using hlim_s
      have hw_G₁ : ∀ β : B, w β ∈ G₁_sub := fun β ↦ by
        rcases hw_mem β with ⟨d, hd, hd_eq⟩
        exact ⟨d, mem_suppSubmodule_iff.mpr
          ((mem_suppSubmodule_iff.mp hd).trans (Set.subset_iUnion J _)), hd_eq⟩
      let w_G₁ : B → G₁ := fun β ↦ ⟨w β, hw_G₁ β⟩
      refine ⟨w_G₁, mapClusterPt_of_isFree_tendsto (hp'_sel (μ_seq ξ)).isFree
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
    have hcc' : @CountablyCompactSpace (κ → G) (@Pi.topologicalSpace κ (fun _ ↦ G)
        (fun _ ↦ topG)) := hcc
    obtain ⟨q₀, hq₀_free, hq₀_pc⟩ :=
      (@countablyCompactSpace_pi_iff_exists_pCompactSpace_type G topG κ
        (by rw [hκ])).mp hcc'
    have hq₀_G₁ : PCompactSpace q₀ G₁ :=
      (@Homeomorph.pCompactSpace_iff G G₁ topG inferInstance q₀ he_homeo).mp hq₀_pc
    have hq₀_set : IsPCompact q₀ (G₁_sub : Set (OrdI → UnitAddCircle)) :=
      isPCompact_iff_pCompactSpace.mpr hq₀_G₁
    obtain ⟨ξ, hξ⟩ := hq_surj ⟨q₀, hq₀_free⟩
    have hξ_eq : (q ξ).1 = q₀ := congrArg Subtype.val hξ
    let K : Set OrdI := J_all \ J ξ
    have hKS : Disjoint K (S ξ) := by
      rw [Set.disjoint_left]
      intro x hxK hxS
      obtain ⟨ζ, hxJ⟩ := Set.mem_iUnion.mp hxK.1
      let m := max ξ ζ
      exact Set.disjoint_left.mp (hdisj m)
        (hJ_mono (le_max_right _ _) hxJ) (hS_mono (le_max_left _ _) hxS)
    have hJK : J ξ ∪ K = J_all := by
      refine Set.union_sdiff_cancel fun x hx ↦ Set.mem_iUnion.mpr ⟨ξ, hx⟩
    have hG₁_eq : (suppSubmodule (J ξ ∪ K)).toAddSubgroup.map Φ = G₁_sub := by
      rw [hJK]
    apply h_lema_iv ξ K hKS
    rw [hξ_eq, hG₁_eq]
    exact hq₀_set

end Caso2cSection

end Papers.arxiv_2210_08688
