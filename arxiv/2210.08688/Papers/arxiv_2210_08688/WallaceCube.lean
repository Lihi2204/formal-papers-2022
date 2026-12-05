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
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Compactness.CountablyCompact
public import Papers.arxiv_2210_08688.Defs
public import Papers.arxiv_2210_08688.WallaceSeq

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.AddCircle.Real
import Papers.arxiv_2210_08688.CardinalComfortBase
import Papers.arxiv_2210_08688.TransfiniteHomomorphism
import Papers.arxiv_2210_08688.UltrapowerPLim

/-!
# A Wallace Semigroup Whose Cube Is Countably Compact

This module formalizes the remaining main results of Section 5 of Fuentes-Maguiña and Tomita
(`arXiv:2210.08688v1`), constructing a Hausdorff, both-sided cancellative, countably compact
topological semigroup $S$ that is not a topological group while its cube $S^3$ is countably compact,
assuming $\mathfrak{c}$ pairwise Rudin--Keisler incomparable selective ultrafilters:

- `lema_w3` (Lemma 5.2, `\label{LemaW3}` on the strong family $\mathcal{H}^*$): constructs a
  Hausdorff topological group topology $\tau$ on $\mathbb{Q}^{(\mathfrak{c})}$ such that for every
  $\xi \in [\omega, \mathfrak{c})$, the hyperplane $\mathbb{Q}^{(\mathfrak{c} \setminus \{0\})}$
  is $p_\xi$-compact and every sequence $n \mapsto N^{-1} f(n) \chi_0$ ($f \in F_\xi$, $N > 0$)
  converges along $p_\xi$ into $\mathbb{Q}^{(\mathfrak{c} \setminus \{0\})}$.
- `wallace_cube_countably_compact` (Theorem 5.3): extracts the submonoid
  $S = \{x \in \mathbb{Q}^{(\mathfrak{c})} \mid x(0) \ge 0\}$ (transported to `Type`), proves it is
  an additive Wallace semigroup (`IsAddWallaceSemigroup S`), and proves
  `CountablyCompactSpace (Fin 3 → S)`.

## Main declarations

- `Papers.arxiv_2210_08688.lema_w3`
- `Papers.arxiv_2210_08688.wallace_cube_countably_compact`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 5:
  - Lemma -> `Papers.arxiv_2210_08688.lema_w3`
  - Theorem 5.3 -> `Papers.arxiv_2210_08688.wallace_cube_countably_compact`

## Formalization Notes

- As documented in `Papers/arxiv_2210_08688/WallaceSeq.lean` (`counterexample_lemaW3_literal_H`),
  Lemma fails as literally stated over $\mathcal{H}$, so `lema_w3` uses the
  repaired strong family `wallaceStronglyIndepFamily` ($\mathcal{H}^*$), which suffices for
  Theorem 5.3 via `prop_wallace_three_seq_strong`.
-/

public section

open Filter Function Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

section LemmaW3Helpers

private abbrev WallaceIdx : Type 1 :=
  {θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord}

private abbrev WallaceIdxGe : Type 1 :=
  {ξ : WallaceIdx // Ordinal.omega0 ≤ ξ.1}

private noncomputable def zeroWallaceIdx : WallaceIdx :=
  ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum)⟩

private lemma omega0_lt_continuum_ord :
    Ordinal.omega0 < (Cardinal.continuum : Cardinal.{0}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_omega0]
  exact Cardinal.aleph0_lt_continuum

private lemma mk_wallaceIdx :
    #WallaceIdx = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) :=
  mk_Iio_ord_eq_lift (Cardinal.continuum : Cardinal.{0})

private lemma mk_wallaceIdxGe :
    #WallaceIdxGe = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_wallaceIdx) ?_
  obtain ⟨A, hA_ge, hA_mk, -⟩ := exists_subset_Ici_ord_equiv Cardinal.aleph0_lt_continuum.le
    omega0_lt_continuum_ord WallaceIdx mk_wallaceIdx.le
  rw [mk_wallaceIdx] at hA_mk
  rw [← hA_mk]
  let ι : A → WallaceIdxGe := fun x ↦ ⟨x.1, hA_ge x.1 x.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : WallaceIdxGe ↦ z.1) h)
  exact Cardinal.mk_le_of_injective hinj

private lemma mk_ge_delta_in_wallaceIdx (δ : WallaceIdx) :
    #{α : WallaceIdxGe | δ < α.1} = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_wallaceIdxGe) ?_
  have hlt_ord : max Ordinal.omega0 (δ.1 + 1) < (Cardinal.continuum : Cardinal.{0}).ord :=
    max_lt omega0_lt_continuum_ord
      ((Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_continuum.le).add_one_lt δ.2)
  obtain ⟨A, hA_ge, hA_mk, -⟩ := exists_subset_Ici_ord_equiv Cardinal.aleph0_lt_continuum.le
    hlt_ord WallaceIdx mk_wallaceIdx.le
  rw [mk_wallaceIdx] at hA_mk
  rw [← hA_mk]
  let ι : A → {α : WallaceIdxGe | δ < α.1} := fun x ↦
    ⟨⟨x.1, (le_max_left _ _).trans (hA_ge x.1 x.2)⟩,
      lt_of_lt_of_le (Order.succ_eq_add_one δ.1 ▸ Order.lt_succ δ.1)
        ((le_max_right _ _).trans (hA_ge x.1 x.2))⟩
  have hinj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : {α : WallaceIdxGe | δ < α.1} ↦ z.1.1) h)
  exact Cardinal.mk_le_of_injective hinj

private lemma exists_support_bound_seq_of_suppSubmodule (I₀ : Set WallaceIdx)
    (s : ℕ → suppSubmodule I₀) :
    ∃ δ : WallaceIdx, ∀ (n : ℕ) (θ : WallaceIdx), θ ∈ (s n).1.support → θ < δ := by
  let S : Set Ordinal.{0} := ⋃ n : ℕ, Subtype.val '' ((s n).1.support : Set WallaceIdx)
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun n ↦ ((s n).1.support.finite_toSet.countable).image Subtype.val
  have hS_lt : ∀ i ∈ S, i < (Cardinal.continuum : Cardinal.{0}).ord := by
    intro i hi
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
    obtain ⟨θ, -, rfl⟩ := hn
    exact θ.2
  have hcof : (ℵ₀ : Cardinal.{0}) < (Cardinal.continuum : Cardinal.{0}).ord.cof := by
    rw [← Cardinal.two_power_aleph0]
    exact Cardinal.lt_cof_ord_power le_rfl Cardinal.one_lt_two
  have hcof_lift :
      (ℵ₀ : Cardinal.{1}) < (Ordinal.lift.{1} (Cardinal.continuum : Cardinal.{0}).ord).cof := by
    rw [← Ordinal.lift_cof, ← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_lt.mpr hcof
  have hS_card : #S < (Ordinal.lift.{1} (Cardinal.continuum : Cardinal.{0}).ord).cof := by
    let _ : Countable S := hS_cnt.to_subtype
    exact (Cardinal.mk_le_aleph0 (α := S)).trans_lt hcof_lift
  have hsup_lt : sSup ((· + 1) '' S) < (Cardinal.continuum : Cardinal.{0}).ord :=
    Ordinal.sSup_add_one_lt_of_lt_cof hS_card hS_lt
  have hbdd : BddAbove ((· + 1) '' S) := by
    refine ⟨(Cardinal.continuum : Cardinal.{0}).ord, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact ((Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_continuum.le).add_one_lt
      (hS_lt i hi)).le
  refine ⟨⟨sSup ((· + 1) '' S), hsup_lt⟩, fun n θ hθ ↦ ?_⟩
  have hmemS : θ.1 ∈ S := Set.mem_iUnion.mpr ⟨n, ⟨θ, hθ, rfl⟩⟩
  have h1 : θ.1 < θ.1 + 1 := Order.succ_eq_add_one θ.1 ▸ Order.lt_succ θ.1
  exact h1.trans_le (le_csSup hbdd ⟨θ.1, hmemS, rfl⟩)

private lemma mk_seq_suppSubmodule_le (I₀ : Set WallaceIdx) :
    #(ℕ → suppSubmodule I₀) ≤ Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
  have hI_inf : Infinite WallaceIdx := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ (⟨(n : Ordinal.{0}), (Ordinal.natCast_lt_omega0 n).trans
        omega0_lt_continuum_ord⟩ : WallaceIdx)) ?_
    intro a b h
    exact Nat.cast_injective (congrArg Subtype.val h)
  have hmk_finsupp :
      #(WallaceIdx →₀ ℚ) = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
    rw [Cardinal.mk_finsupp_lift_of_infinite WallaceIdx ℚ, Cardinal.lift_id' #WallaceIdx,
      mk_wallaceIdx]
    have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
    rw [hrat]
    exact max_eq_left (Cardinal.aleph0_le_lift.mpr Cardinal.aleph0_lt_continuum.le)
  have hpi : #(ℕ → suppSubmodule I₀) ≤ #(ℕ → (WallaceIdx →₀ ℚ)) := by
    let ι : (ℕ → suppSubmodule I₀) → (ℕ → (WallaceIdx →₀ ℚ)) := fun s n ↦ (s n).1
    have hinj : Function.Injective ι := fun s₁ s₂ h ↦ funext fun n ↦
      Subtype.ext (congrFun h n)
    exact Cardinal.mk_le_of_injective hinj
  refine hpi.trans ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_id', hmk_finsupp, Cardinal.mk_nat,
    ← Cardinal.lift_power, Cardinal.continuum_power_aleph0]

private lemma exists_cofinal_disjoint_A_full :
    ∃ A_full : WallaceIdxGe → Set WallaceIdx,
      (∀ ξ, ∀ α ∈ A_full ξ, Ordinal.omega0 ≤ α.1) ∧
      Pairwise (Disjoint on A_full) ∧
      ∀ (ξ : WallaceIdxGe) (δ : WallaceIdx),
        #{α ∈ A_full ξ | δ < α} = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
  classical
  let C : Cardinal.{1} := Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0})
  have hC_inf : (ℵ₀ : Cardinal.{1}) ≤ C :=
    Cardinal.aleph0_le_lift.mpr Cardinal.aleph0_lt_continuum.le
  have hprod_mk : #(WallaceIdxGe × WallaceIdx × WallaceIdx) = C := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, mk_wallaceIdxGe, mk_wallaceIdx]
    change C * (C * C) = C
    rw [Cardinal.mul_eq_self hC_inf, Cardinal.mul_eq_self hC_inf]
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_wallaceIdx.trans hprod_mk.symm)
  let wf : WellFounded (· < · : WallaceIdx → WallaceIdx → Prop) :=
    InvImage.wf Subtype.val (wellFounded_lt (α := Ordinal.{0}))
  let step : ∀ ι : WallaceIdx, (∀ ι' : WallaceIdx, ι' < ι → WallaceIdxGe) → WallaceIdxGe :=
    fun ι prev ↦
      let δ₀ : WallaceIdx := (e ι).2.1
      let good : Set WallaceIdxGe := {α : WallaceIdxGe | δ₀ < α.1}
      let used : Set WallaceIdxGe :=
        Set.range (fun ι' : {ι' : WallaceIdx // ι' < ι} ↦ prev ι'.1 ι'.2)
      have hne : (good \ used).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hgood : #good = C := mk_ge_delta_in_wallaceIdx δ₀
        have hused : #used < C :=
          Cardinal.mk_range_le.trans_lt (mk_subtype_lt_lift_of_lt_ord ι)
        exact hused.not_ge (hgood ▸ Cardinal.mk_le_mk_of_subset hempty)
      hne.some
  let g : WallaceIdx → WallaceIdxGe := wf.fix step
  have hg_mem : ∀ ι : WallaceIdx, (e ι).2.1 < (g ι).1 ∧
      g ι ∉ Set.range (fun ι' : {ι' : WallaceIdx // ι' < ι} ↦ g ι'.1) := fun ι ↦ by
    have heq : g ι = step ι (fun ι' _ ↦ g ι') := wf.fix_eq step ι
    have hmem : step ι (fun ι' _ ↦ g ι') ∈
        {α : WallaceIdxGe | (e ι).2.1 < α.1} \
          Set.range (fun ι' : {ι' : WallaceIdx // ι' < ι} ↦ g ι'.1) :=
      Set.Nonempty.some_mem _
    exact heq ▸ hmem
  have hg_inj : Function.Injective g := by
    intro ι₁ ι₂ h
    rcases lt_trichotomy ι₁ ι₂ with hlt | rfl | hgt
    · exact absurd ⟨⟨ι₁, hlt⟩, h⟩ (hg_mem ι₂).2
    · rfl
    · exact absurd ⟨⟨ι₂, hgt⟩, h.symm⟩ (hg_mem ι₁).2
  let A_full : WallaceIdxGe → Set WallaceIdx :=
    fun ξ ↦ Set.range (fun q : WallaceIdx × WallaceIdx ↦ (g (e.symm (ξ, q))).1)
  refine ⟨A_full, ?_, ?_, ?_⟩
  · rintro ξ _ ⟨q, rfl⟩
    exact (g (e.symm (ξ, q))).2
  · intro ξ₁ ξ₂ hne
    change Disjoint (A_full ξ₁) (A_full ξ₂)
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, rfl⟩ ⟨q₂, hq⟩
    have heq : e.symm (ξ₁, q₁) = e.symm (ξ₂, q₂) := hg_inj (Subtype.ext hq.symm)
    exact hne (congrArg Prod.fst (e.symm.injective heq))
  · intro ξ δ
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_wallaceIdx) ?_
    rw [← mk_wallaceIdx]
    let ι : WallaceIdx → {α ∈ A_full ξ | δ < α} := fun γ ↦
      ⟨(g (e.symm (ξ, δ, γ))).1, ⟨(δ, γ), rfl⟩, by
        have hlt := (hg_mem (e.symm (ξ, δ, γ))).1
        simpa only [Equiv.apply_symm_apply] using hlt⟩
    have hinj : Function.Injective ι := fun γ₁ γ₂ h ↦ by
      have hval : (g (e.symm (ξ, δ, γ₁))).1 = (g (e.symm (ξ, δ, γ₂))).1 :=
        congrArg (fun z : {α ∈ A_full ξ | δ < α} ↦ z.1) h
      have heq := e.symm.injective (hg_inj (Subtype.ext hval))
      exact congrArg (fun p : WallaceIdxGe × WallaceIdx × WallaceIdx ↦ p.2.2) heq
    exact Cardinal.mk_le_of_injective hinj

private lemma linearIndependent_F_B_I
    {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {F : Finset (ℕ → ℚ)} (hF : F ∈ wallaceStronglyIndepFamily)
    {B : Set (ℕ → suppSubmodule ({zeroWallaceIdx}ᶜ : Set WallaceIdx))}
    (hB_li : LinearIndependent ℚ
      (Sum.elim (fun b : B ↦ ((fun n ↦ (b.1 n).1) :
          Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))
        (fun μ : WallaceIdx ↦ (constSeq (chi μ) : Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ))))) :
    LinearIndependent ℚ
      (Sum.elim
        (fun f : F ↦ ((fun n ↦ f.1 n • chi zeroWallaceIdx) :
          Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))
        (Sum.elim
          (fun b : B ↦ ((fun n ↦ (b.1 n).1) :
            Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))
          (fun μ : WallaceIdx ↦
            (constSeq (chi μ) : Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ))))) := by
  classical
  let seq : (F ⊕ (B ⊕ WallaceIdx)) → ℕ → (WallaceIdx →₀ ℚ) :=
    Sum.elim (fun f n ↦ f.1 n • chi zeroWallaceIdx)
      (Sum.elim (fun b n ↦ (b.1 n).1) (fun μ ↦ constSeq (chi μ)))
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  have hmk0 : ((∑ x ∈ s, c x • seq x : ℕ → (WallaceIdx →₀ ℚ)) :
      Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)) = 0 := by
    rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum, ← hc]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]
    rcases x with f | (b | μ) <;> rfl
  let Z : Set ℕ := {n : ℕ | (∑ x ∈ s, c x • seq x) n = 0}
  have hZ_mem : Z ∈ (p : Filter ℕ) :=
    Filter.Germ.coe_eq.mp (hmk0.trans (Filter.Germ.coe_zero (l := (p : Filter ℕ))).symm)
  have hli_unit := linearIndependent_ultrapower_of_mem_wallaceStronglyIndepFamily hp.isFree hF ()
  let seqU : (F ⊕ Unit) → ℕ → (Unit →₀ ℚ) :=
    Sum.elim (fun f n ↦ f.1 n • chi ()) (fun _ ↦ constSeq (chi ()))
  let ιU : (F ⊕ Unit) → (F ⊕ (B ⊕ WallaceIdx)) :=
    Sum.elim Sum.inl (fun _ ↦ Sum.inr (Sum.inr zeroWallaceIdx))
  let cU : (F ⊕ Unit) → ℚ := fun u ↦ if ιU u ∈ s then c (ιU u) else 0
  have hZ_sub : ∀ n ∈ Z, (∑ u : F ⊕ Unit, cU u • seqU u) n = 0 := by
    intro n hn
    refine Finsupp.ext fun u_unit ↦ ?_
    rcases u_unit with ⟨⟩
    have h0 := DFunLike.congr_fun hn zeroWallaceIdx
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_apply', Finsupp.smul_apply,
      smul_eq_mul, Finsupp.zero_apply] at h0 ⊢
    have hcalc : (∑ u : F ⊕ Unit, cU u * seqU u n ()) = ∑ x ∈ s, c x * seq x n zeroWallaceIdx := by
      have hι_inj : Function.Injective ιU := by
        rintro (f₁ | ⟨⟩) (f₂ | ⟨⟩) h
        · simp only [ιU, Sum.elim_inl, Sum.inl.injEq] at h
          exact congrArg Sum.inl h
        · simp only [ιU, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at h
        · simp only [ιU, Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at h
        · rfl
      calc ∑ u : F ⊕ Unit, cU u * seqU u n ()
          = ∑ u : F ⊕ Unit, (if ιU u ∈ s then c (ιU u) * seq (ιU u) n zeroWallaceIdx else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rcases u with f | ⟨⟩
            · dsimp only [cU, ιU, seq, seqU, Sum.elim_inl]
              by_cases hs : Sum.inl f ∈ s <;> simp [hs, chi_apply_self]
            · dsimp only [cU, ιU, seq, seqU, Sum.elim_inr, constSeq_apply]
              by_cases hs : Sum.inr (Sum.inr zeroWallaceIdx) ∈ s <;> simp [hs, chi_apply_self]
        _ = ∑ x ∈ Finset.univ.image ιU,
              (if x ∈ s then c x * seq x n zeroWallaceIdx else 0) :=
            (Finset.sum_image (f := fun x ↦ if x ∈ s then c x * seq x n zeroWallaceIdx else 0)
              fun _ _ _ _ h ↦ hι_inj h).symm
        _ = ∑ x ∈ Finset.univ.image ιU ∩ s, c x * seq x n zeroWallaceIdx :=
            Finset.sum_ite_mem _ _ _
        _ = ∑ x ∈ s, c x * seq x n zeroWallaceIdx := by
            refine Finset.sum_subset Finset.inter_subset_right fun x hxs hnot ↦ ?_
            have hnot_img : x ∉ Finset.univ.image ιU :=
              fun himg ↦ hnot (Finset.mem_inter.mpr ⟨himg, hxs⟩)
            rcases x with f | (b | μ)
            · exact absurd (Finset.mem_image.mpr ⟨Sum.inl f, Finset.mem_univ _, rfl⟩) hnot_img
            · have hzero : (b.1 n).1 zeroWallaceIdx = 0 := by
                refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
                exact (mem_suppSubmodule_iff.mp (b.1 n).2 hmem) rfl
              simp [seq, hzero]
            · have hne : μ ≠ zeroWallaceIdx := by
                rintro rfl
                exact hnot_img (Finset.mem_image.mpr ⟨Sum.inr (), Finset.mem_univ _, rfl⟩)
              simp [seq, constSeq_apply, chi_apply_of_ne hne]
    exact hcalc.trans h0
  have hcU_sum : ∑ u ∈ (Finset.univ : Finset (F ⊕ Unit)),
      cU u • Sum.elim (fun f : F ↦ ((fun n ↦ f.1 n • chi ()) :
          Filter.Germ (p : Filter ℕ) (Unit →₀ ℚ)))
        (fun _ : Unit ↦ (constSeq (chi ()) : Filter.Germ (p : Filter ℕ) (Unit →₀ ℚ))) u = 0 := by
    have h1 : ∑ u ∈ (Finset.univ : Finset (F ⊕ Unit)),
        cU u • Sum.elim (fun f : F ↦ ((fun n ↦ f.1 n • chi ()) :
            Filter.Germ (p : Filter ℕ) (Unit →₀ ℚ)))
          (fun _ : Unit ↦ (constSeq (chi ()) : Filter.Germ (p : Filter ℕ) (Unit →₀ ℚ))) u =
        ((∑ u : F ⊕ Unit, cU u • seqU u : ℕ → (Unit →₀ ℚ)) :
          Filter.Germ (p : Filter ℕ) (Unit →₀ ℚ)) := by
      rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Filter.Germ.coe_coeAddHom, Filter.Germ.coe_smul]
      rcases u with f | ⟨⟩ <;> rfl
    rw [h1, ← Filter.Germ.coe_zero (l := (p : Filter ℕ)), Filter.Germ.coe_eq]
    exact Filter.mem_of_superset hZ_mem hZ_sub
  have hcU_zero : ∀ u : F ⊕ Unit, cU u = 0 := fun u ↦
    (linearIndependent_iff'.mp hli_unit) Finset.univ cU hcU_sum u (Finset.mem_univ u)
  have hcF : ∀ f : F, Sum.inl f ∈ s → c (Sum.inl f) = 0 := fun f hf ↦ by
    have h := hcU_zero (Sum.inl f)
    simpa only [cU, ιU, Sum.elim_inl, hf, ↓reduceIte] using h
  rcases i₀ with f₀ | z₀
  · exact hcF f₀ hi₀
  · let sR : Finset (B ⊕ WallaceIdx) := s.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
    have hsumR : ∑ z ∈ sR, c (Sum.inr z) •
        (Sum.elim (fun b : B ↦ ((fun n ↦ (b.1 n).1) :
            Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))
          (fun μ : WallaceIdx ↦
            (constSeq (chi μ) : Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))) z = 0 := by
      rw [← hc]
      refine Finset.sum_preimage Sum.inr s (fun _ _ _ _ h ↦ Sum.inr.inj h)
        (fun x ↦ c x • Sum.elim
          (fun f : F ↦ ((fun n ↦ f.1 n • chi zeroWallaceIdx) :
            Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))
          (Sum.elim (fun b : B ↦ ((fun n ↦ (b.1 n).1) :
              Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))
            (fun μ : WallaceIdx ↦
              (constSeq (chi μ) : Filter.Germ (p : Filter ℕ) (WallaceIdx →₀ ℚ)))) x) ?_
      intro x hxs hnot
      rcases x with f | z
      · simp only [Sum.elim_inl, hcF f hxs, zero_smul]
      · exact absurd ⟨z, rfl⟩ hnot
    exact (linearIndependent_iff'.mp hB_li) sR (fun z ↦ c (Sum.inr z)) hsumR z₀
      (Finset.mem_preimage.mpr hi₀)

private lemma exists_injection_B_above_delta
    {A_rem : Set WallaceIdx}
    (hA_rem : ∀ δ : WallaceIdx,
      #{α ∈ A_rem | δ < α} = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}))
    {B : Type 1} (hB_card : #B ≤ Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}))
    (bnd : B → WallaceIdx) :
    ∃ h : B ↪ A_rem, ∀ b : B, bnd b < (h b).1 := by
  classical
  let C : Cardinal.{1} := Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0})
  have hB_le : Cardinal.lift.{1, 1} #B ≤ Cardinal.lift.{1, 1} #WallaceIdx := by
    simpa only [Cardinal.lift_id] using hB_card.trans_eq mk_wallaceIdx.symm
  obtain ⟨ιB⟩ := Cardinal.lift_mk_le'.mp hB_le
  let R : Set WallaceIdx := Set.range ιB
  let eR : B ≃ R := Equiv.ofInjective ιB ιB.injective
  let wf : WellFounded (fun r₁ r₂ : R ↦ r₁.1 < r₂.1) :=
    InvImage.wf (fun r : R ↦ r.1.1) (wellFounded_lt (α := Ordinal.{0}))
  let step : ∀ r : R, (∀ r' : R, r'.1 < r.1 → A_rem) → A_rem := fun r prev ↦
    let δ : WallaceIdx := bnd (eR.symm r)
    let good : Set A_rem := {α : A_rem | δ < α.1}
    let used : Set A_rem := Set.range (fun r' : {r' : R // r'.1 < r.1} ↦ prev r'.1 r'.2)
    have hne : (good \ used).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hgood : #good = C := by
        let eG : good ≃ {α ∈ A_rem | δ < α} :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Cardinal.mk_congr eG]
        exact hA_rem δ
      have hused : #used < C := by
        let ιU : {r' : R // r'.1 < r.1} → {i : WallaceIdx // i < r.1} :=
          fun r' ↦ ⟨r'.1.1, r'.2⟩
        have hinj : Function.Injective ιU := fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : {i : WallaceIdx // i < r.1} ↦ z.1) h))
        exact Cardinal.mk_range_le.trans_lt
          ((Cardinal.mk_le_of_injective hinj).trans_lt (mk_subtype_lt_lift_of_lt_ord r.1))
      exact hused.not_ge (hgood ▸ Cardinal.mk_le_mk_of_subset hempty)
    hne.some
  let g : R → A_rem := wf.fix step
  have hg_mem : ∀ r : R, bnd (eR.symm r) < (g r).1 ∧
      g r ∉ Set.range (fun r' : {r' : R // r'.1 < r.1} ↦ g r'.1) := fun r ↦ by
    have heq : g r = step r (fun r' _ ↦ g r') := wf.fix_eq step r
    have hmem : step r (fun r' _ ↦ g r') ∈
        {α : A_rem | bnd (eR.symm r) < α.1} \
          Set.range (fun r' : {r' : R // r'.1 < r.1} ↦ g r'.1) :=
      Set.Nonempty.some_mem _
    exact heq ▸ hmem
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ h
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
    · exact absurd ⟨⟨r₁, hlt⟩, h⟩ (hg_mem r₂).2
    · exact Subtype.ext heq
    · exact absurd ⟨⟨r₂, hgt⟩, h.symm⟩ (hg_mem r₁).2
  refine ⟨⟨fun b ↦ g (eR b), hg_inj.comp eR.injective⟩, fun b ↦ ?_⟩
  have hlt := (hg_mem (eR b)).1
  rw [Equiv.symm_apply_apply] at hlt
  exact hlt

private lemma tendsto_finset_sum_nhds {α M ι : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end LemmaW3Helpers

section MainResults

/-- Lemma 5.2 (`\label{LemaW3}`, over the strong monotone family $\mathcal{H}^*$): given any
enumeration $(F_\xi)_{\omega \le \xi < \mathfrak{c}}$ in `wallaceStronglyIndepFamily` and any
family $(p_\xi)_{\omega \le \xi < \mathfrak{c}}$ of pairwise Rudin--Keisler incomparable
selective ultrafilters on $\mathbb{N}$, there exists a Hausdorff topological group topology $\tau$
on $\mathbb{Q}^{(\mathfrak{c})}$ such that for every $\xi \in [\omega, \mathfrak{c})$,
$\mathbb{Q}^{(\mathfrak{c} \setminus \{0\})}$ is $p_\xi$-compact and for every $f \in F_\xi$
and $N > 0$, the sequence $n \mapsto N^{-1} f(n) \chi_0$ converges along $p_\xi$ to an element of
$\mathbb{Q}^{(\mathfrak{c} \setminus \{0\})}$. -/
theorem lema_w3
    (F_enum : {ξ : {θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} //
        Ordinal.omega0 ≤ ξ.1} → wallaceStronglyIndepFamily)
    {p : {ξ : {θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} //
        Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ}
    (hp_sel : ∀ ξ, (p ξ).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p) :
    ∃ τ : TopologicalSpace
        ({θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} →₀ ℚ),
      @T2Space ({θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} →₀ ℚ) τ ∧
      @IsTopologicalAddGroup
        ({θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} →₀ ℚ) τ _ ∧
      ∀ ξ,
        @IsPCompact ({θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} →₀ ℚ)
          τ (p ξ)
          (suppSubmodule
            ({⟨0, Cardinal.ord_pos.mpr
              (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum)⟩}ᶜ :
              Set {θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord}) :
            Set ({θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord} →₀ ℚ)) ∧
        ∀ (f : ℕ → ℚ), f ∈ (F_enum ξ).1 → ∀ (N : ℕ), 0 < N →
          ∃ y ∈ suppSubmodule
            ({⟨0, Cardinal.ord_pos.mpr
              (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum)⟩}ᶜ :
              Set {θ : Ordinal.{0} // θ < (Cardinal.continuum : Cardinal.{0}).ord}),
            Filter.Tendsto
              (fun n ↦ (((N : ℚ)⁻¹ * f n) •
                chi ⟨0, Cardinal.ord_pos.mpr
                  (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum)⟩))
              (p ξ : Filter ℕ) (@nhds _ τ y) := by
  classical
  let I : Type 1 := WallaceIdx
  let I_ge : Type 1 := WallaceIdxGe
  let zeroI : I := zeroWallaceIdx
  let I₀ : Set I := {zeroI}ᶜ
  let Seq₀ : Type 1 := ℕ → suppSubmodule I₀
  let C : Cardinal.{1} := Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0})
  have hC_inf : (ℵ₀ : Cardinal.{1}) ≤ C :=
    Cardinal.aleph0_le_lift.mpr Cardinal.aleph0_lt_continuum.le
  obtain ⟨A_full, hA_full_ge, hA_full_disj, hA_full_cof⟩ := exists_cofinal_disjoint_A_full
  have hF_emb : ∀ ξ : I_ge, ∃ φ : (F_enum ξ).1 ↪ A_full ξ, True := by
    intro ξ
    have hcard_F : Cardinal.lift.{1, 0} #((F_enum ξ).1 : Finset (ℕ → ℚ)) < C := by
      have hlt : Cardinal.lift.{1, 0} #((F_enum ξ).1 : Finset (ℕ → ℚ)) < (ℵ₀ : Cardinal.{1}) := by
        rw [← Cardinal.lift_aleph0.{1, 0}]
        exact Cardinal.lift_lt.mpr (Cardinal.finset_card_lt_aleph0 _)
      exact hlt.trans_le hC_inf
    have hcard_A : #(A_full ξ) = C := by
      refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_wallaceIdx) ?_
      dsimp only [C]
      rw [← hA_full_cof ξ zeroI]
      exact Cardinal.mk_le_of_injective (f := fun α : {α ∈ A_full ξ | zeroI < α} ↦
        (⟨α.1, α.2.1⟩ : A_full ξ))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun z : A_full ξ ↦ z.1) h))
    have hle : Cardinal.lift.{1, 0} #((F_enum ξ).1 : Finset (ℕ → ℚ)) ≤
        Cardinal.lift.{0, 1} #(A_full ξ) := by
      rw [Cardinal.lift_id', hcard_A]
      exact hcard_F.le
    exact ⟨(Cardinal.lift_mk_le'.mp hle).some, trivial⟩
  choose α_F _ using hF_emb
  let A_F : I_ge → Set I := fun ξ ↦ Set.range (fun f : (F_enum ξ).1 ↦ (α_F ξ f).1)
  let A_rem : I_ge → Set I := fun ξ ↦ A_full ξ \ A_F ξ
  have hA_rem_cof : ∀ (ξ : I_ge) (δ : I), #{α ∈ A_rem ξ | δ < α} = C := by
    intro ξ δ
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq mk_wallaceIdx) ?_
    let S₁ : Set I := {α ∈ A_full ξ | δ < α}
    let S₂ : Set I := {α ∈ A_rem ξ | δ < α}
    have hS₁_eq : #S₁ = C := hA_full_cof ξ δ
    have hAF_lt : #(A_F ξ) < C := by
      have h1 : #(A_F ξ) ≤ Cardinal.lift.{1, 0} #((F_enum ξ).1 : Finset (ℕ → ℚ)) := by
        simpa only [Cardinal.lift_id'] using
          (Cardinal.mk_range_le_lift (f := fun f : (F_enum ξ).1 ↦ (α_F ξ f).1))
      have h2 : Cardinal.lift.{1, 0} #((F_enum ξ).1 : Finset (ℕ → ℚ)) < (ℵ₀ : Cardinal.{1}) := by
        rw [← Cardinal.lift_aleph0.{1, 0}]
        exact Cardinal.lift_lt.mpr (Cardinal.finset_card_lt_aleph0 _)
      exact h1.trans_lt (h2.trans_le hC_inf)
    have hsub : S₁ ⊆ S₂ ∪ A_F ξ := by
      intro α ⟨hα_full, hδα⟩
      by_cases hα_F : α ∈ A_F ξ
      · exact Or.inr hα_F
      · exact Or.inl ⟨⟨hα_full, hα_F⟩, hδα⟩
    by_contra! hlt
    have hmax_lt : max #S₂ #(A_F ξ) < C := max_lt hlt hAF_lt
    have hle : C ≤ max #S₂ #(A_F ξ) := by
      have hcard_sub : #S₁ ≤ #(S₂ ∪ A_F ξ : Set I) := Cardinal.mk_le_mk_of_subset hsub
      have hcard_union : #(S₂ ∪ A_F ξ : Set I) ≤ #S₂ + #(A_F ξ) := Cardinal.mk_union_le _ _
      rcases lt_or_ge (max #S₂ #(A_F ξ)) (ℵ₀ : Cardinal.{1}) with hfin | hinf
      · have hsum_fin : #S₂ + #(A_F ξ) < ℵ₀ :=
          Cardinal.add_lt_aleph0 ((le_max_left _ _).trans_lt hfin)
            ((le_max_right _ _).trans_lt hfin)
        exact ((hS₁_eq ▸ hcard_sub).trans hcard_union |>.trans_lt hsum_fin).not_ge hC_inf |>.elim
      · calc C = #S₁ := hS₁_eq.symm
          _ ≤ #S₂ + #(A_F ξ) := hcard_sub.trans hcard_union
          _ ≤ max #S₂ #(A_F ξ) + max #S₂ #(A_F ξ) :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = max #S₂ #(A_F ξ) := Cardinal.add_eq_self hinf
    exact hmax_lt.not_ge hle
  let g_seq : Seq₀ → ℕ → (I →₀ ℚ) := fun s n ↦ (s n).1
  have hg_supp : ∀ (s : Seq₀) (n : ℕ), ((g_seq s n).support : Set I) ⊆ I₀ :=
    fun s n θ hθ ↦ mem_suppSubmodule_iff.mp (s n).2 hθ
  have hbasis : ∀ ξ : I_ge, ∃ B : Set Seq₀,
      LinearIndependent ℚ
        (Sum.elim (fun b : B ↦ (g_seq b.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (fun μ : I₀ ↦ (constSeq (chi μ.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) ∧
      Submodule.span ℚ
          (Set.range (Sum.elim (fun b : B ↦ (g_seq b.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun μ : I₀ ↦ (constSeq (chi μ.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))))) =
        Submodule.span ℚ
          (Set.range (fun s : Seq₀ ↦ (g_seq s : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))) ∪
            Set.range (fun μ : I₀ ↦
              (constSeq (chi μ.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) ∧
      LinearIndependent ℚ
        (Sum.elim (fun b : B ↦ (g_seq b.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (fun μ : I ↦ (constSeq (chi μ) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) :=
    fun ξ ↦ exists_basis_extension_ultrapower_of_support (p ξ) hg_supp
  choose B_ξ hB_li_I₀ hB_span hB_li_all using hbasis
  choose bnd_seq hbnd_seq using exists_support_bound_seq_of_suppSubmodule I₀
  have hB_emb : ∀ ξ : I_ge, ∃ h : B_ξ ξ ↪ A_rem ξ, ∀ b : B_ξ ξ, bnd_seq b.1 < (h b).1 := by
    intro ξ
    have hB_le : #(B_ξ ξ) ≤ C := (Cardinal.mk_subtype_le _).trans (mk_seq_suppSubmodule_le I₀)
    exact exists_injection_B_above_delta (hA_rem_cof ξ) hB_le (fun b ↦ bnd_seq b.1)
  choose h_ξ hh_ξ using hB_emb
  let A : I_ge → Set I := fun ξ ↦ A_F ξ ∪ Set.range (fun b : B_ξ ξ ↦ (h_ξ ξ b).1)
  have hA_sub_full : ∀ ξ : I_ge, A ξ ⊆ A_full ξ := by
    rintro ξ α (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact (α_F ξ f).2
    · exact (h_ξ ξ b).2.1
  have hA_ge : ∀ ξ : I_ge, ∀ β ∈ A ξ, Ordinal.omega0 ≤ β.1 :=
    fun ξ β hβ ↦ hA_full_ge ξ β (hA_sub_full ξ hβ)
  have hA_disj : Pairwise (Disjoint on A) :=
    fun ξ₁ ξ₂ hne ↦ (hA_full_disj hne).mono (hA_sub_full ξ₁) (hA_sub_full ξ₂)
  let f : I_ge → ℕ → (I →₀ ℚ) := fun β ↦
    if hFβ : ∃ ξ : I_ge, β.1 ∈ A_F ξ then
      fun n ↦ hFβ.choose_spec.choose.1 n • chi zeroI
    else if hBβ : ∃ ξ : I_ge, β.1 ∈ Set.range (fun b : B_ξ ξ ↦ (h_ξ ξ b).1) then
      fun n ↦ (hBβ.choose_spec.choose.1 n).1
    else
      0
  have auxF : ∀ (ξ₁ ξ₂ : I_ge), ξ₁ = ξ₂ → ∀ (g₁ : (F_enum ξ₁).1) (g₂ : (F_enum ξ₂).1),
      (α_F ξ₁ g₁).1 = (α_F ξ₂ g₂).1 → g₁.1 = g₂.1 := by
    rintro ξ₁ _ rfl g₁ g₂ hval
    exact congrArg Subtype.val ((α_F ξ₁).injective (Subtype.ext hval))
  have auxB : ∀ (ξ₁ ξ₂ : I_ge), ξ₁ = ξ₂ → ∀ (b₁ : B_ξ ξ₁) (b₂ : B_ξ ξ₂),
      (h_ξ ξ₁ b₁).1 = (h_ξ ξ₂ b₂).1 → b₁.1 = b₂.1 := by
    rintro ξ₁ _ rfl b₁ b₂ hval
    exact congrArg Subtype.val ((h_ξ ξ₁).injective (Subtype.ext hval))
  have hf_at_F : ∀ (ξ : I_ge) (g₀ : (F_enum ξ).1),
      f ⟨(α_F ξ g₀).1, hA_ge ξ _ (Or.inl ⟨g₀, rfl⟩)⟩ = fun n ↦ g₀.1 n • chi zeroI := by
    intro ξ g₀
    have hex : ∃ ξ' : I_ge, (α_F ξ g₀).1 ∈ A_F ξ' := ⟨ξ, g₀, rfl⟩
    have hξ_eq : hex.choose = ξ := by
      by_contra hne
      have h1 : (α_F ξ g₀).1 ∈ A_full hex.choose := hA_sub_full hex.choose (Or.inl hex.choose_spec)
      have h2 : (α_F ξ g₀).1 ∈ A_full ξ := (α_F ξ g₀).2
      exact Set.disjoint_left.mp (hA_full_disj hne) h1 h2
    have hmem : (α_F ξ g₀).1 ∈ A_F hex.choose := hex.choose_spec
    have hg_eq : hmem.choose.1 = g₀.1 :=
      auxF hex.choose ξ hξ_eq hmem.choose g₀ hmem.choose_spec
    change (if hFβ : ∃ ξ', (α_F ξ g₀).1 ∈ A_F ξ' then _ else _) = _
    rw [dite_eq_left hex, hg_eq]
  have hf_at_B : ∀ (ξ : I_ge) (b : B_ξ ξ),
      f ⟨(h_ξ ξ b).1, hA_ge ξ _ (Or.inr ⟨b, rfl⟩)⟩ = fun n ↦ (b.1 n).1 := by
    intro ξ b
    have hnotF : ¬ ∃ ξ' : I_ge, (h_ξ ξ b).1 ∈ A_F ξ' := by
      rintro ⟨ξ', hmemF⟩
      have hξ_eq : ξ' = ξ := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_full_disj hne)
          (hA_sub_full ξ' (Or.inl hmemF)) (h_ξ ξ b).2.1
      rw [hξ_eq] at hmemF
      exact (h_ξ ξ b).2.2 hmemF
    have hexB : ∃ ξ' : I_ge, (h_ξ ξ b).1 ∈ Set.range (fun b' : B_ξ ξ' ↦ (h_ξ ξ' b').1) :=
      ⟨ξ, b, rfl⟩
    have hξ_eq : hexB.choose = ξ := by
      by_contra hne
      exact Set.disjoint_left.mp (hA_full_disj hne)
        (hA_sub_full hexB.choose (Or.inr hexB.choose_spec)) (h_ξ ξ b).2.1
    have hmemB : (h_ξ ξ b).1 ∈ Set.range (fun b' : B_ξ hexB.choose ↦ (h_ξ hexB.choose b').1) :=
      hexB.choose_spec
    have hb_eq : hmemB.choose.1 = b.1 :=
      auxB hexB.choose ξ hξ_eq hmemB.choose b hmemB.choose_spec
    change (if hFβ : ∃ ξ', (h_ξ ξ b).1 ∈ A_F ξ' then _ else
      if hBβ : ∃ ξ', (h_ξ ξ b).1 ∈ Set.range (fun b' : B_ξ ξ' ↦ (h_ξ ξ' b').1) then _ else 0) = _
    rw [dite_eq_right hnotF, dite_eq_left hexB]
    funext n
    rw [hb_eq]
  have hf_supp : ∀ (β : I_ge) (n : ℕ) (θ : I), θ ∈ (f β n).support → θ.1 < β.1.1 := by
    intro β n θ hθ
    dsimp only [f] at hθ
    by_cases hFβ : ∃ ξ, β.1 ∈ A_F ξ
    · rw [dite_eq_left hFβ] at hθ
      have hθ0 : θ = zeroI := by
        have hsub := Finsupp.support_smul (b := hFβ.choose_spec.choose.1 n) (g := chi zeroI) hθ
        rwa [support_chi, Finset.mem_singleton] at hsub
      rw [hθ0]
      exact Ordinal.omega0_pos.trans_le β.2
    · rw [dite_eq_right hFβ] at hθ
      by_cases hBβ : ∃ ξ, β.1 ∈ Set.range (fun b : B_ξ ξ ↦ (h_ξ ξ b).1)
      · rw [dite_eq_left hBβ] at hθ
        have hlt_bnd := hbnd_seq hBβ.choose_spec.choose.1 n θ hθ
        have hlt_h := hh_ξ hBβ.choose hBβ.choose_spec.choose
        have hval_eq : (h_ξ hBβ.choose hBβ.choose_spec.choose).1 = β.1 :=
          hBβ.choose_spec.choose_spec
        rw [hval_eq] at hlt_h
        exact hlt_bnd.trans hlt_h
      · rw [dite_eq_right hBβ] at hθ
        simp at hθ
  have hA_LI : ∀ ξ : I_ge, LinearIndependent ℚ
      (Sum.elim
        (fun β : A ξ ↦ (f ⟨β.1, hA_ge ξ β.1 β.2⟩ : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
        (fun μ : I ↦ (constSeq (chi μ) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) := by
    intro ξ
    have hli_tri := linearIndependent_F_B_I (hp_sel ξ) (F_enum ξ).2 (hB_li_all ξ)
    let ψ : A ξ → (F_enum ξ).1 ⊕ B_ξ ξ := fun β ↦
      if hFβ : β.1 ∈ A_F ξ then Sum.inl hFβ.choose
      else Sum.inr (Or.resolve_left β.2 hFβ).choose
    have hψ_inj : Function.Injective ψ := by
      intro β₁ β₂ hEq
      by_cases h₁ : β₁.1 ∈ A_F ξ <;> by_cases h₂ : β₂.1 ∈ A_F ξ
      · simp only [ψ, dite_eq_left h₁, dite_eq_left h₂, Sum.inl.injEq] at hEq
        exact Subtype.ext (h₁.choose_spec.symm.trans
          ((congrArg (fun x : (F_enum ξ).1 ↦ (α_F ξ x).1) hEq).trans h₂.choose_spec))
      · simp [ψ, h₁, h₂] at hEq
      · simp [ψ, h₁, h₂] at hEq
      · simp only [ψ, dite_eq_right h₁, dite_eq_right h₂, Sum.inr.injEq] at hEq
        have hb₁ := (Or.resolve_left β₁.2 h₁).choose_spec
        have hb₂ := (Or.resolve_left β₂.2 h₂).choose_spec
        exact Subtype.ext (hb₁.symm.trans
          ((congrArg (fun b : B_ξ ξ ↦ (h_ξ ξ b).1) hEq).trans hb₂))
    let ι : A ξ ⊕ I → (F_enum ξ).1 ⊕ (B_ξ ξ ⊕ I) := fun x ↦
      match x with
      | Sum.inl β => match ψ β with
        | Sum.inl g₀ => Sum.inl g₀
        | Sum.inr b => Sum.inr (Sum.inl b)
      | Sum.inr μ => Sum.inr (Sum.inr μ)
    have hι_inj : Function.Injective ι := by
      rintro (β₁ | μ₁) (β₂ | μ₂) h
      · cases hψ₁ : ψ β₁ with
        | inl g₁ =>
          cases hψ₂ : ψ β₂ with
          | inl g₂ =>
            have hg : g₁ = g₂ := by simpa [ι, hψ₁, hψ₂] using h
            exact congrArg Sum.inl (hψ_inj (hψ₁.trans (hg ▸ hψ₂.symm)))
          | inr b₂ => simp [ι, hψ₁, hψ₂] at h
        | inr b₁ =>
          cases hψ₂ : ψ β₂ with
          | inl g₂ => simp [ι, hψ₁, hψ₂] at h
          | inr b₂ =>
            have hb : b₁ = b₂ := by simpa [ι, hψ₁, hψ₂] using h
            exact congrArg Sum.inl (hψ_inj (hψ₁.trans (hb ▸ hψ₂.symm)))
      · cases hψ₁ : ψ β₁ <;> simp [ι, hψ₁] at h
      · cases hψ₂ : ψ β₂ <;> simp [ι, hψ₂] at h
      · exact congrArg Sum.inr (by simpa [ι] using h)
    have hcomp :
        Sum.elim
          (fun β : A ξ ↦ (f ⟨β.1, hA_ge ξ β.1 β.2⟩ : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (fun μ : I ↦ (constSeq (chi μ) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))) =
        (Sum.elim
          (fun g₀ : (F_enum ξ).1 ↦
            ((fun n ↦ g₀.1 n • chi zeroI) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
          (Sum.elim
            (fun b : B_ξ ξ ↦
              ((fun n ↦ (b.1 n).1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun μ : I ↦ (constSeq (chi μ) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ))))) ∘ ι := by
      funext x
      rcases x with β | μ
      · by_cases hFβ : β.1 ∈ A_F ξ
        · have hβ_eq : (⟨β.1, hA_ge ξ β.1 β.2⟩ : I_ge) =
              ⟨(α_F ξ hFβ.choose).1, hA_ge ξ _ (Or.inl ⟨hFβ.choose, rfl⟩)⟩ :=
            Subtype.ext hFβ.choose_spec.symm
          simp only [Function.comp_apply, ι, ψ, dite_eq_left hFβ, Sum.elim_inl]
          rw [hβ_eq, hf_at_F]
        · have hBβ := Or.resolve_left β.2 hFβ
          have hβ_eq : (⟨β.1, hA_ge ξ β.1 β.2⟩ : I_ge) =
              ⟨(h_ξ ξ hBβ.choose).1, hA_ge ξ _ (Or.inr ⟨hBβ.choose, rfl⟩)⟩ :=
            Subtype.ext hBβ.choose_spec.symm
          simp only [Function.comp_apply, ι, ψ, dite_eq_right hFβ, Sum.elim_inl, Sum.elim_inr]
          rw [hβ_eq, hf_at_B]
      · rfl
    rw [hcomp]
    exact hli_tri.comp ι hι_inj
  have hex_hom : ∀ d : {d : I →₀ ℚ // d ≠ 0},
      ∃ φ : (I →₀ ℚ) →+ UnitAddCircle,
        φ d.1 ≠ 0 ∧
        ∀ (ξ : I_ge) (β : I) (hβ : β ∈ A ξ) (N : ℕ), 0 < N →
          Filter.Tendsto
            (fun n ↦ φ (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβ⟩ n))
            (p ξ : Filter ℕ)
            (𝓝 (φ (((N : ℚ)⁻¹) • chi β))) := fun d ↦
    transfinite_hom_nonzero (Cardinal.continuum : Cardinal.{0})
      Cardinal.aleph0_lt_continuum.le hp_sel hp_inc f hf_supp A hA_ge hA_disj hA_LI d.2
  choose H hH_ne hH_lim using hex_hom
  let τ : TopologicalSpace (I →₀ ℚ) := inducedTorusTopology H
  have hsep : ∀ d : I →₀ ℚ, d ≠ 0 → ∃ i : {d : I →₀ ℚ // d ≠ 0}, H i d ≠ 0 :=
    fun d hd ↦ ⟨⟨d, hd⟩, hH_ne ⟨d, hd⟩⟩
  have hτ_t2 : @T2Space (I →₀ ℚ) τ := t2Space_inducedTorusTopology hsep
  have hτ_grp : @IsTopologicalAddGroup (I →₀ ℚ) τ _ := isTopologicalAddGroup_inducedTorusTopology H
  refine ⟨τ, hτ_t2, hτ_grp, fun ξ ↦ ⟨?_, ?_⟩⟩
  · let _ : TopologicalSpace (I →₀ ℚ) := τ
    let _ : IsTopologicalAddGroup (I →₀ ℚ) := hτ_grp
    rw [isPCompact_iff]
    intro x hx
    let M : Submodule ℚ (ℕ → (I →₀ ℚ)) :=
      { carrier := {h : ℕ → (I →₀ ℚ) | ∀ n, h n ∈ suppSubmodule I₀}
        add_mem' := fun ha hb n ↦ (suppSubmodule I₀).add_mem (ha n) (hb n)
        zero_mem' := fun _ ↦ (suppSubmodule I₀).zero_mem
        smul_mem' := fun c _ ha n ↦ (suppSubmodule I₀).smul_mem c (ha n) }
    let B : Set (ℕ → (I →₀ ℚ)) :=
      Set.range (fun b : B_ξ ξ ↦ g_seq b.1) ∪ Set.range (fun μ : I₀ ↦ constSeq (chi μ.1))
    have hB_sub : ∀ h ∈ M, (h : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) ∈
        Submodule.span ℚ (Filter.Germ.ofFun (l := (p ξ : Filter ℕ)) '' B) := by
      intro h hh
      have himg : Filter.Germ.ofFun (l := (p ξ : Filter ℕ)) '' B =
          Set.range (Sum.elim
            (fun b : B_ξ ξ ↦ (g_seq b.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))
            (fun μ : I₀ ↦ (constSeq (chi μ.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)))) := by
        ext u
        simp only [B, Set.mem_image, Set.mem_union, Set.mem_range, Sum.exists, Sum.elim_inl,
          Sum.elim_inr]
        constructor
        · rintro ⟨_, ⟨b, rfl⟩ | ⟨μ, rfl⟩, rfl⟩
          · exact Or.inl ⟨b, rfl⟩
          · exact Or.inr ⟨μ, rfl⟩
        · rintro (⟨b, rfl⟩ | ⟨μ, rfl⟩)
          · exact ⟨_, Or.inl ⟨b, rfl⟩, rfl⟩
          · exact ⟨_, Or.inr ⟨μ, rfl⟩, rfl⟩
      rw [himg, hB_span ξ]
      refine Submodule.subset_span (Or.inl ⟨fun n ↦ ⟨h n, hh n⟩, rfl⟩)
    let a : ℕ → (ℕ → (I →₀ ℚ)) → (I →₀ ℚ) := fun N u ↦
      if huB : ∃ b : B_ξ ξ, g_seq b.1 = u then
        ((N : ℚ)⁻¹) • chi (h_ξ ξ huB.choose).1
      else if huI : ∃ μ : I₀, constSeq (chi μ.1) = u then
        ((N : ℚ)⁻¹) • chi huI.choose.1
      else 0
    have ha_tend : ∀ u ∈ B, ∀ N : ℕ, 0 < N →
        Filter.Tendsto (fun n ↦ ((N : ℚ)⁻¹) • u n) (p ξ : Filter ℕ) (@nhds _ τ (a N u)) := by
      intro u hu N hN
      rcases hu with ⟨b, rfl⟩ | ⟨μ, rfl⟩
      · have hex : ∃ b' : B_ξ ξ, g_seq b'.1 = g_seq b.1 := ⟨b, rfl⟩
        have hb_eq : hex.choose = b := by
          have hli_b := hB_li_all ξ
          have hmk_eq : (g_seq hex.choose.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) =
              (g_seq b.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) :=
            congrArg (Filter.Germ.ofFun (l := (p ξ : Filter ℕ))) hex.choose_spec
          exact Sum.inl.inj (hli_b.injective (a₁ := Sum.inl hex.choose) (a₂ := Sum.inl b) hmk_eq)
        have ha_eq : a N (g_seq b.1) = ((N : ℚ)⁻¹) • chi (h_ξ ξ b).1 := by
          simp only [a, dite_eq_left hex, hb_eq]
        rw [ha_eq, tendsto_inducedTorusTopology_iff]
        intro d
        have hmemA : (h_ξ ξ b).1 ∈ A ξ := Or.inr ⟨b, rfl⟩
        have hlim := hH_lim d ξ (h_ξ ξ b).1 hmemA N hN
        have hfeq : f ⟨(h_ξ ξ b).1, hA_ge ξ _ hmemA⟩ = g_seq b.1 := hf_at_B ξ b
        simpa only [hfeq] using hlim
      · by_cases hex : ∃ b' : B_ξ ξ, g_seq b'.1 = constSeq (chi μ.1)
        · exfalso
          have hli := hB_li_I₀ ξ
          have hmk_eq : (g_seq hex.choose.1 : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) =
              (constSeq (chi μ.1) : Filter.Germ (p ξ : Filter ℕ) (I →₀ ℚ)) :=
            congrArg (Filter.Germ.ofFun (l := (p ξ : Filter ℕ))) hex.choose_spec
          have hneq := hli.injective (a₁ := Sum.inl hex.choose) (a₂ := Sum.inr μ) hmk_eq
          simp at hneq
        · have hexI : ∃ μ' : I₀, constSeq (chi μ'.1) = constSeq (chi μ.1) := ⟨μ, rfl⟩
          have hμ_eq : hexI.choose = μ := by
            have hconst := congrFun hexI.choose_spec 0
            simp only [constSeq_apply] at hconst
            have heval := DFunLike.congr_fun hconst μ.1
            rw [chi_apply_self] at heval
            by_contra hne
            rw [chi_apply_of_ne (Subtype.coe_ne_coe.mpr hne)] at heval
            exact zero_ne_one heval
          have ha_eq : a N (constSeq (chi μ.1)) = ((N : ℚ)⁻¹) • chi μ.1 := by
            simp only [a, dite_eq_right hex, dite_eq_left hexI, hμ_eq]
          rw [ha_eq]
          exact tendsto_const_nhds
    obtain ⟨y, hy_mem, hy_tend⟩ := prop_plim_mem_addSubgroup_closure (p ξ)
      (AddMonoidHom.id (I →₀ ℚ)) M B hB_sub a ha_tend x hx
    have hsub_clo :
        AddSubgroup.closure {g : I →₀ ℚ | ∃ N : ℕ, 0 < N ∧ ∃ u ∈ B, g = a N u} ≤
          (suppSubmodule I₀).toAddSubgroup := by
      rw [← AddSubgroup.map_id (suppSubmodule I₀).toAddSubgroup,
        ← addSubgroup_closure_div_chi_eq (AddMonoidHom.id (I →₀ ℚ)) I₀]
      refine AddSubgroup.closure_mono ?_
      rintro _ ⟨N, hN, u, hu, rfl⟩
      by_cases hex : ∃ b : B_ξ ξ, g_seq b.1 = u
      · have hmem_full : (h_ξ ξ hex.choose).1 ∈ A_full ξ := (h_ξ ξ hex.choose).2.1
        have hne0 : (h_ξ ξ hex.choose).1 ∈ I₀ := by
          intro heq
          have h0 : (h_ξ ξ hex.choose).1.1 = 0 :=
            congrArg Subtype.val (Set.mem_singleton_iff.mp heq)
          have hge := hA_full_ge ξ _ hmem_full
          rw [h0] at hge
          exact Ordinal.omega0_pos.not_ge hge
        exact ⟨N, hN, (h_ξ ξ hex.choose).1, hne0,
          by simp only [a, dite_eq_left hex, AddMonoidHom.id_apply]⟩
      · rcases hu with ⟨b, rfl⟩ | ⟨μ, rfl⟩
        · exact absurd ⟨b, rfl⟩ hex
        · have hexI : ∃ μ' : I₀, constSeq (chi μ'.1) = constSeq (chi μ.1) := ⟨μ, rfl⟩
          exact ⟨N, hN, hexI.choose.1, hexI.choose.2,
            by simp only [a, dite_eq_right hex, dite_eq_left hexI, AddMonoidHom.id_apply]⟩
    exact ⟨y, hsub_clo hy_mem, hy_tend⟩
  · intro g₀ hg₀ N hN
    let β : I := (α_F ξ ⟨g₀, hg₀⟩).1
    have hβA : β ∈ A ξ := Or.inl ⟨⟨g₀, hg₀⟩, rfl⟩
    have hβ_ge : Ordinal.omega0 ≤ β.1 := hA_ge ξ β hβA
    have hβI₀ : β ∈ I₀ := fun heq ↦ by
      have h0 : β.1 = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp heq)
      rw [h0] at hβ_ge
      exact Ordinal.omega0_pos.not_ge hβ_ge
    refine ⟨((N : ℚ)⁻¹) • chi β, (suppSubmodule I₀).smul_mem _ (chi_mem_suppSubmodule hβI₀), ?_⟩
    rw [tendsto_inducedTorusTopology_iff]
    intro d
    have hlim := hH_lim d ξ β hβA N hN
    have hfeq : f ⟨β, hA_ge ξ β hβA⟩ = fun n ↦ g₀ n • chi zeroI := hf_at_F ξ ⟨g₀, hg₀⟩
    have hcongr : (fun n ↦ H d (((N : ℚ)⁻¹ * g₀ n) • chi zeroI)) =
        fun n ↦ H d (((N : ℚ)⁻¹) • f ⟨β, hA_ge ξ β hβA⟩ n) := by
      funext n
      rw [hfeq, mul_smul]
    change Filter.Tendsto (fun n ↦ H d (((N : ℚ)⁻¹ * g₀ n) • chi zeroI))
      (p ξ : Filter ℕ) (𝓝 (H d (((N : ℚ)⁻¹) • chi β)))
    rwa [hcongr]

private noncomputable def wallaceSubmonoid : AddSubmonoid (WallaceIdx →₀ ℚ) where
  carrier := {x : WallaceIdx →₀ ℚ | 0 ≤ x zeroWallaceIdx}
  add_mem' {a b} ha hb := by
    change 0 ≤ (a + b) zeroWallaceIdx
    rw [Finsupp.add_apply]
    exact add_nonneg ha hb
  zero_mem' := by
    change 0 ≤ (0 : WallaceIdx →₀ ℚ) zeroWallaceIdx
    simp

private lemma isCancelAdd_wallaceSubmonoid : IsCancelAdd wallaceSubmonoid where
  add_left_cancel _ _ _ h := Subtype.ext (add_left_cancel (congrArg Subtype.val h))
  add_right_cancel _ _ _ h := Subtype.ext (add_right_cancel (congrArg Subtype.val h))

private lemma wallaceSubmonoid_cube_countably_compact
    (τ : TopologicalSpace (WallaceIdx →₀ ℚ))
    (hτ_grp : @IsTopologicalAddGroup (WallaceIdx →₀ ℚ) τ _)
    (F_enum : WallaceIdxGe → wallaceStronglyIndepFamily)
    (hF_surj : Function.Surjective F_enum)
    {p' : WallaceIdxGe → Ultrafilter ℕ} (hp'_sel : ∀ ξ, (p' ξ).IsSelective)
    (hw3 : ∀ ξ,
      @IsPCompact (WallaceIdx →₀ ℚ) τ (p' ξ)
        (suppSubmodule ({zeroWallaceIdx}ᶜ : Set WallaceIdx) : Set (WallaceIdx →₀ ℚ)) ∧
      ∀ (f : ℕ → ℚ), f ∈ (F_enum ξ).1 → ∀ (N : ℕ), 0 < N →
        ∃ y ∈ suppSubmodule ({zeroWallaceIdx}ᶜ : Set WallaceIdx),
          Filter.Tendsto (fun n ↦ (((N : ℚ)⁻¹ * f n) • chi zeroWallaceIdx))
            (p' ξ : Filter ℕ) (@nhds _ τ y)) :
    @CountablyCompactSpace (Fin 3 → wallaceSubmonoid)
      (@Pi.topologicalSpace _ _ fun _ ↦ @instTopologicalSpaceSubtype _ _ τ) := by
  classical
  let _ : TopologicalSpace (WallaceIdx →₀ ℚ) := τ
  let _ : IsTopologicalAddGroup (WallaceIdx →₀ ℚ) := hτ_grp
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
  intro y _
  let I₀ : Set WallaceIdx := {zeroWallaceIdx}ᶜ
  let r : Fin 3 → ℕ → ℚ := fun i n ↦ (y n i).1 zeroWallaceIdx
  have hr : ∀ i n, 0 ≤ r i n := fun i n ↦ (y n i).2
  let g : Fin 3 → ℕ → (WallaceIdx →₀ ℚ) := fun i n ↦ (y n i).1 - r i n • chi zeroWallaceIdx
  have hg_supp : ∀ i n, g i n ∈ suppSubmodule I₀ := by
    intro i n θ hθ heq
    have h0 : g i n zeroWallaceIdx = 0 := by
      simp [g, r, chi_apply_self]
    rw [heq] at hθ
    exact Finsupp.mem_support_iff.mp hθ h0
  obtain ⟨h, F, k₀, k₁, k₂, a, b, c, hh, hF, hk₀, hk₁, hk₂, heq₀, heq₁, heq₂⟩ :=
    prop_wallace_three_seq_strong (r 0) (r 1) (r 2) (hr 0) (hr 1) (hr 2)
  obtain ⟨ξ, hξ⟩ := hF_surj ⟨F, hF⟩
  have hF_lim : ∀ (f : ℕ → ℚ) (hf : f ∈ F) (q : ℚ),
      ∃ z ∈ suppSubmodule I₀,
        Filter.Tendsto (fun n ↦ (q * f n) • chi zeroWallaceIdx) (p' ξ : Filter ℕ) (𝓝 z) := by
    intro f hf q
    have hf' : f ∈ (F_enum ξ).1 := hξ ▸ hf
    obtain ⟨z₀, hz₀_mem, hz₀_tend⟩ := (hw3 ξ).2 f hf' q.den (Nat.pos_of_ne_zero q.den_nz)
    refine ⟨q.num • z₀, (suppSubmodule I₀).toAddSubgroup.zsmul_mem hz₀_mem q.num, ?_⟩
    have hcongr : (fun n ↦ (q * f n) • chi zeroWallaceIdx) =
        fun n ↦ q.num • (((q.den : ℚ)⁻¹ * f n) • chi zeroWallaceIdx) := by
      funext n
      rw [← Int.cast_smul_eq_zsmul ℚ q.num, smul_smul, ← mul_assoc, ← div_eq_mul_inv,
        Rat.num_div_den]
    rw [hcongr]
    exact hz₀_tend.zsmul q.num
  have hhelper : ∀ (i : Fin 3) (k : ℚ) (coeff : (ℕ → ℚ) → ℚ) (hk : 0 ≤ k)
      (heq : ∀ n, r i (h n) = k + ∑ f ∈ F, coeff f * f n),
      ∃ L : wallaceSubmonoid, Filter.Tendsto (fun n ↦ y (h n) i) (p' ξ : Filter ℕ) (𝓝 L) := by
    intro i k coeff hk heq
    have hF_terms : ∀ f : F, ∃ z ∈ suppSubmodule I₀,
        Filter.Tendsto (fun n ↦ (coeff f.1 * f.1 n) • chi zeroWallaceIdx)
          (p' ξ : Filter ℕ) (𝓝 z) :=
      fun f ↦ hF_lim f.1 f.2 (coeff f.1)
    choose zF hzF_mem hzF_tend using hF_terms
    obtain ⟨w, hw_mem, hw_tend⟩ :=
      (isPCompact_iff.mp (hw3 ξ).1) (fun n ↦ g i (h n)) (fun n ↦ hg_supp i (h n))
    let zSum : WallaceIdx →₀ ℚ := ∑ f : F, zF f
    have hzSum_mem : zSum ∈ suppSubmodule I₀ :=
      (suppSubmodule I₀).sum_mem fun f _ ↦ hzF_mem f
    let L_amb : WallaceIdx →₀ ℚ := k • chi zeroWallaceIdx + zSum + w
    have hL_nonneg : 0 ≤ L_amb zeroWallaceIdx := by
      have hz_zero : zSum zeroWallaceIdx = 0 := by
        refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
        exact (mem_suppSubmodule_iff.mp hzSum_mem hmem) rfl
      have hw_zero : w zeroWallaceIdx = 0 := by
        refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
        exact (mem_suppSubmodule_iff.mp hw_mem hmem) rfl
      change 0 ≤ (k • chi zeroWallaceIdx + zSum + w) zeroWallaceIdx
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, chi_apply_self, mul_one,
        hz_zero, hw_zero, add_zero]
      exact hk
    refine ⟨⟨L_amb, hL_nonneg⟩, Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ?_⟩
    have hsum_tend : Filter.Tendsto
        (fun n ↦ ∑ f : F, (coeff f.1 * f.1 n) • chi zeroWallaceIdx)
        (p' ξ : Filter ℕ) (𝓝 zSum) :=
      tendsto_finset_sum_nhds Finset.univ fun f _ ↦ hzF_tend f
    have htot_tend : Filter.Tendsto
        (fun n ↦ k • chi zeroWallaceIdx +
          (∑ f : F, (coeff f.1 * f.1 n) • chi zeroWallaceIdx) + g i (h n))
        (p' ξ : Filter ℕ) (𝓝 L_amb) :=
      (tendsto_const_nhds.add hsum_tend).add hw_tend
    have hcongr :
        (fun n ↦ k • chi zeroWallaceIdx +
          (∑ f : F, (coeff f.1 * f.1 n) • chi zeroWallaceIdx) + g i (h n)) =
          fun n ↦ (y (h n) i).1 := by
      funext n
      have hsum_eq : ∑ f ∈ F, (coeff f * f n) • chi zeroWallaceIdx =
          ∑ f : F, (coeff f.1 * f.1 n) • chi zeroWallaceIdx :=
        (Finset.sum_coe_sort F (fun f ↦ (coeff f * f n) • chi zeroWallaceIdx)).symm
      calc k • chi zeroWallaceIdx +
            (∑ f : F, (coeff f.1 * f.1 n) • chi zeroWallaceIdx) + g i (h n)
          = k • chi zeroWallaceIdx +
            (∑ f ∈ F, (coeff f * f n) • chi zeroWallaceIdx) + g i (h n) := by
            rw [hsum_eq]
        _ = k • chi zeroWallaceIdx +
            (∑ f ∈ F, coeff f * f n) • chi zeroWallaceIdx + g i (h n) := by
            rw [Finset.sum_smul]
        _ = (k + ∑ f ∈ F, coeff f * f n) • chi zeroWallaceIdx + g i (h n) := by
            rw [add_smul]
        _ = r i (h n) • chi zeroWallaceIdx + g i (h n) := by rw [← heq n]
        _ = (y (h n) i).1 := by
            dsimp only [g]
            exact add_sub_cancel _ _
    rwa [hcongr] at htot_tend
  have hcoord_lim : ∀ i : Fin 3,
      ∃ L : wallaceSubmonoid, Filter.Tendsto (fun n ↦ y (h n) i) (p' ξ : Filter ℕ) (𝓝 L) := by
    rintro ⟨i, hi⟩
    match i with
    | 0 => exact hhelper ⟨0, hi⟩ k₀ a hk₀ heq₀
    | 1 => exact hhelper ⟨1, hi⟩ k₁ b hk₁ heq₁
    | 2 => exact hhelper ⟨2, hi⟩ k₂ c hk₂ heq₂
  choose L hL_tend using hcoord_lim
  have hL_pi : Filter.Tendsto (y ∘ h) (p' ξ : Filter ℕ) (𝓝 L) :=
    tendsto_pi_nhds.mpr hL_tend
  exact ⟨L, Set.mem_univ L,
    (mapClusterPt_of_isFree_tendsto (hp'_sel ξ).isFree hL_pi).of_comp hh.tendsto_atTop⟩

private lemma wallaceSubmonoid_not_exists_addGroup :
    ¬ ∃ e : wallaceSubmonoid,
      (∀ x : wallaceSubmonoid, e + x = x ∧ x + e = x) ∧
      ∀ x : wallaceSubmonoid, ∃ y : wallaceSubmonoid, x + y = e ∧ y + x = e := by
  rintro ⟨e, hid, hinv⟩
  have he0 : e = 0 := by
    have h1 := (hid 0).1
    rwa [add_zero] at h1
  let x₀ : wallaceSubmonoid := ⟨chi zeroWallaceIdx, by
    change 0 ≤ chi zeroWallaceIdx zeroWallaceIdx
    simp [chi_apply_self]⟩
  obtain ⟨v, hv, -⟩ := hinv x₀
  have hv_val : (x₀ + v).1 zeroWallaceIdx = 0 := by
    rw [hv, he0]
    rfl
  have hsum_val : (x₀ + v).1 zeroWallaceIdx = 1 + v.1 zeroWallaceIdx := by
    change x₀.1 zeroWallaceIdx + v.1 zeroWallaceIdx = 1 + v.1 zeroWallaceIdx
    simp [x₀, chi_apply_self]
  have hpos : (0 : ℚ) < 1 + v.1 zeroWallaceIdx := add_pos_of_pos_of_nonneg one_pos v.2
  have hle : (x₀ + v).1 zeroWallaceIdx ≤ 0 := hv_val.le
  rw [hsum_val] at hle
  exact hpos.not_ge hle

private lemma mk_wallaceSubmonoid :
    #wallaceSubmonoid = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
  refine le_antisymm ?_ ?_
  · have hI_inf : Infinite WallaceIdx := by
      refine Infinite.of_injective
        (fun n : ℕ ↦ (⟨(n : Ordinal.{0}), (Ordinal.natCast_lt_omega0 n).trans
          omega0_lt_continuum_ord⟩ : WallaceIdx)) ?_
      intro a b h
      exact Nat.cast_injective (congrArg Subtype.val h)
    have hmk_finsupp :
        #(WallaceIdx →₀ ℚ) = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
      rw [Cardinal.mk_finsupp_lift_of_infinite WallaceIdx ℚ, Cardinal.lift_id' #WallaceIdx,
        mk_wallaceIdx]
      have hrat : Cardinal.lift.{1} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
      rw [hrat]
      exact max_eq_left (Cardinal.aleph0_le_lift.mpr Cardinal.aleph0_lt_continuum.le)
    exact (Cardinal.mk_subtype_le _).trans_eq hmk_finsupp
  · rw [← mk_wallaceIdx]
    let ιS : WallaceIdx → wallaceSubmonoid := fun α ↦ ⟨chi α, by
      change 0 ≤ chi α zeroWallaceIdx
      by_cases hα : α = zeroWallaceIdx
      · subst hα
        simp [chi_apply_self]
      · rw [chi_apply_of_ne hα]⟩
    have hinj : Function.Injective ιS := fun α₁ α₂ h ↦ by
      have hval : chi α₁ = chi α₂ := Subtype.ext_iff.mp h
      have heval := DFunLike.congr_fun hval α₁
      rw [chi_apply_self] at heval
      by_contra hne
      rw [chi_apply_of_ne (Ne.symm hne)] at heval
      exact one_ne_zero heval
    exact Cardinal.mk_le_of_injective hinj

private structure WallacePoint : Type where
  val : ℝ

private theorem exists_wallacePoint_of_submonoid
    {S₁ : Type 1} [AddCommMonoid S₁] [IsCancelAdd S₁]
    [instTopS₁ : TopologicalSpace S₁] [T2Space S₁] [ContinuousAdd S₁]
    (hcube_cc : CountablyCompactSpace (Fin 3 → S₁))
    (hS₁_not_grp : ¬ ∃ e : S₁, (∀ x : S₁, e + x = x ∧ x + e = x) ∧
      ∀ x : S₁, ∃ y : S₁, x + y = e ∧ y + x = e)
    (hS₁_mk : #S₁ = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0})) :
    ∃ (S : Type) (_ : AddCommMonoid S) (_ : IsCancelAdd S) (_ : TopologicalSpace S),
      IsAddWallaceSemigroup S ∧ CountablyCompactSpace (Fin 3 → S) := by
  have hS₁_cc : CountablyCompactSpace S₁ := by
    let π : (Fin 3 → S₁) → S₁ := fun f ↦ f 0
    have hπ_cont : Continuous π := continuous_apply 0
    have hπ_surj : Function.Surjective π := fun x ↦ ⟨fun _ ↦ x, rfl⟩
    rw [← isCountablyCompact_univ_iff, ← hπ_surj.range_eq, ← Set.image_univ]
    exact hcube_cc.isCountablyCompact_univ.image hπ_cont
  have hWP_mk :
      #(ULift.{1} WallacePoint) = Cardinal.lift.{1} (Cardinal.continuum : Cardinal.{0}) := by
    let eR : WallacePoint ≃ ℝ :=
      { toFun := WallacePoint.val
        invFun := WallacePoint.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_uLift, Cardinal.mk_congr eR, Cardinal.mk_real]
  obtain ⟨e₁⟩ := Cardinal.eq.mp (hS₁_mk.trans hWP_mk.symm)
  let e : S₁ ≃ WallacePoint := e₁.trans Equiv.ulift
  let instZeroWP : Zero WallacePoint := ⟨e 0⟩
  let instAddWP : Add WallacePoint := ⟨fun x y ↦ e (e.symm x + e.symm y)⟩
  let instNSMulWP : SMul ℕ WallacePoint := ⟨fun n x ↦ e (n • e.symm x)⟩
  let instAddMonoidWP : AddCommMonoid WallacePoint :=
    { add := instAddWP.add
      add_assoc := fun x y z ↦ by
        change e (e.symm (e (e.symm x + e.symm y)) + e.symm z) =
          e (e.symm x + e.symm (e (e.symm y + e.symm z)))
        rw [e.symm_apply_apply, e.symm_apply_apply, add_assoc]
      zero := instZeroWP.zero
      zero_add := fun x ↦ by
        change e (e.symm (e 0) + e.symm x) = x
        rw [e.symm_apply_apply, zero_add, e.apply_symm_apply]
      add_zero := fun x ↦ by
        change e (e.symm x + e.symm (e 0)) = x
        rw [e.symm_apply_apply, add_zero, e.apply_symm_apply]
      nsmul := instNSMulWP.smul
      nsmul_zero := fun x ↦ by
        change e ((0 : ℕ) • e.symm x) = e 0
        rw [zero_smul]
      nsmul_succ := fun n x ↦ by
        change e ((n + 1) • e.symm x) = e (e.symm (e (n • e.symm x)) + e.symm x)
        rw [e.symm_apply_apply, succ_nsmul]
      add_comm := fun x y ↦ by
        change e (e.symm x + e.symm y) = e (e.symm y + e.symm x)
        rw [add_comm] }
  let instCancelWP : IsCancelAdd WallacePoint :=
    { add_left_cancel := fun x y z h ↦ by
        change e (e.symm x + e.symm y) = e (e.symm x + e.symm z) at h
        exact e.symm.injective (add_left_cancel (e.injective h))
      add_right_cancel := fun x y z h ↦ by
        change e (e.symm y + e.symm x) = e (e.symm z + e.symm x) at h
        exact e.symm.injective (add_right_cancel (e.injective h)) }
  let instTopWP : TopologicalSpace WallacePoint := TopologicalSpace.induced e.symm instTopS₁
  let eAdd : S₁ ≃+ WallacePoint :=
    { toEquiv := e
      map_add' := fun x y ↦ by
        change e (x + y) = e (e.symm (e x) + e.symm (e y))
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  let eHomeo : S₁ ≃ₜ WallacePoint :=
    { toEquiv := e
      continuous_toFun := continuous_induced_rng.mpr (by
        have hcomp : (fun x ↦ e.symm (e x)) = id := funext e.symm_apply_apply
        change Continuous (fun x ↦ e.symm (e x))
        rw [hcomp]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  have hWP_t2 : T2Space WallacePoint := eHomeo.t2Space
  have hWP_cadd : ContinuousAdd WallacePoint := by
    refine ⟨?_⟩
    have hcomp : (fun q : WallacePoint × WallacePoint ↦ q.1 + q.2) =
        fun q ↦ eHomeo (eHomeo.symm q.1 + eHomeo.symm q.2) := by
      funext q
      rfl
    rw [hcomp]
    exact eHomeo.continuous.comp
      ((eHomeo.continuous_invFun.comp continuous_fst).add
        (eHomeo.continuous_invFun.comp continuous_snd))
  have hWP_cc : CountablyCompactSpace WallacePoint := by
    rw [← isCountablyCompact_univ_iff, ← eHomeo.surjective.range_eq, ← Set.image_univ]
    exact hS₁_cc.isCountablyCompact_univ.image eHomeo.continuous
  have hWP_not_grp : ¬ ∃ u : WallacePoint, (∀ x : WallacePoint, u + x = x ∧ x + u = x) ∧
      ∀ x : WallacePoint, ∃ y : WallacePoint, x + y = u ∧ y + x = u := by
    rintro ⟨u, hu_id, hu_inv⟩
    refine hS₁_not_grp ⟨eAdd.symm u, fun x ↦ ?_, fun x ↦ ?_⟩
    · refine ⟨eAdd.injective ?_, eAdd.injective ?_⟩
      · rw [map_add, eAdd.apply_symm_apply]
        exact (hu_id (eAdd x)).1
      · rw [map_add, eAdd.apply_symm_apply]
        exact (hu_id (eAdd x)).2
    · obtain ⟨y, hy1, hy2⟩ := hu_inv (eAdd x)
      refine ⟨eAdd.symm y, eAdd.injective ?_, eAdd.injective ?_⟩
      · rw [map_add, eAdd.apply_symm_apply, eAdd.apply_symm_apply]
        exact hy1
      · rw [map_add, eAdd.apply_symm_apply, eAdd.apply_symm_apply]
        exact hy2
  have hWP_wallace : IsAddWallaceSemigroup WallacePoint :=
    isAddWallaceSemigroup_of_not_exists_addGroup hWP_not_grp
  have hWP_cube_cc : CountablyCompactSpace (Fin 3 → WallacePoint) := by
    let eCube : (Fin 3 → S₁) ≃ₜ (Fin 3 → WallacePoint) :=
      Homeomorph.piCongrRight (fun _ ↦ eHomeo)
    rw [← isCountablyCompact_univ_iff, ← eCube.surjective.range_eq, ← Set.image_univ]
    exact hcube_cc.isCountablyCompact_univ.image eCube.continuous
  exact ⟨WallacePoint, instAddMonoidWP, instCancelWP, instTopWP, hWP_wallace, hWP_cube_cc⟩

private theorem wallace_cube_of_w3
    (τ : TopologicalSpace (WallaceIdx →₀ ℚ))
    (hτ_t2 : @T2Space (WallaceIdx →₀ ℚ) τ)
    (hτ_grp : @IsTopologicalAddGroup (WallaceIdx →₀ ℚ) τ _)
    (F_enum : WallaceIdxGe → wallaceStronglyIndepFamily)
    (hF_surj : Function.Surjective F_enum)
    {p' : WallaceIdxGe → Ultrafilter ℕ} (hp'_sel : ∀ ξ, (p' ξ).IsSelective)
    (hw3 : ∀ ξ,
      @IsPCompact (WallaceIdx →₀ ℚ) τ (p' ξ)
        (suppSubmodule ({zeroWallaceIdx}ᶜ : Set WallaceIdx) : Set (WallaceIdx →₀ ℚ)) ∧
      ∀ (f : ℕ → ℚ), f ∈ (F_enum ξ).1 → ∀ (N : ℕ), 0 < N →
        ∃ y ∈ suppSubmodule ({zeroWallaceIdx}ᶜ : Set WallaceIdx),
          Filter.Tendsto (fun n ↦ (((N : ℚ)⁻¹ * f n) • chi zeroWallaceIdx))
            (p' ξ : Filter ℕ) (@nhds _ τ y)) :
    ∃ (S : Type) (_ : AddCommMonoid S) (_ : IsCancelAdd S) (_ : TopologicalSpace S),
      IsAddWallaceSemigroup S ∧ CountablyCompactSpace (Fin 3 → S) := by
  let _ : TopologicalSpace (WallaceIdx →₀ ℚ) := τ
  let _ : T2Space (WallaceIdx →₀ ℚ) := hτ_t2
  let _ : IsTopologicalAddGroup (WallaceIdx →₀ ℚ) := hτ_grp
  let _ : IsCancelAdd wallaceSubmonoid := isCancelAdd_wallaceSubmonoid
  have hS₁_t2 : T2Space wallaceSubmonoid :=
    T2Space.of_injective_continuous Subtype.val_injective continuous_subtype_val
  have hS₁_cadd : ContinuousAdd wallaceSubmonoid := by
    refine ⟨Continuous.subtype_mk ?_ _⟩
    exact (continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)
  let _ : T2Space wallaceSubmonoid := hS₁_t2
  let _ : ContinuousAdd wallaceSubmonoid := hS₁_cadd
  have hcube_cc : CountablyCompactSpace (Fin 3 → wallaceSubmonoid) :=
    wallaceSubmonoid_cube_countably_compact τ hτ_grp F_enum hF_surj hp'_sel hw3
  exact exists_wallacePoint_of_submonoid hcube_cc
    wallaceSubmonoid_not_exists_addGroup mk_wallaceSubmonoid

/-- Theorem 5.3: Assuming the existence of $\mathfrak{c}$ pairwise Rudin--Keisler incomparable
selective ultrafilters on $\mathbb{N}$, there exists an additive Wallace semigroup $S$ whose cube
$S^3$ (`Fin 3 → S`) is countably compact. -/
theorem wallace_cube_countably_compact
    {ι : Type} (hι : #ι = Cardinal.continuum)
    {p : ι → Ultrafilter ℕ} (hp_sel : ∀ i, (p i).IsSelective)
    (hp_inc : Ultrafilter.PairwiseRKIncomparable p) :
    ∃ (S : Type) (_ : AddCommMonoid S) (_ : IsCancelAdd S)
      (_ : TopologicalSpace S),
      IsAddWallaceSemigroup S ∧ CountablyCompactSpace (Fin 3 → S) := by
  classical
  have hι_lift : #(ULift.{1} ι) = #WallaceIdxGe := by
    rw [Cardinal.mk_uLift, hι, mk_wallaceIdxGe]
  obtain ⟨e_idx⟩ := Cardinal.eq.mp hι_lift.symm
  let p' : WallaceIdxGe → Ultrafilter ℕ := fun ξ ↦ p (e_idx ξ).down
  have hp'_sel : ∀ ξ, (p' ξ).IsSelective := fun ξ ↦ hp_sel (e_idx ξ).down
  have hp'_inc : Ultrafilter.PairwiseRKIncomparable p' := by
    intro ξ₁ ξ₂ hne
    exact hp_inc fun heq ↦ hne (e_idx.injective (ULift.down_injective heq))
  have hfam_lift : #(ULift.{1} wallaceStronglyIndepFamily) = #WallaceIdxGe := by
    rw [Cardinal.mk_uLift, mk_wallaceStronglyIndepFamily, mk_wallaceIdxGe]
  obtain ⟨e_fam⟩ := Cardinal.eq.mp hfam_lift.symm
  let F_enum : WallaceIdxGe → wallaceStronglyIndepFamily := fun ξ ↦ (e_fam ξ).down
  have hF_surj : Function.Surjective F_enum := fun F ↦
    ⟨e_fam.symm ⟨F⟩, by simp [F_enum]⟩
  obtain ⟨τ, hτ_t2, hτ_grp, hτ_w3⟩ := lema_w3 F_enum hp'_sel hp'_inc
  exact wallace_cube_of_w3 τ hτ_t2 hτ_grp F_enum hF_surj hp'_sel hτ_w3

end MainResults

end Papers.arxiv_2210_08688
