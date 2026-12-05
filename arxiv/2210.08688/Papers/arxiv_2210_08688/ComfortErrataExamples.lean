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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2210_08688.CardinalComfortBase

import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Cofinality.Enum
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Papers.arxiv_2210_08688.ComfortAlphaProp

/-!
# Formalization Notes Disproofs for Section 4

This module records compiling standard-Lean-axioms disproofs on genuine mathematical carriers for
two source errors in Section 4 of `main.tex`
(`arXiv:2210.08688v1`):

- `Papers.arxiv_2210_08688.counterexample_prop_div_chi_linearDependent`:
  In Propositions 4.2 and 4.5, the claimed
  $\mathbb{Z}$-linearly independent subset
  $\{x_{m,\beta} \mid m \in \mathbb{N}, \beta \in 2^{\mathfrak{c}}\} \subseteq
  \mathbb{T}^{2^{\mathfrak{c}}}$ constructed via $x_{m,\beta} = \Phi(m^{-1}\chi_\beta)$ always
  satisfies $2 \cdot x_{2,\beta} - x_{1,\beta} = 0$ for every additive homomorphism
  $\Phi : (\iota \to_0 \mathbb{Q}) \to+ (\iota \to \mathbb{T})$.
- `Papers.arxiv_2210_08688.not_exists_total_lambda_aleph_one` and
  `Papers.arxiv_2210_08688.counterexample_lemaalpha_total_lambda`:
  For any enumeration `g_seq` taking values in `BoundedTupleSeq (2 ^ 𝔠) [ω, ℵ₁.ord)`, Fodor's
  pressing down lemma on $\mathfrak{c}^+ \le 2^{\mathfrak{c}}$ rules out any total stage selector
  $\lambda : (2^{\mathfrak{c}}).\mathrm{ord} \to [\omega, (2^{\mathfrak{c}}).\mathrm{ord})$ and
  monotone, limit-continuous chain $(K_\xi)$ satisfying
  $|K_\xi| \le |\xi| + \mathrm{lift}\,\aleph_1$ that chooses a distinct bounded-support tuple
  sequence supported in $K_\xi$ at every stage $\xi < (2^{\mathfrak{c}}).\mathrm{ord}$; in
  particular, this holds under all Section 4 hypotheses (`hcard`, selective incomparable
  ultrafilters, $2^{\mathfrak{c}}$-repeated enumeration `g_seq`, and `prop_alpha`'s `A`, `Φ`
  including both bullets of item (iii)).

## Main declarations

- `Papers.arxiv_2210_08688.counterexample_prop_div_chi_linearDependent`
- `Papers.arxiv_2210_08688.not_exists_total_lambda_aleph_one`
- `Papers.arxiv_2210_08688.exists_nonempty_total_lambda_obstruction_inputs`
- `Papers.arxiv_2210_08688.counterexample_lemaalpha_total_lambda`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v1`), Section 4.1–4.2:
  - `\label{Prop2c}`, `\label{Propalpha}` ($\{x_{m,\beta}\}$ linear independence) ->
    `Papers.arxiv_2210_08688.counterexample_prop_div_chi_linearDependent`
  - `\label{Lemaalpha}` (total stage selector $\lambda_\xi$) ->
    `Papers.arxiv_2210_08688.not_exists_total_lambda_aleph_one`,
    `Papers.arxiv_2210_08688.counterexample_lemaalpha_total_lambda`
-/

public section

open Filter Function Set Topology
open scoped Cardinal Ordinal

namespace Papers.arxiv_2210_08688

/-! ### Disproof of $\mathbb{Z}$-Linear Independence of $\{x_{m,\beta}\}$ in Props 4.2 and 4.5 -/

section CounterexamplePropDivChiLinearDependent

/-- In Propositions 4.2 and 4.5, defining
$x_{m, \beta} = \Phi(m^{-1} \chi_\beta)$ for $m \ge 1$ and $\beta \in \iota$ from any additive
group homomorphism $\Phi : (\iota \to_0 \mathbb{Q}) \to+ (\iota \to \mathbb{T})$ never yields a
$\mathbb{Z}$-linearly independent subset or family whenever $\iota$ is nonempty: every coordinate
$\beta$ satisfies $2 \cdot x_{2, \beta} - x_{1, \beta} = 0$. -/
theorem counterexample_prop_div_chi_linearDependent {ι : Type*} [Nonempty ι]
    (Φ : (ι →₀ ℚ) →+ (ι → UnitAddCircle)) :
    (∀ β : ι, (2 : ℤ) • Φ (((2 : ℚ)⁻¹) • chi β) + (-1 : ℤ) • Φ (chi β) = 0) ∧
      (¬ LinearIndependent ℤ
        (fun p : {m : ℕ // 0 < m} × ι ↦ Φ (((p.1.1 : ℚ)⁻¹) • chi p.2))) ∧
      (¬ LinearIndepOn ℤ id
        (Set.range (fun p : {m : ℕ // 0 < m} × ι ↦ Φ (((p.1.1 : ℚ)⁻¹) • chi p.2)))) := by
  have hrel : ∀ β : ι, (2 : ℤ) • Φ (((2 : ℚ)⁻¹) • chi β) + (-1 : ℤ) • Φ (chi β) = 0 := by
    intro β
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    have hq : (2 : ℤ) • (((2 : ℚ)⁻¹) • chi β) + (-1 : ℤ) • chi β = 0 := by
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
      norm_num
    rw [hq, map_zero]
  let x : {m : ℕ // 0 < m} × ι → (ι → UnitAddCircle) := fun p ↦ Φ (((p.1.1 : ℚ)⁻¹) • chi p.2)
  obtain ⟨β₀⟩ := ‹Nonempty ι›
  let p₂ : {m : ℕ // 0 < m} × ι := (⟨2, by decide⟩, β₀)
  let p₁ : {m : ℕ // 0 < m} × ι := (⟨1, by decide⟩, β₀)
  have hp_ne : p₂ ≠ p₁ := by
    intro h
    have h1 : (2 : ℕ) = 1 := congrArg (fun p : {m : ℕ // 0 < m} × ι ↦ p.1.1) h
    omega
  have hx_rel : (2 : ℤ) • x p₂ + (-1 : ℤ) • x p₁ = 0 := by
    dsimp only [x, p₂, p₁]
    rw [show (((2 : ℕ) : ℚ)⁻¹) = (2 : ℚ)⁻¹ by norm_num,
      show (((1 : ℕ) : ℚ)⁻¹) = 1 by norm_num, one_smul]
    exact hrel β₀
  refine ⟨hrel, ?_, ?_⟩
  · intro hli
    let f : {m : ℕ // 0 < m} × ι →₀ ℤ := Finsupp.single p₂ 2 + Finsupp.single p₁ (-1)
    have hf_comb : Finsupp.linearCombination ℤ x f = 0 := by
      change Finsupp.linearCombination ℤ x (Finsupp.single p₂ 2 + Finsupp.single p₁ (-1)) = 0
      rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      exact hx_rel
    have hf0 : f = 0 := (linearIndependent_iff.mp hli) f hf_comb
    have hfp2 : f p₂ = 0 := by rw [hf0, Finsupp.coe_zero, Pi.zero_apply]
    change (Finsupp.single p₂ (2 : ℤ) + Finsupp.single p₁ (-1 : ℤ)) p₂ = 0 at hfp2
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hp_ne] at hfp2
    omega
  · intro hlion
    by_cases heq : x p₂ = x p₁
    · have hx1 : x p₁ = 0 := by
        calc x p₁ = (2 : ℤ) • x p₁ + (-1 : ℤ) • x p₁ := by
              rw [← add_zsmul]
              norm_num
          _ = (2 : ℤ) • x p₂ + (-1 : ℤ) • x p₁ := by rw [heq]
          _ = 0 := hx_rel
      let u₁ : Set.range x := ⟨x p₁, ⟨p₁, rfl⟩⟩
      let f : Set.range x →₀ ℤ := Finsupp.single u₁ 1
      have hf_comb :
          Finsupp.linearCombination ℤ (fun z : Set.range x ↦ (id z.1 : ι → UnitAddCircle)) f =
            0 := by
        change Finsupp.linearCombination ℤ (fun z : Set.range x ↦ (id z.1 : ι → UnitAddCircle))
          (Finsupp.single u₁ 1) = 0
        rw [Finsupp.linearCombination_single, one_smul]
        exact hx1
      have hf0 : f = 0 := (linearIndependent_iff.mp hlion) f hf_comb
      have hu10 : f u₁ = 0 := by rw [hf0, Finsupp.coe_zero, Pi.zero_apply]
      change Finsupp.single u₁ (1 : ℤ) u₁ = 0 at hu10
      rw [Finsupp.single_eq_same] at hu10
      omega
    · let u₂ : Set.range x := ⟨x p₂, ⟨p₂, rfl⟩⟩
      let u₁ : Set.range x := ⟨x p₁, ⟨p₁, rfl⟩⟩
      have hu_ne : u₂ ≠ u₁ := fun h ↦ heq (congrArg Subtype.val h)
      let f : Set.range x →₀ ℤ := Finsupp.single u₂ 2 + Finsupp.single u₁ (-1)
      have hf_comb :
          Finsupp.linearCombination ℤ (fun z : Set.range x ↦ (id z.1 : ι → UnitAddCircle)) f =
            0 := by
        change Finsupp.linearCombination ℤ (fun z : Set.range x ↦ (id z.1 : ι → UnitAddCircle))
          (Finsupp.single u₂ 2 + Finsupp.single u₁ (-1)) = 0
        rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        exact hx_rel
      have hf0 : f = 0 := (linearIndependent_iff.mp hlion) f hf_comb
      have hu20 : f u₂ = 0 := by rw [hf0, Finsupp.coe_zero, Pi.zero_apply]
      change (Finsupp.single u₂ (2 : ℤ) + Finsupp.single u₁ (-1 : ℤ)) u₂ = 0 at hu20
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hu_ne] at hu20
      omega

end CounterexamplePropDivChiLinearDependent

/-! ### Disproof of Total Stage Selection $\lambda_\xi$ in Lemma 4.6 -/

section CounterexampleLemaalphaTotalLambda

private lemma ce_stationary_cof_aleph_one :
    IsStationary
      {x : (Order.succ (Cardinal.continuum : Cardinal.{0})).ord.ToType |
        ∃ f : (Order.succ (ℵ₀ : Cardinal.{0})).ord.ToType →
            (Order.succ (Cardinal.continuum : Cardinal.{0})).ord.ToType,
          StrictMono f ∧ IsLUB (Set.range f) x} := by
  let α : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
  let κ : Cardinal.{0} := Order.succ (Cardinal.continuum : Cardinal.{0})
  have hα_lt_κ : α < κ :=
    (Order.succ_le_of_lt Cardinal.aleph0_lt_continuum).trans_lt (Order.lt_succ _)
  have hα_reg : α.IsRegular := Cardinal.isRegular_succ le_rfl
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ Cardinal.aleph0_lt_continuum.le
  let toOrd (x : κ.ord.ToType) : Ordinal.{0} := (Ordinal.ToType.toOrd x).1
  have htoOrd_lt (x : κ.ord.ToType) : toOrd x < κ.ord :=
    Set.mem_Iio.mp (Ordinal.ToType.toOrd x).2
  intro C hC
  let boundOf (i : α.ord.ToType) (prev : ∀ j : α.ord.ToType, j < i → C) :
      {b : κ.ord.ToType // ∀ j (hj : j < i), (prev j hj).1 < b} :=
    let s : Set Ordinal.{0} :=
      Set.range (fun j : {j : α.ord.ToType // j < i} ↦ toOrd (prev j.1 j.2).1)
    have hs_lt : ∀ o ∈ s, o < κ.ord := by
      rintro _ ⟨j, rfl⟩
      exact htoOrd_lt _
    have hs_card : #s < (Ordinal.lift.{1, 0} κ.ord).cof := by
      rw [← Ordinal.lift_cof, hκ_reg.cof_ord]
      calc #s ≤ Cardinal.lift.{1, 0} #{j : α.ord.ToType // j < i} := by
            simpa using Cardinal.mk_range_le_lift
              (f := fun j : {j : α.ord.ToType // j < i} ↦ toOrd (prev j.1 j.2).1)
        _ ≤ Cardinal.lift.{1, 0} #(α.ord.ToType) :=
            Cardinal.lift_le.mpr (Cardinal.mk_subtype_le _)
        _ = Cardinal.lift.{1, 0} α := by rw [Cardinal.mk_ord_toType]
        _ < Cardinal.lift.{1, 0} κ := Cardinal.lift_lt.mpr hα_lt_κ
    have hb_lt : sSup ((· + 1) '' s) < κ.ord :=
      Ordinal.sSup_add_one_lt_of_lt_cof hs_card hs_lt
    have hbdd : BddAbove ((· + 1) '' s) := by
      refine ⟨κ.ord, ?_⟩
      rintro _ ⟨o, ho, rfl⟩
      exact ((Cardinal.isSuccLimit_ord hκ_reg.aleph0_le).add_one_lt (hs_lt o ho)).le
    let b : κ.ord.ToType := Ordinal.ToType.mk ⟨sSup ((· + 1) '' s), Set.mem_Iio.mpr hb_lt⟩
    ⟨b, fun j hj ↦ by
      have h1 : toOrd (prev j hj).1 < toOrd (prev j hj).1 + 1 := by
        rw [← Order.succ_eq_add_one]
        exact Order.lt_succ _
      have h2 : toOrd (prev j hj).1 + 1 ≤ sSup ((· + 1) '' s) :=
        le_csSup hbdd ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩
      have hb_eq : toOrd b = sSup ((· + 1) '' s) :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      have hlt_ord : Ordinal.ToType.toOrd (prev j hj).1 < Ordinal.ToType.toOrd b := by
        change toOrd (prev j hj).1 < toOrd b
        exact hb_eq ▸ (h1.trans_le h2)
      exact (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt.mp hlt_ord⟩
  let step : ∀ i : α.ord.ToType, (∀ j : α.ord.ToType, j < i → C) → C := fun i prev ↦
    let b := boundOf i prev
    let hex := hC.isCofinal b.1
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  let F : α.ord.ToType → C := wellFounded_lt.fix step
  have hF_eq (i : α.ord.ToType) : F i = step i (fun j _ ↦ F j) := wellFounded_lt.fix_eq step i
  let f : α.ord.ToType → κ.ord.ToType := fun i ↦ (F i).1
  have hf_mono : StrictMono f := by
    intro j i hji
    have hlt_b : f j < (boundOf i (fun k _ ↦ F k)).1 :=
      (boundOf i (fun k _ ↦ F k)).2 j hji
    have hle_i : (boundOf i (fun k _ ↦ F k)).1 ≤ f i := by
      have hi_val : f i = Classical.choose (hC.isCofinal (boundOf i (fun k _ ↦ F k)).1) := by
        change (F i).1 = _
        rw [hF_eq i]
      rw [hi_val]
      exact (Classical.choose_spec (hC.isCofinal (boundOf i (fun k _ ↦ F k)).1)).2
    exact hlt_b.trans_le hle_i
  let s_all : Set Ordinal.{0} := Set.range (fun i : α.ord.ToType ↦ toOrd (f i))
  have hs_all_lt : ∀ o ∈ s_all, o < κ.ord := by
    rintro _ ⟨i, rfl⟩
    exact htoOrd_lt _
  have hs_all_card : #s_all < (Ordinal.lift.{1, 0} κ.ord).cof := by
    rw [← Ordinal.lift_cof, hκ_reg.cof_ord]
    calc #s_all ≤ Cardinal.lift.{1, 0} #(α.ord.ToType) := by
          simpa using Cardinal.mk_range_le_lift (f := fun i : α.ord.ToType ↦ toOrd (f i))
      _ = Cardinal.lift.{1, 0} α := by rw [Cardinal.mk_ord_toType]
      _ < Cardinal.lift.{1, 0} κ := Cardinal.lift_lt.mpr hα_lt_κ
  have hx_lt : sSup s_all < κ.ord := Ordinal.sSup_lt_of_lt_cof hs_all_card hs_all_lt
  let x : κ.ord.ToType := Ordinal.ToType.mk ⟨sSup s_all, Set.mem_Iio.mpr hx_lt⟩
  have hx_ord : toOrd x = sSup s_all :=
    congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
  have hα_nonempty : Nonempty α.ord.ToType :=
    Ordinal.nonempty_toType_iff.mpr hα_reg.ord_pos.ne'
  have hx_lub : IsLUB (Set.range f) x := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      have hbdd : BddAbove s_all := ⟨κ.ord, fun o ho ↦ (hs_all_lt o ho).le⟩
      have hle : toOrd (f i) ≤ toOrd x := hx_ord ▸ le_csSup hbdd ⟨i, rfl⟩
      exact (Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mp hle
    · intro u hu
      have hs_ne : s_all.Nonempty := by
        obtain ⟨i₀⟩ := hα_nonempty
        exact ⟨toOrd (f i₀), i₀, rfl⟩
      have hle_ord : sSup s_all ≤ toOrd u := by
        refine csSup_le hs_ne ?_
        rintro _ ⟨i, rfl⟩
        exact (Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mpr (hu ⟨i, rfl⟩)
      have hle : Ordinal.ToType.toOrd x ≤ Ordinal.ToType.toOrd u := by
        change toOrd x ≤ toOrd u
        exact hx_ord ▸ hle_ord
      exact (Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mp hle
  have hxC : x ∈ C :=
    hC.isLUB_mem (Set.range_subset_iff.mpr fun i ↦ (F i).2) (Set.range_nonempty f) hx_lub
  exact ⟨x, ⟨f, hf_mono, hx_lub⟩, hxC⟩

private def widenTupleSeq {μ α : Cardinal.{0}}
    (s : BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord)) :
    BoundedTupleSeq μ (Set.Ico (1 : Ordinal.{0}) α.ord) where
  γ := ⟨s.γ.1, ⟨Ordinal.one_lt_omega0.le.trans s.γ.2.1, s.γ.2.2⟩⟩
  g := s.g
  injective_g := s.injective_g
  exists_support_bound := s.exists_support_bound

private lemma totalSupport_widenTupleSeq {μ α : Cardinal.{0}}
    (s : BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord)) :
    (widenTupleSeq s).totalSupport = s.totalSupport := by
  ext θ
  simp only [BoundedTupleSeq.mem_totalSupport_iff]
  rfl

private lemma ce_card_totalSupport_le_aleph0
    (s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
      (Set.Ico Ordinal.omega0 (Order.succ (ℵ₀ : Cardinal.{0})).ord)) :
    #s.totalSupport ≤ (ℵ₀ : Cardinal.{1}) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let α : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
  let Idx : Type 1 := ULift.{1, 0} ℕ × {β : Ordinal.{0} // β < s.γ.1}
  let F : Idx → Set I := fun p ↦ ((s.g p.1.down p.2).support : Set I)
  have hB_le : #{β : Ordinal.{0} // β < s.γ.1} ≤ (ℵ₀ : Cardinal.{1}) := by
    change #(Set.Iio s.γ.1) ≤ (ℵ₀ : Cardinal.{1})
    rw [Ordinal.cardinalMk_Iio]
    have hcard_lt : s.γ.1.card < α := Cardinal.lt_ord.mp s.γ.2.2
    have hcard_le : s.γ.1.card ≤ (ℵ₀ : Cardinal.{0}) := Order.lt_succ_iff.mp hcard_lt
    simpa using Cardinal.lift_le.{1, 0}.mpr hcard_le
  have hIdx_le : #Idx ≤ (ℵ₀ : Cardinal.{1}) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat,
      Cardinal.lift_aleph0]
    exact (mul_le_mul' le_rfl hB_le).trans_eq Cardinal.aleph0_mul_aleph0
  have hF_le : ∀ p : Idx, #(F p) ≤ (ℵ₀ : Cardinal.{1}) := fun p ↦
    (Cardinal.finset_card_lt_aleph0 (s.g p.1.down p.2).support).le
  have hunion : s.totalSupport = ⋃ p : Idx, F p := by
    ext θ
    constructor
    · intro hθ
      obtain ⟨n, β, hn⟩ := (BoundedTupleSeq.mem_totalSupport_iff s θ).mp hθ
      exact Set.mem_iUnion.mpr ⟨(⟨n⟩, β), hn⟩
    · intro hθ
      obtain ⟨⟨⟨n⟩, β⟩, hn⟩ := Set.mem_iUnion.mp hθ
      exact (BoundedTupleSeq.mem_totalSupport_iff s θ).mpr ⟨n, β, hn⟩
  let g : (Σ p : Idx, F p) → ⋃ p : Idx, F p := fun q ↦ ⟨q.2.1, Set.mem_iUnion.mpr ⟨q.1, q.2.2⟩⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨θ, hθ⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hθ
    exact ⟨⟨p, ⟨θ, hp⟩⟩, rfl⟩
  rw [hunion]
  calc #(⋃ p : Idx, F p) ≤ #(Σ p : Idx, F p) := Cardinal.mk_le_of_surjective hg_surj
    _ = Cardinal.sum (fun p : Idx ↦ #(F p)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : Idx ↦ (ℵ₀ : Cardinal.{1})) := Cardinal.sum_le_sum _ _ hF_le
    _ = #Idx * (ℵ₀ : Cardinal.{1}) := by simp only [Cardinal.sum_const, Cardinal.lift_id]
    _ ≤ (ℵ₀ : Cardinal.{1}) * (ℵ₀ : Cardinal.{1}) := mul_le_mul' hIdx_le le_rfl
    _ = (ℵ₀ : Cardinal.{1}) := Cardinal.aleph0_mul_aleph0

private lemma ce_card_seq_subset_le_continuum
    (K : Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
    (hK_inf : Infinite K) (hK_le : #K ≤ Cardinal.lift.{1, 0} Cardinal.continuum) :
    #{s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico Ordinal.omega0 (Order.succ (ℵ₀ : Cardinal.{0})).ord) //
      s.totalSupport ⊆ K} ≤ Cardinal.lift.{1, 0} Cardinal.continuum := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let α : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
  let Γ : Set Ordinal.{0} := Set.Ico Ordinal.omega0 α.ord
  let SeqK : Type 1 := {s : BoundedTupleSeq μ Γ // s.totalSupport ⊆ K}
  let RawK : Type 1 := Σ γ : Γ, ℕ → ({β : Ordinal.{0} // β < γ.1} → (K →₀ ℚ))
  let toRaw : SeqK → RawK := fun s ↦ ⟨s.1.γ, fun n β ↦ Finsupp.subtypeDomain (· ∈ K) (s.1.g n β)⟩
  have htoRaw_inj : Function.Injective toRaw := by
    rintro ⟨⟨γ₁, g₁, hinj₁, hbnd₁⟩, hs₁⟩ ⟨⟨γ₂, g₂, hinj₂, hbnd₂⟩, hs₂⟩ h
    dsimp only [toRaw] at h
    have hγ : γ₁ = γ₂ := congrArg Sigma.fst h
    subst hγ
    have hg_sub : (fun n β ↦ Finsupp.subtypeDomain (· ∈ K) (g₁ n β)) =
        (fun n β ↦ Finsupp.subtypeDomain (· ∈ K) (g₂ n β)) := eq_of_heq (Sigma.mk.inj h).2
    have hg_eq : g₁ = g₂ := by
      funext n β
      ext θ
      by_cases hθ : θ ∈ K
      · simpa using DFunLike.congr_fun (congrFun (congrFun hg_sub n) β) ⟨θ, hθ⟩
      · have h1 : g₁ n β θ = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦
          hθ (hs₁ ((BoundedTupleSeq.mem_totalSupport_iff _ θ).mpr ⟨n, β, hmem⟩))
        have h2 : g₂ n β θ = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦
          hθ (hs₂ ((BoundedTupleSeq.mem_totalSupport_iff _ θ).mpr ⟨n, β, hmem⟩))
        rw [h1, h2]
    subst hg_eq
    rfl
  let C : Cardinal.{1} := Cardinal.lift.{1, 0} Cardinal.continuum
  have hC_inf : (ℵ₀ : Cardinal.{1}) ≤ C :=
    Cardinal.aleph0_le_lift.mpr Cardinal.aleph0_lt_continuum.le
  have hfinsupp_le : #(K →₀ ℚ) ≤ C := by
    rw [Cardinal.mk_finsupp_lift_of_infinite K ℚ, Cardinal.lift_id' #K]
    have hrat : Cardinal.lift.{1, 0} #ℚ = (ℵ₀ : Cardinal.{1}) := by simp
    rw [hrat]
    exact max_le hK_le hC_inf
  have hΓ_le_C : #Γ ≤ C := by
    have hsub : Γ ⊆ Set.Iio α.ord := fun _ hγ ↦ hγ.2
    have h1 : #Γ ≤ #{θ : Ordinal.{0} // θ < α.ord} := Cardinal.mk_le_mk_of_subset hsub
    rw [mk_Iio_ord_eq_lift α] at h1
    exact h1.trans (Cardinal.lift_le.mpr (Order.succ_le_of_lt Cardinal.aleph0_lt_continuum))
  have hC_pow : C ^ (ℵ₀ : Cardinal.{1}) = C := by
    rw [← Cardinal.lift_aleph0.{1, 0}]
    change (Cardinal.lift.{1, 0} Cardinal.continuum) ^ (Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0})) =
      Cardinal.lift.{1, 0} Cardinal.continuum
    rw [← Cardinal.lift_power, ← Cardinal.two_power_aleph0, ← Cardinal.power_mul,
      Cardinal.aleph0_mul_aleph0]
  have hfiber_le : ∀ γ : Γ, #(ℕ → ({β : Ordinal.{0} // β < γ.1} → (K →₀ ℚ))) ≤ C := by
    intro γ
    let B := {β : Ordinal.{0} // β < γ.1}
    let eB : (ℕ → (B → (K →₀ ℚ))) ≃ (ULift.{1, 0} ℕ × B → (K →₀ ℚ)) :=
      (Equiv.ulift.arrowCongr (Equiv.refl _)).symm.trans (Equiv.curry _ _ _).symm
    have hB_le : #B ≤ (ℵ₀ : Cardinal.{1}) := by
      change #(Set.Iio γ.1) ≤ (ℵ₀ : Cardinal.{1})
      rw [Ordinal.cardinalMk_Iio]
      have hcard_lt : γ.1.card < α := Cardinal.lt_ord.mp γ.2.2
      have hcard_le : γ.1.card ≤ (ℵ₀ : Cardinal.{0}) := Order.lt_succ_iff.mp hcard_lt
      simpa using Cardinal.lift_le.{1, 0}.mpr hcard_le
    have hexp_le : #(ULift.{1, 0} ℕ × B) ≤ (ℵ₀ : Cardinal.{1}) := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_nat,
        Cardinal.lift_aleph0]
      exact (mul_le_mul' le_rfl hB_le).trans_eq Cardinal.aleph0_mul_aleph0
    rw [Cardinal.mk_congr eB, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    calc #(K →₀ ℚ) ^ #(ULift.{1, 0} ℕ × B)
        ≤ C ^ #(ULift.{1, 0} ℕ × B) := Cardinal.power_le_power_right hfinsupp_le
      _ ≤ C ^ (ℵ₀ : Cardinal.{1}) :=
        Cardinal.power_le_power_left ((Cardinal.aleph0_pos.trans_le hC_inf).ne') hexp_le
      _ = C := hC_pow
  calc #SeqK ≤ #RawK := Cardinal.mk_le_of_injective htoRaw_inj
    _ = Cardinal.sum (fun γ : Γ ↦ #(ℕ → ({β : Ordinal.{0} // β < γ.1} → (K →₀ ℚ)))) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : Γ ↦ C) := Cardinal.sum_le_sum _ _ hfiber_le
    _ = #Γ * C := by simp only [Cardinal.sum_const, Cardinal.lift_id]
    _ ≤ C * C := mul_le_mul' hΓ_le_C le_rfl
    _ = C := Cardinal.mul_eq_self hC_inf

/-- General obstruction to total stage selection $\lambda_\xi$ at $\alpha = \aleph_1$: for any
enumeration `g_seq` taking values in `BoundedTupleSeq (2 ^ 𝔠) [ω, ℵ₁.ord)`, Fodor's pressing
down lemma on $\mathfrak{c}^+ \le 2^{\mathfrak{c}}$ rules out any total stage selector
$\lambda : (2^{\mathfrak{c}}).\mathrm{ord} \to [\omega, (2^{\mathfrak{c}}).\mathrm{ord})$ and
monotone, limit-continuous chain $(K_\xi)$ satisfying
$|K_\xi| \le |\xi| + \mathrm{lift}\,\aleph_1$ choosing a distinct sequence supported in $K_\xi$
at every stage $\xi < (2^{\mathfrak{c}}).\mathrm{ord}$. -/
theorem not_exists_total_lambda_aleph_one
    (g_seq : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} →
      BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
        (Set.Ico Ordinal.omega0 (Order.succ (ℵ₀ : Cardinal.{0})).ord)) :
    ¬ ∃ (lam : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
          {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
            Ordinal.omega0 ≤ ξ.1})
        (K : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
          Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
      Monotone K ∧
      (∀ ξ, Order.IsSuccLimit ξ.1 → K ξ = ⋃ η : {η // η < ξ}, K η.1) ∧
      (∀ ξ, #(K ξ) ≤ #{η // η < ξ} + Cardinal.lift.{1, 0} (Order.succ (ℵ₀ : Cardinal.{0}))) ∧
      (∀ ξ, (g_seq (lam ξ)).totalSupport ⊆ K ξ ∧
        ∀ η < ξ, g_seq (lam ξ) ≠ g_seq (lam η)) := by
  classical
  rintro ⟨lam, K, hK_mono, hK_lim, hK_card, hlam⟩
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let α : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
  let κ : Cardinal.{0} := Order.succ (Cardinal.continuum : Cardinal.{0})
  have hα_gt : ℵ₀ < α := Order.lt_succ (ℵ₀ : Cardinal.{0})
  have hα_le_c : α ≤ Cardinal.continuum := Order.succ_le_of_lt Cardinal.aleph0_lt_continuum
  have hα_lt_μ : α < μ := hα_le_c.trans_lt (Cardinal.cantor Cardinal.continuum)
  have hα_ord_lt : α.ord < μ.ord := Cardinal.ord_lt_ord.mpr hα_lt_μ
  have hα_reg : α.IsRegular := Cardinal.isRegular_succ le_rfl
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ Cardinal.aleph0_lt_continuum.le
  have hκ_le_μ : κ ≤ μ := Order.succ_le_of_lt (Cardinal.cantor Cardinal.continuum)
  have hκ_ord_le : κ.ord ≤ μ.ord := Cardinal.ord_le_ord.mpr hκ_le_μ
  let toOrdI : κ.ord.ToType → I := fun x ↦
    ⟨(Ordinal.ToType.toOrd x).1, (Set.mem_Iio.mp (Ordinal.ToType.toOrd x).2).trans_le hκ_ord_le⟩
  have htoOrdI_strictMono : StrictMono toOrdI := fun x y hxy ↦ by
    change (Ordinal.ToType.toOrd x).1 < (Ordinal.ToType.toOrd y).1
    exact (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt.mpr hxy
  have hex_toOrdI : ∀ {x : κ.ord.ToType} {η : I}, η < toOrdI x → ∃ ζ < x, toOrdI ζ = η := by
    intro x η hη
    have hη_lt : η.1 < κ.ord :=
      (show η.1 < (Ordinal.ToType.toOrd x).1 from hη).trans
        (Set.mem_Iio.mp (Ordinal.ToType.toOrd x).2)
    let ζ : κ.ord.ToType := Ordinal.ToType.mk ⟨η.1, Set.mem_Iio.mpr hη_lt⟩
    have hζ_eq : toOrdI ζ = η := Subtype.ext <| by
      dsimp only [toOrdI, ζ, Ordinal.ToType.toOrd]
      rw [Ordinal.ToType.mk.symm_apply_apply]
    exact ⟨ζ, htoOrdI_strictMono.lt_iff_lt.mp (hζ_eq.symm ▸ hη), hζ_eq⟩
  let S : Set κ.ord.ToType :=
    {x : κ.ord.ToType | ∃ f : α.ord.ToType → κ.ord.ToType, StrictMono f ∧ IsLUB (Set.range f) x}
  have hS_stat : IsStationary S := ce_stationary_cof_aleph_one
  have hstep : ∀ x ∈ S, ∃ y < x, (g_seq (lam (toOrdI x))).totalSupport ⊆ K (toOrdI y) := by
    intro x hx
    obtain ⟨f, hf_mono, hf_lub⟩ := hx
    let toOrdα (β : α.ord.ToType) : Ordinal.{0} := (Ordinal.ToType.toOrd β).1
    have hα_nonempty : Nonempty α.ord.ToType :=
      Ordinal.nonempty_toType_iff.mpr hα_reg.ord_pos.ne'
    have hf_lt_x : ∀ β : α.ord.ToType, f β < x := by
      intro β
      have hnext_lt : toOrdα β + 1 < α.ord :=
        (Cardinal.isSuccLimit_ord hα_reg.aleph0_le).add_one_lt
          (Set.mem_Iio.mp (Ordinal.ToType.toOrd β).2)
      let β' : α.ord.ToType := Ordinal.ToType.mk ⟨toOrdα β + 1, Set.mem_Iio.mpr hnext_lt⟩
      have hβ_lt : β < β' := by
        have hord_lt : Ordinal.ToType.toOrd β < Ordinal.ToType.toOrd β' := by
          change toOrdα β < toOrdα β'
          rw [show toOrdα β' = toOrdα β + 1 from
            congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _),
            ← Order.succ_eq_add_one]
          exact Order.lt_succ _
        exact (Ordinal.ToType.mk (o := α.ord)).symm.lt_iff_lt.mp hord_lt
      exact (hf_mono hβ_lt).trans_le (hf_lub.1 ⟨β', rfl⟩)
    have hx_lim : Order.IsSuccLimit (toOrdI x).1 := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit (toOrdI x).1 with hz | ⟨o, ho⟩ | hlim
      · exfalso
        obtain ⟨β₀⟩ := hα_nonempty
        have hlt : (toOrdI (f β₀)).1 < 0 := hz ▸ htoOrdI_strictMono (hf_lt_x β₀)
        exact absurd hlt (not_lt.mpr zero_le)
      · exfalso
        have ho_lt : (⟨o, (Order.lt_succ o).trans (ho ▸ (toOrdI x).2)⟩ : I) < toOrdI x := by
          change o < (toOrdI x).1
          rw [← ho]
          exact Order.lt_succ o
        obtain ⟨y, hy_lt, hy_eq⟩ := hex_toOrdI ho_lt
        have hnot_ub : ¬ ∀ z ∈ Set.range f, z ≤ y := fun hub ↦ (hf_lub.2 hub).not_gt hy_lt
        push Not at hnot_ub
        obtain ⟨_, ⟨β, rfl⟩, hy_lt_f⟩ := hnot_ub
        have h1 : o < (toOrdI (f β)).1 := by
          have hord : (toOrdI y).1 < (toOrdI (f β)).1 := htoOrdI_strictMono hy_lt_f
          rwa [hy_eq] at hord
        have h2 : (toOrdI (f β)).1 < Order.succ o := by
          rw [ho]
          exact htoOrdI_strictMono (hf_lt_x β)
        exact h2.not_ge (Order.succ_le_of_lt h1)
      · exact hlim
    let s := g_seq (lam (toOrdI x))
    have hex_witness : ∀ θ : s.totalSupport, ∃ β : α.ord.ToType, θ.1 ∈ K (toOrdI (f β)) := by
      rintro ⟨θ, hθ_supp⟩
      have hθK : θ ∈ K (toOrdI x) := (hlam (toOrdI x)).1 hθ_supp
      rw [hK_lim (toOrdI x) hx_lim] at hθK
      obtain ⟨η, hηK⟩ := Set.mem_iUnion.mp hθK
      obtain ⟨ζ, hζ_lt, hζ_eq⟩ := hex_toOrdI η.2
      have hnot_ub : ¬ ∀ y ∈ Set.range f, y ≤ ζ := fun hub ↦ (hf_lub.2 hub).not_gt hζ_lt
      push Not at hnot_ub
      obtain ⟨_, ⟨β, rfl⟩, hζ_lt_f⟩ := hnot_ub
      exact ⟨β, hK_mono (htoOrdI_strictMono hζ_lt_f).le (hζ_eq.symm ▸ hηK)⟩
    choose βOf hθ_mem_K using hex_witness
    let B_ord : Set Ordinal.{0} := Set.range (fun θ : s.totalSupport ↦ toOrdα (βOf θ))
    have hB_lt : ∀ o ∈ B_ord, o < α.ord := by
      rintro _ ⟨θ, rfl⟩
      exact Set.mem_Iio.mp (Ordinal.ToType.toOrd (βOf θ)).2
    have hα_lift : (ℵ₀ : Cardinal.{1}) < Cardinal.lift.{1, 0} α := by
      have hlt : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1, 0} α :=
        Cardinal.lift_lt.mpr hα_gt
      rwa [Cardinal.lift_aleph0] at hlt
    have hB_card : #B_ord < (Ordinal.lift.{1, 0} α.ord).cof := by
      rw [← Ordinal.lift_cof, hα_reg.cof_ord]
      calc #B_ord ≤ #s.totalSupport := Cardinal.mk_range_le
        _ ≤ (ℵ₀ : Cardinal.{1}) := ce_card_totalSupport_le_aleph0 s
        _ < Cardinal.lift.{1, 0} α := hα_lift
    have hβ_sup_lt : sSup ((· + 1) '' B_ord) < α.ord :=
      Ordinal.sSup_add_one_lt_of_lt_cof hB_card hB_lt
    have hbdd : BddAbove ((· + 1) '' B_ord) := by
      refine ⟨α.ord, ?_⟩
      rintro _ ⟨o, ho, rfl⟩
      exact ((Cardinal.isSuccLimit_ord hα_reg.aleph0_le).add_one_lt (hB_lt o ho)).le
    let β_sup : α.ord.ToType :=
      Ordinal.ToType.mk ⟨sSup ((· + 1) '' B_ord), Set.mem_Iio.mpr hβ_sup_lt⟩
    have hβ_sup_ord : toOrdα β_sup = sSup ((· + 1) '' B_ord) :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    refine ⟨f β_sup, hf_lt_x β_sup, fun θ hθ ↦ ?_⟩
    let θS : s.totalSupport := ⟨θ, hθ⟩
    have hβ_le : βOf θS ≤ β_sup := by
      have h1 : toOrdα (βOf θS) ≤ sSup ((· + 1) '' B_ord) :=
        (show toOrdα (βOf θS) ≤ toOrdα (βOf θS) + 1 from le_self_add).trans
          (le_csSup hbdd ⟨_, ⟨θS, rfl⟩, rfl⟩)
      have hord_le : Ordinal.ToType.toOrd (βOf θS) ≤ Ordinal.ToType.toOrd β_sup := by
        change toOrdα (βOf θS) ≤ toOrdα β_sup
        exact hβ_sup_ord ▸ h1
      exact (Ordinal.ToType.mk (o := α.ord)).symm.le_iff_le.mp hord_le
    exact hK_mono (htoOrdI_strictMono.monotone (hf_mono.monotone hβ_le)) (hθ_mem_K θS)
  choose g hg_lt hg_supp using fun x : S ↦ hstep x.1 x.2
  let gTot : κ.ord.ToType → κ.ord.ToType := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else x
  have hgTot_reg : ∀ x ∈ S, gTot x < x := fun x hx ↦ by
    dsimp only [gTot]
    rw [dite_eq_left hx]
    exact hg_lt ⟨x, hx⟩
  have hRegOrd : IsRegularCardinalOrder κ.ord.ToType :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ_reg.cof_ord]⟩
  have hcof_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hκ_reg.cof_ord]
    exact (Cardinal.aleph0_lt_continuum.trans (Order.lt_succ _)).ne'
  obtain ⟨y₀, hE_stat⟩ := exists_isStationary_preimage_singleton hcof_ne hS_stat hgTot_reg
  let E : Set κ.ord.ToType := S ∩ gTot ⁻¹' {y₀}
  have hE_mk : #E = κ := by
    have htype : typeLT E = typeLT κ.ord.ToType :=
      Order.type_eq_of_isCofinal hE_stat.isCofinal
    calc #E = (typeLT E).card := (Ordinal.card_type _).symm
      _ = (typeLT κ.ord.ToType).card := congrArg Ordinal.card htype
      _ = #(κ.ord.ToType) := Ordinal.card_type _
      _ = κ := Cardinal.mk_ord_toType κ
  let K_star : Set I := K (toOrdI y₀) ∪ {θ : I | θ.1 < α.ord}
  let C : Cardinal.{1} := Cardinal.lift.{1, 0} Cardinal.continuum
  have hC_inf : (ℵ₀ : Cardinal.{1}) ≤ C :=
    Cardinal.aleph0_le_lift.mpr Cardinal.aleph0_lt_continuum.le
  have hy₀_lt_κ : (toOrdI y₀).1 < κ.ord :=
    Set.mem_Iio.mp (Ordinal.ToType.toOrd y₀).2
  have hy₀_seg_le : #{η : I // η < toOrdI y₀} ≤ C := by
    let eSeg : {η : I // η < toOrdI y₀} ≃ {θ : Ordinal.{0} // θ < (toOrdI y₀).1} :=
      { toFun := fun η ↦ ⟨η.1.1, η.2⟩
        invFun := fun θ ↦ ⟨⟨θ.1, θ.2.trans (toOrdI y₀).2⟩, θ.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr eSeg]
    change #(Set.Iio (toOrdI y₀).1) ≤ C
    rw [Ordinal.cardinalMk_Iio]
    exact Cardinal.lift_le.mpr (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hy₀_lt_κ))
  have hKy₀_le : #(K (toOrdI y₀)) ≤ C := by
    have hα_le_C : Cardinal.lift.{1, 0} α ≤ C := Cardinal.lift_le.mpr hα_le_c
    exact (hK_card (toOrdI y₀)).trans
      ((add_le_add hy₀_seg_le hα_le_C).trans_eq (Cardinal.add_eq_self hC_inf))
  have hhead_le : #{θ : I | θ.1 < α.ord} ≤ C := by
    let eK₀ : {θ : I | θ.1 < α.ord} ≃ {θ : Ordinal.{0} // θ < α.ord} :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.trans hα_ord_lt⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr eK₀, mk_Iio_ord_eq_lift α]
    exact Cardinal.lift_le.mpr hα_le_c
  have hK_star_le : #K_star ≤ C :=
    ((Cardinal.mk_union_le _ _).trans (add_le_add hKy₀_le hhead_le)).trans_eq
      (Cardinal.add_eq_self hC_inf)
  have hK_star_inf : Infinite K_star := by
    refine Infinite.of_injective (fun n : ℕ ↦ (⟨⟨(n : Ordinal.{0}),
      (Ordinal.natCast_lt_omega0 n).trans omega0_lt_two_pow_continuum_ord⟩,
      Or.inr ((Ordinal.natCast_lt_omega0 n).trans
        (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hα_gt))⟩ : K_star)) ?_
    intro a b h
    exact Nat.cast_injective (congrArg (fun x : K_star ↦ x.1.1) h)
  have hSeqK_le : #{s : BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord) //
      s.totalSupport ⊆ K_star} ≤ C :=
    ce_card_seq_subset_le_continuum K_star hK_star_inf hK_star_le
  have hE_sub : ∀ x ∈ E, (g_seq (lam (toOrdI x))).totalSupport ⊆ K_star := by
    intro x ⟨hxS, hx_eq⟩
    have hgx_eq : g ⟨x, hxS⟩ = y₀ := by
      have h1 : gTot x = g ⟨x, hxS⟩ := by
        dsimp only [gTot]
        rw [dite_eq_left hxS]
      exact h1.symm.trans hx_eq
    exact (hg_supp ⟨x, hxS⟩).trans (by rw [hgx_eq]; exact Set.subset_union_left)
  let F : ULift.{1, 0} E →
      {s : BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord) // s.totalSupport ⊆ K_star} :=
    fun x ↦ ⟨g_seq (lam (toOrdI x.down.1)), hE_sub x.down.1 x.down.2⟩
  have hF_inj : Function.Injective F := by
    intro x₁ x₂ h
    have hx_eq : g_seq (lam (toOrdI x₁.down.1)) = g_seq (lam (toOrdI x₂.down.1)) :=
      congrArg Subtype.val h
    rcases lt_trichotomy x₁.down.1 x₂.down.1 with hlt | heq | hgt
    · exact absurd hx_eq.symm ((hlam (toOrdI x₂.down.1)).2 _ (htoOrdI_strictMono hlt))
    · exact congrArg ULift.up (Subtype.ext heq)
    · exact absurd hx_eq ((hlam (toOrdI x₁.down.1)).2 _ (htoOrdI_strictMono hgt))
  have hκ_le_C : Cardinal.lift.{1, 0} κ ≤ C := calc
    Cardinal.lift.{1, 0} κ = Cardinal.lift.{1, 0} #E := by rw [hE_mk]
    _ = #(ULift.{1, 0} E) := (Cardinal.mk_uLift E).symm
    _ ≤ #{s : BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord) //
        s.totalSupport ⊆ K_star} := Cardinal.mk_le_of_injective hF_inj
    _ ≤ C := hSeqK_le
  exact hκ_le_C.not_gt (Cardinal.lift_lt.mpr (Order.lt_succ Cardinal.continuum))

/-- Unconditional non-vacuity witness showing that the input `g_seq` of
`not_exists_total_lambda_aleph_one` is inhabited by a `BoundedTupleSeq` family over
`[ω, ℵ₁.ord)` with nonempty total supports. -/
theorem exists_nonempty_total_lambda_obstruction_inputs :
    ∃ g_seq : {ξ : {θ : Ordinal.{0} //
          θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // Ordinal.omega0 ≤ ξ.1} →
        BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
          (Set.Ico Ordinal.omega0 (Order.succ (ℵ₀ : Cardinal.{0})).ord),
      ∀ ξ, (g_seq ξ).totalSupport.Nonempty := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let IGe : Type 1 := {ξ : I // Ordinal.omega0 ≤ ξ.1}
  let α : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
  have hα_gt : ℵ₀ < α := Order.lt_succ (ℵ₀ : Cardinal.{0})
  have hω_lt_α : Ordinal.omega0 < α.ord :=
    Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hα_gt
  have h0_lt_μ : (0 : Ordinal.{0}) < μ.ord :=
    Ordinal.omega0_pos.trans omega0_lt_two_pow_continuum_ord
  have h1_lt_μ : (1 : Ordinal.{0}) < μ.ord :=
    Ordinal.one_lt_omega0.trans omega0_lt_two_pow_continuum_ord
  let z : I := ⟨0, h0_lt_μ⟩
  let s₀ : BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord) :=
    { γ := ⟨Ordinal.omega0, ⟨le_rfl, hω_lt_α⟩⟩
      g := fun n _ ↦ Finsupp.single z ((n + 1 : ℕ) : ℚ)
      injective_g := fun n₁ n₂ h ↦ by
        have hev := DFunLike.congr_fun (congrFun h ⟨0, Ordinal.omega0_pos⟩) z
        simp only [Finsupp.single_eq_same] at hev
        exact Nat.succ.inj (Nat.cast_injective hev)
      exists_support_bound := ⟨1, h1_lt_μ, fun n _ θ hθ ↦ by
        rw [Finsupp.support_single z (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
          Finset.mem_singleton] at hθ
        subst hθ
        exact zero_lt_one⟩ }
  let g_seq : IGe → BoundedTupleSeq μ (Set.Ico Ordinal.omega0 α.ord) := fun _ ↦ s₀
  exact ⟨g_seq, fun _ ↦ ⟨z, (BoundedTupleSeq.mem_totalSupport_iff s₀ z).mpr
    ⟨0, ⟨0, Ordinal.omega0_pos⟩, Finsupp.mem_support_iff.mpr (by simp [s₀])⟩⟩⟩

/-- Disproof of total stage selection $\lambda_\xi$ in Lemma 4.6:
under ALL hypotheses of Section 4 (`hcard`, pairwise Rudin–Keisler incomparable selective
ultrafilters, repeated enumeration `g_seq` over $[\omega, \alpha.\mathrm{ord})$, and
`prop_alpha`'s data `A`, `Φ` including both bullets of item (iii)), at $\alpha = \aleph_1$
($\aleph_0 < \alpha < 2^{\mathfrak{c}}$) every stated hypothesis of `lema_alpha` and `prop_alpha`
holds, yet by Fodor's pressing down lemma on $\mathfrak{c}^+ \le 2^{\mathfrak{c}}$ no total map
$\lambda : (2^{\mathfrak{c}}).\mathrm{ord} \to [\omega, (2^{\mathfrak{c}}).\mathrm{ord})$ and
monotone, limit-continuous chain $(K_\xi)$ with $|K_\xi| \le |\xi| + \mathrm{lift}\,\alpha$ can
realize a distinct sequence supported in $K_\xi$ at every stage
$\xi < (2^{\mathfrak{c}}).\mathrm{ord}$. -/
theorem counterexample_lemaalpha_total_lambda
    (hcard : (2 : Cardinal.{0}) ^< ((2 : Cardinal.{0}) ^ Cardinal.continuum) =
      (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {ι : Type} (hι : #ι = (2 : Cardinal.{0}) ^ Cardinal.continuum)
    {p0 : ι → Ultrafilter ℕ} (hp0_sel : ∀ i, (p0 i).IsSelective)
    (hp0_inc : Ultrafilter.PairwiseRKIncomparable p0) :
    ∃ (α : Cardinal.{0}) (hα_gt : ℵ₀ < α) (hα_lt : α < (2 : Cardinal.{0}) ^ Cardinal.continuum)
      (p : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
        Ordinal.omega0 ≤ ξ.1} → Ultrafilter ℕ)
      (g_seq : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1} →
        BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
          (Set.Ico Ordinal.omega0 α.ord))
      (A : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
          Ordinal.omega0 ≤ ξ.1} →
        Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord})
      (Φ : ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →₀ ℚ) →+
        ({θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
          UnitAddCircle)),
      (∀ ξ, (p ξ).IsSelective) ∧
      Ultrafilter.PairwiseRKIncomparable p ∧
      (∀ ξ, (p ξ).IsFree) ∧
      (∀ (ξ : {ξ : {θ : Ordinal.{0} //
            θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // Ordinal.omega0 ≤ ξ.1})
          (n : ℕ) (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1})
          (θ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
        θ ∈ ((g_seq ξ).g n β).support → θ < ξ.1) ∧
      (∀ s : BoundedTupleSeq ((2 : Cardinal.{0}) ^ Cardinal.continuum)
          (Set.Ico Ordinal.omega0 α.ord),
        #{ξ : {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
            Ordinal.omega0 ≤ ξ.1} | g_seq ξ = s} =
          Cardinal.lift.{1, 0} ((2 : Cardinal.{0}) ^ Cardinal.continuum)) ∧
      Pairwise (Disjoint on A) ∧
      (∀ ξ, ∀ a ∈ A ξ, α.ord ≤ a.1) ∧
      (∀ ξ, #(A ξ) < Cardinal.lift.{1, 0} α) ∧
      Function.Injective Φ ∧
      (∀ (ξ : {ξ : {θ : Ordinal.{0} //
            θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} // Ordinal.omega0 ≤ ξ.1})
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
      (∀ (q₁ q₂ : Ultrafilter ℕ), q₁ ≠ q₂ →
        ∀ (β₀ γ₀ β₁ γ₁ : Ordinal.{0}),
          Order.IsSuccPrelimit β₀ → Order.IsSuccPrelimit γ₀ →
          Order.IsSuccPrelimit β₁ → Order.IsSuccPrelimit γ₁ →
          ∀ (hβ₀ : β₀ < α.ord) (hγ₀ : γ₀ < α.ord) (hβ₁ : β₁ < α.ord) (hγ₁ : γ₁ < α.ord),
          β₀ ≠ γ₀ → β₁ ≠ γ₁ →
          ((q₁ : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_gt.le hβ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) +
            Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_gt.le hγ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
          (q₂ : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_gt.le hβ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) +
            Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_gt.le hγ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ∧
          (q₁ : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₀ + n, (add_natCast_lt_ord hα_gt.le hβ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
            Φ (chi ⟨γ₀ + n, (add_natCast_lt_ord hα_gt.le hγ₀ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
          (q₂ : Filter ℕ).limUnder (fun n : ℕ ↦
            Φ (chi ⟨β₁ + n, (add_natCast_lt_ord hα_gt.le hβ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩) -
            Φ (chi ⟨γ₁ + n, (add_natCast_lt_ord hα_gt.le hγ₁ n).trans
              (Cardinal.ord_lt_ord.mpr hα_lt)⟩)))) ∧
      (∀ (q : Ultrafilter ℕ) (β γ : Ordinal.{0}),
        Order.IsSuccPrelimit β → Order.IsSuccPrelimit γ →
        ∀ (hβ : β < α.ord) (hγ : γ < α.ord), β ≠ γ →
        (q : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨β + n, (add_natCast_lt_ord hα_gt.le hβ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩)) ≠
        (q : Filter ℕ).limUnder (fun n : ℕ ↦
          Φ (chi ⟨γ + n, (add_natCast_lt_ord hα_gt.le hγ n).trans
            (Cardinal.ord_lt_ord.mpr hα_lt)⟩))) ∧
      (¬ ∃ (lam : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
            {ξ : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} //
              Ordinal.omega0 ≤ ξ.1})
          (K : {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord} →
            Set {θ : Ordinal.{0} // θ < ((2 : Cardinal.{0}) ^ Cardinal.continuum).ord}),
        Monotone K ∧
        (∀ ξ, Order.IsSuccLimit ξ.1 → K ξ = ⋃ η : {η // η < ξ}, K η.1) ∧
        (∀ ξ, #(K ξ) ≤ #{η // η < ξ} + Cardinal.lift.{1, 0} α) ∧
        (∀ ξ, (g_seq (lam ξ)).totalSupport ⊆ K ξ ∧
          ∀ η < ξ, g_seq (lam ξ) ≠ g_seq (lam η))) := by
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ Cardinal.continuum
  let M : Cardinal.{1} := Cardinal.lift.{1, 0} μ
  let I : Type 1 := {θ : Ordinal.{0} // θ < μ.ord}
  let IGe : Type 1 := {ξ : I // Ordinal.omega0 ≤ ξ.1}
  have hIGe_mk : #IGe = M := by
    refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq (mk_Iio_ord_eq_lift μ)) ?_
    dsimp only [M]
    rw [← mk_Iio_ord_eq_lift μ]
    refine Cardinal.mk_le_of_injective
      (f := fun θ : I ↦ (⟨⟨Ordinal.omega0 + θ.1,
        Ordinal.isPrincipal_add_ord aleph0_lt_two_pow_continuum.le
          omega0_lt_two_pow_continuum_ord θ.2⟩, le_self_add⟩ : IGe)) ?_
    intro a b h
    exact Subtype.ext (add_left_cancel (congrArg (fun x : IGe ↦ x.1.1) h))
  have hι_mk : #(ULift.{1, 0} ι) = M := by rw [Cardinal.mk_uLift, hι]
  obtain ⟨e_p⟩ := Cardinal.eq.mp (hIGe_mk.trans hι_mk.symm)
  let p : IGe → Ultrafilter ℕ := fun ξ ↦ p0 (e_p ξ).down
  have hp_sel : ∀ ξ, (p ξ).IsSelective := fun ξ ↦ hp0_sel (e_p ξ).down
  have hp_inc : Ultrafilter.PairwiseRKIncomparable p := fun ξ₁ ξ₂ hne ↦
    hp0_inc (fun h ↦ hne (e_p.injective (ULift.down_injective h)))
  have hp_free : ∀ ξ, (p ξ).IsFree := fun ξ ↦ (hp_sel ξ).isFree
  let α : Cardinal.{0} := Order.succ (ℵ₀ : Cardinal.{0})
  have hα_gt : ℵ₀ < α := Order.lt_succ (ℵ₀ : Cardinal.{0})
  have hα_lt : α < μ :=
    (Order.succ_le_of_lt Cardinal.aleph0_lt_continuum).trans_lt (Cardinal.cantor _)
  have hα_ord_lt : α.ord < μ.ord := Cardinal.ord_lt_ord.mpr hα_lt
  let Γ : Set Ordinal.{0} := Set.Ico Ordinal.omega0 α.ord
  have hΓ : ∀ γ ∈ Γ, #{β : Ordinal.{0} // β < γ} < M := fun γ hγ ↦
    mk_Iio_lt_lift_of_lt_ord (hγ.2.trans hα_ord_lt)
  have hne : ∃ γ ∈ Γ, 0 < γ :=
    ⟨Ordinal.omega0, ⟨le_rfl, Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hα_gt⟩,
      Ordinal.omega0_pos⟩
  obtain ⟨g_seq, hg_supp, hg_rep, _⟩ := exists_two_pow_c_repeated_enumeration hcard hΓ hne
  obtain ⟨A, Φ, hA_disj, hA_alpha, hA_card, hΦ_inj, hΦ_plim, hΦ_pres, hΦ_sep_pair,
      hΦ_sep_single⟩ :=
    prop_alpha hcard hα_gt.le hα_lt hp_sel hp_inc (fun ξ ↦ widenTupleSeq (g_seq ξ)) hg_supp
  have hΦ_plim' : ∀ (ξ : IGe) (β : {β : Ordinal.{0} // β < (g_seq ξ).γ.1}),
      ∃ y ∈ (suppSubmodule ((g_seq ξ).totalSupport ∪ A ξ)).toAddSubgroup.map Φ,
        Filter.Tendsto (fun n ↦ Φ ((g_seq ξ).g n β)) (p ξ : Filter ℕ) (𝓝 y) := by
    intro ξ β
    have h := hΦ_plim ξ β
    rw [totalSupport_widenTupleSeq] at h
    exact h
  exact ⟨α, hα_gt, hα_lt, p, g_seq, A, Φ, hp_sel, hp_inc, hp_free, hg_supp, hg_rep, hA_disj,
    hA_alpha, hA_card, hΦ_inj, hΦ_plim', hΦ_pres, hΦ_sep_pair, hΦ_sep_single,
    not_exists_total_lambda_aleph_one g_seq⟩

end CounterexampleLemaalphaTotalLambda

end Papers.arxiv_2210_08688
