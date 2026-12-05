module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Beideman, Karthekeyan
   Chandrasekaran, Weihang Wang, "Approximate minimum cuts and their enumeration",
   arXiv:2211.16747, https://arxiv.org/abs/2211.16747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16747.Uncrossing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unique Minimum Terminal-Cut Characterization and Enumeration of Approximate Minimum Cuts

This module formalizes Section 2 and Remark 1.1 of Beideman, Chandrasekaran, and Wang
(`arXiv:2211.16747`), proving every result unconditionally under standard Lean axioms:

- **Proposition 2.1** (, `unique_min_terminal_cut_of_transversal`),
- **Claim 2.1** (,
  `cutVal_le_and_mem_of_sourceMinimal`),
- **Lemma 2.1** (, `card_minimal_transversal_le`),
- **Theorem 2.1** (, `exists_source_terminals_unique_min_cut`),
- **Corollary 2.1** (, `exists_sink_terminals_unique_min_cut`),
- **Theorem 1.1** (, `exists_terminals_unique_min_cut`),
- **Remark 1.1** (`card_approxMinCuts_le_rpow`, `card_smallTerminalPairs_le_rpow`,
  `enumeratedApproxMinCuts_eq_approxMinCuts`): the `n^(4α + 2)` count bound and deterministic
  enumeration via at most `n^(4α + 2)` minimum `(S, T)`-terminal cut computations.

## Main definitions

- `Papers.arxiv_2211_16747.cheapSupersets`: the family
  `𝒞 = {Q ⊂neq V | Uᶜ ⊂neq Q, d(Q) ≤ d(U)}`.
- `Papers.arxiv_2211_16747.IsTransversal`, `Papers.arxiv_2211_16747.IsMinimalTransversal`:
  transversals and inclusion-minimal transversals of a set family inside `U`.
- `Papers.arxiv_2211_16747.approxMinCuts`: the finset of all `α`-approximate minimum cuts.
- `Papers.arxiv_2211_16747.smallTerminalPairs`: disjoint nonempty pairs `(S, T)` of sizes at
  most `k`.

## Main results

- `Papers.arxiv_2211_16747.exists_source_terminals_unique_min_cut`: Theorem 2.1.
- `Papers.arxiv_2211_16747.exists_sink_terminals_unique_min_cut`: Corollary 2.1.
- `Papers.arxiv_2211_16747.exists_terminals_unique_min_cut`: Theorem 1.1.
- `Papers.arxiv_2211_16747.card_approxMinCuts_le_rpow`: Remark 1.1 count bound `n^(4α + 2)`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2211_16747

section Transversals

variable {V : Type*}

/-- The collection `𝒞 := {Q ⊂neq V : Uᶜ ⊂neq Q, d(Q) ≤ d(U)}` from the proof of Theorem 2.1. -/
noncomputable def cheapSupersets [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (U : Finset V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun Q : Finset V ↦
    Uᶜ ⊂ Q ∧ Q ≠ Finset.univ ∧ cutVal G c Q ≤ cutVal G c U

/-- Membership characterization of `cheapSupersets G c U`. -/
theorem mem_cheapSupersets_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} {U Q : Finset V} :
    Q ∈ cheapSupersets G c U ↔ Uᶜ ⊂ Q ∧ Q ≠ Finset.univ ∧ cutVal G c Q ≤ cutVal G c U := by
  classical
  unfold cheapSupersets
  simp

/-- `S` is a *transversal* (hitting set) of a collection `𝒞` of subsets of `V`. -/
def IsTransversal (𝒞 : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ Q ∈ 𝒞, ∃ v ∈ S, v ∈ Q

/-- `S ⊆ U` is an inclusion-*minimal transversal* of `𝒞` inside `U`. -/
def IsMinimalTransversal (U : Finset V) (𝒞 : Finset (Finset V)) (S : Finset V) : Prop :=
  S ⊆ U ∧ IsTransversal 𝒞 S ∧ ∀ S' : Finset V, S' ⊂ S → ¬ IsTransversal 𝒞 S'

/-- Characterization of `IsMinimalTransversal`. -/
theorem isMinimalTransversal_iff {U : Finset V} {𝒞 : Finset (Finset V)} {S : Finset V} :
    IsMinimalTransversal U 𝒞 S ↔
      S ⊆ U ∧ IsTransversal 𝒞 S ∧ ∀ S' : Finset V, S' ⊂ S → ¬ IsTransversal 𝒞 S' := Iff.rfl

/-- Every transversal of a nonempty collection is nonempty. -/
theorem IsTransversal.nonempty {𝒞 : Finset (Finset V)} {S : Finset V}
    (h𝒞 : 𝒞.Nonempty) (hS : IsTransversal 𝒞 S) : S.Nonempty := by
  obtain ⟨Q, hQ⟩ := h𝒞
  obtain ⟨v, hvS, _⟩ := hS Q hQ
  exact ⟨v, hvS⟩

/-- Every element `u` of a minimal transversal `S` has a private witness set `B ∈ 𝒞` with
`S ∩ B = {u}`. -/
theorem IsMinimalTransversal.exists_private_set [DecidableEq V] {U : Finset V}
    {𝒞 : Finset (Finset V)} {S : Finset V} (hmin : IsMinimalTransversal U 𝒞 S)
    {u : V} (hu : u ∈ S) : ∃ B ∈ 𝒞, S ∩ B = {u} := by
  have hnot : ¬ IsTransversal 𝒞 (S.erase u) := hmin.2.2 (S.erase u) (Finset.erase_ssubset hu)
  unfold IsTransversal at hnot
  push Not at hnot
  obtain ⟨B, hB𝒞, hB_disj⟩ := hnot
  obtain ⟨w, hwS, hwB⟩ := hmin.2.1 B hB𝒞
  have hwu : w = u := by_contra fun hne ↦ hB_disj w (Finset.mem_erase.mpr ⟨hne, hwS⟩) hwB
  refine ⟨B, hB𝒞, Finset.Subset.antisymm (fun x hx ↦ ?_)
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hu, hwu ▸ hwB⟩))⟩
  rw [Finset.mem_inter] at hx
  exact Finset.mem_singleton.mpr
    (by_contra fun hne ↦ hB_disj x (Finset.mem_erase.mpr ⟨hne, hx.1⟩) hx.2)

/-- `U` itself is a transversal of `cheapSupersets G c U`. -/
theorem isTransversal_self_cheapSupersets [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) (U : Finset V) : IsTransversal (cheapSupersets G c U) U := by
  intro Q hQ
  rw [mem_cheapSupersets_iff] at hQ
  obtain ⟨v, hvQ, hvUc⟩ := Finset.exists_of_ssubset hQ.1
  exact ⟨v, by simpa using hvUc, hvQ⟩

/-- Existence of a minimal transversal `S ⊆ U` of `cheapSupersets G c U`. -/
theorem exists_isMinimalTransversal_cheapSupersets [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : Sym2 V → ℝ) (U : Finset V) :
    ∃ S : Finset V, IsMinimalTransversal U (cheapSupersets G c U) S := by
  classical
  let 𝒯 := U.powerset.filter fun S ↦ IsTransversal (cheapSupersets G c U) S
  have hU_mem : U ∈ 𝒯 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, isTransversal_self_cheapSupersets G c U⟩
  obtain ⟨S, hS𝒯, hSmin⟩ := 𝒯.exists_min_image Finset.card ⟨U, hU_mem⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS𝒯
  refine ⟨S, hS𝒯.1, hS𝒯.2, fun S' hS'S hS'T ↦ ?_⟩
  have hS'mem : S' ∈ 𝒯 := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hS'S.subset.trans hS𝒯.1), hS'T⟩
  exact not_lt_of_ge (hSmin S' hS'mem) (Finset.card_lt_card hS'S)

end Transversals

section SectionTwoProofs

variable {V : Type*}

/-- **Proposition 2.1**: when `𝒞 = cheapSupersets G c U` is nonempty
and `S ⊆ U` is a transversal of `𝒞`, `(U, Uᶜ)` is the unique minimum `(S, Uᶜ)`-terminal cut. -/
theorem unique_min_terminal_cut_of_transversal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) {U S : Finset V} (hU : IsCut U)
    (h𝒞 : (cheapSupersets G c U).Nonempty) (hSU : S ⊆ U)
    (hS : IsTransversal (cheapSupersets G c U) S) :
    IsUniqueMinTerminalCut G c S Uᶜ U := by
  have hS_ne : S.Nonempty := hS.nonempty h𝒞
  have hUc_ne : Uᶜ.Nonempty := hU.compl.nonempty
  have hSUc_disj : Disjoint S Uᶜ := disjoint_compl_right.mono_left hSU
  have hU_term : IsTerminalCut S Uᶜ U :=
    isTerminalCut_iff.mpr ⟨hS_ne, hUc_ne, hSU, disjoint_compl_right⟩
  have huniq : ∀ W : Finset V, IsMinTerminalCut G c S Uᶜ W → W = U := by
    intro W hW
    by_contra hWU
    have hW_sub : W ⊆ U := by
      intro v hvW
      by_contra hvU
      exact Finset.disjoint_left.mp hW.terminal.disjoint hvW (Finset.mem_compl.mpr hvU)
    have hUc_ssub : Uᶜ ⊂ Wᶜ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.compl_subset_compl.mpr hW_sub, fun h ↦ hWU (compl_injective h.symm)⟩
    have hWc_ne_univ : Wᶜ ≠ Finset.univ := by
      intro h
      obtain ⟨w, hw⟩ := hW.terminal.isCut.nonempty
      exact Finset.mem_compl.mp (h ▸ Finset.mem_univ w) hw
    have hWc_le : cutVal G c Wᶜ ≤ cutVal G c U := by
      rw [cutVal_compl]
      exact hW.le hU_term
    have hWc_mem : Wᶜ ∈ cheapSupersets G c U :=
      mem_cheapSupersets_iff.mpr ⟨hUc_ssub, hWc_ne_univ, hWc_le⟩
    obtain ⟨v, hvS, hvWc⟩ := hS Wᶜ hWc_mem
    exact Finset.mem_compl.mp hvWc (hW.terminal.subset hvS)
  obtain ⟨W₀, hW₀⟩ := exists_isMinTerminalCut G c hS_ne hUc_ne hSUc_disj
  exact isUniqueMinTerminalCut_iff.mpr ⟨huniq W₀ hW₀ ▸ hW₀, huniq⟩

/-- **Claim 2.1**: for a minimal transversal
`S ⊆ U` of `𝒞 = cheapSupersets G c U` with `|S| ≥ 2`, if `(Aᶜ, A)` is the source-minimal minimum
`(S \ {u}, Uᶜ)`-terminal cut for `u ∈ S`, then `d(A) ≤ d(U)`, `u ∈ A`, and `A ∈ 𝒞`. -/
theorem cutVal_le_and_mem_of_sourceMinimal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Sym2 V → ℝ) {U S : Finset V} (hU : IsCut U)
    (hminS : IsMinimalTransversal U (cheapSupersets G c U) S) (hS2 : 2 ≤ #S)
    {u : V} (hu : u ∈ S) {A : Finset V}
    (hA : IsSourceMinimalMinTerminalCut G c (S.erase u) Uᶜ Aᶜ) :
    cutVal G c A ≤ cutVal G c U ∧ u ∈ A ∧ A ∈ cheapSupersets G c U := by
  obtain ⟨B, hB𝒞, hSB⟩ := hminS.exists_private_set hu
  rw [mem_cheapSupersets_iff] at hB𝒞
  have hSe_ne : (S.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
  have hUc_ne : Uᶜ.Nonempty := hU.compl.nonempty
  have hBc_term : IsTerminalCut (S.erase u) Uᶜ Bᶜ := by
    refine isTerminalCut_iff.mpr ⟨hSe_ne, hUc_ne, fun x hx ↦ Finset.mem_compl.mpr fun hxB ↦ ?_,
      Finset.disjoint_left.mpr fun x hxBc hxUc ↦ Finset.mem_compl.mp hxBc (hB𝒞.1.subset hxUc)⟩
    rw [Finset.mem_erase] at hx
    have : x ∈ S ∩ B := Finset.mem_inter.mpr ⟨hx.2, hxB⟩
    rw [hSB, Finset.mem_singleton] at this
    exact hx.1 this
  have hA_le_B : cutVal G c A ≤ cutVal G c B := by
    simpa only [cutVal_compl] using hA.isMin.le hBc_term
  have hA_le_U : cutVal G c A ≤ cutVal G c U := hA_le_B.trans hB𝒞.2.2
  have hUc_sub_A : Uᶜ ⊆ A := by
    intro x hxUc
    by_contra hxA
    exact Finset.disjoint_left.mp hA.isMin.terminal.disjoint (Finset.mem_compl.mpr hxA) hxUc
  have hA_ne_univ : A ≠ Finset.univ := by
    obtain ⟨w, hw⟩ := hSe_ne
    intro hAuniv
    have hwAc : w ∈ Aᶜ := hA.isMin.terminal.subset hw
    rw [hAuniv, Finset.compl_univ] at hwAc
    exact Finset.notMem_empty w hwAc
  have hA_ne_Uc : A ≠ Uᶜ := by
    intro hAUc
    have hAc_eq : Aᶜ = U := by rw [hAUc, compl_compl]
    have hBc_min : IsMinTerminalCut G c (S.erase u) Uᶜ Bᶜ := by
      refine isMinTerminalCut_iff.mpr ⟨hBc_term, fun W hW ↦ ?_⟩
      calc cutVal G c Bᶜ = cutVal G c B := cutVal_compl G c B
        _ ≤ cutVal G c U := hB𝒞.2.2
        _ = cutVal G c Aᶜ := by rw [hAc_eq]
        _ ≤ cutVal G c W := hA.isMin.le hW
    have hsub : U ⊆ Bᶜ := hAc_eq ▸ hA.subset_of_isMin hBc_min
    have hB_sub : B ⊆ Uᶜ := fun x hxB ↦
      Finset.mem_compl.mpr fun hxU ↦ Finset.mem_compl.mp (hsub hxU) hxB
    exact hB𝒞.1.not_subset hB_sub
  have hA_mem : A ∈ cheapSupersets G c U :=
    mem_cheapSupersets_iff.mpr
      ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hUc_sub_A, hA_ne_Uc.symm⟩, hA_ne_univ, hA_le_U⟩
  obtain ⟨w, hwS, hwA⟩ := hminS.2.1 A hA_mem
  have hwu : w = u := by
    by_contra hne
    have hwAc : w ∈ Aᶜ := hA.isMin.terminal.subset (Finset.mem_erase.mpr ⟨hne, hwS⟩)
    exact Finset.mem_compl.mp hwAc hwA
  exact ⟨hA_le_U, hwu ▸ hwA, hA_mem⟩

/-- **Lemma 2.1**: for a connected graph with positive edge costs
and an `α`-approximate minimum cut `(U, Uᶜ)` (`α ≥ 1`), any minimal transversal `S ⊆ U` of
`cheapSupersets G c U` satisfies `|S| ≤ ⌊2α⌋ + 1`. -/
theorem card_minimal_transversal_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) {U S : Finset V} (hU : IsApproxMinCut G c α U)
    (hminS : IsMinimalTransversal U (cheapSupersets G c U) S) :
    #S ≤ ⌊2 * α⌋₊ + 1 := by
  by_contra hgt
  have hp_ge : ⌊2 * α⌋₊ + 2 ≤ #S := by omega
  have hfloor2 : 2 ≤ ⌊2 * α⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  set p := #S
  have hp2 : 2 ≤ p := by omega
  have hpm1_ge2 : 2 ≤ p - 1 := by omega
  let e : Fin p ≃ S := S.equivFin.symm
  let uAll : Fin p → V := fun i ↦ (e i : V)
  let uLast : V := uAll ⟨p - 1, by omega⟩
  let R : Finset V := {uLast}
  let u : Fin (p - 1) → V := fun i ↦ uAll ⟨i.1, by omega⟩
  have huAll_inj : Function.Injective uAll := Subtype.coe_injective.comp e.injective
  have hu_mem_S : ∀ i : Fin (p - 1), u i ∈ S := fun i ↦ (e ⟨i.1, by omega⟩).2
  have huLast_mem_S : uLast ∈ S := (e ⟨p - 1, by omega⟩).2
  have hu_mem_UR : ∀ i : Fin (p - 1), u i ∈ U \ R := fun i ↦ by
    refine Finset.mem_sdiff.mpr ⟨hminS.1 (hu_mem_S i), fun h ↦ ?_⟩
    have heq : (⟨i.1, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ :=
      huAll_inj (Finset.mem_singleton.mp h)
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  have hSR_eq : (Finset.univ.image u) ∪ R = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, R,
      Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact hu_mem_S i
      · exact huLast_mem_S
    · intro hvS
      let idx := e.symm ⟨v, hvS⟩
      have hv_eq : uAll idx = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hvS⟩)
      by_cases hlt : idx.1 < p - 1
      · exact Or.inl ⟨⟨idx.1, hlt⟩, hv_eq⟩
      · have hidx_eq : idx = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (by rw [← hv_eq, hidx_eq])
  have hc_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ c e := fun e he ↦ (hc e he).le
  have hSe_disj : ∀ i : Fin (p - 1), Disjoint (S.erase (u i)) Uᶜ := fun i ↦
    disjoint_compl_right.mono_left (Finset.erase_subset (u i) S |>.trans hminS.1)
  let A : Fin (p - 1) → Finset V := fun i ↦
    (sourceMinimalMinTerminalCut G hc_nonneg (hSe_disj i))ᶜ
  have hSe_ne : ∀ i : Fin (p - 1), (S.erase (u i)).Nonempty := fun i ↦ by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (hu_mem_S i)]; omega
  have hA_src : ∀ i : Fin (p - 1),
      IsSourceMinimalMinTerminalCut G c (S.erase (u i)) Uᶜ (A i)ᶜ := fun i ↦ by
    simpa only [A, compl_compl] using
      isSourceMinimalMinTerminalCut_sourceMinimalMinTerminalCut G hc_nonneg
        (hSe_ne i) hU.isCut.compl.nonempty (hSe_disj i)
  have hclaim : ∀ i : Fin (p - 1), cutVal G c (A i) ≤ cutVal G c U ∧ u i ∈ A i := fun i ↦ by
    have hc' := cutVal_le_and_mem_of_sourceMinimal G c hU.isCut hminS hp2 (hu_mem_S i) (hA_src i)
    exact ⟨hc'.1, hc'.2.1⟩
  have hAmin : ∀ i : Fin (p - 1),
      IsMinTerminalCut G c (((Finset.univ.image u) ∪ R) \ {u i}) Uᶜ (A i)ᶜ := fun i ↦ by
    rw [hSR_eq, Finset.sdiff_singleton_eq_erase]
    exact (hA_src i).isMin
  have huniq : ∀ i : Fin (p - 1), u i ∈ A i ∧ ∀ j : Fin (p - 1), j ≠ i → u i ∉ A j := by
    intro i
    refine ⟨(hclaim i).2, fun j hji hui ↦ ?_⟩
    have hui_ne : u i ≠ u j := fun h ↦ by
      have heq := congrArg Fin.val (huAll_inj h)
      exact hji (Fin.ext heq.symm)
    have hmem : u i ∈ S.erase (u j) := Finset.mem_erase.mpr ⟨hui_ne, hu_mem_S i⟩
    exact Finset.mem_compl.mp ((hA_src j).isMin.terminal.subset hmem) hui
  obtain ⟨hpart, hsigma⟩ :=
    uncrossing_lemma G hc_nonneg hpm1_ge2 (Finset.singleton_nonempty uLast) hU.isCut.ne_univ
      hu_mem_UR hAmin huniq
  have hsum_le : ∑ i : Fin (p - 1), cutVal G c (uncrossingY A i) ≤ 2 * α * minCutVal G c := by
    have h01 : (⟨0, by omega⟩ : Fin (p - 1)) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
    calc ∑ i : Fin (p - 1), cutVal G c (uncrossingY A i)
        ≤ sigmaVal G c (uncrossingY A) (uncrossingW A) (uncrossingZ A) :=
          sum_cutVal_le_sigmaVal G hc_nonneg hpart
      _ ≤ cutVal G c (A ⟨0, by omega⟩) + cutVal G c (A ⟨1, by omega⟩) :=
          hsigma ⟨0, by omega⟩ ⟨1, by omega⟩ h01
      _ ≤ cutVal G c U + cutVal G c U :=
          add_le_add (hclaim ⟨0, by omega⟩).1 (hclaim ⟨1, by omega⟩).1
      _ ≤ α * minCutVal G c + α * minCutVal G c := add_le_add hU.cutVal_le hU.cutVal_le
      _ = 2 * α * minCutVal G c := by ring
  have hsum_ge : ((p - 1 : ℕ) : ℝ) * minCutVal G c ≤
      ∑ i : Fin (p - 1), cutVal G c (uncrossingY A i) := by
    calc ((p - 1 : ℕ) : ℝ) * minCutVal G c
        = ∑ _ : Fin (p - 1), minCutVal G c := by simp
      _ ≤ ∑ i : Fin (p - 1), cutVal G c (uncrossingY A i) :=
          Finset.sum_le_sum fun i _ ↦ minCutVal_le_cutVal G c (hpart.isCut_part i)
  have : Nontrivial V := hU.isCut.nontrivial
  have hlam_pos : 0 < minCutVal G c := minCutVal_pos hG hc
  have hpm1_le : ((p - 1 : ℕ) : ℝ) ≤ 2 * α :=
    le_of_mul_le_mul_right (hsum_ge.trans hsum_le) hlam_pos
  have h2α_lt : 2 * α < ((p - 1 : ℕ) : ℝ) := by
    have hlt : 2 * α < (⌊2 * α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * α)
    have hnat : ⌊2 * α⌋₊ + 1 ≤ p - 1 := by omega
    have hcast : ((⌊2 * α⌋₊ + 1 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rw [Nat.cast_add, Nat.cast_one] at hcast
    linarith
  linarith

/-- **Theorem 2.1**: for every `α`-approximate minimum cut `(U, Uᶜ)`
(`α ≥ 1`) in a connected graph with positive edge costs, there exists a nonempty subset `S ⊆ U`
with `|S| ≤ ⌊2α⌋ + 1` such that `(U, Uᶜ)` is the unique minimum `(S, Uᶜ)`-terminal cut. -/
theorem exists_source_terminals_unique_min_cut [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) {U : Finset V} (hU : IsApproxMinCut G c α U) :
    ∃ S : Finset V, S.Nonempty ∧ S ⊆ U ∧ #S ≤ ⌊2 * α⌋₊ + 1 ∧
      IsUniqueMinTerminalCut G c S Uᶜ U := by
  by_cases h𝒞 : (cheapSupersets G c U).Nonempty
  · obtain ⟨S, hminS⟩ := exists_isMinimalTransversal_cheapSupersets G c U
    exact ⟨S, hminS.2.1.nonempty h𝒞, hminS.1,
      card_minimal_transversal_le hG hc hα hU hminS,
      unique_min_terminal_cut_of_transversal G c hU.isCut h𝒞 hminS.1 hminS.2.1⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h𝒞
    obtain ⟨x, hxU⟩ := hU.isCut.nonempty
    refine ⟨{x}, Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxU,
      by simp, ?_⟩
    have hterm : IsTerminalCut {x} Uᶜ U :=
      isTerminalCut_iff.mpr ⟨Finset.singleton_nonempty x, hU.isCut.compl.nonempty,
        Finset.singleton_subset_iff.mpr hxU, disjoint_compl_right⟩
    have huniq : ∀ W : Finset V, IsMinTerminalCut G c {x} Uᶜ W → W = U := by
      intro W hW
      by_contra hWU
      have hW_sub : W ⊆ U := fun v hvW ↦ by_contra fun hvU ↦
        Finset.disjoint_left.mp hW.terminal.disjoint hvW (Finset.mem_compl.mpr hvU)
      have hUc_ssub : Uᶜ ⊂ Wᶜ :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.compl_subset_compl.mpr hW_sub, fun h ↦ hWU (compl_injective h.symm)⟩
      have hWc_ne_univ : Wᶜ ≠ Finset.univ := by
        intro h
        obtain ⟨w, hw⟩ := hW.terminal.isCut.nonempty
        exact Finset.mem_compl.mp (h ▸ Finset.mem_univ w) hw
      have hWc_le : cutVal G c Wᶜ ≤ cutVal G c U := by
        rw [cutVal_compl]; exact hW.le hterm
      have hmem : Wᶜ ∈ cheapSupersets G c U :=
        mem_cheapSupersets_iff.mpr ⟨hUc_ssub, hWc_ne_univ, hWc_le⟩
      rw [h𝒞] at hmem
      exact Finset.notMem_empty Wᶜ hmem
    obtain ⟨W₀, hW₀⟩ := exists_isMinTerminalCut G c (Finset.singleton_nonempty x)
      hU.isCut.compl.nonempty
      (disjoint_compl_right.mono_left (Finset.singleton_subset_iff.mpr hxU))
    exact isUniqueMinTerminalCut_iff.mpr ⟨huniq W₀ hW₀ ▸ hW₀, huniq⟩

/-- **Corollary 2.1**: for every `α`-approximate minimum cut `(U, Uᶜ)`
(`α ≥ 1`) in a connected graph with positive edge costs, there exists a nonempty subset `T ⊆ Uᶜ`
with `|T| ≤ ⌊2α⌋ + 1` such that `(U, Uᶜ)` is the unique minimum `(U, T)`-terminal cut. -/
theorem exists_sink_terminals_unique_min_cut [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) {U : Finset V} (hU : IsApproxMinCut G c α U) :
    ∃ T : Finset V, T.Nonempty ∧ T ⊆ Uᶜ ∧ #T ≤ ⌊2 * α⌋₊ + 1 ∧
      IsUniqueMinTerminalCut G c U T U := by
  obtain ⟨T, hT_ne, hT_sub, hT_card, hT_uniq⟩ :=
    exists_source_terminals_unique_min_cut hG hc hα hU.compl
  refine ⟨T, hT_ne, hT_sub, hT_card, ?_⟩
  simpa only [compl_compl] using hT_uniq.compl

/-- **Theorem 1.1**: for every `α`-approximate minimum cut `(U, Uᶜ)`
(`α ≥ 1`) in a connected graph with positive edge costs, there exist disjoint nonempty subsets
`S, T ⊆ V` with `|S|, |T| ≤ ⌊2α⌋ + 1` such that `(U, Uᶜ)` is the unique minimum
`(S, T)`-terminal cut. -/
theorem exists_terminals_unique_min_cut [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) {U : Finset V} (hU : IsApproxMinCut G c α U) :
    ∃ S T : Finset V,
      S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      S ⊆ U ∧ Disjoint T U ∧
      #S ≤ ⌊2 * α⌋₊ + 1 ∧ #T ≤ ⌊2 * α⌋₊ + 1 ∧
      IsUniqueMinTerminalCut G c S T U := by
  classical
  obtain ⟨S, hS_ne, hSU, hS_card, hS_uniq⟩ :=
    exists_source_terminals_unique_min_cut hG hc hα hU
  obtain ⟨T, hT_ne, hTUc, hT_card, hT_uniq⟩ :=
    exists_sink_terminals_unique_min_cut hG hc hα hU
  have hTU_disj : Disjoint T U := disjoint_compl_left.mono_left hTUc
  have hST_disj : Disjoint S T := hTU_disj.symm.mono_left hSU
  have hU_term : IsTerminalCut S T U :=
    isTerminalCut_iff.mpr ⟨hS_ne, hT_ne, hSU, hTU_disj.symm⟩
  have hc_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ c e := fun e he ↦ (hc e he).le
  have huniq : ∀ Y : Finset V, IsMinTerminalCut G c S T Y → Y = U := by
    intro Y hY
    have hdY : cutVal G c Y ≤ cutVal G c U := hY.le hU_term
    have hYU_term : IsTerminalCut S Uᶜ (Y ∩ U) :=
      isTerminalCut_iff.mpr ⟨hS_ne, hU.isCut.compl.nonempty,
        Finset.subset_inter hY.terminal.subset hSU,
        disjoint_compl_right.mono_left Finset.inter_subset_right⟩
    have hYcupU_term : IsTerminalCut U T (Y ∪ U) :=
      isTerminalCut_iff.mpr ⟨hU.isCut.nonempty, hT_ne, Finset.subset_union_right,
        Finset.disjoint_union_left.mpr ⟨hY.terminal.disjoint, hTU_disj.symm⟩⟩
    have hd_inter : cutVal G c U ≤ cutVal G c (Y ∩ U) := hS_uniq.isMin.le hYU_term
    have hd_union : cutVal G c U ≤ cutVal G c (Y ∪ U) := hT_uniq.isMin.le hYcupU_term
    have hsub := cutVal_union_add_cutVal_inter_le hc_nonneg Y U
    have heq_inter : cutVal G c (Y ∩ U) = cutVal G c U := by linarith
    have heq_union : cutVal G c (Y ∪ U) = cutVal G c U := by linarith
    have hYU_min : IsMinTerminalCut G c S Uᶜ (Y ∩ U) :=
      isMinTerminalCut_iff.mpr ⟨hYU_term, fun W hW ↦ heq_inter.symm ▸ hS_uniq.isMin.le hW⟩
    have hYcupU_min : IsMinTerminalCut G c U T (Y ∪ U) :=
      isMinTerminalCut_iff.mpr ⟨hYcupU_term, fun W hW ↦ heq_union.symm ▸ hT_uniq.isMin.le hW⟩
    have h1 : Y ∩ U = U := hS_uniq.unique hYU_min
    have h2 : Y ∪ U = U := hT_uniq.unique hYcupU_min
    exact Finset.Subset.antisymm (Finset.subset_union_left.trans h2.le)
      (h1 ▸ Finset.inter_subset_left)
  obtain ⟨Y₀, hY₀⟩ := exists_isMinTerminalCut G c hS_ne hT_ne hST_disj
  exact ⟨S, T, hS_ne, hT_ne, hST_disj, hSU, hTU_disj, hS_card, hT_card,
    isUniqueMinTerminalCut_iff.mpr ⟨huniq Y₀ hY₀ ▸ hY₀, huniq⟩⟩

end SectionTwoProofs

section Enumeration

variable {V : Type*}

/-- The finset of all `α`-approximate minimum cuts `U` (source sides of `(U, Uᶜ)`) in `(G, c)`. -/
noncomputable def approxMinCuts [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ) (α : ℝ) :
    Finset (Finset V) := by
  classical exact Finset.univ.filter fun U : Finset V ↦ IsApproxMinCut G c α U

/-- Membership characterization of `approxMinCuts G c α`. -/
theorem mem_approxMinCuts_iff [Fintype V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {α : ℝ}
    {U : Finset V} : U ∈ approxMinCuts G c α ↔ IsApproxMinCut G c α U := by
  classical
  unfold approxMinCuts
  simp

/-- All pairs `(S, T)` of disjoint nonempty vertex subsets of sizes at most `k`. -/
noncomputable def smallTerminalPairs [Fintype V] (k : ℕ) : Finset (Finset V × Finset V) := by
  classical
  exact Finset.univ.filter fun p : Finset V × Finset V ↦
    p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ #p.1 ≤ k ∧ #p.2 ≤ k

/-- Membership characterization of `smallTerminalPairs k`. -/
theorem mem_smallTerminalPairs_iff [Fintype V] {k : ℕ} {p : Finset V × Finset V} :
    p ∈ smallTerminalPairs k ↔
      p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ #p.1 ≤ k ∧ #p.2 ≤ k := by
  classical
  unfold smallTerminalPairs
  simp

private lemma card_nonempty_subsets_le_pow [Fintype V] (k : ℕ) :
    #(Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ #S ≤ k) ≤ (Fintype.card V) ^ k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : (Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ #S ≤ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro S _ ⟨hSne, hle⟩
      have := hSne.card_pos; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · let φ : (Fin k → V) → Finset V := fun f ↦ Finset.univ.image f
    have hsub : (Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ #S ≤ k) ⊆
        Finset.univ.image φ := by
      intro S hS
      rw [Finset.mem_filter] at hS
      obtain ⟨hSne, hScard⟩ := hS.2
      obtain ⟨s₀, hs₀⟩ := hSne
      let e : Fin #S ≃ S := S.equivFin.symm
      let f : Fin k → V := fun i ↦ if hi : i.1 < #S then (e ⟨i.1, hi⟩ : V) else s₀
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
      ext v
      simp only [φ, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < #S
        · simp only [f, hi, ↓reduceDIte]; exact (e ⟨i.1, hi⟩).2
        · simp only [f, hi, ↓reduceDIte]; exact hs₀
      · intro hvS
        let idx := e.symm ⟨v, hvS⟩
        refine ⟨⟨idx.1, lt_of_lt_of_le idx.isLt hScard⟩, ?_⟩
        simp only [f, idx.isLt, ↓reduceDIte]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hvS⟩)
    calc #(Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ #S ≤ k)
        ≤ #(Finset.univ.image φ) := Finset.card_le_card hsub
      _ ≤ #(Finset.univ : Finset (Fin k → V)) := Finset.card_image_le
      _ = (Fintype.card V) ^ k := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- The number of disjoint nonempty terminal pairs `(S, T)` of sizes at most `k` is at most
`n^(2k)`. -/
theorem card_smallTerminalPairs_le_pow [Fintype V] (k : ℕ) :
    #(smallTerminalPairs (V := V) k) ≤ (Fintype.card V) ^ (2 * k) := by
  classical
  let A : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦ S.Nonempty ∧ #S ≤ k
  have hsub : smallTerminalPairs (V := V) k ⊆ A ×ˢ A := by
    intro p hp
    rw [mem_smallTerminalPairs_iff] at hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hp.1, hp.2.2.2.1⟩, ⟨Finset.mem_univ _, hp.2.1, hp.2.2.2.2⟩⟩
  calc #(smallTerminalPairs (V := V) k)
      ≤ #(A ×ˢ A) := Finset.card_le_card hsub
    _ = #A * #A := Finset.card_product A A
    _ ≤ (Fintype.card V) ^ k * (Fintype.card V) ^ k :=
        Nat.mul_le_mul (card_nonempty_subsets_le_pow k) (card_nonempty_subsets_le_pow k)
    _ = (Fintype.card V) ^ (2 * k) := by rw [← pow_add, two_mul]

/-- The number of disjoint nonempty terminal pairs `(S, T)` of sizes at most `⌊2α⌋ + 1` is at most
`n^(4α + 2)` when `V` is nonempty and `α ≥ 0`. -/
theorem card_smallTerminalPairs_le_rpow [Fintype V] [Nonempty V] {α : ℝ} (hα : 0 ≤ α) :
    (#(smallTerminalPairs (V := V) (⌊2 * α⌋₊ + 1)) : ℝ) ≤
      (Fintype.card V : ℝ) ^ (4 * α + 2) := by
  have hn1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hexp : ((2 * (⌊2 * α⌋₊ + 1) : ℕ) : ℝ) ≤ 4 * α + 2 := by
    have hfl : (⌊2 * α⌋₊ : ℝ) ≤ 2 * α := Nat.floor_le (by linarith)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith
  calc (#(smallTerminalPairs (V := V) (⌊2 * α⌋₊ + 1)) : ℝ)
      ≤ ((Fintype.card V ^ (2 * (⌊2 * α⌋₊ + 1)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_smallTerminalPairs_le_pow (⌊2 * α⌋₊ + 1))
    _ = (Fintype.card V : ℝ) ^ ((2 * (⌊2 * α⌋₊ + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (Fintype.card V : ℝ) ^ (4 * α + 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp

/-- **Remark 1.1 (exact integer exponent bound)**: the number of `α`-approximate minimum cuts in
an `n`-vertex connected graph with positive edge costs is at most `n^(2⌊2α⌋ + 2)`. -/
theorem card_approxMinCuts_le_nat_pow [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) :
    #(approxMinCuts G c α) ≤ (Fintype.card V) ^ (2 * (⌊2 * α⌋₊ + 1)) := by
  classical
  let witness : Finset V → Finset V × Finset V := fun U ↦
    if hU : IsApproxMinCut G c α U then
      let h := exists_terminals_unique_min_cut hG hc hα hU
      (h.choose, h.choose_spec.choose)
    else (∅, ∅)
  have hmaps : ∀ U ∈ approxMinCuts G c α,
      witness U ∈ smallTerminalPairs (V := V) (⌊2 * α⌋₊ + 1) := by
    intro U hU
    have hU' : IsApproxMinCut G c α U := mem_approxMinCuts_iff.mp hU
    simp only [witness, hU', ↓reduceDIte, mem_smallTerminalPairs_iff]
    have hspec := (exists_terminals_unique_min_cut hG hc hα hU').choose_spec.choose_spec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1⟩
  have hinj : Set.InjOn witness (approxMinCuts G c α : Set (Finset V)) := by
    intro U₁ hU₁ U₂ hU₂ heq
    have h1 : IsApproxMinCut G c α U₁ := mem_approxMinCuts_iff.mp hU₁
    have h2 : IsApproxMinCut G c α U₂ := mem_approxMinCuts_iff.mp hU₂
    simp only [witness, h1, h2, ↓reduceDIte, Prod.mk.injEq] at heq
    have hs1 := (exists_terminals_unique_min_cut hG hc hα h1).choose_spec.choose_spec.2.2.2.2.2.2.2
    have hs2 := (exists_terminals_unique_min_cut hG hc hα h2).choose_spec.choose_spec.2.2.2.2.2.2.2
    have huniq_eq : ∀ {S₁ T₁ S₂ T₂ : Finset V}, S₁ = S₂ → T₁ = T₂ →
        IsUniqueMinTerminalCut G c S₁ T₁ U₁ → IsUniqueMinTerminalCut G c S₂ T₂ U₂ → U₁ = U₂ := by
      rintro S₁ T₁ _ _ rfl rfl hA hB
      exact hB.unique hA.isMin
    exact huniq_eq heq.1 heq.2 hs1 hs2
  exact (Finset.card_le_card_of_injOn witness hmaps hinj).trans
    (card_smallTerminalPairs_le_pow (⌊2 * α⌋₊ + 1))

/-- **Remark 1.1 (real exponent bound `n^(4α + 2)`)**: the number of distinct `α`-approximate
minimum cuts in an `n`-vertex connected graph with positive edge costs is at most `n^(4α + 2)`. -/
theorem card_approxMinCuts_le_rpow [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) :
    (#(approxMinCuts G c α) : ℝ) ≤ (Fintype.card V : ℝ) ^ (4 * α + 2) := by
  have : Nonempty V := hG.nonempty
  have h1 : (#(approxMinCuts G c α) : ℝ) ≤
      ((Fintype.card V ^ (2 * (⌊2 * α⌋₊ + 1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_approxMinCuts_le_nat_pow hG hc hα)
  have hn1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hexp : ((2 * (⌊2 * α⌋₊ + 1) : ℕ) : ℝ) ≤ 4 * α + 2 := by
    have hfl : (⌊2 * α⌋₊ : ℝ) ≤ 2 * α := Nat.floor_le (by linarith)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith
  calc (#(approxMinCuts G c α) : ℝ)
      ≤ ((Fintype.card V ^ (2 * (⌊2 * α⌋₊ + 1)) : ℕ) : ℝ) := h1
    _ = (Fintype.card V : ℝ) ^ ((2 * (⌊2 * α⌋₊ + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (Fintype.card V : ℝ) ^ (4 * α + 2) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hexp

/-- **Remark 1.1 (enumeration via minimum `(S, T)`-terminal cut computations)**: enumerating the
unique minimum `(S, T)`-terminal cut (when it exists and has value at most `α λ`) over all
`(S, T) ∈ smallTerminalPairs (⌊2α⌋ + 1)` — at most `n^(4α + 2)` pairs — recovers the exact set
of all `α`-approximate minimum cuts. -/
noncomputable def enumeratedApproxMinCuts [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (α : ℝ) : Finset (Finset V) := by
  classical
  exact ((smallTerminalPairs (V := V) (⌊2 * α⌋₊ + 1)).filter
    fun p ↦ ∃ U, IsUniqueMinTerminalCut G c p.1 p.2 U ∧ IsApproxMinCut G c α U).image
    fun p ↦ if h : ∃ U, IsUniqueMinTerminalCut G c p.1 p.2 U then h.choose else ∅

/-- Exactness of `enumeratedApproxMinCuts` (Remark 1.1). -/
theorem enumeratedApproxMinCuts_eq_approxMinCuts [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 < c e)
    {α : ℝ} (hα : 1 ≤ α) :
    enumeratedApproxMinCuts G c α = approxMinCuts G c α := by
  classical
  ext U
  rw [mem_approxMinCuts_iff]
  unfold enumeratedApproxMinCuts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨U₀, hU₀_uniq, hU₀_approx⟩ := hp.2
    have hex : ∃ W, IsUniqueMinTerminalCut G c p.1 p.2 W := ⟨U₀, hU₀_uniq⟩
    simp only [hex, ↓reduceDIte]
    have heq : hex.choose = U₀ := hU₀_uniq.unique hex.choose_spec.isMin
    rwa [heq]
  · intro hU
    obtain ⟨S, T, hS_ne, hT_ne, hST, _, _, hSc, hTc, huniq⟩ :=
      exists_terminals_unique_min_cut hG hc hα hU
    refine ⟨(S, T), Finset.mem_filter.mpr ⟨mem_smallTerminalPairs_iff.mpr
      ⟨hS_ne, hT_ne, hST, hSc, hTc⟩, ⟨U, huniq, hU⟩⟩, ?_⟩
    have hex : ∃ W, IsUniqueMinTerminalCut G c S T W := ⟨U, huniq⟩
    simp only [hex, ↓reduceDIte]
    exact huniq.unique hex.choose_spec.isMin

end Enumeration

end Papers.arxiv_2211_16747
