module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Reversible Resolution Foundations, Simulations, and Lemmas 9–10 (Section 6.3)

This module develops the core theory of Reversible Resolution (`RevRes` and `RevResT`) from
Section 6.3 of Göös et al. (`arXiv:2205.02168`):
- Combinators for composing, reversing, and framing `RevResDeriv` derivations.
- Exact falsified-clause-count invariance (`revResDeriv_count_false`) and soundness
  (`revRes_sound`).
- Simulation of `MaxResW` in `RevRes` (`revRes_simulate_maxResW`, `main.tex:1278-1284`).
- Simulation of `RevRes` in Resolution (`resolution_of_revRes`) and unary Sherali–Adams
  (`unarySA_of_revRes`), and of `RevResT` in unary Nullstellensatz (`unaryNS_of_revResT`).
- Pointer-level `SoPL_L` / `EoPL_L` formulations (`GridPtrFormulation`) and bit-level bridges.
- Lemma 9 (`lemma_revres_to_sopl`, `lemma_revrest_to_eopl`, `lem:revres-sopl`,
  `main.tex:1304-1371`): width-`d` size-`L` `RevRes`/`RevResT` refutation implies depth-`(d+1)`
  `SoPL_L`/`EoPL_L` formulation of `S(F)`.
- Lemma 10 (`lemma_reversible_weakening`, `lem:reversible-weakening`, `main.tex:1423-1433`):
  reversible weakening and resolution over a `λ`-bit pointer block.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## `RevResDeriv` combinators, width, and size bounds -/

private theorem revWidth_list_le_iff {V : Type*} [DecidableEq V]
    (L : List (Multiset (RevClause V))) (d : ℕ) :
    L.foldr (fun M acc => max (M.toFinset.sup Finset.card) acc) 0 ≤ d ↔
      ∀ M ∈ L, ∀ C ∈ M, C.card ≤ d := by
  induction L with
  | nil => simp
  | cons M tl ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons, forall_eq_or_imp,
      Finset.sup_le_iff, Multiset.mem_toFinset]

public theorem RevResDeriv.width_le_iff {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) (d : ℕ) :
    π.width ≤ d ↔ ∀ M ∈ π.configs, ∀ C ∈ M, C.card ≤ d :=
  revWidth_list_le_iff π.configs d

public theorem RevResDeriv.card_le_width {V : Type*} [DecidableEq V]
    (π : RevResDeriv V) {M : Multiset (RevClause V)} (hM : M ∈ π.configs)
    {C : RevClause V} (hC : C ∈ M) :
    C.card ≤ π.width :=
  (π.width_le_iff π.width).mp le_rfl M hM C hC

/-- Reflexive 1-configuration `RevRes` derivation. -/
@[expose] public def RevResDeriv.refl {V : Type*} [DecidableEq V] (M : Multiset (RevClause V)) :
    RevResDeriv V where
  configs := [M]
  nonempty := List.cons_ne_nil _ _
  valid := List.isChain_singleton M

public theorem RevResDeriv.refl_configs {V : Type*} [DecidableEq V] (M : Multiset (RevClause V)) :
    (RevResDeriv.refl M).configs = [M] := rfl

public theorem RevResDeriv.refl_start {V : Type*} [DecidableEq V] (M : Multiset (RevClause V)) :
    (RevResDeriv.refl M).start = M := rfl

public theorem RevResDeriv.refl_finish {V : Type*} [DecidableEq V] (M : Multiset (RevClause V)) :
    (RevResDeriv.refl M).finish = M := rfl

public theorem RevResDeriv.refl_size {V : Type*} [DecidableEq V] (M : Multiset (RevClause V)) :
    (RevResDeriv.refl M).size = M.card := by
  simp [RevResDeriv.size_eq_sum, RevResDeriv.refl]

/-- Single-step `RevRes` derivation. -/
@[expose] public def RevResDeriv.single {V : Type*} [DecidableEq V] {M N : Multiset (RevClause V)}
    (h : RevResStep V M N) : RevResDeriv V where
  configs := [M, N]
  nonempty := List.cons_ne_nil _ _
  valid := by simp [h]

public theorem RevResDeriv.single_configs {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (RevResDeriv.single h).configs = [M, N] := rfl

public theorem RevResDeriv.single_start {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (RevResDeriv.single h).start = M := rfl

public theorem RevResDeriv.single_finish {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (RevResDeriv.single h).finish = N := rfl

public theorem RevResDeriv.single_size {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (RevResDeriv.single h).size = M.card + N.card := by
  simp [RevResDeriv.size_eq_sum, RevResDeriv.single]

public theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ {a b}, R a b → R b a) :
    ∀ {L : List α}, L.IsChain R → L.reverse.IsChain R
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: tl, h => by
    rw [List.isChain_cons_cons] at h
    have ih := isChain_reverse_of_symm hsym h.2
    rw [List.reverse_cons]
    have hne : (b :: tl).reverse ≠ [] := by simp
    have hlast : (b :: tl).reverse.getLast hne = b := by simp
    rw [List.isChain_append]
    refine ⟨ih, List.isChain_singleton a, ?_⟩
    intro x hx y hy
    simp only [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, hlast]
    exact hsym h.1

/-- Reverse a `RevRes` derivation (using reversibility of `RevResStep`). -/
@[expose] public def RevResDeriv.symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    RevResDeriv V where
  configs := π.configs.reverse
  nonempty := by simp [π.nonempty]
  valid := isChain_reverse_of_symm RevResStep.symm π.valid

public theorem RevResDeriv.symm_configs {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.configs = π.configs.reverse := rfl

public theorem RevResDeriv.start_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.start = π.finish := by
  simp [RevResDeriv.symm, RevResDeriv.start_eq_head, RevResDeriv.finish_eq_getLast,
    List.head_reverse]

public theorem RevResDeriv.finish_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.finish = π.start := by
  simp [RevResDeriv.symm, RevResDeriv.start_eq_head, RevResDeriv.finish_eq_getLast,
    List.getLast_reverse]

public theorem RevResDeriv.size_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.size = π.size := by
  simp [RevResDeriv.symm, RevResDeriv.size_eq_sum, List.map_reverse, List.sum_reverse]

public theorem RevResDeriv.width_symm {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    π.symm.width = π.width := by
  apply le_antisymm
  · rw [RevResDeriv.width_le_iff]
    intro M hM C hC
    exact π.card_le_width (List.mem_reverse.mp hM) hC
  · rw [RevResDeriv.width_le_iff]
    intro M hM C hC
    exact π.symm.card_le_width (List.mem_reverse.mpr hM) hC

/-- Compose two `RevRes` derivations when `π₁.finish = π₂.start`. -/
@[expose] public def RevResDeriv.trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) : RevResDeriv V where
  configs := π₁.configs ++ π₂.configs.tail
  nonempty := List.append_ne_nil_of_left_ne_nil π₁.nonempty _
  valid := by
    cases h2 : π₂.configs with
    | nil => exact absurd h2 π₂.nonempty
    | cons m2 tl2 =>
      simp only [List.tail_cons]
      have hv2 := π₂.valid
      rw [h2] at hv2
      cases tl2 with
      | nil => simpa using π₁.valid
      | cons m3 tl3 =>
        rw [List.isChain_cons_cons] at hv2
        rw [List.isChain_append]
        refine ⟨π₁.valid, hv2.2, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_eq_some_getLast π₁.nonempty, Option.mem_def,
          Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy]
        have hstart2 : π₂.start = m2 := by simp [RevResDeriv.start_eq_head, h2]
        have hfin1 : π₁.configs.getLast π₁.nonempty = m2 := hlink.trans hstart2
        rw [hfin1]
        exact hv2.1

public theorem RevResDeriv.start_trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).start = π₁.start := by
  simp [RevResDeriv.trans, RevResDeriv.start_eq_head, List.head_append_of_ne_nil π₁.nonempty]

public theorem RevResDeriv.finish_trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).finish = π₂.finish := by
  rcases π₂ with ⟨configs, nonempty, valid⟩
  simp only [RevResDeriv.trans, RevResDeriv.finish_eq_getLast]
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons m2 tl2 =>
    cases tl2 with
    | nil =>
      simp only [List.tail_cons, List.append_nil]
      simpa [RevResDeriv.start_eq_head, RevResDeriv.finish_eq_getLast] using hlink
    | cons m3 tl3 =>
      simp only [List.tail_cons]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl

public theorem RevResDeriv.size_trans_le {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).size ≤ π₁.size + π₂.size := by
  simp only [RevResDeriv.trans, RevResDeriv.size_eq_sum]
  rw [List.map_append, List.sum_append]
  cases h2 : π₂.configs with
  | nil => exact absurd h2 π₂.nonempty
  | cons m2 tl2 =>
    simp only [List.tail_cons, List.map_cons, List.sum_cons]
    omega

public theorem RevResDeriv.width_trans_le {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).width ≤ max π₁.width π₂.width := by
  rw [RevResDeriv.width_le_iff]
  intro M hM C hC
  rcases List.mem_append.mp hM with h1 | h2
  · exact le_trans (π₁.card_le_width h1 hC) (le_max_left _ _)
  · exact le_trans (π₂.card_le_width (List.mem_of_mem_tail h2) hC) (le_max_right _ _)

public theorem RevResDeriv.length_trans {V : Type*} [DecidableEq V] (π₁ π₂ : RevResDeriv V)
    (hlink : π₁.finish = π₂.start) :
    (π₁.trans π₂ hlink).configs.length = π₁.configs.length + π₂.configs.length - 1 := by
  unfold RevResDeriv.trans
  rw [List.length_append, List.length_tail]
  have h1 : 1 ≤ π₁.configs.length := List.length_pos_iff.mpr π₁.nonempty
  have h2 : 1 ≤ π₂.configs.length := List.length_pos_iff.mpr π₂.nonempty
  omega

/-- Frame a `RevRes` derivation by adding a passive multiset `K` to every configuration. -/
@[expose] public def RevResDeriv.addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) : RevResDeriv V where
  configs := π.configs.map (· + K)
  nonempty := by simp [π.nonempty]
  valid := by
    have hmap : ∀ {L : List (Multiset (RevClause V))},
        L.IsChain (RevResStep V) → (L.map (· + K)).IsChain (RevResStep V) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a tl ih =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          rw [List.isChain_cons_cons] at hL
          simp only [List.map_cons, List.isChain_cons_cons]
          exact ⟨hL.1.add_right K, ih hL.2⟩
    exact hmap π.valid

public theorem RevResDeriv.start_addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).start = π.start + K := by
  simp [RevResDeriv.addRight, RevResDeriv.start_eq_head, List.head_map]

public theorem RevResDeriv.addRight_configs {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).configs = π.configs.map (· + K) := rfl

public theorem RevResDeriv.finish_addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).finish = π.finish + K := by
  simp [RevResDeriv.addRight, RevResDeriv.finish_eq_getLast, List.getLast_map]

public theorem RevResDeriv.size_addRight {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) :
    (π.addRight K).size = π.size + π.configs.length * K.card := by
  simp only [RevResDeriv.addRight, RevResDeriv.size_eq_sum]
  rw [List.map_map]
  induction π.configs with
  | nil => simp
  | cons M tl ih =>
    simp only [List.map_cons, Function.comp_def, Multiset.card_add, List.sum_cons,
      List.length_cons] at ih ⊢
    linarith

public theorem RevResDeriv.width_addRight_le {V : Type*} [DecidableEq V] (π : RevResDeriv V)
    (K : Multiset (RevClause V)) (d : ℕ) (hπ : π.width ≤ d) (hK : ∀ C ∈ K, C.card ≤ d) :
    (π.addRight K).width ≤ d := by
  rw [RevResDeriv.width_le_iff]
  intro M hM C hC
  rcases List.mem_map.mp hM with ⟨M₀, hM₀, rfl⟩
  rcases Multiset.mem_add.mp hC with h1 | h2
  · exact le_trans (π.card_le_width hM₀ h1) hπ
  · exact hK C h2

/-- Derive `f` on every element of a list `L` inside a `RevRes` derivation. -/
public theorem RevResDeriv.exists_flatMap_list {V α : Type*} [DecidableEq V]
    (L : List α) (src dst : α → Multiset (RevClause V))
    (d stepB cardB : ℕ)
    (hstep : ∀ a ∈ L, ∃ π : RevResDeriv V, π.start = src a ∧ π.finish = dst a ∧
      π.width ≤ d ∧ π.configs.length ≤ stepB ∧ ∀ M ∈ π.configs, M.card ≤ cardB)
    (hsrc_w : ∀ a ∈ L, ∀ C ∈ src a, C.card ≤ d)
    (hdst_w : ∀ a ∈ L, ∀ C ∈ dst a, C.card ≤ d)
    (hsrc_c : ∀ a ∈ L, (src a).card ≤ cardB)
    (hdst_c : ∀ a ∈ L, (dst a).card ≤ cardB) :
    ∃ π : RevResDeriv V,
      π.start = (L.map src).sum ∧
      π.finish = (L.map dst).sum ∧
      π.width ≤ d ∧
      π.configs.length ≤ 1 + L.length * stepB ∧
      (∀ M ∈ π.configs, M.card ≤ (L.length + 1) * cardB) := by
  induction L with
  | nil =>
    refine ⟨RevResDeriv.refl 0, rfl, rfl, ?_, by simp [RevResDeriv.refl], ?_⟩
    · rw [RevResDeriv.width_le_iff]; simp [RevResDeriv.refl]
    · intro M hM; simp only [RevResDeriv.refl, List.mem_singleton] at hM; subst hM; simp
  | cons a tl ih =>
    obtain ⟨πa, hstart_a, hfin_a, hw_a, hlen_a, hcard_a⟩ := hstep a List.mem_cons_self
    obtain ⟨πtl, hstart_tl, hfin_tl, hw_tl, hlen_tl, hcard_tl⟩ :=
      ih (fun b hb => hstep b (List.mem_cons_of_mem a hb))
        (fun b hb => hsrc_w b (List.mem_cons_of_mem a hb))
        (fun b hb => hdst_w b (List.mem_cons_of_mem a hb))
        (fun b hb => hsrc_c b (List.mem_cons_of_mem a hb))
        (fun b hb => hdst_c b (List.mem_cons_of_mem a hb))
    let K1 : Multiset (RevClause V) := (tl.map src).sum
    let K2 : Multiset (RevClause V) := dst a
    have hK1_w : ∀ C ∈ K1, C.card ≤ d := by
      intro C hC
      have hmem_sum : ∀ (M : List (Multiset (RevClause V))), C ∈ M.sum → ∃ m ∈ M, C ∈ m := by
        intro M hM
        induction M with
        | nil => simp at hM
        | cons x xs ihx =>
          simp only [List.sum_cons, Multiset.mem_add] at hM
          rcases hM with h | h
          · exact ⟨x, List.mem_cons_self, h⟩
          · rcases ihx h with ⟨m, hm, hCm⟩
            exact ⟨m, List.mem_cons_of_mem _ hm, hCm⟩
      rcases hmem_sum _ hC with ⟨m, hm, hCm⟩
      rcases List.mem_map.mp hm with ⟨b, hb, rfl⟩
      exact hsrc_w b (List.mem_cons_of_mem a hb) C hCm
    have hK2_w : ∀ C ∈ K2, C.card ≤ d := hdst_w a List.mem_cons_self
    have hK1_c : K1.card ≤ tl.length * cardB := by
      have hsum_card : ∀ (xs : List α), (∀ b ∈ xs, (src b).card ≤ cardB) →
          (xs.map src).sum.card ≤ xs.length * cardB := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, List.length_cons]
          have h1 := hxs b List.mem_cons_self
          have h2 := ihb (fun c hc => hxs c (List.mem_cons_of_mem b hc))
          have : (bs.length + 1) * cardB = bs.length * cardB + cardB := Nat.succ_mul _ _
          omega
      exact hsum_card tl (fun b hb => hsrc_c b (List.mem_cons_of_mem a hb))
    have hK2_c : K2.card ≤ cardB := hdst_c a List.mem_cons_self
    let π1 := πa.addRight K1
    let π2 := πtl.addRight K2
    have hlink : π1.finish = π2.start := by
      rw [RevResDeriv.finish_addRight, RevResDeriv.start_addRight, hfin_a, hstart_tl, add_comm]
    let π := π1.trans π2 hlink
    refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
    · rw [RevResDeriv.start_trans, RevResDeriv.start_addRight, hstart_a]; simp [K1]
    · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfin_tl, add_comm]; simp [K2]
    · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
      · exact RevResDeriv.width_addRight_le πa K1 d hw_a hK1_w
      · exact RevResDeriv.width_addRight_le πtl K2 d hw_tl hK2_w
    · rw [RevResDeriv.length_trans]
      have hl1 : π1.configs.length = πa.configs.length := List.length_map _
      have hl2 : π2.configs.length = πtl.configs.length := List.length_map _
      have hmul : (tl.length + 1) * stepB = tl.length * stepB + stepB := Nat.succ_mul _ _
      simp only [List.length_cons]
      omega
    · intro M hM
      rcases List.mem_append.mp hM with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨M₀, hM₀, rfl⟩
        rw [Multiset.card_add]
        have := hcard_a M₀ hM₀
        have : (tl.length + 1 + 1) * cardB = (tl.length + 1) * cardB + cardB := Nat.succ_mul _ _
        have : (tl.length + 1) * cardB = tl.length * cardB + cardB := Nat.succ_mul _ _
        simp only [List.length_cons]
        omega
      · rcases List.mem_map.mp (List.mem_of_mem_tail h2) with ⟨M₀, hM₀, rfl⟩
        rw [Multiset.card_add]
        have := hcard_tl M₀ hM₀
        have : (tl.length + 1 + 1) * cardB = (tl.length + 1) * cardB + cardB := Nat.succ_mul _ _
        simp only [List.length_cons]
        omega

/-! ## Falsified-clause-count invariance and soundness (`main.tex:1289-1298`) -/

public theorem revResStep_count_false {V : Type*} [DecidableEq V]
    (σ : V → Bool) {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (M.filter fun C => evalRevClause σ C = false).card =
      (N.filter fun C => evalRevClause σ C = false).card := by
  have hweaken : ∀ (rest : Multiset (RevClause V)) (C : RevClause V) (v : V),
      ((C ::ₘ rest).filter fun D => evalRevClause σ D = false).card =
      ((insert (v, true) C ::ₘ insert (v, false) C ::ₘ rest).filter
        fun D => evalRevClause σ D = false).card := by
    intro rest C v
    simp only [Multiset.filter_cons, evalRevClause_insert]
    cases hC : evalRevClause σ C <;> cases hv : σ v <;> simp
  cases h with
  | weaken rest C v _ _ => exact hweaken rest C v
  | resolve rest C v _ _ => exact (hweaken rest C v).symm

public theorem revResDeriv_count_false {V : Type*} [DecidableEq V]
    (σ : V → Bool) (π : RevResDeriv V) :
    (π.start.filter fun C => evalRevClause σ C = false).card =
      (π.finish.filter fun C => evalRevClause σ C = false).card := by
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) →
      ((L.head hne).filter fun C => evalRevClause σ C = false).card =
        ((L.getLast hne).filter fun C => evalRevClause σ C = false).card := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch
      cases tl with
      | nil => rfl
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b tl')]
        exact (revResStep_count_false σ hch.1).trans (ih (List.cons_ne_nil b tl') hch.2)
  exact hchain π.configs π.nonempty π.valid

/-- Soundness of Reversible Resolution (`main.tex:1295-1297`): if `π` is a `RevRes` refutation of
`φ`, then `φ` is unsatisfiable. -/
public theorem revRes_sound {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hfin_pos : 0 < (π.finish.filter fun C => evalRevClause σ C = false).card := by
    rw [Multiset.card_pos_iff_exists_mem]
    refine ⟨∅, Multiset.mem_filter.mpr ⟨href.2, ?_⟩⟩
    simp [evalRevClause_eq_decide]
  rw [← revResDeriv_count_false σ π, Multiset.card_pos_iff_exists_mem] at hfin_pos
  rcases hfin_pos with ⟨C, hC⟩
  rcases Multiset.mem_filter.mp hC with ⟨hCstart, hCfalse⟩
  rcases href.1 C hCstart with ⟨c, hcφ, rfl⟩
  rw [evalRevClause_toFinset] at hCfalse
  have hctrue : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ c hcφ
  rw [hctrue] at hCfalse
  exact Bool.false_ne_true hCfalse.symm

/-- Every configuration in a `RevRes` refutation is nonempty (its falsified count is at least 1). -/
public theorem revRes_configs_card_pos {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) {M : Multiset (RevClause V)}
    (hM : M ∈ π.configs) : 1 ≤ M.card := by
  let σ : V → Bool := fun _ => false
  have hinv : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) → ∀ N ∈ L,
      (N.filter fun C => evalRevClause σ C = false).card =
        ((L.getLast hne).filter fun C => evalRevClause σ C = false).card := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch N hN
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hN
        subst hN; rfl
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.getLast_cons (List.cons_ne_nil b tl')]
        rcases List.mem_cons.mp hN with rfl | hNtl
        · exact (revResStep_count_false σ hch.1).trans
            (ih (List.cons_ne_nil b tl') hch.2 b List.mem_cons_self)
        · exact ih (List.cons_ne_nil b tl') hch.2 N hNtl
  have hcnt := hinv π.configs π.nonempty π.valid M hM
  have hpos : 0 < (π.finish.filter fun C => evalRevClause σ C = false).card := by
    rw [Multiset.card_pos_iff_exists_mem]
    exact ⟨∅, Multiset.mem_filter.mpr ⟨href.2, by simp [evalRevClause_eq_decide]⟩⟩
  have hle : (M.filter fun C => evalRevClause σ C = false).card ≤ M.card :=
    Multiset.card_le_card (Multiset.filter_le _ M)
  change (M.filter fun C => evalRevClause σ C = false).card =
    (π.finish.filter fun C => evalRevClause σ C = false).card at hcnt
  omega

/-- Every `RevRes` refutation satisfies `π.start.card + π.steps ≤ π.size`. -/
public theorem revRes_start_add_steps_le_size {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    π.start.card + π.steps ≤ π.size := by
  have hmem_all : ∀ M ∈ π.configs, 1 ≤ M.card := fun M hM =>
    revRes_configs_card_pos π href hM
  rcases π with ⟨configs, nonempty, valid⟩
  simp only [RevResDeriv.start_eq_head, RevResDeriv.steps_eq_sub, RevResDeriv.size_eq_sum]
  cases configs with
  | nil => exact absurd rfl nonempty
  | cons M₀ tl =>
    simp only [List.head_cons, List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons]
    have htl : tl.length ≤ (tl.map Multiset.card).sum := by
      suffices ∀ l : List (Multiset (RevClause V)), (∀ M ∈ l, 1 ≤ M.card) →
          l.length ≤ (l.map Multiset.card).sum by
        exact this tl (fun M hM => hmem_all M (List.mem_cons_of_mem M₀ hM))
      intro l
      induction l with
      | nil => intro _; simp
      | cons a bs ih =>
        intro hmem
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hmem a List.mem_cons_self
        have h2 := ih (fun M hM => hmem M (List.mem_cons_of_mem a hM))
        omega
    omega

/-! ## Simulation of `MaxResW` in `RevRes` (`main.tex:1278-1284`) -/

private theorem revRes_weaken_chain {V : Type*} [DecidableEq V]
    (base : RevClause V) (L : List (Literal V))
    (hnd : (L.map Prod.fst).Nodup)
    (hdisj : ∀ l ∈ L, ∀ l' ∈ base, l'.1 ≠ l.1) :
    ∃ π : RevResDeriv V,
      π.start = {base} ∧
      π.finish = (base ∪ L.toFinset) ::ₘ maxResSideClauses base L := by
  induction L generalizing base with
  | nil =>
    refine ⟨RevResDeriv.refl {base}, rfl, ?_⟩
    simp [RevResDeriv.refl, RevResDeriv.finish_eq_getLast, maxResSideClauses_nil]
  | cons l ls ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hp : (l.1, true) ∉ base := fun h => hdisj l List.mem_cons_self _ h rfl
    have hn : (l.1, false) ∉ base := fun h => hdisj l List.mem_cons_self _ h rfl
    have hstep : RevResStep V {base} (insert l base ::ₘ insert l.negate base ::ₘ 0) := by
      have hbase := RevResStep.weaken (0 : Multiset (RevClause V)) base l.1 hp hn
      rcases l with ⟨v, b⟩
      cases b
      · rw [Std.Sat.Literal.negate, Bool.not_false, Multiset.cons_swap]
        exact hbase
      · rw [Std.Sat.Literal.negate, Bool.not_true]
        exact hbase
    have hdisj' : ∀ l' ∈ ls, ∀ l'' ∈ insert l base, l''.1 ≠ l'.1 := by
      intro l' hl' l'' hl''
      rcases Finset.mem_insert.mp hl'' with rfl | hb
      · intro heq
        exact hnd.1 ⟨l', hl', heq.symm⟩
      · exact hdisj l' (List.mem_cons_of_mem l hl') l'' hb
    obtain ⟨π', hstart', hfin'⟩ := ih (insert l base) hnd.2 hdisj'
    let π1 := RevResDeriv.single hstep
    let π2 := π'.addRight {insert l.negate base}
    have hlink : π1.finish = π2.start := by
      rw [RevResDeriv.start_addRight, hstart']
      simp [π1, RevResDeriv.single, RevResDeriv.finish_eq_getLast]
    refine ⟨π1.trans π2 hlink, ?_, ?_⟩
    · rw [RevResDeriv.start_trans]; rfl
    · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfin']
      simp only [maxResSideClauses_cons, List.toFinset_cons]
      have hunion : insert l base ∪ ls.toFinset = base ∪ insert l ls.toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hunion]
      simp only [← Multiset.singleton_add]
      abel

/-- Every `MaxResW` step is simulated by a `RevRes` derivation (`main.tex:1278-1284`). -/
public theorem revRes_of_maxResStep {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : MaxResStep V true M N) :
    ∃ π : RevResDeriv V, π.start = M ∧ π.finish = N := by
  cases h with
  | weaken rest C v hp hn _ =>
    exact ⟨RevResDeriv.single (RevResStep.weaken rest C v hp hn), rfl, rfl⟩
  | resolve rest v A B hA hB hAnd hBnd hAB =>
    have hdisjB : ∀ b ∈ B, ∀ l' ∈ insert (v, true) A.toFinset, l'.1 ≠ b.1 := by
      intro b hb l' hl'
      rcases Finset.mem_insert.mp hl' with rfl | hA'
      · exact (hB b hb).symm
      · exact hAB l' (List.mem_toFinset.mp hA') b hb
    have hdisjA : ∀ a ∈ A, ∀ l' ∈ insert (v, false) B.toFinset, l'.1 ≠ a.1 := by
      intro a ha l' hl'
      rcases Finset.mem_insert.mp hl' with rfl | hB'
      · exact (hA a ha).symm
      · exact (hAB a ha l' (List.mem_toFinset.mp hB')).symm
    obtain ⟨πB, hstartB, hfinB⟩ := revRes_weaken_chain (insert (v, true) A.toFinset) B hBnd hdisjB
    obtain ⟨πA, hstartA, hfinA⟩ := revRes_weaken_chain (insert (v, false) B.toFinset) A hAnd hdisjA
    let K1 : Multiset (RevClause V) := insert (v, false) B.toFinset ::ₘ rest
    let π1 := πB.addRight K1
    let K2 : Multiset (RevClause V) :=
      insert (v, true) (A.toFinset ∪ B.toFinset) ::ₘ
        maxResSideClauses (insert (v, true) A.toFinset) B + rest
    let π2 := πA.addRight K2
    have hU1 : insert (v, true) A.toFinset ∪ B.toFinset =
        insert (v, true) (A.toFinset ∪ B.toFinset) := by
      ext x; simp
    have hU2 : insert (v, false) B.toFinset ∪ A.toFinset =
        insert (v, false) (A.toFinset ∪ B.toFinset) := by
      ext x; simp [or_comm]
    have hlink12 : π1.finish = π2.start := by
      rw [RevResDeriv.finish_addRight, RevResDeriv.start_addRight, hfinB, hstartA, hU1]
      dsimp only [K1, K2]
      simp only [← Multiset.singleton_add]
      abel
    have hp : (v, true) ∉ A.toFinset ∪ B.toFinset := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hA _ (List.mem_toFinset.mp h1) rfl
      · exact hB _ (List.mem_toFinset.mp h2) rfl
    have hn : (v, false) ∉ A.toFinset ∪ B.toFinset := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hA _ (List.mem_toFinset.mp h1) rfl
      · exact hB _ (List.mem_toFinset.mp h2) rfl
    let sideRest :=
      maxResSideClauses (insert (v, true) A.toFinset) B +
      maxResSideClauses (insert (v, false) B.toFinset) A + rest
    let π3 := RevResDeriv.single (RevResStep.resolve sideRest (A.toFinset ∪ B.toFinset) v hp hn)
    let π12 := π1.trans π2 hlink12
    have hlink23 : π12.finish = π3.start := by
      rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfinA, hU2]
      simp only [K2, π3, RevResDeriv.single, RevResDeriv.start_eq_head, sideRest]
      simp only [List.head_cons, ← Multiset.singleton_add]
      abel
    refine ⟨π12.trans π3 hlink23, ?_, ?_⟩
    · rw [RevResDeriv.start_trans, RevResDeriv.start_trans, RevResDeriv.start_addRight, hstartB]
      dsimp only [K1]
      rw [Multiset.singleton_add]
    · rw [RevResDeriv.finish_trans]
      simp [π3, RevResDeriv.single, RevResDeriv.finish_eq_getLast, sideRest, Multiset.cons_add]

/-- Every `MaxResW` refutation of `φ` can be simulated by a `RevRes` refutation of `φ`
(`main.tex:1278-1284`). -/
public theorem revRes_simulate_maxResW {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : MaxResRefutation φ true) :
    ∃ π' : RevResDeriv V, π'.IsRefutation φ := by
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (MaxResStep V true) →
      ∃ π' : RevResDeriv V, π'.start = L.head hne ∧ π'.finish = L.getLast hne := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch
      cases tl with
      | nil => exact ⟨RevResDeriv.refl a, rfl, rfl⟩
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨π1, hs1, hf1⟩ := revRes_of_maxResStep hch.1
        obtain ⟨π2, hs2, hf2⟩ := ih (List.cons_ne_nil b tl') hch.2
        have hlink : π1.finish = π2.start := hf1.trans hs2.symm
        exact ⟨π1.trans π2 hlink, (RevResDeriv.start_trans _ _ _).trans hs1,
          (RevResDeriv.finish_trans _ _ _).trans hf2⟩
  obtain ⟨π', hs, hf⟩ := hchain π.configs π.nonempty π.valid
  refine ⟨π', ?_, hf.symm ▸ π.goal⟩
  intro C hC
  rw [hs, π.init] at hC
  rcases Multiset.mem_coe.mp hC |> List.mem_map.mp with ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

/-! ## Simulation of `RevRes` in Resolution (`main.tex:1825, 1837`) -/

/-- Every `RevRes` refutation of width `d` and size `L` yields a Resolution refutation of width
at most `d` and length at most `L` (`main.tex:1825`). -/
public theorem resolution_of_revRes {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : RevResDeriv V) (href : π.IsRefutation φ) :
    ∃ ls : List (Clause V),
      φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ π.size ∧ maxClauseWidth ls ≤ π.width := by
  have hmax_le : ∀ (ls : List (Clause V)) (d : ℕ),
      maxClauseWidth ls ≤ d ↔ ∀ c ∈ ls, c.width ≤ d := by
    intro ls d
    induction ls with
    | nil => simp [maxClauseWidth_nil]
    | cons a tl ih =>
      change max a.width (maxClauseWidth tl) ≤ d ↔ _
      rw [max_le_iff, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
  -- Initial proof list from `π.start`.
  have hinit : ∀ (M : Multiset (RevClause V)), (∀ C ∈ M, ∃ c ∈ φ, c.toFinset = C) →
      (∀ C ∈ M, C.card ≤ π.width) →
      ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ M.card ∧
        (∀ c ∈ ls, c.width ≤ π.width) ∧ (∀ C ∈ M, ∃ c ∈ ls, c.toFinset ⊆ C) := by
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      intro _ _
      exact ⟨[], CNF.IsProof.nil, by simp, by simp, by simp⟩
    | cons C rest ih =>
      intro hmem hw
      obtain ⟨c, hcφ, hcEq⟩ := hmem C (Multiset.mem_cons_self C rest)
      obtain ⟨ls, hls, hlen, hls_w, hcov⟩ :=
        ih (fun D hD => hmem D (Multiset.mem_cons_of_mem hD))
          (fun D hD => hw D (Multiset.mem_cons_of_mem hD))
      refine ⟨c :: ls, hls.mem hcφ, ?_, ?_, ?_⟩
      · simp only [List.length_cons, Multiset.card_cons]; omega
      · intro c' hc'
        rcases List.mem_cons.mp hc' with hcc | hc'
        · rw [hcc]
          have hcw : c.width = C.card := by change c.toFinset.card = C.card; rw [hcEq]
          rw [hcw]
          exact hw C (Multiset.mem_cons_self C rest)
        · exact hls_w c' hc'
      · intro D hD
        rcases Multiset.mem_cons.mp hD with rfl | hD
        · exact ⟨c, List.mem_cons_self, by rw [hcEq]⟩
        · rcases hcov D hD with ⟨c', hc', hsub⟩
          exact ⟨c', List.mem_cons_of_mem c hc', hsub⟩
  -- Advance along one `RevResStep`.
  have hstep : ∀ {M N : Multiset (RevClause V)} (hs : RevResStep V M N)
      (hNw : ∀ C ∈ N, C.card ≤ π.width)
      (ls : List (Clause V)),
      φ.IsProof ls → (∀ c ∈ ls, c.width ≤ π.width) →
      (∀ C ∈ M, ∃ c ∈ ls, c.toFinset ⊆ C) →
      ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧
        (∀ c ∈ ls', c.width ≤ π.width) ∧ (∀ C ∈ N, ∃ c ∈ ls', c.toFinset ⊆ C) := by
    intro M N hs hNw ls hls hw hcov
    cases hs with
    | weaken rest C v _ _ =>
      refine ⟨ls, hls, Nat.le_succ _, hw, fun D hD => ?_⟩
      rcases Multiset.mem_cons.mp hD with rfl | hD
      · rcases hcov C (Multiset.mem_cons_self C rest) with ⟨c, hc, hsub⟩
        exact ⟨c, hc, hsub.trans (Finset.subset_insert _ C)⟩
      · rcases Multiset.mem_cons.mp hD with rfl | hD
        · rcases hcov C (Multiset.mem_cons_self C rest) with ⟨c, hc, hsub⟩
          exact ⟨c, hc, hsub.trans (Finset.subset_insert _ C)⟩
        · exact hcov D (Multiset.mem_cons_of_mem hD)
    | resolve rest C v _ _ =>
      rcases hcov (insert (v, true) C) (Multiset.mem_cons_self _ _) with ⟨c₁, hc₁, hsub₁⟩
      rcases hcov (insert (v, false) C)
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with ⟨c₂, hc₂, hsub₂⟩
      by_cases hv1 : (v, true) ∈ c₁
      · by_cases hv2 : (v, false) ∈ c₂
        · let cr := c₁.resolvent c₂ v
          have hcr_sub : cr.toFinset ⊆ C := by
            intro l hl
            rw [List.mem_toFinset, Clause.mem_resolvent] at hl
            rcases hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
            · have := hsub₁ (List.mem_toFinset.mpr h1)
              exact (Finset.mem_insert.mp this).resolve_left hne
            · have := hsub₂ (List.mem_toFinset.mpr h2)
              exact (Finset.mem_insert.mp this).resolve_left hne
          refine ⟨cr :: ls, hls.resolvent v hc₁ hc₂ hv1 hv2, by simp, ?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact le_trans (Finset.card_le_card hcr_sub) (hNw C (Multiset.mem_cons_self C rest))
            · exact hw c hc
          · intro D hD
            rcases Multiset.mem_cons.mp hD with rfl | hD
            · exact ⟨cr, List.mem_cons_self, hcr_sub⟩
            · rcases hcov D (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hD)) with
                ⟨c, hc, hsub⟩
              exact ⟨c, List.mem_cons_of_mem cr hc, hsub⟩
        · have hsub2' : c₂.toFinset ⊆ C := by
            intro l hl
            have hmem := hsub₂ hl
            exact (Finset.mem_insert.mp hmem).resolve_left
              (fun heq => hv2 (heq ▸ List.mem_toFinset.mp hl))
          refine ⟨ls, hls, Nat.le_succ _, hw, fun D hD => ?_⟩
          rcases Multiset.mem_cons.mp hD with rfl | hD
          · exact ⟨c₂, hc₂, hsub2'⟩
          · exact hcov D (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hD))
      · have hsub1' : c₁.toFinset ⊆ C := by
          intro l hl
          have hmem := hsub₁ hl
          exact (Finset.mem_insert.mp hmem).resolve_left
            (fun heq => hv1 (heq ▸ List.mem_toFinset.mp hl))
        refine ⟨ls, hls, Nat.le_succ _, hw, fun D hD => ?_⟩
        rcases Multiset.mem_cons.mp hD with rfl | hD
        · exact ⟨c₁, hc₁, hsub1'⟩
        · exact hcov D (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hD))
  -- Induct along `π.configs`.
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) →
      (∀ M ∈ L, ∀ C ∈ M, C.card ≤ π.width) →
      ∀ ls : List (Clause V), φ.IsProof ls → (∀ c ∈ ls, c.width ≤ π.width) →
      (∀ C ∈ L.head hne, ∃ c ∈ ls, c.toFinset ⊆ C) →
      ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + (L.length - 1) ∧
        (∀ c ∈ ls', c.width ≤ π.width) ∧ (∀ C ∈ L.getLast hne, ∃ c ∈ ls', c.toFinset ⊆ C) := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch hw ls hls hls_w hcov
      cases tl with
      | nil => exact ⟨ls, hls, by simp, hls_w, hcov⟩
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        obtain ⟨ls1, hls1, hlen1, hw1, hcov1⟩ :=
          hstep hch.1 (hw b (List.mem_cons_of_mem a List.mem_cons_self)) ls hls hls_w hcov
        obtain ⟨ls2, hls2, hlen2, hw2, hcov2⟩ :=
          ih (List.cons_ne_nil b tl') hch.2 (fun M hM => hw M (List.mem_cons_of_mem a hM))
            ls1 hls1 hw1 hcov1
        refine ⟨ls2, hls2, ?_, hw2, by simpa using hcov2⟩
        simp only [List.length_cons] at hlen2 ⊢
        omega
  obtain ⟨ls0, hls0, hlen0, hw0, hcov0⟩ :=
    hinit π.start href.1 (fun C hC => π.card_le_width (List.head_mem π.nonempty) hC)
  obtain ⟨ls, hls, hlen, hw, hcov⟩ :=
    hchain π.configs π.nonempty π.valid (fun M hM C hC => π.card_le_width hM hC)
      ls0 hls0 hw0 hcov0
  rcases hcov ∅ href.2 with ⟨c, hc, hsub⟩
  have hc_nil : c = [] := by
    cases c with
    | nil => rfl
    | cons l tl =>
      have := hsub (List.mem_toFinset.mpr List.mem_cons_self)
      simp at this
  have hsteps := revRes_start_add_steps_le_size π href
  refine ⟨ls, hls, hc_nil ▸ hc, ?_, (hmax_le ls π.width).mpr hw⟩
  simp only [RevResDeriv.steps_eq_sub] at hsteps
  omega

/-- Multilinear polynomial encoding the negation of a `RevClause`: `1` iff the clause is
falsified. -/
@[expose] public noncomputable def clauseNegRevML {V : Type*} [DecidableEq V]
    (C : RevClause V) : MLPoly V ℤ :=
  termML (C.toList.map Std.Sat.Literal.negate)

public theorem clauseNegRevML_eq_termML {V : Type*} [DecidableEq V] (C : RevClause V) :
    clauseNegRevML C = termML (C.toList.map Std.Sat.Literal.negate) := rfl

public theorem evalML_clauseNegRevML {V : Type*} [DecidableEq V]
    (C : RevClause V) (x : V → Bool) :
    evalML (clauseNegRevML C) x = if evalRevClause x C then 0 else 1 := by
  unfold clauseNegRevML
  rw [evalML_termML]
  by_cases hC : evalRevClause x C = true
  · simp only [hC, ↓reduceIte]
    rw [ite_eq_right_iff]
    intro hall
    rcases (evalRevClause_eq_true_iff x C).mp hC with ⟨l, hl, hxl⟩
    have hneg := hall l.negate (List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl, rfl⟩)
    rw [Literal.eval_negate, Bool.not_eq_true'] at hneg
    have hlt : Literal.eval x l = true := (Literal.eval_eq_true_iff x l).mpr hxl
    rw [hlt] at hneg
    exact absurd hneg.symm Bool.false_ne_true
  · have hCf : evalRevClause x C = false := Bool.eq_false_iff.mpr hC
    simp only [hCf, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_left_iff]
    intro hnot
    exfalso
    apply hnot
    intro l' hl'
    rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
    rw [Literal.eval_negate, Bool.not_eq_true']
    by_contra hlt
    simp only [Bool.not_eq_false] at hlt
    have htrue : evalRevClause x C = true :=
      (evalRevClause_eq_true_iff x C).mpr
        ⟨l, Finset.mem_toList.mp hl, (Literal.eval_eq_true_iff x l).mp hlt⟩
    exact hC htrue

public theorem clauseNegRevML_toFinset {V : Type*} [DecidableEq V] (c : Clause V) :
    clauseNegRevML c.toFinset = clauseNegML c := by
  apply eq_of_evalML_eq; intro x
  rw [evalML_clauseNegRevML, evalML_clauseNegML, evalRevClause_toFinset]

public theorem clauseNegRevML_step {V : Type*} [DecidableEq V]
    {M N : Multiset (RevClause V)} (h : RevResStep V M N) :
    (M.map clauseNegRevML).sum = (N.map clauseNegRevML).sum := by
  have hsum_eval : ∀ (K : Multiset (RevClause V)) (x : V → Bool),
      evalML (K.map clauseNegRevML).sum x =
        ((K.filter fun C => evalRevClause x C = false).card : ℤ) := by
    intro K x
    induction K using Multiset.induction_on with
    | empty => simp [evalML_zero]
    | cons C rest ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, evalML_add, evalML_clauseNegRevML, ih,
        Multiset.filter_cons]
      cases hC : evalRevClause x C <;> simp [add_comm]
  apply eq_of_evalML_eq; intro x
  rw [hsum_eval, hsum_eval, revResStep_count_false x h]

public theorem clauseNegRevML_deriv {V : Type*} [DecidableEq V] (π : RevResDeriv V) :
    (π.start.map clauseNegRevML).sum = (π.finish.map clauseNegRevML).sum := by
  have hchain : ∀ (L : List (Multiset (RevClause V))) (hne : L ≠ []),
      L.IsChain (RevResStep V) →
      ((L.head hne).map clauseNegRevML).sum = ((L.getLast hne).map clauseNegRevML).sum := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ih =>
      intro _ hch
      cases tl with
      | nil => rfl
      | cons b tl' =>
        rw [List.isChain_cons_cons] at hch
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b tl')]
        exact (clauseNegRevML_step hch.1).trans (ih (List.cons_ne_nil b tl') hch.2)
  exact hchain π.configs π.nonempty π.valid


end

end Papers.arxiv_2205_02168
