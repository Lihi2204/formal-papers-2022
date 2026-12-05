module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2204_14023.Defs

import Mathlib.Data.Fintype.BigOperators

/-!
# Rectangular Grid Model and Down-Step Height Statistics Modulo $k$

This module establishes the bijection between $k_t$-Dyck paths of length $(k + 1)n$ and valid
monotone sequences of up-step counts preceding each down-step (the rectangular grid model of paths
from $(0, 0)$ to $(kn, n)$ weakly below $ky = x + t$), equips `GenDyckPath k t n` with a computable
`Fintype` instance, and formalizes the down-step endpoint height statistics modulo $k$ and refined
sets $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ from `arXiv:2204.14023v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_14023.GenDyckPath.IsValidUpSeq`,
  `Papers.arxiv_2204_14023.GenDyckPath.equivUpSeq`,
  `Papers.arxiv_2204_14023.GenDyckPath.upBeforeDown`,
  `Papers.arxiv_2204_14023.GenDyckPath.instFintype`: rectangular grid equivalence, up-step count
  projection, and computable finiteness of $k_t$-Dyck paths.
- `Papers.arxiv_2204_14023.GenDyckPath.downStepCountMod`,
  `Papers.arxiv_2204_14023.GenDyckPath.downStepCountMod_eq_card_upBeforeDown`,
  `Papers.arxiv_2204_14023.GenDyckPath.sum_downStepCountMod`: down-step endpoint height counts
  modulo $k$ and partition of the $n$ down-steps across the $k$ residue classes.
- `Papers.arxiv_2204_14023.GenDyckPath.pathsWithModCounts`,
  `Papers.arxiv_2204_14023.GenDyckPath.card_pathsWithModCounts_three_one_three`: refined path
  sets $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ and enumeration of $\mathcal{K}_{3, 1}^3(1, 0, 2)$.

## Source correspondence

- `modk.tex` (lines 163–170, rectangular grid model):
  `GenDyckPath.IsValidUpSeq`, `GenDyckPath.equivUpSeq`, `GenDyckPath.upBeforeDown`.
- `modk.tex` (lines 172–179, refined sets
  $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$): `GenDyckPath.downStepCountMod`,
  `GenDyckPath.pathsWithModCounts`, `GenDyckPath.sum_downStepCountMod`.
- `modk.tex` (lines 181–213, five-path enumeration for
  $\mathcal{K}_{3, 1}^3(1, 0, 2)$): `GenDyckPath.card_pathsWithModCounts_three_one_three`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

namespace GenDyckPath

private lemma count_take_le_count (a : DyckStep) (l : List DyckStep) (m : ℕ) :
    (l.take m).count a ≤ l.count a := by
  have h : l.count a = (l.take m).count a + (l.drop m).count a := by
    rw [← List.count_append, List.take_append_drop]
  omega

private lemma take_succ_eq_append_getElem (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]'hi] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

/-! ### Rectangular grid / monotone up-count equivalence and `Fintype` -/

/-- Validity predicate for the sequence `u : Fin n → ℕ` recording the number of up-steps strictly
before the `m`-th down-step (equivalently, the $x$-coordinates of the vertical `(0, 1)` steps in
the rectangular grid from `(0, 0)` to `(k * n, n)` staying weakly below `k * y = x + t`). -/
def IsValidUpSeq (k t n : ℕ) (u : Fin n → ℕ) : Prop :=
  Monotone u ∧ (∀ m : Fin n, u m ≤ k * n) ∧ (∀ m : Fin n, (m.val + 1) * k ≤ u m + t)

@[simp, grind =]
theorem isValidUpSeq_iff {k t n : ℕ} {u : Fin n → ℕ} :
    IsValidUpSeq k t n u ↔
      Monotone u ∧ (∀ m : Fin n, u m ≤ k * n) ∧ (∀ m : Fin n, (m.val + 1) * k ≤ u m + t) := by
  rfl

/-- Computable decidability for `IsValidUpSeq k t n`. -/
instance instDecidablePredIsValidUpSeq (k t n : ℕ) : DecidablePred (IsValidUpSeq k t n) :=
  fun u ↦ decidable_of_iff
    ((∀ a b : Fin n, a ≤ b → u a ≤ u b) ∧
      (∀ m : Fin n, u m ≤ k * n) ∧
      (∀ m : Fin n, (m.val + 1) * k ≤ u m + t))
    isValidUpSeq_iff.symm

/-- Given a starting `.U`-step count `c`, records the running `.U`-step count immediately before
each `.D` step in a list of `DyckStep`s. -/
def upCountsFrom (c : ℕ) : List DyckStep → List ℕ
  | [] => []
  | .U :: rest => upCountsFrom (c + 1) rest
  | .D :: rest => c :: upCountsFrom c rest

theorem upCountsFrom_def (c : ℕ) (l : List DyckStep) :
    upCountsFrom c l = match l with
      | [] => []
      | .U :: rest => upCountsFrom (c + 1) rest
      | .D :: rest => c :: upCountsFrom c rest := by
  rcases l with _ | ⟨_ | _, _⟩ <;> rfl

@[simp, grind =]
theorem upCountsFrom_nil (c : ℕ) : upCountsFrom c [] = [] := by rfl

@[simp, grind =]
theorem upCountsFrom_cons_U (c : ℕ) (rest : List DyckStep) :
    upCountsFrom c (.U :: rest) = upCountsFrom (c + 1) rest := by rfl

@[simp, grind =]
theorem upCountsFrom_cons_D (c : ℕ) (rest : List DyckStep) :
    upCountsFrom c (.D :: rest) = c :: upCountsFrom c rest := by rfl

/-- Inverse run-length reconstruction of a `DyckStep` list from an initial `.U`-count `c`, a final
`.U`-count `totalU`, and the monotone list of `.U`-counts at each `.D` step. -/
def stepsFromUpCounts (c totalU : ℕ) : List ℕ → List DyckStep
  | [] => List.replicate (totalU - c) .U
  | u :: rest => List.replicate (u - c) .U ++ (.D :: stepsFromUpCounts u totalU rest)

theorem stepsFromUpCounts_def (c totalU : ℕ) (us : List ℕ) :
    stepsFromUpCounts c totalU us = match us with
      | [] => List.replicate (totalU - c) .U
      | u :: rest => List.replicate (u - c) .U ++ (.D :: stepsFromUpCounts u totalU rest) := by
  cases us <;> rfl

@[simp, grind =]
theorem stepsFromUpCounts_nil (c totalU : ℕ) :
    stepsFromUpCounts c totalU [] = List.replicate (totalU - c) .U := by rfl

@[simp, grind =]
theorem stepsFromUpCounts_cons (c totalU u : ℕ) (rest : List ℕ) :
    stepsFromUpCounts c totalU (u :: rest) =
      List.replicate (u - c) .U ++ (.D :: stepsFromUpCounts u totalU rest) := by rfl

private lemma length_upCountsFrom (c : ℕ) (l : List DyckStep) :
    (upCountsFrom c l).length = l.count .D := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih => cases s <;> simp [ih]

private lemma upCountsFrom_append (c : ℕ) (l₁ l₂ : List DyckStep) :
    upCountsFrom c (l₁ ++ l₂) = upCountsFrom c l₁ ++ upCountsFrom (c + l₁.count .U) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | U =>
      simp only [List.cons_append, upCountsFrom_cons_U, List.count_cons_self]
      rw [ih (c + 1)]
      congr 2
      omega
    | D =>
      simp [ih]

private lemma upCountsFrom_replicate_U (c m : ℕ) :
    upCountsFrom c (List.replicate m .U) = [] := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => exact ih (c + 1)

private lemma mem_upCountsFrom_bounds {c x : ℕ} {l : List DyckStep} (hx : x ∈ upCountsFrom c l) :
    c ≤ x ∧ x ≤ c + l.count .U := by
  induction l generalizing c with
  | nil => simp at hx
  | cons s rest ih =>
    cases s with
    | U =>
      obtain ⟨h₁, h₂⟩ := ih (c := c + 1) hx
      simp only [List.count_cons_self]
      omega
    | D =>
      simp only [upCountsFrom_cons_D, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · omega
      · obtain ⟨h₁, h₂⟩ := ih hx'
        rw [List.count_cons_of_ne (by decide : DyckStep.D ≠ DyckStep.U)]
        omega

private lemma pairwise_le_upCountsFrom (c : ℕ) (l : List DyckStep) :
    (upCountsFrom c l).Pairwise (· ≤ ·) := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | U => exact ih (c + 1)
    | D =>
      simp only [upCountsFrom_cons_D, List.pairwise_cons]
      exact ⟨fun x hx ↦ (mem_upCountsFrom_bounds hx).1, ih c⟩

private lemma upCountsFrom_getElem_of_getElem_eq_D (c : ℕ) (l : List DyckStep)
    {i : ℕ} (hi : i < l.length) (hD : l[i] = .D) :
    ∃ hr : (l.take i).count .D < (upCountsFrom c l).length,
      (upCountsFrom c l)[(l.take i).count .D]'hr = c + (l.take i).count .U := by
  have hsplit : l = l.take i ++ (.D :: l.drop (i + 1)) := by
    rw [← hD, List.cons_getElem_drop_succ, List.take_append_drop]
  have hcnt : (l.take i).count .D < l.count .D := by
    conv_rhs => rw [hsplit]
    simp only [List.count_append, List.count_cons_self]
    omega
  refine ⟨by rwa [length_upCountsFrom], ?_⟩
  have happ : upCountsFrom c l =
      upCountsFrom c (l.take i) ++
        ((c + (l.take i).count .U) :: upCountsFrom (c + (l.take i).count .U) (l.drop (i + 1))) := by
    conv_lhs => rw [hsplit]
    rw [upCountsFrom_append, upCountsFrom_cons_D]
  have hlen : (upCountsFrom c (l.take i)).length = (l.take i).count .D :=
    length_upCountsFrom c (l.take i)
  simp [happ, List.getElem_append_right (le_of_eq hlen), hlen]

private lemma exists_getElem_eq_D_of_lt_count_D (l : List DyckStep) {r : ℕ}
    (hr : r < l.count .D) :
    ∃ i : ℕ, ∃ hi : i < l.length, l[i]'hi = .D ∧ (l.take i).count .D = r := by
  induction l generalizing r with
  | nil =>
    rw [List.count_nil] at hr
    omega
  | cons s rest ih =>
    cases s with
    | U =>
      have hr' : r < rest.count .D := by
        simpa [List.count_cons_of_ne (by decide : DyckStep.U ≠ DyckStep.D)] using hr
      obtain ⟨i, hi, hD, hcnt⟩ := ih hr'
      exact ⟨i + 1, Nat.succ_lt_succ hi, hD, by simp [hcnt]⟩
    | D =>
      cases r with
      | zero => exact ⟨0, by simp, rfl, by simp⟩
      | succ r' =>
        have hr' : r' < rest.count .D := by
          rw [List.count_cons_self] at hr
          omega
        obtain ⟨i, hi, hD, hcnt⟩ := ih hr'
        exact ⟨i + 1, Nat.succ_lt_succ hi, hD, by simp [hcnt]⟩

private lemma eq_of_getElem_eq_D_of_take_count_eq (l : List DyckStep)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < l.length) (hi₂ : i₂ < l.length)
    (hD₁ : l[i₁]'hi₁ = .D) (hD₂ : l[i₂]'hi₂ = .D)
    (heq : (l.take i₁).count .D = (l.take i₂).count .D) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exfalso
    have hle : (l.take (i₁ + 1)).count .D ≤ (l.take i₂).count .D := by
      have hsub : l.take (i₁ + 1) = (l.take i₂).take (i₁ + 1) := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [hsub]
      exact count_take_le_count _ _ _
    have hsucc : (l.take (i₁ + 1)).count .D = (l.take i₁).count .D + 1 := by
      rw [take_succ_eq_append_getElem l hi₁, hD₁]
      simp
    omega
  · rfl
  · exfalso
    have hle : (l.take (i₂ + 1)).count .D ≤ (l.take i₁).count .D := by
      have hsub : l.take (i₂ + 1) = (l.take i₁).take (i₂ + 1) := by
        rw [List.take_take, min_eq_left (by omega)]
      rw [hsub]
      exact count_take_le_count _ _ _
    have hsucc : (l.take (i₂ + 1)).count .D = (l.take i₂).count .D + 1 := by
      rw [take_succ_eq_append_getElem l hi₂, hD₂]
      simp
    omega

private lemma stepsFromUpCounts_succ_of_lt {c totalU : ℕ} {us : List ℕ}
    (hc : c < totalU) (hus : ∀ x ∈ us, c + 1 ≤ x) :
    stepsFromUpCounts c totalU us = .U :: stepsFromUpCounts (c + 1) totalU us := by
  cases us with
  | nil =>
    simp only [stepsFromUpCounts_nil]
    have hsub : totalU - c = (totalU - (c + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ]
  | cons u rest =>
    have hu : c + 1 ≤ u := hus u (by simp)
    simp only [stepsFromUpCounts_cons]
    have hsub : u - c = (u - (c + 1)) + 1 := by omega
    rw [hsub, List.replicate_succ, List.cons_append]

private lemma stepsFromUpCounts_upCountsFrom (c : ℕ) (l : List DyckStep) :
    stepsFromUpCounts c (c + l.count .U) (upCountsFrom c l) = l := by
  induction l generalizing c with
  | nil => simp
  | cons s rest ih =>
    cases s with
    | U =>
      simp only [upCountsFrom_cons_U, List.count_cons_self]
      rw [stepsFromUpCounts_succ_of_lt (by omega)
        (fun x hx ↦ (mem_upCountsFrom_bounds hx).1)]
      have hadd : c + (rest.count .U + 1) = c + 1 + rest.count .U := by omega
      rw [hadd, ih (c + 1)]
    | D =>
      simp [ih c]

private lemma count_U_stepsFromUpCounts {c totalU : ℕ} {us : List ℕ}
    (hc : c ≤ totalU) (hchain : List.IsChain (· ≤ ·) (c :: us))
    (hub : ∀ x ∈ us, x ≤ totalU) :
    (stepsFromUpCounts c totalU us).count .U = totalU - c := by
  induction us generalizing c with
  | nil => simp
  | cons u rest ih =>
    rw [List.isChain_cons_cons] at hchain
    have hu_ub : u ≤ totalU := hub u (by simp)
    have hrec := ih hu_ub hchain.2 (fun x hx ↦ hub x (List.mem_cons_of_mem _ hx))
    have hhead : (List.replicate (u - c) DyckStep.U).count .U = u - c := by
      simp
    have hcons : (DyckStep.D :: stepsFromUpCounts u totalU rest).count .U = totalU - u := by
      rw [List.count_cons_of_ne (by decide : DyckStep.D ≠ DyckStep.U), hrec]
    simp only [stepsFromUpCounts_cons, List.count_append, hhead, hcons]
    omega

private lemma count_D_stepsFromUpCounts (c totalU : ℕ) (us : List ℕ) :
    (stepsFromUpCounts c totalU us).count .D = us.length := by
  induction us generalizing c with
  | nil => simp [List.count_replicate]
  | cons u rest ih => simp [List.count_replicate, ih u]

private lemma upCountsFrom_stepsFromUpCounts {c totalU : ℕ} {us : List ℕ}
    (hchain : List.IsChain (· ≤ ·) (c :: us)) :
    upCountsFrom c (stepsFromUpCounts c totalU us) = us := by
  induction us generalizing c with
  | nil => simp [upCountsFrom_replicate_U]
  | cons u rest ih =>
    rw [List.isChain_cons_cons] at hchain
    simp only [stepsFromUpCounts_cons]
    rw [upCountsFrom_append, upCountsFrom_replicate_U, List.nil_append, List.count_replicate_self]
    have hcu : c + (u - c) = u := Nat.add_sub_of_le hchain.1
    rw [hcu, upCountsFrom_cons_D, ih hchain.2]

private lemma isChain_zero_ofFn {n : ℕ} {u : Fin n → ℕ} (hmono : Monotone u) :
    List.IsChain (· ≤ ·) (0 :: List.ofFn u) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  cases i with
  | zero => exact Nat.zero_le _
  | succ j =>
    simp only [List.length_cons, List.length_ofFn] at hi
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    exact hmono (Fin.mk_le_mk.mpr (Nat.le_succ j))

private lemma isValidUpSeq_of_path {k t n : ℕ} (p : GenDyckPath k t n) :
    IsValidUpSeq k t n (fun m : Fin n ↦
      (upCountsFrom 0 p.steps)[m.val]'(by
        rw [length_upCountsFrom, p.count_down]; exact m.isLt)) := by
  have hlen : (upCountsFrom 0 p.steps).length = n := by
    rw [length_upCountsFrom, p.count_down]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (pairwise_le_upCountsFrom 0 p.steps) a.val b.val
        (by rw [hlen]; exact a.isLt) (by rw [hlen]; exact b.isLt) hlt
  · intro m
    have hmem : (upCountsFrom 0 p.steps)[m.val]'(by rw [hlen]; exact m.isLt) ∈
        upCountsFrom 0 p.steps :=
      List.getElem_mem _
    have hb := (mem_upCountsFrom_bounds hmem).2
    simpa [p.count_up] using hb
  · intro m
    obtain ⟨i, hi, hD, hcnt⟩ :=
      exists_getElem_eq_D_of_lt_count_D p.steps (by rw [p.count_down]; exact m.isLt)
    obtain ⟨_, hval⟩ := upCountsFrom_getElem_of_getElem_eq_D 0 p.steps hi hD
    have hval' : (upCountsFrom 0 p.steps)[m.val]'(by rw [hlen]; exact m.isLt) =
        (p.steps.take i).count .U := by
      simpa [hcnt] using hval
    have hge := p.height_ge (i + 1) (Nat.succ_le_of_lt hi)
    rw [sum_map_stepDisplacement, take_succ_eq_append_getElem p.steps hi, hD] at hge
    have hcntU : (p.steps.take i ++ [DyckStep.D]).count .U = (p.steps.take i).count .U := by
      simp
    have hcntD : (p.steps.take i ++ [DyckStep.D]).count .D = m.val + 1 := by
      simp [hcnt]
    rw [hcntU, hcntD, ← hval'] at hge
    suffices (((m.val + 1) * k : ℕ) : ℤ) ≤
        (((upCountsFrom 0 p.steps)[m.val]'(by rw [hlen]; exact m.isLt) + t : ℕ) : ℤ) from
      Int.ofNat_le.mp this
    push_cast at hge ⊢
    have hcomm : ((m.val : ℤ) + 1) * (k : ℤ) = (k : ℤ) * ((m.val : ℤ) + 1) := mul_comm _ _
    linarith

private lemma stepsFromUpCounts_count_up {k t n : ℕ}
    (u : {u : Fin n → ℕ // IsValidUpSeq k t n u}) :
    (stepsFromUpCounts 0 (k * n) (List.ofFn u.1)).count .U = k * n := by
  have hub : ∀ x ∈ List.ofFn u.1, x ≤ k * n := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨m, rfl⟩ := hx
    exact u.2.2.1 m
  simpa using count_U_stepsFromUpCounts (Nat.zero_le _) (isChain_zero_ofFn u.2.1) hub

private lemma stepsFromUpCounts_height_ge {k t n : ℕ}
    (u : {u : Fin n → ℕ // IsValidUpSeq k t n u}) :
    ∀ m ≤ (stepsFromUpCounts 0 (k * n) (List.ofFn u.1)).length,
      -(t : ℤ) ≤
        (((stepsFromUpCounts 0 (k * n) (List.ofFn u.1)).take m).map (stepDisplacement k)).sum := by
  intro m _
  set l := stepsFromUpCounts 0 (k * n) (List.ofFn u.1)
  have hup_eq : upCountsFrom 0 l = List.ofFn u.1 :=
    upCountsFrom_stepsFromUpCounts (isChain_zero_ofFn u.2.1)
  have hcntD_tot : l.count .D = n := by simp [l, count_D_stepsFromUpCounts]
  rw [sum_map_stepDisplacement]
  set d := (l.take m).count .D
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [hd0]
    omega
  · have hd_lt : d - 1 < n := by
      have hd_le : d ≤ l.count .D := count_take_le_count _ _ _
      omega
    have happ : upCountsFrom 0 l =
        upCountsFrom 0 (l.take m) ++ upCountsFrom ((l.take m).count .U) (l.drop m) := by
      conv_lhs => rw [← List.take_append_drop m l]
      simpa using upCountsFrom_append 0 (l.take m) (l.drop m)
    have hlen_take : (upCountsFrom 0 (l.take m)).length = d :=
      length_upCountsFrom 0 (l.take m)
    have hd_lt_take : d - 1 < (upCountsFrom 0 (l.take m)).length := by omega
    have hget_eq : (upCountsFrom 0 (l.take m))[d - 1]'hd_lt_take = u.1 ⟨d - 1, hd_lt⟩ := by
      have h1 : (upCountsFrom 0 l)[d - 1]'(by rw [hup_eq, List.length_ofFn]; exact hd_lt) =
          (upCountsFrom 0 (l.take m))[d - 1]'hd_lt_take := by
        simp [happ, List.getElem_append_left hd_lt_take]
      have h2 : (upCountsFrom 0 l)[d - 1]'(by rw [hup_eq, List.length_ofFn]; exact hd_lt) =
          u.1 ⟨d - 1, hd_lt⟩ := by
        simp [hup_eq]
      exact h1.symm.trans h2
    have hmem : (upCountsFrom 0 (l.take m))[d - 1]'hd_lt_take ∈ upCountsFrom 0 (l.take m) :=
      List.getElem_mem _
    have hle_U : u.1 ⟨d - 1, hd_lt⟩ ≤ (l.take m).count .U := by
      simpa [hget_eq] using (mem_upCountsFrom_bounds hmem).2
    have hbound := u.2.2.2 ⟨d - 1, hd_lt⟩
    simp only at hbound
    rw [Nat.sub_add_cancel hdpos] at hbound
    have hmul_eq : ((d * k : ℕ) : ℤ) = (k : ℤ) * (d : ℤ) := by push_cast; ring
    have hboundZ : ((d * k : ℕ) : ℤ) ≤ ((l.take m).count .U : ℤ) + (t : ℤ) := by
      exact_mod_cast le_trans hbound (Nat.add_le_add_right hle_U t)
    linarith

/-- Explicit equivalence between $k_t$-Dyck paths of length `(k + 1) * n` and valid monotone
sequences `u : Fin n → ℕ` recording the number of up-steps strictly before each down-step
(the rectangular grid model). -/
def equivUpSeq (k t n : ℕ) : GenDyckPath k t n ≃ {u : Fin n → ℕ // IsValidUpSeq k t n u} where
  toFun p :=
    ⟨fun m ↦ (upCountsFrom 0 p.steps)[m.val]'(by
      rw [length_upCountsFrom, p.count_down]; exact m.isLt),
      by exact isValidUpSeq_of_path p⟩
  invFun u :=
    { steps := stepsFromUpCounts 0 (k * n) (List.ofFn u.1)
      count_up := by exact stepsFromUpCounts_count_up u
      count_down := by simp [count_D_stepsFromUpCounts]
      height_ge := by exact stepsFromUpCounts_height_ge u }
  left_inv p := by
    ext1
    have hofFn : List.ofFn (fun m : Fin n ↦
        (upCountsFrom 0 p.steps)[m.val]'(by
          rw [length_upCountsFrom, p.count_down]; exact m.isLt)) =
        upCountsFrom 0 p.steps := by
      apply List.ext_getElem
      · rw [List.length_ofFn, length_upCountsFrom, p.count_down]
      · intro i hi₁ hi₂
        simp
    change stepsFromUpCounts 0 (k * n) _ = p.steps
    rw [hofFn, ← p.count_up]
    simpa using stepsFromUpCounts_upCountsFrom 0 p.steps
  right_inv u := by
    ext m
    have hup : upCountsFrom 0 (stepsFromUpCounts 0 (k * n) (List.ofFn u.1)) = List.ofFn u.1 :=
      upCountsFrom_stepsFromUpCounts (isChain_zero_ofFn u.2.1)
    simp [hup]

/-- Number of `.U` steps occurring strictly before the `m`-th `.D` step of `p` (`0`-indexed). -/
def upBeforeDown {k t n : ℕ} (p : GenDyckPath k t n) : Fin n → ℕ :=
  (equivUpSeq k t n p).1

theorem upBeforeDown_def {k t n : ℕ} (p : GenDyckPath k t n) :
    p.upBeforeDown = (equivUpSeq k t n p).1 := by rfl

@[simp, grind =]
theorem coe_equivUpSeq {k t n : ℕ} (p : GenDyckPath k t n) :
    (equivUpSeq k t n p).1 = p.upBeforeDown := by rfl

@[simp, grind =]
theorem upBeforeDown_equivUpSeq_symm {k t n : ℕ}
    (u : {u : Fin n → ℕ // IsValidUpSeq k t n u}) :
    ((equivUpSeq k t n).symm u).upBeforeDown = u.1 := by
  rw [upBeforeDown_def, Equiv.apply_symm_apply]

/-- Value of `upBeforeDown` in terms of `upCountsFrom 0 p.steps`. -/
theorem upBeforeDown_eq_upCountsFrom {k t n : ℕ} (p : GenDyckPath k t n) (m : Fin n) :
    p.upBeforeDown m = (upCountsFrom 0 p.steps)[m.val]'(by
      rw [length_upCountsFrom, p.count_down]; exact m.isLt) := by rfl

/-- `ofLe` preserves `upBeforeDown`. -/
@[simp, grind =]
theorem upBeforeDown_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n) :
    (ofLe h p).upBeforeDown = p.upBeforeDown := by
  ext m
  simp [upBeforeDown_eq_upCountsFrom]

/-- The up-step count sequence `p.upBeforeDown` of any $k_t$-Dyck path satisfies `IsValidUpSeq`. -/
theorem isValidUpSeq_upBeforeDown {k t n : ℕ} (p : GenDyckPath k t n) :
    IsValidUpSeq k t n p.upBeforeDown := by
  exact (equivUpSeq k t n p).2

/-- A $k_t$-Dyck path is uniquely determined by its up-step count sequence `upBeforeDown`. -/
theorem upBeforeDown_injective (k t n : ℕ) :
    Function.Injective (upBeforeDown (k := k) (t := t) (n := n)) := by
  intro p₁ p₂ h
  apply (equivUpSeq k t n).injective
  exact Subtype.ext h

/-- Computable `Fintype` instance on valid up-step sequences
`{u : Fin n → ℕ // IsValidUpSeq k t n u}` via embedding into `Fin n → Fin (k * n + 1)`. -/
instance instFintypeUpSeq (k t n : ℕ) : Fintype {u : Fin n → ℕ // IsValidUpSeq k t n u} :=
  Fintype.subtype
    (((Finset.univ : Finset (Fin n → Fin (k * n + 1))).map
      ⟨fun v m ↦ (v m).val, fun _ _ h ↦ funext fun m ↦ Fin.ext (congrFun h m)⟩).filter
      (IsValidUpSeq k t n))
    (fun u ↦ by
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hu⟩ ↦ hu,
        fun hu ↦ ⟨⟨fun m ↦ ⟨u m, Nat.lt_succ_of_le (hu.2.1 m)⟩, rfl⟩, hu⟩⟩)

/-- Computable `Fintype` instance on `GenDyckPath k t n` transferred across `equivUpSeq`. -/
instance instFintype (k t n : ℕ) : Fintype (GenDyckPath k t n) :=
  Fintype.ofEquiv {u : Fin n → ℕ // IsValidUpSeq k t n u} (equivUpSeq k t n).symm

/-- There is exactly `1` $k_t$-Dyck path when `n = 0`. -/
theorem card_zero (k t : ℕ) : Fintype.card (GenDyckPath k t 0) = 1 :=
  Fintype.card_unique

/-- The set of $k_t$-Dyck paths of length `(k + 1) * n` is always nonempty (`card > 0`). -/
theorem card_pos (k t n : ℕ) : 0 < Fintype.card (GenDyckPath k t n) :=
  Fintype.card_pos

/-- When `t < k`, every down-step in a $k_t$-Dyck path is preceded by at least one up-step. -/
theorem one_le_upBeforeDown {k t n : ℕ} (ht : t < k) (p : GenDyckPath k t n) (m : Fin n) :
    1 ≤ p.upBeforeDown m := by
  have hvalid := p.isValidUpSeq_upBeforeDown.2.2 m
  have hk : 1 * k ≤ (m.val + 1) * k := Nat.mul_le_mul_right k (Nat.succ_pos m.val)
  omega

/-! ### Down-step height statistics modulo $k$ and $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ -/

/-- Number of down-steps `(1, -k)` of `p` whose endpoint height is congruent to `j.val + 1`
modulo `k` (representing residue class `i = j.val + 1 ∈ {1, ..., k}`). -/
def downStepCountMod {k t n : ℕ} (p : GenDyckPath k t n) (j : Fin k) : ℕ :=
  #{idx : Fin ((k + 1) * n) |
    p.step idx = .D ∧ p.height (idx.val + 1) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)]}

theorem downStepCountMod_def {k t n : ℕ} (p : GenDyckPath k t n) (j : Fin k) :
    p.downStepCountMod j =
      #{idx : Fin ((k + 1) * n) |
        p.step idx = .D ∧ p.height (idx.val + 1) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)]} := by rfl

/-- Because down-steps change height by `-k ≡ 0 (mod k)`, the number of down-steps of `p` ending
at height `j.val + 1 (mod k)` equals the number of down-steps preceded by `j.val + 1 (mod k)`
up-steps. -/
theorem downStepCountMod_eq_card_upBeforeDown {k t n : ℕ} (p : GenDyckPath k t n) (j : Fin k) :
    p.downStepCountMod j =
      #{m : Fin n | (p.upBeforeDown m : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)]} := by
  rw [downStepCountMod_def]
  apply Finset.card_bij (fun idx hidx ↦
    ⟨(p.steps.take idx.val).count .D, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, step_apply] at hidx
      have hi : idx.val < p.steps.length := by rw [p.length_steps]; exact idx.isLt
      obtain ⟨hr, _⟩ := upCountsFrom_getElem_of_getElem_eq_D 0 p.steps hi hidx.1
      rwa [length_upCountsFrom, p.count_down] at hr⟩)
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, step_apply] at hidx ⊢
    have hi : idx.val < p.steps.length := by rw [p.length_steps]; exact idx.isLt
    have hD : p.steps[idx.val]'hi = .D := hidx.1
    obtain ⟨hr, hval⟩ := upCountsFrom_getElem_of_getElem_eq_D 0 p.steps hi hD
    have hup_eq : p.upBeforeDown ⟨(p.steps.take idx.val).count .D, by
        rwa [length_upCountsFrom, p.count_down] at hr⟩ = (p.steps.take idx.val).count .U := by
      simpa [upBeforeDown, equivUpSeq] using hval
    have htakeU : (p.steps.take (idx.val + 1)).count .U = (p.steps.take idx.val).count .U := by
      rw [take_succ_eq_append_getElem p.steps hi, hD]
      simp
    have hmod := p.height_modEq_count_up (idx.val + 1)
    rw [htakeU, ← hup_eq] at hmod
    exact hmod.symm.trans hidx.2
  · intro idx₁ hidx₁ idx₂ hidx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, step_apply] at hidx₁ hidx₂
    have hi₁ : idx₁.val < p.steps.length := by rw [p.length_steps]; exact idx₁.isLt
    have hi₂ : idx₂.val < p.steps.length := by rw [p.length_steps]; exact idx₂.isLt
    ext1
    exact eq_of_getElem_eq_D_of_take_count_eq p.steps hi₁ hi₂ hidx₁.1 hidx₂.1
      (congrArg Fin.val heq)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨i, hi, hD, hcnt⟩ :=
      exists_getElem_eq_D_of_lt_count_D p.steps (by rw [p.count_down]; exact m.isLt)
    let idx : Fin ((k + 1) * n) := ⟨i, by rw [← p.length_steps]; exact hi⟩
    refine ⟨idx, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, step_apply]
      refine ⟨hD, ?_⟩
      obtain ⟨_, hval⟩ := upCountsFrom_getElem_of_getElem_eq_D 0 p.steps hi hD
      have hup_eq : p.upBeforeDown m = (p.steps.take i).count .U := by
        simpa [upBeforeDown, equivUpSeq, hcnt] using hval
      have htakeU : (p.steps.take (i + 1)).count .U = (p.steps.take i).count .U := by
        rw [take_succ_eq_append_getElem p.steps hi, hD]
        simp
      have hmod := p.height_modEq_count_up (i + 1)
      rw [htakeU, ← hup_eq] at hmod
      exact hmod.trans hm
    · ext1
      exact hcnt

@[simp, grind =]
theorem downStepCountMod_equivUpSeq_symm {k t n : ℕ}
    (u : {u : Fin n → ℕ // IsValidUpSeq k t n u}) (j : Fin k) :
    ((equivUpSeq k t n).symm u).downStepCountMod j =
      #{m : Fin n | (u.1 m : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)]} := by
  rw [downStepCountMod_eq_card_upBeforeDown, upBeforeDown_equivUpSeq_symm]

@[simp, grind =]
theorem downStepCountMod_ofLe {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂) (p : GenDyckPath k t₁ n)
    (j : Fin k) :
    (ofLe h p).downStepCountMod j = p.downStepCountMod j := by
  simp [downStepCountMod_eq_card_upBeforeDown]

@[simp, grind =]
theorem downStepCountMod_zero {k t : ℕ} (p : GenDyckPath k t 0) (j : Fin k) :
    p.downStepCountMod j = 0 := by
  simp [downStepCountMod_eq_card_upBeforeDown]

/-- For `0 < k`, the counts of down-steps across the `k` residue classes `{1, ..., k}` sum to the
total number `n` of down-steps. -/
theorem sum_downStepCountMod {k t n : ℕ} (hk : 0 < k) (p : GenDyckPath k t n) :
    ∑ j : Fin k, p.downStepCountMod j = n := by
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  let resOf : ℤ → Fin k := fun x ↦
    ⟨((x - 1) % (k : ℤ)).toNat, by
      have hnn : 0 ≤ (x - 1) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
      have hlt : (x - 1) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
      omega⟩
  have hres_iff : ∀ (x : ℤ) (j : Fin k),
      x ≡ (j.val + 1 : ℤ) [ZMOD (k : ℤ)] ↔ resOf x = j := by
    intro x j
    have hnn : 0 ≤ (x - 1) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hval_res : ((resOf x).val : ℤ) = (x - 1) % (k : ℤ) := Int.toNat_of_nonneg hnn
    constructor
    · intro hmod
      ext1
      have hsub : x - 1 ≡ (j.val : ℤ) [ZMOD (k : ℤ)] := by
        simpa using hmod.sub_right 1
      have hmod_eq : (x - 1) % (k : ℤ) = (j.val : ℤ) % (k : ℤ) := hsub
      have hj_mod : (j.val : ℤ) % (k : ℤ) = (j.val : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)
      omega
    · rintro rfl
      rw [Int.ModEq]
      have h1 : (((resOf x).val : ℤ) + 1) % (k : ℤ) = (((x - 1) % (k : ℤ)) + 1) % (k : ℤ) := by
        rw [hval_res]
      rw [h1, Int.emod_add_emod]
      ring_nf
  have hcard_eq : ∀ j : Fin k, p.downStepCountMod j =
      #{m ∈ (Finset.univ : Finset (Fin n)) | resOf (p.upBeforeDown m : ℤ) = j} := by
    intro j
    rw [downStepCountMod_eq_card_upBeforeDown]
    congr 1
    ext m
    simp [hres_iff]
  simp_rw [hcard_eq]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun m : Fin n ↦ resOf (p.upBeforeDown m : ℤ))
    (fun _ _ ↦ Finset.mem_univ _)]
  simp

/-- The finite set $\mathcal{K}_{k, t}^n(a_1, \ldots, a_k)$ of $k_t$-Dyck paths of length
`(k + 1) * n` having `a j` down-steps with endpoint height `j.val + 1` modulo `k` for every
`j : Fin k`. -/
def pathsWithModCounts (k t n : ℕ) (a : Fin k → ℕ) : Finset (GenDyckPath k t n) :=
  {p : GenDyckPath k t n | p.downStepCountMod = a}

theorem pathsWithModCounts_def (k t n : ℕ) (a : Fin k → ℕ) :
    pathsWithModCounts k t n a =
      ({p : GenDyckPath k t n | p.downStepCountMod = a} : Finset (GenDyckPath k t n)) := by rfl

@[simp, grind =]
theorem mem_pathsWithModCounts {k t n : ℕ} {a : Fin k → ℕ} {p : GenDyckPath k t n} :
    p ∈ pathsWithModCounts k t n a ↔ p.downStepCountMod = a := by
  simp [pathsWithModCounts]

/-- When `0 < k` and `∑ j, a j ≠ n`, no $k_t$-Dyck path of length `(k + 1) * n` can have
down-step residue counts `a`. -/
theorem card_pathsWithModCounts_eq_zero_of_sum_ne {k t n : ℕ} (hk : 0 < k) {a : Fin k → ℕ}
    (ha : ∑ j : Fin k, a j ≠ n) :
    #(pathsWithModCounts k t n a) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_pathsWithModCounts] at hp
  apply ha
  rw [← hp]
  exact sum_downStepCountMod hk p

/-- Sanity check enumerating the five $3_1$-Dyck paths in $\mathcal{K}_{3, 1}^3(1, 0, 2)$,
matching the sequences `![3, 7, 9]`, `![4, 6, 9]`, `![4, 9, 9]`, `![7, 9, 9]`, and `![6, 7, 9]`
of up-steps preceding the three down-steps. -/
theorem card_pathsWithModCounts_three_one_three :
    #(pathsWithModCounts 3 1 3 ![1, 0, 2]) = 5 := by
  let S : Finset (ℕ × ℕ × ℕ) := {(3, 7, 9), (4, 6, 9), (4, 9, 9), (7, 9, 9), (6, 7, 9)}
  have hS_card : #S = 5 := by decide
  rw [← hS_card]
  apply Finset.card_bij (fun p _ ↦ (p.upBeforeDown 0, p.upBeforeDown 1, p.upBeforeDown 2))
  · intro p hp
    rw [mem_pathsWithModCounts] at hp
    have hv := p.isValidUpSeq_upBeforeDown
    let u0 := p.upBeforeDown 0
    let u1 := p.upBeforeDown 1
    let u2 := p.upBeforeDown 2
    have hmmono : u0 ≤ u1 ∧ u1 ≤ u2 := ⟨hv.1 (by decide), hv.1 (by decide)⟩
    have hub2 : u2 ≤ 9 := hv.2.1 2
    have hlb0 : 2 ≤ u0 := by have h := hv.2.2 0; change (0 + 1) * 3 ≤ u0 + 1 at h; omega
    have hlb1 : 5 ≤ u1 := by have h := hv.2.2 1; change (1 + 1) * 3 ≤ u1 + 1 at h; omega
    have hlb2 : 8 ≤ u2 := by have h := hv.2.2 2; change (2 + 1) * 3 ≤ u2 + 1 at h; omega
    have hc0 : p.downStepCountMod 0 = 1 := congrFun hp 0
    have hc1 : p.downStepCountMod 1 = 0 := congrFun hp 1
    have hc2 : p.downStepCountMod 2 = 2 := congrFun hp 2
    rw [downStepCountMod_eq_card_upBeforeDown] at hc0 hc1 hc2
    have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    have hcard_fin3 : ∀ (j : Fin 3) (r : ℕ), (j.val + 1) % 3 = r →
        #{m : Fin 3 | (p.upBeforeDown m : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD ((3 : ℕ) : ℤ)]} =
          (if u0 % 3 = r then 1 else 0) +
          (if u1 % 3 = r then 1 else 0) +
          (if u2 % 3 = r then 1 else 0) := by
      intro j r hr
      have hiff : ∀ m : Fin 3,
          ((p.upBeforeDown m : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD ((3 : ℕ) : ℤ)]) ↔
            p.upBeforeDown m % 3 = r := by
        intro m
        rw [Int.ModEq, ← hr]
        omega
      simp_rw [hiff, Finset.card_filter, huniv3]
      simp [u0, u1, u2, add_assoc]
    rw [hcard_fin3 0 1 rfl] at hc0
    rw [hcard_fin3 1 2 rfl] at hc1
    rw [hcard_fin3 2 0 rfl] at hc2
    have hu0_ne2 : u0 % 3 ≠ 2 := by intros h; simp [h] at hc1
    have hu1_ne2 : u1 % 3 ≠ 2 := by intros h; simp [h] at hc1
    have hu2_ne2 : u2 % 3 ≠ 2 := by intros h; simp [h] at hc1
    have hu2 : u2 = 9 := by omega
    have hu1_cases : u1 = 6 ∨ u1 = 7 ∨ u1 = 9 := by omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hu1_cases with hu1 | hu1 | hu1
    · rw [hu1, hu2] at hc0 hmmono
      have hu0_mod : u0 % 3 = 1 := by by_contra h; simp [h] at hc0
      have hu0 : u0 = 4 := by omega
      exact Or.inr (Or.inl ⟨hu0, hu1, hu2⟩)
    · rw [hu1, hu2] at hc2 hmmono
      have hu0_mod : u0 % 3 = 0 := by by_contra h; simp [h] at hc2
      have hu0 : u0 = 3 ∨ u0 = 6 := by omega
      rcases hu0 with hu0 | hu0
      · exact Or.inl ⟨hu0, hu1, hu2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu0, hu1, hu2⟩)))
    · rw [hu1, hu2] at hc0 hmmono
      have hu0_mod : u0 % 3 = 1 := by by_contra h; simp [h] at hc0
      have hu0 : u0 = 4 ∨ u0 = 7 := by omega
      rcases hu0 with hu0 | hu0
      · exact Or.inr (Or.inr (Or.inl ⟨hu0, hu1, hu2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu0, hu1, hu2⟩)))
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact upBeforeDown_injective 3 1 3
      (funext fun | ⟨0, _⟩ => h.1 | ⟨1, _⟩ => h.2.1 | ⟨2, _⟩ => h.2.2)
  · intro b hb
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
    clear hS_card S
    have hcheck : ∀ (a c d : ℕ) (hv : IsValidUpSeq 3 1 3 ![a, c, d]),
        (∀ j : Fin 3,
          #{m : Fin 3 | (![a, c, d] m : ℤ) ≡ (j.val + 1 : ℤ) [ZMOD ((3 : ℕ) : ℤ)]} =
            ![1, 0, 2] j) →
        ∃ p, ∃ (_ : p ∈ pathsWithModCounts 3 1 3 ![1, 0, 2]),
          (p.upBeforeDown 0, p.upBeforeDown 1, p.upBeforeDown 2) = (a, c, d) := by
      intro a c d hv hmod
      refine ⟨(equivUpSeq 3 1 3).symm ⟨![a, c, d], hv⟩, ?_, ?_⟩
      · rw [mem_pathsWithModCounts]
        ext j
        rw [downStepCountMod_equivUpSeq_symm]
        exact hmod j
      · rw [upBeforeDown_equivUpSeq_symm]
        rfl
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact hcheck 3 7 9 (by decide) (by decide)
    · exact hcheck 4 6 9 (by decide) (by decide)
    · exact hcheck 4 9 9 (by decide) (by decide)
    · exact hcheck 7 9 9 (by decide) (by decide)
    · exact hcheck 6 7 9 (by decide) (by decide)

end GenDyckPath

end Papers.arxiv_2204_14023
