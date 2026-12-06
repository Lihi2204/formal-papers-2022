module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Papers.arxiv_2208_00035.PartitionIntervals

import Mathlib.Algebra.BigOperators.Fin

/-!
# Greedy Digit Coding and Infinite-Word Limit Map

Building on `Papers.«arxiv-2208.00035».PartitionIntervals`, this module formalizes the canonical
greedy digit coding $\omega(x) : \mathbb{N} \to \mathrm{Fin}\, m$ (`UnitPartition.digitCode`)
choosing the tail of all zeros whenever $x < 1$ is an ambiguous partition endpoint, together with
Borel measurability, cylinder characterizations, and the infinite-word limit map
`UnitPartition.limitPt` (`arXiv:2208.00035`).

## Main declarations

* `Papers.«arxiv-2208.00035».UnitPartition.digitStep`,
  `Papers.«arxiv-2208.00035».UnitPartition.digitRem`,
  `Papers.«arxiv-2208.00035».UnitPartition.digitCode`,
  `Papers.«arxiv-2208.00035».UnitPartition.limitPt`: greedy digit coding $\omega(x)$ and
  infinite-word limit map $\lim_{n \to \infty} b_{\omega|_n}$.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{prop:cont}` and `\label{def of F}` (greedy coding $\omega(x)$ ending in zeros on
    ambiguous partition points and limit point $x = \lim_{n \to \infty} b_{\omega|_n}$):
    `UnitPartition.digitStep`, `UnitPartition.digitRem`, `UnitPartition.digitCode`,
    `UnitPartition.limitPt`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2208_00035

namespace UnitPartition

/-! ### Canonical greedy digit coding $\omega(x)$ and limit map -/

section DigitCoding

variable {m : ℕ}

/-- One step of greedy digit coding: for $x < 1$, returns the unique $i \in \mathrm{Fin}\, m$ with
$\max(x, 0) \in [b_i, b_{i+1})$ together with the rescaled remainder
$(\max(x, 0) - b_i) / l_i \in [0, 1)$; for $1 \le x$, returns $(m - 1, 1)$. -/
noncomputable def digitStep (P : UnitPartition m) (x : ℝ) : Fin m × ℝ :=
  if hx : x < 1 then
    let i := (P.existsUnique_mem_Ico_pts ⟨le_max_right x 0, max_lt hx zero_lt_one⟩).choose
    (i, (max x 0 - P.pts i.castSucc) / P.len i)
  else
    (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩, 1)

/-- Iterated remainder after $k$ greedy digit steps starting from $x \in \mathbb{R}$. -/
noncomputable def digitRem (P : UnitPartition m) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => (P.digitStep (digitRem P x k)).2

/-- Canonical greedy infinite-word coding $\omega(x) : \mathbb{N} \to \mathrm{Fin}\, m$, ending in
all zeros whenever $x < 1$ admits two representations. -/
noncomputable def digitCode (P : UnitPartition m) (x : ℝ) (k : ℕ) : Fin m :=
  (P.digitStep (P.digitRem x k)).1

variable (P : UnitPartition m)

theorem digitStep_def (x : ℝ) :
    P.digitStep x =
      if hx : x < 1 then
        let i := (P.existsUnique_mem_Ico_pts ⟨le_max_right x 0, max_lt hx zero_lt_one⟩).choose
        (i, (max x 0 - P.pts i.castSucc) / P.len i)
      else
        (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩, 1) := rfl

/-- For $x < 1$, $\max(x, 0)$ lies in the half-open subinterval selected by `digitStep x`. -/
theorem max_mem_Ico_pts_digitStep {x : ℝ} (hx : x < 1) :
    max x 0 ∈ Ico (P.pts (P.digitStep x).1.castSucc) (P.pts (P.digitStep x).1.succ) := by
  simp only [digitStep, hx, ↓reduceDIte]
  exact (P.existsUnique_mem_Ico_pts ⟨le_max_right x 0, max_lt hx zero_lt_one⟩).choose_spec.1

/-- Explicit formula for the remainder `(P.digitStep x).2` when $x < 1$. -/
theorem snd_digitStep_of_lt_one {x : ℝ} (hx : x < 1) :
    (P.digitStep x).2 = (max x 0 - P.pts (P.digitStep x).1.castSucc) / P.len (P.digitStep x).1 := by
  simp [digitStep, hx]

/-- Uniqueness characterization of `(P.digitStep x).1` for $x < 1$. -/
theorem fst_digitStep_eq_iff_of_lt_one {x : ℝ} (hx : x < 1) (i : Fin m) :
    (P.digitStep x).1 = i ↔ max x 0 ∈ Ico (P.pts i.castSucc) (P.pts i.succ) := by
  refine ⟨fun h ↦ h ▸ P.max_mem_Ico_pts_digitStep hx, fun hi ↦ ?_⟩
  simp only [digitStep, hx, ↓reduceDIte]
  exact ((P.existsUnique_mem_Ico_pts ⟨le_max_right x 0, max_lt hx zero_lt_one⟩).choose_spec.2
    i hi).symm

/-- When $x \in [b_i, b_{i+1})$, `digitStep` selects digit $i$ and remainder $(x - b_i) / l_i$. -/
theorem digitStep_eq_of_mem_Ico_pts {x : ℝ} {i : Fin m}
    (hx : x ∈ Ico (P.pts i.castSucc) (P.pts i.succ)) :
    P.digitStep x = (i, (x - P.pts i.castSucc) / P.len i) := by
  have hx0 : 0 ≤ x := (P.pts_nonneg i.castSucc).trans hx.1
  have hx1 : x < 1 := hx.2.trans_le (P.pts_le_one i.succ)
  have hmax : max x 0 = x := max_eq_left hx0
  have hfst : (P.digitStep x).1 = i :=
    (P.fst_digitStep_eq_iff_of_lt_one hx1 i).mpr (hmax.symm ▸ hx)
  refine Prod.ext hfst ?_
  rw [P.snd_digitStep_of_lt_one hx1, hfst, hmax]

/-- For $x < 1$, the rescaled remainder `(P.digitStep x).2` lies in $[0, 1)$. -/
theorem snd_digitStep_mem_Ico {x : ℝ} (hx : x < 1) : (P.digitStep x).2 ∈ Ico 0 1 := by
  have hm := P.max_mem_Ico_pts_digitStep hx
  have hpos := P.len_pos (P.digitStep x).1
  rw [P.snd_digitStep_of_lt_one hx]
  refine ⟨div_nonneg (sub_nonneg.mpr hm.1) hpos.le, (div_lt_one hpos).mpr ?_⟩
  linarith [hm.2, P.len_def (P.digitStep x).1]

/-- For $x \in [0, 1)$, $x$ is reconstructed affinely from `digitStep x`. -/
theorem eq_pts_add_len_mul_snd_digitStep {x : ℝ} (hx : x ∈ Ico 0 1) :
    P.pts (P.digitStep x).1.castSucc + P.len (P.digitStep x).1 * (P.digitStep x).2 = x := by
  rw [P.snd_digitStep_of_lt_one hx.2, max_eq_left hx.1,
    mul_div_cancel₀ _ (P.len_ne_zero _), add_sub_cancel]

/-- For $1 \le x$, `digitStep x` returns $(m - 1, 1)$. -/
theorem digitStep_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    P.digitStep x = (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩, 1) := by
  simp [digitStep, not_lt.mpr hx]

@[simp, grind =]
theorem digitStep_zero : P.digitStep 0 = (⟨0, P.pos⟩, 0) := by
  have hc : (⟨0, P.pos⟩ : Fin m).castSucc = 0 := by ext; rfl
  have h0 : (0 : ℝ) ∈ Ico (P.pts (⟨0, P.pos⟩ : Fin m).castSucc)
      (P.pts (⟨0, P.pos⟩ : Fin m).succ) := by
    rw [hc, P.pts_zero]
    exact ⟨le_rfl, P.pts_pos_of_ne_zero (Fin.succ_ne_zero _)⟩
  rw [P.digitStep_eq_of_mem_Ico_pts h0]
  simp [hc]

@[simp, grind =]
theorem digitStep_one : P.digitStep 1 = (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩, 1) :=
  P.digitStep_of_one_le le_rfl

private lemma measurable_comp_fin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    (g : Fin k → β) {f : α → Fin k} (hf : ∀ i : Fin k, MeasurableSet (f ⁻¹' {i})) :
    Measurable (fun x ↦ g (f x)) := by
  intro s _
  have hpre : (fun x ↦ g (f x)) ⁻¹' s = ⋃ i ∈ ({i : Fin k | g i ∈ s} : Set (Fin k)),
      f ⁻¹' {i} := by
    ext x; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun i _ ↦ hf i

private lemma measurableSet_preimage_fst_digitStep (i : Fin m) :
    MeasurableSet ((fun x : ℝ ↦ (P.digitStep x).1) ⁻¹' {i}) := by
  have hset : (fun x : ℝ ↦ (P.digitStep x).1) ⁻¹' {i} =
      (Iio 1 ∩ (fun x : ℝ ↦ max x 0) ⁻¹' Ico (P.pts i.castSucc) (P.pts i.succ)) ∪
        if (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ : Fin m) = i then Ici 1 else ∅ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_Iio]
    by_cases hx : x < 1
    · have hnot : ¬ (1 ≤ x) := not_le.mpr hx
      rw [P.fst_digitStep_eq_iff_of_lt_one hx i]
      split_ifs <;> simp [hx, hnot]
    · have hle : 1 ≤ x := not_lt.mp hx
      rw [P.digitStep_of_one_le hle]
      split_ifs with hi <;> simp [hx, hle, hi]
  rw [hset]
  refine (measurableSet_Iio.inter
    ((continuous_id.max continuous_const).measurable measurableSet_Ico)).union ?_
  split_ifs
  · exact measurableSet_Ici
  · exact MeasurableSet.empty

/-- The first coordinate `x ↦ (P.digitStep x).1` is Borel measurable. -/
theorem measurable_fst_digitStep : Measurable fun x : ℝ ↦ (P.digitStep x).1 :=
  measurable_comp_fin id P.measurableSet_preimage_fst_digitStep

/-- The remainder coordinate `x ↦ (P.digitStep x).2` is Borel measurable. -/
theorem measurable_snd_digitStep : Measurable fun x : ℝ ↦ (P.digitStep x).2 := by
  have heq : (fun x : ℝ ↦ (P.digitStep x).2) = fun x : ℝ ↦
      if x < 1 then (max x 0 - P.pts (P.digitStep x).1.castSucc) / P.len (P.digitStep x).1
      else 1 := by
    ext x
    by_cases hx : x < 1
    · simp [hx, P.snd_digitStep_of_lt_one hx]
    · simp [hx, P.digitStep_of_one_le (not_lt.mp hx)]
  rw [heq]
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  have hm_pts : Measurable fun x : ℝ ↦ P.pts (P.digitStep x).1.castSucc :=
    measurable_comp_fin (fun i : Fin m ↦ P.pts i.castSucc) P.measurableSet_preimage_fst_digitStep
  have hm_len : Measurable fun x : ℝ ↦ P.len (P.digitStep x).1 :=
    measurable_comp_fin P.len P.measurableSet_preimage_fst_digitStep
  exact ((continuous_id.max continuous_const).measurable.sub hm_pts).div hm_len

theorem digitRem_def (x : ℝ) (k : ℕ) :
    P.digitRem x k =
      match k with
      | 0 => x
      | k' + 1 => (P.digitStep (P.digitRem x k')).2 := by
  cases k <;> rfl

@[simp, grind =] theorem digitRem_zero (x : ℝ) : P.digitRem x 0 = x := rfl

@[simp, grind =]
theorem digitRem_succ (x : ℝ) (k : ℕ) :
    P.digitRem x (k + 1) = (P.digitStep (P.digitRem x k)).2 := rfl

/-- Shift identity for `digitRem`: advancing $k + 1$ steps from $x$ equals advancing $k$ steps
from `(P.digitStep x).2`. -/
theorem digitRem_succ_eq_digitRem_snd (x : ℝ) (k : ℕ) :
    P.digitRem x (k + 1) = P.digitRem (P.digitStep x).2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [digitRem_succ, ih, ← digitRem_succ]

/-- Each iterated remainder `x ↦ P.digitRem x k` is Borel measurable. -/
theorem measurable_digitRem (k : ℕ) : Measurable fun x : ℝ ↦ P.digitRem x k := by
  induction k with
  | zero => exact measurable_id
  | succ k ih => exact P.measurable_snd_digitStep.comp ih

theorem digitCode_def (x : ℝ) (k : ℕ) : P.digitCode x k = (P.digitStep (P.digitRem x k)).1 := rfl

@[simp, grind =] theorem digitCode_zero_idx (x : ℝ) : P.digitCode x 0 = (P.digitStep x).1 := rfl

/-- Shift recurrence for `digitCode`: $\omega(x)_{k+1} = \omega(r(x))_k$. -/
theorem digitCode_succ (x : ℝ) (k : ℕ) :
    P.digitCode x (k + 1) = P.digitCode (P.digitStep x).2 k := by
  rw [digitCode_def, digitRem_succ_eq_digitRem_snd, digitCode_def]

/-- Each digit coordinate `x ↦ P.digitCode x k` is Borel measurable. -/
@[fun_prop]
theorem measurable_digitCode (k : ℕ) : Measurable fun x : ℝ ↦ P.digitCode x k :=
  P.measurable_fst_digitStep.comp (P.measurable_digitRem k)

/-- Half-open cylinder characterization on $[0, 1)$: for $x \in [0, 1)$ and any finite word $w$,
$\omega(x)|_{|w|} = w$ if and only if $x \in [b_w, b_{w'})$. -/
theorem infPrefix_digitCode_eq_iff {x : ℝ} (hx : x ∈ Ico 0 1) (w : List (Fin m)) :
    infPrefix (P.digitCode x) w.length = w ↔ x ∈ Ico (P.wordLeftPt w) (P.wordRightPt w) := by
  induction w generalizing x with
  | nil => simp [hx]
  | cons j w ih =>
    simp only [List.length_cons, infPrefix_succ_cons, digitCode_zero_idx, digitCode_succ,
      List.cons.injEq]
    rw [ih (P.snd_digitStep_mem_Ico hx.2)]
    constructor
    · rintro ⟨rfl, hr_w⟩
      have hx_eq := P.eq_pts_add_len_mul_snd_digitStep hx
      have hpos := P.len_pos (P.digitStep x).1
      refine ⟨?_, ?_⟩
      · calc P.wordLeftPt ((P.digitStep x).1 :: w)
            = P.pts (P.digitStep x).1.castSucc + P.len (P.digitStep x).1 * P.wordLeftPt w := rfl
          _ ≤ P.pts (P.digitStep x).1.castSucc + P.len (P.digitStep x).1 * (P.digitStep x).2 := by
              have hle := hr_w.1; gcongr
          _ = x := hx_eq
      · calc x = P.pts (P.digitStep x).1.castSucc + P.len (P.digitStep x).1 * (P.digitStep x).2 :=
              hx_eq.symm
          _ < P.pts (P.digitStep x).1.castSucc + P.len (P.digitStep x).1 * P.wordRightPt w := by
              gcongr; exact hr_w.2
          _ = P.wordRightPt ((P.digitStep x).1 :: w) := (P.wordRightPt_cons _ w).symm
    · intro hxw
      have hxj : x ∈ Ico (P.pts j.castSucc) (P.pts j.succ) := by
        simpa [wordLeftPt_singleton] using
          P.wordIco_subset_of_isPrefix (show [j] <+: j :: w from ⟨w, rfl⟩) hxw
      have hstep := P.digitStep_eq_of_mem_Ico_pts hxj
      refine ⟨congrArg Prod.fst hstep, ?_⟩
      rw [congrArg Prod.snd hstep]
      have hpos := P.len_pos j
      rw [wordLeftPt_cons, wordRightPt_cons] at hxw
      exact ⟨(le_div_iff₀ hpos).mpr (by linarith [hxw.1]),
        (div_lt_iff₀ hpos).mpr (by linarith [hxw.2])⟩

/-- Cylinder characterization on $[0, 1)$ for a word $w$ of prescribed length $n$. -/
theorem infPrefix_digitCode_eq_iff_of_length {x : ℝ} (hx : x ∈ Ico 0 1) {w : List (Fin m)}
    {n : ℕ} (hw : w.length = n) :
    infPrefix (P.digitCode x) n = w ↔ x ∈ Ico (P.wordLeftPt w) (P.wordRightPt w) := by
  subst hw
  exact P.infPrefix_digitCode_eq_iff hx w

/-- The level-$n$ cylinder $\{x \in [0, 1) \mid \omega(x)|_n = w\}$ for $w \in \mathcal{I}_n$
is the half-open basic interval $[b_w, b_{w'})$. -/
theorem setOf_mem_Ico_and_infPrefix_digitCode_eq {n : ℕ} {w : List (Fin m)}
    (hw : w ∈ wordsOfLength m n) :
    {x : ℝ | x ∈ Ico 0 1 ∧ infPrefix (P.digitCode x) n = w} =
      Ico (P.wordLeftPt w) (P.wordRightPt w) := by
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hx, heq⟩ ↦ (P.infPrefix_digitCode_eq_iff_of_length hx
    (mem_wordsOfLength.mp hw)).mp heq, fun hxw ↦ ?_⟩
  have hx : x ∈ Ico 0 1 := ⟨(P.wordLeftPt_nonneg w).trans hxw.1,
    hxw.2.trans_le (P.wordRightPt_le_one w)⟩
  exact ⟨hx, (P.infPrefix_digitCode_eq_iff_of_length hx (mem_wordsOfLength.mp hw)).mpr hxw⟩

/-- The $k$-th digit event $\{x \in [0, 1) \mid \omega(x)_k = i\}$ decomposes into the union of
child intervals $[b_{wi}, b_{(wi)'})$ over $w \in \mathcal{I}_k$. -/
theorem setOf_mem_Ico_and_digitCode_eq (k : ℕ) (i : Fin m) :
    {x : ℝ | x ∈ Ico 0 1 ∧ P.digitCode x k = i} =
      ⋃ w ∈ wordsOfLength m k, Ico (P.wordLeftPt (w ++ [i])) (P.wordRightPt (w ++ [i])) := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hx, hxk⟩
    refine ⟨infPrefix (P.digitCode x) k, infPrefix_mem_wordsOfLength _ k, ?_⟩
    have hsucc : infPrefix (P.digitCode x) (k + 1) = infPrefix (P.digitCode x) k ++ [i] := by
      rw [infPrefix_succ, hxk]
    exact (P.infPrefix_digitCode_eq_iff_of_length hx (by simp)).mp hsucc
  · rintro ⟨w, hw, hxw⟩
    have hx : x ∈ Ico 0 1 := ⟨(P.wordLeftPt_nonneg _).trans hxw.1,
      hxw.2.trans_le (P.wordRightPt_le_one _)⟩
    have hlen : (w ++ [i]).length = k + 1 := by simp [mem_wordsOfLength.mp hw]
    have hpref := (P.infPrefix_digitCode_eq_iff_of_length hx hlen).mpr hxw
    rw [infPrefix_succ] at hpref
    exact ⟨hx, List.singleton_inj.mp (List.append_inj_right' hpref rfl)⟩

/-- At $x = 0$, the greedy coding is the constant zero sequence. -/
@[simp, grind =]
theorem digitCode_zero : P.digitCode 0 = fun _ ↦ ⟨0, P.pos⟩ := by
  ext k
  have hrem : ∀ n, P.digitRem 0 n = 0 := fun n ↦ by induction n with
    | zero => rfl
    | succ n ih => simp [ih]
  simp [digitCode, hrem]

/-- `NeZero`-typed version of `digitCode_zero`: $\omega(0)_k = 0$ for all $k$. -/
theorem digitCode_zero_of_neZero [NeZero m] : P.digitCode 0 = fun _ ↦ 0 := by
  rw [P.digitCode_zero]; rfl

/-- At $x = 1$, the greedy coding is the constant $(m - 1)$ sequence. -/
@[simp, grind =]
theorem digitCode_one :
    P.digitCode 1 = fun _ ↦ ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ := by
  ext k
  have hrem : ∀ n, P.digitRem 1 n = 1 := fun n ↦ by induction n with
    | zero => rfl
    | succ n ih => simp [ih]
  simp [digitCode, hrem]

/-- At any left basic-interval endpoint $b_w$, the first $|w|$ digits of $\omega(b_w)$ recover
$w$. -/
@[simp, grind =]
theorem infPrefix_digitCode_wordLeftPt (w : List (Fin m)) :
    infPrefix (P.digitCode (P.wordLeftPt w)) w.length = w :=
  (P.infPrefix_digitCode_eq_iff (P.wordLeftPt_mem_Ico w) w).mpr
    ⟨le_rfl, P.wordLeftPt_lt_wordRightPt w⟩

/-- Partition-point tail-of-zeros property: for every finite word $w$ and every $k \ge |w|$,
$\omega(b_w)_k = 0$. -/
theorem digitCode_wordLeftPt_eq_zero_mk (w : List (Fin m)) {k : ℕ} (hk : w.length ≤ k) :
    P.digitCode (P.wordLeftPt w) k = ⟨0, P.pos⟩ := by
  let u : List (Fin m) := w ++ List.replicate (k - w.length + 1) ⟨0, P.pos⟩
  have hlu : P.wordLeftPt u = P.wordLeftPt w :=
    P.wordLeftPt_append_replicate_zero_mk w (k - w.length + 1)
  have hmem : P.wordLeftPt w ∈ Ico (P.wordLeftPt u) (P.wordRightPt u) := by
    rw [← hlu]
    exact ⟨le_rfl, P.wordLeftPt_lt_wordRightPt u⟩
  have hpref := (P.infPrefix_digitCode_eq_iff (P.wordLeftPt_mem_Ico w) u).mpr hmem
  have hku : k < u.length := by
    simp only [u, List.length_append, List.length_replicate]; omega
  have hget := congrArg (fun l : List (Fin m) ↦ l[k]?) hpref
  rw [List.getElem?_eq_getElem (by simpa using hku), List.getElem?_eq_getElem hku,
    Option.some.injEq, getElem_infPrefix] at hget
  rw [hget]
  simp only [u]
  rw [List.getElem_append_right hk, List.getElem_replicate]

/-- `NeZero`-typed version of the partition-point tail-of-zeros property: for every $w$ and
$k \ge |w|$, $\omega(b_w)_k = 0$. -/
theorem digitCode_wordLeftPt_of_le [NeZero m] (w : List (Fin m)) {k : ℕ} (hk : w.length ≤ k) :
    P.digitCode (P.wordLeftPt w) k = 0 :=
  P.digitCode_wordLeftPt_eq_zero_mk w hk

/-- Closed-interval containment: for every $x \in [0, 1]$ and $n \in \mathbb{N}$,
$x \in [b_{\omega(x)|_n}, b_{(\omega(x)|_n)'}]$. -/
theorem mem_wordIcc_infPrefix {x : ℝ} (hx : x ∈ Icc 0 1) (n : ℕ) :
    x ∈ Icc (P.wordLeftPt (infPrefix (P.digitCode x) n))
      (P.wordRightPt (infPrefix (P.digitCode x) n)) := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hiff := P.infPrefix_digitCode_eq_iff ⟨hx.1, hlt⟩ (infPrefix (P.digitCode x) n)
    rw [length_infPrefix] at hiff
    exact Ico_subset_Icc_self (hiff.mp rfl)
  · have hrep : infPrefix (P.digitCode 1) n =
        List.replicate n ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [hrep]
    have hright : P.wordRightPt (List.replicate n ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩) = 1 := by
      simpa using P.wordRightPt_append_replicate_last_mk [] n
        (h := Nat.sub_lt P.pos Nat.one_pos)
    exact ⟨(P.wordLeftPt_lt_one _).le, hright.ge⟩

/-- Monotonicity of $n \mapsto b_{\omega|_n}$ for any infinite word $\omega$. -/
theorem monotone_wordLeftPt_infPrefix (ω : ℕ → Fin m) :
    Monotone fun n ↦ P.wordLeftPt (infPrefix ω n) :=
  fun _ _ h ↦ P.wordLeftPt_mono_of_isPrefix (infPrefix_isPrefix_of_le ω h)

/-- Antitonicity of $n \mapsto b_{(\omega|_n)'}$ for any infinite word $\omega$. -/
theorem antitone_wordRightPt_infPrefix (ω : ℕ → Fin m) :
    Antitone fun n ↦ P.wordRightPt (infPrefix ω n) :=
  fun _ _ h ↦ P.wordRightPt_anti_of_isPrefix (infPrefix_isPrefix_of_le ω h)

/-- Limit point $\lim_{n \to \infty} b_{\omega|_n} \in [0, 1]$ of an infinite word
$\omega : \mathbb{N} \to \mathrm{Fin}\, m$. -/
noncomputable def limitPt (ω : ℕ → Fin m) : ℝ := ⨆ n : ℕ, P.wordLeftPt (infPrefix ω n)

theorem limitPt_def (ω : ℕ → Fin m) :
    P.limitPt ω = ⨆ n : ℕ, P.wordLeftPt (infPrefix ω n) := rfl

private lemma bddAbove_range_wordLeftPt_infPrefix (ω : ℕ → Fin m) :
    BddAbove (range fun n : ℕ ↦ P.wordLeftPt (infPrefix ω n)) :=
  ⟨1, forall_mem_range.mpr fun n ↦ (P.wordLeftPt_lt_one (infPrefix ω n)).le⟩

/-- For every infinite word $\omega$, $b_{\omega|_n} \to \mathrm{limitPt}(\omega)$ as
$n \to \infty$. -/
theorem tendsto_wordLeftPt_infPrefix_limitPt (ω : ℕ → Fin m) :
    Tendsto (fun n ↦ P.wordLeftPt (infPrefix ω n)) atTop (𝓝 (P.limitPt ω)) :=
  tendsto_atTop_ciSup (P.monotone_wordLeftPt_infPrefix ω) (P.bddAbove_range_wordLeftPt_infPrefix ω)

/-- For every infinite word $\omega$, the basic interval lengths $l_{\omega|_n}$ tend to $0$. -/
theorem tendsto_wordLen_infPrefix (ω : ℕ → Fin m) :
    Tendsto (fun n ↦ P.wordLen (infPrefix ω n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one P.maxLen_nonneg P.maxLen_lt_one)
    (fun n ↦ P.wordLen_nonneg _) (fun n ↦ ?_)
  simpa using P.wordLen_le_pow_maxLen (infPrefix ω n)

/-- For every infinite word $\omega$, $b_{(\omega|_n)'} \to \mathrm{limitPt}(\omega)$ as
$n \to \infty$. -/
theorem tendsto_wordRightPt_infPrefix_limitPt (ω : ℕ → Fin m) :
    Tendsto (fun n ↦ P.wordRightPt (infPrefix ω n)) atTop (𝓝 (P.limitPt ω)) := by
  simpa [wordRightPt_def] using
    (P.tendsto_wordLeftPt_infPrefix_limitPt ω).add (P.tendsto_wordLen_infPrefix ω)

/-- For every infinite word $\omega$ and level $n$,
$\mathrm{limitPt}(\omega) \in [b_{\omega|_n}, b_{(\omega|_n)'}]$. -/
theorem limitPt_mem_wordIcc_infPrefix (ω : ℕ → Fin m) (n : ℕ) :
    P.limitPt ω ∈ Icc (P.wordLeftPt (infPrefix ω n)) (P.wordRightPt (infPrefix ω n)) := by
  refine ⟨le_ciSup (P.bddAbove_range_wordLeftPt_infPrefix ω) n, ciSup_le fun k ↦ ?_⟩
  rcases le_total k n with hkn | hnk
  · exact (P.monotone_wordLeftPt_infPrefix ω hkn).trans (P.wordLeftPt_le_wordRightPt _)
  · exact (P.wordLeftPt_le_wordRightPt _).trans (P.antitone_wordRightPt_infPrefix ω hnk)

/-- Every infinite word $\omega$ has limit point in $[0, 1]$. -/
theorem limitPt_mem_Icc (ω : ℕ → Fin m) : P.limitPt ω ∈ Icc 0 1 := by
  simpa using P.limitPt_mem_wordIcc_infPrefix ω 0

/-- Section identity on $[0, 1]$: for every $x \in [0, 1]$, the limit point of its greedy coding
$\omega(x)$ equals $x$. -/
theorem limitPt_digitCode {x : ℝ} (hx : x ∈ Icc 0 1) :
    P.limitPt (P.digitCode x) = x := by
  have hle : |P.limitPt (P.digitCode x) - x| ≤ 0 := by
    refine ge_of_tendsto' (P.tendsto_wordLen_infPrefix (P.digitCode x)) fun n ↦ ?_
    have h1 := P.limitPt_mem_wordIcc_infPrefix (P.digitCode x) n
    have h2 := P.mem_wordIcc_infPrefix hx n
    rw [abs_le]
    constructor <;> linarith [P.wordRightPt_sub_wordLeftPt (infPrefix (P.digitCode x) n),
      h1.1, h1.2, h2.1, h2.2]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- For every $x \in [0, 1]$, the left endpoints $b_{\omega(x)|_n}$ converge to $x$ as
$n \to \infty$. -/
theorem tendsto_wordLeftPt_infPrefix {x : ℝ} (hx : x ∈ Icc 0 1) :
    Tendsto (fun n ↦ P.wordLeftPt (infPrefix (P.digitCode x) n)) atTop (𝓝 x) := by
  simpa only [P.limitPt_digitCode hx] using
    P.tendsto_wordLeftPt_infPrefix_limitPt (P.digitCode x)

/-- For every $x \in [0, 1]$, the right endpoints $b_{(\omega(x)|_n)'}$ converge to $x$ as
$n \to \infty$. -/
theorem tendsto_wordRightPt_infPrefix {x : ℝ} (hx : x ∈ Icc 0 1) :
    Tendsto (fun n ↦ P.wordRightPt (infPrefix (P.digitCode x) n)) atTop (𝓝 x) := by
  simpa only [P.limitPt_digitCode hx] using
    P.tendsto_wordRightPt_infPrefix_limitPt (P.digitCode x)

end DigitCoding

end UnitPartition

end Papers.arxiv_2208_00035
