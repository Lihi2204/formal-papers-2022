module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import PaperLib.Combinatorics.LatticePath.ExcursionArea

/-!
# Dyck Paths of Semilength `n` and Alternating Block Decomposition

Foundational definitions for Dyck paths of semilength `n`, the `r`-`s` array counts
`rStep` and `sStep`, and the alternating `U`/`D`-run block decomposition used to relate
`rStep` and `sStep` to ascent and descent sequences.

## Main declarations

- `DyckPathN`, `DyckPathN.ext`, `card_dyckPathN`, `dyckPathEquivDyckPathN`: Dyck paths of
  semilength `n` via `DyckWord`, cardinality `catalan n`, and equivalence with
  `Combinatorics.DyckPath (2 * n) 0 0`.
- `countBeforeFirst`, `countBetweenSteps`, `rStep`, `sStep`: step-counting functions defining
  the `r`-`s` array of a Dyck word.
- `ofBlocks`, `prefixSums`, `dyckBlocks`, `dyckBlocks_dyckWord_spec`, `blocksFromSeqs`,
  `blocksFromSeqs_spec`: alternating `(U, D)` block encoding and decoding of Dyck words.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:111, 175–185`: Dyck paths $\mathcal{D}_n$, Catalan cardinality, and $r$-$s$ array
  step counts `rStep` ($r_i$) and `sStep` ($s_i$).

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

private lemma getElem_last_of_getLast? {L : List ℕ} {x : ℕ} (h : L.getLast? = some x)
    (hne : L ≠ []) :
    L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one) = x := by
  rw [← List.getLast_eq_getElem hne]
  exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h)

/-! ### Dyck paths of semilength `n` and the `r`-`s` array -/

/-- Dyck words (paths) of semilength `n`. -/
abbrev DyckPathN (n : ℕ) : Type := { D : DyckWord // D.semilength = n }

/-- Extensionality for `DyckPathN n` in terms of underlying step lists. -/
@[ext] theorem DyckPathN.ext {n : ℕ} {D₁ D₂ : DyckPathN n} (h : D₁.1.toList = D₂.1.toList) :
    D₁ = D₂ := Subtype.ext (DyckWord.ext h)

/-- Number of Dyck paths of semilength `n` is the `n`-th Catalan number. -/
theorem card_dyckPathN (n : ℕ) : Fintype.card (DyckPathN n) = catalan n :=
  DyckWord.card_dyckWord_semilength_eq_catalan n

/-- Equivalence between `Combinatorics.DyckPath (2 * n) 0 0` and `DyckPathN n`. -/
def dyckPathEquivDyckPathN (n : ℕ) : Combinatorics.DyckPath (2 * n) 0 0 ≃ DyckPathN n :=
  Combinatorics.dyckPathEquivDyckWord n

@[simp] theorem dyckPathEquivDyckPathN_apply (n : ℕ)
    (ω : Combinatorics.DyckPath (2 * n) 0 0) :
    dyckPathEquivDyckPathN n ω = Combinatorics.dyckPathToDyckWord ω :=
  Combinatorics.dyckPathEquivDyckWord_apply n ω

@[simp] theorem dyckPathEquivDyckPathN_symm_apply (n : ℕ) (D : DyckPathN n) :
    (dyckPathEquivDyckPathN n).symm D = Combinatorics.dyckWordToDyckPath D :=
  Combinatorics.dyckPathEquivDyckWord_symm_apply n D

/-- Number of `other` steps before the first `target` in `l` (`0` if `target ∉ l`). -/
def countBeforeFirst (target other : DyckStep) : List DyckStep → ℕ
  | [] => 0
  | s :: rest =>
    if s = target then 0
    else if target ∈ rest then (if s = other then 1 else 0) + countBeforeFirst target other rest
    else 0

@[simp] theorem countBeforeFirst_nil (target other : DyckStep) :
    countBeforeFirst target other [] = 0 := by unfold countBeforeFirst; rfl

theorem countBeforeFirst_cons (target other s : DyckStep) (rest : List DyckStep) :
    countBeforeFirst target other (s :: rest) =
      if s = target then 0
      else if target ∈ rest then (if s = other then 1 else 0) + countBeforeFirst target other rest
      else 0 := by conv_lhs => unfold countBeforeFirst

/-- `countBeforeFirst` vanishes when `target` does not appear in the list. -/
theorem countBeforeFirst_of_not_mem (t o : DyckStep) :
    ∀ {l : List DyckStep}, t ∉ l → countBeforeFirst t o l = 0
  | [], _ => rfl
  | _ :: rest, h => by
    rw [countBeforeFirst_cons]; simp only [List.mem_cons, not_or] at h; simp [h.2]

/-- `countBeforeFirst` vanishes after a nonempty prefix of `target`. -/
theorem countBeforeFirst_replicate_same (t o : DyckStep) (k : ℕ) (rest : List DyckStep)
    (hk : 1 ≤ k) : countBeforeFirst t o (List.replicate k t ++ rest) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [List.replicate_succ, List.cons_append, countBeforeFirst_cons]; simp

/-- `countBeforeFirst` adds `k` across a prefix of `k` copies of `other ≠ target`. -/
theorem countBeforeFirst_replicate_other (t o : DyckStep) (hne : o ≠ t) (k : ℕ)
    (rest : List DyckStep) (ht : t ∈ rest) :
    countBeforeFirst t o (List.replicate k o ++ rest) = k + countBeforeFirst t o rest := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, countBeforeFirst_cons]
    simp [hne, List.mem_append_right _ ht, ih]; omega

/-- Number of `other` steps strictly between the `i`-th and `(i + 1)`-th `target` in `l`
(1-indexed for `1 ≤ i`; `0` if `i = 0` or `l.count target ≤ i`). -/
def countBetweenSteps (target other : DyckStep) : List DyckStep → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | s :: rest, i + 1 =>
    if s = target then
      if i = 0 then countBeforeFirst target other rest
      else countBetweenSteps target other rest i
    else countBetweenSteps target other rest (i + 1)

@[simp] theorem countBetweenSteps_nil (target other : DyckStep) (i : ℕ) :
    countBetweenSteps target other [] i = 0 := by unfold countBetweenSteps; rfl

@[simp] theorem countBetweenSteps_zero (target other : DyckStep) (l : List DyckStep) :
    countBetweenSteps target other l 0 = 0 := by cases l <;> unfold countBetweenSteps <;> rfl

theorem countBetweenSteps_cons_succ (target other s : DyckStep) (rest : List DyckStep) (i : ℕ) :
    countBetweenSteps target other (s :: rest) (i + 1) =
      if s = target then
        if i = 0 then countBeforeFirst target other rest
        else countBetweenSteps target other rest i
      else countBetweenSteps target other rest (i + 1) := by
  conv_lhs => unfold countBetweenSteps

/-- Dropping a prefix of steps distinct from `target` preserves `countBetweenSteps`. -/
theorem countBetweenSteps_replicate_other (t o s : DyckStep) (hne : s ≠ t) (k : ℕ)
    (rest : List DyckStep) (i : ℕ) :
    countBetweenSteps t o (List.replicate k s ++ rest) i = countBetweenSteps t o rest i := by
  cases i with
  | zero => simp
  | succ i =>
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, countBetweenSteps_cons_succ]; simp [hne, ih]

/-- Reduction of `countBetweenSteps` across a prefix of `du` copies of `target`. -/
theorem countBetweenSteps_replicate_same (t o : DyckStep) (du : ℕ)
    (rest : List DyckStep) (k : ℕ) (hk : 1 ≤ k) :
    countBetweenSteps t o (List.replicate du t ++ rest) k =
      if k < du then 0
      else if k = du then (if 1 ≤ du then countBeforeFirst t o rest else 0)
      else countBetweenSteps t o rest (k - du) := by
  induction du generalizing k with
  | zero => simp [show k ≠ 0 by omega]
  | succ du ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [List.replicate_succ, List.cons_append, countBetweenSteps_cons_succ]
    simp only [↓reduceIte]
    cases m with
    | zero => cases du <;> simp [countBeforeFirst_replicate_same]
    | succ m =>
      rw [ih (m + 1) (Nat.succ_pos m)]
      rcases lt_trichotomy (m + 1) du with hlt | rfl | hgt
      · simp [hlt, show m + 1 + 1 < du + 1 by omega]
      · simp [show 1 ≤ m + 1 by omega]
      · have h1 : ¬ m + 1 + 1 < du + 1 := by omega
        have h3 : ¬ m + 1 < du := by omega
        have h4 : m + 1 ≠ du := by omega
        simp [h1, h3, h4, Nat.succ_sub_succ]

/-- The `i`-th `r`-entry of `D` (`1 ≤ i < D.semilength`). -/
def rStep (D : DyckWord) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i < D.semilength then countBetweenSteps .U .D D.toList i else 0

theorem rStep_def (D : DyckWord) (i : ℕ) :
    rStep D i = if 1 ≤ i ∧ i < D.semilength then countBetweenSteps .U .D D.toList i else 0 := by
  unfold rStep; rfl

/-- The `i`-th `s`-entry of `D` (`1 ≤ i < D.semilength`). -/
def sStep (D : DyckWord) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i < D.semilength then countBetweenSteps .D .U D.toList i else 0

theorem sStep_def (D : DyckWord) (i : ℕ) :
    sStep D i = if 1 ≤ i ∧ i < D.semilength then countBetweenSteps .D .U D.toList i else 0 := by
  unfold sStep; rfl

/-! ### Alternating `(U, D)` block decomposition -/

/-- Expand a list of `(u-run, d-run)` block lengths into a list of `DyckStep`s. -/
def ofBlocks : List (ℕ × ℕ) → List DyckStep
  | [] => []
  | (du, dd) :: bs => List.replicate du .U ++ List.replicate dd .D ++ ofBlocks bs

@[simp] theorem ofBlocks_nil : ofBlocks [] = [] := by unfold ofBlocks; rfl

theorem ofBlocks_cons (du dd : ℕ) (bs : List (ℕ × ℕ)) :
    ofBlocks ((du, dd) :: bs) = List.replicate du .U ++ List.replicate dd .D ++ ofBlocks bs := by
  conv_lhs => unfold ofBlocks

/-- Running prefix sums starting from `acc`. -/
def prefixSums (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => (acc + d) :: prefixSums (acc + d) ds

@[simp] theorem prefixSums_nil (acc : ℕ) : prefixSums acc [] = [] := by unfold prefixSums; rfl

@[simp] theorem prefixSums_cons (acc d : ℕ) (ds : List ℕ) :
    prefixSums acc (d :: ds) = (acc + d) :: prefixSums (acc + d) ds := by
  conv_lhs => unfold prefixSums

theorem length_prefixSums (acc : ℕ) (ds : List ℕ) :
    (prefixSums acc ds).length = ds.length := by
  induction ds generalizing acc with | nil => rfl | cons _ _ ih => simp [ih]

theorem prefixSums_eq_map (acc : ℕ) (ds : List ℕ) :
    prefixSums acc ds = (prefixSums 0 ds).map (acc + ·) := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [prefixSums_cons, List.map_cons, zero_add]
    rw [ih (acc + d), ih d, List.map_map]
    exact congrArg _ (List.map_congr_left fun x _ ↦ by dsimp; omega)

theorem pairwise_lt_prefixSums {acc : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) :
    (prefixSums acc ds).Pairwise (· < ·) ∧ ∀ x ∈ prefixSums acc ds, acc < x := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    have hd := hds d (by simp)
    have hr := ih (acc := acc + d) (fun q hq ↦ hds q (by simp [hq]))
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ by have := hr.2 y hy; omega, hr.1⟩, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx <;> [omega; exact Nat.lt_trans (by omega) (hr.2 x hx)]

theorem prefixSums_getLast?_eq (acc : ℕ) (ds : List ℕ) (hne : ds ≠ []) :
    (prefixSums acc ds).getLast? = some (acc + ds.sum) := by
  induction ds generalizing acc with
  | nil => exact absurd rfl hne
  | cons d ds ih => cases ds with
    | nil => simp
    | cons q qs =>
      have ih' := ih (acc + d) (List.cons_ne_nil q qs)
      simp only [prefixSums_cons, List.getLast?_cons_cons] at ih' ⊢
      rw [ih']; simp [add_assoc]

theorem mem_prefixSums_pos_le {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) {k : ℕ}
    (hk : k ∈ prefixSums 0 ds) : 1 ≤ k ∧ k ≤ ds.sum := by
  refine ⟨by have := (pairwise_lt_prefixSums hds).2 k hk; omega, ?_⟩
  by_cases hne : ds = []
  · simp [hne] at hk
  · have hlast := prefixSums_getLast?_eq 0 ds hne; rw [zero_add] at hlast
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have hne' : prefixSums 0 ds ≠ [] := fun heq ↦ by rw [heq] at hlast; simp at hlast
    have hgl := getElem_last_of_getLast? hlast hne'
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with rfl | hilt
    · exact hgl.le
    · exact (List.pairwise_iff_getElem.mp (pairwise_lt_prefixSums hds).1 _ _ hi
        (Nat.sub_lt (List.length_pos_of_ne_nil hne') Nat.zero_lt_one) hilt).le.trans hgl.le

theorem ofBlocks_count (bs : List (ℕ × ℕ)) :
    (ofBlocks bs).count .U = (bs.map Prod.fst).sum ∧
      (ofBlocks bs).count .D = (bs.map Prod.snd).sum := by
  induction bs with
  | nil => simp
  | cons p bs ih =>
    rcases p with ⟨du, dd⟩
    simp [ofBlocks_cons, List.count_append, List.count_replicate, ih.1, ih.2]

private def splitRun (t : DyckStep) : List DyckStep → ℕ × List DyckStep
  | [] => (0, [])
  | s :: rest => if s = t then let r := splitRun t rest; (r.1 + 1, r.2) else (0, s :: rest)

private lemma splitRun_spec (t : DyckStep) : ∀ l : List DyckStep,
    l = List.replicate (splitRun t l).1 t ++ (splitRun t l).2 ∧
      ((splitRun t l).2 = [] ∨ ∃ s' r', (splitRun t l).2 = s' :: r' ∧ s' ≠ t) ∧
      (splitRun t l).1 + (splitRun t l).2.length = l.length
  | [] => ⟨rfl, Or.inl rfl, rfl⟩
  | s :: rest => by
    by_cases hs : s = t
    · obtain ⟨h1, h2, h3⟩ := splitRun_spec t rest
      simp only [splitRun, hs, ↓reduceIte]
      refine ⟨?_, h2, by simp [List.length_cons]; omega⟩
      rw [List.replicate_succ, List.cons_append, ← h1]
    · simp [splitRun, hs]

private lemma splitRun_replicate_same (t : DyckStep) (k : ℕ) {l : List DyckStep}
    (hl : l = [] ∨ ∃ s r, l = s :: r ∧ s ≠ t) :
    splitRun t (List.replicate k t ++ l) = (k, l) := by
  induction k with
  | zero => rcases hl with rfl | ⟨s, r, rfl, hne⟩ <;> simp [splitRun, *]
  | succ k ih => rw [List.replicate_succ, List.cons_append]; simp [splitRun, ih]

/-- Decompose a list of `DyckStep`s into maximal alternating `(U, D)` block lengths. -/
def dyckBlocks : List DyckStep → List (ℕ × ℕ)
  | [] => []
  | s :: rest =>
    let r1 := splitRun .U (s :: rest)
    let r2 := splitRun .D r1.2
    if _h : 1 ≤ r1.1 + r2.1 then (r1.1, r2.1) :: dyckBlocks r2.2 else []
termination_by l => l.length
decreasing_by
  have h1 := (splitRun_spec .U (s :: rest)).2.2
  have h2 := (splitRun_spec .D (splitRun .U (s :: rest)).2).2.2
  dsimp only [r1, r2] at *; omega

theorem dyckBlocks_ofBlocks :
    ∀ (bs : List (ℕ × ℕ)), (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) → dyckBlocks (ofBlocks bs) = bs
  | [], _ => by unfold dyckBlocks; simp
  | (0, dd) :: _, hbs => absurd (hbs (0, dd) (by simp)).1 (by omega)
  | (du + 1, 0) :: _, hbs => absurd (hbs (du + 1, 0) (by simp)).2 (by omega)
  | (du + 1, dd + 1) :: bs, hbs => by
    have hrest : ∀ q ∈ bs, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq ↦ hbs q (by simp [hq])
    have hU : ofBlocks bs = [] ∨ ∃ s r, ofBlocks bs = s :: r ∧ s ≠ .D := by
      rcases bs with _ | ⟨⟨q1, q2⟩, qs⟩
      · exact Or.inl rfl
      · obtain ⟨du', rfl⟩ := Nat.exists_eq_add_of_le' (hrest (q1, q2) (by simp)).1
        refine Or.inr ⟨.U, List.replicate du' .U ++ List.replicate q2 .D ++ ofBlocks qs, ?_,
          by decide⟩
        simp [ofBlocks_cons, List.replicate_succ, List.append_assoc]
    have h1 : splitRun .U (.U :: (List.replicate du .U ++
        (.D :: (List.replicate dd .D ++ ofBlocks bs)))) =
        (du + 1, .D :: (List.replicate dd .D ++ ofBlocks bs)) := by
      rw [splitRun, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        splitRun_replicate_same .U du (Or.inr ⟨.D, _, rfl, by decide⟩)]
    have h2 : splitRun .D (.D :: (List.replicate dd .D ++ ofBlocks bs)) =
        (dd + 1, ofBlocks bs) := by
      rw [splitRun, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), splitRun_replicate_same .D dd hU]
    simp only [ofBlocks_cons, List.replicate_succ, List.append_assoc, List.cons_append]
    conv_lhs => unfold dyckBlocks
    simp [h1, h2, dyckBlocks_ofBlocks bs hrest]

private lemma ofBlocks_dyckBlocks_and_pos :
    ∀ (n : ℕ) (l : List DyckStep), l.length ≤ n →
      (l = [] ∨ (l.head? = some .U ∧ l.getLast? = some .D)) →
      ofBlocks (dyckBlocks l) = l ∧ ∀ p ∈ dyckBlocks l, 1 ≤ p.1 ∧ 1 ≤ p.2
  | _, [], _, _ => ⟨by simp [dyckBlocks], by simp [dyckBlocks]⟩
  | n + 1, s :: rest, hlen, hinv => by
    rcases hinv with hnil | ⟨hhead, hlast⟩
    · exact absurd hnil (List.cons_ne_nil _ _)
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      obtain ⟨h1, h1ne, h1len⟩ := splitRun_spec .U (DyckStep.U :: rest)
      set r1 := splitRun .U (DyckStep.U :: rest); set r2 := splitRun .D r1.2
      obtain ⟨h2, h2ne, h2len⟩ := splitRun_spec .D r1.2
      have hdu : 1 ≤ r1.1 := by simp [r1, splitRun]
      have hl1_ne : r1.2 ≠ [] := fun hnil ↦ by
        rw [hnil, List.append_nil] at h1
        have hl := congrArg List.getLast? h1
        rw [hlast, List.getLast?_replicate] at hl; simp [Nat.ne_of_gt hdu] at hl
      obtain ⟨rest1, hc1⟩ : ∃ rest1, r1.2 = .D :: rest1 := by
        rcases h1ne with hnil | ⟨s', r', hsr, hne⟩
        · exact absurd hnil hl1_ne
        · cases s' with | U => exact absurd rfl hne | D => exact ⟨r', hsr⟩
      have hdd : 1 ≤ r2.1 := by simp [r2, hc1, splitRun]
      have hl1_last : r1.2.getLast? = some .D := by
        rw [h1, List.getLast?_append_of_ne_nil _ hl1_ne] at hlast; exact hlast
      have hl2_inv : r2.2 = [] ∨ (r2.2.head? = some .U ∧ r2.2.getLast? = some .D) := by
        rcases h2ne with h2nil | ⟨s2, r2', hsr2, hs2ne⟩
        · exact Or.inl h2nil
        · cases s2 with
          | D => exact absurd rfl hs2ne
          | U =>
            refine Or.inr ⟨by rw [hsr2]; rfl, ?_⟩
            rw [h2, hsr2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl1_last
            rwa [hsr2]
      have h1len' : r1.1 + r1.2.length = rest.length + 1 := by simpa [r1] using h1len
      have h2len' : r2.1 + r2.2.length = r1.2.length := by simpa [r2] using h2len
      have hr2_len : r2.2.length ≤ n := by simp only [List.length_cons] at hlen; omega
      obtain ⟨ih_of, ih_pos⟩ := ofBlocks_dyckBlocks_and_pos n r2.2 hr2_len hl2_inv
      rw [show dyckBlocks (.U :: rest) = (r1.1, r2.1) :: dyckBlocks r2.2 by
        conv_lhs => unfold dyckBlocks; simp [r1, r2, show 1 ≤ r1.1 + r2.1 by omega]]
      refine ⟨?_, fun p hp ↦ ?_⟩
      · rw [ofBlocks_cons, ih_of, List.append_assoc, ← h2, ← h1]
      · rcases List.mem_cons.mp hp with rfl | hp <;> [exact ⟨hdu, hdd⟩; exact ih_pos p hp]

theorem dyckBlocks_dyckWord_spec (D : DyckWord) :
    ofBlocks (dyckBlocks D.toList) = D.toList ∧
      (∀ p ∈ dyckBlocks D.toList, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      ((dyckBlocks D.toList).map Prod.fst).sum = D.semilength ∧
      ((dyckBlocks D.toList).map Prod.snd).sum = D.semilength := by
  have hinv : D.toList = [] ∨ (D.toList.head? = some .U ∧ D.toList.getLast? = some .D) := by
    by_cases h0 : D = 0
    · exact Or.inl (DyckWord.toList_eq_nil.mpr h0)
    · have hne := DyckWord.toList_ne_nil.mpr h0
      exact Or.inr ⟨by simp [List.head?_eq_some_head hne, D.head_eq_U hne],
        by simp [List.getLast?_eq_some_getLast hne, D.getLast_eq_D hne]⟩
  obtain ⟨hof, hpos⟩ := ofBlocks_dyckBlocks_and_pos D.toList.length D.toList le_rfl hinv
  exact ⟨hof, hpos, by rw [← (ofBlocks_count _).1, hof]; rfl,
    by rw [← (ofBlocks_count _).2, hof, ← D.semilength_eq_count_D]⟩

private lemma count_D_le_U_prefixSums_aux :
    ∀ (u0 d0 : ℕ) (bs : List (ℕ × ℕ)),
      (∀ p ∈ bs, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      (∀ k, d0 + ((ofBlocks bs).take k).count .D ≤ u0 + ((ofBlocks bs).take k).count .U) →
      ∀ i (hi : i < bs.length),
        (prefixSums d0 (bs.map Prod.snd))[i]'(by
            rw [length_prefixSums, List.length_map]; exact hi) ≤
          (prefixSums u0 (bs.map Prod.fst))[i]'(by
            rw [length_prefixSums, List.length_map]; exact hi)
  | _, _, [], _, _, _, hi => by simp at hi
  | u0, d0, (du, dd) :: _, _, hpre, 0, _ => by
    have h := hpre (du + dd); rw [ofBlocks_cons] at h
    rw [List.take_left' (by simp [List.length_append])] at h
    simp [List.count_append, List.count_replicate] at h ⊢; omega
  | u0, d0, (du, dd) :: bs, hbs, hpre, i + 1, hi => by
    refine count_D_le_U_prefixSums_aux (u0 + du) (d0 + dd) bs
      (fun q hq ↦ hbs q (by simp [hq])) (fun k ↦ ?_) i (by simpa using hi)
    have h := hpre (du + dd + k); rw [ofBlocks_cons] at h
    rw [List.take_append, List.take_of_length_le (by simp [List.length_append])] at h
    simp only [List.length_append, List.length_replicate, Nat.add_sub_cancel_left] at h
    simp [List.count_append, List.count_replicate] at h; omega

theorem count_D_le_U_prefixSums (D : DyckWord) :
    ∀ i (hi : i < (dyckBlocks D.toList).length),
      (prefixSums 0 ((dyckBlocks D.toList).map Prod.snd))[i]'(by
          rw [length_prefixSums, List.length_map]; exact hi) ≤
        (prefixSums 0 ((dyckBlocks D.toList).map Prod.fst))[i]'(by
          rw [length_prefixSums, List.length_map]; exact hi) := by
  have hspec := dyckBlocks_dyckWord_spec D
  exact count_D_le_U_prefixSums_aux 0 0 (dyckBlocks D.toList) hspec.2.1 fun k ↦ by
    rw [hspec.1, zero_add, zero_add]; exact D.count_D_le_count_U k

/-- Reconstruct `(u-run, d-run)` blocks from cumulative ascent and descent sequences. -/
def blocksFromSeqs : ℕ → ℕ → List ℕ → List ℕ → List (ℕ × ℕ)
  | u0, d0, a :: as, b :: bs => (a - u0, b - d0) :: blocksFromSeqs a b as bs
  | _, _, _, _ => []

theorem blocksFromSeqs_spec :
    ∀ (u0 d0 : ℕ) (asc des : List ℕ) (hlen : asc.length = des.length),
      asc.Pairwise (· < ·) → des.Pairwise (· < ·) →
      (∀ a ∈ asc, u0 < a) → (∀ b ∈ des, d0 < b) →
      (∀ i (hi : i < asc.length), des[i]'(hlen ▸ hi) ≤ asc[i]'hi) → d0 ≤ u0 →
      (∀ p ∈ blocksFromSeqs u0 d0 asc des, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧
      prefixSums u0 ((blocksFromSeqs u0 d0 asc des).map Prod.fst) = asc ∧
      prefixSums d0 ((blocksFromSeqs u0 d0 asc des).map Prod.snd) = des ∧
      (∀ k, d0 + ((ofBlocks (blocksFromSeqs u0 d0 asc des)).take k).count .D ≤
        u0 + ((ofBlocks (blocksFromSeqs u0 d0 asc des)).take k).count .U)
  | _, _, [], [], _, _, _, _, _, _, hle => by simp [blocksFromSeqs, hle]
  | _, _, [], _ :: _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _, _, _ :: _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | u0, d0, a :: as, b :: bs, hlen, hasc, hdes, hau, hbd, hdom, _ => by
    have ha := hau a (by simp); have hb := hbd b (by simp)
    have hba : b ≤ a := hdom 0 (by simp)
    have hasc' := List.pairwise_cons.mp hasc; have hdes' := List.pairwise_cons.mp hdes
    have ih := blocksFromSeqs_spec a b as bs (by simpa using hlen) hasc'.2 hdes'.2
      hasc'.1 hdes'.1 (fun i hi ↦ by simpa using hdom (i + 1) (Nat.succ_lt_succ hi)) hba
    refine ⟨fun p hp ↦ ?_, ?_, ?_, fun k ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp <;> [exact ⟨by omega, by omega⟩; exact ih.1 p hp]
    · simp [blocksFromSeqs, ih.2.1, Nat.add_sub_of_le (Nat.le_of_lt ha)]
    · simp [blocksFromSeqs, ih.2.2.1, Nat.add_sub_of_le (Nat.le_of_lt hb)]
    · simp only [blocksFromSeqs, ofBlocks_cons]
      have hne1 : DyckStep.U ≠ DyckStep.D := by decide
      have hne2 : DyckStep.D ≠ DyckStep.U := by decide
      by_cases hk1 : k ≤ a - u0
      · rw [List.take_append_of_le_length (by simp [List.length_append]; omega),
          List.take_append_of_le_length (by simp; omega)]
        simp [List.count_replicate, hne1]; omega
      · by_cases hk2 : k ≤ (a - u0) + (b - d0)
        · rw [List.take_append_of_le_length (by simp [List.length_append]; omega), List.take_append,
            List.take_of_length_le (by simp; omega), List.take_replicate,
            min_eq_left (by simp [List.length_replicate]; omega)]
          simp [List.count_append, List.count_replicate, hne1, hne2]; omega
        · rw [List.take_append]
          have hle1 : (List.replicate (a - u0) DyckStep.U ++
              List.replicate (b - d0) DyckStep.D).length ≤ k := by
            simp [List.length_append]; omega
          rw [List.take_of_length_le hle1]
          simp only [List.count_append, List.count_replicate, hne1, hne2, beq_self_eq_true,
            beq_iff_eq, ↓reduceIte, List.length_append, List.length_replicate, add_zero, zero_add]
          have hih := ih.2.2.2 (k - (a - u0 + (b - d0))); omega

end Papers.arxiv_2205_09686
