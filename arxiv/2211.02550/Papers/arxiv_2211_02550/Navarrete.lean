module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Navarrete's Inclusion-Exclusion Formula and Recurrence for `a_{1,s}(n)`

This module formalizes Enrique Navarrete's inclusion-exclusion formula for the directed lag-1
difference-avoidance counts `a_{1,s}(n)`, proves that the literal recurrence printed in
`main.tex:131-134` fails for `s = 2, n = 2`, and establishes the repaired recurrence for
`s + 1 ≤ n` (equivalently `n ≥ 2` when `s = 1`), using only standard Lean axioms.

## Source correspondence

- `main.tex:124-127`: Navarrete's theorem (`navarrete_formula`).
- `main.tex:131-134`: Counterexample to the literal corollary
  (`navarrete_corollary_counterexample`) and the repaired recurrence
  (`navarrete_corollary_repaired`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Step-`s` chain compression for `r = 1` inclusion-exclusion -/

private def badEvent (s n : ℕ) (i : Fin (n - s)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
    (π.symm ⟨i.1 + s, by omega⟩ : ℕ) = (π.symm ⟨i.1, by omega⟩ : ℕ) + 1

private theorem mem_badEvent {s n : ℕ} {i : Fin (n - s)} {π : Equiv.Perm (Fin n)} :
    π ∈ badEvent s n i ↔
      (π.symm ⟨i.1 + s, by omega⟩ : ℕ) = (π.symm ⟨i.1, by omega⟩ : ℕ) + 1 := by
  simp [badEvent]

private theorem avoidDiffPerms_eq_inf_compl (s n : ℕ) :
    avoidDiffPerms 1 s n =
      (Finset.univ : Finset (Fin (n - s))).inf fun i ↦ (badEvent s n i)ᶜ := by
  ext π
  simp only [mem_avoidDiffPerms, avoidsDiff_iff, Finset.mem_inf, Finset.mem_univ,
    Finset.mem_compl, mem_badEvent, forall_const]
  constructor
  · intro h i heq
    have hk : (π.symm ⟨i.1, by omega⟩ : ℕ) + 1 < n := by
      have := (π.symm ⟨i.1 + s, by omega⟩).isLt; omega
    have h1 := h (π.symm ⟨i.1, by omega⟩ : ℕ) hk
    have hpi1 : π ⟨(π.symm ⟨i.1, by omega⟩ : ℕ) + 1, hk⟩ = ⟨i.1 + s, by omega⟩ := by
      rw [show (⟨(π.symm ⟨i.1, by omega⟩ : ℕ) + 1, hk⟩ : Fin n) = π.symm ⟨i.1 + s, by omega⟩
        from Fin.ext heq.symm, Equiv.apply_symm_apply]
    simp only [Fin.eta, Equiv.apply_symm_apply] at h1
    rw [hpi1] at h1; exact h1 (by dsimp; omega)
  · intro h k hk heq
    have hv : (π ⟨k, by omega⟩ : ℕ) + s < n := by have := (π ⟨k + 1, hk⟩).isLt; omega
    apply h ⟨(π ⟨k, by omega⟩ : ℕ), by omega⟩
    have hsym1 : π.symm ⟨(π ⟨k, by omega⟩ : ℕ) + s, by omega⟩ = ⟨k + 1, hk⟩ := by
      rw [show (⟨(π ⟨k, by omega⟩ : ℕ) + s, by omega⟩ : Fin n) = π ⟨k + 1, hk⟩
        from Fin.ext (by dsimp; omega), Equiv.symm_apply_apply]
    simp only [Fin.eta, Equiv.symm_apply_apply]
    rw [hsym1]

private def isHead (s n : ℕ) (J : Finset (Fin (n - s))) (v : Fin n) : Prop :=
  ¬ (s ≤ v.1 ∧ ∃ h : v.1 - s < n - s, ⟨v.1 - s, h⟩ ∈ J)

private instance instDecidablePredIsHead (s n : ℕ) (J : Finset (Fin (n - s))) :
    DecidablePred (isHead s n J) := fun v ↦
  decidable_of_iff
    (¬ (if _ : s ≤ v.1 then if h : v.1 - s < n - s then ⟨v.1 - s, h⟩ ∈ J else False
      else False))
    (not_congr ⟨fun h ↦ by split_ifs at h with hs hv; exact ⟨hs, hv, h⟩,
      fun ⟨hs, hv, h⟩ ↦ by simp [hs, hv, h]⟩)

private theorem card_subtype_isHead (s n : ℕ) (hn : s ≤ n) (J : Finset (Fin (n - s))) :
    Fintype.card {v : Fin n // isHead s n J v} = n - J.card := by
  have heq : Fin s ⊕ {i : Fin (n - s) // i ∉ J} ≃ {v : Fin n // isHead s n J v} :=
    { toFun := fun x ↦ match x with
        | .inl a => ⟨⟨a.1, by omega⟩, fun ⟨hs, _⟩ ↦ by dsimp at hs; omega⟩
        | .inr i => ⟨⟨i.1.1 + s, by have := i.1.isLt; omega⟩, fun ⟨_, h, hj⟩ ↦
            i.2 (by convert hj using 1; ext; dsimp; omega)⟩
      invFun := fun v ↦
        if hv : v.1.1 < s then .inl ⟨v.1.1, hv⟩
        else .inr ⟨⟨v.1.1 - s, by omega⟩, fun hj ↦ v.2 ⟨by omega, by omega, hj⟩⟩
      left_inv := fun x ↦ by
        rcases x with a | i
        · simp [a.isLt]
        · simp [show ¬ (i.1.1 + s < s) by omega]
      right_inv := fun v ↦ by
        by_cases hv : v.1.1 < s
        · simp [hv]
        · ext; simp only [hv, ↓reduceDIte]; omega }
  rw [← Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin]
  have hcompl := Fintype.card_subtype_compl (fun i : Fin (n - s) ↦ i ∈ J)
  rw [Fintype.card_fin, Fintype.card_coe] at hcompl
  have hle : J.card ≤ n - s := by simpa using Finset.card_le_univ J
  rw [hcompl]; omega

private def chainFrom (s n : ℕ) (hs : 1 ≤ s) (J : Finset (Fin (n - s))) (x : ℕ) :
    List (Fin n) :=
  if hx : x < n then
    ⟨x, hx⟩ :: if h : x < n - s then if ⟨x, h⟩ ∈ J then chainFrom s n hs J (x + s) else [] else []
  else []
termination_by n - x
decreasing_by omega

private theorem chainFrom_of_lt {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s)))
    {x : ℕ} (hx : x < n) :
    chainFrom s n hs J x =
      ⟨x, hx⟩ ::
        if h : x < n - s then if ⟨x, h⟩ ∈ J then chainFrom s n hs J (x + s) else [] else [] := by
  conv_lhs => rw [chainFrom]; simp [hx]

private theorem chainFrom_of_ge {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s)))
    {x : ℕ} (hx : n ≤ x) : chainFrom s n hs J x = [] := by
  conv_lhs => rw [chainFrom]; simp [Nat.not_lt_of_le hx]

private theorem ge_of_mem_chainFrom {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (x : ℕ) {w : Fin n}, w ∈ chainFrom s n hs J x → x ≤ w.1 := by
  intro x; induction x using chainFrom.induct s n hs with
  | case1 x hx ih =>
    intro w hw; rw [chainFrom_of_lt hs J hx] at hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact le_rfl
    · split_ifs at hw' with h hJ
      · have := ih hw'; omega
      all_goals simp at hw'
  | case2 x nhx => intro w hw; rw [chainFrom_of_ge hs J (Nat.le_of_not_lt nhx)] at hw; simp at hw

private theorem chainFrom_nodup {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (x : ℕ), (chainFrom s n hs J x).Nodup := by
  intro x; induction x using chainFrom.induct s n hs with
  | case1 x hx ih =>
    rw [chainFrom_of_lt hs J hx]; split_ifs with h hJ
    · exact List.nodup_cons.mpr ⟨fun hm ↦ by
        have hge := ge_of_mem_chainFrom hs J (x + s) hm; dsimp at hge; omega, ih⟩
    all_goals exact List.nodup_singleton _
  | case2 x nhx => rw [chainFrom_of_ge hs J (Nat.le_of_not_lt nhx)]; exact List.nodup_nil

private theorem not_isHead_of_mem_chainFrom {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (y : ℕ), (s ≤ y ∧ ∃ h : y - s < n - s, ⟨y - s, h⟩ ∈ J) →
      ∀ {w : Fin n}, w ∈ chainFrom s n hs J y → ¬ isHead s n J w := by
  intro y hy; induction y using chainFrom.induct s n hs with
  | case1 y hy_lt ih =>
    intro w hw; rw [chainFrom_of_lt hs J hy_lt] at hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact fun hh ↦ hh hy
    · split_ifs at hw' with h hJ
      · exact ih ⟨by omega, by omega, by convert hJ using 1; ext; dsimp; omega⟩ hw'
      all_goals simp at hw'
  | case2 y nhy => intro w hw; rw [chainFrom_of_ge hs J (Nat.le_of_not_lt nhy)] at hw; simp at hw

private theorem filter_isHead_chainFrom {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s)))
    {v : Fin n} (hv : isHead s n J v) :
    (chainFrom s n hs J v.1).filter (fun w ↦ decide (isHead s n J w)) = [v] := by
  rw [chainFrom_of_lt hs J v.2, List.filter_cons]
  simp only [decide_eq_true hv, ↓reduceIte, Fin.eta]
  congr 1; split_ifs with h hJ
  · rw [List.filter_eq_nil_iff]
    intro w hw
    simp [not_isHead_of_mem_chainFrom hs J (v.1 + s)
      ⟨by omega, by omega, by convert hJ using 1; ext; dsimp; omega⟩ hw]
  all_goals rfl

private theorem mem_chainFrom_pred {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (x : ℕ) {w : Fin n}, w ∈ chainFrom s n hs J x → w.1 ≠ x →
      s ≤ w.1 ∧ ∃ h : w.1 - s < n - s,
        ⟨w.1 - s, h⟩ ∈ J ∧ ⟨w.1 - s, by omega⟩ ∈ chainFrom s n hs J x := by
  intro x; induction x using chainFrom.induct s n hs with
  | case1 x hx ih =>
    intro w hw hne; rw [chainFrom_of_lt hs J hx] at hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact (hne rfl).elim
    · split_ifs at hw' with h hJ
      · by_cases hwxs : w.1 = x + s
        · refine ⟨by omega, by omega, ?_, ?_⟩
          · rw [show (⟨w.1 - s, by omega⟩ : Fin (n - s)) = ⟨x, h⟩ from Fin.ext (by dsimp; omega)]
            exact hJ
          · rw [chainFrom_of_lt hs J hx, show (⟨w.1 - s, by omega⟩ : Fin n) = ⟨x, hx⟩
              from Fin.ext (by dsimp; omega)]
            exact List.mem_cons_self
        · obtain ⟨hs', h', hj, hmem⟩ := ih hw' hwxs
          refine ⟨hs', h', hj, ?_⟩
          rw [chainFrom_of_lt hs J hx]; simp only [h, ↓reduceDIte, hJ, ↓reduceIte]
          exact List.mem_cons_of_mem _ hmem
      all_goals simp at hw'
  | case2 x nhx =>
    intro w hw _; rw [chainFrom_of_ge hs J (Nat.le_of_not_lt nhx)] at hw; simp at hw

private theorem eq_of_mem_chainFrom {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s)))
    {v₁ v₂ w : Fin n} (hv₁ : isHead s n J v₁) (hv₂ : isHead s n J v₂)
    (hw₁ : w ∈ chainFrom s n hs J v₁.1) (hw₂ : w ∈ chainFrom s n hs J v₂.1) : v₁ = v₂ := by
  suffices h : ∀ (k : ℕ) (w : Fin n), w.1 = k →
      w ∈ chainFrom s n hs J v₁.1 → w ∈ chainFrom s n hs J v₂.1 → v₁ = v₂ from h w.1 w rfl hw₁ hw₂
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w rfl hw₁ hw₂
    by_cases hw : isHead s n J w
    · have h1 : w ∈ (chainFrom s n hs J v₁.1).filter (fun u ↦ decide (isHead s n J u)) :=
        List.mem_filter.mpr ⟨hw₁, decide_eq_true hw⟩
      have h2 : w ∈ (chainFrom s n hs J v₂.1).filter (fun u ↦ decide (isHead s n J u)) :=
        List.mem_filter.mpr ⟨hw₂, decide_eq_true hw⟩
      rw [filter_isHead_chainFrom hs J hv₁, List.mem_singleton] at h1
      rw [filter_isHead_chainFrom hs J hv₂, List.mem_singleton] at h2
      exact h1.symm.trans h2
    · obtain ⟨_, _, _, hmem1⟩ :=
        mem_chainFrom_pred hs J v₁.1 hw₁ (fun heq ↦ hw (Fin.ext heq ▸ hv₁))
      obtain ⟨_, _, _, hmem2⟩ :=
        mem_chainFrom_pred hs J v₂.1 hw₂ (fun heq ↦ hw (Fin.ext heq ▸ hv₂))
      exact ih (w.1 - s) (by omega) ⟨w.1 - s, by omega⟩ rfl hmem1 hmem2

private theorem mem_chainFrom_step {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (x : ℕ) {u : Fin n}, u ∈ chainFrom s n hs J x →
      ∀ (h : u.1 < n - s), ⟨u.1, h⟩ ∈ J →
        (⟨u.1 + s, by omega⟩ : Fin n) ∈ chainFrom s n hs J x := by
  intro x; induction x using chainFrom.induct s n hs with
  | case1 x hx ih =>
    intro u hu hu_lt huJ; rw [chainFrom_of_lt hs J hx] at hu ⊢
    rcases List.mem_cons.mp hu with rfl | hu'
    · simp only [hu_lt, ↓reduceDIte, huJ, ↓reduceIte]
      apply List.mem_cons_of_mem
      rw [chainFrom_of_lt hs J (by dsimp at hu_lt ⊢; omega)]; exact List.mem_cons_self
    · split_ifs at hu' ⊢ with h hJ
      · exact List.mem_cons_of_mem _ (ih hu' hu_lt huJ)
      all_goals simp at hu'
  | case2 x nhx =>
    intro u hu _ _; rw [chainFrom_of_ge hs J (Nat.le_of_not_lt nhx)] at hu; simp at hu

private theorem exists_head_mem_chainFrom {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s)))
    (w : Fin n) : ∃ v : Fin n, isHead s n J v ∧ w ∈ chainFrom s n hs J v.1 := by
  suffices h : ∀ (k : ℕ) (w : Fin n), w.1 = k →
      ∃ v : Fin n, isHead s n J v ∧ w ∈ chainFrom s n hs J v.1 from h w.1 w rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w rfl
    by_cases hw : isHead s n J w
    · exact ⟨w, hw, by rw [chainFrom_of_lt hs J w.2]; exact List.mem_cons_self⟩
    · obtain ⟨_, h, hj⟩ := not_not.mp hw
      have hle_n : w.1 - s < n := by omega
      obtain ⟨v, hv, hu⟩ := ih (w.1 - s) (by omega) ⟨w.1 - s, hle_n⟩ rfl
      have hstep := mem_chainFrom_step hs J v.1 hu (by dsimp; omega) hj
      exact ⟨v, hv, by
        rwa [show (⟨(⟨w.1 - s, hle_n⟩ : Fin n).1 + s, by dsimp; omega⟩ : Fin n) = w
          from Fin.ext (by dsimp; omega)] at hstep⟩

private theorem infix_chainFrom_of_mem {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (x : ℕ) {j : Fin (n - s)}, j ∈ J →
      (⟨j.1, by have := j.isLt; omega⟩ : Fin n) ∈ chainFrom s n hs J x →
      ∃ l₁ l₂ : List (Fin n),
        chainFrom s n hs J x =
          l₁ ++ ⟨j.1, by have := j.isLt; omega⟩ :: ⟨j.1 + s, by have := j.isLt; omega⟩ :: l₂ := by
  intro x; induction x using chainFrom.induct s n hs with
  | case1 x hx ih =>
    intro j hj hmem; rw [chainFrom_of_lt hs J hx] at hmem ⊢
    rcases List.mem_cons.mp hmem with hhead | htail
    · obtain rfl : x = j.1 := congrArg Fin.val hhead.symm
      simp only [j.isLt, ↓reduceDIte, hj, ↓reduceIte]
      rw [chainFrom_of_lt hs J (by have := j.isLt; omega)]; exact ⟨[], _, rfl⟩
    · split_ifs at htail ⊢ with h hJ
      · obtain ⟨l₁, l₂, hl⟩ := ih hj htail; exact ⟨⟨x, hx⟩ :: l₁, l₂, by simp [hl]⟩
      all_goals simp at htail
  | case2 x nhx =>
    intro j _ hmem; rw [chainFrom_of_ge hs J (Nat.le_of_not_lt nhx)] at hmem; simp at hmem

private def adjStep (s n : ℕ) (J : Finset (Fin (n - s))) (a b : Fin n) : Prop :=
  (∀ (h : a.1 < n - s), ⟨a.1, h⟩ ∈ J → b.1 = a.1 + s) ∧
    ((¬ ∃ h : a.1 < n - s, ⟨a.1, h⟩ ∈ J) → isHead s n J b)

private def adjOk (s n : ℕ) (J : Finset (Fin (n - s))) : List (Fin n) → Prop
  | [] => True
  | [a] => ¬ ∃ h : a.1 < n - s, ⟨a.1, h⟩ ∈ J
  | a :: b :: rest => adjStep s n J a b ∧ adjOk s n J (b :: rest)

private theorem reconstruct_of_adjOk {s n : ℕ} (hs : 1 ≤ s) (J : Finset (Fin (n - s))) :
    ∀ (a : Fin n) (rest : List (Fin n)), adjOk s n J (a :: rest) →
      (a :: rest.filter (fun w ↦ decide (isHead s n J w))).flatMap
        (fun v ↦ chainFrom s n hs J v.1) = a :: rest
  | a, [], ha => by
    dsimp [adjOk] at ha
    simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [chainFrom_of_lt hs J a.2]; split_ifs with h hJ
    · exact (ha ⟨h, hJ⟩).elim
    all_goals rfl
  | a, b :: rest, ⟨hab, hrest⟩ => by
    have ih := reconstruct_of_adjOk hs J b rest hrest
    by_cases ha : ∃ h : a.1 < n - s, ⟨a.1, h⟩ ∈ J
    · obtain ⟨h, hJ⟩ := ha
      have hba := hab.1 h hJ
      have hnb : ¬ isHead s n J b := fun hb ↦ hb ⟨by omega, by omega, by
        rw [show (⟨b.1 - s, by omega⟩ : Fin (n - s)) = ⟨a.1, h⟩ from Fin.ext (by dsimp; omega)]
        exact hJ⟩
      rw [List.filter_cons]
      simp only [decide_eq_false hnb, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
      rw [chainFrom_of_lt hs J a.2]
      simp only [h, ↓reduceDIte, hJ, ↓reduceIte, show a.1 + s = b.1 from hba.symm,
        List.cons_append, Fin.eta]
      rw [List.flatMap_cons] at ih; exact congrArg (a :: ·) ih
    · have hhead_b : isHead s n J b := hab.2 ha
      rw [List.filter_cons]
      simp only [decide_eq_true hhead_b, ↓reduceIte, List.flatMap_cons]
      rw [chainFrom_of_lt hs J a.2]; split_ifs with h hJ
      · exact (ha ⟨h, hJ⟩).elim
      all_goals simpa using ih

private theorem adjStep_of_mem_inf {s n : ℕ} (J : Finset (Fin (n - s)))
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ J.inf (badEvent s n)) {k : ℕ} (hk : k + 1 < n) :
    adjStep s n J (π ⟨k, by omega⟩) (π ⟨k + 1, hk⟩) := by
  refine ⟨fun h hJ ↦ ?_, fun hna ⟨_, h', hj⟩ ↦ ?_⟩
  · have hbad := mem_badEvent.mp (Finset.mem_inf.mp hπ ⟨(π ⟨k, by omega⟩).1, h⟩ hJ)
    have hsym0 : π.symm ⟨(π ⟨k, by omega⟩).1, by omega⟩ = ⟨k, by omega⟩ := by simp
    dsimp at hbad; rw [hsym0] at hbad
    have hpi := congrArg π (Fin.ext (by dsimp at hbad ⊢; exact hbad) :
      π.symm ⟨(π ⟨k, by omega⟩).1 + s, by omega⟩ = ⟨k + 1, hk⟩)
    simp only [Equiv.apply_symm_apply] at hpi; exact congrArg Fin.val hpi.symm
  · have hbad := mem_badEvent.mp (Finset.mem_inf.mp hπ ⟨(π ⟨k + 1, hk⟩).1 - s, h'⟩ hj)
    have hsym1 : π.symm ⟨(π ⟨k + 1, hk⟩).1 - s + s, by omega⟩ = ⟨k + 1, hk⟩ := by
      rw [show (⟨(π ⟨k + 1, hk⟩).1 - s + s, by omega⟩ : Fin n) = π ⟨k + 1, hk⟩
        from Fin.ext (by dsimp; omega), Equiv.symm_apply_apply]
    dsimp at hbad; rw [hsym1] at hbad
    have hpi := congrArg π (Fin.ext (by dsimp at hbad ⊢; omega) :
      π.symm ⟨(π ⟨k + 1, hk⟩).1 - s, by omega⟩ = ⟨k, by omega⟩)
    simp only [Equiv.apply_symm_apply] at hpi
    have hval : (π ⟨k, by omega⟩).1 = (π ⟨k + 1, hk⟩).1 - s := congrArg Fin.val hpi.symm
    exact hna ⟨by omega, by convert hj using 1; ext; exact hval⟩

private theorem adjOk_ofFn {s n : ℕ} (J : Finset (Fin (n - s)))
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ J.inf (badEvent s n)) :
    ∀ (k : ℕ), k ≤ n → adjOk s n J ((List.ofFn π).drop k) := by
  intro k hk
  have drop_cons : ∀ (i : ℕ) (hi : i < n),
      (List.ofFn π).drop i = π ⟨i, hi⟩ :: (List.ofFn π).drop (i + 1) := fun i hi ↦ by
    have h1 := List.getElem_cons_drop (as := List.ofFn π) (i := i) (by simp [hi])
    simp only [List.getElem_ofFn] at h1; exact h1.symm
  induction hn_k : n - k generalizing k with
  | zero => rw [show k = n by omega, List.drop_of_length_le (by simp)]; trivial
  | succ m ih =>
    rw [drop_cons k (by omega)]
    cases m with
    | zero =>
      rw [show k + 1 = n by omega, List.drop_of_length_le (by simp)]
      rintro ⟨h, hJ⟩
      have hbad := mem_badEvent.mp (Finset.mem_inf.mp hπ ⟨(π ⟨k, by omega⟩).1, h⟩ hJ)
      have hsym0 : π.symm ⟨(π ⟨k, by omega⟩).1, by omega⟩ = ⟨k, by omega⟩ := by simp
      have hlt := (π.symm ⟨(π ⟨k, by omega⟩).1 + s, by omega⟩).isLt
      dsimp at hbad hlt; rw [hsym0] at hbad; dsimp at hbad; omega
    | succ m' =>
      have htail := ih (k + 1) (by omega) (by omega)
      rw [drop_cons (k + 1) (by omega)] at htail ⊢
      exact ⟨adjStep_of_mem_inf J hπ (by omega), htail⟩

private theorem card_inf_badEvent {s n : ℕ} (hs : 1 ≤ s) (hn : s ≤ n)
    (J : Finset (Fin (n - s))) :
    (J.inf (badEvent s n)).card = (n - J.card).factorial := by
  let H := {v : Fin n // isHead s n J v}
  let m : ℕ := Fintype.card H
  have hm : m = n - J.card := card_subtype_isHead s n hn J
  let eH : Fin m ≃ H := (Fintype.equivFin H).symm
  let expand : Equiv.Perm (Fin m) → List (Fin n) := fun σ ↦
    (List.ofFn fun i : Fin m ↦ (eH (σ i)).1).flatMap (fun v ↦ chainFrom s n hs J v.1)
  have expand_nodup : ∀ σ, (expand σ).Nodup := fun σ ↦ by
    dsimp only [expand]; rw [List.nodup_flatMap]
    refine ⟨fun v _ ↦ chainFrom_nodup hs J v.1, List.Pairwise.imp_of_mem ?_
      (List.nodup_ofFn.mpr fun i₁ i₂ h ↦ σ.injective (eH.injective (Subtype.ext h)))⟩
    intro v₁ v₂ hv₁ hv₂ hne w hw₁ hw₂
    obtain ⟨i₁, rfl⟩ := List.mem_ofFn.mp hv₁; obtain ⟨i₂, rfl⟩ := List.mem_ofFn.mp hv₂
    exact hne (eq_of_mem_chainFrom hs J (eH (σ i₁)).2 (eH (σ i₂)).2 hw₁ hw₂)
  have expand_mem : ∀ σ (w : Fin n), w ∈ expand σ := fun σ w ↦ by
    obtain ⟨v, hv, hw⟩ := exists_head_mem_chainFrom hs J w
    dsimp only [expand]; rw [List.mem_flatMap]
    exact ⟨v, List.mem_ofFn.mpr ⟨σ.symm (eH.symm ⟨v, hv⟩), by simp⟩, hw⟩
  have expand_length : ∀ σ, (expand σ).length = n := fun σ ↦ by
    have hto : (expand σ).toFinset = Finset.univ := by ext w; simp [expand_mem σ w]
    rw [← List.toFinset_card_of_nodup (expand_nodup σ), hto, Finset.card_univ, Fintype.card_fin]
  let toPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin n) := fun σ ↦
    Equiv.ofBijective (fun k : Fin n ↦ (expand σ)[k.1]'(by rw [expand_length σ]; exact k.2))
      ((Finite.injective_iff_bijective).mp fun k₁ k₂ h ↦
        Fin.ext ((expand_nodup σ).getElem_inj_iff.mp h))
  have ofFn_toPerm : ∀ σ, List.ofFn (toPerm σ) = expand σ := fun σ ↦
    List.ext_getElem (by simp [expand_length σ]) fun i _ _ ↦ by simp [toPerm]
  have toPerm_mem : ∀ σ, toPerm σ ∈ J.inf (badEvent s n) := fun σ ↦ by
    rw [Finset.mem_inf]; intro j hj; rw [mem_badEvent]
    have hmem := expand_mem σ ⟨j.1, by have := j.isLt; omega⟩
    dsimp only [expand] at hmem; rw [List.mem_flatMap] at hmem
    obtain ⟨v, hvmem_list, hvmem⟩ := hmem
    obtain ⟨l₁, l₂, hl⟩ := infix_chainFrom_of_mem hs J v.1 hj hvmem
    obtain ⟨A, B, hAB⟩ := List.mem_iff_append.mp hvmem_list
    set L₁ := A.flatMap (fun u ↦ chainFrom s n hs J u.1) ++ l₁
    have hL : List.ofFn (toPerm σ) = L₁ ++ ⟨j.1, by have := j.isLt; omega⟩ ::
        ⟨j.1 + s, by have := j.isLt; omega⟩ ::
        (l₂ ++ B.flatMap (fun u ↦ chainFrom s n hs J u.1)) := by
      rw [ofFn_toPerm]; dsimp only [expand, L₁]; simp [hAB, hl, List.flatMap_append]
    have hlen : L₁.length + 1 < n := by
      have := congrArg List.length hL
      simp only [List.length_ofFn, List.length_append, List.length_cons] at this; omega
    have ha : toPerm σ ⟨L₁.length, by omega⟩ = ⟨j.1, by have := j.isLt; omega⟩ := by
      have hg := congrArg (fun l : List (Fin n) ↦ l[L₁.length]?) hL
      rw [List.getElem?_eq_getElem (by simp; omega)] at hg; simpa [List.getElem_ofFn] using hg
    have hb : toPerm σ ⟨L₁.length + 1, hlen⟩ = ⟨j.1 + s, by have := j.isLt; omega⟩ := by
      have hg := congrArg (fun l : List (Fin n) ↦ l[L₁.length + 1]?) hL
      rw [List.getElem?_eq_getElem (by simp [hlen])] at hg; simpa [List.getElem_ofFn] using hg
    have hsa := congrArg (toPerm σ).symm ha; have hsb := congrArg (toPerm σ).symm hb
    simp only [Equiv.symm_apply_apply] at hsa hsb; rw [← hsa, ← hsb]
  let headList : Equiv.Perm (Fin n) → List (Fin n) := fun π ↦
    (List.ofFn π).filter (fun v ↦ decide (isHead s n J v))
  have headList_nodup : ∀ π, (headList π).Nodup := fun π ↦
    (List.nodup_ofFn.mpr π.injective).filter _
  have headList_mem : ∀ π (v : Fin n), v ∈ headList π ↔ isHead s n J v := fun π v ↦ by
    simp only [headList, List.mem_filter, List.mem_ofFn, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun _ ↦ ⟨π.symm v, by simp⟩
  have headList_length : ∀ π, (headList π).length = m := fun π ↦ by
    have hto : (headList π).toFinset = Finset.univ.filter (isHead s n J) := by
      ext v; simp [headList_mem]
    rw [← List.toFinset_card_of_nodup (headList_nodup π), hto, ← Fintype.card_subtype]
  let fromPerm : Equiv.Perm (Fin n) → Equiv.Perm (Fin m) := fun π ↦
    Equiv.ofBijective
      (fun i : Fin m ↦ eH.symm ⟨(headList π)[i.1]'(by rw [headList_length π]; exact i.2),
        (headList_mem π _).mp (List.getElem_mem _)⟩)
      ((Finite.injective_iff_bijective).mp fun i₁ i₂ h ↦ by
        have h1 := congrArg (fun x : Fin m ↦ (eH x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact Fin.ext ((headList_nodup π).getElem_inj_iff.mp h1))
  have eqv : {π : Equiv.Perm (Fin n) // π ∈ J.inf (badEvent s n)} ≃ Equiv.Perm (Fin m) :=
    { toFun := fun π ↦ fromPerm π.1
      invFun := fun σ ↦ ⟨toPerm σ, toPerm_mem σ⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext k
        by_cases hn0 : n = 0
        · subst hn0; exact Fin.elim0 k
        · suffices hof : List.ofFn (toPerm (fromPerm π)) = List.ofFn π by
            have hg := congrArg (fun l : List (Fin n) ↦ l[k.1]?) hof
            rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hg
            simp only [Option.some.injEq, List.getElem_ofFn] at hg; exact congrArg Fin.val hg
          rw [ofFn_toPerm]; dsimp only [expand]
          rw [show (List.ofFn fun i : Fin m ↦ (eH (fromPerm π i)).1) = headList π
            from List.ext_getElem (by simp [headList_length π]) fun i _ _ ↦ by simp [fromPerm]]
          have hadj := adjOk_ofFn J hπ 0 (Nat.zero_le n); rw [List.drop_zero] at hadj
          have hcons : List.ofFn π = π ⟨0, by omega⟩ :: (List.ofFn π).drop 1 := by
            have h1 := List.getElem_cons_drop (as := List.ofFn π) (i := 0) (by simp; omega)
            simp only [List.getElem_ofFn, zero_add] at h1; exact h1.symm
          have hhead0 : isHead s n J (π ⟨0, by omega⟩) := fun ⟨_, h', hj⟩ ↦ by
            have hbad := mem_badEvent.mp (Finset.mem_inf.mp hπ ⟨(π ⟨0, by omega⟩).1 - s, h'⟩ hj)
            have hsym0 : π.symm ⟨(π ⟨0, by omega⟩).1 - s + s, by omega⟩ = ⟨0, by omega⟩ := by
              rw [show (⟨(π ⟨0, by omega⟩).1 - s + s, by omega⟩ : Fin n) = π ⟨0, by omega⟩
                from Fin.ext (by dsimp; omega), Equiv.symm_apply_apply]
            dsimp at hbad; rw [hsym0] at hbad; dsimp at hbad; omega
          rw [hcons] at hadj
          have hrec := reconstruct_of_adjOk hs J (π ⟨0, by omega⟩) ((List.ofFn π).drop 1) hadj
          dsimp only [headList]; rw [hcons, List.filter_cons]
          simp only [decide_eq_true hhead0, ↓reduceIte]; exact hrec
      right_inv := fun σ ↦ by
        ext i
        suffices hhead : headList (toPerm σ) = List.ofFn fun j : Fin m ↦ (eH (σ j)).1 by
          have hg := congrArg (fun l : List (Fin n) ↦ l[i.1]?) hhead
          have hlen1 : i.1 < (headList (toPerm σ)).length := by rw [headList_length]; exact i.2
          have hlen2 : i.1 < (List.ofFn fun j : Fin m ↦ (eH (σ j)).1).length := by simp
          simp only [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
            Option.some.injEq, List.getElem_ofFn] at hg
          have h1 : (eH (fromPerm (toPerm σ) i)).1 = (eH (σ i)).1 := by
            simpa [fromPerm] using hg
          exact congrArg Fin.val (eH.injective (Subtype.ext h1))
        dsimp only [headList]; rw [ofFn_toPerm]; dsimp only [expand]; rw [List.filter_flatMap]
        rw [List.flatMap_congr (g := fun v ↦ [v]) fun v hv ↦ by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
          exact filter_isHead_chainFrom hs J (eH (σ j)).2, List.flatMap_singleton'] }
  rw [← Fintype.card_coe (J.inf (badEvent s n)), Fintype.card_congr eqv,
    Fintype.card_perm, Fintype.card_fin, hm]

/-! ### Navarrete's inclusion-exclusion formula (`main.tex:124-127`) -/

private def navTerm (m n j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) * ((n - j).factorial : ℤ)

private def navSum (m n : ℕ) : ℤ := ∑ j ∈ Finset.range (m + 1), navTerm m n j

/-- Navarrete's inclusion-exclusion theorem: for `1 ≤ s ≤ n`,
`a_{1,s}(n) = ∑_{j=0}^{n-s} (-1)^j * binom(n - s, j) * (n - j)!`. -/
theorem navarrete_formula (s n : ℕ) (hs : 1 ≤ s) (hn : s ≤ n) :
    (countAvoidDiff 1 s n : ℤ) =
      ∑ j ∈ Finset.range (n - s + 1),
        (-1 : ℤ) ^ j * (Nat.choose (n - s) j : ℤ) * ((n - j).factorial : ℤ) := by
  rw [countAvoidDiff_def, avoidDiffPerms_eq_inf_compl,
    Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin (n - s))) (badEvent s n)]
  rw [Finset.sum_congr rfl fun J _ ↦ by rw [card_inf_badEvent hs hn J]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin (n - s))).powerset)
    (t := Finset.range (n - s + 1)) (g := Finset.card)
    (fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ J)))
    (fun J ↦ (-1 : ℤ) ^ J.card * ((n - J.card).factorial : ℤ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((Finset.univ : Finset (Fin (n - s))).powerset.filter fun J ↦ J.card = j) =
      (Finset.univ : Finset (Fin (n - s))).powersetCard j by
        ext J; simp [Finset.mem_powersetCard]]
  rw [Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_powersetCard.mp hJ).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ### Literal corollary counterexample and repaired recurrence (`main.tex:131-134`) -/

/-- Counterexample showing that the literal Navarrete corollary recurrence fails when `n ≤ s`
(specifically at `s = 2, n = 2`, where LHS is `2` and RHS is `0`). -/
theorem navarrete_corollary_counterexample :
    (countAvoidDiff 1 2 2 : ℤ) ≠
      (2 - 1 : ℤ) * countAvoidDiff 1 2 1 + ((2 : ℤ) - 2 - 1) * countAvoidDiff 1 2 0 := by
  rw [countAvoidDiff_of_le_s (r := 1) (s := 2) (n := 2) le_rfl,
    countAvoidDiff_of_le_s (r := 1) (s := 2) (n := 1) (by omega),
    countAvoidDiff_of_le_s (r := 1) (s := 2) (n := 0) (by omega)]
  norm_num

private theorem navSum_rec (k n : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    navSum (k + 1) n = (n - 1 : ℤ) * navSum k (n - 1) + (k : ℤ) * navSum (k - 1) (n - 2) := by
  dsimp [navSum]
  have hpas : ∑ j ∈ Finset.range (k + 1), navTerm (k + 1) n (j + 1) =
      ∑ j ∈ Finset.range (k + 1), navTerm k n (j + 1) -
        ∑ j ∈ Finset.range (k + 1), navTerm k (n - 1) j := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [navTerm]
    have hch := Nat.choose_succ_succ k j; rw [Nat.succ_eq_add_one] at hch
    rw [show n - (j + 1) = n - 1 - j by omega, hch, pow_succ]; push_cast; ring
  have hdrop : ∑ j ∈ Finset.range (k + 1 + 1), navTerm k n j =
      ∑ j ∈ Finset.range (k + 1), navTerm k n j := by
    rw [Finset.sum_range_succ]; simp [navTerm]
  have hcomb : ∑ j ∈ Finset.range (k + 1), navTerm k n j -
      ∑ j ∈ Finset.range (k + 1), navTerm k (n - 1) j =
      ((n : ℤ) - 1) * ∑ j ∈ Finset.range (k + 1), navTerm k (n - 1) j -
        ∑ j ∈ Finset.range (k + 1), (j : ℤ) * navTerm k (n - 1) j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    dsimp only [navTerm]
    have hfac : ((n - j).factorial : ℤ) = ((n : ℤ) - j) * ((n - 1 - j).factorial : ℤ) := by
      rw [show n - j = (n - 1 - j) + 1 by omega, Nat.factorial_succ]; push_cast
      rw [show ((n - 1 - j : ℕ) : ℤ) + 1 = (n : ℤ) - j by omega]
    rw [hfac]; ring
  have hj_shift : - ∑ j ∈ Finset.range (k + 1), (j : ℤ) * navTerm k (n - 1) j =
      (k : ℤ) * ∑ j ∈ Finset.range (k - 1 + 1), navTerm (k - 1) (n - 2) j := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum,
      show k - 1 + 1 = k by omega, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch := Nat.add_one_mul_choose_eq (k - 1) j; rw [show k - 1 + 1 = k by omega] at hch
    have hchz : (k : ℤ) * (Nat.choose (k - 1) j : ℤ) =
        ((j + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) hch; push_cast at this ⊢; linarith
    dsimp only [navTerm]
    rw [show n - 2 - j = n - 1 - (j + 1) by omega, pow_succ]
    rw [show -(((j + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ j * (-1 : ℤ) * (Nat.choose k (j + 1) : ℤ) *
        ((n - 1 - (j + 1)).factorial : ℤ))) = (-1 : ℤ) ^ j * (((j + 1 : ℕ) : ℤ) *
        (Nat.choose k (j + 1) : ℤ)) * ((n - 1 - (j + 1)).factorial : ℤ) by ring, ← hchz]
    ring
  have h01 : navTerm (k + 1) n 0 = (n.factorial : ℤ) := by simp [navTerm]
  have h02 : navTerm k n 0 = (n.factorial : ℤ) := by simp [navTerm]
  have h1 := Finset.sum_range_succ' (navTerm (k + 1) n) (k + 1)
  have h2 := Finset.sum_range_succ' (navTerm k n) (k + 1)
  rw [h01] at h1; rw [h02] at h2; linarith

/-- Repaired Navarrete recurrence: for `1 ≤ s` and `s + 1 ≤ n` (in particular for `n ≥ 2` when
`s = 1`), `a_{1,s}(n) = (n - 1) a_{1,s}(n - 1) + (n - s - 1) a_{1,s}(n - 2)`. -/
theorem navarrete_corollary_repaired (s n : ℕ) (hs : 1 ≤ s)
    (hn : s + 1 ≤ n ∨ (s = 1 ∧ 2 ≤ n)) :
    (countAvoidDiff 1 s n : ℤ) =
      (n - 1 : ℤ) * countAvoidDiff 1 s (n - 1) +
        ((n : ℤ) - s - 1) * countAvoidDiff 1 s (n - 2) := by
  have hsn : s + 1 ≤ n := by rcases hn with h | ⟨rfl, h⟩ <;> omega
  rcases Nat.eq_or_lt_of_le hsn with rfl | hgt
  · have hform := navarrete_formula s (s + 1) hs (by omega)
    rw [show s + 1 - s + 1 = 2 by omega, show s + 1 - s = 1 by omega] at hform
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.cast_one, mul_one,
      one_mul, neg_one_mul] at hform
    have ha1 : countAvoidDiff 1 s (s + 1 - 1) = s.factorial := by
      simpa [Nat.add_sub_cancel] using countAvoidDiff_of_le_s (r := 1) (s := s) (n := s) le_rfl
    have ha0 : countAvoidDiff 1 s (s + 1 - 2) = (s - 1).factorial :=
      countAvoidDiff_of_le_s (r := 1) (s := s) (n := s + 1 - 2) (by omega)
    rw [hform, ha1, ha0]; push_cast [Nat.factorial_succ]; ring
  · set k := n - s - 1
    have hfn : (countAvoidDiff 1 s n : ℤ) = navSum (k + 1) n := by
      rw [navarrete_formula s n hs (by omega), show n - s = k + 1 by omega]; rfl
    have hfn1 : (countAvoidDiff 1 s (n - 1) : ℤ) = navSum k (n - 1) := by
      rw [navarrete_formula s (n - 1) hs (by omega), show n - 1 - s = k by omega]; rfl
    have hfn2 : (countAvoidDiff 1 s (n - 2) : ℤ) = navSum (k - 1) (n - 2) := by
      rw [navarrete_formula s (n - 2) hs (by omega), show n - 2 - s = k - 1 by omega]; rfl
    rw [hfn, hfn1, hfn2, show (n : ℤ) - s - 1 = (k : ℤ) by omega]
    exact navSum_rec k n (by omega) (by omega)

end Papers.arxiv_2211_02550
