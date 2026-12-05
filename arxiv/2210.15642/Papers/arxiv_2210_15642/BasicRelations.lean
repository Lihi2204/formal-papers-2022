module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.Logic
public import Papers.arxiv_2210_15642.WordCombinatorics

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Basic `Σ₁`-definable relations over the subword ordering

This module proves the unconditional `Σ₁`-definability of the basic word relations from
Halfon–Schnoebelen–Zetzsche (2017) using only short constants of length `≤ 5` (`basicConsts A`):
subalphabet membership, unary successor, letter counting `|u|_a = |v|_b`, linear count equations,
projections `π_B`, single-letter and constant-word concatenation, unary addition and
multiplication (for `|A| ≥ 2`), and general concatenation `w = uv` (for `|A| ≥ 3`).

## Main definitions

* `Papers.arxiv_2210_15642.basicConsts`: `{w : List A | w.length ≤ 5}`.

## Main results

* `sigma1_subalphabet`, `sigma1_succ_unary`, `sigma1_count_eq_unary`, `sigma1_add_unary`,
  `sigma1_mult_unary`: unary arithmetic and counting over `basicConsts A` for `|A| ≥ 2`.
* `sigma1_count_eq`, `sigma1_proj_eq`, `sigma1_append_letter`, `sigma1_prepend_letter`,
  `sigma1_append_const`, `sigma1_prepend_const`, `sigma1_commute_const`,
  `sigma1_count_even`, `sigma1_linear_count_eq`: general word relations for `|A| ≥ 2`.
* `sigma1_concat`: general concatenation `w = u ++ v` over `basicConsts A` for `|A| ≥ 3`.
-/

public section

namespace Papers.arxiv_2210_15642

section BasicSigma1

variable {A : Type*}

private theorem snoc_val_zero {n : ℕ} (v : Fin (n + 1) → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 0 = v 0 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 0

private theorem snoc_val_one {n : ℕ} (v : Fin (n + 2) → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 1 = v 1 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 1

private theorem snoc_val_last1 (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 1 = w :=
  Fin.snoc_last (α := fun _ => List A) w v

private theorem snoc_val_last2 (v : Fin 2 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 2 = w :=
  Fin.snoc_last (α := fun _ => List A) w v

/-- The set of short constants (length `≤ 5`) sufficient to `Σ₁`-define all basic relations
(letter counting, projections, unary addition/multiplication, and concatenation). -/
def basicConsts (A : Type*) : Set (List A) :=
  { w | w.length ≤ 5 }

theorem mem_basicConsts_iff {w : List A} : w ∈ basicConsts A ↔ w.length ≤ 5 := Iff.rfl

/-- Membership in a subalphabet `B*` is QF-definable over `basicConsts A`. -/
theorem qf_subalphabet [Finite A] (B : Set A) :
    QFDefinableWith (basicConsts A) (fun v : Fin 1 → List A => v 0 ∈ Subalphabet B) := by
  classical
  have := Fintype.ofFinite A
  have hfin : SigmaDefinableWith (basicConsts A) 0
      (fun v : Fin 1 → List A => ∀ c ∈ (Finset.univ.filter fun x : A => x ∉ B),
        ¬ [c].Sublist (v 0)) := by
    refine SigmaDefinableWith.finset_all _ fun c _ => ?_
    exact SigmaDefinableWith.not_const_sublist_var ⟨[c], by simp [basicConsts]⟩ 0
  refine (hfin.of_iff fun v => ?_).toQF_zero
  rw [mem_subalphabet_iff_not_sublist]
  simp

theorem sigma1_subalphabet [Finite A] (B : Set A) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 1 → List A => v 0 ∈ Subalphabet B) :=
  (qf_subalphabet B).toSigma 1

/-- Unary successor on `a*`: `x ∈ a* ∧ y = x ++ [a]` is `Σ₁`-definable over `basicConsts A`
whenever `a ≠ b`. -/
theorem sigma1_succ_unary [Finite A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 0 ∈ Subalphabet ({a} : Set A) ∧ v 1 = v 0 ++ [a]) := by
  classical
  have hMain : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 4 → List A =>
        (v 2 ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist (v 2) ∧
          ¬ [b, b].Sublist (v 2) ∧ ¬ [b, a].Sublist (v 2)) ∧
        (v 3 ∈ Subalphabet ({a, b} : Set A) ∧ [b, a, a, a].Sublist (v 3) ∧
          ¬ [b, b].Sublist (v 3) ∧ ¬ [b, a, a, a, a].Sublist (v 3)) ∧
        (v 1).Sublist (v 3) ∧ ¬ (v 2).Sublist (v 3) ∧ ¬ (v 0).Sublist (v 2)) := by
    have h1 := ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 4) ![2])
      |>.and (SigmaDefinableWith.const_sublist_var ⟨[b], by simp [basicConsts]⟩ 2)
      |>.and (SigmaDefinableWith.not_const_sublist_var ⟨[b, b], by simp [basicConsts]⟩ 2)
      |>.and (SigmaDefinableWith.not_const_sublist_var ⟨[b, a], by simp [basicConsts]⟩ 2)
    have h2 := ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 4) ![3])
      |>.and (SigmaDefinableWith.const_sublist_var ⟨[b, a, a, a], by simp [basicConsts]⟩ 3)
      |>.and (SigmaDefinableWith.not_const_sublist_var ⟨[b, b], by simp [basicConsts]⟩ 3)
      |>.and (SigmaDefinableWith.not_const_sublist_var ⟨[b, a, a, a, a], by simp [basicConsts]⟩ 3)
    have h3 := (SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (1 : Fin 4) 3)
      |>.and (SigmaDefinableWith.var_not_sublist 2 3)
      |>.and (SigmaDefinableWith.var_not_sublist 0 2)
    exact (h1.and (h2.and h3)).of_iff fun v => by simp [and_assoc]
  have hEx : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        ∃ u t : List A,
          (u ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist u ∧
            ¬ [b, b].Sublist u ∧ ¬ [b, a].Sublist u) ∧
          (t ∈ Subalphabet ({a, b} : Set A) ∧ [b, a, a, a].Sublist t ∧
            ¬ [b, b].Sublist t ∧ ¬ [b, a, a, a, a].Sublist t) ∧
          (v 1).Sublist t ∧ ¬ u.Sublist t ∧ ¬ (v 0).Sublist u) := by
    refine hMain.exists_last.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨u, t, h⟩; exact ⟨u, t, by simpa [Fin.snoc] using h⟩
    · rintro ⟨u, t, h⟩; exact ⟨u, t, by simpa [Fin.snoc] using h⟩
  have hBase0 : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 0 = [] ∧ v 1 = [a]) :=
    (SigmaDefinableWith.var_eq_const 0 ⟨[], by simp [basicConsts]⟩).and
      (SigmaDefinableWith.var_eq_const 1 ⟨[a], by simp [basicConsts]⟩)
  have hBase1 : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 0 = [a] ∧ v 1 = [a, a]) :=
    (SigmaDefinableWith.var_eq_const 0 ⟨[a], by simp [basicConsts]⟩).and
      (SigmaDefinableWith.var_eq_const 1 ⟨[a, a], by simp [basicConsts]⟩)
  have hHead :=
    ((sigma1_subalphabet ({a} : Set A)).comp (k := 2) ![0])
      |>.and ((sigma1_subalphabet ({a} : Set A)).comp (k := 2) ![1])
      |>.and (SigmaDefinableWith.var_sublist 0 1)
      |>.and (SigmaDefinableWith.var_ne 0 1)
      |>.and (hBase0.or (hBase1.or hEx))
  refine hHead.of_iff fun v => ?_
  constructor
  · rintro ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hne⟩, hcases⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue] at hx hy
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 0)).mp hx
    obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 1)).mp hy
    refine ⟨hx, ?_⟩
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨u, t, hu, ht, hyt, hut, hxu⟩
    · simp [h0, h1]
    · simp [h0, h1]
    · obtain ⟨p, rfl⟩ := (a_star_b_iff hab u).mp hu
      obtain ⟨q, rfl⟩ := (a_star_b_a3_iff hab t).mp ht
      have hnm : n < m := by
        rw [hn, hm, replicate_sublist_iff, List.count_replicate_self] at hxy
        refine lt_of_le_of_ne hxy fun heq => hne (by rw [hn, hm, heq])
      have hmq : m ≤ q + 3 := by
        rw [hm, replicate_sublist_iff] at hyt
        have hcnt : (List.replicate q a ++ [b] ++ List.replicate 3 a).count a = q + 3 := by
          simp [List.count_append, Ne.symm hab]
        omega
      have hqp : q < p := by
        rw [sublist_a_star_b_a_star_left hab] at hut; omega
      have hpn : p < n := by
        rw [hn, replicate_sublist_iff] at hxu
        have hcnt : (List.replicate p a ++ [b]).count a = p := by
          simp [List.count_append, Ne.symm hab]
        omega
      have hm_eq : m = n + 1 := by omega
      rw [hm, hn, hm_eq, List.replicate_succ']
  · rintro ⟨hx, hvy⟩
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 0)).mp hx
    have hy : v 1 ∈ Subalphabet ({a} : Set A) := by
      rw [hvy, hn, ← List.replicate_succ']
      exact (mem_star_singleton_iff a _).mpr ⟨n + 1, rfl⟩
    have hxy : (v 0).Sublist (v 1) := by rw [hvy]; exact List.sublist_append_left _ _
    have hne : v 0 ≠ v 1 := fun h => by
      have := congrArg List.length h; rw [hvy] at this; simp at this
    refine ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hne⟩, ?_⟩
    rcases n with _ | _ | n
    · exact Or.inl ⟨hn, by rw [hvy, hn]; rfl⟩
    · exact Or.inr (Or.inl ⟨hn, by rw [hvy, hn]; rfl⟩)
    · refine Or.inr (Or.inr ⟨List.replicate (n + 1) a ++ [b],
        List.replicate n a ++ [b] ++ List.replicate 3 a,
        (a_star_b_iff hab _).mpr ⟨n + 1, rfl⟩,
        (a_star_b_a3_iff hab _).mpr ⟨n, rfl⟩, ?_, ?_, ?_⟩)
      · rw [hvy, hn, ← List.replicate_succ', replicate_sublist_iff]
        simp [List.count_append, Ne.symm hab]
      · rw [sublist_a_star_b_a_star_left hab]; omega
      · rw [hn, replicate_sublist_iff]
        simp [List.count_append, Ne.symm hab]

/-- Unary count equality: `x ∈ a* ∧ |w|_a = |x|` is `Σ₁`-definable over `basicConsts A`
whenever `a ≠ b`. -/
theorem sigma1_count_eq_unary [Finite A] [DecidableEq A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        v 1 ∈ Subalphabet ({a} : Set A) ∧ (v 0).count a = (v 1).length) := by
  have hBody : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        (v 1 ∈ Subalphabet ({a} : Set A) ∧ v 2 = v 1 ++ [a]) ∧
        (v 1).Sublist (v 0) ∧ ¬ (v 2).Sublist (v 0)) :=
    ((sigma1_succ_unary hab).comp (k := 3) ![1, 2]).and
      ((SigmaDefinableWith.var_sublist 1 0).and (SigmaDefinableWith.var_not_sublist 2 0))
  refine hBody.exists_last.of_iff fun v => ?_
  constructor
  · rintro ⟨x', ⟨hx, hx'⟩, hle, hgt⟩
    simp only [snoc_val_zero, snoc_val_one, snoc_val_last2] at hx hx' hle hgt
    subst x'
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 1)).mp hx
    refine ⟨hx, ?_⟩
    rw [hn] at hle hgt ⊢
    rw [replicate_sublist_iff] at hle
    rw [← List.replicate_succ', replicate_sublist_iff] at hgt
    simp only [List.length_replicate]
    omega
  · rintro ⟨hx, hcnt⟩
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 1)).mp hx
    let w := v 1 ++ [a]
    refine ⟨w, ?_⟩
    rw [snoc_val_zero, snoc_val_one, snoc_val_last2]
    refine ⟨⟨hx, rfl⟩, ?_, ?_⟩
    · rw [hn, replicate_sublist_iff]
      simp only [hn, List.length_replicate] at hcnt; omega
    · rw [show w = v 1 ++ [a] from rfl, hn, ← List.replicate_succ', replicate_sublist_iff]
      simp only [hn, List.length_replicate] at hcnt; omega

/-- Unary addition on `a*`: `x, y, z ∈ a* ∧ |z| = |x| + |y|` is `Σ₁`-definable over
`basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_add_unary [Finite A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 3 → List A =>
        v 0 ∈ Subalphabet ({a} : Set A) ∧ v 1 ∈ Subalphabet ({a} : Set A) ∧
        v 2 ∈ Subalphabet ({a} : Set A) ∧ (v 2).length = (v 0).length + (v 1).length) := by
  classical
  have hAstarB : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        v 0 ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist (v 0) ∧
        ¬ [b, b].Sublist (v 0) ∧ ¬ [b, a].Sublist (v 0)) :=
    ((sigma1_subalphabet ({a, b} : Set A)).and
      (SigmaDefinableWith.const_sublist_var ⟨[b], by simp [basicConsts]⟩ 0)).and
      ((SigmaDefinableWith.not_const_sublist_var ⟨[b, b], by simp [basicConsts]⟩ 0).and
        (SigmaDefinableWith.not_const_sublist_var ⟨[b, a], by simp [basicConsts]⟩ 0))
    |>.of_iff fun _ => by tauto
  have hBAstar : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        v 0 ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist (v 0) ∧
        ¬ [b, b].Sublist (v 0) ∧ ¬ [a, b].Sublist (v 0)) :=
    ((sigma1_subalphabet ({a, b} : Set A)).and
      (SigmaDefinableWith.const_sublist_var ⟨[b], by simp [basicConsts]⟩ 0)).and
      ((SigmaDefinableWith.not_const_sublist_var ⟨[b, b], by simp [basicConsts]⟩ 0).and
        (SigmaDefinableWith.not_const_sublist_var ⟨[a, b], by simp [basicConsts]⟩ 0))
    |>.of_iff fun _ => by tauto
  have hAstarBAstar : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        v 0 ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist (v 0) ∧ ¬ [b, b].Sublist (v 0)) :=
    ((sigma1_subalphabet ({a, b} : Set A)).and
      (SigmaDefinableWith.const_sublist_var ⟨[b], by simp [basicConsts]⟩ 0)).and
      (SigmaDefinableWith.not_const_sublist_var ⟨[b, b], by simp [basicConsts]⟩ 0)
    |>.of_iff fun _ => by tauto
  have hBAstar_iff : ∀ s : List A,
      (s ∈ Subalphabet ({a, b} : Set A) ∧ [b].Sublist s ∧ ¬ [b, b].Sublist s ∧
        ¬ [a, b].Sublist s) ↔ ∃ q, s = [b] ++ List.replicate q a := by
    intro s
    have h := a_star_b_iff hab s.reverse
    have hb1 : [b].Sublist s.reverse ↔ [b].Sublist s := by simp
    have hb2 : [b, b].Sublist s.reverse ↔ [b, b].Sublist s := by
      simpa using (List.reverse_sublist (l₁ := [b, b]) (l₂ := s))
    have hba : [b, a].Sublist s.reverse ↔ [a, b].Sublist s := by
      simpa using (List.reverse_sublist (l₁ := [a, b]) (l₂ := s))
    rw [reverse_mem_subalphabet, hb1, hb2, hba] at h
    rw [h]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, by have := congrArg List.reverse hq; simpa [List.reverse_append] using this⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q, by simp⟩
  let c0 := hAstarBAstar.comp (k := 10) ![3]
  let c1 := (hAstarB.comp (k := 10) ![4]).and (hAstarB.comp (k := 10) ![5])
  let c2 := (hBAstar.comp (k := 10) ![6]).and (hBAstar.comp (k := 10) ![7])
  let c3 := ((sigma1_succ_unary hab).comp (k := 10) ![0, 8]).and
    ((sigma1_succ_unary hab).comp (k := 10) ![1, 9])
  let c4 := ((sigma1_count_eq_unary hab).comp (k := 10) ![3, 2]).and
    (((sigma1_count_eq_unary hab).comp (k := 10) ![4, 0]).and
      ((sigma1_count_eq_unary hab).comp (k := 10) ![5, 8]))
  let c5 := ((sigma1_count_eq_unary hab).comp (k := 10) ![6, 1]).and
    ((sigma1_count_eq_unary hab).comp (k := 10) ![7, 9])
  let c6 := ((SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (4 : Fin 10) 3).and
      (SigmaDefinableWith.var_not_sublist 5 3)).and
    ((SigmaDefinableWith.var_sublist 6 3).and (SigmaDefinableWith.var_not_sublist 7 3))
  have hAll := c0.and (c1.and (c2.and (c3.and (c4.and (c5.and c6)))))
  refine hAll.exists_append (k := 3) (m := 7) |>.of_iff fun v => ?_
  constructor
  · rintro ⟨u, hw, ⟨hu4, hu5⟩, ⟨hs6, hs7⟩, ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩,
      ⟨⟨hz, hwc⟩, ⟨_, hu4c⟩, ⟨_, hu5c⟩⟩, ⟨⟨_, hs6c⟩, ⟨_, hs7c⟩⟩, ⟨hu4w, hu5w⟩, ⟨hs6w, hs7w⟩⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
    rw [show Fin.append v u 0 = v 0 from Fin.append_left v u 0,
      show Fin.append v u 1 = v 1 from Fin.append_left v u 1,
      show Fin.append v u 2 = v 2 from Fin.append_left v u 2,
      show Fin.append v u 3 = u 0 from Fin.append_right v u 0,
      show Fin.append v u 4 = u 1 from Fin.append_right v u 1,
      show Fin.append v u 5 = u 2 from Fin.append_right v u 2,
      show Fin.append v u 6 = u 3 from Fin.append_right v u 3,
      show Fin.append v u 7 = u 4 from Fin.append_right v u 4,
      show Fin.append v u 8 = u 5 from Fin.append_right v u 5,
      show Fin.append v u 9 = u 6 from Fin.append_right v u 6] at *
    refine ⟨hx, hy, hz, ?_⟩
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 0)).mp hx
    obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 1)).mp hy
    obtain ⟨r, hr⟩ := (mem_star_singleton_iff a (v 2)).mp hz
    obtain ⟨p, q, hwpq⟩ := (a_star_b_a_star_iff hab _).mp hw
    obtain ⟨p4, hp4⟩ := (a_star_b_iff hab _).mp hu4
    obtain ⟨p5, hp5⟩ := (a_star_b_iff hab _).mp hu5
    obtain ⟨q6, hq6⟩ := (hBAstar_iff _).mp hs6
    obtain ⟨q7, hq7⟩ := (hBAstar_iff _).mp hs7
    have hp4_eq : p4 = n := by
      rw [hp4, hn] at hu4c; simpa [List.count_append, Ne.symm hab] using hu4c
    have hp5_eq : p5 = n + 1 := by
      rw [hp5, hx', hn] at hu5c; simpa [List.count_append, Ne.symm hab] using hu5c
    have hq6_eq : q6 = m := by
      rw [hq6, hm] at hs6c; simpa [Ne.symm hab] using hs6c
    have hq7_eq : q7 = m + 1 := by
      rw [hq7, hy', hm] at hs7c; simpa [Ne.symm hab] using hs7c
    have hpn : p = n := by
      rw [hp4, hp4_eq, hwpq, sublist_a_star_b_a_star_left hab] at hu4w
      rw [hp5, hp5_eq, hwpq, sublist_a_star_b_a_star_left hab] at hu5w
      omega
    have hqm : q = m := by
      rw [hq6, hq6_eq, hwpq, sublist_a_star_b_a_star_right hab] at hs6w
      rw [hq7, hq7_eq, hwpq, sublist_a_star_b_a_star_right hab] at hs7w
      omega
    rw [hwpq, hr] at hwc
    simp only [List.count_append, List.count_replicate_self, List.count_singleton, beq_iff_eq,
      Ne.symm hab, ↓reduceIte, Nat.add_zero, List.length_replicate] at hwc
    rw [hn, hm, hr]; simp only [List.length_replicate]; omega
  · rintro ⟨hx, hy, hz, hlen⟩
    obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 0)).mp hx
    obtain ⟨m, hm⟩ := (mem_star_singleton_iff a (v 1)).mp hy
    obtain ⟨r, hr⟩ := (mem_star_singleton_iff a (v 2)).mp hz
    have hreq : r = n + m := by rw [hn, hm, hr] at hlen; simpa using hlen
    let w := List.replicate n a ++ [b] ++ List.replicate m a
    let u4 := List.replicate n a ++ [b]
    let u5 := List.replicate (n + 1) a ++ [b]
    let s6 := [b] ++ List.replicate m a
    let s7 := [b] ++ List.replicate (m + 1) a
    let x' := List.replicate (n + 1) a
    let y' := List.replicate (m + 1) a
    let u : Fin 7 → List A := ![w, u4, u5, s6, s7, x', y']
    refine ⟨u, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show Fin.append v u 0 = v 0 from Fin.append_left v u 0,
      show Fin.append v u 1 = v 1 from Fin.append_left v u 1,
      show Fin.append v u 2 = v 2 from Fin.append_left v u 2,
      show Fin.append v u 3 = w from Fin.append_right v u 0,
      show Fin.append v u 4 = u4 from Fin.append_right v u 1,
      show Fin.append v u 5 = u5 from Fin.append_right v u 2,
      show Fin.append v u 6 = s6 from Fin.append_right v u 3,
      show Fin.append v u 7 = s7 from Fin.append_right v u 4,
      show Fin.append v u 8 = x' from Fin.append_right v u 5,
      show Fin.append v u 9 = y' from Fin.append_right v u 6]
    refine ⟨(a_star_b_a_star_iff hab w).mpr ⟨n, m, rfl⟩,
      ⟨(a_star_b_iff hab u4).mpr ⟨n, rfl⟩, (a_star_b_iff hab u5).mpr ⟨n + 1, rfl⟩⟩,
      ⟨(hBAstar_iff s6).mpr ⟨m, rfl⟩, (hBAstar_iff s7).mpr ⟨m + 1, rfl⟩⟩,
      ⟨⟨hx, by simp [x', hn, List.replicate_succ']⟩, ⟨hy, by simp [y', hm, List.replicate_succ']⟩⟩,
      ⟨⟨hz, by simp [w, hr, hreq, List.count_append, Ne.symm hab]⟩,
       ⟨hx, by simp [u4, hn, List.count_append, Ne.symm hab]⟩,
       ⟨(mem_star_singleton_iff a x').mpr ⟨n + 1, rfl⟩,
        by simp [u5, x', List.count_append, Ne.symm hab]⟩⟩,
      ⟨⟨hy, by simp [s6, hm, Ne.symm hab]⟩,
       ⟨(mem_star_singleton_iff a y').mpr ⟨m + 1, rfl⟩,
        by simp [s7, y', Ne.symm hab]⟩⟩,
      ⟨(sublist_a_star_b_a_star_left hab n n m).mpr le_rfl,
       by rw [sublist_a_star_b_a_star_left hab]; omega⟩,
      ⟨(sublist_a_star_b_a_star_right hab n m m).mpr le_rfl,
       by rw [sublist_a_star_b_a_star_right hab]; omega⟩⟩

/-- Binary single-letter append `u, w ∈ {a, b}* ∧ w = u ++ [a]` is `Σ₁`-definable over
`basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_append_letter_bin [Finite A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        v 0 ∈ Subalphabet ({a, b} : Set A) ∧ v 1 ∈ Subalphabet ({a, b} : Set A) ∧
        v 1 = v 0 ++ [a]) := by
  classical
  have hBA : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [a, b].Sublist (v 0)) :=
    (sigma1_subalphabet ({a, b} : Set A)).and
      (SigmaDefinableWith.not_const_sublist_var ⟨[a, b], by simp [basicConsts]⟩ 0)
  let c0 := ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 9) ![0]).and
    ((sigma1_subalphabet ({a, b} : Set A)).comp (k := 9) ![1])
  let c1 := (SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (0 : Fin 9) 1).and
    (((sigma1_count_eq_unary hab).comp (k := 9) ![0, 2]).and
      (((sigma1_succ_unary hab).comp (k := 9) ![2, 3]).and
        ((sigma1_count_eq_unary hab).comp (k := 9) ![1, 3])))
  let c2 := ((sigma1_count_eq_unary hab.symm).comp (k := 9) ![0, 4]).and
    ((sigma1_count_eq_unary hab.symm).comp (k := 9) ![1, 4])
  let c3 := ((sigma1_succ_unary hab).comp (k := 9) ![5, 6]).and
    ((hBA.comp (k := 9) ![7]).and (hBA.comp (k := 9) ![8]))
  let c4 := (((sigma1_count_eq_unary hab.symm).comp (k := 9) ![7, 4]).and
      ((sigma1_count_eq_unary hab).comp (k := 9) ![7, 5])).and
    (((sigma1_count_eq_unary hab.symm).comp (k := 9) ![8, 4]).and
      ((sigma1_count_eq_unary hab).comp (k := 9) ![8, 6]))
  let c5 := ((SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (7 : Fin 9) 0).and
      (SigmaDefinableWith.var_not_sublist 8 0)).and
    (SigmaDefinableWith.var_sublist 8 1)
  have hAll := c0.and (c1.and (c2.and (c3.and (c4.and c5))))
  refine hAll.exists_append (k := 2) (m := 7) |>.of_iff fun v => ?_
  constructor
  · rintro ⟨z, ⟨hu, hw⟩, ⟨huw, ⟨_, huc_a⟩, ⟨⟨_, hna'⟩, ⟨_, hwc_a⟩⟩⟩,
      ⟨⟨_, huc_b⟩, ⟨_, hwc_b⟩⟩, ⟨⟨hr_a, hr'⟩, ⟨ht_ba, ht'_ba⟩⟩,
      ⟨⟨⟨_, ht_b⟩, ⟨_, ht_a⟩⟩, ⟨⟨_, ht'_b⟩, ⟨_, ht'_a⟩⟩⟩, ⟨⟨htu, ht'u⟩, ht'w⟩⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
      show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
      show Fin.append v z 3 = z 1 from Fin.append_right v z 1,
      show Fin.append v z 4 = z 2 from Fin.append_right v z 2,
      show Fin.append v z 5 = z 3 from Fin.append_right v z 3,
      show Fin.append v z 6 = z 4 from Fin.append_right v z 4,
      show Fin.append v z 7 = z 5 from Fin.append_right v z 5,
      show Fin.append v z 8 = z 6 from Fin.append_right v z 6] at *
    refine ⟨hu, hw, ?_⟩
    obtain ⟨m, r, ht_eq⟩ := (subalphabet_pair_no_ba_iff hab.symm _).mp
      ⟨by simpa [Set.pair_comm] using ht_ba.1, ht_ba.2⟩
    obtain ⟨m', r', ht'_eq⟩ := (subalphabet_pair_no_ba_iff hab.symm _).mp
      ⟨by simpa [Set.pair_comm] using ht'_ba.1, ht'_ba.2⟩
    have hm_eq : m = (v 0).count b := by
      rw [ht_eq] at ht_b; simp [List.count_append, List.count_replicate, hab] at ht_b; omega
    have hm'_eq : m' = (v 0).count b := by
      rw [ht'_eq] at ht'_b; simp [List.count_append, List.count_replicate, hab] at ht'_b; omega
    have hr'_eq : r' = r + 1 := by
      rw [ht_eq] at ht_a; rw [ht'_eq, hr'] at ht'_a
      simp [List.count_append, List.count_replicate, Ne.symm hab] at ht_a ht'_a; omega
    have hwa : (v 1).count a = (v 0).count a + 1 := by rw [hna'] at hwc_a; simp at hwc_a; omega
    have hwb : (v 1).count b = (v 0).count b := by omega
    rw [ht_eq, hm_eq] at htu
    rw [ht'_eq, hm'_eq, hr'_eq] at ht'u ht'w
    obtain ⟨pu, hpu, hpu_b⟩ := (replicate_b_a_sublist_iff_suffix hab hu rfl).mp htu
    obtain ⟨pw, hpw, hpw_b⟩ := (replicate_b_a_sublist_iff_suffix hab hw hwb).mp ht'w
    have hpu_not_a : ∀ p₀, pu ≠ p₀ ++ [a] := by
      rintro p₀ rfl
      apply ht'u
      rw [replicate_b_a_sublist_iff_suffix hab hu rfl]
      refine ⟨p₀, ?_, ?_⟩
      · rw [hpu, List.append_assoc, List.singleton_append, ← List.replicate_succ]
      · simpa [List.count_append, hab] using hpu_b
    have hpu_sub_pw : pu.Sublist pw := by
      rcases pu.eq_nil_or_concat with rfl | ⟨p₀, c, hpc⟩
      · exact List.nil_sublist _
      · rw [List.concat_eq_append] at hpc
        subst hpc
        have hcb : c = b := by
          rcases mem_subalphabet_iff.mp hu c (by rw [hpu]; simp) with hca | hcb
          · subst c; exact absurd rfl (hpu_not_a p₀)
          · exact hcb
        subst c
        have hsub_left : (p₀ ++ [b]).Sublist (pw ++ List.replicate (r + 1) a) :=
          (List.sublist_append_left _ _).trans (by rwa [← hpu, ← hpw])
        have hno_b : b ∉ List.replicate (r + 1) a := fun hx =>
          hab (List.mem_replicate.mp hx).2.symm
        exact sublist_append_left_of_not_mem_right hno_b hsub_left
    have hlu := congrArg List.length hpu
    have hlw := congrArg List.length hpw
    have hlen_u := length_eq_count_add_count_pair hab hu
    have hlen_w := length_eq_count_add_count_pair hab hw
    simp only [List.length_append, List.length_replicate] at hlu hlw
    have hpuw : pu = pw := hpu_sub_pw.eq_of_length (by omega)
    rw [hpw, ← hpuw, List.replicate_succ', ← List.append_assoc, ← hpu]
  · rintro ⟨hu, hw, hvw⟩
    have hex_split : ∀ u : List A, u ∈ Subalphabet ({a, b} : Set A) →
        ∃ (pu : List A) (r : ℕ), u = pu ++ List.replicate r a ∧
          pu.count b = u.count b ∧ (∀ p₀, pu ≠ p₀ ++ [a]) := by
      intro u hu'
      induction u using List.reverseRecOn with
      | nil => exact ⟨[], 0, rfl, rfl, fun p₀ h => by simp at h⟩
      | append_singleton l x ih =>
        have hl : l ∈ Subalphabet ({a, b} : Set A) := (append_mem_subalphabet.mp hu').1
        have hx_mem : x ∈ ({a, b} : Set A) :=
          singleton_mem_subalphabet.mp (append_mem_subalphabet.mp hu').2
        rcases hx_mem with hxa | hxb
        · subst x
          obtain ⟨pu, r, hpu, hpub, hnoa⟩ := ih hl
          refine ⟨pu, r + 1, by rw [hpu, List.append_assoc, List.replicate_succ'], ?_, hnoa⟩
          simp [List.count_append, hpub, hab]
        · subst x
          refine ⟨l ++ [b], 0, by simp, rfl, fun p₀ heq => ?_⟩
          have hrev := congrArg List.reverse heq
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.cons.injEq] at hrev
          exact hab hrev.1.symm
    obtain ⟨pu, r, hpu, hpub, hnoa⟩ := hex_split (v 0) hu
    let na := List.replicate ((v 0).count a) a
    let na' := List.replicate ((v 0).count a + 1) a
    let nb := List.replicate ((v 0).count b) b
    let ra := List.replicate r a
    let ra' := List.replicate (r + 1) a
    let t := List.replicate ((v 0).count b) b ++ List.replicate r a
    let t' := List.replicate ((v 0).count b) b ++ List.replicate (r + 1) a
    let z : Fin 7 → List A := ![na, na', nb, ra, ra', t, t']
    refine ⟨z, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
      show Fin.append v z 2 = na from Fin.append_right v z 0,
      show Fin.append v z 3 = na' from Fin.append_right v z 1,
      show Fin.append v z 4 = nb from Fin.append_right v z 2,
      show Fin.append v z 5 = ra from Fin.append_right v z 3,
      show Fin.append v z 6 = ra' from Fin.append_right v z 4,
      show Fin.append v z 7 = t from Fin.append_right v z 5,
      show Fin.append v z 8 = t' from Fin.append_right v z 6]
    have ht_ba : t ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [a, b].Sublist t := by
      have h := (subalphabet_pair_no_ba_iff hab.symm t).mpr ⟨(v 0).count b, r, rfl⟩
      exact ⟨by simpa [Set.pair_comm] using h.1, h.2⟩
    have ht'_ba : t' ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [a, b].Sublist t' := by
      have h := (subalphabet_pair_no_ba_iff hab.symm t').mpr ⟨(v 0).count b, r + 1, rfl⟩
      exact ⟨by simpa [Set.pair_comm] using h.1, h.2⟩
    refine ⟨⟨hu, hw⟩,
      ⟨by rw [hvw]; exact List.sublist_append_left _ _,
       ⟨(mem_star_singleton_iff a na).mpr ⟨_, rfl⟩, by simp [na]⟩,
       ⟨⟨(mem_star_singleton_iff a na).mpr ⟨_, rfl⟩, by simp [na, na', List.replicate_succ']⟩,
        ⟨(mem_star_singleton_iff a na').mpr ⟨_, rfl⟩, by rw [hvw]; simp [na', List.count_append]⟩⟩⟩,
      ⟨⟨(mem_star_singleton_iff b nb).mpr ⟨_, rfl⟩, by simp [nb]⟩,
       ⟨(mem_star_singleton_iff b nb).mpr ⟨_, rfl⟩,
        by rw [hvw]; simp [nb, List.count_append, hab]⟩⟩,
      ⟨⟨(mem_star_singleton_iff a ra).mpr ⟨r, rfl⟩, by simp [ra, ra', List.replicate_succ']⟩,
       ⟨ht_ba, ht'_ba⟩⟩,
      ⟨⟨⟨(mem_star_singleton_iff b nb).mpr ⟨_, rfl⟩,
         by simp [t, nb, List.count_append, List.count_replicate, hab]⟩,
        ⟨(mem_star_singleton_iff a ra).mpr ⟨r, rfl⟩,
         by simp [t, ra, List.count_append, List.count_replicate, Ne.symm hab]⟩⟩,
       ⟨⟨(mem_star_singleton_iff b nb).mpr ⟨_, rfl⟩,
         by simp [t', nb, List.count_append, List.count_replicate, hab]⟩,
        ⟨(mem_star_singleton_iff a ra').mpr ⟨r + 1, rfl⟩,
         by simp [t', ra', List.count_append, List.count_replicate, Ne.symm hab]⟩⟩⟩,
      ⟨⟨(replicate_b_a_sublist_iff_suffix hab hu rfl).mpr ⟨pu, hpu, hpub⟩, ?_⟩, ?_⟩⟩
    · rw [replicate_b_a_sublist_iff_suffix hab hu rfl]
      rintro ⟨p', hp', _⟩
      have heq : pu ++ List.replicate r a = (p' ++ [a]) ++ List.replicate r a := by
        rw [← hpu, hp', List.append_assoc, List.singleton_append, ← List.replicate_succ]
      exact hnoa p' (List.append_cancel_right heq)
    · rw [replicate_b_a_sublist_iff_suffix hab hw (by rw [hvw]; simp [List.count_append, hab])]
      exact ⟨pu, by rw [hvw, hpu, List.append_assoc, ← List.replicate_succ'], hpub⟩

/-- Reversing all arguments preserves `Σ₁`-definability over `basicConsts A`. -/
private theorem sigma1_reverse_args {k : ℕ} {R : (Fin k → List A) → Prop}
    (h : SigmaDefinableWith (basicConsts A) 1 R) :
    SigmaDefinableWith (basicConsts A) 1 (fun v => R (fun i => (v i).reverse)) :=
  SigmaDefinableWith.reverse_args (fun _ hw => by simpa [basicConsts] using hw) h

/-- Binary single-letter prepend `u, w ∈ {a, b}* ∧ w = [a] ++ u` is `Σ₁`-definable over
`basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_prepend_letter_bin [Finite A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        v 0 ∈ Subalphabet ({a, b} : Set A) ∧ v 1 ∈ Subalphabet ({a, b} : Set A) ∧
        v 1 = [a] ++ v 0) := by
  refine (sigma1_reverse_args (sigma1_append_letter_bin hab)).of_iff fun v => ?_
  constructor
  · rintro ⟨h0, h1, heq⟩
    refine ⟨reverse_mem_subalphabet.mp h0, reverse_mem_subalphabet.mp h1, ?_⟩
    have := congrArg List.reverse heq
    simpa [List.reverse_append] using this
  · rintro ⟨h0, h1, heq⟩
    refine ⟨reverse_mem_subalphabet.mpr h0, reverse_mem_subalphabet.mpr h1, ?_⟩
    dsimp only; rw [heq, List.reverse_append]; rfl

/-- The alternating language `(ab)*` is `Σ₁`-definable over `basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_ab_star [Finite A] {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => ∃ n : ℕ, v 0 = wordPow [a, b] n) := by
  classical
  have h1 := (sigma1_prepend_letter_bin hab.symm).comp (k := 4) ![0, 1]
  have h2 := (sigma1_prepend_letter_bin hab).comp (k := 4) ![1, 2]
  have h3 := (sigma1_append_letter_bin hab).comp (k := 4) ![0, 3]
  have h4 := (sigma1_append_letter_bin hab.symm).comp (k := 4) ![3, 2]
  have hAll := h1.and (h2.and (h3.and h4))
  refine hAll.exists_append (k := 1) (m := 3) |>.of_iff fun v => ?_
  have hprim : IsPrimitive [a, b] := isPrimitive_of_count_eq_one (c := a) (by simp [hab])
  constructor
  · rintro ⟨u, ⟨hw, _, hx1⟩, ⟨_, _, hx2⟩, ⟨_, _, hy1⟩, ⟨_, _, hx2'⟩⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
    rw [show Fin.append v u 0 = v 0 from Fin.append_left v u 0,
      show Fin.append v u 1 = u 0 from Fin.append_right v u 0,
      show Fin.append v u 2 = u 1 from Fin.append_right v u 1,
      show Fin.append v u 3 = u 2 from Fin.append_right v u 2] at *
    have hcomm : v 0 ++ [a, b] = [a, b] ++ v 0 := by
      calc v 0 ++ [a, b] = (v 0 ++ [a]) ++ [b] := by simp
        _ = u 2 ++ [b] := by rw [hy1]
        _ = u 1 := hx2'.symm
        _ = [a] ++ ([b] ++ v 0) := by rw [hx2, hx1]
        _ = [a, b] ++ v 0 := by simp
    exact (commute_primitive_iff hprim (v 0)).mp hcomm
  · rintro ⟨n, hn⟩
    have hab_mem : [a, b] ∈ Subalphabet ({a, b} : Set A) :=
      mem_subalphabet_iff.mpr fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; exact hc
    have ha_mem : [a] ∈ Subalphabet ({a, b} : Set A) := singleton_mem_subalphabet.mpr (Or.inl rfl)
    have hb_mem : [b] ∈ Subalphabet ({a, b} : Set A) := singleton_mem_subalphabet.mpr (Or.inr rfl)
    have hw : v 0 ∈ Subalphabet ({a, b} : Set A) := by
      rw [hn]; exact wordPow_mem_subalphabet hab_mem n
    have hx1 : [b] ++ v 0 ∈ Subalphabet ({a, b} : Set A) :=
      append_mem_subalphabet.mpr ⟨hb_mem, hw⟩
    have hx2 : [a] ++ ([b] ++ v 0) ∈ Subalphabet ({a, b} : Set A) :=
      append_mem_subalphabet.mpr ⟨ha_mem, hx1⟩
    have hy1 : v 0 ++ [a] ∈ Subalphabet ({a, b} : Set A) :=
      append_mem_subalphabet.mpr ⟨hw, ha_mem⟩
    have hcomm : v 0 ++ [a, b] = [a, b] ++ v 0 :=
      (commute_primitive_iff hprim (v 0)).mpr ⟨n, hn⟩
    let u : Fin 3 → List A := ![[b] ++ v 0, [a] ++ ([b] ++ v 0), v 0 ++ [a]]
    refine ⟨u, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show Fin.append v u 0 = v 0 from Fin.append_left v u 0,
      show Fin.append v u 1 = [b] ++ v 0 from Fin.append_right v u 0,
      show Fin.append v u 2 = [a] ++ ([b] ++ v 0) from Fin.append_right v u 1,
      show Fin.append v u 3 = v 0 ++ [a] from Fin.append_right v u 2]
    refine ⟨⟨by simpa [Set.pair_comm] using hw, by simpa [Set.pair_comm] using hx1, rfl⟩,
      ⟨hx1, hx2, rfl⟩, ⟨hw, hy1, rfl⟩,
      ⟨by simpa [Set.pair_comm] using hy1, by simpa [Set.pair_comm] using hx2, ?_⟩⟩
    calc [a] ++ ([b] ++ v 0) = [a, b] ++ v 0 := by simp
      _ = v 0 ++ [a, b] := hcomm.symm
      _ = (v 0 ++ [a]) ++ [b] := by simp

/-- **Counting letters** (`HalfonSZ17`, Section 3): for `|A| ≥ 2` and any `a, b ∈ A`,
`|u|_a = |v|_b` is `Σ₁`-definable over `basicConsts A`. -/
theorem sigma1_count_eq [Fintype A] [DecidableEq A] (hcard : 2 ≤ Fintype.card A) (a b : A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => (v 0).count a = (v 1).count b) := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨c, hac⟩ : ∃ c : A, a ≠ c := by
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
      by_cases hxa : x = a
      · exact ⟨y, fun h => hxy (hxa.trans h)⟩
      · exact ⟨x, Ne.symm hxa⟩
    have h := ((sigma1_count_eq_unary hac).comp (k := 3) ![0, 2]).and
      ((sigma1_count_eq_unary hac).comp (k := 3) ![1, 2])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨x, ⟨_, h0⟩, ⟨_, h1⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        at h0 h1
      simp only [snoc_val_zero, snoc_val_one, snoc_val_last2] at h0 h1
      omega
    · intro heq
      let w := List.replicate ((v 0).count a) a
      refine ⟨w, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [snoc_val_zero, snoc_val_one, snoc_val_last2]
      exact ⟨⟨(mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, by simp [w]⟩,
        ⟨(mem_star_singleton_iff a _).mpr ⟨_, rfl⟩, by simp [w, heq]⟩⟩
  · have h := ((sigma1_ab_star hab).comp (k := 5) ![2]).and
      ((((sigma1_count_eq_unary hab).comp (k := 5) ![0, 3]).and
          ((sigma1_count_eq_unary hab).comp (k := 5) ![2, 3])).and
       (((sigma1_count_eq_unary (Ne.symm hab)).comp (k := 5) ![1, 4]).and
        ((sigma1_count_eq_unary (Ne.symm hab)).comp (k := 5) ![2, 4])))
    refine h.exists_append (k := 2) (m := 3) |>.of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨n, hw⟩, ⟨⟨_, h0⟩, ⟨_, h2a⟩⟩, ⟨⟨_, h1⟩, ⟨_, h2b⟩⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 3 = z 1 from Fin.append_right v z 1,
        show Fin.append v z 4 = z 2 from Fin.append_right v z 2] at *
      have hwa : (z 0).count a = n := by rw [hw, count_wordPow]; simp [hab]
      have hwb : (z 0).count b = n := by rw [hw, count_wordPow]; simp [hab]
      omega
    · intro heq
      let n := (v 0).count a
      let z : Fin 3 → List A := ![wordPow [a, b] n, List.replicate n a, List.replicate n b]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = wordPow [a, b] n from Fin.append_right v z 0,
        show Fin.append v z 3 = List.replicate n a from Fin.append_right v z 1,
        show Fin.append v z 4 = List.replicate n b from Fin.append_right v z 2]
      refine ⟨⟨n, rfl⟩,
        ⟨⟨(mem_star_singleton_iff a _).mpr ⟨n, rfl⟩, by simp [n]⟩,
         ⟨(mem_star_singleton_iff a _).mpr ⟨n, rfl⟩, by rw [count_wordPow]; simp [hab]⟩⟩,
        ⟨⟨(mem_star_singleton_iff b _).mpr ⟨n, rfl⟩, by simp [n, heq]⟩,
         ⟨(mem_star_singleton_iff b _).mpr ⟨n, rfl⟩, by rw [count_wordPow]; simp [hab]⟩⟩⟩

/-- Projection `v = π_B(u)` is `Σ₁`-definable over `basicConsts A` whenever `|A| ≥ 2`. -/
theorem sigma1_proj_eq [Fintype A] (hcard : 2 ≤ Fintype.card A) (B : Set A)
    [DecidablePred (· ∈ B)] :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 = proj B (v 0)) := by
  classical
  have h1 := SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (1 : Fin 2) 0
  have h2 := (sigma1_subalphabet B).comp (k := 2) ![1]
  have h3 : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => ∀ b ∈ (Finset.univ.filter fun x : A => x ∈ B),
        (v 1).count b = (v 0).count b) := by
    refine SigmaDefinableWith.finset_all _ fun b _ => ?_
    exact (sigma1_count_eq hcard b b).comp (k := 2) ![1, 0]
  refine (h1.and (h2.and h3)).of_iff fun v => ?_
  rw [eq_proj_iff]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue,
    Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Single-letter append `w = u ++ [c]` on all of `A*` is `Σ₁`-definable over `basicConsts A`
whenever `|A| ≥ 2`. -/
theorem sigma1_append_letter [Fintype A] (hcard : 2 ≤ Fintype.card A) (c : A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 = v 0 ++ [c]) := by
  classical
  have hpair : ∀ a b : A, a ≠ b →
      SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 2 → List A =>
          proj ({a, b} : Set A) (v 1) = proj ({a, b} : Set A) (v 0 ++ [c])) := by
    intro a b hab
    by_cases hca : c = a
    · subst c
      have h := (((sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 4) ![0, 2]).and
        ((sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 4) ![1, 3])).and
        ((sigma1_append_letter_bin hab).comp (k := 4) ![2, 3])
      refine h.exists_append (k := 2) (m := 2) |>.of_iff fun v => ?_
      constructor
      · rintro ⟨z, ⟨h0, h1⟩, ⟨_, _, h2⟩⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
        rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
          show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
          show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
          show Fin.append v z 3 = z 1 from Fin.append_right v z 1] at *
        rw [proj_append, proj_singleton_of_mem (Or.inl rfl), ← h1, h2, h0]
      · intro heq
        let z : Fin 2 → List A := ![proj ({a, b} : Set A) (v 0), proj ({a, b} : Set A) (v 1)]
        refine ⟨z, ?_⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
          show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
          show Fin.append v z 2 = proj ({a, b} : Set A) (v 0) from Fin.append_right v z 0,
          show Fin.append v z 3 = proj ({a, b} : Set A) (v 1) from Fin.append_right v z 1]
        refine ⟨⟨rfl, rfl⟩, proj_mem_subalphabet _ _, proj_mem_subalphabet _ _, ?_⟩
        rw [heq, proj_append, proj_singleton_of_mem (Or.inl rfl)]
    · by_cases hcb : c = b
      · subst c
        have h := (((sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 4) ![0, 2]).and
          ((sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 4) ![1, 3])).and
          ((sigma1_append_letter_bin hab.symm).comp (k := 4) ![2, 3])
        refine h.exists_append (k := 2) (m := 2) |>.of_iff fun v => ?_
        constructor
        · rintro ⟨z, ⟨h0, h1⟩, ⟨_, _, h2⟩⟩
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
            at *
          rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
            show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
            show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
            show Fin.append v z 3 = z 1 from Fin.append_right v z 1] at *
          rw [proj_append, proj_singleton_of_mem (Or.inr rfl), ← h1, h2, h0]
        · intro heq
          let z : Fin 2 → List A := ![proj ({a, b} : Set A) (v 0), proj ({a, b} : Set A) (v 1)]
          refine ⟨z, ?_⟩
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
            show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
            show Fin.append v z 2 = proj ({a, b} : Set A) (v 0) from Fin.append_right v z 0,
            show Fin.append v z 3 = proj ({a, b} : Set A) (v 1) from Fin.append_right v z 1]
          refine ⟨⟨rfl, rfl⟩, by simpa [Set.pair_comm] using proj_mem_subalphabet _ _,
            by simpa [Set.pair_comm] using proj_mem_subalphabet _ _, ?_⟩
          rw [heq, proj_append, proj_singleton_of_mem (Or.inr rfl)]
      · have h := ((sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 3) ![0, 2]).and
          ((sigma1_proj_eq hcard ({a, b} : Set A)).comp (k := 3) ![1, 2])
        refine h.exists_last.of_iff fun v => ?_
        have hcnot : c ∉ ({a, b} : Set A) := by simp [hca, hcb]
        constructor
        · rintro ⟨z, h0, h1⟩
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
            at h0 h1
          simp only [snoc_val_zero, snoc_val_one, snoc_val_last2] at h0 h1
          rw [proj_append, proj_singleton_of_not_mem hcnot, List.append_nil, ← h1, h0]
        · intro heq
          let w := proj ({a, b} : Set A) (v 0)
          refine ⟨w, ?_⟩
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
          rw [snoc_val_zero, snoc_val_one, snoc_val_last2]
          refine ⟨rfl, ?_⟩
          rw [heq, proj_append, proj_singleton_of_not_mem hcnot, List.append_nil]
  have hAll : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        ∀ p ∈ (Finset.univ.filter fun p : A × A => p.1 ≠ p.2),
          proj ({p.1, p.2} : Set A) (v 1) = proj ({p.1, p.2} : Set A) (v 0 ++ [c])) :=
    SigmaDefinableWith.finset_all _ fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2
  refine hAll.of_iff fun v => ?_
  constructor
  · intro h
    refine eq_of_binary_proj hcard fun a b hab => ?_
    exact h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  · intro h p _; rw [h]

/-- Single-letter prepend `w = [c] ++ u` on all of `A*` is `Σ₁`-definable over `basicConsts A`
whenever `|A| ≥ 2`. -/
theorem sigma1_prepend_letter [Fintype A] (hcard : 2 ≤ Fintype.card A) (c : A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 = [c] ++ v 0) := by
  refine (sigma1_reverse_args (sigma1_append_letter hcard c)).of_iff fun v => ?_
  constructor
  · intro heq
    have := congrArg List.reverse heq; simpa [List.reverse_append] using this
  · intro heq
    dsimp only; rw [heq, List.reverse_append]; rfl

/-- Appending any fixed constant word `c₀ : List A` is `Σ₁`-definable over `basicConsts A`
whenever `|A| ≥ 2`. -/
theorem sigma1_append_const [Fintype A] (hcard : 2 ≤ Fintype.card A) (c₀ : List A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 = v 0 ++ c₀) := by
  induction c₀ using List.reverseRecOn with
  | nil => exact (SigmaDefinableWith.var_eq 1 0).of_iff fun v => by simp
  | append_singleton l a ih =>
    have h := (ih.comp (k := 3) ![0, 2]).and ((sigma1_append_letter hcard a).comp (k := 3) ![2, 1])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, h0, h1⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        at h0 h1
      simp only [snoc_val_zero, snoc_val_one, snoc_val_last2] at h0 h1
      rw [h1, h0, List.append_assoc]
    · intro h
      let w := v 0 ++ l
      refine ⟨w, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [snoc_val_zero, snoc_val_one, snoc_val_last2]
      exact ⟨rfl, by rw [h, List.append_assoc]⟩

/-- Prepending any fixed constant word `c₀ : List A` is `Σ₁`-definable over `basicConsts A`
whenever `|A| ≥ 2`. -/
theorem sigma1_prepend_const [Fintype A] (hcard : 2 ≤ Fintype.card A) (c₀ : List A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 = c₀ ++ v 0) := by
  induction c₀ with
  | nil => exact (SigmaDefinableWith.var_eq 1 0).of_iff fun v => by simp
  | cons a l ih =>
    have h := (ih.comp (k := 3) ![0, 2]).and ((sigma1_prepend_letter hcard a).comp (k := 3) ![2, 1])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, h0, h1⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        at h0 h1
      simp only [snoc_val_zero, snoc_val_one, snoc_val_last2] at h0 h1
      rw [h1, h0]; rfl
    · intro h
      let w := l ++ v 0
      refine ⟨w, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [snoc_val_zero, snoc_val_one, snoc_val_last2]
      exact ⟨rfl, h⟩

/-- Commutation with a fixed constant word `u ++ c₀ = c₀ ++ u` is `Σ₁`-definable over
`basicConsts A` whenever `|A| ≥ 2`. -/
theorem sigma1_commute_const [Fintype A] (hcard : 2 ≤ Fintype.card A) (c₀ : List A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ++ c₀ = c₀ ++ v 0) := by
  have h := ((sigma1_append_const hcard c₀).comp (k := 2) ![0, 1]).and
    ((sigma1_prepend_const hcard c₀).comp (k := 2) ![0, 1])
  refine h.exists_last.of_iff fun v => ?_
  constructor
  · rintro ⟨z, h1, h2⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h1 h2
    simp only [snoc_val_zero, snoc_val_last1] at h1 h2
    exact h1.symm.trans h2
  · intro heq
    let w := v 0 ++ c₀
    refine ⟨w, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [snoc_val_zero, snoc_val_last1]
    exact ⟨rfl, heq⟩

/-- Scaling on `a*`: `x, y ∈ a* ∧ |y| = c * |x|` is `Σ₁`-definable over `basicConsts A`
for any fixed constant `c : ℕ` whenever `a ≠ b`. -/
theorem sigma1_mul_const_unary [Finite A] {a b : A} (hab : a ≠ b) (c : ℕ) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        v 0 ∈ Subalphabet ({a} : Set A) ∧ v 1 ∈ Subalphabet ({a} : Set A) ∧
        (v 1).length = c * (v 0).length) := by
  induction c with
  | zero =>
    have h := ((sigma1_subalphabet ({a} : Set A)).comp (k := 2) ![0]).and
      (SigmaDefinableWith.var_eq_const 1 ⟨[], by simp [basicConsts]⟩)
    refine h.of_iff fun v => ?_
    simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, Nat.zero_mul,
      List.length_eq_zero_iff]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0, by rw [h1]; exact nil_mem_subalphabet _, h1⟩
    · rintro ⟨h0, _, h1⟩; exact ⟨h0, h1⟩
  | succ c ih =>
    have h := (ih.comp (k := 3) ![0, 2]).and ((sigma1_add_unary hab).comp (k := 3) ![2, 0, 1])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨h0, _, hz⟩, ⟨_, _, h1, hadd⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      simp only [snoc_val_zero, snoc_val_one, snoc_val_last2] at h0 hz h1 hadd
      exact ⟨h0, h1, by rw [hadd, hz, Nat.succ_mul]⟩
    · rintro ⟨h0, h1, hlen⟩
      obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 0)).mp h0
      let w := List.replicate (c * n) a
      refine ⟨w, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [snoc_val_zero, snoc_val_one, snoc_val_last2]
      have hz : w ∈ Subalphabet ({a} : Set A) :=
        (mem_star_singleton_iff a _).mpr ⟨c * n, rfl⟩
      refine ⟨⟨h0, hz, by simp [w, hn]⟩, ⟨hz, h0, h1, ?_⟩⟩
      rw [hlen, hn]; simp [w, Nat.succ_mul]

/-- Evenness of a letter count `Even (|w|_a)` is `Σ₁`-definable over `basicConsts A`
whenever `|A| ≥ 2`. -/
theorem sigma1_count_even [Fintype A] [DecidableEq A] (hcard : 2 ≤ Fintype.card A) (a : A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => Even ((v 0).count a)) := by
  obtain ⟨b, hab⟩ : ∃ b : A, a ≠ b := by
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
    by_cases hxa : x = a
    · exact ⟨y, fun h => hxy (hxa.trans h)⟩
    · exact ⟨x, Ne.symm hxa⟩
  have h := ((sigma1_mul_const_unary hab 2).comp (k := 3) ![1, 2]).and
    ((sigma1_count_eq_unary hab).comp (k := 3) ![0, 2])
  refine h.exists_append (k := 1) (m := 2) |>.of_iff fun v => ?_
  constructor
  · rintro ⟨z, ⟨_, _, h2⟩, ⟨_, hc⟩⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = z 0 from Fin.append_right v z 0,
      show Fin.append v z 2 = z 1 from Fin.append_right v z 1] at *
    exact ⟨(z 0).length, by omega⟩
  · rintro ⟨n, hn⟩
    let z : Fin 2 → List A := ![List.replicate n a, List.replicate (2 * n) a]
    refine ⟨z, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = List.replicate n a from Fin.append_right v z 0,
      show Fin.append v z 2 = List.replicate (2 * n) a from Fin.append_right v z 1]
    have h1 := (mem_star_singleton_iff a (List.replicate n a)).mpr ⟨n, rfl⟩
    have h2 := (mem_star_singleton_iff a (List.replicate (2 * n) a)).mpr ⟨2 * n, rfl⟩
    exact ⟨⟨h1, h2, by simp⟩, ⟨h2, by simp; omega⟩⟩

/-- Sum of counts of letters in a finite set `s : Finset A`: `x ∈ a* ∧ ∑ c ∈ s, |w|_c = |x|`
is `Σ₁`-definable over `basicConsts A` whenever `a ≠ b`. -/
theorem sigma1_sum_count_unary [Fintype A] [DecidableEq A] (hcard : 2 ≤ Fintype.card A)
    {a b : A} (hab : a ≠ b) (s : Finset A) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A =>
        v 1 ∈ Subalphabet ({a} : Set A) ∧ (∑ c ∈ s, (v 0).count c) = (v 1).length) := by
  induction s using Finset.induction with
  | empty =>
    refine (SigmaDefinableWith.var_eq_const 1 ⟨[], by simp [basicConsts]⟩).of_iff fun v => ?_
    constructor
    · intro h1; exact ⟨by rw [h1]; exact nil_mem_subalphabet _, by simp [h1]⟩
    · rintro ⟨_, hlen⟩; simp at hlen; exact List.eq_nil_of_length_eq_zero hlen.symm
  | @insert c t hc ih =>
    have hcnt_c : SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 2 → List A =>
          v 1 ∈ Subalphabet ({a} : Set A) ∧ (v 0).count c = (v 1).length) := by
      have h := ((sigma1_count_eq hcard c a).comp (k := 2) ![0, 1]).and
        ((sigma1_subalphabet ({a} : Set A)).comp (k := 2) ![1])
      refine h.of_iff fun v => ?_
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      constructor
      · rintro ⟨heq, ha⟩
        obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 1)).mp ha
        exact ⟨ha, by rw [heq, hn]; simp⟩
      · rintro ⟨ha, hlen⟩
        obtain ⟨n, hn⟩ := (mem_star_singleton_iff a (v 1)).mp ha
        exact ⟨by rw [hlen, hn]; simp, ha⟩
    have h := (hcnt_c.comp (k := 4) ![0, 2]).and
      ((ih.comp (k := 4) ![0, 3]).and ((sigma1_add_unary hab).comp (k := 4) ![2, 3, 1]))
    refine h.exists_append (k := 2) (m := 2) |>.of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, _, hv1, hadd⟩⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 3 = z 1 from Fin.append_right v z 1] at *
      rw [Finset.sum_insert hc]
      exact ⟨hv1, by omega⟩
    · rintro ⟨hv1, hsum⟩
      rw [Finset.sum_insert hc] at hsum
      let z : Fin 2 → List A :=
        ![List.replicate ((v 0).count c) a, List.replicate (∑ d ∈ t, (v 0).count d) a]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = v 1 from Fin.append_left v z 1,
        show Fin.append v z 2 = List.replicate ((v 0).count c) a from Fin.append_right v z 0,
        show Fin.append v z 3 = List.replicate (∑ d ∈ t, (v 0).count d) a from
          Fin.append_right v z 1]
      have hza := (mem_star_singleton_iff a (List.replicate ((v 0).count c) a)).mpr ⟨_, rfl⟩
      have hzb := (mem_star_singleton_iff a (List.replicate (∑ d ∈ t, (v 0).count d) a)).mpr
        ⟨_, rfl⟩
      exact ⟨⟨hza, by simp⟩, ⟨hzb, by simp⟩, ⟨hza, hzb, hv1, by simp [hsum]⟩⟩

/-- Linear count equation `c₁ * |w|_sep = c₂ * ∑_{x ∈ s} |w|_x` is `Σ₁`-definable over
`basicConsts A` whenever `|A| ≥ 2`. -/
theorem sigma1_linear_count_eq [Fintype A] [DecidableEq A] (hcard : 2 ≤ Fintype.card A)
    (sep : A) (s : Finset A) (c₁ c₂ : ℕ) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        c₁ * (v 0).count sep = c₂ * ∑ x ∈ s, (v 0).count x) := by
  obtain ⟨b, hab⟩ : ∃ b : A, sep ≠ b := by
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
    by_cases hxh : x = sep
    · exact ⟨y, fun h => hxy (hxh.trans h)⟩
    · exact ⟨x, Ne.symm hxh⟩
  have h := ((sigma1_count_eq_unary hab).comp (k := 4) ![0, 1]).and
    (((sigma1_sum_count_unary hcard hab s).comp (k := 4) ![0, 2]).and
      (((sigma1_mul_const_unary hab c₁).comp (k := 4) ![1, 3]).and
        ((sigma1_mul_const_unary hab c₂).comp (k := 4) ![2, 3])))
  refine h.exists_append (k := 1) (m := 3) |>.of_iff fun v => ?_
  constructor
  · rintro ⟨z, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, _, h3⟩, ⟨_, _, h4⟩⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = z 0 from Fin.append_right v z 0,
      show Fin.append v z 2 = z 1 from Fin.append_right v z 1,
      show Fin.append v z 3 = z 2 from Fin.append_right v z 2] at *
    rw [h1, h2, ← h3, h4]
  · intro heq
    let z : Fin 3 → List A :=
      ![List.replicate ((v 0).count sep) sep,
        List.replicate (∑ x ∈ s, (v 0).count x) sep,
        List.replicate (c₁ * (v 0).count sep) sep]
    refine ⟨z, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
      show Fin.append v z 1 = List.replicate ((v 0).count sep) sep from Fin.append_right v z 0,
      show Fin.append v z 2 = List.replicate (∑ x ∈ s, (v 0).count x) sep from
        Fin.append_right v z 1,
      show Fin.append v z 3 = List.replicate (c₁ * (v 0).count sep) sep from Fin.append_right v z 2]
    have h0 := (mem_star_singleton_iff sep (List.replicate ((v 0).count sep) sep)).mpr ⟨_, rfl⟩
    have h1 := (mem_star_singleton_iff sep (List.replicate (∑ x ∈ s, (v 0).count x) sep)).mpr
      ⟨_, rfl⟩
    have h2 := (mem_star_singleton_iff sep (List.replicate (c₁ * (v 0).count sep) sep)).mpr
      ⟨_, rfl⟩
    exact ⟨⟨h0, by simp⟩, ⟨h1, by simp⟩, ⟨h0, h2, by simp⟩, ⟨h1, h2, by simp [heq]⟩⟩

end BasicSigma1

end Papers.arxiv_2210_15642
