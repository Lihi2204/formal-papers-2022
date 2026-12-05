module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.Section3

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Same-Phase Swap Lemma and Block Parsing for `NCM`

This module establishes the two strict hierarchy separations needed for Section 4 of Ibarra and
McQuillan, "Semilinearity of Families of Languages" (`arXiv:2212.01301`), witnessing the exact
boundaries in Corollary (`main.tex:630`) and Proposition `non-semi` (`main.tex:638`):

## Main definitions

- `abBlockLang`: `L_ab = ({ a^n b^n | n ≥ 1 })∗` over `Bool` (`false = a`, `true = b`).
- `abcBlockLang`: `K = { a^{n₁} b^{n₁} ⋯ a^{n_m} b^{n_m} c^{n₁+⋯+n_m} | m ≥ 1, n_i ≥ 1 }`
  over `Fin 3` (`0 = a`, `1 = b`, `2 = c`).

## Main results

- `abBlockLang_mem_aflClosure_ncm` and `abBlockLang_not_mem_ncmFamily`:
  `L_ab ∈ F̂(NCM) \ NCM`, proving `ncmFamily < aflClosure ncmFamily`.
- `abcBlockLang_mem_aflNcmClosure_reg` and `abcBlockLang_not_mem_aflClosure_ncm`:
  `K ∈ F̂_NCM(Reg) \ F̂(NCM)`, proving `aflClosure ncmFamily < aflNcmClosure regFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Phase Potential and Same-Phase Swap Lemma for `NCM` -/

/-- Monotone phase potential for a single counter: strictly increases whenever `(cnt ≠ 0, dir, rev)`
changes, and is bounded above by `3 * rev + 2`. -/
private def phasePot (cnt : ℕ) (dir : CounterDir) (rev : ℕ) : ℕ :=
  match dir with
  | .init => 0
  | .inc => 3 * rev + if cnt = 0 then 1 else 2
  | .dec => 3 * rev + if cnt = 0 then 2 else 1

/-- Total phase potential across all `k` counters of an `NCMConfig`. -/
private def totalPhasePot {Q : Type} {k : ℕ} (c : NCMConfig Q k) : ℕ :=
  ∑ i : Fin k, phasePot (c.cnt i) (c.dir i) (c.rev i)

private theorem phasePot_le_bound (cnt : ℕ) (dir : CounterDir) (rev B : ℕ) (hrev : rev ≤ B) :
    phasePot cnt dir rev ≤ 3 * B + 2 := by
  cases dir <;> dsimp only [phasePot]
  all_goals try split_ifs
  all_goals omega

private theorem totalPhasePot_le_bound {Q : Type} {k : ℕ} (c : NCMConfig Q k) (B : ℕ)
    (hrev : ∀ i, c.rev i ≤ B) :
    totalPhasePot c ≤ k * (3 * B + 2) := by
  calc totalPhasePot c
      = ∑ i : Fin k, phasePot (c.cnt i) (c.dir i) (c.rev i) := rfl
    _ ≤ ∑ _i : Fin k, (3 * B + 2) :=
        Finset.sum_le_sum fun i _ => phasePot_le_bound _ _ _ B (hrev i)
    _ = k * (3 * B + 2) := by simp

private theorem phasePot_step_le {op : CounterOp} {n₁ n₂ : ℕ} {d₁ d₂ : CounterDir} {r₁ r₂ : ℕ}
    (happ : op.apply n₁ n₂) (hnxt : (d₂, r₂) = op.nextDirRev d₁ r₁) :
    phasePot n₁ d₁ r₁ ≤ phasePot n₂ d₂ r₂ := by
  cases op <;> cases d₁ <;>
    simp only [CounterOp.apply_stay, CounterOp.apply_inc, CounterOp.apply_dec,
      CounterOp.nextDirRev_stay, CounterOp.nextDirRev_inc_init, CounterOp.nextDirRev_inc_inc,
      CounterOp.nextDirRev_inc_dec, CounterOp.nextDirRev_dec_init, CounterOp.nextDirRev_dec_dec,
      CounterOp.nextDirRev_dec_inc, Prod.mk.injEq] at happ hnxt
  all_goals rcases hnxt with ⟨rfl, rfl⟩
  all_goals dsimp only [phasePot]
  all_goals try split_ifs
  all_goals omega

private theorem phasePot_step_eq_props {op : CounterOp} {n₁ n₂ : ℕ} {d₁ d₂ : CounterDir}
    {r₁ r₂ : ℕ} (happ : op.apply n₁ n₂) (hnxt : (d₂, r₂) = op.nextDirRev d₁ r₁)
    (heq : phasePot n₁ d₁ r₁ = phasePot n₂ d₂ r₂) :
    d₂ = d₁ ∧ r₂ = r₁ ∧ decide (n₁ ≠ 0) = decide (n₂ ≠ 0) ∧
    (d₁ = .init → op = .stay) ∧
    (n₁ = 0 → op = .stay) ∧
    (d₁ = .inc → op ≠ .dec) ∧
    (d₁ = .dec → op ≠ .inc) := by
  cases op <;> cases d₁ <;>
    simp only [CounterOp.apply_stay, CounterOp.apply_inc, CounterOp.apply_dec,
      CounterOp.nextDirRev_stay, CounterOp.nextDirRev_inc_init, CounterOp.nextDirRev_inc_inc,
      CounterOp.nextDirRev_inc_dec, CounterOp.nextDirRev_dec_init, CounterOp.nextDirRev_dec_dec,
      CounterOp.nextDirRev_dec_inc, Prod.mk.injEq] at happ hnxt
  all_goals rcases hnxt with ⟨rfl, rfl⟩
  all_goals dsimp only [phasePot] at heq
  all_goals try split_ifs at heq
  all_goals try omega
  all_goals refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp_all

private theorem totalPhasePot_step_le {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₁ c₂ : NCMConfig Q k} {inp : Option A} (h : M.Step c₁ inp c₂) :
    totalPhasePot c₁ ≤ totalPhasePot c₂ := by
  rcases h with ⟨ops, _, hops⟩
  exact Finset.sum_le_sum fun i _ => phasePot_step_le (hops i).1 (hops i).2.1

private theorem totalPhasePot_steps_le {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₁ c₂ : NCMConfig Q k} {w : List A} (h : M.Steps c₁ w c₂) :
    totalPhasePot c₁ ≤ totalPhasePot c₂ := by
  induction h with
  | refl _ => exact le_rfl
  | @step _ _ _ _ _ h1 _ ih => exact le_trans (totalPhasePot_step_le h1) ih

private theorem ncm_steps_rev_le {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₁ c₂ : NCMConfig Q k} {w : List A} (h : M.Steps c₁ w c₂)
    (h1 : ∀ i, c₁.rev i ≤ M.revBound) : ∀ i, c₂.rev i ≤ M.revBound := by
  induction h with
  | refl _ => exact h1
  | @step _ _ _ _ _ hs _ ih =>
    rcases hs with ⟨_, _, hops⟩
    exact ih fun i => (hops i).2.2

/-- Retargeting lemma for a phase-constant `NCM` run: if `totalPhasePot c₁ = totalPhasePot c₂`,
every counter stays in a fixed regime `(decide (cnt i ≠ 0), dir i, rev i)` and can be shifted to
any starting vector `cnt₁'` respecting zero/positivity and sufficient headroom for decrements. -/
private theorem ncm_steps_same_phase_props {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₁ c₂ : NCMConfig Q k} {w : List A} (h : M.Steps c₁ w c₂)
    (hpot : totalPhasePot c₁ = totalPhasePot c₂) :
    (∀ i, c₂.dir i = c₁.dir i ∧ c₂.rev i = c₁.rev i ∧
      decide (c₁.cnt i ≠ 0) = decide (c₂.cnt i ≠ 0) ∧
      ((c₁.dir i = .init ∨ c₁.cnt i = 0) → c₂.cnt i = c₁.cnt i) ∧
      (c₁.dir i = .inc → c₁.cnt i ≤ c₂.cnt i) ∧
      (c₁.dir i = .dec → c₂.cnt i ≤ c₁.cnt i)) ∧
    (∀ cnt₁' : Fin k → ℕ,
      (∀ i, (c₁.cnt i = 0 → cnt₁' i = 0) ∧
            (c₁.cnt i ≠ 0 → 0 < cnt₁' i) ∧
            (c₁.dir i = .dec → c₁.cnt i ≠ 0 → c₁.cnt i - c₂.cnt i < cnt₁' i)) →
      let cnt₂' : Fin k → ℕ := fun i =>
        if c₁.dir i = .inc ∧ c₁.cnt i ≠ 0 then cnt₁' i + (c₂.cnt i - c₁.cnt i)
        else if c₁.dir i = .dec ∧ c₁.cnt i ≠ 0 then cnt₁' i - (c₁.cnt i - c₂.cnt i)
        else cnt₁' i
      M.Steps ⟨c₁.state, cnt₁', c₁.dir, c₁.rev⟩ w ⟨c₂.state, cnt₂', c₂.dir, c₂.rev⟩) := by
  induction h with
  | refl c =>
    refine ⟨fun i => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩, ?_⟩
    intro cnt₁' _
    have hEq : (fun i =>
        if c.dir i = .inc ∧ c.cnt i ≠ 0 then cnt₁' i + (c.cnt i - c.cnt i)
        else if c.dir i = .dec ∧ c.cnt i ≠ 0 then cnt₁' i - (c.cnt i - c.cnt i)
        else cnt₁' i) = cnt₁' := by
      funext i; split_ifs <;> simp
    rw [hEq]
    exact .refl _
  | @step c₁ c_m c₂ inp w' h1 h2 ih =>
    have hle1 : totalPhasePot c₁ ≤ totalPhasePot c_m := totalPhasePot_step_le h1
    have hle2 : totalPhasePot c_m ≤ totalPhasePot c₂ := totalPhasePot_steps_le h2
    have hpot1 : totalPhasePot c₁ = totalPhasePot c_m := by omega
    have hpot2 : totalPhasePot c_m = totalPhasePot c₂ := by omega
    rcases ih hpot2 with ⟨hih_p, hih_s⟩
    rcases h1 with ⟨ops, htr, hops⟩
    have hstep_eq : ∀ i, phasePot (c₁.cnt i) (c₁.dir i) (c₁.rev i) =
        phasePot (c_m.cnt i) (c_m.dir i) (c_m.rev i) := by
      intro i
      by_contra hne
      have hlt : phasePot (c₁.cnt i) (c₁.dir i) (c₁.rev i) <
          phasePot (c_m.cnt i) (c_m.dir i) (c_m.rev i) :=
        lt_of_le_of_ne (phasePot_step_le (hops i).1 (hops i).2.1) hne
      have hsum_lt : totalPhasePot c₁ < totalPhasePot c_m :=
        Finset.sum_lt_sum (fun j _ => phasePot_step_le (hops j).1 (hops j).2.1)
          ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have hstep_p : ∀ i, c_m.dir i = c₁.dir i ∧ c_m.rev i = c₁.rev i ∧
        decide (c₁.cnt i ≠ 0) = decide (c_m.cnt i ≠ 0) ∧
        (c₁.dir i = .init → ops i = .stay) ∧ (c₁.cnt i = 0 → ops i = .stay) ∧
        (c₁.dir i = .inc → ops i ≠ .dec) ∧ (c₁.dir i = .dec → ops i ≠ .inc) :=
      fun i => phasePot_step_eq_props (hops i).1 (hops i).2.1 (hstep_eq i)
    have h1_cnt : ∀ i,
        ((c₁.dir i = .init ∨ c₁.cnt i = 0) → c_m.cnt i = c₁.cnt i) ∧
        (c₁.dir i = .inc → c₁.cnt i ≤ c_m.cnt i) ∧
        (c₁.dir i = .dec → c_m.cnt i ≤ c₁.cnt i) := by
      intro i
      have ha := (hops i).1
      rcases hstep_p i with ⟨_, _, _, hi, hz, hinc, hdec⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | h)
        · rw [hi h] at ha; exact ha
        · rw [hz h] at ha; exact ha
      · intro h
        cases ho : ops i <;> rw [ho] at ha
        · exact le_of_eq ha.symm
        · rw [CounterOp.apply_inc] at ha; omega
        · exact absurd ho (hinc h)
      · intro h
        cases ho : ops i <;> rw [ho] at ha
        · exact le_of_eq ha
        · exact absurd ho (hdec h)
        · rw [CounterOp.apply_dec] at ha; omega
    have hcomb_p : ∀ i, c₂.dir i = c₁.dir i ∧ c₂.rev i = c₁.rev i ∧
        decide (c₁.cnt i ≠ 0) = decide (c₂.cnt i ≠ 0) ∧
        ((c₁.dir i = .init ∨ c₁.cnt i = 0) → c₂.cnt i = c₁.cnt i) ∧
        (c₁.dir i = .inc → c₁.cnt i ≤ c₂.cnt i) ∧
        (c₁.dir i = .dec → c₂.cnt i ≤ c₁.cnt i) := by
      intro i
      rcases hstep_p i with ⟨hd1, hr1, hz1, _, _, _, _⟩
      rcases hih_p i with ⟨hd2, hr2, hz2, hiz2, hinc2, hdec2⟩
      rcases h1_cnt i with ⟨hiz1, hinc1, hdec1⟩
      refine ⟨hd2.trans hd1, hr2.trans hr1, hz1.trans hz2, ?_, ?_, ?_⟩
      · intro h
        have hm := hiz1 h
        have h' : c_m.dir i = .init ∨ c_m.cnt i = 0 := by
          rcases h with h | h
          · exact Or.inl (hd1.trans h)
          · exact Or.inr (hm.trans h)
        exact (hiz2 h').trans hm
      · intro h; exact le_trans (hinc1 h) (hinc2 (hd1.trans h))
      · intro h; exact le_trans (hdec2 (hd1.trans h)) (hdec1 h)
    refine ⟨hcomb_p, ?_⟩
    intro cnt₁' hcnt₁'
    let cnt_m' : Fin k → ℕ := fun i =>
      match ops i with
      | .stay => cnt₁' i
      | .inc => cnt₁' i + 1
      | .dec => cnt₁' i - 1
    have hzero_eq : (fun i => decide (cnt₁' i ≠ 0)) = (fun i => decide (c₁.cnt i ≠ 0)) := by
      funext i
      by_cases h0 : c₁.cnt i = 0
      · simp [h0, (hcnt₁' i).1 h0]
      · have hpos := (hcnt₁' i).2.1 h0
        simp [h0, Nat.ne_of_gt hpos]
    have hstep' : M.Step ⟨c₁.state, cnt₁', c₁.dir, c₁.rev⟩ inp
        ⟨c_m.state, cnt_m', c_m.dir, c_m.rev⟩ := by
      refine ⟨ops, ?_, fun i => ?_⟩
      · rwa [hzero_eq]
      · refine ⟨?_, (hops i).2.1, (hops i).2.2⟩
        rcases hstep_p i with ⟨hd1, _, _, hi, hz, hinc, _⟩
        have ha := (hops i).1
        cases ho : ops i
        · simp [cnt_m', ho]
        · simp [cnt_m', ho]
        · have hne0 : c₁.cnt i ≠ 0 := fun h0 => by rw [hz h0] at ho; cases ho
          have hdec_dir : c₁.dir i = .dec := by
            cases hd : c₁.dir i
            · rw [hi hd] at ho; cases ho
            · exact absurd ho (hinc hd)
            · rfl
          rw [ho] at ha
          have hcm2 : c₂.cnt i ≤ c_m.cnt i := (hih_p i).2.2.2.2.2 (hd1.trans hdec_dir)
          have hlt := (hcnt₁' i).2.2 hdec_dir hne0
          simp only [cnt_m', ho, CounterOp.apply_dec] at ha ⊢
          omega
    have hcnt_m' : ∀ i,
        (c_m.cnt i = 0 → cnt_m' i = 0) ∧
        (c_m.cnt i ≠ 0 → 0 < cnt_m' i) ∧
        (c_m.dir i = .dec → c_m.cnt i ≠ 0 → c_m.cnt i - c₂.cnt i < cnt_m' i) := by
      intro i
      rcases hstep_p i with ⟨hd1, _, hz1, hi, hz, hinc, hdec⟩
      have ha := (hops i).1
      have hne_iff : c₁.cnt i ≠ 0 ↔ c_m.cnt i ≠ 0 := decide_eq_decide.mp hz1
      refine ⟨?_, ?_, ?_⟩
      · intro hm0
        have h10 : c₁.cnt i = 0 := not_not.mp fun h => hne_iff.mp h hm0
        simp [cnt_m', hz h10, (hcnt₁' i).1 h10]
      · intro hm_ne
        have h1_ne : c₁.cnt i ≠ 0 := hne_iff.mpr hm_ne
        have hpos := (hcnt₁' i).2.1 h1_ne
        cases ho : ops i
        · simp only [cnt_m', ho]; exact hpos
        · simp [cnt_m', ho]
        · have hdec_dir : c₁.dir i = .dec := by
            cases hd : c₁.dir i
            · rw [hi hd] at ho; cases ho
            · exact absurd ho (hinc hd)
            · rfl
          rw [ho] at ha
          have hcm2 : c₂.cnt i ≤ c_m.cnt i := (hih_p i).2.2.2.2.2 (hd1.trans hdec_dir)
          have hlt := (hcnt₁' i).2.2 hdec_dir h1_ne
          simp only [cnt_m', ho, CounterOp.apply_dec] at ha ⊢
          omega
      · intro hmd hm_ne
        have h1d : c₁.dir i = .dec := hd1.symm.trans hmd
        have h1_ne : c₁.cnt i ≠ 0 := hne_iff.mpr hm_ne
        have hlt := (hcnt₁' i).2.2 h1d h1_ne
        have hcm2 : c₂.cnt i ≤ c_m.cnt i := (hih_p i).2.2.2.2.2 hmd
        cases ho : ops i
        · rw [ho] at ha
          have : c_m.cnt i = c₁.cnt i := ha
          simp only [cnt_m', ho]; omega
        · exact absurd ho (hdec h1d)
        · rw [ho, CounterOp.apply_dec] at ha
          simp only [cnt_m', ho]; omega
    have htail := hih_s cnt_m' hcnt_m'
    have hfinal : (fun i =>
        if c_m.dir i = .inc ∧ c_m.cnt i ≠ 0 then cnt_m' i + (c₂.cnt i - c_m.cnt i)
        else if c_m.dir i = .dec ∧ c_m.cnt i ≠ 0 then cnt_m' i - (c_m.cnt i - c₂.cnt i)
        else cnt_m' i) =
      (fun i =>
        if c₁.dir i = .inc ∧ c₁.cnt i ≠ 0 then cnt₁' i + (c₂.cnt i - c₁.cnt i)
        else if c₁.dir i = .dec ∧ c₁.cnt i ≠ 0 then cnt₁' i - (c₁.cnt i - c₂.cnt i)
        else cnt₁' i) := by
      funext i
      rcases hstep_p i with ⟨hd1, _, hz1, hi, hz, hinc, hdec⟩
      have hne_iff : c₁.cnt i ≠ 0 ↔ c_m.cnt i ≠ 0 := decide_eq_decide.mp hz1
      have ha := (hops i).1
      rcases h1_cnt i with ⟨hiz1, hinc1, hdec1⟩
      rcases hih_p i with ⟨_, _, _, _, hinc2, hdec2⟩
      by_cases h10 : c₁.cnt i = 0
      · have hm0 : c_m.cnt i = 0 := (hiz1 (Or.inr h10)).trans h10
        have ho : ops i = .stay := hz h10
        simp [h10, hm0, cnt_m', ho]
      · have hm_ne : c_m.cnt i ≠ 0 := hne_iff.mp h10
        cases hd : c₁.dir i
        · have hmd : c_m.dir i = .init := hd1.trans hd
          have ho : ops i = .stay := hi hd
          simp [hmd, cnt_m', ho]
        · have hmd : c_m.dir i = .inc := hd1.trans hd
          have h12 := hinc1 hd
          have h22 := hinc2 hmd
          simp only [hmd, ne_eq, h10, hm_ne, not_false_eq_true, true_and, ↓reduceIte]
          cases ho : ops i
          · rw [ho] at ha; have : c_m.cnt i = c₁.cnt i := ha
            simp only [cnt_m', ho]; omega
          · rw [ho, CounterOp.apply_inc] at ha
            simp only [cnt_m', ho]; omega
          · exact absurd ho (hinc hd)
        · have hmd : c_m.dir i = .dec := hd1.trans hd
          have h12 := hdec1 hd
          have h22 := hdec2 hmd
          have hlt := (hcnt₁' i).2.2 hd h10
          simp only [hmd, ne_eq, h10, hm_ne, not_false_eq_true, true_and, ↓reduceIte,
            reduceCtorEq, false_and]
          cases ho : ops i
          · rw [ho] at ha; have : c_m.cnt i = c₁.cnt i := ha
            simp only [cnt_m', ho]; omega
          · exact absurd ho (hdec hd)
          · rw [ho, CounterOp.apply_dec] at ha
            simp only [cnt_m', ho]; omega
    rw [hfinal] at htail
    exact .step hstep' htail

/-- Same-phase sub-run swap lemma: if `c₀ →[w₁] c₁ →[w₂] c₂ →[w₃] c₃` is an `NCM` run with
constant `totalPhasePot` and matching endpoint states `c₀.state = c₂.state`, `c₁.state = c₃.state`,
then `c₀ →[w₃ ++ w₂ ++ w₁] c₃` is also a valid `NCM` run. -/
private theorem ncm_swap_same_phase {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₀ c₁ c₂ c₃ : NCMConfig Q k} {w₁ w₂ w₃ : List A}
    (h₁ : M.Steps c₀ w₁ c₁) (h₂ : M.Steps c₁ w₂ c₂) (h₃ : M.Steps c₂ w₃ c₃)
    (hpot : totalPhasePot c₀ = totalPhasePot c₃)
    (hs02 : c₀.state = c₂.state) (hs13 : c₁.state = c₃.state) :
    M.Steps c₀ (w₃ ++ w₂ ++ w₁) c₃ := by
  have hp01 : totalPhasePot c₀ ≤ totalPhasePot c₁ := totalPhasePot_steps_le h₁
  have hp12 : totalPhasePot c₁ ≤ totalPhasePot c₂ := totalPhasePot_steps_le h₂
  have hp23 : totalPhasePot c₂ ≤ totalPhasePot c₃ := totalPhasePot_steps_le h₃
  have hpot1 : totalPhasePot c₀ = totalPhasePot c₁ := by omega
  have hpot2 : totalPhasePot c₁ = totalPhasePot c₂ := by omega
  have hpot3 : totalPhasePot c₂ = totalPhasePot c₃ := by omega
  rcases ncm_steps_same_phase_props h₁ hpot1 with ⟨hp1, hs1⟩
  rcases ncm_steps_same_phase_props h₂ hpot2 with ⟨hp2, hs2⟩
  rcases ncm_steps_same_phase_props h₃ hpot3 with ⟨hp3, hs3⟩
  have hne01 : ∀ i, c₀.cnt i ≠ 0 ↔ c₁.cnt i ≠ 0 := fun i => decide_eq_decide.mp (hp1 i).2.2.1
  have hne12 : ∀ i, c₁.cnt i ≠ 0 ↔ c₂.cnt i ≠ 0 := fun i => decide_eq_decide.mp (hp2 i).2.2.1
  have hne23 : ∀ i, c₂.cnt i ≠ 0 ↔ c₃.cnt i ≠ 0 := fun i => decide_eq_decide.mp (hp3 i).2.2.1
  have hcond3 : ∀ i, (c₂.cnt i = 0 → c₀.cnt i = 0) ∧ (c₂.cnt i ≠ 0 → 0 < c₀.cnt i) ∧
      (c₂.dir i = .dec → c₂.cnt i ≠ 0 → c₂.cnt i - c₃.cnt i < c₀.cnt i) := by
    intro i
    have h01 := hne01 i; have h12 := hne12 i; have h23 := hne23 i
    refine ⟨fun h => not_not.mp fun h0 => h12.mp (h01.mp h0) h,
      fun h => Nat.pos_of_ne_zero (h01.mpr (h12.mpr h)), fun hd h2ne => ?_⟩
    have hd1 : c₁.dir i = .dec := (hp2 i).1.symm.trans hd
    have hd0 : c₀.dir i = .dec := (hp1 i).1.symm.trans hd1
    have hle1 : c₁.cnt i ≤ c₀.cnt i := (hp1 i).2.2.2.2.2 hd0
    have hle2 : c₂.cnt i ≤ c₁.cnt i := (hp2 i).2.2.2.2.2 hd1
    have hle3 : c₃.cnt i ≤ c₂.cnt i := (hp3 i).2.2.2.2.2 hd
    have h3pos : 0 < c₃.cnt i := Nat.pos_of_ne_zero (h23.mp h2ne)
    omega
  have hr3 := hs3 c₀.cnt hcond3
  let cnt₁' : Fin k → ℕ := fun i =>
    if c₂.dir i = .inc ∧ c₂.cnt i ≠ 0 then c₀.cnt i + (c₃.cnt i - c₂.cnt i)
    else if c₂.dir i = .dec ∧ c₂.cnt i ≠ 0 then c₀.cnt i - (c₂.cnt i - c₃.cnt i)
    else c₀.cnt i
  have hcond2 : ∀ i, (c₁.cnt i = 0 → cnt₁' i = 0) ∧ (c₁.cnt i ≠ 0 → 0 < cnt₁' i) ∧
      (c₁.dir i = .dec → c₁.cnt i ≠ 0 → c₁.cnt i - c₂.cnt i < cnt₁' i) := by
    intro i
    have h01 := hne01 i; have h12 := hne12 i; have h23 := hne23 i
    refine ⟨?_, ?_, ?_⟩
    · intro h10
      have h00 : c₀.cnt i = 0 := not_not.mp fun h => h01.mp h h10
      have h20 : c₂.cnt i = 0 := not_not.mp fun h => h12.mpr h h10
      simp [cnt₁', h00, h20]
    · intro h1ne
      have h0ne := h01.mpr h1ne; have h2ne := h12.mp h1ne; have h3ne := h23.mp h2ne
      dsimp only [cnt₁']
      split_ifs with ha hb
      · omega
      · have hd1 : c₁.dir i = .dec := (hp2 i).1.symm.trans hb.1
        have hd0 : c₀.dir i = .dec := (hp1 i).1.symm.trans hd1
        have hle1 := (hp1 i).2.2.2.2.2 hd0
        have hle2 := (hp2 i).2.2.2.2.2 hd1
        have hle3 := (hp3 i).2.2.2.2.2 hb.1
        omega
      · omega
    · intro hd1 h1ne
      have h0ne := h01.mpr h1ne; have h2ne := h12.mp h1ne; have h3ne := h23.mp h2ne
      have hd2 : c₂.dir i = .dec := (hp2 i).1.trans hd1
      have hd0 : c₀.dir i = .dec := (hp1 i).1.symm.trans hd1
      have hle1 := (hp1 i).2.2.2.2.2 hd0
      have hle2 := (hp2 i).2.2.2.2.2 hd1
      have hle3 := (hp3 i).2.2.2.2.2 hd2
      dsimp only [cnt₁']
      simp only [hd2, ne_eq, h2ne, not_false_eq_true, true_and, ↓reduceIte, reduceCtorEq, false_and]
      omega
  have hr2 := hs2 cnt₁' hcond2
  let cnt₂' : Fin k → ℕ := fun i =>
    if c₁.dir i = .inc ∧ c₁.cnt i ≠ 0 then cnt₁' i + (c₂.cnt i - c₁.cnt i)
    else if c₁.dir i = .dec ∧ c₁.cnt i ≠ 0 then cnt₁' i - (c₁.cnt i - c₂.cnt i)
    else cnt₁' i
  have hcond1 : ∀ i, (c₀.cnt i = 0 → cnt₂' i = 0) ∧ (c₀.cnt i ≠ 0 → 0 < cnt₂' i) ∧
      (c₀.dir i = .dec → c₀.cnt i ≠ 0 → c₀.cnt i - c₁.cnt i < cnt₂' i) := by
    intro i
    have h01 := hne01 i; have h12 := hne12 i; have h23 := hne23 i
    refine ⟨?_, ?_, ?_⟩
    · intro h00
      have h10 : c₁.cnt i = 0 := not_not.mp fun h => h01.mpr h h00
      have h20 : c₂.cnt i = 0 := not_not.mp fun h => h12.mpr h h10
      simp [cnt₂', cnt₁', h00, h10, h20]
    · intro h0ne
      have h1ne := h01.mp h0ne; have h2ne := h12.mp h1ne; have h3ne := h23.mp h2ne
      dsimp only [cnt₂', cnt₁']
      cases hd0 : c₀.dir i
      · have hd1 : c₁.dir i = .init := (hp1 i).1.trans hd0
        have hd2 : c₂.dir i = .init := (hp2 i).1.trans hd1
        simp [hd1, hd2]; omega
      · have hd1 : c₁.dir i = .inc := (hp1 i).1.trans hd0
        have hd2 : c₂.dir i = .inc := (hp2 i).1.trans hd1
        simp [hd1, hd2, h1ne, h2ne]; omega
      · have hd1 : c₁.dir i = .dec := (hp1 i).1.trans hd0
        have hd2 : c₂.dir i = .dec := (hp2 i).1.trans hd1
        have hle1 := (hp1 i).2.2.2.2.2 hd0
        have hle2 := (hp2 i).2.2.2.2.2 hd1
        have hle3 := (hp3 i).2.2.2.2.2 hd2
        simp [hd1, hd2, h1ne, h2ne]; omega
    · intro hd0 h0ne
      have h1ne := h01.mp h0ne; have h2ne := h12.mp h1ne; have h3ne := h23.mp h2ne
      have hd1 : c₁.dir i = .dec := (hp1 i).1.trans hd0
      have hd2 : c₂.dir i = .dec := (hp2 i).1.trans hd1
      have hle1 := (hp1 i).2.2.2.2.2 hd0
      have hle2 := (hp2 i).2.2.2.2.2 hd1
      have hle3 := (hp3 i).2.2.2.2.2 hd2
      dsimp only [cnt₂', cnt₁']
      simp only [hd1, hd2, ne_eq, h1ne, h2ne, not_false_eq_true, true_and, ↓reduceIte,
        reduceCtorEq, false_and]
      omega
  have hr1 := hs1 cnt₂' hcond1
  have hdir01 : c₁.dir = c₀.dir := funext fun i => (hp1 i).1
  have hdir12 : c₂.dir = c₁.dir := funext fun i => (hp2 i).1
  have hdir23 : c₃.dir = c₂.dir := funext fun i => (hp3 i).1
  have hrev01 : c₁.rev = c₀.rev := funext fun i => (hp1 i).2.1
  have hrev12 : c₂.rev = c₁.rev := funext fun i => (hp2 i).2.1
  have hrev23 : c₃.rev = c₂.rev := funext fun i => (hp3 i).2.1
  have hstart : (⟨c₂.state, c₀.cnt, c₂.dir, c₂.rev⟩ : NCMConfig Q k) = c₀ :=
    NCMConfig.ext hs02.symm rfl (hdir12.trans hdir01) (hrev12.trans hrev01)
  have hmid1 : (⟨c₃.state, cnt₁', c₃.dir, c₃.rev⟩ : NCMConfig Q k) =
      ⟨c₁.state, cnt₁', c₁.dir, c₁.rev⟩ :=
    NCMConfig.ext hs13.symm rfl (hdir23.trans hdir12) (hrev23.trans hrev12)
  have hmid2 : (⟨c₂.state, cnt₂', c₂.dir, c₂.rev⟩ : NCMConfig Q k) =
      ⟨c₀.state, cnt₂', c₀.dir, c₀.rev⟩ :=
    NCMConfig.ext hs02.symm rfl (hdir12.trans hdir01) (hrev12.trans hrev01)
  have hend : (⟨c₁.state, fun i =>
        if c₀.dir i = .inc ∧ c₀.cnt i ≠ 0 then cnt₂' i + (c₁.cnt i - c₀.cnt i)
        else if c₀.dir i = .dec ∧ c₀.cnt i ≠ 0 then cnt₂' i - (c₀.cnt i - c₁.cnt i)
        else cnt₂' i, c₁.dir, c₁.rev⟩ : NCMConfig Q k) = c₃ := by
    refine NCMConfig.ext hs13 ?_ (hdir23.trans hdir12).symm (hrev23.trans hrev12).symm
    funext i
    have h01 := hne01 i; have h12 := hne12 i; have h23 := hne23 i
    by_cases h00 : c₀.cnt i = 0
    · have h10 : c₁.cnt i = 0 := not_not.mp fun h => h01.mpr h h00
      have h20 : c₂.cnt i = 0 := not_not.mp fun h => h12.mpr h h10
      have h30 : c₃.cnt i = 0 := not_not.mp fun h => h23.mpr h h20
      simp [cnt₂', cnt₁', h00, h10, h20, h30]
    · have h1ne := h01.mp h00; have h2ne := h12.mp h1ne
      dsimp only [cnt₂', cnt₁']
      cases hd0 : c₀.dir i
      · have hd1 : c₁.dir i = .init := (hp1 i).1.trans hd0
        have hd2 : c₂.dir i = .init := (hp2 i).1.trans hd1
        have he1 := (hp1 i).2.2.2.1 (Or.inl hd0)
        have he2 := (hp2 i).2.2.2.1 (Or.inl hd1)
        have he3 := (hp3 i).2.2.2.1 (Or.inl hd2)
        simp [hd1, hd2, he3, he2, he1]
      · have hd1 : c₁.dir i = .inc := (hp1 i).1.trans hd0
        have hd2 : c₂.dir i = .inc := (hp2 i).1.trans hd1
        have hle1 := (hp1 i).2.2.2.2.1 hd0
        have hle2 := (hp2 i).2.2.2.2.1 hd1
        have hle3 := (hp3 i).2.2.2.2.1 hd2
        simp only [hd1, hd2, ne_eq, h00, h1ne, h2ne, not_false_eq_true, true_and, ↓reduceIte]
        omega
      · have hd1 : c₁.dir i = .dec := (hp1 i).1.trans hd0
        have hd2 : c₂.dir i = .dec := (hp2 i).1.trans hd1
        have hle1 := (hp1 i).2.2.2.2.2 hd0
        have hle2 := (hp2 i).2.2.2.2.2 hd1
        have hle3 := (hp3 i).2.2.2.2.2 hd2
        simp only [hd1, hd2, ne_eq, h00, h1ne, h2ne, not_false_eq_true, true_and, ↓reduceIte,
          reduceCtorEq, false_and]
        omega
  dsimp only at hr3 hr2 hr1
  rw [hstart] at hr3
  change M.Steps c₀ w₃ ⟨c₃.state, cnt₁', c₃.dir, c₃.rev⟩ at hr3
  rw [hmid1] at hr3
  change M.Steps ⟨c₁.state, cnt₁', c₁.dir, c₁.rev⟩ w₂ ⟨c₂.state, cnt₂', c₂.dir, c₂.rev⟩ at hr2
  rw [hmid2] at hr2
  rw [hend] at hr1
  exact (hr3.trans hr2).trans hr1

/-- Splitting an `NCM.Steps` run along a concatenation `u ++ v`. -/
private theorem ncm_steps_split {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₁ c₂ : NCMConfig Q k} {w : List A} (h : M.Steps c₁ w c₂) :
    ∀ u v : List A, w = u ++ v → ∃ c_m, M.Steps c₁ u c_m ∧ M.Steps c_m v c₂ := by
  induction h with
  | refl c =>
    intro u v huv
    have hu : u = [] := (List.append_eq_nil_iff.mp huv.symm).1
    have hv : v = [] := (List.append_eq_nil_iff.mp huv.symm).2
    subst hu; subst hv
    exact ⟨c, .refl _, .refl _⟩
  | @step c₁ c_m c₂ inp w' h1 h2 ih =>
    intro u v huv
    cases inp with
    | none =>
      simp only [Option.toList_none, List.nil_append] at huv
      obtain ⟨c_mid, hleft, hright⟩ := ih u v huv
      exact ⟨c_mid, .step (inp := none) h1 hleft, hright⟩
    | some a =>
      simp only [Option.toList_some, List.singleton_append] at huv
      cases u with
      | nil =>
        simp only [List.nil_append] at huv
        subst huv
        exact ⟨c₁, .refl _, .step (inp := some a) h1 h2⟩
      | cons a' u' =>
        rw [List.cons_append] at huv
        injection huv with ha hw'
        subst a'
        obtain ⟨c_mid, hleft, hright⟩ := ih u' v hw'
        exact ⟨c_mid, .step (inp := some a) h1 hleft, hright⟩

/-- Splitting an `NCM.Steps` run along a list of words `ps : List (List A)`. -/
private theorem ncm_steps_split_list {Q A : Type} {k : ℕ} {M : NCM Q A k}
    (ps : List (List A)) :
    ∀ {c₁ c₂ : NCMConfig Q k}, M.Steps c₁ ps.flatten c₂ →
      ∃ cfg : Fin (ps.length + 1) → NCMConfig Q k,
        cfg 0 = c₁ ∧ M.Steps (cfg ⟨ps.length, Nat.lt_succ_self _⟩) [] c₂ ∧
        ∀ i : Fin ps.length, M.Steps (cfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ps[i]
          (cfg ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  induction ps with
  | nil =>
    intro c₁ c₂ h
    exact ⟨fun _ => c₁, rfl, h, fun i => i.elim0⟩
  | cons p ps ih =>
    intro c₁ c₂ h
    rw [List.flatten_cons] at h
    obtain ⟨c_m, hp, hps⟩ := ncm_steps_split h p ps.flatten rfl
    obtain ⟨cfg', h0, hend, hsteps⟩ := ih hps
    refine ⟨Fin.cons c₁ cfg', rfl, hend, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simpa [h0] using hp
    | succ j => exact hsteps j

/-- Recombining a chain of `NCM.Steps` over a contiguous slice `(ps.drop a).take d`. -/
private theorem ncm_steps_recombine {Q A : Type} {k : ℕ} {M : NCM Q A k}
    (ps : List (List A)) (cfg : Fin (ps.length + 1) → NCMConfig Q k)
    (hsteps : ∀ i : Fin ps.length, M.Steps (cfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ps[i]
      (cfg ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
    (a d : ℕ) (had : a + d ≤ ps.length) :
    M.Steps (cfg ⟨a, by omega⟩) ((ps.drop a).take d).flatten (cfg ⟨a + d, by omega⟩) := by
  induction d with
  | zero => simp only [List.take_zero, List.flatten_nil, add_zero]; exact .refl _
  | succ d ih =>
    have hlt : a + d < ps.length := by omega
    have htake : (ps.drop a).take (d + 1) = (ps.drop a).take d ++ [ps[a + d]'hlt] := by
      have hlen : d < (ps.drop a).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlen]
      simp [List.getElem_drop]
    rw [htake, List.flatten_append, List.flatten_singleton]
    exact (ih (by omega)).trans (hsteps ⟨a + d, hlt⟩)

/-- A monotone function `f : Fin (B + 1) → ℕ` bounded by `P` has at most `P` strict increases. -/
private theorem card_strict_increases_le {B P : ℕ} (f : Fin (B + 1) → ℕ)
    (hmono : ∀ i : Fin B, f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≤ f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    (hbound : f ⟨B, Nat.lt_succ_self B⟩ ≤ P) :
    (Finset.univ.filter fun i : Fin B =>
      f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).card ≤ P := by
  have hsum_diff : ∀ n (hn : n ≤ B),
      (∑ i : Fin n, (f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩)) + f ⟨0, by omega⟩ =
        f ⟨n, by omega⟩ := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (by omega)
      have hle := hmono ⟨n, by omega⟩
      dsimp only [Fin.val_castSucc, Fin.val_last] at *
      omega
  have h1 : (Finset.univ.filter fun i : Fin B =>
      f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).card ≤
      ∑ i : Fin B, (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
    calc (Finset.univ.filter fun i : Fin B =>
            f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).card
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin B =>
            f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩), 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin B =>
            f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ < f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩),
            (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
      _ ≤ ∑ i : Fin B, (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ - f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h2 := hsum_diff B le_rfl
  omega

/-- Generic `NCM` block-swap theorem: if `M` accepts `pre ++ blocks(lens) ++ post` where `lens`
has length at least `(P + 1) * |Q|² + P + 1` (`P = k * (3 * M.revBound + 2)`), then there exist
`i < j` such that `M` also accepts the word with `a^{lens[i]}` and `a^{lens[j]}` swapped. -/
theorem ncm_exists_block_swap {Q A : Type} [Fintype Q] {k : ℕ} (M : NCM Q A k)
    (a b : A) (lens : List ℕ)
    (hB : (k * (3 * M.revBound + 2) + 1) * (Fintype.card Q * Fintype.card Q) +
          k * (3 * M.revBound + 2) + 1 ≤ lens.length)
    (pre post : List A)
    (hacc : pre ++ (lens.map fun n => List.replicate n a ++ List.replicate n b).flatten ++ post ∈
      M.language) :
    ∃ (i j : Fin lens.length), i.1 < j.1 ∧
      let pref := (lens.take i.1).map (fun n => List.replicate n a ++ List.replicate n b)
      let mid := ((lens.drop (i.1 + 1)).take (j.1 - i.1 - 1)).map
        (fun n => List.replicate n a ++ List.replicate n b)
      let suff := (lens.drop (j.1 + 1)).map (fun n => List.replicate n a ++ List.replicate n b)
      pre ++ pref.flatten ++
        List.replicate lens[j] a ++ List.replicate lens[i] b ++
        mid.flatten ++
        List.replicate lens[i] a ++ List.replicate lens[j] b ++
        suff.flatten ++ post ∈ M.language := by
  classical
  let ps : List (List A) := lens.map fun n => List.replicate n a ++ List.replicate n b
  have hps_len : ps.length = lens.length := List.length_map _
  rcases NCM.mem_language_iff.mp hacc with ⟨cEnd, hrun, hEndAcc⟩
  obtain ⟨cPre, hpre, hrest1⟩ :=
    ncm_steps_split hrun pre (ps.flatten ++ post) (List.append_assoc _ _ _)
  obtain ⟨cPost, hblks, hpost⟩ := ncm_steps_split hrest1 ps.flatten post rfl
  obtain ⟨cfg, hcfg0, hcfgEnd, hsteps⟩ := ncm_steps_split_list ps hblks
  have hsplit_blk : ∀ r : Fin ps.length, ∃ cm,
      M.Steps (cfg ⟨r.1, Nat.lt_succ_of_lt r.2⟩) (List.replicate (lens[r.1]'(hps_len ▸ r.2)) a) cm ∧
      M.Steps cm (List.replicate (lens[r.1]'(hps_len ▸ r.2)) b)
        (cfg ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩) := by
    intro r
    have hps_r : ps[r] = List.replicate (lens[r.1]'(hps_len ▸ r.2)) a ++
        List.replicate (lens[r.1]'(hps_len ▸ r.2)) b := by
      simp [ps]
    exact ncm_steps_split (hsteps r) _ _ hps_r
  choose midCfg hmidA hmidB using hsplit_blk
  let P : ℕ := k * (3 * M.revBound + 2)
  have hrev_cfg : ∀ r : Fin (ps.length + 1), ∀ i : Fin k, (cfg r).rev i ≤ M.revBound := by
    intro r
    have hreach : M.Steps M.initConfig (pre ++ ((ps.drop 0).take r.1).flatten) (cfg r) := by
      have h0 : cfg ⟨0, by omega⟩ = cPre := hcfg0
      have hslice := ncm_steps_recombine ps cfg hsteps 0 r.1 (by omega)
      rw [h0] at hslice
      exact hpre.trans (by simpa using hslice)
    exact ncm_steps_rev_le hreach (fun _ => Nat.zero_le _)
  have hpot_le : ∀ r : Fin (ps.length + 1), totalPhasePot (cfg r) ≤ P :=
    fun r => totalPhasePot_le_bound (cfg r) M.revBound (hrev_cfg r)
  have hpot_mono : ∀ r : Fin ps.length,
      totalPhasePot (cfg ⟨r.1, Nat.lt_succ_of_lt r.2⟩) ≤
      totalPhasePot (cfg ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩) :=
    fun r => totalPhasePot_steps_le (hsteps r)
  let bad : Finset (Fin ps.length) := Finset.univ.filter fun r : Fin ps.length =>
    totalPhasePot (cfg ⟨r.1, Nat.lt_succ_of_lt r.2⟩) <
    totalPhasePot (cfg ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
  let good : Finset (Fin ps.length) := Finset.univ.filter fun r : Fin ps.length =>
    totalPhasePot (cfg ⟨r.1, Nat.lt_succ_of_lt r.2⟩) =
    totalPhasePot (cfg ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
  have hbad_le : bad.card ≤ P :=
    card_strict_increases_le (fun r => totalPhasePot (cfg r)) hpot_mono
      (hpot_le ⟨ps.length, Nat.lt_succ_self _⟩)
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro r hrg hrb
    simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hrg hrb
    omega
  have hunion : good ∪ bad = Finset.univ := by
    ext r
    simp only [Finset.mem_union, good, bad, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle := hpot_mono r; omega
  have hgood_card : (P + 1) * (Fintype.card Q * Fintype.card Q) < good.card := by
    have hsum : good.card + bad.card = ps.length := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    dsimp only [P] at hbad_le ⊢
    omega
  let key : { r : Fin ps.length // r ∈ good } → Fin (P + 1) × (Q × Q) := fun r =>
    (⟨totalPhasePot (cfg ⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩),
      Nat.lt_succ_of_le (hpot_le _)⟩,
     (cfg ⟨r.1.1, Nat.lt_succ_of_lt r.1.2⟩).state, (midCfg r.1).state)
  have hcard_lt : Fintype.card (Fin (P + 1) × (Q × Q)) <
      Fintype.card { r : Fin ps.length // r ∈ good } := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    exact hgood_card
  obtain ⟨r₁, r₂, hne, hkey_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard_lt
  have hne_val : r₁.1.1 ≠ r₂.1.1 := fun h => hne (Subtype.ext (Fin.ext h))
  -- Order `i < j`.
  suffices hswap_pair : ∀ (i j : Fin ps.length), i ∈ good → j ∈ good → i.1 < j.1 →
      totalPhasePot (cfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        totalPhasePot (cfg ⟨j.1, Nat.lt_succ_of_lt j.2⟩) →
      (cfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩).state = (cfg ⟨j.1, Nat.lt_succ_of_lt j.2⟩).state →
      (midCfg i).state = (midCfg j).state →
      let pref := (lens.take i.1).map (fun n => List.replicate n a ++ List.replicate n b)
      let mid := ((lens.drop (i.1 + 1)).take (j.1 - i.1 - 1)).map
        (fun n => List.replicate n a ++ List.replicate n b)
      let suff := (lens.drop (j.1 + 1)).map (fun n => List.replicate n a ++ List.replicate n b)
      pre ++ pref.flatten ++
        List.replicate (lens[j.1]'(hps_len ▸ j.2)) a ++
        List.replicate (lens[i.1]'(hps_len ▸ i.2)) b ++
        mid.flatten ++
        List.replicate (lens[i.1]'(hps_len ▸ i.2)) a ++
        List.replicate (lens[j.1]'(hps_len ▸ j.2)) b ++
        suff.flatten ++ post ∈ M.language by
    have hp_eq : totalPhasePot (cfg ⟨r₁.1.1, Nat.lt_succ_of_lt r₁.1.2⟩) =
        totalPhasePot (cfg ⟨r₂.1.1, Nat.lt_succ_of_lt r₂.1.2⟩) :=
      congrArg (fun x => x.1.1) hkey_eq
    have hs1_eq : (cfg ⟨r₁.1.1, Nat.lt_succ_of_lt r₁.1.2⟩).state =
        (cfg ⟨r₂.1.1, Nat.lt_succ_of_lt r₂.1.2⟩).state :=
      congrArg (fun x => x.2.1) hkey_eq
    have hs2_eq : (midCfg r₁.1).state = (midCfg r₂.1).state :=
      congrArg (fun x => x.2.2) hkey_eq
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact ⟨⟨r₁.1.1, hps_len ▸ r₁.1.2⟩, ⟨r₂.1.1, hps_len ▸ r₂.1.2⟩, hlt,
        hswap_pair r₁.1 r₂.1 r₁.2 r₂.2 hlt hp_eq hs1_eq hs2_eq⟩
    · exact ⟨⟨r₂.1.1, hps_len ▸ r₂.1.2⟩, ⟨r₁.1.1, hps_len ▸ r₁.1.2⟩, hgt,
        hswap_pair r₂.1 r₁.1 r₂.2 r₁.2 hgt hp_eq.symm hs1_eq.symm hs2_eq.symm⟩
  intro i j _ hjg hij hpot_ij hs_cfg hs_mid
  have hj_eq : totalPhasePot (cfg ⟨j.1, Nat.lt_succ_of_lt j.2⟩) =
      totalPhasePot (cfg ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hjg
    exact hjg
  have hpot_mid_j : totalPhasePot (cfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
      totalPhasePot (midCfg j) := by
    have h1 := totalPhasePot_steps_le (hmidA j)
    have h2 := totalPhasePot_steps_le (hmidB j)
    omega
  -- Assemble the 5 segments of the swapped run.
  have hseg_pref : M.Steps cPre ((ps.drop 0).take i.1).flatten
      (cfg ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := by
    simpa [hcfg0] using ncm_steps_recombine ps cfg hsteps 0 i.1 (by omega)
  have hseg_mid_blks : M.Steps (cfg ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      ((ps.drop (i.1 + 1)).take (j.1 - i.1 - 1)).flatten
      (cfg ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
    have hlen_eq : i.1 + 1 + (j.1 - i.1 - 1) = j.1 := by omega
    simpa [hlen_eq] using ncm_steps_recombine ps cfg hsteps (i.1 + 1) (j.1 - i.1 - 1) (by omega)
  have hseg_suff : M.Steps (cfg ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
      ((ps.drop (j.1 + 1)).take (ps.length - (j.1 + 1))).flatten
      (cfg ⟨ps.length, Nat.lt_succ_self _⟩) := by
    have hlen_eq : j.1 + 1 + (ps.length - (j.1 + 1)) = ps.length := by omega
    simpa [hlen_eq] using
      ncm_steps_recombine ps cfg hsteps (j.1 + 1) (ps.length - (j.1 + 1)) (by omega)
  have hseg_mid : M.Steps (midCfg i)
      (List.replicate (lens[i.1]'(hps_len ▸ i.2)) b ++
        ((ps.drop (i.1 + 1)).take (j.1 - i.1 - 1)).flatten)
      (cfg ⟨j.1, Nat.lt_succ_of_lt j.2⟩) :=
    (hmidB i).trans hseg_mid_blks
  have hswapped := ncm_swap_same_phase (hmidA i) hseg_mid (hmidA j) hpot_mid_j hs_cfg hs_mid
  have hfull : M.Steps M.initConfig
      (pre ++ ((ps.drop 0).take i.1).flatten ++
        (List.replicate (lens[j.1]'(hps_len ▸ j.2)) a ++
          (List.replicate (lens[i.1]'(hps_len ▸ i.2)) b ++
            ((ps.drop (i.1 + 1)).take (j.1 - i.1 - 1)).flatten) ++
          List.replicate (lens[i.1]'(hps_len ▸ i.2)) a) ++
        List.replicate (lens[j.1]'(hps_len ▸ j.2)) b ++
        ((ps.drop (j.1 + 1)).take (ps.length - (j.1 + 1))).flatten ++
        [] ++ post) cEnd :=
    (((((hpre.trans hseg_pref).trans hswapped).trans (hmidB j)).trans hseg_suff).trans
      hcfgEnd).trans hpost
  have hps_pref : (ps.drop 0).take i.1 =
      (lens.take i.1).map (fun n => List.replicate n a ++ List.replicate n b) := by
    simp [ps, List.map_take]
  have hps_mid : (ps.drop (i.1 + 1)).take (j.1 - i.1 - 1) =
      ((lens.drop (i.1 + 1)).take (j.1 - i.1 - 1)).map
        (fun n => List.replicate n a ++ List.replicate n b) := by
    simp [ps, List.map_take, List.map_drop]
  have hps_suff : (ps.drop (j.1 + 1)).take (ps.length - (j.1 + 1)) =
      (lens.drop (j.1 + 1)).map (fun n => List.replicate n a ++ List.replicate n b) := by
    have hlen : (ps.drop (j.1 + 1)).length = ps.length - (j.1 + 1) := List.length_drop
    rw [← hlen, List.take_length]
    simp [ps, List.map_drop]
  rw [hps_pref, hps_mid, hps_suff] at hfull
  refine NCM.mem_language_iff.mpr ⟨cEnd, ?_, hEndAcc⟩
  simpa [List.append_assoc] using hfull

/-! ### Unique Block Parsing for `({ a^n b^n | n ≥ 1 })∗` -/

/-- The single-block language `{ a^n b^n | n ≥ 1 }` over alphabet `A`. -/
def singleBlockLang {A : Type} (a b : A) : Language A :=
  { w | ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b }

theorem mem_singleBlockLang_iff {A : Type} {a b : A} {w : List A} :
    w ∈ singleBlockLang a b ↔ ∃ n : ℕ, 1 ≤ n ∧ w = List.replicate n a ++ List.replicate n b :=
  Iff.rfl

/-- If `w ∈ (singleBlockLang a b)∗` (`a ≠ b`) contains a contiguous maximal `a`-run `a^p`
immediately followed by a contiguous maximal `b`-run `b^q` (`p, q ≥ 1`), then `p = q`. -/
theorem singleBlockLang_kstar_block_eq {A : Type} {a b : A} (hab : a ≠ b) :
    ∀ (ws : List (List A)), (∀ u ∈ ws, u ∈ singleBlockLang a b) →
      ∀ (x y : List A) (p q : ℕ), 1 ≤ p → 1 ≤ q →
        (x = [] ∨ x.getLast? ≠ some a) →
        (y = [] ∨ y.head? ≠ some b) →
        ws.flatten = x ++ List.replicate p a ++ List.replicate q b ++ y →
        p = q := by
  intro ws
  induction ws with
  | nil =>
    intro _ x y p q hp _ _ _ h
    have hlen := congrArg List.length h
    simp at hlen; omega
  | cons u ws ih =>
    intro hws x y p q hp hq hx hy hflat
    rcases hws u List.mem_cons_self with ⟨n, hn, rfl⟩
    rw [List.flatten_cons] at hflat
    -- Helper: length of leading `a`-run of `a^k ++ rest` where `rest.head? ≠ some a`.
    have hlead : ∀ (c : A) (k₁ k₂ : ℕ) (r₁ r₂ : List A),
        r₁.head? ≠ some c → r₂.head? ≠ some c →
        List.replicate k₁ c ++ r₁ = List.replicate k₂ c ++ r₂ → k₁ = k₂ ∧ r₁ = r₂ := by
      intro c k₁
      induction k₁ with
      | zero =>
        intro k₂ r₁ r₂ hr₁ _ heq
        cases k₂ with
        | zero => simpa using heq
        | succ k₂ =>
          rw [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
          rw [heq] at hr₁; simp at hr₁
      | succ k₁ ihk =>
        intro k₂ r₁ r₂ hr₁ hr₂ heq
        cases k₂ with
        | zero =>
          rw [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at heq
          rw [← heq] at hr₂; simp at hr₂
        | succ k₂ =>
          rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append] at heq
          injection heq with _ htail
          obtain ⟨hk, hr⟩ := ihk k₂ r₁ r₂ hr₁ hr₂ htail
          exact ⟨congrArg Nat.succ hk, hr⟩
    cases x with
    | nil =>
      simp only [List.nil_append] at hflat
      have hflat' : List.replicate n a ++ (List.replicate n b ++ ws.flatten) =
          List.replicate p a ++ (List.replicate q b ++ y) := by
        simpa [List.append_assoc] using hflat
      have hb_ne_a : ∀ (k : ℕ) (r : List A), 1 ≤ k → (List.replicate k b ++ r).head? ≠ some a := by
        intro k r hk
        cases k with
        | zero => omega
        | succ k => rw [List.replicate_succ, List.cons_append]; simp [hab.symm]
      obtain ⟨hnp, hrest⟩ := hlead a n p _ _ (hb_ne_a n _ hn) (hb_ne_a q _ hq) hflat'
      have hws_ne_b : ws.flatten.head? ≠ some b := by
        cases ws with
        | nil => simp
        | cons u' ws' =>
          rcases hws u' (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨m, hm, rfl⟩
          cases m with
          | zero => omega
          | succ m =>
            rw [List.flatten_cons, List.replicate_succ, List.cons_append, List.cons_append]
            simp [hab]
      have hy_ne_b : y.head? ≠ some b := by
        rcases hy with rfl | hy
        · simp
        · exact hy
      obtain ⟨hnq, _⟩ := hlead b n q _ _ hws_ne_b hy_ne_b hrest
      omega
    | cons x₀ xs =>
      have hx_last : (x₀ :: xs).getLast? ≠ some a := by
        rcases hx with h0 | hne
        · cases h0
        · exact hne
      have hlt_or : 2 * n ≤ (x₀ :: xs).length ∨ (x₀ :: xs).length < n ∨
          (n ≤ (x₀ :: xs).length ∧ (x₀ :: xs).length < 2 * n) := by omega
      rcases hlt_or with hge | hlt_n | ⟨hge_n, hlt_2n⟩
      · -- `x` completely swallows `a^n ++ b^n`.
        have hlen_ab : (List.replicate n a ++ List.replicate n b).length = 2 * n := by
          simp; omega
        have htake_eq := congrArg (List.take (2 * n)) hflat
        have htake_lhs : ((List.replicate n a ++ List.replicate n b) ++ ws.flatten).take (2 * n) =
            List.replicate n a ++ List.replicate n b := by
          rw [List.take_append_of_le_length (by rw [hlen_ab]), ← hlen_ab, List.take_length]
        have htake_rhs :
            ((x₀ :: xs) ++ List.replicate p a ++ List.replicate q b ++ y).take (2 * n) =
            (x₀ :: xs).take (2 * n) := by
          rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hge]
        rw [htake_lhs, htake_rhs] at htake_eq
        let x' := (x₀ :: xs).drop (2 * n)
        have hx_split : x₀ :: xs = (List.replicate n a ++ List.replicate n b) ++ x' := by
          rw [htake_eq]; exact (List.take_append_drop (2 * n) (x₀ :: xs)).symm
        have hflat' : ws.flatten = x' ++ List.replicate p a ++ List.replicate q b ++ y := by
          rw [hx_split] at hflat
          have hflat'' : (List.replicate n a ++ List.replicate n b) ++ ws.flatten =
              (List.replicate n a ++ List.replicate n b) ++
                (x' ++ List.replicate p a ++ List.replicate q b ++ y) := by
            simpa [List.append_assoc] using hflat
          exact List.append_cancel_left hflat''
        have hx'_cond : x' = [] ∨ x'.getLast? ≠ some a := by
          by_cases hx'0 : x' = []
          · exact Or.inl hx'0
          · refine Or.inr ?_
            have hgl : (x₀ :: xs).getLast? = x'.getLast? := by
              rw [hx_split, List.getLast?_append_of_ne_nil _ hx'0]
            rwa [← hgl]
        exact ih (fun v hv => hws v (List.mem_cons_of_mem _ hv)) x' y p q hp hq hx'_cond hy hflat'
      · -- Impossible: last element of `x` lies inside `a^n`, contradicting `x.getLast? ≠ some a`.
        have hlen_x : (x₀ :: xs).length = xs.length + 1 := rfl
        have hidx_lt : (x₀ :: xs).length - 1 < (x₀ :: xs).length := by omega
        have hget := congrArg (fun l => l[(x₀ :: xs).length - 1]?) hflat
        have hlhs : ((List.replicate n a ++ List.replicate n b) ++ ws.flatten)[(x₀ :: xs).length -
            1]? = some a := by
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
          simp [show xs.length < n by omega]
        have hrhs :
            ((x₀ :: xs) ++ List.replicate p a ++ List.replicate q b ++ y)[(x₀ :: xs).length - 1]? =
            (x₀ :: xs).getLast? := by
          rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hidx_lt,
            List.getLast?_eq_getElem?]
        rw [hlhs, hrhs] at hget
        exact absurd hget.symm hx_last
      · -- Impossible: first letter after `x` is `b` (inside `b^n`), contradicting `p ≥ 1` (`a`).
        have hlen_x : (x₀ :: xs).length = xs.length + 1 := rfl
        have hget := congrArg (fun l => l[(x₀ :: xs).length]?) hflat
        have hlhs : ((List.replicate n a ++ List.replicate n b) ++ ws.flatten)[(x₀ :: xs).length]? =
            some b := by
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega),
            List.length_replicate, List.getElem?_replicate]
          simp [show xs.length + 1 - n < n by omega]
        have hrhs :
            ((x₀ :: xs) ++ List.replicate p a ++ List.replicate q b ++ y)[(x₀ :: xs).length]? =
            some a := by
          rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_append_left (by simp; omega),
            List.getElem?_replicate]
          simp [show 0 < p by omega]
        rw [hlhs, hrhs] at hget
        exact absurd (Option.some.inj hget) hab.symm


end Papers.arxiv_2212_01301
