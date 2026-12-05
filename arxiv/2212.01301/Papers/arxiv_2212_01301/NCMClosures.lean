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

public import Papers.arxiv_2212_01301.CounterMachines
public import Papers.arxiv_2212_01301.EffectiveSemilinear

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Concrete Counter Machine Constructions for `NCM`

This module constructs concrete reversal-bounded counter machines used across Sections 3 and 6
of Ibarra and McQuillan (`arXiv:2212.01301`):

## Main results

- `eqPairCounts_mem_ncmFamily`, `eqAllCounts_mem_ncmFamily`: equal-count languages in `NCM`, used
  in Proposition `prop1` (`main.tex:411`) and Lemma `lem2` (`main.tex:1057`).
- `preimage_parikh_linearRep_mem_ncmFamily`: preimage of a linear set under the Parikh map lies
  in `NCM`, used in the Section 3 simple-set decomposition proposition (`main.tex:547-553`).
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Equal-Count Languages in `NCM` -/

/-- Three-phase state space `{ read, drain, done }` for 1-reversal counting machines. -/
private inductive EqCountState
  | read
  | drain
  | done
  deriving DecidableEq

private instance : Fintype EqCountState :=
  ⟨{.read, .drain, .done}, fun x => by cases x <;> simp⟩

/-- The language of words over `α ⊕ (Fin m × Bool)` having equal counts of `(j, false)` and
`(j, true)` for every `j : Fin m` belongs to `ncmFamily` (`main.tex:411`). -/
theorem eqPairCounts_mem_ncmFamily (α : Type) [Finite α] (m : ℕ) :
    ({ w : List (α ⊕ (Fin m × Bool)) |
        ∀ j : Fin m, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) } :
      Language (α ⊕ (Fin m × Bool))) ∈ ncmFamily.mem (α ⊕ (Fin m × Bool)) := by
  classical
  let k : ℕ := 2 * m
  let idxF (j : Fin m) : Fin k := ⟨2 * j.1, by omega⟩
  let idxT (j : Fin m) : Fin k := ⟨2 * j.1 + 1, by omega⟩
  let idxOf : Fin m × Bool → Fin k
    | (j, false) => idxF j
    | (j, true) => idxT j
  have hidx_inj : Function.Injective idxOf := by
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
    have hv := congrArg Fin.val h
    cases b₁ <;> cases b₂ <;> simp [idxOf, idxF, idxT] at hv
    · exact Prod.ext (Fin.ext (by omega)) rfl
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) rfl
  let M : NCM EqCountState (α ⊕ (Fin m × Bool)) k :=
    { revBound := 1
      start := .read
      accept := { .done }
      Tr := fun q inp z q' ops =>
        match q, q' with
        | .read, .read =>
            (∃ a : α, inp = some (Sum.inl a) ∧ ops = fun _ => .stay) ∨
            (∃ p : Fin m × Bool, inp = some (Sum.inr p) ∧
              ops = Function.update (fun _ => .stay) (idxOf p) .inc)
        | .read, .drain => inp = none ∧ ops = fun _ => .stay
        | .drain, .drain =>
            inp = none ∧ ∃ j : Fin m,
              z (idxF j) = true ∧ z (idxT j) = true ∧
              ops = Function.update (Function.update (fun _ => .stay) (idxF j) .dec) (idxT j) .dec
        | .drain, .done => inp = none ∧ (∀ i : Fin k, z i = false) ∧ ops = fun _ => .stay
        | _, _ => False }
  -- Soundness: relate counter differences `(cnt (idxF j), cnt (idxT j))` to Parikh counts.
  have hread_inv : ∀ {c₁ c₂ : NCMConfig EqCountState k} {w : List (α ⊕ (Fin m × Bool))},
      M.Steps c₁ w c₂ →
      (c₁.state = .drain ∨ c₁.state = .done → w = [] ∧
        ∀ j : Fin m, (c₁.cnt (idxF j) : ℤ) - c₁.cnt (idxT j) =
          (c₂.cnt (idxF j) : ℤ) - c₂.cnt (idxT j)) ∧
      (c₁.state = .read →
        ∀ j : Fin m,
          (c₁.cnt (idxF j) : ℤ) + parikh w (Sum.inr (j, false)) -
            ((c₁.cnt (idxT j) : ℤ) + parikh w (Sum.inr (j, true))) =
          (c₂.cnt (idxF j) : ℤ) - c₂.cnt (idxT j)) := by
    intro c₁ c₂ w h
    induction h with
    | refl c =>
      refine ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun _ j => by simp⟩
    | @step c₁ c_m c₂ inp w' h1 h2 ih =>
      rcases h1 with ⟨ops, htr, hops⟩
      cases hs1 : c₁.state <;> cases hsm : c_m.state <;>
        simp only [M, hs1, hsm] at htr
      · -- `read → read`
        refine ⟨(fun h => by rcases h with h | h <;> cases h), fun _ j => ?_⟩
        have hih := ih.2 hsm j
        rcases htr with ⟨a, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
        · have hcnt : ∀ i, c_m.cnt i = c₁.cnt i := fun i => (hops i).1
          rw [Option.toList_some, List.singleton_append, parikh_cons, Pi.add_apply, Pi.add_apply]
          have hne1 : (Sum.inr (j, false) : α ⊕ (Fin m × Bool)) ≠ Sum.inl a := by
            intro h; cases h
          have hne2 : (Sum.inr (j, true) : α ⊕ (Fin m × Bool)) ≠ Sum.inl a := by
            intro h; cases h
          rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
          simpa [hcnt] using hih
        · rw [Option.toList_some, List.singleton_append, parikh_cons, Pi.add_apply, Pi.add_apply]
          have hcf := (hops (idxF j)).1
          have hct := (hops (idxT j)).1
          rcases p with ⟨j₀, b₀⟩
          by_cases hj : j = j₀
          · subst hj
            cases b₀
            · have hne : idxT j ≠ idxF j := fun h => by
                have := congrArg Fin.val h; simp [idxF, idxT] at this
              have hne_s : (Sum.inr (j, true) : α ⊕ (Fin m × Bool)) ≠ Sum.inr (j, false) := by
                intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
              simp only [idxOf, Function.update_self, Function.update_of_ne hne,
                CounterOp.apply_inc, CounterOp.apply_stay] at hcf hct
              rw [parikh_singleton_self, parikh_singleton_ne hne_s]
              push_cast [hcf, hct] at hih ⊢; linarith
            · have hne : idxF j ≠ idxT j := fun h => by
                have := congrArg Fin.val h; simp [idxF, idxT] at this
              have hne_s : (Sum.inr (j, false) : α ⊕ (Fin m × Bool)) ≠ Sum.inr (j, true) := by
                intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
              simp only [idxOf, Function.update_self, Function.update_of_ne hne,
                CounterOp.apply_inc, CounterOp.apply_stay] at hcf hct
              rw [parikh_singleton_ne hne_s, parikh_singleton_self]
              push_cast [hcf, hct] at hih ⊢; linarith
          · have hneF : idxF j ≠ idxOf (j₀, b₀) := fun h =>
              hj (Prod.mk.inj (hidx_inj (a₁ := (j, false)) (a₂ := (j₀, b₀)) h)).1
            have hneT : idxT j ≠ idxOf (j₀, b₀) := fun h =>
              hj (Prod.mk.inj (hidx_inj (a₁ := (j, true)) (a₂ := (j₀, b₀)) h)).1
            have hne1 : (Sum.inr (j, false) : α ⊕ (Fin m × Bool)) ≠ Sum.inr (j₀, b₀) := fun h =>
              hj (Prod.mk.inj (Sum.inr.inj h)).1
            have hne2 : (Sum.inr (j, true) : α ⊕ (Fin m × Bool)) ≠ Sum.inr (j₀, b₀) := fun h =>
              hj (Prod.mk.inj (Sum.inr.inj h)).1
            simp only [Function.update_of_ne hneF, Function.update_of_ne hneT,
              CounterOp.apply_stay] at hcf hct
            rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
            simpa [hcf, hct] using hih
      · -- `read → drain`
        rcases htr with ⟨rfl, rfl⟩
        obtain ⟨hw', hdiff⟩ := ih.1 (Or.inl hsm)
        subst hw'
        refine ⟨(fun h => by rcases h with h | h <;> cases h), fun _ j => ?_⟩
        have hcf : c_m.cnt (idxF j) = c₁.cnt (idxF j) := (hops (idxF j)).1
        have hct : c_m.cnt (idxT j) = c₁.cnt (idxT j) := (hops (idxT j)).1
        simpa [hcf, hct] using hdiff j
      · -- `drain → drain`
        rcases htr with ⟨rfl, j₀, _, _, rfl⟩
        obtain ⟨hw', hdiff⟩ := ih.1 (Or.inl hsm)
        subst hw'
        refine ⟨(fun _ => ⟨rfl, fun j => ?_⟩), (fun h => by cases h)⟩
        rw [← hdiff j]
        have hcf := (hops (idxF j)).1
        have hct := (hops (idxT j)).1
        by_cases hj : j = j₀
        · subst hj
          have hne : idxF j ≠ idxT j := fun h => by
            have := congrArg Fin.val h; simp [idxF, idxT] at this
          simp only [Function.update_self, Function.update_of_ne hne,
            CounterOp.apply_dec] at hcf hct
          omega
        · have hneFT : idxF j ≠ idxT j₀ := fun h => by
            have := congrArg Fin.val h; simp [idxF, idxT] at this; omega
          have hneFF : idxF j ≠ idxF j₀ := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp [idxF] at this; omega))
          have hneTT : idxT j ≠ idxT j₀ := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp [idxT] at this; omega))
          have hneTF : idxT j ≠ idxF j₀ := fun h => by
            have := congrArg Fin.val h; simp [idxF, idxT] at this; omega
          simp only [Function.update_of_ne hneFT, Function.update_of_ne hneFF,
            Function.update_of_ne hneTT, Function.update_of_ne hneTF,
            CounterOp.apply_stay] at hcf hct
          rw [hcf, hct]
      · -- `drain → done`
        rcases htr with ⟨rfl, _, rfl⟩
        obtain ⟨hw', hdiff⟩ := ih.1 (Or.inr hsm)
        subst hw'
        refine ⟨(fun _ => ⟨rfl, fun j => ?_⟩), (fun h => by cases h)⟩
        have hcf : c_m.cnt (idxF j) = c₁.cnt (idxF j) := (hops (idxF j)).1
        have hct : c_m.cnt (idxT j) = c₁.cnt (idxT j) := (hops (idxT j)).1
        simpa [hcf, hct] using hdiff j
  -- Also check that entering `.done` guarantees all counters are 0.
  have hdone_zero : ∀ {c₁ c₂ : NCMConfig EqCountState k} {w : List (α ⊕ (Fin m × Bool))},
      M.Steps c₁ w c₂ → c₂.state = .done → (c₁.state = .done → ∀ i, c₁.cnt i = 0) →
      ∀ i, c₂.cnt i = 0 := by
    intro c₁ c₂ w h
    induction h with
    | refl c => intro h1 h2; exact h2 h1
    | @step c₁ c_m c₂ inp w' h1 h2 ih =>
      intro hdone _
      refine ih hdone fun hmd => ?_
      rcases h1 with ⟨ops, htr, hops⟩
      cases hs1 : c₁.state <;> simp only [M, hs1, hmd] at htr
      rcases htr with ⟨rfl, hz0, rfl⟩
      intro i
      have hcnt : c_m.cnt i = c₁.cnt i := (hops i).1
      have hzi : decide (c₁.cnt i ≠ 0) = false := hz0 i
      rw [hcnt]; simpa using hzi
  -- Completeness: build the `read` run for any word `w`, then drain when balanced.
  have hread_build : ∀ (w : List (α ⊕ (Fin m × Bool))),
      ∃ (dir : Fin k → CounterDir),
        (∀ i, dir i = .init ∨ dir i = .inc) ∧
        M.Steps M.initConfig w
          ⟨.read, fun i => parikh w (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
            else (⟨i.1 / 2, by omega⟩, true))), dir, 0⟩ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => .init, fun _ => Or.inl rfl, ?_⟩
      have h0 : (⟨.read, fun i => parikh ([] : List (α ⊕ (Fin m × Bool)))
          (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
            else (⟨i.1 / 2, by omega⟩, true))),
          fun _ => .init, 0⟩ : NCMConfig EqCountState k) = M.initConfig := by
        ext i <;> simp [M]
      rw [h0]
      exact NCM.Steps.refl M.initConfig
    | append_singleton w x ih =>
      obtain ⟨dir, hdir, hst⟩ := ih
      let cntW : Fin k → ℕ := fun i =>
        parikh w (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
          else (⟨i.1 / 2, by omega⟩, true)))
      let cntW' : Fin k → ℕ := fun i =>
        parikh (w ++ [x]) (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
          else (⟨i.1 / 2, by omega⟩, true)))
      rcases x with a | p
      · have hstep1 : M.Step ⟨.read, cntW, dir, 0⟩ (some (Sum.inl a)) ⟨.read, cntW', dir, 0⟩ := by
          refine ⟨fun _ => .stay, Or.inl ⟨a, rfl, rfl⟩, fun i => ?_⟩
          have hcnt : cntW' i = cntW i := by
            simp only [cntW', cntW, parikh_append, Pi.add_apply]
            have hne : (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
                else (⟨i.1 / 2, by omega⟩, true)) : α ⊕ (Fin m × Bool)) ≠ Sum.inl a := by
              intro h; cases h
            rw [parikh_singleton_ne hne, add_zero]
          exact ⟨hcnt, rfl, Nat.zero_le _⟩
        exact ⟨dir, hdir, by simpa [cntW'] using hst.trans (.step hstep1 (.refl _))⟩
      · let dir' : Fin k → CounterDir := Function.update dir (idxOf p) .inc
        have hback : ∀ i : Fin k,
            (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
             else (⟨i.1 / 2, by omega⟩, true)) = p ↔ i = idxOf p := by
          intro i
          rcases p with ⟨j, b⟩
          constructor
          · intro heq
            cases b <;> split_ifs at heq with hmod
            · have hval : i.1 / 2 = j.1 := congrArg Fin.val (Prod.mk.inj heq).1
              ext; simp [idxOf, idxF]; omega
            · exact Bool.noConfusion (Prod.mk.inj heq).2
            · exact Bool.noConfusion (Prod.mk.inj heq).2
            · have hval : i.1 / 2 = j.1 := congrArg Fin.val (Prod.mk.inj heq).1
              ext; simp [idxOf, idxT]; omega
          · rintro rfl
            cases b
            · have hmod : (idxOf (j, false)).1 % 2 = 0 := by dsimp only [idxOf, idxF]; omega
              simp only [hmod, ↓reduceIte]
              exact Prod.ext (Fin.ext (by dsimp only [idxOf, idxF]; omega)) rfl
            · have hmod : ¬ (idxOf (j, true)).1 % 2 = 0 := by dsimp only [idxOf, idxT]; omega
              simp only [hmod, ↓reduceIte]
              exact Prod.ext (Fin.ext (by dsimp only [idxOf, idxT]; omega)) rfl
        have hstep1 : M.Step ⟨.read, cntW, dir, 0⟩ (some (Sum.inr p)) ⟨.read, cntW', dir', 0⟩ := by
          refine ⟨Function.update (fun _ => .stay) (idxOf p) .inc,
            Or.inr ⟨p, rfl, rfl⟩, fun i => ?_⟩
          by_cases hi : i = idxOf p
          · subst hi
            have heq := (hback (idxOf p)).mpr rfl
            have hcnt : cntW' (idxOf p) = cntW (idxOf p) + 1 := by
              simp only [cntW', cntW, heq, parikh_append, Pi.add_apply, parikh_singleton_self]
            refine ⟨by simp [hcnt], ?_, Nat.zero_le _⟩
            rcases hdir (idxOf p) with hd | hd <;> simp [dir', hd]
          · have hne : (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
                  else (⟨i.1 / 2, by omega⟩, true)) : α ⊕ (Fin m × Bool)) ≠ Sum.inr p := by
              intro h; exact hi ((hback i).mp (Sum.inr.inj h))
            have hcnt : cntW' i = cntW i := by
              simp only [cntW', cntW, parikh_append, Pi.add_apply, parikh_singleton_ne hne,
                add_zero]
            simp [dir', Function.update_of_ne hi, hcnt]
        refine ⟨dir', fun i => by
          by_cases hi : i = idxOf p
          · subst hi; right; simp [dir']
          · dsimp only [dir']; rw [Function.update_of_ne hi]; exact hdir i,
          by simpa [cntW'] using hst.trans (.step hstep1 (.refl _))⟩
  have hdrain_build : ∀ (N : ℕ) (cnt : Fin k → ℕ) (dir : Fin k → CounterDir) (rev : Fin k → ℕ),
      (∀ j : Fin m, cnt (idxF j) = cnt (idxT j)) →
      (∑ j : Fin m, cnt (idxF j)) = N →
      (∀ i, (dir i = .init ∧ rev i = 0) ∨ (dir i = .inc ∧ rev i = 0) ∨ (dir i = .dec ∧ rev i ≤ 1)) →
      ∃ cEnd : NCMConfig EqCountState k,
        M.Steps ⟨.drain, cnt, dir, rev⟩ [] cEnd ∧ cEnd.state = .done := by
    intro N
    induction N with
    | zero =>
      intro cnt dir rev hbal hsum hinv
      have h0 : ∀ i : Fin k, cnt i = 0 := by
        intro i
        let j : Fin m := ⟨i.1 / 2, by omega⟩
        have hj0 : cnt (idxF j) = 0 := Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)
        by_cases hmod : i.1 % 2 = 0
        · have : i = idxF j := Fin.ext (by simp [idxF, j]; omega)
          rwa [this]
        · have : i = idxT j := Fin.ext (by simp [idxT, j]; omega)
          rw [this, ← hbal j, hj0]
      have hst0 : M.Step ⟨.drain, cnt, dir, rev⟩ none ⟨.done, cnt, dir, rev⟩ := by
        refine ⟨fun _ => .stay, ⟨rfl, fun i => by simp [h0 i], rfl⟩, fun i => ⟨rfl, rfl, ?_⟩⟩
        dsimp only [M]
        rcases hinv i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      exact ⟨⟨.done, cnt, dir, rev⟩, .step hst0 (.refl _), rfl⟩
    | succ N ih =>
      intro cnt dir rev hbal hsum hinv
      have hex : ∃ j : Fin m, 0 < cnt (idxF j) := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin m, cnt (idxF j) = 0 :=
          Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      rcases hex with ⟨j₀, hj₀⟩
      have hne : idxF j₀ ≠ idxT j₀ := fun h => by
        have := congrArg Fin.val h; simp [idxF, idxT] at this
      let ops : Fin k → CounterOp :=
        Function.update (Function.update (fun _ => .stay) (idxF j₀) .dec) (idxT j₀) .dec
      let cnt' : Fin k → ℕ :=
        Function.update (Function.update cnt (idxF j₀) (cnt (idxF j₀) - 1))
          (idxT j₀) (cnt (idxT j₀) - 1)
      let dir' : Fin k → CounterDir := fun i => ((ops i).nextDirRev (dir i) (rev i)).1
      let rev' : Fin k → ℕ := fun i => ((ops i).nextDirRev (dir i) (rev i)).2
      have hops_ne_inc : ∀ i, ops i ≠ .inc := by
        intro i; dsimp only [ops]
        by_cases h1 : i = idxT j₀
        · subst h1; simp
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = idxF j₀
          · subst h2; simp
          · rw [Function.update_of_ne h2]; simp
      have hstep : M.Step ⟨.drain, cnt, dir, rev⟩ none ⟨.drain, cnt', dir', rev'⟩ := by
        refine ⟨ops, ⟨rfl, j₀, by simp [Nat.ne_of_gt hj₀],
          by simp [← hbal j₀, Nat.ne_of_gt hj₀], rfl⟩, fun i => ?_⟩
        have hrev_le : rev' i ≤ 1 := by
          dsimp only [rev']
          rcases hinv i with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
            cases h : ops i
          all_goals try exact absurd h (hops_ne_inc i)
          all_goals simp [hd, hr]
        refine ⟨?_, rfl, hrev_le⟩
        by_cases hiT : i = idxT j₀
        · subst hiT
          simp only [ops, cnt', Function.update_self, CounterOp.apply_dec]
          have := hbal j₀; omega
        · by_cases hiF : i = idxF j₀
          · subst hiF
            simp only [ops, cnt', Function.update_of_ne hiT, Function.update_self,
              CounterOp.apply_dec]
            omega
          · simp only [ops, cnt', Function.update_of_ne hiT, Function.update_of_ne hiF,
              CounterOp.apply_stay]
      have hbal' : ∀ j : Fin m, cnt' (idxF j) = cnt' (idxT j) := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp [cnt', Function.update_of_ne hne, hbal j]
        · have h1 : idxF j ≠ idxT j₀ := fun h => by
            have := congrArg Fin.val h; simp [idxF, idxT] at this; omega
          have h2 : idxF j ≠ idxF j₀ := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp [idxF] at this; omega))
          have h3 : idxT j ≠ idxT j₀ := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp [idxT] at this; omega))
          have h4 : idxT j ≠ idxF j₀ := fun h => by
            have := congrArg Fin.val h; simp [idxF, idxT] at this; omega
          simp [cnt', Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_of_ne h4, hbal j]
      have hsum' : (∑ j : Fin m, cnt' (idxF j)) = N := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j => cnt' (idxF j)) (Finset.mem_univ j₀)
        have h2 := Finset.add_sum_erase Finset.univ (fun j => cnt (idxF j)) (Finset.mem_univ j₀)
        have her : ∑ j ∈ Finset.univ.erase j₀, cnt' (idxF j) =
            ∑ j ∈ Finset.univ.erase j₀, cnt (idxF j) :=
          Finset.sum_congr rfl fun j hj => by
            have hne1 : idxF j ≠ idxT j₀ := fun h => by
              have := congrArg Fin.val h; simp [idxF, idxT] at this; omega
            have hne2 : idxF j ≠ idxF j₀ := fun h => Finset.ne_of_mem_erase hj (Fin.ext (by
              have := congrArg Fin.val h; simp [idxF] at this; omega))
            simp [cnt', Function.update_of_ne hne1, Function.update_of_ne hne2]
        have h0 : cnt' (idxF j₀) = cnt (idxF j₀) - 1 := by
          simp [cnt', Function.update_of_ne hne]
        omega
      have hinv' : ∀ i, (dir' i = .init ∧ rev' i = 0) ∨ (dir' i = .inc ∧ rev' i = 0) ∨
          (dir' i = .dec ∧ rev' i ≤ 1) := by
        intro i
        dsimp only [dir', rev']
        rcases hinv i with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
          cases h : ops i
        all_goals try exact absurd h (hops_ne_inc i)
        all_goals simp [hd, hr]
      obtain ⟨cEnd, hrest, hdone⟩ := ih cnt' dir' rev' hbal' hsum' hinv'
      exact ⟨cEnd, .step hstep hrest, hdone⟩
  refine mem_ncmFamily_iff.mpr ⟨EqCountState, inferInstance, k, M, ?_⟩
  ext w
  rw [NCM.mem_language_iff]
  change (∀ j : Fin m, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true))) ↔
    ∃ c : NCMConfig EqCountState k, M.Steps M.initConfig w c ∧ c.state ∈ M.accept
  constructor
  · intro hbal
    obtain ⟨dir, hdir, hst⟩ := hread_build w
    let cnt : Fin k → ℕ := fun i =>
      parikh w (Sum.inr (if i.1 % 2 = 0 then (⟨i.1 / 2, by omega⟩, false)
        else (⟨i.1 / 2, by omega⟩, true)))
    have hcnt_bal : ∀ j : Fin m, cnt (idxF j) = cnt (idxT j) := by
      intro j
      have hF : cnt (idxF j) = parikh w (Sum.inr (j, false)) := by
        simp only [cnt, idxF]; congr 2; ext <;> simp
      have hT : cnt (idxT j) = parikh w (Sum.inr (j, true)) := by
        simp only [cnt, idxT]
        have hodd : (2 * j.1 + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        congr 2; exact Prod.ext (Fin.ext (by simp; omega)) rfl
      rw [hF, hT, hbal j]
    have hinv0 : ∀ i, (dir i = .init ∧ (0 : Fin k → ℕ) i = 0) ∨
        (dir i = .inc ∧ (0 : Fin k → ℕ) i = 0) ∨ (dir i = .dec ∧ (0 : Fin k → ℕ) i ≤ 1) := by
      intro i
      rcases hdir i with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
    obtain ⟨cEnd, hdrain, hdone⟩ := hdrain_build (∑ j, cnt (idxF j)) cnt dir 0 hcnt_bal rfl hinv0
    have hto_drain : M.Step ⟨.read, cnt, dir, 0⟩ none ⟨.drain, cnt, dir, 0⟩ :=
      ⟨fun _ => .stay, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, Nat.zero_le _⟩⟩
    refine ⟨cEnd, ?_, hdone⟩
    have hfull := hst.trans (.step hto_drain hdrain)
    simpa using hfull
  · rintro ⟨cEnd, hst, hacc⟩
    have hdone : cEnd.state = .done := hacc
    have h0 := hdone_zero hst hdone (fun h => by cases h)
    intro j
    have hdiff := (hread_inv hst).2 rfl j
    simp only [NCM.initConfig_cnt, Pi.zero_apply, h0, Nat.cast_zero, zero_add, sub_self] at hdiff
    omega

/-- The language of words over `α ⊕ Fin k` having equal counts of all auxiliary symbols
`Sum.inr i` belongs to `ncmFamily` (`main.tex:1057`). -/
theorem eqAllCounts_mem_ncmFamily (α : Type) [Finite α] (k : ℕ) :
    ({ w : List (α ⊕ Fin k) |
        ∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j) } :
      Language (α ⊕ Fin k)) ∈ ncmFamily.mem (α ⊕ Fin k) := by
  classical
  let M : NCM EqCountState (α ⊕ Fin k) k :=
    { revBound := 1
      start := .read
      accept := { .done }
      Tr := fun q inp z q' ops =>
        match q, q' with
        | .read, .read =>
            (∃ a : α, inp = some (Sum.inl a) ∧ ops = fun _ => .stay) ∨
            (∃ i : Fin k, inp = some (Sum.inr i) ∧
              ops = Function.update (fun _ => .stay) i .inc)
        | .read, .drain => inp = none ∧ ops = fun _ => .stay
        | .drain, .drain =>
            inp = none ∧ (∀ i : Fin k, z i = true) ∧ ops = fun _ => .dec
        | .drain, .done => inp = none ∧ (∀ i : Fin k, z i = false) ∧ ops = fun _ => .stay
        | _, _ => False }
  have hinv : ∀ {c₁ c₂ : NCMConfig EqCountState k} {w : List (α ⊕ Fin k)},
      M.Steps c₁ w c₂ →
      (c₁.state = .drain ∨ c₁.state = .done → w = [] ∧
        ∀ i j : Fin k, (c₁.cnt i : ℤ) - c₁.cnt j = (c₂.cnt i : ℤ) - c₂.cnt j) ∧
      (c₁.state = .read →
        ∀ i j : Fin k,
          (c₁.cnt i : ℤ) + parikh w (Sum.inr i) - ((c₁.cnt j : ℤ) + parikh w (Sum.inr j)) =
          (c₂.cnt i : ℤ) - c₂.cnt j) := by
    intro c₁ c₂ w h
    induction h with
    | refl _ => exact ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun _ _ _ => by simp⟩
    | @step c₁ c_m c₂ inp w' h1 h2 ih =>
      rcases h1 with ⟨ops, htr, hops⟩
      cases hs1 : c₁.state <;> cases hsm : c_m.state <;> simp only [M, hs1, hsm] at htr
      · refine ⟨(fun h => by rcases h with h | h <;> cases h), fun _ i j => ?_⟩
        have hih := ih.2 hsm i j
        rcases htr with ⟨a, rfl, rfl⟩ | ⟨i₀, rfl, rfl⟩
        · have hcnt : ∀ t, c_m.cnt t = c₁.cnt t := fun t => (hops t).1
          rw [Option.toList_some, List.singleton_append, parikh_cons, Pi.add_apply, Pi.add_apply]
          have h1 : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inl a := fun h => by cases h
          have h2 : (Sum.inr j : α ⊕ Fin k) ≠ Sum.inl a := fun h => by cases h
          rw [parikh_singleton_ne h1, parikh_singleton_ne h2]; simpa [hcnt] using hih
        · rw [Option.toList_some, List.singleton_append, parikh_cons, Pi.add_apply, Pi.add_apply]
          have hci := (hops i).1
          have hcj := (hops j).1
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀
          · subst hi; subst hj
            simp only [Function.update_self, CounterOp.apply_inc] at hci
            rw [parikh_singleton_self]; push_cast [hci] at hih ⊢; linarith
          · subst hi
            have hne : (Sum.inr j : α ⊕ Fin k) ≠ Sum.inr i := fun h => hj (Sum.inr.inj h)
            simp only [Function.update_self, Function.update_of_ne hj, CounterOp.apply_inc,
              CounterOp.apply_stay] at hci hcj
            rw [parikh_singleton_self, parikh_singleton_ne hne]
            push_cast [hci, hcj] at hih ⊢; linarith
          · subst hj
            have hne : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inr j := fun h => hi (Sum.inr.inj h)
            simp only [Function.update_self, Function.update_of_ne hi, CounterOp.apply_inc,
              CounterOp.apply_stay] at hci hcj
            rw [parikh_singleton_ne hne, parikh_singleton_self]
            push_cast [hci, hcj] at hih ⊢; linarith
          · have h1 : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inr i₀ := fun h => hi (Sum.inr.inj h)
            have h2 : (Sum.inr j : α ⊕ Fin k) ≠ Sum.inr i₀ := fun h => hj (Sum.inr.inj h)
            simp only [Function.update_of_ne hi, Function.update_of_ne hj,
              CounterOp.apply_stay] at hci hcj
            rw [parikh_singleton_ne h1, parikh_singleton_ne h2]
            simpa [hci, hcj] using hih
      · rcases htr with ⟨rfl, rfl⟩
        obtain ⟨hw', hd⟩ := ih.1 (Or.inl hsm)
        subst hw'
        refine ⟨(fun h => by rcases h with h | h <;> cases h), fun _ i j => ?_⟩
        have hci : c_m.cnt i = c₁.cnt i := (hops i).1
        have hcj : c_m.cnt j = c₁.cnt j := (hops j).1
        simpa [hci, hcj] using hd i j
      · rcases htr with ⟨rfl, _, rfl⟩
        obtain ⟨hw', hd⟩ := ih.1 (Or.inl hsm)
        subst hw'
        refine ⟨(fun _ => ⟨rfl, fun i j => ?_⟩), (fun h => by cases h)⟩
        rw [← hd i j]
        have hci : c₁.cnt i = c_m.cnt i + 1 := (hops i).1
        have hcj : c₁.cnt j = c_m.cnt j + 1 := (hops j).1
        omega
      · rcases htr with ⟨rfl, _, rfl⟩
        obtain ⟨hw', hd⟩ := ih.1 (Or.inr hsm)
        subst hw'
        refine ⟨(fun _ => ⟨rfl, fun i j => ?_⟩), (fun h => by cases h)⟩
        have hci : c_m.cnt i = c₁.cnt i := (hops i).1
        have hcj : c_m.cnt j = c₁.cnt j := (hops j).1
        simpa [hci, hcj] using hd i j
  have hdone_zero : ∀ {c₁ c₂ : NCMConfig EqCountState k} {w : List (α ⊕ Fin k)},
      M.Steps c₁ w c₂ → c₂.state = .done → (c₁.state = .done → ∀ i, c₁.cnt i = 0) →
      ∀ i, c₂.cnt i = 0 := by
    intro c₁ c₂ w h
    induction h with
    | refl _ => intro h1 h2; exact h2 h1
    | @step c₁ c_m c₂ inp w' h1 _ ih =>
      intro hdone _
      refine ih hdone fun hmd => ?_
      rcases h1 with ⟨ops, htr, hops⟩
      cases hs1 : c₁.state <;> simp only [M, hs1, hmd] at htr
      rcases htr with ⟨rfl, hz0, rfl⟩
      intro i
      rw [(hops i).1]; simpa using hz0 i
  have hread_build : ∀ w : List (α ⊕ Fin k),
      ∃ dir : Fin k → CounterDir, (∀ i, dir i = .init ∨ dir i = .inc) ∧
        M.Steps M.initConfig w ⟨.read, fun i => parikh w (Sum.inr i), dir, 0⟩ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨fun _ => .init, fun _ => Or.inl rfl, ?_⟩
      have h0 : (⟨.read, fun i => parikh ([] : List (α ⊕ Fin k)) (Sum.inr i),
          fun _ => .init, 0⟩ : NCMConfig EqCountState k) = M.initConfig := by
        ext i <;> simp [M]
      rw [h0]; exact NCM.Steps.refl M.initConfig
    | append_singleton w x ih =>
      obtain ⟨dir, hdir, hst⟩ := ih
      rcases x with a | i₀
      · have hstep1 : M.Step ⟨.read, fun i => parikh w (Sum.inr i), dir, 0⟩ (some (Sum.inl a))
            ⟨.read, fun i => parikh (w ++ [Sum.inl a]) (Sum.inr i), dir, 0⟩ := by
          refine ⟨fun _ => .stay, Or.inl ⟨a, rfl, rfl⟩, fun i => ?_⟩
          have hne : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inl a := fun h => by cases h
          exact ⟨by simp only [CounterOp.apply_stay, parikh_append, Pi.add_apply,
            parikh_singleton_ne hne, add_zero], rfl, Nat.zero_le _⟩
        exact ⟨dir, hdir, by simpa using hst.trans (.step hstep1 (.refl _))⟩
      · have hstep1 : M.Step ⟨.read, fun i => parikh w (Sum.inr i), dir, 0⟩ (some (Sum.inr i₀))
            ⟨.read, fun i => parikh (w ++ [Sum.inr i₀]) (Sum.inr i),
              Function.update dir i₀ .inc, 0⟩ := by
          refine ⟨Function.update (fun _ => .stay) i₀ .inc, Or.inr ⟨i₀, rfl, rfl⟩, fun i => ?_⟩
          by_cases hi : i = i₀
          · subst hi
            refine ⟨by simp only [Function.update_self, CounterOp.apply_inc, parikh_append,
              Pi.add_apply, parikh_singleton_self], ?_, Nat.zero_le _⟩
            rcases hdir i with hd | hd <;> simp [hd]
          · have hne : (Sum.inr i : α ⊕ Fin k) ≠ Sum.inr i₀ := fun h => hi (Sum.inr.inj h)
            refine ⟨by simp only [Function.update_of_ne hi, CounterOp.apply_stay, parikh_append,
              Pi.add_apply, parikh_singleton_ne hne, add_zero],
              by simp [Function.update_of_ne hi], Nat.zero_le _⟩
        exact ⟨Function.update dir i₀ .inc, fun i => by
          by_cases hi : i = i₀
          · subst hi; right; simp
          · rw [Function.update_of_ne hi]; exact hdir i,
          by simpa using hst.trans (.step hstep1 (.refl _))⟩
  have hdrain_build : ∀ (m : ℕ) (dir : Fin k → CounterDir) (rev : Fin k → ℕ),
      (∀ i, (dir i = .init ∧ rev i = 0) ∨ (dir i = .inc ∧ rev i = 0) ∨ (dir i = .dec ∧ rev i ≤ 1)) →
      ∃ cEnd : NCMConfig EqCountState k,
        M.Steps ⟨.drain, fun _ => m, dir, rev⟩ [] cEnd ∧ cEnd.state = .done := by
    intro m
    induction m with
    | zero =>
      intro dir rev hinv
      have hst0 : M.Step ⟨.drain, fun _ => 0, dir, rev⟩ none ⟨.done, fun _ => 0, dir, rev⟩ := by
        refine ⟨fun _ => .stay, ⟨rfl, fun _ => rfl, rfl⟩, fun i => ⟨rfl, rfl, ?_⟩⟩
        dsimp only [M]
        rcases hinv i with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      exact ⟨⟨.done, fun _ => 0, dir, rev⟩, .step hst0 (.refl _), rfl⟩
    | succ m ih =>
      intro dir rev hinv
      let dir' : Fin k → CounterDir := fun i => (CounterOp.dec.nextDirRev (dir i) (rev i)).1
      let rev' : Fin k → ℕ := fun i => (CounterOp.dec.nextDirRev (dir i) (rev i)).2
      have hstep : M.Step ⟨.drain, fun _ => m +
        1, dir, rev⟩ none ⟨.drain, fun _ => m, dir', rev'⟩ := by
        refine ⟨fun _ => .dec, ⟨rfl, fun _ => by simp, rfl⟩, fun i => ⟨rfl, rfl, ?_⟩⟩
        dsimp only [M, rev']
        rcases hinv i with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
          simp [hd, hr]
      have hinv' : ∀ i, (dir' i = .init ∧ rev' i = 0) ∨ (dir' i = .inc ∧ rev' i = 0) ∨
          (dir' i = .dec ∧ rev' i ≤ 1) := by
        intro i; dsimp only [dir', rev']
        rcases hinv i with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
          simp [hd, hr]
      obtain ⟨cEnd, hrest, hdone⟩ := ih dir' rev' hinv'
      exact ⟨cEnd, .step hstep hrest, hdone⟩
  refine mem_ncmFamily_iff.mpr ⟨EqCountState, inferInstance, k, M, ?_⟩
  ext w
  rw [NCM.mem_language_iff]
  change (∀ i j : Fin k, parikh w (Sum.inr i) = parikh w (Sum.inr j)) ↔
    ∃ c : NCMConfig EqCountState k, M.Steps M.initConfig w c ∧ c.state ∈ M.accept
  constructor
  · intro hall
    obtain ⟨dir, hdir, hst⟩ := hread_build w
    by_cases hk : k = 0
    · have hconst : (fun i : Fin k => parikh w (Sum.inr i)) = fun _ => 0 :=
        funext fun i => absurd i.2 (by omega)
      have hto : M.Step ⟨.read, fun i => parikh w (Sum.inr i), dir, 0⟩ none
          ⟨.drain, fun _ => 0, dir, 0⟩ :=
        ⟨fun _ => .stay, ⟨rfl, rfl⟩, fun i => absurd i.2 (by omega)⟩
      obtain ⟨cEnd, hdrain, hdone⟩ := hdrain_build 0 dir 0 (fun i => absurd i.2 (by omega))
      exact ⟨cEnd, by simpa using hst.trans (.step hto hdrain), hdone⟩
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let m : ℕ := parikh w (Sum.inr ⟨0, hkpos⟩)
      have hconst : (fun i : Fin k => parikh w (Sum.inr i)) = fun _ => m :=
        funext fun i => hall i ⟨0, hkpos⟩
      have hto : M.Step ⟨.read, fun i => parikh w (Sum.inr i), dir, 0⟩ none
          ⟨.drain, fun _ => m, dir, 0⟩ :=
        ⟨fun _ => .stay, ⟨rfl, rfl⟩, fun i => ⟨(congrFun hconst i).symm, rfl, Nat.zero_le _⟩⟩
      obtain ⟨cEnd, hdrain, hdone⟩ := hdrain_build m dir 0 (fun i => by
        rcases hdir i with h | h
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr (Or.inl ⟨h, rfl⟩))
      exact ⟨cEnd, by simpa using hst.trans (.step hto hdrain), hdone⟩
  · rintro ⟨cEnd, hst, hacc⟩
    have hdone : cEnd.state = .done := hacc
    have h0 := hdone_zero hst hdone (fun h => by cases h)
    intro i j
    have hd := (hinv hst).2 rfl i j
    simp only [NCM.initConfig_cnt, Pi.zero_apply, h0, Nat.cast_zero, zero_add, sub_self] at hd
    omega

/-! ### Preimage of a Linear Set Under the Parikh Map (`main.tex:547-553`) -/

/-- State space of the 1-reversal `NCM` accepting `ψ⁻¹(r.eval)` (`main.tex:547-553`). -/
private inductive LinPreState (numPer maxStep : ℕ)
  | base (t : Fin (maxStep + 1))
  | period (idx : Fin (numPer + 1)) (t : Fin (maxStep + 1))
  | read
  | done
  deriving DecidableEq

private instance instFiniteLinPreState (numPer maxStep : ℕ) :
    Finite (LinPreState numPer maxStep) := by
  let S := Fin (maxStep + 1) ⊕ (Fin (numPer + 1) × Fin (maxStep + 1)) ⊕ Bool
  have : Finite S := inferInstance
  refine Finite.of_injective (f := fun s : LinPreState numPer maxStep => match s with
    | .base t => Sum.inl t
    | .period idx t => Sum.inr (Sum.inl (idx, t))
    | .read => Sum.inr (Sum.inr false)
    | .done => Sum.inr (Sum.inr true)) ?_
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rfl
  · rfl

/-- Given a linear set representation `r : LinearRep d` and an indexing `e : α ≃ Fin d`, the
Parikh preimage `{ w : List α | (fun j => parikh w (e.symm j)) ∈ r.eval }` belongs to `ncmFamily`
(`main.tex:547-553`). -/
theorem preimage_parikh_linearRep_mem_ncmFamily {α : Type} [Finite α] {d : ℕ}
    (e : α ≃ Fin d) (r : LinearRep d) :
    ({ w : List α | (fun j : Fin d => parikh w (e.symm j)) ∈ r.eval } : Language α) ∈
      ncmFamily.mem α := by
  classical
  let m := r.periods.length
  let baseMax : ℕ := (Finset.univ : Finset (Fin d)).sup r.base
  let perMax : ℕ := (Finset.univ : Finset (Fin m)).sup fun i =>
    (Finset.univ : Finset (Fin d)).sup (r.periods[i])
  let maxStep : ℕ := max baseMax perMax
  let addVecOp (v : Fin d → ℕ) (t : ℕ) : Fin d → CounterOp :=
    fun j => if t < v j then .inc else .stay
  let M : NCM (LinPreState m maxStep) α d :=
    { revBound := 1
      start := .base ⟨0, Nat.zero_lt_succ maxStep⟩
      accept := { .done }
      Tr := fun q inp z q' ops =>
        match q, q' with
        | .base t, .base t' =>
            inp = none ∧ t'.1 = t.1 + 1 ∧ ops = addVecOp r.base t.1
        | .base t, .period idx t' =>
            inp = none ∧ t.1 = maxStep ∧ idx.1 = 0 ∧ t'.1 = 0 ∧ ops = fun _ => .stay
        | .period idx t, .period idx' t' =>
            inp = none ∧
            ((∃ hlt : idx.1 < m, idx' = idx ∧ t'.1 = t.1 + 1 ∧
                ops = addVecOp (r.periods[idx.1]'hlt) t.1) ∨
             (∃ hlt : idx.1 < m, idx' = idx ∧ t.1 = maxStep ∧ t'.1 = 0 ∧
                ops = fun _ => .stay) ∨
             (idx'.1 = idx.1 + 1 ∧ t.1 = 0 ∧ t'.1 = 0 ∧ ops = fun _ => .stay))
        | .period idx t, .read =>
            inp = none ∧ idx.1 = m ∧ t.1 = 0 ∧ ops = fun _ => .stay
        | .read, .read =>
            ∃ a : α, inp = some a ∧ z (e a) = true ∧
              ops = Function.update (fun _ => .stay) (e a) .dec
        | .read, .done =>
            inp = none ∧ (∀ j : Fin d, z j = false) ∧ ops = fun _ => .stay
        | _, _ => False }
  -- Soundness: any run from `start` to `.read` lands at a vector in `r.eval`, and `.read → .done`
  -- subtracts `parikh w`.
  have hread_sound : ∀ {c₁ c₂ : NCMConfig (LinPreState m maxStep) d} {w : List α},
      M.Steps c₁ w c₂ → c₁.state = .read → c₂.state = .done →
      c₁.cnt = fun j => parikh w (e.symm j) := by
    intro c₁ c₂ w h
    induction h with
    | refl _ => intro h1 h2; rw [h1] at h2; cases h2
    | @step c₁ c_m c₂ inp w' h1 h2 ih =>
      intro hs1 hdone
      rcases h1 with ⟨ops, htr, hops⟩
      cases hsm : c_m.state <;> simp only [M, hs1, hsm] at htr
      · -- `read → read`
        rcases htr with ⟨a, rfl, _, rfl⟩
        have hrest := ih hsm hdone
        ext j
        have hj := (hops j).1
        have hrest_j := congrFun hrest j
        rw [Option.toList_some, List.singleton_append, parikh_cons, Pi.add_apply]
        by_cases hje : j = e a
        · subst hje
          simp only [Function.update_self, CounterOp.apply_dec] at hj
          rw [hj, hrest_j, e.symm_apply_apply, parikh_singleton_self, Nat.add_comm]
        · have hne : e.symm j ≠ a := fun h => hje (by rw [← h, e.apply_symm_apply])
          simp only [Function.update_of_ne hje, CounterOp.apply_stay] at hj
          rw [parikh_singleton_ne hne, zero_add, ← hj, hrest_j]
      · -- `read → done`
        rcases htr with ⟨rfl, hz0, rfl⟩
        have hw' : w' = [] := by
          cases h2 with
          | refl _ => rfl
          | @step _ c_m' _ _ _ hs _ =>
            rcases hs with ⟨_, htr', _⟩
            cases hst : c_m'.state <;> simp [M, hsm, hst] at htr'
        subst hw'
        ext j
        have hzi : decide (c₁.cnt j ≠ 0) = false := hz0 j
        simpa using hzi
  -- Soundness of phases `.base` and `.period` (they read `[]` and accumulate `r.base + ∑ c_i p_i`).
  have hgen_sound : ∀ {c₁ c₂ : NCMConfig (LinPreState m maxStep) d} {w : List α},
      M.Steps c₁ w c₂ → c₂.state = .done →
      (∀ t : Fin (maxStep + 1), c₁.state = .base t →
        (∀ j, c₁.cnt j = min t.1 (r.base j)) →
        (fun j => parikh w (e.symm j)) ∈ r.eval) ∧
      (∀ (idx : Fin (m + 1)) (t : Fin (maxStep + 1)), c₁.state = .period idx t →
        (∃ c : Fin m → ℕ,
          (∀ j, c₁.cnt j = (r.base + ∑ i : Fin m, c i • r.periods[i]) j +
            if h : idx.1 < m then min t.1 ((r.periods[idx.1]'h) j) else 0)) →
        (fun j => parikh w (e.symm j)) ∈ r.eval) := by
    intro c₁ c₂ w h
    induction h with
    | refl _ =>
      intro hdone
      exact ⟨(fun _ h => by rw [h] at hdone; cases hdone),
        (fun _ _ h => by rw [h] at hdone; cases hdone)⟩
    | @step c₁ c_m c₂ inp w' h1 h2 ih =>
      intro hdone
      obtain ⟨ihB, ihP⟩ := ih hdone
      rcases h1 with ⟨ops, htr, hops⟩
      refine ⟨fun t hs1 hcnt => ?_, fun idx t hs1 ⟨c, hcnt⟩ => ?_⟩
      · cases hsm : c_m.state <;> simp only [M, hs1, hsm] at htr
        · rcases htr with ⟨rfl, ht', rfl⟩
          rename_i t'
          refine ihB t' hsm fun j => ?_
          have hj := (hops j).1
          dsimp only [addVecOp] at hj
          split_ifs at hj with hlt
          · rw [CounterOp.apply_inc] at hj; rw [hj, hcnt j, ht']; omega
          · rw [CounterOp.apply_stay] at hj; rw [hj, hcnt j, ht']; omega
        · rcases htr with ⟨rfl, hmax, hidx0, ht'0, rfl⟩
          rename_i idx' t'
          refine ihP idx' t' hsm ⟨0, fun j => ?_⟩
          have hj : c_m.cnt j = c₁.cnt j := (hops j).1
          have hle : r.base j ≤ maxStep := le_trans (Finset.le_sup (f :=
            r.base) (Finset.mem_univ j))
            (le_max_left _ _)
          rw [hj, hcnt j, hmax, min_eq_right hle]
          simp [ht'0]
      · cases hsm : c_m.state <;> simp only [M, hs1, hsm] at htr
        · rename_i idx' t'
          rcases htr with ⟨rfl, ⟨hlt, hidx_eq, ht', rfl⟩ | ⟨hlt, hidx_eq, hmax, ht'0, rfl⟩ |
            ⟨hidx', ht0, ht'0, rfl⟩⟩
          · subst idx'
            refine ihP idx t' hsm ⟨c, fun j => ?_⟩
            have hj := (hops j).1
            dsimp only [addVecOp] at hj
            have hc := hcnt j
            simp only [hlt, ↓reduceDIte] at hc ⊢
            split_ifs at hj with hlt2
            · rw [CounterOp.apply_inc] at hj; rw [hj, hc, ht']; omega
            · rw [CounterOp.apply_stay] at hj; rw [hj, hc, ht']; omega
          · subst idx'
            let i₀ : Fin m := ⟨idx.1, hlt⟩
            let c' : Fin m → ℕ := Function.update c i₀ (c i₀ + 1)
            refine ihP idx t' hsm ⟨c', fun j => ?_⟩
            have hj : c_m.cnt j = c₁.cnt j := (hops j).1
            have hc := hcnt j
            simp only [hlt, ↓reduceDIte, hmax, ht'0, Nat.zero_min, add_zero] at hc ⊢
            have hle_p : (r.periods[idx.1]'hlt) j ≤ maxStep :=
              le_trans (le_trans (Finset.le_sup (f := r.periods[i₀]) (Finset.mem_univ j))
                (Finset.le_sup (f :=
                  fun i : Fin m => (Finset.univ : Finset (Fin d)).sup (r.periods[i]))
                  (Finset.mem_univ i₀))) (le_max_right _ _)
            rw [hj, hc, min_eq_right hle_p]
            have hsum_upd : (∑ i : Fin m, c' i • r.periods[i]) j =
                (∑ i : Fin m, c i • r.periods[i]) j + r.periods[i₀] j := by
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin m => c' i * r.periods[i] j)
                (Finset.mem_univ i₀)
              have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin m => c i * r.periods[i] j)
                (Finset.mem_univ i₀)
              have her : ∑ i ∈ Finset.univ.erase i₀, c' i * r.periods[i] j =
                  ∑ i ∈ Finset.univ.erase i₀, c i * r.periods[i] j :=
                Finset.sum_congr rfl fun i hi => by
                  dsimp only [c']
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              have hs0 : c' i₀ * r.periods[i₀] j = (c i₀ + 1) * r.periods[i₀] j := by simp [c']
              rw [Nat.add_mul, one_mul] at hs0
              omega
            have hp_eq : r.periods[i₀] j = (r.periods[idx.1]'hlt) j := rfl
            simp only [Pi.add_apply, hsum_upd, hp_eq]; omega
          · refine ihP idx' t' hsm ⟨c, fun j => ?_⟩
            have hj : c_m.cnt j = c₁.cnt j := (hops j).1
            have hc := hcnt j
            simp only [ht0, ht'0, Nat.zero_min, dite_eq_ite, ite_self, add_zero] at hc ⊢
            rw [hj, hc]
        · rcases htr with ⟨rfl, hidxm, ht0, rfl⟩
          have hread := hread_sound h2 hsm hdone
          rw [LinearRep.mem_eval]
          refine ⟨c, ?_⟩
          ext j
          have hj : c_m.cnt j = c₁.cnt j := (hops j).1
          have hrj := congrFun hread j
          have hcj := hcnt j
          simp only [hidxm, lt_irrefl, ↓reduceDIte, add_zero] at hcj
          simpa [hj, hcj] using hrj.symm
  -- Completeness: build a 1-reversal run for any word `w` with `parikh w ∈ r.eval`.
  have hadd_phase : ∀ (v : Fin d → ℕ) (state : Fin (maxStep + 1) → LinPreState m maxStep)
      (hstep_ok : ∀ (t : Fin maxStep) (z : Fin d → Bool),
        M.Tr (state ⟨t.1, Nat.lt_succ_of_lt t.2⟩) none z (state ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
          (addVecOp v t.1))
      (cnt₀ : Fin d → ℕ) (dir₀ : Fin d → CounterDir),
      (∀ j, v j ≤ maxStep) → (∀ j, dir₀ j = .init ∨ dir₀ j = .inc) →
      ∃ dir₁ : Fin d → CounterDir, (∀ j, dir₁ j = .init ∨ dir₁ j = .inc) ∧
        M.Steps ⟨state ⟨0, Nat.zero_lt_succ maxStep⟩, cnt₀, dir₀, 0⟩ []
          ⟨state ⟨maxStep, Nat.lt_succ_self maxStep⟩, cnt₀ + v, dir₁, 0⟩ := by
    intro v state hstep_ok cnt₀ dir₀ hv hdir₀
    have haux : ∀ (t : ℕ) (ht : t ≤ maxStep),
        ∃ dir₁ : Fin d → CounterDir, (∀ j, dir₁ j = .init ∨ dir₁ j = .inc) ∧
          M.Steps ⟨state ⟨0, Nat.zero_lt_succ maxStep⟩, cnt₀, dir₀, 0⟩ []
            ⟨state ⟨t, Nat.lt_succ_of_le ht⟩, fun j => cnt₀ j + min t (v j), dir₁, 0⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨dir₀, hdir₀, by simpa using NCM.Steps.refl (M := M) _⟩
      | succ t ih =>
        intro ht
        obtain ⟨dir₁, hdir₁, hst⟩ := ih (Nat.le_of_succ_le ht)
        let dir₂ : Fin d → CounterDir := fun j =>
          ((addVecOp v t j).nextDirRev (dir₁ j) 0).1
        have hst1 : M.Step ⟨state ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩,
            fun j => cnt₀ j + min t (v j), dir₁, 0⟩ none
            ⟨state ⟨t + 1, Nat.lt_succ_of_le ht⟩, fun j => cnt₀ j + min (t +
              1) (v j), dir₂, 0⟩ := by
          refine ⟨addVecOp v t, hstep_ok ⟨t, by omega⟩ _, fun j => ?_⟩
          refine ⟨?_, ?_, Nat.zero_le _⟩
          · dsimp only [addVecOp]
            split_ifs <;> simp <;> omega
          · dsimp only [dir₂, addVecOp]
            split_ifs
            · rcases hdir₁ j with h | h <;> simp [h]
            · simp
        refine ⟨dir₂, fun j => ?_, by simpa using hst.trans (.step hst1 (.refl _))⟩
        dsimp only [dir₂, addVecOp]
        split_ifs
        · rcases hdir₁ j with h | h <;> simp [h]
        · exact hdir₁ j
    obtain ⟨dir₁, hdir₁, hst⟩ := haux maxStep le_rfl
    have heq : (fun j => cnt₀ j + min maxStep (v j)) = cnt₀ + v := by
      ext j; simp [min_eq_right (hv j)]
    exact ⟨dir₁, hdir₁, heq ▸ hst⟩
  have hread_build : ∀ (w : List α) (dir : Fin d → CounterDir) (rev : Fin d → ℕ),
      (∀ j, (dir j = .init ∧ rev j = 0) ∨ (dir j = .inc ∧ rev j = 0) ∨ (dir j = .dec ∧ rev j ≤ 1)) →
      ∃ cEnd : NCMConfig (LinPreState m maxStep) d,
        M.Steps ⟨.read, fun j => parikh w (e.symm j), dir, rev⟩ w cEnd ∧ cEnd.state = .done := by
    intro w
    induction w with
    | nil =>
      intro dir rev hinv
      have hst0 : M.Step ⟨.read, fun j => parikh ([] : List α) (e.symm j), dir, rev⟩ none
          ⟨.done, 0, dir, rev⟩ := by
        refine ⟨fun _ => .stay, ⟨rfl, fun _ => by simp, rfl⟩,
          fun j => ⟨by simp, rfl, ?_⟩⟩
        dsimp only [M]
        rcases hinv j with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      exact ⟨⟨.done, 0, dir, rev⟩, .step hst0 (.refl _), rfl⟩
    | cons a w ih =>
      intro dir rev hinv
      let ops : Fin d → CounterOp := Function.update (fun _ => .stay) (e a) .dec
      let dir' : Fin d → CounterDir := fun j => ((ops j).nextDirRev (dir j) (rev j)).1
      let rev' : Fin d → ℕ := fun j => ((ops j).nextDirRev (dir j) (rev j)).2
      have hops_ne_inc : ∀ j, ops j ≠ .inc := by
        intro j; dsimp only [ops]
        by_cases hj : j = e a
        · subst hj; simp
        · rw [Function.update_of_ne hj]; simp
      have hstep : M.Step ⟨.read, fun j => parikh (a :: w) (e.symm j), dir, rev⟩ (some a)
          ⟨.read, fun j => parikh w (e.symm j), dir', rev'⟩ := by
        refine ⟨ops, ⟨a, rfl, ?_, rfl⟩, fun j => ⟨?_, rfl, ?_⟩⟩
        · rw [decide_eq_true_eq]
          dsimp only
          rw [parikh_cons, Pi.add_apply, e.symm_apply_apply, parikh_singleton_self]
          omega
        · by_cases hj : j = e a
          · subst hj
            dsimp only
            rw [parikh_cons, Pi.add_apply, e.symm_apply_apply, parikh_singleton_self]
            simp [ops, Nat.add_comm]
          · have hne : e.symm j ≠ a := fun h => hj (by rw [← h, e.apply_symm_apply])
            dsimp only
            rw [parikh_cons, Pi.add_apply, parikh_singleton_ne hne, zero_add]
            simp [ops, Function.update_of_ne hj]
        · dsimp only [M, rev']
          rcases hinv j with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
            cases h : ops j
          all_goals try exact absurd h (hops_ne_inc j)
          all_goals simp [hd, hr]
      have hinv' : ∀ j, (dir' j = .init ∧ rev' j = 0) ∨ (dir' j = .inc ∧ rev' j = 0) ∨
          (dir' j = .dec ∧ rev' j ≤ 1) := by
        intro j; dsimp only [dir', rev']
        rcases hinv j with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩ <;>
          cases h : ops j
        all_goals try exact absurd h (hops_ne_inc j)
        all_goals simp [hd, hr]
      obtain ⟨cEnd, hrest, hdone⟩ := ih dir' rev' hinv'
      exact ⟨cEnd, .step hstep hrest, hdone⟩
  refine mem_ncmFamily_iff.mpr ⟨LinPreState m maxStep, inferInstance, d, M, ?_⟩
  ext w
  rw [NCM.mem_language_iff]
  change ((fun j : Fin d => parikh w (e.symm j)) ∈ r.eval) ↔
    ∃ c : NCMConfig (LinPreState m maxStep) d, M.Steps M.initConfig w c ∧ c.state ∈ M.accept
  constructor
  · intro hw
    rcases LinearRep.mem_eval.mp hw with ⟨c, hc⟩
    have hbase_le : ∀ j, r.base j ≤ maxStep := fun j =>
      le_trans (Finset.le_sup (f := r.base) (Finset.mem_univ j)) (le_max_left _ _)
    obtain ⟨dir₁, hdir₁, hst_base⟩ := hadd_phase r.base LinPreState.base
      (fun t _ => ⟨rfl, rfl, rfl⟩) 0 (fun _ => .init) hbase_le (fun _ => Or.inl rfl)
    simp only [zero_add] at hst_base
    have hto_per0 : M.Step ⟨.base ⟨maxStep, Nat.lt_succ_self maxStep⟩, r.base, dir₁, 0⟩ none
        ⟨.period ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ maxStep⟩, r.base, dir₁, 0⟩ :=
      ⟨fun _ => .stay, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, Nat.zero_le _⟩⟩
    have hst_p0 : M.Steps M.initConfig []
        ⟨.period ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ maxStep⟩, r.base, dir₁, 0⟩ := by
      have hinit : M.initConfig = ⟨.base ⟨0, Nat.zero_lt_succ maxStep⟩, 0, fun _ => .init, 0⟩ := by
        ext <;> simp [M]
      have := hst_base.trans (.step hto_per0 (.refl _))
      simpa [hinit] using this
    -- Loop over periods `0..m-1`.
    have hper_all : ∀ (idx : ℕ) (hidx : idx ≤ m),
        ∃ dir₂ : Fin d → CounterDir, (∀ j, dir₂ j = .init ∨ dir₂ j = .inc) ∧
          M.Steps M.initConfig []
            ⟨.period ⟨idx, Nat.lt_succ_of_le hidx⟩ ⟨0, Nat.zero_lt_succ maxStep⟩,
              r.base + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < idx),
                c i • r.periods[i], dir₂, 0⟩ := by
      intro idx
      induction idx with
      | zero =>
        intro _; refine ⟨dir₁, hdir₁, ?_⟩
        have h0 : (Finset.univ.filter (fun i : Fin m => i.1 < 0)) = ∅ := by ext i; simp
        simpa [h0] using hst_p0
      | succ idx ih =>
        intro hidx
        have hlt : idx < m := by omega
        let i₀ : Fin m := ⟨idx, hlt⟩
        obtain ⟨dir₂, hdir₂, hst₂⟩ := ih (Nat.le_of_succ_le hidx)
        let baseCur := r.base + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < idx),
          c i • r.periods[i]
        -- Add `r.periods[i₀]` exactly `c i₀` times.
        have hloop : ∀ (n : ℕ),
            ∃ dir₃ : Fin d → CounterDir, (∀ j, dir₃ j = .init ∨ dir₃ j = .inc) ∧
              M.Steps ⟨.period ⟨idx, Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)⟩
                ⟨0, Nat.zero_lt_succ maxStep⟩, baseCur, dir₂, 0⟩ []
                ⟨.period ⟨idx, Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)⟩
                  ⟨0, Nat.zero_lt_succ maxStep⟩, baseCur + n • r.periods[i₀], dir₃, 0⟩ := by
          intro n
          induction n with
          | zero => exact ⟨dir₂, hdir₂, by simpa using NCM.Steps.refl (M := M) _⟩
          | succ n ihn =>
            obtain ⟨dir₃, hdir₃, hst₃⟩ := ihn
            have hp_le : ∀ j, r.periods[i₀] j ≤ maxStep := fun j =>
              le_trans (le_trans (Finset.le_sup (f := r.periods[i₀]) (Finset.mem_univ j))
                (Finset.le_sup (f := fun i : Fin m =>
                  (Finset.univ : Finset (Fin d)).sup (r.periods[i])) (Finset.mem_univ i₀)))
                (le_max_right _ _)
            obtain ⟨dir₄, hdir₄, hadd⟩ := hadd_phase (r.periods[i₀])
              (fun t => .period ⟨idx, Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)⟩ t)
              (fun t _ => ⟨rfl, Or.inl ⟨hlt, rfl, rfl, rfl⟩⟩)
              (baseCur + n • r.periods[i₀]) dir₃ hp_le hdir₃
            have hback : M.Step
                ⟨.period ⟨idx, Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)⟩
                  ⟨maxStep, Nat.lt_succ_self maxStep⟩,
                  baseCur + n • r.periods[i₀] + r.periods[i₀], dir₄, 0⟩ none
                ⟨.period ⟨idx, Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)⟩
                  ⟨0, Nat.zero_lt_succ maxStep⟩,
                  baseCur + (n + 1) • r.periods[i₀], dir₄, 0⟩ :=
              ⟨fun _ => .stay, ⟨rfl, Or.inr (Or.inl ⟨hlt, rfl, rfl, rfl, rfl⟩)⟩,
                fun j => ⟨by simp [add_smul, add_assoc], rfl, Nat.zero_le _⟩⟩
            exact ⟨dir₄, hdir₄, by simpa using (hst₃.trans hadd).trans (.step hback (.refl _))⟩
        obtain ⟨dir₃, hdir₃, hst_loop⟩ := hloop (c i₀)
        have hsum_next : baseCur + c i₀ • r.periods[i₀] =
            r.base + ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < idx + 1),
              c i • r.periods[i] := by
          have hfilt : Finset.univ.filter (fun i : Fin m => i.1 < idx + 1) =
              insert i₀ (Finset.univ.filter (fun i : Fin m => i.1 < idx)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀]
            constructor
            · intro h
              by_cases hi : i.1 = idx
              · left; exact Fin.ext hi
              · right; omega
            · rintro (rfl | h)
              · dsimp only; omega
              · omega
          have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin m => i.1 < idx) := by simp [i₀]
          rw [hfilt, Finset.sum_insert hnot]
          dsimp only [baseCur]; abel
        have hadv : M.Step
            ⟨.period ⟨idx, Nat.lt_succ_of_le (Nat.le_of_succ_le hidx)⟩
              ⟨0, Nat.zero_lt_succ maxStep⟩, baseCur + c i₀ • r.periods[i₀], dir₃, 0⟩ none
            ⟨.period ⟨idx + 1, Nat.lt_succ_of_le hidx⟩ ⟨0, Nat.zero_lt_succ maxStep⟩,
              baseCur + c i₀ • r.periods[i₀], dir₃, 0⟩ :=
          ⟨fun _ => .stay, ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩,
            fun _ => ⟨rfl, rfl, Nat.zero_le _⟩⟩
        refine ⟨dir₃, hdir₃, ?_⟩
        rw [← hsum_next]
        simpa using (hst₂.trans hst_loop).trans (.step hadv (.refl _))
    obtain ⟨dir₂, hdir₂, hst_m⟩ := hper_all m le_rfl
    have hall_filt : Finset.univ.filter (fun i : Fin m => i.1 < m) = Finset.univ := by
      ext i; simp
    rw [hall_filt, ← hc] at hst_m
    have hto_read : M.Step ⟨.period ⟨m, Nat.lt_succ_self m⟩ ⟨0, Nat.zero_lt_succ maxStep⟩,
        fun j => parikh w (e.symm j), dir₂, 0⟩ none
        ⟨.read, fun j => parikh w (e.symm j), dir₂, 0⟩ :=
      ⟨fun _ => .stay, ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, Nat.zero_le _⟩⟩
    obtain ⟨cEnd, hread, hdone⟩ := hread_build w dir₂ 0 (fun j => by
      rcases hdir₂ j with h | h
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inl ⟨h, rfl⟩))
    exact ⟨cEnd, by simpa using (hst_m.trans (.step hto_read hread)), hdone⟩
  · rintro ⟨cEnd, hst, hacc⟩
    exact (hgen_sound hst hacc).1 ⟨0, Nat.zero_lt_succ maxStep⟩ rfl
      (fun _ => by simp)

end Papers.arxiv_2212_01301
