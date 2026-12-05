module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Colcombet, Nathanaël Fijalkow,
   Florian Horn, "Playing Safe, Ten Years Later", arXiv:2212.12024,
   https://arxiv.org/abs/2212.12024, DOI: https://doi.org/10.46298/lmcs-20(1:10)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12024.Defs
public import Papers.arxiv_2212_12024.UpperBounds
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# Repaired Lower Bound, Theorem 1 (`thm:main`), and Half-Positionality Corollary

This module formalizes:
1. The unconditional sufficiency direction of the Half-Positionality Corollary (`main.tex:299-303`)
   (no neutral letter required).
2. The sharp repaired Lower Bound Lemma (`main.tex:552-582`) under `HasNeutralLetter W`
   (capturing the uncolored transitions of Figure 2 in Section 2's `c : E → A` arena model),
   proved for every finite antichain as well as as a single finite-degree game for both finite
   and infinite width over a finite alphabet.
3. The sharp repaired Theorem 1 (`thm:main`, `main.tex:286-292`) and Half-Positionality
   Corollary (`main.tex:299-303`) under `HasNeutralLetter W`.

## Main results

* `isHalfPositionalFD_of_isChain`, `isHalfPositional_of_wellFounded_of_isChain`:
  unconditional sufficiency of linear inclusion order on `Res(W)` for half-positionality.
* `lower_bound_finite_antichain_of_neutral`, `posetWidth_le_memFD_of_neutral`,
  `posetWidth_le_mem_of_neutral`, `lower_bound_of_neutral`.
* `memFD_eq_posetWidth_of_neutral`, `mem_eq_posetWidth_of_wellFounded_of_neutral`
  (Theorem 1, `thm:main`, repaired with `HasNeutralLetter`).
* `isHalfPositionalFD_iff_isChain_of_neutral`,
  `isHalfPositional_iff_isChain_of_wellFounded_of_neutral`
  (Half-Positionality Corollary, repaired with `HasNeutralLetter`).
-/

public section

namespace Papers.arxiv_2212_12024

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u v

/-! ### Unconditional Half-Positionality Sufficiency -/

/-- Unconditional sufficiency of the Half-Positionality Corollary over finite-degree arenas
(`main.tex:300`, `⇐` direction, requiring no neutral letter). -/
theorem isHalfPositionalFD_of_isChain {A : Type u} {W : ωLanguage A} (hW : W.IsSafety)
    (hchain : IsChain (· ≤ ·) (residuals W)) : IsHalfPositionalFD.{u, v} W := by
  rw [isHalfPositionalFD_iff_memFD_le_one]
  exact (memFD_le_posetWidth hW).trans (posetWidth_le_one_iff_isChain.2 hchain)

/-- Unconditional sufficiency of the Half-Positionality Corollary over all arenas in the
well-founded case (`main.tex:302`, `⇐` direction, requiring no neutral letter). -/
theorem isHalfPositional_of_wellFounded_of_isChain {A : Type u} {W : ωLanguage A}
    (hW : W.IsSafety) (hwf : WellFounded ((· < ·) : residuals W → residuals W → Prop))
    (hchain : IsChain (· ≤ ·) (residuals W)) : IsHalfPositional.{u, v} W := by
  rw [isHalfPositional_iff_mem_le_one]
  exact (mem_le_posetWidth_of_wellFounded hW hwf).trans (posetWidth_le_one_iff_isChain.2 hchain)

/-! ### Sharp Repaired Lower Bound Under a Neutral Letter (`HasNeutralLetter`) -/

private lemma leftQuotient_neutral_cons {A : Type u} {W : ωLanguage A} {e₀ : A}
    (he₀ : ∀ w : List A, leftQuotient W (w ++ [e₀]) = leftQuotient W w) (w : List A) :
    leftQuotient W (e₀ :: w) = leftQuotient W w := by
  change leftQuotient W ([e₀] ++ w) = leftQuotient W w
  rw [leftQuotient_append]
  have h0 : leftQuotient W [e₀] = W := by
    simpa using he₀ []
  rw [h0]

private inductive LowerBoundVert (k : ℕ) (lens : Fin k → ℕ) : Type
  | root : LowerBoundVert k lens
  | pref : (i : Fin k) → Fin (lens i) → LowerBoundVert k lens
  | merge : LowerBoundVert k lens
  | choice : Fin k → LowerBoundVert k lens
  | ray : Fin k → Fin k → ℕ → LowerBoundVert k lens

private inductive LowerBoundEdge (k : ℕ) (lens : Fin k → ℕ) : Type
  | start : Fin k → LowerBoundEdge k lens
  | pref : (i : Fin k) → Fin (lens i) → LowerBoundEdge k lens
  | choose : Fin k → LowerBoundEdge k lens
  | rayStart : Fin k → Fin k → LowerBoundEdge k lens
  | rayStep : Fin k → Fin k → ℕ → LowerBoundEdge k lens

/-- **Finite-antichain lower bound** (sharp repair of `main.tex:552-582` under `HasNeutralLetter`):
given a `Fin k`-indexed antichain of non-empty left quotients (`1 ≤ k`) of an objective `W` with
a neutral letter, there exists a finite-degree arena `𝒜` (in any universe `v`) and initial vertex
`v₀` where Eve has a winning strategy (using `k` memory states), but no winning strategy using
strictly fewer than `k` memory states. -/
theorem lower_bound_finite_antichain_of_neutral {A : Type u} {W : ωLanguage A}
    (hneut : HasNeutralLetter W) {k : ℕ} (hk : 1 ≤ k) (words : Fin k → List A)
    (hne : ∀ i : Fin k, leftQuotient W (words i) ≠ ⊥)
    (hanti : ∀ i j : Fin k, i ≠ j → ¬ leftQuotient W (words i) ≤ leftQuotient W (words j)) :
    ∃ (𝒜 : Arena.{u, v} A) (_ : 𝒜.FiniteDegree) (v₀ : 𝒜.V),
      EveWins 𝒜 W v₀ ∧
        ∀ (ℳ : Memory.{u, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
          ν.toEveStrategy.IsWinning W v₀ → (k : ℕ∞) ≤ ENat.card ℳ.State := by
  classical
  obtain ⟨e₀, he₀⟩ := hasNeutralLetter_iff.1 hneut
  have hself : ∀ i : Fin k, ∃ ρ : ωSequence A, ρ ∈ leftQuotient W (words i) := by
    intro i
    by_contra hall
    push Not at hall
    exact hne i (ωLanguage.mem_ext fun ρ ↦ by simp [hall ρ])
  have hsep : ∀ i j : Fin k, i ≠ j →
      ∃ ρ : ωSequence A, ρ ∈ leftQuotient W (words i) ∧ ρ ∉ leftQuotient W (words j) := by
    intro i j hij
    have hnot := hanti i j hij
    by_contra hall
    push Not at hall
    apply hnot
    intro ρ hρ
    exact hall ρ hρ
  let rayWord : Fin k → Fin k → ωSequence A := fun i j ↦
    if hij : i = j then (hself i).choose else (hsep i j hij).choose
  have hray_in : ∀ i j : Fin k, rayWord i j ∈ leftQuotient W (words i) := by
    intro i j
    dsimp only [rayWord]
    split_ifs with hij
    · exact (hself i).choose_spec
    · exact (hsep i j hij).choose_spec.1
  have hray_out : ∀ i j : Fin k, i ≠ j → rayWord i j ∉ leftQuotient W (words j) := by
    intro i j hij
    dsimp only [rayWord]
    split_ifs with h
    · exact (hij h).elim
    · exact (hsep i j hij).choose_spec.2
  let lens : Fin k → ℕ := fun i ↦ (words i).length
  let i0 : Fin k := ⟨0, hk⟩
  let src0 : LowerBoundEdge k lens → LowerBoundVert k lens
    | .start _ => .root
    | .pref i p => .pref i p
    | .choose _ => .merge
    | .rayStart j _ => .choice j
    | .rayStep j t n => .ray j t n
  let tgt0 : LowerBoundEdge k lens → LowerBoundVert k lens
    | .start i =>
      if h : 0 < lens i then .pref i ⟨0, h⟩ else .merge
    | .pref i p =>
      if h : p.1 + 1 < lens i then .pref i ⟨p.1 + 1, h⟩ else .merge
    | .choose j => .choice j
    | .rayStart j t => .ray j t 0
    | .rayStep j t n => .ray j t (n + 1)
  let col0 : LowerBoundEdge k lens → A
    | .start _ => e₀
    | .pref i p => (words i)[p.1]'(p.2)
    | .choose _ => e₀
    | .rayStart j t => rayWord j t 0
    | .rayStep j t n => rayWord j t (n + 1)
  let isEve0 : LowerBoundVert k lens → Prop
    | .merge => True
    | _ => False
  let 𝒜 : Arena.{u, v} A :=
    { V := ULift.{v} (LowerBoundVert k lens)
      E := ULift.{v} (LowerBoundEdge k lens)
      src := fun e ↦ ULift.up (src0 e.down)
      tgt := fun e ↦ ULift.up (tgt0 e.down)
      isEve := fun v ↦ isEve0 v.down
      color := fun e ↦ col0 e.down
      noDeadEnd := fun v ↦ by
        cases hv : v.down with
        | root => exact ⟨ULift.up (.start i0), ULift.ext hv.symm⟩
        | pref i p => exact ⟨ULift.up (.pref i p), ULift.ext hv.symm⟩
        | merge => exact ⟨ULift.up (.choose i0), ULift.ext hv.symm⟩
        | choice j => exact ⟨ULift.up (.rayStart j i0), ULift.ext hv.symm⟩
        | ray j t n => exact ⟨ULift.up (.rayStep j t n), ULift.ext hv.symm⟩ }
  have hfd : 𝒜.FiniteDegree := by
    rw [Arena.finiteDegree_iff]
    intro v
    cases hv : v.down with
    | root =>
      have hsub : { e : 𝒜.E | 𝒜.src e = v } ⊆
          Set.range (fun i : Fin k ↦ (ULift.up (.start i) : 𝒜.E)) := by
        intro e he
        cases he_d : e.down with
        | start i => exact ⟨i, ULift.ext he_d.symm⟩
        | pref _ _ | choose _ | rayStart _ _ | rayStep _ _ _ =>
          have h1 := congrArg ULift.down he
          simp [𝒜, src0, hv, he_d] at h1
      exact (Set.finite_range _).subset hsub
    | pref i p =>
      have hsub : { e : 𝒜.E | 𝒜.src e = v } ⊆ {ULift.up (.pref i p)} := by
        intro e he
        simp only [Set.mem_singleton_iff]
        cases he_d : e.down with
        | pref i' p' =>
          have h1 := congrArg ULift.down he
          simp only [𝒜, src0, hv, he_d, LowerBoundVert.pref.injEq] at h1
          rcases h1 with ⟨rfl, hp⟩
          apply ULift.ext
          simpa [he_d] using hp
        | start _ | choose _ | rayStart _ _ | rayStep _ _ _ =>
          have h1 := congrArg ULift.down he
          simp [𝒜, src0, hv, he_d] at h1
      exact (Set.finite_singleton _).subset hsub
    | merge =>
      have hsub : { e : 𝒜.E | 𝒜.src e = v } ⊆
          Set.range (fun j : Fin k ↦ (ULift.up (.choose j) : 𝒜.E)) := by
        intro e he
        cases he_d : e.down with
        | choose j => exact ⟨j, ULift.ext he_d.symm⟩
        | start _ | pref _ _ | rayStart _ _ | rayStep _ _ _ =>
          have h1 := congrArg ULift.down he
          simp [𝒜, src0, hv, he_d] at h1
      exact (Set.finite_range _).subset hsub
    | choice j =>
      have hsub : { e : 𝒜.E | 𝒜.src e = v } ⊆
          Set.range (fun t : Fin k ↦ (ULift.up (.rayStart j t) : 𝒜.E)) := by
        intro e he
        cases he_d : e.down with
        | rayStart j' t =>
          have h1 := congrArg ULift.down he
          simp only [𝒜, src0, hv, he_d, LowerBoundVert.choice.injEq] at h1
          subst h1
          exact ⟨t, ULift.ext he_d.symm⟩
        | start _ | pref _ _ | choose _ | rayStep _ _ _ =>
          have h1 := congrArg ULift.down he
          simp [𝒜, src0, hv, he_d] at h1
      exact (Set.finite_range _).subset hsub
    | ray j t n =>
      have hsub : { e : 𝒜.E | 𝒜.src e = v } ⊆ {ULift.up (.rayStep j t n)} := by
        intro e he
        simp only [Set.mem_singleton_iff]
        cases he_d : e.down with
        | rayStep j' t' n' =>
          have h1 := congrArg ULift.down he
          simp only [𝒜, src0, hv, he_d, LowerBoundVert.ray.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl⟩
          exact ULift.ext he_d
        | start _ | pref _ _ | choose _ | rayStart _ _ =>
          have h1 := congrArg ULift.down he
          simp [𝒜, src0, hv, he_d] at h1
      exact (Set.finite_singleton _).subset hsub
  let v₀ : 𝒜.V := ULift.up .root
  let branchEdges : Fin k → List 𝒜.E := fun i ↦
    ULift.up (.start i) :: List.ofFn (fun p : Fin (lens i) ↦ ULift.up (.pref i p))
  have hbranch_len : ∀ i : Fin k, (branchEdges i).length = lens i + 1 := by
    intro i
    simp [branchEdges]
  have hbranch_colors : ∀ i : Fin k, (branchEdges i).map 𝒜.color = e₀ :: words i := by
    intro i
    simp only [branchEdges, List.map_cons, List.map_ofFn]
    congr 1
    apply List.ext_getElem (by simp [lens])
    intro n hn _
    simp [𝒜, col0]
  let ℳ_win : Memory.{u, v, 0} 𝒜 :=
    { State := Fin k
      init := i0
      update := fun m e ↦
        match e.down with
        | .start i => i
        | _ => m }
  let ν_win : MemoryStrategy 𝒜 ℳ_win :=
    { nextMove := fun v m ↦
        match v.down with
        | .merge => ULift.up (.choose m)
        | _ => (𝒜.noDeadEnd v).choose
      src_nextMove := fun v m hv ↦ by
        rcases v with ⟨vd⟩
        cases vd with
        | merge => rfl
        | root | pref _ _ | choice _ | ray _ _ _ => exact hv.elim }
  have hwin : EveWins 𝒜 W v₀ := by
    refine eveWins_iff.2 ⟨ν_win.toEveStrategy, isWinning_iff_consistent.2 fun π hπ ↦ ?_⟩
    have h0_src : src0 (π 0).down = .root := congrArg ULift.down hπ.isPlayFrom.src_zero
    cases hpi0 : (π 0).down with
    | start i =>
      have hpref : ∀ p : ℕ, (hp : p < lens i) → (π (p + 1)).down = .pref i ⟨p, hp⟩ := by
        intro p
        induction p with
        | zero =>
          intro hp
          have hsrc1 : src0 (π 1).down = tgt0 (π 0).down :=
            congrArg ULift.down (hπ.isPlayFrom.src_succ 0)
          rw [hpi0] at hsrc1
          have htgt0 : tgt0 (.start i) = .pref i ⟨0, hp⟩ := by
            dsimp only [tgt0]; split_ifs; rfl
          rw [htgt0] at hsrc1
          cases h1 : (π 1).down with
          | pref i' p' =>
            rw [h1] at hsrc1
            simp only [src0, LowerBoundVert.pref.injEq] at hsrc1
            rcases hsrc1 with ⟨rfl, hpeq⟩
            congr 1
            exact eq_of_heq hpeq
          | start _ | choose _ | rayStart _ _ | rayStep _ _ _ =>
            rw [h1] at hsrc1; simp [src0] at hsrc1
        | succ p ih =>
          intro hp
          have hp0 : p < lens i := Nat.lt_of_succ_lt hp
          have hprev := ih hp0
          have hsrcp : src0 (π (p + 2)).down = tgt0 (π (p + 1)).down :=
            congrArg ULift.down (hπ.isPlayFrom.src_succ (p + 1))
          rw [hprev] at hsrcp
          have htgtp : tgt0 (.pref i ⟨p, hp0⟩) = .pref i ⟨p + 1, hp⟩ := by
            dsimp only [tgt0]; split_ifs; rfl
          rw [htgtp] at hsrcp
          cases h2 : (π (p + 2)).down with
          | pref i' p' =>
            rw [h2] at hsrcp
            simp only [src0, LowerBoundVert.pref.injEq] at hsrcp
            rcases hsrcp with ⟨rfl, hpeq⟩
            congr 1
            exact eq_of_heq hpeq
          | start _ | choose _ | rayStart _ _ | rayStep _ _ _ =>
            rw [h2] at hsrcp; simp [src0] at hsrcp
      have htake_branch : π.take (lens i + 1) = branchEdges i := by
        apply List.ext_getElem (by simp [hbranch_len])
        intro n hn _
        rw [ωSequence.take_get]
        cases n with
        | zero =>
          apply ULift.ext
          simpa [branchEdges] using hpi0
        | succ p =>
          have hp : p < lens i := by simp at hn; omega
          apply ULift.ext
          simpa [branchEdges] using hpref p hp
      have hsrc_merge : 𝒜.src (π (lens i + 1)) = ULift.up .merge := by
        rw [hπ.isPlayFrom.src_succ (lens i)]
        apply ULift.ext
        change tgt0 (π (lens i)).down = .merge
        cases hlen : lens i with
        | zero =>
          rw [hpi0]
          dsimp only [tgt0]
          split_ifs with h
          · omega
          · rfl
        | succ m =>
          have hm : m < lens i := by omega
          rw [hpref m hm]
          dsimp only [tgt0]
          split_ifs with h
          · omega
          · rfl
      have hmem_i : ℳ_win.updateStar (branchEdges i) = i := by
        have hfold : ∀ (l : List 𝒜.E), (∀ e ∈ l, ∀ j, e.down ≠ .start j) →
            List.foldl ℳ_win.update i l = i := by
          intro l hl
          induction l with
          | nil => rfl
          | cons e rest ih =>
            have he : ℳ_win.update i e = i := by
              cases hed : e.down with
              | start j => exact (hl e (List.mem_cons_self ..) j hed).elim
              | pref _ _ | choose _ | rayStart _ _ | rayStep _ _ _ =>
                simp [ℳ_win, hed]
            simp only [List.foldl_cons, he]
            exact ih (fun x hx ↦ hl x (List.mem_cons_of_mem e hx))
        rw [Memory.updateStar_eq_foldl]
        simp only [branchEdges, List.foldl_cons]
        have h1 : ℳ_win.update ℳ_win.init (ULift.up (.start i)) = i := rfl
        rw [h1]
        apply hfold
        intro e he j
        simp only [List.mem_ofFn] at he
        obtain ⟨p, rfl⟩ := he
        intro hbad
        simp at hbad
      have hchoose : (π (lens i + 1)).down = .choose i := by
        have heve : 𝒜.isEve (𝒜.src (π (lens i + 1))) := by
          rw [hsrc_merge]
          trivial
        have hstep := hπ.step_eve (lens i + 1) heve
        rw [MemoryStrategy.toEveStrategy_next, hsrc_merge, htake_branch, hmem_i] at hstep
        exact congrArg ULift.down hstep
      have hsrc_choice : src0 (π (lens i + 2)).down = .choice i := by
        have h : src0 (π (lens i + 2)).down = tgt0 (π (lens i + 1)).down :=
          congrArg ULift.down (hπ.isPlayFrom.src_succ (lens i + 1))
        rw [h, hchoose]
      cases hray0 : (π (lens i + 2)).down with
      | rayStart j t =>
        rw [hray0] at hsrc_choice
        simp only [src0, LowerBoundVert.choice.injEq] at hsrc_choice
        subst j
        have hray : ∀ n : ℕ, (π (lens i + 3 + n)).down = .rayStep i t n := by
          intro n
          induction n with
          | zero =>
            have h : src0 (π (lens i + 3)).down = tgt0 (π (lens i + 2)).down :=
              congrArg ULift.down (hπ.isPlayFrom.src_succ (lens i + 2))
            rw [hray0] at h
            cases hr : (π (lens i + 3)).down with
            | rayStep j' t' n' =>
              rw [hr] at h
              simp only [src0, tgt0, LowerBoundVert.ray.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rfl
            | start _ | pref _ _ | choose _ | rayStart _ _ =>
              rw [hr] at h; simp [src0, tgt0] at h
          | succ n ih =>
            have h : src0 (π (lens i + 3 + (n + 1))).down = tgt0 (π (lens i + 3 + n)).down :=
              congrArg ULift.down (hπ.isPlayFrom.src_succ (lens i + 3 + n))
            rw [ih] at h
            cases hr : (π (lens i + 3 + (n + 1))).down with
            | rayStep j' t' n' =>
              rw [hr] at h
              simp only [src0, tgt0, LowerBoundVert.ray.injEq] at h
              rcases h with ⟨rfl, rfl, rfl⟩
              rfl
            | start _ | pref _ _ | choose _ | rayStart _ _ =>
              rw [hr] at h; simp [src0, tgt0] at h
        have hcol_eq : π.map 𝒜.color = ((e₀ :: words i) ++ [e₀]) ++ω rayWord i t := by
          apply ωSequence.ext
          intro n
          by_cases h1 : n < lens i + 1
          · have h1' : n < ((e₀ :: words i) ++ [e₀]).length := by
              dsimp only [lens] at h1
              simp
              omega
            rw [ωSequence.get_append_left n ((e₀ :: words i) ++ [e₀]) (rayWord i t) h1']
            have hlt_pre : n < (e₀ :: words i).length := by
              dsimp only [lens] at h1
              simpa using h1
            rw [List.getElem_append_left hlt_pre]
            have htake_get : ((π.take (lens i + 1)).map 𝒜.color)[n]'(by simp; omega) =
                (π.map 𝒜.color) n := by
              rw [List.getElem_map, ωSequence.take_get]
              rfl
            rw [← htake_get]
            have hcol_br : (π.take (lens i + 1)).map 𝒜.color = e₀ :: words i := by
              rw [htake_branch, hbranch_colors]
            simp only [hcol_br]
          · by_cases h2 : n = lens i + 1
            · subst h2
              have hlen_eq : (e₀ :: words i).length = lens i + 1 := by simp [lens]
              have h2' : lens i + 1 < ((e₀ :: words i) ++ [e₀]).length := by simp [lens]
              rw [ωSequence.get_append_left (lens i + 1)
                    ((e₀ :: words i) ++ [e₀]) (rayWord i t) h2',
                List.getElem_append_right (by rw [hlen_eq])]
              simp only [hlen_eq, Nat.sub_self, List.getElem_singleton]
              change col0 (π (lens i + 1)).down = e₀
              rw [hchoose]
            · have hge : lens i + 2 ≤ n := by omega
              have hlen_full : ((e₀ :: words i) ++ [e₀]).length = lens i + 2 := by simp [lens]
              rw [ωSequence.get_append_right' (by rw [hlen_full]; exact hge), hlen_full]
              rcases eq_or_lt_of_le hge with rfl | hgt
              · simp only [Nat.sub_self]
                change col0 (π (lens i + 2)).down = rayWord i t 0
                rw [hray0]
              · obtain ⟨m, rfl⟩ : ∃ m, n = lens i + 3 + m := ⟨n - (lens i + 3), by omega⟩
                have hsub : lens i + 3 + m - (lens i + 2) = m + 1 := by omega
                rw [hsub]
                change col0 (π (lens i + 3 + m)).down = rayWord i t (m + 1)
                rw [hray m]
        rw [hcol_eq]
        have hmem : rayWord i t ∈ leftQuotient W ((e₀ :: words i) ++ [e₀]) := by
          rw [he₀ (e₀ :: words i), leftQuotient_neutral_cons he₀ (words i)]
          exact hray_in i t
        exact mem_leftQuotient.1 hmem
      | start _ | pref _ _ | choose _ | rayStep _ _ _ =>
        rw [hray0] at hsrc_choice; simp [src0] at hsrc_choice
    | pref _ _ | choose _ | rayStart _ _ | rayStep _ _ _ =>
      rw [hpi0] at h0_src; simp [src0] at h0_src
  -- No winning strategy uses strictly fewer than `k` memory states
  refine ⟨𝒜, hfd, v₀, hwin, fun ℳ ν hν ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hfin : Finite ℳ.State := by
    by_contra hinf
    have : Infinite ℳ.State := not_finite_iff_infinite.1 hinf
    rw [ENat.card_eq_top_of_infinite] at hlt
    exact not_top_lt hlt
  have : Fintype ℳ.State := Fintype.ofFinite ℳ.State
  have hcard_lt : Fintype.card ℳ.State < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]
    have h1 : (Fintype.card ℳ.State : ℕ∞) < k := by
      simpa [ENat.card_eq_coe_fintype_card] using hlt
    exact_mod_cast h1
  obtain ⟨i₁, i₂, hi_ne, hmem_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin k ↦ ℳ.updateStar (branchEdges i)) hcard_lt
  set m := ℳ.updateStar (branchEdges i₁)
  have hsrc_nu : src0 (ν.nextMove (ULift.up .merge) m).down = .merge :=
    congrArg ULift.down (ν.src_nextMove (ULift.up .merge) m trivial)
  cases hnu : (ν.nextMove (ULift.up .merge) m).down with
  | choose r =>
    have hex : ∃ i : Fin k, i ≠ r ∧ ℳ.updateStar (branchEdges i) = m := by
      by_cases h1 : i₁ = r
      · exact ⟨i₂, fun h2 ↦ hi_ne (h1.trans h2.symm), hmem_eq.symm⟩
      · exact ⟨i₁, h1, rfl⟩
    obtain ⟨i, hir, hmi⟩ := hex
    let tailPlay : ωSequence 𝒜.E :=
      ULift.up (.choose r) ::ω
        (ULift.up (.rayStart r i) ::ω ⟨fun n ↦ ULift.up (.rayStep r i n)⟩)
    let π : ωSequence 𝒜.E := branchEdges i ++ω tailPlay
    have hplay : 𝒜.IsPlayFrom v₀ π := by
      rw [Arena.isPlayFrom_iff]
      refine ⟨?_, fun n ↦ ?_⟩
      · have h0 : π 0 = (branchEdges i)[0]'(by rw [hbranch_len]; omega) :=
          ωSequence.get_append_left 0 (branchEdges i) tailPlay (by rw [hbranch_len]; omega)
        rw [h0]
        rfl
      · by_cases hn1 : n + 1 < lens i + 1
        · have hn0 : n < lens i + 1 := Nat.lt_of_succ_lt hn1
          have hget1 : π (n + 1) = (branchEdges i)[n + 1]'(by rw [hbranch_len]; exact hn1) :=
            ωSequence.get_append_left (n + 1) (branchEdges i) tailPlay
              (by rw [hbranch_len]; exact hn1)
          have hget0 : π n = (branchEdges i)[n]'(by rw [hbranch_len]; exact hn0) :=
            ωSequence.get_append_left n (branchEdges i) tailPlay (by rw [hbranch_len]; exact hn0)
          rw [hget1, hget0]
          cases n with
          | zero =>
            apply ULift.ext
            simp only [branchEdges, List.getElem_cons_succ, List.getElem_cons_zero,
              List.getElem_ofFn, 𝒜, src0, tgt0]
            split_ifs
            · rfl
            · omega
          | succ p =>
            apply ULift.ext
            simp only [branchEdges, List.getElem_cons_succ, List.getElem_ofFn, 𝒜, src0, tgt0]
            split_ifs
            · rfl
            · omega
        · by_cases hn2 : n + 1 = lens i + 1
          · have hn0 : n = lens i := by omega
            subst hn0
            have hget0 : π (lens i) = (branchEdges i)[lens i]'(by rw [hbranch_len]; omega) :=
              ωSequence.get_append_left (lens i) (branchEdges i) tailPlay
                (by rw [hbranch_len]; omega)
            have hright : π (lens i + 1) = tailPlay 0 := by
              change (branchEdges i ++ω tailPlay) (lens i + 1) = tailPlay 0
              rw [← hbranch_len i, ωSequence.get_append_length]
            rw [hget0, hright]
            apply ULift.ext
            by_cases h0 : lens i = 0
            · have hlast : (branchEdges i)[lens i]'(by rw [hbranch_len]; omega) =
                  ULift.up (.start i) := by
                simp [branchEdges, h0]
              rw [hlast]
              simp only [tailPlay, ωSequence.get_zero_cons, 𝒜, src0, tgt0]
              split_ifs with h
              · omega
              · rfl
            · obtain ⟨p, hp⟩ : ∃ p, lens i = p + 1 := Nat.exists_eq_succ_of_ne_zero h0
              have hp_lt : p < lens i := by omega
              have hlast : (branchEdges i)[lens i]'(by rw [hbranch_len]; omega) =
                  ULift.up (.pref i ⟨p, hp_lt⟩) := by
                have hidx : (branchEdges i)[p + 1]'(by rw [hbranch_len]; omega) =
                    ULift.up (.pref i ⟨p, hp_lt⟩) := by
                  simp [branchEdges]
                convert hidx using 2
              rw [hlast]
              simp only [tailPlay, ωSequence.get_zero_cons, 𝒜, src0, tgt0]
              split_ifs with h
              · omega
              · rfl
          · have hge : lens i + 1 ≤ n := by omega
            have hge1 : lens i + 1 ≤ n + 1 := by omega
            have hget1 : π (n + 1) = tailPlay (n + 1 - (branchEdges i).length) :=
              ωSequence.get_append_right' (by rw [hbranch_len]; exact hge1)
            have hget0 : π n = tailPlay (n - (branchEdges i).length) :=
              ωSequence.get_append_right' (by rw [hbranch_len]; exact hge)
            rw [hget1, hget0, hbranch_len]
            obtain ⟨d, hd⟩ : ∃ d, n = lens i + 1 + d := ⟨n - (lens i + 1), by omega⟩
            subst hd
            have hsub0 : lens i + 1 + d - (lens i + 1) = d := by omega
            have hsub1 : lens i + 1 + d + 1 - (lens i + 1) = d + 1 := by omega
            rw [hsub0, hsub1]
            cases d with
            | zero => rfl
            | succ d =>
              cases d with
              | zero => rfl
              | succ d => rfl
    have hcons : PlayConsistentWith 𝒜 v₀ ν.toEveStrategy π := by
      rw [playConsistentWith_iff]
      refine ⟨hplay, fun n hn ↦ ?_⟩
      by_cases h1 : n < lens i + 1
      · exfalso
        have hget : π n = (branchEdges i)[n]'(by rw [hbranch_len]; exact h1) :=
          ωSequence.get_append_left n (branchEdges i) tailPlay (by rw [hbranch_len]; exact h1)
        rw [hget] at hn
        cases n with
        | zero => exact hn
        | succ p =>
          simp only [branchEdges, List.getElem_cons_succ, List.getElem_ofFn, 𝒜, src0,
            isEve0] at hn
      · by_cases h2 : n = lens i + 1
        · subst h2
          have htake : π.take (lens i + 1) = branchEdges i := by
            change (branchEdges i ++ω tailPlay).take (lens i + 1) = branchEdges i
            rw [← hbranch_len i, ωSequence.take_append_of_le_length (branchEdges i).length
              (branchEdges i) tailPlay le_rfl, List.take_of_length_le le_rfl]
          have hget : π (lens i + 1) = ULift.up (.choose r) := by
            change (branchEdges i ++ω tailPlay) (lens i + 1) = ULift.up (.choose r)
            rw [← hbranch_len i]
            exact ωSequence.get_append_length (branchEdges i) tailPlay
          rw [MemoryStrategy.toEveStrategy_next, htake, hmi, hget]
          have hsrc_eq : 𝒜.src (ULift.up (.choose r)) = ULift.up .merge := rfl
          rw [hsrc_eq]
          exact ULift.ext hnu.symm
        · exfalso
          have hge : lens i + 2 ≤ n := by omega
          have hget : π n = tailPlay (n - (lens i + 1)) := by
            rw [← hbranch_len i]
            exact ωSequence.get_append_right' (by rw [hbranch_len]; omega)
          rw [hget] at hn
          obtain ⟨d, hd⟩ : ∃ d, n - (lens i + 1) = d + 1 := ⟨n - (lens i + 2), by omega⟩
          rw [hd] at hn
          cases d with
          | zero => exact hn
          | succ d => exact hn
    have hwin_pi : π.map 𝒜.color ∈ W := (isWinning_iff_consistent.1 hν) π hcons
    have hcol_pi : π.map 𝒜.color = (e₀ :: words i ++ [e₀]) ++ω rayWord r i := by
      have htail_col : tailPlay.map 𝒜.color = [e₀] ++ω rayWord r i := by
        apply ωSequence.ext
        intro n
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ n => rfl
      rw [ωSequence.map_append_ωSequence, hbranch_colors, htail_col,
        ← ωSequence.append_append_ωSequence]
    rw [hcol_pi] at hwin_pi
    have hmem : rayWord r i ∈ leftQuotient W (e₀ :: words i ++ [e₀]) := mem_leftQuotient.2 hwin_pi
    rw [he₀ (e₀ :: words i), leftQuotient_neutral_cons he₀ (words i)] at hmem
    exact hray_out r i (Ne.symm hir) hmem
  | start _ | pref _ _ | rayStart _ _ | rayStep _ _ _ =>
    rw [hnu] at hsrc_nu; simp [src0] at hsrc_nu

/-- **Lower bound inequality** (sharp repair of `main.tex:556` under `HasNeutralLetter`):
for every objective `W` with a neutral letter, `posetWidth (residuals W) ≤ memFD W`. -/
theorem posetWidth_le_memFD_of_neutral {A : Type u} {W : ωLanguage A}
    (hneut : HasNeutralLetter W) :
    posetWidth (residuals W) ≤ memFD.{u, v} W := by
  classical
  rw [posetWidth_le_iff]
  intro t ht hanti
  by_cases htop : memFD.{u, v} W = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
  by_contra hgt
  push Not at hgt
  rw [← hm] at hgt
  have hsucc : ((m + 1 : ℕ) : ℕ∞) ≤ t.encard := Order.add_one_le_of_lt hgt
  obtain ⟨s, hst, hscard⟩ := Set.exists_subset_encard_eq hsucc
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hscard
  let fs : Finset (ωLanguage A) := hfin.toFinset
  have hfs_card : fs.card = m + 1 := by
    have : (fs.card : ℕ∞) = (m + 1 : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      exact hscard
    exact Nat.cast_injective this
  let eqv : Fin (m + 1) ≃ fs := (Fin.castOrderIso hfs_card.symm).toEquiv.trans fs.equivFin.symm
  have hmem_res : ∀ i : Fin (m + 1), (eqv i).1 ∈ residuals W := fun i ↦
    ht (hst ((Set.Finite.mem_toFinset hfin).1 (eqv i).2))
  let words : Fin (m + 1) → List A := fun i ↦ (mem_residuals_iff.1 (hmem_res i)).2.choose
  have hwords_eq : ∀ i : Fin (m + 1), leftQuotient W (words i) = (eqv i).1 :=
    fun i ↦ (mem_residuals_iff.1 (hmem_res i)).2.choose_spec.symm
  have hne : ∀ i : Fin (m + 1), leftQuotient W (words i) ≠ ⊥ := fun i ↦
    hwords_eq i ▸ ne_bot_of_mem_residuals (hmem_res i)
  have hanti' : ∀ i j : Fin (m + 1), i ≠ j →
      ¬ leftQuotient W (words i) ≤ leftQuotient W (words j) := by
    intro i j hij
    rw [hwords_eq i, hwords_eq j]
    have hval_ne : (eqv i).1 ≠ (eqv j).1 := fun h ↦ hij (eqv.injective (Subtype.ext h))
    exact hanti (hst ((Set.Finite.mem_toFinset hfin).1 (eqv i).2))
      (hst ((Set.Finite.mem_toFinset hfin).1 (eqv j).2)) hval_ne
  obtain ⟨𝒜, hfd, v₀, hwin, hlb⟩ :=
    lower_bound_finite_antichain_of_neutral.{u, v} hneut (Nat.succ_pos m) words hne hanti'
  have hle_game : ((m + 1 : ℕ) : ℕ∞) ≤ gameMem 𝒜 W v₀ := le_gameMem_iff.2 hlb
  have hle_fd : ((m + 1 : ℕ) : ℕ∞) ≤ memFD.{u, v} W :=
    hle_game.trans (gameMem_le_memFD 𝒜 hfd v₀ hwin)
  rw [← hm] at hle_fd
  have : m + 1 ≤ m := by exact_mod_cast hle_fd
  omega

/-- Lower bound inequality for `mem(W)` under `HasNeutralLetter`. -/
theorem posetWidth_le_mem_of_neutral {A : Type u} {W : ωLanguage A}
    (hneut : HasNeutralLetter W) :
    posetWidth (residuals W) ≤ mem.{u, v} W :=
  (posetWidth_le_memFD_of_neutral hneut).trans (memFD_le_mem W)

/-! ### Single-Game Lower Bound for Both Finite and Infinite Width (`[Finite A]`) -/

private lemma exists_step_infinite_width {A : Type u} [Finite A] {L : ωLanguage A}
    (hinf : posetWidth (residuals L) = ⊤) :
    ∃ a : A, posetWidth (residuals (stepQuotient L a)) = ⊤ := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_contra hnone
  push Not at hnone
  let bound : A → ℕ := fun a ↦ (ENat.ne_top_iff_exists.1 (hnone a)).choose
  have hbound : ∀ a : A, posetWidth (residuals (stepQuotient L a)) = (bound a : ℕ∞) :=
    fun a ↦ (ENat.ne_top_iff_exists.1 (hnone a)).choose_spec.symm
  let B : ℕ := 1 + ∑ a : A, bound a
  have hleB : posetWidth (residuals L) ≤ B := by
    rw [posetWidth_le_nat_iff]
    intro t ht hanti
    have hsub : t ⊆ insert L (Finset.univ.biUnion fun a : A ↦
        t.filter (fun X ↦ X ∈ residuals (stepQuotient L a))) := by
      intro X hXt
      have hXres : X ∈ residuals L := ht hXt
      obtain ⟨hXne, w, rfl⟩ := mem_residuals_iff.1 hXres
      cases w with
      | nil =>
        rw [leftQuotient_nil]
        exact Finset.mem_insert_self L _
      | cons a w' =>
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨a, Finset.mem_univ a, Finset.mem_filter.2 ⟨hXt, ?_⟩⟩
        rw [mem_residuals_iff]
        refine ⟨hXne, w', ?_⟩
        change leftQuotient L ([a] ++ w') = leftQuotient (stepQuotient L a) w'
        rw [leftQuotient_append, stepQuotient_eq_leftQuotient]
    have hcard_le : t.card ≤ 1 + ∑ a : A,
        (t.filter (fun X ↦ X ∈ residuals (stepQuotient L a))).card := by
      calc
        t.card ≤ (insert L (Finset.univ.biUnion fun a : A ↦
            t.filter (fun X ↦ X ∈ residuals (stepQuotient L a)))).card :=
          Finset.card_le_card hsub
        _ ≤ 1 + (Finset.univ.biUnion fun a : A ↦
            t.filter (fun X ↦ X ∈ residuals (stepQuotient L a))).card := by
          have := Finset.card_insert_le L (Finset.univ.biUnion fun a : A ↦
            t.filter (fun X ↦ X ∈ residuals (stepQuotient L a)))
          omega
        _ ≤ 1 + ∑ a : A, (t.filter (fun X ↦ X ∈ residuals (stepQuotient L a))).card := by
          gcongr
          exact Finset.card_biUnion_le
    refine hcard_le.trans (Nat.add_le_add_left (Finset.sum_le_sum fun a _ ↦ ?_) 1)
    have hfa_sub : ((t.filter (fun X ↦ X ∈ residuals (stepQuotient L a))) : Set (ωLanguage A)) ⊆
        residuals (stepQuotient L a) := by
      intro X hX
      exact (Finset.mem_filter.1 hX).2
    have hfa_anti : IsAntichain (· ≤ ·)
        ((t.filter (fun X ↦ X ∈ residuals (stepQuotient L a))) : Set (ωLanguage A)) :=
      hanti.subset (by intro X hX; exact (Finset.mem_filter.1 hX).1)
    exact (posetWidth_le_nat_iff.1 (le_of_eq (hbound a))) _ hfa_sub hfa_anti
  rw [hinf] at hleB
  exact absurd hleB (by simp)

private lemma exists_antichain_words_of_le_posetWidth {A : Type u} {W : ωLanguage A} {k : ℕ}
    (hk : (k : ℕ∞) ≤ posetWidth (residuals W)) :
    ∃ words : Fin k → List A,
      (∀ i, leftQuotient W (words i) ≠ ⊥) ∧
      (∀ i j, i ≠ j → ¬ leftQuotient W (words i) ≤ leftQuotient W (words j)) := by
  classical
  cases k with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m =>
    have hnot : ¬ posetWidth (residuals W) ≤ (m : ℕ) := by
      intro hle
      have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ m := hk.trans hle
      have : m + 1 ≤ m := by exact_mod_cast h1
      omega
    rw [posetWidth_le_nat_iff] at hnot
    push Not at hnot
    obtain ⟨t, ht_sub, ht_anti, ht_gt⟩ := hnot
    obtain ⟨s, hst, hscard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt ht_gt)
    let eqv : Fin (m + 1) ≃ s := (Fin.castOrderIso hscard.symm).toEquiv.trans s.equivFin.symm
    have hmem : ∀ i : Fin (m + 1), (eqv i).1 ∈ residuals W := fun i ↦ ht_sub (hst (eqv i).2)
    let words : Fin (m + 1) → List A := fun i ↦ (mem_residuals_iff.1 (hmem i)).2.choose
    have hwords_eq : ∀ i, leftQuotient W (words i) = (eqv i).1 :=
      fun i ↦ (mem_residuals_iff.1 (hmem i)).2.choose_spec.symm
    refine ⟨words, fun i ↦ hwords_eq i ▸ ne_bot_of_mem_residuals (hmem i), fun i j hij ↦ ?_⟩
    rw [hwords_eq i, hwords_eq j]
    exact ht_anti (hst (eqv i).2) (hst (eqv j).2) (fun h ↦ hij (eqv.injective (Subtype.ext h)))

/-- **Repaired Lower Bound Lemma (`main.tex:552-557`)** under `HasNeutralLetter W` (for both
finite and infinite width over a finite alphabet `A`): there exists a single finite-degree game
`(𝒜, W)` and initial vertex `v₀` where Eve wins, yet no winning strategy uses strictly fewer than
`posetWidth (residuals W)` memory states. -/
theorem lower_bound_of_neutral {A : Type u} [Finite A] {W : ωLanguage A}
    (hW : W.IsSafety) (hW_ne : W ≠ ⊥) (hneut : HasNeutralLetter W) :
    ∃ (𝒜 : Arena.{u, v} A) (_ : 𝒜.FiniteDegree) (v₀ : 𝒜.V),
      EveWins 𝒜 W v₀ ∧
        ∀ (ℳ : Memory.{u, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
          ν.toEveStrategy.IsWinning W v₀ →
            posetWidth (residuals W) ≤ ENat.card ℳ.State := by
  classical
  by_cases htop : posetWidth (residuals W) = ⊤
  · obtain ⟨e₀, he₀⟩ := hasNeutralLetter_iff.1 hneut
    let stepInf : { L : ωLanguage A // posetWidth (residuals L) = ⊤ } →
        A × { L : ωLanguage A // posetWidth (residuals L) = ⊤ } := fun L ↦
      let a := (exists_step_infinite_width L.2).choose
      (a, ⟨stepQuotient L.1 a, (exists_step_infinite_width L.2).choose_spec⟩)
    let chain : ℕ → { L : ωLanguage A // posetWidth (residuals L) = ⊤ } :=
      Nat.rec ⟨W, htop⟩ fun _ L ↦ (stepInf L).2
    let seq : ωSequence A := ⟨fun n ↦ (stepInf (chain n)).1⟩
    have hchain_eq : ∀ n : ℕ, (chain n).1 = leftQuotient W (seq.take n) := by
      intro n
      induction n with
      | zero => exact (leftQuotient_nil W).symm
      | succ n ih =>
        change stepQuotient (chain n).1 (seq n) = leftQuotient W (seq.take (n + 1))
        rw [ih, stepQuotient_leftQuotient, ωSequence.concat_take_get]
    have hseq_in_W : seq ∈ W := by
      rw [mem_iff_forall_leftQuotient_ne_bot hW]
      intro n hbot
      have hinf := (chain n).2
      rw [hchain_eq n, hbot] at hinf
      have hempty : residuals (⊥ : ωLanguage A) = ∅ := by
        ext L
        rw [mem_residuals_iff]
        simp only [Set.mem_empty_iff_false, iff_false, not_and, not_exists]
        intro hne w hEq
        apply hne
        rw [hEq]
        apply ωLanguage.mem_ext
        intro ρ
        simp [mem_leftQuotient]
      rw [hempty, posetWidth_empty] at hinf
      exact absurd hinf (by decide)
    have hsubgame : ∀ n : ℕ,
        ∃ (𝒢 : Arena.{u, v} A) (_ : 𝒢.FiniteDegree) (s : 𝒢.V),
          EveWins 𝒢 (chain n).1 s ∧
            ∀ (ℳ : Memory.{u, v, v} 𝒢) (ν : MemoryStrategy 𝒢 ℳ),
              ν.toEveStrategy.IsWinning (chain n).1 s →
                ((n + 1 : ℕ) : ℕ∞) ≤ ENat.card ℳ.State := by
      intro n
      have hneut_n : HasNeutralLetter (chain n).1 := by
        rw [hasNeutralLetter_iff]
        refine ⟨e₀, fun w ↦ ?_⟩
        rw [hchain_eq n, ← leftQuotient_append, ← leftQuotient_append, ← List.append_assoc]
        exact he₀ (seq.take n ++ w)
      obtain ⟨words, hne_w, hanti_w⟩ :=
        exists_antichain_words_of_le_posetWidth (k := n + 1) ((chain n).2 ▸ le_top)
      exact lower_bound_finite_antichain_of_neutral.{u, v} hneut_n (Nat.succ_pos n)
        words hne_w hanti_w
    let 𝒢 : ℕ → Arena.{u, v} A := fun n ↦ (hsubgame n).choose
    have h𝒢_fd : ∀ n, (𝒢 n).FiniteDegree := fun n ↦ (hsubgame n).choose_spec.choose
    let s : ∀ n, (𝒢 n).V := fun n ↦ (hsubgame n).choose_spec.choose_spec.choose
    have h𝒢_win : ∀ n, EveWins (𝒢 n) (chain n).1 (s n) :=
      fun n ↦ (hsubgame n).choose_spec.choose_spec.choose_spec.1
    have h𝒢_lb : ∀ n (ℳ : Memory.{u, v, v} (𝒢 n)) (ν : MemoryStrategy (𝒢 n) ℳ),
        ν.toEveStrategy.IsWinning (chain n).1 (s n) → ((n + 1 : ℕ) : ℕ∞) ≤ ENat.card ℳ.State :=
      fun n ↦ (hsubgame n).choose_spec.choose_spec.choose_spec.2
    let V_tot : Type v := ULift.{v} ℕ ⊕ Σ n : ULift.{v} ℕ, (𝒢 n.down).V
    let E_tot : Type v := ULift.{v} ℕ ⊕ ULift.{v} ℕ ⊕ Σ n : ULift.{v} ℕ, (𝒢 n.down).E
    let src_tot : E_tot → V_tot
      | .inl n => .inl n
      | .inr (.inl n) => .inl n
      | .inr (.inr ⟨n, e⟩) => .inr ⟨n, (𝒢 n.down).src e⟩
    let tgt_tot : E_tot → V_tot
      | .inl n => .inl (ULift.up (n.down + 1))
      | .inr (.inl n) => .inr ⟨n, s n.down⟩
      | .inr (.inr ⟨n, e⟩) => .inr ⟨n, (𝒢 n.down).tgt e⟩
    let isEve_tot : V_tot → Prop
      | .inl _ => False
      | .inr ⟨n, x⟩ => (𝒢 n.down).isEve x
    let col_tot : E_tot → A
      | .inl n => seq n.down
      | .inr (.inl _) => e₀
      | .inr (.inr ⟨n, e⟩) => (𝒢 n.down).color e
    let 𝒜 : Arena.{u, v} A :=
      { V := V_tot
        E := E_tot
        src := src_tot
        tgt := tgt_tot
        isEve := isEve_tot
        color := col_tot
        noDeadEnd := fun x ↦ by
          cases x with
          | inl n => exact ⟨.inl n, rfl⟩
          | inr nx =>
            obtain ⟨e, he⟩ := (𝒢 nx.1.down).noDeadEnd nx.2
            exact ⟨.inr (.inr ⟨nx.1, e⟩), by simp [src_tot, he]⟩ }
    have hfd_tot : 𝒜.FiniteDegree := by
      rw [Arena.finiteDegree_iff]
      intro x
      cases x with
      | inl n =>
        have hsub : { e : 𝒜.E | 𝒜.src e = .inl n } ⊆ {.inl n, .inr (.inl n)} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          rcases e with m | m | ⟨m, e'⟩
          · have : m = n := Sum.inl.inj he
            exact Or.inl (by rw [this])
          · have : m = n := Sum.inl.inj he
            exact Or.inr (by rw [this])
          · simp [𝒜, src_tot] at he
        exact (Set.toFinite _).subset hsub
      | inr nx =>
        obtain ⟨n, y⟩ := nx
        have hfin_y := (Arena.finiteDegree_iff.1 (h𝒢_fd n.down)) y
        have hsub : { e : 𝒜.E | 𝒜.src e = .inr ⟨n, y⟩ } ⊆
            (fun e' : (𝒢 n.down).E ↦ (Sum.inr (Sum.inr ⟨n, e'⟩) : 𝒜.E)) ''
              { e' : (𝒢 n.down).E | (𝒢 n.down).src e' = y } := by
          intro e he
          rcases e with m | m | ⟨m, e'⟩
          · simp [𝒜, src_tot] at he
          · simp [𝒜, src_tot] at he
          · rcases m with ⟨m⟩
            rcases n with ⟨n⟩
            have h1 := Sigma.mk.inj_iff.1 (Sum.inr.inj he)
            have hmn : m = n := ULift.up.inj h1.1
            subst hmn
            exact ⟨e', eq_of_heq h1.2, rfl⟩
        exact (hfin_y.image _).subset hsub
    let σ_sub : ∀ n, EveStrategy (𝒢 n) := fun n ↦ (eveWins_iff.1 (h𝒢_win n)).choose
    have hσ_sub : ∀ n, (σ_sub n).IsWinning (chain n).1 (s n) :=
      fun n ↦ (eveWins_iff.1 (h𝒢_win n)).choose_spec
    let extractSub : ∀ (n : ℕ), List 𝒜.E → List (𝒢 n).E := fun n h ↦
      h.filterMap fun e ↦
        match e with
        | .inr (.inr ⟨m, e'⟩) =>
          if hm : m.down = n then some (hm ▸ e') else none
        | _ => none
    let σ_tot : EveStrategy 𝒜 :=
      { next := fun h x ↦
          match x with
          | .inl n => .inl n
          | .inr ⟨n, y⟩ => .inr (.inr ⟨n, (σ_sub n.down).next (extractSub n.down h) y⟩)
        src_next := fun h x hx ↦ by
          cases x with
          | inl _ => exact hx.elim
          | inr nx =>
            obtain ⟨n, y⟩ := nx
            simp only [𝒜, src_tot]
            congr 1
            exact Sigma.ext rfl (heq_of_eq ((σ_sub n.down).src_next _ y hx)) }
    have hwin_tot : EveWins 𝒜 W (.inl (ULift.up 0)) := by
      refine eveWins_iff.2 ⟨σ_tot, isWinning_iff_consistent.2 fun π hπ ↦ ?_⟩
      by_cases hall_ray : ∀ k : ℕ, π k = .inl (ULift.up k)
      · have hmap : π.map 𝒜.color = seq := by
          ext k
          simp [ωSequence.get_map, hall_ray k, 𝒜, col_tot]
        rwa [hmap]
      · push Not at hall_ray
        let n := Nat.find hall_ray
        have hlt_ray : ∀ k < n, π k = .inl (ULift.up k) := fun k hk ↦
          not_not.1 (Nat.find_min hall_ray hk)
        have hsrc_n : 𝒜.src (π n) = .inl (ULift.up n) := by
          cases hn0 : n with
          | zero => exact hπ.isPlayFrom.src_zero
          | succ m =>
            rw [hπ.isPlayFrom.src_succ m, hlt_ray m (by omega)]
        have hbranch_n : π n = .inr (.inl (ULift.up n)) := by
          rcases hpn : π n with m | m | ⟨m, e'⟩
          · rw [hpn] at hsrc_n
            have hm : m = ULift.up n := Sum.inl.inj hsrc_n
            exact (Nat.find_spec hall_ray (by rw [hpn, hm])).elim
          · rw [hpn] at hsrc_n
            have hm : m = ULift.up n := Sum.inl.inj hsrc_n
            rw [hm]
          · rw [hpn] at hsrc_n
            simp [𝒜, src_tot] at hsrc_n
        have hstay_n : ∀ d : ℕ, ∃ e' : (𝒢 n).E, π (n + 1 + d) = .inr (.inr ⟨ULift.up n, e'⟩) := by
          intro d
          induction d with
          | zero =>
            have hsrc := hπ.isPlayFrom.src_succ n
            rw [hbranch_n] at hsrc
            rcases hp : π (n + 1) with m | m | ⟨m, e'⟩
            · rw [hp] at hsrc; simp [𝒜, src_tot, tgt_tot] at hsrc
            · rw [hp] at hsrc; simp [𝒜, src_tot, tgt_tot] at hsrc
            · rw [hp] at hsrc
              rcases m with ⟨m⟩
              have h1 := Sigma.mk.inj_iff.1 (Sum.inr.inj hsrc)
              have hmn : m = n := ULift.up.inj h1.1
              subst hmn
              exact ⟨e', rfl⟩
          | succ d ih =>
            obtain ⟨e_prev, hprev⟩ := ih
            have hsrc : 𝒜.src (π (n + 1 + (d + 1))) = 𝒜.tgt (π (n + 1 + d)) := by
              rw [← Nat.add_assoc]
              exact hπ.isPlayFrom.src_succ (n + 1 + d)
            rw [hprev] at hsrc
            rcases hp : π (n + 1 + (d + 1)) with m | m | ⟨m, e'⟩
            · rw [hp] at hsrc; simp [𝒜, src_tot, tgt_tot] at hsrc
            · rw [hp] at hsrc; simp [𝒜, src_tot, tgt_tot] at hsrc
            · rw [hp] at hsrc
              rcases m with ⟨m⟩
              have h1 := Sigma.mk.inj_iff.1 (Sum.inr.inj hsrc)
              have hmn : m = n := ULift.up.inj h1.1
              subst hmn
              exact ⟨e', rfl⟩
        let ρ : ωSequence (𝒢 n).E := ⟨fun d ↦ (hstay_n d).choose⟩
        have hρ_eq : ∀ d : ℕ, π (n + 1 + d) = .inr (.inr ⟨ULift.up n, ρ d⟩) :=
          fun d ↦ (hstay_n d).choose_spec
        have hextract_take : ∀ d : ℕ, extractSub n (π.take (n + 1 + d)) = ρ.take d := by
          intro d
          induction d with
          | zero =>
            have hpre : ∀ k ≤ n + 1, extractSub n (π.take k) = [] := by
              intro k
              induction k with
              | zero => intro _; rfl
              | succ k ihk =>
                intro hk
                rw [← ωSequence.concat_take_get]
                simp only [extractSub, List.filterMap_append]
                rw [show List.filterMap _ (π.take k) = extractSub n (π.take k) from rfl,
                  ihk (by omega), List.nil_append]
                rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
                · rw [hlt_ray k hlt]; rfl
                · rw [hbranch_n]; rfl
            exact hpre (n + 1) le_rfl
          | succ d ih =>
            have hadd : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
            rw [hadd, ← ωSequence.concat_take_get]
            simp only [extractSub, List.filterMap_append]
            rw [show List.filterMap _ (π.take (n + 1 + d)) = ρ.take d from ih, hρ_eq d]
            simp [ωSequence.concat_take_get]
        have hρ_cons : PlayConsistentWith (𝒢 n) (s n) (σ_sub n) ρ := by
          rw [playConsistentWith_iff]
          refine ⟨Arena.isPlayFrom_iff.2 ⟨?_, fun d ↦ ?_⟩, fun d hd ↦ ?_⟩
          · have h := hπ.isPlayFrom.src_succ n
            rw [hbranch_n, hρ_eq 0] at h
            exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
          · have h : 𝒜.src (π (n + 1 + (d + 1))) = 𝒜.tgt (π (n + 1 + d)) := by
              rw [← Nat.add_assoc]
              exact hπ.isPlayFrom.src_succ (n + 1 + d)
            rw [hρ_eq d, hρ_eq (d + 1)] at h
            exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2
          · have heve : 𝒜.isEve (𝒜.src (π (n + 1 + d))) := by
              rw [hρ_eq d]
              exact hd
            have hstep := hπ.step_eve (n + 1 + d) heve
            rw [hρ_eq d] at hstep
            have h1 := Sigma.mk.inj_iff.1 (Sum.inr.inj (Sum.inr.inj hstep))
            have h2 := eq_of_heq h1.2
            simpa [hextract_take d] using h2
        have hρ_win : ρ.map (𝒢 n).color ∈ (chain n).1 :=
          (isWinning_iff_consistent.1 (hσ_sub n)) ρ hρ_cons
        have hmap_eq : π.map 𝒜.color = (seq.take n ++ [e₀]) ++ω ρ.map (𝒢 n).color := by
          apply ωSequence.ext
          intro k
          by_cases hk1 : k < n
          · rw [ωSequence.get_append_left k (seq.take n ++ [e₀]) (ρ.map (𝒢 n).color)
                (by simp; omega),
              List.getElem_append_left (by simp; omega), ωSequence.take_get]
            change col_tot (π k) = seq k
            rw [hlt_ray k hk1]
          · by_cases hk2 : k = n
            · subst hk2
              rw [ωSequence.get_append_left n (seq.take n ++ [e₀]) (ρ.map (𝒢 n).color) (by simp),
                List.getElem_append_right (by simp)]
              simp only [ωSequence.length_take, Nat.sub_self, List.getElem_singleton]
              change col_tot (π n) = e₀
              rw [hbranch_n]
            · obtain ⟨d, rfl⟩ : ∃ d, k = n + 1 + d := ⟨k - (n + 1), by omega⟩
              rw [ωSequence.get_append_right' (by simp)]
              have hsub : n + 1 + d - (seq.take n ++ [e₀]).length = d := by simp
              rw [hsub]
              change col_tot (π (n + 1 + d)) = (𝒢 n).color (ρ d)
              rw [hρ_eq d]
        rw [hmap_eq]
        have hmem : ρ.map (𝒢 n).color ∈ leftQuotient W (seq.take n ++ [e₀]) := by
          rw [he₀ (seq.take n), ← hchain_eq n]
          exact hρ_win
        exact mem_leftQuotient.1 hmem
    refine ⟨𝒜, hfd_tot, .inl (ULift.up 0), hwin_tot, fun ℳ ν hν ↦ ?_⟩
    rw [htop]
    by_contra hlt
    have hne_top : ENat.card ℳ.State ≠ ⊤ := fun h ↦ hlt (le_of_eq h.symm)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne_top
    let pref_m : List 𝒜.E :=
      List.ofFn (fun i : Fin m ↦ (Sum.inl (ULift.up i.1) : 𝒜.E)) ++ [Sum.inr (Sum.inl (ULift.up m))]
    let ℳ_m : Memory.{u, v, v} (𝒢 m) :=
      { State := ℳ.State
        init := ℳ.updateStar pref_m
        update := fun st e' ↦ ℳ.update st (.inr (.inr ⟨ULift.up m, e'⟩)) }
    let ν_m : MemoryStrategy (𝒢 m) ℳ_m :=
      { nextMove := fun y st ↦
          match ν.nextMove (.inr ⟨ULift.up m, y⟩) st with
          | .inr (.inr ⟨n', e'⟩) =>
            if hn' : n'.down = m then hn' ▸ e' else ((𝒢 m).noDeadEnd y).choose
          | _ => ((𝒢 m).noDeadEnd y).choose
        src_nextMove := fun y st hy ↦ by
          have hsrc := ν.src_nextMove (.inr ⟨ULift.up m, y⟩) st hy
          rcases hne : ν.nextMove (.inr ⟨ULift.up m, y⟩) st with k' | k' | ⟨n', e'⟩
          · rw [hne] at hsrc; simp [𝒜, src_tot] at hsrc
          · rw [hne] at hsrc; simp [𝒜, src_tot] at hsrc
          · rw [hne] at hsrc
            rcases n' with ⟨n'⟩
            have h1 := Sigma.mk.inj_iff.1 (Sum.inr.inj hsrc)
            have hnm : n' = m := ULift.up.inj h1.1
            subst hnm
            have hsrc' : (𝒢 n').src e' = y := eq_of_heq h1.2
            change (𝒢 n').src (if hn' : n' = n' then hn' ▸ e' else _) = y
            simp only [↓reduceDIte]
            exact hsrc' }
    have hwin_m : ν_m.toEveStrategy.IsWinning (chain m).1 (s m) := by
      rw [isWinning_iff_consistent]
      intro ρ hρ
      let liftRho : ωSequence 𝒜.E :=
        ρ.map (fun e' ↦ (Sum.inr (Sum.inr ⟨ULift.up m, e'⟩) : 𝒜.E))
      let π : ωSequence 𝒜.E := pref_m ++ω liftRho
      have hpref_len : pref_m.length = m + 1 := by simp [pref_m]
      have hplay_pi : 𝒜.IsPlayFrom (.inl (ULift.up 0)) π := by
        rw [Arena.isPlayFrom_iff]
        refine ⟨?_, fun k ↦ ?_⟩
        · have h0 : π 0 = pref_m[0]'(by rw [hpref_len]; omega) :=
            ωSequence.get_append_left 0 pref_m liftRho (by rw [hpref_len]; omega)
          rw [h0]
          cases m with
          | zero => rfl
          | succ m' => simp [pref_m, 𝒜, src_tot]
        · by_cases hk1 : k + 1 < m + 1
          · have hget1 : π (k + 1) = pref_m[k + 1]'(by rw [hpref_len]; exact hk1) :=
              ωSequence.get_append_left (k + 1) pref_m liftRho (by rw [hpref_len]; exact hk1)
            have hget0 : π k = pref_m[k]'(by rw [hpref_len]; omega) :=
              ωSequence.get_append_left k pref_m liftRho (by rw [hpref_len]; omega)
            rw [hget1, hget0]
            by_cases hk2 : k + 1 < m
            · simp [pref_m, List.getElem_append_left, hk2, Nat.lt_of_succ_lt hk2, 𝒜, src_tot,
                tgt_tot]
            · have hkm : k + 1 = m := by omega
              have hkm' : k < m := by omega
              simp [pref_m, List.getElem_append_left, hkm', List.getElem_append_right, hkm, 𝒜,
                src_tot, tgt_tot]
          · by_cases hk2 : k + 1 = m + 1
            · have hkm : k = m := by omega
              subst k
              have hget0 : π m = pref_m[m]'(by rw [hpref_len]; omega) :=
                ωSequence.get_append_left m pref_m liftRho (by rw [hpref_len]; omega)
              have hr : π (m + 1) = .inr (.inr ⟨ULift.up m, ρ 0⟩) := by
                change (pref_m ++ω liftRho) (m + 1) = _
                rw [← hpref_len]
                exact ωSequence.get_append_length pref_m liftRho
              have hle_fn :
                  (List.ofFn (fun i : Fin m ↦ (Sum.inl (ULift.up i.1) : 𝒜.E))).length ≤ m := by
                simp
              rw [hget0, hr]
              have hpref_m : pref_m[m]'(by rw [hpref_len]; omega) =
                  Sum.inr (Sum.inl (ULift.up m)) := by
                simp only [pref_m, List.getElem_append_right hle_fn, List.length_ofFn, Nat.sub_self,
                  List.getElem_singleton]
              rw [hpref_m]
              change (Sum.inr ⟨ULift.up m, (𝒢 m).src (ρ 0)⟩ : V_tot) =
                Sum.inr ⟨ULift.up m, s m⟩
              congr 1
              exact Sigma.ext rfl (heq_of_eq hρ.isPlayFrom.src_zero)
            · have hge : m + 1 ≤ k := by omega
              have hget1 : π (k + 1) = liftRho (k + 1 - pref_m.length) :=
                ωSequence.get_append_right' (by rw [hpref_len]; omega)
              have hget0 : π k = liftRho (k - pref_m.length) :=
                ωSequence.get_append_right' (by rw [hpref_len]; exact hge)
              rw [hget1, hget0, hpref_len]
              obtain ⟨d, rfl⟩ : ∃ d, k = m + 1 + d := ⟨k - (m + 1), by omega⟩
              have h0 : m + 1 + d - (m + 1) = d := by omega
              have h1 : m + 1 + d + 1 - (m + 1) = d + 1 := by omega
              rw [h0, h1]
              simp only [liftRho, ωSequence.get_map, 𝒜, src_tot, tgt_tot]
              congr 1
              exact Sigma.ext rfl (heq_of_eq (hρ.isPlayFrom.src_succ d))
      have hstar_m : ∀ d : ℕ, ℳ.updateStar (π.take (m + 1 + d)) = ℳ_m.updateStar (ρ.take d) := by
        intro d
        induction d with
        | zero =>
          rw [Nat.add_zero, ωSequence.take_zero, Memory.updateStar_nil]
          have htake : π.take (m + 1) = pref_m := by
            change (pref_m ++ω liftRho).take (m + 1) = pref_m
            rw [← hpref_len, ωSequence.take_append_of_le_length pref_m.length pref_m liftRho
              le_rfl, List.take_of_length_le le_rfl]
          rw [htake]
        | succ d ih =>
          have hadd : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
          rw [hadd, ← ωSequence.concat_take_get, Memory.updateStar_concat, ih]
          have hget : π (m + 1 + d) = .inr (.inr ⟨ULift.up m, ρ d⟩) := by
            change (pref_m ++ω liftRho) (m + 1 + d) = _
            rw [← hpref_len, ωSequence.get_append_right d pref_m liftRho]
            rfl
          rw [hget, ← ωSequence.concat_take_get, Memory.updateStar_concat]
      have hcons_pi : PlayConsistentWith 𝒜 (.inl (ULift.up 0)) ν.toEveStrategy π := by
        rw [playConsistentWith_iff]
        refine ⟨hplay_pi, fun k hk ↦ ?_⟩
        by_cases hlt_k : k < m + 1
        · exfalso
          have hget : π k = pref_m[k]'(by rw [hpref_len]; exact hlt_k) :=
            ωSequence.get_append_left k pref_m liftRho (by rw [hpref_len]; exact hlt_k)
          rw [hget] at hk
          by_cases hk' : k < m
          · have hlt_fn :
                k < (List.ofFn (fun i : Fin m ↦ (Sum.inl (ULift.up i.1) : 𝒜.E))).length := by
              simp [hk']
            simp [pref_m, List.getElem_append_left hlt_fn, 𝒜, src_tot, isEve_tot] at hk
          · have hkeq : k = m := by omega
            subst k
            have hle_fn :
                (List.ofFn (fun i : Fin m ↦ (Sum.inl (ULift.up i.1) : 𝒜.E))).length ≤ m := by
              simp
            have hpref_m : pref_m[m]'(by rw [hpref_len]; omega) =
                Sum.inr (Sum.inl (ULift.up m)) := by
              simp only [pref_m, List.getElem_append_right hle_fn, List.length_ofFn, Nat.sub_self,
                List.getElem_singleton]
            rw [hpref_m] at hk
            exact hk
        · obtain ⟨d, rfl⟩ : ∃ d, k = m + 1 + d := ⟨k - (m + 1), by omega⟩
          have hget : π (m + 1 + d) = .inr (.inr ⟨ULift.up m, ρ d⟩) := by
            change (pref_m ++ω liftRho) (m + 1 + d) = _
            rw [← hpref_len, ωSequence.get_append_right d pref_m liftRho]
            rfl
          rw [hget] at hk ⊢
          rw [MemoryStrategy.toEveStrategy_next, hstar_m d]
          have hρ_step := hρ.step_eve d hk
          rw [MemoryStrategy.toEveStrategy_next] at hρ_step
          have hsrc_nu := ν.src_nextMove (.inr ⟨ULift.up m, (𝒢 m).src (ρ d)⟩)
            (ℳ_m.updateStar (ρ.take d)) hk
          rcases hne : ν.nextMove (.inr ⟨ULift.up m, (𝒢 m).src (ρ d)⟩)
              (ℳ_m.updateStar (ρ.take d)) with k' | k' | ⟨n', e'⟩
          · rw [hne] at hsrc_nu; simp [𝒜, src_tot] at hsrc_nu
          · rw [hne] at hsrc_nu; simp [𝒜, src_tot] at hsrc_nu
          · rw [hne] at hsrc_nu
            rcases n' with ⟨n'⟩
            have h1 := Sigma.mk.inj_iff.1 (Sum.inr.inj hsrc_nu)
            have hnm : n' = m := ULift.up.inj h1.1
            cases hnm
            have hρ_eq' : ρ d = e' := by
              change ρ d = (match ν.nextMove (.inr ⟨ULift.up m, (𝒢 m).src (ρ d)⟩)
                  (ℳ_m.updateStar (ρ.take d)) with
                | .inr (.inr ⟨n'', e''⟩) =>
                  if hn'' : n''.down = m then hn'' ▸ e'' else _
                | _ => _) at hρ_step
              rw [hne] at hρ_step
              simpa using hρ_step
            rw [hρ_eq']
      have hwin_pi : π.map 𝒜.color ∈ W := (isWinning_iff_consistent.1 hν) π hcons_pi
      have hmap_pi : π.map 𝒜.color = (seq.take m ++ [e₀]) ++ω ρ.map (𝒢 m).color := by
        rw [ωSequence.map_append_ωSequence]
        congr 1
        simp only [pref_m, List.map_append, List.map_ofFn, List.map_singleton]
        congr 1
        apply List.ext_getElem (by simp)
        intro i hi _
        simp [𝒜, col_tot, ωSequence.take_get]
      rw [hmap_pi] at hwin_pi
      have hmem : ρ.map (𝒢 m).color ∈ leftQuotient W (seq.take m ++ [e₀]) :=
        mem_leftQuotient.2 hwin_pi
      rwa [he₀ (seq.take m), ← hchain_eq m] at hmem
    have hlb_m := h𝒢_lb m ℳ_m ν_m hwin_m
    have hm_le : ((m + 1 : ℕ) : ℕ∞) ≤ m := hm ▸ hlb_m
    have : m + 1 ≤ m := by exact_mod_cast hm_le
    omega
  · obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 htop
    have hK_pos : 1 ≤ K := by
      have h1 : (1 : ℕ∞) ≤ K := hK ▸ one_le_posetWidth ⟨W, self_mem_residuals hW_ne⟩
      exact_mod_cast h1
    obtain ⟨words, hne, hanti⟩ := exists_antichain_words_of_le_posetWidth (le_of_eq hK)
    obtain ⟨𝒜, hfd, v₀, hwin, hlb⟩ :=
      lower_bound_finite_antichain_of_neutral.{u, v} hneut hK_pos words hne hanti
    exact ⟨𝒜, hfd, v₀, hwin, fun ℳ ν hν ↦ hK ▸ hlb ℳ ν hν⟩

/-! ### Main Theorem (`thm:main`) and Half-Positionality Corollary (Repaired with Neutral Letter) -/

/-- **Theorem 1, part 1 (`thm:main`, `main.tex:289`)** (repaired with `HasNeutralLetter W`):
for every safety objective `W` with a neutral letter, `memFD(W)` equals the width of
`(Res(W), ⊆)`. -/
theorem memFD_eq_posetWidth_of_neutral {A : Type u} {W : ωLanguage A}
    (hW : W.IsSafety) (hneut : HasNeutralLetter W) :
    memFD.{u, v} W = posetWidth (residuals W) :=
  le_antisymm (memFD_le_posetWidth hW) (posetWidth_le_memFD_of_neutral hneut)

/-- **Theorem 1, part 2 (`thm:main`, `main.tex:290`)** (repaired with `HasNeutralLetter W`):
for every safety objective `W` with a neutral letter whose residual poset `(Res(W), ⊆)` is
well-founded (in particular if `W` is regular), `mem(W)` equals the width of `(Res(W), ⊆)`. -/
theorem mem_eq_posetWidth_of_wellFounded_of_neutral {A : Type u} {W : ωLanguage A}
    (hW : W.IsSafety) (hneut : HasNeutralLetter W)
    (hwf : WellFounded ((· < ·) : residuals W → residuals W → Prop)) :
    mem.{u, v} W = posetWidth (residuals W) :=
  le_antisymm (mem_le_posetWidth_of_wellFounded hW hwf) (posetWidth_le_mem_of_neutral hneut)

/-- **Corollary, part 1 (`main.tex:300`)** (repaired with `HasNeutralLetter W`):
a safety objective `W` with a neutral letter is half-positional over arenas of finite degree if
and only if `(Res(W), ⊆)` is linearly ordered. -/
theorem isHalfPositionalFD_iff_isChain_of_neutral {A : Type u} {W : ωLanguage A}
    (hW : W.IsSafety) (hneut : HasNeutralLetter W) :
    IsHalfPositionalFD.{u, v} W ↔ IsChain (· ≤ ·) (residuals W) := by
  rw [isHalfPositionalFD_iff_memFD_le_one, memFD_eq_posetWidth_of_neutral hW hneut,
    posetWidth_le_one_iff_isChain]

/-- **Corollary, part 2 (`main.tex:302`)** (repaired with `HasNeutralLetter W`):
if furthermore `(Res(W), ⊆)` is well-founded, then a safety objective `W` with a neutral letter
is half-positional over all arenas if and only if `(Res(W), ⊆)` is linearly ordered. -/
theorem isHalfPositional_iff_isChain_of_wellFounded_of_neutral {A : Type u} {W : ωLanguage A}
    (hW : W.IsSafety) (hneut : HasNeutralLetter W)
    (hwf : WellFounded ((· < ·) : residuals W → residuals W → Prop)) :
    IsHalfPositional.{u, v} W ↔ IsChain (· ≤ ·) (residuals W) := by
  rw [isHalfPositional_iff_mem_le_one, mem_eq_posetWidth_of_wellFounded_of_neutral hW hneut hwf,
    posetWidth_le_one_iff_isChain]

end Papers.arxiv_2212_12024
