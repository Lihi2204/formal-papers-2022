module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Fabian Vu, David Geleßus,
   Atif Mashkoor, Michael Leuschel, Alexander Egyed, "Formalization of Advanced VOs semantics
   and VO Refinement", arXiv:2205.08988, https://arxiv.org/abs/2205.08988. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Insert

/-!
# Generic and Instantiated Railway Interlocking Contexts (`train_ctx0`, `train_ctx0_beebook`)

This module formalizes the generic railway interlocking Event-B context `train_ctx0` (Listing 2,
`main.tex:578-603`) and its concrete 14-block, 10-route instantiation `train_ctx0_beebook`
(Listing 3, `main.tex:605-636`) from Section 5.2 of `arXiv:2205.08988`.

## Main definitions

- `TrainCtx0`: generic Event-B context `train_ctx0` with all 13 axioms (`@axm1`–`@axm13`).
- `TrainCtx0.routeBlocks`, `TrainCtx0.NonConflicting`, `TrainCtx0.IsRoutePath`.
- `BeebookBlock`, `BeebookRoute`: the 14 blocks `A`–`N` (`@axm44`) and 10 routes `R1`–`R10` of
  `train_ctx0_beebook` (`main.tex:610-635`).
- `beebookNxt`, `beebookFst`, `beebookLst`, `beebookRtbl`, `beebookCtx`: the concrete
  instantiation `train_ctx0_beebook` satisfying all axioms of `train_ctx0`.

## Main results

- `TrainCtx0.nxt_ne_self`, `TrainCtx0.nxt_acyclic`: `@axm10` rules out self-loops and directed
  cycles in every route's `nxt(r)` relation.
- `beebookCtx_bijective`: every route `r` in `train_ctx0_beebook` induces a total bijection from
  `rtbl~[{r}] \ {lst(r)}` to `rtbl~[{r}] \ {fst(r)}`.
- `beebook_reverse_symmetry`: exact route-reversal pairing `(R1, R6)`, `(R2, R7)`, `(R3, R8)`,
  `(R4, R9)`, `(R5, R10)`.
- `beebook_nonConflicting_R1_R10`, `beebook_nonConflicting_R2_R5`, `beebook_nonConflicting_iff`:
  verification of REQ2 (`main.tex:651`) and full classification of non-conflicting route pairs in
  `train_ctx0_beebook`.
-/

public section

namespace Papers.arxiv_2205_08988

universe u v

/-- Generic railway interlocking context `train_ctx0` (Listing 2, `main.tex:578-603`) over
deferred sets `ROUTES` and `BLOCKS`, carrying all 13 Event-B axioms `@axm1`–`@axm13`. -/
@[ext]
structure TrainCtx0 (ROUTES : Type u) (BLOCKS : Type v) where
  /-- `@axm1`: relation `rtbl ∈ BLOCKS ↔ ROUTES` associating blocks with routes. -/
  rtbl : Set (BLOCKS × ROUTES)
  /-- `@axm4` (functional part): `nxt(r)` maps each block to its optional successor on route `r`. -/
  nxt : ROUTES → BLOCKS → Option BLOCKS
  /-- `@axm5`: entry (first) block `fst ∈ ROUTES → BLOCKS` of each route. -/
  fst : ROUTES → BLOCKS
  /-- `@axm6`: exit (last) block `lst ∈ ROUTES → BLOCKS` of each route. -/
  lst : ROUTES → BLOCKS
  /-- `@axm2`: `dom(rtbl) = BLOCKS` (every block belongs to at least one route). -/
  axm2 : ∀ b : BLOCKS, ∃ r : ROUTES, (b, r) ∈ rtbl
  /-- `@axm3`: `ran(rtbl) = ROUTES` (every route contains at least one block). -/
  axm3 : ∀ r : ROUTES, ∃ b : BLOCKS, (b, r) ∈ rtbl
  /-- `@axm4` (injectivity): `nxt(r) ∈ BLOCKS ⤔ BLOCKS` is a partial injection. -/
  axm4 : ∀ r b₁ b₂ c, nxt r b₁ = some c → nxt r b₂ = some c → b₁ = b₂
  /-- `@axm7`: `fst~ ⊆ rtbl` (the first block of `r` belongs to `r`). -/
  axm7 : ∀ r, (fst r, r) ∈ rtbl
  /-- `@axm8`: `lst~ ⊆ rtbl` (the last block of `r` belongs to `r`). -/
  axm8 : ∀ r, (lst r, r) ∈ rtbl
  /-- `@axm9` (domain): `dom(nxt(r)) ⊆ rtbl~[{r}] \ {lst(r)}`. -/
  axm9_dom : ∀ r b c, nxt r b = some c → (b, r) ∈ rtbl ∧ b ≠ lst r
  /-- `@axm9` (range): `ran(nxt(r)) ⊆ rtbl~[{r}] \ {fst(r)}`. -/
  axm9_ran : ∀ r b c, nxt r b = some c → (c, r) ∈ rtbl ∧ c ≠ fst r
  /-- `@axm10`: acyclicity / no nonempty subset of `ran(nxt(r))` contained in its forward image. -/
  axm10 : ∀ r (S : Set BLOCKS),
    (∀ c ∈ S, ∃ b, nxt r b = some c) →
    (∀ c ∈ S, ∃ b ∈ S, nxt r b = some c) → S = ∅
  /-- `@axm11`: `fst(r) ≠ lst(r)` for every route `r`. -/
  axm11 : ∀ r, fst r ≠ lst r
  /-- `@axm12`: for distinct routes `r ≠ s`, `fst(r)` is not an interior block of `s`. -/
  axm12 : ∀ r s, r ≠ s → fst r ∉ {b | (b, s) ∈ rtbl} \ {fst s, lst s}
  /-- `@axm13`: for distinct routes `r ≠ s`, `lst(r)` is not an interior block of `s`. -/
  axm13 : ∀ r s, r ≠ s → lst r ∉ {b | (b, s) ∈ rtbl} \ {fst s, lst s}

namespace TrainCtx0

variable {ROUTES : Type u} {BLOCKS : Type v} (ctx : TrainCtx0 ROUTES BLOCKS)

/-- The set of blocks belonging to route `r` (`rtbl~[{r}]` in Event-B notation). -/
@[expose] def routeBlocks (r : ROUTES) : Set BLOCKS :=
  {b | (b, r) ∈ ctx.rtbl}

@[simp] theorem mem_routeBlocks (b : BLOCKS) (r : ROUTES) :
    b ∈ ctx.routeBlocks r ↔ (b, r) ∈ ctx.rtbl :=
  Iff.rfl

/-- Two routes are non-conflicting when they share no blocks (`rtbl~[{r₁}] ∩ rtbl~[{r₂}] = ∅`,
`main.tex:658`). -/
def NonConflicting (r₁ r₂ : ROUTES) : Prop :=
  Disjoint (ctx.routeBlocks r₁) (ctx.routeBlocks r₂)

theorem nonConflicting_iff (r₁ r₂ : ROUTES) :
    ctx.NonConflicting r₁ r₂ ↔ ∀ b, ¬((b, r₁) ∈ ctx.rtbl ∧ (b, r₂) ∈ ctx.rtbl) := by
  simp only [NonConflicting, routeBlocks, Set.disjoint_left, Set.mem_ofPred_eq, not_and]

theorem nonConflicting_symm {r₁ r₂ : ROUTES} (h : ctx.NonConflicting r₁ r₂) :
    ctx.NonConflicting r₂ r₁ :=
  h.symm

/-- Non-conflicting routes are necessarily distinct (since every route has at least one block by
`@axm3`). -/
theorem nonConflicting_ne {r₁ r₂ : ROUTES} (h : ctx.NonConflicting r₁ r₂) : r₁ ≠ r₂ := by
  rintro rfl
  obtain ⟨b, hb⟩ := ctx.axm3 r₁
  exact (ctx.nonConflicting_iff r₁ r₁).mp h b ⟨hb, hb⟩

/-- Every route contains at least two distinct blocks (`fst r` and `lst r`). -/
theorem routeBlocks_nontrivial (r : ROUTES) :
    ctx.fst r ∈ ctx.routeBlocks r ∧ ctx.lst r ∈ ctx.routeBlocks r ∧ ctx.fst r ≠ ctx.lst r :=
  ⟨ctx.axm7 r, ctx.axm8 r, ctx.axm11 r⟩

/-- `@axm9` implies `nxt r (lst r) = none` for every route `r`. -/
theorem nxt_lst_eq_none (r : ROUTES) : ctx.nxt r (ctx.lst r) = none := by
  cases h : ctx.nxt r (ctx.lst r) with
  | none => rfl
  | some c => exact False.elim ((ctx.axm9_dom r (ctx.lst r) c h).2 rfl)

/-- `@axm10` rules out self-loops `nxt r b = some b`. -/
theorem nxt_ne_self (r : ROUTES) (b : BLOCKS) : ctx.nxt r b ≠ some b := by
  intro h
  have hemp : ({b} : Set BLOCKS) = ∅ :=
    ctx.axm10 r {b}
      (fun c hc ↦ by rw [Set.mem_singleton_iff] at hc; rw [hc]; exact ⟨b, h⟩)
      (fun c hc ↦ by rw [Set.mem_singleton_iff] at hc; rw [hc]; exact ⟨b, Set.mem_singleton b, h⟩)
  have hb : b ∈ (∅ : Set BLOCKS) := hemp ▸ Set.mem_singleton b
  exact hb

/-- `@axm10` rules out all directed cycles in `nxt r`. -/
theorem nxt_acyclic (r : ROUTES) (b : BLOCKS) :
    ¬Relation.TransGen (fun x y ↦ ctx.nxt r x = some y) b b := by
  intro hcyc
  let S : Set BLOCKS := {x | Relation.ReflTransGen (fun u v ↦ ctx.nxt r u = some v) b x ∧
    Relation.TransGen (fun u v ↦ ctx.nxt r u = some v) x b}
  have hbS : b ∈ S := ⟨Relation.ReflTransGen.refl, hcyc⟩
  have hsub_img : ∀ c ∈ S, ∃ a ∈ S, ctx.nxt r a = some c := by
    rintro c ⟨hbc, hcb⟩
    cases hbc with
    | refl =>
      cases hcyc with
      | single hbb => exact ⟨b, hbS, hbb⟩
      | tail hba hab =>
        exact ⟨_, ⟨Relation.TransGen.to_reflTransGen hba, Relation.TransGen.single hab⟩, hab⟩
    | tail hba hab =>
      exact ⟨_, ⟨hba, Relation.TransGen.head hab hcb⟩, hab⟩
  have hemp : S = ∅ :=
    ctx.axm10 r S
      (fun c hc ↦ by obtain ⟨a, _, hac⟩ := hsub_img c hc; exact ⟨a, hac⟩)
      hsub_img
  exact (hemp ▸ hbS : b ∈ (∅ : Set BLOCKS))

/-- A finite linear block chain witnessing all blocks and `nxt`-edges of route `r` from `fst r`
to `lst r`. -/
structure IsRoutePath (r : ROUTES) (bs : List BLOCKS) : Prop where
  /-- All blocks in the chain are distinct. -/
  nodup : bs.Nodup
  /-- The chain contains all and only the blocks of route `r`. -/
  mem_iff : ∀ b, b ∈ bs ↔ (b, r) ∈ ctx.rtbl
  /-- The chain starts at `fst r`. -/
  head_eq : bs.head? = some (ctx.fst r)
  /-- The chain ends at `lst r`. -/
  last_eq : bs.getLast? = some (ctx.lst r)
  /-- Consecutive blocks in the chain are linked by `nxt r`. -/
  step_nxt : ∀ i (hi : i + 1 < bs.length), ctx.nxt r bs[i] = some bs[i + 1]

/-- Sufficient rank criterion for `@axm10`: any strictly increasing rank along `nxt r` rules out
nonempty `S ⊆ nxt(r)[S]`. -/
theorem axm10_of_rank {R : Type u} {B : Type v} (nxt : R → B → Option B) (r : R)
    (rank : B → ℕ) (hrank : ∀ b c, nxt r b = some c → rank b < rank c)
    (S : Set B) (himg : ∀ c ∈ S, ∃ b ∈ S, nxt r b = some c) : S = ∅ := by
  classical
  by_contra hne
  have hex : ∃ n, ∃ c ∈ S, rank c = n := by
    obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ⟨rank c, c, hc, rfl⟩
  obtain ⟨c, hcS, hrc⟩ := Nat.find_spec hex
  obtain ⟨b, hbS, hbc⟩ := himg c hcS
  have hlt : rank b < Nat.find hex := hrc ▸ hrank b c hbc
  exact Nat.find_min hex hlt ⟨b, hbS, rfl⟩

end TrainCtx0

/-! ### Concrete Instantiation `train_ctx0_beebook` (Listing 3, `main.tex:605-636`) -/

/-- The 14 railway blocks of `train_ctx0_beebook` (`@axm44`, `main.tex:610-613`). -/
inductive BeebookBlock : Type
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N
  deriving DecidableEq, Repr

/-- The 10 railway routes of `train_ctx0_beebook` (`@axm40`–`@axm42`, `main.tex:616-634`). -/
inductive BeebookRoute : Type
  | R1 | R2 | R3 | R4 | R5 | R6 | R7 | R8 | R9 | R10
  deriving DecidableEq, Repr

/-- Explicit block sequence of each route in `train_ctx0_beebook` (`main.tex:616-625`). -/
@[expose] def beebookPath : BeebookRoute → List BeebookBlock
  | .R1 => [.L, .A, .B, .C]
  | .R2 => [.L, .A, .B, .D, .E, .F, .G]
  | .R3 => [.L, .A, .B, .D, .K, .J, .N]
  | .R4 => [.M, .H, .I, .K, .F, .G]
  | .R5 => [.M, .H, .I, .J, .N]
  | .R6 => [.C, .B, .A, .L]
  | .R7 => [.G, .F, .E, .D, .B, .A, .L]
  | .R8 => [.N, .J, .K, .D, .B, .A, .L]
  | .R9 => [.G, .F, .K, .I, .H, .M]
  | .R10 => [.N, .J, .I, .H, .M]

/-- `@axm40`: concrete `nxt` partial injections for `train_ctx0_beebook` (`main.tex:616-625`). -/
@[expose] def beebookNxt : BeebookRoute → BeebookBlock → Option BeebookBlock
  | .R1, .L => some .A
  | .R1, .A => some .B
  | .R1, .B => some .C
  | .R2, .L => some .A
  | .R2, .A => some .B
  | .R2, .B => some .D
  | .R2, .D => some .E
  | .R2, .E => some .F
  | .R2, .F => some .G
  | .R3, .L => some .A
  | .R3, .A => some .B
  | .R3, .B => some .D
  | .R3, .D => some .K
  | .R3, .K => some .J
  | .R3, .J => some .N
  | .R4, .M => some .H
  | .R4, .H => some .I
  | .R4, .I => some .K
  | .R4, .K => some .F
  | .R4, .F => some .G
  | .R5, .M => some .H
  | .R5, .H => some .I
  | .R5, .I => some .J
  | .R5, .J => some .N
  | .R6, .C => some .B
  | .R6, .B => some .A
  | .R6, .A => some .L
  | .R7, .G => some .F
  | .R7, .F => some .E
  | .R7, .E => some .D
  | .R7, .D => some .B
  | .R7, .B => some .A
  | .R7, .A => some .L
  | .R8, .N => some .J
  | .R8, .J => some .K
  | .R8, .K => some .D
  | .R8, .D => some .B
  | .R8, .B => some .A
  | .R8, .A => some .L
  | .R9, .G => some .F
  | .R9, .F => some .K
  | .R9, .K => some .I
  | .R9, .I => some .H
  | .R9, .H => some .M
  | .R10, .N => some .J
  | .R10, .J => some .I
  | .R10, .I => some .H
  | .R10, .H => some .M
  | _, _ => none

/-- `@axm41`: concrete `fst` entry blocks for `train_ctx0_beebook` (`main.tex:626-630`). -/
@[expose] def beebookFst : BeebookRoute → BeebookBlock
  | .R1 | .R2 | .R3 => .L
  | .R4 | .R5 => .M
  | .R6 => .C
  | .R7 | .R9 => .G
  | .R8 | .R10 => .N

/-- `@axm42`: concrete `lst` exit blocks for `train_ctx0_beebook` (`main.tex:631-634`). -/
@[expose] def beebookLst : BeebookRoute → BeebookBlock
  | .R1 => .C
  | .R2 | .R4 => .G
  | .R3 | .R5 => .N
  | .R6 | .R7 | .R8 => .L
  | .R9 | .R10 => .M

/-- `@compute_rtbl_from_nxt` (`main.tex:614-615`):
`rtbl = {b ↦ r | r ∈ dom(nxt) ∧ (b ∈ dom(nxt(r)) ∨ b ∈ ran(nxt(r)))}`. -/
def beebookRtbl (b : BeebookBlock) (r : BeebookRoute) : Prop :=
  (beebookNxt r b).isSome ∨ ∃ a, beebookNxt r a = some b

/-- Exact characterization of `beebookRtbl` by membership in `beebookPath r`. -/
theorem beebookRtbl_iff_mem_path (b : BeebookBlock) (r : BeebookRoute) :
    beebookRtbl b r ↔ b ∈ beebookPath r := by
  constructor
  · rintro (hdom | ⟨a, hran⟩)
    · cases r <;> cases b <;> first | exact (by decide) | (simp [beebookNxt] at hdom)
    · cases r <;> cases a <;> simp only [beebookNxt] at hran <;> cases hran <;> decide
  · intro hmem
    cases r <;> cases b
    all_goals
      first
      | exact Or.inl (by decide)
      | exact Or.inr ⟨.B, rfl⟩
      | exact Or.inr ⟨.F, rfl⟩
      | exact Or.inr ⟨.J, rfl⟩
      | exact Or.inr ⟨.A, rfl⟩
      | exact Or.inr ⟨.H, rfl⟩
      | exact False.elim (by revert hmem; decide)

/-- Route-reversal involution on `BeebookRoute` pairing `(R1, R6)`, `(R2, R7)`, `(R3, R8)`,
`(R4, R9)`, and `(R5, R10)`. -/
@[expose] def beebookReverse : BeebookRoute → BeebookRoute
  | .R1 => .R6 | .R2 => .R7 | .R3 => .R8 | .R4 => .R9 | .R5 => .R10
  | .R6 => .R1 | .R7 => .R2 | .R8 => .R3 | .R9 => .R4 | .R10 => .R5

/-- `train_ctx0_beebook` satisfies exact reversal symmetry across the five bidirectional track
corridors. -/
theorem beebook_reverse_symmetry (r : BeebookRoute) :
    beebookPath (beebookReverse r) = (beebookPath r).reverse ∧
      beebookFst (beebookReverse r) = beebookLst r ∧
      beebookLst (beebookReverse r) = beebookFst r ∧
      ∀ b c, beebookNxt r b = some c ↔ beebookNxt (beebookReverse r) c = some b := by
  refine ⟨by cases r <;> rfl, by cases r <;> rfl, by cases r <;> rfl, ?_⟩
  intro b c
  constructor <;> intro h
  · cases r <;> cases b <;> simp only [beebookNxt] at h <;> cases h <;> rfl
  · cases r <;> cases c <;> simp only [beebookReverse, beebookNxt] at h <;> cases h <;> rfl

private theorem beebook_axm2 (b : BeebookBlock) : ∃ r, beebookRtbl b r := by
  cases b
  · exact ⟨.R1, (beebookRtbl_iff_mem_path .A .R1).mpr (by decide)⟩
  · exact ⟨.R1, (beebookRtbl_iff_mem_path .B .R1).mpr (by decide)⟩
  · exact ⟨.R1, (beebookRtbl_iff_mem_path .C .R1).mpr (by decide)⟩
  · exact ⟨.R2, (beebookRtbl_iff_mem_path .D .R2).mpr (by decide)⟩
  · exact ⟨.R2, (beebookRtbl_iff_mem_path .E .R2).mpr (by decide)⟩
  · exact ⟨.R2, (beebookRtbl_iff_mem_path .F .R2).mpr (by decide)⟩
  · exact ⟨.R2, (beebookRtbl_iff_mem_path .G .R2).mpr (by decide)⟩
  · exact ⟨.R4, (beebookRtbl_iff_mem_path .H .R4).mpr (by decide)⟩
  · exact ⟨.R4, (beebookRtbl_iff_mem_path .I .R4).mpr (by decide)⟩
  · exact ⟨.R3, (beebookRtbl_iff_mem_path .J .R3).mpr (by decide)⟩
  · exact ⟨.R3, (beebookRtbl_iff_mem_path .K .R3).mpr (by decide)⟩
  · exact ⟨.R1, (beebookRtbl_iff_mem_path .L .R1).mpr (by decide)⟩
  · exact ⟨.R4, (beebookRtbl_iff_mem_path .M .R4).mpr (by decide)⟩
  · exact ⟨.R3, (beebookRtbl_iff_mem_path .N .R3).mpr (by decide)⟩

private theorem beebook_axm4 (r : BeebookRoute) (b₁ b₂ c : BeebookBlock)
    (h₁ : beebookNxt r b₁ = some c) (h₂ : beebookNxt r b₂ = some c) : b₁ = b₂ := by
  have hrev := (beebook_reverse_symmetry r).2.2.2
  have h₁' : beebookNxt (beebookReverse r) c = some b₁ := (hrev b₁ c).mp h₁
  have h₂' : beebookNxt (beebookReverse r) c = some b₂ := (hrev b₂ c).mp h₂
  exact Option.some.inj (h₁'.symm.trans h₂')

private theorem beebook_axm9_dom (r : BeebookRoute) (b c : BeebookBlock)
    (h : beebookNxt r b = some c) : beebookRtbl b r ∧ b ≠ beebookLst r := by
  refine ⟨Or.inl (by simp [h]), ?_⟩
  cases r <;> cases b <;> simp only [beebookNxt] at h <;> cases h <;> decide

private theorem beebook_axm9_ran (r : BeebookRoute) (b c : BeebookBlock)
    (h : beebookNxt r b = some c) : beebookRtbl c r ∧ c ≠ beebookFst r := by
  refine ⟨Or.inr ⟨b, h⟩, ?_⟩
  cases r <;> cases b <;> simp only [beebookNxt] at h <;> cases h <;> decide

private theorem beebook_rank_lt (r : BeebookRoute) (b c : BeebookBlock)
    (h : beebookNxt r b = some c) :
    (beebookPath r).idxOf b < (beebookPath r).idxOf c := by
  cases r <;> cases b <;> simp only [beebookNxt] at h <;> cases h <;> decide

private theorem beebook_endpoint_not_interior (e : BeebookBlock) (s : BeebookRoute)
    (he : e = .L ∨ e = .M ∨ e = .C ∨ e = .G ∨ e = .N) :
    e ∉ {b | beebookRtbl b s} \ {beebookFst s, beebookLst s} := by
  rintro ⟨hmem, hnot⟩
  have hpath : e ∈ beebookPath s := (beebookRtbl_iff_mem_path e s).mp hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  rcases he with rfl | rfl | rfl | rfl | rfl <;> cases s
  all_goals
    first
    | exact hnot.1 rfl
    | exact hnot.2 rfl
    | exact False.elim (by revert hpath; decide)

/-- The concrete Event-B context `train_ctx0_beebook` (Listing 3, `main.tex:605-636`) verified to
satisfy all 13 axioms (`@axm1`–`@axm13`) of `train_ctx0` (Listing 2, `main.tex:578-603`). -/
def beebookCtx : TrainCtx0 BeebookRoute BeebookBlock where
  rtbl := {p | beebookRtbl p.1 p.2}
  nxt := beebookNxt
  fst := beebookFst
  lst := beebookLst
  axm2 := beebook_axm2
  axm3 r := ⟨beebookFst r, (beebookRtbl_iff_mem_path _ _).mpr (by cases r <;> decide)⟩
  axm4 := beebook_axm4
  axm7 r := (beebookRtbl_iff_mem_path _ _).mpr (by cases r <;> decide)
  axm8 r := (beebookRtbl_iff_mem_path _ _).mpr (by cases r <;> decide)
  axm9_dom := beebook_axm9_dom
  axm9_ran := beebook_axm9_ran
  axm10 r S _ himg := TrainCtx0.axm10_of_rank beebookNxt r
    (fun b ↦ (beebookPath r).idxOf b) (beebook_rank_lt r) S himg
  axm11 r := by cases r <;> decide
  axm12 r s _ := beebook_endpoint_not_interior (beebookFst r) s (by cases r <;> simp [beebookFst])
  axm13 r s _ := beebook_endpoint_not_interior (beebookLst r) s (by cases r <;> simp [beebookLst])

/-- Every route `r` in `train_ctx0_beebook` has its explicit `beebookPath r` as a valid linear
route path from `fst r` to `lst r`. -/
theorem beebook_isRoutePath (r : BeebookRoute) :
    beebookCtx.IsRoutePath r (beebookPath r) where
  nodup := by cases r <;> decide
  mem_iff b := (beebookRtbl_iff_mem_path b r).symm
  head_eq := by cases r <;> rfl
  last_eq := by cases r <;> rfl
  step_nxt i hi := by
    cases r <;> rcases i with _ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | (simp [beebookPath] at hi; done) | (simp [beebookPath] at hi; omega)

private theorem beebookNxt_isSome_of_mem_path (r : BeebookRoute) (b : BeebookBlock)
    (hp : b ∈ beebookPath r) (hne : b ≠ beebookLst r) : (beebookNxt r b).isSome := by
  cases r <;> cases b
  all_goals
    first
    | decide
    | exact False.elim (hne rfl)
    | exact False.elim (by revert hp; decide)

/-- Stronger bijectivity property of `train_ctx0_beebook`: for every route `r`, `nxt(r)` is
total on `rtbl~[{r}] \ {lst(r)}` and surjective onto `rtbl~[{r}] \ {fst(r)}`. -/
theorem beebookCtx_bijective (r : BeebookRoute) :
    (∀ b, beebookRtbl b r → b ≠ beebookLst r → (beebookNxt r b).isSome) ∧
      (∀ c, beebookRtbl c r → c ≠ beebookFst r → ∃ b, beebookNxt r b = some c) := by
  constructor
  · intro b hmem hne
    exact beebookNxt_isSome_of_mem_path r b ((beebookRtbl_iff_mem_path b r).mp hmem) hne
  · intro c hmem hne
    have hrev := (beebook_reverse_symmetry r).2.2.2
    have hp : c ∈ beebookPath (beebookReverse r) := by
      rw [(beebook_reverse_symmetry r).1, List.mem_reverse]
      exact (beebookRtbl_iff_mem_path c r).mp hmem
    have hne' : c ≠ beebookLst (beebookReverse r) := by
      rw [(beebook_reverse_symmetry r).2.2.1]
      exact hne
    have hdom := beebookNxt_isSome_of_mem_path (beebookReverse r) c hp hne'
    cases h : beebookNxt (beebookReverse r) c with
    | none => simp [h] at hdom
    | some b => exact ⟨b, (hrev b c).mpr h⟩

/-- Decidable check for block disjointness of two routes in `train_ctx0_beebook`. -/
@[expose] def beebookNonConflictingBool (r₁ r₂ : BeebookRoute) : Bool :=
  (beebookPath r₁).all (fun b ↦ !(beebookPath r₂).contains b)

/-- Complete characterization of non-conflicting route pairs in `train_ctx0_beebook`
(REQ2, `main.tex:651-658`). -/
theorem beebook_nonConflicting_iff (r₁ r₂ : BeebookRoute) :
    beebookCtx.NonConflicting r₁ r₂ ↔ beebookNonConflictingBool r₁ r₂ = true := by
  rw [beebookCtx.nonConflicting_iff]
  simp only [beebookCtx, Set.mem_ofPred_eq, beebookRtbl_iff_mem_path, beebookNonConflictingBool,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h b hb₁
    by_contra hmem
    have hb₂ : b ∈ beebookPath r₂ := by
      have hct : (beebookPath r₂).contains b = true := by
        cases hc : (beebookPath r₂).contains b with
        | true => rfl
        | false => exact False.elim (hmem hc)
      exact List.contains_iff_mem.mp hct
    exact h b ⟨hb₁, hb₂⟩
  · rintro h b ⟨hb₁, hb₂⟩
    have hct : (beebookPath r₂).contains b = true := List.contains_iff_mem.mpr hb₂
    have hfalse : (beebookPath r₂).contains b = false := h b hb₁
    rw [hct] at hfalse
    cases hfalse

/-- REQ2 (`main.tex:651`): Route 1 and Route 10 do not conflict in `train_ctx0_beebook`. -/
theorem beebook_nonConflicting_R1_R10 :
    beebookCtx.NonConflicting .R1 .R10 :=
  (beebook_nonConflicting_iff .R1 .R10).mpr (by decide)

/-- REQ2 (`main.tex:651, 677`): Route 2 and Route 5 do not conflict in `train_ctx0_beebook`. -/
theorem beebook_nonConflicting_R2_R5 :
    beebookCtx.NonConflicting .R2 .R5 :=
  (beebook_nonConflicting_iff .R2 .R5).mpr (by decide)

end Papers.arxiv_2205_08988
