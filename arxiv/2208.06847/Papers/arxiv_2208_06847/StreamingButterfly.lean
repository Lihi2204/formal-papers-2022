module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polymorphic Streaming Butterfly Combinators on Multi-Tape Turing Machines

Provides generic cyclic bit-rotation butterfly combinators (`tabulateLSB`, `setOfBits`, `evens`,
`passOddsList`, `passStep`, `passStep_tabulateLSB_rotate`) and their quantitative single-pass
multi-tape Turing-machine complexity certificates (`computableInO_streamMap`, `computableInO_evens`,
`computableInO_passStep`, `computableInO_lastElem`, `computableInO_natToUnary_cube`) used to
realize the `2 ^ n · poly(m, n)` subset-convolution DP of `arXiv:2208.06847` Section 6.

## Main definitions

* `Papers.arxiv_2208_06847.evens`, `passOddsList`, `passStep`: cyclic butterfly pass.
* `Papers.arxiv_2208_06847.tabulateLSB`, `setOfBits`: `2 ^ n`-entry subset table ordering.

## Main results

* `Papers.arxiv_2208_06847.passStep_tabulateLSB_rotate`
* `Papers.arxiv_2208_06847.computableInO_streamMap`
* `Papers.arxiv_2208_06847.computableInO_passStep`
* `Papers.arxiv_2208_06847.computableInO_lastElem`
* `Papers.arxiv_2208_06847.computableInO_natToUnary_cube`
-/

public section

namespace Papers.arxiv_2208_06847

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### List Butterfly Definitions & Rotation Lemmas -/

/-- Elements at even indices `0, 2, 4, ...`. -/
@[expose] def evens {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

/-- Elements at odd indices `1, 3, 5, ...`. -/
@[expose] def odds {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: odds rest

/-- Combine consecutive pairs `(a, b)` via `f`. -/
@[expose] def passOddsList {α : Type*} (f : α → α → α) : List α → List α
  | a :: b :: rest => f a b :: passOddsList f rest
  | _ => []

/-- One butterfly rotation pass: evens first, then combined odd pairs. -/
@[expose] def passStep {α : Type*} (f : α → α → α) (L : List α) : List α :=
  evens L ++ passOddsList f L

/-- Interleave two lists element by element. -/
@[expose] def interleave {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by simp_wf; omega

theorem length_interleave {α : Type*} (xs ys : List α) :
    (interleave xs ys).length = xs.length + ys.length := by
  fun_induction interleave xs ys <;> simp [*]
  omega

theorem evens_interleave {α : Type*} (xs ys : List α) (h : xs.length = ys.length) :
    evens (interleave xs ys) = xs := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, evens]

theorem passOddsList_interleave {α : Type*} (f : α → α → α) (xs ys : List α)
    (h : xs.length = ys.length) :
    passOddsList f (interleave xs ys) = List.zipWith f xs ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, passOddsList]

theorem interleave_append {α : Type*} (xs₁ ys₁ xs₂ ys₂ : List α)
    (h : xs₁.length = ys₁.length) :
    interleave xs₁ ys₁ ++ interleave xs₂ ys₂ = interleave (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction xs₁ generalizing ys₁ <;> cases ys₁ <;> simp_all [interleave]

/-- Tabulate a function on `m`-bit lists in LSB-first order (length `2 ^ m`). -/
@[expose] def tabulateLSB {α : Type*} : ℕ → (List Bool → α) → List α
  | 0, f => [f []]
  | m + 1, f => interleave (tabulateLSB m (fun bs ↦ f (false :: bs)))
      (tabulateLSB m (fun bs ↦ f (true :: bs)))

/-- Base case of `tabulateLSB` on `0` bits. -/
theorem tabulateLSB_zero {α : Type*} (f : List Bool → α) : tabulateLSB 0 f = [f []] :=
  rfl

theorem length_tabulateLSB {α : Type*} (m : ℕ) (f : List Bool → α) :
    (tabulateLSB m f).length = 2 ^ m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [tabulateLSB, length_interleave, ih, pow_succ]; omega

theorem tabulateLSB_congr {α : Type*} {m : ℕ} {f g : List Bool → α}
    (h : ∀ bs, bs.length = m → f bs = g bs) :
    tabulateLSB m f = tabulateLSB m g := by
  induction m generalizing f g with
  | zero => simp [tabulateLSB, h [] rfl]
  | succ m ih =>
    simp only [tabulateLSB]
    congr 1
    · exact ih fun bs hbs ↦ h (false :: bs) (by simp [hbs])
    · exact ih fun bs hbs ↦ h (true :: bs) (by simp [hbs])

theorem map_tabulateLSB {α β : Type*} (m : ℕ) (h : α → β) (g : List Bool → α) :
    (tabulateLSB m g).map h = tabulateLSB m (fun bs ↦ h (g bs)) := by
  have hinter : ∀ (xs ys : List α), (interleave xs ys).map h =
      interleave (xs.map h) (ys.map h) := by
    intro xs ys
    fun_induction interleave xs ys <;> simp [interleave, *]
  induction m generalizing g with
  | zero => rfl
  | succ m ih => simp only [tabulateLSB, hinter, ih]

theorem mem_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) {a : α}
    (ha : a ∈ tabulateLSB m g) : ∃ bs : List Bool, bs.length = m ∧ g bs = a := by
  have hinter : ∀ (xs ys : List α) {z : α}, z ∈ interleave xs ys → z ∈ xs ∨ z ∈ ys := by
    intro xs ys z
    fun_induction interleave xs ys <;> simp [*]
    tauto
  induction m generalizing g with
  | zero =>
    simp only [tabulateLSB, List.mem_singleton] at ha
    exact ⟨[], rfl, ha.symm⟩
  | succ m ih =>
    rcases hinter _ _ ha with h1 | h2
    · obtain ⟨bs, hbs, rfl⟩ := ih _ h1
      exact ⟨false :: bs, by simp [hbs], rfl⟩
    · obtain ⟨bs, hbs, rfl⟩ := ih _ h2
      exact ⟨true :: bs, by simp [hbs], rfl⟩

theorem zipWith_tabulateLSB {α : Type*} (m : ℕ) (f : α → α → α) (g₁ g₂ : List Bool → α) :
    List.zipWith f (tabulateLSB m g₁) (tabulateLSB m g₂) =
      tabulateLSB m fun bs ↦ f (g₁ bs) (g₂ bs) := by
  induction m generalizing g₁ g₂ with
  | zero => rfl
  | succ m ih =>
    have key : ∀ (a₁ b₁ a₂ b₂ : List α), a₁.length = b₁.length → a₂.length = b₂.length →
        a₁.length = a₂.length →
        List.zipWith f (interleave a₁ b₁) (interleave a₂ b₂) =
          interleave (List.zipWith f a₁ a₂) (List.zipWith f b₁ b₂) := by
      intro a₁ b₁ a₂ b₂ h1 h2 h12
      induction a₁ generalizing b₁ a₂ b₂ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [List.length_cons, List.length_nil] at h1 h2 h12 <;> try omega
      · simp [interleave]
      · simp only [interleave, List.zipWith_cons_cons, List.cons.injEq, true_and]
        apply_assumption <;> omega
    rw [tabulateLSB, tabulateLSB, tabulateLSB,
      key _ _ _ _ (by simp [length_tabulateLSB]) (by simp [length_tabulateLSB])
        (by simp [length_tabulateLSB]), ih, ih]

theorem tabulateLSB_append_eq {α : Type*} (m : ℕ) (g : List Bool → α) :
    tabulateLSB m (fun bs ↦ g (bs ++ [false])) ++
        tabulateLSB m (fun bs ↦ g (bs ++ [true])) =
      tabulateLSB (m + 1) g := by
  induction m generalizing g with
  | zero => simp [tabulateLSB, interleave]
  | succ m ih =>
    rw [tabulateLSB, tabulateLSB, interleave_append _ _ _ _ (by simp [length_tabulateLSB])]
    simp only [List.cons_append]
    rw [ih (fun bs ↦ g (false :: bs)), ih (fun bs ↦ g (true :: bs))]
    rfl

private theorem getLast?_interleave {α : Type*} (xs ys : List α)
    (h : xs.length = ys.length) (hne : ys ≠ []) :
    (interleave xs ys).getLast? = ys.getLast? := by
  match xs, ys with
  | _, [] => exact absurd rfl hne
  | [], _ :: _ | [_], _ :: _ :: _ | _ :: _ :: _, [_] => simp at h
  | [_], [_] => simp [interleave]
  | _ :: x' :: xs', _ :: y' :: ys' =>
    have hlen : (x' :: xs').length = (y' :: ys').length := by
      simp only [List.length_cons] at h ⊢; omega
    simpa [interleave] using getLast?_interleave (x' :: xs') (y' :: ys') hlen (List.cons_ne_nil _ _)

theorem getLast?_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) :
    (tabulateLSB m g).getLast? = some (g (List.replicate m true)) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [tabulateLSB, getLast?_interleave _ _ (by simp [length_tabulateLSB])
      (by intro he; have := congrArg List.length he; simp [length_tabulateLSB] at this),
      ih fun bs ↦ g (true :: bs), List.replicate_succ]

theorem foldl_last_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) (d : α) :
    (tabulateLSB m g).foldl (fun _ x ↦ x) d = g (List.replicate m true) := by
  have hfl (l : List α) : ∀ d, l ≠ [] → some (l.foldl (fun _ x ↦ x) d) = l.getLast? := by
    induction l with
    | nil => exact fun _ hne ↦ absurd rfl hne
    | cons a t ih =>
      cases t with
      | nil => exact fun _ _ ↦ rfl
      | cons b t => exact fun _ _ ↦ ih a (List.cons_ne_nil _ _)
  refine Option.some.inj ((hfl (tabulateLSB m g) d ?_).trans (getLast?_tabulateLSB m g))
  intro he
  simpa [length_tabulateLSB] using congrArg List.length he

/-- Subset of `Fin n` represented by a bit list `bs`. -/
@[expose] def setOfBits (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ bs.getD j.val false = true

/-- Membership characterization for `setOfBits`. -/
theorem mem_setOfBits_iff {n : ℕ} {bs : List Bool} {j : Fin n} :
    j ∈ setOfBits n bs ↔ bs.getD j.val false = true := by
  simp [setOfBits]

/-- `setOfBits` on the empty bit list is `∅`. -/
theorem setOfBits_nil (n : ℕ) : setOfBits n [] = ∅ := by
  ext j; simp [mem_setOfBits_iff]

theorem setOfBits_replicate_true (n : ℕ) :
    setOfBits n (List.replicate n true) = Finset.univ := by
  ext j; simp [setOfBits]

private theorem rotate_cons_rotate_sub {α : Type*} {n i : ℕ} (hi : i < n) (b : α)
    (r : List α) (hr : r.length + 1 = n) :
    (r ++ [b]).rotate (n - (i + 1)) = (b :: r).rotate (n - i) := by
  have h1 : r ++ [b] = (b :: r).rotate 1 := by simp [List.rotate_cons_succ]
  rw [h1, List.rotate_rotate]
  congr 1; omega

private theorem getD_rotate_cons {n i : ℕ} (hi : i < n) (b : Bool)
    (r : List Bool) (hr : r.length + 1 = n) (d : Bool) (j : Fin n) :
    ((b :: r).rotate (n - i)).getD j.val d =
      if j.val = i then b else ((false :: r).rotate (n - i)).getD j.val d := by
  have hlen : (b :: r).length = n := by simp [hr]
  have hlenf : (false :: r).length = n := by simp [hr]
  have hj : j.val < ((b :: r).rotate (n - i)).length := by
    rw [List.length_rotate, hlen]; exact j.isLt
  have hjf : j.val < ((false :: r).rotate (n - i)).length := by
    rw [List.length_rotate, hlenf]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hj, List.getElem_rotate]
  by_cases hji : j.val = i
  · subst hji
    simp only [hlen, Nat.add_sub_of_le j.isLt.le, Nat.mod_self, List.getElem_cons_zero, ↓reduceIte]
  · rw [ite_eq_right hji, List.getD_eq_getElem _ _ hjf, List.getElem_rotate]
    have hnz : (j.val + (n - i)) % n ≠ 0 := by
      intro h0
      rcases Nat.lt_or_ge j.val i with hlt | hgt
      · have hsum : j.val + (n - i) < n := by omega
        rw [Nat.mod_eq_of_lt hsum] at h0; omega
      · have hsum : j.val + (n - i) = (j.val - i) + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    simp only [hlen, hlenf, hk, List.getElem_cons_succ]

private theorem setOfBits_rotate_true {n i : ℕ} (hi : i < n) (r : List Bool)
    (hr : r.length + 1 = n) :
    setOfBits n ((true :: r).rotate (n - i)) =
      insert ⟨i, hi⟩ (setOfBits n ((false :: r).rotate (n - i))) := by
  ext j
  simp only [setOfBits, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, getD_rotate_cons hi true r hr false j]
  by_cases hji : j.val = i <;> simp [hji]

private theorem setOfBits_rotate_true_erase {n i : ℕ} (hi : i < n) (r : List Bool)
    (hr : r.length + 1 = n) :
    (setOfBits n ((true :: r).rotate (n - i))).erase ⟨i, hi⟩ =
      setOfBits n ((false :: r).rotate (n - i)) := by
  rw [setOfBits_rotate_true hi r hr, Finset.erase_insert]
  simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
    getD_rotate_cons hi false r hr false ⟨i, hi⟩, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]

/-- Cyclic bit-rotation identity for one butterfly pass `passStep f`. -/
theorem passStep_tabulateLSB_rotate {α : Type*} {n i : ℕ} (hn : 0 < n) (hi : i < n)
    (f : α → α → α) (G : Finset (Fin n) → α) :
    passStep f (tabulateLSB n fun bs ↦ G (setOfBits n (bs.rotate (n - i)))) =
      tabulateLSB n fun bs ↦
        let S := setOfBits n (bs.rotate (n - (i + 1)))
        if ⟨i, hi⟩ ∈ S then f (G (S.erase ⟨i, hi⟩)) (G S) else G S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [passStep, tabulateLSB,
    evens_interleave _ _ (by simp [length_tabulateLSB]),
    passOddsList_interleave _ _ _ (by simp [length_tabulateLSB]),
    zipWith_tabulateLSB, ← tabulateLSB_append_eq]
  refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun r hr ↦ ?_) (tabulateLSB_congr fun r hr ↦ ?_)
  · rw [rotate_cons_rotate_sub hi false r (by omega)]
    have hnot : (⟨i, hi⟩ : Fin (m + 1)) ∉ setOfBits (m + 1) ((false :: r).rotate (m + 1 - i)) := by
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        getD_rotate_cons hi false r (by omega) false ⟨i, hi⟩, ↓reduceIte, Bool.false_eq_true,
        not_false_eq_true]
    simp [hnot]
  · rw [rotate_cons_rotate_sub hi true r (by omega)]
    have hmem : (⟨i, hi⟩ : Fin (m + 1)) ∈ setOfBits (m + 1) ((true :: r).rotate (m + 1 - i)) := by
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        getD_rotate_cons hi true r (by omega) false ⟨i, hi⟩, ↓reduceIte]
    simp [hmem, setOfBits_rotate_true_erase hi r (by omega)]

private theorem length_evens_add_passOddsList {α : Type*} (fn : α → α → α) :
    ∀ xs : List α, (evens xs).length + (passOddsList fn xs).length = xs.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    simp only [evens, passOddsList, List.length_cons]
    have := length_evens_add_passOddsList fn rest; omega

theorem length_passStep_le {α : Type*} (fn : α → α → α) (L : List α) :
    (passStep fn L).length ≤ L.length := by
  simp only [passStep, List.length_append, length_evens_add_passOddsList fn L, le_rfl]

private theorem mem_evens_subset {α : Type*} : ∀ (xs : List α) {y : α}, y ∈ evens xs → y ∈ xs
  | [], _, hy => by simp [evens] at hy
  | [a], _, hy => by simpa [evens] using hy
  | a :: b :: rest, y, hy => by
    simp only [evens, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_evens_subset rest hy))

private theorem mem_passOddsList_exists {α : Type*} (fn : α → α → α) :
    ∀ (xs : List α) {y : α}, y ∈ passOddsList fn xs → ∃ a ∈ xs, ∃ b ∈ xs, y = fn a b
  | [], _, hy => by simp [passOddsList] at hy
  | [_], _, hy => by simp [passOddsList] at hy
  | a :: b :: rest, y, hy => by
    simp only [passOddsList, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := mem_passOddsList_exists fn rest hy
      exact ⟨u, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),
        v, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv), rfl⟩

theorem mem_passStep {α : Type*} (fn : α → α → α) (L : List α) {z : α}
    (hz : z ∈ passStep fn L) : z ∈ L ∨ ∃ a ∈ L, ∃ b ∈ L, z = fn a b := by
  simp only [passStep, List.mem_append] at hz
  rcases hz with h1 | h2
  · exact Or.inl (mem_evens_subset L h1)
  · exact Or.inr (mem_passOddsList_exists fn L h2)

/-! ### Generic Streaming `ComputableInO` Primitives -/

theorem length_encList_le_of_forall {α : Type} (encA : α ↪ List Bool)
    (L : List α) (B : ℕ) (hB : ∀ a ∈ L, (encA a).length ≤ B) :
    (encList encA L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hB a List.mem_cons_self
    have hr := ih fun b hb ↦ hB b (List.mem_cons_of_mem _ hb)
    have hmul : (rest.length + 1) * (2 * B + 1) = rest.length * (2 * B + 1) + (2 * B + 1) := by ring
    omega

theorem computableInO_of_bigO {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {t s T S : α → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t s) (hT : t ≼ T) (hS : s ≼ S)
    (hl : (fun a ↦ (encOut (f a)).length) ≼ S) : ComputableInO f encIn encOut T S := by
  obtain ⟨k₁, h₁⟩ := hT
  obtain ⟨k₂, h₂⟩ := hS
  obtain ⟨k₃, h₃⟩ := hl
  exact .of_bounds h (k₁ + k₂ + k₃) (fun a ↦ (h₁ a).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun a ↦ (h₂ a).trans (Nat.mul_le_mul_right _ (by omega)))
    (fun a ↦ (h₃ a).trans (Nat.mul_le_mul_right _ (by omega)))

private theorem streamMap_streamEmit {P α β : Type} (encB : β ↪ List Bool) (fn : P × α → β)
    (p : P) (L : List α) :
    encList encB (L.map fun a ↦ fn (p, a)) =
      streamEmit (fun q : P × α ↦ q.1) (fun q ↦ encList encB [fn q]) p L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, encList_cons, streamEmit, encList_nil, List.append_nil, ih]

private theorem streamState_const_fst {P α : Type} (p : P) (L : List α) (j : ℕ) :
    streamState p (fun q : P × α ↦ q.1) L j = p := by
  have htake : ∀ xs : List α, xs.foldl (fun st (_ : α) ↦ st) p = p := by
    intro xs; induction xs <;> simp [*]
  exact htake (L.take j)

/-- Single-pass streaming map with read-only parameter `p : P` in `O(|L| · poly(|p| + max |a|))`. -/
theorem computableInO_streamMap {P α β : Type}
    {encP : P ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {fn : P × α → β} (hfn : ComputableInPolyTime fn (encPair encP encA) encB) :
    ∃ d, ComputableInO (fun q : P × List α ↦ q.2.map fun a ↦ fn (q.1, a))
      (encPair encP (encList encA)) (encList encB)
      (fun q ↦ (encP q.1).length + (encList encA q.2).length +
        (q.2.length + 1) * ((encP q.1).length + listMax (fun a ↦ (encA a).length) q.2 + 1) ^ d)
      (fun q ↦ (encP q.1).length + (encList encA q.2).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a ↦ (encA a).length) q.2 + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun q : P × α ↦ q.1) (encPair encP encA) encP :=
    fst encP encA
  have hemit : ComputableInPolyTime (fun q : P × α ↦ [fn q]) (encPair encP encA) (encList encB) :=
    cons' hfn (const [])
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encA) (encS := encP) (encB := encB) (encIn := encPair encP (encList encA))
    (init := Prod.fst) (elems := Prod.snd) (fun _ ↦ rfl)
    hnext hemit (g := fun q : P × List α ↦ q.2.map fun a ↦ fn (q.1, a))
    (fun q ↦ streamMap_streamEmit encB fn q.1 q.2)
    (lMax := fun q ↦ (encP q.1).length + listMax (fun a ↦ (encA a).length) q.2)
    (fun q j _ ↦ by rw [streamState_const_fst]; omega)
    (fun q j hj ↦ (le_listMax (f := fun a ↦ (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  refine ⟨d, computableInO_of_bigO h ?hT ?hS ((BigOLe.of_le h.length_le).trans ?hT)⟩
  · refine .const_mul c (.add (.add (.of_le_linear 2 1 fun q ↦ by rw [length_encPair]; omega)
      (.of_le fun q ↦ Nat.le_add_left _ _)) (.const 1 _))
  · refine .const_mul c (.add (.of_le fun q ↦
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)) (.const 1 _))

private theorem evens_odds_streamEmit {α : Type} (encA : α ↪ List Bool) (L : List α) :
    ∀ b : Bool,
      encList encA (if b then evens L else odds L) =
        streamEmit (fun p : Bool × α ↦ !p.1)
          (fun p ↦ encList encA (if p.1 then [p.2] else [])) b L := by
  match L with
  | [] => intro b; cases b <;> rfl
  | [a] => intro b; cases b <;> simp [evens, odds, streamEmit, encList_cons, encList_nil]
  | a :: b' :: rest =>
    intro b
    have ih := evens_odds_streamEmit encA rest b
    cases b <;> simpa [evens, odds, streamEmit, encList_cons, encList_nil] using ih

private theorem length_encList_evens_or_odds_le {α : Type} (encA : α ↪ List Bool)
    (b : Bool) (L : List α) :
    (encList encA (if b then evens L else odds L)).length ≤ (encList encA L).length := by
  match L with
  | [] => cases b <;> simp [evens, odds]
  | [a] => cases b <;> simp [evens, odds]
  | a :: b' :: rest =>
    have ih := length_encList_evens_or_odds_le encA b rest
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, odds, evens, encList_cons,
      List.length_append] at ih ⊢ <;> omega

/-- Single-pass streaming `evens`. -/
theorem computableInO_evens {α : Type} (encA : α ↪ List Bool) :
    ∃ d, ComputableInO (evens (α := α)) (encList encA) (encList encA)
      (fun L ↦ (encList encA L).length +
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ d)
      (fun L ↦ (encList encA L).length +
        (listMax (fun a ↦ (encA a).length) L + 1) ^ d) := by
  have hnext : ComputableInPolyTime (fun p : Bool × α ↦ !p.1) (encPair encBool encA) encBool :=
    (ComputableInDegree.of_finite Bool.not).computableInPolyTime.comp (fst encBool encA)
  have hemit : ComputableInPolyTime (fun p : Bool × α ↦ if p.1 then [p.2] else [])
      (encPair encBool encA) (encList encA) :=
    (fst encBool encA).ite (cons' (snd encBool encA) (const [])) (const [])
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encA) (encS := encBool) (encB := encA) (encIn := encPair encBool (encList encA))
    (init := Prod.fst) (elems := Prod.snd) (fun _ ↦ rfl)
    hnext hemit (g := fun p : Bool × List α ↦ if p.1 then evens p.2 else odds p.2)
    (fun p ↦ evens_odds_streamEmit encA p.2 p.1)
    (lMax := fun p ↦ listMax (fun a ↦ (encA a).length) p.2 + 1)
    (fun _ _ _ ↦ by simp [encBool_apply])
    (fun p j hj ↦ (le_listMax (f := fun a ↦ (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_succ _))
  have hpair : ComputableInO (fun p : Bool × List α ↦ if p.1 then evens p.2 else odds p.2)
      (encPair encBool (encList encA)) (encList encA)
      (fun p ↦ (encList encA p.2).length +
        (p.2.length + 1) * (listMax (fun a ↦ (encA a).length) p.2 + 1) ^ d)
      (fun p ↦ (encList encA p.2).length +
        (listMax (fun a ↦ (encA a).length) p.2 + 1) ^ d) := by
    have hpow (L : List α) : (listMax (fun a ↦ (encA a).length) L + 1 + 1) ^ d ≤
        2 ^ d * (listMax (fun a ↦ (encA a).length) L + 1) ^ d :=
      (Nat.pow_le_pow_left (by omega) d).trans_eq (Nat.mul_pow _ _ _)
    refine computableInO_of_bigO h (.const_mul c (.add (.add (.of_le_linear 1 3 fun p ↦ ?_)
      ⟨2 ^ d, fun p ↦ ?_⟩) (.const 1 _))) (.const_mul c (.add ⟨2 ^ d, fun p ↦ ?_⟩ (.const 1 _)))
      (.of_le fun p ↦ (length_encList_evens_or_odds_le encA p.1 p.2).trans (Nat.le_add_right _ _))
    · rw [length_encPair]; cases p.1 <;> simp only [encBool_apply, List.length_singleton] <;> omega
    · refine (Nat.mul_le_mul_left _ (hpow p.2)).trans ?_
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.le_add_left _ _))
    · exact (hpow p.2).trans (Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))
  have hwrap : ComputableInO (fun L : List α ↦ (true, L))
      (encList encA) (encPair encBool (encList encA))
      (fun L ↦ (encList encA L).length) (fun L ↦ (encList encA L).length) :=
    ((ComputableInO.const (encIn := encList encA) (encMid := encBool) true).prod
      (ComputableInO.id' (encMid := encList encA))).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
  exact ⟨d, (hpair.comp hwrap).mono 2 (fun _ ↦ by dsimp; omega) (fun _ ↦ by dsimp; omega)⟩

private def passOddsFrom {α : Type*} (fn : α → α → α) : Option α → List α → List α
  | none, [] => []
  | none, [_] => []
  | none, a :: b :: rest => fn a b :: passOddsFrom fn none rest
  | some _, [] => []
  | some a, b :: rest => fn a b :: passOddsFrom fn none rest

private theorem passOddsFrom_none_eq {α : Type*} (fn : α → α → α) (L : List α) :
    passOddsFrom fn none L = passOddsList fn L := by
  match L with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => simp [passOddsFrom, passOddsList, passOddsFrom_none_eq fn rest]

private theorem passOddsFrom_streamEmit {α : Type} (encA : α ↪ List Bool) (fn : α → α → α)
    (o : Option α) (L : List α) :
    encList encA (passOddsFrom fn o L) =
      streamEmit (fun q : Option α × α ↦ match q.1 with | none => some q.2 | some _ => none)
        (fun q ↦ encList encA (match q.1 with | none => [] | some a => [fn a q.2])) o L := by
  match o, L with
  | none, [] => rfl
  | none, [a] => simp [passOddsFrom, streamEmit]
  | none, a :: b :: rest =>
    rw [passOddsFrom, streamEmit]
    simp only [encList_nil, List.nil_append, streamEmit, encList_cons, List.append_nil]
    exact congrArg _ (passOddsFrom_streamEmit encA fn none rest)
  | some a, [] => rfl
  | some a, b :: rest =>
    rw [passOddsFrom, streamEmit]
    simp only [encList_cons, encList_nil, List.append_nil]
    exact congrArg _ (passOddsFrom_streamEmit encA fn none rest)

private theorem streamState_optPair_mem {α : Type} (L : List α) (j : ℕ) (o : Option α) :
    let st := streamState o
      (fun q : Option α × α ↦ match q.1 with | none => some q.2 | some _ => none) L j
    st = none ∨ st = o ∨ ∃ a ∈ L, st = some a := by
  have htake : ∀ xs : List α, xs ⊆ L → ∀ s : Option α,
      let st := xs.foldl (fun st a ↦ match st with | none => some a | some _ => none) s
      st = none ∨ st = s ∨ ∃ a ∈ L, st = some a := by
    intro xs hsub s
    induction xs generalizing s with
    | nil => exact Or.inr (Or.inl rfl)
    | cons a xs ih =>
      simp only [List.foldl_cons]
      have ha : a ∈ L := hsub List.mem_cons_self
      have hsub' : xs ⊆ L := fun z hz ↦ hsub (List.mem_cons_of_mem _ hz)
      cases s with
      | none =>
        exact (ih hsub' (some a)).imp_right fun h ↦ h.elim (fun h ↦ Or.inr ⟨a, ha, h⟩) Or.inr
      | some _ =>
        exact (ih hsub' none).elim Or.inl fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)
  exact htake (L.take j) (List.take_subset j L) o

/-- Streaming butterfly pass `passStep fn` in `O(|L| · poly(max |a|))`. -/
theorem computableInO_passStep {α : Type} {encA : α ↪ List Bool}
    {fn : α → α → α} (hfn : ComputableInPolyTime (fun p : α × α ↦ fn p.1 p.2)
      (encPair encA encA) encA) :
    ∃ d, ComputableInO (passStep fn) (encList encA) (encList encA)
      (fun L ↦ (encList encA L).length +
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ d)
      (fun L ↦ (encList encA L).length +
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ d) := by
  obtain ⟨de, hev⟩ := computableInO_evens encA
  have hnext : ComputableInPolyTime
      (fun q : Option α × α ↦ match q.1 with | none => some q.2 | some _ => none)
      (encPair (encOption encA) encA) (encOption encA) := by
    have heq : (fun q : Option α × α ↦ match q.1 with | none => some q.2 | some _ => none) =
        fun q ↦ q.1.elim (some q.2) fun _ ↦ none := by funext ⟨o, a⟩; cases o <;> rfl
    rw [heq]
    exact optionElimWithInput (fst _ _) ((optionSome encA).comp (snd _ _)) (const none)
  have hemit : ComputableInPolyTime
      (fun q : Option α × α ↦ match q.1 with | none => [] | some a => [fn a q.2])
      (encPair (encOption encA) encA) (encList encA) := by
    have heq : (fun q : Option α × α ↦ match q.1 with | none => [] | some a => [fn a q.2]) =
        fun q ↦ q.1.elim [] fun a ↦ [fn a q.2] := by funext ⟨o, b⟩; cases o <;> rfl
    rw [heq]
    refine optionElimWithInput (fst _ _) (const []) ?_
    exact cons' (hfn.comp ((snd _ _).prod ((snd (encOption encA) encA).comp (fst _ _))))
      (const [])
  obtain ⟨c, do_, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encA) (encS := encOption encA) (encB := encA)
    (encIn := encPair (encOption encA) (encList encA))
    (init := Prod.fst) (elems := Prod.snd) (fun _ ↦ rfl)
    hnext hemit (g := fun q : Option α × List α ↦ passOddsFrom fn q.1 q.2)
    (fun q ↦ passOddsFrom_streamEmit encA fn q.1 q.2)
    (lMax := fun q ↦ (encOption encA q.1).length + listMax (fun a ↦ (encA a).length) q.2 + 1)
    (fun q j _ ↦ by
      rcases streamState_optPair_mem q.2 j q.1 with h1 | h1 | ⟨a, ha, h1⟩
      · rw [h1]; simp
      · rw [h1]; omega
      · rw [h1, encOption_some, List.length_cons]
        have := le_listMax (f := fun a ↦ (encA a).length) ha; omega)
    (fun q j hj ↦ (le_listMax (f := fun a ↦ (encA a).length) (List.getElem_mem hj)).trans
      (by omega))
  have haux : ComputableInO (fun q : Option α × List α ↦ passOddsFrom fn q.1 q.2)
      (encPair (encOption encA) (encList encA)) (encList encA)
      (fun q ↦ (encOption encA q.1).length + (encList encA q.2).length +
        (q.2.length + 1) * ((encOption encA q.1).length +
          listMax (fun a ↦ (encA a).length) q.2 + 1) ^ do_)
      (fun q ↦ (encOption encA q.1).length + (encList encA q.2).length +
        (q.2.length + 1) * ((encOption encA q.1).length +
          listMax (fun a ↦ (encA a).length) q.2 + 1) ^ do_) := by
    have hpow (q : Option α × List α) :
        ((encOption encA q.1).length + listMax (fun a ↦ (encA a).length) q.2 + 1 + 1) ^ do_ ≤
          2 ^ do_ *
            ((encOption encA q.1).length + listMax (fun a ↦ (encA a).length) q.2 + 1) ^ do_ :=
      (Nat.pow_le_pow_left (by omega) do_).trans_eq (Nat.mul_pow _ _ _)
    refine computableInO_of_bigO h ?hT (.const_mul c (.add ⟨2 ^ do_, fun q ↦ ?_⟩ (.const 1 _)))
      ((BigOLe.of_le h.length_le).trans ?hT)
    · refine .const_mul c (.add (.add (.of_le_linear 2 1 fun q ↦ by rw [length_encPair]; omega)
        ⟨2 ^ do_, fun q ↦ ?_⟩) (.const 1 _))
      refine (Nat.mul_le_mul_left _ (hpow q)).trans ?_
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.le_add_left _ _))
    · exact (hpow q).trans (Nat.mul_le_mul_left _ (Nat.le_succ_of_le
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _))))
  have hwrap : ComputableInO (fun L : List α ↦ ((none : Option α), L))
      (encList encA) (encPair (encOption encA) (encList encA))
      (fun L ↦ (encList encA L).length) (fun L ↦ (encList encA L).length) :=
    ((ComputableInO.const (encIn := encList encA) (encMid := encOption encA) none).prod
      (ComputableInO.id' (encMid := encList encA))).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
  have hodds : ComputableInO (passOddsList fn) (encList encA) (encList encA)
      (fun L ↦ (encList encA L).length +
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ do_)
      (fun L ↦ (encList encA L).length +
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ do_) := by
    refine ((haux.comp hwrap).mono 4 (fun L ↦ ?_) (fun L ↦ ?_)).of_enc_eq
      fun L ↦ congrArg (encList encA) (passOddsFrom_none_eq fn L).symm
    all_goals simp only [encOption_none, List.length_nil, zero_add]; omega
  let d := max de do_
  have hcomb := ComputableInO.listAppend' hev hodds
  refine ⟨d, hcomb.mono 4 (fun L ↦ ?_) (fun L ↦ ?_)⟩
  · have hpos : 0 < listMax (fun a ↦ (encA a).length) L + 1 := by omega
    have hm1 := Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right hpos (le_max_left de do_))
    have hm2 := Nat.mul_le_mul_left (L.length + 1) (Nat.pow_le_pow_right hpos (le_max_right de do_))
    dsimp only [d]; omega
  · have h1 : (listMax (fun a ↦ (encA a).length) L + 1) ^ de ≤
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ d :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have h2 : (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ do_ ≤
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    omega

/-- Single-pass streaming readout of the last list element. -/
theorem computableInO_lastElem {α : Type} (encA : α ↪ List Bool) (dflt : α) :
    ComputableInO (fun L : List α ↦ L.foldl (fun _ a ↦ a) dflt) (encList encA) encA
      (fun L ↦ (encList encA L).length +
        (L.length + 1) * (listMax (fun a ↦ (encA a).length) L + (encA dflt).length + 1))
      (fun L ↦ (encList encA L).length +
        listMax (fun a ↦ (encA a).length) L + (encA dflt).length + 1) := by
  obtain ⟨cnext, hnext⟩ := Internal.NormalForm.linear
    (PairEncoding.snd (enc₁ := encA) (enc₂ := encA) (enc := encPair encA encA))
  obtain ⟨ce, he⟩ := computableInTimeAndSpace_of_const (encIn := encPair encA encA)
    (encOut := encUnit) ()
  have hmem : ∀ (xs : List α) (acc : α),
      xs.foldl (fun _ a ↦ a) acc = acc ∨ xs.foldl (fun _ a ↦ a) acc ∈ xs := by
    intro xs acc
    induction xs generalizing acc with
    | nil => exact Or.inl rfl
    | cons a xs ih =>
      simp only [List.foldl_cons]
      rcases ih a with h | h
      · rw [h]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
  have hstate_le : ∀ (a₀ : α) (L : List α) (j : ℕ),
      (encA (streamState a₀ Prod.snd L j)).length ≤
        listMax (fun a ↦ (encA a).length) L + (encA a₀).length := by
    intro a₀ L j
    rcases hmem (L.take j) a₀ with h | h
    · simp only [streamState, h]; omega
    · have := le_listMax (f := fun a ↦ (encA a).length) (List.take_subset j L h)
      simp only [streamState]; omega
  obtain ⟨c, hc⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun p : α × List α ↦ p.2.foldl (fun _ a ↦ a) p.1)
    (encIn := encPair encA (encList encA)) (encOut := encA)
    (encA := encA) (encS := encA) (encE := encUnit) (encF := encA)
    Internal.NativeCompiler.frameValueReader
    (fun a ↦ frame (encA a)) (fun a ↦ frame_ne_nil (encA a))
    (fun a rest ↦ Internal.NativeCompiler.read_frameValueReader (encA a) rest)
    Prod.fst Prod.snd (fun _ ↦ rfl)
    hnext he.computableTidilyInTimeAndSpace computableTidilyInTimeAndSpace_id
    (fun p ↦ by simp [streamState])
    (roundCost := fun p _ ↦ (3 * cnext + 2 * ce + 6) *
      (listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1))
    (sMax := fun p ↦ (3 * cnext + 2 * ce + 6) *
      (listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1))
    (lMax := fun p ↦ listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length)
    (fun p j hj ↦ by
      have h0 := hstate_le p.1 p.2 j
      have h1 := hstate_le p.1 p.2 (j + 1)
      have ha := le_listMax (f := fun a ↦ (encA a).length) (List.getElem_mem hj)
      have hp : (encPair encA encA (streamState p.1 Prod.snd p.2 j, p.2[j])).length + 1 ≤
          3 * (listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1) := by
        rw [length_encPair]; dsimp only; omega
      nlinarith only [h0, h1, ha, hp])
    (fun p j hj ↦ by
      have h0 := hstate_le p.1 p.2 j
      have ha := le_listMax (f := fun a ↦ (encA a).length) (List.getElem_mem hj)
      have hp : (encPair encA encA (streamState p.1 Prod.snd p.2 j, p.2[j])).length + 1 ≤
          3 * (listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1) := by
        rw [length_encPair]; dsimp only; omega
      nlinarith only [hp])
    (fun p j _ ↦ hstate_le p.1 p.2 j)
    (fun p j hj ↦ (le_listMax (f := fun a ↦ (encA a).length) (List.getElem_mem hj)).trans
      (Nat.le_add_right _ _))
  have hpair : ComputableInO (fun p : α × List α ↦ p.2.foldl (fun _ a ↦ a) p.1)
      (encPair encA (encList encA)) encA
      (fun p ↦ (encList encA p.2).length +
        (p.2.length + 1) * (listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1))
      (fun p ↦ (encList encA p.2).length +
        listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1) := by
    refine computableInO_of_bigO hc.computableInTimeAndSpace
      ⟨c * (3 * cnext + 2 * ce + 16), fun p ↦ ?_⟩
      ⟨c * (3 * cnext + 2 * ce + 16), fun p ↦ ?_⟩
      ⟨1, fun p ↦ ?_⟩
    · dsimp only
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, length_encPair]
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left c ?_
      have hfin := hstate_le p.1 p.2 p.2.length
      set M := listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1 with hM
      have h1 : p.2.length * ((3 * cnext + 2 * ce + 6) * M) ≤
          (3 * cnext + 2 * ce + 6) * ((p.2.length + 1) * M) := by nlinarith
      have h2 : M ≤ (p.2.length + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos _)
      nlinarith [hM, hfin, h1, h2]
    · dsimp only
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left c ?_
      set M := listMax (fun a ↦ (encA a).length) p.2 + (encA p.1).length + 1 with hM
      nlinarith [hM]
    · dsimp only
      rcases hmem p.2 p.1 with h | h
      · rw [h]; omega
      · have := le_listMax (f := fun a ↦ (encA a).length) h; omega
  have hwrap : ComputableInO (fun L : List α ↦ (dflt, L))
      (encList encA) (encPair encA (encList encA))
      (fun L ↦ (encList encA L).length) (fun L ↦ (encList encA L).length) :=
    ((ComputableInO.const (encIn := encList encA) (encMid := encA) dflt).prod
      (ComputableInO.id' (encMid := encList encA))).mono 2 (fun _ ↦ by omega) (fun _ ↦ by omega)
  exact (hpair.comp hwrap).mono 2 (fun _ ↦ by dsimp; omega) (fun _ ↦ by dsimp; omega)

/-- Convert a binary natural `m` to unary in `O((m + 1) ^ 3)` time and `O(m + 1)` space. -/
theorem computableInO_natToUnary_cube :
    ComputableInO (fun m : ℕ ↦ m) encNat encUnary
      (fun m ↦ (m + 1) ^ 3) (fun m ↦ m + 1) := by
  have hsucc : ComputableInO Nat.succ encUnary encUnary
      (fun k ↦ (encUnary k).length + 1) (fun k ↦ (encUnary k).length + 1) :=
    ComputableInDegree.unary_succ.inO_one.mono 2 (fun k ↦ by simp; omega) (fun k ↦ by simp; omega)
  have hit := ComputableInO.iterate (encIn := encNat) (encB := encUnary)
    (n := fun m : ℕ ↦ m) (init := fun _ ↦ 0) (step := Nat.succ)
    (Tn := fun m ↦ (encNat m).length) (Ti := fun m ↦ (encNat m).length)
    (Sn := fun m ↦ (encNat m).length) (Si := fun m ↦ (encNat m).length)
    (R := fun m ↦ m + 1) (Q := fun m ↦ m + 1) (B := fun m ↦ m)
    (ComputableInO.id' (encMid := encNat))
    (ComputableInO.const (encIn := encNat) (encMid := encUnary) 0)
    hsucc
    (fun m k hk ↦ by simp [Nat.succ_iterate, encUnary_apply]; omega)
    (fun m k hk ↦ by simp [Nat.succ_iterate, encUnary_apply]; omega)
    (fun m k hk ↦ by simp [Nat.succ_iterate, encUnary_apply]; omega)
  refine (hit.mono 16 (fun m ↦ ?_) (fun m ↦ ?_)).of_enc_eq fun m ↦ by simp [Nat.succ_iterate]
  · have hsz : (encNat m).length ≤ m := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have h1 : ((encNat m).length + 1) ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  · have hsz : (encNat m).length ≤ m := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    omega

end Papers.arxiv_2208_06847
