module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Instances.ENat
public import TauCeti.Computability.Hierarchy.Basic

import PaperLib.Computability.TuringDegree.DeltaTwo
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Uniform Monotone Stage Approximations Enumerating All $\Pi^0_3$ Sets

This module constructs the uniform monotone stage approximation family `F(i, x, y, s)` enumerating
all $\Pi^0_3$ subsets of `ℕ`, established in Section 3 of Yuke Liao's paper (`arXiv:2206.06859v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `pi03Approx` is a primitive-recursive function `F(i, x, y, s)` that is separately monotone in
  `y` and `s`, induces monotone `ℕ∞`-valued stage limits `pi03Limit`, and enumerates all and only
  the $\Pi^0_3$ sets via `pi03Set i = {x : ℕ | ∀ y : ℕ, pi03Limit i x y ≠ ⊤}` (`lem_list`), with
  base index `0` realizing `{2}` (`pi03Set_zero`).

## Main declarations

- `Papers.arxiv_2206_06859.pi03Approx`,
  `Papers.arxiv_2206_06859.primrec_pi03Approx`,
  `Papers.arxiv_2206_06859.computable_pi03Approx`,
  `Papers.arxiv_2206_06859.pi03Approx_mono_y`,
  `Papers.arxiv_2206_06859.pi03Approx_mono_s`: uniform primitive-recursive separately monotone
  stage approximations for $\Pi^0_3$ sets.
- `Papers.arxiv_2206_06859.pi03Limit`,
  `Papers.arxiv_2206_06859.pi03Set`,
  `Papers.arxiv_2206_06859.pi03Limit_mono_y`,
  `Papers.arxiv_2206_06859.pi03Limit_ne_top_iff`,
  `Papers.arxiv_2206_06859.pi03Limit_ne_top_iff_eventually_const`,
  `Papers.arxiv_2206_06859.pi03Limit_eq_top_iff`,
  `Papers.arxiv_2206_06859.tendsto_pi03Approx`,
  `Papers.arxiv_2206_06859.notMem_pi03Set_iff`,
  `Papers.arxiv_2206_06859.notMem_pi03Set_exists_gt`,
  `Papers.arxiv_2206_06859.pi03Set_zero`: `ℕ∞`-valued stage limits, bounded stabilization and
  divergence characterizations, and the base witness `pi03Set 0 = {2}`.
- `Papers.arxiv_2206_06859.isPi_three_pi03Set`,
  `Papers.arxiv_2206_06859.exists_eq_pi03Set`,
  `Papers.arxiv_2206_06859.lem_list`: exact enumeration of all $\Pi^0_3$ subsets of `ℕ`.

## Source correspondence

- `\label{lem:list}` (`mypaper_test.tex:461–492`, `arXiv:2206.06859v1`): `pi03Approx`, `pi03Limit`,
  `pi03Set`, `isPi_three_pi03Set`, `exists_eq_pi03Set`, `lem_list`, `notMem_pi03Set_iff`,
  `pi03Set_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

open Encodable Filter Topology

/-- Stage-`s` bounded refutation test for code index `i` at `(x, y', u)`: checks whether there
exists `v < s` such that the `i`-th partial recursive program halts within `s` steps on the code of
`(((x, y'), u), v)`. -/
private def hasRefutingWitness (i x y' u s : ℕ) : Bool :=
  (List.range s).any fun v ↦
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i)
      (encode (((x, y'), u), v))).isSome

/-- Largest prefix length `m ≤ s` such that every `u < m` has been refuted by stage `s` for code
index `i` at `(x, y')`. -/
private def refutedPrefix (i x y' s : ℕ) : ℕ :=
  (Finset.range (s + 1)).sup fun m ↦
    if ((List.range m).all fun u ↦ hasRefutingWitness i x y' u s) = true then m else 0

private theorem hasRefutingWitness_eq_true_iff {i x y' u s : ℕ} :
    hasRefutingWitness i x y' u s = true ↔
      ∃ v < s, (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i)
        (encode (((x, y'), u), v))).isSome := by
  simp [hasRefutingWitness]

private theorem hasRefutingWitness_mono {i x y' u s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : hasRefutingWitness i x y' u s₁ = true) :
    hasRefutingWitness i x y' u s₂ = true := by
  obtain ⟨v, hv, hsome⟩ := hasRefutingWitness_eq_true_iff.1 h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
  refine hasRefutingWitness_eq_true_iff.2 ⟨v, lt_of_lt_of_le hv hs, ?_⟩
  exact Option.isSome_iff_exists.2 ⟨w, Nat.Partrec.Code.evaln_mono hs hw⟩

private theorem refutedPrefix_mono_s {i x y' s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    refutedPrefix i x y' s₁ ≤ refutedPrefix i x y' s₂ := by
  unfold refutedPrefix
  refine Finset.sup_le fun m hm ↦ ?_
  have hms₂ : m ∈ Finset.range (s₂ + 1) :=
    Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hm) (Nat.add_le_add_right hs 1))
  split_ifs with hall
  · have hall₂ : ((List.range m).all fun u ↦ hasRefutingWitness i x y' u s₂) = true := by
      rw [List.all_eq_true] at hall ⊢
      exact fun u hu ↦ hasRefutingWitness_mono hs (hall u hu)
    refine le_trans ?_ (Finset.le_sup (f := fun k ↦
      if ((List.range k).all fun u ↦ hasRefutingWitness i x y' u s₂) = true then k else 0) hms₂)
    simp [hall₂]
  · exact Nat.zero_le _

private theorem le_refutedPrefix_iff {i x y' s m : ℕ} (hm : m ≤ s) :
    m ≤ refutedPrefix i x y' s ↔ ∀ u < m, hasRefutingWitness i x y' u s = true := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · intro _ hu
      exact absurd hu (Nat.not_lt_zero _)
    · unfold refutedPrefix at hle
      obtain ⟨k, hk_mem, hk_le⟩ : ∃ k ∈ Finset.range (s + 1),
          m ≤ (if ((List.range k).all fun u ↦ hasRefutingWitness i x y' u s) = true
            then k else 0) := by
        by_contra! hlt
        have hsup : ((Finset.range (s + 1)).sup fun k ↦
            if ((List.range k).all fun u ↦ hasRefutingWitness i x y' u s) = true
              then k else 0) ≤ m - 1 :=
          Finset.sup_le fun k hk ↦ Nat.le_sub_one_of_lt (hlt k hk)
        omega
      split_ifs at hk_le with hall
      · rw [List.all_eq_true] at hall
        exact fun u hu ↦ hall u (List.mem_range.2 (lt_of_lt_of_le hu hk_le))
      · omega
  · intro hall
    unfold refutedPrefix
    have hm_mem : m ∈ Finset.range (s + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hm)
    have hall_true : ((List.range m).all fun u ↦ hasRefutingWitness i x y' u s) = true :=
      List.all_eq_true.2 fun u hu ↦ hall u (List.mem_range.1 hu)
    refine le_trans ?_ (Finset.le_sup (f := fun k ↦
      if ((List.range k).all fun u ↦ hasRefutingWitness i x y' u s) = true then k else 0) hm_mem)
    simp [hall_true]

private theorem refutedPrefix_le_of_forall_false {i x y' s u : ℕ}
    (hu : hasRefutingWitness i x y' u s = false) :
    refutedPrefix i x y' s ≤ u := by
  unfold refutedPrefix
  refine Finset.sup_le fun m _ ↦ ?_
  split_ifs with hall
  · by_contra! hlt
    have hut : hasRefutingWitness i x y' u s = true :=
      (List.all_eq_true.1 hall) u (List.mem_range.2 hlt)
    rw [hu] at hut
    exact Bool.noConfusion hut
  · exact Nat.zero_le u

private theorem foldl_max_eq_finset_sup_range (f : ℕ → ℕ) :
    ∀ n : ℕ, (List.range n).foldl (fun acc k ↦ max acc (f k)) 0 = (Finset.range n).sup f
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_max_eq_finset_sup_range f n, Finset.range_add_one, Finset.sup_insert, max_comm]

private theorem primrec_foldl_or : Primrec fun l : List Bool ↦ l.foldl (· || ·) false :=
  (Primrec.list_foldl Primrec.id (Primrec.const false)
    (h := fun (_ : List Bool) (sb : Bool × Bool) ↦ sb.1 || sb.2)
    ((Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq
    fun _ ↦ rfl

private theorem primrec_foldl_and : Primrec fun l : List Bool ↦ l.foldl (· && ·) true :=
  (Primrec.list_foldl Primrec.id (Primrec.const true)
    (h := fun (_ : List Bool) (sb : Bool × Bool) ↦ sb.1 && sb.2)
    ((Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq
    fun _ ↦ rfl

private theorem primrec_foldl_max : Primrec fun l : List ℕ ↦ l.foldl max 0 :=
  (Primrec.list_foldl Primrec.id (Primrec.const 0)
    (h := fun (_ : List ℕ) (sb : ℕ × ℕ) ↦ max sb.1 sb.2)
    ((Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂)).of_eq fun _ ↦ rfl

private theorem foldl_max_map {α : Type*} (g : α → ℕ) :
    ∀ (l : List α) (acc : ℕ),
      (l.map g).foldl max acc = l.foldl (fun a x ↦ max a (g x)) acc
  | [], _ => rfl
  | a :: t, acc => foldl_max_map g t (max acc (g a))

private theorem foldl_or_true : ∀ l : List Bool, l.foldl (· || ·) true = true
  | [] => rfl
  | _ :: t => foldl_or_true t

private theorem foldl_or_map_eq_any {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.map p).foldl (· || ·) false = l.any p
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, List.foldl_cons, List.any_cons]
    cases p a with
    | false => exact foldl_or_map_eq_any p t
    | true => exact foldl_or_true (t.map p)

private theorem foldl_and_false : ∀ l : List Bool, l.foldl (· && ·) false = false
  | [] => rfl
  | _ :: t => foldl_and_false t

private theorem foldl_and_map_eq_all {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.map p).foldl (· && ·) true = l.all p
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, List.foldl_cons, List.all_cons]
    cases p a with
    | true => exact foldl_and_map_eq_all p t
    | false => exact foldl_and_false (t.map p)

private theorem primrec_hasRefutingWitness :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      hasRefutingWitness p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hi : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hx : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hu : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hs : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ q.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hv : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦ q.2 := Primrec.snd
  have henc : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      encode (((q.1.2.1, q.1.2.2.1), q.1.2.2.2.1), q.2) :=
    Primrec.encode.comp (((hx.pair hy).pair hu).pair hv)
  have hcode : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      Denumerable.ofNat Nat.Partrec.Code q.1.1 :=
    (Primrec.ofNat Nat.Partrec.Code).comp hi
  have heval : Primrec fun q : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      (Nat.Partrec.Code.evaln q.1.2.2.2.2
        (Denumerable.ofNat Nat.Partrec.Code q.1.1)
        (encode (((q.1.2.1, q.1.2.2.1), q.1.2.2.2.1), q.2))).isSome :=
    Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp ((hs.pair hcode).pair henc))
  have hlist : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      (List.range p.2.2.2.2).map fun v ↦
        (Nat.Partrec.Code.evaln p.2.2.2.2
          (Denumerable.ofNat Nat.Partrec.Code p.1)
          (encode (((p.2.1, p.2.2.1), p.2.2.2.1), v))).isSome :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec₂.mk heval)
  refine (primrec_foldl_or.comp hlist).of_eq fun ⟨i, x, y', u, s⟩ ↦ ?_
  exact foldl_or_map_eq_any _ (List.range s)

private theorem primrec_refutedPrefix :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ refutedPrefix p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hall_step : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      ((List.range q.2).all fun u ↦
        hasRefutingWitness q.1.1 q.1.2.1 q.1.2.2.1 u q.1.2.2.2) := by
    have hbase : Primrec fun r : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hmem : Primrec fun r : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ ↦
        hasRefutingWitness r.1.1.1 r.1.1.2.1 r.1.1.2.2.1 r.2 r.1.1.2.2.2 :=
      primrec_hasRefutingWitness.comp <|
        (Primrec.fst.comp hbase).pair <|
        (Primrec.fst.comp (Primrec.snd.comp hbase)).pair <|
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hbase))).pair <|
        Primrec.snd.pair <|
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hbase)))
    have hmap : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
        (List.range q.2).map fun u ↦
          hasRefutingWitness q.1.1 q.1.2.1 q.1.2.2.1 u q.1.2.2.2 :=
      Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec₂.mk hmem)
    refine (primrec_foldl_and.comp hmap).of_eq fun ⟨⟨i, x, y', s⟩, m⟩ ↦ ?_
    exact foldl_and_map_eq_all _ (List.range m)
  have hterm : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
      if ((List.range q.2).all fun u ↦
        hasRefutingWitness q.1.1 q.1.2.1 q.1.2.2.1 u q.1.2.2.2) = true then q.2 else 0 :=
    Primrec.ite (Primrec.eq.comp hall_step (Primrec.const true)) Primrec.snd (Primrec.const 0)
  have hmap_m : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      (List.range (p.2.2.2 + 1)).map fun m ↦
        if ((List.range m).all fun u ↦
          hasRefutingWitness p.1 p.2.1 p.2.2.1 u p.2.2.2) = true then m else 0 :=
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec₂.mk hterm)
  refine (primrec_foldl_max.comp hmap_m).of_eq fun ⟨i, x, y', s⟩ ↦ ?_
  dsimp only [Function.comp_def]
  rw [foldl_max_map, foldl_max_eq_finset_sup_range]
  rfl

/-- Uniform primitive-recursive stage approximation `F(i, x, y, s)` for $\Pi^0_3$ sets: at index
`0`, returns `0` when `x = 2` and `s` otherwise (realizing `{2}`); at index `i + 1`, returns the
maximum over `y' ≤ y` of `refutedPrefix i x y' s`. -/
def pi03Approx : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, x, _, s => if x = 2 then 0 else s
  | i + 1, x, y, s => (Finset.range (y + 1)).sup fun y' ↦ refutedPrefix i x y' s

/-- Unfolding of `pi03Approx` at index `0`. -/
theorem pi03Approx_zero_def (x y s : ℕ) :
    pi03Approx 0 x y s = if x = 2 then 0 else s := by
  rfl

/-- Unfolding of `pi03Approx` at successor index `i + 1` via `Finset.sup`. -/
theorem pi03Approx_succ_def (i x y s : ℕ) :
    pi03Approx (i + 1) x y s =
      (Finset.range (y + 1)).sup fun y' ↦
        (Finset.range (s + 1)).sup fun m ↦
          if ((List.range m).all fun u ↦
            (List.range s).any fun v ↦
              (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i)
                (encode (((x, y'), u), v))).isSome) = true
          then m else 0 := by
  rfl

/-- Combined case-split unfolding formula for `pi03Approx`. -/
theorem pi03Approx_def (i x y s : ℕ) :
    pi03Approx i x y s =
      match i with
      | 0 => if x = 2 then 0 else s
      | i + 1 =>
        (Finset.range (y + 1)).sup fun y' ↦
          (Finset.range (s + 1)).sup fun m ↦
            if ((List.range m).all fun u ↦
              (List.range s).any fun v ↦
                (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i)
                  (encode (((x, y'), u), v))).isSome) = true
            then m else 0 := by
  cases i <;> rfl

/-- The uniform $\Pi^0_3$ stage approximation `pi03Approx` is primitive recursive in
`(i, x, y, s)`. -/
theorem primrec_pi03Approx :
    Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03Approx p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hbase : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ if p.2.1 = 2 then 0 else p.2.2.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
      (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hsucc : Primrec₂ fun (p : ℕ × ℕ × ℕ × ℕ) (i : ℕ) ↦
      ((List.range (p.2.2.1 + 1)).map fun y' ↦ refutedPrefix i p.2.1 y' p.2.2.2).foldl max 0 := by
    have hmap_y : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ ↦
        (List.range (q.1.2.2.1 + 1)).map fun y' ↦
          refutedPrefix q.2 q.1.2.1 y' q.1.2.2.2 :=
      Primrec.list_map
        (Primrec.list_range.comp
          (Primrec.succ.comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
        (Primrec₂.mk <|
          primrec_refutedPrefix.comp <|
            (Primrec.snd.comp Primrec.fst).pair <|
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair <|
            Primrec.snd.pair <|
            (Primrec.snd.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
    exact Primrec₂.mk (primrec_foldl_max.comp hmap_y)
  refine (Primrec.nat_casesOn Primrec.fst hbase hsucc).of_eq fun ⟨i, x, y, s⟩ ↦ ?_
  cases i with
  | zero => rfl
  | succ i =>
    dsimp only
    rw [foldl_max_map, foldl_max_eq_finset_sup_range]
    rfl

/-- The uniform $\Pi^0_3$ stage approximation `pi03Approx` is total computable in `(i, x, y, s)`. -/
theorem computable_pi03Approx :
    Computable fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03Approx p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  primrec_pi03Approx.to_comp

/-- `pi03Approx i x y s` is non-decreasing in `y` for fixed `i`, `x`, and `s`. -/
theorem pi03Approx_mono_y {i x y₁ y₂ s : ℕ} (hy : y₁ ≤ y₂) :
    pi03Approx i x y₁ s ≤ pi03Approx i x y₂ s := by
  cases i with
  | zero => exact le_rfl
  | succ i =>
    exact Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hy 1))

/-- `pi03Approx i x y s` is non-decreasing in the stage `s` for fixed `i`, `x`, and `y`. -/
theorem pi03Approx_mono_s {i x y s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    pi03Approx i x y s₁ ≤ pi03Approx i x y s₂ := by
  cases i with
  | zero =>
    dsimp only [pi03Approx]
    split_ifs
    · exact le_rfl
    · exact hs
  | succ i =>
    dsimp only [pi03Approx]
    refine Finset.sup_le fun y' hy' ↦
      le_trans (refutedPrefix_mono_s hs)
        (Finset.le_sup (f := fun z ↦ refutedPrefix i x z s₂) hy')

/-- Stage limit `lim_{s → ∞} F(i, x, y, s)` in `ℕ∞`, defined as the supremum of the monotone
sequence `s ↦ (pi03Approx i x y s : ℕ∞)`. -/
noncomputable def pi03Limit (i x y : ℕ) : ℕ∞ :=
  ⨆ s : ℕ, (pi03Approx i x y s : ℕ∞)

/-- Unfolding identity for `pi03Limit`. -/
theorem pi03Limit_def (i x y : ℕ) :
    pi03Limit i x y = ⨆ s : ℕ, (pi03Approx i x y s : ℕ∞) := by
  rfl

/-- Since `s ↦ pi03Approx i x y s` is monotone, it converges topologically in `ℕ∞` to
`pi03Limit i x y` as `s → ∞`. -/
theorem tendsto_pi03Approx (i x y : ℕ) :
    Tendsto (fun s : ℕ ↦ (pi03Approx i x y s : ℕ∞)) atTop (𝓝 (pi03Limit i x y)) :=
  tendsto_atTop_iSup fun _ _ hs ↦ Nat.cast_le.2 (pi03Approx_mono_s hs)

/-- The `ℕ∞`-valued stage limit `pi03Limit i x y` is non-decreasing in `y`. -/
theorem pi03Limit_mono_y {i x y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    pi03Limit i x y₁ ≤ pi03Limit i x y₂ :=
  iSup_mono fun _ ↦ Nat.cast_le.2 (pi03Approx_mono_y hy)

/-- `pi03Limit i x y` is finite (`≠ ⊤`) if and only if the stage sequence `s ↦ pi03Approx i x y s`
is uniformly bounded in `ℕ`. -/
theorem pi03Limit_ne_top_iff {i x y : ℕ} :
    pi03Limit i x y ≠ ⊤ ↔ ∃ B : ℕ, ∀ s : ℕ, pi03Approx i x y s ≤ B := by
  rw [pi03Limit_def, ENat.iSup_natCast_ne_top, bddAbove_def]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Because `s ↦ pi03Approx i x y s` is monotone in `ℕ`, `pi03Limit i x y ≠ ⊤` holds if and only if
`pi03Approx i x y s` eventually stabilizes to a finite natural constant `k`. -/
theorem pi03Limit_ne_top_iff_eventually_const {i x y : ℕ} :
    pi03Limit i x y ≠ ⊤ ↔ ∃ k : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, pi03Approx i x y s = k := by
  constructor
  · intro hne
    have hlt : ⨆ s : ℕ, (pi03Approx i x y s : ℕ∞) < ⊤ := lt_top_iff_ne_top.2 hne
    obtain ⟨s₀, hs₀⟩ := ENat.exists_eq_iSup_of_lt_top hlt
    refine ⟨pi03Approx i x y s₀, s₀, fun s hs ↦ le_antisymm ?_ (pi03Approx_mono_s hs)⟩
    have hle : (pi03Approx i x y s : ℕ∞) ≤ (pi03Approx i x y s₀ : ℕ∞) := by
      rw [hs₀]
      exact le_iSup (fun t : ℕ ↦ (pi03Approx i x y t : ℕ∞)) s
    exact Nat.cast_le.1 hle
  · rintro ⟨k, s₀, hs₀⟩
    refine pi03Limit_ne_top_iff.2 ⟨max (pi03Approx i x y s₀) k, fun s ↦ ?_⟩
    by_cases hs : s ≤ s₀
    · exact (pi03Approx_mono_s hs).trans (le_max_left _ _)
    · rw [hs₀ s (Nat.le_of_not_ge hs)]
      exact le_max_right _ _

/-- `pi03Limit i x y = ⊤` holds if and only if `pi03Approx i x y s` diverges to infinity as
`s → ∞`. -/
theorem pi03Limit_eq_top_iff {i x y : ℕ} :
    pi03Limit i x y = ⊤ ↔ ∀ M : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, M ≤ pi03Approx i x y s := by
  constructor
  · intro htop M
    by_contra! hlt
    have hne : pi03Limit i x y ≠ ⊤ :=
      pi03Limit_ne_top_iff.2 ⟨M, fun s ↦ by
        obtain ⟨t, hst, ht⟩ := hlt s
        exact (pi03Approx_mono_s hst).trans (Nat.le_of_lt ht)⟩
    exact hne htop
  · intro h
    by_contra hne
    obtain ⟨B, hB⟩ := pi03Limit_ne_top_iff.1 hne
    obtain ⟨s₀, hs₀⟩ := h (B + 1)
    exact Nat.not_succ_le_self B ((hs₀ s₀ le_rfl).trans (hB s₀))

/-- The `i`-th $\Pi^0_3$ set enumerated by `pi03Approx`, consisting of all `x : ℕ` for which the
stage limit `pi03Limit i x y` is finite at every `y : ℕ`. -/
def pi03Set (i : ℕ) : Set ℕ :=
  {x : ℕ | ∀ y : ℕ, pi03Limit i x y ≠ ⊤}

@[simp, grind =]
theorem mem_pi03Set_iff {i x : ℕ} :
    x ∈ pi03Set i ↔ ∀ y : ℕ, pi03Limit i x y ≠ ⊤ :=
  Iff.rfl

/-- Unfolding identity for `pi03Set`. -/
theorem pi03Set_def (i : ℕ) :
    pi03Set i = {x : ℕ | ∀ y : ℕ, pi03Limit i x y ≠ ⊤} :=
  Set.ext fun _ ↦ mem_pi03Set_iff

/-- An element `x : ℕ` lies outside `pi03Set i` if and only if there exists a threshold `y₀ : ℕ`
from which `pi03Limit i x y = ⊤` holds for all `y ≥ y₀`. -/
theorem notMem_pi03Set_iff {i x : ℕ} :
    x ∉ pi03Set i ↔ ∃ y₀ : ℕ, ∀ y ≥ y₀, pi03Limit i x y = ⊤ := by
  rw [mem_pi03Set_iff]
  push Not
  constructor
  · rintro ⟨y₀, hy₀⟩
    exact ⟨y₀, fun y hy ↦ top_unique (hy₀ ▸ pi03Limit_mono_y hy)⟩
  · rintro ⟨y₀, hy₀⟩
    exact ⟨y₀, hy₀ y₀ le_rfl⟩

/-- Strict-inequality threshold form of `notMem_pi03Set_iff`: if `x ∉ pi03Set i`, then there exists
`y₀ : ℕ` such that `pi03Limit i x y = ⊤` for all `y > y₀`. -/
theorem notMem_pi03Set_exists_gt {i x : ℕ} (hx : x ∉ pi03Set i) :
    ∃ y₀ : ℕ, ∀ y > y₀, pi03Limit i x y = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := notMem_pi03Set_iff.1 hx
  exact ⟨y₀, fun y hy ↦ hy₀ y (Nat.le_of_lt hy)⟩

/-- At index `0`, `pi03Set 0` is the singleton `{2}`. -/
@[simp]
theorem pi03Set_zero : pi03Set 0 = {2} := by
  ext x
  rw [mem_pi03Set_iff, Set.mem_singleton_iff]
  by_cases hx : x = 2
  · subst hx
    refine iff_of_true (fun _ ↦ ?_) rfl
    exact pi03Limit_ne_top_iff.2 ⟨0, fun s ↦ by simp [pi03Approx]⟩
  · refine iff_of_false ?_ hx
    rw [not_forall]
    refine ⟨0, not_not.2 (pi03Limit_eq_top_iff.2 fun M ↦ ⟨M, fun s hs ↦ ?_⟩)⟩
    simpa [pi03Approx, hx] using hs

/-- Every set `pi03Set i` belongs to $\Pi^0_3$. -/
theorem isPi_three_pi03Set (i : ℕ) :
    TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ pi03Set i) := by
  have hcomp : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
      decide (pi03Approx i q.1.1.1 q.1.1.2 q.2 ≤ q.1.2) := by
    have hargs : Primrec fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (i, q.1.1.1, q.1.1.2, q.2) :=
      (Primrec.const i).pair
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
    exact (Primrec.nat_le.comp (primrec_pi03Approx.comp hargs)
      (Primrec.snd.comp Primrec.fst)).decide.to_comp
  have h0 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 0
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ pi03Approx i q.1.1.1 q.1.1.2 q.2 ≤ q.1.2) :=
    TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.2
      ⟨_, hcomp.computableIn, fun _ ↦ decide_eq_true_iff⟩
  have h1 : TauCeti.ArithmeticalHierarchy.IsPi ∅ 1
      (fun r : (ℕ × ℕ) × ℕ ↦ ∀ s : ℕ, pi03Approx i r.1.1 r.1.2 s ≤ r.2) :=
    TauCeti.ArithmeticalHierarchy.isPi_succ_iff.2 ⟨_, h0, fun _ ↦ Iff.rfl⟩
  have h2 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 2
      (fun p : ℕ × ℕ ↦ ∃ B : ℕ, ∀ s : ℕ, pi03Approx i p.1 p.2 s ≤ B) :=
    TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.2 ⟨_, h1, fun _ ↦ Iff.rfl⟩
  refine TauCeti.ArithmeticalHierarchy.isPi_succ_iff.2 ⟨_, h2, fun x ↦ ?_⟩
  simp only [mem_pi03Set_iff, pi03Limit_ne_top_iff]

/-- Every $\Pi^0_3$ subset `A` of `ℕ` appears in the enumeration `pi03Set` at some index `i`. -/
theorem exists_eq_pi03Set {A : Set ℕ}
    (hA : TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A)) :
    ∃ i : ℕ, A = pi03Set i := by
  obtain ⟨q2, hq2, hAq2⟩ := TauCeti.ArithmeticalHierarchy.isPi_succ_iff.1 hA
  obtain ⟨q1, hq1, hq2q1⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.1 hq2
  obtain ⟨q0, hq0, hq1q0⟩ := TauCeti.ArithmeticalHierarchy.isPi_succ_iff.1 hq1
  have hcp : ComputablePred q0 :=
    PaperLib.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred.1 hq0
  obtain ⟨b, hb, rfl⟩ := ComputablePred.computable_iff.1 hcp
  have hpart : Nat.Partrec fun n : ℕ ↦
      match decode (α := ((ℕ × ℕ) × ℕ) × ℕ) n with
      | some w => if b w = false then Part.some 0 else Part.none
      | none => Part.none := by
    have hpred : Computable fun n : ℕ ↦
        match decode (α := ((ℕ × ℕ) × ℕ) × ℕ) n with
        | some w => !b w
        | none => false := by
      have hmap : Computable fun n : ℕ ↦
          ((decode (α := ((ℕ × ℕ) × ℕ) × ℕ) n).map fun w ↦ !b w).getD false :=
        Computable.option_getD
          (Computable.option_map Computable.decode
            ((Primrec.not.to_comp.comp hb).comp Computable.snd).to₂)
          (Computable.const false)
      refine hmap.of_eq fun n ↦ ?_
      cases decode (α := ((ℕ × ℕ) × ℕ) × ℕ) n <;> rfl
    have hpart0 : Partrec fun n : ℕ ↦
        match decode (α := ((ℕ × ℕ) × ℕ) × ℕ) n with
        | some w => if b w = false then Part.some (0 : ℕ) else Part.none
        | none => Part.none :=
      (Partrec.cond hpred (Partrec.const' (Part.some (0 : ℕ)))
        (Partrec.const' Part.none)).of_eq fun n ↦ by
        cases decode (α := ((ℕ × ℕ) × ℕ) × ℕ) n with
        | none => rfl
        | some w =>
          dsimp only
          cases b w <;> rfl
    exact Partrec.nat_iff.1 hpart0
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hpart
  let idx : ℕ := encode c
  have hcd : Denumerable.ofNat Nat.Partrec.Code idx = c := Denumerable.ofNat_encode c
  have hrefute : ∀ x y' u : ℕ,
      (∃ s : ℕ, hasRefutingWitness idx x y' u s = true) ↔ ∃ v : ℕ, b (((x, y'), u), v) = false := by
    intro x y' u
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨v, _, hsome⟩ := hasRefutingWitness_eq_true_iff.1 hs
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
      rw [hcd] at hz
      have hmem : z ∈ c.eval (encode (((x, y'), u), v)) := Nat.Partrec.Code.evaln_sound hz
      rw [hc] at hmem
      dsimp only at hmem
      rw [encodek] at hmem
      refine ⟨v, ?_⟩
      by_cases hbf : b (((x, y'), u), v) = false
      · exact hbf
      · simp [hbf] at hmem
    · rintro ⟨v, hv⟩
      have hmem : 0 ∈ c.eval (encode (((x, y'), u), v)) := by
        rw [hc]
        dsimp only
        rw [encodek]
        dsimp only
        rw [hv]
        exact Part.mem_some 0
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hmem
      refine ⟨max k (v + 1), hasRefutingWitness_eq_true_iff.2 ⟨v, by omega, ?_⟩⟩
      rw [hcd]
      exact Option.isSome_iff_exists.2 ⟨0, Nat.Partrec.Code.evaln_mono (le_max_left _ _) hk⟩
  refine ⟨idx + 1, ?_⟩
  ext x
  have hxA : x ∈ A ↔ ∀ y : ℕ, ∃ u : ℕ, ∀ v : ℕ, b (((x, y), u), v) = true := by
    rw [hAq2 x]
    exact forall_congr' fun y ↦ (hq2q1 (x, y)).trans
      (exists_congr fun u ↦ hq1q0 ((x, y), u))
  rw [hxA, mem_pi03Set_iff]
  constructor
  · intro hx y
    classical
    choose u hu using fun y' : ℕ ↦ hx y'
    refine pi03Limit_ne_top_iff.2 ⟨(Finset.range (y + 1)).sup u, fun s ↦ ?_⟩
    dsimp only [pi03Approx]
    refine Finset.sup_le fun y' hy' ↦ ?_
    have hfalse : hasRefutingWitness idx x y' (u y') s = false := by
      refine Bool.eq_false_iff.2 fun htrue ↦ ?_
      obtain ⟨v, hv⟩ := (hrefute x y' (u y')).1 ⟨s, htrue⟩
      rw [hu y' v] at hv
      exact Bool.noConfusion hv
    exact (refutedPrefix_le_of_forall_false hfalse).trans (Finset.le_sup (f := u) hy')
  · intro hlim y
    by_contra! hnot
    have hex_stage : ∀ u : ℕ, ∃ s : ℕ, hasRefutingWitness idx x y u s = true := by
      intro u
      obtain ⟨v, hv⟩ := hnot u
      exact (hrefute x y u).2 ⟨v, Bool.eq_false_iff.2 hv⟩
    choose stage hstage using hex_stage
    obtain ⟨B, hB⟩ := pi03Limit_ne_top_iff.1 (hlim y)
    let S : ℕ := max (B + 1) ((Finset.range (B + 1)).sup stage)
    have hpref : B + 1 ≤ refutedPrefix idx x y S := by
      refine (le_refutedPrefix_iff (le_max_left _ _)).2 fun u hu ↦ ?_
      have hu_le : stage u ≤ S :=
        (Finset.le_sup (f := stage) (Finset.mem_range.2 hu)).trans (le_max_right _ _)
      exact hasRefutingWitness_mono hu_le (hstage u)
    have hy_mem : y ∈ Finset.range (y + 1) := Finset.mem_range.2 (Nat.lt_succ_self y)
    have hle_approx : B + 1 ≤ pi03Approx (idx + 1) x y S :=
      hpref.trans (Finset.le_sup (f := fun y' ↦ refutedPrefix idx x y' S) hy_mem)
    exact Nat.not_succ_le_self B (hle_approx.trans (hB S))

/-- **Monotone stage-approximation enumeration of $\Pi^0_3$ sets**: `pi03Approx` is a total
computable function `F(i, x, y, s)` that is separately monotone in `y` and `s`, has monotone
`ℕ∞`-valued stage limits `pi03Limit`, defines a $\Pi^0_3$ set `pi03Set i` at every index `i`, and
realizes every $\Pi^0_3$ subset `A` of `ℕ`. -/
theorem lem_list :
    Computable (fun p : ℕ × ℕ × ℕ × ℕ ↦ pi03Approx p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (∀ i x y₁ y₂ s : ℕ, y₁ ≤ y₂ → pi03Approx i x y₁ s ≤ pi03Approx i x y₂ s) ∧
      (∀ i x y s₁ s₂ : ℕ, s₁ ≤ s₂ → pi03Approx i x y s₁ ≤ pi03Approx i x y s₂) ∧
      (∀ i x y₁ y₂ : ℕ, y₁ ≤ y₂ → pi03Limit i x y₁ ≤ pi03Limit i x y₂) ∧
      (∀ i : ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ pi03Set i)) ∧
      (∀ A : Set ℕ, TauCeti.ArithmeticalHierarchy.IsPi ∅ 3 (· ∈ A) → ∃ i : ℕ, A = pi03Set i) :=
  ⟨computable_pi03Approx,
    fun _ _ _ _ _ hy ↦ pi03Approx_mono_y hy,
    fun _ _ _ _ _ hs ↦ pi03Approx_mono_s hs,
    fun _ _ _ _ hy ↦ pi03Limit_mono_y hy,
    isPi_three_pi03Set,
    fun _ hA ↦ exists_eq_pi03Set hA⟩

end Papers.arxiv_2206_06859
