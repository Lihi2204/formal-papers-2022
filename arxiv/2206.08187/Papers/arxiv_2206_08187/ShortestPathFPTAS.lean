module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2206_08187.ShortestPathTwoApprox

import Mathlib.Data.Fintype.BigOperators

/-!
# FPTAS for Robust Metric Shortest Path (Section 3.2)

This module completes Section 3.2 (`main.tex:1049-1096`) of
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- **Good-profile integer DP (`goodDpSolveM`, `A_g`, `main.tex:1076-1096`)**: restricts profiles to
  integer coordinates `≤ B = n + ⌊1 / ε'⌋₊`, guaranteeing `≤ (B + 1) ^ σ` distinct good profiles
  and optimality on the rounded instance `I'`.
- **Main results**:
  - `theorem_fptas` and `theorem_fptas_finset` (Theorem 6 `thm:fptas`, `main.tex:1053-1096`):
    returns a `(1 + ε)`-approximate simple `s-t` path in time `O(n ^ 3 * σ ^ 2 * (n ^ 2 / ε) ^ σ)`
    (explicitly `≤ 12 * n ^ 3 * σ ^ 2 * (4 * n ^ 2 / ε) ^ σ` for `0 < ε ≤ 1`,
    `≤ 12 * n ^ 3 * σ ^ 2 * (n ^ 2 / ε) ^ σ` whenever `4 ≤ n` and `0 < ε ≤ 1`, and
    `≤ 4 * n ^ 3 * σ ^ 2` for `1 ≤ ε`).
  - `witness_fptas_triangle_graph`: unconditional non-degenerate joint-hypothesis witness on a
    concrete 3-vertex instance.
-/

public section

namespace Papers.arxiv_2206_08187

open Cslib.Algorithms.Lean

/-- Universe-polymorphic sequential composition for `TimeM ℕ`. -/
private def fBind {α β : Type*} (m : TimeM ℕ α) (f : α → TimeM ℕ β) : TimeM ℕ β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

/-- Universe-polymorphic tick prefix for `TimeM ℕ`. -/
private def fTick {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

private theorem natFloor_natCast_add (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Nat.floor ((n : ℝ) + x) = n + Nat.floor x := by
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith [Nat.lt_floor_add_one x]
  · rw [Nat.le_floor_iff (by positivity)]
    push_cast
    linarith [Nat.floor_le hx]

/-! ### 1. Good-Profile Integer DP (`A_g`, `main.tex:1076-1096`) -/

section GoodProfileDP

variable {V M : Type*}

/-- Maximum coordinate of a `ℕ`-valued profile vector `p : Fin σ → ℕ`. -/
def natProfileMax {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℕ) : ℕ :=
  Finset.univ.sup' (finUnivNonempty hσ) p

/-- Every coordinate is at most `natProfileMax`. -/
theorem le_natProfileMax {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℕ) (ℓ : Fin σ) :
    p ℓ ≤ natProfileMax hσ p :=
  Finset.le_sup' p (Finset.mem_univ ℓ)

/-- `natProfileMax hσ p ≤ B` iff every coordinate is at most `B`. -/
theorem natProfileMax_le_iff {σ : ℕ} (hσ : 0 < σ) {p : Fin σ → ℕ} {B : ℕ} :
    natProfileMax hσ p ≤ B ↔ ∀ ℓ : Fin σ, p ℓ ≤ B := by
  unfold natProfileMax
  rw [Finset.sup'_le_iff]
  simp

/-- `ℕ`-valued profile extension operator. -/
def natProfileExtend {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℕ) : Fin σ → ℕ :=
  fun ℓ ↦ Finset.univ.sup' (finUnivNonempty hσ) fun ℓ' ↦ w (loc i ℓ) (loc j ℓ') + p' ℓ'

/-- Characterization of `natProfileExtend` in terms of `natProfileMax`. -/
theorem natProfileExtend_eq_natProfileMax {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (i j : V) (p' : Fin σ → ℕ) (ℓ : Fin σ) :
    natProfileExtend hσ w loc i j p' ℓ =
      natProfileMax hσ (fun ℓ' ↦ w (loc i ℓ) (loc j ℓ') + p' ℓ') := by
  rfl

/-- `ℕ`-valued walk profile under integer weights `w : M → M → ℕ`. -/
def natWalkProfile {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) (loc : V → Fin σ → M)
    {G : SimpleGraph V} : ∀ {i t : V}, G.Walk i t → Fin σ → ℕ
  | _, _, .nil => fun _ ↦ 0
  | i, _, .cons (v := j) _ rest => natProfileExtend hσ w loc i j (natWalkProfile hσ w loc rest)

/-- Scaling lemma linking `walkProfile` under `fun x y ↦ (w x y : ℝ) * δ` to `natWalkProfile`. -/
theorem walkProfile_natScaled_eq {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (loc : V → Fin σ → M) {G : SimpleGraph V} {i t : V} (W : G.Walk i t) (ℓ : Fin σ) :
    walkProfile hσ (fun x y ↦ (w x y : ℝ) * δ) loc W ℓ =
      (natWalkProfile hσ w loc W ℓ : ℝ) * δ := by
  induction W generalizing ℓ with
  | nil => simp [walkProfile_nil, natWalkProfile]
  | cons hadj W' ih =>
    rename_i a b c
    rw [walkProfile_cons, profileExtend_apply, natWalkProfile, natProfileExtend]
    have hfun : (fun ℓ' : Fin σ ↦
        (w (loc a ℓ) (loc b ℓ') : ℝ) * δ + walkProfile hσ (fun x y ↦ (w x y : ℝ) * δ) loc W' ℓ') =
        fun ℓ' ↦ ((w (loc a ℓ) (loc b ℓ') + natWalkProfile hσ w loc W' ℓ' : ℕ) : ℝ) * δ := by
      funext ℓ'
      rw [ih ℓ']
      push_cast
      ring
    rw [hfun]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro ℓ' _
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.le_sup' (f := fun k ↦ w (loc a ℓ) (loc b k) +
          natWalkProfile hσ w loc W' k) (Finset.mem_univ ℓ'))) hδ
    · obtain ⟨ℓ', _, hℓ'⟩ := Finset.exists_mem_eq_sup' (finUnivNonempty hσ)
        (fun k : Fin σ ↦ w (loc a ℓ) (loc b k) + natWalkProfile hσ w loc W' k)
      rw [hℓ']
      exact Finset.le_sup' (f := fun k ↦ ((w (loc a ℓ) (loc b k) +
        natWalkProfile hσ w loc W' k : ℕ) : ℝ) * δ) (Finset.mem_univ ℓ')

/-- Scaling lemma for `profileMax` under `fun x y ↦ (w x y : ℝ) * δ`. -/
theorem profileMax_natScaled_eq {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (loc : V → Fin σ → M) {G : SimpleGraph V} {i t : V} (W : G.Walk i t) :
    profileMax hσ (walkProfile hσ (fun x y ↦ (w x y : ℝ) * δ) loc W) =
      (natProfileMax hσ (natWalkProfile hσ w loc W) : ℝ) * δ := by
  apply le_antisymm
  · rw [profileMax_le_iff]
    intro ℓ
    rw [walkProfile_natScaled_eq hσ w hδ loc W ℓ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_natProfileMax hσ _ ℓ)) hδ
  · obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_sup' (finUnivNonempty hσ) (natWalkProfile hσ w loc W)
    change ((Finset.univ.sup' (finUnivNonempty hσ) (natWalkProfile hσ w loc W) : ℕ) : ℝ) * δ ≤ _
    rw [hℓ, ← walkProfile_natScaled_eq hσ w hδ loc W ℓ]
    exact le_profileMax hσ _ ℓ

/-- Good-profile DP table `P_{\mathrm{good}}^{(i, κ)}` (`main.tex:1081`) with coordinate cap `B`. -/
noncomputable def goodDpTable [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B : ℕ) :
    ℕ → V → Finset (Fin σ → ℕ)
  | 0, i => by
      classical
      exact if i = t then {fun _ ↦ 0} else ∅
  | κ + 1, i => by
      classical
      exact goodDpTable hσ w loc G t B κ i ∪
        ((Finset.univ.filter (G.Adj i)).biUnion fun j ↦
          (goodDpTable hσ w loc G t B κ j).image (natProfileExtend hσ w loc i j)).filter
          (fun p ↦ ∀ ℓ, p ℓ ≤ B)

/-- Exact characterization of `goodDpTable`: `p ∈ goodDpTable ... B κ i` iff `p` is the integer
walk profile of a good `i → t` walk of length `≤ κ` (every coordinate `≤ B`). -/
theorem mem_goodDpTable_iff [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ) (i : V) (p : Fin σ → ℕ) :
    p ∈ goodDpTable hσ w loc G t B κ i ↔
      ∃ W : G.Walk i t, W.length ≤ κ ∧ natWalkProfile hσ w loc W = p ∧ ∀ ℓ, p ℓ ≤ B := by
  classical
  induction κ generalizing i p with
  | zero =>
    simp only [goodDpTable]
    constructor
    · intro hp
      split_ifs at hp with hit
      · subst hit
        rw [Finset.mem_singleton] at hp
        exact ⟨.nil, le_rfl, hp.symm, fun _ ↦ by rw [hp]; exact Nat.zero_le B⟩
      · simp at hp
    · rintro ⟨W, hlen, rfl, _⟩
      cases W with
      | nil => simp [natWalkProfile]
      | cons _ _ => simp at hlen
  | succ κ ih =>
    simp only [goodDpTable, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (hp | ⟨⟨j, hadj, p', hp', rfl⟩, hgood⟩)
      · obtain ⟨W, hlen, rfl, hgood⟩ := (ih i p).mp hp
        exact ⟨W, Nat.le_succ_of_le hlen, rfl, hgood⟩
      · obtain ⟨W', hlen, rfl, _⟩ := (ih j p').mp hp'
        exact ⟨.cons hadj W', Nat.succ_le_succ hlen, rfl, hgood⟩
    · rintro ⟨W, hlen, rfl, hgood⟩
      by_cases hle : W.length ≤ κ
      · exact Or.inl ((ih i _).mpr ⟨W, hle, rfl, hgood⟩)
      · cases W with
        | nil => simp at hle
        | cons hadj W' =>
          rename_i j
          refine Or.inr ⟨⟨j, hadj, natWalkProfile hσ w loc W', ?_, rfl⟩, hgood⟩
          refine (ih j _).mpr ⟨W', by simp at hlen; omega, rfl, fun ℓ' ↦ ?_⟩
          have h1 : natWalkProfile hσ w loc W' ℓ' ≤
              w (loc i ⟨0, hσ⟩) (loc j ℓ') + natWalkProfile hσ w loc W' ℓ' :=
            Nat.le_add_left _ _
          have h2 : w (loc i ⟨0, hσ⟩) (loc j ℓ') + natWalkProfile hσ w loc W' ℓ' ≤
              natWalkProfile hσ w loc (SimpleGraph.Walk.cons hadj W') ⟨0, hσ⟩ :=
            Finset.le_sup' (f := fun k ↦ w (loc i ⟨0, hσ⟩) (loc j k) +
              natWalkProfile hσ w loc W' k) (Finset.mem_univ ℓ')
          exact (h1.trans h2).trans (hgood ⟨0, hσ⟩)

/-- Every good-profile table has cardinality at most `(B + 1) ^ σ` (`main.tex:1092-1093`). -/
theorem card_goodDpTable_le [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ) (i : V) :
    (goodDpTable hσ w loc G t B κ i).card ≤ (B + 1) ^ σ := by
  classical
  have hsub : goodDpTable hσ w loc G t B κ i ⊆
      (Finset.univ : Finset (Fin σ → Fin (B + 1))).image (fun f ℓ ↦ (f ℓ).1) := by
    intro p hp
    obtain ⟨_, _, _, hgood⟩ := (mem_goodDpTable_iff hσ w loc G t B κ i p).mp hp
    refine Finset.mem_image.mpr
      ⟨fun ℓ ↦ ⟨p ℓ, Nat.lt_succ_of_le (hgood ℓ)⟩, Finset.mem_univ _, rfl⟩
  calc (goodDpTable hσ w loc G t B κ i).card
      ≤ ((Finset.univ : Finset (Fin σ → Fin (B + 1))).image (fun f ℓ ↦ (f ℓ).1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin σ → Fin (B + 1))).card := Finset.card_image_le
    _ = (B + 1) ^ σ := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Single entry of a good-profile integer DP table. -/
private structure GoodEntry {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t i : V) (B κ : ℕ) where
  profile : Fin σ → ℕ
  walk : G.Walk i t
  walk_length_le : walk.length ≤ κ
  walk_profile_eq : natWalkProfile hσ w loc walk = profile
  is_good : ∀ ℓ, profile ℓ ≤ B

private def IsValidGoodTable [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ) (i : V)
    (entries : List (GoodEntry hσ w loc G t i B κ)) : Prop :=
  (entries.map GoodEntry.profile).Nodup ∧
    ∀ p, p ∈ entries.map GoodEntry.profile ↔ p ∈ goodDpTable hσ w loc G t B κ i

private theorem IsValidGoodTable.length_le [Fintype V] {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {B κ : ℕ}
    {entries : List (GoodEntry hσ w loc G t i B κ)}
    (hv : IsValidGoodTable hσ w loc G t B κ i entries) :
    entries.length ≤ (B + 1) ^ σ := by
  classical
  have hfin : (entries.map GoodEntry.profile).toFinset = goodDpTable hσ w loc G t B κ i := by
    ext p; rw [List.mem_toFinset, hv.2]
  have hlen : entries.length = (goodDpTable hσ w loc G t B κ i).card := by
    rw [← hfin, List.toFinset_card_of_nodup hv.1, List.length_map]
  rw [hlen]
  exact card_goodDpTable_le hσ w loc G t B κ i

/-- Compute `natProfileMax hσ p` in `σ` ticks. -/
private def natProfileMaxM {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℕ) : TimeM ℕ ℕ :=
  let rec go : List (Fin σ) → ℕ → TimeM ℕ ℕ
    | [], acc => ⟨acc, 0⟩
    | ℓ :: rest, acc => fTick 1 (go rest (max acc (p ℓ)))
  go (List.finRange σ) (p ⟨0, hσ⟩)

private theorem natProfileMaxM_spec {σ : ℕ} (hσ : 0 < σ) (p : Fin σ → ℕ) :
    (natProfileMaxM hσ p).ret = natProfileMax hσ p ∧ (natProfileMaxM hσ p).time = σ := by
  have hgo : ∀ (l : List (Fin σ)) (acc : ℕ),
      (natProfileMaxM.go p l acc).time = l.length ∧
      (∀ ℓ ∈ l, p ℓ ≤ (natProfileMaxM.go p l acc).ret) ∧
      acc ≤ (natProfileMaxM.go p l acc).ret ∧
      ((natProfileMaxM.go p l acc).ret = acc ∨
        ∃ ℓ ∈ l, (natProfileMaxM.go p l acc).ret = p ℓ) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, le_rfl, Or.inl rfl⟩
    | cons ℓ rest ih =>
      intro acc
      obtain ⟨ht, hmem, hacc, heq⟩ := ih (max acc (p ℓ))
      refine ⟨by simp [natProfileMaxM.go, fTick, ht]; omega, ?_, (le_max_left _ _).trans hacc, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact (le_max_right _ _).trans hacc
        · exact hmem k hk'
      · rcases heq with hm | ⟨k, hk, hkeq⟩
        · rcases max_choice acc (p ℓ) with h | h
          · exact Or.inl (hm.trans h)
          · exact Or.inr ⟨ℓ, List.mem_cons_self, hm.trans h⟩
        · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkeq⟩
  obtain ⟨ht, hmem, _, heq⟩ := hgo (List.finRange σ) (p ⟨0, hσ⟩)
  refine ⟨le_antisymm ?_ ?_, by simpa [natProfileMaxM] using ht⟩
  · rcases heq with h0 | ⟨ℓ, _, hℓ⟩
    · rw [natProfileMaxM, h0]; exact le_natProfileMax hσ p ⟨0, hσ⟩
    · rw [natProfileMaxM, hℓ]; exact le_natProfileMax hσ p ℓ
  · rw [natProfileMax_le_iff]; intro ℓ; exact hmem ℓ (List.mem_finRange ℓ)

/-- Compute `natProfileExtend hσ w loc i j p'` in `σ ^ 2` ticks. -/
private def natProfileExtendM {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℕ) : TimeM ℕ (Fin σ → ℕ) :=
  let rec go : List (Fin σ) → (Fin σ → ℕ) → TimeM ℕ (Fin σ → ℕ)
    | [], acc => ⟨acc, 0⟩
    | ℓ :: rest, acc =>
        fBind (natProfileMaxM hσ fun ℓ' ↦ w (loc i ℓ) (loc j ℓ') + p' ℓ') fun val ↦
          go rest (Function.update acc ℓ val)
  go (List.finRange σ) (fun _ ↦ 0)

private theorem natProfileExtendM_spec {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) (loc : V → Fin σ → M)
    (i j : V) (p' : Fin σ → ℕ) :
    (natProfileExtendM hσ w loc i j p').ret = natProfileExtend hσ w loc i j p' ∧
      (natProfileExtendM hσ w loc i j p').time = σ ^ 2 := by
  have hgo : ∀ (l : List (Fin σ)) (acc : Fin σ → ℕ),
      (natProfileExtendM.go hσ w loc i j p' l acc).time = l.length * σ ∧
      (∀ ℓ ∈ l, (natProfileExtendM.go hσ w loc i j p' l acc).ret ℓ =
        natProfileExtend hσ w loc i j p' ℓ) ∧
      (∀ ℓ ∉ l, (natProfileExtendM.go hσ w loc i j p' l acc).ret ℓ = acc ℓ) := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨by simp [natProfileExtendM.go], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
    | cons ℓ rest ih =>
      intro acc
      have hcoord := natProfileMaxM_spec hσ (fun ℓ' ↦ w (loc i ℓ) (loc j ℓ') + p' ℓ')
      obtain ⟨ht, hmem, hnot⟩ := ih (Function.update acc ℓ
        (natProfileMaxM hσ (fun ℓ' ↦ w (loc i ℓ) (loc j ℓ') + p' ℓ')).ret)
      refine ⟨by simp only [natProfileExtendM.go, fBind, hcoord.2, ht, List.length_cons]; ring,
        ?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · by_cases hkr : k ∈ rest
          · exact hmem k hkr
          · rw [natProfileExtendM.go, fBind, hnot k hkr, Function.update_self,
              natProfileExtend_eq_natProfileMax]
            exact hcoord.1
        · exact hmem k hk'
      · intro k hk
        have hkne : k ≠ ℓ := fun h ↦ hk (h ▸ List.mem_cons_self)
        have hkr : k ∉ rest := fun h ↦ hk (List.mem_cons_of_mem _ h)
        rw [natProfileExtendM.go, fBind, hnot k hkr, Function.update_of_ne hkne]
  obtain ⟨ht, hmem, _⟩ := hgo (List.finRange σ) (fun _ ↦ 0)
  exact ⟨funext fun ℓ ↦ hmem ℓ (List.mem_finRange ℓ), by simp [natProfileExtendM, ht, sq]⟩

/-- Lift good entries from layer `κ` to `κ + 1`, charging `1` tick per entry. -/
private def liftGoodM {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {B κ : ℕ} :
    List (GoodEntry hσ w loc G t i B κ) →
    TimeM ℕ (List (GoodEntry hσ w loc G t i B (κ + 1)))
  | [] => ⟨[], 0⟩
  | e :: rest =>
      fTick 1 (fBind (liftGoodM rest) fun rest' ↦ ⟨{
        profile := e.profile
        walk := e.walk
        walk_length_le := Nat.le_succ_of_le e.walk_length_le
        walk_profile_eq := e.walk_profile_eq
        is_good := e.is_good
      } :: rest', 0⟩)

private theorem liftGoodM_spec {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i : V} {B κ : ℕ} (l : List (GoodEntry hσ w loc G t i B κ)) :
    (liftGoodM l).time = l.length ∧
      (liftGoodM l).ret.map GoodEntry.profile = l.map GoodEntry.profile := by
  induction l with
  | nil => simp [liftGoodM]
  | cons e rest ih =>
    refine ⟨?_, ?_⟩
    · simp only [liftGoodM, fTick, fBind, ih.1, List.length_cons]; omega
    · simp only [liftGoodM, fTick, fBind, List.map_cons, ih.2]

/-- Deduplicated RAM insertion of a good entry into `acc`. -/
private noncomputable def insertGoodEntry {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {B κ : ℕ}
    (acc : List (GoodEntry hσ w loc G t i B κ))
    (cand : GoodEntry hσ w loc G t i B κ) :
    List (GoodEntry hσ w loc G t i B κ) := by
  classical
  exact if cand.profile ∈ acc.map GoodEntry.profile then acc else cand :: acc

private theorem insertGoodEntry_spec {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i : V} {B κ : ℕ}
    (acc : List (GoodEntry hσ w loc G t i B κ)) (cand : GoodEntry hσ w loc G t i B κ)
    (hnd : (acc.map GoodEntry.profile).Nodup) :
    ((insertGoodEntry acc cand).map GoodEntry.profile).Nodup ∧
      ∀ p, p ∈ (insertGoodEntry acc cand).map GoodEntry.profile ↔
        p = cand.profile ∨ p ∈ acc.map GoodEntry.profile := by
  classical
  unfold insertGoodEntry
  split_ifs with hmem
  · exact ⟨hnd, fun p ↦ ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ heq ▸ hmem) id⟩⟩
  · refine ⟨?_, fun p ↦ by simp⟩
    rw [List.map_cons, List.nodup_cons]
    exact ⟨hmem, hnd⟩

/-- Process all good entries from neighbor `j` (`hadj : G.Adj i j`) into accumulator `acc`. -/
private noncomputable def goodStepNbrM {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t i j : V} {B κ : ℕ}
    (hadj : G.Adj i j) :
    List (GoodEntry hσ w loc G t j B κ) →
    List (GoodEntry hσ w loc G t i B (κ + 1)) →
    TimeM ℕ (List (GoodEntry hσ w loc G t i B (κ + 1)))
  | [], acc => ⟨acc, 0⟩
  | e :: rest, acc =>
      let m := natProfileExtendM hσ w loc i j e.profile
      let mMax := natProfileMaxM hσ m.ret
      fTick (m.time + mMax.time + σ) <|
        if hgood : mMax.ret ≤ B then
          let cand : GoodEntry hσ w loc G t i B (κ + 1) := {
            profile := m.ret
            walk := SimpleGraph.Walk.cons hadj e.walk
            walk_length_le := Nat.succ_le_succ e.walk_length_le
            walk_profile_eq := by
              rw [natWalkProfile, e.walk_profile_eq]
              exact (natProfileExtendM_spec hσ w loc i j e.profile).1.symm
            is_good := (natProfileMax_le_iff hσ).mp
              ((natProfileMaxM_spec hσ m.ret).1 ▸ hgood)
          }
          goodStepNbrM hadj rest (insertGoodEntry acc cand)
        else
          goodStepNbrM hadj rest acc

private theorem goodStepNbrM_spec {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ} {loc : V → Fin σ → M}
    {G : SimpleGraph V} {t i j : V} {B κ : ℕ} (hadj : G.Adj i j)
    (l : List (GoodEntry hσ w loc G t j B κ))
    (acc : List (GoodEntry hσ w loc G t i B (κ + 1)))
    (hnd : (acc.map GoodEntry.profile).Nodup) :
    (goodStepNbrM hadj l acc).time = l.length * (σ ^ 2 + 2 * σ) ∧
      ((goodStepNbrM hadj l acc).ret.map GoodEntry.profile).Nodup ∧
      ∀ p, p ∈ (goodStepNbrM hadj l acc).ret.map GoodEntry.profile ↔
        p ∈ acc.map GoodEntry.profile ∨
          (∃ p' ∈ l.map GoodEntry.profile, natProfileExtend hσ w loc i j p' = p) ∧
            ∀ ℓ, p ℓ ≤ B := by
  induction l generalizing acc with
  | nil => exact ⟨by simp [goodStepNbrM], hnd, fun p ↦ by simp [goodStepNbrM]⟩
  | cons e rest ih =>
    have hext := natProfileExtendM_spec hσ w loc i j e.profile
    set m := natProfileExtendM hσ w loc i j e.profile
    have hpm := natProfileMaxM_spec hσ m.ret
    simp only [goodStepNbrM, fTick]
    split_ifs with hgood
    · let cand : GoodEntry hσ w loc G t i B (κ + 1) := {
        profile := m.ret
        walk := SimpleGraph.Walk.cons hadj e.walk
        walk_length_le := Nat.succ_le_succ e.walk_length_le
        walk_profile_eq := by rw [natWalkProfile, e.walk_profile_eq]; exact hext.1.symm
        is_good := (natProfileMax_le_iff hσ).mp (hpm.1 ▸ hgood)
      }
      obtain ⟨hnd', hmem'⟩ := insertGoodEntry_spec acc cand hnd
      obtain ⟨htr, hndr, hmemr⟩ := ih (insertGoodEntry acc cand) hnd'
      have hgood_m : ∀ ℓ, m.ret ℓ ≤ B := (natProfileMax_le_iff hσ).mp (hpm.1 ▸ hgood)
      refine ⟨by rw [hext.2, hpm.2, htr, List.length_cons]; ring, hndr, fun p ↦ ?_⟩
      rw [hmemr, hmem']
      simp only [cand, List.map_cons, List.mem_cons, exists_eq_or_imp, m, hext.1]
      constructor
      · rintro ((rfl | hacc) | ⟨⟨p', hp', rfl⟩, hpg⟩)
        · exact Or.inr ⟨Or.inl rfl, by simpa [m, hext.1] using hgood_m⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨Or.inr ⟨p', hp', rfl⟩, hpg⟩
      · rintro (hacc | ⟨rfl | ⟨p', hp', rfl⟩, hpg⟩)
        · exact Or.inl (Or.inr hacc)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨⟨p', hp', rfl⟩, hpg⟩
    · obtain ⟨htr, hndr, hmemr⟩ := ih acc hnd
      have hnot_good : ¬ ∀ ℓ, m.ret ℓ ≤ B := fun hall ↦
        hgood (hpm.1.symm ▸ (natProfileMax_le_iff hσ).mpr hall)
      refine ⟨by rw [hext.2, hpm.2, htr, List.length_cons]; ring, hndr, fun p ↦ ?_⟩
      rw [hmemr]
      simp only [List.map_cons, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (hacc | ⟨⟨p', hp', rfl⟩, hpg⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨Or.inr ⟨p', hp', rfl⟩, hpg⟩
      · rintro (hacc | ⟨rfl | ⟨p', hp', rfl⟩, hpg⟩)
        · exact Or.inl hacc
        · exact absurd hpg (by simpa [m, hext.1] using hnot_good)
        · exact Or.inr ⟨⟨p', hp', rfl⟩, hpg⟩

/-- Scan all vertices `j ∈ l` to compute good extensions for vertex `i` at layer `κ + 1`. -/
private noncomputable def goodStepVertsM {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ)
    (prev : ∀ j : V, List (GoodEntry hσ w loc G t j B κ)) (i : V) :
    List V → List (GoodEntry hσ w loc G t i B (κ + 1)) →
    TimeM ℕ (List (GoodEntry hσ w loc G t i B (κ + 1)))
  | [], acc => ⟨acc, 0⟩
  | j :: rest, acc => by
      classical
      exact fTick 1 <|
        if hadj : G.Adj i j then
          fBind (goodStepNbrM hadj (prev j) acc) fun acc' ↦
            goodStepVertsM hσ w loc G t B κ prev i rest acc'
        else
          goodStepVertsM hσ w loc G t B κ prev i rest acc

private theorem goodStepVertsM_spec {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ) (loc : V → Fin σ → M)
    (G : SimpleGraph V) (t : V) (B κ : ℕ)
    (prev : ∀ j : V, List (GoodEntry hσ w loc G t j B κ))
    (hprev_len : ∀ j, (prev j).length ≤ (B + 1) ^ σ) (i : V) (l : List V)
    (acc : List (GoodEntry hσ w loc G t i B (κ + 1)))
    (hnd : (acc.map GoodEntry.profile).Nodup) :
    (goodStepVertsM hσ w loc G t B κ prev i l acc).time ≤
        l.length * (1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ)) ∧
      ((goodStepVertsM hσ w loc G t B κ prev i l acc).ret.map GoodEntry.profile).Nodup ∧
      ∀ p, p ∈ (goodStepVertsM hσ w loc G t B κ prev i l acc).ret.map GoodEntry.profile ↔
        p ∈ acc.map GoodEntry.profile ∨
          (∃ j ∈ l, G.Adj i j ∧
            ∃ p' ∈ (prev j).map GoodEntry.profile, natProfileExtend hσ w loc i j p' = p) ∧
            ∀ ℓ, p ℓ ≤ B := by
  classical
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [goodStepVertsM], hnd, fun p ↦ by simp [goodStepVertsM]⟩
  | cons j rest ih =>
    simp only [goodStepVertsM, fTick]
    split_ifs with hadj
    · obtain ⟨htn, hndn, hmemn⟩ := goodStepNbrM_spec hadj (prev j) acc hnd
      obtain ⟨htr, hndr, hmemr⟩ := ih (goodStepNbrM hadj (prev j) acc).ret hndn
      refine ⟨?_, hndr, fun p ↦ ?_⟩
      · simp only [fBind, htn, List.length_cons]
        have h1 : (prev j).length * (σ ^ 2 + 2 * σ) ≤ (B + 1) ^ σ * (σ ^ 2 + 2 * σ) :=
          Nat.mul_le_mul_right _ (hprev_len j)
        have hexp : (rest.length + 1) * (1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ)) =
            1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ) +
              rest.length * (1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ)) := by ring
        omega
      · simp only [fBind]
        rw [hmemr, hmemn]
        simp only [List.mem_cons]
        constructor
        · rintro ((hacc | ⟨⟨p', hp', rfl⟩, hpg⟩) | ⟨⟨j', hj', hadj', p', hp', rfl⟩, hpg⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨⟨j, Or.inl rfl, hadj, p', hp', rfl⟩, hpg⟩
          · exact Or.inr ⟨⟨j', Or.inr hj', hadj', p', hp', rfl⟩, hpg⟩
        · rintro (hacc | ⟨⟨j', rfl | hj', hadj', p', hp', rfl⟩, hpg⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr ⟨⟨p', hp', rfl⟩, hpg⟩)
          · exact Or.inr ⟨⟨j', hj', hadj', p', hp', rfl⟩, hpg⟩
    · obtain ⟨htr, hndr, hmemr⟩ := ih acc hnd
      refine ⟨?_, hndr, fun p ↦ ?_⟩
      · simp only [List.length_cons]
        have hexp : (rest.length + 1) * (1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ)) =
            1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ) +
              rest.length * (1 + (B + 1) ^ σ * (σ ^ 2 + 2 * σ)) := by ring
        omega
      · rw [hmemr]
        simp only [List.mem_cons]
        constructor
        · rintro (hacc | ⟨⟨j', hj', hadj', p', hp', rfl⟩, hpg⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨⟨j', Or.inr hj', hadj', p', hp', rfl⟩, hpg⟩
        · rintro (hacc | ⟨⟨j', rfl | hj', hadj', p', hp', rfl⟩, hpg⟩)
          · exact Or.inl hacc
          · exact absurd hadj' hadj
          · exact Or.inr ⟨⟨j', hj', hadj', p', hp', rfl⟩, hpg⟩

/-- Compute all vertices `i ∈ l` for layer `κ + 1` of the good-profile DP. -/
private noncomputable def goodLayerM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ)
    (prev : ∀ j : V, List (GoodEntry hσ w loc G t j B κ)) :
    List V → (∀ i : V, List (GoodEntry hσ w loc G t i B (κ + 1))) →
    TimeM ℕ (∀ i : V, List (GoodEntry hσ w loc G t i B (κ + 1)))
  | [], acc => ⟨acc, 0⟩
  | i :: rest, acc => by
      classical
      exact fBind (liftGoodM (prev i)) fun init ↦
        fBind (goodStepVertsM hσ w loc G t B κ prev i (Finset.univ : Finset V).toList init)
          fun tbl ↦ goodLayerM hσ w loc G t B κ prev rest (Function.update acc i tbl)

private theorem goodLayerM_spec [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ)
    (prev : ∀ j : V, List (GoodEntry hσ w loc G t j B κ))
    (hprev : ∀ j, IsValidGoodTable hσ w loc G t B κ j (prev j))
    (l : List V) (acc : ∀ i : V, List (GoodEntry hσ w loc G t i B (κ + 1))) :
    (goodLayerM hσ w loc G t B κ prev l acc).time ≤
        l.length * (5 * Fintype.card V * σ ^ 2 * (B + 1) ^ σ) ∧
      (∀ i ∈ l, IsValidGoodTable hσ w loc G t B (κ + 1) i
        ((goodLayerM hσ w loc G t B κ prev l acc).ret i)) ∧
      (∀ i ∉ l, (goodLayerM hσ w loc G t B κ prev l acc).ret i = acc i) := by
  classical
  have hprev_len : ∀ j, (prev j).length ≤ (B + 1) ^ σ := fun j ↦ (hprev j).length_le
  have hstep_bound : ∀ i : V,
      (liftGoodM (prev i)).time +
        (goodStepVertsM hσ w loc G t B κ prev i (Finset.univ : Finset V).toList
          (liftGoodM (prev i)).ret).time ≤
        5 * Fintype.card V * σ ^ 2 * (B + 1) ^ σ := by
    intro i
    have hli := liftGoodM_spec (prev i)
    have hnd_i : ((liftGoodM (prev i)).ret.map GoodEntry.profile).Nodup := by
      rw [hli.2]; exact (hprev i).1
    have hv := (goodStepVertsM_spec hσ w loc G t B κ prev hprev_len i
      (Finset.univ : Finset V).toList _ hnd_i).1
    have hlen_u : (Finset.univ : Finset V).toList.length = Fintype.card V := by
      rw [Finset.length_toList, Finset.card_univ]
    rw [hlen_u] at hv
    set n := Fintype.card V
    set C := (B + 1) ^ σ
    have hn_ge : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨t⟩
    have hσ_ge : 1 ≤ σ := hσ
    have hσsq_ge : 1 ≤ σ ^ 2 := Nat.one_le_pow 2 σ hσ_ge
    have hC_ge : 1 ≤ C := Nat.one_le_pow σ (B + 1) (Nat.succ_pos B)
    have h1 : C ≤ n * σ ^ 2 * C := by
      have : 1 ≤ n * σ ^ 2 := by nlinarith
      simpa using Nat.mul_le_mul_right C this
    have h2 : n ≤ n * σ ^ 2 * C := by
      have : 1 ≤ σ ^ 2 * C := by nlinarith
      calc n = n * 1 := (Nat.mul_one _).symm
        _ ≤ n * (σ ^ 2 * C) := Nat.mul_le_mul_left n this
        _ = n * σ ^ 2 * C := by ring
    have h3 : n * (C * (σ ^ 2 + 2 * σ)) ≤ 3 * (n * σ ^ 2 * C) := by
      have hσ2 : σ ^ 2 + 2 * σ ≤ 3 * σ ^ 2 := by nlinarith
      calc n * (C * (σ ^ 2 + 2 * σ))
          ≤ n * (C * (3 * σ ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hσ2)
        _ = 3 * (n * σ ^ 2 * C) := by ring
    calc (liftGoodM (prev i)).time +
          (goodStepVertsM hσ w loc G t B κ prev i (Finset.univ : Finset V).toList
            (liftGoodM (prev i)).ret).time
        ≤ C + n * (1 + C * (σ ^ 2 + 2 * σ)) := by
          rw [hli.1]; exact Nat.add_le_add (hprev_len i) hv
      _ = C + n + n * (C * (σ ^ 2 + 2 * σ)) := by ring
      _ ≤ n * σ ^ 2 * C + n * σ ^ 2 * C + 3 * (n * σ ^ 2 * C) :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = 5 * n * σ ^ 2 * C := by ring
  induction l generalizing acc with
  | nil =>
    exact ⟨by simp [goodLayerM], fun _ h ↦ absurd h List.not_mem_nil, fun _ _ ↦ rfl⟩
  | cons i rest ih =>
    have hli := liftGoodM_spec (prev i)
    have hnd_i : ((liftGoodM (prev i)).ret.map GoodEntry.profile).Nodup := by
      rw [hli.2]; exact (hprev i).1
    obtain ⟨_, hnd_v, hmem_v⟩ := goodStepVertsM_spec hσ w loc G t B κ prev hprev_len i
      (Finset.univ : Finset V).toList _ hnd_i
    have hval_i : IsValidGoodTable hσ w loc G t B (κ + 1) i
        (goodStepVertsM hσ w loc G t B κ prev i (Finset.univ : Finset V).toList
          (liftGoodM (prev i)).ret).ret := by
      refine ⟨hnd_v, fun p ↦ ?_⟩
      rw [hmem_v, hli.2, (hprev i).2]
      simp only [goodDpTable, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, Finset.mem_toList, true_and, Finset.mem_image]
      constructor
      · rintro (hp | ⟨⟨j, hadj, p', hp', rfl⟩, hpg⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨⟨j, hadj, p', (hprev j).2 p' |>.mp hp', rfl⟩, hpg⟩
      · rintro (hp | ⟨⟨j, hadj, p', hp', rfl⟩, hpg⟩)
        · exact Or.inl hp
        · exact Or.inr ⟨⟨j, hadj, p', (hprev j).2 p' |>.mpr hp', rfl⟩, hpg⟩
    obtain ⟨htr, hvalr, hnotr⟩ := ih (Function.update acc i
      (goodStepVertsM hσ w loc G t B κ prev i (Finset.univ : Finset V).toList
        (liftGoodM (prev i)).ret).ret)
    refine ⟨?_, ?_, ?_⟩
    · simp only [goodLayerM, fBind, List.length_cons]
      have hsb := hstep_bound i
      have hexp : (rest.length + 1) * (5 * Fintype.card V * σ ^ 2 * (B + 1) ^ σ) =
          5 * Fintype.card V * σ ^ 2 * (B + 1) ^ σ +
            rest.length * (5 * Fintype.card V * σ ^ 2 * (B + 1) ^ σ) := by ring
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · by_cases hvr : v ∈ rest
        · exact hvalr v hvr
        · simp only [goodLayerM, fBind]
          rw [hnotr v hvr, Function.update_self]
          exact hval_i
      · exact hvalr v hv'
    · intro v hv
      have hvne : v ≠ i := fun h ↦ hv (h ▸ List.mem_cons_self)
      have hvr : v ∉ rest := fun h ↦ hv (List.mem_cons_of_mem _ h)
      simp only [goodLayerM, fBind]
      rw [hnotr v hvr, Function.update_of_ne hvne]

/-- Good-profile integer DP (`A_g`, `main.tex:1084`) up to layer `κ`, retaining only profiles with
all coordinates `≤ B`. -/
private noncomputable def goodDpLayersM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B : ℕ) :
    ∀ κ : ℕ, TimeM ℕ (∀ i : V, List (GoodEntry hσ w loc G t i B κ))
  | 0 => by
      classical
      exact fTick (Fintype.card V) ⟨fun i ↦
        if hit : i = t then
          [{
            profile := fun _ ↦ 0
            walk := hit ▸ SimpleGraph.Walk.nil
            walk_length_le := by subst hit; exact le_rfl
            walk_profile_eq := by subst hit; rfl
            is_good := fun _ ↦ Nat.zero_le B
          }]
        else [], 0⟩
  | κ + 1 => by
      classical
      exact fBind (goodDpLayersM hσ w loc G t B κ) fun prev ↦
        goodLayerM hσ w loc G t B κ prev (Finset.univ : Finset V).toList (fun _ ↦ [])

private theorem goodDpLayersM_spec [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (t : V) (B κ : ℕ) :
    (∀ i, IsValidGoodTable hσ w loc G t B κ i ((goodDpLayersM hσ w loc G t B κ).ret i)) ∧
      (goodDpLayersM hσ w loc G t B κ).time ≤
        Fintype.card V + κ * (5 * Fintype.card V ^ 2 * σ ^ 2 * (B + 1) ^ σ) := by
  classical
  induction κ with
  | zero =>
    refine ⟨fun i ↦ ?_, by simp [goodDpLayersM, fTick]⟩
    simp only [goodDpLayersM, fTick]
    split_ifs with hit
    · subst hit
      refine ⟨by simp, fun p ↦ ?_⟩
      simp [goodDpTable]
    · refine ⟨by simp, fun p ↦ ?_⟩
      simp [goodDpTable, hit]
  | succ κ ih =>
    obtain ⟨hprev_val, hprev_time⟩ := ih
    obtain ⟨htl, hvall, _⟩ := goodLayerM_spec hσ w loc G t B κ
      (goodDpLayersM hσ w loc G t B κ).ret hprev_val
      (Finset.univ : Finset V).toList (fun _ ↦ [])
    have hlen_u : (Finset.univ : Finset V).toList.length = Fintype.card V := by
      rw [Finset.length_toList, Finset.card_univ]
    rw [hlen_u] at htl
    refine ⟨fun i ↦ hvall i (Finset.mem_toList.mpr (Finset.mem_univ i)), ?_⟩
    simp only [goodDpLayersM, fBind]
    have hmul : Fintype.card V * (5 * Fintype.card V * σ ^ 2 * (B + 1) ^ σ) =
        5 * Fintype.card V ^ 2 * σ ^ 2 * (B + 1) ^ σ := by ring
    have hexp : (κ + 1) * (5 * Fintype.card V ^ 2 * σ ^ 2 * (B + 1) ^ σ) =
        κ * (5 * Fintype.card V ^ 2 * σ ^ 2 * (B + 1) ^ σ) +
          5 * Fintype.card V ^ 2 * σ ^ 2 * (B + 1) ^ σ := by ring
    omega

/-- Select an optimal good walk from the final good-profile table at `(s, n - 1)` and bypass its
cycles to obtain a simple `s-t` path. -/
private noncomputable def goodSelectOptimalM {σ : ℕ} {hσ : 0 < σ} {w : M → M → ℕ}
    {loc : V → Fin σ → M} {G : SimpleGraph V} {t s : V} {B κ : ℕ}
    (entries : List (GoodEntry hσ w loc G t s B κ)) :
    TimeM ℕ (Option { P : G.Walk s t // P.IsPath }) := by
  classical
  let rec go : List (GoodEntry hσ w loc G t s B κ) → GoodEntry hσ w loc G t s B κ → ℕ →
      TimeM ℕ (GoodEntry hσ w loc G t s B κ × ℕ)
    | [], best, bestVal => ⟨(best, bestVal), 0⟩
    | e :: rest, best, bestVal =>
        fBind (natProfileMaxM hσ e.profile) fun v ↦
          if v < bestVal then go rest e v else go rest best bestVal
  exact match entries with
  | [] => fTick 1 ⟨none, 0⟩
  | e₀ :: rest =>
      fBind (natProfileMaxM hσ e₀.profile) fun v₀ ↦
        fBind (go rest e₀ v₀) fun res ↦
          fTick ((res.1.walk.length + 1) ^ 2)
            ⟨some ⟨res.1.walk.bypass, res.1.walk.bypass_isPath⟩, 0⟩

/-- Full good-profile DP solver (`A_g`, `main.tex:1084-1085`) returning an optimal good simple
`s-t` path in time `≤ 8 * n ^ 3 * σ ^ 2 * (B + 1) ^ σ`. -/
noncomputable def goodDpSolveM [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) (B : ℕ) :
    TimeM ℕ (Option { P : G.Walk s t // P.IsPath }) :=
  fBind (goodDpLayersM hσ w loc G t B (Fintype.card V - 1)) fun layer ↦
    goodSelectOptimalM (layer s)

private theorem goodDpSolveM_spec [Fintype V] {σ : ℕ} (hσ : 0 < σ) (w : M → M → ℕ)
    (hwsym : ∀ x y, w x y = w y x) {δ : ℝ} (hδ : 0 < δ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) (B : ℕ) :
    (goodDpSolveM hσ w loc G s t B).time ≤ 8 * Fintype.card V ^ 3 * σ ^ 2 * (B + 1) ^ σ ∧
      ∀ (P₀ : G.Walk s t), P₀.IsPath → (∀ ℓ, natWalkProfile hσ w loc P₀ ℓ ≤ B) →
        ∃ Phat : { P : G.Walk s t // P.IsPath },
          (goodDpSolveM hσ w loc G s t B).ret = some Phat ∧
          ∀ P : G.Walk s t, P.IsPath → (∀ ℓ, natWalkProfile hσ w loc P ℓ ≤ B) →
            weightRobustCost (fun x y ↦ (w x y : ℝ) * δ)
              (fun x y ↦ by rw [hwsym]) (locFinset loc) Phat.1.toSubgraph.spanningCoe ≤
            weightRobustCost (fun x y ↦ (w x y : ℝ) * δ)
              (fun x y ↦ by rw [hwsym]) (locFinset loc) P.toSubgraph.spanningCoe := by
  classical
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  obtain ⟨hval, hlayer_time⟩ := goodDpLayersM_spec hσ w loc G t B (Fintype.card V - 1)
  have hvs := hval s
  have hlen_le : ((goodDpLayersM hσ w loc G t B (Fintype.card V - 1)).ret s).length ≤
      (B + 1) ^ σ := hvs.length_le
  have hgo_spec : ∀ (l : List (GoodEntry hσ w loc G t s B (Fintype.card V - 1)))
      (best : GoodEntry hσ w loc G t s B (Fintype.card V - 1)) (bestVal : ℕ),
      bestVal = natProfileMax hσ best.profile →
      (goodSelectOptimalM.go l best bestVal).time = l.length * σ ∧
      (goodSelectOptimalM.go l best bestVal).ret.2 =
        natProfileMax hσ (goodSelectOptimalM.go l best bestVal).ret.1.profile ∧
      (goodSelectOptimalM.go l best bestVal).ret.2 ≤ bestVal ∧
      ∀ e ∈ l, (goodSelectOptimalM.go l best bestVal).ret.2 ≤ natProfileMax hσ e.profile := by
    intro l
    induction l with
    | nil =>
      intro best bestVal hbv
      exact ⟨by simp [goodSelectOptimalM.go], hbv, le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
    | cons e rest ih =>
      intro best bestVal hbv
      have hv := natProfileMaxM_spec hσ e.profile
      simp only [goodSelectOptimalM.go, fBind]
      split_ifs with hlt
      · obtain ⟨ht, heq, hle, hall⟩ := ih e (natProfileMaxM hσ e.profile).ret hv.1
        refine ⟨by rw [hv.2, ht, List.length_cons]; ring, heq, hle.trans hlt.le, ?_⟩
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he''
        · rw [← hv.1]; exact hle
        · exact hall e' he''
      · obtain ⟨ht, heq, hle, hall⟩ := ih best bestVal hbv
        refine ⟨by rw [hv.2, ht, List.length_cons]; ring, heq, hle, ?_⟩
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he''
        · rw [← hv.1]; exact hle.trans (not_lt.mp hlt)
        · exact hall e' he''
  have hsel_time : (goodSelectOptimalM
      ((goodDpLayersM hσ w loc G t B (Fintype.card V - 1)).ret s)).time ≤
      (B + 1) ^ σ * σ + Fintype.card V ^ 2 + 1 := by
    cases hlist : (goodDpLayersM hσ w loc G t B (Fintype.card V - 1)).ret s with
    | nil => simp [goodSelectOptimalM, fTick]
    | cons e₀ rest =>
      have hv₀ := natProfileMaxM_spec hσ e₀.profile
      obtain ⟨ht, _, _, _⟩ := hgo_spec rest e₀ (natProfileMaxM hσ e₀.profile).ret hv₀.1
      simp only [goodSelectOptimalM, fBind, fTick, hv₀.2, ht]
      set res := (goodSelectOptimalM.go rest e₀ (natProfileMaxM hσ e₀.profile).ret).ret
      have hwalk_le : res.1.walk.length + 1 ≤ Fintype.card V := by
        have := res.1.walk_length_le; omega
      have hsq : (res.1.walk.length + 1) ^ 2 ≤ Fintype.card V ^ 2 :=
        Nat.pow_le_pow_left hwalk_le 2
      have hlen1 : σ + rest.length * σ = (rest.length + 1) * σ := by ring
      have hmul : (rest.length + 1) * σ ≤ (B + 1) ^ σ * σ :=
        Nat.mul_le_mul_right σ (by rw [hlist] at hlen_le; simpa using hlen_le)
      omega
  have htime : (goodDpSolveM hσ w loc G s t B).time ≤
      8 * Fintype.card V ^ 3 * σ ^ 2 * (B + 1) ^ σ := by
    simp only [goodDpSolveM, fBind]
    set n := Fintype.card V
    set C := (B + 1) ^ σ
    have hσ_ge : 1 ≤ σ := hσ
    have hσsq_ge : 1 ≤ σ ^ 2 := Nat.one_le_pow 2 σ hσ_ge
    have hn3_ge : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn_pos
    have hC_ge : 1 ≤ C := Nat.one_le_pow σ (B + 1) (Nat.succ_pos B)
    have h1 : (n - 1) * (5 * n ^ 2 * σ ^ 2 * C) ≤ 5 * (n ^ 3 * σ ^ 2 * C) := by
      calc (n - 1) * (5 * n ^ 2 * σ ^ 2 * C)
          ≤ n * (5 * n ^ 2 * σ ^ 2 * C) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
        _ = 5 * (n ^ 3 * σ ^ 2 * C) := by ring
    have h3 : C * σ ≤ n ^ 3 * σ ^ 2 * C := by
      have : 1 ≤ n ^ 3 * σ := by nlinarith
      calc C * σ = 1 * (C * σ) := (Nat.one_mul _).symm
        _ ≤ (n ^ 3 * σ) * (C * σ) := Nat.mul_le_mul_right _ this
        _ = n ^ 3 * σ ^ 2 * C := by ring
    have hsum : n + (n - 1) * (5 * n ^ 2 * σ ^ 2 * C) + (C * σ + n ^ 2 + 1) ≤
        8 * n ^ 3 * σ ^ 2 * C := by
      by_cases hn1 : n = 1
      · rw [hn1]
        have hσC : 1 ≤ σ ^ 2 * C := by nlinarith
        have hmul_σ : C * σ ≤ σ ^ 2 * C := by
          calc C * σ = σ * C := by ring
            _ ≤ σ * σ * C := Nat.mul_le_mul_right C (Nat.le_mul_of_pos_right σ hσ)
            _ = σ ^ 2 * C := by ring
        simp only [Nat.sub_self, zero_mul, one_pow, mul_one]
        calc 1 + 0 + (C * σ + 1 + 1) = C * σ + 3 := by ring
          _ ≤ σ ^ 2 * C + 3 * (σ ^ 2 * C) := by omega
          _ ≤ 8 * (σ ^ 2 * C) := by omega
          _ = 8 * σ ^ 2 * C := by ring
      · have hn2 : 2 ≤ n := by omega
        have hn_cube : n + n ^ 2 + 1 ≤ 2 * n ^ 3 := by nlinarith
        have hcomb : n + n ^ 2 + 1 ≤ 2 * (n ^ 3 * σ ^ 2 * C) := by
          have hσC : 1 ≤ σ ^ 2 * C := by nlinarith
          calc n + n ^ 2 + 1 ≤ 2 * n ^ 3 := hn_cube
            _ = 2 * n ^ 3 * 1 := (Nat.mul_one _).symm
            _ ≤ 2 * n ^ 3 * (σ ^ 2 * C) := Nat.mul_le_mul_left _ hσC
            _ = 2 * (n ^ 3 * σ ^ 2 * C) := by ring
        calc n + (n - 1) * (5 * n ^ 2 * σ ^ 2 * C) + (C * σ + n ^ 2 + 1)
            = (n + n ^ 2 + 1) + (n - 1) * (5 * n ^ 2 * σ ^ 2 * C) + C * σ := by ring
          _ ≤ 2 * (n ^ 3 * σ ^ 2 * C) + 5 * (n ^ 3 * σ ^ 2 * C) + n ^ 3 * σ ^ 2 * C :=
              Nat.add_le_add (Nat.add_le_add hcomb h1) h3
          _ = 8 * n ^ 3 * σ ^ 2 * C := by ring
    exact (Nat.add_le_add hlayer_time hsel_time).trans hsum
  refine ⟨htime, fun P₀ hP₀ hP₀_good ↦ ?_⟩
  cases hlist : (goodDpLayersM hσ w loc G t B (Fintype.card V - 1)).ret s with
  | nil =>
    have hP₀len : P₀.length ≤ Fintype.card V - 1 := by have := hP₀.length_lt; omega
    have hmem : natWalkProfile hσ w loc P₀ ∈
        goodDpTable hσ w loc G t B (Fintype.card V - 1) s :=
      (mem_goodDpTable_iff hσ w loc G t B (Fintype.card V - 1) s _).mpr
        ⟨P₀, hP₀len, rfl, hP₀_good⟩
    have hnil := (hvs.2 _).mpr hmem
    rw [hlist] at hnil
    simp at hnil
  | cons e₀ rest =>
    have hv₀ := natProfileMaxM_spec hσ e₀.profile
    obtain ⟨_, heq, hle₀, hall⟩ := hgo_spec rest e₀ (natProfileMaxM hσ e₀.profile).ret hv₀.1
    set res := (goodSelectOptimalM.go rest e₀ (natProfileMaxM hσ e₀.profile).ret).ret
    refine ⟨⟨res.1.walk.bypass, res.1.walk.bypass_isPath⟩,
      by simp [goodDpSolveM, fBind, hlist, goodSelectOptimalM, fTick, res], ?_⟩
    intro P hP hP_good
    have hPlen : P.length ≤ Fintype.card V - 1 := by have := hP.length_lt; omega
    have hPmem : natWalkProfile hσ w loc P ∈
        goodDpTable hσ w loc G t B (Fintype.card V - 1) s :=
      (mem_goodDpTable_iff hσ w loc G t B (Fintype.card V - 1) s _).mpr ⟨P, hPlen, rfl, hP_good⟩
    have hmap := (hvs.2 _).mpr hPmem
    rw [hlist] at hmap
    obtain ⟨eP, heP_mem, heP_eq⟩ := List.mem_map.mp hmap
    have hnat_le :
        natProfileMax hσ res.1.profile ≤ natProfileMax hσ (natWalkProfile hσ w loc P) := by
      rw [← heq, ← heP_eq]
      rcases List.mem_cons.mp heP_mem with rfl | heP_rest
      · rw [← hv₀.1]; exact hle₀
      · exact hall eP heP_rest
    have hd_nonneg : ∀ x y : M, 0 ≤ (w x y : ℝ) * δ := fun x y ↦
      mul_nonneg (Nat.cast_nonneg _) hδ.le
    calc weightRobustCost (fun x y ↦ (w x y : ℝ) * δ) (fun x y ↦ by rw [hwsym]) (locFinset loc)
            res.1.walk.bypass.toSubgraph.spanningCoe
        ≤ profileMax hσ (walkProfile hσ (fun x y ↦ (w x y : ℝ) * δ) loc res.1.walk) :=
          weightRobustCost_bypass_le hσ (fun x y ↦ by rw [hwsym]) hd_nonneg loc res.1.walk
      _ = (natProfileMax hσ (natWalkProfile hσ w loc res.1.walk) : ℝ) * δ :=
          profileMax_natScaled_eq hσ w hδ.le loc res.1.walk
      _ = (natProfileMax hσ res.1.profile : ℝ) * δ := by rw [res.1.walk_profile_eq]
      _ ≤ (natProfileMax hσ (natWalkProfile hσ w loc P) : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat_le) hδ.le
      _ = profileMax hσ (walkProfile hσ (fun x y ↦ (w x y : ℝ) * δ) loc P) :=
          (profileMax_natScaled_eq hσ w hδ.le loc P).symm
      _ = weightRobustCost (fun x y ↦ (w x y : ℝ) * δ) (fun x y ↦ by rw [hwsym]) (locFinset loc)
            P.toSubgraph.spanningCoe :=
          profileMax_walkProfile_eq_weightRobustCost_of_isPath hσ _ (fun x y ↦ by rw [hwsym]) loc hP

end GoodProfileDP

/-! ### 2. FPTAS Algorithm and Theorem 6 (`thm:fptas`, `main.tex:1053-1096`) -/

section FPTAS

variable {V M : Type*}

/-- **FPTAS algorithm (`thm:fptas`, `main.tex:1053-1096`)**: computes a `2`-approximation
`(P_A, A)` via `twoApproxPathM`; if `A ≤ 0` or `1 ≤ ε`, returns `P_A` directly; otherwise sets
`ε' = ε / (2 n)`, `δ = ε' A`, `B = n + ⌊1 / ε'⌋₊`, and runs the good-profile integer DP
`goodDpSolveM` on the rounded instance `I'`. -/
noncomputable def fptasSolveM [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) (ε : ℝ) :
    TimeM ℕ (Option { P : G.Walk s t // P.IsPath }) := by
  classical
  exact fBind (twoApproxPathM hσ loc G s t) fun res ↦
    match res with
    | none => ⟨none, 0⟩
    | some (P_A, A) =>
        if A ≤ 0 ∨ 1 ≤ ε then
          ⟨some P_A, 0⟩
        else
          let n := Fintype.card V
          let ε' := ε / (2 * (n : ℝ))
          let δ := ε' * A
          let B := n + Nat.floor (1 / ε')
          goodDpSolveM hσ (roundNatWeight δ) loc G s t B

/-- **Theorem 6 (`thm:fptas`, `main.tex:1053-1096`)**: `ROBUST-Δ-SP` admits an FPTAS for fixed
`σ`: for every `ε > 0`, `fptasSolveM` computes a `(1 + ε)`-approximate simple `s-t` path whenever
`G.Reachable s t` (and `none` otherwise), in time:
- `≤ 12 * n ^ 3 * σ ^ 2 * (4 * n ^ 2 / ε) ^ σ` for all `0 < ε ≤ 1` (and
  `≤ 12 * n ^ 3 * σ ^ 2 * (n ^ 2 / ε) ^ σ` whenever `4 ≤ n` and `0 < ε ≤ 1`),
- `≤ 4 * n ^ 3 * σ ^ 2` for `1 ≤ ε`. -/
theorem theorem_fptas [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (loc : V → Fin σ → M) (G : SimpleGraph V) (s t : V) {ε : ℝ} (hε : 0 < ε) :
    ((G.Reachable s t →
        ∃ Phat : { P : G.Walk s t // P.IsPath },
          (fptasSolveM hσ loc G s t ε).ret = some Phat ∧
          ∀ P : G.Walk s t, P.IsPath →
            robustCost (locFinset loc) Phat.1.toSubgraph.spanningCoe ≤
              (1 + ε) * robustCost (locFinset loc) P.toSubgraph.spanningCoe) ∧
      (¬ G.Reachable s t → (fptasSolveM hσ loc G s t ε).ret = none)) ∧
    (ε ≤ 1 →
      ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
        12 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 *
          (4 * (Fintype.card V : ℝ) ^ 2 / ε) ^ σ) ∧
    (ε ≤ 1 → 4 ≤ Fintype.card V →
      ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
        12 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 *
          ((Fintype.card V : ℝ) ^ 2 / ε) ^ σ) ∧
    (1 ≤ ε → (fptasSolveM hσ loc G s t ε).time ≤ 4 * Fintype.card V ^ 3 * σ ^ 2) := by
  classical
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnR_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
  obtain ⟨ht2, hreach2, hnotreach2⟩ := twoApproxPathM_spec hσ loc G s t
  let ε' : ℝ := ε / (2 * (Fintype.card V : ℝ))
  have hε'_pos : 0 < ε' := div_pos hε (by positivity)
  have hinv_eq : 1 / ε' = 2 * (Fintype.card V : ℝ) / ε := by
    dsimp only [ε']; field_simp
  let B : ℕ := Fintype.card V + Nat.floor (1 / ε')
  have hB1_le_4 : ε ≤ 1 → ((B + 1 : ℕ) : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 2 / ε := by
    intro hε1
    have hfl : (Nat.floor (1 / ε') : ℝ) ≤ 1 / ε' :=
      Nat.floor_le (div_nonneg zero_le_one hε'_pos.le)
    have h1 : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have h2 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    have h3 : 2 * (Fintype.card V : ℝ) / ε ≤ 2 * ((Fintype.card V : ℝ) ^ 2 / ε) := by
      have : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
      have hdiv : 2 * (Fintype.card V : ℝ) / ε ≤ 2 * (Fintype.card V : ℝ) ^ 2 / ε :=
        div_le_div_of_nonneg_right (by linarith) hε.le
      linarith [mul_div_assoc (2 : ℝ) ((Fintype.card V : ℝ) ^ 2) ε]
    have hcast : ((B + 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) + (Nat.floor (1 / ε') : ℝ) + 1 := by
      dsimp only [B]; push_cast; ring
    have h4 : 4 * (Fintype.card V : ℝ) ^ 2 / ε = 4 * ((Fintype.card V : ℝ) ^ 2 / ε) := by ring
    rw [hcast]
    linarith
  have hB1_le_1 : ε ≤ 1 → 4 ≤ Fintype.card V →
      ((B + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / ε := by
    intro hε1 hn4
    have hn4R : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn4
    have hfl : (Nat.floor (1 / ε') : ℝ) ≤ 1 / ε' :=
      Nat.floor_le (div_nonneg zero_le_one hε'_pos.le)
    have hcast : ((B + 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) + (Nat.floor (1 / ε') : ℝ) + 1 := by
      dsimp only [B]; push_cast; ring
    have hle : (Fintype.card V : ℝ) + 2 * (Fintype.card V : ℝ) / ε + 1 ≤
        (Fintype.card V : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε]
      have hmul : ((Fintype.card V : ℝ) + 2 * (Fintype.card V : ℝ) / ε + 1) * ε =
          (Fintype.card V : ℝ) * ε + 2 * (Fintype.card V : ℝ) + ε := by
        field_simp
      rw [hmul]
      nlinarith
    rw [hcast]
    linarith
  have hpow_ge1_4 : ε ≤ 1 → (1 : ℝ) ≤ (4 * (Fintype.card V : ℝ) ^ 2 / ε) ^ σ := by
    intro hε1
    have hbase : (1 : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    exact one_le_pow₀ hbase
  have hpow_ge1_1 : ε ≤ 1 → (1 : ℝ) ≤ ((Fintype.card V : ℝ) ^ 2 / ε) ^ σ := by
    intro hε1
    have hbase : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    exact one_le_pow₀ hbase
  cases hres : (twoApproxPathM hσ loc G s t).ret with
  | none =>
    have hnot : ¬ G.Reachable s t := by
      intro hr
      obtain ⟨_, _, heq, _, _⟩ := hreach2 hr
      rw [hres] at heq; cases heq
    have htime0 : (fptasSolveM hσ loc G s t ε).time ≤ 4 * Fintype.card V ^ 3 * σ ^ 2 := by
      simpa [fptasSolveM, fBind, hres] using ht2
    refine ⟨⟨fun hr ↦ absurd hr hnot, fun _ ↦ by simp [fptasSolveM, fBind, hres]⟩, ?_, ?_,
      fun _ ↦ htime0⟩
    · intro hε1
      have hcast : ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
          4 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 := by exact_mod_cast htime0
      have hpg := hpow_ge1_4 hε1
      nlinarith [sq_nonneg (σ : ℝ), pow_nonneg hnR_pos.le 3]
    · intro hε1 _
      have hcast : ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
          4 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 := by exact_mod_cast htime0
      have hpg := hpow_ge1_1 hε1
      nlinarith [sq_nonneg (σ : ℝ), pow_nonneg hnR_pos.le 3]
  | some pA =>
    rcases pA with ⟨P_A, A⟩
    have hreach : G.Reachable s t := ⟨P_A.1⟩
    obtain ⟨P_A', A', hEq', hA'_eq, hA'_2⟩ := hreach2 hreach
    rw [hres] at hEq'
    have hpair := Prod.mk.inj (Option.some.inj hEq')
    have hPA_eq : P_A = P_A' := hpair.1
    have hA_eq_val : A = A' := hpair.2
    subst hPA_eq; subst hA_eq_val
    by_cases hfast : A ≤ 0 ∨ 1 ≤ ε
    · have htime0 : (fptasSolveM hσ loc G s t ε).time ≤ 4 * Fintype.card V ^ 3 * σ ^ 2 := by
        simpa [fptasSolveM, fBind, hres, hfast] using ht2
      refine ⟨⟨fun _ ↦ ⟨P_A, by simp [fptasSolveM, fBind, hres, hfast], fun P hP ↦ ?_⟩,
          fun hnr ↦ absurd hreach hnr⟩, ?_, ?_, fun _ ↦ htime0⟩
      · rcases hfast with hA0 | hε1
        · rw [← hA'_eq]
          exact hA0.trans (mul_nonneg (by linarith) (robustCost_nonneg _ _))
        · rw [← hA'_eq]
          have h2 := hA'_2 P hP
          have hrnn := robustCost_nonneg (locFinset loc) P.toSubgraph.spanningCoe
          nlinarith
      · intro hε1
        have hcast : ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
            4 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 := by exact_mod_cast htime0
        have hpg := hpow_ge1_4 hε1
        nlinarith [sq_nonneg (σ : ℝ), pow_nonneg hnR_pos.le 3]
      · intro hε1 _
        have hcast : ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
            4 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 := by exact_mod_cast htime0
        have hpg := hpow_ge1_1 hε1
        nlinarith [sq_nonneg (σ : ℝ), pow_nonneg hnR_pos.le 3]
    · push Not at hfast
      obtain ⟨hA_pos, hε_lt1⟩ := hfast
      let δ : ℝ := ε' * A
      have hδ_pos : 0 < δ := mul_pos hε'_pos hA_pos
      obtain ⟨hgd_time, hgd_opt⟩ :=
        goodDpSolveM_spec hσ (roundNatWeight δ) (roundNatWeight_symm δ) hδ_pos loc G s t B
      have hPA_good : ∀ ℓ, natWalkProfile hσ (roundNatWeight δ) loc P_A.1 ℓ ≤ B := by
        have hrounded_PA :
            weightRobustCost (roundedDist δ) (roundedDist_symm δ) (locFinset loc)
              P_A.1.toSubgraph.spanningCoe ≤ A * (1 + (Fintype.card V : ℝ) * ε') := by
          have h1 := rounded_le_robustCost_add hδ_pos (locFinset_nonempty hσ loc) P_A.2
          rw [← hA'_eq] at h1
          have h2 : A + (Fintype.card V : ℝ) * δ = A * (1 + (Fintype.card V : ℝ) * ε') := by
            dsimp only [δ]; ring
          linarith
        have hscaled : (natProfileMax hσ (natWalkProfile hσ (roundNatWeight δ) loc P_A.1) : ℝ) * δ =
            weightRobustCost (roundedDist δ) (roundedDist_symm δ) (locFinset loc)
              P_A.1.toSubgraph.spanningCoe := by
          rw [← profileMax_natScaled_eq hσ (roundNatWeight δ) hδ_pos.le loc P_A.1,
            ← roundedDist_eq_scale δ]
          exact profileMax_walkProfile_eq_weightRobustCost_of_isPath hσ (roundedDist δ)
            (roundedDist_symm δ) loc P_A.2
        have hle_real : (natProfileMax hσ (natWalkProfile hσ (roundNatWeight δ) loc P_A.1) : ℝ) ≤
            (Fintype.card V : ℝ) + 1 / ε' := by
          refine le_of_mul_le_mul_right ?_ hδ_pos
          rw [hscaled]
          have heq : ((Fintype.card V : ℝ) + 1 / ε') * δ =
              A * (1 + (Fintype.card V : ℝ) * ε') := by
            dsimp only [δ]; field_simp; ring
          rw [heq]
          exact hrounded_PA
        have hle_B : natProfileMax hσ (natWalkProfile hσ (roundNatWeight δ) loc P_A.1) ≤ B := by
          have hfl_add : Nat.floor ((Fintype.card V : ℝ) + 1 / ε') = B :=
            natFloor_natCast_add (Fintype.card V) (div_nonneg zero_le_one hε'_pos.le)
          rw [← hfl_add]
          exact (Nat.le_floor_iff (by positivity)).mpr hle_real
        intro ℓ
        exact (le_natProfileMax hσ _ ℓ).trans hle_B
      obtain ⟨Phat, hPhat_ret, hPhat_opt⟩ := hgd_opt P_A.1 P_A.2 hPA_good
      simp_rw [← roundedDist_eq_scale δ] at hPhat_opt
      have hcond : ¬ (A ≤ 0 ∨ 1 ≤ ε) := by
        intro h; rcases h with h | h <;> linarith
      have hfptas_ret : (fptasSolveM hσ loc G s t ε).ret = some Phat := by
        simpa [fptasSolveM, fBind, hres, hcond, ε', δ, B] using hPhat_ret
      have hfptas_time : (fptasSolveM hσ loc G s t ε).time ≤
          4 * Fintype.card V ^ 3 * σ ^ 2 + 8 * Fintype.card V ^ 3 * σ ^ 2 * (B + 1) ^ σ := by
        simp only [fptasSolveM, fBind, hres, hcond, ↓reduceIte]
        exact Nat.add_le_add ht2 hgd_time
      have hC_ge1 : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ σ := by
        exact_mod_cast Nat.one_le_pow σ (B + 1) (Nat.succ_pos B)
      have hfptas_time_B : ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
          12 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 * ((B + 1 : ℕ) : ℝ) ^ σ := by
        have hcast : ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
            4 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 +
              8 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 * ((B + 1 : ℕ) : ℝ) ^ σ := by
          exact_mod_cast hfptas_time
        have hnn : 0 ≤ (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 := by positivity
        nlinarith
      refine ⟨⟨fun _ ↦ ⟨Phat, hfptas_ret, fun P hP ↦ ?_⟩, fun hnr ↦ absurd hreach hnr⟩,
        ?_, ?_, fun hε1 ↦ absurd hε1 (not_le.mpr hε_lt1)⟩
      · have hPhat_le_round :
            weightRobustCost (roundedDist δ) (roundedDist_symm δ) (locFinset loc)
              Phat.1.toSubgraph.spanningCoe ≤
            weightRobustCost (roundedDist δ) (roundedDist_symm δ) (locFinset loc)
              P.toSubgraph.spanningCoe := by
          by_cases hPgood : ∀ ℓ, natWalkProfile hσ (roundNatWeight δ) loc P ℓ ≤ B
          · exact hPhat_opt P hP hPgood
          · have hPhat_le_PA := hPhat_opt P_A.1 P_A.2 hPA_good
            have hPA_le_ub :
                weightRobustCost (roundedDist δ) (roundedDist_symm δ) (locFinset loc)
                  P_A.1.toSubgraph.spanningCoe ≤ A * (1 + (Fintype.card V : ℝ) * ε') := by
              have h1 := rounded_le_robustCost_add hδ_pos (locFinset_nonempty hσ loc) P_A.2
              rw [← hA'_eq] at h1
              have h2 : A + (Fintype.card V : ℝ) * δ = A * (1 + (Fintype.card V : ℝ) * ε') := by
                dsimp only [δ]; ring
              linarith
            push Not at hPgood
            obtain ⟨ℓ₀, hℓ₀⟩ := hPgood
            have hfl_add : Nat.floor ((Fintype.card V : ℝ) + 1 / ε') = B :=
              natFloor_natCast_add (Fintype.card V) (div_nonneg zero_le_one hε'_pos.le)
            have hgt_real : (Fintype.card V : ℝ) + 1 / ε' <
                (natWalkProfile hσ (roundNatWeight δ) loc P ℓ₀ : ℝ) := by
              have hlt_fl : (Fintype.card V : ℝ) + 1 / ε' < (B + 1 : ℕ) := by
                rw [← hfl_add]
                exact_mod_cast Nat.lt_floor_add_one ((Fintype.card V : ℝ) + 1 / ε')
              have hle_ℓ₀ : ((B + 1 : ℕ) : ℝ) ≤
                  (natWalkProfile hσ (roundNatWeight δ) loc P ℓ₀ : ℝ) := by exact_mod_cast hℓ₀
              linarith
            have hmul_gt : A * (1 + (Fintype.card V : ℝ) * ε') <
                (natWalkProfile hσ (roundNatWeight δ) loc P ℓ₀ : ℝ) * δ := by
              have heq : ((Fintype.card V : ℝ) + 1 / ε') * δ =
                  A * (1 + (Fintype.card V : ℝ) * ε') := by
                dsimp only [δ]; field_simp; ring
              rw [← heq]
              exact mul_lt_mul_of_pos_right hgt_real hδ_pos
            have hP_lb : (natWalkProfile hσ (roundNatWeight δ) loc P ℓ₀ : ℝ) * δ ≤
                weightRobustCost (roundedDist δ) (roundedDist_symm δ) (locFinset loc)
                  P.toSubgraph.spanningCoe := by
              rw [← walkProfile_natScaled_eq hσ (roundNatWeight δ) hδ_pos.le loc P ℓ₀,
                ← roundedDist_eq_scale δ,
                ← profileMax_walkProfile_eq_weightRobustCost_of_isPath hσ (roundedDist δ)
                  (roundedDist_symm δ) loc hP]
              exact le_profileMax hσ _ ℓ₀
            linarith
        have h1 := robustCost_le_rounded hδ_pos (locFinset_nonempty hσ loc) Phat.1
        have h2 := rounded_le_robustCost_add hδ_pos (locFinset_nonempty hσ loc) hP
        have h3 := hA'_2 P hP
        have hnδ : (Fintype.card V : ℝ) * δ = (ε / 2) * A := by
          dsimp only [δ, ε']; field_simp
        nlinarith
      · intro hε1
        have hB4 := hB1_le_4 hε1
        have hpow : ((B + 1 : ℕ) : ℝ) ^ σ ≤ (4 * (Fintype.card V : ℝ) ^ 2 / ε) ^ σ :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hB4 σ
        exact hfptas_time_B.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      · intro hε1 hn4
        have hB1 := hB1_le_1 hε1 hn4
        have hpow : ((B + 1 : ℕ) : ℝ) ^ σ ≤ ((Fintype.card V : ℝ) ^ 2 / ε) ^ σ :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hB1 σ
        exact hfptas_time_B.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- **Theorem 6 (`thm:fptas`, `main.tex:1053-1096`) stated directly for `Finset`-valued uncertainty
sets `U : V → Finset M`**: given nonempty `U i` with `|U i| ≤ σ` (`0 < σ`), there is an indexed
encoding `loc` with `locFinset loc = U` such that `fptasSolveM` computes a `(1 + ε)`-approximate
simple `s-t` path in time `O(n ^ 3 * σ ^ 2 * (n ^ 2 / ε) ^ σ)`. -/
theorem theorem_fptas_finset [Fintype V] [PseudoMetricSpace M] {σ : ℕ} (hσ : 0 < σ)
    (U : V → Finset M) (hU : ∀ i, (U i).Nonempty) (hcard : ∀ i, (U i).card ≤ σ)
    (G : SimpleGraph V) (s t : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ loc : V → Fin σ → M,
      (∀ i, locFinset loc i = U i) ∧
      ((G.Reachable s t →
          ∃ Phat : { P : G.Walk s t // P.IsPath },
            (fptasSolveM hσ loc G s t ε).ret = some Phat ∧
            ∀ P : G.Walk s t, P.IsPath →
              robustCost U Phat.1.toSubgraph.spanningCoe ≤
                (1 + ε) * robustCost U P.toSubgraph.spanningCoe) ∧
        (¬ G.Reachable s t → (fptasSolveM hσ loc G s t ε).ret = none)) ∧
      (ε ≤ 1 →
        ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
          12 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 *
            (4 * (Fintype.card V : ℝ) ^ 2 / ε) ^ σ) ∧
      (ε ≤ 1 → 4 ≤ Fintype.card V →
        ((fptasSolveM hσ loc G s t ε).time : ℝ) ≤
          12 * (Fintype.card V : ℝ) ^ 3 * (σ : ℝ) ^ 2 *
            ((Fintype.card V : ℝ) ^ 2 / ε) ^ σ) := by
  obtain ⟨loc, hloc⟩ := exists_loc_surj U hU hcard
  have hfun : locFinset loc = U := funext hloc
  obtain ⟨hopt, ht4, ht1, _⟩ := theorem_fptas hσ loc G s t hε
  rw [hfun] at hopt
  exact ⟨loc, hloc, hopt, ht4, ht1⟩

end FPTAS

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 6 (`theorem_fptas`) and
Theorem 5 (`theorem_dp`): on the complete graph `K_3` (`Fin 3`) with 2-point uncertainty sets
`U 0 = {0, 1}`, `U 1 = {2, 3}`, `U 2 = {1, 4}` in `ℝ` and `ε = 1 / 2`, `fptasSolveM` produces a
`(3 / 2)`-approximate simple `0-2` path whose cost is strictly positive. -/
theorem witness_fptas_triangle_graph :
    let G : SimpleGraph (Fin 3) := ⊤
    let loc : Fin 3 → Fin 2 → ℝ := fun v ℓ ↦
      match v, ℓ with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 2
      | 1, 1 => 3
      | 2, 0 => 1
      | 2, 1 => 4
    ∃ Phat : { P : G.Walk (0 : Fin 3) (2 : Fin 3) // P.IsPath },
      (fptasSolveM (by omega : 0 < 2) loc G 0 2 (1 / 2)).ret = some Phat ∧
      0 < robustCost (locFinset loc) Phat.1.toSubgraph.spanningCoe ∧
      ∀ P : G.Walk (0 : Fin 3) (2 : Fin 3), P.IsPath →
        robustCost (locFinset loc) Phat.1.toSubgraph.spanningCoe ≤
          (1 + 1 / 2) * robustCost (locFinset loc) P.toSubgraph.spanningCoe := by
  intro G loc
  have h02 : G.Adj (0 : Fin 3) (2 : Fin 3) := by decide
  have hreach : G.Reachable (0 : Fin 3) (2 : Fin 3) := ⟨SimpleGraph.Walk.cons h02 .nil⟩
  obtain ⟨⟨hopt, _⟩, _, _, _⟩ :=
    theorem_fptas (by omega : 0 < 2) loc G (0 : Fin 3) (2 : Fin 3) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Phat, hret, happrox⟩ := hopt hreach
  refine ⟨Phat, hret, ?_, happrox⟩
  let u : Fin 3 → ℝ := fun v ↦
    match v with
    | 0 => 0
    | 1 => 2
    | 2 => 4
  have hu : IsRealization (locFinset loc) u := (isRealization_iff _ _).mpr fun v ↦ by
    fin_cases v
    · exact (mem_locFinset_iff loc).mpr ⟨0, rfl⟩
    · exact (mem_locFinset_iff loc).mpr ⟨0, rfl⟩
    · exact (mem_locFinset_iff loc).mpr ⟨1, rfl⟩
  have hpos : 0 < graphCost u Phat.1.toSubgraph.spanningCoe := by
    have heq : graphCost u Phat.1.toSubgraph.spanningCoe =
        weightCost dist dist_comm u Phat.1.toSubgraph.spanningCoe := by
      classical
      rw [graphCost_eq_sum, weightCost_eq_sum]
    rw [heq, ← walkEdgeCost_eq_weightCost_of_isPath dist dist_comm u Phat.2]
    cases hP : Phat.1 with
    | @cons _ v₁ _ hadj₁ rest =>
      have hv₁_ne : v₁ ≠ 0 := hadj₁.ne.symm
      have hrest_nn : 0 ≤ walkEdgeCost dist u rest := by
        have hnn : ∀ {a b : Fin 3} (w : G.Walk a b), 0 ≤ walkEdgeCost dist u w := by
          intro a b w
          induction w with
          | nil => rw [walkEdgeCost_nil]
          | cons _ _ ih => rw [walkEdgeCost_cons]; exact add_nonneg dist_nonneg ih
        exact hnn rest
      have hfirst_pos : 0 < dist (u 0) (u v₁) := by
        fin_cases v₁
        · exact absurd rfl hv₁_ne
        · simp [u, Real.dist_eq]
        · simp [u, Real.dist_eq]
      simp only [walkEdgeCost_cons]
      linarith
  exact lt_of_lt_of_le hpos (graphCost_le_robustCost hu _)

end NonVacuityWitness

end Papers.arxiv_2206_08187
