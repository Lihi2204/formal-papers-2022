module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.RscOrder

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Multigraphs of $\lambda_{r,s,k}$, Multigraph Successors, and Statistic Determination

Formalizes §4.3, the axis arrival-word formula of §5.1, and the east-arrival count at $(k, [0])$
from §6 of Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`),
under standard Lean axioms.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §4.3, §5.1, §6)
- Eq. `rscboringvertex` (1682): `topRight_weight_le_of_le_rskDiagram`,
  `south_on_yAxis_of_gt_sub_bound`, `east_on_xAxis_of_gt_bound`,
  `mem_east_arrival_iff_of_gt_bound`, `mem_south_arrival_iff_of_gt_sub_bound`,
  `mrscEin_eq_of_gt_bound`, `mrscSin_eq_of_gt_bound`, `south_arrival_lt_east_arrival_of_gt_bound`.
- Prop `Multigraph rsk` (1515) & (2311): `fst_gt_sub_of_isMrscVert_rskDiagram`,
  `mrscEin_rskDiagram_eq_zero_of_le_sub`, `mrscSin_rskDiagram_eq_zero_of_gt_sub_of_lt`,
  `mem_south_arrival_rskDiagram_iff`, `mrscSin_rskDiagram_eq_zero_of_ne_zero`,
  `mrscSin_rskDiagram_zero`, `south_arrival_lt_east_arrival_rskDiagram_zero`,
  `mrscEin_rskDiagram_zero`.
- Prop `independence rsk` (1552): `eq_rskDiagram_of_sameMrscGraph`.
- Prop `westarrivalnorthdeparture` (1575), Defs (1582, 1588), Cor `noWoutNin(l,[i])` (1591), &
  Prop `successors pass` (1599): `minAddableWeight_le_of_mrscSin_pos`, `isMin_mrscSin_pos_iff`,
  `mrscEin_eq_zero_and_mrscSout_eq_zero_of_isMin_mrscSin_pos`,
  `mrscEout_pos_of_isMin_mrscSin_pos`, `IsAbstractMrscSuccAt`, `IsMrscGraphSuccAt`,
  `IsMrscGraphSucc`, `MrscGraphLt`, `IsRscSuccAt`, `mrscEin_addCorner`, `mrscSin_addCorner`,
  `IsRscSuccAt.isMrscGraphSuccAt`, `existsUnique_isRscSucc_and_isMrscGraphSuccAt`,
  `existsUnique_isRscSucc_of_isAbstractMrscSuccAt`, `existsUnique_isRscSucc_and_sameMrscGraph`.
- Prop `acc points are useful` (1648) & Cor `areacorol` (1665):
  `eq_of_sameMrscGraph_of_succ_diff`, `eq_of_sameMrscGraph_of_succ_factor`,
  `eq_of_sameMrscGraph_of_succAt_factor`, `SameMrscGraph.card_eq`.

-/

public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-- Predicate that step `j` of `mrscTour r s c lam` arrives at vertex `u` with direction `d`. -/
abbrev IsMrscArrival (r s c : ℕ) (lam : YoungDiagram) (u : ℤ × ZMod c) (d : SEDir)
    (j : ℤ) : Prop :=
  (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = d
/-- Characterization of `.south` arrivals at `u` along `mrscTour` via boundary south steps. -/
theorem isMrscArrival_south_iff {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} {j : ℤ} :
    IsMrscArrival r s c lam u .south j ↔ ∃ x y : ℕ, IsBoundarySouthStep lam x y ∧
      mrscVertexMap r s c (x, y) = u ∧ j = (x : ℤ) - y := by
  rw [IsMrscArrival, mrscTour_apply]; constructor
  · rintro ⟨htgt, hdir⟩; have hj := boundaryEdgeIndex_boundaryTour lam j
    cases he : boundaryTour lam j with
    | east _ _ _ => rw [he] at hdir; cases hdir
    | south x y hS => rw [he] at htgt hj; exact ⟨x, y, hS, htgt, hj.symm⟩
  · rintro ⟨x, y, hS, hu, rfl⟩; rw [show (x : ℤ) - y = boundaryEdgeIndex (.south x y hS) from rfl,
      boundaryTour_boundaryEdgeIndex]; exact ⟨hu, rfl⟩
/-- Characterization of `.east` arrivals at `u` along `mrscTour` via boundary east steps. -/
theorem isMrscArrival_east_iff {r s c : ℕ} {lam : YoungDiagram} {u : ℤ × ZMod c} {j : ℤ} :
    IsMrscArrival r s c lam u .east j ↔ ∃ x y : ℕ, IsBoundaryEastStep lam x y ∧
      mrscVertexMap r s c (x + 1, y) = u ∧ j = (x : ℤ) - y + 1 := by
  rw [IsMrscArrival, mrscTour_apply]; constructor
  · rintro ⟨htgt, hdir⟩; have hj := boundaryEdgeIndex_boundaryTour lam j
    cases he : boundaryTour lam j with
    | south _ _ _ => rw [he] at hdir; cases hdir
    | east x y hE =>
      rw [he] at htgt hj; exact ⟨x, y, hE, htgt, by rw [← hj, boundaryEdgeIndex_east]; ring⟩
  · rintro ⟨x, y, hE, hu, rfl⟩
    rw [← show boundaryEdgeIndex (.east x y hE) = (x : ℤ) - y + 1 by
      rw [boundaryEdgeIndex_east]; ring, boundaryTour_boundaryEdgeIndex]; exact ⟨hu, rfl⟩
private theorem finite_of_imp {α : Type*} {P Q : α → Prop} [Finite {a : α // P a}]
    (hPQ : ∀ a, Q a → P a) : Finite {a : α // Q a} :=
  Finite.of_injective (fun x ↦ (⟨x.1, hPQ x.1 x.2⟩ : {a : α // P a}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
private theorem finite_arrival_dir {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (lam : YoungDiagram)
    (w : ℤ × ZMod c) (d : SEDir) : Finite {j : ℤ // IsMrscArrival r s c lam w d j} :=
  let _ := finite_arrivalIndexSet_mrscTour hr hs lam w; finite_of_imp fun _ h ↦ h.1
private theorem natCard_eq_one_of_unique {α : Type*} {P : α → Prop} (a₀ : α)
    (hiff : ∀ a, P a ↔ a = a₀) : Nat.card {a : α // P a} = 1 :=
  (Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨a₀, (hiff a₀).mpr rfl⟩,
    fun ⟨a, ha⟩ ↦ Subtype.ext (((hiff a).mp ha).symm), fun _ ↦ rfl⟩).trans Nat.card_unique
private theorem eq_of_natCard_eq_one {α : Type*} {P : α → Prop} [Finite {a : α // P a}]
    (h1 : Nat.card {a : α // P a} = 1) {a b : α} (ha : P a) (hb : P b) : a = b :=
  congrArg Subtype.val ((Finite.card_le_one_iff_subsingleton.mp h1.le).elim ⟨a, ha⟩ ⟨b, hb⟩)
private theorem natCard_eq_ite_of_iff {P : ℤ → Prop} {A : Prop} [Decidable A] (j₀ : ℤ)
    (hiff : ∀ j, P j ↔ A ∧ j = j₀) : Nat.card {j : ℤ // P j} = if A then 1 else 0 := by
  split_ifs with hA
  · exact natCard_eq_one_of_unique j₀ fun j ↦ (hiff j).trans (and_iff_right_of_imp fun _ ↦ hA)
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hj⟩ ↦ hA ((hiff j).mp hj).1⟩)
private theorem card_tgt_eq_mrscEin_add_mrscSin {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (ν : YoungDiagram) (u : ℤ × ZMod c) :
    Nat.card {e : BoundaryEdge ν // (mrscAmbientGraph r s c ν).tgt e = u} =
      mrscEin r s c ν u + mrscSin r s c ν u := by
  classical
  have _ := finite_tgt_mrscAmbientGraph hr hs ν u
  have _ : Finite {e // (mrscAmbientGraph r s c ν).tgt e = u ∧
      (mrscAmbientGraph r s c ν).dir e = .east} := finite_of_imp fun _ h ↦ h.1
  have _ : Finite {e // (mrscAmbientGraph r s c ν).tgt e = u ∧
      (mrscAmbientGraph r s c ν).dir e = .south} := finite_of_imp fun _ h ↦ h.1
  rw [mrscEin_eq_card_edges, mrscSin_eq_card_edges, ← Nat.card_sum]
  exact Nat.card_congr ⟨fun x ↦ if h : (mrscAmbientGraph r s c ν).dir x.1 = .east
      then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr ⟨x.1, x.2, SEDir.ne_east_iff.mp h⟩,
    fun | Sum.inl x => ⟨x.1, x.2.1⟩ | Sum.inr x => ⟨x.1, x.2.1⟩,
    fun _ ↦ by dsimp only; split_ifs <;> rfl,
    fun s ↦ by rcases s with ⟨_, _, hd⟩ | ⟨_, _, hd⟩ <;> simp only [mrscAmbientGraph_dir] at hd <;>
      dsimp only <;> split_ifs <;> simp_all⟩
private theorem natCard_eq_add_ite {P : ℤ → Prop} [Finite {j : ℤ // P j}] (j₀ : ℤ)
    [Decidable (P j₀)] :
    Nat.card {j : ℤ // P j} = Nat.card {j : ℤ // P j ∧ j ≠ j₀} + if P j₀ then 1 else 0 := by
  have _ : Finite {j : ℤ // P j ∧ j ≠ j₀} := finite_of_imp fun _ h ↦ h.1
  have hc : Nat.card {_u : Unit // P j₀} = if P j₀ then 1 else 0 := by
    split_ifs with h <;> simp [h]
  rw [← hc, ← Nat.card_sum]; exact Nat.card_congr
    ⟨fun ⟨j, hj⟩ ↦ if h : j = j₀ then Sum.inr ⟨(), h ▸ hj⟩ else Sum.inl ⟨j, hj, h⟩,
      fun | Sum.inl x => ⟨x.1, x.2.1⟩ | Sum.inr ⟨(), h⟩ => ⟨j₀, h⟩,
      fun ⟨j, _⟩ ↦ by dsimp only; split_ifs with h <;> simp [h],
      fun | Sum.inl ⟨_, _, h⟩ => by simp [h] | Sum.inr ⟨(), _⟩ => by simp⟩
private theorem natCard_update_two {P Q : ℤ → Prop} [Finite {j : ℤ // P j}]
    [Finite {j : ℤ // Q j}] {j₀ j₁ : ℤ} (hne : j₀ ≠ j₁) {A B : Prop} [Decidable A] [Decidable B]
    (hiff : ∀ j, j ≠ j₀ → j ≠ j₁ → (Q j ↔ P j)) (hP₀ : ¬ P j₀) (hQ₀ : Q j₀ ↔ A)
    (hQ₁ : ¬ Q j₁) (hP₁ : P j₁ ↔ B) :
    Nat.card {j : ℤ // Q j} + (if B then 1 else 0) =
      Nat.card {j : ℤ // P j} + (if A then 1 else 0) := by
  classical
  have _ : Finite {j : ℤ // P j ∧ j ≠ j₀} := finite_of_imp fun _ h ↦ h.1
  have _ : Finite {j : ℤ // Q j ∧ j ≠ j₀} := finite_of_imp fun _ h ↦ h.1
  have hmid := Nat.card_congr (Equiv.subtypeEquivRight fun j : ℤ ↦
    (⟨fun ⟨⟨hq, h0⟩, h1⟩ ↦ ⟨⟨(hiff j h0 h1).mp hq, h0⟩, h1⟩,
      fun ⟨⟨hp, h0⟩, h1⟩ ↦ ⟨⟨(hiff j h0 h1).mpr hp, h0⟩, h1⟩⟩ :
      (Q j ∧ j ≠ j₀) ∧ j ≠ j₁ ↔ (P j ∧ j ≠ j₀) ∧ j ≠ j₁))
  rw [natCard_eq_add_ite (P := Q) j₀, natCard_eq_add_ite (P := fun j ↦ Q j ∧ j ≠ j₀) j₁,
    natCard_eq_add_ite (P := P) j₀, natCard_eq_add_ite (P := fun j ↦ P j ∧ j ≠ j₀) j₁, hmid]
  simp [hP₀, hQ₀, hQ₁, hP₁, hne.symm]; omega
/-- For `0 < r` and `0 < s`, `0 < mrscEin r s c lam u` iff some east step arrives at `u`. -/
theorem mrscEin_pos_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram}
    {u : ℤ × ZMod c} : 0 < mrscEin r s c lam u ↔ ∃ j : ℤ, IsMrscArrival r s c lam u .east j := by
  have _ := finite_arrival_dir hr hs lam u .east; rw [mrscEin_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨j, hj⟩, _⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j, hj⟩, ‹_›⟩⟩
/-- For `0 < r` and `0 < s`, `0 < mrscSin r s c lam u` iff some south step arrives at `u`. -/
theorem mrscSin_pos_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram}
    {u : ℤ × ZMod c} : 0 < mrscSin r s c lam u ↔ ∃ j : ℤ, IsMrscArrival r s c lam u .south j := by
  have _ := finite_arrival_dir hr hs lam u .south; rw [mrscSin_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨j, hj⟩, _⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j, hj⟩, ‹_›⟩⟩

/-! ### 1. Axis arrivals above a weight bound -/

/-- Every cell `(y, x) ∈ lam ≤ rskDiagram r s v` (`0 < r`, `0 < s`) has top-right weight `≤ v`. -/
theorem topRight_weight_le_of_le_rskDiagram {r s v : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s v) :
    ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v :=
  fun _ hb ↦ (mem_rskDiagram_iff hr hs).mp (hle hb)
/-- Above weight bound `v`, any south edge arriving at weight `w > v - r` lies on `x = 0`. -/
theorem south_on_yAxis_of_gt_sub_bound {r s c v : ℕ} {lam : YoungDiagram}
    (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ} (hw : (v : ℤ) - r < w)
    {i : ZMod c} {x y : ℕ} (hs_step : IsBoundarySouthStep lam x y)
    (htgt : (mrscAmbientGraph r s c lam).tgt (.south x y hs_step) = (w, i)) :
    x = 0 ∧ w = (r : ℤ) * y ∧ (-(y : ZMod c)) = i := by
  have hw_eq : (s : ℤ) * x + (r : ℤ) * y = w := by
    simpa [mrscAmbientGraph_tgt, mrscVertexMap_apply] using congrArg Prod.fst htgt
  obtain rfl : x = 0 := not_ne_iff.mp fun hx_ne ↦ by
    have := isBoundarySouthStep_iff.mp hs_step
    have hle := hbdd (y, x - 1) (mem_iff_lt_rowLen.mpr (by omega))
    dsimp only at hle; rw [show x - 1 + 1 = x by omega] at hle
    linarith [show (s : ℤ) * x + (r : ℤ) * ((y : ℤ) + 1) ≤ v by exact_mod_cast hle]
  exact ⟨rfl, by simpa using hw_eq.symm,
    by simpa [mrscAmbientGraph_tgt, mrscVertexMap_apply] using congrArg Prod.snd htgt⟩
/-- Above weight bound `v`, any east edge arriving at weight `w > v` lies on `y = 0`. -/
theorem east_on_xAxis_of_gt_bound {r s c v : ℕ} {lam : YoungDiagram}
    (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ} (hw : (v : ℤ) < w)
    {i : ZMod c} {x y : ℕ} (he_step : IsBoundaryEastStep lam x y)
    (htgt : (mrscAmbientGraph r s c lam).tgt (.east x y he_step) = (w, i)) :
    y = 0 ∧ w = (s : ℤ) * ((x : ℤ) + 1) ∧ (((x : ℤ) + 1 : ℤ) : ZMod c) = i := by
  have hw_eq : (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * y = w := by
    simpa [mrscAmbientGraph_tgt, mrscVertexMap_apply] using congrArg Prod.fst htgt
  obtain rfl : y = 0 := not_ne_iff.mp fun hy_ne ↦ by
    have := isBoundaryEastStep_iff.mp he_step
    have hle := hbdd (y - 1, x) (mem_iff_lt_colLen.mpr (by omega))
    dsimp only at hle; rw [show y - 1 + 1 = y by omega] at hle
    linarith [show (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * y ≤ v by exact_mod_cast hle]
  exact ⟨rfl, by simpa using hw_eq.symm,
    by simpa [mrscAmbientGraph_tgt, mrscVertexMap_apply] using congrArg Prod.snd htgt⟩
/-- Above bound `v` (`0 < s`), east arrivals at `(w, i)` (`w > v`) occur iff `j = w / s`. -/
theorem mem_east_arrival_iff_of_gt_bound {r s c v : ℕ} (hs : 0 < s) {lam : YoungDiagram}
    (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ} (hw : (v : ℤ) < w)
    {i : ZMod c} {j : ℤ} : IsMrscArrival r s c lam (w, i) .east j ↔
      (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i ∧ j = w / (s : ℤ) := by
  rw [isMrscArrival_east_iff]; constructor
  · rintro ⟨x, y, he_step, htgt, rfl⟩
    obtain ⟨rfl, hw_eq, hi_eq⟩ := east_on_xAxis_of_gt_bound hbdd hw he_step htgt
    have hdiv : w / (s : ℤ) = (x : ℤ) + 1 := by
      rw [hw_eq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
    exact ⟨⟨(x : ℤ) + 1, hw_eq⟩, by rwa [hdiv], by simp [hdiv]⟩
  · rintro ⟨⟨q, hq⟩, hmod, rfl⟩; have hq_pos : 0 < q := by nlinarith [Nat.cast_nonneg (α := ℤ) v]
    let x := (q - 1).toNat; have hx_eq : (x : ℤ) + 1 = q := by omega
    have hdiv : w / (s : ℤ) = q := by rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
    have hx_ge : lam.rowLen 0 ≤ x := not_lt.mp fun hlt ↦ by
      have hle := hbdd (0, x) (mem_iff_lt_rowLen.mpr hlt); dsimp only at hle
      linarith [show (s : ℤ) * ((x : ℤ) + 1) = w by rw [hx_eq, hq], Nat.cast_nonneg (α := ℤ) r,
        show (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * 1 ≤ v by exact_mod_cast hle]
    exact ⟨x, 0, (isBoundaryEastStep_def lam x 0).mpr (Or.inl ⟨rfl, hx_ge⟩),
      Prod.ext (by simp [mrscVertexMap_apply, hx_eq, hq])
        (by simpa [mrscVertexMap_apply, hx_eq, hdiv] using hmod), by simp [hdiv, ← hx_eq]⟩
/-- Above bound `v` (`0 < r`, `0 < s`), south arrivals at `(w, i)` (`v - r < w`) occur iff
`j = -(w / r)`. -/
theorem mem_south_arrival_iff_of_gt_sub_bound {r s c v : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ}
    (hw : (v : ℤ) - r < w) {i : ZMod c} {j : ℤ} : IsMrscArrival r s c lam (w, i) .south j ↔
      (r : ℤ) ∣ w ∧ ((-(w / (r : ℤ)) : ℤ) : ZMod c) = i ∧ j = -(w / (r : ℤ)) := by
  rw [isMrscArrival_south_iff]; constructor
  · rintro ⟨x, y, hs_step, htgt, rfl⟩
    obtain ⟨rfl, hw_eq, hi_eq⟩ := south_on_yAxis_of_gt_sub_bound hbdd hw hs_step htgt
    have hdiv : w / (r : ℤ) = y := by rw [hw_eq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
    exact ⟨⟨y, hw_eq⟩, by simpa [hdiv] using hi_eq, by simp [hdiv]⟩
  · rintro ⟨⟨q, hq⟩, hmod, rfl⟩; have hq_nn : 0 ≤ q := by nlinarith [Nat.cast_nonneg (α := ℤ) v]
    let y := q.toNat; have hy_eq : (y : ℤ) = q := Int.toNat_of_nonneg hq_nn
    have hdiv : w / (r : ℤ) = q := by rw [hq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
    have hy_ge : lam.colLen 0 ≤ y := not_lt.mp fun hlt ↦ by
      have hle := hbdd (y, 0) (mem_iff_lt_colLen.mpr hlt); dsimp only at hle
      linarith [show (r : ℤ) * y = w by rw [hy_eq, hq], show (0 : ℤ) < s by positivity,
        show (s : ℤ) * 1 + (r : ℤ) * ((y : ℤ) + 1) ≤ v by exact_mod_cast hle]
    exact ⟨0, y, (isBoundarySouthStep_def lam 0 y).mpr (Or.inl ⟨rfl, hy_ge⟩),
      Prod.ext (by simp [mrscVertexMap_apply, hy_eq, hq])
        (by simpa [mrscVertexMap_apply, hy_eq, hdiv] using hmod), by simp [hdiv, ← hy_eq]⟩
/-- Axis multiplicity formula for $\mathrm{Ein}(w, i)$ when `w > v` (`0 < s`). -/
theorem mrscEin_eq_of_gt_bound {r s c v : ℕ} (hs : 0 < s) {lam : YoungDiagram}
    (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ} (hw : (v : ℤ) < w)
    (i : ZMod c) : mrscEin r s c lam (w, i) =
      if (s : ℤ) ∣ w ∧ ((w / (s : ℤ) : ℤ) : ZMod c) = i then 1 else 0 := by
  classical
  exact (mrscEin_def r s c lam (w, i)).trans <| natCard_eq_ite_of_iff (w / s) fun _ ↦
    (mem_east_arrival_iff_of_gt_bound hs hbdd hw).trans and_assoc.symm
/-- Axis multiplicity formula for $\mathrm{Sin}(w, i)$ when `w > v` (`0 < r`, `0 < s`). -/
theorem mrscSin_eq_of_gt_bound {r s c v : ℕ} (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram}
    (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ} (hw : (v : ℤ) < w)
    (i : ZMod c) : mrscSin r s c lam (w, i) =
      if (r : ℤ) ∣ w ∧ ((-(w / (r : ℤ)) : ℤ) : ZMod c) = i then 1 else 0 := by
  classical
  exact (mrscSin_def r s c lam (w, i)).trans <| natCard_eq_ite_of_iff (-(w / r)) fun _ ↦
    (mem_south_arrival_iff_of_gt_sub_bound hr hs hbdd (by omega)).trans and_assoc.symm
/-- Above bound `v` (`0 < r`, `0 < s`), south arrivals at `(w, i)` (`w > v`) precede east ones. -/
theorem south_arrival_lt_east_arrival_of_gt_bound {r s c v : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} (hbdd : ∀ b ∈ lam, s * (b.2 + 1) + r * (b.1 + 1) ≤ v) {w : ℤ}
    (hw : (v : ℤ) < w) {i : ZMod c} {jS jE : ℤ} (hS : IsMrscArrival r s c lam (w, i) .south jS)
    (hE : IsMrscArrival r s c lam (w, i) .east jE) : jS < jE := by
  have hw_sub : (v : ℤ) - r < w := by omega
  obtain ⟨⟨qS, hqS⟩, _, rfl⟩ := (mem_south_arrival_iff_of_gt_sub_bound hr hs hbdd hw_sub).mp hS
  obtain ⟨⟨qE, hqE⟩, _, rfl⟩ := (mem_east_arrival_iff_of_gt_bound hs hbdd hw).mp hE
  have hw_pos : 0 < w := lt_of_le_of_lt (Nat.cast_nonneg v) hw
  have := Int.ediv_pos_of_pos_of_dvd hw_pos (by positivity) ⟨qS, hqS⟩
  have := Int.ediv_pos_of_pos_of_dvd hw_pos (by positivity) ⟨qE, hqE⟩; omega

/-! ### 2. Arrival constraints for $\lambda_{r,s,k}$ -/

/-- Active vertices `(v, i)` in $M_{r,s,c}(\lambda_{r,s,k})$ (`0 < r`, `0 < s`) satisfy
`k - r - s < v`. -/
theorem fst_gt_sub_of_isMrscVert_rskDiagram {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c k : ℕ)
    {u : ℤ × ZMod c} (hu : IsMrscVert r s c (rskDiagram r s k) u) : (k : ℤ) - r - s < u.1 := by
  obtain ⟨e, rfl⟩ := isMrscVert_iff_exists_tgt.mp hu
  rw [mrscAmbientGraph_tgt, mrscVertexMap_apply]; by_contra hle; push Not at hle; set p := e.tgtPt
  have hmem : (p.2, p.1) ∈ rskDiagram r s k := (mem_rskDiagram_iff hr hs).mpr <|
    by exact_mod_cast (by linarith : (s : ℤ) * ((p.1 : ℤ) + 1) + (r : ℤ) * ((p.2 : ℤ) + 1) ≤ k)
  have hx_lt := mem_iff_lt_rowLen.mp hmem; have hy_lt := mem_iff_lt_colLen.mp hmem
  cases e with
  | south x y hs_step =>
    have := isBoundarySouthStep_iff.mp hs_step
    dsimp only [p, BoundaryEdge.tgtPt_south] at hx_lt; omega
  | east x y he_step =>
    have := isBoundaryEastStep_iff.mp he_step; dsimp only [p, BoundaryEdge.tgtPt_east] at hy_lt
    have := (rskDiagram r s k).colLen_anti x (x + 1) (Nat.le_succ x); omega
/-- For `0 < r`, `0 < s`, and `v ≤ k - r`, $\mathrm{Ein}(v, i) = 0$ in
$M_{r,s,c}(\lambda_{r,s,k})$. -/
theorem mrscEin_rskDiagram_eq_zero_of_le_sub {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c k : ℕ)
    {v : ℤ} (hv : v ≤ (k : ℤ) - r) (i : ZMod c) :
    mrscEin r s c (rskDiagram r s k) (v, i) = 0 := by
  rw [mrscEin_eq_card_edges]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨e, htgt, hdir⟩ ↦ ?_⟩)
  have hsrc : (mrscAmbientGraph r s c (rskDiagram r s k)).src e = (v - s, i - 1) := by
    rw [mrscAmbientGraph_src_of_dir_east hdir, htgt]
  have := fst_gt_sub_of_isMrscVert_rskDiagram hr hs c k (isMrscVert_iff_exists_src.mpr ⟨e, hsrc⟩)
  dsimp only at this; omega
/-- When `r ∣ k` (`0 < r`, `0 < s`), $\mathrm{Sin}(v, i) = 0$ in $M_{r,s,c}(\lambda_{r,s,k})$ for
`k - r < v < k`. -/
theorem mrscSin_rskDiagram_eq_zero_of_gt_sub_of_lt {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    {k : ℕ} (hrk : r ∣ k) {v : ℤ} (hlo : (k : ℤ) - r < v) (hhi : v < k) (i : ZMod c) :
    mrscSin r s c (rskDiagram r s k) (v, i) = 0 := by
  rw [mrscSin_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hj⟩ ↦ ?_⟩)
  obtain ⟨⟨q, rfl⟩, _, _⟩ := (mem_south_arrival_iff_of_gt_sub_bound hr hs
    (topRight_weight_le_of_le_rskDiagram hr hs le_rfl) hlo).mp hj
  obtain ⟨m, rfl⟩ := hrk; push_cast at hlo hhi
  have : (m : ℤ) - 1 < q ∧ q < m := ⟨by nlinarith, by nlinarith⟩; omega
/-- When `k = r * s * k₁` and `c ∣ k₁` (`0 < r`, `0 < s`), south arrivals at `(k, i)` in
$M_{r,s,c}(\lambda_{r,s,k})$ satisfy `i = 0 ∧ j = -(s * k₁ : ℤ)`. -/
theorem mem_south_arrival_rskDiagram_iff {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {i : ZMod c} {j : ℤ} :
    IsMrscArrival r s c (rskDiagram r s k) ((k : ℤ), i) .south j ↔
      i = 0 ∧ j = -((s * k₁ : ℕ) : ℤ) := by
  rw [mem_south_arrival_iff_of_gt_sub_bound hr hs
    (topRight_weight_le_of_le_rskDiagram hr hs le_rfl) (by omega)]
  have hdiv : (k : ℤ) / r = ((s * k₁ : ℕ) : ℤ) := by
    rw [hk, show ((r * s * k₁ : ℕ) : ℤ) = ((s * k₁ : ℕ) : ℤ) * r by push_cast; ring,
      Int.mul_ediv_cancel _ (by positivity)]
  obtain ⟨qc, hqc⟩ := hc_dvd
  have hmod0 : ((-((s * k₁ : ℕ) : ℤ) : ℤ) : ZMod c) = 0 := by
    rw [hqc]; simp [mul_comm c qc, ← mul_assoc]
  rw [hdiv, hmod0]; exact ⟨fun ⟨_, hi, hj⟩ ↦ ⟨hi.symm, hj⟩,
    fun ⟨hi, hj⟩ ↦ ⟨⟨((s * k₁ : ℕ) : ℤ), by rw [hk]; push_cast; ring⟩, hi.symm, hj⟩⟩
/-- For `k = r * s * k₁`, `c ∣ k₁`, and `i ≠ 0`, $\mathrm{Sin}(k, i) = 0$ in
$M_{r,s,c}(\lambda_{r,s,k})$. -/
theorem mrscSin_rskDiagram_eq_zero_of_ne_zero {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {i : ZMod c} (hi : i ≠ 0) :
    mrscSin r s c (rskDiagram r s k) ((k : ℤ), i) = 0 := by
  rw [mrscSin_def, natCard_eq_ite_of_iff (-((s * k₁ : ℕ) : ℤ)) fun _ ↦
    mem_south_arrival_rskDiagram_iff hr hs hk hc_dvd, ite_eq_right hi]
/-- If `k = r * s * k₁` and `c ∣ k₁`, $\mathrm{Sin}(k, 0) = 1$ in $M_{r,s,c}(\lambda_{r,s,k})$. -/
theorem mrscSin_rskDiagram_zero {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) :
    mrscSin r s c (rskDiagram r s k) ((k : ℤ), 0) = 1 := by
  rw [mrscSin_def, natCard_eq_ite_of_iff (-((s * k₁ : ℕ) : ℤ)) fun _ ↦
    mem_south_arrival_rskDiagram_iff hr hs hk hc_dvd, ite_eq_left rfl]
/-- In $M_{r,s,c}(\lambda_{r,s,k})$ (`k = r * s * k₁`, `c ∣ k₁`), the south arrival at `(k, 0)`
strictly precedes every east arrival at `(k, 0)`. -/
theorem south_arrival_lt_east_arrival_rskDiagram_zero {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {jS jE : ℤ}
    (hS : IsMrscArrival r s c (rskDiagram r s k) ((k : ℤ), 0) .south jS)
    (hE : IsMrscArrival r s c (rskDiagram r s k) ((k : ℤ), 0) .east jE) : jS < jE := by
  have hjS := ((mem_south_arrival_rskDiagram_iff hr hs hk hc_dvd).mp hS).2
  obtain ⟨x, y, _, htgt, rfl⟩ := isMrscArrival_east_iff.mp hE
  have hwt : (s : ℤ) * ((x : ℤ) + 1) + (r : ℤ) * y = k := by
    simpa [mrscVertexMap_apply] using congrArg Prod.fst htgt
  have hy_lt : (y : ℤ) < ((s * k₁ : ℕ) : ℤ) := lt_of_mul_lt_mul_left (a := (r : ℤ))
    (by linarith [show 0 < (s : ℤ) * ((x : ℤ) + 1) by positivity,
      show (k : ℤ) = (r : ℤ) * ((s * k₁ : ℕ) : ℤ) by rw [hk]; push_cast; ring]) (by positivity)
  omega
private def tgtPtOfTgt (r s c : ℕ) (ν : YoungDiagram) (u : ℤ × ZMod c)
    (x : {e : BoundaryEdge ν // (mrscAmbientGraph r s c ν).tgt e = u}) :
    {p : ℕ × ℕ // mrscVertexMap r s c p = u} :=
  ⟨x.1.tgtPt, by simpa [mrscAmbientGraph_tgt] using x.2⟩
private theorem injective_tgtPtOfTgt {r s c : ℕ} {ν : YoungDiagram} {u : ℤ × ZMod c} :
    Function.Injective (tgtPtOfTgt r s c ν u) := fun _ _ heq ↦ Subtype.ext <|
  (bijective_boundaryEdgeIndex ν).1 <| by
    rw [boundaryEdgeIndex_def, boundaryEdgeIndex_def, Subtype.mk.inj heq]
private noncomputable def rskTgtEquiv {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c k : ℕ) :
    {e : BoundaryEdge (rskDiagram r s k) //
      (mrscAmbientGraph r s c (rskDiagram r s k)).tgt e = ((k : ℤ), 0)} ≃
    {p : ℕ × ℕ // mrscVertexMap r s c p = ((k : ℤ), 0)} :=
  Equiv.ofBijective (tgtPtOfTgt r s c (rskDiagram r s k) ((k : ℤ), 0)) ⟨injective_tgtPtOfTgt, by
    rintro ⟨⟨x, y⟩, hp⟩; have hwt : s * x + r * y = k := by
      exact_mod_cast (by simpa [mrscVertexMap_apply] using congrArg Prod.fst hp :
        (s : ℤ) * x + (r : ℤ) * y = k)
    rcases x with _ | x'
    · have hrow : (rskDiagram r s k).rowLen y = 0 := by
        rw [rowLen_rskDiagram hr hs]
        exact ite_eq_right_iff.mpr fun _ ↦ by simp only [mul_zero, zero_add] at hwt; nlinarith
      exact ⟨⟨.south 0 y (isBoundarySouthStep_iff.mpr hrow.symm), hp⟩, rfl⟩
    · have hcol : (rskDiagram r s k).colLen x' = y := by
        rw [colLen_rskDiagram hr hs, ite_eq_left_iff.mpr fun hh ↦ absurd (by omega) hh,
          show k - s * (x' + 1) = r * y by omega, Nat.mul_div_right _ hr]
      exact ⟨⟨.east x' y (isBoundaryEastStep_iff.mpr hcol.symm), hp⟩, rfl⟩⟩
/-- Exact count of east arrivals at `(k, 0)` in $M_{r,s,c}(\lambda_{r,s,k})$ (`Nat.Coprime r s`,
`k = r * s * k₁`, `c ∣ k₁`):
$\mathrm{Ein}(k, 0) = \lfloor k_1 (r + s) / \mathrm{lcm}(c, r + s) \rfloor$. -/
theorem mrscEin_rskDiagram_zero {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) :
    mrscEin r s c (rskDiagram r s k) ((k : ℤ), 0) = k₁ * (r + s) / Nat.lcm c (r + s) := by
  set lam := rskDiagram r s k; let L := Nat.lcm c (r + s); let d := L / (r + s)
  have hd_mul : d * (r + s) = L := Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    have := Nat.lcm_pos hc (by omega : 0 < r + s); rw [hd0, zero_mul] at hd_mul; omega
  have hmod_iff : ∀ {m : ℕ}, m ≤ k₁ →
      (((((m * r : ℕ) : ℤ) - (((k₁ - m) * s : ℕ) : ℤ) : ℤ) : ZMod c) = 0 ↔ c ∣ m * (r + s)) := by
    intro m hm; obtain ⟨qk, hqk⟩ := hc_dvd
    have hd_z : ((m * r : ℕ) : ℤ) - (((k₁ - m) * s : ℕ) : ℤ) =
        ((m * (r + s) : ℕ) : ℤ) - (c : ℤ) * ((qk * s : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm, hqk]; push_cast; ring
    rw [hd_z, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, sub_zero, ZMod.natCast_eq_zero_iff]
  rw [show k₁ * (r + s) / L = k₁ / d by rw [← hd_mul, Nat.mul_div_mul_right _ _ (by omega)]]
  refine Nat.add_right_cancel (m := 1) ?_
  nth_rw 1 [← mrscSin_rskDiagram_zero hr hs hk hc_dvd]
  rw [← card_tgt_eq_mrscEin_add_mrscSin hr hs, Nat.card_congr (rskTgtEquiv hr hs c k),
    ← Nat.card_fin (k₁ / d + 1)]
  let mkPt : Fin (k₁ / d + 1) → {p : ℕ × ℕ // mrscVertexMap r s c p = ((k : ℤ), 0)} := fun q ↦ by
    let m := q.1 * d
    have hmk : m ≤ k₁ :=
      (Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp q.2)).trans (Nat.div_mul_le_self k₁ d)
    have hwt : s * (m * r) + r * ((k₁ - m) * s) = k := by rw [hk]; zify [hmk]; ring
    have hc_mrs : c ∣ m * (r + s) := (Nat.dvd_lcm_left c (r + s)).trans
      ⟨q.1, by change m * (r + s) = L * q.1; dsimp only [m]; rw [← hd_mul]; ring⟩
    exact ⟨(m * r, (k₁ - m) * s), by
      rw [mrscVertexMap_apply]
      exact Prod.ext (by dsimp only; exact_mod_cast hwt) ((hmod_iff hmk).mpr hc_mrs)⟩
  refine (Nat.card_congr (Equiv.ofBijective mkPt ⟨fun q₁ q₂ heq ↦ Fin.ext <|
      mul_right_cancel₀ hd_pos.ne' <| mul_right_cancel₀ hr.ne' (congrArg (·.1.1) heq), ?_⟩)).symm
  rintro ⟨⟨x, y⟩, hp⟩
  have hz : (s : ℤ) * x + (r : ℤ) * y = k := by
    simpa [mrscVertexMap_apply] using congrArg Prod.fst hp
  have hwt : s * x + r * y = r * s * k₁ := (by exact_mod_cast hz : s * x + r * y = k).trans hk
  have hr_sx : r ∣ s * x := Int.natCast_dvd_natCast.mp
    ⟨((s * k₁ : ℕ) : ℤ) - y, by rw [hk] at hz; push_cast at hz ⊢; linarith⟩
  let m := x / r; have hm_mul : m * r = x := Nat.div_mul_cancel (hrs.dvd_of_dvd_mul_left hr_sx)
  have hm_le : m ≤ k₁ :=
    le_of_mul_le_mul_left (by nlinarith : (r * s) * m ≤ (r * s) * k₁) (Nat.mul_pos hr hs)
  have hy_eq : (k₁ - m) * s = y := mul_left_cancel₀ hr.ne' <| by
    have : r * ((k₁ - m) * s) + r * (m * s) = r * (k₁ * s) := by
      rw [← Nat.mul_add, ← Nat.add_mul, Nat.sub_add_cancel hm_le]
    linarith [show r * (m * s) = s * x by rw [← hm_mul]; ring]
  have hmod : (((x : ℤ) - y : ℤ) : ZMod c) = 0 := by
    simpa [mrscVertexMap_apply] using congrArg Prod.snd hp
  rw [← hm_mul, ← hy_eq] at hmod
  have hd_dvd : d ∣ m := (mul_dvd_mul_iff_right (by omega : r + s ≠ 0)).mp
    (hd_mul ▸ Nat.lcm_dvd ((hmod_iff hm_le).mp hmod) (dvd_mul_left _ _))
  exact ⟨⟨m / d, Nat.lt_succ_of_le (Nat.div_le_div_right hm_le)⟩,
    Subtype.ext (Prod.ext (by dsimp only [mkPt]; rw [Nat.div_mul_cancel hd_dvd, hm_mul])
      (by dsimp only [mkPt]; rw [Nat.div_mul_cancel hd_dvd, hy_eq]))⟩

/-! ### 3. Unique $(r,s,c)$-tour of $M_{r,s,c}(\lambda_{r,s,k})$ -/

private theorem boundaryEdge_srcPt_of_tgtPt_dir {ν : YoungDiagram} (e : BoundaryEdge ν) :
    e.srcPt = match e.dir with
      | .south => (e.tgtPt.1, e.tgtPt.2 + 1)
      | .east => (e.tgtPt.1 - 1, e.tgtPt.2) := by cases e <;> simp
private theorem exists_max_diff_boundarySeq {lam μ : YoungDiagram} (hne : lam ≠ μ) :
    ∃ j₀ : ℤ, boundarySeq lam j₀ ≠ boundarySeq μ j₀ ∧
      (boundaryTour lam j₀).tgtPt = (boundaryTour μ j₀).tgtPt := by
  classical
  obtain ⟨j_wit, hj_wit⟩ := Function.ne_iff.mp (fun hs_eq ↦ hne (boundarySeq_injective hs_eq))
  let m := max (lam.rowLen 0) (μ.rowLen 0); let M := m + 1
  have htgt_M : ∀ ν : YoungDiagram, ν.rowLen 0 ≤ m → (boundaryTour ν (M : ℤ)).tgtPt = (M, 0) :=
    fun ν hν ↦ by
      have hcol : ν.colLen m = 0 := Nat.eq_zero_of_not_pos fun hc ↦
        not_lt_of_ge hν (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc))
      have hE : IsBoundaryEastStep ν m 0 := isBoundaryEastStep_iff.mpr hcol.symm
      rw [← show boundaryEdgeIndex (.east m 0 hE) = (M : ℤ) by
        rw [boundaryEdgeIndex_east]; push_cast [M]; ring, boundaryTour_boundaryEdgeIndex]; rfl
  have hE_of : ∀ (ν : YoungDiagram) (j : ℤ), (ν.rowLen 0 : ℤ) < j → boundarySeq ν j = .east :=
    fun ν j hj ↦ by
      rw [boundarySeq_eq_east_iff]; rintro ⟨y, rfl⟩
      rw [intBetaNumber_apply] at hj; have := ν.rowLen_anti 0 y (Nat.zero_le y); omega
  have hE_gt : ∀ j : ℤ, (M : ℤ) ≤ j → boundarySeq lam j = boundarySeq μ j := fun j hj ↦ by
    rw [hE_of lam j (by omega), hE_of μ j (by omega)]
  have hj_wit_le : j_wit ≤ (M : ℤ) := not_lt.mp fun hgt ↦ hj_wit (hE_gt j_wit hgt.le)
  have hex : ∃ n : ℕ, boundarySeq lam ((M : ℤ) - n) ≠ boundarySeq μ ((M : ℤ) - n) :=
    ⟨((M : ℤ) - j_wit).toNat, by rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel]⟩
  let n₀ := Nat.find hex; let j₀ : ℤ := (M : ℤ) - n₀
  have heq_gt : ∀ j : ℤ, j₀ < j → boundarySeq lam j = boundarySeq μ j := fun j hj ↦ by
    rcases le_or_gt j (M : ℤ) with hjM | hjM
    · have hmin := not_not.mp (Nat.find_min hex (show ((M : ℤ) - j).toNat < n₀ by omega))
      rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at hmin
    · exact hE_gt j hjM.le
  have htgt_eq : ∀ n : ℕ, j₀ ≤ (M : ℤ) - n →
      (boundaryTour lam ((M : ℤ) - n)).tgtPt = (boundaryTour μ ((M : ℤ) - n)).tgtPt := by
    intro n; induction n with
    | zero => intro _; simp only [Nat.cast_zero, sub_zero, htgt_M _ (le_max_left _ _),
        htgt_M _ (le_max_right _ _)]
    | succ n ih =>
      intro hge; set j := (M : ℤ) - n
      have hd_j : (boundaryTour lam j).dir = (boundaryTour μ j).dir := heq_gt j (by omega)
      have hsrc_j : (boundaryTour lam j).srcPt = (boundaryTour μ j).srcPt := by
        rw [boundaryEdge_srcPt_of_tgtPt_dir (boundaryTour lam j),
          boundaryEdge_srcPt_of_tgtPt_dir (boundaryTour μ j), ih (by omega), hd_j]
      have hc_lam := congrArg Subtype.val ((isCompleteCircuit_boundaryTour lam).2 (j - 1))
      have hc_μ := congrArg Subtype.val ((isCompleteCircuit_boundaryTour μ).2 (j - 1))
      simp only [boundaryGraph_tgt_coe, boundaryGraph_src_coe, sub_add_cancel] at hc_lam hc_μ
      rw [show (M : ℤ) - ((n + 1 : ℕ) : ℤ) = j - 1 by push_cast; ring, hc_lam, hc_μ, hsrc_j]
  exact ⟨j₀, Nat.find_spec hex, htgt_eq n₀ le_rfl⟩
private theorem colLen_zero_gt_of_sameMrscGraph_ne {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) {μ : YoungDiagram}
    (h : SameMrscGraph r s c μ (rskDiagram r s k)) (hne : μ ≠ rskDiagram r s k) :
    s * k₁ < μ.colLen 0 := by
  set lam := rskDiagram r s k
  obtain ⟨j₀, hj₀_ne, htgt_pt⟩ := exists_max_diff_boundarySeq (Ne.symm hne)
  rcases ht_lam : (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j₀) with ⟨v, i⟩
  have ht_μ : (mrscAmbientGraph r s c μ).tgt (mrscTour r s c μ j₀) = (v, i) := by
    rw [mrscTour_apply, mrscAmbientGraph_tgt, ← htgt_pt]; exact ht_lam
  have hboth : 0 < mrscEin r s c lam (v, i) ∧ 0 < mrscSin r s c lam (v, i) := by
    rcases SEDir.eq_south_or_eq_east (boundarySeq lam j₀) with hS | hE
    · exact ⟨h.mrscEin_eq _ ▸ (mrscEin_pos_iff hr hs).mpr
        ⟨j₀, ht_μ, SEDir.ne_south_iff.mp (hS ▸ hj₀_ne.symm)⟩,
        (mrscSin_pos_iff hr hs).mpr ⟨j₀, ht_lam, hS⟩⟩
    · exact ⟨(mrscEin_pos_iff hr hs).mpr ⟨j₀, ht_lam, hE⟩,
        h.mrscSin_eq _ ▸ (mrscSin_pos_iff hr hs).mpr
          ⟨j₀, ht_μ, SEDir.ne_east_iff.mp (hE ▸ hj₀_ne.symm)⟩⟩
  have hv_ge : (k : ℤ) ≤ v := not_lt.mp fun hv_lt ↦ by
    rcases le_or_gt v ((k : ℤ) - r) with hv_le | hv_gt
    · exact (mrscEin_rskDiagram_eq_zero_of_le_sub hr hs c k hv_le i ▸ hboth.1).false
    · exact (mrscSin_rskDiagram_eq_zero_of_gt_sub_of_lt hr hs c ⟨s * k₁, by rw [hk]; ring⟩
        hv_gt hv_lt i ▸ hboth.2).false
  obtain ⟨jS_lam, hjS_lam⟩ := (mrscSin_pos_iff hr hs).mp hboth.2
  obtain ⟨⟨q, hq⟩, hmod_y, _⟩ := (mem_south_arrival_iff_of_gt_sub_bound hr hs
    (topRight_weight_le_of_le_rskDiagram hr hs le_rfl) (by omega)).mp hjS_lam
  let y₀ := q.toNat
  have hy₀_z : (y₀ : ℤ) = q := Int.toNat_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℤ) k])
  have hv_eq : v = (r : ℤ) * y₀ := by rw [hq, hy₀_z]
  have hdiv : v / (r : ℤ) = y₀ := by rw [hv_eq, mul_comm, Int.mul_ediv_cancel _ (by positivity)]
  have hy₀_ge : s * k₁ ≤ y₀ := by
    have : (r : ℤ) * ((s * k₁ : ℕ) : ℤ) ≤ (r : ℤ) * y₀ := by
      linarith [show (k : ℤ) = (r : ℤ) * ((s * k₁ : ℕ) : ℤ) by rw [hk]; push_cast; ring]
    exact_mod_cast le_of_mul_le_mul_left this (by positivity)
  have hlam_iff : ∀ j : ℤ, IsMrscArrival r s c lam (v, i) .south j ↔ j = -(y₀ : ℤ) := fun _ ↦
    (mem_south_arrival_iff_of_gt_sub_bound hr hs
      (topRight_weight_le_of_le_rskDiagram hr hs le_rfl) (by omega)).trans
      ⟨fun hh ↦ by simpa [hdiv] using hh.2.2, fun hj ↦ ⟨⟨q, hq⟩, hmod_y, by simpa [hdiv]⟩⟩
  by_contra hcol_le; push Not at hcol_le
  have hs_μ := (isBoundarySouthStep_def μ 0 y₀).mpr (Or.inl ⟨rfl, hcol_le.trans hy₀_ge⟩)
  have hS_μ_y₀ : IsMrscArrival r s c μ (v, i) .south (-(y₀ : ℤ)) :=
    isMrscArrival_south_iff.mpr ⟨0, y₀, hs_μ, Prod.ext (by simp [mrscVertexMap_apply, hv_eq])
      (by simpa [mrscVertexMap_apply, hdiv] using hmod_y), by simp⟩
  have hSin_μ : mrscSin r s c μ (v, i) = 1 :=
    (h.mrscSin_eq (v, i)).trans ((mrscSin_def r s c lam (v, i)).trans
      (natCard_eq_one_of_unique (-(y₀ : ℤ)) hlam_iff))
  have _ := finite_arrival_dir hr hs μ (v, i) .south
  rcases SEDir.eq_south_or_eq_east (boundarySeq lam j₀) with hS | hE
  · exact hj₀_ne (hS.trans (((hlam_iff j₀).mp ⟨ht_lam, hS⟩) ▸ hS_μ_y₀.2).symm)
  · have hμS : boundarySeq μ j₀ = .south := SEDir.ne_east_iff.mp (hE ▸ hj₀_ne.symm)
    have hj₀_eq := eq_of_natCard_eq_one ((mrscSin_def r s c μ (v, i)).symm.trans hSin_μ)
      ⟨ht_μ, hμS⟩ hS_μ_y₀
    have hd_lam : boundarySeq lam (-(y₀ : ℤ)) = .south := ((hlam_iff (-(y₀ : ℤ))).mpr rfl).2
    rw [hj₀_eq, hd_lam] at hE; cases hE
/-- For `0 < r`, `0 < s`, `k = r * s * k₁`, and `c ∣ k₁`,
`SameMrscGraph r s c μ (rskDiagram r s k)` implies `μ = rskDiagram r s k`. -/
theorem eq_rskDiagram_of_sameMrscGraph {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) {μ : YoungDiagram}
    (h : SameMrscGraph r s c μ (rskDiagram r s k)) : μ = rskDiagram r s k := by
  set lam := rskDiagram r s k; by_contra hne
  have hcol_gt := colLen_zero_gt_of_sameMrscGraph_ne hr hs hk h hne
  have _ := finite_tgt_mrscAmbientGraph hr hs lam ((k : ℤ), (0 : ZMod c))
  have _ := finite_tgt_mrscAmbientGraph hr hs μ ((k : ℤ), (0 : ZMod c))
  have _ : Finite {p : ℕ × ℕ // mrscVertexMap r s c p = ((k : ℤ), 0)} :=
    Finite.of_equiv _ (rskTgtEquiv hr hs c k)
  have hcard_eq : Nat.card {e : BoundaryEdge μ //
      (mrscAmbientGraph r s c μ).tgt e = ((k : ℤ), 0)} =
      Nat.card {p : ℕ × ℕ // mrscVertexMap r s c p = ((k : ℤ), 0)} := by
    rw [← Nat.card_congr (rskTgtEquiv hr hs c k), card_tgt_eq_mrscEin_add_mrscSin hr hs,
      card_tgt_eq_mrscEin_add_mrscSin hr hs, h.mrscEin_eq, h.mrscSin_eq]
  have hp₀ : mrscVertexMap r s c (0, s * k₁) = ((k : ℤ), 0) := by
    obtain ⟨qk, hqk⟩ := hc_dvd; rw [mrscVertexMap_apply]
    exact Prod.ext (by rw [hk]; push_cast; ring)
      (by dsimp only; rw [hqk]; simp [mul_comm c qk, ← mul_assoc])
  obtain ⟨x₀, hx₀⟩ := ((Nat.bijective_iff_injective_and_card
    (tgtPtOfTgt r s c μ ((k : ℤ), 0))).mpr ⟨injective_tgtPtOfTgt, hcard_eq⟩).2 ⟨(0, s * k₁), hp₀⟩
  have hpt₀ : x₀.1.tgtPt = (0, s * k₁) := Subtype.mk.inj hx₀
  cases he : x₀.1 with
  | east _ _ _ => rw [he] at hpt₀; simp at hpt₀
  | south x' y' hs_step =>
    rw [he] at hpt₀; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpt₀
    have := isBoundarySouthStep_iff.mp hs_step
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hcol_gt); omega

/-! ### 4. Multigraph successors and bijection with $<'_{r,s,c}$-successors -/

private theorem mrscSin_pos_of_south {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    {lam : YoungDiagram} {x y : ℕ} (hS : IsBoundarySouthStep lam x y) :
    0 < mrscSin r s c lam (mrscVertexMap r s c (x, y)) :=
  (mrscSin_pos_iff hr hs).mpr ⟨(x : ℤ) - y, isMrscArrival_south_iff.mpr ⟨x, y, hS, rfl, rfl⟩⟩
/-- Every addable corner `p` of `lam` (`0 < r`, `0 < s`) gives `0 < mrscSin` at its image. -/
theorem mrscSin_pos_of_isAddableCorner {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    {lam : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddableCorner lam p) :
    0 < mrscSin r s c lam (mrscVertexMap r s c p) :=
  mrscSin_pos_of_south hr hs c (isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp).1
private theorem minAddableWeight_le_of_south (r s : ℕ) {lam : YoungDiagram} :
    ∀ y x : ℕ, IsBoundarySouthStep lam x y → minAddableWeight r s lam ≤ s * x + r * y
  | 0, x, hS => minAddableWeight_le r s
      ((isAddableCorner_def lam (x, 0)).mpr ⟨isBoundarySouthStep_iff.mp hS, Or.inl rfl⟩)
  | y + 1, x, hS => by
    have hx := isBoundarySouthStep_iff.mp hS
    rcases eq_or_lt_of_le (hx ▸ lam.rowLen_anti y (y + 1) (Nat.le_succ y)) with heq | hlt
    · exact (minAddableWeight_le_of_south r s y x
        (isBoundarySouthStep_iff.mpr heq)).trans (by nlinarith)
    · exact minAddableWeight_le r s ((isAddableCorner_def lam (x, y + 1)).mpr ⟨hx, Or.inr hlt⟩)
/-- Every vertex `u` with `0 < mrscSin r s c lam u` (`0 < r`, `0 < s`) has
`minAddableWeight r s lam ≤ u.1`. -/
theorem minAddableWeight_le_of_mrscSin_pos {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : 0 < mrscSin r s c lam u) :
    (minAddableWeight r s lam : ℤ) ≤ u.1 := by
  obtain ⟨j, hj⟩ := (mrscSin_pos_iff hr hs).mp hu
  obtain ⟨x, y, hS, rfl, -⟩ := isMrscArrival_south_iff.mp hj
  dsimp only [mrscVertexMap_apply]; exact_mod_cast minAddableWeight_le_of_south r s y x hS
/-- A vertex `u` with `0 < mrscSin r s c lam u` (`0 < r`, `0 < s`) has minimal `u.1` iff
`u.1 = minAddableWeight r s lam`. -/
theorem isMin_mrscSin_pos_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram}
    {u : ℤ × ZMod c} (hu : 0 < mrscSin r s c lam u) :
    (∀ w, 0 < mrscSin r s c lam w → u.1 ≤ w.1) ↔ u.1 = (minAddableWeight r s lam : ℤ) := by
  refine ⟨fun hmin ↦ le_antisymm ?_ (minAddableWeight_le_of_mrscSin_pos hr hs hu),
    fun heq w hw ↦ heq ▸ minAddableWeight_le_of_mrscSin_pos hr hs hw⟩
  obtain ⟨p, hp, hwt⟩ := exists_isAddableCorner_minAddableWeight r s lam
  refine (hmin (mrscVertexMap r s c p) (mrscSin_pos_of_isAddableCorner hr hs c hp)).trans_eq ?_
  dsimp only [mrscVertexMap_apply]; exact_mod_cast hwt
/-- At any vertex `u` with `u.1 ≤ w.1` for all `0 < mrscSin w` (`0 < r`, `0 < s`),
`mrscEin r s c lam u = 0` and `mrscSout r s c lam u = 0`. -/
theorem mrscEin_eq_zero_and_mrscSout_eq_zero_of_isMin_mrscSin_pos {r s c : ℕ} (hr : 0 < r)
    (hs : 0 < s) {lam : YoungDiagram} {u : ℤ × ZMod c}
    (hmin : ∀ w, 0 < mrscSin r s c lam w → u.1 ≤ w.1) :
    mrscEin r s c lam u = 0 ∧ mrscSout r s c lam u = 0 := by
  refine ⟨Nat.eq_zero_of_not_pos fun hEp ↦ ?_, Nat.eq_zero_of_not_pos fun hSp ↦ ?_⟩
  · obtain ⟨j, hj⟩ := (mrscEin_pos_iff hr hs).mp hEp
    obtain ⟨x, y, hE, rfl, -⟩ := isMrscArrival_east_iff.mp hj
    have hy := isBoundaryEastStep_iff.mp hE
    have hrow_le : lam.rowLen y ≤ x := not_lt.mp fun hlt ↦ by
      have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt); omega
    have hle := hmin _ (mrscSin_pos_of_south (x := lam.rowLen y) (y := y) hr hs c
      (isBoundarySouthStep_iff.mpr rfl))
    dsimp only [mrscVertexMap_apply] at hle; push_cast at hle
    nlinarith [show (lam.rowLen y : ℤ) ≤ x by exact_mod_cast hrow_le]
  · rw [← mrscSin_sub_south r s c lam u.1 u.2] at hSp
    have := hmin (u.1 - r, u.2 + 1) hSp; dsimp only at this; omega
/-- If `0 < r`, `0 < s`, and `u` has `0 < mrscSin` with minimal `u.1`, then `0 < mrscEout u`. -/
theorem mrscEout_pos_of_isMin_mrscSin_pos {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : 0 < mrscSin r s c lam u)
    (hmin : ∀ w, 0 < mrscSin r s c lam w → u.1 ≤ w.1) : 0 < mrscEout r s c lam u := by
  obtain ⟨hE0, hS0⟩ := mrscEin_eq_zero_and_mrscSout_eq_zero_of_isMin_mrscSin_pos hr hs hmin
  have := mrscEin_add_mrscSin_eq_mrscEout_add_mrscSout hr hs c lam u; omega
/-- Predicate for `(Ein', Sin')` to be the multigraph successor of `(Ein, Sin)` at `u`. -/
def IsAbstractMrscSuccAt (r s c : ℕ) (Ein Sin Ein' Sin' : ℤ × ZMod c → ℕ)
    (u : ℤ × ZMod c) : Prop :=
  0 < Sin u ∧ (∀ w, 0 < Sin w → u.1 ≤ w.1) ∧
    (∀ w, Ein' w + (if w = (u.1 + s, u.2 + 1) then 1 else 0) =
      Ein w + (if w = (u.1 + r + s, u.2) then 1 else 0)) ∧
    ∀ w, Sin' w + (if w = u then 1 else 0) = Sin w + (if w = (u.1 + s, u.2 + 1) then 1 else 0)
/-- Unfolding characterization of `IsAbstractMrscSuccAt`. -/
theorem isAbstractMrscSuccAt_def (r s c : ℕ) (Ein Sin Ein' Sin' : ℤ × ZMod c → ℕ)
    (u : ℤ × ZMod c) : IsAbstractMrscSuccAt r s c Ein Sin Ein' Sin' u ↔
      0 < Sin u ∧ (∀ w, 0 < Sin w → u.1 ≤ w.1) ∧
        (∀ w, Ein' w + (if w = (u.1 + s, u.2 + 1) then 1 else 0) =
          Ein w + (if w = (u.1 + r + s, u.2) then 1 else 0)) ∧
        ∀ w, Sin' w + (if w = u then 1 else 0) =
          Sin w + (if w = (u.1 + s, u.2 + 1) then 1 else 0) := Iff.rfl
/-- Multigraph successor relation stating $M_{r,s,c}(\lambda')$ updates $M_{r,s,c}(\lambda)$
at `u`. -/
def IsMrscGraphSuccAt (r s c : ℕ) (lam lam' : YoungDiagram) (u : ℤ × ZMod c) : Prop :=
  IsAbstractMrscSuccAt r s c (mrscEin r s c lam) (mrscSin r s c lam)
    (mrscEin r s c lam') (mrscSin r s c lam') u
/-- Unfolding characterization of `IsMrscGraphSuccAt`. -/
theorem isMrscGraphSuccAt_def (r s c : ℕ) (lam lam' : YoungDiagram) (u : ℤ × ZMod c) :
    IsMrscGraphSuccAt r s c lam lam' u ↔ IsAbstractMrscSuccAt r s c (mrscEin r s c lam)
      (mrscSin r s c lam) (mrscEin r s c lam') (mrscSin r s c lam') u := Iff.rfl
/-- Multigraph successor relation between $M_{r,s,c}(\lambda)$ and $M_{r,s,c}(\lambda')$. -/
def IsMrscGraphSucc (r s c : ℕ) (lam lam' : YoungDiagram) : Prop :=
  ∃ u, IsMrscGraphSuccAt r s c lam lam' u
/-- Unfolding characterization of `IsMrscGraphSucc`. -/
theorem isMrscGraphSucc_def (r s c : ℕ) (lam lam' : YoungDiagram) :
    IsMrscGraphSucc r s c lam lam' ↔ ∃ u, IsMrscGraphSuccAt r s c lam lam' u := Iff.rfl
/-- Strict partial order $M_{r,s,c}(\lambda) <_{r,s,c} M_{r,s,c}(\lambda')$ on multigraphs. -/
def MrscGraphLt (r s c : ℕ) : YoungDiagram → YoungDiagram → Prop :=
  Relation.TransGen (IsMrscGraphSucc r s c)
/-- Unfolding characterization of `MrscGraphLt`. -/
theorem mrscGraphLt_def (r s c : ℕ) (lam lam' : YoungDiagram) :
    MrscGraphLt r s c lam lam' ↔ Relation.TransGen (IsMrscGraphSucc r s c) lam lam' := Iff.rfl
/-- If `IsMrscGraphSuccAt r s c lam lam' u` (`0 < r`, `0 < s`), `mrscEin` and `mrscSout` vanish at
`u` in `lam`. -/
theorem IsMrscGraphSuccAt.mrscEin_eq_zero_and_mrscSout_eq_zero {r s c : ℕ} (hr : 0 < r)
    (hs : 0 < s) {lam lam' : YoungDiagram} {u : ℤ × ZMod c}
    (h : IsMrscGraphSuccAt r s c lam lam' u) :
    mrscEin r s c lam u = 0 ∧ mrscSout r s c lam u = 0 :=
  mrscEin_eq_zero_and_mrscSout_eq_zero_of_isMin_mrscSin_pos hr hs h.2.1
/-- Partition successor $\lambda' >'_{r,s,c} \lambda$ at $<_{r,s,c}$-minimal corner `p`. -/
def IsRscSuccAt (r s c : ℕ) (lam lam' : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  ∃ hp : IsAddableCorner lam p,
    (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ∧ lam' = addCorner lam p hp
/-- Unfolding characterization of `IsRscSuccAt`. -/
theorem isRscSuccAt_def (r s c : ℕ) (lam lam' : YoungDiagram) (p : ℕ × ℕ) :
    IsRscSuccAt r s c lam lam' p ↔ ∃ hp : IsAddableCorner lam p,
      (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ∧ lam' = addCorner lam p hp := Iff.rfl
/-- Equivalence between `IsRscSucc` and existence of a corner witnessing `IsRscSuccAt`. -/
@[simp, grind =] theorem isRscSucc_iff_exists_isRscSuccAt {r s c : ℕ} {lam lam' : YoungDiagram} :
    IsRscSucc r s c lam lam' ↔ ∃ p, IsRscSuccAt r s c lam lam' p := Iff.rfl
private theorem mrscTour_addCorner_at {r s c : ℕ} {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) :
    let j₀ := (p.1 : ℤ) - p.2; let u := mrscVertexMap r s c p
    (IsMrscArrival r s c lam u .south j₀ ∧
      IsMrscArrival r s c lam (u.1 + s, u.2 + 1) .east (j₀ + 1)) ∧
    (IsMrscArrival r s c (addCorner lam p hp) (u.1 + r + s, u.2) .east j₀ ∧
      IsMrscArrival r s c (addCorner lam p hp) (u.1 + s, u.2 + 1) .south (j₀ + 1)) := by
  obtain ⟨hS, hE⟩ := isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp
  have hE' : IsBoundaryEastStep (addCorner lam p hp) p.1 (p.2 + 1) := by
    rw [isBoundaryEastStep_iff, colLen_addCorner, ite_eq_left rfl, ← isBoundaryEastStep_iff.mp hE]
  have hS' : IsBoundarySouthStep (addCorner lam p hp) (p.1 + 1) p.2 := by
    rw [isBoundarySouthStep_iff, rowLen_addCorner, ite_eq_left rfl,
      ← isBoundarySouthStep_iff.mp hS]
  have hv0' : mrscVertexMap r s c (p.1 + 1, p.2 + 1) =
      ((mrscVertexMap r s c p).1 + r + s, (mrscVertexMap r s c p).2) := by
    ext <;> simp only [mrscVertexMap_apply] <;> push_cast <;> ring
  have hv1 : mrscVertexMap r s c (p.1 + 1, p.2) =
      ((mrscVertexMap r s c p).1 + s, (mrscVertexMap r s c p).2 + 1) := by
    ext <;> simp only [mrscVertexMap_apply] <;> push_cast <;> ring
  exact ⟨⟨isMrscArrival_south_iff.mpr ⟨p.1, p.2, hS, rfl, rfl⟩,
      isMrscArrival_east_iff.mpr ⟨p.1, p.2, hE, hv1, rfl⟩⟩,
    ⟨isMrscArrival_east_iff.mpr ⟨p.1, p.2 + 1, hE', hv0', by push_cast; ring⟩,
      isMrscArrival_south_iff.mpr ⟨p.1 + 1, p.2, hS', hv1, by push_cast; ring⟩⟩⟩
private theorem mrscTour_addCorner_ne {r s c : ℕ} {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) {w : ℤ × ZMod c} {d : SEDir} {j : ℤ}
    (hj₀ : j ≠ (p.1 : ℤ) - p.2) (hj₁ : j ≠ (p.1 : ℤ) - p.2 + 1) :
    IsMrscArrival r s c (addCorner lam p hp) w d j ↔ IsMrscArrival r s c lam w d j := by
  obtain ⟨hS₀, hE₀⟩ := isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp
  have hj_idx := boundaryEdgeIndex_boundaryTour lam j
  suffices (boundaryTour (addCorner lam p hp) j).tgtPt = (boundaryTour lam j).tgtPt ∧
      (boundaryTour (addCorner lam p hp) j).dir = (boundaryTour lam j).dir by
    simp only [IsMrscArrival, mrscTour_apply, mrscAmbientGraph_tgt, mrscAmbientGraph_dir,
      this.1, this.2]
  cases he : boundaryTour lam j with
  | south x y hS =>
    rw [he, boundaryEdgeIndex_south] at hj_idx
    have hy_ne : p.2 ≠ y := fun hpy ↦ hj₀ <| by
      rw [← hj_idx, isBoundarySouthStep_iff.mp hS, ← hpy, ← isBoundarySouthStep_iff.mp hS₀]
    have hS' : IsBoundarySouthStep (addCorner lam p hp) x y := isBoundarySouthStep_iff.mpr <| by
      rw [rowLen_addCorner, ite_eq_right hy_ne]; exact isBoundarySouthStep_iff.mp hS
    rw [← show boundaryEdgeIndex (.south x y hS') = j from hj_idx, boundaryTour_boundaryEdgeIndex]
    exact ⟨rfl, rfl⟩
  | east x y hE =>
    rw [he, boundaryEdgeIndex_east] at hj_idx
    have hx_ne : p.1 ≠ x := fun hpx ↦ hj₁ <| by
      rw [← hj_idx, isBoundaryEastStep_iff.mp hE, ← hpx, ← isBoundaryEastStep_iff.mp hE₀]; ring
    have hE' : IsBoundaryEastStep (addCorner lam p hp) x y := isBoundaryEastStep_iff.mpr <| by
      rw [colLen_addCorner, ite_eq_right hx_ne]; exact isBoundaryEastStep_iff.mp hE
    rw [← show boundaryEdgeIndex (.east x y hE') = j by rw [boundaryEdgeIndex_east, hj_idx],
      boundaryTour_boundaryEdgeIndex]; exact ⟨rfl, rfl⟩
/-- Exact update of $\mathrm{Ein}(w)$ upon adding an addable corner `p` to `lam`. -/
theorem mrscEin_addCorner {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram}
    {p : ℕ × ℕ} (hp : IsAddableCorner lam p) (w : ℤ × ZMod c) :
    mrscEin r s c (addCorner lam p hp) w +
        (if w = ((mrscVertexMap r s c p).1 + s, (mrscVertexMap r s c p).2 + 1) then 1 else 0) =
      mrscEin r s c lam w +
        (if w = ((mrscVertexMap r s c p).1 + r + s, (mrscVertexMap r s c p).2)
          then 1 else 0) := by
  classical
  have _ := finite_arrival_dir hr hs lam w .east
  have _ := finite_arrival_dir hr hs (addCorner lam p hp) w .east
  obtain ⟨⟨⟨_, hd0⟩, ⟨ht1, hd1⟩⟩, ⟨⟨ht0', hd0'⟩, ⟨_, hd1'⟩⟩⟩ :=
    mrscTour_addCorner_at (r := r) (s := s) (c := c) hp
  rw [mrscEin_def, mrscEin_def]
  exact natCard_update_two (by omega) (fun _ h0 h1 ↦ mrscTour_addCorner_ne hp h0 h1)
    (fun h ↦ by have hd := h.2; rw [hd0] at hd; cases hd)
    ⟨fun h ↦ h.1.symm.trans ht0', fun h ↦ ⟨ht0'.trans h.symm, hd0'⟩⟩
    (fun h ↦ by have hd := h.2; rw [hd1'] at hd; cases hd)
    ⟨fun h ↦ h.1.symm.trans ht1, fun h ↦ ⟨ht1.trans h.symm, hd1⟩⟩
/-- Exact update of $\mathrm{Sin}(w)$ upon adding an addable corner `p` to `lam`. -/
theorem mrscSin_addCorner {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) {lam : YoungDiagram}
    {p : ℕ × ℕ} (hp : IsAddableCorner lam p) (w : ℤ × ZMod c) :
    mrscSin r s c (addCorner lam p hp) w + (if w = mrscVertexMap r s c p then 1 else 0) =
      mrscSin r s c lam w +
        (if w = ((mrscVertexMap r s c p).1 + s, (mrscVertexMap r s c p).2 + 1)
          then 1 else 0) := by
  classical
  have _ := finite_arrival_dir hr hs lam w .south
  have _ := finite_arrival_dir hr hs (addCorner lam p hp) w .south
  obtain ⟨⟨⟨ht0, hd0⟩, ⟨_, hd1⟩⟩, ⟨⟨_, hd0'⟩, ⟨ht1', hd1'⟩⟩⟩ :=
    mrscTour_addCorner_at (r := r) (s := s) (c := c) hp
  rw [mrscSin_def, mrscSin_def]
  exact natCard_update_two (by omega) (fun _ h1 h0 ↦ mrscTour_addCorner_ne hp h0 h1)
    (fun h ↦ by have hd := h.2; rw [hd1] at hd; cases hd)
    ⟨fun h ↦ h.1.symm.trans ht1', fun h ↦ ⟨ht1'.trans h.symm, hd1'⟩⟩
    (fun h ↦ by have hd := h.2; rw [hd0'] at hd; cases hd)
    ⟨fun h ↦ h.1.symm.trans ht0, fun h ↦ ⟨ht0.trans h.symm, hd0⟩⟩
/-- Adding a $<_{r,s,c}$-minimal addable corner `p` induces `IsMrscGraphSuccAt` at its image. -/
theorem IsRscSuccAt.isMrscGraphSuccAt {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam lam' : YoungDiagram} {p : ℕ × ℕ} (h : IsRscSuccAt r s c lam lam' p) :
    IsMrscGraphSuccAt r s c lam lam' (mrscVertexMap r s c p) := by
  obtain ⟨hp, hmin_pt, rfl⟩ := h
  have hwt := ((forall_not_rscPointLt_iff_minAddableWeight hp).mp hmin_pt).1
  have hSp := mrscSin_pos_of_isAddableCorner hr hs c hp
  have hu1 : (mrscVertexMap r s c p).1 = (minAddableWeight r s lam : ℤ) := by
    dsimp only [mrscVertexMap_apply]; exact_mod_cast hwt
  exact ⟨hSp, (isMin_mrscSin_pos_iff hr hs hSp).mpr hu1, mrscEin_addCorner hr hs hp,
    mrscSin_addCorner hr hs hp⟩
/-- Every partition successor $\lambda' >'_{r,s,c} \lambda$ induces `IsMrscGraphSucc`. -/
theorem IsRscSucc.isMrscGraphSucc {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam lam' : YoungDiagram} (h : IsRscSucc r s c lam lam') : IsMrscGraphSucc r s c lam lam' :=
  let ⟨p, hp⟩ := isRscSucc_iff_exists_isRscSuccAt.mp h
  ⟨mrscVertexMap r s c p, hp.isMrscGraphSuccAt hr hs⟩
/-- If $\lambda <_{r,s,c} \mu$ (`0 < r`, `0 < s`), then `MrscGraphLt r s c lam μ`. -/
theorem RscLt.mrscGraphLt {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) {lam μ : YoungDiagram}
    (h : RscLt r s c lam μ) : MrscGraphLt r s c lam μ := by
  induction h with
  | single hs_step => exact Relation.TransGen.single (hs_step.isMrscGraphSucc hr hs)
  | tail _ hs_step ih => exact ih.tail (hs_step.isMrscGraphSucc hr hs)
private theorem eq_of_isAbstractMrscSuccAt_same_out {r s c : ℕ} (hs : 0 < s)
    {Ein Sin Ein' Sin' : ℤ × ZMod c → ℕ} {u₁ u₂ : ℤ × ZMod c}
    (h₁ : IsAbstractMrscSuccAt r s c Ein Sin Ein' Sin' u₁)
    (h₂ : IsAbstractMrscSuccAt r s c Ein Sin Ein' Sin' u₂) : u₁ = u₂ := by
  have hle : u₁.1 ≤ u₂.1 := h₁.2.1 u₂ h₂.1
  have hne1 : u₁ ≠ (u₁.1 + s, u₁.2 + 1) := fun heq ↦ by
    have := congrArg Prod.fst heq; dsimp only at this; omega
  have hne2 : u₁ ≠ (u₂.1 + s, u₂.2 + 1) := fun heq ↦ by
    have := congrArg Prod.fst heq; dsimp only at this; omega
  have eq1 := h₁.2.2.2 u₁; rw [ite_eq_left rfl, ite_eq_right hne1] at eq1
  have eq2 := h₂.2.2.2 u₁; rw [ite_eq_right hne2] at eq2
  by_contra hne; rw [ite_eq_right hne] at eq2; omega
private theorem isAddableCorner_of_south_of_isMin {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hmin : ∀ w, 0 < mrscSin r s c lam w → u.1 ≤ w.1)
    {x y : ℕ} (hS : IsBoundarySouthStep lam x y) (htgt : mrscVertexMap r s c (x, y) = u) :
    IsAddableCorner lam (x, y) := by
  rw [isAddableCorner_def]; refine ⟨isBoundarySouthStep_iff.mp hS, ?_⟩
  rcases y with _ | y'
  · exact Or.inl rfl
  · refine Or.inr (lt_of_le_of_ne (isBoundarySouthStep_iff.mp hS ▸
      lam.rowLen_anti y' (y' + 1) (Nat.le_succ y')) fun heq ↦ ?_)
    have hle := hmin _
      (mrscSin_pos_of_south (x := x) (y := y') hr hs c (isBoundarySouthStep_iff.mpr heq))
    dsimp only [mrscVertexMap_apply] at hle
    have hu1 : (s : ℤ) * x + (r : ℤ) * ((y' + 1 : ℕ) : ℤ) = u.1 := congrArg Prod.fst htgt
    push_cast at hu1; nlinarith
/-- If `0 < r`, `0 < s`, and `u` has `0 < mrscSin r s c lam u` with minimal `u.1`, there exists a
unique `lam'` with `IsRscSucc r s c lam lam'` and `IsMrscGraphSuccAt r s c lam lam' u`. -/
theorem existsUnique_isRscSucc_and_isMrscGraphSuccAt {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {u : ℤ × ZMod c} (hu : 0 < mrscSin r s c lam u)
    (hmin : ∀ w, 0 < mrscSin r s c lam w → u.1 ≤ w.1) :
    ∃! lam', IsRscSucc r s c lam lam' ∧ IsMrscGraphSuccAt r s c lam lam' u := by
  classical
  obtain ⟨jS, hjS⟩ := (mrscSin_pos_iff hr hs).mp hu
  obtain ⟨x, y, hS, htgtS, -⟩ := isMrscArrival_south_iff.mp hjS
  let S := (addableCorners lam).filter fun q ↦ mrscVertexMap r s c q = u
  have hS_ne : S.Nonempty := ⟨(x, y), Finset.mem_filter.mpr
    ⟨mem_addableCorners.mpr (isAddableCorner_of_south_of_isMin hr hs hmin hS htgtS), htgtS⟩⟩
  obtain ⟨p, hpS, hp_diag⟩ := S.exists_min_image (fun q ↦ (q.1 : ℤ) - q.2) hS_ne
  obtain ⟨hp_mem, hpu⟩ := Finset.mem_filter.mp hpS; have hp := mem_addableCorners.mp hp_mem
  have hp_min : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p := fun q hq hlt ↦ by
    rcases rscPointLt_iff_mrscVertexMap.mp hlt with h1 | ⟨heq, _⟩
    · have := hmin (mrscVertexMap r s c q) (mrscSin_pos_of_isAddableCorner hr hs c hq)
      rw [hpu] at h1; omega
    · have := hp_diag q (Finset.mem_filter.mpr ⟨mem_addableCorners.mpr hq, heq.trans hpu⟩); omega
  have hsucc_p : IsRscSuccAt r s c lam (addCorner lam p hp) p := ⟨hp, hp_min, rfl⟩
  refine ⟨addCorner lam p hp, ⟨⟨p, hsucc_p⟩, hpu ▸ hsucc_p.isMrscGraphSuccAt hr hs⟩, ?_⟩
  rintro lam' ⟨hs', hgraph'⟩; obtain ⟨p', hp'_at⟩ := isRscSucc_iff_exists_isRscSuccAt.mp hs'
  have hpu' : mrscVertexMap r s c p' = u :=
    eq_of_isAbstractMrscSuccAt_same_out hs (hp'_at.isMrscGraphSuccAt hr hs) hgraph'
  obtain ⟨hp', hp'_min, rfl⟩ := hp'_at; have hnl1 := hp_min p' hp'; have hnl2 := hp'_min p hp
  rw [rscPointLt_iff_mrscVertexMap, hpu', hpu] at hnl1 hnl2
  have hdiag_eq : (p.1 : ℤ) - p.2 = (p'.1 : ℤ) - p'.2 := by
    have : ¬ (p'.1 : ℤ) - p'.2 < (p.1 : ℤ) - p.2 := fun h ↦ hnl1 (Or.inr ⟨rfl, h⟩)
    have : ¬ (p.1 : ℤ) - p.2 < (p'.1 : ℤ) - p'.2 := fun h ↦ hnl2 (Or.inr ⟨rfl, h⟩)
    omega
  obtain rfl := IsAddableCorner.sub_injective hp hp' hdiag_eq; rfl
/-- Given an abstract multigraph successor `(Ein', Sin')` of $M_{r,s,c}(\lambda)$ changing at `u`,
there exists a unique $<'_{r,s,c}$-successor `lam'` realizing `(Ein', Sin')`. -/
theorem existsUnique_isRscSucc_of_isAbstractMrscSuccAt {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {Ein' Sin' : ℤ × ZMod c → ℕ} {u : ℤ × ZMod c}
    (habs : IsAbstractMrscSuccAt r s c (mrscEin r s c lam) (mrscSin r s c lam) Ein' Sin' u) :
    ∃! lam', IsRscSucc r s c lam lam' ∧
      ∀ w, mrscEin r s c lam' w = Ein' w ∧ mrscSin r s c lam' w = Sin' w := by
  obtain ⟨lam1, ⟨hsucc, hgraph⟩, huniq⟩ :=
    existsUnique_isRscSucc_and_isMrscGraphSuccAt hr hs habs.1 habs.2.1
  refine ⟨lam1, ⟨hsucc, fun w ↦
      ⟨Nat.add_right_cancel ((hgraph.2.2.1 w).trans (habs.2.2.1 w).symm),
        Nat.add_right_cancel ((hgraph.2.2.2 w).trans (habs.2.2.2 w).symm)⟩⟩,
    fun lam' ⟨hs', heq'⟩ ↦ huniq lam' ⟨hs', habs.1, habs.2.1,
      fun w ↦ by rw [(heq' w).1]; exact habs.2.2.1 w,
      fun w ↦ by rw [(heq' w).2]; exact habs.2.2.2 w⟩⟩
/-- If `IsRscSucc r s c lam₁ lam₁'` and `SameMrscGraph r s c lam₁ lam₂` (`0 < r`, `0 < s`),
there exists a unique `lam₂'` with `IsRscSucc r s c lam₂ lam₂'` and
`SameMrscGraph r s c lam₁' lam₂'`. -/
theorem existsUnique_isRscSucc_and_sameMrscGraph {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam₁ lam₁' lam₂ : YoungDiagram} (hsucc₁ : IsRscSucc r s c lam₁ lam₁')
    (hsame : SameMrscGraph r s c lam₁ lam₂) :
    ∃! lam₂', IsRscSucc r s c lam₂ lam₂' ∧ SameMrscGraph r s c lam₁' lam₂' := by
  obtain ⟨u, hu⟩ := hsucc₁.isMrscGraphSucc hr hs
  have habs₂ : IsAbstractMrscSuccAt r s c (mrscEin r s c lam₂) (mrscSin r s c lam₂)
      (mrscEin r s c lam₁') (mrscSin r s c lam₁') u :=
    ⟨hsame.mrscSin_eq u ▸ hu.1, fun w hw ↦ hu.2.1 w (hsame.mrscSin_eq w ▸ hw),
      fun w ↦ hsame.mrscEin_eq w ▸ hu.2.2.1 w, fun w ↦ hsame.mrscSin_eq w ▸ hu.2.2.2 w⟩
  obtain ⟨lam₂', ⟨hs₂, heq₂⟩, huniq⟩ := existsUnique_isRscSucc_of_isAbstractMrscSuccAt hr hs habs₂
  refine ⟨lam₂', ⟨hs₂, (sameMrscGraph_iff_mrscEin_mrscSin hr hs).mpr
      fun w ↦ ⟨(heq₂ w).1.symm, (heq₂ w).2.symm⟩⟩,
    fun ν ⟨hsν, hsameν⟩ ↦ huniq ν
      ⟨hsν, fun w ↦ ⟨(hsameν.mrscEin_eq w).symm, (hsameν.mrscSin_eq w).symm⟩⟩⟩

/-! ### 5. Statistic determination via successor differences and area corollary -/

/-- If `f lam' - f lam` agrees across isomorphic $<'_{r,s,c}$-successor multigraph pairs (`0 < r`,
`0 < s`, `0 < c`), then `SameMrscGraph r s c μ₁ μ₂` implies `f μ₁ = f μ₂`. -/
theorem eq_of_sameMrscGraph_of_succ_diff {α : Type*} [AddCommGroup α] {r s c : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) {f : YoungDiagram → α}
    (hdiff : ∀ ⦃lam₁ lam₁' lam₂ lam₂' : YoungDiagram⦄,
      IsRscSucc r s c lam₁ lam₁' → IsRscSucc r s c lam₂ lam₂' →
      SameMrscGraph r s c lam₁ lam₂ → SameMrscGraph r s c lam₁' lam₂' →
      f lam₁' - f lam₁ = f lam₂' - f lam₂)
    {μ₁ μ₂ : YoungDiagram} (h : SameMrscGraph r s c μ₁ μ₂) : f μ₁ = f μ₂ := by
  obtain ⟨k₁, hc_dvd, _, hlt_top⟩ := exists_dvd_lt_rskDiagram hr hs hc μ₁
  set lam_top := rskDiagram r s (r * s * k₁)
  suffices ∀ n : ℕ, ∀ {ν₁ ν₂ : YoungDiagram}, ν₁ ≤ lam_top → lam_top.card - ν₁.card = n →
      SameMrscGraph r s c ν₁ ν₂ → f ν₁ = f ν₂ from this (lam_top.card - μ₁.card) hlt_top.le rfl h
  intro n; induction n with
  | zero =>
    intro ν₁ ν₂ hle h0 hsame
    obtain rfl : ν₁ = lam_top :=
      YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle (Nat.le_of_sub_eq_zero h0))
    rw [eq_rskDiagram_of_sameMrscGraph hr hs rfl hc_dvd hsame.symm]
  | succ n ih =>
    intro ν₁ ν₂ hle hsucc_card hsame
    have hlt₁ : ν₁ < lam_top := lt_of_le_of_ne hle fun heq ↦ by
      rw [heq, Nat.sub_self] at hsucc_card; cases hsucc_card
    obtain ⟨ν₁', hs₁⟩ := exists_isRscSucc r s c ν₁
    obtain ⟨ν₂', ⟨hs₂, hsame'⟩, -⟩ := existsUnique_isRscSucc_and_sameMrscGraph hr hs hs₁ hsame
    have hfeq := ih (le_rskDiagram_of_lt_of_isRscSucc hr hs hlt₁ hs₁)
      (by rw [hs₁.card_eq]; omega) hsame'
    calc f ν₁ = f ν₁' - (f ν₁' - f ν₁) := (sub_sub_cancel _ _).symm
      _ = f ν₂' - (f ν₂' - f ν₂) := by rw [hdiff hs₁ hs₂ hsame hsame', hfeq]
      _ = f ν₂ := sub_sub_cancel _ _
/-- If `f lam' - f lam` factors as `g M' M` of the incoming multiplicity pairs (`0 < r`, `0 < s`,
`0 < c`), then `SameMrscGraph r s c μ₁ μ₂` implies `f μ₁ = f μ₂`. -/
theorem eq_of_sameMrscGraph_of_succ_factor {α : Type*} [AddCommGroup α] {r s c : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) {f : YoungDiagram → α}
    (g : (ℤ × ZMod c → ℕ × ℕ) → (ℤ × ZMod c → ℕ × ℕ) → α)
    (hg : ∀ ⦃lam lam' : YoungDiagram⦄, IsRscSucc r s c lam lam' →
      f lam' - f lam = g (fun w ↦ (mrscEin r s c lam' w, mrscSin r s c lam' w))
        (fun w ↦ (mrscEin r s c lam w, mrscSin r s c lam w)))
    {μ₁ μ₂ : YoungDiagram} (h : SameMrscGraph r s c μ₁ μ₂) : f μ₁ = f μ₂ :=
  eq_of_sameMrscGraph_of_succ_diff hr hs hc (fun _ _ _ _ hs₁ hs₂ h₀ h₁ ↦ by
    rw [hg hs₁, hg hs₂]; congr 1 <;> funext w
    · exact Prod.ext (h₁.mrscEin_eq w) (h₁.mrscSin_eq w)
    · exact Prod.ext (h₀.mrscEin_eq w) (h₀.mrscSin_eq w)) h
/-- If `f lam' - f lam` factors as `g u M` of the changing vertex `u` and incoming multiplicities
`M` of `lam` (`0 < r`, `0 < s`, `0 < c`), `SameMrscGraph r s c μ₁ μ₂` implies `f μ₁ = f μ₂`. -/
theorem eq_of_sameMrscGraph_of_succAt_factor {α : Type*} [AddCommGroup α] {r s c : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) {f : YoungDiagram → α}
    (g : ℤ × ZMod c → (ℤ × ZMod c → ℕ × ℕ) → α)
    (hg : ∀ ⦃lam lam' : YoungDiagram⦄ ⦃p : ℕ × ℕ⦄, IsRscSuccAt r s c lam lam' p →
      f lam' - f lam = g (mrscVertexMap r s c p)
        (fun w ↦ (mrscEin r s c lam w, mrscSin r s c lam w)))
    {μ₁ μ₂ : YoungDiagram} (h : SameMrscGraph r s c μ₁ μ₂) : f μ₁ = f μ₂ :=
  eq_of_sameMrscGraph_of_succ_diff hr hs hc (fun _ _ _ _ hs₁ hs₂ h₀ h₁ ↦ by
    obtain ⟨p₁, hp₁⟩ := isRscSucc_iff_exists_isRscSuccAt.mp hs₁
    obtain ⟨p₂, hp₂⟩ := isRscSucc_iff_exists_isRscSuccAt.mp hs₂
    have hu₁ := hp₁.isMrscGraphSuccAt hr hs; have hu₂ := hp₂.isMrscGraphSuccAt hr hs
    have hueq : mrscVertexMap r s c p₁ = mrscVertexMap r s c p₂ :=
      eq_of_isAbstractMrscSuccAt_same_out hs hu₁
        ⟨(h₀.mrscSin_eq _).symm ▸ hu₂.1, fun w hw ↦ hu₂.2.1 w (h₀.mrscSin_eq w ▸ hw),
          fun w ↦ h₁.mrscEin_eq w ▸ h₀.mrscEin_eq w ▸ hu₂.2.2.1 w,
          fun w ↦ h₁.mrscSin_eq w ▸ h₀.mrscSin_eq w ▸ hu₂.2.2.2 w⟩
    rw [hg hp₁, hg hp₂, hueq]; congr 1; funext w
    exact Prod.ext (h₀.mrscEin_eq w) (h₀.mrscSin_eq w)) h
/-- For `0 < r`, `0 < s`, and `0 < c`, `SameMrscGraph r s c lam μ` implies `lam.card = μ.card`. -/
theorem SameMrscGraph.card_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) : lam.card = μ.card := by
  exact_mod_cast eq_of_sameMrscGraph_of_succ_factor hr hs hc (f := fun ν ↦ (ν.card : ℤ))
    (fun _ _ ↦ (1 : ℤ)) (fun ν ν' hs_succ ↦ by rw [hs_succ.card_eq]; push_cast; ring) h

end Papers.arxiv_2208_09310
