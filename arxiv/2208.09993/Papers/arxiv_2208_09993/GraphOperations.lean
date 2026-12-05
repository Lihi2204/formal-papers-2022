module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakander Hayat, Muhammad Arshad, Kinkar
   Chandra Das, "On the Sombor index of graphs with given connectivity and number of bridges",
   arXiv:2208.09993, https://arxiv.org/abs/2208.09993. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09993.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Auxiliary Graph Switching Operations and Sombor Index Decreases

Formalizes Section 3 (auxiliary switching operations and Lemmas 2–6) of Sakander Hayat,
Muhammad Arshad, and Kinkar Chandra Das, *On the Sombor index of graphs with given connectivity
and number of bridges* (`arXiv:2208.09993`):

- General finite edge-switching `switchEdges G D A` and local window comparison
  `somborIndex_switchEdges_lt_of_local`.
- The $\tau$-operation on trees (`tauSwitch`) and `somborIndex_tauSwitch_lt` (covering both
  $\mathrm{deg}_T(u_r) \ge 4$ and $\mathrm{deg}_T(u_r) = 3$).
- The $\alpha$-operation (`alphaSwitch`) and `somborIndex_alphaSwitch_lt`.
- The $\beta$-operation (`betaSwitch`) and `somborIndex_betaSwitch_lt`.
- The $\gamma$-operation (`gammaSwitch`) and `somborIndex_gammaSwitch_lt`.
- The $\delta$-operation (`deltaSwitch`) and `somborIndex_deltaSwitch_lt` (including $l = 1$).

## Main declarations

- `Papers.arxiv_2208_09993.switchEdges`,
  `Papers.arxiv_2208_09993.somborIndex_switchEdges_lt_of_local`
- `Papers.arxiv_2208_09993.tauSwitch`, `Papers.arxiv_2208_09993.somborIndex_tauSwitch_lt`
- `Papers.arxiv_2208_09993.alphaSwitch`, `Papers.arxiv_2208_09993.somborIndex_alphaSwitch_lt`
- `Papers.arxiv_2208_09993.betaSwitch`, `Papers.arxiv_2208_09993.somborIndex_betaSwitch_lt`
- `Papers.arxiv_2208_09993.gammaSwitch`, `Papers.arxiv_2208_09993.somborIndex_gammaSwitch_lt`
- `Papers.arxiv_2208_09993.deltaSwitch`, `Papers.arxiv_2208_09993.somborIndex_deltaSwitch_lt`

## Source correspondence

Compiled source `Sombor-index--R0.tex` (`arXiv:2208.09993`):
- Section 3: `tauSwitch`, `somborIndex_tauSwitch_lt`.
- Section 3: `alphaSwitch`, `somborIndex_alphaSwitch_lt`.
- Section 3: `betaSwitch`, `somborIndex_betaSwitch_lt`.
- Section 3: `gammaSwitch`, `somborIndex_gammaSwitch_lt`.
- Section 3: `deltaSwitch`, `somborIndex_deltaSwitch_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09993

open SimpleGraph

/-! ### 1. Real Square-Root Algebraic Inequalities -/

section SqrtInequalities

private lemma sqrt_pair_le {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Real.sqrt ((a₁ : ℝ) ^ 2 + (b₁ : ℝ) ^ 2) ≤ Real.sqrt ((a₂ : ℝ) ^ 2 + (b₂ : ℝ) ^ 2) := by
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ha) 2
  · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) 2

private lemma sqrt_pair_lt_left {a₁ a₂ : ℕ} (b : ℕ) (ha : a₁ < a₂) :
    Real.sqrt ((a₁ : ℝ) ^ 2 + (b : ℝ) ^ 2) < Real.sqrt ((a₂ : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have ha' : (a₁ : ℝ) < (a₂ : ℝ) := Nat.cast_lt.mpr ha
  have ha0 : (0 : ℝ) ≤ (a₁ : ℝ) := Nat.cast_nonneg a₁
  nlinarith

private lemma sqrt_sub_step_ge_three {d : ℕ} (hd : 3 ≤ d) :
    Real.sqrt (3 ^ 2 + 2 ^ 2) - Real.sqrt (2 ^ 2 + 2 ^ 2) ≤
      Real.sqrt ((d : ℝ) ^ 2 + 2 ^ 2) - Real.sqrt (((d - 1 : ℕ) : ℝ) ^ 2 + 2 ^ 2) := by
  rcases eq_or_lt_of_le hd with rfl | hd4
  · norm_num
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  rw [hcast]
  by_cases hd5 : d = 4
  · subst hd5
    norm_num only [Nat.cast_ofNat] at *
    have h20 : (447 / 100 : ℝ) < Real.sqrt ((4 : ℝ) ^ 2 + 2 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h13 : Real.sqrt (3 ^ 2 + 2 ^ 2) < 361 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h8 : (282 / 100 : ℝ) < Real.sqrt (2 ^ 2 + 2 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h3 : Real.sqrt (((4 : ℝ) - 1) ^ 2 + 2 ^ 2) < 361 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (show (5 : ℕ) ≤ d by omega)
  set c : ℝ := Real.sqrt (3 ^ 2 + 2 ^ 2) - Real.sqrt (2 ^ 2 + 2 ^ 2)
  have hc_pos : 0 < c := by
    have : Real.sqrt (2 ^ 2 + 2 ^ 2) < Real.sqrt (3 ^ 2 + 2 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc_lt : c < 4 / 5 := by
    have h13 : Real.sqrt (3 ^ 2 + 2 ^ 2) < 361 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h8 : (282 / 100 : ℝ) < Real.sqrt (2 ^ 2 + 2 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [c]
    linarith
  have hc_gt : (3 / 4 : ℝ) < c := by
    have h13 : (360 / 100 : ℝ) < Real.sqrt (3 ^ 2 + 2 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h8 : Real.sqrt (2 ^ 2 + 2 ^ 2) < 283 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [c]
    linarith
  have hsqrt_le_d : Real.sqrt (((d : ℝ) - 1) ^ 2 + 2 ^ 2) ≤ (d : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have htarget : c + Real.sqrt (((d : ℝ) - 1) ^ 2 + 2 ^ 2) ≤ Real.sqrt ((d : ℝ) ^ 2 + 2 ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h1 : (c + Real.sqrt (((d : ℝ) - 1) ^ 2 + 2 ^ 2)) ^ 2 =
        c ^ 2 + 2 * c * Real.sqrt (((d : ℝ) - 1) ^ 2 + 2 ^ 2) +
          (((d : ℝ) - 1) ^ 2 + 2 ^ 2) := by
      rw [add_sq, Real.sq_sqrt (by positivity)]
    rw [h1]
    nlinarith
  linarith

private lemma sqrt_thirteen_sub_eight_gt_eight_sub_five :
    Real.sqrt (2 ^ 2 + 2 ^ 2) - Real.sqrt (2 ^ 2 + 1 ^ 2) <
      Real.sqrt (3 ^ 2 + 2 ^ 2) - Real.sqrt (2 ^ 2 + 2 ^ 2) := by
  set s13 : ℝ := Real.sqrt (3 ^ 2 + 2 ^ 2)
  set s8 : ℝ := Real.sqrt (2 ^ 2 + 2 ^ 2)
  set s5 : ℝ := Real.sqrt (2 ^ 2 + 1 ^ 2)
  have h13 : (360 / 100 : ℝ) < s13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5 : (223 / 100 : ℝ) < s5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h8 : s8 < 283 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma alpha_sqrt_ineq :
    Real.sqrt (2 ^ 2 + 2 ^ 2) < 2 * Real.sqrt (3 ^ 2 + 2 ^ 2) := by
  set s13 : ℝ := Real.sqrt (3 ^ 2 + 2 ^ 2)
  set s8 : ℝ := Real.sqrt (2 ^ 2 + 2 ^ 2)
  have h13 : (360 / 100 : ℝ) < s13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h8 : s8 < 283 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma gamma_sqrt_ineq :
    Real.sqrt (2 ^ 2 + 2 ^ 2) < 2 * Real.sqrt (3 ^ 2 + 2 ^ 2) :=
  alpha_sqrt_ineq

end SqrtInequalities

/-! ### 2. General Finite Edge Switching -/

section SwitchEdges

variable {V : Type*}

/-- Edge-switching operation `G - D + A` deleting the edge set `D` and adding the edge set `A`. -/
def switchEdges (G : SimpleGraph V) (D A : Set (Sym2 V)) : SimpleGraph V :=
  (G.deleteEdges D) ⊔ fromEdgeSet A

/-- Definitional expansion of `switchEdges`. -/
theorem switchEdges_def (G : SimpleGraph V) (D A : Set (Sym2 V)) :
    switchEdges G D A = (G.deleteEdges D) ⊔ fromEdgeSet A := rfl

/-- Adjacency characterization for `switchEdges`. -/
@[simp, grind =]
theorem switchEdges_adj (G : SimpleGraph V) (D A : Set (Sym2 V)) (u v : V) :
    (switchEdges G D A).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ∉ D) ∨ (s(u, v) ∈ A ∧ u ≠ v) := by
  simp only [switchEdges_def, sup_adj, deleteEdges_adj, fromEdgeSet_adj]

/-- Local window comparison for `somborIndex`: if all edges outside local windows `KG` and `KG'`
coincide and have non-increasing endpoint degrees in `G'`, then a strict decrease on the local
window implies `G'.somborIndex < G.somborIndex`. -/
theorem somborIndex_switchEdges_lt_of_local [Fintype V] [DecidableEq V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (KG KG' : Finset (Sym2 V))
    (hKG : KG ⊆ G.edgeFinset) (hKG' : KG' ⊆ G'.edgeFinset)
    (hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG')
    (hdeg_out : ∀ u v, s(u, v) ∈ G.edgeFinset \ KG →
      G'.degree u ≤ G.degree u ∧ G'.degree v ≤ G.degree v)
    (hloc_lt :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e <
      ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e) :
    G'.somborIndex < G.somborIndex := by
  let wG : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩
  let wG' : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦
    Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
    fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩
  have hG_split : G.somborIndex = ∑ e ∈ KG, wG e + ∑ e ∈ G.edgeFinset \ KG, wG e := by
    change ∑ e ∈ G.edgeFinset, wG e = _
    rw [← Finset.sum_sdiff hKG, add_comm]
  have hG'_split : G'.somborIndex = ∑ e ∈ KG', wG' e + ∑ e ∈ G'.edgeFinset \ KG', wG' e := by
    change ∑ e ∈ G'.edgeFinset, wG' e = _
    rw [← Finset.sum_sdiff hKG', add_comm]
  have hout_le : ∑ e ∈ G'.edgeFinset \ KG', wG' e ≤ ∑ e ∈ G.edgeFinset \ KG, wG e := by
    rw [← hout_eq]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv⟩ := hdeg_out u v he
      exact sqrt_pair_le hu hv
  linarith

end SwitchEdges

/-! ### 3. Single-Pendant-Transfer Operation ($\tau$, $\beta$, $\delta$) -/

section SinglePendantTransfer

variable {V : Type*}

/-- Single-pendant-transfer switching `G - {u_r x_1} + {u_l x_1}` used in the $\tau$-, $\beta$-,
and $\delta$-operations. -/
def pendantTransferSwitch (G : SimpleGraph V) (u_r u_l x_1 : V) : SimpleGraph V :=
  switchEdges G {s(u_r, x_1)} {s(u_l, x_1)}

/-- Adjacency characterization of `pendantTransferSwitch`. -/
@[simp] theorem pendantTransferSwitch_adj (G : SimpleGraph V) (u_r u_l x_1 a b : V) :
    (pendantTransferSwitch G u_r u_l x_1).Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u_r, x_1)) ∨ (s(a, b) = s(u_l, x_1) ∧ a ≠ b) := by
  simp only [pendantTransferSwitch, switchEdges_adj, Set.mem_singleton_iff]

private lemma sym2_ne_of_ne_left {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) := by
  rw [ne_eq, Sym2.eq_iff]
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact hac h
  · exact had h

private lemma sym2_ne_of_ne_right {α : Type*} {a b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) :
    s(a, b) ≠ s(c, d) := by
  rw [Sym2.eq_swap]; exact sym2_ne_of_ne_left hbc hbd

private lemma sum_sombor_pair [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂) (a b c d : V)
    (he₁ : e₁ = s(a, b)) (he₂ : e₂ = s(c, d)) :
    ∑ e ∈ ({e₁, e₂} : Finset (Sym2 V)), Sym2.lift ⟨fun u v ↦
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
      fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
    Real.sqrt ((G.degree a : ℝ) ^ 2 + (G.degree b : ℝ) ^ 2) +
    Real.sqrt ((G.degree c : ℝ) ^ 2 + (G.degree d : ℝ) ^ 2) := by
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, he₁, he₂]
  simp only [Sym2.lift_mk]

/-- Degree formulas under `pendantTransferSwitch` when `u_r`, `u_l`, `x_1` are distinct,
`G.Adj u_r x_1`, and `¬ G.Adj u_l x_1`. -/
theorem pendantTransferSwitch_degrees [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_r u_l x_1 : V} [DecidableRel (pendantTransferSwitch G u_r u_l x_1).Adj]
    (h_ur_ul : u_r ≠ u_l) (h_ur_x1 : u_r ≠ x_1) (h_ul_x1 : u_l ≠ x_1)
    (hadj : G.Adj u_r x_1) (hnadj : ¬ G.Adj u_l x_1) :
    (pendantTransferSwitch G u_r u_l x_1).degree u_r = G.degree u_r - 1 ∧
    (pendantTransferSwitch G u_r u_l x_1).degree u_l = G.degree u_l + 1 ∧
    (pendantTransferSwitch G u_r u_l x_1).degree x_1 = G.degree x_1 ∧
    (∀ z, z ≠ u_r → z ≠ u_l → z ≠ x_1 →
      (pendantTransferSwitch G u_r u_l x_1).degree z = G.degree z) := by
  classical
  let G' := pendantTransferSwitch G u_r u_l x_1
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u_r, x_1)) ∨ (s(a, b) = s(u_l, x_1) ∧ a ≠ b) :=
    fun a b ↦ by simp only [G', pendantTransferSwitch, switchEdges_adj, Set.mem_singleton_iff]
  have h_ur : G'.neighborFinset u_r = (G.neighborFinset u_r).erase x_1 := by
    ext w
    rw [mem_neighborFinset, hadj'_iff]
    simp only [Finset.mem_erase, G.mem_neighborFinset, ne_eq]
    constructor
    · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
      · refine ⟨fun hwx ↦ hnot (by rw [hwx]), hw⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 h_ur_ul
        · exact absurd h1 h_ur_x1
    · rintro ⟨hwx, hw⟩
      refine Or.inl ⟨hw, ?_⟩
      rw [Sym2.eq_iff]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hwx h2
      · exact h_ur_x1 h1
  have h_ul : G'.neighborFinset u_l = insert x_1 (G.neighborFinset u_l) := by
    ext w
    rw [mem_neighborFinset, hadj'_iff]
    simp only [Finset.mem_insert, G.mem_neighborFinset, ne_eq]
    constructor
    · rintro (⟨hw, _⟩ | ⟨heq, _⟩)
      · exact Or.inr hw
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h2
        · exact absurd h1 h_ul_x1
    · rintro (rfl | hw)
      · exact Or.inr ⟨rfl, h_ul_x1⟩
      · refine Or.inl ⟨hw, ?_⟩
        rw [Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact h_ur_ul h1.symm
        · exact h_ul_x1 h1
  have h_x1 : G'.neighborFinset x_1 = insert u_l ((G.neighborFinset x_1).erase u_r) := by
    ext w
    rw [mem_neighborFinset, hadj'_iff]
    simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset, ne_eq]
    constructor
    · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
      · refine Or.inr ⟨fun hwur ↦ hnot (by rw [hwur, Sym2.eq_swap]), hw⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 h_ul_x1.symm
        · exact Or.inl h2
    · rintro (rfl | ⟨hwur, hw⟩)
      · exact Or.inr ⟨Sym2.eq_swap, h_ul_x1.symm⟩
      · refine Or.inl ⟨hw, ?_⟩
        rw [Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact h_ur_x1 h1.symm
        · exact hwur h2
  have h_other : ∀ z, z ≠ u_r → z ≠ u_l → z ≠ x_1 →
      G'.neighborFinset z = G.neighborFinset z := by
    intro z hzr hzl hzx
    ext w
    rw [mem_neighborFinset, hadj'_iff]
    simp only [G.mem_neighborFinset, ne_eq]
    constructor
    · rintro (⟨hw, _⟩ | ⟨heq, _⟩)
      · exact hw
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hzl
        · exact absurd h1 hzx
    · intro hw
      refine Or.inl ⟨hw, ?_⟩
      rw [Sym2.eq_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hzr h1
      · exact hzx h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, h_ur,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u_r x_1).mpr hadj)]
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, h_ul,
      Finset.card_insert_of_notMem (by rwa [G.mem_neighborFinset])]
  · rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, h_x1,
      Finset.card_insert_of_notMem,
      Finset.card_erase_of_mem ((G.mem_neighborFinset x_1 u_r).mpr hadj.symm)]
    · have hpos : 1 ≤ (G.neighborFinset x_1).card :=
        Finset.one_le_card.mpr ⟨u_r, (G.mem_neighborFinset x_1 u_r).mpr hadj.symm⟩
      omega
    · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
      exact fun _ h ↦ hnadj h.symm
  · intro z hzr hzl hzx
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      h_other z hzr hzl hzx]

/-- General Sombor index decrease for `pendantTransferSwitch G u_r u_l x_1` when `u_r` has
degree at least `3` and has a neighbor `u_next` of degree `2` (or `u_next = u_l_prev`), while `u_l`
is a leaf adjacent to `u_l_prev` of degree `2`. -/
theorem somborIndex_pendantTransferSwitch_lt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_r u_next u_l_prev u_l x_1 : V}
    [DecidableRel (pendantTransferSwitch G u_r u_l x_1).Adj]
    (h_adj_next : G.Adj u_r u_next) (h_adj_x1 : G.Adj u_r x_1) (h_adj_ul : G.Adj u_l_prev u_l)
    (h_deg_ur : 3 ≤ G.degree u_r) (h_deg_ul : G.degree u_l = 1)
    (h_deg_next : G.degree u_next = 2) (h_deg_ul_prev : G.degree u_l_prev = 2)
    (h_not_ul_x1 : ¬ G.Adj u_l x_1)
    (h_ur_ul : u_r ≠ u_l) (h_ur_x1 : u_r ≠ x_1) (h_ul_x1 : u_l ≠ x_1)
    (h_next_ne_ul_prev : u_next ≠ u_l_prev)
    (h_ul_only : ∀ w, G.Adj u_l w → w = u_l_prev) :
    (pendantTransferSwitch G u_r u_l x_1).somborIndex < G.somborIndex := by
  classical
  let G' := pendantTransferSwitch G u_r u_l x_1
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u_r, x_1)) ∨ (s(a, b) = s(u_l, x_1) ∧ a ≠ b) :=
    fun a b ↦ by simp only [G', pendantTransferSwitch, switchEdges_adj, Set.mem_singleton_iff]
  obtain ⟨hd_ur, hd_ul, hd_x1, hd_other⟩ :=
    pendantTransferSwitch_degrees G h_ur_ul h_ur_x1 h_ul_x1 h_adj_x1 h_not_ul_x1
  have h_next_ne_ur : u_next ≠ u_r := (G.ne_of_adj h_adj_next).symm
  have h_next_ne_ul : u_next ≠ u_l := by
    rintro rfl; omega
  have h_ulp_ne_ur : u_l_prev ≠ u_r := by rintro rfl; omega
  have h_ulp_ne_ul : u_l_prev ≠ u_l := G.ne_of_adj h_adj_ul
  have h_ulp_ne_x1 : u_l_prev ≠ x_1 := by
    rintro rfl
    exact h_not_ul_x1 h_adj_ul.symm
  by_cases h_next_eq_x1 : u_next = x_1
  · subst h_next_eq_x1
    let KG : Finset (Sym2 V) := {s(u_r, u_next), s(u_l_prev, u_l)}
    let KG' : Finset (Sym2 V) := {s(u_l, u_next), s(u_l_prev, u_l)}
    have hKG_sub : KG ⊆ G.edgeFinset := by
      intro e he
      simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
    have hKG'_sub : KG' ⊆ G'.edgeFinset := by
      intro e he
      simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨rfl, h_ul_x1⟩))
      · refine G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inl ⟨h_adj_ul, ?_⟩))
        exact sym2_ne_of_ne_left h_ulp_ne_ur h_ulp_ne_x1
    have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
          mem_edgeSet, mem_edgeSet, hadj'_iff]
        simp only [KG, KG', Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hadj, hnot1, hnot2⟩
          refine ⟨Or.inl ⟨hadj, hnot1⟩, ?_, hnot2⟩
          rw [Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h_not_ul_x1 hadj
          · exact h_not_ul_x1 hadj.symm
        · rintro ⟨hadj', hnot1', hnot2'⟩
          rcases hadj' with ⟨hadj, hnot_rx⟩ | ⟨heq, _⟩
          · exact ⟨hadj, hnot_rx, hnot2'⟩
          · exact absurd heq hnot1'
    have hdeg_le : ∀ v, v ≠ u_l → G'.degree v ≤ G.degree v := by
      intro v hvl
      by_cases hvr : v = u_r
      · subst hvr; rw [hd_ur]; omega
      · by_cases hvx : v = u_next
        · subst hvx; rw [hd_x1]
        · rw [hd_other v hvr hvl hvx]
    have hout_deg : ∀ u v, s(u, v) ∈ G.edgeFinset \ KG →
        G'.degree u ≤ G.degree u ∧ G'.degree v ≤ G.degree v := by
      intro u v huv
      rw [Finset.mem_sdiff, mem_edgeFinset] at huv
      simp only [KG, Finset.mem_insert, Finset.mem_singleton, not_or] at huv
      refine ⟨hdeg_le u ?_, hdeg_le v ?_⟩
      · rintro rfl
        have := h_ul_only v huv.1
        subst this
        exact huv.2.2 Sym2.eq_swap
      · rintro rfl
        have := h_ul_only u huv.1.symm
        subst this
        exact huv.2.2 rfl
    refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq hout_deg ?_
    have h12 : s(u_r, u_next) ≠ s(u_l_prev, u_l) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h_ulp_ne_ur h.symm
      · exact h_ur_ul h
    have h12' : s(u_l, u_next) ≠ s(u_l_prev, u_l) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h_ulp_ne_ul h.symm
      · exact h_ulp_ne_x1 h.symm
    have hsum_KG := sum_sombor_pair G h12 u_r u_next u_l_prev u_l rfl rfl
    have hsum_KG' := sum_sombor_pair G' h12' u_l u_next u_l_prev u_l rfl rfl
    rw [hsum_KG, hsum_KG']
    have hd_ulp' : G'.degree u_l_prev = 2 := by
      rw [hd_other u_l_prev h_ulp_ne_ur h_ulp_ne_ul h_ulp_ne_x1, h_deg_ul_prev]
    have hd_ul' : G'.degree u_l = 2 := by rw [hd_ul, h_deg_ul]
    have hd_next' : G'.degree u_next = 2 := by rw [hd_x1, h_deg_next]
    rw [hd_next', hd_ulp', hd_ul', h_deg_next, h_deg_ul_prev, h_deg_ul]
    have hstep2 := sqrt_thirteen_sub_eight_gt_eight_sub_five
    have hstep3 : Real.sqrt ((3 : ℝ) ^ 2 + 2 ^ 2) ≤
        Real.sqrt ((G.degree u_r : ℝ) ^ 2 + 2 ^ 2) :=
      sqrt_pair_le h_deg_ur le_rfl
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at hstep2 hstep3 ⊢
    linarith
  · let KG : Finset (Sym2 V) := {s(u_r, u_next), s(u_r, x_1), s(u_l_prev, u_l)}
    let KG' : Finset (Sym2 V) := {s(u_r, u_next), s(u_l_prev, u_l), s(u_l, x_1)}
    have hKG_sub : KG ⊆ G.edgeFinset := by
      intro e he
      simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
    have hKG'_sub : KG' ⊆ G'.edgeFinset := by
      intro e he
      simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inl ⟨h_adj_next, ?_⟩))
        dsimp only
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact h_next_eq_x1 h2
        · exact h_next_ne_ur h2
      · refine G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inl ⟨h_adj_ul, ?_⟩))
        dsimp only
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h_ul_x1 h2
        · exact h_ulp_ne_x1 h1
      · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨rfl, h_ul_x1⟩))
    have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
          mem_edgeSet, mem_edgeSet, hadj'_iff]
        simp only [KG, KG', Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨hadj, hnot1, hnot2, hnot3⟩
          refine ⟨Or.inl ⟨hadj, hnot2⟩, hnot1, hnot3, ?_⟩
          rw [Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h_not_ul_x1 hadj
          · exact h_not_ul_x1 hadj.symm
        · rintro ⟨hadj', hnot1', hnot2', hnot3'⟩
          rcases hadj' with ⟨hadj, hnot_rx⟩ | ⟨heq, _⟩
          · exact ⟨hadj, hnot1', hnot_rx, hnot2'⟩
          · exact absurd heq hnot3'
    have hdeg_le : ∀ v, v ≠ u_l → G'.degree v ≤ G.degree v := by
      intro v hvl
      by_cases hvr : v = u_r
      · subst hvr; rw [hd_ur]; omega
      · by_cases hvx : v = x_1
        · subst hvx; rw [hd_x1]
        · rw [hd_other v hvr hvl hvx]
    have hout_deg : ∀ u v, s(u, v) ∈ G.edgeFinset \ KG →
        G'.degree u ≤ G.degree u ∧ G'.degree v ≤ G.degree v := by
      intro u v huv
      rw [Finset.mem_sdiff, mem_edgeFinset] at huv
      simp only [KG, Finset.mem_insert, Finset.mem_singleton, not_or] at huv
      refine ⟨hdeg_le u ?_, hdeg_le v ?_⟩
      · rintro rfl
        have := h_ul_only v huv.1
        subst this
        exact huv.2.2.2 Sym2.eq_swap
      · rintro rfl
        have := h_ul_only u huv.1.symm
        subst this
        exact huv.2.2.2 rfl
    refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq hout_deg ?_
    have h12 : s(u_r, u_next) ≠ s(u_r, x_1) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h_next_eq_x1 h
      · exact h_next_ne_ur h
    have h13 : s(u_r, u_next) ≠ s(u_l_prev, u_l) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h_ulp_ne_ur h.symm
      · exact h_ur_ul h
    have h23 : s(u_r, x_1) ≠ s(u_l_prev, u_l) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h_ulp_ne_ur h.symm
      · exact h_ur_ul h
    have h13' : s(u_r, u_next) ≠ s(u_l, x_1) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h_ur_ul h
      · exact h_ur_x1 h
    have h23' : s(u_l_prev, u_l) ≠ s(u_l, x_1) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h_ulp_ne_ul h
      · exact h_ulp_ne_x1 h
    have hsum_KG :
        ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
          Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
        Real.sqrt ((G.degree u_r : ℝ) ^ 2 + (G.degree u_next : ℝ) ^ 2) +
        Real.sqrt ((G.degree u_r : ℝ) ^ 2 + (G.degree x_1 : ℝ) ^ 2) +
        Real.sqrt ((G.degree u_l_prev : ℝ) ^ 2 + (G.degree u_l : ℝ) ^ 2) := by
      simp only [KG]
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [Sym2.lift_mk]; ring
    have hsum_KG' :
        ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
          Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
          fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
        Real.sqrt ((G'.degree u_r : ℝ) ^ 2 + (G'.degree u_next : ℝ) ^ 2) +
        Real.sqrt ((G'.degree u_l_prev : ℝ) ^ 2 + (G'.degree u_l : ℝ) ^ 2) +
        Real.sqrt ((G'.degree u_l : ℝ) ^ 2 + (G'.degree x_1 : ℝ) ^ 2) := by
      simp only [KG']
      rw [Finset.sum_insert (by simp [h13, h13']), Finset.sum_insert (by simp [h23']),
        Finset.sum_singleton]
      simp only [Sym2.lift_mk]; ring
    rw [hsum_KG, hsum_KG']
    have hd_next' : G'.degree u_next = 2 := by
      rw [hd_other u_next h_next_ne_ur h_next_ne_ul h_next_eq_x1, h_deg_next]
    have hd_ulp' : G'.degree u_l_prev = 2 := by
      rw [hd_other u_l_prev h_ulp_ne_ur h_ulp_ne_ul h_ulp_ne_x1, h_deg_ul_prev]
    have hd_ul' : G'.degree u_l = 2 := by rw [hd_ul, h_deg_ul]
    rw [hd_ur, hd_x1, hd_next', hd_ulp', hd_ul', h_deg_next, h_deg_ul_prev, h_deg_ul]
    have hstep1 := sqrt_sub_step_ge_three h_deg_ur
    have hstep2 := sqrt_thirteen_sub_eight_gt_eight_sub_five
    have hstep3 : Real.sqrt ((2 : ℝ) ^ 2 + (G.degree x_1 : ℝ) ^ 2) <
        Real.sqrt ((G.degree u_r : ℝ) ^ 2 + (G.degree x_1 : ℝ) ^ 2) := by
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hd2 : (2 : ℝ) < (G.degree u_r : ℝ) := by exact_mod_cast (show 2 < G.degree u_r by omega)
      nlinarith
    norm_num only [Nat.cast_ofNat, Nat.cast_one] at hstep1 hstep2 hstep3 ⊢
    linarith

/-- Special case of `pendantTransferSwitch` when `u_l_prev = u_r` (so `s(u_r, u_l)` is directly
an edge of `G`, i.e., `r + 1 = l` in the $\tau$-operation or `l = 1` in the $\delta$-operation). -/
theorem somborIndex_pendantTransferSwitch_adj_leaf_lt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u_r u_l x_1 : V}
    [DecidableRel (pendantTransferSwitch G u_r u_l x_1).Adj]
    (h_adj_x1 : G.Adj u_r x_1) (h_adj_ul : G.Adj u_r u_l)
    (h_deg_ur : 3 ≤ G.degree u_r) (h_deg_ul : G.degree u_l = 1)
    (h_not_ul_x1 : ¬ G.Adj u_l x_1)
    (h_ur_ul : u_r ≠ u_l) (h_ur_x1 : u_r ≠ x_1) (h_ul_x1 : u_l ≠ x_1)
    (h_ul_only : ∀ w, G.Adj u_l w → w = u_r) :
    (pendantTransferSwitch G u_r u_l x_1).somborIndex < G.somborIndex := by
  classical
  let G' := pendantTransferSwitch G u_r u_l x_1
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ s(a, b) ≠ s(u_r, x_1)) ∨ (s(a, b) = s(u_l, x_1) ∧ a ≠ b) :=
    fun a b ↦ by simp only [G', pendantTransferSwitch, switchEdges_adj, Set.mem_singleton_iff]
  obtain ⟨hd_ur, hd_ul, hd_x1, hd_other⟩ :=
    pendantTransferSwitch_degrees G h_ur_ul h_ur_x1 h_ul_x1 h_adj_x1 h_not_ul_x1
  let KG : Finset (Sym2 V) := {s(u_r, u_l), s(u_r, x_1)}
  let KG' : Finset (Sym2 V) := {s(u_r, u_l), s(u_l, x_1)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he
    simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he
    simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · refine G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inl ⟨h_adj_ul, ?_⟩))
      exact sym2_ne_of_ne_right h_ur_ul.symm h_ul_x1
    · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨rfl, h_ul_x1⟩))
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
        mem_edgeSet, mem_edgeSet, hadj'_iff]
      simp only [KG, KG', Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hadj, hnot1, hnot2⟩
        refine ⟨Or.inl ⟨hadj, hnot2⟩, hnot1, ?_⟩
        rw [Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h_not_ul_x1 hadj
        · exact h_not_ul_x1 hadj.symm
      · rintro ⟨hadj', hnot1', hnot2'⟩
        rcases hadj' with ⟨hadj, hnot_rx⟩ | ⟨heq, _⟩
        · exact ⟨hadj, hnot1', hnot_rx⟩
        · exact absurd heq hnot2'
  have hdeg_le : ∀ v, v ≠ u_l → G'.degree v ≤ G.degree v := by
    intro v hvl
    by_cases hvr : v = u_r
    · subst hvr; rw [hd_ur]; omega
    · by_cases hvx : v = x_1
      · subst hvx; rw [hd_x1]
      · rw [hd_other v hvr hvl hvx]
  have hout_deg : ∀ u v, s(u, v) ∈ G.edgeFinset \ KG →
      G'.degree u ≤ G.degree u ∧ G'.degree v ≤ G.degree v := by
    intro u v huv
    rw [Finset.mem_sdiff, mem_edgeFinset] at huv
    simp only [KG, Finset.mem_insert, Finset.mem_singleton, not_or] at huv
    refine ⟨hdeg_le u ?_, hdeg_le v ?_⟩
    · rintro rfl
      have := h_ul_only v huv.1
      subst this
      exact huv.2.1 Sym2.eq_swap
    · rintro rfl
      have := h_ul_only u huv.1.symm
      subst this
      exact huv.2.1 rfl
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq hout_deg ?_
  have h12 : s(u_r, u_l) ≠ s(u_r, x_1) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h_ul_x1 h
    · exact h_ur_ul h.symm
  have h12' : s(u_r, u_l) ≠ s(u_l, x_1) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h_ur_ul h
    · exact h_ur_x1 h
  have hsum_KG := sum_sombor_pair G h12 u_r u_l u_r x_1 rfl rfl
  have hsum_KG' := sum_sombor_pair G' h12' u_r u_l u_l x_1 rfl rfl
  rw [hsum_KG, hsum_KG', hd_ur, hd_ul, hd_x1, h_deg_ul]
  have hcast : ((G.degree u_r - 1 : ℕ) : ℝ) = (G.degree u_r : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ G.degree u_r by omega), Nat.cast_one]
  rw [hcast]
  have h_first : Real.sqrt (((G.degree u_r : ℝ) - 1) ^ 2 + 2 ^ 2) ≤
      Real.sqrt ((G.degree u_r : ℝ) ^ 2 + 1 ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    have hd3 : (3 : ℝ) ≤ (G.degree u_r : ℝ) := Nat.cast_le.mpr h_deg_ur
    nlinarith
  have h_second : Real.sqrt (2 ^ 2 + (G.degree x_1 : ℝ) ^ 2) <
      Real.sqrt ((G.degree u_r : ℝ) ^ 2 + (G.degree x_1 : ℝ) ^ 2) := by
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hd2 : (2 : ℝ) < (G.degree u_r : ℝ) := by exact_mod_cast (show 2 < G.degree u_r by omega)
    nlinarith
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h_first h_second ⊢
  linarith

/-- The $\tau$-operation on a tree `T` (`Sombor-index--R0.tex` Section 3): deletes `u_r x_1` and
adds `u_l x_1`. -/
def tauSwitch (T : SimpleGraph V) (u_r u_l x_1 : V) : SimpleGraph V :=
  pendantTransferSwitch T u_r u_l x_1

/-- Adjacency characterization of `tauSwitch`. -/
@[simp] theorem tauSwitch_adj (T : SimpleGraph V) (u_r u_l x_1 a b : V) :
    (tauSwitch T u_r u_l x_1).Adj a b ↔ (pendantTransferSwitch T u_r u_l x_1).Adj a b :=
  Iff.rfl

/-- **Lemma 2**: applying the $\tau$-operation on a tree `T` strictly
decreases the Sombor index: `SO(T_τ) < SO(T)`. -/
theorem somborIndex_tauSwitch_lt [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    {u_r u_next u_l_prev u_l x_1 : V}
    [inst : DecidableRel (tauSwitch T u_r u_l x_1).Adj]
    (h_adj_next : T.Adj u_r u_next) (h_adj_x1 : T.Adj u_r x_1) (h_adj_ul : T.Adj u_l_prev u_l)
    (h_deg_ur : 3 ≤ T.degree u_r) (h_deg_ul : T.degree u_l = 1)
    (h_deg_next : T.degree u_next = 2) (h_deg_ul_prev : T.degree u_l_prev = 2)
    (h_not_ul_x1 : ¬ T.Adj u_l x_1)
    (h_ur_ul : u_r ≠ u_l) (h_ur_x1 : u_r ≠ x_1) (h_ul_x1 : u_l ≠ x_1)
    (h_next_ne_ul_prev : u_next ≠ u_l_prev)
    (h_ul_only : ∀ w, T.Adj u_l w → w = u_l_prev) :
    (tauSwitch T u_r u_l x_1).somborIndex < T.somborIndex := by
  let : DecidableRel (pendantTransferSwitch T u_r u_l x_1).Adj := inst
  exact somborIndex_pendantTransferSwitch_lt T
    h_adj_next h_adj_x1 h_adj_ul h_deg_ur h_deg_ul
    h_deg_next h_deg_ul_prev h_not_ul_x1 h_ur_ul h_ur_x1 h_ul_x1 h_next_ne_ul_prev h_ul_only

/-- The $\beta$-operation on a graph `G` (`Sombor-index--R0.tex` Section 3): deletes `u_2 v_1`
and adds `w_xi v_1`. -/
def betaSwitch (G : SimpleGraph V) (u_2 v_1 w_xi : V) : SimpleGraph V :=
  pendantTransferSwitch G u_2 w_xi v_1

/-- Adjacency characterization of `betaSwitch`. -/
@[simp] theorem betaSwitch_adj (G : SimpleGraph V) (u_2 v_1 w_xi a b : V) :
    (betaSwitch G u_2 v_1 w_xi).Adj a b ↔ (pendantTransferSwitch G u_2 w_xi v_1).Adj a b :=
  Iff.rfl

/-- **Lemma 4**: applying the $\beta$-operation strictly decreases the
Sombor index: `SO(G_β) < SO(G)`. -/
theorem somborIndex_betaSwitch_lt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_2 u_3 w_prev w_xi v_1 : V}
    [inst : DecidableRel (betaSwitch G u_2 v_1 w_xi).Adj]
    (h_adj_u3 : G.Adj u_2 u_3) (h_adj_v1 : G.Adj u_2 v_1) (h_adj_w : G.Adj w_prev w_xi)
    (h_deg_u2 : 3 ≤ G.degree u_2) (h_deg_wxi : G.degree w_xi = 1)
    (h_deg_u3 : G.degree u_3 = 2) (h_deg_wprev : G.degree w_prev = 2)
    (h_not_wxi_v1 : ¬ G.Adj w_xi v_1)
    (h_u2_wxi : u_2 ≠ w_xi) (h_u2_v1 : u_2 ≠ v_1) (h_wxi_v1 : w_xi ≠ v_1)
    (h_u3_ne_wprev : u_3 ≠ w_prev)
    (h_wxi_only : ∀ z, G.Adj w_xi z → z = w_prev) :
    (betaSwitch G u_2 v_1 w_xi).somborIndex < G.somborIndex := by
  let : DecidableRel (pendantTransferSwitch G u_2 w_xi v_1).Adj := inst
  exact somborIndex_pendantTransferSwitch_lt G
    h_adj_u3 h_adj_v1 h_adj_w h_deg_u2 h_deg_wxi
    h_deg_u3 h_deg_wprev h_not_wxi_v1 h_u2_wxi h_u2_v1 h_wxi_v1 h_u3_ne_wprev h_wxi_only

/-- The $\delta$-operation on a graph `G` (`Sombor-index--R0.tex` Section 3): deletes `x_s w_1`
and adds `v_l w_1`. -/
def deltaSwitch (G : SimpleGraph V) (x_s v_l w_1 : V) : SimpleGraph V :=
  pendantTransferSwitch G x_s v_l w_1

/-- Adjacency characterization of `deltaSwitch`. -/
@[simp] theorem deltaSwitch_adj (G : SimpleGraph V) (x_s v_l w_1 a b : V) :
    (deltaSwitch G x_s v_l w_1).Adj a b ↔ (pendantTransferSwitch G x_s v_l w_1).Adj a b :=
  Iff.rfl

/-- **Lemma 6**: applying the $\delta$-operation strictly decreases the
Sombor index: `SO(G_δ) < SO(G)`. -/
theorem somborIndex_deltaSwitch_lt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {x_s x_prev v_prev v_l w_1 : V}
    [inst : DecidableRel (deltaSwitch G x_s v_l w_1).Adj]
    (h_adj_xprev : G.Adj x_s x_prev) (h_adj_w1 : G.Adj x_s w_1) (h_adj_vl : G.Adj v_prev v_l)
    (h_deg_xs : 3 ≤ G.degree x_s) (h_deg_vl : G.degree v_l = 1)
    (h_deg_xprev : G.degree x_prev = 2) (h_deg_vprev : G.degree v_prev = 2)
    (h_not_vl_w1 : ¬ G.Adj v_l w_1)
    (h_xs_vl : x_s ≠ v_l) (h_xs_w1 : x_s ≠ w_1) (h_vl_w1 : v_l ≠ w_1)
    (h_xprev_ne_vprev : x_prev ≠ v_prev)
    (h_vl_only : ∀ z, G.Adj v_l z → z = v_prev) :
    (deltaSwitch G x_s v_l w_1).somborIndex < G.somborIndex := by
  let : DecidableRel (pendantTransferSwitch G x_s v_l w_1).Adj := inst
  exact somborIndex_pendantTransferSwitch_lt G
    h_adj_xprev h_adj_w1 h_adj_vl h_deg_xs h_deg_vl
    h_deg_xprev h_deg_vprev h_not_vl_w1 h_xs_vl h_xs_w1 h_vl_w1 h_xprev_ne_vprev h_vl_only

end SinglePendantTransfer

/-! ### 4. The $\alpha$-Operation and $\gamma$-Operation (Lemmas 3 & 5) -/

section AlphaGammaOperations

variable {V : Type*}

/-- The $\alpha$-operation on a graph `G` (`Sombor-index--R0.tex` Section 3): deletes
`{u_1 u_2, v_1 v_2, v_1 v_l}` and adds `{u_2 v_2, u_1 v_l}`. -/
def alphaSwitch (G : SimpleGraph V) (u_1 u_2 v_1 v_2 v_l : V) : SimpleGraph V :=
  switchEdges G {s(u_1, u_2), s(v_1, v_2), s(v_1, v_l)} {s(u_2, v_2), s(u_1, v_l)}

/-- Adjacency characterization of `alphaSwitch`. -/
@[simp] theorem alphaSwitch_adj (G : SimpleGraph V) (u_1 u_2 v_1 v_2 v_l a b : V) :
    (alphaSwitch G u_1 u_2 v_1 v_2 v_l).Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_1, u_2) ∨ s(a, b) = s(v_1, v_2) ∨ s(a, b) = s(v_1, v_l))) ∨
      ((s(a, b) = s(u_2, v_2) ∨ s(a, b) = s(u_1, v_l)) ∧ a ≠ b) := by
  simp only [alphaSwitch, switchEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Lemma 3**: applying the $\alpha$-operation strictly decreases the
Sombor index: `SO(G_α) < SO(G)`. -/
theorem somborIndex_alphaSwitch_lt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_1 u_2 v_1 v_2 v_l : V}
    [DecidableRel (alphaSwitch G u_1 u_2 v_1 v_2 v_l).Adj]
    (h_adj_u12 : G.Adj u_1 u_2) (h_adj_v12 : G.Adj v_1 v_2) (h_adj_v1l : G.Adj v_1 v_l)
    (h_not_u2v2 : ¬ G.Adj u_2 v_2) (h_not_u1vl : ¬ G.Adj u_1 v_l)
    (h_nodup : ([u_1, u_2, v_1, v_2, v_l] : List V).Nodup)
    (h_deg_u1 : 3 ≤ G.degree u_1) (h_deg_v1 : 3 ≤ G.degree v_1)
    (h_deg_u2 : G.degree u_2 = 2) (h_deg_v2 : G.degree v_2 = 2) (h_deg_vl : G.degree v_l = 2) :
    (alphaSwitch G u_1 u_2 v_1 v_2 v_l).somborIndex < G.somborIndex := by
  classical
  let G' := alphaSwitch G u_1 u_2 v_1 v_2 v_l
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_1, u_2) ∨ s(a, b) = s(v_1, v_2) ∨ s(a, b) = s(v_1, v_l))) ∨
      ((s(a, b) = s(u_2, v_2) ∨ s(a, b) = s(u_1, v_l)) ∧ a ≠ b) :=
    fun a b ↦ by
      simp only [G', alphaSwitch, switchEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h_nodup
  rcases h_nodup with ⟨⟨hu12, hu1v1, hu1v2, hu1vl⟩, ⟨hu2v1, hu2v2, hu2vl⟩,
    ⟨hv1v2, hv1vl⟩, hv2vl, _⟩
  have h_deg_le : ∀ z, G'.degree z ≤ G.degree z := by
    intro z
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hz_u1 : z = u_1
    · rw [hz_u1]
      have heq : G'.neighborFinset u_1 = insert v_l ((G.neighborFinset u_1).erase u_2) := by
        ext w
        rw [mem_neighborFinset, hadj'_iff]
        simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
          · refine Or.inr ⟨fun hwu2 ↦ hnot (Or.inl (by rw [hwu2])), hw⟩
          · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
            · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hu12
              · exact absurd h1 hu1v2
            · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Or.inl h2
              · exact absurd h1 hu1vl
        · rintro (rfl | ⟨hwu2, hw⟩)
          · exact Or.inr ⟨Or.inr rfl, hu1vl⟩
          · refine Or.inl ⟨hw, ?_⟩
            rintro (h1 | h2 | h3)
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact hwu2 h2'
              · exact hu12 h1'
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hu1v1 h1'
              · exact hu1v2 h1'
            · rw [Sym2.eq_iff] at h3
              rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hu1v1 h1'
              · exact hu1vl h1'
      rw [heq, Finset.card_insert_of_notMem,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u_1 u_2).mpr h_adj_u12)]
      · have hpos : 1 ≤ (G.neighborFinset u_1).card :=
          Finset.one_le_card.mpr ⟨u_2, (G.mem_neighborFinset u_1 u_2).mpr h_adj_u12⟩
        omega
      · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
        exact fun _ h ↦ h_not_u1vl h
    · by_cases hz_u2 : z = u_2
      · rw [hz_u2]
        have heq : G'.neighborFinset u_2 = insert v_2 ((G.neighborFinset u_2).erase u_1) := by
          ext w
          rw [mem_neighborFinset, hadj'_iff]
          simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
            · refine Or.inr ⟨fun hwu1 ↦ hnot (Or.inl (by rw [hwu1, Sym2.eq_swap])), hw⟩
            · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
              · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Or.inl h2
                · exact absurd h1 hu2v2
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 (Ne.symm hu12)
                · exact absurd h1 hu2vl
          · rintro (rfl | ⟨hwu1, hw⟩)
            · exact Or.inr ⟨Or.inl rfl, hu2v2⟩
            · refine Or.inl ⟨hw, ?_⟩
              rintro (h1 | h2 | h3)
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨h1', _⟩ | ⟨_, h2'⟩
                · exact hu12 h1'.symm
                · exact hwu1 h2'
              · rw [Sym2.eq_iff] at h2
                rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hu2v1 h1'
                · exact hu2v2 h1'
              · rw [Sym2.eq_iff] at h3
                rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hu2v1 h1'
                · exact hu2vl h1'
        rw [heq, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem ((G.mem_neighborFinset u_2 u_1).mpr h_adj_u12.symm)]
        · have hpos : 1 ≤ (G.neighborFinset u_2).card :=
            Finset.one_le_card.mpr ⟨u_1, (G.mem_neighborFinset u_2 u_1).mpr h_adj_u12.symm⟩
          omega
        · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
          exact fun _ h ↦ h_not_u2v2 h
      · by_cases hz_v2 : z = v_2
        · rw [hz_v2]
          have heq : G'.neighborFinset v_2 = insert u_2 ((G.neighborFinset v_2).erase v_1) := by
            ext w
            rw [mem_neighborFinset, hadj'_iff]
            simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
            constructor
            · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
              · refine Or.inr ⟨fun hwv1 ↦ hnot (Or.inr (Or.inl (by rw [hwv1, Sym2.eq_swap]))), hw⟩
              · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
                · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h1.symm hu2v2
                  · exact Or.inl h2
                · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact absurd h1 (Ne.symm hu1v2)
                  · exact absurd h1 hv2vl
            · rintro (rfl | ⟨hwv1, hw⟩)
              · exact Or.inr ⟨Or.inl Sym2.eq_swap, Ne.symm hu2v2⟩
              · refine Or.inl ⟨hw, ?_⟩
                rintro (h1 | h2 | h3)
                · rw [Sym2.eq_iff] at h1
                  rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                  · exact hu1v2 h1'.symm
                  · exact hu2v2 h1'.symm
                · rw [Sym2.eq_iff] at h2
                  rcases h2 with ⟨h1', _⟩ | ⟨_, h2'⟩
                  · exact hv1v2 h1'.symm
                  · exact hwv1 h2'
                · rw [Sym2.eq_iff] at h3
                  rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
                  · exact hv1v2 h1'.symm
                  · exact hv2vl h1'
          rw [heq, Finset.card_insert_of_notMem,
            Finset.card_erase_of_mem ((G.mem_neighborFinset v_2 v_1).mpr h_adj_v12.symm)]
          · have hpos : 1 ≤ (G.neighborFinset v_2).card :=
              Finset.one_le_card.mpr ⟨v_1, (G.mem_neighborFinset v_2 v_1).mpr h_adj_v12.symm⟩
            omega
          · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
            exact fun _ h ↦ h_not_u2v2 h.symm
        · by_cases hz_vl : z = v_l
          · rw [hz_vl]
            have heq : G'.neighborFinset v_l = insert u_1 ((G.neighborFinset v_l).erase v_1) := by
              ext w
              rw [mem_neighborFinset, hadj'_iff]
              simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
              constructor
              · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
                · refine Or.inr ⟨fun hwv1 ↦ hnot (Or.inr (Or.inr (by rw [hwv1, Sym2.eq_swap]))), hw⟩
                · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
                  · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact absurd h1.symm hu2vl
                    · exact absurd h1.symm hv2vl
                  · rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact absurd h1 (Ne.symm hu1vl)
                    · exact Or.inl h2
              · rintro (rfl | ⟨hwv1, hw⟩)
                · exact Or.inr ⟨Or.inr Sym2.eq_swap, Ne.symm hu1vl⟩
                · refine Or.inl ⟨hw, ?_⟩
                  rintro (h1 | h2 | h3)
                  · rw [Sym2.eq_iff] at h1
                    rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                    · exact hu1vl h1'.symm
                    · exact hu2vl h1'.symm
                  · rw [Sym2.eq_iff] at h2
                    rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
                    · exact hv1vl h1'.symm
                    · exact hv2vl h1'.symm
                  · rw [Sym2.eq_iff] at h3
                    rcases h3 with ⟨h1', _⟩ | ⟨_, h2'⟩
                    · exact hv1vl h1'.symm
                    · exact hwv1 h2'
            rw [heq, Finset.card_insert_of_notMem,
              Finset.card_erase_of_mem ((G.mem_neighborFinset v_l v_1).mpr h_adj_v1l.symm)]
            · have hpos : 1 ≤ (G.neighborFinset v_l).card :=
                Finset.one_le_card.mpr ⟨v_1, (G.mem_neighborFinset v_l v_1).mpr h_adj_v1l.symm⟩
              omega
            · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
              exact fun _ h ↦ h_not_u1vl h.symm
          · refine Finset.card_le_card fun w hw ↦ ?_
            rw [mem_neighborFinset, hadj'_iff] at hw
            rw [mem_neighborFinset]
            rcases hw with ⟨hw, _⟩ | ⟨heq, _⟩
            · exact hw
            · exfalso
              rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hz_u2 h1
                · exact hz_v2 h1
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hz_u1 h1
                · exact hz_vl h1
  have hd'_u1 : G'.degree u_1 = G.degree u_1 := by
    refine le_antisymm (h_deg_le u_1) ?_
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have heq : G'.neighborFinset u_1 = insert v_l ((G.neighborFinset u_1).erase u_2) := by
      ext w
      rw [mem_neighborFinset, hadj'_iff]
      simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
      constructor
      · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
        · refine Or.inr ⟨fun hwu2 ↦ hnot (Or.inl (by rw [hwu2])), hw⟩
        · rcases heq with heq | heq <;> rw [Sym2.eq_iff] at heq
          · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 hu12
            · exact absurd h1 hu1v2
          · rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact absurd h1 hu1vl
      · rintro (rfl | ⟨hwu2, hw⟩)
        · exact Or.inr ⟨Or.inr rfl, hu1vl⟩
        · refine Or.inl ⟨hw, ?_⟩
          rintro (h1 | h2 | h3)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact hwu2 h2'
            · exact hu12 h1'
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact hu1v1 h1'
            · exact hu1v2 h1'
          · rw [Sym2.eq_iff] at h3
            rcases h3 with ⟨h1', _⟩ | ⟨h1', _⟩
            · exact hu1v1 h1'
            · exact hu1vl h1'
    rw [heq, Finset.card_insert_of_notMem,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u_1 u_2).mpr h_adj_u12)]
    · have hpos : 1 ≤ (G.neighborFinset u_1).card :=
        Finset.one_le_card.mpr ⟨u_2, (G.mem_neighborFinset u_1 u_2).mpr h_adj_u12⟩
      omega
    · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
      exact fun _ h ↦ h_not_u1vl h
  let KG : Finset (Sym2 V) := {s(u_1, u_2), s(v_1, v_2), s(v_1, v_l)}
  let KG' : Finset (Sym2 V) := {s(u_2, v_2), s(u_1, v_l)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he
    simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he
    simp only [KG', Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨Or.inl rfl, hu2v2⟩))
    · exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨Or.inr rfl, hu1vl⟩))
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
        mem_edgeSet, mem_edgeSet, hadj'_iff]
      simp only [KG, KG', Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨Or.inl ⟨hadj, fun hD ↦ hnot hD⟩, ?_⟩
        rintro (h1 | h2)
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h_not_u2v2 hadj
          · exact h_not_u2v2 hadj.symm
        · rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h_not_u1vl hadj
          · exact h_not_u1vl hadj.symm
      · rintro ⟨hadj', hnot'⟩
        rcases hadj' with ⟨hadj, hnotD⟩ | ⟨hA, _⟩
        · exact ⟨hadj, hnotD⟩
        · exact absurd hA hnot'
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq
    (fun u v _ ↦ ⟨h_deg_le u, h_deg_le v⟩) ?_
  have h12 : s(u_1, u_2) ≠ s(v_1, v_2) := sym2_ne_of_ne_left hu1v1 hu1v2
  have h13 : s(u_1, u_2) ≠ s(v_1, v_l) := sym2_ne_of_ne_left hu1v1 hu1vl
  have h23 : s(v_1, v_2) ≠ s(v_1, v_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hv2vl h
    · exact hv1vl h
  have h12' : s(u_2, v_2) ≠ s(u_1, v_l) := sym2_ne_of_ne_left (fun h ↦ hu12 h.symm) hu2vl
  have hsum_KG :
      ∑ e ∈ KG, Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_2 : ℝ) ^ 2) +
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_2 : ℝ) ^ 2) +
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_l : ℝ) ^ 2) := by
    simp only [KG]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp only [Sym2.lift_mk]; ring
  have hsum_KG' :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G'.degree u_2 : ℝ) ^ 2 + (G'.degree v_2 : ℝ) ^ 2) +
      Real.sqrt ((G'.degree u_1 : ℝ) ^ 2 + (G'.degree v_l : ℝ) ^ 2) := by
    simp only [KG']
    rw [Finset.sum_insert (by simp [h12']), Finset.sum_singleton]
    simp only [Sym2.lift_mk]
  rw [hsum_KG, hsum_KG', hd'_u1]
  have h_u1_eq :
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G'.degree v_l : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_2 : ℝ) ^ 2) :=
    sqrt_pair_le le_rfl ((h_deg_le v_l).trans (by omega))
  have h_u2v2_le :
      Real.sqrt ((G'.degree u_2 : ℝ) ^ 2 + (G'.degree v_2 : ℝ) ^ 2) ≤
      Real.sqrt ((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2) :=
    sqrt_pair_le ((h_deg_le u_2).trans h_deg_u2.le) ((h_deg_le v_2).trans h_deg_v2.le)
  have h_v12_ge :
      Real.sqrt ((3 : ℝ) ^ 2 + (2 : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_2 : ℝ) ^ 2) :=
    sqrt_pair_le h_deg_v1 h_deg_v2.ge
  have h_v1l_ge :
      Real.sqrt ((3 : ℝ) ^ 2 + (2 : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree v_1 : ℝ) ^ 2 + (G.degree v_l : ℝ) ^ 2) :=
    sqrt_pair_le h_deg_v1 h_deg_vl.ge
  have h_num := alpha_sqrt_ineq
  linarith

/-- The $\gamma$-operation on a graph `G` (`Sombor-index--R0.tex` Section 3): deletes
`{u_prev u_r, u_1 u_l}` and adds `u_prev u_l`. -/
def gammaSwitch (G : SimpleGraph V) (u_prev u_r u_1 u_l : V) : SimpleGraph V :=
  switchEdges G {s(u_prev, u_r), s(u_1, u_l)} {s(u_prev, u_l)}

/-- Adjacency characterization of `gammaSwitch`. -/
@[simp] theorem gammaSwitch_adj (G : SimpleGraph V) (u_prev u_r u_1 u_l a b : V) :
    (gammaSwitch G u_prev u_r u_1 u_l).Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_prev, u_r) ∨ s(a, b) = s(u_1, u_l))) ∨
      (s(a, b) = s(u_prev, u_l) ∧ a ≠ b) := by
  simp only [gammaSwitch, switchEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Lemma 5**: applying the $\gamma$-operation strictly decreases the
Sombor index: `SO(G_γ) < SO(G)`. -/
theorem somborIndex_gammaSwitch_lt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u_prev u_r u_1 u_l : V}
    [DecidableRel (gammaSwitch G u_prev u_r u_1 u_l).Adj]
    (h_adj_pr : G.Adj u_prev u_r) (h_adj_1l : G.Adj u_1 u_l)
    (h_not_pl : ¬ G.Adj u_prev u_l)
    (h_nodup : ([u_prev, u_r, u_1, u_l] : List V).Nodup)
    (h_deg_u1 : 3 ≤ G.degree u_1) (h_deg_ur : 3 ≤ G.degree u_r)
    (h_deg_prev : G.degree u_prev = 2) (h_deg_ul : G.degree u_l = 2) :
    (gammaSwitch G u_prev u_r u_1 u_l).somborIndex < G.somborIndex := by
  classical
  let G' := gammaSwitch G u_prev u_r u_1 u_l
  have hadj'_iff : ∀ a b, G'.Adj a b ↔
      (G.Adj a b ∧ ¬(s(a, b) = s(u_prev, u_r) ∨ s(a, b) = s(u_1, u_l))) ∨
      (s(a, b) = s(u_prev, u_l) ∧ a ≠ b) :=
    fun a b ↦ by
      simp only [G', gammaSwitch, switchEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h_nodup
  rcases h_nodup with ⟨⟨hpr, hp1, hpl⟩, ⟨hr1, hrl⟩, h1l, _⟩
  have h_deg_le : ∀ z, G'.degree z ≤ G.degree z := by
    intro z
    rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    by_cases hz_p : z = u_prev
    · rw [hz_p]
      have heq : G'.neighborFinset u_prev = insert u_l ((G.neighborFinset u_prev).erase u_r) := by
        ext w
        rw [mem_neighborFinset, hadj'_iff]
        simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
          · refine Or.inr ⟨fun hwur ↦ hnot (Or.inl (by rw [hwur])), hw⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl h2
            · exact absurd h1 hpl
        · rintro (rfl | ⟨hwur, hw⟩)
          · exact Or.inr ⟨rfl, hpl⟩
          · refine Or.inl ⟨hw, ?_⟩
            rintro (h1 | h2)
            · rw [Sym2.eq_iff] at h1
              rcases h1 with ⟨_, h2'⟩ | ⟨h1', _⟩
              · exact hwur h2'
              · exact hpr h1'
            · rw [Sym2.eq_iff] at h2
              rcases h2 with ⟨h1', _⟩ | ⟨h1', _⟩
              · exact hp1 h1'
              · exact hpl h1'
      rw [heq, Finset.card_insert_of_notMem,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u_prev u_r).mpr h_adj_pr)]
      · have hpos : 1 ≤ (G.neighborFinset u_prev).card :=
          Finset.one_le_card.mpr ⟨u_r, (G.mem_neighborFinset u_prev u_r).mpr h_adj_pr⟩
        omega
      · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
        exact fun _ h ↦ h_not_pl h
    · by_cases hz_l : z = u_l
      · rw [hz_l]
        have heq : G'.neighborFinset u_l = insert u_prev ((G.neighborFinset u_l).erase u_1) := by
          ext w
          rw [mem_neighborFinset, hadj'_iff]
          simp only [Finset.mem_insert, Finset.mem_erase, G.mem_neighborFinset]
          constructor
          · rintro (⟨hw, hnot⟩ | ⟨heq, _⟩)
            · refine Or.inr ⟨fun hwu1 ↦ hnot (Or.inr (by rw [hwu1, Sym2.eq_swap])), hw⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact absurd h1.symm hpl
              · exact Or.inl h2
          · rintro (rfl | ⟨hwu1, hw⟩)
            · exact Or.inr ⟨Sym2.eq_swap, Ne.symm hpl⟩
            · refine Or.inl ⟨hw, ?_⟩
              rintro (h1 | h2)
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨h1', _⟩ | ⟨h1', _⟩
                · exact hpl h1'.symm
                · exact hrl h1'.symm
              · rw [Sym2.eq_iff] at h2
                rcases h2 with ⟨h1', _⟩ | ⟨_, h2'⟩
                · exact h1l h1'.symm
                · exact hwu1 h2'
        rw [heq, Finset.card_insert_of_notMem,
          Finset.card_erase_of_mem ((G.mem_neighborFinset u_l u_1).mpr h_adj_1l.symm)]
        · have hpos : 1 ≤ (G.neighborFinset u_l).card :=
            Finset.one_le_card.mpr ⟨u_1, (G.mem_neighborFinset u_l u_1).mpr h_adj_1l.symm⟩
          omega
        · simp only [Finset.mem_erase, G.mem_neighborFinset, not_and]
          exact fun _ h ↦ h_not_pl h.symm
      · refine Finset.card_le_card fun w hw ↦ ?_
        rw [mem_neighborFinset, hadj'_iff] at hw
        rw [mem_neighborFinset]
        rcases hw with ⟨hw, _⟩ | ⟨heq, _⟩
        · exact hw
        · exfalso
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hz_p h1
          · exact hz_l h1
  let KG : Finset (Sym2 V) := {s(u_prev, u_r), s(u_1, u_l)}
  let KG' : Finset (Sym2 V) := {s(u_prev, u_l)}
  have hKG_sub : KG ⊆ G.edgeFinset := by
    intro e he
    simp only [KG, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact G.mem_edgeFinset.mpr (by assumption)
  have hKG'_sub : KG' ⊆ G'.edgeFinset := by
    intro e he
    simp only [KG', Finset.mem_singleton] at he
    subst he
    exact G'.mem_edgeFinset.mpr ((hadj'_iff _ _).mpr (Or.inr ⟨rfl, hpl⟩))
  have hout_eq : G.edgeFinset \ KG = G'.edgeFinset \ KG' := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sdiff, Finset.mem_sdiff, G.mem_edgeFinset, G'.mem_edgeFinset,
        mem_edgeSet, mem_edgeSet, hadj'_iff]
      simp only [KG, KG', Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨Or.inl ⟨hadj, fun hD ↦ hnot hD⟩, ?_⟩
        intro h1
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h_not_pl hadj
        · exact h_not_pl hadj.symm
      · rintro ⟨hadj', hnot'⟩
        rcases hadj' with ⟨hadj, hnotD⟩ | ⟨hA, _⟩
        · exact ⟨hadj, hnotD⟩
        · exact absurd hA hnot'
  refine somborIndex_switchEdges_lt_of_local G G' KG KG' hKG_sub hKG'_sub hout_eq
    (fun u v _ ↦ ⟨h_deg_le u, h_deg_le v⟩) ?_
  have h12 : s(u_prev, u_r) ≠ s(u_1, u_l) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hp1 h
    · exact hpl h
  have hsum_KG := sum_sombor_pair G h12 u_prev u_r u_1 u_l rfl rfl
  have hsum_KG' :
      ∑ e ∈ KG', Sym2.lift ⟨fun u v ↦
        Real.sqrt ((G'.degree u : ℝ) ^ 2 + (G'.degree v : ℝ) ^ 2),
        fun _ _ ↦ by dsimp only; rw [add_comm ((_ : ℝ) ^ 2)]⟩ e =
      Real.sqrt ((G'.degree u_prev : ℝ) ^ 2 + (G'.degree u_l : ℝ) ^ 2) := by
    simp only [KG', Finset.sum_singleton, Sym2.lift_mk]
  rw [hsum_KG, hsum_KG']
  have h_pr_ge :
      Real.sqrt ((3 : ℝ) ^ 2 + (2 : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree u_prev : ℝ) ^ 2 + (G.degree u_r : ℝ) ^ 2) := by
    rw [add_comm ((3 : ℝ) ^ 2)]
    exact sqrt_pair_le h_deg_prev.ge h_deg_ur
  have h_1l_ge :
      Real.sqrt ((3 : ℝ) ^ 2 + (2 : ℝ) ^ 2) ≤
      Real.sqrt ((G.degree u_1 : ℝ) ^ 2 + (G.degree u_l : ℝ) ^ 2) :=
    sqrt_pair_le h_deg_u1 h_deg_ul.ge
  have h_pl_le :
      Real.sqrt ((G'.degree u_prev : ℝ) ^ 2 + (G'.degree u_l : ℝ) ^ 2) ≤
      Real.sqrt ((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2) :=
    sqrt_pair_le ((h_deg_le u_prev).trans h_deg_prev.le) ((h_deg_le u_l).trans h_deg_ul.le)
  have h_num := gamma_sqrt_ineq
  linarith

end AlphaGammaOperations

end Papers.arxiv_2208_09993
