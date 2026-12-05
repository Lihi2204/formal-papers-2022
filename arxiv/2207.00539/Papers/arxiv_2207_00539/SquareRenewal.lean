module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Everett Sullivan,
   "Exactly-Solvable Self-Trapping Lattice Walks. Part I: Trapping in Ladder Graphs",
   arXiv:2207.00539, https://arxiv.org/abs/2207.00539v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00539.SquarePrecursors
public import Papers.arxiv_2207_00539.Transfer

/-!
# Exact Bivariate Renewal Equations on Square Ladders

Induced-subgraph wall-transfer theorems and exact finite-unrolling bivariate renewal equations for
nearest-neighbor self-attraction (`C > 0`) and unbiased (`C = 1`) growing self-avoiding walks on
`\underline{L}*_∞`, `L*_∞`, and `L_∞`.

## Main declarations

* `Papers.arxiv_2207_00539.biasedUnderProbLW_one`: equivalence of `\underline{L}*_∞` and `L*_∞`
  trapping distributions at `C = 1`.
* `Papers.arxiv_2207_00539.trappedProbLW_oneSided_wall_transfer`,
  `Papers.arxiv_2207_00539.trappedProbLW_twoSided_wall_transfer`: column-barrier reduction to
  `biasedUnderProbLW`.
* `Papers.arxiv_2207_00539.biasedUnderProbLW_rec`,
  `Papers.arxiv_2207_00539.biasedOneSidedProbLW_rec`,
  `Papers.arxiv_2207_00539.biasedDoubleProbLW_rec`: exact bivariate renewal equations (`0 < C`).
* `Papers.arxiv_2207_00539.oneSidedSquareProbLW_rec`,
  `Papers.arxiv_2207_00539.twoSidedSquareProbLW_rec`: unbiased (`C = 1`) renewal corollaries.

## Source correspondence

Corresponds to Sections 2.2 and 2.4 of Klotz and Sullivan (`arXiv:2207.00539v1`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2207_00539
open SimpleGraph
open scoped BigOperators

private abbrev L1S := oneSidedSquareLadder
private abbrev L2S := twoSidedSquareLadder
private abbrev X1S := oneSidedSquareXCoord
private abbrev X2S := twoSidedSquareXCoord

private lemma ite_true {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
private lemma ite_false {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-! ### 1. Induced-Subgraph Isomorphisms and Wall-Transfer Theorems -/

/-- Local `Fintype` instance for neighbor sets in an induced subgraph. -/
local instance instFintypeInduceNeighborSetSquare {V : Type*} (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    Fintype ((G.induce S).neighborSet u) :=
  Fintype.ofFinset ((G.neighborFinset u.1).subtype (· ∈ S))
    fun v ↦ by simp [SimpleGraph.mem_neighborSet]

private def oneSidedShiftIso (r : Fin 2) (k : ℕ) :
    L1S ≃g L1S.induce {v : Fin 2 × ℕ | k ≤ v.2} where
  toFun v := ⟨(if r = 0 then v.1 else flipRow v.1, v.2 + k), by dsimp; omega⟩
  invFun v := (if r = 0 then v.1.1 else flipRow v.1.1, v.1.2 - k)
  left_inv := fun ⟨_, _⟩ ↦ by rcases fin2_cases r with rfl | rfl <;> simp
  right_inv := fun ⟨⟨_, _⟩, hn⟩ ↦ by
    apply Subtype.ext; dsimp at hn ⊢; rcases fin2_cases r with rfl | rfl <;> simp <;> omega
  map_rel_iff' {a b} := by
    rcases a with ⟨r1, n1⟩; rcases b with ⟨r2, n2⟩
    change L1S.Adj _ _ ↔ L1S.Adj _ _
    simp only [oneSidedSquareLadder_adj]
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases r1 with rfl | rfl <;>
      rcases fin2_cases r2 with rfl | rfl <;> simp <;> omega

/-- At `C = 1`, the left-walled ladder distribution `\underline{p}*_{ℓ, w}(1)` coincides with the
unbiased one-sided square-ladder distribution `p*_{ℓ, w}`. -/
theorem biasedUnderProbLW_one (ℓ w : ℕ) : biasedUnderProbLW 1 ℓ w = oneSidedSquareProbLW ℓ w := by
  rw [biasedUnderProbLW_def, oneSidedSquareProbLW_def, biasedOneSidedProbLW_def]
  let S : Set (Fin 2 × ℕ) := {v | 1 ≤ v.2}
  let e := oneSidedShiftIso 0 1
  have hSep : ∀ x : S, x ∉ (∅ : Finset S) → ∀ y, L1S.Adj x.1 y → y ∈ S ∨ y ∈ biasedWall :=
    fun _ _ ⟨_, m⟩ _ ↦ if hm : m = 0 then Or.inr (by simp [hm]) else Or.inl (by dsimp [S]; omega)
  have hMatch : ∀ x : S, x.1 ∈ biasedWall ↔ x ∈ (∅ : Finset S) := fun ⟨⟨_, m⟩, hm⟩ ↦ by
    dsimp [S] at hm; simp; omega
  have hEnergy : ∀ u : S, u ∉ (∅ : Finset S) →
      neighborEnergy L1S 1 biasedWall u.1 = neighborEnergy (L1S.induce S) 1 ∅ u := fun _ _ ↦ by
    simp
  let v0 : S := ⟨(0, 1), by simp [S]⟩
  have hInd := trappedProbLW_induce_of_sep L1S (S := S) (C := 1) (B_G := biasedWall) (B_S := ∅)
    (v₀ := v0) X1S hSep hMatch hEnergy ℓ w
  have hIso := trappedProbLW_map_iso L1S (L1S.induce S) e 1 ∅ (0, 0) X1S (fun x ↦ X1S x.1) 1 1
    (Or.inl rfl) (fun ⟨_, _⟩ ↦ by simp [e, oneSidedShiftIso]) ℓ w
  have hv0 : e (0, 0) = v0 := by apply Subtype.ext; simp [e, oneSidedShiftIso, v0]
  rw [show ((0 : Fin 2), (1 : ℕ)) = v0.1 from rfl, hInd, ← hv0]; simpa using hIso

private lemma neighborEnergy_induce_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (S : Set V)
    [instS : ∀ u : S, Fintype ((G.induce S).neighborSet u)] (C : ℝ) (B : Finset V)
    (B_S : Finset S) (hMatch : ∀ x : S, x.1 ∈ B ↔ x ∈ B_S) (u : S)
    (hSub : ∀ y, G.Adj u.1 y → y ∈ B → y ∈ S) :
    neighborEnergy G C B u.1 = @neighborEnergy S _ (G.induce S) instS C B_S u := by
  rw [neighborEnergy_def, neighborEnergy_def]
  refine congrArg (C ^ ·) (Finset.card_bij (fun y hy ↦ (⟨y, ?_⟩ : S)) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_)
  · rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
    exact hSub y ((mem_neighborFinset G u.1 y).mp hy1) hy2
  · intro y hy; rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset (G.induce S) u _).mpr
      ((mem_neighborFinset G u.1 y).mp hy1), (hMatch _).mp hy2⟩
  · intro y hy; rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
    exact ⟨y.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u.1 y.1).mpr
      ((mem_neighborFinset (G.induce S) u y).mp hy1), (hMatch y).mpr hy2⟩, Subtype.ext rfl⟩

private lemma trappedProbLW_congr_fintype {W : Type*} [DecidableEq W] (H : SimpleGraph W)
    {i₁ i₂ : ∀ w, Fintype (H.neighborSet w)} (C : ℝ) (B : Finset W) (v₀ : W) (xC : W → ℤ)
    (ℓ w : ℕ) :
    @trappedProbLW W _ H i₁ C B v₀ xC ℓ w = @trappedProbLW W _ H i₂ C B v₀ xC ℓ w := by
  rw [Subsingleton.elim i₁ i₂]

/-- On `oneSidedSquareLadder`, starting at `(r, k + 1)` with a barrier `B` containing column `k`
and supported in `{v | v.2 ≤ k}` yields `biasedUnderProbLW C ℓ w`. -/
theorem trappedProbLW_oneSided_wall_transfer (C : ℝ) (r : Fin 2) (k : ℕ)
    (B : Finset (Fin 2 × ℕ)) (hWall : ∀ t : Fin 2, (t, k) ∈ B) (hSide : ∀ v ∈ B, v.2 ≤ k)
    (ℓ w : ℕ) :
    trappedProbLW oneSidedSquareLadder C B (r, k + 1) oneSidedSquareXCoord ℓ w =
      biasedUnderProbLW C ℓ w := by
  let S : Set (Fin 2 × ℕ) := {v | k ≤ v.2}
  let e := oneSidedShiftIso r k
  let B_S : Finset S := biasedWall.map e.toEquiv.toEmbedding
  have hB_S_mem : ∀ x : S, x ∈ B_S ↔ x.1.2 = k := fun ⟨⟨t, m⟩, hm⟩ ↦ by
    simp only [B_S, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hmk ↦ ⟨(if r = 0 then t else flipRow t, 0), by simp, ?_⟩⟩
    · rintro ⟨⟨u, j⟩, hj, hEq⟩
      have hj0 : j = 0 := by simpa using hj
      have h2 := congrArg (fun p : S ↦ p.1.2) hEq
      dsimp [e, oneSidedShiftIso] at h2; omega
    · apply Subtype.ext; dsimp [e, oneSidedShiftIso]
      rcases fin2_cases r with rfl | rfl <;> simp [hmk]
  have hMatch : ∀ x : S, x.1 ∈ B ↔ x ∈ B_S := fun x ↦ by
    rw [hB_S_mem]
    refine ⟨fun hx ↦ by have := hSide x.1 hx; have := x.2; dsimp [S] at this; omega, fun hEq ↦ ?_⟩
    rcases x with ⟨⟨t, m⟩, _⟩; dsimp at hEq; subst hEq; exact hWall t
  have hSep : ∀ x : S, x ∉ B_S → ∀ y, L1S.Adj x.1 y → y ∈ S ∨ y ∈ B := fun x hx y hadj ↦ by
    have hne : x.1.2 ≠ k := mt (hB_S_mem x).mpr hx
    have hlip := oneSidedSquareXCoord_lipschitz x.1 y hadj
    simp only [oneSidedSquareXCoord_apply] at hlip
    have hxS := x.2; dsimp [S] at hxS ⊢; exact Or.inl (by omega)
  have hv0_mem : (r, k + 1) ∈ S := by dsimp [S]; omega
  have hv0 : e (0, 1) = ⟨(r, k + 1), hv0_mem⟩ := by
    apply Subtype.ext; dsimp [e, oneSidedShiftIso]
    rcases fin2_cases r with rfl | rfl <;> simp [Nat.add_comm]
  have hInd := trappedProbLW_induce_of_sep L1S (S := S) (C := C) (B_G := B) (B_S := B_S)
    (v₀ := ⟨(r, k + 1), hv0_mem⟩) X1S hSep hMatch
    (fun u hu ↦ neighborEnergy_induce_eq (instS := _) L1S S C B B_S hMatch u fun y hadj _ ↦ by
      have hne : u.1.2 ≠ k := mt (hB_S_mem u).mpr hu; have huS := u.2
      have hlip := oneSidedSquareXCoord_lipschitz u.1 y hadj
      simp only [oneSidedSquareXCoord_apply] at hlip; dsimp [S] at huS ⊢; omega) ℓ w
  have hIso := trappedProbLW_map_iso L1S (L1S.induce S) e C biasedWall (0, 1) X1S
    (fun x ↦ X1S x.1) 1 k (Or.inl rfl) (fun ⟨_, _⟩ ↦ by simp [e, oneSidedShiftIso]) ℓ w
  rw [hInd, trappedProbLW_congr_fintype (L1S.induce S)
    (i₂ := instFintypeInduceNeighborSetSquare L1S S) C B_S _ _ ℓ w, ← hv0, hIso,
    biasedUnderProbLW_def]

private def oneSidedToTwoSidedIso (r : Fin 2) (z0 s : ℤ) (hs : s = 1 ∨ s = -1) :
    L1S ≃g L2S.induce {v : Fin 2 × ℤ | if s = 1 then z0 ≤ v.2 else v.2 ≤ z0} where
  toFun v := ⟨(if r = 0 then v.1 else flipRow v.1, s * (v.2 : ℤ) + z0), by
    rcases hs with rfl | rfl <;> dsimp <;> omega⟩
  invFun v := (if r = 0 then v.1.1 else flipRow v.1.1, (s * (v.1.2 - z0)).toNat)
  left_inv := fun ⟨_, _⟩ ↦ by
    rcases hs with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;> simp
  right_inv := fun ⟨⟨_, _⟩, hz⟩ ↦ by
    apply Subtype.ext; dsimp at hz ⊢
    rcases hs with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;> simp at hz ⊢ <;> omega
  map_rel_iff' {a b} := by
    rcases a with ⟨r1, n1⟩; rcases b with ⟨r2, n2⟩
    change L2S.Adj _ _ ↔ L1S.Adj _ _
    simp only [twoSidedSquareLadder_adj, oneSidedSquareLadder_adj]
    rcases hs with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;>
      rcases fin2_cases r1 with rfl | rfl <;> rcases fin2_cases r2 with rfl | rfl <;>
      simp <;> omega

/-- On `twoSidedSquareLadder`, starting at `(r, z0 + s)` (`s = ±1`) with a barrier `B` containing
column `z0` and supported on the non-`s` side of `z0` yields `biasedUnderProbLW C ℓ w`. -/
theorem trappedProbLW_twoSided_wall_transfer (C : ℝ) (r : Fin 2) (z0 s : ℤ)
    (hs : s = 1 ∨ s = -1) (B : Finset (Fin 2 × ℤ)) (hWall : ∀ t : Fin 2, (t, z0) ∈ B)
    (hSide : ∀ v ∈ B, if s = 1 then v.2 ≤ z0 else z0 ≤ v.2) (ℓ w : ℕ) :
    trappedProbLW twoSidedSquareLadder C B (r, z0 + s) twoSidedSquareXCoord ℓ w =
      biasedUnderProbLW C ℓ w := by
  let S : Set (Fin 2 × ℤ) := {v | if s = 1 then z0 ≤ v.2 else v.2 ≤ z0}
  let e := oneSidedToTwoSidedIso r z0 s hs
  let B_S : Finset S := biasedWall.map e.toEquiv.toEmbedding
  have hB_S_mem : ∀ x : S, x ∈ B_S ↔ x.1.2 = z0 := fun ⟨⟨t, z⟩, _⟩ ↦ by
    simp only [B_S, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hzk ↦ ⟨(if r = 0 then t else flipRow t, 0), by simp, ?_⟩⟩
    · rintro ⟨⟨u, m⟩, hm, hEq⟩
      have hm0 : m = 0 := by simpa using hm
      have h2 := congrArg (fun p : S ↦ p.1.2) hEq
      dsimp [e, oneSidedToTwoSidedIso] at h2; subst hm0; omega
    · apply Subtype.ext; dsimp [e, oneSidedToTwoSidedIso]
      rcases fin2_cases r with rfl | rfl <;> simp [hzk]
  have hMatch : ∀ x : S, x.1 ∈ B ↔ x ∈ B_S := fun x ↦ by
    rw [hB_S_mem]
    refine ⟨fun hx ↦ ?_, fun hEq ↦ ?_⟩
    · have h1 := hSide x.1 hx; have h2 := x.2; dsimp [S] at h2
      rcases hs with rfl | rfl <;> simp at h1 h2 <;> omega
    · rcases x with ⟨⟨t, _⟩, _⟩; dsimp at hEq; subst hEq; exact hWall t
  have hSep : ∀ x : S, x ∉ B_S → ∀ y, L2S.Adj x.1 y → y ∈ S ∨ y ∈ B := fun x hx y hadj ↦ by
    have hne : x.1.2 ≠ z0 := mt (hB_S_mem x).mpr hx
    have hlip := twoSidedSquareXCoord_lipschitz x.1 y hadj
    simp only [twoSidedSquareXCoord_apply] at hlip
    have hxS := x.2; dsimp [S] at hxS ⊢
    rcases hs with rfl | rfl <;> simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by omega] at hxS ⊢ <;>
      exact Or.inl (by omega)
  have hv0_mem : (r, z0 + s) ∈ S := by dsimp [S]; rcases hs with rfl | rfl <;> simp
  have hv0 : e (0, 1) = ⟨(r, z0 + s), hv0_mem⟩ := by
    apply Subtype.ext; dsimp [e, oneSidedToTwoSidedIso]
    rcases hs with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;> simp <;> omega
  have hInd := trappedProbLW_induce_of_sep L2S (S := S) (C := C) (B_G := B) (B_S := B_S)
    (v₀ := ⟨(r, z0 + s), hv0_mem⟩) X2S hSep hMatch
    (fun u hu ↦ neighborEnergy_induce_eq (instS := _) L2S S C B B_S hMatch u fun y hadj _ ↦ by
      have hne : u.1.2 ≠ z0 := mt (hB_S_mem u).mpr hu; have huS := u.2
      have hlip := twoSidedSquareXCoord_lipschitz u.1 y hadj
      simp only [twoSidedSquareXCoord_apply] at hlip
      dsimp [S] at huS ⊢; rcases hs with rfl | rfl <;> simp at huS ⊢ <;> omega) ℓ w
  have hIso := trappedProbLW_map_iso L1S (L2S.induce S) e C biasedWall (0, 1) X1S
    (fun x ↦ X2S x.1) s z0 hs (fun ⟨_, _⟩ ↦ by simp [e, oneSidedToTwoSidedIso]) ℓ w
  rw [hInd, trappedProbLW_congr_fintype (L2S.induce S)
    (i₂ := instFintypeInduceNeighborSetSquare L2S S) C B_S _ _ ℓ w, ← hv0, hIso,
    biasedUnderProbLW_def]

/-! ### 2. Prefix-Unrolling Combinators -/

private noncomputable def unrollTerm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) {v₀ u : V}
    (p : G.Walk v₀ u) (m w : ℕ) : ℝ :=
  walkProb G C B p * prefixTrappedProbLW G C xC (B ∪ p.support.dropLast.toFinset) u p m w

private lemma copy_cons_nil {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    (h : G.Adj u v) (hu : u = u') (hv : v = v') (h' : G.Adj u' v') :
    (Walk.cons h .nil).copy hu hv = .cons h' .nil := by
  subst hu; subst hv; rfl

private lemma copy_cons_cons_nil {V : Type*} {G : SimpleGraph V} {u m v u' m' v' : V}
    (h1 : G.Adj u m) (h2 : G.Adj m v) (hu : u = u') (hm : m = m') (hv : v = v')
    (h1' : G.Adj u' m') (h2' : G.Adj m' v') :
    (Walk.cons h1 (.cons h2 .nil)).copy hu hv = .cons h1' (.cons h2' .nil) := by
  subst hu; subst hm; subst hv; rfl

private lemma unrollTerm_copy {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) {v₀ v₀' u u' : V}
    (p : G.Walk v₀ u) (hu : v₀ = v₀') (hv : u = u') (m w : ℕ) :
    unrollTerm G C xC B (p.copy hu hv) m w = unrollTerm G C xC B p m w := by
  subst hu; subst hv; rfl

private lemma dropLast_append_single {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ u u' : V} (p : G.Walk v₀ u) (h : G.Adj u u') :
    (p.append (.cons h .nil)).support.dropLast.toFinset =
      insert u p.support.dropLast.toFinset := by
  have hcat : p.support = p.support.dropLast ++ [u] := by
    have := (List.dropLast_append_getLast (Walk.support_ne_nil p)).symm
    rwa [Walk.getLast_support] at this
  rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
    List.dropLast_concat]
  ext x; simp only [List.mem_toFinset, Finset.mem_insert]
  exact ⟨fun hx ↦ (List.mem_append.mp (hcat ▸ hx)).symm.imp List.mem_singleton.mp id,
    fun hx ↦ hcat.symm ▸ List.mem_append.mpr (hx.symm.imp id List.mem_singleton.mpr)⟩

private lemma barrier_append_single {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (B : Finset V) {v₀ u u' : V} (p : G.Walk v₀ u) (h : G.Adj u u') :
    B ∪ (p.append (.cons h .nil)).support.dropLast.toFinset =
      insert u (B ∪ p.support.dropLast.toFinset) := by
  rw [dropLast_append_single]; ext x; simp

private lemma unrollTerm_nil {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) (v₀ : V) (ℓ w : ℕ) :
    unrollTerm G C xC B (.nil : G.Walk v₀ v₀) ℓ w = trappedProbLW G C B v₀ xC ℓ w := by
  simp [unrollTerm]

private lemma unrollTerm_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) {v₀ u : V}
    (p : G.Walk v₀ u) (hu : u ∉ B ∪ p.support.dropLast.toFinset) (w : ℕ) :
    unrollTerm G C xC B p 0 w =
      if availableNeighbors G (B ∪ p.support.dropLast.toFinset) u = ∅ ∧
          walkWidth G xC p = w then walkProb G C B p else 0 := by
  rw [unrollTerm, prefixTrappedProbLW_zero G C xC hu]; split_ifs <;> ring

private lemma unrollTerm_succ {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) {v₀ u : V}
    (p : G.Walk v₀ u) (hu : u ∉ B ∪ p.support.dropLast.toFinset) (m w : ℕ) :
    unrollTerm G C xC B p (m + 1) w =
      ∑ u' ∈ (availableNeighbors G (B ∪ p.support.dropLast.toFinset) u).attach,
        unrollTerm G C xC B (p.append (.cons ((mem_availableNeighbors G).mp u'.2).1 .nil)) m w := by
  rw [unrollTerm, prefixTrappedProbLW_succ G C xC hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨u', hu'⟩ _ ↦ ?_
  rw [unrollTerm, walkProb_append, walkProb_cons, walkProb_nil, mul_one, barrier_append_single,
    mul_assoc]

private lemma unrollTerm_succ_singleton {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] {C : ℝ} (hC : 0 < C) (xC : V → ℤ) (B : Finset V)
    {v₀ u a : V} (p : G.Walk v₀ u) (hu : u ∉ B ∪ p.support.dropLast.toFinset) (ha : G.Adj u a)
    (hAvail : availableNeighbors G (B ∪ p.support.dropLast.toFinset) u = {a}) (m w : ℕ) :
    unrollTerm G C xC B p (m + 1) w = unrollTerm G C xC B (p.append (.cons ha .nil)) m w := by
  rw [unrollTerm, prefixTrappedProbLW_succ G C xC hu]
  have hSub : (availableNeighbors G (B ∪ p.support.dropLast.toFinset) u).attach =
      {⟨a, by rw [hAvail]; simp⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [hAvail] at hx; exact Finset.mem_singleton.mp hx
  rw [hSub, Finset.sum_singleton, stepProb_singleton G hC _ u a hAvail, one_mul, unrollTerm,
    walkProb_append, walkProb_cons, walkProb_nil, mul_one, stepProb_singleton G hC _ u a hAvail,
    mul_one, barrier_append_single]

private lemma unrollTerm_succ_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) {v₀ u a b : V}
    (p : G.Walk v₀ u) (hu : u ∉ B ∪ p.support.dropLast.toFinset) (hab : a ≠ b)
    (ha : G.Adj u a) (hb : G.Adj u b)
    (hAvail : availableNeighbors G (B ∪ p.support.dropLast.toFinset) u = {a, b}) (m w : ℕ) :
    unrollTerm G C xC B p (m + 1) w =
      unrollTerm G C xC B (p.append (.cons ha .nil)) m w +
        unrollTerm G C xC B (p.append (.cons hb .nil)) m w := by
  rw [unrollTerm_succ G C xC B p hu]
  have hSub : (availableNeighbors G (B ∪ p.support.dropLast.toFinset) u).attach =
      {⟨a, by rw [hAvail]; simp⟩, ⟨b, by rw [hAvail]; simp⟩} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff]
    rw [hAvail] at hx; simpa using hx
  rw [hSub, Finset.sum_pair (by simp [hab])]

private def IsForcedChain {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (B : Finset V) : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := b) _ q =>
      u ∉ B ∧ availableNeighbors G B u = {b} ∧ IsForcedChain G (insert u B) q

@[simp] private lemma isForcedChain_nil {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (B : Finset V) (u : V) :
    IsForcedChain G B (.nil : G.Walk u u) ↔ True := Iff.rfl

private lemma isForcedChain_cons {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (B : Finset V) {u b v : V} (h : G.Adj u b)
    (q : G.Walk b v) :
    IsForcedChain G B (.cons h q) ↔
      u ∉ B ∧ availableNeighbors G B u = {b} ∧ IsForcedChain G (insert u B) q := Iff.rfl

private lemma isForcedChain_westWalkD {d n k : ℕ} (hk : k < n) (B : Finset (Fin 2 × ℕ))
    (hB : ∀ v, v ∈ B ↔ v.2 < d ∨ (v.1 = 0 ∧ v.2 ≤ n + d) ∨
      (v.1 = 1 ∧ k + d < v.2 ∧ v.2 ≤ n + d)) : IsForcedChain L1S B (westWalkD d k) := by
  induction k generalizing B with
  | zero => simp
  | succ m ih =>
    rw [westWalkD_succ, isForcedChain_cons]
    have hNot : (1, m + 1 + d) ∉ B := by rw [hB]; simp
    have hAv : availableNeighbors L1S B (1, m + 1 + d) = {(1, m + d)} := by
      ext ⟨r, j⟩; rcases fin2_cases r with rfl | rfl <;> (simp [mem_availableNeighbors, hB]; omega)
    refine ⟨hNot, hAv, ih (by omega) _ fun ⟨r, j⟩ ↦ ?_⟩
    rcases fin2_cases r with rfl | rfl <;> simp [Finset.mem_insert, hB]; omega

private lemma unrollTerm_of_isForcedChain {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] {C : ℝ} (hC : 0 < C) (xC : V → ℤ) (B : Finset V)
    {v₀ u v : V} (p : G.Walk v₀ u) {q : G.Walk u v}
    (hf : IsForcedChain G (B ∪ p.support.dropLast.toFinset) q) (m w : ℕ) :
    unrollTerm G C xC B p m w =
      if q.length ≤ m then unrollTerm G C xC B (p.append q) (m - q.length) w else 0 := by
  induction q generalizing m with
  | nil => simp
  | @cons a b _ h r ih =>
    rw [isForcedChain_cons] at hf
    cases m with
    | zero =>
      rw [unrollTerm_zero G C xC B p hf.1, ite_false (by simp [hf.2.1]), ite_false (by simp)]
    | succ m' =>
      rw [unrollTerm_succ_singleton G hC xC B p hf.1 h hf.2.1,
        ih (p.append (.cons h .nil)) (by rw [barrier_append_single]; exact hf.2.2) m',
        ← Walk.append_assoc]
      simp only [Walk.cons_append, Walk.nil_append, Walk.length_cons, Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub]

private lemma unrollTerm_of_isTrapped {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (C : ℝ) (xC : V → ℤ) (B : Finset V) {v₀ u : V}
    (p : G.Walk v₀ u) (hTr : IsTrapped G B p) (m w : ℕ) :
    unrollTerm G C xC B p m w =
      if m = 0 ∧ walkWidth G xC p = w then walkProb G C B p else 0 := by
  rcases (isTrapped_iff G).mp hTr with ⟨hPath, hAvB, hDead⟩
  have hu : u ∉ B ∪ p.support.dropLast.toFinset := by
    rw [Finset.mem_union, List.mem_toFinset, mem_dropLast_of_isPath hPath]
    exact fun h ↦ h.elim (hAvB u p.end_mem_support) fun h2 ↦ h2.2 rfl
  have hEmpty : availableNeighbors G (B ∪ p.support.dropLast.toFinset) u = ∅ := by
    ext z; simp only [mem_availableNeighbors, Finset.mem_union, List.mem_toFinset,
      mem_dropLast_of_isPath hPath, Finset.notMem_empty, iff_false, not_and]
    intro hadj hnot
    refine hnot ((hDead z hadj).imp id fun hz ↦ ⟨hz, fun hzu ↦ ?_⟩)
    subst hzu; exact G.loopless.irrefl z hadj
  cases m with
  | zero => rw [unrollTerm_zero G C xC B p hu]; simp [hEmpty]
  | succ m' =>
    rw [unrollTerm_succ G C xC B p hu, ite_false (by simp)]
    exact Finset.sum_eq_zero fun ⟨x, hx⟩ _ ↦ (Finset.notMem_empty x (hEmpty ▸ hx)).elim

private lemma conv_single_eq (prob : ℝ) (L₀ W₀ ℓ w : ℕ) (pU : ℕ → ℕ → ℝ) :
    (if L₀ ≤ ℓ ∧ W₀ ≤ w then prob * pU (ℓ - L₀) (w - W₀) else 0) =
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        (if L₀ = i ∧ W₀ = j then prob else 0) * pU (ℓ - i) (w - j) := by
  split_ifs with h
  · rw [Finset.sum_eq_single L₀
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by rw [ite_false fun h' ↦ hi h'.1.symm, zero_mul])
      (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn),
      Finset.sum_eq_single W₀
      (fun j _ hj ↦ by rw [ite_false fun h' ↦ hj h'.2.symm, zero_mul])
      (fun hn ↦ absurd (Finset.mem_range.mpr (by omega)) hn), ite_true ⟨rfl, rfl⟩]
  · refine (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_).symm
    rw [Finset.mem_range] at hi hj; dsimp
    rw [ite_false fun (hp : L₀ = i ∧ W₀ = j) ↦ h ⟨by omega, by omega⟩, zero_mul]

/-! ### 3. Parametric Renewal Equation on `L*_∞` (`d = 0`) and `\underline{L}*_∞` (`d = 1`) -/

private lemma cut_twistWalkD (C : ℝ) (d n m w : ℕ) :
    unrollTerm L1S C X1S (squareBottomPrefix d 0) (twistWalkD d n) m w =
      if walkWidth L1S X1S (twistWalkD d n) ≤ w then
        walkProb L1S C (squareBottomPrefix d 0) (twistWalkD d n) *
          biasedUnderProbLW C m (w - walkWidth L1S X1S (twistWalkD d n))
      else 0 := by
  set B' := squareBottomPrefix d 0 ∪ (twistWalkD d n).support.dropLast.toFinset
  have hB' : B' = insert (1, n + d) (squareBottomPrefix d (n + 1)) := by
    have hEq : twistWalkD d n = ((eastWalkD d n).append
        (.cons (oneSidedAdj_01 (n + d)) .nil)).append
        (.cons (oneSidedAdj_step 1 (b := n + 1 + d) (Or.inl (by omega))) .nil) := by
      rw [twistWalkD_def, ← Walk.append_assoc]; rfl
    rw [show B' = _ from congrArg (fun q ↦ squareBottomPrefix d 0 ∪ q.support.dropLast.toFinset)
      hEq, barrier_append_single, barrier_append_single, eastWalkD_dropLast_toFinset,
      ← squareBottomPrefix_succ]
  have hMax : walkMaxX L1S X1S (twistWalkD d n) ≤ X1S (1, n + 1 + d) := by
    rw [twistWalkD_maxX]; simp
  have hSep : ∀ x : Fin 2 × ℕ, X1S (1, n + 1 + d) ≤ X1S x → ∀ z, L1S.Adj x z →
      X1S (1, n + 1 + d) ≤ X1S z ∨ z ∈ B' := fun ⟨rx, kx⟩ hx ⟨rz, kz⟩ hadj ↦ by
    simp only [oneSidedSquareXCoord_apply, Nat.cast_le] at hx ⊢
    by_cases hkz : n + 1 + d ≤ kz
    · exact Or.inl hkz
    · refine Or.inr ?_; have hlip := oneSidedSquareXCoord_lipschitz (rx, kx) (rz, kz) hadj
      simp only [oneSidedSquareXCoord_apply] at hlip
      have hEq : kz = n + d := by omega
      rw [hB', Finset.mem_insert, mem_squareBottomPrefix]; subst hEq
      rcases fin2_cases rz with rfl | rfl <;> simp
  have hWall : ∀ t : Fin 2, (t, n + d) ∈ B' := fun t ↦ by
    rw [hB', Finset.mem_insert, mem_squareBottomPrefix]
    rcases fin2_cases t with rfl | rfl <;> simp
  have hSide : ∀ v ∈ B', v.2 ≤ n + d := fun ⟨rv, kv⟩ hv ↦ by
    rw [hB', Finset.mem_insert, mem_squareBottomPrefix] at hv
    rcases hv with h1 | h2 | h3
    · have := congrArg Prod.snd h1; dsimp at this; omega
    · omega
    · omega
  have hTr := trappedProbLW_oneSided_wall_transfer C 1 (n + d) B' hWall hSide m
    (w - walkWidth L1S X1S (twistWalkD d n))
  rw [show (n + d) + 1 = n + 1 + d by omega] at hTr
  rw [unrollTerm, prefixTrappedProbLW_cut_le L1S C X1S (twistWalkD d n) hMax hSep m w, hTr]
  split_ifs <;> ring

private lemma eastSpine_step {C : ℝ} (hC : 0 < C) {d : ℕ} (hd : d = 0 ∨ d = 1) (ℓ w n : ℕ) :
    (if n ≤ ℓ then unrollTerm L1S C X1S (squareBottomPrefix d 0) (eastWalkD d n) (ℓ - n) w else 0) -
      (if n + 1 ≤ ℓ then
        unrollTerm L1S C X1S (squareBottomPrefix d 0) (eastWalkD d (n + 1)) (ℓ - (n + 1)) w
      else 0) =
      (if 1 ≤ n ∧ (hookWalkD d n).length = ℓ ∧ walkWidth L1S X1S (hookWalkD d n) = w then
        walkProb L1S C (squareBottomPrefix d 0) (hookWalkD d n) else 0) +
      (if (twistWalkD d n).length ≤ ℓ ∧ walkWidth L1S X1S (twistWalkD d n) ≤ w then
        walkProb L1S C (squareBottomPrefix d 0) (twistWalkD d n) *
          biasedUnderProbLW C (ℓ - (twistWalkD d n).length)
            (w - walkWidth L1S X1S (twistWalkD d n))
      else 0) := by
  have hu0 : (0, n + d) ∉ squareBottomPrefix d 0 ∪ (eastWalkD d n).support.dropLast.toFinset := by
    rw [eastWalkD_dropLast_toFinset, mem_squareBottomPrefix]; simp
  have hAv0 : availableNeighbors L1S
      (squareBottomPrefix d 0 ∪ (eastWalkD d n).support.dropLast.toFinset) (0, n + d) =
      {(1, n + d), (0, n + 1 + d)} := by
    rw [eastWalkD_dropLast_toFinset]; exact avail_square_bottom d n
  by_cases hn1 : n + 1 ≤ ℓ
  · rw [ite_true (by omega : n ≤ ℓ), ite_true hn1, show ℓ - n = (ℓ - (n + 1)) + 1 by omega,
      unrollTerm_succ_pair L1S C X1S _ (eastWalkD d n) hu0 (by simp) (oneSidedAdj_01 (n + d))
        (oneSidedAdj_step 0 (b := n + 1 + d) (Or.inl (by omega))) hAv0, ← eastWalkD_succ,
      add_sub_cancel_right]
    set pN := (eastWalkD d n).append (.cons (oneSidedAdj_01 (n + d)) .nil)
    have hBN : squareBottomPrefix d 0 ∪ pN.support.dropLast.toFinset =
        squareBottomPrefix d (n + 1) := by
      rw [barrier_append_single, eastWalkD_dropLast_toFinset, squareBottomPrefix_succ]
    have huN : (1, n + d) ∉ squareBottomPrefix d 0 ∪ pN.support.dropLast.toFinset := by
      rw [hBN, mem_squareBottomPrefix]; simp
    cases n with
    | zero =>
      have hAvN : availableNeighbors L1S (squareBottomPrefix d 0 ∪ pN.support.dropLast.toFinset)
          (1, 0 + d) = {(1, 0 + 1 + d)} := by rw [hBN]; exact avail_square_top_zero d
      rw [ite_false (by simp : ¬(1 ≤ 0 ∧ (hookWalkD d 0).length = ℓ ∧
        walkWidth L1S X1S (hookWalkD d 0) = w)), zero_add (ite _ _ _), twistWalkD_length]
      by_cases hℓ2 : 2 ≤ ℓ
      · rw [show ℓ - (0 + 1) = (ℓ - 2) + 1 by omega,
          unrollTerm_succ_singleton L1S hC X1S _ pN huN
            (oneSidedAdj_step 1 (b := 0 + 1 + d) (Or.inl (by omega))) hAvN,
          show pN.append (.cons (oneSidedAdj_step 1 (b := 0 + 1 + d) (Or.inl (by omega))) .nil) =
            twistWalkD d 0 by dsimp only [pN]; rw [twistWalkD_def, ← Walk.append_assoc]; rfl,
          cut_twistWalkD]
        split_ifs with h1 h2 <;> first | rfl | omega
      · rw [show ℓ - (0 + 1) = 0 by omega, unrollTerm_zero L1S C X1S _ pN huN,
          hAvN, ite_false (by simp), ite_false (by omega)]
    | succ k =>
      have hAvN : availableNeighbors L1S (squareBottomPrefix d 0 ∪ pN.support.dropLast.toFinset)
          (1, k + 1 + d) = {(1, k + d), (1, k + 2 + d)} := by
        rw [hBN]; exact avail_square_top_succ d k
      by_cases hℓ3 : k + 3 ≤ ℓ
      · rw [show ℓ - (k + 1 + 1) = (ℓ - (k + 3)) + 1 by omega,
          unrollTerm_succ_pair L1S C X1S _ pN huN (fun h ↦ by have := (Prod.mk.inj h).2; omega)
            (oneSidedAdj_step 1 (b := k + d) (Or.inr (by omega)))
            (oneSidedAdj_step 1 (b := k + 2 + d) (Or.inl (by omega))) hAvN]
        have hTw : pN.append (.cons (oneSidedAdj_step 1 (b := k + 2 + d) (Or.inl (by omega)))
            .nil) = twistWalkD d (k + 1) := by
          dsimp only [pN]; rw [twistWalkD_def, ← Walk.append_assoc]; rfl
        set pW := pN.append (.cons (oneSidedAdj_step 1 (b := k + d) (Or.inr (by omega))) .nil)
        have hBW : squareBottomPrefix d 0 ∪ pW.support.dropLast.toFinset =
            insert (1, k + 1 + d) (squareBottomPrefix d (k + 2)) := by
          rw [barrier_append_single, hBN]
        have hf : IsForcedChain L1S (squareBottomPrefix d 0 ∪ pW.support.dropLast.toFinset)
            (westWalkD d k) := by
          rw [hBW]; refine isForcedChain_westWalkD (Nat.lt_succ_self k) _ fun ⟨r, j⟩ ↦ ?_
          rcases fin2_cases r with rfl | rfl <;>
            (simp [Finset.mem_insert, mem_squareBottomPrefix]; omega)
        have hHk : pW.append (westWalkD d k) = hookWalkD d (k + 1) := by
          dsimp only [pW, pN]; rw [hookWalkD_def, westWalkD_succ, ← Walk.append_assoc,
            ← Walk.append_assoc]; rfl
        have hTr : IsTrapped L1S (squareBottomPrefix d 0) (hookWalkD d (k + 1)) := by
          rcases hd with rfl | rfl
          · simpa [oneSidedHookWalk_def] using oneSidedHookWalk_isTrapped (by omega : 1 ≤ k + 1)
          · simpa [underHookWalk_def] using underHookWalk_isTrapped (by omega : 1 ≤ k + 1)
        rw [hTw, cut_twistWalkD, unrollTerm_of_isForcedChain L1S hC X1S _ pW hf, hHk,
          (westWalkD_props d k).1, unrollTerm_of_isTrapped L1S C X1S _ _ hTr,
          hookWalkD_length, twistWalkD_length]
        congr 1 <;> (split_ifs <;> first | rfl | omega)
      · rw [show ℓ - (k + 1 + 1) = 0 by omega, unrollTerm_zero L1S C X1S _ pN huN,
          hAvN, ite_false (by simp), hookWalkD_length, twistWalkD_length,
          ite_false (fun ⟨_, hL, _⟩ ↦ by omega), ite_false (fun ⟨hL, _⟩ ↦ by omega), add_zero]
  · rw [ite_false hn1, sub_zero, hookWalkD_length, twistWalkD_length]
    by_cases hn0 : n ≤ ℓ
    · rw [ite_true hn0, show ℓ - n = 0 by omega, unrollTerm_zero L1S C X1S _ _ hu0,
        hAv0, ite_false (by simp), ite_false (fun ⟨_, hL, _⟩ ↦ by omega),
        ite_false (fun ⟨hL, _⟩ ↦ by omega), add_zero]
    · rw [ite_false hn0, ite_false (fun ⟨_, hL, _⟩ ↦ by omega),
        ite_false (fun ⟨hL, _⟩ ↦ by omega), add_zero]

private lemma eastSpine_renewal {C : ℝ} (hC : 0 < C) {d : ℕ} (hd : d = 0 ∨ d = 1) (ℓ w : ℕ) :
    trappedProbLW L1S C (squareBottomPrefix d 0) (0, 0 + d) X1S ℓ w =
      (∑ n ∈ Finset.Icc 1 ℓ, if (hookWalkD d n).length = ℓ ∧ walkWidth L1S X1S (hookWalkD d n) = w
        then walkProb L1S C (squareBottomPrefix d 0) (hookWalkD d n) else 0) +
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        (∑ n ∈ Finset.range (i + 1),
          if (twistWalkD d n).length = i ∧ walkWidth L1S X1S (twistWalkD d n) = j then
            walkProb L1S C (squareBottomPrefix d 0) (twistWalkD d n) else 0) *
          biasedUnderProbLW C (ℓ - i) (w - j) := by
  let f : ℕ → ℝ := fun n ↦
    if n ≤ ℓ then unrollTerm L1S C X1S (squareBottomPrefix d 0) (eastWalkD d n) (ℓ - n) w else 0
  have hf0 : f 0 = trappedProbLW L1S C (squareBottomPrefix d 0) (0, 0 + d) X1S ℓ w := by
    simp [f, unrollTerm_nil]
  have hfEnd : f (ℓ + 1) = 0 := by simp [f]
  have hTel0 : f 0 = ∑ n ∈ Finset.range (ℓ + 1), (f n - f (n + 1)) := by
    linarith [Finset.sum_range_sub' f (ℓ + 1), hfEnd]
  rw [← hf0, hTel0]
  simp_rw [f, eastSpine_step hC hd ℓ w, Finset.sum_add_distrib, conv_single_eq]
  congr 1
  · have hEq : Finset.range (ℓ + 1) = insert 0 (Finset.Icc 1 ℓ) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hEq, Finset.sum_insert (by simp), ite_false (by simp), zero_add]
    exact Finset.sum_congr rfl fun n hn ↦ by
      have hn1 := (Finset.mem_Icc.mp hn).1; simp only [hn1, true_and]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1; symm
    have hi' := Finset.mem_range.mp hi
    refine Finset.sum_subset (Finset.range_mono (show i + 1 ≤ ℓ + 1 by omega)) fun n _ hnot ↦ ?_
    exact ite_false fun ⟨hL, _⟩ ↦ hnot (Finset.mem_range.mpr (by
      rw [twistWalkD_length] at hL; omega))

/-- Exact bivariate renewal decomposition for `\underline{p}*_{ℓ, w}(C)` on `\underline{L}*_∞`. -/
theorem biasedUnderProbLW_rec {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    biasedUnderProbLW C ℓ w = biasedUnderHookProb C ℓ w +
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        biasedUnderTwistProb C i j * biasedUnderProbLW C (ℓ - i) (w - j) := by
  have h := eastSpine_renewal hC (Or.inr rfl) ℓ w
  simpa only [squareBottomPrefix_one_zero, zero_add, ← biasedUnderProbLW_def, ← underHookWalk_def,
    ← underTwistWalk_def, ← biasedUnderHookProb_def, ← biasedUnderTwistProb_def] using h

/-- Exact bivariate renewal decomposition for `p*_{ℓ, w}(C)` on `L*_∞`. -/
theorem biasedOneSidedProbLW_rec {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    biasedOneSidedProbLW C ℓ w = biasedOneSidedHookProb C ℓ w +
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        biasedOneSidedTwistProb C i j * biasedUnderProbLW C (ℓ - i) (w - j) := by
  have h := eastSpine_renewal hC (Or.inl rfl) ℓ w
  simpa only [squareBottomPrefix_zero_zero, zero_add, ← biasedOneSidedProbLW_def,
    ← oneSidedHookWalk_def, ← oneSidedTwistWalk_def, ← biasedOneSidedHookProb_def,
    ← biasedOneSidedTwistProb_def] using h

/-! ### 4. Renewal Equation on the Double-Sided Square Ladder `L_∞` and `C = 1` Corollaries -/

private lemma prefixTrappedProbLW_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) {H : SimpleGraph W} [∀ v, Fintype (G.neighborSet v)]
    [∀ w, Fintype (H.neighborSet w)] (e : G ≃g H) (C : ℝ) (xV : V → ℤ) (xW : W → ℤ)
    (s c : ℤ) (hs : s = 1 ∨ s = -1) (hIso : ∀ v, xW (e v) = s * xV v + c)
    (B : Finset V) {v₀ u : V} (hu : u ∉ B) (p : G.Walk v₀ u) (m w : ℕ) :
    prefixTrappedProbLW H C xW (B.map e.toEquiv.toEmbedding) (e.toHom u) (p.map e.toHom) m w =
      prefixTrappedProbLW G C xV B u p m w := by
  induction m generalizing B u p with
  | zero =>
    have heu : e.toHom u ∉ B.map e.toEquiv.toEmbedding :=
      fun hm ↦ hu ((Finset.mem_map' e.toEquiv.toEmbedding).mp hm)
    have hAv : availableNeighbors H (B.map e.toEquiv.toEmbedding) (e.toHom u) =
        (availableNeighbors G B u).map e.toEquiv.toEmbedding := availableNeighbors_map_iso G e B u
    rw [prefixTrappedProbLW_zero H C xW heu, prefixTrappedProbLW_zero G C xV hu, hAv,
      walkWidth_map_isometry G e.toHom xV xW s c hs hIso p]
    simp only [Finset.map_eq_empty]
  | succ m' ih =>
    have heu : e.toHom u ∉ B.map e.toEquiv.toEmbedding :=
      fun hm ↦ hu ((Finset.mem_map' e.toEquiv.toEmbedding).mp hm)
    have hAv : availableNeighbors H (B.map e.toEquiv.toEmbedding) (e.toHom u) =
        (availableNeighbors G B u).map e.toEquiv.toEmbedding := availableNeighbors_map_iso G e B u
    rw [prefixTrappedProbLW_succ H C xW heu, prefixTrappedProbLW_succ G C xV hu]
    symm
    refine Finset.sum_bij (fun x _ ↦ ⟨e x.1, by rw [hAv]; exact Finset.mem_map_of_mem _ x.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)))
      (fun ⟨y, hy⟩ _ ↦ ?_) fun ⟨x, hx⟩ _ ↦ ?_
    · rw [hAv, Finset.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    · dsimp only
      have hstep : stepProb H C (B.map e.toEquiv.toEmbedding) (e.toHom u) (e x) =
          stepProb G C B u x := stepProb_map_iso G e C B u x
      have hxNot : x ∉ insert u B := by
        rcases (mem_availableNeighbors G).mp hx with ⟨hadj, hnotB⟩
        simp [G.ne_of_adj hadj.symm, hnotB]
      have hApp : (p.map e.toHom).append
          (.cons (e.toHom.map_rel ((mem_availableNeighbors G).mp hx).1) .nil) =
          (p.append (.cons ((mem_availableNeighbors G).mp hx).1 .nil)).map e.toHom := by
        rw [Walk.map_append]; rfl
      have ih' : prefixTrappedProbLW H C xW ((insert u B).map e.toEquiv.toEmbedding) (e x)
          ((p.append (.cons ((mem_availableNeighbors G).mp hx).1 .nil)).map e.toHom) m' w =
          prefixTrappedProbLW G C xV (insert u B) x
            (p.append (.cons ((mem_availableNeighbors G).mp hx).1 .nil)) m' w :=
        ih (insert u B) hxNot _
      rw [hstep, show insert (e.toHom u) (B.map e.toEquiv.toEmbedding) =
        (insert u B).map e.toEquiv.toEmbedding by simp [Finset.map_insert], hApp, ih']

private lemma unrollTerm_flipX (C : ℝ) {u u' : Fin 2 × ℤ} (p : L2S.Walk (0, 0) u)
    (hp : p.IsPath) (hu0 : twoSidedFlipXIso.toHom (0, 0) = (0, 0))
    (hu1 : twoSidedFlipXIso.toHom u = u') (m w : ℕ) :
    unrollTerm L2S C X2S ∅ ((p.map twoSidedFlipXIso.toHom).copy hu0 hu1) m w =
      unrollTerm L2S C X2S ∅ p m w := by
  rw [unrollTerm_copy, unrollTerm, unrollTerm]
  have hwp : walkProb L2S C ∅ (p.map twoSidedFlipXIso.toHom) = walkProb L2S C ∅ p := by
    simpa using walkProb_map_iso L2S twoSidedFlipXIso C ∅ p
  set B₁ := (∅ : Finset (Fin 2 × ℤ)) ∪ p.support.dropLast.toFinset
  have hu : u ∉ B₁ := by
    dsimp only [B₁]; rw [Finset.empty_union, List.mem_toFinset, mem_dropLast_of_isPath hp]
    exact fun h ↦ h.2 rfl
  have hB : (∅ : Finset (Fin 2 × ℤ)) ∪ (p.map twoSidedFlipXIso.toHom).support.dropLast.toFinset =
      B₁.map twoSidedFlipXIso.toEquiv.toEmbedding := by
    ext z; simp only [B₁, Finset.empty_union, List.mem_toFinset, Walk.support_map,
      ← List.map_dropLast, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding,
      twoSidedFlipXIso_toHom_apply]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ by
      rw [show twoSidedFlipXIso.toEquiv a = twoSidedFlipXIso a from rfl, twoSidedFlipXIso_apply]
  rw [hwp, hB, prefixTrappedProbLW_map_iso L2S twoSidedFlipXIso C X2S X2S (-1) 0 (Or.inr rfl)
    (fun v ↦ by simp) B₁ hu p m w]

private lemma cut_twoSidedHookWalk (C : ℝ) (n m w : ℕ) :
    unrollTerm L2S C X2S ∅ (twoSidedHookWalk n) m w =
      if walkWidth L2S X2S (twoSidedHookWalk n) ≤ w then
        walkProb L2S C ∅ (twoSidedHookWalk n) *
          biasedUnderProbLW C m (w - walkWidth L2S X2S (twoSidedHookWalk n))
      else 0 := by
  set B' := (∅ : Finset (Fin 2 × ℤ)) ∪ (twoSidedHookWalk n).support.dropLast.toFinset
  have hB' : B' = insert (1, 0)
      (((oneSidedHookWalk n).map oneSidedEmbedHom).support.dropLast.toFinset) := by
    dsimp only [B']
    rw [twoSidedHookWalk_def, barrier_append_single, Finset.empty_union, Walk.support_copy]
  have hMin : X2S (1, -1) ≤ walkMinX L2S X2S (twoSidedHookWalk n) := by
    rw [twoSidedHookWalk_minX]; simp
  have hWall : ∀ t : Fin 2, (t, (0 : ℤ)) ∈ B' := fun t ↦ by
    rw [hB', Finset.mem_insert]; rcases fin2_cases t with rfl | rfl
    · refine Or.inr ?_; rw [List.mem_toFinset, Walk.support_map, ← List.map_dropLast, List.mem_map]
      exact ⟨(0, 0), (mem_dropLast_of_isPath (oneSidedHookWalk_isPath n)).mpr
        ⟨Walk.start_mem_support _, by simp⟩, by simp⟩
    · exact Or.inl rfl
  have hSide : ∀ v ∈ B', if (-1 : ℤ) = 1 then v.2 ≤ 0 else (0 : ℤ) ≤ v.2 := fun ⟨rv, zv⟩ hv ↦ by
    simp only [show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte]
    rw [hB', Finset.mem_insert] at hv; rcases hv with h1 | h2
    · have := congrArg Prod.snd h1; dsimp at this; omega
    · rw [List.mem_toFinset, Walk.support_map, ← List.map_dropLast, List.mem_map] at h2
      rcases h2 with ⟨⟨_, _⟩, _, hEq⟩; have := congrArg Prod.snd hEq; simp at this; omega
  have hSep : ∀ x : Fin 2 × ℤ, X2S x ≤ X2S (1, -1) → ∀ z, L2S.Adj x z →
      X2S z ≤ X2S (1, -1) ∨ z ∈ B' := fun ⟨rx, zx⟩ hx ⟨rz, zz⟩ hadj ↦ by
    simp only [twoSidedSquareXCoord_apply] at hx ⊢
    by_cases hzz : zz ≤ -1
    · exact Or.inl hzz
    · refine Or.inr ?_; have hlip := twoSidedSquareXCoord_lipschitz (rx, zx) (rz, zz) hadj
      simp only [twoSidedSquareXCoord_apply] at hlip
      have h0 : zz = 0 := by omega
      subst h0; exact hWall rz
  have hTr := trappedProbLW_twoSided_wall_transfer C 1 0 (-1) (Or.inr rfl) B' hWall hSide m
    (w - walkWidth L2S X2S (twoSidedHookWalk n))
  simp only [zero_add] at hTr
  rw [unrollTerm, prefixTrappedProbLW_cut_ge L2S C X2S (twoSidedHookWalk n) hMin hSep m w, hTr]
  split_ifs <;> ring

private lemma cut_twoSidedTwistWalk (C : ℝ) (n m w : ℕ) :
    unrollTerm L2S C X2S ∅ (twoSidedTwistWalk n) m w =
      if walkWidth L2S X2S (twoSidedTwistWalk n) ≤ w then
        walkProb L2S C ∅ (twoSidedTwistWalk n) *
          biasedUnderProbLW C m (w - walkWidth L2S X2S (twoSidedTwistWalk n))
      else 0 := by
  set B' := (∅ : Finset (Fin 2 × ℤ)) ∪ (twoSidedTwistWalk n).support.dropLast.toFinset
  have hB' : B' = (insert (1, n + 1) (squareBottomPrefix 0 (n + 2))).map oneSidedEmbedEmb := by
    have h1 : (oneSidedTwistWalk (n + 1)).support.dropLast.toFinset =
        insert (1, n + 1) (squareBottomPrefix 0 (n + 2)) := by
      have hEq : oneSidedTwistWalk (n + 1) =
          ((eastWalkD 0 (n + 1)).append (.cons (oneSidedAdj_01 (n + 1 + 0)) .nil)).append
            (.cons (oneSidedAdj_step 1 (b := n + 1 + 1 + 0) (Or.inl (by omega))) .nil) := by
        rw [oneSidedTwistWalk_def, twistWalkD_def, ← Walk.append_assoc]; rfl
      have h0 := barrier_append_single (squareBottomPrefix 0 0)
        ((eastWalkD 0 (n + 1)).append (.cons (oneSidedAdj_01 (n + 1 + 0)) .nil))
        (oneSidedAdj_step 1 (b := n + 1 + 1 + 0) (Or.inl (by omega)))
      rw [← hEq, squareBottomPrefix_zero_zero, Finset.empty_union] at h0
      rw [h0, Finset.empty_union]
      have h2 := barrier_append_single (squareBottomPrefix 0 0) (eastWalkD 0 (n + 1))
        (oneSidedAdj_01 (n + 1 + 0))
      rw [eastWalkD_dropLast_toFinset, ← squareBottomPrefix_succ, squareBottomPrefix_zero_zero,
        Finset.empty_union] at h2
      simp only [Nat.add_zero] at h2 ⊢; rw [h2]
    ext y; simp only [B', twoSidedTwistWalk_def, Finset.empty_union, Walk.support_copy,
      Walk.support_map, ← List.map_dropLast, List.mem_toFinset, List.mem_map, Finset.mem_map,
      oneSidedEmbedEmb_apply, ← h1]
  have hMax : walkMaxX L2S X2S (twoSidedTwistWalk n) ≤ X2S (1, (n : ℤ) + 2) := by
    rw [twoSidedTwistWalk_maxX]; simp
  have hWall : ∀ t : Fin 2, (t, (n : ℤ) + 1) ∈ B' := fun t ↦ by
    rw [hB', Finset.mem_map]
    refine ⟨(t, n + 1), ?_, by simp⟩
    rcases fin2_cases t with rfl | rfl <;> simp [Finset.mem_insert, mem_squareBottomPrefix]
  have hSide : ∀ v ∈ B', if (1 : ℤ) = 1 then v.2 ≤ (n : ℤ) + 1 else (n : ℤ) + 1 ≤ v.2 :=
    fun v hv ↦ by
      simp only [↓reduceIte]; rw [hB', Finset.mem_map] at hv
      rcases hv with ⟨⟨rv, kv⟩, hkv, rfl⟩
      simp only [Finset.mem_insert, mem_squareBottomPrefix, Prod.mk.injEq,
        oneSidedEmbedEmb_apply, oneSidedEmbedHom_apply] at hkv ⊢
      rcases hkv with ⟨_, rfl⟩ | h | ⟨_, _⟩ <;> omega
  have hSep : ∀ x : Fin 2 × ℤ, X2S (1, (n : ℤ) + 2) ≤ X2S x → ∀ z, L2S.Adj x z →
      X2S (1, (n : ℤ) + 2) ≤ X2S z ∨ z ∈ B' := fun ⟨rx, zx⟩ hx ⟨rz, zz⟩ hadj ↦ by
    simp only [twoSidedSquareXCoord_apply] at hx ⊢
    by_cases hzz : (n : ℤ) + 2 ≤ zz
    · exact Or.inl hzz
    · refine Or.inr ?_; have hlip := twoSidedSquareXCoord_lipschitz (rx, zx) (rz, zz) hadj
      simp only [twoSidedSquareXCoord_apply] at hlip
      have hEq : zz = (n : ℤ) + 1 := by omega
      subst hEq; exact hWall rz
  have hTr := trappedProbLW_twoSided_wall_transfer C 1 ((n : ℤ) + 1) 1 (Or.inl rfl) B' hWall hSide m
    (w - walkWidth L2S X2S (twoSidedTwistWalk n))
  rw [show ((n : ℤ) + 1) + 1 = (n : ℤ) + 2 by ring] at hTr
  rw [unrollTerm, prefixTrappedProbLW_cut_le L2S C X2S (twoSidedTwistWalk n) hMax hSep m w, hTr]
  split_ifs <;> ring

private lemma isForcedChain_map_embed {u v : Fin 2 × ℕ} (B : Finset (Fin 2 × ℕ))
    (q : L1S.Walk u v) (hf : IsForcedChain L1S B q) (hPos : ∀ x ∈ q.support.dropLast, 1 ≤ x.2) :
    IsForcedChain L2S (B.map oneSidedEmbedEmb) (q.map oneSidedEmbedHom) := by
  induction q generalizing B with
  | nil => simp
  | @cons a b _ h r ih =>
    rw [isForcedChain_cons] at hf; rw [support_cons_dropLast] at hPos
    rw [Walk.map_cons, isForcedChain_cons]
    refine ⟨fun hm ↦ hf.1 ((Finset.mem_map' oneSidedEmbedEmb).mp
      (by rwa [oneSidedEmbedEmb_apply])), ?_, ?_⟩
    · rw [avail_map_embed_of_pos B (hPos a List.mem_cons_self), hf.2.1]; simp
    · have hins : insert (oneSidedEmbedHom a) (B.map oneSidedEmbedEmb) =
          (insert a B).map oneSidedEmbedEmb := by simp [Finset.map_insert]
      rw [hins]; exact ih (insert a B) hf.2.2 fun x hx ↦ hPos x (List.mem_cons_of_mem a hx)

private lemma twoSidedEastSpine_step {C : ℝ} (hC : 0 < C) (ℓ w k : ℕ) :
    (if k + 1 ≤ ℓ then
      unrollTerm L2S C X2S ∅ ((eastWalkD 0 (k + 1)).map oneSidedEmbedHom) (ℓ - (k + 1)) w else 0) -
    (if k + 2 ≤ ℓ then
      unrollTerm L2S C X2S ∅ ((eastWalkD 0 (k + 2)).map oneSidedEmbedHom) (ℓ - (k + 2)) w else 0) =
      (if (twoSidedHookWalk (k + 1)).length ≤ ℓ ∧ walkWidth L2S X2S (twoSidedHookWalk (k + 1)) ≤ w
        then walkProb L2S C ∅ (twoSidedHookWalk (k + 1)) *
          biasedUnderProbLW C (ℓ - (twoSidedHookWalk (k + 1)).length)
            (w - walkWidth L2S X2S (twoSidedHookWalk (k + 1))) else 0) +
      (if (twoSidedTwistWalk k).length ≤ ℓ ∧ walkWidth L2S X2S (twoSidedTwistWalk k) ≤ w then
        walkProb L2S C ∅ (twoSidedTwistWalk k) *
          biasedUnderProbLW C (ℓ - (twoSidedTwistWalk k).length)
            (w - walkWidth L2S X2S (twoSidedTwistWalk k)) else 0) := by
  set pE := (eastWalkD 0 (k + 1)).map oneSidedEmbedHom
  have hBE : (∅ : Finset (Fin 2 × ℤ)) ∪ pE.support.dropLast.toFinset =
      (squareBottomPrefix 0 (k + 1)).map oneSidedEmbedEmb := by
    rw [Finset.empty_union, map_embed_eastWalk_dropLast]
  have huE : oneSidedEmbedHom (0, k + 1 + 0) ∉ ∅ ∪ pE.support.dropLast.toFinset := by
    rw [hBE, ← oneSidedEmbedEmb_apply, Finset.mem_map' oneSidedEmbedEmb, mem_squareBottomPrefix]
    simp
  have hAvE : availableNeighbors L2S (∅ ∪ pE.support.dropLast.toFinset)
      (oneSidedEmbedHom (0, k + 1 + 0)) =
      {oneSidedEmbedHom (1, k + 1 + 0), oneSidedEmbedHom (0, k + 1 + 1 + 0)} := by
    rw [hBE, avail_map_embed_of_pos _ (by simp), avail_square_bottom 0 (k + 1)]; simp
  have hadjN := oneSidedEmbedHom.map_rel (oneSidedAdj_01 (k + 1 + 0))
  have hadjE := oneSidedEmbedHom.map_rel (oneSidedAdj_step 0 (a := k + 1 + 0) (b := k + 1 + 1 + 0)
    (Or.inl (by omega)))
  by_cases hk2 : k + 2 ≤ ℓ
  · rw [ite_true (by omega : k + 1 ≤ ℓ), ite_true hk2, show ℓ - (k + 1) = (ℓ - (k + 2)) + 1 by
        omega, unrollTerm_succ_pair L2S C X2S ∅ pE huE (by simp) hadjN hadjE hAvE,
      show pE.append (.cons hadjE .nil) = (eastWalkD 0 (k + 2)).map oneSidedEmbedHom by
        rw [eastWalkD_succ 0 (k + 1), Walk.map_append]; rfl, add_sub_cancel_right]
    set pN := pE.append (.cons hadjN .nil)
    have hBN : (∅ : Finset (Fin 2 × ℤ)) ∪ pN.support.dropLast.toFinset =
        (squareBottomPrefix 0 (k + 2)).map oneSidedEmbedEmb := by
      rw [barrier_append_single, hBE, squareBottomPrefix_succ 0 (k + 1), Finset.map_insert,
        oneSidedEmbedEmb_apply]
    have huN : oneSidedEmbedHom (1, k + 1 + 0) ∉ ∅ ∪ pN.support.dropLast.toFinset := by
      rw [hBN, ← oneSidedEmbedEmb_apply, Finset.mem_map' oneSidedEmbedEmb, mem_squareBottomPrefix]
      simp
    have hAvN : availableNeighbors L2S (∅ ∪ pN.support.dropLast.toFinset)
        (oneSidedEmbedHom (1, k + 1 + 0)) =
        {oneSidedEmbedHom (1, k + 0), oneSidedEmbedHom (1, k + 2 + 0)} := by
      rw [hBN, avail_map_embed_of_pos _ (by simp), avail_square_top_succ 0 k]; simp
    have hadjW1 := oneSidedEmbedHom.map_rel (oneSidedAdj_step 1 (a := k + 1 + 0) (b := k + 0)
      (Or.inr (by omega)))
    have hadjE1 := oneSidedEmbedHom.map_rel (oneSidedAdj_step 1 (a := k + 1 + 0) (b := k + 2 + 0)
      (Or.inl (by omega)))
    by_cases hk3 : k + 3 ≤ ℓ
    · rw [show ℓ - (k + 2) = (ℓ - (k + 3)) + 1 by omega,
        unrollTerm_succ_pair L2S C X2S ∅ pN huN
          (fun h ↦ by simp only [oneSidedEmbedHom_apply, Prod.mk.injEq] at h; omega)
          hadjW1 hadjE1 hAvN]
      have hTwTerm : unrollTerm L2S C X2S ∅ (pN.append (.cons hadjE1 .nil)) (ℓ - (k + 3)) w =
          unrollTerm L2S C X2S ∅ (twoSidedTwistWalk k) (ℓ - (k + 3)) w := by
        rw [twoSidedTwistWalk_def, unrollTerm_copy]
        refine congrArg (fun q ↦ unrollTerm L2S C X2S ∅ q (ℓ - (k + 3)) w) ?_
        dsimp only [pN, pE]
        rw [oneSidedTwistWalk_def, twistWalkD_def, Walk.map_append, ← Walk.append_assoc]; rfl
      rw [hTwTerm, cut_twoSidedTwistWalk]
      set pW := pN.append (.cons hadjW1 .nil)
      have hBW : (∅ : Finset (Fin 2 × ℤ)) ∪ pW.support.dropLast.toFinset =
          (insert (1, k + 1 + 0) (squareBottomPrefix 0 (k + 2))).map oneSidedEmbedEmb := by
        rw [barrier_append_single, hBN, Finset.map_insert, oneSidedEmbedEmb_apply]
      have hWestPos : ∀ x ∈ (westWalkD 0 k).support.dropLast, 1 ≤ x.2 := fun x hx ↦ by
        rw [mem_dropLast_of_isPath (westWalkD_props 0 k).2.1] at hx
        rcases x with ⟨rx, mx⟩
        rcases ((westWalkD_props 0 k).2.2.1 (rx, mx)).mp hx.1 with ⟨rfl, _, _⟩
        exact Nat.pos_of_ne_zero fun hm0 ↦ hx.2 (Prod.ext rfl hm0)
      have hfW : IsForcedChain L2S (∅ ∪ pW.support.dropLast.toFinset)
          ((westWalkD 0 k).map oneSidedEmbedHom) := by
        rw [hBW]; refine isForcedChain_map_embed _ _ (isForcedChain_westWalkD (Nat.lt_succ_self k) _
          fun ⟨r, j⟩ ↦ ?_) hWestPos
        rcases fin2_cases r with rfl | rfl <;>
          (simp [Finset.mem_insert, mem_squareBottomPrefix]; omega)
      have hAppH : pW.append ((westWalkD 0 k).map oneSidedEmbedHom) =
          (oneSidedHookWalk (k + 1)).map oneSidedEmbedHom := by
        dsimp only [pW, pN, pE]
        rw [oneSidedHookWalk_def, hookWalkD_def, westWalkD_succ, Walk.map_append, Walk.map_cons,
          Walk.map_cons, ← Walk.append_assoc, ← Walk.append_assoc]; rfl
      rw [unrollTerm_of_isForcedChain L2S hC X2S ∅ pW hfW, hAppH, Walk.length_map,
        (westWalkD_props 0 k).1]
      let pH : L2S.Walk (0, 0) (1, 0) :=
        ((oneSidedHookWalk (k + 1)).map oneSidedEmbedHom).copy (by simp) (by simp)
      have hpHTerm : ∀ m, unrollTerm L2S C X2S ∅
          ((oneSidedHookWalk (k + 1)).map oneSidedEmbedHom) m w =
          unrollTerm L2S C X2S ∅ pH m w := fun m ↦
        (unrollTerm_copy L2S C X2S ∅ _ _ _ m w).symm
      have huH : ((1 : Fin 2), (0 : ℤ)) ∉ (∅ : Finset (Fin 2 × ℤ)) ∪
          pH.support.dropLast.toFinset := by
        rw [Finset.empty_union, List.mem_toFinset, Walk.support_copy, Walk.support_map,
          ← List.map_dropLast, List.mem_map]
        rintro ⟨⟨rx, mx⟩, hx, hEq⟩
        rw [mem_dropLast_of_isPath (oneSidedHookWalk_isPath (k + 1))] at hx
        exact hx.2 (oneSidedEmbedHom_injective (hEq.trans (by simp)))
      have hAvH : availableNeighbors L2S (∅ ∪ pH.support.dropLast.toFinset) (1, 0) = {(1, -1)} := by
        rw [Finset.empty_union, Walk.support_copy]; exact avail_twoSided_hook_end k
      congr 1
      · by_cases hkL : 2 * k + 4 ≤ ℓ
        · rw [ite_true (by omega : k ≤ ℓ - (k + 3)), hpHTerm,
            show ℓ - (k + 3) - k = (ℓ - (2 * k + 4)) + 1 by omega]
          have hpHEq : pH.append (.cons (twoSidedAdj_0_neg1 1) .nil) =
              twoSidedHookWalk (k + 1) := by rw [twoSidedHookWalk_def]
          rw [unrollTerm_succ_singleton L2S hC X2S ∅ pH huH (twoSidedAdj_0_neg1 1) hAvH, hpHEq,
            cut_twoSidedHookWalk, twoSidedHookWalk_length]
          split_ifs <;> first | rfl | omega
        · by_cases hkM : k ≤ ℓ - (k + 3)
          · rw [ite_true hkM, hpHTerm, show ℓ - (k + 3) - k = 0 by omega,
              unrollTerm_zero L2S C X2S ∅ pH huH, hAvH, ite_false (by simp),
              twoSidedHookWalk_length, ite_false (fun ⟨hL, _⟩ ↦ by omega)]
          · rw [ite_false hkM, twoSidedHookWalk_length, ite_false (fun ⟨hL, _⟩ ↦ by omega)]
      · rw [twoSidedTwistWalk_length]; split_ifs <;> first | rfl | omega
    · rw [show ℓ - (k + 2) = 0 by omega, unrollTerm_zero L2S C X2S ∅ pN huN, hAvN,
        ite_false (by simp), twoSidedHookWalk_length, twoSidedTwistWalk_length,
        ite_false (fun ⟨hL, _⟩ ↦ by omega), ite_false (fun ⟨hL, _⟩ ↦ by omega), add_zero]
  · rw [ite_false hk2, sub_zero, twoSidedHookWalk_length, twoSidedTwistWalk_length]
    by_cases hk1 : k + 1 ≤ ℓ
    · rw [ite_true hk1, show ℓ - (k + 1) = 0 by omega, unrollTerm_zero L2S C X2S ∅ pE huE, hAvE,
        ite_false (by simp), ite_false (fun ⟨hL, _⟩ ↦ by omega),
        ite_false (fun ⟨hL, _⟩ ↦ by omega), add_zero]
    · rw [ite_false hk1, ite_false (fun ⟨hL, _⟩ ↦ by omega),
        ite_false (fun ⟨hL, _⟩ ↦ by omega), add_zero]

/-- Exact bivariate renewal decomposition for `p_{ℓ, w}(C)` on `L_∞`. -/
theorem biasedDoubleProbLW_rec {C : ℝ} (hC : 0 < C) (ℓ w : ℕ) :
    biasedDoubleProbLW C ℓ w =
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        (biasedDoubleHookProb C i j + biasedDoubleTwistProb C i j) *
          biasedUnderProbLW C (ℓ - i) (w - j) := by
  let termH (n : ℕ) : ℝ :=
    if (twoSidedHookWalk n).length ≤ ℓ ∧ walkWidth L2S X2S (twoSidedHookWalk n) ≤ w then
      walkProb L2S C ∅ (twoSidedHookWalk n) *
        biasedUnderProbLW C (ℓ - (twoSidedHookWalk n).length)
          (w - walkWidth L2S X2S (twoSidedHookWalk n)) else 0
  let termHW (n : ℕ) : ℝ :=
    if (twoSidedHookWalkWest n).length ≤ ℓ ∧ walkWidth L2S X2S (twoSidedHookWalkWest n) ≤ w then
      walkProb L2S C ∅ (twoSidedHookWalkWest n) *
        biasedUnderProbLW C (ℓ - (twoSidedHookWalkWest n).length)
          (w - walkWidth L2S X2S (twoSidedHookWalkWest n)) else 0
  let termT (n : ℕ) : ℝ :=
    if (twoSidedTwistWalk n).length ≤ ℓ ∧ walkWidth L2S X2S (twoSidedTwistWalk n) ≤ w then
      walkProb L2S C ∅ (twoSidedTwistWalk n) *
        biasedUnderProbLW C (ℓ - (twoSidedTwistWalk n).length)
          (w - walkWidth L2S X2S (twoSidedTwistWalk n)) else 0
  let termTW (n : ℕ) : ℝ :=
    if (twoSidedTwistWalkWest n).length ≤ ℓ ∧ walkWidth L2S X2S (twoSidedTwistWalkWest n) ≤ w then
      walkProb L2S C ∅ (twoSidedTwistWalkWest n) *
        biasedUnderProbLW C (ℓ - (twoSidedTwistWalkWest n).length)
          (w - walkWidth L2S X2S (twoSidedTwistWalkWest n)) else 0
  have hHW_eq : ∀ n, termHW n = termH n := fun n ↦ by
    simp only [termHW, termH, twoSidedHookWalkWest_length, twoSidedHookWalk_length,
      twoSidedHookWalkWest_width, twoSidedHookWalk_width, twoSidedHookWalkWest_walkProb]
  have hTW_eq : ∀ n, termTW n = termT n := fun n ↦ by
    simp only [termTW, termT, twoSidedTwistWalkWest_length, twoSidedTwistWalk_length,
      twoSidedTwistWalkWest_width, twoSidedTwistWalk_width, twoSidedTwistWalkWest_walkProb]
  have hSum : biasedDoubleProbLW C ℓ w =
      ∑ n ∈ Finset.range (ℓ + 1), ((termH n + termHW n) + (termT n + termTW n)) := by
    let nil0 : L2S.Walk (0, 0) (0, 0) := .nil
    rw [biasedDoubleProbLW_def, ← unrollTerm_nil L2S C X2S ∅ (0, 0) ℓ w]
    change unrollTerm L2S C X2S ∅ nil0 ℓ w = _
    cases ℓ with
    | zero =>
      rw [unrollTerm_zero L2S C X2S ∅ nil0 (by simp [nil0])]
      simp [nil0, avail_twoSided_origin, termH, termHW, termT, termTW]
    | succ m =>
      rw [unrollTerm_succ L2S C X2S ∅ nil0 (by simp [nil0])]
      have hSub : (availableNeighbors L2S (∅ ∪ nil0.support.dropLast.toFinset) (0, 0)).attach =
          {⟨(1, 0), by simp [nil0, avail_twoSided_origin]⟩,
           ⟨(0, -1), by simp [nil0, avail_twoSided_origin]⟩,
           ⟨(0, 1), by simp [nil0, avail_twoSided_origin]⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]; simpa [nil0, avail_twoSided_origin] using hx
      rw [hSub, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
      simp only [nil0, Walk.nil_append]
      have hN : unrollTerm L2S C X2S ∅ (.cons (twoSidedAdj_01 0) .nil) m w =
          termH 0 + termHW 0 := by
        set p0 := Walk.cons (twoSidedAdj_01 0) .nil
        have hB0 : (∅ : Finset (Fin 2 × ℤ)) ∪ p0.support.dropLast.toFinset = {(0, 0)} := by rfl
        have hu0 : ((1 : Fin 2), (0 : ℤ)) ∉ ∅ ∪ p0.support.dropLast.toFinset := by rw [hB0]; simp
        have hAv0 : availableNeighbors L2S (∅ ∪ p0.support.dropLast.toFinset) (1, 0) =
            {(1, -1), (1, 1)} := by rw [hB0]; exact avail_twoSided_origin_top
        cases m with
        | zero =>
          rw [unrollTerm_zero L2S C X2S ∅ p0 hu0, hAv0, ite_false (by simp)]
          simp [termH, termHW]
        | succ m' =>
          rw [unrollTerm_succ_pair L2S C X2S ∅ p0 hu0 (by simp) (twoSidedAdj_0_neg1 1)
            (twoSidedAdj_0_pos1 1) hAv0]
          have h0E : twoSidedHookWalk 0 = p0.append (.cons (twoSidedAdj_0_neg1 1) .nil) := by
            rw [twoSidedHookWalk_def]
            refine congrArg (fun q : L2S.Walk (0, 0) (1, 0) ↦
              q.append (.cons (twoSidedAdj_0_neg1 1) .nil)) ?_
            rw [oneSidedHookWalk_def, hookWalkD_def, eastWalkD_zero, westWalkD_zero,
              Walk.nil_append, Walk.map_cons, Walk.map_nil]
            exact copy_cons_nil _ _ _ (twoSidedAdj_01 0)
          have h0W : twoSidedHookWalkWest 0 = p0.append (.cons (twoSidedAdj_0_pos1 1) .nil) := by
            rw [twoSidedHookWalkWest_def, h0E]; dsimp only [p0]
            rw [Walk.cons_append, Walk.nil_append, Walk.map_cons, Walk.map_cons, Walk.map_nil]
            exact copy_cons_cons_nil _ _ _ (by simp) _ (twoSidedAdj_01 0) (twoSidedAdj_0_pos1 1)
          have h0WTerm : unrollTerm L2S C X2S ∅ (twoSidedHookWalkWest 0) m' w =
              unrollTerm L2S C X2S ∅ (twoSidedHookWalk 0) m' w := by
            rw [twoSidedHookWalkWest_def]
            exact unrollTerm_flipX C (twoSidedHookWalk 0) (twoSidedHookWalk_isPath 0) _ _ m' w
          rw [← h0E, ← h0W, h0WTerm, cut_twoSidedHookWalk, hHW_eq 0]
          simp only [termH, twoSidedHookWalk_length, mul_zero, zero_add,
            show m' + 1 + 1 - 2 = m' by omega, show (2 ≤ m' + 1 + 1) = True from eq_true (by omega),
            true_and]
      let fE : ℕ → ℝ := fun k ↦
        if k + 1 ≤ m + 1 then
          unrollTerm L2S C X2S ∅ ((eastWalkD 0 (k + 1)).map oneSidedEmbedHom) (m + 1 - (k + 1)) w
        else 0
      have hfE0 : fE 0 = unrollTerm L2S C X2S ∅ (.cons (twoSidedAdj_0_pos1 0) .nil) m w := by
        dsimp only [fE]
        rw [ite_true (by omega), show m + 1 - (0 + 1) = m by omega,
          ← unrollTerm_copy L2S C X2S ∅ _ (by simp : oneSidedEmbedHom (0, 0 + 0) = (0, 0))
            (by simp : oneSidedEmbedHom (0, 0 + 1 + 0) = (0, 1)) m w]
        refine congrArg (fun q ↦ unrollTerm L2S C X2S ∅ q m w) ?_
        rw [eastWalkD_succ, eastWalkD_zero, Walk.nil_append, Walk.map_cons, Walk.map_nil]
        exact copy_cons_nil _ _ _ (twoSidedAdj_0_pos1 0)
      have hfEEnd : fE (m + 1) = 0 := by simp [fE]
      have hEast : unrollTerm L2S C X2S ∅ (.cons (twoSidedAdj_0_pos1 0) .nil) m w =
          ∑ k ∈ Finset.range (m + 1), (termH (k + 1) + termT k) := by
        have hTelE : fE 0 = ∑ k ∈ Finset.range (m + 1), (fE k - fE (k + 1)) := by
          linarith [Finset.sum_range_sub' fE (m + 1), hfEEnd]
        rw [← hfE0, hTelE]
        exact Finset.sum_congr rfl fun k _ ↦ twoSidedEastSpine_step hC (m + 1) w k
      have hWest : unrollTerm L2S C X2S ∅ (.cons (twoSidedAdj_0_neg1 0) .nil) m w =
          unrollTerm L2S C X2S ∅ (.cons (twoSidedAdj_0_pos1 0) .nil) m w := by
        have hFlip1 : ((Walk.cons (twoSidedAdj_0_pos1 0) .nil).map twoSidedFlipXIso.toHom).copy
            (by simp) (by simp) = Walk.cons (twoSidedAdj_0_neg1 0) .nil := by
          rw [Walk.map_cons, Walk.map_nil]
          exact copy_cons_nil _ _ _ (twoSidedAdj_0_neg1 0)
        rw [← hFlip1]
        exact unrollTerm_flipX C (.cons (twoSidedAdj_0_pos1 0) .nil)
          (by rw [Walk.isPath_def]; simp) _ _ m w
      have hSplitH : ∑ n ∈ Finset.range (m + 2), termH n =
          termH 0 + ∑ k ∈ Finset.range (m + 1), termH (k + 1) := by
        rw [Finset.sum_range_succ', add_comm]
      have hDropT : ∑ n ∈ Finset.range (m + 2), termT n =
          ∑ k ∈ Finset.range (m + 1), termT k := by
        rw [Finset.sum_range_succ, show termT (m + 1) = 0 by
            dsimp only [termT]; rw [twoSidedTwistWalk_length, ite_false (by omega)], add_zero]
      simp_rw [hHW_eq, hTW_eq]
      rw [hN, hWest, hEast, hHW_eq 0]
      simp only [Finset.sum_add_distrib, hSplitH, hDropT]; ring
  rw [hSum]
  simp_rw [termH, termHW, termT, termTW, conv_single_eq]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← add_mul, ← Finset.sum_mul]; congr 1
  rw [Finset.sum_add_distrib, biasedDoubleHookProb_def, biasedDoubleTwistProb_def]
  rw [Finset.mem_range] at hi
  congr 1 <;> symm <;> refine Finset.sum_subset
    (Finset.range_mono (show i + 1 ≤ ℓ + 1 by omega)) fun n _ hnot ↦ ?_
  · rw [ite_false (fun ⟨hL, _⟩ ↦ hnot (Finset.mem_range.mpr (by
      rw [twoSidedHookWalk_length] at hL; omega))),
      ite_false (fun ⟨hL, _⟩ ↦ hnot (Finset.mem_range.mpr (by
      rw [twoSidedHookWalkWest_length] at hL; omega))), add_zero]
  · rw [ite_false (fun ⟨hL, _⟩ ↦ hnot (Finset.mem_range.mpr (by
      rw [twoSidedTwistWalk_length] at hL; omega))),
      ite_false (fun ⟨hL, _⟩ ↦ hnot (Finset.mem_range.mpr (by
      rw [twoSidedTwistWalkWest_length] at hL; omega))), add_zero]

/-- Unbiased (`C = 1`) bivariate renewal equation on `oneSidedSquareLadder`. -/
theorem oneSidedSquareProbLW_rec (ℓ w : ℕ) :
    oneSidedSquareProbLW ℓ w = oneSidedHookProb ℓ w +
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        oneSidedTwistProb i j * oneSidedSquareProbLW (ℓ - i) (w - j) := by
  simp_rw [oneSidedSquareProbLW_def, oneSidedHookProb_def, oneSidedTwistProb_def,
    ← oneSidedSquareProbLW_def]
  rw [oneSidedSquareProbLW_def, biasedOneSidedProbLW_rec one_pos ℓ w]
  simp_rw [biasedUnderProbLW_one]

/-- Unbiased (`C = 1`) bivariate renewal equation on `twoSidedSquareLadder`. -/
theorem twoSidedSquareProbLW_rec (ℓ w : ℕ) :
    twoSidedSquareProbLW ℓ w =
      ∑ i ∈ Finset.range (ℓ + 1), ∑ j ∈ Finset.range (w + 1),
        (twoSidedHookProb i j + twoSidedTwistProb i j) * oneSidedSquareProbLW (ℓ - i) (w - j) := by
  rw [twoSidedSquareProbLW_def, biasedDoubleProbLW_rec one_pos ℓ w]
  simp_rw [twoSidedHookProb_def, twoSidedTwistProb_def, biasedUnderProbLW_one]

end Papers.arxiv_2207_00539
