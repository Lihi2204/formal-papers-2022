/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_06385.InfiniteCurvature

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Finite Tori and Zero-Curvature Planar Tilings (`arXiv:2201.06385v3`)

Formalization of the finite torus approximations (`squareTorus`, `triTorus`, `hexTorus`), zero
resistance curvature of the three infinite regular planar tilings (§4.1 L342), and the joint
intended-domain witness across all four infinite constant-curvature graph families of Devriendt &
Lambiotte, *Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`).

## Main declarations

- **Finite periodic tori**:
  `Papers.arxiv_2201_06385.squareTorus`,
  `Papers.arxiv_2201_06385.squareTorus_adj`,
  `Papers.arxiv_2201_06385.triTorus`,
  `Papers.arxiv_2201_06385.triTorus_adj`,
  `Papers.arxiv_2201_06385.hexTorus`,
  `Papers.arxiv_2201_06385.hexTorus_adj`.
- **Zero curvature — infinite planar tilings (§4.1 L342)**:
  `Papers.arxiv_2201_06385.freeRelativeResistance_intLatticeGraph_two`,
  `Papers.arxiv_2201_06385.freeEffectiveResistance_intLatticeGraph_two`,
  `Papers.arxiv_2201_06385.freeNodeCurvature_intLatticeGraph_two`,
  `Papers.arxiv_2201_06385.freeLinkCurvature_intLatticeGraph_two`,
  `Papers.arxiv_2201_06385.freeRelativeResistance_triangularLatticeGraph`,
  `Papers.arxiv_2201_06385.freeEffectiveResistance_triangularLatticeGraph`,
  `Papers.arxiv_2201_06385.freeNodeCurvature_triangularLatticeGraph`,
  `Papers.arxiv_2201_06385.freeLinkCurvature_triangularLatticeGraph`,
  `Papers.arxiv_2201_06385.freeRelativeResistance_hexGraph`,
  `Papers.arxiv_2201_06385.freeEffectiveResistance_hexGraph`,
  `Papers.arxiv_2201_06385.freeNodeCurvature_hexGraph`,
  `Papers.arxiv_2201_06385.freeLinkCurvature_hexGraph`,
  `Papers.arxiv_2201_06385.exists_constant_curvature_lattice_witness`.

## Source correspondence

`main_arXiv.tex` (§4.1 L342, L344).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork

/-! ### 5. Finite Tori and Induced Subgraph Embeddings -/

section FiniteTori

private lemma fin_mk_add_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) {a b : ℕ} (ha : a < N) (hb : b < N)
    (h : b = a + 1) : (⟨b, hb⟩ : Fin N) = ⟨a, ha⟩ + 1 := by
  subst h; apply Fin.ext
  simp [Fin.val_add, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : 1 < N)]

private lemma fin_mk_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (⟨1, by omega⟩ : Fin N) = 1 :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < N)])

private lemma fin_one_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (1 : Fin N) ≠ 0 := by
  rw [← fin_mk_one hN]
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_zero] at hval
  omega

private lemma fin_neg_one_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (-1 : Fin N) ≠ 0 :=
  fun h ↦ fin_one_ne_zero hN (neg_eq_zero.mp h)

private lemma fin_add_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : Fin N) : x + 1 ≠ x :=
  fun h ↦ fin_one_ne_zero hN (add_eq_left.mp h)

private lemma fin_sub_one_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : Fin N) : x - 1 ≠ x :=
  fun h ↦ fin_one_ne_zero hN (sub_eq_self.mp h)

private lemma fin_add_one_ne_sub_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (x : Fin N) :
    x + 1 ≠ x - 1 := by
  intro h
  have h11 : (1 : Fin N) + 1 = 0 := by
    have hx : (x + 1) - (x - 1) = 0 := sub_eq_zero.mpr h
    have heq : (x + 1) - (x - 1) = (1 : Fin N) + 1 := by abel
    rwa [heq] at hx
  have hmk2 : (⟨2, by omega⟩ : Fin N) = 1 + 1 := by
    have hstep := fin_mk_add_one (N := N) (a := 1) (b := 2) (by omega) (by omega) (by omega) rfl
    rwa [fin_mk_one (by omega)] at hstep
  rw [← hmk2] at h11
  have hval := congrArg Fin.val h11
  simp only [Fin.val_zero] at hval
  omega

private lemma fin_one_ne_neg_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) : (1 : Fin N) ≠ -1 := by
  intro h; exact fin_add_one_ne_sub_one hN 0 (by simpa using h)

private lemma fin_sub_eq_one_iff {N : ℕ} [NeZero N] (a b : Fin N) :
    b - a = 1 ↔ b = a + 1 := by
  rw [sub_eq_iff_eq_add, add_comm 1 a]

private lemma fin_sub_eq_neg_one_iff {N : ℕ} [NeZero N] (a b : Fin N) :
    b - a = -1 ↔ a = b + 1 := by
  rw [← neg_inj, neg_sub, neg_neg, sub_eq_iff_eq_add, add_comm 1 b]

private def torusGrid (N : ℕ) (dirs : Finset (Fin N × Fin N)) :
    SimpleGraph (Fin N × Fin N) where
  Adj u v := u ≠ v ∧ (v.1 - u.1, v.2 - u.2) ∈ dirs ∧ (u.1 - v.1, u.2 - v.2) ∈ dirs
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma torusGrid_adj_iff {N : ℕ} [NeZero N] {dirs : Finset (Fin N × Fin N)}
    (hsymm : ∀ a b : Fin N, (a, b) ∈ dirs → (-a, -b) ∈ dirs) {u v : Fin N × Fin N} :
    (torusGrid N dirs).Adj u v ↔ u ≠ v ∧ (v.1 - u.1, v.2 - u.2) ∈ dirs :=
  ⟨fun ⟨hne, h, _⟩ ↦ ⟨hne, h⟩,
   fun ⟨hne, h⟩ ↦ ⟨hne, h, by simpa [neg_sub] using hsymm _ _ h⟩⟩

private lemma torusGrid_connected {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    {dirs : Finset (Fin N × Fin N)} (hsymm : ∀ a b : Fin N, (a, b) ∈ dirs → (-a, -b) ∈ dirs)
    (h10 : ((1 : Fin N), 0) ∈ dirs) (h01 : (0, (1 : Fin N)) ∈ dirs) :
    (torusGrid N dirs).Connected := by
  have hx : ∀ (k : ℕ) (hk : k < N), (torusGrid N dirs).Reachable (0, 0) (⟨k, hk⟩, 0) := by
    intro k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [torusGrid_adj_iff hsymm]
      have hne : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      have hstep := fin_mk_add_one hN (by omega : k < N) hk rfl
      refine ⟨fun heq ↦ hne (congrArg Prod.fst heq), ?_⟩
      simpa [hstep] using h10
  have hy : ∀ (x : Fin N) (k : ℕ) (hk : k < N),
      (torusGrid N dirs).Reachable (x, 0) (x, ⟨k, hk⟩) := by
    intro x k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [torusGrid_adj_iff hsymm]
      have hne : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := fun h ↦ by
        have hval := congrArg Fin.val h; dsimp only at hval; omega
      have hstep := fin_mk_add_one hN (by omega : k < N) hk rfl
      refine ⟨fun heq ↦ hne (congrArg Prod.snd heq), ?_⟩
      simpa [hstep] using h01
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hu := (hx u.1.val u.1.isLt).trans (hy u.1 u.2.val u.2.isLt)
  have hv := (hx v.1.val v.1.isLt).trans (hy v.1 v.2.val v.2.isLt)
  exact hu.symm.trans hv

private lemma torusGrid_degree {N : ℕ} [NeZero N] {dirs : Finset (Fin N × Fin N)}
    (hsymm : ∀ a b : Fin N, (a, b) ∈ dirs → (-a, -b) ∈ dirs)
    (h00 : ((0 : Fin N), 0) ∉ dirs) [DecidableRel (torusGrid N dirs).Adj]
    (u : Fin N × Fin N) : (torusGrid N dirs).degree u = dirs.card := by
  rcases u with ⟨x, y⟩
  let f : Fin N × Fin N ↪ Fin N × Fin N :=
    ⟨fun d ↦ (x + d.1, y + d.2), fun _ _ h ↦
      Prod.ext (add_left_cancel (congrArg Prod.fst h)) (add_left_cancel (congrArg Prod.snd h))⟩
  have hs : (torusGrid N dirs).neighborFinset (x, y) = dirs.map f := by
    ext ⟨a, b⟩
    rw [SimpleGraph.mem_neighborFinset, torusGrid_adj_iff hsymm, Finset.mem_map]
    constructor
    · rintro ⟨_, hab⟩
      exact ⟨(a - x, b - y), hab, Prod.ext (add_sub_cancel x a) (add_sub_cancel y b)⟩
    · rintro ⟨⟨dx, dy⟩, hd, hEq⟩
      change (x + dx, y + dy) = (a, b) at hEq
      rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
      have hne : (x, y) ≠ (x + dx, y + dy) := fun h ↦ h00 (by
        have hx : dx = 0 := add_eq_left.mp (congrArg Prod.fst h).symm
        have hy : dy = 0 := add_eq_left.mp (congrArg Prod.snd h).symm
        rwa [hx, hy] at hd)
      refine ⟨hne, ?_⟩
      dsimp only
      rw [add_sub_cancel_left, add_sub_cancel_left]
      exact hd
  rw [← (torusGrid N dirs).card_neighborFinset_eq_degree, hs, Finset.card_map]

private def torusGridTransIso {N : ℕ} [NeZero N] (dirs : Finset (Fin N × Fin N))
    (t : Fin N × Fin N) : torusGrid N dirs ≃g torusGrid N dirs where
  toFun u := (u.1 + t.1, u.2 + t.2)
  invFun u := (u.1 - t.1, u.2 - t.2)
  left_inv u := Prod.ext (add_sub_cancel_right u.1 t.1) (add_sub_cancel_right u.2 t.2)
  right_inv u := Prod.ext (sub_add_cancel u.1 t.1) (sub_add_cancel u.2 t.2)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, torusGrid, ne_eq, Prod.ext_iff, add_right_cancel_iff,
      add_sub_add_right_eq_sub]

private def torusGridNegIso {N : ℕ} [NeZero N] {dirs : Finset (Fin N × Fin N)}
    (hsymm : ∀ a b : Fin N, (a, b) ∈ dirs → (-a, -b) ∈ dirs) :
    torusGrid N dirs ≃g torusGrid N dirs where
  toFun u := (-u.1, -u.2)
  invFun u := (-u.1, -u.2)
  left_inv u := Prod.ext (neg_neg u.1) (neg_neg u.2)
  right_inv u := Prod.ext (neg_neg u.1) (neg_neg u.2)
  map_rel_iff' {u v} := by
    have hneg : ∀ x y : Fin N, -y - -x = -(y - x) := fun x y ↦ by abel
    simp only [Equiv.coe_fn_mk, torusGrid_adj_iff hsymm, ne_eq, Prod.ext_iff, neg_inj]
    constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩
    · rw [hneg u.1 v.1, hneg u.2 v.2] at h
      simpa only [neg_neg] using hsymm _ _ h
    · rw [hneg u.1 v.1, hneg u.2 v.2]
      exact hsymm _ _ h

/-- Finite `N × N` square torus on `Fin N × Fin N`. -/
def squareTorus (N : ℕ) [NeZero N] : SimpleGraph (Fin N × Fin N) where
  Adj u v := u ≠ v ∧
    ((u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
     (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency on `squareTorus N`. -/
scoped instance instDecidableRelSquareTorusAdj (N : ℕ) [NeZero N] :
    DecidableRel (squareTorus N).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
     (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)))))

/-- Adjacency characterization for `squareTorus N`. -/
theorem squareTorus_adj {N : ℕ} [NeZero N] {u v : Fin N × Fin N} :
    (squareTorus N).Adj u v ↔ u ≠ v ∧
      ((u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
       (u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1))) := by
  unfold squareTorus; exact Iff.rfl

private def squareDirFn (N : ℕ) [NeZero N] : Fin 4 → Fin N × Fin N
  | 0 => (1, 0) | 1 => (-1, 0) | 2 => (0, 1) | 3 => (0, -1)

private def squareDirs (N : ℕ) [NeZero N] : Finset (Fin N × Fin N) :=
  Finset.univ.image (squareDirFn N)

private lemma mem_squareDirs {N : ℕ} [NeZero N] {a b : Fin N} :
    (a, b) ∈ squareDirs N ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  simp only [squareDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> rcases hi with ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma squareDirs_symm {N : ℕ} [NeZero N] (a b : Fin N) :
    (a, b) ∈ squareDirs N → (-a, -b) ∈ squareDirs N := by
  rw [mem_squareDirs, mem_squareDirs]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma squareTorus_eq_torusGrid (N : ℕ) [NeZero N] :
    squareTorus N = torusGrid N (squareDirs N) := by
  ext u v
  rw [squareTorus_adj, torusGrid_adj_iff squareDirs_symm, mem_squareDirs]
  simp only [fin_sub_eq_one_iff, fin_sub_eq_neg_one_iff, sub_eq_zero,
    eq_comm (a := u.1) (b := v.1), eq_comm (a := u.2) (b := v.2)]
  tauto

private lemma squareTorus_isRegularOfDegree {N : ℕ} (hN : 3 ≤ N) [NeZero N] :
    (squareTorus N).IsRegularOfDegree 4 := by
  classical
  have hinj : Function.Injective (squareDirFn N) := fun i j h ↦ by
    have h1 := fin_one_ne_zero (by omega : 2 ≤ N)
    have h2 := fin_neg_one_ne_zero (by omega : 2 ≤ N)
    have h3 := fin_one_ne_neg_one hN
    fin_cases i <;> fin_cases j <;> simp only [squareDirFn, Prod.mk.injEq] at h <;>
      first | rfl | exact absurd h.1 h1 | exact absurd h.1.symm h1 |
        exact absurd h.1 h2 | exact absurd h.1.symm h2 | exact absurd h.1 h3 |
        exact absurd h.1.symm h3 | exact absurd h.2 h3 | exact absurd h.2.symm h3
  have h00 : ((0 : Fin N), 0) ∉ squareDirs N := by
    rw [mem_squareDirs]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact fin_one_ne_zero (by omega) h.symm
    · exact fin_neg_one_ne_zero (by omega) h.symm
    · exact fin_one_ne_zero (by omega) h.symm
    · exact fin_neg_one_ne_zero (by omega) h.symm
  intro u
  rw [← (squareTorus N).card_neighborFinset_eq_degree]
  have hnb : (squareTorus N).neighborFinset u =
      @SimpleGraph.neighborFinset _ (torusGrid N (squareDirs N)) u _ := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, squareTorus_eq_torusGrid N]
  rw [hnb, SimpleGraph.card_neighborFinset_eq_degree, torusGrid_degree squareDirs_symm h00 u,
    squareDirs, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma squareTorus_isEdgeTransitive {N : ℕ} (_hN : 3 ≤ N) [NeZero N] :
    (squareTorus N).IsEdgeTransitive := by
  rw [squareTorus_eq_torusGrid N]
  let swapIso : torusGrid N (squareDirs N) ≃g torusGrid N (squareDirs N) :=
    { toEquiv := Equiv.prodComm (Fin N) (Fin N)
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.prodComm_apply, torusGrid_adj_iff squareDirs_symm,
          mem_squareDirs, ne_eq, Prod.ext_iff]
        tauto }
  have htoBase : ∀ ⦃u v : Fin N × Fin N⦄, (torusGrid N (squareDirs N)).Adj u v →
      ∃ σ : torusGrid N (squareDirs N) ≃g torusGrid N (squareDirs N),
        σ u = (0, 0) ∧ σ v = (1, 0) := by
    intro u v hadj
    let t := torusGridTransIso (squareDirs N) (-u.1, -u.2)
    have hadj' := t.map_rel_iff.mpr hadj
    have htu : t u = (0, 0) := Prod.ext (add_neg_cancel u.1) (add_neg_cancel u.2)
    rw [htu, torusGrid_adj_iff squareDirs_symm, mem_squareDirs] at hadj'
    simp only [sub_zero] at hadj'
    rcases hadj' with ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨t, htu, Prod.ext h1 h2⟩
    · have htv : t v = (-1, 0) := Prod.ext h1 h2
      refine ⟨t.trans (torusGridNegIso squareDirs_symm), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, torusGridNegIso]
      · simp [RelIso.trans_apply, htv, torusGridNegIso]
    · have htv : t v = (0, 1) := Prod.ext h1 h2
      refine ⟨t.trans swapIso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, swapIso]
      · simp [RelIso.trans_apply, htv, swapIso]
    · have htv : t v = (0, -1) := Prod.ext h1 h2
      refine ⟨t.trans ((torusGridNegIso squareDirs_symm).trans swapIso), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, torusGridNegIso, swapIso]
      · simp [RelIso.trans_apply, htv, torusGridNegIso, swapIso]
  exact isEdgeTransitive_of_toBase htoBase

/-- Finite `N × N` triangular torus on `Fin N × Fin N`. -/
def triTorus (N : ℕ) [NeZero N] : SimpleGraph (Fin N × Fin N) where
  Adj u v := u ≠ v ∧
    ((v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨
     (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨
     (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1) ∨ (u.1 = v.1 + 1 ∧ u.2 = v.2 + 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency on `triTorus N`. -/
scoped instance instDecidableRelTriTorusAdj (N : ℕ) [NeZero N] :
    DecidableRel (triTorus N).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨
     (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨
     (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1) ∨ (u.1 = v.1 + 1 ∧ u.2 = v.2 + 1))))

/-- Adjacency characterization for `triTorus N`. -/
theorem triTorus_adj {N : ℕ} [NeZero N] {u v : Fin N × Fin N} :
    (triTorus N).Adj u v ↔ u ≠ v ∧
      ((v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (u.1 = v.1 + 1 ∧ u.2 = v.2) ∨
       (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (u.1 = v.1 ∧ u.2 = v.2 + 1) ∨
       (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1) ∨ (u.1 = v.1 + 1 ∧ u.2 = v.2 + 1)) := by
  unfold triTorus; exact Iff.rfl

private def triDirFn (N : ℕ) [NeZero N] : Fin 6 → Fin N × Fin N
  | 0 => (1, 0) | 1 => (-1, 0) | 2 => (0, 1) | 3 => (0, -1) | 4 => (1, 1) | 5 => (-1, -1)

private def triDirs (N : ℕ) [NeZero N] : Finset (Fin N × Fin N) :=
  Finset.univ.image (triDirFn N)

private lemma mem_triDirs {N : ℕ} [NeZero N] {a b : Fin N} :
    (a, b) ∈ triDirs N ↔
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨
      (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  simp only [triDirs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> rcases hi with ⟨rfl, rfl⟩ <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private lemma triDirs_symm {N : ℕ} [NeZero N] (a b : Fin N) :
    (a, b) ∈ triDirs N → (-a, -b) ∈ triDirs N := by
  rw [mem_triDirs, mem_triDirs]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma triTorus_eq_torusGrid (N : ℕ) [NeZero N] :
    triTorus N = torusGrid N (triDirs N) := by
  ext u v
  rw [triTorus_adj, torusGrid_adj_iff triDirs_symm, mem_triDirs]
  simp only [fin_sub_eq_one_iff, fin_sub_eq_neg_one_iff, sub_eq_zero,
    eq_comm (a := u.1) (b := v.1), eq_comm (a := u.2) (b := v.2)]

private lemma triTorus_isRegularOfDegree {N : ℕ} (hN : 3 ≤ N) [NeZero N] :
    (triTorus N).IsRegularOfDegree 6 := by
  classical
  have hinj : Function.Injective (triDirFn N) := fun i j h ↦ by
    have h1 := fin_one_ne_zero (by omega : 2 ≤ N)
    have h2 := fin_neg_one_ne_zero (by omega : 2 ≤ N)
    have h3 := fin_one_ne_neg_one hN
    fin_cases i <;> fin_cases j <;> simp only [triDirFn, Prod.mk.injEq] at h <;>
      first | rfl | exact absurd h.1 h1 | exact absurd h.1.symm h1 |
        exact absurd h.1 h2 | exact absurd h.1.symm h2 | exact absurd h.1 h3 |
        exact absurd h.1.symm h3 | exact absurd h.2 h1 | exact absurd h.2.symm h1 |
        exact absurd h.2 h2 | exact absurd h.2.symm h2 | exact absurd h.2 h3 |
        exact absurd h.2.symm h3
  have h00 : ((0 : Fin N), 0) ∉ triDirs N := by
    rw [mem_triDirs]
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact fin_one_ne_zero (by omega) h.symm
    · exact fin_neg_one_ne_zero (by omega) h.symm
    · exact fin_one_ne_zero (by omega) h.symm
    · exact fin_neg_one_ne_zero (by omega) h.symm
    · exact fin_one_ne_zero (by omega) h.symm
    · exact fin_neg_one_ne_zero (by omega) h.symm
  intro u
  rw [← (triTorus N).card_neighborFinset_eq_degree]
  have hnb : (triTorus N).neighborFinset u =
      @SimpleGraph.neighborFinset _ (torusGrid N (triDirs N)) u _ := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, triTorus_eq_torusGrid N]
  rw [hnb, SimpleGraph.card_neighborFinset_eq_degree, torusGrid_degree triDirs_symm h00 u,
    triDirs, Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma mem_triDirs_rot60 {N : ℕ} [NeZero N] (a b : Fin N) :
    (a - b, a) ∈ triDirs N ↔ (a, b) ∈ triDirs N := by
  rw [mem_triDirs, mem_triDirs]
  have hb : b = a - (a - b) := (sub_sub_cancel a b).symm
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, by rw [hb, h1, h2, zero_sub]⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, by rw [hb, h1, h2, zero_sub, neg_neg]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, by rw [hb, h1, h2, sub_zero]⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, by rw [hb, h1, h2, sub_zero]⟩))))
    · exact Or.inl ⟨h2, by rw [hb, h1, h2, sub_self]⟩
    · exact Or.inr (Or.inl ⟨h2, by rw [hb, h1, h2, sub_self]⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp

private lemma triTorus_isEdgeTransitive {N : ℕ} (_hN : 3 ≤ N) [NeZero N] :
    (triTorus N).IsEdgeTransitive := by
  rw [triTorus_eq_torusGrid N]
  let swapIso : torusGrid N (triDirs N) ≃g torusGrid N (triDirs N) :=
    { toEquiv := Equiv.prodComm (Fin N) (Fin N)
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.prodComm_apply, torusGrid_adj_iff triDirs_symm,
          mem_triDirs, ne_eq, Prod.ext_iff]
        tauto }
  let rot60Iso : torusGrid N (triDirs N) ≃g torusGrid N (triDirs N) :=
    { toFun := fun u ↦ (u.1 - u.2, u.1)
      invFun := fun u ↦ (u.2, u.2 - u.1)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (sub_sub_cancel a b)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (sub_sub_cancel b a) rfl
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, torusGrid_adj_iff triDirs_symm, ne_eq, Prod.ext_iff]
        have hne : (u.1 - u.2 = v.1 - v.2 ∧ u.1 = v.1) ↔ (u.1 = v.1 ∧ u.2 = v.2) :=
          ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by rw [← sub_sub_cancel u.1 u.2, ← sub_sub_cancel v.1 v.2, h1, h2]⟩,
           fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, h2], h1⟩⟩
        have hdiff : (v.1 - v.2) - (u.1 - u.2) = (v.1 - u.1) - (v.2 - u.2) := by abel
        rw [hne, hdiff, mem_triDirs_rot60] }
  have htoBase : ∀ ⦃u v : Fin N × Fin N⦄, (torusGrid N (triDirs N)).Adj u v →
      ∃ σ : torusGrid N (triDirs N) ≃g torusGrid N (triDirs N),
        σ u = (0, 0) ∧ σ v = (1, 0) := by
    intro u v hadj
    let t := torusGridTransIso (triDirs N) (-u.1, -u.2)
    have hadj' := t.map_rel_iff.mpr hadj
    have htu : t u = (0, 0) := Prod.ext (add_neg_cancel u.1) (add_neg_cancel u.2)
    rw [htu, torusGrid_adj_iff triDirs_symm, mem_triDirs] at hadj'
    simp only [sub_zero] at hadj'
    rcases hadj' with ⟨_, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨t, htu, Prod.ext h1 h2⟩
    · have htv : t v = (-1, 0) := Prod.ext h1 h2
      refine ⟨t.trans (torusGridNegIso triDirs_symm), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, torusGridNegIso]
      · simp [RelIso.trans_apply, htv, torusGridNegIso]
    · have htv : t v = (0, 1) := Prod.ext h1 h2
      refine ⟨t.trans swapIso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, swapIso]
      · simp [RelIso.trans_apply, htv, swapIso]
    · have htv : t v = (0, -1) := Prod.ext h1 h2
      refine ⟨t.trans rot60Iso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, rot60Iso]
      · simp [RelIso.trans_apply, htv, rot60Iso]
    · have htv : t v = (1, 1) := Prod.ext h1 h2
      refine ⟨t.trans (rot60Iso.trans swapIso), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, rot60Iso, swapIso]
      · simp [RelIso.trans_apply, htv, rot60Iso, swapIso]
    · have htv : t v = (-1, -1) := Prod.ext h1 h2
      refine ⟨t.trans ((torusGridNegIso triDirs_symm).trans (rot60Iso.trans swapIso)), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, torusGridNegIso, rot60Iso, swapIso]
      · simp [RelIso.trans_apply, htv, torusGridNegIso, rot60Iso, swapIso]
  exact isEdgeTransitive_of_toBase htoBase

/-- Finite `N × N` hexagonal torus on `Fin N × Fin N × Bool`. -/
def hexTorus (N : ℕ) [NeZero N] : SimpleGraph (Fin N × Fin N × Bool) where
  Adj u v :=
    (u.2.2 = true ∧ v.2.2 = false ∧
      ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨
       (v.1 = u.1 + 1 ∧ v.2.1 = u.2.1) ∨
       (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1))) ∨
    (u.2.2 = false ∧ v.2.2 = true ∧
      ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨
       (u.1 = v.1 + 1 ∧ u.2.1 = v.2.1) ∨
       (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1)))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp_all⟩

/-- Decidability of adjacency on `hexTorus N`. -/
scoped instance instDecidableRelHexTorusAdj (N : ℕ) [NeZero N] :
    DecidableRel (hexTorus N).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.2.2 = true ∧ v.2.2 = false ∧
      ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨
       (v.1 = u.1 + 1 ∧ v.2.1 = u.2.1) ∨
       (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1))) ∨
    (u.2.2 = false ∧ v.2.2 = true ∧
      ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨
       (u.1 = v.1 + 1 ∧ u.2.1 = v.2.1) ∨
       (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1)))))

/-- Adjacency characterization for `hexTorus N`. -/
theorem hexTorus_adj {N : ℕ} [NeZero N] {u v : Fin N × Fin N × Bool} :
    (hexTorus N).Adj u v ↔
      (u.2.2 = true ∧ v.2.2 = false ∧
        ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨
         (v.1 = u.1 + 1 ∧ v.2.1 = u.2.1) ∨
         (v.1 = u.1 ∧ v.2.1 + 1 = u.2.1))) ∨
      (u.2.2 = false ∧ v.2.2 = true ∧
        ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨
         (u.1 = v.1 + 1 ∧ u.2.1 = v.2.1) ∨
         (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1))) := by
  unfold hexTorus; exact Iff.rfl

private def hexDir {N : ℕ} [NeZero N] (d₁ d₂ : Fin N) : Prop :=
  (d₁ = 0 ∧ d₂ = 0) ∨ (d₁ = 1 ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₂ = -1)

private lemma hexTorus_adj_iff_sub {N : ℕ} [NeZero N] {u v : Fin N × Fin N × Bool} :
    (hexTorus N).Adj u v ↔
      (u.2.2 = true ∧ v.2.2 = false ∧ hexDir (v.1 - u.1) (v.2.1 - u.2.1)) ∨
      (u.2.2 = false ∧ v.2.2 = true ∧ hexDir (u.1 - v.1) (u.2.1 - v.2.1)) := by
  simp only [hexTorus_adj, hexDir, sub_eq_zero, fin_sub_eq_one_iff, fin_sub_eq_neg_one_iff,
    eq_comm (a := v.2.1 + 1) (b := u.2.1), eq_comm (a := u.2.1 + 1) (b := v.2.1)]

private lemma hexTorus_connected {N : ℕ} (hN : 3 ≤ N) [NeZero N] : (hexTorus N).Connected := by
  have hx : ∀ (k : ℕ) (hk : k < N),
      (hexTorus N).Reachable (0, 0, true) (⟨k, hk⟩, 0, true) := by
    intro k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      have h1 : (hexTorus N).Adj (⟨k, by omega⟩, 0, true) (⟨k + 1, hk⟩, 0, false) := by
        rw [hexTorus_adj]; left
        exact ⟨rfl, rfl, Or.inr (Or.inl ⟨fin_mk_add_one (by omega) (by omega) hk rfl, rfl⟩)⟩
      have h2 : (hexTorus N).Adj (⟨k + 1, hk⟩, 0, false) (⟨k + 1, hk⟩, 0, true) := by
        rw [hexTorus_adj]; right; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      exact (ih (by omega)).trans (h1.reachable.trans h2.reachable)
  have hy : ∀ (x : Fin N) (k : ℕ) (hk : k < N),
      (hexTorus N).Reachable (x, 0, true) (x, ⟨k, hk⟩, true) := by
    intro x k hk
    induction k with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      have h1 : (hexTorus N).Adj (x, ⟨k, by omega⟩, true) (x, ⟨k, by omega⟩, false) := by
        rw [hexTorus_adj]; left; exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      have h2 : (hexTorus N).Adj (x, ⟨k, by omega⟩, false) (x, ⟨k + 1, hk⟩, true) := by
        rw [hexTorus_adj]; right
        exact ⟨rfl, rfl, Or.inr (Or.inr
          ⟨rfl, (fin_mk_add_one (by omega) (by omega) hk rfl).symm⟩)⟩
      exact (ih (by omega)).trans (h1.reachable.trans h2.reachable)
  have hreach0 : ∀ u : Fin N × Fin N × Bool, (hexTorus N).Reachable (0, 0, true) u := by
    rintro ⟨x, y, b⟩
    have hxy := (hx x.val x.isLt).trans (hy x y.val y.isLt)
    cases b
    · exact hxy.trans (SimpleGraph.Adj.reachable (by rw [hexTorus_adj]; simp))
    · exact hxy
  exact SimpleGraph.Connected.mk fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

private lemma hexTorus_isRegularOfDegree {N : ℕ} (hN : 3 ≤ N) [NeZero N] :
    (hexTorus N).IsRegularOfDegree 3 := by
  rintro ⟨x, y, b⟩
  cases b
  · let nb : Fin 3 → Fin N × Fin N × Bool
      | 0 => (x, y, true) | 1 => (x, y + 1, true) | 2 => (x - 1, y, true)
    have hinj : Function.Injective nb := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp only [nb, Prod.mk.injEq] at h <;>
        first | rfl | exact absurd h.1 (fin_sub_one_ne_self (by omega) x).symm |
          exact absurd h.1 (fin_sub_one_ne_self (by omega) x) |
          exact absurd h.2.1 (fin_add_one_ne_self (by omega) y).symm |
          exact absurd h.2.1 (fin_add_one_ne_self (by omega) y)
    have hs : (hexTorus N).neighborFinset (x, y, false) = Finset.univ.image nb := by
      ext ⟨a, b, b'⟩
      simp only [SimpleGraph.mem_neighborFinset, hexTorus_adj, Finset.mem_image, Finset.mem_univ,
        true_and]
      cases b'
      · simp only [Bool.false_eq_true, false_and, or_self, false_iff]
        rintro ⟨i, hi⟩; fin_cases i <;> simp [nb] at hi
      · simp only [Bool.false_eq_true, false_and, true_and, false_or]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨0, by simp [nb, h1, h2]⟩
          · exact ⟨2, by simp [nb, h1, h2]⟩
          · exact ⟨1, by simp [nb, h1, ← h2]⟩
        · rintro ⟨i, hi⟩
          fin_cases i <;> simp only [nb, Prod.mk.injEq, and_true] at hi <;>
            rcases hi with ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨(sub_add_cancel x 1).symm, rfl⟩)
    rw [← (hexTorus N).card_neighborFinset_eq_degree, hs,
      Finset.card_image_of_injective _ hinj, Finset.card_fin]
  · let nb : Fin 3 → Fin N × Fin N × Bool
      | 0 => (x, y, false) | 1 => (x + 1, y, false) | 2 => (x, y - 1, false)
    have hinj : Function.Injective nb := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp only [nb, Prod.mk.injEq] at h <;>
        first | rfl | exact absurd h.1 (fin_add_one_ne_self (by omega) x).symm |
          exact absurd h.1 (fin_add_one_ne_self (by omega) x) |
          exact absurd h.2.1 (fin_sub_one_ne_self (by omega) y).symm |
          exact absurd h.2.1 (fin_sub_one_ne_self (by omega) y)
    have hs : (hexTorus N).neighborFinset (x, y, true) = Finset.univ.image nb := by
      ext ⟨a, b, b'⟩
      simp only [SimpleGraph.mem_neighborFinset, hexTorus_adj, Finset.mem_image, Finset.mem_univ,
        true_and]
      cases b'
      · simp only [Bool.true_eq_false, false_and, true_and, or_false]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨0, by simp [nb, h1, h2]⟩
          · exact ⟨1, by simp [nb, h1, h2]⟩
          · exact ⟨2, by simp [nb, h1, ← h2]⟩
        · rintro ⟨i, hi⟩
          fin_cases i <;> simp only [nb, Prod.mk.injEq, and_true] at hi <;>
            rcases hi with ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, sub_add_cancel y 1⟩)
      · simp only [Bool.true_eq_false, false_and, or_self, false_iff]
        rintro ⟨i, hi⟩; fin_cases i <;> simp [nb] at hi
    rw [← (hexTorus N).card_neighborFinset_eq_degree, hs,
      Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma hexDir_rot120_iff {N : ℕ} [NeZero N] (a b : Fin N) :
    hexDir (-b) (a - b - 1) ↔ hexDir a b := by
  simp only [hexDir]
  have ha : a = (a - b - 1) + b + 1 := by abel
  have hb : b = -(-b) := (neg_neg b).symm
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨by rw [ha, h2, hb, h1]; simp, by rw [hb, h1]; simp⟩)
    · exact Or.inr (Or.inr ⟨by rw [ha, h2, hb, h1]; abel, by rw [hb, h1]⟩)
    · exact Or.inl ⟨by rw [ha, h2, hb, h1]; abel, by rw [hb, h1]; simp⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨neg_zero, by simp⟩)
    · exact Or.inl ⟨neg_zero, by abel⟩
    · exact Or.inr (Or.inl ⟨neg_neg 1, by abel⟩)

private lemma hexTorus_isEdgeTransitive {N : ℕ} (_hN : 3 ≤ N) [NeZero N] :
    (hexTorus N).IsEdgeTransitive := by
  let transIso : Fin N × Fin N → hexTorus N ≃g hexTorus N := fun t ↦
    { toFun := fun u ↦ (u.1 + t.1, u.2.1 + t.2, u.2.2)
      invFun := fun u ↦ (u.1 - t.1, u.2.1 - t.2, u.2.2)
      left_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (add_sub_cancel_right a t.1) (Prod.ext (add_sub_cancel_right b t.2) rfl)
      right_inv := fun ⟨a, b, c⟩ ↦
        Prod.ext (sub_add_cancel a t.1) (Prod.ext (sub_add_cancel b t.2) rfl)
      map_rel_iff' := fun {u v} ↦ by
        simp only [Equiv.coe_fn_mk, hexTorus_adj_iff_sub, add_sub_add_right_eq_sub] }
  let rot120Iso : hexTorus N ≃g hexTorus N :=
    { toFun := fun z ↦
        (-z.2.1, if z.2.2 then z.1 - z.2.1 else z.1 - z.2.1 - 1, z.2.2)
      invFun := fun z ↦
        (if z.2.2 then z.2.1 - z.1 else z.2.1 - z.1 + 1, -z.1, z.2.2)
      left_inv := fun ⟨x, y, b⟩ ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact Prod.ext (by abel) (Prod.ext (neg_neg y) rfl)
      right_inv := fun ⟨x, y, b⟩ ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact Prod.ext (neg_neg x) (Prod.ext (by abel) rfl)
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨ux, uy, ub⟩; rcases v with ⟨vx, vy, vb⟩
        simp only [Equiv.coe_fn_mk, hexTorus_adj_iff_sub]
        cases ub <;> cases vb <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and,
          true_and, ↓reduceIte, or_false, false_or]
        · have h1 : -uy - -vy = -(uy - vy) := by abel
          have h2 : (ux - uy - 1) - (vx - vy) = (ux - vx) - (uy - vy) - 1 := by abel
          rw [h1, h2, hexDir_rot120_iff]
        · have h1 : -vy - -uy = -(vy - uy) := by abel
          have h2 : (vx - vy - 1) - (ux - uy) = (vx - ux) - (vy - uy) - 1 := by abel
          rw [h1, h2, hexDir_rot120_iff] }
  have htoBase : ∀ ⦃u v : Fin N × Fin N × Bool⦄, (hexTorus N).Adj u v → u.2.2 = true →
      ∃ σ : hexTorus N ≃g hexTorus N, σ u = (0, 0, true) ∧ σ v = (0, 0, false) := by
    intro u v hadj hu
    let t := transIso (-u.1, -u.2.1)
    have hadj' : (hexTorus N).Adj (t u) (t v) := t.map_rel_iff.mpr hadj
    have htu : t u = (0, 0, true) :=
      Prod.ext (add_neg_cancel u.1) (Prod.ext (add_neg_cancel u.2.1) hu)
    rw [htu, hexTorus_adj_iff_sub, hexDir] at hadj'
    simp only [sub_zero] at hadj'
    rcases hadj' with ⟨_, hvb, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ | ⟨huf, _⟩
    · exact ⟨t, htu, Prod.ext h1 (Prod.ext h2 hvb)⟩
    · have htv : t v = (1, 0, false) := Prod.ext h1 (Prod.ext h2 hvb)
      refine ⟨t.trans rot120Iso, ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, rot120Iso]
      · simp [RelIso.trans_apply, htv, rot120Iso]
    · have htv : t v = (0, -1, false) := Prod.ext h1 (Prod.ext h2 hvb)
      refine ⟨t.trans (rot120Iso.trans rot120Iso), ?_, ?_⟩
      · simp [RelIso.trans_apply, htu, rot120Iso]
      · simp [RelIso.trans_apply, htv, rot120Iso]
    · cases huf
  have htoBaseAny : ∀ ⦃u v : Fin N × Fin N × Bool⦄, (hexTorus N).Adj u v →
      ∃ σ : hexTorus N ≃g hexTorus N, s(σ u, σ v) = s((0, 0, true), (0, 0, false)) := by
    intro u v hadj
    by_cases hu : u.2.2 = true
    · obtain ⟨σ, hσu, hσv⟩ := htoBase hadj hu
      exact ⟨σ, by rw [hσu, hσv]⟩
    · have hu' : u.2.2 = false := Bool.eq_false_iff.mpr hu
      have hv : v.2.2 = true := by
        rcases hexTorus_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩
        · exact absurd (hu'.symm.trans h1) Bool.false_ne_true
        · exact h2
      obtain ⟨σ, hσv, hσu⟩ := htoBase hadj.symm hv
      exact ⟨σ, by rw [hσv, hσu, Sym2.eq_swap]⟩
  intro u₁ v₁ u₂ v₂ h₁ h₂
  obtain ⟨σ₁, h1'⟩ := htoBaseAny h₁
  obtain ⟨σ₂, h2'⟩ := htoBaseAny h₂
  refine ⟨σ₁.trans σ₂.symm, ?_⟩
  have hmap : s((σ₁.trans σ₂.symm) u₁, (σ₁.trans σ₂.symm) v₁) =
      (s(σ₁ u₁, σ₁ v₁)).map σ₂.symm := rfl
  rw [hmap, h1', ← h2']
  simp [Sym2.map_mk]

private lemma shift_toNat_injective {B N : ℕ} {x y : ℤ}
    (hx0 : 0 ≤ x + (B : ℤ)) (hxN : x + (B : ℤ) < N)
    (hy0 : 0 ≤ y + (B : ℤ)) (hyN : y + (B : ℤ) < N)
    (h : (⟨(x + (B : ℤ)).toNat, by omega⟩ : Fin N) =
         ⟨(y + (B : ℤ)).toNat, by omega⟩) : x = y := by
  have hval : (x + (B : ℤ)).toNat = (y + (B : ℤ)).toNat := congrArg Fin.val h
  omega

private lemma shift_toNat_succ {B N : ℕ} [NeZero N] (hN : 2 ≤ N) {x y : ℤ}
    (hx0 : 0 ≤ x + (B : ℤ)) (_hxN : x + (B : ℤ) < N)
    (_hy0 : 0 ≤ y + (B : ℤ)) (hyN : y + (B : ℤ) < N)
    (h : y = x + 1) :
    (⟨(y + (B : ℤ)).toNat, by omega⟩ : Fin N) =
      ⟨(x + (B : ℤ)).toNat, by omega⟩ + 1 :=
  fin_mk_add_one hN (by omega) (by omega) (by omega)

private lemma exists_inj_hom_squareTorus (S : Finset (Fin 2 → ℤ)) (K : ℕ) (_hK : 1 ≤ K) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree 4 ∧ H.IsEdgeTransitive ∧ K ≤ Fintype.card W ∧
      ∃ f : (SimpleGraph.intLatticeGraph 2).induce (S : Set (Fin 2 → ℤ)) →g H,
        Function.Injective f := by
  let B : ℕ := S.sup fun p ↦ max (p 0).natAbs (p 1).natAbs
  let N : ℕ := max (2 * B + 3) (K + 3)
  have hN : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have hN_card : K ≤ Fintype.card (Fin N × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (by omega : K ≤ N).trans (Nat.le_mul_of_pos_right N (by omega))
  have hBd : ∀ p ∈ S, 0 ≤ p 0 + (B : ℤ) ∧ p 0 + (B : ℤ) < N ∧
      0 ≤ p 1 + (B : ℤ) ∧ p 1 + (B : ℤ) < N := fun p hp ↦ by
    have hle : max (p 0).natAbs (p 1).natAbs ≤ B :=
      Finset.le_sup (f := fun q ↦ max (q 0).natAbs (q 1).natAbs) hp
    omega
  let toFin : ↥(S : Set (Fin 2 → ℤ)) → Fin N × Fin N := fun p ↦
    (⟨(p.1 0 + (B : ℤ)).toNat, by have h := hBd p.1 (Finset.mem_coe.mp p.2); omega⟩,
     ⟨(p.1 1 + (B : ℤ)).toNat, by have h := hBd p.1 (Finset.mem_coe.mp p.2); omega⟩)
  have hinj : Function.Injective toFin := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hEq
    have hpB := hBd p (Finset.mem_coe.mp hp)
    have hqB := hBd q (Finset.mem_coe.mp hq)
    have hp0 := shift_toNat_injective hpB.1 hpB.2.1 hqB.1 hqB.2.1 (congrArg Prod.fst hEq)
    have hp1 := shift_toNat_injective hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2
      (congrArg Prod.snd hEq)
    exact Subtype.ext (funext fun i ↦ by fin_cases i <;> [exact hp0; exact hp1])
  let f : (SimpleGraph.intLatticeGraph 2).induce (S : Set (Fin 2 → ℤ)) →g squareTorus N :=
    { toFun := toFin
      map_rel' := fun {p q} hadj ↦ by
        rw [SimpleGraph.induce_adj] at hadj
        have hpB := hBd p.1 (Finset.mem_coe.mp p.2)
        have hqB := hBd q.1 (Finset.mem_coe.mp q.2)
        rw [squareTorus_adj]
        refine ⟨fun hEq ↦ hadj.ne (Subtype.ext_iff.mp (hinj hEq)), ?_⟩
        obtain ⟨i, hi, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
        fin_cases i
        · change |p.1 0 - q.1 0| = 1 at habs
          have hy : p.1 1 = q.1 1 := hi 1 (by decide)
          have h2 : (toFin p).2 = (toFin q).2 := Fin.ext (by simp [toFin, hy])
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with h | h
          · exact Or.inl ⟨h2, Or.inr
              (shift_toNat_succ (by omega) hqB.1 hqB.2.1 hpB.1 hpB.2.1 (by omega))⟩
          · exact Or.inl ⟨h2, Or.inl
              (shift_toNat_succ (by omega) hpB.1 hpB.2.1 hqB.1 hqB.2.1 (by omega))⟩
        · change |p.1 1 - q.1 1| = 1 at habs
          have hx : p.1 0 = q.1 0 := hi 0 (by decide)
          have h1 : (toFin p).1 = (toFin q).1 := Fin.ext (by simp [toFin, hx])
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with h | h
          · exact Or.inr ⟨h1, Or.inr
              (shift_toNat_succ (by omega) hqB.2.2.1 hqB.2.2.2 hpB.2.2.1 hpB.2.2.2 (by omega))⟩
          · exact Or.inr ⟨h1, Or.inl
              (shift_toNat_succ (by omega) hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2 (by omega))⟩ }
  have hconn : (squareTorus N).Connected := by
    rw [squareTorus_eq_torusGrid N]
    exact torusGrid_connected (by omega) squareDirs_symm
      (mem_squareDirs.mpr (Or.inl ⟨rfl, rfl⟩))
      (mem_squareDirs.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  exact ⟨Fin N × Fin N, inferInstance, squareTorus N, inferInstance,
    hconn, squareTorus_isRegularOfDegree hN, squareTorus_isEdgeTransitive hN, hN_card, f, hinj⟩

private lemma exists_inj_hom_triTorus (S : Finset (ℤ × ℤ)) (K : ℕ) (_hK : 1 ≤ K) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree 6 ∧ H.IsEdgeTransitive ∧ K ≤ Fintype.card W ∧
      ∃ f : SimpleGraph.triangularLatticeGraph.induce (S : Set (ℤ × ℤ)) →g H,
        Function.Injective f := by
  let B : ℕ := S.sup fun p ↦ max p.1.natAbs p.2.natAbs
  let N : ℕ := max (2 * B + 3) (K + 3)
  have hN : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have hN_card : K ≤ Fintype.card (Fin N × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (by omega : K ≤ N).trans (Nat.le_mul_of_pos_right N (by omega))
  have hBd : ∀ p ∈ S, 0 ≤ p.1 + (B : ℤ) ∧ p.1 + (B : ℤ) < N ∧
      0 ≤ p.2 + (B : ℤ) ∧ p.2 + (B : ℤ) < N := fun p hp ↦ by
    have hle : max p.1.natAbs p.2.natAbs ≤ B :=
      Finset.le_sup (f := fun q : ℤ × ℤ ↦ max q.1.natAbs q.2.natAbs) hp
    omega
  let toFin : ↥(S : Set (ℤ × ℤ)) → Fin N × Fin N := fun p ↦
    (⟨(p.1.1 + (B : ℤ)).toNat, by have h := hBd p.1 (Finset.mem_coe.mp p.2); omega⟩,
     ⟨(p.1.2 + (B : ℤ)).toNat, by have h := hBd p.1 (Finset.mem_coe.mp p.2); omega⟩)
  have hinj : Function.Injective toFin := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hEq
    have hpB := hBd p (Finset.mem_coe.mp hp)
    have hqB := hBd q (Finset.mem_coe.mp hq)
    exact Subtype.ext (Prod.ext
      (shift_toNat_injective hpB.1 hpB.2.1 hqB.1 hqB.2.1 (congrArg Prod.fst hEq))
      (shift_toNat_injective hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2 (congrArg Prod.snd hEq)))
  let f : SimpleGraph.triangularLatticeGraph.induce (S : Set (ℤ × ℤ)) →g triTorus N :=
    { toFun := toFin
      map_rel' := fun {p q} hadj ↦ by
        rcases p with ⟨⟨px, py⟩, hp⟩
        rcases q with ⟨⟨qx, qy⟩, hq⟩
        rw [SimpleGraph.induce_adj] at hadj
        have hpB := hBd (px, py) (Finset.mem_coe.mp hp)
        have hqB := hBd (qx, qy) (Finset.mem_coe.mp hq)
        rw [triTorus_adj]
        refine ⟨fun hEq ↦ hadj.ne (Subtype.ext_iff.mp (hinj hEq)), ?_⟩
        have hmem := SimpleGraph.mem_triangularNeighbors.mpr hadj
        rw [SimpleGraph.triangularNeighbors_def] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨shift_toNat_succ (by omega) hpB.1 hpB.2.1 hqB.1 hqB.2.1 h1,
            Fin.ext (by simp [toFin, h2])⟩
        · exact Or.inr (Or.inl ⟨shift_toNat_succ (by omega) hqB.1 hqB.2.1 hpB.1 hpB.2.1 (by omega),
            Fin.ext (by simp [toFin, h2])⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext (by simp [toFin, h1]),
            shift_toNat_succ (by omega) hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2 h2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by simp [toFin, h1]),
            shift_toNat_succ (by omega) hqB.2.2.1 hqB.2.2.2 hpB.2.2.1 hpB.2.2.2 (by omega)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨shift_toNat_succ (by omega) hpB.1 hpB.2.1 hqB.1 hqB.2.1 h1,
             shift_toNat_succ (by omega) hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2 h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨shift_toNat_succ (by omega) hqB.1 hqB.2.1 hpB.1 hpB.2.1 (by omega),
             shift_toNat_succ (by omega) hqB.2.2.1 hqB.2.2.2 hpB.2.2.1 hpB.2.2.2 (by omega)⟩)))) }
  have hconn : (triTorus N).Connected := by
    rw [triTorus_eq_torusGrid N]
    exact torusGrid_connected (by omega) triDirs_symm
      (mem_triDirs.mpr (Or.inl ⟨rfl, rfl⟩))
      (mem_triDirs.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  exact ⟨Fin N × Fin N, inferInstance, triTorus N, inferInstance,
    hconn, triTorus_isRegularOfDegree hN, triTorus_isEdgeTransitive hN, hN_card, f, hinj⟩

private lemma exists_inj_hom_hexTorus (S : Finset ProbabilityTheory.HexVertex) (K : ℕ)
    (_hK : 1 ≤ K) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree 3 ∧ H.IsEdgeTransitive ∧ K ≤ Fintype.card W ∧
      ∃ f : ProbabilityTheory.hexGraph.induce (S : Set ProbabilityTheory.HexVertex) →g H,
        Function.Injective f := by
  let B : ℕ := S.sup fun z ↦ max z.1.1.natAbs z.1.2.natAbs
  let N : ℕ := max (2 * B + 3) (K + 3)
  have hN : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have hN_card : K ≤ Fintype.card (Fin N × Fin N × Bool) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact (by omega : K ≤ N).trans (Nat.le_mul_of_pos_right N (by positivity))
  have hBd : ∀ z ∈ S, 0 ≤ z.1.1 + (B : ℤ) ∧ z.1.1 + (B : ℤ) < N ∧
      0 ≤ z.1.2 + (B : ℤ) ∧ z.1.2 + (B : ℤ) < N := fun z hz ↦ by
    have hle : max z.1.1.natAbs z.1.2.natAbs ≤ B :=
      Finset.le_sup (f := fun w : ProbabilityTheory.HexVertex ↦ max w.1.1.natAbs w.1.2.natAbs) hz
    omega
  let toFin : ↥(S : Set ProbabilityTheory.HexVertex) → Fin N × Fin N × Bool := fun z ↦
    (⟨(z.1.1.1 + (B : ℤ)).toNat, by have h := hBd z.1 (Finset.mem_coe.mp z.2); omega⟩,
     ⟨(z.1.1.2 + (B : ℤ)).toNat, by have h := hBd z.1 (Finset.mem_coe.mp z.2); omega⟩,
     z.1.2)
  have hinj : Function.Injective toFin := by
    rintro ⟨⟨p, bp⟩, hp⟩ ⟨⟨q, bq⟩, hq⟩ hEq
    have hpB := hBd (p, bp) (Finset.mem_coe.mp hp)
    have hqB := hBd (q, bq) (Finset.mem_coe.mp hq)
    have h2 : bp = bq := congrArg (fun x ↦ x.2.2) hEq
    exact Subtype.ext (Prod.ext (Prod.ext
      (shift_toNat_injective hpB.1 hpB.2.1 hqB.1 hqB.2.1 (congrArg Prod.fst hEq))
      (shift_toNat_injective hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2
        (congrArg (fun x ↦ x.2.1) hEq))) h2)
  let f : ProbabilityTheory.hexGraph.induce (S : Set ProbabilityTheory.HexVertex) →g hexTorus N :=
    { toFun := toFin
      map_rel' := fun {p q} hadj ↦ by
        rw [SimpleGraph.induce_adj, hexGraph_adj_iff_bool] at hadj
        have hpB := hBd p.1 (Finset.mem_coe.mp p.2)
        have hqB := hBd q.1 (Finset.mem_coe.mp q.2)
        rw [hexTorus_adj]
        rcases hadj with ⟨hp2, hq2, h⟩ | ⟨hp2, hq2, h⟩
        · left; refine ⟨hp2, hq2, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext (by simp [toFin, h1]), Fin.ext (by simp [toFin, h2])⟩
          · exact Or.inr (Or.inl ⟨shift_toNat_succ (by omega) hpB.1 hpB.2.1 hqB.1 hqB.2.1 h1,
              Fin.ext (by simp [toFin, h2])⟩)
          · exact Or.inr (Or.inr ⟨Fin.ext (by simp [toFin, h1]),
              (shift_toNat_succ (by omega) hqB.2.2.1 hqB.2.2.2 hpB.2.2.1 hpB.2.2.2 h2.symm).symm⟩)
        · right; refine ⟨hp2, hq2, ?_⟩
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext (by simp [toFin, h1]), Fin.ext (by simp [toFin, h2])⟩
          · exact Or.inr (Or.inl ⟨shift_toNat_succ (by omega) hqB.1 hqB.2.1 hpB.1 hpB.2.1 h1,
              Fin.ext (by simp [toFin, h2])⟩)
          · exact Or.inr (Or.inr ⟨Fin.ext (by simp [toFin, h1]),
              (shift_toNat_succ (by omega) hpB.2.2.1 hpB.2.2.2 hqB.2.2.1 hqB.2.2.2
                h2.symm).symm⟩) }
  exact ⟨Fin N × Fin N × Bool, inferInstance, hexTorus N, inferInstance,
    hexTorus_connected hN, hexTorus_isRegularOfDegree hN, hexTorus_isEdgeTransitive hN,
    hN_card, f, hinj⟩

end FiniteTori

/-! ### 6. Zero Curvature: Infinite Planar Tilings (§4.1 L342) -/

section PlanarTilingsCurvature

private lemma induce_degree_ge_of_subset {V : Type*} {G : SimpleGraph V} {B : Finset V} {x : V}
    (hx : x ∈ B) [Fintype (G.neighborSet x)]
    [Fintype ((G.induce (B : Set V)).neighborSet ⟨x, hx⟩)]
    (hsub : ∀ y, G.Adj x y → y ∈ B) :
    G.degree x ≤ (G.induce (B : Set V)).degree ⟨x, hx⟩ := by
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce (B : Set V)).card_neighborFinset_eq_degree]
  let f : G.neighborFinset x ↪ (G.induce (B : Set V)).neighborFinset ⟨x, hx⟩ :=
    ⟨fun y ↦ ⟨⟨y.1, hsub y.1 ((G.mem_neighborFinset x y.1).mp y.2)⟩, by
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
      exact (G.mem_neighborFinset x y.1).mp y.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val ∘ Subtype.val) h)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f f.injective

private lemma intLatticeGraph_two_adj_base :
    (SimpleGraph.intLatticeGraph 2).Adj 0 (Combinatorics.Grid.intAxisPoint 2 0 1) := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
    Combinatorics.Grid.intL1Dist_zero_left, Combinatorics.Grid.intL1Norm_intAxisPoint]
  rfl

/-- Relative resistance on the square lattice `SimpleGraph.intLatticeGraph 2`: every edge has
`freeRelativeResistance = 1 / 2`. -/
theorem freeRelativeResistance_intLatticeGraph_two {c : ℝ} (hc : 0 < c) {u v : Fin 2 → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph 2).Adj u v) :
    freeRelativeResistance (SimpleGraph.intLatticeGraph 2) c u v = 1 / 2 := by
  let u₀ : Fin 2 → ℤ := 0
  let v₀ : Fin 2 → ℤ := Combinatorics.Grid.intAxisPoint 2 0 1
  have hadj₀ : (SimpleGraph.intLatticeGraph 2).Adj u₀ v₀ := intLatticeGraph_two_adj_base
  rw [freeRelativeResistance_eq_of_isEdgeTransitive intLatticeGraph_two_isEdgeTransitive c hadj
    hadj₀]
  have hlower : 1 / 2 ≤ freeRelativeResistance (SimpleGraph.intLatticeGraph 2) c u₀ v₀ := by
    have h := torus_lower_bound hc hadj₀ (d := 4) (by norm_num) exists_inj_hom_squareTorus
    norm_num at h; exact h
  have hupper : freeRelativeResistance (SimpleGraph.intLatticeGraph 2) c u₀ v₀ ≤ 1 / 2 := by
    refine (le_div_of_box_foster (a := 2) (b := 1) (by norm_num) (by norm_num)
        fun M hM ↦ ?_).trans_eq (by norm_num)
    let B : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (0 : ℤ) M
    let I : Finset (Fin 2 → ℤ) :=
      Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (1 : ℤ) ((M : ℤ) - 1)
    have hBne : B.Nonempty := ⟨0, Fintype.mem_piFinset.mpr fun _ ↦
      Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg M⟩⟩
    have hIB : I ⊆ B := fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdeg : ∀ (x : Fin 2 → ℤ) (hx : x ∈ I),
        4 ≤ ((SimpleGraph.intLatticeGraph 2).induce (B : Set _)).degree ⟨x, hIB hx⟩ :=
      fun x hx ↦ by
        classical
        have hsub : ∀ y, (SimpleGraph.intLatticeGraph 2).Adj x y → y ∈ B := fun y hy ↦ by
          rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hy
          have h0 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)
          have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 1)
          have hy0 := abs_nonneg (x 0 - y 0)
          have hy1 := abs_nonneg (x 1 - y 1)
          have ha0 : |x 0 - y 0| ≤ 1 := by linarith
          have ha1 : |x 1 - y 1| ≤ 1 := by linarith
          rw [abs_le] at ha0 ha1
          refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_
          fin_cases i
          · change 0 ≤ y 0 ∧ y 0 ≤ M; omega
          · change 0 ≤ y 1 ∧ y 1 ≤ M; omega
        simpa [SimpleGraph.intLatticeGraph_degree] using
          induce_degree_ge_of_subset (hIB hx) hsub
    have hfoster := box_foster_upper_bound intLatticeGraph_two_isEdgeTransitive hc hadj₀ hBne hIB
      hdeg
    have hcardB : B.card = (M + 1) ^ 2 := by simp [B, Fintype.card_piFinset, Int.card_Icc]
    have hcardI : I.card = (M - 1) ^ 2 := by simp [I, Fintype.card_piFinset, Int.card_Icc]
    have hcastI : ((I.card : ℕ) : ℝ) = ((M : ℝ) - 1) ^ 2 := by
      rw [hcardI]; push_cast [Nat.cast_sub hM]; ring
    have hcastB : ((B.card : ℕ) : ℝ) = ((M : ℝ) + 1) ^ 2 := by
      rw [hcardB]; push_cast; ring
    rw [hcastI, hcastB] at hfoster
    linarith
  exact le_antisymm hupper hlower

/-- Effective resistance on `SimpleGraph.intLatticeGraph 2`: every edge has
`freeEffectiveResistance = (1 / 2) * c⁻¹`. -/
theorem freeEffectiveResistance_intLatticeGraph_two {c : ℝ} (hc : 0 < c) {u v : Fin 2 → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph 2).Adj u v) :
    freeEffectiveResistance (SimpleGraph.intLatticeGraph 2) c u v = (1 / 2 : ℝ) * c⁻¹ := by
  have h := freeRelativeResistance_intLatticeGraph_two hc hadj
  rw [freeRelativeResistance_def] at h
  exact (eq_mul_inv_iff_mul_eq₀ hc.ne').mpr (by rw [mul_comm _ c, h])

/-- Zero node resistance curvature on `SimpleGraph.intLatticeGraph 2`. -/
theorem freeNodeCurvature_intLatticeGraph_two {c : ℝ} (hc : 0 < c) (v : Fin 2 → ℤ) :
    freeNodeCurvature (SimpleGraph.intLatticeGraph 2) c v = 0 := by
  rw [freeNodeCurvature_eq_of_const c (SimpleGraph.intLatticeGraph_degree (d := 2) v) (ρ := 1 / 2)
    fun _ hadj ↦ freeRelativeResistance_intLatticeGraph_two hc hadj]
  norm_num

/-- Zero link resistance curvature on `SimpleGraph.intLatticeGraph 2`. -/
theorem freeLinkCurvature_intLatticeGraph_two {c : ℝ} (hc : 0 < c) (u v : Fin 2 → ℤ) :
    freeLinkCurvature (SimpleGraph.intLatticeGraph 2) c u v = 0 := by
  by_cases hadj : (SimpleGraph.intLatticeGraph 2).Adj u v
  · rw [freeLinkCurvature_eq_of_adj c hadj, freeNodeCurvature_intLatticeGraph_two hc u,
      freeNodeCurvature_intLatticeGraph_two hc v]
    simp
  · exact freeLinkCurvature_eq_zero_of_not_adj c hadj

private lemma triangularLatticeGraph_adj_base :
    SimpleGraph.triangularLatticeGraph.Adj (0, 0) (1, 0) := by decide

/-- Relative resistance on `SimpleGraph.triangularLatticeGraph`: every edge has
`freeRelativeResistance = 1 / 3`. -/
theorem freeRelativeResistance_triangularLatticeGraph {c : ℝ} (hc : 0 < c) {u v : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj u v) :
    freeRelativeResistance SimpleGraph.triangularLatticeGraph c u v = 1 / 3 := by
  let u₀ : ℤ × ℤ := (0, 0)
  let v₀ : ℤ × ℤ := (1, 0)
  have hadj₀ : SimpleGraph.triangularLatticeGraph.Adj u₀ v₀ := triangularLatticeGraph_adj_base
  rw [freeRelativeResistance_eq_of_isEdgeTransitive triangularLatticeGraph_isEdgeTransitive c hadj
    hadj₀]
  have hlower : 1 / 3 ≤ freeRelativeResistance SimpleGraph.triangularLatticeGraph c u₀ v₀ := by
    have h := torus_lower_bound hc hadj₀ (d := 6) (by norm_num) exists_inj_hom_triTorus
    norm_num at h; exact h
  have hupper : freeRelativeResistance SimpleGraph.triangularLatticeGraph c u₀ v₀ ≤ 1 / 3 := by
    refine (le_div_of_box_foster (a := 3) (b := 1) (by norm_num) (by norm_num)
        fun M hM ↦ ?_).trans_eq (by norm_num)
    let B : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) M ×ˢ Finset.Icc (0 : ℤ) M
    let I : Finset (ℤ × ℤ) :=
      Finset.Icc (1 : ℤ) ((M : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((M : ℤ) - 1)
    have hBne : B.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg M⟩,
       Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg M⟩⟩⟩
    have hIB : I ⊆ B := fun x hx ↦ by
      rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
      rw [Finset.mem_Icc] at h1 h2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hdeg : ∀ (x : ℤ × ℤ) (hx : x ∈ I),
        6 ≤ (SimpleGraph.triangularLatticeGraph.induce (B : Set _)).degree ⟨x, hIB hx⟩ :=
      fun x hx ↦ by
        classical
        have hsub : ∀ y, SimpleGraph.triangularLatticeGraph.Adj x y → y ∈ B := fun y hy ↦ by
          rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
          rw [Finset.mem_Icc] at hx1 hx2
          rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
            Combinatorics.Grid.triangularNorm_def] at hy
          simp only [Prod.fst_sub, Prod.snd_sub] at hy
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        simpa [SimpleGraph.triangularLatticeGraph_degree] using
          induce_degree_ge_of_subset (hIB hx) hsub
    have hfoster := box_foster_upper_bound triangularLatticeGraph_isEdgeTransitive hc hadj₀ hBne
      hIB hdeg
    have hcardB : B.card = (M + 1) ^ 2 := by
      simp [B, Finset.card_product, Int.card_Icc]; ring
    have hcardI : I.card = (M - 1) ^ 2 := by
      simp [I, Finset.card_product, Int.card_Icc]; ring
    have hcastI : ((I.card : ℕ) : ℝ) = ((M : ℝ) - 1) ^ 2 := by
      rw [hcardI]; push_cast [Nat.cast_sub hM]; ring
    have hcastB : ((B.card : ℕ) : ℝ) = ((M : ℝ) + 1) ^ 2 := by
      rw [hcardB]; push_cast; ring
    rw [hcastI, hcastB] at hfoster
    linarith
  exact le_antisymm hupper hlower

/-- Effective resistance on `SimpleGraph.triangularLatticeGraph`: every edge has
`freeEffectiveResistance = (1 / 3) * c⁻¹`. -/
theorem freeEffectiveResistance_triangularLatticeGraph {c : ℝ} (hc : 0 < c) {u v : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj u v) :
    freeEffectiveResistance SimpleGraph.triangularLatticeGraph c u v = (1 / 3 : ℝ) * c⁻¹ := by
  have h := freeRelativeResistance_triangularLatticeGraph hc hadj
  rw [freeRelativeResistance_def] at h
  exact (eq_mul_inv_iff_mul_eq₀ hc.ne').mpr (by rw [mul_comm _ c, h])

/-- Zero node resistance curvature on `SimpleGraph.triangularLatticeGraph`. -/
theorem freeNodeCurvature_triangularLatticeGraph {c : ℝ} (hc : 0 < c) (v : ℤ × ℤ) :
    freeNodeCurvature SimpleGraph.triangularLatticeGraph c v = 0 := by
  rw [freeNodeCurvature_eq_of_const c (SimpleGraph.triangularLatticeGraph_degree v) (ρ := 1 / 3)
    fun _ hadj ↦ freeRelativeResistance_triangularLatticeGraph hc hadj]
  norm_num

/-- Zero link resistance curvature on `SimpleGraph.triangularLatticeGraph`. -/
theorem freeLinkCurvature_triangularLatticeGraph {c : ℝ} (hc : 0 < c) (u v : ℤ × ℤ) :
    freeLinkCurvature SimpleGraph.triangularLatticeGraph c u v = 0 := by
  by_cases hadj : SimpleGraph.triangularLatticeGraph.Adj u v
  · rw [freeLinkCurvature_eq_of_adj c hadj, freeNodeCurvature_triangularLatticeGraph hc u,
      freeNodeCurvature_triangularLatticeGraph hc v]
    simp
  · exact freeLinkCurvature_eq_zero_of_not_adj c hadj

private lemma hexGraph_adj_base :
    ProbabilityTheory.hexGraph.Adj ((0, 0), true) ((0, 0), false) :=
  ⟨1, rfl⟩

/-- Relative resistance on the hexagonal lattice `ProbabilityTheory.hexGraph`: every edge has
`freeRelativeResistance = 2 / 3`. -/
theorem freeRelativeResistance_hexGraph {c : ℝ} (hc : 0 < c)
    {u v : ProbabilityTheory.HexVertex} (hadj : ProbabilityTheory.hexGraph.Adj u v) :
    freeRelativeResistance ProbabilityTheory.hexGraph c u v = 2 / 3 := by
  let u₀ : ProbabilityTheory.HexVertex := ((0, 0), true)
  let v₀ : ProbabilityTheory.HexVertex := ((0, 0), false)
  have hadj₀ : ProbabilityTheory.hexGraph.Adj u₀ v₀ := hexGraph_adj_base
  rw [freeRelativeResistance_eq_of_isEdgeTransitive hexGraph_isEdgeTransitive c hadj hadj₀]
  have hlower : 2 / 3 ≤ freeRelativeResistance ProbabilityTheory.hexGraph c u₀ v₀ := by
    have h := torus_lower_bound hc hadj₀ (d := 3) (by norm_num) exists_inj_hom_hexTorus
    norm_num at h; exact h
  have hupper : freeRelativeResistance ProbabilityTheory.hexGraph c u₀ v₀ ≤ 2 / 3 := by
    let _ : DecidableRel ProbabilityTheory.hexGraph.Adj :=
      fun z w ↦ decidable_of_iff (w ∈ hexGraphNeighbors z) mem_hexGraphNeighbors
    refine (le_div_of_box_foster (a := 3) (b := 2) (by norm_num) (by norm_num)
        fun M hM ↦ ?_).trans_eq (by norm_num)
    let B : Finset ProbabilityTheory.HexVertex :=
      (Finset.Icc (0 : ℤ) M ×ˢ Finset.Icc (0 : ℤ) M) ×ˢ Finset.univ
    let I : Finset ProbabilityTheory.HexVertex :=
      (Finset.Icc (1 : ℤ) ((M : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((M : ℤ) - 1)) ×ˢ Finset.univ
    have hBne : B.Nonempty := ⟨((0, 0), true), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg M⟩,
        Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg M⟩⟩, Finset.mem_univ _⟩⟩
    have hIB : I ⊆ B := fun z hz ↦ by
      rcases Finset.mem_product.mp hz with ⟨hp, hb⟩
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_Icc] at h1 h2
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hb⟩
    have hdeg : ∀ (z : ProbabilityTheory.HexVertex) (hz : z ∈ I),
        3 ≤ (ProbabilityTheory.hexGraph.induce (B : Set _)).degree ⟨z, hIB hz⟩ :=
      fun z hz ↦ by
        classical
        have hsub : ∀ w, ProbabilityTheory.hexGraph.Adj z w → w ∈ B := fun w hw ↦ by
          rcases Finset.mem_product.mp hz with ⟨hp, _⟩
          rcases Finset.mem_product.mp hp with ⟨hx1, hx2⟩
          rw [Finset.mem_Icc] at hx1 hx2
          rw [hexGraph_adj_iff_bool] at hw
          refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
             Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _⟩
        simpa [hexGraph_degree] using induce_degree_ge_of_subset (hIB hz) hsub
    have hfoster := box_foster_upper_bound hexGraph_isEdgeTransitive hc hadj₀ hBne hIB hdeg
    have hcardB : B.card = 2 * (M + 1) ^ 2 := by
      simp [B, Finset.card_product, Int.card_Icc]; ring
    have hcardI : I.card = 2 * (M - 1) ^ 2 := by
      simp [I, Finset.card_product, Int.card_Icc]; ring
    have hcastI : ((I.card : ℕ) : ℝ) = 2 * ((M : ℝ) - 1) ^ 2 := by
      rw [hcardI]; push_cast [Nat.cast_sub hM]; ring
    have hcastB : ((B.card : ℕ) : ℝ) = 2 * ((M : ℝ) + 1) ^ 2 := by
      rw [hcardB]; push_cast; ring
    rw [hcastI, hcastB] at hfoster
    linarith
  exact le_antisymm hupper hlower

/-- Effective resistance on `ProbabilityTheory.hexGraph`: every edge has
`freeEffectiveResistance = (2 / 3) * c⁻¹`. -/
theorem freeEffectiveResistance_hexGraph {c : ℝ} (hc : 0 < c)
    {u v : ProbabilityTheory.HexVertex} (hadj : ProbabilityTheory.hexGraph.Adj u v) :
    freeEffectiveResistance ProbabilityTheory.hexGraph c u v = (2 / 3 : ℝ) * c⁻¹ := by
  have h := freeRelativeResistance_hexGraph hc hadj
  rw [freeRelativeResistance_def] at h
  exact (eq_mul_inv_iff_mul_eq₀ hc.ne').mpr (by rw [mul_comm _ c, h])

/-- Zero node resistance curvature on `ProbabilityTheory.hexGraph`. -/
theorem freeNodeCurvature_hexGraph {c : ℝ} (hc : 0 < c) (v : ProbabilityTheory.HexVertex) :
    freeNodeCurvature ProbabilityTheory.hexGraph c v = 0 := by
  rw [freeNodeCurvature_eq_of_const c (hexGraph_degree v) (ρ := 2 / 3)
    fun _ hadj ↦ freeRelativeResistance_hexGraph hc hadj]
  norm_num

/-- Zero link resistance curvature on `ProbabilityTheory.hexGraph`. -/
theorem freeLinkCurvature_hexGraph {c : ℝ} (hc : 0 < c) (u v : ProbabilityTheory.HexVertex) :
    freeLinkCurvature ProbabilityTheory.hexGraph c u v = 0 := by
  by_cases hadj : ProbabilityTheory.hexGraph.Adj u v
  · rw [freeLinkCurvature_eq_of_adj c hadj, freeNodeCurvature_hexGraph hc u,
      freeNodeCurvature_hexGraph hc v]
    simp
  · exact freeLinkCurvature_eq_zero_of_not_adj c hadj

/-- Non-vacuity witness showing all four infinite constant-curvature families possess active edges
and attain their exact curvatures (`< 0` on `regularTreeGraph (k + 3)`, `0` on the three planar
tilings). -/
theorem exists_constant_curvature_lattice_witness {c : ℝ} (hc : 0 < c) (k : ℕ) :
    let uT : SimpleGraph.RegularTreeVertex (k + 3) :=
      SimpleGraph.regularTreeRoot (k + 3)
    let vT : SimpleGraph.RegularTreeVertex (k + 3) :=
      SimpleGraph.RegularTreeBranch.branch ⟨0, Nat.succ_pos (k + 2)⟩ []
    (SimpleGraph.regularTreeGraph (k + 3)).Adj uT vT ∧
      freeRelativeResistance (SimpleGraph.regularTreeGraph (k + 3)) c uT vT = 1 ∧
      freeNodeCurvature (SimpleGraph.regularTreeGraph (k + 3)) c uT < 0 ∧
      freeLinkCurvature (SimpleGraph.regularTreeGraph (k + 3)) c uT vT < 0 ∧
    (SimpleGraph.intLatticeGraph 2).Adj 0 (Combinatorics.Grid.intAxisPoint 2 0 1) ∧
      freeRelativeResistance (SimpleGraph.intLatticeGraph 2) c 0
        (Combinatorics.Grid.intAxisPoint 2 0 1) = 1 / 2 ∧
      freeNodeCurvature (SimpleGraph.intLatticeGraph 2) c 0 = 0 ∧
      freeLinkCurvature (SimpleGraph.intLatticeGraph 2) c 0
        (Combinatorics.Grid.intAxisPoint 2 0 1) = 0 ∧
    SimpleGraph.triangularLatticeGraph.Adj (0, 0) (1, 0) ∧
      freeRelativeResistance SimpleGraph.triangularLatticeGraph c (0, 0) (1, 0) = 1 / 3 ∧
      freeNodeCurvature SimpleGraph.triangularLatticeGraph c (0, 0) = 0 ∧
      freeLinkCurvature SimpleGraph.triangularLatticeGraph c (0, 0) (1, 0) = 0 ∧
    ProbabilityTheory.hexGraph.Adj ((0, 0), true) ((0, 0), false) ∧
      freeRelativeResistance ProbabilityTheory.hexGraph c ((0, 0), true) ((0, 0), false) = 2 / 3 ∧
      freeNodeCurvature ProbabilityTheory.hexGraph c ((0, 0), true) = 0 ∧
      freeLinkCurvature ProbabilityTheory.hexGraph c ((0, 0), true) ((0, 0), false) = 0 := by
  have hadjT : (SimpleGraph.regularTreeGraph (k + 3)).Adj
      (SimpleGraph.regularTreeRoot (k + 3))
      (SimpleGraph.RegularTreeBranch.branch ⟨0, Nat.succ_pos (k + 2)⟩ []) :=
    Or.inl rfl
  exact ⟨hadjT, freeRelativeResistance_regularTreeGraph (k + 3) hc hadjT,
    freeNodeCurvature_regularTreeGraph_neg (by omega) hc _,
    freeLinkCurvature_regularTreeGraph_neg (by omega) hc hadjT,
    intLatticeGraph_two_adj_base,
    freeRelativeResistance_intLatticeGraph_two hc intLatticeGraph_two_adj_base,
    freeNodeCurvature_intLatticeGraph_two hc 0,
    freeLinkCurvature_intLatticeGraph_two hc _ _,
    triangularLatticeGraph_adj_base,
    freeRelativeResistance_triangularLatticeGraph hc triangularLatticeGraph_adj_base,
    freeNodeCurvature_triangularLatticeGraph hc (0, 0),
    freeLinkCurvature_triangularLatticeGraph hc (0, 0) (1, 0),
    hexGraph_adj_base,
    freeRelativeResistance_hexGraph hc hexGraph_adj_base,
    freeNodeCurvature_hexGraph hc ((0, 0), true),
    freeLinkCurvature_hexGraph hc ((0, 0), true) ((0, 0), false)⟩

end PlanarTilingsCurvature

attribute [nolint defsWithUnderscore]
  squareTorus instDecidableRelSquareTorusAdj triTorus instDecidableRelTriTorusAdj hexTorus
  instDecidableRelHexTorusAdj

end Papers.arxiv_2201_06385

end
